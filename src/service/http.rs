//! Strict, single-request HTTP/1.1 transport. Both service modes use the
//! same request scanner, framing rules, deadlines and bounded workers.

use super::{scan, Response, Router, Worker, MAX_BODY, MAX_TARGET};
use std::collections::VecDeque;
use std::io::{self, Read, Write};
use std::net::{Ipv6Addr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

const MAX_HEAD: usize = 8192;
const MAX_FIELDS: usize = 64;
const DEADLINE: Duration = Duration::from_secs(5);
const IO_WAIT: Duration = Duration::from_millis(100);
const BURST: usize = 32;
type RequestResult<T> = Result<T, u16>;

pub(super) fn reason(status: u16) -> &'static str {
    match status {
        200 => "OK",
        400 => "Bad Request",
        404 => "Not Found",
        405 => "Method Not Allowed",
        408 => "Request Timeout",
        411 => "Length Required",
        413 => "Content Too Large",
        414 => "URI Too Long",
        415 => "Unsupported Media Type",
        417 => "Expectation Failed",
        431 => "Request Header Fields Too Large",
        503 => "Service Unavailable",
        505 => "HTTP Version Not Supported",
        _ => "Internal Server Error",
    }
}

fn valid_port(port: &str) -> bool {
    port.bytes().all(|b| b.is_ascii_digit()) && port.parse::<u16>().is_ok()
}

fn valid_host(raw: &[u8]) -> bool {
    let Ok(host) = std::str::from_utf8(raw) else {
        return false;
    };
    if let Some(ip) = host.strip_prefix('[') {
        let Some((ip, rest)) = ip.split_once(']') else {
            return false;
        };
        return ip.parse::<Ipv6Addr>().is_ok()
            && (rest.is_empty() || rest.strip_prefix(':').is_some_and(valid_port));
    }
    let domain = match host.split_once(':') {
        Some((domain, port)) if valid_port(port) => domain,
        Some(_) => return false,
        None => host,
    };
    let domain = domain.strip_suffix('.').unwrap_or(domain);
    domain.len() <= 253
        && domain.split('.').all(|label| {
            !label.is_empty()
                && label.len() <= 63
                && !label.starts_with('-')
                && !label.ends_with('-')
                && label
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-')
        })
}

struct Head<'a> {
    method: &'a str,
    target: &'a str,
    content_type: Option<&'a str>,
    length: usize,
}

fn parse_head(data: &[u8]) -> RequestResult<Head<'_>> {
    if data.len() > MAX_HEAD {
        return Err(431);
    }
    let mut fields = [scan::Field::default(); MAX_FIELDS];
    let req = scan::request(data, &mut fields)?;
    if req.version != 1 {
        return Err(505);
    }
    let method = req.method;
    let target = req.target;
    if target.len() > MAX_TARGET {
        return Err(414);
    }
    let mut host = false;
    let mut length = None;
    let mut content_type = None;
    for field in req.fields {
        if field.name.eq_ignore_ascii_case("Host") {
            if host || !valid_host(field.value) {
                return Err(400);
            }
            host = true;
        } else if field.name.eq_ignore_ascii_case("Content-Length") {
            if length.is_some()
                || field.value.is_empty()
                || !field.value.iter().all(u8::is_ascii_digit)
            {
                return Err(400);
            }
            let n = std::str::from_utf8(field.value)
                .map_err(|_| 400u16)?
                .parse::<usize>()
                .map_err(|_| 413u16)?;
            if n > MAX_BODY {
                return Err(413);
            }
            length = Some(n);
        } else if field.name.eq_ignore_ascii_case("Content-Type") {
            if content_type.is_some() {
                return Err(400);
            }
            content_type = Some(std::str::from_utf8(field.value).map_err(|_| 400u16)?);
        } else if field.name.eq_ignore_ascii_case("Transfer-Encoding")
            || field.name.eq_ignore_ascii_case("Upgrade")
        {
            return Err(400);
        } else if field.name.eq_ignore_ascii_case("Expect") {
            return Err(417);
        } else if field.name.eq_ignore_ascii_case("Content-Encoding") {
            return Err(415);
        }
    }
    if !host {
        return Err(400);
    }
    let length = match (method, length) {
        ("POST", None) => return Err(411),
        ("POST", Some(n)) => n,
        (_, Some(n)) if n > 0 => return Err(400),
        _ => 0,
    };
    Ok(Head {
        method,
        target,
        content_type,
        length,
    })
}

struct Job {
    stream: TcpStream,
    started: Instant,
    immediate: bool,
}

enum Admission {
    Direct,
    Blocking,
    Polling,
}

struct Buffers {
    input: [u8; MAX_HEAD],
    large: Vec<u8>,
    output: Vec<u8>,
}

impl Buffers {
    fn new() -> Self {
        Self {
            input: [0; MAX_HEAD],
            large: Vec::new(),
            output: Vec::with_capacity(256),
        }
    }
}

/// An immediate send may accept a prefix. Resume only after bounded
/// blocking I/O is configured, without repeating bytes already sent.
pub(super) fn write_immediate(
    mut out: impl Write,
    data: &[u8],
    timed: impl FnOnce() -> io::Result<()>,
) -> io::Result<()> {
    let written = match out.write(data) {
        Ok(n) if n == data.len() => return Ok(()),
        Ok(n) => n,
        Err(e)
            if matches!(
                e.kind(),
                io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
            ) =>
        {
            0
        }
        Err(e) => return Err(e),
    };
    timed()?;
    out.write_all(&data[written..])
}

impl Job {
    fn accept(listener: &TcpListener, admission: Admission) -> io::Result<Option<Self>> {
        let stream = match listener.accept() {
            Ok((stream, _)) => stream,
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::WouldBlock
                        | io::ErrorKind::Interrupted
                        | io::ErrorKind::ConnectionAborted
                ) =>
            {
                return Ok(None)
            }
            Err(e) => return Err(e),
        };
        let immediate = matches!(admission, Admission::Direct);
        if immediate {
            stream.set_nonblocking(true)?;
        } else {
            // Some platforms inherit the nonblocking mode of the listener.
            if matches!(admission, Admission::Polling) {
                stream.set_nonblocking(false)?;
            }
            stream.set_read_timeout(Some(IO_WAIT))?;
            stream.set_write_timeout(Some(IO_WAIT))?;
        }
        Ok(Some(Self {
            stream,
            started: Instant::now(),
            immediate,
        }))
    }

    fn timed(&self) -> io::Result<()> {
        // Install both limits before allowing any call to block.
        self.stream.set_read_timeout(Some(IO_WAIT))?;
        self.stream.set_write_timeout(Some(IO_WAIT))?;
        self.stream.set_nonblocking(false)
    }

    fn read(
        &mut self,
        buf: &mut [u8],
        stop: &AtomicBool,
        before: &mut impl FnMut(),
    ) -> RequestResult<usize> {
        loop {
            before();
            if stop.load(Ordering::Acquire) {
                return Err(503);
            }
            if self.started.elapsed() >= DEADLINE {
                return Err(408);
            }
            match self.stream.read(buf) {
                Ok(0) => return Err(400),
                Ok(n) => return Ok(n),
                Err(e) if self.immediate && e.kind() == io::ErrorKind::WouldBlock => {
                    self.timed().map_err(|_| 400u16)?;
                    self.immediate = false;
                }
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::WouldBlock
                            | io::ErrorKind::TimedOut
                            | io::ErrorKind::Interrupted
                    ) =>
                {
                    continue
                }
                Err(_) => return Err(400),
            }
        }
    }

    fn receive(
        &mut self,
        worker: &mut Worker<'_>,
        stop: &AtomicBool,
        head_only: &mut bool,
        buffers: &mut Buffers,
        mut admit_more: impl FnMut(),
    ) -> RequestResult<Response> {
        // A complete request in the first read needs no listener poll.
        let mut first = true;
        let mut before = || {
            if !first {
                admit_more();
            }
            first = false;
        };
        let data = &mut buffers.input;
        let mut len: usize = 0;
        let boundary = loop {
            if len == MAX_HEAD {
                return Err(431);
            }
            let start = len.saturating_sub(3);
            len += self.read(&mut data[len..], stop, &mut before)?;
            *head_only = data[..len].starts_with(b"HEAD ");
            if let Some(p) = data[start..len].windows(4).position(|w| w == b"\r\n\r\n") {
                break start + p + 4;
            }
        };
        let (header, tail) = data.split_at_mut(boundary);
        let head = parse_head(header)?;
        let mut read = len - boundary;
        if read > head.length {
            return Err(400);
        }
        // Reuse the payload already read. Bytes from older jobs never enter
        // dispatch because every position up to the declared end is filled.
        let body = if head.length <= tail.len() {
            &mut tail[..head.length]
        } else {
            buffers.large.resize(MAX_BODY, 0);
            buffers.large[..read].copy_from_slice(&tail[..read]);
            &mut buffers.large[..head.length]
        };
        while read < body.len() {
            read += self.read(&mut body[read..], stop, &mut before)?;
        }
        if stop.load(Ordering::Acquire) {
            return Err(503);
        }
        if self.started.elapsed() >= DEADLINE {
            return Err(408);
        }
        Ok(worker.dispatch(head.method, head.target, head.content_type, body))
    }

    fn send(&mut self, response: Response, head_only: bool, data: &mut Vec<u8>) -> io::Result<()> {
        data.clear();
        if response.status == 200 {
            data.extend_from_slice(b"HTTP/1.1 200 OK\r\n");
        } else {
            write!(
                data,
                "HTTP/1.1 {} {}\r\n",
                response.status,
                reason(response.status)
            )?;
        }
        data.extend_from_slice(
            b"Content-Type: application/json\r\nCache-Control: no-store\r\nConnection: close\r\n",
        );
        if let Some(allowed) = response.allow {
            write!(data, "Allow: {allowed}\r\n")?;
        }
        if head_only {
            data.extend_from_slice(b"\r\n");
        } else {
            write!(data, "Content-Length: {}\r\n\r\n", response.body.len())?;
            data.extend_from_slice(response.body.as_bytes());
        }
        if !self.immediate {
            return self.stream.write_all(data);
        }
        write_immediate(&self.stream, data, || self.timed())
    }

    fn refuse(mut self) {
        let _ = self.send(Response::error(503), false, &mut Vec::new());
    }

    fn handle(
        mut self,
        worker: &mut Worker<'_>,
        buffers: &mut Buffers,
        stop: &AtomicBool,
        admit_more: impl FnMut(),
    ) {
        if stop.load(Ordering::Acquire) {
            return;
        }
        let mut head_only = false;
        let response = self
            .receive(worker, stop, &mut head_only, buffers, admit_more)
            .unwrap_or_else(Response::error);
        if !stop.load(Ordering::Acquire) {
            let _ = self.send(response, head_only, &mut buffers.output);
        }
    }
}

fn admit(
    listener: TcpListener,
    send: mpsc::SyncSender<Job>,
    stop: &AtomicBool,
    polling: bool,
) -> io::Result<()> {
    while !stop.load(Ordering::Acquire) {
        let mode = if polling {
            Admission::Polling
        } else {
            Admission::Blocking
        };
        let Some(job) = Job::accept(&listener, mode)? else {
            if polling {
                thread::sleep(Duration::from_millis(2));
            }
            continue;
        };
        match send.try_send(job) {
            Ok(()) => {}
            Err(mpsc::TrySendError::Full(job)) => job.refuse(),
            Err(mpsc::TrySendError::Disconnected(_)) => {
                return Err(io::Error::other("service workers disconnected"));
            }
        }
    }
    Ok(())
}

// Between reads, admit one bounded burst and at most one refusal. Always
// return to the active socket even under a continuous stream of arrivals.
fn fill(listener: &TcpListener, pending: &mut VecDeque<Job>) -> io::Result<()> {
    listener.set_nonblocking(true)?;
    for _ in 0..=BURST {
        let Some(job) = Job::accept(listener, Admission::Polling)? else {
            break;
        };
        if pending.len() == BURST {
            job.refuse();
            break;
        }
        pending.push_back(job);
    }
    listener.set_nonblocking(false)
}

fn serve_one(router: &Router<'_>, listener: TcpListener, stop: &AtomicBool) -> io::Result<()> {
    let mut worker = router.worker().map_err(io::Error::other)?;
    let mut buffers = Buffers::new();
    let mut pending = VecDeque::with_capacity(BURST);
    let mut failure = None;
    loop {
        let job = if let Some(job) = pending.pop_front() {
            job
        } else if let Some(error) = failure {
            // Finish already admitted jobs before reporting a listener error.
            return Err(error);
        } else if let Some(job) = Job::accept(&listener, Admission::Direct)? {
            job
        } else {
            continue;
        };
        job.handle(&mut worker, &mut buffers, stop, || {
            if failure.is_none() {
                failure = fill(&listener, &mut pending).err();
            }
        });
    }
}

pub(super) fn validate_workers(workers: usize) -> io::Result<()> {
    if !(1..=64).contains(&workers) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected 1 to 64 service workers",
        ));
    }
    Ok(())
}

/// A process can wait inside accept. An externally cancelled server
/// needs a bounded wait even when no new connections arrive.
pub(super) fn serve(
    router: &Router<'_>,
    listener: TcpListener,
    workers: usize,
    cancel: Option<&AtomicBool>,
) -> io::Result<()> {
    validate_workers(workers)?;
    let running = AtomicBool::new(false);
    let stop = cancel.unwrap_or(&running);
    listener.set_nonblocking(cancel.is_some())?;
    if cancel.is_none() && workers == 1 {
        return serve_one(router, listener, stop);
    }
    // A short burst may be queued before the OS first runs a worker.
    // Preserve the embedded API's existing one-place-per-worker limit.
    let pending = if cancel.is_some() {
        workers
    } else {
        workers.max(BURST)
    };
    let (send, receive) = mpsc::sync_channel::<Job>(pending);
    let receive = Mutex::new(receive);
    thread::scope(|scope| {
        for i in 0..workers {
            let mut worker = router.worker().map_err(io::Error::other)?;
            let mut buffers = Buffers::new();
            let receive = &receive;
            thread::Builder::new()
                .name(format!("sator-http-{i}"))
                .spawn_scoped(scope, move || loop {
                    let job = {
                        let queue = receive
                            .lock()
                            .unwrap_or_else(|poisoned| poisoned.into_inner());
                        queue.recv()
                    };
                    let Ok(job) = job else { break };
                    job.handle(&mut worker, &mut buffers, stop, || {});
                })?;
        }
        // Dropping the only sender wakes idle workers on every exit path.
        admit(listener, send, stop, cancel.is_some())
    })
}
