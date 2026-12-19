//! Strict, single-request HTTP/1.1 transport. Both service modes use the
//! same request scanner, framing rules, deadlines and bounded workers.

use super::{scan, Response, Router, Worker, MAX_BODY, MAX_TARGET};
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
}

impl Job {
    fn read(&mut self, buf: &mut [u8], stop: &AtomicBool) -> RequestResult<usize> {
        loop {
            if stop.load(Ordering::Acquire) {
                return Err(503);
            }
            if self.started.elapsed() >= DEADLINE {
                return Err(408);
            }
            match self.stream.read(buf) {
                Ok(0) => return Err(400),
                Ok(n) => return Ok(n),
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
    ) -> RequestResult<Response> {
        let mut data = [0; MAX_HEAD];
        let mut len: usize = 0;
        let boundary = loop {
            if len == MAX_HEAD {
                return Err(431);
            }
            let start = len.saturating_sub(3);
            len += self.read(&mut data[len..], stop)?;
            *head_only = data[..len].starts_with(b"HEAD ");
            if let Some(p) = data[start..len].windows(4).position(|w| w == b"\r\n\r\n") {
                break start + p + 4;
            }
        };
        let head = parse_head(&data[..boundary])?;
        let available = &data[boundary..len];
        if available.len() > head.length {
            return Err(400);
        }
        let mut body = vec![0; head.length];
        body[..available.len()].copy_from_slice(available);
        let mut read = available.len();
        while read < body.len() {
            read += self.read(&mut body[read..], stop)?;
        }
        if stop.load(Ordering::Acquire) {
            return Err(503);
        }
        if self.started.elapsed() >= DEADLINE {
            return Err(408);
        }
        Ok(worker.dispatch(head.method, head.target, head.content_type, &body))
    }

    fn send(&mut self, response: Response, head_only: bool) -> io::Result<()> {
        let mut data = format!(
            "HTTP/1.1 {} {}\r\nContent-Type: application/json\r\nCache-Control: no-store\r\nConnection: close\r\n",
            response.status, reason(response.status)
        );
        if let Some(allowed) = response.allow {
            data.push_str(&format!("Allow: {allowed}\r\n"));
        }
        if head_only {
            data.push_str("\r\n");
        } else {
            data.push_str(&format!(
                "Content-Length: {}\r\n\r\n{}",
                response.body.len(),
                response.body
            ));
        }
        self.stream.write_all(data.as_bytes())
    }
}

fn admit(listener: TcpListener, send: mpsc::SyncSender<Job>, stop: &AtomicBool) -> io::Result<()> {
    while !stop.load(Ordering::Acquire) {
        let stream = match listener.accept() {
            Ok((stream, _)) => stream,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(2));
                continue;
            }
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::Interrupted | io::ErrorKind::ConnectionAborted
                ) =>
            {
                continue
            }
            Err(e) => return Err(e),
        };
        stream.set_nonblocking(false)?;
        stream.set_read_timeout(Some(IO_WAIT))?;
        stream.set_write_timeout(Some(IO_WAIT))?;
        let job = Job {
            stream,
            started: Instant::now(),
        };
        match send.try_send(job) {
            Ok(()) => {}
            Err(mpsc::TrySendError::Full(mut job)) => {
                let _ = job.send(Response::error(503), false);
            }
            Err(mpsc::TrySendError::Disconnected(_)) => {
                return Err(io::Error::other("service workers disconnected"));
            }
        }
    }
    Ok(())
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
    // A short burst may be queued before the OS first runs a worker.
    // Preserve the embedded API's existing one-place-per-worker limit.
    let pending = if cancel.is_some() {
        workers
    } else {
        workers.max(32)
    };
    let (send, receive) = mpsc::sync_channel::<Job>(pending);
    let receive = Mutex::new(receive);
    thread::scope(|scope| {
        for i in 0..workers {
            let mut worker = router.worker().map_err(io::Error::other)?;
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
                    let Ok(mut job) = job else { break };
                    if stop.load(Ordering::Acquire) {
                        continue;
                    }
                    let mut head_only = false;
                    let response = job
                        .receive(&mut worker, stop, &mut head_only)
                        .unwrap_or_else(Response::error);
                    if !stop.load(Ordering::Acquire) {
                        let _ = job.send(response, head_only);
                    }
                })?;
        }
        // Dropping the only sender wakes idle workers on every exit path.
        admit(listener, send, stop)
    })
}
