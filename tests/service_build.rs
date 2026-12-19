//! Build the whole service and compare raw responses with the prepared
//! MIR server. Only loopback and ephemeral ports are used.

use sator::service;
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::{Duration, Instant, SystemTime};

const INPUT: &str = r#"get "/" => zero
get "/sum" => sum
post "/sum" => sum
get "/flag" => allowed
get "/mask" => mask
get "/choose" => choose

def zero():U32
  123
end
def sum(first:U32, second:U32):U32
  first + second
end
def allowed(opened: Bool, code: U32):Bool
  opened & (code != 0)
end
def mask(x:U4):U4
  x
end
def choose(g:Bool, x:U32, y:U32):U32
  if g
    (x - y) * 7
  else
    ((x ^ y) & x) | (x + y)
  end
end
"#;

const WAIT: Duration = Duration::from_secs(5);
const GET: &[u8] = b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n";

struct Stage(PathBuf);
impl Stage {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "sator-service-{label}-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(SystemTime::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&path).unwrap();
        fs::write(path.join("input.sator"), INPUT).unwrap();
        Self(path)
    }
    fn binary(&self) -> PathBuf {
        self.0.join(format!("app{}", std::env::consts::EXE_SUFFIX))
    }

    fn build(&self, workers: &str) {
        let input = self.0.join("input.sator");
        let output = Command::new(env!("CARGO_BIN_EXE_sator"))
            .arg("build")
            .arg(&input)
            .args(["--bind", "127.0.0.1:0", "--workers", workers, "-o"])
            .arg(self.binary())
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        fs::remove_file(input).unwrap();
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        let _ = fs::remove_file(self.0.join("input.sator"));
        let _ = fs::remove_file(self.binary());
        let _ = fs::remove_dir(&self.0);
    }
}

struct Server(Child);
impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

struct Stop<'a>(&'a AtomicBool);
impl Drop for Stop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

fn connect(addr: SocketAddr) -> TcpStream {
    let socket = TcpStream::connect_timeout(&addr, WAIT).unwrap();
    socket.set_read_timeout(Some(WAIT)).unwrap();
    socket.set_write_timeout(Some(WAIT)).unwrap();
    socket
}

fn response(mut socket: &TcpStream) -> io::Result<Vec<u8>> {
    let mut data = Vec::new();
    socket.read_to_end(&mut data)?;
    Ok(data)
}

fn finish(mut socket: TcpStream, request: &[u8]) -> Vec<u8> {
    socket.write_all(request).unwrap();
    socket.shutdown(Shutdown::Write).unwrap();
    response(&socket).unwrap()
}

fn exchange(addr: SocketAddr, request: &[u8]) -> Vec<u8> {
    finish(connect(addr), request)
}

fn start(command: &mut Command) -> (Server, SocketAddr) {
    let mut program = Server(command.stderr(Stdio::piped()).spawn().unwrap());
    let mut err = BufReader::new(program.0.stderr.take().unwrap());
    let (ready, addr) = mpsc::sync_channel(1);
    let receive = thread::spawn(move || {
        let mut line = String::new();
        err.read_line(&mut line).unwrap();
        let _ = ready.send(line);
        err
    });
    let line = addr.recv_timeout(WAIT).unwrap();
    program.0.stderr = Some(receive.join().unwrap().into_inner());
    let bound: SocketAddr = line
        .trim()
        .strip_prefix("listening on ")
        .unwrap()
        .parse()
        .unwrap();
    assert!(bound.ip().is_loopback() && bound.port() != 0);
    (program, bound)
}

fn overload(addr: SocketAddr) {
    // One worker can take the unfinished request between these accepts,
    // freeing one slot. Either probe may enter the queue, but never both.
    let probes = [connect(addr), connect(addr)];
    for probe in &probes {
        probe.set_nonblocking(true).unwrap();
    }
    let deadline = Instant::now() + WAIT;
    loop {
        for probe in &probes {
            match probe.peek(&mut [0]) {
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => continue,
                Err(e) => panic!("reading overload response: {e}"),
                Ok(_) => {
                    probe.set_nonblocking(false).unwrap();
                    let reply = response(probe).unwrap();
                    assert!(reply.starts_with(b"HTTP/1.1 503 Service Unavailable\r\n"));
                    assert!(reply.ends_with(b"\r\n\r\n{\"error\":\"Service Unavailable\"}"));
                    return;
                }
            }
        }
        assert!(Instant::now() < deadline, "expected queue rejection");
        thread::yield_now();
    }
}

fn one_worker_burst(addr: SocketAddr) {
    let reference = exchange(addr, GET);
    assert!(reference.starts_with(b"HTTP/1.1 200 "));
    let mut held = connect(addr);
    held.write_all(b"GET / HTTP/1.1\r\n").unwrap();
    let mut burst = Vec::new();
    for i in 0..16 {
        let mut client = connect(addr);
        write!(
            client,
            "GET /sum?first={i}&second=1 HTTP/1.1\r\nHost: localhost\r\n\r\n"
        )
        .unwrap();
        client.shutdown(Shutdown::Write).unwrap();
        burst.push(client);
    }

    // The first 32 sockets fit even if the worker has yet to run. Wait for
    // overload before completing the first request so the burst stays queued.
    let waiting: Vec<_> = (0..15).map(|_| connect(addr)).collect();
    overload(addr);
    assert_eq!(finish(held, b"Host: localhost\r\n\r\n"), reference);
    for (i, client) in burst.iter().enumerate() {
        let reply = response(client).unwrap();
        assert!(reply.starts_with(b"HTTP/1.1 200 OK\r\n"));
        assert!(reply.ends_with(format!("\r\n\r\n{{\"result\":{}}}", i + 1).as_bytes()));
    }
    for client in waiting {
        assert_eq!(finish(client, GET), reference);
    }
    assert_eq!(exchange(addr, GET), reference);
}

#[test]
fn cli_admits_a_burst_and_recovers_after_overload() {
    let stage = Stage::new("cli");
    let (_server, addr) = start(
        Command::new(env!("CARGO_BIN_EXE_sator"))
            .current_dir(&stage.0)
            .args([
                "serve",
                "input.sator",
                "--bind",
                "127.0.0.1:0",
                "--workers",
                "1",
            ]),
    );
    one_worker_burst(addr);
}

#[test]
fn executable_admits_a_burst_and_recovers_after_overload() {
    let stage = Stage::new("burst");
    stage.build("1");
    let (_server, addr) = start(Command::new(stage.binary()).current_dir(&stage.0));
    one_worker_burst(addr);
}

#[test]
fn standalone_matcher_preserves_prefixes_aliases_and_slot_63() {
    let stage = Stage::new("wide");
    let names = (0..64)
        .map(|n| format!("field{n}:U32"))
        .collect::<Vec<_>>()
        .join(", ");
    let input = format!("get \"/sum\" => sum\nget \"/alias\" => sum\ndef sum({names}):U32\nfield1 + field10 + field63\nend\n");
    fs::write(stage.0.join("input.sator"), input).unwrap();
    stage.build("1");
    let (_program, addr) = start(Command::new(stage.binary()).current_dir(&stage.0));
    let fields = (0..64)
        .rev()
        .map(|n| format!("field{n}={n}"))
        .collect::<Vec<_>>()
        .join("&");
    let query = |path: &str, raw: &str| {
        exchange(
            addr,
            format!("GET /{path}?{raw} HTTP/1.1\r\nHost: a\r\n\r\n").as_bytes(),
        )
    };
    let ok = query("sum", &fields);
    assert!(ok.ends_with(b"{\"result\":74}"));
    let escaped = fields.replace("field63=63", "%66ield63=%36%33");
    assert_eq!(query("alias", &escaped), ok);
    for bad in [
        format!("{fields}&%66ield63=63"),
        fields.replace("field63=63&", ""),
        fields.replace("field10", "field1"),
        fields.replace("field1=", "field11x="),
        fields.replace("field10", "field10%00"),
        format!("{fields}#frag"),
    ] {
        assert!(query("sum", &bad).starts_with(b"HTTP/1.1 400 "));
    }
    assert!(query("sum/..", &fields).starts_with(b"HTTP/1.1 400 "));
    assert!(query("missing", &fields).starts_with(b"HTTP/1.1 404 "));
    assert_eq!(query("alias", &fields), ok);
}

#[test]
fn one_worker_deadline_includes_time_in_the_local_queue() {
    let stage = Stage::new("deadline");
    stage.build("1");
    let (_program, addr) = start(Command::new(stage.binary()).current_dir(&stage.0));
    let mut active = connect(addr);
    active.write_all(b"GET / HTTP/1.1\r\nHost: a\r\n").unwrap();
    // Leave this socket empty. Closing an expired socket with unread data
    // can trigger a TCP reset before the client observes the status.
    let waiting = connect(addr);
    // If the deadline were restarted when each job is claimed, the
    // second response would need another full five-second window.
    active
        .set_read_timeout(Some(Duration::from_secs(8)))
        .unwrap();
    let start = Instant::now();
    let first = response(&active).unwrap();
    assert!(first.starts_with(b"HTTP/1.1 408 "));
    assert!(start.elapsed() >= Duration::from_secs(4));
    waiting
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    assert!(response(&waiting).unwrap().starts_with(b"HTTP/1.1 408 "));
    assert!(exchange(addr, GET).ends_with(b"{\"result\":123}"));
}

#[test]
fn one_worker_completes_partial_reads_without_reusing_stale_bytes() {
    let stage = Stage::new("partial");
    stage.build("1");
    let (_program, addr) = start(Command::new(stage.binary()).current_dir(&stage.0));
    let header = |size| {
        format!("POST /sum HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/x-www-form-urlencoded\r\nContent-Length: {size}\r\n\r\n")
    };
    let expected = exchange(
        addr,
        b"GET /sum?first=40&second=2 HTTP/1.1\r\nHost: x\r\n\r\n",
    );
    assert!(expected.ends_with(b"{\"result\":42}"));
    for length in [65536, 8192, 64, 65535, 32] {
        let tail = "40&second=2";
        let body = format!("first={}{}", "0".repeat(length - 6 - tail.len()), tail);
        let mut socket = connect(addr);
        let request = header(length);
        let split = request.len() - 1;
        socket.write_all(&request.as_bytes()[..split]).unwrap();
        thread::sleep(Duration::from_millis(10));
        socket.write_all(&request.as_bytes()[split..]).unwrap();
        socket
            .write_all(&body.as_bytes()[..body.len() - 1])
            .unwrap();
        thread::sleep(Duration::from_millis(10));
        assert_eq!(finish(socket, b"2"), expected);
        // The old final byte is still in storage. EOF one byte early must fail.
        let partial = format!("{}{}", request, &body[..body.len() - 1]);
        assert!(exchange(addr, partial.as_bytes()).starts_with(b"HTTP/1.1 400 "));
        let head = exchange(addr, b"HEAD /sum HTTP/1.1\r\nHost: x\r\n\r\n");
        assert!(head.starts_with(b"HTTP/1.1 405 "));
        assert!(head.ends_with(b"Allow: GET, POST\r\n\r\n"));
    }
    assert!(exchange(addr, header(65537).as_bytes()).starts_with(b"HTTP/1.1 413 "));
    let mut split = connect(addr);
    split.write_all(b"GET / HTTP/1.1\r\n").unwrap();
    let mut waiting = connect(addr);
    waiting.write_all(GET).unwrap();
    waiting.shutdown(Shutdown::Write).unwrap();
    waiting
        .set_read_timeout(Some(Duration::from_millis(250)))
        .unwrap();
    assert!(
        matches!(waiting.read(&mut [0]), Err(e) if matches!(e.kind(), io::ErrorKind::TimedOut|io::ErrorKind::WouldBlock))
    );
    let first = finish(split, b"Host: a\r\n\r\n");
    assert!(first.ends_with(b"{\"result\":123}"));
    waiting.set_read_timeout(Some(WAIT)).unwrap();
    assert_eq!(response(&waiting).unwrap(), first);
}

#[test]
fn embedded_server_stops_without_a_wakeup_connection() {
    for busy in [false, true] {
        let service = service::compile(&[("input.sator", INPUT)]).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let stop = Arc::new(AtomicBool::new(false));
        let signal = Arc::clone(&stop);
        let guard = Stop(&stop);
        let (done, result) = mpsc::sync_channel(1);
        let server = thread::spawn(move || {
            let _ = done.send(service.serve(listener, 1, &signal));
        });
        assert!(exchange(addr, GET).starts_with(b"HTTP/1.1 200 "));
        let held = busy.then(|| connect(addr));
        if busy {
            // The library allows only one pending connection per worker.
            overload(addr);
        }
        drop(guard);
        result.recv_timeout(WAIT).unwrap().unwrap();
        server.join().unwrap();
        if let Some(client) = held {
            assert!(response(&client).unwrap().is_empty());
        }
    }
}

#[test]
fn executable_has_no_source_dependency_and_matches_the_prepared_server() {
    let stage = Stage::new("agreement");
    stage.build("2");
    let rejected = Command::new(stage.binary()).arg("--bind").output().unwrap();
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("no arguments"));

    let (_program, bound) = start(Command::new(stage.binary()).current_dir(&stage.0));
    let source = service::compile(&[("input.sator", INPUT)]).unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let reference = listener.local_addr().unwrap();
    let stop = AtomicBool::new(false);
    thread::scope(|scope| {
        let task = scope.spawn(|| source.serve(listener, 2, &stop));
        let guard = Stop(&stop);
        for (method, target, body, status) in [
            ("GET", "/", "", 200),
            ("GET", "/mask?x=18", "", 200),
            ("GET", "/sum?first=4294967295&second=1", "", 200),
            ("POST", "/sum", "second=12&first=30", 200),
            ("GET", "/flag?opened=true&code=1", "", 200),
            ("GET", "/flag?opened=false&code=1", "", 200),
            ("GET", "/choose?g=true&x=0&y=1", "", 200),
            ("GET", "/choose?g=false&y=9&x=4", "", 200),
            ("GET", "/missing", "", 404),
            ("GET", "/sum?first=1&%66irst=2&second=4", "", 400),
            ("GET", "/flag?opened=1&code=1", "", 400),
            ("GET", "/sum?first=4294967296&second=0", "", 400),
            ("POST", "/sum?first=23", "second=0", 400),
            ("HEAD", "/sum", "", 405),
            ("DELETE", "/mask", "", 405),
        ] {
            let request=format!("{method} {target} HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/x-www-form-urlencoded\r\nContent-Length: {}\r\n\r\n{body}",body.len());
            let actual = exchange(bound, request.as_bytes());
            assert_eq!(actual, exchange(reference, request.as_bytes()), "{target}");
            assert!(
                actual.starts_with(format!("HTTP/1.1 {status} ").as_bytes()),
                "{target}"
            );
        }
        for raw in [
            "GET / HTTP/1.1\r\nHost: x\r\nHost: x\r\n\r\n",
            "GET / HTTP/1.1\r\nHost: x\r\n X: y\r\n\r\n",
            "GET / HTTP/1.1\r\nHost : x\r\n\r\n",
            "POST /sum HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n",
        ] {
            let actual = exchange(bound, raw.as_bytes());
            assert_eq!(actual, exchange(reference, raw.as_bytes()));
            assert!(actual.starts_with(b"HTTP/1.1 400 "));
        }
        drop(guard);
        task.join().unwrap().unwrap();
    });
}
