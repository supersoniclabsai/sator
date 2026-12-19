//! Build the whole service and compare raw responses with the prepared
//! MIR server. Only loopback and ephemeral ports are used.

use sator::service;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, SystemTime};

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

struct Stage(PathBuf);
impl Stage {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "sator-service-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(SystemTime::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn binary(&self) -> PathBuf {
        self.0.join(format!("app{}", std::env::consts::EXE_SUFFIX))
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

fn exchange(addr: SocketAddr, request: &[u8]) -> Vec<u8> {
    let mut socket = TcpStream::connect_timeout(&addr, WAIT).unwrap();
    socket.set_read_timeout(Some(WAIT)).unwrap();
    socket.set_write_timeout(Some(WAIT)).unwrap();
    socket.write_all(request).unwrap();
    socket.shutdown(Shutdown::Write).unwrap();
    let mut data = Vec::new();
    socket.read_to_end(&mut data).unwrap();
    data
}

#[test]
fn executable_has_no_source_dependency_and_matches_the_prepared_server() {
    let stage = Stage::new();
    let input = stage.0.join("input.sator");
    fs::write(&input, INPUT).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_sator"))
        .arg("build")
        .arg(&input)
        .args(["--bind", "127.0.0.1:0", "--workers", "2", "-o"])
        .arg(stage.binary())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fs::remove_file(input).unwrap();

    let rejected = Command::new(stage.binary()).arg("--bind").output().unwrap();
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("no arguments"));

    let mut program = Server(
        Command::new(stage.binary())
            .current_dir(&stage.0)
            .stderr(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut err = BufReader::new(program.0.stderr.take().unwrap());
    let (ready, addr) = mpsc::sync_channel(1);
    let receive = thread::spawn(move || {
        let mut line = String::new();
        err.read_line(&mut line).unwrap();
        let _ = ready.send(line);
        err
    });
    let line = addr.recv_timeout(WAIT).unwrap();
    let _err = receive.join().unwrap();
    let bound: SocketAddr = line
        .trim()
        .strip_prefix("listening on ")
        .unwrap()
        .parse()
        .unwrap();
    assert!(bound.ip().is_loopback() && bound.port() != 0);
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
