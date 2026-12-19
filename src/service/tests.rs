use super::*;
use std::io::{Read, Write};
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::sync::atomic::Ordering;
use std::thread;
use std::time::{Duration, Instant};

const CODE: &str = r#"# service test
get "/v1/sum" => sum
post "/v1/sum" => sum
get "/v1/ok" => accepted
get "/" => root

def sum(x: U32, y: U32): U32
  x + y
end

def accepted(flag: Bool, limit: U32): Bool
  flag & (limit > 2)
end

def root(): U32
  9
end
"#;

const MIME: &str = "application/x-www-form-urlencoded";

#[test]
fn scanner_preserves_fields_and_matches_the_strict_http_profile() {
    fn compare(raw: &[u8]) {
        let mut prior_fields = [httparse::EMPTY_HEADER; 64];
        let mut old = httparse::Request::new(&mut prior_fields);
        let valid_endings = !raw.starts_with(b"\r\n")
            && raw.iter().enumerate().all(|(i, &c)| match c {
                b'\n' => i > 0 && raw[i - 1] == b'\r',
                b'\r' => raw.get(i + 1) == Some(&b'\n'),
                _ => true,
            });
        let prior = if valid_endings {
            match old.parse(raw) {
                Ok(httparse::Status::Complete(used)) if used == raw.len() => Ok(()),
                Err(httparse::Error::TooManyHeaders) => Err(431),
                _ => Err(400),
            }
        } else {
            Err(400)
        };
        let mut fields = [scan::Field::default(); 64];
        let parsed = scan::request(raw, &mut fields);
        assert_eq!(
            parsed.as_ref().map(|_| ()).map_err(|e| *e),
            prior,
            "{raw:?}"
        );
        if let Ok(req) = parsed {
            assert_eq!(Some(req.method), old.method);
            assert_eq!(Some(req.target), old.path);
            assert_eq!(Some(req.version), old.version);
            assert_eq!(req.fields.len(), old.headers.len());
            for (got, want) in req.fields.iter().zip(old.headers.iter()) {
                assert_eq!(got.name, want.name);
                assert_eq!(got.value, want.value);
            }
        }
    }

    let sample = b"POST /v1/sum?x=4 HTTP/1.1\r\nHost: a\r\nX-Test:\tvalue \t\r\n\r\n";
    compare(sample);
    for i in 0..sample.len() {
        compare(&sample[..i]);
        for byte in 0..=255 {
            let mut changed = *sample;
            changed[i] = byte;
            compare(&changed);
        }
    }
    for n in [0, 1, 63, 64, 65] {
        compare(format!("GET / HTTP/1.1\r\n{}\r\n", "X:\t x \r\n".repeat(n)).as_bytes());
    }
    for s in [
        "GET / HTTP/1.1\r\nX: \r\n\r\n",
        "GET / HTTP/1.1\r\n X: y\r\n\r\n",
        "GET / HTTP/1.1\r\nX: value\r\n more\r\n\r\n",
        "GET / HTTP/1.1\r\nX : y\r\n\r\n",
        "G /a?x=á HTTP/1.0\r\nX: á\r\n\r\n",
        "GET /\r\nHost: x\r\n\r\n",
        "GET / HTTP/1.1\r\n\r\ntrailing",
        "GET / HTTP/1.1\r\nHost:\r\n\r\n",
        "\r\nGET / HTTP/1.1\r\nHost: x\r\n\r\n",
        "GET  / HTTP/1.1\r\nHost: x\r\n\r\n",
        "GET / HTTP/1.1\nHost: x\n\n",
    ] {
        compare(s.as_bytes());
    }
}

#[test]
fn source_is_deterministic_and_free_of_method_or_file_names() {
    let input = CODE.replace("accepted", "hidden_method_name");
    let a = standalone(&[("private-source-name.sator", &input)], "localhost:0", 2).unwrap();
    let b = compile(&[("x", &input)])
        .unwrap()
        .standalone("127.0.0.1:0", 2)
        .unwrap();
    assert_eq!(a, b);
    for absent in [
        "private-source-name",
        "hidden_method_name",
        "httparse",
        "include_str!",
        "crate::",
        "/v1/sum",
    ] {
        assert!(!a.contains(absent), "{absent}");
    }
    assert_eq!(a.matches("fn st_").count(), 3);
    assert!(a.contains("127.0.0.1:0"));
    assert!(make().standalone("[::1]:80", 64).is_ok());
    for (bad, n) in [
        ("127.0.0.1:0", 0),
        ("127.0.0.1:0", 65),
        ("x.invalid:80", 1),
        ("localhost:+80", 1),
        ("localhost:65536", 1),
        ("127.0.0.1:80\n", 1),
    ] {
        assert!(make().standalone(bad, n).is_err());
    }
}

fn make() -> Service {
    compile(&[("service.sator", CODE)]).unwrap()
}

#[test]
fn partial_writes_resume_at_the_first_unsent_byte_with_a_timeout() {
    use std::cell::Cell;
    use std::io::{self, ErrorKind};
    struct Output<'a> {
        configured: &'a Cell<bool>,
        first: Option<std::result::Result<usize, ErrorKind>>,
        data: Vec<u8>,
    }
    impl Write for Output<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let n = match self.first.take() {
                Some(first) => first?,
                None => {
                    assert!(self.configured.get());
                    bytes.len().min(11)
                }
            };
            self.data.extend_from_slice(&bytes[..n]);
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let packet = b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\n0";
    for first in [
        Ok(0),
        Ok(1),
        Ok(30),
        Ok(packet.len()),
        Err(ErrorKind::WouldBlock),
        Err(ErrorKind::Interrupted),
        Err(ErrorKind::BrokenPipe),
    ] {
        let timed = Cell::new(false);
        let mut out = Output {
            configured: &timed,
            first: Some(first),
            data: Vec::new(),
        };
        let result = http::write_immediate(&mut out, packet, || {
            assert!(!timed.replace(true));
            Ok(())
        });
        if first == Err(ErrorKind::BrokenPipe) {
            assert_eq!(result.unwrap_err().kind(), ErrorKind::BrokenPipe);
            assert!(!timed.get());
        } else {
            result.unwrap();
            assert_eq!(out.data, packet);
            assert_eq!(timed.get(), first != Ok(packet.len()));
        }
    }
    let timed = Cell::new(false);
    let mut out = Output {
        configured: &timed,
        first: Some(Ok(2)),
        data: Vec::new(),
    };
    let failed = http::write_immediate(&mut out, packet, || Err(ErrorKind::TimedOut.into()));
    assert_eq!(failed.unwrap_err().kind(), ErrorKind::TimedOut);
    assert_eq!(out.data, &packet[..2]);
}

#[test]
fn every_parameter_slot_must_be_present_exactly_once() {
    let params = (0..64)
        .map(|i| (format!("a{i}"), Ty::U32))
        .collect::<Vec<_>>();
    let mut storage = [u32::MAX; 64];
    let mut handler = make().handlers.remove(0);
    for width in [0, 1, 2, 31, 32, 33, 63, 64] {
        handler.params = params[..width].to_vec();
        let reversed = (0..width)
            .rev()
            .map(|i| format!("a{i}={i}"))
            .collect::<Vec<_>>();
        let data = reversed.join("&");
        let args = form::bind(&handler, data.as_bytes(), &mut storage).unwrap();
        assert!(args.iter().enumerate().all(|(i, &x)| x as usize == i));
        assert_eq!(args.len(), width);
        if width != 0 {
            let fewer = reversed[1..].join("&");
            assert!(form::bind(&handler, fewer.as_bytes(), &mut storage).is_none());
            let alias = format!("{data}&%61{}=0", width - 1);
            assert!(form::bind(&handler, alias.as_bytes(), &mut storage).is_none());
        }
    }
    handler.params.push(("last".to_owned(), Ty::Bool));
    assert!(form::bind(&handler, b"last=false", &mut storage).is_none());
}

#[test]
fn escaped_keys_and_values_obey_the_same_length_and_type_limits() {
    let mut params = make().handlers.remove(0);
    params.params = vec![("x".repeat(MAX_NAME), Ty::U32), ("x".to_owned(), Ty::Bool)];
    let mut storage = [0; 64];
    let valid = format!("{}=%34%32&x=%74rue", "%78".repeat(MAX_NAME));
    assert_eq!(
        form::bind(&params, valid.as_bytes(), &mut storage),
        Some(&[42, 1][..])
    );
    for data in [
        format!("{}=42&x=true", "x".repeat(MAX_NAME + 1)),
        format!("{}=42&x=false", "%78".repeat(MAX_NAME + 1)),
        valid.replace("%34%32", "%2B42"),
        valid.replace("%34%32", "+42"),
        valid.replace("%34%32", "429496729%36"),
        valid.replace("%74rue", "%54rue"),
        valid.replace("%74rue", "tru%"),
    ] {
        assert!(form::bind(&params, data.as_bytes(), &mut storage).is_none());
    }
}

#[test]
fn worker_reuses_one_frame_across_handlers_and_rejected_requests() {
    let service = make();
    let router = service.router().unwrap();
    let mut worker = router.worker().unwrap();
    let mut second = router.worker().unwrap();
    let storage = worker.scratch.as_ptr();
    assert_ne!(second.scratch.as_ptr(), storage);
    assert!(worker.scratch.len() <= 65536);
    for i in 0..100 {
        worker.scratch.fill(u32::MAX - i);
        let sum = format!("/v1/sum?x={i}&y=7");
        assert_eq!(
            worker.dispatch("GET", &sum, None, &[]).body,
            format!("{{\"result\":{}}}", i + 7)
        );
        assert_eq!(worker.dispatch("GET", "/v1/sum?x=0", None, &[]).status, 400);
        assert_eq!(
            worker
                .dispatch("GET", "/v1/ok?flag=false&limit=7", None, &[])
                .body,
            r#"{"result":false}"#
        );
        assert_eq!(
            second.dispatch("GET", "/", None, &[]).body,
            r#"{"result":9}"#
        );
        assert_eq!(worker.scratch.as_ptr(), storage);
    }
}

#[test]
fn narrow_handler_inputs_use_the_same_mask_as_compiled_functions() {
    let s = compile(&[("service.sator", "get \"/\" => f\ndef f(x:U4):U4\nx\nend")]).unwrap();
    let r = s.router().unwrap();
    assert_eq!(
        r.dispatch("GET", "/?x=18", None, &[]).body,
        r#"{"result":2}"#
    );
}

#[test]
fn only_declared_routes_can_bind_checked_arguments() {
    let service = make();
    let r = service.router().unwrap();
    let get = |target: &str| r.dispatch("GET", target, None, &[]);
    assert_eq!(get("/").body, r#"{"result":9}"#);
    assert_eq!(get("/v1/sum?y=1&%78=4294967295").body, r#"{"result":0}"#);
    assert_eq!(get("/v1/ok?flag=true&limit=3").body, r#"{"result":true}"#);
    assert_eq!(get("/v1/ok?limit=2&flag=true").body, r#"{"result":false}"#);
    assert_eq!(get("/v1/ok?flag=1&limit=3").status, 400);
    assert_eq!(get("/sum").status, 404);
    assert_eq!(get("/v1/../sum").status, 400);
    assert_eq!(get("/v1/%73um").status, 400);
    for q in [
        "",
        "x=1",
        "x=1&x=2&y=3",
        "%78=1&x=3&y=4",
        "x=1&y=2&z=3",
        "x=4294967296&y=0",
        "x=-1&y=2",
        "x=%2B1&y=0",
        "x=0&y=",
        "x=0&y=+1",
        "x=1&y=%",
        "x==1&y=2",
        "x=1&&y=2",
        "x=1&y=2&",
        "x%26y=1&y=2",
        "x=%2531&y=2",
        "x=1&y=%FF",
        "x=1&y=2#oops",
    ] {
        let response = get(&format!("/v1/sum?{q}"));
        assert_eq!(response.status, 400, "query {q}");
        assert_eq!(response.body, r#"{"error":"Bad Request"}"#);
    }
    assert_eq!(
        r.dispatch("POST", "/v1/sum", Some(MIME), b"x=21&y=21").body,
        r#"{"result":42}"#
    );
    assert_eq!(r.dispatch("POST", "/v1/sum", None, b"x=1&y=2").status, 415);
    assert_eq!(
        r.dispatch("POST", "/v1/sum?", Some(MIME), b"x=1&y=2")
            .status,
        400
    );
    assert_eq!(r.dispatch("GET", "/", None, b"something").status, 400);
    assert_eq!(
        r.dispatch("POST", "/v1/sum", Some(MIME), &vec![0; MAX_BODY + 1])
            .status,
        413
    );
    assert_eq!(get(&"a".repeat(MAX_TARGET + 1)).status, 414);
}

#[test]
fn reviewed_routes_reject_substitution_and_omissions() {
    let methods =
        "get \"/a\" => good\npost \"/b\" => other\ndef good():U32\n1\nend\ndef other():U32\n2\nend";
    let spec = "post \"/b\" => other\nget \"/a\" => good\nlaw good_value()\ngood() == 1\nend";
    let checked = |source: &str, contract: &str| {
        compile_contract(
            &[("methods.sator", source)],
            &[("constraints.sator", contract)],
        )
    };
    checked(methods, spec).unwrap();
    assert!(checked(&methods.replace("=> good", "=> other"), spec).is_err());
    assert!(checked(&methods.replace("get ", "post "), spec).is_err());
    assert!(checked(methods, &spec.replace("/b", "/c")).is_err());
    assert!(checked(methods, &spec.replace("post \"/b\" => other\n", "")).is_err());
    assert!(checked(methods, &format!("get \"/a\" => good\n{spec}")).is_err());
}

#[test]
fn malformed_routes_and_contract_splicing_fail_early() {
    for s in [
        "get \"/\" => missing\n",
        "get \"/\" => root\nget \"/\" => root\n",
        "get \"bad\" => root\n",
        "get \"/\" => root trailing\n",
        "post \"/x//y\" => root\n",
        "post \"/x/./y\" => root\n",
        "post \"/x?y=1\" => root\n",
        "",
    ] {
        let text = format!("{s}def root():U32\n0\nend");
        assert!(compile(&[("bad.sator", &text)]).is_err(), "{s}");
    }
    let law = "law consistent(x:U32, y:U32)\nsum(x,y) == x + y\nend";
    let s = compile_contract(&[("service.sator", CODE)], &[("contracts.sator", law)]).unwrap();
    assert_eq!(s.program().laws[0].name, "consistent");
    assert!(compile_contract(&[("service.sator", CODE)], &[("bad.sator", CODE)]).is_err());
    let bad = "get \"/\" => f\ndef f(): U32\nz\nend\n";
    let error = compile(&[("bad.sator", bad)]).err().unwrap();
    assert!(error.starts_with("bad.sator:3:1:"), "{error}");
}

struct ShutdownGuard<'a>(&'a AtomicBool);

impl Drop for ShutdownGuard<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

fn server(workers: usize, test: impl FnOnce(SocketAddr)) {
    let service = make();
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let addr = listener.local_addr().unwrap();
    let stop = AtomicBool::new(false);
    thread::scope(|scope| {
        let handle = scope.spawn(|| service.serve(listener, workers, &stop));
        let guard = ShutdownGuard(&stop);
        test(addr);
        let start = Instant::now();
        drop(guard);
        handle.join().unwrap().unwrap();
        assert!(start.elapsed() < Duration::from_secs(3));
    });
}

fn connect(addr: SocketAddr) -> TcpStream {
    let t = Duration::from_secs(2);
    let stream = TcpStream::connect_timeout(&addr, t).unwrap();
    stream.set_read_timeout(Some(t)).unwrap();
    stream.set_write_timeout(Some(t)).unwrap();
    stream
}

fn send(addr: SocketAddr, chunks: &[&[u8]]) -> String {
    let mut stream = connect(addr);
    for &bytes in chunks {
        stream.write_all(bytes).unwrap();
    }
    stream.shutdown(Shutdown::Write).unwrap();
    let mut response = String::new();
    stream.read_to_string(&mut response).unwrap();
    response
}

#[test]
fn loopback_dispatch_and_strict_framing() {
    server(2, |addr| {
        let mut slow = connect(addr);
        slow.write_all(b"GET /").unwrap();
        let result = send(
            addr,
            &[
                b"POST /v1/sum HTTP/1.1\r\nHost: localhost\r\nContent-Length: 9\r\n",
                b"Content-Type: application/x-www-form-urlencoded; charset=UTF-8\r\n\r",
                b"\nx=41",
                b"&y=01",
            ],
        );
        assert!(result.starts_with("HTTP/1.1 200 "), "{result}");
        assert!(result.ends_with("\r\n\r\n{\"result\":42}"));
        assert!(result.contains("Content-Length: 13\r\n"));

        for (request, status) in [
            ("GET / HTTP/1.1\r\n\r\n",400),
            ("GET / HTTP/1.1\r\nHost: a\r\nhOSt: b\r\n\r\n",400),
            ("GET / HTTP/1.1\r\nHost: bad:abc\r\n\r\n",400),
            ("GET / HTTP/1.1\r\nHost: 127.0.0.1:8\r\n\r\n",200),
            ("GET / HTTP/1.1\r\nHost: [::1]:8000\r\n\r\n",200),
            ("GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\n\r\n",400),
            ("GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\nContent-length: 0\r\n\r\n",400),
            ("POST /v1/sum HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 0\r\n\r\n",400),
            ("POST /v1/sum HTTP/1.1\r\nHost: a\r\n\r\n",411),
            ("POST /v1/sum HTTP/1.1\r\nHost: a\r\nContent-Length: 65537\r\n\r\n",413),
            ("POST /v1/sum HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\n\r\nab",400),
            ("GET / HTTP/1.0\r\nHost: a\r\n\r\n",505),
        ] {
            let reply = send(addr, &[request.as_bytes()]);
            assert!(reply.starts_with(&format!("HTTP/1.1 {status} ")), "{request:?} {reply:?}");
        }
        let head = send(addr, &[b"HEAD / HTTP/1.1\r\nHost: x\r\n\r\n"]);
        assert!(head.starts_with("HTTP/1.1 405 "));
        assert!(head.contains("Allow: GET\r\n"));
        assert!(head.ends_with("\r\n\r\n"));
        let prefix = "GET / HTTP/1.1\r\nHost: localhost\r\nX: ";
        let large = format!("{prefix}{}", "0".repeat(8192 - prefix.len()));
        assert_eq!(large.len(), 8192);
        assert!(send(addr, &[large.as_bytes()]).starts_with("HTTP/1.1 431 "));
    });
}

#[test]
fn overload_is_bounded_and_shutdown_cancels_pending_reads() {
    let mut connected = Vec::new();
    server(1, |addr| {
        for _ in 0..8 {
            connected.push(connect(addr));
        }
        let mut rejected = 0;
        for stream in &mut connected {
            stream
                .set_read_timeout(Some(Duration::from_millis(200)))
                .unwrap();
            let mut text = String::new();
            if stream.read_to_string(&mut text).is_ok() && text.starts_with("HTTP/1.1 503 ") {
                rejected += 1;
            }
        }
        assert!(
            rejected >= 6,
            "one active and one pending socket should saturate the pool"
        );
    });
}

#[test]
fn invalid_pool_sizes_do_not_accept_connections() {
    for n in [0, 65] {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        assert!(make().serve(listener, n, &AtomicBool::new(false)).is_err());
    }
}
