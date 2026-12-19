# Waiting for HTTP connections

Each HTTP request uses a fresh connection. If a new connection arrives just after a poll, it can wait almost the entire polling interval. The [HTTP runtime](../src/service/http.rs) lets the operating system wake the listener in a server process. A library caller can also stop an idle server without opening a connection.

## Lifetimes and limits

| Entry point | Listener | Pending connections | Shutdown |
|---|---|---|---|
| `sator serve` and servers built with `sator build` | [Blocking accept](https://doc.rust-lang.org/std/net/struct.TcpListener.html#method.accept) | `max(32, workers)` | The host controls the process lifetime. |
| Rust [`Service::serve`](../src/service.rs) | Nonblocking accept with a two-millisecond sleep after an empty poll | `workers` | An external stop flag cancels admission and pending reads. The server joins its workers before returning. |

The command line defaults to four workers. Pass `--workers` to `serve` or `build` to choose a count from 1 through 64. The executable embeds that count at build time. With one worker the process can queue 32 connections even before the worker first runs.

Both modes use a [bounded channel](https://doc.rust-lang.org/std/sync/mpsc/fn.sync_channel.html). The listener calls [`try_send`](https://doc.rust-lang.org/std/sync/mpsc/struct.SyncSender.html#method.try_send) once per accepted connection and attempts an HTTP 503 response if the queue is full. Each pending job holds a socket and a timestamp. The five-second request deadline includes queue time. A worker allocates request buffers only after it takes a job.

## Evidence and limits

The [Lean model](../proof/ServiceAdmission.lean) proves that the queue keeps successful admissions in order, refuses additions when full and never contains duplicate sequence numbers. Closing it discards pending work. The queue and workers together hold at most 128 jobs. The listener can hold one more socket during handoff or rejection. The operating system's backlog, network buffers, wire delivery, response order and scheduling latency lie outside this model.

The [loopback tests](../tests/service_build.rs) hold one request open, send 16 distinct sums, fill the remaining places and wait for a 503. They then finish the first request, check every sum and send a fresh request after the queue drains. Both the command-line server and the generated executable run this test with a single worker. A separate test cancels the library server while idle and under load. Timeouts guard against hangs. The tests make no throughput claim.

```sh
cargo test --locked --lib service::
cargo test --locked --test service_build
```
