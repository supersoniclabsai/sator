# HTTP request ownership and storage

A single-request HTTP service can spend more time moving sockets and preparing arguments than running a scalar handler. The generated standalone server already uses resolved native arithmetic in each handler. The embedded server reuses a prepared schedule and scratch words. Both execute the same request scanner, typed binding and response policy. Optimize those common paths before changing the handler language.

## Observations and experiment

Separate connection setup, request transmission, time to the first response data, and the remaining reads and close. On the server, measure time from acceptance to worker claim separately from parsing, dispatch and writing. Time one server on a physical core and one or sixteen closed-loop clients on three other physical cores, one new loopback HTTP/1.1 connection per request. Check every response with a separate integer oracle. Warm up first, alternate programs, record whole windows including the final drain and measure the uninstrumented programs for the final comparison. Keep the source and response corpus fixed.

An initial diagnostic on an Intel Xeon Platinum 8488C used 384 permutations of three numeric GET and POST requests. With one worker, median acceptance-to-claim time after socket setup was 2.39 microseconds for one client. At sixteen clients it was 282.61 microseconds, including time behind earlier requests. The median combined route lookup, typed binding, arithmetic and JSON construction took 0.90 and 0.85 microseconds respectively. Clock reads and periodic logging add overhead to the diagnostic. Queue delay under load includes other requests' work, so these observations alone do not estimate the speedup from removing a handoff.

## One process worker

A process with one worker can use the same thread for both admission and service. The thread waits in [blocking accept](https://doc.rust-lang.org/std/net/struct.TcpListener.html#method.accept) when idle. With no older pending job, accepting and immediately claiming the new job is equivalent to a successful push followed by a take from an empty queue. Claim the front of a nonempty queue before accepting a later job for service. No separate worker or duplicate ownership is needed for the direct path.

An unfinished request must leave opportunities for admission. Before another read after a short read or a bounded wait, poll [nonblocking accept](https://doc.rust-lang.org/std/net/struct.TcpListener.html#method.set_nonblocking) into a FIFO. Stop a poll at the first empty result, the first refusal or a fixed amount of work. A full queue keeps its contents and the listener tries to return 503 on the new socket. Return to the active request between polls. This limits the amount of admission work a busy listener can place in front of a slow sender. A blocked read has a [socket timeout](https://doc.rust-lang.org/std/net/struct.TcpStream.html#method.set_read_timeout) and the original five-second absolute deadline still includes queue time. The waiting capacity stays at 32 plus one active and at most one transient accepted socket. The operating system's backlog is separate. The time to detect overload can vary with socket waits, the active computation and scheduling.

The external cancellation API retains a separate nonblocking listener, stop checks, a pending slot per worker and scoped joins. Multi-worker processes retain the bounded channel and its current admission policy. Every path uses the same protocol and worker implementation.

An immediately claimed socket can try one [nonblocking read or write](https://doc.rust-lang.org/std/net/struct.TcpStream.html#method.set_nonblocking). A read that would block returns to admission polling and the existing timed read loop. A write that would block or succeeds only partially installs a write timeout before switching to blocking mode and sends only the unsent suffix. A failed configuration step prevents blocking I/O. No platform-specific inheritance of timeout settings is assumed. The bounds on attempts and queue capacity do not imply a wall-clock scheduling guarantee.

## Reusable and borrowed data

Only bytes returned by successful reads may enter the scanner. Limit the head search to 8192 bytes, restart at most three bytes before a newly read segment, and preserve the exact number of bytes already received after the boundary. Reject an overlong suffix before dispatch. If the declared body fits in the remaining buffer, split the head and body at the boundary and finish reading the missing portion into the tail. Use separate storage for larger legal bodies. Reuse per-worker storage across jobs. The scanner sees an exact head prefix, and the handler sees a slice of the exact declared body length. Previous contents are outside these slices after complete reads. Storage reuse provides functional isolation. It does not erase old bytes.

An exact route hit identifies a path validated at compilation. Check fragments for every target, including successful lookups. On a miss, retain the distinction between invalid paths and unknown valid paths. Check a raw field against the signature before decoding escapes. Every legal parameter name consists of unescaped identifier bytes, and every accepted raw scalar consists of digits or a Boolean spelling. A successful raw match therefore denotes the same decoded value. A failed raw match falls back to ordinary form decoding for escaped inputs. The generated program can match parameter names as complete byte patterns in declaration order, using numeric byte literals only. The in-process service uses the same slot and type semantics with a linear search. An exact match includes the length. Shared prefixes never identify shorter keys.

Signatures contain at most 64 parameters, so a 64-bit presence mask and 64 stack words cover every legal request. Reject duplicate slots, missing fields and invalid typed values. Compare against all 64 bits for arity 64 without shifting by the word width. A zero-argument call still requires an empty form. Generate JSON and headers using bounded reusable buffers where possible. Preserve error status, Allow, HEAD behavior, framing and the public response type.

The [HTTP rules](backend.md) and [admission model](service-admission.md) remain the contract. [RFC 9112 sections 2, 3 and 6](https://www.rfc-editor.org/rfc/rfc9112) describe message boundaries and request framing. [RFC 9110 section 15.6.4](https://www.rfc-editor.org/rfc/rfc9110#section-15.6.4) describes temporary service overload.

## Validation boundary

The Lean model in [ServiceThroughput.lean](../proof/ServiceThroughput.lean) covers FIFO transitions, immediate claims, work and occupancy bounds, absolute deadlines, frame slices and field presence. The socket API, actual elapsed time, allocator and machine code still require execution tests. Exercise fragmented heads and bodies, malformed input, a saturated queue behind a partial request, cancellation, the 64th slot, duplicate decoded aliases and alternating long and short requests. Require byte-for-byte agreement with prior service responses. A change to throughput alone is insufficient evidence of correctness.

## Measurements

On the same host as the diagnostic, run each implementation on CPU 8 with one worker. Run the clients on CPUs 9–11. The workload uses shuffled field names and typed values across two GET routes and one POST route. Each request gets its own TCP connection and a JSON response. Include connection setup, transmission, receipt through EOF, close and the last requests draining from each window. Retain all rounds.

| Server configuration | One client, correct replies/s | Sixteen clients, correct replies/s |
| --- | ---: | ---: |
| Previous standalone service | 24,890 | 48,785 |
| Revised binding and storage, channel handoff | 25,736 | 51,944 |
| Direct claim, timed blocking sockets | 29,273 | 63,430 |
| Direct claim, immediate attempt and timed fallback | 29,987 | 65,347 |

These are median rates from a component experiment with four balanced orderings. Each measurement used 400 ms warmup and 1,100 ms of load. The 1,493,909 measured responses all passed the independent oracle. The largest step in this progression was moving the immediate claim to the worker that accepted the connection. The last step alone was below 5% on both loads.

In a separate six-round run with 900 ms warmup and two-second measurement windows, the previous and revised services sustained 24,850 and 29,945 correct responses per second with one client. At sixteen clients the figures were 49,265 and 65,847. The revised server had a higher rate in every round at both client counts. A client placement control changed the sixteen-client rate by about 5%. These measurements describe loopback traffic on one shared host. Persistent connections, a proxy, wider-area networks, multiple workers and expensive handlers can change the balance of costs.

Run the regression checks with `cargo test --locked --lib service::` and `cargo test --locked --test service_build`. These tests check protocol and lifetime behavior independently of host speed.
