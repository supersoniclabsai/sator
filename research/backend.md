# Typed service boundary

A service associates a small set of HTTP endpoints with pure SATOR functions. Socket state and request metadata belong to the adapter. The handler receives only checked scalar arguments. This keeps proof checking and net reduction independent of the network and permits the same handler to run offline. Neither an unknown path nor a client-provided function name may dispatch to an arbitrary method.

## Routing and data

Allow a route preamble at the beginning of each input file, before the first definition or law. The grammar uses `get` or `post`, a quoted absolute path, `=>` and a method name. Require a unique method and path pair. Restrict path segments to ASCII letters, decimal digits, hyphens, underscores, periods and tildes. Reject dot segments, escapes in paths, empty interior segments, fragments and absolute URLs. Match case exactly. Limit paths to 256 bytes and bound the number of routes and the combined size of lowered handlers. Reuse the same compiled schedule for routes sharing a function.

GET consumes only the query component. POST consumes only a body of type `application/x-www-form-urlencoded`. Reject requests with both a POST query and a body. Split field pairs and name/value separators before percent decoding, as required to preserve structure by [RFC 3986 section 7.2](https://www.rfc-editor.org/rfc/rfc3986#section-7.2). Follow the [form decoding algorithm](https://url.spec.whatwg.org/#urlencoded-parsing) for plus and percent conversion. In this restricted protocol reject malformed escape sequences, undecodable values, empty pairs, duplicate names after decoding, unknown names and missing parameters. Decoded names must match the declared parameters, independent of submission order.

Use unsigned decimal digits for U32 and the exact lowercase tokens `true` and `false` for Bool. Guard every decimal step against overflow. Reject signs, exponents and whitespace. A successful response is a JSON object with one typed `result` field. The [JSON interoperability range](https://www.rfc-editor.org/rfc/rfc8259#section-6) includes every unsigned 32-bit integer. Output Boolean literals for Boolean results. Errors have fixed text and cannot reflect arbitrary request bytes.

## Transport and resource controls

The line and header scanner is shared with [standalone services](service-build.md), where agreement with [httparse](https://docs.rs/httparse/1.10.1/httparse/) is tested. Apply a strict single-request HTTP/1.1 profile. [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112) sections 3.2 and 6.3 specify Host and message length handling. [RFC 9110](https://www.rfc-editor.org/rfc/rfc9110) defines methods and status codes.

* Require CRLF lines, one nonempty valid Host and a complete head within 8192 bytes and 64 fields. Limit the request target to 2048 bytes. Reject upgrades, expectation negotiation, compressed bodies, transfer encodings, repeated framing fields and any ambiguous length.
* Require one exact decimal Content-Length for POST. Accept at most 65536 body bytes. GET has no request body. Read exactly the declared bytes and dispatch once per connection. Close after a response. Full HTTP features such as chunked decoding, persistence, TLS and protocol upgrades belong in a trusted reverse proxy.
* The [pending queue](service-admission.md) holds `max(32, workers)` connections in a server process and one per worker in the cancellable library API. The listener tries to return HTTP 503 when the queue fills. The five-second request deadline includes queue time.
* The Rust library checks the caller's stop flag while waiting for connections and during reads. On cancellation it stops accepting connections, drops waiting jobs and joins the workers before returning. An active pure handler can finish within its checked work limit.
* Test on loopback with ephemeral ports. Bind publicly only under a deliberate deployment policy including authentication, TLS, rate limiting and operational monitoring. A capacity bound is independent from scheduling fairness and wall-clock latency.

## Evidence

Model the framing decision on parsed headers, overflow-safe decimal conversion, exact binding of unique fields to typed parameter slots, dispatch to a checked function and queue accounting in Lean. Compose with the scalar checker to prove that a returned result has the declared type. Keep lexical parsing, proxy behavior, socket APIs, operating-system scheduling, exact Rust correspondence and wall-clock responsiveness explicit in the trust boundary. Check empty and duplicate field sets, percent-encoding aliases, type errors, noncanonical booleans, partial reads, overflow, ambiguous framing, overload and shutdown against the implementation.

The method table is the same pure program used for law verification. Keep the program available to the caller for proof checking before serving. A reviewed contract file remains independent of the implementation. It may repeat the route preamble to pin the entire method, path and handler mapping. Under this policy reject any missing, extra, duplicate or reassigned route, independent of declaration order. A contract with no routes protects function obligations only. A route declaration does not freeze parameter names or prove coverage of that function by a law. Serving or loading a program cannot by itself establish that any law is true.

## Repeated invocation

Prepare one immutable reduction schedule per handler and allocate one reusable word buffer per worker. The HTTP workers execute one request at a time. Sharing a schedule is safe when it cannot mutate and each call borrows the worker buffer exclusively. Size each buffer for the largest route in the table. The per-handler bound of 65536 values permits at most 256 KiB of 32-bit scratch per worker. Request buffers, response formatting, plan storage, thread stacks and the allocator require separate bounds. The scratch storage can retain previous intermediate data. This design gives functional independence of prior inputs, without a claim of zeroization.

Connect the parsed dispatch model to the reusable schedule in `proof/Service.lean`. A plan must implement the checked, call-free handler and satisfy the scratch layout preconditions. Given these premises, selection of the handler, argument binding and output value are independent of prior scratch contents. The result also covers consecutive invocations of unrelated routes. Exercise this in direct calls and through the listener. Keep network cancellation and saturation tests in place.
