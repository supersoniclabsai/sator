# Fleet API

The service handles three calculations for a delivery on a 3D grid. Compile and check it with SATOR and Lean 4.36.0.

```sh
lean -DwarningAsError=true Fleet.lean
tenet prove fleet.sator
sator build fleet.sator --bind 127.0.0.1:18189 --workers 1 -o fleet
./fleet
```

Use an available loopback port above 10000. The executable reads a single HTTP/1.1 request per connection. Use the following commands in another terminal for a trip from (100, 100, 10) to (400, 500, 40).

```sh
curl -sS 'http://127.0.0.1:18189/v1/route?x=100&y=100&z=10&u=400&v=500&w=40'
curl -sS 'http://127.0.0.1:18189/v1/ready?x=100&y=100&z=10&u=400&v=500&w=40&load=100&range=2490'
curl -sS -d 'x=100&y=100&z=10&u=400&v=500&w=40&load=100&stops=5&rush=true' http://127.0.0.1:18189/v1/quote
```

| Path | Units and interpretation | Example JSON |
| --- | --- | --- |
| GET `/v1/route` | Squared straight-line distance in m² | `{"result":250900}` |
| GET `/v1/ready` | Whether range in equivalent metres covers the trip plus a reserve of 1500 | `{"result":true}` |
| POST `/v1/quote` | Illustrative price in cents | `{"result":3320}` |

Each coordinate is an unsigned number of metres between 0 and 10000. The two horizontal displacements each count once toward effort. The vertical displacement counts three times. Each gram of payload adds two equivalent metres. The payload limit is 5000 grams. The price includes 590 cents, two cents per unit of effort and 45 cents for each stop, up to 12 stops. The fifth stop adds a one-time 125 cents. Urgent deliveries add 400 cents.

Out-of-range coordinates, payloads and stop counts return zero for numeric routes and false for readiness. A zero distance is also a valid result when both points coincide. Missing fields, duplicate keys and malformed words return HTTP 400. The GET routes take query fields. POST takes `application/x-www-form-urlencoded`.

The Lean model proves bounds for the natural-number calculations, symmetry and the exact zero condition for distance, reserve properties and pricing increments. TENET separately checks five laws on the SATOR source, including zero motion, the reserve at rest and both price increments. The transport and native executable remain outside those proofs.
