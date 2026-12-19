# Meridian

Six brass and ceramic rings turn around a turbulent star above a tidal sea. Small satellites sweep past engraved meridians while the camera banks toward the horizon. The 12-second shot loops at 30 frames per second.

Every pixel comes from [meridian.sator](meridian.sator). The scene uses procedural geometry, material coordinates and light sources. It needs no models, textures or network access.

## Render

Build once with a SATOR compiler that supports `Array(U32)` kernel output. Run these commands in this directory. The included script uses only the standard library and FFmpeg with libx264.

```sh
sator build meridian.sator -o meridian
python3 render.py ./meridian still.png --frame 63
python3 render.py ./meridian Meridian.mp4
```

On Windows, build with `-o meridian.exe` and use `py render.py .\meridian.exe` in the same commands. Pick new output filenames for repeated renders. Set `ROTAS_THREADS` before launching the script to choose the CPU worker count. For a quick preview, add `--size 640 360`. The default is 1920 × 1080. Movie dimensions must be even.

## Frame format

The standalone program takes `--raw FRAME WIDTH HEIGHT`. For example, a binary-safe shell can redirect `./meridian --raw 63 1920 1080` to a file. The program emits exactly four bytes per pixel in R, G, B, A order, left to right and top to bottom, with alpha 255. The stream has no header or padding. The script transfers each complete frame to the encoder through a binary pipe. Avoid text-mode redirection.

The input frame wraps modulo 360. Render frames 0 through 359 once each to keep the loop seamless. Width must be 1–4096 and height 1–2304. An out-of-range dimension produces an empty array. The bloom passes use quarter-resolution buffers and need both dimensions to be at least four.

## How the scene works

- `engine` computes the cylinder axes, rotating reference directions, band dimensions and sphere centers at each shutter time.
- `picture` samples a rotated four-point grid. Each sample gets its own camera and object transforms across a 0.36-frame shutter interval.
- `cylinder` clips an outer quadratic interval against an axial slab and accounts for the hollow center. `closest` orders these intersections with the sphere hits.
- Secondary rays trace reflections and test shadows. Procedural surface normals, engraved material masks, atmosphere and a distant ringed planet provide depth cues. The sea uses a planar intersection with a varying shading normal.
- A bright-pass filter, two separable blurs, bilinear upsampling, highlight compression and dithering turn linear colors into the packed output. Independent pixels and filter passes use `par_map`.

## Checks

Run `lean -DwarningAsError=true Meridian.lean` with Lean 4.36.0. The six theorems in `Sator.Meridian` cover raster indexing, coordinate recovery, address uniqueness, dimension bounds, the frame period and the channel layout. They model arithmetic on natural numbers and byte channels. Optical realism, implementation correctness and the video encoder are outside their scope.

A reference run of frame 63 at 1920 × 1080 produced 8,294,400 raw bytes with SHA-256 `451b87b5bbc3f7695219719a41d0f0c509fcd8328ac16510045eb56a08bcf88a`. This checksum applies to the uncompressed RGBA frame. Encoded files can vary across platforms.
