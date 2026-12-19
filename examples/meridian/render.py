"""Connect the SATOR renderer to FFmpeg without redrawing or filtering any frame."""
import argparse
from pathlib import Path
import subprocess
import sys


def frame(program, index, width, height):
    data = subprocess.check_output(
        [program, "--raw", str(index), str(width), str(height)]
    )
    size = width * height * 4
    if len(data) != size:
        raise ValueError(f"Frame {index} returned {len(data)} bytes, expected {size}")
    return data


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("program", type=Path, help="Path to the compiled Meridian program")
    cli.add_argument("output", type=Path, help="New .mp4 movie or .png still")
    cli.add_argument("--frame", type=int, help="Render a single frame to a PNG")
    cli.add_argument("--size", type=int, nargs=2, default=(1920, 1080),
                     metavar=("WIDTH", "HEIGHT"))
    args = cli.parse_args()
    width, height = args.size
    if not (1 <= width <= 4096 and 1 <= height <= 2304):
        cli.error("Size must fit within 1 x 1 and 4096 x 2304")
    program = args.program.resolve()
    if not program.is_file():
        cli.error(f"Missing program {program}")
    if args.output.exists():
        cli.error(f"Output already exists at {args.output}")

    cmd = ["ffmpeg", "-v", "error", "-n", "-f", "rawvideo", "-pixel_format", "rgba",
           "-s", f"{width}x{height}", "-framerate", "30", "-i", "pipe:0", "-an"]
    if args.frame is not None:
        if not 0 <= args.frame < 360 or args.output.suffix.lower() != ".png":
            cli.error("A still needs a frame from 0 to 359 and a .png output")
        pixels = frame(program, args.frame, width, height)
        cmd += ["-frames:v", "1", "-pix_fmt", "rgb24", args.output]
        subprocess.run(cmd, input=pixels, check=True)
        return

    if width % 2 or height % 2 or args.output.suffix.lower() != ".mp4":
        cli.error("A movie needs even dimensions and an .mp4 output")
    cmd += [
        "-c:v", "libx264", "-crf", "15", "-preset", "slow", "-threads", "3",
        "-vf", "scale=out_color_matrix=bt709:out_range=tv,format=yuv420p",
        "-colorspace", "bt709", "-color_trc", "bt709", "-color_primaries", "bt709",
        "-movflags", "+faststart", "-metadata", "title=Meridian", args.output,
    ]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE) as video:
        for index in range(360):
            video.stdin.write(frame(program, index, width, height))
            if (index + 1) % 30 == 0:
                print(f"{index + 1} / 360 frames", file=sys.stderr, flush=True)
        video.stdin.close()
        status = video.wait()
        if status:
            raise subprocess.CalledProcessError(status, cmd)


if __name__ == "__main__":
    main()
