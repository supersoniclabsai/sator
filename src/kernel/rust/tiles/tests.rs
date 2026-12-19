use crate::kernel;
use std::fs;
use std::process::Command;
use std::time::SystemTime;

const PIPE: &str = "kernel def generate(i:U32, seed:U32) : U32
  return ((i + 1) * 2654435761) ^ seed
end
kernel def reduce(block:U32, data:Array(U32), width:U32) : U32
  h = 2166136261
  first = block * width
  for k in first...first + width
    h = (h ^ data[k]) * 16777619
  end
  return h
end
kernel def main(n:U32, blocks:U32, width:U32) : U32
  stream = par_map(n, generate, 71)
  pages = par_map(blocks, reduce, stream, width)
  return pages[0]
end";

fn emit(src: &str) -> String {
    kernel::parse(&[("tile.sator", src)])
        .unwrap()
        .rust("main")
        .unwrap()
}

#[test]
fn tiling_requires_one_unobserved_stream_and_relative_coordinates() {
    let selected = |src: &str| emit(src).contains("checked_mul(st_width)");
    assert!(selected(PIPE));
    let direct = PIPE.replace(
        "pages = par_map(blocks, reduce, stream, width)\n  return pages[0]",
        "return par_sum(blocks, reduce, stream, width)",
    );
    assert!(selected(&direct));
    for rejected in [
        PIPE.replace("data[k]", "data[k+1]"),
        PIPE.replace("data[k]", "data[k] + k"),
        PIPE.replace("data[k]", "data[k] + block"),
        PIPE.replace("data[k]", "data[k] + first"),
        PIPE.replace("data[k]", "data[k] + len(data)"),
        PIPE.replace("first = block", "width = width + 1\n  first = block"),
        PIPE.replace("first + width", "first + width - 1"),
        PIPE.replace("stream, width)", "stream, width + 1)"),
        PIPE.replace("par_map(blocks", "par_map(blocks + 1"),
        PIPE.replace("return pages", "stream[0] = 3\n  return pages"),
        PIPE.replace("return pages", "swap(stream, pages)\n  return pages"),
        PIPE.replace(
            "return pages",
            "if n == 0\n    return len(stream)\n  end\n  return pages",
        ),
        PIPE.replace(
            "return pages",
            "for j in 0...len(stream)\n    pages[0] = j\n  end\n  return pages",
        ),
        PIPE.replace("^ seed", "/ seed"),
        PIPE.replace("^ seed", "^ generate(i, seed)"),
    ] {
        assert!(!selected(&rejected), "{rejected}");
    }
}

const DRIVER: &str = "kernel def remember(history:Mut(U32), event:U32, value:U32) : U32
  history[0] = history[0]*10 + event
  return value
end
kernel def checked(block:U32, data:Array(U32), width:U32) : U32
  h = 0
  first = block * width
  for k in first...first + width
    h = h + 1 / (data[k] & 1)
  end
  return h
end
kernel def main(n:U32, blocks:U32, width:U32, mode:U32) : U32
  history = buffer(1,0)
  if mode == 1
    data = par_map(n, generate, 71)
    return par_sum(blocks, reduce, data, width)
  end
  if mode == 2
    stream = par_map(n, generate, 71)
    return par_sum(blocks, checked, stream, width)
  end
  sum = 0
  for r in 0...3
    b = select(r == 1, blocks, blocks - 1)
    stream = par_map(remember(history,1,n), generate, remember(history,2,71))
    pages = par_map(b, reduce, stream, width)
    for j in 0...b
      sum = sum + pages[j]
    end
  end
  return sum + history[0]
end";

fn reference(blocks: u32, width: u32) -> u32 {
    (0..blocks)
        .map(|b| {
            (b * width..(b + 1) * width).fold(2166136261u32, |h, k| {
                let word = (k + 1).wrapping_mul(2654435761) ^ 71;
                (h ^ word).wrapping_mul(16777619)
            })
        })
        .fold(0, u32::wrapping_add)
}

#[test]
fn generated_blocks_preserve_captures_fallback_and_failures() {
    let methods = PIPE.split("kernel def main").next().unwrap();
    let src = emit(&format!("{methods}{DRIVER}"));
    assert_eq!(src.matches("checked_mul(st_width)").count(), 3);
    assert!(src.contains("drop(st_slot.take())"));
    let path = std::env::temp_dir().join(format!(
        "sator-tiles-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&path).unwrap();
    let code = path.join("tile.rs");
    let exe = path.join(format!("tile{}", std::env::consts::EXE_SUFFIX));
    fs::write(&code, src).unwrap();
    let compiler = std::env::var_os("SATOR_RUSTC")
        .or_else(|| std::env::var_os("RUSTC"))
        .unwrap_or_else(|| "rustc".into());
    let build = Command::new(&compiler)
        .args([
            "--edition=2021",
            "-Dwarnings",
            "-O",
            "-Cdebug-assertions=yes",
        ])
        .arg(&code)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    for workers in ["1", "4"] {
        let run = |n: u32, blocks: u32, width: u32, mode: u32| {
            Command::new(&exe)
                .args([n, blocks, width, mode].map(|x| x.to_string()))
                .env("ROTAS_THREADS", workers)
                .output()
                .unwrap()
        };
        for (blocks, width) in [
            (1, 0),
            (4, 64),
            (64, 256),
            (67, 257),
            (2, 65536),
            (1, 65537),
        ] {
            let sum = reference(blocks, width);
            let both = reference(blocks - 1, width)
                .wrapping_mul(2)
                .wrapping_add(sum)
                .wrapping_add(121212);
            for (mode, expected) in [(0, both), (1, sum)] {
                let answer = run(blocks * width, blocks, width, mode);
                assert!(
                    answer.status.success(),
                    "{}",
                    String::from_utf8_lossy(&answer.stderr)
                );
                assert_eq!(answer.stdout, format!("{expected}\n").as_bytes());
            }
        }
        for (n, blocks, width) in [(16384, 65, 256), (65536, 65537, 65536)] {
            let failure = run(n, blocks, width, 1);
            assert!(!failure.status.success() && failure.stdout.is_empty());
            assert!(String::from_utf8_lossy(&failure.stderr).contains("index out of bounds"));
        }
        let checked = run(16384, 64, 256, 2);
        assert!(!checked.status.success() && checked.stdout.is_empty());
        assert!(String::from_utf8_lossy(&checked.stderr).contains("zero divisor"));
    }
    fs::remove_file(code).unwrap();
    super::super::tests::remove_executable(&exe);
    fs::remove_dir(path).unwrap();
}
