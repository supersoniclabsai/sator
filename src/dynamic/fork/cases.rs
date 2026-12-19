//! Common inputs for checking independent and refused call sites.
pub(crate) const FIB: &str = "net def main(n : U32) : U32
  if n < 2
    n
  else
    main(n - 1) + main(n - 2)
  end
end";

pub(crate) const TREE: &str = "net def main(depth : U32, seed : U32) : U32
  if depth == 0
    seed
  else
    left = main(depth - 1, seed * 1664525 + 1013904223)
    right = main(depth - 1, seed * 22695477 + 1)
    left - right
  end
end";

pub(crate) const PARITY: &str = "net def main(n : U32) : Bool
  if n < 2
    n == 1
  else
    main(n - 1) != main(n - 2)
  end
end";

pub(crate) const CHAIN: &str = "net def main(n : U32) : U32
  bump(bump(n))
end
net def bump(x : U32) : U32
  x + 1
end";

pub(crate) const HIGHER: &str = "net def main(n : U32) : U32
  f = ->bump()
  f.call(n)
end
net def bump(x : U32) : U32
  x + 1
end";

pub(crate) const SPIN: &str = "net def main(n : U32) : U32
  main(n) + main(n)
end";
