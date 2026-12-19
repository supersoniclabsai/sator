// Embedded in generated CPU kernels. See proof/NaturalRuntime.lean.
const BASE: u32 = 1_000_000_000;
const RADIX: u64 = BASE as u64;

#[derive(Clone, PartialEq, Eq)]
pub struct Nat(Repr);

#[derive(Clone, PartialEq, Eq)]
enum Repr {
    Small(u64),
    // Little-endian base 10^9, no leading zero, value greater than u64::MAX.
    Large(Vec<u32>),
}

impl Default for Nat {
    fn default() -> Self {
        Self(Repr::Small(0))
    }
}

impl From<u32> for Nat {
    fn from(n: u32) -> Self {
        Self::from(u64::from(n))
    }
}

impl From<u64> for Nat {
    fn from(n: u64) -> Self {
        Self(Repr::Small(n))
    }
}

impl Nat {
    // The sole entry point for constructing a large value.
    fn normalize(mut digits: Vec<u32>) -> Self {
        while digits.last() == Some(&0) {
            digits.pop();
        }
        if digits.len() <= 3 {
            let word = digits.iter().rev().try_fold(0u64, |n, &d| {
                n.checked_mul(RADIX)?.checked_add(u64::from(d))
            });
            if let Some(n) = word {
                return Self::from(n);
            }
        }
        Self(Repr::Large(digits))
    }

    // A borrowed small operand fits in the caller's scratch space.
    fn digits<'a>(&'a self, scratch: &'a mut [u32; 3]) -> &'a [u32] {
        match &self.0 {
            Repr::Large(ds) => ds,
            Repr::Small(mut n) => {
                let mut len = 0;
                while n > 0 {
                    scratch[len] = (n % RADIX) as u32;
                    n /= RADIX;
                    len += 1;
                }
                &scratch[..len]
            }
        }
    }

    fn into_digits(self) -> Vec<u32> {
        match self.0 {
            Repr::Large(ds) => ds,
            Repr::Small(_) => self.digits(&mut [0; 3]).to_vec(),
        }
    }

    pub fn to_u64(&self) -> Option<u64> {
        match self.0 {
            Repr::Small(n) => Some(n),
            Repr::Large(_) => None,
        }
    }

    pub fn to_u32(&self) -> Option<u32> {
        self.to_u64()?.try_into().ok()
    }

    pub fn checked_div(&self, rhs: &Self) -> Option<Self> {
        self.div_rem(rhs).map(|(q, _)| q)
    }

    pub fn checked_rem(&self, rhs: &Self) -> Option<Self> {
        self.div_rem(rhs).map(|(_, r)| r)
    }

    fn div_rem(&self, rhs: &Self) -> Option<(Self, Self)> {
        if matches!(rhs.0, Repr::Small(0)) {
            return None;
        }
        if let (Some(a), Some(b)) = (self.to_u64(), rhs.to_u64()) {
            return Some((Self::from(a / b), Self::from(a % b)));
        }
        match self.cmp(rhs) {
            std::cmp::Ordering::Less => return Some((Self::default(), self.clone())),
            std::cmp::Ordering::Equal => return Some((Self::from(1u32), Self::default())),
            std::cmp::Ordering::Greater => {}
        }
        let Repr::Large(mut data) = self.0.clone() else {
            unreachable!("a small word cannot exceed a large divisor")
        };
        let mut scratch = [0; 3];
        let divisor = rhs.digits(&mut scratch);
        if let [d] = divisor {
            let d = u64::from(*d);
            let mut r = 0;
            for digit in data.iter_mut().rev() {
                let n = r * RADIX + u64::from(*digit);
                *digit = (n / d) as u32;
                r = n % d;
            }
            return Some((Self::normalize(data), Self::from(r)));
        }

        // The previous remainder is less than the divisor. Bringing down one
        // digit produces a window of k+1 limbs and one quotient digit.
        let k = divisor.len();
        data.push(0);
        let mut quotient = vec![0; data.len() - k];
        let mut product = vec![0; k + 1];
        let radix = u128::from(BASE);
        let prefix = u128::from(divisor[k - 1]) * radix + u128::from(divisor[k - 2]);
        for i in (0..quotient.len()).rev() {
            let window = &mut data[i..=i + k];
            let top = (u128::from(window[k]) * radix + u128::from(window[k - 1])) * radix
                + u128::from(window[k - 2]);
            let mut q = (top / prefix).min(radix - 1) as u32;
            if q == 0 {
                continue;
            }
            product.fill(0);
            product[k] = add_row(&mut product[..k], divisor, q);
            // The two-limb prefix can overestimate by at most one.
            if product.iter().rev().cmp(window.iter().rev()).is_gt() {
                q -= 1;
                subtract(&mut product, divisor);
            }
            subtract(window, &product);
            debug_assert_eq!(window[k], 0);
            quotient[i] = q;
        }
        data.truncate(k);
        Some((Self::normalize(quotient), Self::normalize(data)))
    }
}

impl Ord for Nat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering::{Greater, Less};
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => a.cmp(b),
            (Repr::Large(a), Repr::Large(b)) => a
                .len()
                .cmp(&b.len())
                .then_with(|| a.iter().rev().cmp(b.iter().rev())),
            (Repr::Small(_), Repr::Large(_)) => Less,
            (Repr::Large(_), Repr::Small(_)) => Greater,
        }
    }
}

impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl std::str::FromStr for Nat {
    type Err = &'static str;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s.is_empty() || !s.as_bytes().iter().all(u8::is_ascii_digit) {
            return Err("expected unsigned decimal digits for Nat");
        }
        let s = s.trim_start_matches('0');
        if s.is_empty() {
            return Ok(Self::default());
        }
        if let Ok(word) = s.parse::<u64>() {
            return Ok(Self::from(word));
        }
        let digits = s
            .as_bytes()
            .rchunks(9)
            .map(|chunk| {
                chunk
                    .iter()
                    .fold(0u32, |n, &byte| n * 10 + u32::from(byte - b'0'))
            })
            .collect();
        Ok(Self::normalize(digits))
    }
}

impl std::fmt::Display for Nat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.0 {
            Repr::Small(n) => write!(f, "{n}"),
            Repr::Large(ds) => {
                let (head, rest) = ds.split_last().expect("nonempty Nat");
                write!(f, "{head}")?;
                for d in rest.iter().rev() {
                    write!(f, "{d:09}")?;
                }
                Ok(())
            }
        }
    }
}

impl std::fmt::Debug for Nat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, f)
    }
}

impl std::ops::Add for Nat {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.to_u64(), rhs.to_u64()) {
            if let Some(n) = a.checked_add(b) {
                return Self::from(n);
            }
        }
        let (lhs, rhs) = if self < rhs { (rhs, self) } else { (self, rhs) };
        let mut out = lhs.into_digits();
        let mut scratch = [0; 3];
        let mut carry = 0;
        let other = rhs.digits(&mut scratch);
        for (i, d) in out.iter_mut().enumerate() {
            if i >= other.len() && carry == 0 {
                break;
            }
            let sum = *d + other.get(i).copied().unwrap_or(0) + carry;
            carry = u32::from(sum >= BASE);
            *d = sum - carry * BASE;
        }
        if carry != 0 {
            out.push(carry);
        }
        Self::normalize(out)
    }
}

fn subtract(out: &mut [u32], rhs: &[u32]) {
    let mut borrow = 0;
    for (i, digit) in out.iter_mut().enumerate() {
        if i >= rhs.len() && borrow == 0 {
            break;
        }
        let amount = rhs.get(i).copied().unwrap_or(0) + borrow;
        borrow = u32::from(*digit < amount);
        *digit = *digit + borrow * BASE - amount;
    }
    debug_assert_eq!(borrow, 0);
}

impl std::ops::Sub for Nat {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.to_u64(), rhs.to_u64()) {
            return Self::from(a.saturating_sub(b));
        }
        if self <= rhs {
            return Self::default();
        }
        let mut out = self.into_digits();
        subtract(&mut out, rhs.digits(&mut [0; 3]));
        Self::normalize(out)
    }
}

// Every intermediate is at most (BASE-1)^2 + 2*(BASE-1).
fn add_row(out: &mut [u32], rhs: &[u32], factor: u32) -> u32 {
    let mut carry = 0;
    for (slot, &digit) in out.iter_mut().zip(rhs) {
        let total = u64::from(*slot) + u64::from(factor) * u64::from(digit) + carry;
        *slot = (total % RADIX) as u32;
        carry = total / RADIX;
    }
    carry as u32
}

impl std::ops::Mul for Nat {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.to_u64(), rhs.to_u64()) {
            if let Some(n) = a.checked_mul(b) {
                return Self::from(n);
            }
        }
        let (lhs, rhs) = if self < rhs { (rhs, self) } else { (self, rhs) };
        if let Some(factor) = rhs.to_u64().filter(|n| *n < RADIX) {
            if factor == 0 {
                return Self::default();
            }
            if factor == 1 {
                return lhs;
            }
            let mut digits = lhs.into_digits();
            let mut carry = 0;
            for digit in &mut digits {
                let total = factor * u64::from(*digit) + carry;
                *digit = (total % RADIX) as u32;
                carry = total / RADIX;
            }
            if carry != 0 {
                digits.push(carry as u32);
            }
            return Self::normalize(digits);
        }
        let mut x = [0; 3];
        let mut y = [0; 3];
        let a = lhs.digits(&mut x);
        let b = rhs.digits(&mut y);
        let mut result = vec![0; a.len() + b.len()];
        for (i, &factor) in b.iter().enumerate() {
            if factor != 0 {
                result[i + a.len()] = add_row(&mut result[i..i + a.len()], a, factor);
            }
        }
        Self::normalize(result)
    }
}

impl std::ops::Div for Nat {
    type Output = Self;

    fn div(self, rhs: Self) -> Self {
        self.checked_div(&rhs).expect("Nat division by zero")
    }
}

impl std::ops::Rem for Nat {
    type Output = Self;

    fn rem(self, rhs: Self) -> Self {
        self.checked_rem(&rhs).expect("Nat remainder by zero")
    }
}
