//! Exact arbitrary-precision rational and modular verification suite for:
//!   1. The Closed-Form Truncated-Exponential Theorem:
//!        G(X) = sum_{n>=0} (-1)^n a_{n p} X^n == exp_{<p}(w_p X + rho(X)) (mod X^p)
//!   2. Avitabile-Mattarei Conjecture 3 (Indag. Math. 35 (2024), arXiv:2308.16034):
//!        sum_{r=0}^k (-1)^r r a_{r p} a_{(k-r) p} == B_{p-k} / k (mod p)  for 1 < k < p
//!   3. All equivalent polynomial congruences (8), (9), (10), (12), the block-polynomial
//!      sub-mod-p^2 Bernoulli formula, Emma Lehmer's congruence (7), Avitabile-Mattarei's
//!      functional equation (16), and explicit formulas for a_{2p}, a_{3p}, a_{4p}, a_{5p},
//!      a_{6p}, a_{7p}, a_{8p}, and a_{9p} across all odd primes p in {3, 5, 7, 11, 13, 17, 19}.

use std::cmp::Ordering;
use std::fmt;

const BASE: u64 = 1_000_000_000;

#[derive(Clone, PartialEq, Eq)]
struct BigUint {
    limbs: Vec<u32>, // little-endian base 10^9, no trailing zeros
}

impl BigUint {
    fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    fn one() -> Self {
        Self { limbs: vec![1] }
    }

    fn from_u64(mut v: u64) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % BASE) as u32);
            v /= BASE;
        }
        Self { limbs }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn cmp_val(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for i in (0..self.limbs.len()).rev() {
                    match self.limbs[i].cmp(&other.limbs[i]) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    fn add(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut limbs = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let a = self.limbs.get(i).copied().unwrap_or(0) as u64;
            let b = other.limbs.get(i).copied().unwrap_or(0) as u64;
            let s = a + b + carry;
            limbs.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            limbs.push(carry as u32);
        }
        Self { limbs }
    }

    // Assumes self >= other
    fn sub(&self, other: &Self) -> Self {
        debug_assert!(self.cmp_val(other) != Ordering::Less);
        let mut limbs = Vec::with_capacity(self.limbs.len());
        let mut borrow: i64 = 0;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = other.limbs.get(i).copied().unwrap_or(0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            limbs.push(d as u32);
        }
        let mut res = Self { limbs };
        res.trim();
        res
    }

    fn mul_u64(&self, m: u64) -> Self {
        if self.is_zero() || m == 0 {
            return Self::zero();
        }
        if m >= BASE {
            return self.mul(&Self::from_u64(m));
        }
        let mut limbs = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u64 = 0;
        for &limb in &self.limbs {
            let prod = (limb as u64) * m + carry;
            limbs.push((prod % BASE) as u32);
            carry = prod / BASE;
        }
        if carry > 0 {
            limbs.push(carry as u32);
        }
        Self { limbs }
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut limbs = vec![0u32; self.limbs.len() + other.limbs.len()];
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as u64;
            let mut carry: u64 = 0;
            for j in 0..other.limbs.len() {
                let cur = limbs[i + j] as u64 + a * (other.limbs[j] as u64) + carry;
                limbs[i + j] = (cur % BASE) as u32;
                carry = cur / BASE;
            }
            if carry > 0 {
                limbs[i + other.limbs.len()] += carry as u32;
            }
        }
        let mut res = Self { limbs };
        res.trim();
        res
    }

    fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        assert!(d > 0 && d < BASE);
        let mut q = vec![0u32; self.limbs.len()];
        let mut rem: u64 = 0;
        for i in (0..self.limbs.len()).rev() {
            let cur = rem * BASE + (self.limbs[i] as u64);
            q[i] = (cur / d) as u32;
            rem = cur % d;
        }
        let mut quot = Self { limbs: q };
        quot.trim();
        (quot, rem)
    }

    // Knuth schoolbook division with binary-searched limb quotient in [0, BASE - 1]
    fn div_rem(&self, d: &Self) -> (Self, Self) {
        assert!(!d.is_zero());
        match self.cmp_val(d) {
            Ordering::Less => return (Self::zero(), self.clone()),
            Ordering::Equal => return (Self::one(), Self::zero()),
            Ordering::Greater => {}
        }
        if d.limbs.len() == 1 {
            let (q, r) = self.div_rem_u64(d.limbs[0] as u64);
            return (q, Self::from_u64(r));
        }
        let mut q_limbs = vec![0u32; self.limbs.len()];
        let mut rem = Self::zero();
        for i in (0..self.limbs.len()).rev() {
            if !rem.is_zero() {
                rem.limbs.insert(0, self.limbs[i]);
            } else if self.limbs[i] != 0 {
                rem.limbs.push(self.limbs[i]);
            }
            if rem.cmp_val(d) == Ordering::Less {
                continue;
            }
            let mut lo: u32 = 1;
            let mut hi: u32 = (BASE - 1) as u32;
            let mut best: u32 = 1;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = d.mul_u64(mid as u64);
                match prod.cmp_val(&rem) {
                    Ordering::Equal => {
                        best = mid;
                        break;
                    }
                    Ordering::Less => {
                        best = mid;
                        lo = mid + 1;
                    }
                    Ordering::Greater => {
                        hi = mid - 1;
                    }
                }
            }
            q_limbs[i] = best;
            rem = rem.sub(&d.mul_u64(best as u64));
        }
        let mut quot = Self { limbs: q_limbs };
        quot.trim();
        (quot, rem)
    }

    fn gcd(mut a: Self, mut b: Self) -> Self {
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b);
            a = b;
            b = r;
        }
        a
    }
}

impl fmt::Debug for BigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let n = self.limbs.len();
        write!(f, "{}", self.limbs[n - 1])?;
        for i in (0..(n - 1)).rev() {
            write!(f, "{:09}", self.limbs[i])?;
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct BigInt {
    neg: bool, // false for >= 0, true for < 0 (zero always has neg = false)
    mag: BigUint,
}

impl BigInt {
    fn zero() -> Self {
        Self { neg: false, mag: BigUint::zero() }
    }

    fn one() -> Self {
        Self { neg: false, mag: BigUint::one() }
    }

    fn from_i64(v: i64) -> Self {
        if v == 0 {
            Self::zero()
        } else if v < 0 {
            Self { neg: true, mag: BigUint::from_u64(v.unsigned_abs()) }
        } else {
            Self { neg: false, mag: BigUint::from_u64(v as u64) }
        }
    }

    fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    fn neg_val(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self { neg: !self.neg, mag: self.mag.clone() }
        }
    }

    fn add(&self, other: &Self) -> Self {
        if self.neg == other.neg {
            let mag = self.mag.add(&other.mag);
            let neg = if mag.is_zero() { false } else { self.neg };
            Self { neg, mag }
        } else {
            match self.mag.cmp_val(&other.mag) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => Self { neg: self.neg, mag: self.mag.sub(&other.mag) },
                Ordering::Less => Self { neg: other.neg, mag: other.mag.sub(&self.mag) },
            }
        }
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg_val())
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: self.neg ^ other.neg,
                mag: self.mag.mul(&other.mag),
            }
        }
    }

    fn rem_euclid_u64(&self, p: u64) -> u64 {
        let (_, r) = self.mag.div_rem_u64(p);
        if !self.neg || r == 0 {
            r
        } else {
            p - r
        }
    }

    fn div_exact_u64(&self, p: u64) -> Option<Self> {
        let (q, r) = self.mag.div_rem_u64(p);
        if r != 0 {
            None
        } else if q.is_zero() {
            Some(Self::zero())
        } else {
            Some(Self { neg: self.neg, mag: q })
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct BigRat {
    num: BigInt,
    den: BigUint, // always > 0 and coprime to |num|
}

impl BigRat {
    fn zero() -> Self {
        Self { num: BigInt::zero(), den: BigUint::one() }
    }

    fn one() -> Self {
        Self { num: BigInt::one(), den: BigUint::one() }
    }

    fn from_i64(v: i64) -> Self {
        Self { num: BigInt::from_i64(v), den: BigUint::one() }
    }

    fn new(num: BigInt, den: BigUint) -> Self {
        assert!(!den.is_zero());
        if num.is_zero() {
            return Self::zero();
        }
        let g = BigUint::gcd(num.mag.clone(), den.clone());
        let (q_num, _) = num.mag.div_rem(&g);
        let (q_den, _) = den.div_rem(&g);
        Self {
            num: BigInt { neg: num.neg, mag: q_num },
            den: q_den,
        }
    }

    fn add(&self, other: &Self) -> Self {
        let n1 = self.num.mul(&BigInt { neg: false, mag: other.den.clone() });
        let n2 = other.num.mul(&BigInt { neg: false, mag: self.den.clone() });
        Self::new(n1.add(&n2), self.den.mul(&other.den))
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&Self { num: other.num.neg_val(), den: other.den.clone() })
    }

    fn mul(&self, other: &Self) -> Self {
        Self::new(self.num.mul(&other.num), self.den.mul(&other.den))
    }

    fn div(&self, other: &Self) -> Self {
        assert!(!other.num.is_zero());
        let sign = self.num.neg ^ other.num.neg;
        let num_mag = self.num.mag.mul(&other.den);
        let den_mag = self.den.mul(&other.num.mag);
        let num = if num_mag.is_zero() {
            BigInt::zero()
        } else {
            BigInt { neg: sign, mag: num_mag }
        };
        Self::new(num, den_mag)
    }

    fn is_p_integral(&self, p: u64) -> bool {
        self.den.div_rem_u64(p).1 != 0
    }

    fn to_zmod(&self, p: u64) -> u64 {
        let d_mod = self.den.div_rem_u64(p).1;
        assert!(d_mod != 0, "Denominator divisible by p={}!", p);
        let n_mod = self.num.rem_euclid_u64(p);
        (n_mod * mod_inv(d_mod, p)) % p
    }
}

fn mod_pow(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64;
    a %= m;
    while e > 0 {
        if e & 1 == 1 {
            r = ((r as u128 * a as u128) % (m as u128)) as u64;
        }
        a = ((a as u128 * a as u128) % (m as u128)) as u64;
        e >>= 1;
    }
    r
}

fn mod_inv(a: u64, p: u64) -> u64 {
    assert!(a % p != 0);
    mod_pow(a % p, p - 2, p)
}

fn mod_add(a: u64, b: u64, p: u64) -> u64 {
    (a + b) % p
}

fn mod_sub(a: u64, b: u64, p: u64) -> u64 {
    (a + p - (b % p)) % p
}

fn mod_mul(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % (p as u128)) as u64
}

/// Compute exact rational Bernoulli numbers B_0, B_1, ..., B_{max_n} (with B_1 = -1/2)
fn exact_bernoulli(max_n: usize) -> Vec<BigRat> {
    let mut b = vec![BigRat::zero(); max_n + 1];
    b[0] = BigRat::one();
    for n in 1..=max_n {
        let m = n + 1;
        // sum_{k=0}^{m-1} binom(m, k) B_k = 0  for m >= 2
        let mut sum = BigRat::zero();
        let mut binom = BigUint::one();
        for k in 0..n {
            let term = BigRat {
                num: BigInt { neg: false, mag: binom.clone() },
                den: BigUint::one(),
            }
            .mul(&b[k]);
            sum = sum.add(&term);
            binom = binom.mul_u64((m - k) as u64).div_rem_u64((k + 1) as u64).0;
        }
        let neg_sum = BigRat::zero().sub(&sum);
        b[n] = neg_sum.div(&BigRat::from_i64(m as i64));
    }
    b
}

/// Compute exact rational Artin-Hasse coefficients u_0, ..., u_N via Kanesaka-Sekiguchi Eq. (3)
fn exact_artin_hasse_recursion(p: usize, max_n: usize) -> Vec<BigRat> {
    let mut u = vec![BigRat::zero(); max_n + 1];
    u[0] = BigRat::one();
    for n in 1..=max_n {
        let mut sum = BigRat::zero();
        let mut pi = 1usize;
        while pi <= n {
            sum = sum.add(&u[n - pi]);
            if pi > max_n / p {
                break;
            }
            pi *= p;
        }
        u[n] = sum.div(&BigRat::from_i64(n as i64));
    }
    u
}

/// Compute exact rational u_n for n < p^3 via combinatorial formula Eq. (2):
///   n = k_0 + k_1 p + k_2 p^2  (sufficient for all n <= (p-1)p < p^2!)
fn exact_artin_hasse_combinatorial_lt_p2(p: usize, n: usize, fact: &[BigUint]) -> BigRat {
    assert!(n < p * p);
    let mut sum = BigRat::zero();
    let mut p_pow = BigUint::one();
    let pu = p as u64;
    for k1 in 0..=(n / p) {
        let k0 = n - k1 * p;
        let den = fact[k0].mul(&fact[k1]).mul(&p_pow);
        sum = sum.add(&BigRat::new(BigInt::one(), den));
        p_pow = p_pow.mul_u64(pu);
    }
    sum
}

/// Polynomial operations over Z[T]
fn poly_int_mul_linear(poly: &[BigInt], c: i64) -> Vec<BigInt> {
    let mut out = vec![BigInt::zero(); poly.len() + 1];
    let c_bi = BigInt::from_i64(c);
    for (i, coeff) in poly.iter().enumerate() {
        out[i] = out[i].add(&coeff.mul(&c_bi));
        out[i + 1] = out[i + 1].add(coeff);
    }
    out
}

fn poly_int_shift_plus_one(poly: &[BigInt]) -> Vec<BigInt> {
    let d = poly.len();
    let mut out = vec![BigInt::zero(); d];
    let mut pow_t_plus_1 = vec![BigInt::one()];
    for coeff in poly {
        for (i, c) in pow_t_plus_1.iter().enumerate() {
            out[i] = out[i].add(&coeff.mul(c));
        }
        pow_t_plus_1 = poly_int_mul_linear(&pow_t_plus_1, 1);
    }
    out
}

/// Polynomial operations over F_p[X] truncated modulo X^m
fn poly_mod_mul_trunc(a: &[u64], b: &[u64], p: u64, trunc: usize) -> Vec<u64> {
    let mut out = vec![0u64; trunc];
    for i in 0..a.len().min(trunc) {
        if a[i] == 0 {
            continue;
        }
        for j in 0..b.len().min(trunc - i) {
            out[i + j] = mod_add(out[i + j], mod_mul(a[i], b[j], p), p);
        }
    }
    out
}

fn poly_mod_mul_full(a: &[u64], b: &[u64], p: u64) -> Vec<u64> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    poly_mod_mul_trunc(a, b, p, a.len() + b.len() - 1)
}

fn poly_mod_deriv(a: &[u64], p: u64) -> Vec<u64> {
    if a.len() <= 1 {
        return vec![0];
    }
    let mut out = vec![0u64; a.len() - 1];
    for i in 1..a.len() {
        out[i - 1] = mod_mul(a[i], (i as u64) % p, p);
    }
    out
}

fn poly_mod_shift(poly: &[u64], c: u64, p: u64) -> Vec<u64> {
    let n = poly.len();
    let mut out = vec![0u64; n];
    let mut pow = vec![1u64];
    let lin = vec![c % p, 1u64];
    for &coeff in poly {
        for (i, &pv) in pow.iter().enumerate() {
            out[i] = mod_add(out[i], mod_mul(coeff, pv, p), p);
        }
        pow = poly_mod_mul_full(&pow, &lin, p);
    }
    out
}

fn verify_prime(p: usize) {
    let pu = p as u64;
    let max_n = (p - 1) * p;

    // Precompute exact factorials up to max_n
    let mut fact = vec![BigUint::one(); max_n + 1];
    for i in 1..=max_n {
        fact[i] = fact[i - 1].mul_u64(i as u64);
    }

    // 1. Exact rational Artin-Hasse coefficients via (3) and (2), and p-integrality check
    let u = exact_artin_hasse_recursion(p, max_n);
    assert_eq!(u[1], BigRat::one());
    let mut a_all = vec![0u64; max_n + 1];
    for n in 0..=max_n {
        let u_comb = exact_artin_hasse_combinatorial_lt_p2(p, n, &fact);
        assert_eq!(u[n], u_comb, "Eq.(2) vs Eq.(3) mismatch at p={} n={}", p, n);
        assert!(u[n].is_p_integral(pu), "u_n not p-integral at p={} n={}", p, n);
        a_all[n] = u[n].to_zmod(pu);
    }
    let a_rp: Vec<u64> = (0..p).map(|r| a_all[r * p]).collect();

    // 2. Exact Bernoulli numbers B_0, ..., B_{p-1} (check B_1 = -1/2) and Lehmer's congruence (7)
    let bern = exact_bernoulli(p - 1);
    assert_eq!(
        bern[1],
        BigRat::new(BigInt::from_i64(-1), BigUint::from_u64(2)),
        "B_1 convention must be -1/2"
    );
    let mut b_mod = vec![0u64; p];
    for n in 0..=(p - 2) {
        assert!(bern[n].is_p_integral(pu), "B_{} not p-integral for p={}", n, p);
        b_mod[n] = bern[n].to_zmod(pu);
    }

    // Wilson quotient w_p = ((p-1)! + 1) / p
    let fact_p1_plus_1 = fact[p - 1].add(&BigUint::one());
    let (wp_big, wp_rem) = fact_p1_plus_1.div_rem_u64(pu);
    assert_eq!(wp_rem, 0, "Wilson theorem failed at p={}", p);
    let wp = wp_big.div_rem_u64(pu).1;
    assert_eq!(a_rp[1], mod_sub(0, wp, pu), "a_p != -w_p at p={}", p);

    // Lehmer's congruence (7): (1 + p B_{p-1}) / p == w_p + 1 (mod p)
    let p_rat = BigRat::from_i64(p as i64);
    let lehmer_q = BigRat::one().add(&p_rat.mul(&bern[p - 1])).div(&p_rat);
    assert!(lehmer_q.is_p_integral(pu), "Lehmer quotient not p-integral at p={}", p);
    assert_eq!(
        lehmer_q.to_zmod(pu),
        mod_add(wp, 1, pu),
        "Lehmer congruence (7) failed at p={}",
        p
    );

    // 3. Exact rising-factorial block polynomial P(T) = prod_{t=1}^{p-1} (T + t) in Z[T]
    let mut block_p = vec![BigInt::one()];
    for t in 1..p {
        block_p = poly_int_mul_linear(&block_p, t as i64);
    }
    assert_eq!(block_p.len(), p);

    // Verify telescoping identity (T + 1) P(T + 1) - T P(T) = p P(T) in Z[T]
    let p_shifted = poly_int_shift_plus_one(&block_p);
    let lhs_part1 = poly_int_mul_linear(&p_shifted, 1);
    let lhs_part2 = poly_int_mul_linear(&block_p, 0);
    let p_bi = BigInt::from_i64(p as i64);
    for deg in 0..=p {
        let diff = lhs_part1[deg].sub(&lhs_part2[deg]);
        let expected = if deg < p {
            p_bi.mul(&block_p[deg])
        } else {
            BigInt::zero()
        };
        assert_eq!(diff, expected, "Telescoping identity failed at p={} deg={}", p, deg);
    }

    // Verify A_0 = -1 + p w_p, A_{p-1} = 1, and b_u == (-1)^u B_{p-1-u} / (u + 1) (mod p)
    let expected_a0 = BigInt { neg: false, mag: wp_big }.mul(&p_bi).sub(&BigInt::one());
    assert_eq!(block_p[0], expected_a0);
    assert_eq!(block_p[p - 1], BigInt::one());
    for u_idx in 1..=(p - 2) {
        let b_int = block_p[u_idx]
            .div_exact_u64(pu)
            .expect("Interior blockPoly coeff not divisible by p");
        let b_u_mod = b_int.rem_euclid_u64(pu);
        let sign = if u_idx % 2 == 0 { 1u64 } else { pu - 1 };
        let rhs = mod_mul(
            mod_mul(sign, b_mod[p - 1 - u_idx], pu),
            mod_inv((u_idx + 1) as u64, pu),
            pu,
        );
        assert_eq!(b_u_mod, rhs, "b_u Bernoulli formula failed at p={} u={}", p, u_idx);
    }

    // 4. Build gamma(X), rho(X), £_1(X), and verify functional equation (16) & £_1(1 + Z)
    let mut gamma = vec![0u64; p];
    let mut rho = vec![0u64; p];
    let mut pound1 = vec![0u64; p];
    for n in 1..=(p - 2) {
        let inv_n = mod_inv(n as u64, pu);
        gamma[p - n] = mod_mul(b_mod[n], inv_n, pu);
        rho[p - n] = mod_mul(gamma[p - n], inv_n, pu);
    }
    for k in 1..p {
        pound1[k] = mod_inv(k as u64, pu);
    }

    // Functional equation (16): gamma(X - 1) - gamma(X) == £_1(X) + X^{p-1} - w_p - 1 in F_p[X]
    let gamma_xm1 = poly_mod_shift(&gamma, pu - 1, pu);
    for deg in 0..p {
        let lhs = mod_sub(gamma_xm1[deg], gamma[deg], pu);
        let mut rhs = pound1[deg];
        if deg == p - 1 {
            rhs = mod_add(rhs, 1, pu);
        }
        if deg == 0 {
            rhs = mod_sub(rhs, mod_add(wp, 1, pu), pu);
        }
        assert_eq!(lhs, rhs, "Functional eq (16) failed at p={} deg={}", p, deg);
    }

    // Verify £_1(1 + Z) == - sum_{k=1}^{p-1} (-1)^{k-1} Z^k / k in F_p[Z]
    let pound1_one_plus_z = poly_mod_shift(&pound1, 1, pu);
    assert_eq!(pound1_one_plus_z[0], 0);
    for k in 1..p {
        let sign = if (k - 1) % 2 == 0 { 1u64 } else { pu - 1 };
        let expected = mod_sub(0, mod_mul(sign, mod_inv(k as u64, pu), pu), pu);
        assert_eq!(
            pound1_one_plus_z[k], expected,
            "£_1(1+Z) = -log_<p(1+Z) failed at p={} k={}",
            p, k
        );
    }

    // 5. Verify Main Theorem 1: G(X) == exp_{<p}(w_p X + rho(X)) (mod X^p)
    let g_poly: Vec<u64> = (0..p)
        .map(|n| if n % 2 == 0 { a_rp[n] } else { mod_sub(0, a_rp[n], pu) })
        .collect();
    let g_neg_poly: Vec<u64> = a_rp.clone();

    let mut f_arg = rho.clone();
    f_arg[1] = mod_add(f_arg[1], wp, pu);

    let mut exp_f = vec![0u64; p];
    exp_f[0] = 1;
    let mut f_pow = vec![0u64; p];
    f_pow[0] = 1;
    let mut m_fact = 1u64;
    for m in 1..p {
        m_fact = mod_mul(m_fact, m as u64, pu);
        f_pow = poly_mod_mul_trunc(&f_pow, &f_arg, pu, p);
        let inv_mf = mod_inv(m_fact, pu);
        for deg in 0..p {
            exp_f[deg] = mod_add(exp_f[deg], mod_mul(f_pow[deg], inv_mf, pu), pu);
        }
    }
    assert_eq!(g_poly, exp_f, "Main Theorem 1 failed at p={}", p);

    // 6. Verify Proposition 2 (k < p): G(X) G(-X) == 1 - X^{p-1} (mod X^p)
    let g_prod = poly_mod_mul_trunc(&g_poly, &g_neg_poly, pu, p);
    for deg in 0..p {
        let expected = if deg == 0 {
            1
        } else if deg == p - 1 {
            pu - 1
        } else {
            0
        };
        assert_eq!(g_prod[deg], expected, "Proposition 2 failed at p={} deg={}", p, deg);
    }

    // 7. Verify Main Theorem 2 (Conjecture 3): sum_{r=0}^k (-1)^r r a_{rp} a_{(k-r)p} == B_{p-k}/k
    for k in 2..p {
        let mut lhs = 0u64;
        for r in 0..=k {
            let term = mod_mul(
                mod_mul((r as u64) % pu, a_rp[r], pu),
                a_rp[k - r],
                pu,
            );
            lhs = if r % 2 == 0 {
                mod_add(lhs, term, pu)
            } else {
                mod_sub(lhs, term, pu)
            };
        }
        let rhs = mod_mul(b_mod[p - k], mod_inv(k as u64, pu), pu);
        assert_eq!(lhs, rhs, "Conjecture 3 failed at p={} k={}", p, k);
    }

    // 8. Verify Equations (8), (9), (10), (12) modulo X^p
    let g_deriv = poly_mod_deriv(&g_poly, pu);
    let mut x_g_deriv = vec![0u64; p];
    for i in 0..g_deriv.len().min(p - 1) {
        x_g_deriv[i + 1] = g_deriv[i];
    }
    let mut wp_x_minus_gamma = vec![0u64; p];
    wp_x_minus_gamma[1] = wp;
    for deg in 2..p {
        wp_x_minus_gamma[deg] = mod_sub(0, gamma[deg], pu);
    }

    // Eq. (8): X G'(X) G(-X) == w_p X - gamma(X) (mod X^p)
    let eq8_lhs = poly_mod_mul_trunc(&x_g_deriv, &g_neg_poly, pu, p);
    assert_eq!(eq8_lhs, wp_x_minus_gamma, "Equation (8) failed at p={}", p);

    // Eq. (9): X G'(X) == (w_p X - gamma(X)) G(X) (mod X^p)
    let eq9_rhs = poly_mod_mul_trunc(&wp_x_minus_gamma, &g_poly, pu, p);
    assert_eq!(x_g_deriv, eq9_rhs, "Equation (9) failed at p={}", p);

    // Eq. (12): £_1(G(X)) == -w_p X - rho(X) (mod X^p)
    // Since G(X) = 1 + (G(X) - 1), evaluate £_1(1 + Z) at Z = G(X) - 1 mod X^p
    let mut z_g = g_poly.clone();
    z_g[0] = mod_sub(z_g[0], 1, pu);
    let mut pound1_g = vec![0u64; p];
    let mut z_pow = vec![0u64; p];
    z_pow[0] = 1;
    for k in 1..p {
        z_pow = poly_mod_mul_trunc(&z_pow, &z_g, pu, p);
        for deg in 0..p {
            pound1_g[deg] = mod_add(
                pound1_g[deg],
                mod_mul(pound1_one_plus_z[k], z_pow[deg], pu),
                pu,
            );
        }
    }
    let neg_f_arg: Vec<u64> = f_arg.iter().map(|&c| mod_sub(0, c, pu)).collect();
    assert_eq!(pound1_g, neg_f_arg, "Equation (12) failed at p={}", p);

    // Eq. (10): X d/dX £_1(G(X)) == -w_p X + gamma(X) (mod X^p)
    let p1g_deriv = poly_mod_deriv(&pound1_g, pu);
    let mut x_p1g_deriv = vec![0u64; p];
    for i in 0..p1g_deriv.len().min(p - 1) {
        x_p1g_deriv[i + 1] = p1g_deriv[i];
    }
    let neg_wp_x_plus_gamma: Vec<u64> = wp_x_minus_gamma
        .iter()
        .map(|&c| mod_sub(0, c, pu))
        .collect();
    assert_eq!(x_p1g_deriv, neg_wp_x_plus_gamma, "Equation (10) failed at p={}", p);

    // 9. Verify explicit closed-form formulas for a_{2p}, a_{3p}, a_{4p}, a_{5p}, a_{6p}, a_{7p}, a_{9p}
    let ap = a_rp[1];
    if p > 3 {
        // a_{2p} = a_p^2 / 2
        let f2 = mod_mul(mod_mul(ap, ap, pu), mod_inv(2, pu), pu);
        assert_eq!(a_rp[2], f2, "a_{{2p}} formula failed at p={}", p);

        // a_{3p} = a_p^3 / 6 - B_{p-3} / 9
        let c3 = mod_mul(b_mod[p - 3], mod_inv(9, pu), pu);
        let f3 = mod_sub(
            mod_mul(mod_pow(ap, 3, pu), mod_inv(6, pu), pu),
            c3,
            pu,
        );
        assert_eq!(a_rp[3], f3, "a_{{3p}} formula failed at p={}", p);
    }
    if p > 5 {
        let c3 = mod_mul(b_mod[p - 3], mod_inv(9, pu), pu);
        let c5 = mod_mul(b_mod[p - 5], mod_inv(25, pu), pu);

        // a_{4p} = a_p^4 / 24 - (B_{p-3}/9) a_p
        let f4 = mod_sub(
            mod_mul(mod_pow(ap, 4, pu), mod_inv(24, pu), pu),
            mod_mul(c3, ap, pu),
            pu,
        );
        assert_eq!(a_rp[4], f4, "a_{{4p}} formula failed at p={}", p);

        // a_{5p} = a_p^5 / 120 - (B_{p-3}/9) a_{2p} - B_{p-5}/25
        let mut f5 = mod_mul(mod_pow(ap, 5, pu), mod_inv(120, pu), pu);
        f5 = mod_sub(f5, mod_mul(c3, a_rp[2], pu), pu);
        f5 = mod_sub(f5, c5, pu);
        assert_eq!(a_rp[5], f5, "a_{{5p}} formula failed at p={}", p);
    }
    if p > 7 {
        let c3 = mod_mul(b_mod[p - 3], mod_inv(9, pu), pu);
        let c5 = mod_mul(b_mod[p - 5], mod_inv(25, pu), pu);
        let c7 = mod_mul(b_mod[p - 7], mod_inv(49, pu), pu);
        let half_c3_sq = mod_mul(mod_mul(c3, c3, pu), mod_inv(2, pu), pu);

        // a_{6p} = a_p^6 / 720 - c3 a_{3p} - c5 a_p - c3^2 / 2
        let mut f6 = mod_mul(mod_pow(ap, 6, pu), mod_inv(720, pu), pu);
        f6 = mod_sub(f6, mod_mul(c3, a_rp[3], pu), pu);
        f6 = mod_sub(f6, mod_mul(c5, ap, pu), pu);
        f6 = mod_sub(f6, half_c3_sq, pu);
        assert_eq!(a_rp[6], f6, "a_{{6p}} formula failed at p={}", p);

        // a_{7p} = a_p^7 / 5040 - c3 a_{4p} - c5 a_{2p} - (c3^2 / 2) a_p - c7
        let mut f7 = mod_mul(mod_pow(ap, 7, pu), mod_inv(5040, pu), pu);
        f7 = mod_sub(f7, mod_mul(c3, a_rp[4], pu), pu);
        f7 = mod_sub(f7, mod_mul(c5, a_rp[2], pu), pu);
        f7 = mod_sub(f7, mod_mul(half_c3_sq, ap, pu), pu);
        f7 = mod_sub(f7, c7, pu);
        assert_eq!(a_rp[7], f7, "a_{{7p}} formula failed at p={}", p);
    }
    if p > 9 {
        let c3 = mod_mul(b_mod[p - 3], mod_inv(9, pu), pu);
        let c5 = mod_mul(b_mod[p - 5], mod_inv(25, pu), pu);
        let c7 = mod_mul(b_mod[p - 7], mod_inv(49, pu), pu);
        let c9 = mod_mul(b_mod[p - 9], mod_inv(81, pu), pu);
        let half_c3_sq = mod_mul(mod_mul(c3, c3, pu), mod_inv(2, pu), pu);
        let sixth_c3_cu = mod_mul(mod_pow(c3, 3, pu), mod_inv(6, pu), pu);

        // a_{8p} = a_p^8 / 8! - c3 a_{5p} - c5 a_{3p} - c7 a_p - (c3^2 / 2) a_{2p} - c3 c5
        let mut f8 = mod_mul(mod_pow(ap, 8, pu), mod_inv(40320, pu), pu);
        f8 = mod_sub(f8, mod_mul(c3, a_rp[5], pu), pu);
        f8 = mod_sub(f8, mod_mul(c5, a_rp[3], pu), pu);
        f8 = mod_sub(f8, mod_mul(c7, ap, pu), pu);
        f8 = mod_sub(f8, mod_mul(half_c3_sq, a_rp[2], pu), pu);
        f8 = mod_sub(f8, mod_mul(c3, c5, pu), pu);
        assert_eq!(a_rp[8], f8, "a_{{8p}} formula failed at p={}", p);

        // Recursive-polynomial closed form:
        // a_{9p} = a_p^9 / 9! - c3 a_{6p} - c5 a_{4p} - c7 a_{2p}
        //          - (c3^2 / 2) a_{3p} - c3 c5 a_p - c3^3 / 6 - c9
        let mut f9 = mod_mul(mod_pow(ap, 9, pu), mod_inv(362880, pu), pu);
        f9 = mod_sub(f9, mod_mul(c3, a_rp[6], pu), pu);
        f9 = mod_sub(f9, mod_mul(c5, a_rp[4], pu), pu);
        f9 = mod_sub(f9, mod_mul(c7, a_rp[2], pu), pu);
        f9 = mod_sub(f9, mod_mul(half_c3_sq, a_rp[3], pu), pu);
        f9 = mod_sub(f9, mod_mul(mod_mul(c3, c5, pu), ap, pu), pu);
        f9 = mod_sub(f9, sixth_c3_cu, pu);
        f9 = mod_sub(f9, c9, pu);
        assert_eq!(a_rp[9], f9, "a_{{9p}} recursive formula failed at p={}", p);

        // Pure-a_p closed form:
        // a_{9p} = a_p^9/9! - c3 a_p^6/6! + (c3^2/2) a_p^3/3! - c3^3/6
        //          - c5 a_p^4/4! + c3 c5 a_p - c7 a_p^2/2! - c9
        let mut f9_pure = mod_mul(mod_pow(ap, 9, pu), mod_inv(362880, pu), pu);
        f9_pure = mod_sub(
            f9_pure,
            mod_mul(c3, mod_mul(mod_pow(ap, 6, pu), mod_inv(720, pu), pu), pu),
            pu,
        );
        f9_pure = mod_add(
            f9_pure,
            mod_mul(
                half_c3_sq,
                mod_mul(mod_pow(ap, 3, pu), mod_inv(6, pu), pu),
                pu,
            ),
            pu,
        );
        f9_pure = mod_sub(f9_pure, sixth_c3_cu, pu);
        f9_pure = mod_sub(
            f9_pure,
            mod_mul(c5, mod_mul(mod_pow(ap, 4, pu), mod_inv(24, pu), pu), pu),
            pu,
        );
        f9_pure = mod_add(f9_pure, mod_mul(mod_mul(c3, c5, pu), ap, pu), pu);
        f9_pure = mod_sub(
            f9_pure,
            mod_mul(c7, mod_mul(mod_pow(ap, 2, pu), mod_inv(2, pu), pu), pu),
            pu,
        );
        f9_pure = mod_sub(f9_pure, c9, pu);
        assert_eq!(a_rp[9], f9_pure, "a_{{9p}} pure formula failed at p={}", p);
    }

    println!(
        "[PASS] p={:2} (max_n={:3}, w_p={:2}): Eq.(2)=(3), P(T) mod p^2, Lehmer(7), Feq(16), \
         Thm1 G=exp_<p(w_p X+rho), Conj3(2..{}), Eqs.(8,9,10,12), explicit a_{{kp}} | a_{{rp}}={:?}",
        p,
        max_n,
        wp,
        p - 1,
        a_rp
    );
}

fn main() {
    println!("=========================================================================");
    println!("Exact Rational & Modular Verification of Artin-Hasse-Bernoulli Identities");
    println!("=========================================================================");
    let primes = [3usize, 5, 7, 11, 13, 17, 19];
    for &p in &primes {
        verify_prime(p);
    }
    println!("=========================================================================");
    println!(
        "ALL CHECKS PASSED 100% ACROSS ALL {} ODD PRIMES {:?}!",
        primes.len(),
        primes
    );
}
