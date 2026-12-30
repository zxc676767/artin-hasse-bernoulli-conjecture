# The Truncated-Exponential Closed Form of the Artin–Hasse Subsequence Series Modulo a Prime and a Proof of a Conjecture of Avitabile and Mattarei

Unconditional Lean 4 (`v4.37.1` / Mathlib4) formalization, standalone exact arbitrary-precision Rust verification suite, and `amsart` research manuscript resolving **Conjecture 3** of Marina Avitabile and Sandro Mattarei (*"On some coefficients of the Artin-Hasse series modulo a prime"*, *Indagationes Mathematicae* **35** (2024), `arXiv:2308.16034`) for all odd primes $p$.

---

## Main Mathematical Results

Let $p$ be an odd prime, let $\operatorname{AH}_p(X) = \exp\bigl(\sum_{i=0}^{\infty} X^{p^i}/p^i\bigr) = \sum_{n=0}^{\infty} u_n X^n \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ be the Artin–Hasse exponential series, let $E_p(X) = \sum_{n=0}^{\infty} a_n X^n \in \mathbb{F}_p\llbracket X \rrbracket$ be its modulo-$p$ reduction ($a_n = u_n \bmod p$), and let
$$G(X) \;=\; \sum_{n=0}^{\infty} (-1)^n a_{n p} X^n \;\in\; \mathbb{F}_p\llbracket X \rrbracket.$$
Write $w_p = ((p - 1)! + 1)/p \in \mathbb{Z}$ for the Wilson quotient ($a_p = -w_p$ in $\mathbb{F}_p$), $(B_n)_{n \ge 0}$ for the Bernoulli numbers under the convention $B_1 = -1/2$, $\pounds_1(X) = \sum_{k=1}^{p-1} X^k / k$ for the truncated logarithm, and
$$\gamma(X) \;=\; \sum_{n=1}^{p-2} \frac{B_n}{n} X^{p - n}, \qquad \rho(X) \;=\; \sum_{n=1}^{p-2} \frac{B_n}{n^2} X^{p - n} \;\in\; \mathbb{F}_p[X].$$

1. **Theorem 1.1 — Closed-Form Truncated-Exponential Theorem (`G_coeff_eq_truncExp_rho`, `G_sub_truncExp_rho_dvd`)**:
   For every odd prime $p$,
   $$G(X) \;\equiv\; \exp_{<p}\!\bigl(w_p X + \rho(X)\bigr) \pmod{X^p}, \qquad \exp_{<p}(F) \;:=\; \sum_{m=0}^{p-1} \frac{F^m}{m!}.$$
   This demystifies the polynomial $\rho(X)$ highlighted by Avitabile and Mattarei: $w_p X + \rho(X)$ is the modulo-$p$ truncated logarithm of $G(X) \pmod{X^p}$.

2. **Theorem 1.2 — Unconditional Proof of Avitabile–Mattarei Conjecture 3 (`avitabile_mattarei_conjecture_3`)**:
   For every odd prime $p$ and every integer $1 < k < p$,
   $$\sum_{r=0}^{k} (-1)^r r\, a_{r p}\, a_{(k - r) p} \;=\; \frac{B_{p - k}}{k} \quad \text{in } \mathbb{F}_p.$$

3. **Corollary 1.3 — Equivalent Polynomial Congruences & Truncated-Logarithm Inversion**:
   - Proposition 2 for $k < p$ (`G_mul_G_neg_sub_dvd`, `even_subsequence_relation_lt_p`): $G(X)G(-X) \equiv 1 - X^{p-1} \pmod{X^p}$.
   - Equations `(9)` (`eq_conj_gamma_B`) and `(8)` (`eq_conj_gamma_A`): $X G'(X) \equiv (w_p X - \gamma(X)) G(X) \pmod{X^p}$ and $X G'(X) G(-X) \equiv w_p X - \gamma(X) \pmod{X^p}$.
   - Characteristic-$p$ truncated-logarithm identity (`truncLogPoly_comp_one_add`): $\pounds_1(1 + Z) = -\sum_{k=1}^{p-1} (-1)^{k-1} Z^k / k$ in $\mathbb{F}_p[Z]$.
   - Equations `(12)` (`eq_conj_G_D`) and `(10)` (`eq_conj_G_C`): $\pounds_1(G(X)) \equiv -w_p X - \rho(X) \pmod{X^p}$ and $X \frac{d}{dX}\pounds_1(G(X)) \equiv -w_p X + \gamma(X) \pmod{X^p}$.

4. **Kummer-Free Block-Polynomial Unification (`bInt_mod_eq_bernoulli`, `lehmer_bernoulli_congruence`, `gammaPoly_functional_eq`)**:
   From the telescoping identity $(T + 1)P(T + 1) - T P(T) = p P(T)$ for $P(T) = \prod_{t=1}^{p-1}(T + t) \in \mathbb{Z}[T]$, we determine $P(T) \pmod{p^2}$ directly from the defining Bernoulli sum $\sum_{n=0}^{m-1} \binom{m}{n} B_n = 0$ without Kummer's congruences, Von Staudt–Clausen, Nielsen's congruence, or Faulhaber's formula, obtaining Emma Lehmer's 1938 congruence $(1 + p B_{p-1})/p \equiv w_p + 1 \pmod p$ (at $T = 0$) and Avitabile–Mattarei's functional equation $\gamma(X - 1) - \gamma(X) = \pounds_1(X) + X^{p-1} - w_p - 1$ (at $T = -X$) as immediate corollaries.

5. **Corollary 1.4 — Explicit Closed Forms up to $a_{9p}$ (`a_two_p` .. `a_nine_p`)**:
   Unconditional proof of Avitabile and Mattarei's formulas for $a_{2p}, \dots, a_{6p}$, unconditional resolution of their conditional formula for $a_{7p}$, and new closed-form polynomial formulas for $a_{8p}$ and $a_{9p}$ ($p > 9$).

---

## Repository Layout and Exact UTF-8 Line Counts

| File | UTF-8 Lines | Description |
| :--- | ---: | :--- |
| `main.tex` | 1363 | Publication-grade `amsart` research manuscript |
| `lean/ArtinHasseBernoulli/ZLocal.lean` | 418 | $B_1 = -1/2$, subring $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$, $\mathrm{toZMod}_p$, $B_n \in \mathbb{Z}_{(p)}$ ($n \le p - 2$) |
| `lean/ArtinHasseBernoulli/PowerSeriesAH.lean` | 1151 | Genuine $\operatorname{AH}_p(X) \in \mathbb{Q}\llbracket X \rrbracket$, Kanesaka–Sekiguchi recursion, combinatorial formula, Dieudonné–Dwork identity, $\forall n,\, u_n \in \mathbb{Z}_{(p)}$ |
| `lean/ArtinHasseBernoulli/RisingBlockPoly.lean` | 1299 | $P(T) \pmod{p^2}$, Kummer-free Bernoulli formula for $\overline{b}_u$, Emma Lehmer's congruence, functional equation for $\gamma(X)$ |
| `lean/ArtinHasseBernoulli/FiniteDiffFiltration.lean` | 2504 | Finite-difference operator $\Delta^r$, `HasExcess` $p$-weight filtration, Fermat boundary shift, Proof of Theorem 1.1 |
| `lean/ArtinHasseBernoulli/Conjecture3.lean` | 1641 | Proof of Theorem 1.2 (Conjecture 3), Corollary 1.3, truncated-logarithm inversion, explicit closed forms $a_{2p} \dots a_{9p}$ |
| `lean/ArtinHasseBernoulli/AxiomAudit.lean` | 220 | Compile-time `#guard_msgs in #print axioms` audit on all 50 formalized results |
| `lean/ArtinHasseBernoulli.lean` | 12 | Root Lean 4 library entry point importing all 6 submodules |
| **Lean 4 Total (7 `.lean` files)** | **7245** | `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`, `0` warnings |
| `scripts/verify_artin_hasse.rs` | 937 | Dependency-free arbitrary-precision `BigRat` verification suite ($p \in \{3, 5, 7, 11, 13, 17, 19\}$) |

---

## Verification & Reproduction Instructions

### 1. Lean 4 Formalization (`leanprover/lean4:v4.37.1`)

From the `lean/` directory, build the entire library (including all 50 compile-time `#guard_msgs in #print axioms` checks in `AxiomAudit.lean`):

```powershell
Set-Location lean
lake build
```

Expected result: exits with code `0` and `0` compiler warnings, confirming that all 50 audited theorems depend solely on `{propext, Classical.choice, Quot.sound}`.

### 2. Standalone Arbitrary-Precision Rust Suite

From the repository root, compile with `-D warnings` and execute:

```powershell
rustc --edition 2021 -O -D warnings scripts/verify_artin_hasse.rs -o verify_artin_hasse.exe
./verify_artin_hasse.exe
```

Expected result: exits with code `0` and `0` compiler warnings, verifying all rational, sub-modulo-$p^2$, and modulo-$p$ identities across all odd primes $p \in \{3, 5, 7, 11, 13, 17, 19\}$ up to degree $n = (p - 1)p = 342$.
