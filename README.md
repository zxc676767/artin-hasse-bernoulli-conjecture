# The Truncated-Exponential Closed Form of the Artin–Hasse Subsequence Series Modulo a Prime and a Proof of a Conjecture of Avitabile and Mattarei

Unconditional Lean 4 (`v4.37.1` / Mathlib4) formalization (10 files, 11,714 lines, 84 compile-time `#guard_msgs in #print axioms` audits), standalone exact arbitrary-precision Rust verification suite (1,318 lines), and `amsart` research manuscript (1,923 lines) resolving **Conjecture 3** of Marina Avitabile and Sandro Mattarei (*"On some coefficients of the Artin-Hasse series modulo a prime"*, *Indagationes Mathematicae* **35** (2024), `arXiv:2308.16034`) for all odd primes $p$, crossing the $X^p$ barrier, and recovering the divided-Bernoulli congruences of Nielsen, Lehmer, and Avitabile–Mattarei without Kummer's congruences.

---

## Main Mathematical Results

Let $p$ be an odd prime, let $\operatorname{AH}_p(X) = \exp\bigl(\sum_{i=0}^{\infty} X^{p^i}/p^i\bigr) = \sum_{n=0}^{\infty} u_n X^n \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ be the Artin–Hasse exponential series, let $E_p(X) = \sum_{n=0}^{\infty} a_n X^n \in \mathbb{F}_p\llbracket X \rrbracket$ be its modulo-$p$ reduction ($a_n = u_n \bmod p$), and let
$$G(X) \;=\; \sum_{n=0}^{\infty} (-1)^n a_{n p} X^n \;\in\; \mathbb{F}_p\llbracket X \rrbracket.$$
Write $w_p = ((p - 1)! + 1)/p \in \mathbb{Z}$ for the Wilson quotient ($a_p = -w_p$ in $\mathbb{F}_p$), $q_p(2) = (2^{p-1} - 1)/p \in \mathbb{Z}$ for the Fermat quotient of $2$, $(B_n)_{n \ge 0}$ for the Bernoulli numbers under the convention $B_1 = -1/2$, $\pounds_1(X) = \sum_{k=1}^{p-1} X^k / k$ for the truncated logarithm, and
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

4. **Theorem 1.4 & Corollary 1.5 — Universal Odd-Partition Closed Form (`a_mul_prime_eq_odd_partition_sum`) & Explicit Closed Forms up to $a_{11p}$ (`a_two_p` .. `a_eleven_p`)**:
   Universal explicit sum over odd-part partitions $\sum_{j=0}^{(p-3)/2} (2j + 1) e_j = k$ valid for **all** $0 \le k < p$ (including the $-\frac{1}{2}\delta_{k, p-1}$ boundary shift), inclusion–exclusion convolution law (`a_pow_div_factorial_eq_conv_sum`), unconditional proof of Avitabile and Mattarei's conditional formula for $a_{7p}$, and new closed-form polynomial formulas for $a_{8p}, a_{9p}$ ($p > 9$) and $a_{10p}, a_{11p}$ ($p > 11$).

5. **Theorem 1.6 — Full Infinite-Degree Proposition 1, Full Quadratic-Range Proposition 2, and Crossing the $X^p$ Barrier**:
   - Infinite-degree formal power series identity (`G_mul_G_neg_mul_powerSum_eq_one`, `avitabile_mattarei_proposition_1`): $G(Y)G(-Y)\sum_{i=0}^{\infty} Y^{p^i - 1} = 1$ in $\mathbb{F}_p\llbracket Y \rrbracket$, plus explicit reconstruction of $E_p(X)$ from $G(-X^p)$ (`Ep_reconstruction_eq`).
   - Full Proposition 2 across $0 \le k < p^2 - 1$ (`avitabile_mattarei_proposition_2_full`).
   - Crossing the $X^p$ barrier at $k = p$: $[X^p](X G'(X)/G(X)) = w_p$ (`logDeriv_G_coeff_p_eq_wilson`), supercongruence $X G'(X) G(-X) \equiv w_p X - \gamma(X) \pmod{X^{p+1}}$ (`eq_conj_gamma_A_mod_succ_p`), and boundary cancellation $\sum_{r=0}^{p} (-1)^r r\, a_{r p}\, a_{(p-r)p} = 0$ (`alternating_weighted_sum_at_p_eq_zero`), together with the open **Second-Window Logarithmic Derivative Conjecture** (Conjecture 6.4: $X G'(X)/G(X) \equiv w_p(X + X^p) - \gamma(X) - X^p\gamma'(X) + X^{2p-1} \pmod{X^{2p}}$).

6. **Theorem 1.7 — Kummer-Free Block-Polynomial Unification, Nielsen's Amended Congruence, and Divided-Bernoulli Sums**:
   From $(T + 1)P(T + 1) - T P(T) = p P(T)$ for $P(T) = \prod_{t=1}^{p-1}(T + t) \in \mathbb{Z}[T]$, we obtain without Kummer's congruences, Von Staudt–Clausen, Faulhaber's formula, or complex roots of unity:
   - Emma Lehmer's 1938 congruence (`lehmer_bernoulli_congruence`): $(1 + p B_{p-1})/p \equiv w_p + 1 \pmod p$.
   - Functional equation (`gammaPoly_functional_eq`) and symmetrized functional equation (`gammaPoly_symm_functional_eq`) for $\gamma(X)$.
   - Nielsen's 1915 / Fouché's 1985 amended congruence for **all** $x \in \mathbb{Z}$ (`nielsen_amended_congruence`): $\gamma(x \bmod p) = \overline{x(x^{p-1}-1)/p} + w_p \bar{x} + \overline{\lfloor x / p \rfloor}$.
   - Divided-Bernoulli Fermat quotient sum (`sum_two_pow_bernoulli_div`): $\sum_{n=1}^{p-2} 2^n B_n/n = -q_p(2) + w_p - 1$.
   - Sixth-root and eighth-root divided-Bernoulli sums for all primes $p > 3$ (`sixth_root_bernoulli_sum`, `eighth_root_bernoulli_sum`, matching Corollaries 7 & 8 of Avitabile–Mattarei and correcting a prose swap of $p \equiv \pm 1 \bmod 3$ in Corollary 7).

---

## Repository Layout and Exact UTF-8 Line Counts

| File | UTF-8 Lines | Description |
| :--- | ---: | :--- |
| `main.tex` | 1923 | Publication-grade `amsart` research manuscript |
| `lean/ArtinHasseBernoulli/ZLocal.lean` | 418 | $B_1 = -1/2$, subring $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$, $\mathrm{toZMod}_p$, $B_n \in \mathbb{Z}_{(p)}$ ($n \le p - 2$) |
| `lean/ArtinHasseBernoulli/PowerSeriesAH.lean` | 1151 | Genuine $\operatorname{AH}_p(X) \in \mathbb{Q}\llbracket X \rrbracket$, Kanesaka–Sekiguchi recursion, combinatorial formula, Dieudonné–Dwork identity, $\forall n,\, u_n \in \mathbb{Z}_{(p)}$ |
| `lean/ArtinHasseBernoulli/RisingBlockPoly.lean` | 1299 | $P(T) \pmod{p^2}$, Kummer-free Bernoulli formula for $\overline{b}_u$, Emma Lehmer's congruence, functional equation for $\gamma(X)$ |
| `lean/ArtinHasseBernoulli/FiniteDiffFiltration.lean` | 2504 | Finite-difference operator $\Delta^r$, `HasExcess` $p$-weight filtration, Fermat boundary shift, Proof of Theorem 1.1 |
| `lean/ArtinHasseBernoulli/Conjecture3.lean` | 1641 | Proof of Theorem 1.2 (Conjecture 3), Corollary 1.3, truncated-logarithm inversion, explicit closed forms $a_{2p} \dots a_{9p}$ |
| `lean/ArtinHasseBernoulli/SubsequenceBarrier.lean` | 1826 | Full infinite-degree Prop. 1, explicit $E_p$ reconstruction, full Prop. 2 ($k < p^2 - 1$), crossing the $X^p$ barrier ($L_p = w_p$, $S_p = 0$) |
| `lean/ArtinHasseBernoulli/BernoulliRootsSums.lean` | 1733 | Granville quotient polynomial, symmetrized functional equation, Nielsen's congruence $\forall x \in \mathbb{Z}$, Fermat-quotient & 6th/8th-root sums |
| `lean/ArtinHasseBernoulli/PartitionClosedForms.lean` | 760 | Universal odd-partition closed form for $a_{kp}$ ($0 \le k < p$), inclusion–exclusion law, explicit formulas for $a_{10p}$ and $a_{11p}$ |
| `lean/ArtinHasseBernoulli/AxiomAudit.lean` | 367 | Compile-time `#guard_msgs in #print axioms` audit on all 84 formalized results |
| `lean/ArtinHasseBernoulli.lean` | 15 | Root Lean 4 library entry point importing all 9 submodules |
| **Lean 4 Total (10 `.lean` files)** | **11714** | `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`, `0` warnings |
| `scripts/verify_artin_hasse.rs` | 1318 | Dependency-free arbitrary-precision `BigRat` verification suite ($p \in \{3, 5, 7, 11, 13, 17, 19\}$) |

---

## Verification & Reproduction Instructions

### 1. Lean 4 Formalization (`leanprover/lean4:v4.37.1`)

From the `lean/` directory, build the entire library (including all 84 compile-time `#guard_msgs in #print axioms` checks in `AxiomAudit.lean`):

```powershell
Set-Location lean
lake build
```

Expected result: exits with code `0` and `0` compiler warnings, confirming that all 84 audited theorems depend solely on `{propext, Classical.choice, Quot.sound}`.

### 2. Standalone Arbitrary-Precision Rust Suite

From the repository root, compile with `-D warnings` and execute:

```powershell
rustc --edition 2021 -O -D warnings scripts/verify_artin_hasse.rs -o verify_artin_hasse.exe
./verify_artin_hasse.exe
```

Expected result: exits with code `0` and `0` compiler warnings, verifying all rational, sub-modulo-$p^2$, modulo-$p$, cyclotomic divided-Bernoulli, odd-partition, $X^p$-barrier, and second-window identities across all odd primes $p \in \{3, 5, 7, 11, 13, 17, 19\}$ up to degree $n = 361$.
