module

public import ArtinHasseBernoulli.PowerSeriesAH
public import ArtinHasseBernoulli.RisingBlockPoly
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Finite-Difference `p`-Weight Filtration and the Closed-Form Truncated-Exponential Theorem

This module carries out Step 1 and Step 3 of the proof for every odd prime `p`, proving
**Main Theorem 1**:
`G(X) = ∑_{n≥0} (-1)^n a_{n p} X^n ≡ exp_{<p}(w_p X + ρ(X)) (mod X^p)`
in `(ZMod p)⟦X⟧`, where `ρ(X) = ∑_{n=1}^{p-2} (B_n / n^2) X^{p - n}` (`AH.tex` Section 3).
-/

namespace ArtinHasseBernoulli

open Finset Nat Polynomial

/-! ### The Divided-Bernoulli Polynomial `ρ(X)` and Truncated Exponential `exp_{<p}` -/

/-- The divided-Bernoulli polynomial `ρ(X) = ∑_{n=1}^{p-2} (B_n / n^2) X^{p - n} ∈ (ZMod p)[X]`
introduced by Avitabile and Mattarei (`AH.tex` Section 3). -/
noncomputable def rhoPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ n ∈ Finset.Ico 1 (p - 1),
    Polynomial.C (bernoulliMod p n * (((n : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ (p - n)

/-- Re-indexed representation `ρ(X) = ∑_{k=2}^{p-1} (B_{p - k} / k^2) X^k`. -/
theorem rhoPoly_eq_sum (p : ℕ) [Fact p.Prime] :
    rhoPoly p =
      ∑ k ∈ Finset.Ico 2 p,
        Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k := by
  unfold rhoPoly
  refine Finset.sum_bij'
    (fun n _ => p - n)
    (fun k _ => p - k)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Ico] at hn ⊢
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    have hsub : p - (p - n) = n := by omega
    have hcast : ((p - n : ℕ) : ZMod p) = -(n : ZMod p) := by
      have hadd : (p - n) + n = p := by omega
      have h0 : ((p - n : ℕ) : ZMod p) + (n : ZMod p) = 0 := by
        rw [← Nat.cast_add, hadd, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h0
    rw [hsub, hcast, neg_sq]

/-- Truncated exponential operator `exp_{<p}(F) = ∑_{m=0}^{p-1} F^m / m! ∈ (ZMod p)[X]`. -/
noncomputable def truncExpMod (p : ℕ) [Fact p.Prime]
    (F : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  ∑ m ∈ Finset.range p, Polynomial.C (((m ! : ZMod p))⁻¹) * F ^ m

/-! ### Step 1: Finite-Difference Factorization of `u_{r p}` (`0 ≤ r < p`) -/

theorem factorial_add_eq_mul_prod (a k : ℕ) :
    (((a + k)! : ℕ) : ℤ) =
      (a ! : ℤ) * ∏ t ∈ Finset.Ico 1 (k + 1), ((a : ℤ) + (t : ℤ)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_Ico_succ_top h1]
    push_cast
    ring

/-- Rising-factorial block factorization `(j p)! = j! * p^j * ∏_{m=0}^{j-1} P(m p)` in `ℤ`. -/
theorem factorial_mul_prime_eq {p : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    (((j * p)! : ℕ) : ℤ) =
      (j ! : ℤ) * (p : ℤ) ^ j *
        ∏ m ∈ Finset.range j, (blockPoly p).eval ((m * p : ℕ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : (j + 1) * p = j * p + p := Nat.succ_mul j p
    rw [hmul, factorial_add_eq_mul_prod (j * p) p, Finset.prod_Ico_succ_top hp,
      ← blockPoly_eval_int p ((j * p : ℕ) : ℤ), ih, Finset.prod_range_succ,
      Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- The `p`-divisible integer perturbation `E_m = 1 + P(m p) ∈ ℤ`, so `-P(m p) = 1 - E_m`. -/
noncomputable def blockPerturb (p m : ℕ) : ℤ :=
  1 + (blockPoly p).eval ((m * p : ℕ) : ℤ)

theorem blockPerturb_eq (p : ℕ) [Fact p.Prime] (m : ℕ) :
    blockPerturb p m =
      (p : ℤ) * wilsonQuotient p +
        (∑ u ∈ Finset.Ico 1 (p - 1), bInt p u * (m : ℤ) ^ u * (p : ℤ) ^ (u + 1)) +
        (m : ℤ) ^ (p - 1) * (p : ℤ) ^ (p - 1) := by
  unfold blockPerturb
  rw [blockPoly_eq_decomp p]
  simp only [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum_poly,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hmid :
      ∑ x ∈ Finset.Ico 1 (p - 1), (p : ℤ) * bInt p x * ((m * p : ℕ) : ℤ) ^ x =
        ∑ u ∈ Finset.Ico 1 (p - 1), bInt p u * (m : ℤ) ^ u * (p : ℤ) ^ (u + 1) := by
    apply Finset.sum_congr rfl
    intro u _
    push_cast
    rw [mul_pow, pow_succ]
    ring
  rw [hmid]
  push_cast
  rw [mul_pow]
  ring

theorem prime_dvd_blockPerturb (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (p : ℤ) ∣ blockPerturb p m := by
  have hp_prime : p.Prime := Fact.out
  rw [blockPerturb_eq p m]
  apply dvd_add
  · apply dvd_add
    · exact dvd_mul_right (p : ℤ) _
    · apply Finset.dvd_sum
      intro u _
      have hp_pow : (p : ℤ) ∣ (p : ℤ) ^ (u + 1) := dvd_pow_self (p : ℤ) (Nat.succ_ne_zero u)
      exact dvd_mul_of_dvd_right hp_pow _
  · have hp1 : p - 1 ≠ 0 := by
      have := hp_prime.two_le
      omega
    exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) hp1) _

theorem one_sub_blockPerturb_zmod_ne_zero (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((1 - blockPerturb p m : ℤ) : ZMod p) ≠ 0 := by
  have h0 : (blockPerturb p m : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (prime_dvd_blockPerturb p m)
  push_cast
  rw [h0, sub_zero]
  exact one_ne_zero

theorem one_sub_blockPerturb_eq_neg_eval (p m : ℕ) :
    (1 - blockPerturb p m : ℤ) = -(blockPoly p).eval ((m * p : ℕ) : ℤ) := by
  unfold blockPerturb
  ring

/-- The product sequence `d_j = ∏_{m=0}^{j-1} (-P(m p))⁻¹ = ∏_{m=0}^{j-1} (1 - E_m)⁻¹ ∈ ZLocal p`. -/
noncomputable def dSeq (p : ℕ) [Fact p.Prime] (j : ℕ) : ZLocal p :=
  ∏ m ∈ Finset.range j,
    ⟨((1 : ℤ) : ℚ) / ((1 - blockPerturb p m : ℤ) : ℚ),
      div_int_mem_zLocal (one_sub_blockPerturb_zmod_ne_zero p m)⟩

theorem dSeq_val_eq (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (dSeq p j : ℚ) =
      (-1 : ℚ) ^ j * (j ! : ℚ) * (p : ℚ) ^ j / (((j * p)! : ℕ) : ℚ) := by
  have hp_prime : p.Prime := Fact.out
  have hfact := factorial_mul_prime_eq hp_prime.pos j
  have hfact_q :
      (((j * p)! : ℕ) : ℚ) =
        (j ! : ℚ) * (p : ℚ) ^ j *
          ∏ m ∈ Finset.range j, (((blockPoly p).eval ((m * p : ℕ) : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast hfact
  have hjp0 : (((j * p)! : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j * p))
  have hprod_neg :
      (∏ m ∈ Finset.range j, ((1 - blockPerturb p m : ℤ) : ℚ)) =
        (-1 : ℚ) ^ j *
          ∏ m ∈ Finset.range j, (((blockPoly p).eval ((m * p : ℕ) : ℤ) : ℤ) : ℚ) := by
    have h1 :
        (∏ m ∈ Finset.range j, ((1 - blockPerturb p m : ℤ) : ℚ)) =
          ∏ m ∈ Finset.range j, ((-1 : ℚ) * (((blockPoly p).eval ((m * p : ℕ) : ℤ) : ℤ) : ℚ)) := by
      apply Finset.prod_congr rfl
      intro m _
      rw [one_sub_blockPerturb_eq_neg_eval]
      push_cast
      ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hprod_nz : (∏ m ∈ Finset.range j, ((1 - blockPerturb p m : ℤ) : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro m _ hz
    apply one_sub_blockPerturb_zmod_ne_zero p m
    have hz_int : (1 - blockPerturb p m : ℤ) = 0 := Int.cast_eq_zero.mp hz
    simp [hz_int]
  have hd_prod :
      (dSeq p j : ℚ) = (∏ m ∈ Finset.range j, ((1 - blockPerturb p m : ℤ) : ℚ))⁻¹ := by
    unfold dSeq
    push_cast
    simp [one_div, Finset.prod_inv_distrib]
  rw [hd_prod, inv_eq_iff_eq_inv]
  symm
  rw [inv_div, div_eq_iff (by
    have hj0 : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hp0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
    have hneg0 : (-1 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    exact mul_ne_zero (mul_ne_zero hneg0 hj0) hp0)]
  rw [hprod_neg, hfact_q]
  have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul j).neg_one_pow
  calc (j ! : ℚ) * (p : ℚ) ^ j *
        ∏ m ∈ Finset.range j, (((blockPoly p).eval ((m * p : ℕ) : ℤ) : ℤ) : ℚ)
    _ = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) *
        ((j ! : ℚ) * (p : ℚ) ^ j *
          ∏ m ∈ Finset.range j, (((blockPoly p).eval ((m * p : ℕ) : ℤ) : ℤ) : ℚ)) := by
      rw [hsq, one_mul]
    _ = (-1 : ℚ) ^ j *
        (∏ m ∈ Finset.range j, (((blockPoly p).eval ((m * p : ℕ) : ℤ) : ℤ) : ℚ)) *
        ((-1 : ℚ) ^ j * (j ! : ℚ) * (p : ℚ) ^ j) := by ring

/-- **Exact Finite-Difference Factorization of `u_{r p}` in `ZLocal p`** (`0 ≤ r < p`):
`(-1)^r p^r r! u_{r p} = ∑_{j=0}^r (-1)^{r - j} binom(r, j) d_j`. -/
theorem u_mul_prime_finite_diff_zLocal {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : r < p) :
    (-1 : ZLocal p) ^ r * (p : ZLocal p) ^ r * ((r ! : ℕ) : ZLocal p) *
        ⟨u p (r * p), u_mem_zLocal p (r * p)⟩ =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) * dSeq p j := by
  have hp_prime : p.Prime := Fact.out
  ext
  push_cast
  change (-1 : ℚ) ^ r * (p : ℚ) ^ r * (r ! : ℚ) * u p (r * p) = _
  rw [u_mul_prime_eq_sum hp_prime.one_lt hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  rw [dSeq_val_eq p j]
  have hchoose_q :
      (r.choose j : ℚ) * (j ! : ℚ) * ((r - j)! : ℚ) = (r ! : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hp_split : (p : ℚ) ^ r = (p : ℚ) ^ (r - j) * (p : ℚ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hsign : (-1 : ℚ) ^ r = (-1 : ℚ) ^ (r - j) * (-1 : ℚ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul j).neg_one_pow
  have hjp0 : (((j * p)! : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j * p))
  have hrj0 : (((r - j)! : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
  have hp_rj0 : (p : ℚ) ^ (r - j) ≠ 0 :=
    pow_ne_zero (r - j) (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  rw [← hchoose_q, hp_split, hsign]
  field_simp [hjp0, hrj0, hp_rj0]

/-! ### Polynomial Forward-Difference Operator and Binomial Alternating Sums -/

/-- The forward-difference operator `(Δ f)(X) = f(X + 1) - f(X)` on `R[X]`. -/
noncomputable def polyDelta {R : Type*} [CommRing R] (f : Polynomial R) : Polynomial R :=
  f.comp (Polynomial.X + 1) - f

theorem polyDelta_iterate_eval {R : Type*} [CommRing R] (r : ℕ) (f : Polynomial R) (x : R) :
    ((polyDelta^[r]) f).eval x =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : R) ^ (r - j) * (r.choose j : R) * f.eval (x + (j : R)) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change (((polyDelta^[r]) f).comp (Polynomial.X + 1) - (polyDelta^[r]) f).eval x = _
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [ih (x + 1), ih x]
    rw [Finset.sum_range_succ' _ (r + 1)]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
      add_zero]
    have hsplit_pascal :
        (∑ k ∈ Finset.range (r + 1),
          (-1 : R) ^ (r + 1 - (k + 1)) * (((r + 1).choose (k + 1) : ℕ) : R) *
            f.eval (x + ((k + 1 : ℕ) : R))) =
        (∑ j ∈ Finset.range (r + 1),
          (-1 : R) ^ (r - j) * (r.choose j : R) * f.eval (x + 1 + (j : R))) +
        (∑ j ∈ Finset.range (r + 1),
          (-1 : R) ^ (r - j) * ((r.choose (j + 1) : ℕ) : R) *
            f.eval (x + ((j + 1 : ℕ) : R))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hsub : r + 1 - (j + 1) = r - j := Nat.succ_sub_succ r j
      have hpas : ((r + 1).choose (j + 1) : R) = (r.choose j : R) + (r.choose (j + 1) : R) := by
        rw [Nat.choose_succ_succ r j, Nat.cast_add]
      have hx_add : x + ((j + 1 : ℕ) : R) = x + 1 + (j : R) := by
        push_cast
        ring
      rw [hsub, hpas, hx_add]
      ring
    rw [hsplit_pascal]
    have hsecond :
        (∑ j ∈ Finset.range (r + 1),
          (-1 : R) ^ (r - j) * ((r.choose (j + 1) : ℕ) : R) *
            f.eval (x + ((j + 1 : ℕ) : R))) +
          (-1 : R) ^ (r + 1) * f.eval x =
        -(∑ j ∈ Finset.range (r + 1),
            (-1 : R) ^ (r - j) * (r.choose j : R) * f.eval (x + (j : R))) := by
      rw [Finset.sum_range_succ _ r, Nat.choose_succ_self r, Nat.cast_zero, mul_zero, zero_mul,
        add_zero]
      conv_rhs => rw [Finset.sum_range_succ' _ r]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        add_zero, neg_add_rev, ← Finset.sum_neg_distrib]
      have h0 : (-1 : R) ^ (r + 1) * f.eval x = -((-1 : R) ^ r * f.eval x) := by
        rw [pow_succ]
        ring
      have hsum_neg :
          (∑ x_1 ∈ Finset.range r,
            (-1 : R) ^ (r - x_1) * ((r.choose (x_1 + 1) : ℕ) : R) *
              f.eval (x + ((x_1 + 1 : ℕ) : R))) =
          ∑ k ∈ Finset.range r,
            -((-1 : R) ^ (r - (k + 1)) * ((r.choose (k + 1) : ℕ) : R) *
              f.eval (x + ((k + 1 : ℕ) : R))) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have hsub_s : r - k = (r - (k + 1)) + 1 := by omega
        rw [hsub_s, pow_succ]
        ring
      rw [h0, hsum_neg]
      ring
    rw [add_assoc, hsecond]
    ring

theorem poly_eq_sum_range_of_coeff_gt_zero {R : Type*} [Semiring R] (f : Polynomial R) (d : ℕ)
    (hf : ∀ i > d, f.coeff i = 0) :
    f = ∑ m ∈ Finset.range (d + 1), Polynomial.C (f.coeff m) * Polynomial.X ^ m := by
  ext k
  rw [coeff_sum_C_mul_X_pow]
  by_cases hle : k ≤ d
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      simp [hmk.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
  · rw [hf k (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have hkm : k ≠ m := by omega
    simp [hkm]

theorem polyDelta_coeff_bound {R : Type*} [CommRing R] {f : Polynomial R} {d : ℕ}
    (hd : 1 ≤ d) (hf : ∀ i > d, f.coeff i = 0) :
    (∀ i > d - 1, (polyDelta f).coeff i = 0) ∧
      (polyDelta f).coeff (d - 1) = (d : R) * f.coeff d := by
  have hdecomp := poly_eq_sum_range_of_coeff_gt_zero f d hf
  have hdelta :
      polyDelta f =
        ∑ m ∈ Finset.range (d + 1),
          Polynomial.C (f.coeff m) * ((Polynomial.X + 1) ^ m - Polynomial.X ^ m) := by
    unfold polyDelta
    conv_lhs => rw [hdecomp]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have hcoeff_formula : ∀ i : ℕ,
      (polyDelta f).coeff i =
        ∑ m ∈ Finset.range (d + 1),
          f.coeff m * (if i < m then (m.choose i : R) else 0) := by
    intro i
    rw [hdelta]
    change (Polynomial.lcoeff R i) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    change (Polynomial.C (f.coeff m) * ((Polynomial.X + 1) ^ m - Polynomial.X ^ m)).coeff i = _
    rw [Polynomial.coeff_C_mul, coeff_X_add_one_pow_sub_X_pow]
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [hcoeff_formula i]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have hnot : ¬ i < m := by omega
    simp [hnot]
  · rw [hcoeff_formula (d - 1), Finset.sum_range_succ]
    have hlow :
        ∑ x ∈ Finset.range d,
          f.coeff x * (if d - 1 < x then (x.choose (d - 1) : R) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      have hnot : ¬ d - 1 < x := by omega
      simp [hnot]
    have hlt : d - 1 < d := by omega
    have hcd : d.choose (d - 1) = d := by
      have hd_s : (d - 1) + 1 = d := by omega
      conv_lhs =>
        arg 1
        rw [← hd_s]
      rw [Nat.choose_succ_self_right, hd_s]
    rw [hlow, zero_add, ite_eq_left hlt, hcd, mul_comm]

theorem polyDelta_iterate_eq_C {R : Type*} [CommRing R] (r : ℕ) :
    ∀ f : Polynomial R, (∀ i > r, f.coeff i = 0) →
      (polyDelta^[r]) f = Polynomial.C ((r ! : R) * f.coeff r) := by
  induction r with
  | zero =>
    intro f hf
    have h0 := poly_eq_sum_range_of_coeff_gt_zero f 0 hf
    simpa using h0
  | succ r ih =>
    intro f hf
    rw [Function.iterate_succ_apply]
    rcases polyDelta_coeff_bound (d := r + 1) (by omega) hf with ⟨hb1, hb2⟩
    simp only [Nat.add_sub_cancel] at hb1 hb2
    rw [ih (polyDelta f) hb1, hb2, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    ring

/-- **Master Polynomial Finite-Difference Identity**: for any commutative ring `R` and any
polynomial `f ∈ R[X]` of degree `≤ r` (`∀ i > r, f.coeff i = 0`),
`∑_{j=0}^r (-1)^{r - j} binom(r, j) f(j) = r! * [X^r] f`. -/
theorem sum_alternating_choose_eval_eq {R : Type*} [CommRing R] (r : ℕ) (f : Polynomial R)
    (hf : ∀ i > r, f.coeff i = 0) :
    ∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * (r.choose j : R) * f.eval (j : R) =
      (r ! : R) * f.coeff r := by
  have h1 := polyDelta_iterate_eval r f 0
  simp only [zero_add] at h1
  rw [← h1, polyDelta_iterate_eq_C r f hf, Polynomial.eval_C]

theorem sum_alternating_choose_pow_lt {R : Type*} [CommRing R] {r d : ℕ} (hd : d < r) :
    ∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * (r.choose j : R) * (j : R) ^ d = 0 := by
  have h := sum_alternating_choose_eval_eq r ((Polynomial.X : Polynomial R) ^ d) (by
    intro i hi
    rw [Polynomial.coeff_X_pow]
    have hne : i ≠ d := by omega
    simp [hne])
  have hne : r ≠ d := by omega
  simpa [Polynomial.coeff_X_pow, hne] using h

theorem sum_alternating_choose_pow_self {R : Type*} [CommRing R] (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * (r.choose j : R) * (j : R) ^ r =
      (r ! : R) := by
  have h := sum_alternating_choose_eval_eq r ((Polynomial.X : Polynomial R) ^ r) (by
    intro i hi
    rw [Polynomial.coeff_X_pow]
    have hne : i ≠ r := by omega
    simp [hne])
  simpa [Polynomial.coeff_X_pow] using h

/-! ### Elementary Power-Sum Polynomials in `(ZLocal p)[X]` for Exponents `d + 1 < p` -/

theorem sum_range_succ_pow_sub_pow {R : Type*} [CommRing R] (d j : ℕ) :
    ∑ m ∈ Finset.range j, (((m : R) + 1) ^ (d + 1) - (m : R) ^ (d + 1)) = (j : R) ^ (d + 1) := by
  induction j with
  | zero => simp [zero_pow (Nat.succ_ne_zero d)]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- For every `d` with `d + 1 < p`, `∑_{m=0}^{j-1} m^d` is given by `(d + 1)⁻¹ j^{d+1} + Q(j)` for
some polynomial `Q ∈ (ZLocal p)[X]` of degree `≤ d`. -/
theorem exists_powerSumRem (p : ℕ) [Fact p.Prime] :
    ∀ d : ℕ, (hd : d + 1 < p) →
      ∃ Q : Polynomial (ZLocal p),
        (∀ i > d, Q.coeff i = 0) ∧
        ∀ j : ℕ,
          ∑ m ∈ Finset.range j, ((m : ZLocal p) ^ d) =
            invNatZLocal p (d + 1) (Nat.succ_ne_zero d) hd * ((j : ZLocal p) ^ (d + 1)) +
              Q.eval (j : ZLocal p) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have hinv_mul :
        invNatZLocal p (d + 1) (Nat.succ_ne_zero d) hd * (((d + 1 : ℕ) : ZLocal p)) = 1 := by
      ext
      change (((d + 1 : ℕ) : ℚ))⁻¹ * ((d + 1 : ℕ) : ℚ) = 1
      have hne : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      exact inv_mul_cancel₀ hne
    have hsub_ih : ∀ k ∈ Finset.range d,
        ∃ S : Polynomial (ZLocal p),
          (∀ i > d, S.coeff i = 0) ∧
          ∀ j : ℕ, S.eval (j : ZLocal p) = ∑ m ∈ Finset.range j, ((m : ZLocal p) ^ k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_p : k + 1 < p := by omega
      obtain ⟨Qk, hQk_deg, hQk_eval⟩ := ih k hk hk_p
      refine ⟨Polynomial.C (invNatZLocal p (k + 1) (Nat.succ_ne_zero k) hk_p) *
          Polynomial.X ^ (k + 1) + Qk, ?_, ?_⟩
      · intro i hi
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          hQk_deg i (by omega)]
        have hne : i ≠ k + 1 := by omega
        simp [hne]
      · intro j
        simp [hQk_eval j]
    choose Sf hSf_deg hSf_eval using hsub_ih
    let invD := invNatZLocal p (d + 1) (Nat.succ_ne_zero d) hd
    let Q : Polynomial (ZLocal p) :=
      -(Polynomial.C invD *
          ∑ k ∈ (Finset.range d).attach,
            Polynomial.C (((d + 1).choose k.1 : ℕ) : ZLocal p) * Sf k.1 k.2)
    refine ⟨Q, ?_, ?_⟩
    · intro i hi
      unfold Q
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul]
      have hsum0 :
          (∑ k ∈ (Finset.range d).attach,
            Polynomial.C (((d + 1).choose k.1 : ℕ) : ZLocal p) * Sf k.1 k.2).coeff i = 0 := by
        change (Polynomial.lcoeff (ZLocal p) i) _ = 0
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro k _
        change (Polynomial.C (((d + 1).choose k.1 : ℕ) : ZLocal p) * Sf k.1 k.2).coeff i = 0
        rw [Polynomial.coeff_C_mul, hSf_deg k.1 k.2 i hi, mul_zero]
      rw [hsum0, mul_zero, neg_zero]
    · intro j
      have htel := sum_range_succ_pow_sub_pow (R := ZLocal p) d j
      have hbinom_m : ∀ m : ℕ,
          ((m : ZLocal p) + 1) ^ (d + 1) - (m : ZLocal p) ^ (d + 1) =
            (((d + 1 : ℕ) : ZLocal p)) * ((m : ZLocal p) ^ d) +
              ∑ k ∈ Finset.range d,
                (((d + 1).choose k : ℕ) : ZLocal p) * ((m : ZLocal p) ^ k) := by
        intro m
        rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcd_cast : (((d + 1).choose d : ℕ) : ZLocal p) = ((d + 1 : ℕ) : ZLocal p) :=
          congrArg Nat.cast (Nat.choose_succ_self_right d)
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
          Nat.add_sub_cancel_left, pow_one, one_pow]
        have hcomm_sum :
            (∑ x ∈ Finset.range d,
              (m : ZLocal p) ^ x * (((d + 1).choose x : ℕ) : ZLocal p)) =
            ∑ k ∈ Finset.range d,
              (((d + 1).choose k : ℕ) : ZLocal p) * ((m : ZLocal p) ^ k) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hcd_cast, hcomm_sum]
        ring
      have htel2 :
          (j : ZLocal p) ^ (d + 1) =
            (((d + 1 : ℕ) : ZLocal p)) * (∑ m ∈ Finset.range j, ((m : ZLocal p) ^ d)) +
              ∑ k ∈ Finset.range d,
                (((d + 1).choose k : ℕ) : ZLocal p) *
                  (∑ m ∈ Finset.range j, ((m : ZLocal p) ^ k)) := by
        rw [← htel]
        trans ∑ m ∈ Finset.range j,
          ((((d + 1 : ℕ) : ZLocal p)) * ((m : ZLocal p) ^ d) +
            ∑ k ∈ Finset.range d, (((d + 1).choose k : ℕ) : ZLocal p) * ((m : ZLocal p) ^ k))
        · apply Finset.sum_congr rfl
          intro m _
          exact hbinom_m m
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum]
      have hQ_eval :
          Q.eval (j : ZLocal p) =
            -(invD *
                ∑ k ∈ Finset.range d,
                  (((d + 1).choose k : ℕ) : ZLocal p) *
                    (∑ m ∈ Finset.range j, ((m : ZLocal p) ^ k))) := by
        unfold Q
        simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
          eval_finset_sum_poly]
        congr 2
        conv_rhs => rw [← Finset.sum_attach (Finset.range d)]
        apply Finset.sum_congr rfl
        intro k _
        rw [hSf_eval k.1 k.2 j]
      rw [hQ_eval]
      have hmul := congrArg (fun z => invD * z) htel2
      rw [mul_add, ← mul_assoc, hinv_mul, one_mul] at hmul
      unfold invD at hmul ⊢
      linear_combination -hmul

/-! ### Truncated `exp` and `log` Identities over `ZLocal p` Modulo `p^{r + 1}` -/

/-- Truncated logarithm `L_r(X) = ∑_{s=1}^r X^s / s ∈ (ZLocal p)[X]` for `r < p`. -/
noncomputable def truncLogInvZ (p r : ℕ) [Fact p.Prime] (hr : r < p) : Polynomial (ZLocal p) :=
  ∑ s ∈ (Finset.Ico 1 (r + 1)).attach,
    Polynomial.C (invNatZLocal p s.1
      (by have := Finset.mem_Ico.mp s.2; omega)
      (by have := Finset.mem_Ico.mp s.2; omega)) *
    Polynomial.X ^ s.1

/-- Truncated exponential `E_r(Y) = ∑_{m=0}^r Y^m / m! ∈ (ZLocal p)[Y]` for `r < p`. -/
noncomputable def truncExpZ (p r : ℕ) [Fact p.Prime] (hr : r < p) : Polynomial (ZLocal p) :=
  ∑ m ∈ (Finset.range (r + 1)).attach,
    Polynomial.C (invFactorialZLocal p m.1
      (by have := Finset.mem_range.mp m.2; omega)) *
    Polynomial.X ^ m.1

theorem derivative_truncLogQ (r : ℕ) :
    (1 - (Polynomial.X : Polynomial ℚ)) *
        Polynomial.derivative
          (∑ s ∈ Finset.Ico 1 (r + 1), Polynomial.C (((s : ℚ))⁻¹) * Polynomial.X ^ s) =
      1 - Polynomial.X ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
    rw [Finset.sum_Ico_succ_top h1, map_add, mul_add, ih]
    have hder :
        Polynomial.derivative
          (Polynomial.C ((((r + 1 : ℕ) : ℚ))⁻¹) * (Polynomial.X : Polynomial ℚ) ^ (r + 1)) =
        Polynomial.X ^ r := by
      have hr1 : (((r + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      rw [Polynomial.derivative_C_mul_X_pow]
      simp only [Nat.add_sub_cancel, inv_mul_cancel₀ hr1, map_one, one_mul]
    rw [hder, pow_succ]
    ring

theorem derivative_truncExpQ {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.derivative
        (∑ m ∈ Finset.range (r + 1), Polynomial.C (((m ! : ℚ))⁻¹) * (Polynomial.X : Polynomial ℚ) ^ m) =
      (∑ m ∈ Finset.range (r + 1), Polynomial.C (((m ! : ℚ))⁻¹) * Polynomial.X ^ m) -
        Polynomial.C (((r ! : ℚ))⁻¹) * Polynomial.X ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hr
  clear hr
  induction k with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  | succ k ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    rw [map_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hder :
        Polynomial.derivative
          (Polynomial.C (((((k + 1 + 1)! : ℕ) : ℚ))⁻¹) *
            (Polynomial.X : Polynomial ℚ) ^ (k + 1 + 1)) =
        Polynomial.C (((((k + 1)! : ℕ) : ℚ))⁻¹) * Polynomial.X ^ (k + 1) := by
      rw [Polynomial.derivative_C_mul_X_pow]
      simp only [Nat.add_sub_cancel]
      congr 1
      congr 1
      have hk2 : (((k + 1 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      have hk1f : ((((k + 1)! : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
      field_simp [hk2, hk1f]
    rw [hder]
    ring

/-- Universal polynomial cancellation: `E_r(L_r(X)) * (1 - X) - 1` vanishes in degrees `0..r`. -/
theorem truncExpZ_comp_truncLogInvZ_coeff_eq_zero {p r : ℕ} [Fact p.Prime] (hr : r < p) :
    ∀ k ≤ r,
      (((truncExpZ p r hr).comp (truncLogInvZ p r hr)) * (1 - Polynomial.X) - 1).coeff k = 0 := by
  set PZ : Polynomial (ZLocal p) :=
    ((truncExpZ p r hr).comp (truncLogInvZ p r hr)) * (1 - Polynomial.X) - 1
  intro k hk
  suffices hQ : (Polynomial.map (ZLocal p).subtype PZ).coeff k = 0 by
    rw [Polynomial.coeff_map] at hQ
    exact Subtype.ext hQ
  set L : Polynomial ℚ :=
    ∑ s ∈ Finset.Ico 1 (r + 1), Polynomial.C (((s : ℚ))⁻¹) * Polynomial.X ^ s
  set E : Polynomial ℚ :=
    ∑ m ∈ Finset.range (r + 1), Polynomial.C (((m ! : ℚ))⁻¹) * Polynomial.X ^ m
  have hmapL : Polynomial.map (ZLocal p).subtype (truncLogInvZ p r hr) = L := by
    unfold truncLogInvZ L
    rw [Polynomial.map_sum]
    conv_rhs => rw [← Finset.sum_attach (Finset.Ico 1 (r + 1))]
    apply Finset.sum_congr rfl
    intro s _
    simp [invNatZLocal]
  have hmapE : Polynomial.map (ZLocal p).subtype (truncExpZ p r hr) = E := by
    unfold truncExpZ E
    rw [Polynomial.map_sum]
    conv_rhs => rw [← Finset.sum_attach (Finset.range (r + 1))]
    apply Finset.sum_congr rfl
    intro m _
    simp [invFactorialZLocal]
  have hmapP :
      Polynomial.map (ZLocal p).subtype PZ = (E.comp L) * (1 - Polynomial.X) - 1 := by
    unfold PZ
    simp [Polynomial.map_comp, hmapE, hmapL]
  rw [hmapP]
  set PQ : Polynomial ℚ := (E.comp L) * (1 - Polynomial.X) - 1
  have hL0 : L.eval 0 = 0 := by
    unfold L
    rw [eval_finset_sum_poly]
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs0 : s ≠ 0 := by omega
    simp [zero_pow hs0]
  have hE0 : E.eval 0 = 1 := by
    unfold E
    rw [eval_finset_sum_poly, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      simp [zero_pow hm0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos r)))
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold PQ
    simp [hL0, hE0]
  · have hr1 : 1 ≤ r := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
    have hderP :
        Polynomial.derivative PQ =
          -(Polynomial.X ^ r * E.comp L +
              Polynomial.C (((r ! : ℚ))⁻¹) * (1 - Polynomial.X ^ r) * L ^ r) := by
      unfold PQ
      rw [map_sub, Polynomial.derivative_one, sub_zero, Polynomial.derivative_mul,
        Polynomial.derivative_comp, map_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_sub]
      have hE_der : Polynomial.derivative E =
          E - Polynomial.C (((r ! : ℚ))⁻¹) * Polynomial.X ^ r :=
        derivative_truncExpQ hr1
      have hL_der : (1 - (Polynomial.X : Polynomial ℚ)) * Polynomial.derivative L =
          1 - Polynomial.X ^ r :=
        derivative_truncLogQ r
      rw [hE_der]
      have h1 :
          ((E - Polynomial.C (((r ! : ℚ))⁻¹) * Polynomial.X ^ r).comp L *
              Polynomial.derivative L) * (1 - Polynomial.X) +
            E.comp L * (-1) =
          (E - Polynomial.C (((r ! : ℚ))⁻¹) * Polynomial.X ^ r).comp L *
              ((1 - Polynomial.X) * Polynomial.derivative L) - E.comp L := by
        ring
      have h2 :
          Polynomial.derivative L *
              (E - Polynomial.C (((r ! : ℚ))⁻¹) * Polynomial.X ^ r).comp L *
              (1 - Polynomial.X) + E.comp L * (-1) =
          ((E - Polynomial.C (((r ! : ℚ))⁻¹) * Polynomial.X ^ r).comp L *
              Polynomial.derivative L) * (1 - Polynomial.X) + E.comp L * (-1) := by
        ring
      rw [h2, h1, hL_der]
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      ring
    have hXdvdL : (Polynomial.X : Polynomial ℚ) ∣ L := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hL0
    have hXrdvd : (Polynomial.X : Polynomial ℚ) ^ r ∣ Polynomial.derivative PQ := by
      rw [hderP]
      apply dvd_neg.mpr
      apply dvd_add
      · exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXdvdL r) _
    have hj_lt : j < r := by omega
    have hder_j : (Polynomial.derivative PQ).coeff j = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hXrdvd) j hj_lt
    rw [Polynomial.coeff_derivative] at hder_j
    have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hder_j).resolve_right hj1

theorem eval_dvd_of_coeff_le_eq_zero {p r : ℕ} [Fact p.Prime] {G : Polynomial (ZLocal p)}
    (hG : ∀ k ≤ r, G.coeff k = 0) {x : ZLocal p} (hx : (p : ZLocal p) ∣ x) :
    ((p : ZLocal p) ^ (r + 1)) ∣ G.eval x := by
  have hXdvd : (Polynomial.X : Polynomial (ZLocal p)) ^ (r + 1) ∣ G := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    exact hG k (Nat.lt_succ_iff.mp hk)
  obtain ⟨H, hH⟩ := hXdvd
  rw [hH, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx (r + 1)) _

/-- Modulo `p^{r + 1}`, `(1 - x)⁻¹ ≡ E_r(L_r(x))` whenever `p ∣ x` in `ZLocal p` (`r < p`). -/
theorem inv_one_sub_sub_truncExp_truncLog_dvd {p r : ℕ} [Fact p.Prime] (hr : r < p)
    {x inv_x : ZLocal p} (hx : (p : ZLocal p) ∣ x) (hinv : inv_x * (1 - x) = 1) :
    ((p : ZLocal p) ^ (r + 1)) ∣
      (inv_x - (truncExpZ p r hr).eval ((truncLogInvZ p r hr).eval x)) := by
  set PZ : Polynomial (ZLocal p) :=
    ((truncExpZ p r hr).comp (truncLogInvZ p r hr)) * (1 - Polynomial.X) - 1
  have hdvd1 : ((p : ZLocal p) ^ (r + 1)) ∣ PZ.eval x :=
    eval_dvd_of_coeff_le_eq_zero (truncExpZ_comp_truncLogInvZ_coeff_eq_zero hr) hx
  have hPZ_eval :
      PZ.eval x = (truncExpZ p r hr).eval ((truncLogInvZ p r hr).eval x) * (1 - x) - 1 := by
    unfold PZ
    simp
  have hrel :
      inv_x - (truncExpZ p r hr).eval ((truncLogInvZ p r hr).eval x) =
        -(inv_x * PZ.eval x) := by
    rw [hPZ_eval]
    calc inv_x - (truncExpZ p r hr).eval ((truncLogInvZ p r hr).eval x)
      _ = inv_x - (truncExpZ p r hr).eval ((truncLogInvZ p r hr).eval x) * (inv_x * (1 - x)) := by
        rw [hinv, mul_one]
      _ = -(inv_x * ((truncExpZ p r hr).eval ((truncLogInvZ p r hr).eval x) * (1 - x) - 1)) := by
        ring
  rw [hrel]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right hdvd1 inv_x)

/-- Modulo `p^{r + 1}`, `E_r(u + v) ≡ E_r(u) * E_r(v)` whenever `p ∣ u` and `p ∣ v` (`r < p`). -/
theorem truncExpZ_add_sub_mul_dvd {p r : ℕ} [Fact p.Prime] (hr : r < p)
    {u v : ZLocal p} (hu : (p : ZLocal p) ∣ u) (hv : (p : ZLocal p) ∣ v) :
    ((p : ZLocal p) ^ (r + 1)) ∣
      ((truncExpZ p r hr).eval (u + v) -
        (truncExpZ p r hr).eval u * (truncExpZ p r hr).eval v) := by
  have hE_eval : ∀ z : ZLocal p,
      (truncExpZ p r hr).eval z =
        ∑ m ∈ (Finset.range (r + 1)).attach,
          invFactorialZLocal p m.1 (by have := Finset.mem_range.mp m.2; omega) * z ^ m.1 := by
    intro z
    unfold truncExpZ
    rw [eval_finset_sum_poly]
    apply Finset.sum_congr rfl
    intro m _
    simp
  rw [hE_eval (u + v), hE_eval u, hE_eval v, Finset.sum_mul_sum, ← Finset.sum_product']
  set S := (Finset.range (r + 1)).attach ×ˢ (Finset.range (r + 1)).attach
  have hsplit :
      (∑ x ∈ S,
        (invFactorialZLocal p x.1.1 (by have := Finset.mem_range.mp x.1.2; omega) * u ^ x.1.1) *
          (invFactorialZLocal p x.2.1 (by have := Finset.mem_range.mp x.2.2; omega) * v ^ x.2.1)) =
      (∑ x ∈ S.filter (fun x => x.1.1 + x.2.1 ≤ r),
        (invFactorialZLocal p x.1.1 (by have := Finset.mem_range.mp x.1.2; omega) * u ^ x.1.1) *
          (invFactorialZLocal p x.2.1 (by have := Finset.mem_range.mp x.2.2; omega) * v ^ x.2.1)) +
      (∑ x ∈ S.filter (fun x => ¬ (x.1.1 + x.2.1 ≤ r)),
        (invFactorialZLocal p x.1.1 (by have := Finset.mem_range.mp x.1.2; omega) * u ^ x.1.1) *
          (invFactorialZLocal p x.2.1 (by have := Finset.mem_range.mp x.2.2; omega) * v ^ x.2.1)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => x.1.1 + x.2.1 ≤ r) _).symm
  change ((p : ZLocal p) ^ (r + 1)) ∣
    ((∑ m ∈ (Finset.range (r + 1)).attach,
        invFactorialZLocal p m.1 (by have := Finset.mem_range.mp m.2; omega) * (u + v) ^ m.1) -
      ∑ x ∈ S,
        (invFactorialZLocal p x.1.1 (by have := Finset.mem_range.mp x.1.2; omega) * u ^ x.1.1) *
          (invFactorialZLocal p x.2.1 (by have := Finset.mem_range.mp x.2.2; omega) * v ^ x.2.1))
  rw [hsplit]
  have hlow_eq :
      (∑ m ∈ (Finset.range (r + 1)).attach,
        invFactorialZLocal p m.1 (by have := Finset.mem_range.mp m.2; omega) * (u + v) ^ m.1) =
      ∑ x ∈ S.filter (fun x => x.1.1 + x.2.1 ≤ r),
        (invFactorialZLocal p x.1.1 (by have := Finset.mem_range.mp x.1.2; omega) * u ^ x.1.1) *
          (invFactorialZLocal p x.2.1 (by have := Finset.mem_range.mp x.2.2; omega) * v ^ x.2.1) := by
    have hexpand :
        (∑ m ∈ (Finset.range (r + 1)).attach,
          invFactorialZLocal p m.1 (by have := Finset.mem_range.mp m.2; omega) * (u + v) ^ m.1) =
        ∑ m ∈ (Finset.range (r + 1)).attach,
          ∑ k ∈ Finset.range (m.1 + 1),
            invFactorialZLocal p m.1 (by have := Finset.mem_range.mp m.2; omega) *
              (((m.1.choose k : ℕ) : ZLocal p) * u ^ k * v ^ (m.1 - k)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hexpand, Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun mk hmk =>
        (⟨mk.2, by
          simp only [Finset.mem_sigma, Finset.mem_range] at hmk
          have := Finset.mem_range.mp mk.1.2
          rw [Finset.mem_range]
          omega⟩,
         ⟨mk.1.1 - mk.2, by
          have := Finset.mem_range.mp mk.1.2
          rw [Finset.mem_range]
          omega⟩))
      (fun ab hab =>
        ⟨⟨ab.1.1 + ab.2.1, by
          simp only [Finset.mem_filter] at hab
          rw [Finset.mem_range]
          omega⟩,
         ab.1.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, k⟩ hmk
      simp only [Finset.mem_sigma, Finset.mem_range] at hmk
      have hm := Finset.mem_range.mp m.2
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and]
      omega
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_sigma, Finset.mem_attach, Finset.mem_range, true_and]
      omega
    · rintro ⟨m, k⟩ hmk
      simp only [Finset.mem_sigma, Finset.mem_range] at hmk
      have hkm : k ≤ m.1 := by omega
      ext
      · dsimp
        omega
      · exact heq_of_eq rfl
    · rintro ⟨a, b⟩ _
      ext <;> simp
    · rintro ⟨m, k⟩ hmk
      simp only [Finset.mem_sigma, Finset.mem_range] at hmk
      have hkm : k ≤ m.1 := by omega
      ext
      push_cast
      simp only [invFactorialZLocal]
      have hchoose_q :
          (m.1.choose k : ℚ) * (k ! : ℚ) * ((m.1 - k)! : ℚ) = (m.1 ! : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
      have hm0 : (m.1 ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m.1)
      have hk0 : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk0 : ((m.1 - k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m.1 - k))
      field_simp [hm0, hk0, hmk0]
      rw [← hchoose_q]
      ring
  rw [hlow_eq, sub_add_cancel_left]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  rintro ⟨a, b⟩ hab
  simp only [Finset.mem_filter] at hab
  have hab_ge : r + 1 ≤ a.1 + b.1 := by omega
  have hp_ab : ((p : ZLocal p) ^ (a.1 + b.1)) ∣ (u ^ a.1 * v ^ b.1) := by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hu a.1) (pow_dvd_pow_of_dvd hv b.1)
  have hp_r1 : ((p : ZLocal p) ^ (r + 1)) ∣ (u ^ a.1 * v ^ b.1) :=
    dvd_trans (pow_dvd_pow (p : ZLocal p) hab_ge) hp_ab
  have hrew :
      (invFactorialZLocal p a.1 (by have := Finset.mem_range.mp a.2; omega) * u ^ a.1) *
        (invFactorialZLocal p b.1 (by have := Finset.mem_range.mp b.2; omega) * v ^ b.1) =
      (invFactorialZLocal p a.1 (by have := Finset.mem_range.mp a.2; omega) *
        invFactorialZLocal p b.1 (by have := Finset.mem_range.mp b.2; omega)) *
        (u ^ a.1 * v ^ b.1) := by
    ring
  rw [hrew]
  exact dvd_mul_of_dvd_right hp_r1 _

theorem prime_dvd_truncLogInvZ_eval {p r : ℕ} [Fact p.Prime] (hr : r < p)
    {x : ZLocal p} (hx : (p : ZLocal p) ∣ x) :
    (p : ZLocal p) ∣ (truncLogInvZ p r hr).eval x := by
  unfold truncLogInvZ
  rw [eval_finset_sum_poly]
  apply Finset.dvd_sum
  intro s _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hs1 : s.1 ≠ 0 := by
    have := Finset.mem_Ico.mp s.2
    omega
  exact dvd_mul_of_dvd_right (dvd_trans hx (dvd_pow_self x hs1)) _

/-- Modulo `p^{r + 1}`, `d_j ≡ E_r(∑_{m=0}^{j-1} L_r(E_m))` for every `j ∈ ℕ` (`r < p`). -/
theorem dSeq_sub_truncExp_sum_truncLog_dvd {p r : ℕ} [Fact p.Prime] (hr : r < p) (j : ℕ) :
    ((p : ZLocal p) ^ (r + 1)) ∣
      (dSeq p j -
        (truncExpZ p r hr).eval
          (∑ m ∈ Finset.range j,
            (truncLogInvZ p r hr).eval (blockPerturb p m : ZLocal p))) := by
  induction j with
  | zero =>
    unfold dSeq truncExpZ
    rw [Finset.prod_range_zero, Finset.sum_range_zero, eval_finset_sum_poly,
      Finset.sum_eq_single ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩]
    · have h0 : invFactorialZLocal p 0 (Fact.out : p.Prime).pos = 1 := by
        ext
        simp [invFactorialZLocal]
      simp [h0]
    · intro m _ hm0
      have hne : m.1 ≠ 0 := fun h => hm0 (Subtype.ext h)
      simp [zero_pow hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_attach _ _))
  | succ j ih =>
    have hd_succ :
        dSeq p (j + 1) =
          dSeq p j *
            ⟨((1 : ℤ) : ℚ) / ((1 - blockPerturb p j : ℤ) : ℚ),
              div_int_mem_zLocal (one_sub_blockPerturb_zmod_ne_zero p j)⟩ := by
      unfold dSeq
      rw [Finset.prod_range_succ]
    set inv_j : ZLocal p :=
      ⟨((1 : ℤ) : ℚ) / ((1 - blockPerturb p j : ℤ) : ℚ),
        div_int_mem_zLocal (one_sub_blockPerturb_zmod_ne_zero p j)⟩
    have hinv_j : inv_j * (1 - (blockPerturb p j : ZLocal p)) = 1 := by
      ext
      unfold inv_j
      push_cast
      have hnz : ((1 - blockPerturb p j : ℤ) : ℚ) ≠ 0 := by
        intro hz
        apply one_sub_blockPerturb_zmod_ne_zero p j
        have hz_int : (1 - blockPerturb p j : ℤ) = 0 := Int.cast_eq_zero.mp hz
        simp [hz_int]
      have h1 : (1 - (blockPerturb p j : ℚ)) = ((1 - blockPerturb p j : ℤ) : ℚ) := by
        push_cast
        rfl
      rw [h1]
      exact div_mul_cancel₀ 1 hnz
    have hp_Em : ∀ m : ℕ, (p : ZLocal p) ∣ (blockPerturb p m : ZLocal p) := by
      intro m
      obtain ⟨c, hc⟩ := prime_dvd_blockPerturb p m
      refine ⟨(c : ZLocal p), ?_⟩
      exact_mod_cast hc
    set U := ∑ m ∈ Finset.range j, (truncLogInvZ p r hr).eval (blockPerturb p m : ZLocal p)
    set V := (truncLogInvZ p r hr).eval (blockPerturb p j : ZLocal p)
    have hp_U : (p : ZLocal p) ∣ U :=
      Finset.dvd_sum fun m _ => prime_dvd_truncLogInvZ_eval hr (hp_Em m)
    have hp_V : (p : ZLocal p) ∣ V := prime_dvd_truncLogInvZ_eval hr (hp_Em j)
    have hdvd_inv := inv_one_sub_sub_truncExp_truncLog_dvd hr (hp_Em j) hinv_j
    have hdvd_add := truncExpZ_add_sub_mul_dvd hr hp_U hp_V
    rw [hd_succ, Finset.sum_range_succ]
    change ((p : ZLocal p) ^ (r + 1)) ∣
      (dSeq p j * inv_j - (truncExpZ p r hr).eval (U + V))
    have hsplit :
        dSeq p j * inv_j - (truncExpZ p r hr).eval (U + V) =
          (dSeq p j - (truncExpZ p r hr).eval U) * inv_j +
            (truncExpZ p r hr).eval U * (inv_j - (truncExpZ p r hr).eval V) -
            ((truncExpZ p r hr).eval (U + V) -
              (truncExpZ p r hr).eval U * (truncExpZ p r hr).eval V) := by
      ring
    rw [hsplit]
    apply _root_.dvd_sub
    · apply dvd_add
      · exact dvd_mul_of_dvd_left ih inv_j
      · exact dvd_mul_of_dvd_right hdvd_inv _
    · exact hdvd_add

/-! ### Step 3: The `HasExcess` `p`-Weight Filtration on `(ZLocal p)[X]` -/

/-- A polynomial `f ∈ (ZLocal p)[X]` has `p`-weight excess `k` if `p^{d + k} ∣ f.coeff d` for
every degree `d ∈ ℕ`. -/
def HasExcess (p k : ℕ) [Fact p.Prime] (f : Polynomial (ZLocal p)) : Prop :=
  ∀ d : ℕ, ((p : ZLocal p) ^ (d + k)) ∣ f.coeff d

theorem HasExcess.zero (p k : ℕ) [Fact p.Prime] : HasExcess p k 0 :=
  fun _ => by simp

theorem HasExcess.add {p k : ℕ} [Fact p.Prime] {f g : Polynomial (ZLocal p)}
    (hf : HasExcess p k f) (hg : HasExcess p k g) : HasExcess p k (f + g) := by
  intro d
  rw [Polynomial.coeff_add]
  exact dvd_add (hf d) (hg d)

theorem HasExcess.neg {p k : ℕ} [Fact p.Prime] {f : Polynomial (ZLocal p)}
    (hf : HasExcess p k f) : HasExcess p k (-f) := by
  intro d
  rw [Polynomial.coeff_neg]
  exact dvd_neg.mpr (hf d)

theorem HasExcess.sub {p k : ℕ} [Fact p.Prime] {f g : Polynomial (ZLocal p)}
    (hf : HasExcess p k f) (hg : HasExcess p k g) : HasExcess p k (f - g) := by
  intro d
  rw [Polynomial.coeff_sub]
  exact dvd_sub (hf d) (hg d)

theorem HasExcess.C_mul {p k : ℕ} [Fact p.Prime] (c : ZLocal p) {f : Polynomial (ZLocal p)}
    (hf : HasExcess p k f) : HasExcess p k (Polynomial.C c * f) := by
  intro d
  rw [Polynomial.coeff_C_mul]
  exact dvd_mul_of_dvd_right (hf d) c

theorem HasExcess.sum {p k : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (ZLocal p)) (hf : ∀ i ∈ s, HasExcess p k (f i)) :
    HasExcess p k (∑ i ∈ s, f i) := by
  intro d
  change ((p : ZLocal p) ^ (d + k)) ∣ (Polynomial.lcoeff (ZLocal p) d) (∑ i ∈ s, f i)
  rw [map_sum]
  exact Finset.dvd_sum fun i hi => hf i hi d

theorem HasExcess.mono {p k₁ k₂ : ℕ} [Fact p.Prime] (hle : k₁ ≤ k₂)
    {f : Polynomial (ZLocal p)} (hf : HasExcess p k₂ f) : HasExcess p k₁ f := by
  intro d
  exact dvd_trans (pow_dvd_pow (p : ZLocal p) (by omega)) (hf d)

theorem HasExcess.mul {p k₁ k₂ : ℕ} [Fact p.Prime] {f g : Polynomial (ZLocal p)}
    (hf : HasExcess p k₁ f) (hg : HasExcess p k₂ g) :
    HasExcess p (k₁ + k₂) (f * g) := by
  intro d
  rw [Polynomial.coeff_mul]
  apply Finset.dvd_sum
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  have hdvd_prod :
      ((p : ZLocal p) ^ ((ab.1 + k₁) + (ab.2 + k₂))) ∣ (f.coeff ab.1 * g.coeff ab.2) := by
    rw [pow_add]
    exact mul_dvd_mul (hf ab.1) (hg ab.2)
  have heq : (ab.1 + k₁) + (ab.2 + k₂) = d + (k₁ + k₂) := by omega
  rwa [heq] at hdvd_prod

theorem HasExcess.pow_zero_excess {p : ℕ} [Fact p.Prime] {f : Polynomial (ZLocal p)}
    (hf : HasExcess p 0 f) (m : ℕ) : HasExcess p 0 (f ^ m) := by
  induction m with
  | zero =>
    intro d
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs with hd0
    · subst hd0
      simp
    · simp
  | succ m ih =>
    rw [pow_succ]
    simpa using HasExcess.mul ih hf

theorem HasExcess.pow_pos {p : ℕ} [Fact p.Prime] {f : Polynomial (ZLocal p)}
    (hf : HasExcess p 1 f) : ∀ {s : ℕ}, 1 ≤ s → HasExcess p s (f ^ s) := by
  intro s hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hs
  clear hs
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : k + 1 + 1 = (k + 1) + 1 := rfl
    rw [pow_succ]
    exact HasExcess.mul ih hf

/-- Perturbing a `HasExcess p 0` polynomial by a `HasExcess p 1` polynomial changes `E_r` by a
`HasExcess p 1` polynomial! -/
theorem HasExcess.truncExpZ_add_sub {p r : ℕ} [Fact p.Prime] (hr : r < p)
    {A B : Polynomial (ZLocal p)} (hA : HasExcess p 0 A) (hB : HasExcess p 1 B) :
    HasExcess p 1 ((truncExpZ p r hr).comp (A + B) - (truncExpZ p r hr).comp A) := by
  unfold truncExpZ
  rw [Polynomial.sum_comp, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
  apply HasExcess.sum
  intro m _
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [← mul_sub]
  apply HasExcess.C_mul
  rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
  · rw [hm0, pow_zero, pow_zero, sub_self]
    exact HasExcess.zero p 1
  · have hbinom :
        (A + B) ^ m.1 - A ^ m.1 =
          ∑ k ∈ Finset.range m.1,
            Polynomial.C ((m.1.choose k : ℕ) : ZLocal p) * (A ^ k * B ^ (m.1 - k)) := by
      rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one, add_sub_cancel_right]
      apply Finset.sum_congr rfl
      intro k _
      have hcast : ((m.1.choose k : ℕ) : Polynomial (ZLocal p)) =
          Polynomial.C ((m.1.choose k : ℕ) : ZLocal p) := by simp
      rw [hcast]
      ring
    rw [hbinom]
    apply HasExcess.sum
    intro k hk
    rw [Finset.mem_range] at hk
    apply HasExcess.C_mul
    have hmk_pos : 1 ≤ m.1 - k := by omega
    have hAB : HasExcess p (0 + (m.1 - k)) (A ^ k * B ^ (m.1 - k)) :=
      HasExcess.mul (HasExcess.pow_zero_excess hA k) (HasExcess.pow_pos hB hmk_pos)
    exact HasExcess.mono (by omega) hAB

/-- **Key Vanishing Lemma for `HasExcess p 1`**: the `r`-th forward difference at `0` of ANY
polynomial `W ∈ (ZLocal p)[X]` with `HasExcess p 1 W` vanishes modulo `p^{r + 1}`! -/
theorem HasExcess.alternating_sum_dvd {p : ℕ} [Fact p.Prime] (r : ℕ)
    {W : Polynomial (ZLocal p)} (hW : HasExcess p 1 W) :
    ((p : ZLocal p) ^ (r + 1)) ∣
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) * W.eval (j : ZLocal p) := by
  have hW_decomp := poly_eq_sum_range_of_coeff_gt_zero W W.natDegree
    (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  have hswap :
      (∑ j ∈ Finset.range (r + 1),
        (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) * W.eval (j : ZLocal p)) =
      ∑ d ∈ Finset.range (W.natDegree + 1),
        W.coeff d *
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) * (j : ZLocal p) ^ d := by
    trans ∑ j ∈ Finset.range (r + 1),
      ∑ d ∈ Finset.range (W.natDegree + 1),
        W.coeff d * ((-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) * (j : ZLocal p) ^ d)
    · apply Finset.sum_congr rfl
      intro j _
      conv_lhs =>
        arg 2
        rw [hW_decomp]
      rw [eval_finset_sum_poly, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.mul_sum]
  rw [hswap]
  apply Finset.dvd_sum
  intro d _
  rcases lt_or_ge d r with hlt | hge
  · rw [sum_alternating_choose_pow_lt hlt, mul_zero]
    exact dvd_zero _
  · have hdvd_d : ((p : ZLocal p) ^ (r + 1)) ∣ W.coeff d :=
      dvd_trans (pow_dvd_pow (p : ZLocal p) (by omega)) (hW d)
    exact dvd_mul_of_dvd_left hdvd_d _

/-- Evaluation of the `r`-th forward difference at `0` of `H(p X)` modulo `p^{r + 1}`:
`∑_{j=0}^r (-1)^{r - j} binom(r, j) H(p j) ≡ (H.coeff r) * p^r * r! (mod p^{r + 1})`. -/
theorem alternating_sum_comp_mul_p_dvd (p r : ℕ) [Fact p.Prime] (H : Polynomial (ZLocal p)) :
    ((p : ZLocal p) ^ (r + 1)) ∣
      ((∑ j ∈ Finset.range (r + 1),
          (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) *
            H.eval ((p : ZLocal p) * (j : ZLocal p))) -
        H.coeff r * (p : ZLocal p) ^ r * ((r ! : ℕ) : ZLocal p)) := by
  set D := max H.natDegree r
  have hH_decomp := poly_eq_sum_range_of_coeff_gt_zero H D (fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hi))
  have hswap :
      (∑ j ∈ Finset.range (r + 1),
        (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) *
          H.eval ((p : ZLocal p) * (j : ZLocal p))) =
      ∑ d ∈ Finset.range (D + 1),
        H.coeff d * (p : ZLocal p) ^ d *
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) * (j : ZLocal p) ^ d := by
    trans ∑ j ∈ Finset.range (r + 1),
      ∑ d ∈ Finset.range (D + 1),
        (H.coeff d * (p : ZLocal p) ^ d) *
          ((-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) * (j : ZLocal p) ^ d)
    · apply Finset.sum_congr rfl
      intro j _
      conv_lhs =>
        arg 2
        rw [hH_decomp]
      rw [eval_finset_sum_poly, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_pow]
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.mul_sum]
  rw [hswap]
  have hr_mem : r ∈ Finset.range (D + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  rw [← Finset.add_sum_erase _ _ hr_mem, sum_alternating_choose_pow_self r]
  simp only [add_sub_cancel_left]
  apply Finset.dvd_sum
  intro d hd_mem
  rcases Finset.mem_erase.mp hd_mem with ⟨hdr, _⟩
  rcases lt_or_gt_of_ne hdr with hlt | hgt
  · rw [sum_alternating_choose_pow_lt hlt, mul_zero]
    exact dvd_zero _
  · have hp_d : ((p : ZLocal p) ^ (r + 1)) ∣ (p : ZLocal p) ^ d :=
      pow_dvd_pow (p : ZLocal p) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_d (H.coeff d)) _

/-! ### Principal and Remainder Polynomial Decomposition of `∑_{m=0}^{j-1} L_r(E_m)` -/

/-- The principal polynomial `F_{prin}(T) = w_p T + ∑_{u=1}^{p-2} (b_u / (u + 1)) T^{u + 1} ∈ (ZLocal p)[T]`. -/
noncomputable def prinPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZLocal p) :=
  Polynomial.C (wilsonQuotient p : ZLocal p) * Polynomial.X +
    ∑ u ∈ (Finset.Ico 1 (p - 1)).attach,
      Polynomial.C ((bInt p u.1 : ZLocal p) *
        invNatZLocal p (u.1 + 1)
          (by have := Finset.mem_Ico.mp u.2; omega)
          (by have := Finset.mem_Ico.mp u.2; omega)) *
      Polynomial.X ^ (u.1 + 1)

theorem hasExcess_zero_comp_mul_p (p : ℕ) [Fact p.Prime] (F : Polynomial (ZLocal p)) :
    HasExcess p 0 (F.comp (Polynomial.C (p : ZLocal p) * Polynomial.X)) := by
  have hF := poly_eq_sum_range_of_coeff_gt_zero F F.natDegree
    (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  conv =>
    arg 3
    rw [hF]
  rw [Polynomial.sum_comp]
  apply HasExcess.sum
  intro m _
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  intro d
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hdm
  · subst hdm
    simp only [Nat.add_zero, mul_one]
    exact dvd_mul_left _ _
  · simp

/-- The base perturbation polynomial `E^{(0)}(Y) = p w_p + ∑_{u=1}^{p-2} b_u p^{u+1} Y^u ∈ (ZLocal p)[Y]`. -/
noncomputable def basePerturbPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZLocal p) :=
  Polynomial.C ((p : ZLocal p) * (wilsonQuotient p : ZLocal p)) +
    ∑ u ∈ Finset.Ico 1 (p - 1),
      Polynomial.C ((bInt p u : ZLocal p) * ((p : ZLocal p) ^ (u + 1))) * Polynomial.X ^ u

theorem hasExcess_one_basePerturbPoly (p : ℕ) [Fact p.Prime] :
    HasExcess p 1 (basePerturbPoly p) := by
  unfold basePerturbPoly
  apply HasExcess.add
  · intro d
    rw [Polynomial.coeff_C]
    split_ifs with hd0
    · subst hd0
      simp only [zero_add, pow_one]
      exact dvd_mul_right (p : ZLocal p) _
    · simp
  · apply HasExcess.sum
    intro u _ d
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hdu
    · subst hdu
      simp only [mul_one]
      exact dvd_mul_left _ _
    · simp

theorem blockPerturb_zLocal_eq (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (blockPerturb p m : ZLocal p) =
      (basePerturbPoly p).eval (m : ZLocal p) +
        (m : ZLocal p) ^ (p - 1) * (p : ZLocal p) ^ (p - 1) := by
  have h := blockPerturb_eq p m
  have hcast : ((blockPerturb p m : ℤ) : ZLocal p) =
      (p : ZLocal p) * (wilsonQuotient p : ZLocal p) +
        (∑ u ∈ Finset.Ico 1 (p - 1),
          (bInt p u : ZLocal p) * (m : ZLocal p) ^ u * (p : ZLocal p) ^ (u + 1)) +
        (m : ZLocal p) ^ (p - 1) * (p : ZLocal p) ^ (p - 1) := by
    conv_lhs => rw [h]
    push_cast
    rfl
  rw [hcast]
  unfold basePerturbPoly
  simp only [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum_poly,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Discrete integration of a polynomial `G ∈ (ZLocal p)[Y]` with `HasExcess p s G` (`s ≥ 2`,
`r < p`): there exists `R ∈ (ZLocal p)[X]` with `HasExcess p 1 R` such that
`∑_{m=0}^{j-1} G(m) ≡ R(j) (mod p^{r + 1})` for all `j ∈ ℕ`. -/
theorem exists_discrete_integral_of_excess_ge_two {p r s : ℕ} [Fact p.Prime]
    (hr : r < p) (hs : 2 ≤ s) {G : Polynomial (ZLocal p)} (hG : HasExcess p s G) :
    ∃ R : Polynomial (ZLocal p),
      HasExcess p 1 R ∧
      ∀ j : ℕ, ((p : ZLocal p) ^ (r + 1)) ∣
        ((∑ m ∈ Finset.range j, G.eval (m : ZLocal p)) - R.eval (j : ZLocal p)) := by
  have hG_decomp := poly_eq_sum_range_of_coeff_gt_zero G G.natDegree
    (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  set lowSet := (Finset.range (G.natDegree + 1)).filter (fun d => d + s ≤ r)
  have hsub_rem : ∀ d ∈ lowSet,
      ∃ Sd : Polynomial (ZLocal p),
        (∀ i > d + 1, Sd.coeff i = 0) ∧
        ∀ j : ℕ, Sd.eval (j : ZLocal p) = ∑ m ∈ Finset.range j, ((m : ZLocal p) ^ d) := by
    intro d hd_mem
    rw [Finset.mem_filter] at hd_mem
    have hdp : d + 1 < p := by omega
    obtain ⟨Qd, hQd_deg, hQd_eval⟩ := exists_powerSumRem p d hdp
    refine ⟨Polynomial.C (invNatZLocal p (d + 1) (Nat.succ_ne_zero d) hdp) *
        Polynomial.X ^ (d + 1) + Qd, ?_, ?_⟩
    · intro i hi
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        hQd_deg i (by omega)]
      have hne : i ≠ d + 1 := by omega
      simp [hne]
    · intro j
      simp [hQd_eval j]
  choose Sdf hSdf_deg hSdf_eval using hsub_rem
  let R : Polynomial (ZLocal p) :=
    ∑ d ∈ lowSet.attach, Polynomial.C (G.coeff d.1) * Sdf d.1 d.2
  refine ⟨R, ?_, ?_⟩
  · apply HasExcess.sum
    intro d _ i
    rw [Polynomial.coeff_C_mul]
    by_cases hle : i ≤ d.1 + 1
    · have hi_le : i + 1 ≤ d.1 + s := by omega
      have hdvd : ((p : ZLocal p) ^ (i + 1)) ∣ G.coeff d.1 :=
        dvd_trans (pow_dvd_pow (p : ZLocal p) hi_le) (hG d.1)
      exact dvd_mul_of_dvd_left hdvd _
    · rw [hSdf_deg d.1 d.2 i (by omega), mul_zero]
      exact dvd_zero _
  · intro j
    have hsum_G :
        (∑ m ∈ Finset.range j, G.eval (m : ZLocal p)) =
          (∑ d ∈ lowSet, G.coeff d * ∑ m ∈ Finset.range j, ((m : ZLocal p) ^ d)) +
          (∑ d ∈ (Finset.range (G.natDegree + 1)).filter (fun d => ¬ (d + s ≤ r)),
            G.coeff d * ∑ m ∈ Finset.range j, ((m : ZLocal p) ^ d)) := by
      have h1 :
          (∑ m ∈ Finset.range j, G.eval (m : ZLocal p)) =
            ∑ d ∈ Finset.range (G.natDegree + 1),
              G.coeff d * ∑ m ∈ Finset.range j, ((m : ZLocal p) ^ d) := by
        trans ∑ m ∈ Finset.range j,
          ∑ d ∈ Finset.range (G.natDegree + 1), G.coeff d * (m : ZLocal p) ^ d
        · apply Finset.sum_congr rfl
          intro m _
          conv_lhs => rw [hG_decomp]
          rw [eval_finset_sum_poly]
          apply Finset.sum_congr rfl
          intro d _
          simp
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.mul_sum]
      rw [h1]
      exact (Finset.sum_filter_add_sum_filter_not
        (Finset.range (G.natDegree + 1)) (fun d => d + s ≤ r) _).symm
    have hR_eval :
        R.eval (j : ZLocal p) =
          ∑ d ∈ lowSet, G.coeff d * ∑ m ∈ Finset.range j, ((m : ZLocal p) ^ d) := by
      unfold R
      rw [eval_finset_sum_poly]
      conv_rhs => rw [← Finset.sum_attach lowSet]
      apply Finset.sum_congr rfl
      intro d _
      rw [Polynomial.eval_mul, Polynomial.eval_C, hSdf_eval d.1 d.2 j]
    rw [hsum_G, hR_eval, add_sub_cancel_left]
    apply Finset.dvd_sum
    intro d hd_mem
    rw [Finset.mem_filter] at hd_mem
    have hge : r + 1 ≤ d + s := by omega
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ZLocal p) hge) (hG d)) _

/-- Discrete integration of the `s = 1` linear term `∑_{m=0}^{j-1} E^{(0)}(m)`:
equals `F_{prin}(p j) + R₁(j)` in `ZLocal p`, where `HasExcess p 1 R₁`. -/
theorem exists_discrete_integral_basePerturbPoly (p : ℕ) [Fact p.Prime] :
    ∃ R₁ : Polynomial (ZLocal p),
      HasExcess p 1 R₁ ∧
      ∀ j : ℕ,
        ∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p) =
          (prinPoly p).eval ((p : ZLocal p) * (j : ZLocal p)) + R₁.eval (j : ZLocal p) := by
  have hQu : ∀ (u : ℕ) (hu : u ∈ Finset.Ico 1 (p - 1)),
      ∃ Qu : Polynomial (ZLocal p),
        (∀ i > u, Qu.coeff i = 0) ∧
        ∀ j : ℕ,
          ∑ m ∈ Finset.range j, ((m : ZLocal p) ^ u) =
            invNatZLocal p (u + 1)
              (by have := Finset.mem_Ico.mp hu; omega)
              (by have := Finset.mem_Ico.mp hu; omega) *
              ((j : ZLocal p) ^ (u + 1)) +
            Qu.eval (j : ZLocal p) := by
    intro u hu
    have hu_lt : u + 1 < p := by
      have := Finset.mem_Ico.mp hu
      omega
    exact exists_powerSumRem p u hu_lt
  choose Quf hQuf_deg hQuf_eval using hQu
  let R₁ : Polynomial (ZLocal p) :=
    ∑ u ∈ (Finset.Ico 1 (p - 1)).attach,
      Polynomial.C ((bInt p u.1 : ZLocal p) * ((p : ZLocal p) ^ (u.1 + 1))) * Quf u.1 u.2
  refine ⟨R₁, ?_, ?_⟩
  · apply HasExcess.sum
    intro u _ i
    rw [Polynomial.coeff_C_mul]
    by_cases hle : i ≤ u.1
    · have hi_le : i + 1 ≤ u.1 + 1 := by omega
      have hdvd : ((p : ZLocal p) ^ (i + 1)) ∣
          ((bInt p u.1 : ZLocal p) * ((p : ZLocal p) ^ (u.1 + 1))) :=
        dvd_mul_of_dvd_right (pow_dvd_pow (p : ZLocal p) hi_le) _
      exact dvd_mul_of_dvd_left hdvd _
    · rw [hQuf_deg u.1 u.2 i (by omega), mul_zero]
      exact dvd_zero _
  · intro j
    have hsum_base :
        (∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p)) =
          (p : ZLocal p) * (wilsonQuotient p : ZLocal p) * (j : ZLocal p) +
            ∑ u ∈ (Finset.Ico 1 (p - 1)).attach,
              ((bInt p u.1 : ZLocal p) * ((p : ZLocal p) ^ (u.1 + 1))) *
                (∑ m ∈ Finset.range j, ((m : ZLocal p) ^ u.1)) := by
      trans ∑ m ∈ Finset.range j,
        ((p : ZLocal p) * (wilsonQuotient p : ZLocal p) +
          ∑ u ∈ Finset.Ico 1 (p - 1),
            ((bInt p u : ZLocal p) * ((p : ZLocal p) ^ (u + 1))) * (m : ZLocal p) ^ u)
      · apply Finset.sum_congr rfl
        intro m _
        unfold basePerturbPoly
        simp [eval_finset_sum_poly]
      · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_comm (j : ZLocal p), Finset.sum_comm]
        congr 1
        rw [← Finset.sum_attach (Finset.Ico 1 (p - 1))]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.mul_sum]
    rw [hsum_base]
    unfold prinPoly R₁
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eval_finset_sum_poly, Polynomial.eval_pow]
    have hsplit_u :
        (∑ u ∈ (Finset.Ico 1 (p - 1)).attach,
          ((bInt p u.1 : ZLocal p) * ((p : ZLocal p) ^ (u.1 + 1))) *
            (∑ m ∈ Finset.range j, ((m : ZLocal p) ^ u.1))) =
        (∑ x ∈ (Finset.Ico 1 (p - 1)).attach,
          ((bInt p x.1 : ZLocal p) *
            invNatZLocal p (x.1 + 1)
              (by have := Finset.mem_Ico.mp x.2; omega)
              (by have := Finset.mem_Ico.mp x.2; omega)) *
            ((p : ZLocal p) * (j : ZLocal p)) ^ (x.1 + 1)) +
        (∑ x ∈ (Finset.Ico 1 (p - 1)).attach,
          ((bInt p x.1 : ZLocal p) * ((p : ZLocal p) ^ (x.1 + 1))) *
            (Quf x.1 x.2).eval (j : ZLocal p)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [hQuf_eval u.1 u.2 j, mul_pow]
      ring
    rw [hsplit_u]
    ring

/-- Full decomposition of `d_j` modulo `p^{r + 1}` (`1 ≤ r ≤ p - 1`, odd prime `p`):
there exists `W ∈ (ZLocal p)[X]` with `HasExcess p 1 W` such that for all `j ∈ ℕ`,
`d_j ≡ (E_r ∘ F_{prin})(p j) + W(j) + p^{p - 1} ∑_{m=0}^{j-1} m^{p - 1} (mod p^{r + 1})`. -/
theorem exists_dSeq_decomp_mod_ppow {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hr1 : 1 ≤ r) (hr : r < p) :
    ∃ W : Polynomial (ZLocal p),
      HasExcess p 1 W ∧
      ∀ j : ℕ, ((p : ZLocal p) ^ (r + 1)) ∣
        (dSeq p j -
          (((truncExpZ p r hr).comp (prinPoly p)).eval ((p : ZLocal p) * (j : ZLocal p)) +
            W.eval (j : ZLocal p) +
            (p : ZLocal p) ^ (p - 1) * ∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1))) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  -- 1. Build `R_s` for each `s ∈ Ico 2 (r + 1)`
  have hRs : ∀ s ∈ Finset.Ico 2 (r + 1),
      ∃ Rs : Polynomial (ZLocal p),
        HasExcess p 1 Rs ∧
        ∀ j : ℕ, ((p : ZLocal p) ^ (r + 1)) ∣
          ((∑ m ∈ Finset.range j, ((basePerturbPoly p) ^ s).eval (m : ZLocal p)) -
            Rs.eval (j : ZLocal p)) := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    exact exists_discrete_integral_of_excess_ge_two hr hs.1
      (HasExcess.pow_pos (hasExcess_one_basePerturbPoly p) (by omega))
  choose Rsf hRsf_exc hRsf_dvd using hRs
  -- 2. Get `R₁` for `s = 1`
  obtain ⟨R₁, hR₁_exc, hR₁_eq⟩ := exists_discrete_integral_basePerturbPoly p
  -- 3. Combine into `R_tot ∈ (ZLocal p)[X]` with `HasExcess p 1 R_tot`
  let R_tot : Polynomial (ZLocal p) :=
    R₁ + ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
      Polynomial.C (invNatZLocal p s.1
        (by have := Finset.mem_Ico.mp s.2; omega)
        (by have := Finset.mem_Ico.mp s.2; omega)) *
      Rsf s.1 s.2
  have hR_tot_exc : HasExcess p 1 R_tot := by
    apply HasExcess.add hR₁_exc
    apply HasExcess.sum
    intro s _
    exact HasExcess.C_mul _ (hRsf_exc s.1 s.2)
  let A_poly : Polynomial (ZLocal p) :=
    (prinPoly p).comp (Polynomial.C (p : ZLocal p) * Polynomial.X)
  have hA_exc : HasExcess p 0 A_poly := hasExcess_zero_comp_mul_p p (prinPoly p)
  let W : Polynomial (ZLocal p) :=
    (truncExpZ p r hr).comp (A_poly + R_tot) - (truncExpZ p r hr).comp A_poly
  have hW_exc : HasExcess p 1 W := HasExcess.truncExpZ_add_sub hr hA_exc hR_tot_exc
  refine ⟨W, hW_exc, ?_⟩
  intro j
  -- 4. Show `∑_{m<j} L_r(E_m) ≡ (A_poly + R_tot).eval j + p^{p-1} ∑_{m<j} m^{p-1} (mod p^{r+1})`
  set T_tail : ZLocal p :=
    (p : ZLocal p) ^ (p - 1) * ∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1)
  set U_poly_j : ZLocal p := (A_poly + R_tot).eval (j : ZLocal p)
  have hsumL_dvd :
      ((p : ZLocal p) ^ (r + 1)) ∣
        ((∑ m ∈ Finset.range j, (truncLogInvZ p r hr).eval (blockPerturb p m : ZLocal p)) -
          (U_poly_j + T_tail)) := by
    -- Split `truncLogInvZ` into `s = 1` and `s ∈ Ico 2 (r + 1)`
    have hIco_split : Finset.Ico 1 (r + 1) = insert 1 (Finset.Ico 2 (r + 1)) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hL_eval_m : ∀ m : ℕ,
        ((p : ZLocal p) ^ (r + 1)) ∣
          ((truncLogInvZ p r hr).eval (blockPerturb p m : ZLocal p) -
            (((basePerturbPoly p).eval (m : ZLocal p) +
                (m : ZLocal p) ^ (p - 1) * (p : ZLocal p) ^ (p - 1)) +
              ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
                invNatZLocal p s.1
                  (by have := Finset.mem_Ico.mp s.2; omega)
                  (by have := Finset.mem_Ico.mp s.2; omega) *
                (((basePerturbPoly p) ^ s.1).eval (m : ZLocal p)))) := by
      intro m
      have hL_expand :
          (truncLogInvZ p r hr).eval (blockPerturb p m : ZLocal p) =
            (blockPerturb p m : ZLocal p) +
              ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
                invNatZLocal p s.1
                  (by have := Finset.mem_Ico.mp s.2; omega)
                  (by have := Finset.mem_Ico.mp s.2; omega) *
                (blockPerturb p m : ZLocal p) ^ s.1 := by
        unfold truncLogInvZ
        rw [eval_finset_sum_poly]
        let fTerm : ℕ → ZLocal p := fun s =>
          if hs : 1 ≤ s ∧ s < r + 1 then
            invNatZLocal p s (by omega) (by omega) * (blockPerturb p m : ZLocal p) ^ s
          else 0
        have h1 :
            (∑ x ∈ (Finset.Ico 1 (r + 1)).attach,
              (Polynomial.C (invNatZLocal p x.1
                (by have := Finset.mem_Ico.mp x.2; omega)
                (by have := Finset.mem_Ico.mp x.2; omega)) *
                Polynomial.X ^ x.1).eval (blockPerturb p m : ZLocal p)) =
            ∑ s ∈ Finset.Ico 1 (r + 1), fTerm s := by
          conv_rhs => rw [← Finset.sum_attach (Finset.Ico 1 (r + 1))]
          apply Finset.sum_congr rfl
          intro x _
          have hx := Finset.mem_Ico.mp x.2
          simp only [fTerm, hx, and_self, ↓reduceDIte, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
        have h2 :
            (∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
              invNatZLocal p s.1
                (by have := Finset.mem_Ico.mp s.2; omega)
                (by have := Finset.mem_Ico.mp s.2; omega) *
              (blockPerturb p m : ZLocal p) ^ s.1) =
            ∑ s ∈ Finset.Ico 2 (r + 1), fTerm s := by
          conv_rhs => rw [← Finset.sum_attach (Finset.Ico 2 (r + 1))]
          apply Finset.sum_congr rfl
          intro x _
          have hx := Finset.mem_Ico.mp x.2
          have hx1 : 1 ≤ x.1 ∧ x.1 < r + 1 := by omega
          simp only [fTerm, hx1, and_self, ↓reduceDIte]
        rw [h1, h2, hIco_split, Finset.sum_insert (by simp)]
        have hf1 : fTerm 1 = (blockPerturb p m : ZLocal p) := by
          have h1_in : 1 ≤ (1 : ℕ) ∧ 1 < r + 1 := by omega
          simp only [fTerm, h1_in, and_self, ↓reduceDIte, pow_one]
          have hinv1 : invNatZLocal p 1 one_ne_zero hp_prime.one_lt = 1 := by
            ext
            simp [invNatZLocal]
          rw [hinv1, one_mul]
        rw [hf1]
      rw [hL_expand, blockPerturb_zLocal_eq p m]
      simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro s _
      rw [Polynomial.eval_pow, ← mul_sub]
      apply dvd_mul_of_dvd_right
      -- For `s ≥ 2`, `(a + b)^s - a^s` with `p ∣ a` and `p^{p-1} ∣ b` is divisible by `p^p`, hence `p^{r+1}`
      set a0 := (basePerturbPoly p).eval (m : ZLocal p)
      set b0 := (m : ZLocal p) ^ (p - 1) * (p : ZLocal p) ^ (p - 1)
      have ha0_dvd : (p : ZLocal p) ∣ a0 := by
        unfold a0 basePerturbPoly
        rw [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum_poly]
        apply dvd_add (dvd_mul_right (p : ZLocal p) _)
        apply Finset.dvd_sum
        intro u _
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self (p : ZLocal p) (Nat.succ_ne_zero u)) _) _
      have hb0_dvd : ((p : ZLocal p) ^ (p - 1)) ∣ b0 := dvd_mul_left _ _
      have hpow_diff :
          (a0 + b0) ^ s.1 - a0 ^ s.1 =
            ∑ k ∈ Finset.range s.1,
              ((s.1.choose k : ℕ) : ZLocal p) * (a0 ^ k * b0 ^ (s.1 - k)) := by
        rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
          Nat.cast_one, mul_one, add_sub_cancel_right]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hpow_diff]
      have hs2 : 2 ≤ s.1 := (Finset.mem_Ico.mp s.2).1
      apply Finset.dvd_sum
      intro k hk
      rw [Finset.mem_range] at hk
      apply dvd_mul_of_dvd_right
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [pow_zero, one_mul, Nat.sub_zero]
        have hpp : ((p : ZLocal p) ^ ((p - 1) * s.1)) ∣ b0 ^ s.1 := by
          rw [pow_mul]
          exact pow_dvd_pow_of_dvd hb0_dvd s.1
        have hge : r + 1 ≤ (p - 1) * s.1 := by
          have : 2 * 2 ≤ (p - 1) * s.1 := Nat.mul_le_mul (by omega) hs2
          have : p + 1 ≤ (p - 1) * 2 := by omega
          have : (p - 1) * 2 ≤ (p - 1) * s.1 := Nat.mul_le_mul_left (p - 1) hs2
          omega
        exact dvd_trans (pow_dvd_pow (p : ZLocal p) hge) hpp
      · have hsk_pos : 1 ≤ s.1 - k := by omega
        have ha_k : (p : ZLocal p) ∣ a0 ^ k :=
          dvd_trans ha0_dvd (dvd_pow_self a0 (Nat.ne_of_gt hk_pos))
        have hb_sk : ((p : ZLocal p) ^ (p - 1)) ∣ b0 ^ (s.1 - k) :=
          dvd_trans hb0_dvd (dvd_pow_self b0 (Nat.ne_of_gt hsk_pos))
        have hprod_p : ((p : ZLocal p) ^ p) ∣ (a0 ^ k * b0 ^ (s.1 - k)) := by
          have hpow_p : (p : ZLocal p) ^ p = (p : ZLocal p) * (p : ZLocal p) ^ (p - 1) := by
            conv_lhs =>
              arg 2
              rw [show p = (p - 1) + 1 by omega]
            rw [_root_.pow_succ']
          rw [hpow_p]
          exact mul_dvd_mul ha_k hb_sk
        exact dvd_trans (pow_dvd_pow (p : ZLocal p) (by omega)) hprod_p
    have hsum_step1 :
        ((p : ZLocal p) ^ (r + 1)) ∣
          ((∑ m ∈ Finset.range j, (truncLogInvZ p r hr).eval (blockPerturb p m : ZLocal p)) -
            ((∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p)) +
              T_tail +
              ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
                invNatZLocal p s.1
                  (by have := Finset.mem_Ico.mp s.2; omega)
                  (by have := Finset.mem_Ico.mp s.2; omega) *
                (∑ m ∈ Finset.range j, ((basePerturbPoly p) ^ s.1).eval (m : ZLocal p)))) := by
      have h1 := Finset.dvd_sum (s := Finset.range j) (fun m _ => hL_eval_m m)
      rw [Finset.sum_sub_distrib] at h1
      convert h1 using 2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      unfold T_tail
      rw [Finset.mul_sum]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro m _
        ring
      · apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
    have hU_expand :
        U_poly_j =
          (∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p)) +
            ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
              invNatZLocal p s.1
                (by have := Finset.mem_Ico.mp s.2; omega)
                (by have := Finset.mem_Ico.mp s.2; omega) *
              (Rsf s.1 s.2).eval (j : ZLocal p) := by
      unfold U_poly_j A_poly R_tot
      rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_add, ← add_assoc, ← hR₁_eq j, eval_finset_sum_poly]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      simp
    have hsum_step2 :
        ((p : ZLocal p) ^ (r + 1)) ∣
          (((∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p)) +
              T_tail +
              ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
                invNatZLocal p s.1
                  (by have := Finset.mem_Ico.mp s.2; omega)
                  (by have := Finset.mem_Ico.mp s.2; omega) *
                (∑ m ∈ Finset.range j, ((basePerturbPoly p) ^ s.1).eval (m : ZLocal p))) -
            (U_poly_j + T_tail)) := by
      rw [hU_expand]
      have hrew :
          ((∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p)) +
            T_tail +
            ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
              invNatZLocal p s.1
                (by have := Finset.mem_Ico.mp s.2; omega)
                (by have := Finset.mem_Ico.mp s.2; omega) *
              (∑ m ∈ Finset.range j, ((basePerturbPoly p) ^ s.1).eval (m : ZLocal p))) -
          (((∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p)) +
            ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
              invNatZLocal p s.1
                (by have := Finset.mem_Ico.mp s.2; omega)
                (by have := Finset.mem_Ico.mp s.2; omega) *
              (Rsf s.1 s.2).eval (j : ZLocal p)) + T_tail) =
          ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
            invNatZLocal p s.1
              (by have := Finset.mem_Ico.mp s.2; omega)
              (by have := Finset.mem_Ico.mp s.2; omega) *
            ((∑ m ∈ Finset.range j, ((basePerturbPoly p) ^ s.1).eval (m : ZLocal p)) -
              (Rsf s.1 s.2).eval (j : ZLocal p)) := by
        have hcancel :
            ((∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p)) +
              T_tail +
              ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
                invNatZLocal p s.1
                  (by have := Finset.mem_Ico.mp s.2; omega)
                  (by have := Finset.mem_Ico.mp s.2; omega) *
                (∑ m ∈ Finset.range j, ((basePerturbPoly p) ^ s.1).eval (m : ZLocal p))) -
            (((∑ m ∈ Finset.range j, (basePerturbPoly p).eval (m : ZLocal p)) +
              ∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
                invNatZLocal p s.1
                  (by have := Finset.mem_Ico.mp s.2; omega)
                  (by have := Finset.mem_Ico.mp s.2; omega) *
                (Rsf s.1 s.2).eval (j : ZLocal p)) + T_tail) =
            (∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
                invNatZLocal p s.1
                  (by have := Finset.mem_Ico.mp s.2; omega)
                  (by have := Finset.mem_Ico.mp s.2; omega) *
                (∑ m ∈ Finset.range j, ((basePerturbPoly p) ^ s.1).eval (m : ZLocal p))) -
              (∑ s ∈ (Finset.Ico 2 (r + 1)).attach,
                invNatZLocal p s.1
                  (by have := Finset.mem_Ico.mp s.2; omega)
                  (by have := Finset.mem_Ico.mp s.2; omega) *
                (Rsf s.1 s.2).eval (j : ZLocal p)) := by
          ring
        rw [hcancel, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
      rw [hrew]
      apply Finset.dvd_sum
      intro s _
      exact dvd_mul_of_dvd_right (hRsf_dvd s.1 s.2 j) _
    have hadd := dvd_add hsum_step1 hsum_step2
    simpa [sub_add_sub_cancel] using hadd
  -- 5. Apply `truncExpZ` Lipschitz congruence mod `p^{r + 1}` and linearize `T_tail`
  have hLip : ∀ x y : ZLocal p, ((p : ZLocal p) ^ (r + 1)) ∣ (x - y) →
      ((p : ZLocal p) ^ (r + 1)) ∣ ((truncExpZ p r hr).eval x - (truncExpZ p r hr).eval y) := by
    intro x y hxy
    exact dvd_trans hxy (Polynomial.sub_dvd_eval_sub x y (truncExpZ p r hr))
  have hdvd_E1 := hLip _ _ hsumL_dvd
  -- Show `p ∣ U_poly_j` (since `A_poly(0) = 0`, `A_poly(j)` has factor `p`, and `HasExcess p 1 R_tot`)
  have hp_U_poly : (p : ZLocal p) ∣ U_poly_j := by
    unfold U_poly_j
    rw [Polynomial.eval_add]
    apply dvd_add
    · unfold A_poly prinPoly
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_finset_sum_poly]
      apply dvd_add (dvd_mul_of_dvd_right (dvd_mul_right (p : ZLocal p) _) _)
      apply Finset.dvd_sum
      intro u _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact dvd_mul_of_dvd_right
        (dvd_trans (dvd_mul_right (p : ZLocal p) _)
          (dvd_pow_self _ (Nat.succ_ne_zero u.1))) _
    · have hR_decomp := poly_eq_sum_range_of_coeff_gt_zero R_tot R_tot.natDegree
        (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi)
      conv_rhs => rw [hR_decomp]
      rw [eval_finset_sum_poly]
      apply Finset.dvd_sum
      intro d _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hp1_d : (p : ZLocal p) ∣ R_tot.coeff d :=
        dvd_trans (by simpa only [pow_one] using pow_dvd_pow (p : ZLocal p) (Nat.le_add_left 1 d))
          (hR_tot_exc d)
      exact dvd_mul_of_dvd_left hp1_d _
  have hp_T_tail : (p : ZLocal p) ∣ T_tail := by
    unfold T_tail
    exact dvd_mul_of_dvd_left (dvd_pow_self (p : ZLocal p) (by omega)) _
  have hdvd_E2 := truncExpZ_add_sub_mul_dvd hr hp_U_poly hp_T_tail
  -- Show `(truncExpZ p r hr).eval U_poly_j * (truncExpZ p r hr).eval T_tail ≡ (truncExpZ p r hr).eval U_poly_j + T_tail (mod p^{r+1})`
  have hdvd_E3 :
      ((p : ZLocal p) ^ (r + 1)) ∣
        ((truncExpZ p r hr).eval U_poly_j * (truncExpZ p r hr).eval T_tail -
          ((truncExpZ p r hr).eval U_poly_j + T_tail)) := by
    -- Write `E_r(U) = 1 + U'` with `p ∣ U'`, and `E_r(T_tail) = 1 + T_tail + T''` with `p^p ∣ T''`
    have hEU_1 : (p : ZLocal p) ∣ ((truncExpZ p r hr).eval U_poly_j - 1) := by
      have h0 : (truncExpZ p r hr).eval 0 = 1 := by
        unfold truncExpZ
        rw [eval_finset_sum_poly,
          Finset.sum_eq_single ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩]
        · have h1 : invFactorialZLocal p 0 hp_prime.pos = 1 := by
            ext
            simp [invFactorialZLocal]
          simp [h1]
        · intro m _ hm0
          have hne : m.1 ≠ 0 := fun h => hm0 (Subtype.ext h)
          simp [zero_pow hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_attach _ _))
      rw [← h0]
      exact dvd_trans (by simpa using hp_U_poly)
        (Polynomial.sub_dvd_eval_sub U_poly_j 0 (truncExpZ p r hr))
    have hET :
        ((p : ZLocal p) ^ (r + 1)) ∣ ((truncExpZ p r hr).eval T_tail - (1 + T_tail)) := by
      unfold truncExpZ
      rw [eval_finset_sum_poly]
      have h0_mem : (⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩ : ↥(Finset.range (r + 1))) ∈
          (Finset.range (r + 1)).attach := Finset.mem_attach _ _
      have h1_lt : 1 < r + 1 := by omega
      have h1_mem : (⟨1, Finset.mem_range.mpr h1_lt⟩ : ↥(Finset.range (r + 1))) ∈
          ((Finset.range (r + 1)).attach.erase ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩) := by
        rw [Finset.mem_erase]
        exact ⟨fun h => by have := congrArg Subtype.val h; norm_num at this,
          Finset.mem_attach _ _⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem]
      have hterm0 :
          (Polynomial.C (invFactorialZLocal p 0 hp_prime.pos) * Polynomial.X ^ 0).eval T_tail = 1 := by
        have h1 : invFactorialZLocal p 0 hp_prime.pos = 1 := by
          ext
          simp [invFactorialZLocal]
        simp [h1]
      have hterm1 :
          (Polynomial.C (invFactorialZLocal p 1 hp_prime.one_lt) * Polynomial.X ^ 1).eval T_tail =
            T_tail := by
        have h1 : invFactorialZLocal p 1 hp_prime.one_lt = 1 := by
          ext
          simp [invFactorialZLocal]
        simp [h1]
      rw [hterm0, hterm1, ← add_assoc, add_sub_cancel_left]
      apply Finset.dvd_sum
      intro m hm_mem
      rcases Finset.mem_erase.mp hm_mem with ⟨hm_ne1, hm_er0⟩
      rcases Finset.mem_erase.mp hm_er0 with ⟨hm_ne0, _⟩
      have hm_ge2 : 2 ≤ m.1 := by
        have hm0' : m.1 ≠ 0 := fun h => hm_ne0 (Subtype.ext h)
        have hm1' : m.1 ≠ 1 := fun h => hm_ne1 (Subtype.ext h)
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      apply dvd_mul_of_dvd_right
      have hT_p1 : ((p : ZLocal p) ^ (p - 1)) ∣ T_tail := dvd_mul_right _ _
      have hT_pow : ((p : ZLocal p) ^ ((p - 1) * m.1)) ∣ T_tail ^ m.1 := by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd hT_p1 m.1
      have hge : r + 1 ≤ (p - 1) * m.1 := by
        have : p + 1 ≤ (p - 1) * 2 := by omega
        have : (p - 1) * 2 ≤ (p - 1) * m.1 := Nat.mul_le_mul_left (p - 1) hm_ge2
        omega
      exact dvd_trans (pow_dvd_pow (p : ZLocal p) hge) hT_pow
    have hprod_id :
        (truncExpZ p r hr).eval U_poly_j * (truncExpZ p r hr).eval T_tail -
          ((truncExpZ p r hr).eval U_poly_j + T_tail) =
        (truncExpZ p r hr).eval U_poly_j * ((truncExpZ p r hr).eval T_tail - (1 + T_tail)) +
          ((truncExpZ p r hr).eval U_poly_j - 1) * T_tail := by
      ring
    rw [hprod_id]
    apply dvd_add
    · exact dvd_mul_of_dvd_right hET _
    · have hpp : ((p : ZLocal p) ^ p) ∣
          (((truncExpZ p r hr).eval U_poly_j - 1) * T_tail) := by
        have hpow_p : (p : ZLocal p) ^ p = (p : ZLocal p) * (p : ZLocal p) ^ (p - 1) := by
          conv_lhs =>
            arg 2
            rw [show p = (p - 1) + 1 by omega]
          rw [_root_.pow_succ']
        rw [hpow_p]
        exact mul_dvd_mul hEU_1 (dvd_mul_right _ _)
      exact dvd_trans (pow_dvd_pow (p : ZLocal p) (by omega)) hpp
  have hdvd_d0 := dSeq_sub_truncExp_sum_truncLog_dvd hr j
  have hEU_split :
      (truncExpZ p r hr).eval U_poly_j =
        ((truncExpZ p r hr).comp (prinPoly p)).eval ((p : ZLocal p) * (j : ZLocal p)) +
          W.eval (j : ZLocal p) := by
    unfold W U_poly_j A_poly
    simp [Polynomial.eval_sub, Polynomial.eval_comp]
  have htot :
      dSeq p j -
        (((truncExpZ p r hr).comp (prinPoly p)).eval ((p : ZLocal p) * (j : ZLocal p)) +
          W.eval (j : ZLocal p) + T_tail) =
      (dSeq p j -
        (truncExpZ p r hr).eval
          (∑ m ∈ Finset.range j, (truncLogInvZ p r hr).eval (blockPerturb p m : ZLocal p))) +
        ((truncExpZ p r hr).eval
          (∑ m ∈ Finset.range j, (truncLogInvZ p r hr).eval (blockPerturb p m : ZLocal p)) -
          (truncExpZ p r hr).eval (U_poly_j + T_tail)) +
        ((truncExpZ p r hr).eval (U_poly_j + T_tail) -
          (truncExpZ p r hr).eval U_poly_j * (truncExpZ p r hr).eval T_tail) +
        ((truncExpZ p r hr).eval U_poly_j * (truncExpZ p r hr).eval T_tail -
          ((truncExpZ p r hr).eval U_poly_j + T_tail)) := by
    rw [hEU_split]
    ring
  rw [htot]
  exact dvd_add (dvd_add (dvd_add hdvd_d0 hdvd_E1) hdvd_E2) hdvd_E3

/-! ### Step 3 Completion: Proof of Main Theorem 1 (`G(X) ≡ exp_{<p}(w_p X + ρ(X)) (mod X^p)`) -/

/-- Master modulo-`p^{r + 1}` evaluation of `(-1)^r p^r r! u_{r p}` for `1 ≤ r ≤ p - 1`. -/
theorem u_mul_prime_mod_ppow_master {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hr1 : 1 ≤ r) (hr : r < p) :
    ((p : ZLocal p) ^ (r + 1)) ∣
      ((-1 : ZLocal p) ^ r * (p : ZLocal p) ^ r * ((r ! : ℕ) : ZLocal p) *
          ⟨u p (r * p), u_mem_zLocal p (r * p)⟩ -
        (((truncExpZ p r hr).comp (prinPoly p)).coeff r *
            (p : ZLocal p) ^ r * ((r ! : ℕ) : ZLocal p) +
          (p : ZLocal p) ^ (p - 1) *
            ∑ j ∈ Finset.range (r + 1),
              (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) *
                (∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1)))) := by
  obtain ⟨W, hW_exc, hW_dvd⟩ := exists_dSeq_decomp_mod_ppow hp2 hr1 hr
  rw [u_mul_prime_finite_diff_zLocal hr]
  have hdvd_sum :
      ((p : ZLocal p) ^ (r + 1)) ∣
        ∑ j ∈ Finset.range (r + 1),
          (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) *
            (dSeq p j -
              (((truncExpZ p r hr).comp (prinPoly p)).eval ((p : ZLocal p) * (j : ZLocal p)) +
                W.eval (j : ZLocal p) +
                (p : ZLocal p) ^ (p - 1) * ∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1))) :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hW_dvd j) _
  have hdvd_W := HasExcess.alternating_sum_dvd r hW_exc
  have hdvd_H := alternating_sum_comp_mul_p_dvd p r ((truncExpZ p r hr).comp (prinPoly p))
  have hcomb := dvd_add (dvd_add hdvd_sum hdvd_W) hdvd_H
  convert hcomb using 1
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hfactor_p1 :
      (∑ x ∈ Finset.range (r + 1),
        (-1 : ZLocal p) ^ (r - x) * ((r.choose x : ℕ) : ZLocal p) *
          ((p : ZLocal p) ^ (p - 1) * ∑ m ∈ Finset.range x, (m : ZLocal p) ^ (p - 1))) =
      (p : ZLocal p) ^ (p - 1) *
        ∑ j ∈ Finset.range (r + 1),
          (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) *
            (∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfactor_p1]
  ring

/-- Cancellation of `(p : ZLocal p)^r` from `(p : ZLocal p)^{r + 1} ∣ ((p : ZLocal p)^r * x)`. -/
theorem dvd_of_pow_succ_dvd_pow_mul (p r : ℕ) [Fact p.Prime] {x : ZLocal p}
    (h : ((p : ZLocal p) ^ (r + 1)) ∣ ((p : ZLocal p) ^ r * x)) :
    (p : ZLocal p) ∣ x := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have hpr_nz : ((p : ZLocal p) ^ r) ≠ 0 := by
    intro hz
    have hq : ((p : ℚ) ^ r) = 0 := congrArg Subtype.val hz
    exact pow_ne_zero r (Nat.cast_ne_zero.mpr hp_prime.ne_zero) hq
  apply mul_left_cancel₀ hpr_nz
  calc (p : ZLocal p) ^ r * x
    _ = (p : ZLocal p) ^ (r + 1) * c := hc
    _ = (p : ZLocal p) ^ r * ((p : ZLocal p) * c) := by
      rw [pow_succ]
      ring

/-- Modulo-`p` relationship between `prinPoly p` and `w_p X + ρ(X)`:
`map (toZMod p) (prinPoly p) = (w_p X + ρ(X)) + X^{p - 1}`. -/
theorem map_toZMod_prinPoly_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Polynomial.map (toZMod p) (prinPoly p) =
      (Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X + rhoPoly p) +
        Polynomial.X ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  unfold prinPoly
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, toZMod_intCast,
    Polynomial.map_X, Polynomial.map_sum, rhoPoly_eq_sum p, add_assoc]
  congr 1
  -- Re-index `u ∈ (Ico 1 (p - 1)).attach` to `k = u + 1 ∈ Ico 2 p`
  have hsum_k :
      (∑ x ∈ (Finset.Ico 1 (p - 1)).attach,
        Polynomial.map (toZMod p)
          (Polynomial.C ((bInt p x.1 : ZLocal p) *
            invNatZLocal p (x.1 + 1)
              (by have := Finset.mem_Ico.mp x.2; omega)
              (by have := Finset.mem_Ico.mp x.2; omega)) *
          Polynomial.X ^ (x.1 + 1))) =
      ∑ k ∈ Finset.Ico 2 p,
        Polynomial.C ((-1 : ZMod p) ^ (k - 1) * bernoulliMod p (p - k) *
          (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k := by
    refine Finset.sum_bij'
      (fun u _ => u.1 + 1)
      (fun k hk => ⟨k - 1, by
        have := Finset.mem_Ico.mp hk
        rw [Finset.mem_Ico]
        omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro u _
      have := Finset.mem_Ico.mp u.2
      rw [Finset.mem_Ico]
      omega
    · intro k _
      exact Finset.mem_attach _ _
    · intro u _
      ext
      dsimp
    · intro k hk
      have := Finset.mem_Ico.mp hk
      dsimp
      omega
    · intro u _
      have hu := Finset.mem_Ico.mp u.2
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        (toZMod p).map_mul, toZMod_intCast, toZMod_invNatZLocal, add_tsub_cancel_right]
      rw [bInt_mod_eq_bernoulli hp2 hu.1 hu.2]
      have hsub_u : p - (u.1 + 1) = p - 1 - u.1 := by omega
      rw [hsub_u]
      congr 1
      congr 1
      rw [sq, mul_inv]
      ring
  rw [hsum_k]
  have h2_le_p1 : 2 ≤ p - 1 := by omega
  have hp_eq : p = (p - 1) + 1 := by omega
  have hp_sub_p1 : p - (p - 1) = 1 := by omega
  have hsplit1 :
      (∑ k ∈ Finset.Ico 2 p,
        Polynomial.C ((-1 : ZMod p) ^ (k - 1) * bernoulliMod p (p - k) *
          (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k) =
      (∑ k ∈ Finset.Ico 2 (p - 1),
        Polynomial.C ((-1 : ZMod p) ^ (k - 1) * bernoulliMod p (p - k) *
          (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k) +
      Polynomial.C ((-1 : ZMod p) ^ (p - 2) * bernoulliMod p 1 *
        ((((p - 1 : ℕ) : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ (p - 1) := by
    conv_lhs =>
      arg 1
      rw [hp_eq]
    rw [Finset.sum_Ico_succ_top h2_le_p1]
    have hp2_sub : p - 1 - 1 = p - 2 := by omega
    rw [hp2_sub, hp_sub_p1]
  have hsplit2 :
      (∑ k ∈ Finset.Ico 2 p,
        Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k) =
      (∑ k ∈ Finset.Ico 2 (p - 1),
        Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k) +
      Polynomial.C (bernoulliMod p 1 * ((((p - 1 : ℕ) : ZMod p) ^ 2)⁻¹)) *
        Polynomial.X ^ (p - 1) := by
    conv_lhs =>
      arg 1
      rw [hp_eq]
    rw [Finset.sum_Ico_succ_top h2_le_p1, hp_sub_p1]
  rw [hsplit1, hsplit2]
  have hlow_eq :
      (∑ k ∈ Finset.Ico 2 (p - 1),
        Polynomial.C ((-1 : ZMod p) ^ (k - 1) * bernoulliMod p (p - k) *
          (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.Ico 2 (p - 1),
        Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rcases Nat.even_or_odd k with heven_k | hodd_k
    · have hodd_pk : Odd (p - k) := by
        rcases hodd_p with ⟨a, ha⟩
        rcases heven_k with ⟨b, hb⟩
        refine ⟨a - b, ?_⟩
        omega
      rw [bernoulliMod_eq_zero_of_odd hodd_pk (by omega)]
      simp
    · have heven_k1 : Even (k - 1) := by
        rcases hodd_k with ⟨a, ha⟩
        exact ⟨a, by omega⟩
      rw [heven_k1.neg_one_pow, one_mul]
  rw [hlow_eq, add_assoc]
  congr 1
  -- Compare the `X^{p - 1}` coefficients: `+1/2 = -1/2 + 1`
  have hodd_p2 : Odd (p - 2) := by
    rcases hodd_p with ⟨a, ha⟩
    refine ⟨a - 1, ?_⟩
    omega
  have hp1_cast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have h0 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have hcast_eq : (((p - 1) + 1 : ℕ) : ZMod p) = (p : ZMod p) :=
        congrArg Nat.cast (show (p - 1) + 1 = p by omega)
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hcast_eq
      exact hcast_eq
    exact eq_neg_of_add_eq_zero_left h0
  have h2_nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  rw [hodd_p2.neg_one_pow, bernoulliMod_one (by omega), hp1_cast]
  have hc_eq :
      (-1 : ZMod p) * -((2 : ZMod p))⁻¹ * (((-1 : ZMod p) ^ 2)⁻¹) =
        -((2 : ZMod p))⁻¹ * (((-1 : ZMod p) ^ 2)⁻¹) + 1 := by
    simp only [neg_one_sq, inv_one, mul_one, neg_mul, one_mul, neg_neg]
    apply mul_left_cancel₀ h2_nz
    rw [mul_add, mul_neg, mul_inv_cancel₀ h2_nz, mul_one]
    ring
  rw [hc_eq, Polynomial.C_add, map_one, add_mul, one_mul]

/-- If `U(0) = 0` (`X ∣ U`) and `r < p`, `[X^r] ∑_{m=0}^r U^m / m! = [X^r] exp_{<p}(U)`. -/
theorem coeff_truncExp_range_eq_truncExpMod {p r : ℕ} [Fact p.Prime] (hr : r < p)
    {U : Polynomial (ZMod p)} (hU0 : U.coeff 0 = 0) :
    (∑ m ∈ Finset.range (r + 1), Polynomial.C (((m ! : ZMod p))⁻¹) * U ^ m).coeff r =
      (truncExpMod p U).coeff r := by
  unfold truncExpMod
  have hsplit : Finset.range p = Finset.range (r + 1) ∪ Finset.Ico (r + 1) p := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) p) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Ico] at hm2
    omega
  rw [hsplit, Finset.sum_union hdisj, Polynomial.coeff_add]
  suffices htail :
      (∑ m ∈ Finset.Ico (r + 1) p, Polynomial.C (((m ! : ZMod p))⁻¹) * U ^ m).coeff r = 0 by
    rw [htail, add_zero]
  change (Polynomial.lcoeff (ZMod p) r) _ = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.mem_Ico] at hm
  change (Polynomial.C (((m ! : ZMod p))⁻¹) * U ^ m).coeff r = 0
  rw [Polynomial.coeff_C_mul]
  have hXdvd : Polynomial.X ∣ U := Polynomial.X_dvd_iff.mpr hU0
  have hXmdvd : Polynomial.X ^ m ∣ U ^ m := pow_dvd_pow_of_dvd hXdvd m
  have hc0 : (U ^ m).coeff r = 0 := (Polynomial.X_pow_dvd_iff.mp hXmdvd) r hm.1
  rw [hc0, mul_zero]

/-- Connecting `toZMod p (((truncExpZ p r hr).comp (prinPoly p)).coeff r)` to
`truncExpMod p ((w_p X + ρ(X)) + X^{p - 1})`. -/
theorem toZMod_truncExpZ_comp_prinPoly_coeff {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hr : r < p) :
    toZMod p (((truncExpZ p r hr).comp (prinPoly p)).coeff r) =
      (truncExpMod p
        ((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X + rhoPoly p) +
          Polynomial.X ^ (p - 1))).coeff r := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  rw [← Polynomial.coeff_map, Polynomial.map_comp, map_toZMod_prinPoly_eq hp2]
  set U := (Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X + rhoPoly p) +
    Polynomial.X ^ (p - 1)
  have hmapE :
      (Polynomial.map (toZMod p) (truncExpZ p r hr)).comp U =
        ∑ m ∈ Finset.range (r + 1), Polynomial.C (((m ! : ZMod p))⁻¹) * U ^ m := by
    unfold truncExpZ
    rw [Polynomial.map_sum, Polynomial.sum_comp]
    conv_rhs => rw [← Finset.sum_attach (Finset.range (r + 1))]
    apply Finset.sum_congr rfl
    intro m _
    simp [toZMod_invFactorialZLocal]
  rw [hmapE]
  apply coeff_truncExp_range_eq_truncExpMod hr
  unfold U rhoPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
    mul_zero, zero_add, Polynomial.coeff_X_pow]
  have hp1_nz : (0 : ℕ) ≠ p - 1 := by omega
  rw [ite_eq_right hp1_nz, add_zero]
  change (Polynomial.lcoeff (ZMod p) 0) _ = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Ico] at hn
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hpn : (0 : ℕ) ≠ p - n := by omega
  simp [hpn]

/-- Perturbation of `exp_{<p}(F + X^{p - 1})` versus `exp_{<p}(F)` when `F(0) = 0`:
agrees in degrees `r < p - 1`, and shifts degree `p - 1` by `+1`! -/
theorem truncExpMod_add_X_pow_pred_coeff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F : Polynomial (ZMod p)} (hF0 : F.coeff 0 = 0) :
    (∀ r < p - 1, (truncExpMod p (F + Polynomial.X ^ (p - 1))).coeff r =
      (truncExpMod p F).coeff r) ∧
      (truncExpMod p (F + Polynomial.X ^ (p - 1))).coeff (p - 1) =
        (truncExpMod p F).coeff (p - 1) + 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hXdvdF : Polynomial.X ∣ F := Polynomial.X_dvd_iff.mpr hF0
  refine ⟨?_, ?_⟩
  · intro r hr_lt
    suffices hsub0 : (truncExpMod p (F + Polynomial.X ^ (p - 1)) - truncExpMod p F).coeff r = 0 by
      rw [Polynomial.coeff_sub] at hsub0
      exact sub_eq_zero.mp hsub0
    have hXp1_dvd : Polynomial.X ^ (p - 1) ∣
        (truncExpMod p (F + Polynomial.X ^ (p - 1)) - truncExpMod p F) := by
      unfold truncExpMod
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro m _
      rw [← mul_sub]
      apply dvd_mul_of_dvd_right
      have hsub_dvd : (F + Polynomial.X ^ (p - 1)) - F ∣
          (F + Polynomial.X ^ (p - 1)) ^ m - F ^ m :=
        sub_dvd_pow_sub_pow _ _ m
      simpa using hsub_dvd
    exact (Polynomial.X_pow_dvd_iff.mp hXp1_dvd) r hr_lt
  · suffices hsub1 :
        (truncExpMod p (F + Polynomial.X ^ (p - 1)) - truncExpMod p F).coeff (p - 1) = 1 by
      rw [Polynomial.coeff_sub] at hsub1
      linear_combination hsub1
    unfold truncExpMod
    rw [← Finset.sum_sub_distrib]
    have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have h1_mem : (1 : ℕ) ∈ (Finset.range p).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨one_ne_zero, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one,
      one_mul, sub_self, zero_add, Nat.factorial_one, pow_one, add_sub_cancel_left]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self]
    suffices htail0 :
        (∑ x ∈ ((Finset.range p).erase 0).erase 1,
          (Polynomial.C (((x ! : ZMod p))⁻¹) * (F + Polynomial.X ^ (p - 1)) ^ x -
            Polynomial.C (((x ! : ZMod p))⁻¹) * F ^ x)).coeff (p - 1) = 0 by
      rw [htail0, add_zero]
    have hXp_dvd :
        Polynomial.X ^ p ∣
          ∑ x ∈ ((Finset.range p).erase 0).erase 1,
            (Polynomial.C (((x ! : ZMod p))⁻¹) * (F + Polynomial.X ^ (p - 1)) ^ x -
              Polynomial.C (((x ! : ZMod p))⁻¹) * F ^ x) := by
      apply Finset.dvd_sum
      intro m hm_mem
      rcases Finset.mem_erase.mp hm_mem with ⟨hm_ne1, hm_er0⟩
      rcases Finset.mem_erase.mp hm_er0 with ⟨hm_ne0, _⟩
      have hm_ge2 : 2 ≤ m := by omega
      rw [← mul_sub]
      apply dvd_mul_of_dvd_right
      have hbinom :
          (F + Polynomial.X ^ (p - 1)) ^ m - F ^ m =
            ∑ k ∈ Finset.range m,
              Polynomial.C ((m.choose k : ℕ) : ZMod p) *
                (F ^ k * (Polynomial.X ^ (p - 1)) ^ (m - k)) := by
        rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
          Nat.cast_one, mul_one, add_sub_cancel_right]
        apply Finset.sum_congr rfl
        intro k _
        have hcast : ((m.choose k : ℕ) : Polynomial (ZMod p)) =
            Polynomial.C ((m.choose k : ℕ) : ZMod p) := by simp
        rw [hcast]
        ring
      rw [hbinom]
      apply Finset.dvd_sum
      intro k hk
      rw [Finset.mem_range] at hk
      apply dvd_mul_of_dvd_right
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [pow_zero, one_mul, Nat.sub_zero, ← pow_mul]
        have hge : p ≤ (p - 1) * m := by
          have : p ≤ (p - 1) * 2 := by omega
          have : (p - 1) * 2 ≤ (p - 1) * m := Nat.mul_le_mul_left (p - 1) hm_ge2
          omega
        exact pow_dvd_pow Polynomial.X hge
      · have hFk : Polynomial.X ∣ F ^ k :=
          dvd_trans hXdvdF (dvd_pow_self F (Nat.ne_of_gt hk_pos))
        have hXmk : Polynomial.X ^ (p - 1) ∣
            ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)) ^ (m - k) :=
          dvd_pow_self ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)) (by omega)
        have hpow_X : (Polynomial.X : Polynomial (ZMod p)) ^ p =
            Polynomial.X * Polynomial.X ^ (p - 1) := by
          conv_lhs =>
            arg 2
            rw [show p = (p - 1) + 1 by omega]
          rw [_root_.pow_succ']
        rw [hpow_X]
        exact mul_dvd_mul hFk hXmk
    exact (Polynomial.X_pow_dvd_iff.mp hXp_dvd) (p - 1) (by omega)

/-- Helper: Fermat power-sum evaluation `∑_{j=0}^{p-1} (-1)^{p-1-j} binom(p-1, j) ∑_{m=0}^{j-1} m^{p-1} = 1`
in `ZMod p` for every odd prime `p`. -/
theorem fermat_power_sum_alternating_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ j ∈ Finset.range p,
      (-1 : ZMod p) ^ (p - 1 - j) * (((p - 1).choose j : ℕ) : ZMod p) *
        (∑ m ∈ Finset.range j, (m : ZMod p) ^ (p - 1)) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have heven_p1 : Even (p - 1) := by
    rcases hodd_p with ⟨a, ha⟩
    exact ⟨a, by omega⟩
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hinner : ∀ j < p,
      (∑ m ∈ Finset.range j, (m : ZMod p) ^ (p - 1)) =
        ((j : ZMod p) - 1) + (if j = 0 then 1 else 0) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp
    · have hj0 : j ≠ 0 := Nat.ne_of_gt hj_pos
      rw [ite_eq_right hj0, add_zero]
      have hrange : Finset.range j = insert 0 (Finset.Ico 1 j) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      have hp1_nz : p - 1 ≠ 0 := by omega
      simp only [Nat.cast_zero, zero_pow hp1_nz, zero_add]
      have hones : ∑ m ∈ Finset.Ico 1 j, (m : ZMod p) ^ (p - 1) = ∑ _m ∈ Finset.Ico 1 j, 1 := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_Ico] at hm
        have hm_nz : (m : ZMod p) ≠ 0 := by
          intro hz
          have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hz
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        exact ZMod.pow_card_sub_one_eq_one hm_nz
      rw [hones, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hj_s : (j - 1) + 1 = j := by omega
      have hcast : ((j - 1 : ℕ) : ZMod p) + 1 = (j : ZMod p) := by
        have h1 : (((j - 1) + 1 : ℕ) : ZMod p) = (j : ZMod p) :=
          congrArg Nat.cast hj_s
        rwa [Nat.cast_add, Nat.cast_one] at h1
      linear_combination hcast
  have hsum_split :
      (∑ j ∈ Finset.range p,
        (-1 : ZMod p) ^ (p - 1 - j) * (((p - 1).choose j : ℕ) : ZMod p) *
          (∑ m ∈ Finset.range j, (m : ZMod p) ^ (p - 1))) =
      (∑ j ∈ Finset.range ((p - 1) + 1),
        (-1 : ZMod p) ^ (p - 1 - j) * (((p - 1).choose j : ℕ) : ZMod p) *
          ((Polynomial.X - 1 : Polynomial (ZMod p)).eval (j : ZMod p))) +
      (∑ j ∈ Finset.range p,
        (-1 : ZMod p) ^ (p - 1 - j) * (((p - 1).choose j : ℕ) : ZMod p) *
          (if j = 0 then (1 : ZMod p) else 0)) := by
    have hp_s : (p - 1) + 1 = p := by omega
    rw [hp_s, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hinner j hj]
    simp [mul_add]
  rw [hsum_split]
  have hlin0 :
      (∑ j ∈ Finset.range ((p - 1) + 1),
        (-1 : ZMod p) ^ (p - 1 - j) * (((p - 1).choose j : ℕ) : ZMod p) *
          ((Polynomial.X - 1 : Polynomial (ZMod p)).eval (j : ZMod p))) = 0 := by
    rw [sum_alternating_choose_eval_eq (p - 1) (Polynomial.X - 1)]
    · have hc : (Polynomial.X - 1 : Polynomial (ZMod p)).coeff (p - 1) = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
        have h1 : p - 1 ≠ 1 := by omega
        have h0 : p - 1 ≠ 0 := by omega
        simp [h1, h0]
      rw [hc, mul_zero]
    · intro i hi
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
      have h1 : i ≠ 1 := by omega
      have h0 : i ≠ 0 := by omega
      simp [h1, h0]
  rw [hlin0, zero_add, Finset.sum_eq_single 0]
  · simp [heven_p1.neg_one_pow]
  · intro j _ hj0
    simp [hj0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- **Main Theorem 1 (Coefficient Form — Closed-Form Truncated-Exponential Theorem for `G(X)`)**:
for every odd prime `p` and every `0 ≤ n < p`,
`(-1)^n a_{n p} = [X^n] exp_{<p}(w_p X + ρ(X))` in `ZMod p`. -/
theorem G_coeff_eq_truncExp_rho {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ n < p,
      PowerSeries.coeff n (G p) =
        (truncExpMod p
          (Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X + rhoPoly p)).coeff n := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  set F_rho : Polynomial (ZMod p) :=
    Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X + rhoPoly p
  have hF0 : F_rho.coeff 0 = 0 := by
    unfold F_rho rhoPoly
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, zero_add]
    change (Polynomial.lcoeff (ZMod p) 0) _ = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hpn : (0 : ℕ) ≠ p - n := by omega
    simp [hpn]
  intro r hr
  unfold G
  rw [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [pow_zero, zero_mul, a_zero, mul_one]
    rw [← coeff_truncExp_range_eq_truncExpMod hr hF0]
    simp
  · have hr1 : 1 ≤ r := hr_pos
    have hmaster := u_mul_prime_mod_ppow_master hp2 hr1 hr
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hr) with hr_lt | rfl
    · -- Case `1 ≤ r < p - 1`
      have hp_p1_dvd :
          ((p : ZLocal p) ^ (r + 1)) ∣
            ((p : ZLocal p) ^ (p - 1) *
              ∑ j ∈ Finset.range (r + 1),
                (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) *
                  (∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1))) :=
        dvd_mul_of_dvd_left (pow_dvd_pow (p : ZLocal p) (by omega)) _
      have hclean := dvd_add hmaster hp_p1_dvd
      have hrew :
          ((-1 : ZLocal p) ^ r * (p : ZLocal p) ^ r * ((r ! : ℕ) : ZLocal p) *
              ⟨u p (r * p), u_mem_zLocal p (r * p)⟩ -
            (((truncExpZ p r hr).comp (prinPoly p)).coeff r *
                (p : ZLocal p) ^ r * ((r ! : ℕ) : ZLocal p) +
              (p : ZLocal p) ^ (p - 1) *
                ∑ j ∈ Finset.range (r + 1),
                  (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) *
                    (∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1)))) +
          ((p : ZLocal p) ^ (p - 1) *
            ∑ j ∈ Finset.range (r + 1),
              (-1 : ZLocal p) ^ (r - j) * ((r.choose j : ℕ) : ZLocal p) *
                (∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1))) =
          (p : ZLocal p) ^ r *
            (((r ! : ℕ) : ZLocal p) *
              ((-1 : ZLocal p) ^ r * ⟨u p (r * p), u_mem_zLocal p (r * p)⟩ -
                ((truncExpZ p r hr).comp (prinPoly p)).coeff r)) := by
        ring
      rw [hrew] at hclean
      have hdvd_p := dvd_of_pow_succ_dvd_pow_mul p r hclean
      have hmod0 := (toZMod_eq_zero_iff_dvd p _).mpr hdvd_p
      rw [map_mul, toZMod_natCast] at hmod0
      have hrf_nz : ((r ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod hr
      have hdiff0 :
          toZMod p
            ((-1 : ZLocal p) ^ r * ⟨u p (r * p), u_mem_zLocal p (r * p)⟩ -
              ((truncExpZ p r hr).comp (prinPoly p)).coeff r) = 0 :=
        (mul_eq_zero.mp hmod0).resolve_left hrf_nz
      rw [map_sub, map_mul, map_pow, map_neg, map_one, sub_eq_zero] at hdiff0
      change (-1 : ZMod p) ^ r * toZMod p ⟨u p (r * p), u_mem_zLocal p (r * p)⟩ = _
      rw [hdiff0, toZMod_truncExpZ_comp_prinPoly_coeff hp2 hr,
        (truncExpMod_add_X_pow_pred_coeff hp2 hF0).1 r hr_lt]
    · -- Boundary case `r = p - 1`
      have hrew :
          (-1 : ZLocal p) ^ (p - 1) * (p : ZLocal p) ^ (p - 1) * (((p - 1)! : ℕ) : ZLocal p) *
              ⟨u p ((p - 1) * p), u_mem_zLocal p ((p - 1) * p)⟩ -
            (((truncExpZ p (p - 1) hr).comp (prinPoly p)).coeff (p - 1) *
                (p : ZLocal p) ^ (p - 1) * (((p - 1)! : ℕ) : ZLocal p) +
              (p : ZLocal p) ^ (p - 1) *
                ∑ j ∈ Finset.range ((p - 1) + 1),
                  (-1 : ZLocal p) ^ (p - 1 - j) * (((p - 1).choose j : ℕ) : ZLocal p) *
                    (∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1))) =
          (p : ZLocal p) ^ (p - 1) *
            ((((p - 1)! : ℕ) : ZLocal p) *
              ((-1 : ZLocal p) ^ (p - 1) * ⟨u p ((p - 1) * p), u_mem_zLocal p ((p - 1) * p)⟩ -
                ((truncExpZ p (p - 1) hr).comp (prinPoly p)).coeff (p - 1)) -
              ∑ j ∈ Finset.range ((p - 1) + 1),
                (-1 : ZLocal p) ^ (p - 1 - j) * (((p - 1).choose j : ℕ) : ZLocal p) *
                  (∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1))) := by
        ring
      rw [hrew] at hmaster
      have hdvd_p := dvd_of_pow_succ_dvd_pow_mul p (p - 1) hmaster
      have hmod0 := (toZMod_eq_zero_iff_dvd p _).mpr hdvd_p
      have hp_s : (p - 1) + 1 = p := by omega
      rw [map_sub, map_mul, toZMod_natCast, ZMod.wilsons_lemma, hp_s] at hmod0
      have hsum_mod :
          toZMod p
            (∑ j ∈ Finset.range p,
              (-1 : ZLocal p) ^ (p - 1 - j) * (((p - 1).choose j : ℕ) : ZLocal p) *
                (∑ m ∈ Finset.range j, (m : ZLocal p) ^ (p - 1))) = 1 := by
        rw [← fermat_power_sum_alternating_zmod hp2, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp [map_sum]
      rw [hsum_mod, map_sub, map_mul, map_pow, map_neg, map_one] at hmod0
      change (-1 : ZMod p) ^ (p - 1) *
          toZMod p ⟨u p ((p - 1) * p), u_mem_zLocal p ((p - 1) * p)⟩ =
        (truncExpMod p F_rho).coeff (p - 1)
      have hrel :
          (-1 : ZMod p) ^ (p - 1) *
              toZMod p ⟨u p ((p - 1) * p), u_mem_zLocal p ((p - 1) * p)⟩ =
            toZMod p (((truncExpZ p (p - 1) hr).comp (prinPoly p)).coeff (p - 1)) - 1 := by
        linear_combination -hmod0
      rw [hrel, toZMod_truncExpZ_comp_prinPoly_coeff hp2 hr,
        (truncExpMod_add_X_pow_pred_coeff hp2 hF0).2]
      ring

/-- **Main Theorem 1 (Power-Series Divisibility Form)**:
`X^p ∣ (G(X) - exp_{<p}(w_p X + ρ(X)))` in `(ZMod p)⟦X⟧` for every odd prime `p`. -/
theorem G_sub_truncExp_rho_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      (G p - ↑(truncExpMod p
        (Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X + rhoPoly p))) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, Polynomial.coeff_coe, G_coeff_eq_truncExp_rho hp2 n hn, sub_self]

end ArtinHasseBernoulli

end
