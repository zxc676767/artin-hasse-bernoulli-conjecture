module

public import ArtinHasseBernoulli.FiniteDiffFiltration

@[expose] public section

/-!
# Symmetrized Functional Equation, Nielsen's Amended Congruence, and Divided-Bernoulli Sums

From our Kummer-free block-polynomial functional equation (`gammaPoly_functional_eq`,
`AH.tex` Proposition 6), this module derives the entire divided-Bernoulli theory of Sections 4 and 5
of Avitabile and Mattarei (`Indag. Math. 35 (2024), arXiv:2308.16034`) unconditionally in Lean 4:
1. **Granville–Mattarei–Tauraso Truncated-Logarithm Polynomial Congruence**
   (`one_sub_X_pow_sub_one_sub_X_pow_eq`, `map_granvilleQuotPoly_eq_truncLogPoly`,
   `granville_int_congruence`, `AH.tex` Equations `(14)` and `(17)`):
   `1 - X^p - (1 - X)^p = p * Q_p(X)` in `ℤ[X]` with `Q_p(X) ≡ £_1(X) (mod p)`.
2. **Symmetrized Functional Equation for `γ(X)`** (`gammaPoly_symm_functional_eq`, `AH.tex`
   Equation `(15)`):
   `γ(X) + γ(1 - X) = -£_1(X) - X^{p - 1} - (1 - X)^{p - 1} + w_p + 1` in `(ZMod p)[X]`.
3. **Nielsen's Amended Congruence for ALL Integers `x ∈ ℤ`** (`nielsen_amended_congruence`,
   `ediv_prime_floor_bounds`, `AH.tex` Proposition 5 / Fouché 1985 Proposition 3.1):
   `γ(x mod p) = ((x(x^{p - 1} - 1)) / p) + w_p x + ⌊x / p⌋` in `ZMod p`.
4. **Fermat Quotient Sum at `X = 1/2`** (`truncLogPoly_eval_inv_two`, `sum_two_pow_bernoulli_div`):
   `∑_{n=1}^{p-2} 2^n B_n / n = -q_p(2) + w_p - 1` in `ZMod p`.
5. **Corollary 7 — Sixth-Root Divided-Bernoulli Sum** (`sixth_root_bernoulli_sum`, `AH.tex`
   Corollary 7) for every prime `p > 3`.
6. **Corollary 8 — Eighth-Root Divided-Bernoulli Sum** (`eighth_root_bernoulli_sum`, `AH.tex`
   Corollary 8) for every prime `p > 3`, including a self-contained polynomial proof of the
   supplementary quadratic character congruence `2^{(p - 1)/2} ≡ (-1)^{(p^2 - 1)/8} (mod p)`.
-/

namespace ArtinHasseBernoulli

open Finset Nat Polynomial

theorem zmod_nat_ne_zero_of_lt_local {p k : ℕ} [Fact p.Prime] (hk1 : 0 < k) (hk2 : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro hz
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
  exact Nat.not_lt.mpr (Nat.le_of_dvd hk1 hdvd) hk2

/-! ### 1. Granville–Mattarei–Tauraso Truncated-Logarithm Polynomial Identity -/

/-- The exact integer quotient polynomial
`Q_p(X) = ∑_{k=1}^{p-1} (-1)^{k - 1} (binom(p, k) / p) X^k ∈ ℤ[X]`
satisfying `1 - X^p - (1 - X)^p = p * Q_p(X)` for odd primes `p`. -/
noncomputable def granvilleQuotPoly (p : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Ico 1 p,
    Polynomial.C ((-1 : ℤ) ^ (k - 1) * ((p.choose k / p : ℕ) : ℤ)) * Polynomial.X ^ k

/-- Exact polynomial factorization `1 - X^p - (1 - X)^p = p * granvilleQuotPoly p` in `ℤ[X]`
for every odd prime `p`. -/
theorem one_sub_X_pow_sub_one_sub_X_pow_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    1 - (Polynomial.X : Polynomial ℤ) ^ p - (1 - Polynomial.X) ^ p =
      Polynomial.C (p : ℤ) * granvilleQuotPoly p := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have hsub_neg := congrArg (fun f : Polynomial ℤ => f.comp (-Polynomial.X))
    (X_add_one_pow_prime_sub p)
  simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.sum_comp] at hsub_neg
  have hneg_p : (-(Polynomial.X : Polynomial ℤ)) ^ p = -Polynomial.X ^ p := by
    have h1 : (-(Polynomial.X : Polynomial ℤ)) = (-1 : Polynomial ℤ) * Polynomial.X := by ring
    rw [h1, mul_pow, hodd_p.neg_one_pow, neg_one_mul]
  have h1m : (-(Polynomial.X : Polynomial ℤ) + 1) = 1 - Polynomial.X := by ring
  rw [hneg_p, h1m] at hsub_neg
  have hLHS :
      1 - (Polynomial.X : Polynomial ℤ) ^ p - (1 - Polynomial.X) ^ p =
        -(((1 - Polynomial.X) ^ p - -Polynomial.X ^ p) - 1) := by
    ring
  rw [hLHS, hsub_neg]
  unfold granvilleQuotPoly
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hneg_k :
      (-(Polynomial.X : Polynomial ℤ)) ^ k =
        Polynomial.C ((-1 : ℤ) ^ k) * Polynomial.X ^ k := by
    have h1 : (-(Polynomial.X : Polynomial ℤ)) = Polynomial.C (-1 : ℤ) * Polynomial.X := by simp
    rw [h1, mul_pow, ← Polynomial.C_pow]
  have hsign : -(((p.choose k / p : ℕ) : ℤ) * (-1 : ℤ) ^ k) =
      (-1 : ℤ) ^ (k - 1) * ((p.choose k / p : ℕ) : ℤ) := by
    have hk_s : k = (k - 1) + 1 := by omega
    conv_lhs =>
      arg 1
      arg 2
      rw [hk_s, pow_succ]
    ring
  rw [hneg_k]
  have hrew_term :
      -(Polynomial.C (p : ℤ) *
          (Polynomial.C ((p.choose k / p : ℕ) : ℤ) *
            (Polynomial.C ((-1 : ℤ) ^ k) * Polynomial.X ^ k))) =
        Polynomial.C (p : ℤ) *
          (Polynomial.C (-(((p.choose k / p : ℕ) : ℤ) * (-1 : ℤ) ^ k)) * Polynomial.X ^ k) := by
    simp only [Polynomial.C_neg, Polynomial.C_mul]
    ring
  rw [hrew_term, hsign]

/-- Modulo-`p` reduction of `granvilleQuotPoly p` equals `£_1(X)` in `(ZMod p)[X]`. -/
theorem map_granvilleQuotPoly_eq_truncLogPoly (p : ℕ) [Fact p.Prime] :
    Polynomial.map (Int.castRingHom (ZMod p)) (granvilleQuotPoly p) = truncLogPoly p := by
  unfold granvilleQuotPoly truncLogPoly
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [div_prime_choose_mod p hk.1 hk.2]
  have hsq : (-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1) = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul (k - 1)).neg_one_pow
  congr 1
  congr 1
  calc (-1 : ZMod p) ^ (k - 1) * ((-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹)
    _ = ((-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1)) * ((k : ZMod p))⁻¹ := by ring
    _ = ((k : ZMod p))⁻¹ := by rw [hsq, one_mul]

/-- **Granville–Mattarei–Tauraso Integer Truncated-Logarithm Congruence** (`AH.tex` Eq. `(14)`):
for every odd prime `p` and every integer `x ∈ ℤ`, `p ∣ (1 - x^p - (1 - x)^p)` and
`((1 - x^p - (1 - x)^p) / p : ZMod p) = £_1(x mod p)`. -/
theorem granville_int_congruence {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ) :
    (p : ℤ) ∣ (1 - x ^ p - (1 - x) ^ p) ∧
      (((1 - x ^ p - (1 - x) ^ p) / (p : ℤ) : ℤ) : ZMod p) =
        (truncLogPoly p).eval (x : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hev := congrArg (Polynomial.eval x) (one_sub_X_pow_sub_one_sub_X_pow_eq hp2)
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hev
  refine ⟨⟨(granvilleQuotPoly p).eval x, hev⟩, ?_⟩
  have hp_nz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [hev, Int.mul_ediv_cancel_left _ hp_nz, ← map_granvilleQuotPoly_eq_truncLogPoly p]
  unfold granvilleQuotPoly
  rw [Polynomial.map_sum, eval_finset_sum_poly, eval_finset_sum_poly, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp

/-! ### 2. Parity of `γ(X)` and Symmetrized Functional Equation (Equation (15)) -/

/-- Parity identity `γ(X) + γ(-X) = -X^{p - 1}` in `(ZMod p)[X]` (`AH.tex` Section 4). -/
theorem gammaPoly_add_comp_neg_X {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    gammaPoly p + (gammaPoly p).comp (-Polynomial.X) = -Polynomial.X ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have heven_p1 : Even (p - 1) := by
    rcases hodd_p with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  rw [gammaPoly_eq_neg_sum p, Polynomial.neg_comp, Polynomial.sum_comp]
  have hneg_add :
      -(∑ k ∈ Finset.Ico 2 p,
          Polynomial.C (bernoulliMod p (p - k) * ((k : ZMod p))⁻¹) *
            (Polynomial.X : Polynomial (ZMod p)) ^ k) +
        -(∑ x ∈ Finset.Ico 2 p,
            (Polynomial.C (bernoulliMod p (p - x) * ((x : ZMod p))⁻¹) *
              Polynomial.X ^ x).comp (-Polynomial.X)) =
      -(∑ k ∈ Finset.Ico 2 p,
          (Polynomial.C (bernoulliMod p (p - k) * ((k : ZMod p))⁻¹) * Polynomial.X ^ k +
            (Polynomial.C (bernoulliMod p (p - k) * ((k : ZMod p))⁻¹) *
              Polynomial.X ^ k).comp (-Polynomial.X))) := by
    rw [← neg_add, ← Finset.sum_add_distrib]
  rw [hneg_add]
  have h2_le_p1 : 2 ≤ p - 1 := by omega
  have hp_eq : p = (p - 1) + 1 := by omega
  conv_lhs =>
    arg 1
    arg 1
    rw [hp_eq]
  rw [Finset.sum_Ico_succ_top h2_le_p1]
  have hlow0 :
      (∑ k ∈ Finset.Ico 2 (p - 1),
        (Polynomial.C (bernoulliMod p (p - k) * ((k : ZMod p))⁻¹) *
            (Polynomial.X : Polynomial (ZMod p)) ^ k +
          (Polynomial.C (bernoulliMod p (p - k) * ((k : ZMod p))⁻¹) *
            Polynomial.X ^ k).comp (-Polynomial.X))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rcases Nat.even_or_odd k with heven_k | hodd_k
    · have hodd_pk : Odd (p - k) := by
        rcases hodd_p with ⟨a, ha⟩
        rcases heven_k with ⟨b, hb⟩
        exact ⟨a - b, by omega⟩
      rw [bernoulliMod_eq_zero_of_odd hodd_pk (by omega)]
      simp
    · have hneg_pow : (-(Polynomial.X : Polynomial (ZMod p))) ^ k = -Polynomial.X ^ k := by
        have h1 : (-(Polynomial.X : Polynomial (ZMod p))) =
            (-1 : Polynomial (ZMod p)) * Polynomial.X := by ring
        rw [h1, mul_pow, hodd_k.neg_one_pow, neg_one_mul]
      rw [hneg_pow]
      ring
  rw [hlow0, zero_add]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hp_sub : p - (p - 1) = 1 := by omega
  have hneg_p1 : (-(Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) = Polynomial.X ^ (p - 1) := by
    have h1 : (-(Polynomial.X : Polynomial (ZMod p))) =
        (-1 : Polynomial (ZMod p)) * Polynomial.X := by ring
    rw [h1, mul_pow, heven_p1.neg_one_pow, one_mul]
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
  rw [hp_sub, hneg_p1, bernoulliMod_one (by omega), hp1_cast]
  have hc : -((2 : ZMod p))⁻¹ * (-1 : ZMod p)⁻¹ + -((2 : ZMod p))⁻¹ * (-1 : ZMod p)⁻¹ = 1 := by
    apply mul_left_cancel₀ h2_nz
    have hm1 : (-1 : ZMod p)⁻¹ = -1 := inv_neg_one
    rw [hm1, mul_add]
    simp [mul_inv_cancel₀ h2_nz]
    ring
  rw [← add_mul, ← Polynomial.C_add, hc, map_one, one_mul]

/-- **Symmetrized Functional Equation for `γ(X)`** (`AH.tex` Equation `(15)`):
`γ(X) + γ(1 - X) = -£_1(X) - X^{p - 1} - (1 - X)^{p - 1} + w_p + 1` in `(ZMod p)[X]`. -/
theorem gammaPoly_symm_functional_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    gammaPoly p + (gammaPoly p).comp (1 - Polynomial.X) =
      -truncLogPoly p - Polynomial.X ^ (p - 1) - (1 - Polynomial.X) ^ (p - 1) +
        Polynomial.C (wilsonQuotient p : ZMod p) + 1 := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have heven_p1 : Even (p - 1) := by
    rcases hodd_p with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hpar := congrArg (fun f => f.comp (Polynomial.X - 1)) (gammaPoly_add_comp_neg_X hp2)
  simp only [Polynomial.add_comp, Polynomial.comp_assoc, Polynomial.neg_comp,
    Polynomial.X_comp, Polynomial.pow_comp] at hpar
  have hneg_sub : -(Polynomial.X - 1 : Polynomial (ZMod p)) = 1 - Polynomial.X := by ring
  have hpow_even :
      (Polynomial.X - 1 : Polynomial (ZMod p)) ^ (p - 1) = (1 - Polynomial.X) ^ (p - 1) := by
    have h1 : (Polynomial.X - 1 : Polynomial (ZMod p)) = (-1) * (1 - Polynomial.X) := by ring
    rw [h1, mul_pow, heven_p1.neg_one_pow, one_mul]
  rw [hneg_sub, hpow_even] at hpar
  have hfeq := gammaPoly_functional_eq hp2
  exact eq_of_sub_eq_zero (by linear_combination hpar - hfeq)

/-! ### 3. Nielsen's Amended Congruence (1915 / Fouché 1985) for All Integers `x ∈ ℤ` -/

/-- Verification that Euclidean integer division `x / (p : ℤ)` equals the exact rational floor
`⌊(x : ℚ) / p⌋` for every prime `p` and every integer `x ∈ ℤ` (positive, zero, or negative). -/
theorem ediv_prime_floor_bounds (p : ℕ) [Fact p.Prime] (x : ℤ) :
    ((x / (p : ℤ) : ℤ) : ℚ) ≤ (x : ℚ) / (p : ℚ) ∧
      (x : ℚ) / (p : ℚ) < ((x / (p : ℤ) : ℤ) : ℚ) + 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos_z : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_pos_q : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_prime.pos
  have hdiv := Int.mul_ediv_add_emod x (p : ℤ)
  have hrem0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (ne_of_gt hp_pos_z)
  have hrem_lt : x % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos x hp_pos_z
  have hdiv_q : (p : ℚ) * ((x / (p : ℤ) : ℤ) : ℚ) + ((x % (p : ℤ) : ℤ) : ℚ) = (x : ℚ) := by
    exact_mod_cast hdiv
  have hrem0_q : (0 : ℚ) ≤ ((x % (p : ℤ) : ℤ) : ℚ) := by exact_mod_cast hrem0
  have hrem_lt_q : ((x % (p : ℤ) : ℤ) : ℚ) < (p : ℚ) := by exact_mod_cast hrem_lt
  constructor
  · rw [le_div_iff₀ hp_pos_q]
    linarith
  · rw [div_lt_iff₀ hp_pos_q]
    linarith

/-- Step relation `(x / p) - ((x - 1) / p) ≡ 1 - x^{p - 1} (mod p)` for all `x ∈ ℤ`. -/
theorem ediv_prime_sub_pred_mod (p : ℕ) [Fact p.Prime] (x : ℤ) :
    ((x / (p : ℤ) : ℤ) : ZMod p) - (((x - 1) / (p : ℤ) : ℤ) : ZMod p) =
      1 - (x : ZMod p) ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_nz : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
  set q : ℤ := (x - 1) / (p : ℤ)
  set r : ℤ := (x - 1) % (p : ℤ)
  have hqr : (p : ℤ) * q + r = x - 1 := Int.mul_ediv_add_emod (x - 1) (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg (x - 1) hp_nz
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos (x - 1) hp_pos
  by_cases hr_top : r = (p : ℤ) - 1
  · have hx_eq : x = (q + 1) * (p : ℤ) := by linarith
    have hxq : x / (p : ℤ) = q + 1 := by
      rw [hx_eq, Int.mul_ediv_cancel _ hp_nz]
    have hx_mod0 : (x : ZMod p) = 0 := by
      rw [hx_eq]
      push_cast
      simp
    have hp1_nz : p - 1 ≠ 0 := by omega
    rw [hxq, hx_mod0, zero_pow hp1_nz, sub_zero]
    push_cast
    ring
  · have hr1_lt : r + 1 < (p : ℤ) := by omega
    have hr1_nonneg : 0 ≤ r + 1 := by omega
    have hx_eq : x = (r + 1) + q * (p : ℤ) := by linarith
    have hxq : x / (p : ℤ) = q := by
      rw [hx_eq, Int.add_mul_ediv_right _ _ hp_nz,
        Int.ediv_eq_zero_of_lt hr1_nonneg hr1_lt, zero_add]
    have hx_nz : (x : ZMod p) ≠ 0 := by
      intro hz
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hz
      have hrem_x : x % (p : ℤ) = 0 := by
        rw [hk, Int.mul_emod_right]
      have hrem_x2 : x % (p : ℤ) = r + 1 := by
        rw [hx_eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr1_nonneg hr1_lt]
      linarith
    rw [hxq, sub_self, ZMod.pow_card_sub_one_eq_one hx_nz, sub_self]

/-- **Nielsen's Amended Congruence (1915) / Fouché's Congruence (1985)** (`AH.tex` Proposition 5):
for every odd prime `p` and EVERY integer `x ∈ ℤ` (positive, zero, or negative),
`p ∣ x * (x^{p - 1} - 1)` and
`γ(x mod p) = ((x * (x^{p - 1} - 1)) / p) + w_p * x + ⌊x / p⌋` in `ZMod p`. -/
theorem nielsen_amended_congruence {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ) :
    (p : ℤ) ∣ (x * (x ^ (p - 1) - 1)) ∧
      (gammaPoly p).eval (x : ZMod p) =
        (((x * (x ^ (p - 1) - 1)) / (p : ℤ) : ℤ) : ZMod p) +
          (wilsonQuotient p : ZMod p) * (x : ZMod p) +
          ((x / (p : ℤ) : ℤ) : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have hp_nz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hxp_eq : ∀ z : ℤ, z * (z ^ (p - 1) - 1) = z ^ p - z := by
    intro z
    have hp_s : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_prime.pos).symm
    conv_rhs =>
      arg 1
      rw [hp_s, _root_.pow_succ']
    ring
  have hdvd_f : ∀ z : ℤ, (p : ℤ) ∣ (z ^ p - z) := by
    intro z
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  refine ⟨by rw [hxp_eq]; exact hdvd_f x, ?_⟩
  let D : ℤ → ZMod p := fun z =>
    (gammaPoly p).eval (z : ZMod p) -
      ((((z ^ p - z) / (p : ℤ) : ℤ) : ZMod p) +
        (wilsonQuotient p : ZMod p) * (z : ZMod p) +
        ((z / (p : ℤ) : ℤ) : ZMod p))
  suffices hD0 : ∀ z : ℤ, D z = 0 by
    have hz := hD0 x
    unfold D at hz
    rw [hxp_eq]
    exact sub_eq_zero.mp hz
  have hD_zero : D 0 = 0 := by
    unfold D
    have hg0 : (gammaPoly p).eval (0 : ZMod p) = 0 := by
      unfold gammaPoly
      rw [eval_finset_sum_poly]
      apply Finset.sum_eq_zero
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hpn : p - n ≠ 0 := by omega
      simp [zero_pow hpn]
    simp [hg0, zero_pow hp_prime.ne_zero]
  have hD_step : ∀ z : ℤ, D z = D (z - 1) := by
    intro z
    unfold D
    have hfeq := congrArg (Polynomial.eval (z : ZMod p)) (gammaPoly_functional_eq hp2)
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C] at hfeq
    have hcast_sub : (((z - 1 : ℤ) : ZMod p)) = (z : ZMod p) - 1 := by push_cast; rfl
    have hgran := granville_int_congruence hp2 z
    have h1mz_p : (1 - z) ^ p = -((z - 1) ^ p) := by
      have h1 : (1 - z : ℤ) = (-1) * (z - 1) := by ring
      rw [h1, mul_pow, hodd_p.neg_one_pow, neg_one_mul]
    have hnum_diff :
        (z ^ p - z) - ((z - 1) ^ p - (z - 1)) = -(1 - z ^ p - (1 - z) ^ p) := by
      rw [h1mz_p]
      ring
    obtain ⟨a, ha⟩ := hdvd_f z
    obtain ⟨b, hb⟩ := hdvd_f (z - 1)
    have hdiv_diff :
        (z ^ p - z) / (p : ℤ) - ((z - 1) ^ p - (z - 1)) / (p : ℤ) =
          -((1 - z ^ p - (1 - z) ^ p) / (p : ℤ)) := by
      have hc_eq : (1 - z ^ p - (1 - z) ^ p) = (p : ℤ) * (b - a) := by
        linarith [hnum_diff, ha, hb]
      rw [ha, hb, hc_eq,
        Int.mul_ediv_cancel_left _ hp_nz,
        Int.mul_ediv_cancel_left _ hp_nz,
        Int.mul_ediv_cancel_left _ hp_nz]
      ring
    have hdiv_mod :
        (((z ^ p - z) / (p : ℤ) : ℤ) : ZMod p) -
          ((((z - 1) ^ p - (z - 1)) / (p : ℤ) : ℤ) : ZMod p) =
        -(truncLogPoly p).eval (z : ZMod p) := by
      rw [← Int.cast_sub, hdiv_diff, Int.cast_neg, hgran.2]
    have hfloor_step := ediv_prime_sub_pred_mod p z
    rw [hcast_sub]
    linear_combination -hfeq - hdiv_mod - hfloor_step
  intro z
  induction z using Int.induction_on with
  | zero => exact hD_zero
  | succ k ih =>
    have hstep := hD_step ((k : ℤ) + 1)
    simp only [add_sub_cancel_right] at hstep
    rw [hstep, ih]
  | pred k ih =>
    have hstep := hD_step (-(k : ℤ))
    rw [← hstep, ih]

/-! ### 4. Fermat Quotient `q_p(2)` and `∑_{n=1}^{p-2} 2^n B_n / n` -/

/-- The Fermat quotient of `2` modulo an odd prime `p`: `q_p(2) = (2^{p - 1} - 1) / p ∈ ℤ`. -/
def fermatQuotientTwo (p : ℕ) : ℤ :=
  ((2 : ℤ) ^ (p - 1) - 1) / (p : ℤ)

theorem prime_mul_fermatQuotientTwo {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) * fermatQuotientTwo p = (2 : ℤ) ^ (p - 1) - 1 := by
  have hp_prime : p.Prime := Fact.out
  have h2_nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp_prime.two_le
    omega
  have hdvd : (p : ℤ) ∣ ((2 : ℤ) ^ (p - 1) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one h2_nz, sub_self]
  unfold fermatQuotientTwo
  exact Int.mul_ediv_cancel' hdvd

/-- Evaluation `£_1(1/2) = q_p(2)` in `ZMod p` for every odd prime `p` (`AH.tex` Section 5). -/
theorem truncLogPoly_eval_inv_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (truncLogPoly p).eval (((2 : ZMod p))⁻¹) = (fermatQuotientTwo p : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have h2_nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp_prime.two_le
    omega
  have hpoly_q := congrArg (Polynomial.map (Int.castRingHom ℚ))
    (one_sub_X_pow_sub_one_sub_X_pow_eq hp2)
  have hev_q := congrArg (Polynomial.eval (2⁻¹ : ℚ)) hpoly_q
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hev_q
  have hhalf : (1 : ℚ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [hhalf] at hev_q
  have h2p_mul :
      (2 : ℚ) ^ p * (1 - (2⁻¹ : ℚ) ^ p - (2⁻¹ : ℚ) ^ p) =
        2 * ((p : ℚ) * (fermatQuotientTwo p : ℚ)) := by
    have h2p_inv : (2 : ℚ) ^ p * (2⁻¹ : ℚ) ^ p = 1 := by
      rw [← mul_pow]
      norm_num
    have hfq : ((p : ℚ) * (fermatQuotientTwo p : ℚ)) = (2 : ℚ) ^ (p - 1) - 1 := by
      exact_mod_cast prime_mul_fermatQuotientTwo hp2
    have hp_s : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp_prime.pos, _root_.pow_succ']
    linarith
  have hp_q_nz : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have h2p_q_nz : (2 : ℚ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  have hquot_q :
      (Polynomial.map (Int.castRingHom ℚ) (granvilleQuotPoly p)).eval (2⁻¹ : ℚ) =
        ((2 * fermatQuotientTwo p : ℤ) : ℚ) / (((2 ^ p : ℕ) : ℤ) : ℚ) := by
    have h1 : (2 : ℚ) ^ p * ((p : ℚ) *
        (Polynomial.map (Int.castRingHom ℚ) (granvilleQuotPoly p)).eval (2⁻¹ : ℚ)) =
        2 * ((p : ℚ) * (fermatQuotientTwo p : ℚ)) := by
      rw [← hev_q, h2p_mul]
    have h2 : (2 : ℚ) ^ p *
        (Polynomial.map (Int.castRingHom ℚ) (granvilleQuotPoly p)).eval (2⁻¹ : ℚ) =
        2 * (fermatQuotientTwo p : ℚ) := by
      apply mul_left_cancel₀ hp_q_nz
      linarith
    push_cast
    rw [eq_div_iff h2p_q_nz]
    linarith
  have h2p_zmod_nz : (((2 ^ p : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    exact pow_ne_zero p h2_nz
  let valZ : ZLocal p :=
    ∑ k ∈ Finset.Ico 1 p,
      (((-1 : ℤ) ^ (k - 1) * ((p.choose k / p : ℕ) : ℤ)) : ZLocal p) *
        (⟨((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ), div_int_mem_zLocal (by simpa using h2_nz)⟩) ^ k
  have hvalZ_q :
      valZ.1 = (Polynomial.map (Int.castRingHom ℚ) (granvilleQuotPoly p)).eval (2⁻¹ : ℚ) := by
    unfold valZ granvilleQuotPoly
    rw [Polynomial.map_sum, eval_finset_sum_poly]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    simp [one_div]
  have hvalZ_eq :
      valZ = ⟨((2 * fermatQuotientTwo p : ℤ) : ℚ) / (((2 ^ p : ℕ) : ℤ) : ℚ),
        div_int_mem_zLocal h2p_zmod_nz⟩ := by
    ext
    rw [hvalZ_q, hquot_q]
  have hmod1 : toZMod p valZ = (fermatQuotientTwo p : ZMod p) := by
    rw [hvalZ_eq, toZMod_mk_div_int h2p_zmod_nz]
    push_cast
    rw [ZMod.pow_card]
    calc (2 : ZMod p) * (fermatQuotientTwo p : ZMod p) * ((2 : ZMod p))⁻¹
      _ = ((2 : ZMod p) * ((2 : ZMod p))⁻¹) * (fermatQuotientTwo p : ZMod p) := by ring
      _ = (fermatQuotientTwo p : ZMod p) := by rw [mul_inv_cancel₀ h2_nz, one_mul]
  have hmod2 : toZMod p valZ = (truncLogPoly p).eval (((2 : ZMod p))⁻¹) := by
    rw [← map_granvilleQuotPoly_eq_truncLogPoly p]
    unfold valZ granvilleQuotPoly
    rw [map_sum, Polynomial.map_sum, eval_finset_sum_poly]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_mul, toZMod_intCast, map_pow, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    congr 2
    rw [toZMod_mk_div_int (by simpa using h2_nz)]
    simp
  rw [← hmod2, hmod1]

/-- **Divided-Bernoulli Fermat Quotient Congruence** (`AH.tex` Section 5):
`∑_{n=1}^{p-2} 2^n B_n / n = -q_p(2) + w_p - 1` in `ZMod p` for every odd prime `p`. -/
theorem sum_two_pow_bernoulli_div {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ n ∈ Finset.Ico 1 (p - 1),
      (2 : ZMod p) ^ n * bernoulliMod p n * ((n : ZMod p))⁻¹ =
    -(fermatQuotientTwo p : ZMod p) + (wilsonQuotient p : ZMod p) - 1 := by
  have hp_prime : p.Prime := Fact.out
  have h2_nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp_prime.two_le
    omega
  have hinv2_nz : (((2 : ZMod p))⁻¹) ≠ 0 := inv_ne_zero h2_nz
  have hev := congrArg (Polynomial.eval (((2 : ZMod p))⁻¹)) (gammaPoly_symm_functional_eq hp2)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_comp,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_C] at hev
  have h1_sub_half : (1 : ZMod p) - ((2 : ZMod p))⁻¹ = ((2 : ZMod p))⁻¹ := by
    apply mul_left_cancel₀ h2_nz
    rw [mul_sub, mul_one, mul_inv_cancel₀ h2_nz]
    ring
  rw [h1_sub_half, truncLogPoly_eval_inv_two hp2,
    ZMod.pow_card_sub_one_eq_one hinv2_nz] at hev
  have hgamma_half :
      (gammaPoly p).eval (((2 : ZMod p))⁻¹) + (gammaPoly p).eval (((2 : ZMod p))⁻¹) =
        ∑ n ∈ Finset.Ico 1 (p - 1),
          (2 : ZMod p) ^ n * bernoulliMod p n * ((n : ZMod p))⁻¹ := by
    rw [← two_mul]
    unfold gammaPoly
    rw [eval_finset_sum_poly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ico] at hn
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow_split :
        (2 : ZMod p) * (((2 : ZMod p))⁻¹) ^ (p - n) = (2 : ZMod p) ^ n := by
      have h2n_nz : (2 : ZMod p) ^ (p - n) ≠ 0 := pow_ne_zero (p - n) h2_nz
      rw [inv_pow]
      apply mul_right_cancel₀ h2n_nz
      rw [mul_assoc, inv_mul_cancel₀ h2n_nz, mul_one, ← pow_add,
        show n + (p - n) = p by omega, ZMod.pow_card]
    calc (2 : ZMod p) * (bernoulliMod p n * ((n : ZMod p))⁻¹ * (((2 : ZMod p))⁻¹) ^ (p - n))
      _ = ((2 : ZMod p) * (((2 : ZMod p))⁻¹) ^ (p - n)) *
          (bernoulliMod p n * ((n : ZMod p))⁻¹) := by ring
      _ = (2 : ZMod p) ^ n * bernoulliMod p n * ((n : ZMod p))⁻¹ := by
        rw [hpow_split]
        ring
  rw [← hgamma_half, hev]
  ring

/-! ### 5. Monic Quadratic Quotient Helpers & Corollary 7 (Sixth-Root Sum) -/

/-- Over any commutative ring `R`, if a monic quadratic `X^2 + a X + b` divides a constant
polynomial `C c`, then `c = 0`. -/
theorem eq_zero_of_X_sq_add_dvd_C {R : Type*} [CommRing R] (a b c : R)
    (hdvd : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) ∣
      Polynomial.C c) : c = 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  by_cases hQ0 : Q = 0
  · rw [hQ0, mul_zero] at hQ
    simpa using congrArg (fun f => f.coeff 0) hQ
  · exfalso
    set d := Q.natDegree
    have hcoeff := congrArg (fun f => f.coeff (d + 2)) hQ
    have hL : (Polynomial.C c).coeff (d + 2) = 0 := by
      rw [Polynomial.coeff_C]
      simp
    have hgt1 : Q.natDegree < d + 1 := by omega
    have hgt2 : Q.natDegree < d + 2 := by omega
    have hR :
        ((Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) * Q).coeff (d + 2) =
          Q.coeff d := by
      have hsplit :
          (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) * Q =
            Q * Polynomial.X ^ 2 + Polynomial.C a * (Q * Polynomial.X) + Polynomial.C b * Q := by
        ring
      rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt2]
      ring
    rw [hL] at hcoeff
    have hQd : Q.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, ← hR, ← hcoeff]
    exact (Polynomial.leadingCoeff_ne_zero.mpr hQ0) hQd

/-- Over `ℤ[X]`, if a monic quadratic `X^2 + a X + b` divides `C p * F` for a prime `p`, then it
divides `F`. -/
theorem dvd_of_X_sq_add_dvd_prime_mul {p : ℕ} [Fact p.Prime] (a b : ℤ) (F : Polynomial ℤ)
    (hdvd : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) ∣
      (Polynomial.C (p : ℤ) * F)) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) ∣ F := by
  have hp_prime : p.Prime := Fact.out
  rcases hdvd with ⟨Q, hQ⟩
  have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hQ
  simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
    Int.cast_natCast, ZMod.natCast_self, map_zero, zero_mul,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X] at hmap
  set M_mod : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 + Polynomial.C (a : ZMod p) * Polynomial.X + Polynomial.C (b : ZMod p)
  have hM_nz : M_mod ≠ 0 := by
    intro hz
    have hc2 := congrArg (fun f => f.coeff 2) hz
    unfold M_mod at hc2
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by decide : (2 : ℕ) ≠ 1),
      mul_zero, Polynomial.coeff_C, ite_eq_right (by decide : (2 : ℕ) ≠ 0),
      Polynomial.coeff_zero, add_zero, add_zero] at hc2
    exact one_ne_zero hc2
  have hQ_mod0 : Polynomial.map (Int.castRingHom (ZMod p)) Q = 0 :=
    (mul_eq_zero.mp hmap.symm).resolve_left hM_nz
  have hp_coeff : ∀ k : ℕ, (p : ℤ) ∣ Q.coeff k := by
    intro k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hk := congrArg (fun f => f.coeff k) hQ_mod0
    simpa using hk
  let Q' : Polynomial ℤ :=
    ∑ k ∈ Finset.range (Q.natDegree + 1),
      Polynomial.C (Q.coeff k / (p : ℤ)) * Polynomial.X ^ k
  have hpQ' : Polynomial.C (p : ℤ) * Q' = Q := by
    conv_rhs =>
      rw [poly_eq_sum_range_of_coeff_gt_zero Q Q.natDegree
        (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi)]
    unfold Q'
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, ← Polynomial.C_mul, Int.mul_ediv_cancel' (hp_coeff k)]
  have hCp_nz : (Polynomial.C (p : ℤ) : Polynomial ℤ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  refine ⟨Q', ?_⟩
  apply mul_left_cancel₀ hCp_nz
  rw [hQ, ← hpQ']
  ring

/-- Polynomial congruence compatibility: `A - B ∣ P.comp A - P.comp B` in `R[X]`. -/
theorem sub_dvd_comp_sub {R : Type*} [CommRing R] (P A B : Polynomial R) :
    (A - B) ∣ (P.comp A - P.comp B) := by
  have hP := poly_eq_sum_range_of_coeff_gt_zero P P.natDegree
    (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  conv_lhs => skip
  have hrew : P.comp A - P.comp B =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff m) * (A ^ m - B ^ m) := by
    conv_lhs =>
      rw [hP, Polynomial.sum_comp, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, ← mul_sub]
  rw [hrew]
  apply Finset.dvd_sum
  intro m _
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow A B m) _

/-- In `(ZMod p)[X]`, `(X^2 - X + 1) ∣ £_1(X)` and `(X^2 - X + 1) ∣ £_1(1 - X)` for every prime
`p > 3`. -/
theorem phi6_dvd_truncLogPoly {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ((Polynomial.X : Polynomial (ZMod p)) ^ 2 - Polynomial.X + 1) ∣ truncLogPoly p ∧
      ((Polynomial.X : Polynomial (ZMod p)) ^ 2 - Polynomial.X + 1) ∣
        (truncLogPoly p).comp (1 - Polynomial.X) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  set PhiZ : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.X + 1
  have hPhiZ_form : PhiZ =
      Polynomial.X ^ 2 + Polynomial.C (-1 : ℤ) * Polynomial.X + Polynomial.C (1 : ℤ) := by
    unfold PhiZ
    simp
    ring
  have hX3 : PhiZ ∣ ((Polynomial.X : Polynomial ℤ) ^ 3 - (-1)) :=
    ⟨Polynomial.X + 1, by unfold PhiZ; ring⟩
  have hX6 : PhiZ ∣ ((Polynomial.X : Polynomial ℤ) ^ 6 - 1) :=
    ⟨(Polynomial.X ^ 3 - 1) * (Polynomial.X + 1), by unfold PhiZ; ring⟩
  have h1mX : PhiZ ∣ ((1 - (Polynomial.X : Polynomial ℤ)) - (-Polynomial.X ^ 2)) :=
    ⟨1, by unfold PhiZ; ring⟩
  -- For prime `p > 3`, `p % 6 = 1 ∨ p % 6 = 5`
  have hp_mod6 : p % 6 = 1 ∨ p % 6 = 5 := by
    rcases hp_prime.odd_of_ne_two hp2 with ⟨m, hm⟩
    have hnot3 : p % 3 ≠ 0 := by
      intro h3
      have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases hp_prime.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega
    omega
  have hPhiZ_dvd_num :
      PhiZ ∣ (1 - (Polynomial.X : Polynomial ℤ) ^ p - (1 - Polynomial.X) ^ p) := by
    set q := p / 6
    have hd1 : PhiZ ∣ ((1 - (Polynomial.X : Polynomial ℤ)) ^ p - (-Polynomial.X ^ 2) ^ p) :=
      dvd_trans h1mX (sub_dvd_pow_sub_pow _ _ p)
    rcases hp_mod6 with h1 | h5
    · have hp_eq : p = 6 * q + 1 := by omega
      have hd_Xp : PhiZ ∣ ((Polynomial.X : Polynomial ℤ) ^ p - Polynomial.X) := by
        have hrew : (Polynomial.X : Polynomial ℤ) ^ p - Polynomial.X =
            Polynomial.X * ((Polynomial.X ^ 6) ^ q - 1 ^ q) := by
          rw [hp_eq, pow_add, pow_one, pow_mul, one_pow]
          ring
        rw [hrew]
        exact dvd_mul_of_dvd_right (dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ q)) _
      have hd_negX2 : PhiZ ∣ ((-Polynomial.X ^ 2) ^ p - (1 - Polynomial.X)) := by
        have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
        have hneg_pow : (-(Polynomial.X : Polynomial ℤ) ^ 2) ^ p = -(Polynomial.X ^ (2 * p)) := by
          have h : (-(Polynomial.X : Polynomial ℤ) ^ 2) = (-1) * Polynomial.X ^ 2 := by ring
          rw [h, mul_pow, hodd_p.neg_one_pow, ← pow_mul, neg_one_mul]
        have h2p : 2 * p = 6 * (2 * q) + 2 := by omega
        have hrew : -(Polynomial.X : Polynomial ℤ) ^ (2 * p) - (1 - Polynomial.X) =
            -(Polynomial.X ^ 2 * ((Polynomial.X ^ 6) ^ (2 * q) - 1 ^ (2 * q))) - PhiZ := by
          unfold PhiZ
          rw [h2p, pow_add, pow_mul, one_pow]
          ring
        rw [hneg_pow, hrew]
        exact _root_.dvd_sub
          (dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ (2 * q))) _))
          dvd_rfl
      have htot :
          1 - (Polynomial.X : Polynomial ℤ) ^ p - (1 - Polynomial.X) ^ p =
            -((Polynomial.X ^ p - Polynomial.X) +
              ((1 - Polynomial.X) ^ p - (-Polynomial.X ^ 2) ^ p) +
              ((-Polynomial.X ^ 2) ^ p - (1 - Polynomial.X))) := by
        ring
      rw [htot]
      exact dvd_neg.mpr (dvd_add (dvd_add hd_Xp hd1) hd_negX2)
    · have hp_eq : p = 6 * q + 5 := by omega
      have hd_Xp : PhiZ ∣ ((Polynomial.X : Polynomial ℤ) ^ p - (1 - Polynomial.X)) := by
        have hrew : (Polynomial.X : Polynomial ℤ) ^ p - (1 - Polynomial.X) =
            Polynomial.X ^ 5 * ((Polynomial.X ^ 6) ^ q - 1 ^ q) +
              (Polynomial.X ^ 3 - (-1)) * Polynomial.X ^ 2 - PhiZ := by
          unfold PhiZ
          rw [hp_eq, pow_add, pow_mul, one_pow]
          ring
        rw [hrew]
        exact _root_.dvd_sub
          (dvd_add
            (dvd_mul_of_dvd_right (dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ q)) _)
            (dvd_mul_of_dvd_left hX3 _))
          dvd_rfl
      have hd_negX2 : PhiZ ∣ ((-Polynomial.X ^ 2) ^ p - Polynomial.X) := by
        have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
        have hneg_pow : (-(Polynomial.X : Polynomial ℤ) ^ 2) ^ p = -(Polynomial.X ^ (2 * p)) := by
          have h : (-(Polynomial.X : Polynomial ℤ) ^ 2) = (-1) * Polynomial.X ^ 2 := by ring
          rw [h, mul_pow, hodd_p.neg_one_pow, ← pow_mul, neg_one_mul]
        have h2p : 2 * p = 6 * (2 * q + 1) + 4 := by omega
        have hrew : -(Polynomial.X : Polynomial ℤ) ^ (2 * p) - Polynomial.X =
            -(Polynomial.X ^ 4 * ((Polynomial.X ^ 6) ^ (2 * q + 1) - 1 ^ (2 * q + 1))) -
              (Polynomial.X ^ 3 - (-1)) * Polynomial.X := by
          rw [h2p, pow_add, pow_mul, one_pow]
          ring
        rw [hneg_pow, hrew]
        exact _root_.dvd_sub
          (dvd_neg.mpr
            (dvd_mul_of_dvd_right (dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ (2 * q + 1))) _))
          (dvd_mul_of_dvd_left hX3 _)
      have htot :
          1 - (Polynomial.X : Polynomial ℤ) ^ p - (1 - Polynomial.X) ^ p =
            -((Polynomial.X ^ p - (1 - Polynomial.X)) +
              ((1 - Polynomial.X) ^ p - (-Polynomial.X ^ 2) ^ p) +
              ((-Polynomial.X ^ 2) ^ p - Polynomial.X)) := by
        ring
      rw [htot]
      exact dvd_neg.mpr (dvd_add (dvd_add hd_Xp hd1) hd_negX2)
  rw [one_sub_X_pow_sub_one_sub_X_pow_eq hp2, hPhiZ_form] at hPhiZ_dvd_num
  have hPhiZ_dvd_Q := dvd_of_X_sq_add_dvd_prime_mul (-1) 1 (granvilleQuotPoly p) hPhiZ_dvd_num
  rw [← hPhiZ_form] at hPhiZ_dvd_Q
  rcases hPhiZ_dvd_Q with ⟨R, hR⟩
  have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hR
  rw [map_granvilleQuotPoly_eq_truncLogPoly p] at hmap
  have hmap_Phi :
      Polynomial.map (Int.castRingHom (ZMod p)) PhiZ =
        (Polynomial.X : Polynomial (ZMod p)) ^ 2 - Polynomial.X + 1 := by
    unfold PhiZ
    simp
  rw [Polynomial.map_mul, hmap_Phi] at hmap
  have hdvd_L : ((Polynomial.X : Polynomial (ZMod p)) ^ 2 - Polynomial.X + 1) ∣ truncLogPoly p :=
    ⟨Polynomial.map (Int.castRingHom (ZMod p)) R, hmap⟩
  refine ⟨hdvd_L, ?_⟩
  rcases hdvd_L with ⟨S, hS⟩
  have hcomp := congrArg (fun f => f.comp (1 - (Polynomial.X : Polynomial (ZMod p)))) hS
  rw [Polynomial.mul_comp] at hcomp
  have hPhi_symm :
      ((Polynomial.X : Polynomial (ZMod p)) ^ 2 - Polynomial.X + 1).comp (1 - Polynomial.X) =
        Polynomial.X ^ 2 - Polynomial.X + 1 := by
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.one_comp]
    ring
  rw [hPhi_symm] at hcomp
  exact ⟨S.comp (1 - Polynomial.X), hcomp⟩

/-- Six-root alternating filter congruence modulo `X^2 - X + 1`:
`∑_{j=0}^5 (-1)^j X^{n j} ≡ if n % 6 = 3 then 6 else 0 (mod X^2 - X + 1)`. -/
theorem phi6_dvd_alternating_sixth_sum (p n : ℕ) :
    ((Polynomial.X : Polynomial (ZMod p)) ^ 2 - Polynomial.X + 1) ∣
      ((∑ j ∈ Finset.range 6,
          Polynomial.C ((-1 : ZMod p) ^ j) * (Polynomial.X : Polynomial (ZMod p)) ^ (n * j)) -
        if n % 6 = 3 then Polynomial.C (6 : ZMod p) else 0) := by
  set Phi : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.X + 1
  have hX6 : Phi ∣ ((Polynomial.X : Polynomial (ZMod p)) ^ 6 - 1) :=
    ⟨(Polynomial.X ^ 3 - 1) * (Polynomial.X + 1), by unfold Phi; ring⟩
  set q := n / 6
  set r := n % 6
  have hnq : 6 * q + r = n := Nat.div_add_mod n 6
  have hred :
      Phi ∣
        ((∑ j ∈ Finset.range 6,
            Polynomial.C ((-1 : ZMod p) ^ j) * (Polynomial.X : Polynomial (ZMod p)) ^ (n * j)) -
          (∑ j ∈ Finset.range 6,
            Polynomial.C ((-1 : ZMod p) ^ j) * (Polynomial.X : Polynomial (ZMod p)) ^ (r * j))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    have hpow :
        (Polynomial.X : Polynomial (ZMod p)) ^ (n * j) - Polynomial.X ^ (r * j) =
          Polynomial.X ^ (r * j) * ((Polynomial.X ^ 6) ^ (q * j) - 1 ^ (q * j)) := by
      rw [← hnq, add_mul, pow_add, one_pow, ← pow_mul, mul_assoc]
      ring
    rw [hpow]
    exact dvd_mul_of_dvd_right (dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ (q * j))) _
  have hr_lt : r < 6 := Nat.mod_lt n (by decide)
  have hrem_r :
      Phi ∣
        ((∑ j ∈ Finset.range 6,
            Polynomial.C ((-1 : ZMod p) ^ j) * (Polynomial.X : Polynomial (ZMod p)) ^ (r * j)) -
          if r = 3 then Polynomial.C (6 : ZMod p) else 0) := by
    have hrange6 :
        ∀ f : ℕ → Polynomial (ZMod p),
          ∑ j ∈ Finset.range 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
      intro f
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hrange6]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr_cases with h | h | h | h | h | h <;> rw [h]
    · simp only [zero_mul, pow_zero, mul_one, show (0 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero]
      exact ⟨0, by simp; ring⟩
    · simp only [one_mul, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero]
      exact ⟨1 - Polynomial.X ^ 3, by unfold Phi; simp; ring⟩
    · simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero]
      exact ⟨-(1 - Polynomial.X ^ 2 + Polynomial.X ^ 4) *
        (Polynomial.X ^ 3 - 1) * (Polynomial.X + 1), by unfold Phi; simp; ring⟩
    · simp only [↓reduceIte]
      have hC6 : Polynomial.C (6 : ZMod p) = (6 : Polynomial (ZMod p)) := Polynomial.C_ofNat 6
      rw [hC6]
      exact ⟨-(Polynomial.X + 1) *
        (5 - 4 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 6 -
          2 * Polynomial.X ^ 9 + Polynomial.X ^ 12),
        by unfold Phi; simp only [map_pow, Polynomial.C_neg, map_one]; ring⟩
    · simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero]
      exact ⟨-(1 - Polynomial.X ^ 4 + Polynomial.X ^ 8) *
        (Polynomial.X ^ 6 + 1) * (Polynomial.X ^ 3 - 1) * (Polynomial.X + 1),
        by unfold Phi; simp; ring⟩
    · simp only [show (5 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero]
      exact ⟨(1 - Polynomial.X ^ 15) *
        (Polynomial.X ^ 8 + Polynomial.X ^ 7 - Polynomial.X ^ 5 -
          Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X + 1),
        by unfold Phi; simp; ring⟩
  have hadd := dvd_add hred hrem_r
  simpa [r, sub_add_sub_cancel] using hadd

/-- **Avitabile–Mattarei Corollary 7 — Sixth-Root Divided-Bernoulli Congruence** (`AH.tex`
Corollary 7): for every prime `p > 3`,
`∑_{m=0}^{(p - 5)/6} B_{p - 6m - 3} / (2m + 1)` equals `-1/2` if `p ≡ 1 (mod 3)` and `1` if
`p ≡ 2 (mod 3)` in `ZMod p` (matching `1/4 - (3/4)(p/3)`). -/
theorem sixth_root_bernoulli_sum {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ∑ m ∈ Finset.range ((p - 5) / 6 + 1),
      bernoulliMod p (p - 6 * m - 3) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹) =
    if p % 3 = 1 then -(((2 : ZMod p))⁻¹) else 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by
    rcases hp_prime.odd_of_ne_two hp2 with ⟨m, hm⟩
    omega
  set Phi : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.X + 1
  set S6 : Polynomial (ZMod p) :=
    ∑ j ∈ Finset.range 6,
      Polynomial.C ((-1 : ZMod p) ^ j) * (gammaPoly p).comp (Polynomial.X ^ j)
  -- 1. Evaluate `S6 mod Phi` via `gammaPoly_functional_eq`
  rcases phi6_dvd_truncLogPoly hp with ⟨hPhi_L, hPhi_L1m⟩
  have hX6 : Phi ∣ ((Polynomial.X : Polynomial (ZMod p)) ^ 6 - 1) :=
    ⟨(Polynomial.X ^ 3 - 1) * (Polynomial.X + 1), by unfold Phi; ring⟩
  have hS6_rhs :
      Phi ∣ (S6 - Polynomial.C (if p % 3 = 1 then (1 : ZMod p) else -2)) := by
    have hrange6 :
        S6 = (gammaPoly p).comp 1 - gammaPoly p +
          (gammaPoly p).comp (Polynomial.X ^ 2) - (gammaPoly p).comp (Polynomial.X ^ 3) +
          (gammaPoly p).comp (Polynomial.X ^ 4) - (gammaPoly p).comp (Polynomial.X ^ 5) := by
      unfold S6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one, Polynomial.comp_X]
      simp
      ring
    have hd2 : Phi ∣ ((gammaPoly p).comp (Polynomial.X ^ 2) -
        (gammaPoly p).comp (Polynomial.X - 1)) :=
      dvd_trans ⟨1, by unfold Phi; ring⟩ (sub_dvd_comp_sub (gammaPoly p) _ _)
    have hd3 : Phi ∣ ((gammaPoly p).comp (Polynomial.X ^ 3) -
        (gammaPoly p).comp (-1)) :=
      dvd_trans ⟨Polynomial.X + 1, by unfold Phi; ring⟩ (sub_dvd_comp_sub (gammaPoly p) _ _)
    have hd4 : Phi ∣ ((gammaPoly p).comp (Polynomial.X ^ 4) -
        (gammaPoly p).comp ((1 - Polynomial.X) - 1)) :=
      dvd_trans ⟨Polynomial.X * (Polynomial.X + 1), by unfold Phi; ring⟩
        (sub_dvd_comp_sub (gammaPoly p) _ _)
    have hd5 : Phi ∣ ((gammaPoly p).comp (Polynomial.X ^ 5) -
        (gammaPoly p).comp (1 - Polynomial.X)) :=
      dvd_trans ⟨Polynomial.X ^ 2 * (Polynomial.X + 1) - 1, by unfold Phi; ring⟩
        (sub_dvd_comp_sub (gammaPoly p) _ _)
    have hg1 : (gammaPoly p).comp (1 : Polynomial (ZMod p)) =
        Polynomial.C (wilsonQuotient p : ZMod p) := by
      have hc : (1 : Polynomial (ZMod p)) = Polynomial.C 1 := map_one Polynomial.C |>.symm
      rw [hc, Polynomial.comp_C, gammaPoly_eval_one hp2]
    have hgm1 : (gammaPoly p).comp (-1 : Polynomial (ZMod p)) =
        Polynomial.C (-(wilsonQuotient p : ZMod p) - 1) := by
      have hc : (-1 : Polynomial (ZMod p)) = Polynomial.C (-1) := by simp
      have hev0 := congrArg (Polynomial.eval 0) (gammaPoly_functional_eq hp2)
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
        Polynomial.eval_one, zero_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_C] at hev0
      have hg0 : (gammaPoly p).eval 0 = 0 := by
        unfold gammaPoly
        rw [eval_finset_sum_poly]
        apply Finset.sum_eq_zero
        intro n hn
        rw [Finset.mem_Ico] at hn
        simp [zero_pow (by omega : p - n ≠ 0)]
      have hL0 : (truncLogPoly p).eval 0 = 0 := by
        unfold truncLogPoly
        rw [eval_finset_sum_poly]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Ico] at hk
        simp [zero_pow (by omega : k ≠ 0)]
      rw [hg0, hL0, zero_pow (by omega : p - 1 ≠ 0)] at hev0
      rw [hc, Polynomial.comp_C]
      congr 1
      linear_combination hev0
    have hfeq1 := gammaPoly_functional_eq hp2
    have hfeq2 := congrArg (fun f => f.comp (1 - (Polynomial.X : Polynomial (ZMod p))))
      (gammaPoly_functional_eq hp2)
    simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.C_comp] at hfeq2
    have hS6_step1 :
        Phi ∣ (S6 - ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) +
          (1 - Polynomial.X) ^ (p - 1) - 1)) := by
      have hcomb :
          S6 - (Polynomial.X ^ (p - 1) + (1 - Polynomial.X) ^ (p - 1) - 1) =
            ((gammaPoly p).comp (Polynomial.X ^ 2) - (gammaPoly p).comp (Polynomial.X - 1)) -
              ((gammaPoly p).comp (Polynomial.X ^ 3) - (gammaPoly p).comp (-1)) +
              ((gammaPoly p).comp (Polynomial.X ^ 4) -
                (gammaPoly p).comp ((1 - Polynomial.X) - 1)) -
              ((gammaPoly p).comp (Polynomial.X ^ 5) -
                (gammaPoly p).comp (1 - Polynomial.X)) +
              truncLogPoly p + (truncLogPoly p).comp (1 - Polynomial.X) := by
        rw [hrange6, hg1, hgm1]
        simp only [Polynomial.C_sub, Polynomial.C_neg, map_one]
        linear_combination hfeq1 + hfeq2
      rw [hcomb]
      exact dvd_add
        (dvd_add
          (_root_.dvd_sub (dvd_add (_root_.dvd_sub hd2 hd3) hd4) hd5)
          hPhi_L)
        hPhi_L1m
    -- Evaluate `X^{p-1} + (1 - X)^{p-1} - 1 mod Phi`
    have hp_mod6 : p % 6 = 1 ∨ p % 6 = 5 := by
      rcases hp_prime.odd_of_ne_two hp2 with ⟨m, hm⟩
      have hnot3 : p % 3 ≠ 0 := by
        intro h3
        rcases hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
      omega
    set q := p / 6
    have hd_1mX_p1 :
        Phi ∣ ((1 - (Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) -
          (-Polynomial.X ^ 2) ^ (p - 1)) :=
      dvd_trans ⟨1, by unfold Phi; ring⟩ (sub_dvd_pow_sub_pow _ _ (p - 1))
    have hpow_eval :
        Phi ∣ (((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) +
          (1 - Polynomial.X) ^ (p - 1) - 1) -
          Polynomial.C (if p % 3 = 1 then (1 : ZMod p) else -2)) := by
      rcases hp_mod6 with h1 | h5
      · have hp3_1 : p % 3 = 1 := by omega
        have hp1_eq : p - 1 = 6 * q := by omega
        rw [ite_eq_left hp3_1]
        have hd_a : Phi ∣ ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1) := by
          rw [hp1_eq, pow_mul, ← one_pow q]
          exact dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ q)
        have hd_b : Phi ∣ ((-(Polynomial.X : Polynomial (ZMod p)) ^ 2) ^ (p - 1) - 1) := by
          have hneg_even : (-(Polynomial.X : Polynomial (ZMod p)) ^ 2) ^ (6 * q) =
              (Polynomial.X ^ 6) ^ (2 * q) := by
            have h : (-(Polynomial.X : Polynomial (ZMod p)) ^ 2) = (-1) * Polynomial.X ^ 2 := by
              ring
            have hev : Even (6 * q) := ⟨3 * q, by ring⟩
            rw [h, mul_pow, hev.neg_one_pow, one_mul, ← pow_mul, ← pow_mul]
            congr 1
            ring
          rw [hp1_eq, hneg_even, ← one_pow (2 * q)]
          exact dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ (2 * q))
        have hrew :
            ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) + (1 - Polynomial.X) ^ (p - 1) - 1) -
              Polynomial.C 1 =
            (Polynomial.X ^ (p - 1) - 1) +
              ((1 - Polynomial.X) ^ (p - 1) - (-Polynomial.X ^ 2) ^ (p - 1)) +
              ((-Polynomial.X ^ 2) ^ (p - 1) - 1) := by
          rw [map_one]
          ring
        rw [hrew]
        exact dvd_add (dvd_add hd_a hd_1mX_p1) hd_b
      · have hp3_ne1 : p % 3 ≠ 1 := by omega
        have hp1_eq : p - 1 = 6 * q + 4 := by omega
        rw [ite_eq_right hp3_ne1]
        have hd_a : Phi ∣ ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - (-Polynomial.X)) := by
          have hrew : (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - (-Polynomial.X) =
              Polynomial.X ^ 4 * ((Polynomial.X ^ 6) ^ q - 1 ^ q) +
                Polynomial.X * (Polynomial.X + 1) * Phi := by
            unfold Phi
            rw [hp1_eq, pow_add, pow_mul, one_pow]
            ring
          rw [hrew]
          exact dvd_add
            (dvd_mul_of_dvd_right (dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ q)) _)
            (dvd_mul_left Phi _)
        have hd_b :
            Phi ∣ ((-(Polynomial.X : Polynomial (ZMod p)) ^ 2) ^ (p - 1) - (Polynomial.X - 1)) := by
          have hneg_even : (-(Polynomial.X : Polynomial (ZMod p)) ^ 2) ^ (6 * q + 4) =
              Polynomial.X ^ 2 * (Polynomial.X ^ 6) ^ (2 * q + 1) := by
            have h : (-(Polynomial.X : Polynomial (ZMod p)) ^ 2) = (-1) * Polynomial.X ^ 2 := by
              ring
            have hev : Even (6 * q + 4) := ⟨3 * q + 2, by ring⟩
            rw [h, mul_pow, hev.neg_one_pow, one_mul, ← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            ring
          rw [hp1_eq, hneg_even]
          have hrew2 :
              Polynomial.X ^ 2 * ((Polynomial.X : Polynomial (ZMod p)) ^ 6) ^ (2 * q + 1) -
                (Polynomial.X - 1) =
              Polynomial.X ^ 2 * ((Polynomial.X ^ 6) ^ (2 * q + 1) - 1 ^ (2 * q + 1)) + Phi := by
            unfold Phi
            rw [one_pow]
            ring
          rw [hrew2]
          exact dvd_add
            (dvd_mul_of_dvd_right (dvd_trans hX6 (sub_dvd_pow_sub_pow _ _ (2 * q + 1))) _)
            dvd_rfl
        have hrew :
            ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) + (1 - Polynomial.X) ^ (p - 1) - 1) -
              Polynomial.C (-2 : ZMod p) =
            (Polynomial.X ^ (p - 1) - (-Polynomial.X)) +
              ((1 - Polynomial.X) ^ (p - 1) - (-Polynomial.X ^ 2) ^ (p - 1)) +
              ((-Polynomial.X ^ 2) ^ (p - 1) - (Polynomial.X - 1)) := by
          simp only [Polynomial.C_neg, Polynomial.C_ofNat]
          ring
        rw [hrew]
        exact dvd_add (dvd_add hd_a hd_1mX_p1) hd_b
    have hadd := dvd_add hS6_step1 hpow_eval
    simpa [sub_add_sub_cancel] using hadd
  -- 2. Expand `S6` into the divided-Bernoulli sum modulo `Phi`
  have hS6_lhs :
      Phi ∣
        (S6 - Polynomial.C (-(2 : ZMod p) *
          ∑ m ∈ Finset.range ((p - 5) / 6 + 1),
            bernoulliMod p (p - 6 * m - 3) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹))) := by
    have hS6_expand :
        S6 = -(∑ n ∈ Finset.Ico 2 p,
          Polynomial.C (bernoulliMod p (p - n) * ((n : ZMod p))⁻¹) *
            (∑ j ∈ Finset.range 6,
              Polynomial.C ((-1 : ZMod p) ^ j) * Polynomial.X ^ (n * j))) := by
      unfold S6
      conv_lhs =>
        arg 2
        ext j
        rw [gammaPoly_eq_neg_sum p, Polynomial.neg_comp, Polynomial.sum_comp, mul_neg]
      rw [Finset.sum_neg_distrib]
      congr 1
      trans ∑ j ∈ Finset.range 6,
        ∑ n ∈ Finset.Ico 2 p,
          Polynomial.C (bernoulliMod p (p - n) * ((n : ZMod p))⁻¹) *
            (Polynomial.C ((-1 : ZMod p) ^ j) * Polynomial.X ^ (n * j))
      · apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.X_comp, ← pow_mul, mul_comm j n]
        ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n _
        rw [← Finset.mul_sum]
    have hsum_eq :
        -(2 : ZMod p) *
          (∑ m ∈ Finset.range ((p - 5) / 6 + 1),
            bernoulliMod p (p - 6 * m - 3) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹)) =
        -(∑ n ∈ Finset.Ico 2 p,
            bernoulliMod p (p - n) * ((n : ZMod p))⁻¹ *
              (if n % 6 = 3 then (6 : ZMod p) else 0)) := by
      have h3_nz : (3 : ZMod p) ≠ 0 :=
        zmod_nat_ne_zero_of_lt_local (p := p) (k := 3) (by decide) (by omega)
      rw [neg_mul, neg_inj, ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 2 p)
        (fun n => n % 6 = 3)]
      have hnot0 :
          ∑ n ∈ (Finset.Ico 2 p).filter (fun n => ¬ (n % 6 = 3)),
            bernoulliMod p (p - n) * ((n : ZMod p))⁻¹ *
              (if n % 6 = 3 then (6 : ZMod p) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [Finset.mem_filter] at hn
        rw [ite_eq_right hn.2, mul_zero]
      rw [hnot0, add_zero, Finset.mul_sum]
      refine Finset.sum_bij'
        (fun m _ => 6 * m + 3)
        (fun n _ => n / 6)
        ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range, Nat.lt_succ_iff] at hm
        rw [Finset.mem_filter, Finset.mem_Ico]
        rcases hp_prime.odd_of_ne_two hp2 with ⟨k, hk⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Ico] at hn
        rw [Finset.mem_range, Nat.lt_succ_iff]
        rcases hp_prime.odd_of_ne_two hp2 with ⟨k, hk⟩
        omega
      · intro m _
        omega
      · intro n hn
        rw [Finset.mem_filter] at hn
        omega
      · intro m hm
        rw [Finset.mem_range, Nat.lt_succ_iff] at hm
        have hmod3 : (6 * m + 3) % 6 = 3 := by omega
        have hsub_m : p - (6 * m + 3) = p - 6 * m - 3 := by omega
        have h2m1_nz : (((2 * m + 1 : ℕ) : ZMod p)) ≠ 0 := by
          rcases hp_prime.odd_of_ne_two hp2 with ⟨k, hk⟩
          exact zmod_nat_ne_zero_of_lt_local (by omega) (by omega)
        have hcast_6m3 : (((6 * m + 3 : ℕ) : ZMod p)) =
            (3 : ZMod p) * (((2 * m + 1 : ℕ) : ZMod p)) := by
          push_cast
          ring
        have h6_3 : (6 : ZMod p) = 2 * 3 := by norm_num
        rw [ite_eq_left hmod3, hsub_m, hcast_6m3, mul_inv, h6_3]
        field_simp [h3_nz, h2m1_nz]
    rw [hS6_expand, hsum_eq, Polynomial.C_neg]
    have hrew :
        -(∑ n ∈ Finset.Ico 2 p,
            Polynomial.C (bernoulliMod p (p - n) * ((n : ZMod p))⁻¹) *
              (∑ j ∈ Finset.range 6,
                Polynomial.C ((-1 : ZMod p) ^ j) * Polynomial.X ^ (n * j))) -
          -Polynomial.C (∑ n ∈ Finset.Ico 2 p,
              bernoulliMod p (p - n) * ((n : ZMod p))⁻¹ *
                (if n % 6 = 3 then (6 : ZMod p) else 0)) =
        -(∑ n ∈ Finset.Ico 2 p,
            Polynomial.C (bernoulliMod p (p - n) * ((n : ZMod p))⁻¹) *
              ((∑ j ∈ Finset.range 6,
                  Polynomial.C ((-1 : ZMod p) ^ j) * Polynomial.X ^ (n * j)) -
                if n % 6 = 3 then Polynomial.C (6 : ZMod p) else 0)) := by
      rw [map_sum, neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp only [Polynomial.C_mul, map_zero, mul_zero, mul_sub, sub_zero] <;>
        ring
    rw [hrew]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro n _
    exact dvd_mul_of_dvd_right (phi6_dvd_alternating_sixth_sum p n) _
  -- 3. Combine via `eq_zero_of_X_sq_add_dvd_C`
  have hPhi_diff :
      Phi ∣ Polynomial.C
        (-(2 : ZMod p) *
            (∑ m ∈ Finset.range ((p - 5) / 6 + 1),
              bernoulliMod p (p - 6 * m - 3) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹)) -
          if p % 3 = 1 then (1 : ZMod p) else -2) := by
    have h := _root_.dvd_sub hS6_rhs hS6_lhs
    have hrew :
        (S6 - Polynomial.C (if p % 3 = 1 then (1 : ZMod p) else -2)) -
          (S6 - Polynomial.C (-(2 : ZMod p) *
            ∑ m ∈ Finset.range ((p - 5) / 6 + 1),
              bernoulliMod p (p - 6 * m - 3) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹))) =
        Polynomial.C
          (-(2 : ZMod p) *
              (∑ m ∈ Finset.range ((p - 5) / 6 + 1),
                bernoulliMod p (p - 6 * m - 3) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹)) -
            if p % 3 = 1 then (1 : ZMod p) else -2) := by
      rw [Polynomial.C_sub]
      ring
    rwa [hrew] at h
  have hPhi_form :
      Phi = Polynomial.X ^ 2 + Polynomial.C (-1 : ZMod p) * Polynomial.X + Polynomial.C 1 := by
    unfold Phi
    simp
    ring
  rw [hPhi_form] at hPhi_diff
  have hzero := eq_zero_of_X_sq_add_dvd_C (-1 : ZMod p) 1 _ hPhi_diff
  have h2_nz : (2 : ZMod p) ≠ 0 :=
    zmod_nat_ne_zero_of_lt_local (p := p) (k := 2) (by decide) (by omega)
  apply mul_left_cancel₀ (neg_ne_zero.mpr h2_nz)
  have h1 : -(2 : ZMod p) *
      (∑ m ∈ Finset.range ((p - 5) / 6 + 1),
        bernoulliMod p (p - 6 * m - 3) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹)) =
      if p % 3 = 1 then (1 : ZMod p) else -2 := sub_eq_zero.mp hzero
  rw [h1]
  split_ifs
  · field_simp [h2_nz]
  · ring

/-! ### 6. Corollary 8 — Eighth-Root Divided-Bernoulli Sum (`p > 3`) -/

/-- Exact polynomial congruence in `ℤ[X]` modulo `X^2 + 1` for odd powers `n = 2m + 1`:
`(1 - X)^{2m + 1} + (1 + X)^{2m + 1} ≡ (-1)^{((2m + 1)^2 - 1)/8} * 2^{m + 1} (mod X^2 + 1)`. -/
theorem phi4_int_dvd_odd_binomial_sum :
    ∀ m : ℕ,
      ((Polynomial.X : Polynomial ℤ) ^ 2 + 1) ∣
        ((1 - Polynomial.X) ^ (2 * m + 1) + (1 + Polynomial.X) ^ (2 * m + 1) -
          Polynomial.C ((-1 : ℤ) ^ (((2 * m + 1) ^ 2 - 1) / 8) * (2 : ℤ) ^ (m + 1))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp only [mul_zero, zero_add, pow_one]
      exact ⟨0, by simp; ring⟩
    · have hexp : ((2 * 1 + 1) ^ 2 - 1) / 8 = 1 := by decide
      rw [hexp]
      exact ⟨6, by simp; ring⟩
    · have hprev := ih k (by omega)
      have hexp_step :
          (((2 * (k + 2) + 1) ^ 2 - 1) / 8) =
            (((2 * k + 1) ^ 2 - 1) / 8) + (2 * k + 2) + 1 := by
        have hsq1 : (2 * (k + 2) + 1) ^ 2 = (2 * k + 1) ^ 2 + 8 * (2 * k + 3) := by ring
        have hpos1 : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow 2 (2 * k + 1) (by omega)
        have hnum : (2 * (k + 2) + 1) ^ 2 - 1 = ((2 * k + 1) ^ 2 - 1) + 8 * (2 * k + 3) := by
          omega
        rw [hnum, Nat.add_mul_div_left _ _ (by decide)]
        omega
      have hsign_step :
          (-1 : ℤ) ^ (((2 * (k + 2) + 1) ^ 2 - 1) / 8) * (2 : ℤ) ^ (k + 2 + 1) =
            (-4 : ℤ) * ((-1 : ℤ) ^ (((2 * k + 1) ^ 2 - 1) / 8) * (2 : ℤ) ^ (k + 1)) := by
        rw [hexp_step, pow_add, pow_add, show 2 * k + 2 = 2 * (k + 1) by ring,
          (even_two_mul (k + 1)).neg_one_pow, mul_one, pow_one]
        have h2 : (2 : ℤ) ^ (k + 2 + 1) = 4 * (2 : ℤ) ^ (k + 1) := by
          rw [show k + 2 + 1 = (k + 1) + 2 by omega, pow_add]
          ring
        rw [h2]
        ring
      have hpow4_minus :
          ((Polynomial.X : Polynomial ℤ) ^ 2 + 1) ∣ ((1 - Polynomial.X) ^ 4 - (-4)) :=
        ⟨Polynomial.X ^ 2 - 4 * Polynomial.X + 5, by ring⟩
      have hpow4_plus :
          ((Polynomial.X : Polynomial ℤ) ^ 2 + 1) ∣ ((1 + Polynomial.X) ^ 4 - (-4)) :=
        ⟨Polynomial.X ^ 2 + 4 * Polynomial.X + 5, by ring⟩
      have hrew :
          (1 - (Polynomial.X : Polynomial ℤ)) ^ (2 * (k + 2) + 1) +
              (1 + Polynomial.X) ^ (2 * (k + 2) + 1) -
            Polynomial.C ((-1 : ℤ) ^ (((2 * (k + 2) + 1) ^ 2 - 1) / 8) * (2 : ℤ) ^ (k + 2 + 1)) =
          (1 - Polynomial.X) ^ (2 * k + 1) * ((1 - Polynomial.X) ^ 4 - (-4)) +
            (1 + Polynomial.X) ^ (2 * k + 1) * ((1 + Polynomial.X) ^ 4 - (-4)) +
            Polynomial.C (-4 : ℤ) *
              ((1 - Polynomial.X) ^ (2 * k + 1) + (1 + Polynomial.X) ^ (2 * k + 1) -
                Polynomial.C ((-1 : ℤ) ^ (((2 * k + 1) ^ 2 - 1) / 8) * (2 : ℤ) ^ (k + 1))) := by
        rw [hsign_step, show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by omega, pow_add, pow_add,
          Polynomial.C_mul]
        simp only [Polynomial.C_neg, Polynomial.C_ofNat]
        ring
      rw [hrew]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_right hpow4_minus _) (dvd_mul_of_dvd_right hpow4_plus _))
        (dvd_mul_of_dvd_right hprev _)

/-- Self-contained proof of the supplementary quadratic character congruence
`2^{(p - 1)/2} = (-1)^{(p^2 - 1)/8}` in `ZMod p` AND the polynomial congruence
`(X^2 + 1) ∣ (£_1(X) + £_1(-X) + C (q_p(2)))` in `(ZMod p)[X]` for every odd prime `p`! -/
theorem two_pow_half_and_phi4_dvd_truncLogPoly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ ((p ^ 2 - 1) / 8) ∧
      ((Polynomial.X : Polynomial (ZMod p)) ^ 2 + 1) ∣
        (truncLogPoly p + (truncLogPoly p).comp (-Polynomial.X) +
          Polynomial.C (fermatQuotientTwo p : ZMod p)) := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have hp_half : 2 * ((p - 1) / 2) + 1 = p := by
    rcases hodd_p with ⟨m, hm⟩
    omega
  set Phi4Z : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hPhi4Z_form :
      Phi4Z = Polynomial.X ^ 2 + Polynomial.C (0 : ℤ) * Polynomial.X + Polynomial.C 1 := by
    unfold Phi4Z; simp
  have hgran_pos := one_sub_X_pow_sub_one_sub_X_pow_eq hp2
  have hgran_neg := congrArg (fun f : Polynomial ℤ => f.comp (-Polynomial.X)) hgran_pos
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp] at hgran_neg
  have hneg_p : (-(Polynomial.X : Polynomial ℤ)) ^ p = -Polynomial.X ^ p := by
    have h1 : (-(Polynomial.X : Polynomial ℤ)) = (-1 : Polynomial ℤ) * Polynomial.X := by ring
    rw [h1, mul_pow, hodd_p.neg_one_pow, neg_one_mul]
  have h1pX : (1 - -(Polynomial.X : Polynomial ℤ)) = 1 + Polynomial.X := by ring
  rw [hneg_p, h1pX] at hgran_neg
  have hsum_gran :
      Polynomial.C (p : ℤ) *
        (granvilleQuotPoly p + (granvilleQuotPoly p).comp (-Polynomial.X) +
          Polynomial.C (fermatQuotientTwo p)) =
      2 + Polynomial.C ((p : ℤ) * fermatQuotientTwo p) -
        ((1 - Polynomial.X) ^ p + (1 + Polynomial.X) ^ p) := by
    rw [Polynomial.C_mul]
    linear_combination -hgran_pos - hgran_neg
  set eps : ℤ := (-1 : ℤ) ^ ((p ^ 2 - 1) / 8)
  set M : ℤ := (2 : ℤ) ^ ((p - 1) / 2) - eps
  have heps_sq : eps ^ 2 = 1 := by
    unfold eps
    rw [← pow_mul, mul_comm]
    exact (even_two_mul ((p ^ 2 - 1) / 8)).neg_one_pow
  have hM_sq :
      2 + ((p : ℤ) * fermatQuotientTwo p) - eps * (2 : ℤ) ^ (((p - 1) / 2) + 1) = M ^ 2 := by
    rw [prime_mul_fermatQuotientTwo hp2]
    unfold M
    have h2_sq : ((2 : ℤ) ^ ((p - 1) / 2)) ^ 2 = (2 : ℤ) ^ (p - 1) := by
      rw [← pow_mul, mul_comm]
      congr 1
      omega
    have h2_s : (2 : ℤ) ^ (((p - 1) / 2) + 1) = 2 * (2 : ℤ) ^ ((p - 1) / 2) := by
      rw [_root_.pow_succ']
    calc 2 + ((2 : ℤ) ^ (p - 1) - 1) - eps * (2 : ℤ) ^ (((p - 1) / 2) + 1)
      _ = ((2 : ℤ) ^ ((p - 1) / 2)) ^ 2 - 2 * eps * (2 : ℤ) ^ ((p - 1) / 2) + eps ^ 2 := by
        rw [h2_sq, h2_s, heps_sq]
        ring
      _ = ((2 : ℤ) ^ ((p - 1) / 2) - eps) ^ 2 := by ring
  have hodd_p_binom := phi4_int_dvd_odd_binomial_sum ((p - 1) / 2)
  rw [hp_half] at hodd_p_binom
  set P_int : Polynomial ℤ :=
    granvilleQuotPoly p + (granvilleQuotPoly p).comp (-Polynomial.X) +
      Polynomial.C (fermatQuotientTwo p)
  have hPhi_pP_M2 : Phi4Z ∣ (Polynomial.C (p : ℤ) * P_int - Polynomial.C (M ^ 2)) := by
    have hrew :
        Polynomial.C (p : ℤ) * P_int - Polynomial.C (M ^ 2) =
          -(((1 - Polynomial.X) ^ p + (1 + Polynomial.X) ^ p) -
            Polynomial.C (eps * (2 : ℤ) ^ (((p - 1) / 2) + 1))) := by
      unfold P_int
      rw [hsum_gran, ← hM_sq]
      simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_ofNat]
      ring
    rw [hrew]
    exact dvd_neg.mpr hodd_p_binom
  -- Map mod `p` to deduce `(M : ZMod p) = 0`!
  rcases hPhi_pP_M2 with ⟨Q0, hQ0⟩
  have hmap0 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hQ0
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
    Int.cast_natCast, ZMod.natCast_self, map_zero, zero_mul, zero_sub, ← Polynomial.C_neg] at hmap0
  have hPhi_map_form :
      Polynomial.map (Int.castRingHom (ZMod p)) Phi4Z =
        (Polynomial.X : Polynomial (ZMod p)) ^ 2 +
          Polynomial.C (0 : ZMod p) * Polynomial.X + Polynomial.C 1 := by
    unfold Phi4Z; simp
  have hdvd_C_mod :
      ((Polynomial.X : Polynomial (ZMod p)) ^ 2 +
          Polynomial.C (0 : ZMod p) * Polynomial.X + Polynomial.C 1) ∣
        Polynomial.C (-((M ^ 2 : ℤ) : ZMod p)) :=
    ⟨Polynomial.map (Int.castRingHom (ZMod p)) Q0, by rw [← hPhi_map_form, hmap0]⟩
  have hM2_mod0 : -((M ^ 2 : ℤ) : ZMod p) = 0 :=
    eq_zero_of_X_sq_add_dvd_C 0 1 _ hdvd_C_mod
  have hM_mod0 : (M : ZMod p) = 0 := by
    have hsq0 : (M : ZMod p) ^ 2 = 0 := by
      have h1 : ((M ^ 2 : ℤ) : ZMod p) = 0 := neg_eq_zero.mp hM2_mod0
      simpa using h1
    exact sq_eq_zero_iff.mp hsq0
  have hquad_char : (2 : ZMod p) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ ((p ^ 2 - 1) / 8) := by
    unfold M eps at hM_mod0
    push_cast at hM_mod0
    exact sub_eq_zero.mp hM_mod0
  -- Since `p ∣ M`, write `M = p * k`, cancel `p` via `dvd_of_X_sq_add_dvd_prime_mul`, and map mod `p`!
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd M p).mp hM_mod0
  have hPhi_p_factor :
      Phi4Z ∣ (Polynomial.C (p : ℤ) * (P_int - Polynomial.C ((p : ℤ) * k ^ 2))) := by
    refine ⟨Q0, ?_⟩
    have hM2_pk : Polynomial.C (M ^ 2) =
        Polynomial.C (p : ℤ) * Polynomial.C ((p : ℤ) * k ^ 2) := by
      rw [← Polynomial.C_mul, hk]
      congr 1
      ring
    rw [mul_sub, ← hM2_pk, hQ0]
  rw [hPhi4Z_form] at hPhi_p_factor
  have hPhi_dvd_P := dvd_of_X_sq_add_dvd_prime_mul 0 1 _ hPhi_p_factor
  rw [← hPhi4Z_form] at hPhi_dvd_P
  rcases hPhi_dvd_P with ⟨R, hR⟩
  have hmapR := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hR
  unfold P_int Phi4Z at hmapR
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, map_zero, sub_zero] at hmapR
  have hcomp_map :
      Polynomial.map (Int.castRingHom (ZMod p))
        ((granvilleQuotPoly p).comp (-Polynomial.X)) =
      (truncLogPoly p).comp (-Polynomial.X) := by
    rw [← map_granvilleQuotPoly_eq_truncLogPoly p, Polynomial.map_comp]
    simp
  rw [map_granvilleQuotPoly_eq_truncLogPoly p, hcomp_map] at hmapR
  exact ⟨hquad_char, ⟨Polynomial.map (Int.castRingHom (ZMod p)) R, hmapR⟩⟩

/-- **Avitabile–Mattarei Corollary 8 — Eighth-Root Divided-Bernoulli Congruence** (`AH.tex`
Corollary 8): for every prime `p > 3`, in `ZMod p`,
`-∑_{n=3}^{p-2} (B_{p - n} / n) * (-1)^{(n^2 - 1)/8} * 2^{(n + 1)/2}`
`= q_p(2) + 2 w_p + 3 * (1 - (-1)^{(p - 1)/2}) / 2`. -/
theorem eighth_root_bernoulli_sum {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    -(∑ n ∈ Finset.Ico 3 (p - 1),
        bernoulliMod p (p - n) * ((n : ZMod p))⁻¹ *
          (-1 : ZMod p) ^ ((n ^ 2 - 1) / 8) * (2 : ZMod p) ^ ((n + 1) / 2)) =
      (fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) +
        3 * (1 - (-1 : ZMod p) ^ ((p - 1) / 2)) * ((2 : ZMod p))⁻¹ := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have hp5 : 5 ≤ p := by
    rcases hodd_p with ⟨m, hm⟩
    omega
  have heven_p1 : Even (p - 1) := by
    rcases hodd_p with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have h2_nz : (2 : ZMod p) ≠ 0 :=
    zmod_nat_ne_zero_of_lt_local (p := p) (k := 2) (by decide) (by omega)
  set Phi4 : Polynomial (ZMod p) := Polynomial.X ^ 2 + 1
  set eps4 : ZMod p := (-1 : ZMod p) ^ ((p - 1) / 2)
  rcases two_pow_half_and_phi4_dvd_truncLogPoly hp2 with ⟨hquad2, hPhi4_L⟩
  -- 1. Evaluate `X^{p-1} mod Phi4` and `(1 - X)^{p-1} + (1 + X)^{p-1} mod Phi4`
  have hXp1_mod : Phi4 ∣ ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - Polynomial.C eps4) := by
    have hp1_half : 2 * ((p - 1) / 2) = p - 1 := by
      rcases heven_p1 with ⟨m, hm⟩
      omega
    have hX2 : Phi4 ∣ ((Polynomial.X : Polynomial (ZMod p)) ^ 2 - Polynomial.C (-1 : ZMod p)) :=
      ⟨1, by unfold Phi4; simp⟩
    have hd := dvd_trans hX2 (sub_dvd_pow_sub_pow _ _ ((p - 1) / 2))
    rwa [← pow_mul, hp1_half, ← Polynomial.C_pow] at hd
  have h1pmX_p1 :
      Phi4 ∣
        (((1 - (Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) + (1 + Polynomial.X) ^ (p - 1)) -
          Polynomial.C (1 + eps4)) := by
    set m := (p - 1) / 2
    have hm2 : 2 * m = p - 1 := by
      rcases heven_p1 with ⟨a, ha⟩
      omega
    have hd_m :
        Phi4 ∣ ((1 - (Polynomial.X : Polynomial (ZMod p))) ^ (2 * m) - (-2 * Polynomial.X) ^ m) := by
      rw [pow_mul]
      have h1 : Phi4 ∣ ((1 - (Polynomial.X : Polynomial (ZMod p))) ^ 2 - (-2 * Polynomial.X)) :=
        ⟨1, by unfold Phi4; ring⟩
      exact dvd_trans h1 (sub_dvd_pow_sub_pow _ _ m)
    have hd_p :
        Phi4 ∣ ((1 + (Polynomial.X : Polynomial (ZMod p))) ^ (2 * m) - (2 * Polynomial.X) ^ m) := by
      rw [pow_mul]
      have h1 : Phi4 ∣ ((1 + (Polynomial.X : Polynomial (ZMod p))) ^ 2 - (2 * Polynomial.X)) :=
        ⟨1, by unfold Phi4; ring⟩
      exact dvd_trans h1 (sub_dvd_pow_sub_pow _ _ m)
    have hmid :
        (-2 * (Polynomial.X : Polynomial (ZMod p))) ^ m + (2 * Polynomial.X) ^ m =
          Polynomial.C ((2 : ZMod p) ^ m * ((-1 : ZMod p) ^ m + 1)) * Polynomial.X ^ m := by
      have ha : (-2 * (Polynomial.X : Polynomial (ZMod p))) =
          Polynomial.C (-1 : ZMod p) * Polynomial.C (2 : ZMod p) * Polynomial.X := by
        simp only [Polynomial.C_neg, map_one, Polynomial.C_ofNat]
        ring
      have hb : (2 * (Polynomial.X : Polynomial (ZMod p))) =
          Polynomial.C (2 : ZMod p) * Polynomial.X := by
        simp only [Polynomial.C_ofNat]
      rw [ha, hb, mul_pow, mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
      simp only [Polynomial.C_mul, Polynomial.C_add, map_one]
      ring
    have hd_tail :
        Phi4 ∣
          (Polynomial.C ((2 : ZMod p) ^ m * ((-1 : ZMod p) ^ m + 1)) * Polynomial.X ^ m -
            Polynomial.C (1 + eps4)) := by
      rcases Nat.even_or_odd m with ⟨q, hq⟩ | hodd_m
      · have hm_eq : m = 2 * q := by omega
        have heps4_1 : eps4 = 1 := by
          unfold eps4
          change (-1 : ZMod p) ^ m = 1
          exact Even.neg_one_pow ⟨q, hq⟩
        have hm1_1 : (-1 : ZMod p) ^ m = 1 := heps4_1
        have hX2q :
            Phi4 ∣ ((Polynomial.X : Polynomial (ZMod p)) ^ (2 * q) - Polynomial.C ((-1 : ZMod p) ^ q)) := by
          have hX2 : Phi4 ∣ ((Polynomial.X : Polynomial (ZMod p)) ^ 2 - Polynomial.C (-1 : ZMod p)) :=
            ⟨1, by unfold Phi4; simp⟩
          have hd := dvd_trans hX2 (sub_dvd_pow_sub_pow _ _ q)
          rwa [← pow_mul, ← Polynomial.C_pow] at hd
        have hq_quad : (-1 : ZMod p) ^ q = (2 : ZMod p) ^ m := by
          rw [hquad2]
          have hp_4q1 : p = 4 * q + 1 := by omega
          have hexp8 : (p ^ 2 - 1) / 8 = 2 * q ^ 2 + q := by
            rw [hp_4q1]
            have hnum : (4 * q + 1) ^ 2 - 1 = 8 * (2 * q ^ 2 + q) := by
              have : (4 * q + 1) ^ 2 = 16 * q ^ 2 + 8 * q + 1 := by ring
              omega
            rw [hnum, Nat.mul_div_right _ (by decide)]
          rw [hexp8, pow_add, (even_two_mul (q ^ 2)).neg_one_pow, one_mul]
        have hc_match :
            (2 : ZMod p) ^ m * ((-1 : ZMod p) ^ m + 1) * (-1 : ZMod p) ^ q = 1 + eps4 := by
          rw [hm1_1, heps4_1, hq_quad]
          have h2m_sq : (2 : ZMod p) ^ m * (2 : ZMod p) ^ m = (2 : ZMod p) ^ (p - 1) := by
            rw [← pow_add, ← two_mul, hm2]
          calc (2 : ZMod p) ^ m * (1 + 1) * (2 : ZMod p) ^ m
            _ = (1 + 1) * ((2 : ZMod p) ^ m * (2 : ZMod p) ^ m) := by ring
            _ = (1 + 1) * 1 := by rw [h2m_sq, ZMod.pow_card_sub_one_eq_one h2_nz]
            _ = 1 + 1 := by ring
        have hC_rhs :
            Polynomial.C ((2 : ZMod p) ^ m * ((-1 : ZMod p) ^ m + 1) * (-1 : ZMod p) ^ q) =
              Polynomial.C ((2 : ZMod p) ^ m * ((-1 : ZMod p) ^ m + 1)) *
                Polynomial.C ((-1 : ZMod p) ^ q) :=
          Polynomial.C_mul
        rw [← hc_match, hC_rhs, ← mul_sub, hm_eq]
        exact dvd_mul_of_dvd_right hX2q _
      · have heps4_m1 : eps4 = -1 := hodd_m.neg_one_pow
        have hm1_m1 : (-1 : ZMod p) ^ m = -1 := heps4_m1
        rw [hm1_m1, heps4_m1, neg_add_cancel, mul_zero, map_zero, zero_mul,
          add_neg_cancel, map_zero, sub_self]
        exact dvd_zero _
    rw [← hm2]
    have hcomb :
        ((1 - (Polynomial.X : Polynomial (ZMod p))) ^ (2 * m) + (1 + Polynomial.X) ^ (2 * m)) -
          Polynomial.C (1 + eps4) =
        ((1 - Polynomial.X) ^ (2 * m) - (-2 * Polynomial.X) ^ m) +
          ((1 + Polynomial.X) ^ (2 * m) - (2 * Polynomial.X) ^ m) +
          (((-2 * Polynomial.X) ^ m + (2 * Polynomial.X) ^ m) - Polynomial.C (1 + eps4)) := by
      ring
    rw [hcomb, hmid]
    exact dvd_add (dvd_add hd_m hd_p) hd_tail
  -- 2. Sum `gammaPoly_symm_functional_eq` at `X` and `-X`
  have hsym_pos := gammaPoly_symm_functional_eq hp2
  have hsym_neg := congrArg (fun f => f.comp (-(Polynomial.X : Polynomial (ZMod p)))) hsym_pos
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.comp_assoc,
    Polynomial.neg_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp, Polynomial.one_comp] at hsym_neg
  have h1pX : (1 - -(Polynomial.X : Polynomial (ZMod p))) = 1 + Polynomial.X := by ring
  have hneg_p1 : (-(Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) = Polynomial.X ^ (p - 1) := by
    have h1 : (-(Polynomial.X : Polynomial (ZMod p))) =
        (-1 : Polynomial (ZMod p)) * Polynomial.X := by ring
    rw [h1, mul_pow, heven_p1.neg_one_pow, one_mul]
  rw [h1pX, hneg_p1] at hsym_neg
  have hpar := gammaPoly_add_comp_neg_X hp2
  have hsum_sym :
      ((gammaPoly p).comp (1 - Polynomial.X) + (gammaPoly p).comp (1 + Polynomial.X)) =
        -(truncLogPoly p + (truncLogPoly p).comp (-Polynomial.X)) -
          Polynomial.X ^ (p - 1) -
          ((1 - Polynomial.X) ^ (p - 1) + (1 + Polynomial.X) ^ (p - 1)) +
          2 * Polynomial.C (wilsonQuotient p : ZMod p) + 2 := by
    linear_combination hsym_pos + hsym_neg - hpar
  -- 3. Expand `(gammaPoly p).comp (1 - X) + (gammaPoly p).comp (1 + X)` modulo `Phi4`
  set S8 : ZMod p :=
    -(∑ n ∈ Finset.Ico 3 (p - 1),
        bernoulliMod p (p - n) * ((n : ZMod p))⁻¹ *
          (-1 : ZMod p) ^ ((n ^ 2 - 1) / 8) * (2 : ZMod p) ^ ((n + 1) / 2))
  have hgamma_1pmX :
      Phi4 ∣
        (((gammaPoly p).comp (1 - Polynomial.X) + (gammaPoly p).comp (1 + Polynomial.X)) -
          Polynomial.C (S8 - ((2 : ZMod p))⁻¹ * (1 + eps4))) := by
    have hexpand :
        (gammaPoly p).comp (1 - Polynomial.X) + (gammaPoly p).comp (1 + Polynomial.X) =
          -(∑ n ∈ Finset.Ico 2 p,
              Polynomial.C (bernoulliMod p (p - n) * ((n : ZMod p))⁻¹) *
                ((1 - Polynomial.X) ^ n + (1 + Polynomial.X) ^ n)) := by
      rw [gammaPoly_eq_neg_sum p, Polynomial.neg_comp, Polynomial.neg_comp,
        Polynomial.sum_comp, Polynomial.sum_comp]
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [hexpand]
    have hsplit_Ico : Finset.Ico 2 p = insert 2 (insert (p - 1) (Finset.Ico 3 (p - 1))) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have h2_not : (2 : ℕ) ∉ insert (p - 1) (Finset.Ico 3 (p - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hp1_not : p - 1 ∉ Finset.Ico 3 (p - 1) := by simp
    rw [hsplit_Ico, Finset.sum_insert h2_not, Finset.sum_insert hp1_not]
    have hodd_p2 : Odd (p - 2) := by
      rcases hodd_p with ⟨a, ha⟩
      exact ⟨a - 1, by omega⟩
    rw [bernoulliMod_eq_zero_of_odd hodd_p2 (by omega), zero_mul, map_zero, zero_mul, zero_add]
    have hp_sub : p - (p - 1) = 1 := by omega
    have hp1_cast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have h0 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        have hcast_eq : (((p - 1) + 1 : ℕ) : ZMod p) = (p : ZMod p) :=
          congrArg Nat.cast (show (p - 1) + 1 = p by omega)
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hcast_eq
        exact hcast_eq
      exact eq_neg_of_add_eq_zero_left h0
    have htop_c : bernoulliMod p (p - (p - 1)) * (((p - 1 : ℕ) : ZMod p))⁻¹ = ((2 : ZMod p))⁻¹ := by
      rw [hp_sub, bernoulliMod_one (by omega), hp1_cast, inv_neg_one]
      ring
    rw [htop_c]
    have hmid_dvd :
        Phi4 ∣
          ((∑ n ∈ Finset.Ico 3 (p - 1),
              Polynomial.C (bernoulliMod p (p - n) * ((n : ZMod p))⁻¹) *
                ((1 - Polynomial.X) ^ n + (1 + Polynomial.X) ^ n)) -
            Polynomial.C (-S8)) := by
      unfold S8
      rw [neg_neg, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro n hn
      rw [Finset.mem_Ico] at hn
      rcases Nat.even_or_odd n with heven_n | ⟨m, rfl⟩
      · have hodd_pn : Odd (p - n) := by
          rcases hodd_p with ⟨a, ha⟩
          rcases heven_n with ⟨b, hb⟩
          exact ⟨a - b, by omega⟩
        rw [bernoulliMod_eq_zero_of_odd hodd_pn (by omega)]
        simp
      · have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have hC_split :
            Polynomial.C
              (bernoulliMod p (p - (2 * m + 1)) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹) *
                (-1 : ZMod p) ^ (((2 * m + 1) ^ 2 - 1) / 8) * (2 : ZMod p) ^ (m + 1)) =
            Polynomial.C (bernoulliMod p (p - (2 * m + 1)) * ((((2 * m + 1 : ℕ) : ZMod p))⁻¹)) *
              Polynomial.C ((-1 : ZMod p) ^ (((2 * m + 1) ^ 2 - 1) / 8) * (2 : ZMod p) ^ (m + 1)) := by
          rw [← Polynomial.C_mul]
          congr 1
          ring
        rw [hdiv2, hC_split, ← mul_sub]
        apply dvd_mul_of_dvd_right
        rcases phi4_int_dvd_odd_binomial_sum m with ⟨Q_m, hQ_m⟩
        have hmap_m := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hQ_m
        refine ⟨Polynomial.map (Int.castRingHom (ZMod p)) Q_m, ?_⟩
        unfold Phi4
        simpa [Polynomial.C_ofNat] using hmap_m
    have hcomb :
        -(Polynomial.C (((2 : ZMod p))⁻¹) * ((1 - Polynomial.X) ^ (p - 1) + (1 + Polynomial.X) ^ (p - 1)) +
            ∑ x ∈ Finset.Ico 3 (p - 1),
              Polynomial.C (bernoulliMod p (p - x) * ((x : ZMod p))⁻¹) *
                ((1 - Polynomial.X) ^ x + (1 + Polynomial.X) ^ x)) -
          Polynomial.C (S8 - ((2 : ZMod p))⁻¹ * (1 + eps4)) =
        -(Polynomial.C (((2 : ZMod p))⁻¹) *
            (((1 - Polynomial.X) ^ (p - 1) + (1 + Polynomial.X) ^ (p - 1)) -
              Polynomial.C (1 + eps4)) +
          ((∑ x ∈ Finset.Ico 3 (p - 1),
              Polynomial.C (bernoulliMod p (p - x) * ((x : ZMod p))⁻¹) *
                ((1 - Polynomial.X) ^ x + (1 + Polynomial.X) ^ x)) -
            Polynomial.C (-S8))) := by
      simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg]
      ring
    rw [hcomb]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right h1pmX_p1 _) hmid_dvd)
  -- 4. Combine LHS and RHS modulo `Phi4` and extract constant equality
  have hRHS_dvd :
      Phi4 ∣
        (((gammaPoly p).comp (1 - Polynomial.X) + (gammaPoly p).comp (1 + Polynomial.X)) -
          Polynomial.C
            ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4)) := by
    rw [hsum_sym]
    have hcomb :
        (-(truncLogPoly p + (truncLogPoly p).comp (-Polynomial.X)) -
            Polynomial.X ^ (p - 1) -
            ((1 - Polynomial.X) ^ (p - 1) + (1 + Polynomial.X) ^ (p - 1)) +
            2 * Polynomial.C (wilsonQuotient p : ZMod p) + 2) -
          Polynomial.C
            ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4) =
        -(truncLogPoly p + (truncLogPoly p).comp (-Polynomial.X) +
            Polynomial.C (fermatQuotientTwo p : ZMod p)) -
          (Polynomial.X ^ (p - 1) - Polynomial.C eps4) -
          (((1 - Polynomial.X) ^ (p - 1) + (1 + Polynomial.X) ^ (p - 1)) -
            Polynomial.C (1 + eps4)) := by
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
        Polynomial.C_ofNat, map_one]
      ring
    rw [hcomb]
    exact _root_.dvd_sub (_root_.dvd_sub (dvd_neg.mpr hPhi4_L) hXp1_mod) h1pmX_p1
  have hC_dvd :
      Phi4 ∣ Polynomial.C
        ((S8 - ((2 : ZMod p))⁻¹ * (1 + eps4)) -
          ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4)) := by
    have h := _root_.dvd_sub hRHS_dvd hgamma_1pmX
    have hrew :
        (((gammaPoly p).comp (1 - Polynomial.X) + (gammaPoly p).comp (1 + Polynomial.X)) -
            Polynomial.C
              ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4)) -
          (((gammaPoly p).comp (1 - Polynomial.X) + (gammaPoly p).comp (1 + Polynomial.X)) -
            Polynomial.C (S8 - ((2 : ZMod p))⁻¹ * (1 + eps4))) =
        Polynomial.C
          ((S8 - ((2 : ZMod p))⁻¹ * (1 + eps4)) -
            ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4)) := by
      calc (((gammaPoly p).comp (1 - Polynomial.X) + (gammaPoly p).comp (1 + Polynomial.X)) -
              Polynomial.C
                ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4)) -
            (((gammaPoly p).comp (1 - Polynomial.X) + (gammaPoly p).comp (1 + Polynomial.X)) -
              Polynomial.C (S8 - ((2 : ZMod p))⁻¹ * (1 + eps4)))
        _ = Polynomial.C (S8 - ((2 : ZMod p))⁻¹ * (1 + eps4)) -
              Polynomial.C
                ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4) := by
          ring
        _ = _ := Polynomial.C_sub.symm
    rwa [hrew] at h
  have hPhi4_form :
      Phi4 = Polynomial.X ^ 2 + Polynomial.C (0 : ZMod p) * Polynomial.X + Polynomial.C 1 := by
    unfold Phi4; simp
  rw [hPhi4_form] at hC_dvd
  have hzero := eq_zero_of_X_sq_add_dvd_C (0 : ZMod p) 1 _ hC_dvd
  apply mul_left_cancel₀ h2_nz
  have hmul2 := congrArg (fun z => (2 : ZMod p) * z) hzero
  simp only [mul_zero] at hmul2
  have hinv_cancel : (2 : ZMod p) * ((2 : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ h2_nz
  change (2 : ZMod p) * S8 = _
  calc (2 : ZMod p) * S8
    _ = (2 : ZMod p) * ((S8 - ((2 : ZMod p))⁻¹ * (1 + eps4)) -
          ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4)) +
        ((2 : ZMod p) * ((2 : ZMod p))⁻¹) * (1 + eps4) +
        (2 : ZMod p) * ((fermatQuotientTwo p : ZMod p) +
          2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4) := by ring
    _ = 0 + 1 * (1 + eps4) +
        (2 : ZMod p) * ((fermatQuotientTwo p : ZMod p) +
          2 * (wilsonQuotient p : ZMod p) + 1 - 2 * eps4) := by rw [hmul2, hinv_cancel]
    _ = (2 : ZMod p) * ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p)) +
        3 * (1 - eps4) * ((2 : ZMod p) * ((2 : ZMod p))⁻¹) := by
      rw [hinv_cancel]
      ring
    _ = (2 : ZMod p) *
        ((fermatQuotientTwo p : ZMod p) + 2 * (wilsonQuotient p : ZMod p) +
          3 * (1 - eps4) * ((2 : ZMod p))⁻¹) := by ring

end ArtinHasseBernoulli

end
