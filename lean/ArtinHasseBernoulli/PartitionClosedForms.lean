module

public import ArtinHasseBernoulli.Conjecture3
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Universal Odd-Partition Closed Form for `a_{k p}` (`0 ≤ k < p`) and Explicit Formulas to `a_{11 p}`

From Main Theorem 1 (`G(X) ≡ exp_{<p}(w_p X + ρ(X)) (mod X^p)`), substituting `X ↦ -X` gives the
unsigned subsequence generating function representation
`G(-X) = ∑_{k≥0} a_{k p} X^k ≡ exp_{<p}(F_odd(X) - (1/2) X^{p - 1}) (mod X^p)`,
where
`F_odd(X) = a_p X - ∑_{j=1}^{(p - 3)/2} (B_{p - (2j + 1)} / (2j + 1)^2) X^{2j + 1}`.

Using the truncated-exponential homomorphism law modulo `X^p`, this module establishes:
1. **Universal Odd-Partition Closed-Form Theorem** (`a_mul_prime_eq_odd_partition_sum`):
   an explicit closed-form sum over odd-part partitions `∑_{j} (2j + 1) e_j = k` valid for ALL
   odd primes `p` and ALL `0 ≤ k < p` (including the boundary shift `-1/2` at `k = p - 1`).
2. **Inclusion-Exclusion Convolution Law** (`a_pow_div_factorial_eq_conv_sum`):
   `a_p^k / k! = ∑_{r=0}^k a_{(k - r) p} * [X^r] exp_{<p}(∑_{j≥1} (B_{p-(2j+1)}/(2j+1)^2) X^{2j+1})`
   for all `0 ≤ k < p - 1`, conceptually explaining the recursive polynomial formulas of Avitabile
   and Mattarei.
3. **Explicit Closed-Form Polynomials Extended to `a_{10 p}` and `a_{11 p}`** (`a_ten_p`,
   `a_eleven_p`) for all primes `p > 11`.
-/

namespace ArtinHasseBernoulli

open Finset Nat Polynomial

/-! ### Unsigned Subsequence Logarithmic Polynomial `F_odd(X)` -/

/-- Coefficient of `X^{2j + 1}` in `F_odd(X)`: equals `a_p` for `j = 0` (part `1`), and
`-B_{p - (2j + 1)} / (2j + 1)^2` for `j ≥ 1` (odd part `2j + 1`). -/
noncomputable def oddPartCoeff (p : ℕ) [Fact p.Prime] (j : ℕ) : ZMod p :=
  if j = 0 then a p p
  else -(bernoulliMod p (p - (2 * j + 1)) * ((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹))

/-- The odd-degree logarithmic exponent polynomial
`F_odd(X) = a_p X - ∑_{j=1}^{(p-3)/2} (B_{p - (2j + 1)} / (2j + 1)^2) X^{2j + 1} ∈ (ZMod p)[X]`. -/
noncomputable def oddExpArgPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range ((p - 1) / 2),
    Polynomial.C (oddPartCoeff p j) * Polynomial.X ^ (2 * j + 1)

/-- The positive divided-Bernoulli odd polynomial
`B_odd(X) = ∑_{j=1}^{(p-3)/2} (B_{p - (2j + 1)} / (2j + 1)^2) X^{2j + 1} ∈ (ZMod p)[X]`,
satisfying `oddExpArgPoly p + posBernOddPoly p = a_p X`. -/
noncomputable def posBernOddPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
    Polynomial.C (bernoulliMod p (p - (2 * j + 1)) * ((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹)) *
      Polynomial.X ^ (2 * j + 1)

theorem oddExpArgPoly_coeff_zero (p : ℕ) [Fact p.Prime] :
    (oddExpArgPoly p).coeff 0 = 0 := by
  unfold oddExpArgPoly
  change (Polynomial.lcoeff (ZMod p) 0) _ = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp

theorem posBernOddPoly_coeff_zero (p : ℕ) [Fact p.Prime] :
    (posBernOddPoly p).coeff 0 = 0 := by
  unfold posBernOddPoly
  change (Polynomial.lcoeff (ZMod p) 0) _ = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp

theorem oddExpArgPoly_add_posBernOddPoly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    oddExpArgPoly p + posBernOddPoly p = Polynomial.C (a p p) * Polynomial.X := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hm_pos : 1 ≤ (p - 1) / 2 := by omega
  have hrange : Finset.range ((p - 1) / 2) = insert 0 (Finset.Ico 1 ((p - 1) / 2)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  unfold oddExpArgPoly posBernOddPoly
  rw [hrange, Finset.sum_insert (by simp), add_assoc]
  have h0 :
      Polynomial.C (oddPartCoeff p 0) * (Polynomial.X : Polynomial (ZMod p)) ^ (2 * 0 + 1) =
        Polynomial.C (a p p) * Polynomial.X := by
    simp [oddPartCoeff]
  rw [h0]
  suffices hcancel :
      (∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
          Polynomial.C (oddPartCoeff p j) * (Polynomial.X : Polynomial (ZMod p)) ^ (2 * j + 1)) +
        (∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
          Polynomial.C
              (bernoulliMod p (p - (2 * j + 1)) * ((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹)) *
            Polynomial.X ^ (2 * j + 1)) = 0 by
    rw [hcancel, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hj0 : j ≠ 0 := by omega
  unfold oddPartCoeff
  rw [ite_eq_right hj0, Polynomial.C_neg, neg_mul, neg_add_cancel]

/-- Exact relation `(w_p X + ρ(X))(-X) = F_odd(X) - (1/2) X^{p - 1}` in `(ZMod p)[X]`. -/
theorem expArgPoly_comp_neg_X_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (expArgPoly p).comp (-Polynomial.X) =
      oddExpArgPoly p - Polynomial.C (((2 : ZMod p))⁻¹) * Polynomial.X ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have heven_p1 : Even (p - 1) := by
    rcases hodd_p with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hp_half : 2 * ((p - 1) / 2) + 1 = p := by
    rcases hodd_p with ⟨m, hm⟩
    omega
  unfold expArgPoly
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  have hw_lin :
      Polynomial.C (wilsonQuotient p : ZMod p) * (-(Polynomial.X : Polynomial (ZMod p))) =
        Polynomial.C (a p p) * Polynomial.X := by
    rw [a_prime_eq_neg_wilsonQuotient p, Polynomial.C_neg]
    ring
  rw [hw_lin, rhoPoly_eq_sum p, Polynomial.sum_comp]
  have h2_le_p1 : 2 ≤ p - 1 := by omega
  have hp_eq : p = (p - 1) + 1 := by omega
  conv_lhs =>
    arg 2
    arg 1
    rw [hp_eq]
  rw [Finset.sum_Ico_succ_top h2_le_p1]
  -- Evaluate top `k = p - 1` term
  have htop :
      (Polynomial.C (bernoulliMod p (p - (p - 1)) * ((((p - 1 : ℕ) : ZMod p) ^ 2)⁻¹)) *
          (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)).comp (-Polynomial.X) =
        -(Polynomial.C (((2 : ZMod p))⁻¹) * Polynomial.X ^ (p - 1)) := by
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
    rw [hp_sub, hneg_p1, bernoulliMod_one (by omega), hp1_cast]
    simp [Polynomial.C_neg]
  rw [htop]
  -- Split `Ico 2 (p - 1)` into odd `k` and non-odd (even) `k`
  have hmid :
      (∑ k ∈ Finset.Ico 2 (p - 1),
        (Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹)) *
          (Polynomial.X : Polynomial (ZMod p)) ^ k).comp (-Polynomial.X)) =
      ∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
        Polynomial.C (oddPartCoeff p j) * Polynomial.X ^ (2 * j + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 2 (p - 1)) Odd]
    have heven0 :
        (∑ k ∈ (Finset.Ico 2 (p - 1)).filter (fun k => ¬ Odd k),
          (Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹)) *
            (Polynomial.X : Polynomial (ZMod p)) ^ k).comp (-Polynomial.X)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico, Nat.not_odd_iff_even] at hk
      have hodd_pk : Odd (p - k) := by
        rcases hodd_p with ⟨a, ha⟩
        rcases hk.2 with ⟨b, hb⟩
        exact ⟨a - b, by omega⟩
      rw [bernoulliMod_eq_zero_of_odd hodd_pk (by omega)]
      simp
    rw [heven0, add_zero]
    symm
    refine Finset.sum_bij'
      (fun j _ => 2 * j + 1)
      (fun k _ => (k - 1) / 2)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      rcases hk.2 with ⟨m, rfl⟩
      rw [Finset.mem_Ico]
      omega
    · intro j _
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      rcases hk.2 with ⟨m, rfl⟩
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hj0 : j ≠ 0 := by omega
      have hodd_2j1 : Odd (2 * j + 1) := ⟨j, rfl⟩
      have hneg_pow :
          (-(Polynomial.X : Polynomial (ZMod p))) ^ (2 * j + 1) =
            -Polynomial.X ^ (2 * j + 1) := by
        have h1 : (-(Polynomial.X : Polynomial (ZMod p))) =
            (-1 : Polynomial (ZMod p)) * Polynomial.X := by ring
        rw [h1, mul_pow, hodd_2j1.neg_one_pow, neg_one_mul]
      simp only [oddPartCoeff, ite_eq_right hj0, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, hneg_pow, Polynomial.C_neg]
      ring
  rw [hmid]
  have hrange : Finset.range ((p - 1) / 2) = insert 0 (Finset.Ico 1 ((p - 1) / 2)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  unfold oddExpArgPoly
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 :
      Polynomial.C (oddPartCoeff p 0) * (Polynomial.X : Polynomial (ZMod p)) ^ (2 * 0 + 1) =
        Polynomial.C (a p p) * Polynomial.X := by
    simp [oddPartCoeff]
  rw [h0]
  ring

/-- Perturbing `U` (`U(0) = 0`) by `C c * X^{p - 1}` inside `exp_{<p}` shifts `exp_{<p}(U)` modulo
`X^p` by `C c * X^{p - 1}`. -/
theorem X_pow_p_dvd_truncExpMod_add_C_mul_X_pow_pred {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {U : Polynomial (ZMod p)} (hU0 : U.coeff 0 = 0) (c : ZMod p) :
    Polynomial.X ^ p ∣
      (truncExpMod p (U + Polynomial.C c * Polynomial.X ^ (p - 1)) -
        (truncExpMod p U + Polynomial.C c * Polynomial.X ^ (p - 1))) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  set V : Polynomial (ZMod p) := Polynomial.C c * Polynomial.X ^ (p - 1)
  have hV0 : V.coeff 0 = 0 := by
    unfold V
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : (0 : ℕ) ≠ p - 1 := by omega
    simp [hne]
  have hdvd1 := X_pow_p_dvd_truncExpMod_add_sub_mul p hU0 hV0
  have hdvdV : Polynomial.X ^ p ∣ (truncExpMod p V - (1 + V)) := by
    unfold truncExpMod
    have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have h1_mem : (1 : ℕ) ∈ (Finset.range p).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨one_ne_zero, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one,
      Nat.factorial_one, pow_one, one_mul]
    have hcancel :
        1 + (V + ∑ m ∈ ((Finset.range p).erase 0).erase 1,
            Polynomial.C (((m ! : ZMod p))⁻¹) * V ^ m) - (1 + V) =
          ∑ m ∈ ((Finset.range p).erase 0).erase 1,
            Polynomial.C (((m ! : ZMod p))⁻¹) * V ^ m := by
      ring
    rw [hcancel]
    apply Finset.dvd_sum
    intro m hm_mem
    rcases Finset.mem_erase.mp hm_mem with ⟨hm_ne1, hm_er0⟩
    rcases Finset.mem_erase.mp hm_er0 with ⟨hm_ne0, _⟩
    have hm_ge2 : 2 ≤ m := by omega
    apply dvd_mul_of_dvd_right
    unfold V
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul]
    apply dvd_mul_of_dvd_right
    have hge : p ≤ (p - 1) * m := by
      have : p ≤ (p - 1) * 2 := by omega
      have : (p - 1) * 2 ≤ (p - 1) * m := Nat.mul_le_mul_left (p - 1) hm_ge2
      omega
    exact pow_dvd_pow Polynomial.X hge
  have hEU0 : (truncExpMod p U - 1).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, ← coeff_truncExp_range_eq_truncExpMod hp_prime.pos hU0]
    simp
  have hX_EU1 : Polynomial.X ∣ (truncExpMod p U - 1) := Polynomial.X_dvd_iff.mpr hEU0
  have hdvd_cross : Polynomial.X ^ p ∣ ((truncExpMod p U - 1) * V) := by
    unfold V
    have hpow : (Polynomial.X : Polynomial (ZMod p)) ^ p =
        Polynomial.X * Polynomial.X ^ (p - 1) := by
      conv_lhs =>
        arg 2
        rw [show p = (p - 1) + 1 by omega]
      rw [_root_.pow_succ']
    have hrew : (truncExpMod p U - 1) * (Polynomial.C c * Polynomial.X ^ (p - 1)) =
        Polynomial.C c * ((truncExpMod p U - 1) * Polynomial.X ^ (p - 1)) := by ring
    rw [hrew, hpow]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hX_EU1 dvd_rfl) _
  have hsplit :
      truncExpMod p (U + V) - (truncExpMod p U + V) =
        (truncExpMod p (U + V) - truncExpMod p U * truncExpMod p V) +
          truncExpMod p U * (truncExpMod p V - (1 + V)) +
          (truncExpMod p U - 1) * V := by
    ring
  rw [hsplit]
  exact dvd_add (dvd_add hdvd1 (dvd_mul_of_dvd_right hdvdV _)) hdvd_cross

/-- Unsigned subsequence evaluation via `oddExpArgPoly`:
for all `0 ≤ k < p`, `a_{k p} = [X^k] exp_{<p}(F_odd(X)) - (if k = p - 1 then 1/2 else 0)`. -/
theorem a_mul_prime_eq_coeff_truncExp_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < p) :
    a p (k * p) =
      (truncExpMod p (oddExpArgPoly p)).coeff k -
        (if k = p - 1 then ((2 : ZMod p))⁻¹ else 0) := by
  have hg := G_coeff_eq_truncExp_rho hp2 k hk
  unfold G at hg
  rw [PowerSeries.coeff_mk] at hg
  change (-1 : ZMod p) ^ k * a p (k * p) = (truncExpMod p (expArgPoly p)).coeff k at hg
  have hcomp_neg :
      (truncExpMod p (expArgPoly p)).comp (-Polynomial.X) =
        truncExpMod p ((expArgPoly p).comp (-Polynomial.X)) := by
    unfold truncExpMod
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro m _
    simp
  have hcoeff_neg :
      (truncExpMod p ((expArgPoly p).comp (-Polynomial.X))).coeff k =
        (-1 : ZMod p) ^ k * (truncExpMod p (expArgPoly p)).coeff k := by
    rw [← hcomp_neg, ← Polynomial.coeff_coe, ← rescale_neg_one_coe_poly,
      PowerSeries.coeff_rescale, Polynomial.coeff_coe]
  have hsq : (-1 : ZMod p) ^ k * ((-1 : ZMod p) ^ k * a p (k * p)) = a p (k * p) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul k).neg_one_pow, one_mul]
  have ha_eq : a p (k * p) =
      (truncExpMod p ((expArgPoly p).comp (-Polynomial.X))).coeff k := by
    rw [hcoeff_neg, ← hg, hsq]
  rw [ha_eq, expArgPoly_comp_neg_X_eq hp2]
  have hsub_eq :
      oddExpArgPoly p - Polynomial.C (((2 : ZMod p))⁻¹) * Polynomial.X ^ (p - 1) =
        oddExpArgPoly p + Polynomial.C (-(((2 : ZMod p))⁻¹)) * Polynomial.X ^ (p - 1) := by
    simp [Polynomial.C_neg, sub_eq_add_neg]
  rw [hsub_eq]
  have hdvd := X_pow_p_dvd_truncExpMod_add_C_mul_X_pow_pred hp2
    (oddExpArgPoly_coeff_zero p) (-(((2 : ZMod p))⁻¹))
  have hc0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k hk
  rw [Polynomial.coeff_sub, sub_eq_zero] at hc0
  rw [hc0, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> ring

/-! ### Multinomial Expansion of `exp_{<p}` of a Finite Sum of Monomials -/

/-- Iterated homomorphism law for `truncExpMod p` over a finite sum of zero-constant-term
polynomials. -/
theorem X_pow_p_dvd_truncExpMod_sum {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (f : ι → Polynomial (ZMod p)) (hf : ∀ i ∈ s, (f i).coeff 0 = 0) :
    Polynomial.X ^ p ∣
      (truncExpMod p (∑ i ∈ s, f i) - ∏ i ∈ s, truncExpMod p (f i)) := by
  have hp_prime : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    unfold truncExpMod
    have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp_prime.pos
    rw [← Finset.add_sum_erase _ _ h0_mem]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one]
    have hrest0 :
        ∑ x ∈ (Finset.range p).erase 0,
          Polynomial.C (((x ! : ZMod p))⁻¹) * (0 : Polynomial (ZMod p)) ^ x = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      simp [zero_pow hm0]
    rw [hrest0, add_zero, sub_self]
    exact dvd_zero _
  | insert a s ha ih =>
    have ha0 : (f a).coeff 0 = 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, (f i).coeff 0 = 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : (∑ i ∈ s, f i).coeff 0 = 0 := by
      change (Polynomial.lcoeff (ZMod p) 0) _ = 0
      rw [map_sum]
      exact Finset.sum_eq_zero hs0
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := X_pow_p_dvd_truncExpMod_add_sub_mul p ha0 hsum0
    have h2 := ih hs0
    have hsplit :
        truncExpMod p (f a + ∑ i ∈ s, f i) - truncExpMod p (f a) * ∏ i ∈ s, truncExpMod p (f i) =
          (truncExpMod p (f a + ∑ i ∈ s, f i) -
              truncExpMod p (f a) * truncExpMod p (∑ i ∈ s, f i)) +
            truncExpMod p (f a) *
              (truncExpMod p (∑ i ∈ s, f i) - ∏ i ∈ s, truncExpMod p (f i)) := by
      ring
    rw [hsplit]
    exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

theorem coeff_truncExpMod_monomial {p : ℕ} [Fact p.Prime] (c : ZMod p) {w : ℕ} (hw : 1 ≤ w)
    {n : ℕ} (hn : n < p) :
    (truncExpMod p (Polynomial.C c * Polynomial.X ^ w)).coeff n =
      if w ∣ n then (((n / w)! : ZMod p))⁻¹ * c ^ (n / w) else 0 := by
  unfold truncExpMod
  have hrew :
      (∑ m ∈ Finset.range p,
        Polynomial.C (((m ! : ZMod p))⁻¹) * (Polynomial.C c * Polynomial.X ^ w) ^ m) =
      ∑ m ∈ Finset.range p,
        Polynomial.C ((((m ! : ZMod p))⁻¹) * c ^ m) * Polynomial.X ^ (w * m) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, ← Polynomial.C_mul]
  rw [hrew, coeff_sum_C_mul_X_pow]
  split_ifs with hdvd
  · have hdiv_lt : n / w < p := Nat.lt_of_le_of_lt (Nat.div_le_self n w) hn
    rw [Finset.sum_eq_single (n / w)]
    · rw [Nat.mul_div_cancel' hdvd, ite_eq_left rfl]
    · intro m _ hne
      have hne_mul : n ≠ w * m := by
        intro heq
        apply hne
        rw [heq, Nat.mul_div_cancel_left m (by omega)]
      rw [ite_eq_right hne_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hdiv_lt))
  · apply Finset.sum_eq_zero
    intro m _
    have hne_mul : n ≠ w * m := fun heq => hdvd ⟨m, heq⟩
    rw [ite_eq_right hne_mul]

/-- Exact multinomial coefficient extraction for a product of `M` monomial truncated exponentials
in degrees `k ≤ N < p`. -/
theorem coeff_prod_truncExpMod_monomial {p : ℕ} [Fact p.Prime] (c : ℕ → ZMod p)
    (w : ℕ → ℕ) (hw : ∀ j, 1 ≤ w j) (M : ℕ) :
    ∀ {k N : ℕ}, k ≤ N → N < p →
      (∏ j ∈ Finset.range M,
          truncExpMod p (Polynomial.C (c j) * Polynomial.X ^ (w j))).coeff k =
        ∑ e ∈ (Fintype.piFinset fun _ : Fin M => Finset.range (N + 1)).filter
            (fun e => ∑ j : Fin M, w (j : ℕ) * e j = k),
          ∏ j : Fin M, (((e j)! : ZMod p))⁻¹ * (c (j : ℕ)) ^ (e j) := by
  induction M with
  | zero =>
    intro k N _ _
    simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
    have huniv : (Fintype.piFinset fun _ : Fin 0 => Finset.range (N + 1)) = {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [huniv]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hne : 0 ≠ k := Nat.ne_of_lt hk_pos
      simp [hne, hne.symm]
  | succ M ih =>
    intro k N hkN hNp
    rw [Finset.prod_range_succ, Polynomial.coeff_mul]
    have hwM : 1 ≤ w M := hw M
    have hrewrite :
        ∑ q ∈ Finset.antidiagonal k,
          (∏ j ∈ Finset.range M,
              truncExpMod p (Polynomial.C (c j) * Polynomial.X ^ (w j))).coeff q.1 *
            (truncExpMod p (Polynomial.C (c M) * Polynomial.X ^ (w M))).coeff q.2 =
        ∑ q ∈ (Finset.antidiagonal k).filter (fun q => w M ∣ q.2),
          (∑ e₀ ∈ (Fintype.piFinset fun _ : Fin M => Finset.range (N + 1)).filter
              (fun e₀ => ∑ j : Fin M, w (j : ℕ) * e₀ j = q.1),
            (∏ j : Fin M, (((e₀ j)! : ZMod p))⁻¹ * (c (j : ℕ)) ^ (e₀ j)) *
              ((((q.2 / w M)! : ZMod p))⁻¹ * (c M) ^ (q.2 / w M))) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      have hq_sum := Finset.mem_antidiagonal.mp hq
      rw [coeff_truncExpMod_monomial (c M) hwM (by omega)]
      split_ifs with hdvd
      · rw [ih (N := N) (by omega) hNp, Finset.sum_mul]
      · simp
    rw [hrewrite, Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun x _ => Fin.snoc x.2 (x.1.2 / w M))
      (fun e _ =>
        ⟨(∑ j : Fin M, w (j : ℕ) * e j.castSucc, w M * e (Fin.last M)),
          fun j => e j.castSucc⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨q1, q2⟩, e₀⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
        Fintype.mem_piFinset, Finset.mem_range] at hx
      rcases hx with ⟨⟨hq_sum, hdvd⟩, he₀_range, he₀_sum⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          have hle : q2 / w M ≤ q2 := Nat.div_le_self q2 (w M)
          omega
        | cast j =>
          rw [Fin.snoc_castSucc]
          exact he₀_range j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
        rw [he₀_sum, Nat.mul_div_cancel' hdvd, hq_sum]
    · intro e he
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at he
      rcases he with ⟨he_range, he_sum⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
        Fintype.mem_piFinset, Finset.mem_range]
      have hsum_split :
          (∑ j : Fin M, w (j : ℕ) * e j.castSucc) + w M * e (Fin.last M) = k := by
        simpa [Fin.sum_univ_castSucc] using he_sum
      exact ⟨⟨hsum_split, dvd_mul_right (w M) (e (Fin.last M))⟩,
        fun j => he_range j.castSucc, trivial⟩
    · rintro ⟨⟨q1, q2⟩, e₀⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hx
      rcases hx with ⟨⟨_, hdvd⟩, _, he₀_sum⟩
      ext
      · simp [Fin.snoc_castSucc, he₀_sum]
      · simp [Fin.snoc_last, Nat.mul_div_cancel' hdvd]
      · exact heq_of_eq (funext fun j => by simp [Fin.snoc_castSucc])
    · intro e _
      ext i
      induction i using Fin.lastCases with
      | last =>
        simp [Fin.snoc_last, Nat.mul_div_cancel_left _ (by omega : 0 < w M)]
      | cast j =>
        simp [Fin.snoc_castSucc]
    · rintro ⟨⟨q1, q2⟩, e₀⟩ _
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Universal Odd-Partition Closed-Form Theorem for `a_{k p}` (`0 ≤ k < p`)**:
for every odd prime `p` and every `0 ≤ k < p`, `a_{k p}` equals the sum over all odd-part exponent
tuples `e : Fin ((p - 1)/2) → ℕ` with `∑_{j} (2j + 1) e_j = k` of
`∏_{j} ((e_j)!)⁻¹ * (oddPartCoeff p j)^{e_j}`, minus `1/2` when `k = p - 1`. -/
theorem a_mul_prime_eq_odd_partition_sum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < p) :
    a p (k * p) =
      (∑ e ∈ (Fintype.piFinset fun _ : Fin ((p - 1) / 2) => Finset.range (k + 1)).filter
          (fun e => ∑ j : Fin ((p - 1) / 2), (2 * (j : ℕ) + 1) * e j = k),
        ∏ j : Fin ((p - 1) / 2),
          (((e j)! : ZMod p))⁻¹ * (oddPartCoeff p (j : ℕ)) ^ (e j)) -
      (if k = p - 1 then ((2 : ZMod p))⁻¹ else 0) := by
  rw [a_mul_prime_eq_coeff_truncExp_odd hp2 hk]
  congr 1
  unfold oddExpArgPoly
  have hdvd := X_pow_p_dvd_truncExpMod_sum p (Finset.range ((p - 1) / 2))
    (fun j => Polynomial.C (oddPartCoeff p j) * Polynomial.X ^ (2 * j + 1))
    (fun j _ => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp)
  have hc0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k hk
  rw [Polynomial.coeff_sub, sub_eq_zero] at hc0
  rw [hc0]
  exact coeff_prod_truncExpMod_monomial (oddPartCoeff p) (fun j => 2 * j + 1)
    (fun j => by omega) ((p - 1) / 2) le_rfl hk

/-- **Conceptual Inclusion-Exclusion Convolution Law** (`0 ≤ k < p - 1`):
`a_p^k / k! = ∑_{r=0}^k a_{(k - r) p} * [X^r] exp_{<p}(posBernOddPoly p)` in `ZMod p`. -/
theorem a_pow_div_factorial_eq_conv_sum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < p - 1) :
    (((k ! : ZMod p))⁻¹) * (a p p) ^ k =
      ∑ r ∈ Finset.range (k + 1),
        a p ((k - r) * p) * (truncExpMod p (posBernOddPoly p)).coeff r := by
  have hk_lt_p : k < p := by omega
  have hdvd := X_pow_p_dvd_truncExpMod_add_sub_mul p
    (oddExpArgPoly_coeff_zero p) (posBernOddPoly_coeff_zero p)
  rw [oddExpArgPoly_add_posBernOddPoly hp2] at hdvd
  have hc0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k hk_lt_p
  rw [Polynomial.coeff_sub, sub_eq_zero] at hc0
  have hLHS :
      (truncExpMod p (Polynomial.C (a p p) * Polynomial.X)).coeff k =
        (((k ! : ZMod p))⁻¹) * (a p p) ^ k := by
    have h := coeff_truncExpMod_monomial (a p p) (w := 1) le_rfl hk_lt_p
    simpa using h
  rw [← hLHS, hc0, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range, Nat.lt_succ_iff] at hr
  have hsub1 : k + 1 - 1 - r = k - r := by omega
  have hsub2 : k - (k - r) = r := by omega
  rw [hsub1, hsub2]
  have hkr_lt : k - r < p - 1 := by omega
  have hkr_ne : k - r ≠ p - 1 := Nat.ne_of_lt hkr_lt
  have ha_kr := a_mul_prime_eq_coeff_truncExp_odd hp2 (k := k - r) (by omega)
  rw [ite_eq_right hkr_ne, sub_zero] at ha_kr
  rw [ha_kr]

/-! ### Explicit Closed-Form Polynomials Extended to `a_{10 p}` and `a_{11 p}` (`p > 11`) -/

/-- **New Explicit Closed-Form Formula for `a_{10 p}`** (`p > 11`, i.e., `p ≥ 13`):
`a_{10 p} = a_p^{10} / 10! - (B_{p-3}/9) a_{7p} - (B_{p-5}/25) a_{5p} - (B_{p-3}^2 / 162) a_{4p}`
`           - (B_{p-7}/49) a_{3p} - (B_{p-3}/9)(B_{p-5}/25) a_{2p}`
`           - (B_{p-3}^3 / 4374 + B_{p-9}/81) a_p - B_{p-5}^2 / 1250 - (B_{p-3}/9)(B_{p-7}/49)`. -/
theorem a_ten_p {p : ℕ} [Fact p.Prime] (hp : 11 < p) :
    a p (10 * p) =
      (a p p) ^ 10 * ((3628800 : ZMod p))⁻¹ -
        bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ * a p (7 * p) -
        bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹ * a p (5 * p) -
        (bernoulliMod p (p - 3)) ^ 2 * ((162 : ZMod p))⁻¹ * a p (4 * p) -
        bernoulliMod p (p - 7) * ((49 : ZMod p))⁻¹ * a p (3 * p) -
        (bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹) *
          (bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹) * a p (2 * p) -
        ((bernoulliMod p (p - 3)) ^ 3 * ((4374 : ZMod p))⁻¹ +
          bernoulliMod p (p - 9) * ((81 : ZMod p))⁻¹) * a p p -
        (bernoulliMod p (p - 5)) ^ 2 * ((1250 : ZMod p))⁻¹ -
        (bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹) *
          (bernoulliMod p (p - 7) * ((49 : ZMod p))⁻¹) := by
  have hp2 : p ≠ 2 := by omega
  have hp13 : 13 ≤ p := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
    omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 10) (by decide) (by omega)
  have hIco : Finset.Ico 2 11 =
      insert 2 (insert 3 (insert 4 (insert 5 (insert 6 (insert 7 (insert 8 (insert 9 {10}))))))) := by
    decide
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd_p2 : Odd (p - 2) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hodd_p4 : Odd (p - 4) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
  have hodd_p6 : Odd (p - 6) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 3, by omega⟩
  have hodd_p8 : Odd (p - 8) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 4, by omega⟩
  have hodd_p10 : Odd (p - 10) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 5, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p4 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p6 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p8 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p10 (by omega),
    a_nine_p (by omega), a_seven_p (by omega), a_six_p (by omega), a_five_p (by omega),
    a_four_p (by omega), a_three_p (by omega), a_two_p (by omega)] at hrec
  rw [a_seven_p (by omega), a_five_p (by omega), a_four_p (by omega),
    a_three_p (by omega), a_two_p (by omega)]
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 5) (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 7) (by decide) (by omega)
  have h10 : (10 : ZMod p) ≠ 0 := by
    have : (10 : ZMod p) = 2 * 5 := by norm_num
    rw [this]; exact mul_ne_zero h2 h5
  apply mul_left_cancel₀ h10
  have hLHS : (10 : ZMod p) * a p (10 * p) =
      ((10 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 10 * a p (10 * p)) := by
    push_cast
    ring
  rw [hLHS, hrec, show (10 - 9) * p = p from one_mul p, show 10 - 9 = 1 from rfl]
  simp only [Nat.sub_self, pow_zero, zero_mul, a_zero, mul_one, add_zero, zero_add]
  push_cast
  have h6_eq : (6 : ZMod p) = 2 * 3 := by norm_num
  have h9_eq : (9 : ZMod p) = 3 * 3 := by norm_num
  have h10_eq : (10 : ZMod p) = 2 * 5 := by norm_num
  have h24_eq : (24 : ZMod p) = 2 * 2 * 2 * 3 := by norm_num
  have h25_eq : (25 : ZMod p) = 5 * 5 := by norm_num
  have h49_eq : (49 : ZMod p) = 7 * 7 := by norm_num
  have h81_eq : (81 : ZMod p) = 3 * 3 * 3 * 3 := by norm_num
  have h120_eq : (120 : ZMod p) = 2 * 2 * 2 * 3 * 5 := by norm_num
  have h162_eq : (162 : ZMod p) = 2 * 3 * 3 * 3 * 3 := by norm_num
  have h720_eq : (720 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 := by norm_num
  have h1250_eq : (1250 : ZMod p) = 2 * 5 * 5 * 5 * 5 := by norm_num
  have h4374_eq : (4374 : ZMod p) = 2 * 3 * 3 * 3 * 3 * 3 * 3 * 3 := by norm_num
  have h5040_eq : (5040 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 := by norm_num
  have h362880_eq : (362880 : ZMod p) =
      2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 * 7 := by norm_num
  have h3628800_eq : (3628800 : ZMod p) =
      2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 * 5 * 7 := by norm_num
  rw [h6_eq, h9_eq, h10_eq, h24_eq, h25_eq, h49_eq, h81_eq, h120_eq, h162_eq,
    h720_eq, h1250_eq, h4374_eq, h5040_eq, h362880_eq, h3628800_eq]
  field_simp [h2, h3, h5, h7]
  ring

/-- **New Explicit Closed-Form Formula for `a_{11 p}`** (`p > 11`, i.e., `p ≥ 13`), extending the
odd-index sequence `a_{3p}, a_{5p}, a_{7p}, a_{9p}` to `a_{11 p}`:
`a_{11 p} = a_p^{11} / 11! - (B_{p-3}/9) a_{8p} - (B_{p-5}/25) a_{6p} - (B_{p-3}^2 / 162) a_{5p}`
`           - (B_{p-7}/49) a_{4p} - (B_{p-3}/9)(B_{p-5}/25) a_{3p}`
`           - (B_{p-3}^3 / 4374 + B_{p-9}/81) a_{2p}`
`           - (B_{p-5}^2 / 1250 + (B_{p-3}/9)(B_{p-7}/49)) a_p`
`           - (B_{p-3}^2 / 162)(B_{p-5}/25) - B_{p-11} / 121`. -/
theorem a_eleven_p {p : ℕ} [Fact p.Prime] (hp : 11 < p) :
    a p (11 * p) =
      (a p p) ^ 11 * ((39916800 : ZMod p))⁻¹ -
        bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ * a p (8 * p) -
        bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹ * a p (6 * p) -
        (bernoulliMod p (p - 3)) ^ 2 * ((162 : ZMod p))⁻¹ * a p (5 * p) -
        bernoulliMod p (p - 7) * ((49 : ZMod p))⁻¹ * a p (4 * p) -
        (bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹) *
          (bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹) * a p (3 * p) -
        ((bernoulliMod p (p - 3)) ^ 3 * ((4374 : ZMod p))⁻¹ +
          bernoulliMod p (p - 9) * ((81 : ZMod p))⁻¹) * a p (2 * p) -
        ((bernoulliMod p (p - 5)) ^ 2 * ((1250 : ZMod p))⁻¹ +
          (bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹) *
            (bernoulliMod p (p - 7) * ((49 : ZMod p))⁻¹)) * a p p -
        ((bernoulliMod p (p - 3)) ^ 2 * ((162 : ZMod p))⁻¹) *
          (bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹) -
        bernoulliMod p (p - 11) * ((121 : ZMod p))⁻¹ := by
  have hp2 : p ≠ 2 := by omega
  have hp13 : 13 ≤ p := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
    omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 11) (by decide) (by omega)
  have hIco : Finset.Ico 2 12 =
      insert 2 (insert 3 (insert 4 (insert 5 (insert 6
        (insert 7 (insert 8 (insert 9 (insert 10 {11})))))))) := by
    decide
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd_p2 : Odd (p - 2) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hodd_p4 : Odd (p - 4) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
  have hodd_p6 : Odd (p - 6) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 3, by omega⟩
  have hodd_p8 : Odd (p - 8) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 4, by omega⟩
  have hodd_p10 : Odd (p - 10) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 5, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p4 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p6 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p8 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p10 (by omega),
    a_ten_p hp, a_eight_p (by omega), a_seven_p (by omega), a_six_p (by omega),
    a_five_p (by omega), a_four_p (by omega), a_three_p (by omega), a_two_p (by omega)] at hrec
  rw [a_eight_p (by omega), a_six_p (by omega), a_five_p (by omega),
    a_four_p (by omega), a_three_p (by omega), a_two_p (by omega)]
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 5) (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 7) (by decide) (by omega)
  have h11 : (11 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 11) (by decide) (by omega)
  apply mul_left_cancel₀ (neg_ne_zero.mpr h11)
  have hLHS : -(11 : ZMod p) * a p (11 * p) =
      ((11 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 11 * a p (11 * p)) := by
    push_cast
    ring
  rw [hLHS, hrec]
  simp only [Nat.sub_self, pow_zero, zero_mul, a_zero, mul_one, zero_add]
  push_cast
  have h6_eq : (6 : ZMod p) = 2 * 3 := by norm_num
  have h9_eq : (9 : ZMod p) = 3 * 3 := by norm_num
  have h24_eq : (24 : ZMod p) = 2 * 2 * 2 * 3 := by norm_num
  have h25_eq : (25 : ZMod p) = 5 * 5 := by norm_num
  have h49_eq : (49 : ZMod p) = 7 * 7 := by norm_num
  have h81_eq : (81 : ZMod p) = 3 * 3 * 3 * 3 := by norm_num
  have h120_eq : (120 : ZMod p) = 2 * 2 * 2 * 3 * 5 := by norm_num
  have h121_eq : (121 : ZMod p) = 11 * 11 := by norm_num
  have h162_eq : (162 : ZMod p) = 2 * 3 * 3 * 3 * 3 := by norm_num
  have h720_eq : (720 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 := by norm_num
  have h1250_eq : (1250 : ZMod p) = 2 * 5 * 5 * 5 * 5 := by norm_num
  have h4374_eq : (4374 : ZMod p) = 2 * 3 * 3 * 3 * 3 * 3 * 3 * 3 := by norm_num
  have h5040_eq : (5040 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 := by norm_num
  have h40320_eq : (40320 : ZMod p) = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 := by norm_num
  have h3628800_eq : (3628800 : ZMod p) =
      2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 * 5 * 7 := by norm_num
  have h39916800_eq : (39916800 : ZMod p) =
      2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 * 5 * 7 * 11 := by norm_num
  rw [h6_eq, h9_eq, h24_eq, h25_eq, h49_eq, h81_eq, h120_eq, h121_eq, h162_eq,
    h720_eq, h1250_eq, h4374_eq, h5040_eq, h40320_eq, h3628800_eq, h39916800_eq]
  field_simp [h2, h3, h5, h7, h11]
  ring

end ArtinHasseBernoulli

end
