module

public import ArtinHasseBernoulli.FiniteDiffFiltration

@[expose] public section

/-!
# Proof of Avitabile–Mattarei Conjecture 3, Equivalent Polynomial Congruences, and Closed Forms

From **Main Theorem 1** (`G_coeff_eq_truncExp_rho` / `G_sub_truncExp_rho_dvd`):
`G(X) ≡ exp_{<p}(w_p X + ρ(X)) (mod X^p)`,
this module establishes unconditionally for every odd prime `p`:
1. **Proposition 2 for `k < p`** (`G_mul_G_neg_sub_dvd`, `even_subsequence_relation_lt_p`):
   `G(X) G(-X) ≡ 1 - X^{p - 1} (mod X^p)`.
2. **Equation `(9)`** (`eq_conj_gamma_B`):
   `X G'(X) ≡ (w_p X - γ(X)) G(X) (mod X^p)`.
3. **Equation `(8)`** (`eq_conj_gamma_A`):
   `X G'(X) G(-X) ≡ w_p X - γ(X) (mod X^p)`.
4. **Main Theorem 2 — Avitabile–Mattarei Conjecture 3** (`avitabile_mattarei_conjecture_3`,
   `AH.tex` Conjecture 3, Equation `(6)`):
   for every odd prime `p` and every integer `1 < k < p`,
   `∑_{r=0}^k (-1)^r r a_{r p} a_{(k - r) p} = B_{p - k} / k` in `ZMod p`.
5. **Truncated-Logarithm Polynomial Identity** (`truncLogPoly_comp_one_add`):
   `£_1(1 + Z) = -∑_{k=1}^{p-1} (-1)^{k-1} Z^k / k` in `(ZMod p)[Z]`,
   and **Equations `(12)` and `(10)`** (`eq_conj_G_D`, `eq_conj_G_C`):
   `£_1(G(X)) ≡ -w_p X - ρ(X) (mod X^p)` and `X (d/dX) £_1(G(X)) ≡ -w_p X + γ(X) (mod X^p)`.
6. **Explicit Closed-Form Polynomial Formulas** for `a_{2p}, a_{3p}, a_{4p}, a_{5p}, a_{6p}, a_{7p}`
   (resolving Avitabile and Mattarei's conditional `a_{7p}` formula unconditionally) and new
   closed-form formulas for `a_{8p}` and `a_{9p}`!
-/

namespace ArtinHasseBernoulli

open Finset Nat Polynomial

/-! ### Differential and Parity Structure of `F(X) = w_p X + ρ(X)` -/

/-- The logarithmic exponent polynomial `F(X) = w_p X + ρ(X) ∈ (ZMod p)[X]` of `G(X) mod X^p`. -/
noncomputable def expArgPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X + rhoPoly p

theorem rhoPoly_coeff_zero (p : ℕ) [Fact p.Prime] : (rhoPoly p).coeff 0 = 0 := by
  unfold rhoPoly
  change (Polynomial.lcoeff (ZMod p) 0) _ = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Ico] at hn
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hpn : (0 : ℕ) ≠ p - n := by omega
  simp [hpn]

theorem expArgPoly_coeff_zero (p : ℕ) [Fact p.Prime] : (expArgPoly p).coeff 0 = 0 := by
  unfold expArgPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, zero_add,
    rhoPoly_coeff_zero]

/-- Differential identity `X ρ'(X) = -γ(X)` in `(ZMod p)[X]` (`AH.tex` Section 3). -/
theorem X_mul_derivative_rhoPoly (p : ℕ) [Fact p.Prime] :
    Polynomial.X * Polynomial.derivative (rhoPoly p) = -gammaPoly p := by
  rw [rhoPoly_eq_sum p, gammaPoly_eq_neg_sum p, neg_neg, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hk_nz : (k : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
    exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hk.2
  rw [Polynomial.derivative_C_mul_X_pow]
  have hpow :
      (Polynomial.X : Polynomial (ZMod p)) *
        (Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹) * (k : ZMod p)) *
          Polynomial.X ^ (k - 1)) =
      Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹) * (k : ZMod p)) *
        (Polynomial.X * Polynomial.X ^ (k - 1)) := by
    ring
  have hx_k :
      (Polynomial.X : Polynomial (ZMod p)) * Polynomial.X ^ (k - 1) = Polynomial.X ^ k := by
    rw [← _root_.pow_succ']
    congr 1
    omega
  rw [hpow, hx_k]
  congr 1
  congr 1
  rw [sq, mul_inv]
  field_simp [hk_nz]

theorem X_mul_derivative_expArgPoly (p : ℕ) [Fact p.Prime] :
    Polynomial.X * Polynomial.derivative (expArgPoly p) =
      Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p := by
  unfold expArgPoly
  rw [map_add, Polynomial.derivative_C_mul_X, mul_add, X_mul_derivative_rhoPoly]
  ring

/-- Parity identity `(w_p X + ρ(X)) + (w_p (-X) + ρ(-X)) = - X^{p - 1}` in `(ZMod p)[X]`. -/
theorem expArgPoly_add_comp_neg_X {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    expArgPoly p + (expArgPoly p).comp (-Polynomial.X) = -Polynomial.X ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have heven_p1 : Even (p - 1) := by
    rcases hodd_p with ⟨a, ha⟩
    exact ⟨a, by omega⟩
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  unfold expArgPoly
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  have hcancel_w :
      (Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X + rhoPoly p) +
        (Polynomial.C (wilsonQuotient p : ZMod p) * (-Polynomial.X) +
          (rhoPoly p).comp (-Polynomial.X)) =
      rhoPoly p + (rhoPoly p).comp (-Polynomial.X) := by
    ring
  rw [hcancel_w, rhoPoly_eq_sum p, Polynomial.sum_comp, ← Finset.sum_add_distrib]
  have h2_le_p1 : 2 ≤ p - 1 := by omega
  have hp_eq : p = (p - 1) + 1 := by omega
  conv_lhs =>
    arg 1
    rw [hp_eq]
  rw [Finset.sum_Ico_succ_top h2_le_p1]
  have hlow0 :
      (∑ k ∈ Finset.Ico 2 (p - 1),
        (Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹)) * Polynomial.X ^ k +
          (Polynomial.C (bernoulliMod p (p - k) * (((k : ZMod p) ^ 2)⁻¹)) *
            Polynomial.X ^ k).comp (-Polynomial.X))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rcases Nat.even_or_odd k with heven_k | hodd_k
    · have hodd_pk : Odd (p - k) := by
        rcases hodd_p with ⟨a, ha⟩
        rcases heven_k with ⟨b, hb⟩
        refine ⟨a - b, ?_⟩
        omega
      rw [bernoulliMod_eq_zero_of_odd hodd_pk (by omega)]
      simp
    · have hneg_pow : (-(Polynomial.X : Polynomial (ZMod p))) ^ k = -Polynomial.X ^ k := by
        have h1 : (-(Polynomial.X : Polynomial (ZMod p))) = (-1 : Polynomial (ZMod p)) * Polynomial.X := by
          ring
        rw [h1, mul_pow, hodd_k.neg_one_pow, neg_one_mul]
      rw [hneg_pow]
      ring
  rw [hlow0, zero_add]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hp_sub_p1 : p - (p - 1) = 1 := by omega
  have hneg_p1 : (-(Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) = Polynomial.X ^ (p - 1) := by
    have h1 : (-(Polynomial.X : Polynomial (ZMod p))) = (-1 : Polynomial (ZMod p)) * Polynomial.X := by
      ring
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
  rw [hp_sub_p1, hneg_p1, bernoulliMod_one (by omega), hp1_cast]
  have hc_eq :
      -((2 : ZMod p))⁻¹ * (((-1 : ZMod p) ^ 2)⁻¹) +
        -((2 : ZMod p))⁻¹ * (((-1 : ZMod p) ^ 2)⁻¹) = -1 := by
    simp only [neg_one_sq, inv_one, mul_one]
    apply mul_left_cancel₀ h2_nz
    rw [mul_add, mul_neg, mul_inv_cancel₀ h2_nz, mul_neg_one]
    ring
  rw [← add_mul, ← Polynomial.C_add, hc_eq, Polynomial.C_neg, map_one, neg_one_mul]

/-! ### Truncated-Exponential Homomorphism and Derivative Laws Modulo `X^p` -/

/-- For any polynomials `U, V ∈ (ZMod p)[X]` with `U(0) = V(0) = 0`,
`exp_{<p}(U + V) ≡ exp_{<p}(U) * exp_{<p}(V) (mod X^p)`. -/
theorem X_pow_p_dvd_truncExpMod_add_sub_mul (p : ℕ) [Fact p.Prime]
    {U V : Polynomial (ZMod p)} (hU0 : U.coeff 0 = 0) (hV0 : V.coeff 0 = 0) :
    Polynomial.X ^ p ∣ (truncExpMod p (U + V) - truncExpMod p U * truncExpMod p V) := by
  have hXU : Polynomial.X ∣ U := Polynomial.X_dvd_iff.mpr hU0
  have hXV : Polynomial.X ∣ V := Polynomial.X_dvd_iff.mpr hV0
  unfold truncExpMod
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set S := Finset.range p ×ˢ Finset.range p
  have hsplit :
      (∑ x ∈ S,
        (Polynomial.C (((x.1 ! : ZMod p))⁻¹) * U ^ x.1) *
          (Polynomial.C (((x.2 ! : ZMod p))⁻¹) * V ^ x.2)) =
      (∑ x ∈ S.filter (fun x => x.1 + x.2 < p),
        (Polynomial.C (((x.1 ! : ZMod p))⁻¹) * U ^ x.1) *
          (Polynomial.C (((x.2 ! : ZMod p))⁻¹) * V ^ x.2)) +
      (∑ x ∈ S.filter (fun x => ¬ (x.1 + x.2 < p)),
        (Polynomial.C (((x.1 ! : ZMod p))⁻¹) * U ^ x.1) *
          (Polynomial.C (((x.2 ! : ZMod p))⁻¹) * V ^ x.2)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => x.1 + x.2 < p) _).symm
  change Polynomial.X ^ p ∣
    ((∑ m ∈ Finset.range p, Polynomial.C (((m ! : ZMod p))⁻¹) * (U + V) ^ m) -
      ∑ x ∈ S,
        (Polynomial.C (((x.1 ! : ZMod p))⁻¹) * U ^ x.1) *
          (Polynomial.C (((x.2 ! : ZMod p))⁻¹) * V ^ x.2))
  rw [hsplit]
  have hlow_eq :
      (∑ m ∈ Finset.range p, Polynomial.C (((m ! : ZMod p))⁻¹) * (U + V) ^ m) =
      ∑ x ∈ S.filter (fun x => x.1 + x.2 < p),
        (Polynomial.C (((x.1 ! : ZMod p))⁻¹) * U ^ x.1) *
          (Polynomial.C (((x.2 ! : ZMod p))⁻¹) * V ^ x.2) := by
    have hexp :
        (∑ m ∈ Finset.range p, Polynomial.C (((m ! : ZMod p))⁻¹) * (U + V) ^ m) =
        ∑ m ∈ Finset.range p,
          ∑ k ∈ Finset.range (m + 1),
            Polynomial.C (((m ! : ZMod p))⁻¹ * (m.choose k : ZMod p)) *
              (U ^ k * V ^ (m - k)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hcast : ((m.choose k : ℕ) : Polynomial (ZMod p)) =
          Polynomial.C (m.choose k : ZMod p) := by simp
      rw [hcast, Polynomial.C_mul]
      ring
    rw [hexp, Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun mk _ => (mk.2, mk.1 - mk.2))
      (fun ab _ => ⟨ab.1 + ab.2, ab.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, k⟩ hmk
      simp only [Finset.mem_sigma, Finset.mem_range] at hmk
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨a, b⟩ hab
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨m, k⟩ hmk
      simp only [Finset.mem_sigma, Finset.mem_range] at hmk
      ext
      · dsimp
        omega
      · exact heq_of_eq rfl
    · rintro ⟨a, b⟩ _
      ext <;> simp
    · rintro ⟨m, k⟩ hmk
      simp only [Finset.mem_sigma, Finset.mem_range] at hmk
      have hkm : k ≤ m := by omega
      have hfact_mod :
          (m.choose k : ZMod p) * (k ! : ZMod p) * ((m - k)! : ZMod p) = (m ! : ZMod p) := by
        have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hkm)
        simpa [Nat.cast_mul] using h
      have hmf_nz : (m ! : ZMod p) ≠ 0 := factorial_ne_zero_zmod hmk.1
      have hkf_nz : (k ! : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
      have hmkf_nz : ((m - k)! : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
      have hc_eq :
          ((m ! : ZMod p))⁻¹ * (m.choose k : ZMod p) =
            ((k ! : ZMod p))⁻¹ * (((m - k)! : ZMod p))⁻¹ := by
        apply mul_right_cancel₀ hmf_nz
        apply mul_right_cancel₀ hkf_nz
        apply mul_right_cancel₀ hmkf_nz
        calc ((m ! : ZMod p))⁻¹ * (m.choose k : ZMod p) * (m ! : ZMod p) *
              (k ! : ZMod p) * ((m - k)! : ZMod p)
          _ = (((m ! : ZMod p))⁻¹ * (m ! : ZMod p)) *
              ((m.choose k : ZMod p) * (k ! : ZMod p) * ((m - k)! : ZMod p)) := by ring
          _ = (m ! : ZMod p) := by rw [inv_mul_cancel₀ hmf_nz, one_mul, hfact_mod]
          _ = (m ! : ZMod p) * (((k ! : ZMod p))⁻¹ * (k ! : ZMod p)) *
              ((((m - k)! : ZMod p))⁻¹ * ((m - k)! : ZMod p)) := by
            rw [inv_mul_cancel₀ hkf_nz, inv_mul_cancel₀ hmkf_nz, mul_one, mul_one]
          _ = ((k ! : ZMod p))⁻¹ * (((m - k)! : ZMod p))⁻¹ * (m ! : ZMod p) *
              (k ! : ZMod p) * ((m - k)! : ZMod p) := by ring
      rw [hc_eq, Polynomial.C_mul]
      ring
  rw [hlow_eq, sub_add_cancel_left]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  rintro ⟨a, b⟩ hab
  simp only [S, Finset.mem_filter] at hab
  have hab_ge : p ≤ a + b := by omega
  have hXab : Polynomial.X ^ (a + b) ∣ (U ^ a * V ^ b) := by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hXU a) (pow_dvd_pow_of_dvd hXV b)
  have hXp : Polynomial.X ^ p ∣ (U ^ a * V ^ b) :=
    dvd_trans (pow_dvd_pow Polynomial.X hab_ge) hXab
  have hrew :
      (Polynomial.C (((a ! : ZMod p))⁻¹) * U ^ a) *
        (Polynomial.C (((b ! : ZMod p))⁻¹) * V ^ b) =
      (Polynomial.C (((a ! : ZMod p))⁻¹) * Polynomial.C (((b ! : ZMod p))⁻¹)) *
        (U ^ a * V ^ b) := by
    ring
  rw [hrew]
  exact dvd_mul_of_dvd_right hXp _

/-- Exact derivative formula for `exp_{<p}(U)` in `(ZMod p)[X]`:
`d/dX exp_{<p}(U) = (exp_{<p}(U) - U^{p - 1} / (p - 1)!) * U'`. -/
theorem derivative_truncExpMod (p : ℕ) [Fact p.Prime] (U : Polynomial (ZMod p)) :
    Polynomial.derivative (truncExpMod p U) =
      (truncExpMod p U - Polynomial.C ((((p - 1)! : ZMod p))⁻¹) * U ^ (p - 1)) *
        Polynomial.derivative U := by
  have hp_prime : p.Prime := Fact.out
  have hp_eq : p = (p - 1) + 1 := Nat.sub_add_cancel hp_prime.pos |> Eq.symm
  unfold truncExpMod
  have hrange_succ :
      (∑ m ∈ Finset.range p, Polynomial.C (((m ! : ZMod p))⁻¹) * U ^ m) -
        Polynomial.C ((((p - 1)! : ZMod p))⁻¹) * U ^ (p - 1) =
      ∑ j ∈ Finset.range (p - 1), Polynomial.C (((j ! : ZMod p))⁻¹) * U ^ j := by
    conv_lhs =>
      arg 1
      arg 1
      rw [hp_eq]
    rw [Finset.sum_range_succ, add_sub_cancel_right]
  rw [hrange_succ]
  conv_lhs =>
    arg 2
    arg 1
    rw [hp_eq]
  rw [Finset.sum_range_succ' _ (p - 1), map_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one,
    Polynomial.derivative_one, add_zero]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hj1_nz : (((j + 1 : ℕ) : ZMod p)) ≠ 0 := by
    intro hz
    have hdvd : p ∣ (j + 1) := (ZMod.natCast_eq_zero_iff (j + 1) p).mp hz
    have := Nat.le_of_dvd (Nat.succ_pos j) hdvd
    omega
  have hjf_nz : ((j ! : ZMod p)) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hder_term :
      Polynomial.derivative (Polynomial.C ((((j + 1)! : ZMod p))⁻¹) * U ^ (j + 1)) =
        Polynomial.C ((((j + 1)! : ZMod p))⁻¹) *
          (Polynomial.C (((j + 1 : ℕ) : ZMod p)) * U ^ j * Polynomial.derivative U) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow_succ, Nat.cast_add, Nat.cast_one]
  rw [hder_term]
  have hc_cancel :
      (((j + 1)! : ZMod p))⁻¹ * (((j + 1 : ℕ) : ZMod p)) = ((j ! : ZMod p))⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    field_simp [hj1_nz, hjf_nz]
  rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, hc_cancel]

/-- For any polynomial `U ∈ (ZMod p)[X]` with `U(0) = 0`,
`X * (exp_{<p}(U))' ≡ (X * U') * exp_{<p}(U) (mod X^p)`. -/
theorem X_pow_p_dvd_X_mul_derivative_truncExpMod (p : ℕ) [Fact p.Prime]
    {U : Polynomial (ZMod p)} (hU0 : U.coeff 0 = 0) :
    Polynomial.X ^ p ∣
      (Polynomial.X * Polynomial.derivative (truncExpMod p U) -
        (Polynomial.X * Polynomial.derivative U) * truncExpMod p U) := by
  have hp_prime : p.Prime := Fact.out
  have hXU : Polynomial.X ∣ U := Polynomial.X_dvd_iff.mpr hU0
  rw [derivative_truncExpMod p U]
  have hdiff :
      Polynomial.X *
          ((truncExpMod p U - Polynomial.C ((((p - 1)! : ZMod p))⁻¹) * U ^ (p - 1)) *
            Polynomial.derivative U) -
        (Polynomial.X * Polynomial.derivative U) * truncExpMod p U =
      -(Polynomial.C ((((p - 1)! : ZMod p))⁻¹) * Polynomial.derivative U *
          (Polynomial.X * U ^ (p - 1))) := by
    ring
  rw [hdiff]
  apply dvd_neg.mpr
  apply dvd_mul_of_dvd_right
  have hpow_X : (Polynomial.X : Polynomial (ZMod p)) ^ p =
      Polynomial.X * Polynomial.X ^ (p - 1) := by
    conv_lhs =>
      arg 2
      rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp_prime.pos).symm]
    rw [_root_.pow_succ']
  rw [hpow_X]
  exact mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd hXU (p - 1))

/-! ### Power-Series Congruence Helpers Modulo `X^p` in `(ZMod p)⟦X⟧` -/

theorem poly_X_pow_dvd_toPowerSeries {R : Type*} [CommRing R] {m : ℕ} {P : Polynomial R}
    (h : Polynomial.X ^ m ∣ P) :
    (PowerSeries.X : PowerSeries R) ^ m ∣ (P : PowerSeries R) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_coe]
  exact (Polynomial.X_pow_dvd_iff.mp h) k hk

theorem coeff_succ_X_mul_ps {R : Type*} [CommRing R] (j : ℕ) (S : PowerSeries R) :
    PowerSeries.coeff (j + 1) ((PowerSeries.X : PowerSeries R) * S) = PowerSeries.coeff j S := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, j)]
  · simp [PowerSeries.coeff_X]
  · intro q hq hne
    have hq_sum := Finset.mem_antidiagonal.mp hq
    have h1 : q.1 ≠ 1 := fun h => hne (by ext <;> omega)
    simp [PowerSeries.coeff_X, h1]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))

theorem coe_sum_poly_toPowerSeries {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) :
    ((∑ i ∈ s, f i : Polynomial R) : PowerSeries R) = ∑ i ∈ s, (f i : PowerSeries R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coe_add, ih, Finset.sum_insert ha]

theorem X_pow_dvd_X_mul_derivative_of_X_pow_dvd {R : Type*} [CommRing R] {m : ℕ} (_ : 1 ≤ m)
    {S : PowerSeries R} (hS : (PowerSeries.X : PowerSeries R) ^ m ∣ S) :
    (PowerSeries.X : PowerSeries R) ^ m ∣
      ((PowerSeries.X : PowerSeries R) * PowerSeries.derivative S) := by
  rw [PowerSeries.X_pow_dvd_iff] at hS ⊢
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
    rw [coeff_succ_X_mul_ps, PowerSeries.coeff_derivative, hS (j + 1) hk, zero_mul]

theorem X_pow_dvd_rescale_neg_one {R : Type*} [CommRing R] {m : ℕ} {S : PowerSeries R}
    (hS : (PowerSeries.X : PowerSeries R) ^ m ∣ S) :
    (PowerSeries.X : PowerSeries R) ^ m ∣ PowerSeries.rescale (-1 : R) S := by
  rw [PowerSeries.X_pow_dvd_iff] at hS ⊢
  intro k hk
  rw [PowerSeries.coeff_rescale, hS k hk, mul_zero]

theorem rescale_neg_one_coe_poly {R : Type*} [CommRing R] (P : Polynomial R) :
    PowerSeries.rescale (-1 : R) (P : PowerSeries R) =
      ((P.comp (-Polynomial.X)) : PowerSeries R) := by
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe]
  have hP := poly_eq_sum_range_of_coeff_gt_zero P P.natDegree
    (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  conv_rhs =>
    arg 1
    arg 1
    rw [hP]
  rw [Polynomial.sum_comp]
  change (-1 : R) ^ n * P.coeff n = (Polynomial.lcoeff R n) _
  rw [map_sum]
  by_cases hn : n ≤ P.natDegree
  · rw [Finset.sum_eq_single n]
    · simp only [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      have hneg : (-(Polynomial.X : Polynomial R)) ^ n =
          Polynomial.C ((-1 : R) ^ n) * Polynomial.X ^ n := by
        have h1 : (-(Polynomial.X : Polynomial R)) = Polynomial.C (-1 : R) * Polynomial.X := by
          simp
        rw [h1, mul_pow, ← Polynomial.C_pow]
      rw [hneg, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_self, mul_one, mul_comm]
    · intro k _ hkn
      simp only [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      have hneg : (-(Polynomial.X : Polynomial R)) ^ k =
          Polynomial.C ((-1 : R) ^ k) * Polynomial.X ^ k := by
        have h1 : (-(Polynomial.X : Polynomial R)) = Polynomial.C (-1 : R) * Polynomial.X := by
          simp
        rw [h1, mul_pow, ← Polynomial.C_pow]
      rw [hneg, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right hkn.symm, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hnk : n ≠ k := by omega
    simp only [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    have hneg : (-(Polynomial.X : Polynomial R)) ^ k =
        Polynomial.C ((-1 : R) ^ k) * Polynomial.X ^ k := by
      have h1 : (-(Polynomial.X : Polynomial R)) = Polynomial.C (-1 : R) * Polynomial.X := by
        simp
      rw [h1, mul_pow, ← Polynomial.C_pow]
    rw [hneg, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_right hnk, mul_zero]

/-! ### Proposition 2 (`k < p`), Equations `(9)` and `(8)`, and Conjecture 3 -/

/-- **Proposition 2 (Power-Series Form Modulo `X^p`)**:
`G(X) G(-X) ≡ 1 - X^{p - 1} (mod X^p)` in `(ZMod p)⟦X⟧`, obtained as a direct corollary of
Main Theorem 1! -/
theorem G_mul_G_neg_sub_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      (G p * PowerSeries.rescale (-1 : ZMod p) (G p) -
        (1 - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1))) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  set E_pos := truncExpMod p (expArgPoly p)
  set E_neg := truncExpMod p ((expArgPoly p).comp (-Polynomial.X))
  have hG_pos : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣ (G p - ↑E_pos) :=
    G_sub_truncExp_rho_dvd hp2
  have hcomp_neg :
      (E_pos.comp (-Polynomial.X)) = E_neg := by
    unfold E_pos E_neg truncExpMod
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro m _
    simp
  have hG_neg :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
        (PowerSeries.rescale (-1 : ZMod p) (G p) - ↑E_neg) := by
    have h1 := X_pow_dvd_rescale_neg_one hG_pos
    rw [map_sub, rescale_neg_one_coe_poly, hcomp_neg] at h1
    exact h1
  have hF0 : (expArgPoly p).coeff 0 = 0 := expArgPoly_coeff_zero p
  have hFn0 : ((expArgPoly p).comp (-Polynomial.X)).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, neg_zero, ← Polynomial.coeff_zero_eq_eval_zero, hF0]
  have hprod_poly :
      Polynomial.X ^ p ∣ (truncExpMod p (-Polynomial.X ^ (p - 1)) - E_pos * E_neg) := by
    rw [← expArgPoly_add_comp_neg_X hp2]
    exact X_pow_p_dvd_truncExpMod_add_sub_mul p hF0 hFn0
  have hexp_negXp1 :
      Polynomial.X ^ p ∣
        (truncExpMod p (-(Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)) -
          (1 - Polynomial.X ^ (p - 1))) := by
    unfold truncExpMod
    have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have h1_mem : (1 : ℕ) ∈ (Finset.range p).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨one_ne_zero, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one,
      Nat.factorial_one, pow_one, one_mul]
    have hcancel :
        (1 + (-Polynomial.X ^ (p - 1) +
          ∑ x ∈ ((Finset.range p).erase 0).erase 1,
            Polynomial.C (((x ! : ZMod p))⁻¹) * (-Polynomial.X ^ (p - 1)) ^ x)) -
          (1 - Polynomial.X ^ (p - 1)) =
        ∑ x ∈ ((Finset.range p).erase 0).erase 1,
          Polynomial.C (((x ! : ZMod p))⁻¹) * (-Polynomial.X ^ (p - 1)) ^ x := by
      ring
    rw [hcancel]
    apply Finset.dvd_sum
    intro m hm_mem
    rcases Finset.mem_erase.mp hm_mem with ⟨hm_ne1, hm_er0⟩
    rcases Finset.mem_erase.mp hm_er0 with ⟨hm_ne0, _⟩
    have hm_ge2 : 2 ≤ m := by omega
    apply dvd_mul_of_dvd_right
    have hneg_m :
        (-(Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)) ^ m =
          Polynomial.C ((-1 : ZMod p) ^ m) * Polynomial.X ^ ((p - 1) * m) := by
      have h1 : (-(Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)) =
          Polynomial.C (-1 : ZMod p) * Polynomial.X ^ (p - 1) := by simp
      rw [h1, mul_pow, ← Polynomial.C_pow, ← pow_mul]
    rw [hneg_m]
    apply dvd_mul_of_dvd_right
    have hge : p ≤ (p - 1) * m := by
      have : p ≤ (p - 1) * 2 := by omega
      have : (p - 1) * 2 ≤ (p - 1) * m := Nat.mul_le_mul_left (p - 1) hm_ge2
      omega
    exact pow_dvd_pow Polynomial.X hge
  have hpoly_comb : Polynomial.X ^ p ∣ ((E_pos * E_neg) - (1 - Polynomial.X ^ (p - 1))) := by
    have h := _root_.dvd_sub hexp_negXp1 hprod_poly
    simpa [sub_sub_sub_cancel_left] using h
  have hps_poly := poly_X_pow_dvd_toPowerSeries hpoly_comb
  push_cast at hps_poly
  have hsplit :
      G p * PowerSeries.rescale (-1 : ZMod p) (G p) -
        (1 - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1)) =
      (G p - ↑E_pos) * PowerSeries.rescale (-1 : ZMod p) (G p) +
        (↑E_pos : PowerSeries (ZMod p)) *
          (PowerSeries.rescale (-1 : ZMod p) (G p) - ↑E_neg) +
        (((↑E_pos : PowerSeries (ZMod p)) * ↑E_neg) -
          (1 - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1))) := by
    ring
  rw [hsplit]
  exact dvd_add
    (dvd_add (dvd_mul_of_dvd_left hG_pos _) (dvd_mul_of_dvd_right hG_neg _))
    hps_poly

/-- **Proposition 2 for `0 ≤ k < p`** (`AH.tex` Proposition 2, Equation `(5)`):
`∑_{r=0}^k (-1)^r a_{r p} a_{(k - r) p}` equals `1` if `k = 0`, `-1` if `k = p - 1`, and `0`
for `1 ≤ k ≤ p - 2`. -/
theorem even_subsequence_relation_lt_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < p) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ZMod p) ^ r * a p (r * p) * a p ((k - r) * p) =
      if k = 0 then 1 else if k = p - 1 then -1 else 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hdvd := G_mul_G_neg_sub_dvd hp2
  have hc0 :
      PowerSeries.coeff k
        (G p * PowerSeries.rescale (-1 : ZMod p) (G p) -
          (1 - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1))) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hdvd) k hk
  rw [map_sub, sub_eq_zero] at hc0
  have hLHS :
      PowerSeries.coeff k (G p * PowerSeries.rescale (-1 : ZMod p) (G p)) =
        ∑ r ∈ Finset.range (k + 1), (-1 : ZMod p) ^ r * a p (r * p) * a p ((k - r) * p) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro r _
    rw [PowerSeries.coeff_rescale]
    unfold G
    simp only [PowerSeries.coeff_mk]
    have hsq : (-1 : ZMod p) ^ (k - r) * (-1 : ZMod p) ^ (k - r) = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul (k - r)).neg_one_pow
    calc (-1 : ZMod p) ^ r * a p (r * p) *
          ((-1 : ZMod p) ^ (k - r) * ((-1 : ZMod p) ^ (k - r) * a p ((k - r) * p)))
      _ = ((-1 : ZMod p) ^ (k - r) * (-1 : ZMod p) ^ (k - r)) *
          ((-1 : ZMod p) ^ r * a p (r * p) * a p ((k - r) * p)) := by ring
      _ = (-1 : ZMod p) ^ r * a p (r * p) * a p ((k - r) * p) := by rw [hsq, one_mul]
  rw [← hLHS, hc0, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  rcases eq_or_ne k 0 with rfl | hk0
  · have h0_ne : (0 : ℕ) ≠ p - 1 := by omega
    simp [h0_ne]
  · simp only [hk0, ↓reduceIte, zero_sub]
    split_ifs <;> simp

/-- **Equation `(9)`** (`AH.tex` `eq:conj_gamma_B`):
`X G'(X) ≡ (w_p X - γ(X)) G(X) (mod X^p)` in `(ZMod p)⟦X⟧`. -/
theorem eq_conj_gamma_B {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
        ((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p)) * G p) := by
  have hp_prime : p.Prime := Fact.out
  set E_pos : Polynomial (ZMod p) := truncExpMod p (expArgPoly p)
  set E_ps : PowerSeries (ZMod p) := (E_pos : PowerSeries (ZMod p))
  have hG_pos : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣ (G p - E_ps) :=
    G_sub_truncExp_rho_dvd hp2
  have hder_diff :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
          (PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative E_ps) := by
    rw [← mul_sub, ← map_sub]
    exact X_pow_dvd_X_mul_derivative_of_X_pow_dvd hp_prime.pos hG_pos
  have hpoly_der :=
    X_pow_p_dvd_X_mul_derivative_truncExpMod p (expArgPoly_coeff_zero p)
  rw [X_mul_derivative_expArgPoly p] at hpoly_der
  have hps_der := poly_X_pow_dvd_toPowerSeries hpoly_der
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X,
    ← PowerSeries.derivative_coe, Polynomial.coe_mul] at hps_der
  set W : PowerSeries (ZMod p) :=
    ((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
      Polynomial (ZMod p)) : PowerSeries (ZMod p))
  change (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
    ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative E_ps - W * E_ps) at hps_der
  have htot :
      (PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) - W * G p =
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
          (PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative E_ps) +
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative E_ps - W * E_ps) -
        W * (G p - E_ps) := by
    ring
  rw [htot]
  exact _root_.dvd_sub (dvd_add hder_diff hps_der) (dvd_mul_of_dvd_right hG_pos W)

/-- **Equation `(8)`** (`AH.tex` `eq:conj_gamma_A`):
`X G'(X) G(-X) ≡ w_p X - γ(X) (mod X^p)` in `(ZMod p)⟦X⟧`. -/
theorem eq_conj_gamma_A {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) *
          PowerSeries.rescale (-1 : ZMod p) (G p) -
        ((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p))) := by
  have hp_prime : p.Prime := Fact.out
  set G_neg := PowerSeries.rescale (-1 : ZMod p) (G p)
  set W_poly := Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p
  have hB := eq_conj_gamma_B hp2
  have hGG := G_mul_G_neg_sub_dvd hp2
  have hXW : Polynomial.X ∣ W_poly := by
    rw [Polynomial.X_dvd_iff]
    unfold W_poly gammaPoly
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, zero_sub,
      neg_eq_zero]
    change (Polynomial.lcoeff (ZMod p) 0) _ = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hpn : (0 : ℕ) ≠ p - n := by omega
    simp [hpn]
  have hXp_W :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
        ((↑W_poly : PowerSeries (ZMod p)) * (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1)) := by
    obtain ⟨Q, hQ⟩ := hXW
    have hpow_X : (PowerSeries.X : PowerSeries (ZMod p)) ^ p =
        PowerSeries.X * PowerSeries.X ^ (p - 1) := by
      conv_lhs =>
        arg 2
        rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp_prime.pos).symm]
      rw [_root_.pow_succ']
    rw [hQ, Polynomial.coe_mul, Polynomial.coe_X, hpow_X]
    exact ⟨↑Q, by ring⟩
  have hdecomp :
      (PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) * G_neg - ↑W_poly =
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
            (↑W_poly : PowerSeries (ZMod p)) * G p) * G_neg +
          (↑W_poly : PowerSeries (ZMod p)) *
            (G p * G_neg - (1 - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1))) -
          (↑W_poly : PowerSeries (ZMod p)) *
            (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) := by
    ring
  rw [hdecomp]
  exact _root_.dvd_sub
    (dvd_add (dvd_mul_of_dvd_left hB G_neg) (dvd_mul_of_dvd_right hGG _))
    hXp_W

/-- **Main Theorem 2 — Unconditional Proof of Avitabile–Mattarei Conjecture 3**
(`AH.tex` Conjecture 3, Equation `(6)`):
for every odd prime `p` and every integer `1 < k < p`,
`∑_{r=0}^k (-1)^r r a_{r p} a_{(k - r) p} = B_{p - k} / k` in `ZMod p`. -/
theorem avitabile_mattarei_conjecture_3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk1 : 1 < k) (hk2 : k < p) :
    ∑ r ∈ Finset.range (k + 1),
      (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) * a p ((k - r) * p) =
    bernoulliMod p (p - k) * ((k : ZMod p))⁻¹ := by
  have hdvd := eq_conj_gamma_A hp2
  have hc0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) k hk2
  rw [map_sub, sub_eq_zero] at hc0
  have hLHS :
      PowerSeries.coeff k
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) *
          PowerSeries.rescale (-1 : ZMod p) (G p)) =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) * a p ((k - r) * p) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro r _
    rw [PowerSeries.coeff_rescale]
    have hXr :
        PowerSeries.coeff r
          ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p)) =
        (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
        simp only [Nat.succ_eq_add_one]
        rw [coeff_succ_X_mul_ps, PowerSeries.coeff_derivative]
        unfold G
        rw [PowerSeries.coeff_mk, pow_succ]
        push_cast
        ring
    rw [hXr]
    unfold G
    rw [PowerSeries.coeff_mk]
    have hsq : (-1 : ZMod p) ^ (k - r) * (-1 : ZMod p) ^ (k - r) = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul (k - r)).neg_one_pow
    calc (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) *
          ((-1 : ZMod p) ^ (k - r) * ((-1 : ZMod p) ^ (k - r) * a p ((k - r) * p)))
      _ = ((-1 : ZMod p) ^ (k - r) * (-1 : ZMod p) ^ (k - r)) *
          ((-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) * a p ((k - r) * p)) := by ring
      _ = (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) * a p ((k - r) * p) := by
        rw [hsq, one_mul]
  have hRHS :
      PowerSeries.coeff k
        (((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p))) =
      bernoulliMod p (p - k) * ((k : ZMod p))⁻¹ := by
    rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    have hk_ne1 : k ≠ 1 := by omega
    rw [ite_eq_right hk_ne1, mul_zero, zero_sub, gammaPoly_eq_neg_sum p, Polynomial.coeff_neg,
      neg_neg, coeff_sum_Ico_C_mul_X_pow]
    have hk_in : 2 ≤ k ∧ k < p := ⟨by omega, hk2⟩
    rw [ite_eq_left hk_in]
  rw [← hLHS, hc0, hRHS]

/-! ### Truncated-Logarithm Identity `£_1(1 + Z) = -log_{<p}(1 + Z)` and Equations `(12)`, `(10)` -/

/-- Elementary telescoping identity `(∑_{i=0}^{n-1} x^i) * (x - 1) = x^n - 1` in any
commutative ring. -/
theorem geom_sum_mul_local {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ i) * (x - 1) = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, _root_.pow_succ']
    ring

/-- The negative truncated logarithm around `1`:
`-log_{<p}(1 + Z) = -∑_{k=1}^{p-1} (-1)^{k - 1} Z^k / k ∈ (ZMod p)[Z]`. -/
noncomputable def negTruncLogOneAdd (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  -(∑ k ∈ Finset.Ico 1 p,
      Polynomial.C ((-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹) * Polynomial.X ^ k)

theorem derivative_negTruncLogOneAdd_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (1 + (Polynomial.X : Polynomial (ZMod p))) *
        Polynomial.derivative (negTruncLogOneAdd p) =
      Polynomial.X ^ (p - 1) - 1 := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have heven_p1 : Even (p - 1) := by
    rcases hodd_p with ⟨a, ha⟩
    exact ⟨a, by omega⟩
  unfold negTruncLogOneAdd
  rw [map_neg, map_sum]
  have hder_geom :
      (∑ k ∈ Finset.Ico 1 p,
        Polynomial.derivative
          (Polynomial.C ((-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹) *
            (Polynomial.X : Polynomial (ZMod p)) ^ k)) =
      ∑ j ∈ Finset.range (p - 1), (-(Polynomial.X : Polynomial (ZMod p))) ^ j := by
    refine Finset.sum_bij'
      (fun k _ => k - 1)
      (fun j _ => j + 1)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      omega
    · intro j _
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_nz : (k : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
        exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hk.2
      rw [Polynomial.derivative_C_mul_X_pow]
      have hc : (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ * (k : ZMod p) =
          (-1 : ZMod p) ^ (k - 1) := by
        rw [mul_assoc, inv_mul_cancel₀ hk_nz, mul_one]
      have hneg : (-(Polynomial.X : Polynomial (ZMod p))) ^ (k - 1) =
          Polynomial.C ((-1 : ZMod p) ^ (k - 1)) * Polynomial.X ^ (k - 1) := by
        have h1 : (-(Polynomial.X : Polynomial (ZMod p))) =
            Polynomial.C (-1 : ZMod p) * Polynomial.X := by simp
        rw [h1, mul_pow, ← Polynomial.C_pow]
      rw [hc, hneg]
  rw [hder_geom]
  have hgeom := geom_sum_mul_local (-(Polynomial.X : Polynomial (ZMod p))) (p - 1)
  have hneg_p1 : (-(Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) = Polynomial.X ^ (p - 1) := by
    have h1 : (-(Polynomial.X : Polynomial (ZMod p))) = (-1 : Polynomial (ZMod p)) * Polynomial.X := by
      ring
    rw [h1, mul_pow, heven_p1.neg_one_pow, one_mul]
  rw [hneg_p1] at hgeom
  have hlin :
      (1 + (Polynomial.X : Polynomial (ZMod p))) *
        -(∑ j ∈ Finset.range (p - 1), (-(Polynomial.X : Polynomial (ZMod p))) ^ j) =
      (∑ j ∈ Finset.range (p - 1), (-(Polynomial.X : Polynomial (ZMod p))) ^ j) *
        ((-(Polynomial.X : Polynomial (ZMod p))) - 1) := by
    ring
  rw [hlin, hgeom]

/-- **Exact Characteristic-`p` Truncated-Logarithm Identity**:
`£_1(1 + Z) = -∑_{k=1}^{p-1} (-1)^{k - 1} Z^k / k` in `(ZMod p)[Z]`. -/
theorem truncLogPoly_comp_one_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (truncLogPoly p).comp (1 + Polynomial.X) = negTruncLogOneAdd p := by
  have hp_prime : p.Prime := Fact.out
  set D : Polynomial (ZMod p) :=
    (truncLogPoly p).comp (1 + Polynomial.X) - negTruncLogOneAdd p
  suffices hD0 : D = 0 from sub_eq_zero.mp hD0
  -- 1. Both polynomials have degree `< p`, so `D.coeff k = 0` for `k ≥ p`
  have hcoeff_ge : ∀ k : ℕ, p ≤ k → D.coeff k = 0 := by
    intro k hk
    unfold D truncLogPoly negTruncLogOneAdd
    rw [Polynomial.sum_comp, Polynomial.coeff_sub, Polynomial.coeff_neg]
    have h1 :
        (∑ x ∈ Finset.Ico 1 p,
          (Polynomial.C (((x : ZMod p))⁻¹) * Polynomial.X ^ x).comp
            (1 + (Polynomial.X : Polynomial (ZMod p)))).coeff k = 0 := by
      change (Polynomial.lcoeff (ZMod p) k) _ = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp only [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul]
      have hcomm : (1 + (Polynomial.X : Polynomial (ZMod p))) = Polynomial.X + 1 := add_comm _ _
      rw [hcomm, Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, mul_zero]
    have h2 :
        (∑ x ∈ Finset.Ico 1 p,
          Polynomial.C ((-1 : ZMod p) ^ (x - 1) * ((x : ZMod p))⁻¹) *
            (Polynomial.X : Polynomial (ZMod p)) ^ x).coeff k = 0 := by
      rw [coeff_sum_Ico_C_mul_X_pow]
      have hnot : ¬ (1 ≤ k ∧ k < p) := by omega
      simp [hnot]
    rw [h1, h2]
    simp
  -- 2. Constant term `D.coeff 0 = £_1(1) - 0 = 0`
  have hcoeff_0 : D.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold D negTruncLogOneAdd
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero, truncLogPoly_eval_one hp2,
      Polynomial.eval_neg, eval_finset_sum_poly, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : k ≠ 0 := by omega
    simp [zero_pow hk0]
  -- 3. Derivative of `D` vanishes because `X * (1 + X) * D' = (X^p - X) - (X^p - X) = 0`
  have hder_L :
      (Polynomial.X : Polynomial (ZMod p)) * (1 + Polynomial.X) *
        Polynomial.derivative ((truncLogPoly p).comp (1 + Polynomial.X)) =
      Polynomial.X ^ p - Polynomial.X := by
    unfold truncLogPoly
    rw [Polynomial.derivative_comp, map_add, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, one_mul, map_sum, Polynomial.sum_comp]
    have hgeom1 :
        (∑ x ∈ Finset.Ico 1 p,
          (Polynomial.derivative
            (Polynomial.C (((x : ZMod p))⁻¹) * (Polynomial.X : Polynomial (ZMod p)) ^ x)).comp
            (1 + Polynomial.X)) =
        ∑ j ∈ Finset.range (p - 1), (1 + (Polynomial.X : Polynomial (ZMod p))) ^ j := by
      refine Finset.sum_bij'
        (fun k _ => k - 1)
        (fun j _ => j + 1)
        ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico]
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        omega
      · intro j _
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hk_nz : (k : ZMod p) ≠ 0 := by
          intro hz
          have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
          exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hk.2
        rw [Polynomial.derivative_C_mul_X_pow, inv_mul_cancel₀ hk_nz, map_one, one_mul,
          Polynomial.pow_comp, Polynomial.X_comp]
    rw [hgeom1]
    have hgeom_mul := geom_sum_mul_local (1 + (Polynomial.X : Polynomial (ZMod p))) (p - 1)
    have h1x_sub : (1 + (Polynomial.X : Polynomial (ZMod p))) - 1 = Polynomial.X := by ring
    rw [h1x_sub] at hgeom_mul
    have hrew :
        (Polynomial.X : Polynomial (ZMod p)) * (1 + Polynomial.X) *
          (∑ j ∈ Finset.range (p - 1), (1 + Polynomial.X) ^ j) =
        (1 + Polynomial.X) *
          ((∑ j ∈ Finset.range (p - 1), (1 + Polynomial.X) ^ j) * Polynomial.X) := by
      ring
    rw [hrew, hgeom_mul, mul_sub, mul_one, ← _root_.pow_succ',
      Nat.sub_add_cancel hp_prime.pos, add_pow_char, one_pow]
    ring
  have hder_R :
      (Polynomial.X : Polynomial (ZMod p)) * (1 + Polynomial.X) *
        Polynomial.derivative (negTruncLogOneAdd p) =
      Polynomial.X ^ p - Polynomial.X := by
    rw [mul_assoc, derivative_negTruncLogOneAdd_mul p hp2, mul_sub, mul_one,
      ← _root_.pow_succ', Nat.sub_add_cancel hp_prime.pos]
  have hder_D0 : Polynomial.derivative D = 0 := by
    have hmul0 :
        ((Polynomial.X : Polynomial (ZMod p)) * (1 + Polynomial.X)) *
          Polynomial.derivative D = 0 := by
      unfold D
      rw [map_sub, mul_sub, hder_L, hder_R, sub_self]
    have hX_nz : (Polynomial.X : Polynomial (ZMod p)) ≠ 0 := Polynomial.X_ne_zero
    have h1X_nz : (1 + (Polynomial.X : Polynomial (ZMod p))) ≠ 0 := by
      intro hz
      have hc1 := congrArg (fun f => f.coeff 1) hz
      rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_one,
        Polynomial.coeff_zero] at hc1
      simp at hc1
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hX_nz h1X_nz)
  ext k
  rw [Polynomial.coeff_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact hcoeff_0
  · by_cases hlt : k < p
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
      have hdj := congrArg (fun f => f.coeff j) hder_D0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hdj
      have hj1_nz : ((j : ZMod p) + 1) ≠ 0 := by
        have hcast : ((j : ZMod p) + 1) = (((j + 1 : ℕ) : ZMod p)) := by simp
        rw [hcast]
        intro hz
        have hdvd : p ∣ (j + 1) := (ZMod.natCast_eq_zero_iff (j + 1) p).mp hz
        exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.succ_pos j) hdvd) hlt
      exact (mul_eq_zero.mp hdj).resolve_right hj1_nz
    · exact hcoeff_ge k (by omega)

/-- Truncated-logarithm / truncated-exponential inversion modulo `X^p` in `(ZMod p)[X]`:
for any `U(0) = 0`, `£_1(exp_{<p}(U)) ≡ -U (mod X^p)`. -/
theorem X_pow_p_dvd_truncLogPoly_comp_truncExpMod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {U : Polynomial (ZMod p)} (hU0 : U.coeff 0 = 0) :
    Polynomial.X ^ p ∣ ((truncLogPoly p).comp (truncExpMod p U) + U) := by
  have hp_prime : p.Prime := Fact.out
  have hXU : Polynomial.X ∣ U := Polynomial.X_dvd_iff.mpr hU0
  set E_U := truncExpMod p U
  set Z := E_U - 1
  have hEZ : E_U = 1 + Z := by
    unfold Z
    ring
  have hcomp_eq :
      (truncLogPoly p).comp E_U = (negTruncLogOneAdd p).comp Z := by
    have h1Z : (1 + Z : Polynomial (ZMod p)) = (1 + Polynomial.X).comp Z := by simp
    rw [hEZ, h1Z, ← Polynomial.comp_assoc, truncLogPoly_comp_one_add hp2]
  rw [hcomp_eq]
  set Q := (negTruncLogOneAdd p).comp Z + U
  have hE_U0 : E_U.coeff 0 = 1 := by
    unfold E_U
    rw [← coeff_truncExp_range_eq_truncExpMod hp_prime.pos hU0]
    simp
  have hZ0 : Z.coeff 0 = 0 := by
    unfold Z
    rw [Polynomial.coeff_sub, hE_U0]
    simp
  have hXZ : Polynomial.X ∣ Z := Polynomial.X_dvd_iff.mpr hZ0
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold Q negTruncLogOneAdd
    have hZ_ev0 : Z.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact hZ0
    have hU_ev0 : U.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact hU0
    simp only [Polynomial.eval_add, Polynomial.eval_comp, hZ_ev0, hU_ev0, add_zero,
      Polynomial.eval_neg, eval_finset_sum_poly, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : k ≠ 0 := by omega
    simp [zero_pow hk0]
  -- Show `X^{p - 1} ∣ E_U * Q'`
  have hXp1_EU_derQ : Polynomial.X ^ (p - 1) ∣ (E_U * Polynomial.derivative Q) := by
    unfold Q
    rw [map_add, Polynomial.derivative_comp, mul_add]
    have hderZ : Polynomial.derivative Z = Polynomial.derivative E_U := by
      unfold Z
      rw [map_sub, Polynomial.derivative_one, sub_zero]
    rw [hderZ]
    have hmul_comp :=
      congrArg (fun f => f.comp Z) (derivative_negTruncLogOneAdd_mul p hp2)
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp,
      Polynomial.X_comp, Polynomial.sub_comp, Polynomial.pow_comp] at hmul_comp
    rw [← hEZ] at hmul_comp
    have hrew1 :
        E_U * (Polynomial.derivative E_U *
            (Polynomial.derivative (negTruncLogOneAdd p)).comp Z) +
          E_U * Polynomial.derivative U =
        (E_U * (Polynomial.derivative (negTruncLogOneAdd p)).comp Z) *
            Polynomial.derivative E_U +
          E_U * Polynomial.derivative U := by
      ring
    rw [hrew1, hmul_comp, derivative_truncExpMod p U]
    have hrew2 :
        (Z ^ (p - 1) - 1) *
            ((E_U - Polynomial.C ((((p - 1)! : ZMod p))⁻¹) * U ^ (p - 1)) *
              Polynomial.derivative U) +
          E_U * Polynomial.derivative U =
        Z ^ (p - 1) *
            ((E_U - Polynomial.C ((((p - 1)! : ZMod p))⁻¹) * U ^ (p - 1)) *
              Polynomial.derivative U) +
          U ^ (p - 1) *
            (Polynomial.C ((((p - 1)! : ZMod p))⁻¹) * Polynomial.derivative U) := by
      ring
    rw [hrew2]
    exact dvd_add
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXZ (p - 1)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXU (p - 1)) _)
  -- Since `E_U.coeff 0 = 1`, deduce `(Polynomial.derivative Q).coeff j = 0` for all `j < p - 1`
  have hderQ_lt : ∀ j < p - 1, (Polynomial.derivative Q).coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj_lt
      have hprod0 := (Polynomial.X_pow_dvd_iff.mp hXp1_EU_derQ) j hj_lt
      rw [Polynomial.coeff_mul] at hprod0
      have h0j_mem : (0, j) ∈ Finset.antidiagonal j :=
        Finset.mem_antidiagonal.mpr (zero_add j)
      rw [← Finset.add_sum_erase _ _ h0j_mem, hE_U0, one_mul] at hprod0
      have herase0 :
          ∑ x ∈ (Finset.antidiagonal j).erase (0, j),
            E_U.coeff x.1 * (Polynomial.derivative Q).coeff x.2 = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hmem⟩
        have hx_sum := Finset.mem_antidiagonal.mp hmem
        have hx2_lt : x.2 < j := by
          rcases x with ⟨x1, x2⟩
          have : x1 ≠ 0 := fun h => hne (by ext <;> omega)
          omega
        rw [ih x.2 hx2_lt (by omega), mul_zero]
      rw [herase0, add_zero] at hprod0
      exact hprod0
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact hQ0
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
    have hdj := hderQ_lt j (by omega)
    rw [Polynomial.coeff_derivative] at hdj
    have hj1_nz : ((j : ZMod p) + 1) ≠ 0 := by
      have hcast : ((j : ZMod p) + 1) = (((j + 1 : ℕ) : ZMod p)) := by simp
      rw [hcast]
      intro hz
      have hdvd : p ∣ (j + 1) := (ZMod.natCast_eq_zero_iff (j + 1) p).mp hz
      exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.succ_pos j) hdvd) hk
    exact (mul_eq_zero.mp hdj).resolve_right hj1_nz

/-- **Equation `(12)`** (`AH.tex` `eq:conj_G_D`, Demystifying `ρ(X)`):
`£_1(G(X)) ≡ -w_p X - ρ(X) (mod X^p)` in `(ZMod p)⟦X⟧`. -/
theorem eq_conj_G_D {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      (Polynomial.aeval (G p) (truncLogPoly p) -
        (-(↑(expArgPoly p) : PowerSeries (ZMod p)))) := by
  set E_pos := truncExpMod p (expArgPoly p)
  have hG_pos : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣ (G p - ↑E_pos) :=
    G_sub_truncExp_rho_dvd hp2
  have haeval_sub :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
        (Polynomial.aeval (G p) (truncLogPoly p) -
          Polynomial.aeval (↑E_pos : PowerSeries (ZMod p)) (truncLogPoly p)) := by
    unfold truncLogPoly
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow,
      Polynomial.aeval_X, ← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_trans hG_pos (sub_dvd_pow_sub_pow _ _ k)) _
  have haeval_coe :
      Polynomial.aeval (↑E_pos : PowerSeries (ZMod p)) (truncLogPoly p) =
        (((truncLogPoly p).comp E_pos : Polynomial (ZMod p)) : PowerSeries (ZMod p)) := by
    unfold truncLogPoly
    rw [map_sum, Polynomial.sum_comp, coe_sum_poly_toPowerSeries]
    apply Finset.sum_congr rfl
    intro k _
    simp
  rw [haeval_coe] at haeval_sub
  have hpoly := X_pow_p_dvd_truncLogPoly_comp_truncExpMod hp2 (expArgPoly_coeff_zero p)
  have hps := poly_X_pow_dvd_toPowerSeries hpoly
  rw [Polynomial.coe_add] at hps
  have hcomb := dvd_add haeval_sub hps
  convert hcomb using 1
  ring

/-- **Equation `(10)`** (`AH.tex` `eq:conj_G_C`):
`X (d/dX) £_1(G(X)) ≡ -w_p X + γ(X) (mod X^p)` in `(ZMod p)⟦X⟧`. -/
theorem eq_conj_G_C {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      ((PowerSeries.X : PowerSeries (ZMod p)) *
          PowerSeries.derivative (Polynomial.aeval (G p) (truncLogPoly p)) -
        ((-(Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X) + gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p))) := by
  have hp_prime : p.Prime := Fact.out
  have hD := X_pow_dvd_X_mul_derivative_of_X_pow_dvd hp_prime.pos (eq_conj_G_D hp2)
  have hterm :
      (PowerSeries.X : PowerSeries (ZMod p)) * ↑(Polynomial.derivative (expArgPoly p)) =
        ((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p)) := by
    rw [← Polynomial.coe_X, ← Polynomial.coe_mul, X_mul_derivative_expArgPoly p]
  have hneg_coe :
      -(((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p))) =
      ((-(Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X) + gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p)) := by
    rw [← Polynomial.coe_neg]
    congr 1
    ring
  rw [map_sub, map_neg, PowerSeries.derivative_coe, mul_sub, mul_neg, hterm, hneg_coe] at hD
  exact hD

/-! ### Explicit Closed-Form Polynomial Formulas for `a_{2p} .. a_{9p}` via Equation `(9)` -/

/-- Coefficient recurrence from Equation `(9)` for `1 ≤ n < p`:
`n * (-1)^n * a_{n p} = -a_p * (-1)^{n - 1} * a_{(n - 1) p} + ∑_{k=2}^n (B_{p - k} / k) * (-1)^{n - k} * a_{(n - k) p}`. -/
theorem G_coeff_linear_recurrence {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {n : ℕ} (hn1 : 1 ≤ n) (hnp : n < p) :
    (n : ZMod p) * ((-1 : ZMod p) ^ n * a p (n * p)) =
      -(a p p) * ((-1 : ZMod p) ^ (n - 1) * a p ((n - 1) * p)) +
        ∑ k ∈ Finset.Ico 2 (n + 1),
          (bernoulliMod p (p - k) * ((k : ZMod p))⁻¹) *
            ((-1 : ZMod p) ^ (n - k) * a p ((n - k) * p)) := by
  have hdvd := eq_conj_gamma_B hp2
  have hc0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) n hnp
  rw [map_sub, sub_eq_zero] at hc0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hLHS :
      PowerSeries.coeff (m + 1)
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p)) =
      (((m + 1 : ℕ) : ZMod p)) * ((-1 : ZMod p) ^ (m + 1) * a p ((m + 1) * p)) := by
    rw [coeff_succ_X_mul_ps, PowerSeries.coeff_derivative]
    unfold G
    rw [PowerSeries.coeff_mk, Nat.cast_succ]
    ring
  rw [hLHS, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc0
  rw [hc0]
  have hrange :
      Finset.range (m + 1 + 1) = insert 0 (insert 1 (Finset.Ico 2 (m + 1 + 1))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hW_coeff : ∀ k : ℕ,
      PowerSeries.coeff k
        (((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p))) =
      if k = 0 then 0
      else if k = 1 then -(a p p)
      else if k < p then bernoulliMod p (p - k) * ((k : ZMod p))⁻¹
      else 0 := by
    intro k
    rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      gammaPoly_eq_neg_sum p, Polynomial.coeff_neg, sub_neg_eq_add, coeff_sum_Ico_C_mul_X_pow]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · by_cases hk1 : k = 1
      · subst hk1
        simp [a_prime_eq_neg_wilsonQuotient p]
      · have hk2 : 2 ≤ k := by omega
        by_cases hkp : k < p
        · simp [hk0, hk1, hk2, hkp]
        · simp [hk0, hk1, hkp]
  rw [hW_coeff 0, ite_eq_left rfl, zero_mul, zero_add, hW_coeff 1]
  simp only [one_ne_zero, ↓reduceIte]
  unfold G
  rw [PowerSeries.coeff_mk]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hkp : k < p := by omega
  rw [hW_coeff k, ite_eq_right hk0, ite_eq_right hk1, ite_eq_left hkp, PowerSeries.coeff_mk]

theorem zmod_nat_ne_zero_of_lt {p k : ℕ} [Fact p.Prime] (hk0 : k ≠ 0) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro hz
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
  exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd) hkp

/-- Explicit closed form `a_{2p} = a_p^2 / 2` for `p > 3` (`AH.tex` Remark 3). -/
theorem a_two_p {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    a p (2 * p) = (a p p) ^ 2 * ((2 : ZMod p))⁻¹ := by
  have hp2 : p ≠ 2 := by omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 2) (by decide) (by omega)
  have hIco2 : Finset.Ico 2 3 = {2} := by decide
  have hodd_p2 : Odd (p - 2) := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  rw [hIco2, Finset.sum_singleton, bernoulliMod_eq_zero_of_odd hodd_p2 (by omega)] at hrec
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have hsub1 : 2 - 1 = 1 := rfl
  rw [hsub1, one_mul] at hrec
  simp only [Nat.cast_ofNat, zero_mul, add_zero] at hrec
  apply mul_left_cancel₀ h2
  calc (2 : ZMod p) * a p (2 * p)
    _ = (2 : ZMod p) * ((-1 : ZMod p) ^ 2 * a p (2 * p)) := by ring
    _ = -(a p p) * ((-1 : ZMod p) ^ 1 * a p p) := hrec
    _ = (2 : ZMod p) * ((a p p) ^ 2 * ((2 : ZMod p))⁻¹) := by
      field_simp [h2]

/-- Explicit closed form `a_{3p} = a_p^3 / 6 - B_{p - 3} / 9` for `p > 3` (`AH.tex` Section 3). -/
theorem a_three_p {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    a p (3 * p) =
      (a p p) ^ 3 * ((6 : ZMod p))⁻¹ - bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ := by
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
    omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 3) (by decide) (by omega)
  have hIco : Finset.Ico 2 4 = insert 2 {3} := by decide
  have hodd_p2 : Odd (p - 2) := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega), a_two_p hp] at hrec
  simp only [Nat.sub_self, pow_zero, zero_mul, a_zero, mul_one, zero_add] at hrec
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = (2 : ZMod p) * (3 : ZMod p) := by norm_num
    rw [this]
    exact mul_ne_zero h2 h3
  have h9 : (9 : ZMod p) ≠ 0 := by
    have : (9 : ZMod p) = (3 : ZMod p) * (3 : ZMod p) := by norm_num
    rw [this]
    exact mul_ne_zero h3 h3
  apply mul_left_cancel₀ (neg_ne_zero.mpr h3)
  have hLHS : -(3 : ZMod p) * a p (3 * p) =
      ((3 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 3 * a p (3 * p)) := by
    push_cast
    ring
  rw [hLHS, hrec]
  push_cast
  have h6_eq : (6 : ZMod p) = 2 * 3 := by norm_num
  have h9_eq : (9 : ZMod p) = 3 * 3 := by norm_num
  rw [h6_eq, h9_eq]
  field_simp [h2, h3]
  ring

/-- Explicit closed form `a_{4p} = a_p^4 / 24 - (B_{p - 3} / 9) a_p` for `p > 5`
(`AH.tex` Section 3). -/
theorem a_four_p {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    a p (4 * p) =
      (a p p) ^ 4 * ((24 : ZMod p))⁻¹ -
        bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ * a p p := by
  have hp2 : p ≠ 2 := by omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 4) (by decide) (by omega)
  have hIco : Finset.Ico 2 5 = insert 2 (insert 3 {4}) := by decide
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd_p2 : Odd (p - 2) := by
    rcases hodd_p with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  have hodd_p4 : Odd (p - 4) := by
    rcases hodd_p with ⟨m, hm⟩
    exact ⟨m - 2, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p4 (by omega),
    a_three_p (by omega)] at hrec
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  apply mul_left_cancel₀ h4
  have hLHS : (4 : ZMod p) * a p (4 * p) =
      ((4 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 4 * a p (4 * p)) := by
    push_cast
    ring
  rw [hLHS, hrec, show (4 - 3) * p = p from one_mul p, show 4 - 3 = 1 from rfl]
  simp only [Nat.sub_self, pow_zero, zero_mul, a_zero, mul_one, add_zero, zero_add]
  push_cast
  have h6_eq : (6 : ZMod p) = 2 * 3 := by norm_num
  have h9_eq : (9 : ZMod p) = 3 * 3 := by norm_num
  have h24_eq : (24 : ZMod p) = 2 * 2 * 2 * 3 := by norm_num
  have h4_eq : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h6_eq, h9_eq, h24_eq, h4_eq]
  field_simp [h2, h3]
  ring

/-- Explicit closed form `a_{5p} = a_p^5 / 120 - (B_{p - 3} / 9) a_{2p} - B_{p - 5} / 25` for `p > 5`
(`AH.tex` Section 3). -/
theorem a_five_p {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    a p (5 * p) =
      (a p p) ^ 5 * ((120 : ZMod p))⁻¹ -
        bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ * a p (2 * p) -
        bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹ := by
  have hp2 : p ≠ 2 := by omega
  have hp7 : 7 ≤ p := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
    omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 5) (by decide) (by omega)
  have hIco : Finset.Ico 2 6 = insert 2 (insert 3 (insert 4 {5})) := by decide
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd_p2 : Odd (p - 2) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hodd_p4 : Odd (p - 4) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p4 (by omega),
    a_four_p hp, a_two_p (by omega)] at hrec
  rw [a_two_p (by omega)]
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 5) (by decide) (by omega)
  apply mul_left_cancel₀ (neg_ne_zero.mpr h5)
  have hLHS : -(5 : ZMod p) * a p (5 * p) =
      ((5 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 5 * a p (5 * p)) := by
    push_cast
    ring
  rw [hLHS, hrec]
  simp only [Nat.sub_self, pow_zero, zero_mul, a_zero, mul_one, zero_add]
  push_cast
  have h9_eq : (9 : ZMod p) = 3 * 3 := by norm_num
  have h24_eq : (24 : ZMod p) = 2 * 2 * 2 * 3 := by norm_num
  have h25_eq : (25 : ZMod p) = 5 * 5 := by norm_num
  have h120_eq : (120 : ZMod p) = 2 * 2 * 2 * 3 * 5 := by norm_num
  rw [h9_eq, h24_eq, h25_eq, h120_eq]
  field_simp [h2, h3, h5]
  ring

/-- Explicit closed form
`a_{6p} = a_p^6 / 720 - (B_{p-3}/9) a_{3p} - (B_{p-5}/25) a_p - B_{p-3}^2 / (2 * 81)`
for `p > 7` (`AH.tex` Section 3). -/
theorem a_six_p {p : ℕ} [Fact p.Prime] (hp : 7 < p) :
    a p (6 * p) =
      (a p p) ^ 6 * ((720 : ZMod p))⁻¹ -
        bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ * a p (3 * p) -
        bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹ * a p p -
        (bernoulliMod p (p - 3)) ^ 2 * ((162 : ZMod p))⁻¹ := by
  have hp2 : p ≠ 2 := by omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 6) (by decide) (by omega)
  have hIco : Finset.Ico 2 7 = insert 2 (insert 3 (insert 4 (insert 5 {6}))) := by decide
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd_p2 : Odd (p - 2) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hodd_p4 : Odd (p - 4) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
  have hodd_p6 : Odd (p - 6) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 3, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p4 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p6 (by omega),
    a_five_p (by omega), a_three_p (by omega), a_two_p (by omega)] at hrec
  rw [a_three_p (by omega)]
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 5) (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  apply mul_left_cancel₀ h6
  have hLHS : (6 : ZMod p) * a p (6 * p) =
      ((6 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 6 * a p (6 * p)) := by
    push_cast
    ring
  rw [hLHS, hrec, show (6 - 5) * p = p from one_mul p, show 6 - 5 = 1 from rfl]
  simp only [Nat.sub_self, pow_zero, zero_mul, a_zero, mul_one, add_zero, zero_add]
  push_cast
  have h6_eq : (6 : ZMod p) = 2 * 3 := by norm_num
  have h9_eq : (9 : ZMod p) = 3 * 3 := by norm_num
  have h25_eq : (25 : ZMod p) = 5 * 5 := by norm_num
  have h120_eq : (120 : ZMod p) = 2 * 2 * 2 * 3 * 5 := by norm_num
  have h162_eq : (162 : ZMod p) = 2 * 3 * 3 * 3 * 3 := by norm_num
  have h720_eq : (720 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 := by norm_num
  rw [h6_eq, h9_eq, h25_eq, h120_eq, h162_eq, h720_eq]
  field_simp [h2, h3, h5]
  ring

/-- **Unconditional Proof of Avitabile–Mattarei's `a_{7p}` Formula** (`AH.tex` Section 3, line 417):
for every prime `p > 7`,
`a_{7p} = a_p^7 / 7! - (B_{p-3}/9) a_{4p} - (B_{p-5}/25) a_{2p} - (B_{p-3}^2 / (2 * 81)) a_p - B_{p-7} / 49`. -/
theorem a_seven_p {p : ℕ} [Fact p.Prime] (hp : 7 < p) :
    a p (7 * p) =
      (a p p) ^ 7 * ((5040 : ZMod p))⁻¹ -
        bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ * a p (4 * p) -
        bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹ * a p (2 * p) -
        (bernoulliMod p (p - 3)) ^ 2 * ((162 : ZMod p))⁻¹ * a p p -
        bernoulliMod p (p - 7) * ((49 : ZMod p))⁻¹ := by
  have hp2 : p ≠ 2 := by omega
  have hp11 : 11 ≤ p := by
    have hp9 : 9 ≤ p := by
      rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
      omega
    by_cases h9 : p = 9
    · exfalso
      have hpr : (9 : ℕ).Prime := h9 ▸ (Fact.out : p.Prime)
      revert hpr
      decide
    · rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
      omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 7) (by decide) (by omega)
  have hIco : Finset.Ico 2 8 = insert 2 (insert 3 (insert 4 (insert 5 (insert 6 {7})))) := by decide
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd_p2 : Odd (p - 2) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hodd_p4 : Odd (p - 4) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
  have hodd_p6 : Odd (p - 6) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 3, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p4 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p6 (by omega),
    a_six_p hp, a_four_p (by omega), a_three_p (by omega), a_two_p (by omega)] at hrec
  rw [a_four_p (by omega), a_two_p (by omega)]
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 5) (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 7) (by decide) (by omega)
  apply mul_left_cancel₀ (neg_ne_zero.mpr h7)
  have hLHS : -(7 : ZMod p) * a p (7 * p) =
      ((7 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 7 * a p (7 * p)) := by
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
  have h162_eq : (162 : ZMod p) = 2 * 3 * 3 * 3 * 3 := by norm_num
  have h720_eq : (720 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 := by norm_num
  have h5040_eq : (5040 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 := by norm_num
  rw [h6_eq, h9_eq, h24_eq, h25_eq, h49_eq, h162_eq, h720_eq, h5040_eq]
  field_simp [h2, h3, h5, h7]
  ring

/-- Explicit closed form for `a_{8p}` (`p > 9`, i.e., `p ≥ 11`):
`a_{8p} = a_p^8 / 8! - (B_{p-3}/9) a_{5p} - (B_{p-5}/25) a_{3p} - (B_{p-7}/49) a_p`
`- (B_{p-3}^2 / (2 * 81)) a_{2p} - (B_{p-3}/9)(B_{p-5}/25)`. -/
theorem a_eight_p {p : ℕ} [Fact p.Prime] (hp : 9 < p) :
    a p (8 * p) =
      (a p p) ^ 8 * ((40320 : ZMod p))⁻¹ -
        bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ * a p (5 * p) -
        bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹ * a p (3 * p) -
        bernoulliMod p (p - 7) * ((49 : ZMod p))⁻¹ * a p p -
        (bernoulliMod p (p - 3)) ^ 2 * ((162 : ZMod p))⁻¹ * a p (2 * p) -
        (bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹) *
          (bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹) := by
  have hp2 : p ≠ 2 := by omega
  have hp11 : 11 ≤ p := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
    omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 8) (by decide) (by omega)
  have hIco : Finset.Ico 2 9 =
      insert 2 (insert 3 (insert 4 (insert 5 (insert 6 (insert 7 {8}))))) := by decide
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd_p2 : Odd (p - 2) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hodd_p4 : Odd (p - 4) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
  have hodd_p6 : Odd (p - 6) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 3, by omega⟩
  have hodd_p8 : Odd (p - 8) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 4, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p4 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p6 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p8 (by omega),
    a_seven_p (by omega), a_five_p (by omega), a_four_p (by omega),
    a_three_p (by omega), a_two_p (by omega)] at hrec
  rw [a_five_p (by omega), a_three_p (by omega), a_two_p (by omega)]
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 5) (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 7) (by decide) (by omega)
  have h8 : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  apply mul_left_cancel₀ h8
  have hLHS : (8 : ZMod p) * a p (8 * p) =
      ((8 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 8 * a p (8 * p)) := by
    push_cast
    ring
  rw [hLHS, hrec, show (8 - 7) * p = p from one_mul p, show 8 - 7 = 1 from rfl]
  simp only [Nat.sub_self, pow_zero, zero_mul, a_zero, mul_one, add_zero, zero_add]
  push_cast
  have h6_eq : (6 : ZMod p) = 2 * 3 := by norm_num
  have h8_eq : (8 : ZMod p) = 2 * 2 * 2 := by norm_num
  have h9_eq : (9 : ZMod p) = 3 * 3 := by norm_num
  have h24_eq : (24 : ZMod p) = 2 * 2 * 2 * 3 := by norm_num
  have h25_eq : (25 : ZMod p) = 5 * 5 := by norm_num
  have h49_eq : (49 : ZMod p) = 7 * 7 := by norm_num
  have h120_eq : (120 : ZMod p) = 2 * 2 * 2 * 3 * 5 := by norm_num
  have h162_eq : (162 : ZMod p) = 2 * 3 * 3 * 3 * 3 := by norm_num
  have h5040_eq : (5040 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 := by norm_num
  have h40320_eq : (40320 : ZMod p) = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 := by norm_num
  rw [h6_eq, h8_eq, h9_eq, h24_eq, h25_eq, h49_eq, h120_eq, h162_eq, h5040_eq, h40320_eq]
  field_simp [h2, h3, h5, h7]
  ring

/-- **New Explicit Closed-Form Formula for `a_{9p}`** (`p > 9`, i.e., `p ≥ 11`), extending the
Avitabile–Mattarei sequence `a_{3p}, a_{5p}, a_{7p}` to `a_{9p}`:
`a_{9p} = a_p^9 / 9! - (B_{p-3}/9) a_{6p} - (B_{p-5}/25) a_{4p} - (B_{p-7}/49) a_{2p}`
`         - (B_{p-3}^2 / (2 * 81)) a_{3p} - (B_{p-3}/9)(B_{p-5}/25) a_p`
`         - B_{p-3}^3 / (6 * 9^3) - B_{p-9} / 81`. -/
theorem a_nine_p {p : ℕ} [Fact p.Prime] (hp : 9 < p) :
    a p (9 * p) =
      (a p p) ^ 9 * ((362880 : ZMod p))⁻¹ -
        bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹ * a p (6 * p) -
        bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹ * a p (4 * p) -
        bernoulliMod p (p - 7) * ((49 : ZMod p))⁻¹ * a p (2 * p) -
        (bernoulliMod p (p - 3)) ^ 2 * ((162 : ZMod p))⁻¹ * a p (3 * p) -
        (bernoulliMod p (p - 3) * ((9 : ZMod p))⁻¹) *
          (bernoulliMod p (p - 5) * ((25 : ZMod p))⁻¹) * a p p -
        (bernoulliMod p (p - 3)) ^ 3 * ((4374 : ZMod p))⁻¹ -
        bernoulliMod p (p - 9) * ((81 : ZMod p))⁻¹ := by
  have hp2 : p ≠ 2 := by omega
  have hp11 : 11 ≤ p := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m, hm⟩
    omega
  have hrec := G_coeff_linear_recurrence hp2 (n := 9) (by decide) (by omega)
  have hIco : Finset.Ico 2 10 =
      insert 2 (insert 3 (insert 4 (insert 5 (insert 6 (insert 7 (insert 8 {9})))))) := by decide
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd_p2 : Odd (p - 2) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hodd_p4 : Odd (p - 4) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
  have hodd_p6 : Odd (p - 6) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 3, by omega⟩
  have hodd_p8 : Odd (p - 8) := by rcases hodd_p with ⟨m, hm⟩; exact ⟨m - 4, by omega⟩
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    bernoulliMod_eq_zero_of_odd hodd_p2 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p4 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p6 (by omega),
    bernoulliMod_eq_zero_of_odd hodd_p8 (by omega),
    a_eight_p hp, a_six_p (by omega), a_five_p (by omega), a_four_p (by omega),
    a_three_p (by omega), a_two_p (by omega)] at hrec
  rw [a_six_p (by omega), a_four_p (by omega), a_three_p (by omega), a_two_p (by omega)]
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 5) (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 7) (by decide) (by omega)
  have h9 : (9 : ZMod p) ≠ 0 := by
    have : (9 : ZMod p) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  apply mul_left_cancel₀ (neg_ne_zero.mpr h9)
  have hLHS : -(9 : ZMod p) * a p (9 * p) =
      ((9 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ 9 * a p (9 * p)) := by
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
  have h162_eq : (162 : ZMod p) = 2 * 3 * 3 * 3 * 3 := by norm_num
  have h720_eq : (720 : ZMod p) = 2 * 2 * 2 * 2 * 3 * 3 * 5 := by norm_num
  have h4374_eq : (4374 : ZMod p) = 2 * 3 * 3 * 3 * 3 * 3 * 3 * 3 := by norm_num
  have h40320_eq : (40320 : ZMod p) = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 5 * 7 := by norm_num
  have h362880_eq : (362880 : ZMod p) =
      2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 * 7 := by norm_num
  rw [h6_eq, h9_eq, h24_eq, h25_eq, h49_eq, h81_eq, h120_eq, h162_eq, h720_eq,
    h4374_eq, h40320_eq, h362880_eq]
  field_simp [h2, h3, h5, h7]
  ring

end ArtinHasseBernoulli

end
