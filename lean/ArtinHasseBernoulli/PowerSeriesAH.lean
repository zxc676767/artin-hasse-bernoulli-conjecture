module

public import ArtinHasseBernoulli.ZLocal
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# The Genuine Artin–Hasse Exponential Series and Unconditional `p`-Integrality

This module defines the genuine Artin–Hasse formal power series
`AH_p(X) = exp(∑_{i=0}^∞ X^{p^i} / p^i) ∈ ℚ⟦X⟧` using Mathlib's `PowerSeries.exp ℚ` and
`PowerSeries.subst`, proves:
1. the Kanesaka–Sekiguchi differential recursion `n u_n = ∑_{p^i ≤ n} u_{n - p^i}` (`u_0 = 1`),
2. the general combinatorial multinomial expansion for `u_n` (`n < p^{M+1}`) and the `< p^2` /
   `r p` formulas,
3. the Dieudonné–Dwork functional equation `AH_p(X)^p = AH_p(X^p) exp(p X)` and from it the
   **100% unconditional `p`-integrality** `u p n ∈ ZLocal p` for ALL `n ∈ ℕ`,
4. the genuine modulo-`p` Artin–Hasse series `Ep p ∈ (ZMod p)⟦X⟧` (`a_n = u_n mod p`), its
   subsequence series `G p = ∑_{n≥0} (-1)^n a_{n p} X^n`, `a_p = -w_p`, and `E_p(X) E_p(-X) = 1`
   for odd primes `p`.
-/

namespace ArtinHasseBernoulli

open Finset Nat

/-- Helper: constant coefficient of `f.subst g` in `ℚ⟦X⟧` when `g.constantCoeff = 0`. -/
theorem constantCoeff_subst_zero {g : PowerSeries ℚ}
    (hg : PowerSeries.constantCoeff g = 0) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (f.subst g) = PowerSeries.constantCoeff f := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsub,
    finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hg, zero_pow hd, smul_zero]

/-- Helper: for `1 < p` and `n ≥ 1`, `n` is a power of `p` iff `p ^ Nat.log p n = n`. -/
theorem exists_pow_eq_iff_pow_log_eq {p n : ℕ} (hp : 1 < p) (_ : n ≠ 0) :
    (∃ i : ℕ, p ^ i = n) ↔ p ^ Nat.log p n = n := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [Nat.log_pow hp]
  · intro h
    exact ⟨Nat.log p n, h⟩

/-- The logarithmic exponent series `L_p(X) = ∑_{i=0}^∞ X^{p^i} / p^i ∈ ℚ⟦X⟧` of the Artin–Hasse
exponential. -/
noncomputable def artinHasseLog (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else if p ^ Nat.log p n = n then ((p : ℚ) ^ Nat.log p n)⁻¹
    else 0

theorem coeff_artinHasseLog (p n : ℕ) :
    PowerSeries.coeff n (artinHasseLog p) =
      if n = 0 then 0
      else if p ^ Nat.log p n = n then ((p : ℚ) ^ Nat.log p n)⁻¹
      else 0 :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_artinHasseLog (p : ℕ) :
    PowerSeries.constantCoeff (artinHasseLog p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_artinHasseLog]
  simp

theorem hasSubst_artinHasseLog (p : ℕ) : PowerSeries.HasSubst (artinHasseLog p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_artinHasseLog p)

theorem coeff_artinHasseLog_pow {p : ℕ} (hp : 1 < p) (i : ℕ) :
    PowerSeries.coeff (p ^ i) (artinHasseLog p) = ((p : ℚ) ^ i)⁻¹ := by
  have hne : p ^ i ≠ 0 := pow_ne_zero i (by omega)
  rw [coeff_artinHasseLog, ite_eq_right hne, Nat.log_pow hp, ite_eq_left rfl]

/-- The genuine Artin–Hasse formal power series
`AH_p(X) = exp(∑_{i=0}^∞ X^{p^i} / p^i) ∈ ℚ⟦X⟧`. -/
noncomputable def artinHasseSeries (p : ℕ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (artinHasseLog p)

/-- The `n`-th rational coefficient `u_n` of the Artin–Hasse exponential series `AH_p(X)`. -/
noncomputable def u (p n : ℕ) : ℚ :=
  PowerSeries.coeff n (artinHasseSeries p)

@[simp]
theorem constantCoeff_artinHasseSeries (p : ℕ) :
    PowerSeries.constantCoeff (artinHasseSeries p) = 1 := by
  unfold artinHasseSeries
  rw [constantCoeff_subst_zero (constantCoeff_artinHasseLog p), PowerSeries.constantCoeff_exp]

@[simp]
theorem u_zero (p : ℕ) : u p 0 = 1 := by
  unfold u
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_artinHasseSeries]

/-! ### First-Order Linear ODE Uniqueness and Exponential Addition Law in `ℚ⟦X⟧` -/

theorem eq_zero_of_derivative_eq_mul {f h : PowerSeries ℚ}
    (hd : PowerSeries.derivative f = f * h)
    (hc : PowerSeries.constantCoeff f = 0) : f = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hcoeff := congrArg (PowerSeries.coeff m) hd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hcoeff
      rw [map_zero]
      have hsum : ∑ p ∈ Finset.antidiagonal m,
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 h = 0 := by
        apply Finset.sum_eq_zero
        intro p hp_mem
        have hp1 : p.1 < m + 1 := by
          have := Finset.mem_antidiagonal.mp hp_mem
          omega
        have hz : PowerSeries.coeff p.1 f = 0 := by simpa using ih p.1 hp1
        rw [hz, zero_mul]
      rw [hsum] at hcoeff
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hcoeff).resolve_right hm1

theorem eq_of_derivative_eq_mul {f₁ f₂ h : PowerSeries ℚ}
    (hd₁ : PowerSeries.derivative f₁ = f₁ * h)
    (hd₂ : PowerSeries.derivative f₂ = f₂ * h)
    (hc : PowerSeries.constantCoeff f₁ = PowerSeries.constantCoeff f₂) : f₁ = f₂ := by
  have hsub : f₁ - f₂ = 0 := by
    apply eq_zero_of_derivative_eq_mul (h := h)
    · rw [map_sub, hd₁, hd₂, sub_mul]
    · rw [map_sub, hc, sub_self]
  exact sub_eq_zero.mp hsub

theorem derivative_exp_subst {g : PowerSeries ℚ} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.derivative ((PowerSeries.exp ℚ).subst g) =
      ((PowerSeries.exp ℚ).subst g) * PowerSeries.derivative g := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]

/-- Functional equation `exp(g₁ + g₂) = exp(g₁) * exp(g₂)` for formal power series with zero
constant term. -/
theorem exp_subst_add {g₁ g₂ : PowerSeries ℚ}
    (hg₁ : PowerSeries.constantCoeff g₁ = 0) (hg₂ : PowerSeries.constantCoeff g₂ = 0) :
    (PowerSeries.exp ℚ).subst (g₁ + g₂) =
      (PowerSeries.exp ℚ).subst g₁ * (PowerSeries.exp ℚ).subst g₂ := by
  have hg12 : PowerSeries.constantCoeff (g₁ + g₂) = 0 := by simp [hg₁, hg₂]
  apply eq_of_derivative_eq_mul (h := PowerSeries.derivative (g₁ + g₂))
  · exact derivative_exp_subst hg12
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_exp_subst hg₁,
      derivative_exp_subst hg₂, map_add]
    ring
  · rw [constantCoeff_subst_zero hg12, map_mul,
      constantCoeff_subst_zero hg₁, constantCoeff_subst_zero hg₂,
      PowerSeries.constantCoeff_exp, mul_one]

theorem exp_subst_zero : (PowerSeries.exp ℚ).subst (0 : PowerSeries ℚ) = 1 := by
  apply eq_of_derivative_eq_mul (h := 0)
  · rw [derivative_exp_subst (by simp), map_zero, mul_zero]
  · simp
  · rw [constantCoeff_subst_zero (by simp), PowerSeries.constantCoeff_exp, map_one]

theorem exp_subst_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    (PowerSeries.exp ℚ).subst (∑ i ∈ s, f i) =
      ∏ i ∈ s, (PowerSeries.exp ℚ).subst (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [exp_subst_zero]
  | insert a s ha ih =>
    have ha0 : PowerSeries.constantCoeff (f a) = 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : PowerSeries.constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero hs0
    rw [Finset.sum_insert ha, Finset.prod_insert ha, exp_subst_add ha0 hsum0, ih hs0]

theorem exp_subst_nsmul {g : PowerSeries ℚ} (hg : PowerSeries.constantCoeff g = 0) (k : ℕ) :
    ((PowerSeries.exp ℚ).subst g) ^ k = (PowerSeries.exp ℚ).subst ((k : ℚ) • g) := by
  induction k with
  | zero => simp [exp_subst_zero]
  | succ m ih =>
    have hm0 : PowerSeries.constantCoeff ((m : ℚ) • g) = 0 := by simp [hg]
    rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, exp_subst_add hm0 hg]

/-- If `g₁` and `g₂` have zero constant term and agree on all coefficients `< N`, then
`exp(g₁)` and `exp(g₂)` agree on all coefficients `< N`. -/
theorem coeff_exp_subst_congr {g₁ g₂ : PowerSeries ℚ}
    (hg₁ : PowerSeries.constantCoeff g₁ = 0) (hg₂ : PowerSeries.constantCoeff g₂ = 0)
    {N : ℕ} (hagree : ∀ k < N, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    ∀ k < N, PowerSeries.coeff k ((PowerSeries.exp ℚ).subst g₁) =
      PowerSeries.coeff k ((PowerSeries.exp ℚ).subst g₂) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_subst_zero hg₁, constantCoeff_subst_zero hg₂]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
      have hd1 := congrArg (PowerSeries.coeff m) (derivative_exp_subst hg₁)
      have hd2 := congrArg (PowerSeries.coeff m) (derivative_exp_subst hg₂)
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hd1 hd2
      have hsum_eq :
          ∑ p ∈ Finset.antidiagonal m,
            PowerSeries.coeff p.1 ((PowerSeries.exp ℚ).subst g₁) *
              PowerSeries.coeff p.2 (PowerSeries.derivative g₁) =
          ∑ p ∈ Finset.antidiagonal m,
            PowerSeries.coeff p.1 ((PowerSeries.exp ℚ).subst g₂) *
              PowerSeries.coeff p.2 (PowerSeries.derivative g₂) := by
        apply Finset.sum_congr rfl
        intro p hp_mem
        have hp_sum := Finset.mem_antidiagonal.mp hp_mem
        have hp1 : p.1 < m + 1 := by omega
        have hp2 : p.2 + 1 < N := by omega
        rw [ih p.1 hp1 (by omega), PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
          hagree (p.2 + 1) hp2]
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ hm1
      rw [hd1, hd2, hsum_eq]

/-! ### Kanesaka–Sekiguchi Differential Recursion (Equation (3)) -/

theorem artinHasseSeries_derivative (p : ℕ) :
    PowerSeries.derivative (artinHasseSeries p) =
      artinHasseSeries p * PowerSeries.derivative (artinHasseLog p) :=
  derivative_exp_subst (constantCoeff_artinHasseLog p)

theorem coeff_derivative_artinHasseLog {p : ℕ} (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.derivative (artinHasseLog p)) =
      if p ^ Nat.log p (m + 1) = m + 1 then 1 else 0 := by
  rw [PowerSeries.coeff_derivative, coeff_artinHasseLog]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  split_ifs with hlog
  · have hcast : ((p : ℚ) ^ Nat.log p (m + 1)) = ((m : ℚ) + 1) := by
      exact_mod_cast hlog
    have hne : ((p : ℚ) ^ Nat.log p (m + 1)) ≠ 0 := by
      rw [hcast]
      positivity
    rw [← hcast, inv_mul_cancel₀ hne]
  · simp

/-- **Kanesaka–Sekiguchi Differential Recursion** (`AH.tex` Equation `(3)`, multiplied by `n`):
`n u_n = ∑_{i : p^i ≤ n} u_{n - p^i}` for all `n ≥ 1`. -/
theorem u_rec_kanesaka_sekiguchi_mul {p : ℕ} (hp : 1 < p) {n : ℕ} (hn : n ≠ 0) :
    (n : ℚ) * u p n =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => p ^ i ≤ n), u p (n - p ^ i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hd := congrArg (PowerSeries.coeff m) (artinHasseSeries_derivative p)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hd
  have hcast : ((m + 1 : ℕ) : ℚ) * u p (m + 1) = u p (m + 1) * ((m : ℚ) + 1) := by
    push_cast
    ring
  rw [hcast]
  change PowerSeries.coeff (m + 1) (artinHasseSeries p) * ((m : ℚ) + 1) = _
  rw [hd]
  have hfilt :
      ∑ q ∈ Finset.antidiagonal m,
        PowerSeries.coeff q.1 (artinHasseSeries p) *
          PowerSeries.coeff q.2 (PowerSeries.derivative (artinHasseLog p)) =
      ∑ q ∈ (Finset.antidiagonal m).filter (fun q => p ^ Nat.log p (q.2 + 1) = q.2 + 1),
        u p q.1 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    rw [coeff_derivative_artinHasseLog]
    unfold u
    split_ifs <;> simp
  rw [hfilt]
  symm
  refine Finset.sum_bij'
    (fun i _ => (m + 1 - p ^ i, p ^ i - 1))
    (fun q _ => Nat.log p (q.2 + 1))
    ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    have hpos : 1 ≤ p ^ i := Nat.one_le_pow i p (by omega)
    have hsub : p ^ i - 1 + 1 = p ^ i := by omega
    refine ⟨by omega, ?_⟩
    rw [hsub, Nat.log_pow hp]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
    simp only [Finset.mem_filter, Finset.mem_range]
    have hlog_le : Nat.log p (q.2 + 1) < m + 2 := by
      have h1 : Nat.log p (q.2 + 1) ≤ q.2 + 1 := Nat.log_le_self p (q.2 + 1)
      omega
    exact ⟨hlog_le, by omega⟩
  · intro i _
    have hpos : 1 ≤ p ^ i := Nat.one_le_pow i p (by omega)
    have hsub : p ^ i - 1 + 1 = p ^ i := by omega
    rw [hsub, Nat.log_pow hp]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
    rcases q with ⟨q1, q2⟩
    simp only at hq ⊢
    rw [hq.2]
    ext <;> omega
  · intro i _
    rfl

/-- **Kanesaka–Sekiguchi Differential Recursion** (`AH.tex` Equation `(3)`):
`u_n = (1 / n) ∑_{i : p^i ≤ n} u_{n - p^i}` for all `n ≥ 1`. -/
theorem u_rec_kanesaka_sekiguchi {p : ℕ} (hp : 1 < p) {n : ℕ} (hn : n ≠ 0) :
    u p n = (1 / (n : ℚ)) *
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => p ^ i ≤ n), u p (n - p ^ i) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← u_rec_kanesaka_sekiguchi_mul hp hn, one_div, inv_mul_cancel_left₀ hn0]

/-! ### Combinatorial Formula (Equation (2)) -/

theorem coeff_exp_subst_smul_X_pow (c : ℚ) {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℚ).subst (c • (PowerSeries.X ^ m : PowerSeries ℚ))) =
      if m ∣ n then c ^ (n / m) * ((n / m)! : ℚ)⁻¹ else 0 := by
  have hxm : PowerSeries.HasSubst (PowerSeries.X ^ m : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow hm
  have hcx : PowerSeries.HasSubst (c • (PowerSeries.X : PowerSeries ℚ)) :=
    PowerSeries.HasSubst.smul_X' c
  have hrew : c • (PowerSeries.X ^ m : PowerSeries ℚ) =
      (c • (PowerSeries.X : PowerSeries ℚ)).subst (PowerSeries.X ^ m : PowerSeries ℚ) := by
    rw [PowerSeries.subst_smul hxm, PowerSeries.subst_X hxm]
  rw [hrew, ← PowerSeries.subst_comp_subst_apply hcx hxm (PowerSeries.exp ℚ),
    ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_subst_X_pow hm]
  split_ifs with hdvd
  · simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  · rfl

/-- Partial sum `∑_{i=0}^{M-1} X^{p^i} / p^i ∈ ℚ⟦X⟧` of `artinHasseLog p`. -/
noncomputable def artinHasseLogTrunc (p M : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ Finset.range M, (((p : ℚ) ^ i)⁻¹) • (PowerSeries.X ^ (p ^ i) : PowerSeries ℚ)

theorem constantCoeff_artinHasseLogTrunc {p : ℕ} (hp : 1 < p) (M : ℕ) :
    PowerSeries.constantCoeff (artinHasseLogTrunc p M) = 0 := by
  unfold artinHasseLogTrunc
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hne : p ^ i ≠ 0 := pow_ne_zero i (by omega)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.coeff_X_pow, hne.symm]

theorem coeff_artinHasseLog_eq_trunc {p : ℕ} (hp : 1 < p) (M : ℕ) :
    ∀ k < p ^ M, PowerSeries.coeff k (artinHasseLog p) =
      PowerSeries.coeff k (artinHasseLogTrunc p M) := by
  intro k hk
  rw [coeff_artinHasseLog]
  unfold artinHasseLogTrunc
  rw [map_sum]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : p ^ i ≠ 0 := pow_ne_zero i (by omega)
    simp [PowerSeries.coeff_X_pow, hne.symm]
  · have hk0 : k ≠ 0 := Nat.ne_of_gt hk_pos
    simp only [hk0, ↓reduceIte]
    split_ifs with hlog
    · have hiM : Nat.log p k < M := by
        have hpow : p ^ Nat.log p k < p ^ M := by rwa [hlog]
        exact (Nat.pow_lt_pow_iff_right hp).mp hpow
      rw [Finset.sum_eq_single (Nat.log p k)]
      · simp [PowerSeries.coeff_X_pow, hlog]
      · intro i _ hne_i
        have hpow_ne : k ≠ p ^ i := by
          intro heq
          apply hne_i
          rw [heq, Nat.log_pow hp]
        simp [PowerSeries.coeff_X_pow, hpow_ne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hiM))
    · symm
      apply Finset.sum_eq_zero
      intro i _
      have hpow_ne : k ≠ p ^ i := by
        intro heq
        apply hlog
        rw [heq, Nat.log_pow hp]
      simp [PowerSeries.coeff_X_pow, hpow_ne]

theorem u_eq_coeff_prod_trunc {p : ℕ} (hp : 1 < p) (M n : ℕ) (hn : n < p ^ M) :
    u p n = PowerSeries.coeff n
      (∏ i ∈ Finset.range M,
        (PowerSeries.exp ℚ).subst ((((p : ℚ) ^ i)⁻¹) • (PowerSeries.X ^ (p ^ i) : PowerSeries ℚ))) := by
  unfold u artinHasseSeries
  rw [coeff_exp_subst_congr (constantCoeff_artinHasseLog p)
    (constantCoeff_artinHasseLogTrunc hp M) (coeff_artinHasseLog_eq_trunc hp M) n hn]
  unfold artinHasseLogTrunc
  rw [exp_subst_sum]
  intro i _
  have hne : p ^ i ≠ 0 := pow_ne_zero i (by omega)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.coeff_X_pow, hne.symm]

/-- Helper for the general multinomial expansion of the `M`-factor Artin–Hasse product. -/
theorem coeff_prod_exp_artinHasse {p : ℕ} (hp : 1 < p) (M : ℕ) :
    ∀ {n N : ℕ}, n ≤ N →
      PowerSeries.coeff n
        (∏ i ∈ Finset.range M,
          (PowerSeries.exp ℚ).subst
            ((((p : ℚ) ^ i)⁻¹) • (PowerSeries.X ^ (p ^ i) : PowerSeries ℚ))) =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin M => Finset.range (N + 1)).filter
          (fun k => ∑ i : Fin M, k i * p ^ (i : ℕ) = n),
        ∏ i : Fin M, (((k i)! : ℚ) * ((p : ℚ) ^ ((i : ℕ) * k i)))⁻¹ := by
  induction M with
  | zero =>
    intro n N _
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    have huniv : (Fintype.piFinset fun _ : Fin 0 => Finset.range (N + 1)) = {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [huniv]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hne : 0 ≠ n := Nat.ne_of_lt hn_pos
      simp [hne, hne.symm]
  | succ M ih =>
    intro n N hnN
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    have hpm0 : p ^ M ≠ 0 := pow_ne_zero M (by omega)
    have hrewrite :
        ∑ q ∈ Finset.antidiagonal n,
          PowerSeries.coeff q.1
            (∏ i ∈ Finset.range M,
              (PowerSeries.exp ℚ).subst
                ((((p : ℚ) ^ i)⁻¹) • (PowerSeries.X ^ (p ^ i) : PowerSeries ℚ))) *
          PowerSeries.coeff q.2
            ((PowerSeries.exp ℚ).subst
              ((((p : ℚ) ^ M)⁻¹) • (PowerSeries.X ^ (p ^ M) : PowerSeries ℚ))) =
        ∑ q ∈ (Finset.antidiagonal n).filter (fun q => p ^ M ∣ q.2),
          (∑ k₀ ∈ (Fintype.piFinset fun _ : Fin M => Finset.range (N + 1)).filter
              (fun k₀ => ∑ i : Fin M, k₀ i * p ^ (i : ℕ) = q.1),
            (∏ i : Fin M, (((k₀ i)! : ℚ) * ((p : ℚ) ^ ((i : ℕ) * k₀ i)))⁻¹) *
              ((((q.2 / p ^ M)! : ℚ) * ((p : ℚ) ^ (M * (q.2 / p ^ M))))⁻¹)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      have hq_sum := Finset.mem_antidiagonal.mp hq
      rw [coeff_exp_subst_smul_X_pow _ hpm0]
      split_ifs with hdvd
      · rw [ih (N := N) (by omega), Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k₀ _
        congr 1
        rw [inv_pow, ← pow_mul, mul_inv]
        ring
      · simp
    rw [hrewrite, Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun x _ => Fin.snoc x.2 (x.1.2 / p ^ M))
      (fun k _ =>
        ⟨(∑ i : Fin M, k i.castSucc * p ^ (i : ℕ), k (Fin.last M) * p ^ M),
          fun i => k i.castSucc⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨q1, q2⟩, k₀⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
        Fintype.mem_piFinset, Finset.mem_range] at hx
      rcases hx with ⟨⟨hq_sum, hdvd⟩, hk₀_range, hk₀_sum⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          have hle : q2 / p ^ M ≤ q2 := Nat.div_le_self q2 (p ^ M)
          omega
        | cast j =>
          rw [Fin.snoc_castSucc]
          exact hk₀_range j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
        rw [hk₀_sum, Nat.div_mul_cancel hdvd, hq_sum]
    · intro k hk
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hk
      rcases hk with ⟨hk_range, hk_sum⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
        Fintype.mem_piFinset, Finset.mem_range]
      have hsum_split :
          (∑ i : Fin M, k i.castSucc * p ^ (i : ℕ)) + k (Fin.last M) * p ^ M = n := by
        simpa [Fin.sum_univ_castSucc] using hk_sum
      exact ⟨⟨hsum_split, dvd_mul_left (p ^ M) (k (Fin.last M))⟩,
        fun i => hk_range i.castSucc, trivial⟩
    · rintro ⟨⟨q1, q2⟩, k₀⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hx
      rcases hx with ⟨⟨_, hdvd⟩, _, hk₀_sum⟩
      ext
      · simp [Fin.snoc_castSucc, hk₀_sum]
      · simp [Fin.snoc_last, Nat.div_mul_cancel hdvd]
      · exact heq_of_eq (funext fun i => by simp [Fin.snoc_castSucc])
    · intro k _
      ext i
      induction i using Fin.lastCases with
      | last =>
        simp [Fin.snoc_last, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hpm0)]
      | cast j =>
        simp [Fin.snoc_castSucc]
    · rintro ⟨⟨q1, q2⟩, k₀⟩ _
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **General Combinatorial Formula for the Artin–Hasse Coefficients** (`AH.tex` Equation `(2)`):
for every `n < p^(M + 1)`, `u_n` equals the sum of `∏_{i=0}^M (k_i! p^{i k_i})⁻¹` over all tuples
`(k_0, ..., k_M)` with `k_0 + k_1 p + ⋯ + k_M p^M = n`. -/
theorem u_eq_combinatorial_sum {p : ℕ} (hp : 1 < p) (M n : ℕ) (hn : n < p ^ (M + 1)) :
    u p n =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin (M + 1) => Finset.range (n + 1)).filter
          (fun k => ∑ i : Fin (M + 1), k i * p ^ (i : ℕ) = n),
        ∏ i : Fin (M + 1), (((k i)! : ℚ) * ((p : ℚ) ^ ((i : ℕ) * k i)))⁻¹ := by
  rw [u_eq_coeff_prod_trunc hp (M + 1) n hn, coeff_prod_exp_artinHasse hp (M + 1) le_rfl]

/-- Explicit 1-index combinatorial formula for `u_n` when `n < p^2`:
`u_n = ∑_{j=0}^{n/p} 1 / ((n - j p)! j! p^j)`. -/
theorem u_lt_sq_eq_sum {p : ℕ} (hp : 1 < p) {n : ℕ} (hn : n < p ^ 2) :
    u p n = ∑ j ∈ Finset.range (n / p + 1),
      (((n - j * p)! : ℚ) * (j ! : ℚ) * (p : ℚ) ^ j)⁻¹ := by
  rw [u_eq_coeff_prod_trunc hp 2 n hn, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [pow_zero, inv_one, one_smul, pow_one, PowerSeries.coeff_mul]
  have hp0 : p ≠ 0 := by omega
  have hfilt :
      ∑ q ∈ Finset.antidiagonal n,
        PowerSeries.coeff q.1 ((PowerSeries.exp ℚ).subst (PowerSeries.X : PowerSeries ℚ)) *
          PowerSeries.coeff q.2
            ((PowerSeries.exp ℚ).subst (((p : ℚ)⁻¹) • (PowerSeries.X ^ p : PowerSeries ℚ))) =
      ∑ q ∈ (Finset.antidiagonal n).filter (fun q => p ∣ q.2),
        (((q.1 ! : ℚ) * ((q.2 / p)! : ℚ) * (p : ℚ) ^ (q.2 / p))⁻¹) := by
    rw [PowerSeries.X_subst, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    rw [PowerSeries.coeff_exp, coeff_exp_subst_smul_X_pow _ hp0]
    split_ifs with hdvd
    · simp only [one_div, inv_pow, map_inv₀, map_natCast]
      ring
    · simp
  rw [hfilt]
  symm
  refine Finset.sum_bij'
    (fun j _ => (n - j * p, j * p))
    (fun q _ => q.2 / p)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    have hjp : j * p ≤ n := Nat.mul_le_of_le_div p j n hj
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨by omega, dvd_mul_left p j⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  · intro j _
    exact Nat.mul_div_cancel j (by omega)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
    rcases q with ⟨q1, q2⟩
    simp only at hq ⊢
    have hmul : q2 / p * p = q2 := Nat.div_mul_cancel hq.2
    ext <;> omega
  · intro j _
    rw [Nat.mul_div_cancel j (by omega)]

/-- Explicit combinatorial formula for `u_{r p}` when `r < p`:
`u_{r p} = ∑_{j=0}^r 1 / ((j p)! (r - j)! p^{r - j})`. -/
theorem u_mul_prime_eq_sum {p : ℕ} (hp : 1 < p) {r : ℕ} (hr : r < p) :
    u p (r * p) = ∑ j ∈ Finset.range (r + 1),
      ((((j * p)! : ℚ) * ((r - j)! : ℚ) * (p : ℚ) ^ (r - j))⁻¹) := by
  have hrp : r * p < p ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right hr (by omega)
  rw [u_lt_sq_eq_sum hp hrp, Nat.mul_div_cancel r (by omega), ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have h1 : r + 1 - 1 - j = r - j := by omega
  have h2 : r * p - (r - j) * p = j * p := by
    rw [← Nat.sub_mul, Nat.sub_sub_self hj]
  rw [h1, h2]

/-! ### Dieudonné–Dwork Identity and Unconditional `p`-Integrality of `u_n` for All `n` -/

theorem nsmul_artinHasseLog_eq {p : ℕ} (hp : 1 < p) :
    (p : ℚ) • artinHasseLog p =
      (artinHasseLog p).subst (PowerSeries.X ^ p : PowerSeries ℚ) +
        (p : ℚ) • (PowerSeries.X : PowerSeries ℚ) := by
  have hp0 : p ≠ 0 := by omega
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  ext n
  rw [map_add, PowerSeries.coeff_subst_X_pow hp0]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [coeff_artinHasseLog]
  · by_cases hn1 : n = 1
    · subst hn1
      have hndvd : ¬ p ∣ 1 := fun h => by
        have := Nat.le_of_dvd (by decide) h
        omega
      simp [coeff_artinHasseLog, hndvd, Nat.log_one_right]
    · have hn_ge2 : 2 ≤ n := by omega
      have hX0 : PowerSeries.coeff n ((p : ℚ) • (PowerSeries.X : PowerSeries ℚ)) = 0 := by
        simp [PowerSeries.coeff_X, hn1]
      rw [hX0, add_zero]
      change (p : ℚ) * PowerSeries.coeff n (artinHasseLog p) =
        if p ∣ n then PowerSeries.coeff (n / p) (artinHasseLog p) else 0
      rw [coeff_artinHasseLog p n]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      by_cases hlog : p ^ Nat.log p n = n
      · rw [ite_eq_left hlog]
        have hlog_pos : 1 ≤ Nat.log p n := by
          by_contra hlt
          have hz : Nat.log p n = 0 := by omega
          rw [hz, pow_zero] at hlog
          omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.mpr hlog_pos
        have hdvd : p ∣ n := by
          rw [← hlog, hj, pow_succ]
          exact dvd_mul_left p (p ^ j)
        have hdiv : n / p = p ^ j := by
          rw [← hlog, hj, pow_succ, Nat.mul_div_cancel _ (by omega)]
        have hdiv0 : n / p ≠ 0 := by
          rw [hdiv]
          exact pow_ne_zero j (by omega)
        rw [ite_eq_left hdvd, coeff_artinHasseLog p (n / p), ite_eq_right hdiv0, hdiv,
          Nat.log_pow hp, ite_eq_left rfl, hj, pow_succ]
        field_simp [hp_q]
      · rw [ite_eq_right hlog, mul_zero]
        by_cases hdvd : p ∣ n
        · rw [ite_eq_left hdvd, coeff_artinHasseLog p (n / p)]
          have hdiv0 : n / p ≠ 0 := by
            intro hz
            obtain ⟨k, hk⟩ := hdvd
            rw [hk, Nat.mul_div_cancel_left k (by omega)] at hz
            rw [hz, mul_zero] at hk
            omega
          have hnot_pow : p ^ Nat.log p (n / p) ≠ n / p := by
            intro hpow
            apply hlog
            have hn_eq : n = p ^ (Nat.log p (n / p) + 1) := by
              rw [pow_succ, hpow, Nat.div_mul_cancel hdvd]
            rw [hn_eq, Nat.log_pow hp]
          rw [ite_eq_right hdiv0, ite_eq_right hnot_pow]
        · rw [ite_eq_right hdvd]

/-- **Dieudonné–Dwork Functional Identity**: `AH_p(X)^p = AH_p(X^p) * exp(p X)` in `ℚ⟦X⟧`. -/
theorem artinHasseSeries_pow_prime {p : ℕ} (hp : 1 < p) :
    (artinHasseSeries p) ^ p =
      (artinHasseSeries p).subst (PowerSeries.X ^ p : PowerSeries ℚ) *
        (PowerSeries.exp ℚ).subst ((p : ℚ) • (PowerSeries.X : PowerSeries ℚ)) := by
  have hp0 : p ≠ 0 := by omega
  have hxp0 : PowerSeries.constantCoeff (PowerSeries.X ^ p : PowerSeries ℚ) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [PowerSeries.coeff_X_pow, hp0.symm]
  have hsubst0 :
      PowerSeries.constantCoeff
        ((artinHasseLog p).subst (PowerSeries.X ^ p : PowerSeries ℚ)) = 0 := by
    rw [constantCoeff_subst_zero hxp0, constantCoeff_artinHasseLog]
  unfold artinHasseSeries
  rw [exp_subst_nsmul (constantCoeff_artinHasseLog p) p, nsmul_artinHasseLog_eq hp,
    exp_subst_add hsubst0 (by simp),
    PowerSeries.subst_comp_subst_apply (hasSubst_artinHasseLog p) (PowerSeries.HasSubst.X_pow hp0)]

/-- For every `m ≥ 1`, `p^m / m!` lies in `p * ZLocal p`. -/
theorem prime_pow_div_factorial_mem_p_zLocal {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    ∃ y : ZLocal p, (p : ℚ) ^ m / (m ! : ℚ) = (p : ℚ) * y.1 := by
  have hp_prime : p.Prime := Fact.out
  set v := multiplicity p (m !)
  have hv_lt : v < m := multiplicity_factorial_lt_of_ne_zero p hm
  have hdvd : p ^ v ∣ m ! := pow_multiplicity_dvd p (m !)
  set d := m ! / p ^ v
  have hd_mul : p ^ v * d = m ! := Nat.mul_div_cancel' hdvd
  have hnot_dvd : ¬ p ∣ d := by
    intro hpd
    obtain ⟨c, hc⟩ := hpd
    have hpow_succ : p ^ (v + 1) ∣ m ! := by
      refine ⟨c, ?_⟩
      rw [← hd_mul, hc, pow_succ]
      ring
    have hle : ((v + 1 : ℕ) : ENat) ≤ emultiplicity p (m !) :=
      (pow_dvd_iff_le_emultiplicity).mp hpow_succ
    rw [← multiplicity_eq_emultiplicity (Nat.factorial_ne_zero m)] at hle
    have hle_nat : v + 1 ≤ v := ENat.natCast_le_natCast.mp hle
    omega
  have hd_zmod : (d : ZMod p) ≠ 0 := fun h => hnot_dvd ((ZMod.natCast_eq_zero_iff d p).mp h)
  have hy_mem : ((p ^ (m - 1 - v) : ℕ) : ℚ) / (d : ℚ) ∈ ZLocal p :=
    div_nat_mem_zLocal hd_zmod
  refine ⟨⟨((p ^ (m - 1 - v) : ℕ) : ℚ) / (d : ℚ), hy_mem⟩, ?_⟩
  have hexp : m = v + 1 + (m - 1 - v) := by omega
  have hfact_q : (m ! : ℚ) = (p : ℚ) ^ v * (d : ℚ) := by exact_mod_cast hd_mul.symm
  have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  have hd0 : (d : ℚ) ≠ 0 := by
    intro hz
    have : d = 0 := Nat.cast_eq_zero.mp hz
    rw [this, mul_zero] at hd_mul
    exact Nat.factorial_ne_zero m hd_mul.symm
  rw [hfact_q]
  conv_lhs => rw [hexp]
  push_cast
  rw [pow_add, pow_succ]
  field_simp [hpv0, hd0]

/-- Truncation perturbation lemma for powers of formal power series: if `R` vanishes in degrees
`< n` (`n ≥ 1`), then `(A + R)^e` agrees with `A^e` in degrees `< n` and has degree-`n` coefficient
`coeff n (A^e) + e * A(0)^(e - 1) * coeff n R`. -/
theorem coeff_add_pow_of_lt_zero {A R : PowerSeries ℚ} {n : ℕ} (hn : 1 ≤ n)
    (hR : ∀ k < n, PowerSeries.coeff k R = 0) (e : ℕ) :
    (∀ k < n, PowerSeries.coeff k ((A + R) ^ e) = PowerSeries.coeff k (A ^ e)) ∧
      PowerSeries.coeff n ((A + R) ^ e) =
        PowerSeries.coeff n (A ^ e) +
          (e : ℚ) * (PowerSeries.constantCoeff A) ^ (e - 1) * PowerSeries.coeff n R := by
  induction e with
  | zero =>
    refine ⟨fun k _ => by simp, ?_⟩
    have hn0 : n ≠ 0 := by omega
    simp [PowerSeries.coeff_one, hn0]
  | succ e ih =>
    rcases ih with ⟨ih_lt, ih_eq⟩
    have hconst_pow : ∀ m : ℕ, PowerSeries.coeff 0 (A ^ m) = (PowerSeries.constantCoeff A) ^ m := by
      intro m
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [pow_succ, pow_succ, mul_add, map_add]
      have hR_zero : PowerSeries.coeff k ((A + R) ^ e * R) = 0 := by
        rw [PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        intro q hq
        have hq_sum := Finset.mem_antidiagonal.mp hq
        rw [hR q.2 (by omega), mul_zero]
      rw [hR_zero, add_zero, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro q hq
      have hq_sum := Finset.mem_antidiagonal.mp hq
      rw [ih_lt q.1 (by omega)]
    · rw [pow_succ, pow_succ, mul_add, map_add]
      have hpart2 :
          PowerSeries.coeff n ((A + R) ^ e * R) =
            (PowerSeries.constantCoeff A) ^ e * PowerSeries.coeff n R := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
        · rw [ih_lt 0 (by omega), hconst_pow]
        · intro q hq hne
          have hq_sum := Finset.mem_antidiagonal.mp hq
          have hlt : q.2 < n := by
            rcases q with ⟨q1, q2⟩
            have : q2 ≠ n := fun h => hne (by ext <;> omega)
            omega
          rw [hR q.2 hlt, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add n)))
      have hpart1 :
          PowerSeries.coeff n ((A + R) ^ e * A) =
            PowerSeries.coeff n (A ^ e * A) +
              (e : ℚ) * (PowerSeries.constantCoeff A) ^ (e - 1) *
                PowerSeries.coeff n R * PowerSeries.constantCoeff A := by
        have hn0_mem : (n, 0) ∈ Finset.antidiagonal n :=
          Finset.mem_antidiagonal.mpr (add_zero n)
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          ← Finset.add_sum_erase _ _ hn0_mem,
          ← Finset.add_sum_erase _ _ hn0_mem]
        have herase :
            ∑ x ∈ (Finset.antidiagonal n).erase (n, 0),
              PowerSeries.coeff x.1 ((A + R) ^ e) * PowerSeries.coeff x.2 A =
            ∑ x ∈ (Finset.antidiagonal n).erase (n, 0),
              PowerSeries.coeff x.1 (A ^ e) * PowerSeries.coeff x.2 A := by
          apply Finset.sum_congr rfl
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hne, hmem⟩
          have hx_sum := Finset.mem_antidiagonal.mp hmem
          have hlt : x.1 < n := by
            rcases x with ⟨x1, x2⟩
            have : x1 ≠ n := fun h => hne (by ext <;> omega)
            omega
          rw [ih_lt x.1 hlt]
        rw [herase, ih_eq, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        ring
      rw [hpart1, hpart2]
      rcases e with _ | e'
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_succ]
        rw [pow_succ]
        ring

/-- Frobenius power of a finite polynomial sum over `ZMod p`. -/
theorem zmod_poly_sum_pow_card {p : ℕ} [Fact p.Prime] (n : ℕ) (c : ℕ → ZMod p) :
    (∑ k ∈ Finset.range n, Polynomial.C (c k) * (Polynomial.X : Polynomial (ZMod p)) ^ k) ^ p =
      ∑ k ∈ Finset.range n, Polynomial.C (c k) * (Polynomial.X : Polynomial (ZMod p)) ^ (k * p) := by
  induction n with
  | zero =>
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simp [zero_pow hp0]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_pow_char, ih, mul_pow,
      ← Polynomial.C_pow, ZMod.pow_card, ← pow_mul]

/-- Helper for extracting a coefficient of a finite polynomial sum. -/
theorem coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (n : ℕ) (c : ℕ → R) (f : ℕ → ℕ) (m : ℕ) :
    (∑ k ∈ Finset.range n, Polynomial.C (c k) * (Polynomial.X : Polynomial R) ^ (f k)).coeff m =
      ∑ k ∈ Finset.range n, if m = f k then c k else 0 := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coeff_add, ih,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp

/-- **Unconditional `p`-Integrality of All Artin–Hasse Coefficients**:
for every prime `p` and every `n ∈ ℕ`, `u p n ∈ ZLocal p`. -/
theorem u_mem_zLocal (p : ℕ) [Fact p.Prime] : ∀ n : ℕ, u p n ∈ ZLocal p := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 < p := hp_prime.one_lt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [u_zero]
      exact (ZLocal p).one_mem
    · let coeffZ : ℕ → ZLocal p := fun k =>
        if hk : k < n then ⟨u p k, ih k hk⟩ else 0
      let A : Polynomial (ZLocal p) :=
        ∑ k ∈ Finset.range n, Polynomial.C (coeffZ k) * Polynomial.X ^ k
      let AQ : PowerSeries ℚ := ((Polynomial.map (ZLocal p).subtype A : Polynomial ℚ) : PowerSeries ℚ)
      let R : PowerSeries ℚ := artinHasseSeries p - AQ
      have hA_coeff : ∀ k : ℕ, A.coeff k = if k < n then coeffZ k else 0 := by
        intro k
        unfold A
        rw [coeff_sum_C_mul_X_pow]
        by_cases hk : k < n
        · rw [ite_eq_left hk, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            simp [hjk.symm]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr hk))
        · rw [ite_eq_right hk]
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          have hkj : k ≠ j := by omega
          simp [hkj]
      have hAQ_coeff : ∀ k : ℕ, PowerSeries.coeff k AQ =
          if k < n then u p k else 0 := by
        intro k
        unfold AQ
        rw [Polynomial.coeff_coe, Polynomial.coeff_map, hA_coeff k]
        by_cases hk : k < n
        · simp [coeffZ, hk]
        · simp [hk]
      have hR_lt : ∀ k < n, PowerSeries.coeff k R = 0 := by
        intro k hk
        unfold R
        rw [map_sub, hAQ_coeff k, ite_eq_left hk]
        unfold u
        exact sub_self _
      have hR_n : PowerSeries.coeff n R = u p n := by
        unfold R
        rw [map_sub, hAQ_coeff n, ite_eq_right (Nat.lt_irrefl n), sub_zero]
        rfl
      have hAQ_const : PowerSeries.constantCoeff AQ = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hAQ_coeff 0, ite_eq_left hn_pos, u_zero]
      have hLHS_Q :
          PowerSeries.coeff n ((artinHasseSeries p) ^ p) =
            ((A ^ p).coeff n : ℚ) + (p : ℚ) * u p n := by
        have hsplit : artinHasseSeries p = AQ + R := by
          unfold R
          abel
        rw [hsplit, (coeff_add_pow_of_lt_zero hn_pos hR_lt p).2, hAQ_const, one_pow, mul_one, hR_n]
        congr 1
        unfold AQ
        rw [← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_pow, Polynomial.coeff_map]
        rfl
      have hA_mod :
          toZMod p ((A ^ p).coeff n) =
            if p ∣ n then toZMod p (coeffZ (n / p)) else 0 := by
        have hmap : toZMod p ((A ^ p).coeff n) =
            ((Polynomial.map (toZMod p) A) ^ p).coeff n := by
          rw [← Polynomial.map_pow, Polynomial.coeff_map]
        rw [hmap]
        have hpoly_map :
            Polynomial.map (toZMod p) A =
              ∑ k ∈ Finset.range n,
                Polynomial.C (toZMod p (coeffZ k)) * (Polynomial.X : Polynomial (ZMod p)) ^ k := by
          unfold A
          simp [Polynomial.map_sum]
        rw [hpoly_map, zmod_poly_sum_pow_card, coeff_sum_C_mul_X_pow]
        split_ifs with hdvd
        · have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp1
          rw [Finset.sum_eq_single (n / p)]
          · simp [Nat.div_mul_cancel hdvd]
          · intro j _ hj
            have hne : n ≠ j * p := by
              intro heq
              apply hj
              rw [heq, Nat.mul_div_cancel j (by omega)]
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr hdiv_lt))
        · apply Finset.sum_eq_zero
          intro j _
          have hne : n ≠ j * p := fun heq => hdvd ⟨j, by linarith⟩
          simp [hne]
      have hRHS_eq :
          PowerSeries.coeff n
            ((artinHasseSeries p).subst (PowerSeries.X ^ p : PowerSeries ℚ) *
              (PowerSeries.exp ℚ).subst ((p : ℚ) • (PowerSeries.X : PowerSeries ℚ))) =
          (if p ∣ n then (coeffZ (n / p)).1 else 0) +
            ∑ q ∈ (Finset.antidiagonal n).erase (n, 0),
              (if p ∣ q.1 then (coeffZ (q.1 / p)).1 else 0) *
                ((p : ℚ) ^ q.2 / (q.2 ! : ℚ)) := by
        have hn0_mem : (n, 0) ∈ Finset.antidiagonal n :=
          Finset.mem_antidiagonal.mpr (add_zero n)
        rw [PowerSeries.coeff_mul,
          ← Finset.add_sum_erase _ _ hn0_mem]
        have hterm0 :
            PowerSeries.coeff n ((artinHasseSeries p).subst (PowerSeries.X ^ p : PowerSeries ℚ)) *
              PowerSeries.coeff 0
                ((PowerSeries.exp ℚ).subst ((p : ℚ) • (PowerSeries.X : PowerSeries ℚ))) =
            if p ∣ n then (coeffZ (n / p)).1 else 0 := by
          rw [PowerSeries.coeff_subst_X_pow hp_prime.ne_zero,
            PowerSeries.coeff_zero_eq_constantCoeff_apply,
            constantCoeff_subst_zero (by simp), PowerSeries.constantCoeff_exp, mul_one]
          split_ifs with hdvd
          · have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp1
            simp [coeffZ, hdiv_lt, u]
          · rfl
        rw [hterm0]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        rcases Finset.mem_erase.mp hq with ⟨_, hmem⟩
        have hq_sum := Finset.mem_antidiagonal.mp hmem
        rw [PowerSeries.coeff_subst_X_pow hp_prime.ne_zero]
        have hexp_p :
            PowerSeries.coeff q.2
              ((PowerSeries.exp ℚ).subst ((p : ℚ) • (PowerSeries.X : PowerSeries ℚ))) =
            (p : ℚ) ^ q.2 / (q.2 ! : ℚ) := by
          have := coeff_exp_subst_smul_X_pow (p : ℚ) (m := 1) one_ne_zero q.2
          simpa [div_eq_mul_inv] using this
        rw [hexp_p]
        split_ifs with hdvd
        · have hdiv_lt : q.1 / p < n :=
            Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) (Nat.div_lt_self hn_pos hp1)
          simp [coeffZ, hdiv_lt, u]
        · simp
      have herase_p :
          ∃ w : ZLocal p,
            ∑ q ∈ (Finset.antidiagonal n).erase (n, 0),
              (if p ∣ q.1 then (coeffZ (q.1 / p)).1 else 0) * ((p : ℚ) ^ q.2 / (q.2 ! : ℚ)) =
            (p : ℚ) * w.1 := by
        have hterm_mem : ∀ q ∈ (Finset.antidiagonal n).erase (n, 0),
            ∃ y : ZLocal p,
              (if p ∣ q.1 then (coeffZ (q.1 / p)).1 else 0) * ((p : ℚ) ^ q.2 / (q.2 ! : ℚ)) =
              (p : ℚ) * y.1 := by
          intro q hq
          rcases Finset.mem_erase.mp hq with ⟨hne, hmem⟩
          have hq_sum := Finset.mem_antidiagonal.mp hmem
          have hq2_ne : q.2 ≠ 0 := by
            rcases q with ⟨q1, q2⟩
            intro hz
            exact hne (by ext <;> omega)
          obtain ⟨y, hy⟩ := prime_pow_div_factorial_mem_p_zLocal (p := p) hq2_ne
          let c1 : ZLocal p := if p ∣ q.1 then coeffZ (q.1 / p) else 0
          have hc1 : (if p ∣ q.1 then (coeffZ (q.1 / p)).1 else 0) = c1.1 := by
            unfold c1
            split_ifs <;> rfl
          refine ⟨c1 * y, ?_⟩
          rw [hc1, hy]
          change c1.1 * ((p : ℚ) * y.1) = (p : ℚ) * (c1.1 * y.1)
          ring
        choose yf hyf using hterm_mem
        refine ⟨∑ q ∈ ((Finset.antidiagonal n).erase (n, 0)).attach, yf q.1 q.2, ?_⟩
        rw [← Finset.sum_attach ((Finset.antidiagonal n).erase (n, 0))]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        exact hyf q.1 q.2
      obtain ⟨w, hw⟩ := herase_p
      let leadZ : ZLocal p := if p ∣ n then coeffZ (n / p) else 0
      have hlead_val : (if p ∣ n then (coeffZ (n / p)).1 else 0) = leadZ.1 := by
        unfold leadZ
        split_ifs <;> rfl
      have hlead_mod : toZMod p leadZ = if p ∣ n then toZMod p (coeffZ (n / p)) else 0 := by
        unfold leadZ
        split_ifs <;> simp
      have hdiff_mod : toZMod p (leadZ - (A ^ p).coeff n) = 0 := by
        rw [map_sub, hlead_mod, hA_mod, sub_self]
      obtain ⟨v, hv⟩ := (toZMod_eq_zero_iff_dvd p (leadZ - (A ^ p).coeff n)).mp hdiff_mod
      have hdd := congrArg (PowerSeries.coeff n) (artinHasseSeries_pow_prime hp1)
      rw [hLHS_Q, hRHS_eq, hlead_val, hw] at hdd
      have hv_q : leadZ.1 - ((A ^ p).coeff n : ℚ) = (p : ℚ) * v.1 := by
        have := congrArg Subtype.val hv
        simpa using this
      have hpu : (p : ℚ) * u p n = (p : ℚ) * (v + w).1 := by
        change (p : ℚ) * u p n = (p : ℚ) * (v.1 + w.1)
        linarith
      have hp_q0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have hu_eq : u p n = (v + w).1 := mul_left_cancel₀ hp_q0 hpu
      rw [hu_eq]
      exact (v + w).2

/-! ### The Modulo-`p` Artin–Hasse Series `E_p(X)` and Subsequence Series `G(X)` -/

/-- The genuine modulo-`p` Artin–Hasse coefficient `a_n = u_n mod p ∈ ZMod p`. -/
noncomputable def a (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p :=
  toZMod p ⟨u p n, u_mem_zLocal p n⟩

/-- The genuine modulo-`p` Artin–Hasse formal power series `E_p(X) = ∑_{n≥0} a_n X^n ∈ (ZMod p)⟦X⟧`. -/
noncomputable def Ep (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  PowerSeries.mk (a p)

/-- The alternating `p`-subsequence generating series `G(X) = ∑_{n≥0} (-1)^n a_{n p} X^n ∈ (ZMod p)⟦X⟧`
of Avitabile and Mattarei. -/
noncomputable def G (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n => (-1 : ZMod p) ^ n * a p (n * p)

@[simp]
theorem a_zero (p : ℕ) [Fact p.Prime] : a p 0 = 1 := by
  unfold a
  have h1 : (⟨u p 0, u_mem_zLocal p 0⟩ : ZLocal p) = 1 := by
    ext
    exact u_zero p
  rw [h1, map_one]

/-- Exact rational evaluation `u_p = 1/p! + 1/p = w_p / (p - 1)!`. -/
theorem u_prime_eq (p : ℕ) [Fact p.Prime] :
    u p p = (wilsonQuotient p : ℚ) / (((p - 1)! : ℕ) : ℚ) := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 < p := hp_prime.one_lt
  have h1p : p = 1 * p := (one_mul p).symm
  nth_rw 2 [h1p]
  rw [u_mul_prime_eq_sum hp1 hp1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul,
    Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one]
  have hp_pred : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.pos
  have hpfact : (p ! : ℚ) = (p : ℚ) * (((p - 1)! : ℕ) : ℚ) := by
    conv_lhs => rw [← hp_pred, Nat.factorial_succ, hp_pred]
    push_cast
    rfl
  have hwilson := factorial_pred_eq_neg_one_add_mul_wilsonQuotient p
  have hwilson_q : (((p - 1)! : ℕ) : ℚ) + 1 = (p : ℚ) * (wilsonQuotient p : ℚ) := by
    have h2 : ((p - 1)! : ℤ) + 1 = (p : ℤ) * wilsonQuotient p := by linarith
    have : (((p - 1)! : ℤ) : ℚ) + 1 = (p : ℚ) * (wilsonQuotient p : ℚ) := by exact_mod_cast h2
    simpa using this
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hfm10 : (((p - 1)! : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
  rw [hpfact]
  field_simp [hp0, hfm10]
  linarith

/-- Modulo-`p` evaluation `a_p = -w_p` in `ZMod p`. -/
theorem a_prime_eq_neg_wilsonQuotient (p : ℕ) [Fact p.Prime] :
    a p p = -(wilsonQuotient p : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hfm1_zmod : ((((p - 1)! : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    simp
  unfold a
  have heq : (⟨u p p, u_mem_zLocal p p⟩ : ZLocal p) =
      ⟨(wilsonQuotient p : ℚ) / ((((p - 1)! : ℕ) : ℤ) : ℚ), div_int_mem_zLocal hfm1_zmod⟩ := by
    ext
    simp [u_prime_eq p]
  rw [heq, toZMod_mk_div_int hfm1_zmod]
  push_cast
  rw [ZMod.wilsons_lemma]
  simp

/-- For an odd prime `p`, `artinHasseLog p (-X) = - artinHasseLog p (X)` in `ℚ⟦X⟧`. -/
theorem artinHasseLog_subst_neg_X {p : ℕ} (hodd : Odd p) :
    (artinHasseLog p).subst (-(PowerSeries.X : PowerSeries ℚ)) = -artinHasseLog p := by
  have hnegX : -(PowerSeries.X : PowerSeries ℚ) = (-1 : ℚ) • (PowerSeries.X : PowerSeries ℚ) := by
    simp
  rw [hnegX, ← PowerSeries.rescale_eq_subst]
  ext n
  rw [PowerSeries.coeff_rescale, map_neg, coeff_artinHasseLog]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
    simp only [hn0, ↓reduceIte]
    split_ifs with hlog
    · have hn_odd : Odd n := by
        rw [← hlog]
        exact hodd.pow
      rw [hn_odd.neg_one_pow]
      ring
    · simp

/-- For an odd prime `p`, `AH_p(X) * AH_p(-X) = 1` in `ℚ⟦X⟧`. -/
theorem artinHasseSeries_mul_neg_eq_one {p : ℕ} (hodd : Odd p) :
    artinHasseSeries p * (artinHasseSeries p).subst (-(PowerSeries.X : PowerSeries ℚ)) = 1 := by
  have hsub_neg : PowerSeries.HasSubst (-(PowerSeries.X : PowerSeries ℚ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  unfold artinHasseSeries
  rw [PowerSeries.subst_comp_subst_apply (hasSubst_artinHasseLog p) hsub_neg,
    artinHasseLog_subst_neg_X hodd,
    ← exp_subst_add (constantCoeff_artinHasseLog p) (by simp [constantCoeff_artinHasseLog]),
    add_neg_cancel, exp_subst_zero]

/-- For an odd prime `p`, `E_p(X) * E_p(-X) = 1` in `(ZMod p)⟦X⟧`. -/
theorem Ep_mul_Ep_neg_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Ep p * PowerSeries.rescale (-1 : ZMod p) (Ep p) = 1 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hrat := artinHasseSeries_mul_neg_eq_one hodd
  have hnegX : -(PowerSeries.X : PowerSeries ℚ) = (-1 : ℚ) • (PowerSeries.X : PowerSeries ℚ) := by
    simp
  rw [hnegX, ← PowerSeries.rescale_eq_subst] at hrat
  ext n
  have hn_rat := congrArg (PowerSeries.coeff n) hrat
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hn_rat ⊢
  have hsum_mem :
      ∑ q ∈ Finset.antidiagonal n,
        ((-1 : ℚ) ^ q.2 * u p q.1 * u p q.2) =
      if n = 0 then (1 : ℚ) else 0 := by
    rw [← hn_rat]
    apply Finset.sum_congr rfl
    intro q _
    rw [PowerSeries.coeff_rescale]
    unfold u
    ring
  let sumZ : ZLocal p :=
    ∑ q ∈ Finset.antidiagonal n,
      (-1 : ZLocal p) ^ q.2 * ⟨u p q.1, u_mem_zLocal p q.1⟩ * ⟨u p q.2, u_mem_zLocal p q.2⟩
  have hsumZ_val : sumZ.1 = if n = 0 then (1 : ℚ) else 0 := by
    rw [← hsum_mem]
    unfold sumZ
    push_cast
    rfl
  have hmod : toZMod p sumZ = if n = 0 then (1 : ZMod p) else 0 := by
    split_ifs with hn0
    · have h1 : sumZ = 1 := by
        ext
        simp [hsumZ_val, hn0]
      rw [h1, map_one]
    · have h0 : sumZ = 0 := by
        ext
        simp [hsumZ_val, hn0]
      rw [h0, map_zero]
  rw [← hmod]
  unfold sumZ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [PowerSeries.coeff_rescale]
  unfold Ep a
  simp only [PowerSeries.coeff_mk, map_mul, map_pow, map_neg, map_one]
  ring

end ArtinHasseBernoulli

end
