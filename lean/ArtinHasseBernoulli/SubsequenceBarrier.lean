module

public import ArtinHasseBernoulli.Conjecture3
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# Infinite-Degree Proposition 1, Full Quadratic-Range Proposition 2, and Crossing the `X^p` Barrier

This module establishes unconditionally in Lean 4 for every odd prime `p`:
1. **Avitabile–Mattarei Proposition 1 in Full Infinite Degree**
   (`G_mul_G_neg_mul_powerSum_eq_one`, `avitabile_mattarei_proposition_1`, `AH.tex` Proposition 1,
   Equation `(4)`):
   `G(Y) * G(-Y) * (∑_{i=0}^∞ Y^{p^i - 1}) = 1` in `(ZMod p)⟦Y⟧`, and equivalently
   `(∑_{s=0}^∞ a_{s p} X^{s p}) * (∑_{r=0}^∞ (-1)^r a_{r p} X^{r p}) * (∑_{i=1}^∞ X^{p^i}) = X^p`,
   together with an explicit polynomial reconstruction formula (`Ep_reconstruction_eq`) recovering
   the entire modulo-`p` Artin–Hasse series `E_p(X)` from `G(-X^p)`.
2. **Avitabile–Mattarei Proposition 2 in the Full Range `0 ≤ k < p^2 - 1`**
   (`avitabile_mattarei_proposition_2_full`, `AH.tex` Proposition 2, Equation `(5)`):
   `∑_{r=0}^k (-1)^r a_{r p} a_{(k - r) p}` equals `(-1)^{k / (p - 1)}` if `(p - 1) ∣ k` and `0`
   otherwise, for every `0 ≤ k < p^2 - 1`.
3. **Crossing the `X^p` Barrier (`k = p` Boundary Theorems)**:
   - Modulo-`X^{p + 1}` differential congruence (`X_pow_succ_p_dvd_X_mul_derivative_G`):
     `X G'(X) ≡ (w_p X - γ(X) + w_p X^p) G(X) (mod X^{p + 1})`.
   - Logarithmic derivative boundary evaluation (`logDeriv_G_coeff_p_eq_wilson`):
     `[X^p] (X G'(X) * (G(X))⁻¹) = w_p` in `ZMod p` (independent of `a_{p^2}`).
   - Super-congruence extension of Equation `(8)` modulo `X^{p + 1}` (`eq_conj_gamma_A_mod_succ_p`):
     `X G'(X) G(-X) ≡ w_p X - γ(X) (mod X^{p + 1})`.
   - Boundary cancellation at `k = p` (`alternating_weighted_sum_at_p_eq_zero`):
     `∑_{r=0}^p (-1)^r r a_{r p} a_{(p - r) p} = 0` in `ZMod p`.
-/

namespace ArtinHasseBernoulli

open Finset Nat Polynomial

/-! ### 1. Characteristic-`p` Frobenius Power `S ^ p = S(X^p)` on `(ZMod p)⟦X⟧` -/

/-- In characteristic `p`, `S ^ p` acts on formal power series as the substitution `S(X) ↦ S(X^p)`:
`coeff n (S ^ p)` equals `coeff (n / p) S` if `p ∣ n`, and `0` otherwise. -/
theorem coeff_pow_card_ps {p : ℕ} [Fact p.Prime] (S : PowerSeries (ZMod p)) (n : ℕ) :
    PowerSeries.coeff n (S ^ p) =
      if p ∣ n then PowerSeries.coeff (n / p) S else 0 := by
  have hp_prime : p.Prime := Fact.out
  let P : Polynomial (ZMod p) :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (PowerSeries.coeff k S) * Polynomial.X ^ k
  have hXdvd : (PowerSeries.X : PowerSeries (ZMod p)) ^ (n + 1) ∣ (S - (P : PowerSeries (ZMod p))) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, Polynomial.coeff_coe]
    unfold P
    rw [coeff_sum_C_mul_X_pow, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hk))
  have hpow_dvd :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (n + 1) ∣
        (S ^ p - (P : PowerSeries (ZMod p)) ^ p) :=
    dvd_trans hXdvd (sub_dvd_pow_sub_pow S (P : PowerSeries (ZMod p)) p)
  have hc_eq :
      PowerSeries.coeff n (S ^ p) = PowerSeries.coeff n ((P : PowerSeries (ZMod p)) ^ p) := by
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hpow_dvd) n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at h0
  rw [hc_eq, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  unfold P
  rw [zmod_poly_sum_pow_card, coeff_sum_C_mul_X_pow]
  split_ifs with hdvd
  · have hdiv_le : n / p ≤ n := Nat.div_le_self n p
    rw [Finset.sum_eq_single (n / p)]
    · rw [Nat.div_mul_cancel hdvd, ite_eq_left rfl]
    · intro k _ hkn
      have hne : n ≠ k * p := by
        intro heq
        apply hkn
        rw [heq, Nat.mul_div_cancel k hp_prime.pos]
      rw [ite_eq_right hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv_le)))
  · apply Finset.sum_eq_zero
    intro k _
    have hne : n ≠ k * p := fun heq => hdvd ⟨k, by linarith⟩
    rw [ite_eq_right hne]

theorem coeff_mul_prime_pow_card_ps {p : ℕ} [Fact p.Prime] (S : PowerSeries (ZMod p)) (s : ℕ) :
    PowerSeries.coeff (s * p) (S ^ p) = PowerSeries.coeff s S := by
  have hp_prime : p.Prime := Fact.out
  rw [coeff_pow_card_ps, ite_eq_left (dvd_mul_left p s), Nat.mul_div_cancel s hp_prime.pos]

theorem pow_card_ps_injective {p : ℕ} [Fact p.Prime] {S₁ S₂ : PowerSeries (ZMod p)}
    (h : S₁ ^ p = S₂ ^ p) : S₁ = S₂ := by
  ext s
  rw [← coeff_mul_prime_pow_card_ps S₁ s, ← coeff_mul_prime_pow_card_ps S₂ s, h]

theorem derivative_pow_card_ps {p : ℕ} [Fact p.Prime] (S : PowerSeries (ZMod p)) :
    PowerSeries.derivative (S ^ p) = 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, map_zero, coeff_pow_card_ps]
  split_ifs with hdvd
  · have hcast0 : ((n : ZMod p) + 1) = 0 := by
      have h1 : ((n : ZMod p) + 1) = (((n + 1 : ℕ) : ZMod p)) := by push_cast; rfl
      rw [h1]
      exact (ZMod.natCast_eq_zero_iff (n + 1) p).mpr hdvd
    rw [hcast0, mul_zero]
  · rw [zero_mul]

/-- A formal power series in `(ZMod p)⟦X⟧` whose derivative vanishes and whose multiples-of-`p`
coefficients vanish is identically zero. -/
theorem eq_zero_of_derivative_eq_zero_and_mul_prime {p : ℕ} [Fact p.Prime]
    {D : PowerSeries (ZMod p)} (hder : PowerSeries.derivative D = 0)
    (hmul : ∀ s : ℕ, PowerSeries.coeff (s * p) D = 0) : D = 0 := by
  ext n
  rw [map_zero]
  by_cases hdvd : p ∣ n
  · obtain ⟨s, rfl⟩ := hdvd
    rw [mul_comm]
    exact hmul s
  · have hn0 : n ≠ 0 := fun h => hdvd (h ▸ dvd_zero p)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hd := congrArg (PowerSeries.coeff m) hder
    rw [PowerSeries.coeff_derivative, map_zero] at hd
    have hm1_nz : ((m : ZMod p) + 1) ≠ 0 := by
      have h1 : ((m : ZMod p) + 1) = (((m + 1 : ℕ) : ZMod p)) := by push_cast; rfl
      rw [h1]
      intro hz
      exact hdvd ((ZMod.natCast_eq_zero_iff (m + 1) p).mp hz)
    exact (mul_eq_zero.mp hd).resolve_right hm1_nz

/-- A formal power series `D ∈ (ZMod p)⟦X⟧` satisfying `D' = H * D` and vanishing on all
multiples-of-`p` degrees is identically zero. -/
theorem eq_zero_of_derivative_eq_mul_and_mul_prime {p : ℕ} [Fact p.Prime]
    {D H : PowerSeries (ZMod p)} (hder : PowerSeries.derivative D = H * D)
    (hmul : ∀ s : ℕ, PowerSeries.coeff (s * p) D = 0) : D = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hdvd : p ∣ n
    · obtain ⟨s, rfl⟩ := hdvd
      rw [mul_comm]
      exact hmul s
    · have hn0 : n ≠ 0 := fun h => hdvd (h ▸ dvd_zero p)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hd := congrArg (PowerSeries.coeff m) hder
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hd
      have hsum0 :
          ∑ q ∈ Finset.antidiagonal m,
            PowerSeries.coeff q.1 H * PowerSeries.coeff q.2 D = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hq_sum := Finset.mem_antidiagonal.mp hq
        rw [ih q.2 (by omega), mul_zero]
      rw [hsum0] at hd
      have hm1_nz : ((m : ZMod p) + 1) ≠ 0 := by
        have h1 : ((m : ZMod p) + 1) = (((m + 1 : ℕ) : ZMod p)) := by push_cast; rfl
        rw [h1]
        intro hz
        exact hdvd ((ZMod.natCast_eq_zero_iff (m + 1) p).mp hz)
      exact (mul_eq_zero.mp hd).resolve_right hm1_nz

theorem derivative_rescale_neg_one {R : Type*} [CommRing R] (S : PowerSeries R) :
    PowerSeries.derivative (PowerSeries.rescale (-1 : R) S) =
      -PowerSeries.rescale (-1 : R) (PowerSeries.derivative S) := by
  ext n
  rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ]
  ring

/-- Subring of `p`-divisible-exponent series: closed under `C`, addition, negation, multiplication,
and powers. -/
def IsPSparse (p : ℕ) (S : PowerSeries (ZMod p)) : Prop :=
  ∀ n : ℕ, ¬ p ∣ n → PowerSeries.coeff n S = 0

theorem isPSparse_pow_card {p : ℕ} [Fact p.Prime] (S : PowerSeries (ZMod p)) :
    IsPSparse p (S ^ p) := by
  intro n hndvd
  rw [coeff_pow_card_ps, ite_eq_right hndvd]

theorem isPSparse_C (p : ℕ) (c : ZMod p) : IsPSparse p (PowerSeries.C c) := by
  intro n hndvd
  have hn0 : n ≠ 0 := fun h => hndvd (h ▸ dvd_zero p)
  rw [PowerSeries.coeff_C, ite_eq_right hn0]

theorem IsPSparse.add {p : ℕ} {A B : PowerSeries (ZMod p)}
    (hA : IsPSparse p A) (hB : IsPSparse p B) : IsPSparse p (A + B) := by
  intro n hndvd
  rw [map_add, hA n hndvd, hB n hndvd, add_zero]

theorem IsPSparse.neg {p : ℕ} {A : PowerSeries (ZMod p)} (hA : IsPSparse p A) :
    IsPSparse p (-A) := by
  intro n hndvd
  rw [map_neg, hA n hndvd, neg_zero]

theorem IsPSparse.sub {p : ℕ} {A B : PowerSeries (ZMod p)}
    (hA : IsPSparse p A) (hB : IsPSparse p B) : IsPSparse p (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem IsPSparse.mul {p : ℕ} {A B : PowerSeries (ZMod p)}
    (hA : IsPSparse p A) (hB : IsPSparse p B) : IsPSparse p (A * B) := by
  intro n hndvd
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have hq_sum := Finset.mem_antidiagonal.mp hq
  by_cases h1 : p ∣ q.1
  · have h2 : ¬ p ∣ q.2 := fun h2 => hndvd (hq_sum ▸ dvd_add h1 h2)
    rw [hB q.2 h2, mul_zero]
  · rw [hA q.1 h1, zero_mul]

theorem IsPSparse.prod {ι : Type*} (p : ℕ) (s : Finset ι)
    (f : ι → PowerSeries (ZMod p)) (hf : ∀ i ∈ s, IsPSparse p (f i)) :
    IsPSparse p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isPSparse_C p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsPSparse.derivative_eq_zero {p : ℕ} [Fact p.Prime] {A : PowerSeries (ZMod p)}
    (hA : IsPSparse p A) : PowerSeries.derivative A = 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, map_zero]
  by_cases hdvd : p ∣ (n + 1)
  · have hcast0 : ((n : ZMod p) + 1) = 0 := by
      have h1 : ((n : ZMod p) + 1) = (((n + 1 : ℕ) : ZMod p)) := by push_cast; rfl
      rw [h1]
      exact (ZMod.natCast_eq_zero_iff (n + 1) p).mpr hdvd
    rw [hcast0, mul_zero]
  · rw [hA (n + 1) hdvd, zero_mul]

/-! ### 2. The Logarithmic Derivative Series `H(X) = ∑_{i=0}^∞ X^{p^i - 1}` and Full Proposition 1 -/

/-- The power-of-`p` indicator series `H(X) = ∑_{i=0}^∞ X^{p^i - 1} ∈ (ZMod p)⟦X⟧`. -/
noncomputable def ahPowerSumSeries (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n => if p ^ Nat.log p (n + 1) = n + 1 then 1 else 0

/-- The positive prime-power series `∑_{i=1}^∞ X^{p^i} ∈ (ZMod p)⟦X⟧` appearing in `AH.tex`
Equation `(4)`. -/
noncomputable def ahPrimePowerSeries (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n => if p ≤ n ∧ p ^ Nat.log p n = n then 1 else 0

/-- Differential equation `E_p'(X) = H(X) * E_p(X)` in `(ZMod p)⟦X⟧`. -/
theorem Ep_derivative_eq (p : ℕ) [Fact p.Prime] :
    PowerSeries.derivative (Ep p) = ahPowerSumSeries p * Ep p := by
  rw [mul_comm]
  ext m
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  have hd_q := congrArg (PowerSeries.coeff m) (artinHasseSeries_derivative p)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hd_q
  let lhsZ : ZLocal p :=
    ⟨u p (m + 1), u_mem_zLocal p (m + 1)⟩ * (((m + 1 : ℕ) : ZLocal p))
  let rhsZ : ZLocal p :=
    ∑ q ∈ Finset.antidiagonal m,
      ⟨u p q.1, u_mem_zLocal p q.1⟩ *
        (if p ^ Nat.log p (q.2 + 1) = q.2 + 1 then (1 : ZLocal p) else 0)
  have heqZ : lhsZ = rhsZ := by
    ext
    change u p (m + 1) * (((m + 1 : ℕ) : ℚ)) = _
    have hcast_m : (((m + 1 : ℕ) : ℚ)) = (m : ℚ) + 1 := by push_cast; rfl
    rw [hcast_m]
    unfold u
    rw [hd_q]
    unfold rhsZ
    push_cast
    apply Finset.sum_congr rfl
    intro q _
    rw [coeff_derivative_artinHasseLog]
    unfold u
    split_ifs <;> simp
  have hmod := congrArg (toZMod p) heqZ
  unfold lhsZ rhsZ at hmod
  rw [map_mul, toZMod_natCast, map_sum] at hmod
  unfold Ep ahPowerSumSeries a
  rw [PowerSeries.coeff_mk]
  have hcast : ((m : ZMod p) + 1) = (((m + 1 : ℕ) : ZMod p)) := by push_cast; rfl
  rw [hcast, hmod]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-- Self-similarity equation `H(X) = 1 + X^{p - 1} * H(X)^p` in `(ZMod p)⟦X⟧`. -/
theorem ahPowerSumSeries_eq_one_add (p : ℕ) [Fact p.Prime] :
    ahPowerSumSeries p =
      1 + (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) * (ahPowerSumSeries p) ^ p := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 < p := hp_prime.one_lt
  ext n
  rw [map_add, PowerSeries.coeff_one]
  unfold ahPowerSumSeries
  rw [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0_lt : 0 < p - 1 := by omega
    have hX0 :
        PowerSeries.coeff 0
          ((PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) *
            (PowerSeries.mk fun k => if p ^ Nat.log p (k + 1) = k + 1 then (1 : ZMod p) else 0) ^ p) = 0 :=
      (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) 0 h0_lt
    rw [hX0, add_zero, Nat.log_one_right, pow_zero]
    simp
  · have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
    rw [ite_eq_right hn0, zero_add]
    by_cases hlt : n < p - 1
    · have hX0 :
          PowerSeries.coeff n
            ((PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) *
              (PowerSeries.mk fun k => if p ^ Nat.log p (k + 1) = k + 1 then (1 : ZMod p) else 0) ^ p) = 0 :=
        (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) n hlt
      rw [hX0]
      have hlog0 : Nat.log p (n + 1) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      rw [hlog0, pow_zero]
      have hne1 : (1 : ℕ) ≠ n + 1 := by omega
      rw [ite_eq_right hne1]
    · set m := n - (p - 1)
      have hn_eq : n = m + (p - 1) := by omega
      rw [hn_eq, mul_comm ((PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1)),
        PowerSeries.coeff_mul_X_pow, coeff_pow_card_ps]
      by_cases hdvd : p ∣ m
      · obtain ⟨k, hk⟩ := hdvd
        rw [hk]
        have hkp : p ∣ p * k := dvd_mul_right p k
        rw [ite_eq_left hkp, Nat.mul_div_cancel_left k hp_prime.pos, PowerSeries.coeff_mk]
        have hnp1 : p * k + (p - 1) + 1 = (k + 1) * p := by
          zify [hp_prime.pos]
          ring
        rw [hnp1]
        have hlog_succ : Nat.log p ((k + 1) * p) = Nat.log p (k + 1) + 1 :=
          Nat.log_mul_base hp1 (Nat.succ_ne_zero k)
        rw [hlog_succ, _root_.pow_succ]
        by_cases hpow : p ^ Nat.log p (k + 1) = k + 1
        · have hpow2 : p ^ Nat.log p (k + 1) * p = (k + 1) * p := congrArg (· * p) hpow
          rw [ite_eq_left hpow, ite_eq_left hpow2]
        · have hpow2 : p ^ Nat.log p (k + 1) * p ≠ (k + 1) * p :=
            fun h => hpow (Nat.eq_of_mul_eq_mul_right hp_prime.pos h)
          rw [ite_eq_right hpow, ite_eq_right hpow2]
      · rw [ite_eq_right hdvd]
        have hnot_pow : p ^ Nat.log p (m + (p - 1) + 1) ≠ m + (p - 1) + 1 := by
          intro hpow
          apply hdvd
          have hge_p : p ≤ m + (p - 1) + 1 := by omega
          have hlog_pos : 1 ≤ Nat.log p (m + (p - 1) + 1) := by
            by_contra h0
            have hz : Nat.log p (m + (p - 1) + 1) = 0 := by omega
            rw [hz, pow_zero] at hpow
            omega
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.mpr hlog_pos
          have hpdvd_tot : p ∣ (m + (p - 1) + 1) := by
            rw [← hpow, hj, _root_.pow_succ']
            exact dvd_mul_right p (p ^ j)
          have hrew_m : m + (p - 1) + 1 = m + p := by omega
          rw [hrew_m] at hpdvd_tot
          exact (Nat.dvd_add_self_right.mp hpdvd_tot)
        rw [ite_eq_right hnot_pow]

/-- Exact relation `X^p * H(X)^p = ∑_{i=1}^∞ X^{p^i}`. -/
theorem X_pow_mul_ahPowerSumSeries_pow_eq (p : ℕ) [Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p * (ahPowerSumSeries p) ^ p =
      ahPrimePowerSeries p := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 < p := hp_prime.one_lt
  ext n
  unfold ahPrimePowerSeries
  rw [PowerSeries.coeff_mk]
  by_cases hge : p ≤ n
  · set m := n - p
    have hn_eq : n = m + p := by omega
    rw [hn_eq, mul_comm, PowerSeries.coeff_mul_X_pow, coeff_pow_card_ps]
    by_cases hdvd : p ∣ m
    · obtain ⟨k, hk⟩ := hdvd
      rw [hk]
      have hkp : p ∣ p * k := dvd_mul_right p k
      rw [ite_eq_left hkp, Nat.mul_div_cancel_left k hp_prime.pos]
      unfold ahPowerSumSeries
      rw [PowerSeries.coeff_mk]
      have hmp : p * k + p = (k + 1) * p := by ring
      have hge'' : p ≤ (k + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos k)
      rw [hmp, Nat.log_mul_base hp1 (Nat.succ_ne_zero k), _root_.pow_succ]
      by_cases hpow : p ^ Nat.log p (k + 1) = k + 1
      · have hcond : p ≤ (k + 1) * p ∧ p ^ Nat.log p (k + 1) * p = (k + 1) * p :=
          ⟨hge'', congrArg (· * p) hpow⟩
        rw [ite_eq_left hpow, ite_eq_left hcond]
      · have hcond : ¬ (p ≤ (k + 1) * p ∧ p ^ Nat.log p (k + 1) * p = (k + 1) * p) :=
          fun h => hpow (Nat.eq_of_mul_eq_mul_right hp_prime.pos h.2)
        rw [ite_eq_right hpow, ite_eq_right hcond]
    · rw [ite_eq_right hdvd]
      have hcond : ¬ (p ≤ m + p ∧ p ^ Nat.log p (m + p) = m + p) := by
        rintro ⟨_, hpow⟩
        apply hdvd
        have hlog_pos : 1 ≤ Nat.log p (m + p) := by
          by_contra h0
          have hz : Nat.log p (m + p) = 0 := by omega
          rw [hz, pow_zero] at hpow
          omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.mpr hlog_pos
        have hpdvd : p ∣ (m + p) := by
          rw [← hpow, hj, _root_.pow_succ']
          exact dvd_mul_right p (p ^ j)
        exact Nat.dvd_add_self_right.mp hpdvd
      rw [ite_eq_right hcond]
  · have hlt : n < p := Nat.lt_of_not_le hge
    have hX0 :
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries (ZMod p)) ^ p * (ahPowerSumSeries p) ^ p) = 0 :=
      (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) n hlt
    have hcond : ¬ (p ≤ n ∧ p ^ Nat.log p n = n) := fun h => hge h.1
    rw [hX0, ite_eq_right hcond]

theorem sub_one_pow_card_ps {p : ℕ} [Fact p.Prime] (S : PowerSeries (ZMod p)) :
    (S - 1) ^ p = S ^ p - 1 := by
  have hp_prime : p.Prime := Fact.out
  ext n
  rw [coeff_pow_card_ps]
  conv_rhs => rw [map_sub, coeff_pow_card_ps, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [map_sub, PowerSeries.coeff_one]
  · have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
    rw [ite_eq_right hn0, sub_zero]
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      have hk0 : k ≠ 0 := by
        intro hk
        rw [hk, mul_zero] at hn0
        exact hn0 rfl
      rw [Nat.mul_div_cancel_left k hp_prime.pos, map_sub, PowerSeries.coeff_one,
        ite_eq_right hk0, sub_zero]
    · rfl

/-- Fundamental algebraic relation `H^p * (T^{p - 1} - 1) = -1` in `(ZMod p)⟦X⟧`, where
`H = ahPowerSumSeries p` and `T = ahPrimePowerSeries p = X^p * H^p`. -/
theorem ahPowerSumSeries_pow_mul_primePower_pow_sub_one (p : ℕ) [Fact p.Prime] :
    (ahPowerSumSeries p) ^ p * ((ahPrimePowerSeries p) ^ (p - 1) - 1) = -1 := by
  have hp_prime : p.Prime := Fact.out
  have hH : ahPowerSumSeries p - 1 =
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) * (ahPowerSumSeries p) ^ p := by
    linear_combination ahPowerSumSeries_eq_one_add p
  have hHp := congrArg (fun S => S ^ p) hH
  rw [sub_one_pow_card_ps, mul_pow, ← pow_mul, mul_comm (p - 1) p, pow_mul] at hHp
  have hexp : ((ahPowerSumSeries p) ^ p) ^ p =
      ((ahPowerSumSeries p) ^ p) ^ (p - 1) * (ahPowerSumSeries p) ^ p := by
    conv_lhs =>
      arg 2
      rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp_prime.pos).symm]
    rw [_root_.pow_succ]
  rw [hexp, ← mul_assoc, ← mul_pow, X_pow_mul_ahPowerSumSeries_pow_eq p] at hHp
  linear_combination -hHp

theorem isPSparse_ahPrimePowerSeries (p : ℕ) [Fact p.Prime] :
    IsPSparse p (ahPrimePowerSeries p) := by
  rw [← X_pow_mul_ahPowerSumSeries_pow_eq p]
  exact (isPSparse_pow_card _).mul (isPSparse_pow_card _)

theorem rescale_neg_one_ahPowerSumSeries {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries.rescale (-1 : ZMod p) (ahPowerSumSeries p) = ahPowerSumSeries p := by
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  ext n
  rw [PowerSeries.coeff_rescale]
  unfold ahPowerSumSeries
  rw [PowerSeries.coeff_mk]
  split_ifs with hpow
  · have heven_n : Even n := by
      have hodd_n1 : Odd (n + 1) := by
        rw [← hpow]
        exact hodd_p.pow
      rcases hodd_n1 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    rw [heven_n.neg_one_pow, mul_one]
  · rw [mul_zero]

theorem rescale_neg_one_ahPrimePowerSeries {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries.rescale (-1 : ZMod p) (ahPrimePowerSeries p) = -ahPrimePowerSeries p := by
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  ext n
  rw [PowerSeries.coeff_rescale, map_neg]
  unfold ahPrimePowerSeries
  rw [PowerSeries.coeff_mk]
  split_ifs with hcond
  · have hodd_n : Odd n := by
      rw [← hcond.2]
      exact hodd_p.pow
    rw [hodd_n.neg_one_pow, neg_one_mul]
  · rw [mul_zero, neg_zero]

/-! ### 3. Explicit Reconstruction of `E_p(X)` from `G(-X^p)` and Full Proposition 1 -/

/-- The `j`-th polynomial factor `∏_{k=j+1}^{p-1} (k - T)` in `(ZMod p)⟦X⟧`, where
`T = ∑_{i=1}^∞ X^{p^i}`. -/
noncomputable def ahReconFactor (p j : ℕ) : PowerSeries (ZMod p) :=
  ∏ k ∈ Finset.Ico (j + 1) p,
    (PowerSeries.C (k : ZMod p) - ahPrimePowerSeries p)

/-- The universal `p`-block reconstruction factor
`B_p(X) = ∑_{j=0}^{p-1} X^j ∏_{k=j+1}^{p-1} (k - T) ∈ (ZMod p)⟦X⟧`. -/
noncomputable def ahReconSeries (p : ℕ) : PowerSeries (ZMod p) :=
  ∑ j ∈ Finset.range p,
    (PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j

theorem isPSparse_ahReconFactor (p : ℕ) [Fact p.Prime] (j : ℕ) :
    IsPSparse p (ahReconFactor p j) := by
  unfold ahReconFactor
  apply IsPSparse.prod
  intro k _
  exact (isPSparse_C p _).sub (isPSparse_ahPrimePowerSeries p)

theorem coeff_mul_prime_X_pow_mul_isPSparse {p : ℕ} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < p)
    {A : PowerSeries (ZMod p)} (hA : IsPSparse p A) (s : ℕ) :
    PowerSeries.coeff (s * p) ((PowerSeries.X : PowerSeries (ZMod p)) ^ j * A) = 0 := by
  by_cases hge : j ≤ s * p
  · set m := s * p - j
    have hsp : s * p = m + j := by omega
    rw [hsp, mul_comm, PowerSeries.coeff_mul_X_pow]
    apply hA m
    intro hdvd
    have hpdvd_j : p ∣ j := by
      have htot : p ∣ (m + j) := hsp ▸ dvd_mul_left p s
      exact (Nat.dvd_add_right hdvd).mp htot
    exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hpdvd_j) hj2
  · exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) (s * p) (Nat.lt_of_not_le hge)

theorem derivative_mul_ps {R : Type*} [CommRing R] (A B : PowerSeries R) :
    PowerSeries.derivative (A * B) =
      PowerSeries.derivative A * B + A * PowerSeries.derivative B := by
  rw [(PowerSeries.derivative (R := R)).leibniz A B, smul_eq_mul, smul_eq_mul]
  ring

theorem derivative_X_pow_ps {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.derivative ((PowerSeries.X : PowerSeries R) ^ j) =
      PowerSeries.C (j : R) * (PowerSeries.X : PowerSeries R) ^ (j - 1) := by
  rw [← Polynomial.coe_X, ← Polynomial.coe_pow]
  ext n
  rw [PowerSeries.coeff_derivative, Polynomial.coeff_coe, Polynomial.coeff_X_pow,
    PowerSeries.coeff_C_mul, ← Polynomial.coe_pow, Polynomial.coeff_coe,
    Polynomial.coeff_X_pow]
  by_cases h : n + 1 = j
  · have h2 : n = j - 1 := by omega
    rw [ite_eq_left h, ite_eq_left h2]
    subst h
    push_cast
    ring
  · have h2 : n ≠ j - 1 := by omega
    rw [ite_eq_right h, ite_eq_right h2, zero_mul, mul_zero]

theorem algebraMap_ps_eq_C {R : Type*} [CommRing R] (c : R) :
    algebraMap R (PowerSeries R) c = PowerSeries.C c := by
  ext n
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, PowerSeries.coeff_one,
    PowerSeries.coeff_C]
  split_ifs <;> simp

theorem prod_C_sub_X_eq_X_pow_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∏ k ∈ Finset.Ico 1 p,
      (Polynomial.C (k : ZMod p) - (Polynomial.X : Polynomial (ZMod p)))) =
    (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1 := by
  have hp_prime : p.Prime := Fact.out
  have heven_p1 : Even (p - 1) := by
    rcases hp_prime.odd_of_ne_two hp2 with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hbm := congrArg (fun f => f.comp (-(Polynomial.X : Polynomial (ZMod p)))) (blockPoly_mod_p p)
  have hLHS :
      (Polynomial.map (Int.castRingHom (ZMod p)) (blockPoly p)).comp (-Polynomial.X) =
        ∏ k ∈ Finset.Ico 1 p, (Polynomial.C (k : ZMod p) - Polynomial.X) := by
    unfold blockPoly
    rw [Polynomial.map_prod, Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro k _
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    ring
  have hRHS :
      ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1).comp (-Polynomial.X) =
        Polynomial.X ^ (p - 1) - 1 := by
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    have hneg : (-(Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) = Polynomial.X ^ (p - 1) := by
      have h1 : (-(Polynomial.X : Polynomial (ZMod p))) = (-1) * Polynomial.X := by ring
      rw [h1, mul_pow, heven_p1.neg_one_pow, one_mul]
    rw [hneg]
  rw [← hLHS, hbm, hRHS]

theorem derivative_finset_prod_poly {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial R) :
    Polynomial.derivative (∏ k ∈ s, f k) =
      ∑ j ∈ s, (∏ k ∈ s.erase j, f k) * Polynomial.derivative (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    have hhead :
        Polynomial.derivative (f a) * (∏ k ∈ s, f k) =
          (∏ k ∈ s, f k) * Polynomial.derivative (f a) := mul_comm _ _
    rw [hhead]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm,
      Finset.prod_insert (fun hmem => ha (Finset.mem_of_mem_erase hmem)), mul_assoc]

theorem sum_prod_erase_C_sub_X_eq_X_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ j ∈ Finset.Ico 1 p,
      ∏ k ∈ (Finset.Ico 1 p).erase j,
        (Polynomial.C (k : ZMod p) - (Polynomial.X : Polynomial (ZMod p)))) =
    (Polynomial.X : Polynomial (ZMod p)) ^ (p - 2) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hder := congrArg Polynomial.derivative (prod_C_sub_X_eq_X_pow_sub_one hp2)
  rw [derivative_finset_prod_poly] at hder
  have hLHS :
      (∑ j ∈ Finset.Ico 1 p,
        (∏ k ∈ (Finset.Ico 1 p).erase j,
          (Polynomial.C (k : ZMod p) - Polynomial.X)) *
        Polynomial.derivative (Polynomial.C (j : ZMod p) - Polynomial.X)) =
      -(∑ j ∈ Finset.Ico 1 p,
        ∏ k ∈ (Finset.Ico 1 p).erase j,
          (Polynomial.C (k : ZMod p) - Polynomial.X)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp
  have hp1_cast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have h0 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have hc : (((p - 1) + 1 : ℕ) : ZMod p) = (p : ZMod p) :=
        congrArg Nat.cast (show (p - 1) + 1 = p by omega)
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hc
      exact hc
    exact eq_neg_of_add_eq_zero_left h0
  have hRHS :
      Polynomial.derivative ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1) =
        -Polynomial.X ^ (p - 2) := by
    rw [map_sub, Polynomial.derivative_one, sub_zero]
    have hp1_eq : p - 1 = (p - 2) + 1 := by omega
    rw [hp1_eq, Polynomial.derivative_pow_succ, Polynomial.derivative_X, mul_one,
      ← Nat.cast_one, ← Nat.cast_add, ← hp1_eq, hp1_cast, Polynomial.C_neg, map_one, neg_one_mul]
  rw [hLHS, hRHS] at hder
  exact neg_injective hder

theorem ahReconFactor_zero_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ahReconFactor p 0 = (ahPrimePowerSeries p) ^ (p - 1) - 1 := by
  let evT : Polynomial (ZMod p) →+* PowerSeries (ZMod p) :=
    Polynomial.eval₂RingHom (algebraMap (ZMod p) (PowerSeries (ZMod p))) (ahPrimePowerSeries p)
  have h := congrArg evT (prod_C_sub_X_eq_X_pow_sub_one hp2)
  unfold ahReconFactor
  simpa [evT, map_prod, map_sub, map_pow, map_one, Polynomial.eval₂_C, Polynomial.eval₂_X,
    algebraMap_ps_eq_C] using h

theorem sum_prod_erase_C_sub_primePower_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ j ∈ Finset.Ico 1 p,
      ∏ k ∈ (Finset.Ico 1 p).erase j,
        (PowerSeries.C (k : ZMod p) - ahPrimePowerSeries p)) =
    (ahPrimePowerSeries p) ^ (p - 2) := by
  let evT : Polynomial (ZMod p) →+* PowerSeries (ZMod p) :=
    Polynomial.eval₂RingHom (algebraMap (ZMod p) (PowerSeries (ZMod p))) (ahPrimePowerSeries p)
  have h := congrArg evT (sum_prod_erase_C_sub_X_eq_X_pow hp2)
  simpa [evT, map_sum, map_prod, map_sub, map_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
    algebraMap_ps_eq_C] using h

theorem ahReconSeries_derivative_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries.derivative (ahReconSeries p) = ahPowerSumSeries p * ahReconSeries p := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp_prime.pos
  have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
  have hB_split :
      ahReconSeries p =
        ahReconFactor p 0 +
          ∑ j ∈ Finset.Ico 1 p,
            (PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j := by
    unfold ahReconSeries
    rw [hrange, Finset.sum_insert h0_not_mem, pow_zero, one_mul]
  rw [hB_split, map_add, (isPSparse_ahReconFactor p 0).derivative_eq_zero, zero_add, map_sum]
  have hterm :
      ∀ j ∈ Finset.Ico 1 p,
        PowerSeries.derivative
            ((PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j) =
          (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) * ahReconFactor p (j - 1) +
            (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) * (ahPowerSumSeries p) ^ p *
              ((PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [derivative_mul_ps, (isPSparse_ahReconFactor p j).derivative_eq_zero, mul_zero, add_zero,
      derivative_X_pow_ps hj.1]
    have hrec :
        (PowerSeries.C (j : ZMod p) - ahPrimePowerSeries p) * ahReconFactor p j =
          ahReconFactor p (j - 1) := by
      unfold ahReconFactor
      have hIco : Finset.Ico (j - 1 + 1) p = insert j (Finset.Ico (j + 1) p) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.prod_insert (by simp)]
    have hCj :
        PowerSeries.C (j : ZMod p) * (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) *
            ahReconFactor p j =
          (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) *
              ((PowerSeries.C (j : ZMod p) - ahPrimePowerSeries p) * ahReconFactor p j) +
            (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) * ahPrimePowerSeries p *
              ahReconFactor p j := by
      ring
    rw [hCj, hrec, ← X_pow_mul_ahPowerSumSeries_pow_eq p]
    have hXpow :
        (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) *
            ((PowerSeries.X : PowerSeries (ZMod p)) ^ p * (ahPowerSumSeries p) ^ p) *
            ahReconFactor p j =
          (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) * (ahPowerSumSeries p) ^ p *
            ((PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j) := by
      have hexp :
          (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) *
              (PowerSeries.X : PowerSeries (ZMod p)) ^ p =
            (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) *
              (PowerSeries.X : PowerSeries (ZMod p)) ^ j := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) *
            ((PowerSeries.X : PowerSeries (ZMod p)) ^ p * (ahPowerSumSeries p) ^ p) *
            ahReconFactor p j
        _ = ((PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) *
              (PowerSeries.X : PowerSeries (ZMod p)) ^ p) *
            (ahPowerSumSeries p) ^ p * ahReconFactor p j := by ring
        _ = (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) * (ahPowerSumSeries p) ^ p *
            ((PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j) := by
          rw [hexp]
          ring
    rw [hXpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← hB_split]
  have hsum1 :
      (∑ j ∈ Finset.Ico 1 p,
        (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) * ahReconFactor p (j - 1)) =
      ahReconSeries p - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) := by
    have hbij :
        (∑ j ∈ Finset.Ico 1 p,
          (PowerSeries.X : PowerSeries (ZMod p)) ^ (j - 1) * ahReconFactor p (j - 1)) =
        ∑ m ∈ Finset.range (p - 1),
          (PowerSeries.X : PowerSeries (ZMod p)) ^ m * ahReconFactor p m := by
      refine Finset.sum_bij' (fun j _ => j - 1) (fun m _ => m + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Ico]
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        omega
      · intro m _
        rfl
      · intros
        rfl
    rw [hbij]
    unfold ahReconSeries
    conv_rhs =>
      arg 1
      arg 1
      rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp1).symm]
    rw [Finset.sum_range_succ]
    have htop : ahReconFactor p (p - 1) = 1 := by
      unfold ahReconFactor
      have hempty : Finset.Ico (p - 1 + 1) p = ∅ := by
        ext k
        simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
        omega
      rw [hempty, Finset.prod_empty]
    rw [htop, mul_one]
    ring
  have hP0 :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) * (ahPowerSumSeries p) ^ p *
          (ahReconSeries p - ahReconFactor p 0) =
        (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) * (ahPowerSumSeries p) ^ p *
          ahReconSeries p +
        (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) := by
    rw [ahReconFactor_zero_eq hp2, mul_sub]
    have hrel :
        (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) * (ahPowerSumSeries p) ^ p *
            ((ahPrimePowerSeries p) ^ (p - 1) - 1) =
          -(PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1) := by
      rw [mul_assoc, ahPowerSumSeries_pow_mul_primePower_pow_sub_one p, mul_neg_one]
    rw [hrel]
    ring
  have hsub_P0 :
      (ahReconFactor p 0 +
          ∑ j ∈ Finset.Ico 1 p,
            (PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j) -
        ahReconFactor p 0 =
      ∑ j ∈ Finset.Ico 1 p,
        (PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j := by
    ring
  rw [← hsub_P0, ← hB_split, hsum1, hP0]
  conv_rhs => rw [ahPowerSumSeries_eq_one_add p]
  ring

/-- **Explicit Subsequence Reconstruction Theorem**:
The full modulo-`p` Artin–Hasse power series `E_p(X) = ∑_{n≥0} a_n X^n ∈ (ZMod p)⟦X⟧` is
uniquely and explicitly reconstructed from its `p`-subsequence `G(-X^p) = ∑_{s≥0} a_{s p} X^{s p}`
by `E_p(X) = - G(-X)^p * H(X)^p * B_p(X)`. -/
theorem Ep_reconstruction_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Ep p =
      -((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) *
        (ahPowerSumSeries p) ^ p * ahReconSeries p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  set R :=
    -((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) *
      (ahPowerSumSeries p) ^ p * ahReconSeries p
  suffices hzero : Ep p - R = 0 from sub_eq_zero.mp hzero
  refine eq_zero_of_derivative_eq_mul_and_mul_prime (H := ahPowerSumSeries p) ?_ ?_
  · rw [map_sub, Ep_derivative_eq p]
    have hR_der : PowerSeries.derivative R = ahPowerSumSeries p * R := by
      unfold R
      rw [derivative_mul_ps, derivative_mul_ps, map_neg,
        derivative_pow_card_ps, derivative_pow_card_ps, ahReconSeries_derivative_eq hp2]
      ring
    rw [hR_der, mul_sub]
  · intro s
    rw [map_sub]
    unfold R ahReconSeries
    rw [Finset.mul_sum, map_sum]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hrest :
        (∑ j ∈ Finset.Ico 1 p,
          PowerSeries.coeff (s * p)
            (-((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * (ahPowerSumSeries p) ^ p *
              ((PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hrew :
          -((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * (ahPowerSumSeries p) ^ p *
              ((PowerSeries.X : PowerSeries (ZMod p)) ^ j * ahReconFactor p j) =
            (PowerSeries.X : PowerSeries (ZMod p)) ^ j *
              ((-((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * (ahPowerSumSeries p) ^ p) *
                ahReconFactor p j) := by
        ring
      rw [hrew]
      have hspA :
          IsPSparse p
            ((-((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * (ahPowerSumSeries p) ^ p) *
              ahReconFactor p j) :=
        (((isPSparse_pow_card _).neg).mul (isPSparse_pow_card _)).mul
          (isPSparse_ahReconFactor p j)
      exact coeff_mul_prime_X_pow_mul_isPSparse hj.1 hj.2 hspA s
    rw [hrest, add_zero, pow_zero, one_mul, ahReconFactor_zero_eq hp2]
    have hunit :
        -((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * (ahPowerSumSeries p) ^ p *
            ((ahPrimePowerSeries p) ^ (p - 1) - 1) =
          (PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p := by
      calc -((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * (ahPowerSumSeries p) ^ p *
              ((ahPrimePowerSeries p) ^ (p - 1) - 1)
        _ = -((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) *
              ((ahPowerSumSeries p) ^ p * ((ahPrimePowerSeries p) ^ (p - 1) - 1)) := by ring
        _ = (PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p := by
          rw [ahPowerSumSeries_pow_mul_primePower_pow_sub_one p]
          ring
    rw [hunit, coeff_mul_prime_pow_card_ps, PowerSeries.coeff_rescale]
    unfold Ep G
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hsq : (-1 : ZMod p) ^ s * ((-1 : ZMod p) ^ s * a p (s * p)) = a p (s * p) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul s).neg_one_pow, one_mul]
    rw [hsq, sub_self]

/-- Product identity for complementary `p`-block factors:
for `1 ≤ j < p`, `(-1)^{p - j} * P_j(T) * P_{p - j}(-X) = ∏_{k ∈ (Ico 1 p).erase j} (k - T)`. -/
theorem neg_one_pow_mul_ahReconFactor_mul_rescale {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < p) :
    PowerSeries.C ((-1 : ZMod p) ^ (p - j)) * ahReconFactor p j *
        PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p (p - j)) =
      ∏ k ∈ (Finset.Ico 1 p).erase j,
        (PowerSeries.C (k : ZMod p) - ahPrimePowerSeries p) := by
  have hp_prime : p.Prime := Fact.out
  have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
  have hsign : (-1 : ZMod p) ^ (p - j) = (-1 : ZMod p) ^ (j - 1) := by
    have heven_sum : Even ((p - j) + (j - 1)) := by
      rcases hodd_p with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have hprod : (-1 : ZMod p) ^ (p - j) * (-1 : ZMod p) ^ (j - 1) = 1 := by
      rw [← pow_add]
      exact heven_sum.neg_one_pow
    have hsq : (-1 : ZMod p) ^ (j - 1) * (-1 : ZMod p) ^ (j - 1) = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul (j - 1)).neg_one_pow
    calc (-1 : ZMod p) ^ (p - j)
      _ = (-1 : ZMod p) ^ (p - j) * 1 := (mul_one _).symm
      _ = (-1 : ZMod p) ^ (p - j) * ((-1 : ZMod p) ^ (j - 1) * (-1 : ZMod p) ^ (j - 1)) := by
        rw [hsq]
      _ = ((-1 : ZMod p) ^ (p - j) * (-1 : ZMod p) ^ (j - 1)) * (-1 : ZMod p) ^ (j - 1) := by
        ring
      _ = (-1 : ZMod p) ^ (j - 1) := by rw [hprod, one_mul]
  have hcard : (Finset.Ico (p - j + 1) p).card = j - 1 := by
    rw [Nat.card_Ico]
    omega
  have hresc :
      PowerSeries.C ((-1 : ZMod p) ^ (p - j)) *
          PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p (p - j)) =
        ∏ k ∈ Finset.Ico 1 j,
          (PowerSeries.C (k : ZMod p) - ahPrimePowerSeries p) := by
    rw [hsign, ← hcard]
    unfold ahReconFactor
    rw [map_prod, map_pow, Finset.pow_card_mul_prod]
    refine Finset.prod_bij' (fun m _ => p - m) (fun k _ => p - k) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ico] at hm ⊢
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hresc_C :
          PowerSeries.rescale (-1 : ZMod p) (PowerSeries.C (m : ZMod p)) =
            PowerSeries.C (m : ZMod p) := by
        ext n
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [ite_eq_right (Nat.ne_of_gt hn), mul_zero]
      rw [map_sub, hresc_C, rescale_neg_one_ahPrimePowerSeries hp2]
      have hpm : ((p - m : ℕ) : ZMod p) = -(m : ZMod p) := by
        have h0 : ((p - m : ℕ) : ZMod p) + (m : ZMod p) = 0 := by
          have hc : (((p - m) + m : ℕ) : ZMod p) = (p : ZMod p) :=
            congrArg Nat.cast (show (p - m) + m = p by omega)
          rw [Nat.cast_add, ZMod.natCast_self] at hc
          exact hc
        exact eq_neg_of_add_eq_zero_left h0
      rw [hpm, map_neg, map_one, map_neg]
      ring
  have hmul :
      PowerSeries.C ((-1 : ZMod p) ^ (p - j)) * ahReconFactor p j *
          PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p (p - j)) =
        (∏ k ∈ Finset.Ico 1 j,
          (PowerSeries.C (k : ZMod p) - ahPrimePowerSeries p)) * ahReconFactor p j := by
    calc PowerSeries.C ((-1 : ZMod p) ^ (p - j)) * ahReconFactor p j *
            PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p (p - j))
      _ = (PowerSeries.C ((-1 : ZMod p) ^ (p - j)) *
            PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p (p - j))) *
          ahReconFactor p j := by ring
      _ = (∏ k ∈ Finset.Ico 1 j,
            (PowerSeries.C (k : ZMod p) - ahPrimePowerSeries p)) * ahReconFactor p j := by
        rw [hresc]
  rw [hmul]
  unfold ahReconFactor
  have hdisj : Disjoint (Finset.Ico 1 j) (Finset.Ico (j + 1) p) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Ico] at hk1 hk2
    omega
  rw [← Finset.prod_union hdisj]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_erase]
  omega

/-- Norm identity `H(X)^p * B_p(X) * B_p(-X) = 1` in `(ZMod p)⟦X⟧`. -/
theorem ahPowerSumSeries_pow_mul_ahReconSeries_mul_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (ahPowerSumSeries p) ^ p * ahReconSeries p *
      PowerSeries.rescale (-1 : ZMod p) (ahReconSeries p) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  set Q :=
    (ahPowerSumSeries p) ^ p * ahReconSeries p *
      PowerSeries.rescale (-1 : ZMod p) (ahReconSeries p) - 1
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  refine eq_zero_of_derivative_eq_zero_and_mul_prime ?_ ?_
  · unfold Q
    rw [map_sub, PowerSeries.derivative_one, sub_zero, derivative_mul_ps, derivative_mul_ps,
      derivative_pow_card_ps, zero_mul, zero_add, ahReconSeries_derivative_eq hp2,
      derivative_rescale_neg_one, ahReconSeries_derivative_eq hp2, map_mul,
      rescale_neg_one_ahPowerSumSeries hp2]
    ring
  · intro s
    unfold Q
    rw [map_sub]
    have hprod_expand :
        ahReconSeries p * PowerSeries.rescale (-1 : ZMod p) (ahReconSeries p) =
          ∑ x ∈ Finset.range p ×ˢ Finset.range p,
            (PowerSeries.X : PowerSeries (ZMod p)) ^ (x.1 + x.2) *
              (PowerSeries.C ((-1 : ZMod p) ^ x.2) * ahReconFactor p x.1 *
                PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p x.2)) := by
      unfold ahReconSeries
      rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      rintro ⟨j, r⟩ _
      rw [map_mul, map_pow, PowerSeries.rescale_X]
      have hnegX :
          (PowerSeries.C (-1 : ZMod p) * (PowerSeries.X : PowerSeries (ZMod p))) ^ r =
            PowerSeries.C ((-1 : ZMod p) ^ r) * (PowerSeries.X : PowerSeries (ZMod p)) ^ r := by
        rw [mul_pow, ← map_pow]
      rw [hnegX, pow_add]
      ring
    rw [mul_assoc ((ahPowerSumSeries p) ^ p), hprod_expand, Finset.mul_sum, map_sum]
    set S := Finset.range p ×ˢ Finset.range p
    let term : ℕ × ℕ → PowerSeries (ZMod p) := fun x =>
      (ahPowerSumSeries p) ^ p *
        ((PowerSeries.X : PowerSeries (ZMod p)) ^ (x.1 + x.2) *
          (PowerSeries.C ((-1 : ZMod p) ^ x.2) * ahReconFactor p x.1 *
            PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p x.2)))
    change (∑ x ∈ S, PowerSeries.coeff (s * p) (term x)) - PowerSeries.coeff (s * p) 1 = 0
    have hsp_resc : ∀ r : ℕ, IsPSparse p (PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p r)) := by
      intro r n hndvd
      rw [PowerSeries.coeff_rescale, isPSparse_ahReconFactor p r n hndvd, mul_zero]
    have hvanish :
        ∀ x ∈ S, x.1 + x.2 ≠ 0 → x.1 + x.2 ≠ p →
          PowerSeries.coeff (s * p) (term x) = 0 := by
      rintro ⟨j, r⟩ hx hne0 hnep
      simp only [S, Finset.mem_product, Finset.mem_range] at hx
      set m := (j + r) % p
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : (j + r) % p = 0 := by omega
        rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨q, hq⟩
        have hlt_2p : j + r < p * 2 := by omega
        have hq_lt2 : q < 2 := by
          by_contra hge2
          have hge_2p : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega)
          omega
        have hq_cases : q = 0 ∨ q = 1 := by omega
        rcases hq_cases with rfl | rfl <;> omega
      have hm2 : m < p := Nat.mod_lt (j + r) hp_prime.pos
      have hjr_eq : j + r = p * ((j + r) / p) + m := (Nat.div_add_mod (j + r) p).symm
      have hterm_rew :
          term (j, r) =
            (PowerSeries.X : PowerSeries (ZMod p)) ^ m *
              (((PowerSeries.X : PowerSeries (ZMod p)) ^ p) ^ ((j + r) / p) *
                (ahPowerSumSeries p) ^ p *
                (PowerSeries.C ((-1 : ZMod p) ^ r) * ahReconFactor p j *
                  PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p r))) := by
        unfold term
        dsimp
        conv_lhs => rw [hjr_eq, pow_add, pow_mul]
        ring
      rw [hterm_rew]
      have hsp_factor :
          IsPSparse p
            (((PowerSeries.X : PowerSeries (ZMod p)) ^ p) ^ ((j + r) / p) *
              (ahPowerSumSeries p) ^ p *
              (PowerSeries.C ((-1 : ZMod p) ^ r) * ahReconFactor p j *
                PowerSeries.rescale (-1 : ZMod p) (ahReconFactor p r))) := by
        have hpow_sp :
            IsPSparse p (((PowerSeries.X : PowerSeries (ZMod p)) ^ p) ^ ((j + r) / p)) := by
          rw [← pow_mul, mul_comm p, pow_mul]
          exact isPSparse_pow_card _
        exact ((hpow_sp.mul (isPSparse_pow_card _)).mul
          (((isPSparse_C p _).mul (isPSparse_ahReconFactor p j)).mul (hsp_resc r)))
      exact coeff_mul_prime_X_pow_mul_isPSparse hm1 hm2 hsp_factor s
    let diag : Finset (ℕ × ℕ) := (Finset.Ico 1 p).image (fun j => (j, p - j))
    have h00_mem : ((0 : ℕ), (0 : ℕ)) ∈ S := by
      simp [S, hp_prime.pos]
    have hdiag_sub : diag ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_Ico] at hj
      simp only [S, Finset.mem_product, Finset.mem_range]
      omega
    have h00_not_diag : ((0 : ℕ), (0 : ℕ)) ∉ diag := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
      rw [Finset.mem_Ico] at hj
      have hj0 : j = 0 := congrArg Prod.fst heq
      omega
    have hsub_tot : insert ((0 : ℕ), (0 : ℕ)) diag ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨h00_mem, hdiag_sub⟩
    have hsum_red :
        (∑ x ∈ S, PowerSeries.coeff (s * p) (term x)) =
          PowerSeries.coeff (s * p) (term (0, 0)) +
            ∑ x ∈ diag, PowerSeries.coeff (s * p) (term x) := by
      have hsub_eq :
          (∑ x ∈ insert ((0 : ℕ), (0 : ℕ)) diag, PowerSeries.coeff (s * p) (term x)) =
            ∑ x ∈ S, PowerSeries.coeff (s * p) (term x) := by
        refine Finset.sum_subset hsub_tot ?_
        rintro ⟨j, r⟩ hxS hnot
        simp only [Finset.mem_insert, diag, Finset.mem_image, not_or, not_exists, not_and] at hnot
        apply hvanish (j, r) hxS
        · intro h0
          apply hnot.1
          apply Prod.ext
          · dsimp; omega
          · dsimp; omega
        · intro hp_sum
          have hj_in : j ∈ Finset.Ico 1 p := by
            simp only [S, Finset.mem_product, Finset.mem_range] at hxS
            rw [Finset.mem_Ico]
            omega
          refine hnot.2 j hj_in ?_
          apply Prod.ext
          · rfl
          · dsimp; omega
      rw [← hsub_eq, Finset.sum_insert h00_not_diag]
    rw [hsum_red]
    have hdiag_eq :
        (∑ x ∈ diag, PowerSeries.coeff (s * p) (term x)) =
          PowerSeries.coeff (s * p)
            ((ahPowerSumSeries p) ^ p *
              ((PowerSeries.X : PowerSeries (ZMod p)) ^ p *
                ∑ j ∈ Finset.Ico 1 p,
                  ∏ k ∈ (Finset.Ico 1 p).erase j,
                    (PowerSeries.C (k : ZMod p) - ahPrimePowerSeries p))) := by
      unfold diag
      rw [Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
      rw [Finset.mul_sum, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      unfold term
      dsimp
      have hjp : j + (p - j) = p := by omega
      rw [hjp, neg_one_pow_mul_ahReconFactor_mul_rescale hp2 hj.1 hj.2]
    have h00_eq :
        term (0, 0) =
          (ahPowerSumSeries p) ^ p * ((ahPrimePowerSeries p) ^ (p - 1) - 1) ^ 2 := by
      unfold term
      dsimp
      simp only [ahReconFactor_zero_eq hp2, pow_zero, map_one, one_mul, map_sub,
        map_pow, rescale_neg_one_ahPrimePowerSeries hp2]
      have heven_p1 : Even (p - 1) := by
        rcases hp_prime.odd_of_ne_two hp2 with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hneg_pow :
          (-ahPrimePowerSeries p) ^ (p - 1) = (ahPrimePowerSeries p) ^ (p - 1) := by
        have h1 : -ahPrimePowerSeries p = (-1) * ahPrimePowerSeries p := by ring
        rw [h1, mul_pow, heven_p1.neg_one_pow, one_mul]
      rw [hneg_pow, sq]
    rw [h00_eq, hdiag_eq, sum_prod_erase_C_sub_primePower_eq hp2, ← map_add]
    have halg :
        (ahPowerSumSeries p) ^ p * ((ahPrimePowerSeries p) ^ (p - 1) - 1) ^ 2 +
            (ahPowerSumSeries p) ^ p *
              ((PowerSeries.X : PowerSeries (ZMod p)) ^ p * (ahPrimePowerSeries p) ^ (p - 2)) =
          1 := by
      have h1 :
          (ahPowerSumSeries p) ^ p * ((ahPrimePowerSeries p) ^ (p - 1) - 1) ^ 2 =
            -((ahPrimePowerSeries p) ^ (p - 1) - 1) := by
        rw [sq, ← mul_assoc, ahPowerSumSeries_pow_mul_primePower_pow_sub_one p, neg_one_mul]
      have h2 :
          (ahPowerSumSeries p) ^ p *
              ((PowerSeries.X : PowerSeries (ZMod p)) ^ p * (ahPrimePowerSeries p) ^ (p - 2)) =
            (ahPrimePowerSeries p) ^ (p - 1) := by
        calc (ahPowerSumSeries p) ^ p *
              ((PowerSeries.X : PowerSeries (ZMod p)) ^ p * (ahPrimePowerSeries p) ^ (p - 2))
          _ = ((PowerSeries.X : PowerSeries (ZMod p)) ^ p * (ahPowerSumSeries p) ^ p) *
              (ahPrimePowerSeries p) ^ (p - 2) := by ring
          _ = ahPrimePowerSeries p * (ahPrimePowerSeries p) ^ (p - 2) := by
            rw [X_pow_mul_ahPowerSumSeries_pow_eq p]
          _ = (ahPrimePowerSeries p) ^ (p - 1) := by
            rw [← _root_.pow_succ']
            congr 1
            omega
      rw [h1, h2]
      ring
    rw [halg, sub_self]

/-- **Avitabile–Mattarei Proposition 1 (Normalized Infinite-Degree Form)**:
In `(ZMod p)⟦Y⟧`, `G(Y) * G(-Y) * (∑_{i=0}^∞ Y^{p^i - 1}) = 1` to infinite degree! -/
theorem G_mul_G_neg_mul_powerSum_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    G p * PowerSeries.rescale (-1 : ZMod p) (G p) * ahPowerSumSeries p = 1 := by
  apply pow_card_ps_injective (p := p)
  rw [one_pow]
  have hEp := Ep_mul_Ep_neg_eq_one hp2
  rw [Ep_reconstruction_eq hp2] at hEp
  have hresc_invol :
      PowerSeries.rescale (-1 : ZMod p) (PowerSeries.rescale (-1 : ZMod p) (G p)) = G p := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← pow_add,
      ← two_mul, (even_two_mul n).neg_one_pow, one_mul]
  simp only [map_mul, map_neg, map_pow, hresc_invol,
    rescale_neg_one_ahPowerSumSeries hp2] at hEp
  have hrew :
      (-((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * (ahPowerSumSeries p) ^ p *
          ahReconSeries p) *
        (-((G p) ^ p) * (ahPowerSumSeries p) ^ p *
          PowerSeries.rescale (-1 : ZMod p) (ahReconSeries p)) =
      (G p * PowerSeries.rescale (-1 : ZMod p) (G p) * ahPowerSumSeries p) ^ p *
        ((ahPowerSumSeries p) ^ p * ahReconSeries p *
          PowerSeries.rescale (-1 : ZMod p) (ahReconSeries p)) := by
    rw [mul_pow, mul_pow]
    ring
  rw [hrew, ahPowerSumSeries_pow_mul_ahReconSeries_mul_neg hp2, mul_one] at hEp
  exact hEp

/-- **Avitabile–Mattarei Proposition 1 (Original `X^p`-Substituted Form, `AH.tex` Prop. 1, Eq. `(4)`)**:
`(∑_{s=0}^∞ a_{s p} X^{s p}) * (∑_{r=0}^∞ (-1)^r a_{r p} X^{r p}) * (∑_{i=1}^∞ X^{p^i}) = X^p`
in `(ZMod p)⟦X⟧`. -/
theorem avitabile_mattarei_proposition_1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * ((G p) ^ p) * ahPrimePowerSeries p =
      (PowerSeries.X : PowerSeries (ZMod p)) ^ p := by
  have hp_pow := congrArg (fun S => (PowerSeries.X : PowerSeries (ZMod p)) ^ p * S ^ p)
    (G_mul_G_neg_mul_powerSum_eq_one hp2)
  rw [one_pow, mul_one, mul_pow, mul_pow] at hp_pow
  calc ((PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p) * ((G p) ^ p) * ahPrimePowerSeries p
    _ = (PowerSeries.X : PowerSeries (ZMod p)) ^ p *
        ((G p) ^ p * (PowerSeries.rescale (-1 : ZMod p) (G p)) ^ p *
          (ahPowerSumSeries p) ^ p) := by
      rw [← X_pow_mul_ahPowerSumSeries_pow_eq p]
      ring
    _ = (PowerSeries.X : PowerSeries (ZMod p)) ^ p := hp_pow

/-! ### 4. Full Quadratic-Range Proposition 2 (`0 ≤ k < p^2 - 1`) -/

theorem X_pow_sq_sub_one_dvd_ahPowerSumSeries_sub (p : ℕ) [Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ 2 - 1) ∣
      (ahPowerSumSeries p - (1 + (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1))) := by
  have hp_prime : p.Prime := Fact.out
  have hp2_ge : 2 ≤ p := hp_prime.two_le
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, map_add, PowerSeries.coeff_one, ← Polynomial.coe_X, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, Polynomial.coeff_X_pow]
  unfold ahPowerSumSeries
  rw [PowerSeries.coeff_mk]
  have hlt_sq : n + 1 < p ^ 2 := by
    have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_prime.pos
    omega
  by_cases hn0 : n = 0
  · subst hn0
    have hne : (0 : ℕ) ≠ p - 1 := by omega
    rw [ite_eq_left rfl, ite_eq_right hne, Nat.log_one_right, pow_zero]
    simp
  · rw [ite_eq_right hn0, zero_add]
    by_cases hnp1 : n = p - 1
    · subst hnp1
      have hp_s : p - 1 + 1 = p := by omega
      have hlog_p : Nat.log p p = 1 := by
        simpa using Nat.log_mul_base hp_prime.one_lt one_ne_zero
      rw [ite_eq_left rfl, hp_s, hlog_p, pow_one, ite_eq_left rfl, sub_self]
    · rw [ite_eq_right hnp1, sub_zero]
      apply ite_eq_right
      intro hpow
      set m := Nat.log p (n + 1)
      have hm_lt2 : m < 2 := by
        by_contra hge2
        have hpow_ge : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp_prime.pos (by omega)
        omega
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with hm0 | hm1
      · rw [hm0, pow_zero] at hpow
        omega
      · rw [hm1, pow_one] at hpow
        omega

/-- **Avitabile–Mattarei Proposition 2 in Full Quadratic Range (`0 ≤ k < p^2 - 1`)**
(`AH.tex` Proposition 2, Equation `(5)`):
For every odd prime `p` and every integer `0 ≤ k < p^2 - 1`,
`∑_{r=0}^k (-1)^r a_{r p} a_{(k - r) p}` equals `(-1)^{k / (p - 1)}` if `(p - 1) ∣ k`, and `0`
otherwise. -/
theorem avitabile_mattarei_proposition_2_full {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < p ^ 2 - 1) :
    ∑ r ∈ Finset.range (k + 1),
      (-1 : ZMod p) ^ r * a p (r * p) * a p ((k - r) * p) =
    if (p - 1) ∣ k then (-1 : ZMod p) ^ (k / (p - 1)) else 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  set Y : PowerSeries (ZMod p) := PowerSeries.X
  set GG : PowerSeries (ZMod p) := G p * PowerSeries.rescale (-1 : ZMod p) (G p)
  set geom : Polynomial (ZMod p) :=
    ∑ j ∈ Finset.range (p + 1),
      Polynomial.C ((-1 : ZMod p) ^ j) * Polynomial.X ^ (j * (p - 1))
  have h1 : Y ^ (p ^ 2 - 1) ∣ (GG * (1 + Y ^ (p - 1)) - 1) := by
    have hrew :
        GG * (1 + Y ^ (p - 1)) - 1 =
          GG * ahPowerSumSeries p - 1 - GG * (ahPowerSumSeries p - (1 + Y ^ (p - 1))) := by
      ring
    rw [hrew, G_mul_G_neg_mul_powerSum_eq_one hp2, sub_self, zero_sub]
    exact dvd_neg.mpr
      (dvd_mul_of_dvd_right (X_pow_sq_sub_one_dvd_ahPowerSumSeries_sub p) GG)
  have hgeom_mul :
      (1 + Y ^ (p - 1)) * (geom : PowerSeries (ZMod p)) =
        1 - (-Y ^ (p - 1)) ^ (p + 1) := by
    have hg := geom_sum_mul_local (-Y ^ (p - 1)) (p + 1)
    have hcast_geom :
        (geom : PowerSeries (ZMod p)) = ∑ j ∈ Finset.range (p + 1), (-Y ^ (p - 1)) ^ j := by
      unfold geom
      rw [coe_sum_poly_toPowerSeries]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      have hneg : (-Y ^ (p - 1)) ^ j = PowerSeries.C ((-1 : ZMod p) ^ j) * Y ^ (j * (p - 1)) := by
        have h1' : -Y ^ (p - 1) = PowerSeries.C (-1 : ZMod p) * Y ^ (p - 1) := by simp
        rw [h1', mul_pow, ← map_pow, ← pow_mul, mul_comm (p - 1) j]
      rw [hneg]
    rw [hcast_geom]
    linear_combination -hg
  have hpow_sq : Y ^ (p ^ 2 - 1) ∣ (-Y ^ (p - 1)) ^ (p + 1) := by
    have h1' : (-Y ^ (p - 1)) ^ (p + 1) =
        PowerSeries.C ((-1 : ZMod p) ^ (p + 1)) * Y ^ ((p - 1) * (p + 1)) := by
      have h0 : -Y ^ (p - 1) = PowerSeries.C (-1 : ZMod p) * Y ^ (p - 1) := by simp
      rw [h0, mul_pow, ← map_pow, ← pow_mul]
    have hsq_eq : (p - 1) * (p + 1) = p ^ 2 - 1 := by
      zify [hp_prime.pos, Nat.one_le_pow 2 p hp_prime.pos]
      ring
    rw [h1', hsq_eq]
    exact dvd_mul_left _ _
  have hdvd_GG : Y ^ (p ^ 2 - 1) ∣ (GG - (geom : PowerSeries (ZMod p))) := by
    have hdecomp :
        GG - (geom : PowerSeries (ZMod p)) =
          GG * (-Y ^ (p - 1)) ^ (p + 1) +
            (GG * (1 + Y ^ (p - 1)) - 1) * (geom : PowerSeries (ZMod p)) := by
      calc GG - (geom : PowerSeries (ZMod p))
        _ = GG * (1 - ((1 + Y ^ (p - 1)) * (geom : PowerSeries (ZMod p)))) +
            (GG * (1 + Y ^ (p - 1)) - 1) * (geom : PowerSeries (ZMod p)) := by ring
        _ = GG * (-Y ^ (p - 1)) ^ (p + 1) +
            (GG * (1 + Y ^ (p - 1)) - 1) * (geom : PowerSeries (ZMod p)) := by
          rw [hgeom_mul]
          ring
    rw [hdecomp]
    exact dvd_add (dvd_mul_of_dvd_right hpow_sq GG) (dvd_mul_of_dvd_left h1 _)
  have hc0 := (PowerSeries.X_pow_dvd_iff.mp hdvd_GG) k hk
  rw [map_sub, sub_eq_zero] at hc0
  have hLHS :
      PowerSeries.coeff k GG =
        ∑ r ∈ Finset.range (k + 1),
          (-1 : ZMod p) ^ r * a p (r * p) * a p ((k - r) * p) := by
    unfold GG
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro r _
    rw [PowerSeries.coeff_rescale]
    unfold G
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hsq : (-1 : ZMod p) ^ (k - r) * (-1 : ZMod p) ^ (k - r) = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul (k - r)).neg_one_pow
    calc ((-1 : ZMod p) ^ r * a p (r * p)) *
          ((-1 : ZMod p) ^ (k - r) * ((-1 : ZMod p) ^ (k - r) * a p ((k - r) * p)))
      _ = ((-1 : ZMod p) ^ (k - r) * (-1 : ZMod p) ^ (k - r)) *
          ((-1 : ZMod p) ^ r * a p (r * p) * a p ((k - r) * p)) := by ring
      _ = (-1 : ZMod p) ^ r * a p (r * p) * a p ((k - r) * p) := by rw [hsq, one_mul]
  have hRHS :
      PowerSeries.coeff k (geom : PowerSeries (ZMod p)) =
        if (p - 1) ∣ k then (-1 : ZMod p) ^ (k / (p - 1)) else 0 := by
    rw [Polynomial.coeff_coe]
    unfold geom
    change (Polynomial.lcoeff (ZMod p) k) _ = _
    rw [map_sum]
    split_ifs with hdvd
    · set j0 := k / (p - 1)
      have hj0_mul : j0 * (p - 1) = k := Nat.div_mul_cancel hdvd
      have hj0_lt : j0 < p + 1 := by
        by_contra hge
        have hmul_ge : (p + 1) * (p - 1) ≤ j0 * (p - 1) :=
          Nat.mul_le_mul_right (p - 1) (by omega)
        have hsq_eq : (p + 1) * (p - 1) = p ^ 2 - 1 := by
          zify [hp_prime.pos, Nat.one_le_pow 2 p hp_prime.pos]
          ring
        omega
      rw [Finset.sum_eq_single j0]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_left hj0_mul.symm, mul_one]
      · intro j _ hne
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hnek : k ≠ j * (p - 1) := by
          intro heq
          apply hne
          have h1' : j * (p - 1) = j0 * (p - 1) := heq.symm.trans hj0_mul.symm
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) h1'
        rw [ite_eq_right hnek, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hj0_lt))
    · apply Finset.sum_eq_zero
      intro j _
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hnek : k ≠ j * (p - 1) := fun heq => hdvd ⟨j, by linarith⟩
      rw [ite_eq_right hnek, mul_zero]
  rw [← hLHS, hc0, hRHS]

/-! ### 5. Crossing the `X^p` Barrier (`k = p` Boundary Theorems) -/

/-- Over `ZMod p`, if `X^p ∣ S` in `(ZMod p)⟦X⟧`, then `X^{p + 1} ∣ X * S'` automatically because
`p * [X^p] S = 0` in `ZMod p`! -/
theorem X_pow_succ_p_dvd_X_mul_derivative_of_X_pow_dvd {p : ℕ}
    {S : PowerSeries (ZMod p)} (hS : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣ S) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ (p + 1) ∣
      ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative S) := by
  rw [PowerSeries.X_pow_dvd_iff] at hS ⊢
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
    rw [coeff_succ_X_mul_ps, PowerSeries.coeff_derivative]
    by_cases hlt : j + 1 < p
    · rw [hS (j + 1) hlt, zero_mul]
    · have hjp : j + 1 = p := by omega
      have hcast0 : ((j : ZMod p) + 1) = 0 := by
        have h1 : ((j : ZMod p) + 1) = (((j + 1 : ℕ) : ZMod p)) := by push_cast; rfl
        rw [h1, hjp, ZMod.natCast_self]
      rw [hcast0, mul_zero]

theorem X_sq_dvd_rhoPoly (p : ℕ) [Fact p.Prime] :
    (Polynomial.X : Polynomial (ZMod p)) ^ 2 ∣ rhoPoly p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [rhoPoly_eq_sum p, coeff_sum_Ico_C_mul_X_pow]
  have hnot : ¬ (2 ≤ k ∧ k < p) := by omega
  rw [ite_eq_right hnot]

theorem X_sq_dvd_gammaPoly (p : ℕ) [Fact p.Prime] :
    (Polynomial.X : Polynomial (ZMod p)) ^ 2 ∣ gammaPoly p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [gammaPoly_eq_neg_sum p, Polynomial.coeff_neg, coeff_sum_Ico_C_mul_X_pow]
  have hnot : ¬ (2 ≤ k ∧ k < p) := by omega
  rw [ite_eq_right hnot, neg_zero]

/-- **Modulo-`X^{p + 1}` Differential Congruence for `G(X)`**:
`X G'(X) ≡ (w_p X - γ(X) + w_p X^p) G(X) (mod X^{p + 1})` in `(ZMod p)⟦X⟧`. -/
theorem X_pow_succ_p_dvd_X_mul_derivative_G {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ (p + 1) ∣
      ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
        ((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p +
            Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p)) * G p) := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp_prime.pos
  set F : Polynomial (ZMod p) := expArgPoly p
  set E : Polynomial (ZMod p) := truncExpMod p F
  set W : Polynomial (ZMod p) :=
    Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p
  set W_ext : Polynomial (ZMod p) :=
    W + Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p
  have hG_E : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣ (G p - (E : PowerSeries (ZMod p))) :=
    G_sub_truncExp_rho_dvd hp2
  -- 1. `X^{p+1} ∣ X * (G - E)'`
  have hd1 :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (p + 1) ∣
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
          (PowerSeries.X : PowerSeries (ZMod p)) *
            ((Polynomial.derivative E : Polynomial (ZMod p)) : PowerSeries (ZMod p))) := by
    have hcoe_der :
        ((Polynomial.derivative E : Polynomial (ZMod p)) : PowerSeries (ZMod p)) =
          PowerSeries.derivative (E : PowerSeries (ZMod p)) := by
      ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_derivative, Polynomial.coeff_coe,
        Polynomial.coeff_derivative]
    rw [hcoe_der, ← mul_sub, ← map_sub]
    exact X_pow_succ_p_dvd_X_mul_derivative_of_X_pow_dvd hG_E
  -- 2. In `(ZMod p)[X]`, `X^{p + 1} ∣ (X * E' - W_ext * E)`
  have hd2_poly :
      (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) ∣
        (Polynomial.X * Polynomial.derivative E - W_ext * E) := by
    have hwilson_inv : ((((p - 1)! : ZMod p))⁻¹) = -1 := by
      rw [ZMod.wilsons_lemma, inv_neg, inv_one]
    have hE_der :
        Polynomial.X * Polynomial.derivative E = W * E + W * F ^ (p - 1) := by
      unfold E
      rw [derivative_truncExpMod p F, hwilson_inv, Polynomial.C_neg, map_one]
      have hXF : Polynomial.X * Polynomial.derivative F = W := X_mul_derivative_expArgPoly p
      calc Polynomial.X * ((truncExpMod p F - -1 * F ^ (p - 1)) * Polynomial.derivative F)
        _ = (Polynomial.X * Polynomial.derivative F) * truncExpMod p F +
            (Polynomial.X * Polynomial.derivative F) * F ^ (p - 1) := by ring
        _ = W * truncExpMod p F + W * F ^ (p - 1) := by rw [hXF]
    -- Show `X^p ∣ (F^{p - 1} - C (w_p^{p - 1}) * X^{p - 1})`
    obtain ⟨R_rho, hR_rho⟩ := X_sq_dvd_rhoPoly p
    have hF_form :
        F = Polynomial.X *
          (Polynomial.C (wilsonQuotient p : ZMod p) + Polynomial.X * R_rho) := by
      unfold F expArgPoly
      rw [hR_rho]
      ring
    have hFp_sub :
        (Polynomial.X : Polynomial (ZMod p)) ^ p ∣
          (F ^ (p - 1) -
            Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) := by
      rw [hF_form, mul_pow, Polynomial.C_pow]
      have hrew :
          Polynomial.X ^ (p - 1) *
              (Polynomial.C (wilsonQuotient p : ZMod p) + Polynomial.X * R_rho) ^ (p - 1) -
            Polynomial.C (wilsonQuotient p : ZMod p) ^ (p - 1) * Polynomial.X ^ (p - 1) =
          Polynomial.X ^ (p - 1) *
            ((Polynomial.C (wilsonQuotient p : ZMod p) + Polynomial.X * R_rho) ^ (p - 1) -
              Polynomial.C (wilsonQuotient p : ZMod p) ^ (p - 1)) := by
        ring
      rw [hrew]
      have hdiff_X :
          Polynomial.X ∣
            ((Polynomial.C (wilsonQuotient p : ZMod p) + Polynomial.X * R_rho) ^ (p - 1) -
              Polynomial.C (wilsonQuotient p : ZMod p) ^ (p - 1)) := by
        refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ (p - 1))
        exact ⟨R_rho, by ring⟩
      have hpow_s :
          (Polynomial.X : Polynomial (ZMod p)) ^ p = Polynomial.X ^ (p - 1) * Polynomial.X := by
        rw [← _root_.pow_succ, Nat.sub_add_cancel hp1]
      rw [hpow_s]
      exact mul_dvd_mul dvd_rfl hdiff_X
    have hXW : Polynomial.X ∣ W := by
      obtain ⟨Qg, hQg⟩ := X_sq_dvd_gammaPoly p
      unfold W
      rw [hQg]
      exact ⟨Polynomial.C (wilsonQuotient p : ZMod p) - Polynomial.X * Qg, by ring⟩
    have hd_WF1 :
        (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) ∣
          W * (F ^ (p - 1) -
            Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) := by
      rw [_root_.pow_succ']
      exact mul_dvd_mul hXW hFp_sub
    have hd_WF2 :
        (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) ∣
          (W - Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X) *
            (Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) := by
      have hW_sub : W - Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X = -gammaPoly p := by
        unfold W
        ring
      have hpow2 :
          (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) =
            Polynomial.X ^ 2 * Polynomial.X ^ (p - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hW_sub, hpow2]
      refine dvd_trans (mul_dvd_mul (dvd_neg.mpr (X_sq_dvd_gammaPoly p)) dvd_rfl) ?_
      exact ⟨Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)), by ring⟩
    have hw_flt :
        Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X *
          (Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) =
        Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p := by
      have hpow_X :
          (Polynomial.X : Polynomial (ZMod p)) * Polynomial.X ^ (p - 1) = Polynomial.X ^ p := by
        rw [← _root_.pow_succ']
        congr 1
        omega
      have hw_p :
          (wilsonQuotient p : ZMod p) * (wilsonQuotient p : ZMod p) ^ (p - 1) =
            (wilsonQuotient p : ZMod p) := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hp1, ZMod.pow_card]
      calc Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X *
            (Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1))
        _ = (Polynomial.C (wilsonQuotient p : ZMod p) *
              Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1))) *
            (Polynomial.X * Polynomial.X ^ (p - 1)) := by ring
        _ = Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p := by
          rw [← Polynomial.C_mul, hw_p, hpow_X]
    have hE_sub_one : Polynomial.X ∣ (E - 1) := by
      rw [Polynomial.X_dvd_iff, ← map_one Polynomial.C, Polynomial.coeff_sub,
        Polynomial.coeff_C_zero]
      have hE0 : E.coeff 0 = 1 := by
        change (Polynomial.lcoeff (ZMod p) 0) E = 1
        unfold E truncExpMod
        rw [map_sum, Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, _root_.pow_succ,
            Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
            expArgPoly_coeff_zero p, mul_zero, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr hp_prime.pos))
      rw [hE0, sub_self]
    have hd_WpE :
        (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) ∣
          Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p * (1 - E) := by
      have h1 :
          Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p * (1 - E) =
            -(Polynomial.C (wilsonQuotient p : ZMod p) * (Polynomial.X ^ p * (E - 1))) := by
        ring
      rw [h1, _root_.pow_succ]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl hE_sub_one) _)
    have hcomb :
        Polynomial.X * Polynomial.derivative E - W_ext * E =
          W * (F ^ (p - 1) -
              Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) +
            (W - Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X) *
              (Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) +
            Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p * (1 - E) := by
      rw [hE_der]
      unfold W_ext
      calc W * E + W * F ^ (p - 1) - (W + Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p) * E
        _ = W * (F ^ (p - 1) -
              Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) +
            (W - Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X) *
              (Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) +
            Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p * (1 - E) +
            (Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X *
              (Polynomial.C ((wilsonQuotient p : ZMod p) ^ (p - 1)) * Polynomial.X ^ (p - 1)) -
              Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p) := by ring
        _ = _ := by rw [hw_flt, sub_self, add_zero]
    rw [hcomb]
    exact dvd_add (dvd_add hd_WF1 hd_WF2) hd_WpE
  -- 3. `X^{p + 1} ∣ W_ext * (E - G)`
  have hd3 :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (p + 1) ∣
        ((W_ext : PowerSeries (ZMod p)) * ((E : PowerSeries (ZMod p)) - G p)) := by
    have hXW_ext : (PowerSeries.X : PowerSeries (ZMod p)) ∣ (W_ext : PowerSeries (ZMod p)) := by
      have hpoly : (Polynomial.X : Polynomial (ZMod p)) ^ 1 ∣ W_ext := by
        rw [pow_one]
        unfold W_ext W
        obtain ⟨Qg, hQg⟩ := X_sq_dvd_gammaPoly p
        rw [hQg]
        have hXp :
            (Polynomial.X : Polynomial (ZMod p)) ^ p = Polynomial.X * Polynomial.X ^ (p - 1) := by
          rw [← _root_.pow_succ', Nat.sub_add_cancel hp1]
        rw [hXp]
        exact ⟨Polynomial.C (wilsonQuotient p : ZMod p) - Polynomial.X * Qg +
          Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ (p - 1), by ring⟩
      simpa using poly_X_pow_dvd_toPowerSeries hpoly
    rw [_root_.pow_succ']
    have hEG : (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣ ((E : PowerSeries (ZMod p)) - G p) := by
      have hneg := dvd_neg.mpr hG_E
      simpa [neg_sub] using hneg
    exact mul_dvd_mul hXW_ext hEG
  have hd2 := poly_X_pow_dvd_toPowerSeries hd2_poly
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_X] at hd2
  have htot :
      (PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
          (W_ext : PowerSeries (ZMod p)) * G p =
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
            (PowerSeries.X : PowerSeries (ZMod p)) *
              ((Polynomial.derivative E : Polynomial (ZMod p)) : PowerSeries (ZMod p))) +
          ((PowerSeries.X : PowerSeries (ZMod p)) *
              ((Polynomial.derivative E : Polynomial (ZMod p)) : PowerSeries (ZMod p)) -
            (W_ext : PowerSeries (ZMod p)) * (E : PowerSeries (ZMod p))) +
          (W_ext : PowerSeries (ZMod p)) * ((E : PowerSeries (ZMod p)) - G p) := by
    ring
  unfold W_ext W at htot hd2 hd3
  rw [htot]
  exact dvd_add (dvd_add hd1 hd2) hd3

/-- **Crossing the `X^p` Barrier — Exact Logarithmic Derivative Coefficient at `k = p`**:
For every odd prime `p`, `[X^p] (X G'(X) * (G(X))⁻¹) = w_p` in `ZMod p`
(completely independent of `a_{p^2}`)! -/
theorem logDeriv_G_coeff_p_eq_wilson {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    PowerSeries.coeff p
      ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) * (G p)⁻¹) =
    (wilsonQuotient p : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 < p := hp_prime.one_lt
  have hG0_nz : PowerSeries.constantCoeff (G p) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    unfold G
    rw [PowerSeries.coeff_mk, pow_zero, zero_mul, a_zero, mul_one]
    exact one_ne_zero
  have hG_inv : G p * (G p)⁻¹ = 1 := PowerSeries.mul_inv_cancel (G p) hG0_nz
  have hdvd := dvd_mul_of_dvd_left (X_pow_succ_p_dvd_X_mul_derivative_G hp2) (G p)⁻¹
  rw [sub_mul, mul_assoc _ (G p) (G p)⁻¹, hG_inv, mul_one] at hdvd
  have hc0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) p (Nat.lt_succ_self p)
  rw [map_sub, sub_eq_zero] at hc0
  rw [hc0, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (Nat.ne_of_gt hp1),
    mul_zero, zero_sub, gammaPoly_eq_neg_sum p, Polynomial.coeff_neg, neg_neg,
    coeff_sum_Ico_C_mul_X_pow]
  have hnot : ¬ (2 ≤ p ∧ p < p) := by omega
  rw [ite_eq_right hnot, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]

/-- **Super-Congruence Form of Equation `(8)` Modulo `X^{p + 1}`**:
`X G'(X) G(-X) ≡ w_p X - γ(X) (mod X^{p + 1})` in `(ZMod p)⟦X⟧`! -/
theorem eq_conj_gamma_A_mod_succ_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ (p + 1) ∣
      ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) *
          PowerSeries.rescale (-1 : ZMod p) (G p) -
        ((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p))) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  set G_neg := PowerSeries.rescale (-1 : ZMod p) (G p)
  set W : Polynomial (ZMod p) :=
    Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p
  set W_ext : Polynomial (ZMod p) :=
    W + Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p
  have hd1 := dvd_mul_of_dvd_left (X_pow_succ_p_dvd_X_mul_derivative_G hp2) G_neg
  have hXW_ext : (PowerSeries.X : PowerSeries (ZMod p)) ∣ (W_ext : PowerSeries (ZMod p)) := by
    have hpoly : (Polynomial.X : Polynomial (ZMod p)) ^ 1 ∣ W_ext := by
      rw [pow_one]
      unfold W_ext W
      obtain ⟨Qg, hQg⟩ := X_sq_dvd_gammaPoly p
      rw [hQg]
      have hXp :
          (Polynomial.X : Polynomial (ZMod p)) ^ p = Polynomial.X * Polynomial.X ^ (p - 1) := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hp_prime.pos]
      rw [hXp]
      exact ⟨Polynomial.C (wilsonQuotient p : ZMod p) - Polynomial.X * Qg +
        Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ (p - 1), by ring⟩
    simpa using poly_X_pow_dvd_toPowerSeries hpoly
  have hd2 :
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (p + 1) ∣
        (W_ext : PowerSeries (ZMod p)) *
          (G p * G_neg - (1 - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1))) := by
    rw [_root_.pow_succ']
    exact mul_dvd_mul hXW_ext (G_mul_G_neg_sub_dvd hp2)
  have hd3_poly :
      (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) ∣
        (W_ext * (1 - Polynomial.X ^ (p - 1)) - W) := by
    have hrem :
        W_ext * (1 - Polynomial.X ^ (p - 1)) - W =
          gammaPoly p * Polynomial.X ^ (p - 1) -
            Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ (2 * p - 1) := by
      unfold W_ext W
      have h1 :
          (Polynomial.X : Polynomial (ZMod p)) * Polynomial.X ^ (p - 1) = Polynomial.X ^ p := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hp_prime.pos]
      have h2 :
          (Polynomial.X : Polynomial (ZMod p)) ^ p * Polynomial.X ^ (p - 1) =
            Polynomial.X ^ (2 * p - 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc (Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p +
              Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p) *
            (1 - Polynomial.X ^ (p - 1)) -
          (Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p)
        _ = -(Polynomial.C (wilsonQuotient p : ZMod p) *
                (Polynomial.X * Polynomial.X ^ (p - 1))) +
              gammaPoly p * Polynomial.X ^ (p - 1) +
              Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ p -
              Polynomial.C (wilsonQuotient p : ZMod p) *
                (Polynomial.X ^ p * Polynomial.X ^ (p - 1)) := by ring
        _ = gammaPoly p * Polynomial.X ^ (p - 1) -
              Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ (2 * p - 1) := by
          rw [h1, h2]
          ring
    rw [hrem]
    have hdg :
        (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) ∣
          gammaPoly p * Polynomial.X ^ (p - 1) := by
      have hpow2 :
          (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) =
            Polynomial.X ^ 2 * Polynomial.X ^ (p - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow2]
      exact mul_dvd_mul (X_sq_dvd_gammaPoly p) dvd_rfl
    have hdw :
        (Polynomial.X : Polynomial (ZMod p)) ^ (p + 1) ∣
          Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X ^ (2 * p - 1) :=
      dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega : p + 1 ≤ 2 * p - 1)) _
    exact _root_.dvd_sub hdg hdw
  have hd3 := poly_X_pow_dvd_toPowerSeries hd3_poly
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X] at hd3
  have htot :
      (PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) * G_neg -
          (W : PowerSeries (ZMod p)) =
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) -
            (W_ext : PowerSeries (ZMod p)) * G p) * G_neg +
          (W_ext : PowerSeries (ZMod p)) *
            (G p * G_neg - (1 - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1))) +
          ((W_ext : PowerSeries (ZMod p)) *
              (1 - (PowerSeries.X : PowerSeries (ZMod p)) ^ (p - 1)) -
            (W : PowerSeries (ZMod p))) := by
    ring
  unfold W_ext W at hd2 hd3 htot
  rw [htot]
  exact dvd_add (dvd_add hd1 hd2) hd3

/-- **Boundary Cancellation Theorem at `k = p`**:
For every odd prime `p`, the alternating weighted convolution of Avitabile–Mattarei Conjecture 3
vanishes right at the singular boundary `k = p`:
`∑_{r=0}^p (-1)^r r a_{r p} a_{(p - r) p} = 0` in `ZMod p`! -/
theorem alternating_weighted_sum_at_p_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ r ∈ Finset.range (p + 1),
      (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) * a p ((p - r) * p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 < p := hp_prime.one_lt
  have hdvd := eq_conj_gamma_A_mod_succ_p hp2
  have hc0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) p (Nat.lt_succ_self p)
  rw [map_sub, sub_eq_zero] at hc0
  have hLHS :
      PowerSeries.coeff p
        ((PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (G p) *
          PowerSeries.rescale (-1 : ZMod p) (G p)) =
      ∑ r ∈ Finset.range (p + 1),
        (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) * a p ((p - r) * p) := by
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
    have hsq : (-1 : ZMod p) ^ (p - r) * (-1 : ZMod p) ^ (p - r) = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul (p - r)).neg_one_pow
    calc (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) *
          ((-1 : ZMod p) ^ (p - r) * ((-1 : ZMod p) ^ (p - r) * a p ((p - r) * p)))
      _ = ((-1 : ZMod p) ^ (p - r) * (-1 : ZMod p) ^ (p - r)) *
          ((-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) * a p ((p - r) * p)) := by ring
      _ = (-1 : ZMod p) ^ r * (r : ZMod p) * a p (r * p) * a p ((p - r) * p) := by
        rw [hsq, one_mul]
  have hRHS :
      PowerSeries.coeff p
        (((Polynomial.C (wilsonQuotient p : ZMod p) * Polynomial.X - gammaPoly p :
          Polynomial (ZMod p)) : PowerSeries (ZMod p))) = 0 := by
    rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      ite_eq_right (Nat.ne_of_gt hp1), mul_zero, zero_sub, gammaPoly_eq_neg_sum p,
      Polynomial.coeff_neg, neg_neg, coeff_sum_Ico_C_mul_X_pow]
    have hnot : ¬ (2 ≤ p ∧ p < p) := by omega
    rw [ite_eq_right hnot]
  rw [← hLHS, hc0, hRHS]

end ArtinHasseBernoulli

end
