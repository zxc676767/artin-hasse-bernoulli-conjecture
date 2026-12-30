module

public import ArtinHasseBernoulli.ZLocal
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

/-!
# Kummer-Free Modulo-`p^2` Determination of the Rising-Factorial Block Polynomial

For an odd prime `p`, let `P(T) = ∏_{t=1}^{p-1} (T + t) = ∑_{u=0}^{p-1} A_u T^u ∈ ℤ[T]`.
This module proves without Kummer's congruence, Von Staudt–Clausen, Nielsen's congruence, or
Faulhaber's formula:
1. The exact telescoping identity `(T + 1) P(T + 1) - T P(T) = p P(T)` in `ℤ[T]`.
2. The modulo-`p` reduction `P(T) ≡ T^{p-1} - 1 (mod p)`, so `A_0 = -1 + p w_p`, `A_{p-1} = 1`,
   and `A_u = p b_u` for unique integers `b_u ∈ ℤ` (`1 ≤ u ≤ p - 2`).
3. The master modulo-`p` polynomial identity obtained by dividing `(T + 1) P(T + 1) - T P(T) = p P(T)`
   by `p` and reducing modulo `p`.
4. **Theorem (`bInt_mod_eq_bernoulli`)**: for every odd prime `p` and every `1 ≤ u ≤ p - 2`,
   `(b_u : ZMod p) = (-1)^u * B_{p - 1 - u} / (u + 1)` in `ZMod p`, proved directly from the
   defining Bernoulli recurrence `sum_bernoulli` via a 3-line factorial congruence.
5. **Free Corollary 1 (`lehmer_bernoulli_congruence`)**: Emma Lehmer's congruence
   `(1 + p B_{p-1}) / p ≡ w_p + 1 (mod p)` (and `∑_{n=1}^{p-2} B_n / n ≡ w_p (mod p)`), obtained
   by evaluating the master polynomial identity at `T = 0`.
6. **Free Corollary 2 (`gammaPoly_functional_eq`)**: Avitabile and Mattarei's functional equation
   `γ(X - 1) - γ(X) = £_1(X) + X^{p-1} - w_p - 1` in `(ZMod p)[X]` (`AH.tex` Proposition 6),
   obtained by substituting `T = -X` into the master polynomial identity.
-/

namespace ArtinHasseBernoulli

open Finset Nat Polynomial

/-- Helper: evaluate a finite sum of polynomials at `x`. -/
theorem eval_finset_sum_poly {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  change Polynomial.evalRingHom x (∑ i ∈ s, f i) = _
  rw [map_sum]
  rfl

/-! ### The Rising-Factorial Block Polynomial `P(T) = ∏_{t=1}^{p-1} (T + t)` -/

/-- The rising-factorial block polynomial `P(T) = ∏_{t=1}^{p-1} (T + t) ∈ ℤ[T]`. -/
noncomputable def blockPoly (p : ℕ) : Polynomial ℤ :=
  ∏ t ∈ Finset.Ico 1 p, (Polynomial.X + Polynomial.C (t : ℤ))

theorem blockPoly_eval_int (p : ℕ) (z : ℤ) :
    (blockPoly p).eval z = ∏ t ∈ Finset.Ico 1 p, (z + (t : ℤ)) := by
  unfold blockPoly
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro t _
  simp

theorem blockPoly_monic (p : ℕ) : (blockPoly p).Monic := by
  unfold blockPoly
  apply Polynomial.monic_prod_of_monic
  intro t _
  exact Polynomial.monic_X_add_C (t : ℤ)

theorem blockPoly_natDegree {p : ℕ} (_ : 1 ≤ p) : (blockPoly p).natDegree = p - 1 := by
  unfold blockPoly
  rw [Polynomial.natDegree_prod_of_monic]
  · have hdeg : ∑ t ∈ Finset.Ico 1 p, (Polynomial.X + Polynomial.C (t : ℤ)).natDegree =
        ∑ _t ∈ Finset.Ico 1 p, 1 := by
      apply Finset.sum_congr rfl
      intro t _
      exact Polynomial.natDegree_X_add_C (t : ℤ)
    rw [hdeg]
    simp
  · intro t _
    exact Polynomial.monic_X_add_C (t : ℤ)

theorem blockPoly_coeff_top {p : ℕ} (hp : 1 ≤ p) :
    (blockPoly p).coeff (p - 1) = 1 := by
  have hdeg := blockPoly_natDegree hp
  rw [← hdeg]
  exact (blockPoly_monic p).leadingCoeff

theorem blockPoly_coeff_gt {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : p - 1 < k) :
    (blockPoly p).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [blockPoly_natDegree hp]
  exact hk

theorem blockPoly_eval_zero {p : ℕ} (hp : 1 ≤ p) :
    (blockPoly p).eval 0 = ((p - 1)! : ℤ) := by
  rw [blockPoly_eval_int]
  have hrange : Finset.Ico 1 p = Finset.Ico 1 (p - 1 + 1) := by
    congr 1
    omega
  rw [hrange]
  have hfact : ∏ t ∈ Finset.Ico 1 (p - 1 + 1), t = (p - 1)! :=
    Finset.prod_Ico_id_eq_factorial (p - 1)
  have hcast : (∏ t ∈ Finset.Ico 1 (p - 1 + 1), (0 + (t : ℤ))) =
      ((∏ t ∈ Finset.Ico 1 (p - 1 + 1), t : ℕ) : ℤ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro t _
    ring
  rw [hcast, hfact]

theorem blockPoly_coeff_zero (p : ℕ) [Fact p.Prime] :
    (blockPoly p).coeff 0 = -1 + (p : ℤ) * wilsonQuotient p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  rw [(blockPoly p).coeff_zero_eq_eval_zero, blockPoly_eval_zero hp1,
    factorial_pred_eq_neg_one_add_mul_wilsonQuotient p]

/-! ### Telescoping Polynomial Identity in `ℤ[T]` -/

/-- Auxiliary induction for `(T + 1) ∏_{t=1}^k (T + 1 + t) = (T + k + 1) ∏_{t=1}^k (T + t)`. -/
theorem prod_shift_telescoping (k : ℕ) :
    ((Polynomial.X : Polynomial ℤ) + 1) *
        (∏ t ∈ Finset.Ico 1 (k + 1), (Polynomial.X + 1 + Polynomial.C (t : ℤ))) =
      (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℤ)) *
        (∏ t ∈ Finset.Ico 1 (k + 1), (Polynomial.X + Polynomial.C (t : ℤ))) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have h1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [Finset.prod_Ico_succ_top h1, Finset.prod_Ico_succ_top h1, ← mul_assoc, ih]
    push_cast
    simp only [Polynomial.C_add, map_one]
    ring

/-- **Telescoping Functional Equation for `P(T)`**:
`(T + 1) P(T + 1) = (T + p) P(T)` in `ℤ[T]`. -/
theorem blockPoly_telescoping_mul {p : ℕ} (hp : 1 ≤ p) :
    ((Polynomial.X : Polynomial ℤ) + 1) * (blockPoly p).comp (Polynomial.X + 1) =
      (Polynomial.X + Polynomial.C (p : ℤ)) * blockPoly p := by
  have hp_eq : p = (p - 1) + 1 := by omega
  unfold blockPoly
  rw [Polynomial.prod_comp]
  have hcomp :
      (∏ t ∈ Finset.Ico 1 p,
        (Polynomial.X + Polynomial.C (t : ℤ)).comp ((Polynomial.X : Polynomial ℤ) + 1)) =
      ∏ t ∈ Finset.Ico 1 ((p - 1) + 1), (Polynomial.X + 1 + Polynomial.C (t : ℤ)) := by
    conv_lhs => rw [hp_eq]
    apply Finset.prod_congr rfl
    intro t _
    simp
  rw [hcomp, prod_shift_telescoping (p - 1), ← hp_eq]

/-- **Difference Form of the Telescoping Identity**:
`(T + 1) P(T + 1) - T P(T) = p P(T)` in `ℤ[T]`. -/
theorem blockPoly_telescoping_sub {p : ℕ} (hp : 1 ≤ p) :
    ((Polynomial.X : Polynomial ℤ) + 1) * (blockPoly p).comp (Polynomial.X + 1) -
        Polynomial.X * blockPoly p =
      Polynomial.C (p : ℤ) * blockPoly p := by
  rw [blockPoly_telescoping_mul hp]
  ring

/-! ### Modulo-`p` Reduction `P(T) ≡ T^{p-1} - 1 (mod p)` and Sub-Modulo-`p^2` Decomposition -/

/-- In `(ZMod p)[T]`, `∏_{t=1}^{p-1} (T + t) = T^{p-1} - 1`. -/
theorem blockPoly_mod_p (p : ℕ) [Fact p.Prime] :
    Polynomial.map (Int.castRingHom (ZMod p)) (blockPoly p) =
      (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp_prime.pos
  have hp2 : 2 ≤ p := hp_prime.two_le
  set Q : Polynomial (ZMod p) :=
    Polynomial.map (Int.castRingHom (ZMod p)) (blockPoly p) -
      ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1)
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  have hcoeff_ge : ∀ k : ℕ, p - 1 ≤ k → Q.coeff k = 0 := by
    intro k hk
    unfold Q
    rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have hne0 : p - 1 ≠ 0 := by omega
      rw [blockPoly_coeff_top hp1, ite_eq_left rfl, ite_eq_right hne0]
      simp
    · have hne : k ≠ p - 1 := Nat.ne_of_gt hgt
      have hne0 : k ≠ 0 := by omega
      rw [blockPoly_coeff_gt hp1 hgt, ite_eq_right hne, ite_eq_right hne0]
      simp
  have heval_nz : ∀ x : ZMod p, x ≠ 0 → Q.eval x = 0 := by
    intro x hx
    have hmap_eval :
        (Polynomial.map (Int.castRingHom (ZMod p)) (blockPoly p)).eval x =
          ∏ t ∈ Finset.Ico 1 p, (x + (t : ZMod p)) := by
      unfold blockPoly
      simp [Polynomial.map_prod, Polynomial.eval_prod]
    unfold Q
    rw [Polynomial.eval_sub, hmap_eval, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, ZMod.pow_card_sub_one_eq_one hx, sub_self, sub_zero]
    have hmem : (-x).val ∈ Finset.Ico 1 p := by
      rw [Finset.mem_Ico]
      refine ⟨?_, ZMod.val_lt (-x)⟩
      have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      have hv0 : (-x).val ≠ 0 := fun h => hnx ((ZMod.val_eq_zero (-x)).mp h)
      omega
    refine Finset.prod_eq_zero hmem ?_
    rw [ZMod.natCast_zmod_val, add_neg_cancel]
  by_contra hQ_ne
  have hdeg_lt : Q.natDegree < p - 1 := by
    by_contra hge
    have hlead : Q.coeff Q.natDegree = 0 := hcoeff_ge Q.natDegree (by omega)
    exact (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) hlead
  have hsub_roots : (Finset.univ.erase (0 : ZMod p)) ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hx0, _⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    exact heval_nz x hx0
  have hcard1 : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hcard2 : (Finset.univ.erase (0 : ZMod p)).card ≤ Q.natDegree := by
    calc (Finset.univ.erase (0 : ZMod p)).card
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

/-- Every interior coefficient `A_u` (`1 ≤ u ≤ p - 2`) of `P(T)` is divisible by `p`. -/
theorem dvd_blockPoly_coeff (p : ℕ) [Fact p.Prime] {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u < p - 1) :
    (p : ℤ) ∣ (blockPoly p).coeff u := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmap := congrArg (fun f => f.coeff u) (blockPoly_mod_p p)
  rw [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_one] at hmap
  have hne1 : u ≠ p - 1 := Nat.ne_of_lt hu2
  have hne0 : u ≠ 0 := by omega
  simpa [hne1, hne0] using hmap

/-- The sub-modulo-`p^2` integer coefficients `b_u = A_u / p ∈ ℤ` (`1 ≤ u ≤ p - 2`). -/
noncomputable def bInt (p u : ℕ) : ℤ :=
  (blockPoly p).coeff u / (p : ℤ)

theorem blockPoly_coeff_eq_mul_bInt (p : ℕ) [Fact p.Prime] {u : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u < p - 1) :
    (blockPoly p).coeff u = (p : ℤ) * bInt p u := by
  unfold bInt
  exact (Int.mul_ediv_cancel' (dvd_blockPoly_coeff p hu1 hu2)).symm

theorem coeff_sum_Ico_C_mul_X_pow {R : Type*} [Semiring R] (a b : ℕ) (c : ℕ → R) (k : ℕ) :
    (∑ u ∈ Finset.Ico a b, Polynomial.C (c u) * (Polynomial.X : Polynomial R) ^ u).coeff k =
      if a ≤ k ∧ k < b then c k else 0 := by
  have hlin :
      (∑ u ∈ Finset.Ico a b, Polynomial.C (c u) * (Polynomial.X : Polynomial R) ^ u).coeff k =
        ∑ u ∈ Finset.Ico a b, (Polynomial.C (c u) * (Polynomial.X : Polynomial R) ^ u).coeff k := by
    change (Polynomial.lcoeff R k) _ = _
    rw [map_sum]
    rfl
  rw [hlin]
  by_cases hk : a ≤ k ∧ k < b
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro u _ huk
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, huk.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Ico.mpr hk))
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_Ico] at hu
    have hku : k ≠ u := fun h => hk (h ▸ hu)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hku]

/-- **Exact Integer Decomposition of `P(T)`**:
`P(T) = (-1 + p w_p) + ∑_{u=1}^{p-2} (p b_u) T^u + T^{p-1}` in `ℤ[T]`. -/
theorem blockPoly_eq_decomp (p : ℕ) [Fact p.Prime] :
    blockPoly p =
      Polynomial.C (-1 + (p : ℤ) * wilsonQuotient p) +
        (∑ u ∈ Finset.Ico 1 (p - 1),
          Polynomial.C ((p : ℤ) * bInt p u) * Polynomial.X ^ u) +
        Polynomial.X ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    coeff_sum_Ico_C_mul_X_pow, Polynomial.coeff_X_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hne : (0 : ℕ) ≠ p - 1 := by omega
    simp [hne, blockPoly_coeff_zero p]
  · have hk0 : k ≠ 0 := Nat.ne_of_gt hk_pos
    by_cases hlt : k < p - 1
    · have hk1 : 1 ≤ k := by omega
      have hne : k ≠ p - 1 := Nat.ne_of_lt hlt
      simp [hk0, hk1, hlt, hne, blockPoly_coeff_eq_mul_bInt p hk1 hlt]
    · rcases eq_or_lt_of_le (Nat.not_lt.mp hlt) with rfl | hgt
      · have hne0 : p - 1 ≠ 0 := by omega
        simp [hne0, blockPoly_coeff_top hp_prime.pos]
      · have hne1 : k ≠ p - 1 := Nat.ne_of_gt hgt
        have hnot : ¬ (1 ≤ k ∧ k < p - 1) := by omega
        simp [hk0, hne1, hnot, blockPoly_coeff_gt hp_prime.pos hgt]

/-! ### Reduction Modulo `p^2` to the Master Polynomial Identity in `(ZMod p)[T]` -/

/-- Binomial congruence `binom(p - 1, m) = (-1)^m` in `ZMod p` for `m ≤ p - 1`, proved in two lines
from Pascal's identity. -/
theorem choose_pred_prime_mod (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, m ≤ p - 1 → (((p - 1).choose m : ℕ) : ZMod p) = (-1 : ZMod p) ^ m := by
  have hp_prime : p.Prime := Fact.out
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have hpascal : (p - 1).choose m + (p - 1).choose (m + 1) = p.choose (m + 1) := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.pos
      simpa [h1, add_comm] using (Nat.choose_succ_succ (p - 1) m).symm
    have hdvd : p ∣ p.choose (m + 1) :=
      Nat.Prime.dvd_choose_self hp_prime (Nat.succ_ne_zero m) (by omega)
    have hmod0 : ((p.choose (m + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hsum : (((p - 1).choose m : ℕ) : ZMod p) + (((p - 1).choose (m + 1) : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hpascal, hmod0]
    rw [ih (by omega)] at hsum
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right hsum

/-- Modulo-`p` evaluation of the divided prime binomial coefficient `binom(p, k) / p` for
`1 ≤ k ≤ p - 1`. -/
theorem div_prime_choose_mod (p : ℕ) [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < p) :
    (((p.choose k / p : ℕ) : ℤ) : ZMod p) =
      (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ := by
  have hp_prime : p.Prime := Fact.out
  have hdvd : p ∣ p.choose k := Nat.Prime.dvd_choose_self hp_prime (by omega) hk2
  have hmul_p : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hdvd
  have hk_succ : (k - 1) + 1 = k := by omega
  have hp_succ : (p - 1) + 1 = p := Nat.sub_add_cancel hp_prime.pos
  have habs : k * p.choose k = p * (p - 1).choose (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
    rw [hp_succ, hk_succ] at h
    linarith
  have hcancel_p : k * (p.choose k / p) = (p - 1).choose (k - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hp_prime.pos
    calc p * (k * (p.choose k / p))
      _ = k * (p * (p.choose k / p)) := by ring
      _ = k * p.choose k := by rw [hmul_p]
      _ = p * (p - 1).choose (k - 1) := habs
  have hmod : (k : ZMod p) * ((p.choose k / p : ℕ) : ZMod p) =
      (((p - 1).choose (k - 1) : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) hcancel_p
    simpa [Nat.cast_mul] using h
  rw [choose_pred_prime_mod p (k - 1) (by omega)] at hmod
  have hk_nz : (k : ZMod p) ≠ 0 := by
    intro h
    have hk_dvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
    exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hk_dvd) hk2
  rw [Int.cast_natCast, eq_mul_inv_iff_mul_eq₀ hk_nz, mul_comm]
  exact hmod

/-- Expansion of `(T + 1)^p - T^p - 1` in `ℤ[T]` with `p` factored out of every binomial
coefficient. -/
theorem X_add_one_pow_prime_sub (p : ℕ) [Fact p.Prime] :
    ((Polynomial.X : Polynomial ℤ) + 1) ^ p - Polynomial.X ^ p - 1 =
      Polynomial.C (p : ℤ) *
        ∑ k ∈ Finset.Ico 1 p,
          Polynomial.C ((p.choose k / p : ℕ) : ℤ) * Polynomial.X ^ k := by
  have hp_prime : p.Prime := Fact.out
  rw [add_pow]
  have hrange : Finset.range (p + 1) = insert p (insert 0 (Finset.Ico 1 p)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hp_not : p ∉ insert 0 (Finset.Ico 1 p) := by
    simp [hp_prime.ne_zero]
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
  rw [hrange, Finset.sum_insert hp_not, Finset.sum_insert h0_not]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
    one_pow, Nat.choose_zero_right]
  have hsum :
      ∑ x ∈ Finset.Ico 1 p,
        (Polynomial.X : Polynomial ℤ) ^ x * (p.choose x : Polynomial ℤ) =
      Polynomial.C (p : ℤ) *
        ∑ k ∈ Finset.Ico 1 p,
          Polynomial.C ((p.choose k / p : ℕ) : ℤ) * Polynomial.X ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hdvd : p ∣ p.choose k := Nat.Prime.dvd_choose_self hp_prime (by omega) hk.2
    have hmul : (p.choose k : ℤ) = (p : ℤ) * ((p.choose k / p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hcast_poly : (p.choose k : Polynomial ℤ) = Polynomial.C (p.choose k : ℤ) := by
      simp
    rw [hcast_poly, hmul, Polynomial.C_mul]
    ring
  rw [hsum]
  ring

/-- **Master Modulo-`p` Polynomial Identity** obtained by dividing
`(T + 1) P(T + 1) - T P(T) = p P(T)` by `p` and reducing modulo `p`. -/
theorem blockPoly_master_mod_eq (p : ℕ) [Fact p.Prime] :
    Polynomial.C ((wilsonQuotient p : ZMod p) + 1) +
      (∑ k ∈ Finset.Ico 1 p,
        Polynomial.C ((-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹) *
          (Polynomial.X : Polynomial (ZMod p)) ^ k) -
      (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) +
      (∑ u ∈ Finset.Ico 1 (p - 1),
        Polynomial.C (bInt p u : ZMod p) *
          (((Polynomial.X : Polynomial (ZMod p)) + 1) ^ (u + 1) - Polynomial.X ^ (u + 1))) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have htel := blockPoly_telescoping_sub (p := p) hp_prime.pos
  have hdecomp := blockPoly_eq_decomp p
  have hcomp_eq :
      ((Polynomial.X : Polynomial ℤ) + 1) * (blockPoly p).comp (Polynomial.X + 1) -
        Polynomial.X * blockPoly p =
      Polynomial.C (p : ℤ) *
        (Polynomial.C (wilsonQuotient p) +
          (∑ k ∈ Finset.Ico 1 p,
            Polynomial.C ((p.choose k / p : ℕ) : ℤ) * Polynomial.X ^ k) +
          (∑ u ∈ Finset.Ico 1 (p - 1),
            Polynomial.C (bInt p u) * ((Polynomial.X + 1) ^ (u + 1) - Polynomial.X ^ (u + 1)))) := by
    conv_lhs => rw [hdecomp]
    simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.sum_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hsum_mid :
        ((Polynomial.X : Polynomial ℤ) + 1) *
          (∑ x ∈ Finset.Ico 1 (p - 1),
            Polynomial.C ((p : ℤ) * bInt p x) * (Polynomial.X + 1) ^ x) -
        Polynomial.X *
          (∑ x ∈ Finset.Ico 1 (p - 1),
            Polynomial.C ((p : ℤ) * bInt p x) * Polynomial.X ^ x) =
        Polynomial.C (p : ℤ) *
          ∑ u ∈ Finset.Ico 1 (p - 1),
            Polynomial.C (bInt p u) * ((Polynomial.X + 1) ^ (u + 1) - Polynomial.X ^ (u + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Polynomial.C_mul, pow_succ, pow_succ]
      ring
    have hp_pow : ((Polynomial.X : Polynomial ℤ) + 1) * (Polynomial.X + 1) ^ (p - 1) =
        (Polynomial.X + 1) ^ p := by
      conv_rhs => rw [← Nat.sub_add_cancel hp_prime.pos, pow_succ]
      ring
    have hx_pow : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (p - 1) =
        Polynomial.X ^ p := by
      conv_rhs => rw [← Nat.sub_add_cancel hp_prime.pos, pow_succ]
      ring
    have htop := X_add_one_pow_prime_sub p
    have hrewrite :
        ((Polynomial.X : Polynomial ℤ) + 1) *
          (Polynomial.C (-1 + (p : ℤ) * wilsonQuotient p) +
            (∑ x ∈ Finset.Ico 1 (p - 1),
              Polynomial.C ((p : ℤ) * bInt p x) * (Polynomial.X + 1) ^ x) +
            (Polynomial.X + 1) ^ (p - 1)) -
        Polynomial.X *
          (Polynomial.C (-1 + (p : ℤ) * wilsonQuotient p) +
            (∑ x ∈ Finset.Ico 1 (p - 1),
              Polynomial.C ((p : ℤ) * bInt p x) * Polynomial.X ^ x) +
            Polynomial.X ^ (p - 1)) =
        ((Polynomial.X + 1) - Polynomial.X) * Polynomial.C (-1 + (p : ℤ) * wilsonQuotient p) +
          (((Polynomial.X + 1) * (Polynomial.X + 1) ^ (p - 1) -
            Polynomial.X * Polynomial.X ^ (p - 1)) - 1) + 1 +
          (((Polynomial.X + 1) *
            (∑ x ∈ Finset.Ico 1 (p - 1),
              Polynomial.C ((p : ℤ) * bInt p x) * (Polynomial.X + 1) ^ x) -
            Polynomial.X *
              (∑ x ∈ Finset.Ico 1 (p - 1),
                Polynomial.C ((p : ℤ) * bInt p x) * Polynomial.X ^ x))) := by
      ring
    rw [hrewrite, hp_pow, hx_pow, htop, hsum_mid]
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, map_one]
    ring
  rw [hcomp_eq] at htel
  have hCp0 : (Polynomial.C (p : ℤ) : Polynomial ℤ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  have hdiv_p :
      Polynomial.C (wilsonQuotient p) +
        (∑ k ∈ Finset.Ico 1 p,
          Polynomial.C ((p.choose k / p : ℕ) : ℤ) * Polynomial.X ^ k) +
        (∑ u ∈ Finset.Ico 1 (p - 1),
          Polynomial.C (bInt p u) * ((Polynomial.X + 1) ^ (u + 1) - Polynomial.X ^ (u + 1))) =
      blockPoly p :=
    mul_left_cancel₀ hCp0 htel
  have hmapped := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hdiv_p
  rw [blockPoly_mod_p p] at hmapped
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_sub, Int.coe_castRingHom] at hmapped
  have hchoose_sum :
      (∑ x ∈ Finset.Ico 1 p,
        Polynomial.C (((p.choose x / p : ℕ) : ℤ) : ZMod p) *
          (Polynomial.X : Polynomial (ZMod p)) ^ x) =
      ∑ k ∈ Finset.Ico 1 p,
        Polynomial.C ((-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹) * Polynomial.X ^ k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [div_prime_choose_mod p hk.1 hk.2]
  rw [hchoose_sum] at hmapped
  have hgoal :
      Polynomial.C ((wilsonQuotient p : ZMod p) + 1) +
        (∑ k ∈ Finset.Ico 1 p,
          Polynomial.C ((-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹) * Polynomial.X ^ k) -
        Polynomial.X ^ (p - 1) +
        (∑ u ∈ Finset.Ico 1 (p - 1),
          Polynomial.C (bInt p u : ZMod p) *
            ((Polynomial.X + 1) ^ (u + 1) - Polynomial.X ^ (u + 1))) =
      (Polynomial.C (wilsonQuotient p : ZMod p) +
        (∑ k ∈ Finset.Ico 1 p,
          Polynomial.C ((-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹) * Polynomial.X ^ k) +
        (∑ u ∈ Finset.Ico 1 (p - 1),
          Polynomial.C (bInt p u : ZMod p) *
            ((Polynomial.X + 1) ^ (u + 1) - Polynomial.X ^ (u + 1)))) -
        (Polynomial.X ^ (p - 1) - 1) := by
    simp only [Polynomial.C_add, map_one]
    ring
  rw [hgoal, hmapped, sub_self]

/-! ### Triangular System and Kummer-Free Bernoulli Formula for `(bInt p u : ZMod p)` -/

theorem coeff_X_add_one_pow_sub_X_pow {R : Type*} [CommRing R] (m k : ℕ) :
    (((Polynomial.X : Polynomial R) + 1) ^ m - Polynomial.X ^ m).coeff k =
      if k < m then (m.choose k : R) else 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_pow]
  by_cases hlt : k < m
  · have hne : k ≠ m := Nat.ne_of_lt hlt
    simp [hlt, hne]
  · rcases eq_or_lt_of_le (Nat.not_lt.mp hlt) with rfl | hgt
    · simp
    · have hne : k ≠ m := Nat.ne_of_gt hgt
      simp [hlt, hne, Nat.choose_eq_zero_of_lt hgt]

/-- Upper-triangular linear system satisfied by `(bInt p u : ZMod p)` for `1 ≤ k ≤ p - 2`. -/
theorem bInt_mod_triangular_eq (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < p - 1) :
    (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ +
      ∑ u ∈ Finset.Ico k (p - 1), (bInt p u : ZMod p) * (((u + 1).choose k : ℕ) : ZMod p) = 0 := by
  have hcoeff := congrArg (fun f => f.coeff k) (blockPoly_master_mod_eq p)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
    coeff_sum_Ico_C_mul_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
  have hk0 : k ≠ 0 := by omega
  have hkp : k < p := by omega
  have hkne : k ≠ p - 1 := Nat.ne_of_lt hk2
  have hlin :
      (∑ u ∈ Finset.Ico 1 (p - 1),
        Polynomial.C (bInt p u : ZMod p) *
          (((Polynomial.X : Polynomial (ZMod p)) + 1) ^ (u + 1) - Polynomial.X ^ (u + 1))).coeff k =
      ∑ u ∈ Finset.Ico k (p - 1), (bInt p u : ZMod p) * (((u + 1).choose k : ℕ) : ZMod p) := by
    have h1 :
        (∑ u ∈ Finset.Ico 1 (p - 1),
          Polynomial.C (bInt p u : ZMod p) *
            (((Polynomial.X : Polynomial (ZMod p)) + 1) ^ (u + 1) - Polynomial.X ^ (u + 1))).coeff k =
        ∑ u ∈ Finset.Ico 1 (p - 1),
          (bInt p u : ZMod p) * (if k < u + 1 then (((u + 1).choose k : ℕ) : ZMod p) else 0) := by
      change (Polynomial.lcoeff (ZMod p) k) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro u _
      change (Polynomial.C (bInt p u : ZMod p) * _).coeff k = _
      rw [Polynomial.coeff_C_mul, coeff_X_add_one_pow_sub_X_pow]
    rw [h1]
    have hsplit : Finset.Ico 1 (p - 1) = Finset.Ico 1 k ∪ Finset.Ico k (p - 1) :=
      (Finset.Ico_union_Ico_eq_Ico hk1 (le_of_lt hk2)).symm
    have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico k (p - 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 1 k (p - 1)
    rw [hsplit, Finset.sum_union hdisj]
    have hleft :
        ∑ u ∈ Finset.Ico 1 k,
          (bInt p u : ZMod p) * (if k < u + 1 then (((u + 1).choose k : ℕ) : ZMod p) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_Ico] at hu
      have hnot : ¬ k < u + 1 := by omega
      simp [hnot]
    rw [hleft, zero_add]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_Ico] at hu
    have hlt : k < u + 1 := by omega
    simp [hlt]
  rw [hlin] at hcoeff
  simpa [hk0, hk1, hkp, hkne] using hcoeff

/-- Uniqueness of solutions to the upper-triangular system on `1 ≤ u ≤ p - 2`. -/
theorem triangular_system_unique (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℕ → ZMod p)
    (h₁ : ∀ k, 1 ≤ k → k < p - 1 →
      (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ +
        ∑ u ∈ Finset.Ico k (p - 1), c₁ u * (((u + 1).choose k : ℕ) : ZMod p) = 0)
    (h₂ : ∀ k, 1 ≤ k → k < p - 1 →
      (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ +
        ∑ u ∈ Finset.Ico k (p - 1), c₂ u * (((u + 1).choose k : ℕ) : ZMod p) = 0) :
    ∀ u, 1 ≤ u → u < p - 1 → c₁ u = c₂ u := by
  have hdiff : ∀ k, 1 ≤ k → k < p - 1 →
      ∑ u ∈ Finset.Ico k (p - 1), (c₁ u - c₂ u) * (((u + 1).choose k : ℕ) : ZMod p) = 0 := by
    intro k hk1 hk2
    have hsub := congrArg₂ (· - ·) (h₁ k hk1 hk2) (h₂ k hk1 hk2)
    simp only [sub_zero, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul] at hsub
    exact hsub
  suffices hstep : ∀ d : ℕ, ∀ u : ℕ, 1 ≤ u → u < p - 1 → p - 2 - u ≤ d → c₁ u = c₂ u by
    intro u hu1 hu2
    exact hstep (p - 2 - u) u hu1 hu2 le_rfl
  intro d
  induction d with
  | zero =>
    intro u hu1 hu2 hd
    have heq := hdiff u hu1 hu2
    have hIco : Finset.Ico u (p - 1) = {u} := by
      have : p - 1 = u + 1 := by omega
      rw [this, Nat.Ico_succ_singleton]
    rw [hIco, Finset.sum_singleton, Nat.choose_succ_self_right] at heq
    have hu1_nz : (((u + 1 : ℕ) : ZMod p)) ≠ 0 := by
      intro hz
      have hdvd : p ∣ (u + 1) := (ZMod.natCast_eq_zero_iff (u + 1) p).mp hz
      have hlt : u + 1 < p := by omega
      exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hlt
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hu1_nz)
  | succ d ih =>
    intro u hu1 hu2 hd
    rcases eq_or_lt_of_le hd with hd_eq | hd_lt
    · have heq := hdiff u hu1 hu2
      rw [Finset.sum_eq_sum_Ico_succ_bot hu2] at heq
      have htail :
          ∑ v ∈ Finset.Ico (u + 1) (p - 1),
            (c₁ v - c₂ v) * (((v + 1).choose u : ℕ) : ZMod p) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        rw [Finset.mem_Ico] at hv
        rw [ih v (by omega) hv.2 (by omega), sub_self, zero_mul]
      rw [htail, add_zero, Nat.choose_succ_self_right] at heq
      have hu1_nz : (((u + 1 : ℕ) : ZMod p)) ≠ 0 := by
        intro hz
        have hdvd : p ∣ (u + 1) := (ZMod.natCast_eq_zero_iff (u + 1) p).mp hz
        have hlt : u + 1 < p := by omega
        exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hlt
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hu1_nz)
    · exact ih u hu1 hu2 (Nat.lt_succ_iff.mp hd_lt)

/-- Factorial reflection identity in `ZMod p`:
`(-1)^m * m! * (p - 1 - m)! = (p - 1)!` for all `0 ≤ m ≤ p - 1`. -/
theorem factorial_reflection_zmod (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, m ≤ p - 1 →
      (-1 : ZMod p) ^ m * (m ! : ZMod p) * (((p - 1 - m)! : ℕ) : ZMod p) =
        (((p - 1)! : ℕ) : ZMod p) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have hsub : p - 1 - m = (p - 1 - (m + 1)) + 1 := by omega
    have hfact : ((p - 1 - m)! : ℕ) = (p - 1 - m) * (p - 1 - (m + 1))! := by
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    have hcast_neg : ((p - 1 - m : ℕ) : ZMod p) = -(((m + 1 : ℕ) : ZMod p)) := by
      have hadd : (p - 1 - m) + (m + 1) = p := by omega
      have hsum0 : ((p - 1 - m : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hadd, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum0
    rw [← ih (by omega), hfact, Nat.cast_mul, hcast_neg, Nat.factorial_succ, Nat.cast_mul,
      pow_succ]
    ring

/-- **Key Kummer-Free Binomial Reflection Congruence** for odd prime `p` and `k + n ≤ p - 1`
(`1 ≤ k`): `(-1)^{p - 1 - n} * binom(p - 1 - n, k - 1) = (-1)^{k - 1} * binom(p - k, n)` in `ZMod p`. -/
theorem choose_reflection_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k + n ≤ p - 1) :
    (-1 : ZMod p) ^ (p - 1 - n) * (((p - 1 - n).choose (k - 1) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (k - 1) * (((p - k).choose n : ℕ) : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hodd : Odd p := hp_prime.odd_of_ne_two hp2
  have heven_p1 : Even (p - 1) := by
    rcases hodd with ⟨m, rfl⟩
    exact ⟨m, by omega⟩
  have hsign : (-1 : ZMod p) ^ (p - 1 - n) = (-1 : ZMod p) ^ n := by
    have hsplit : p - 1 = (p - 1 - n) + n := by omega
    have h1 : (-1 : ZMod p) ^ (p - 1) = 1 := heven_p1.neg_one_pow
    rw [hsplit, pow_add] at h1
    have hsq : (-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul n).neg_one_pow
    calc (-1 : ZMod p) ^ (p - 1 - n)
      _ = (-1 : ZMod p) ^ (p - 1 - n) * ((-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n) := by
        rw [hsq, mul_one]
      _ = ((-1 : ZMod p) ^ (p - 1 - n) * (-1 : ZMod p) ^ n) * (-1 : ZMod p) ^ n := by ring
      _ = (-1 : ZMod p) ^ n := by rw [h1, one_mul]
  rw [hsign]
  have h_lhs_fact :
      (((p - 1 - n).choose (k - 1) : ℕ) : ZMod p) *
        (((k - 1)! : ℕ) : ZMod p) * (((p - k - n)! : ℕ) : ZMod p) =
      (((p - 1 - n)! : ℕ) : ZMod p) := by
    have hsub : p - 1 - n - (k - 1) = p - k - n := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial (n := p - 1 - n) (k := k - 1) (by omega)
    rw [hsub] at hnat
    have h := congrArg (Nat.cast : ℕ → ZMod p) hnat
    simpa [Nat.cast_mul] using h
  have h_rhs_fact :
      (((p - k).choose n : ℕ) : ZMod p) *
        ((n ! : ℕ) : ZMod p) * (((p - k - n)! : ℕ) : ZMod p) =
      (((p - k)! : ℕ) : ZMod p) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (n := p - k) (k := n) (by omega)
    have h := congrArg (Nat.cast : ℕ → ZMod p) hnat
    simpa [Nat.cast_mul] using h
  have hfn_nz : ((n ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hfk_nz : (((k - 1)! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hfrem_nz : (((p - k - n)! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  apply mul_right_cancel₀ hfn_nz
  apply mul_right_cancel₀ hfk_nz
  apply mul_right_cancel₀ hfrem_nz
  have href1 := factorial_reflection_zmod p n (by omega)
  have href2 := factorial_reflection_zmod p (k - 1) (by omega)
  have hp1_k : p - 1 - (k - 1) = p - k := by omega
  rw [hp1_k] at href2
  calc (-1 : ZMod p) ^ n * (((p - 1 - n).choose (k - 1) : ℕ) : ZMod p) *
        ((n ! : ℕ) : ZMod p) * (((k - 1)! : ℕ) : ZMod p) * (((p - k - n)! : ℕ) : ZMod p)
    _ = (-1 : ZMod p) ^ n * ((n ! : ℕ) : ZMod p) *
        ((((p - 1 - n).choose (k - 1) : ℕ) : ZMod p) *
          (((k - 1)! : ℕ) : ZMod p) * (((p - k - n)! : ℕ) : ZMod p)) := by ring
    _ = (-1 : ZMod p) ^ n * ((n ! : ℕ) : ZMod p) * (((p - 1 - n)! : ℕ) : ZMod p) := by
      rw [h_lhs_fact]
    _ = (((p - 1)! : ℕ) : ZMod p) := href1
    _ = (-1 : ZMod p) ^ (k - 1) * (((k - 1)! : ℕ) : ZMod p) * (((p - k)! : ℕ) : ZMod p) :=
      href2.symm
    _ = (-1 : ZMod p) ^ (k - 1) * (((k - 1)! : ℕ) : ZMod p) *
        ((((p - k).choose n : ℕ) : ZMod p) *
          ((n ! : ℕ) : ZMod p) * (((p - k - n)! : ℕ) : ZMod p)) := by
      rw [← h_rhs_fact]
    _ = (-1 : ZMod p) ^ (k - 1) * (((p - k).choose n : ℕ) : ZMod p) *
        ((n ! : ℕ) : ZMod p) * (((k - 1)! : ℕ) : ZMod p) * (((p - k - n)! : ℕ) : ZMod p) := by
      ring

/-- Verification that `u ↦ (-1)^u * B_{p - 1 - u} / (u + 1)` satisfies the exact same
upper-triangular system in `ZMod p`, using ONLY `sum_bernoulli (p - k)`. -/
theorem bernoulli_candidate_triangular_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < p - 1) :
    (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ +
      ∑ u ∈ Finset.Ico k (p - 1),
        ((-1 : ZMod p) ^ u * bernoulliMod p (p - 1 - u) * (((u + 1 : ℕ) : ZMod p))⁻¹) *
          (((u + 1).choose k : ℕ) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hk_nz : (k : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
    exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hstep1 :
      ∑ u ∈ Finset.Ico k (p - 1),
        ((-1 : ZMod p) ^ u * bernoulliMod p (p - 1 - u) * (((u + 1 : ℕ) : ZMod p))⁻¹) *
          (((u + 1).choose k : ℕ) : ZMod p) =
      ((k : ZMod p))⁻¹ *
        ∑ u ∈ Finset.Ico k (p - 1),
          (-1 : ZMod p) ^ u * (((u.choose (k - 1) : ℕ) : ZMod p)) *
            bernoulliMod p (p - 1 - u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_Ico] at hu
    have hu1_nz : (((u + 1 : ℕ) : ZMod p)) ≠ 0 := by
      intro h
      have hdvd : p ∣ (u + 1) := (ZMod.natCast_eq_zero_iff (u + 1) p).mp h
      exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hbin_nat : k * (u + 1).choose k = (u + 1) * u.choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq u (k - 1)
      have hk_s : (k - 1) + 1 = k := by omega
      rw [hk_s] at h
      linarith
    have hbin_mod :
        (k : ZMod p) * (((u + 1).choose k : ℕ) : ZMod p) =
          (((u + 1 : ℕ) : ZMod p)) * (((u.choose (k - 1) : ℕ) : ZMod p)) := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) hbin_nat
      simpa [Nat.cast_mul] using h
    have hdiv_mod :
        (((u + 1 : ℕ) : ZMod p))⁻¹ * (((u + 1).choose k : ℕ) : ZMod p) =
          ((k : ZMod p))⁻¹ * (((u.choose (k - 1) : ℕ) : ZMod p)) := by
      apply mul_left_cancel₀ hk_nz
      apply mul_left_cancel₀ hu1_nz
      calc (((u + 1 : ℕ) : ZMod p)) *
            ((k : ZMod p) * ((((u + 1 : ℕ) : ZMod p))⁻¹ * (((u + 1).choose k : ℕ) : ZMod p)))
        _ = ((((u + 1 : ℕ) : ZMod p)) * (((u + 1 : ℕ) : ZMod p))⁻¹) *
            ((k : ZMod p) * (((u + 1).choose k : ℕ) : ZMod p)) := by ring
        _ = (k : ZMod p) * (((u + 1).choose k : ℕ) : ZMod p) := by
          rw [mul_inv_cancel₀ hu1_nz, one_mul]
        _ = (((u + 1 : ℕ) : ZMod p)) * (((u.choose (k - 1) : ℕ) : ZMod p)) := hbin_mod
        _ = (((u + 1 : ℕ) : ZMod p)) *
            (((k : ZMod p) * ((k : ZMod p))⁻¹) * (((u.choose (k - 1) : ℕ) : ZMod p))) := by
          rw [mul_inv_cancel₀ hk_nz, one_mul]
        _ = (((u + 1 : ℕ) : ZMod p)) *
            ((k : ZMod p) * (((k : ZMod p))⁻¹ * (((u.choose (k - 1) : ℕ) : ZMod p)))) := by
          ring
    calc ((-1 : ZMod p) ^ u * bernoulliMod p (p - 1 - u) * (((u + 1 : ℕ) : ZMod p))⁻¹) *
          (((u + 1).choose k : ℕ) : ZMod p)
      _ = (-1 : ZMod p) ^ u * bernoulliMod p (p - 1 - u) *
          ((((u + 1 : ℕ) : ZMod p))⁻¹ * (((u + 1).choose k : ℕ) : ZMod p)) := by ring
      _ = (-1 : ZMod p) ^ u * bernoulliMod p (p - 1 - u) *
          (((k : ZMod p))⁻¹ * (((u.choose (k - 1) : ℕ) : ZMod p))) := by rw [hdiv_mod]
      _ = ((k : ZMod p))⁻¹ *
          ((-1 : ZMod p) ^ u * (((u.choose (k - 1) : ℕ) : ZMod p)) *
            bernoulliMod p (p - 1 - u)) := by ring
  rw [hstep1]
  have hstep2 :
      ∑ u ∈ Finset.Ico k (p - 1),
        (-1 : ZMod p) ^ u * (((u.choose (k - 1) : ℕ) : ZMod p)) * bernoulliMod p (p - 1 - u) =
      (-1 : ZMod p) ^ (k - 1) *
        ∑ n ∈ Finset.Ico 1 (p - k),
          (((p - k).choose n : ℕ) : ZMod p) * bernoulliMod p n := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij'
      (fun u _ => p - 1 - u)
      (fun n _ => p - 1 - n)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_Ico] at hu ⊢
      omega
    · intro n hn
      rw [Finset.mem_Ico] at hn ⊢
      omega
    · intro u hu
      rw [Finset.mem_Ico] at hu
      omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      omega
    · intro u hu
      rw [Finset.mem_Ico] at hu
      have hu_eq : u = p - 1 - (p - 1 - u) := by omega
      have href := choose_reflection_zmod hp2 hk1 (n := p - 1 - u) (by omega)
      rw [← hu_eq] at href
      rw [href]
      ring
  rw [hstep2]
  have hbern_q := sum_bernoulli (p - k)
  have hpk_ne1 : p - k ≠ 1 := by omega
  rw [ite_eq_right hpk_ne1] at hbern_q
  let sumZ : ZLocal p :=
    ∑ n ∈ (Finset.range (p - k)).attach,
      (((p - k).choose n.1 : ℕ) : ZLocal p) *
        ⟨bernoulli n.1, bernoulli_mem_zLocal p n.1 (by
          have := Finset.mem_range.mp n.2
          omega)⟩
  have hsumZ0 : sumZ = 0 := by
    ext
    change (sumZ : ℚ) = 0
    rw [← hbern_q]
    unfold sumZ
    push_cast
    rw [← Finset.sum_attach (Finset.range (p - k))]
  have hmod0 : toZMod p sumZ = 0 := by rw [hsumZ0, map_zero]
  have hmod_expand :
      toZMod p sumZ =
        ∑ n ∈ Finset.range (p - k), (((p - k).choose n : ℕ) : ZMod p) * bernoulliMod p n := by
    unfold sumZ
    rw [map_sum]
    conv_rhs => rw [← Finset.sum_attach (Finset.range (p - k))]
    apply Finset.sum_congr rfl
    intro n _
    have hn_lt : n.1 + 1 < p := by
      have := Finset.mem_range.mp n.2
      omega
    rw [map_mul, toZMod_natCast, bernoulliMod_eq_toZMod hn_lt]
  rw [hmod_expand] at hmod0
  have hrange_split : Finset.range (p - k) = insert 0 (Finset.Ico 1 (p - k)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange_split, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, one_mul,
    bernoulliMod_zero hp_prime.one_lt] at hmod0
  calc (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ +
        ((k : ZMod p))⁻¹ *
          ((-1 : ZMod p) ^ (k - 1) *
            ∑ n ∈ Finset.Ico 1 (p - k), (((p - k).choose n : ℕ) : ZMod p) * bernoulliMod p n)
    _ = (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ *
        (1 + ∑ n ∈ Finset.Ico 1 (p - k), (((p - k).choose n : ℕ) : ZMod p) * bernoulliMod p n) := by
      ring
    _ = 0 := by rw [hmod0, mul_zero]

/-- **Kummer-Free Sub-Modulo-`p^2` Formula for the Block Polynomial Coefficients**:
for every odd prime `p` and every `1 ≤ u ≤ p - 2`,
`(b_u : ZMod p) = (-1)^u * B_{p - 1 - u} / (u + 1)` in `ZMod p`. -/
theorem bInt_mod_eq_bernoulli {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u < p - 1) :
    (bInt p u : ZMod p) =
      (-1 : ZMod p) ^ u * bernoulliMod p (p - 1 - u) * (((u + 1 : ℕ) : ZMod p))⁻¹ := by
  exact triangular_system_unique p
    (fun v => (bInt p v : ZMod p))
    (fun v => (-1 : ZMod p) ^ v * bernoulliMod p (p - 1 - v) * (((v + 1 : ℕ) : ZMod p))⁻¹)
    (fun k hk1 hk2 => bInt_mod_triangular_eq p hk1 hk2)
    (fun k hk1 hk2 => bernoulli_candidate_triangular_eq hp2 hk1 hk2)
    u hu1 hu2

/-! ### Free Bonus Corollary 1: Emma Lehmer's Congruence (Equation (7)) -/

/-- Specializing `blockPoly_master_mod_eq` at `T = 0` yields `(w_p + 1) + ∑_{u=1}^{p-2} b_u = 0`
in `ZMod p`. -/
theorem wilsonQuotient_add_one_add_sum_bInt_mod (p : ℕ) [Fact p.Prime] :
    ((wilsonQuotient p : ZMod p) + 1) +
      ∑ u ∈ Finset.Ico 1 (p - 1), (bInt p u : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp1_ne0 : p - 1 ≠ 0 := by
    have := hp_prime.two_le
    omega
  have hev := congrArg (Polynomial.eval 0) (blockPoly_master_mod_eq p)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
    zero_pow hp1_ne0, sub_zero, zero_add] at hev
  have hsum1 :
      ∑ x ∈ Finset.Ico 1 p,
        (-1 : ZMod p) ^ (x - 1) * ((x : ZMod p))⁻¹ * (0 : ZMod p) ^ x = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : k ≠ 0 := by omega
    simp [zero_pow hk0]
  have hsum2 :
      ∑ x ∈ Finset.Ico 1 (p - 1),
        (bInt p x : ZMod p) * ((1 : ZMod p) ^ (x + 1) - (0 : ZMod p) ^ (x + 1)) =
      ∑ u ∈ Finset.Ico 1 (p - 1), (bInt p u : ZMod p) := by
    apply Finset.sum_congr rfl
    intro u _
    simp
  rw [hsum1, hsum2, add_zero] at hev
  exact hev

/-- Helper expressing `(1 + p B_{p - 1}) / p` as `-∑_{n=1}^{p-2} (binom(p, n) / p) B_n` in `ℚ`. -/
theorem lehmer_quotient_eq_neg_sum (p : ℕ) [Fact p.Prime] :
    (1 + (p : ℚ) * bernoulli (p - 1)) / (p : ℚ) =
      -(∑ n ∈ Finset.Ico 1 (p - 1), ((p.choose n / p : ℕ) : ℚ) * bernoulli n) := by
  have hp_prime : p.Prime := Fact.out
  have hsum := sum_bernoulli p
  rw [ite_eq_right (Nat.ne_of_gt hp_prime.one_lt)] at hsum
  have hp_split : Finset.range p = insert (p - 1) (insert 0 (Finset.Ico 1 (p - 1))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp_prime.two_le
    omega
  have hp1_not : p - 1 ∉ insert 0 (Finset.Ico 1 (p - 1)) := by
    have := hp_prime.two_le
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hp_split, Finset.sum_insert hp1_not, Finset.sum_insert (by simp)] at hsum
  have hcp1 : p.choose (p - 1) = p := by
    have hp_s : (p - 1) + 1 = p := Nat.sub_add_cancel hp_prime.pos
    conv_lhs =>
      arg 1
      rw [← hp_s]
    rw [Nat.choose_succ_self_right, hp_s]
  rw [hcp1, Nat.choose_zero_right, Nat.cast_one, one_mul, bernoulli_zero] at hsum
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hfactor :
      ∑ n ∈ Finset.Ico 1 (p - 1), (p.choose n : ℚ) * bernoulli n =
        (p : ℚ) * ∑ n ∈ Finset.Ico 1 (p - 1), ((p.choose n / p : ℕ) : ℚ) * bernoulli n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hdvd : p ∣ p.choose n := Nat.Prime.dvd_choose_self hp_prime (by omega) (by omega)
    have hmul : (p.choose n : ℚ) = (p : ℚ) * ((p.choose n / p : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [hmul, mul_assoc]
  rw [hfactor] at hsum
  rw [div_eq_iff hp0]
  linarith

/-- `(1 + p B_{p - 1}) / p` is `p`-integral for every prime `p`. -/
theorem lehmer_quotient_mem_zLocal (p : ℕ) [Fact p.Prime] :
    (1 + (p : ℚ) * bernoulli (p - 1)) / (p : ℚ) ∈ ZLocal p := by
  rw [lehmer_quotient_eq_neg_sum p]
  apply (ZLocal p).neg_mem
  apply (ZLocal p).sum_mem
  intro n hn
  rw [Finset.mem_Ico] at hn
  exact (ZLocal p).mul_mem (natCast_mem_zLocal p _) (bernoulli_mem_zLocal p n (by omega))

/-- **Emma Lehmer's Congruence (1938)** (`AH.tex` Equation `(7)`):
`(1 + p B_{p - 1}) / p ≡ w_p + 1 (mod p)` for every odd prime `p`, deduced directly as a
corollary of the `T = 0` specialization of our block-polynomial identity! -/
theorem lehmer_bernoulli_congruence {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    toZMod p ⟨(1 + (p : ℚ) * bernoulli (p - 1)) / (p : ℚ), lehmer_quotient_mem_zLocal p⟩ =
      (wilsonQuotient p : ZMod p) + 1 := by
  have hp_prime : p.Prime := Fact.out
  have hodd : Odd p := hp_prime.odd_of_ne_two hp2
  have heven_p1 : Even (p - 1) := by
    rcases hodd with ⟨m, rfl⟩
    exact ⟨m, by omega⟩
  let rhsZ : ZLocal p :=
    -(∑ n ∈ (Finset.Ico 1 (p - 1)).attach,
        ((p.choose n.1 / p : ℕ) : ZLocal p) *
          ⟨bernoulli n.1, bernoulli_mem_zLocal p n.1 (by
            have := Finset.mem_Ico.mp n.2
            omega)⟩)
  have heqZ :
      (⟨(1 + (p : ℚ) * bernoulli (p - 1)) / (p : ℚ), lehmer_quotient_mem_zLocal p⟩ : ZLocal p) =
        rhsZ := by
    ext
    change (1 + (p : ℚ) * bernoulli (p - 1)) / (p : ℚ) = rhsZ.1
    rw [lehmer_quotient_eq_neg_sum p]
    unfold rhsZ
    push_cast
    rw [← Finset.sum_attach (Finset.Ico 1 (p - 1))]
  rw [heqZ]
  unfold rhsZ
  rw [map_neg, map_sum]
  have hmatch :
      -(∑ x ∈ (Finset.Ico 1 (p - 1)).attach,
          toZMod p
            (((p.choose x.1 / p : ℕ) : ZLocal p) *
              ⟨bernoulli x.1, bernoulli_mem_zLocal p x.1 (by
                have := Finset.mem_Ico.mp x.2
                omega)⟩)) =
      -(∑ u ∈ Finset.Ico 1 (p - 1), (bInt p u : ZMod p)) := by
    congr 1
    rw [show ∑ u ∈ Finset.Ico 1 (p - 1), (bInt p u : ZMod p) =
        ∑ u ∈ Finset.Ico 1 (p - 1),
          (-1 : ZMod p) ^ u * bernoulliMod p (p - 1 - u) * (((u + 1 : ℕ) : ZMod p))⁻¹ from
      Finset.sum_congr rfl fun u hu =>
        bInt_mod_eq_bernoulli hp2 (Finset.mem_Ico.mp hu).1 (Finset.mem_Ico.mp hu).2]
    refine Finset.sum_bij'
      (fun x _ => p - 1 - x.1)
      (fun u hu => ⟨p - 1 - u, by
        have := Finset.mem_Ico.mp hu
        rw [Finset.mem_Ico]
        omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x _
      have hx := Finset.mem_Ico.mp x.2
      rw [Finset.mem_Ico]
      omega
    · intro u _
      exact Finset.mem_attach _ _
    · intro x _
      have hx := Finset.mem_Ico.mp x.2
      ext
      dsimp
      omega
    · intro u hu
      have := Finset.mem_Ico.mp hu
      dsimp
      omega
    · intro x _
      have hx := Finset.mem_Ico.mp x.2
      have hdiv_mod : ((p.choose x.1 / p : ℕ) : ZMod p) =
          (-1 : ZMod p) ^ (x.1 - 1) * ((x.1 : ZMod p))⁻¹ := by
        rw [← Int.cast_natCast (p.choose x.1 / p)]
        exact div_prime_choose_mod p hx.1 (by omega)
      rw [map_mul, toZMod_natCast, hdiv_mod,
        ← bernoulliMod_eq_toZMod (by omega)]
      have hsub_x : p - 1 - (p - 1 - x.1) = x.1 := by omega
      rw [hsub_x]
      have hcast_den : (((p - 1 - x.1 + 1 : ℕ) : ZMod p)) = -(x.1 : ZMod p) := by
        have hadd : (p - 1 - x.1 + 1) + x.1 = p := by omega
        have h0 : (((p - 1 - x.1 + 1 : ℕ) : ZMod p)) + (x.1 : ZMod p) = 0 := by
          rw [← Nat.cast_add, hadd, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left h0
      have hsign : (-1 : ZMod p) ^ (p - 1 - x.1) = (-1 : ZMod p) ^ x.1 := by
        have hsplit : p - 1 = (p - 1 - x.1) + x.1 := by omega
        have h1 : (-1 : ZMod p) ^ (p - 1) = 1 := heven_p1.neg_one_pow
        rw [hsplit, pow_add] at h1
        have hsq : (-1 : ZMod p) ^ x.1 * (-1 : ZMod p) ^ x.1 = 1 := by
          rw [← pow_add, ← two_mul]
          exact (even_two_mul x.1).neg_one_pow
        calc (-1 : ZMod p) ^ (p - 1 - x.1)
          _ = (-1 : ZMod p) ^ (p - 1 - x.1) * ((-1 : ZMod p) ^ x.1 * (-1 : ZMod p) ^ x.1) := by
            rw [hsq, mul_one]
          _ = ((-1 : ZMod p) ^ (p - 1 - x.1) * (-1 : ZMod p) ^ x.1) * (-1 : ZMod p) ^ x.1 := by ring
          _ = (-1 : ZMod p) ^ x.1 := by rw [h1, one_mul]
      have hsign2 : (-1 : ZMod p) ^ x.1 = -((-1 : ZMod p) ^ (x.1 - 1)) := by
        have hx_s : x.1 = (x.1 - 1) + 1 := by omega
        conv_lhs => rw [hx_s, pow_succ]
        ring
      rw [hcast_den, inv_neg, hsign, hsign2]
      ring
  rw [hmatch]
  have hw := wilsonQuotient_add_one_add_sum_bInt_mod p
  exact eq_of_sub_eq_zero (by linear_combination -hw)

/-! ### Free Bonus Corollary 2: Avitabile–Mattarei Functional Equation for `γ(X)` -/

/-- The divided-Bernoulli polynomial `γ(X) = ∑_{n=1}^{p-2} (B_n / n) X^{p - n} ∈ (ZMod p)[X]`
of Avitabile and Mattarei. -/
noncomputable def gammaPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ n ∈ Finset.Ico 1 (p - 1),
    Polynomial.C (bernoulliMod p n * ((n : ZMod p))⁻¹) * Polynomial.X ^ (p - n)

/-- The truncated logarithm polynomial `£_1(X) = ∑_{k=1}^{p-1} X^k / k ∈ (ZMod p)[X]`. -/
noncomputable def truncLogPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.Ico 1 p,
    Polynomial.C (((k : ZMod p))⁻¹) * Polynomial.X ^ k

/-- Re-indexed representation `γ(X) = - ∑_{k=2}^{p-1} (B_{p - k} / k) X^k` (`AH.tex` Section 3). -/
theorem gammaPoly_eq_neg_sum (p : ℕ) [Fact p.Prime] :
    gammaPoly p =
      -(∑ k ∈ Finset.Ico 2 p,
          Polynomial.C (bernoulliMod p (p - k) * ((k : ZMod p))⁻¹) * Polynomial.X ^ k) := by
  unfold gammaPoly
  rw [← Finset.sum_neg_distrib]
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
    rw [hsub, hcast, inv_neg, mul_neg, Polynomial.C_neg, neg_mul, neg_neg]

/-- **Avitabile–Mattarei Functional Equation for `γ(X)`** (`AH.tex` Proposition 6, Equation `(16)`):
`γ(X - 1) - γ(X) = £_1(X) + X^{p - 1} - w_p - 1` in `(ZMod p)[X]`, obtained directly by
substituting `T = -X` into `blockPoly_master_mod_eq`! -/
theorem gammaPoly_functional_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (gammaPoly p).comp (Polynomial.X - 1) - gammaPoly p =
      truncLogPoly p + Polynomial.X ^ (p - 1) -
        Polynomial.C (wilsonQuotient p : ZMod p) - 1 := by
  have hp_prime : p.Prime := Fact.out
  have hodd : Odd p := hp_prime.odd_of_ne_two hp2
  have heven_p1 : Even (p - 1) := by
    rcases hodd with ⟨m, rfl⟩
    exact ⟨m, by omega⟩
  have hsub := congrArg (fun f => f.comp (-(Polynomial.X : Polynomial (ZMod p))))
    (blockPoly_master_mod_eq p)
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.C_comp,
    Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.zero_comp] at hsub
  have hneg_X_p1 : (-(Polynomial.X : Polynomial (ZMod p))) ^ (p - 1) = Polynomial.X ^ (p - 1) := by
    have h1 : (-(Polynomial.X : Polynomial (ZMod p))) = (-1 : Polynomial (ZMod p)) * Polynomial.X := by
      ring
    rw [h1, mul_pow, heven_p1.neg_one_pow, one_mul]
  have hlog :
      (∑ x ∈ Finset.Ico 1 p,
        Polynomial.C ((-1 : ZMod p) ^ (x - 1) * ((x : ZMod p))⁻¹) *
          (-(Polynomial.X : Polynomial (ZMod p))) ^ x) =
      -truncLogPoly p := by
    unfold truncLogPoly
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hneg_pow :
        (-(Polynomial.X : Polynomial (ZMod p))) ^ k =
          Polynomial.C ((-1 : ZMod p) ^ k) * Polynomial.X ^ k := by
      have h1 : (-(Polynomial.X : Polynomial (ZMod p))) =
          Polynomial.C (-1 : ZMod p) * Polynomial.X := by simp
      rw [h1, mul_pow, ← Polynomial.C_pow]
    rw [hneg_pow, ← mul_assoc, ← Polynomial.C_mul]
    have hsign : (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ * (-1 : ZMod p) ^ k =
        -(((k : ZMod p))⁻¹) := by
      have hk_s : k = (k - 1) + 1 := by omega
      have hsq : (-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1) = 1 := by
        rw [← pow_add, ← two_mul]
        exact (even_two_mul (k - 1)).neg_one_pow
      conv_lhs =>
        arg 2
        rw [hk_s, pow_succ]
      calc (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ *
            ((-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p))
        _ = ((-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1)) * (-((k : ZMod p))⁻¹) := by ring
        _ = -(((k : ZMod p))⁻¹) := by rw [hsq, one_mul]
    rw [hsign, Polynomial.C_neg, neg_mul]
  have hgamma_diff :
      (∑ x ∈ Finset.Ico 1 (p - 1),
        Polynomial.C (bInt p x : ZMod p) *
          ((-(Polynomial.X : Polynomial (ZMod p)) + 1) ^ (x + 1) - (-Polynomial.X) ^ (x + 1))) =
      (gammaPoly p).comp (Polynomial.X - 1) - gammaPoly p := by
    rw [gammaPoly_eq_neg_sum p, Polynomial.neg_comp, Polynomial.sum_comp]
    have h1 :
        -(∑ x ∈ Finset.Ico 2 p,
            (Polynomial.C (bernoulliMod p (p - x) * ((x : ZMod p))⁻¹) *
              Polynomial.X ^ x).comp (Polynomial.X - 1)) -
          -(∑ k ∈ Finset.Ico 2 p,
              Polynomial.C (bernoulliMod p (p - k) * ((k : ZMod p))⁻¹) * Polynomial.X ^ k) =
        ∑ k ∈ Finset.Ico 2 p,
          Polynomial.C (-(bernoulliMod p (p - k) * ((k : ZMod p))⁻¹)) *
            ((Polynomial.X - 1) ^ k - Polynomial.X ^ k) := by
      rw [neg_sub_neg, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.C_neg]
      ring
    rw [h1]
    refine Finset.sum_bij'
      (fun u _ => u + 1)
      (fun k _ => k - 1)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_Ico] at hu ⊢
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro u _
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      omega
    · intro u hu
      rw [Finset.mem_Ico] at hu
      rw [bInt_mod_eq_bernoulli hp2 hu.1 hu.2]
      have hsub_u : p - (u + 1) = p - 1 - u := by omega
      have hneg1 : (-(Polynomial.X : Polynomial (ZMod p)) + 1) ^ (u + 1) - (-Polynomial.X) ^ (u + 1) =
          Polynomial.C ((-1 : ZMod p) ^ (u + 1)) * ((Polynomial.X - 1) ^ (u + 1) - Polynomial.X ^ (u + 1)) := by
        have ha : (-(Polynomial.X : Polynomial (ZMod p)) + 1) =
            Polynomial.C (-1 : ZMod p) * (Polynomial.X - 1) := by
          simp
          ring
        have hb : (-(Polynomial.X : Polynomial (ZMod p))) =
            Polynomial.C (-1 : ZMod p) * Polynomial.X := by simp
        rw [ha, hb, mul_pow, mul_pow, ← Polynomial.C_pow]
        ring
      have hsign : (-1 : ZMod p) ^ u * (-1 : ZMod p) ^ (u + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul u).neg_one_pow, one_mul]
      rw [hsub_u, hneg1, ← mul_assoc, ← Polynomial.C_mul]
      congr 1
      congr 1
      calc (-1 : ZMod p) ^ u * bernoulliMod p (p - 1 - u) * (((u + 1 : ℕ) : ZMod p))⁻¹ *
            (-1 : ZMod p) ^ (u + 1)
        _ = ((-1 : ZMod p) ^ u * (-1 : ZMod p) ^ (u + 1)) *
            (bernoulliMod p (p - 1 - u) * (((u + 1 : ℕ) : ZMod p))⁻¹) := by ring
        _ = -(bernoulliMod p (p - 1 - u) * (((u + 1 : ℕ) : ZMod p))⁻¹) := by
          rw [hsign, neg_one_mul]
  rw [hneg_X_p1, hlog, hgamma_diff, Polynomial.C_add, map_one] at hsub
  exact eq_of_sub_eq_zero (by linear_combination hsub)

/-- Evaluation `£_1(1) = ∑_{k=1}^{p-1} 1 / k = 0` in `ZMod p` for every odd prime `p`. -/
theorem truncLogPoly_eval_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (truncLogPoly p).eval 1 = 0 := by
  have hp_prime : p.Prime := Fact.out
  unfold truncLogPoly
  rw [eval_finset_sum_poly]
  have hinv_sum :
      ∑ k ∈ Finset.Ico 1 p,
        (Polynomial.C (((k : ZMod p))⁻¹) * Polynomial.X ^ k).eval 1 =
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ := by
    apply Finset.sum_congr rfl
    intro k _
    simp
  rw [hinv_sum]
  have hrev :
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ =
        ∑ k ∈ Finset.Ico 1 p, -(((k : ZMod p))⁻¹) := by
    refine Finset.sum_bij'
      (fun k _ => p - k)
      (fun k _ => p - k)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        have hadd : (p - k) + k = p := by omega
        have h0 : ((p - k : ℕ) : ZMod p) + (k : ZMod p) = 0 := by
          rw [← Nat.cast_add, hadd, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left h0
      rw [hcast, inv_neg, neg_neg]
  have hdouble : (2 : ZMod p) * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ = 0 := by
    rw [two_mul]
    nth_rw 2 [hrev]
    rw [← Finset.sum_add_distrib]
    simp
  have h2_nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hp_ge : 2 ≤ p := hp_prime.two_le
    omega
  exact (mul_eq_zero.mp hdouble).resolve_left h2_nz

/-- Evaluation `γ(1) = ∑_{n=1}^{p-2} B_n / n = w_p` in `ZMod p` (`AH.tex` Section 4). -/
theorem gammaPoly_eval_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (gammaPoly p).eval 1 = (wilsonQuotient p : ZMod p) := by
  have hev := congrArg (Polynomial.eval 1) (gammaPoly_functional_eq hp2)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C,
    sub_self, one_pow] at hev
  have hg0 : (gammaPoly p).eval 0 = 0 := by
    unfold gammaPoly
    rw [eval_finset_sum_poly]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hpn : p - n ≠ 0 := by omega
    simp [zero_pow hpn]
  rw [hg0, truncLogPoly_eval_one hp2] at hev
  exact eq_of_sub_eq_zero (by linear_combination -hev)

end ArtinHasseBernoulli

end
