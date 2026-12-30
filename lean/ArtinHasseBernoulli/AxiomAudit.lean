module

public import ArtinHasseBernoulli.Conjecture3

@[expose] public section

/-!
# Compile-Time Axiom Audit of All Main Theorems, Propositions, Lemmas, and Corollaries

Every `#guard_msgs in #print axioms` check below is verified at compile time during `lake build`,
confirming that all 50 formalized theorems, propositions, lemmas, and corollaries depend solely on
Lean 4's three standard foundational principles (`{propext, Classical.choice, Quot.sound}`), with
no unproved placeholders, no user-declared postulates, and no kernel reflection shortcuts.
-/

/-- info: 'ArtinHasseBernoulli.bernoulli_one_eq_neg_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.bernoulli_one_eq_neg_half

/-- info: 'ArtinHasseBernoulli.isPIntegral_iff_exists_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.isPIntegral_iff_exists_div

/-- info: 'ArtinHasseBernoulli.toZMod_eq_zero_iff_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.toZMod_eq_zero_iff_dvd

/-- info: 'ArtinHasseBernoulli.bernoulli_mem_zLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.bernoulli_mem_zLocal

/-- info: 'ArtinHasseBernoulli.u_rec_kanesaka_sekiguchi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.u_rec_kanesaka_sekiguchi

/-- info: 'ArtinHasseBernoulli.u_eq_combinatorial_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.u_eq_combinatorial_sum

/-- info: 'ArtinHasseBernoulli.u_lt_sq_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.u_lt_sq_eq_sum

/-- info: 'ArtinHasseBernoulli.u_mul_prime_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.u_mul_prime_eq_sum

/-- info: 'ArtinHasseBernoulli.artinHasseSeries_pow_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.artinHasseSeries_pow_prime

/-- info: 'ArtinHasseBernoulli.u_mem_zLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.u_mem_zLocal

/-- info: 'ArtinHasseBernoulli.a_prime_eq_neg_wilsonQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_prime_eq_neg_wilsonQuotient

/-- info: 'ArtinHasseBernoulli.Ep_mul_Ep_neg_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.Ep_mul_Ep_neg_eq_one

/-- info: 'ArtinHasseBernoulli.blockPoly_telescoping_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.blockPoly_telescoping_sub

/-- info: 'ArtinHasseBernoulli.blockPoly_mod_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.blockPoly_mod_p

/-- info: 'ArtinHasseBernoulli.blockPoly_eq_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.blockPoly_eq_decomp

/-- info: 'ArtinHasseBernoulli.blockPoly_master_mod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.blockPoly_master_mod_eq

/-- info: 'ArtinHasseBernoulli.choose_reflection_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.choose_reflection_zmod

/-- info: 'ArtinHasseBernoulli.bInt_mod_eq_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.bInt_mod_eq_bernoulli

/-- info: 'ArtinHasseBernoulli.lehmer_bernoulli_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.lehmer_bernoulli_congruence

/-- info: 'ArtinHasseBernoulli.gammaPoly_functional_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.gammaPoly_functional_eq

/-- info: 'ArtinHasseBernoulli.truncLogPoly_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.truncLogPoly_eval_one

/-- info: 'ArtinHasseBernoulli.gammaPoly_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.gammaPoly_eval_one

/-- info: 'ArtinHasseBernoulli.factorial_mul_prime_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.factorial_mul_prime_eq

/-- info: 'ArtinHasseBernoulli.u_mul_prime_finite_diff_zLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.u_mul_prime_finite_diff_zLocal

/-- info: 'ArtinHasseBernoulli.sum_alternating_choose_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.sum_alternating_choose_eval_eq

/-- info: 'ArtinHasseBernoulli.exists_powerSumRem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.exists_powerSumRem

/-- info: 'ArtinHasseBernoulli.HasExcess.alternating_sum_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.HasExcess.alternating_sum_dvd

/-- info: 'ArtinHasseBernoulli.exists_dSeq_decomp_mod_ppow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.exists_dSeq_decomp_mod_ppow

/-- info: 'ArtinHasseBernoulli.u_mul_prime_mod_ppow_master' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.u_mul_prime_mod_ppow_master

/-- info: 'ArtinHasseBernoulli.fermat_power_sum_alternating_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.fermat_power_sum_alternating_zmod

/-- info: 'ArtinHasseBernoulli.G_coeff_eq_truncExp_rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.G_coeff_eq_truncExp_rho

/-- info: 'ArtinHasseBernoulli.G_sub_truncExp_rho_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.G_sub_truncExp_rho_dvd

/-- info: 'ArtinHasseBernoulli.G_mul_G_neg_sub_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.G_mul_G_neg_sub_dvd

/-- info: 'ArtinHasseBernoulli.even_subsequence_relation_lt_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.even_subsequence_relation_lt_p

/-- info: 'ArtinHasseBernoulli.eq_conj_gamma_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.eq_conj_gamma_B

/-- info: 'ArtinHasseBernoulli.eq_conj_gamma_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.eq_conj_gamma_A

/-- info: 'ArtinHasseBernoulli.avitabile_mattarei_conjecture_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.avitabile_mattarei_conjecture_3

/-- info: 'ArtinHasseBernoulli.truncLogPoly_comp_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.truncLogPoly_comp_one_add

/--
info: 'ArtinHasseBernoulli.X_pow_p_dvd_truncLogPoly_comp_truncExpMod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ArtinHasseBernoulli.X_pow_p_dvd_truncLogPoly_comp_truncExpMod

/-- info: 'ArtinHasseBernoulli.eq_conj_G_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.eq_conj_G_D

/-- info: 'ArtinHasseBernoulli.eq_conj_G_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.eq_conj_G_C

/-- info: 'ArtinHasseBernoulli.G_coeff_linear_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.G_coeff_linear_recurrence

/-- info: 'ArtinHasseBernoulli.a_two_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_two_p

/-- info: 'ArtinHasseBernoulli.a_three_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_three_p

/-- info: 'ArtinHasseBernoulli.a_four_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_four_p

/-- info: 'ArtinHasseBernoulli.a_five_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_five_p

/-- info: 'ArtinHasseBernoulli.a_six_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_six_p

/-- info: 'ArtinHasseBernoulli.a_seven_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_seven_p

/-- info: 'ArtinHasseBernoulli.a_eight_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_eight_p

/-- info: 'ArtinHasseBernoulli.a_nine_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_nine_p

end
