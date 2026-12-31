module

public import ArtinHasseBernoulli.Conjecture3
public import ArtinHasseBernoulli.SubsequenceBarrier
public import ArtinHasseBernoulli.BernoulliRootsSums
public import ArtinHasseBernoulli.PartitionClosedForms

@[expose] public section

/-!
# Compile-Time Foundation Audit of All Main Theorems, Propositions, Lemmas, and Corollaries

Every `#guard_msgs in #print axioms` check below is verified at compile time during `lake build`,
confirming that all 84 formalized theorems, propositions, lemmas, and corollaries depend solely on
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

/-- info: 'ArtinHasseBernoulli.coeff_pow_card_ps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.coeff_pow_card_ps

/-- info: 'ArtinHasseBernoulli.Ep_derivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.Ep_derivative_eq

/-- info: 'ArtinHasseBernoulli.ahPowerSumSeries_eq_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.ahPowerSumSeries_eq_one_add

/--
info: 'ArtinHasseBernoulli.ahPowerSumSeries_pow_mul_primePower_pow_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ArtinHasseBernoulli.ahPowerSumSeries_pow_mul_primePower_pow_sub_one

/-- info: 'ArtinHasseBernoulli.ahReconSeries_derivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.ahReconSeries_derivative_eq

/-- info: 'ArtinHasseBernoulli.Ep_reconstruction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.Ep_reconstruction_eq

/--
info: 'ArtinHasseBernoulli.ahPowerSumSeries_pow_mul_ahReconSeries_mul_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ArtinHasseBernoulli.ahPowerSumSeries_pow_mul_ahReconSeries_mul_neg

/-- info: 'ArtinHasseBernoulli.G_mul_G_neg_mul_powerSum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.G_mul_G_neg_mul_powerSum_eq_one

/-- info: 'ArtinHasseBernoulli.avitabile_mattarei_proposition_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.avitabile_mattarei_proposition_1

/-- info: 'ArtinHasseBernoulli.avitabile_mattarei_proposition_2_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.avitabile_mattarei_proposition_2_full

/-- info: 'ArtinHasseBernoulli.X_pow_succ_p_dvd_X_mul_derivative_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.X_pow_succ_p_dvd_X_mul_derivative_G

/-- info: 'ArtinHasseBernoulli.logDeriv_G_coeff_p_eq_wilson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.logDeriv_G_coeff_p_eq_wilson

/-- info: 'ArtinHasseBernoulli.eq_conj_gamma_A_mod_succ_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.eq_conj_gamma_A_mod_succ_p

/-- info: 'ArtinHasseBernoulli.alternating_weighted_sum_at_p_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.alternating_weighted_sum_at_p_eq_zero

/-- info: 'ArtinHasseBernoulli.one_sub_X_pow_sub_one_sub_X_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.one_sub_X_pow_sub_one_sub_X_pow_eq

/-- info: 'ArtinHasseBernoulli.map_granvilleQuotPoly_eq_truncLogPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.map_granvilleQuotPoly_eq_truncLogPoly

/-- info: 'ArtinHasseBernoulli.granville_int_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.granville_int_congruence

/-- info: 'ArtinHasseBernoulli.gammaPoly_add_comp_neg_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.gammaPoly_add_comp_neg_X

/-- info: 'ArtinHasseBernoulli.gammaPoly_symm_functional_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.gammaPoly_symm_functional_eq

/-- info: 'ArtinHasseBernoulli.ediv_prime_floor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.ediv_prime_floor_bounds

/-- info: 'ArtinHasseBernoulli.ediv_prime_sub_pred_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.ediv_prime_sub_pred_mod

/-- info: 'ArtinHasseBernoulli.nielsen_amended_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.nielsen_amended_congruence

/-- info: 'ArtinHasseBernoulli.truncLogPoly_eval_inv_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.truncLogPoly_eval_inv_two

/-- info: 'ArtinHasseBernoulli.sum_two_pow_bernoulli_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.sum_two_pow_bernoulli_div

/-- info: 'ArtinHasseBernoulli.phi6_dvd_truncLogPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.phi6_dvd_truncLogPoly

/-- info: 'ArtinHasseBernoulli.sixth_root_bernoulli_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.sixth_root_bernoulli_sum

/-- info: 'ArtinHasseBernoulli.two_pow_half_and_phi4_dvd_truncLogPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.two_pow_half_and_phi4_dvd_truncLogPoly

/-- info: 'ArtinHasseBernoulli.eighth_root_bernoulli_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.eighth_root_bernoulli_sum

/-- info: 'ArtinHasseBernoulli.expArgPoly_comp_neg_X_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.expArgPoly_comp_neg_X_eq

/-- info: 'ArtinHasseBernoulli.a_mul_prime_eq_coeff_truncExp_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_mul_prime_eq_coeff_truncExp_odd

/-- info: 'ArtinHasseBernoulli.a_mul_prime_eq_odd_partition_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_mul_prime_eq_odd_partition_sum

/-- info: 'ArtinHasseBernoulli.a_pow_div_factorial_eq_conv_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_pow_div_factorial_eq_conv_sum

/-- info: 'ArtinHasseBernoulli.a_ten_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_ten_p

/-- info: 'ArtinHasseBernoulli.a_eleven_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArtinHasseBernoulli.a_eleven_p

end
