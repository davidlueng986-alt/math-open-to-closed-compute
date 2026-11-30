import CollatzWave23.UCBReduction
import CollatzWave23.WaveMinimaConj32
import CollatzWave23.ThreeAxiomMixing
import CollatzWave23.Wave24Portals
import CollatzWave23.Wave26Theorems

-- 1. UCB_Reduction + Q_BT Skeleton & Coprime-Target Lift (9 theorems)
#print axioms CollatzWave23.UCBReduction.syracuse_mul_pow2
#print axioms CollatzWave23.UCBReduction.syracuse_odd
#print axioms CollatzWave23.UCBReduction.badSet_collatzStep
#print axioms CollatzWave23.UCBReduction.badSet_mul_pow2
#print axioms CollatzWave23.UCBReduction.ucb_implies_density_lt_one
#print axioms CollatzWave23.UCBReduction.density_lt_one_implies_not_thick
#print axioms CollatzWave23.UCBReduction.ucb_and_thickness_implies_full_collatz
#print axioms CollatzWave23.UCBReduction.coprime_target_lift_exists
#print axioms CollatzWave23.UCBReduction.coprime_target_lift_reachesOne

-- 2. Wave 22-3 Conjecture 3.2 (arXiv:2611.14569v1) & Base-3 Wave-Peak Bound (9 theorems)
#print axioms CollatzWave23.WaveMinimaConj32.wave_min_identity_int
#print axioms CollatzWave23.WaveMinimaConj32.generalized_wave_identity
#print axioms CollatzWave23.WaveMinimaConj32.conj32_coprime
#print axioms CollatzWave23.WaveMinimaConj32.gcd_mu_compressedStep
#print axioms CollatzWave23.WaveMinimaConj32.compressed_wave_peak
#print axioms CollatzWave23.WaveMinimaConj32.wave_peak_coprime
#print axioms CollatzWave23.WaveMinimaConj32.base3Weight_pow3_mul_sub_one
#print axioms CollatzWave23.WaveMinimaConj32.base3DigitSum_pow3_mul_sub_one
#print axioms CollatzWave23.WaveMinimaConj32.wave_peak_base3_weight_ge

-- 3. Wave 22-5 3-Axiom Sub-Unity & Prime-Ideal Mixing Lemmas (10 theorems)
#print axioms CollatzWave23.ThreeAxiomMixing.gcd_consecutive_dvd_d
#print axioms CollatzWave23.ThreeAxiomMixing.gcd_consecutive_eq_one_of_d_eq_one
#print axioms CollatzWave23.ThreeAxiomMixing.psi_dp_well_defined
#print axioms CollatzWave23.ThreeAxiomMixing.psi_dp_injective
#print axioms CollatzWave23.ThreeAxiomMixing.sticky_self_loop_iff_dvd_d
#print axioms CollatzWave23.ThreeAxiomMixing.prime_ideal_ejection
#print axioms CollatzWave23.ThreeAxiomMixing.choose_le_pow2
#print axioms CollatzWave23.ThreeAxiomMixing.sub_unity_above_double
#print axioms CollatzWave23.ThreeAxiomMixing.sub_unity_quotient_lt
#print axioms CollatzWave23.ThreeAxiomMixing.sub_unity_critical_max_5_8

-- 4. Wave 24-25 Portals: 24-1 through 24-6 + 25-5 Catalan-Gap Dichotomy (29 theorems)
#print axioms CollatzWave23.Wave24Portals.pow3_gt_two_mul_pow2
#print axioms CollatzWave23.Wave24Portals.chiral_pow_lt
#print axioms CollatzWave23.Wave24Portals.mod_p_ideal_step
#print axioms CollatzWave23.Wave24Portals.mod_p_ideal_invariant
#print axioms CollatzWave23.Wave24Portals.six_pow_A_grid_cert
#print axioms CollatzWave23.Wave24Portals.collatzInt_conj
#print axioms CollatzWave23.Wave24Portals.iterateInt_collatzInt_conj
#print axioms CollatzWave23.Wave24Portals.cycle_multiplier_pos_b
#print axioms CollatzWave23.Wave24Portals.cycle_multiplier_neg_b
#print axioms CollatzWave23.Wave24Portals.telescope_geom2a
#print axioms CollatzWave23.Wave24Portals.primitive_cycle_dvd_gap
#print axioms CollatzWave23.Wave24Portals.prime_transfer_disjoint_support
#print axioms CollatzWave23.Wave24Portals.prime_transfer_valuation_conservation
#print axioms CollatzWave23.Wave24Portals.forward_inv_zero_expansion
#print axioms CollatzWave23.Wave24Portals.catalan_2_sub_3_eq_one
#print axioms CollatzWave23.Wave24Portals.catalan_2_sub_3_nat_sub_eq_one
#print axioms CollatzWave23.Wave24Portals.catalan_2_sub_3_ge_five
#print axioms CollatzWave23.Wave24Portals.catalan_3_sub_2_eq_one
#print axioms CollatzWave23.Wave24Portals.ultrametric_2adic_expansion
#print axioms CollatzWave23.Wave24Portals.lz78_pow3_lt_pow2_17_27
#print axioms CollatzWave23.Wave24Portals.lz78_entropy_lt_24_25
#print axioms CollatzWave23.Wave24Portals.three_div_escape
#print axioms CollatzWave23.Wave24Portals.three_div_escape_iter
#print axioms CollatzWave23.Wave24Portals.cuntz_S0_V0
#print axioms CollatzWave23.Wave24Portals.cuntz_S0_V1
#print axioms CollatzWave23.Wave24Portals.cuntz_S0_V2
#print axioms CollatzWave23.Wave24Portals.cuntz_S1_V0
#print axioms CollatzWave23.Wave24Portals.cuntz_S1_V1
#print axioms CollatzWave23.Wave24Portals.cuntz_S1_V2

-- 5. Wave 26 Unconditional Theorems: 26-2 through 26-6 (34 theorems)
#print axioms CollatzWave23.Wave26Theorems.collapse_unit_ge2_l1
#print axioms CollatzWave23.Wave26Theorems.collapse_unit_ge2_l2
#print axioms CollatzWave23.Wave26Theorems.collapse_unit_eq1_l1
#print axioms CollatzWave23.Wave26Theorems.collapse_unit_eq1_l2
#print axioms CollatzWave23.Wave26Theorems.collapsed_term_count_le_min
#print axioms CollatzWave23.Wave26Theorems.collapsed_term_count_le_k
#print axioms CollatzWave23.Wave26Theorems.log2_eight_fifths_bracket
#print axioms CollatzWave23.Wave26Theorems.syracuse_adelic_carry_identity
#print axioms CollatzWave23.Wave26Theorems.adelicCarry_pos
#print axioms CollatzWave23.Wave26Theorems.tight_corridor_pos_c
#print axioms CollatzWave23.Wave26Theorems.tight_corridor_neg_c
#print axioms CollatzWave23.Wave26Theorems.msb_catastrophe_plus_annihilates
#print axioms CollatzWave23.Wave26Theorems.msb_catastrophe_annihilates_to_one
#print axioms CollatzWave23.Wave26Theorems.msb_catastrophe_minus_mersenne
#print axioms CollatzWave23.Wave26Theorems.msb_catastrophe_mod_four
#print axioms CollatzWave23.Wave26Theorems.walk_sandwich_lower
#print axioms CollatzWave23.Wave26Theorems.forward_dual_ballot_from_xmax
#print axioms CollatzWave23.Wave26Theorems.hump_term_le_pow4
#print axioms CollatzWave23.Wave26Theorems.hump_tail_mass_bound
#print axioms CollatzWave23.Wave26Theorems.universal_minimal_deficit_cap
#print axioms CollatzWave23.Wave26Theorems.perron_poly_1free_M2_factor
#print axioms CollatzWave23.Wave26Theorems.perron_poly_1free_M2_unique_root
#print axioms CollatzWave23.Wave26Theorems.ber34_prob_k_ge_8
#print axioms CollatzWave23.Wave26Theorems.ber34_wave_minima_density
#print axioms CollatzWave23.Wave26Theorems.h2_three_quarters_lt_one
#print axioms CollatzWave23.Wave26Theorems.h2_three_quarters_tight_bracket
#print axioms CollatzWave23.Wave26Theorems.subshift_00_free_deficit_pos
#print axioms CollatzWave23.Wave26Theorems.base2a_mul_zero_carry
#print axioms CollatzWave23.Wave26Theorems.base2a_odd_boundary_zero_carry
#print axioms CollatzWave23.Wave26Theorems.base2a_odd_step_zero_carry_bulk
#print axioms CollatzWave23.Wave26Theorems.gcd_pow2_sub_pow3_six
#print axioms CollatzWave23.Wave26Theorems.base6_boundary_markov_stationary
#print axioms CollatzWave23.Wave26Theorems.base6_boundary_markov_p1_eq_p7
#print axioms CollatzWave23.Wave26Theorems.base6_quiescent_vacua
