import CollatzWave23.UCBReduction
import CollatzWave23.WaveMinimaConj32
import CollatzWave23.ThreeAxiomMixing
import CollatzWave23.Wave24Portals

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
