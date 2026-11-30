import CollatzWave23.UCBReduction
import CollatzWave23.WaveMinimaConj32
import CollatzWave23.ThreeAxiomMixing

-- 1. UCB_Reduction + Q_BT Skeleton & Coprime-Target Lift
#print axioms CollatzWave23.UCBReduction.syracuse_mul_pow2
#print axioms CollatzWave23.UCBReduction.syracuse_odd
#print axioms CollatzWave23.UCBReduction.badSet_collatzStep
#print axioms CollatzWave23.UCBReduction.badSet_mul_pow2
#print axioms CollatzWave23.UCBReduction.ucb_implies_density_lt_one
#print axioms CollatzWave23.UCBReduction.density_lt_one_implies_not_thick
#print axioms CollatzWave23.UCBReduction.ucb_and_thickness_implies_full_collatz
#print axioms CollatzWave23.UCBReduction.coprime_target_lift_exists
#print axioms CollatzWave23.UCBReduction.coprime_target_lift_reachesOne

-- 2. Wave 22-3 Conjecture 3.2 (arXiv:2611.14569v1) & Base-3 Wave-Peak Bound
#print axioms CollatzWave23.WaveMinimaConj32.wave_min_identity_int
#print axioms CollatzWave23.WaveMinimaConj32.generalized_wave_identity
#print axioms CollatzWave23.WaveMinimaConj32.conj32_coprime
#print axioms CollatzWave23.WaveMinimaConj32.gcd_mu_compressedStep
#print axioms CollatzWave23.WaveMinimaConj32.compressed_wave_peak
#print axioms CollatzWave23.WaveMinimaConj32.wave_peak_coprime
#print axioms CollatzWave23.WaveMinimaConj32.base3Weight_pow3_mul_sub_one
#print axioms CollatzWave23.WaveMinimaConj32.base3DigitSum_pow3_mul_sub_one
#print axioms CollatzWave23.WaveMinimaConj32.wave_peak_base3_weight_ge

-- 3. Wave 22-5 3-Axiom Sub-Unity & Prime-Ideal Mixing Lemmas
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
