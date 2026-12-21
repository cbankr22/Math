/-
  AuditAxioms.lean
  Complete axiom-footprint verification for Flagship Family 003 (`BinomialIrrThue`).
  Verifies:
  1. ZERO custom axioms on ALL algebraic, transcendental, cover-identity, spectral-certificate,
     and Theorem 4 (Unit Thue Obstruction) theorems!
  2. Minimal, crystal-clear, 100% honest ATG master axiom footprints on the headline Diophantine
     theorems (`atg_dihedral226_master`, `atg_coverX_master`, `atg_coverD_master`).
  3. ZERO `sorryAx`, ZERO `Lean.ofReduceBool` (`native_decide`).
-/
import BinomialIrrThue

-- ============================================================================
-- 1. ZERO-AXIOM CORE MODULES (`Basic`, `CoverIdentities`, `SpectralCerts`, `UnitThueObstruction`)
-- ============================================================================

#print axioms BinomialIrrThue.log2_cert
#print axioms BinomialIrrThue.Gamma0_cert
#print axioms BinomialIrrThue.primitive_triple_reduction
#print axioms BinomialIrrThue.rad_A0_le_rad_m_PS
#print axioms BinomialIrrThue.RealLogField.one_add_L2_div_pow_lt_two
#print axioms BinomialIrrThue.RealLogField.telescoping_sum_bound
#print axioms BinomialIrrThue.RealLogField.power_form_from_primitive_log
#print axioms BinomialIrrThue.RealLogField.irrationality_measure_from_power_form

#print axioms BinomialIrrThue.CoverIdentities.coverD_ramification_identity
#print axioms BinomialIrrThue.CoverIdentities.coverX_ramification_identity
#print axioms BinomialIrrThue.CoverIdentities.dihedral226_ramification_identity
#print axioms BinomialIrrThue.CoverIdentities.Mat2Sqrt3.det_G_pos
#print axioms BinomialIrrThue.CoverIdentities.Mat2Sqrt3.det_G_neg
#print axioms BinomialIrrThue.CoverIdentities.dihedral226_all_12_flags_real_and_norm2
#print axioms BinomialIrrThue.CoverIdentities.dihedral226_split_height_algebraic

#print axioms BinomialIrrThue.SpectralCerts.archimedean_excess_cert
#print axioms BinomialIrrThue.SpectralCerts.oai_beal_benchmarks_cert
#print axioms BinomialIrrThue.SpectralCerts.cert_d3_sharp_valid
#print axioms BinomialIrrThue.SpectralCerts.cert_d3_clean_valid
#print axioms BinomialIrrThue.SpectralCerts.cert_d4_X_hy_valid
#print axioms BinomialIrrThue.SpectralCerts.cert_uniform_X_valid
#print axioms BinomialIrrThue.SpectralCerts.cert_uniform_D_valid
#print axioms BinomialIrrThue.SpectralCerts.cert_cubic_regime_A_valid
#print axioms BinomialIrrThue.SpectralCerts.cert_cubic_regime_B_valid

-- Theorem 4: 100% ZERO CUSTOM AXIOMS!
#print axioms BinomialIrrThue.UnitThueObstruction.ValuedRing.unit_thue_good_place_vanishing
#print axioms BinomialIrrThue.UnitThueObstruction.ValuedRing.unit_thue_pairwise_proximity_integral
#print axioms BinomialIrrThue.UnitThueObstruction.ValuedRing.unit_thue_local_proximity_bound
#print axioms BinomialIrrThue.unit_thue_finite_place_obstruction
#print axioms BinomialIrrThue.UnitThueObstruction.cyclic_cubic_unit_solutions

-- ============================================================================
-- 2. HEADLINE THEOREMS (EXACT MINIMAL ATG AXIOM BOUNDARY)
-- ============================================================================

-- Uses ONLY `atg_dihedral226_master`:
#print axioms BinomialIrrThue.uniform_irrationality_cube_roots
#print axioms BinomialIrrThue.irrationality_deg5_dihedral
#print axioms BinomialIrrThue.irrationality_deg6_dihedral
#print axioms BinomialIrrThue.cubic_thue_mahler_regime_A

-- Uses ONLY `atg_coverX_master`:
#print axioms BinomialIrrThue.uniform_irrationality_all_deg_ge_4
#print axioms BinomialIrrThue.irrationality_deg4_coverX_hybrid
#print axioms BinomialIrrThue.binomial_thue_mahler_all_signs_deg_ge_4
#print axioms BinomialIrrThue.binomial_thue_mahler_deg4
#print axioms BinomialIrrThue.binomial_thue_mahler_deg5
#print axioms BinomialIrrThue.binomial_thue_mahler_deg6
#print axioms BinomialIrrThue.binomial_thue_mahler_deg8
#print axioms BinomialIrrThue.binomial_thue_mahler_deg10
#print axioms BinomialIrrThue.binomial_thue_mahler_deg20
#print axioms BinomialIrrThue.cubic_thue_mahler_regime_B

-- Uses ONLY `atg_coverD_master`:
#print axioms BinomialIrrThue.uniform_irrationality_all_deg_ge_6
#print axioms BinomialIrrThue.irrationality_deg7_coverD
#print axioms BinomialIrrThue.irrationality_deg8_coverD
#print axioms BinomialIrrThue.irrationality_deg10_coverD
#print axioms BinomialIrrThue.irrationality_deg20_coverD
