/-
  AuditAxiomsQuantumGate.lean
  Independent axiom audit for Flagship Family 005 (`QuantumGateATG`).

  Expected audit results:
    - ALL core lemmas (`Basic`, `CoverFX08`, `IntervalCerts`, `LocalAndUnitarity`)
      depend on ZERO custom axioms (at most standard Lean 4 kernel axioms `propext`, `Quot.sound`
      and/or empty axiom set for pure `decide` / constructive proofs).
    - ALL FIVE Flagship Theorems (and ALL sub-theorems in `MainTheorems`) depend on
      LITERALLY ONE SINGLE published ATG axiom:
        `QuantumGateATG.oai_fX08_master_spectral_bound`
      (strictly grounded in Part I of `OAI-Height`: `thm:E`, `lem:E1pivots`, `lem:E1layers`,
      `thm:W-stability`, plus `OAI-Beal` `lem:Fcoefficient` — zero `sec:V`, zero `cor:V-CM`,
      zero `L ≥ 3` jets), plus at most standard Lean 4 kernel axioms (`propext`, `Quot.sound`).
    - ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO real-analysis axioms!
-/
import QuantumGateATG

open QuantumGateATG

-- ============================================================================
-- 1. Zero-axiom core modules (`Basic`, `CoverFX08`, `IntervalCerts`, `LocalAndUnitarity`):
-- ============================================================================

-- `Basic.lean`:
#print axioms QuantumGateATG.log2_cert
#print axioms QuantumGateATG.log3_cert
#print axioms QuantumGateATG.log5_cert
#print axioms QuantumGateATG.log7_cert
#print axioms QuantumGateATG.pi_cert
#print axioms QuantumGateATG.gamma_cert
#print axioms QuantumGateATG.gamma0_cert
#print axioms QuantumGateATG.RealLogField.log_eq_sum_padicVal
#print axioms QuantumGateATG.RealLogField.log_radGt3
#print axioms QuantumGateATG.RealLogField.log_rad3Star

-- `CoverFX08.lean`:
#print axioms QuantumGateATG.fX08_exact_int_structure
#print axioms QuantumGateATG.fX08_good_reduction_ge5
#print axioms QuantumGateATG.fX08_belyi_identity
#print axioms QuantumGateATG.fX08_neg_symm
#print axioms QuantumGateATG.fX08_inv_symm
#print axioms QuantumGateATG.fX08_ge_one_real
#print axioms QuantumGateATG.zero_real_marks_no_root
#print axioms QuantumGateATG.zero_real_marks_unitary
#print axioms QuantumGateATG.Gt_L2_sq_eq
#print axioms QuantumGateATG.Gt_L2_sq_le_unitary
#print axioms QuantumGateATG.Gt_L2_sq_le_neg
#print axioms QuantumGateATG.landau_convexity_unitary_bound
#print axioms QuantumGateATG.landau_convexity_all_signs_bound
#print axioms QuantumGateATG.nine_not_mem_admissibleERel
#print axioms QuantumGateATG.relDiff_q2_le_31_8
#print axioms QuantumGateATG.relDiff_q3_le_23_12
#print axioms QuantumGateATG.relDiff_attained_extremals
#print axioms QuantumGateATG.sigWallPoly_sign_changes

-- `IntervalCerts.lean`:
#print axioms QuantumGateATG.IntervalCerts.profile_B_4term_and_subdivision_cert
#print axioms QuantumGateATG.IntervalCerts.cfgA_valid
#print axioms QuantumGateATG.IntervalCerts.cfgB_valid
#print axioms QuantumGateATG.IntervalCerts.profile_A_B_master_certs
#print axioms QuantumGateATG.IntervalCerts.unifB_10_valid
#print axioms QuantumGateATG.IntervalCerts.unifA_11_valid
#print axioms QuantumGateATG.IntervalCerts.theorem2_lps_certs
#print axioms QuantumGateATG.IntervalCerts.theorem2_uniform_table_certs
#print axioms QuantumGateATG.IntervalCerts.theorem3_cliffordT_certs
#print axioms QuantumGateATG.IntervalCerts.theorem4_ps_and_deg_d_certs
#print axioms QuantumGateATG.IntervalCerts.theorem4_pu3_and_cubic_qutrit_certs
#print axioms QuantumGateATG.IntervalCerts.theorem5_synthesis_certs

-- `LocalAndUnitarity.lean`:
#print axioms QuantumGateATG.good_prime_active_penalty_law_R
#print axioms QuantumGateATG.good_prime_active_penalty_localGain
#print axioms QuantumGateATG.good_prime_inactive_loss
#print axioms QuantumGateATG.odd_gcd_tame_absorption
#print axioms QuantumGateATG.active_q2_penalty_eq
#print axioms QuantumGateATG.active_q3_penalty_eq
#print axioms QuantumGateATG.univ_q2_penalty_Q
#print axioms QuantumGateATG.univ_q3_penalty_unram
#print axioms QuantumGateATG.univ_q2_penalty_Qsqrt2_halfint
#print axioms QuantumGateATG.cubic_qutrit_m3_boundary
#print axioms QuantumGateATG.uniform_n0_active_gain_eq
#print axioms QuantumGateATG.unitarity_delta_inf_zero
#print axioms QuantumGateATG.unitarity_norm_to_distance
#print axioms QuantumGateATG.pu2_metric_equivalence
#print axioms QuantumGateATG.chebyshev_triple_angle_ge_two
#print axioms QuantumGateATG.su3_to_pu3_two_fifths
#print axioms QuantumGateATG.alpha_T_norm_exact
#print axioms QuantumGateATG.quat_nrd_mul_int
#print axioms QuantumGateATG.unitary_trace_to_op_ineq
#print axioms QuantumGateATG.mqubit_trace_op_ineq
#print axioms QuantumGateATG.pu3_trace_op_ineq
#print axioms QuantumGateATG.cubic_qutrit_trace_op_ineq
#print axioms QuantumGateATG.cliffordT_z8_galois_unitarity_cert
#print axioms QuantumGateATG.qutrit_z9_galois_unitarity_cert

-- ============================================================================
-- 2. All Five Flagship Theorems (`MainTheorems.lean`) — SINGLE ATG AXIOM ONLY:
-- ============================================================================

-- Theorem 1 (Unitarity Annihilates the `r_1 + r_2 = 2` Signature Wall):
#print axioms QuantumGateATG.theorem1_unitarity_core
#print axioms QuantumGateATG.unitarity_annihilates_signature_wall

-- Theorem 2 (LPS, Clifford+V, Uniform-in-p, Multi-Prime S-Units, BG Lift):
#print axioms QuantumGateATG.lps_sharp_asymptotic_separation
#print axioms QuantumGateATG.clifford_V_p5_all_n
#print axioms QuantumGateATG.lps_all_signs_separation
#print axioms QuantumGateATG.lps_uniform_in_p_master
#print axioms QuantumGateATG.lps_uniform_in_p_ge10
#print axioms QuantumGateATG.lps_uniform_in_p_ge11
#print axioms QuantumGateATG.lps_uniform_in_p_ge15
#print axioms QuantumGateATG.lps_uniform_in_p_ge25
#print axioms QuantumGateATG.lps_uniform_in_p_ge50
#print axioms QuantumGateATG.multiprime_S_unit_separation
#print axioms QuantumGateATG.bg_flattening_from_separation
#print axioms QuantumGateATG.bourgain_gamburd_flattening_lift_lps

-- Theorem 3 (Clifford+T in `O_{2O}`, BG Lift, `m`-Qubit Clifford+T+CNOT):
#print axioms QuantumGateATG.single_qubit_clifford_T_separation
#print axioms QuantumGateATG.bourgain_gamburd_flattening_lift_clifford_T
#print axioms QuantumGateATG.m_qubit_clifford_T_cnot_separation

-- Theorem 4 (All 5 PS Super-Golden Gates, Universal Degree-`d`, `PU(3)`, Cubic Qutrit):
#print axioms QuantumGateATG.hurwitz_A4_p3
#print axioms QuantumGateATG.eisenstein_D3_p2
#print axioms QuantumGateATG.octahedral_S4_q2
#print axioms QuantumGateATG.dihedral_D6_q2
#print axioms QuantumGateATG.icosahedral_I2_q2
#print axioms QuantumGateATG.universal_degree_d_quaternion_gates
#print axioms QuantumGateATG.evra_parzanchevski_PU3_separation
#print axioms QuantumGateATG.cubic_m_qutrit_clifford_T_csum_separation

-- Theorem 5 (Target-Gate Cross-Compilation Depth Lower Bounds):
#print axioms QuantumGateATG.target_gate_depth_lower_bound_lps
#print axioms QuantumGateATG.target_gate_Tcount_lower_bound_clifford_T
