/-
  AuditAxiomsDiophComb.lean
  Independent axiom audit for Flagship Family 007 (`DiophantineCombATG`).

  Expected audit results:
    - ALL core lemmas (`Basic`, `AlgebraicGap`, `IntervalCerts`, `LocalAccounting`)
      depend on ZERO custom axioms (at most standard Lean 4 kernel axioms `propext`, `Quot.sound`
      and/or empty axiom set for pure `decide` / constructive proofs).
    - Theorem 1 (`no_bipartite_kth_quad`, `no_kth_power_dioph_quadruple`),
      Theorem 2 (`no_bipartite_kth_quint`, `no_kth_power_dioph_quintuple`),
      and Theorem 3 `k ≥ 12` (`kfull_dioph_extension_bound_ge12`, `master_coverD_kfull_bound`)
      depend ONLY on published ATG Axiom 1: `DiophantineCombATG.oai_cover_D_master_bound`.
    - Theorem 3 (`kfull_dioph_extension_bound`, `kfull_dioph_extension_poly_bound`)
      depends ONLY on the 2 published ATG axioms:
      `DiophantineCombATG.oai_cover_D_master_bound` and `DiophantineCombATG.oai_cover_X_master_bound`.
    - Theorem 3 `k = 4` (`coverX_kfull_ext4_bound`) and ALL parts of Theorem 4
      (`four_full_gap_log_bound`, `four_full_gap_power_bound`, `four_full_gap_upper_C4star`,
       `four_full_ostmann_max_bound`, `four_full_ostmann_indecomposable`,
       `four_full_finite_hilbert_cube_bounds`, `four_full_no_infinite_hilbert_cube`)
      depend ONLY on published ATG Axiom 2: `DiophantineCombATG.oai_cover_X_master_bound`.
    - ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO real-analysis axioms!
-/
import DiophantineCombATG

open DiophantineCombATG

-- Zero-axiom core modules (`Basic`, `AlgebraicGap`, `IntervalCerts`, `LocalAccounting`):
#print axioms DiophantineCombATG.log2_cert
#print axioms DiophantineCombATG.log3_cert
#print axioms DiophantineCombATG.log5_cert
#print axioms DiophantineCombATG.log7_cert
#print axioms DiophantineCombATG.pi_cert
#print axioms DiophantineCombATG.gamma_cert
#print axioms DiophantineCombATG.gamma0_cert
#print axioms DiophantineCombATG.RealLogField.log_eq_sum_padicVal
#print axioms DiophantineCombATG.pow_eq_add_mul_geomSumNat
#print axioms DiophantineCombATG.bernoulli_homog_nat
#print axioms DiophantineCombATG.powR_sub_powR_eq_mul_geomSumR
#print axioms DiophantineCombATG.bernoulli_R
#print axioms DiophantineCombATG.quadruple_gap_mul_bound
#print axioms DiophantineCombATG.quadruple_gap_bound
#print axioms DiophantineCombATG.quadruple_gap_log_bound
#print axioms DiophantineCombATG.quintuple_gap_bound
#print axioms DiophantineCombATG.quintuple_gap_log_bound
#print axioms DiophantineCombATG.IntervalCerts.archimedean_and_benchmark_certs
#print axioms DiophantineCombATG.IntervalCerts.cfgD_quad12_valid
#print axioms DiophantineCombATG.IntervalCerts.cfgD_quint6_valid
#print axioms DiophantineCombATG.IntervalCerts.cfgD_ext5_valid
#print axioms DiophantineCombATG.IntervalCerts.cfgX_sharp_valid
#print axioms DiophantineCombATG.IntervalCerts.coverD_master_certs
#print axioms DiophantineCombATG.IntervalCerts.coverD_table1_certs
#print axioms DiophantineCombATG.IntervalCerts.coverX_master_certs
#print axioms DiophantineCombATG.IntervalCerts.coverX_oai_profile_crosscheck
#print axioms DiophantineCombATG.localGainD_p2_ge_good
#print axioms DiophantineCombATG.localGainD_p3_ge_good
#print axioms DiophantineCombATG.coverD_lambda_bound
#print axioms DiophantineCombATG.localGainX_p2_ge_good
#print axioms DiophantineCombATG.localGainX_p3_ge_good
#print axioms DiophantineCombATG.coverX_ext_lambda_bound
#print axioms DiophantineCombATG.coverX_4full_lambda_bound

-- Main exported theorems (Theorems 1, 2, 3, 4):
#print axioms DiophantineCombATG.master_coverD_kfull_bound
#print axioms DiophantineCombATG.no_bipartite_kth_quad
#print axioms DiophantineCombATG.no_kth_power_dioph_quadruple
#print axioms DiophantineCombATG.no_bipartite_kth_quint
#print axioms DiophantineCombATG.no_kth_power_dioph_quintuple
#print axioms DiophantineCombATG.coverX_kfull_ext4_bound
#print axioms DiophantineCombATG.kfull_dioph_extension_bound
#print axioms DiophantineCombATG.kfull_dioph_extension_poly_bound
#print axioms DiophantineCombATG.kfull_dioph_extension_bound_ge12
#print axioms DiophantineCombATG.four_full_gap_log_bound
#print axioms DiophantineCombATG.four_full_gap_power_bound
#print axioms DiophantineCombATG.four_full_gap_upper_C4star
#print axioms DiophantineCombATG.four_full_ostmann_max_bound
#print axioms DiophantineCombATG.four_full_ostmann_indecomposable
#print axioms DiophantineCombATG.four_full_finite_hilbert_cube_bounds
#print axioms DiophantineCombATG.four_full_no_infinite_hilbert_cube
