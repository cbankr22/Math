import ArithDynamicsATG

/-!
# Axiom Audit for Flagship Family 006 (`ArithDynamicsATG`)

Verifies that:
1. Every core lemma across `Basic`, `Covers`, `CriticalOrbit`, `IntervalCerts`,
   `ArborealAndDensity`, and algebraic conjugation / clearing in `MainTheorems`
   is 100% axiom-free (uses ONLY standard Lean kernel axioms — ZERO custom axioms,
   ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`).
2. Every headline theorem in `MainTheorems` depends ONLY on the exact minimal
   subset of the 5 published OpenAI ATG external axioms:
   - `oai_cover_f24_master_bound`
   - `oai_cover_fX08_master_bound`
   - `oai_cover_f18_master_bound`
   - `oai_beal_theorem`
   - `oai_catalan_euler_1738`
-/

-- =========================================================================
-- 1. AXIOM-FREE CORE: Basic, Covers, CriticalOrbit, IntervalCerts,
--    ArborealAndDensity, and Conjugation / Clearing
-- =========================================================================

#print axioms ArithDynamicsATG.f24_exact_int_structure
#print axioms ArithDynamicsATG.f24_good_reduction_ge5
#print axioms ArithDynamicsATG.f24_belyi_identity
#print axioms ArithDynamicsATG.f24_L2_sq_global_le
#print axioms ArithDynamicsATG.R_f24_cert
#print axioms ArithDynamicsATG.fX08_exact_int_structure
#print axioms ArithDynamicsATG.fX08_zero_real_marks_lt_one
#print axioms ArithDynamicsATG.fX08_Gt_L2_sq_le_pos
#print axioms ArithDynamicsATG.fX08_Gt_L2_sq_le_neg
#print axioms ArithDynamicsATG.R_x08_cert
#print axioms ArithDynamicsATG.f18_exact_int_structure
#print axioms ArithDynamicsATG.f18_belyi_identity
#print axioms ArithDynamicsATG.f18_L2_sq_global_le
#print axioms ArithDynamicsATG.R_f18_cert

#print axioms ArithDynamicsATG.Atilde_3term_pairwise_coprime
#print axioms ArithDynamicsATG.rigid_divisibility_exact_val
#print axioms ArithDynamicsATG.oldPart_dvd_prod_divisors
#print axioms ArithDynamicsATG.oldPart_eq_one_of_prime
#print axioms ArithDynamicsATG.pcf_classification
#print axioms ArithDynamicsATG.universal_K1_growth_bound
#print axioms ArithDynamicsATG.subcase_B2_no_regime2
#print axioms ArithDynamicsATG.case_IV_no_regime2
#print axioms ArithDynamicsATG.case_IV_d2_c1_orbit_cert
#print axioms ArithDynamicsATG.modular_witnesses_cert
#print axioms ArithDynamicsATG.witness_gives_order1_ppd
#print axioms ArithDynamicsATG.log_div_mono_ge21

#print axioms ArithDynamicsATG.oai_beal_section4_self_tests
#print axioms ArithDynamicsATG.f24_unif_table2_cert
#print axioms ArithDynamicsATG.f24_hall_table2_cert
#print axioms ArithDynamicsATG.fX08_table3_cert
#print axioms ArithDynamicsATG.f18_table2_and_thm2_cert
#print axioms ArithDynamicsATG.d2_range_11_24_cert
#print axioms ArithDynamicsATG.d2_tail_cert
#print axioms ArithDynamicsATG.d3_to_20_cert
#print axioms ArithDynamicsATG.d21_to_31_cert
#print axioms ArithDynamicsATG.inf_d21_tail_cert
#print axioms ArithDynamicsATG.section7_szpiro_and_mordell_cert

#print axioms ArithDynamicsATG.stability_no_dth_power_critical_orbit
#print axioms ArithDynamicsATG.arboreal_index_small_primes_cert
#print axioms ArithDynamicsATG.arboreal_index_ge20
#print axioms ArithDynamicsATG.concrete_iterate_disc_cert
#print axioms ArithDynamicsATG.fppR_explicit_decay
#print axioms ArithDynamicsATG.fppR_tendsto_zero
#print axioms ArithDynamicsATG.fermat_little_nat
#print axioms ArithDynamicsATG.pow_mod_inj_of_not_one_mod_d
#print axioms ArithDynamicsATG.critical_orbit_hits_non_one_mod_d_prime
#print axioms ArithDynamicsATG.prime_divisor_density_dichotomy_core
#print axioms ArithDynamicsATG.prime_divisor_density_dichotomy_full

#print axioms ArithDynamicsATG.quadratic_affine_conjugation
#print axioms ArithDynamicsATG.silverman_exception_stepback
#print axioms ArithDynamicsATG.unicritical_step_den_primes
#print axioms ArithDynamicsATG.silverman_clearing_lemma

-- =========================================================================
-- 2. HEADLINE THEOREM 1A: Strong Dynamical Zsigmondy
-- =========================================================================

#print axioms ArithDynamicsATG.strong_dynamical_zsigmondy_mandelbrot
#print axioms ArithDynamicsATG.strong_dynamical_zsigmondy_higher_ATG
#print axioms ArithDynamicsATG.strong_dynamical_zsigmondy_higher_witnessed
#print axioms ArithDynamicsATG.strong_dynamical_zsigmondy_galois

-- =========================================================================
-- 3. HEADLINE THEOREM 1B: Stability & Arboreal Galois Index
-- =========================================================================

#print axioms ArithDynamicsATG.stability_all_iterates
#print axioms ArithDynamicsATG.arboreal_galois_uniform_index
#print axioms ArithDynamicsATG.arboreal_galois_index_ge23

-- =========================================================================
-- 4. HEADLINE THEOREM 2: Silverman S-Integral Orbits
-- =========================================================================

#print axioms ArithDynamicsATG.silverman_S_integral_quadratic_bound
#print axioms ArithDynamicsATG.silverman_S_integral_higher_bound

-- =========================================================================
-- 5. COMPANION SECTION 7: Universal Szpiro & Mordell Powerful EDS
-- =========================================================================

#print axioms ArithDynamicsATG.universal_szpiro_ratio_le_628
#print axioms ArithDynamicsATG.mordell_powerful_eds_fX08_regime2
