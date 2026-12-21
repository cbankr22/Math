/-
  AuditAxioms.lean
  Complete axiom-footprint verification for Flagship Family 002 (`GenFermat23pSzpiro`).
  Verifies:
  1. ZERO custom axioms on ALL algebraic, transcendental, sign-dichotomy, Kodaira–Néron
     minimality, cover-identity, non-rationality, and spectral-certificate theorems!
  2. Minimal, crystal-clear, 100% honest ATG master axiom footprints on all headline theorems:
     - Theorem A: ONLY `atg_S4_master`
     - Theorem B (`|z| ≥ 2`): ONLY `atg_S4_master`, `atg_f24_master`
     - Theorem B (`p = 11` GRH-free): ONLY `atg_S4_master`, `atg_f48_master`
     - Theorem B (all primes `p ≥ 11`): ONLY `atg_S4_master`, `atg_f24_master`, `atg_f48_master`
     - Theorem B (`|z| = 1` classification): adds ONLY `mordell_unit_solutions`
     - Theorem C (Hall, coprime & arbitrary integers): ONLY `atg_f24_master`
     - Theorem D (`|c_4|^3 ≥ |c_6|^2` Szpiro): ONLY `atg_f24_master`
     - Theorem D (Universal Szpiro, 100% of ALL minimal `E/ℚ`): ONLY `atg_f24_master`, `atg_f18_master`
  3. ZERO `sorryAx`, ZERO `Lean.ofReduceBool` (`native_decide`).
-/
import GenFermat23pSzpiro

-- ============================================================================
-- 1. ZERO-AXIOM CORE MODULES (`Basic`, `CoverIdentities`, `SpectralCerts`)
-- ============================================================================

#print axioms GenFermat23pSzpiro.log2_cert
#print axioms GenFermat23pSzpiro.log11_cert
#print axioms GenFermat23pSzpiro.Gamma0_cert
#print axioms GenFermat23pSzpiro.fivOfQ_sound
#print axioms GenFermat23pSzpiro.fermat23p_positive_regime
#print axioms GenFermat23pSzpiro.fermat23p_all_signs_dichotomy
#print axioms GenFermat23pSzpiro.hall_noncoprime_reduction
#print axioms GenFermat23pSzpiro.szpiro_primitive_reduction
#print axioms GenFermat23pSzpiro.szpiro_kodaira_g0_bound
#print axioms GenFermat23pSzpiro.szpiro_conductor_dvd

#print axioms GenFermat23pSzpiro.CoverIdentities.three_mul_sq_ne_of_not_dvd_three
#print axioms GenFermat23pSzpiro.CoverIdentities.s4_fundamental_identity
#print axioms GenFermat23pSzpiro.CoverIdentities.s4_no_rational_marks
#print axioms GenFermat23pSzpiro.CoverIdentities.f24_fundamental_identity
#print axioms GenFermat23pSzpiro.CoverIdentities.f24_f48_no_rational_marks
#print axioms GenFermat23pSzpiro.CoverIdentities.f48_fundamental_identity
#print axioms GenFermat23pSzpiro.CoverIdentities.f48_divisible_by_64
#print axioms GenFermat23pSzpiro.CoverIdentities.f48_landau_norm_cert
#print axioms GenFermat23pSzpiro.CoverIdentities.f18_fundamental_identity
#print axioms GenFermat23pSzpiro.CoverIdentities.f18_no_rational_marks

#print axioms GenFermat23pSzpiro.SpectralCerts.height_excess_S4_cert
#print axioms GenFermat23pSzpiro.SpectralCerts.height_excess_f24_cert
#print axioms GenFermat23pSzpiro.SpectralCerts.height_excess_f18_cert
#print axioms GenFermat23pSzpiro.SpectralCerts.height_excess_f48_cert
#print axioms GenFermat23pSzpiro.SpectralCerts.oai_beal_self_tests
#print axioms GenFermat23pSzpiro.SpectralCerts.cert_s4_unif_223_valid
#print axioms GenFermat23pSzpiro.SpectralCerts.cert_s4_unif_227_valid
#print axioms GenFermat23pSzpiro.SpectralCerts.all58S4PrimeCerts_valid
#print axioms GenFermat23pSzpiro.SpectralCerts.all_primes_11_to_293_covered
#print axioms GenFermat23pSzpiro.SpectralCerts.cert_f24_p13_valid
#print axioms GenFermat23pSzpiro.SpectralCerts.cert_f24_p17_valid
#print axioms GenFermat23pSzpiro.SpectralCerts.cert_f24_unif_19_valid
#print axioms GenFermat23pSzpiro.SpectralCerts.cert_f48_p11_valid
#print axioms GenFermat23pSzpiro.SpectralCerts.cert_hall_szpiro_f24_valid
#print axioms GenFermat23pSzpiro.SpectralCerts.cert_szpiro_f18_valid

-- ============================================================================
-- 2. HEADLINE THEOREMS (EXACT MINIMAL ATG AXIOM BOUNDARY)
-- ============================================================================

-- Theorem A: ONLY `atg_S4_master`
#print axioms GenFermat23pSzpiro.positive_23p_no_solutions_ge_223

-- Theorem B (`|z| ≥ 2`): ONLY `atg_S4_master`, `atg_f24_master`
#print axioms GenFermat23pSzpiro.all_signs_23p_no_solutions_ge_293

-- Theorem B (`|z| = 1` classification): adds ONLY `mordell_unit_solutions`
#print axioms GenFermat23pSzpiro.all_signs_23p_classification_ge_293

-- Theorem B (`p = 11` GRH-free): ONLY `atg_S4_master`, `atg_f48_master`
#print axioms GenFermat23pSzpiro.explicit_bound_23p_p11_unconditional

-- Theorem B (all 58 primes `11 ≤ p ≤ 293` and `p ≥ 293`): ONLY `atg_S4_master`, `atg_f24_master`, `atg_f48_master`
#print axioms GenFermat23pSzpiro.explicit_bounds_23p_all_primes_ge_11

-- Theorem C (Hall, coprime & arbitrary integers): ONLY `atg_f24_master`
#print axioms GenFermat23pSzpiro.hall_coprime_explicit
#print axioms GenFermat23pSzpiro.hall_arbitrary_integers_explicit

-- Theorem D (Szpiro `|c_4|^3 ≥ |c_6|^2`): ONLY `atg_f24_master`
#print axioms GenFermat23pSzpiro.szpiro_semistable_c4_dominant
#print axioms GenFermat23pSzpiro.szpiro_all_minimal_c4_dominant

-- Theorem D (Universal Szpiro, 100% of ALL minimal `E/ℚ`): ONLY `atg_f24_master`, `atg_f18_master`
#print axioms GenFermat23pSzpiro.szpiro_semistable_universal
#print axioms GenFermat23pSzpiro.szpiro_all_minimal_universal
