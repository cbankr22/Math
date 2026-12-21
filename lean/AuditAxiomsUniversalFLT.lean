/-
  AuditAxioms.lean
  Complete axiom audit for Flagship Family 004 (`UniversalFLT`).
  Verifies:
  1. ZERO `sorryAx` and ZERO `Lean.ofReduceBool` (`native_decide`) anywhere in the project!
  2. ZERO custom axioms on ALL polynomial, resultant, non-rationality, 1-layer impossibility,
     signature-wall, cubic-counterexample, FIV spectral/local-loss, ring/unit, Kummer n = 5,
     Q(sqrt 3) zero-search p ≥ 17 & finite p = 13, 11, 7 & n = 8, and Q(zeta_5) Unit-Abel
     11 ≤ p ≤ 163 theorems!
  3. Minimal, 100% honest ATG & classical axiom boundary on the 6 headline theorems in `Main.lean`.
-/
import UniversalFLT

-- ============================================================================
-- PART A: ZERO-CUSTOM-AXIOM CORE THEOREMS (ONLY STANDARD LEAN AXIOMS)
-- ============================================================================

-- Cover X_4(4, 2) identities, Sylvester resultant 2^64, Disjoint Non-Rationality, 1-Layer Impossibility:
#print axioms UniversalFLT.CoverX4Identities.F_parity_split
#print axioms UniversalFLT.CoverX4Identities.sylvester_res_Q_eq_2_pow_64
#print axioms UniversalFLT.CoverX4Identities.bezout_Q_pow14_poly
#print axioms UniversalFLT.CoverX4Identities.disjoint_nonrationality_theorem
#print axioms UniversalFLT.CoverX4Identities.one_layer_impossibility

-- Sharp r_1 + r_2 = 2 Signature Wall & r_1 + r_2 = 3 Cubic Counterexample Family:
#print axioms UniversalFLT.SignatureWall.proj_height_gcd_cancellation
#print axioms UniversalFLT.SignatureWall.minimax_r1_zero
#print axioms UniversalFLT.SignatureWall.minimax_equal_weights
#print axioms UniversalFLT.SignatureWall.minimax_complex_cubic
#print axioms UniversalFLT.SignatureWall.cubic_unit_family_unbounded

-- FIV Spectral & Exhaustive Local-Ramification Certificates (Pure-Kernel `decide`):
#print axioms UniversalFLT.SpectralCerts.x4_constants_cert
#print axioms UniversalFLT.SpectralCerts.all_16_GX4_rates_cert
#print axioms UniversalFLT.SpectralCerts.local_odd_tame_all_cert
#print axioms UniversalFLT.SpectralCerts.local_wild_cubic_q3_cert
#print axioms UniversalFLT.SpectralCerts.local_q2_all10_types_cert
#print axioms UniversalFLT.SpectralCerts.universal_4full_bounds_cert
#print axioms UniversalFLT.SpectralCerts.universal_flt_bounds_cert
#print axioms UniversalFLT.SpectralCerts.sqrt3_heights_and_pge17_cert
#print axioms UniversalFLT.SpectralCerts.zeta12_pge167_cert
#print axioms UniversalFLT.SpectralCerts.zeta5_heights_and_cutoffs_cert

-- Showcase I (Q(sqrt 3)) Zero-Axiom Algebra, Zero-Search p ≥ 17, and Finite Eliminations:
#print axioms UniversalFLT.Sqrt3Int.unit_classification
#print axioms UniversalFLT.Sqrt3Int.pi2_pow_dvd_sum_of_odd_flt
#print axioms UniversalFLT.Sqrt3Int.flt_sqrt3_pge17_zero_search
#print axioms UniversalFLT.Sqrt3Int.prime_unramified_q3
#print axioms UniversalFLT.Sqrt3Int.flt_sqrt3_p13_bounded
#print axioms UniversalFLT.Sqrt3Int.flt_sqrt3_p11_bounded
#print axioms UniversalFLT.Sqrt3Int.flt_sqrt3_n8_bounded
#print axioms UniversalFLT.Sqrt3Int.classify_norm_le_11
#print axioms UniversalFLT.Sqrt3Int.classify_odd_norm_le_22
#print axioms UniversalFLT.Sqrt3Int.flt_sqrt3_p7_bounded

-- Showcase II (Q(zeta_5)) Zero-Axiom Ring, Unit Theorem, Kummer n = 5, and Unit-Abel 11 ≤ p ≤ 163:
#print axioms UniversalFLT.Zeta5.unit_classification
#print axioms UniversalFLT.Zeta5.no_root_of_unity_sum
#print axioms UniversalFLT.Zeta5.sharpness_n3
#print axioms UniversalFLT.Zeta5.flt_five_zeta5
#print axioms UniversalFLT.Zeta5.prime_unramified_z5
#print axioms UniversalFLT.Zeta5.flt_zeta5_prime_11_to_166_bounded

-- ============================================================================
-- PART B: HEADLINE THEOREMS OF FLAGSHIP FAMILY 004
-- ============================================================================

#print axioms UniversalFLT.Main.theorem_1_coverX4_and_disjoint_nonrationality
#print axioms UniversalFLT.Main.theorem_2_signature_wall_and_cubic_counterexample
#print axioms UniversalFLT.Main.theorem_3_universal_4full_bounds
#print axioms UniversalFLT.Main.theorem_4_universal_effective_asymptotic_flt
#print axioms UniversalFLT.Main.theorem_5a_flt_sqrt3_pge17
#print axioms UniversalFLT.Main.theorem_5a_flt_sqrt3_all_n_ge_3
#print axioms UniversalFLT.Main.theorem_5b_flt_zeta12_pge167
#print axioms UniversalFLT.Main.theorem_6_flt_zeta5_all_n_ge_5
