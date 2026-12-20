import GaussianFLT

-- ============================================================================
-- 1. TOP-LEVEL END-TO-END THEOREMS (Theorems 1, 2, 3 — single unified ATG axiom)
-- ============================================================================
#print axioms GaussianFLT.flt_gaussian_all_ge3
#print axioms GaussianFLT.flt_gaussian_field_all_ge3
#print axioms GaussianFLT.flt_sqrt_neg2_all_ge4
#print axioms GaussianFLT.flt_sqrt_neg2_field_all_ge4
#print axioms GaussianFLT.flt_heegner7_all_ge5
#print axioms GaussianFLT.flt_heegner7_field_all_ge5

-- High-exponent Abel+ATG zero-search theorems (single unified ATG axiom)
#print axioms GaussianFLT.flt_gaussian_odd_ge11
#print axioms GaussianFLT.flt_sqrt_neg2_odd_ge11
#print axioms GaussianFLT.flt_heegner7_odd_ge13

-- ============================================================================
-- 2. ZERO-CUSTOM-AXIOM KERNEL PROOFS (strictly [propext, Classical.choice, Quot.sound])
-- ============================================================================
-- Classical & new low-exponent descents:
#print axioms GaussianFLT.flt_three_gaussian
#print axioms GaussianFLT.GaussInt.flt_four_gaussian
#print axioms GaussianFLT.flt_sqrt_neg2_four
#print axioms GaussianFLT.curve_X3_add_432_no_rat
#print axioms GaussianFLT.euler_third_int

-- Theorem 1 bounded eliminations (Z[i]):
#print axioms GaussianFLT.GaussInt.flt_five_gaussian_bounded
#print axioms GaussianFLT.GaussInt.flt_seven_gaussian_bounded

-- Theorem 2 bounded eliminations (Z[sqrt(-2)]):
#print axioms GaussianFLT.SqrtNeg2.flt_five_bounded
#print axioms GaussianFLT.SqrtNeg2.flt_six_bounded
#print axioms GaussianFLT.SqrtNeg2.flt_seven_bounded
#print axioms GaussianFLT.SqrtNeg2.flt_nine_bounded

-- Theorem 3 bounded eliminations (O_{Q(sqrt(-7))}):
#print axioms GaussianFLT.Heegner7.flt_five_bounded
#print axioms GaussianFLT.Heegner7.flt_six_bounded
#print axioms GaussianFLT.Heegner7.flt_seven_bounded
#print axioms GaussianFLT.Heegner7.flt_eight_bounded
#print axioms GaussianFLT.Heegner7.flt_nine_bounded
#print axioms GaussianFLT.Heegner7.flt_eleven_bounded

-- Cover X non-rationality & certified rational bounds:
#print axioms GaussianFLT.CoverX.coverX_mark_nonrational_imag_quad
#print axioms GaussianFLT.CoverX.prop_rates_table_cert
#print axioms GaussianFLT.CoverX.zi_pge11_beats_abel
#print axioms GaussianFLT.CoverX.z2_pge11_beats_abel
#print axioms GaussianFLT.CoverX.z7_pge13_beats_abel
#print axioms GaussianFLT.CoverX.H_zi_bounds_cert
#print axioms GaussianFLT.CoverX.H_z2_bounds_cert
#print axioms GaussianFLT.CoverX.H_z7_bounds_cert
#print axioms GaussianFLT.CoverX.H_unif_bounds_cert

-- Pure-kernel `decide` verification checks & `rfl` sharpness witnesses:
#print axioms GaussianFLT.GaussInt.zi_p5_case1_check
#print axioms GaussianFLT.GaussInt.zi_p5_case2_check
#print axioms GaussianFLT.GaussInt.zi_p7_abel_check
#print axioms GaussianFLT.SqrtNeg2.z2_p7_abel_check
#print axioms GaussianFLT.SqrtNeg2.z2_p5_abel_check
#print axioms GaussianFLT.SqrtNeg2.z2_n9_abel_check
#print axioms GaussianFLT.SqrtNeg2.z2_n6_check
#print axioms GaussianFLT.Heegner7.h7_p11_abel_check
#print axioms GaussianFLT.Heegner7.h7_p7_abel_check
#print axioms GaussianFLT.Heegner7.h7_p5_abel_check
#print axioms GaussianFLT.Heegner7.h7_n9_abel_check
#print axioms GaussianFLT.Heegner7.h7_n8_check
#print axioms GaussianFLT.Heegner7.h7_n6_check
#print axioms GaussianFLT.GaussInt.sharpness_counterexample_334
#print axioms GaussianFLT.SqrtNeg2.sharpness_cube_solution
#print axioms GaussianFLT.SqrtNeg2.sharpness_beal_447
#print axioms GaussianFLT.Heegner7.sharpness_fourth_solution
