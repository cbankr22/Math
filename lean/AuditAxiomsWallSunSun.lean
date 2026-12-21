/-
  AuditAxiomsWallSunSun.lean
  Independent axiom audit for Family 008 (`WallSunSunATG`).

  Expected audit results:
    - ALL core lemmas (`Basic`, `LucasArithmetic`, `RankAndLTE`, `IntervalCerts`, `Counting`)
      depend on ZERO custom axioms (at most standard Lean 4 kernel axioms `propext`, `Quot.sound`
      and/or empty axiom set for pure `decide` / constructive proofs).
    - Theorems 1, 2, 3B (`non_wall_sun_sun_lower_bound_exact`, `non_wall_sun_sun_lower_bound`,
      `non_wall_sun_sun_lower_bound_clean`, `non_lucas_wieferich_universal`,
      `non_lucas_wieferich_universal_num`, `graves_murty_lucas_ap`,
      `graves_murty_fibonacci_5pow`) depend ONLY on the single published ATG axiom
      `WallSunSunATG.oai_emw_thm_A_progression_bstar` (plus standard Lean 4 `propext`, `Quot.sound`).
    - Theorem 3A (`graves_murty_base_a_ap`) depends ONLY on the single published ATG axiom
      `WallSunSunATG.oai_emw_cor_A_wieferich` (plus standard Lean 4 `propext`, `Quot.sound`).
    - ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO real-analysis axioms!
-/
import WallSunSunATG

open WallSunSunATG

-- Core zero-axiom arithmetic, LTE, interval-certificate, and counting lemmas:
#print axioms WallSunSunATG.lucas_fundamental_id
#print axioms WallSunSunATG.lucasU_four_mul
#print axioms WallSunSunATG.lucasV_not_dvd_four
#print axioms WallSunSunATG.lucasN_coprime_D
#print axioms WallSunSunATG.lucasN_coprime_two_delta
#print axioms WallSunSunATG.lucasDelta_non_square
#print axioms WallSunSunATG.fib_five_dvd_cube
#print axioms WallSunSunATG.fib_unitaryPart_eq_one_of_five_dvd
#print axioms WallSunSunATG.lucasU_dvd_p_sub_legendre
#print axioms WallSunSunATG.non_lucas_wieferich_of_exact_dvd_V2k
#print axioms WallSunSunATG.non_wieferich_of_exact_dvd
#print axioms WallSunSunATG.IntervalCerts.wall_sun_sun_fiv_master_certs
#print axioms WallSunSunATG.IntervalCerts.cor_A_wieferich_fiv_cert
#print axioms WallSunSunATG.IntervalCerts.lifted_Q_master_certs
#print axioms WallSunSunATG.IntervalCerts.AStar_div_YStar_eq
#print axioms WallSunSunATG.IntervalCerts.RStar_div_two_YStar_eq
#print axioms WallSunSunATG.IntervalCerts.phiR_inv4_lt_log_phiR
#print axioms WallSunSunATG.lucas_primitive_sieve_log
#print axioms WallSunSunATG.lucas_counting_upper_bound
#print axioms WallSunSunATG.base_a_counting_upper_bound

-- Main exported theorems (Theorems 1, 2, 3A, 3B):
#print axioms WallSunSunATG.non_wall_sun_sun_lower_bound_exact
#print axioms WallSunSunATG.non_wall_sun_sun_lower_bound
#print axioms WallSunSunATG.non_wall_sun_sun_lower_bound_clean
#print axioms WallSunSunATG.non_lucas_wieferich_universal
#print axioms WallSunSunATG.non_lucas_wieferich_universal_num
#print axioms WallSunSunATG.graves_murty_lucas_ap
#print axioms WallSunSunATG.graves_murty_fibonacci_5pow
#print axioms WallSunSunATG.graves_murty_base_a_ap
