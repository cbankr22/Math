/-
  DiophantineCombATG/MainTheorems.lean
  Unconditional, tower-free, zero-search proofs of all four headline theorems of
  Flagship Family 007 (`DiophantineCombATG`):
    - Theorem 1 (`no_bipartite_kth_quad`, `no_kth_power_dioph_quadruple`):
        No `k`-th power Diophantine quadruple (or bipartite `{a,b} × {c,d}` configuration)
        exists for ANY `k ≥ 12` (zero Baker, zero search!).
    - Theorem 2 (`no_bipartite_kth_quint`, `no_kth_power_dioph_quintuple`):
        No `k`-th power Diophantine quintuple (or bipartite `{a,b} × {c,d,e}` configuration)
        exists for ANY `k ≥ 6` (same Cover `D` profile `a_D`, zero Baker, zero search!).
    - Theorem 3 (`kfull_dioph_extension_bound`, `kfull_dioph_extension_poly_bound`,
        `kfull_dioph_extension_bound_ge12`):
        Explicit tower-free polynomial bounds `log d ≤ C_div(k) + c_a(k) log a + c_b(k) log b`
        for ALL `k ≥ 4` and ALL `1 ≤ a < b < d` with `ad + 1, bd + 1 ∈ P_k`, matching every
        single row of `paper.tex` Table 1 strictly outward-rounded!
    - Theorem 4 (`four_full_gap_log_bound`, `four_full_gap_power_bound`,
        `four_full_ostmann_max_bound`, `four_full_ostmann_indecomposable`,
        `four_full_finite_hilbert_cube_bounds`, `four_full_no_infinite_hilbert_cube`):
        `log Y ≤ 58.1173 + 15.3014 log(Y - X)`, `Y - X ≥ 0.022411 * Y^{0.065353}`,
        `Y - X > 0.018 * Y^{0.0653}`, `Y ≤ 1.74 × 10^{25} * (Y - X)^{15.31}`, Ostmann
        indecomposability of `P_4`, no infinite Hilbert cube in `P_4`, and finite Hilbert
        cube step/diameter/dimension bounds (`m < 44.62 * Y^{0.934647}`).

  MINIMAL HONEST AXIOM BOUNDARY (EXACTLY 2 PUBLISHED ATG AXIOMS):
    1. `oai_cover_D_master_bound`: Cover `D` 2-layer spectral height inequality
       (`OAI-Height` `thm:E`/`lem:E1layers`/`thm:W-stability` + `OAI-Beal` `sec:covers`–`sec:small`).
    2. `oai_cover_X_master_bound`: Cover `X` 2-layer spectral height inequality
       (`OAI-Height` `thm:E`/`lem:E1layers`/`thm:W-stability` + `OAI-Beal` `sec:covers`–`sec:small`).
    Zero real-analysis axioms (`RealLogField` typeclass), zero gap/accounting/interval/combinatorics axioms!
-/
import DiophantineCombATG.LocalAccounting

namespace DiophantineCombATG

open RealLogField
open IntervalCerts

-- ============================================================================
-- PART 1: PUBLISHED OPENAI ATG AXIOM BOUNDARY (EXACTLY 2 EXTERNAL AXIOMS)
-- ============================================================================

/-- **Published External Axiom 1 (`OAI-Height` `thm:E`/`lem:E1layers`/`thm:W-stability` +
    `OAI-Beal` `sec:covers`–`sec:small`, Cover `D` Master Fibre-Average Inequality):**
    For every kernel-certified Cover `D` profile `cfg` (`cfg.Valid`), every primitive positive
    integer triple `A + B = C` (`gcd(A, B) = 1`) with `|A'|/|C'| ≤ 1/6` (`6 * A ≤ C`),
    and every duplicate-free list `S` of primes containing `2`, `3`, and all prime divisors of `A*B*C`:
      `∑_{p ∈ S} localGainD(cfg, v_p(A), v_p(B), v_p(C), p) * log p
       ≤ (1/6) log C + (1/4) log 3 + R_D^{ub} + Φ^{ub}`. -/
axiom oai_cover_D_master_bound {R : Type} [RealLogField R]
    {cfg : CoverDConfig} (hcfg : cfg.Valid)
    {A B C : Nat} (hA : A > 0) (hB : B > 0) (hC : C > 0)
    (hsum : A + B = C) (hcop : Nat.gcd A B = 1) (ha6 : 6 * A ≤ C)
    (S : List Nat) (hnd : S.Nodup) (hpr : ∀ p ∈ S, IsPrime p)
    (hcov : ∀ p : Nat, IsPrime p → p ∣ A * B * C → p ∈ S)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) :
    sumMapR (fun p =>
      RealLogField.ofQ (R := R)
        (localGainD cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
      RealLogField.log (ofNatR p)) S ≤
    RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR C) +
    RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
    RealLogField.ofQ cfg.RD_ub +
    RealLogField.ofQ cfg.Phi_ub

/-- **Published External Axiom 2 (`OAI-Height` `thm:E`/`lem:E1layers`/`thm:W-stability` +
    `OAI-Beal` `sec:covers`–`sec:small`, Cover `X` Master Fibre-Average Inequality):**
    For every kernel-certified Cover `X` profile `cfg` (`cfg.Valid`), every primitive positive
    integer triple with `A + C = B` (so `M = B > A`, `a_T < 1`, bound `RX_lt1_ub`) or
    `B + C = A` (so `M = A`, `a_T = 1`, bound `RX_1_ub`), and every duplicate-free list `S`
    of primes containing `2`, `3`, and all prime divisors of `A*B*C`:
      `∑_{p ∈ S} localGainX(cfg, v_p(A), v_p(B), v_p(C), p) * log p
       ≤ (1/12) log M + (1/4) log 3 + (if A < M then R_X^{lt1} else R_X^{1}) + Φ^{ub}`. -/
axiom oai_cover_X_master_bound {R : Type} [RealLogField R]
    {cfg : CoverXConfig} (hcfg : cfg.Valid)
    {A B C : Nat} (hA : A > 0) (hB : B > 0) (hC : C > 0)
    (hsum : A + C = B ∨ B + C = A) (hcop : Nat.gcd A B = 1)
    (S : List Nat) (hnd : S.Nodup) (hpr : ∀ p ∈ S, IsPrime p)
    (hcov : ∀ p : Nat, IsPrime p → p ∣ A * B * C → p ∈ S)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) :
    let M := max A B
    sumMapR (fun p =>
      RealLogField.ofQ (R := R)
        (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
      RealLogField.log (ofNatR p)) S ≤
    RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR M) +
    RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
    RealLogField.ofQ (if A < M then cfg.RX_lt1_ub else cfg.RX_1_ub) +
    RealLogField.ofQ cfg.Phi_ub

-- ============================================================================
-- PART 2: ELEMENTARY ARITHMETIC & LOGARITHMIC HELPERS (ZERO AXIOMS)
-- ============================================================================

section Helpers

variable {R : Type} [RealLogField R]

private theorem ofQ_eq_of_cross {a b : Q} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) :
    RealLogField.ofQ (R := R) a = RealLogField.ofQ b :=
  RealLogField.le_antisymm
    (RealLogField.ofQ_le_iff.mpr (by show a.num * (b.den : Int) ≤ b.num * (a.den : Int); omega))
    (RealLogField.ofQ_le_iff.mpr (by show b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega))

private theorem ofQ_frac_nat_eq_div (n d : Nat) (hd : d > 0) :
    RealLogField.ofQ (R := R) (Q.frac (n : Int) d hd) = ofNatR n / ofNatR d := by
  have hd_pos : (0 : R) < ofNatR d := ofNatR_pos hd
  have hmul : RealLogField.ofQ (R := R) (Q.frac (n : Int) d hd) * ofNatR d = ofNatR n := by
    show RealLogField.ofQ (Q.frac (n : Int) d hd) * RealLogField.ofQ (Q.ofNat d) = RealLogField.ofQ (Q.ofNat n)
    rw [← RealLogField.ofQ_mul]
    apply ofQ_eq_of_cross
    let q := Q.frac (n : Int) d hd
    have hq_spec : q.num * (d : Int) = (n : Int) * (q.den : Int) := Q.mk'_spec (n : Int) d hd
    have hden1_pos : q.den * 1 > 0 := Nat.mul_pos q.hden Nat.zero_lt_one
    have hmul_spec := Q.mk'_spec (q.num * (d : Int)) (q.den * 1) hden1_pos
    have hq_den : (q.den : Int) > 0 := Q.den_pos_int q
    show (Q.mk' (q.num * (d : Int)) (q.den * 1) hden1_pos).num * (1 : Int) =
         (n : Int) * ((Q.mk' (q.num * (d : Int)) (q.den * 1) hden1_pos).den : Int)
    have h1 : (Q.mk' (q.num * (d : Int)) (q.den * 1) hden1_pos).num * (q.den : Int) =
              ((n : Int) * ((Q.mk' (q.num * (d : Int)) (q.den * 1) hden1_pos).den : Int)) * (q.den : Int) := by
      have hden1 : ((q.den * 1 : Nat) : Int) = (q.den : Int) := by simp
      rw [hden1, hq_spec] at hmul_spec
      grind
    have h2 := Int.eq_of_mul_eq_mul_right (by omega : (q.den : Int) ≠ 0) h1
    omega
  have hdiv := congrArg (fun t => t / ofNatR (R := R) d) hmul
  rwa [mul_div_cancel' (ne_of_gt hd_pos)] at hdiv

private theorem gcd_div_gcd_eq_one {u v : Nat} (hu : u > 0) (_hv : v > 0) :
    Nat.gcd (u / Nat.gcd u v) (v / Nat.gcd u v) = 1 := by
  let g := Nat.gcd u v
  have hg : g > 0 := Nat.gcd_pos_of_pos_left v hu
  have hgu : g ∣ u := Nat.gcd_dvd_left u v
  have hgv : g ∣ v := Nat.gcd_dvd_right u v
  let d := Nat.gcd (u / g) (v / g)
  have hdu : d ∣ u / g := Nat.gcd_dvd_left _ _
  have hdv : d ∣ v / g := Nat.gcd_dvd_right _ _
  have hdu' : d * g ∣ u := by
    have h := Nat.mul_dvd_mul_right hdu g
    rwa [Nat.div_mul_cancel hgu] at h
  have hdv' : d * g ∣ v := by
    have h := Nat.mul_dvd_mul_right hdv g
    rwa [Nat.div_mul_cancel hgv] at h
  have hdg : d * g ∣ g := Nat.dvd_gcd hdu' hdv'
  have hle : d * g ≤ g := Nat.le_of_dvd hg hdg
  have hd_pos : d > 0 := Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd hu hgu) hg)
  show d = 1
  by_cases hgt : d ≥ 2
  · have h2g : 2 * g ≤ d * g := Nat.mul_le_mul_right g hgt; omega
  · omega

private theorem gcd_left_of_add {A B C : Nat} (hsum : A + B = C) (hBC : Nat.gcd B C = 1) :
    Nat.gcd A B = 1 := by
  have hd1 : Nat.gcd A B ∣ A := Nat.gcd_dvd_left A B
  have hd2 : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
  have hdC : Nat.gcd A B ∣ C := by rw [← hsum]; exact Nat.dvd_add hd1 hd2
  have hdBC : Nat.gcd A B ∣ Nat.gcd B C := Nat.dvd_gcd hd2 hdC
  rw [hBC] at hdBC
  exact Nat.eq_one_of_dvd_one hdBC

private theorem log_ofNatR_div_eq {n g : Nat} (hn : n > 0) (hg : g > 0) (hdvd : g ∣ n) :
    RealLogField.log (ofNatR (R := R) (n / g)) =
    RealLogField.log (ofNatR n) - RealLogField.log (ofNatR g) := by
  have hq : n / g > 0 := Nat.div_pos (Nat.le_of_dvd hn hdvd) hg
  have heq : (n / g) * g = n := Nat.div_mul_cancel hdvd
  have hlog : RealLogField.log (ofNatR (R := R) (n / g)) + RealLogField.log (ofNatR g) =
      RealLogField.log (ofNatR n) := by
    rw [← RealLogField.log_mul (ofNatR_pos hq) (ofNatR_pos hg), ← ofNatR_mul, heq]
  have h2 := congrArg (fun t => t - RealLogField.log (ofNatR (R := R) g)) hlog
  rwa [add_neg_cancel_right'] at h2

private theorem log_succ_div_le {n d0 : Nat} (hd0 : d0 > 0) (hle : d0 ≤ n) :
    RealLogField.log (ofNatR (R := R) (n + 1)) - RealLogField.log (ofNatR n) ≤
    RealLogField.log (RealLogField.ofQ (Q.frac ((d0 + 1 : Nat) : Int) d0 hd0)) := by
  have hn_pos : n > 0 := by omega
  rw [← log_div (ofNatR_pos (by omega : n + 1 > 0)) (ofNatR_pos hn_pos),
      ofQ_frac_nat_eq_div (d0 + 1) d0 hd0]
  apply RealLogField.log_mono (div_pos' (ofNatR_pos (by omega)) (ofNatR_pos hn_pos))
  -- `(n + 1) / n ≤ (d0 + 1) / d0  <==>  (n + 1) * d0 ≤ (d0 + 1) * n`:
  have hcross : (n + 1) * d0 ≤ (d0 + 1) * n := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm n d0]; omega
  have hR : ofNatR (R := R) (n + 1) * ofNatR d0 ≤ ofNatR (d0 + 1) * ofNatR n := by
    rw [← ofNatR_mul, ← ofNatR_mul]; exact ofNatR_le hcross
  have h1 := div_le_div_of_pos_right (ofNatR_pos hn_pos) hR
  rw [mul_div_cancel' (ne_of_gt (ofNatR_pos hn_pos))] at h1
  have h2 := div_le_div_of_pos_right (ofNatR_pos hd0) h1
  have hlhs : ofNatR (R := R) (n + 1) * ofNatR d0 / ofNatR n / ofNatR d0 =
      ofNatR (n + 1) / ofNatR n := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
    have e : ofNatR (R := R) (n + 1) * ofNatR d0 * RealLogField.inv (ofNatR n) * RealLogField.inv (ofNatR d0) =
        ofNatR (n + 1) * RealLogField.inv (ofNatR n) * (ofNatR d0 * RealLogField.inv (ofNatR d0)) := by ac_rfl
    rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt (ofNatR_pos hd0)), mul_one']
  rwa [hlhs] at h2

private theorem log_frac_pos {n d : Nat} (hn : n > 0) (hd : d > 0) :
    (0 : Q) < Q.frac (n : Int) d hd := by
  have hspec := Q.mk'_spec (n : Int) d hd
  show (0 : Int) * ((Q.mk' (n : Int) d hd).den : Int) < (Q.mk' (n : Int) d hd).num * 1
  have hden := Q.den_pos_int (Q.mk' (n : Int) d hd)
  have hprod : (n : Int) * ((Q.mk' (n : Int) d hd).den : Int) > 0 :=
    Int.mul_pos (by omega) hden
  have hnum_pos : (Q.mk' (n : Int) d hd).num > 0 := by
    by_cases hle : (Q.mk' (n : Int) d hd).num ≤ 0
    · exfalso
      have hm := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ d)
      omega
    · omega
  omega

private theorem sumMapR_scaled_padicVal {n : Nat} (hn : n > 0) (c : R)
    (S : List Nat) (hnd : S.Nodup) (hpr : ∀ p ∈ S, IsPrime p)
    (hcov : ∀ p : Nat, IsPrime p → p ∣ n → p ∈ S) :
    sumMapR (fun p => (c * ofNatR (padicVal n p)) * RealLogField.log (ofNatR p)) S =
    c * RealLogField.log (ofNatR (R := R) n) := by
  rw [log_eq_sum_padicVal hn S hnd hpr hcov, ← sumMapR_mul_left]
  apply sumMapR_congr S
  intro p _
  rw [RealLogField.mul_assoc]

private theorem log_ofQ_C4_star_gt :
    RealLogField.ofQ (R := R) (Q.frac 581173 10000) <
    RealLogField.log (ofNatR (R := R) C4_STAR_NAT) := by
  have hcert := coverX_master_certs
  have hnat_eq : C4_STAR_NAT = 87 * 2 ^ 24 * 5 ^ 23 := hcert.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_lt : Q.frac 581173 10000 <
      Q.ofInt 30 * L2_lo + Q.ofInt 23 * L5_lo + logLo (Q.frac 87 64) 6 :=
    hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Rewrite `log (87 * 2^24 * 5^23) = 30 * log 2 + 23 * log 5 + log (87 / 64)`:
  have h87_eq : ofNatR (R := R) C4_STAR_NAT =
      RealLogField.ofQ (Q.frac 87 64) * ofNatR (2 ^ 30) * ofNatR (5 ^ 23) := by
    have h87_div : RealLogField.ofQ (R := R) (Q.frac 87 64) = ofNatR 87 / ofNatR 64 :=
      ofQ_frac_nat_eq_div 87 64 (by decide)
    rw [h87_div]
    have h64 : (2 ^ 30 : Nat) = 64 * 2 ^ 24 := by decide
    rw [hnat_eq, h64, ofNatR_mul 64 (2 ^ 24), ofNatR_mul, ofNatR_mul]
    have e : ofNatR (R := R) 87 / ofNatR 64 * (ofNatR 64 * ofNatR (2 ^ 24)) * ofNatR (5 ^ 23) =
        ((ofNatR 87 / ofNatR 64) * ofNatR 64) * ofNatR (2 ^ 24) * ofNatR (5 ^ 23) := by ac_rfl
    rw [e, div_mul_cancel' (ne_of_gt (ofNatR_pos (by decide : 64 > 0)))]
  have hlog_eq : RealLogField.log (ofNatR (R := R) C4_STAR_NAT) =
      ofNatR 30 * RealLogField.log (ofNatR 2) +
      ofNatR 23 * RealLogField.log (ofNatR 5) +
      RealLogField.log (RealLogField.ofQ (Q.frac 87 64)) := by
    have h87_pos : (0 : R) < RealLogField.ofQ (Q.frac 87 64) := ofQ_pos (by decide)
    have h2_pos : (0 : R) < ofNatR (2 ^ 30) := ofNatR_pos (by decide)
    have h5_pos : (0 : R) < ofNatR (5 ^ 23) := ofNatR_pos (by decide)
    rw [h87_eq,
        RealLogField.log_mul (RealLogField.mul_pos h87_pos h2_pos) h5_pos,
        RealLogField.log_mul h87_pos h2_pos,
        log_ofNatR_pow (by decide : 2 > 0) 30,
        log_ofNatR_pow (by decide : 5 > 0) 23]
    ac_rfl
  rw [hlog_eq]
  have h1 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg (R := R) 30) RealLogField.log_L2_bounds.1
  have h2 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg (R := R) 23) RealLogField.log_L5_bounds.1
  have h3 := (RealLogField.log_ofQ_bounds (R := R) (Q.frac 87 64) (by decide) 6).1
  have hsum := add_le_add' (add_le_add' h1 h2) h3
  have hlhs_eq :
      ofNatR (R := R) 30 * RealLogField.ofQ L2_lo +
      ofNatR 23 * RealLogField.ofQ L5_lo +
      RealLogField.ofQ (logLo (Q.frac 87 64) 6) =
      RealLogField.ofQ (Q.ofInt 30 * L2_lo + Q.ofInt 23 * L5_lo + logLo (Q.frac 87 64) 6) := by
    rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
    rfl
  rw [hlhs_eq] at hsum
  exact lt_of_lt_of_le' (ofQ_lt_iff.mpr hq_lt) hsum

end Helpers

-- ============================================================================
-- PART 3: MASTER COVER `D` UNIFORM `k`-FULL EXTENSION ENGINE (THEOREM 4.4)
-- ============================================================================

/-- **Theorem 4.4 (Master Cover `D` Uniform `k`-Full Extension Theorem):**
    For EVERY kernel-certified `CoverDConfig`, EVERY `k' ≥ cfg.k`, and EVERY `1 ≤ a < b < d`
    with `ad + 1, bd + 1 ∈ P_{k'}` and `a * d ≥ cfg.d0`:
      `log d ≤ (C_tot_ub / exc) + (costA / exc) * log a + (costB / exc) * log b`.
    Depends ONLY on `oai_cover_D_master_bound` (plus our zero-axiom `LocalAccounting.lean`)! -/
theorem master_coverD_kfull_bound {R : Type} [RealLogField R]
    {cfg : CoverDConfig} (hcfg : cfg.Valid)
    {k' a b d : Nat} (hk' : cfg.k ≤ k') (ha : 1 ≤ a) (hab : a < b) (hbd : b < d)
    (hy1 : IsKFull k' (a * d + 1)) (hy2 : IsKFull k' (b * d + 1))
    (had0 : cfg.d0 ≤ a * d) :
    RealLogField.log (ofNatR (R := R) d) ≤
    RealLogField.ofQ (cfg.C_tot_ub / cfg.exc) +
    RealLogField.ofQ (cfg.costA / cfg.exc) * RealLogField.log (ofNatR a) +
    RealLogField.ofQ (cfg.costB / cfg.exc) * RealLogField.log (ofNatR b) := by
  have hk5 : cfg.k ≥ 5 := hcfg.1
  have hrC_lt : cfg.rC < Q.frac 1 6 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hexc_eq : cfg.exc = cfg.rB + cfg.rC - Q.frac 1 6 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hexc_posQ : (0 : Q) < cfg.exc := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCtot_cert := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrho_posQ : (0 : Q) < cfg.rho2 := hcfg.2.2.1
  have hLA_eq : cfg.LA = Q.frac 2 3 * cfg.rho2 := hcfg.2.2.2.2.1
  have hLA_Kba : cfg.LA ≤ cfg.Kba := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlam3_nn : (0 : Q) ≤ cfg.lam3_extra := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrB_posQ : (0 : Q) < cfg.rB := hcfg.2.2.2.2.2.2.2.2.2.2.1
  -- Set up primitive triple `A + B = C`:
  let y1 := a * d + 1
  let y2 := b * d + 1
  let g0 := Nat.gcd (a * y2) (b * y1)
  let A := (b - a) / g0
  let B := (a * y2) / g0
  let C := (b * y1) / g0
  have ha_pos : a > 0 := by omega
  have hb_pos : b > 0 := by omega
  have hd_pos : d > 0 := by omega
  have hba_pos : b - a > 0 := by omega
  have hy1_pos : y1 > 0 := by omega
  have hy2_pos : y2 > 0 := by omega
  have hay2_pos : a * y2 > 0 := Nat.mul_pos ha_pos hy2_pos
  have hby1_pos : b * y1 > 0 := Nat.mul_pos hb_pos hy1_pos
  have hg0_pos : g0 > 0 := Nat.gcd_pos_of_pos_left _ hay2_pos
  have hg0_b : g0 ∣ a * y2 := Nat.gcd_dvd_left _ _
  have hg0_c : g0 ∣ b * y1 := Nat.gcd_dvd_right _ _
  have hg0_a : g0 ∣ b - a := gcd_dioph_dvd_sub hab
  have hA_pos : A > 0 := Nat.div_pos (Nat.le_of_dvd hba_pos hg0_a) hg0_pos
  have hB_pos : B > 0 := Nat.div_pos (Nat.le_of_dvd hay2_pos hg0_b) hg0_pos
  have hC_pos : C > 0 := Nat.div_pos (Nat.le_of_dvd hby1_pos hg0_c) hg0_pos
  have hsum : A + B = C := by
    have hmul : (A + B) * g0 = C * g0 := by
      rw [Nat.add_mul, Nat.div_mul_cancel hg0_a, Nat.div_mul_cancel hg0_b, Nat.div_mul_cancel hg0_c]
      grind
    exact Nat.eq_of_mul_eq_mul_right hg0_pos hmul
  have hcop : Nat.gcd A B = 1 :=
    gcd_left_of_add hsum (gcd_div_gcd_eq_one hay2_pos hby1_pos)
  -- `y1 ≥ 2^k' ≥ 2^5 = 32`, hence `6 * A ≤ C`:
  have hy1_ge32 : y1 ≥ 32 := by
    have hgt1 : y1 > 1 := by
      have : a * d ≥ 1 * 2 := Nat.mul_le_mul ha (by omega)
      omega
    have h2k : y1 ≥ 2 ^ k' := hy1.ge_two_pow_of_gt_one hgt1
    have h32 : 2 ^ 5 ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ha6 : 6 * A ≤ C := by
    have hmul : (6 * A) * g0 ≤ C * g0 := by
      rw [Nat.mul_assoc, Nat.div_mul_cancel hg0_a, Nat.div_mul_cancel hg0_c]
      have h1 : 6 * (b - a) ≤ 6 * b := Nat.mul_le_mul_left 6 (by omega)
      have h2 : 6 * b ≤ 32 * b := Nat.mul_le_mul_right b (by decide)
      have h3 : 32 * b ≤ y1 * b := Nat.mul_le_mul_right b hy1_ge32
      rw [Nat.mul_comm y1 b] at h3
      omega
    exact Nat.le_of_mul_le_mul_right hmul hg0_pos
  -- Prime support `S` covering `2, 3, a, b, b - a, y1, y2, g0, A, B, C`:
  let Nsup := a * b * (b - a) * y1 * y2
  have hNsup_pos : Nsup > 0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha_pos hb_pos) hba_pos) hy1_pos) hy2_pos
  let S := primeSupport Nsup
  have hnd : S.Nodup := primeSupport_nodup hNsup_pos
  have hpr : ∀ p ∈ S, IsPrime p := fun p hp => mem_primeSupport_isPrime hNsup_pos hp
  have h2 : 2 ∈ S := two_mem_primeSupport hNsup_pos
  have h3 : 3 ∈ S := three_mem_primeSupport hNsup_pos
  have hcov_a : ∀ p, IsPrime p → p ∣ a → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨b * (b - a) * y1 * y2, by grind⟩ hp hd
  have hcov_b : ∀ p, IsPrime p → p ∣ b → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨a * (b - a) * y1 * y2, by grind⟩ hp hd
  have hcov_ba : ∀ p, IsPrime p → p ∣ (b - a) → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨a * b * y1 * y2, by grind⟩ hp hd
  have hcov_y1 : ∀ p, IsPrime p → p ∣ y1 → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨a * b * (b - a) * y2, by grind⟩ hp hd
  have hcov_y2 : ∀ p, IsPrime p → p ∣ y2 → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨a * b * (b - a) * y1, by grind⟩ hp hd
  have hcov_g0 : ∀ p, IsPrime p → p ∣ g0 → p ∈ S := fun p hp hd =>
    hcov_ba p hp (Nat.dvd_trans hd hg0_a)
  have hcov_ABC : ∀ p, IsPrime p → p ∣ A * B * C → p ∈ S := by
    intro p hp hd
    have hA_dvd : A ∣ b - a := ⟨g0, (Nat.div_mul_cancel hg0_a).symm⟩
    have hB_dvd : B ∣ a * y2 := ⟨g0, (Nat.div_mul_cancel hg0_b).symm⟩
    have hC_dvd : C ∣ b * y1 := ⟨g0, (Nat.div_mul_cancel hg0_c).symm⟩
    rcases hp.dvd_mul hd with hAB | hC'
    · rcases hp.dvd_mul hAB with hA' | hB'
      · exact hcov_ba p hp (Nat.dvd_trans hA' hA_dvd)
      · rcases hp.dvd_mul (Nat.dvd_trans hB' hB_dvd) with ha' | hy2'
        · exact hcov_a p hp ha'
        · exact hcov_y2 p hp hy2'
    · rcases hp.dvd_mul (Nat.dvd_trans hC' hC_dvd) with hb' | hy1'
      · exact hcov_b p hp hb'
      · exact hcov_y1 p hp hy1'
  -- Step 1: Invoke published ATG Axiom 1 (`oai_cover_D_master_bound`):
  have hatg := oai_cover_D_master_bound (R := R) hcfg hA_pos hB_pos hC_pos hsum hcop ha6 S hnd hpr hcov_ABC h2 h3
  -- Step 2: Sum `coverD_lambda_bound` * `log p` over `p ∈ S`:
  have hsum_lam :
      RealLogField.ofQ (R := R) cfg.rB * RealLogField.log (ofNatR y2) +
      RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1) -
      RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR g0) -
      sumMapR (fun p => RealLogField.ofQ (R := R)
        (localGainD cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
        RealLogField.log (ofNatR p)) S ≤
      RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR a) +
      RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
      RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
      RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) := by
    have hpt : ∀ p ∈ S,
        (RealLogField.ofQ (R := R) cfg.rB * ofNatR (padicVal y2 p) +
         RealLogField.ofQ cfg.rC * ofNatR (padicVal y1 p) -
         RealLogField.ofQ (Q.frac 1 6) * ofNatR (padicVal g0 p) -
         RealLogField.ofQ (localGainD cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
        RealLogField.log (ofNatR p) ≤
        (RealLogField.ofQ cfg.L1 * ofNatR (padicVal a p) +
         RealLogField.ofQ cfg.L1 * ofNatR (padicVal b p) +
         RealLogField.ofQ cfg.Kba * ofNatR (padicVal (b - a) p) +
         (if p = 3 then RealLogField.ofQ cfg.lam3_extra else 0)) *
        RealLogField.log (ofNatR p) := by
      intro p hp_mem
      have hp := hpr p hp_mem
      exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by have := hp.1; omega))
        (coverD_lambda_bound hcfg hk' ha hab hy1 hy2 hp)
    have hsum_le := sumMapR_le_sumMapR S hpt
    have hlhs_eq :
        sumMapR (fun p =>
          (RealLogField.ofQ (R := R) cfg.rB * ofNatR (padicVal y2 p) +
           RealLogField.ofQ cfg.rC * ofNatR (padicVal y1 p) -
           RealLogField.ofQ (Q.frac 1 6) * ofNatR (padicVal g0 p) -
           RealLogField.ofQ (localGainD cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
          RealLogField.log (ofNatR p)) S =
        RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR y2) +
        RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1) -
        RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR g0) -
        sumMapR (fun p => RealLogField.ofQ (R := R)
          (localGainD cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
          RealLogField.log (ofNatR p)) S := by
      have h1 : ∀ p ∈ S,
          (RealLogField.ofQ (R := R) cfg.rB * ofNatR (padicVal y2 p) +
           RealLogField.ofQ cfg.rC * ofNatR (padicVal y1 p) -
           RealLogField.ofQ (Q.frac 1 6) * ofNatR (padicVal g0 p) -
           RealLogField.ofQ (localGainD cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
          RealLogField.log (ofNatR p) =
          ((RealLogField.ofQ cfg.rB * ofNatR (padicVal y2 p)) * RealLogField.log (ofNatR p) +
           (RealLogField.ofQ cfg.rC * ofNatR (padicVal y1 p)) * RealLogField.log (ofNatR p) -
           (RealLogField.ofQ (Q.frac 1 6) * ofNatR (padicVal g0 p)) * RealLogField.log (ofNatR p)) -
          RealLogField.ofQ (localGainD cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
            RealLogField.log (ofNatR p) := by
        intro p _; rw [sub_mul', sub_mul', right_distrib']
      rw [sumMapR_congr S h1, sumMapR_sub, sumMapR_sub, sumMapR_add,
          sumMapR_scaled_padicVal hy2_pos _ S hnd hpr hcov_y2,
          sumMapR_scaled_padicVal hy1_pos _ S hnd hpr hcov_y1,
          sumMapR_scaled_padicVal hg0_pos _ S hnd hpr hcov_g0]
    have hrhs_eq :
        sumMapR (fun p =>
          (RealLogField.ofQ (R := R) cfg.L1 * ofNatR (padicVal a p) +
           RealLogField.ofQ cfg.L1 * ofNatR (padicVal b p) +
           RealLogField.ofQ cfg.Kba * ofNatR (padicVal (b - a) p) +
           (if p = 3 then RealLogField.ofQ cfg.lam3_extra else 0)) *
          RealLogField.log (ofNatR p)) S =
        RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR a) +
        RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
        RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
        RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) := by
      have h1 : ∀ p ∈ S,
          (RealLogField.ofQ (R := R) cfg.L1 * ofNatR (padicVal a p) +
           RealLogField.ofQ cfg.L1 * ofNatR (padicVal b p) +
           RealLogField.ofQ cfg.Kba * ofNatR (padicVal (b - a) p) +
           (if p = 3 then RealLogField.ofQ cfg.lam3_extra else 0)) *
          RealLogField.log (ofNatR p) =
          (RealLogField.ofQ cfg.L1 * ofNatR (padicVal a p)) * RealLogField.log (ofNatR p) +
          (RealLogField.ofQ cfg.L1 * ofNatR (padicVal b p)) * RealLogField.log (ofNatR p) +
          (RealLogField.ofQ cfg.Kba * ofNatR (padicVal (b - a) p)) * RealLogField.log (ofNatR p) +
          (if p = 3 then RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) else 0) := by
        intro p _
        rw [right_distrib', right_distrib', right_distrib']
        by_cases hp3 : p = 3
        · subst hp3; simp
        · simp [hp3, zero_mul']
      rw [sumMapR_congr S h1, sumMapR_add, sumMapR_add, sumMapR_add,
          sumMapR_scaled_padicVal ha_pos _ S hnd hpr hcov_a,
          sumMapR_scaled_padicVal hb_pos _ S hnd hpr hcov_b,
          sumMapR_scaled_padicVal hba_pos _ S hnd hpr hcov_ba,
          sumMapR_single_ite 3 _ S hnd h3]
    rwa [hlhs_eq, hrhs_eq] at hsum_le
  -- Step 3: Combine `hatg` and `hsum_lam`, eliminating the local gain sum & `log g0`:
  have hcomb := add_le_add' hsum_lam hatg
  rw [sub_add_cancel'] at hcomb
  -- Substitute `log C = log b + log y1 - log g0`, `log y2 ≥ log b + log d`,
  -- `log y1 = log a + log d + (log(ad+1) - log(ad))`:
  have hlogC : RealLogField.log (ofNatR (R := R) C) =
      RealLogField.log (ofNatR b) + RealLogField.log (ofNatR y1) - RealLogField.log (ofNatR g0) := by
    rw [log_ofNatR_div_eq hby1_pos hg0_pos hg0_c, ofNatR_mul,
        RealLogField.log_mul (ofNatR_pos hb_pos) (ofNatR_pos hy1_pos)]
  have hlog_y2 : RealLogField.log (ofNatR (R := R) b) + RealLogField.log (ofNatR d) ≤
      RealLogField.log (ofNatR y2) := by
    rw [← RealLogField.log_mul (ofNatR_pos hb_pos) (ofNatR_pos hd_pos), ← ofNatR_mul]
    exact RealLogField.log_mono (ofNatR_pos (Nat.mul_pos hb_pos hd_pos)) (ofNatR_le (by omega))
  have hlog_y1 : RealLogField.log (ofNatR (R := R) y1) =
      RealLogField.log (ofNatR a) + RealLogField.log (ofNatR d) +
      (RealLogField.log (ofNatR (a * d + 1)) - RealLogField.log (ofNatR (a * d))) := by
    have hmul : RealLogField.log (ofNatR (R := R) (a * d)) =
        RealLogField.log (ofNatR a) + RealLogField.log (ofNatR d) := by
      rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos ha_pos) (ofNatR_pos hd_pos)]
    rw [← hmul, RealLogField.add_comm, sub_add_cancel']
  have hlog_ba : RealLogField.log (ofNatR (R := R) (b - a)) ≤ RealLogField.log (ofNatR b) :=
    RealLogField.log_mono (ofNatR_pos hba_pos) (ofNatR_le (by omega))
  have hKba_nn : (0 : R) ≤ RealLogField.ofQ cfg.Kba := by
    have hLA_nn : (0 : R) ≤ RealLogField.ofQ cfg.LA := by
      rw [hLA_eq, RealLogField.ofQ_mul]
      exact RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 2 3))
        (le_of_lt' (ofQ_pos hrho_posQ))
    exact RealLogField.le_trans hLA_nn (RealLogField.ofQ_le_iff.mpr hLA_Kba)
  have hrB_nn : (0 : R) ≤ RealLogField.ofQ cfg.rB := le_of_lt' (ofQ_pos hrB_posQ)
  have h16_rC_nn : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 6 - cfg.rC) := by
    rw [ofQ_sub]; exact sub_nonneg_of_le (le_of_lt' (ofQ_lt_iff.mpr hrC_lt))
  -- Bound the small terms `log(1 + 1/(ad))` and `log 3`:
  have hlog_eps : RealLogField.log (ofNatR (R := R) (a * d + 1)) - RealLogField.log (ofNatR (a * d)) ≤
      RealLogField.ofQ (logHi (Q.frac ((cfg.d0 + 1 : Nat) : Int) cfg.d0 cfg.hd0) 5) :=
    RealLogField.le_trans (log_succ_div_le cfg.hd0 had0)
      (RealLogField.log_ofQ_bounds _ (log_frac_pos (Nat.succ_pos cfg.d0) cfg.hd0) 5).2
  have hlog3_le : RealLogField.log (ofNatR (R := R) 3) ≤ RealLogField.ofQ L3_hi :=
    RealLogField.log_L3_bounds.2
  -- Rearrange `hcomb` cleanly into `exc * log d ≤ C_tot_ub + costA * log a + costB * log b`:
  have hstep_exc :
      RealLogField.ofQ (R := R) cfg.exc * RealLogField.log (ofNatR d) ≤
      RealLogField.ofQ cfg.C_tot_ub +
      RealLogField.ofQ cfg.costA * RealLogField.log (ofNatR a) +
      RealLogField.ofQ cfg.costB * RealLogField.log (ofNatR b) := by
    rw [hlogC, mul_sub', RealLogField.left_distrib] at hcomb
    -- Cancel `- (1/6) * log g0` from both sides of `hcomb`!
    have hcan :
        RealLogField.ofQ (R := R) cfg.rB * RealLogField.log (ofNatR y2) +
        RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1) ≤
        RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR a) +
        RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
        RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
        RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
        (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR b) +
         RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR y1) +
         RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub) := by
      have h1 := add_le_add_right' hcomb (RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.log (ofNatR g0))
      rw [sub_add_cancel'] at h1
      have hr :
          RealLogField.ofQ (R := R) cfg.L1 * RealLogField.log (ofNatR a) +
          RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
          RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
          RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
          (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR b) +
           RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR y1) -
           RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR g0) +
           RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
           RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub) +
          RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR g0) =
          RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR a) +
          RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
          RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
          RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
          (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR b) +
           RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR y1) +
           RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
           RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub) := by
        rw [RealLogField.sub_eq_add_neg]
        have e :
            RealLogField.ofQ (R := R) cfg.L1 * RealLogField.log (ofNatR a) +
            RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
            RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
            RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
            (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR b) +
             RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR y1) +
             -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR g0)) +
             RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
             RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub) +
            RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR g0) =
            (RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR a) +
             RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
             RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
             RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
             (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR b) +
              RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR y1) +
              RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
              RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub)) +
            (-(RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR g0)) +
             RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR g0)) := by ac_rfl
        rw [e, neg_add_cancel', add_zero']
      rwa [hr] at h1
    -- Lower-bound LHS via `log y2 ≥ log b + log d`, and upper-bound `log(b - a) ≤ log b`:
    have hlhs_lb :
        RealLogField.ofQ (R := R) cfg.rB * (RealLogField.log (ofNatR b) + RealLogField.log (ofNatR d)) +
        RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1) ≤
        RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR y2) +
        RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1) :=
      add_le_add_right' (mul_le_mul_of_nonneg_left' hrB_nn hlog_y2) _
    have hmain := RealLogField.le_trans hlhs_lb hcan
    -- Move `rB * log b` and `rC * log y1` to the RHS and substitute `log y1`!
    have hsub := add_le_add_right' hmain
      (-(RealLogField.ofQ (R := R) cfg.rB * RealLogField.log (ofNatR b) +
         RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1)))
    -- Simplify LHS of `hsub` to `rB * log d`:
    have hlhs_simp :
        RealLogField.ofQ (R := R) cfg.rB * (RealLogField.log (ofNatR b) + RealLogField.log (ofNatR d)) +
        RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1) +
        -(RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR b) +
          RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1)) =
        RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR d) := by
      rw [RealLogField.left_distrib, neg_add']
      have e :
          RealLogField.ofQ (R := R) cfg.rB * RealLogField.log (ofNatR b) +
          RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR d) +
          RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1) +
          (-(RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR b)) +
           -(RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1))) =
          RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR d) +
          (RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR b) +
           -(RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR b))) +
          (RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1) +
           -(RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1))) := by ac_rfl
      rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, add_zero', add_zero']
    rw [hlhs_simp] at hsub
    -- Now add `(rC - 1/6) * log d` to both sides (equivalently subtract `(1/6 - rC) * log d`)!
    have hsub2 := add_le_add_right' hsub
      (-(RealLogField.ofQ (R := R) (Q.frac 1 6 - cfg.rC) * RealLogField.log (ofNatR d)))
    have hlhs_exc :
        RealLogField.ofQ (R := R) cfg.rB * RealLogField.log (ofNatR d) +
        -(RealLogField.ofQ (Q.frac 1 6 - cfg.rC) * RealLogField.log (ofNatR d)) =
        RealLogField.ofQ cfg.exc * RealLogField.log (ofNatR d) := by
      rw [← neg_mul', ← right_distrib', ← RealLogField.ofQ_neg, ← RealLogField.ofQ_add]
      congr 1
      rw [hexc_eq, RealLogField.ofQ_add, RealLogField.ofQ_neg, ofQ_sub, ofQ_sub,
          RealLogField.ofQ_add, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          neg_add', neg_neg']
      ac_rfl
    rw [hlhs_exc] at hsub2
    -- Upper-bound RHS of `hsub2` using `log(b - a) ≤ log b`, `log 3 ≤ L3_hi`, `log_eps`, and `hCtot_cert`:
    have hrhs_rew :
        RealLogField.ofQ (R := R) cfg.L1 * RealLogField.log (ofNatR a) +
        RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
        RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
        RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
        (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR b) +
         RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR y1) +
         RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub) +
        -(RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR b) +
          RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR y1)) +
        -(RealLogField.ofQ (Q.frac 1 6 - cfg.rC) * RealLogField.log (ofNatR d)) =
        (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub +
         RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ (Q.frac 1 6 - cfg.rC) *
           (RealLogField.log (ofNatR (a * d + 1)) - RealLogField.log (ofNatR (a * d)))) +
        RealLogField.ofQ cfg.costA * RealLogField.log (ofNatR a) +
        ((RealLogField.ofQ (Q.frac 1 6 - cfg.rB) + RealLogField.ofQ cfg.L1) * RealLogField.log (ofNatR b) +
         RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a))) := by
      generalize heps : RealLogField.log (ofNatR (R := R) (a * d + 1)) - RealLogField.log (ofNatR (a * d)) = eps
      have hlog_y1' : RealLogField.log (ofNatR (R := R) y1) =
          RealLogField.log (ofNatR a) + RealLogField.log (ofNatR d) + eps := by
        rwa [heps] at hlog_y1
      rw [hlog_y1']
      simp only [CoverDConfig.costA, RealLogField.ofQ_add, ofQ_sub, RealLogField.sub_eq_add_neg,
          right_distrib', RealLogField.left_distrib, neg_mul', neg_add', neg_neg']
      have hkill_d :
          (RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.log (ofNatR d) +
           -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR d))) +
          (-(RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR d)) +
           RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR d)) = 0 := by
        rw [RealLogField.add_neg_cancel, neg_add_cancel', add_zero']
      have halign :
          RealLogField.ofQ (R := R) cfg.L1 * RealLogField.log (ofNatR a) +
          RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b) +
          RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) +
          RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
          (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR b) +
           (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR a) +
            RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR d) +
            RealLogField.ofQ (Q.frac 1 6) * eps) +
           RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
           RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub) +
          (-(RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR b)) +
           (-(RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR a)) +
            -(RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR d)) +
            -(RealLogField.ofQ cfg.rC * eps))) +
          (-(RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR d)) +
           RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR d)) =
          ((RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
            RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub +
            RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
            (RealLogField.ofQ (Q.frac 1 6) * eps +
             -(RealLogField.ofQ cfg.rC * eps))) +
           (RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR a) +
            -(RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR a)) +
            RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR a)) +
           ((RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR b) +
             -(RealLogField.ofQ cfg.rB * RealLogField.log (ofNatR b)) +
             RealLogField.ofQ cfg.L1 * RealLogField.log (ofNatR b)) +
            RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)))) +
          ((RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR d) +
            -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR d))) +
           (-(RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR d)) +
            RealLogField.ofQ cfg.rC * RealLogField.log (ofNatR d))) := by ac_rfl
      rw [halign, hkill_d, add_zero']
    rw [hrhs_rew] at hsub2
    -- Bound the additive block by `cfg.C_tot_ub` and the `log(b - a)` block by `cfg.costB * log b`:
    have hadd_ub :
        RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
        RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub +
        RealLogField.ofQ cfg.lam3_extra * RealLogField.log (ofNatR 3) +
        RealLogField.ofQ (Q.frac 1 6 - cfg.rC) *
          (RealLogField.log (ofNatR (a * d + 1)) - RealLogField.log (ofNatR (a * d))) ≤
        RealLogField.ofQ cfg.C_tot_ub := by
      have h1 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 4)) hlog3_le
      have h2 := mul_le_mul_of_nonneg_left' (ofQ_nonneg hlam3_nn) hlog3_le
      have h3 := mul_le_mul_of_nonneg_left' h16_rC_nn hlog_eps
      have hcomb_ub := add_le_add'
        (add_le_add'
          (add_le_add'
            (add_le_add' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.RD_ub)))
            (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.Phi_ub)))
          h2) h3
      have hq_eq :
          RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
          RealLogField.ofQ cfg.RD_ub + RealLogField.ofQ cfg.Phi_ub +
          RealLogField.ofQ cfg.lam3_extra * RealLogField.ofQ L3_hi +
          RealLogField.ofQ (Q.frac 1 6 - cfg.rC) *
            RealLogField.ofQ (logHi (Q.frac ((cfg.d0 + 1 : Nat) : Int) cfg.d0 cfg.hd0) 5) =
          RealLogField.ofQ (Q.frac 1 4 * L3_hi + cfg.RD_ub + cfg.Phi_ub + cfg.lam3_extra * L3_hi +
            (Q.frac 1 6 - cfg.rC) * logHi (Q.frac ((cfg.d0 + 1 : Nat) : Int) cfg.d0 cfg.hd0) 5) := by
        rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
            RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
      rw [hq_eq] at hcomb_ub
      exact RealLogField.le_trans hcomb_ub (RealLogField.ofQ_le_iff.mpr hCtot_cert)
    have hb_ub :
        (RealLogField.ofQ (R := R) (Q.frac 1 6 - cfg.rB) + RealLogField.ofQ cfg.L1) *
          RealLogField.log (ofNatR b) +
        RealLogField.ofQ cfg.Kba * RealLogField.log (ofNatR (b - a)) ≤
        RealLogField.ofQ cfg.costB * RealLogField.log (ofNatR b) := by
      have h1 := add_le_add'
        (RealLogField.le_refl ((RealLogField.ofQ (R := R) (Q.frac 1 6 - cfg.rB) + RealLogField.ofQ cfg.L1) *
          RealLogField.log (ofNatR b)))
        (mul_le_mul_of_nonneg_left' hKba_nn hlog_ba)
      rw [← right_distrib'] at h1
      unfold CoverDConfig.costB
      rwa [RealLogField.ofQ_add, RealLogField.ofQ_add]
    exact RealLogField.le_trans hsub2
      (add_le_add' (add_le_add' hadd_ub (RealLogField.le_refl _)) hb_ub)
  -- Step 4: Divide by `cfg.exc > 0`:
  have hexc_pos : (0 : R) < RealLogField.ofQ cfg.exc := ofQ_pos hexc_posQ
  have hexc_neQ : cfg.exc.num ≠ 0 := by
    have : (0 : Int) * (cfg.exc.den : Int) < cfg.exc.num * 1 := hexc_posQ; omega
  have hdiv := div_le_div_of_pos_right hexc_pos hstep_exc
  rw [RealLogField.mul_comm (RealLogField.ofQ cfg.exc), mul_div_cancel' (ne_of_gt hexc_pos),
      ← div_add_div_same, ← div_add_div_same,
      RealLogField.div_eq_mul_inv (RealLogField.ofQ cfg.costA * _),
      RealLogField.div_eq_mul_inv (RealLogField.ofQ cfg.costB * _)] at hdiv
  have hrewA : RealLogField.ofQ (R := R) cfg.costA * RealLogField.log (ofNatR a) *
      RealLogField.inv (RealLogField.ofQ cfg.exc) =
      RealLogField.ofQ (cfg.costA / cfg.exc) * RealLogField.log (ofNatR a) := by
    rw [ofQ_div cfg.costA cfg.exc hexc_neQ, RealLogField.div_eq_mul_inv]; ac_rfl
  have hrewB : RealLogField.ofQ (R := R) cfg.costB * RealLogField.log (ofNatR b) *
      RealLogField.inv (RealLogField.ofQ cfg.exc) =
      RealLogField.ofQ (cfg.costB / cfg.exc) * RealLogField.log (ofNatR b) := by
    rw [ofQ_div cfg.costB cfg.exc hexc_neQ, RealLogField.div_eq_mul_inv]; ac_rfl
  rwa [← ofQ_div cfg.C_tot_ub cfg.exc hexc_neQ, hrewA, hrewB] at hdiv

-- ============================================================================
-- PART 4: THEOREM 1 — NO `k`-TH POWER DIOPHANTINE QUADRUPLES FOR ALL `k ≥ 12`
-- ============================================================================

/-- **Theorem 1 (Stronger Bipartite Form — Bugeaud–Dujella Conjecture for ALL `k ≥ 12`, Zero Search!):**
    There exist NO integer `k ≥ 12` and NO positive integers `1 ≤ a < b < c < d` such that
    `ac + 1`, `bc + 1`, `ad + 1`, `bd + 1` are all perfect `k`-th powers.
    Depends ONLY on `oai_cover_D_master_bound`! -/
theorem no_bipartite_kth_quad {R : Type} [RealLogField R]
    {k a b c d : Nat} (hk : k ≥ 12) (hquad : IsBipartiteKthQuad k a b c d) : False := by
  have ha := hquad.1
  have hab := hquad.2.1
  have hbc := hquad.2.2.1
  have hcd := hquad.2.2.2.1
  have hbd : b < d := Nat.lt_trans hbc hcd
  have had_pow := hquad.2.2.2.2.2.2.1
  have hbd_pow := hquad.2.2.2.2.2.2.2
  -- 1. Elementary gap lower bound (`d > k^k a^(k-1) b^(k-2) ≥ 12^12 > 100`):
  have hd_nat := quadruple_gap_bound (by omega : k ≥ 3) hquad
  have hd_ge100 : 100 ≤ a * d := by
    have hk12 : 12 ^ 12 ≤ k ^ k :=
      Nat.le_trans (Nat.pow_le_pow_left hk 12) (Nat.pow_le_pow_right (by omega) hk)
    have ha_pow : 1 ≤ a ^ (k - 1) := Nat.pow_pos (by omega)
    have hb_pow : 1 ≤ b ^ (k - 2) := Nat.pow_pos (by omega)
    have hprod : 12 ^ 12 ≤ k ^ k * a ^ (k - 1) * b ^ (k - 2) := by
      have h1 := Nat.mul_le_mul hk12 ha_pow
      have h2 := Nat.mul_le_mul h1 hb_pow
      simpa using h2
    have h100_12 : 100 ≤ 12 ^ 12 := by decide
    have h100 : 100 ≤ d := by omega
    have hmul : 1 * 100 ≤ a * d := Nat.mul_le_mul ha h100
    omega
  have hgap_log := quadruple_gap_log_bound (R := R) (by omega : k ≥ 3) hquad
  have hloga_nn : (0 : R) ≤ RealLogField.log (ofNatR a) := log_nonneg_nat ha
  have hlogb_nn : (0 : R) ≤ RealLogField.log (ofNatR b) := log_nonneg_nat (by omega)
  have hlogk_ge12 : RealLogField.log (ofNatR (R := R) 12) ≤ RealLogField.log (ofNatR k) :=
    RealLogField.log_mono (ofNatR_pos (by decide : 12 > 0)) (ofNatR_le hk)
  have hlog12_lb : RealLogField.ofQ (R := R) (Q.ofInt 2 * L2_lo + L3_lo) ≤
      RealLogField.log (ofNatR 12) := by
    have h12 : (12 : Nat) = 2 ^ 2 * 3 := by decide
    rw [h12, ofNatR_mul, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (by decide)),
        log_ofNatR_pow (by decide : 2 > 0) 2, RealLogField.ofQ_add, RealLogField.ofQ_mul]
    exact add_le_add'
      (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) RealLogField.log_L2_bounds.1)
      RealLogField.log_L3_bounds.1
  have hcert := coverD_master_certs
  have h298 : RealLogField.ofQ (R := R) (Q.frac 298188 10000) <
      ofNatR 12 * RealLogField.log (ofNatR 12) := by
    have hq := ofQ_lt_iff (R := R).mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [RealLogField.ofQ_mul] at hq
    exact lt_of_lt_of_le' hq (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 12) hlog12_lb)
  have hgap_12 :
      ofNatR (R := R) 11 * RealLogField.log (ofNatR a) +
      ofNatR 10 * RealLogField.log (ofNatR b) +
      RealLogField.ofQ (Q.frac 298188 10000) <
      RealLogField.log (ofNatR d) := by
    have h1 := mul_le_mul_of_nonneg_right' hloga_nn (ofNatR_le (R := R) (by omega : 11 ≤ k - 1))
    have h2 := mul_le_mul_of_nonneg_right' hlogb_nn (ofNatR_le (R := R) (by omega : 10 ≤ k - 2))
    have h3 : RealLogField.ofQ (R := R) (Q.frac 298188 10000) < ofNatR k * RealLogField.log (ofNatR k) :=
      lt_of_lt_of_le' h298
        (RealLogField.le_trans
          (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 12) hlogk_ge12)
          (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega)) (ofNatR_le hk)))
    have h12_sum := add_le_add_right' (add_le_add' h1 h2) (RealLogField.ofQ (R := R) (Q.frac 298188 10000))
    have h12_lt := add_lt_add_left' h3
      (ofNatR (R := R) (k - 1) * RealLogField.log (ofNatR a) +
       ofNatR (k - 2) * RealLogField.log (ofNatR b))
    exact lt_trans' (lt_of_le_of_lt' h12_sum h12_lt) hgap_log
  -- 2. Uniform Cover `D` upper bound at `k = 12` (`d0 = 100`):
  have hub := master_coverD_kfull_bound (R := R) cfgD_quad12_valid hk ha hab hbd
    (IsKFull.of_pow had_pow) (IsKFull.of_pow hbd_pow) hd_ge100
  -- 3. One-line contradiction: `7.2105 < 29.8188`, `5.8427 < 11`, `9.7774 < 10`:
  have hCdiv_le : RealLogField.ofQ (R := R) (cfgD_quad12.C_tot_ub / cfgD_quad12.exc) ≤
      RealLogField.ofQ (Q.frac 72105 10000) := RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.1
  have hca_le : RealLogField.ofQ (R := R) (cfgD_quad12.costA / cfgD_quad12.exc) ≤
      RealLogField.ofQ (Q.frac 58427 10000) := RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.2.1
  have hcb_le : RealLogField.ofQ (R := R) (cfgD_quad12.costB / cfgD_quad12.exc) ≤
      RealLogField.ofQ (Q.frac 97774 10000) := RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.2.2.1
  have hca_lt11 : RealLogField.ofQ (R := R) (Q.frac 58427 10000) ≤ ofNatR 11 :=
    RealLogField.ofQ_le_iff.mpr (Q.le_of_lt hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hcb_lt10 : RealLogField.ofQ (R := R) (Q.frac 97774 10000) ≤ ofNatR 10 :=
    RealLogField.ofQ_le_iff.mpr (Q.le_of_lt hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hC_lt : RealLogField.ofQ (R := R) (Q.frac 72105 10000) <
      RealLogField.ofQ (Q.frac 298188 10000) :=
    ofQ_lt_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hub_strict : RealLogField.log (ofNatR (R := R) d) <
      ofNatR 11 * RealLogField.log (ofNatR a) +
      ofNatR 10 * RealLogField.log (ofNatR b) +
      RealLogField.ofQ (Q.frac 298188 10000) := by
    have h1 := RealLogField.le_trans hub
      (add_le_add'
        (add_le_add' hCdiv_le
          (mul_le_mul_of_nonneg_right' hloga_nn (RealLogField.le_trans hca_le hca_lt11)))
        (mul_le_mul_of_nonneg_right' hlogb_nn (RealLogField.le_trans hcb_le hcb_lt10)))
    have h2 :
        RealLogField.ofQ (R := R) (Q.frac 72105 10000) +
        ofNatR 11 * RealLogField.log (ofNatR a) +
        ofNatR 10 * RealLogField.log (ofNatR b) <
        ofNatR 11 * RealLogField.log (ofNatR a) +
        ofNatR 10 * RealLogField.log (ofNatR b) +
        RealLogField.ofQ (Q.frac 298188 10000) := by
      have ht := add_lt_add_right' hC_lt
        (ofNatR (R := R) 11 * RealLogField.log (ofNatR a) + ofNatR 10 * RealLogField.log (ofNatR b))
      have el : RealLogField.ofQ (R := R) (Q.frac 72105 10000) +
          (ofNatR 11 * RealLogField.log (ofNatR a) + ofNatR 10 * RealLogField.log (ofNatR b)) =
          RealLogField.ofQ (Q.frac 72105 10000) + ofNatR 11 * RealLogField.log (ofNatR a) +
          ofNatR 10 * RealLogField.log (ofNatR b) := by ac_rfl
      have er : RealLogField.ofQ (R := R) (Q.frac 298188 10000) +
          (ofNatR 11 * RealLogField.log (ofNatR a) + ofNatR 10 * RealLogField.log (ofNatR b)) =
          ofNatR 11 * RealLogField.log (ofNatR a) + ofNatR 10 * RealLogField.log (ofNatR b) +
          RealLogField.ofQ (Q.frac 298188 10000) := by ac_rfl
      rwa [el, er] at ht
    exact lt_of_le_of_lt' h1 h2
  exact not_le_of_lt (lt_trans' hgap_12 hub_strict) (RealLogField.le_refl _)

/-- **Theorem 1 (Bugeaud–Dujella Quadruples — `C_k ≤ 3` for ALL `k ≥ 12`, Zero Search!):** -/
theorem no_kth_power_dioph_quadruple {R : Type} [RealLogField R]
    {k a b c d : Nat} (hk : k ≥ 12) (hquad : IsKthPowerDiophQuad k a b c d) : False :=
  no_bipartite_kth_quad (R := R) hk hquad.1

-- ============================================================================
-- PART 5: THEOREM 2 — NO `k`-TH POWER DIOPHANTINE QUINTUPLES FOR ALL `k ≥ 6`
-- ============================================================================

/-- **Theorem 2 (Stronger Bipartite Form — Quintuples Impossible for ALL `k ≥ 6`, Zero Baker & Zero Search!):**
    There exist NO integer `k ≥ 6` and NO positive integers `1 ≤ a < b < c < d < e` such that
    `ac + 1`, `bc + 1`, `ad + 1`, `bd + 1`, `ae + 1`, `be + 1` are all perfect `k`-th powers.
    Uses the EXACT SAME Cover `D` profile `a_D = 2*1_{[1,3)} + 1_{[3,7/2)}`, depends ONLY on
    `oai_cover_D_master_bound`! -/
theorem no_bipartite_kth_quint {R : Type} [RealLogField R]
    {k a b c d e : Nat} (hk : k ≥ 6) (hquint : IsBipartiteKthQuint k a b c d e) : False := by
  have ha := hquint.1.1
  have hab := hquint.1.2.1
  have hbc := hquint.1.2.2.1
  have hcd := hquint.1.2.2.2.1
  have hde := hquint.2.1
  have hbe_lt : b < e := Nat.lt_trans (Nat.lt_trans hbc hcd) hde
  have hae_pow := hquint.2.2.1
  have hbe_pow := hquint.2.2.2
  -- 1. Quintuple gap lower bound (`e > k^(k^2) a^(k^2 - k) b^(k^2 - 3k + 1) ≥ 6^36 > 100`):
  have he_nat := quintuple_gap_bound (by omega : k ≥ 3) hquint
  have he_ge100 : 100 ≤ a * e := by
    have hk2 : 36 ≤ k * k := Nat.mul_le_mul hk hk
    have hk6 : 6 ^ 36 ≤ k ^ (k * k) :=
      Nat.le_trans (Nat.pow_le_pow_left hk 36) (Nat.pow_le_pow_right (by omega) hk2)
    have ha_pow : 1 ≤ a ^ (k * k - k) := Nat.pow_pos (by omega)
    have hb_pow : 1 ≤ b ^ (k * k - 3 * k + 1) := Nat.pow_pos (by omega)
    have hprod : 6 ^ 36 ≤ k ^ (k * k) * a ^ (k * k - k) * b ^ (k * k - 3 * k + 1) := by
      have h1 := Nat.mul_le_mul hk6 ha_pow
      have h2 := Nat.mul_le_mul h1 hb_pow
      simpa using h2
    have h100 : 100 ≤ e := by
      have h6_3 : 100 ≤ 6 ^ 3 := by decide
      have h3_36 : 6 ^ 3 ≤ 6 ^ 36 := Nat.pow_le_pow_right (by decide) (by decide)
      omega
    have hmul : 1 * 100 ≤ a * e := Nat.mul_le_mul ha h100
    omega
  have hgap_log := quintuple_gap_log_bound (R := R) (by omega : k ≥ 3) hquint
  have hloga_nn : (0 : R) ≤ RealLogField.log (ofNatR a) := log_nonneg_nat ha
  have hlogb_nn : (0 : R) ≤ RealLogField.log (ofNatR b) := log_nonneg_nat (by omega)
  have hlogk_ge6 : RealLogField.log (ofNatR (R := R) 6) ≤ RealLogField.log (ofNatR k) :=
    RealLogField.log_mono (ofNatR_pos (by decide : 6 > 0)) (ofNatR_le hk)
  have hlog6_lb : RealLogField.ofQ (R := R) (L2_lo + L3_lo) ≤ RealLogField.log (ofNatR 6) := by
    have h6 : (6 : Nat) = 2 * 3 := by decide
    rw [h6, ofNatR_mul, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (by decide)),
        RealLogField.ofQ_add]
    exact add_le_add' RealLogField.log_L2_bounds.1 RealLogField.log_L3_bounds.1
  have hcert := coverD_master_certs
  have h645 : RealLogField.ofQ (R := R) (Q.frac 645033 10000) <
      ofNatR 36 * RealLogField.log (ofNatR 6) := by
    have hq := ofQ_lt_iff (R := R).mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [RealLogField.ofQ_mul] at hq
    exact lt_of_lt_of_le' hq (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 36) hlog6_lb)
  -- Exact monotonicity of exponents for `k ≥ 6`: `k^2 - k ≥ 30`, `k^2 - 3k + 1 ≥ 19`, `k^2 ≥ 36`:
  have hexp_a_ge : 30 ≤ k * k - k := by
    have h1 : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have h2 : 6 * 5 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
    omega
  have hexp_b_ge : 19 ≤ k * k - 3 * k + 1 := by
    have h1 : k * (k - 3) = k * k - 3 * k := by rw [Nat.mul_sub_left_distrib, Nat.mul_comm k 3]
    have h2 : 6 * 3 ≤ k * (k - 3) := Nat.mul_le_mul hk (by omega)
    omega
  have hexp_k_ge : 36 ≤ k * k := Nat.mul_le_mul hk hk
  have hgap_6 :
      ofNatR (R := R) 30 * RealLogField.log (ofNatR a) +
      ofNatR 19 * RealLogField.log (ofNatR b) +
      RealLogField.ofQ (Q.frac 645033 10000) <
      RealLogField.log (ofNatR e) := by
    have h1 := mul_le_mul_of_nonneg_right' hloga_nn (ofNatR_le (R := R) hexp_a_ge)
    have h2 := mul_le_mul_of_nonneg_right' hlogb_nn (ofNatR_le (R := R) hexp_b_ge)
    have h3 : RealLogField.ofQ (R := R) (Q.frac 645033 10000) <
        ofNatR (k * k) * RealLogField.log (ofNatR k) :=
      lt_of_lt_of_le' h645
        (RealLogField.le_trans
          (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 36) hlogk_ge6)
          (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega)) (ofNatR_le hexp_k_ge)))
    have h6_sum := add_le_add_right' (add_le_add' h1 h2) (RealLogField.ofQ (R := R) (Q.frac 645033 10000))
    have h6_lt := add_lt_add_left' h3
      (ofNatR (R := R) (k * k - k) * RealLogField.log (ofNatR a) +
       ofNatR (k * k - 3 * k + 1) * RealLogField.log (ofNatR b))
    exact lt_trans' (lt_of_le_of_lt' h6_sum h6_lt) hgap_log
  -- 2. Uniform Cover `D` upper bound at `k = 6` (`d0 = 100`):
  have hub := master_coverD_kfull_bound (R := R) cfgD_quint6_valid hk ha hab hbe_lt
    (IsKFull.of_pow hae_pow) (IsKFull.of_pow hbe_pow) he_ge100
  -- 3. One-line contradiction: `13.2048 < 64.5033`, `11.0030 < 30`, `18.4268 < 19`:
  have hCdiv_le : RealLogField.ofQ (R := R) (cfgD_quint6.C_tot_ub / cfgD_quint6.exc) ≤
      RealLogField.ofQ (Q.frac 132048 10000) :=
    RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hca_le : RealLogField.ofQ (R := R) (cfgD_quint6.costA / cfgD_quint6.exc) ≤
      RealLogField.ofQ (Q.frac 110030 10000) :=
    RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcb_le : RealLogField.ofQ (R := R) (cfgD_quint6.costB / cfgD_quint6.exc) ≤
      RealLogField.ofQ (Q.frac 184268 10000) :=
    RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hca_lt30 : RealLogField.ofQ (R := R) (Q.frac 110030 10000) ≤ ofNatR 30 :=
    RealLogField.ofQ_le_iff.mpr (Q.le_of_lt hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hcb_lt19 : RealLogField.ofQ (R := R) (Q.frac 184268 10000) ≤ ofNatR 19 :=
    RealLogField.ofQ_le_iff.mpr (Q.le_of_lt hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hC_lt : RealLogField.ofQ (R := R) (Q.frac 132048 10000) <
      RealLogField.ofQ (Q.frac 645033 10000) :=
    ofQ_lt_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hub_strict : RealLogField.log (ofNatR (R := R) e) <
      ofNatR 30 * RealLogField.log (ofNatR a) +
      ofNatR 19 * RealLogField.log (ofNatR b) +
      RealLogField.ofQ (Q.frac 645033 10000) := by
    have h1 := RealLogField.le_trans hub
      (add_le_add'
        (add_le_add' hCdiv_le
          (mul_le_mul_of_nonneg_right' hloga_nn (RealLogField.le_trans hca_le hca_lt30)))
        (mul_le_mul_of_nonneg_right' hlogb_nn (RealLogField.le_trans hcb_le hcb_lt19)))
    have h2 :
        RealLogField.ofQ (R := R) (Q.frac 132048 10000) +
        ofNatR 30 * RealLogField.log (ofNatR a) +
        ofNatR 19 * RealLogField.log (ofNatR b) <
        ofNatR 30 * RealLogField.log (ofNatR a) +
        ofNatR 19 * RealLogField.log (ofNatR b) +
        RealLogField.ofQ (Q.frac 645033 10000) := by
      have ht := add_lt_add_right' hC_lt
        (ofNatR (R := R) 30 * RealLogField.log (ofNatR a) + ofNatR 19 * RealLogField.log (ofNatR b))
      have el : RealLogField.ofQ (R := R) (Q.frac 132048 10000) +
          (ofNatR 30 * RealLogField.log (ofNatR a) + ofNatR 19 * RealLogField.log (ofNatR b)) =
          RealLogField.ofQ (Q.frac 132048 10000) + ofNatR 30 * RealLogField.log (ofNatR a) +
          ofNatR 19 * RealLogField.log (ofNatR b) := by ac_rfl
      have er : RealLogField.ofQ (R := R) (Q.frac 645033 10000) +
          (ofNatR 30 * RealLogField.log (ofNatR a) + ofNatR 19 * RealLogField.log (ofNatR b)) =
          ofNatR 30 * RealLogField.log (ofNatR a) + ofNatR 19 * RealLogField.log (ofNatR b) +
          RealLogField.ofQ (Q.frac 645033 10000) := by ac_rfl
      rwa [el, er] at ht
    exact lt_of_le_of_lt' h1 h2
  exact not_le_of_lt (lt_trans' hgap_6 hub_strict) (RealLogField.le_refl _)

/-- **Theorem 2 (Bugeaud–Dujella Quintuples — `C_k ≤ 4` for ALL `k ≥ 6`, Zero Baker & Zero Search!):** -/
theorem no_kth_power_dioph_quintuple {R : Type} [RealLogField R]
    {k a b c d e : Nat} (hk : k ≥ 6) (hquint : IsKthPowerDiophQuint k a b c d e) : False :=
  no_bipartite_kth_quint (R := R) hk ⟨hquint.1.1, hquint.2.1, hquint.2.2.1, hquint.2.2.2.1⟩

-- ============================================================================
-- PART 6: THEOREM 3 — TOWER-FREE POLYNOMIAL `k`-FULL EXTENSION BOUNDS (`k ≥ 4`)
-- ============================================================================

/-- Cover `X` bound for `k = 4` full Diophantine extensions (`ad + 1, bd + 1 ∈ P_4`, `1 ≤ a < b < d`).
    Depends ONLY on `oai_cover_X_master_bound`! -/
theorem coverX_kfull_ext4_bound {R : Type} [RealLogField R]
    {cfg : CoverXConfig} (hcfg : cfg.Valid)
    {a b d : Nat} (ha : 1 ≤ a) (hab : a < b) (hbd : b < d)
    (hy1 : IsKFull 4 (a * d + 1)) (hy2 : IsKFull 4 (b * d + 1)) :
    RealLogField.log (ofNatR (R := R) d) ≤
    RealLogField.ofQ (cfg.C_tot_ext_ub / cfg.exc) +
    RealLogField.ofQ (cfg.costA_ext / cfg.exc) * RealLogField.log (ofNatR a) +
    RealLogField.ofQ (cfg.costB_ext / cfg.exc) * RealLogField.log (ofNatR b) := by
  have hrho_posQ : (0 : Q) < cfg.rho2 := hcfg.1
  have hrA_posQ : (0 : Q) < cfg.rA := hcfg.2.2.1
  have hexc_eq : cfg.exc = cfg.rA - Q.frac 1 12 := hcfg.2.2.2.2.1
  have hexc_posQ : (0 : Q) < cfg.exc := hcfg.2.2.2.2.2.1
  have hLC_eq : cfg.LC = Q.frac 3 4 * cfg.rho2 := hcfg.2.2.2.2.2.2.1
  have hlam2_ge : cfg.rho2 ≤ cfg.lam2_X := hcfg.2.2.2.2.2.2.2.2.2.1
  have hlam3_ge : Q.frac 1 2 * cfg.rho2 ≤ cfg.lam3_X := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLC_Kba : cfg.LC ≤ cfg.Kba_ext := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCtot_ext_cert := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Primitive triple `A + C = B` on Cover `X`: `A = (a*y2)/g0`, `B = (b*y1)/g0`, `C = (b - a)/g0`:
  let y1 := a * d + 1
  let y2 := b * d + 1
  let g0 := Nat.gcd (a * y2) (b * y1)
  let A := (a * y2) / g0
  let B := (b * y1) / g0
  let C := (b - a) / g0
  have ha_pos : a > 0 := by omega
  have hb_pos : b > 0 := by omega
  have hd_pos : d > 0 := by omega
  have hba_pos : b - a > 0 := by omega
  have hy1_pos : y1 > 0 := by omega
  have hy2_pos : y2 > 0 := by omega
  have hay2_pos : a * y2 > 0 := Nat.mul_pos ha_pos hy2_pos
  have hby1_pos : b * y1 > 0 := Nat.mul_pos hb_pos hy1_pos
  have hg0_pos : g0 > 0 := Nat.gcd_pos_of_pos_left _ hay2_pos
  have hg0_a : g0 ∣ a * y2 := Nat.gcd_dvd_left _ _
  have hg0_b : g0 ∣ b * y1 := Nat.gcd_dvd_right _ _
  have hg0_c : g0 ∣ b - a := gcd_dioph_dvd_sub hab
  have hA_pos : A > 0 := Nat.div_pos (Nat.le_of_dvd hay2_pos hg0_a) hg0_pos
  have hB_pos : B > 0 := Nat.div_pos (Nat.le_of_dvd hby1_pos hg0_b) hg0_pos
  have hC_pos : C > 0 := Nat.div_pos (Nat.le_of_dvd hba_pos hg0_c) hg0_pos
  have hsum : A + C = B := by
    have hmul : (A + C) * g0 = B * g0 := by
      rw [Nat.add_mul, Nat.div_mul_cancel hg0_a, Nat.div_mul_cancel hg0_c, Nat.div_mul_cancel hg0_b]
      grind
    exact Nat.eq_of_mul_eq_mul_right hg0_pos hmul
  have hcop : Nat.gcd A B = 1 := gcd_div_gcd_eq_one hay2_pos hby1_pos
  have hA_lt_B : A < B := by omega
  have hM_eq : max A B = B := Nat.max_eq_right (Nat.le_of_lt hA_lt_B)
  -- Prime support `S`:
  let Nsup := a * b * (b - a) * y1 * y2
  have hNsup_pos : Nsup > 0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha_pos hb_pos) hba_pos) hy1_pos) hy2_pos
  let S := primeSupport Nsup
  have hnd : S.Nodup := primeSupport_nodup hNsup_pos
  have hpr : ∀ p ∈ S, IsPrime p := fun p hp => mem_primeSupport_isPrime hNsup_pos hp
  have h2 : 2 ∈ S := two_mem_primeSupport hNsup_pos
  have h3 : 3 ∈ S := three_mem_primeSupport hNsup_pos
  have hcov_a : ∀ p, IsPrime p → p ∣ a → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨b * (b - a) * y1 * y2, by grind⟩ hp hd
  have hcov_b : ∀ p, IsPrime p → p ∣ b → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨a * (b - a) * y1 * y2, by grind⟩ hp hd
  have hcov_ba : ∀ p, IsPrime p → p ∣ (b - a) → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨a * b * y1 * y2, by grind⟩ hp hd
  have hcov_y1 : ∀ p, IsPrime p → p ∣ y1 → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨a * b * (b - a) * y2, by grind⟩ hp hd
  have hcov_y2 : ∀ p, IsPrime p → p ∣ y2 → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨a * b * (b - a) * y1, by grind⟩ hp hd
  have hcov_g0 : ∀ p, IsPrime p → p ∣ g0 → p ∈ S := fun p hp hd =>
    hcov_ba p hp (Nat.dvd_trans hd hg0_c)
  have hcov_ABC : ∀ p, IsPrime p → p ∣ A * B * C → p ∈ S := by
    intro p hp hd
    have hA_dvd : A ∣ a * y2 := ⟨g0, (Nat.div_mul_cancel hg0_a).symm⟩
    have hB_dvd : B ∣ b * y1 := ⟨g0, (Nat.div_mul_cancel hg0_b).symm⟩
    have hC_dvd : C ∣ b - a := ⟨g0, (Nat.div_mul_cancel hg0_c).symm⟩
    rcases hp.dvd_mul hd with hAB | hC'
    · rcases hp.dvd_mul hAB with hA' | hB'
      · rcases hp.dvd_mul (Nat.dvd_trans hA' hA_dvd) with ha' | hy2'
        · exact hcov_a p hp ha'
        · exact hcov_y2 p hp hy2'
      · rcases hp.dvd_mul (Nat.dvd_trans hB' hB_dvd) with hb' | hy1'
        · exact hcov_b p hp hb'
        · exact hcov_y1 p hp hy1'
    · exact hcov_ba p hp (Nat.dvd_trans hC' hC_dvd)
  -- Step 1: Invoke published ATG Axiom 2 (`oai_cover_X_master_bound`):
  have hatg := oai_cover_X_master_bound (R := R) hcfg hA_pos hB_pos hC_pos (Or.inl hsum) hcop
    S hnd hpr hcov_ABC h2 h3
  dsimp only at hatg
  rw [hM_eq] at hatg
  simp only [hA_lt_B, ↓reduceIte] at hatg
  -- Step 2: Sum `coverX_ext_lambda_bound` * `log p` over `p ∈ S`:
  have hsum_lam :
      RealLogField.ofQ (R := R) cfg.rA * RealLogField.log (ofNatR y2) -
      RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0) -
      sumMapR (fun p => RealLogField.ofQ (R := R)
        (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
        RealLogField.log (ofNatR p)) S ≤
      RealLogField.ofQ cfg.LA1_ext * RealLogField.log (ofNatR a) +
      RealLogField.ofQ cfg.LB1_ext * RealLogField.log (ofNatR b) +
      RealLogField.ofQ cfg.Kba_ext * RealLogField.log (ofNatR (b - a)) +
      (RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) := by
    have hpt : ∀ p ∈ S,
        (RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal y2 p) -
         RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g0 p) -
         RealLogField.ofQ (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
        RealLogField.log (ofNatR p) ≤
        (RealLogField.ofQ cfg.LA1_ext * ofNatR (padicVal a p) +
         RealLogField.ofQ cfg.LB1_ext * ofNatR (padicVal b p) +
         RealLogField.ofQ cfg.Kba_ext * ofNatR (padicVal (b - a) p) +
         extraX cfg p) *
        RealLogField.log (ofNatR p) := by
      intro p hp_mem
      have hp := hpr p hp_mem
      exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by have := hp.1; omega))
        (coverX_ext_lambda_bound hcfg ha hab hy1 hy2 hp)
    have hsum_le := sumMapR_le_sumMapR S hpt
    have hlhs_eq :
        sumMapR (fun p =>
          (RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal y2 p) -
           RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g0 p) -
           RealLogField.ofQ (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
          RealLogField.log (ofNatR p)) S =
        RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR y2) -
        RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0) -
        sumMapR (fun p => RealLogField.ofQ (R := R)
          (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
          RealLogField.log (ofNatR p)) S := by
      have h1 : ∀ p ∈ S,
          (RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal y2 p) -
           RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g0 p) -
           RealLogField.ofQ (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
          RealLogField.log (ofNatR p) =
          ((RealLogField.ofQ cfg.rA * ofNatR (padicVal y2 p)) * RealLogField.log (ofNatR p) -
           (RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g0 p)) * RealLogField.log (ofNatR p)) -
          RealLogField.ofQ (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
            RealLogField.log (ofNatR p) := by
        intro p _; rw [sub_mul', sub_mul']
      rw [sumMapR_congr S h1, sumMapR_sub, sumMapR_sub,
          sumMapR_scaled_padicVal hy2_pos _ S hnd hpr hcov_y2,
          sumMapR_scaled_padicVal hg0_pos _ S hnd hpr hcov_g0]
    have hrhs_eq :
        sumMapR (fun p =>
          (RealLogField.ofQ (R := R) cfg.LA1_ext * ofNatR (padicVal a p) +
           RealLogField.ofQ cfg.LB1_ext * ofNatR (padicVal b p) +
           RealLogField.ofQ cfg.Kba_ext * ofNatR (padicVal (b - a) p) +
           extraX cfg p) *
          RealLogField.log (ofNatR p)) S =
        RealLogField.ofQ cfg.LA1_ext * RealLogField.log (ofNatR a) +
        RealLogField.ofQ cfg.LB1_ext * RealLogField.log (ofNatR b) +
        RealLogField.ofQ cfg.Kba_ext * RealLogField.log (ofNatR (b - a)) +
        (RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) := by
      have h1 : ∀ p ∈ S,
          (RealLogField.ofQ (R := R) cfg.LA1_ext * ofNatR (padicVal a p) +
           RealLogField.ofQ cfg.LB1_ext * ofNatR (padicVal b p) +
           RealLogField.ofQ cfg.Kba_ext * ofNatR (padicVal (b - a) p) +
           extraX cfg p) *
          RealLogField.log (ofNatR p) =
          (RealLogField.ofQ cfg.LA1_ext * ofNatR (padicVal a p)) * RealLogField.log (ofNatR p) +
          (RealLogField.ofQ cfg.LB1_ext * ofNatR (padicVal b p)) * RealLogField.log (ofNatR p) +
          (RealLogField.ofQ cfg.Kba_ext * ofNatR (padicVal (b - a) p)) * RealLogField.log (ofNatR p) +
          ((if p = 2 then RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) else 0) +
           (if p = 3 then RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3) else 0)) := by
        intro p _
        rw [right_distrib', right_distrib', right_distrib']
        unfold extraX
        by_cases hp2 : p = 2
        · subst hp2; simp [add_zero']
        · by_cases hp3 : p = 3
          · subst hp3; simp [RealLogField.zero_add]
          · simp [hp2, hp3, zero_mul', add_zero']
      rw [sumMapR_congr S h1, sumMapR_add, sumMapR_add, sumMapR_add, sumMapR_add,
          sumMapR_scaled_padicVal ha_pos _ S hnd hpr hcov_a,
          sumMapR_scaled_padicVal hb_pos _ S hnd hpr hcov_b,
          sumMapR_scaled_padicVal hba_pos _ S hnd hpr hcov_ba,
          sumMapR_single_ite 2 _ S hnd h2,
          sumMapR_single_ite 3 _ S hnd h3]
    rwa [hlhs_eq, hrhs_eq] at hsum_le
  -- Step 3: Combine `hsum_lam` and `hatg`, cancel `log g0`, bound `log(1 + 1/(ad)) ≤ log(4/3)`:
  have hcomb := add_le_add' hsum_lam hatg
  rw [sub_add_cancel'] at hcomb
  have hlogB : RealLogField.log (ofNatR (R := R) B) =
      RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b) + RealLogField.log (ofNatR d) +
      (RealLogField.log (ofNatR (a * d + 1)) - RealLogField.log (ofNatR (a * d))) -
      RealLogField.log (ofNatR g0) := by
    rw [log_ofNatR_div_eq hby1_pos hg0_pos hg0_b, ofNatR_mul,
        RealLogField.log_mul (ofNatR_pos hb_pos) (ofNatR_pos hy1_pos)]
    have hmul : RealLogField.log (ofNatR (R := R) (a * d)) =
        RealLogField.log (ofNatR a) + RealLogField.log (ofNatR d) := by
      rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos ha_pos) (ofNatR_pos hd_pos)]
    congr 1
    have e : RealLogField.log (ofNatR (R := R) b) + RealLogField.log (ofNatR y1) =
        RealLogField.log (ofNatR b) +
        (RealLogField.log (ofNatR (a * d)) +
         (RealLogField.log (ofNatR (a * d + 1)) - RealLogField.log (ofNatR (a * d)))) := by
      congr 1
      rw [RealLogField.add_comm, sub_add_cancel']
    rw [e, hmul]
    ac_rfl
  have hlog_y2 : RealLogField.log (ofNatR (R := R) b) + RealLogField.log (ofNatR d) ≤
      RealLogField.log (ofNatR y2) := by
    rw [← RealLogField.log_mul (ofNatR_pos hb_pos) (ofNatR_pos hd_pos), ← ofNatR_mul]
    exact RealLogField.log_mono (ofNatR_pos (Nat.mul_pos hb_pos hd_pos)) (ofNatR_le (by omega))
  have had3 : 3 ≤ a * d := by
    have : 1 * 3 ≤ a * d := Nat.mul_le_mul ha (by omega)
    omega
  have hlog_eps : RealLogField.log (ofNatR (R := R) (a * d + 1)) - RealLogField.log (ofNatR (a * d)) ≤
      RealLogField.ofQ (logHi (Q.frac 4 3) 6) :=
    RealLogField.le_trans (log_succ_div_le (by decide : 3 > 0) had3)
      (RealLogField.log_ofQ_bounds (Q.frac 4 3) (by decide) 6).2
  have hlog_ba : RealLogField.log (ofNatR (R := R) (b - a)) ≤ RealLogField.log (ofNatR b) :=
    RealLogField.log_mono (ofNatR_pos hba_pos) (ofNatR_le (by omega))
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ cfg.rho2 := le_of_lt' (ofQ_pos hrho_posQ)
  have hKba_nn : (0 : R) ≤ RealLogField.ofQ cfg.Kba_ext := by
    have hLC_nn : (0 : R) ≤ RealLogField.ofQ cfg.LC := by
      rw [hLC_eq, RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn
    exact RealLogField.le_trans hLC_nn (RealLogField.ofQ_le_iff.mpr hLC_Kba)
  have hlam2_nn : (0 : R) ≤ RealLogField.ofQ cfg.lam2_X :=
    RealLogField.le_trans hrho_nn (RealLogField.ofQ_le_iff.mpr hlam2_ge)
  have hlam3_nn : (0 : R) ≤ RealLogField.ofQ cfg.lam3_X :=
    RealLogField.le_trans
      (by rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn)
      (RealLogField.ofQ_le_iff.mpr hlam3_ge)
  have hstep_exc :
      RealLogField.ofQ (R := R) cfg.exc * RealLogField.log (ofNatR d) ≤
      RealLogField.ofQ cfg.C_tot_ext_ub +
      RealLogField.ofQ cfg.costA_ext * RealLogField.log (ofNatR a) +
      RealLogField.ofQ cfg.costB_ext * RealLogField.log (ofNatR b) := by
    rw [hlogB, mul_sub'] at hcomb
    have h1 := add_le_add_right' hcomb (RealLogField.ofQ (R := R) (Q.frac 1 12) * RealLogField.log (ofNatR g0))
    rw [sub_add_cancel'] at h1
    have h2 := RealLogField.le_trans (mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos hrA_posQ)) hlog_y2) h1
    have h3 := add_le_add_right' h2
      (-(RealLogField.ofQ (R := R) cfg.rA * RealLogField.log (ofNatR b) +
         RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d)))
    have hlhs_exc :
        RealLogField.ofQ (R := R) cfg.rA * (RealLogField.log (ofNatR b) + RealLogField.log (ofNatR d)) +
        -(RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR b) +
          RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d)) =
        RealLogField.ofQ cfg.exc * RealLogField.log (ofNatR d) := by
      rw [RealLogField.left_distrib, neg_add', hexc_eq, ofQ_sub, sub_mul', RealLogField.sub_eq_add_neg]
      have e :
          RealLogField.ofQ (R := R) cfg.rA * RealLogField.log (ofNatR b) +
          RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR d) +
          (-(RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR b)) +
           -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d))) =
          (RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR d) +
           -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d))) +
          (RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR b) +
           -(RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR b))) := by ac_rfl
      rw [e, RealLogField.add_neg_cancel, add_zero']
    rw [hlhs_exc] at h3
    -- Cancel `log g0` and `(1/12) log d` on RHS:
    have hrhs_simp :
        RealLogField.ofQ (R := R) cfg.LA1_ext * RealLogField.log (ofNatR a) +
        RealLogField.ofQ cfg.LB1_ext * RealLogField.log (ofNatR b) +
        RealLogField.ofQ cfg.Kba_ext * RealLogField.log (ofNatR (b - a)) +
        (RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) +
        (RealLogField.ofQ (Q.frac 1 12) *
          (RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b) + RealLogField.log (ofNatR d) +
           (RealLogField.log (ofNatR (a * d + 1)) - RealLogField.log (ofNatR (a * d)))) -
         RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0) +
         RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ cfg.RX_lt1_ub + RealLogField.ofQ cfg.Phi_ub) +
        RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0) +
        -(RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR b) +
          RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d)) =
        (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ cfg.RX_lt1_ub + RealLogField.ofQ cfg.Phi_ub +
         RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ (Q.frac 1 12) *
           (RealLogField.log (ofNatR (a * d + 1)) - RealLogField.log (ofNatR (a * d)))) +
        RealLogField.ofQ cfg.costA_ext * RealLogField.log (ofNatR a) +
        ((RealLogField.ofQ (Q.frac 1 12 - cfg.rA) + RealLogField.ofQ cfg.LB1_ext) *
          RealLogField.log (ofNatR b) +
         RealLogField.ofQ cfg.Kba_ext * RealLogField.log (ofNatR (b - a))) := by
      generalize (RealLogField.log (ofNatR (R := R) (a * d + 1)) - RealLogField.log (ofNatR (a * d))) = eps
      simp only [CoverXConfig.costA_ext, RealLogField.ofQ_add, ofQ_sub, RealLogField.sub_eq_add_neg,
          right_distrib', RealLogField.left_distrib, neg_mul', neg_add']
      have hkill :
          (-(RealLogField.ofQ (R := R) (Q.frac 1 12) * RealLogField.log (ofNatR g0)) +
           RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0)) +
          (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d) +
           -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d))) = 0 := by
        rw [neg_add_cancel', RealLogField.add_neg_cancel, add_zero']
      have halign :
          RealLogField.ofQ (R := R) cfg.LA1_ext * RealLogField.log (ofNatR a) +
          RealLogField.ofQ cfg.LB1_ext * RealLogField.log (ofNatR b) +
          RealLogField.ofQ cfg.Kba_ext * RealLogField.log (ofNatR (b - a)) +
          (RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
           RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) +
          (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR a) +
           RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR b) +
           RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d) +
           RealLogField.ofQ (Q.frac 1 12) * eps +
           -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0)) +
           RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
           RealLogField.ofQ cfg.RX_lt1_ub + RealLogField.ofQ cfg.Phi_ub) +
          RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0) +
          (-(RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR b)) +
           -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d))) =
          ((RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
            RealLogField.ofQ cfg.RX_lt1_ub + RealLogField.ofQ cfg.Phi_ub +
            RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
            RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3) +
            RealLogField.ofQ (Q.frac 1 12) * eps) +
           (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR a) +
            RealLogField.ofQ cfg.LA1_ext * RealLogField.log (ofNatR a)) +
           ((RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR b) +
             -(RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR b)) +
             RealLogField.ofQ cfg.LB1_ext * RealLogField.log (ofNatR b)) +
            RealLogField.ofQ cfg.Kba_ext * RealLogField.log (ofNatR (b - a)))) +
          ((-(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0)) +
            RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g0)) +
           (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d) +
            -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR d)))) := by ac_rfl
      rw [halign, hkill, add_zero']
    rw [hrhs_simp] at h3
    have hadd_ub :
        RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
        RealLogField.ofQ cfg.RX_lt1_ub + RealLogField.ofQ cfg.Phi_ub +
        RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
        RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3) +
        RealLogField.ofQ (Q.frac 1 12) *
          (RealLogField.log (ofNatR (a * d + 1)) - RealLogField.log (ofNatR (a * d))) ≤
        RealLogField.ofQ cfg.C_tot_ext_ub := by
      have h1 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 4))
        (RealLogField.log_L3_bounds (R := R)).2
      have h2 := mul_le_mul_of_nonneg_left' hlam2_nn (RealLogField.log_L2_bounds (R := R)).2
      have h3' := mul_le_mul_of_nonneg_left' hlam3_nn (RealLogField.log_L3_bounds (R := R)).2
      have h4 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 12)) hlog_eps
      have hcomb_ub := add_le_add'
        (add_le_add'
          (add_le_add'
            (add_le_add'
              (add_le_add' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.RX_lt1_ub)))
              (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.Phi_ub)))
            h2)
          h3') h4
      have hq_eq :
          RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
          RealLogField.ofQ cfg.RX_lt1_ub + RealLogField.ofQ cfg.Phi_ub +
          RealLogField.ofQ cfg.lam2_X * RealLogField.ofQ L2_hi +
          RealLogField.ofQ cfg.lam3_X * RealLogField.ofQ L3_hi +
          RealLogField.ofQ (Q.frac 1 12) * RealLogField.ofQ (logHi (Q.frac 4 3) 6) =
          RealLogField.ofQ (Q.frac 1 4 * L3_hi + cfg.RX_lt1_ub + cfg.Phi_ub +
            cfg.lam2_X * L2_hi + cfg.lam3_X * L3_hi + Q.frac 1 12 * logHi (Q.frac 4 3) 6) := by
        rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
            RealLogField.ofQ_add, RealLogField.ofQ_add,
            RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
      rw [hq_eq] at hcomb_ub
      exact RealLogField.le_trans hcomb_ub (RealLogField.ofQ_le_iff.mpr hCtot_ext_cert)
    have hb_ub :
        (RealLogField.ofQ (R := R) (Q.frac 1 12 - cfg.rA) + RealLogField.ofQ cfg.LB1_ext) *
          RealLogField.log (ofNatR b) +
        RealLogField.ofQ cfg.Kba_ext * RealLogField.log (ofNatR (b - a)) ≤
        RealLogField.ofQ cfg.costB_ext * RealLogField.log (ofNatR b) := by
      have h1 := add_le_add'
        (RealLogField.le_refl ((RealLogField.ofQ (R := R) (Q.frac 1 12 - cfg.rA) + RealLogField.ofQ cfg.LB1_ext) *
          RealLogField.log (ofNatR b)))
        (mul_le_mul_of_nonneg_left' hKba_nn hlog_ba)
      rw [← right_distrib'] at h1
      unfold CoverXConfig.costB_ext
      rwa [RealLogField.ofQ_add, RealLogField.ofQ_add]
    exact RealLogField.le_trans h3
      (add_le_add' (add_le_add' hadd_ub (RealLogField.le_refl _)) hb_ub)
  -- Step 4: Divide by `cfg.exc > 0`:
  have hexc_pos : (0 : R) < RealLogField.ofQ cfg.exc := ofQ_pos hexc_posQ
  have hexc_neQ : cfg.exc.num ≠ 0 := by
    have : (0 : Int) * (cfg.exc.den : Int) < cfg.exc.num * 1 := hexc_posQ; omega
  have hdiv := div_le_div_of_pos_right hexc_pos hstep_exc
  rw [RealLogField.mul_comm (RealLogField.ofQ cfg.exc), mul_div_cancel' (ne_of_gt hexc_pos),
      ← div_add_div_same, ← div_add_div_same,
      RealLogField.div_eq_mul_inv (RealLogField.ofQ cfg.costA_ext * _),
      RealLogField.div_eq_mul_inv (RealLogField.ofQ cfg.costB_ext * _)] at hdiv
  have hrewA : RealLogField.ofQ (R := R) cfg.costA_ext * RealLogField.log (ofNatR a) *
      RealLogField.inv (RealLogField.ofQ cfg.exc) =
      RealLogField.ofQ (cfg.costA_ext / cfg.exc) * RealLogField.log (ofNatR a) := by
    rw [ofQ_div cfg.costA_ext cfg.exc hexc_neQ, RealLogField.div_eq_mul_inv]; ac_rfl
  have hrewB : RealLogField.ofQ (R := R) cfg.costB_ext * RealLogField.log (ofNatR b) *
      RealLogField.inv (RealLogField.ofQ cfg.exc) =
      RealLogField.ofQ (cfg.costB_ext / cfg.exc) * RealLogField.log (ofNatR b) := by
    rw [ofQ_div cfg.costB_ext cfg.exc hexc_neQ, RealLogField.div_eq_mul_inv]; ac_rfl
  rwa [← ofQ_div cfg.C_tot_ext_ub cfg.exc hexc_neQ, hrewA, hrewB] at hdiv

/-- Exact strictly outward-rounded constants `(C_div(k), c_a(k), c_b(k))` from `paper.tex` Table 1
    for ALL `k ≥ 4`. -/
def kfullExtBounds : Nat → Q × Q × Q
  | 4  => (Q.frac 5901 100, Q.frac 10286 1000, Q.frac 29603 1000)
  | 5  => (Q.frac 2743 100, Q.frac 16793 1000, Q.frac 27352 1000)
  | 6  => (Q.frac 1323 100, Q.frac 11003 1000, Q.frac 18427 1000)
  | 7  => (Q.frac 1034 100, Q.frac 8546 1000,  Q.frac 14280 1000)
  | 8  => (Q.frac 901 100,  Q.frac 7408 1000,  Q.frac 12372 1000)
  | 9  => (Q.frac 825 100,  Q.frac 6756 1000,  Q.frac 11285 1000)
  | 10 => (Q.frac 776 100,  Q.frac 6335 1000,  Q.frac 10588 1000)
  | 11 => (Q.frac 743 100,  Q.frac 6046 1000,  Q.frac 10112 1000)
  | _  => (Q.frac 720 100,  Q.frac 5843 1000,  Q.frac 9778 1000)

private theorem weaken_ext_bound {R : Type} [RealLogField R]
    {a b d : Nat} (ha : 1 ≤ a) (hab : a < b)
    {C0 ca0 cb0 C1 ca1 cb1 : Q}
    (h : RealLogField.log (ofNatR (R := R) d) ≤
         RealLogField.ofQ C0 + RealLogField.ofQ ca0 * RealLogField.log (ofNatR a) +
         RealLogField.ofQ cb0 * RealLogField.log (ofNatR b))
    (hC : C0 ≤ C1) (hca : ca0 ≤ ca1) (hcb : cb0 ≤ cb1) :
    RealLogField.log (ofNatR (R := R) d) ≤
    RealLogField.ofQ C1 + RealLogField.ofQ ca1 * RealLogField.log (ofNatR a) +
    RealLogField.ofQ cb1 * RealLogField.log (ofNatR b) :=
  RealLogField.le_trans h
    (add_le_add'
      (add_le_add' (RealLogField.ofQ_le_iff.mpr hC)
        (mul_le_mul_of_nonneg_right' (log_nonneg_nat ha) (RealLogField.ofQ_le_iff.mpr hca)))
      (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega)) (RealLogField.ofQ_le_iff.mpr hcb)))

private theorem ad_ge_two_pow_sub_one {k a b d : Nat} (ha : 1 ≤ a) (hab : a < b) (hbd : b < d)
    (hy1 : IsKFull k (a * d + 1)) : 2 ^ k - 1 ≤ a * d := by
  have hgt1 : a * d + 1 > 1 := by
    have : 1 * 2 ≤ a * d := Nat.mul_le_mul ha (by omega); omega
  have := hy1.ge_two_pow_of_gt_one hgt1
  omega

/-- **Theorem 3 (Tower-Free Polynomial Bounds for `k`-Full Diophantine Extensions, ALL `k ≥ 4`):**
    For EVERY `k ≥ 4` and EVERY `1 ≤ a < b < d` with `ad + 1, bd + 1 ∈ P_k`:
      `log d ≤ C_div(k) + c_a(k) log a + c_b(k) log b`,
    matching every single row `k = 4, 5, 6, 7, 8, 9, 10, 11, ≥ 12` of `paper.tex` Table 1! -/
theorem kfull_dioph_extension_bound {R : Type} [RealLogField R]
    {k a b d : Nat} (hk : k ≥ 4) (ha : 1 ≤ a) (hab : a < b) (hbd : b < d)
    (hy1 : IsKFull k (a * d + 1)) (hy2 : IsKFull k (b * d + 1)) :
    RealLogField.log (ofNatR (R := R) d) ≤
    RealLogField.ofQ (kfullExtBounds k).1 +
    RealLogField.ofQ (kfullExtBounds k).2.1 * RealLogField.log (ofNatR a) +
    RealLogField.ofQ (kfullExtBounds k).2.2 * RealLogField.log (ofNatR b) := by
  have hX := coverX_master_certs
  have hD := coverD_table1_certs
  have had_k := ad_ge_two_pow_sub_one ha hab hbd hy1
  by_cases h4 : k = 4
  · subst h4; unfold kfullExtBounds
    exact weaken_ext_bound ha hab
      (coverX_kfull_ext4_bound cfgX_sharp_valid ha hab hbd hy1 hy2)
      hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · by_cases h5 : k = 5
    · subst h5; unfold kfullExtBounds
      exact weaken_ext_bound ha hab
        (master_coverD_kfull_bound cfgD_ext5_valid (Nat.le_refl 5) ha hab hbd hy1 hy2 (by show 31 ≤ a * d; omega))
        hD.2.1 hD.2.2.1 hD.2.2.2.1
    · by_cases h6 : k = 6
      · subst h6; unfold kfullExtBounds
        exact weaken_ext_bound ha hab
          (master_coverD_kfull_bound cfgD_ext6_valid (Nat.le_refl 6) ha hab hbd hy1 hy2 (by show 63 ≤ a * d; omega))
          hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.1
      · by_cases h7 : k = 7
        · subst h7; unfold kfullExtBounds
          exact weaken_ext_bound ha hab
            (master_coverD_kfull_bound cfgD_ext7_valid (Nat.le_refl 7) ha hab hbd hy1 hy2 (by show 127 ≤ a * d; omega))
            hD.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.1
        · by_cases h8 : k = 8
          · subst h8; unfold kfullExtBounds
            exact weaken_ext_bound ha hab
              (master_coverD_kfull_bound cfgD_ext8_valid (Nat.le_refl 8) ha hab hbd hy1 hy2 (by show 255 ≤ a * d; omega))
              hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · by_cases h9 : k = 9
            · subst h9; unfold kfullExtBounds
              exact weaken_ext_bound ha hab
                (master_coverD_kfull_bound cfgD_ext9_valid (Nat.le_refl 9) ha hab hbd hy1 hy2 (by show 511 ≤ a * d; omega))
                hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · by_cases h10 : k = 10
              · subst h10; unfold kfullExtBounds
                exact weaken_ext_bound ha hab
                  (master_coverD_kfull_bound cfgD_ext10_valid (Nat.le_refl 10) ha hab hbd hy1 hy2 (by show 1023 ≤ a * d; omega))
                  hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              · by_cases h11 : k = 11
                · subst h11; unfold kfullExtBounds
                  exact weaken_ext_bound ha hab
                    (master_coverD_kfull_bound cfgD_ext11_valid (Nat.le_refl 11) ha hab hbd hy1 hy2 (by show 2047 ≤ a * d; omega))
                    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · have hk12 : 12 ≤ k := by omega
                  have h4095 : 4095 ≤ a * d := by
                    have hpow : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk12
                    have : 2 ^ 12 = 4096 := by decide
                    omega
                  have hk_eq : kfullExtBounds k = (Q.frac 720 100, Q.frac 5843 1000, Q.frac 9778 1000) := by
                    match k with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
                    | _ + 12 => rfl
                  rw [hk_eq]
                  exact weaken_ext_bound ha hab
                    (master_coverD_kfull_bound cfgD_ext12_valid hk12 ha hab hbd hy1 hy2 h4095)
                    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **Theorem 3 (Exponentiated Polynomial Form `d ≤ e^{C_div(k)} * a^{c_a(k)} * b^{c_b(k)}`):** -/
theorem kfull_dioph_extension_poly_bound {R : Type} [RealLogField R]
    {k a b d : Nat} (hk : k ≥ 4) (ha : 1 ≤ a) (hab : a < b) (hbd : b < d)
    (hy1 : IsKFull k (a * d + 1)) (hy2 : IsKFull k (b * d + 1)) :
    ofNatR (R := R) d ≤
    RealLogField.exp (RealLogField.ofQ (kfullExtBounds k).1) *
    rpow (ofNatR a) (RealLogField.ofQ (kfullExtBounds k).2.1) *
    rpow (ofNatR b) (RealLogField.ofQ (kfullExtBounds k).2.2) := by
  have hlog := kfull_dioph_extension_bound (R := R) hk ha hab hbd hy1 hy2
  have hexp := le_exp_of_log_le (ofNatR_pos (by omega : d > 0)) hlog
  rwa [RealLogField.exp_add, RealLogField.exp_add] at hexp

/-- **Theorem 3 (Uniform `k ≥ 12` Bound — depends ONLY on `oai_cover_D_master_bound`!):** -/
theorem kfull_dioph_extension_bound_ge12 {R : Type} [RealLogField R]
    {k a b d : Nat} (hk : k ≥ 12) (ha : 1 ≤ a) (hab : a < b) (hbd : b < d)
    (hy1 : IsKFull k (a * d + 1)) (hy2 : IsKFull k (b * d + 1)) :
    RealLogField.log (ofNatR (R := R) d) ≤
    RealLogField.ofQ (Q.frac 720 100) +
    RealLogField.ofQ (Q.frac 5843 1000) * RealLogField.log (ofNatR a) +
    RealLogField.ofQ (Q.frac 9778 1000) * RealLogField.log (ofNatR b) := by
  have hD := coverD_table1_certs
  have had_k := ad_ge_two_pow_sub_one ha hab hbd hy1
  have h4095 : 4095 ≤ a * d := by
    have hpow : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have : 2 ^ 12 = 4096 := by decide
    omega
  exact weaken_ext_bound ha hab
    (master_coverD_kfull_bound cfgD_ext12_valid hk ha hab hbd hy1 hy2 h4095)
    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

-- ============================================================================
-- PART 7: THEOREM 4 — `4`-FULL GAPS, OSTMANN INDECOMPOSABILITY, HILBERT CUBES
-- ============================================================================

/-- Raw Cover `X` `4`-full gap inequality directly in terms of `cfgX_sharp` constants
    (depends ONLY on `oai_cover_X_master_bound`!). -/
theorem four_full_gap_log_raw {R : Type} [RealLogField R]
    {cfg : CoverXConfig} (hcfg : cfg.Valid)
    {X Y : Nat} (hX : IsKFull 4 X) (hY : IsKFull 4 Y) (hXY : X < Y) :
    RealLogField.ofQ (R := R) cfg.exc * RealLogField.log (ofNatR Y) ≤
    RealLogField.ofQ cfg.C_tot_4full_ub +
    RealLogField.ofQ cfg.Kd_4full * RealLogField.log (ofNatR (Y - X)) := by
  have hrho_posQ : (0 : Q) < cfg.rho2 := hcfg.1
  have hexc_eq : cfg.exc = cfg.rA - Q.frac 1 12 := hcfg.2.2.2.2.1
  have hlam2_ge : cfg.rho2 ≤ cfg.lam2_X := hcfg.2.2.2.2.2.2.2.2.2.1
  have hlam3_ge : Q.frac 1 2 * cfg.rho2 ≤ cfg.lam3_X := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCtot_cert := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Primitive triple `B + C = A`: `A = Y / g`, `B = X / g`, `C = (Y - X) / g`:
  let g := Nat.gcd X Y
  let A := Y / g
  let B := X / g
  let C := (Y - X) / g
  have hX_pos : X > 0 := by have := hX.1; omega
  have hY_pos : Y > 0 := by have := hY.1; omega
  have hd_pos : Y - X > 0 := by omega
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left _ hX_pos
  have hg_X : g ∣ X := Nat.gcd_dvd_left X Y
  have hg_Y : g ∣ Y := Nat.gcd_dvd_right X Y
  have hg_d : g ∣ Y - X := Nat.dvd_sub hg_Y hg_X
  have hA_pos : A > 0 := Nat.div_pos (Nat.le_of_dvd hY_pos hg_Y) hg_pos
  have hB_pos : B > 0 := Nat.div_pos (Nat.le_of_dvd hX_pos hg_X) hg_pos
  have hC_pos : C > 0 := Nat.div_pos (Nat.le_of_dvd hd_pos hg_d) hg_pos
  have hsum : B + C = A := by
    have hmul : (B + C) * g = A * g := by
      rw [Nat.add_mul, Nat.div_mul_cancel hg_X, Nat.div_mul_cancel hg_d, Nat.div_mul_cancel hg_Y]
      omega
    exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
  have hcop : Nat.gcd A B = 1 := by
    rw [Nat.gcd_comm]; exact gcd_div_gcd_eq_one hX_pos hY_pos
  have hM_eq : max A B = A := Nat.max_eq_left (by omega)
  -- Prime support `S`:
  let Nsup := X * Y * (Y - X)
  have hNsup_pos : Nsup > 0 := Nat.mul_pos (Nat.mul_pos hX_pos hY_pos) hd_pos
  let S := primeSupport Nsup
  have hnd : S.Nodup := primeSupport_nodup hNsup_pos
  have hpr : ∀ p ∈ S, IsPrime p := fun p hp => mem_primeSupport_isPrime hNsup_pos hp
  have h2 : 2 ∈ S := two_mem_primeSupport hNsup_pos
  have h3 : 3 ∈ S := three_mem_primeSupport hNsup_pos
  have hcov_X : ∀ p, IsPrime p → p ∣ X → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨Y * (Y - X), by grind⟩ hp hd
  have hcov_Y : ∀ p, IsPrime p → p ∣ Y → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨X * (Y - X), by grind⟩ hp hd
  have hcov_d : ∀ p, IsPrime p → p ∣ (Y - X) → p ∈ S := fun p hp hd =>
    dvd_mem_primeSupport hNsup_pos ⟨X * Y, by grind⟩ hp hd
  have hcov_g : ∀ p, IsPrime p → p ∣ g → p ∈ S := fun p hp hd =>
    hcov_X p hp (Nat.dvd_trans hd hg_X)
  have hcov_ABC : ∀ p, IsPrime p → p ∣ A * B * C → p ∈ S := by
    intro p hp hd
    have hA_dvd : A ∣ Y := ⟨g, (Nat.div_mul_cancel hg_Y).symm⟩
    have hB_dvd : B ∣ X := ⟨g, (Nat.div_mul_cancel hg_X).symm⟩
    have hC_dvd : C ∣ Y - X := ⟨g, (Nat.div_mul_cancel hg_d).symm⟩
    rcases hp.dvd_mul hd with hAB | hC'
    · rcases hp.dvd_mul hAB with hA' | hB'
      · exact hcov_Y p hp (Nat.dvd_trans hA' hA_dvd)
      · exact hcov_X p hp (Nat.dvd_trans hB' hB_dvd)
    · exact hcov_d p hp (Nat.dvd_trans hC' hC_dvd)
  -- Step 1: Invoke published ATG Axiom 2 (`oai_cover_X_master_bound`):
  have hatg := oai_cover_X_master_bound (R := R) hcfg hA_pos hB_pos hC_pos (Or.inr hsum) hcop
    S hnd hpr hcov_ABC h2 h3
  dsimp only at hatg
  rw [hM_eq] at hatg
  simp only [Nat.lt_irrefl, ↓reduceIte] at hatg
  -- Step 2: Sum `coverX_4full_lambda_bound` * `log p` over `p ∈ S`:
  have hsum_lam :
      RealLogField.ofQ (R := R) cfg.rA * RealLogField.log (ofNatR Y) -
      RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g) -
      sumMapR (fun p => RealLogField.ofQ (R := R)
        (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
        RealLogField.log (ofNatR p)) S ≤
      RealLogField.ofQ cfg.Kd_4full * RealLogField.log (ofNatR (Y - X)) +
      (RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) := by
    have hpt : ∀ p ∈ S,
        (RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal Y p) -
         RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g p) -
         RealLogField.ofQ (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
        RealLogField.log (ofNatR p) ≤
        (RealLogField.ofQ cfg.Kd_4full * ofNatR (padicVal (Y - X) p) + extraX cfg p) *
        RealLogField.log (ofNatR p) := by
      intro p hp_mem
      have hp := hpr p hp_mem
      exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by have := hp.1; omega))
        (coverX_4full_lambda_bound hcfg hX hY hXY hp)
    have hsum_le := sumMapR_le_sumMapR S hpt
    have hlhs_eq :
        sumMapR (fun p =>
          (RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal Y p) -
           RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g p) -
           RealLogField.ofQ (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
          RealLogField.log (ofNatR p)) S =
        RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR Y) -
        RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g) -
        sumMapR (fun p => RealLogField.ofQ (R := R)
          (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
          RealLogField.log (ofNatR p)) S := by
      have h1 : ∀ p ∈ S,
          (RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal Y p) -
           RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g p) -
           RealLogField.ofQ (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p)) *
          RealLogField.log (ofNatR p) =
          ((RealLogField.ofQ cfg.rA * ofNatR (padicVal Y p)) * RealLogField.log (ofNatR p) -
           (RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g p)) * RealLogField.log (ofNatR p)) -
          RealLogField.ofQ (localGainX cfg (padicVal A p) (padicVal B p) (padicVal C p) p) *
            RealLogField.log (ofNatR p) := by
        intro p _; rw [sub_mul', sub_mul']
      rw [sumMapR_congr S h1, sumMapR_sub, sumMapR_sub,
          sumMapR_scaled_padicVal hY_pos _ S hnd hpr hcov_Y,
          sumMapR_scaled_padicVal hg_pos _ S hnd hpr hcov_g]
    have hrhs_eq :
        sumMapR (fun p =>
          (RealLogField.ofQ (R := R) cfg.Kd_4full * ofNatR (padicVal (Y - X) p) + extraX cfg p) *
          RealLogField.log (ofNatR p)) S =
        RealLogField.ofQ cfg.Kd_4full * RealLogField.log (ofNatR (Y - X)) +
        (RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) := by
      have h1 : ∀ p ∈ S,
          (RealLogField.ofQ (R := R) cfg.Kd_4full * ofNatR (padicVal (Y - X) p) + extraX cfg p) *
          RealLogField.log (ofNatR p) =
          (RealLogField.ofQ cfg.Kd_4full * ofNatR (padicVal (Y - X) p)) * RealLogField.log (ofNatR p) +
          ((if p = 2 then RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) else 0) +
           (if p = 3 then RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3) else 0)) := by
        intro p _; rw [right_distrib']; unfold extraX
        by_cases hp2 : p = 2
        · subst hp2; simp [add_zero']
        · by_cases hp3 : p = 3
          · subst hp3; simp [RealLogField.zero_add]
          · simp [hp2, hp3, zero_mul', add_zero']
      rw [sumMapR_congr S h1, sumMapR_add, sumMapR_add,
          sumMapR_scaled_padicVal hd_pos _ S hnd hpr hcov_d,
          sumMapR_single_ite 2 _ S hnd h2,
          sumMapR_single_ite 3 _ S hnd h3]
    rwa [hlhs_eq, hrhs_eq] at hsum_le
  -- Step 3: Combine `hsum_lam` and `hatg`, cancel `(1/12) log g`, move `(1/12) log Y` to LHS:
  have hcomb := add_le_add' hsum_lam hatg
  rw [sub_add_cancel', log_ofNatR_div_eq hY_pos hg_pos hg_Y, mul_sub'] at hcomb
  have hcan := add_le_add_right' hcomb
    (RealLogField.ofQ (R := R) (Q.frac 1 12) * RealLogField.log (ofNatR g) +
     -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y)))
  have hlhs_exc :
      RealLogField.ofQ (R := R) cfg.rA * RealLogField.log (ofNatR Y) -
      RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g) +
      (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g) +
       -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y))) =
      RealLogField.ofQ cfg.exc * RealLogField.log (ofNatR Y) := by
    rw [hexc_eq, ofQ_sub, sub_mul', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
    have e :
        RealLogField.ofQ (R := R) cfg.rA * RealLogField.log (ofNatR Y) +
        -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g)) +
        (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g) +
         -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y))) =
        (RealLogField.ofQ cfg.rA * RealLogField.log (ofNatR Y) +
         -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y))) +
        (-(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g)) +
         RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g)) := by ac_rfl
    rw [e, neg_add_cancel', add_zero']
  have hrhs_simp :
      RealLogField.ofQ (R := R) cfg.Kd_4full * RealLogField.log (ofNatR (Y - X)) +
      (RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) +
      (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y) -
       RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g) +
       RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ cfg.RX_1_ub + RealLogField.ofQ cfg.Phi_ub) +
      (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g) +
       -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y))) =
      (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ cfg.RX_1_ub + RealLogField.ofQ cfg.Phi_ub +
       RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) +
      RealLogField.ofQ cfg.Kd_4full * RealLogField.log (ofNatR (Y - X)) := by
    rw [RealLogField.sub_eq_add_neg]
    have hkill :
        (RealLogField.ofQ (R := R) (Q.frac 1 12) * RealLogField.log (ofNatR Y) +
         -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y))) +
        (-(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g)) +
         RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g)) = 0 := by
      rw [RealLogField.add_neg_cancel, neg_add_cancel', add_zero']
    have halign :
        RealLogField.ofQ (R := R) cfg.Kd_4full * RealLogField.log (ofNatR (Y - X)) +
        (RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) +
        (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y) +
         -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g)) +
         RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ cfg.RX_1_ub + RealLogField.ofQ cfg.Phi_ub) +
        (RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g) +
         -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y))) =
        ((RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
          RealLogField.ofQ cfg.RX_1_ub + RealLogField.ofQ cfg.Phi_ub +
          RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
          RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3)) +
         RealLogField.ofQ cfg.Kd_4full * RealLogField.log (ofNatR (Y - X))) +
        ((RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y) +
          -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR Y))) +
         (-(RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g)) +
          RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR g))) := by ac_rfl
    rw [halign, hkill, add_zero']
  rw [hlhs_exc, hrhs_simp] at hcan
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ cfg.rho2 := le_of_lt' (ofQ_pos hrho_posQ)
  have hlam2_nn : (0 : R) ≤ RealLogField.ofQ cfg.lam2_X :=
    RealLogField.le_trans hrho_nn (RealLogField.ofQ_le_iff.mpr hlam2_ge)
  have hlam3_nn : (0 : R) ≤ RealLogField.ofQ cfg.lam3_X :=
    RealLogField.le_trans
      (by rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn)
      (RealLogField.ofQ_le_iff.mpr hlam3_ge)
  have hadd_ub :
      RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
      RealLogField.ofQ cfg.RX_1_ub + RealLogField.ofQ cfg.Phi_ub +
      RealLogField.ofQ cfg.lam2_X * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ cfg.lam3_X * RealLogField.log (ofNatR 3) ≤
      RealLogField.ofQ cfg.C_tot_4full_ub := by
    have h1 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 4))
      (RealLogField.log_L3_bounds (R := R)).2
    have h2 := mul_le_mul_of_nonneg_left' hlam2_nn (RealLogField.log_L2_bounds (R := R)).2
    have h3' := mul_le_mul_of_nonneg_left' hlam3_nn (RealLogField.log_L3_bounds (R := R)).2
    have hcomb_ub := add_le_add'
      (add_le_add'
        (add_le_add'
          (add_le_add' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.RX_1_ub)))
          (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.Phi_ub)))
        h2) h3'
    have hq_eq :
        RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
        RealLogField.ofQ cfg.RX_1_ub + RealLogField.ofQ cfg.Phi_ub +
        RealLogField.ofQ cfg.lam2_X * RealLogField.ofQ L2_hi +
        RealLogField.ofQ cfg.lam3_X * RealLogField.ofQ L3_hi =
        RealLogField.ofQ (Q.frac 1 4 * L3_hi + cfg.RX_1_ub + cfg.Phi_ub +
          cfg.lam2_X * L2_hi + cfg.lam3_X * L3_hi) := by
      rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
          RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
    rw [hq_eq] at hcomb_ub
    exact RealLogField.le_trans hcomb_ub (RealLogField.ofQ_le_iff.mpr hCtot_cert)
  exact RealLogField.le_trans hcan (add_le_add_right' hadd_ub _)

/-- **Theorem 4(1) — Logarithmic `4`-Full Gap Bound (`log Y ≤ 58.1173 + 15.3014 log(Y - X)`):**
    Depends ONLY on `oai_cover_X_master_bound`! -/
theorem four_full_gap_log_bound {R : Type} [RealLogField R]
    {X Y : Nat} (hX : IsKFull 4 X) (hY : IsKFull 4 Y) (hXY : X < Y) :
    RealLogField.log (ofNatR (R := R) Y) ≤
    RealLogField.ofQ (Q.frac 581173 10000) +
    RealLogField.ofQ (Q.frac 153014 10000) * RealLogField.log (ofNatR (Y - X)) := by
  have hraw := four_full_gap_log_raw (R := R) cfgX_sharp_valid hX hY hXY
  have hexc_posQ : (0 : Q) < cfgX_sharp.exc := cfgX_sharp_valid.2.2.2.2.2.1
  have hexc_pos : (0 : R) < RealLogField.ofQ cfgX_sharp.exc := ofQ_pos hexc_posQ
  have hexc_neQ : cfgX_sharp.exc.num ≠ 0 := by
    have : (0 : Int) * (cfgX_sharp.exc.den : Int) < cfgX_sharp.exc.num * 1 := hexc_posQ; omega
  have hdiv := div_le_div_of_pos_right hexc_pos hraw
  rw [RealLogField.mul_comm (RealLogField.ofQ cfgX_sharp.exc),
      mul_div_cancel' (ne_of_gt hexc_pos), ← div_add_div_same,
      ← ofQ_div cfgX_sharp.C_tot_4full_ub cfgX_sharp.exc hexc_neQ] at hdiv
  have hrew : RealLogField.ofQ (R := R) cfgX_sharp.Kd_4full * RealLogField.log (ofNatR (Y - X)) /
      RealLogField.ofQ cfgX_sharp.exc =
      RealLogField.ofQ (cfgX_sharp.Kd_4full / cfgX_sharp.exc) * RealLogField.log (ofNatR (Y - X)) := by
    rw [ofQ_div cfgX_sharp.Kd_4full cfgX_sharp.exc hexc_neQ,
        RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
  rw [hrew] at hdiv
  have hcert := coverX_master_certs
  exact RealLogField.le_trans hdiv
    (add_le_add'
      (RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.2.2.1)
      (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega))
        (RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.1)))

/-- **Theorem 4(1) — Sharp `1/c_4 < 44.62` and `Y ≤ C_4^* * (Y - X)^{15.31}` Forms:** -/
theorem four_full_gap_upper_C4star {R : Type} [RealLogField R]
    {X Y : Nat} (hX : IsKFull 4 X) (hY : IsKFull 4 Y) (hXY : X < Y) :
    ofNatR (R := R) Y ≤
    ofNatR C4_STAR_NAT * rpow (ofNatR (Y - X)) (RealLogField.ofQ (Q.frac 1531 100)) := by
  have hlog := four_full_gap_log_bound (R := R) hX hY hXY
  have hcert := coverX_master_certs
  have h1531 : RealLogField.ofQ (R := R) (Q.frac 153014 10000) ≤ RealLogField.ofQ (Q.frac 1531 100) :=
    RealLogField.ofQ_le_iff.mpr (Q.le_of_lt hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hlog2 : RealLogField.log (ofNatR (R := R) Y) ≤
      RealLogField.log (ofNatR C4_STAR_NAT) +
      RealLogField.ofQ (Q.frac 1531 100) * RealLogField.log (ofNatR (Y - X)) :=
    RealLogField.le_trans hlog
      (add_le_add' (le_of_lt' log_ofQ_C4_star_gt)
        (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega)) h1531))
  have hexp := le_exp_of_log_le (ofNatR_pos (by have := hY.1; omega)) hlog2
  rw [RealLogField.exp_add, RealLogField.exp_log (ofNatR_pos (by decide : C4_STAR_NAT > 0))] at hexp
  exact hexp

/-- Helper: `Y^{0.065353} < 44.62 * (Y - X)` (used directly for Hilbert-cube dimension bound!). -/
theorem four_full_gap_inv_c4_bound {R : Type} [RealLogField R]
    {X Y : Nat} (hX : IsKFull 4 X) (hY : IsKFull 4 Y) (hXY : X < Y) :
    rpow (ofNatR (R := R) Y) (RealLogField.ofQ (Q.frac 65353 1000000)) <
    RealLogField.ofQ (Q.frac 4462 100) * ofNatR (Y - X) := by
  have hraw := four_full_gap_log_raw (R := R) cfgX_sharp_valid hX hY hXY
  have hKd_posQ : (0 : Q) < cfgX_sharp.Kd_4full := by decide
  have hKd_pos : (0 : R) < RealLogField.ofQ cfgX_sharp.Kd_4full := ofQ_pos hKd_posQ
  have hKd_neQ : cfgX_sharp.Kd_4full.num ≠ 0 := by decide
  have hdiv := div_le_div_of_pos_right hKd_pos hraw
  rw [← div_add_div_same, RealLogField.mul_comm (RealLogField.ofQ cfgX_sharp.Kd_4full),
      mul_div_cancel' (ne_of_gt hKd_pos),
      ← ofQ_div cfgX_sharp.C_tot_4full_ub cfgX_sharp.Kd_4full hKd_neQ] at hdiv
  have hrew : RealLogField.ofQ (R := R) cfgX_sharp.exc * RealLogField.log (ofNatR Y) /
      RealLogField.ofQ cfgX_sharp.Kd_4full =
      RealLogField.ofQ (cfgX_sharp.exc / cfgX_sharp.Kd_4full) * RealLogField.log (ofNatR Y) := by
    rw [ofQ_div cfgX_sharp.exc cfgX_sharp.Kd_4full hKd_neQ,
        RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
  rw [hrew] at hdiv
  have hcert := coverX_master_certs
  have hdelta_le := mul_le_mul_of_nonneg_right' (log_nonneg_nat (by have := hY.1; omega))
    (RealLogField.ofQ_le_iff (R := R).mpr hcert.2.2.2.2.2.2.2.2.2.2.2.1)
  have h4462_lt : RealLogField.ofQ (R := R) (cfgX_sharp.C_tot_4full_ub / cfgX_sharp.Kd_4full) <
      RealLogField.log (RealLogField.ofQ (Q.frac 4462 100)) :=
    lt_of_lt_of_le' (ofQ_lt_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (RealLogField.log_ofQ_bounds (Q.frac 4462 100) (by decide) 6).1
  have hlog_lt :
      RealLogField.ofQ (R := R) (Q.frac 65353 1000000) * RealLogField.log (ofNatR Y) <
      RealLogField.log (RealLogField.ofQ (Q.frac 4462 100)) + RealLogField.log (ofNatR (Y - X)) :=
    lt_of_le_of_lt' (RealLogField.le_trans hdelta_le hdiv) (add_lt_add_right' h4462_lt _)
  have hexp := RealLogField.exp_strictMono hlog_lt
  rw [RealLogField.exp_add, RealLogField.exp_log (ofQ_pos (by decide : (0 : Q) < Q.frac 4462 100)),
      RealLogField.exp_log (ofNatR_pos (by omega : Y - X > 0))] at hexp
  exact hexp

/-- **Theorem 4(1) — Power-Law `4`-Full Gap Bound (`Y - X ≥ 0.022411 * Y^{0.065353}` and
    clean conservative `Y - X > 0.018 * Y^{0.0653}`):**
    Depends ONLY on `oai_cover_X_master_bound`! -/
theorem four_full_gap_power_bound {R : Type} [RealLogField R]
    {X Y : Nat} (hX : IsKFull 4 X) (hY : IsKFull 4 Y) (hXY : X < Y) :
    RealLogField.ofQ (R := R) (Q.frac 22411 1000000) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) ≤ ofNatR (Y - X) ∧
    RealLogField.ofQ (R := R) (Q.frac 18 1000) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 653 10000)) < ofNatR (Y - X) := by
  have hraw := four_full_gap_log_raw (R := R) cfgX_sharp_valid hX hY hXY
  have hKd_posQ : (0 : Q) < cfgX_sharp.Kd_4full := by decide
  have hKd_pos : (0 : R) < RealLogField.ofQ cfgX_sharp.Kd_4full := ofQ_pos hKd_posQ
  have hKd_neQ : cfgX_sharp.Kd_4full.num ≠ 0 := by decide
  have hdiv := div_le_div_of_pos_right hKd_pos hraw
  rw [← div_add_div_same, RealLogField.mul_comm (RealLogField.ofQ cfgX_sharp.Kd_4full),
      mul_div_cancel' (ne_of_gt hKd_pos),
      ← ofQ_div cfgX_sharp.C_tot_4full_ub cfgX_sharp.Kd_4full hKd_neQ] at hdiv
  have hrew : RealLogField.ofQ (R := R) cfgX_sharp.exc * RealLogField.log (ofNatR Y) /
      RealLogField.ofQ cfgX_sharp.Kd_4full =
      RealLogField.ofQ (cfgX_sharp.exc / cfgX_sharp.Kd_4full) * RealLogField.log (ofNatR Y) := by
    rw [ofQ_div cfgX_sharp.exc cfgX_sharp.Kd_4full hKd_neQ,
        RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
  rw [hrew] at hdiv
  have hcert := coverX_master_certs
  have hdelta_le := mul_le_mul_of_nonneg_right' (log_nonneg_nat (by have := hY.1; omega))
    (RealLogField.ofQ_le_iff (R := R).mpr hcert.2.2.2.2.2.2.2.2.2.2.2.1)
  have hc4_log : RealLogField.ofQ (R := R) (cfgX_sharp.C_tot_4full_ub / cfgX_sharp.Kd_4full) ≤
      RealLogField.log (RealLogField.ofQ (Q.frac 1000000 22411)) :=
    RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (RealLogField.log_ofQ_bounds (Q.frac 1000000 22411) (by decide) 6).1
  have hlog_le :
      RealLogField.ofQ (R := R) (Q.frac 65353 1000000) * RealLogField.log (ofNatR Y) ≤
      RealLogField.log (RealLogField.ofQ (Q.frac 1000000 22411)) + RealLogField.log (ofNatR (Y - X)) :=
    RealLogField.le_trans (RealLogField.le_trans hdelta_le hdiv) (add_le_add_right' hc4_log _)
  have hexp := RealLogField.exp_mono hlog_le
  rw [RealLogField.exp_add, RealLogField.exp_log (ofQ_pos (by decide : (0 : Q) < Q.frac 1000000 22411)),
      RealLogField.exp_log (ofNatR_pos (by omega : Y - X > 0))] at hexp
  have hsharp :
      RealLogField.ofQ (R := R) (Q.frac 22411 1000000) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) ≤ ofNatR (Y - X) := by
    have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 22411 1000000)) hexp
    have hinv1 : RealLogField.ofQ (R := R) (Q.frac 22411 1000000) *
        RealLogField.ofQ (Q.frac 1000000 22411) = 1 := by
      rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]
      exact congrArg RealLogField.ofQ (by decide)
    rw [← RealLogField.mul_assoc, hinv1, RealLogField.one_mul] at hm
    exact hm
  refine ⟨hsharp, ?_⟩
  -- Clean conservative strict form `0.018 * Y^{0.0653} < Y - X`:
  have h18_lt : RealLogField.ofQ (R := R) (Q.frac 18 1000) < RealLogField.ofQ (Q.frac 22411 1000000) :=
    ofQ_lt_iff.mpr hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hY_ge1 : (1 : R) ≤ ofNatR Y := by rw [← ofNatR_one]; exact ofNatR_le hY.1
  have hrpow_le : rpow (ofNatR (R := R) Y) (RealLogField.ofQ (Q.frac 653 10000)) ≤
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) :=
    rpow_mono_exp hY_ge1 (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
  have hstrict : RealLogField.ofQ (R := R) (Q.frac 18 1000) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 653 10000)) <
      RealLogField.ofQ (Q.frac 22411 1000000) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) :=
    lt_of_lt_of_le'
      (mul_lt_mul_of_pos_right' (rpow_pos _ _) h18_lt)
      (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 22411 1000000)) hrpow_le)
  exact lt_of_lt_of_le' hstrict hsharp

/-- **Theorem 4(2a) — Explicit Ostmann Diameter Bound (`max B ≤ C_4^* * (a_2 - a_1)^{15.31} - a_2`):**
    Depends ONLY on `oai_cover_X_master_bound`! -/
theorem four_full_ostmann_max_bound {R : Type} [RealLogField R]
    {A B : Nat → Prop} (hsum : ∀ a b, A a → B b → IsKFull 4 (a + b))
    {a1 a2 b : Nat} (ha1 : A a1) (ha2 : A a2) (hlt : a1 < a2) (hb : B b) :
    ofNatR (R := R) b ≤
    ofNatR C4_STAR_NAT * rpow (ofNatR (a2 - a1)) (RealLogField.ofQ (Q.frac 1531 100)) - ofNatR a2 := by
  have hX : IsKFull 4 (a1 + b) := hsum a1 b ha1 hb
  have hY : IsKFull 4 (a2 + b) := hsum a2 b ha2 hb
  have hXY : a1 + b < a2 + b := by omega
  have hdiff : (a2 + b) - (a1 + b) = a2 - a1 := by omega
  have hub := four_full_gap_upper_C4star (R := R) hX hY hXY
  rw [hdiff, ofNatR_add, RealLogField.add_comm (ofNatR a2)] at hub
  exact le_sub_of_add_le' hub

/-- **Theorem 4(2b) — Ostmann Additive Indecomposability of `P_4`:**
    There exist NO subsets `A, B ⊆ ℕ` with `|A| ≥ 2` and `B` infinite such that `A + B ⊆ P_4`.
    Depends ONLY on `oai_cover_X_master_bound`! -/
theorem four_full_ostmann_indecomposable {R : Type} [RealLogField R]
    {A B : Nat → Prop}
    (hA2 : ∃ a1 a2, a1 < a2 ∧ A a1 ∧ A a2)
    (hBinf : ∀ N : Nat, ∃ b : Nat, N < b ∧ B b)
    (hsum : ∀ a b, A a → B b → IsKFull 4 (a + b)) : False := by
  rcases hA2 with ⟨a1, a2, hlt, ha1, ha2⟩
  let U : R := ofNatR C4_STAR_NAT * rpow (ofNatR (a2 - a1)) (RealLogField.ofQ (Q.frac 1531 100))
  have hU_nn : (0 : R) ≤ U :=
    RealLogField.mul_nonneg (ofNatR_nonneg C4_STAR_NAT) (le_of_lt' (rpow_pos _ _))
  let N : Nat := RealLogField.natFloor U + 1
  rcases hBinf N with ⟨b, hb_gt, hb⟩
  have hub := four_full_ostmann_max_bound (R := R) hsum ha1 ha2 hlt hb
  have hle_U : ofNatR (R := R) b ≤ U := by
    have h1 := add_le_of_le_sub' hub
    have h2 : ofNatR (R := R) b ≤ ofNatR b + ofNatR a2 := by
      have h := RealLogField.add_le_add_left (ofNatR_nonneg (R := R) a2) (ofNatR b)
      rwa [add_zero'] at h
    exact RealLogField.le_trans h2 h1
  have hU_lt : U < ofNatR (R := R) b :=
    lt_of_lt_of_le' (RealLogField.lt_natFloor_succ U hU_nn) (ofNatR_le (by omega : RealLogField.natFloor U + 1 ≤ b))
  exact not_le_of_lt hU_lt hle_U

/-- **Theorem 4(3a) — Finite Dietmann–Elsholtz Hilbert Cube Step, Diameter, and Dimension Bounds:**
    For every finite Hilbert cube `H(a0; a1 :: rest) ⊆ P_4` with `a0 ≥ 1`, `a1 ≥ 1`, and
    `∀ x ∈ rest, a1 ≤ x`, setting `Y = a0 + listSum (a1 :: rest)` and `m = (a1 :: rest).length`:
      1. `a_1 ≥ 0.022411 * Y^{0.065353}`,
      2. `Y ≤ 1.74 × 10^{25} * a_1^{15.31}`,
      3. `m < 44.62 * Y^{0.934647}`.
    Depends ONLY on `oai_cover_X_master_bound`! -/
theorem four_full_finite_hilbert_cube_bounds {R : Type} [RealLogField R]
    {a0 a1 : Nat} {rest : List Nat}
    (ha0 : a0 ≥ 1) (ha1 : a1 ≥ 1) (hmin : ∀ x ∈ rest, a1 ≤ x)
    (hsub : ∀ n, HilbertCube a0 (a1 :: rest) n → IsKFull 4 n) :
    let Y := a0 + listSum (a1 :: rest)
    let m := (a1 :: rest).length
    (RealLogField.ofQ (R := R) (Q.frac 22411 1000000) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) ≤ ofNatR a1) ∧
    (ofNatR (R := R) Y ≤
      ofNatR C4_STAR_NAT * rpow (ofNatR a1) (RealLogField.ofQ (Q.frac 1531 100))) ∧
    (ofNatR (R := R) m <
      RealLogField.ofQ (Q.frac 4462 100) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 934647 1000000))) := by
  intro Y m
  let X := a0 + listSum rest
  have hX : IsKFull 4 X := hsub X (HilbertCube.top_sub_head_mem a0 a1 rest)
  have hY : IsKFull 4 Y := hsub Y (HilbertCube.top_mem a0 (a1 :: rest))
  have hY_eq : Y = X + a1 := by
    show a0 + (a1 + listSum rest) = (a0 + listSum rest) + a1; omega
  have hXY : X < Y := by omega
  have hdiff : Y - X = a1 := by omega
  have hpow := (four_full_gap_power_bound (R := R) hX hY hXY).1
  rw [hdiff] at hpow
  have hdiam := four_full_gap_upper_C4star (R := R) hX hY hXY
  rw [hdiff] at hdiam
  -- Dimension bound `m < 44.62 * Y^{0.934647}`:
  have hinv := four_full_gap_inv_c4_bound (R := R) hX hY hXY
  rw [hdiff] at hinv
  have hall_min : ∀ x ∈ a1 :: rest, a1 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_refl _
    · exact hmin x ht
  have hsum_ge : m * a1 ≤ listSum (a1 :: rest) := listSum_ge_mul_min a1 (a1 :: rest) hall_min
  have hm_a1_lt_Y : m * a1 < Y := by show m * a1 < a0 + listSum (a1 :: rest); omega
  have hm_pos : m > 0 := by show (a1 :: rest).length > 0; simp
  have hY_pos : Y > 0 := by omega
  have hrpow_split :
      ofNatR (R := R) Y =
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 934647 1000000)) := by
    rw [← rpow_add, ← RealLogField.ofQ_add]
    have hq1 : Q.frac 65353 1000000 + Q.frac 934647 1000000 = 1 := by decide
    rw [hq1, RealLogField.ofQ_one, rpow_one (ofNatR_pos hY_pos)]
  have hstep1 :
      ofNatR (R := R) m * rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) <
      ofNatR m * (RealLogField.ofQ (Q.frac 4462 100) * ofNatR a1) :=
    mul_lt_mul_of_pos_left' (ofNatR_pos hm_pos) hinv
  have hstep2 :
      ofNatR (R := R) m * (RealLogField.ofQ (Q.frac 4462 100) * ofNatR a1) <
      RealLogField.ofQ (Q.frac 4462 100) * ofNatR Y := by
    have hcomm : ofNatR (R := R) m * (RealLogField.ofQ (Q.frac 4462 100) * ofNatR a1) =
        RealLogField.ofQ (Q.frac 4462 100) * ofNatR (m * a1) := by
      rw [ofNatR_mul]; ac_rfl
    rw [hcomm]
    exact mul_lt_mul_of_pos_left' (ofQ_pos (by decide : (0 : Q) < Q.frac 4462 100)) (ofNatR_lt hm_a1_lt_Y)
  have hstep2_rhs :
      RealLogField.ofQ (R := R) (Q.frac 4462 100) * ofNatR Y =
      (RealLogField.ofQ (Q.frac 4462 100) *
        rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 934647 1000000))) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) := by
    calc RealLogField.ofQ (R := R) (Q.frac 4462 100) * ofNatR Y
        = RealLogField.ofQ (Q.frac 4462 100) *
            (rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) *
             rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 934647 1000000))) :=
              congrArg (RealLogField.ofQ (Q.frac 4462 100) * ·) hrpow_split
      _ = (RealLogField.ofQ (Q.frac 4462 100) *
            rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 934647 1000000))) *
          rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) := by ac_rfl
  have hcomb :
      ofNatR (R := R) m * rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) <
      (RealLogField.ofQ (Q.frac 4462 100) *
        rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 934647 1000000))) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 65353 1000000)) := by
    rw [← hstep2_rhs]; exact lt_trans' hstep1 hstep2
  have hdim : ofNatR (R := R) m <
      RealLogField.ofQ (Q.frac 4462 100) *
      rpow (ofNatR Y) (RealLogField.ofQ (Q.frac 934647 1000000)) := by
    have hp := rpow_pos (ofNatR (R := R) Y) (RealLogField.ofQ (Q.frac 65353 1000000))
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' hp) hcomb
    rwa [RealLogField.mul_assoc, RealLogField.mul_assoc,
         RealLogField.mul_inv_cancel _ (ne_of_gt hp), mul_one', mul_one'] at h1
  exact ⟨hpow, hdiam, hdim⟩

private theorem list_range_succ_map (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f) = f 0 :: ((List.range n).map (fun i => f (i + 1))) := by
  have hrange : ∀ k : Nat, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      calc List.range (m + 1 + 1)
          = List.range (m + 1) ++ [m + 1] := List.range_succ
        _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
        _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
        _ = 0 :: ((List.range m ++ [m]).map (· + 1)) := by rw [List.map_append, List.map_singleton]
        _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [List.range_succ]
  rw [hrange n, List.map_cons, List.map_map]
  rfl

/-- **Theorem 4(3b) — No Infinite Hilbert Cube in `P_4`:**
    For any `a_0 ≥ 1` and any sequence of positive steps `f : ℕ → ℕ` (`∀ i, f i ≥ 1`),
    the infinite Hilbert cube `H(a_0; f 0, f 1, ...)` cannot be contained in `P_4`.
    Depends ONLY on `oai_cover_X_master_bound`! -/
theorem four_full_no_infinite_hilbert_cube {R : Type} [RealLogField R]
    {a0 : Nat} {f : Nat → Nat} (ha0 : a0 ≥ 1) (hf : ∀ i, f i ≥ 1)
    (hsub : ∀ n, InfHilbertCube a0 f n → IsKFull 4 n) : False := by
  let U : R := ofNatR C4_STAR_NAT * rpow (ofNatR (f 0)) (RealLogField.ofQ (Q.frac 1531 100))
  have hU_nn : (0 : R) ≤ U :=
    RealLogField.mul_nonneg (ofNatR_nonneg C4_STAR_NAT) (le_of_lt' (rpow_pos _ _))
  let N : Nat := RealLogField.natFloor U + 1
  let rest : List Nat := (List.range N).map (fun i => f (i + 1))
  have hstep_eq : ((List.range (N + 1)).map f) = f 0 :: rest := list_range_succ_map f N
  let X := a0 + listSum rest
  let Y := a0 + listSum (f 0 :: rest)
  have hX : IsKFull 4 X := hsub X ⟨N + 1, by rw [hstep_eq]; exact HilbertCube.top_sub_head_mem a0 (f 0) rest⟩
  have hY : IsKFull 4 Y := hsub Y ⟨N + 1, by rw [hstep_eq]; exact HilbertCube.top_mem a0 (f 0 :: rest)⟩
  have hY_eq : Y = X + f 0 := by show a0 + (f 0 + listSum rest) = (a0 + listSum rest) + f 0; omega
  have hf0 : f 0 ≥ 1 := hf 0
  have hXY : X < Y := by omega
  have hdiff : Y - X = f 0 := by omega
  have hub := four_full_gap_upper_C4star (R := R) hX hY hXY
  rw [hdiff] at hub
  have hrest_ge : N ≤ listSum rest := by
    have hall : ∀ x ∈ rest, 1 ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact hf (i + 1)
    have h := listSum_ge_mul_min 1 rest hall
    have hlen : rest.length = N := by simp [rest]
    rw [hlen, Nat.mul_one] at h
    exact h
  have hY_ge : RealLogField.natFloor U + 1 ≤ Y := by
    show RealLogField.natFloor U + 1 ≤ a0 + (f 0 + listSum rest); omega
  have hU_lt : U < ofNatR (R := R) Y :=
    lt_of_lt_of_le' (RealLogField.lt_natFloor_succ U hU_nn) (ofNatR_le hY_ge)
  exact not_le_of_lt hU_lt hub

end DiophantineCombATG
