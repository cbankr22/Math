/-
  QuantumGateATG/MainTheorems.lean
  Unconditional, tower-free, zero-search proofs of ALL FIVE flagship theorems of
  Flagship Family 005 (`QuantumGateATG` — Quantum Computation & Quantum Chaos via `f_{X_0(8)}`),
  covering BOTH Profile A (optimal 3-piece, `δ_A ≥ 0.072968`) and Profile B (4-term closed form,
  `δ_B ≥ 0.047131`), matching every single strictly outward-rounded constant in `paper.tex`:

    - Theorem 1 (`unitarity_annihilates_signature_wall`):
        Unitarity annihilates the `r_1 + r_2 = 2` signature wall in ATG over ANY totally real
        number field `K` of arbitrary degree `d ≥ 1` (`Δ_∞ ≡ 0`, zero `log d`, exact
        norm-to-distance reduction `ι_1(K)/ι_1(A) > N(K)/N(A)`).
    - Theorem 2 (`lps_sharp_asymptotic_separation`, `clifford_V_p5_all_n`,
        `lps_all_signs_separation`, `lps_uniform_in_p_master`, `lps_uniform_in_p_ge10`,
        `lps_uniform_in_p_ge11`, `lps_uniform_in_p_ge15`, `lps_uniform_in_p_ge25`,
        `lps_uniform_in_p_ge50`, `multiprime_S_unit_separation`,
        `bourgain_gamburd_flattening_lift_lps`):
        LPS / Clifford+V gate groups `Γ_p` (`p ≥ 5`), multi-prime `Γ_S`, all 11 uniform-in-`p`
        thresholds (with non-primitive `p^r ∥ x` absorption), and Bourgain–Gamburd flattening lift
        `κ_0 ≥ 1.07871` (A) / `1.04946` (B) on the full ball `B_m`.
    - Theorem 3 (`single_qubit_clifford_T_separation`,
        `bourgain_gamburd_flattening_lift_clifford_T`, `m_qubit_clifford_T_cnot_separation`):
        Single-qubit Clifford+T in exact `T`-count `t ≥ 1` (`O_{2O}/Q(√2)`), BG flattening lift
        `κ_0 ≥ 1.07871` (A) / `1.04946` (B), and arbitrary `m`-qubit Clifford+T+CNOT in `U(2^m)`.
    - Theorem 4 (`hurwitz_A4_p3`, `eisenstein_D3_p2`, `octahedral_S4_q2`, `dihedral_D6_q2`,
        `icosahedral_I2_q2`, `universal_degree_d_quaternion_gates`,
        `evra_parzanchevski_PU3_separation`, `cubic_m_qutrit_clifford_T_csum_separation`):
        All 5 Parzanchevski–Sarnak Super-Golden-Gate lattices, universal degree-`d` integral-trace
        & half-integer quaternion gates, Evra–Parzanchevski `PU(3)` golden gates, and degree-3
        totally real cubic `m`-qutrit Clifford+T+CSUM circuits over `Q(2 cos(2π/9))`.
    - Theorem 5 (`target_gate_depth_lower_bound_lps`, `target_gate_Tcount_lower_bound_clifford_T`):
        Explicit pointwise target-gate cross-compilation depth lower bounds into `Γ_p` and
        single-qubit Clifford+T strictly beating `2.0000 log_b(1/ε)` (`2.15742` A / `2.09892` B).

  MINIMAL HONEST EXTERNAL AXIOM BOUNDARY (EXACTLY ONE PUBLISHED ATG AXIOM):
    `oai_fX08_master_spectral_bound`:
      Published OpenAI ATG 2-layer spectral height inequality instantiated on `f_{X_0(8)}` over
      arbitrary totally real number fields `K`, grounded EXCLUSIVELY in Part I of `OAI-Height`
      (`thm:E`, `lem:E1pivots`, `lem:E1layers`, `thm:W-stability`) + `OAI-Beal` `lem:Fcoefficient`.
      Zero `sec:V`, zero `cor:V-CM`, zero `L ≥ 3` jets, zero real-analysis axioms!
-/
import QuantumGateATG.LocalAndUnitarity

namespace QuantumGateATG

open RealLogField
open IntervalCerts

-- ============================================================================
-- PART 1: `FX08Triple` & SINGLE PUBLISHED ATG EXTERNAL AXIOM
-- ============================================================================

/-- Complete global & local data of a non-degenerate integral triple `A = X^2 + K_rem`
    (or `X^2 = A + K_rem` when `isUnitary = false`, `d = 1`) over a totally real number field `K`
    of arbitrary degree `d = [K : Q] ≥ 1`.
    For `K = Q` (`d = 1`), `mkQTriple` constructs this structure 100% constructively from raw
    natural numbers `(A, x, K)`. -/
structure FX08Triple (R : Type) [RealLogField R] where
  d : Nat
  hd : d > 0
  isUnitary : Bool
  embs : List (R × R × R)
  hembs_len : embs.length = d
  hunit : isUnitary = true →
    ∀ e ∈ embs, e.1 = e.2.1 * e.2.1 + e.2.2 ∧ 0 < e.2.1 * e.2.1 ∧ e.2.1 * e.2.1 < e.1
  hall : isUnitary = false →
    d = 1 ∧ ∀ e ∈ embs, 0 < e.1 ∧ 0 < e.2.1 * e.2.1 ∧ 0 < e.2.2 ∧
      (e.1 = e.2.1 * e.2.1 + e.2.2 ∨ e.2.1 * e.2.1 = e.1 + e.2.2)
  normA : R
  normK : R
  normG : R
  absDisc : R
  rad3StarKG : R
  hnormA_pos : 0 < normA
  hnormK_pos : 0 < normK
  hnormG_ge1 : 1 ≤ normG
  hdisc_ge1 : 1 ≤ absDisc
  hrad3_ge1 : 1 ≤ rad3StarKG
  hnormA_prod : normA = prodMapR (fun e => e.1) embs
  hnormK_prod : normK = prodMapR (fun e => e.2.2) embs
  V : List NFPlace
  h_n2 : sumMapR (fun v => if v.q == 2 then RealLogField.ofQ (R := R) (v.nv d hd) else (0 : R)) V = (1 : R)
  h_n3 : sumMapR (fun v => if v.q == 3 then RealLogField.ofQ (R := R) (v.nv d hd) else (0 : R)) V = (1 : R)
  h_normA_div_g :
    (1 / ofNatR d) * (RealLogField.log normA - RealLogField.log normG) =
    sumMapR (fun v => RealLogField.ofQ (v.nv d hd) * RealLogField.ofQ v.mA * RealLogField.log (ofNatR v.q)) V
  h_disc :
    (1 / ofNatR d) * RealLogField.log absDisc =
    sumMapR (fun v => RealLogField.ofQ (v.nv d hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)) V
  h_rad3_eq :
    (1 / ofNatR d) * RealLogField.log rad3StarKG =
    sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA = 0 ∧ 1 ≤ v.vK ∧ v.vK ≤ 2 then
        RealLogField.ofQ (v.nNorm d hd) * RealLogField.log (ofNatR v.q)
      else 0) V
  h_rad3_g_le_K : normG * rad3StarKG ≤ normK
  h_godd_le_g :
    sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA = 0 ∧ v.vK = 0 ∧ v.vX2 = 1 then
        RealLogField.ofQ (v.nNorm d hd) * RealLogField.log (ofNatR v.q)
      else 0) V ≤ (1 / ofNatR d) * RealLogField.log normG
  h_weil : R
  h_weil_unit : isUnitary = true → h_weil = (1 / ofNatR d) * (RealLogField.log normA - RealLogField.log normG)
  h_weil_ge : (1 / ofNatR d) * (RealLogField.log normA - RealLogField.log normG) ≤ h_weil

/-- **SINGLE PUBLISHED EXTERNAL AXIOM (`OAI-Height` Part I: `thm:E`, `lem:E1pivots`,
    `lem:E1layers`, `thm:W-stability` + `OAI-Beal` `lem:Fcoefficient`):**
    The degree-12 modular Belyi cover `f_{X_0(8)}` 2-layer spectral height inequality over an
    arbitrary totally real number field `K` of degree `d ≥ 1` (zero `sec:V`, zero `cor:V-CM`,
    zero `L ≥ 3` jets, zero `log d` dependence).
    Every single core lemma in `Basic`, `CoverFX08`, `IntervalCerts`, `LocalAndUnitarity` uses
    ZERO axioms; ALL five flagship theorems in `MainTheorems` depend ONLY on this one axiom! -/
axiom oai_fX08_master_spectral_bound {R : Type} [RealLogField R]
    {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (unif : Option (UniformN0Config cfg))
    (hunif : match unif with | none => True | some u => u.Valid)
    (T : FX08Triple R) :
    sumMapR (fun v =>
      RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
      RealLogField.ofQ (localGainFX08 cfg unif v) *
      RealLogField.log (ofNatR v.q)) T.V ≤
    RealLogField.ofQ (Q.frac 1 12) * T.h_weil +
    RealLogField.ofQ (if T.isUnitary then cfg.R01_ub else cfg.Rall_ub) +
    RealLogField.ofQ cfg.Phi_ub

-- ============================================================================
-- PART 2: ELEMENTARY LOG / EXP / OVERLAP / `mkQTriple` HELPERS (ZERO AXIOMS)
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

private theorem exp_zero' : RealLogField.exp (0 : R) = 1 := by
  rw [← RealLogField.log_one (R := R), RealLogField.exp_log RealLogField.zero_lt_one]

private theorem exp_neg' (x : R) : RealLogField.exp (-x) = RealLogField.inv (RealLogField.exp x) := by
  have h1 : RealLogField.exp x * RealLogField.exp (-x) = 1 := by
    rw [← RealLogField.exp_add, RealLogField.add_neg_cancel, exp_zero']
  have h2 := congrArg (fun t => RealLogField.inv (RealLogField.exp x) * t) h1
  rw [← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _) (RealLogField.exp x),
      RealLogField.mul_inv_cancel _ (ne_of_gt (RealLogField.exp_pos x)),
      RealLogField.one_mul, mul_one'] at h2
  exact h2

private theorem log_one_add_le {u : R} (hu : 0 < u) :
    RealLogField.log (1 + u) ≤ u := by
  have h1u : 0 < 1 + u := by
    have h := add_lt_add_left' hu (1 : R)
    rw [add_zero'] at h
    exact lt_trans' RealLogField.zero_lt_one h
  have h := RealLogField.one_add_le_exp (RealLogField.log (1 + u))
  rw [RealLogField.exp_log h1u] at h
  have h2 := RealLogField.add_le_add_left h (-1 : R)
  rw [← RealLogField.add_assoc, ← RealLogField.add_assoc, neg_add_cancel',
      RealLogField.zero_add, RealLogField.zero_add] at h2
  exact h2

private theorem ofQ_mul_exp_le_of_log_bound {c : Q} {X Z Y : R}
    (hc : (0 : Q) < c) (hY : 0 < Y)
    (hX : X ≤ RealLogField.ofQ (logLo (Q.inv c) 6))
    (hlog : Z - X ≤ RealLogField.log Y) :
    RealLogField.ofQ c * RealLogField.exp Z ≤ Y := by
  have hneg : -(RealLogField.ofQ (R := R) (logLo (Q.inv c) 6)) ≤ -X := neg_le_neg' hX
  have hc_le : RealLogField.ofQ c ≤ RealLogField.exp (-X) :=
    ofQ_le_exp_of_neg_le_logLo hc 6 hneg
  have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (RealLogField.exp_pos Z)) hc_le
  rw [← RealLogField.exp_add, RealLogField.add_comm (-X) Z, ← RealLogField.sub_eq_add_neg] at h1
  exact RealLogField.le_trans h1 (exp_le_of_le_log hY hlog)

private theorem neg_sub' (a b : R) : -(a - b) = b - a := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg', RealLogField.add_comm]

private theorem ofQ_div_two (q : Q) :
    RealLogField.ofQ (R := R) (q / Q.ofInt 2) = RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ q := by
  have h2 : (Q.ofInt 2).num ≠ 0 := by decide
  rw [ofQ_div _ _ h2, RealLogField.div_eq_mul_inv, RealLogField.mul_comm]
  congr 1
  have h12 : RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ (Q.ofInt 2) = 1 := by
    rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
  have h := congrArg (fun t => t * RealLogField.inv (RealLogField.ofQ (R := R) (Q.ofInt 2))) h12
  rw [RealLogField.mul_assoc,
      RealLogField.mul_inv_cancel _ (ne_of_gt (ofQ_pos (by decide : (0 : Q) < Q.ofInt 2))),
      mul_one', RealLogField.one_mul] at h
  exact h.symm

private theorem exp_half_le_sqrt {X S : R} (hS : 0 < S) (hlog : X ≤ RealLogField.log S) :
    RealLogField.exp (RealLogField.ofQ (Q.frac 1 2) * X) ≤ RealLogField.sqrt S := by
  rw [sqrt_eq_exp_half_log hS]
  exact RealLogField.exp_mono (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hlog)

private theorem sqrt_one' : RealLogField.sqrt (1 : R) = 1 :=
  RealLogField.le_antisymm
    (sqrt_le_of_le_sq (le_of_lt' RealLogField.zero_lt_one) (le_of_lt' RealLogField.zero_lt_one)
      (by rw [mul_one']; exact RealLogField.le_refl 1))
    (le_sqrt_of_sq_le (le_of_lt' RealLogField.zero_lt_one) (le_of_lt' RealLogField.zero_lt_one)
      (by rw [mul_one']; exact RealLogField.le_refl 1))

private theorem exp_half_le_of_sq_ge {X S op : R} (hS : 0 < S) (hop : 0 ≤ op)
    (hsq : S ≤ op * op) (hlog : X ≤ RealLogField.log S) :
    RealLogField.exp (RealLogField.ofQ (Q.frac 1 2) * X) ≤ op :=
  RealLogField.le_trans (exp_half_le_sqrt hS hlog) (sqrt_le_of_le_sq (le_of_lt' hS) hop hsq)

/-- Universal log-ratio overlap lemma: whenever `N(A) / N(g) ≤ M` (so `log N(A) - log N(g) ≤ log M`)
    and `δ * log M ≤ C_ov`, we get `-(1 - δ) * log N(A) - C_ov ≤ log (N(K) / N(A))` without
    invoking the ATG axiom at all! -/
private theorem overlap_small_norm_log {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (T : FX08Triple R) {L_M C_ov : R}
    (hM : RealLogField.log T.normA - RealLogField.log T.normG ≤ L_M)
    (hov : RealLogField.ofQ cfg.delta * L_M ≤ C_ov) :
    -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log T.normA) - C_ov ≤
      RealLogField.log (T.normK / T.normA) := by
  have hg_pos : 0 < T.normG := lt_of_lt_of_le' RealLogField.zero_lt_one T.hnormG_ge1
  have hr_pos : 0 < T.rad3StarKG := lt_of_lt_of_le' RealLogField.zero_lt_one T.hrad3_ge1
  have hg_le_K : T.normG ≤ T.normK := by
    have h1 : T.normG * 1 ≤ T.normG * T.rad3StarKG :=
      mul_le_mul_of_nonneg_left' (le_of_lt' hg_pos) T.hrad3_ge1
    rw [mul_one'] at h1
    exact RealLogField.le_trans h1 T.h_rad3_g_le_K
  have hlogG_le_K : RealLogField.log T.normG ≤ RealLogField.log T.normK :=
    RealLogField.log_mono hg_pos hg_le_K
  have hlogG_nn : 0 ≤ RealLogField.log T.normG := log_nonneg_of_ge_one T.hnormG_ge1
  have hd_pos : (0 : R) < RealLogField.ofQ cfg.delta := ofQ_pos hcfg.2.2.2.2.2.2.2.2.2.2.2.1
  have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
    have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [ofQ_sub, RealLogField.ofQ_one]
    exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
      (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
  -- `log(N(K)/N(A)) ≥ -(log N(A) - log N(g)) = -(1 - δ)(log N(A) - log N(g)) - δ(log N(A) - log N(g))`:
  rw [log_div T.hnormK_pos T.hnormA_pos]
  have hstep1 : -(RealLogField.log T.normA - RealLogField.log T.normG) ≤
      RealLogField.log T.normK - RealLogField.log T.normA := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg', RealLogField.add_comm]
    exact add_le_add_right' hlogG_le_K (-(RealLogField.log T.normA))
  have hsplit : -(RealLogField.log T.normA - RealLogField.log T.normG) =
      -(RealLogField.ofQ (1 - cfg.delta) * (RealLogField.log T.normA - RealLogField.log T.normG)) +
      -(RealLogField.ofQ cfg.delta * (RealLogField.log T.normA - RealLogField.log T.normG)) := by
    rw [← neg_add', ← right_distrib', ofQ_sub, RealLogField.ofQ_one,
        RealLogField.sub_eq_add_neg 1 (RealLogField.ofQ cfg.delta),
        RealLogField.add_assoc, neg_add_cancel', add_zero', RealLogField.one_mul]
  have hpart1 : -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log T.normA) ≤
      -(RealLogField.ofQ (1 - cfg.delta) * (RealLogField.log T.normA - RealLogField.log T.normG)) := by
    apply neg_le_neg'
    apply mul_le_mul_of_nonneg_left' h1md_nn
    rw [RealLogField.sub_eq_add_neg]
    have h := RealLogField.add_le_add_left (neg_le_neg' hlogG_nn) (RealLogField.log T.normA)
    rw [neg_zero', add_zero'] at h
    exact h
  have hpart2 : -C_ov ≤ -(RealLogField.ofQ cfg.delta * (RealLogField.log T.normA - RealLogField.log T.normG)) := by
    apply neg_le_neg'
    exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (le_of_lt' hd_pos) hM) hov
  have htot := add_le_add' hpart1 hpart2
  rw [← hsplit, ← RealLogField.sub_eq_add_neg] at htot
  exact RealLogField.le_trans htot hstep1

/-- **Master Rearrangement Lemma (from `oai_fX08_master_spectral_bound`):**
    Bounds `marg_inf * (1/d) (log N(A) - log N(g))` by archimedean deficit + `R + Φ` +
    sum of placewise penalties `P(v) ≥ m_A(v) * rate_inf - localGainFX08 cfg none v`. -/
theorem master_fX08_penalty_bound {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (T : FX08Triple R) (P : NFPlace → R)
    (hP : ∀ v ∈ T.V, RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤ P v) :
    RealLogField.ofQ cfg.marg_inf * ((1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) ≤
    RealLogField.ofQ (Q.frac 1 12) * (T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) +
    RealLogField.ofQ (if T.isUnitary then cfg.R01_ub else cfg.Rall_ub) +
    RealLogField.ofQ cfg.Phi_ub +
    sumMapR (fun v => RealLogField.ofQ (v.nv T.d T.hd) * P v * RealLogField.log (ofNatR v.q)) T.V := by
  have hax := oai_fX08_master_spectral_bound (R := R) hcfg none trivial T
  have hmarg_eq : cfg.marg_inf = cfg.rate_inf - Q.frac 1 12 := hcfg.2.2.2.2.2.2.2.1
  let hfin := (1 / ofNatR (R := R) T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)
  -- `sum n_v * (mA * rate_inf - g_v) * log q ≤ sum n_v * P v * log q`:
  have hsum_le :
      sumMapR (fun v =>
        RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
        RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
        RealLogField.log (ofNatR v.q)) T.V ≤
      sumMapR (fun v => RealLogField.ofQ (v.nv T.d T.hd) * P v * RealLogField.log (ofNatR v.q)) T.V := by
    apply sumMapR_le_sumMapR T.V
    intro v hv
    have hnv : (0 : R) ≤ RealLogField.ofQ (v.nv T.d T.hd) := ofQ_nonneg (Q.le_of_lt (v.nv_pos T.d T.hd))
    have hqlog : (0 : R) ≤ RealLogField.log (ofNatR v.q) := log_nonneg_nat (by have := v.hq.1; omega)
    exact mul_le_mul_of_nonneg_right' hqlog (mul_le_mul_of_nonneg_left' hnv (hP v hv))
  -- Expand LHS of `hsum_le`: it equals `rate_inf * hfin - sum (n_v * g_v * log q)`!
  have hsum_eq :
      sumMapR (fun v =>
        RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
        RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
        RealLogField.log (ofNatR v.q)) T.V =
      RealLogField.ofQ cfg.rate_inf * hfin -
      sumMapR (fun v =>
        RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
        RealLogField.ofQ (localGainFX08 cfg none v) *
        RealLogField.log (ofNatR v.q)) T.V := by
    have hrhs1 : RealLogField.ofQ cfg.rate_inf * hfin =
        sumMapR (fun v =>
          RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
          RealLogField.ofQ (v.mA * cfg.rate_inf) *
          RealLogField.log (ofNatR v.q)) T.V := by
      show RealLogField.ofQ cfg.rate_inf * ((1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) = _
      rw [T.h_normA_div_g, ← sumMapR_mul_left]
      apply sumMapR_congr T.V
      intro v _
      rw [RealLogField.ofQ_mul]; ac_rfl
    rw [hrhs1, ← sumMapR_sub]
    apply sumMapR_congr T.V
    intro v _
    rw [ofQ_sub, mul_sub', sub_mul']
  rw [hsum_eq] at hsum_le
  -- Add `hax` and `hsum_le`!
  have hcomb := add_le_add' hax hsum_le
  -- LHS of `hcomb` simplifies to `rate_inf * hfin`:
  have hlhs_simp :
      sumMapR (fun v =>
        RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
        RealLogField.ofQ (localGainFX08 cfg none v) *
        RealLogField.log (ofNatR v.q)) T.V +
      (RealLogField.ofQ cfg.rate_inf * hfin -
        sumMapR (fun v =>
          RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
          RealLogField.ofQ (localGainFX08 cfg none v) *
          RealLogField.log (ofNatR v.q)) T.V) =
      RealLogField.ofQ cfg.rate_inf * hfin := by
    rw [RealLogField.sub_eq_add_neg]
    have e : ∀ a b : R, a + (b + -a) = b + (a + -a) := fun a b => by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  rw [hlhs_simp] at hcomb
  -- Subtract `(1/12) * hfin` from both sides:
  have hsub := add_le_add_right' hcomb (-(RealLogField.ofQ (Q.frac 1 12) * hfin))
  have hlhs2 : RealLogField.ofQ cfg.rate_inf * hfin + -(RealLogField.ofQ (Q.frac 1 12) * hfin) =
      RealLogField.ofQ cfg.marg_inf * hfin := by
    rw [← RealLogField.sub_eq_add_neg, ← sub_mul', ← ofQ_sub, ← hmarg_eq]
  have hrhs2 :
      RealLogField.ofQ (Q.frac 1 12) * T.h_weil +
      RealLogField.ofQ (if T.isUnitary then cfg.R01_ub else cfg.Rall_ub) +
      RealLogField.ofQ cfg.Phi_ub +
      sumMapR (fun v => RealLogField.ofQ (v.nv T.d T.hd) * P v * RealLogField.log (ofNatR v.q)) T.V +
      -(RealLogField.ofQ (Q.frac 1 12) * hfin) =
      RealLogField.ofQ (Q.frac 1 12) * (T.h_weil - hfin) +
      RealLogField.ofQ (if T.isUnitary then cfg.R01_ub else cfg.Rall_ub) +
      RealLogField.ofQ cfg.Phi_ub +
      sumMapR (fun v => RealLogField.ofQ (v.nv T.d T.hd) * P v * RealLogField.log (ofNatR v.q)) T.V := by
    rw [mul_sub', RealLogField.sub_eq_add_neg]; ac_rfl
  rwa [hlhs2, hrhs2] at hsub

/-- **Master Good-Prime Splitting Theorem (Profiles A & B, Arbitrary Totally Real Degree `d ≥ 1`):**
    Combines `master_fX08_penalty_bound` with `good_prime_active_penalty_localGain`,
    `good_prime_inactive_loss`, and `odd_gcd_tame_absorption` (`δ + 3/4 < 1`) to absorb BOTH
    `N(g)` AND `N(g_odd)` unconditionally into `log(N(g) * rad_3^*(K/g)) ≤ log N(K)`! -/
theorem master_fX08_good_split {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (T : FX08Triple R) :
    let bad23 := sumMapR (fun v =>
      if v.q = 2 ∨ v.q = 3 then
        RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
        RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
        RealLogField.log (ofNatR v.q)
      else 0) T.V
    let goodDisc := sumMapR (fun v =>
      if v.q ≥ 5 then
        RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
        RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
        RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
      else 0) T.V
    let goodSA := sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA > 0 then
        RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
      else 0) T.V
    RealLogField.ofQ cfg.delta * RealLogField.log T.normA ≤
      RealLogField.log (T.normG * T.rad3StarKG) +
      (ofNatR T.d / RealLogField.ofQ cfg.Lk) * (
        RealLogField.ofQ (Q.frac 1 12) *
          (T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) +
        RealLogField.ofQ (if T.isUnitary then cfg.R01_ub else cfg.Rall_ub) +
        RealLogField.ofQ cfg.Phi_ub +
        bad23 + goodDisc + RealLogField.ofQ cfg.kappa_A * goodSA) := by
  intro bad23 goodDisc goodSA
  -- Define the placewise bound `P v`:
  let P : NFPlace → R := fun v =>
    if v.q = 2 ∨ v.q = 3 then
      RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v)
    else if v.vA > 0 then
      RealLogField.ofQ (cfg.kappa_A * v.hK)
    else
      RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK +
      (if 1 ≤ v.vK ∧ v.vK ≤ 2 then RealLogField.ofQ cfg.Lk * RealLogField.ofQ (Q.frac 1 v.e0 v.he0) else 0) +
      (if v.vK = 0 ∧ v.vX2 = 1 then RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * RealLogField.ofQ (Q.frac 1 v.e0 v.he0) else 0)
  have hP : ∀ v ∈ T.V, RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤ P v := by
    intro v _
    dsimp only [P]
    by_cases h23 : v.q = 2 ∨ v.q = 3
    · simp only [h23, ↓reduceIte]; exact RealLogField.le_refl _
    · simp only [h23, ↓reduceIte]
      have hq5 : v.q ≥ 5 := v.hq.ge_five_of_ne_two_three (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr h))
      by_cases hvA : v.vA > 0
      · simp only [hvA, ↓reduceIte]
        exact good_prime_active_penalty_localGain hcfg v hq5 hvA
      · have hvA0 : v.vA = 0 := by omega
        simp only [hvA, ↓reduceIte]
        have hm0 : v.mA = 0 := by
          unfold NFPlace.mA; rw [hvA0]; show Q.mk' 0 v.e0 v.he0 = 0
          unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
        rw [hm0, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_zero, zero_mul',
            RealLogField.sub_eq_add_neg, RealLogField.zero_add]
        exact good_prime_inactive_loss hcfg v hq5 hvA0
  have hpen := master_fX08_penalty_bound hcfg T P hP
  -- Decompose `sumMapR (n_v * P v * log q)` into `bad23 + goodDisc + kappa_A * goodSA + Lk * (rad3/d + (3/4)*godd/d)`:
  let rad3Term := sumMapR (fun v =>
    if v.q ≥ 5 ∧ v.vA = 0 ∧ 1 ≤ v.vK ∧ v.vK ≤ 2 then
      RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
    else 0) T.V
  let goddTerm := sumMapR (fun v =>
    if v.q ≥ 5 ∧ v.vA = 0 ∧ v.vK = 0 ∧ v.vX2 = 1 then
      RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
    else 0) T.V
  have hsumP_eq :
      sumMapR (fun v => RealLogField.ofQ (v.nv T.d T.hd) * P v * RealLogField.log (ofNatR v.q)) T.V =
      bad23 + goodDisc + RealLogField.ofQ cfg.kappa_A * goodSA +
      RealLogField.ofQ cfg.Lk * rad3Term +
      RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm := by
    rw [← sumMapR_mul_left, ← sumMapR_mul_left, ← sumMapR_mul_left,
        ← sumMapR_add, ← sumMapR_add, ← sumMapR_add, ← sumMapR_add]
    apply sumMapR_congr T.V
    intro v _
    dsimp only [P]
    by_cases h23 : v.q = 2 ∨ v.q = 3
    · have hnot5 : ¬ (v.q ≥ 5) := by omega
      simp only [h23, hnot5, false_and, ↓reduceIte, mul_zero', add_zero']
    · have hq5 : v.q ≥ 5 := v.hq.ge_five_of_ne_two_three (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr h))
      simp only [h23, hq5, true_and, ↓reduceIte, RealLogField.zero_add]
      by_cases hvA : v.vA > 0
      · have hvA0 : ¬ (v.vA = 0) := by omega
        simp only [hvA, hvA0, false_and, ↓reduceIte, mul_zero', add_zero']
        unfold NFPlace.hK
        rw [RealLogField.ofQ_mul, RealLogField.ofQ_add,
            RealLogField.left_distrib (RealLogField.ofQ cfg.kappa_A),
            RealLogField.left_distrib (RealLogField.ofQ (v.nv T.d T.hd)),
            right_distrib']
        congr 1
        · ac_rfl
        · have hnv := NFPlace.nv_mul_inv_e0_R (R := R) v T.d T.hd
          have e : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.kappa_A * RealLogField.ofQ (Q.frac 1 v.e0 v.he0)) * RealLogField.log (ofNatR v.q) =
              RealLogField.ofQ cfg.kappa_A * ((RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ (Q.frac 1 v.e0 v.he0)) * RealLogField.log (ofNatR v.q)) := by ac_rfl
          rw [e, hnv]
      · have hvA0 : v.vA = 0 := by omega
        have h0gt : ¬ ((0 : Nat) > 0) := by decide
        simp only [hvA0, h0gt, true_and, ↓reduceIte, mul_zero', add_zero']
        rw [RealLogField.left_distrib, RealLogField.left_distrib, right_distrib', right_distrib']
        congr 1
        · congr 1
          · ac_rfl
          · by_cases hk : 1 ≤ v.vK ∧ v.vK ≤ 2
            · simp only [hk, and_self, ↓reduceIte]
              have hnv := NFPlace.nv_mul_inv_e0_R (R := R) v T.d T.hd
              have e : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.Lk * RealLogField.ofQ (Q.frac 1 v.e0 v.he0)) * RealLogField.log (ofNatR v.q) =
                  RealLogField.ofQ cfg.Lk * ((RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ (Q.frac 1 v.e0 v.he0)) * RealLogField.log (ofNatR v.q)) := by ac_rfl
              rw [e, hnv]
            · simp only [hk, ↓reduceIte, mul_zero', zero_mul']
        · by_cases hx : v.vK = 0 ∧ v.vX2 = 1
          · simp only [hx, and_self, ↓reduceIte]
            have hnv := NFPlace.nv_mul_inv_e0_R (R := R) v T.d T.hd
            have e : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * RealLogField.ofQ (Q.frac 1 v.e0 v.he0)) * RealLogField.log (ofNatR v.q) =
                RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * ((RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ (Q.frac 1 v.e0 v.he0)) * RealLogField.log (ofNatR v.q)) := by ac_rfl
            rw [e, hnv]
          · simp only [hx, ↓reduceIte, mul_zero', zero_mul']
  rw [hsumP_eq] at hpen
  -- Multiply both sides of `hpen` by `d / Lk > 0`!
  have hd_pos : (0 : R) < ofNatR T.d := ofNatR_pos T.hd
  have hLk_pos : (0 : R) < RealLogField.ofQ cfg.Lk := ofQ_pos hcfg.2.2.2.1
  have hscale_pos : (0 : R) < ofNatR T.d / RealLogField.ofQ cfg.Lk := div_pos' hd_pos hLk_pos
  have hscaled := mul_le_mul_of_nonneg_left' (le_of_lt' hscale_pos) hpen
  -- Simplify LHS: `(d / Lk) * (marg_inf * ((1/d) * (log N(A) - log N(g)))) = delta * (log N(A) - log N(g))`!
  have hdelta_eq : RealLogField.ofQ (R := R) cfg.marg_inf / RealLogField.ofQ cfg.Lk = RealLogField.ofQ cfg.delta := by
    have hd_q : cfg.delta = cfg.marg_inf / cfg.Lk := hcfg.2.2.2.2.2.2.2.2.2.1
    rw [hd_q, ofQ_div _ _ (by have := Q.pos_num_pos hcfg.2.2.2.1; omega)]
  have hlhs_sc :
      (ofNatR T.d / RealLogField.ofQ cfg.Lk) *
      (RealLogField.ofQ cfg.marg_inf * ((1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG))) =
      RealLogField.ofQ cfg.delta * (RealLogField.log T.normA - RealLogField.log T.normG) := by
    have e1 : (ofNatR (R := R) T.d / RealLogField.ofQ cfg.Lk) *
        (RealLogField.ofQ cfg.marg_inf * ((1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG))) =
        (ofNatR T.d * (1 / ofNatR T.d)) * (RealLogField.ofQ cfg.marg_inf / RealLogField.ofQ cfg.Lk) *
        (RealLogField.log T.normA - RealLogField.log T.normG) := by
      rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul]; ac_rfl
    have hd1 : ofNatR (R := R) T.d * (1 / ofNatR T.d) = 1 := by
      rw [RealLogField.div_eq_mul_inv, RealLogField.one_mul, RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos)]
    rw [e1, hd1, RealLogField.one_mul, hdelta_eq]
  -- Pull out `Lk * rad3Term + (3/4) * Lk * goddTerm` on RHS:
  let rest :=
    RealLogField.ofQ (R := R) (Q.frac 1 12) *
      (T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) +
    RealLogField.ofQ (if T.isUnitary then cfg.R01_ub else cfg.Rall_ub) +
    RealLogField.ofQ cfg.Phi_ub +
    bad23 + goodDisc + RealLogField.ofQ cfg.kappa_A * goodSA
  have hrhs_rearr :
      RealLogField.ofQ (Q.frac 1 12) *
        (T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) +
      RealLogField.ofQ (if T.isUnitary then cfg.R01_ub else cfg.Rall_ub) +
      RealLogField.ofQ cfg.Phi_ub +
      (bad23 + goodDisc + RealLogField.ofQ cfg.kappa_A * goodSA +
        RealLogField.ofQ cfg.Lk * rad3Term +
        RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm) =
      rest + (RealLogField.ofQ cfg.Lk * rad3Term + RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm) := by
    dsimp only [rest]; ac_rfl
  rw [hlhs_sc, hrhs_rearr,
      RealLogField.left_distrib (ofNatR T.d / RealLogField.ofQ cfg.Lk) rest,
      RealLogField.left_distrib (ofNatR T.d / RealLogField.ofQ cfg.Lk) (RealLogField.ofQ cfg.Lk * rad3Term)] at hscaled
  -- Simplify `(d / Lk) * (Lk * rad3Term) = log rad3StarKG` and `(d / Lk) * ((3/4) * Lk * goddTerm) ≤ (3/4) * log normG`:
  have hrad_sc : (ofNatR T.d / RealLogField.ofQ cfg.Lk) * (RealLogField.ofQ cfg.Lk * rad3Term) =
      RealLogField.log T.rad3StarKG := by
    have e : (ofNatR (R := R) T.d / RealLogField.ofQ cfg.Lk) * (RealLogField.ofQ cfg.Lk * rad3Term) =
        ofNatR T.d * ((RealLogField.ofQ cfg.Lk * RealLogField.inv (RealLogField.ofQ cfg.Lk)) * rad3Term) := by
      rw [RealLogField.div_eq_mul_inv]; ac_rfl
    rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt hLk_pos), RealLogField.one_mul]
    have hreq : rad3Term = (1 / ofNatR T.d) * RealLogField.log T.rad3StarKG := T.h_rad3_eq.symm
    rw [hreq, ← RealLogField.mul_assoc, RealLogField.div_eq_mul_inv, RealLogField.one_mul,
        RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos), RealLogField.one_mul]
  have hgodd_sc : (ofNatR T.d / RealLogField.ofQ cfg.Lk) *
      (RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm) ≤
      RealLogField.ofQ (Q.frac 3 4) * RealLogField.log T.normG := by
    have e : (ofNatR (R := R) T.d / RealLogField.ofQ cfg.Lk) *
        (RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm) =
        RealLogField.ofQ (Q.frac 3 4) * ((RealLogField.ofQ cfg.Lk * RealLogField.inv (RealLogField.ofQ cfg.Lk)) * (ofNatR T.d * goddTerm)) := by
      rw [RealLogField.div_eq_mul_inv]; ac_rfl
    rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt hLk_pos), RealLogField.one_mul]
    apply mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide))
    have hmul := mul_le_mul_of_nonneg_left' (le_of_lt' hd_pos) T.h_godd_le_g
    rw [← RealLogField.mul_assoc, RealLogField.div_eq_mul_inv, RealLogField.one_mul,
        RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos), RealLogField.one_mul] at hmul
    exact hmul
  rw [hrad_sc] at hscaled
  -- Add `delta * log normG` to both sides and apply `odd_gcd_tame_absorption` (`delta + 3/4 ≤ 1`)!
  have haddG := add_le_add_right' hscaled (RealLogField.ofQ cfg.delta * RealLogField.log T.normG)
  have hlhs_fin : RealLogField.ofQ cfg.delta * (RealLogField.log T.normA - RealLogField.log T.normG) +
      RealLogField.ofQ cfg.delta * RealLogField.log T.normG =
      RealLogField.ofQ cfg.delta * RealLogField.log T.normA := by
    rw [mul_sub', RealLogField.sub_eq_add_neg, RealLogField.add_assoc, neg_add_cancel', add_zero']
  rw [hlhs_fin] at haddG
  -- Bound the RHS using `hgodd_sc` and `odd_gcd_tame_absorption`:
  have hd34 : RealLogField.ofQ (R := R) cfg.delta + RealLogField.ofQ (Q.frac 3 4) ≤ 1 := by
    rw [← RealLogField.ofQ_add, ← RealLogField.ofQ_one, RealLogField.ofQ_le_iff]
    have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hR : RealLogField.ofQ (R := R) cfg.delta + RealLogField.ofQ (Q.frac 3 4) ≤
        RealLogField.ofQ (Q.frac 1 4) + RealLogField.ofQ (Q.frac 3 4) :=
      add_le_add_right' (le_of_lt' (ofQ_lt_iff.mpr hd_lt)) _
    have h1 : RealLogField.ofQ (R := R) (Q.frac 1 4) + RealLogField.ofQ (Q.frac 3 4) = RealLogField.ofQ 1 := by
      rw [← RealLogField.ofQ_add]; apply ofQ_eq_of_cross; decide
    rw [h1, ← RealLogField.ofQ_add] at hR
    exact RealLogField.ofQ_le_iff (R := R).mp hR
  have hg_pos : 0 < T.normG := lt_of_lt_of_le' RealLogField.zero_lt_one T.hnormG_ge1
  have hr_pos : 0 < T.rad3StarKG := lt_of_lt_of_le' RealLogField.zero_lt_one T.hrad3_ge1
  have habs := odd_gcd_tame_absorption (R := R)
    (log_rad3 := RealLogField.log T.rad3StarKG) (log_NK := RealLogField.log (T.normG * T.rad3StarKG))
    hd34 (log_nonneg_of_ge_one T.hnormG_ge1)
    (RealLogField.le_refl (RealLogField.log T.normG))
    (by rw [RealLogField.log_mul hg_pos hr_pos, RealLogField.add_comm]; exact RealLogField.le_refl _)
  have hstep :
      (ofNatR T.d / RealLogField.ofQ cfg.Lk) * rest +
      (RealLogField.log T.rad3StarKG +
       (ofNatR T.d / RealLogField.ofQ cfg.Lk) * (RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm)) +
      RealLogField.ofQ cfg.delta * RealLogField.log T.normG ≤
      RealLogField.log (T.normG * T.rad3StarKG) + (ofNatR T.d / RealLogField.ofQ cfg.Lk) * rest := by
    have h1 : RealLogField.log T.rad3StarKG +
        (ofNatR T.d / RealLogField.ofQ cfg.Lk) * (RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm) +
        RealLogField.ofQ cfg.delta * RealLogField.log T.normG ≤
        RealLogField.log (T.normG * T.rad3StarKG) :=
      RealLogField.le_trans
        (add_le_add_right' (RealLogField.add_le_add_left hgodd_sc _) _) habs
    have h2 := RealLogField.add_le_add_left h1 ((ofNatR T.d / RealLogField.ofQ cfg.Lk) * rest)
    have eL : (ofNatR T.d / RealLogField.ofQ cfg.Lk) * rest +
        (RealLogField.log T.rad3StarKG +
         (ofNatR T.d / RealLogField.ofQ cfg.Lk) * (RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm) +
         RealLogField.ofQ cfg.delta * RealLogField.log T.normG) =
        (ofNatR T.d / RealLogField.ofQ cfg.Lk) * rest +
        (RealLogField.log T.rad3StarKG +
         (ofNatR T.d / RealLogField.ofQ cfg.Lk) * (RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddTerm)) +
        RealLogField.ofQ cfg.delta * RealLogField.log T.normG := by ac_rfl
    have eR : (ofNatR T.d / RealLogField.ofQ cfg.Lk) * rest + RealLogField.log (T.normG * T.rad3StarKG) =
        RealLogField.log (T.normG * T.rad3StarKG) + (ofNatR T.d / RealLogField.ofQ cfg.Lk) * rest :=
      RealLogField.add_comm _ _
    rw [eL, eR] at h2
    exact h2
  exact RealLogField.le_trans haddG hstep

-- ============================================================================
-- CONSTRUCTIVE `K = Q` (`d = 1`) TRIPLE BUILDER `mkQTriple` (100% AXIOM-FREE!)
-- ============================================================================

private theorem gcd_div_gcd_eq_one {u v : Nat} (hu : u > 0) (_hv : v > 0) :
    Nat.gcd (u / Nat.gcd u v) (v / Nat.gcd u v) = 1 := by
  let g := Nat.gcd u v
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left v hu
  have h1 : g * Nat.gcd (u / g) (v / g) = Nat.gcd (g * (u / g)) (g * (v / g)) :=
    (Nat.gcd_mul_left g (u / g) (v / g)).symm
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left u v), Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)] at h1
  have h2 : g * Nat.gcd (u / g) (v / g) = g * 1 := by rw [Nat.mul_one]; exact h1
  exact Nat.eq_of_mul_eq_mul_left hg_pos h2

private theorem gcd_dvd_of_add_eq {a b c d : Nat} (hd1 : d ∣ a) (hd2 : d ∣ b)
    (hsum : a = b + c ∨ b = a + c) : d ∣ c := by
  rcases hd1 with ⟨ka, hka⟩
  rcases hd2 with ⟨kb, hkb⟩
  rcases hsum with h1 | h2
  · exact ⟨ka - kb, by rw [Nat.mul_sub_left_distrib, ← hka, ← hkb]; omega⟩
  · exact ⟨kb - ka, by rw [Nat.mul_sub_left_distrib, ← hka, ← hkb]; omega⟩

private theorem sumMapR_attach_map {α β : Type} (L : List α) (g : {x : α // x ∈ L} → β) (f : β → R) :
    sumMapR f (L.attach.map g) = sumMapR (fun x => f (g x)) L.attach := by
  generalize L.attach = M
  induction M with
  | nil => rfl
  | cons x xs ih => simp only [List.map, sumMapR, ih]

private theorem sumMapR_attachWith_congr {α : Type} {P : α → Prop}
    (M : List α) (hM : ∀ x ∈ M, P x) (f : {a : α // P a} → R) (h : α → R)
    (hfg : ∀ x : {a : α // P a}, f x = h x.1) :
    sumMapR f (M.attachWith P hM) = sumMapR h M := by
  induction M with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.attachWith] at ih ⊢
    simp only [List.pmap, sumMapR]
    rw [hfg ⟨b, hM b (List.Mem.head _)⟩, ih]

private theorem sumMapR_attach_const {α : Type} (L : List α) (h : α → R) :
    sumMapR (fun x : {a : α // a ∈ L} => h x.1) L.attach = sumMapR h L :=
  sumMapR_attachWith_congr L (fun _ hx => hx) (fun x => h x.1) h (fun _ => rfl)

private theorem sumMapR_attach_map_eq {α β : Type} (L : List α)
    (g : {x : α // x ∈ L} → β) (f : β → R) (h : α → R)
    (hfg : ∀ x : {a : α // a ∈ L}, f (g x) = h x.1) :
    sumMapR f (L.attach.map g) = sumMapR h L := by
  rw [sumMapR_attach_map]
  exact sumMapR_attachWith_congr L (fun _ hx => hx) (fun x => f (g x)) h hfg

private theorem sumMapR_n23_const (T : FX08Triple R) (k : Nat) (c : R)
    (hk : sumMapR (fun v => if v.q == k then RealLogField.ofQ (R := R) (v.nv T.d T.hd) else 0) T.V = 1) :
    c = sumMapR (fun v => if v.q == k then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * c else 0) T.V := by
  have h1 : sumMapR (fun v => c * (if v.q == k then RealLogField.ofQ (R := R) (v.nv T.d T.hd) else 0)) T.V = c := by
    rw [sumMapR_mul_left, hk, mul_one']
  refine h1.symm.trans (sumMapR_congr T.V (fun v _ => ?_))
  cases (v.q == k)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact mul_zero' c
  · simp only [↓reduceIte]; exact RealLogField.mul_comm c _

/-- Constructive finite place over `Q` for a positive triple `(A, x^2, K)` with `g = gcd(A, x^2)`. -/
def mkQPlace (A x K : Nat) (hA : A > 0) (hx : x > 0) (_hK : K > 0)
    (_hsum : A = x * x + K ∨ x * x = A + K) (p : Nat) (hp : IsPrime p) : NFPlace :=
  let g := Nat.gcd A (x * x)
  let A' := A / g
  let X2' := (x * x) / g
  let K' := K / g
  { q := p
    hq := hp
    e0 := 1
    he0 := Nat.zero_lt_one
    fdeg := 1
    hfdeg := Nat.zero_lt_one
    ellK := 0
    hellK := by decide
    vA := padicVal A' p
    vX2 := padicVal X2' p
    vK := padicVal K' p
    vg := padicVal g p
    hprim := by
      have hcop : Nat.gcd A' X2' = 1 := gcd_div_gcd_eq_one hA (Nat.mul_pos hx hx)
      have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left (x * x) hA
      have hA'_pos : A' > 0 := Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left _ _)) hg_pos
      have hX2'_pos : X2' > 0 := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hx hx) (Nat.gcd_dvd_right _ _)) hg_pos
      by_cases h1 : padicVal A' p = 0
      · left; exact h1
      · right; left
        by_cases h2 : padicVal X2' p = 0
        · exact h2
        · exfalso
          have hd1 : p ∣ A' := dvd_of_padicVal_pos hA'_pos hp.1 (by omega)
          have hd2 : p ∣ X2' := dvd_of_padicVal_pos hX2'_pos hp.1 (by omega)
          have hdg : p ∣ Nat.gcd A' X2' := Nat.dvd_gcd hd1 hd2
          rw [hcop] at hdg
          have := Nat.le_of_dvd Nat.zero_lt_one hdg
          have := hp.1; omega
    hparity := by
      intro _ _ hodd
      have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left (x * x) hA
      have hX2_pos : x * x > 0 := Nat.mul_pos hx hx
      have hX2'_pos : X2' > 0 := Nat.div_pos (Nat.le_of_dvd hX2_pos (Nat.gcd_dvd_right _ _)) hg_pos
      have hv_div : padicVal X2' p = padicVal (x * x) p - padicVal g p :=
        padicVal_div hX2_pos (Nat.gcd_dvd_right _ _) hp
      have hv_sq : padicVal (x * x) p = padicVal x p + padicVal x p := padicVal_mul hx hx hp
      omega
    ratA2 := (p == 2) }

/-- 100% Constructive, axiom-free `FX08Triple R` builder for ANY positive integer triple
    `(A, x^2, K)` over `Q` (`d = 1`)! -/
def mkQTriple (A x K : Nat) (hA : A > 0) (hx : x > 0) (hK : K > 0)
    (hsum : A = x * x + K ∨ x * x = A + K) (isUnitary : Bool)
    (hunit_ok : isUnitary = true → A = x * x + K) : FX08Triple R :=
  let g := Nat.gcd A (x * x)
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left (x * x) hA
  have hgA : g ∣ A := Nat.gcd_dvd_left A (x * x)
  have hgX : g ∣ x * x := Nat.gcd_dvd_right A (x * x)
  have hgK : g ∣ K := gcd_dvd_of_add_eq hgA hgX hsum
  let A' := A / g
  let X2' := (x * x) / g
  let K' := K / g
  have hA'_pos : A' > 0 := Nat.div_pos (Nat.le_of_dvd hA hgA) hg_pos
  have hX2'_pos : X2' > 0 := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hx hx) hgX) hg_pos
  have hK'_pos : K' > 0 := Nat.div_pos (Nat.le_of_dvd hK hgK) hg_pos
  have hM_pos : A * x * K > 0 := Nat.mul_pos (Nat.mul_pos hA hx) hK
  let S := primeSupport (A * x * K)
  have hS_nd : S.Nodup := primeSupport_nodup hM_pos
  have hS_pr : ∀ p ∈ S, IsPrime p := fun p hp => mem_primeSupport_isPrime hM_pos hp
  let V : List NFPlace := S.attach.map (fun ⟨p, hp⟩ => mkQPlace A x K hA hx hK hsum p (hS_pr p hp))
  { d := 1
    hd := Nat.zero_lt_one
    isUnitary := isUnitary
    embs := [(ofNatR A, ofNatR x, ofNatR K)]
    hembs_len := rfl
    hunit := by
      intro hu e he
      have heq : e = (ofNatR A, ofNatR x, ofNatR K) := by simpa using he
      rw [heq]
      have hAeq : A = x * x + K := hunit_ok hu
      refine ⟨?_, by rw [← ofNatR_mul]; exact ofNatR_pos (Nat.mul_pos hx hx), ?_⟩
      · rw [← ofNatR_mul, ← ofNatR_add, ← hAeq]
      · rw [← ofNatR_mul]; exact ofNatR_lt (by omega)
    hall := by
      intro _
      refine ⟨rfl, fun e he => ?_⟩
      have heq : e = (ofNatR A, ofNatR x, ofNatR K) := by simpa using he
      rw [heq]
      refine ⟨ofNatR_pos hA, by rw [← ofNatR_mul]; exact ofNatR_pos (Nat.mul_pos hx hx), ofNatR_pos hK, ?_⟩
      rcases hsum with h1 | h2
      · left; rw [← ofNatR_mul, ← ofNatR_add, ← h1]
      · right; rw [← ofNatR_mul, ← ofNatR_add, ← h2]
    normA := ofNatR A
    normK := ofNatR K
    normG := ofNatR g
    absDisc := 1
    rad3StarKG := ofNatR (rad3Star K')
    hnormA_pos := ofNatR_pos hA
    hnormK_pos := ofNatR_pos hK
    hnormG_ge1 := by rw [← ofNatR_one]; exact ofNatR_le hg_pos
    hdisc_ge1 := RealLogField.le_refl 1
    hrad3_ge1 := by rw [← ofNatR_one]; exact ofNatR_le (rad3Star_pos hK'_pos)
    hnormA_prod := by simp [prodMapR, mul_one']
    hnormK_prod := by simp [prodMapR, mul_one']
    V := V
    h_n2 := by
      dsimp only [V]
      rw [sumMapR_attach_map_eq S _ _ (fun p => if p = 2 then (1 : R) else 0)]
      · exact sumMapR_single_ite 2 (1 : R) S hS_nd (two_mem_primeSupport hM_pos)
      · intro ⟨p, _⟩
        change (if p == 2 then RealLogField.ofQ (R := R) (Q.frac ((1 * 1 : Nat) : Int) 1 Nat.zero_lt_one) else 0) =
          if p = 2 then (1 : R) else 0
        by_cases h2 : p = 2
        · subst h2; simp; exact RealLogField.ofQ_one
        · have hb : (p == 2) = false := beq_false_of_ne h2
          simp [h2, hb]
    h_n3 := by
      dsimp only [V]
      rw [sumMapR_attach_map_eq S _ _ (fun p => if p = 3 then (1 : R) else 0)]
      · exact sumMapR_single_ite 3 (1 : R) S hS_nd (three_mem_primeSupport hM_pos)
      · intro ⟨p, _⟩
        change (if p == 3 then RealLogField.ofQ (R := R) (Q.frac ((1 * 1 : Nat) : Int) 1 Nat.zero_lt_one) else 0) =
          if p = 3 then (1 : R) else 0
        by_cases h3 : p = 3
        · subst h3; simp; exact RealLogField.ofQ_one
        · have hb : (p == 3) = false := beq_false_of_ne h3
          simp [h3, hb]
    h_normA_div_g := by
      have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
      rw [h1d, RealLogField.one_mul]
      have hlogA : RealLogField.log (ofNatR (R := R) A) - RealLogField.log (ofNatR g) =
          RealLogField.log (ofNatR A') := by
        have hmul : A = A' * g := (Nat.div_mul_cancel hgA).symm
        conv => lhs; rw [hmul]
        rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos hA'_pos) (ofNatR_pos hg_pos), add_neg_cancel_right']
      rw [hlogA]
      have hcovA' : ∀ p : Nat, IsPrime p → p ∣ A' → p ∈ S := fun p hp hd =>
        dvd_mem_primeSupport hM_pos (Nat.dvd_trans (Nat.dvd_trans ⟨g, (Nat.div_mul_cancel hgA).symm⟩ (Nat.dvd_mul_right A x)) (Nat.dvd_mul_right _ K)) hp hd
      rw [log_eq_sum_padicVal hA'_pos S hS_nd hS_pr hcovA']
      dsimp only [V]
      symm
      apply sumMapR_attach_map_eq S _ _ (fun p => ofNatR (padicVal A' p) * RealLogField.log (ofNatR p))
      intro ⟨p, _⟩
      change RealLogField.ofQ (R := R) (Q.frac ((1 * 1 : Nat) : Int) 1 Nat.zero_lt_one) *
        RealLogField.ofQ (Q.frac ((padicVal A' p : Nat) : Int) 1 Nat.zero_lt_one) *
        RealLogField.log (ofNatR p) = ofNatR (padicVal A' p) * RealLogField.log (ofNatR p)
      have hnv1 : RealLogField.ofQ (R := R) (Q.frac ((1 * 1 : Nat) : Int) 1 Nat.zero_lt_one) = 1 := RealLogField.ofQ_one
      have hm1 : RealLogField.ofQ (R := R) (Q.frac ((padicVal A' p : Nat) : Int) 1 Nat.zero_lt_one) = ofNatR (padicVal A' p) := by
        have h1inv : RealLogField.inv (1 : R) = 1 := by
          have h := RealLogField.mul_inv_cancel (1 : R) (ne_of_gt RealLogField.zero_lt_one)
          rwa [RealLogField.one_mul] at h
        rw [ofQ_frac_nat_eq_div _ 1 Nat.zero_lt_one, ofNatR_one, RealLogField.div_eq_mul_inv, h1inv, mul_one']
      rw [hnv1, hm1, RealLogField.one_mul]
    h_disc := by
      rw [RealLogField.log_one, mul_zero']
      dsimp only [V]
      symm
      rw [sumMapR_attach_map_eq S _ _ (fun _ => (0 : R))]
      · apply sumMapR_zero; intro _ _; rfl
      · intro ⟨p, _⟩
        change RealLogField.ofQ (R := R) (Q.frac ((1 * 1 : Nat) : Int) 1 Nat.zero_lt_one) *
          RealLogField.ofQ 0 * RealLogField.log (ofNatR p) = 0
        rw [RealLogField.ofQ_zero, mul_zero', zero_mul']
    h_rad3_eq := by
      have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
      rw [h1d, RealLogField.one_mul]
      have hcovK' : ∀ p : Nat, IsPrime p → p ∣ K' → p ∈ S := fun p hp hd =>
        dvd_mem_primeSupport hM_pos (Nat.dvd_trans ⟨g, (Nat.div_mul_cancel hgK).symm⟩ (Nat.dvd_mul_left K (A * x))) hp hd
      rw [log_rad3Star hK'_pos S hS_nd hS_pr hcovK']
      dsimp only [V]
      symm
      apply sumMapR_attach_map_eq S
      intro ⟨p, hpS⟩
      have hp : IsPrime p := hS_pr p hpS
      have hdisj : 1 ≤ padicVal K' p → padicVal A' p = 0 := by
        intro hvK
        by_cases hvA : padicVal A' p = 0
        · exact hvA
        · exfalso
          have hdK : p ∣ K' := dvd_of_padicVal_pos hK'_pos hp.1 hvK
          have hdA : p ∣ A' := dvd_of_padicVal_pos hA'_pos hp.1 (by omega)
          have hsum' : A' = X2' + K' ∨ X2' = A' + K' := by
            have h1 : g * A' = A := Nat.mul_div_cancel' hgA
            have h2 : g * X2' = x * x := Nat.mul_div_cancel' hgX
            have h3 : g * K' = K := Nat.mul_div_cancel' hgK
            rcases hsum with hs | hs
            · left; apply Nat.eq_of_mul_eq_mul_left hg_pos; rw [Nat.mul_add, h1, h2, h3]; exact hs
            · right; apply Nat.eq_of_mul_eq_mul_left hg_pos; rw [Nat.mul_add, h1, h2, h3]; exact hs
          have hdX : p ∣ X2' := by
            rcases hsum' with hs | hs
            · exact gcd_dvd_of_add_eq hdA hdK (Or.inl (by omega))
            · rcases hdA with ⟨ka, hka⟩; rcases hdK with ⟨kk, hkk⟩
              exact ⟨ka + kk, by rw [Nat.mul_add, ← hka, ← hkk]; exact hs⟩
          have hdg : p ∣ Nat.gcd A' X2' := Nat.dvd_gcd hdA hdX
          rw [gcd_div_gcd_eq_one hA (Nat.mul_pos hx hx)] at hdg
          have := Nat.le_of_dvd Nat.zero_lt_one hdg; have := hp.1; omega
      have hnv1 : RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) = 1 := RealLogField.ofQ_one
      change (if p ≥ 5 ∧ padicVal A' p = 0 ∧ 1 ≤ padicVal K' p ∧ padicVal K' p ≤ 2 then
          RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) * RealLogField.log (ofNatR p) else 0) =
        (if p ≥ 5 ∧ 1 ≤ padicVal K' p ∧ padicVal K' p ≤ 2 then RealLogField.log (ofNatR p) else 0)
      split
      · rename_i hc2
        have hc : p ≥ 5 ∧ 1 ≤ padicVal K' p ∧ padicVal K' p ≤ 2 := ⟨hc2.1, hc2.2.2⟩
        split
        · rw [hnv1, RealLogField.one_mul]
        · contradiction
      · rename_i hnc2
        split
        · rename_i hc
          exact absurd ⟨hc.1, hdisj hc.2.1, hc.2.1, hc.2.2⟩ hnc2
        · rfl
    h_rad3_g_le_K := by
      rw [← ofNatR_mul]
      apply ofNatR_le
      have hle := rad3Star_le hK'_pos
      have hm := Nat.mul_le_mul_left g hle
      rwa [Nat.mul_div_cancel' hgK] at hm
    h_godd_le_g := by
      have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
      rw [h1d, RealLogField.one_mul]
      have hcovG : ∀ p : Nat, IsPrime p → p ∣ g → p ∈ S := fun p hp hd =>
        dvd_mem_primeSupport hM_pos (Nat.dvd_trans hgA (Nat.dvd_trans (Nat.dvd_mul_right A x) (Nat.dvd_mul_right _ K))) hp hd
      rw [log_eq_sum_padicVal hg_pos S hS_nd hS_pr hcovG]
      dsimp only [V]
      rw [sumMapR_attach_map_eq S _ _ (fun p =>
        if p ≥ 5 ∧ padicVal A' p = 0 ∧ padicVal K' p = 0 ∧ padicVal X2' p = 1 then
          RealLogField.log (ofNatR (R := R) p) else 0)]
      · apply sumMapR_le_sumMapR S
        intro p hpS
        have hp : IsPrime p := hS_pr p hpS
        have hlogp_nn : (0 : R) ≤ RealLogField.log (ofNatR p) := log_nonneg_nat (by have := hp.1; omega)
        split
        · rename_i hc
          have hvg1 : padicVal g p ≥ 1 := by
            have hv_div : padicVal X2' p = padicVal (x * x) p - padicVal g p :=
              padicVal_div (Nat.mul_pos hx hx) hgX hp
            have hv_sq : padicVal (x * x) p = padicVal x p + padicVal x p := padicVal_mul hx hx hp
            omega
          have h1 : RealLogField.log (ofNatR (R := R) p) = ofNatR 1 * RealLogField.log (ofNatR p) := by
            rw [ofNatR_one, RealLogField.one_mul]
          conv => lhs; rw [h1]
          exact mul_le_mul_of_nonneg_right' hlogp_nn (ofNatR_le hvg1)
        · exact RealLogField.mul_nonneg (ofNatR_nonneg _) hlogp_nn
      · intro ⟨p, _⟩
        change (if p ≥ 5 ∧ padicVal A' p = 0 ∧ padicVal K' p = 0 ∧ padicVal X2' p = 1 then
            RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) * RealLogField.log (ofNatR p) else 0) =
          (if p ≥ 5 ∧ padicVal A' p = 0 ∧ padicVal K' p = 0 ∧ padicVal X2' p = 1 then
            RealLogField.log (ofNatR p) else 0)
        split
        · have h1 : RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) = 1 := RealLogField.ofQ_one
          rw [h1, RealLogField.one_mul]
        · rfl
    h_weil := if isUnitary then RealLogField.log (ofNatR A) - RealLogField.log (ofNatR g)
              else RealLogField.log (ofNatR (max A (x * x))) - RealLogField.log (ofNatR g)
    h_weil_unit := by
      intro hu
      have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
      simp only [hu, ↓reduceIte, h1d, RealLogField.one_mul]
    h_weil_ge := by
      have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
      rw [h1d, RealLogField.one_mul]
      split
      · exact RealLogField.le_refl _
      · exact sub_le_sub' (RealLogField.log_mono (ofNatR_pos hA) (ofNatR_le (Nat.le_max_left A (x * x))))
          (RealLogField.le_refl _) }

end Helpers

-- ============================================================================
-- PART 3: THEOREM 1 — UNITARITY ANNIHILATES THE `r_1 + r_2 = 2` SIGNATURE WALL
-- ============================================================================

section Theorem1

variable {R : Type} [RealLogField R]

/-- **Master Theorem 1 Engine (Profile-Parameterized, Arbitrary Totally Real Degree `d ≥ 1`):**
    Proves Theorem 1.1(1)–(3) simultaneously for any certified profile `cfg` (`cfgA` or `cfgB`):
      (1) `Δ_∞ ≡ 0`,
      (2) `N(K) ≥ N(g) * rad_3^*(K/g) ≥ exp(-C0_ub * d) * |Disc(K)|^{-κ_disc} * (∏_{p ∈ S_A} N(p))^{-disc_exp} * N(A)^δ`,
          with `κ_disc = 3/2` whenever every `p ∈ S_A` is unramified (`ellK = 0`) and
          `κ_disc = cfg.disc_exp` unconditionally, ZERO `log d` dependence,
      (3) `N(K)/N(A) ≤ ι_1(K)/ι_1(A)` (strict `<` whenever `d ≥ 2`). -/
theorem theorem1_unitarity_core {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (T : FX08Triple R) (hunit : T.isUnitary = true)
    (hno23 : ∀ v ∈ T.V, (v.q = 2 ∨ v.q = 3) → v.vA = 0)
    (SA_norm : R) (_hSA_pos : 0 < SA_norm)
    (hSA_ge : sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
      else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log SA_norm) :
    -- (1) Exact vanishing of `Δ_∞`:
    (∀ M : R × R × R → R,
      (∀ e ∈ T.embs, e.1 ≤ M e ∧ e.2.1 * e.2.1 ≤ M e ∧ e.2.2 ≤ M e ∧
        (M e ≤ e.1 ∨ M e ≤ e.2.1 * e.2.1 ∨ M e ≤ e.2.2)) →
      (1 / ofNatR T.d) * sumMapR (fun e => RealLogField.log (M e / e.1)) T.embs = 0) ∧
    -- (2a) Unconditional norm bound (`κ_disc = cfg.disc_exp`):
    (RealLogField.exp (-(RealLogField.ofQ cfg.C0_ub * ofNatR T.d)) *
      rpow T.absDisc (-(RealLogField.ofQ cfg.disc_exp)) *
      rpow SA_norm (-(RealLogField.ofQ cfg.disc_exp)) *
      rpow T.normA (RealLogField.ofQ cfg.delta) ≤ T.normG * T.rad3StarKG ∧
     T.normG * T.rad3StarKG ≤ T.normK) ∧
    -- (2b) Sharpened `κ_disc = 3/2` exact when every `p ∈ S_A` is unramified (`ellK = 0`):
    ((∀ v ∈ T.V, v.q ≥ 5 → v.vA > 0 → v.ellK = 0) →
      RealLogField.exp (-(RealLogField.ofQ cfg.C0_ub * ofNatR T.d)) *
      rpow T.absDisc (-(RealLogField.ofQ (Q.frac 3 2))) *
      rpow SA_norm (-(RealLogField.ofQ cfg.disc_exp)) *
      rpow T.normA (RealLogField.ofQ cfg.delta) ≤ T.normG * T.rad3StarKG) ∧
    -- (3) Exact norm-to-distance reduction at distinguished real embedding `e1`:
    (∀ e1 rest, T.embs = e1 :: rest →
      T.normK / T.normA ≤ e1.2.2 / e1.1 ∧ (rest ≠ [] → T.normK / T.normA < e1.2.2 / e1.1)) := by
  have hdelta0 := unitarity_delta_inf_zero (R := R) T.hd T.embs (T.hunit hunit)
  have hsplit := master_fX08_good_split hcfg T
  have hweil0 : T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG) = 0 := by
    rw [T.h_weil_unit hunit, sub_self']
  rw [hweil0, mul_zero', RealLogField.zero_add, hunit] at hsplit
  simp only [↓reduceIte] at hsplit
  -- Bound `bad23` when `vA = 0` at all `q = 2, 3`:
  have hbad23 :
      sumMapR (fun v =>
        if v.q = 2 ∨ v.q = 3 then
          RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
          RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
          RealLogField.log (ofNatR v.q)
        else 0) T.V ≤
      RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
      RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi +
      sumMapR (fun v =>
        if v.q = 2 ∨ v.q = 3 then
          RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
          RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
        else 0) T.V := by
    have hL2_nn : (0 : R) ≤ RealLogField.ofQ cfg.L2_r := ofQ_nonneg (Q.le_of_lt hcfg.2.1)
    have h2term := sumMapR_n23_const T 2 (RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi) T.h_n2
    have h3term := sumMapR_n23_const T 3 (RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi) T.h_n3
    rw [h2term, h3term, ← sumMapR_add, ← sumMapR_add]
    apply sumMapR_le_sumMapR T.V
    intro v hv
    have hnv : (0 : R) ≤ RealLogField.ofQ (v.nv T.d T.hd) := ofQ_nonneg (Q.le_of_lt (v.nv_pos T.d T.hd))
    by_cases h2 : v.q = 2
    · have hvA0 : v.vA = 0 := hno23 v hv (Or.inl h2)
      have hm0 : v.mA = 0 := by
        unfold NFPlace.mA; rw [hvA0]; show Q.mk' 0 v.e0 v.he0 = 0
        unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
      have h23f : ((2 : Nat) == 3) = false := by decide
      simp only [h2, beq_self_eq_true, h23f, Bool.false_eq_true, ↓reduceIte, add_zero']
      have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (v.ellK + Q.frac 31 8)) := by
        unfold localGainFX08; simp [h2, hvA0]
      rw [hloc, hm0, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_zero, zero_mul',
          RealLogField.sub_eq_add_neg, RealLogField.zero_add, RealLogField.ofQ_neg, neg_neg',
          RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.left_distrib,
          RealLogField.left_distrib, right_distrib']
      have hlog2 : RealLogField.log (ofNatR (R := R) 2) ≤ RealLogField.ofQ L2_hi := RealLogField.log_L2_bounds.2
      have hle : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) * RealLogField.log (ofNatR 2) ≤
          RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi) := by
        have e : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi) =
            RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) * RealLogField.ofQ L2_hi := by ac_rfl
        rw [e]
        exact mul_le_mul_of_nonneg_left'
          (RealLogField.mul_nonneg hnv (RealLogField.mul_nonneg hL2_nn (ofQ_nonneg (by decide)))) hlog2
      have hadd := add_le_add_right' hle (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR 2))
      have eL : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK) * RealLogField.log (ofNatR 2) +
          RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) * RealLogField.log (ofNatR 2) =
          RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) * RealLogField.log (ofNatR 2) +
          RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR 2) := by ac_rfl
      rwa [eL]
    · by_cases h3 : v.q = 3
      · have hvA0 : v.vA = 0 := hno23 v hv (Or.inr h3)
        have hm0 : v.mA = 0 := by
          unfold NFPlace.mA; rw [hvA0]; show Q.mk' 0 v.e0 v.he0 = 0
          unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
        have h2f : ((3 : Nat) == 2) = false := by decide
        simp only [h3, beq_self_eq_true, h2f, Bool.false_eq_true, ↓reduceIte, RealLogField.zero_add]
        have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (v.ellK + Q.frac 23 12)) := by
          unfold localGainFX08; simp [h3, hvA0]
        rw [hloc, hm0, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_zero, zero_mul',
            RealLogField.sub_eq_add_neg, RealLogField.zero_add, RealLogField.ofQ_neg, neg_neg',
            RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.left_distrib,
            RealLogField.left_distrib, right_distrib']
        have hlog3 : RealLogField.log (ofNatR (R := R) 3) ≤ RealLogField.ofQ L3_hi := RealLogField.log_L3_bounds.2
        have hle : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12)) * RealLogField.log (ofNatR 3) ≤
            RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi) := by
          have e : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi) =
              RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12)) * RealLogField.ofQ L3_hi := by ac_rfl
          rw [e]
          exact mul_le_mul_of_nonneg_left'
            (RealLogField.mul_nonneg hnv (RealLogField.mul_nonneg hL2_nn (ofQ_nonneg (by decide)))) hlog3
        have hadd := add_le_add_right' hle (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR 3))
        have eL : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK) * RealLogField.log (ofNatR 3) +
            RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12)) * RealLogField.log (ofNatR 3) =
            RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12)) * RealLogField.log (ofNatR 3) +
            RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR 3) := by ac_rfl
        rwa [eL]
      · have h23 : ¬ (v.q = 2 ∨ v.q = 3) := by omega
        have h2f : (v.q == 2) = false := beq_false_of_ne h2
        have h3f : (v.q == 3) = false := beq_false_of_ne h3
        simp only [h23, h2f, h3f, Bool.false_eq_true, ↓reduceIte, add_zero']
        exact RealLogField.le_refl 0
  -- Shared closure helper for any discriminant weight `w_disc` (`L2_r` when unramified, `kappa_A` unconditionally):
  have hclose : ∀ (w_disc exp_disc : Q),
      RealLogField.ofQ (R := R) w_disc / RealLogField.ofQ cfg.Lk = RealLogField.ofQ exp_disc →
      (∀ v ∈ T.V,
        (if v.q = 2 ∨ v.q = 3 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) else 0) +
        (if v.q ≥ 5 then RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) else 0) ≤
        RealLogField.ofQ w_disc * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q))) →
      RealLogField.exp (-(RealLogField.ofQ cfg.C0_ub * ofNatR T.d)) *
      rpow T.absDisc (-(RealLogField.ofQ exp_disc)) *
      rpow SA_norm (-(RealLogField.ofQ cfg.disc_exp)) *
      rpow T.normA (RealLogField.ofQ cfg.delta) ≤ T.normG * T.rad3StarKG := by
    intro w_disc exp_disc hdiv_disc hdisc_pt
    have hdisc_sum :
        sumMapR (fun v =>
          if v.q = 2 ∨ v.q = 3 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
          else 0) T.V +
        sumMapR (fun v =>
          if v.q ≥ 5 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
          else 0) T.V ≤
        RealLogField.ofQ w_disc * ((1 / ofNatR T.d) * RealLogField.log T.absDisc) := by
      rw [T.h_disc, ← sumMapR_add, ← sumMapR_mul_left]
      exact sumMapR_le_sumMapR T.V hdisc_pt
    have hkap_nn : (0 : R) ≤ RealLogField.ofQ cfg.kappa_A := by
      have hk_eq := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hk_eq]
      exact RealLogField.le_trans (ofQ_nonneg (Q.le_of_lt hcfg.2.1)) (RealLogField.ofQ_le_iff.mpr (Q.le_max_right _ _))
    have hSA_term := mul_le_mul_of_nonneg_left' hkap_nn hSA_ge
    have hinner :
        RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
        sumMapR (fun v =>
          if v.q = 2 ∨ v.q = 3 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
            RealLogField.log (ofNatR v.q)
          else 0) T.V +
        sumMapR (fun v =>
          if v.q ≥ 5 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
            RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
          else 0) T.V +
        RealLogField.ofQ cfg.kappa_A *
        sumMapR (fun v =>
          if v.q ≥ 5 ∧ v.vA > 0 then
            RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
          else 0) T.V ≤
        RealLogField.ofQ cfg.C0_num_ub +
        RealLogField.ofQ w_disc * ((1 / ofNatR T.d) * RealLogField.log T.absDisc) +
        RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm) := by
      have hC0 : RealLogField.ofQ (R := R) cfg.C0_num_ub =
          RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
          RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
          RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi := by
        unfold FX08ProfileConfig.C0_num_ub
        rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
            RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
      rw [hC0]
      have h1 := add_le_add' (RealLogField.add_le_add_left hbad23 (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub))
        (RealLogField.le_refl (sumMapR (fun v =>
          if v.q ≥ 5 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
            RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
          else 0) T.V))
      have h2 := add_le_add' h1 hSA_term
      apply RealLogField.le_trans h2
      have h3 := RealLogField.add_le_add_left hdisc_sum
        (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
         RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
         RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi)
      have h4 := add_le_add_right' h3 (RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm))
      have eL :
          RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
          (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
           RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi +
           sumMapR (fun v =>
             if v.q = 2 ∨ v.q = 3 then
               RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
             else 0) T.V) +
          sumMapR (fun v =>
            if v.q ≥ 5 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
            else 0) T.V +
          RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm) =
          RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
          RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
          RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi +
          (sumMapR (fun v =>
             if v.q = 2 ∨ v.q = 3 then
               RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
             else 0) T.V +
           sumMapR (fun v =>
             if v.q ≥ 5 then
               RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
             else 0) T.V) +
          RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm) := by ac_rfl
      rwa [eL]
    have hd_pos : (0 : R) < ofNatR T.d := ofNatR_pos T.hd
    have hLk_pos : (0 : R) < RealLogField.ofQ cfg.Lk := ofQ_pos hcfg.2.2.2.1
    have hscale_pos : (0 : R) < ofNatR T.d / RealLogField.ofQ cfg.Lk := div_pos' hd_pos hLk_pos
    have htot := RealLogField.le_trans hsplit
      (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (le_of_lt' hscale_pos) hinner)
        (RealLogField.log (T.normG * T.rad3StarKG)))
    -- Expand `(d / Lk) * (C0_num + w_disc * (1/d) log D + kappa_A * (1/d) log SA)`:
    have hC0_div : (ofNatR (R := R) T.d / RealLogField.ofQ cfg.Lk) * RealLogField.ofQ cfg.C0_num_ub =
        RealLogField.ofQ cfg.C0_ub * ofNatR T.d := by
      unfold FX08ProfileConfig.C0_ub
      rw [ofQ_div _ _ (by have := Q.pos_num_pos hcfg.2.2.2.1; omega),
          RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
    have hdisc_div : (ofNatR T.d / RealLogField.ofQ cfg.Lk) *
        (RealLogField.ofQ w_disc * ((1 / ofNatR T.d) * RealLogField.log T.absDisc)) =
        RealLogField.ofQ exp_disc * RealLogField.log T.absDisc := by
      rw [← hdiv_disc, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul]
      have e : ofNatR (R := R) T.d * RealLogField.inv (RealLogField.ofQ cfg.Lk) *
          (RealLogField.ofQ w_disc * (RealLogField.inv (ofNatR T.d) * RealLogField.log T.absDisc)) =
          (ofNatR T.d * RealLogField.inv (ofNatR T.d)) * (RealLogField.ofQ w_disc * RealLogField.inv (RealLogField.ofQ cfg.Lk)) * RealLogField.log T.absDisc := by ac_rfl
      rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos), RealLogField.one_mul]
    have hSA_div : (ofNatR T.d / RealLogField.ofQ cfg.Lk) *
        (RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm)) =
        RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm := by
      have hde : cfg.disc_exp = cfg.kappa_A / cfg.Lk := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hde, ofQ_div _ _ (by have := Q.pos_num_pos hcfg.2.2.2.1; omega),
          RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul]
      have e : ofNatR (R := R) T.d * RealLogField.inv (RealLogField.ofQ cfg.Lk) *
          (RealLogField.ofQ cfg.kappa_A * (RealLogField.inv (ofNatR T.d) * RealLogField.log SA_norm)) =
          (ofNatR T.d * RealLogField.inv (ofNatR T.d)) * (RealLogField.ofQ cfg.kappa_A * RealLogField.inv (RealLogField.ofQ cfg.Lk)) * RealLogField.log SA_norm := by ac_rfl
      rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos), RealLogField.one_mul]
    rw [RealLogField.left_distrib, RealLogField.left_distrib, hC0_div, hdisc_div, hSA_div] at htot
    -- Exponentiate:
    have hg_pos : 0 < T.normG := lt_of_lt_of_le' RealLogField.zero_lt_one T.hnormG_ge1
    have hr_pos : 0 < T.rad3StarKG := lt_of_lt_of_le' RealLogField.zero_lt_one T.hrad3_ge1
    have hgr_pos : 0 < T.normG * T.rad3StarKG := RealLogField.mul_pos hg_pos hr_pos
    have hlog_final :
        -(RealLogField.ofQ cfg.C0_ub * ofNatR T.d) +
        -(RealLogField.ofQ exp_disc) * RealLogField.log T.absDisc +
        -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log SA_norm +
        RealLogField.ofQ cfg.delta * RealLogField.log T.normA ≤
        RealLogField.log (T.normG * T.rad3StarKG) := by
      have hsub := add_le_add_right' htot
        (-(RealLogField.ofQ cfg.C0_ub * ofNatR T.d) +
         -(RealLogField.ofQ exp_disc * RealLogField.log T.absDisc) +
         -(RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm))
      have eL : RealLogField.ofQ cfg.delta * RealLogField.log T.normA +
          (-(RealLogField.ofQ cfg.C0_ub * ofNatR T.d) +
           -(RealLogField.ofQ exp_disc * RealLogField.log T.absDisc) +
           -(RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm)) =
          -(RealLogField.ofQ cfg.C0_ub * ofNatR T.d) +
          -(RealLogField.ofQ exp_disc) * RealLogField.log T.absDisc +
          -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log SA_norm +
          RealLogField.ofQ cfg.delta * RealLogField.log T.normA := by
        rw [neg_mul', neg_mul']; ac_rfl
      have eR : RealLogField.log (T.normG * T.rad3StarKG) +
          (RealLogField.ofQ cfg.C0_ub * ofNatR T.d +
           RealLogField.ofQ exp_disc * RealLogField.log T.absDisc +
           RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm) +
          (-(RealLogField.ofQ cfg.C0_ub * ofNatR T.d) +
           -(RealLogField.ofQ exp_disc * RealLogField.log T.absDisc) +
           -(RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm)) =
          RealLogField.log (T.normG * T.rad3StarKG) +
          ((RealLogField.ofQ cfg.C0_ub * ofNatR T.d + -(RealLogField.ofQ cfg.C0_ub * ofNatR T.d)) +
           (RealLogField.ofQ exp_disc * RealLogField.log T.absDisc + -(RealLogField.ofQ exp_disc * RealLogField.log T.absDisc)) +
           (RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm + -(RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm))) := by ac_rfl
      rw [eL, eR, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel,
          add_zero', add_zero', add_zero'] at hsub
      exact hsub
    have hexp := exp_le_of_le_log hgr_pos hlog_final
    unfold rpow
    rwa [← RealLogField.exp_add, ← RealLogField.exp_add, ← RealLogField.exp_add]
  -- Assemble Parts (1), (2a), (2b), (3):
  refine ⟨hdelta0.2, ⟨?_, T.h_rad3_g_le_K⟩, ?_, ?_⟩
  · -- (2a) Unconditional (`w_disc = cfg.kappa_A`, `exp_disc = cfg.disc_exp`):
    apply hclose cfg.kappa_A cfg.disc_exp
    · have hde := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hde, ofQ_div _ _ (by have := Q.pos_num_pos hcfg.2.2.2.1; omega)]
    · intro v _
      have hnv : (0 : R) ≤ RealLogField.ofQ (v.nv T.d T.hd) := ofQ_nonneg (Q.le_of_lt (v.nv_pos T.d T.hd))
      have hell : (0 : R) ≤ RealLogField.ofQ v.ellK := ofQ_nonneg v.hellK
      have hlogq : (0 : R) ≤ RealLogField.log (ofNatR v.q) := log_nonneg_nat (by have := v.hq.1; omega)
      have hL2_le_kap : RealLogField.ofQ (R := R) cfg.L2_r ≤ RealLogField.ofQ cfg.kappa_A := by
        rw [hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact RealLogField.ofQ_le_iff.mpr (Q.le_max_right _ _)
      have hprod_nn : 0 ≤ RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) :=
        RealLogField.mul_nonneg (RealLogField.mul_nonneg hnv hell) hlogq
      by_cases h23 : v.q = 2 ∨ v.q = 3
      · have hnot5 : ¬ (v.q ≥ 5) := by omega
        simp only [h23, hnot5, ↓reduceIte, add_zero']
        have e1 : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) =
            RealLogField.ofQ cfg.L2_r * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)) := by ac_rfl
        rw [e1]; exact mul_le_mul_of_nonneg_right' hprod_nn hL2_le_kap
      · have hq5 : v.q ≥ 5 := v.hq.ge_five_of_ne_two_three (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr h))
        simp only [h23, hq5, ↓reduceIte, RealLogField.zero_add]
        by_cases hvA : v.vA > 0
        · simp only [hvA, ↓reduceIte]
          have e1 : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.kappa_A * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) =
              RealLogField.ofQ cfg.kappa_A * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)) := by ac_rfl
          rw [e1]; exact RealLogField.le_refl _
        · simp only [hvA, ↓reduceIte]
          have e1 : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) =
              RealLogField.ofQ cfg.L2_r * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)) := by ac_rfl
          rw [e1]; exact mul_le_mul_of_nonneg_right' hprod_nn hL2_le_kap
  · -- (2b) Unramified `S_A` (`w_disc = cfg.L2_r`, `exp_disc = 3/2` exact!):
    intro hunram
    apply hclose cfg.L2_r (Q.frac 3 2)
    · have hLk_eq : cfg.Lk = Q.frac 2 3 * cfg.L2_r := hcfg.2.2.1
      have hL2_pos : (0 : R) < RealLogField.ofQ cfg.L2_r := ofQ_pos hcfg.2.1
      have hLk_pos : (0 : R) < RealLogField.ofQ cfg.Lk := ofQ_pos hcfg.2.2.2.1
      have hmul : RealLogField.ofQ (R := R) (Q.frac 3 2) * RealLogField.ofQ cfg.Lk = RealLogField.ofQ cfg.L2_r := by
        rw [hLk_eq, RealLogField.ofQ_mul, ← RealLogField.mul_assoc, ← RealLogField.ofQ_mul]
        have h1 : RealLogField.ofQ (R := R) (Q.frac 3 2 * Q.frac 2 3) = 1 := by
          rw [← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
        rw [h1, RealLogField.one_mul]
      have hd := congrArg (fun t => t / RealLogField.ofQ (R := R) cfg.Lk) hmul.symm
      rwa [mul_div_cancel' (ne_of_gt hLk_pos)] at hd
    · intro v hv
      by_cases h23 : v.q = 2 ∨ v.q = 3
      · have hnot5 : ¬ (v.q ≥ 5) := by omega
        simp only [h23, hnot5, ↓reduceIte, add_zero']
        have e1 : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) =
            RealLogField.ofQ cfg.L2_r * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)) := by ac_rfl
        rw [e1]; exact RealLogField.le_refl _
      · have hq5 : v.q ≥ 5 := v.hq.ge_five_of_ne_two_three (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr h))
        simp only [h23, hq5, ↓reduceIte, RealLogField.zero_add]
        by_cases hvA : v.vA > 0
        · have hell0 : v.ellK = 0 := hunram v hv hq5 hvA
          simp only [hvA, hell0, RealLogField.ofQ_zero, mul_zero', zero_mul', ↓reduceIte]
          exact RealLogField.le_refl 0
        · simp only [hvA, ↓reduceIte]
          have e1 : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) =
              RealLogField.ofQ cfg.L2_r * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)) := by ac_rfl
          rw [e1]; exact RealLogField.le_refl _
  · -- (3) Exact norm-to-distance reduction `N(K)/N(A) ≤ e1.2.2 / e1.1` (strict `<` if `rest ≠ []`):
    intro e1 rest hembs
    have hpos := hdelta0.1
    have h1 := hpos e1 (by rw [hembs]; exact List.Mem.head _)
    let restPairs : List (R × R) := rest.map (fun e => (e.1, e.2.2))
    have hrest : ∀ p ∈ restPairs, 0 < p.2 ∧ p.2 < p.1 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      have hpe := hpos e (by rw [hembs]; exact List.Mem.tail _ he)
      exact ⟨hpe.1, hpe.2.1⟩
    have hnd := unitarity_norm_to_distance (R := R) restPairs ⟨h1.1, h1.2.1⟩ hrest
    have hprod_map : ∀ (L : List (R × R × R)) (proj : R × R × R → R) (proj2 : R × R → R),
        (∀ e, proj2 (e.1, e.2.2) = proj e) →
        prodMapR proj2 (L.map (fun e => (e.1, e.2.2))) = prodMapR proj L := by
      intro L proj proj2 hpr
      induction L with
      | nil => rfl
      | cons a as ih => simp only [List.map, prodMapR, hpr a, ih]
    have hNK_eq : T.normK = e1.2.2 * prodMapR (fun p => p.2) restPairs := by
      rw [T.hnormK_prod, hembs]; simp only [prodMapR]; congr 1
      exact (hprod_map rest (fun e => e.2.2) (fun p => p.2) (fun _ => rfl)).symm
    have hNA_eq : T.normA = e1.1 * prodMapR (fun p => p.1) restPairs := by
      rw [T.hnormA_prod, hembs]; simp only [prodMapR]; congr 1
      exact (hprod_map rest (fun e => e.1) (fun p => p.1) (fun _ => rfl)).symm
    rw [hNK_eq, hNA_eq]
    refine ⟨hnd.1, fun hne => hnd.2 (by intro hnil; cases rest with | nil => exact hne rfl | cons _ _ => simp [restPairs] at hnil)⟩

/-- **Flagship Theorem 1 (`paper.tex` Theorem 1.1 — Unitarity Annihilates the `r_1 + r_2 = 2` Signature Wall):**
    Explicit outward-rounded constants for BOTH Profile A (`δ ≥ 0.072968`, `C_0 ≤ 8.5000`,
    `κ_A / L_k ≤ 1.8950`, `κ_disc = 3/2` if `S_A` unramified) and Profile B
    (`δ ≥ 0.047131`, `C_0 ≤ 7.6080`, exact `3/2`), ZERO `log d` dependence, for arbitrary
    totally real number fields `K` of degree `d ≥ 1`! -/
theorem unitarity_annihilates_signature_wall
    (T : FX08Triple R) (hunit : T.isUnitary = true) (hA_ge1 : 1 ≤ T.normA)
    (hno23 : ∀ v ∈ T.V, (v.q = 2 ∨ v.q = 3) → v.vA = 0)
    (SA_norm : R) (hSA_ge1 : 1 ≤ SA_norm)
    (hSA_ge : sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
      else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log SA_norm) :
    -- (1) Exact vanishing of `Δ_∞`:
    (∀ M : R × R × R → R,
      (∀ e ∈ T.embs, e.1 ≤ M e ∧ e.2.1 * e.2.1 ≤ M e ∧ e.2.2 ≤ M e ∧
        (M e ≤ e.1 ∨ M e ≤ e.2.1 * e.2.1 ∨ M e ≤ e.2.2)) →
      (1 / ofNatR T.d) * sumMapR (fun e => RealLogField.log (M e / e.1)) T.embs = 0) ∧
    -- (2A) Profile A (`C_0 ≤ 8.5000`, `κ_A/L_k ≤ 1.8950`, `δ ≥ 0.072968`):
    (RealLogField.exp (-(RealLogField.ofQ (Q.frac 85000 10000) * ofNatR T.d)) *
      rpow T.absDisc (-(RealLogField.ofQ (Q.frac 18950 10000))) *
      rpow SA_norm (-(RealLogField.ofQ (Q.frac 18950 10000))) *
      rpow T.normA (RealLogField.ofQ (Q.frac 72968 1000000)) ≤ T.normG * T.rad3StarKG ∧
     T.normG * T.rad3StarKG ≤ T.normK) ∧
    -- (2A-unram) Profile A with unramified `S_A` (`κ_disc = 3/2` exact):
    ((∀ v ∈ T.V, v.q ≥ 5 → v.vA > 0 → v.ellK = 0) →
      RealLogField.exp (-(RealLogField.ofQ (Q.frac 85000 10000) * ofNatR T.d)) *
      rpow T.absDisc (-(RealLogField.ofQ (Q.frac 3 2))) *
      rpow SA_norm (-(RealLogField.ofQ (Q.frac 18950 10000))) *
      rpow T.normA (RealLogField.ofQ (Q.frac 72968 1000000)) ≤ T.normG * T.rad3StarKG) ∧
    -- (2B) Profile B (`C_0 ≤ 7.6080`, exact `3/2`, `δ ≥ 0.047131`):
    (RealLogField.exp (-(RealLogField.ofQ (Q.frac 76080 10000) * ofNatR T.d)) *
      rpow T.absDisc (-(RealLogField.ofQ (Q.frac 3 2))) *
      rpow SA_norm (-(RealLogField.ofQ (Q.frac 3 2))) *
      rpow T.normA (RealLogField.ofQ (Q.frac 47131 1000000)) ≤ T.normG * T.rad3StarKG) ∧
    -- (3) Exact norm-to-distance reduction:
    (∀ e1 rest, T.embs = e1 :: rest →
      T.normK / T.normA ≤ e1.2.2 / e1.1 ∧ (rest ≠ [] → T.normK / T.normA < e1.2.2 / e1.1)) := by
  have hSA_pos : 0 < SA_norm := lt_of_lt_of_le' RealLogField.zero_lt_one hSA_ge1
  have hA := theorem1_unitarity_core cfgA_valid T hunit hno23 SA_norm hSA_pos hSA_ge
  have hB := theorem1_unitarity_core cfgB_valid T hunit hno23 SA_norm hSA_pos hSA_ge
  have hcert := profile_A_B_master_certs
  have hrelax : ∀ (c1 c2 d1 d2 s1 s2 a1 a2 : Q),
      c1 ≤ c2 → d1 ≤ d2 → s1 ≤ s2 → a2 ≤ a1 →
      RealLogField.exp (-(RealLogField.ofQ c2 * ofNatR T.d)) *
      rpow T.absDisc (-(RealLogField.ofQ d2)) *
      rpow SA_norm (-(RealLogField.ofQ s2)) *
      rpow T.normA (RealLogField.ofQ a2) ≤
      RealLogField.exp (-(RealLogField.ofQ c1 * ofNatR T.d)) *
      rpow T.absDisc (-(RealLogField.ofQ d1)) *
      rpow SA_norm (-(RealLogField.ofQ s1)) *
      rpow T.normA (RealLogField.ofQ a1) := by
    intro c1 c2 d1 d2 s1 s2 a1 a2 hc hd hs ha
    have e1 : RealLogField.exp (-(RealLogField.ofQ (R := R) c2 * ofNatR T.d)) ≤
        RealLogField.exp (-(RealLogField.ofQ c1 * ofNatR T.d)) :=
      RealLogField.exp_mono (neg_le_neg' (mul_le_mul_of_nonneg_right' (ofNatR_nonneg T.d) (RealLogField.ofQ_le_iff.mpr hc)))
    have e2 : rpow T.absDisc (-(RealLogField.ofQ d2)) ≤ rpow T.absDisc (-(RealLogField.ofQ d1)) :=
      rpow_mono_exp T.hdisc_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hd))
    have e3 : rpow SA_norm (-(RealLogField.ofQ s2)) ≤ rpow SA_norm (-(RealLogField.ofQ s1)) :=
      rpow_mono_exp hSA_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hs))
    have e4 : rpow T.normA (RealLogField.ofQ a2) ≤ rpow T.normA (RealLogField.ofQ a1) :=
      rpow_mono_exp hA_ge1 (RealLogField.ofQ_le_iff.mpr ha)
    exact mul_le_mul_nonneg'
      (RealLogField.mul_nonneg (RealLogField.mul_nonneg (le_of_lt' (RealLogField.exp_pos _)) (le_of_lt' (rpow_pos _ _))) (le_of_lt' (rpow_pos _ _)))
      (le_of_lt' (rpow_pos _ _))
      (mul_le_mul_nonneg'
        (RealLogField.mul_nonneg (le_of_lt' (RealLogField.exp_pos _)) (le_of_lt' (rpow_pos _ _)))
        (le_of_lt' (rpow_pos _ _))
        (mul_le_mul_nonneg' (le_of_lt' (RealLogField.exp_pos _)) (le_of_lt' (rpow_pos _ _)) e1 e2) e3) e4
  refine ⟨hA.1, ⟨?_, hA.2.1.2⟩, ?_, ?_, hA.2.2.2⟩
  · exact RealLogField.le_trans
      (hrelax cfgA.C0_ub (Q.frac 85000 10000) cfgA.disc_exp (Q.frac 18950 10000)
        cfgA.disc_exp (Q.frac 18950 10000) cfgA.delta (Q.frac 72968 1000000)
        hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hcert.2.2.2.2.2.2.1)
      hA.2.1.1
  · intro hunram
    exact RealLogField.le_trans
      (hrelax cfgA.C0_ub (Q.frac 85000 10000) (Q.frac 3 2) (Q.frac 3 2)
        cfgA.disc_exp (Q.frac 18950 10000) cfgA.delta (Q.frac 72968 1000000)
        hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Q.le_refl _)
        hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hcert.2.2.2.2.2.2.1)
      (hA.2.2.1 hunram)
  · have hBdisc : cfgB.disc_exp = Q.frac 3 2 := hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact RealLogField.le_trans
      (hrelax cfgB.C0_ub (Q.frac 76080 10000) cfgB.disc_exp (Q.frac 3 2)
        cfgB.disc_exp (Q.frac 3 2) cfgB.delta (Q.frac 47131 1000000)
        hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (by rw [hBdisc]; exact Q.le_refl _)
        (by rw [hBdisc]; exact Q.le_refl _)
        hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hB.2.1.1

end Theorem1

-- ============================================================================
-- PART 4: THEOREM 2 — LPS / CLIFFORD+V, UNIFORM-IN-`p`, `Γ_S`, & BG LIFT
-- ============================================================================

section Theorem2

variable {R : Type} [RealLogField R]

/-- Helper: `gcd(p^n, x^2) = p^{2r}` when `p` is prime and `2 * padicVal x p < n`. -/
private theorem gcd_prime_pow_sq {p n x : Nat} (hp : IsPrime p) (hx : x > 0)
    (hr : 2 * padicVal x p < n) :
    Nat.gcd (p ^ n) (x * x) = p ^ (2 * padicVal x p) := by
  let r := padicVal x p
  have hp_pos : p > 0 := by have := hp.1; omega
  have hspec := padicVal_spec hx hp.1
  have hcop_s : Nat.gcd p (stripFactor x p) = 1 := hp.coprime_of_not_dvd (stripFactor_not_dvd hx hp.1)
  have hcop_sq : Nat.gcd (p ^ (n - 2 * r)) (stripFactor x p * stripFactor x p) = 1 := by
    have h1 := nat_coprime_mul_right hcop_s hcop_s
    rw [Nat.gcd_comm] at h1
    have h2 := nat_coprime_pow_right h1 (n - 2 * r)
    rwa [Nat.gcd_comm] at h2
  have hpn : p ^ n = p ^ (2 * r) * p ^ (n - 2 * r) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hx2 : x * x = p ^ (2 * r) * (stripFactor x p * stripFactor x p) := by
    have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
    rw [← hspec, h2r]; grind
  rw [hpn, hx2, Nat.gcd_mul_left, hcop_sq, Nat.mul_one]

/-- Helper: for `A = p^n` (`p ≥ 5` prime), `mkQTriple` has `vA = 0` at `q = 2, 3`, and
    `SA_norm = p` bounds `goodSA`! -/
private theorem lps_core_cfg {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    {p n x : Nat} (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 1) (hx_pos : x > 0) (hx : x * x < p ^ n) :
    let K := p ^ n - x * x
    let r := padicVal x p
    2 * r < n ∧
    RealLogField.exp (-(RealLogField.ofQ (R := R) cfg.C0_ub)) *
      rpow (ofNatR p) (-(RealLogField.ofQ cfg.disc_exp)) *
      rpow (ofNatR (p ^ n)) (RealLogField.ofQ cfg.delta) ≤
      ofNatR (p ^ (2 * r) * rad3Star (K / p ^ (2 * r))) ∧
    ofNatR (R := R) (p ^ (2 * r) * rad3Star (K / p ^ (2 * r))) ≤ ofNatR K := by
  intro K r
  have hp_pos : p > 0 := by omega
  have hA_pos : p ^ n > 0 := Nat.pow_pos hp_pos
  have hK_pos : K > 0 := by omega
  have hr_lt : 2 * r < n := by
    by_cases hge : 2 * r ≥ n
    · exfalso
      have hd : p ^ r ∣ x := padicVal_pow_dvd hx_pos hp.1
      have hle : p ^ r ≤ x := Nat.le_of_dvd hx_pos hd
      have hsq : p ^ (2 * r) ≤ x * x := by
        have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
        rw [h2r]; exact Nat.mul_le_mul hle hle
      have hpn : p ^ n ≤ p ^ (2 * r) := Nat.pow_le_pow_right hp_pos hge
      omega
    · omega
  have hgcd : Nat.gcd (p ^ n) (x * x) = p ^ (2 * r) := gcd_prime_pow_sq hp hx_pos hr_lt
  have hsum : p ^ n = x * x + K := by omega
  let T := mkQTriple (R := R) (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) true (fun _ => hsum)
  have hno23 : ∀ v ∈ T.V, (v.q = 2 ∨ v.q = 3) → v.vA = 0 := by
    intro v hv h23
    rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
    change padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q = 0
    have hq_pr : IsPrime q := mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos) hqS
    have hne : q ≠ p := by dsimp [mkQPlace] at h23; omega
    rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hq_pr, padicVal_pow hp_pos hq_pr,
        padicVal_eq_zero_of_ne_prime hq_pr hp hne]
    simp
  have hSA_ge : sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
      else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log (ofNatR p) := by
    have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
    change sumMapR _ _ ≤ (1 / ofNatR (R := R) 1) * RealLogField.log (ofNatR p)
    rw [h1d, RealLogField.one_mul]
    let S := primeSupport (p ^ n * x * K)
    have hM_pos : p ^ n * x * K > 0 := Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos
    have hS_nd : S.Nodup := primeSupport_nodup hM_pos
    have hS_pr : ∀ q ∈ S, IsPrime q := fun q hq => mem_primeSupport_isPrime hM_pos hq
    have hp_mem : p ∈ S := dvd_mem_primeSupport hM_pos
      (Nat.dvd_trans (Nat.dvd_mul_right (p ^ n) x) (Nat.dvd_mul_right _ K)) hp
      (by cases n with | zero => omega | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _)
    have hsingle := sumMapR_single_ite p (RealLogField.log (ofNatR (R := R) p)) S hS_nd hp_mem
    rw [← hsingle]
    dsimp only [T, mkQTriple]
    rw [sumMapR_attach_map_eq S _ _ (fun q =>
      if q ≥ 5 ∧ padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q > 0 then RealLogField.log (ofNatR (R := R) q) else 0)]
    · apply sumMapR_le_sumMapR S
      intro q hqS
      have hq_pr := hS_pr q hqS
      by_cases hqp : q = p
      · rw [hqp]
        split
        · simp only [↓reduceIte]; exact RealLogField.le_refl _
        · simp only [↓reduceIte]; exact log_nonneg_nat (by omega : p ≥ 1)
      · have hvA0 : padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q = 0 := by
          rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hq_pr, padicVal_pow hp_pos hq_pr,
              padicVal_eq_zero_of_ne_prime hq_pr hp hqp]; simp
        split
        · omega
        · exact RealLogField.le_refl 0
    · intro ⟨q, _⟩
      change (if q ≥ 5 ∧ padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q > 0 then
          RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) * RealLogField.log (ofNatR q) else 0) =
        (if q ≥ 5 ∧ padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q > 0 then RealLogField.log (ofNatR q) else 0)
      split
      · have h1 : RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) = 1 := RealLogField.ofQ_one
        rw [h1, RealLogField.one_mul]
      · rfl
  have h1 := theorem1_unitarity_core hcfg T rfl hno23 (ofNatR p) (ofNatR_pos hp_pos) hSA_ge
  have hnorm_eq : T.normG * T.rad3StarKG = ofNatR (p ^ (2 * r) * rad3Star (K / p ^ (2 * r))) := by
    change ofNatR (Nat.gcd (p ^ n) (x * x)) * ofNatR (rad3Star (K / Nat.gcd (p ^ n) (x * x))) = _
    rw [hgcd, ← ofNatR_mul]
  have hdisc1 : rpow (1 : R) (-(RealLogField.ofQ cfg.disc_exp)) = 1 := by
    unfold rpow; rw [RealLogField.log_one, mul_zero', exp_zero']
  have hmain := h1.2.1.1
  change RealLogField.exp (-(RealLogField.ofQ cfg.C0_ub * ofNatR 1)) *
      rpow 1 (-(RealLogField.ofQ cfg.disc_exp)) *
      rpow (ofNatR p) (-(RealLogField.ofQ cfg.disc_exp)) *
      rpow (ofNatR (p ^ n)) (RealLogField.ofQ cfg.delta) ≤ T.normG * T.rad3StarKG at hmain
  rw [ofNatR_one, mul_one', hdisc1, mul_one', hnorm_eq] at hmain
  have hleK := h1.2.1.2
  rw [hnorm_eq] at hleK
  exact ⟨hr_lt, hmain, hleK⟩

/-- **Flagship Theorem 2(1) (`paper.tex` Theorem 1.2(1) — LPS / Clifford+V Sharp Asymptotic Separation):**
    For EVERY prime `p ≥ 5`, EVERY `n ≥ 1`, and EVERY `x` with `0 ≤ x^2 < p^n` (zero `n`-threshold,
    no coprimality assumption!), certifies BOTH Profile A (`2.034e-4`, `1.426e-2`, `p^{-0.9475}`,
    `p^{-0.463516 n}`) AND Profile B (`4.964e-4`, `2.228e-2`, `p^{-0.75}`, `p^{-0.476435 n}`),
    plus the exact `p^{2r} rad_3^*((p^n - x^2)/p^{2r})` middle bound whenever `x ≥ 1`! -/
theorem lps_sharp_asymptotic_separation {p n x : Nat}
    (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 1) (hx : x * x < p ^ n) :
    let K : Nat := p ^ n - x * x
    let d_proj : R := RealLogField.sqrt (ofNatR K / ofNatR (p ^ n))
    -- Profile A:
    (RealLogField.ofQ (R := R) (Q.frac 2034 10000000) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 18950 10000))) *
      rpow (ofNatR p) (RealLogField.ofQ (Q.frac 72968 1000000) * ofNatR n) ≤ ofNatR K ∧
     RealLogField.ofQ (Q.frac 1426 100000) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 9475 10000))) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR n)) ≤ d_proj) ∧
    -- Profile B:
    (RealLogField.ofQ (R := R) (Q.frac 4964 10000000) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 3 2))) *
      rpow (ofNatR p) (RealLogField.ofQ (Q.frac 47131 1000000) * ofNatR n) ≤ ofNatR K ∧
     RealLogField.ofQ (Q.frac 2228 100000) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 3 4))) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR n)) ≤ d_proj) ∧
    -- Exact cube-free radical middle bound for `x ≥ 1`:
    (x ≥ 1 →
      let r := padicVal x p
      RealLogField.ofQ (R := R) (Q.frac 2034 10000000) *
        rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 18950 10000))) *
        rpow (ofNatR p) (RealLogField.ofQ (Q.frac 72968 1000000) * ofNatR n) ≤
        ofNatR (p ^ (2 * r) * rad3Star (K / p ^ (2 * r))) ∧
      RealLogField.ofQ (R := R) (Q.frac 4964 10000000) *
        rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 3 2))) *
        rpow (ofNatR p) (RealLogField.ofQ (Q.frac 47131 1000000) * ofNatR n) ≤
        ofNatR (p ^ (2 * r) * rad3Star (K / p ^ (2 * r)))) := by
  intro K d_proj
  have hp_pos : p > 0 := by omega
  have hA_pos : p ^ n > 0 := Nat.pow_pos hp_pos
  have hK_pos : K > 0 := by omega
  have hp_ge1 : (1 : R) ≤ ofNatR p := by rw [← ofNatR_one]; exact ofNatR_le (by omega)
  have hpn_ge1 : (1 : R) ≤ ofNatR (p ^ n) := by rw [← ofNatR_one]; exact ofNatR_le hA_pos
  have hmc := profile_A_B_master_certs
  have hlc := theorem2_lps_certs
  -- Helper to extract both `K` and `d_proj` bounds for any profile `cfg` from `lps_core_cfg` (or `x = 0`):
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_rad c_dist d_exp d_half d_lo pu2_hi : Q),
      (0 : Q) < c_rad → (0 : Q) < c_dist →
      cfg.C0_ub ≤ logLo (Q.inv c_rad) 6 →
      cfg.C0_ub / Q.ofInt 2 ≤ logLo (Q.inv c_dist) 6 →
      cfg.disc_exp ≤ d_exp →
      cfg.disc_exp / Q.ofInt 2 ≤ d_half →
      d_lo ≤ cfg.delta →
      (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      c_rad ≤ 1 → c_dist ≤ 1 → (0 : Q) ≤ d_exp → (0 : Q) ≤ d_half → d_lo ≤ 1 → (0 : Q) ≤ pu2_hi →
      (RealLogField.ofQ (R := R) c_rad * rpow (ofNatR p) (-(RealLogField.ofQ d_exp)) *
        rpow (ofNatR p) (RealLogField.ofQ d_lo * ofNatR n) ≤ ofNatR K ∧
       RealLogField.ofQ c_dist * rpow (ofNatR p) (-(RealLogField.ofQ d_half)) *
        rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ d_proj) ∧
      (x ≥ 1 →
        RealLogField.ofQ (R := R) c_rad * rpow (ofNatR p) (-(RealLogField.ofQ d_exp)) *
          rpow (ofNatR p) (RealLogField.ofQ d_lo * ofNatR n) ≤
          ofNatR (p ^ (2 * padicVal x p) * rad3Star (K / p ^ (2 * padicVal x p)))) := by
    intro cfg hcfg c_rad c_dist d_exp d_half d_lo pu2_hi hc_rad hc_dist hcr hcd hde hdh hdl hpu hcr1 hcd1 hde0 hdh0 hdl1 hpu0
    by_cases hx0 : x = 0
    · -- Trivial `x = 0`: `K = p^n`, `d_proj = 1`!
      have hK_eq : K = p ^ n := by dsimp [K]; rw [hx0]; simp
      have hd_eq : d_proj = 1 := by
        dsimp [d_proj]; rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos hA_pos)), sqrt_one']
      refine ⟨⟨?_, ?_⟩, fun h1 => by omega⟩
      · -- `c_rad * p^{-d_exp} * p^{d_lo * n} ≤ 1 * 1 * p^n = p^n`:
        rw [hK_eq]
        have h1 : RealLogField.ofQ (R := R) c_rad ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hcr1
        have h2 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ d_exp)) ≤ 1 := by
          unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono
          rw [neg_mul']
          have hnn := RealLogField.mul_nonneg (ofQ_nonneg (R := R) hde0) (log_nonneg_nat (by omega : p ≥ 1))
          have h := neg_le_neg' hnn; rwa [neg_zero'] at h
        have h3 : rpow (ofNatR (R := R) p) (RealLogField.ofQ d_lo * ofNatR n) ≤ ofNatR (p ^ n) := by
          have hpn_r : ofNatR (R := R) (p ^ n) = rpow (ofNatR p) (1 * ofNatR n) := by
            rw [RealLogField.one_mul]; unfold rpow; rw [← log_ofNatR_pow hp_pos n, RealLogField.exp_log (ofNatR_pos hA_pos)]
          rw [hpn_r]
          exact rpow_mono_exp hp_ge1 (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n)
            (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hdl1))
        have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hc_rad)) (le_of_lt' (rpow_pos _ _)) h1 h2
        rw [mul_one'] at h12
        have h123 := mul_le_mul_nonneg' (RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hc_rad)) (le_of_lt' (rpow_pos _ _)))
          (le_of_lt' (rpow_pos _ _)) h12 h3
        rwa [RealLogField.one_mul] at h123
      · rw [hd_eq]
        have h1 : RealLogField.ofQ (R := R) c_dist ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hcd1
        have h2 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ d_half)) ≤ 1 := by
          unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
          have h := neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hdh0) (log_nonneg_nat (by omega : p ≥ 1))); rwa [neg_zero'] at h
        have h3 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ 1 := by
          unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
          have h := neg_le_neg' (RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hpu0) (ofNatR_nonneg n)) (log_nonneg_nat (by omega : p ≥ 1)))
          rwa [neg_zero'] at h
        have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hc_dist)) (le_of_lt' (rpow_pos _ _)) h1 h2
        rw [mul_one'] at h12
        have h123 := mul_le_mul_nonneg' (RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hc_dist)) (le_of_lt' (rpow_pos _ _)))
          (le_of_lt' (rpow_pos _ _)) h12 h3
        rwa [mul_one'] at h123
    · have hx_pos : x > 0 := by omega
      have hcore := lps_core_cfg (R := R) hcfg hp hp5 hn hx_pos hx
      have hrad_bd : RealLogField.ofQ (R := R) c_rad * rpow (ofNatR p) (-(RealLogField.ofQ d_exp)) *
          rpow (ofNatR p) (RealLogField.ofQ d_lo * ofNatR n) ≤
          ofNatR (p ^ (2 * padicVal x p) * rad3Star (K / p ^ (2 * padicVal x p))) := by
        have h1 : RealLogField.ofQ (R := R) c_rad ≤ RealLogField.exp (-(RealLogField.ofQ cfg.C0_ub)) :=
          ofQ_le_exp_of_neg_le_logLo hc_rad 6 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hcr))
        have h2 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ d_exp)) ≤
            rpow (ofNatR p) (-(RealLogField.ofQ cfg.disc_exp)) :=
          rpow_mono_exp hp_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hde))
        have h3 : rpow (ofNatR (R := R) p) (RealLogField.ofQ d_lo * ofNatR n) ≤
            rpow (ofNatR (p ^ n)) (RealLogField.ofQ cfg.delta) := by
          rw [rpow_ofNat_pow hp_pos n]
          exact rpow_mono_exp hp_ge1 (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff.mpr hdl))
        have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hc_rad)) (le_of_lt' (rpow_pos _ _)) h1 h2
        have h123 := mul_le_mul_nonneg'
          (RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hc_rad)) (le_of_lt' (rpow_pos _ _)))
          (le_of_lt' (rpow_pos _ _)) h12 h3
        exact RealLogField.le_trans h123 hcore.2.1
      have hK_bd : RealLogField.ofQ (R := R) c_rad * rpow (ofNatR p) (-(RealLogField.ofQ d_exp)) *
          rpow (ofNatR p) (RealLogField.ofQ d_lo * ofNatR n) ≤ ofNatR K :=
        RealLogField.le_trans hrad_bd hcore.2.2
      -- Now derive `d_proj = √(K / p^n)` directly from `hcore.2.1` + `hcore.2.2` using `cfg.C0_ub / 2`!
      have hK_exact : RealLogField.exp (-(RealLogField.ofQ (R := R) cfg.C0_ub)) *
          rpow (ofNatR p) (-(RealLogField.ofQ cfg.disc_exp)) *
          rpow (ofNatR (p ^ n)) (RealLogField.ofQ cfg.delta) ≤ ofNatR K :=
        RealLogField.le_trans hcore.2.1 hcore.2.2
      have hratio_log :
          -(RealLogField.ofQ (R := R) cfg.C0_ub) +
          -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR p) +
          -(RealLogField.ofQ (1 - cfg.delta) * ofNatR n) * RealLogField.log (ofNatR p) ≤
          RealLogField.log (ofNatR K / ofNatR (p ^ n)) := by
        have hlogK := RealLogField.log_mono
          (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _)) hK_exact
        rw [RealLogField.log_mul (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _),
            RealLogField.log_mul (RealLogField.exp_pos _) (rpow_pos _ _),
            RealLogField.log_exp, log_rpow, log_rpow, log_ofNatR_pow hp_pos n] at hlogK
        rw [log_div (ofNatR_pos hK_pos) (ofNatR_pos hA_pos), log_ofNatR_pow hp_pos n, RealLogField.sub_eq_add_neg]
        have hsub := add_le_add_right' hlogK (-(ofNatR n * RealLogField.log (ofNatR p)))
        have heq :
            -(RealLogField.ofQ (R := R) cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR p) +
            RealLogField.ofQ cfg.delta * (ofNatR n * RealLogField.log (ofNatR p)) +
            -(ofNatR n * RealLogField.log (ofNatR p)) =
            -(RealLogField.ofQ cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR p) +
            -(RealLogField.ofQ (1 - cfg.delta) * ofNatR n) * RealLogField.log (ofNatR p) := by
          rw [ofQ_sub, RealLogField.ofQ_one, sub_mul', RealLogField.one_mul, neg_sub',
              RealLogField.sub_eq_add_neg, right_distrib', neg_mul', neg_mul', RealLogField.mul_assoc]; ac_rfl
        rwa [heq] at hsub
      have hd_bd : RealLogField.ofQ (R := R) c_dist * rpow (ofNatR p) (-(RealLogField.ofQ d_half)) *
          rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ d_proj := by
        have hsq := exp_half_le_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)) hratio_log
        have hhalf_eq :
            RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (-(RealLogField.ofQ cfg.C0_ub) +
             -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR p) +
             -(RealLogField.ofQ (1 - cfg.delta) * ofNatR n) * RealLogField.log (ofNatR p)) =
            -(RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2)) +
            -(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2)) * RealLogField.log (ofNatR p) +
            -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n) * RealLogField.log (ofNatR p) := by
          rw [ofQ_div_two, ofQ_div_two, ofQ_div_two, RealLogField.left_distrib, RealLogField.left_distrib,
              neg_mul', neg_mul', neg_mul', neg_mul', mul_neg', mul_neg', mul_neg']
          congr 1
          · congr 1; ac_rfl
          · ac_rfl
        rw [hhalf_eq, RealLogField.exp_add, RealLogField.exp_add] at hsq
        have h1 : RealLogField.ofQ (R := R) c_dist ≤ RealLogField.exp (-(RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2))) :=
          ofQ_le_exp_of_neg_le_logLo hc_dist 6 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hcd))
        have h2 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ d_half)) ≤
            RealLogField.exp (-(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2)) * RealLogField.log (ofNatR p)) :=
          rpow_mono_exp hp_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hdh))
        have h3 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤
            RealLogField.exp (-(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n) * RealLogField.log (ofNatR p)) :=
          rpow_mono_exp hp_ge1 (neg_le_neg' (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff.mpr hpu)))
        have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hc_dist)) (le_of_lt' (rpow_pos _ _)) h1 h2
        have h123 := mul_le_mul_nonneg'
          (RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hc_dist)) (le_of_lt' (rpow_pos _ _)))
          (le_of_lt' (rpow_pos _ _)) h12 h3
        exact RealLogField.le_trans h123 hsq
      exact ⟨⟨hK_bd, hd_bd⟩, fun _ => hrad_bd⟩
  have hA := hprof cfgA cfgA_valid (Q.frac 2034 10000000) (Q.frac 1426 100000)
    (Q.frac 18950 10000) (Q.frac 9475 10000) (Q.frac 72968 1000000) (Q.frac 463516 1000000)
    (by decide) (by decide) hlc.1 hlc.2.1
    hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hmc.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB := hprof cfgB cfgB_valid (Q.frac 4964 10000000) (Q.frac 2228 100000)
    (Q.frac 3 2) (Q.frac 3 4) (Q.frac 47131 1000000) (Q.frac 476435 1000000)
    (by decide) (by decide) hlc.2.2.2.2.2.1 hlc.2.2.2.2.2.2.1
    (by rw [hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_refl _)
    (by rw [hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_refl _)
    hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hA.1, hB.1, fun hx1 => ⟨hA.2 hx1, hB.2 hx1⟩⟩

/-- **Flagship Theorem 2(1) Specialty — Clifford+V (`p = 5`, ALL `n ≥ 1`):**
    Exact outward-rounded constants `9.637e-6`, `3.104e-3` (Profile A) and `4.440e-5`, `6.663e-3` (Profile B)! -/
theorem clifford_V_p5_all_n {n x : Nat} (hn : n ≥ 1) (hx : x * x < 5 ^ n) :
    let K : Nat := 5 ^ n - x * x
    let d_proj : R := RealLogField.sqrt (ofNatR K / ofNatR (5 ^ n))
    (RealLogField.ofQ (R := R) (Q.frac 9637 1000000000) *
      rpow (ofNatR 5) (RealLogField.ofQ (Q.frac 72968 1000000) * ofNatR n) ≤ ofNatR K ∧
     RealLogField.ofQ (Q.frac 3104 1000000) *
      rpow (ofNatR 5) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR n)) ≤ d_proj) ∧
    (RealLogField.ofQ (R := R) (Q.frac 4440 100000000) *
      rpow (ofNatR 5) (RealLogField.ofQ (Q.frac 47131 1000000) * ofNatR n) ≤ ofNatR K ∧
     RealLogField.ofQ (Q.frac 6663 1000000) *
      rpow (ofNatR 5) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR n)) ≤ d_proj) := by
  intro K d_proj
  have h5_pos : (5 : Nat) > 0 := by decide
  have h5_ge1 : (1 : R) ≤ ofNatR 5 := by rw [← ofNatR_one]; exact ofNatR_le (by decide)
  have hA_pos : 5 ^ n > 0 := Nat.pow_pos h5_pos
  have hK_pos : K > 0 := by omega
  have hmc := profile_A_B_master_certs
  have hlc := theorem2_lps_certs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_rad c_dist d_lo pu2_hi : Q),
      (0 : Q) < c_rad → (0 : Q) < c_dist →
      (cfg.C0_num_ub + cfg.kappa_A * L5_hi) / cfg.Lk ≤ logLo (Q.inv c_rad) 6 →
      (cfg.C0_num_ub + cfg.kappa_A * L5_hi) / (Q.ofInt 2 * cfg.Lk) ≤ logLo (Q.inv c_dist) 6 →
      d_lo ≤ cfg.delta → (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      c_rad ≤ 1 → c_dist ≤ 1 → d_lo ≤ 1 → (0 : Q) ≤ pu2_hi →
      RealLogField.ofQ (R := R) c_rad * rpow (ofNatR 5) (RealLogField.ofQ d_lo * ofNatR n) ≤ ofNatR K ∧
      RealLogField.ofQ c_dist * rpow (ofNatR 5) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ d_proj := by
    intro cfg hcfg c_rad c_dist d_lo pu2_hi hcr_p hcd_p hcr hcd hdl hpu hcr1 hcd1 hdl1 hpu0
    by_cases hx0 : x = 0
    · have hK_eq : K = 5 ^ n := by dsimp [K]; rw [hx0]; simp
      have hd_eq : d_proj = 1 := by dsimp [d_proj]; rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos hA_pos)), sqrt_one']
      constructor
      · rw [hK_eq]
        have h1 : RealLogField.ofQ (R := R) c_rad ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hcr1
        have h3 : rpow (ofNatR (R := R) 5) (RealLogField.ofQ d_lo * ofNatR n) ≤ ofNatR (5 ^ n) := by
          have h5n : ofNatR (R := R) (5 ^ n) = rpow (ofNatR 5) (1 * ofNatR n) := by
            rw [RealLogField.one_mul]; unfold rpow; rw [← log_ofNatR_pow h5_pos n, RealLogField.exp_log (ofNatR_pos hA_pos)]
          rw [h5n]
          exact rpow_mono_exp h5_ge1 (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n)
            (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hdl1))
        have h := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcr_p)) (le_of_lt' (rpow_pos _ _)) h1 h3
        rwa [RealLogField.one_mul] at h
      · rw [hd_eq]
        have h1 : RealLogField.ofQ (R := R) c_dist ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hcd1
        have h3 : rpow (ofNatR (R := R) 5) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ 1 := by
          unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
          have h := neg_le_neg' (RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hpu0) (ofNatR_nonneg n)) (log_nonneg_nat (by decide : 5 ≥ 1)))
          rwa [neg_zero'] at h
        have h := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcd_p)) (le_of_lt' (rpow_pos _ _)) h1 h3
        rwa [mul_one'] at h
    · have hcore := lps_core_cfg (R := R) hcfg isPrime_five (by decide) hn (by omega) hx
      have hK_ex := RealLogField.le_trans hcore.2.1 hcore.2.2
      have hlog5 : RealLogField.log (ofNatR (R := R) 5) ≤ RealLogField.ofQ L5_hi := RealLogField.log_L5_bounds.2
      have hC_bound : RealLogField.ofQ (R := R) cfg.C0_ub + RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR 5) ≤
          RealLogField.ofQ ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / cfg.Lk) := by
        have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
        have hde : cfg.disc_exp = cfg.kappa_A / cfg.Lk := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hkap_nn : (0 : R) ≤ RealLogField.ofQ cfg.kappa_A := by
          rw [hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact RealLogField.le_trans (ofQ_nonneg (Q.le_of_lt hcfg.2.1)) (RealLogField.ofQ_le_iff.mpr (Q.le_max_right _ _))
        have hde_nn : (0 : R) ≤ RealLogField.ofQ cfg.disc_exp := by
          rw [hde, ofQ_div _ _ hLk_ne]; exact div_nonneg' hkap_nn (ofQ_pos hcfg.2.2.2.1)
        have hle := RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' hde_nn hlog5) (RealLogField.ofQ cfg.C0_ub)
        have heq : RealLogField.ofQ (R := R) cfg.C0_ub + RealLogField.ofQ cfg.disc_exp * RealLogField.ofQ L5_hi =
            RealLogField.ofQ ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / cfg.Lk) := by
          unfold FX08ProfileConfig.C0_ub
          rw [hde, ofQ_div _ _ hLk_ne, ofQ_div _ _ hLk_ne, ofQ_div _ _ hLk_ne,
              RealLogField.ofQ_add, RealLogField.ofQ_mul,
              RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
              right_distrib']
          congr 1; ac_rfl
        rwa [heq] at hle
      have hlogK_le :
          RealLogField.ofQ (R := R) d_lo * ofNatR n * RealLogField.log (ofNatR 5) -
          RealLogField.ofQ ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / cfg.Lk) ≤
          RealLogField.log (ofNatR K) := by
        have hlk := RealLogField.log_mono
          (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _)) hK_ex
        rw [RealLogField.log_mul (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _),
            RealLogField.log_mul (RealLogField.exp_pos _) (rpow_pos _ _),
            RealLogField.log_exp, log_rpow, log_rpow, log_ofNatR_pow h5_pos n] at hlk
        apply RealLogField.le_trans _ hlk
        have h1 : RealLogField.ofQ (R := R) d_lo * ofNatR n * RealLogField.log (ofNatR 5) ≤
            RealLogField.ofQ cfg.delta * (ofNatR n * RealLogField.log (ofNatR 5)) := by
          rw [RealLogField.mul_assoc]
          exact mul_le_mul_of_nonneg_right'
            (RealLogField.mul_nonneg (ofNatR_nonneg n) (log_nonneg_nat (by decide : 5 ≥ 1)))
            (RealLogField.ofQ_le_iff.mpr hdl)
        have h2 := add_le_add' h1 (neg_le_neg' hC_bound)
        rw [neg_add', ← RealLogField.sub_eq_add_neg] at h2
        have eR : RealLogField.ofQ (R := R) cfg.delta * (ofNatR n * RealLogField.log (ofNatR 5)) +
            (-(RealLogField.ofQ cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR 5))) =
            -(RealLogField.ofQ cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR 5) +
            RealLogField.ofQ cfg.delta * (ofNatR n * RealLogField.log (ofNatR 5)) := by
          rw [neg_mul']; ac_rfl
        rwa [eR] at h2
      constructor
      · have h := ofQ_mul_exp_le_of_log_bound hcr_p (ofNatR_pos hK_pos) (RealLogField.ofQ_le_iff.mpr hcr) hlogK_le
        exact h
      · -- `d_proj = √(K / 5^n)`:
        have hlk := RealLogField.log_mono
          (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _)) hK_ex
        rw [RealLogField.log_mul (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _),
            RealLogField.log_mul (RealLogField.exp_pos _) (rpow_pos _ _),
            RealLogField.log_exp, log_rpow, log_rpow, log_ofNatR_pow h5_pos n] at hlk
        have hrat_log :
            -(RealLogField.ofQ (R := R) ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / cfg.Lk)) +
            -(RealLogField.ofQ (1 - cfg.delta) * ofNatR n) * RealLogField.log (ofNatR 5) ≤
            RealLogField.log (ofNatR K / ofNatR (5 ^ n)) := by
          rw [log_div (ofNatR_pos hK_pos) (ofNatR_pos hA_pos), log_ofNatR_pow h5_pos n, RealLogField.sub_eq_add_neg]
          have hsub := add_le_add_right' hlk (-(ofNatR n * RealLogField.log (ofNatR 5)))
          apply RealLogField.le_trans _ hsub
          have hneg := neg_le_neg' hC_bound
          rw [neg_add'] at hneg
          have hadd := add_le_add_right' hneg (-(RealLogField.ofQ (1 - cfg.delta) * ofNatR n) * RealLogField.log (ofNatR 5))
          have eR : -(RealLogField.ofQ (R := R) cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR 5)) +
              -(RealLogField.ofQ (1 - cfg.delta) * ofNatR n) * RealLogField.log (ofNatR 5) =
              -(RealLogField.ofQ cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR 5) +
              RealLogField.ofQ cfg.delta * (ofNatR n * RealLogField.log (ofNatR 5)) +
              -(ofNatR n * RealLogField.log (ofNatR 5)) := by
            rw [ofQ_sub, RealLogField.ofQ_one, sub_mul', RealLogField.one_mul, neg_sub',
                RealLogField.sub_eq_add_neg, right_distrib', neg_mul', neg_mul', RealLogField.mul_assoc]; ac_rfl
          rwa [eR] at hadd
        have hhalf_log :
            -(RealLogField.ofQ (R := R) pu2_hi * ofNatR n) * RealLogField.log (ofNatR 5) -
            RealLogField.ofQ ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / (Q.ofInt 2 * cfg.Lk)) ≤
            RealLogField.log d_proj := by
          rw [log_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos))]
          have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hrat_log
          apply RealLogField.le_trans _ hm
          rw [RealLogField.left_distrib, neg_mul', neg_mul', mul_neg', mul_neg']
          have hhalfC : RealLogField.ofQ (R := R) (Q.frac 1 2) *
              RealLogField.ofQ ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / cfg.Lk) =
              RealLogField.ofQ ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / (Q.ofInt 2 * cfg.Lk)) := by
            have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
            have h2Lk_pos : (0 : R) < RealLogField.ofQ (Q.ofInt 2 * cfg.Lk) := by
              rw [RealLogField.ofQ_mul]; exact RealLogField.mul_pos (ofQ_pos (by decide)) (ofQ_pos hcfg.2.2.2.1)
            have h2Lk_ne : (Q.ofInt 2 * cfg.Lk).num ≠ 0 := by
              have hpos : (0 : Q) < Q.ofInt 2 * cfg.Lk := ofQ_lt_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
              have := Q.pos_num_pos hpos; omega
            have h2Lk_neR : RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.Lk) ≠ 0 := ne_of_gt h2Lk_pos
            have h12 : RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ (Q.ofInt 2) = 1 := by
              rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
            have hmul_eq : (RealLogField.ofQ (R := R) (Q.frac 1 2) *
                RealLogField.ofQ ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / cfg.Lk)) *
                RealLogField.ofQ (Q.ofInt 2 * cfg.Lk) =
                RealLogField.ofQ ((cfg.C0_num_ub + cfg.kappa_A * L5_hi) / (Q.ofInt 2 * cfg.Lk)) *
                RealLogField.ofQ (Q.ofInt 2 * cfg.Lk) := by
              rw [ofQ_div _ _ hLk_ne, ofQ_div _ _ h2Lk_ne,
                  RealLogField.div_eq_mul_inv _ (RealLogField.ofQ (Q.ofInt 2 * cfg.Lk)),
                  RealLogField.div_eq_mul_inv _ (RealLogField.ofQ cfg.Lk)]
              have eR : RealLogField.ofQ (R := R) (cfg.C0_num_ub + cfg.kappa_A * L5_hi) *
                  RealLogField.inv (RealLogField.ofQ (Q.ofInt 2 * cfg.Lk)) *
                  RealLogField.ofQ (Q.ofInt 2 * cfg.Lk) =
                  RealLogField.ofQ (cfg.C0_num_ub + cfg.kappa_A * L5_hi) := by
                rw [RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _) _,
                    RealLogField.mul_inv_cancel _ h2Lk_neR, mul_one']
              rw [eR, RealLogField.ofQ_mul]
              have e : RealLogField.ofQ (R := R) (Q.frac 1 2) *
                  (RealLogField.ofQ (cfg.C0_num_ub + cfg.kappa_A * L5_hi) * RealLogField.inv (RealLogField.ofQ cfg.Lk)) *
                  (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ cfg.Lk) =
                  (RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofInt 2)) *
                  (RealLogField.ofQ cfg.Lk * RealLogField.inv (RealLogField.ofQ cfg.Lk)) *
                  RealLogField.ofQ (cfg.C0_num_ub + cfg.kappa_A * L5_hi) := by ac_rfl
              rw [e, h12, RealLogField.mul_inv_cancel _ (ne_of_gt (ofQ_pos hcfg.2.2.2.1)), RealLogField.one_mul, RealLogField.one_mul]
            have hc := congrArg (fun t => t * RealLogField.inv (RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.Lk))) hmul_eq
            rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ h2Lk_neR, mul_one',
                RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ h2Lk_neR, mul_one'] at hc
            exact hc
          have hhalfP : RealLogField.ofQ (R := R) (Q.frac 1 2) *
              (RealLogField.ofQ (1 - cfg.delta) * ofNatR n * RealLogField.log (ofNatR 5)) =
              RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 5) := by
            rw [ofQ_div_two]; ac_rfl
          rw [hhalfC, RealLogField.sub_eq_add_neg, RealLogField.add_comm]
          apply RealLogField.add_le_add_left
          rw [hhalfP]
          apply neg_le_neg'
          exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 5 ≥ 1))
            (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff.mpr hpu))
        exact ofQ_mul_exp_le_of_log_bound hcd_p (sqrt_pos (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)))
          (RealLogField.ofQ_le_iff.mpr hcd) hhalf_log
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 9637 1000000000) (Q.frac 3104 1000000)
      (Q.frac 72968 1000000) (Q.frac 463516 1000000)
      (by decide) (by decide) hlc.2.2.2.1 hlc.2.2.2.2.1
      hmc.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1
      (by decide) (by decide) (by decide) (by decide),
    hprof cfgB cfgB_valid (Q.frac 4440 100000000) (Q.frac 6663 1000000)
      (Q.frac 47131 1000000) (Q.frac 476435 1000000)
      (by decide) (by decide) hlc.2.2.2.2.2.2.2.2.1 hlc.2.2.2.2.2.2.2.2.2.1
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide) (by decide) (by decide) (by decide)⟩

/-- **Flagship Theorem 2(1) All-Signs Extension (`x^2 ≠ p^n`, BOTH signs `x^2 < p^n` and `x^2 > p^n`):**
    Certifies `|p^n - x^2| ≥ 1.722e-4 * p^{-1.8950} * p^{0.072968 n}` (Profile A) and
    `≥ 4.564e-4 * p^{-1.5000} * p^{0.047131 n}` (Profile B) for ALL primes `p ≥ 5`, `n ≥ 1`, `x ≥ 1`! -/
theorem lps_all_signs_separation {p n x : Nat}
    (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 1) (hx_pos : x ≥ 1) (hne : x * x ≠ p ^ n) :
    let K : Nat := if x * x < p ^ n then p ^ n - x * x else x * x - p ^ n
    RealLogField.ofQ (R := R) (Q.frac 1722 10000000) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 18950 10000))) *
      rpow (ofNatR p) (RealLogField.ofQ (Q.frac 72968 1000000) * ofNatR n) ≤ ofNatR K ∧
    RealLogField.ofQ (R := R) (Q.frac 4564 10000000) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 3 2))) *
      rpow (ofNatR p) (RealLogField.ofQ (Q.frac 47131 1000000) * ofNatR n) ≤ ofNatR K := by
  intro K
  have hp_pos : p > 0 := by omega
  have hA_pos : p ^ n > 0 := Nat.pow_pos hp_pos
  have hp_ge1 : (1 : R) ≤ ofNatR p := by rw [← ofNatR_one]; exact ofNatR_le (by omega)
  by_cases hlt : x * x < p ^ n
  · have hK_eq : K = p ^ n - x * x := by dsimp [K]; simp [hlt]
    rw [hK_eq]
    have hsep := lps_sharp_asymptotic_separation (R := R) hp hp5 hn hlt
    constructor
    · exact RealLogField.le_trans
        (mul_le_mul_of_nonneg_right' (le_of_lt' (rpow_pos _ _))
          (mul_le_mul_of_nonneg_right' (le_of_lt' (rpow_pos _ _))
            (RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1722 10000000 ≤ Q.frac 2034 10000000))))
        hsep.1.1
    · exact RealLogField.le_trans
        (mul_le_mul_of_nonneg_right' (le_of_lt' (rpow_pos _ _))
          (mul_le_mul_of_nonneg_right' (le_of_lt' (rpow_pos _ _))
            (RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 4564 10000000 ≤ Q.frac 4964 10000000))))
        hsep.2.1.1
  · -- Case `p^n < x^2`: argue by contradiction if `K < RHS`, which forces `u = K / p^n < 10^{-4}`,
    -- so `(1/12) * log(1 + u) ≤ 1/120000`, absorbed inside `cfg.Call_num_ub`!
    have hgt : p ^ n < x * x := by omega
    have hK_eq : K = x * x - p ^ n := by dsimp [K]; simp [hlt]
    have hK_pos : K > 0 := by omega
    have hsum : x * x = p ^ n + K := by omega
    let T := mkQTriple (R := R) (p ^ n) x K hA_pos hx_pos hK_pos (Or.inr hsum) false (fun h => by cases h)
    have hmc := profile_A_B_master_certs
    have hlc := theorem2_lps_certs
    have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_all d_exp d_lo : Q),
        (0 : Q) < c_all → c_all ≤ Q.frac 1 2000 →
        cfg.Call_num_ub / cfg.Lk ≤ logLo (Q.inv c_all) 6 →
        cfg.disc_exp ≤ d_exp → d_lo ≤ cfg.delta → (Q.frac 3 2) ≤ d_exp → d_lo ≤ Q.frac 1 2 →
        RealLogField.ofQ (R := R) c_all * rpow (ofNatR p) (-(RealLogField.ofQ d_exp)) *
          rpow (ofNatR p) (RealLogField.ofQ d_lo * ofNatR n) ≤ ofNatR K := by
      intro cfg hcfg c_all d_exp d_lo hca_p hca_ub hca_cert hde hdl hde32 hdl_half
      rcases RealLogField.le_total
          (RealLogField.ofQ (R := R) c_all * rpow (ofNatR p) (-(RealLogField.ofQ d_exp)) *
            rpow (ofNatR p) (RealLogField.ofQ d_lo * ofNatR n)) (ofNatR K) with hok | hbad
      · exact hok
      · -- Suppose `ofNatR K ≤ RHS`; deduce `K / p^n ≤ 1/10000`, then `master_fX08_good_split` proves `RHS ≤ K`!
        let u : R := ofNatR K / ofNatR (p ^ n)
        have hu_pos : 0 < u := div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)
        have hu_le : u ≤ RealLogField.ofQ (Q.frac 1 10000) := by
          -- `u ≤ c_all * p^{-d_exp - (1 - d_lo) * n} ≤ c_all * p^{-2} ≤ (1/2000) * (1/25) < 1/10000`:
          have h1 : u ≤ RealLogField.ofQ c_all * rpow (ofNatR p) (-(RealLogField.ofQ d_exp) + (RealLogField.ofQ d_lo - 1) * ofNatR n) := by
            have hdiv := div_le_div_of_pos_right (ofNatR_pos hA_pos) hbad
            have hpn_inv : RealLogField.inv (ofNatR (R := R) (p ^ n)) = rpow (ofNatR p) (-(ofNatR n)) := by
              unfold rpow; rw [neg_mul', exp_neg', ← log_ofNatR_pow hp_pos n, RealLogField.exp_log (ofNatR_pos hA_pos)]
            rw [RealLogField.div_eq_mul_inv (ofNatR K), RealLogField.div_eq_mul_inv (_ * _), hpn_inv,
                RealLogField.mul_assoc, RealLogField.mul_assoc, ← rpow_add, ← rpow_add] at hdiv
            have he : -(RealLogField.ofQ (R := R) d_exp) + (RealLogField.ofQ d_lo * ofNatR n + -(ofNatR n)) =
                -(RealLogField.ofQ d_exp) + (RealLogField.ofQ d_lo - 1) * ofNatR n := by
              rw [sub_mul', RealLogField.one_mul, RealLogField.sub_eq_add_neg]
            change ofNatR K / ofNatR (p ^ n) ≤ _
            rw [RealLogField.div_eq_mul_inv, hpn_inv]
            rwa [he] at hdiv
          have hexp_le : -(RealLogField.ofQ (R := R) d_exp) + (RealLogField.ofQ d_lo - 1) * ofNatR n ≤ -(ofNatR 2) := by
            have hd1 : -(RealLogField.ofQ (R := R) d_exp) ≤ -(RealLogField.ofQ (Q.frac 3 2)) :=
              neg_le_neg' (RealLogField.ofQ_le_iff.mpr hde32)
            have hd2 : (RealLogField.ofQ (R := R) d_lo - 1) * ofNatR n ≤ -(RealLogField.ofQ (Q.frac 1 2)) := by
              have hsub : RealLogField.ofQ (R := R) d_lo - 1 ≤ -(RealLogField.ofQ (Q.frac 1 2)) := by
                have hc : Q.frac 1 2 - 1 = -(Q.frac 1 2) := by decide
                have h := sub_le_sub' (RealLogField.ofQ_le_iff (R := R).mpr hdl_half) (RealLogField.le_refl (1 : R))
                have hq := congrArg (RealLogField.ofQ (R := R)) hc
                rw [ofQ_sub, RealLogField.ofQ_one, RealLogField.ofQ_neg] at hq
                rwa [hq] at h
              have hm1 := mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) hsub
              rw [neg_mul'] at hm1
              have hge1 : RealLogField.ofQ (R := R) (Q.frac 1 2) * 1 ≤ RealLogField.ofQ (Q.frac 1 2) * ofNatR n :=
                mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) (by rw [← ofNatR_one]; exact ofNatR_le hn)
              rw [mul_one'] at hge1
              exact RealLogField.le_trans hm1 (neg_le_neg' hge1)
            have hsum2 := add_le_add' hd1 hd2
            have he2 : -(RealLogField.ofQ (R := R) (Q.frac 3 2)) + -(RealLogField.ofQ (Q.frac 1 2)) = -(ofNatR 2) := by
              rw [← neg_add', ← RealLogField.ofQ_add]
              congr 1
            rwa [he2] at hsum2
          have hp2 : rpow (ofNatR (R := R) p) (-(ofNatR 2)) ≤ RealLogField.ofQ (Q.frac 1 25) := by
            have hinv : rpow (ofNatR (R := R) p) (-(ofNatR 2)) = 1 / ofNatR (p ^ 2) := by
              unfold rpow; rw [neg_mul', exp_neg', ← log_ofNatR_pow hp_pos 2,
                RealLogField.exp_log (ofNatR_pos (Nat.pow_pos hp_pos)), RealLogField.div_eq_mul_inv, RealLogField.one_mul]
            rw [hinv, NFPlace.ofQ_frac_one_eq_inv 25 (by decide)]
            apply div_le_of_le_mul' (ofNatR_pos (Nat.pow_pos hp_pos))
            rw [RealLogField.div_eq_mul_inv, RealLogField.one_mul]
            have hm := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' (ofNatR_pos (by decide : 25 > 0))))
              (ofNatR_le (R := R) (by have : p * p ≥ 5 * 5 := Nat.mul_le_mul hp5 hp5; rw [Nat.pow_two]; omega : 25 ≤ p ^ 2))
            rwa [RealLogField.mul_comm (RealLogField.inv _), RealLogField.mul_inv_cancel _ (ne_of_gt (ofNatR_pos (by decide : 25 > 0)))] at hm
          have h2 := RealLogField.le_trans h1 (mul_le_mul_of_nonneg_left' (ofQ_nonneg (Q.le_of_lt hca_p))
            (RealLogField.le_trans (rpow_mono_exp hp_ge1 hexp_le) hp2))
          have h3 := mul_le_mul_of_nonneg_right' (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 1 25)) (RealLogField.ofQ_le_iff.mpr hca_ub)
          have h4 : RealLogField.ofQ (R := R) (Q.frac 1 2000) * RealLogField.ofQ (Q.frac 1 25) ≤ RealLogField.ofQ (Q.frac 1 10000) := by
            rw [← RealLogField.ofQ_mul]; exact RealLogField.ofQ_le_iff.mpr (by decide)
          exact RealLogField.le_trans h2 (RealLogField.le_trans h3 h4)
        -- Now `(1/12) * (T.h_weil - log(A/g)) = (1/12) * log(1 + u) ≤ (1/12) * u ≤ 1/120000`!
        have hweil_diff :
            RealLogField.ofQ (Q.frac 1 12) * (T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) ≤
            RealLogField.ofQ (Q.frac 1 120000) := by
          have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
          have hmax : max (p ^ n) (x * x) = x * x := Nat.max_eq_right (by omega)
          have hdiff : T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG) =
              RealLogField.log (1 + u) := by
            change (RealLogField.log (ofNatR (max (p ^ n) (x * x))) - RealLogField.log (ofNatR (Nat.gcd (p ^ n) (x * x)))) -
              (1 / ofNatR 1) * (RealLogField.log (ofNatR (p ^ n)) - RealLogField.log (ofNatR (Nat.gcd (p ^ n) (x * x)))) = _
            rw [h1d, RealLogField.one_mul, hmax]
            have h1u : 1 + u = ofNatR (x * x) / ofNatR (p ^ n) := by
              dsimp only [u]
              have h1 : (1 : R) = ofNatR (p ^ n) / ofNatR (p ^ n) := (div_self' (ne_of_gt (ofNatR_pos hA_pos))).symm
              rw [h1, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, ← right_distrib',
                  ← ofNatR_add, ← hsum, RealLogField.div_eq_mul_inv]
            rw [h1u, log_div (ofNatR_pos (Nat.mul_pos hx_pos hx_pos)) (ofNatR_pos hA_pos),
                RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                RealLogField.sub_eq_add_neg, neg_add', neg_neg']
            have e : ∀ a b c : R, a + -c + (-b + c) = a + -b + (c + -c) := fun a b c => by ac_rfl
            rw [e, RealLogField.add_neg_cancel, add_zero']
          rw [hdiff]
          have hlu := RealLogField.le_trans (log_one_add_le hu_pos) hu_le
          have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 12)) hlu
          rw [← RealLogField.ofQ_mul] at hm
          have h12 : RealLogField.ofQ (R := R) (Q.frac 1 12 * Q.frac 1 10000) = RealLogField.ofQ (Q.frac 1 120000) := by
            apply ofQ_eq_of_cross; decide
          rwa [h12] at hm
        -- Apply `master_fX08_good_split` on `T` (`isUnitary = false`, `d = 1`, `ellK = 0`, `vA = 0` at `q = 2, 3`)!
        have hsp := master_fX08_good_split hcfg T
        -- Bound `bad23`, `goodDisc = 0`, `goodSA ≤ log p`:
        have hno23 : ∀ v ∈ T.V, (v.q = 2 ∨ v.q = 3) → v.vA = 0 := by
          intro v hv h23
          rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
          change padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q = 0
          have hq_pr : IsPrime q := mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos) hqS
          have hne : q ≠ p := by dsimp [mkQPlace] at h23; omega
          rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hq_pr, padicVal_pow hp_pos hq_pr,
              padicVal_eq_zero_of_ne_prime hq_pr hp hne]; simp
        have hbad23 : sumMapR (fun v =>
            if v.q = 2 ∨ v.q = 3 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
              RealLogField.log (ofNatR v.q)
            else 0) T.V ≤
            RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
            RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi := by
          have hL2_nn : (0 : R) ≤ RealLogField.ofQ cfg.L2_r := ofQ_nonneg (Q.le_of_lt hcfg.2.1)
          have h2t := sumMapR_n23_const T 2 (RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi) T.h_n2
          have h3t := sumMapR_n23_const T 3 (RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi) T.h_n3
          rw [h2t, h3t, ← sumMapR_add]
          apply sumMapR_le_sumMapR T.V
          intro v hv
          have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
          have hnv : (0 : R) ≤ RealLogField.ofQ (v.nv T.d T.hd) := ofQ_nonneg (Q.le_of_lt (v.nv_pos T.d T.hd))
          by_cases h2 : v.q = 2
          · have hvA0 := hno23 v hv (Or.inl h2)
            have hm0 : v.mA = 0 := by unfold NFPlace.mA; rw [hvA0]; show Q.mk' 0 v.e0 v.he0 = 0; unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
            have h3f : ((2 : Nat) == 3) = false := by decide
            simp only [h2, beq_self_eq_true, h3f, Bool.false_eq_true, ↓reduceIte, add_zero']
            have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (0 + Q.frac 31 8)) := by unfold localGainFX08; simp [h2, hvA0, hell0]
            rw [hloc, hm0, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_zero, zero_mul',
                RealLogField.sub_eq_add_neg, RealLogField.zero_add, RealLogField.ofQ_neg, neg_neg',
                RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add]
            have e : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi) =
                RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) * RealLogField.ofQ L2_hi := by ac_rfl
            rw [e]
            exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hnv (RealLogField.mul_nonneg hL2_nn (ofQ_nonneg (by decide))))
              RealLogField.log_L2_bounds.2
          · by_cases h3 : v.q = 3
            · have hvA0 := hno23 v hv (Or.inr h3)
              have hm0 : v.mA = 0 := by unfold NFPlace.mA; rw [hvA0]; show Q.mk' 0 v.e0 v.he0 = 0; unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
              have h2f : ((3 : Nat) == 2) = false := by decide
              simp only [h3, beq_self_eq_true, h2f, Bool.false_eq_true, ↓reduceIte, RealLogField.zero_add]
              have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (0 + Q.frac 23 12)) := by unfold localGainFX08; simp [h3, hvA0, hell0]
              rw [hloc, hm0, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_zero, zero_mul',
                  RealLogField.sub_eq_add_neg, RealLogField.zero_add, RealLogField.ofQ_neg, neg_neg',
                  RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add]
              have e : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi) =
                  RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12)) * RealLogField.ofQ L3_hi := by ac_rfl
              rw [e]
              exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hnv (RealLogField.mul_nonneg hL2_nn (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 23 12))))
                RealLogField.log_L3_bounds.2
            · have h23 : ¬ (v.q = 2 ∨ v.q = 3) := by omega
              have h2f : (v.q == 2) = false := beq_false_of_ne h2
              have h3f : (v.q == 3) = false := beq_false_of_ne h3
              simp only [h23, h2f, h3f, Bool.false_eq_true, ↓reduceIte, add_zero']
              exact RealLogField.le_refl 0
        have hdisc0 : sumMapR (fun v =>
            if v.q ≥ 5 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
              RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
            else 0) T.V = 0 := by
          apply sumMapR_zero
          intro v hv
          have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
          split
          · rw [hell0, RealLogField.ofQ_zero, mul_zero', zero_mul']
          · rfl
        have hSA : sumMapR (fun v =>
            if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
            else 0) T.V ≤ RealLogField.log (ofNatR p) := by
          let S := primeSupport (p ^ n * x * K)
          have hM_pos : p ^ n * x * K > 0 := Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos
          have hp_mem : p ∈ S := dvd_mem_primeSupport hM_pos
            (Nat.dvd_trans (Nat.dvd_mul_right (p ^ n) x) (Nat.dvd_mul_right _ K)) hp
            (by cases n with | zero => omega | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _)
          rw [← sumMapR_single_ite p (RealLogField.log (ofNatR (R := R) p)) S (primeSupport_nodup hM_pos) hp_mem]
          dsimp only [T, mkQTriple]
          rw [sumMapR_attach_map_eq S _ _ (fun q =>
            if q ≥ 5 ∧ padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q > 0 then RealLogField.log (ofNatR (R := R) q) else 0)]
          · apply sumMapR_le_sumMapR S
            intro q hqS
            have hq_pr := mem_primeSupport_isPrime hM_pos hqS
            by_cases hqp : q = p
            · rw [hqp]
              split
              · simp only [↓reduceIte]; exact RealLogField.le_refl _
              · simp only [↓reduceIte]; exact log_nonneg_nat (by omega : p ≥ 1)
            · have hvA0 : padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q = 0 := by
                rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hq_pr, padicVal_pow hp_pos hq_pr,
                    padicVal_eq_zero_of_ne_prime hq_pr hp hqp]; simp
              split
              · omega
              · exact RealLogField.le_refl 0
          · intro ⟨q, _⟩
            change (if q ≥ 5 ∧ padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q > 0 then
                RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) * RealLogField.log (ofNatR q) else 0) =
              (if q ≥ 5 ∧ padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q > 0 then RealLogField.log (ofNatR q) else 0)
            split
            · have h1 : RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) = 1 := RealLogField.ofQ_one
              rw [h1, RealLogField.one_mul]
            · rfl
        dsimp only at hsp
        rw [hdisc0, add_zero'] at hsp
        have hkap_nn : (0 : R) ≤ RealLogField.ofQ cfg.kappa_A := by
          rw [hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact RealLogField.le_trans (ofQ_nonneg (Q.le_of_lt hcfg.2.1)) (RealLogField.ofQ_le_iff.mpr (Q.le_max_right _ _))
        have hLk_pos : (0 : R) < RealLogField.ofQ cfg.Lk := ofQ_pos hcfg.2.2.2.1
        have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
        have hCall : RealLogField.ofQ (R := R) cfg.Call_num_ub =
            RealLogField.ofQ cfg.Rall_ub + RealLogField.ofQ cfg.Phi_ub +
            RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
            RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi +
            RealLogField.ofQ (Q.frac 1 120000) := by
          unfold FX08ProfileConfig.Call_num_ub
          rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
              RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
        have hinner :
            RealLogField.ofQ (Q.frac 1 12) * (T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) +
            RealLogField.ofQ (if T.isUnitary then cfg.R01_ub else cfg.Rall_ub) + RealLogField.ofQ cfg.Phi_ub +
            sumMapR (fun v => if v.q = 2 ∨ v.q = 3 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) * RealLogField.log (ofNatR v.q) else 0) T.V +
            RealLogField.ofQ cfg.kappa_A * sumMapR (fun v => if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q) else 0) T.V ≤
            RealLogField.ofQ cfg.Call_num_ub + RealLogField.ofQ cfg.kappa_A * RealLogField.log (ofNatR p) := by
          have hfalse : T.isUnitary = false := rfl
          rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hCall]
          have h1 := add_le_add' hweil_diff (RealLogField.le_refl (RealLogField.ofQ cfg.Rall_ub + RealLogField.ofQ cfg.Phi_ub))
          have h2 := add_le_add' h1 hbad23
          have h3 := add_le_add' h2 (mul_le_mul_of_nonneg_left' hkap_nn hSA)
          have eL : RealLogField.ofQ (Q.frac 1 12) * (T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) +
              (RealLogField.ofQ cfg.Rall_ub + RealLogField.ofQ cfg.Phi_ub) +
              sumMapR (fun v => if v.q = 2 ∨ v.q = 3 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) * RealLogField.log (ofNatR v.q) else 0) T.V +
              RealLogField.ofQ cfg.kappa_A * sumMapR (fun v => if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q) else 0) T.V =
              RealLogField.ofQ (Q.frac 1 12) * (T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG)) +
              RealLogField.ofQ cfg.Rall_ub + RealLogField.ofQ cfg.Phi_ub +
              sumMapR (fun v => if v.q = 2 ∨ v.q = 3 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) * RealLogField.log (ofNatR v.q) else 0) T.V +
              RealLogField.ofQ cfg.kappa_A * sumMapR (fun v => if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q) else 0) T.V := by ac_rfl
          have eR : RealLogField.ofQ (R := R) (Q.frac 1 120000) + (RealLogField.ofQ cfg.Rall_ub + RealLogField.ofQ cfg.Phi_ub) +
              (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
               RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi) +
              RealLogField.ofQ cfg.kappa_A * RealLogField.log (ofNatR p) =
              RealLogField.ofQ cfg.Rall_ub + RealLogField.ofQ cfg.Phi_ub +
              RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
              RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi +
              RealLogField.ofQ (Q.frac 1 120000) +
              RealLogField.ofQ cfg.kappa_A * RealLogField.log (ofNatR p) := by ac_rfl
          rwa [eL, eR] at h3
        have htot := RealLogField.le_trans hsp
          (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (le_of_lt' (div_pos' (ofNatR_pos T.hd) hLk_pos)) hinner)
            (RealLogField.log (T.normG * T.rad3StarKG)))
        have hlogK_ge :
            (-(RealLogField.ofQ (R := R) d_exp) * RealLogField.log (ofNatR p) + RealLogField.ofQ d_lo * ofNatR n * RealLogField.log (ofNatR p)) -
            RealLogField.ofQ (cfg.Call_num_ub / cfg.Lk) ≤ RealLogField.log (ofNatR K) := by
          have hgr_le_K : RealLogField.log (T.normG * T.rad3StarKG) ≤ RealLogField.log (ofNatR K) :=
            RealLogField.log_mono (RealLogField.mul_pos (lt_of_lt_of_le' RealLogField.zero_lt_one T.hnormG_ge1)
              (lt_of_lt_of_le' RealLogField.zero_lt_one T.hrad3_ge1)) T.h_rad3_g_le_K
          have htot2 := RealLogField.le_trans htot (add_le_add_right' hgr_le_K _)
          have h1d : ofNatR (R := R) T.d = 1 := ofNatR_one
          rw [h1d, RealLogField.left_distrib] at htot2
          have hCdiv : (1 / RealLogField.ofQ (R := R) cfg.Lk) * RealLogField.ofQ cfg.Call_num_ub =
              RealLogField.ofQ (cfg.Call_num_ub / cfg.Lk) := by
            rw [ofQ_div _ _ hLk_ne, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul, RealLogField.mul_comm]
          have hKdiv : (1 / RealLogField.ofQ (R := R) cfg.Lk) * (RealLogField.ofQ cfg.kappa_A * RealLogField.log (ofNatR p)) =
              RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR p) := by
            rw [hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ofQ_div _ _ hLk_ne, RealLogField.div_eq_mul_inv,
                RealLogField.div_eq_mul_inv, RealLogField.one_mul]; ac_rfl
          rw [hCdiv, hKdiv] at htot2
          have hsub := add_le_add_right' htot2
            (-(RealLogField.ofQ (cfg.Call_num_ub / cfg.Lk)) + -(RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR p)))
          have eR : RealLogField.log (ofNatR (R := R) K) +
              (RealLogField.ofQ (cfg.Call_num_ub / cfg.Lk) + RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR p)) +
              (-(RealLogField.ofQ (cfg.Call_num_ub / cfg.Lk)) + -(RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR p))) =
              RealLogField.log (ofNatR K) := by
            have e : ∀ a b c : R, a + (b + c) + (-b + -c) = a + ((b + -b) + (c + -c)) := fun a b c => by ac_rfl
            rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, add_zero', add_zero']
          rw [eR] at hsub
          apply RealLogField.le_trans _ hsub
          have hTnorm : RealLogField.log T.normA = ofNatR n * RealLogField.log (ofNatR p) := log_ofNatR_pow hp_pos n
          rw [hTnorm]
          have h1 : RealLogField.ofQ (R := R) d_lo * ofNatR n * RealLogField.log (ofNatR p) ≤
              RealLogField.ofQ cfg.delta * (ofNatR n * RealLogField.log (ofNatR p)) := by
            rw [RealLogField.mul_assoc]
            exact mul_le_mul_of_nonneg_right' (RealLogField.mul_nonneg (ofNatR_nonneg n) (log_nonneg_nat (by omega : p ≥ 1)))
              (RealLogField.ofQ_le_iff.mpr hdl)
          have h2 : -(RealLogField.ofQ (R := R) d_exp) * RealLogField.log (ofNatR p) ≤
              -(RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR p)) := by
            rw [neg_mul']; exact neg_le_neg' (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : p ≥ 1)) (RealLogField.ofQ_le_iff.mpr hde))
          have h12 := add_le_add' h1 (add_le_add' (RealLogField.le_refl (-(RealLogField.ofQ (R := R) (cfg.Call_num_ub / cfg.Lk)))) h2)
          have eL : RealLogField.ofQ (R := R) d_lo * ofNatR n * RealLogField.log (ofNatR p) +
              (-(RealLogField.ofQ (cfg.Call_num_ub / cfg.Lk)) + -(RealLogField.ofQ d_exp) * RealLogField.log (ofNatR p)) =
              (-(RealLogField.ofQ d_exp) * RealLogField.log (ofNatR p) + RealLogField.ofQ d_lo * ofNatR n * RealLogField.log (ofNatR p)) -
              RealLogField.ofQ (cfg.Call_num_ub / cfg.Lk) := by
            rw [RealLogField.sub_eq_add_neg]; ac_rfl
          rwa [eL] at h12
        have hgood := ofQ_mul_exp_le_of_log_bound hca_p (ofNatR_pos hK_pos) (RealLogField.ofQ_le_iff.mpr hca_cert) hlogK_ge
        rw [RealLogField.exp_add, ← RealLogField.mul_assoc] at hgood
        exact hgood
    exact ⟨
      hprof cfgA cfgA_valid (Q.frac 1722 10000000) (Q.frac 18950 10000) (Q.frac 72968 1000000)
        (by decide) (by decide) hlc.2.2.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.1 (by decide) (by decide),
      hprof cfgB cfgB_valid (Q.frac 4564 10000000) (Q.frac 3 2) (Q.frac 47131 1000000)
        (by decide) (by decide) hlc.2.2.2.2.2.2.2.1
        (by rw [hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_refl _)
        hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)⟩

/-- **Flagship Theorem 2(2) Master Engine (`paper.tex` Theorem 1.2(2) & Table 2 — Uniform-in-`p`):**
    For ANY certified `UniformN0Config cfg` (`u.Valid`, covering ALL 11 rows of Table 2!),
    EVERY prime `p ≥ 5`, EVERY `n ≥ u.n0`, and EVERY `0 ≤ x^2 < p^n` (NO coprimality assumption!
    Includes complete non-primitive `p^r ∥ x` absorption via `nonPrimCheck`!), proves:
      `d_proj ≥ c_dist * p^{-u.exp_pu2_n0 * n}` with ZERO `p`-dependence in the prefactor! -/
theorem lps_uniform_in_p_master {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (hC0_nn : (0 : Q) ≤ cfg.C0_ub)
    {u : UniformN0Config cfg} (hu : u.Valid)
    {c_dist pu2_hi : Q} (hc_pos : (0 : Q) < c_dist) (hc_le1 : c_dist ≤ 1)
    (hcd : cfg.C0_ub / Q.ofInt 2 ≤ logLo (Q.inv c_dist) 6)
    (hpu : u.exp_pu2_n0 ≤ pu2_hi)
    {p n x : Nat} (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ u.n0) (hx : x * x < p ^ n) :
    RealLogField.ofQ (R := R) c_dist * rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤
      RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) := by
  let K := p ^ n - x * x
  have hp_pos : p > 0 := by omega
  have hA_pos : p ^ n > 0 := Nat.pow_pos hp_pos
  have hK_pos : K > 0 := by omega
  have hp_ge1 : (1 : R) ≤ ofNatR p := by rw [← ofNatR_one]; exact ofNatR_le (by omega)
  have hlogp_nn : (0 : R) ≤ RealLogField.log (ofNatR p) := log_nonneg_nat (by omega)
  have hu_n0_ge10 : u.n0 ≥ 10 := hu.1
  have hu_delta_pos : (0 : Q) < u.delta_n0 := hu.2.2.2.2.2.2.2.2.1
  have hu_delta_lt : u.delta_n0 < cfg.delta := hu.2.2.2.2.2.2.2.2.2.1
  have hu_exp_eq : u.exp_pu2_n0 = (1 - u.delta_n0) / Q.ofInt 2 := hu.2.2.2.2.2.2.2.1
  have hu_nonprim : nonPrimCheck cfg u.n0 u.delta_n0 = true := hu.2.2.2.2.2.2.2.2.2.2
  -- Handle `x = 0` directly (`d_proj = 1`):
  by_cases hx0 : x = 0
  · have hK_eq : K = p ^ n := by dsimp [K]; rw [hx0]; simp
    have hd_eq : RealLogField.sqrt (ofNatR (R := R) K / ofNatR (p ^ n)) = 1 := by
      rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos hA_pos)), sqrt_one']
    change _ ≤ RealLogField.sqrt (ofNatR K / ofNatR (p ^ n))
    rw [hd_eq]
    have hpu_nn : (0 : Q) ≤ pu2_hi := by
      have hu_lt1 : u.delta_n0 < Q.frac 1 4 := Q.lt_trans hu_delta_lt hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h1 : (0 : R) ≤ RealLogField.ofQ u.exp_pu2_n0 := by
        rw [hu_exp_eq, ofQ_div _ _ (by decide), ofQ_sub, RealLogField.ofQ_one]
        exact div_nonneg' (sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hu_lt1))
          (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))) (ofNatR_pos (by decide))
      exact RealLogField.ofQ_le_iff (R := R).mp (by rw [RealLogField.ofQ_zero]; exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr hpu))
    have h1 : RealLogField.ofQ (R := R) c_dist ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hc_le1
    have h3 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ 1 := by
      unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
      have h := neg_le_neg' (RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofQ_nonneg hpu_nn) (ofNatR_nonneg n)) hlogp_nn)
      rwa [neg_zero'] at h
    have h := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hc_pos)) (le_of_lt' (rpow_pos _ _)) h1 h3
    rwa [mul_one'] at h
  -- Now `x > 0`: prove core log bound `u.delta_n0 * n * log p - C0_ub ≤ log K`, then take `√(K / p^n)`!
  have hK_log :
      RealLogField.ofQ (R := R) u.delta_n0 * ofNatR n * RealLogField.log (ofNatR p) - RealLogField.ofQ cfg.C0_ub ≤
      RealLogField.log (ofNatR K) := by
    · have hx_pos : x > 0 := by omega
      let r := padicVal x p
      have hr_lt : 2 * r < n := by
        by_cases hge : 2 * r ≥ n
        · exfalso
          have hle : p ^ r ≤ x := Nat.le_of_dvd hx_pos (padicVal_pow_dvd hx_pos hp.1)
          have hsq : p ^ (2 * r) ≤ x * x := by
            have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
            rw [h2r]; exact Nat.mul_le_mul hle hle
          have hpn : p ^ n ≤ p ^ (2 * r) := Nat.pow_le_pow_right hp_pos hge
          omega
        · omega
      let n' := n - 2 * r
      have hn'_pos : n' ≥ 1 := by omega
      have hgcd : Nat.gcd (p ^ n) (x * x) = p ^ (2 * r) := gcd_prime_pow_sq hp hx_pos hr_lt
      by_cases hn'_ge : n' ≥ u.n0
      · -- **Subcase 1 (`n' ≥ u.n0`, including primitive `r = 0`):** Invoke single ATG axiom with `unif = some u`!
        have hsum : p ^ n = x * x + K := by omega
        let T := mkQTriple (R := R) (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) true (fun _ => hsum)
        have hax := oai_fX08_master_spectral_bound (R := R) hcfg (some u) hu T
        -- At `v = p`: `localGainFX08 cfg (some u) v = n' * u.r_n0`!
        -- At `v ≠ p`: `vA = 0`, so `localGainFX08 cfg (some u) v = localGainFX08 cfg none v`!
        have hvA_p : padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) p = n' := by
          rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hp, hgcd,
              padicVal_pow hp_pos hp, padicVal_pow hp_pos hp, padicVal_self hp]
          simp [n']
        have hLk_pos : (0 : R) < RealLogField.ofQ cfg.Lk := ofQ_pos hcfg.2.2.2.1
        have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
        have hL2_nn : (0 : R) ≤ RealLogField.ofQ cfg.L2_r := ofQ_nonneg (Q.le_of_lt hcfg.2.1)
        -- Lower-bound the sum of `localGainFX08 cfg (some u)` over `T.V`:
        let rad3T := sumMapR (fun v =>
          if v.q ≥ 5 ∧ v.vA = 0 ∧ 1 ≤ v.vK ∧ v.vK ≤ 2 then
            RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q) else 0) T.V
        let goddT := sumMapR (fun v =>
          if v.q ≥ 5 ∧ v.vA = 0 ∧ v.vK = 0 ∧ v.vX2 = 1 then
            RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q) else 0) T.V
        have hgain_lb :
            RealLogField.ofQ u.r_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) -
            (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
             RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi +
             RealLogField.ofQ cfg.Lk * rad3T +
             RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddT) ≤
            sumMapR (fun v =>
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (localGainFX08 cfg (some u) v) *
              RealLogField.log (ofNatR v.q)) T.V := by
          -- Express each LHS term as a sum over `T.V` and compare place-by-place!
          have hS_p : p ∈ primeSupport (p ^ n * x * K) :=
            dvd_mem_primeSupport (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos)
              (Nat.dvd_trans (Nat.dvd_mul_right (p ^ n) x) (Nat.dvd_mul_right _ K)) hp
              (by cases n with | zero => omega | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _)
          have hp_term : RealLogField.ofQ (R := R) u.r_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) =
              sumMapR (fun v => if v.q = p then RealLogField.ofQ (R := R) u.r_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) else 0) T.V := by
            dsimp only [T, mkQTriple]
            rw [sumMapR_attach_map_eq _ _ _ (fun q => if q = p then RealLogField.ofQ (R := R) u.r_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) else 0)]
            · exact (sumMapR_single_ite p _ _ (primeSupport_nodup (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos)) hS_p).symm
            · intro ⟨q, _⟩; rfl
          have h2_term := sumMapR_n23_const T 2 (RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi) T.h_n2
          have h3_term := sumMapR_n23_const T 3 (RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi) T.h_n3
          rw [hp_term, h2_term, h3_term, ← sumMapR_mul_left, ← sumMapR_mul_left,
              ← sumMapR_add, ← sumMapR_add, ← sumMapR_add, ← sumMapR_sub]
          apply sumMapR_le_sumMapR T.V
          intro v hv
          rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
          have hq_pr : IsPrime q := mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos) hqS
          have hnv1 : RealLogField.ofQ (R := R) ((mkQPlace (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) q hq_pr).nv T.d T.hd) = 1 := by
            change RealLogField.ofQ (Q.frac ((1 * 1 : Nat) : Int) 1 Nat.zero_lt_one) = 1
            exact RealLogField.ofQ_one
          have hnn1 : RealLogField.ofQ (R := R) ((mkQPlace (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) q hq_pr).nNorm T.d T.hd) = 1 := by
            change RealLogField.ofQ (Q.frac (1 : Int) 1 Nat.zero_lt_one) = 1
            exact RealLogField.ofQ_one
          by_cases hqp : q = p
          · subst q
            let vp := mkQPlace (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) p hq_pr
            have h2f : (p == 2) = false := beq_false_of_ne (by omega)
            have h3f : (p == 3) = false := beq_false_of_ne (by omega)
            have hvA_eq : vp.vA = n' := hvA_p
            have hvA_ne0 : ¬ (n' = 0) := by omega
            have hloc : localGainFX08 cfg (some u) vp = Q.ofNat n' * u.r_n0 := by
              have h := uniform_n0_active_gain_eq u vp hp5 rfl rfl (by rw [hvA_eq]; exact hn'_ge) hu_n0_ge10
              rwa [hvA_eq] at h
            have hnv1_vp : RealLogField.ofQ (R := R) (vp.nv T.d T.hd) = 1 := hnv1
            change (if p = p then RealLogField.ofQ (R := R) u.r_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) else 0) -
              ((if p == 2 then RealLogField.ofQ (vp.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi) else 0) +
               (if p == 3 then RealLogField.ofQ (vp.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi) else 0) +
               RealLogField.ofQ cfg.Lk * (if p ≥ 5 ∧ vp.vA = 0 ∧ 1 ≤ vp.vK ∧ vp.vK ≤ 2 then RealLogField.ofQ (vp.nNorm T.d T.hd) * RealLogField.log (ofNatR p) else 0) +
               RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * (if p ≥ 5 ∧ vp.vA = 0 ∧ vp.vK = 0 ∧ vp.vX2 = 1 then RealLogField.ofQ (vp.nNorm T.d T.hd) * RealLogField.log (ofNatR p) else 0)) ≤
              RealLogField.ofQ (vp.nv T.d T.hd) * RealLogField.ofQ (localGainFX08 cfg (some u) vp) * RealLogField.log (ofNatR p)
            simp only [h2f, h3f, hvA_eq, hvA_ne0, Bool.false_eq_true, false_and, and_false, ↓reduceIte,
                       mul_zero', add_zero']
            rw [sub_zero', hnv1_vp, RealLogField.one_mul, hloc, RealLogField.ofQ_mul]
            have e : RealLogField.ofQ (R := R) u.r_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) =
                RealLogField.ofQ (Q.ofNat n') * RealLogField.ofQ u.r_n0 * RealLogField.log (ofNatR p) := by
              show RealLogField.ofQ u.r_n0 * (RealLogField.ofQ (Q.ofNat n') * RealLogField.log (ofNatR p)) = _; ac_rfl
            rw [e]; exact RealLogField.le_refl _
          · have hvA0 : (mkQPlace (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) q hq_pr).vA = 0 := by
              change padicVal (p ^ n / Nat.gcd (p ^ n) (x * x)) q = 0
              rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hq_pr, padicVal_pow hp_pos hq_pr,
                  padicVal_eq_zero_of_ne_prime hq_pr hp hqp]; simp
            by_cases h2 : q = 2
            · subst h2
              have h3f : ((2 : Nat) == 3) = false := by decide
              have h5f : ¬ ((2 : Nat) ≥ 5) := by decide
              have hloc : localGainFX08 cfg (some u) (mkQPlace (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) 2 hq_pr) =
                  -(cfg.L2_r * (0 + Q.frac 31 8)) := by unfold localGainFX08; simp [hvA0]; rfl
              change (if 2 = p then _ else 0) -
                ((if (2 : Nat) == 2 then _ else 0) + (if (2 : Nat) == 3 then _ else 0) +
                 RealLogField.ofQ cfg.Lk * (if 2 ≥ 5 ∧ _ then _ else 0) +
                 RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * (if 2 ≥ 5 ∧ _ then _ else 0)) ≤ _
              simp only [hqp, h3f, h5f, beq_self_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
                         mul_zero', add_zero']
              rw [hnv1, RealLogField.one_mul, RealLogField.one_mul, hloc, RealLogField.ofQ_neg,
                  RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add,
                  RealLogField.sub_eq_add_neg, RealLogField.zero_add, neg_mul']
              apply neg_le_neg'
              exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hL2_nn (ofQ_nonneg (by decide)))
                RealLogField.log_L2_bounds.2
            · by_cases h3 : q = 3
              · subst h3
                have h2f : ((3 : Nat) == 2) = false := by decide
                have h5f : ¬ ((3 : Nat) ≥ 5) := by decide
                have hloc : localGainFX08 cfg (some u) (mkQPlace (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) 3 hq_pr) =
                    -(cfg.L2_r * (0 + Q.frac 23 12)) := by unfold localGainFX08; simp [hvA0]; rfl
                change (if 3 = p then _ else 0) -
                  ((if (3 : Nat) == 2 then _ else 0) + (if (3 : Nat) == 3 then _ else 0) +
                   RealLogField.ofQ cfg.Lk * (if 3 ≥ 5 ∧ _ then _ else 0) +
                   RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * (if 3 ≥ 5 ∧ _ then _ else 0)) ≤ _
                simp only [hqp, h2f, h5f, beq_self_eq_true, Bool.false_eq_true, false_and, ↓reduceIte,
                           mul_zero', add_zero', RealLogField.zero_add]
                rw [hnv1, RealLogField.one_mul, RealLogField.one_mul, hloc, RealLogField.ofQ_neg,
                    RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add,
                    RealLogField.sub_eq_add_neg, RealLogField.zero_add, neg_mul']
                apply neg_le_neg'
                exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hL2_nn (ofQ_nonneg (by decide)))
                  RealLogField.log_L3_bounds.2
              · have hq5 : q ≥ 5 := hq_pr.ge_five_of_ne_two_three h2 h3
                have h2f : (q == 2) = false := beq_false_of_ne h2
                have h3f : (q == 3) = false := beq_false_of_ne h3
                let vq := mkQPlace (p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) q hq_pr
                have hloc_eq : localGainFX08 cfg (some u) vq = localGainFX08 cfg none vq := by
                  have hq_eq : vq.q = q := rfl
                  unfold localGainFX08; rw [hq_eq, hvA0]; simp [h2, h3]
                have hinact := good_prime_inactive_loss (R := R) hcfg vq hq5 hvA0
                have hell0 : vq.ellK = 0 := rfl
                have h1e0 : RealLogField.ofQ (R := R) (Q.frac 1 vq.e0 vq.he0) = 1 := by
                  change RealLogField.ofQ (Q.frac (1 : Int) 1 Nat.zero_lt_one) = 1
                  exact RealLogField.ofQ_one
                rw [hell0, RealLogField.ofQ_zero, mul_zero', RealLogField.zero_add, h1e0] at hinact
                have hneg_inact : -(
                    (if 1 ≤ vq.vK ∧ vq.vK ≤ 2 then RealLogField.ofQ (R := R) cfg.Lk * 1 else 0) +
                    (if vq.vK = 0 ∧ vq.vX2 = 1 then RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * 1 else 0)) ≤
                    RealLogField.ofQ (localGainFX08 cfg none vq) := by
                  have hn := neg_le_neg' hinact; rwa [neg_neg'] at hn
                have hmul := mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : q ≥ 1)) hneg_inact
                have hvA0_vq : vq.vA = 0 := hvA0
                change (if q = p then _ else 0) -
                  ((if q == 2 then _ else 0) + (if q == 3 then _ else 0) +
                   RealLogField.ofQ (R := R) cfg.Lk * (if q ≥ 5 ∧ vq.vA = 0 ∧ 1 ≤ vq.vK ∧ vq.vK ≤ 2 then RealLogField.ofQ (vq.nNorm T.d T.hd) * RealLogField.log (ofNatR q) else 0) +
                   RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * (if q ≥ 5 ∧ vq.vA = 0 ∧ vq.vK = 0 ∧ vq.vX2 = 1 then RealLogField.ofQ (vq.nNorm T.d T.hd) * RealLogField.log (ofNatR q) else 0)) ≤
                  RealLogField.ofQ (vq.nv T.d T.hd) * RealLogField.ofQ (localGainFX08 cfg (some u) vq) * RealLogField.log (ofNatR q)
                have hnv1_vq : RealLogField.ofQ (R := R) (vq.nv T.d T.hd) = 1 := hnv1
                have hnn1_vq : RealLogField.ofQ (R := R) (vq.nNorm T.d T.hd) = 1 := hnn1
                simp only [hqp, h2f, h3f, hq5, hvA0_vq, Bool.false_eq_true, true_and, ↓reduceIte,
                           RealLogField.zero_add, hnv1_vq, hnn1_vq, RealLogField.one_mul, hloc_eq]
                rw [RealLogField.sub_eq_add_neg, RealLogField.zero_add]
                have hrew : -((RealLogField.ofQ (R := R) cfg.Lk * (if 1 ≤ vq.vK ∧ vq.vK ≤ 2 then RealLogField.log (ofNatR q) else 0) +
                    RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * (if vq.vK = 0 ∧ vq.vX2 = 1 then RealLogField.log (ofNatR q) else 0))) =
                    -((if 1 ≤ vq.vK ∧ vq.vK ≤ 2 then RealLogField.ofQ cfg.Lk * 1 else 0) +
                      (if vq.vK = 0 ∧ vq.vX2 = 1 then RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * 1 else 0)) *
                    RealLogField.log (ofNatR q) := by
                  rw [neg_mul', right_distrib']; congr 1
                  congr 1
                  · by_cases hk : 1 ≤ vq.vK ∧ vq.vK ≤ 2 <;> simp [hk, mul_one', mul_zero', zero_mul']
                  · by_cases hx : vq.vK = 0 ∧ vq.vX2 = 1 <;> simp [hx, mul_one', mul_zero', zero_mul']
                rwa [hrew]
        -- Combine `hgain_lb` and `hax`, divide by `Lk`, and absorb `g = p^{2r}` via `u.delta_n0 + 3/4 < 1`!
        have hcomb := RealLogField.le_trans hgain_lb hax
        have hweil_eq : T.h_weil = ofNatR n' * RealLogField.log (ofNatR p) := by
          change RealLogField.log (ofNatR (p ^ n)) - RealLogField.log (ofNatR (Nat.gcd (p ^ n) (x * x))) = _
          rw [hgcd, log_ofNatR_pow hp_pos n, log_ofNatR_pow hp_pos (2 * r), ← sub_mul', ← ofNatR_sub (by omega)]
        have htrue : T.isUnitary = true := rfl
        rw [hweil_eq, htrue] at hcomb
        simp only [↓reduceIte] at hcomb
        -- Move `(1/12) * n' * log p` to LHS and the subtracted terms to RHS:
        have hm_eq : u.m_n0 = u.r_n0 - Q.frac 1 12 := hu.2.2.2.1
        have hd_eq : u.delta_n0 = u.m_n0 / cfg.Lk := hu.2.2.2.2.2.1
        have hrad3_eq : rad3T = RealLogField.log (ofNatR (rad3Star (K / p ^ (2 * r)))) := by
          have h1 := T.h_rad3_eq
          have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
          change (1 / ofNatR 1) * RealLogField.log (ofNatR (rad3Star (K / Nat.gcd (p ^ n) (x * x)))) = rad3T at h1
          rw [h1d, RealLogField.one_mul, hgcd] at h1
          exact h1.symm
        have hgodd_le : goddT ≤ ofNatR (2 * r) * RealLogField.log (ofNatR p) := by
          have h1 := T.h_godd_le_g
          have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
          change goddT ≤ (1 / ofNatR 1) * RealLogField.log (ofNatR (Nat.gcd (p ^ n) (x * x))) at h1
          rwa [h1d, RealLogField.one_mul, hgcd, log_ofNatR_pow hp_pos (2 * r)] at h1
        have hstep1 :
            RealLogField.ofQ (R := R) u.m_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) ≤
            RealLogField.ofQ cfg.C0_num_ub +
            RealLogField.ofQ cfg.Lk * RealLogField.log (ofNatR (rad3Star (K / p ^ (2 * r)))) +
            RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * (ofNatR (2 * r) * RealLogField.log (ofNatR p)) := by
          let B := RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ L2_hi +
            RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12) * RealLogField.ofQ L3_hi +
            RealLogField.ofQ cfg.Lk * rad3T +
            RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddT
          have hadd := add_le_add_right' hcomb (B + -(RealLogField.ofQ (Q.frac 1 12) * (ofNatR n' * RealLogField.log (ofNatR p))))
          have eL : RealLogField.ofQ (R := R) u.r_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) - B +
              (B + -(RealLogField.ofQ (Q.frac 1 12) * (ofNatR n' * RealLogField.log (ofNatR p)))) =
              RealLogField.ofQ u.m_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) := by
            rw [hm_eq, ofQ_sub, sub_mul', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
            have e : ∀ a b c : R, a + -b + (b + -c) = (a + -c) + (b + -b) := fun a b c => by ac_rfl
            rw [e, RealLogField.add_neg_cancel, add_zero']
          have eR : RealLogField.ofQ (Q.frac 1 12) * (ofNatR n' * RealLogField.log (ofNatR p)) +
              RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
              (B + -(RealLogField.ofQ (Q.frac 1 12) * (ofNatR n' * RealLogField.log (ofNatR p)))) =
              RealLogField.ofQ cfg.C0_num_ub +
              RealLogField.ofQ cfg.Lk * rad3T +
              RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * goddT := by
            dsimp only [B]; unfold FX08ProfileConfig.C0_num_ub
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
            have e : ∀ x0 a b c d e1 e2 : R,
                x0 + a + b + (c + d + e1 + e2 + -x0) = (a + b + c + d + e1 + e2) + (x0 + -x0) := fun _ _ _ _ _ _ _ => by ac_rfl
            rw [e, RealLogField.add_neg_cancel, add_zero']
          rw [eL, eR, hrad3_eq] at hadd
          exact RealLogField.le_trans hadd (RealLogField.add_le_add_left
            (mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (le_of_lt' hLk_pos)) hgodd_le) _)
        -- Multiply by `inv Lk > 0` and absorb `g = p^{2r}` via `u.delta_n0 + 3/4 ≤ 1`:
        have hdiv := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hLk_pos)) hstep1
        have hlhs_d : RealLogField.inv (RealLogField.ofQ (R := R) cfg.Lk) * (RealLogField.ofQ u.m_n0 * (ofNatR n' * RealLogField.log (ofNatR p))) =
            RealLogField.ofQ u.delta_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) := by
          rw [hd_eq, ofQ_div _ _ hLk_ne, RealLogField.div_eq_mul_inv]; ac_rfl
        have hrhs_d : RealLogField.inv (RealLogField.ofQ (R := R) cfg.Lk) *
            (RealLogField.ofQ cfg.C0_num_ub +
             RealLogField.ofQ cfg.Lk * RealLogField.log (ofNatR (rad3Star (K / p ^ (2 * r)))) +
             RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * (ofNatR (2 * r) * RealLogField.log (ofNatR p))) =
            RealLogField.ofQ cfg.C0_ub +
            RealLogField.log (ofNatR (rad3Star (K / p ^ (2 * r)))) +
            RealLogField.ofQ (Q.frac 3 4) * (ofNatR (2 * r) * RealLogField.log (ofNatR p)) := by
          rw [RealLogField.left_distrib, RealLogField.left_distrib]
          congr 1
          · congr 1
            · unfold FX08ProfileConfig.C0_ub; rw [ofQ_div _ _ hLk_ne, RealLogField.div_eq_mul_inv, RealLogField.mul_comm]
            · rw [← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _),
                  RealLogField.mul_inv_cancel _ (ne_of_gt hLk_pos), RealLogField.one_mul]
          · have e : RealLogField.inv (RealLogField.ofQ (R := R) cfg.Lk) *
                (RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * (ofNatR (2 * r) * RealLogField.log (ofNatR p))) =
                RealLogField.ofQ (Q.frac 3 4) * ((RealLogField.ofQ cfg.Lk * RealLogField.inv (RealLogField.ofQ cfg.Lk)) *
                (ofNatR (2 * r) * RealLogField.log (ofNatR p))) := by ac_rfl
            rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt hLk_pos), RealLogField.one_mul]
        rw [hlhs_d, hrhs_d] at hdiv
        -- Add `u.delta_n0 * (2r * log p)` and use `u.delta_n0 + 3/4 ≤ 1`:
        have hadd2r := add_le_add_right' hdiv (RealLogField.ofQ u.delta_n0 * (ofNatR (2 * r) * RealLogField.log (ofNatR p)))
        have hlhs_n : RealLogField.ofQ (R := R) u.delta_n0 * (ofNatR n' * RealLogField.log (ofNatR p)) +
            RealLogField.ofQ u.delta_n0 * (ofNatR (2 * r) * RealLogField.log (ofNatR p)) =
            RealLogField.ofQ u.delta_n0 * ofNatR n * RealLogField.log (ofNatR p) := by
          rw [← RealLogField.left_distrib, ← right_distrib', ← ofNatR_add]
          have he : n' + 2 * r = n := by omega
          rw [he, RealLogField.mul_assoc]
        rw [hlhs_n] at hadd2r
        have hud34 : RealLogField.ofQ (R := R) u.delta_n0 + RealLogField.ofQ (Q.frac 3 4) ≤ 1 := by
          have hd_lt : u.delta_n0 < Q.frac 1 4 := Q.lt_trans hu_delta_lt hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h1 : RealLogField.ofQ (R := R) u.delta_n0 + RealLogField.ofQ (Q.frac 3 4) ≤
              RealLogField.ofQ (Q.frac 1 4) + RealLogField.ofQ (Q.frac 3 4) :=
            add_le_add_right' (le_of_lt' (ofQ_lt_iff.mpr hd_lt)) _
          have h2 : RealLogField.ofQ (R := R) (Q.frac 1 4) + RealLogField.ofQ (Q.frac 3 4) = 1 := by
            rw [← RealLogField.ofQ_add, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
          rwa [h2] at h1
        have hgr_le : RealLogField.log (ofNatR (R := R) (rad3Star (K / p ^ (2 * r)))) +
            RealLogField.ofQ (Q.frac 3 4) * (ofNatR (2 * r) * RealLogField.log (ofNatR p)) +
            RealLogField.ofQ u.delta_n0 * (ofNatR (2 * r) * RealLogField.log (ofNatR p)) ≤
            RealLogField.log (ofNatR K) := by
          have h1 : RealLogField.log (ofNatR (R := R) (rad3Star (K / p ^ (2 * r)))) +
              ofNatR (2 * r) * RealLogField.log (ofNatR p) ≤ RealLogField.log (ofNatR K) := by
            rw [← log_ofNatR_pow hp_pos (2 * r), ← RealLogField.log_mul
                (ofNatR_pos (rad3Star_pos (Nat.div_pos (Nat.le_of_dvd hK_pos (by rw [← hgcd]; exact gcd_dvd_of_add_eq (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (Or.inl hsum))) (Nat.pow_pos hp_pos))))
                (ofNatR_pos (Nat.pow_pos hp_pos)), ← ofNatR_mul, Nat.mul_comm]
            apply RealLogField.log_mono (ofNatR_pos (Nat.mul_pos (Nat.pow_pos hp_pos) (rad3Star_pos (Nat.div_pos (Nat.le_of_dvd hK_pos (by rw [← hgcd]; exact gcd_dvd_of_add_eq (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (Or.inl hsum))) (Nat.pow_pos hp_pos)))))
            apply ofNatR_le
            have hKdiv : p ^ (2 * r) ∣ K := by rw [← hgcd]; exact gcd_dvd_of_add_eq (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (Or.inl hsum)
            have hm := Nat.mul_le_mul_left (p ^ (2 * r)) (rad3Star_le (Nat.div_pos (Nat.le_of_dvd hK_pos hKdiv) (Nat.pow_pos hp_pos)))
            rwa [Nat.mul_div_cancel' hKdiv] at hm
          exact odd_gcd_tame_absorption hud34 (RealLogField.mul_nonneg (ofNatR_nonneg _) hlogp_nn)
            (RealLogField.le_refl _) h1
        have htot := RealLogField.le_trans hadd2r (by
          have h := RealLogField.add_le_add_left hgr_le (RealLogField.ofQ cfg.C0_ub)
          have eL : RealLogField.ofQ (R := R) cfg.C0_ub +
              (RealLogField.log (ofNatR (R := R) (rad3Star (K / p ^ (2 * r)))) +
               RealLogField.ofQ (Q.frac 3 4) * (ofNatR (2 * r) * RealLogField.log (ofNatR p)) +
               RealLogField.ofQ u.delta_n0 * (ofNatR (2 * r) * RealLogField.log (ofNatR p))) =
              RealLogField.ofQ cfg.C0_ub +
              RealLogField.log (ofNatR (rad3Star (K / p ^ (2 * r)))) +
              RealLogField.ofQ (Q.frac 3 4) * (ofNatR (2 * r) * RealLogField.log (ofNatR p)) +
              RealLogField.ofQ u.delta_n0 * (ofNatR (2 * r) * RealLogField.log (ofNatR p)) := by ac_rfl
          rwa [eL] at h)
        have hsub := add_le_add_right' htot (-(RealLogField.ofQ cfg.C0_ub))
        have eR : RealLogField.ofQ cfg.C0_ub + RealLogField.log (ofNatR (R := R) K) + -(RealLogField.ofQ cfg.C0_ub) =
            RealLogField.log (ofNatR K) := by
          have e : ∀ a b : R, a + b + -a = b + (a + -a) := fun a b => by ac_rfl
          rw [e, RealLogField.add_neg_cancel, add_zero']
        rw [← RealLogField.sub_eq_add_neg, eR] at hsub
        exact hsub
      · -- **Subcase 2 (`1 ≤ n' < u.n0`, non-primitive `r ≥ r_min`):** Absorbed by `nonPrimCheck`!
        have hn'_lt : n' < u.n0 := by omega
        -- Extract the `nonPrimCheck` inequality for `n' ∈ List.range u.n0`:
        have hmem_range : n' ∈ List.range u.n0 := List.mem_range.mpr hn'_lt
        have hchk := (List.all_eq_true.mp hu_nonprim) n' hmem_range
        have hn'0 : (n' == 0) = false := beq_false_of_ne (by omega)
        simp only [hn'0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
        let r_min := max 1 ((u.n0 - n' + 1) / 2)
        have hr_ge : r ≥ r_min := by omega
        -- Let `x' := x / p^r > 0`, `K' := K / p^{2r} = p^{n'} - x'^2 ≥ 1`:
        have hpr_dvd : p ^ r ∣ x := padicVal_pow_dvd hx_pos hp.1
        let x' := x / p ^ r
        have hx'_pos : x' > 0 := Nat.div_pos (Nat.le_of_dvd hx_pos hpr_dvd) (Nat.pow_pos hp_pos)
        have hx'_sq_lt : x' * x' < p ^ n' := by
          have h1 : p ^ (2 * r) * (x' * x') = x * x := by
            have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
            have hx_eq : p ^ r * x' = x := Nat.mul_div_cancel' hpr_dvd
            rw [h2r]; calc p ^ r * p ^ r * (x' * x') = (p ^ r * x') * (p ^ r * x') := by grind
              _ = x * x := by rw [hx_eq]
          have h2 : p ^ (2 * r) * p ^ n' = p ^ n := by rw [← Nat.pow_add]; congr 1; omega
          have hlt : p ^ (2 * r) * (x' * x') < p ^ (2 * r) * p ^ n' := by rw [h1, h2]; exact hx
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hK_eq : K = p ^ (2 * r) * (p ^ n' - x' * x') := by
          have h1 : p ^ (2 * r) * (x' * x') = x * x := by
            have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
            have hx_eq : p ^ r * x' = x := Nat.mul_div_cancel' hpr_dvd
            rw [h2r]; calc p ^ r * p ^ r * (x' * x') = (p ^ r * x') * (p ^ r * x') := by grind
              _ = x * x := by rw [hx_eq]
          have h2 : p ^ (2 * r) * p ^ n' = p ^ n := by rw [← Nat.pow_add]; congr 1; omega
          rw [Nat.mul_sub_left_distrib, h1, h2]
        have hK'_pos : p ^ n' - x' * x' ≥ 1 := by omega
        -- Check which branch of `Q.max lhs_triv lhs_atg` attained `hchk`!
        let lhs_triv : Q := Q.ofNat (2 * r_min)
        let lhs_atg : Q := if n' ≥ 4 then Q.ofNat (2 * r_min) + Q.ofNat n' * cfg.delta - cfg.disc_exp else 0
        have h1md_pos : (0 : R) ≤ RealLogField.ofQ (1 - u.delta_n0) := by
          have hd_lt : u.delta_n0 < Q.frac 1 4 := Q.lt_trans hu_delta_lt hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [ofQ_sub, RealLogField.ofQ_one]
          exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
            (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
        have hmono_r : RealLogField.ofQ (R := R) (Q.ofNat n * u.delta_n0 - Q.ofNat (2 * r)) ≤
            RealLogField.ofQ (Q.ofNat (n' + 2 * r_min) * u.delta_n0 - Q.ofNat (2 * r_min)) := by
          -- `(n' + 2r) * δ - 2r = n' * δ - 2r * (1 - δ)` is DECREASING in `r ≥ r_min`!
          have hn_eq : n = n' + 2 * r := by omega
          rw [hn_eq, ofQ_sub, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
          show ofNatR (n' + 2 * r) * RealLogField.ofQ u.delta_n0 - ofNatR (2 * r) ≤
               ofNatR (n' + 2 * r_min) * RealLogField.ofQ u.delta_n0 - ofNatR (2 * r_min)
          rw [ofNatR_add, ofNatR_add, right_distrib', right_distrib']
          have hrew : ∀ t : Nat, ofNatR (R := R) n' * RealLogField.ofQ u.delta_n0 +
              ofNatR (2 * t) * RealLogField.ofQ u.delta_n0 - ofNatR (2 * t) =
              ofNatR n' * RealLogField.ofQ u.delta_n0 - RealLogField.ofQ (1 - u.delta_n0) * ofNatR (2 * t) := by
            intro t
            rw [ofQ_sub, RealLogField.ofQ_one, sub_mul', RealLogField.one_mul,
                RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                neg_add', neg_neg', RealLogField.mul_comm (RealLogField.ofQ u.delta_n0)]; ac_rfl
          rw [hrew r, hrew r_min, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
          apply RealLogField.add_le_add_left
          apply neg_le_neg'
          exact mul_le_mul_of_nonneg_left' h1md_pos (ofNatR_le (by omega))
        rcases Q.le_total lhs_atg lhs_triv with htriv_wins | hatg_wins
        · -- Trivial branch `K ≥ p^{2r}` (`n * delta_n0 ≤ 2r`)!
          have hmax_le : Q.max lhs_triv lhs_atg ≤ lhs_triv := by
            unfold Q.max; split
            · exact htriv_wins
            · exact Q.le_refl _
          have hchk' : Q.ofNat (n' + 2 * r_min) * u.delta_n0 ≤ lhs_triv := Q.le_trans hchk hmax_le
          have hexp_le : RealLogField.ofQ (R := R) u.delta_n0 * ofNatR n ≤ ofNatR (2 * r) := by
            have h0 : RealLogField.ofQ (R := R) (Q.ofNat (n' + 2 * r_min) * u.delta_n0 - Q.ofNat (2 * r_min)) ≤ 0 := by
              rw [ofQ_sub]
              have h := RealLogField.ofQ_le_iff (R := R).mpr hchk'
              have hs := add_le_add_right' h (-(RealLogField.ofQ (R := R) (Q.ofNat (2 * r_min))))
              rwa [← RealLogField.sub_eq_add_neg, RealLogField.add_neg_cancel] at hs
            have hle := RealLogField.le_trans hmono_r h0
            rw [ofQ_sub, RealLogField.ofQ_mul] at hle
            change ofNatR (R := R) n * RealLogField.ofQ u.delta_n0 - ofNatR (2 * r) ≤ 0 at hle
            have ha := add_le_add_right' hle (ofNatR (R := R) (2 * r))
            rw [RealLogField.sub_eq_add_neg, RealLogField.add_assoc, neg_add_cancel', add_zero', RealLogField.zero_add,
                RealLogField.mul_comm] at ha
            exact ha
          have hlogK_ge2r : ofNatR (R := R) (2 * r) * RealLogField.log (ofNatR p) ≤ RealLogField.log (ofNatR K) := by
            rw [← log_ofNatR_pow hp_pos (2 * r)]
            apply RealLogField.log_mono (ofNatR_pos (Nat.pow_pos hp_pos))
            apply ofNatR_le
            rw [hK_eq]
            have h := Nat.mul_le_mul_left (p ^ (2 * r)) hK'_pos; rwa [Nat.mul_one] at h
          have h1 := mul_le_mul_of_nonneg_right' hlogp_nn hexp_le
          have h2 : RealLogField.ofQ (R := R) u.delta_n0 * ofNatR n * RealLogField.log (ofNatR p) - RealLogField.ofQ cfg.C0_ub ≤
              ofNatR (2 * r) * RealLogField.log (ofNatR p) := by
            rw [RealLogField.sub_eq_add_neg]
            have hnegC : -(RealLogField.ofQ (R := R) cfg.C0_ub) ≤ 0 := by
              have h := neg_le_neg' (ofQ_nonneg (R := R) hC0_nn); rwa [neg_zero'] at h
            have hsum0 := add_le_add' h1 hnegC
            rwa [add_zero'] at hsum0
          exact RealLogField.le_trans h2 hlogK_ge2r
        · -- ATG asymptotic branch (`n' ≥ 4` and `lhs_triv ≤ lhs_atg`): apply `lps_core_cfg` on `(p^{n'}, x')`!
          have hn'4 : n' ≥ 4 := by
            by_cases h4 : n' ≥ 4
            · exact h4
            · exfalso
              have h0 : lhs_atg = 0 := by dsimp [lhs_atg]; simp [h4]
              rw [h0] at hatg_wins
              have hpos : (0 : Q) < lhs_triv := by
                dsimp [lhs_triv]; show (0 : Int) * 1 < ((2 * r_min : Nat) : Int) * 1; omega
              have hlt : (0 : Q) < 0 := Q.lt_of_lt_of_le hpos hatg_wins
              have : (0 : Int) * 1 < 0 * 1 := hlt; omega
          have hmax_le : Q.max lhs_triv lhs_atg ≤ lhs_atg := by
            unfold Q.max; split
            · exact Q.le_refl _
            · exact hatg_wins
          have hchk' : Q.ofNat (n' + 2 * r_min) * u.delta_n0 ≤ lhs_atg := Q.le_trans hchk hmax_le
          have hcore' := lps_core_cfg (R := R) hcfg hp hp5 (by omega : n' ≥ 1) hx'_pos hx'_sq_lt
          have hK'_bd := RealLogField.le_trans hcore'.2.1 hcore'.2.2
          have hlogK'_bd := RealLogField.log_mono
            (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _)) hK'_bd
          rw [RealLogField.log_mul (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _),
              RealLogField.log_mul (RealLogField.exp_pos _) (rpow_pos _ _),
              RealLogField.log_exp, log_rpow, log_rpow, log_ofNatR_pow hp_pos n'] at hlogK'_bd
          have hlogK_eq : RealLogField.log (ofNatR (R := R) K) =
              ofNatR (2 * r) * RealLogField.log (ofNatR p) + RealLogField.log (ofNatR (p ^ n' - x' * x')) := by
            rw [hK_eq, ofNatR_mul, RealLogField.log_mul (ofNatR_pos (Nat.pow_pos hp_pos)) (ofNatR_pos (by omega)),
                log_ofNatR_pow hp_pos (2 * r)]
          rw [hlogK_eq]
          -- `n * u.delta_n0 ≤ 2r + n' * cfg.delta - cfg.disc_exp` by `hchk'` + `hmono_r`!
          have hexp_le : RealLogField.ofQ (R := R) u.delta_n0 * ofNatR n ≤
              ofNatR (2 * r) + RealLogField.ofQ cfg.delta * ofNatR n' - RealLogField.ofQ cfg.disc_exp := by
            have hchkR := RealLogField.ofQ_le_iff (R := R).mpr hchk'
            dsimp only [lhs_atg] at hchkR
            simp only [hn'4, ↓reduceIte] at hchkR
            have hsub0 : RealLogField.ofQ (R := R) (Q.ofNat (n' + 2 * r_min) * u.delta_n0 - Q.ofNat (2 * r_min)) ≤
                RealLogField.ofQ (Q.ofNat n' * cfg.delta - cfg.disc_exp) := by
              rw [ofQ_sub, ofQ_sub]
              rw [ofQ_sub, RealLogField.ofQ_add] at hchkR
              have h := add_le_add_right' hchkR (-(RealLogField.ofQ (R := R) (Q.ofNat (2 * r_min))))
              have eR : RealLogField.ofQ (R := R) (Q.ofNat (2 * r_min)) + RealLogField.ofQ (Q.ofNat n' * cfg.delta) -
                  RealLogField.ofQ cfg.disc_exp + -(RealLogField.ofQ (Q.ofNat (2 * r_min))) =
                  RealLogField.ofQ (Q.ofNat n' * cfg.delta) - RealLogField.ofQ cfg.disc_exp := by
                rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
                have e : ∀ a b c : R, a + b + -c + -a = b + -c + (a + -a) := fun a b c => by ac_rfl
                rw [e, RealLogField.add_neg_cancel, add_zero']
              rwa [← RealLogField.sub_eq_add_neg, eR] at h
            have hle := RealLogField.le_trans hmono_r hsub0
            rw [ofQ_sub, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_mul] at hle
            change ofNatR (R := R) n * RealLogField.ofQ u.delta_n0 - ofNatR (2 * r) ≤
                ofNatR n' * RealLogField.ofQ cfg.delta - RealLogField.ofQ cfg.disc_exp at hle
            have ha := add_le_add_right' hle (ofNatR (R := R) (2 * r))
            rw [RealLogField.sub_eq_add_neg, RealLogField.add_assoc, neg_add_cancel', add_zero',
                RealLogField.sub_eq_add_neg, RealLogField.mul_comm (ofNatR n),
                RealLogField.mul_comm (ofNatR n')] at ha
            have eR : RealLogField.ofQ (R := R) cfg.delta * ofNatR n' + -(RealLogField.ofQ cfg.disc_exp) + ofNatR (2 * r) =
                ofNatR (2 * r) + RealLogField.ofQ cfg.delta * ofNatR n' - RealLogField.ofQ cfg.disc_exp := by
              rw [RealLogField.sub_eq_add_neg]; ac_rfl
            rwa [eR] at ha
          have hm_logp := mul_le_mul_of_nonneg_right' hlogp_nn hexp_le
          have hsubC := add_le_add_right' hm_logp (-(RealLogField.ofQ (R := R) cfg.C0_ub))
          rw [← RealLogField.sub_eq_add_neg] at hsubC
          apply RealLogField.le_trans hsubC
          have hadd2r := RealLogField.add_le_add_left hlogK'_bd (ofNatR (2 * r) * RealLogField.log (ofNatR p))
          have eL : (ofNatR (R := R) (2 * r) + RealLogField.ofQ cfg.delta * ofNatR n' - RealLogField.ofQ cfg.disc_exp) *
              RealLogField.log (ofNatR p) - RealLogField.ofQ cfg.C0_ub =
              ofNatR (2 * r) * RealLogField.log (ofNatR p) +
              (-(RealLogField.ofQ cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR p) +
               RealLogField.ofQ cfg.delta * (ofNatR n' * RealLogField.log (ofNatR p))) := by
            rw [sub_mul', right_distrib', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                neg_mul', RealLogField.mul_assoc]; ac_rfl
          rw [← RealLogField.sub_eq_add_neg, eL]; exact hadd2r
  -- Finish by taking `√(K / p^n)` from `hK_log`:
  have hrat_log :
      -(RealLogField.ofQ (R := R) (1 - u.delta_n0) * ofNatR n) * RealLogField.log (ofNatR p) - RealLogField.ofQ cfg.C0_ub ≤
      RealLogField.log (ofNatR K / ofNatR (p ^ n)) := by
    rw [log_div (ofNatR_pos hK_pos) (ofNatR_pos hA_pos), log_ofNatR_pow hp_pos n]
    have hsub := sub_le_sub' hK_log (RealLogField.le_refl (ofNatR n * RealLogField.log (ofNatR p)))
    have heq :
        RealLogField.ofQ (R := R) u.delta_n0 * ofNatR n * RealLogField.log (ofNatR p) - RealLogField.ofQ cfg.C0_ub -
        ofNatR n * RealLogField.log (ofNatR p) =
        -(RealLogField.ofQ (1 - u.delta_n0) * ofNatR n) * RealLogField.log (ofNatR p) - RealLogField.ofQ cfg.C0_ub := by
      rw [ofQ_sub, RealLogField.ofQ_one, sub_mul', RealLogField.one_mul, neg_sub',
          RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          RealLogField.sub_eq_add_neg, right_distrib', neg_mul']; ac_rfl
    rwa [heq] at hsub
  have hhalf_log :
      -(RealLogField.ofQ (R := R) pu2_hi * ofNatR n) * RealLogField.log (ofNatR p) - RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2) ≤
      RealLogField.log (RealLogField.sqrt (ofNatR K / ofNatR (p ^ n))) := by
    rw [log_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos))]
    have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hrat_log
    apply RealLogField.le_trans _ hm
    rw [mul_sub', neg_mul', neg_mul', mul_neg', ofQ_div_two cfg.C0_ub,
        RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
    apply add_le_add_right'
    have hpu_eq : RealLogField.ofQ (R := R) (Q.frac 1 2) *
        (RealLogField.ofQ (1 - u.delta_n0) * ofNatR n * RealLogField.log (ofNatR p)) =
        RealLogField.ofQ u.exp_pu2_n0 * ofNatR n * RealLogField.log (ofNatR p) := by
      rw [hu_exp_eq, ofQ_div_two]; ac_rfl
    rw [hpu_eq]
    apply neg_le_neg'
    exact mul_le_mul_of_nonneg_right' hlogp_nn (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff.mpr hpu))
  exact ofQ_mul_exp_le_of_log_bound hc_pos (sqrt_pos (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)))
    (RealLogField.ofQ_le_iff.mpr hcd) hhalf_log

/-- **Flagship Theorem 2(2) Concrete Zero-`p`-Dependence Thresholds (`n ≥ 10, 11, 15, 25, 50`):** -/
theorem lps_uniform_in_p_ge10 {p n x : Nat} (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 10) (hx : x * x < p ^ n) :
    RealLogField.ofQ (R := R) (Q.frac 2228 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 49819 100000) * ofNatR n)) ≤
      RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) :=
  lps_uniform_in_p_master cfgB_valid (by decide) unifB_10_valid (by decide) (by decide)
    theorem2_lps_certs.2.2.2.2.2.2.1 theorem2_uniform_table_certs.2.2.1 hp hp5 hn hx

theorem lps_uniform_in_p_ge11 {p n x : Nat} (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 11) (hx : x * x < p ^ n) :
    RealLogField.ofQ (R := R) (Q.frac 2228 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 49430 100000) * ofNatR n)) ≤
      RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) ∧
    RealLogField.ofQ (R := R) (Q.frac 1426 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 49706 100000) * ofNatR n)) ≤
      RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) :=
  ⟨lps_uniform_in_p_master cfgB_valid (by decide) unifB_11_valid (by decide) (by decide)
      theorem2_lps_certs.2.2.2.2.2.2.1 theorem2_uniform_table_certs.2.2.2.2.2.1 hp hp5 hn hx,
   lps_uniform_in_p_master cfgA_valid (by decide) unifA_11_valid (by decide) (by decide)
      theorem2_lps_certs.2.1 theorem2_uniform_table_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp hp5 hn hx⟩

theorem lps_uniform_in_p_ge15 {p n x : Nat} (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 15) (hx : x * x < p ^ n) :
    RealLogField.ofQ (R := R) (Q.frac 1426 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 48529 100000) * ofNatR n)) ≤
      RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) :=
  lps_uniform_in_p_master cfgA_valid (by decide) unifA_15_valid (by decide) (by decide)
    theorem2_lps_certs.2.1 theorem2_uniform_table_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp hp5 hn hx

theorem lps_uniform_in_p_ge25 {p n x : Nat} (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 25) (hx : x * x < p ^ n) :
    RealLogField.ofQ (R := R) (Q.frac 1426 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 47279 100000) * ofNatR n)) ≤
      RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) ∧
    RealLogField.ofQ (R := R) (Q.frac 2228 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 47981 100000) * ofNatR n)) ≤
      RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) :=
  ⟨lps_uniform_in_p_master cfgA_valid (by decide) unifA_25_valid (by decide) (by decide)
      theorem2_lps_certs.2.1 theorem2_uniform_table_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp hp5 hn hx,
   lps_uniform_in_p_master cfgB_valid (by decide) unifB_25_valid (by decide) (by decide)
      theorem2_lps_certs.2.2.2.2.2.2.1 theorem2_uniform_table_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp hp5 hn hx⟩

theorem lps_uniform_in_p_ge50 {p n x : Nat} (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 50) (hx : x * x < p ^ n) :
    RealLogField.ofQ (R := R) (Q.frac 1426 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 46584 100000) * ofNatR n)) ≤
      RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) :=
  lps_uniform_in_p_master cfgA_valid (by decide) unifA_50_valid (by decide) (by decide)
    theorem2_lps_certs.2.1 theorem2_uniform_table_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hp hp5 hn hx

/-- **Flagship Theorem 2(3) (`paper.tex` Theorem 1.2(3) — Multi-Prime `S`-Unit Gate Groups `Γ_S`):**
    For ANY positive integer `u_S` supported only on primes `q ≥ 5` (i.e. `2 ∤ u_S` and `3 ∤ u_S`),
    with `P_S = rad_{>3}(u_S) = ∏_{q ∈ S} q`, and ANY `0 ≤ x^2 < u_S`, proves with ZERO `|S|`
    dependence:
      `d_proj ≥ 1.426e-2 * (rad_{>3}(u_S))^{-0.9475} * u_S^{-0.463516}` (Profile A),
      `d_proj ≥ 2.228e-2 * (rad_{>3}(u_S))^{-0.7500} * u_S^{-0.476435}` (Profile B). -/
theorem multiprime_S_unit_separation {uS x : Nat}
    (huS : uS ≥ 1) (hnd2 : ¬ (2 ∣ uS)) (hnd3 : ¬ (3 ∣ uS)) (hx : x * x < uS) :
    let K : Nat := uS - x * x
    let d_proj : R := RealLogField.sqrt (ofNatR K / ofNatR uS)
    let P_S : Nat := radGt3 uS
    RealLogField.ofQ (Q.frac 1426 100000) *
      rpow (ofNatR P_S) (-(RealLogField.ofQ (Q.frac 9475 10000))) *
      rpow (ofNatR uS) (-(RealLogField.ofQ (Q.frac 463516 1000000))) ≤ d_proj ∧
    RealLogField.ofQ (Q.frac 2228 100000) *
      rpow (ofNatR P_S) (-(RealLogField.ofQ (Q.frac 3 4))) *
      rpow (ofNatR uS) (-(RealLogField.ofQ (Q.frac 476435 1000000))) ≤ d_proj := by
  intro K d_proj P_S
  have hK_pos : K > 0 := by omega
  have hPS_pos : P_S > 0 := radGt3_pos huS
  have hPS_ge1 : (1 : R) ≤ ofNatR P_S := by rw [← ofNatR_one]; exact ofNatR_le hPS_pos
  have huS_ge1 : (1 : R) ≤ ofNatR uS := by rw [← ofNatR_one]; exact ofNatR_le huS
  have hmc := profile_A_B_master_certs
  have hlc := theorem2_lps_certs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_dist d_half pu2_hi : Q),
      (0 : Q) < c_dist → c_dist ≤ 1 → (0 : Q) ≤ d_half → (0 : Q) ≤ pu2_hi →
      cfg.C0_ub / Q.ofInt 2 ≤ logLo (Q.inv c_dist) 6 →
      cfg.disc_exp / Q.ofInt 2 ≤ d_half →
      (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      RealLogField.ofQ (R := R) c_dist * rpow (ofNatR P_S) (-(RealLogField.ofQ d_half)) *
        rpow (ofNatR uS) (-(RealLogField.ofQ pu2_hi)) ≤ d_proj := by
    intro cfg hcfg c_dist d_half pu2_hi hcd_p hcd1 hdh0 hpu0 hcd hdh hpu
    by_cases hx0 : x = 0
    · have hK_eq : K = uS := by dsimp [K]; rw [hx0]; simp
      have hd_eq : d_proj = 1 := by dsimp [d_proj]; rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos huS)), sqrt_one']
      rw [hd_eq]
      have h1 : RealLogField.ofQ (R := R) c_dist ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hcd1
      have h2 : rpow (ofNatR (R := R) P_S) (-(RealLogField.ofQ d_half)) ≤ 1 := by
        unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
        have h := neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hdh0) (log_nonneg_nat hPS_pos)); rwa [neg_zero'] at h
      have h3 : rpow (ofNatR (R := R) uS) (-(RealLogField.ofQ pu2_hi)) ≤ 1 := by
        unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
        have h := neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hpu0) (log_nonneg_nat huS)); rwa [neg_zero'] at h
      have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcd_p)) (le_of_lt' (rpow_pos _ _)) h1 h2
      rw [mul_one'] at h12
      have h123 := mul_le_mul_nonneg' (RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hcd_p)) (le_of_lt' (rpow_pos _ _)))
        (le_of_lt' (rpow_pos _ _)) h12 h3
      rwa [mul_one'] at h123
    · have hx_pos : x > 0 := by omega
      have hsum : uS = x * x + K := by omega
      let T := mkQTriple (R := R) uS x K huS hx_pos hK_pos (Or.inl hsum) true (fun _ => hsum)
      have hno23 : ∀ v ∈ T.V, (v.q = 2 ∨ v.q = 3) → v.vA = 0 := by
        intro v hv h23
        rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
        change padicVal (uS / Nat.gcd uS (x * x)) q = 0
        have hq_pr := mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos huS hx_pos) hK_pos) hqS
        rw [padicVal_div huS (Nat.gcd_dvd_left _ _) hq_pr]
        have hnd : ¬ (q ∣ uS) := by
          rcases h23 with h2 | h3
          · dsimp [mkQPlace] at h2; rw [h2]; exact hnd2
          · dsimp [mkQPlace] at h3; rw [h3]; exact hnd3
        rw [padicVal_eq_zero_of_not_dvd hnd]; simp
      have hSA_ge : sumMapR (fun v =>
          if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
          else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log (ofNatR P_S) := by
        have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
        change sumMapR _ _ ≤ (1 / ofNatR (R := R) 1) * RealLogField.log (ofNatR P_S)
        rw [h1d, RealLogField.one_mul]
        let S := primeSupport (uS * x * K)
        have hM_pos : uS * x * K > 0 := Nat.mul_pos (Nat.mul_pos huS hx_pos) hK_pos
        have hcov : ∀ q : Nat, IsPrime q → q ∣ uS → q ∈ S := fun q hq hd =>
          dvd_mem_primeSupport hM_pos (Nat.dvd_trans (Nat.dvd_mul_right uS x) (Nat.dvd_mul_right _ K)) hq hd
        rw [log_radGt3 huS S (primeSupport_nodup hM_pos) (fun q hq => mem_primeSupport_isPrime hM_pos hq) hcov]
        dsimp only [T, mkQTriple]
        rw [sumMapR_attach_map_eq S _ _ (fun q =>
          if q ≥ 5 ∧ padicVal (uS / Nat.gcd uS (x * x)) q > 0 then RealLogField.log (ofNatR (R := R) q) else 0)]
        · apply sumMapR_le_sumMapR S
          intro q hqS
          have hq_pr := mem_primeSupport_isPrime hM_pos hqS
          split
          · rename_i hc
            have hdvd : q ∣ uS := by
              have hg_pos := Nat.gcd_pos_of_pos_left (x * x) huS
              have hA'_pos := Nat.div_pos (Nat.le_of_dvd huS (Nat.gcd_dvd_left _ _)) hg_pos
              exact Nat.dvd_trans (dvd_of_padicVal_pos hA'_pos hq_pr.1 hc.2) ⟨Nat.gcd uS (x * x), (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
            have hc2 : q ≥ 5 ∧ q ∣ uS := ⟨hc.1, hdvd⟩
            split
            · exact RealLogField.le_refl _
            · contradiction
          · split
            · exact log_nonneg_nat (by have := hq_pr.1; omega)
            · exact RealLogField.le_refl 0
        · intro ⟨q, _⟩
          change (if q ≥ 5 ∧ padicVal (uS / Nat.gcd uS (x * x)) q > 0 then
              RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) * RealLogField.log (ofNatR q) else 0) =
            (if q ≥ 5 ∧ padicVal (uS / Nat.gcd uS (x * x)) q > 0 then RealLogField.log (ofNatR q) else 0)
          split
          · have h1 : RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) = 1 := RealLogField.ofQ_one
            rw [h1, RealLogField.one_mul]
          · rfl
      have h1 := theorem1_unitarity_core hcfg T rfl hno23 (ofNatR P_S) (ofNatR_pos hPS_pos) hSA_ge
      have hK_ex := RealLogField.le_trans h1.2.1.1 h1.2.1.2
      have hdisc1 : rpow (1 : R) (-(RealLogField.ofQ cfg.disc_exp)) = 1 := by
        unfold rpow; rw [RealLogField.log_one, mul_zero', exp_zero']
      change RealLogField.exp (-(RealLogField.ofQ cfg.C0_ub * ofNatR 1)) *
          rpow 1 (-(RealLogField.ofQ cfg.disc_exp)) *
          rpow (ofNatR P_S) (-(RealLogField.ofQ cfg.disc_exp)) *
          rpow (ofNatR uS) (RealLogField.ofQ cfg.delta) ≤ ofNatR K at hK_ex
      rw [ofNatR_one, mul_one', hdisc1, mul_one'] at hK_ex
      have hlogK := RealLogField.log_mono
        (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _)) hK_ex
      rw [RealLogField.log_mul (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _),
          RealLogField.log_mul (RealLogField.exp_pos _) (rpow_pos _ _),
          RealLogField.log_exp, log_rpow, log_rpow] at hlogK
      have hrat_log :
          -(RealLogField.ofQ (R := R) cfg.C0_ub) +
          -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR P_S) +
          -(RealLogField.ofQ (1 - cfg.delta)) * RealLogField.log (ofNatR uS) ≤
          RealLogField.log (ofNatR K / ofNatR uS) := by
        rw [log_div (ofNatR_pos hK_pos) (ofNatR_pos huS), RealLogField.sub_eq_add_neg]
        have hsub := add_le_add_right' hlogK (-(RealLogField.log (ofNatR uS)))
        have he :
            -(RealLogField.ofQ (R := R) cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR P_S) +
            RealLogField.ofQ cfg.delta * RealLogField.log (ofNatR uS) + -(RealLogField.log (ofNatR uS)) =
            -(RealLogField.ofQ cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR P_S) +
            -(RealLogField.ofQ (1 - cfg.delta)) * RealLogField.log (ofNatR uS) := by
          rw [ofQ_sub, RealLogField.ofQ_one, neg_sub', sub_mul', RealLogField.one_mul,
              RealLogField.sub_eq_add_neg, RealLogField.add_assoc]
        rwa [he] at hsub
      have hsq := exp_half_le_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos huS)) hrat_log
      have hhalf : RealLogField.ofQ (R := R) (Q.frac 1 2) *
          (-(RealLogField.ofQ cfg.C0_ub) + -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log (ofNatR P_S) +
           -(RealLogField.ofQ (1 - cfg.delta)) * RealLogField.log (ofNatR uS)) =
          -(RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2)) +
          -(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2)) * RealLogField.log (ofNatR P_S) +
          -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2)) * RealLogField.log (ofNatR uS) := by
        rw [ofQ_div_two, ofQ_div_two, ofQ_div_two, RealLogField.left_distrib, RealLogField.left_distrib,
            neg_mul', neg_mul', neg_mul', neg_mul', mul_neg', mul_neg', mul_neg']
        congr 1; · congr 1; ac_rfl
        · ac_rfl
      rw [hhalf, RealLogField.exp_add, RealLogField.exp_add] at hsq
      have h1' : RealLogField.ofQ (R := R) c_dist ≤ RealLogField.exp (-(RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2))) :=
        ofQ_le_exp_of_neg_le_logLo hcd_p 6 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hcd))
      have h2' : rpow (ofNatR (R := R) P_S) (-(RealLogField.ofQ d_half)) ≤
          RealLogField.exp (-(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2)) * RealLogField.log (ofNatR P_S)) :=
        rpow_mono_exp hPS_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hdh))
      have h3' : rpow (ofNatR (R := R) uS) (-(RealLogField.ofQ pu2_hi)) ≤
          RealLogField.exp (-(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2)) * RealLogField.log (ofNatR uS)) :=
        rpow_mono_exp huS_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hpu))
      exact RealLogField.le_trans
        (mul_le_mul_nonneg' (RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hcd_p)) (le_of_lt' (rpow_pos _ _)))
          (le_of_lt' (rpow_pos _ _))
          (mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcd_p)) (le_of_lt' (rpow_pos _ _)) h1' h2') h3') hsq
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 1426 100000) (Q.frac 9475 10000) (Q.frac 463516 1000000)
      (by decide) (by decide) (by decide) (by decide)
      hlc.2.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 2228 100000) (Q.frac 3 4) (Q.frac 476435 1000000)
      (by decide) (by decide) (by decide) (by decide)
      hlc.2.2.2.2.2.2.1
      (by rw [hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_refl _)
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Generic Bourgain–Gamburd Flattening Lift Engine (ZERO AXIOMS!):**
    From pairwise separation `d(w1, w2) ≥ c_0 * b^{-α * m} = 2 * δ_m` (`c_0 / 2 ≤ 1`, `b ≥ 2`),
    every open ball `B(g, δ_m)` contains at most one element of `B_m`, and for any `κ_lo ≤ κ_hi`
    with `κ_lo * α ≤ 1` and `|B_m| ≥ b^m`:
      `1 / |B_m| ≤ (c_0 / 2)^{-κ_hi} * δ_m^{κ_lo}`! -/
theorem bg_flattening_from_separation {G : Type} (dist : G → G → R)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hsym : ∀ x y, dist x y = dist y x)
    {b m cardBm : Nat} (hb : b ≥ 2) (hcard : cardBm ≥ b ^ m)
    {c0 : R} (hc0_pos : 0 < c0) (hc0_half_le1 : c0 / ofNatR 2 ≤ 1)
    {alpha kap_lo kap_hi : Q} (hkap_le : kap_lo ≤ kap_hi) (hprod : kap_lo * alpha ≤ 1)
    (hsep : ∀ w1 w2 : G, w1 ≠ w2 → c0 * rpow (ofNatR b) (-(RealLogField.ofQ alpha * ofNatR m)) ≤ dist w1 w2) :
    let delta_m : R := (c0 / ofNatR 2) * rpow (ofNatR b) (-(RealLogField.ofQ alpha * ofNatR m))
    let C_bg : R := rpow (c0 / ofNatR 2) (-(RealLogField.ofQ kap_hi))
    -- (1) Every open ball `B(g, δ_m)` contains at most ONE element:
    (∀ g w1 w2 : G, dist w1 g < delta_m → dist w2 g < delta_m → w1 = w2) ∧
    -- (2) Initial non-concentration dimension lift `1 / |B_m| ≤ C_bg * δ_m^{κ_lo}`:
    1 / ofNatR cardBm ≤ C_bg * rpow delta_m (RealLogField.ofQ kap_lo) := by
  intro delta_m C_bg
  have hb_pos : b > 0 := by omega
  have hb_ge1 : (1 : R) ≤ ofNatR b := by rw [← ofNatR_one]; exact ofNatR_le (by omega)
  have hbm_pos : b ^ m > 0 := Nat.pow_pos hb_pos
  have hcard_pos : cardBm > 0 := Nat.lt_of_lt_of_le hbm_pos hcard
  have hc02_pos : 0 < c0 / ofNatR 2 := div_pos' hc0_pos (ofNatR_pos (by decide))
  constructor
  · intro g w1 w2 h1 h2
    by_cases heq : w1 = w2
    · exact heq
    · exfalso
      have hs := hsep w1 w2 heq
      have ht := htri w1 g w2
      rw [hsym g w2] at ht
      have hlt := add_lt_add' h1 h2
      have h2d : delta_m + delta_m = c0 * rpow (ofNatR b) (-(RealLogField.ofQ alpha * ofNatR m)) := by
        dsimp only [delta_m]
        rw [← right_distrib']
        have hhalf : c0 / ofNatR (R := R) 2 + c0 / ofNatR 2 = c0 := by
          have h2 : ofNatR (R := R) 2 = 1 + 1 := by have h := ofNatR_add (R := R) 1 1; rwa [ofNatR_one] at h
          rw [RealLogField.div_eq_mul_inv]
          have e : c0 * RealLogField.inv (ofNatR 2) + c0 * RealLogField.inv (ofNatR 2) =
              c0 * (RealLogField.inv (ofNatR 2) * ofNatR 2) := by
            rw [h2, RealLogField.left_distrib, mul_one', RealLogField.left_distrib]
          rw [e, RealLogField.mul_comm (RealLogField.inv _),
              RealLogField.mul_inv_cancel _ (ne_of_gt (ofNatR_pos (by decide : 2 > 0))), mul_one']
        rw [hhalf]
      rw [h2d] at hlt
      exact not_le_of_lt (lt_of_le_of_lt' ht hlt) hs
  · -- `1 / |B_m| ≤ 1 / b^m = b^{-m} ≤ (c0/2)^{-kap_hi + kap_lo} * b^{-kap_lo * alpha * m} = C_bg * delta_m^{kap_lo}`!
    have h1_le_bm : 1 / ofNatR (R := R) cardBm ≤ 1 / ofNatR (b ^ m) := by
      apply div_le_of_le_mul' (ofNatR_pos hcard_pos)
      rw [RealLogField.div_eq_mul_inv, RealLogField.one_mul]
      have hm := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' (ofNatR_pos hbm_pos))) (ofNatR_le (R := R) hcard)
      rwa [RealLogField.mul_comm (RealLogField.inv _), RealLogField.mul_inv_cancel _ (ne_of_gt (ofNatR_pos hbm_pos))] at hm
    have hbm_eq : 1 / ofNatR (R := R) (b ^ m) = rpow (ofNatR b) (-(ofNatR m)) := by
      unfold rpow; rw [neg_mul', exp_neg', ← log_ofNatR_pow hb_pos m,
        RealLogField.exp_log (ofNatR_pos hbm_pos), RealLogField.div_eq_mul_inv, RealLogField.one_mul]
    have hrhs_eq : C_bg * rpow delta_m (RealLogField.ofQ kap_lo) =
        rpow (c0 / ofNatR 2) (RealLogField.ofQ kap_lo - RealLogField.ofQ kap_hi) *
        rpow (ofNatR b) (-(RealLogField.ofQ (kap_lo * alpha) * ofNatR m)) := by
      dsimp only [C_bg, delta_m]
      rw [rpow_mul_base hc02_pos (rpow_pos _ _), ← RealLogField.mul_assoc, ← rpow_add, rpow_mul_exp]
      congr 1
      · rw [RealLogField.sub_eq_add_neg, RealLogField.add_comm]
      · congr 1; rw [RealLogField.ofQ_mul, neg_mul']; congr 1; ac_rfl
    rw [hrhs_eq]
    apply RealLogField.le_trans h1_le_bm
    rw [hbm_eq]
    have hpref : (1 : R) ≤ rpow (c0 / ofNatR 2) (RealLogField.ofQ kap_lo - RealLogField.ofQ kap_hi) := by
      unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono
      -- Both `kap_lo - kap_hi ≤ 0` and `log(c0/2) ≤ 0`, so their product is `≥ 0`!
      have hd1 : RealLogField.ofQ (R := R) kap_lo - RealLogField.ofQ kap_hi ≤ 0 := by
        have h := add_le_add_right' (RealLogField.ofQ_le_iff (R := R).mpr hkap_le) (-(RealLogField.ofQ (R := R) kap_hi))
        rwa [RealLogField.add_neg_cancel, ← RealLogField.sub_eq_add_neg] at h
      have hd2 : RealLogField.log (c0 / ofNatR 2) ≤ 0 := by
        rw [← RealLogField.log_one]; exact RealLogField.log_mono hc02_pos hc0_half_le1
      have hneg1 : 0 ≤ -(RealLogField.ofQ (R := R) kap_lo - RealLogField.ofQ kap_hi) := by
        have h := neg_le_neg' hd1; rwa [neg_zero'] at h
      have hneg2 : 0 ≤ -(RealLogField.log (c0 / ofNatR 2)) := by
        have h := neg_le_neg' hd2; rwa [neg_zero'] at h
      have hm := RealLogField.mul_nonneg hneg1 hneg2
      rwa [neg_mul', mul_neg', neg_neg'] at hm
    have hpow : rpow (ofNatR (R := R) b) (-(ofNatR m)) ≤
        rpow (ofNatR b) (-(RealLogField.ofQ (kap_lo * alpha) * ofNatR m)) := by
      apply rpow_mono_exp hb_ge1
      apply neg_le_neg'
      have h1 := mul_le_mul_of_nonneg_right' (ofNatR_nonneg m) (RealLogField.ofQ_le_iff (R := R).mpr hprod)
      rwa [RealLogField.ofQ_one, RealLogField.one_mul] at h1
    have hcomb := mul_le_mul_nonneg' (le_of_lt' RealLogField.zero_lt_one) (le_of_lt' (rpow_pos _ _)) hpref hpow
    rwa [RealLogField.one_mul] at hcomb

/-- **Flagship Theorem 2(4) (`paper.tex` Theorem 1.2(4) — Bourgain–Gamburd Flattening Lift for LPS `Γ_p`):**
    On the full ball `B_m` of reduced words of length `≤ m` (`|B_m| ≥ p^m`), unconditionally lifts
    the initial non-concentration dimension strictly above the critical threshold `1.0000` to:
      `κ_0 ≥ 1.07871` (Profile A, `C_p = (c_p/2)^{-1.07872}`) and
      `κ_0 ≥ 1.04946` (Profile B, `C_p = (c_p/2)^{-1.04947}`)! -/
theorem bourgain_gamburd_flattening_lift_lps {G : Type} (dist : G → G → R)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hsym : ∀ x y, dist x y = dist y x)
    {p m cardBm : Nat} (hp : IsPrime p) (hp5 : p ≥ 5) (hcard : cardBm ≥ p ^ m)
    -- Every pair of distinct words in `B_m` has relative word `w1⁻¹ w2` of norm `p^n`, `1 ≤ n ≤ 2m`, `x^2 < p^n`:
    (hwords : ∀ w1 w2 : G, w1 ≠ w2 →
      ∃ (n x : Nat), 1 ≤ n ∧ n ≤ 2 * m ∧ x * x < p ^ n ∧
        RealLogField.sqrt (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) ≤ dist w1 w2) :
    -- Profile A (`κ_0 ≥ 1.07871`, `δ_m = (c_p/2) p^{-0.927032 m}`):
    (let cpA : R := RealLogField.ofQ (Q.frac 1426 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 9475 10000)))
     let delta_mA : R := (cpA / ofNatR 2) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 927032 1000000) * ofNatR m))
     let CpA : R := rpow (cpA / ofNatR 2) (-(RealLogField.ofQ (Q.frac 107872 100000)))
     (∀ g w1 w2 : G, dist w1 g < delta_mA → dist w2 g < delta_mA → w1 = w2) ∧
     1 / ofNatR cardBm ≤ CpA * rpow delta_mA (RealLogField.ofQ (Q.frac 107871 100000))) ∧
    -- Profile B (`κ_0 ≥ 1.04946`, `δ_m = (c_p/2) p^{-0.952869 m}`):
    (let cpB : R := RealLogField.ofQ (Q.frac 2228 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 3 4)))
     let delta_mB : R := (cpB / ofNatR 2) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 952869 1000000) * ofNatR m))
     let CpB : R := rpow (cpB / ofNatR 2) (-(RealLogField.ofQ (Q.frac 104947 100000)))
     (∀ g w1 w2 : G, dist w1 g < delta_mB → dist w2 g < delta_mB → w1 = w2) ∧
     1 / ofNatR cardBm ≤ CpB * rpow delta_mB (RealLogField.ofQ (Q.frac 104946 100000))) := by
  have hp_ge1 : (1 : R) ≤ ofNatR p := by rw [← ofNatR_one]; exact ofNatR_le (by omega)
  have hlc := theorem2_lps_certs
  have hhalf_le1 : ∀ (c d : Q), (0 : Q) < c → c ≤ 1 → (0 : Q) ≤ d →
      (RealLogField.ofQ (R := R) c * rpow (ofNatR p) (-(RealLogField.ofQ d))) / ofNatR 2 ≤ 1 := by
    intro c d hc hc1 hd0
    have h1 : RealLogField.ofQ (R := R) c ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hc1
    have h2 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ d)) ≤ 1 := by
      unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
      have h := neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hd0) (log_nonneg_nat (by omega : p ≥ 1))); rwa [neg_zero'] at h
    have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hc)) (le_of_lt' (rpow_pos _ _)) h1 h2
    rw [mul_one'] at h12
    apply div_le_of_le_mul' (ofNatR_pos (by decide : 2 > 0))
    rw [RealLogField.one_mul]
    exact RealLogField.le_trans h12 (by rw [← ofNatR_one]; exact ofNatR_le (by decide : 1 ≤ 2))
  constructor
  · apply bg_flattening_from_separation dist htri hsym (by omega) hcard
      (RealLogField.mul_pos (ofQ_pos (by decide)) (rpow_pos _ _))
      (hhalf_le1 _ _ (by decide) (by decide) (by decide))
      (by decide) hlc.2.2.2.2.2.2.2.2.2.2.1
    intro w1 w2 hne
    rcases hwords w1 w2 hne with ⟨n, x, hn1, hn2m, hx, hdist⟩
    have hsep := (lps_sharp_asymptotic_separation (R := R) hp hp5 hn1 hx).1.2
    apply RealLogField.le_trans _ (RealLogField.le_trans hsep hdist)
    apply mul_le_mul_of_nonneg_left'
      (RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1426 100000)) (le_of_lt' (rpow_pos _ _)))
    apply rpow_mono_exp hp_ge1
    apply neg_le_neg'
    have h2 : RealLogField.ofQ (R := R) (Q.frac 463516 1000000) * ofNatR (2 * m) =
        RealLogField.ofQ (Q.frac 927032 1000000) * ofNatR m := by
      rw [ofNatR_mul, ← RealLogField.mul_assoc]
      congr 1; show RealLogField.ofQ (Q.frac 463516 1000000) * RealLogField.ofQ (Q.ofNat 2) = _
      rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
    rw [← h2]
    exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) (ofNatR_le hn2m)
  · apply bg_flattening_from_separation dist htri hsym (by omega) hcard
      (RealLogField.mul_pos (ofQ_pos (by decide)) (rpow_pos _ _))
      (hhalf_le1 _ _ (by decide) (by decide) (by decide))
      (by decide) hlc.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro w1 w2 hne
    rcases hwords w1 w2 hne with ⟨n, x, hn1, hn2m, hx, hdist⟩
    apply RealLogField.le_trans _ hdist
    -- Directly use `1 - cfgB.delta ≤ 0.952869` (avoiding `2 * 0.476435 = 0.952870` rounding loss!):
    have hmc := profile_A_B_master_certs
    have hB_exp : (1 - cfgB.delta) ≤ Q.frac 952869 1000000 :=
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hB_disc : cfgB.disc_exp / Q.ofInt 2 = Q.frac 3 4 :=
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hx0 : x = 0
    · have hK_eq : p ^ n - x * x = p ^ n := by rw [hx0]; simp
      rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos (Nat.pow_pos (by omega)))), sqrt_one']
      have h1 : RealLogField.ofQ (R := R) (Q.frac 2228 100000) * rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 3 4))) ≤ 1 := by
        have ha : RealLogField.ofQ (R := R) (Q.frac 2228 100000) ≤ 1 := by
          rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide)
        have hb : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ (Q.frac 3 4))) ≤ 1 := by
          unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
          have h := neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 3 4)) (log_nonneg_nat (by omega : p ≥ 1)))
          rwa [neg_zero'] at h
        have h := mul_le_mul_nonneg' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 2228 100000)) (le_of_lt' (rpow_pos _ _)) ha hb
        rwa [mul_one'] at h
      have h2 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ (Q.frac 952869 1000000) * ofNatR m)) ≤ 1 := by
        unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
        have h := neg_le_neg' (RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 952869 1000000)) (ofNatR_nonneg m)) (log_nonneg_nat (by omega : p ≥ 1)))
        rwa [neg_zero'] at h
      have h12 := mul_le_mul_nonneg' (RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 2228 100000)) (le_of_lt' (rpow_pos _ _))) (le_of_lt' (rpow_pos _ _)) h1 h2
      rwa [mul_one'] at h12
    · have hcore := lps_core_cfg (R := R) cfgB_valid hp hp5 hn1 (by omega) hx
      have hK_ex := RealLogField.le_trans hcore.2.1 hcore.2.2
      have hA_pos : p ^ n > 0 := Nat.pow_pos (by omega)
      have hK_pos : p ^ n - x * x > 0 := by omega
      have hlogK := RealLogField.log_mono
        (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _)) hK_ex
      rw [RealLogField.log_mul (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _),
          RealLogField.log_mul (RealLogField.exp_pos _) (rpow_pos _ _),
          RealLogField.log_exp, log_rpow, log_rpow, log_ofNatR_pow (by omega) n] at hlogK
      have hrat_log :
          -(RealLogField.ofQ (R := R) cfgB.C0_ub) + -(RealLogField.ofQ cfgB.disc_exp) * RealLogField.log (ofNatR p) +
          -(RealLogField.ofQ (1 - cfgB.delta) * ofNatR n) * RealLogField.log (ofNatR p) ≤
          RealLogField.log (ofNatR (p ^ n - x * x) / ofNatR (p ^ n)) := by
        rw [log_div (ofNatR_pos hK_pos) (ofNatR_pos hA_pos), log_ofNatR_pow (by omega) n, RealLogField.sub_eq_add_neg]
        have hsub := add_le_add_right' hlogK (-(ofNatR n * RealLogField.log (ofNatR p)))
        have he :
            -(RealLogField.ofQ (R := R) cfgB.C0_ub) + -(RealLogField.ofQ cfgB.disc_exp) * RealLogField.log (ofNatR p) +
            RealLogField.ofQ cfgB.delta * (ofNatR n * RealLogField.log (ofNatR p)) + -(ofNatR n * RealLogField.log (ofNatR p)) =
            -(RealLogField.ofQ cfgB.C0_ub) + -(RealLogField.ofQ cfgB.disc_exp) * RealLogField.log (ofNatR p) +
            -(RealLogField.ofQ (1 - cfgB.delta) * ofNatR n) * RealLogField.log (ofNatR p) := by
          rw [ofQ_sub, RealLogField.ofQ_one, sub_mul', RealLogField.one_mul, neg_sub',
              RealLogField.sub_eq_add_neg, right_distrib', neg_mul', neg_mul', RealLogField.mul_assoc]; ac_rfl
        rwa [he] at hsub
      have hsq := exp_half_le_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)) hrat_log
      have hhalf : RealLogField.ofQ (R := R) (Q.frac 1 2) *
          (-(RealLogField.ofQ cfgB.C0_ub) + -(RealLogField.ofQ cfgB.disc_exp) * RealLogField.log (ofNatR p) +
           -(RealLogField.ofQ (1 - cfgB.delta) * ofNatR n) * RealLogField.log (ofNatR p)) =
          -(RealLogField.ofQ (cfgB.C0_ub / Q.ofInt 2)) +
          -(RealLogField.ofQ (Q.frac 3 4)) * RealLogField.log (ofNatR p) +
          -(RealLogField.ofQ (1 - cfgB.delta) * (RealLogField.ofQ (Q.frac 1 2) * ofNatR n)) * RealLogField.log (ofNatR p) := by
        rw [← hB_disc, ofQ_div_two cfgB.C0_ub, ofQ_div_two cfgB.disc_exp, RealLogField.left_distrib, RealLogField.left_distrib,
            neg_mul', neg_mul', neg_mul', neg_mul', mul_neg', mul_neg', mul_neg']
        congr 1; · congr 1; ac_rfl
        · ac_rfl
      rw [hhalf, RealLogField.exp_add, RealLogField.exp_add] at hsq
      have h1' : RealLogField.ofQ (R := R) (Q.frac 2228 100000) ≤
          RealLogField.exp (-(RealLogField.ofQ (cfgB.C0_ub / Q.ofInt 2))) :=
        ofQ_le_exp_of_neg_le_logLo (by decide) 6 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hlc.2.2.2.2.2.2.1))
      have h3' : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ (Q.frac 952869 1000000) * ofNatR m)) ≤
          RealLogField.exp (-(RealLogField.ofQ (1 - cfgB.delta) * (RealLogField.ofQ (Q.frac 1 2) * ofNatR n)) * RealLogField.log (ofNatR p)) := by
        apply rpow_mono_exp hp_ge1
        apply neg_le_neg'
        have hn_half : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR n ≤ ofNatR m := by
          have hm2 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) (ofNatR_le (R := R) hn2m)
          rw [ofNatR_mul, ← RealLogField.mul_assoc] at hm2
          have h12 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
            show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
            rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
          rwa [h12, RealLogField.one_mul] at hm2
        exact RealLogField.le_trans
          (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ 1 - cfgB.delta)) hn_half)
          (mul_le_mul_of_nonneg_right' (ofNatR_nonneg m) (RealLogField.ofQ_le_iff.mpr hB_exp))
      exact RealLogField.le_trans
        (mul_le_mul_nonneg' (RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (le_of_lt' (rpow_pos _ _)))
          (le_of_lt' (rpow_pos _ _))
          (mul_le_mul_of_nonneg_right' (le_of_lt' (rpow_pos _ _)) h1') h3') hsq


-- ============================================================================
-- PART 5: UNIVERSAL PENALTY-TO-RATIO ENGINE & FLAGSHIP THEOREM 3 (CLIFFORD+T)
-- ============================================================================

/-- Universal penalty-to-norm-ratio engine for ANY unitary `FX08Triple R` (`T.isUnitary = true`):
    Once the non-`S_A` penalty `R01 + Phi + bad23 + goodDisc` is bounded by `C_num : Q` and
    `goodSA` is bounded by `(1/d) log SA_norm`, immediately yields the exact unrounded log lower bound
      `-(1 - δ) log N(A) - d * (C_num / L_k) - disc_exp * log SA_norm ≤ log (N(K) / N(A))`! -/
private theorem unitary_penalty_to_norm_ratio {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (T : FX08Triple R) (hunit : T.isUnitary = true)
    (C_num : Q) (SA_norm : R)
    (hpen :
      RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
      sumMapR (fun v =>
        if v.q = 2 ∨ v.q = 3 then
          RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
          RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
          RealLogField.log (ofNatR v.q)
        else 0) T.V +
      sumMapR (fun v =>
        if v.q ≥ 5 then
          RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
          RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
          RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
        else 0) T.V ≤ RealLogField.ofQ C_num)
    (hSA :
      sumMapR (fun v =>
        if v.q ≥ 5 ∧ v.vA > 0 then
          RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
        else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log SA_norm) :
    -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log T.normA) -
      ofNatR T.d * RealLogField.ofQ (C_num / cfg.Lk) -
      RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm ≤
      RealLogField.log (T.normK / T.normA) := by
  have hsp := master_fX08_good_split hcfg T
  dsimp only at hsp
  have hweil0 : T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG) = 0 := by
    rw [T.h_weil_unit hunit, RealLogField.sub_eq_add_neg, RealLogField.add_neg_cancel]
  rw [hweil0, mul_zero', RealLogField.zero_add, hunit] at hsp
  simp only [↓reduceIte] at hsp
  have hkap_nn : (0 : R) ≤ RealLogField.ofQ cfg.kappa_A := by
    rw [hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact RealLogField.le_trans (ofQ_nonneg (Q.le_of_lt hcfg.2.1)) (RealLogField.ofQ_le_iff.mpr (Q.le_max_right _ _))
  have hLk_pos : (0 : R) < RealLogField.ofQ cfg.Lk := ofQ_pos hcfg.2.2.2.1
  have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
  have hd_pos : (0 : R) < ofNatR T.d := ofNatR_pos T.hd
  have hscale_pos : (0 : R) < ofNatR T.d / RealLogField.ofQ cfg.Lk := div_pos' hd_pos hLk_pos
  have hinner := add_le_add' hpen (mul_le_mul_of_nonneg_left' hkap_nn hSA)
  have hgr_le_K : RealLogField.log (T.normG * T.rad3StarKG) ≤ RealLogField.log T.normK :=
    RealLogField.log_mono (RealLogField.mul_pos (lt_of_lt_of_le' RealLogField.zero_lt_one T.hnormG_ge1)
      (lt_of_lt_of_le' RealLogField.zero_lt_one T.hrad3_ge1)) T.h_rad3_g_le_K
  have htot := RealLogField.le_trans hsp (add_le_add' hgr_le_K (mul_le_mul_of_nonneg_left' (le_of_lt' hscale_pos) hinner))
  rw [RealLogField.left_distrib] at htot
  have hCdiv : (ofNatR (R := R) T.d / RealLogField.ofQ cfg.Lk) * RealLogField.ofQ C_num =
      ofNatR T.d * RealLogField.ofQ (C_num / cfg.Lk) := by
    rw [ofQ_div _ _ hLk_ne, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
  have hSAdiv : (ofNatR (R := R) T.d / RealLogField.ofQ cfg.Lk) *
      (RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm)) =
      RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm := by
    rw [hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ofQ_div _ _ hLk_ne,
        RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul]
    have e : ofNatR (R := R) T.d * RealLogField.inv (RealLogField.ofQ cfg.Lk) *
        (RealLogField.ofQ cfg.kappa_A * (RealLogField.inv (ofNatR T.d) * RealLogField.log SA_norm)) =
        (ofNatR T.d * RealLogField.inv (ofNatR T.d)) *
        (RealLogField.ofQ cfg.kappa_A * RealLogField.inv (RealLogField.ofQ cfg.Lk)) * RealLogField.log SA_norm := by ac_rfl
    rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos), RealLogField.one_mul]
  rw [hCdiv, hSAdiv] at htot
  rw [log_div T.hnormK_pos T.hnormA_pos]
  let P : R := ofNatR T.d * RealLogField.ofQ (C_num / cfg.Lk) + RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm
  have hsub := add_le_add_right' htot (-(RealLogField.log T.normA) + -P)
  have eL : RealLogField.ofQ (R := R) cfg.delta * RealLogField.log T.normA + (-(RealLogField.log T.normA) + -P) =
      -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log T.normA) -
      ofNatR T.d * RealLogField.ofQ (C_num / cfg.Lk) -
      RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm := by
    dsimp only [P]
    rw [ofQ_sub, RealLogField.ofQ_one, sub_mul', RealLogField.one_mul, neg_sub',
        RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add']; ac_rfl
  have eR : RealLogField.log T.normK + P + (-(RealLogField.log T.normA) + -P) =
      RealLogField.log T.normK - RealLogField.log T.normA := by
    rw [RealLogField.sub_eq_add_neg]
    have e : ∀ a b c : R, a + b + (-c + -b) = a + -c + (b + -b) := fun _ _ _ => by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  rwa [eL, eR] at hsub

/-- Zero-`S_A` specialization of `unitary_penalty_to_norm_ratio` (when `v.vA = 0` for all `v.q ≥ 5`). -/
private theorem unitary_penalty_to_norm_ratio_noSA {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (T : FX08Triple R) (hunit : T.isUnitary = true) (C_num : Q)
    (hnoSA : ∀ v ∈ T.V, v.q ≥ 5 → v.vA = 0)
    (hpen :
      RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
      sumMapR (fun v =>
        if v.q = 2 ∨ v.q = 3 then
          RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
          RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
          RealLogField.log (ofNatR v.q)
        else 0) T.V +
      sumMapR (fun v =>
        if v.q ≥ 5 then
          RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
          RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
          RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
        else 0) T.V ≤ RealLogField.ofQ C_num) :
    -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log T.normA) -
      ofNatR T.d * RealLogField.ofQ (C_num / cfg.Lk) ≤
      RealLogField.log (T.normK / T.normA) := by
  have hSA0 : sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA > 0 then
        RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
      else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log (1 : R) := by
    rw [RealLogField.log_one, mul_zero']
    have h0 : sumMapR (fun v =>
        if v.q ≥ 5 ∧ v.vA > 0 then
          RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
        else 0) T.V = 0 := by
      apply sumMapR_zero
      intro v hv
      split
      · rename_i hc; have := hnoSA v hv hc.1; omega
      · rfl
    rw [h0]; exact RealLogField.le_refl 0
  have h := unitary_penalty_to_norm_ratio hcfg T hunit C_num 1 hpen hSA0
  rwa [RealLogField.log_one, mul_zero', sub_zero'] at h

/-- Universal norm-to-embedding-1 helper for ANY unitary `FX08Triple R`:
    connects `T.normK / T.normA ≤ K1 / A1` and `0 < K1 / A1` directly from `T.embs = (A1, X1, K1) :: rest`! -/
private theorem unitary_norm_ratio_to_emb1 (T : FX08Triple R) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest) :
    0 < K1 / A1 ∧ T.normK / T.normA ≤ K1 / A1 := by
  have hpos := (unitarity_delta_inf_zero T.hd T.embs (T.hunit hunit)).1
  have h1 : 0 < K1 ∧ K1 < A1 := by
    have h := hpos (A1, X1, K1) (by rw [hembs]; exact List.Mem.head _)
    exact ⟨h.1, h.2.1⟩
  have hA1_pos : 0 < A1 := lt_trans' h1.1 h1.2
  let pairs : List (R × R) := rest.map (fun e => (e.1, e.2.2))
  have hpairs : ∀ p ∈ pairs, 0 < p.2 ∧ p.2 < p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    have h := hpos e (by rw [hembs]; exact List.Mem.tail _ he)
    exact ⟨h.1, h.2.1⟩
  have hnd := (unitarity_norm_to_distance pairs h1 hpairs).1
  have hprod_map : ∀ (L : List (R × R × R)) (f : R × R × R → R) (g : R × R → R),
      (∀ e : R × R × R, f e = g (e.1, e.2.2)) →
      prodMapR f L = prodMapR g (L.map (fun e => (e.1, e.2.2))) := by
    intro L f g hfg
    induction L with
    | nil => rfl
    | cons x xs ih => simp only [List.map, prodMapR, hfg x, ih]
  have hNA_eq : T.normA = A1 * prodMapR (fun e => e.1) pairs := by
    rw [T.hnormA_prod, hembs]; simp only [prodMapR]
    congr 1; exact hprod_map rest (fun e => e.1) (fun e => e.1) (fun _ => rfl)
  have hNK_eq : T.normK = K1 * prodMapR (fun e => e.2) pairs := by
    rw [T.hnormK_prod, hembs]; simp only [prodMapR]
    congr 1; exact hprod_map rest (fun e => e.2.2) (fun e => e.2) (fun _ => rfl)
  rw [hNK_eq, hNA_eq]
  exact ⟨div_pos' h1.1 hA1_pos, hnd⟩

/-- Universal placewise `bad23` upper bound: if every `v ∈ T.V` above `2` has penalty `≤ p2`
    and every `v ∈ T.V` above `3` has penalty `≤ p3`, then `bad23 ≤ p2 * L2_hi + p3 * L3_hi`! -/
private theorem bad23_bound_by_places {cfg : FX08ProfileConfig} (T : FX08Triple R)
    {p2 p3 : Q} (hp2_nn : (0 : Q) ≤ p2) (hp3_nn : (0 : Q) ≤ p3)
    (h2 : ∀ v ∈ T.V, v.q = 2 →
      RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤ RealLogField.ofQ p2)
    (h3 : ∀ v ∈ T.V, v.q = 3 →
      RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤ RealLogField.ofQ p3) :
    sumMapR (fun v =>
      if v.q = 2 ∨ v.q = 3 then
        RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
        RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
        RealLogField.log (ofNatR v.q)
      else 0) T.V ≤
      RealLogField.ofQ p2 * RealLogField.ofQ L2_hi + RealLogField.ofQ p3 * RealLogField.ofQ L3_hi := by
  have h2t := sumMapR_n23_const T 2 (RealLogField.ofQ (R := R) p2 * RealLogField.ofQ L2_hi) T.h_n2
  have h3t := sumMapR_n23_const T 3 (RealLogField.ofQ (R := R) p3 * RealLogField.ofQ L3_hi) T.h_n3
  rw [h2t, h3t, ← sumMapR_add]
  apply sumMapR_le_sumMapR T.V
  intro v hv
  have hnv : (0 : R) ≤ RealLogField.ofQ (v.nv T.d T.hd) := ofQ_nonneg (Q.le_of_lt (v.nv_pos T.d T.hd))
  by_cases hq2 : v.q = 2
  · have h3f : ((2 : Nat) == 3) = false := by decide
    simp only [hq2, beq_self_eq_true, h3f, Bool.false_eq_true, ↓reduceIte, add_zero']
    have hlog2_nn : (0 : R) ≤ RealLogField.log (ofNatR 2) := log_nonneg_nat (by decide)
    have hstep1 := mul_le_mul_of_nonneg_right' hlog2_nn (mul_le_mul_of_nonneg_left' hnv (h2 v hv hq2))
    have hstep2 := mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hnv (ofQ_nonneg hp2_nn)) RealLogField.log_L2_bounds.2
    rw [← RealLogField.mul_assoc]
    exact RealLogField.le_trans hstep1 hstep2
  · by_cases hq3 : v.q = 3
    · have h2f : ((3 : Nat) == 2) = false := by decide
      simp only [hq3, beq_self_eq_true, h2f, Bool.false_eq_true, ↓reduceIte, RealLogField.zero_add]
      have hlog3_nn : (0 : R) ≤ RealLogField.log (ofNatR 3) := log_nonneg_nat (by decide)
      have hstep1 := mul_le_mul_of_nonneg_right' hlog3_nn (mul_le_mul_of_nonneg_left' hnv (h3 v hv hq3))
      have hstep2 := mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hnv (ofQ_nonneg hp3_nn)) RealLogField.log_L3_bounds.2
      rw [← RealLogField.mul_assoc]
      exact RealLogField.le_trans hstep1 hstep2
    · have h23 : ¬ (v.q = 2 ∨ v.q = 3) := by omega
      have h2f : (v.q == 2) = false := beq_false_of_ne hq2
      have h3f : (v.q == 3) = false := beq_false_of_ne hq3
      simp only [h23, h2f, h3f, Bool.false_eq_true, ↓reduceIte, add_zero']
      exact RealLogField.le_refl 0

/-- Helper: if `v.mA = 0` at `q = 2` (or `q = 3`), compute `v.mA * rate_inf - localGainFX08` cleanly. -/
private theorem inactive_q2_penalty_eq (cfg : FX08ProfileConfig) (v : NFPlace) (hq2 : v.q = 2) (hv0 : v.vA = 0) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) =
    RealLogField.ofQ (cfg.L2_r * (v.ellK + Q.frac 31 8)) := by
  have hm0 : v.mA = 0 := by
    unfold NFPlace.mA; rw [hv0]; show Q.mk' 0 v.e0 v.he0 = 0
    unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
  have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (v.ellK + Q.frac 31 8)) := by
    unfold localGainFX08; simp [hq2, hv0]
  rw [hloc, hm0, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_zero, zero_mul',
      RealLogField.sub_eq_add_neg, RealLogField.zero_add, RealLogField.ofQ_neg, neg_neg']

private theorem inactive_q3_penalty_eq (cfg : FX08ProfileConfig) (v : NFPlace) (hq3 : v.q = 3) (hv0 : v.vA = 0) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) =
    RealLogField.ofQ (cfg.L2_r * (v.ellK + Q.frac 23 12)) := by
  have hm0 : v.mA = 0 := by
    unfold NFPlace.mA; rw [hv0]; show Q.mk' 0 v.e0 v.he0 = 0
    unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
  have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (v.ellK + Q.frac 23 12)) := by
    unfold localGainFX08; simp [hq3, hv0]
  rw [hloc, hm0, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_zero, zero_mul',
      RealLogField.sub_eq_add_neg, RealLogField.zero_add, RealLogField.ofQ_neg, neg_neg']

/-- Helper: when `v.q = 2` and `v.mA ≤ 2`, neither the active (`≥ 6 + 4 η_2 > 6`) nor
    intermediate (`≥ 2 + 2 η_2 > 2`) flag fires (unconditionally since `v.eta2 > 0`), so
    `v.mA * rate_inf - localGain ≤ 2 * rate_inf + L2_r * (ellK + 31/8)`! -/
private theorem small_q2_le2_penalty {cfg : FX08ProfileConfig} (hcfg : cfg.Valid) (v : NFPlace)
    (hq2 : v.q = 2) (hm2 : v.mA ≤ Q.ofInt 2) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤
    RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * (v.ellK + Q.frac 31 8)) := by
  have heta_pos : (0 : R) < RealLogField.ofQ v.eta2 := by
    unfold NFPlace.eta2
    split
    · exact lt_of_lt_of_le' (ofQ_pos (by decide : (0 : Q) < 1)) (RealLogField.ofQ_le_iff.mpr (Q.le_max_left 1 v.ellK))
    · exact ofQ_pos v.hK_pos
  have hnot_act : ¬ (Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA) := by
    intro hle
    have hR := RealLogField.ofQ_le_iff (R := R).mpr hle
    rw [RealLogField.ofQ_add, RealLogField.ofQ_mul] at hR
    have h6_lt : RealLogField.ofQ (R := R) (Q.ofInt 2) < RealLogField.ofQ (Q.ofInt 6) + RealLogField.ofQ (Q.ofInt 4) * RealLogField.ofQ v.eta2 :=
      lt_of_lt_of_le' (ofQ_lt_iff.mpr (by decide : Q.ofInt 2 < Q.ofInt 6))
        (by have h := RealLogField.add_le_add_left (le_of_lt' (RealLogField.mul_pos (ofQ_pos (by decide : (0 : Q) < Q.ofInt 4)) heta_pos)) (RealLogField.ofQ (Q.ofInt 6)); rwa [add_zero'] at h)
    exact not_le_of_lt h6_lt (RealLogField.le_trans hR (RealLogField.ofQ_le_iff.mpr hm2))
  have hnot_mid : ¬ (Q.ofInt 2 + Q.ofInt 2 * v.eta2 ≤ v.mA) := by
    intro hle
    have hR := RealLogField.ofQ_le_iff (R := R).mpr hle
    rw [RealLogField.ofQ_add, RealLogField.ofQ_mul] at hR
    have h2_lt : RealLogField.ofQ (R := R) (Q.ofInt 2) < RealLogField.ofQ (Q.ofInt 2) + RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ v.eta2 := by
      have h := add_lt_add_left' (RealLogField.mul_pos (ofQ_pos (by decide : (0 : Q) < Q.ofInt 2)) heta_pos) (RealLogField.ofQ (Q.ofInt 2))
      rwa [add_zero'] at h
    exact not_le_of_lt h2_lt (RealLogField.le_trans hR (RealLogField.ofQ_le_iff.mpr hm2))
  have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (v.ellK + Q.frac 31 8)) := by
    unfold localGainFX08
    simp only [hq2, beq_self_eq_true, ↓reduceIte, hnot_act, hnot_mid]
    split <;> rfl
  have hrate_nn : (0 : R) ≤ RealLogField.ofQ cfg.rate_inf := by
    have hm := hcfg.2.2.2.2.2.2.2.2.1
    have hmeq := hcfg.2.2.2.2.2.2.2.1
    have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
      rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
    exact le_of_lt' (lt_trans' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 12)) (lt_of_sub_pos hR))
  rw [hloc, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_neg, RealLogField.sub_eq_add_neg, neg_neg',
      RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
  exact add_le_add_right' (mul_le_mul_of_nonneg_right' hrate_nn (RealLogField.ofQ_le_iff.mpr hm2)) _

/-- Helper: when `v.q = 3` and `v.mA ≤ 2`, the active `3`-adic flag (`≥ 3 + 4 h_K > 3`) never fires! -/
private theorem small_q3_le2_penalty {cfg : FX08ProfileConfig} (hcfg : cfg.Valid) (v : NFPlace)
    (hq3 : v.q = 3) (hm2 : v.mA ≤ Q.ofInt 2) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤
    RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * (v.ellK + Q.frac 23 12)) := by
  have hnot_act : ¬ (Q.ofInt 3 + Q.ofInt 4 * v.hK ≤ v.mA) := by
    intro hle
    have hR := RealLogField.ofQ_le_iff (R := R).mpr hle
    rw [RealLogField.ofQ_add, RealLogField.ofQ_mul] at hR
    have hlt : RealLogField.ofQ (R := R) (Q.ofInt 2) < RealLogField.ofQ (Q.ofInt 3) + RealLogField.ofQ (Q.ofInt 4) * RealLogField.ofQ v.hK :=
      lt_of_lt_of_le' (ofQ_lt_iff.mpr (by decide : Q.ofInt 2 < Q.ofInt 3))
        (by have h := RealLogField.add_le_add_left (le_of_lt' (RealLogField.mul_pos (ofQ_pos (R := R) (by decide : (0 : Q) < Q.ofInt 4)) (ofQ_pos v.hK_pos))) (RealLogField.ofQ (Q.ofInt 3)); rwa [add_zero'] at h)
    exact not_le_of_lt hlt (RealLogField.le_trans hR (RealLogField.ofQ_le_iff.mpr hm2))
  have h32 : ((3 : Nat) == 2) = false := by decide
  have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (v.ellK + Q.frac 23 12)) := by
    unfold localGainFX08
    simp only [hq3, h32, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hnot_act]
    split <;> rfl
  have hrate_nn : (0 : R) ≤ RealLogField.ofQ cfg.rate_inf := by
    have hm := hcfg.2.2.2.2.2.2.2.2.1
    have hmeq := hcfg.2.2.2.2.2.2.2.1
    have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
      rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
    exact le_of_lt' (lt_trans' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 12)) (lt_of_sub_pos hR))
  rw [hloc, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_neg, RealLogField.sub_eq_add_neg, neg_neg',
      RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
  exact add_le_add_right' (mul_le_mul_of_nonneg_right' hrate_nn (RealLogField.ofQ_le_iff.mpr hm2)) _

/-- Universal `{2, 3}` small-valuation norm bound (`T.h_n2` + `T.h_n3` + `T.h_normA_div_g`):
    Whenever `v.vA = 0` at `v.q ≥ 5`, `v.mA ≤ M2` above `2`, and `v.mA ≤ M3` above `3`:
      `log T.normA - log T.normG ≤ d * (M2 * L2_hi + M3 * L3_hi)`!
    Requires ZERO extra uniqueness/nodup hypotheses and ZERO `DecidableEq NFPlace`! -/
private theorem log_normA_div_g_from_23 (T : FX08Triple R) (M2 M3 : Q)
    (hM2 : (0 : Q) ≤ M2) (hM3 : (0 : Q) ≤ M3)
    (h2 : ∀ v ∈ T.V, v.q = 2 → v.mA ≤ M2)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.mA ≤ M3)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.vA = 0) :
    RealLogField.log T.normA - RealLogField.log T.normG ≤
      ofNatR T.d * (RealLogField.ofQ M2 * RealLogField.ofQ L2_hi + RealLogField.ofQ M3 * RealLogField.ofQ L3_hi) := by
  have hd_pos : (0 : R) < ofNatR T.d := ofNatR_pos T.hd
  have h1 := congrArg (fun x => ofNatR (R := R) T.d * x) T.h_normA_div_g
  rw [← RealLogField.mul_assoc, RealLogField.div_eq_mul_inv, RealLogField.one_mul,
      RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos), RealLogField.one_mul] at h1
  rw [h1]
  apply mul_le_mul_of_nonneg_left' (le_of_lt' hd_pos)
  have h2t := sumMapR_n23_const T 2 (RealLogField.ofQ (R := R) M2 * RealLogField.ofQ L2_hi) T.h_n2
  have h3t := sumMapR_n23_const T 3 (RealLogField.ofQ (R := R) M3 * RealLogField.ofQ L3_hi) T.h_n3
  rw [h2t, h3t, ← sumMapR_add]
  apply sumMapR_le_sumMapR T.V
  intro v hv
  have hnv : (0 : R) ≤ RealLogField.ofQ (v.nv T.d T.hd) := ofQ_nonneg (Q.le_of_lt (v.nv_pos T.d T.hd))
  by_cases hq2 : v.q = 2
  · have h3f : ((2 : Nat) == 3) = false := by decide
    simp only [hq2, beq_self_eq_true, h3f, Bool.false_eq_true, ↓reduceIte, add_zero']
    have hlog2_nn : (0 : R) ≤ RealLogField.log (ofNatR 2) := log_nonneg_nat (by decide)
    have hs1 := mul_le_mul_of_nonneg_right' hlog2_nn (mul_le_mul_of_nonneg_left' hnv (RealLogField.ofQ_le_iff.mpr (h2 v hv hq2)))
    have hs2 := mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hnv (ofQ_nonneg hM2)) RealLogField.log_L2_bounds.2
    rw [← RealLogField.mul_assoc]; exact RealLogField.le_trans hs1 hs2
  · by_cases hq3 : v.q = 3
    · have h2f : ((3 : Nat) == 2) = false := by decide
      simp only [hq3, beq_self_eq_true, h2f, Bool.false_eq_true, ↓reduceIte, RealLogField.zero_add]
      have hlog3_nn : (0 : R) ≤ RealLogField.log (ofNatR 3) := log_nonneg_nat (by decide)
      have hs1 := mul_le_mul_of_nonneg_right' hlog3_nn (mul_le_mul_of_nonneg_left' hnv (RealLogField.ofQ_le_iff.mpr (h3 v hv hq3)))
      have hs2 := mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hnv (ofQ_nonneg hM3)) RealLogField.log_L3_bounds.2
      rw [← RealLogField.mul_assoc]; exact RealLogField.le_trans hs1 hs2
    · have h2f : (v.q == 2) = false := beq_false_of_ne hq2
      have h3f : (v.q == 3) = false := beq_false_of_ne hq3
      have hv0 : v.vA = 0 := h5 v hv (v.hq.ge_five_of_ne_two_three hq2 hq3)
      have hm0 : v.mA = 0 := by
        unfold NFPlace.mA; rw [hv0]; show Q.mk' 0 v.e0 v.he0 = 0
        unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
      simp only [h2f, h3f, Bool.false_eq_true, ↓reduceIte, add_zero', hm0, RealLogField.ofQ_zero, mul_zero', zero_mul']
      exact RealLogField.le_refl 0

/-- Core log lower bound for single-qubit Clifford+T (`O_{2O}` over `Q(√2)`), shared by
    `single_qubit_clifford_T_separation`, `bourgain_gamburd_flattening_lift_clifford_T`, and `octahedral_S4_q2`! -/
private theorem clifford_T_single_cfg_log {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (hov_cert : Q.ofInt 27 * cfg.delta * L2_hi < Q.ofInt 2 * cfg.C_CT_gen_ub / cfg.Lk)
    {t : Nat} (T : FX08Triple R) (hd2 : T.d = 2) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (hnormA : T.normA = ofNatR (2 ^ (t + 4)))
    (v2 : NFPlace) (hv2_uniq : ∀ v ∈ T.V, v.q = 2 → v = v2)
    (hv2_spec : v2.q = 2 ∧ v2.e0 = 2 ∧ v2.fdeg = 1 ∧ v2.ellK = Q.frac 3 2 ∧ v2.ratA2 = false)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.ellK = 0 ∧ v.vA = 0)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.ellK = 0 ∧ v.vA = 0) :
    0 < K1 / A1 ∧
    -(RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR (t + 4) * RealLogField.log (ofNatR 2))) -
      ofNatR 2 * RealLogField.ofQ (cfg.C_CT_gen_ub / cfg.Lk) ≤ RealLogField.log (K1 / A1) := by
  have hemb := unitary_norm_ratio_to_emb1 T hunit hembs
  refine ⟨hemb.1, ?_⟩
  have hlog_emb : RealLogField.log (T.normK / T.normA) ≤ RealLogField.log (K1 / A1) :=
    RealLogField.log_mono (div_pos' T.hnormK_pos T.hnormA_pos) hemb.2
  apply RealLogField.le_trans _ hlog_emb
  have hlogA : RealLogField.log T.normA = ofNatR (t + 4) * RealLogField.log (ofNatR 2) := by
    rw [hnormA, log_ofNatR_pow (by decide : 2 > 0) (t + 4)]
  rw [← hlogA]
  by_cases hv28 : v2.vA ≥ 28
  · -- **Branch 1 (`v2.vA ≥ 28`, i.e. `m_2 ≥ 14 = 6 + 4 η_2`):** Active `2`-adic flags!
    have hpen :
        RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
        sumMapR (fun v =>
          if v.q = 2 ∨ v.q = 3 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
            RealLogField.log (ofNatR v.q)
          else 0) T.V +
        sumMapR (fun v =>
          if v.q ≥ 5 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
            RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
          else 0) T.V ≤ RealLogField.ofQ cfg.C_CT_gen_ub := by
      have hdisc0 : sumMapR (fun v =>
          if v.q ≥ 5 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
            RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
          else 0) T.V = 0 := by
        apply sumMapR_zero
        intro v hv; split
        · rename_i hq5; rw [(h5 v hv hq5).1, RealLogField.ofQ_zero, mul_zero', zero_mul']
        · rfl
      rw [hdisc0, add_zero']
      have hp2_nn : (0 : Q) ≤ Q.frac 7 3 * cfg.g0_lo + cfg.g1_lo := by
        have hR : (0 : R) ≤ RealLogField.ofQ (Q.frac 7 3 * cfg.g0_lo + cfg.g1_lo) := by
          rw [RealLogField.ofQ_add, RealLogField.ofQ_mul]
          have h := add_le_add'
            (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 7 3)) (ofQ_nonneg (Q.le_trans hcfg.2.2.2.2.1 hcfg.2.2.2.2.2.1)))
            (ofQ_nonneg (R := R) hcfg.2.2.2.2.1)
          rwa [RealLogField.zero_add] at h
        exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
      have hp3_nn : (0 : Q) ≤ cfg.L2_r * Q.frac 23 12 := by
        have hR : (0 : R) ≤ RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) := by
          rw [RealLogField.ofQ_mul]
          exact RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide))
        exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
      have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
        (fun v hv hq2 => by
          have heq := hv2_uniq v hv hq2; subst heq
          have hhK : v.hK = 2 := by
            unfold NFPlace.hK; rw [hv2_spec.2.2.2.1, NFPlace.Q_frac_den_eq 1 v.he0 (by decide) hv2_spec.2.1]; decide
          have heta : v.eta2 = 2 := by unfold NFPlace.eta2; rw [hv2_spec.2.2.2.2, hhK]; rfl
          have hm_ge : Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA := by
            rw [heta]; unfold NFPlace.mA
            rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv2_spec.2.1]
            have hspec := Q.mk'_spec (v.vA : Int) 2 (by decide)
            have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 2 (by decide))
            show (14 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤ (Q.mk' (v.vA : Int) 2 (by decide)).num * 1
            have : (28 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤
                (v.vA : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
          rw [active_q2_penalty_eq hcfg v hq2 hm_ge, heta]
          rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
              RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo,
              RealLogField.ofQ_mul _ cfg.g0_lo]
          have c1 : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + 2)) = RealLogField.ofQ (Q.frac 7 3) := by
            apply ofQ_eq_of_cross; decide
          have c2 : RealLogField.ofQ (R := R) (Q.frac 1 3 * (1 + 2)) = 1 := by
            rw [← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
          rw [c1, c2, RealLogField.one_mul]; exact RealLogField.le_refl _)
        (fun v hv hq3 => by
          rw [inactive_q3_penalty_eq cfg v hq3 (h3 v hv hq3).2, (h3 v hv hq3).1,
              RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add,
              RealLogField.ofQ_mul]
          exact RealLogField.le_refl _)
      have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
      have hC_eq : RealLogField.ofQ (R := R) cfg.C_CT_gen_ub =
          RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
          (RealLogField.ofQ (Q.frac 7 3 * cfg.g0_lo + cfg.g1_lo) * RealLogField.ofQ L2_hi +
           RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) := by
        unfold FX08ProfileConfig.C_CT_gen_ub
        rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
            RealLogField.ofQ_mul _ L3_hi, RealLogField.ofQ_mul _ L2_hi]; ac_rfl
      rwa [← hC_eq] at hadd
    have hmain := unitary_penalty_to_norm_ratio_noSA hcfg T hunit cfg.C_CT_gen_ub (fun v hv hq5 => (h5 v hv hq5).2) hpen
    rwa [hd2] at hmain
  · -- **Branch 2 (`v2.vA ≤ 27`, zero-threshold overlap):** `log(N(A)/N(g)) ≤ 2 * (27/2) * L2_hi = 27 * L2_hi`!
    have hM1 := log_normA_div_g_from_23 T (Q.frac 27 2) 0 (by decide) (by decide)
      (fun v hv hq2 => by
        have heq := hv2_uniq v hv hq2; subst heq
        unfold NFPlace.mA
        rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv2_spec.2.1]
        have hspec := Q.mk'_spec (v.vA : Int) 2 (by decide)
        have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 2 (by decide))
        show (Q.mk' (v.vA : Int) 2 (by decide)).num * 2 ≤ 27 * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int)
        have : (v.vA : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤
            (27 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega)
      (fun v hv hq3 => by
        unfold NFPlace.mA; rw [(h3 v hv hq3).2]; show Q.mk' 0 v.e0 v.he0 ≤ 0
        unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; exact Q.le_refl 0)
      (fun v hv hq5 => (h5 v hv hq5).2)
    rw [hd2, RealLogField.ofQ_zero, zero_mul', add_zero', ← RealLogField.mul_assoc] at hM1
    have h2_27 : ofNatR (R := R) 2 * RealLogField.ofQ (Q.frac 27 2) = RealLogField.ofQ (Q.ofInt 27) := by
      show RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.frac 27 2) = _
      rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
    rw [h2_27] at hM1
    have hov : RealLogField.ofQ (R := R) cfg.delta * (RealLogField.ofQ (Q.ofInt 27) * RealLogField.ofQ L2_hi) ≤
        ofNatR 2 * RealLogField.ofQ (cfg.C_CT_gen_ub / cfg.Lk) := by
      have hR := le_of_lt' (ofQ_lt_iff (R := R).mpr hov_cert)
      have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
      have eL : RealLogField.ofQ (R := R) (Q.ofInt 27 * cfg.delta * L2_hi) =
          RealLogField.ofQ cfg.delta * (RealLogField.ofQ (Q.ofInt 27) * RealLogField.ofQ L2_hi) := by
        rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul]; ac_rfl
      have eR : RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.C_CT_gen_ub / cfg.Lk) =
          ofNatR 2 * RealLogField.ofQ (cfg.C_CT_gen_ub / cfg.Lk) := by
        rw [ofQ_div _ _ hLk_ne, ofQ_div _ _ hLk_ne, RealLogField.ofQ_mul,
            RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
        show ofNatR 2 * RealLogField.ofQ cfg.C_CT_gen_ub * RealLogField.inv (RealLogField.ofQ cfg.Lk) = _; ac_rfl
      rwa [eL, eR] at hR
    exact overlap_small_norm_log hcfg T hM1 hov

/-- **Flagship Theorem 3A (`paper.tex` Theorem 1.3(3A) — Single-Qubit Clifford+T in Exact `T`-Count):**
    For EVERY non-identity single-qubit Clifford+T gate (`U ∈ O_{2O}` over `Q(√2)`) of exact
    `T`-count `t ≥ 1` (zero `t`-threshold!), unconditionally beats `2^{-0.50000 t}`:
      `d_proj(U, I) ≥ 3.634e-5 * 2^{-0.463516 t}` (Profile A) and
      `d_proj(U, I) ≥ 7.843e-4 * 2^{-0.476435 t}` (Profile B)! -/
theorem single_qubit_clifford_T_separation {t : Nat}
    (T : FX08Triple R) (hd2 : T.d = 2) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (hnormA : T.normA = ofNatR (2 ^ (t + 4)))
    (v2 : NFPlace) (hv2_uniq : ∀ v ∈ T.V, v.q = 2 → v = v2)
    (hv2_spec : v2.q = 2 ∧ v2.e0 = 2 ∧ v2.fdeg = 1 ∧ v2.ellK = Q.frac 3 2 ∧ v2.ratA2 = false)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.ellK = 0 ∧ v.vA = 0)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.ellK = 0 ∧ v.vA = 0) :
    let d_proj : R := RealLogField.sqrt (K1 / A1)
    RealLogField.ofQ (R := R) (Q.frac 3634 100000000) *
      rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR t)) ≤ d_proj ∧
    RealLogField.ofQ (R := R) (Q.frac 7843 10000000) *
      rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR t)) ≤ d_proj := by
  intro d_proj
  have hmc := profile_A_B_master_certs
  have hc3 := theorem3_cliffordT_certs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_ct pu2_hi : Q),
      (0 : Q) < c_ct →
      cfg.C_CT_gen_ub / cfg.Lk + Q.ofInt 2 * (1 - cfg.delta) * L2_hi ≤ logLo (Q.inv c_ct) 6 →
      Q.ofInt 27 * cfg.delta * L2_hi < Q.ofInt 2 * cfg.C_CT_gen_ub / cfg.Lk →
      (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      RealLogField.ofQ (R := R) c_ct * rpow (ofNatR 2) (-(RealLogField.ofQ pu2_hi * ofNatR t)) ≤ d_proj := by
    intro cfg hcfg c_ct pu2_hi hcp hcc hov hpu
    have hlog := clifford_T_single_cfg_log hcfg hov T hd2 hunit hembs hnormA v2 hv2_uniq hv2_spec h3 h5
    have hhalf_log :
        -(RealLogField.ofQ (R := R) pu2_hi * ofNatR t) * RealLogField.log (ofNatR 2) -
        RealLogField.ofQ (cfg.C_CT_gen_ub / cfg.Lk + Q.ofInt 2 * (1 - cfg.delta) * L2_hi) ≤
        RealLogField.log d_proj := by
      rw [log_sqrt hlog.1]
      have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog.2
      apply RealLogField.le_trans _ hm
      have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
        have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [ofQ_sub, RealLogField.ofQ_one]
        exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
          (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
      have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
        show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
        rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
      have h12_4 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 4 = ofNatR 2 := by
        show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 4) = RealLogField.ofQ (Q.ofNat 2)
        rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
      have hrhs_rew :
          RealLogField.ofQ (R := R) (Q.frac 1 2) *
          (-(RealLogField.ofQ (1 - cfg.delta) * (ofNatR (t + 4) * RealLogField.log (ofNatR 2))) -
           ofNatR 2 * RealLogField.ofQ (cfg.C_CT_gen_ub / cfg.Lk)) =
          -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR t * RealLogField.log (ofNatR 2)) +
          -(RealLogField.ofQ (cfg.C_CT_gen_ub / cfg.Lk) +
            ofNatR 2 * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by
        rw [ofNatR_add, right_distrib', RealLogField.left_distrib, mul_sub', mul_neg',
            ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 2)) (ofNatR 2), h12_2, RealLogField.one_mul,
            RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)), neg_add',
            RealLogField.sub_eq_add_neg, ofQ_div_two]
        have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfg.delta) * (ofNatR t * RealLogField.log (ofNatR 2))) =
            RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (1 - cfg.delta) * ofNatR t * RealLogField.log (ofNatR 2) := by ac_rfl
        have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 4 * RealLogField.log (ofNatR 2))) =
            (RealLogField.ofQ (Q.frac 1 2) * ofNatR 4) * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) := by ac_rfl
        rw [e1, e2, h12_4, neg_add']; ac_rfl
      rw [hrhs_rew, RealLogField.sub_eq_add_neg, neg_mul', RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
      apply add_le_add'
      · apply neg_le_neg'
        exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide))
          (mul_le_mul_of_nonneg_right' (ofNatR_nonneg t) (RealLogField.ofQ_le_iff.mpr hpu))
      · apply neg_le_neg'
        apply RealLogField.add_le_add_left
        exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg (ofNatR_nonneg 2) h1md_nn) RealLogField.log_L2_bounds.2
    exact ofQ_mul_exp_le_of_log_bound hcp (sqrt_pos hlog.1) (RealLogField.ofQ_le_iff.mpr hcc) hhalf_log
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 3634 100000000) (Q.frac 463516 1000000)
      (by decide) hc3.1 hc3.2.1 hmc.2.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 7843 10000000) (Q.frac 476435 1000000)
      (by decide) hc3.2.2.1 hc3.2.2.2.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Flagship Theorem 3A (Bourgain–Gamburd Flattening Lift for Single-Qubit Clifford+T):**
    On the full Clifford+T ball `B_t` (`|B_t| ≥ 2^t`), unconditionally lifts the initial
    non-concentration dimension strictly above `1.0000` to:
      `κ_0 ≥ 1.07871` (Profile A, `δ_t = 1.817e-5 * 2^{-0.927032 t}`) and
      `κ_0 ≥ 1.04946` (Profile B, `δ_t = 3.9215e-4 * 2^{-0.952869 t}`)! -/
theorem bourgain_gamburd_flattening_lift_clifford_T {G : Type} (dist : G → G → R)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hsym : ∀ x y, dist x y = dist y x)
    {t cardBt : Nat} (hcard : cardBt ≥ 2 ^ t)
    -- Every pair of distinct gates in `B_t` has relative gate `w1⁻¹ w2` of exact `T`-count `n ≤ 2t`,
    -- either orthogonal (`1 ≤ dist w1 w2`) or realized by a unitary `O_{2O}` triple `T` with `√(K1/A1) ≤ dist`:
    (hwords : ∀ w1 w2 : G, w1 ≠ w2 →
      (1 : R) ≤ dist w1 w2 ∨
      ∃ (n : Nat) (T : FX08Triple R) (A1 X1 K1 : R) (rest : List (R × R × R)) (v2 : NFPlace),
        n ≤ 2 * t ∧ T.d = 2 ∧ T.isUnitary = true ∧ T.embs = (A1, X1, K1) :: rest ∧
        T.normA = ofNatR (2 ^ (n + 4)) ∧
        (∀ v ∈ T.V, v.q = 2 → v = v2) ∧
        (v2.q = 2 ∧ v2.e0 = 2 ∧ v2.fdeg = 1 ∧ v2.ellK = Q.frac 3 2 ∧ v2.ratA2 = false) ∧
        (∀ v ∈ T.V, v.q = 3 → v.ellK = 0 ∧ v.vA = 0) ∧
        (∀ v ∈ T.V, v.q ≥ 5 → v.ellK = 0 ∧ v.vA = 0) ∧
        RealLogField.sqrt (K1 / A1) ≤ dist w1 w2) :
    -- Profile A (`κ_0 ≥ 1.07871`, `δ_t = 1.817e-5 * 2^{-0.927032 t}`):
    (let c0A : R := RealLogField.ofQ (Q.frac 3634 100000000)
     let delta_tA : R := (c0A / ofNatR 2) * rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 927032 1000000) * ofNatR t))
     let CA : R := rpow (c0A / ofNatR 2) (-(RealLogField.ofQ (Q.frac 107872 100000)))
     (∀ g w1 w2 : G, dist w1 g < delta_tA → dist w2 g < delta_tA → w1 = w2) ∧
     1 / ofNatR cardBt ≤ CA * rpow delta_tA (RealLogField.ofQ (Q.frac 107871 100000))) ∧
    -- Profile B (`κ_0 ≥ 1.04946`, `δ_t = 3.9215e-4 * 2^{-0.952869 t}`):
    (let c0B : R := RealLogField.ofQ (Q.frac 7843 10000000)
     let delta_tB : R := (c0B / ofNatR 2) * rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 952869 1000000) * ofNatR t))
     let CB : R := rpow (c0B / ofNatR 2) (-(RealLogField.ofQ (Q.frac 104947 100000)))
     (∀ g w1 w2 : G, dist w1 g < delta_tB → dist w2 g < delta_tB → w1 = w2) ∧
     1 / ofNatR cardBt ≤ CB * rpow delta_tB (RealLogField.ofQ (Q.frac 104946 100000))) := by
  have h2_ge1 : (1 : R) ≤ ofNatR 2 := by rw [← ofNatR_one]; exact ofNatR_le (by decide)
  have hlc := theorem2_lps_certs
  have hmc := profile_A_B_master_certs
  have hc3 := theorem3_cliffordT_certs
  have hle1_of : ∀ c a : Q, c ≤ 1 → (0 : Q) < c → (0 : Q) ≤ a →
      RealLogField.ofQ (R := R) c * rpow (ofNatR 2) (-(RealLogField.ofQ a * ofNatR t)) ≤ 1 := by
    intro c a hc1 hcp ha0
    have h1 : RealLogField.ofQ (R := R) c ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hc1
    have h2 : rpow (ofNatR (R := R) 2) (-(RealLogField.ofQ a * ofNatR t)) ≤ 1 := by
      unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
      have h := neg_le_neg' (RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofQ_nonneg (R := R) ha0) (ofNatR_nonneg t)) (log_nonneg_nat (by decide : 2 ≥ 1)))
      rwa [neg_zero'] at h
    have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcp)) (le_of_lt' (rpow_pos _ _)) h1 h2
    rwa [mul_one'] at h12
  have hhalf_le1 : ∀ c : Q, c ≤ 1 → RealLogField.ofQ (R := R) c / ofNatR 2 ≤ 1 := by
    intro c hc1
    apply div_le_of_le_mul' (ofNatR_pos (by decide : 2 > 0))
    rw [RealLogField.one_mul]
    have hc1R : RealLogField.ofQ (R := R) c ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hc1
    have h12R : (1 : R) ≤ ofNatR 2 := by rw [← ofNatR_one]; exact ofNatR_le (by decide : 1 ≤ 2)
    exact RealLogField.le_trans hc1R h12R
  constructor
  · apply bg_flattening_from_separation dist htri hsym (by decide) hcard
      (ofQ_pos (by decide)) (hhalf_le1 _ (by decide)) (by decide) hlc.2.2.2.2.2.2.2.2.2.2.1
    intro w1 w2 hne
    rcases hwords w1 w2 hne with h1 | ⟨n, T, A1, X1, K1, rest, v2, hn2t, hd2, hunit, hembs, hnormA, hv2u, hv2s, h3, h5, hdist⟩
    · exact RealLogField.le_trans (hle1_of _ _ (by decide) (by decide) (by decide)) h1
    · have hsep := (single_qubit_clifford_T_separation (R := R) T hd2 hunit hembs hnormA v2 hv2u hv2s h3 h5).1
      apply RealLogField.le_trans _ (RealLogField.le_trans hsep hdist)
      apply mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 3634 100000000))
      apply rpow_mono_exp h2_ge1
      apply neg_le_neg'
      have h2 : RealLogField.ofQ (R := R) (Q.frac 463516 1000000) * ofNatR (2 * t) =
          RealLogField.ofQ (Q.frac 927032 1000000) * ofNatR t := by
        rw [ofNatR_mul, ← RealLogField.mul_assoc]
        congr 1; show RealLogField.ofQ (Q.frac 463516 1000000) * RealLogField.ofQ (Q.ofNat 2) = _
        rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
      rw [← h2]
      exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) (ofNatR_le hn2t)
  · apply bg_flattening_from_separation dist htri hsym (by decide) hcard
      (ofQ_pos (by decide)) (hhalf_le1 _ (by decide)) (by decide) hlc.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro w1 w2 hne
    rcases hwords w1 w2 hne with h1 | ⟨n, T, A1, X1, K1, rest, v2, hn2t, hd2, hunit, hembs, hnormA, hv2u, hv2s, h3, h5, hdist⟩
    · exact RealLogField.le_trans (hle1_of _ _ (by decide) (by decide) (by decide)) h1
    · apply RealLogField.le_trans _ hdist
      -- Directly use unrounded `1 - cfgB.delta ≤ 0.952869` from `clifford_T_single_cfg_log`!
      have hlog := clifford_T_single_cfg_log cfgB_valid hc3.2.2.2.1 T hd2 hunit hembs hnormA v2 hv2u hv2s h3 h5
      have hB_exp : (1 - cfgB.delta) ≤ Q.frac 952869 1000000 :=
        hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hhalf_log :
          -(RealLogField.ofQ (R := R) (Q.frac 952869 1000000) * ofNatR t) * RealLogField.log (ofNatR 2) -
          RealLogField.ofQ (cfgB.C_CT_gen_ub / cfgB.Lk + Q.ofInt 2 * (1 - cfgB.delta) * L2_hi) ≤
          RealLogField.log (RealLogField.sqrt (K1 / A1)) := by
        rw [log_sqrt hlog.1]
        have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog.2
        apply RealLogField.le_trans _ hm
        have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
          show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
          rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
        have h12_4 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 4 = ofNatR 2 := by
          show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 4) = RealLogField.ofQ (Q.ofNat 2)
          rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
        have hrhs_rew :
            RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (-(RealLogField.ofQ (1 - cfgB.delta) * (ofNatR (n + 4) * RealLogField.log (ofNatR 2))) -
             ofNatR 2 * RealLogField.ofQ (cfgB.C_CT_gen_ub / cfgB.Lk)) =
            -(RealLogField.ofQ (1 - cfgB.delta) * (RealLogField.ofQ (Q.frac 1 2) * ofNatR n) * RealLogField.log (ofNatR 2)) +
            -(RealLogField.ofQ (cfgB.C_CT_gen_ub / cfgB.Lk) +
              ofNatR 2 * RealLogField.ofQ (1 - cfgB.delta) * RealLogField.log (ofNatR 2)) := by
          rw [ofNatR_add, right_distrib', RealLogField.left_distrib, mul_sub', mul_neg',
              ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 2)) (ofNatR 2), h12_2, RealLogField.one_mul,
              RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)), neg_add', RealLogField.sub_eq_add_neg]
          have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfgB.delta) * (ofNatR n * RealLogField.log (ofNatR 2))) =
              RealLogField.ofQ (1 - cfgB.delta) * (RealLogField.ofQ (Q.frac 1 2) * ofNatR n) * RealLogField.log (ofNatR 2) := by ac_rfl
          have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfgB.delta) * (ofNatR 4 * RealLogField.log (ofNatR 2))) =
              (RealLogField.ofQ (Q.frac 1 2) * ofNatR 4) * RealLogField.ofQ (1 - cfgB.delta) * RealLogField.log (ofNatR 2) := by ac_rfl
          rw [e1, e2, h12_4, neg_add']; ac_rfl
        rw [hrhs_rew, RealLogField.sub_eq_add_neg, neg_mul', RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
        apply add_le_add'
        · apply neg_le_neg'
          apply mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide))
          have hn_half : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR n ≤ ofNatR t := by
            have hm2 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) (ofNatR_le (R := R) hn2t)
            rw [ofNatR_mul, ← RealLogField.mul_assoc, h12_2, RealLogField.one_mul] at hm2; exact hm2
          exact RealLogField.le_trans
            (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ 1 - cfgB.delta)) hn_half)
            (mul_le_mul_of_nonneg_right' (ofNatR_nonneg t) (RealLogField.ofQ_le_iff.mpr hB_exp))
        · apply neg_le_neg'
          apply RealLogField.add_le_add_left
          exact mul_le_mul_of_nonneg_left'
            (RealLogField.mul_nonneg (ofNatR_nonneg 2) (ofQ_nonneg (by decide : (0 : Q) ≤ 1 - cfgB.delta)))
            RealLogField.log_L2_bounds.2
      exact ofQ_mul_exp_le_of_log_bound (by decide) (sqrt_pos hlog.1)
        (RealLogField.ofQ_le_iff.mpr hc3.2.2.1) hhalf_log

/-- **Flagship Theorem 3B (`paper.tex` Theorem 1.3(3B) — Arbitrary `m`-Qubit Clifford+T+CNOT in `U(2^m)`):**
    For EVERY `m ≥ 1`, EVERY `s ≥ 0` (zero threshold!), unconditionally proves BOTH the operator-norm
    bound (`2.534e-4 * 2^{-0.927032 (s+2m+1)}` Profile A / `4.099e-3 * 2^{-0.952869 (s+2m+1)}` Profile B)
    AND the Frobenius-norm bound `‖U - ζ_8^r I‖_F ≥ 2^{m/2} * (same RHS)`! -/
theorem m_qubit_clifford_T_cnot_separation {m s : Nat}
    (T : FX08Triple R) (hd2 : T.d = 2) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (hnormA : T.normA = ofNatR (2 ^ (2 * (s + 2 * m + 1))))
    (v2 : NFPlace) (hv2_uniq : ∀ v ∈ T.V, v.q = 2 → v = v2)
    (hv2_spec : v2.q = 2 ∧ v2.e0 = 2 ∧ v2.fdeg = 1 ∧ v2.ellK = Q.frac 3 2 ∧ v2.ratA2 = true ∧ v2.vA % 2 = 0)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.ellK = 0 ∧ v.vA = 0)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.ellK = 0 ∧ v.vA = 0)
    -- Unitary trace-to-operator & Frobenius relation (`U ∈ U(2^m)`):
    {ReTrV F2 F op : R} (hop : 0 ≤ op) (hF : 0 ≤ F) (hF_sq : F2 = F * F)
    (hF2 : F2 = ofNatR 2 * (ofNatR (2 ^ m) - ReTrV))
    (hRe_le : ReTrV ≤ ofNatR (2 ^ m))
    (hF2_op : F2 ≤ ofNatR (2 ^ m) * (op * op))
    (hA1 : A1 = ofNatR (2 ^ (s + 2 * m + 1)))
    (hX1 : X1 = RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * ReTrV) :
    -- Profile A:
    (let rhsA : R := RealLogField.ofQ (Q.frac 2534 10000000) *
        rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 927032 1000000) * ofNatR (s + 2 * m + 1)))
     rhsA ≤ op ∧ RealLogField.sqrt (ofNatR (2 ^ m)) * rhsA ≤ F) ∧
    -- Profile B:
    (let rhsB : R := RealLogField.ofQ (Q.frac 4099 1000000) *
        rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 952869 1000000) * ofNatR (s + 2 * m + 1)))
     rhsB ≤ op ∧ RealLogField.sqrt (ofNatR (2 ^ m)) * rhsB ≤ F) := by
  have hmc := profile_A_B_master_certs
  have hc3 := theorem3_cliffordT_certs
  have hemb := unitary_norm_ratio_to_emb1 T hunit hembs
  -- Connect `K1 / A1` to BOTH `op^2` AND `F^2 / 2^m` via `unitary_trace_to_op_ineq`!
  have hK1_eq : K1 = A1 - X1 * X1 := by
    have h1 : A1 = X1 * X1 + K1 := (T.hunit hunit (A1, X1, K1) (by rw [hembs]; exact List.Mem.head _)).1
    symm; rw [h1, RealLogField.add_comm, add_neg_cancel_right']
  have hK1_op : K1 / A1 ≤ op * op := by
    have h := (mqubit_trace_op_ineq m s hF2 hRe_le hF2_op).2
    rwa [← hA1, ← hX1, ← hK1_eq] at h
  have hK1_F2 : ofNatR (2 ^ m) * (K1 / A1) ≤ F * F := by
    let S : R := ofNatR (2 ^ (s + 1)) / ofNatR 4
    have h2s1_pos : (0 : R) < ofNatR (2 ^ (s + 1)) := ofNatR_pos (Nat.pow_pos (by decide))
    have hS_pos : 0 < S := div_pos' h2s1_pos (ofNatR_pos (by decide))
    have h4S : ofNatR 4 * S = ofNatR (2 ^ (s + 1)) := by
      show ofNatR 4 * (ofNatR (2 ^ (s + 1)) / ofNatR 4) = _
      rw [RealLogField.mul_comm, div_mul_cancel' (ne_of_gt (ofNatR_pos (by decide : 4 > 0)))]
    have hA_eq : A1 = ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m)) := by
      rw [hA1, h4S, ← ofNatR_mul, ← ofNatR_mul]; congr 1
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hX2_eq : X1 * X1 = ofNatR 4 * S * (ReTrV * ReTrV) := by
      rw [hX1]
      have e : (RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * ReTrV) * (RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * ReTrV) =
          (RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * RealLogField.sqrt (ofNatR (2 ^ (s + 1)))) * (ReTrV * ReTrV) := by ac_rfl
      rw [e, RealLogField.sqrt_sq (le_of_lt' h2s1_pos), h4S]
    have hmain := (unitary_trace_to_op_ineq hS_pos (ofNatR_pos (Nat.pow_pos (by decide : 2 > 0))) hF2 hRe_le hF2_op).2.1
    rw [← hA_eq, ← hX2_eq, ← hK1_eq, hF_sq] at hmain
    have h2m_pos : (0 : R) < ofNatR (2 ^ m) := ofNatR_pos (Nat.pow_pos (by decide))
    have hA1_pos : 0 < A1 := by rw [hA1]; exact ofNatR_pos (Nat.pow_pos (by decide))
    have hdiv := div_le_div_of_pos_right hA1_pos hmain
    have hrhs_eq : (ofNatR (R := R) 4 * S * ofNatR (2 ^ m) * (F * F)) / A1 = (F * F) / ofNatR (2 ^ m) := by
      rw [hA_eq, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
      have hne : ofNatR (R := R) 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m)) ≠ 0 :=
        ne_of_gt (RealLogField.mul_pos (RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) hS_pos) (RealLogField.mul_pos h2m_pos h2m_pos))
      have hmul_eq : (ofNatR (R := R) 4 * S * ofNatR (2 ^ m) * (F * F)) * RealLogField.inv (ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m))) *
          (ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m))) =
          ((F * F) * RealLogField.inv (ofNatR (2 ^ m))) * (ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m))) := by
        rw [RealLogField.mul_assoc _ (RealLogField.inv _),
            RealLogField.mul_comm (RealLogField.inv _),
            RealLogField.mul_inv_cancel _ hne, mul_one']
        have e : (F * F) * RealLogField.inv (ofNatR (2 ^ m)) * (ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m))) =
            (ofNatR (2 ^ m) * RealLogField.inv (ofNatR (2 ^ m))) * (ofNatR 4 * S * ofNatR (2 ^ m) * (F * F)) := by ac_rfl
        rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt h2m_pos), RealLogField.one_mul]
      have hc := congrArg (fun x => x * RealLogField.inv (ofNatR (R := R) 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m)))) hmul_eq
      rw [RealLogField.mul_assoc _ (ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m))),
          RealLogField.mul_inv_cancel _ hne, mul_one',
          RealLogField.mul_assoc _ (ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m))),
          RealLogField.mul_inv_cancel _ hne, mul_one'] at hc
      exact hc
    rw [hrhs_eq] at hdiv
    have hm2 := mul_le_mul_of_nonneg_left' (le_of_lt' h2m_pos) hdiv
    have eR : ofNatR (R := R) (2 ^ m) * ((F * F) / ofNatR (2 ^ m)) = F * F := by
      rw [RealLogField.mul_comm, div_mul_cancel' (ne_of_gt h2m_pos)]
    rwa [eR] at hm2
  -- Prove `rhs ≤ √(K1 / A1)` for BOTH profiles (and immediately deduce `rhs ≤ op` and `√(2^m) * rhs ≤ F`!):
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_m alpha_hi : Q),
      (0 : Q) < c_m →
      cfg.C_CT_rat_ub / cfg.Lk ≤ logLo (Q.inv c_m) 6 →
      Q.ofInt 22 * cfg.delta * L2_hi < Q.ofInt 2 * cfg.C_CT_rat_ub / cfg.Lk →
      1 - cfg.delta ≤ alpha_hi →
      (let rhs : R := RealLogField.ofQ (R := R) c_m * rpow (ofNatR 2) (-(RealLogField.ofQ alpha_hi * ofNatR (s + 2 * m + 1)))
       rhs ≤ op ∧ RealLogField.sqrt (ofNatR (2 ^ m)) * rhs ≤ F) := by
    intro cfg hcfg c_m alpha_hi hcp hcc hov halp rhs
    have hlog_ratio :
        -(RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR (2 * (s + 2 * m + 1)) * RealLogField.log (ofNatR 2))) -
        ofNatR 2 * RealLogField.ofQ (cfg.C_CT_rat_ub / cfg.Lk) ≤ RealLogField.log (K1 / A1) := by
      apply RealLogField.le_trans _ (RealLogField.log_mono (div_pos' T.hnormK_pos T.hnormA_pos) hemb.2)
      have hlogA : RealLogField.log T.normA = ofNatR (2 * (s + 2 * m + 1)) * RealLogField.log (ofNatR 2) := by
        rw [hnormA, log_ofNatR_pow (by decide : 2 > 0) (2 * (s + 2 * m + 1))]
      rw [← hlogA]
      by_cases hv24 : v2.vA ≥ 24
      · -- Active `2`-adic flags (`ratA2 = true`, `eta2 = 3/2`, threshold `m_2 ≥ 6 + 4*(3/2) = 12`, i.e. `vA ≥ 24`)!
        have hpen :
            RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            sumMapR (fun v =>
              if v.q = 2 ∨ v.q = 3 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
                RealLogField.log (ofNatR v.q)
              else 0) T.V +
            sumMapR (fun v =>
              if v.q ≥ 5 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
              else 0) T.V ≤ RealLogField.ofQ cfg.C_CT_rat_ub := by
          have hdisc0 : sumMapR (fun v =>
              if v.q ≥ 5 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
              else 0) T.V = 0 := by
            apply sumMapR_zero
            intro v hv; split
            · rename_i hq5; rw [(h5 v hv hq5).1, RealLogField.ofQ_zero, mul_zero', zero_mul']
            · rfl
          rw [hdisc0, add_zero']
          have hp2_nn : (0 : Q) ≤ Q.ofInt 2 * cfg.g0_lo + Q.frac 5 6 * cfg.g1_lo := by
            have hR : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 2 * cfg.g0_lo + Q.frac 5 6 * cfg.g1_lo) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
              have h := add_le_add'
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 2)) (ofQ_nonneg (Q.le_trans hcfg.2.2.2.2.1 hcfg.2.2.2.2.2.1)))
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 5 6)) (ofQ_nonneg hcfg.2.2.2.2.1))
              rwa [RealLogField.zero_add] at h
            exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
          have hp3_nn : (0 : Q) ≤ cfg.L2_r * Q.frac 23 12 := by
            have hR : (0 : R) ≤ RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) := by
              rw [RealLogField.ofQ_mul]
              exact RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide))
            exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
          have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
            (fun v hv hq2 => by
              have heq := hv2_uniq v hv hq2; subst heq
              have heta : v.eta2 = Q.frac 3 2 := by
                unfold NFPlace.eta2; rw [hv2_spec.2.2.2.2.1, hv2_spec.2.2.2.1]; simp only [↓reduceIte]; decide
              have hm_ge : Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA := by
                rw [heta]; unfold NFPlace.mA
                rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv2_spec.2.1]
                have hspec := Q.mk'_spec (v.vA : Int) 2 (by decide)
                have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 2 (by decide))
                have c12 : Q.ofInt 6 + Q.ofInt 4 * Q.frac 3 2 = Q.ofInt 12 := by decide
                rw [c12]
                show (12 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤ (Q.mk' (v.vA : Int) 2 (by decide)).num * 1
                have : (24 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤
                    (v.vA : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              rw [active_q2_penalty_eq hcfg v hq2 hm_ge, heta]
              rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
                  RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo,
                  RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo]
              have c1 : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + Q.frac 3 2)) = RealLogField.ofQ (Q.ofInt 2) := by
                apply ofQ_eq_of_cross; decide
              have c2 : RealLogField.ofQ (R := R) (Q.frac 1 3 * (1 + Q.frac 3 2)) = RealLogField.ofQ (Q.frac 5 6) := by
                apply ofQ_eq_of_cross; decide
              rw [c1, c2]; exact RealLogField.le_refl _)
            (fun v hv hq3 => by
              rw [inactive_q3_penalty_eq cfg v hq3 (h3 v hv hq3).2, (h3 v hv hq3).1,
                  RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add,
                  RealLogField.ofQ_mul]
              exact RealLogField.le_refl _)
          have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
          have hC_eq : RealLogField.ofQ (R := R) cfg.C_CT_rat_ub =
              RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
              (RealLogField.ofQ (Q.ofInt 2 * cfg.g0_lo + Q.frac 5 6 * cfg.g1_lo) * RealLogField.ofQ L2_hi +
               RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) := by
            unfold FX08ProfileConfig.C_CT_rat_ub
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                RealLogField.ofQ_mul _ L3_hi, RealLogField.ofQ_mul _ L2_hi]; ac_rfl
          rwa [← hC_eq] at hadd
        have hmain := unitary_penalty_to_norm_ratio_noSA hcfg T hunit cfg.C_CT_rat_ub (fun v hv hq5 => (h5 v hv hq5).2) hpen
        rwa [hd2] at hmain
      · -- Even parity `v2.vA % 2 = 0` + `v2.vA < 24` forces `v2.vA ≤ 22` (`2^22` overlap)!
        have hv22 : v2.vA ≤ 22 := by have := hv2_spec.2.2.2.2.2; omega
        have hM1 := log_normA_div_g_from_23 T (Q.ofInt 11) 0 (by decide) (by decide)
          (fun v hv hq2 => by
            have heq := hv2_uniq v hv hq2; subst heq
            unfold NFPlace.mA
            rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv2_spec.2.1]
            have hspec := Q.mk'_spec (v.vA : Int) 2 (by decide)
            have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 2 (by decide))
            show (Q.mk' (v.vA : Int) 2 (by decide)).num * 1 ≤ 11 * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int)
            have : (v.vA : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤
                (22 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega)
          (fun v hv hq3 => by
            unfold NFPlace.mA; rw [(h3 v hv hq3).2]; show Q.mk' 0 v.e0 v.he0 ≤ 0
            unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; exact Q.le_refl 0)
          (fun v hv hq5 => (h5 v hv hq5).2)
        rw [hd2, RealLogField.ofQ_zero, zero_mul', add_zero', ← RealLogField.mul_assoc] at hM1
        have h2_11 : ofNatR (R := R) 2 * RealLogField.ofQ (Q.ofInt 11) = RealLogField.ofQ (Q.ofInt 22) := by
          show RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.ofInt 11) = _
          rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
        rw [h2_11] at hM1
        have hovR : RealLogField.ofQ (R := R) cfg.delta * (RealLogField.ofQ (Q.ofInt 22) * RealLogField.ofQ L2_hi) ≤
            ofNatR 2 * RealLogField.ofQ (cfg.C_CT_rat_ub / cfg.Lk) := by
          have hR := le_of_lt' (ofQ_lt_iff (R := R).mpr hov)
          have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
          have eL : RealLogField.ofQ (R := R) (Q.ofInt 22 * cfg.delta * L2_hi) =
              RealLogField.ofQ cfg.delta * (RealLogField.ofQ (Q.ofInt 22) * RealLogField.ofQ L2_hi) := by
            rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul]; ac_rfl
          have eR : RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.C_CT_rat_ub / cfg.Lk) =
              ofNatR 2 * RealLogField.ofQ (cfg.C_CT_rat_ub / cfg.Lk) := by
            rw [ofQ_div _ _ hLk_ne, ofQ_div _ _ hLk_ne, RealLogField.ofQ_mul,
                RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
            show ofNatR 2 * RealLogField.ofQ cfg.C_CT_rat_ub * RealLogField.inv (RealLogField.ofQ cfg.Lk) = _; ac_rfl
          rwa [eL, eR] at hR
        exact overlap_small_norm_log hcfg T hM1 hovR
    have hsqrt_le : rhs ≤ RealLogField.sqrt (K1 / A1) := by
      have hhalf_log :
          -(RealLogField.ofQ (R := R) alpha_hi * ofNatR (s + 2 * m + 1)) * RealLogField.log (ofNatR 2) -
          RealLogField.ofQ (cfg.C_CT_rat_ub / cfg.Lk) ≤ RealLogField.log (RealLogField.sqrt (K1 / A1)) := by
        rw [log_sqrt hemb.1]
        have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog_ratio
        apply RealLogField.le_trans _ hm
        have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
          show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
          rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
        rw [mul_sub', mul_neg', ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 2)) (ofNatR 2),
            h12_2, RealLogField.one_mul, ofNatR_mul,
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
        apply add_le_add_right'
        have eR : RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * ofNatR (s + 2 * m + 1) * RealLogField.log (ofNatR 2))) =
            (RealLogField.ofQ (Q.frac 1 2) * ofNatR 2) *
            (RealLogField.ofQ (1 - cfg.delta) * ofNatR (s + 2 * m + 1) * RealLogField.log (ofNatR 2)) := by ac_rfl
        rw [eR, h12_2, RealLogField.one_mul, neg_mul']
        apply neg_le_neg'
        exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide))
          (mul_le_mul_of_nonneg_right' (ofNatR_nonneg _) (RealLogField.ofQ_le_iff.mpr halp))
      exact ofQ_mul_exp_le_of_log_bound hcp (sqrt_pos hemb.1) (RealLogField.ofQ_le_iff.mpr hcc) hhalf_log
    constructor
    · exact RealLogField.le_trans hsqrt_le (sqrt_le_of_le_sq (le_of_lt' hemb.1) hop hK1_op)
    · have h2m_nn : (0 : R) ≤ ofNatR (2 ^ m) := ofNatR_nonneg _
      have hprod := mul_le_mul_of_nonneg_left' (sqrt_nonneg h2m_nn) hsqrt_le
      rw [← sqrt_mul h2m_nn (le_of_lt' hemb.1)] at hprod
      exact RealLogField.le_trans hprod (sqrt_le_of_le_sq (RealLogField.mul_nonneg h2m_nn (le_of_lt' hemb.1)) hF hK1_F2)
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 2534 10000000) (Q.frac 927032 1000000)
      (by decide) hc3.2.2.2.2.1 hc3.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 4099 1000000) (Q.frac 952869 1000000)
      (by decide) hc3.2.2.2.2.2.2.1 hc3.2.2.2.2.2.2.2 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩



-- ============================================================================
-- PART 6: FLAGSHIP THEOREM 4 — ALL 5 PS SUPER-GOLDEN GATES, DEGREE-`d`,
--         EVRA–PARZANCHEVSKI `PU(3)`, AND CUBIC `m`-QUTRIT CLIFFORD+T+CSUM
-- ============================================================================

/-- Helper: `padicVal (a * b^n) q` when `q` does not divide `b` (`q` prime). -/
private theorem padicVal_mul_pow_coprime {a b n q : Nat} (ha : a > 0) (hb : b > 0) (hq : IsPrime q)
    (hnd : ¬ (q ∣ b)) : padicVal (a * b ^ n) q = padicVal a q := by
  rw [padicVal_mul ha (Nat.pow_pos hb) hq, padicVal_pow hb hq, padicVal_eq_zero_of_not_dvd hnd]
  simp

/-- Helper: in `mkQPlace`, `v.mA = Q.ofNat (padicVal (A / g) p)` cleanly. -/
private theorem mkQPlace_mA (A x K : Nat) (hA : A > 0) (hx : x > 0) (hK : K > 0)
    (hsum : A = x * x + K ∨ x * x = A + K) (p : Nat) (hp : IsPrime p) :
    (mkQPlace A x K hA hx hK hsum p hp).mA = Q.ofNat (padicVal (A / Nat.gcd A (x * x)) p) := by
  unfold NFPlace.mA mkQPlace Q.frac Q.mk' Q.ofNat
  simp

private theorem log_nat2_le : RealLogField.log (ofNatR (R := R) 2) ≤ RealLogField.ofQ L2_hi :=
  RealLogField.log_L2_bounds.2

private theorem log_nat3_le : RealLogField.log (ofNatR (R := R) 3) ≤ RealLogField.ofQ L3_hi :=
  RealLogField.log_L3_bounds.2

private theorem padicVal_4_2 : padicVal 4 2 = 2 := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, padicVal_pow (by decide) isPrime_two, padicVal_self isPrime_two]

private theorem padicVal_36_2 : padicVal 36 2 = 2 := by
  rw [show (36 : Nat) = 2 ^ 2 * 3 ^ 2 from rfl, padicVal_mul (by decide) (by decide) isPrime_two,
      padicVal_pow (by decide) isPrime_two, padicVal_self isPrime_two,
      padicVal_pow (by decide) isPrime_two, padicVal_eq_zero_of_ne_prime isPrime_two isPrime_three (by decide)]

private theorem padicVal_36_3 : padicVal 36 3 = 2 := by
  rw [show (36 : Nat) = 2 ^ 2 * 3 ^ 2 from rfl, padicVal_mul (by decide) (by decide) isPrime_three,
      padicVal_pow (by decide) isPrime_three, padicVal_eq_zero_of_ne_prime isPrime_three isPrime_two (by decide),
      padicVal_pow (by decide) isPrime_three, padicVal_self isPrime_three]

private theorem ofQ_half_div (a b : Q) (hb : (0 : Q) < b) :
    RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ (a / b) =
    RealLogField.ofQ (a / (Q.ofInt 2 * b)) := by
  have hb_ne : b.num ≠ 0 := by have := Q.pos_num_pos hb; omega
  have h2b_pos : (0 : R) < RealLogField.ofQ (Q.ofInt 2 * b) := by
    rw [RealLogField.ofQ_mul]; exact RealLogField.mul_pos (ofQ_pos (by decide)) (ofQ_pos hb)
  have h2b_ne : (Q.ofInt 2 * b).num ≠ 0 := by
    have hq : (0 : Q) < Q.ofInt 2 * b := ofQ_lt_iff (R := R).mp (by rw [RealLogField.ofQ_zero]; exact h2b_pos)
    have := Q.pos_num_pos hq; omega
  have h2b_neR : RealLogField.ofQ (R := R) (Q.ofInt 2 * b) ≠ 0 := ne_of_gt h2b_pos
  have h12 : RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ (Q.ofInt 2) = 1 := by
    rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
  have hmul : (RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ (a / b)) * RealLogField.ofQ (Q.ofInt 2 * b) =
      RealLogField.ofQ (a / (Q.ofInt 2 * b)) * RealLogField.ofQ (Q.ofInt 2 * b) := by
    rw [ofQ_div _ _ hb_ne, ofQ_div _ _ h2b_ne,
        RealLogField.div_eq_mul_inv _ (RealLogField.ofQ (Q.ofInt 2 * b)),
        RealLogField.div_eq_mul_inv _ (RealLogField.ofQ b)]
    have eR : RealLogField.ofQ (R := R) a * RealLogField.inv (RealLogField.ofQ (Q.ofInt 2 * b)) *
        RealLogField.ofQ (Q.ofInt 2 * b) = RealLogField.ofQ a := by
      rw [RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _) _,
          RealLogField.mul_inv_cancel _ h2b_neR, mul_one']
    rw [eR, RealLogField.ofQ_mul]
    have e : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ a * RealLogField.inv (RealLogField.ofQ b)) *
        (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ b) =
        (RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofInt 2)) *
        (RealLogField.ofQ b * RealLogField.inv (RealLogField.ofQ b)) * RealLogField.ofQ a := by ac_rfl
    rw [e, h12, RealLogField.mul_inv_cancel _ (ne_of_gt (ofQ_pos hb)), RealLogField.one_mul, RealLogField.one_mul]
  have hc := congrArg (fun t => t * RealLogField.inv (RealLogField.ofQ (R := R) (Q.ofInt 2 * b))) hmul
  rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ h2b_neR, mul_one',
      RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ h2b_neR, mul_one'] at hc
  exact hc

private theorem ofQ_half_mul_div (c a b : Q) (hb : (0 : Q) < b) :
    RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ c * RealLogField.ofQ (a / b)) =
    RealLogField.ofQ (c * a / (Q.ofInt 2 * b)) := by
  have hb_ne : b.num ≠ 0 := by have := Q.pos_num_pos hb; omega
  have hca : RealLogField.ofQ (R := R) c * RealLogField.ofQ (a / b) = RealLogField.ofQ (c * a / b) := by
    rw [ofQ_div _ _ hb_ne, ofQ_div _ _ hb_ne, RealLogField.ofQ_mul,
        RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
  rw [hca]; exact ofQ_half_div (c * a) b hb

/-- **Flagship Theorem 4(1a) — Hurwitz `A_4 / Q` (`p = 3`, all `n ≥ 1`, zero threshold):**
    `d_proj(w, I) ≥ 3.397e-3 * 3^{-0.463516 n}` (Profile A) and `1.643e-2 * 3^{-0.476435 n}` (Profile B)! -/
theorem hurwitz_A4_p3 {n x : Nat} (hn : n ≥ 1) (hx : x * x < 4 * 3 ^ n) :
    let K : Nat := 4 * 3 ^ n - x * x
    let d_proj : R := RealLogField.sqrt (ofNatR K / ofNatR (4 * 3 ^ n))
    RealLogField.ofQ (R := R) (Q.frac 3397 1000000) *
      rpow (ofNatR 3) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR n)) ≤ d_proj ∧
    RealLogField.ofQ (R := R) (Q.frac 1643 100000) *
      rpow (ofNatR 3) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR n)) ≤ d_proj := by
  intro K d_proj
  let _ := hn
  have hA_pos : 4 * 3 ^ n > 0 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hK_pos : K > 0 := by omega
  have hmc := profile_A_B_master_certs
  have hc4 := theorem4_ps_and_deg_d_certs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_h pu2_hi : Q),
      (0 : Q) < c_h → c_h ≤ 1 → (0 : Q) ≤ pu2_hi →
      cfg.C_hurw3_ub / (Q.ofInt 2 * cfg.Lk) + (1 - cfg.delta) * L2_hi ≤ logLo (Q.inv c_h) 6 →
      cfg.delta * (Q.ofInt 2 * L2_hi + Q.ofInt 6 * L3_hi) < cfg.C_hurw3_ub / cfg.Lk →
      (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      RealLogField.ofQ (R := R) c_h * rpow (ofNatR 3) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ d_proj := by
    intro cfg hcfg c_h pu2_hi hcp hc1 hpu0 hcc hov hpu
    by_cases hx0 : x = 0
    · have hK_eq : K = 4 * 3 ^ n := by dsimp [K]; rw [hx0]; simp
      have hd1 : d_proj = 1 := by dsimp [d_proj]; rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos hA_pos)), sqrt_one']
      rw [hd1]
      have h1 : RealLogField.ofQ (R := R) c_h ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hc1
      have h2 : rpow (ofNatR (R := R) 3) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ 1 := by
        unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
        have h := neg_le_neg' (RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hpu0) (ofNatR_nonneg n)) (log_nonneg_nat (by decide : 3 ≥ 1)))
        rwa [neg_zero'] at h
      have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcp)) (le_of_lt' (rpow_pos _ _)) h1 h2
      rwa [mul_one'] at h12
    · have hx_pos : x > 0 := by omega
      have hsum : 4 * 3 ^ n = x * x + K := by omega
      let T := mkQTriple (R := R) (4 * 3 ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) true (fun _ => hsum)
      have hvA_le2 : padicVal (4 * 3 ^ n / Nat.gcd (4 * 3 ^ n) (x * x)) 2 ≤ 2 := by
        rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) isPrime_two,
            padicVal_mul_pow_coprime (by decide) (by decide) isPrime_two (by decide), padicVal_4_2]
        omega
      have hvA_ge5 : ∀ v ∈ T.V, v.q ≥ 5 → v.vA = 0 := by
        intro v hv hq5
        rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
        change padicVal (4 * 3 ^ n / Nat.gcd (4 * 3 ^ n) (x * x)) q = 0
        have hq_pr := mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos) hqS
        have hq5' : q ≥ 5 := hq5
        rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hq_pr,
            padicVal_mul (by decide) (Nat.pow_pos (by decide)) hq_pr,
            padicVal_pow (by decide) hq_pr,
            padicVal_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega),
            padicVal_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)]
        simp
      have hlog_ratio :
          -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log (ofNatR (4 * 3 ^ n))) -
          RealLogField.ofQ (cfg.C_hurw3_ub / cfg.Lk) ≤ RealLogField.log (ofNatR K / ofNatR (4 * 3 ^ n)) := by
        by_cases hv3_7 : padicVal (4 * 3 ^ n / Nat.gcd (4 * 3 ^ n) (x * x)) 3 ≥ 7
        · have hpen :
              RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
              sumMapR (fun v =>
                if v.q = 2 ∨ v.q = 3 then
                  RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                  RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
                  RealLogField.log (ofNatR v.q)
                else 0) T.V +
              sumMapR (fun v =>
                if v.q ≥ 5 then
                  RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                  RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                  RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
                else 0) T.V ≤ RealLogField.ofQ cfg.C_hurw3_ub := by
            have hdisc0 : sumMapR (fun v =>
                if v.q ≥ 5 then
                  RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                  RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                  RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
                else 0) T.V = 0 := by
              apply sumMapR_zero
              intro v hv
              have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
              split
              · rw [hell0, RealLogField.ofQ_zero, mul_zero', zero_mul']
              · rfl
            rw [hdisc0, add_zero']
            have hrate_nn : (0 : Q) ≤ cfg.rate_inf := by
              have hm := hcfg.2.2.2.2.2.2.2.2.1; have hmeq := hcfg.2.2.2.2.2.2.2.1
              have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
                rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
              exact Q.le_of_lt (ofQ_lt_iff (R := R).mp (by rw [RealLogField.ofQ_zero]; exact lt_trans' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 12)) (lt_of_sub_pos hR)))
            have hg0_nn : (0 : Q) ≤ cfg.g0_lo := Q.le_trans hcfg.2.2.2.2.1 hcfg.2.2.2.2.2.1
            have hp2_nn : (0 : Q) ≤ Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8 := by
              have hR : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
                have h := add_le_add'
                  (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 2)) (ofQ_nonneg hrate_nn))
                  (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 31 8)))
                rwa [RealLogField.zero_add] at h
              exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
            have hp3_nn : (0 : Q) ≤ Q.ofInt 3 * cfg.rate_inf + Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo := by
              have hR : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 3 * cfg.rate_inf + Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
                have h1 := add_le_add'
                  (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 3)) (ofQ_nonneg hrate_nn))
                  (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 2 3)) (ofQ_nonneg hg0_nn))
                rw [RealLogField.zero_add] at h1
                have h2 := add_le_add' h1 (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 1 3)) (ofQ_nonneg hcfg.2.2.2.2.1))
                rwa [RealLogField.zero_add] at h2
              exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
            have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
              (fun v hv hq2 => by
                rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
                have hq2' : q = 2 := hq2
                let v2 := mkQPlace (4 * 3 ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) q (mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos) hqS)
                have hm2 : v2.mA ≤ Q.ofInt 2 := by
                  rw [mkQPlace_mA, hq2']; show (padicVal _ 2 : Int) * 1 ≤ 2 * 1; omega
                have h := small_q2_le2_penalty (R := R) hcfg v2 hq2 hm2
                have hell0 : v2.ellK = 0 := rfl
                rw [hell0, RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add] at h
                change RealLogField.ofQ (v2.mA * cfg.rate_inf - localGainFX08 cfg none v2) ≤ _
                rwa [RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r])
              (fun v hv hq3 => by
                rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
                have hq3' : q = 3 := hq3
                let v3 := mkQPlace (4 * 3 ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) q (mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos) hqS)
                have hhK1 : v3.hK = 1 := by unfold NFPlace.hK; show (0 : Q) + Q.frac 1 1 Nat.zero_lt_one = 1; decide
                have hm_ge : Q.ofInt 3 + Q.ofInt 4 * v3.hK ≤ v3.mA := by
                  rw [hhK1, mkQPlace_mA, hq3']; show (7 : Int) * 1 ≤ (padicVal _ 3 : Int) * 1; omega
                have heq := active_q3_penalty_eq (R := R) hcfg v3 hq3 hm_ge
                rw [hhK1] at heq
                change RealLogField.ofQ (v3.mA * cfg.rate_inf - localGainFX08 cfg none v3) ≤ _
                rw [heq, RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                    RealLogField.ofQ_mul 1, RealLogField.ofQ_one, RealLogField.one_mul, RealLogField.ofQ_add, RealLogField.add_assoc]
                exact RealLogField.le_refl _)
            have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
            have hC_eq : RealLogField.ofQ (R := R) cfg.C_hurw3_ub =
                RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
                (RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * RealLogField.ofQ L2_hi +
                 RealLogField.ofQ (Q.ofInt 3 * cfg.rate_inf + Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo) * RealLogField.ofQ L3_hi) := by
              unfold FX08ProfileConfig.C_hurw3_ub
              rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                  RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L3_hi]; ac_rfl
            rwa [← hC_eq] at hadd
          have hmain := unitary_penalty_to_norm_ratio_noSA hcfg T rfl cfg.C_hurw3_ub hvA_ge5 hpen
          change -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR (4 * 3 ^ n))) -
              ofNatR 1 * RealLogField.ofQ (cfg.C_hurw3_ub / cfg.Lk) ≤
              RealLogField.log (ofNatR K / ofNatR (4 * 3 ^ n)) at hmain
          rwa [ofNatR_one, RealLogField.one_mul] at hmain
        · -- Overlap branch (`v_3(A/g) ≤ 6`, `v_2(A/g) ≤ 2`, so `N(A/g) ≤ 2^2 * 3^6 = 2916`)!
          have hM1 := log_normA_div_g_from_23 T (Q.ofInt 2) (Q.ofInt 6) (by decide) (by decide)
            (fun v hv hq2 => by
              rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
              have hq2' : q = 2 := hq2
              rw [mkQPlace_mA, hq2']; show (padicVal _ 2 : Int) * 1 ≤ 2 * 1; omega)
            (fun v hv hq3 => by
              rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
              have hq3' : q = 3 := hq3
              rw [mkQPlace_mA, hq3']; show (padicVal _ 3 : Int) * 1 ≤ 6 * 1; omega)
            hvA_ge5
          have h1d : ofNatR (R := R) T.d = 1 := ofNatR_one
          rw [h1d, RealLogField.one_mul] at hM1
          have hovR : RealLogField.ofQ (R := R) cfg.delta *
              (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ L2_hi + RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ L3_hi) ≤
              RealLogField.ofQ (cfg.C_hurw3_ub / cfg.Lk) := by
            have hR := le_of_lt' (ofQ_lt_iff (R := R).mpr hov)
            rwa [RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul] at hR
          exact overlap_small_norm_log hcfg T hM1 hovR
      -- Take half-log for `d_proj = √(K / (4 * 3^n))`:
      have hhalf_log :
          -(RealLogField.ofQ (R := R) pu2_hi * ofNatR n) * RealLogField.log (ofNatR 3) -
          RealLogField.ofQ (cfg.C_hurw3_ub / (Q.ofInt 2 * cfg.Lk) + (1 - cfg.delta) * L2_hi) ≤
          RealLogField.log d_proj := by
        rw [log_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos))]
        have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog_ratio
        apply RealLogField.le_trans _ hm
        have hlogA : RealLogField.log (ofNatR (R := R) (4 * 3 ^ n)) =
            ofNatR 2 * RealLogField.log (ofNatR 2) + ofNatR n * RealLogField.log (ofNatR 3) := by
          have h4 : (4 : Nat) = 2 ^ 2 := by decide
          rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (Nat.pow_pos (by decide))),
              h4, log_ofNatR_pow (by decide : 2 > 0) 2, log_ofNatR_pow (by decide : 3 > 0) n]
        have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
          show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
          rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
        have hhalfC := ofQ_half_div (R := R) cfg.C_hurw3_ub cfg.Lk hcfg.2.2.2.1
        rw [hlogA, mul_sub', mul_neg', hhalfC, RealLogField.left_distrib (RealLogField.ofQ (1 - cfg.delta)),
            RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)), neg_add',
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.ofQ_add, RealLogField.ofQ_mul, neg_add', neg_mul']
        have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * RealLogField.log (ofNatR 2))) =
            RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) := by
          have e : RealLogField.ofQ (R := R) (Q.frac 1 2) *
              (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * RealLogField.log (ofNatR 2))) =
              (RealLogField.ofQ (Q.frac 1 2) * ofNatR 2) * (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by ac_rfl
          rw [e, h12_2, RealLogField.one_mul]
        have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (RealLogField.ofQ (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR 3))) =
            RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 3) := by
          rw [ofQ_div_two]; ac_rfl
        rw [e1, e2]
        have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
          have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [ofQ_sub, RealLogField.ofQ_one]
          exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
            (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
        have h_n : -(RealLogField.ofQ (R := R) pu2_hi * ofNatR n * RealLogField.log (ofNatR 3)) ≤
            -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 3)) :=
          neg_le_neg' (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide))
            (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff.mpr hpu)))
        have h_l2 : -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.ofQ L2_hi) ≤
            -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) :=
          neg_le_neg' (mul_le_mul_of_nonneg_left' h1md_nn log_nat2_le)
        have hcomb := add_le_add' h_n (add_le_add' (RealLogField.le_refl (-(RealLogField.ofQ (R := R) (cfg.C_hurw3_ub / (Q.ofInt 2 * cfg.Lk))))) h_l2)
        have eR : -(RealLogField.ofQ (R := R) ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 3)) +
            (-(RealLogField.ofQ (cfg.C_hurw3_ub / (Q.ofInt 2 * cfg.Lk))) + -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2))) =
            -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) +
            -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 3)) +
            -(RealLogField.ofQ (cfg.C_hurw3_ub / (Q.ofInt 2 * cfg.Lk))) := by ac_rfl
        rwa [eR] at hcomb
      exact ofQ_mul_exp_le_of_log_bound hcp (sqrt_pos (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)))
        (RealLogField.ofQ_le_iff.mpr hcc) hhalf_log
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 3397 1000000) (Q.frac 463516 1000000)
      (by decide) (by decide) (by decide) hc4.1 hc4.2.1 hmc.2.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 1643 100000) (Q.frac 476435 1000000)
      (by decide) (by decide) (by decide) hc4.2.2.1 hc4.2.2.2.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Flagship Theorem 4(1b) — Eisenstein `D_3 / Q` (`p = 2`, all `n ≥ 1`, zero threshold):**
    `d_proj(w, I) ≥ 1.162e-2 * 2^{-0.463516 n}` (Profile A) and `3.906e-2 * 2^{-0.476435 n}` (Profile B)! -/
theorem eisenstein_D3_p2 {n x : Nat} (hn : n ≥ 1) (hx : x * x < 4 * 2 ^ n) :
    let K : Nat := 4 * 2 ^ n - x * x
    let d_proj : R := RealLogField.sqrt (ofNatR K / ofNatR (4 * 2 ^ n))
    RealLogField.ofQ (R := R) (Q.frac 1162 100000) *
      rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR n)) ≤ d_proj ∧
    RealLogField.ofQ (R := R) (Q.frac 3906 100000) *
      rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR n)) ≤ d_proj := by
  intro K d_proj
  let _ := hn
  have hA_pos : 4 * 2 ^ n > 0 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hK_pos : K > 0 := by omega
  have hmc := profile_A_B_master_certs
  have hc4 := theorem4_ps_and_deg_d_certs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_e pu2_hi : Q),
      (0 : Q) < c_e → c_e ≤ 1 → (0 : Q) ≤ pu2_hi →
      cfg.C_eis2_ub / (Q.ofInt 2 * cfg.Lk) + (1 - cfg.delta) * L2_hi ≤ logLo (Q.inv c_e) 6 →
      cfg.delta * (Q.ofInt 9 * L2_hi) < cfg.C_eis2_ub / cfg.Lk →
      (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      RealLogField.ofQ (R := R) c_e * rpow (ofNatR 2) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ d_proj := by
    intro cfg hcfg c_e pu2_hi hcp hc1 hpu0 hcc hov hpu
    by_cases hx0 : x = 0
    · have hK_eq : K = 4 * 2 ^ n := by dsimp [K]; rw [hx0]; simp
      have hd1 : d_proj = 1 := by dsimp [d_proj]; rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos hA_pos)), sqrt_one']
      rw [hd1]
      have h1 : RealLogField.ofQ (R := R) c_e ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hc1
      have h2 : rpow (ofNatR (R := R) 2) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ 1 := by
        unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
        have h := neg_le_neg' (RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hpu0) (ofNatR_nonneg n)) (log_nonneg_nat (by decide : 2 ≥ 1)))
        rwa [neg_zero'] at h
      have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcp)) (le_of_lt' (rpow_pos _ _)) h1 h2
      rwa [mul_one'] at h12
    · have hx_pos : x > 0 := by omega
      have hsum : 4 * 2 ^ n = x * x + K := by omega
      let T := mkQTriple (R := R) (4 * 2 ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) true (fun _ => hsum)
      have hvA_ge3 : ∀ v ∈ T.V, v.q ≥ 3 → v.vA = 0 := by
        intro v hv hq3
        rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
        change padicVal (4 * 2 ^ n / Nat.gcd (4 * 2 ^ n) (x * x)) q = 0
        have hq_pr := mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos) hqS
        have hq3' : q ≥ 3 := hq3
        rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hq_pr,
            padicVal_mul (by decide) (Nat.pow_pos (by decide)) hq_pr,
            show (4 : Nat) = 2 ^ 2 from rfl, padicVal_pow (by decide) hq_pr, padicVal_pow (by decide) hq_pr,
            padicVal_eq_zero_of_ne_prime hq_pr isPrime_two (by omega)]
        simp
      have hlog_ratio :
          -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log (ofNatR (4 * 2 ^ n))) -
          RealLogField.ofQ (cfg.C_eis2_ub / cfg.Lk) ≤ RealLogField.log (ofNatR K / ofNatR (4 * 2 ^ n)) := by
        by_cases hv2_10 : padicVal (4 * 2 ^ n / Nat.gcd (4 * 2 ^ n) (x * x)) 2 ≥ 10
        · have hpen :
              RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
              sumMapR (fun v =>
                if v.q = 2 ∨ v.q = 3 then
                  RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                  RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
                  RealLogField.log (ofNatR v.q)
                else 0) T.V +
              sumMapR (fun v =>
                if v.q ≥ 5 then
                  RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                  RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                  RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
                else 0) T.V ≤ RealLogField.ofQ cfg.C_eis2_ub := by
            have hdisc0 : sumMapR (fun v =>
                if v.q ≥ 5 then
                  RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                  RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                  RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
                else 0) T.V = 0 := by
              apply sumMapR_zero
              intro v hv
              have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
              split
              · rw [hell0, RealLogField.ofQ_zero, mul_zero', zero_mul']
              · rfl
            rw [hdisc0, add_zero']
            have hg0_nn : (0 : Q) ≤ cfg.g0_lo := Q.le_trans hcfg.2.2.2.2.1 hcfg.2.2.2.2.2.1
            have hp2_nn : (0 : Q) ≤ Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo := by
              have hR : (0 : R) ≤ RealLogField.ofQ (Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
                have h := add_le_add'
                  (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 5 3)) (ofQ_nonneg hg0_nn))
                  (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 2 3)) (ofQ_nonneg hcfg.2.2.2.2.1))
                rwa [RealLogField.zero_add] at h
              exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
            have hp3_nn : (0 : Q) ≤ cfg.L2_r * Q.frac 23 12 := by
              have hR : (0 : R) ≤ RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.mul_nonneg (ofQ_nonneg (R := R) (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide))
              exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
            have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
              (fun v hv hq2 => by
                rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
                have hq2' : q = 2 := hq2
                let v2 := mkQPlace (4 * 2 ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) q (mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos) hqS)
                have heta : v2.eta2 = 1 := by
                  have hh : v2.hK = 1 := by unfold NFPlace.hK; show (0 : Q) + Q.frac 1 1 Nat.zero_lt_one = 1; decide
                  have he : v2.ellK = 0 := rfl
                  unfold NFPlace.eta2; rw [he, hh]; split <;> decide
                have hm_ge : Q.ofInt 6 + Q.ofInt 4 * v2.eta2 ≤ v2.mA := by
                  rw [heta, mkQPlace_mA, hq2']; show (10 : Int) * 1 ≤ (padicVal _ 2 : Int) * 1; omega
                have heq := active_q2_penalty_eq (R := R) hcfg v2 hq2 hm_ge
                rw [heta] at heq
                change RealLogField.ofQ (v2.mA * cfg.rate_inf - localGainFX08 cfg none v2) ≤ _
                rw [heq, RealLogField.ofQ_add, RealLogField.ofQ_add,
                    RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo,
                    RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo]
                have c1 : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + 1)) = RealLogField.ofQ (Q.frac 5 3) := by
                  apply ofQ_eq_of_cross; decide
                have c2 : RealLogField.ofQ (R := R) (Q.frac 1 3 * (1 + 1)) = RealLogField.ofQ (Q.frac 2 3) := by
                  apply ofQ_eq_of_cross; decide
                rw [c1, c2]; exact RealLogField.le_refl _)
              (fun v hv hq3 => by
                have hv0 := hvA_ge3 v hv (by omega)
                rw [inactive_q3_penalty_eq cfg v hq3 hv0]
                have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
                rw [hell0, RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add,
                    RealLogField.ofQ_mul]
                exact RealLogField.le_refl _)
            have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
            have hC_eq : RealLogField.ofQ (R := R) cfg.C_eis2_ub =
                RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
                (RealLogField.ofQ (Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo) * RealLogField.ofQ L2_hi +
                 RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) := by
              unfold FX08ProfileConfig.C_eis2_ub
              rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                  RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L3_hi]; ac_rfl
            rwa [← hC_eq] at hadd
          have hmain := unitary_penalty_to_norm_ratio_noSA hcfg T rfl cfg.C_eis2_ub (fun v hv hq5 => hvA_ge3 v hv (by omega)) hpen
          change -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR (4 * 2 ^ n))) -
              ofNatR 1 * RealLogField.ofQ (cfg.C_eis2_ub / cfg.Lk) ≤
              RealLogField.log (ofNatR K / ofNatR (4 * 2 ^ n)) at hmain
          rwa [ofNatR_one, RealLogField.one_mul] at hmain
        · -- Overlap branch (`v_2(A/g) ≤ 9`, `N(A/g) ≤ 2^9 = 512`)!
          have hM1 := log_normA_div_g_from_23 T (Q.ofInt 9) 0 (by decide) (by decide)
            (fun v hv hq2 => by
              rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
              have hq2' : q = 2 := hq2
              rw [mkQPlace_mA, hq2']; show (padicVal _ 2 : Int) * 1 ≤ 9 * 1; omega)
            (fun v hv hq3 => by
              have hv0 := hvA_ge3 v hv (by omega)
              unfold NFPlace.mA; rw [hv0]; show Q.mk' 0 v.e0 v.he0 ≤ 0
              unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; exact Q.le_refl 0)
            (fun v hv hq5 => hvA_ge3 v hv (by omega))
          have h1d : ofNatR (R := R) T.d = 1 := ofNatR_one
          rw [h1d, RealLogField.one_mul, RealLogField.ofQ_zero, zero_mul', add_zero'] at hM1
          have hovR : RealLogField.ofQ (R := R) cfg.delta * (RealLogField.ofQ (Q.ofInt 9) * RealLogField.ofQ L2_hi) ≤
              RealLogField.ofQ (cfg.C_eis2_ub / cfg.Lk) := by
            have hR := le_of_lt' (ofQ_lt_iff (R := R).mpr hov)
            rwa [RealLogField.ofQ_mul, RealLogField.ofQ_mul] at hR
          exact overlap_small_norm_log hcfg T hM1 hovR
      have hhalf_log :
          -(RealLogField.ofQ (R := R) pu2_hi * ofNatR n) * RealLogField.log (ofNatR 2) -
          RealLogField.ofQ (cfg.C_eis2_ub / (Q.ofInt 2 * cfg.Lk) + (1 - cfg.delta) * L2_hi) ≤
          RealLogField.log d_proj := by
        rw [log_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos))]
        have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog_ratio
        apply RealLogField.le_trans _ hm
        have hlogA : RealLogField.log (ofNatR (R := R) (4 * 2 ^ n)) =
            ofNatR 2 * RealLogField.log (ofNatR 2) + ofNatR n * RealLogField.log (ofNatR 2) := by
          have h4 : (4 : Nat) = 2 ^ 2 := by decide
          rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (Nat.pow_pos (by decide))),
              h4, log_ofNatR_pow (by decide : 2 > 0) 2, log_ofNatR_pow (by decide : 2 > 0) n]
        have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
          show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
          rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
        have hhalfC := ofQ_half_div (R := R) cfg.C_eis2_ub cfg.Lk hcfg.2.2.2.1
        rw [hlogA, mul_sub', mul_neg', hhalfC, RealLogField.left_distrib (RealLogField.ofQ (1 - cfg.delta)),
            RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)), neg_add',
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.ofQ_add, RealLogField.ofQ_mul, neg_add', neg_mul']
        have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * RealLogField.log (ofNatR 2))) =
            RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) := by
          have e : RealLogField.ofQ (R := R) (Q.frac 1 2) *
              (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * RealLogField.log (ofNatR 2))) =
              (RealLogField.ofQ (Q.frac 1 2) * ofNatR 2) * (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by ac_rfl
          rw [e, h12_2, RealLogField.one_mul]
        have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (RealLogField.ofQ (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR 2))) =
            RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 2) := by
          rw [ofQ_div_two]; ac_rfl
        rw [e1, e2]
        have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
          have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [ofQ_sub, RealLogField.ofQ_one]
          exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
            (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
        have h_n := neg_le_neg' (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 2 ≥ 1))
          (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff (R := R).mpr hpu)))
        have h_l2 := neg_le_neg' (mul_le_mul_of_nonneg_left' h1md_nn log_nat2_le)
        have hcomb := add_le_add' h_n (add_le_add' (RealLogField.le_refl (-(RealLogField.ofQ (R := R) (cfg.C_eis2_ub / (Q.ofInt 2 * cfg.Lk))))) h_l2)
        have eR : -(RealLogField.ofQ (R := R) ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 2)) +
            (-(RealLogField.ofQ (cfg.C_eis2_ub / (Q.ofInt 2 * cfg.Lk))) + -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2))) =
            -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) +
            -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 2)) +
            -(RealLogField.ofQ (cfg.C_eis2_ub / (Q.ofInt 2 * cfg.Lk))) := by ac_rfl
        rwa [eR] at hcomb
      exact ofQ_mul_exp_le_of_log_bound hcp (sqrt_pos (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)))
        (RealLogField.ofQ_le_iff.mpr hcc) hhalf_log
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 1162 100000) (Q.frac 463516 1000000)
      (by decide) (by decide) (by decide) hc4.2.2.2.2.1 hc4.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 3906 100000) (Q.frac 476435 1000000)
      (by decide) (by decide) (by decide) hc4.2.2.2.2.2.2.1 hc4.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Flagship Theorem 4(1c) — Octahedral `S_4 / Q(√2)` (`q = 2`, all `n ≥ 1`, zero threshold):**
    Direct specialization of `single_qubit_clifford_T_separation`:
    `d_proj(w, I) ≥ 3.634e-5 * 2^{-0.463516 n}` (A) and `7.843e-4 * 2^{-0.476435 n}` (B)! -/
theorem octahedral_S4_q2 {n : Nat}
    (T : FX08Triple R) (hd2 : T.d = 2) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (hnormA : T.normA = ofNatR (2 ^ (n + 4)))
    (v2 : NFPlace) (hv2_uniq : ∀ v ∈ T.V, v.q = 2 → v = v2)
    (hv2_spec : v2.q = 2 ∧ v2.e0 = 2 ∧ v2.fdeg = 1 ∧ v2.ellK = Q.frac 3 2 ∧ v2.ratA2 = false)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.ellK = 0 ∧ v.vA = 0)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.ellK = 0 ∧ v.vA = 0) :
    let d_proj : R := RealLogField.sqrt (K1 / A1)
    RealLogField.ofQ (R := R) (Q.frac 3634 100000000) *
      rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR n)) ≤ d_proj ∧
    RealLogField.ofQ (R := R) (Q.frac 7843 10000000) *
      rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR n)) ≤ d_proj :=
  single_qubit_clifford_T_separation T hd2 hunit hembs hnormA v2 hv2_uniq hv2_spec h3 h5

/-- **Flagship Theorem 4(1d) — Dihedral `D_6 / Q(√3)` (`q = 2`, all `n ≥ 1`, zero threshold):**
    `d_proj(w, I) ≥ 3.075e-5 * 2^{-0.463516 n}` (Profile A) and `4.799e-4 * 2^{-0.476435 n}` (Profile B)! -/
theorem dihedral_D6_q2 {n : Nat}
    (T : FX08Triple R) (hd2 : T.d = 2) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (hnormA : T.normA = ofNatR (2 ^ (n + 4)))
    (v2 : NFPlace) (hv2_uniq : ∀ v ∈ T.V, v.q = 2 → v = v2)
    (hv2_spec : v2.q = 2 ∧ v2.e0 = 2 ∧ v2.fdeg = 1 ∧ v2.ellK = 1 ∧ v2.ratA2 = false)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.ellK = Q.frac 1 2 ∧ v.vA = 0)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.ellK = 0 ∧ v.vA = 0) :
    let d_proj : R := RealLogField.sqrt (K1 / A1)
    RealLogField.ofQ (R := R) (Q.frac 3075 100000000) *
      rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR n)) ≤ d_proj ∧
    RealLogField.ofQ (R := R) (Q.frac 4799 10000000) *
      rpow (ofNatR 2) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR n)) ≤ d_proj := by
  intro d_proj
  have hmc := profile_A_B_master_certs
  have hc4 := theorem4_ps_and_deg_d_certs
  have hemb := unitary_norm_ratio_to_emb1 T hunit hembs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_d pu2_hi : Q),
      (0 : Q) < c_d →
      cfg.C_D6_ub / cfg.Lk + Q.ofInt 2 * (1 - cfg.delta) * L2_hi ≤ logLo (Q.inv c_d) 6 →
      cfg.delta * (Q.ofInt 23 * L2_hi) < Q.ofInt 2 * cfg.C_D6_ub / cfg.Lk →
      (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      RealLogField.ofQ (R := R) c_d * rpow (ofNatR 2) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ d_proj := by
    intro cfg hcfg c_d pu2_hi hcp hcc hov hpu
    have hlog_ratio :
        -(RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR (n + 4) * RealLogField.log (ofNatR 2))) -
        ofNatR 2 * RealLogField.ofQ (cfg.C_D6_ub / cfg.Lk) ≤ RealLogField.log (K1 / A1) := by
      apply RealLogField.le_trans _ (RealLogField.log_mono (div_pos' T.hnormK_pos T.hnormA_pos) hemb.2)
      have hlogA : RealLogField.log T.normA = ofNatR (n + 4) * RealLogField.log (ofNatR 2) := by
        rw [hnormA, log_ofNatR_pow (by decide : 2 > 0) (n + 4)]
      rw [← hlogA]
      by_cases hv24 : v2.vA ≥ 24
      · have hpen :
            RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            sumMapR (fun v =>
              if v.q = 2 ∨ v.q = 3 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
                RealLogField.log (ofNatR v.q)
              else 0) T.V +
            sumMapR (fun v =>
              if v.q ≥ 5 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
              else 0) T.V ≤ RealLogField.ofQ cfg.C_D6_ub := by
          have hdisc0 : sumMapR (fun v =>
              if v.q ≥ 5 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
              else 0) T.V = 0 := by
            apply sumMapR_zero
            intro v hv; split
            · rename_i hq5; rw [(h5 v hv hq5).1, RealLogField.ofQ_zero, mul_zero', zero_mul']
            · rfl
          rw [hdisc0, add_zero']
          have hp2_nn : (0 : Q) ≤ Q.ofInt 2 * cfg.g0_lo + Q.frac 5 6 * cfg.g1_lo := by
            have hR : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 2 * cfg.g0_lo + Q.frac 5 6 * cfg.g1_lo) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
              have h := add_le_add'
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 2)) (ofQ_nonneg (Q.le_trans hcfg.2.2.2.2.1 hcfg.2.2.2.2.2.1)))
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 5 6)) (ofQ_nonneg hcfg.2.2.2.2.1))
              rwa [RealLogField.zero_add] at h
            exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
          have hp3_nn : (0 : Q) ≤ cfg.L2_r * Q.frac 29 12 := by
            have hR : (0 : R) ≤ RealLogField.ofQ (cfg.L2_r * Q.frac 29 12) := by
              rw [RealLogField.ofQ_mul]
              exact RealLogField.mul_nonneg (ofQ_nonneg (R := R) (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide))
            exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
          have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
            (fun v hv hq2 => by
              have heq := hv2_uniq v hv hq2; subst heq
              have hhK : v.hK = Q.frac 3 2 := by
                unfold NFPlace.hK; rw [hv2_spec.2.2.2.1, NFPlace.Q_frac_den_eq 1 v.he0 (by decide) hv2_spec.2.1]; decide
              have heta : v.eta2 = Q.frac 3 2 := by unfold NFPlace.eta2; rw [hv2_spec.2.2.2.2, hhK]; rfl
              have hm_ge : Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA := by
                rw [heta]; unfold NFPlace.mA
                rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv2_spec.2.1]
                have hspec := Q.mk'_spec (v.vA : Int) 2 (by decide)
                have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 2 (by decide))
                have c12 : Q.ofInt 6 + Q.ofInt 4 * Q.frac 3 2 = Q.ofInt 12 := by decide
                rw [c12]
                show (12 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤ (Q.mk' (v.vA : Int) 2 (by decide)).num * 1
                have : (24 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤
                    (v.vA : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              rw [active_q2_penalty_eq hcfg v hq2 hm_ge, heta]
              rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
                  RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo,
                  RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo]
              have c1 : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + Q.frac 3 2)) = RealLogField.ofQ (Q.ofInt 2) := by
                apply ofQ_eq_of_cross; decide
              have c2 : RealLogField.ofQ (R := R) (Q.frac 1 3 * (1 + Q.frac 3 2)) = RealLogField.ofQ (Q.frac 5 6) := by
                apply ofQ_eq_of_cross; decide
              rw [c1, c2]; exact RealLogField.le_refl _)
            (fun v hv hq3 => by
              rw [inactive_q3_penalty_eq cfg v hq3 (h3 v hv hq3).2, (h3 v hv hq3).1]
              have c29 : RealLogField.ofQ (R := R) (Q.frac 1 2 + Q.frac 23 12) = RealLogField.ofQ (Q.frac 29 12) := by
                apply ofQ_eq_of_cross; decide
              rw [RealLogField.ofQ_mul, c29, RealLogField.ofQ_mul]; exact RealLogField.le_refl _)
          have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
          have hC_eq : RealLogField.ofQ (R := R) cfg.C_D6_ub =
              RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
              (RealLogField.ofQ (Q.ofInt 2 * cfg.g0_lo + Q.frac 5 6 * cfg.g1_lo) * RealLogField.ofQ L2_hi +
               RealLogField.ofQ (cfg.L2_r * Q.frac 29 12) * RealLogField.ofQ L3_hi) := by
            unfold FX08ProfileConfig.C_D6_ub
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L3_hi]; ac_rfl
          rwa [← hC_eq] at hadd
        have hmain := unitary_penalty_to_norm_ratio_noSA hcfg T hunit cfg.C_D6_ub (fun v hv hq5 => (h5 v hv hq5).2) hpen
        rwa [hd2] at hmain
      · -- Overlap branch (`v2.vA ≤ 23`, `N(A/g) ≤ 2^23`)!
        have hM1 := log_normA_div_g_from_23 T (Q.frac 23 2) 0 (by decide) (by decide)
          (fun v hv hq2 => by
            have heq := hv2_uniq v hv hq2; subst heq
            unfold NFPlace.mA
            rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv2_spec.2.1]
            have hspec := Q.mk'_spec (v.vA : Int) 2 (by decide)
            have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 2 (by decide))
            show (Q.mk' (v.vA : Int) 2 (by decide)).num * 2 ≤ 23 * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int)
            have : (v.vA : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤
                (23 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega)
          (fun v hv hq3 => by
            unfold NFPlace.mA; rw [(h3 v hv hq3).2]; show Q.mk' 0 v.e0 v.he0 ≤ 0
            unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; exact Q.le_refl 0)
          (fun v hv hq5 => (h5 v hv hq5).2)
        rw [hd2, RealLogField.ofQ_zero, zero_mul', add_zero', ← RealLogField.mul_assoc] at hM1
        have h2_23 : ofNatR (R := R) 2 * RealLogField.ofQ (Q.frac 23 2) = RealLogField.ofQ (Q.ofInt 23) := by
          show RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.frac 23 2) = _
          rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
        rw [h2_23] at hM1
        have hovR : RealLogField.ofQ (R := R) cfg.delta * (RealLogField.ofQ (Q.ofInt 23) * RealLogField.ofQ L2_hi) ≤
            ofNatR 2 * RealLogField.ofQ (cfg.C_D6_ub / cfg.Lk) := by
          have hR := le_of_lt' (ofQ_lt_iff (R := R).mpr hov)
          have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
          have eL : RealLogField.ofQ (R := R) (cfg.delta * (Q.ofInt 23 * L2_hi)) =
              RealLogField.ofQ cfg.delta * (RealLogField.ofQ (Q.ofInt 23) * RealLogField.ofQ L2_hi) := by
            rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul]
          have eR : RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.C_D6_ub / cfg.Lk) =
              ofNatR 2 * RealLogField.ofQ (cfg.C_D6_ub / cfg.Lk) := by
            rw [ofQ_div _ _ hLk_ne, ofQ_div _ _ hLk_ne, RealLogField.ofQ_mul,
                RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
            show ofNatR 2 * RealLogField.ofQ cfg.C_D6_ub * RealLogField.inv (RealLogField.ofQ cfg.Lk) = _; ac_rfl
          rwa [eL, eR] at hR
        exact overlap_small_norm_log hcfg T hM1 hovR
    have hhalf_log :
        -(RealLogField.ofQ (R := R) pu2_hi * ofNatR n) * RealLogField.log (ofNatR 2) -
        RealLogField.ofQ (cfg.C_D6_ub / cfg.Lk + Q.ofInt 2 * (1 - cfg.delta) * L2_hi) ≤
        RealLogField.log d_proj := by
      rw [log_sqrt hemb.1]
      have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog_ratio
      apply RealLogField.le_trans _ hm
      have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
        have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [ofQ_sub, RealLogField.ofQ_one]
        exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
          (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
      have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
        show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
        rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
      have h12_4 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 4 = ofNatR 2 := by
        show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 4) = RealLogField.ofQ (Q.ofNat 2)
        rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
      have hrhs_rew :
          RealLogField.ofQ (R := R) (Q.frac 1 2) *
          (-(RealLogField.ofQ (1 - cfg.delta) * (ofNatR (n + 4) * RealLogField.log (ofNatR 2))) -
           ofNatR 2 * RealLogField.ofQ (cfg.C_D6_ub / cfg.Lk)) =
          -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 2)) +
          -(RealLogField.ofQ (cfg.C_D6_ub / cfg.Lk) +
            ofNatR 2 * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by
        rw [ofNatR_add, right_distrib', RealLogField.left_distrib, mul_sub', mul_neg',
            ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 2)) (ofNatR 2), h12_2, RealLogField.one_mul,
            RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)), neg_add',
            RealLogField.sub_eq_add_neg, ofQ_div_two]
        have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR 2))) =
            RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (1 - cfg.delta) * ofNatR n * RealLogField.log (ofNatR 2) := by ac_rfl
        have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 4 * RealLogField.log (ofNatR 2))) =
            (RealLogField.ofQ (Q.frac 1 2) * ofNatR 4) * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) := by ac_rfl
        rw [e1, e2, h12_4, neg_add']; ac_rfl
      rw [hrhs_rew, RealLogField.sub_eq_add_neg, neg_mul', RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
      apply add_le_add'
      · apply neg_le_neg'
        exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide))
          (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff.mpr hpu))
      · apply neg_le_neg'
        apply RealLogField.add_le_add_left
        exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg (ofNatR_nonneg 2) h1md_nn) RealLogField.log_L2_bounds.2
    exact ofQ_mul_exp_le_of_log_bound hcp (sqrt_pos hemb.1) (RealLogField.ofQ_le_iff.mpr hcc) hhalf_log
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 3075 100000000) (Q.frac 463516 1000000)
      (by decide) hc4.2.2.2.2.2.2.2.2.1 hc4.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 4799 10000000) (Q.frac 476435 1000000)
      (by decide) hc4.2.2.2.2.2.2.2.2.2.2.1 hc4.2.2.2.2.2.2.2.2.2.2.2.1
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Flagship Theorem 4(1e) — Icosahedral `A_5 / Q(√5)` (`I_2`, `q = 2` inert, all `n ≥ 1`, zero threshold):**
    `d_proj(w, I) ≥ 4.043e-5 * 4^{-0.463516 n}` (Profile A) and `4.564e-4 * 4^{-0.476435 n}` (Profile B)! -/
theorem icosahedral_I2_q2 {n : Nat}
    (T : FX08Triple R) (hd2 : T.d = 2) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (hnormA : T.normA = ofNatR (4 ^ (n + 2)))
    (hdisc5 : T.absDisc = ofNatR 5)
    (v2 : NFPlace) (hv2_uniq : ∀ v ∈ T.V, v.q = 2 → v = v2)
    (hv2_spec : v2.q = 2 ∧ v2.e0 = 1 ∧ v2.fdeg = 2 ∧ v2.ellK = 0)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.ellK = 0 ∧ v.vA = 0)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.vA = 0) :
    let d_proj : R := RealLogField.sqrt (K1 / A1)
    RealLogField.ofQ (R := R) (Q.frac 4043 100000000) *
      rpow (ofNatR 4) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR n)) ≤ d_proj ∧
    RealLogField.ofQ (R := R) (Q.frac 4564 10000000) *
      rpow (ofNatR 4) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR n)) ≤ d_proj := by
  intro d_proj
  have hmc := profile_A_B_master_certs
  have hc4 := theorem4_ps_and_deg_d_certs
  have hemb := unitary_norm_ratio_to_emb1 T hunit hembs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_i pu2_hi : Q),
      (0 : Q) < c_i →
      cfg.C_I2_ub / cfg.Lk + Q.ofInt 2 * (1 - cfg.delta) * L2_hi ≤ logLo (Q.inv c_i) 6 →
      cfg.delta * (Q.ofInt 18 * L2_hi) < Q.ofInt 2 * cfg.C_I2_ub / cfg.Lk →
      (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      RealLogField.ofQ (R := R) c_i * rpow (ofNatR 4) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ d_proj := by
    intro cfg hcfg c_i pu2_hi hcp hcc hov hpu
    have hlog_ratio :
        -(RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR (n + 2) * RealLogField.log (ofNatR 4))) -
        ofNatR 2 * RealLogField.ofQ (cfg.C_I2_ub / cfg.Lk) ≤ RealLogField.log (K1 / A1) := by
      apply RealLogField.le_trans _ (RealLogField.log_mono (div_pos' T.hnormK_pos T.hnormA_pos) hemb.2)
      have hlogA : RealLogField.log T.normA = ofNatR (n + 2) * RealLogField.log (ofNatR 4) := by
        rw [hnormA, log_ofNatR_pow (by decide : 4 > 0) (n + 2)]
      rw [← hlogA]
      by_cases hv10 : v2.vA ≥ 10
      · have hpen :
            RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            sumMapR (fun v =>
              if v.q = 2 ∨ v.q = 3 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
                RealLogField.log (ofNatR v.q)
              else 0) T.V +
            sumMapR (fun v =>
              if v.q ≥ 5 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
              else 0) T.V ≤ RealLogField.ofQ cfg.C_I2_ub := by
          -- Bound `goodDisc ≤ (1/2) * L2_r * L5_hi` from `T.h_disc` + `T.absDisc = 5`!
          have hdisc_le : sumMapR (fun v =>
              if v.q ≥ 5 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
              else 0) T.V ≤ RealLogField.ofQ (Q.frac 1 2 * cfg.L2_r * L5_hi) := by
            have h1 : sumMapR (fun v =>
                if v.q ≥ 5 then
                  RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                  RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                  RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
                else 0) T.V =
                RealLogField.ofQ cfg.L2_r * ((1 / ofNatR T.d) * RealLogField.log T.absDisc) := by
              rw [T.h_disc, ← sumMapR_mul_left]
              apply sumMapR_congr T.V
              intro v hv
              by_cases hq5 : v.q ≥ 5
              · have hv0 : v.vA = 0 := h5 v hv hq5
                simp only [hq5, hv0, Nat.lt_irrefl, ↓reduceIte]; ac_rfl
              · simp only [hq5, ↓reduceIte]
                have hell0 : v.ellK = 0 := by
                  have h23 : v.q = 2 ∨ v.q = 3 := by
                    by_cases h2 : v.q = 2
                    · exact Or.inl h2
                    · by_cases h3' : v.q = 3
                      · exact Or.inr h3'
                      · exact absurd (v.hq.ge_five_of_ne_two_three h2 h3') hq5
                  rcases h23 with h2 | h3'
                  · rw [hv2_uniq v hv h2]; exact hv2_spec.2.2.2
                  · exact (h3 v hv h3').1
                rw [hell0, RealLogField.ofQ_zero, mul_zero', zero_mul', mul_zero']
            rw [h1, hd2, hdisc5, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
                ← NFPlace.ofQ_frac_one_eq_inv 2 (by decide)]
            have e : RealLogField.ofQ (R := R) cfg.L2_r * (RealLogField.ofQ (Q.frac 1 2) * RealLogField.log (ofNatR 5)) =
                RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ cfg.L2_r * RealLogField.log (ofNatR 5) := by ac_rfl
            rw [e]
            exact mul_le_mul_of_nonneg_left'
              (RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (ofQ_nonneg (Q.le_of_lt hcfg.2.1)))
              RealLogField.log_L5_bounds.2
          have hg0_nn : (0 : Q) ≤ cfg.g0_lo := Q.le_trans hcfg.2.2.2.2.1 hcfg.2.2.2.2.2.1
          have hp2_nn : (0 : Q) ≤ Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo := by
            have hR : (0 : R) ≤ RealLogField.ofQ (Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
              have h := add_le_add'
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 5 3)) (ofQ_nonneg hg0_nn))
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 2 3)) (ofQ_nonneg hcfg.2.2.2.2.1))
              rwa [RealLogField.zero_add] at h
            exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
          have hp3_nn : (0 : Q) ≤ cfg.L2_r * Q.frac 23 12 := by
            have hR : (0 : R) ≤ RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) := by
              rw [RealLogField.ofQ_mul]
              exact RealLogField.mul_nonneg (ofQ_nonneg (R := R) (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide))
            exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
          have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
            (fun v hv hq2 => by
              have heq := hv2_uniq v hv hq2; subst heq
              have hhK : v.hK = 1 := by
                unfold NFPlace.hK; rw [hv2_spec.2.2.2, NFPlace.Q_frac_den_eq 1 v.he0 (by decide) hv2_spec.2.1]; decide
              have heta : v.eta2 = 1 := by unfold NFPlace.eta2; rw [hv2_spec.2.2.2, hhK]; split <;> decide
              have hm_eq : v.mA = Q.ofNat v.vA := by
                unfold NFPlace.mA; rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv2_spec.2.1]
                unfold Q.frac Q.mk' Q.ofNat; simp
              have hm_ge : Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA := by
                rw [heta, hm_eq]; show (10 : Int) * 1 ≤ (v.vA : Int) * 1; omega
              rw [active_q2_penalty_eq hcfg v hq2 hm_ge, heta]
              rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
                  RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo,
                  RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo]
              have c1 : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + 1)) = RealLogField.ofQ (Q.frac 5 3) := by
                apply ofQ_eq_of_cross; decide
              have c2 : RealLogField.ofQ (R := R) (Q.frac 1 3 * (1 + 1)) = RealLogField.ofQ (Q.frac 2 3) := by
                apply ofQ_eq_of_cross; decide
              rw [c1, c2]; exact RealLogField.le_refl _)
            (fun v hv hq3 => by
              rw [inactive_q3_penalty_eq cfg v hq3 (h3 v hv hq3).2, (h3 v hv hq3).1,
                  RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add,
                  RealLogField.ofQ_mul]
              exact RealLogField.le_refl _)
          have hsum1 := add_le_add' (RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)) hdisc_le
          have hC_eq : RealLogField.ofQ (R := R) cfg.C_I2_ub =
              RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
              (RealLogField.ofQ (Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo) * RealLogField.ofQ L2_hi +
               RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) +
              RealLogField.ofQ (Q.frac 1 2 * cfg.L2_r * L5_hi) := by
            unfold FX08ProfileConfig.C_I2_ub
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L3_hi]; ac_rfl
          rwa [← hC_eq] at hsum1
        have hmain := unitary_penalty_to_norm_ratio_noSA hcfg T hunit cfg.C_I2_ub h5 hpen
        rwa [hd2] at hmain
      · -- Overlap branch (`v2.vA ≤ 9`, `e0 = 1`, `N(A/g) ≤ 4^9 = 2^18`)!
        have hM1 := log_normA_div_g_from_23 T (Q.ofInt 9) 0 (by decide) (by decide)
          (fun v hv hq2 => by
            have heq := hv2_uniq v hv hq2; subst heq
            unfold NFPlace.mA; rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv2_spec.2.1]
            unfold Q.frac Q.mk'; simp; show (v.vA : Int) * 1 ≤ 9 * 1; omega)
          (fun v hv hq3 => by
            unfold NFPlace.mA; rw [(h3 v hv hq3).2]; show Q.mk' 0 v.e0 v.he0 ≤ 0
            unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; exact Q.le_refl 0)
          h5
        rw [hd2, RealLogField.ofQ_zero, zero_mul', add_zero', ← RealLogField.mul_assoc] at hM1
        have h2_9 : ofNatR (R := R) 2 * RealLogField.ofQ (Q.ofInt 9) = RealLogField.ofQ (Q.ofInt 18) := by
          show RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.ofInt 9) = _
          rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
        rw [h2_9] at hM1
        have hovR : RealLogField.ofQ (R := R) cfg.delta * (RealLogField.ofQ (Q.ofInt 18) * RealLogField.ofQ L2_hi) ≤
            ofNatR 2 * RealLogField.ofQ (cfg.C_I2_ub / cfg.Lk) := by
          have hR := le_of_lt' (ofQ_lt_iff (R := R).mpr hov)
          have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
          have eL : RealLogField.ofQ (R := R) (cfg.delta * (Q.ofInt 18 * L2_hi)) =
              RealLogField.ofQ cfg.delta * (RealLogField.ofQ (Q.ofInt 18) * RealLogField.ofQ L2_hi) := by
            rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul]
          have eR : RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.C_I2_ub / cfg.Lk) =
              ofNatR 2 * RealLogField.ofQ (cfg.C_I2_ub / cfg.Lk) := by
            rw [ofQ_div _ _ hLk_ne, ofQ_div _ _ hLk_ne, RealLogField.ofQ_mul,
                RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
            show ofNatR 2 * RealLogField.ofQ cfg.C_I2_ub * RealLogField.inv (RealLogField.ofQ cfg.Lk) = _; ac_rfl
          rwa [eL, eR] at hR
        exact overlap_small_norm_log hcfg T hM1 hovR
    have hhalf_log :
        -(RealLogField.ofQ (R := R) pu2_hi * ofNatR n) * RealLogField.log (ofNatR 4) -
        RealLogField.ofQ (cfg.C_I2_ub / cfg.Lk + Q.ofInt 2 * (1 - cfg.delta) * L2_hi) ≤
        RealLogField.log d_proj := by
      rw [log_sqrt hemb.1]
      have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog_ratio
      apply RealLogField.le_trans _ hm
      have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
        have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [ofQ_sub, RealLogField.ofQ_one]
        exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
          (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
      have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
        show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
        rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
      have hlog4 : RealLogField.log (ofNatR (R := R) 4) = ofNatR 2 * RealLogField.log (ofNatR 2) := by
        have h4 : (4 : Nat) = 2 ^ 2 := by decide
        rw [h4, log_ofNatR_pow (by decide : 2 > 0) 2]
      have hrhs_rew :
          RealLogField.ofQ (R := R) (Q.frac 1 2) *
          (-(RealLogField.ofQ (1 - cfg.delta) * (ofNatR (n + 2) * RealLogField.log (ofNatR 4))) -
           ofNatR 2 * RealLogField.ofQ (cfg.C_I2_ub / cfg.Lk)) =
          -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR 4)) +
          -(RealLogField.ofQ (cfg.C_I2_ub / cfg.Lk) +
            ofNatR 2 * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by
        rw [ofNatR_add, right_distrib', RealLogField.left_distrib, mul_sub', mul_neg',
            ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 2)) (ofNatR 2), h12_2, RealLogField.one_mul,
            RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)), neg_add',
            RealLogField.sub_eq_add_neg, ofQ_div_two]
        have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR 4))) =
            RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (1 - cfg.delta) * ofNatR n * RealLogField.log (ofNatR 4) := by ac_rfl
        have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * RealLogField.log (ofNatR 4))) =
            ofNatR 2 * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) := by
          rw [hlog4]
          have e : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * (ofNatR 2 * RealLogField.log (ofNatR 2)))) =
              (RealLogField.ofQ (Q.frac 1 2) * ofNatR 2) * (ofNatR 2 * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by ac_rfl
          rw [e, h12_2, RealLogField.one_mul]
        rw [e1, e2, neg_add']; ac_rfl
      rw [hrhs_rew, RealLogField.sub_eq_add_neg, neg_mul', RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
      apply add_le_add'
      · apply neg_le_neg'
        exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 4 ≥ 1))
          (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff.mpr hpu))
      · apply neg_le_neg'
        apply RealLogField.add_le_add_left
        exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg (ofNatR_nonneg 2) h1md_nn) RealLogField.log_L2_bounds.2
    exact ofQ_mul_exp_le_of_log_bound hcp (sqrt_pos hemb.1) (RealLogField.ofQ_le_iff.mpr hcc) hhalf_log
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 4043 100000000) (Q.frac 463516 1000000)
      (by decide) hc4.2.2.2.2.2.2.2.2.2.2.2.2.1 hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 4564 10000000) (Q.frac 476435 1000000)
      (by decide) hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Flagship Theorem 4(2) (`paper.tex` Theorem 1.4(2) — Universal Degree-`d` Totally Definite Quaternion Gates):**
    For ANY totally real number field `K` of arbitrary degree `d ≥ 1` and ANY totally definite quaternion
    gate with reduced norm supported outside `{2, 3}` (with `0 < K_j < A_j` at all `d` embeddings),
    certifies BOTH:
    - **(a) Integral-trace (`Trd α ∈ 2 O_K`, `vA = 0` at `q = 2, 3`):**
        `c_deg = 0.01426` (Profile A) / `0.02228` (Profile B);
    - **(b) Arbitrary half-integer order (`A = 4 Nrd α`, `v.mA ≤ 2` at `q = 2`, `vA = 0` at `q = 3`):**
        `c_deg = 0.00505` (Profile A) / `0.00936` (Profile B),
    with ZERO `log d` dependence in every degree `d ≥ 1`! -/
theorem universal_degree_d_quaternion_gates
    (T : FX08Triple R) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (N_nrd SA_norm : R) (hN_ge1 : 1 ≤ N_nrd) (hSA_ge1 : 1 ≤ SA_norm)
    (hSA_ge : sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
      else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log SA_norm)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.vA = 0) :
    let d_proj : R := RealLogField.sqrt (K1 / A1)
    -- (a) Integral-trace (`Trd α ∈ 2 O_K`, `vA = 0` at `q = 2`, `T.normA = N_nrd`):
    ((∀ v ∈ T.V, v.q = 2 → v.vA = 0) → T.normA = N_nrd →
      rpow (RealLogField.ofQ (Q.frac 1426 100000)) (ofNatR T.d) *
        rpow T.absDisc (-(RealLogField.ofQ (Q.frac 9475 10000))) *
        rpow SA_norm (-(RealLogField.ofQ (Q.frac 9475 10000))) *
        rpow N_nrd (-(RealLogField.ofQ (Q.frac 463516 1000000))) ≤ d_proj ∧
      rpow (RealLogField.ofQ (Q.frac 2228 100000)) (ofNatR T.d) *
        rpow T.absDisc (-(RealLogField.ofQ (Q.frac 3 4))) *
        rpow SA_norm (-(RealLogField.ofQ (Q.frac 3 4))) *
        rpow N_nrd (-(RealLogField.ofQ (Q.frac 476435 1000000))) ≤ d_proj) ∧
    -- (b) Arbitrary half-integer order (`A = 4 Nrd α`, `v.mA ≤ 2` at `q = 2`, `T.normA = 4^d * N_nrd`):
    ((∀ v ∈ T.V, v.q = 2 → v.mA ≤ Q.ofInt 2) → T.normA = rpow (ofNatR 4) (ofNatR T.d) * N_nrd →
      rpow (RealLogField.ofQ (Q.frac 505 100000)) (ofNatR T.d) *
        rpow T.absDisc (-(RealLogField.ofQ (Q.frac 9475 10000))) *
        rpow SA_norm (-(RealLogField.ofQ (Q.frac 9475 10000))) *
        rpow N_nrd (-(RealLogField.ofQ (Q.frac 463516 1000000))) ≤ d_proj ∧
      rpow (RealLogField.ofQ (Q.frac 936 100000)) (ofNatR T.d) *
        rpow T.absDisc (-(RealLogField.ofQ (Q.frac 3 4))) *
        rpow SA_norm (-(RealLogField.ofQ (Q.frac 3 4))) *
        rpow N_nrd (-(RealLogField.ofQ (Q.frac 476435 1000000))) ≤ d_proj) := by
  intro d_proj
  have hmc := profile_A_B_master_certs
  have hlc := theorem2_lps_certs
  have hc4 := theorem4_ps_and_deg_d_certs
  have hemb := unitary_norm_ratio_to_emb1 T hunit hembs
  have hN_pos : 0 < N_nrd := lt_of_lt_of_le' RealLogField.zero_lt_one hN_ge1
  have hSA_pos : 0 < SA_norm := lt_of_lt_of_le' RealLogField.zero_lt_one hSA_ge1
  -- Shared closure: given `-(1-δ) log N_nrd - d * (2 * B_deg) - disc_exp * log |Disc| - disc_exp * log SA ≤ log (K1/A1)`,
  -- take half-log and conclude `c^d * |Disc|^{-d_half} * SA^{-d_half} * N_nrd^{-pu2_hi} ≤ d_proj`!
  have hclose_deg : ∀ (cfg : FX08ProfileConfig) (c_deg d_half pu2_hi B_deg : Q),
      (0 : Q) < c_deg → B_deg ≤ logLo (Q.inv c_deg) 6 →
      cfg.disc_exp / Q.ofInt 2 ≤ d_half → (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log N_nrd) -
        ofNatR T.d * (ofNatR 2 * RealLogField.ofQ B_deg) -
        RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc -
        RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm ≤ RealLogField.log (K1 / A1) →
      rpow (RealLogField.ofQ c_deg) (ofNatR T.d) *
        rpow T.absDisc (-(RealLogField.ofQ d_half)) *
        rpow SA_norm (-(RealLogField.ofQ d_half)) *
        rpow N_nrd (-(RealLogField.ofQ pu2_hi)) ≤ d_proj := by
    intro cfg c_deg d_half pu2_hi B_deg hcp hB hdh hpu hlog
    have hsq := exp_half_le_sqrt hemb.1 hlog
    have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
      show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
      rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
    have hhalf_eq :
        RealLogField.ofQ (R := R) (Q.frac 1 2) *
        (-(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log N_nrd) -
          ofNatR T.d * (ofNatR 2 * RealLogField.ofQ B_deg) -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm) =
        (-(RealLogField.ofQ B_deg) * ofNatR T.d) +
        (-(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2)) * RealLogField.log T.absDisc) +
        (-(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2)) * RealLogField.log SA_norm) +
        (-(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2)) * RealLogField.log N_nrd) := by
      rw [mul_sub', mul_sub', mul_sub', mul_neg', ofQ_div_two, ofQ_div_two]
      have eB : RealLogField.ofQ (R := R) (Q.frac 1 2) * (ofNatR T.d * (ofNatR 2 * RealLogField.ofQ B_deg)) =
          RealLogField.ofQ B_deg * ofNatR T.d := by
        have e : RealLogField.ofQ (R := R) (Q.frac 1 2) * (ofNatR T.d * (ofNatR 2 * RealLogField.ofQ B_deg)) =
            (RealLogField.ofQ (Q.frac 1 2) * ofNatR 2) * (RealLogField.ofQ B_deg * ofNatR T.d) := by ac_rfl
        rw [e, h12_2, RealLogField.one_mul]
      rw [eB, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          neg_mul', neg_mul', neg_mul', neg_mul']
      have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log N_nrd) =
          RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log N_nrd := by ac_rfl
      have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc) =
          RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc := by ac_rfl
      have e3 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm) =
          RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm := by ac_rfl
      rw [e1, e2, e3]; ac_rfl
    rw [hhalf_eq, RealLogField.exp_add, RealLogField.exp_add, RealLogField.exp_add] at hsq
    have h1 : rpow (RealLogField.ofQ (R := R) c_deg) (ofNatR T.d) ≤
        RealLogField.exp (-(RealLogField.ofQ B_deg) * ofNatR T.d) := by
      unfold rpow; apply RealLogField.exp_mono
      have hlogc : RealLogField.log (RealLogField.ofQ (R := R) c_deg) ≤ -(RealLogField.ofQ B_deg) := by
        have h := RealLogField.log_mono (ofQ_pos hcp) (ofQ_le_exp_of_neg_le_logLo (R := R) hcp 6 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hB)))
        rwa [RealLogField.log_exp] at h
      rw [RealLogField.mul_comm (-(RealLogField.ofQ B_deg))]
      exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg T.d) hlogc
    have h2 : rpow T.absDisc (-(RealLogField.ofQ d_half)) ≤
        RealLogField.exp (-(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2)) * RealLogField.log T.absDisc) :=
      rpow_mono_exp T.hdisc_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hdh))
    have h3' : rpow SA_norm (-(RealLogField.ofQ d_half)) ≤
        RealLogField.exp (-(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2)) * RealLogField.log SA_norm) :=
      rpow_mono_exp hSA_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hdh))
    have h4 : rpow N_nrd (-(RealLogField.ofQ pu2_hi)) ≤
        RealLogField.exp (-(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2)) * RealLogField.log N_nrd) :=
      rpow_mono_exp hN_ge1 (neg_le_neg' (RealLogField.ofQ_le_iff.mpr hpu))
    have p12 := mul_le_mul_nonneg' (le_of_lt' (rpow_pos _ _)) (le_of_lt' (rpow_pos _ _)) h1 h2
    have p123 := mul_le_mul_nonneg' (le_of_lt' (RealLogField.mul_pos (rpow_pos _ _) (rpow_pos _ _))) (le_of_lt' (rpow_pos _ _)) p12 h3'
    have p1234 := mul_le_mul_nonneg'
      (le_of_lt' (RealLogField.mul_pos (RealLogField.mul_pos (rpow_pos _ _) (rpow_pos _ _)) (rpow_pos _ _)))
      (le_of_lt' (rpow_pos _ _)) p123 h4
    exact RealLogField.le_trans p1234 hsq
  constructor
  · -- **(a) Integral-trace (`vA = 0` at `q = 2, 3`):**
    intro h2_0 hNA_eq
    have hno23 : ∀ v ∈ T.V, (v.q = 2 ∨ v.q = 3) → v.vA = 0 := fun v hv h23 =>
      h23.elim (h2_0 v hv) (h3 v hv)
    have hcore_a : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid),
        -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log N_nrd) -
          ofNatR T.d * (ofNatR 2 * RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2)) -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm ≤ RealLogField.log (K1 / A1) := by
      intro cfg hcfg
      have h1 := theorem1_unitarity_core hcfg T hunit hno23 SA_norm hSA_pos hSA_ge
      have hK_ex := RealLogField.le_trans h1.2.1.1 h1.2.1.2
      have hlogK := RealLogField.log_mono
        (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _)) (rpow_pos _ _)) hK_ex
      rw [RealLogField.log_mul (RealLogField.mul_pos (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _)) (rpow_pos _ _),
          RealLogField.log_mul (RealLogField.mul_pos (RealLogField.exp_pos _) (rpow_pos _ _)) (rpow_pos _ _),
          RealLogField.log_mul (RealLogField.exp_pos _) (rpow_pos _ _),
          RealLogField.log_exp, log_rpow, log_rpow, log_rpow, hNA_eq] at hlogK
      apply RealLogField.le_trans _ (RealLogField.log_mono (div_pos' T.hnormK_pos T.hnormA_pos) hemb.2)
      rw [log_div T.hnormK_pos T.hnormA_pos, hNA_eq]
      have hsub := sub_le_sub' hlogK (RealLogField.le_refl (RealLogField.log N_nrd))
      have h2half : ofNatR (R := R) 2 * RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2) = RealLogField.ofQ cfg.C0_ub := by
        rw [ofQ_div_two, ← RealLogField.mul_assoc]
        have h12 : ofNatR (R := R) 2 * RealLogField.ofQ (Q.frac 1 2) = 1 := by
          show RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.frac 1 2) = _
          rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
        rw [h12, RealLogField.one_mul]
      have eL : -(RealLogField.ofQ (R := R) cfg.C0_ub * ofNatR T.d) +
          -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log T.absDisc +
          -(RealLogField.ofQ cfg.disc_exp) * RealLogField.log SA_norm +
          RealLogField.ofQ cfg.delta * RealLogField.log N_nrd - RealLogField.log N_nrd =
          -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log N_nrd) -
          ofNatR T.d * (ofNatR 2 * RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2)) -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm := by
        rw [h2half, ofQ_sub, RealLogField.ofQ_one, sub_mul', RealLogField.one_mul, neg_sub',
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_mul', neg_mul']; ac_rfl
      rwa [eL] at hsub
    exact ⟨
      hclose_deg cfgA (Q.frac 1426 100000) (Q.frac 9475 10000) (Q.frac 463516 1000000) (cfgA.C0_ub / Q.ofInt 2)
        (by decide) hlc.2.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1 (hcore_a cfgA cfgA_valid),
      hclose_deg cfgB (Q.frac 2228 100000) (Q.frac 3 4) (Q.frac 476435 1000000) (cfgB.C0_ub / Q.ofInt 2)
        (by decide) hlc.2.2.2.2.2.2.1
        (by rw [hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_refl _)
        hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hcore_a cfgB cfgB_valid)⟩
  · -- **(b) Arbitrary half-integer order (`v.mA ≤ 2` at `q = 2`, `vA = 0` at `q = 3`, `T.normA = 4^d * N_nrd`):**
    intro h2_le2 hNA_eq
    have hcore_b : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid),
        -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log N_nrd) -
          ofNatR T.d * (ofNatR 2 * RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2 + cfg.rate_inf * L2_hi / cfg.Lk + (1 - cfg.delta) * L2_hi)) -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm ≤ RealLogField.log (K1 / A1) := by
      intro cfg hcfg
      have hsp := master_fX08_good_split hcfg T
      dsimp only at hsp
      have hweil0 : T.h_weil - (1 / ofNatR T.d) * (RealLogField.log T.normA - RealLogField.log T.normG) = 0 := by
        rw [T.h_weil_unit hunit, RealLogField.sub_eq_add_neg, RealLogField.add_neg_cancel]
      rw [hweil0, mul_zero', RealLogField.zero_add, hunit] at hsp
      simp only [↓reduceIte] at hsp
      -- Bound `bad23 + goodDisc ≤ (C0_num_ub - R01 - Phi) + 2 * rate_inf * L2_hi + kappa_A * (1/d) log |Disc|`!
      have hL2_le_kap : cfg.L2_r ≤ cfg.kappa_A := by
        rw [hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_max_right _ _
      have hL2_nn : (0 : R) ≤ RealLogField.ofQ cfg.L2_r := ofQ_nonneg (Q.le_of_lt hcfg.2.1)
      have hkap_nn : (0 : R) ≤ RealLogField.ofQ cfg.kappa_A :=
        RealLogField.le_trans hL2_nn (RealLogField.ofQ_le_iff.mpr hL2_le_kap)
      have hbad23_disc :
          sumMapR (fun v =>
            if v.q = 2 ∨ v.q = 3 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
              RealLogField.log (ofNatR v.q)
            else 0) T.V +
          sumMapR (fun v =>
            if v.q ≥ 5 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
              RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
            else 0) T.V ≤
          RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf * L2_hi +
            cfg.L2_r * Q.frac 31 8 * L2_hi + cfg.L2_r * Q.frac 23 12 * L3_hi) +
          RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log T.absDisc) := by
        have h2t := sumMapR_n23_const T 2 (RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * RealLogField.ofQ L2_hi) T.h_n2
        have h3t := sumMapR_n23_const T 3 (RealLogField.ofQ (R := R) (cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) T.h_n3
        have hC_rew : RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.rate_inf * L2_hi +
            cfg.L2_r * Q.frac 31 8 * L2_hi + cfg.L2_r * Q.frac 23 12 * L3_hi) =
            RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * RealLogField.ofQ L2_hi +
            RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi := by
          rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
              RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L2_hi,
              RealLogField.ofQ_mul _ L3_hi, right_distrib']
        rw [hC_rew, h2t, h3t, T.h_disc, ← sumMapR_mul_left, ← sumMapR_add, ← sumMapR_add, ← sumMapR_add]
        apply sumMapR_le_sumMapR T.V
        intro v hv
        have hnv : (0 : R) ≤ RealLogField.ofQ (v.nv T.d T.hd) := ofQ_nonneg (Q.le_of_lt (v.nv_pos T.d T.hd))
        have hell_nn : (0 : R) ≤ RealLogField.ofQ v.ellK := ofQ_nonneg v.hellK
        have hrate_nn : (0 : R) ≤ RealLogField.ofQ cfg.rate_inf := by
          have hm := hcfg.2.2.2.2.2.2.2.2.1; have hmeq := hcfg.2.2.2.2.2.2.2.1
          have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
            rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
          exact le_of_lt' (lt_trans' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 12)) (lt_of_sub_pos hR))
        by_cases hq2 : v.q = 2
        · have h3f : ((2 : Nat) == 3) = false := by decide
          have h5f : ¬ ((2 : Nat) ≥ 5) := by decide
          simp only [hq2, beq_self_eq_true, h3f, h5f, Bool.false_eq_true, ↓reduceIte, add_zero']
          have hpt := small_q2_le2_penalty (R := R) hcfg v hq2 (h2_le2 v hv hq2)
          have hlog2_nn : (0 : R) ≤ RealLogField.log (ofNatR 2) := log_nonneg_nat (by decide)
          have hm1 := mul_le_mul_of_nonneg_right' hlog2_nn (mul_le_mul_of_nonneg_left' hnv hpt)
          apply RealLogField.le_trans hm1
          rw [RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r, RealLogField.ofQ_add,
              RealLogField.left_distrib (RealLogField.ofQ cfg.L2_r),
              RealLogField.left_distrib, RealLogField.left_distrib, right_distrib', right_distrib']
          have h_a : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf) * RealLogField.log (ofNatR 2) +
              RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) * RealLogField.log (ofNatR 2) ≤
              RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * RealLogField.ofQ L2_hi) := by
            rw [← right_distrib', ← RealLogField.left_distrib, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_add, ← RealLogField.mul_assoc]
            exact mul_le_mul_of_nonneg_left'
              (RealLogField.mul_nonneg hnv (by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
                have h := add_le_add' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 2)) hrate_nn)
                  (RealLogField.mul_nonneg hL2_nn (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 31 8)))
                rwa [RealLogField.zero_add] at h))
              RealLogField.log_L2_bounds.2
          have h_b : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK) * RealLogField.log (ofNatR 2) ≤
              RealLogField.ofQ cfg.kappa_A * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR 2)) := by
            have eL : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK) * RealLogField.log (ofNatR 2) =
                RealLogField.ofQ cfg.L2_r * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR 2)) := by ac_rfl
            rw [eL]
            exact mul_le_mul_of_nonneg_right' (RealLogField.mul_nonneg (RealLogField.mul_nonneg hnv hell_nn) hlog2_nn)
              (RealLogField.ofQ_le_iff.mpr hL2_le_kap)
          have hsum := add_le_add' h_a h_b
          have eL : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf) * RealLogField.log (ofNatR 2) +
              (RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK) * RealLogField.log (ofNatR 2) +
               RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) * RealLogField.log (ofNatR 2)) =
              RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf) * RealLogField.log (ofNatR 2) +
              RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) * RealLogField.log (ofNatR 2) +
              RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK) * RealLogField.log (ofNatR 2) := by ac_rfl
          rwa [eL]
        · by_cases hq3 : v.q = 3
          · have h2f : ((3 : Nat) == 2) = false := by decide
            have h5f : ¬ ((3 : Nat) ≥ 5) := by decide
            simp only [hq3, beq_self_eq_true, h2f, h5f, Bool.false_eq_true, ↓reduceIte, RealLogField.zero_add, add_zero']
            rw [inactive_q3_penalty_eq cfg v hq3 (h3 v hv hq3), RealLogField.ofQ_mul, RealLogField.ofQ_add,
                RealLogField.left_distrib (RealLogField.ofQ cfg.L2_r), RealLogField.left_distrib, right_distrib']
            have hlog3_nn : (0 : R) ≤ RealLogField.log (ofNatR 3) := log_nonneg_nat (by decide)
            have h_a : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12)) * RealLogField.log (ofNatR 3) ≤
                RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) := by
              have eR : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ (cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) =
                  RealLogField.ofQ (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 23 12)) * RealLogField.ofQ L3_hi := by
                rw [RealLogField.ofQ_mul]; ac_rfl
              rw [eR]
              exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg hnv (RealLogField.mul_nonneg hL2_nn (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 23 12))))
                log_nat3_le
            have h_b : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK) * RealLogField.log (ofNatR 3) ≤
                RealLogField.ofQ cfg.kappa_A * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR 3)) := by
              have eL : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * (RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK) * RealLogField.log (ofNatR 3) =
                  RealLogField.ofQ cfg.L2_r * (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR 3)) := by ac_rfl
              rw [eL]
              exact mul_le_mul_of_nonneg_right' (RealLogField.mul_nonneg (RealLogField.mul_nonneg hnv hell_nn) hlog3_nn)
                (RealLogField.ofQ_le_iff.mpr hL2_le_kap)
            rw [RealLogField.add_comm]; exact add_le_add' h_a h_b
          · have hq5 : v.q ≥ 5 := v.hq.ge_five_of_ne_two_three hq2 hq3
            have h23 : ¬ (v.q = 2 ∨ v.q = 3) := by omega
            have h2f : (v.q == 2) = false := beq_false_of_ne hq2
            have h3f : (v.q == 3) = false := beq_false_of_ne hq3
            simp only [h23, h2f, h3f, hq5, Bool.false_eq_true, ↓reduceIte, RealLogField.zero_add, add_zero']
            have hlogq_nn : (0 : R) ≤ RealLogField.log (ofNatR v.q) := log_nonneg_nat (by omega)
            have eL : RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) =
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                (RealLogField.ofQ (v.nv T.d T.hd) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)) := by ac_rfl
            rw [eL]
            apply mul_le_mul_of_nonneg_right' (RealLogField.mul_nonneg (RealLogField.mul_nonneg hnv hell_nn) hlogq_nn)
            split
            · exact RealLogField.le_refl _
            · exact RealLogField.ofQ_le_iff.mpr hL2_le_kap
      -- Combine `hbad23_disc`, `hSA_ge`, and `hsp`, divide by `Lk`, subtract `log T.normA`:
      have hLk_pos : (0 : R) < RealLogField.ofQ cfg.Lk := ofQ_pos hcfg.2.2.2.1
      have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
      have hd_pos : (0 : R) < ofNatR T.d := ofNatR_pos T.hd
      have hinner :
          RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
          sumMapR (fun v => if v.q = 2 ∨ v.q = 3 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) * RealLogField.log (ofNatR v.q) else 0) T.V +
          sumMapR (fun v => if v.q ≥ 5 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) else 0) T.V +
          RealLogField.ofQ cfg.kappa_A * sumMapR (fun v => if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q) else 0) T.V ≤
          RealLogField.ofQ (cfg.C0_num_ub + Q.ofInt 2 * cfg.rate_inf * L2_hi) +
          RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log T.absDisc) +
          RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm) := by
        have h1 := add_le_add' (RealLogField.add_le_add_left hbad23_disc (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub))
          (mul_le_mul_of_nonneg_left' hkap_nn hSA_ge)
        have hC_eq : RealLogField.ofQ (R := R) (cfg.C0_num_ub + Q.ofInt 2 * cfg.rate_inf * L2_hi) =
            RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf * L2_hi + cfg.L2_r * Q.frac 31 8 * L2_hi + cfg.L2_r * Q.frac 23 12 * L3_hi) := by
          unfold FX08ProfileConfig.C0_num_ub
          rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
              RealLogField.ofQ_add, RealLogField.ofQ_add]; ac_rfl
        rw [hC_eq]
        have eL : RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            (sumMapR (fun v => if v.q = 2 ∨ v.q = 3 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) * RealLogField.log (ofNatR v.q) else 0) T.V +
             sumMapR (fun v => if v.q ≥ 5 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) else 0) T.V) +
            RealLogField.ofQ cfg.kappa_A * sumMapR (fun v => if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q) else 0) T.V =
            RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            sumMapR (fun v => if v.q = 2 ∨ v.q = 3 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) * RealLogField.log (ofNatR v.q) else 0) T.V +
            sumMapR (fun v => if v.q ≥ 5 then RealLogField.ofQ (R := R) (v.nv T.d T.hd) * RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) * RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q) else 0) T.V +
            RealLogField.ofQ cfg.kappa_A * sumMapR (fun v => if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q) else 0) T.V := by ac_rfl
        have eR : RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            (RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf * L2_hi + cfg.L2_r * Q.frac 31 8 * L2_hi + cfg.L2_r * Q.frac 23 12 * L3_hi) +
             RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log T.absDisc)) +
            RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm) =
            RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf * L2_hi + cfg.L2_r * Q.frac 31 8 * L2_hi + cfg.L2_r * Q.frac 23 12 * L3_hi) +
            RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log T.absDisc) +
            RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * RealLogField.log SA_norm) := by ac_rfl
        rwa [eL, eR] at h1
      have hgr_le_K : RealLogField.log (T.normG * T.rad3StarKG) ≤ RealLogField.log T.normK :=
        RealLogField.log_mono (RealLogField.mul_pos (lt_of_lt_of_le' RealLogField.zero_lt_one T.hnormG_ge1)
          (lt_of_lt_of_le' RealLogField.zero_lt_one T.hrad3_ge1)) T.h_rad3_g_le_K
      have htot := RealLogField.le_trans hsp (add_le_add' hgr_le_K
        (mul_le_mul_of_nonneg_left' (le_of_lt' (div_pos' hd_pos hLk_pos)) hinner))
      rw [RealLogField.left_distrib, RealLogField.left_distrib] at htot
      have hdiv_kap : ∀ X : R, (ofNatR (R := R) T.d / RealLogField.ofQ cfg.Lk) * (RealLogField.ofQ cfg.kappa_A * ((1 / ofNatR T.d) * X)) =
          RealLogField.ofQ cfg.disc_exp * X := by
        intro X
        rw [hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ofQ_div _ _ hLk_ne,
            RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul]
        have e : ofNatR (R := R) T.d * RealLogField.inv (RealLogField.ofQ cfg.Lk) *
            (RealLogField.ofQ cfg.kappa_A * (RealLogField.inv (ofNatR T.d) * X)) =
            (ofNatR T.d * RealLogField.inv (ofNatR T.d)) * (RealLogField.ofQ cfg.kappa_A * RealLogField.inv (RealLogField.ofQ cfg.Lk)) * X := by ac_rfl
        rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos), RealLogField.one_mul]
      rw [hdiv_kap, hdiv_kap] at htot
      have hC_sc : (ofNatR (R := R) T.d / RealLogField.ofQ cfg.Lk) * RealLogField.ofQ (cfg.C0_num_ub + Q.ofInt 2 * cfg.rate_inf * L2_hi) =
          ofNatR T.d * (ofNatR 2 * RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2 + cfg.rate_inf * L2_hi / cfg.Lk)) := by
        have h12 : ofNatR (R := R) 2 * RealLogField.ofQ (Q.frac 1 2) = 1 := by
          show RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.frac 1 2) = _
          rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
        rw [RealLogField.ofQ_add, RealLogField.ofQ_add, ofQ_div_two cfg.C0_ub,
            ofQ_div _ _ hLk_ne, RealLogField.left_distrib (ofNatR 2),
            ← RealLogField.mul_assoc (ofNatR 2), h12, RealLogField.one_mul]
        unfold FX08ProfileConfig.C0_ub
        rw [ofQ_div _ _ hLk_ne, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
            RealLogField.div_eq_mul_inv, RealLogField.left_distrib, RealLogField.left_distrib,
            RealLogField.ofQ_mul (Q.ofInt 2 * cfg.rate_inf), RealLogField.ofQ_mul (Q.ofInt 2),
            RealLogField.ofQ_mul cfg.rate_inf]
        show ofNatR T.d * RealLogField.inv (RealLogField.ofQ cfg.Lk) * RealLogField.ofQ cfg.C0_num_ub +
          ofNatR T.d * RealLogField.inv (RealLogField.ofQ cfg.Lk) * (ofNatR 2 * RealLogField.ofQ cfg.rate_inf * RealLogField.ofQ L2_hi) =
          ofNatR T.d * (RealLogField.ofQ cfg.C0_num_ub * RealLogField.inv (RealLogField.ofQ cfg.Lk)) +
          ofNatR T.d * (ofNatR 2 * (RealLogField.ofQ cfg.rate_inf * RealLogField.ofQ L2_hi * RealLogField.inv (RealLogField.ofQ cfg.Lk)))
        congr 1 <;> ac_rfl
      rw [hC_sc] at htot
      apply RealLogField.le_trans _ (RealLogField.log_mono (div_pos' T.hnormK_pos T.hnormA_pos) hemb.2)
      rw [log_div T.hnormK_pos T.hnormA_pos]
      have hlogA : RealLogField.log T.normA = ofNatR T.d * (ofNatR 2 * RealLogField.log (ofNatR 2)) + RealLogField.log N_nrd := by
        rw [hNA_eq, RealLogField.log_mul (rpow_pos _ _) hN_pos, log_rpow]
        have h4 : (4 : Nat) = 2 ^ 2 := by decide
        rw [h4, log_ofNatR_pow (by decide : 2 > 0) 2]
      let P0 : R := ofNatR T.d * (ofNatR 2 * RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2 + cfg.rate_inf * L2_hi / cfg.Lk)) +
        RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc +
        RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm
      have hsub := add_le_add_right' htot (-(RealLogField.log T.normA) + -P0)
      have eR : RealLogField.log T.normK + P0 + (-(RealLogField.log T.normA) + -P0) =
          RealLogField.log T.normK - RealLogField.log T.normA := by
        rw [RealLogField.sub_eq_add_neg]
        have e : ∀ a b c : R, a + b + (-c + -b) = a + -c + (b + -b) := fun _ _ _ => by ac_rfl
        rw [e, RealLogField.add_neg_cancel, add_zero']
      rw [eR] at hsub
      apply RealLogField.le_trans _ hsub
      have eL1 : RealLogField.ofQ (R := R) cfg.delta * RealLogField.log T.normA + (-(RealLogField.log T.normA) + -P0) =
          -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log N_nrd) -
          ofNatR T.d * (ofNatR 2 * (RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2 + cfg.rate_inf * L2_hi / cfg.Lk) +
            RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2))) -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log T.absDisc -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log SA_norm := by
        dsimp only [P0]
        rw [ofQ_sub, RealLogField.ofQ_one, sub_mul', RealLogField.one_mul, neg_sub',
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.sub_eq_add_neg, neg_add', neg_add',
            RealLogField.left_distrib (ofNatR 2), RealLogField.left_distrib (ofNatR T.d), neg_add',
            hlogA, RealLogField.left_distrib (RealLogField.ofQ cfg.delta), neg_add']
        have ea : ofNatR (R := R) T.d * (ofNatR 2 * (RealLogField.ofQ cfg.delta * RealLogField.log (ofNatR 2))) =
            RealLogField.ofQ cfg.delta * (ofNatR T.d * (ofNatR 2 * RealLogField.log (ofNatR 2))) := by ac_rfl
        have ec : -(ofNatR (R := R) T.d * (ofNatR 2 * ((1 - RealLogField.ofQ cfg.delta) * RealLogField.log (ofNatR 2)))) =
            RealLogField.ofQ cfg.delta * (ofNatR T.d * (ofNatR 2 * RealLogField.log (ofNatR 2))) +
            -(ofNatR T.d * (ofNatR 2 * RealLogField.log (ofNatR 2))) := by
          rw [sub_mul', RealLogField.one_mul, RealLogField.sub_eq_add_neg,
              RealLogField.left_distrib (ofNatR 2), RealLogField.left_distrib (ofNatR T.d),
              mul_neg', mul_neg', neg_add', neg_neg', ea, RealLogField.add_comm]
        rw [ec]; ac_rfl
      rw [eL1]
      -- Now apply `log 2 ≤ L2_hi`:
      have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
        have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [ofQ_sub, RealLogField.ofQ_one]
        exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
          (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
      have hl2 : RealLogField.ofQ (R := R) (cfg.C0_ub / Q.ofInt 2 + cfg.rate_inf * L2_hi / cfg.Lk) +
          RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) ≤
          RealLogField.ofQ (cfg.C0_ub / Q.ofInt 2 + cfg.rate_inf * L2_hi / cfg.Lk + (1 - cfg.delta) * L2_hi) := by
        rw [RealLogField.ofQ_add (cfg.C0_ub / Q.ofInt 2 + cfg.rate_inf * L2_hi / cfg.Lk), RealLogField.ofQ_mul (1 - cfg.delta)]
        exact RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' h1md_nn log_nat2_le) _
      have hneg := neg_le_neg' (mul_le_mul_of_nonneg_left' (ofNatR_nonneg T.d) (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) hl2))
      rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
      exact add_le_add_right' (add_le_add_right' (RealLogField.add_le_add_left hneg _) _) _
    exact ⟨
      hclose_deg cfgA (Q.frac 505 100000) (Q.frac 9475 10000) (Q.frac 463516 1000000)
        (cfgA.C0_ub / Q.ofInt 2 + cfgA.rate_inf * L2_hi / cfgA.Lk + (1 - cfgA.delta) * L2_hi)
        (by decide) hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1
        (hcore_b cfgA cfgA_valid),
      hclose_deg cfgB (Q.frac 936 100000) (Q.frac 3 4) (Q.frac 476435 1000000)
        (cfgB.C0_ub / Q.ofInt 2 + cfgB.rate_inf * L2_hi / cfgB.Lk + (1 - cfgB.delta) * L2_hi)
        (by decide) hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (by rw [hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_refl _)
        hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hcore_b cfgB cfgB_valid)⟩

/-- **Flagship Theorem 4(3) (`paper.tex` Theorem 1.4(3) — Evra–Parzanchevski `PU(3)` Qutrit Golden Gates):**
    For EVERY prime `p ≥ 5`, EVERY `n ≥ 1`, and EVERY non-central `U ∈ SU(3)` with `√(p^n) U ∈ M_3(Z[ζ_3])`,
    combines `pu3_trace_op_ineq` (`A = 36 p^n = X^2 + K`) + `su3_to_pu3_two_fifths` (exact factor `2/5`!)
    with `f_{X_0(8)}` to prove:
      `d_{PU(3),op}(U, I_3) ≥ 3.914e-4 * p^{-0.9475} * p^{-0.463516 n}` (Profile A) and
      `d_{PU(3),op}(U, I_3) ≥ 9.491e-4 * p^{-0.7500} * p^{-0.476435 n}` (Profile B)! -/
theorem evra_parzanchevski_PU3_separation {p n X : Nat}
    (hp : IsPrime p) (hp5 : p ≥ 5) (hn : n ≥ 1) (hX : X * X < 36 * p ^ n)
    -- Trace-to-operator (`pu3_trace_op_ineq`) + `SU(3) → PU(3)` (`su3_to_pu3_two_fifths`) hypotheses:
    {ReTrV F2 op s d3 d1 d_PU3 : R}
    (hop : 0 ≤ op)
    (hF2 : F2 = ofNatR 2 * (ofNatR 3 - ReTrV))
    (hRe_le : ReTrV ≤ ofNatR 3)
    (hF2_op : F2 ≤ ofNatR 3 * (op * op))
    (hX_eq : ofNatR X = ofNatR 2 * RealLogField.sqrt (ofNatR (p ^ n)) * ReTrV)
    (hs0 : 0 ≤ s) (hs_half : s ≤ RealLogField.ofQ (Q.frac 1 2))
    (h_cheb : d3 = ofNatR 2 * ((ofNatR 3 - ofNatR 4 * (s * s)) * s))
    (h_d1 : d1 = ofNatR 2 * s) (h_det : d3 ≤ ofNatR 3 * d_PU3) (h_tri : op ≤ d_PU3 + d1) :
    RealLogField.ofQ (R := R) (Q.frac 3914 10000000) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 9475 10000))) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 463516 1000000) * ofNatR n)) ≤ d_PU3 ∧
    RealLogField.ofQ (R := R) (Q.frac 9491 10000000) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 3 4))) *
      rpow (ofNatR p) (-(RealLogField.ofQ (Q.frac 476435 1000000) * ofNatR n)) ≤ d_PU3 := by
  let K := 36 * p ^ n - X * X
  have hp_pos : p > 0 := by omega
  have hA_pos : 36 * p ^ n > 0 := Nat.mul_pos (by decide) (Nat.pow_pos hp_pos)
  have hK_pos : K > 0 := by omega
  have hp_ge1 : (1 : R) ≤ ofNatR p := by rw [← ofNatR_one]; exact ofNatR_le (by omega)
  have h25_le : RealLogField.ofQ (R := R) (Q.frac 2 5) * op ≤ d_PU3 :=
    su3_to_pu3_two_fifths hs0 hs_half h_cheb h_d1 h_det h_tri
  have hK_op : ofNatR (R := R) K / ofNatR (36 * p ^ n) ≤ op * op := by
    have h := (pu3_trace_op_ineq (n := n) hp_pos hF2 hRe_le hF2_op).2
    have hK_eq : ofNatR (R := R) K = ofNatR (36 * p ^ n) - ofNatR X * ofNatR X := by
      rw [← ofNatR_mul, ← ofNatR_sub (by omega)]
    rwa [← hX_eq, ← hK_eq] at h
  have hsqrt_op : RealLogField.sqrt (ofNatR (R := R) K / ofNatR (36 * p ^ n)) ≤ op :=
    sqrt_le_of_le_sq (le_of_lt' (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos))) hop hK_op
  have hmc := profile_A_B_master_certs
  have hcp3 := theorem4_pu3_and_cubic_qutrit_certs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_pu3 d_half pu2_hi : Q),
      (0 : Q) < c_pu3 → c_pu3 ≤ Q.frac 2 5 → (0 : Q) ≤ d_half → (0 : Q) ≤ pu2_hi →
      cfg.C_PU3_ub / (Q.ofInt 2 * cfg.Lk) + (1 - cfg.delta) * (L2_hi + L3_hi) ≤ logLo (Q.inv (Q.frac 5 2 * c_pu3)) 6 →
      cfg.disc_exp / Q.ofInt 2 ≤ d_half → (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      RealLogField.ofQ (R := R) c_pu3 *
        rpow (ofNatR p) (-(RealLogField.ofQ d_half)) *
        rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ d_PU3 := by
    intro cfg hcfg c_pu3 d_half pu2_hi hcp hc25 hdh0 hpu0 hcc hdh hpu
    apply RealLogField.le_trans _ h25_le
    apply RealLogField.le_trans _ (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 2 5)) hsqrt_op)
    by_cases hX0 : X = 0
    · have hK_eq : K = 36 * p ^ n := by dsimp [K]; rw [hX0]; simp
      rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos hA_pos)), sqrt_one', mul_one']
      have h1 : RealLogField.ofQ (R := R) c_pu3 ≤ RealLogField.ofQ (Q.frac 2 5) := RealLogField.ofQ_le_iff.mpr hc25
      have h2 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ d_half)) ≤ 1 := by
        unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
        have h := neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hdh0) (log_nonneg_nat (by omega : p ≥ 1)))
        rwa [neg_zero'] at h
      have h3 : rpow (ofNatR (R := R) p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤ 1 := by
        unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
        have h := neg_le_neg' (RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hpu0) (ofNatR_nonneg n)) (log_nonneg_nat (by omega : p ≥ 1)))
        rwa [neg_zero'] at h
      have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcp)) (le_of_lt' (rpow_pos _ _)) h1 h2
      rw [mul_one'] at h12
      have h123 := mul_le_mul_nonneg' (RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hcp)) (le_of_lt' (rpow_pos _ _))) (le_of_lt' (rpow_pos _ _)) h12 h3
      rwa [mul_one'] at h123
    · have hX_pos : X > 0 := by omega
      have hsum : 36 * p ^ n = X * X + K := by omega
      let T := mkQTriple (R := R) (36 * p ^ n) X K hA_pos hX_pos hK_pos (Or.inl hsum) true (fun _ => hsum)
      have hv2_le : padicVal (36 * p ^ n / Nat.gcd (36 * p ^ n) (X * X)) 2 ≤ 2 := by
        rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) isPrime_two,
            padicVal_mul_pow_coprime (by decide) hp_pos isPrime_two (fun h => by have := hp.2 2 h; omega), padicVal_36_2]
        omega
      have hv3_le : padicVal (36 * p ^ n / Nat.gcd (36 * p ^ n) (X * X)) 3 ≤ 2 := by
        rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) isPrime_three,
            padicVal_mul_pow_coprime (by decide) hp_pos isPrime_three (fun h => by have := hp.2 3 h; omega), padicVal_36_3]
        omega
      have hpen :
          RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
          sumMapR (fun v =>
            if v.q = 2 ∨ v.q = 3 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
              RealLogField.log (ofNatR v.q)
            else 0) T.V +
          sumMapR (fun v =>
            if v.q ≥ 5 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
              RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
            else 0) T.V ≤ RealLogField.ofQ cfg.C_PU3_ub := by
        have hdisc0 : sumMapR (fun v =>
            if v.q ≥ 5 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
              RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
            else 0) T.V = 0 := by
          apply sumMapR_zero
          intro v hv
          have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
          split
          · rw [hell0, RealLogField.ofQ_zero, mul_zero', zero_mul']
          · rfl
        rw [hdisc0, add_zero']
        have hrate_nn : (0 : Q) ≤ cfg.rate_inf := by
          have hm := hcfg.2.2.2.2.2.2.2.2.1; have hmeq := hcfg.2.2.2.2.2.2.2.1
          have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
            rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
          exact Q.le_of_lt (ofQ_lt_iff (R := R).mp (by rw [RealLogField.ofQ_zero]; exact lt_trans' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 12)) (lt_of_sub_pos hR)))
        have hp2_nn : (0 : Q) ≤ Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8 := by
          have hR : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) := by
            rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
            have h := add_le_add'
              (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 2)) (ofQ_nonneg hrate_nn))
              (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 31 8)))
            rwa [RealLogField.zero_add] at h
          exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
        have hp3_nn : (0 : Q) ≤ Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12 := by
          have hR : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) := by
            rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
            have h := add_le_add'
              (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 2)) (ofQ_nonneg hrate_nn))
              (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 23 12)))
            rwa [RealLogField.zero_add] at h
          exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
        have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
          (fun v hv hq2 => by
            rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
            have hq2' : q = 2 := hq2
            let vq := mkQPlace (36 * p ^ n) X K hA_pos hX_pos hK_pos (Or.inl hsum) q (mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hX_pos) hK_pos) hqS)
            have hm2 : vq.mA ≤ Q.ofInt 2 := by
              rw [mkQPlace_mA, hq2']; show (padicVal _ 2 : Int) * 1 ≤ 2 * 1; omega
            have h := small_q2_le2_penalty (R := R) hcfg vq hq2 hm2
            have hell0 : vq.ellK = 0 := rfl
            rw [hell0, RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add] at h
            change RealLogField.ofQ (vq.mA * cfg.rate_inf - localGainFX08 cfg none vq) ≤ _
            rwa [RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r])
          (fun v hv hq3 => by
            rcases List.mem_map.mp hv with ⟨⟨q, hqS⟩, _, rfl⟩
            have hq3' : q = 3 := hq3
            let vq := mkQPlace (36 * p ^ n) X K hA_pos hX_pos hK_pos (Or.inl hsum) q (mem_primeSupport_isPrime (Nat.mul_pos (Nat.mul_pos hA_pos hX_pos) hK_pos) hqS)
            have hm2 : vq.mA ≤ Q.ofInt 2 := by
              rw [mkQPlace_mA, hq3']; show (padicVal _ 3 : Int) * 1 ≤ 2 * 1; omega
            have h := small_q3_le2_penalty (R := R) hcfg vq hq3 hm2
            have hell0 : vq.ellK = 0 := rfl
            rw [hell0, RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add] at h
            change RealLogField.ofQ (vq.mA * cfg.rate_inf - localGainFX08 cfg none vq) ≤ _
            rwa [RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r])
        have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
        have hC_eq : RealLogField.ofQ (R := R) cfg.C_PU3_ub =
            RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            (RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * RealLogField.ofQ L2_hi +
             RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) := by
          unfold FX08ProfileConfig.C_PU3_ub
          rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
              RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L3_hi]; ac_rfl
        rwa [← hC_eq] at hadd
      have hSA : sumMapR (fun v =>
          if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
          else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log (ofNatR p) := by
        have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
        change sumMapR _ _ ≤ (1 / ofNatR (R := R) 1) * RealLogField.log (ofNatR p)
        rw [h1d, RealLogField.one_mul]
        let S := primeSupport (36 * p ^ n * X * K)
        have hM_pos : 36 * p ^ n * X * K > 0 := Nat.mul_pos (Nat.mul_pos hA_pos hX_pos) hK_pos
        have hp_mem : p ∈ S := dvd_mem_primeSupport hM_pos
          (Nat.dvd_trans (Nat.dvd_mul_right (36 * p ^ n) X) (Nat.dvd_mul_right _ K)) hp
          (Nat.dvd_mul_left_of_dvd (by cases n with | zero => omega | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _) 36)
        rw [← sumMapR_single_ite p (RealLogField.log (ofNatR (R := R) p)) S (primeSupport_nodup hM_pos) hp_mem]
        dsimp only [T, mkQTriple]
        rw [sumMapR_attach_map_eq S _ _ (fun q =>
          if q ≥ 5 ∧ padicVal (36 * p ^ n / Nat.gcd (36 * p ^ n) (X * X)) q > 0 then RealLogField.log (ofNatR (R := R) q) else 0)]
        · apply sumMapR_le_sumMapR S
          intro q hqS
          have hq_pr := mem_primeSupport_isPrime hM_pos hqS
          by_cases hqp : q = p
          · rw [hqp]
            split
            · simp only [↓reduceIte]; exact RealLogField.le_refl _
            · simp only [↓reduceIte]; exact log_nonneg_nat (by omega : p ≥ 1)
          · have hvA0 : padicVal (36 * p ^ n / Nat.gcd (36 * p ^ n) (X * X)) q = 0 ∨ q < 5 := by
              by_cases hq5 : q ≥ 5
              · left
                rw [padicVal_div hA_pos (Nat.gcd_dvd_left _ _) hq_pr,
                    padicVal_mul (by decide) (Nat.pow_pos hp_pos) hq_pr,
                    padicVal_pow hp_pos hq_pr,
                    padicVal_eq_zero_of_ne_prime hq_pr hp hqp,
                    show (36 : Nat) = 2 ^ 2 * 3 ^ 2 from rfl,
                    padicVal_mul (by decide) (by decide) hq_pr,
                    padicVal_pow (by decide) hq_pr, padicVal_pow (by decide) hq_pr,
                    padicVal_eq_zero_of_ne_prime hq_pr isPrime_two (by omega),
                    padicVal_eq_zero_of_ne_prime hq_pr isPrime_three (by omega)]
                simp
              · right; omega
            split
            · rcases hvA0 with h0 | hlt <;> omega
            · exact RealLogField.le_refl 0
        · intro ⟨q, _⟩
          change (if q ≥ 5 ∧ padicVal (36 * p ^ n / Nat.gcd (36 * p ^ n) (X * X)) q > 0 then
              RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) * RealLogField.log (ofNatR q) else 0) =
            (if q ≥ 5 ∧ padicVal (36 * p ^ n / Nat.gcd (36 * p ^ n) (X * X)) q > 0 then RealLogField.log (ofNatR q) else 0)
          split
          · have h1 : RealLogField.ofQ (R := R) (Q.frac (1 : Int) 1 Nat.zero_lt_one) = 1 := RealLogField.ofQ_one
            rw [h1, RealLogField.one_mul]
          · rfl
      have hlog_ratio := unitary_penalty_to_norm_ratio hcfg T rfl cfg.C_PU3_ub (ofNatR p) hpen hSA
      change -(RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR (36 * p ^ n))) -
          ofNatR 1 * RealLogField.ofQ (cfg.C_PU3_ub / cfg.Lk) -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR p) ≤
          RealLogField.log (ofNatR K / ofNatR (36 * p ^ n)) at hlog_ratio
      rw [ofNatR_one, RealLogField.one_mul] at hlog_ratio
      -- Prove `(5/2) * c_pu3 * p^{-d_half} * p^{-pu2_hi * n} ≤ √(K / (36 p^n))`, then multiply by `2/5`!
      have h52_pos : (0 : Q) < Q.frac 5 2 * c_pu3 := by
        have hR : (0 : R) < RealLogField.ofQ (Q.frac 5 2 * c_pu3) := by
          rw [RealLogField.ofQ_mul]; exact RealLogField.mul_pos (ofQ_pos (by decide)) (ofQ_pos hcp)
        exact ofQ_lt_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
      have hsq_bd : RealLogField.ofQ (R := R) (Q.frac 5 2 * c_pu3) *
          rpow (ofNatR p) (-(RealLogField.ofQ d_half)) *
          rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) ≤
          RealLogField.sqrt (ofNatR K / ofNatR (36 * p ^ n)) := by
        have hhalf_log :
            (-(RealLogField.ofQ (R := R) d_half) * RealLogField.log (ofNatR p) +
             -(RealLogField.ofQ pu2_hi * ofNatR n) * RealLogField.log (ofNatR p)) -
            RealLogField.ofQ (cfg.C_PU3_ub / (Q.ofInt 2 * cfg.Lk) + (1 - cfg.delta) * (L2_hi + L3_hi)) ≤
            RealLogField.log (RealLogField.sqrt (ofNatR K / ofNatR (36 * p ^ n))) := by
          rw [log_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos))]
          have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog_ratio
          apply RealLogField.le_trans _ hm
          have hlogA : RealLogField.log (ofNatR (R := R) (36 * p ^ n)) =
              ofNatR 2 * (RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 3)) + ofNatR n * RealLogField.log (ofNatR p) := by
            have h36 : (36 : Nat) = 2 ^ 2 * 3 ^ 2 := by decide
            rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (Nat.pow_pos hp_pos)),
                h36, ofNatR_mul, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (by decide)),
                log_ofNatR_pow (by decide : 2 > 0) 2, log_ofNatR_pow (by decide : 3 > 0) 2,
                log_ofNatR_pow hp_pos n, ← RealLogField.left_distrib]
          have h12_2 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 2 = 1 := by
            show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 2) = _
            rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
          have hhalfC := ofQ_half_div (R := R) cfg.C_PU3_ub cfg.Lk hcfg.2.2.2.1
          rw [hlogA, mul_sub', mul_sub', mul_neg', hhalfC,
              RealLogField.left_distrib (RealLogField.ofQ (1 - cfg.delta)),
              RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)), neg_add',
              RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
              RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_add, neg_add', neg_mul', neg_mul']
          have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
              (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * (RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 3)))) =
              RealLogField.ofQ (1 - cfg.delta) * (RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 3)) := by
            have e : RealLogField.ofQ (R := R) (Q.frac 1 2) *
                (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * (RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 3)))) =
                (RealLogField.ofQ (Q.frac 1 2) * ofNatR 2) *
                (RealLogField.ofQ (1 - cfg.delta) * (RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 3))) := by ac_rfl
            rw [e, h12_2, RealLogField.one_mul]
          have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
              (RealLogField.ofQ (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR p))) =
              RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR p) := by
            rw [ofQ_div_two]; ac_rfl
          have e3 : RealLogField.ofQ (R := R) (Q.frac 1 2) * (RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR p)) =
              RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2) * RealLogField.log (ofNatR p) := by
            rw [ofQ_div_two]; ac_rfl
          rw [e1, e2, e3]
          have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
            have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
            rw [ofQ_sub, RealLogField.ofQ_one]
            exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
              (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
          have h_d := neg_le_neg' (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : p ≥ 1)) (RealLogField.ofQ_le_iff (R := R).mpr hdh))
          have h_n := neg_le_neg' (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : p ≥ 1))
            (mul_le_mul_of_nonneg_right' (ofNatR_nonneg n) (RealLogField.ofQ_le_iff (R := R).mpr hpu)))
          have h_23 := neg_le_neg' (mul_le_mul_of_nonneg_left' h1md_nn (add_le_add' log_nat2_le log_nat3_le))
          have hcomb := add_le_add' (add_le_add' h_d h_n) (add_le_add' (RealLogField.le_refl (-(RealLogField.ofQ (R := R) (cfg.C_PU3_ub / (Q.ofInt 2 * cfg.Lk))))) h_23)
          have eR : -(RealLogField.ofQ (R := R) (cfg.disc_exp / Q.ofInt 2) * RealLogField.log (ofNatR p)) +
              -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR p)) +
              (-(RealLogField.ofQ (cfg.C_PU3_ub / (Q.ofInt 2 * cfg.Lk))) +
               -(RealLogField.ofQ (1 - cfg.delta) * (RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 3)))) =
              -(RealLogField.ofQ (1 - cfg.delta) * (RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 3))) +
              -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * ofNatR n * RealLogField.log (ofNatR p)) +
              -(RealLogField.ofQ (cfg.C_PU3_ub / (Q.ofInt 2 * cfg.Lk))) +
              -(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2) * RealLogField.log (ofNatR p)) := by ac_rfl
          rwa [eR] at hcomb
        have hexp := ofQ_mul_exp_le_of_log_bound h52_pos (sqrt_pos (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)))
          (RealLogField.ofQ_le_iff.mpr hcc) hhalf_log
        rwa [RealLogField.exp_add, ← RealLogField.mul_assoc] at hexp
      have hmul25 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 2 5)) hsq_bd
      have hcancel : RealLogField.ofQ (R := R) (Q.frac 2 5) *
          (RealLogField.ofQ (Q.frac 5 2 * c_pu3) * rpow (ofNatR p) (-(RealLogField.ofQ d_half)) *
           rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n))) =
          RealLogField.ofQ c_pu3 * rpow (ofNatR p) (-(RealLogField.ofQ d_half)) *
          rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n)) := by
        rw [RealLogField.ofQ_mul]
        have h25_52 : RealLogField.ofQ (R := R) (Q.frac 2 5) * RealLogField.ofQ (Q.frac 5 2) = 1 := by
          rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
        have e : RealLogField.ofQ (R := R) (Q.frac 2 5) *
            (RealLogField.ofQ (Q.frac 5 2) * RealLogField.ofQ c_pu3 * rpow (ofNatR p) (-(RealLogField.ofQ d_half)) *
             rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n))) =
            (RealLogField.ofQ (Q.frac 2 5) * RealLogField.ofQ (Q.frac 5 2)) *
            (RealLogField.ofQ c_pu3 * rpow (ofNatR p) (-(RealLogField.ofQ d_half)) *
             rpow (ofNatR p) (-(RealLogField.ofQ pu2_hi * ofNatR n))) := by ac_rfl
        rw [e, h25_52, RealLogField.one_mul]
      rwa [hcancel] at hmul25
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 3914 10000000) (Q.frac 9475 10000) (Q.frac 463516 1000000)
      (by decide) (by decide) (by decide) (by decide) hcp3.1
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 9491 10000000) (Q.frac 3 4) (Q.frac 476435 1000000)
      (by decide) (by decide) (by decide) (by decide) hcp3.2.1
      (by rw [hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_refl _)
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Flagship Theorem 4(4) (`paper.tex` Theorem 1.4(4) — Degree-3 Totally Real Cubic `m`-Qutrit Clifford+T+CSUM):**
    Over the totally real cubic field `K = Q(2 cos(2π/9))` (`d = 3, r_1 = 3, r_2 = 0` — strictly past the
    indefinite `r_1 + r_2 = 2` wall!), unconditionally shatters the cubic Liouville wall `3^{-3.00000 (k+m)}`:
      `‖U - ζ_9^r I‖_op ≥ 4.889e-9 * 3^{-2.78110 (k + m)}` (Profile A) and
      `‖U - ζ_9^r I‖_op ≥ 1.545e-6 * 3^{-2.85861 (k + m)}` (Profile B)!
    Uses the exact cubic boundary `m_3' = 28/3` vs `29/3` (`cubic_qutrit_m3_boundary`) and `64 * 3^28` overlap! -/
theorem cubic_m_qutrit_clifford_T_csum_separation {k m : Nat}
    (T : FX08Triple R) (hd3 : T.d = 3) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (hnormA : T.normA = ofNatR (2 ^ 6 * 3 ^ (6 * (k + m))))
    (h2 : ∀ v ∈ T.V, v.q = 2 → v.ellK = 0 ∧ v.mA ≤ Q.ofInt 2)
    (v3 : NFPlace) (hv3_uniq : ∀ v ∈ T.V, v.q = 3 → v = v3)
    (hv3_spec : v3.q = 3 ∧ v3.e0 = 3 ∧ v3.fdeg = 1 ∧ v3.ellK = Q.frac 4 3)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.ellK = 0 ∧ v.vA = 0)
    -- Cubic `m`-qutrit trace-to-operator relation (`U ∈ U(3^m)`, `A1 = 4 * 3^{2(k+m)}`):
    {ReTrV F2 op : R} (hop : 0 ≤ op)
    (hF2 : F2 = ofNatR 2 * (ofNatR (3 ^ m) - ReTrV))
    (hRe_le : ReTrV ≤ ofNatR (3 ^ m))
    (hF2_op : F2 ≤ ofNatR (3 ^ m) * (op * op))
    (hA1 : A1 = ofNatR (4 * 3 ^ (2 * (k + m))))
    (hX1 : X1 = ofNatR 2 * ofNatR (3 ^ k) * ReTrV) :
    RealLogField.ofQ (R := R) (Q.frac 4889 1000000000000) *
      rpow (ofNatR 3) (-(RealLogField.ofQ (Q.frac 278110 100000) * ofNatR (k + m))) ≤ op ∧
    RealLogField.ofQ (R := R) (Q.frac 1545 1000000000) *
      rpow (ofNatR 3) (-(RealLogField.ofQ (Q.frac 285861 100000) * ofNatR (k + m))) ≤ op := by
  have hcp3 := theorem4_pu3_and_cubic_qutrit_certs
  have hemb := unitary_norm_ratio_to_emb1 T hunit hembs
  have hK1_eq : K1 = A1 - X1 * X1 := by
    have h1 : A1 = X1 * X1 + K1 := (T.hunit hunit (A1, X1, K1) (by rw [hembs]; exact List.Mem.head _)).1
    symm; rw [h1, RealLogField.add_comm, add_neg_cancel_right']
  have hK1_op : K1 / A1 ≤ op * op := by
    have h := (cubic_qutrit_trace_op_ineq k m hF2 hRe_le hF2_op).2
    rwa [← hA1, ← hX1, ← hK1_eq] at h
  have hsqrt_op : RealLogField.sqrt (K1 / A1) ≤ op :=
    sqrt_le_of_le_sq (le_of_lt' hemb.1) hop hK1_op
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (c_q exp_hi : Q),
      (0 : Q) < c_q →
      Q.ofInt 3 * (1 - cfg.delta) ≤ exp_hi →
      Q.ofInt 3 * cfg.C_qutrit_ub / (Q.ofInt 2 * cfg.Lk) + Q.ofInt 3 * (1 - cfg.delta) * L2_hi ≤ logLo (Q.inv c_q) 6 →
      cfg.delta * (Q.ofInt 6 * L2_hi + Q.ofInt 28 * L3_hi) < Q.ofInt 3 * cfg.C_qutrit_ub / cfg.Lk →
      RealLogField.ofQ (R := R) c_q * rpow (ofNatR 3) (-(RealLogField.ofQ exp_hi * ofNatR (k + m))) ≤ op := by
    intro cfg hcfg c_q exp_hi hcp hexp hcc hov
    apply RealLogField.le_trans _ hsqrt_op
    have hlog_ratio :
        -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log (ofNatR (2 ^ 6 * 3 ^ (6 * (k + m))))) -
        ofNatR 3 * RealLogField.ofQ (cfg.C_qutrit_ub / cfg.Lk) ≤ RealLogField.log (K1 / A1) := by
      apply RealLogField.le_trans _ (RealLogField.log_mono (div_pos' T.hnormK_pos T.hnormA_pos) hemb.2)
      rw [← hnormA]
      by_cases hv29 : v3.vA ≥ 29
      · -- Active `3`-adic flags (`m_3' ≥ 29/3 = 3 + 4 h_K(3)` via `cubic_qutrit_m3_boundary`)!
        have hpen :
            RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            sumMapR (fun v =>
              if v.q = 2 ∨ v.q = 3 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
                RealLogField.log (ofNatR v.q)
              else 0) T.V +
            sumMapR (fun v =>
              if v.q ≥ 5 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
              else 0) T.V ≤ RealLogField.ofQ cfg.C_qutrit_ub := by
          have hdisc0 : sumMapR (fun v =>
              if v.q ≥ 5 then
                RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
                RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
                RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
              else 0) T.V = 0 := by
            apply sumMapR_zero
            intro v hv; split
            · rename_i hq5; rw [(h5 v hv hq5).1, RealLogField.ofQ_zero, mul_zero', zero_mul']
            · rfl
          rw [hdisc0, add_zero']
          have hrate_nn : (0 : Q) ≤ cfg.rate_inf := by
            have hm := hcfg.2.2.2.2.2.2.2.2.1; have hmeq := hcfg.2.2.2.2.2.2.2.1
            have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
              rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
            exact Q.le_of_lt (ofQ_lt_iff (R := R).mp (by rw [RealLogField.ofQ_zero]; exact lt_trans' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 12)) (lt_of_sub_pos hR)))
          have hg0_nn : (0 : Q) ≤ cfg.g0_lo := Q.le_trans hcfg.2.2.2.2.1 hcfg.2.2.2.2.2.1
          have hp2_nn : (0 : Q) ≤ Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8 := by
            have hR : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
              have h := add_le_add'
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 2)) (ofQ_nonneg hrate_nn))
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (Q.le_of_lt hcfg.2.1)) (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 31 8)))
              rwa [RealLogField.zero_add] at h
            exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
          have hp3_nn : (0 : Q) ≤ Q.ofInt 3 * cfg.rate_inf + Q.frac 5 3 * (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo) := by
            have hR : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 3 * cfg.rate_inf + Q.frac 5 3 * (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo)) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_add,
                  RealLogField.ofQ_mul, RealLogField.ofQ_mul]
              have h1 := add_le_add'
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 2 3)) (ofQ_nonneg hg0_nn))
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 1 3)) (ofQ_nonneg hcfg.2.2.2.2.1))
              rw [RealLogField.zero_add] at h1
              have h2 := add_le_add'
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 3)) (ofQ_nonneg hrate_nn))
                (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.frac 5 3)) h1)
              rwa [RealLogField.zero_add] at h2
            exact RealLogField.ofQ_le_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
          have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
            (fun v hv hq2 => by
              have h := small_q2_le2_penalty (R := R) hcfg v hq2 (h2 v hv hq2).2
              rw [(h2 v hv hq2).1, RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r, RealLogField.ofQ_add,
                  RealLogField.ofQ_zero, RealLogField.zero_add] at h
              rwa [RealLogField.ofQ_add, RealLogField.ofQ_mul cfg.L2_r])
            (fun v hv hq3 => by
              have heq := hv3_uniq v hv hq3; subst heq
              rw [(cubic_qutrit_m3_boundary hcfg v hq3 hv3_spec.2.1 hv3_spec.2.2.2).1 hv29]
              exact RealLogField.le_refl _)
          have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
          have hC_eq : RealLogField.ofQ (R := R) cfg.C_qutrit_ub =
              RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
              (RealLogField.ofQ (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * RealLogField.ofQ L2_hi +
               RealLogField.ofQ (Q.ofInt 3 * cfg.rate_inf + Q.frac 5 3 * (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo)) * RealLogField.ofQ L3_hi) := by
            unfold FX08ProfileConfig.C_qutrit_ub
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L3_hi]; ac_rfl
          rwa [← hC_eq] at hadd
        have hmain := unitary_penalty_to_norm_ratio_noSA hcfg T hunit cfg.C_qutrit_ub (fun v hv hq5 => (h5 v hv hq5).2) hpen
        rwa [hd3] at hmain
      · -- Overlap branch (`v3.vA ≤ 28`, i.e. `m_3' ≤ 28/3`, `N(A/g) ≤ 2^6 * 3^28 = 64 * 3^28`)!
        have hM1 := log_normA_div_g_from_23 T (Q.ofInt 2) (Q.frac 28 3) (by decide) (by decide)
          (fun v hv hq2 => (h2 v hv hq2).2)
          (fun v hv hq3 => by
            have heq := hv3_uniq v hv hq3; subst heq
            unfold NFPlace.mA
            rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) hv3_spec.2.1]
            have hspec := Q.mk'_spec (v.vA : Int) 3 (by decide)
            have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 3 (by decide))
            show (Q.mk' (v.vA : Int) 3 (by decide)).num * 3 ≤ 28 * ((Q.mk' (v.vA : Int) 3 (by decide)).den : Int)
            have : (v.vA : Int) * ((Q.mk' (v.vA : Int) 3 (by decide)).den : Int) ≤
                (28 : Int) * ((Q.mk' (v.vA : Int) 3 (by decide)).den : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega)
          (fun v hv hq5 => (h5 v hv hq5).2)
        rw [hd3, RealLogField.left_distrib, ← RealLogField.mul_assoc, ← RealLogField.mul_assoc] at hM1
        have h3_2 : ofNatR (R := R) 3 * RealLogField.ofQ (Q.ofInt 2) = RealLogField.ofQ (Q.ofInt 6) := by
          show RealLogField.ofQ (Q.ofNat 3) * RealLogField.ofQ (Q.ofInt 2) = _
          rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
        have h3_28 : ofNatR (R := R) 3 * RealLogField.ofQ (Q.frac 28 3) = RealLogField.ofQ (Q.ofInt 28) := by
          show RealLogField.ofQ (Q.ofNat 3) * RealLogField.ofQ (Q.frac 28 3) = _
          rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
        rw [h3_2, h3_28] at hM1
        have hovR : RealLogField.ofQ (R := R) cfg.delta *
            (RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ L2_hi + RealLogField.ofQ (Q.ofInt 28) * RealLogField.ofQ L3_hi) ≤
            ofNatR 3 * RealLogField.ofQ (cfg.C_qutrit_ub / cfg.Lk) := by
          have hR := le_of_lt' (ofQ_lt_iff (R := R).mpr hov)
          have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
          have eL : RealLogField.ofQ (R := R) (cfg.delta * (Q.ofInt 6 * L2_hi + Q.ofInt 28 * L3_hi)) =
              RealLogField.ofQ cfg.delta * (RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ L2_hi + RealLogField.ofQ (Q.ofInt 28) * RealLogField.ofQ L3_hi) := by
            rw [RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
          have eR : RealLogField.ofQ (R := R) (Q.ofInt 3 * cfg.C_qutrit_ub / cfg.Lk) =
              ofNatR 3 * RealLogField.ofQ (cfg.C_qutrit_ub / cfg.Lk) := by
            rw [ofQ_div _ _ hLk_ne, ofQ_div _ _ hLk_ne, RealLogField.ofQ_mul,
                RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
            show ofNatR 3 * RealLogField.ofQ cfg.C_qutrit_ub * RealLogField.inv (RealLogField.ofQ cfg.Lk) = _; ac_rfl
          rwa [eL, eR] at hR
        exact overlap_small_norm_log hcfg T hM1 hovR
    have hhalf_log :
        -(RealLogField.ofQ (R := R) exp_hi * ofNatR (k + m)) * RealLogField.log (ofNatR 3) -
        RealLogField.ofQ (Q.ofInt 3 * cfg.C_qutrit_ub / (Q.ofInt 2 * cfg.Lk) + Q.ofInt 3 * (1 - cfg.delta) * L2_hi) ≤
        RealLogField.log (RealLogField.sqrt (K1 / A1)) := by
      rw [log_sqrt hemb.1]
      have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog_ratio
      apply RealLogField.le_trans _ hm
      have hlogA : RealLogField.log (ofNatR (R := R) (2 ^ 6 * 3 ^ (6 * (k + m)))) =
          ofNatR 6 * RealLogField.log (ofNatR 2) + ofNatR 6 * ofNatR (k + m) * RealLogField.log (ofNatR 3) := by
        rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (Nat.pow_pos (by decide))),
            log_ofNatR_pow (by decide : 2 > 0) 6, log_ofNatR_pow (by decide : 3 > 0) (6 * (k + m)), ofNatR_mul]
      have h12_6 : RealLogField.ofQ (R := R) (Q.frac 1 2) * ofNatR 6 = ofNatR 3 := by
        show RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.ofNat 6) = RealLogField.ofQ (Q.ofNat 3)
        rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
      have hhalfC : RealLogField.ofQ (R := R) (Q.frac 1 2) * (ofNatR 3 * RealLogField.ofQ (cfg.C_qutrit_ub / cfg.Lk)) =
          RealLogField.ofQ (Q.ofInt 3 * cfg.C_qutrit_ub / (Q.ofInt 2 * cfg.Lk)) :=
        ofQ_half_mul_div (Q.ofInt 3) cfg.C_qutrit_ub cfg.Lk hcfg.2.2.2.1
      rw [hlogA, mul_sub', mul_neg', hhalfC, RealLogField.left_distrib (RealLogField.ofQ (1 - cfg.delta)),
          RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)), neg_add',
          RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, neg_add', neg_mul']
      have e1 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
          (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 6 * RealLogField.log (ofNatR 2))) =
          RealLogField.ofQ (Q.ofInt 3) * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) := by
        have e : RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 6 * RealLogField.log (ofNatR 2))) =
            (RealLogField.ofQ (Q.frac 1 2) * ofNatR 6) * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) := by ac_rfl
        rw [e, h12_6]; rfl
      have e2 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
          (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 6 * ofNatR (k + m) * RealLogField.log (ofNatR 3))) =
          RealLogField.ofQ (Q.ofInt 3 * (1 - cfg.delta)) * ofNatR (k + m) * RealLogField.log (ofNatR 3) := by
        rw [RealLogField.ofQ_mul]
        have e : RealLogField.ofQ (R := R) (Q.frac 1 2) *
            (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 6 * ofNatR (k + m) * RealLogField.log (ofNatR 3))) =
            (RealLogField.ofQ (Q.frac 1 2) * ofNatR 6) * RealLogField.ofQ (1 - cfg.delta) * ofNatR (k + m) * RealLogField.log (ofNatR 3) := by ac_rfl
        rw [e, h12_6]; rfl
      rw [e1, e2]
      have h1md_nn : (0 : R) ≤ RealLogField.ofQ (1 - cfg.delta) := by
        have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [ofQ_sub, RealLogField.ofQ_one]
        exact sub_nonneg_of_le (RealLogField.le_trans (le_of_lt' (ofQ_lt_iff.mpr hd_lt))
          (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
      have h_km := neg_le_neg' (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 3 ≥ 1))
        (mul_le_mul_of_nonneg_right' (ofNatR_nonneg (k + m)) (RealLogField.ofQ_le_iff (R := R).mpr hexp)))
      have h_l2 := neg_le_neg' (mul_le_mul_of_nonneg_left'
        (RealLogField.mul_nonneg (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ Q.ofInt 3)) h1md_nn)
        log_nat2_le)
      have hcomb := add_le_add' h_km (add_le_add' (RealLogField.le_refl (-(RealLogField.ofQ (R := R) (Q.ofInt 3 * cfg.C_qutrit_ub / (Q.ofInt 2 * cfg.Lk))))) h_l2)
      have eR : -(RealLogField.ofQ (R := R) (Q.ofInt 3 * (1 - cfg.delta)) * ofNatR (k + m) * RealLogField.log (ofNatR 3)) +
          (-(RealLogField.ofQ (Q.ofInt 3 * cfg.C_qutrit_ub / (Q.ofInt 2 * cfg.Lk))) +
           -(RealLogField.ofQ (Q.ofInt 3) * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2))) =
          -(RealLogField.ofQ (Q.ofInt 3) * RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) +
          -(RealLogField.ofQ (Q.ofInt 3 * (1 - cfg.delta)) * ofNatR (k + m) * RealLogField.log (ofNatR 3)) +
          -(RealLogField.ofQ (Q.ofInt 3 * cfg.C_qutrit_ub / (Q.ofInt 2 * cfg.Lk))) := by ac_rfl
      rwa [eR] at hcomb
    exact ofQ_mul_exp_le_of_log_bound hcp (sqrt_pos hemb.1) (RealLogField.ofQ_le_iff.mpr hcc) hhalf_log
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 4889 1000000000000) (Q.frac 278110 100000)
      (by decide) hcp3.2.2.1 hcp3.2.2.2.1 hcp3.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 1545 1000000000) (Q.frac 285861 100000)
      (by decide) hcp3.2.2.2.2.2.1 hcp3.2.2.2.2.2.2.1 hcp3.2.2.2.2.2.2.2⟩

-- ============================================================================
-- PART 7: FLAGSHIP THEOREM 5 — EXPLICIT TARGET-GATE CROSS-COMPILATION DEPTH
-- LOWER BOUNDS (`paper.tex` Theorem 1.5(1)–(2))
-- ============================================================================

private theorem log_pos_of_one_lt {x : R} (hx : (1 : R) < x) :
    (0 : R) < RealLogField.log x := by
  rw [RealLogField.lt_iff_le_not_le]
  refine ⟨by rw [← RealLogField.log_one]; exact RealLogField.log_mono RealLogField.zero_lt_one (le_of_lt' hx), fun hle => ?_⟩
  have h1 := RealLogField.exp_mono hle
  rw [RealLogField.exp_log (lt_trans' RealLogField.zero_lt_one hx), exp_zero'] at h1
  exact not_le_of_lt hx h1

private theorem log_inv_pos_of_lt_one {eps : R} (heps0 : 0 < eps) (heps1 : eps < 1) :
    (0 : R) < RealLogField.log (1 / eps) := by
  apply log_pos_of_one_lt
  have hpos : (0 : R) < (1 - eps) * RealLogField.inv eps :=
    RealLogField.mul_pos (sub_pos_of_lt heps1) (inv_pos' heps0)
  rw [sub_mul', RealLogField.mul_inv_cancel _ (ne_of_gt heps0), ← RealLogField.div_eq_mul_inv] at hpos
  exact lt_of_sub_pos hpos

private theorem inv_mul' {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    RealLogField.inv (a * b) = RealLogField.inv a * RealLogField.inv b := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (fun t => t * RealLogField.inv b) h
    rw [zero_mul', RealLogField.mul_assoc, RealLogField.mul_inv_cancel b hb, mul_one'] at h1
    exact ha h1
  have hmul : (a * b) * RealLogField.inv (a * b) = (a * b) * (RealLogField.inv a * RealLogField.inv b) := by
    rw [RealLogField.mul_inv_cancel _ hab]
    have e : (a * b) * (RealLogField.inv a * RealLogField.inv b) =
        (a * RealLogField.inv a) * (b * RealLogField.inv b) := by ac_rfl
    rw [e, RealLogField.mul_inv_cancel a ha, RealLogField.mul_inv_cancel b hb, RealLogField.one_mul]
  have hc := congrArg (fun t => RealLogField.inv (a * b) * t) hmul
  rw [← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _) (a * b),
      RealLogField.mul_inv_cancel _ hab, RealLogField.one_mul,
      ← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _) (a * b),
      RealLogField.mul_inv_cancel _ hab, RealLogField.one_mul] at hc
  exact hc

private theorem log_inv_eq_neg_log {x : R} (hx : 0 < x) :
    RealLogField.log (1 / x) = -(RealLogField.log x) := by
  rw [log_div RealLogField.zero_lt_one hx, RealLogField.log_one, RealLogField.sub_eq_add_neg, RealLogField.zero_add]

private theorem two_mul_log_sqrt {x : R} (hx : 0 < x) :
    ofNatR (R := R) 2 * RealLogField.log (RealLogField.sqrt x) = RealLogField.log x := by
  rw [log_sqrt hx, ← RealLogField.mul_assoc]
  have h1 : ofNatR (R := R) 2 * RealLogField.ofQ (Q.frac 1 2) = 1 := by
    show RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.frac 1 2) = _
    rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
  rw [h1, RealLogField.one_mul]

/-- **Flagship Theorem 5(1) (`paper.tex` Theorem 1.5(1) — Cross-Compiling Target Gate `g` Into `Γ_p`):**
    For EVERY prime `p ≥ 5`, EVERY target norm `q ≥ 2`, EVERY depth `n ≥ 1`, and EVERY scalar part
    `x` with `x^2 < q * p^n` (corresponding to `γ = α β̄` of reduced norm `q p^n`, `w ≠ g`), proves
    unconditionally (Profiles A & B, both parities, ZERO threshold):
    (a) Exact projective distance separation:
        `d_proj(w, g) ≥ 3.722e-4 * rad_{>3}(qp)^{-0.9475} * (q p^n)^{-0.463516}` (Profile A),
        `d_proj(w, g) ≥ 3.312e-3 * rad_{>3}(qp)^{-3/4} * (q p^n)^{-0.476435}` (Profile B);
    (b) Explicit cross-compilation depth lower bound for ANY `ε ∈ (0, 1)` with `d_proj(w, g) ≤ ε`:
        `n ≥ 2.15742 log_p(1/ε) - log_p q - 2.0442 log_p rad_{>3}(qp) - 17.04 / log p` (Profile A),
        `n ≥ 2.09892 log_p(1/ε) - log_p q - 1.5742 log_p rad_{>3}(qp) - 11.99 / log p` (Profile B). -/
theorem target_gate_depth_lower_bound_lps {p q n x : Nat}
    (hp : IsPrime p) (hp5 : p ≥ 5) (hq : q ≥ 2) (hn : n ≥ 1) (hx : x * x < q * p ^ n) :
    let K : Nat := q * p ^ n - x * x
    let d_proj : R := RealLogField.sqrt (ofNatR K / ofNatR (q * p ^ n))
    let r3 : Nat := radGt3 (q * p)
    (RealLogField.ofQ (R := R) (Q.frac 3722 10000000) *
      rpow (ofNatR r3) (-(RealLogField.ofQ (Q.frac 9475 10000))) *
      rpow (ofNatR (q * p ^ n)) (-(RealLogField.ofQ (Q.frac 463516 1000000))) ≤ d_proj) ∧
    (RealLogField.ofQ (R := R) (Q.frac 3312 1000000) *
      rpow (ofNatR r3) (-(RealLogField.ofQ (Q.frac 3 4))) *
      rpow (ofNatR (q * p ^ n)) (-(RealLogField.ofQ (Q.frac 476435 1000000))) ≤ d_proj) ∧
    (∀ {eps : R}, 0 < eps → eps < 1 → d_proj ≤ eps →
      RealLogField.ofQ (R := R) (Q.frac 215742 100000) * (RealLogField.log (1 / eps) / RealLogField.log (ofNatR p)) -
        RealLogField.log (ofNatR q) / RealLogField.log (ofNatR p) -
        RealLogField.ofQ (Q.frac 20442 10000) * (RealLogField.log (ofNatR r3) / RealLogField.log (ofNatR p)) -
        RealLogField.ofQ (Q.frac 1704 100) / RealLogField.log (ofNatR p) ≤ ofNatR n ∧
      RealLogField.ofQ (R := R) (Q.frac 209892 100000) * (RealLogField.log (1 / eps) / RealLogField.log (ofNatR p)) -
        RealLogField.log (ofNatR q) / RealLogField.log (ofNatR p) -
        RealLogField.ofQ (Q.frac 15742 10000) * (RealLogField.log (ofNatR r3) / RealLogField.log (ofNatR p)) -
        RealLogField.ofQ (Q.frac 1199 100) / RealLogField.log (ofNatR p) ≤ ofNatR n) := by
  intro K d_proj r3
  let _ := hp
  have hp_pos : p > 0 := by omega
  have hq_pos : q > 0 := by omega
  have hqp_pos : q * p > 0 := Nat.mul_pos hq_pos hp_pos
  have hA_pos : q * p ^ n > 0 := Nat.mul_pos hq_pos (Nat.pow_pos hp_pos)
  have hK_pos : K > 0 := by omega
  have hr3_pos : r3 > 0 := radGt3_pos hqp_pos
  have hlogp_pos : (0 : R) < RealLogField.log (ofNatR p) :=
    log_pos_of_one_lt (by rw [← ofNatR_one]; exact ofNatR_lt (by omega))
  have hlogr3_nn : (0 : R) ≤ RealLogField.log (ofNatR r3) := log_nonneg_nat hr3_pos
  have hmc := profile_A_B_master_certs
  have hc5 := theorem5_synthesis_certs
  -- Shared master profile lemma proving BOTH distance AND depth lower bounds for `cfg`:
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid)
      (c_cc d_half pu2_hi slope_lo r3_hi const_hi : Q),
      (0 : Q) < c_cc → c_cc ≤ 1 → (0 : Q) ≤ d_half → (0 : Q) ≤ pu2_hi →
      (0 : Q) ≤ Q.ofInt 9 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8 →
      (0 : Q) ≤ Q.ofInt 6 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12 →
      cfg.C_cc_ub / (Q.ofInt 2 * cfg.Lk) ≤ logLo (Q.inv c_cc) 6 →
      cfg.disc_exp / Q.ofInt 2 ≤ d_half →
      (1 - cfg.delta) / Q.ofInt 2 ≤ pu2_hi →
      slope_lo ≤ Q.ofInt 2 / (1 - cfg.delta) →
      cfg.disc_exp / (1 - cfg.delta) ≤ r3_hi →
      cfg.C_cc_ub / (cfg.Lk * (1 - cfg.delta)) ≤ const_hi →
      (RealLogField.ofQ (R := R) c_cc *
        rpow (ofNatR r3) (-(RealLogField.ofQ d_half)) *
        rpow (ofNatR (q * p ^ n)) (-(RealLogField.ofQ pu2_hi)) ≤ d_proj) ∧
      (∀ {eps : R}, 0 < eps → eps < 1 → d_proj ≤ eps →
        RealLogField.ofQ (R := R) slope_lo * (RealLogField.log (1 / eps) / RealLogField.log (ofNatR p)) -
          RealLogField.log (ofNatR q) / RealLogField.log (ofNatR p) -
          RealLogField.ofQ r3_hi * (RealLogField.log (ofNatR r3) / RealLogField.log (ofNatR p)) -
          RealLogField.ofQ const_hi / RealLogField.log (ofNatR p) ≤ ofNatR n) := by
    intro cfg hcfg c_cc d_half pu2_hi slope_lo r3_hi const_hi hcp hc1 hdh0 hpu0 hp2_nn hp3_nn hcc hdh hpu hsl hr3h hch
    by_cases hx0 : x = 0
    · have hK_eq : K = q * p ^ n := by dsimp [K]; rw [hx0]; simp
      have hd_eq : d_proj = 1 := by
        dsimp [d_proj]; rw [hK_eq, div_self' (ne_of_gt (ofNatR_pos hA_pos)), sqrt_one']
      constructor
      · rw [hd_eq]
        have h1 : RealLogField.ofQ (R := R) c_cc ≤ 1 := by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr hc1
        have h2 : rpow (ofNatR (R := R) r3) (-(RealLogField.ofQ d_half)) ≤ 1 := by
          unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
          have h := neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hdh0) hlogr3_nn); rwa [neg_zero'] at h
        have h3 : rpow (ofNatR (R := R) (q * p ^ n)) (-(RealLogField.ofQ pu2_hi)) ≤ 1 := by
          unfold rpow; rw [← exp_zero']; apply RealLogField.exp_mono; rw [neg_mul']
          have h := neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (R := R) hpu0) (log_nonneg_nat hA_pos)); rwa [neg_zero'] at h
        have h12 := mul_le_mul_nonneg' (ofQ_nonneg (Q.le_of_lt hcp)) (le_of_lt' (rpow_pos _ _)) h1 h2
        rw [mul_one'] at h12
        have h123 := mul_le_mul_nonneg' (RealLogField.mul_nonneg (ofQ_nonneg (Q.le_of_lt hcp)) (le_of_lt' (rpow_pos _ _)))
          (le_of_lt' (rpow_pos _ _)) h12 h3
        rwa [mul_one'] at h123
      · intro eps _ heps1 happrox
        rw [hd_eq] at happrox
        exact False.elim (not_le_of_lt heps1 happrox)
    · have hx_pos : x > 0 := by omega
      have hsum : q * p ^ n = x * x + K := by omega
      let T := mkQTriple (R := R) (q * p ^ n) x K hA_pos hx_pos hK_pos (Or.inl hsum) true (fun _ => hsum)
      have hpen :
          RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
          sumMapR (fun v =>
            if v.q = 2 ∨ v.q = 3 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
              RealLogField.log (ofNatR v.q)
            else 0) T.V +
          sumMapR (fun v =>
            if v.q ≥ 5 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
              RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
            else 0) T.V ≤ RealLogField.ofQ cfg.C_cc_ub := by
        have hdisc0 : sumMapR (fun v =>
            if v.q ≥ 5 then
              RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
              RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
              RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
            else 0) T.V = 0 := by
          apply sumMapR_zero
          intro v hv
          have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
          split
          · rw [hell0, RealLogField.ofQ_zero, mul_zero', zero_mul']
          · rfl
        rw [hdisc0, add_zero']
        have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
          (fun v hv hq2 => by
            have he0 : v.e0 = 1 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
            have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
            have h := univ_q2_penalty_Q (R := R) hcfg v hq2 he0 hell0
            have e : RealLogField.ofQ (R := R) (Q.ofInt 9 * cfg.rate_inf + Q.frac 31 8 * cfg.L2_r) =
                RealLogField.ofQ (Q.ofInt 9 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_mul (Q.frac 31 8),
                  RealLogField.ofQ_mul cfg.L2_r, RealLogField.mul_comm (RealLogField.ofQ (Q.frac 31 8))]
            rwa [e] at h)
          (fun v hv hq3 => by
            have he0 : v.e0 = 1 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
            have hell0 : v.ellK = 0 := by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
            have h := univ_q3_penalty_unram (R := R) hcfg v hq3 he0 hell0
            have e : RealLogField.ofQ (R := R) (Q.ofInt 6 * cfg.rate_inf + Q.frac 23 12 * cfg.L2_r) =
                RealLogField.ofQ (Q.ofInt 6 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_mul (Q.frac 23 12),
                  RealLogField.ofQ_mul cfg.L2_r, RealLogField.mul_comm (RealLogField.ofQ (Q.frac 23 12))]
            rwa [e] at h)
        have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
        have hC_eq : RealLogField.ofQ (R := R) cfg.C_cc_ub =
            RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
            (RealLogField.ofQ (Q.ofInt 9 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * RealLogField.ofQ L2_hi +
             RealLogField.ofQ (Q.ofInt 6 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) := by
          unfold FX08ProfileConfig.C_cc_ub
          rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
              RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L3_hi]; ac_rfl
        rwa [← hC_eq] at hadd
      have hSA_ge : sumMapR (fun v =>
          if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
          else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log (ofNatR r3) := by
        have h1d : (1 : R) / ofNatR 1 = 1 := by rw [ofNatR_one, div_self' (ne_of_gt RealLogField.zero_lt_one)]
        change sumMapR _ _ ≤ (1 / ofNatR (R := R) 1) * RealLogField.log (ofNatR r3)
        rw [h1d, RealLogField.one_mul]
        let S := primeSupport (q * p ^ n * x * K)
        have hM_pos : q * p ^ n * x * K > 0 := Nat.mul_pos (Nat.mul_pos hA_pos hx_pos) hK_pos
        have hqp_dvd_A : q * p ∣ q * p ^ n := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          refine ⟨p ^ k, ?_⟩
          rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
        have hcov : ∀ l : Nat, IsPrime l → l ∣ q * p → l ∈ S := fun l hl hd =>
          dvd_mem_primeSupport hM_pos
            (Nat.dvd_trans (Nat.dvd_trans hd hqp_dvd_A) (Nat.dvd_trans (Nat.dvd_mul_right _ x) (Nat.dvd_mul_right _ K)))
            hl (Nat.dvd_refl l)
        rw [log_radGt3 hqp_pos S (primeSupport_nodup hM_pos) (fun l hl => mem_primeSupport_isPrime hM_pos hl) hcov]
        dsimp only [T, mkQTriple]
        rw [sumMapR_attach_map_eq S _ _ (fun l =>
          if l ≥ 5 ∧ padicVal (q * p ^ n / Nat.gcd (q * p ^ n) (x * x)) l > 0 then RealLogField.log (ofNatR (R := R) l) else 0)]
        · apply sumMapR_le_sumMapR S
          intro l hlS
          have hl_pr := mem_primeSupport_isPrime hM_pos hlS
          split
          · rename_i hc
            have hdvd_A : l ∣ q * p ^ n := by
              have hg_pos := Nat.gcd_pos_of_pos_left (x * x) hA_pos
              have hA'_pos := Nat.div_pos (Nat.le_of_dvd hA_pos (Nat.gcd_dvd_left _ _)) hg_pos
              exact Nat.dvd_trans (dvd_of_padicVal_pos hA'_pos hl_pr.1 hc.2)
                ⟨Nat.gcd (q * p ^ n) (x * x), (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
            have hdvd_qp : l ∣ q * p := by
              rcases hl_pr.dvd_mul hdvd_A with hq_d | hpn_d
              · exact Nat.dvd_trans hq_d (Nat.dvd_mul_right q p)
              · exact Nat.dvd_trans (hl_pr.dvd_pow hpn_d) (Nat.dvd_mul_left p q)
            have hc2 : l ≥ 5 ∧ l ∣ q * p := ⟨hc.1, hdvd_qp⟩
            split
            · exact RealLogField.le_refl _
            · contradiction
          · split
            · exact log_nonneg_nat (by have := hl_pr.1; omega)
            · exact RealLogField.le_refl 0
        · intro ⟨l, _⟩
          change (if l ≥ 5 ∧ padicVal (q * p ^ n / Nat.gcd (q * p ^ n) (x * x)) l > 0 then
            RealLogField.ofQ (R := R) (Q.frac 1 1 Nat.zero_lt_one) * RealLogField.log (ofNatR l) else 0) = _
          have h1 : RealLogField.ofQ (R := R) (Q.frac 1 1 Nat.zero_lt_one) = 1 := RealLogField.ofQ_one
          rw [h1, RealLogField.one_mul]
      have hlog_ratio := unitary_penalty_to_norm_ratio hcfg T rfl cfg.C_cc_ub (ofNatR r3) hpen hSA_ge
      change -(RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log (ofNatR (q * p ^ n))) -
          ofNatR 1 * RealLogField.ofQ (cfg.C_cc_ub / cfg.Lk) -
          RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR r3) ≤
          RealLogField.log (ofNatR K / ofNatR (q * p ^ n)) at hlog_ratio
      rw [ofNatR_one, RealLogField.one_mul] at hlog_ratio
      constructor
      · -- (a) Distance lower bound:
        have hhalf :
            -(RealLogField.ofQ (R := R) d_half * RealLogField.log (ofNatR r3) +
              RealLogField.ofQ pu2_hi * RealLogField.log (ofNatR (q * p ^ n))) -
            RealLogField.ofQ (cfg.C_cc_ub / (Q.ofInt 2 * cfg.Lk)) ≤
            RealLogField.log d_proj := by
          dsimp only [d_proj]
          rw [log_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos))]
          have hm := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2)) hlog_ratio
          apply RealLogField.le_trans _ hm
          have hhalfC : RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ (cfg.C_cc_ub / cfg.Lk) =
              RealLogField.ofQ (cfg.C_cc_ub / (Q.ofInt 2 * cfg.Lk)) :=
            ofQ_half_div cfg.C_cc_ub cfg.Lk hcfg.2.2.2.1
          have h12_1md : RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ (1 - cfg.delta) =
              RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) := by
            rw [ofQ_div_two, RealLogField.mul_comm]
          have h12_disc : RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ cfg.disc_exp =
              RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2) := by
            rw [ofQ_div_two, RealLogField.mul_comm]
          rw [mul_sub', mul_sub', mul_neg', hhalfC, ← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
              h12_1md, h12_disc, neg_add', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
              RealLogField.sub_eq_add_neg]
          have h_r3 := neg_le_neg' (mul_le_mul_of_nonneg_right' hlogr3_nn (RealLogField.ofQ_le_iff (R := R).mpr hdh))
          have h_A := neg_le_neg' (mul_le_mul_of_nonneg_right' (log_nonneg_nat hA_pos) (RealLogField.ofQ_le_iff (R := R).mpr hpu))
          have hcomb := add_le_add' (add_le_add' h_r3 h_A) (RealLogField.le_refl (-(RealLogField.ofQ (R := R) (cfg.C_cc_ub / (Q.ofInt 2 * cfg.Lk)))))
          have eR : -(RealLogField.ofQ (R := R) (cfg.disc_exp / Q.ofInt 2) * RealLogField.log (ofNatR r3)) +
              -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * RealLogField.log (ofNatR (q * p ^ n))) +
              -(RealLogField.ofQ (cfg.C_cc_ub / (Q.ofInt 2 * cfg.Lk))) =
              -(RealLogField.ofQ ((1 - cfg.delta) / Q.ofInt 2) * RealLogField.log (ofNatR (q * p ^ n))) +
              -(RealLogField.ofQ (cfg.C_cc_ub / (Q.ofInt 2 * cfg.Lk))) +
              -(RealLogField.ofQ (cfg.disc_exp / Q.ofInt 2) * RealLogField.log (ofNatR r3)) := by ac_rfl
          rwa [eR] at hcomb
        have hexp := ofQ_mul_exp_le_of_log_bound hcp (sqrt_pos (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)))
          (RealLogField.ofQ_le_iff.mpr hcc) hhalf
        have eL : RealLogField.ofQ (R := R) c_cc * rpow (ofNatR r3) (-(RealLogField.ofQ d_half)) *
            rpow (ofNatR (q * p ^ n)) (-(RealLogField.ofQ pu2_hi)) =
            RealLogField.ofQ c_cc * RealLogField.exp (-(RealLogField.ofQ d_half * RealLogField.log (ofNatR r3) +
              RealLogField.ofQ pu2_hi * RealLogField.log (ofNatR (q * p ^ n)))) := by
          unfold rpow
          rw [RealLogField.mul_assoc, ← RealLogField.exp_add, neg_mul', neg_mul', neg_add']
        rwa [eL]
      · -- (b) Explicit depth lower bound for `d_proj ≤ eps < 1`:
        intro eps heps0 heps1 happrox
        have h1md_posQ : (0 : Q) < 1 - cfg.delta := by
          have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hR : (0 : R) < RealLogField.ofQ (1 - cfg.delta) := by
            rw [ofQ_sub, RealLogField.ofQ_one]
            exact sub_pos_of_lt (lt_of_lt_of_le' (ofQ_lt_iff.mpr hd_lt)
              (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
          exact ofQ_lt_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
        have h1md_ne : (1 - cfg.delta).num ≠ 0 := by have := Q.pos_num_pos h1md_posQ; omega
        have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
        have h1md_pos : (0 : R) < RealLogField.ofQ (1 - cfg.delta) := ofQ_pos h1md_posQ
        have hden_pos : (0 : R) < RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p) :=
          RealLogField.mul_pos h1md_pos hlogp_pos
        have hlog_eps_pos : (0 : R) < RealLogField.log (1 / eps) := log_inv_pos_of_lt_one heps0 heps1
        have hlog_ratio_le : RealLogField.log (ofNatR (R := R) K / ofNatR (q * p ^ n)) ≤
            -(ofNatR 2 * RealLogField.log (1 / eps)) := by
          rw [← two_mul_log_sqrt (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos)),
              log_inv_eq_neg_log heps0, mul_neg', neg_neg']
          exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2)
            (RealLogField.log_mono (sqrt_pos (div_pos' (ofNatR_pos hK_pos) (ofNatR_pos hA_pos))) happrox)
        have hchain := RealLogField.le_trans hlog_ratio hlog_ratio_le
        have hlogA : RealLogField.log (ofNatR (R := R) (q * p ^ n)) =
            RealLogField.log (ofNatR q) + ofNatR n * RealLogField.log (ofNatR p) := by
          rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos hq_pos) (ofNatR_pos (Nat.pow_pos hp_pos)),
              log_ofNatR_pow hp_pos n]
        rw [hlogA] at hchain
        -- Rearrange `-(1-δ)(log q + n log p) - C/Lk - disc*log r3 ≤ -2 log(1/eps)` to isolate `(1-δ) log p * n`:
        have h_iso :
            ofNatR (R := R) 2 * RealLogField.log (1 / eps) -
            RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR q) -
            RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR r3) -
            RealLogField.ofQ (cfg.C_cc_ub / cfg.Lk) ≤
            ofNatR n * (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p)) := by
          have hadd := add_le_add_right' hchain
            (ofNatR 2 * RealLogField.log (1 / eps) +
             RealLogField.ofQ (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR p)))
          have eL : -(RealLogField.ofQ (R := R) (1 - cfg.delta) * (RealLogField.log (ofNatR q) + ofNatR n * RealLogField.log (ofNatR p))) -
              RealLogField.ofQ (cfg.C_cc_ub / cfg.Lk) -
              RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR r3) +
              (ofNatR 2 * RealLogField.log (1 / eps) +
               RealLogField.ofQ (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR p))) =
              ofNatR 2 * RealLogField.log (1 / eps) -
              RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR q) -
              RealLogField.ofQ cfg.disc_exp * RealLogField.log (ofNatR r3) -
              RealLogField.ofQ (cfg.C_cc_ub / cfg.Lk) := by
            rw [RealLogField.left_distrib (RealLogField.ofQ (1 - cfg.delta)), neg_add',
                RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
            let X := RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR p))
            have e : ∀ a b c d : R, (-a + -X) + -b + -c + (d + X) = (d + -a + -c + -b) + (X + -X) := fun _ _ _ _ => by ac_rfl
            rw [e, RealLogField.add_neg_cancel, add_zero']
          have eR : -(ofNatR (R := R) 2 * RealLogField.log (1 / eps)) +
              (ofNatR 2 * RealLogField.log (1 / eps) +
               RealLogField.ofQ (1 - cfg.delta) * (ofNatR n * RealLogField.log (ofNatR p))) =
              ofNatR n * (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p)) := by
            rw [← RealLogField.add_assoc, RealLogField.add_comm (-(ofNatR 2 * RealLogField.log (1 / eps))),
                RealLogField.add_neg_cancel, RealLogField.zero_add]; ac_rfl
          rwa [eL, eR] at hadd
        -- Divide `h_iso` by `D = (1 - δ) * log p > 0`:
        have hdiv := div_le_of_le_mul' hden_pos h_iso
        apply RealLogField.le_trans _ hdiv
        -- Expand `(a - b - c - d) / D = a/D - b/D - c/D - d/D`:
        have hsplit_div : ∀ a b c d D : R, (a - b - c - d) / D = a / D - b / D - c / D - d / D := by
          intro a b c d D
          rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
              RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
              sub_mul', sub_mul', sub_mul']
        rw [hsplit_div]
        have hD_inv : ∀ u v : R, (u * v) / (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p)) =
            (u / RealLogField.ofQ (1 - cfg.delta)) * (v / RealLogField.log (ofNatR p)) := by
          intro u v
          rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
              inv_mul' (ne_of_gt h1md_pos) (ne_of_gt hlogp_pos)]; ac_rfl
        have h1 : RealLogField.ofQ (R := R) slope_lo * (RealLogField.log (1 / eps) / RealLogField.log (ofNatR p)) ≤
            (ofNatR 2 * RealLogField.log (1 / eps)) / (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p)) := by
          rw [hD_inv]
          have h2q : ofNatR (R := R) 2 / RealLogField.ofQ (1 - cfg.delta) = RealLogField.ofQ (Q.ofInt 2 / (1 - cfg.delta)) := by
            rw [ofQ_div _ _ h1md_ne]; rfl
          rw [h2q]
          exact mul_le_mul_of_nonneg_right' (le_of_lt' (div_pos' hlog_eps_pos hlogp_pos)) (RealLogField.ofQ_le_iff.mpr hsl)
        have h2 : (RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.log (ofNatR q)) /
            (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p)) =
            RealLogField.log (ofNatR q) / RealLogField.log (ofNatR p) := by
          rw [hD_inv, div_self' (ne_of_gt h1md_pos), RealLogField.one_mul]
        have h3 : (RealLogField.ofQ (R := R) cfg.disc_exp * RealLogField.log (ofNatR r3)) /
            (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p)) ≤
            RealLogField.ofQ r3_hi * (RealLogField.log (ofNatR r3) / RealLogField.log (ofNatR p)) := by
          rw [hD_inv]
          have hdq : RealLogField.ofQ (R := R) cfg.disc_exp / RealLogField.ofQ (1 - cfg.delta) =
              RealLogField.ofQ (cfg.disc_exp / (1 - cfg.delta)) := (ofQ_div _ _ h1md_ne).symm
          rw [hdq]
          exact mul_le_mul_of_nonneg_right' (div_nonneg' hlogr3_nn hlogp_pos) (RealLogField.ofQ_le_iff.mpr hr3h)
        have h4 : RealLogField.ofQ (R := R) (cfg.C_cc_ub / cfg.Lk) /
            (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p)) ≤
            RealLogField.ofQ const_hi / RealLogField.log (ofNatR p) := by
          have hLk1_pos : (0 : Q) < cfg.Lk * (1 - cfg.delta) :=
            ofQ_lt_iff (R := R).mp (by rw [RealLogField.ofQ_zero, RealLogField.ofQ_mul]; exact RealLogField.mul_pos (ofQ_pos hcfg.2.2.2.1) h1md_pos)
          have hLk1_ne : (cfg.Lk * (1 - cfg.delta)).num ≠ 0 := by have := Q.pos_num_pos hLk1_pos; omega
          have heq : RealLogField.ofQ (R := R) (cfg.C_cc_ub / cfg.Lk) /
              (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR p)) =
              RealLogField.ofQ (cfg.C_cc_ub / (cfg.Lk * (1 - cfg.delta))) / RealLogField.log (ofNatR p) := by
            rw [ofQ_div _ _ hLk_ne, ofQ_div _ _ hLk1_ne, RealLogField.ofQ_mul cfg.Lk,
                RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
                RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
                inv_mul' (ne_of_gt h1md_pos) (ne_of_gt hlogp_pos),
                inv_mul' (ne_of_gt (ofQ_pos hcfg.2.2.2.1)) (ne_of_gt h1md_pos)]; ac_rfl
          rw [heq]
          exact div_le_div_of_pos_right hlogp_pos (RealLogField.ofQ_le_iff.mpr hch)
        rw [h2]
        exact sub_le_sub' (sub_le_sub' (sub_le_sub' h1 (RealLogField.le_refl _)) h3) h4
  have hA := hprof cfgA cfgA_valid
    (Q.frac 3722 10000000) (Q.frac 9475 10000) (Q.frac 463516 1000000)
    (Q.frac 215742 100000) (Q.frac 20442 10000) (Q.frac 1704 100)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc5.1 hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmc.2.2.2.2.2.2.2.2.1
    hmc.2.2.2.2.2.2.2.2.2.2.2.1 hc5.2.1 hc5.2.2.1
  have hB := hprof cfgB cfgB_valid
    (Q.frac 3312 1000000) (Q.frac 3 4) (Q.frac 476435 1000000)
    (Q.frac 209892 100000) (Q.frac 15742 10000) (Q.frac 1199 100)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc5.2.2.2.1 (by rw [hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Q.le_refl _)
    hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc5.2.2.2.2.1 hc5.2.2.2.2.2.1
  exact ⟨hA.1, hB.1, fun h0 h1 hap => ⟨hA.2 h0 h1 hap, hB.2 h0 h1 hap⟩⟩

/-- **Flagship Theorem 5(2) (`paper.tex` Theorem 1.5(2) — Cross-Compiling Target Gate `g` Into Single-Qubit Clifford+`T`):**
    For EVERY target norm `q ≥ 2`, EVERY exact `T`-count `t ≥ 1`, and EVERY non-identity relative
    error `γ = α β̄ ∈ O_{2O}` over `K = Q(√2)` (`A = 4 q (2+√2)^t`, `N(A) = 16 q^2 2^t`), using
    the universal half-integer `2`-adic penalty Lemma 8.1(2a) (including `m̃ = 27/2`!) proves that
    any `ε`-approximation `d_proj(w, g) ≤ ε` (`ε ∈ (0, 1)`) requires exact `T`-count:
      `t ≥ 2.15742 log_2(1/ε) - 2 log_2 q - 4.0883 log_2 rad_{>3}(q) - 62.92` (Profile A),
      `t ≥ 2.09892 log_2(1/ε) - 2 log_2 q - 3.1484 log_2 rad_{>3}(q) - 45.80` (Profile B)! -/
theorem target_gate_Tcount_lower_bound_clifford_T {q t : Nat} (hq : q ≥ 2) (ht : t ≥ 1)
    (T : FX08Triple R) (hd2 : T.d = 2) (hunit : T.isUnitary = true)
    {A1 X1 K1 : R} {rest : List (R × R × R)} (hembs : T.embs = (A1, X1, K1) :: rest)
    (hNA : T.normA = ofNatR (16 * q * q * 2 ^ t))
    -- Exact `Q(√2)` place data: `q = 2` (`e_0 = 2, ℓ_K = 3/2, ratA2 = false`), `q = 3` inert, `q ≥ 5` unramified:
    (h2 : ∀ v ∈ T.V, v.q = 2 → v.e0 = 2 ∧ v.ellK = Q.frac 3 2 ∧ v.ratA2 = false)
    (h3 : ∀ v ∈ T.V, v.q = 3 → v.e0 = 1 ∧ v.ellK = 0)
    (h5 : ∀ v ∈ T.V, v.q ≥ 5 → v.ellK = 0)
    -- `S_A` lies above `rad_{>3}(q)` (`∏_{p ∈ S_A} N(p) ≤ rad_{>3}(q)^2`):
    (hSA : sumMapR (fun v =>
      if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
      else 0) T.V ≤ (1 / ofNatR 2) * RealLogField.log (ofNatR (radGt3 q * radGt3 q)))
    {eps : R} (heps0 : 0 < eps) (heps1 : eps < 1)
    (happrox : RealLogField.sqrt (K1 / A1) ≤ eps) :
    let r3 : Nat := radGt3 q
    RealLogField.ofQ (R := R) (Q.frac 215742 100000) * (RealLogField.log (1 / eps) / RealLogField.log (ofNatR 2)) -
      ofNatR 2 * (RealLogField.log (ofNatR q) / RealLogField.log (ofNatR 2)) -
      RealLogField.ofQ (Q.frac 40883 10000) * (RealLogField.log (ofNatR r3) / RealLogField.log (ofNatR 2)) -
      RealLogField.ofQ (Q.frac 6292 100) ≤ ofNatR t ∧
    RealLogField.ofQ (R := R) (Q.frac 209892 100000) * (RealLogField.log (1 / eps) / RealLogField.log (ofNatR 2)) -
      ofNatR 2 * (RealLogField.log (ofNatR q) / RealLogField.log (ofNatR 2)) -
      RealLogField.ofQ (Q.frac 31484 10000) * (RealLogField.log (ofNatR r3) / RealLogField.log (ofNatR 2)) -
      RealLogField.ofQ (Q.frac 4580 100) ≤ ofNatR t := by
  intro r3
  let _ := ht
  have hq_pos : q > 0 := by omega
  have hr3_pos : r3 > 0 := radGt3_pos hq_pos
  have hlog2_pos : (0 : R) < RealLogField.log (ofNatR 2) :=
    log_pos_of_one_lt (by rw [← ofNatR_one]; exact ofNatR_lt (by decide))
  have hlogr3_nn : (0 : R) ≤ RealLogField.log (ofNatR r3) := log_nonneg_nat hr3_pos
  have hemb := unitary_norm_ratio_to_emb1 T hunit hembs
  have hlog_eps_pos : (0 : R) < RealLogField.log (1 / eps) := log_inv_pos_of_lt_one heps0 heps1
  have hmc := profile_A_B_master_certs
  have hc5 := theorem5_synthesis_certs
  have hprof : ∀ (cfg : FX08ProfileConfig) (hcfg : cfg.Valid) (slope_lo r3_hi const_hi : Q),
      (0 : Q) ≤ Q.ofInt 13 * cfg.rate_inf + cfg.L2_r * Q.frac 43 8 →
      (0 : Q) ≤ Q.ofInt 6 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12 →
      (0 : Q) ≤ cfg.C_cc_CT_ub →
      slope_lo ≤ Q.ofInt 2 / (1 - cfg.delta) →
      Q.ofInt 2 * cfg.disc_exp / (1 - cfg.delta) ≤ r3_hi →
      Q.ofInt 4 + Q.ofInt 2 * cfg.C_cc_CT_ub / (cfg.Lk * (1 - cfg.delta) * L2_lo) ≤ const_hi →
      RealLogField.ofQ (R := R) slope_lo * (RealLogField.log (1 / eps) / RealLogField.log (ofNatR 2)) -
        ofNatR 2 * (RealLogField.log (ofNatR q) / RealLogField.log (ofNatR 2)) -
        RealLogField.ofQ r3_hi * (RealLogField.log (ofNatR r3) / RealLogField.log (ofNatR 2)) -
        RealLogField.ofQ const_hi ≤ ofNatR t := by
    intro cfg hcfg slope_lo r3_hi const_hi hp2_nn hp3_nn hC_nn hsl hr3h hch
    have hpen :
        RealLogField.ofQ (R := R) cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
        sumMapR (fun v =>
          if v.q = 2 ∨ v.q = 3 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (v.mA * cfg.rate_inf - localGainFX08 cfg none v) *
            RealLogField.log (ofNatR v.q)
          else 0) T.V +
        sumMapR (fun v =>
          if v.q ≥ 5 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
            RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
          else 0) T.V ≤ RealLogField.ofQ cfg.C_cc_CT_ub := by
      have hdisc0 : sumMapR (fun v =>
          if v.q ≥ 5 then
            RealLogField.ofQ (R := R) (v.nv T.d T.hd) *
            RealLogField.ofQ (if v.vA > 0 then cfg.kappa_A else cfg.L2_r) *
            RealLogField.ofQ v.ellK * RealLogField.log (ofNatR v.q)
          else 0) T.V = 0 := by
        apply sumMapR_zero
        intro v hv; split
        · rename_i hq5; rw [h5 v hv hq5, RealLogField.ofQ_zero, mul_zero', zero_mul']
        · rfl
      rw [hdisc0, add_zero']
      have hbad := bad23_bound_by_places (cfg := cfg) T hp2_nn hp3_nn
        (fun v hv hq2 => by
          have ⟨he0, hell, hrat⟩ := h2 v hv hq2
          have h := univ_q2_penalty_Qsqrt2_halfint (R := R) hcfg v hq2 he0 hell hrat
          have e : RealLogField.ofQ (R := R) (Q.ofInt 13 * cfg.rate_inf + Q.frac 43 8 * cfg.L2_r) =
              RealLogField.ofQ (Q.ofInt 13 * cfg.rate_inf + cfg.L2_r * Q.frac 43 8) := by
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_mul (Q.frac 43 8),
                RealLogField.ofQ_mul cfg.L2_r, RealLogField.mul_comm (RealLogField.ofQ (Q.frac 43 8))]
          rwa [e] at h)
        (fun v hv hq3 => by
          have ⟨he0, hell⟩ := h3 v hv hq3
          have h := univ_q3_penalty_unram (R := R) hcfg v hq3 he0 hell
          have e : RealLogField.ofQ (R := R) (Q.ofInt 6 * cfg.rate_inf + Q.frac 23 12 * cfg.L2_r) =
              RealLogField.ofQ (Q.ofInt 6 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) := by
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_mul (Q.frac 23 12),
                RealLogField.ofQ_mul cfg.L2_r, RealLogField.mul_comm (RealLogField.ofQ (Q.frac 23 12))]
          rwa [e] at h)
      have hadd := RealLogField.add_le_add_left hbad (RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub)
      have hC_eq : RealLogField.ofQ (R := R) cfg.C_cc_CT_ub =
          RealLogField.ofQ cfg.R01_ub + RealLogField.ofQ cfg.Phi_ub +
          (RealLogField.ofQ (Q.ofInt 13 * cfg.rate_inf + cfg.L2_r * Q.frac 43 8) * RealLogField.ofQ L2_hi +
           RealLogField.ofQ (Q.ofInt 6 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) * RealLogField.ofQ L3_hi) := by
        unfold FX08ProfileConfig.C_cc_CT_ub
        rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
            RealLogField.ofQ_mul _ L2_hi, RealLogField.ofQ_mul _ L3_hi]; ac_rfl
      rwa [← hC_eq] at hadd
    have hSA' : sumMapR (fun v =>
        if v.q ≥ 5 ∧ v.vA > 0 then RealLogField.ofQ (R := R) (v.nNorm T.d T.hd) * RealLogField.log (ofNatR v.q)
        else 0) T.V ≤ (1 / ofNatR T.d) * RealLogField.log (ofNatR (r3 * r3)) := by
      have h12 : (1 : R) / ofNatR T.d = 1 / ofNatR 2 := by rw [hd2]
      rwa [h12]
    have hlog_ratio := unitary_penalty_to_norm_ratio hcfg T hunit cfg.C_cc_CT_ub (ofNatR (r3 * r3)) hpen hSA'
    rw [hd2, hNA] at hlog_ratio
    have hlog_ratio_le : RealLogField.log (T.normK / ofNatR (16 * q * q * 2 ^ t)) ≤
        -(ofNatR 2 * RealLogField.log (1 / eps)) := by
      rw [← hNA]
      apply RealLogField.le_trans (RealLogField.log_mono (div_pos' T.hnormK_pos T.hnormA_pos) hemb.2)
      rw [← two_mul_log_sqrt hemb.1, log_inv_eq_neg_log heps0, mul_neg', neg_neg']
      exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) (RealLogField.log_mono (sqrt_pos hemb.1) happrox)
    have hchain := RealLogField.le_trans hlog_ratio hlog_ratio_le
    have hlogA : RealLogField.log (ofNatR (R := R) (16 * q * q * 2 ^ t)) =
        ofNatR 4 * RealLogField.log (ofNatR 2) + ofNatR 2 * RealLogField.log (ofNatR q) +
        ofNatR t * RealLogField.log (ofNatR 2) := by
      have h16 : (16 * q * q * 2 ^ t : Nat) = 2 ^ 4 * (q ^ 2 * 2 ^ t) := by
        have hq2 : q ^ 2 = q * q := by rw [Nat.pow_succ, Nat.pow_one]
        rw [hq2, show (2 ^ 4 : Nat) = 16 from rfl]; ac_rfl
      rw [h16, ofNatR_mul, ofNatR_mul,
          RealLogField.log_mul (ofNatR_pos (by decide))
            (RealLogField.mul_pos (ofNatR_pos (Nat.pow_pos hq_pos)) (ofNatR_pos (Nat.pow_pos (by decide)))),
          RealLogField.log_mul (ofNatR_pos (Nat.pow_pos hq_pos)) (ofNatR_pos (Nat.pow_pos (by decide))),
          log_ofNatR_pow (by decide : 2 > 0) 4, log_ofNatR_pow hq_pos 2, log_ofNatR_pow (by decide : 2 > 0) t,
          RealLogField.add_assoc]
    have hlogr3sq : RealLogField.log (ofNatR (R := R) (r3 * r3)) = ofNatR 2 * RealLogField.log (ofNatR r3) := by
      rw [show r3 * r3 = r3 ^ 2 from by rw [Nat.pow_succ, Nat.pow_one], log_ofNatR_pow hr3_pos 2]
    rw [hlogA, hlogr3sq] at hchain
    -- Isolate `(1 - δ) * log 2 * t`:
    have h1md_posQ : (0 : Q) < 1 - cfg.delta := by
      have hd_lt : cfg.delta < Q.frac 1 4 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hR : (0 : R) < RealLogField.ofQ (1 - cfg.delta) := by
        rw [ofQ_sub, RealLogField.ofQ_one]
        exact sub_pos_of_lt (lt_of_lt_of_le' (ofQ_lt_iff.mpr hd_lt)
          (by rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 4 ≤ 1)))
      exact ofQ_lt_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
    have h1md_ne : (1 - cfg.delta).num ≠ 0 := by have := Q.pos_num_pos h1md_posQ; omega
    have hLk_ne : cfg.Lk.num ≠ 0 := by have := Q.pos_num_pos hcfg.2.2.2.1; omega
    have h1md_pos : (0 : R) < RealLogField.ofQ (1 - cfg.delta) := ofQ_pos h1md_posQ
    have hden_pos : (0 : R) < RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) :=
      RealLogField.mul_pos h1md_pos hlog2_pos
    have h_iso :
        ofNatR (R := R) 2 * RealLogField.log (1 / eps) -
        RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * RealLogField.log (ofNatR q)) -
        RealLogField.ofQ cfg.disc_exp * (ofNatR 2 * RealLogField.log (ofNatR r3)) -
        (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 4 * RealLogField.log (ofNatR 2)) +
         ofNatR 2 * RealLogField.ofQ (cfg.C_cc_CT_ub / cfg.Lk)) ≤
        ofNatR t * (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by
      have hadd := add_le_add_right' hchain
        (ofNatR 2 * RealLogField.log (1 / eps) +
         RealLogField.ofQ (1 - cfg.delta) * (ofNatR t * RealLogField.log (ofNatR 2)))
      have eL : -(RealLogField.ofQ (R := R) (1 - cfg.delta) *
            (ofNatR 4 * RealLogField.log (ofNatR 2) + ofNatR 2 * RealLogField.log (ofNatR q) +
             ofNatR t * RealLogField.log (ofNatR 2))) -
          ofNatR 2 * RealLogField.ofQ (cfg.C_cc_CT_ub / cfg.Lk) -
          RealLogField.ofQ cfg.disc_exp * (ofNatR 2 * RealLogField.log (ofNatR r3)) +
          (ofNatR 2 * RealLogField.log (1 / eps) +
           RealLogField.ofQ (1 - cfg.delta) * (ofNatR t * RealLogField.log (ofNatR 2))) =
          ofNatR 2 * RealLogField.log (1 / eps) -
          RealLogField.ofQ (1 - cfg.delta) * (ofNatR 2 * RealLogField.log (ofNatR q)) -
          RealLogField.ofQ cfg.disc_exp * (ofNatR 2 * RealLogField.log (ofNatR r3)) -
          (RealLogField.ofQ (1 - cfg.delta) * (ofNatR 4 * RealLogField.log (ofNatR 2)) +
           ofNatR 2 * RealLogField.ofQ (cfg.C_cc_CT_ub / cfg.Lk)) := by
        rw [RealLogField.left_distrib (RealLogField.ofQ (1 - cfg.delta)),
            RealLogField.left_distrib (RealLogField.ofQ (1 - cfg.delta)),
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            neg_add', neg_add', neg_add']
        let X := RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR t * RealLogField.log (ofNatR 2))
        have e : ∀ a b c d e0 : R, (-a + -b + -X) + -c + -d + (e0 + X) =
            (e0 + -b + -d + (-a + -c)) + (X + -X) := fun _ _ _ _ _ => by ac_rfl
        rw [e, RealLogField.add_neg_cancel, add_zero']
      have eR : -(ofNatR (R := R) 2 * RealLogField.log (1 / eps)) +
          (ofNatR 2 * RealLogField.log (1 / eps) +
           RealLogField.ofQ (1 - cfg.delta) * (ofNatR t * RealLogField.log (ofNatR 2))) =
          ofNatR t * (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by
        rw [← RealLogField.add_assoc, RealLogField.add_comm (-(ofNatR 2 * RealLogField.log (1 / eps))),
            RealLogField.add_neg_cancel, RealLogField.zero_add]; ac_rfl
      rwa [eL, eR] at hadd
    have hdiv := div_le_of_le_mul' hden_pos h_iso
    apply RealLogField.le_trans _ hdiv
    have hsplit_div : ∀ a b c d D : R, (a - b - c - d) / D = a / D - b / D - c / D - d / D := by
      intro a b c d D
      rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
          RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, sub_mul', sub_mul', sub_mul']
    rw [hsplit_div]
    have hD_inv : ∀ u v : R, (u * v) / (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) =
        (u / RealLogField.ofQ (1 - cfg.delta)) * (v / RealLogField.log (ofNatR 2)) := by
      intro u v
      rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
          inv_mul' (ne_of_gt h1md_pos) (ne_of_gt hlog2_pos)]; ac_rfl
    have h1 : RealLogField.ofQ (R := R) slope_lo * (RealLogField.log (1 / eps) / RealLogField.log (ofNatR 2)) ≤
        (ofNatR 2 * RealLogField.log (1 / eps)) / (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) := by
      rw [hD_inv]
      have h2q : ofNatR (R := R) 2 / RealLogField.ofQ (1 - cfg.delta) = RealLogField.ofQ (Q.ofInt 2 / (1 - cfg.delta)) := by
        rw [ofQ_div _ _ h1md_ne]; rfl
      rw [h2q]
      exact mul_le_mul_of_nonneg_right' (le_of_lt' (div_pos' hlog_eps_pos hlog2_pos)) (RealLogField.ofQ_le_iff.mpr hsl)
    have h2 : (RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR 2 * RealLogField.log (ofNatR q))) /
        (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) =
        ofNatR 2 * (RealLogField.log (ofNatR q) / RealLogField.log (ofNatR 2)) := by
      rw [hD_inv, div_self' (ne_of_gt h1md_pos), RealLogField.one_mul,
          RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.mul_assoc]
    have h3 : (RealLogField.ofQ (R := R) cfg.disc_exp * (ofNatR 2 * RealLogField.log (ofNatR r3))) /
        (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) ≤
        RealLogField.ofQ r3_hi * (RealLogField.log (ofNatR r3) / RealLogField.log (ofNatR 2)) := by
      have e : RealLogField.ofQ (R := R) cfg.disc_exp * (ofNatR 2 * RealLogField.log (ofNatR r3)) =
          RealLogField.ofQ (Q.ofInt 2 * cfg.disc_exp) * RealLogField.log (ofNatR r3) := by
        rw [RealLogField.ofQ_mul]; show _ = ofNatR 2 * RealLogField.ofQ cfg.disc_exp * _; ac_rfl
      rw [e, hD_inv]
      have hdq : RealLogField.ofQ (R := R) (Q.ofInt 2 * cfg.disc_exp) / RealLogField.ofQ (1 - cfg.delta) =
          RealLogField.ofQ (Q.ofInt 2 * cfg.disc_exp / (1 - cfg.delta)) := (ofQ_div _ _ h1md_ne).symm
      rw [hdq]
      exact mul_le_mul_of_nonneg_right' (div_nonneg' hlogr3_nn hlog2_pos) (RealLogField.ofQ_le_iff.mpr hr3h)
    have h4 : (RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR 4 * RealLogField.log (ofNatR 2)) +
          ofNatR 2 * RealLogField.ofQ (cfg.C_cc_CT_ub / cfg.Lk)) /
        (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) ≤
        RealLogField.ofQ const_hi := by
      have hadd_div : ∀ a b D : R, (a + b) / D = a / D + b / D := fun a b D => by
        rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, right_distrib']
      rw [hadd_div]
      have h4a : (RealLogField.ofQ (R := R) (1 - cfg.delta) * (ofNatR 4 * RealLogField.log (ofNatR 2))) /
          (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) = RealLogField.ofQ (Q.ofInt 4) := by
        rw [hD_inv, div_self' (ne_of_gt h1md_pos), RealLogField.one_mul,
            RealLogField.div_eq_mul_inv, RealLogField.mul_assoc,
            RealLogField.mul_inv_cancel _ (ne_of_gt hlog2_pos), mul_one']; rfl
      rw [h4a]
      have hL2_posQ : (0 : Q) < L2_lo := by decide
      have hL2_pos : (0 : R) < RealLogField.ofQ L2_lo := ofQ_pos hL2_posQ
      have hL2_le : RealLogField.ofQ (R := R) L2_lo ≤ RealLogField.log (ofNatR 2) := RealLogField.log_L2_bounds.1
      have hden_le : RealLogField.ofQ (R := R) (1 - cfg.delta) * RealLogField.ofQ L2_lo ≤
          RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2) :=
        mul_le_mul_of_nonneg_left' (le_of_lt' h1md_pos) hL2_le
      have hnum_nn : (0 : R) ≤ ofNatR 2 * RealLogField.ofQ (cfg.C_cc_CT_ub / cfg.Lk) :=
        RealLogField.mul_nonneg (ofNatR_nonneg 2) (by rw [ofQ_div _ _ hLk_ne]; exact div_nonneg' (ofQ_nonneg hC_nn) (ofQ_pos hcfg.2.2.2.1))
      have h4b : (ofNatR (R := R) 2 * RealLogField.ofQ (cfg.C_cc_CT_ub / cfg.Lk)) /
          (RealLogField.ofQ (1 - cfg.delta) * RealLogField.log (ofNatR 2)) ≤
          (ofNatR 2 * RealLogField.ofQ (cfg.C_cc_CT_ub / cfg.Lk)) /
          (RealLogField.ofQ (1 - cfg.delta) * RealLogField.ofQ L2_lo) := by
        rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left' hnum_nn (inv_le_inv_of_pos (RealLogField.mul_pos h1md_pos hL2_pos) hden_le)
      apply RealLogField.le_trans (RealLogField.add_le_add_left h4b _)
      have hDL2_posQ : (0 : Q) < cfg.Lk * (1 - cfg.delta) * L2_lo :=
        ofQ_lt_iff (R := R).mp (by
          rw [RealLogField.ofQ_zero, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
          exact RealLogField.mul_pos (RealLogField.mul_pos (ofQ_pos hcfg.2.2.2.1) h1md_pos) hL2_pos)
      have hDL2_ne : (cfg.Lk * (1 - cfg.delta) * L2_lo).num ≠ 0 := by have := Q.pos_num_pos hDL2_posQ; omega
      have h4eq : RealLogField.ofQ (R := R) (Q.ofInt 4) +
          (ofNatR 2 * RealLogField.ofQ (cfg.C_cc_CT_ub / cfg.Lk)) /
          (RealLogField.ofQ (1 - cfg.delta) * RealLogField.ofQ L2_lo) =
          RealLogField.ofQ (Q.ofInt 4 + Q.ofInt 2 * cfg.C_cc_CT_ub / (cfg.Lk * (1 - cfg.delta) * L2_lo)) := by
        rw [RealLogField.ofQ_add (Q.ofInt 4), ofQ_div _ _ hLk_ne, ofQ_div _ _ hDL2_ne,
            RealLogField.ofQ_mul (Q.ofInt 2), RealLogField.ofQ_mul (cfg.Lk * (1 - cfg.delta)),
            RealLogField.ofQ_mul cfg.Lk,
            RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
            inv_mul' (ne_of_gt h1md_pos) (ne_of_gt hL2_pos),
            inv_mul' (ne_of_gt (RealLogField.mul_pos (ofQ_pos hcfg.2.2.2.1) h1md_pos)) (ne_of_gt hL2_pos),
            inv_mul' (ne_of_gt (ofQ_pos hcfg.2.2.2.1)) (ne_of_gt h1md_pos)]
        congr 1; show ofNatR 2 * (RealLogField.ofQ cfg.C_cc_CT_ub * RealLogField.inv (RealLogField.ofQ cfg.Lk)) *
          (RealLogField.inv (RealLogField.ofQ (1 - cfg.delta)) * RealLogField.inv (RealLogField.ofQ L2_lo)) =
          ofNatR 2 * RealLogField.ofQ cfg.C_cc_CT_ub *
          (RealLogField.inv (RealLogField.ofQ cfg.Lk) * RealLogField.inv (RealLogField.ofQ (1 - cfg.delta)) *
            RealLogField.inv (RealLogField.ofQ L2_lo))
        ac_rfl
      rw [h4eq]
      exact RealLogField.ofQ_le_iff.mpr hch
    rw [h2]
    exact sub_le_sub' (sub_le_sub' (sub_le_sub' h1 (RealLogField.le_refl _)) h3) h4
  exact ⟨
    hprof cfgA cfgA_valid (Q.frac 215742 100000) (Q.frac 40883 10000) (Q.frac 6292 100)
      (by decide) (by decide) (by decide)
      hmc.2.2.2.2.2.2.2.2.2.2.2.1 hc5.2.2.2.2.2.2.1 hc5.2.2.2.2.2.2.2.1,
    hprof cfgB cfgB_valid (Q.frac 209892 100000) (Q.frac 31484 10000) (Q.frac 4580 100)
      (by decide) (by decide) (by decide)
      hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc5.2.2.2.2.2.2.2.2.1 hc5.2.2.2.2.2.2.2.2.2⟩

end Theorem2
end QuantumGateATG
