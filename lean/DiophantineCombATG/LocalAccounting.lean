/-
  DiophantineCombATG/LocalAccounting.lean
  100% ZERO-AXIOM formalization of the complete prime-by-prime `Λ_p` accounting and exact
  small-prime (`p = 2, 3`) valuation maximization on Cover `D` and Cover `X`:
    1. Cover `D` (`localGainD`):
       - Exact dyadic annihilation (`λ_2^extra = 0` for ALL `m ≥ 1`): `localGainD_p2_ge_good`.
       - Exact triadic worst-case dominance (ALL `m ≥ 0`): `localGainD_p3_ge_good`.
       - Complete prime-by-prime `Λ_p` accounting (Cases 1, 2, 3, 4a, 4b, 4c, handling
         `g_0 = gcd(a*y_2, b*y_1) ∣ (b - a)` with zero double-counting): `coverD_lambda_bound`.
    2. Cover `X` (`localGainX`, honoring true `(1^6, 3^2)/(4^3)/(4^3)` ramification):
       - Exact dyadic & triadic all-order dominance (`m ≥ 0`):
         `localGainX_p2_ge_good`, `localGainX_p3_ge_good`.
       - Complete prime-by-prime `Λ_p^{(4)}` accounting for `k = 4` extensions (Cases 1–4c):
         `coverX_ext_lambda_bound`.
       - Complete prime-by-prime `Λ_p^{(X)}` accounting for `4`-full gaps (Cases 1–5c,
         exploiting `ν = min(v_p(X), v_p(Y)) ≥ 4` whenever `ν ≥ 1`): `coverX_4full_lambda_bound`.
-/
import DiophantineCombATG.IntervalCerts

namespace DiophantineCombATG

open RealLogField
open IntervalCerts

-- ============================================================================
-- PART 1: ELEMENTARY `Q`-TO-`RealLogField` HELPER LEMMAS (ZERO AXIOMS)
-- ============================================================================

section Helpers

variable {R : Type} [RealLogField R]

private theorem ofQ_ofNat_eq (n : Nat) : RealLogField.ofQ (R := R) (Q.ofNat n) = ofNatR n := rfl

private theorem ofQ_frac_nat_div (n d : Nat) (hd : d > 0) :
    RealLogField.ofQ (R := R) (Q.ofNat n / Q.ofNat d) * ofNatR d = ofNatR n := by
  have hd_ne : (Q.ofNat d).num ≠ 0 := by show (d : Int) ≠ 0; omega
  rw [ofQ_div (Q.ofNat n) (Q.ofNat d) hd_ne]
  exact div_mul_cancel' (ne_of_gt (ofNatR_pos hd))

private theorem list_all_range_spec {k m : Nat} {P : Nat → Bool}
    (hall : ((List.range k).all P) = true) (hm : m < k) : P m = true := by
  have hmem : m ∈ List.range k := List.mem_range.mpr hm
  exact List.all_eq_true.mp hall m hmem

private theorem le_of_sub_le_sub_right' {a b c : R} (h : a - c ≤ b) : a ≤ b + c := by
  have h1 := add_le_add_right' h c
  rwa [sub_add_cancel'] at h1

private theorem sub_le_of_le_add' {a b c : R} (h : a ≤ b + c) : a - c ≤ b := by
  have h1 := add_le_add_right' h (-c)
  rwa [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero',
       ← RealLogField.sub_eq_add_neg] at h1

private theorem sub_sub_eq_sub_add' (a b c : R) : a - (b - c) = (a - b) + c := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      RealLogField.sub_eq_add_neg, neg_add', neg_neg']
  ac_rfl

private theorem eq_of_mul_eq_mul_left_pos {c a b : R} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  have h1 := congrArg (RealLogField.inv c * ·) h
  rwa [← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
       inv_mul_cancel' (ne_of_gt hc), RealLogField.one_mul, RealLogField.one_mul] at h1

private theorem mul_nat_le_of_le_one {c : R} (hc : 0 ≤ c) {n : Nat} (hn : n ≥ 1) :
    c ≤ c * ofNatR n := by
  have h1 : (1 : R) ≤ ofNatR n := by rw [← ofNatR_one]; exact ofNatR_le hn
  have h2 := mul_le_mul_of_nonneg_left' hc h1
  rwa [mul_one'] at h2

private theorem ofQ_max_shift_le {s a b : Q}
    (hEq : RealLogField.ofQ (R := R) b = RealLogField.ofQ s + RealLogField.ofQ a) :
    RealLogField.ofQ (R := R) (Q.max s b) ≤
    RealLogField.ofQ s + RealLogField.ofQ (Q.max 0 a) := by
  unfold Q.max
  split
  · rw [hEq]
    exact RealLogField.add_le_add_left (RealLogField.ofQ_le_iff.mpr (Q.le_max_right 0 a)) _
  · have h0 : (0 : R) ≤ RealLogField.ofQ (Q.max 0 a) := ofQ_nonneg (Q.le_max_left 0 a)
    have h := RealLogField.add_le_add_left h0 (RealLogField.ofQ (R := R) s)
    rwa [add_zero'] at h

private theorem max_zero_one_sub_div4_le {m : Nat} (hm : m ≥ 1) :
    RealLogField.ofQ (R := R) (Q.max 0 (1 - Q.ofNat m / Q.ofNat 4)) ≤
    RealLogField.ofQ (Q.frac 3 4) := by
  apply RealLogField.ofQ_le_iff.mpr
  apply Q.max_le (by decide)
  rw [← RealLogField.ofQ_le_iff (R := R), ofQ_sub]
  have h14 : RealLogField.ofQ (R := R) (Q.frac 1 4) ≤ RealLogField.ofQ (Q.ofNat m / Q.ofNat 4) := by
    have h1 : RealLogField.ofQ (R := R) (Q.ofNat m / Q.ofNat 4) * ofNatR 4 = ofNatR m :=
      ofQ_frac_nat_div m 4 (by decide)
    have h2 : RealLogField.ofQ (R := R) (Q.frac 1 4) * ofNatR 4 = ofNatR 1 := by
      rw [← ofQ_ofNat_eq 4, ← RealLogField.ofQ_mul]; exact congrArg RealLogField.ofQ (by decide)
    apply cancel_pos_left (ofNatR_pos (by decide : 4 > 0))
    rw [RealLogField.mul_comm (ofNatR 4), RealLogField.mul_comm (ofNatR 4), h1, h2]
    exact ofNatR_le hm
  have hsub := sub_le_sub' (RealLogField.le_refl (RealLogField.ofQ (R := R) 1)) h14
  have hq : RealLogField.ofQ (R := R) 1 - RealLogField.ofQ (Q.frac 1 4) =
      RealLogField.ofQ (Q.frac 3 4) := by
    rw [← ofQ_sub]; exact congrArg RealLogField.ofQ (by decide)
  rwa [hq] at hsub

private theorem max_zero_one_sub_div4_eq_zero {m : Nat} (hm : m ≥ 4) :
    RealLogField.ofQ (R := R) (Q.max 0 (1 - Q.ofNat m / Q.ofNat 4)) = 0 := by
  have hle : RealLogField.ofQ (R := R) (1 - Q.ofNat m / Q.ofNat 4) ≤ 0 := by
    rw [ofQ_sub]
    apply sub_le_of_le_add'; rw [RealLogField.zero_add]
    have h1 : RealLogField.ofQ (R := R) (Q.ofNat m / Q.ofNat 4) * ofNatR 4 = ofNatR m :=
      ofQ_frac_nat_div m 4 (by decide)
    apply cancel_pos_left (ofNatR_pos (by decide : 4 > 0))
    rw [RealLogField.mul_comm (ofNatR 4), RealLogField.mul_comm (ofNatR 4), h1,
        RealLogField.ofQ_one, RealLogField.one_mul]
    exact ofNatR_le hm
  have hqle : (1 - Q.ofNat m / Q.ofNat 4) ≤ (0 : Q) := by
    rw [← RealLogField.ofQ_le_iff (R := R), RealLogField.ofQ_zero]; exact hle
  have hmax : Q.max 0 (1 - Q.ofNat m / Q.ofNat 4) ≤ 0 := Q.max_le (Q.le_refl 0) hqle
  exact RealLogField.le_antisymm
    (by rw [← RealLogField.ofQ_zero]; exact RealLogField.ofQ_le_iff.mpr hmax)
    (ofQ_nonneg (Q.le_max_left 0 _))

private theorem max_zero_one_sub_div4_le_sub {m : Nat} (hm : m ≤ 4) :
    RealLogField.ofQ (R := R) (Q.max 0 (1 - Q.ofNat m / Q.ofNat 4)) ≤
    RealLogField.ofQ (Q.frac 1 4) * ofNatR (4 - m) := by
  have heq : RealLogField.ofQ (R := R) (1 - Q.ofNat m / Q.ofNat 4) =
      RealLogField.ofQ (Q.frac 1 4) * ofNatR (4 - m) := by
    apply eq_of_mul_eq_mul_left_pos (ofNatR_pos (by decide : 4 > 0))
    rw [RealLogField.mul_comm (ofNatR 4), RealLogField.mul_comm (ofNatR 4),
        ofQ_sub, sub_mul', RealLogField.ofQ_one, RealLogField.one_mul,
        ofQ_frac_nat_div m 4 (by decide)]
    have h14 : RealLogField.ofQ (R := R) (Q.frac 1 4) * ofNatR (4 - m) * ofNatR 4 =
        (RealLogField.ofQ (Q.frac 1 4) * ofNatR 4) * ofNatR (4 - m) := by ac_rfl
    have h4 : RealLogField.ofQ (R := R) (Q.frac 1 4) * ofNatR 4 = 1 := by
      rw [← ofQ_ofNat_eq 4, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]
      exact congrArg RealLogField.ofQ (by decide : Q.frac 1 4 * Q.ofNat 4 = 1)
    rw [h14, h4, RealLogField.one_mul, ofNatR_sub hm]
  have hnn : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 4) * ofNatR (4 - m) :=
    RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (ofNatR_nonneg _)
  unfold Q.max
  split
  · rw [heq]; exact RealLogField.le_refl _
  · rw [RealLogField.ofQ_zero]; exact hnn

end Helpers

-- ============================================================================
-- PART 2: COVER `D` LOCAL VALUATION INPUTS & EXACT `p = 2, 3` DOMINANCE
-- ============================================================================

/-- Explicit piecewise local valuation lower bound on `overline{g_p + δ_p}` for Cover `D`
    (`OAI-Beal` Sections 5–6 and Propositions 4.1–4.3 of `paper.tex`), parameterized by
    `mA = v_p(A')`, `mB = v_p(B')`, `mC = v_p(C')`. -/
def localGainD (cfg : CoverDConfig) (mA mB mC p : Nat) : Q :=
  if p = 2 then
    if mA ≥ 1 then
      if mA = 1 then Q.frac 1 6 - cfg.rho2
      else if mA = 2 then Q.frac 1 3
      else Q.frac 1 3 - Q.frac 2 3 * cfg.rho2
    else if mB ≥ 1 then
      if mB < cfg.k then cfg.gB_lo mB else cfg.rB * Q.ofNat mB
    else if mC ≥ 1 then
      if mC < cfg.k then cfg.gC_lo mC else cfg.rC * Q.ofNat mC
    else 0
  else if p = 3 then
    if mA ≥ 1 then
      -(Q.max (Q.frac 1 2) (Q.frac 3 2 - Q.ofNat mA / Q.ofNat 3) * cfg.rho2)
    else if mB ≥ 1 then
      if mB = 1 then Q.frac 1 6 - Q.frac 4 3 * cfg.rho2
      else if mB = 2 then Q.frac 1 3 - Q.frac 7 6 * cfg.rho2
      else if mB = 3 then Q.frac 1 2 - Q.frac 1 2 * cfg.rho2
      else if mB < cfg.k + 3 then cfg.gB_lo (mB - 3) + Q.frac 1 2
      else cfg.rB * Q.ofNat (mB - 3) + Q.frac 1 2
    else if mC ≥ 1 then
      if mC = 1 then -cfg.rho2
      else if mC = 2 then -(Q.frac 1 2 * cfg.rho2)
      else if mC ≤ cfg.k then cfg.gC_lo (mC - 1)
      else cfg.rC * Q.ofNat (mC - 1)
    else -(Q.frac 1 2 * cfg.rho2)
  else
    if mA ≥ 1 then -(Q.frac 2 3 * cfg.rho2)
    else if mB ≥ 1 then
      if mB < cfg.k then cfg.gB_lo mB else cfg.rB * Q.ofNat mB
    else if mC ≥ 1 then
      if mC < cfg.k then cfg.gC_lo mC else cfg.rC * Q.ofNat mC
    else 0

/-- Good-prime (`p ≥ 5`) reference local gain on Cover `D`. -/
def localGainD_good (cfg : CoverDConfig) (mA mB mC : Nat) : Q :=
  localGainD cfg mA mB mC 5

/-- **Proposition 4.2 (Exact Dyadic Annihilation `λ_2^extra = 0` on Cover `D`, ALL `m ≥ 1`):**
    For EVERY valid `2+1`-layer Cover `D` profile (`ρ_2 ≤ 1/2`), the `p = 2` local bound
    uniformly dominates the `p ≥ 5` bound with ZERO extra loss! -/
theorem localGainD_p2_ge_good {R : Type} [RealLogField R]
    {cfg : CoverDConfig} (hcfg : cfg.Valid) (mA mB mC : Nat) :
    RealLogField.ofQ (R := R) (localGainD_good cfg mA mB mC) ≤
    RealLogField.ofQ (localGainD cfg mA mB mC 2) := by
  have hrho_pos : (0 : R) < RealLogField.ofQ cfg.rho2 := ofQ_pos hcfg.2.2.1
  have hrho_le : RealLogField.ofQ (R := R) cfg.rho2 ≤ RealLogField.ofQ (Q.frac 1 2) :=
    RealLogField.ofQ_le_iff.mpr hcfg.2.2.2.1
  unfold localGainD_good localGainD
  simp only [show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, ↓reduceIte]
  by_cases hmA : mA ≥ 1
  · simp only [hmA, ↓reduceIte]
    by_cases hm1 : mA = 1
    · simp only [hm1, ↓reduceIte]
      rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, ofQ_sub]
      have h13_pos : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 3) := ofQ_nonneg (by decide)
      have hstep : RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ cfg.rho2 ≤
          RealLogField.ofQ (Q.frac 1 6) :=
        RealLogField.le_trans (mul_le_mul_of_nonneg_left' h13_pos hrho_le)
          (by rw [← RealLogField.ofQ_mul]; exact RealLogField.ofQ_le_iff.mpr (by decide))
      have hsplit : RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ cfg.rho2 +
          RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.rho2 = RealLogField.ofQ cfg.rho2 := by
        rw [← right_distrib', ← RealLogField.ofQ_add]
        have hq : Q.frac 1 3 + Q.frac 2 3 = 1 := by decide
        rw [hq, RealLogField.ofQ_one, RealLogField.one_mul]
      have h2 := add_le_add_right' hstep (-(RealLogField.ofQ (R := R) cfg.rho2))
      have hlhs : RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ cfg.rho2 +
          -(RealLogField.ofQ cfg.rho2) =
          -(RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.rho2) := by
        have e := congrArg (fun t => t + -(RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ cfg.rho2)) hsplit
        have e2 : RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ cfg.rho2 =
            RealLogField.ofQ cfg.rho2 + -(RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.rho2) := by
          rw [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero'] at e; exact e
        rw [e2]
        have c : RealLogField.ofQ (R := R) cfg.rho2 +
            -(RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.rho2) + -(RealLogField.ofQ cfg.rho2) =
            (RealLogField.ofQ cfg.rho2 + -(RealLogField.ofQ cfg.rho2)) +
            -(RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.rho2) := by ac_rfl
        rw [c, RealLogField.add_neg_cancel, RealLogField.zero_add]
      rw [hlhs, ← RealLogField.sub_eq_add_neg] at h2
      exact h2
    · by_cases hm2 : mA = 2
      · simp only [hm2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        have hneg : -(RealLogField.ofQ (R := R) (Q.frac 2 3 * cfg.rho2)) ≤ 0 := by
          rw [← neg_zero']
          have hpos : (0 : R) ≤ RealLogField.ofQ (Q.frac 2 3 * cfg.rho2) := by
            rw [RealLogField.ofQ_mul]
            exact RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 2 3)) (le_of_lt' hrho_pos)
          exact neg_le_neg' hpos
        rw [RealLogField.ofQ_neg]
        exact RealLogField.le_trans hneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 3))
      · simp only [hm1, hm2, ↓reduceIte]
        rw [RealLogField.ofQ_neg, ofQ_sub]
        have h13 : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 3) := ofQ_nonneg (by decide)
        have h := add_le_add_right' h13 (-(RealLogField.ofQ (R := R) (Q.frac 2 3 * cfg.rho2)))
        rwa [RealLogField.zero_add, ← RealLogField.sub_eq_add_neg] at h
  · simp only [hmA, ↓reduceIte]
    exact RealLogField.le_refl _

/-- **Proposition 4.3 (Exact Triadic Worst-Case Dominance on Cover `D`, ALL `m ≥ 0`):**
    For EVERY valid Cover `D` config and EVERY `(mA, mB, mC)`, the `p = 3` local gain
    falls short of `localGainD_good` by at most `cfg.lam3_extra`! -/
theorem localGainD_p3_ge_good {R : Type} [RealLogField R]
    {cfg : CoverDConfig} (hcfg : cfg.Valid) (mA mB mC : Nat) :
    RealLogField.ofQ (R := R) (localGainD_good cfg mA mB mC) - RealLogField.ofQ cfg.lam3_extra ≤
    RealLogField.ofQ (localGainD cfg mA mB mC 3) := by
  rcases hcfg with ⟨hk5, _, hrho_posQ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hlam_nn, _, _, hlam_half, _, hlam_b1, hlam_b2, hlam_b3, hlam_c1, hlam_c2,
    hlam_3rB, hlam_rC, hlam_rCk, hlam_b_mid, hlam_b_top, hlam_c_mid, _⟩
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ cfg.rho2 := le_of_lt' (ofQ_pos hrho_posQ)
  have hlam_halfR : RealLogField.ofQ (R := R) (Q.frac 1 2 * cfg.rho2) ≤ RealLogField.ofQ cfg.lam3_extra :=
    RealLogField.ofQ_le_iff.mpr hlam_half
  unfold localGainD_good localGainD
  simp only [show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide,
             show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
  by_cases hmA : mA ≥ 1
  · simp only [hmA, ↓reduceIte]
    have hq_le : Q.max (Q.frac 1 2) (Q.frac 3 2 - Q.ofNat mA / Q.ofNat 3) ≤ Q.frac 7 6 := by
      apply Q.max_le (by decide)
      rw [← RealLogField.ofQ_le_iff (R := R), ofQ_sub]
      have h13 : RealLogField.ofQ (R := R) (Q.frac 1 3) ≤ RealLogField.ofQ (Q.ofNat mA / Q.ofNat 3) := by
        have hmul_eq : RealLogField.ofQ (R := R) (Q.ofNat mA / Q.ofNat 3) * ofNatR 3 = ofNatR mA :=
          ofQ_frac_nat_div mA 3 (by decide)
        have h13_eq : RealLogField.ofQ (R := R) (Q.frac 1 3) * ofNatR 3 = ofNatR 1 := by
          rw [← ofQ_ofNat_eq 3, ← RealLogField.ofQ_mul]; exact congrArg RealLogField.ofQ (by decide)
        apply cancel_pos_left (ofNatR_pos (by decide : 3 > 0))
        rw [RealLogField.mul_comm (ofNatR 3), RealLogField.mul_comm (ofNatR 3), h13_eq, hmul_eq]
        exact ofNatR_le hmA
      have hsub := sub_le_sub' (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 3 2))) h13
      have hq32 : RealLogField.ofQ (R := R) (Q.frac 3 2) - RealLogField.ofQ (Q.frac 1 3) =
          RealLogField.ofQ (Q.frac 7 6) := by
        rw [← ofQ_sub]; exact congrArg RealLogField.ofQ (by decide)
      rwa [hq32] at hsub
    have hmul : RealLogField.ofQ (R := R) (Q.max (Q.frac 1 2) (Q.frac 3 2 - Q.ofNat mA / Q.ofNat 3) * cfg.rho2) ≤
        RealLogField.ofQ (Q.frac 7 6 * cfg.rho2) := by
      rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul]
      exact mul_le_mul_of_nonneg_right' hrho_nn (RealLogField.ofQ_le_iff.mpr hq_le)
    have hsplit : RealLogField.ofQ (R := R) (Q.frac 7 6 * cfg.rho2) =
        RealLogField.ofQ (Q.frac 2 3 * cfg.rho2) + RealLogField.ofQ (Q.frac 1 2 * cfg.rho2) := by
      rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
          ← right_distrib', ← RealLogField.ofQ_add]
      have hq : Q.frac 2 3 + Q.frac 1 2 = Q.frac 7 6 := by decide
      rw [hq]
    rw [RealLogField.ofQ_neg, RealLogField.ofQ_neg]
    have h1 : -(RealLogField.ofQ (R := R) (Q.frac 7 6 * cfg.rho2)) ≤
        -(RealLogField.ofQ (Q.max (Q.frac 1 2) (Q.frac 3 2 - Q.ofNat mA / Q.ofNat 3) * cfg.rho2)) :=
      neg_le_neg' hmul
    rw [hsplit, neg_add', ← RealLogField.sub_eq_add_neg] at h1
    exact RealLogField.le_trans (sub_le_sub' (RealLogField.le_refl _) hlam_halfR) h1
  · simp only [hmA, ↓reduceIte]
    by_cases hmB : mB ≥ 1
    · simp only [hmB, ↓reduceIte]
      by_cases hm1 : mB = 1
      · simp only [hm1, show (1 : Nat) < cfg.k by omega, ↓reduceIte]
        have h := RealLogField.ofQ_le_iff (R := R).mpr hlam_b1
        rw [ofQ_sub] at h
        exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
      · by_cases hm2 : mB = 2
        · simp only [hm2, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) < cfg.k by omega, ↓reduceIte]
          have h := RealLogField.ofQ_le_iff (R := R).mpr hlam_b2
          rw [ofQ_sub] at h
          exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
        · by_cases hm3 : mB = 3
          · simp only [hm3, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
                       show (3 : Nat) < cfg.k by omega, ↓reduceIte]
            have h := RealLogField.ofQ_le_iff (R := R).mpr hlam_b3
            rw [ofQ_sub] at h
            exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
          · simp only [hm1, hm2, hm3, ↓reduceIte]
            by_cases hmk : mB < cfg.k
            · have hmk3 : mB < cfg.k + 3 := by omega
              simp only [hmk, hmk3, ↓reduceIte]
              have hb := list_all_range_spec hlam_b_mid hmk
              simp only [show mB ≥ 4 by omega, ↓reduceIte, decide_eq_true_eq] at hb
              have h := RealLogField.ofQ_le_iff (R := R).mpr hb
              rw [ofQ_sub, ofQ_sub] at h
              rw [RealLogField.ofQ_add]
              have h2 := le_of_sub_le_sub_right' (le_of_sub_le_sub_right' h)
              apply sub_le_of_le_add'
              have hrew : RealLogField.ofQ (R := R) cfg.lam3_extra + RealLogField.ofQ (Q.frac 1 2) +
                  RealLogField.ofQ (cfg.gB_lo (mB - 3)) =
                  RealLogField.ofQ (cfg.gB_lo (mB - 3)) + RealLogField.ofQ (Q.frac 1 2) +
                  RealLogField.ofQ cfg.lam3_extra := by ac_rfl
              rwa [hrew] at h2
            · by_cases hmk3 : mB < cfg.k + 3
              · simp only [hmk, hmk3, ↓reduceIte]
                have hj : mB - cfg.k < 3 := by omega
                have hb := list_all_range_spec hlam_b_top hj
                simp only [decide_eq_true_eq] at hb
                have hkeq : cfg.k + (mB - cfg.k) = mB := by omega
                rw [hkeq] at hb
                have h := RealLogField.ofQ_le_iff (R := R).mpr hb
                rw [ofQ_sub, ofQ_sub] at h
                rw [RealLogField.ofQ_add]
                have h2 := le_of_sub_le_sub_right' (le_of_sub_le_sub_right' h)
                apply sub_le_of_le_add'
                have hrew : RealLogField.ofQ (R := R) cfg.lam3_extra + RealLogField.ofQ (Q.frac 1 2) +
                    RealLogField.ofQ (cfg.gB_lo (mB - 3)) =
                    RealLogField.ofQ (cfg.gB_lo (mB - 3)) + RealLogField.ofQ (Q.frac 1 2) +
                    RealLogField.ofQ cfg.lam3_extra := by ac_rfl
                rwa [hrew] at h2
              · simp only [hmk, hmk3, ↓reduceIte]
                have h := RealLogField.ofQ_le_iff (R := R).mpr hlam_3rB
                rw [ofQ_sub, RealLogField.ofQ_mul] at h
                rw [RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_mul,
                    ofQ_ofNat_eq, ofQ_ofNat_eq, ofNatR_sub (by omega : 3 ≤ mB), mul_sub']
                have h3eq : RealLogField.ofQ (R := R) (Q.ofInt 3) = ofNatR 3 := rfl
                rw [h3eq, RealLogField.mul_comm (ofNatR 3)] at h
                have h2 := le_of_sub_le_sub_right' h
                apply sub_le_of_le_add'
                have h3 : RealLogField.ofQ (R := R) cfg.rB * ofNatR mB =
                    RealLogField.ofQ cfg.rB * ofNatR mB - RealLogField.ofQ cfg.rB * ofNatR 3 +
                    RealLogField.ofQ cfg.rB * ofNatR 3 := (sub_add_cancel' _ _).symm
                conv => lhs; rw [h3]
                have hstep := RealLogField.add_le_add_left h2
                  (RealLogField.ofQ (R := R) cfg.rB * ofNatR mB - RealLogField.ofQ cfg.rB * ofNatR 3)
                have hrew :
                    RealLogField.ofQ (R := R) cfg.rB * ofNatR mB - RealLogField.ofQ cfg.rB * ofNatR 3 +
                    (RealLogField.ofQ cfg.lam3_extra + RealLogField.ofQ (Q.frac 1 2)) =
                    RealLogField.ofQ cfg.rB * ofNatR mB - RealLogField.ofQ cfg.rB * ofNatR 3 +
                    RealLogField.ofQ (Q.frac 1 2) + RealLogField.ofQ cfg.lam3_extra := by ac_rfl
                rwa [hrew] at hstep
    · simp only [hmB, ↓reduceIte]
      by_cases hmC : mC ≥ 1
      · simp only [hmC, ↓reduceIte]
        by_cases hm1 : mC = 1
        · simp only [hm1, show (1 : Nat) < cfg.k by omega, ↓reduceIte]
          have h := RealLogField.ofQ_le_iff (R := R).mpr hlam_c1
          rw [ofQ_sub] at h
          exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
        · by_cases hm2 : mC = 2
          · simp only [hm2, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) < cfg.k by omega, ↓reduceIte]
            have h := RealLogField.ofQ_le_iff (R := R).mpr hlam_c2
            rw [ofQ_sub] at h
            exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
          · simp only [hm1, hm2, ↓reduceIte]
            by_cases hmk : mC < cfg.k
            · have hmkle : mC ≤ cfg.k := by omega
              simp only [hmk, hmkle, ↓reduceIte]
              have hc := list_all_range_spec hlam_c_mid hmk
              simp only [show mC ≥ 3 by omega, ↓reduceIte, decide_eq_true_eq] at hc
              have h := RealLogField.ofQ_le_iff (R := R).mpr hc
              rw [ofQ_sub] at h
              exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
            · by_cases hmkeq : mC = cfg.k
              · simp only [hmkeq, Nat.lt_irrefl, Nat.le_refl, ↓reduceIte]
                have h := RealLogField.ofQ_le_iff (R := R).mpr hlam_rCk
                rw [ofQ_sub] at h
                exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
              · have hnotle : ¬ (mC ≤ cfg.k) := by omega
                simp only [hmk, hnotle, ↓reduceIte]
                have h := RealLogField.ofQ_le_iff (R := R).mpr hlam_rC
                rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul, ofQ_ofNat_eq, ofQ_ofNat_eq,
                    ofNatR_sub (by omega : 1 ≤ mC), ofNatR_one, mul_sub', mul_one']
                apply sub_le_of_le_add'
                have hstep := RealLogField.add_le_add_left h
                  (RealLogField.ofQ (R := R) cfg.rC * ofNatR mC - RealLogField.ofQ cfg.rC)
                rwa [sub_add_cancel'] at hstep
      · simp only [hmC, ↓reduceIte]
        rw [RealLogField.ofQ_zero, RealLogField.ofQ_neg, RealLogField.sub_eq_add_neg, RealLogField.zero_add]
        exact neg_le_neg' hlam_halfR

-- ============================================================================
-- PART 3: COMPLETE PRIME-BY-PRIME `Λ_p` ACCOUNTING ON COVER `D` (ZERO AXIOMS)
-- ============================================================================

/-- GCD divisibility helper for Diophantine extensions: `gcd(a*(b*d+1), b*(a*d+1)) ∣ (b - a)`. -/
theorem gcd_dioph_dvd_sub {a b d : Nat} (hab : a < b) :
    Nat.gcd (a * (b * d + 1)) (b * (a * d + 1)) ∣ (b - a) := by
  have hd1 : Nat.gcd (a * (b * d + 1)) (b * (a * d + 1)) ∣ a * (b * d + 1) := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (a * (b * d + 1)) (b * (a * d + 1)) ∣ b * (a * d + 1) := Nat.gcd_dvd_right _ _
  have heq : b * (a * d + 1) - a * (b * d + 1) = b - a := by grind
  rw [← heq]
  exact Nat.dvd_sub hd2 hd1

/-- Pairwise coprimality of `(mA, mB, mC)` for the reduced Diophantine triple. -/
theorem dioph_triple_val_exclusive {a b d p : Nat} (ha : 1 ≤ a) (hab : a < b) (hp : IsPrime p) :
    let y1 := a * d + 1
    let y2 := b * d + 1
    let g0 := Nat.gcd (a * y2) (b * y1)
    let mA := padicVal ((b - a) / g0) p
    let mB := padicVal ((a * y2) / g0) p
    let mC := padicVal ((b * y1) / g0) p
    (mA = 0 ∨ mB = 0) ∧ (mA = 0 ∨ mC = 0) ∧ (mB = 0 ∨ mC = 0) := by
  intro y1 y2 g0 mA mB mC
  have ha_pos : a > 0 := by omega
  have hb_pos : b > 0 := by omega
  have hy1_pos : y1 > 0 := by omega
  have hy2_pos : y2 > 0 := by omega
  have hay2_pos : a * y2 > 0 := Nat.mul_pos ha_pos hy2_pos
  have hby1_pos : b * y1 > 0 := Nat.mul_pos hb_pos hy1_pos
  have hg0_pos : g0 > 0 := Nat.gcd_pos_of_pos_left _ hay2_pos
  have hg0_b : g0 ∣ a * y2 := Nat.gcd_dvd_left _ _
  have hg0_c : g0 ∣ b * y1 := Nat.gcd_dvd_right _ _
  have hg0_a : g0 ∣ b - a := gcd_dioph_dvd_sub hab
  have hnu : padicVal g0 p = min (padicVal (a * y2) p) (padicVal (b * y1) p) :=
    padicVal_gcd hay2_pos hby1_pos hp
  have hmB_eq : mB = padicVal (a * y2) p - padicVal g0 p := padicVal_div hay2_pos hg0_b hp
  have hmC_eq : mC = padicVal (b * y1) p - padicVal g0 p := padicVal_div hby1_pos hg0_c hp
  have hBC : mB = 0 ∨ mC = 0 := by omega
  have hsum : (a * y2) / g0 + (b - a) / g0 = (b * y1) / g0 := by
    have hmul : ((a * y2) / g0 + (b - a) / g0) * g0 = ((b * y1) / g0) * g0 := by
      rw [Nat.add_mul, Nat.div_mul_cancel hg0_b, Nat.div_mul_cancel hg0_a, Nat.div_mul_cancel hg0_c]
      grind
    exact Nat.eq_of_mul_eq_mul_right hg0_pos hmul
  have hA_pos : (b - a) / g0 > 0 := Nat.div_pos (Nat.le_of_dvd (by omega) hg0_a) hg0_pos
  have hB_pos : (a * y2) / g0 > 0 := Nat.div_pos (Nat.le_of_dvd hay2_pos hg0_b) hg0_pos
  have hC_pos : (b * y1) / g0 > 0 := Nat.div_pos (Nat.le_of_dvd hby1_pos hg0_c) hg0_pos
  have hAB : mA = 0 ∨ mB = 0 := by
    by_cases h1 : mA = 0
    · left; exact h1
    · by_cases h2 : mB = 0
      · right; exact h2
      · exfalso
        have hpA : p ∣ (b - a) / g0 := dvd_of_padicVal_pos hA_pos hp.1 (by omega)
        have hpB : p ∣ (a * y2) / g0 := dvd_of_padicVal_pos hB_pos hp.1 (by omega)
        have hpC : p ∣ (b * y1) / g0 := by rw [← hsum]; exact Nat.dvd_add hpB hpA
        have hmC_pos : mC ≥ 1 := padicVal_pos_of_dvd hC_pos hp.1 hpC
        omega
  have hAC : mA = 0 ∨ mC = 0 := by
    by_cases h1 : mA = 0
    · left; exact h1
    · by_cases h2 : mC = 0
      · right; exact h2
      · exfalso
        have hpA : p ∣ (b - a) / g0 := dvd_of_padicVal_pos hA_pos hp.1 (by omega)
        have hpC : p ∣ (b * y1) / g0 := dvd_of_padicVal_pos hC_pos hp.1 (by omega)
        have hsub : (b * y1) / g0 - (b - a) / g0 = (a * y2) / g0 := by omega
        have hpB : p ∣ (a * y2) / g0 := by rw [← hsub]; exact Nat.dvd_sub hpC hpA
        have hmB_pos : mB ≥ 1 := padicVal_pos_of_dvd hB_pos hp.1 hpB
        omega
  exact ⟨hAB, hAC, hBC⟩

/-- **Propositions 4.1–4.3 Combined (ALL Cases 1, 2, 3, 4a, 4b, 4c, ALL Primes `p`):**
    For EVERY valid `CoverDConfig`, EVERY `k' ≥ cfg.k`, EVERY `1 ≤ a < b < d` with
    `ad + 1, bd + 1 ∈ P_{k'}`, and EVERY prime `p`:
      `Λ_p ≤ L_1 * v_p(a) + L_1 * v_p(b) + K_ba * v_p(b - a) + (if p = 3 then lam3_extra else 0)`.
    ZERO extra loss at `p = 2` and ZERO double-counting of `ν = v_p(g_0)`! -/
theorem coverD_lambda_bound {R : Type} [RealLogField R]
    {cfg : CoverDConfig} (hcfg : cfg.Valid)
    {k' a b d p : Nat} (hk' : cfg.k ≤ k') (ha : 1 ≤ a) (hab : a < b)
    (hy1 : IsKFull k' (a * d + 1)) (hy2 : IsKFull k' (b * d + 1)) (hp : IsPrime p) :
    let y1 := a * d + 1
    let y2 := b * d + 1
    let g0 := Nat.gcd (a * y2) (b * y1)
    let mA := padicVal ((b - a) / g0) p
    let mB := padicVal ((a * y2) / g0) p
    let mC := padicVal ((b * y1) / g0) p
    RealLogField.ofQ (R := R) cfg.rB * ofNatR (padicVal y2 p) +
    RealLogField.ofQ cfg.rC * ofNatR (padicVal y1 p) -
    RealLogField.ofQ (Q.frac 1 6) * ofNatR (padicVal g0 p) -
    RealLogField.ofQ (localGainD cfg mA mB mC p) ≤
    RealLogField.ofQ cfg.L1 * ofNatR (padicVal a p) +
    RealLogField.ofQ cfg.L1 * ofNatR (padicVal b p) +
    RealLogField.ofQ cfg.Kba * ofNatR (padicVal (b - a) p) +
    (if p = 3 then RealLogField.ofQ cfg.lam3_extra else 0) := by
  intro y1 y2 g0 mA mB mC
  have hgain_dom :
      RealLogField.ofQ (R := R) (localGainD_good cfg mA mB mC) -
      (if p = 3 then RealLogField.ofQ cfg.lam3_extra else 0) ≤
      RealLogField.ofQ (localGainD cfg mA mB mC p) := by
    by_cases hp2 : p = 2
    · subst hp2; simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, sub_zero']
      exact localGainD_p2_ge_good hcfg mA mB mC
    · by_cases hp3 : p = 3
      · subst hp3; simp only [↓reduceIte]
        exact localGainD_p3_ge_good hcfg mA mB mC
      · simp only [hp3, ↓reduceIte, sub_zero']
        unfold localGainD_good localGainD
        simp only [hp2, hp3, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, ↓reduceIte]
        exact RealLogField.le_refl _
  suffices hgood :
      RealLogField.ofQ (R := R) cfg.rB * ofNatR (padicVal y2 p) +
      RealLogField.ofQ cfg.rC * ofNatR (padicVal y1 p) -
      RealLogField.ofQ (Q.frac 1 6) * ofNatR (padicVal g0 p) -
      RealLogField.ofQ (localGainD_good cfg mA mB mC) ≤
      RealLogField.ofQ cfg.L1 * ofNatR (padicVal a p) +
      RealLogField.ofQ cfg.L1 * ofNatR (padicVal b p) +
      RealLogField.ofQ cfg.Kba * ofNatR (padicVal (b - a) p) by
    have hstep := sub_le_sub' (RealLogField.le_refl
      (RealLogField.ofQ (R := R) cfg.rB * ofNatR (padicVal y2 p) +
       RealLogField.ofQ cfg.rC * ofNatR (padicVal y1 p) -
       RealLogField.ofQ (Q.frac 1 6) * ofNatR (padicVal g0 p))) hgain_dom
    rw [sub_sub_eq_sub_add'] at hstep
    exact RealLogField.le_trans hstep (add_le_add_right' hgood _)
  rcases hcfg with ⟨hk5, _, hrho_posQ, _, hLA_eq, hL1_eq, hgB1, hgC1, hgB2, hgC2,
    hrB_posQ, hrB_lt, hrC_posQ, hrC_lt, _, _, _, _, hexc_eq, _,
    hMdef_nnQ, hLA_KbaQ, hexcM_KbaQ, _, hg_nn_all, hMdef_all, _⟩
  have hL1_nn : (0 : R) ≤ RealLogField.ofQ cfg.L1 := by
    rw [hL1_eq, RealLogField.ofQ_mul]
    exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (le_of_lt' (ofQ_pos hrho_posQ))
  have hLA_nn : (0 : R) ≤ RealLogField.ofQ cfg.LA := by
    rw [hLA_eq, RealLogField.ofQ_mul]
    exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (le_of_lt' (ofQ_pos hrho_posQ))
  have hLA_Kba : RealLogField.ofQ (R := R) cfg.LA ≤ RealLogField.ofQ cfg.Kba :=
    RealLogField.ofQ_le_iff.mpr hLA_KbaQ
  have hexcM_Kba : RealLogField.ofQ (R := R) cfg.exc + RealLogField.ofQ cfg.Mdef ≤ RealLogField.ofQ cfg.Kba := by
    rw [← RealLogField.ofQ_add]; exact RealLogField.ofQ_le_iff.mpr hexcM_KbaQ
  have hKba_nn : (0 : R) ≤ RealLogField.ofQ cfg.Kba := RealLogField.le_trans hLA_nn hLA_Kba
  have hexc_le_Kba : RealLogField.ofQ (R := R) cfg.exc ≤ RealLogField.ofQ cfg.Kba :=
    RealLogField.le_trans
      (by have h := RealLogField.add_le_add_left (ofQ_nonneg hMdef_nnQ) (RealLogField.ofQ (R := R) cfg.exc)
          rwa [add_zero'] at h) hexcM_Kba
  have hrB_nn : (0 : R) ≤ RealLogField.ofQ cfg.rB := le_of_lt' (ofQ_pos hrB_posQ)
  have hrC_nn : (0 : R) ≤ RealLogField.ofQ cfg.rC := le_of_lt' (ofQ_pos hrC_posQ)
  have hMdef_nn : (0 : R) ≤ RealLogField.ofQ cfg.Mdef := ofQ_nonneg hMdef_nnQ
  have hrC_sub_le0 : RealLogField.ofQ (R := R) cfg.rC - RealLogField.ofQ (Q.frac 1 6) ≤ 0 := by
    apply sub_le_of_le_add'; rw [RealLogField.zero_add]; exact le_of_lt' (ofQ_lt_iff.mpr hrC_lt)
  have hrB_sub_le0 : RealLogField.ofQ (R := R) cfg.rB - RealLogField.ofQ (Q.frac 1 6) ≤ 0 := by
    apply sub_le_of_le_add'; rw [RealLogField.zero_add]; exact le_of_lt' (ofQ_lt_iff.mpr hrB_lt)
  have hexcR : RealLogField.ofQ (R := R) cfg.rB + RealLogField.ofQ cfg.rC -
      RealLogField.ofQ (Q.frac 1 6) = RealLogField.ofQ cfg.exc := by
    rw [hexc_eq, ofQ_sub, RealLogField.ofQ_add]
  let α := padicVal a p
  let β := padicVal b p
  let γ1 := padicVal y1 p
  let γ2 := padicVal y2 p
  let ν := padicVal g0 p
  let δ := padicVal (b - a) p
  have ha_pos : a > 0 := by omega
  have hb_pos : b > 0 := by omega
  have hy1_pos : y1 > 0 := by omega
  have hy2_pos : y2 > 0 := by omega
  have hba_pos : b - a > 0 := by omega
  have hay2_pos : a * y2 > 0 := Nat.mul_pos ha_pos hy2_pos
  have hby1_pos : b * y1 > 0 := Nat.mul_pos hb_pos hy1_pos
  have hg0_pos : g0 > 0 := Nat.gcd_pos_of_pos_left _ hay2_pos
  have hg0_b : g0 ∣ a * y2 := Nat.gcd_dvd_left _ _
  have hg0_c : g0 ∣ b * y1 := Nat.gcd_dvd_right _ _
  have hg0_a : g0 ∣ b - a := gcd_dioph_dvd_sub hab
  have hnu_eq : ν = min (α + γ2) (β + γ1) := by
    show padicVal (Nat.gcd (a * y2) (b * y1)) p = min (padicVal a p + padicVal y2 p) (padicVal b p + padicVal y1 p)
    rw [padicVal_gcd hay2_pos hby1_pos hp, padicVal_mul ha_pos hy2_pos hp, padicVal_mul hb_pos hy1_pos hp]
  have hnu_le_δ : ν ≤ δ := padicVal_le_of_dvd hg0_pos hba_pos hp hg0_a
  have hmA_eq : mA = δ - ν := padicVal_div hba_pos hg0_a hp
  have hmB_eq : mB = α + γ2 - ν := by
    show padicVal ((a * y2) / g0) p = padicVal a p + padicVal y2 p - padicVal g0 p
    rw [padicVal_div hay2_pos hg0_b hp, padicVal_mul ha_pos hy2_pos hp]
  have hmC_eq : mC = β + γ1 - ν := by
    show padicVal ((b * y1) / g0) p = padicVal b p + padicVal y1 p - padicVal g0 p
    rw [padicVal_div hby1_pos hg0_c hp, padicVal_mul hb_pos hy1_pos hp]
  have ⟨hAB, hAC, hBC⟩ := dioph_triple_val_exclusive (d := d) ha hab hp
  change mA = 0 ∨ mB = 0 at hAB
  change mA = 0 ∨ mC = 0 at hAC
  change mB = 0 ∨ mC = 0 at hBC
  have hγ1_full : γ1 = 0 ∨ γ1 ≥ cfg.k := (hy1.mono hk').padicVal_eq_zero_or_ge hp
  have hγ2_full : γ2 = 0 ∨ γ2 ≥ cfg.k := (hy2.mono hk').padicVal_eq_zero_or_ge hp
  change RealLogField.ofQ (R := R) cfg.rB * ofNatR γ2 +
      RealLogField.ofQ cfg.rC * ofNatR γ1 -
      RealLogField.ofQ (Q.frac 1 6) * ofNatR ν -
      RealLogField.ofQ (localGainD_good cfg mA mB mC) ≤
      RealLogField.ofQ cfg.L1 * ofNatR α +
      RealLogField.ofQ cfg.L1 * ofNatR β +
      RealLogField.ofQ cfg.Kba * ofNatR δ
  have htermA_nn : (0 : R) ≤ RealLogField.ofQ cfg.L1 * ofNatR α :=
    RealLogField.mul_nonneg hL1_nn (ofNatR_nonneg α)
  have htermB_nn : (0 : R) ≤ RealLogField.ofQ cfg.L1 * ofNatR β :=
    RealLogField.mul_nonneg hL1_nn (ofNatR_nonneg β)
  have htermBA_nn : (0 : R) ≤ RealLogField.ofQ cfg.Kba * ofNatR δ :=
    RealLogField.mul_nonneg hKba_nn (ofNatR_nonneg δ)
  have hneg_gB_le : ∀ m : Nat, m ≥ 1 →
      -(RealLogField.ofQ (R := R) (if m < cfg.k then cfg.gB_lo m else cfg.rB * Q.ofNat m)) ≤
      RealLogField.ofQ cfg.L1 := by
    intro m hm1
    by_cases hmk : m < cfg.k
    · simp only [hmk, ↓reduceIte]
      by_cases hm1' : m = 1
      · rw [hm1', hgB1, RealLogField.ofQ_neg, neg_neg']; exact RealLogField.le_refl _
      · by_cases hm2' : m = 2
        · rw [hm2', hgB2, RealLogField.ofQ_zero, neg_zero']; exact hL1_nn
        · have hall := list_all_range_spec hg_nn_all hmk
          simp only [show m ≥ 3 by omega, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hall
          have hnn : (0 : R) ≤ RealLogField.ofQ (cfg.gB_lo m) := ofQ_nonneg hall.1
          exact RealLogField.le_trans (by rw [← neg_zero']; exact neg_le_neg' hnn) hL1_nn
    · simp only [hmk, ↓reduceIte]
      have hnn : (0 : R) ≤ RealLogField.ofQ (cfg.rB * Q.ofNat m) := by
        rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg hrB_nn (ofNatR_nonneg m)
      exact RealLogField.le_trans (by rw [← neg_zero']; exact neg_le_neg' hnn) hL1_nn
  have hneg_gC_le : ∀ m : Nat, m ≥ 1 →
      -(RealLogField.ofQ (R := R) (if m < cfg.k then cfg.gC_lo m else cfg.rC * Q.ofNat m)) ≤
      RealLogField.ofQ cfg.L1 := by
    intro m hm1
    by_cases hmk : m < cfg.k
    · simp only [hmk, ↓reduceIte]
      by_cases hm1' : m = 1
      · rw [hm1', hgC1, RealLogField.ofQ_neg, neg_neg']; exact RealLogField.le_refl _
      · by_cases hm2' : m = 2
        · rw [hm2', hgC2, RealLogField.ofQ_zero, neg_zero']; exact hL1_nn
        · have hall := list_all_range_spec hg_nn_all hmk
          simp only [show m ≥ 3 by omega, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hall
          have hnn : (0 : R) ≤ RealLogField.ofQ (cfg.gC_lo m) := ofQ_nonneg hall.2
          exact RealLogField.le_trans (by rw [← neg_zero']; exact neg_le_neg' hnn) hL1_nn
    · simp only [hmk, ↓reduceIte]
      have hnn : (0 : R) ≤ RealLogField.ofQ (cfg.rC * Q.ofNat m) := by
        rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg hrC_nn (ofNatR_nonneg m)
      exact RealLogField.le_trans (by rw [← neg_zero']; exact neg_le_neg' hnn) hL1_nn
  unfold localGainD_good localGainD
  simp only [show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, ↓reduceIte]
  by_cases hmB_pos : mB ≥ 1
  · have hmA0 : mA = 0 := hAB.resolve_right (by omega)
    have hmC0 : mC = 0 := hBC.resolve_left (by omega)
    simp only [hmA0, show ¬ ((0 : Nat) ≥ 1) by decide, hmB_pos, ↓reduceIte]
    have hγ1_le_ν : γ1 ≤ ν := by omega
    rcases hγ2_full with hγ2_0 | hγ2_ge
    · have hα_ge1 : α ≥ 1 := by omega
      have hL1_α : RealLogField.ofQ (R := R) cfg.L1 ≤ RealLogField.ofQ cfg.L1 * ofNatR α :=
        mul_nat_le_of_le_one hL1_nn hα_ge1
      have hγ1_term : RealLogField.ofQ (R := R) cfg.rC * ofNatR γ1 -
          RealLogField.ofQ (Q.frac 1 6) * ofNatR ν ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_left' hrC_nn (ofNatR_le (R := R) hγ1_le_ν)
        have h2 := sub_le_sub' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR ν))
        rw [← sub_mul'] at h2
        have h3 : (RealLogField.ofQ (R := R) cfg.rC - RealLogField.ofQ (Q.frac 1 6)) * ofNatR ν ≤ 0 := by
          have hm := mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hrC_sub_le0
          rwa [zero_mul'] at hm
        exact RealLogField.le_trans h2 h3
      rw [hγ2_0, ofNatR_zero, mul_zero', RealLogField.zero_add, RealLogField.sub_eq_add_neg]
      have htot :
          (RealLogField.ofQ (R := R) cfg.rC * ofNatR γ1 - RealLogField.ofQ (Q.frac 1 6) * ofNatR ν) +
          -(RealLogField.ofQ (if mB < cfg.k then cfg.gB_lo mB else cfg.rB * Q.ofNat mB)) ≤
          RealLogField.ofQ cfg.L1 * ofNatR α := by
        have h1 := add_le_add' hγ1_term (RealLogField.le_trans (hneg_gB_le mB hmB_pos) hL1_α)
        rwa [RealLogField.zero_add] at h1
      have hdrop : RealLogField.ofQ (R := R) cfg.L1 * ofNatR α ≤
          RealLogField.ofQ cfg.L1 * ofNatR α + RealLogField.ofQ cfg.L1 * ofNatR β +
          RealLogField.ofQ cfg.Kba * ofNatR δ := by
        have h1 := add_le_add' (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.L1 * ofNatR α)) htermB_nn
        rw [add_zero'] at h1
        have h2 := add_le_add' h1 htermBA_nn
        rwa [add_zero'] at h2
      exact RealLogField.le_trans htot hdrop
    · have hγ2_le : γ2 ≤ ν + mB := by omega
      have hbase :
          RealLogField.ofQ (R := R) cfg.rB * ofNatR γ2 + RealLogField.ofQ cfg.rC * ofNatR γ1 -
          RealLogField.ofQ (Q.frac 1 6) * ofNatR ν ≤
          RealLogField.ofQ cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rB * ofNatR mB := by
        have h1 := mul_le_mul_of_nonneg_left' hrB_nn (ofNatR_le (R := R) hγ2_le)
        have h2 := mul_le_mul_of_nonneg_left' hrC_nn (ofNatR_le (R := R) hγ1_le_ν)
        have h3 := sub_le_sub' (add_le_add' h1 h2) (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR ν))
        rw [ofNatR_add, RealLogField.left_distrib] at h3
        have hrew :
            RealLogField.ofQ (R := R) cfg.rB * ofNatR ν + RealLogField.ofQ cfg.rB * ofNatR mB +
            RealLogField.ofQ cfg.rC * ofNatR ν - RealLogField.ofQ (Q.frac 1 6) * ofNatR ν =
            RealLogField.ofQ cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rB * ofNatR mB := by
          rw [← hexcR, sub_mul', right_distrib', RealLogField.sub_eq_add_neg,
              RealLogField.sub_eq_add_neg]
          ac_rfl
        rwa [hrew] at h3
      have hbound_ν :
          RealLogField.ofQ (R := R) cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rB * ofNatR mB -
          RealLogField.ofQ (if mB < cfg.k then cfg.gB_lo mB else cfg.rB * Q.ofNat mB) ≤
          RealLogField.ofQ cfg.Kba * ofNatR δ := by
        by_cases hmk : mB < cfg.k
        · simp only [hmk, ↓reduceIte]
          have hν_ge : cfg.k - mB ≤ ν := by omega
          have hmdef_b := list_all_range_spec hMdef_all hmk
          simp only [hmB_pos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hmdef_b
          have hdefR : RealLogField.ofQ (R := R) cfg.rB * ofNatR mB - RealLogField.ofQ (cfg.gB_lo mB) ≤
              RealLogField.ofQ cfg.Mdef * ofNatR ν := by
            have h1 := RealLogField.ofQ_le_iff (R := R).mpr hmdef_b.1
            rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_mul, ofQ_ofNat_eq, ofQ_ofNat_eq] at h1
            exact RealLogField.le_trans h1 (mul_le_mul_of_nonneg_left' hMdef_nn (ofNatR_le hν_ge))
          have hrew :
              RealLogField.ofQ (R := R) cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rB * ofNatR mB -
              RealLogField.ofQ (cfg.gB_lo mB) =
              RealLogField.ofQ cfg.exc * ofNatR ν +
              (RealLogField.ofQ cfg.rB * ofNatR mB - RealLogField.ofQ (cfg.gB_lo mB)) := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.add_assoc]
          rw [hrew]
          have h1 := add_le_add' (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.exc * ofNatR ν)) hdefR
          rw [← right_distrib'] at h1
          exact RealLogField.le_trans h1
            (RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexcM_Kba)
              (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ)))
        · simp only [hmk, ↓reduceIte]
          rw [RealLogField.ofQ_mul, ofQ_ofNat_eq, add_neg_cancel_right']
          exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kba)
            (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ))
      have htot := RealLogField.le_trans (sub_le_sub' hbase (RealLogField.le_refl _)) hbound_ν
      have hdrop : RealLogField.ofQ (R := R) cfg.Kba * ofNatR δ ≤
          RealLogField.ofQ cfg.L1 * ofNatR α + RealLogField.ofQ cfg.L1 * ofNatR β +
          RealLogField.ofQ cfg.Kba * ofNatR δ := by
        have h0 : (0 : R) ≤ RealLogField.ofQ cfg.L1 * ofNatR α + RealLogField.ofQ cfg.L1 * ofNatR β :=
          add_le_add' htermA_nn htermB_nn |> fun h => by rwa [add_zero'] at h
        have h1 := add_le_add_right' h0 (RealLogField.ofQ (R := R) cfg.Kba * ofNatR δ)
        rwa [RealLogField.zero_add] at h1
      exact RealLogField.le_trans htot hdrop
  · by_cases hmC_pos : mC ≥ 1
    · have hmA0 : mA = 0 := hAC.resolve_right (by omega)
      simp only [hmA0, show ¬ ((0 : Nat) ≥ 1) by decide, hmB_pos, hmC_pos, ↓reduceIte]
      have hγ2_le_ν : γ2 ≤ ν := by omega
      rcases hγ1_full with hγ1_0 | hγ1_ge
      · have hβ_ge1 : β ≥ 1 := by omega
        have hL1_β : RealLogField.ofQ (R := R) cfg.L1 ≤ RealLogField.ofQ cfg.L1 * ofNatR β :=
          mul_nat_le_of_le_one hL1_nn hβ_ge1
        have hγ2_term : RealLogField.ofQ (R := R) cfg.rB * ofNatR γ2 -
            RealLogField.ofQ (Q.frac 1 6) * ofNatR ν ≤ 0 := by
          have h1 := mul_le_mul_of_nonneg_left' hrB_nn (ofNatR_le (R := R) hγ2_le_ν)
          have h2 := sub_le_sub' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR ν))
          rw [← sub_mul'] at h2
          have h3 : (RealLogField.ofQ (R := R) cfg.rB - RealLogField.ofQ (Q.frac 1 6)) * ofNatR ν ≤ 0 := by
            have hm := mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hrB_sub_le0
            rwa [zero_mul'] at hm
          exact RealLogField.le_trans h2 h3
        rw [hγ1_0, ofNatR_zero, mul_zero', add_zero', RealLogField.sub_eq_add_neg]
        have htot :
            (RealLogField.ofQ (R := R) cfg.rB * ofNatR γ2 - RealLogField.ofQ (Q.frac 1 6) * ofNatR ν) +
            -(RealLogField.ofQ (if mC < cfg.k then cfg.gC_lo mC else cfg.rC * Q.ofNat mC)) ≤
            RealLogField.ofQ cfg.L1 * ofNatR β := by
          have h1 := add_le_add' hγ2_term (RealLogField.le_trans (hneg_gC_le mC hmC_pos) hL1_β)
          rwa [RealLogField.zero_add] at h1
        have hdrop : RealLogField.ofQ (R := R) cfg.L1 * ofNatR β ≤
            RealLogField.ofQ cfg.L1 * ofNatR α + RealLogField.ofQ cfg.L1 * ofNatR β +
            RealLogField.ofQ cfg.Kba * ofNatR δ := by
          have h1 := add_le_add' htermA_nn (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.L1 * ofNatR β))
          rw [RealLogField.zero_add] at h1
          have h2 := add_le_add' h1 htermBA_nn
          rwa [add_zero'] at h2
        exact RealLogField.le_trans htot hdrop
      · have hγ1_le : γ1 ≤ ν + mC := by omega
        have hbase :
            RealLogField.ofQ (R := R) cfg.rB * ofNatR γ2 + RealLogField.ofQ cfg.rC * ofNatR γ1 -
            RealLogField.ofQ (Q.frac 1 6) * ofNatR ν ≤
            RealLogField.ofQ cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rC * ofNatR mC := by
          have h1 := mul_le_mul_of_nonneg_left' hrB_nn (ofNatR_le (R := R) hγ2_le_ν)
          have h2 := mul_le_mul_of_nonneg_left' hrC_nn (ofNatR_le (R := R) hγ1_le)
          have h3 := sub_le_sub' (add_le_add' h1 h2) (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR ν))
          rw [ofNatR_add, RealLogField.left_distrib] at h3
          have hrew :
              RealLogField.ofQ (R := R) cfg.rB * ofNatR ν +
              (RealLogField.ofQ cfg.rC * ofNatR ν + RealLogField.ofQ cfg.rC * ofNatR mC) -
              RealLogField.ofQ (Q.frac 1 6) * ofNatR ν =
              RealLogField.ofQ cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rC * ofNatR mC := by
            rw [← hexcR, sub_mul', right_distrib', RealLogField.sub_eq_add_neg,
                RealLogField.sub_eq_add_neg]
            ac_rfl
          rwa [hrew] at h3
        have hbound_ν :
            RealLogField.ofQ (R := R) cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rC * ofNatR mC -
            RealLogField.ofQ (if mC < cfg.k then cfg.gC_lo mC else cfg.rC * Q.ofNat mC) ≤
            RealLogField.ofQ cfg.Kba * ofNatR δ := by
          by_cases hmk : mC < cfg.k
          · simp only [hmk, ↓reduceIte]
            have hν_ge : cfg.k - mC ≤ ν := by omega
            have hmdef_c := list_all_range_spec hMdef_all hmk
            simp only [hmC_pos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hmdef_c
            have hdefR : RealLogField.ofQ (R := R) cfg.rC * ofNatR mC - RealLogField.ofQ (cfg.gC_lo mC) ≤
                RealLogField.ofQ cfg.Mdef * ofNatR ν := by
              have h1 := RealLogField.ofQ_le_iff (R := R).mpr hmdef_c.2
              rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_mul, ofQ_ofNat_eq, ofQ_ofNat_eq] at h1
              exact RealLogField.le_trans h1 (mul_le_mul_of_nonneg_left' hMdef_nn (ofNatR_le hν_ge))
            have hrew :
                RealLogField.ofQ (R := R) cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rC * ofNatR mC -
                RealLogField.ofQ (cfg.gC_lo mC) =
                RealLogField.ofQ cfg.exc * ofNatR ν +
                (RealLogField.ofQ cfg.rC * ofNatR mC - RealLogField.ofQ (cfg.gC_lo mC)) := by
              rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.add_assoc]
            rw [hrew]
            have h1 := add_le_add' (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.exc * ofNatR ν)) hdefR
            rw [← right_distrib'] at h1
            exact RealLogField.le_trans h1
              (RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexcM_Kba)
                (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ)))
          · simp only [hmk, ↓reduceIte]
            rw [RealLogField.ofQ_mul, ofQ_ofNat_eq, add_neg_cancel_right']
            exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kba)
              (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ))
        have htot := RealLogField.le_trans (sub_le_sub' hbase (RealLogField.le_refl _)) hbound_ν
        have hdrop : RealLogField.ofQ (R := R) cfg.Kba * ofNatR δ ≤
            RealLogField.ofQ cfg.L1 * ofNatR α + RealLogField.ofQ cfg.L1 * ofNatR β +
            RealLogField.ofQ cfg.Kba * ofNatR δ := by
          have h0 : (0 : R) ≤ RealLogField.ofQ cfg.L1 * ofNatR α + RealLogField.ofQ cfg.L1 * ofNatR β :=
            add_le_add' htermA_nn htermB_nn |> fun h => by rwa [add_zero'] at h
          have h1 := add_le_add_right' h0 (RealLogField.ofQ (R := R) cfg.Kba * ofNatR δ)
          rwa [RealLogField.zero_add] at h1
        exact RealLogField.le_trans htot hdrop
    · have hγ1_le_ν : γ1 ≤ ν := by omega
      have hγ2_le_ν : γ2 ≤ ν := by omega
      have hν_part :
          RealLogField.ofQ (R := R) cfg.rB * ofNatR γ2 + RealLogField.ofQ cfg.rC * ofNatR γ1 -
          RealLogField.ofQ (Q.frac 1 6) * ofNatR ν ≤
          RealLogField.ofQ cfg.exc * ofNatR ν := by
        have h1 := mul_le_mul_of_nonneg_left' hrB_nn (ofNatR_le (R := R) hγ2_le_ν)
        have h2 := mul_le_mul_of_nonneg_left' hrC_nn (ofNatR_le (R := R) hγ1_le_ν)
        have h3 := sub_le_sub' (add_le_add' h1 h2) (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR ν))
        rwa [← right_distrib', ← sub_mul', hexcR] at h3
      have hdrop : RealLogField.ofQ (R := R) cfg.Kba * ofNatR δ ≤
          RealLogField.ofQ cfg.L1 * ofNatR α + RealLogField.ofQ cfg.L1 * ofNatR β +
          RealLogField.ofQ cfg.Kba * ofNatR δ := by
        have h0 : (0 : R) ≤ RealLogField.ofQ cfg.L1 * ofNatR α + RealLogField.ofQ cfg.L1 * ofNatR β :=
          add_le_add' htermA_nn htermB_nn |> fun h => by rwa [add_zero'] at h
        have h1 := add_le_add_right' h0 (RealLogField.ofQ (R := R) cfg.Kba * ofNatR δ)
        rwa [RealLogField.zero_add] at h1
      by_cases hmA_pos : mA ≥ 1
      · simp only [hmA_pos, ↓reduceIte]
        rw [RealLogField.ofQ_neg, RealLogField.sub_eq_add_neg, neg_neg']
        have hLA_mA : RealLogField.ofQ (R := R) (Q.frac 2 3 * cfg.rho2) ≤
            RealLogField.ofQ cfg.Kba * ofNatR mA := by
          rw [← hLA_eq]
          exact RealLogField.le_trans hLA_Kba (mul_nat_le_of_le_one hKba_nn hmA_pos)
        have hν_Kba : RealLogField.ofQ (R := R) cfg.exc * ofNatR ν ≤
            RealLogField.ofQ cfg.Kba * ofNatR ν :=
          mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kba
        have hsum : RealLogField.ofQ (R := R) cfg.Kba * ofNatR ν + RealLogField.ofQ cfg.Kba * ofNatR mA =
            RealLogField.ofQ cfg.Kba * ofNatR δ := by
          rw [← RealLogField.left_distrib, ← ofNatR_add, show ν + mA = δ by omega]
        have htot := add_le_add' (RealLogField.le_trans hν_part hν_Kba) hLA_mA
        rw [hsum] at htot
        exact RealLogField.le_trans htot hdrop
      · simp only [hmA_pos, hmB_pos, hmC_pos, ↓reduceIte, RealLogField.ofQ_zero, sub_zero']
        have htot := RealLogField.le_trans hν_part
          (RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kba)
            (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ)))
        exact RealLogField.le_trans htot hdrop

-- ============================================================================
-- PART 4: COVER `X` LOCAL VALUATION INPUTS & EXACT `p = 2, 3` DOMINANCE
-- ============================================================================

/-- Explicit piecewise local valuation lower bound on `overline{g_p + δ_p}` for Cover `X`
    (true `(1^6, 3^2)/(4^3)/(4^3)` ramification, `OAI-Beal` Sections 5–6 and Propositions 6.1–6.2). -/
def localGainX (cfg : CoverXConfig) (mA mB mC p : Nat) : Q :=
  if p = 2 then
    if mA ≥ 1 then
      if mA = 1 then Q.frac 1 12 - Q.frac 3 2 * cfg.rho2
      else if mA = 2 then Q.frac 1 6 - Q.ofInt 2 * cfg.rho2
      else if mA ≤ 5 then Q.frac 1 4 - Q.frac 1 2 * cfg.rho2
      else cfg.rA * Q.ofNat (mA - 2) + (Q.frac 1 4 - Q.frac 1 2 * cfg.rho2)
    else if mB ≥ 1 then
      -(Q.max 1 (Q.ofInt 2 - Q.ofNat mB / Q.ofNat 4) * cfg.rho2)
    else if mC ≥ 1 then
      -(Q.max 1 (Q.ofInt 2 - Q.ofNat mC / Q.ofNat 4) * cfg.rho2)
    else 0
  else if p = 3 then
    if mA ≥ 1 then
      if mA = 1 then Q.frac 1 12 - cfg.rho2
      else if mA = 2 then Q.frac 1 8 - Q.frac 13 24 * cfg.rho2
      else if mA ≤ 5 then Q.frac 1 8 - Q.frac 1 4 * cfg.rho2
      else cfg.rA * Q.ofNat (mA - 2) + (Q.frac 1 8 - Q.frac 1 4 * cfg.rho2)
    else if mB ≥ 1 then
      -(Q.max (Q.frac 1 2) (Q.frac 3 2 - Q.ofNat mB / Q.ofNat 4) * cfg.rho2)
    else if mC ≥ 1 then
      -(Q.max (Q.frac 1 2) (Q.frac 3 2 - Q.ofNat mC / Q.ofNat 4) * cfg.rho2)
    else -(Q.frac 1 2 * cfg.rho2)
  else
    if mA ≥ 1 then
      if mA < 4 then gA_small cfg.rho2 mA else cfg.rA * Q.ofNat mA
    else if mB ≥ 1 then
      -(Q.max 0 (1 - Q.ofNat mB / Q.ofNat 4) * cfg.rho2)
    else if mC ≥ 1 then
      -(Q.max 0 (1 - Q.ofNat mC / Q.ofNat 4) * cfg.rho2)
    else 0

/-- Good-prime (`p ≥ 5`) reference local gain on Cover `X`. -/
def localGainX_good (cfg : CoverXConfig) (mA mB mC : Nat) : Q :=
  localGainX cfg mA mB mC 5

/-- **Proposition 6.1 (Exact Dyadic Dominance on Cover `X`, ALL `m ≥ 0`):**
    `localGainX(p = 2) ≥ localGainX_good - λ_{2,X}` unconditionally! -/
theorem localGainX_p2_ge_good {R : Type} [RealLogField R]
    {cfg : CoverXConfig} (hcfg : cfg.Valid) (mA mB mC : Nat) :
    RealLogField.ofQ (R := R) (localGainX_good cfg mA mB mC) - RealLogField.ofQ cfg.lam2_X ≤
    RealLogField.ofQ (localGainX cfg mA mB mC 2) := by
  rcases hcfg with ⟨hrho_posQ, hrho_leQ, hrA_posQ, _, _, _, _, _, _,
    hl2_rho, hl2_m1, hl2_m2, hl2_m5, hl2_m6, _⟩
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ cfg.rho2 := le_of_lt' (ofQ_pos hrho_posQ)
  have hrA_nn : (0 : R) ≤ RealLogField.ofQ cfg.rA := le_of_lt' (ofQ_pos hrA_posQ)
  have h14_nn : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 4 - Q.frac 1 2 * cfg.rho2) := by
    rw [ofQ_sub, RealLogField.ofQ_mul]
    apply sub_nonneg_of_le
    exact RealLogField.le_trans
      (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 2))
        (RealLogField.ofQ_le_iff (R := R).mpr hrho_leQ))
      (by rw [← RealLogField.ofQ_mul]; exact RealLogField.ofQ_le_iff.mpr (by decide))
  have hl2_nn : (0 : R) ≤ RealLogField.ofQ cfg.lam2_X :=
    RealLogField.le_trans hrho_nn (RealLogField.ofQ_le_iff.mpr hl2_rho)
  unfold localGainX_good localGainX
  simp only [show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, ↓reduceIte]
  by_cases hmA : mA ≥ 1
  · simp only [hmA, ↓reduceIte]
    by_cases hm1 : mA = 1
    · simp only [hm1, show (1 : Nat) < 4 by decide, ↓reduceIte, gA_small]
      have h := RealLogField.ofQ_le_iff (R := R).mpr hl2_m1
      rw [ofQ_sub, RealLogField.ofQ_mul] at h
      rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, ofQ_sub, RealLogField.ofQ_mul]
      have hdiff : -(RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ cfg.rho2) -
          (RealLogField.ofQ (Q.frac 1 12) - RealLogField.ofQ (Q.frac 3 2) * RealLogField.ofQ cfg.rho2) =
          RealLogField.ofQ (Q.frac 7 6) * RealLogField.ofQ cfg.rho2 - RealLogField.ofQ (Q.frac 1 12) := by
        have hq : Q.frac 3 2 - Q.frac 1 3 = Q.frac 7 6 := by decide
        have hcoeff : RealLogField.ofQ (R := R) (Q.frac 3 2) * RealLogField.ofQ cfg.rho2 +
            -(RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.rho2) =
            RealLogField.ofQ (Q.frac 7 6) * RealLogField.ofQ cfg.rho2 := by
          rw [← neg_mul', ← right_distrib', ← RealLogField.sub_eq_add_neg, ← ofQ_sub, hq]
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg',
            RealLogField.sub_eq_add_neg]
        have e : -(RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ cfg.rho2) +
            (-RealLogField.ofQ (Q.frac 1 12) + RealLogField.ofQ (Q.frac 3 2) * RealLogField.ofQ cfg.rho2) =
            (RealLogField.ofQ (Q.frac 3 2) * RealLogField.ofQ cfg.rho2 +
             -(RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.rho2)) +
            -RealLogField.ofQ (Q.frac 1 12) := by ac_rfl
        rw [e, hcoeff]
      rw [← hdiff] at h
      exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
    · by_cases hm2 : mA = 2
      · simp only [hm2, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) < 4 by decide, ↓reduceIte, gA_small]
        have h := RealLogField.ofQ_le_iff (R := R).mpr hl2_m2
        rw [ofQ_sub, RealLogField.ofQ_mul] at h
        rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, ofQ_sub, RealLogField.ofQ_mul]
        have hdiff : -(RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.ofQ cfg.rho2) -
            (RealLogField.ofQ (Q.frac 1 6) - RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ cfg.rho2) =
            RealLogField.ofQ (Q.frac 11 6) * RealLogField.ofQ cfg.rho2 - RealLogField.ofQ (Q.frac 1 6) := by
          have hq : Q.ofInt 2 - Q.frac 1 6 = Q.frac 11 6 := by decide
          have hcoeff : RealLogField.ofQ (R := R) (Q.ofInt 2) * RealLogField.ofQ cfg.rho2 +
              -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.rho2) =
              RealLogField.ofQ (Q.frac 11 6) * RealLogField.ofQ cfg.rho2 := by
            rw [← neg_mul', ← right_distrib', ← RealLogField.sub_eq_add_neg, ← ofQ_sub, hq]
          rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg',
              RealLogField.sub_eq_add_neg]
          have e : -(RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.ofQ cfg.rho2) +
              (-RealLogField.ofQ (Q.frac 1 6) + RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ cfg.rho2) =
              (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ cfg.rho2 +
               -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.rho2)) +
              -RealLogField.ofQ (Q.frac 1 6) := by ac_rfl
          rw [e, hcoeff]
        rw [← hdiff] at h
        exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
      · by_cases hm3 : mA = 3
        · simp only [hm3, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
                     show (3 : Nat) < 4 by decide, show (3 : Nat) ≤ 5 by decide,
                     ↓reduceIte, gA_small, RealLogField.ofQ_zero]
          have h0 : (0 : R) - RealLogField.ofQ cfg.lam2_X ≤ 0 := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.zero_add, ← neg_zero']; exact neg_le_neg' hl2_nn
          exact RealLogField.le_trans h0 h14_nn
        · by_cases hm5 : mA ≤ 5
          · simp only [hm1, hm2, hm5, show ¬ (mA < 4) by omega, ↓reduceIte]
            have h := RealLogField.ofQ_le_iff (R := R).mpr hl2_m5
            rw [ofQ_sub, RealLogField.ofQ_mul] at h
            have hmle : RealLogField.ofQ (R := R) cfg.rA * ofNatR mA ≤
                RealLogField.ofQ (Q.ofInt 5) * RealLogField.ofQ cfg.rA := by
              rw [RealLogField.mul_comm (RealLogField.ofQ (Q.ofInt 5))]
              exact mul_le_mul_of_nonneg_left' hrA_nn (ofNatR_le hm5)
            rw [RealLogField.ofQ_mul, ofQ_ofNat_eq]
            have h1 := sub_le_sub' hmle (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 4 - Q.frac 1 2 * cfg.rho2)))
            have h2 := RealLogField.le_trans h1 h
            exact sub_le_of_le_add' (le_of_sub_le_sub_right' h2 |> fun t => by rwa [RealLogField.add_comm] at t)
          · simp only [hm1, hm2, hm5, show ¬ (mA < 4) by omega, ↓reduceIte]
            have h := RealLogField.ofQ_le_iff (R := R).mpr hl2_m6
            rw [ofQ_sub, RealLogField.ofQ_mul] at h
            rw [RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_mul,
                ofQ_ofNat_eq, ofQ_ofNat_eq, ofNatR_sub (by omega : 2 ≤ mA), mul_sub']
            have h2eq : RealLogField.ofQ (R := R) (Q.ofInt 2) = ofNatR 2 := rfl
            rw [h2eq, RealLogField.mul_comm (ofNatR 2)] at h
            have h2 := le_of_sub_le_sub_right' h
            apply sub_le_of_le_add'
            have h3 : RealLogField.ofQ (R := R) cfg.rA * ofNatR mA =
                RealLogField.ofQ cfg.rA * ofNatR mA - RealLogField.ofQ cfg.rA * ofNatR 2 +
                RealLogField.ofQ cfg.rA * ofNatR 2 := (sub_add_cancel' _ _).symm
            conv => lhs; rw [h3]
            have hstep := RealLogField.add_le_add_left h2
              (RealLogField.ofQ (R := R) cfg.rA * ofNatR mA - RealLogField.ofQ cfg.rA * ofNatR 2)
            have hrew :
                RealLogField.ofQ (R := R) cfg.rA * ofNatR mA - RealLogField.ofQ cfg.rA * ofNatR 2 +
                (RealLogField.ofQ cfg.lam2_X + RealLogField.ofQ (Q.frac 1 4 - Q.frac 1 2 * cfg.rho2)) =
                RealLogField.ofQ cfg.rA * ofNatR mA - RealLogField.ofQ cfg.rA * ofNatR 2 +
                RealLogField.ofQ (Q.frac 1 4 - Q.frac 1 2 * cfg.rho2) + RealLogField.ofQ cfg.lam2_X := by ac_rfl
            rwa [hrew] at hstep
  · simp only [hmA, ↓reduceIte]
    have hBC_case : ∀ m : Nat,
        RealLogField.ofQ (R := R) (-(Q.max 0 (1 - Q.ofNat m / Q.ofNat 4) * cfg.rho2)) -
        RealLogField.ofQ cfg.lam2_X ≤
        RealLogField.ofQ (-(Q.max 1 (Q.ofInt 2 - Q.ofNat m / Q.ofNat 4) * cfg.rho2)) := by
      intro m
      have hshift : RealLogField.ofQ (R := R) (Q.ofInt 2 - Q.ofNat m / Q.ofNat 4) =
          RealLogField.ofQ 1 + RealLogField.ofQ (1 - Q.ofNat m / Q.ofNat 4) := by
        rw [ofQ_sub, ofQ_sub, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            ← RealLogField.add_assoc, ← RealLogField.ofQ_add]
        have hq : (1 : Q) + 1 = Q.ofInt 2 := by decide
        rw [hq]
      have hmax := ofQ_max_shift_le hshift
      have hmul := mul_le_mul_of_nonneg_right' hrho_nn hmax
      rw [right_distrib', RealLogField.ofQ_one, RealLogField.one_mul] at hmul
      have hneg := neg_le_neg' hmul
      rw [neg_add'] at hneg
      rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, RealLogField.ofQ_neg, RealLogField.ofQ_mul]
      have hrho_l2 : RealLogField.ofQ (R := R) cfg.rho2 ≤ RealLogField.ofQ cfg.lam2_X :=
        RealLogField.ofQ_le_iff.mpr hl2_rho
      have hrew : -RealLogField.ofQ (R := R) cfg.rho2 +
          -(RealLogField.ofQ (Q.max 0 (1 - Q.ofNat m / Q.ofNat 4)) * RealLogField.ofQ cfg.rho2) =
          -(RealLogField.ofQ (Q.max 0 (1 - Q.ofNat m / Q.ofNat 4)) * RealLogField.ofQ cfg.rho2) -
          RealLogField.ofQ cfg.rho2 := by rw [RealLogField.add_comm, RealLogField.sub_eq_add_neg]
      rw [hrew] at hneg
      exact RealLogField.le_trans (sub_le_sub' (RealLogField.le_refl _) hrho_l2) hneg
    by_cases hmB : mB ≥ 1
    · simp only [hmB, ↓reduceIte]; exact hBC_case mB
    · by_cases hmC : mC ≥ 1
      · simp only [hmB, hmC, ↓reduceIte]; exact hBC_case mC
      · simp only [hmB, hmC, ↓reduceIte, RealLogField.ofQ_zero]
        rw [RealLogField.sub_eq_add_neg, RealLogField.zero_add, ← neg_zero']; exact neg_le_neg' hl2_nn

/-- **Proposition 6.2 (Exact Triadic Dominance on Cover `X`, ALL `m ≥ 0`):**
    `localGainX(p = 3) ≥ localGainX_good - λ_{3,X}` unconditionally! -/
theorem localGainX_p3_ge_good {R : Type} [RealLogField R]
    {cfg : CoverXConfig} (hcfg : cfg.Valid) (mA mB mC : Nat) :
    RealLogField.ofQ (R := R) (localGainX_good cfg mA mB mC) - RealLogField.ofQ cfg.lam3_X ≤
    RealLogField.ofQ (localGainX cfg mA mB mC 3) := by
  rcases hcfg with ⟨hrho_posQ, hrho_leQ, hrA_posQ, _, _, _, _, _, _,
    _, _, _, _, _, hl3_half, hl3_m1, hl3_m2, hl3_m5, hl3_m6, _⟩
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ cfg.rho2 := le_of_lt' (ofQ_pos hrho_posQ)
  have hrA_nn : (0 : R) ≤ RealLogField.ofQ cfg.rA := le_of_lt' (ofQ_pos hrA_posQ)
  have h18_nn : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 8 - Q.frac 1 4 * cfg.rho2) := by
    rw [ofQ_sub, RealLogField.ofQ_mul]
    apply sub_nonneg_of_le
    exact RealLogField.le_trans
      (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 4))
        (RealLogField.ofQ_le_iff (R := R).mpr hrho_leQ))
      (by rw [← RealLogField.ofQ_mul]; exact RealLogField.ofQ_le_iff.mpr (by decide))
  have hl3_halfR : RealLogField.ofQ (R := R) (Q.frac 1 2 * cfg.rho2) ≤ RealLogField.ofQ cfg.lam3_X :=
    RealLogField.ofQ_le_iff.mpr hl3_half
  have hl3_nn : (0 : R) ≤ RealLogField.ofQ cfg.lam3_X :=
    RealLogField.le_trans
      (by rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn)
      hl3_halfR
  unfold localGainX_good localGainX
  simp only [show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide,
             show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
  by_cases hmA : mA ≥ 1
  · simp only [hmA, ↓reduceIte]
    by_cases hm1 : mA = 1
    · simp only [hm1, show (1 : Nat) < 4 by decide, ↓reduceIte, gA_small]
      have h := RealLogField.ofQ_le_iff (R := R).mpr hl3_m1
      rw [ofQ_sub, RealLogField.ofQ_mul] at h
      rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, ofQ_sub]
      have hdiff : -(RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ cfg.rho2) -
          (RealLogField.ofQ (Q.frac 1 12) - RealLogField.ofQ cfg.rho2) =
          RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.rho2 - RealLogField.ofQ (Q.frac 1 12) := by
        have hq : (1 : Q) - Q.frac 1 3 = Q.frac 2 3 := by decide
        have hcoeff : RealLogField.ofQ (R := R) cfg.rho2 +
            -(RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.rho2) =
            RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.rho2 := by
          conv => lhs; arg 1; rw [← RealLogField.one_mul (RealLogField.ofQ (R := R) cfg.rho2), ← RealLogField.ofQ_one]
          rw [← neg_mul', ← right_distrib', ← RealLogField.sub_eq_add_neg, ← ofQ_sub, hq]
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg',
            RealLogField.sub_eq_add_neg]
        have e : -(RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ cfg.rho2) +
            (-RealLogField.ofQ (Q.frac 1 12) + RealLogField.ofQ cfg.rho2) =
            (RealLogField.ofQ cfg.rho2 +
             -(RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.rho2)) +
            -RealLogField.ofQ (Q.frac 1 12) := by ac_rfl
        rw [e, hcoeff]
      rw [← hdiff] at h
      exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
    · by_cases hm2 : mA = 2
      · simp only [hm2, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) < 4 by decide, ↓reduceIte, gA_small]
        have h := RealLogField.ofQ_le_iff (R := R).mpr hl3_m2
        rw [ofQ_sub, RealLogField.ofQ_mul] at h
        rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, ofQ_sub, RealLogField.ofQ_mul]
        have hdiff : -(RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.ofQ cfg.rho2) -
            (RealLogField.ofQ (Q.frac 1 8) - RealLogField.ofQ (Q.frac 13 24) * RealLogField.ofQ cfg.rho2) =
            RealLogField.ofQ (Q.frac 3 8) * RealLogField.ofQ cfg.rho2 - RealLogField.ofQ (Q.frac 1 8) := by
          have hq : Q.frac 13 24 - Q.frac 1 6 = Q.frac 3 8 := by decide
          have hcoeff : RealLogField.ofQ (R := R) (Q.frac 13 24) * RealLogField.ofQ cfg.rho2 +
              -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.rho2) =
              RealLogField.ofQ (Q.frac 3 8) * RealLogField.ofQ cfg.rho2 := by
            rw [← neg_mul', ← right_distrib', ← RealLogField.sub_eq_add_neg, ← ofQ_sub, hq]
          rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg',
              RealLogField.sub_eq_add_neg]
          have e : -(RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.ofQ cfg.rho2) +
              (-RealLogField.ofQ (Q.frac 1 8) + RealLogField.ofQ (Q.frac 13 24) * RealLogField.ofQ cfg.rho2) =
              (RealLogField.ofQ (Q.frac 13 24) * RealLogField.ofQ cfg.rho2 +
               -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.rho2)) +
              -RealLogField.ofQ (Q.frac 1 8) := by ac_rfl
          rw [e, hcoeff]
        rw [← hdiff] at h
        exact sub_le_of_le_add' (le_of_sub_le_sub_right' h |> fun t => by rwa [RealLogField.add_comm] at t)
      · by_cases hm3 : mA = 3
        · simp only [hm3, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
                     show (3 : Nat) < 4 by decide, show (3 : Nat) ≤ 5 by decide,
                     ↓reduceIte, gA_small, RealLogField.ofQ_zero]
          have h0 : (0 : R) - RealLogField.ofQ cfg.lam3_X ≤ 0 := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.zero_add, ← neg_zero']; exact neg_le_neg' hl3_nn
          exact RealLogField.le_trans h0 h18_nn
        · by_cases hm5 : mA ≤ 5
          · simp only [hm1, hm2, hm5, show ¬ (mA < 4) by omega, ↓reduceIte]
            have h := RealLogField.ofQ_le_iff (R := R).mpr hl3_m5
            rw [ofQ_sub, RealLogField.ofQ_mul] at h
            have hmle : RealLogField.ofQ (R := R) cfg.rA * ofNatR mA ≤
                RealLogField.ofQ (Q.ofInt 5) * RealLogField.ofQ cfg.rA := by
              rw [RealLogField.mul_comm (RealLogField.ofQ (Q.ofInt 5))]
              exact mul_le_mul_of_nonneg_left' hrA_nn (ofNatR_le hm5)
            rw [RealLogField.ofQ_mul, ofQ_ofNat_eq]
            have h1 := sub_le_sub' hmle (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 8 - Q.frac 1 4 * cfg.rho2)))
            have h2 := RealLogField.le_trans h1 h
            exact sub_le_of_le_add' (le_of_sub_le_sub_right' h2 |> fun t => by rwa [RealLogField.add_comm] at t)
          · simp only [hm1, hm2, hm5, show ¬ (mA < 4) by omega, ↓reduceIte]
            have h := RealLogField.ofQ_le_iff (R := R).mpr hl3_m6
            rw [ofQ_sub, RealLogField.ofQ_mul] at h
            rw [RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_mul,
                ofQ_ofNat_eq, ofQ_ofNat_eq, ofNatR_sub (by omega : 2 ≤ mA), mul_sub']
            have h2eq : RealLogField.ofQ (R := R) (Q.ofInt 2) = ofNatR 2 := rfl
            rw [h2eq, RealLogField.mul_comm (ofNatR 2)] at h
            have h2 := le_of_sub_le_sub_right' h
            apply sub_le_of_le_add'
            have h3 : RealLogField.ofQ (R := R) cfg.rA * ofNatR mA =
                RealLogField.ofQ cfg.rA * ofNatR mA - RealLogField.ofQ cfg.rA * ofNatR 2 +
                RealLogField.ofQ cfg.rA * ofNatR 2 := (sub_add_cancel' _ _).symm
            conv => lhs; rw [h3]
            have hstep := RealLogField.add_le_add_left h2
              (RealLogField.ofQ (R := R) cfg.rA * ofNatR mA - RealLogField.ofQ cfg.rA * ofNatR 2)
            have hrew :
                RealLogField.ofQ (R := R) cfg.rA * ofNatR mA - RealLogField.ofQ cfg.rA * ofNatR 2 +
                (RealLogField.ofQ cfg.lam3_X + RealLogField.ofQ (Q.frac 1 8 - Q.frac 1 4 * cfg.rho2)) =
                RealLogField.ofQ cfg.rA * ofNatR mA - RealLogField.ofQ cfg.rA * ofNatR 2 +
                RealLogField.ofQ (Q.frac 1 8 - Q.frac 1 4 * cfg.rho2) + RealLogField.ofQ cfg.lam3_X := by ac_rfl
            rwa [hrew] at hstep
  · simp only [hmA, ↓reduceIte]
    have hBC_case : ∀ m : Nat,
        RealLogField.ofQ (R := R) (-(Q.max 0 (1 - Q.ofNat m / Q.ofNat 4) * cfg.rho2)) -
        RealLogField.ofQ cfg.lam3_X ≤
        RealLogField.ofQ (-(Q.max (Q.frac 1 2) (Q.frac 3 2 - Q.ofNat m / Q.ofNat 4) * cfg.rho2)) := by
      intro m
      have hshift : RealLogField.ofQ (R := R) (Q.frac 3 2 - Q.ofNat m / Q.ofNat 4) =
          RealLogField.ofQ (Q.frac 1 2) + RealLogField.ofQ (1 - Q.ofNat m / Q.ofNat 4) := by
        rw [ofQ_sub, ofQ_sub, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            ← RealLogField.add_assoc, ← RealLogField.ofQ_add]
        have hq : Q.frac 1 2 + 1 = Q.frac 3 2 := by decide
        rw [hq]
      have hmax := ofQ_max_shift_le hshift
      have hmul := mul_le_mul_of_nonneg_right' hrho_nn hmax
      rw [right_distrib'] at hmul
      have hneg := neg_le_neg' hmul
      rw [neg_add'] at hneg
      rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, RealLogField.ofQ_neg, RealLogField.ofQ_mul]
      rw [RealLogField.ofQ_mul] at hl3_halfR
      have hrew : -(RealLogField.ofQ (R := R) (Q.frac 1 2) * RealLogField.ofQ cfg.rho2) +
          -(RealLogField.ofQ (Q.max 0 (1 - Q.ofNat m / Q.ofNat 4)) * RealLogField.ofQ cfg.rho2) =
          -(RealLogField.ofQ (Q.max 0 (1 - Q.ofNat m / Q.ofNat 4)) * RealLogField.ofQ cfg.rho2) -
          RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ cfg.rho2 := by
        rw [RealLogField.add_comm, RealLogField.sub_eq_add_neg]
      rw [hrew] at hneg
      exact RealLogField.le_trans (sub_le_sub' (RealLogField.le_refl _) hl3_halfR) hneg
    by_cases hmB : mB ≥ 1
    · simp only [hmB, ↓reduceIte]; exact hBC_case mB
    · by_cases hmC : mC ≥ 1
      · simp only [hmB, hmC, ↓reduceIte]; exact hBC_case mC
      · simp only [hmB, hmC, ↓reduceIte, RealLogField.ofQ_zero]
        rw [RealLogField.ofQ_neg, RealLogField.sub_eq_add_neg, RealLogField.zero_add]
        exact neg_le_neg' hl3_halfR

-- ============================================================================
-- PART 5: COVER `X` PRIME-BY-PRIME ACCOUNTING (`k = 4` EXTENSIONS & `4`-FULL GAPS)
-- ============================================================================

/-- Extra small-prime loss indicator on Cover `X`: `λ_{2,X}` at `p = 2`, `λ_{3,X}` at `p = 3`, `0` otherwise. -/
def extraX {R : Type} [RealLogField R] (cfg : CoverXConfig) (p : Nat) : R :=
  if p = 2 then RealLogField.ofQ cfg.lam2_X
  else if p = 3 then RealLogField.ofQ cfg.lam3_X
  else 0

theorem localGainX_ge_good_sub_extra {R : Type} [RealLogField R]
    {cfg : CoverXConfig} (hcfg : cfg.Valid) (mA mB mC p : Nat) :
    RealLogField.ofQ (R := R) (localGainX_good cfg mA mB mC) - extraX cfg p ≤
    RealLogField.ofQ (localGainX cfg mA mB mC p) := by
  unfold extraX
  by_cases hp2 : p = 2
  · subst hp2; simp only [↓reduceIte]; exact localGainX_p2_ge_good hcfg mA mB mC
  · by_cases hp3 : p = 3
    · subst hp3; simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
      exact localGainX_p3_ge_good hcfg mA mB mC
    · simp only [hp2, hp3, ↓reduceIte, sub_zero']
      unfold localGainX_good localGainX
      simp only [hp2, hp3, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, ↓reduceIte]
      exact RealLogField.le_refl _

/-- **Cover `X` Prime-by-Prime Accounting for `k = 4` Extensions (`paper.tex` Section 6.3, Cases 1–4c):**
    For `A' = (a*y_2)/g_0`, `B' = (b*y_1)/g_0`, `C' = -(b - a)/g_0` with `y_1, y_2 ∈ P_4`,
    EVERY prime `p` satisfies:
      `r_A * v_p(y_2) - (1/12) * v_p(g_0) - localGainX(mA, mB, mC, p)
       ≤ L_{A,1} * v_p(a) + L_{B,1} * v_p(b) + K_{ba}^{ext} * v_p(b - a) + extraX(p)`. -/
theorem coverX_ext_lambda_bound {R : Type} [RealLogField R]
    {cfg : CoverXConfig} (hcfg : cfg.Valid)
    {a b d p : Nat} (ha : 1 ≤ a) (hab : a < b)
    (hy1 : IsKFull 4 (a * d + 1)) (hy2 : IsKFull 4 (b * d + 1)) (hp : IsPrime p) :
    let y1 := a * d + 1
    let y2 := b * d + 1
    let g0 := Nat.gcd (a * y2) (b * y1)
    let mA := padicVal ((a * y2) / g0) p
    let mB := padicVal ((b * y1) / g0) p
    let mC := padicVal ((b - a) / g0) p
    RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal y2 p) -
    RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g0 p) -
    RealLogField.ofQ (localGainX cfg mA mB mC p) ≤
    RealLogField.ofQ cfg.LA1_ext * ofNatR (padicVal a p) +
    RealLogField.ofQ cfg.LB1_ext * ofNatR (padicVal b p) +
    RealLogField.ofQ cfg.Kba_ext * ofNatR (padicVal (b - a) p) +
    extraX cfg p := by
  intro y1 y2 g0 mA mB mC
  have hdom := localGainX_ge_good_sub_extra (R := R) hcfg mA mB mC p
  suffices hgood :
      RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal y2 p) -
      RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g0 p) -
      RealLogField.ofQ (localGainX_good cfg mA mB mC) ≤
      RealLogField.ofQ cfg.LA1_ext * ofNatR (padicVal a p) +
      RealLogField.ofQ cfg.LB1_ext * ofNatR (padicVal b p) +
      RealLogField.ofQ cfg.Kba_ext * ofNatR (padicVal (b - a) p) by
    have hstep := sub_le_sub' (RealLogField.le_refl
      (RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal y2 p) -
       RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g0 p))) hdom
    rw [sub_sub_eq_sub_add'] at hstep
    exact RealLogField.le_trans hstep (add_le_add_right' hgood _)
  rcases hcfg with ⟨hrho_posQ, _, hrA_posQ, _, hexc_eq, hexc_posQ, hLC_eq, hLA1_eq, hLB1_eq,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hM14, hM1, hM2, hM3, hLC_KbaQ, hexcM_KbaQ, _, _⟩
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ cfg.rho2 := le_of_lt' (ofQ_pos hrho_posQ)
  have hrA_nn : (0 : R) ≤ RealLogField.ofQ cfg.rA := le_of_lt' (ofQ_pos hrA_posQ)
  have hLC_nn : (0 : R) ≤ RealLogField.ofQ cfg.LC := by
    rw [hLC_eq, RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn
  have hLA1_nn : (0 : R) ≤ RealLogField.ofQ cfg.LA1_ext := by
    rw [hLA1_eq, RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn
  have hLB1_nn : (0 : R) ≤ RealLogField.ofQ cfg.LB1_ext := by
    rw [hLB1_eq, RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn
  have hLC_Kba : RealLogField.ofQ (R := R) cfg.LC ≤ RealLogField.ofQ cfg.Kba_ext :=
    RealLogField.ofQ_le_iff.mpr hLC_KbaQ
  have hexcM_Kba : RealLogField.ofQ (R := R) cfg.exc + RealLogField.ofQ cfg.Mdef_ext ≤ RealLogField.ofQ cfg.Kba_ext := by
    rw [← RealLogField.ofQ_add]; exact RealLogField.ofQ_le_iff.mpr hexcM_KbaQ
  have hMdef_nn : (0 : R) ≤ RealLogField.ofQ cfg.Mdef_ext :=
    RealLogField.le_trans
      (by rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn)
      (RealLogField.ofQ_le_iff.mpr hM14)
  have hKba_nn : (0 : R) ≤ RealLogField.ofQ cfg.Kba_ext := RealLogField.le_trans hLC_nn hLC_Kba
  have hexc_le_Kba : RealLogField.ofQ (R := R) cfg.exc ≤ RealLogField.ofQ cfg.Kba_ext :=
    RealLogField.le_trans
      (by have h := RealLogField.add_le_add_left hMdef_nn (RealLogField.ofQ (R := R) cfg.exc)
          rwa [add_zero'] at h) hexcM_Kba
  have hexcR : RealLogField.ofQ (R := R) cfg.rA - RealLogField.ofQ (Q.frac 1 12) =
      RealLogField.ofQ cfg.exc := by rw [hexc_eq, ofQ_sub]
  let α := padicVal a p
  let β := padicVal b p
  let γ1 := padicVal y1 p
  let γ2 := padicVal y2 p
  let ν := padicVal g0 p
  let δ := padicVal (b - a) p
  have ha_pos : a > 0 := by omega
  have hb_pos : b > 0 := by omega
  have hy1_pos : y1 > 0 := by omega
  have hy2_pos : y2 > 0 := by omega
  have hba_pos : b - a > 0 := by omega
  have hay2_pos : a * y2 > 0 := Nat.mul_pos ha_pos hy2_pos
  have hby1_pos : b * y1 > 0 := Nat.mul_pos hb_pos hy1_pos
  have hg0_pos : g0 > 0 := Nat.gcd_pos_of_pos_left _ hay2_pos
  have hg0_a : g0 ∣ a * y2 := Nat.gcd_dvd_left _ _
  have hg0_b : g0 ∣ b * y1 := Nat.gcd_dvd_right _ _
  have hg0_c : g0 ∣ b - a := gcd_dioph_dvd_sub hab
  have hnu_eq : ν = min (α + γ2) (β + γ1) := by
    show padicVal (Nat.gcd (a * y2) (b * y1)) p = min (padicVal a p + padicVal y2 p) (padicVal b p + padicVal y1 p)
    rw [padicVal_gcd hay2_pos hby1_pos hp, padicVal_mul ha_pos hy2_pos hp, padicVal_mul hb_pos hy1_pos hp]
  have hnu_le_δ : ν ≤ δ := padicVal_le_of_dvd hg0_pos hba_pos hp hg0_c
  have hmC_eq : mC = δ - ν := padicVal_div hba_pos hg0_c hp
  have hmA_eq : mA = α + γ2 - ν := by
    show padicVal ((a * y2) / g0) p = padicVal a p + padicVal y2 p - padicVal g0 p
    rw [padicVal_div hay2_pos hg0_a hp, padicVal_mul ha_pos hy2_pos hp]
  have hmB_eq : mB = β + γ1 - ν := by
    show padicVal ((b * y1) / g0) p = padicVal b p + padicVal y1 p - padicVal g0 p
    rw [padicVal_div hby1_pos hg0_b hp, padicVal_mul hb_pos hy1_pos hp]
  have ⟨hCA, hCB, hAB⟩ := dioph_triple_val_exclusive (d := d) ha hab hp
  have hγ1_full : γ1 = 0 ∨ γ1 ≥ 4 := hy1.padicVal_eq_zero_or_ge hp
  have hγ2_full : γ2 = 0 ∨ γ2 ≥ 4 := hy2.padicVal_eq_zero_or_ge hp
  change RealLogField.ofQ (R := R) cfg.rA * ofNatR γ2 -
      RealLogField.ofQ (Q.frac 1 12) * ofNatR ν -
      RealLogField.ofQ (localGainX_good cfg mA mB mC) ≤
      RealLogField.ofQ cfg.LA1_ext * ofNatR α +
      RealLogField.ofQ cfg.LB1_ext * ofNatR β +
      RealLogField.ofQ cfg.Kba_ext * ofNatR δ
  have htermA_nn : (0 : R) ≤ RealLogField.ofQ cfg.LA1_ext * ofNatR α :=
    RealLogField.mul_nonneg hLA1_nn (ofNatR_nonneg α)
  have htermB_nn : (0 : R) ≤ RealLogField.ofQ cfg.LB1_ext * ofNatR β :=
    RealLogField.mul_nonneg hLB1_nn (ofNatR_nonneg β)
  have htermC_nn : (0 : R) ≤ RealLogField.ofQ cfg.Kba_ext * ofNatR δ :=
    RealLogField.mul_nonneg hKba_nn (ofNatR_nonneg δ)
  have hdropC : RealLogField.ofQ (R := R) cfg.Kba_ext * ofNatR δ ≤
      RealLogField.ofQ cfg.LA1_ext * ofNatR α + RealLogField.ofQ cfg.LB1_ext * ofNatR β +
      RealLogField.ofQ cfg.Kba_ext * ofNatR δ := by
    have h0 : (0 : R) ≤ RealLogField.ofQ cfg.LA1_ext * ofNatR α + RealLogField.ofQ cfg.LB1_ext * ofNatR β :=
      add_le_add' htermA_nn htermB_nn |> fun h => by rwa [add_zero'] at h
    have h1 := add_le_add_right' h0 (RealLogField.ofQ (R := R) cfg.Kba_ext * ofNatR δ)
    rwa [RealLogField.zero_add] at h1
  unfold localGainX_good localGainX
  simp only [show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, ↓reduceIte]
  by_cases hmA_pos : mA ≥ 1
  · -- `mA ≥ 1`, hence `mB = 0, mC = 0` (Cases 3a & 4c!)
    simp only [hmA_pos, ↓reduceIte]
    rcases hγ2_full with hγ2_0 | hγ2_ge
    · -- `γ2 = 0`: `α = ν + mA ≥ 1`, `-localGainX_good ≤ LA1_ext ≤ LA1_ext * α`
      have hα_ge1 : α ≥ 1 := by omega
      have hneg_le : -(RealLogField.ofQ (R := R) (if mA < 4 then gA_small cfg.rho2 mA else cfg.rA * Q.ofNat mA)) ≤
          RealLogField.ofQ cfg.LA1_ext := by
        by_cases hm4 : mA < 4
        · simp only [hm4, ↓reduceIte]
          have hcase : mA = 1 ∨ mA = 2 ∨ mA = 3 := by omega
          rcases hcase with hm1 | hm2 | hm3
          · rw [hm1]; simp only [gA_small, RealLogField.ofQ_neg, neg_neg', hLA1_eq]; exact RealLogField.le_refl _
          · rw [hm2]; simp only [gA_small, RealLogField.ofQ_neg, neg_neg', hLA1_eq, RealLogField.ofQ_mul]
            exact mul_le_mul_of_nonneg_right' hrho_nn (RealLogField.ofQ_le_iff.mpr (by decide))
          · rw [hm3]; simp only [gA_small, RealLogField.ofQ_zero, neg_zero']; exact hLA1_nn
        · simp only [hm4, ↓reduceIte, RealLogField.ofQ_mul]
          have hnn : (0 : R) ≤ RealLogField.ofQ cfg.rA * ofNatR mA :=
            RealLogField.mul_nonneg hrA_nn (ofNatR_nonneg mA)
          exact RealLogField.le_trans (by rw [← neg_zero']; exact neg_le_neg' hnn) hLA1_nn
      rw [hγ2_0, ofNatR_zero, mul_zero', RealLogField.sub_eq_add_neg,
          RealLogField.sub_eq_add_neg, RealLogField.zero_add]
      have hν_neg : -(RealLogField.ofQ (R := R) (Q.frac 1 12) * ofNatR ν) ≤ 0 := by
        rw [← neg_zero']
        exact neg_le_neg' (RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (ofNatR_nonneg ν))
      have htot : -(RealLogField.ofQ (R := R) (Q.frac 1 12) * ofNatR ν) +
          -(RealLogField.ofQ (if mA < 4 then gA_small cfg.rho2 mA else cfg.rA * Q.ofNat mA)) ≤
          RealLogField.ofQ cfg.LA1_ext * ofNatR α := by
        have h1 := add_le_add' hν_neg
          (RealLogField.le_trans hneg_le (mul_nat_le_of_le_one hLA1_nn hα_ge1))
        rwa [RealLogField.zero_add] at h1
      have hdropA : RealLogField.ofQ (R := R) cfg.LA1_ext * ofNatR α ≤
          RealLogField.ofQ cfg.LA1_ext * ofNatR α + RealLogField.ofQ cfg.LB1_ext * ofNatR β +
          RealLogField.ofQ cfg.Kba_ext * ofNatR δ := by
        have h1 := add_le_add' (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.LA1_ext * ofNatR α)) htermB_nn
        rw [add_zero'] at h1
        have h2 := add_le_add' h1 htermC_nn
        rwa [add_zero'] at h2
      exact RealLogField.le_trans htot hdropA
    · -- `γ2 ≥ 4`: `γ2 ≤ ν + mA` AND `ν + mA ≥ 4`!
      have hγ2_le : γ2 ≤ ν + mA := by omega
      have hbase :
          RealLogField.ofQ (R := R) cfg.rA * ofNatR γ2 - RealLogField.ofQ (Q.frac 1 12) * ofNatR ν ≤
          RealLogField.ofQ cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rA * ofNatR mA := by
        have h1 := mul_le_mul_of_nonneg_left' hrA_nn (ofNatR_le (R := R) hγ2_le)
        rw [ofNatR_add, RealLogField.left_distrib] at h1
        have h2 := sub_le_sub' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 12) * ofNatR ν))
        have hrew :
            RealLogField.ofQ (R := R) cfg.rA * ofNatR ν + RealLogField.ofQ cfg.rA * ofNatR mA -
            RealLogField.ofQ (Q.frac 1 12) * ofNatR ν =
            RealLogField.ofQ cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rA * ofNatR mA := by
          rw [← hexcR, sub_mul', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]; ac_rfl
        rwa [hrew] at h2
      have hbound :
          RealLogField.ofQ (R := R) cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rA * ofNatR mA -
          RealLogField.ofQ (if mA < 4 then gA_small cfg.rho2 mA else cfg.rA * Q.ofNat mA) ≤
          RealLogField.ofQ cfg.Kba_ext * ofNatR δ := by
        by_cases hm4 : mA < 4
        · simp only [hm4, ↓reduceIte]
          have hdefR : RealLogField.ofQ (R := R) cfg.rA * ofNatR mA -
              RealLogField.ofQ (gA_small cfg.rho2 mA) ≤
              RealLogField.ofQ cfg.Mdef_ext * ofNatR ν := by
            have hcase : mA = 1 ∨ mA = 2 ∨ mA = 3 := by omega
            rcases hcase with hm1 | hm2 | hm3
            · rw [hm1]
              have hν3 : 3 ≤ ν := by omega
              have h1 := RealLogField.ofQ_le_iff (R := R).mpr hM1
              rw [ofQ_div _ _ (by decide)] at h1
              have h2 := mul_le_mul_of_nonneg_right' (ofNatR_nonneg 3) h1
              have h3eq : RealLogField.ofQ (R := R) (3 : Q) = ofNatR 3 := rfl
              rw [h3eq, div_mul_cancel' (ne_of_gt (ofNatR_pos (by decide : 3 > 0))), ofQ_sub] at h2
              rw [ofNatR_one, mul_one']
              exact RealLogField.le_trans h2 (mul_le_mul_of_nonneg_left' hMdef_nn (ofNatR_le hν3))
            · rw [hm2]
              have hν2 : 2 ≤ ν := by omega
              have h1 := RealLogField.ofQ_le_iff (R := R).mpr hM2
              rw [ofQ_div _ _ (by decide)] at h1
              have h2 := mul_le_mul_of_nonneg_right' (ofNatR_nonneg 2) h1
              have h2eq : RealLogField.ofQ (R := R) (2 : Q) = ofNatR 2 := rfl
              rw [h2eq, div_mul_cancel' (ne_of_gt (ofNatR_pos (by decide : 2 > 0))),
                  ofQ_sub, RealLogField.ofQ_mul] at h2
              have hcomm : RealLogField.ofQ (R := R) (Q.ofInt 2) * RealLogField.ofQ cfg.rA =
                  RealLogField.ofQ cfg.rA * ofNatR 2 := RealLogField.mul_comm _ _
              rw [hcomm] at h2
              exact RealLogField.le_trans h2 (mul_le_mul_of_nonneg_left' hMdef_nn (ofNatR_le hν2))
            · rw [hm3]
              have hν1 : 1 ≤ ν := by omega
              have h1 := RealLogField.ofQ_le_iff (R := R).mpr hM3
              rw [ofQ_sub, RealLogField.ofQ_mul] at h1
              have hcomm : RealLogField.ofQ (R := R) (Q.ofInt 3) * RealLogField.ofQ cfg.rA =
                  RealLogField.ofQ cfg.rA * ofNatR 3 := RealLogField.mul_comm _ _
              rw [hcomm] at h1
              exact RealLogField.le_trans h1 (mul_nat_le_of_le_one hMdef_nn hν1)
          have hrew :
              RealLogField.ofQ (R := R) cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rA * ofNatR mA -
              RealLogField.ofQ (gA_small cfg.rho2 mA) =
              RealLogField.ofQ cfg.exc * ofNatR ν +
              (RealLogField.ofQ cfg.rA * ofNatR mA - RealLogField.ofQ (gA_small cfg.rho2 mA)) := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.add_assoc]
          rw [hrew]
          have h1 := add_le_add' (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.exc * ofNatR ν)) hdefR
          rw [← right_distrib'] at h1
          exact RealLogField.le_trans h1
            (RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexcM_Kba)
              (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ)))
        · simp only [hm4, ↓reduceIte]
          rw [RealLogField.ofQ_mul, ofQ_ofNat_eq, add_neg_cancel_right']
          exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kba)
            (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ))
      exact RealLogField.le_trans
        (RealLogField.le_trans (sub_le_sub' hbase (RealLogField.le_refl _)) hbound) hdropC
  · by_cases hmB_pos : mB ≥ 1
    · -- `mB ≥ 1`, hence `mA = 0, mC = 0` (Cases 3b & 4b!)
      simp only [hmA_pos, hmB_pos, ↓reduceIte]
      have hγ2_le_ν : γ2 ≤ ν := by omega
      have hν_part :
          RealLogField.ofQ (R := R) cfg.rA * ofNatR γ2 - RealLogField.ofQ (Q.frac 1 12) * ofNatR ν ≤
          RealLogField.ofQ cfg.exc * ofNatR ν := by
        have h1 := mul_le_mul_of_nonneg_left' hrA_nn (ofNatR_le (R := R) hγ2_le_ν)
        have h2 := sub_le_sub' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 12) * ofNatR ν))
        rwa [← sub_mul', hexcR] at h2
      rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, RealLogField.sub_eq_add_neg, neg_neg']
      rcases hγ1_full with hγ1_0 | hγ1_ge
      · -- `γ1 = 0`: `β = ν + mB ≥ 1`, bound `≤ Kba_ext * δ + LB1_ext * β`!
        have hβ_ge1 : β ≥ 1 := by omega
        have hloss_B : RealLogField.ofQ (R := R) (Q.max 0 (1 - Q.ofNat mB / Q.ofNat 4)) *
            RealLogField.ofQ cfg.rho2 ≤ RealLogField.ofQ cfg.LB1_ext * ofNatR β := by
          have h1 := mul_le_mul_of_nonneg_right' hrho_nn (max_zero_one_sub_div4_le (R := R) hmB_pos)
          have hLB1_rw : RealLogField.ofQ (R := R) (Q.frac 3 4) * RealLogField.ofQ cfg.rho2 =
              RealLogField.ofQ cfg.LB1_ext := by rw [hLB1_eq, RealLogField.ofQ_mul]
          rw [hLB1_rw] at h1
          exact RealLogField.le_trans h1 (mul_nat_le_of_le_one hLB1_nn hβ_ge1)
        have hν_Kba : RealLogField.ofQ (R := R) cfg.exc * ofNatR ν ≤
            RealLogField.ofQ cfg.Kba_ext * ofNatR δ :=
          RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kba)
            (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ))
        have htot := add_le_add' (RealLogField.le_trans hν_part hν_Kba) hloss_B
        have hdrop : RealLogField.ofQ (R := R) cfg.Kba_ext * ofNatR δ +
            RealLogField.ofQ cfg.LB1_ext * ofNatR β ≤
            RealLogField.ofQ cfg.LA1_ext * ofNatR α + RealLogField.ofQ cfg.LB1_ext * ofNatR β +
            RealLogField.ofQ cfg.Kba_ext * ofNatR δ := by
          have h1 := add_le_add_right' htermA_nn
            (RealLogField.ofQ (R := R) cfg.LB1_ext * ofNatR β + RealLogField.ofQ cfg.Kba_ext * ofNatR δ)
          rw [RealLogField.zero_add] at h1
          have hrew : RealLogField.ofQ (R := R) cfg.Kba_ext * ofNatR δ + RealLogField.ofQ cfg.LB1_ext * ofNatR β =
              RealLogField.ofQ cfg.LB1_ext * ofNatR β + RealLogField.ofQ cfg.Kba_ext * ofNatR δ := by ac_rfl
          have hrew2 : RealLogField.ofQ (R := R) cfg.LA1_ext * ofNatR α +
              (RealLogField.ofQ cfg.LB1_ext * ofNatR β + RealLogField.ofQ cfg.Kba_ext * ofNatR δ) =
              RealLogField.ofQ cfg.LA1_ext * ofNatR α + RealLogField.ofQ cfg.LB1_ext * ofNatR β +
              RealLogField.ofQ cfg.Kba_ext * ofNatR δ := by ac_rfl
          rw [hrew, ← hrew2]; exact h1
        exact RealLogField.le_trans htot hdrop
      · -- `γ1 ≥ 4`: `ν + mB ≥ 4`, so either `mB ≥ 4` (loss = 0) or `1 ≤ mB ≤ 3` with `ν ≥ 4 - mB`!
        have hloss_ν : RealLogField.ofQ (R := R) (Q.max 0 (1 - Q.ofNat mB / Q.ofNat 4)) *
            RealLogField.ofQ cfg.rho2 ≤ RealLogField.ofQ cfg.Mdef_ext * ofNatR ν := by
          by_cases hm4 : mB ≥ 4
          · rw [max_zero_one_sub_div4_eq_zero hm4, zero_mul']
            exact RealLogField.mul_nonneg hMdef_nn (ofNatR_nonneg ν)
          · have hν_ge : 4 - mB ≤ ν := by omega
            have h1 := mul_le_mul_of_nonneg_right' hrho_nn (max_zero_one_sub_div4_le_sub (R := R) (by omega : mB ≤ 4))
            have hrew : RealLogField.ofQ (R := R) (Q.frac 1 4) * ofNatR (4 - mB) * RealLogField.ofQ cfg.rho2 =
                RealLogField.ofQ (Q.frac 1 4 * cfg.rho2) * ofNatR (4 - mB) := by
              rw [RealLogField.ofQ_mul]; ac_rfl
            rw [hrew] at h1
            have h2 := mul_le_mul_of_nonneg_right' (ofNatR_nonneg (4 - mB)) (RealLogField.ofQ_le_iff (R := R).mpr hM14)
            exact RealLogField.le_trans (RealLogField.le_trans h1 h2)
              (mul_le_mul_of_nonneg_left' hMdef_nn (ofNatR_le hν_ge))
        have htot := add_le_add' hν_part hloss_ν
        rw [← right_distrib'] at htot
        have hKba := RealLogField.le_trans htot
          (RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexcM_Kba)
            (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ)))
        exact RealLogField.le_trans hKba hdropC
    · -- `mA = 0, mB = 0`, `mC ≥ 0` (Cases 1, 2, 4a!)
      have hγ2_le_ν : γ2 ≤ ν := by omega
      have hν_part :
          RealLogField.ofQ (R := R) cfg.rA * ofNatR γ2 - RealLogField.ofQ (Q.frac 1 12) * ofNatR ν ≤
          RealLogField.ofQ cfg.exc * ofNatR ν := by
        have h1 := mul_le_mul_of_nonneg_left' hrA_nn (ofNatR_le (R := R) hγ2_le_ν)
        have h2 := sub_le_sub' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 1 12) * ofNatR ν))
        rwa [← sub_mul', hexcR] at h2
      by_cases hmC_pos : mC ≥ 1
      · simp only [hmA_pos, hmB_pos, hmC_pos, ↓reduceIte]
        rw [RealLogField.ofQ_neg, RealLogField.ofQ_mul, RealLogField.sub_eq_add_neg, neg_neg']
        have hloss_C : RealLogField.ofQ (R := R) (Q.max 0 (1 - Q.ofNat mC / Q.ofNat 4)) *
            RealLogField.ofQ cfg.rho2 ≤ RealLogField.ofQ cfg.Kba_ext * ofNatR mC := by
          have h1 := mul_le_mul_of_nonneg_right' hrho_nn (max_zero_one_sub_div4_le (R := R) hmC_pos)
          have hLC_rw : RealLogField.ofQ (R := R) (Q.frac 3 4) * RealLogField.ofQ cfg.rho2 =
              RealLogField.ofQ cfg.LC := by rw [hLC_eq, RealLogField.ofQ_mul]
          rw [hLC_rw] at h1
          exact RealLogField.le_trans (RealLogField.le_trans h1 hLC_Kba) (mul_nat_le_of_le_one hKba_nn hmC_pos)
        have hν_Kba : RealLogField.ofQ (R := R) cfg.exc * ofNatR ν ≤
            RealLogField.ofQ cfg.Kba_ext * ofNatR ν :=
          mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kba
        have htot := add_le_add' (RealLogField.le_trans hν_part hν_Kba) hloss_C
        rw [← RealLogField.left_distrib, ← ofNatR_add, show ν + mC = δ by omega] at htot
        exact RealLogField.le_trans htot hdropC
      · simp only [hmA_pos, hmB_pos, hmC_pos, ↓reduceIte, RealLogField.ofQ_zero, sub_zero']
        have htot := RealLogField.le_trans hν_part
          (RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kba)
            (mul_le_mul_of_nonneg_left' hKba_nn (ofNatR_le hnu_le_δ)))
        exact RealLogField.le_trans htot hdropC

/-- Pairwise coprimality of `(Y/g, X/g, (Y - X)/g)` for any `1 ≤ X < Y` with `g = gcd(X, Y)`. -/
theorem gap_triple_val_exclusive {X Y p : Nat} (hX : 1 ≤ X) (hXY : X < Y) (hp : IsPrime p) :
    let g := Nat.gcd X Y
    let mA := padicVal (Y / g) p
    let mB := padicVal (X / g) p
    let mC := padicVal ((Y - X) / g) p
    (mA = 0 ∨ mB = 0) ∧ (mA = 0 ∨ mC = 0) ∧ (mB = 0 ∨ mC = 0) := by
  intro g mA mB mC
  have hX_pos : X > 0 := by omega
  have hY_pos : Y > 0 := by omega
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left _ hX_pos
  have hg_X : g ∣ X := Nat.gcd_dvd_left X Y
  have hg_Y : g ∣ Y := Nat.gcd_dvd_right X Y
  have hg_d : g ∣ Y - X := Nat.dvd_sub hg_Y hg_X
  have hnu : padicVal g p = min (padicVal X p) (padicVal Y p) := padicVal_gcd hX_pos hY_pos hp
  have hmA_eq : mA = padicVal Y p - padicVal g p := padicVal_div hY_pos hg_Y hp
  have hmB_eq : mB = padicVal X p - padicVal g p := padicVal_div hX_pos hg_X hp
  have hAB : mA = 0 ∨ mB = 0 := by omega
  have hsum : X / g + (Y - X) / g = Y / g := by
    have hmul : (X / g + (Y - X) / g) * g = (Y / g) * g := by
      rw [Nat.add_mul, Nat.div_mul_cancel hg_X, Nat.div_mul_cancel hg_d, Nat.div_mul_cancel hg_Y]
      omega
    exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
  have hA_pos : Y / g > 0 := Nat.div_pos (Nat.le_of_dvd hY_pos hg_Y) hg_pos
  have hB_pos : X / g > 0 := Nat.div_pos (Nat.le_of_dvd hX_pos hg_X) hg_pos
  have hC_pos : (Y - X) / g > 0 := Nat.div_pos (Nat.le_of_dvd (by omega) hg_d) hg_pos
  have hAC : mA = 0 ∨ mC = 0 := by
    by_cases h1 : mA = 0
    · left; exact h1
    · by_cases h2 : mC = 0
      · right; exact h2
      · exfalso
        have hpA : p ∣ Y / g := dvd_of_padicVal_pos hA_pos hp.1 (by omega)
        have hpC : p ∣ (Y - X) / g := dvd_of_padicVal_pos hC_pos hp.1 (by omega)
        have hsub : Y / g - (Y - X) / g = X / g := by omega
        have hpB : p ∣ X / g := by rw [← hsub]; exact Nat.dvd_sub hpA hpC
        have hmB_pos : mB ≥ 1 := padicVal_pos_of_dvd hB_pos hp.1 hpB
        omega
  have hBC : mB = 0 ∨ mC = 0 := by
    by_cases h1 : mB = 0
    · left; exact h1
    · by_cases h2 : mC = 0
      · right; exact h2
      · exfalso
        have hpB : p ∣ X / g := dvd_of_padicVal_pos hB_pos hp.1 (by omega)
        have hpC : p ∣ (Y - X) / g := dvd_of_padicVal_pos hC_pos hp.1 (by omega)
        have hpA : p ∣ Y / g := by rw [← hsum]; exact Nat.dvd_add hpB hpC
        have hmA_pos : mA ≥ 1 := padicVal_pos_of_dvd hA_pos hp.1 hpA
        omega
  exact ⟨hAB, hAC, hBC⟩

/-- **Cover `X` Prime-by-Prime Accounting for `4`-Full Gaps (`paper.tex` Section 6.4, Cases 1–5c):**
    For ANY `4`-full integers `1 ≤ X < Y ∈ P_4` with `g = gcd(X, Y)`, `d = Y - X`,
    exploiting the forced divisibility `ν = min(v_p(X), v_p(Y)) ≥ 4` whenever `ν ≥ 1`,
    EVERY prime `p` satisfies:
      `r_A * v_p(Y) - (1/12) * v_p(g) - localGainX(mA, mB, mC, p) ≤ K_d * v_p(Y - X) + extraX(p)`. -/
theorem coverX_4full_lambda_bound {R : Type} [RealLogField R]
    {cfg : CoverXConfig} (hcfg : cfg.Valid)
    {X Y p : Nat} (hX : IsKFull 4 X) (hY : IsKFull 4 Y) (hXY : X < Y) (hp : IsPrime p) :
    let g := Nat.gcd X Y
    let mA := padicVal (Y / g) p
    let mB := padicVal (X / g) p
    let mC := padicVal ((Y - X) / g) p
    RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal Y p) -
    RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g p) -
    RealLogField.ofQ (localGainX cfg mA mB mC p) ≤
    RealLogField.ofQ cfg.Kd_4full * ofNatR (padicVal (Y - X) p) +
    extraX cfg p := by
  intro g mA mB mC
  have hdom := localGainX_ge_good_sub_extra (R := R) hcfg mA mB mC p
  suffices hgood :
      RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal Y p) -
      RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g p) -
      RealLogField.ofQ (localGainX_good cfg mA mB mC) ≤
      RealLogField.ofQ cfg.Kd_4full * ofNatR (padicVal (Y - X) p) by
    have hstep := sub_le_sub' (RealLogField.le_refl
      (RealLogField.ofQ (R := R) cfg.rA * ofNatR (padicVal Y p) -
       RealLogField.ofQ (Q.frac 1 12) * ofNatR (padicVal g p))) hdom
    rw [sub_sub_eq_sub_add'] at hstep
    exact RealLogField.le_trans hstep (add_le_add_right' hgood _)
  rcases hcfg with ⟨hrho_posQ, _, hrA_posQ, _, hexc_eq, hexc_posQ, hLC_eq, _, _,
    _, _, _, _, _, _, _, _, _, _,
    hKg_B, hKg_1, hKg_2, hKg_3, hLC_KdQ, hKg_KdQ, _⟩
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ cfg.rho2 := le_of_lt' (ofQ_pos hrho_posQ)
  have hLC_nn : (0 : R) ≤ RealLogField.ofQ cfg.LC := by
    rw [hLC_eq, RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn
  have hLC_Kd : RealLogField.ofQ (R := R) cfg.LC ≤ RealLogField.ofQ cfg.Kd_4full :=
    RealLogField.ofQ_le_iff.mpr hLC_KdQ
  have hKg_Kd : RealLogField.ofQ (R := R) cfg.Kg_4full ≤ RealLogField.ofQ cfg.Kd_4full :=
    RealLogField.ofQ_le_iff.mpr hKg_KdQ
  have hKd_nn : (0 : R) ≤ RealLogField.ofQ cfg.Kd_4full := RealLogField.le_trans hLC_nn hLC_Kd
  have hexc_le_Kd : RealLogField.ofQ (R := R) cfg.exc ≤ RealLogField.ofQ cfg.Kd_4full := by
    have h1 : RealLogField.ofQ (R := R) cfg.exc ≤
        RealLogField.ofQ cfg.exc + RealLogField.ofQ (Q.frac 3 16 * cfg.rho2) := by
      have hnn : (0 : R) ≤ RealLogField.ofQ (Q.frac 3 16 * cfg.rho2) := by
        rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn
      have h := RealLogField.add_le_add_left hnn (RealLogField.ofQ (R := R) cfg.exc)
      rwa [add_zero'] at h
    exact RealLogField.le_trans (RealLogField.le_trans h1
      (by rw [← RealLogField.ofQ_add]; exact RealLogField.ofQ_le_iff.mpr hKg_B)) hKg_Kd
  have hexcR : RealLogField.ofQ (R := R) cfg.rA - RealLogField.ofQ (Q.frac 1 12) =
      RealLogField.ofQ cfg.exc := by rw [hexc_eq, ofQ_sub]
  let vX := padicVal X p
  let vY := padicVal Y p
  let ν := padicVal g p
  let δ := padicVal (Y - X) p
  have hX_pos : X > 0 := by have := hX.1; omega
  have hY_pos : Y > 0 := by have := hY.1; omega
  have hd_pos : Y - X > 0 := by omega
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left _ hX_pos
  have hg_X : g ∣ X := Nat.gcd_dvd_left X Y
  have hg_Y : g ∣ Y := Nat.gcd_dvd_right X Y
  have hg_d : g ∣ Y - X := Nat.dvd_sub hg_Y hg_X
  have hnu_eq : ν = min vX vY := padicVal_gcd hX_pos hY_pos hp
  have hnu_le_δ : ν ≤ δ := padicVal_le_of_dvd hg_pos hd_pos hp hg_d
  have hmA_eq : mA = vY - ν := padicVal_div hY_pos hg_Y hp
  have hmB_eq : mB = vX - ν := padicVal_div hX_pos hg_X hp
  have hmC_eq : mC = δ - ν := padicVal_div hd_pos hg_d hp
  have ⟨hAB, hAC, hBC⟩ := gap_triple_val_exclusive hX.1 hXY hp
  have hvX_full : vX = 0 ∨ vX ≥ 4 := hX.padicVal_eq_zero_or_ge hp
  have hvY_full : vY = 0 ∨ vY ≥ 4 := hY.padicVal_eq_zero_or_ge hp
  -- KEY ARITHMETIC ADVANTAGE OF `4`-FULLNESS: `ν = 0 ∨ ν ≥ 4`!
  have hν_4 : ν = 0 ∨ ν ≥ 4 := by omega
  have hKdδ_nn : (0 : R) ≤ RealLogField.ofQ cfg.Kd_4full * ofNatR δ :=
    RealLogField.mul_nonneg hKd_nn (ofNatR_nonneg δ)
  change RealLogField.ofQ (R := R) cfg.rA * ofNatR vY -
      RealLogField.ofQ (Q.frac 1 12) * ofNatR ν -
      RealLogField.ofQ (localGainX_good cfg mA mB mC) ≤
      RealLogField.ofQ cfg.Kd_4full * ofNatR δ
  unfold localGainX_good localGainX
  simp only [show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, ↓reduceIte]
  rcases hν_4 with hν0 | hν4
  · -- Cases 1, 2, 3, 4 (`ν = 0`):
    rw [hν0, ofNatR_zero, mul_zero', sub_zero']
    by_cases hmA_pos : mA ≥ 1
    · -- Case 4 (`ν = 0, mA ≥ 1`): `vY = mA ≥ 4`, so `localGainX_good = rA * mA`, `Λ_p = 0`!
      have hvY_eq : vY = mA := by omega
      have hmA4 : ¬ (mA < 4) := by omega
      simp only [hmA_pos, hmA4, ↓reduceIte, hvY_eq, RealLogField.ofQ_mul, ofQ_ofNat_eq, sub_self']
      exact hKdδ_nn
    · by_cases hmB_pos : mB ≥ 1
      · -- Case 3 (`ν = 0, mB ≥ 1`): `vY = 0` and `mB = vX ≥ 4`, so `localGainX_good = 0`, `Λ_p = 0`!
        have hvY0 : vY = 0 := by omega
        have hmB4 : mB ≥ 4 := by omega
        simp only [hmA_pos, hmB_pos, ↓reduceIte, hvY0, ofNatR_zero, mul_zero',
                   RealLogField.ofQ_neg, RealLogField.ofQ_mul,
                   max_zero_one_sub_div4_eq_zero hmB4, zero_mul', neg_zero', sub_zero']
        exact hKdδ_nn
      · by_cases hmC_pos : mC ≥ 1
        · -- Case 2 (`ν = 0, mC ≥ 1`): `vY = 0`, `δ = mC ≥ 1`, `-localGainX_good ≤ LC ≤ Kd * δ`!
          have hvY0 : vY = 0 := by omega
          have hδ_eq : δ = mC := by omega
          simp only [hmA_pos, hmB_pos, hmC_pos, ↓reduceIte, hvY0, ofNatR_zero, mul_zero',
                     RealLogField.ofQ_neg, RealLogField.ofQ_mul, RealLogField.sub_eq_add_neg,
                     RealLogField.zero_add, neg_neg']
          have h1 := mul_le_mul_of_nonneg_right' hrho_nn (max_zero_one_sub_div4_le (R := R) hmC_pos)
          have hLC_rw : RealLogField.ofQ (R := R) (Q.frac 3 4) * RealLogField.ofQ cfg.rho2 =
              RealLogField.ofQ cfg.LC := by rw [hLC_eq, RealLogField.ofQ_mul]
          rw [hLC_rw] at h1
          rw [hδ_eq]
          exact RealLogField.le_trans (RealLogField.le_trans h1 hLC_Kd)
            (mul_nat_le_of_le_one hKd_nn hmC_pos)
        · -- Case 1 (`ν = mA = mB = mC = 0`): `Λ_p = 0`!
          have hvY0 : vY = 0 := by omega
          simp only [hmA_pos, hmB_pos, hmC_pos, ↓reduceIte, hvY0, ofNatR_zero, mul_zero',
                     RealLogField.ofQ_zero, sub_zero']
          exact hKdδ_nn
  · -- Case 5 (`ν ≥ 4`, so `p ∣ g ∣ d`):
    by_cases hmA_pos : mA ≥ 1
    · -- Subcase 5c (`mA ≥ 1`, `vY = ν + mA`):
      simp only [hmA_pos, ↓reduceIte]
      have hvY_eq : vY = ν + mA := by omega
      rw [hvY_eq, ofNatR_add, RealLogField.left_distrib]
      have hrew :
          RealLogField.ofQ (R := R) cfg.rA * ofNatR ν + RealLogField.ofQ cfg.rA * ofNatR mA -
          RealLogField.ofQ (Q.frac 1 12) * ofNatR ν =
          RealLogField.ofQ cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rA * ofNatR mA := by
        rw [← hexcR, sub_mul', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]; ac_rfl
      rw [hrew]
      by_cases hm4 : mA < 4
      · simp only [hm4, ↓reduceIte]
        have hcase : mA = 1 ∨ mA = 2 ∨ mA = 3 := by omega
        have hstep_Kg :
            RealLogField.ofQ (R := R) cfg.exc * ofNatR ν +
            (RealLogField.ofQ cfg.rA * ofNatR mA - RealLogField.ofQ (gA_small cfg.rho2 mA)) ≤
            RealLogField.ofQ cfg.Kg_4full * ofNatR ν := by
          have hdiv4' : ∀ num : Q, (0 : R) ≤ RealLogField.ofQ num →
              RealLogField.ofQ (R := R) cfg.exc + RealLogField.ofQ (num / 4) ≤
              RealLogField.ofQ cfg.Kg_4full →
              RealLogField.ofQ (R := R) cfg.exc * ofNatR ν + RealLogField.ofQ num ≤
              RealLogField.ofQ cfg.Kg_4full * ofNatR ν := by
            intro num hnn hKg_bound
            have h4pos : (0 : R) < ofNatR 4 := ofNatR_pos (by decide : 4 > 0)
            have hq_nn : (0 : R) ≤ RealLogField.ofQ (num / 4) := by
              rw [ofQ_div (R := R) num 4 (by decide), RealLogField.div_eq_mul_inv]
              exact RealLogField.mul_nonneg hnn (le_of_lt' (inv_pos' h4pos))
            have h4eq : RealLogField.ofQ (R := R) (num / 4) * ofNatR 4 = RealLogField.ofQ num := by
              rw [ofQ_div (R := R) num 4 (by decide)]
              exact div_mul_cancel' (ne_of_gt h4pos)
            have hnum_le : RealLogField.ofQ (R := R) num ≤ RealLogField.ofQ (num / 4) * ofNatR ν := by
              rw [← h4eq]; exact mul_le_mul_of_nonneg_left' hq_nn (ofNatR_le hν4)
            have h1 := add_le_add' (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.exc * ofNatR ν)) hnum_le
            rw [← right_distrib'] at h1
            exact RealLogField.le_trans h1 (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hKg_bound)
          have hrA_nn : (0 : R) ≤ RealLogField.ofQ cfg.rA := le_of_lt' (ofQ_pos hrA_posQ)
          rcases hcase with hm1 | hm2 | hm3
          · rw [hm1]
            have hnn : (0 : R) ≤ RealLogField.ofQ (cfg.rA - gA_small cfg.rho2 1) := by
              rw [ofQ_sub, gA_small, RealLogField.ofQ_neg, RealLogField.sub_eq_add_neg, neg_neg',
                  RealLogField.ofQ_mul]
              exact add_le_add' hrA_nn
                (RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 3)) hrho_nn)
                |> fun h => by rwa [add_zero'] at h
            have hbound : RealLogField.ofQ (R := R) cfg.exc +
                RealLogField.ofQ ((cfg.rA - gA_small cfg.rho2 1) / 4) ≤ RealLogField.ofQ cfg.Kg_4full := by
              rw [← RealLogField.ofQ_add]; exact RealLogField.ofQ_le_iff.mpr hKg_1
            have hres := hdiv4' _ hnn hbound
            rwa [ofQ_sub, ← mul_one' (RealLogField.ofQ (R := R) cfg.rA), ← ofNatR_one] at hres
          · rw [hm2]
            have hnn : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 2 * cfg.rA - gA_small cfg.rho2 2) := by
              rw [ofQ_sub, RealLogField.ofQ_mul, gA_small, RealLogField.ofQ_neg,
                  RealLogField.sub_eq_add_neg, neg_neg', RealLogField.ofQ_mul]
              exact add_le_add'
                (RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.ofInt 2)) hrA_nn)
                (RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 6)) hrho_nn)
                |> fun h => by rwa [add_zero'] at h
            have hbound : RealLogField.ofQ (R := R) cfg.exc +
                RealLogField.ofQ ((Q.ofInt 2 * cfg.rA - gA_small cfg.rho2 2) / 4) ≤ RealLogField.ofQ cfg.Kg_4full := by
              rw [← RealLogField.ofQ_add]; exact RealLogField.ofQ_le_iff.mpr hKg_2
            have hres := hdiv4' _ hnn hbound
            rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.mul_comm (RealLogField.ofQ (Q.ofInt 2))] at hres
            exact hres
          · rw [hm3]
            have hnn : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 3 * cfg.rA - gA_small cfg.rho2 3) := by
              simp only [gA_small]
              rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_zero, sub_zero']
              exact RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.ofInt 3)) hrA_nn
            have hbound : RealLogField.ofQ (R := R) cfg.exc +
                RealLogField.ofQ ((Q.ofInt 3 * cfg.rA - gA_small cfg.rho2 3) / 4) ≤ RealLogField.ofQ cfg.Kg_4full := by
              rw [← RealLogField.ofQ_add]; exact RealLogField.ofQ_le_iff.mpr hKg_3
            have hres := hdiv4' _ hnn hbound
            rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.mul_comm (RealLogField.ofQ (Q.ofInt 3))] at hres
            exact hres
        have hrew2 :
            RealLogField.ofQ (R := R) cfg.exc * ofNatR ν + RealLogField.ofQ cfg.rA * ofNatR mA -
            RealLogField.ofQ (gA_small cfg.rho2 mA) =
            RealLogField.ofQ cfg.exc * ofNatR ν +
            (RealLogField.ofQ cfg.rA * ofNatR mA - RealLogField.ofQ (gA_small cfg.rho2 mA)) := by
          rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.add_assoc]
        rw [hrew2]
        exact RealLogField.le_trans hstep_Kg
          (RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hKg_Kd)
            (mul_le_mul_of_nonneg_left' hKd_nn (ofNatR_le hnu_le_δ)))
      · -- `mA ≥ 4`: `rA*mA - rA*mA = 0`, leaving `exc * ν ≤ Kd * δ`!
        simp only [hm4, ↓reduceIte]
        rw [RealLogField.ofQ_mul, ofQ_ofNat_eq, add_neg_cancel_right']
        exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kd)
          (mul_le_mul_of_nonneg_left' hKd_nn (ofNatR_le hnu_le_δ))
    · -- `mA = 0`, so `vY = ν` (Subcases 5a & 5b!)
      have hvY_eq : vY = ν := by omega
      rw [hvY_eq, ← sub_mul', hexcR]
      by_cases hmB_pos : mB ≥ 1
      · -- Subcase 5b (`mB ≥ 1`, `ν ≥ 4`): `-localGainX_good ≤ (3/4)*ρ2 ≤ (3/16)*ρ2*ν`!
        simp only [hmA_pos, hmB_pos, ↓reduceIte, RealLogField.ofQ_neg, RealLogField.ofQ_mul,
                   RealLogField.sub_eq_add_neg, neg_neg']
        have h1 := mul_le_mul_of_nonneg_right' hrho_nn (max_zero_one_sub_div4_le (R := R) hmB_pos)
        have h4 : RealLogField.ofQ (R := R) (Q.frac 3 4) * RealLogField.ofQ cfg.rho2 =
            RealLogField.ofQ (Q.frac 3 16 * cfg.rho2) * ofNatR 4 := by
          rw [RealLogField.ofQ_mul]
          have hq : Q.frac 3 16 * Q.ofNat 4 = Q.frac 3 4 := by decide
          calc RealLogField.ofQ (R := R) (Q.frac 3 4) * RealLogField.ofQ cfg.rho2
              = RealLogField.ofQ (Q.frac 3 16 * Q.ofNat 4) * RealLogField.ofQ cfg.rho2 := by rw [hq]
            _ = RealLogField.ofQ (Q.frac 3 16) * RealLogField.ofQ cfg.rho2 * ofNatR 4 := by
                rw [RealLogField.ofQ_mul, ofQ_ofNat_eq]; ac_rfl
        have h316_nn : (0 : R) ≤ RealLogField.ofQ (Q.frac 3 16 * cfg.rho2) := by
          rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrho_nn
        have hloss : RealLogField.ofQ (R := R) (Q.max 0 (1 - Q.ofNat mB / Q.ofNat 4)) *
            RealLogField.ofQ cfg.rho2 ≤ RealLogField.ofQ (Q.frac 3 16 * cfg.rho2) * ofNatR ν :=
          RealLogField.le_trans h1 (by rw [h4]; exact mul_le_mul_of_nonneg_left' h316_nn (ofNatR_le hν4))
        have htot := add_le_add' (RealLogField.le_refl (RealLogField.ofQ (R := R) cfg.exc * ofNatR ν)) hloss
        rw [← right_distrib', ← RealLogField.ofQ_add] at htot
        exact RealLogField.le_trans htot
          (RealLogField.le_trans
            (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν)
              (RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr hKg_B) hKg_Kd))
            (mul_le_mul_of_nonneg_left' hKd_nn (ofNatR_le hnu_le_δ)))
      · -- Subcase 5a (`mA = mB = 0`, `mC ≥ 0`): `exc * ν + LC * mC ≤ Kd * (ν + mC) = Kd * δ`!
        by_cases hmC_pos : mC ≥ 1
        · simp only [hmA_pos, hmB_pos, hmC_pos, ↓reduceIte, RealLogField.ofQ_neg, RealLogField.ofQ_mul,
                     RealLogField.sub_eq_add_neg, neg_neg']
          have hloss_C : RealLogField.ofQ (R := R) (Q.max 0 (1 - Q.ofNat mC / Q.ofNat 4)) *
              RealLogField.ofQ cfg.rho2 ≤ RealLogField.ofQ cfg.Kd_4full * ofNatR mC := by
            have h1 := mul_le_mul_of_nonneg_right' hrho_nn (max_zero_one_sub_div4_le (R := R) hmC_pos)
            have hLC_rw : RealLogField.ofQ (R := R) (Q.frac 3 4) * RealLogField.ofQ cfg.rho2 =
                RealLogField.ofQ cfg.LC := by rw [hLC_eq, RealLogField.ofQ_mul]
            rw [hLC_rw] at h1
            exact RealLogField.le_trans (RealLogField.le_trans h1 hLC_Kd) (mul_nat_le_of_le_one hKd_nn hmC_pos)
          have hν_Kd := mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kd
          have htot := add_le_add' hν_Kd hloss_C
          rwa [← RealLogField.left_distrib, ← ofNatR_add, show ν + mC = δ by omega] at htot
        · simp only [hmA_pos, hmB_pos, hmC_pos, ↓reduceIte, RealLogField.ofQ_zero, sub_zero']
          exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofNatR_nonneg ν) hexc_le_Kd)
            (mul_le_mul_of_nonneg_left' hKd_nn (ofNatR_le hnu_le_δ))

end DiophantineCombATG
