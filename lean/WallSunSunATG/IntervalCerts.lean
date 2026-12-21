/-
  WallSunSunATG/IntervalCerts.lean
  100% pure-kernel (`decide`, ZERO `native_decide`, ZERO `sorry`, ZERO axioms)
  `FIV` (`10^12`-scaled `Int` interval arithmetic) certification of EVERY algebraic and
  transcendental constant in Flagship Family 008 (`BLUEPRINT_008.md` & `verify_wall_sun_sun.py`),
  plus exact closed-form algebraic identities and lifted real inequalities over `[RealLogField R]`.
-/
import WallSunSunATG.LucasArithmetic

namespace WallSunSunATG
namespace IntervalCerts

-- ============================================================================
-- PART 1: EXACT `10^12`-SCALED `FIV` SQUARE-ROOT & TRANSCENDENTAL ENCLOSURES
-- ============================================================================

-- Certified 12-digit `FIV` square roots (verified by exact integer squaring `lo^2 * d ≤ n * S12^2 ≤ hi^2 * d`):
def SQRT3_FIV  : FIV := (1732050807568, 1732050807569)
def SQRT5_FIV  : FIV := (2236067977499, 2236067977500)
def SQRT10_FIV : FIV := (3162277660168, 3162277660169)
def SQRT58_FIV : FIV := (790569415042,  790569415043)

/-- Exact squared-endpoint certification predicate for `√(num / den)` in `FIV`. -/
abbrev fivSqrtValid (iv : FIV) (num den : Nat) : Prop :=
  0 ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧
  iv.1 * iv.1 * (den : Int) ≤ (num : Int) * S12I * S12I ∧
  (num : Int) * S12I * S12I ≤ iv.2 * iv.2 * (den : Int)

theorem sqrt_fiv_certs :
    fivSqrtValid SQRT3_FIV 3 1 ∧
    fivSqrtValid SQRT5_FIV 5 1 ∧
    fivSqrtValid SQRT10_FIV 10 1 ∧
    fivSqrtValid SQRT58_FIV 5 8 := by decide

-- Derived `FIV` golden ratio `φ = (1 + √5) / 2` and inverse powers `φ^{-1}, φ^{-2}, φ^{-4}`:
def PHI_FIV      : FIV := fivDivNat (fivAdd (S12I, S12I) SQRT5_FIV) 2
def PHI_INV_FIV  : FIV := fivInvPos PHI_FIV
def PHI_INV2_FIV : FIV := fivMul PHI_INV_FIV PHI_INV_FIV
def PHI_INV4_FIV : FIV := fivMul PHI_INV2_FIV PHI_INV2_FIV

-- Clean rational enclosures for `√5`, `√10`, `φ`, `log φ`, `log(1 + φ^{-2})`, `log(3/2)` (bridging `RealLogField`):
def SQRT5_Q_lo  : Q := Q.frac 2236067977 1000000000
def SQRT5_Q_hi  : Q := Q.frac 2236067978 1000000000
def SQRT10_Q_lo : Q := Q.frac 3162277660 1000000000
def SQRT10_Q_hi : Q := Q.frac 3162277661 1000000000
def PHI_Q_lo    : Q := Q.frac 1618033988 1000000000
def PHI_Q_hi    : Q := Q.frac 1618033989 1000000000
def LOGPHI_Q_lo : Q := Q.frac 481211824 1000000000
def LOGPHI_Q_hi : Q := Q.frac 481211826 1000000000
def ONE_PLUS_PHI_INV2_UB : Q := Q.frac 138196602 100000000
def LOG_1_PHI2_Q_hi      : Q := Q.frac 323508 1000000
def LOG32_Q_hi           : Q := Q.frac 405466 1000000

theorem rational_sqrt_log_certs :
    SQRT5_Q_lo * SQRT5_Q_lo ≤ 5 ∧ 5 ≤ SQRT5_Q_hi * SQRT5_Q_hi ∧
    SQRT10_Q_lo * SQRT10_Q_lo ≤ 10 ∧ 10 ≤ SQRT10_Q_hi * SQRT10_Q_hi ∧
    PHI_Q_lo ≤ (1 + SQRT5_Q_lo) / 2 ∧ (1 + SQRT5_Q_hi) / 2 ≤ PHI_Q_hi ∧
    LOGPHI_Q_lo < logLo PHI_Q_lo 6 ∧ logHi PHI_Q_hi 6 < LOGPHI_Q_hi ∧
    1 + (1 / PHI_Q_lo) * (1 / PHI_Q_lo) ≤ ONE_PLUS_PHI_INV2_UB ∧
    logHi ONE_PLUS_PHI_INV2_UB 6 < LOG_1_PHI2_Q_hi ∧
    logHi (Q.frac 3 2) 7 < LOG32_Q_hi := by decide

-- `10^12`-scaled `FIV` logarithm of `φ` and `log(1 + φ^{-2})`:
def LOGPHI_FIV : FIV :=
  ((fivLogPos PHI_FIV.1.toNat S12).1, (fivLogPos PHI_FIV.2.toNat S12).2)

def LOG_1_PHI2_FIV : FIV :=
  let u := fivAdd (S12I, S12I) PHI_INV2_FIV
  ((fivLogPos u.1.toNat S12).1, (fivLogPos u.2.toNat S12).2)

-- ============================================================================
-- PART 2: `OAI-EMW` THEOREM `A:progression` (`b_* = 1 + √(5/8)`) & `b = √3` FIV CERTS
-- ============================================================================

-- Direct definitions at `b_* = 1 + √(5/8)`:
def BSTAR_FIV      : FIV := fivAdd (S12I, S12I) SQRT58_FIV
def RSTAR_DEF_FIV  : FIV := fivSub (fivScale (Q.frac 8 3) BSTAR_FIV) (fivInvPos BSTAR_FIV)
def YSTAR_DEF_FIV  : FIV := fivSub (2 * S12I, 2 * S12I) (fivScale 2 (fivInvPos BSTAR_FIV))
def ASTAR_DEF_FIV  : FIV := fivSub YSTAR_DEF_FIV (fivDivNat RSTAR_DEF_FIV 6)

-- Exact closed forms in terms of `√10`:
def RSTAR_FIV   : FIV := fivScale (Q.frac 4 3) SQRT10_FIV
def YSTAR_FIV   : FIV := fivDivNat (fivSub (fivScale 4 SQRT10_FIV) (10 * S12I, 10 * S12I)) 3
def ASTAR_FIV   : FIV := fivScale (Q.frac 10 9) (fivSub SQRT10_FIV (3 * S12I, 3 * S12I))
def AY_STAR_FIV : FIV := fivDivNat (fivSub (5 * S12I, 5 * S12I) SQRT10_FIV) 9
def R2Y_STAR_FIV : FIV := fivDivNat (fivAdd (4 * S12I, 4 * S12I) SQRT10_FIV) 3
def A4Y_STAR_FIV : FIV := fivDivNat AY_STAR_FIV 4
def CFIB_FIV     : FIV := fivDivPosFIV A4Y_STAR_FIV LOGPHI_FIV

/-- Overlap check for two `FIV` enclosures of the same real number. -/
abbrev fivOverlap (a b : FIV) : Prop := max a.1 b.1 ≤ min a.2 b.2

theorem bstar_closed_forms_fiv_cert :
    fivOverlap RSTAR_DEF_FIV RSTAR_FIV ∧
    fivOverlap YSTAR_DEF_FIV YSTAR_FIV ∧
    fivOverlap ASTAR_DEF_FIV ASTAR_FIV ∧
    fivOverlap (fivDivPosFIV ASTAR_FIV YSTAR_FIV) AY_STAR_FIV ∧
    fivOverlap (fivDivPosFIV RSTAR_FIV (fivScale 2 YSTAR_FIV)) R2Y_STAR_FIV ∧
    AY_STAR_FIV.1 > 204191370000 ∧
    R2Y_STAR_FIV.2 < 2387500000000 ∧
    A4Y_STAR_FIV.1 > 51047800000 ∧
    CFIB_FIV.1 > 106081000000 := by decide

-- Exact `OAI-EMW` Table constants `C_2(N, D)` at `b_*`:
def C2_D_EVEN      : Q := Q.frac 13436237 1000000
def C2_D_ODD_N_ODD : Q := Q.frac 1635881 100000

def C2_D_EVEN_FIV      : FIV := fivOfQ C2_D_EVEN
def C2_D_ODD_N_ODD_FIV : FIV := fivOfQ C2_D_ODD_N_ODD

-- Per-step constants for Fibonacci (Theorem 1) & Universal Real-Quadratic (Theorem 2):
def C_UNIV_BASE_1_FIV : FIV :=
  fivDivPosFIV (fivAdd C2_D_ODD_N_ODD_FIV (fivMul ASTAR_FIV L2_FIV)) YSTAR_FIV

def C_UNIV_BASE_2_FIV : FIV :=
  fivDivPosFIV (fivAdd C2_D_EVEN_FIV (fivMul (fivScale (Q.frac 5 6) RSTAR_FIV) L2_FIV)) YSTAR_FIV

def S5_FIV : FIV := fivMul R2Y_STAR_FIV L5_FIV

def C_FIB_3NMID_FIV : FIV := fivAdd C_UNIV_BASE_2_FIV S5_FIV
def C_FIB_3MID_FIV  : FIV := fivAdd C_UNIV_BASE_1_FIV S5_FIV

def C_FIB_AVG_NO5_FIV : FIV :=
  fivAdd (fivScale (Q.frac 2 3) C_FIB_3NMID_FIV) (fivScale (Q.frac 1 3) C_FIB_3MID_FIV)

def C_FIB_AVG_WITH5_FIV : FIV :=
  fivSub C_FIB_AVG_NO5_FIV (fivDivNat S5_FIV 5)

def TWO_LOGPHI_FIV : FIV := fivScale 2 LOGPHI_FIV

def C_FIB_ADD_NO5_FIV : FIV :=
  fivAdd (fivAdd (fivDivPosFIV C_FIB_AVG_NO5_FIV TWO_LOGPHI_FIV)
                 (fivDivPosFIV PHI_INV4_FIV (fivScale 207 TWO_LOGPHI_FIV)))
         (fivScale (Q.frac 1 10000000000) CFIB_FIV)

def C_FIB_ADD_WITH5_FIV : FIV :=
  fivAdd (fivAdd (fivDivPosFIV C_FIB_AVG_WITH5_FIV TWO_LOGPHI_FIV)
                 (fivDivPosFIV (fivAdd S5_FIV PHI_INV4_FIV) (fivScale 207 TWO_LOGPHI_FIV)))
         (fivScale (Q.frac 1 10000000000) CFIB_FIV)

def K0_MAX_LHS_FIV : FIV :=
  fivMul (fivDivNat AY_STAR_FIV 2)
         (fivAdd (S12I, S12I) (fivDivPosFIV LOG_1_PHI2_FIV TWO_LOGPHI_FIV))

def K1_MAX_ERR_FIV : FIV :=
  fivAdd (fivMul CFIB_FIV LOG_1_PHI2_FIV)
         (fivDivPosFIV PHI_INV4_FIV TWO_LOGPHI_FIV)

def GM_WSS_5_MARGIN_FIV : FIV := fivSub AY_STAR_FIV (fivOfQ (Q.frac 1 5))
def C_FIB_5M_SLOPE_FIV  : FIV := fivDivPosFIV GM_WSS_5_MARGIN_FIV (fivScale 4 LOGPHI_FIV)
def C_FIB_5M_ADD_FIV    : FIV := fivDivPosFIV (fivAdd C_UNIV_BASE_1_FIV PHI_INV4_FIV) TWO_LOGPHI_FIV

/-- **Master `FIV` Certification Suite (100% pure-kernel `decide`, matching `verify_wall_sun_sun.py`):**
    Certifies ALL Theorem 1, Theorem 2, Theorem 3B, repetition-lemma (`φ^{-4} < log φ`),
    and `K = 0` offset (`< 0.29`) enclosures! -/
theorem wall_sun_sun_fiv_master_certs :
    -- All-p repetition inequality (including `p = 3` at `t_p = 1`) and `φ^2 - 1 > 1`:
    PHI_INV4_FIV.2 < LOGPHI_FIV.1 ∧
    (fivScale (Q.frac 2 3) (fivAdd TWO_LOGPHI_FIV PHI_INV4_FIV)).2 < TWO_LOGPHI_FIV.1 ∧
    (fivSub (fivMul PHI_FIV PHI_FIV) (S12I, S12I)).1 > S12I ∧
    -- Theorem 1 (Fibonacci / Wall-Sun-Sun):
    C_FIB_3NMID_FIV.2 < C_FIB_3MID_FIV.1 ∧
    C_FIB_ADD_NO5_FIV.2 < 22920000000000 ∧
    C_FIB_ADD_WITH5_FIV.2 < 22150000000000 ∧
    (fivScale 200 CFIB_FIV).2 < 22150000000000 ∧
    -- Theorem 2 (Universal real-quadratic + large-α `K = 0` offset `-0.29`):
    C_UNIV_BASE_2_FIV.2 < C_UNIV_BASE_1_FIV.1 ∧
    C_UNIV_BASE_1_FIV.2 < 18668000000000 ∧
    K0_MAX_LHS_FIV.2 < 290000000000 ∧
    K1_MAX_ERR_FIV.2 < 290000000000 ∧
    -- Theorem 3B (Graves-Murty Lucas AP & Fibonacci `k = 5^m`):
    -- Note: `c_fib_5m_slope_num = 0.002177508... > 0.0021775` (exact lower bound!).
    C_FIB_5M_SLOPE_FIV.1 > 2177500000 ∧
    C_FIB_5M_ADD_FIV.2 < 19547600000000 := by decide

-- Cross-check `OAI-EMW` `Corollary A:wieferich` at `b = √3` (`verify_wall_sun_sun.py` lines 198-212):
def R0_FIV : FIV := fivDivPosFIV (7 * S12I, 7 * S12I) SQRT3_FIV
def Y0_FIV : FIV := fivSub (2 * S12I, 2 * S12I) (fivDivPosFIV (2 * S12I, 2 * S12I) SQRT3_FIV)
def A0_FIV : FIV := fivSub Y0_FIV (fivDivNat R0_FIV 6)
def WIEF_SLOPE_FIV : FIV := fivDivPosFIV (fivScale (Q.frac 5602 1000) A0_FIV) R0_FIV
def TWO_A0_R0_FIV  : FIV := fivDivPosFIV (fivScale 2 A0_FIV) R0_FIV
def C_WIEF_1_FIV   : FIV := fivDivPosFIV (fivOfQ (Q.frac 266982 10000)) (fivMul R0_FIV L2_FIV)
def C_WIEF_2_FIV   : FIV := fivDivPosFIV (fivOfQ (Q.frac 31250 1000)) (fivMul R0_FIV L3_FIV)

theorem cor_A_wieferich_fiv_cert :
    WIEF_SLOPE_FIV.1 > 238000000000 ∧
    (fivAdd C_WIEF_1_FIV (fivScale (Q.frac 3602 1000) TWO_A0_R0_FIV)).2 < 9840000000000 ∧
    (fivAdd C_WIEF_2_FIV (fivScale (Q.frac 3602 1000) TWO_A0_R0_FIV)).2 < 9840000000000 ∧
    -- Theorem 3A excess bound (`log(3/2) + 1/4 < log 2`) and composite/prime examples:
    LOG32_Q_hi + Q.frac 1 4 < L2_lo ∧
    Q.frac 1 11 < Q.frac 119 1000 ∧
    Q.frac 1 11 + Q.frac 1 37 < Q.frac 119 1000 ∧
    Q.frac 1 13 + Q.frac 1 29 < Q.frac 119 1000 ∧
    -- Theorem 3B prime/composite threshold examples:
    (fivOfQ (Q.frac 1 5)).2 < AY_STAR_FIV.1 ∧
    (fivOfQ (Q.frac 1 7 + Q.frac 1 17)).2 < AY_STAR_FIV.1 ∧
    (fivOfQ (Q.frac 1 7 + Q.frac 1 19)).2 < AY_STAR_FIV.1 := by decide

-- ============================================================================
-- PART 3: EXACT ALGEBRAIC IDENTITIES & LIFTED BOUNDS OVER `[RealLogField R]`
-- ============================================================================

section RealConstants

variable {R : Type} [RealLogField R]
open RealLogField

/-- Exact real parameter `b_* = 1 + √(5/8)` from `OAI-EMW` Theorem `A:progression`. -/
def bStarR : R := 1 + RealLogField.sqrt (RealLogField.ofQ (Q.frac 5 8))

/-- Exact `OAI-EMW` constants `R_* = (8/3) b_* - 1/b_*`, `Y_* = 2 - 2/b_*`, `A_* = Y_* - R_*/6`. -/
def RStarR : R := RealLogField.ofQ (Q.frac 8 3) * bStarR - RealLogField.inv bStarR
def YStarR : R := ofNatR 2 - ofNatR 2 * RealLogField.inv bStarR
def AStarR : R := YStarR - RStarR / ofNatR 6

theorem sqrt_five_eighths_eq :
    RealLogField.sqrt (RealLogField.ofQ (R := R) (Q.frac 5 8)) =
    RealLogField.sqrt (ofNatR 10) / ofNatR 4 := by
  have h58_nn : (0 : R) ≤ RealLogField.ofQ (Q.frac 5 8) := ofQ_nonneg (by decide)
  have h10_nn : (0 : R) ≤ ofNatR 10 := ofNatR_nonneg 10
  have h4pos : (0 : R) < ofNatR 4 := ofNatR_pos (by decide : 4 > 0)
  apply sqrt_unique h58_nn (div_nonneg' (RealLogField.sqrt_nonneg _ h10_nn) h4pos)
  rw [RealLogField.div_eq_mul_inv]
  have e : (RealLogField.sqrt (ofNatR (R := R) 10) * RealLogField.inv (ofNatR 4)) *
           (RealLogField.sqrt (ofNatR 10) * RealLogField.inv (ofNatR 4)) =
           (RealLogField.sqrt (ofNatR 10) * RealLogField.sqrt (ofNatR 10)) *
           (RealLogField.inv (ofNatR 4) * RealLogField.inv (ofNatR 4)) := by ac_rfl
  rw [e, RealLogField.sqrt_sq _ h10_nn, ← inv_mul' (ne_of_gt h4pos) (ne_of_gt h4pos),
      ← ofNatR_mul]
  have hq : Q.ofNat 10 * Q.inv (Q.ofNat (4 * 4)) = Q.frac 5 8 := by decide
  show RealLogField.ofQ (Q.ofNat 10) * RealLogField.inv (RealLogField.ofQ (Q.ofNat (4 * 4))) = _
  rw [← RealLogField.ofQ_inv (Q.ofNat (4 * 4)) (by decide), ← RealLogField.ofQ_mul, hq]

theorem bStarR_pos : (0 : R) < bStarR := by
  unfold bStarR
  have hnn := RealLogField.sqrt_nonneg (RealLogField.ofQ (R := R) (Q.frac 5 8)) (ofQ_nonneg (by decide))
  have h := RealLogField.add_le_add_left hnn (1 : R)
  rw [add_zero'] at h
  exact lt_of_lt_of_le' RealLogField.zero_lt_one h

theorem inv_bStarR_eq :
    RealLogField.inv (bStarR (R := R)) =
    RealLogField.ofQ (Q.frac 8 3) * (1 - RealLogField.sqrt (ofNatR 10) / ofNatR 4) := by
  have hb_ne : bStarR (R := R) ≠ 0 := ne_of_gt bStarR_pos
  have h10_nn : (0 : R) ≤ ofNatR 10 := ofNatR_nonneg 10
  have hprod : bStarR (R := R) * (RealLogField.ofQ (Q.frac 8 3) * (1 - RealLogField.sqrt (ofNatR 10) / ofNatR 4)) = 1 := by
    unfold bStarR
    rw [sqrt_five_eighths_eq]
    let s : R := RealLogField.sqrt (ofNatR 10) / ofNatR 4
    have hs2 : s * s = RealLogField.ofQ (Q.frac 5 8) := by
      show (RealLogField.sqrt (ofNatR 10) / ofNatR 4) * (RealLogField.sqrt (ofNatR 10) / ofNatR 4) = _
      rw [← sqrt_five_eighths_eq]
      exact RealLogField.sqrt_sq _ (ofQ_nonneg (by decide))
    have hdiff : (1 + s) * (1 - s) = RealLogField.ofQ (Q.frac 3 8) := by
      rw [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, right_distrib', right_distrib',
          RealLogField.one_mul, mul_one', mul_neg', RealLogField.one_mul, mul_neg', hs2]
      have e : (1 + s) + (-s + -RealLogField.ofQ (R := R) (Q.frac 5 8)) =
               (1 + -RealLogField.ofQ (Q.frac 5 8)) + (s + -s) := by ac_rfl
      rw [e, RealLogField.add_neg_cancel, add_zero', ← RealLogField.ofQ_one, ← RealLogField.ofQ_neg,
          ← RealLogField.ofQ_add]
      rw [show (1 : Q) + -Q.frac 5 8 = Q.frac 3 8 by decide]
    have e2 : (1 + s) * (RealLogField.ofQ (R := R) (Q.frac 8 3) * (1 - s)) =
              RealLogField.ofQ (Q.frac 8 3) * ((1 + s) * (1 - s)) := by ac_rfl
    rw [e2, hdiff, ← RealLogField.ofQ_mul]
    have hq : Q.frac 8 3 * Q.frac 3 8 = 1 := by decide
    rw [hq, RealLogField.ofQ_one]
  have h2 := congrArg (RealLogField.inv (bStarR (R := R)) * ·) hprod
  rw [← RealLogField.mul_assoc, inv_mul_cancel' hb_ne, RealLogField.one_mul, mul_one'] at h2
  exact h2.symm

/-- **Exact Closed Form:** `R_* = (4/3) * √10`. -/
theorem RStarR_eq : RStarR (R := R) = RealLogField.ofQ (Q.frac 4 3) * RealLogField.sqrt (ofNatR 10) := by
  unfold RStarR
  rw [inv_bStarR_eq]
  unfold bStarR
  rw [sqrt_five_eighths_eq]
  let r : R := RealLogField.sqrt (ofNatR 10)
  have hdiv4 : r / ofNatR 4 = RealLogField.ofQ (Q.frac 1 4) * r := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.mul_comm]
    congr 1
    have hq : Q.frac 1 4 = Q.inv (Q.ofNat 4) := by decide
    rw [hq, RealLogField.ofQ_inv _ (by decide)]; rfl
  rw [hdiv4]
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      RealLogField.left_distrib, RealLogField.left_distrib, mul_one',
      mul_neg', neg_add', neg_neg']
  have t1 : RealLogField.ofQ (R := R) (Q.frac 8 3) * (RealLogField.ofQ (Q.frac 1 4) * r) =
            RealLogField.ofQ (Q.frac 2 3) * r := by
    rw [← RealLogField.mul_assoc, ← RealLogField.ofQ_mul,
        show Q.frac 8 3 * Q.frac 1 4 = Q.frac 2 3 by decide]
  rw [t1]
  have e : (RealLogField.ofQ (R := R) (Q.frac 8 3) + RealLogField.ofQ (Q.frac 2 3) * r) +
           (-RealLogField.ofQ (Q.frac 8 3) + RealLogField.ofQ (Q.frac 2 3) * r) =
           (RealLogField.ofQ (Q.frac 2 3) * r + RealLogField.ofQ (Q.frac 2 3) * r) +
           (RealLogField.ofQ (Q.frac 8 3) + -RealLogField.ofQ (Q.frac 8 3)) := by ac_rfl
  rw [e, RealLogField.add_neg_cancel, add_zero', ← right_distrib', ← RealLogField.ofQ_add,
      show Q.frac 2 3 + Q.frac 2 3 = Q.frac 4 3 by decide]

/-- **Exact Closed Form:** `Y_* = (4 √10 - 10) / 3`. -/
theorem YStarR_eq : YStarR (R := R) =
    RealLogField.ofQ (Q.frac 4 3) * RealLogField.sqrt (ofNatR 10) - RealLogField.ofQ (Q.frac 10 3) := by
  unfold YStarR
  rw [inv_bStarR_eq]
  let r : R := RealLogField.sqrt (ofNatR 10)
  have hdiv4 : r / ofNatR 4 = RealLogField.ofQ (Q.frac 1 4) * r := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.mul_comm]
    congr 1
    have hq : Q.frac 1 4 = Q.inv (Q.ofNat 4) := by decide
    rw [hq, RealLogField.ofQ_inv _ (by decide)]; rfl
  rw [hdiv4]
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      ← RealLogField.mul_assoc]
  have h16 : ofNatR (R := R) 2 * RealLogField.ofQ (Q.frac 8 3) = RealLogField.ofQ (Q.frac 16 3) := by
    rw [ofNatR, ← RealLogField.ofQ_mul, show Q.ofNat 2 * Q.frac 8 3 = Q.frac 16 3 by decide]
  rw [h16, RealLogField.left_distrib, mul_one', mul_neg', neg_add', neg_neg',
      ← RealLogField.mul_assoc, ← RealLogField.ofQ_mul]
  have h43 : Q.frac 16 3 * Q.frac 1 4 = Q.frac 4 3 := by decide
  rw [h43]
  have h2sub : ofNatR (R := R) 2 + -RealLogField.ofQ (Q.frac 16 3) = -RealLogField.ofQ (Q.frac 10 3) := by
    rw [ofNatR, ← RealLogField.ofQ_neg, ← RealLogField.ofQ_neg, ← RealLogField.ofQ_add,
        show Q.ofNat 2 + -Q.frac 16 3 = -Q.frac 10 3 by decide]
  rw [← RealLogField.add_assoc, h2sub, RealLogField.add_comm]

/-- **Exact Closed Form:** `A_* = 10 (√10 - 3) / 9`. -/
theorem AStarR_eq : AStarR (R := R) =
    RealLogField.ofQ (Q.frac 10 9) * RealLogField.sqrt (ofNatR 10) - RealLogField.ofQ (Q.frac 10 3) := by
  unfold AStarR
  rw [YStarR_eq, RStarR_eq]
  let r : R := RealLogField.sqrt (ofNatR 10)
  have hdiv6 : RealLogField.ofQ (R := R) (Q.frac 4 3) * r / ofNatR 6 = RealLogField.ofQ (Q.frac 2 9) * r := by
    rw [RealLogField.div_eq_mul_inv]
    have hq : Q.frac 1 6 = Q.inv (Q.ofNat 6) := by decide
    have hinv : RealLogField.inv (ofNatR (R := R) 6) = RealLogField.ofQ (Q.frac 1 6) := by
      rw [hq, RealLogField.ofQ_inv _ (by decide)]; rfl
    rw [hinv]
    have e : RealLogField.ofQ (R := R) (Q.frac 4 3) * r * RealLogField.ofQ (Q.frac 1 6) =
             (RealLogField.ofQ (Q.frac 4 3) * RealLogField.ofQ (Q.frac 1 6)) * r := by ac_rfl
    rw [e, ← RealLogField.ofQ_mul, show Q.frac 4 3 * Q.frac 1 6 = Q.frac 2 9 by decide]
  rw [hdiv6, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
  have e : (RealLogField.ofQ (R := R) (Q.frac 4 3) * r + -RealLogField.ofQ (Q.frac 10 3)) +
           -(RealLogField.ofQ (Q.frac 2 9) * r) =
           (RealLogField.ofQ (Q.frac 4 3) * r + -(RealLogField.ofQ (Q.frac 2 9) * r)) +
           -RealLogField.ofQ (Q.frac 10 3) := by ac_rfl
  rw [e, ← neg_mul', ← right_distrib', ← RealLogField.ofQ_neg, ← RealLogField.ofQ_add,
      show Q.frac 4 3 + -Q.frac 2 9 = Q.frac 10 9 by decide]

theorem sqrt10_boundsR :
    RealLogField.ofQ (R := R) SQRT10_Q_lo ≤ RealLogField.sqrt (ofNatR (R := R) 10) ∧
    RealLogField.sqrt (ofNatR (R := R) 10) ≤ RealLogField.ofQ (R := R) SQRT10_Q_hi :=
  sqrt_ofQ_bounds (by decide) (by decide) (by decide)
    rational_sqrt_log_certs.2.2.1 rational_sqrt_log_certs.2.2.2.1

theorem sqrt5_boundsR :
    RealLogField.ofQ (R := R) SQRT5_Q_lo ≤ RealLogField.sqrt (ofNatR (R := R) 5) ∧
    RealLogField.sqrt (ofNatR (R := R) 5) ≤ RealLogField.ofQ (R := R) SQRT5_Q_hi :=
  sqrt_ofQ_bounds (by decide) (by decide) (by decide)
    rational_sqrt_log_certs.1 rational_sqrt_log_certs.2.1

theorem phiR_boundsR :
    RealLogField.ofQ (R := R) PHI_Q_lo ≤ phiR ∧
    phiR ≤ RealLogField.ofQ (R := R) PHI_Q_hi := by
  unfold phiR lucasAlpha
  have h5 : lucasDelta 1 (-1) = 5 := rfl
  rw [h5]
  have ⟨hs_lo, hs_hi⟩ := sqrt5_boundsR (R := R)
  have h2pos : (0 : R) < ofNatR 2 := ofNatR_pos (by decide : 2 > 0)
  have h1 : ofIntR (R := R) 1 = RealLogField.ofQ 1 := rfl
  have h2 : ofNatR (R := R) 2 = RealLogField.ofQ 2 := rfl
  constructor
  · have hstep : RealLogField.ofQ (R := R) ((1 + SQRT5_Q_lo) / 2) ≤
                 (ofIntR 1 + RealLogField.sqrt (ofIntR 5)) / ofNatR 2 := by
      rw [ofQ_div _ _ (by decide), RealLogField.ofQ_add, ← h1, ← h2]
      exact div_le_div_of_pos_right h2pos (RealLogField.add_le_add_left hs_lo _)
    exact RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr rational_sqrt_log_certs.2.2.2.2.1) hstep
  · have hstep : (ofIntR (R := R) 1 + RealLogField.sqrt (ofIntR 5)) / ofNatR 2 ≤
                 RealLogField.ofQ ((1 + SQRT5_Q_hi) / 2) := by
      rw [ofQ_div _ _ (by decide), RealLogField.ofQ_add, ← h1, ← h2]
      exact div_le_div_of_pos_right h2pos (RealLogField.add_le_add_left hs_hi _)
    exact RealLogField.le_trans hstep (RealLogField.ofQ_le_iff.mpr rational_sqrt_log_certs.2.2.2.2.2.1)

theorem log_phiR_boundsR :
    RealLogField.ofQ (R := R) LOGPHI_Q_lo ≤ RealLogField.log (phiR (R := R)) ∧
    RealLogField.log (phiR (R := R)) ≤ RealLogField.ofQ (R := R) LOGPHI_Q_hi := by
  have ⟨hlo, hhi⟩ := phiR_boundsR (R := R)
  have hlo_pos : (0 : R) < RealLogField.ofQ PHI_Q_lo := ofQ_pos (by decide)
  have hphi_pos : (0 : R) < phiR := lt_trans' RealLogField.zero_lt_one phiR_gt_one
  have hl_lo := (RealLogField.log_ofQ_bounds (R := R) PHI_Q_lo (by decide) 6).1
  have hl_hi := (RealLogField.log_ofQ_bounds (R := R) PHI_Q_hi (by decide) 6).2
  constructor
  · exact RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt rational_sqrt_log_certs.2.2.2.2.2.2.1))
      (RealLogField.le_trans hl_lo (RealLogField.log_mono hlo_pos hlo))
  · exact RealLogField.le_trans (RealLogField.log_mono hphi_pos hhi)
      (RealLogField.le_trans hl_hi (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt rational_sqrt_log_certs.2.2.2.2.2.2.2.1)))

theorem YStarR_pos : (0 : R) < YStarR := by
  rw [YStarR_eq]
  have hs := (sqrt10_boundsR (R := R)).1
  have h1 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 4 3)) hs
  rw [← RealLogField.ofQ_mul] at h1
  have h2 := sub_le_sub' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 10 3)))
  rw [← ofQ_sub] at h2
  exact lt_of_lt_of_le' (ofQ_pos (by decide : (0 : Q) < Q.frac 4 3 * SQRT10_Q_lo - Q.frac 10 3)) h2

theorem AStarR_pos : (0 : R) < AStarR := by
  rw [AStarR_eq]
  have hs := (sqrt10_boundsR (R := R)).1
  have h1 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 10 9)) hs
  rw [← RealLogField.ofQ_mul] at h1
  have h2 := sub_le_sub' h1 (RealLogField.le_refl (RealLogField.ofQ (R := R) (Q.frac 10 3)))
  rw [← ofQ_sub] at h2
  exact lt_of_lt_of_le' (ofQ_pos (by decide : (0 : Q) < Q.frac 10 9 * SQRT10_Q_lo - Q.frac 10 3)) h2

/-- **Exact Closed Form:** `A_* / Y_* = (5 - √10) / 9`. -/
theorem AStar_div_YStar_eq :
    AStarR (R := R) / YStarR = (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / ofNatR 9 := by
  have hYne : YStarR (R := R) ≠ 0 := ne_of_gt YStarR_pos
  have h10_nn : (0 : R) ≤ ofNatR 10 := ofNatR_nonneg 10
  have hsq : RealLogField.sqrt (ofNatR (R := R) 10) * RealLogField.sqrt (ofNatR 10) = ofNatR 10 :=
    RealLogField.sqrt_sq _ h10_nn
  -- Verify `((5 - √10) / 9) * Y_* = A_*`:
  have hmul : ((ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / ofNatR 9) * YStarR = AStarR := by
    rw [YStarR_eq, AStarR_eq]
    let r : R := RealLogField.sqrt (ofNatR 10)
    have hdiv9 : (ofNatR (R := R) 5 - r) / ofNatR 9 =
                 RealLogField.ofQ (Q.frac 5 9) - RealLogField.ofQ (Q.frac 1 9) * r := by
      rw [RealLogField.div_eq_mul_inv, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          right_distrib', neg_mul']
      have hq : Q.frac 1 9 = Q.inv (Q.ofNat 9) := by decide
      have hinv9 : RealLogField.inv (ofNatR (R := R) 9) = RealLogField.ofQ (Q.frac 1 9) := by
        rw [hq, RealLogField.ofQ_inv _ (by decide)]; rfl
      rw [hinv9]
      congr 1
      · rw [ofNatR, ← RealLogField.ofQ_mul, show Q.ofNat 5 * Q.frac 1 9 = Q.frac 5 9 by decide]
      · rw [RealLogField.mul_comm]
    rw [hdiv9]
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
        RealLogField.left_distrib, right_distrib', right_distrib',
        neg_mul', neg_mul', mul_neg', mul_neg', neg_neg']
    have t1 : RealLogField.ofQ (R := R) (Q.frac 5 9) * (RealLogField.ofQ (Q.frac 4 3) * r) =
              RealLogField.ofQ (Q.frac 20 27) * r := by
      rw [← RealLogField.mul_assoc, ← RealLogField.ofQ_mul,
          show Q.frac 5 9 * Q.frac 4 3 = Q.frac 20 27 by decide]
    have t2 : RealLogField.ofQ (R := R) (Q.frac 1 9) * r * (RealLogField.ofQ (Q.frac 4 3) * r) =
              RealLogField.ofQ (Q.frac 40 27) := by
      have e : RealLogField.ofQ (R := R) (Q.frac 1 9) * r * (RealLogField.ofQ (Q.frac 4 3) * r) =
               (RealLogField.ofQ (Q.frac 1 9) * RealLogField.ofQ (Q.frac 4 3)) * (r * r) := by ac_rfl
      rw [e, hsq, ofNatR, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_mul,
          show Q.frac 1 9 * Q.frac 4 3 * Q.ofNat 10 = Q.frac 40 27 by decide]
    have t3 : RealLogField.ofQ (R := R) (Q.frac 5 9) * RealLogField.ofQ (Q.frac 10 3) =
              RealLogField.ofQ (Q.frac 50 27) := by
      rw [← RealLogField.ofQ_mul, show Q.frac 5 9 * Q.frac 10 3 = Q.frac 50 27 by decide]
    have t4 : RealLogField.ofQ (R := R) (Q.frac 1 9) * r * RealLogField.ofQ (Q.frac 10 3) =
              RealLogField.ofQ (Q.frac 10 27) * r := by
      have e : RealLogField.ofQ (R := R) (Q.frac 1 9) * r * RealLogField.ofQ (Q.frac 10 3) =
               (RealLogField.ofQ (Q.frac 1 9) * RealLogField.ofQ (Q.frac 10 3)) * r := by ac_rfl
      rw [e, ← RealLogField.ofQ_mul, show Q.frac 1 9 * Q.frac 10 3 = Q.frac 10 27 by decide]
    rw [t1, t2, t3, t4]
    have e : (RealLogField.ofQ (R := R) (Q.frac 20 27) * r + -RealLogField.ofQ (Q.frac 40 27)) +
             (-RealLogField.ofQ (Q.frac 50 27) + RealLogField.ofQ (Q.frac 10 27) * r) =
             (RealLogField.ofQ (Q.frac 20 27) * r + RealLogField.ofQ (Q.frac 10 27) * r) +
             (-RealLogField.ofQ (Q.frac 40 27) + -RealLogField.ofQ (Q.frac 50 27)) := by ac_rfl
    rw [e, ← right_distrib', ← RealLogField.ofQ_add, ← neg_add', ← RealLogField.ofQ_add,
        show Q.frac 20 27 + Q.frac 10 27 = Q.frac 10 9 by decide,
        show Q.frac 40 27 + Q.frac 50 27 = Q.frac 10 3 by decide]
  have h2 := congrArg (· / YStarR (R := R)) hmul
  rw [mul_div_cancel' hYne] at h2
  exact h2.symm

/-- **Exact Closed Form:** `R_* / (2 Y_*) = (4 + √10) / 3`. -/
theorem RStar_div_two_YStar_eq :
    RStarR (R := R) / (ofNatR 2 * YStarR) = (ofNatR 4 + RealLogField.sqrt (ofNatR 10)) / ofNatR 3 := by
  have h2Ypos : (0 : R) < ofNatR 2 * YStarR := RealLogField.mul_pos (ofNatR_pos (by decide : 2 > 0)) YStarR_pos
  have h2Yne : ofNatR (R := R) 2 * YStarR ≠ 0 := ne_of_gt h2Ypos
  have h10_nn : (0 : R) ≤ ofNatR 10 := ofNatR_nonneg 10
  have hsq : RealLogField.sqrt (ofNatR (R := R) 10) * RealLogField.sqrt (ofNatR 10) = ofNatR 10 :=
    RealLogField.sqrt_sq _ h10_nn
  have hmul : ((ofNatR (R := R) 4 + RealLogField.sqrt (ofNatR 10)) / ofNatR 3) * (ofNatR 2 * YStarR) = RStarR := by
    rw [YStarR_eq, RStarR_eq]
    let r : R := RealLogField.sqrt (ofNatR 10)
    have hdiv3 : (ofNatR (R := R) 4 + r) / ofNatR 3 =
                 RealLogField.ofQ (Q.frac 4 3) + RealLogField.ofQ (Q.frac 1 3) * r := by
      rw [RealLogField.div_eq_mul_inv, right_distrib']
      have hq : Q.frac 1 3 = Q.inv (Q.ofNat 3) := by decide
      have hinv3 : RealLogField.inv (ofNatR (R := R) 3) = RealLogField.ofQ (Q.frac 1 3) := by
        rw [hq, RealLogField.ofQ_inv _ (by decide)]; rfl
      rw [hinv3]
      congr 1
      · rw [ofNatR, ← RealLogField.ofQ_mul, show Q.ofNat 4 * Q.frac 1 3 = Q.frac 4 3 by decide]
      · rw [RealLogField.mul_comm]
    have h2Y : ofNatR (R := R) 2 * (RealLogField.ofQ (Q.frac 4 3) * r - RealLogField.ofQ (Q.frac 10 3)) =
               RealLogField.ofQ (Q.frac 8 3) * r + -RealLogField.ofQ (Q.frac 20 3) := by
      rw [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg', ← RealLogField.mul_assoc,
          ofNatR, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_mul,
          show Q.ofNat 2 * Q.frac 4 3 = Q.frac 8 3 by decide,
          show Q.ofNat 2 * Q.frac 10 3 = Q.frac 20 3 by decide]
    rw [hdiv3, h2Y, RealLogField.left_distrib, right_distrib', right_distrib', mul_neg', mul_neg']
    have t1 : RealLogField.ofQ (R := R) (Q.frac 4 3) * (RealLogField.ofQ (Q.frac 8 3) * r) =
              RealLogField.ofQ (Q.frac 32 9) * r := by
      rw [← RealLogField.mul_assoc, ← RealLogField.ofQ_mul,
          show Q.frac 4 3 * Q.frac 8 3 = Q.frac 32 9 by decide]
    have t2 : RealLogField.ofQ (R := R) (Q.frac 1 3) * r * (RealLogField.ofQ (Q.frac 8 3) * r) =
              RealLogField.ofQ (Q.frac 80 9) := by
      have e : RealLogField.ofQ (R := R) (Q.frac 1 3) * r * (RealLogField.ofQ (Q.frac 8 3) * r) =
               (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ (Q.frac 8 3)) * (r * r) := by ac_rfl
      rw [e, hsq, ofNatR, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_mul,
          show Q.frac 1 3 * Q.frac 8 3 * Q.ofNat 10 = Q.frac 80 9 by decide]
    have t3 : RealLogField.ofQ (R := R) (Q.frac 4 3) * RealLogField.ofQ (Q.frac 20 3) =
              RealLogField.ofQ (Q.frac 80 9) := by
      rw [← RealLogField.ofQ_mul, show Q.frac 4 3 * Q.frac 20 3 = Q.frac 80 9 by decide]
    have t4 : RealLogField.ofQ (R := R) (Q.frac 1 3) * r * RealLogField.ofQ (Q.frac 20 3) =
              RealLogField.ofQ (Q.frac 20 9) * r := by
      have e : RealLogField.ofQ (R := R) (Q.frac 1 3) * r * RealLogField.ofQ (Q.frac 20 3) =
               (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ (Q.frac 20 3)) * r := by ac_rfl
      rw [e, ← RealLogField.ofQ_mul, show Q.frac 1 3 * Q.frac 20 3 = Q.frac 20 9 by decide]
    rw [t1, t2, t3, t4]
    have e : (RealLogField.ofQ (R := R) (Q.frac 32 9) * r + RealLogField.ofQ (Q.frac 80 9)) +
             (-RealLogField.ofQ (Q.frac 80 9) + -(RealLogField.ofQ (Q.frac 20 9) * r)) =
             (RealLogField.ofQ (Q.frac 32 9) * r + -(RealLogField.ofQ (Q.frac 20 9) * r)) +
             (RealLogField.ofQ (Q.frac 80 9) + -RealLogField.ofQ (Q.frac 80 9)) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero', ← neg_mul', ← right_distrib',
        ← RealLogField.ofQ_neg, ← RealLogField.ofQ_add,
        show Q.frac 32 9 + -Q.frac 20 9 = Q.frac 4 3 by decide]
  have h2 := congrArg (· / (ofNatR (R := R) 2 * YStarR)) hmul
  rw [mul_div_cancel' h2Yne] at h2
  exact h2.symm

-- ============================================================================
-- PART 4: LIFTED RATIONAL ENCLOSURES IN `[RealLogField R]` (FOR COUNTING & MAIN)
-- ============================================================================

def AY_Q_lo  : Q := (5 - SQRT10_Q_hi) / 9
def AY_Q_hi  : Q := (5 - SQRT10_Q_lo) / 9
def R2Y_Q_lo : Q := (4 + SQRT10_Q_lo) / 3
def R2Y_Q_hi : Q := (4 + SQRT10_Q_hi) / 3
def Y_Q_lo   : Q := Q.frac 4 3 * SQRT10_Q_lo - Q.frac 10 3
def Y_Q_hi   : Q := Q.frac 4 3 * SQRT10_Q_hi - Q.frac 10 3
def A_Q_lo   : Q := Q.frac 10 9 * SQRT10_Q_lo - Q.frac 10 3
def A_Q_hi   : Q := Q.frac 10 9 * SQRT10_Q_hi - Q.frac 10 3
def R_Q_lo   : Q := Q.frac 4 3 * SQRT10_Q_lo
def R_Q_hi   : Q := Q.frac 4 3 * SQRT10_Q_hi

def PHI_INV4_Q_hi : Q := Q.pow (1 / PHI_Q_lo) 4
def C_UNIV_BASE_1_Q_hi : Q := (C2_D_ODD_N_ODD + A_Q_hi * L2_hi) / Y_Q_lo
def C_UNIV_BASE_1_Q_lo : Q := (C2_D_ODD_N_ODD + A_Q_lo * L2_lo) / Y_Q_hi
def C_UNIV_BASE_2_Q_hi : Q := (C2_D_EVEN + Q.frac 5 6 * R_Q_hi * L2_hi) / Y_Q_lo
def S5_Q_lo : Q := R2Y_Q_lo * L5_lo
def S5_Q_hi : Q := R2Y_Q_hi * L5_hi
def C_FIB_AVG_NO5_Q_hi   : Q := Q.frac 2 3 * (C_UNIV_BASE_2_Q_hi + S5_Q_hi) + Q.frac 1 3 * (C_UNIV_BASE_1_Q_hi + S5_Q_hi)
def C_FIB_AVG_WITH5_Q_hi : Q := C_FIB_AVG_NO5_Q_hi - Q.frac 1 5 * S5_Q_lo
def CFIB_Q_lo : Q := AY_Q_lo / (4 * LOGPHI_Q_hi)
def CFIB_Q_hi : Q := AY_Q_hi / (4 * LOGPHI_Q_lo)

theorem lifted_Q_master_certs :
    -- Exact bounds on `A_*/Y_*`, `R_*/(2 Y_*)`, `A_*/(4 Y_*)`, `c_Fib`:
    Q.frac 20419137 100000000 < AY_Q_lo ∧
    R2Y_Q_hi < Q.frac 23875 10000 ∧
    Q.frac 510478 10000000 < AY_Q_lo / 4 ∧
    Q.frac 106081 1000000 < CFIB_Q_lo ∧
    -- All-p repetition inequality `φ^{-4} < log φ` and `φ^2 - 1 > 1`:
    PHI_INV4_Q_hi < LOGPHI_Q_lo ∧
    1 < PHI_Q_lo * PHI_Q_lo - 1 ∧
    -- Theorem 1 additive constants (with & without `5 ∣ k` saving) and regime split at `log X = 200`:
    C_UNIV_BASE_2_Q_hi < C_UNIV_BASE_1_Q_lo ∧
    C_UNIV_BASE_1_Q_hi < Q.frac 18668 1000 ∧
    CFIB_Q_hi * 200 < Q.frac 2215 100 ∧
    Q.ofNat 37 * L2_hi < 200 ∧
    Q.ofNat 207 * (2 * LOGPHI_Q_hi) < 200 - Q.frac 1 10000000000 ∧
    C_FIB_AVG_WITH5_Q_hi / (2 * LOGPHI_Q_lo) + (S5_Q_hi + PHI_INV4_Q_hi) / (414 * LOGPHI_Q_lo) +
      CFIB_Q_hi * Q.frac 1 10000000000 < Q.frac 2215 100 ∧
    C_FIB_AVG_NO5_Q_hi / (2 * LOGPHI_Q_lo) + PHI_INV4_Q_hi / (414 * LOGPHI_Q_lo) +
      CFIB_Q_hi * Q.frac 1 10000000000 < Q.frac 2292 100 ∧
    -- Theorem 2 & 3B `K = 0` and `K ≥ 1` offset `< 0.29`:
    (AY_Q_hi / 2) * (1 + LOG_1_PHI2_Q_hi / (2 * LOGPHI_Q_lo)) < Q.frac 29 100 ∧
    CFIB_Q_hi * LOG_1_PHI2_Q_hi + PHI_INV4_Q_hi / (2 * LOGPHI_Q_lo) < Q.frac 29 100 ∧
    -- Theorem 3B Fibonacci `k = 5^m`:
    Q.frac 21775 10000000 < (AY_Q_lo - Q.frac 1 5) / (4 * LOGPHI_Q_hi) ∧
    (C_UNIV_BASE_1_Q_hi + PHI_INV4_Q_hi) / (2 * LOGPHI_Q_lo) < Q.frac 195476 10000 := by decide

theorem AY_star_boundsR :
    RealLogField.ofQ (R := R) AY_Q_lo ≤ AStarR / YStarR ∧
    AStarR / YStarR ≤ RealLogField.ofQ (R := R) AY_Q_hi := by
  rw [AStar_div_YStar_eq]
  have ⟨hlo, hhi⟩ := sqrt10_boundsR (R := R)
  have h9pos : (0 : R) < ofNatR 9 := ofNatR_pos (by decide : 9 > 0)
  have h5 : ofNatR (R := R) 5 = RealLogField.ofQ 5 := rfl
  have h9 : ofNatR (R := R) 9 = RealLogField.ofQ 9 := rfl
  unfold AY_Q_lo AY_Q_hi
  rw [ofQ_div _ _ (by decide), ofQ_div _ _ (by decide), ofQ_sub, ofQ_sub, ← h5, ← h9]
  exact ⟨div_le_div_of_pos_right h9pos (sub_le_sub' (RealLogField.le_refl _) hhi),
         div_le_div_of_pos_right h9pos (sub_le_sub' (RealLogField.le_refl _) hlo)⟩

theorem R2Y_star_boundsR :
    RealLogField.ofQ (R := R) R2Y_Q_lo ≤ RStarR / (ofNatR 2 * YStarR) ∧
    RStarR / (ofNatR 2 * YStarR) ≤ RealLogField.ofQ (R := R) R2Y_Q_hi := by
  rw [RStar_div_two_YStar_eq]
  have ⟨hlo, hhi⟩ := sqrt10_boundsR (R := R)
  have h3pos : (0 : R) < ofNatR 3 := ofNatR_pos (by decide : 3 > 0)
  have h4 : ofNatR (R := R) 4 = RealLogField.ofQ 4 := rfl
  have h3 : ofNatR (R := R) 3 = RealLogField.ofQ 3 := rfl
  unfold R2Y_Q_lo R2Y_Q_hi
  rw [ofQ_div _ _ (by decide), ofQ_div _ _ (by decide), RealLogField.ofQ_add, RealLogField.ofQ_add, ← h4, ← h3]
  exact ⟨div_le_div_of_pos_right h3pos (RealLogField.add_le_add_left hlo _),
         div_le_div_of_pos_right h3pos (RealLogField.add_le_add_left hhi _)⟩

theorem YStarR_boundsR :
    RealLogField.ofQ (R := R) Y_Q_lo ≤ YStarR ∧
    YStarR ≤ RealLogField.ofQ (R := R) Y_Q_hi := by
  rw [YStarR_eq]
  have ⟨hlo, hhi⟩ := sqrt10_boundsR (R := R)
  unfold Y_Q_lo Y_Q_hi
  rw [ofQ_sub, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
  exact ⟨sub_le_sub' (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hlo) (RealLogField.le_refl _),
         sub_le_sub' (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hhi) (RealLogField.le_refl _)⟩

theorem AStarR_boundsR :
    RealLogField.ofQ (R := R) A_Q_lo ≤ AStarR ∧
    AStarR ≤ RealLogField.ofQ (R := R) A_Q_hi := by
  rw [AStarR_eq]
  have ⟨hlo, hhi⟩ := sqrt10_boundsR (R := R)
  unfold A_Q_lo A_Q_hi
  rw [ofQ_sub, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
  exact ⟨sub_le_sub' (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hlo) (RealLogField.le_refl _),
         sub_le_sub' (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hhi) (RealLogField.le_refl _)⟩

theorem RStarR_boundsR :
    RealLogField.ofQ (R := R) R_Q_lo ≤ RStarR ∧
    RStarR ≤ RealLogField.ofQ (R := R) R_Q_hi := by
  rw [RStarR_eq]
  have ⟨hlo, hhi⟩ := sqrt10_boundsR (R := R)
  unfold R_Q_lo R_Q_hi
  rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul]
  exact ⟨mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hlo,
         mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hhi⟩

theorem phiR_inv4_le_Q :
    RealLogField.inv (powR (phiR (R := R)) 4) ≤ RealLogField.ofQ PHI_INV4_Q_hi := by
  have hlo := (phiR_boundsR (R := R)).1
  have hpos : (0 : R) < RealLogField.ofQ PHI_Q_lo := ofQ_pos (by decide)
  have hinv_le : RealLogField.inv (phiR (R := R)) ≤ RealLogField.inv (RealLogField.ofQ PHI_Q_lo) :=
    inv_anti_pos hpos hlo
  have hpow_le := powR_mono_base (le_of_lt' (inv_pos' (lt_trans' RealLogField.zero_lt_one phiR_gt_one))) hinv_le 4
  rw [powR_inv (ne_of_gt (lt_trans' RealLogField.zero_lt_one phiR_gt_one))] at hpow_le
  have hq : RealLogField.ofQ (R := R) PHI_INV4_Q_hi = powR (RealLogField.inv (RealLogField.ofQ PHI_Q_lo)) 4 := by
    unfold PHI_INV4_Q_hi
    have h1 : RealLogField.ofQ (R := R) (1 / PHI_Q_lo) = RealLogField.inv (RealLogField.ofQ PHI_Q_lo) := by
      rw [ofQ_div _ _ (by decide), RealLogField.ofQ_one, RealLogField.div_eq_mul_inv, RealLogField.one_mul]
    have hpowQ : ∀ (q : Q) (n : Nat), RealLogField.ofQ (R := R) (Q.pow q n) = powR (RealLogField.ofQ q) n := by
      intro q n
      induction n with
      | zero => exact RealLogField.ofQ_one
      | succ k ih =>
        show RealLogField.ofQ (Q.pow q k * q) = powR (RealLogField.ofQ q) k * RealLogField.ofQ q
        rw [RealLogField.ofQ_mul, ih]
    rw [hpowQ, h1]
  rwa [← hq] at hpow_le

/-- **Key All-`p` Repetition Inequality (`φ^{-4} < log φ`):** valid even at `s = 1` (`p = 3`)! -/
theorem phiR_inv4_lt_log_phiR :
    RealLogField.inv (powR (phiR (R := R)) 4) < RealLogField.log (phiR (R := R)) :=
  lt_of_le_of_lt' phiR_inv4_le_Q
    (lt_of_lt_of_le' (ofQ_lt_iff.mpr lifted_Q_master_certs.2.2.2.2.1) (log_phiR_boundsR (R := R)).1)

/-- **`φ^2 - 1 > 1`** (used for `m_p = 1, s ≤ N - 1` case in Lemma 3.2). -/
theorem phiR_sq_sub_one_gt_one : (1 : R) < powR (phiR (R := R)) 2 - 1 := by
  have hlo := (phiR_boundsR (R := R)).1
  have hnn : (0 : R) ≤ RealLogField.ofQ PHI_Q_lo := ofQ_nonneg (by decide)
  have hsq : RealLogField.ofQ (R := R) (PHI_Q_lo * PHI_Q_lo) ≤ powR phiR 2 := by
    show RealLogField.ofQ (PHI_Q_lo * PHI_Q_lo) ≤ 1 * phiR * phiR
    rw [RealLogField.one_mul, RealLogField.ofQ_mul]
    have h1 := mul_le_mul_of_nonneg_left' hnn hlo
    have h2 := mul_le_mul_of_nonneg_right' (RealLogField.le_trans hnn hlo) hlo
    exact RealLogField.le_trans h1 h2
  have hsub : RealLogField.ofQ (R := R) (PHI_Q_lo * PHI_Q_lo - 1) ≤ powR phiR 2 - 1 := by
    rw [ofQ_sub, RealLogField.ofQ_one]
    exact sub_le_sub' hsq (RealLogField.le_refl (1 : R))
  exact lt_of_lt_of_le' (by rw [← RealLogField.ofQ_one]; exact ofQ_lt_iff.mpr lifted_Q_master_certs.2.2.2.2.2.1) hsub

/-- Upper bound `log(1 + φ^{-2}) ≤ LOG_1_PHI2_Q_hi`. -/
theorem log_one_add_phiInv2_leR :
    RealLogField.log (1 + RealLogField.inv (powR (phiR (R := R)) 2)) ≤
    RealLogField.ofQ LOG_1_PHI2_Q_hi := by
  have hlo := (phiR_boundsR (R := R)).1
  have hpos : (0 : R) < RealLogField.ofQ PHI_Q_lo := ofQ_pos (by decide)
  have hphi_pos : (0 : R) < phiR := lt_trans' RealLogField.zero_lt_one phiR_gt_one
  have hinv_le : RealLogField.inv (phiR (R := R)) ≤ RealLogField.ofQ (1 / PHI_Q_lo) := by
    rw [ofQ_div _ _ (by decide), RealLogField.ofQ_one, RealLogField.div_eq_mul_inv, RealLogField.one_mul]
    exact inv_anti_pos hpos hlo
  have hinv2_le : RealLogField.inv (powR (phiR (R := R)) 2) ≤ RealLogField.ofQ ((1 / PHI_Q_lo) * (1 / PHI_Q_lo)) := by
    rw [← powR_inv (ne_of_gt hphi_pos) 2]
    show 1 * RealLogField.inv phiR * RealLogField.inv phiR ≤ _
    rw [RealLogField.one_mul, RealLogField.ofQ_mul]
    have hnn := le_of_lt' (inv_pos' hphi_pos)
    exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' hnn hinv_le)
      (mul_le_mul_of_nonneg_right' (RealLogField.le_trans hnn hinv_le) hinv_le)
  have hsum_le : 1 + RealLogField.inv (powR (phiR (R := R)) 2) ≤ RealLogField.ofQ ONE_PLUS_PHI_INV2_UB := by
    have h1 : 1 + RealLogField.inv (powR (phiR (R := R)) 2) ≤ RealLogField.ofQ (1 + (1 / PHI_Q_lo) * (1 / PHI_Q_lo)) := by
      rw [RealLogField.ofQ_add, RealLogField.ofQ_one]
      exact RealLogField.add_le_add_left hinv2_le (1 : R)
    exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr rational_sqrt_log_certs.2.2.2.2.2.2.2.2.1)
  have h1pos : (0 : R) < 1 + RealLogField.inv (powR (phiR (R := R)) 2) :=
    lt_trans' RealLogField.zero_lt_one (by
      have h := add_lt_add_left' (inv_pos' (powR_pos hphi_pos 2)) (1 : R); rwa [add_zero'] at h)
  have hlog1 := RealLogField.log_mono h1pos hsum_le
  have hlog2 := (RealLogField.log_ofQ_bounds (R := R) ONE_PLUS_PHI_INV2_UB (by decide) 6).2
  exact RealLogField.le_trans hlog1 (RealLogField.le_trans hlog2
    (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt rational_sqrt_log_certs.2.2.2.2.2.2.2.2.2.1)))

/-- Upper bound `log(3/2) ≤ LOG32_Q_hi`. -/
theorem log_three_halves_leR :
    RealLogField.log (RealLogField.ofQ (R := R) (Q.frac 3 2)) ≤ RealLogField.ofQ LOG32_Q_hi :=
  RealLogField.le_trans (RealLogField.log_ofQ_bounds (Q.frac 3 2) (by decide) 7).2
    (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt rational_sqrt_log_certs.2.2.2.2.2.2.2.2.2.2))

end RealConstants
end IntervalCerts
end WallSunSunATG
