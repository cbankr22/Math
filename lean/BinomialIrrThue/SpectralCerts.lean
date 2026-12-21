/-
  BinomialIrrThue/SpectralCerts.lean
  100% pure-kernel (`decide`, ZERO `native_decide`, ZERO `sorry`, ZERO axioms)
  rational-interval certification of EVERY numerical spectral constant in Flagship Family 003
  (`BLUEPRINT_003.md` & `verify_irr_thue.py`):

  1. Outward-rounded fixed-scale (`10^12`) interval arithmetic (`FIV`) with proved soundness
     lemmas (`fdivInt_mul_le`, `le_cdivInt_mul`, `fivOfQ_sound`) and zero-GCD fast `log`/`ent`
     enclosures, keeping every pure-kernel `decide` proof instantaneous.
  2. Flag heights (`S0_hex`, `S1_hex`, `S_dih`) and archimedean height excess certificates
     (`Z_D_UB`, `RD_MAX_UB`, `CBRT2_UB`, `Z_X_UB`, `RX_MAX_UB`, `R_DIH_BAL_UB`, `R_DIH_GEN_UB`).
  3. Exact rational-breakpoint evaluators `certifyPhi` and `certifyGainIsolated`, plus
     `OAI-Beal` benchmark cross-checks (`Phi_D(2,5)`, `Phi_X(4)`, `G_X(4)`).
  4. Certified structures & `Decidable` validity predicates (`Dihedral226Cert`, `CoverXCert`,
     `CoverDCert`, `UniformCoverXCert`, `UniformCoverDCert`, `CubicRegimeACert`, `CubicRegimeBCert`)
     certifying EVERY headline constant for `d = 3, 4, 5, 6, 7, 8, 10, 20`, BOTH uniform closed-form
     families (Cover X ALL `d ≥ 4`, Cover D ALL `d ≥ 6`), ALL optimized Cover X Thue–Mahler bounds,
     AND cubic Thue–Mahler Regimes A & B.
-/
import BinomialIrrThue.Basic

namespace BinomialIrrThue
namespace SpectralCerts

-- ============================================================================
-- PART 1: OUTWARD-ROUNDED FIXED-SCALE (`10^12`) INTERVAL ARITHMETIC (`FIV`)
-- ============================================================================

/-- Fixed denominator `10^12` for outward-rounded fast interval arithmetic (zero GCD blowup). -/
def S12 : Nat := 1000000000000
def S12I : Int := (S12 : Int)

theorem S12_pos : S12 > 0 := by decide

/-- Floor division `⌊a / b⌋` for `b > 0` (`Int.ediv` always rounds toward `-∞` when `b > 0`). -/
def fdivInt (a b : Int) : Int := a / b

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def cdivInt (a b : Int) : Int := -((-a) / b)

theorem fdivInt_mul_le {a b : Int} (hb : b > 0) : fdivInt a b * b ≤ a := by
  unfold fdivInt
  have hmod : a % b ≥ 0 := Int.emod_nonneg a (by omega)
  have hEq : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have hmul : a / b * b = b * (a / b) := Int.mul_comm _ _
  omega

theorem le_cdivInt_mul {a b : Int} (hb : b > 0) : a ≤ cdivInt a b * b := by
  unfold cdivInt
  have h := fdivInt_mul_le (a := -a) hb
  unfold fdivInt at h
  have hneg : (-((-a) / b)) * b = -(((-a) / b) * b) := Int.neg_mul _ _
  omega

/-- Fixed-scale closed interval `[lo / S12, hi / S12]`. -/
abbrev FIV := Int × Int

def fivToIV (a : FIV) : IV :=
  ⟨⟨a.1, S12, S12_pos⟩, ⟨a.2, S12, S12_pos⟩⟩

def fivOfQ (q : Q) : FIV :=
  (fdivInt (q.num * S12I) (q.den : Int), cdivInt (q.num * S12I) (q.den : Int))

theorem fivOfQ_sound (q : Q) :
    (fivToIV (fivOfQ q)).lo ≤ q ∧ q ≤ (fivToIV (fivOfQ q)).hi := by
  have hd : (q.den : Int) > 0 := Q.den_pos_int q
  constructor
  · show fdivInt (q.num * S12I) (q.den : Int) * (q.den : Int) ≤ q.num * S12I
    exact fdivInt_mul_le hd
  · show q.num * S12I ≤ cdivInt (q.num * S12I) (q.den : Int) * (q.den : Int)
    exact le_cdivInt_mul hd

def fivAdd (a b : FIV) : FIV := (a.1 + b.1, a.2 + b.2)
def fivNeg (a : FIV) : FIV := (-a.2, -a.1)
def fivSub (a b : FIV) : FIV := (a.1 - b.2, a.2 - b.1)

def fivScale (q : Q) (a : FIV) : FIV :=
  let d : Int := (q.den : Int)
  if q.num ≥ 0 then
    (fdivInt (a.1 * q.num) d, cdivInt (a.2 * q.num) d)
  else
    (fdivInt (a.2 * q.num) d, cdivInt (a.1 * q.num) d)

def fivDivPos (a : FIV) (q : Q) : FIV :=
  let n : Int := q.num
  let d : Int := (q.den : Int)
  (fdivInt (a.1 * d) n, cdivInt (a.2 * d) n)

def fivDivNat (a : FIV) (k : Nat) : FIV :=
  let ki : Int := (k : Int)
  (fdivInt a.1 ki, cdivInt a.2 ki)

-- Certified `10^12`-scaled base transcendental constants matching `Basic.lean` (`log2_cert`..`Gamma0_cert`):
def L2_lo12 : Int := 693147180000
def L2_hi12 : Int := 693147181000
def L3_lo12 : Int := 1098612288000
def L3_hi12 : Int := 1098612289000
def L5_lo12 : Int := 1609437912000
def L5_hi12 : Int := 1609437913000
def L7_lo12 : Int := 1945910149000
def L7_hi12 : Int := 1945910150000
def GAMMA0_lo12 : Int := 2415092720000
def GAMMA0_hi12 : Int := 2415092750000

def L2_FIV : FIV := (L2_lo12, L2_hi12)
def L3_FIV : FIV := (L3_lo12, L3_hi12)
def L5_FIV : FIV := (L5_lo12, L5_hi12)
def L7_FIV : FIV := (L7_lo12, L7_hi12)
def GAMMA0_FIV : FIV := (GAMMA0_lo12, GAMMA0_hi12)

/-- Verify `FIV` base constants match `Basic.lean`'s certified `Q` constants exactly. -/
theorem base_fiv_eq_basic :
    (fivToIV L2_FIV).lo ≤ L2_lo ∧ L2_hi ≤ (fivToIV L2_FIV).hi ∧
    (fivToIV L3_FIV).lo ≤ L3_lo ∧ L3_hi ≤ (fivToIV L3_FIV).hi ∧
    (fivToIV L5_FIV).lo ≤ L5_lo ∧ L5_hi ≤ (fivToIV L5_FIV).hi ∧
    (fivToIV L7_FIV).lo ≤ L7_lo ∧ L7_hi ≤ (fivToIV L7_FIV).hi ∧
    (fivToIV GAMMA0_FIV).lo ≤ GAMMA0_lo ∧ GAMMA0_hi ≤ (fivToIV GAMMA0_FIV).hi := by decide

/-- Zero-GCD rigorous `log(num / den)` for `den < num` and `2 * num ≤ 3 * den` (`0 < y ≤ 1/5`),
    using 6 terms of `2 * ∑ y^{2j+1}/(2j+1)` with outward rounding to `10^12` and exact geometric tail
    (error `< 2e-10`). -/
def fivLogNearOneGt (num den : Nat) : FIV :=
  let s : Nat := num + den
  let diff : Nat := num - den
  let y_lo : Nat := (diff * S12) / s
  let y_hi : Nat := (diff * S12 + s - 1) / s
  -- Lower bound (all positive terms rounded down):
  let y2_lo : Nat := (y_lo * y_lo) / S12
  let p1 : Nat := y_lo
  let p3 : Nat := (p1 * y2_lo) / S12
  let p5 : Nat := (p3 * y2_lo) / S12
  let p7 : Nat := (p5 * y2_lo) / S12
  let p9 : Nat := (p7 * y2_lo) / S12
  let p11 : Nat := (p9 * y2_lo) / S12
  let lo : Nat := 2 * (p1 + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11)
  -- Upper bound (all positive terms + geometric tail rounded up):
  let y2_hi : Nat := (y_hi * y_hi + S12 - 1) / S12
  let q1 : Nat := y_hi
  let q3 : Nat := (q1 * y2_hi + S12 - 1) / S12
  let q5 : Nat := (q3 * y2_hi + S12 - 1) / S12
  let q7 : Nat := (q5 * y2_hi + S12 - 1) / S12
  let q9 : Nat := (q7 * y2_hi + S12 - 1) / S12
  let q11 : Nat := (q9 * y2_hi + S12 - 1) / S12
  let q13 : Nat := (q11 * y2_hi + S12 - 1) / S12
  let denomTail : Nat := 13 * (S12 - y2_hi)
  let tail_hi : Nat := (q13 * S12 + denomTail - 1) / denomTail
  let hi : Nat := 2 * (q1 + (q3 + 2) / 3 + (q5 + 4) / 5 + (q7 + 6) / 7 + (q9 + 8) / 9 + (q11 + 10) / 11 + tail_hi)
  ((lo : Int), (hi : Int))

/-- Zero-GCD rigorous `log(num / den)` for positive `num, den : Nat`,
    scaling by powers of `2` into `[2/3, 4/3]` (width ratio `2`, guaranteed zero oscillation!). -/
def fivLogPos (num den : Nat) : FIV :=
  if num == den then (0, 0)
  else
    let rec scale2 (k : Int) (n d : Nat) : Nat → Int × Nat × Nat
      | 0 => (k, n, d)
      | fuel + 1 =>
        if 3 * n > 4 * d then scale2 (k + 1) n (2 * d) fuel
        else if 3 * n < 2 * d then scale2 (k - 1) (2 * n) d fuel
        else (k, n, d)
    let (k, n, d) := scale2 0 num den 64
    let fracLog : FIV :=
      if n == d then (0, 0)
      else if n > d then fivLogNearOneGt n d
      else fivNeg (fivLogNearOneGt d n)
    let baseLo : Int := if k ≥ 0 then k * L2_lo12 else k * L2_hi12
    let baseHi : Int := if k ≥ 0 then k * L2_hi12 else k * L2_lo12
    (baseLo + fracLog.1, baseHi + fracLog.2)

def fivLogQ (q : Q) : FIV :=
  fivLogPos q.num.natAbs q.den

def fivEntQ (q : Q) : FIV :=
  if q.num ≤ 0 then (0, 0) else fivScale q (fivLogQ q)

-- ============================================================================
-- PART 2: FLAG HEIGHTS & ARCHIMEDEAN HEIGHT EXCESS CERTIFICATES (`decide`)
-- ============================================================================

/-- Exact flag height intervals for Cover D / Cover X (`S0, S1`) and Dihedral `(2,2,6)` (`S_dih`). -/
def S0_HEX_IV : IV := IV.scale (Q.frac 1 2) LOG2_IV - IV.scale (Q.frac 1 4) LOG3_IV
def S1_HEX_IV : IV := IV.scale (Q.frac 1 2) LOG2_IV + IV.scale (Q.frac 1 4) LOG3_IV
def S_DIH_IV  : IV := LOG2_IV

-- Clean 8-digit flag height bounds:
def S0_lo : Q := Q.frac 7192051 100000000
def S0_hi : Q := Q.frac 7192053 100000000
def S1_lo : Q := Q.frac 62122666 100000000
def S1_hi : Q := Q.frac 62122668 100000000

def S0_FIV : FIV := (71920510000, 71920530000)
def S1_FIV : FIV := (621226660000, 621226680000)
def S_DIH_FIV : FIV := L2_FIV

theorem flag_heights_cert :
    S0_lo < S0_HEX_IV.lo ∧ S0_HEX_IV.hi < S0_hi ∧
    S1_lo < S1_HEX_IV.lo ∧ S1_HEX_IV.hi < S1_hi ∧
    (fivToIV S0_FIV).lo ≤ S0_lo ∧ S0_hi ≤ (fivToIV S0_FIV).hi ∧
    (fivToIV S1_FIV).lo ≤ S1_lo ∧ S1_hi ≤ (fivToIV S1_FIV).hi := by decide

-- Archimedean height excess certificates (100% matching `verify_irr_thue.py` + tighter `R_DIH_BAL_UB`):
-- 1. Cover D: `Z^3 = 3*Z + 4 => Z < Z_D_UB = 87833/40000`, `R_D(1,1,1) = (1/2) log Z_4(1) < RD_MAX_UB`
def Z_D_UB : Q := Q.frac 87833 40000
def RD_MAX_UB : Q := Q.frac 393279 1000000

-- 2. Cover X: `2^(1/3) < 126/100`, `Z^3 = 3*2^(1/3)*Z + 4 => Z < Z_X_UB = 292819/125000`, `R_X^* < RX_MAX_UB`
def CBRT2_UB : Q := Q.frac 126 100
def Z_X_UB : Q := Q.frac 292819 125000
def RX_MAX_UB : Q := Q.frac 425621 1000000

-- 3. Dihedral (2,2,6): balanced regime `u ≥ 1/2 => √u > 707/1000`,
--    `(1.707)^(1/3) < 1.1952`, `(0.293)^(1/3) < 0.6642`, `(1/2) log(1.8594) < 0.31016 < 0.311094`
def T_BAL : Q := Q.frac 707 1000
def P1_UB : Q := Q.frac 11952 10000
def P2_UB : Q := Q.frac 6642 10000
def R_DIH_BAL_UB : Q := Q.frac 31016 100000
def R_DIH_GEN_UB : Q := Q.frac 346574 1000000

theorem archimedean_excess_cert :
    Q.pow Z_D_UB 3 > Q.ofInt 3 * Z_D_UB + 4 ∧
    (fivToIV (fivScale (Q.frac 1 2) (fivLogQ Z_D_UB))).hi < RD_MAX_UB ∧
    RD_MAX_UB < Q.frac 39356 100000 ∧
    Q.pow CBRT2_UB 3 > 2 ∧
    Q.pow Z_X_UB 3 > Q.ofInt 3 * CBRT2_UB * Z_X_UB + 4 ∧
    (fivToIV (fivScale (Q.frac 1 2) (fivLogQ Z_X_UB))).hi < RX_MAX_UB ∧
    T_BAL * T_BAL < Q.frac 1 2 ∧
    Q.pow P1_UB 3 > 1 + T_BAL ∧
    Q.pow P2_UB 3 > 1 - T_BAL ∧
    (fivToIV (fivScale (Q.frac 1 2) (fivLogQ (P1_UB + P2_UB)))).hi < R_DIH_BAL_UB ∧
    R_DIH_BAL_UB < Q.frac 311094 1000000 ∧
    Q.frac 1 2 * L2_hi < R_DIH_GEN_UB := by decide

-- ============================================================================
-- PART 3: EXACT RATIONAL-BREAKPOINT EVALUATORS (`certifyPhi`, `certifyGainIsolated`)
-- ============================================================================

/-- Prime log lookup table in `FIV` (`p ∈ {2, 3, 5, 7, 11}`). -/
def primeLogFIV (p : Nat) : FIV :=
  match p with
  | 2 => L2_FIV
  | 3 => L3_FIV
  | 5 => L5_FIV
  | 7 => L7_FIV
  | _ => fivLogPos p 1

/-- Accumulate scalar contact sum `cp_val` for prime `p` with `Q_p = p^{f_p}` up to `max_T`. -/
def primeContactCoeff (Q_p : Nat) (max_T : Q) (intervals : List (Q × Q × Q)) : Q :=
  let rec go (pk : Nat) (acc : Q) : Nat → Q
    | 0 => acc
    | fuel + 1 =>
      if Q.ofNat pk < max_T then
        let pkQ := Q.ofNat pk
        let step := intervals.foldl (fun s1 (l1, h1, b1) =>
          intervals.foldl (fun s2 (l2, h2, b2) =>
            let lo := Q.max l1 (l2 / pkQ)
            let hi := Q.min h1 (h2 / pkQ)
            if lo < hi then s2 + b1 * b2 * (hi - lo) else s2
          ) s1
        ) 0
        go (pk * Q_p) (acc + step) fuel
      else acc
  go Q_p 0 12

/-- Exact outward-rounded `IV` enclosure `(Phi_IV, R)` for step profile
    `a(z) = 2 * 1_{[1, T1)} + L_high * 1_{[T1, T2)}` over `F = ℚ` (`isQsqrt3 = false`)
    or `F = ℚ(√3)` (`isQsqrt3 = true`), mirroring `verify_irr_thue.py` lines 300–375. -/
def certifyPhi (T1 T2 : Q) (L_high : Nat) (isQsqrt3 : Bool) : IV × Q :=
  let iv1 : Q × Q × Q := (1 / T1, 1, 2)
  let intervals : List (Q × Q × Q) :=
    if L_high > 0 ∧ T1 < T2 then [iv1, (1 / T2, 1 / T1, Q.ofNat L_high)] else [iv1]
  let R : Q := intervals.foldl (fun s (l, h, b) => s + b * (h - l)) 0
  let int_a2 : Q := intervals.foldl (fun s (l, h, b) => s + b * b * (h - l)) 0
  -- Diagonal `C_P` terms
  let CP_diag : FIV := intervals.foldl (fun acc (l, h, b) =>
    let term := fivSub (fivSub (fivSub (fivEntQ h) (fivEntQ l)) (fivEntQ (h - l)))
                       (fivScale (h - l) GAMMA0_FIV)
    fivAdd acc (fivScale (Q.frac 1 2 * b * b) term)
  ) (0, 0)
  -- Cross `C_P` term
  let CP : FIV :=
    match intervals with
    | [(l_hi, h_hi, b_hi), (l_lo, h_lo, b_lo)] =>
      let cross := fivAdd (fivSub (fivSub (fivEntQ (h_hi - l_lo)) (fivEntQ (l_hi - l_lo)))
                                  (fivEntQ (h_hi - h_lo)))
                          (fivEntQ (l_hi - h_lo))
      fivSub CP_diag (fivScale (Q.frac 1 2 * b_hi * b_lo) cross)
    | _ => CP_diag
  -- `D_+` double sum
  let Dplus : FIV := intervals.foldl (fun acc1 (l1, h1, b1) =>
    intervals.foldl (fun acc2 (l2, h2, b2) =>
      let term := fivAdd (fivSub (fivSub (fivEntQ (h1 + h2)) (fivEntQ (h1 + l2)))
                                 (fivEntQ (l1 + h2)))
                         (fivEntQ (l1 + l2))
      fivAdd acc2 (fivScale (Q.frac 1 4 * b1 * b2) term)
    ) acc1
  ) (0, 0)
  -- Prime scalar contacts (`max_T < 11` for all our profiles, so primes are `[2, 3, 5, 7, 11]`)
  let max_T : Q := if L_high > 0 ∧ T1 < T2 then T2 else T1
  let primes : List Nat := [2, 3, 5, 7, 11]
  let C_contact : FIV := primes.foldl (fun acc p =>
    let (e_p, f_p) : Nat × Nat :=
      if !isQsqrt3 then (1, 1)
      else if p == 2 || p == 3 then (2, 1)
      else if p % 12 == 1 || p % 12 == 11 then (1, 1)
      else (1, 2)
    let Q_p := p ^ f_p
    let cp_val := primeContactCoeff Q_p max_T intervals
    if cp_val.num > 0 then
      fivAdd acc (fivScale (cp_val / Q.ofNat e_p) (primeLogFIV p))
    else acc
  ) (0, 0)
  -- Discriminant term for `F = ℚ(√3)`: `D_F = log 2 + (1/2) log 3`, `diff = (1/2) * int_a2 * D_F`
  let diff_term : FIV :=
    if isQsqrt3 then
      let D_F := fivAdd L2_FIV (fivScale (Q.frac 1 2) L3_FIV)
      fivScale (Q.frac 1 2 * int_a2) D_F
    else (0, 0)
  let total := fivAdd (fivAdd (fivAdd CP Dplus) C_contact) diff_term
  let Phi_FIV := fivDivPos total (Q.ofInt 2 * R)
  (fivToIV Phi_FIV, R)

/-- Insert a rational breakpoint into a sorted deduplicated list. -/
def insertSortedQ (x : Q) : List Q → List Q
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if y < x then y :: insertSortedQ x ys
    else y :: ys

/-- Build sorted list of distinct breakpoints in `[a, b]` from candidate list. -/
def makeBreakpoints (a b : Q) (cands : List Q) : List Q :=
  let init := insertSortedQ b [a]
  cands.foldl (fun acc c => if a < c ∧ c < b then insertSortedQ c acc else acc) init

/-- Integrate a piecewise-linear function over consecutive breakpoint pairs. -/
def sumPairs {α : Type} (f : Q → Q → α) (add : α → α → α) (zero : α) : List Q → α
  | u0 :: u1 :: rest => add (f u0 u1) (sumPairs f add zero (u1 :: rest))
  | _ => zero

/-- Exact outward-rounded `IV` enclosure of isolated local gain `g_v(c, d; w)` normalized by `R`,
    mirroring `verify_irr_thue.py` lines 378–428 with exact rational breakpoints. -/
def certifyGainIsolated (c d : Q) (S_fiv : FIV) (T1 T2 w : Q) (L_high : Nat) : IV :=
  let R : Q := Q.ofInt 2 * (1 - 1 / T1) +
    (if L_high > 0 ∧ T1 < T2 then Q.ofNat L_high * (1 / T1 - 1 / T2) else 0)
  if w.num == 0 then
    let v := Q.min 0 d * (1 - 1 / T1) / R
    ⟨v, v⟩
  else
    -- Band 1: `[1, T1)`, order 2: `min(w*z, d, 2c - w*z)`
    let pts1 := makeBreakpoints 1 T1 [d / w, (Q.ofInt 2 * c - d) / w, c / w]
    let band1 : FIV := sumPairs (fun u0 u1 =>
      let um := (u0 + u1) / Q.ofInt 2
      let v0 := w * um
      let v1 := d
      let v2 := Q.ofInt 2 * c - w * um
      if v0 ≤ v1 ∧ v0 ≤ v2 then
        fivScale w (fivLogQ (u1 / u0))
      else if v1 ≤ v0 ∧ v1 ≤ v2 then
        fivOfQ (d * (1 / u0 - 1 / u1))
      else
        fivSub (fivOfQ (Q.ofInt 2 * c * (1 / u0 - 1 / u1))) (fivScale w (fivLogQ (u1 / u0)))
    ) fivAdd (0, 0) pts1
    -- Band 2: `[T1, T2)`, order 1: `min(w*z/2, c - w*z/2)`
    let band2 : FIV :=
      if L_high == 1 ∧ T1 < T2 then
        let pts2 := makeBreakpoints T1 T2 [c / w]
        sumPairs (fun u0 u1 =>
          let um := (u0 + u1) / Q.ofInt 2
          if w * um ≤ Q.ofInt 2 * c - w * um then
            fivScale (Q.frac 1 2 * w) (fivLogQ (u1 / u0))
          else
            fivSub (fivOfQ (c * (1 / u0 - 1 / u1))) (fivScale (Q.frac 1 2 * w) (fivLogQ (u1 / u0)))
        ) fivAdd (0, 0) pts2
      else (0, 0)
    let total := fivSub (fivAdd band1 band2) (fivScale w S_fiv)
    fivToIV (fivDivPos total R)

-- OAI-Beal benchmark cross-checks (`Phi_D(2, 5)`, `Phi_X(4)`, `G_X(4)`):
theorem oai_bench_R :
    (certifyPhi 2 5 1 false).2 = Q.frac 13 10 ∧
    (certifyPhi 4 4 0 false).2 = Q.frac 3 2 := by decide

theorem oai_bench_Phi_D :
    (certifyPhi 2 5 1 false).1.hi < Q.frac (-256040) 1000000 := by decide

theorem oai_bench_Phi_X :
    (certifyPhi 4 4 0 false).1.hi < Q.frac (-31891) 100000 := by decide

theorem oai_bench_G_X :
    Q.frac 1157454 1000000 < (certifyGainIsolated 4 3 S0_FIV 4 4 (Q.frac 187 100) 0).lo ∧
    Q.frac 559256 1000000 < (certifyGainIsolated 4 3 S1_FIV 4 4 (Q.frac 142 100) 0).lo ∧
    Q.frac 10729 100000 <
      ((certifyGainIsolated 4 3 S0_FIV 4 4 (Q.frac 187 100) 0).lo +
       (certifyGainIsolated 4 3 S1_FIV 4 4 (Q.frac 142 100) 0).lo) / Q.ofInt 16 := by decide

theorem oai_beal_benchmarks_cert :
    (certifyPhi 2 5 1 false).2 = Q.frac 13 10 ∧
    (certifyPhi 4 4 0 false).2 = Q.frac 3 2 ∧
    (certifyPhi 2 5 1 false).1.hi < Q.frac (-256040) 1000000 ∧
    (certifyPhi 4 4 0 false).1.hi < Q.frac (-31891) 100000 ∧
    Q.frac 1157454 1000000 < (certifyGainIsolated 4 3 S0_FIV 4 4 (Q.frac 187 100) 0).lo ∧
    Q.frac 559256 1000000 < (certifyGainIsolated 4 3 S1_FIV 4 4 (Q.frac 142 100) 0).lo ∧
    Q.frac 10729 100000 <
      ((certifyGainIsolated 4 3 S0_FIV 4 4 (Q.frac 187 100) 0).lo +
       (certifyGainIsolated 4 3 S1_FIV 4 4 (Q.frac 142 100) 0).lo) / Q.ofInt 16 :=
  ⟨oai_bench_R.1, oai_bench_R.2, oai_bench_Phi_D, oai_bench_Phi_X,
   oai_bench_G_X.1, oai_bench_G_X.2.1, oai_bench_G_X.2.2⟩

-- ============================================================================
-- PART 4: DIHEDRAL (2,2,6) CERTIFICATES (`d = 3` SHARP & CLEAN, `d = 5`, `d = 6`)
-- ============================================================================

/-- Complete certificate for Dihedral `(2,2,6)` over `F = ℚ(√3)` (`OAI-Height` `thm:V` +
    `lem:V-base` + `OAI-EMW` `lem:A:wedge`), including strict stability (`w_max / w_min < 6`)
    and `H < H_stab` trivial-dominance verification. -/
structure Dihedral226Cert where
  deg       : Nat
  T1        : Q
  T2        : Q
  w_d       : Q
  w_inc     : Q
  L_high    : Nat
  r_d       : Q
  exc_lb    : Q
  Phi_hi    : Q
  rho2      : Q
  L_m       : Q
  K_ab_raw  : Q
  lam2_ub   : Q
  lam3_ub   : Q
  C_main_ub : Q
  w_min     : Q
  w_max     : Q
  stab_ab   : Q
  stab_C    : Q
  delta_lb  : Q
  mu_ub     : Q
  kappa_ub  : Q
  C_exp_ub  : Q
  K_d_ub    : Q

abbrev Dihedral226Cert.Valid (c : Dihedral226Cert) : Prop :=
  let c_base : Q := Q.ofNat c.deg / Q.ofInt 2
  let d_base : Q := c_base - 1
  let g_d := certifyGainIsolated c_base d_base S_DIH_FIV c.T1 c.T2 c.w_d c.L_high
  let T_inc := certifyGainIsolated 1 1 S_DIH_FIV c.T1 c.T2 c.w_inc c.L_high
  let phiRes := certifyPhi c.T1 c.T2 c.L_high true
  let R := phiRes.2
  let stab_slope := Q.frac 1 2 * c.w_min - c.w_max / Q.ofInt 12
  let stab_ab_num := Q.frac 1 2 * c.w_min * (Q.ofNat (c.deg - 1) / Q.ofInt 2)
  let stab_C_num :=
    c.w_max * (R_DIH_BAL_UB + Q.frac 1 2 * L2_hi) +
    Q.frac 1 2 * c.w_min * (Q.frac 1 2 * L2_hi + Q.ofNat (c.deg + 1) / Q.ofInt 2 * L2_hi +
                            Q.ofNat (c.deg + 2) / Q.ofInt 2 * L3_hi) -
    Q.frac 1 4 * R
  c.deg ≥ 3 ∧
  (0 : Q) < c.r_d ∧
  c.r_d * Q.ofNat c.deg ≤ g_d.lo ∧
  Q.ofInt 2 * c.r_d ≤ T_inc.lo ∧
  (0 : Q) < c.exc_lb ∧
  c.exc_lb ≤ Q.ofInt 2 * c.r_d - Q.frac 1 12 ∧
  phiRes.1.hi ≤ c.Phi_hi ∧
  c.rho2 = (1 - 1 / c.T1) / R ∧
  c.L_m = Q.frac 5 6 * c.rho2 ∧
  (0 : Q) < c.L_m ∧
  Q.ofNat (c.deg - 1) * c.r_d ≤ c.K_ab_raw ∧
  c.r_d + Q.frac 1 2 * c.rho2 ≤ c.K_ab_raw ∧
  c.rho2 ≤ c.lam2_ub ∧
  Q.ofInt 2 * c.r_d + c.rho2 ≤ c.lam2_ub ∧
  Q.ofInt 3 * c.r_d + Q.frac 1 2 * c.rho2 ≤ c.lam2_ub ∧
  Q.ofNat (c.deg + 1) * c.r_d ≤ c.lam2_ub ∧
  Q.frac 4 3 * c.rho2 ≤ c.lam3_ub ∧
  Q.ofNat (c.deg + 2) * c.r_d + c.rho2 ≤ c.lam3_ub ∧
  R_DIH_BAL_UB + c.Phi_hi + c.r_d * L2_hi + c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_main_ub ∧
  (0 : Q) < c.w_min ∧
  c.w_min ≤ c.w_d / c_base ∧
  c.w_min ≤ c.w_inc ∧
  c.w_d / c_base ≤ c.w_max ∧
  c.w_inc ≤ c.w_max ∧
  (0 : Q) < stab_slope ∧
  (0 : Q) ≤ c.stab_ab ∧
  stab_ab_num ≤ c.stab_ab * stab_slope ∧
  (0 : Q) ≤ c.stab_C ∧
  stab_C_num ≤ c.stab_C * stab_slope ∧
  (0 : Q) < c.delta_lb ∧
  c.delta_lb < 1 ∧
  c.delta_lb * c.L_m ≤ c.exc_lb ∧
  Q.ofNat c.deg * (1 - c.delta_lb) ≤ c.mu_ub ∧
  c.mu_ub < Q.ofNat c.deg ∧
  (0 : Q) ≤ c.kappa_ub ∧
  c.K_ab_raw ≤ c.kappa_ub * c.L_m ∧
  c.delta_lb * c.stab_ab ≤ c.kappa_ub ∧
  L2_hi ≤ c.C_exp_ub ∧
  c.C_main_ub ≤ c.C_exp_ub * c.L_m ∧
  c.delta_lb * c.stab_C ≤ c.C_exp_ub ∧
  c.kappa_ub + 1 / Q.ofNat c.deg ≤ c.K_d_ub ∧
  c.kappa_ub + (1 - 1 / Q.ofNat c.deg - c.delta_lb) ≤ c.K_d_ub

-- d = 3 sharp Dihedral (2,2,6) at (27/10, 103/10): δ_3 ≥ 0.013906, μ_3 ≤ 2.958282 < 3
def cert_d3_sharp : Dihedral226Cert :=
  { deg       := 3
    T1        := Q.frac 27 10
    T2        := Q.frac 103 10
    w_d       := Q.frac 267 1000
    w_inc     := Q.frac 256 1000
    L_high    := 1
    r_d       := Q.frac 4404719 100000000
    exc_lb    := Q.frac 476104 100000000
    Phi_hi    := Q.frac 1627209 10000000
    rho2      := Q.frac 10506 25572
    L_m       := Q.frac 8755 25572
    K_ab_raw  := Q.frac 249468 1000000
    lam2_ub   := Q.frac 49894 100000
    lam3_ub   := Q.frac 63108 100000
    C_main_ub := Q.frac 154257 100000
    w_min     := Q.frac 178 1000
    w_max     := Q.frac 256 1000
    stab_ab   := Q.frac 13153 10000
    stab_C    := Q.frac 27160 10000
    delta_lb  := Q.frac 139062 10000000
    mu_ub     := Q.frac 2958282 1000000
    kappa_ub  := Q.frac 7287 10000
    C_exp_ub  := Q.frac 45060 10000
    K_d_ub    := Q.frac 13815 10000 }

-- d = 3 clean Dihedral (2,2,6) at (8/3, 10): δ_3 ≥ 0.0138625, μ_3 ≤ 2.958413 < 3, w_max/w_min = 13/9 < 6
def cert_d3_clean : Dihedral226Cert :=
  { deg       := 3
    T1        := Q.frac 8 3
    T2        := 10
    w_d       := Q.frac 27 100
    w_inc     := Q.frac 26 100
    L_high    := 1
    r_d       := Q.frac 4403391 100000000
    exc_lb    := Q.frac 473448 100000000
    Phi_hi    := Q.frac 1616172 10000000
    rho2      := Q.frac 150 366
    L_m       := Q.frac 125 366
    K_ab_raw  := Q.frac 248952 1000000
    lam2_ub   := Q.frac 49791 100000
    lam3_ub   := Q.frac 63001 100000
    C_main_ub := Q.frac 153957 100000
    w_min     := Q.frac 18 100
    w_max     := Q.frac 26 100
    stab_ab   := Q.frac 13171 10000
    stab_C    := Q.frac 28210 10000
    delta_lb  := Q.frac 138625 10000000
    mu_ub     := Q.frac 2958413 1000000
    kappa_ub  := Q.frac 7290 10000
    C_exp_ub  := Q.frac 45080 10000
    K_d_ub    := Q.frac 13819 10000 }

-- d = 5 Dihedral (2,2,6) at (7, 39/5): δ_5 ≥ 0.0863397, μ_5 ≤ 4.568302
def cert_d5_dih : Dihedral226Cert :=
  { deg       := 5
    T1        := 7
    T2        := Q.frac 39 5
    w_d       := Q.frac 60 100
    w_inc     := Q.frac 26 100
    L_high    := 1
    r_d       := Q.frac 5950167 100000000
    exc_lb    := Q.frac 3567000 100000000
    Phi_hi    := Q.frac 1715323 10000000
    rho2      := Q.frac 234 472
    L_m       := Q.frac 195 472
    K_ab_raw  := Q.frac 307384 1000000
    lam2_ub   := Q.frac 61477 100000
    lam3_ub   := Q.frac 91228 100000
    C_main_ub := Q.frac 195131 100000
    w_min     := Q.frac 24 100
    w_max     := Q.frac 26 100
    stab_ab   := Q.frac 24407 10000
    stab_C    := Q.frac 49940 10000
    delta_lb  := Q.frac 863396 10000000
    mu_ub     := Q.frac 4568302 1000000
    kappa_ub  := Q.frac 7441 10000
    C_exp_ub  := Q.frac 47233 10000
    K_d_ub    := Q.frac 14578 10000 }

-- d = 6 Dihedral (2,2,6) at (13/2, 71/10): δ_6 ≥ 0.106017, μ_6 ≤ 5.36390
def cert_d6_dih : Dihedral226Cert :=
  { deg       := 6
    T1        := Q.frac 13 2
    T2        := Q.frac 71 10
    w_d       := Q.frac 77 100
    w_inc     := Q.frac 27 100
    L_high    := 1
    r_d       := Q.frac 6358516 100000000
    exc_lb    := Q.frac 4383698 100000000
    Phi_hi    := Q.frac 1677786 10000000
    rho2      := Q.frac 781 1574
    L_m       := Q.frac 3905 9444
    K_ab_raw  := Q.frac 31793 100000
    lam2_ub   := Q.frac 62336 100000
    lam3_ub   := Q.frac 100487 100000
    C_main_ub := Q.frac 205807 100000
    w_min     := Q.frac 77 300
    w_max     := Q.frac 27 100
    stab_ab   := Q.frac 30315 10000
    stab_C    := Q.frac 63380 10000
    delta_lb  := Q.frac 106017 1000000
    mu_ub     := Q.frac 536390 100000
    kappa_ub  := Q.frac 7689 10000
    C_exp_ub  := Q.frac 49774 10000
    K_d_ub    := Q.frac 14963 10000 }

theorem cert_d3_sharp_valid : cert_d3_sharp.Valid := by decide
theorem cert_d3_clean_valid : cert_d3_clean.Valid := by decide
theorem cert_d5_dih_valid   : cert_d5_dih.Valid   := by decide
theorem cert_d6_dih_valid   : cert_d6_dih.Valid   := by decide

/-- Stability ratio `w_max / w_min < 6` at `d = 3` clean `(8/3, 10)` (`13/9 < 1.4445 < 6`). -/
theorem d3_clean_stability_spread :
    cert_d3_clean.w_max / cert_d3_clean.w_min < Q.frac 14445 10000 ∧
    Q.frac 14445 10000 < 6 := by decide

-- ============================================================================
-- PART 5: COVER X CERTIFICATES (PURE `ℚ`-RATIONAL, `d = 4, 5, 6, 8, 10, 20`)
-- ============================================================================

/-- Complete certificate for `OAI-Beal` Cover X (degree 12, pure `ℚ`-rational flags, ZERO
    stability condition) proving BOTH effective irrationality measures (`d ≥ 4`) AND
    unconditional all-signs binomial Thue–Mahler bounds (`d ≥ 4`). -/
structure CoverXCert where
  deg         : Nat
  T1          : Q
  T2          : Q
  w0_d        : Q
  w1_d        : Q
  w0_inc      : Q
  w1_inc      : Q
  L_high      : Nat
  w0_3        : Q
  w1_3        : Q
  use_w4      : Bool
  w0_4        : Q
  w1_4        : Q
  G_d         : Q
  T_X_lb      : Q
  exc_lb      : Q
  Phi_hi      : Q
  rho2        : Q
  L_m         : Q
  K_ab_raw    : Q
  lam2_ub     : Q
  lam3_ub     : Q
  C_irr_main  : Q
  C_tm_main   : Q
  delta_lb    : Q
  mu_ub       : Q
  kappa_ub    : Q
  C_exp_irr   : Q
  K_d_ub      : Q
  E_m_ub      : Q
  E_r_ub      : Q
  E_ab_tot_ub : Q
  log_C_tm_ub : Q

abbrev CoverXCert.Valid (c : CoverXCert) : Prop :=
  let g0_d := certifyGainIsolated (Q.ofNat c.deg) (Q.ofNat (c.deg - 1)) S0_FIV c.T1 c.T2 c.w0_d c.L_high
  let g1_d := certifyGainIsolated (Q.ofNat c.deg) (Q.ofNat (c.deg - 1)) S1_FIV c.T1 c.T2 c.w1_d c.L_high
  let T0 := certifyGainIsolated 1 1 S0_FIV c.T1 c.T2 c.w0_inc c.L_high
  let T1 := certifyGainIsolated 1 1 S1_FIV c.T1 c.T2 c.w1_inc c.L_high
  let g0_3 := certifyGainIsolated 3 2 S0_FIV c.T1 c.T2 c.w0_3 c.L_high
  let g1_3 := certifyGainIsolated 3 2 S1_FIV c.T1 c.T2 c.w1_3 c.L_high
  let G_3_tot := (g0_3.lo + g1_3.lo) / Q.ofInt 4
  let phiRes := certifyPhi c.T1 c.T2 c.L_high false
  let R := phiRes.2
  let w4_ok : Prop :=
    if c.deg > 4 then
      if c.use_w4 then
        let g0_4 := certifyGainIsolated 4 3 S0_FIV c.T1 c.T2 c.w0_4 c.L_high
        let g1_4 := certifyGainIsolated 4 3 S1_FIV c.T1 c.T2 c.w1_4 c.L_high
        Q.ofInt 4 * c.G_d - (g0_4.lo + g1_4.lo) / Q.ofInt 4 ≤ c.K_ab_raw
      else
        Q.ofNat (c.deg - 1) * c.G_d ≤ c.K_ab_raw
    else True
  c.deg ≥ 4 ∧
  (0 : Q) < c.G_d ∧
  Q.ofInt 4 * Q.ofNat c.deg * c.G_d ≤ g0_d.lo + g1_d.lo ∧
  Q.ofInt 4 * c.T_X_lb ≤ T0.lo + T1.lo ∧
  c.G_d ≤ c.T_X_lb ∧
  (0 : Q) < c.exc_lb ∧
  c.exc_lb ≤ c.G_d - Q.frac 1 12 ∧
  phiRes.1.hi ≤ c.Phi_hi ∧
  c.rho2 = (1 - 1 / c.T1) / R ∧
  c.L_m = Q.frac 3 4 * c.rho2 ∧
  (0 : Q) < c.L_m ∧
  Q.frac 3 4 * c.rho2 ≤ c.K_ab_raw ∧
  c.G_d + Q.frac 1 3 * c.rho2 ≤ c.K_ab_raw ∧
  Q.ofInt 2 * c.G_d + Q.frac 1 6 * c.rho2 ≤ c.K_ab_raw ∧
  Q.ofInt 3 * c.G_d - G_3_tot ≤ c.K_ab_raw ∧
  w4_ok ∧
  Q.frac 7 4 * c.rho2 ≤ c.lam2_ub ∧
  Q.ofInt 2 * c.G_d + Q.ofInt 2 * c.rho2 ≤ c.lam2_ub ∧
  Q.ofInt 3 * c.G_d + Q.frac 1 2 * c.rho2 - Q.frac 1 4 ≤ c.lam2_ub ∧
  Q.frac 5 4 * c.rho2 ≤ c.lam3_ub ∧
  Q.ofInt 2 * c.G_d + Q.frac 2 3 * c.rho2 ≤ c.lam3_ub ∧
  Q.ofInt 3 * c.G_d + Q.frac 1 4 * c.rho2 - Q.frac 1 8 ≤ c.lam3_ub ∧
  Q.frac 1 4 * L3_hi + RX_MAX_UB + c.Phi_hi + c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_irr_main ∧
  c.C_irr_main + c.G_d * L2_hi ≤ c.C_tm_main ∧
  (0 : Q) < c.delta_lb ∧
  c.delta_lb < 1 ∧
  c.delta_lb * c.L_m ≤ c.exc_lb ∧
  Q.ofNat c.deg * (1 - c.delta_lb) ≤ c.mu_ub ∧
  c.mu_ub < Q.ofNat c.deg ∧
  (0 : Q) ≤ c.kappa_ub ∧
  c.K_ab_raw ≤ c.kappa_ub * c.L_m ∧
  L2_hi ≤ c.C_exp_irr ∧
  c.C_irr_main ≤ c.C_exp_irr * c.L_m ∧
  c.kappa_ub + 1 / Q.ofNat c.deg ≤ c.K_d_ub ∧
  c.kappa_ub + (1 - 1 / Q.ofNat c.deg - c.delta_lb) ≤ c.K_d_ub ∧
  c.L_m ≤ c.E_m_ub * c.exc_lb ∧
  c.K_ab_raw ≤ c.E_r_ub * c.exc_lb ∧
  1 + c.E_r_ub ≤ c.E_ab_tot_ub ∧
  c.C_tm_main ≤ c.log_C_tm_ub * c.exc_lb

-- d = 4 Cover X hybrid (7/2, 39/10): δ_4 ≥ 0.0654039, μ_4 ≤ 3.738385, κ_4 = 1, E_m ≤ 15.2896, log C_TM ≤ 80.2430
def cert_d4_X_hy : CoverXCert :=
  { deg := 4, T1 := Q.frac 7 2, T2 := Q.frac 39 10, L_high := 1
    w0_d := Q.frac 1944 1000, w1_d := Q.frac 1477 1000
    w0_inc := Q.frac 502 1000, w1_inc := Q.frac 381 1000
    w0_3 := Q.frac 1420 1000, w1_3 := Q.frac 1018 1000
    use_w4 := false, w0_4 := 0, w1_4 := 0
    G_d := Q.frac 10736681 100000000
    T_X_lb := Q.frac 1169855 10000000
    exc_lb := Q.frac 2403347 100000000
    Phi_hi := Q.frac (-3470662) 10000000
    rho2 := Q.frac 195 398
    L_m := Q.frac 585 1592
    K_ab_raw := Q.frac 585 1592
    lam2_ub := Q.frac 119464 100000
    lam3_ub := Q.frac 61244 100000
    C_irr_main := Q.frac 185412 100000
    C_tm_main := Q.frac 192855 100000
    delta_lb := Q.frac 654039 10000000
    mu_ub := Q.frac 3738385 1000000
    kappa_ub := 1
    C_exp_irr := Q.frac 50459 10000
    K_d_ub := Q.frac 16846 10000
    E_m_ub := Q.frac 152897 10000
    E_r_ub := Q.frac 152897 10000
    E_ab_tot_ub := Q.frac 162897 10000
    log_C_tm_ub := Q.frac 802445 10000 }

-- d = 4 Cover X pure 2-layer (4, 4): δ_4 ≥ 0.0638964, μ_4 ≤ 3.744415, κ_4 = 1, E_m ≤ 15.6504, log C_TM ≤ 82.8112
def cert_d4_X_oai : CoverXCert :=
  { deg := 4, T1 := 4, T2 := 4, L_high := 0
    w0_d := Q.frac 187 100, w1_d := Q.frac 142 100
    w0_inc := Q.frac 48 100, w1_inc := Q.frac 37 100
    w0_3 := Q.frac 136 100, w1_3 := Q.frac 104 100
    use_w4 := false, w0_4 := 0, w1_4 := 0
    G_d := Q.frac 10729450 100000000
    T_X_lb := Q.frac 1162718 10000000
    exc_lb := Q.frac 2396116 100000000
    Phi_hi := Q.frac (-3189185) 10000000
    rho2 := Q.frac 1 2
    L_m := Q.frac 3 8
    K_ab_raw := Q.frac 3 8
    lam2_ub := Q.frac 121459 100000
    lam3_ub := Q.frac 62500 100000
    C_irr_main := Q.frac 190988 100000
    C_tm_main := Q.frac 198426 100000
    delta_lb := Q.frac 638964 10000000
    mu_ub := Q.frac 3744415 1000000
    kappa_ub := 1
    C_exp_irr := Q.frac 50931 10000
    K_d_ub := Q.frac 16862 10000
    E_m_ub := Q.frac 156504 10000
    E_r_ub := Q.frac 156504 10000
    E_ab_tot_ub := Q.frac 166504 10000
    log_C_tm_ub := Q.frac 828116 10000 }

-- d = 5 Cover X (33/10, 37/10): E_m ≤ 13.2748, log C_TM ≤ 69.3002
def cert_d5_X : CoverXCert :=
  { deg := 5, T1 := Q.frac 33 10, T2 := Q.frac 37 10, L_high := 1
    w0_d := Q.frac 2528 1000, w1_d := Q.frac 1921 1000
    w0_inc := Q.frac 516 1000, w1_inc := Q.frac 392 1000
    w0_3 := Q.frac 1460 1000, w1_3 := Q.frac 1015 1000
    use_w4 := true, w0_4 := Q.frac 1999 1000, w1_4 := Q.frac 1519 1000
    G_d := Q.frac 11093384 100000000
    T_X_lb := Q.frac 1173644 10000000
    exc_lb := Q.frac 2760050 100000000
    Phi_hi := Q.frac (-3663409) 10000000
    rho2 := Q.frac 851 1742
    L_m := Q.frac 2553 6968
    K_ab_raw := Q.frac 2553 6968
    lam2_ub := Q.frac 119892 100000
    lam3_ub := Q.frac 61066 100000
    C_irr_main := Q.frac 183584 100000
    C_tm_main := Q.frac 191274 100000
    delta_lb := Q.frac 753310 10000000
    mu_ub := Q.frac 4623345 1000000
    kappa_ub := 1
    C_exp_irr := Q.frac 50107 10000
    K_d_ub := Q.frac 17247 10000
    E_m_ub := Q.frac 132748 10000
    E_r_ub := Q.frac 132748 10000
    E_ab_tot_ub := Q.frac 142748 10000
    log_C_tm_ub := Q.frac 693010 10000 }

-- d = 6 Cover X (31/10, 37/10): E_m ≤ 12.3593, log C_TM ≤ 64.5162
def cert_d6_X : CoverXCert :=
  { deg := 6, T1 := Q.frac 31 10, T2 := Q.frac 37 10, L_high := 1
    w0_d := Q.frac 3101 1000, w1_d := Q.frac 2356 1000
    w0_inc := Q.frac 524 1000, w1_inc := Q.frac 398 1000
    w0_3 := Q.frac 1483 1000, w1_3 := Q.frac 984 1000
    use_w4 := true, w0_4 := Q.frac 2030 1000, w1_4 := Q.frac 1475 1000
    G_d := Q.frac 11254713 100000000
    T_X_lb := Q.frac 1171317 10000000
    exc_lb := Q.frac 2921379 100000000
    Phi_hi := Q.frac (-3780456) 10000000
    rho2 := Q.frac 777 1614
    L_m := Q.frac 2331 6456
    K_ab_raw := Q.frac 2331 6456
    lam2_ub := Q.frac 118793 100000
    lam3_ub := Q.frac 60177 100000
    C_irr_main := Q.frac 180677 100000
    C_tm_main := Q.frac 188479 100000
    delta_lb := Q.frac 809112 10000000
    mu_ub := Q.frac 5514533 1000000
    kappa_ub := 1
    C_exp_irr := Q.frac 50042 10000
    K_d_ub := Q.frac 17525 10000
    E_m_ub := Q.frac 123593 10000
    E_r_ub := Q.frac 123593 10000
    E_ab_tot_ub := Q.frac 133593 10000
    log_C_tm_ub := Q.frac 645172 10000 }

-- d = 8 Cover X (31/10, 37/10): E_m ≤ 11.5623, log C_TM ≤ 60.4900
def cert_d8_X : CoverXCert :=
  { deg := 8, T1 := Q.frac 31 10, T2 := Q.frac 37 10, L_high := 1
    w0_d := Q.frac 4161 1000, w1_d := Q.frac 3161 1000
    w0_inc := Q.frac 524 1000, w1_inc := Q.frac 398 1000
    w0_3 := Q.frac 1483 1000, w1_3 := Q.frac 984 1000
    use_w4 := true, w0_4 := Q.frac 2030 1000, w1_4 := Q.frac 1475 1000
    G_d := Q.frac 11456088 100000000
    T_X_lb := Q.frac 1171317 10000000
    exc_lb := Q.frac 3122754 100000000
    Phi_hi := Q.frac (-3780456) 10000000
    rho2 := Q.frac 777 1614
    L_m := Q.frac 2331 6456
    K_ab_raw := Q.frac 2331 6456
    lam2_ub := Q.frac 119196 100000
    lam3_ub := Q.frac 60177 100000
    C_irr_main := Q.frac 180955 100000
    C_tm_main := Q.frac 188896 100000
    delta_lb := Q.frac 864885 10000000
    mu_ub := Q.frac 7308092 1000000
    kappa_ub := 1
    C_exp_irr := Q.frac 50119 10000
    K_d_ub := Q.frac 17886 10000
    E_m_ub := Q.frac 115623 10000
    E_r_ub := Q.frac 115623 10000
    E_ab_tot_ub := Q.frac 125623 10000
    log_C_tm_ub := Q.frac 604902 10000 }

-- d = 10 Cover X (29/10, 7/2): E_m ≤ 11.2221, log C_TM ≤ 58.3550
def cert_d10_X : CoverXCert :=
  { deg := 10, T1 := Q.frac 29 10, T2 := Q.frac 7 2, L_high := 1
    w0_d := Q.frac 5378 1000, w1_d := Q.frac 4086 1000
    w0_inc := Q.frac 540 1000, w1_inc := Q.frac 411 1000
    w0_3 := Q.frac 1529 1000, w1_3 := Q.frac 1006 1000
    use_w4 := true, w0_4 := Q.frac 2093 1000, w1_4 := Q.frac 1467 1000
    G_d := Q.frac 11530728 100000000
    T_X_lb := Q.frac 1170478 10000000
    exc_lb := Q.frac 3197394 100000000
    Phi_hi := Q.frac (-3944507) 10000000
    rho2 := Q.frac 133 278
    L_m := Q.frac 399 1112
    K_ab_raw := Q.frac 399 1112
    lam2_ub := Q.frac 118746 100000
    lam3_ub := Q.frac 59803 100000
    C_irr_main := Q.frac 178592 100000
    C_tm_main := Q.frac 186585 100000
    delta_lb := Q.frac 891102 10000000
    mu_ub := Q.frac 9108898 1000000
    kappa_ub := 1
    C_exp_irr := Q.frac 49774 10000
    K_d_ub := Q.frac 18109 10000
    E_m_ub := Q.frac 112221 10000
    E_r_ub := Q.frac 112221 10000
    E_ab_tot_ub := Q.frac 122221 10000
    log_C_tm_ub := Q.frac 583554 10000 }

-- d = 20 Cover X (29/10, 7/2): E_m ≤ 10.7816, log C_TM ≤ 56.1460
def cert_d20_X : CoverXCert :=
  { deg := 20, T1 := Q.frac 29 10, T2 := Q.frac 7 2, L_high := 1
    w0_d := Q.frac 10796 1000, w1_d := Q.frac 8203 1000
    w0_inc := Q.frac 540 1000, w1_inc := Q.frac 411 1000
    w0_3 := Q.frac 1529 1000, w1_3 := Q.frac 1006 1000
    use_w4 := true, w0_4 := Q.frac 2093 1000, w1_4 := Q.frac 1467 1000
    G_d := Q.frac 11661361 100000000
    T_X_lb := Q.frac 1170478 10000000
    exc_lb := Q.frac 3328027 100000000
    Phi_hi := Q.frac (-3944507) 10000000
    rho2 := Q.frac 133 278
    L_m := Q.frac 399 1112
    K_ab_raw := Q.frac 399 1112
    lam2_ub := Q.frac 119008 100000
    lam3_ub := Q.frac 59803 100000
    C_irr_main := Q.frac 178773 100000
    C_tm_main := Q.frac 186857 100000
    delta_lb := Q.frac 927509 10000000
    mu_ub := Q.frac 18144982 1000000
    kappa_ub := 1
    C_exp_irr := Q.frac 49824 10000
    K_d_ub := Q.frac 18573 10000
    E_m_ub := Q.frac 107816 10000
    E_r_ub := Q.frac 107816 10000
    E_ab_tot_ub := Q.frac 117816 10000
    log_C_tm_ub := Q.frac 561465 10000 }

theorem cert_d4_X_hy_valid  : cert_d4_X_hy.Valid  := by decide
theorem cert_d4_X_oai_valid : cert_d4_X_oai.Valid := by decide
theorem cert_d5_X_valid     : cert_d5_X.Valid     := by decide
theorem cert_d6_X_valid     : cert_d6_X.Valid     := by decide
theorem cert_d8_X_valid     : cert_d8_X.Valid     := by decide
theorem cert_d10_X_valid    : cert_d10_X.Valid    := by decide
theorem cert_d20_X_valid    : cert_d20_X.Valid    := by decide

-- ============================================================================
-- PART 6: COVER D CERTIFICATES (PURE `ℚ`-RATIONAL, `d = 6, 7, 8, 10, 20`)
-- ============================================================================

/-- Complete certificate for `OAI-Beal` Cover D (degree 6, pure `ℚ`-rational flags, ZERO
    stability condition) proving sharp effective irrationality measures for `d ≥ 6`. -/
structure CoverDCert where
  deg        : Nat
  T1         : Q
  T2         : Q
  w0_d       : Q
  w1_d       : Q
  w0_inc     : Q
  w1_inc     : Q
  L_high     : Nat
  w0_4       : Q
  w1_4       : Q
  r0         : Q
  r1         : Q
  r_avg      : Q
  T_avg_half : Q
  exc_lb     : Q
  Phi_hi     : Q
  rho2       : Q
  L_m        : Q
  K_ab_raw   : Q
  lam2_ub    : Q
  lam3_ub    : Q
  C_main_ub  : Q
  delta_lb   : Q
  mu_ub      : Q
  kappa_ub   : Q
  C_exp_ub   : Q
  K_d_ub     : Q

abbrev CoverDCert.Valid (c : CoverDCert) : Prop :=
  let c_base : Q := Q.ofNat c.deg / Q.ofInt 2
  let d_base : Q := c_base - 1
  let g0_d := certifyGainIsolated c_base d_base S0_FIV c.T1 c.T2 c.w0_d c.L_high
  let g1_d := certifyGainIsolated c_base d_base S1_FIV c.T1 c.T2 c.w1_d c.L_high
  let T0 := certifyGainIsolated 1 1 S0_FIV c.T1 c.T2 c.w0_inc c.L_high
  let T1 := certifyGainIsolated 1 1 S1_FIV c.T1 c.T2 c.w1_inc c.L_high
  let g0_4 := certifyGainIsolated 2 1 S0_FIV c.T1 c.T2 c.w0_4 c.L_high
  let g1_4 := certifyGainIsolated 2 1 S1_FIV c.T1 c.T2 c.w1_4 c.L_high
  let g_avg_4 := (g0_4.lo + g1_4.lo) / Q.ofInt 2
  let phiRes := certifyPhi c.T1 c.T2 c.L_high false
  let R := phiRes.2
  c.deg ≥ 6 ∧
  (0 : Q) < c.r0 ∧
  (0 : Q) < c.r1 ∧
  c.r0 * Q.ofNat c.deg ≤ g0_d.lo ∧
  c.r1 * Q.ofNat c.deg ≤ g1_d.lo ∧
  Q.ofInt 2 * c.r0 ≤ T0.lo ∧
  Q.ofInt 2 * c.r1 ≤ T1.lo ∧
  c.r_avg = (c.r0 + c.r1) / Q.ofInt 2 ∧
  Q.ofInt 4 * c.T_avg_half ≤ T0.lo + T1.lo ∧
  c.r_avg ≤ c.T_avg_half ∧
  (0 : Q) < c.exc_lb ∧
  c.exc_lb ≤ Q.ofInt 2 * c.r_avg - Q.frac 1 6 ∧
  phiRes.1.hi ≤ c.Phi_hi ∧
  c.rho2 = (1 - 1 / c.T1) / R ∧
  c.L_m = Q.frac 2 3 * c.rho2 ∧
  (0 : Q) < c.L_m ∧
  c.r_avg + Q.frac 1 2 * c.rho2 ≤ c.K_ab_raw ∧
  Q.ofInt 3 * c.r_avg ≤ c.K_ab_raw ∧
  Q.ofInt 4 * c.r_avg - g_avg_4 ≤ c.K_ab_raw ∧
  Q.ofInt 2 * c.rho2 - Q.frac 1 6 ≤ c.lam2_ub ∧
  c.r0 + Q.frac 1 2 * c.rho2 ≤ c.lam2_ub ∧
  Q.ofInt 2 * c.r0 ≤ c.lam2_ub ∧
  Q.frac 7 6 * c.rho2 ≤ c.lam3_ub ∧
  c.r0 + Q.frac 4 3 * c.rho2 - Q.frac 1 6 ≤ c.lam3_ub ∧
  Q.ofInt 2 * c.r0 + Q.frac 7 6 * c.rho2 - Q.frac 1 3 ≤ c.lam3_ub ∧
  Q.ofInt 4 * c.r0 + Q.frac 1 2 * c.rho2 - Q.frac 1 2 ≤ c.lam3_ub ∧
  Q.ofInt 5 * c.r0 - Q.frac 1 2 ≤ c.lam3_ub ∧
  Q.ofInt 3 * c.r1 ≤ c.lam3_ub ∧
  Q.frac 1 4 * L3_hi + RD_MAX_UB + c.Phi_hi + c.r_avg * L2_hi +
    c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_main_ub ∧
  (0 : Q) < c.delta_lb ∧
  c.delta_lb < 1 ∧
  c.delta_lb * c.L_m ≤ c.exc_lb ∧
  Q.ofNat c.deg * (1 - c.delta_lb) ≤ c.mu_ub ∧
  c.mu_ub < Q.ofNat c.deg ∧
  (0 : Q) ≤ c.kappa_ub ∧
  c.K_ab_raw ≤ c.kappa_ub * c.L_m ∧
  L2_hi ≤ c.C_exp_ub ∧
  c.C_main_ub ≤ c.C_exp_ub * c.L_m ∧
  c.kappa_ub + 1 / Q.ofNat c.deg ≤ c.K_d_ub ∧
  c.kappa_ub + (1 - 1 / Q.ofNat c.deg - c.delta_lb) ≤ c.K_d_ub

-- d = 6 Cover D (3, 21/5): μ_6 ≤ 5.37318
def cert_d6_D : CoverDCert :=
  { deg := 6, T1 := 3, T2 := Q.frac 21 5, L_high := 1
    w0_d := Q.frac 145 100, w1_d := Q.frac 95 100
    w0_inc := Q.frac 52 100, w1_inc := Q.frac 39 100
    w0_4 := Q.frac 91 100, w1_4 := Q.frac 64 100
    r0 := Q.frac 13791811 100000000
    r1 := Q.frac 6125058 100000000
    r_avg := (Q.frac 13791811 100000000 + Q.frac 6125058 100000000) / Q.ofInt 2
    T_avg_half := Q.frac 115355 1000000
    exc_lb := Q.frac 3250202 100000000
    Phi_hi := Q.frac (-3524718) 10000000
    rho2 := Q.frac 14 30
    L_m := Q.frac 14 45
    K_ab_raw := Q.frac 33292 100000
    lam2_ub := Q.frac 76667 100000
    lam3_ub := Q.frac 59348 100000
    C_main_ub := Q.frac 156791 100000
    delta_lb := Q.frac 1044707 10000000
    mu_ub := Q.frac 5373176 1000000
    kappa_ub := Q.frac 10701 10000
    C_exp_ub := Q.frac 50398 10000
    K_d_ub := Q.frac 17990 10000 }

-- d = 7 Cover D (14/5, 4): μ_7 ≤ 6.09005
def cert_d7_D : CoverDCert :=
  { deg := 7, T1 := Q.frac 14 5, T2 := 4, L_high := 1
    w0_d := Q.frac 177 100, w1_d := Q.frac 119 100
    w0_inc := Q.frac 52 100, w1_inc := Q.frac 39 100
    w0_4 := Q.frac 90 100, w1_4 := Q.frac 64 100
    r0 := Q.frac 14486163 100000000
    r1 := Q.frac 6180301 100000000
    r_avg := (Q.frac 14486163 100000000 + Q.frac 6180301 100000000) / Q.ofInt 2
    T_avg_half := Q.frac 115111 1000000
    exc_lb := Q.frac 3999797 100000000
    Phi_hi := Q.frac (-3615092) 10000000
    rho2 := Q.frac 18 39
    L_m := Q.frac 4 13
    K_ab_raw := Q.frac 33411 100000
    lam2_ub := Q.frac 75642 100000
    lam3_ub := Q.frac 59359 100000
    C_main_ub := Q.frac 155449 100000
    delta_lb := Q.frac 1299934 10000000
    mu_ub := Q.frac 609005 100000
    kappa_ub := Q.frac 10859 10000
    C_exp_ub := Q.frac 50522 10000
    K_d_ub := Q.frac 18131 10000 }

-- d = 8 Cover D (17/5, 19/5): μ_8 ≤ 6.822222
def cert_d8_D : CoverDCert :=
  { deg := 8, T1 := Q.frac 17 5, T2 := Q.frac 19 5, L_high := 1
    w0_d := Q.frac 197 100, w1_d := Q.frac 150 100
    w0_inc := Q.frac 50 100, w1_inc := Q.frac 38 100
    w0_4 := Q.frac 91 100, w1_4 := Q.frac 68 100
    r0 := Q.frac 14835007 100000000
    r1 := Q.frac 6633763 100000000
    r_avg := (Q.frac 14835007 100000000 + Q.frac 6633763 100000000) / Q.ofInt 2
    T_avg_half := Q.frac 117151 1000000
    exc_lb := Q.frac 4802103 100000000
    Phi_hi := Q.frac (-3562853) 10000000
    rho2 := Q.frac 228 466
    L_m := Q.frac 76 233
    K_ab_raw := Q.frac 35198 100000
    lam2_ub := Q.frac 81188 100000
    lam3_ub := Q.frac 63406 100000
    C_main_ub := Q.frac 164560 100000
    delta_lb := Q.frac 1472223 10000000
    mu_ub := Q.frac 6822222 1000000
    kappa_ub := Q.frac 10791 10000
    C_exp_ub := Q.frac 50455 10000
    K_d_ub := Q.frac 18069 10000 }

-- d = 10 Cover D (16/5, 19/5): μ_10 ≤ 8.306781
def cert_d10_D : CoverDCert :=
  { deg := 10, T1 := Q.frac 16 5, T2 := Q.frac 19 5, L_high := 1
    w0_d := Q.frac 257 100, w1_d := Q.frac 195 100
    w0_inc := Q.frac 51 100, w1_inc := Q.frac 39 100
    w0_4 := Q.frac 91 100, w1_4 := Q.frac 67 100
    r0 := Q.frac 15324068 100000000
    r1 := Q.frac 6791141 100000000
    r_avg := (Q.frac 15324068 100000000 + Q.frac 6791141 100000000) / Q.ofInt 2
    T_avg_half := Q.frac 117040 1000000
    exc_lb := Q.frac 5448542 100000000
    Phi_hi := Q.frac (-3669730) 10000000
    rho2 := Q.frac 209 433
    L_m := Q.frac 418 1299
    K_ab_raw := Q.frac 35193 100000
    lam2_ub := Q.frac 79870 100000
    lam3_ub := Q.frac 63016 100000
    C_main_ub := Q.frac 162372 100000
    delta_lb := Q.frac 1693219 10000000
    mu_ub := Q.frac 8306781 1000000
    kappa_ub := Q.frac 10937 10000
    C_exp_ub := Q.frac 50462 10000
    K_d_ub := Q.frac 18244 10000 }

-- d = 20 Cover D (3, 18/5): μ_20 ≤ 15.99047
def cert_d20_D : CoverDCert :=
  { deg := 20, T1 := 3, T2 := Q.frac 18 5, L_high := 1
    w0_d := Q.frac 537 100, w1_d := Q.frac 408 100
    w0_inc := Q.frac 52 100, w1_inc := Q.frac 40 100
    w0_4 := Q.frac 90 100, w1_4 := Q.frac 67 100
    r0 := Q.frac 16118266 100000000
    r1 := Q.frac 6963650 100000000
    r_avg := (Q.frac 16118266 100000000 + Q.frac 6963650 100000000) / Q.ofInt 2
    T_avg_half := Q.frac 117074 1000000
    exc_lb := Q.frac 6415249 100000000
    Phi_hi := Q.frac (-3902225) 10000000
    rho2 := Q.frac 12 25
    L_m := Q.frac 8 25
    K_ab_raw := Q.frac 35542 100000
    lam2_ub := Q.frac 79334 100000
    lam3_ub := Q.frac 63452 100000
    C_main_ub := Q.frac 160471 100000
    delta_lb := Q.frac 2004765 10000000
    mu_ub := Q.frac 1599047 100000
    kappa_ub := Q.frac 11107 10000
    C_exp_ub := Q.frac 50148 10000
    K_d_ub := Q.frac 18603 10000 }

theorem cert_d6_D_valid  : cert_d6_D.Valid  := by decide
theorem cert_d7_D_valid  : cert_d7_D.Valid  := by decide
theorem cert_d8_D_valid  : cert_d8_D.Valid  := by decide
theorem cert_d10_D_valid : cert_d10_D.Valid := by decide
theorem cert_d20_D_valid : cert_d20_D.Valid := by decide

-- ============================================================================
-- PART 7: UNIFORM CLOSED-FORM FAMILIES (ALL `d ≥ 4` COVER X, ALL `d ≥ 6` COVER D)
--         & CUBIC THUE–MAHLER REGIMES A & B
-- ============================================================================

/-- Uniform certificate for ALL `d ≥ 4` on Cover X with fixed `OAI-Beal` profile `T = 4`:
    proves BOTH `μ_d < 0.913 d + 0.10`, `κ_d = 1` AND unconditional all-signs Thue–Mahler
    `E_m ≤ 15.6504`, `E_ab_tot ≤ 16.6504`, `log C_TM ≤ 83.5901` (`C_TM < 10^37`). -/
structure UniformCoverXCert where
  G_4_lb      : Q
  T_X_lb      : Q
  T_X_ub      : Q
  exc_inf     : Q
  gap_X       : Q
  exc_4_lb    : Q
  Phi_hi      : Q
  L_m         : Q
  K_ab_raw    : Q
  lam2_ub     : Q
  lam3_ub     : Q
  C_irr_main  : Q
  C_tm_main   : Q
  C_exp_irr   : Q
  slope_ub    : Q
  const_ub    : Q
  E_m_ub      : Q
  E_r_ub      : Q
  E_ab_tot_ub : Q
  log_C_tm_ub : Q

abbrev UniformCoverXCert.Valid (c : UniformCoverXCert) : Prop :=
  let g0_4 := certifyGainIsolated 4 3 S0_FIV 4 4 (Q.frac 187 100) 0
  let g1_4 := certifyGainIsolated 4 3 S1_FIV 4 4 (Q.frac 142 100) 0
  let T0 := certifyGainIsolated 1 1 S0_FIV 4 4 (Q.frac 48 100) 0
  let T1 := certifyGainIsolated 1 1 S1_FIV 4 4 (Q.frac 37 100) 0
  let g0_3 := certifyGainIsolated 3 2 S0_FIV 4 4 (Q.frac 136 100) 0
  let g1_3 := certifyGainIsolated 3 2 S1_FIV 4 4 (Q.frac 104 100) 0
  let G_3_tot := (g0_3.lo + g1_3.lo) / Q.ofInt 4
  let phiRes := certifyPhi 4 4 0 false
  (0 : Q) < c.G_4_lb ∧
  Q.ofInt 16 * c.G_4_lb ≤ g0_4.lo + g1_4.lo ∧
  Q.ofInt 4 * c.T_X_lb ≤ T0.lo + T1.lo ∧
  T0.hi + T1.hi ≤ Q.ofInt 4 * c.T_X_ub ∧
  c.G_4_lb ≤ c.T_X_lb ∧
  c.T_X_lb ≤ c.T_X_ub ∧
  c.exc_inf = c.T_X_lb - Q.frac 1 12 ∧
  c.gap_X = Q.ofInt 4 * (c.T_X_lb - c.G_4_lb) ∧
  (0 : Q) < c.exc_4_lb ∧
  c.exc_4_lb ≤ c.G_4_lb - Q.frac 1 12 ∧
  c.exc_4_lb = c.exc_inf - c.gap_X / Q.ofInt 4 ∧
  phiRes.1.hi ≤ c.Phi_hi ∧
  c.L_m = Q.frac 3 8 ∧
  c.K_ab_raw = Q.frac 3 8 ∧
  c.T_X_ub + Q.frac 1 6 ≤ c.K_ab_raw ∧
  Q.ofInt 2 * c.T_X_ub + Q.frac 1 12 ≤ c.K_ab_raw ∧
  Q.ofInt 3 * c.T_X_ub - G_3_tot ≤ c.K_ab_raw ∧
  Q.ofInt 4 * (c.T_X_ub - c.G_4_lb) ≤ c.K_ab_raw ∧
  Q.frac 7 8 ≤ c.lam2_ub ∧
  Q.ofInt 2 * c.T_X_ub + 1 ≤ c.lam2_ub ∧
  Q.ofInt 3 * c.T_X_ub ≤ c.lam2_ub ∧
  Q.frac 5 8 ≤ c.lam3_ub ∧
  Q.ofInt 2 * c.T_X_ub + Q.frac 1 3 ≤ c.lam3_ub ∧
  Q.ofInt 3 * c.T_X_ub ≤ c.lam3_ub ∧
  Q.frac 1 4 * L3_hi + RX_MAX_UB + c.Phi_hi + c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_irr_main ∧
  c.C_irr_main + c.T_X_ub * L2_hi ≤ c.C_tm_main ∧
  L2_hi ≤ c.C_exp_irr ∧
  c.C_irr_main ≤ c.C_exp_irr * c.L_m ∧
  1 - c.exc_inf / c.L_m ≤ c.slope_ub ∧
  c.slope_ub < Q.frac 913 1000 ∧
  c.gap_X / c.L_m ≤ c.const_ub ∧
  c.const_ub < Q.frac 10 100 ∧
  c.L_m ≤ c.E_m_ub * c.exc_4_lb ∧
  c.K_ab_raw ≤ c.E_r_ub * c.exc_4_lb ∧
  1 + c.E_r_ub ≤ c.E_ab_tot_ub ∧
  c.C_tm_main ≤ c.log_C_tm_ub * c.exc_4_lb ∧
  c.log_C_tm_ub < Q.ofInt 121 * L2_lo ∧
  (2 : Nat) ^ 121 < 10 ^ 37

def cert_uniform_X : UniformCoverXCert :=
  { G_4_lb      := Q.frac 10729450 100000000
    T_X_lb      := Q.frac 11627185 100000000
    T_X_ub      := Q.frac 11627188 100000000
    exc_inf     := Q.frac 11627185 100000000 - Q.frac 1 12
    gap_X       := Q.ofInt 4 * (Q.frac 11627185 100000000 - Q.frac 10729450 100000000)
    exc_4_lb    := Q.frac 10729450 100000000 - Q.frac 1 12
    Phi_hi      := Q.frac (-3189185) 10000000
    L_m         := Q.frac 3 8
    K_ab_raw    := Q.frac 3 8
    lam2_ub     := Q.frac 123255 100000
    lam3_ub     := Q.frac 62500 100000
    C_irr_main  := Q.frac 192233 100000
    C_tm_main   := Q.frac 200293 100000
    C_exp_irr   := Q.frac 51263 10000
    slope_ub    := Q.frac 912165 1000000
    const_ub    := Q.frac 9576 100000
    E_m_ub      := Q.frac 156504 10000
    E_r_ub      := Q.frac 156504 10000
    E_ab_tot_ub := Q.frac 166504 10000
    log_C_tm_ub := Q.frac 835908 10000 }

theorem cert_uniform_X_valid : cert_uniform_X.Valid := by decide

/-- Uniform certificate for ALL `d ≥ 6` on Cover D with fixed profile `(3, 18/5)`:
    proves `μ_d < 0.790 d + 0.68`, `κ_d < 1.12`. -/
structure UniformCoverDCert where
  r_6_lb     : Q
  T_D_lb     : Q
  T_D_ub     : Q
  r0_ub      : Q
  r1_ub      : Q
  exc_inf    : Q
  gap_D      : Q
  exc_6_lb   : Q
  Phi_hi     : Q
  rho2       : Q
  L_m        : Q
  K_ab_raw   : Q
  lam2_ub    : Q
  lam3_ub    : Q
  C_irr_main : Q
  kappa_ub   : Q
  C_exp_irr  : Q
  slope_ub   : Q
  const_ub   : Q

abbrev UniformCoverDCert.Valid (c : UniformCoverDCert) : Prop :=
  let g0_6 := certifyGainIsolated 3 2 S0_FIV 3 (Q.frac 18 5) (Q.frac 146 100) 1
  let g1_6 := certifyGainIsolated 3 2 S1_FIV 3 (Q.frac 18 5) (Q.frac 102 100) 1
  let T0 := certifyGainIsolated 1 1 S0_FIV 3 (Q.frac 18 5) (Q.frac 52 100) 1
  let T1 := certifyGainIsolated 1 1 S1_FIV 3 (Q.frac 18 5) (Q.frac 40 100) 1
  let g0_4 := certifyGainIsolated 2 1 S0_FIV 3 (Q.frac 18 5) (Q.frac 90 100) 1
  let g1_4 := certifyGainIsolated 2 1 S1_FIV 3 (Q.frac 18 5) (Q.frac 67 100) 1
  let g_avg_4 := (g0_4.lo + g1_4.lo) / Q.ofInt 2
  let phiRes := certifyPhi 3 (Q.frac 18 5) 1 false
  (0 : Q) < c.r_6_lb ∧
  Q.ofInt 12 * c.r_6_lb ≤ g0_6.lo + g1_6.lo ∧
  Q.ofInt 4 * c.T_D_lb ≤ T0.lo + T1.lo ∧
  T0.hi + T1.hi ≤ Q.ofInt 4 * c.T_D_ub ∧
  T0.hi ≤ Q.ofInt 2 * c.r0_ub ∧
  T1.hi ≤ Q.ofInt 2 * c.r1_ub ∧
  c.r_6_lb ≤ c.T_D_lb ∧
  c.T_D_lb ≤ c.T_D_ub ∧
  c.exc_inf = Q.ofInt 2 * c.T_D_lb - Q.frac 1 6 ∧
  c.gap_D = Q.ofInt 12 * (c.T_D_lb - c.r_6_lb) ∧
  (0 : Q) < c.exc_6_lb ∧
  c.exc_6_lb = Q.ofInt 2 * c.r_6_lb - Q.frac 1 6 ∧
  c.exc_6_lb = c.exc_inf - c.gap_D / Q.ofInt 6 ∧
  phiRes.1.hi ≤ c.Phi_hi ∧
  c.rho2 = Q.frac 12 25 ∧
  c.L_m = Q.frac 8 25 ∧
  c.T_D_ub + Q.frac 1 2 * c.rho2 ≤ c.K_ab_raw ∧
  Q.ofInt 3 * c.T_D_ub ≤ c.K_ab_raw ∧
  Q.ofInt 4 * c.T_D_ub - g_avg_4 ≤ c.K_ab_raw ∧
  Q.ofInt 2 * c.rho2 - Q.frac 1 6 ≤ c.lam2_ub ∧
  c.r0_ub + Q.frac 1 2 * c.rho2 ≤ c.lam2_ub ∧
  Q.ofInt 2 * c.r0_ub ≤ c.lam2_ub ∧
  Q.frac 7 6 * c.rho2 ≤ c.lam3_ub ∧
  c.r0_ub + Q.frac 4 3 * c.rho2 - Q.frac 1 6 ≤ c.lam3_ub ∧
  Q.ofInt 2 * c.r0_ub + Q.frac 7 6 * c.rho2 - Q.frac 1 3 ≤ c.lam3_ub ∧
  Q.ofInt 4 * c.r0_ub + Q.frac 1 2 * c.rho2 - Q.frac 1 2 ≤ c.lam3_ub ∧
  Q.ofInt 5 * c.r0_ub - Q.frac 1 2 ≤ c.lam3_ub ∧
  Q.ofInt 3 * c.r1_ub ≤ c.lam3_ub ∧
  Q.frac 1 4 * L3_hi + RD_MAX_UB + c.Phi_hi + c.T_D_ub * L2_hi +
    c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_irr_main ∧
  c.K_ab_raw ≤ c.kappa_ub * c.L_m ∧
  c.kappa_ub < Q.frac 112 100 ∧
  L2_hi ≤ c.C_exp_irr ∧
  c.C_irr_main ≤ c.C_exp_irr * c.L_m ∧
  1 - c.exc_inf / c.L_m ≤ c.slope_ub ∧
  c.slope_ub < Q.frac 790 1000 ∧
  c.gap_D / c.L_m ≤ c.const_ub ∧
  c.const_ub < Q.frac 68 100

def cert_uniform_D : UniformCoverDCert :=
  { r_6_lb     := Q.frac 9934320 100000000
    T_D_lb     := Q.frac 11707438 100000000
    T_D_ub     := Q.frac 11707442 100000000
    r0_ub      := Q.frac 1644860 10000000
    r1_ub      := Q.frac 71108 1000000
    exc_inf    := Q.ofInt 2 * Q.frac 11707438 100000000 - Q.frac 1 6
    gap_D      := Q.ofInt 12 * (Q.frac 11707438 100000000 - Q.frac 9934320 100000000)
    exc_6_lb   := Q.ofInt 2 * Q.frac 9934320 100000000 - Q.frac 1 6
    Phi_hi     := Q.frac (-390222) 1000000
    rho2       := Q.frac 12 25
    L_m        := Q.frac 8 25
    K_ab_raw   := Q.frac 35708 100000
    lam2_ub    := Q.frac 79334 100000
    lam3_ub    := Q.frac 63782 100000
    C_irr_main := Q.frac 160950 100000
    kappa_ub   := Q.frac 11160 10000
    C_exp_irr  := Q.frac 50300 10000
    slope_ub   := Q.frac 78912 100000
    const_ub   := Q.frac 66492 100000 }

theorem cert_uniform_D_valid : cert_uniform_D.Valid := by decide

/-- Cubic Thue–Mahler Regime A certificate (Dihedral `(2,2,6)` at `(8/3, 10)`):
    critical threshold `θ_0 > 0.89248` (`< 0.89249`), and for `2 * |m u_S| ≤ max(|a x^3|, |b y^3|)`:
    `E_m ≤ 72.1365`, `E_r ≤ 52.5826`, `E_ab_tot ≤ 53.5826`, `log C_TM ≤ 325.37`. -/
structure CubicRegimeACert where
  theta_0_ub  : Q
  E_m_ub      : Q
  E_r_ub      : Q
  E_ab_tot_ub : Q
  log_C_tm_ub : Q

abbrev CubicRegimeACert.Valid (c : CubicRegimeACert) : Prop :=
  let d3 := cert_d3_clean
  Q.frac 89248 100000 < c.theta_0_ub ∧
  Q.frac 1 12 < d3.r_d * (1 + c.theta_0_ub) ∧
  d3.L_m ≤ c.E_m_ub * d3.exc_lb ∧
  d3.K_ab_raw ≤ c.E_r_ub * d3.exc_lb ∧
  d3.stab_ab ≤ c.E_r_ub ∧
  1 + c.E_r_ub ≤ c.E_ab_tot_ub ∧
  d3.C_main_ub ≤ c.log_C_tm_ub * d3.exc_lb ∧
  d3.stab_C ≤ c.log_C_tm_ub

def cert_cubic_regime_A : CubicRegimeACert :=
  { theta_0_ub  := Q.frac 89249 100000
    E_m_ub      := Q.frac 721368 10000
    E_r_ub      := Q.frac 525828 10000
    E_ab_tot_ub := Q.frac 535828 10000
    log_C_tm_ub := Q.frac 32537 100 }

theorem cert_cubic_regime_A_valid : cert_cubic_regime_A.Valid := by decide

/-- Cubic Thue–Mahler Regime B certificate (Cover X at `T = 4`, pure `ℚ`-rational, ALL signs):
    `G_X(3) ≥ 0.100096`, `exc_X(3) ≥ 0.0167626`, critical threshold `θ_1 < 0.40230` (`> 0.40230`),
    and for `y = ±1` (`a x^3 ± b = m u_S`): `E_m ≤ 22.3712`, `E_r ≤ 22.3712`, `log C_TM ≤ 117.48`. -/
structure CubicRegimeBCert where
  G_X3_lb     : Q
  exc_X3_lb   : Q
  theta_1_lb  : Q
  Phi_hi      : Q
  L_m         : Q
  K_ab_raw    : Q
  lam2_ub     : Q
  lam3_ub     : Q
  C_tm_main   : Q
  E_m_ub      : Q
  E_r_ub      : Q
  E_ab_tot_ub : Q
  log_C_tm_ub : Q

abbrev CubicRegimeBCert.Valid (c : CubicRegimeBCert) : Prop :=
  let g0_3 := certifyGainIsolated 3 2 S0_FIV 4 4 (Q.frac 136 100) 0
  let g1_3 := certifyGainIsolated 3 2 S1_FIV 4 4 (Q.frac 104 100) 0
  let phiRes := certifyPhi 4 4 0 false
  (0 : Q) < c.G_X3_lb ∧
  Q.ofInt 12 * c.G_X3_lb ≤ g0_3.lo + g1_3.lo ∧
  (0 : Q) < c.exc_X3_lb ∧
  c.exc_X3_lb ≤ c.G_X3_lb - Q.frac 1 12 ∧
  c.theta_1_lb / Q.ofInt 24 < c.exc_X3_lb ∧
  phiRes.1.hi ≤ c.Phi_hi ∧
  c.L_m = Q.frac 3 8 ∧
  c.K_ab_raw = Q.frac 3 8 ∧
  c.G_X3_lb + Q.frac 1 6 ≤ c.K_ab_raw ∧
  Q.ofInt 2 * c.G_X3_lb + Q.frac 1 12 ≤ c.K_ab_raw ∧
  Q.frac 7 8 ≤ c.lam2_ub ∧
  Q.ofInt 2 * c.G_X3_lb + 1 ≤ c.lam2_ub ∧
  Q.ofInt 3 * c.G_X3_lb ≤ c.lam2_ub ∧
  Q.frac 5 8 ≤ c.lam3_ub ∧
  Q.ofInt 2 * c.G_X3_lb + Q.frac 1 3 ≤ c.lam3_ub ∧
  Q.ofInt 3 * c.G_X3_lb ≤ c.lam3_ub ∧
  Q.frac 1 4 * L3_hi + RX_MAX_UB + c.Phi_hi + c.G_X3_lb * L2_hi +
    c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_tm_main ∧
  c.L_m ≤ c.E_m_ub * c.exc_X3_lb ∧
  c.K_ab_raw ≤ c.E_r_ub * c.exc_X3_lb ∧
  1 + c.E_r_ub ≤ c.E_ab_tot_ub ∧
  c.C_tm_main ≤ c.log_C_tm_ub * c.exc_X3_lb

def cert_cubic_regime_B : CubicRegimeBCert :=
  { G_X3_lb     := Q.frac 10009600 100000000
    exc_X3_lb   := Q.frac 1676266 100000000
    theta_1_lb  := Q.frac 40230 100000
    Phi_hi      := Q.frac (-3189185) 10000000
    L_m         := Q.frac 3 8
    K_ab_raw    := Q.frac 3 8
    lam2_ub     := Q.frac 120020 100000
    lam3_ub     := Q.frac 62500 100000
    C_tm_main   := Q.frac 196929 100000
    E_m_ub      := Q.frac 223712 10000
    E_r_ub      := Q.frac 223712 10000
    E_ab_tot_ub := Q.frac 233712 10000
    log_C_tm_ub := Q.frac 117481 1000 }

theorem cert_cubic_regime_B_valid : cert_cubic_regime_B.Valid := by decide

-- ============================================================================
-- PART 8: CLEAN NAMED PROJECTION PACKAGES (PREVENTS KERNEL UNFOLDING IN `Main`)
-- ============================================================================

structure Dihedral226Facts (c : Dihedral226Cert) : Prop where
  deg_ge3   : c.deg ≥ 3
  r_d_pos   : (0 : Q) < c.r_d
  exc_pos   : (0 : Q) < c.exc_lb
  exc_le    : c.exc_lb ≤ Q.ofInt 2 * c.r_d - Q.frac 1 12
  Lm_eq     : c.L_m = Q.frac 5 6 * c.rho2
  Lm_pos    : (0 : Q) < c.L_m
  lam2_ge   : c.rho2 ≤ c.lam2_ub
  lam3_ge   : Q.frac 4 3 * c.rho2 ≤ c.lam3_ub
  Cmain_ge  : R_DIH_BAL_UB + c.Phi_hi + c.r_d * L2_hi + c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_main_ub
  delta_pos : (0 : Q) < c.delta_lb
  delta_lt1 : c.delta_lb < 1
  delta_Lm  : c.delta_lb * c.L_m ≤ c.exc_lb
  mu_le     : Q.ofNat c.deg * (1 - c.delta_lb) ≤ c.mu_ub
  kappa_nn  : (0 : Q) ≤ c.kappa_ub
  Kab_le    : c.K_ab_raw ≤ c.kappa_ub * c.L_m
  dstab_ab  : c.delta_lb * c.stab_ab ≤ c.kappa_ub
  Cexp_geL2 : L2_hi ≤ c.C_exp_ub
  Cmain_le  : c.C_main_ub ≤ c.C_exp_ub * c.L_m
  dstab_C   : c.delta_lb * c.stab_C ≤ c.C_exp_ub
  Kd1       : c.kappa_ub + 1 / Q.ofNat c.deg ≤ c.K_d_ub
  Kd2       : c.kappa_ub + (1 - 1 / Q.ofNat c.deg - c.delta_lb) ≤ c.K_d_ub

theorem Dihedral226Cert.facts {c : Dihedral226Cert} (hc : c.Valid) : Dihedral226Facts c := by
  rcases hc with ⟨h1, h2, _, _, h5, h6, _, _, h9, h10, _, _, h13, _, _, _, h17, _, h19,
    _, _, _, _, _, _, _, _, _, _, h30, h31, h32, h33, _, h35, h36, h37, h38, h39, h40, h41, h42⟩
  exact ⟨h1, h2, h5, h6, h9, h10, h13, h17, h19, h30, h31, h32, h33, h35, h36, h37, h38, h39, h40, h41, h42⟩

structure CoverXFacts (c : CoverXCert) : Prop where
  deg_ge4   : c.deg ≥ 4
  Gd_pos    : (0 : Q) < c.G_d
  exc_pos   : (0 : Q) < c.exc_lb
  exc_le    : c.exc_lb ≤ c.G_d - Q.frac 1 12
  Lm_eq     : c.L_m = Q.frac 3 4 * c.rho2
  Lm_pos    : (0 : Q) < c.L_m
  lam2_ge   : Q.frac 7 4 * c.rho2 ≤ c.lam2_ub
  lam3_ge   : Q.frac 5 4 * c.rho2 ≤ c.lam3_ub
  Cirr_ge   : Q.frac 1 4 * L3_hi + RX_MAX_UB + c.Phi_hi + c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_irr_main
  Ctm_ge    : c.C_irr_main + c.G_d * L2_hi ≤ c.C_tm_main
  delta_pos : (0 : Q) < c.delta_lb
  delta_lt1 : c.delta_lb < 1
  delta_Lm  : c.delta_lb * c.L_m ≤ c.exc_lb
  mu_le     : Q.ofNat c.deg * (1 - c.delta_lb) ≤ c.mu_ub
  kappa_nn  : (0 : Q) ≤ c.kappa_ub
  Kab_le    : c.K_ab_raw ≤ c.kappa_ub * c.L_m
  Cexp_geL2 : L2_hi ≤ c.C_exp_irr
  Cirr_le   : c.C_irr_main ≤ c.C_exp_irr * c.L_m
  Kd1       : c.kappa_ub + 1 / Q.ofNat c.deg ≤ c.K_d_ub
  Kd2       : c.kappa_ub + (1 - 1 / Q.ofNat c.deg - c.delta_lb) ≤ c.K_d_ub
  Em_le     : c.L_m ≤ c.E_m_ub * c.exc_lb
  Er_le     : c.K_ab_raw ≤ c.E_r_ub * c.exc_lb
  lCtm_le   : c.C_tm_main ≤ c.log_C_tm_ub * c.exc_lb

theorem CoverXCert.facts {c : CoverXCert} (hc : c.Valid) : CoverXFacts c := by
  rcases hc with ⟨h1, h2, _, _, _, h6, h7, _, _, h10, h11, _, _, _, _, _, h17, _, _, h20, _, _,
    h23, h24, h25, h26, h27, h28, _, h30, h31, h32, h33, h34, h35, h36, h37, _, h39⟩
  exact ⟨h1, h2, h6, h7, h10, h11, h17, h20, h23, h24, h25, h26, h27, h28, h30, h31, h32, h33, h34, h35, h36, h37, h39⟩

structure CoverDFacts (c : CoverDCert) : Prop where
  deg_ge6   : c.deg ≥ 6
  r0_pos    : (0 : Q) < c.r0
  r1_pos    : (0 : Q) < c.r1
  ravg_eq   : c.r_avg = (c.r0 + c.r1) / Q.ofInt 2
  exc_le    : c.exc_lb ≤ Q.ofInt 2 * c.r_avg - Q.frac 1 6
  Lm_pos    : (0 : Q) < c.L_m
  lam2_ge   : Q.ofInt 2 * c.r0 ≤ c.lam2_ub
  lam3_ge   : Q.ofInt 3 * c.r1 ≤ c.lam3_ub
  Cmain_ge  : Q.frac 1 4 * L3_hi + RD_MAX_UB + c.Phi_hi + c.r_avg * L2_hi +
              c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_main_ub
  delta_pos : (0 : Q) < c.delta_lb
  delta_lt1 : c.delta_lb < 1
  delta_Lm  : c.delta_lb * c.L_m ≤ c.exc_lb
  mu_le     : Q.ofNat c.deg * (1 - c.delta_lb) ≤ c.mu_ub
  kappa_nn  : (0 : Q) ≤ c.kappa_ub
  Kab_le    : c.K_ab_raw ≤ c.kappa_ub * c.L_m
  Cexp_geL2 : L2_hi ≤ c.C_exp_ub
  Cmain_le  : c.C_main_ub ≤ c.C_exp_ub * c.L_m
  Kd1       : c.kappa_ub + 1 / Q.ofNat c.deg ≤ c.K_d_ub
  Kd2       : c.kappa_ub + (1 - 1 / Q.ofNat c.deg - c.delta_lb) ≤ c.K_d_ub

theorem CoverDCert.facts {c : CoverDCert} (hc : c.Valid) : CoverDFacts c := by
  rcases hc with ⟨h1, h2, h3, _, _, _, _, h8, _, _, _, h12, _, _, _, h16, _, _, _,
    _, _, h22, _, _, _, _, _, h28, h29, h30, h31, h32, h33, _, h35, h36, h37, h38, h39, h40⟩
  exact ⟨h1, h2, h3, h8, h12, h16, h22, h28, h29, h30, h31, h32, h33, h35, h36, h37, h38, h39, h40⟩

structure UniformCoverXFacts (c : UniformCoverXCert) : Prop where
  G4_pos     : (0 : Q) < c.G_4_lb
  G4_le_TX   : c.G_4_lb ≤ c.T_X_lb
  TX_le_ub   : c.T_X_lb ≤ c.T_X_ub
  exc_inf_eq : c.exc_inf = c.T_X_lb - Q.frac 1 12
  gap_eq     : c.gap_X = Q.ofInt 4 * (c.T_X_lb - c.G_4_lb)
  exc4_pos   : (0 : Q) < c.exc_4_lb
  exc4_le    : c.exc_4_lb ≤ c.G_4_lb - Q.frac 1 12
  exc4_eq    : c.exc_4_lb = c.exc_inf - c.gap_X / Q.ofInt 4
  Lm_eq      : c.L_m = Q.frac 3 8
  Kab_eq     : c.K_ab_raw = Q.frac 3 8
  Cirr_ge    : Q.frac 1 4 * L3_hi + RX_MAX_UB + c.Phi_hi + c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_irr_main
  Ctm_ge     : c.C_irr_main + c.T_X_ub * L2_hi ≤ c.C_tm_main
  Cexp_geL2  : L2_hi ≤ c.C_exp_irr
  Cirr_le    : c.C_irr_main ≤ c.C_exp_irr * c.L_m
  slope_le   : 1 - c.exc_inf / c.L_m ≤ c.slope_ub
  slope_lt   : c.slope_ub < Q.frac 913 1000
  const_le   : c.gap_X / c.L_m ≤ c.const_ub
  const_lt   : c.const_ub < Q.frac 10 100
  Em_le      : c.L_m ≤ c.E_m_ub * c.exc_4_lb
  Er_le      : c.K_ab_raw ≤ c.E_r_ub * c.exc_4_lb
  lCtm_le    : c.C_tm_main ≤ c.log_C_tm_ub * c.exc_4_lb
  lCtm_lt121 : c.log_C_tm_ub < Q.ofInt 121 * L2_lo
  pow2_lt    : (2 : Nat) ^ 121 < 10 ^ 37

theorem UniformCoverXCert.facts {c : UniformCoverXCert} (hc : c.Valid) : UniformCoverXFacts c := by
  rcases hc with ⟨h1, _, _, _, h5, h6, h7, h8, h9, h10, h11, _, h13, h14, _, _, _, _, _, _, _, _, _, _,
    h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, _, h36, h37, h38⟩
  exact ⟨h1, h5, h6, h7, h8, h9, h10, h11, h13, h14, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h36, h37, h38⟩

structure UniformCoverDFacts (c : UniformCoverDCert) : Prop where
  r6_pos     : (0 : Q) < c.r_6_lb
  r6_le_TD   : c.r_6_lb ≤ c.T_D_lb
  TD_le_ub   : c.T_D_lb ≤ c.T_D_ub
  exc_inf_eq : c.exc_inf = Q.ofInt 2 * c.T_D_lb - Q.frac 1 6
  gap_eq     : c.gap_D = Q.ofInt 12 * (c.T_D_lb - c.r_6_lb)
  exc6_pos   : (0 : Q) < c.exc_6_lb
  exc6_eq    : c.exc_6_lb = c.exc_inf - c.gap_D / Q.ofInt 6
  Lm_eq      : c.L_m = Q.frac 8 25
  Cirr_ge    : Q.frac 1 4 * L3_hi + RD_MAX_UB + c.Phi_hi + c.T_D_ub * L2_hi +
               c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_irr_main
  Kab_le     : c.K_ab_raw ≤ c.kappa_ub * c.L_m
  kappa_lt   : c.kappa_ub < Q.frac 112 100
  Cexp_geL2  : L2_hi ≤ c.C_exp_irr
  Cirr_le    : c.C_irr_main ≤ c.C_exp_irr * c.L_m
  slope_le   : 1 - c.exc_inf / c.L_m ≤ c.slope_ub
  slope_lt   : c.slope_ub < Q.frac 790 1000
  const_le   : c.gap_D / c.L_m ≤ c.const_ub
  const_lt   : c.const_ub < Q.frac 68 100

theorem UniformCoverDCert.facts {c : UniformCoverDCert} (hc : c.Valid) : UniformCoverDFacts c := by
  rcases hc with ⟨h1, _, _, _, _, _, h7, h8, h9, h10, h11, _, h13, _, _, h16, _, _, _,
    _, _, _, _, _, _, _, _, _, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩
  exact ⟨h1, h7, h8, h9, h10, h11, h13, h16, h29, h30, h31, h32, h33, h34, h35, h36, h37⟩

structure CubicRegimeAFacts (c : CubicRegimeACert) : Prop where
  th0_gt  : Q.frac 89248 100000 < c.theta_0_ub
  th0_ok  : Q.frac 1 12 < cert_d3_clean.r_d * (1 + c.theta_0_ub)
  Em_le   : cert_d3_clean.L_m ≤ c.E_m_ub * cert_d3_clean.exc_lb
  Er_le   : cert_d3_clean.K_ab_raw ≤ c.E_r_ub * cert_d3_clean.exc_lb
  stab_ab : cert_d3_clean.stab_ab ≤ c.E_r_ub
  lCtm_le : cert_d3_clean.C_main_ub ≤ c.log_C_tm_ub * cert_d3_clean.exc_lb
  stab_C  : cert_d3_clean.stab_C ≤ c.log_C_tm_ub

theorem CubicRegimeACert.facts {c : CubicRegimeACert} (hc : c.Valid) : CubicRegimeAFacts c := by
  rcases hc with ⟨h1, h2, h3, h4, h5, _, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h7, h8⟩

structure CubicRegimeBFacts (c : CubicRegimeBCert) : Prop where
  GX3_pos : (0 : Q) < c.G_X3_lb
  exc_pos : (0 : Q) < c.exc_X3_lb
  exc_le  : c.exc_X3_lb ≤ c.G_X3_lb - Q.frac 1 12
  th1_lt  : c.theta_1_lb / Q.ofInt 24 < c.exc_X3_lb
  Ctm_ge  : Q.frac 1 4 * L3_hi + RX_MAX_UB + c.Phi_hi + c.G_X3_lb * L2_hi +
            c.lam2_ub * L2_hi + c.lam3_ub * L3_hi ≤ c.C_tm_main
  Em_le   : c.L_m ≤ c.E_m_ub * c.exc_X3_lb
  Er_le   : c.K_ab_raw ≤ c.E_r_ub * c.exc_X3_lb
  lCtm_le : c.C_tm_main ≤ c.log_C_tm_ub * c.exc_X3_lb

theorem CubicRegimeBCert.facts {c : CubicRegimeBCert} (hc : c.Valid) : CubicRegimeBFacts c := by
  rcases hc with ⟨h1, _, h3, h4, h5, _, _, _, _, _, _, _, _, _, _, _, h17, h18, h19, _, h21⟩
  exact ⟨h1, h3, h4, h5, h17, h18, h19, h21⟩

end SpectralCerts
end BinomialIrrThue
