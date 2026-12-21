/-
  DiophantineCombATG/IntervalCerts.lean
  100% pure-kernel (`decide`, ZERO `native_decide`, ZERO `sorry`, ZERO axioms)
  `10^12`-scaled `FIV` & exact `Q` certification of EVERY spectral, Archimedean,
  Cover D (`a_D = 2*1_{[1,3)} + 1_{[3,7/2)}`, `a_{D,5} = 2*1_{[1,11/5)} + 1_{[11/5,5)}`),
  and Cover X (`a_X = 2*1_{[1,7/2)} + 1_{[7/2,4)}`) constant in Flagship Family 007
  (`verify_dioph_comb.py` and `paper.tex` Tables 1-4, strictly outward-rounded).
-/
import DiophantineCombATG.AlgebraicGap

namespace DiophantineCombATG
namespace IntervalCerts

-- ============================================================================
-- PART 1: EXACT `FIV` SPECTRAL ENGINE (`fivPhiQ`, `fivGainIsolated`)
-- ============================================================================

/-- Insert `x` into a sorted duplicate-free `List Q`. -/
def insertSortDedupQ (x : Q) : List Q → List Q
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if y < x then y :: insertSortDedupQ x ys
    else y :: ys

def sortDedupQ : List Q → List Q
  | [] => []
  | x :: xs => insertSortDedupQ x (sortDedupQ xs)

/-- Exact `FIV` enclosure of `Phi(a) = (C_P(a) + D_+(a) + ∑_p C_p^0(a)) / (2 R)`,
    together with exact rational `(R, rho2)`, for any `2+1`-layer profile
    `a(z) = 2 * 1_{[1, T1)} + 1_{[T1, T2)}` (`1 < T1 ≤ T2`). -/
def fivPhiQ (T1 T2 : Q) : FIV × Q × Q :=
  let invT1 := Q.inv T1
  let invT2 := Q.inv T2
  let intervals : List (Q × Q × Q) :=
    if T1 < T2 then [(invT1, 1, 2), (invT2, invT1, 1)]
    else [(invT1, 1, 2)]
  let R : Q := intervals.foldl (fun acc iv => acc + iv.2.2 * (iv.2.1 - iv.1)) 0
  let rho2 : Q := (1 - invT1) / R
  -- C_P(a)
  let CP_diag : FIV := intervals.foldl (fun acc iv =>
    let l := iv.1; let h := iv.2.1; let b := iv.2.2
    let term1 := fivSub (fivFEnt h) (fivFEnt l)
    let term2 := fivSub term1 (fivFEnt (h - l))
    let term3 := fivSub term2 (fivScale (h - l) GAMMA0_FIV)
    fivAdd acc (fivScale (Q.frac 1 2 * b * b) term3)) (0, 0)
  let CP : FIV :=
    if T1 < T2 then
      let l_hi := invT1; let h_hi : Q := 1
      let l_lo := invT2; let h_lo := invT1
      let c1 := fivSub (fivFEnt (h_hi - l_lo)) (fivFEnt (l_hi - l_lo))
      let c2 := fivSub c1 (fivFEnt (h_hi - h_lo))
      let cross := fivAdd c2 (fivFEnt (l_hi - h_lo))
      -- b_hi * b_lo / 2 = 2 * 1 / 2 = 1
      fivSub CP_diag cross
    else CP_diag
  -- D_+(a)
  let Dplus : FIV := intervals.foldl (fun acc1 iv1 =>
    intervals.foldl (fun acc2 iv2 =>
      let l1 := iv1.1; let h1 := iv1.2.1; let b1 := iv1.2.2
      let l2 := iv2.1; let h2 := iv2.2.1; let b2 := iv2.2.2
      let t1 := fivSub (fivFEnt (h1 + h2)) (fivFEnt (h1 + l2))
      let t2 := fivSub t1 (fivFEnt (l1 + h2))
      let t3 := fivAdd t2 (fivFEnt (l1 + l2))
      fivAdd acc2 (fivScale (Q.frac 1 4 * b1 * b2) t3)) acc1) (0, 0)
  -- Scalar prime-contact sum ∑_p C_p^0(a) (only primes `p < T2`; for `T2 ≤ 5`, `p ∈ {2, 3, 5, 7}`)
  let contactPrime (p : Nat) (logP : FIV) : FIV :=
    let rec goPow (pk : Nat) (cp : Q) : Nat → Q
      | 0 => cp
      | fuel + 1 =>
        if Q.ofNat pk < T2 then
          let pkQ := Q.ofNat pk
          let cp' := intervals.foldl (fun a1 iv1 =>
            intervals.foldl (fun a2 iv2 =>
              let lo := Q.max iv1.1 (iv2.1 / pkQ)
              let hi := Q.min iv1.2.1 (iv2.2.1 / pkQ)
              if lo < hi then a2 + iv1.2.2 * iv2.2.2 * (hi - lo) else a2) a1) cp
          goPow (pk * p) cp' fuel
        else cp
    let cpVal := goPow p 0 8
    if cpVal.num > 0 then fivScale cpVal logP else (0, 0)
  let C0 : FIV :=
    fivAdd (fivAdd (contactPrime 2 L2_FIV) (contactPrime 3 L3_FIV))
           (fivAdd (contactPrime 5 L5_FIV) (contactPrime 7 L7_FIV))
  let Phi : FIV := fivScale (Q.inv (Q.ofInt 2 * R)) (fivAdd (fivAdd CP Dplus) C0)
  (Phi, R, rho2)

/-- Exact `FIV` enclosure of isolated local gain `g_iso(c, d, S_v; a, w)`
    (`OAI-Height` `lem:E1layers`, `OAI-Beal` `eq:Fisolated`). -/
def fivGainIsolated (c d : Q) (S_fiv : FIV) (T1 T2 w : Q) : FIV :=
  let invT1 := Q.inv T1
  let invT2 := Q.inv T2
  let R : Q := Q.ofInt 2 * (1 - invT1) + (invT1 - invT2)
  if w.num == 0 then
    fivOfQ (Q.min 0 d * (1 - invT1) / R)
  else
    -- Band 1: `[1, T1]`, order 2: `I_2(w*z) = min(w*z, d, 2c - w*z)`
    let raw1 : List Q := [1, T1]
    let addIf1 (cand : Q) (xs : List Q) : List Q :=
      if (1 : Q) < cand && cand < T1 then cand :: xs else xs
    let pts1 := sortDedupQ (addIf1 (c / w) (addIf1 ((Q.ofInt 2 * c - d) / w) (addIf1 (d / w) raw1)))
    let rec sumBand1 : List Q → FIV
      | u0 :: u1 :: rest =>
        let um := (u0 + u1) / Q.ofInt 2
        let v0 := w * um
        let v1 := d
        let v2 := Q.ofInt 2 * c - w * um
        let seg : FIV :=
          if v0 ≤ v1 && v0 ≤ v2 then
            fivScale w (fivLogQ (u1 / u0))
          else if v1 ≤ v0 && v1 ≤ v2 then
            fivOfQ (d * (Q.inv u0 - Q.inv u1))
          else
            fivSub (fivOfQ (Q.ofInt 2 * c * (Q.inv u0 - Q.inv u1)))
                   (fivScale w (fivLogQ (u1 / u0)))
        fivAdd seg (sumBand1 (u1 :: rest))
      | _ => (0, 0)
    -- Band 2: `[T1, T2]`, order 1: `I_1(w*z) = min(w*z/2, c - w*z/2)`
    let band2 : FIV :=
      if T1 < T2 then
        let cand := c / w
        let pts2 := sortDedupQ (if T1 < cand && cand < T2 then [T1, cand, T2] else [T1, T2])
        let rec sumBand2 : List Q → FIV
          | u0 :: u1 :: rest =>
            let um := (u0 + u1) / Q.ofInt 2
            let halfW := Q.frac 1 2 * w
            let seg : FIV :=
              if halfW * um ≤ c - halfW * um then
                fivScale halfW (fivLogQ (u1 / u0))
              else
                fivSub (fivOfQ (c * (Q.inv u0 - Q.inv u1)))
                       (fivScale halfW (fivLogQ (u1 / u0)))
            fivAdd seg (sumBand2 (u1 :: rest))
          | _ => (0, 0)
        sumBand2 pts2
      else (0, 0)
    let total := fivSub (fivAdd (sumBand1 pts1) band2) (fivScale w S_fiv)
    fivScale (Q.inv R) total

-- ============================================================================
-- PART 2: ARCHIMEDEAN CUBIC CERTIFICATES & `OAI-BEAL` CROSS-CHECKS
-- ============================================================================

/-- Exact rational certificate that the unique positive root `Z_Q(y)` of `Z^3 = 3yZ + Q`
    satisfies `Z_Q(y) < z_ub`. -/
abbrev cubicRootUbCert (Qc y_ub z_ub : Q) : Prop :=
  (0 : Q) < z_ub ∧ y_ub < z_ub * z_ub ∧ Q.ofInt 3 * y_ub * z_ub + Qc < z_ub * z_ub * z_ub

def RD_16_FIV  : FIV := fivScale (Q.frac 1 2) (fivLogPos 174 100)
def RD_12_FIV  : FIV := fivScale (Q.frac 1 2) (fivLogPos 187 100)
def RX_1_FIV   : FIV := fivScale (Q.frac 1 2) (fivLogPos 2087 1000)
def RX_LT1_FIV : FIV := fivScale (Q.frac 1 12) (fivLogPos 80 1)

-- Certified rational upper bounds on Archimedean constants (exact `S12`-scaled `Q`s from `FIV`):
def RD_16_UB_Q  : Q := fivHiQ RD_16_FIV
def RD_12_UB_Q  : Q := fivHiQ RD_12_FIV
def RX_1_UB_Q   : Q := fivHiQ RX_1_FIV
def RX_LT1_UB_Q : Q := fivHiQ RX_LT1_FIV

-- `OAI-Beal` benchmark profiles `(2, 5)` and `(4, 4)`:
def PHI_D_OAI_FIV : FIV := (fivPhiQ 2 5).1
def PHI_X_OAI_FIV : FIV := (fivPhiQ 4 4).1
def GX4_S0_OAI_FIV : FIV := fivGainIsolated 4 3 S0_FIV 4 4 (Q.frac 187 100)
def GX4_S1_OAI_FIV : FIV := fivGainIsolated 4 3 S1_FIV 4 4 (Q.frac 142 100)

/-- **Proposition 2.3 — Certified Transcendental, Archimedean, and `OAI-Beal` Benchmark Bounds:**
    100% pure-kernel `decide`. -/
theorem archimedean_and_benchmark_certs :
    -- Transcendental enclosures:
    Q.frac 69314718 100000000 < L2_lo ∧ L2_hi < Q.frac 69314719 100000000 ∧
    Q.frac 109861228 100000000 < L3_lo ∧ L3_hi < Q.frac 109861229 100000000 ∧
    Q.frac 31415926535 10000000000 < PI_lo ∧ PI_hi < Q.frac 31415926536 10000000000 ∧
    -- Cubic root & Archimedean bounds:
    Q.frac 1 36 < Q.pow (Q.frac 303 1000) 3 ∧
    cubicRootUbCert (Q.frac 11 3) (Q.frac 303 1000) (Q.frac 174 100) ∧
    RD_16_UB_Q < Q.frac 276943 1000000 ∧
    Q.frac 1 4 < Q.pow (Q.frac 63 100) 3 ∧
    cubicRootUbCert 3 (Q.frac 63 100) (Q.frac 187 100) ∧
    RD_12_UB_Q < Q.frac 312970 1000000 ∧
    (8 : Q) < Q.pow (Q.frac 28285 10000) 2 ∧
    cubicRootUbCert (Q.frac 28285 10000) 1 (Q.frac 2087 1000) ∧
    RX_1_UB_Q < Q.frac 367864 1000000 ∧
    RX_LT1_UB_Q < Q.frac 365169 1000000 ∧
    -- `OAI-Beal` cross-check benchmarks:
    (fivPhiQ 2 5).2.1 = Q.frac 13 10 ∧
    (fivPhiQ 4 4).2.1 = Q.frac 3 2 ∧
    PHI_D_OAI_FIV.2 < -256040000000 ∧
    PHI_X_OAI_FIV.2 < -318918000000 ∧
    GX4_S0_OAI_FIV.1 > 1157454000000 ∧
    GX4_S1_OAI_FIV.1 > 559256000000 := by decide

-- ============================================================================
-- PART 3: COVER D PROFILE DATA & KERNEL-VERIFIED CONFIGURATIONS (`k = 5..12`)
-- ============================================================================

/-- Complete kernel-certified Cover `D` parameter bundle for any `2+1`-layer profile and order `k ≥ 5`. -/
structure CoverDConfig where
  k : Nat
  T1 : Q
  T2 : Q
  R : Q
  rho2 : Q
  Phi_ub : Q
  RD_ub : Q
  gB_lo : Nat → Q
  gC_lo : Nat → Q
  rB : Q
  rC : Q
  T0_half : Q
  T1_half : Q
  exc : Q
  LA : Q
  L1 : Q
  Mdef : Q
  Kba : Q
  lam3_extra : Q
  d0 : Nat
  hd0 : d0 > 0
  C_tot_ub : Q

/-- Structural validity predicate for `CoverDConfig`, checked by pure-kernel `decide` on every
    profile used in Theorems 1, 2, and 3 (`k ≥ 5`). -/
abbrev CoverDConfig.Valid (cfg : CoverDConfig) : Prop :=
  cfg.k ≥ 5 ∧
  cfg.d0 ≥ 1 ∧
  (0 : Q) < cfg.rho2 ∧ cfg.rho2 ≤ Q.frac 1 2 ∧
  cfg.LA = Q.frac 2 3 * cfg.rho2 ∧
  cfg.L1 = Q.frac 1 2 * cfg.rho2 ∧
  cfg.gB_lo 1 = -cfg.L1 ∧ cfg.gC_lo 1 = -cfg.L1 ∧
  cfg.gB_lo 2 = 0 ∧ cfg.gC_lo 2 = 0 ∧
  (0 : Q) < cfg.rB ∧ cfg.rB < Q.frac 1 6 ∧
  (0 : Q) < cfg.rC ∧ cfg.rC < Q.frac 1 6 ∧
  cfg.rB * Q.ofNat cfg.k ≤ cfg.gB_lo cfg.k ∧
  cfg.rC * Q.ofNat cfg.k ≤ cfg.gC_lo cfg.k ∧
  cfg.rB ≤ cfg.T0_half ∧ cfg.rC ≤ cfg.T1_half ∧
  cfg.exc = cfg.rB + cfg.rC - Q.frac 1 6 ∧
  (0 : Q) < cfg.exc ∧
  (0 : Q) ≤ cfg.Mdef ∧
  cfg.LA ≤ cfg.Kba ∧ cfg.exc + cfg.Mdef ≤ cfg.Kba ∧
  (0 : Q) ≤ cfg.lam3_extra ∧
  -- Nonnegativity of `gB_lo m, gC_lo m` for `3 ≤ m < k`:
  ((List.range cfg.k).all fun m =>
    if m ≥ 3 then decide ((0 : Q) ≤ cfg.gB_lo m) && decide ((0 : Q) ≤ cfg.gC_lo m) else true) = true ∧
  -- `Mdef` dominates `(rB * m - gB_lo m) / (k - m)` and `(rC * m - gC_lo m) / (k - m)` for `1 ≤ m < k`:
  ((List.range cfg.k).all fun m =>
    if m ≥ 1 then
      decide (cfg.rB * Q.ofNat m - cfg.gB_lo m ≤ cfg.Mdef * Q.ofNat (cfg.k - m)) &&
      decide (cfg.rC * Q.ofNat m - cfg.gC_lo m ≤ cfg.Mdef * Q.ofNat (cfg.k - m))
    else true) = true ∧
  -- `lam3_extra` dominates ALL `p = 3` worst-case candidates (Eq. (4.11) of `paper.tex`):
  Q.frac 1 2 * cfg.rho2 ≤ cfg.lam3_extra ∧
  Q.frac 5 6 * cfg.rho2 - Q.frac 1 6 ≤ cfg.lam3_extra ∧
  cfg.gB_lo 1 - (Q.frac 1 6 - Q.frac 4 3 * cfg.rho2) ≤ cfg.lam3_extra ∧
  cfg.gB_lo 2 - (Q.frac 1 3 - Q.frac 7 6 * cfg.rho2) ≤ cfg.lam3_extra ∧
  cfg.gB_lo 3 - (Q.frac 1 2 - Q.frac 1 2 * cfg.rho2) ≤ cfg.lam3_extra ∧
  cfg.gC_lo 1 - (-cfg.rho2) ≤ cfg.lam3_extra ∧
  cfg.gC_lo 2 - (-(Q.frac 1 2 * cfg.rho2)) ≤ cfg.lam3_extra ∧
  Q.ofInt 3 * cfg.rB - Q.frac 1 2 ≤ cfg.lam3_extra ∧
  cfg.rC ≤ cfg.lam3_extra ∧
  cfg.rC * Q.ofNat cfg.k - cfg.gC_lo (cfg.k - 1) ≤ cfg.lam3_extra ∧
  ((List.range cfg.k).all fun m =>
    if m ≥ 4 then decide (cfg.gB_lo m - cfg.gB_lo (m - 3) - Q.frac 1 2 ≤ cfg.lam3_extra) else true) = true ∧
  ((List.range 3).all fun j =>
    decide (cfg.rB * Q.ofNat (cfg.k + j) - cfg.gB_lo (cfg.k + j - 3) - Q.frac 1 2 ≤ cfg.lam3_extra)) = true ∧
  ((List.range cfg.k).all fun m =>
    if m ≥ 3 then decide (cfg.gC_lo m - cfg.gC_lo (m - 1) ≤ cfg.lam3_extra) else true) = true ∧
  -- `C_tot_ub` dominates the exact `Q` sum using `L3_hi` and `logHi (1 + 1/d0)`:
  Q.frac 1 4 * L3_hi + cfg.RD_ub + cfg.Phi_ub + cfg.lam3_extra * L3_hi +
    (Q.frac 1 6 - cfg.rC) * logHi (Q.frac ((cfg.d0 + 1 : Nat) : Int) cfg.d0 cfg.hd0) 5 ≤ cfg.C_tot_ub

-- Rational weight witnesses for universal Cover `D` profile `a_D(3, 7/2)` (`Table 3` of `paper.tex`):
def wB_aD : Nat → Q
  | 3 => Q.frac 464 1000
  | 4 => Q.frac 862 1000
  | 5 => Q.frac 1228 1000
  | 6 => Q.frac 1516 1000
  | 7 => Q.frac 1797 1000
  | 8 => Q.frac 2076 1000
  | 9 => Q.frac 2351 1000
  | 10 => Q.frac 2625 1000
  | 11 => Q.frac 2898 1000
  | 12 => Q.frac 3170 1000
  | _ => 0

def wC_aD : Nat → Q
  | 3 => Q.frac 290 1000
  | 4 => Q.frac 576 1000
  | 5 => Q.frac 789 1000
  | 6 => Q.frac 997 1000
  | 7 => Q.frac 1244 1000
  | 8 => Q.frac 1492 1000
  | 9 => Q.frac 1741 1000
  | 10 => Q.frac 1990 1000
  | 11 => Q.frac 2202 1000
  | 12 => Q.frac 2409 1000
  | _ => 0

-- Precomputed `FIV` spectral values for `a_D(3, 7/2)` (`R = 29/21`, `rho2 = 14/29`):
def PHI_aD_FIV : FIV := (fivPhiQ 3 (Q.frac 7 2)).1
def T0_aD_FIV  : FIV := fivGainIsolated 1 1 S0_FIV 3 (Q.frac 7 2) (Q.frac 536 1000)
def T1_aD_FIV  : FIV := fivGainIsolated 1 1 S1_FIV 3 (Q.frac 7 2) (Q.frac 407 1000)

-- Precomputed `10^12`-scaled `gB_lo(m)` and `gC_lo(m)` for `a_D(3, 7/2)` (`m = 1..12`):
def gB_aD_fiv (m : Nat) : FIV :=
  fivGainIsolated (Q.frac (m : Int) 2) (Q.frac (m : Int) 2 - 1) S0_FIV 3 (Q.frac 7 2) (wB_aD m)
def gC_aD_fiv (m : Nat) : FIV :=
  fivGainIsolated (Q.frac (m : Int) 2) (Q.frac (m : Int) 2 - 1) S1_FIV 3 (Q.frac 7 2) (wC_aD m)

def gB_aD_lo3  : Q := fivLoQ (gB_aD_fiv 3)
def gB_aD_lo4  : Q := fivLoQ (gB_aD_fiv 4)
def gB_aD_lo5  : Q := fivLoQ (gB_aD_fiv 5)
def gB_aD_lo6  : Q := fivLoQ (gB_aD_fiv 6)
def gB_aD_lo7  : Q := fivLoQ (gB_aD_fiv 7)
def gB_aD_lo8  : Q := fivLoQ (gB_aD_fiv 8)
def gB_aD_lo9  : Q := fivLoQ (gB_aD_fiv 9)
def gB_aD_lo10 : Q := fivLoQ (gB_aD_fiv 10)
def gB_aD_lo11 : Q := fivLoQ (gB_aD_fiv 11)
def gB_aD_lo12 : Q := fivLoQ (gB_aD_fiv 12)

def gC_aD_lo3  : Q := fivLoQ (gC_aD_fiv 3)
def gC_aD_lo4  : Q := fivLoQ (gC_aD_fiv 4)
def gC_aD_lo5  : Q := fivLoQ (gC_aD_fiv 5)
def gC_aD_lo6  : Q := fivLoQ (gC_aD_fiv 6)
def gC_aD_lo7  : Q := fivLoQ (gC_aD_fiv 7)
def gC_aD_lo8  : Q := fivLoQ (gC_aD_fiv 8)
def gC_aD_lo9  : Q := fivLoQ (gC_aD_fiv 9)
def gC_aD_lo10 : Q := fivLoQ (gC_aD_fiv 10)
def gC_aD_lo11 : Q := fivLoQ (gC_aD_fiv 11)
def gC_aD_lo12 : Q := fivLoQ (gC_aD_fiv 12)

def gB_aD_fn : Nat → Q
  | 1 => -(Q.frac 7 29)
  | 2 => 0
  | 3 => gB_aD_lo3
  | 4 => gB_aD_lo4
  | 5 => gB_aD_lo5
  | 6 => gB_aD_lo6
  | 7 => gB_aD_lo7
  | 8 => gB_aD_lo8
  | 9 => gB_aD_lo9
  | 10 => gB_aD_lo10
  | 11 => gB_aD_lo11
  | 12 => gB_aD_lo12
  | _ => 0

def gC_aD_fn : Nat → Q
  | 1 => -(Q.frac 7 29)
  | 2 => 0
  | 3 => gC_aD_lo3
  | 4 => gC_aD_lo4
  | 5 => gC_aD_lo5
  | 6 => gC_aD_lo6
  | 7 => gC_aD_lo7
  | 8 => gC_aD_lo8
  | 9 => gC_aD_lo9
  | 10 => gC_aD_lo10
  | 11 => gC_aD_lo11
  | 12 => gC_aD_lo12
  | _ => 0

/-- Build a certified `CoverDConfig` on `a_D(3, 7/2)` for order `k ∈ {6..12}` and `ad ≥ d0`. -/
def mkCfgD_aD (k d0 : Nat) (hd0 : d0 > 0 := by decide) (Mdef_q Ctot_q : Q) : CoverDConfig :=
  let rB_q : Q := ⟨fdivInt (gB_aD_fn k).num (k : Int), S12, S12_pos⟩
  let rC_q : Q := ⟨fdivInt (gC_aD_fn k).num (k : Int), S12, S12_pos⟩
  { k := k
    T1 := 3
    T2 := Q.frac 7 2
    R := Q.frac 29 21
    rho2 := Q.frac 14 29
    Phi_ub := fivHiQ PHI_aD_FIV
    RD_ub := RD_16_UB_Q
    gB_lo := gB_aD_fn
    gC_lo := gC_aD_fn
    rB := rB_q
    rC := rC_q
    T0_half := fivLoQ (fivDivNat T0_aD_FIV 2)
    T1_half := fivLoQ (fivDivNat T1_aD_FIV 2)
    exc := rB_q + rC_q - Q.frac 1 6
    LA := Q.frac 28 87
    L1 := Q.frac 7 29
    Mdef := Mdef_q
    Kba := Q.frac 28 87
    lam3_extra := Q.frac 7 29
    d0 := d0
    hd0 := hd0
    C_tot_ub := Ctot_q }

-- Specific certified configurations for Theorems 1, 2, and 3 (`k = 6..12`):
def cfgD_quad12 : CoverDConfig := mkCfgD_aD 12 100  (by decide) (Q.frac 36353 1000000) (Q.frac 421375 1000000)
def cfgD_quint6 : CoverDConfig := mkCfgD_aD 6  100  (by decide) (Q.frac 76623 1000000) (Q.frac 421473 1000000)
def cfgD_ext6   : CoverDConfig := mkCfgD_aD 6  63   (by decide) (Q.frac 76623 1000000) (Q.frac 422110 1000000)
def cfgD_ext7   : CoverDConfig := mkCfgD_aD 7  127  (by decide) (Q.frac 64856 1000000) (Q.frac 421220 1000000)
def cfgD_ext8   : CoverDConfig := mkCfgD_aD 8  255  (by decide) (Q.frac 56141 1000000) (Q.frac 420790 1000000)
def cfgD_ext9   : CoverDConfig := mkCfgD_aD 9  511  (by decide) (Q.frac 49451 1000000) (Q.frac 420585 1000000)
def cfgD_ext10  : CoverDConfig := mkCfgD_aD 10 1023 (by decide) (Q.frac 44164 1000000) (Q.frac 420485 1000000)
def cfgD_ext11  : CoverDConfig := mkCfgD_aD 11 2047 (by decide) (Q.frac 39885 1000000) (Q.frac 420435 1000000)
def cfgD_ext12  : CoverDConfig := mkCfgD_aD 12 4095 (by decide) (Q.frac 36353 1000000) (Q.frac 420405 1000000)

-- Cover `D` profile `a_{D,5}(11/5, 5)` for Theorem 3 (`k = 5`, `R = 74/55`, `rho2 = 15/37`):
def wB_aD5 : Nat → Q
  | 3 => Q.frac 459 1000
  | 4 => Q.frac 749 1000
  | 5 => Q.frac 1026 1000
  | _ => 0

def wC_aD5 : Nat → Q
  | 3 => Q.frac 349 1000
  | 4 => Q.frac 569 1000
  | 5 => Q.frac 779 1000
  | _ => 0

def PHI_aD5_FIV : FIV := (fivPhiQ (Q.frac 11 5) 5).1
def T0_aD5_FIV  : FIV := fivGainIsolated 1 1 S0_FIV (Q.frac 11 5) 5 (Q.frac 530 1000)
def T1_aD5_FIV  : FIV := fivGainIsolated 1 1 S1_FIV (Q.frac 11 5) 5 (Q.frac 356 1000)

def gB_aD5_fiv (m : Nat) : FIV :=
  fivGainIsolated (Q.frac (m : Int) 2) (Q.frac (m : Int) 2 - 1) S0_FIV (Q.frac 11 5) 5 (wB_aD5 m)
def gC_aD5_fiv (m : Nat) : FIV :=
  fivGainIsolated (Q.frac (m : Int) 2) (Q.frac (m : Int) 2 - 1) S1_FIV (Q.frac 11 5) 5 (wC_aD5 m)

def gB_aD5_lo3 : Q := fivLoQ (gB_aD5_fiv 3)
def gB_aD5_lo4 : Q := fivLoQ (gB_aD5_fiv 4)
def gB_aD5_lo5 : Q := fivLoQ (gB_aD5_fiv 5)
def gC_aD5_lo3 : Q := fivLoQ (gC_aD5_fiv 3)
def gC_aD5_lo4 : Q := fivLoQ (gC_aD5_fiv 4)
def gC_aD5_lo5 : Q := fivLoQ (gC_aD5_fiv 5)

def gB_aD5_fn : Nat → Q
  | 1 => -(Q.frac 15 74)
  | 2 => 0
  | 3 => gB_aD5_lo3
  | 4 => gB_aD5_lo4
  | 5 => gB_aD5_lo5
  | _ => 0

def gC_aD5_fn : Nat → Q
  | 1 => -(Q.frac 15 74)
  | 2 => 0
  | 3 => gC_aD5_lo3
  | 4 => gC_aD5_lo4
  | 5 => gC_aD5_lo5
  | _ => 0

def cfgD_ext5 : CoverDConfig :=
  let rB_q : Q := ⟨fdivInt gB_aD5_lo5.num 5, S12, S12_pos⟩
  let rC_q : Q := ⟨fdivInt gC_aD5_lo5.num 5, S12, S12_pos⟩
  { k := 5
    T1 := Q.frac 11 5
    T2 := 5
    R := Q.frac 74 55
    rho2 := Q.frac 15 37
    Phi_ub := fivHiQ PHI_aD5_FIV
    RD_ub := RD_16_UB_Q
    gB_lo := gB_aD5_fn
    gC_lo := gC_aD5_fn
    rB := rB_q
    rC := rC_q
    T0_half := fivLoQ (fivDivNat T0_aD5_FIV 2)
    T1_half := fivLoQ (fivDivNat T1_aD5_FIV 2)
    exc := rB_q + rC_q - Q.frac 1 6
    LA := Q.frac 10 37
    L1 := Q.frac 15 74
    Mdef := Q.frac 86190 1000000
    Kba := Q.frac 10 37
    lam3_extra := Q.frac 15 74
    d0 := 31
    hd0 := by decide
    C_tot_ub := Q.frac 511822 1000000 }

/-- Derived slope numerators `cost_a`, `cost_b` for any `CoverDConfig`. -/
def CoverDConfig.costA (cfg : CoverDConfig) : Q := (Q.frac 1 6 - cfg.rC) + cfg.L1
def CoverDConfig.costB (cfg : CoverDConfig) : Q := (Q.frac 1 6 - cfg.rB) + cfg.L1 + cfg.Kba

/-- Pure-kernel validity proofs for ALL Cover `D` configurations! -/
theorem cfgD_quad12_valid : cfgD_quad12.Valid := by decide
theorem cfgD_quint6_valid : cfgD_quint6.Valid := by decide
theorem cfgD_ext5_valid   : cfgD_ext5.Valid   := by decide
theorem cfgD_ext6_valid   : cfgD_ext6.Valid   := by decide
theorem cfgD_ext7_valid   : cfgD_ext7.Valid   := by decide
theorem cfgD_ext8_valid   : cfgD_ext8.Valid   := by decide
theorem cfgD_ext9_valid   : cfgD_ext9.Valid   := by decide
theorem cfgD_ext10_valid  : cfgD_ext10.Valid  := by decide
theorem cfgD_ext11_valid  : cfgD_ext11.Valid  := by decide
theorem cfgD_ext12_valid  : cfgD_ext12.Valid  := by decide

/-- **Master Cover `D` Numerical Certificates (Theorems 1, 2, and Table 1 `k = 5..12`):**
    Every single strictly outward-rounded constant from `paper.tex` certified by `decide`! -/
theorem coverD_master_certs :
    -- Profile structural identities & strongly negative `Phi`:
    (fivPhiQ 3 (Q.frac 7 2)).2.1 = Q.frac 29 21 ∧
    (fivPhiQ 3 (Q.frac 7 2)).2.2 = Q.frac 14 29 ∧
    cfgD_quad12.Phi_ub ≤ -(Q.frac 396398 1000000) ∧
    (fivPhiQ (Q.frac 11 5) 5).2.1 = Q.frac 74 55 ∧
    (fivPhiQ (Q.frac 11 5) 5).2.2 = Q.frac 15 37 ∧
    cfgD_ext5.Phi_ub ≤ -(Q.frac 265977 1000000) ∧
    -- Theorem 1 (`k ≥ 12`, `d0 = 100`) rates, bounds, and one-line zero-search contradiction:
    Q.frac 58439 1000000 ≤ cfgD_quad12.exc ∧
    cfgD_quad12.C_tot_ub / cfgD_quad12.exc ≤ Q.frac 72105 10000 ∧
    cfgD_quad12.costA / cfgD_quad12.exc ≤ Q.frac 58427 10000 ∧
    cfgD_quad12.costB / cfgD_quad12.exc ≤ Q.frac 97774 10000 ∧
    Q.frac 72105 10000 < Q.frac 739 100 ∧
    Q.frac 58427 10000 < Q.frac 585 100 ∧
    Q.frac 97774 10000 < Q.frac 979 100 ∧
    Q.frac 58427 10000 < 11 ∧
    Q.frac 97774 10000 < 10 ∧
    Q.frac 298188 10000 < Q.ofInt 12 * (Q.ofInt 2 * L2_lo + L3_lo) ∧
    Q.frac 72105 10000 < Q.frac 298188 10000 ∧
    -- Theorem 2 (`k ≥ 6`, `d0 = 100`) rates, bounds, and one-line zero-search contradiction:
    Q.frac 31918 1000000 ≤ cfgD_quint6.exc ∧
    cfgD_quint6.C_tot_ub / cfgD_quint6.exc ≤ Q.frac 132048 10000 ∧
    cfgD_quint6.costA / cfgD_quint6.exc ≤ Q.frac 110030 10000 ∧
    cfgD_quint6.costB / cfgD_quint6.exc ≤ Q.frac 184268 10000 ∧
    Q.frac 132048 10000 < Q.frac 1352 100 ∧
    Q.frac 110030 10000 < Q.frac 1102 100 ∧
    Q.frac 184268 10000 < Q.frac 1845 100 ∧
    Q.frac 110030 10000 < 30 ∧
    Q.frac 184268 10000 < 19 ∧
    Q.frac 645033 10000 < Q.ofInt 36 * (L2_lo + L3_lo) ∧
    Q.frac 132048 10000 < Q.frac 645033 10000 := by decide

/-- **Theorem 3 Table 1 Certificates (`k = 5, 6, 7, 8, 9, 10, 11, ≥ 12`):**
    Matches every single row of `paper.tex` Table 1 strictly outward-rounded! -/
theorem coverD_table1_certs :
    -- k = 5 (`a_{D,5}`, d0 = 31):
    Q.frac 18659 1000000 ≤ cfgD_ext5.exc ∧
    cfgD_ext5.C_tot_ub / cfgD_ext5.exc ≤ Q.frac 2743 100 ∧
    cfgD_ext5.costA / cfgD_ext5.exc ≤ Q.frac 16793 1000 ∧
    cfgD_ext5.costB / cfgD_ext5.exc ≤ Q.frac 27352 1000 ∧
    -- k = 6 (`a_D`, d0 = 63):
    Q.frac 31918 1000000 ≤ cfgD_ext6.exc ∧
    cfgD_ext6.C_tot_ub / cfgD_ext6.exc ≤ Q.frac 1323 100 ∧
    cfgD_ext6.costA / cfgD_ext6.exc ≤ Q.frac 11003 1000 ∧
    cfgD_ext6.costB / cfgD_ext6.exc ≤ Q.frac 18427 1000 ∧
    -- k = 7 (`a_D`, d0 = 127):
    Q.frac 40765 1000000 ≤ cfgD_ext7.exc ∧
    cfgD_ext7.C_tot_ub / cfgD_ext7.exc ≤ Q.frac 1034 100 ∧
    cfgD_ext7.costA / cfgD_ext7.exc ≤ Q.frac 8546 1000 ∧
    cfgD_ext7.costB / cfgD_ext7.exc ≤ Q.frac 14280 1000 ∧
    -- k = 8 (`a_D`, d0 = 255):
    Q.frac 46741 1000000 ≤ cfgD_ext8.exc ∧
    cfgD_ext8.C_tot_ub / cfgD_ext8.exc ≤ Q.frac 901 100 ∧
    cfgD_ext8.costA / cfgD_ext8.exc ≤ Q.frac 7408 1000 ∧
    cfgD_ext8.costB / cfgD_ext8.exc ≤ Q.frac 12372 1000 ∧
    -- k = 9 (`a_D`, d0 = 511):
    Q.frac 51011 1000000 ≤ cfgD_ext9.exc ∧
    cfgD_ext9.C_tot_ub / cfgD_ext9.exc ≤ Q.frac 825 100 ∧
    cfgD_ext9.costA / cfgD_ext9.exc ≤ Q.frac 6756 1000 ∧
    cfgD_ext9.costB / cfgD_ext9.exc ≤ Q.frac 11285 1000 ∧
    -- k = 10 (`a_D`, d0 = 1023):
    Q.frac 54194 1000000 ≤ cfgD_ext10.exc ∧
    cfgD_ext10.C_tot_ub / cfgD_ext10.exc ≤ Q.frac 776 100 ∧
    cfgD_ext10.costA / cfgD_ext10.exc ≤ Q.frac 6335 1000 ∧
    cfgD_ext10.costB / cfgD_ext10.exc ≤ Q.frac 10588 1000 ∧
    -- k = 11 (`a_D`, d0 = 2047):
    Q.frac 56608 1000000 ≤ cfgD_ext11.exc ∧
    cfgD_ext11.C_tot_ub / cfgD_ext11.exc ≤ Q.frac 743 100 ∧
    cfgD_ext11.costA / cfgD_ext11.exc ≤ Q.frac 6046 1000 ∧
    cfgD_ext11.costB / cfgD_ext11.exc ≤ Q.frac 10112 1000 ∧
    -- k ≥ 12 (`a_D`, d0 = 4095):
    Q.frac 58439 1000000 ≤ cfgD_ext12.exc ∧
    cfgD_ext12.C_tot_ub / cfgD_ext12.exc ≤ Q.frac 720 100 ∧
    cfgD_ext12.costA / cfgD_ext12.exc ≤ Q.frac 5843 1000 ∧
    cfgD_ext12.costB / cfgD_ext12.exc ≤ Q.frac 9778 1000 := by decide

-- ============================================================================
-- PART 4: COVER X PROFILE DATA & CERTIFICATES (THEOREM 3 `k = 4` & THEOREM 4)
-- ============================================================================

/-- Complete kernel-certified Cover `X` parameter bundle (`(1^6, 3^2)/(4^3)/(4^3)` ramification). -/
structure CoverXConfig where
  T1 : Q
  T2 : Q
  R : Q
  rho2 : Q
  Phi_ub : Q
  RX_1_ub : Q
  RX_lt1_ub : Q
  rA : Q
  TX : Q
  exc : Q
  lam2_X : Q
  lam3_X : Q
  LC : Q
  LA1_ext : Q
  LB1_ext : Q
  Kg_4full : Q
  Kd_4full : Q
  Mdef_ext : Q
  Kba_ext : Q
  C_tot_4full_ub : Q
  C_tot_ext_ub : Q

def gA_small (rho2 : Q) : Nat → Q
  | 1 => -(Q.frac 1 3 * rho2)
  | 2 => -(Q.frac 1 6 * rho2)
  | _ => 0

/-- Structural validity predicate for `CoverXConfig`, checked by pure-kernel `decide`. -/
abbrev CoverXConfig.Valid (cfg : CoverXConfig) : Prop :=
  (0 : Q) < cfg.rho2 ∧ cfg.rho2 ≤ Q.frac 1 2 ∧
  (0 : Q) < cfg.rA ∧ cfg.rA ≤ cfg.TX ∧
  cfg.exc = cfg.rA - Q.frac 1 12 ∧ (0 : Q) < cfg.exc ∧
  cfg.LC = Q.frac 3 4 * cfg.rho2 ∧
  cfg.LA1_ext = Q.frac 1 3 * cfg.rho2 ∧
  cfg.LB1_ext = Q.frac 3 4 * cfg.rho2 ∧
  -- `lam2_X` dominates all 5 candidates in Eq. (6.5):
  cfg.rho2 ≤ cfg.lam2_X ∧
  Q.frac 7 6 * cfg.rho2 - Q.frac 1 12 ≤ cfg.lam2_X ∧
  Q.frac 11 6 * cfg.rho2 - Q.frac 1 6 ≤ cfg.lam2_X ∧
  Q.ofInt 5 * cfg.rA - (Q.frac 1 4 - Q.frac 1 2 * cfg.rho2) ≤ cfg.lam2_X ∧
  Q.ofInt 2 * cfg.rA - (Q.frac 1 4 - Q.frac 1 2 * cfg.rho2) ≤ cfg.lam2_X ∧
  -- `lam3_X` dominates all 5 candidates in Eq. (6.7):
  Q.frac 1 2 * cfg.rho2 ≤ cfg.lam3_X ∧
  Q.frac 2 3 * cfg.rho2 - Q.frac 1 12 ≤ cfg.lam3_X ∧
  Q.frac 3 8 * cfg.rho2 - Q.frac 1 8 ≤ cfg.lam3_X ∧
  Q.ofInt 5 * cfg.rA - (Q.frac 1 8 - Q.frac 1 4 * cfg.rho2) ≤ cfg.lam3_X ∧
  Q.ofInt 2 * cfg.rA - (Q.frac 1 8 - Q.frac 1 4 * cfg.rho2) ≤ cfg.lam3_X ∧
  -- `Kg_4full` & `Kd_4full` (using `nu ≥ 4` always for `p ∣ gcd(X, Y)`):
  cfg.exc + Q.frac 3 16 * cfg.rho2 ≤ cfg.Kg_4full ∧
  cfg.exc + (cfg.rA - gA_small cfg.rho2 1) / 4 ≤ cfg.Kg_4full ∧
  cfg.exc + (Q.ofInt 2 * cfg.rA - gA_small cfg.rho2 2) / 4 ≤ cfg.Kg_4full ∧
  cfg.exc + (Q.ofInt 3 * cfg.rA - gA_small cfg.rho2 3) / 4 ≤ cfg.Kg_4full ∧
  cfg.LC ≤ cfg.Kd_4full ∧ cfg.Kg_4full ≤ cfg.Kd_4full ∧
  -- `Mdef_ext` & `Kba_ext` for `k = 4` extensions:
  Q.frac 1 4 * cfg.rho2 ≤ cfg.Mdef_ext ∧
  (cfg.rA - gA_small cfg.rho2 1) / 3 ≤ cfg.Mdef_ext ∧
  (Q.ofInt 2 * cfg.rA - gA_small cfg.rho2 2) / 2 ≤ cfg.Mdef_ext ∧
  (Q.ofInt 3 * cfg.rA - gA_small cfg.rho2 3) ≤ cfg.Mdef_ext ∧
  cfg.LC ≤ cfg.Kba_ext ∧ cfg.exc + cfg.Mdef_ext ≤ cfg.Kba_ext ∧
  -- Additive constants `C_tot_4full_ub` and `C_tot_ext_ub`:
  Q.frac 1 4 * L3_hi + cfg.RX_1_ub + cfg.Phi_ub +
    cfg.lam2_X * L2_hi + cfg.lam3_X * L3_hi ≤ cfg.C_tot_4full_ub ∧
  Q.frac 1 4 * L3_hi + cfg.RX_lt1_ub + cfg.Phi_ub +
    cfg.lam2_X * L2_hi + cfg.lam3_X * L3_hi +
    Q.frac 1 12 * logHi (Q.frac 4 3) 6 ≤ cfg.C_tot_ext_ub

-- Sharp Cover `X` profile `a_X = 2*1_{[1, 7/2)} + 1_{[7/2, 4)}` (`R = 41/28`, `rho2 = 20/41`):
def PHI_aX_FIV : FIV := (fivPhiQ (Q.frac 7 2) 4).1
def G0_aX_FIV  : FIV := fivGainIsolated 4 3 S0_FIV (Q.frac 7 2) 4 (Q.frac 1932 1000)
def G1_aX_FIV  : FIV := fivGainIsolated 4 3 S1_FIV (Q.frac 7 2) 4 (Q.frac 1468 1000)
def TX0_aX_FIV : FIV := fivGainIsolated 1 1 S0_FIV (Q.frac 7 2) 4 (Q.frac 499 1000)
def TX1_aX_FIV : FIV := fivGainIsolated 1 1 S1_FIV (Q.frac 7 2) 4 (Q.frac 379 1000)

def rA_aX_FIV : FIV := fivDivNat (fivAdd G0_aX_FIV G1_aX_FIV) 16
def TX_aX_FIV : FIV := fivDivNat (fivAdd TX0_aX_FIV TX1_aX_FIV) 4

def rA_aX_Q : Q := fivLoQ rA_aX_FIV

def cfgX_sharp : CoverXConfig :=
  { T1 := Q.frac 7 2
    T2 := 4
    R := Q.frac 41 28
    rho2 := Q.frac 20 41
    Phi_ub := fivHiQ PHI_aX_FIV
    RX_1_ub := RX_1_UB_Q
    RX_lt1_ub := RX_LT1_UB_Q
    rA := rA_aX_Q
    TX := fivLoQ TX_aX_FIV
    exc := rA_aX_Q - Q.frac 1 12
    lam2_X := Q.frac 179 246
    lam3_X := Q.ofInt 5 * rA_aX_Q - (Q.frac 1 8 - Q.frac 1 4 * Q.frac 20 41)
    LC := Q.frac 15 41
    LA1_ext := Q.frac 20 123
    LB1_ext := Q.frac 15 41
    Kg_4full := Q.frac 115374 1000000
    Kd_4full := Q.frac 15 41
    Mdef_ext := Q.frac 321730 1000000
    Kba_ext := Q.frac 15 41
    C_tot_4full_ub := Q.frac 138957758 100000000
    C_tot_ext_ub := Q.frac 141085650 100000000 }

def CoverXConfig.costA_ext (cfg : CoverXConfig) : Q := Q.frac 1 12 + cfg.LA1_ext
def CoverXConfig.costB_ext (cfg : CoverXConfig) : Q := (Q.frac 1 12 - cfg.rA) + cfg.LB1_ext + cfg.Kba_ext

/-- `C_4^* := 1.74 × 10^{25}` (exact positive integer rational constant for Theorem 4). -/
def C4_STAR_NAT : Nat := 17400000000000000000000000
def C4_STAR_Q   : Q   := Q.ofNat C4_STAR_NAT

theorem cfgX_sharp_valid : cfgX_sharp.Valid := by decide

/-- **Master Cover `X` Numerical Certificates (Theorem 3 `k = 4` & Theorem 4):**
    Certifies every strictly outward-rounded constant in `paper.tex` (`Phi_X ≤ -0.343046`,
    `exc_X ≥ 0.023909`, `lam2_X ≤ 0.727643`, `lam3_X ≤ 0.533168`, `C_tot ≤ 1.389578`,
    `C_4 ≤ 58.1173`, `beta_4 ≤ 15.3014`, `delta_4 ≥ 0.065353`, `c_4 ≥ 0.022411`,
    `1/c_4 < 44.62`, `e^{58.1173} < 1.74 × 10^{25}`, plus `k = 4` extension row). -/
theorem coverX_master_certs :
    -- Profile structural identities & `Phi_X`:
    (fivPhiQ (Q.frac 7 2) 4).2.1 = Q.frac 41 28 ∧
    (fivPhiQ (Q.frac 7 2) 4).2.2 = Q.frac 20 41 ∧
    cfgX_sharp.Phi_ub ≤ -(Q.frac 343046 1000000) ∧
    Q.frac 107243 1000000 ≤ cfgX_sharp.rA ∧
    Q.frac 116759 1000000 ≤ cfgX_sharp.TX ∧
    Q.frac 23909 1000000 ≤ cfgX_sharp.exc ∧
    cfgX_sharp.lam2_X ≤ Q.frac 727643 1000000 ∧
    cfgX_sharp.lam3_X ≤ Q.frac 533168 1000000 ∧
    -- Theorem 4 (`4`-full gaps):
    cfgX_sharp.C_tot_4full_ub ≤ Q.frac 1389578 1000000 ∧
    cfgX_sharp.C_tot_4full_ub / cfgX_sharp.exc ≤ Q.frac 581173 10000 ∧
    cfgX_sharp.Kd_4full / cfgX_sharp.exc ≤ Q.frac 153014 10000 ∧
    Q.frac 65353 1000000 ≤ cfgX_sharp.exc / cfgX_sharp.Kd_4full ∧
    -- Exact logarithmic certificates for `c_4 = exp(-C_tot / Kd) ≥ 0.022411`, `1/c_4 < 44.62`, `e^{C_4} < C_4^*`:
    -- Note `C4_STAR_NAT = 87 * 2^24 * 5^23 = (87 / 64) * 2^30 * 5^23`.
    C4_STAR_NAT = 87 * 2 ^ 24 * 5 ^ 23 ∧
    cfgX_sharp.C_tot_4full_ub / cfgX_sharp.Kd_4full ≤ logLo (Q.frac 1000000 22411) 6 ∧
    cfgX_sharp.C_tot_4full_ub / cfgX_sharp.Kd_4full < logLo (Q.frac 4462 100) 6 ∧
    Q.frac 581173 10000 < Q.ofInt 30 * L2_lo + Q.ofInt 23 * L5_lo + logLo (Q.frac 87 64) 6 ∧
    -- Clean conservative inequalities (`paper.tex` eq. (1.3)):
    Q.frac 18 1000 < Q.frac 22411 1000000 ∧
    Q.frac 653 10000 < Q.frac 65353 1000000 ∧
    Q.frac 153014 10000 < Q.frac 1531 100 ∧
    Q.frac 581173 10000 < 62 ∧
    -- Theorem 3 Table 1 (`k = 4` extensions):
    cfgX_sharp.C_tot_ext_ub / cfgX_sharp.exc ≤ Q.frac 5901 100 ∧
    cfgX_sharp.costA_ext / cfgX_sharp.exc ≤ Q.frac 10286 1000 ∧
    cfgX_sharp.costB_ext / cfgX_sharp.exc ≤ Q.frac 29603 1000 := by decide

-- Cross-check on exact `OAI-Beal` Cover `X` profile `2*1_{[1, 4)}` (`R = 3/2`, `rho2 = 1/2`):
def rA_X44_Q : Q := fivLoQ (fivDivNat (fivAdd GX4_S0_OAI_FIV GX4_S1_OAI_FIV) 16)
def exc_X44_Q : Q := rA_X44_Q - Q.frac 1 12
def Ctot_X44_Q : Q :=
  Q.frac 1 4 * L3_hi + RX_1_UB_Q + fivHiQ PHI_X_OAI_FIV +
  Q.frac 3 4 * L2_hi + Q.ofInt 5 * rA_X44_Q * L3_hi

theorem coverX_oai_profile_crosscheck :
    (0 : Q) < exc_X44_Q ∧
    Ctot_X44_Q / exc_X44_Q ≤ Q.frac 597982 10000 ∧
    Q.frac 3 8 / exc_X44_Q ≤ Q.frac 156504 10000 := by decide

end IntervalCerts
end DiophantineCombATG
