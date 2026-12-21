/-
  QuantumGateATG/IntervalCerts.lean
  100% pure-kernel (`decide`, ZERO `native_decide`, ZERO `sorry`, ZERO axioms)
  `10^12`-scaled `FIV` & exact `Q` certification of EVERY spectral constant for
  Profile A (`1_{[1,8/5)} + 2*1_{[8/5,5/2)} + 1_{[5/2,3)}`) and Profile B (`2*1_{[1,3)}`,
  4-term exact `Phi`), ALL 11 uniform-in-`p` Table 2 entries (including exhaustive
  non-primitive `p^r || x` absorption), and ALL strictly outward-rounded constants
  for Theorems 1–5 matching `paper.tex` verbatim!
-/
import QuantumGateATG.CoverFX08

namespace QuantumGateATG
namespace IntervalCerts

-- ============================================================================
-- PART 1: EXACT `FIV` PIECEWISE ORDER-≤2 SPECTRAL ENGINE (`z_max / z_min ≤ 3`)
-- ============================================================================

/-- Profile A (3-piece optimal): `1_{[1, 8/5)} + 2 * 1_{[8/5, 5/2)} + 1_{[5/2, 3)}`. -/
def profA : List (Q × Q × Nat) :=
  [(1, Q.frac 8 5, 1), (Q.frac 8 5, Q.frac 5 2, 2), (Q.frac 5 2, 3, 1)]

/-- Profile B (pure 2-layer, 4-term closed form): `2 * 1_{[1, 3)}`. -/
def profB : List (Q × Q × Nat) :=
  [(1, 3, 2)]

/-- Subdivided Profile B (for subdivision invariance cross-check). -/
def profB_split : List (Q × Q × Nat) :=
  [(1, 2, 2), (2, 3, 2)]

/-- Exact reciprocal mass `R(a) = ∑ o_r (1/a_r - 1/b_r)`. -/
def profileR (prof : List (Q × Q × Nat)) : Q :=
  prof.foldl (fun acc seg => acc + Q.ofNat seg.2.2 * (Q.inv seg.1 - Q.inv seg.2.1)) 0

/-- Exact second-layer mass `L_2(a) = ∑_{o_r = 2} (1/a_r - 1/b_r)`. -/
def profileL2 (prof : List (Q × Q × Nat)) : Q :=
  prof.foldl (fun acc seg =>
    if seg.2.2 == 2 then acc + (Q.inv seg.1 - Q.inv seg.2.1) else acc) 0

/-- Exact `FIV` enclosure of `Phi(a) = (C_+(a) + D_+(a) + C_0(a)) / (2 R(a))` for any
    disjoint piecewise order-`≤ 2` profile supported on `[1, 3]` (so only `p = 2` has
    scalar contacts!). Returns `(Phi_FIV, R, L2 / R)`. -/
def fivPhiList (prof : List (Q × Q × Nat)) : FIV × Q × Q :=
  let R := profileR prof
  let L2 := profileL2 prof
  let L2_r := L2 / R
  -- Reciprocal intervals `[1/b_r, 1/a_r]` sorted in ascending order (`h_i ≤ l_j` for `i < j`):
  let recIvs : List (Q × Q × Nat) :=
    prof.reverse.map (fun seg => (Q.inv seg.2.1, Q.inv seg.1, seg.2.2))
  -- Diagonal `C_+` terms:
  let CP_diag : FIV := recIvs.foldl (fun acc iv =>
    let l := iv.1; let h := iv.2.1; let b := Q.ofNat iv.2.2
    let t1 := fivSub (fivFEnt h) (fivFEnt l)
    let t2 := fivSub t1 (fivFEnt (h - l))
    let t3 := fivSub t2 (fivScale (h - l) GAMMA0_FIV)
    fivAdd acc (fivScale (Q.frac 1 2 * b * b) t3)) (0, 0)
  -- Off-diagonal `C_+` pairs `(i < j)` with `h_i ≤ l_j`:
  let rec cpPairs : List (Q × Q × Nat) → FIV
    | [] => (0, 0)
    | iv1 :: rest =>
      let l1 := iv1.1; let h1 := iv1.2.1; let b1 := Q.ofNat iv1.2.2
      let thisRow := rest.foldl (fun acc iv2 =>
        let l2 := iv2.1; let h2 := iv2.2.1; let b2 := Q.ofNat iv2.2.2
        let c1 := fivSub (fivFEnt (h2 - l1)) (fivFEnt (l2 - l1))
        let c2 := fivSub c1 (fivFEnt (h2 - h1))
        let c3 := fivAdd c2 (fivFEnt (l2 - h1))
        fivAdd acc (fivScale (Q.frac 1 2 * b1 * b2) c3)) (0, 0)
      fivAdd thisRow (cpPairs rest)
  let CP := fivSub CP_diag (cpPairs recIvs)
  -- Opposite-sign `D_+`:
  let Dplus : FIV := recIvs.foldl (fun acc1 iv1 =>
    recIvs.foldl (fun acc2 iv2 =>
      let l1 := iv1.1; let h1 := iv1.2.1; let b1 := Q.ofNat iv1.2.2
      let l2 := iv2.1; let h2 := iv2.2.1; let b2 := Q.ofNat iv2.2.2
      let t1 := fivSub (fivFEnt (h1 + h2)) (fivFEnt (h1 + l2))
      let t2 := fivSub t1 (fivFEnt (l1 + h2))
      let t3 := fivAdd t2 (fivFEnt (l1 + l2))
      fivAdd acc2 (fivScale (Q.frac 1 4 * b1 * b2) t3)) acc1) (0, 0)
  -- Scalar contact `C_0(a)`: for `z_max / z_min ≤ 3`, ONLY prime power `q^k = 2` contributes!
  let ov2 : Q := prof.foldl (fun acc1 s1 =>
    prof.foldl (fun acc2 s2 =>
      let lo := Q.max s1.1 (Q.ofInt 2 * s2.1)
      let hi := Q.min s1.2.1 (Q.ofInt 2 * s2.2.1)
      if lo < hi then
        acc2 + Q.ofNat (s1.2.2 * s2.2.2) * (Q.inv lo - Q.inv hi)
      else acc2) acc1) 0
  let C0 : FIV := if ov2.num > 0 then fivScale ov2 L2_FIV else (0, 0)
  let Phi := fivScale (Q.inv (Q.ofInt 2 * R)) (fivAdd (fivAdd CP Dplus) C0)
  (Phi, R, L2_r)

/-- Exact 1-layer isolated integral `I_1(a, b; w, c)` in `FIV`. -/
def fivIntI1 (a b w c : Q) : FIV :=
  if w.num == 0 then (0, 0)
  else
    let zc := c / w
    let hi := Q.min b zc
    let part1 : FIV :=
      if a < hi then fivScale (Q.frac 1 2 * w) (fivLogQ (hi / a)) else (0, 0)
    let lo := Q.max a zc
    let part2 : FIV :=
      if lo < b then
        fivSub (fivOfQ (c * (Q.inv lo - Q.inv b)))
               (fivScale (Q.frac 1 2 * w) (fivLogQ (b / lo)))
      else (0, 0)
    fivAdd part1 part2

/-- Exact 2-layer isolated integral `I_2(a, b; w, c, d)` in `FIV`. -/
def fivIntI2 (a b w c d : Q) : FIV :=
  if w.num == 0 then
    fivOfQ (Q.min 0 d * (Q.inv a - Q.inv b))
  else if d ≤ 0 then
    let z2 := (Q.ofInt 2 * c - d) / w
    let hi := Q.min b z2
    let p1 : FIV := if a < hi then fivOfQ (d * (Q.inv a - Q.inv hi)) else (0, 0)
    let lo := Q.max a z2
    let p2 : FIV :=
      if lo < b then
        fivSub (fivOfQ (Q.ofInt 2 * c * (Q.inv lo - Q.inv b)))
               (fivScale w (fivLogQ (b / lo)))
      else (0, 0)
    fivAdd p1 p2
  else
    let z1 := d / w
    let z2 := (Q.ofInt 2 * c - d) / w
    let hi1 := Q.min b z1
    let p1 : FIV := if a < hi1 then fivScale w (fivLogQ (hi1 / a)) else (0, 0)
    let lo2 := Q.max a z1
    let hi2 := Q.min b z2
    let p2 : FIV := if lo2 < hi2 then fivOfQ (d * (Q.inv lo2 - Q.inv hi2)) else (0, 0)
    let lo3 := Q.max a z2
    let p3 : FIV :=
      if lo3 < b then
        fivSub (fivOfQ (Q.ofInt 2 * c * (Q.inv lo3 - Q.inv b)))
               (fivScale w (fivLogQ (b / lo3)))
      else (0, 0)
    fivAdd (fivAdd p1 p2) p3

/-- Exact isolated local gain `g(c, d; S; w)` in `FIV` for any piecewise profile `prof`. -/
def fivGainList (prof : List (Q × Q × Nat)) (c d : Q) (S_fiv : FIV) (w : Q) : FIV :=
  let R := profileR prof
  let base := fivNeg (fivScale w S_fiv)
  let total := prof.foldl (fun acc seg =>
    let contrib := if seg.2.2 == 1 then fivIntI1 seg.1 seg.2.1 w c else fivIntI2 seg.1 seg.2.1 w c d
    fivAdd acc contrib) base
  fivScale (Q.inv R) total

-- Exact 4-term closed form for Profile B: `Phi(a_B) = (6 log 3 - 5 log 2 - 2 Gamma_0) / 4`.
def Phi_B_4term_FIV : FIV :=
  fivDivNat (fivSub (fivSub (fivScale 6 L3_FIV) (fivScale 5 L2_FIV)) (fivScale 2 GAMMA0_FIV)) 4

def Phi_A_FIV       : FIV := (fivPhiList profA).1
def Phi_B_FIV       : FIV := (fivPhiList profB).1
def Phi_B_split_FIV : FIV := (fivPhiList profB_split).1

/-- Exact agreement of 4-term `Phi(a_B)` with the general integral engine AND subdivision invariance. -/
theorem profile_B_4term_and_subdivision_cert :
    (fivPhiList profA).2.1 = Q.frac 107 120 ∧
    (fivPhiList profA).2.2 = Q.frac 27 107 ∧
    (fivPhiList profB).2.1 = Q.frac 4 3 ∧
    (fivPhiList profB).2.2 = Q.frac 1 2 ∧
    Phi_B_FIV.1 ≤ Phi_B_4term_FIV.2 ∧
    Phi_B_4term_FIV.1 ≤ Phi_B_FIV.2 ∧
    Phi_B_FIV.1 ≤ Phi_B_split_FIV.2 ∧
    Phi_B_split_FIV.1 ≤ Phi_B_FIV.2 ∧
    Phi_A_FIV.2 < -345442000000 ∧
    Phi_B_FIV.2 < -426061000000 ∧
    Phi_B_4term_FIV.2 < -426061000000 := by decide

-- ============================================================================
-- PART 2: CERTIFIED PROFILE CONFIGURATIONS (`cfgA` AND `cfgB`)
-- ============================================================================

/-- Complete kernel-certified parameter bundle for an order-`≤ 2` profile on `f_{X_0(8)}`. -/
structure FX08ProfileConfig where
  R : Q
  L2_r : Q
  Lk : Q
  Phi_ub : Q
  R01_ub : Q
  Rall_ub : Q
  g0_lo : Q
  g1_lo : Q
  rate_inf : Q
  marg_inf : Q
  delta : Q
  beta : Q
  kappa_A : Q
  disc_exp : Q

/-- Structural & analytical validity predicate for `FX08ProfileConfig`, checked by `decide`. -/
abbrev FX08ProfileConfig.Valid (cfg : FX08ProfileConfig) : Prop :=
  (0 : Q) < cfg.R ∧
  (0 : Q) < cfg.L2_r ∧
  cfg.Lk = Q.frac 2 3 * cfg.L2_r ∧
  (0 : Q) < cfg.Lk ∧
  (0 : Q) ≤ cfg.g1_lo ∧ cfg.g1_lo ≤ cfg.g0_lo ∧
  cfg.rate_inf = (cfg.g0_lo + cfg.g1_lo) / Q.ofInt 6 ∧
  cfg.marg_inf = cfg.rate_inf - Q.frac 1 12 ∧
  (0 : Q) < cfg.marg_inf ∧
  cfg.delta = cfg.marg_inf / cfg.Lk ∧
  cfg.beta = cfg.Lk / cfg.marg_inf ∧
  (0 : Q) < cfg.delta ∧ cfg.delta < Q.frac 1 4 ∧
  cfg.kappa_A = Q.max (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo) cfg.L2_r ∧
  cfg.disc_exp = cfg.kappa_A / cfg.Lk ∧
  cfg.R01_ub = R01_CERT_Q ∧
  cfg.Rall_ub = RALL_CERT_Q ∧
  cfg.R01_ub < Q.frac 566248 1000000 ∧
  cfg.Rall_ub < Q.frac 594254 1000000 ∧
  -- Universal `q = 2, 3` comparison bounds (Lemma 8.1, including half-integer `m̃ = 27/2`!):
  Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo ≤ Q.ofInt 9 * cfg.rate_inf + Q.frac 31 8 * cfg.L2_r ∧
  Q.ofInt 3 * cfg.rate_inf + Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo ≤
    Q.ofInt 6 * cfg.rate_inf + Q.frac 23 12 * cfg.L2_r ∧
  Q.frac 7 3 * cfg.g0_lo + cfg.g1_lo ≤ Q.ofInt 13 * cfg.rate_inf + Q.frac 43 8 * cfg.L2_r ∧
  -- Half-integer boundary `m̃ = 27/2 = 13.5` in `Q(√2)`: `(5/4) g1 - (1/12) L2_r > 0` and
  -- `13.5 * rate_inf - ((5/4) g1 - (1/12) L2_r) ≤ 13 * rate_inf + (43/8) L2_r`:
  (0 : Q) < Q.frac 5 4 * cfg.g1_lo - Q.frac 1 12 * cfg.L2_r ∧
  Q.frac 27 2 * cfg.rate_inf - (Q.frac 5 4 * cfg.g1_lo - Q.frac 1 12 * cfg.L2_r) ≤
    Q.ofInt 13 * cfg.rate_inf + Q.frac 43 8 * cfg.L2_r

-- Unit-increment gains for Profiles A & B (`paper.tex` Table 1):
def g0_A_FIV : FIV := fivGainList profA 1 1 S0_FIV (Q.frac 537 1000)
def g1_A_FIV : FIV := fivGainList profA 1 1 S1_FIV (Q.frac 452 1000)
def g0_B_FIV : FIV := fivGainList profB 1 1 S0_FIV (Q.frac 577 1000)
def g1_B_FIV : FIV := fivGainList profB 1 1 S1_FIV (Q.frac 485 1000)

def g0_A_lo : Q := fivLoQ g0_A_FIV
def g1_A_lo : Q := fivLoQ g1_A_FIV
def g0_B_lo : Q := fivLoQ g0_B_FIV
def g1_B_lo : Q := fivLoQ g1_B_FIV

def rate_A : Q := (g0_A_lo + g1_A_lo) / Q.ofInt 6
def marg_A : Q := rate_A - Q.frac 1 12
def rate_B : Q := (g0_B_lo + g1_B_lo) / Q.ofInt 6
def marg_B : Q := rate_B - Q.frac 1 12

/-- Certified Profile A (`a_A = 1_{[1,8/5)} + 2*1_{[8/5,5/2)} + 1_{[5/2,3)}`, optimal). -/
def cfgA : FX08ProfileConfig :=
  { R        := Q.frac 107 120
    L2_r     := Q.frac 27 107
    Lk       := Q.frac 18 107
    Phi_ub   := fivHiQ Phi_A_FIV
    R01_ub   := R01_CERT_Q
    Rall_ub  := RALL_CERT_Q
    g0_lo    := g0_A_lo
    g1_lo    := g1_A_lo
    rate_inf := rate_A
    marg_inf := marg_A
    delta    := marg_A / Q.frac 18 107
    beta     := Q.frac 18 107 / marg_A
    kappa_A  := Q.max (Q.frac 2 3 * g0_A_lo + Q.frac 1 3 * g1_A_lo) (Q.frac 27 107)
    disc_exp := Q.max (Q.frac 2 3 * g0_A_lo + Q.frac 1 3 * g1_A_lo) (Q.frac 27 107) / Q.frac 18 107 }

/-- Certified Profile B (`a_B = 2*1_{[1,3)}`, pure 2-layer 4-term closed form). -/
def cfgB : FX08ProfileConfig :=
  { R        := Q.frac 4 3
    L2_r     := Q.frac 1 2
    Lk       := Q.frac 1 3
    Phi_ub   := fivHiQ Phi_B_4term_FIV
    R01_ub   := R01_CERT_Q
    Rall_ub  := RALL_CERT_Q
    g0_lo    := g0_B_lo
    g1_lo    := g1_B_lo
    rate_inf := rate_B
    marg_inf := marg_B
    delta    := marg_B / Q.frac 1 3
    beta     := Q.frac 1 3 / marg_B
    kappa_A  := Q.max (Q.frac 2 3 * g0_B_lo + Q.frac 1 3 * g1_B_lo) (Q.frac 1 2)
    disc_exp := Q.max (Q.frac 2 3 * g0_B_lo + Q.frac 1 3 * g1_B_lo) (Q.frac 1 2) / Q.frac 1 3 }

theorem cfgA_valid : cfgA.Valid := by decide
theorem cfgB_valid : cfgB.Valid := by decide

-- Exact global overhead constants `C_Q_01`, `C_Q_all` for a profile:
def FX08ProfileConfig.C0_num_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  cfg.L2_r * Q.frac 31 8 * L2_hi +
  cfg.L2_r * Q.frac 23 12 * L3_hi

def FX08ProfileConfig.C0_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.C0_num_ub / cfg.Lk

def FX08ProfileConfig.Call_num_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.Rall_ub + cfg.Phi_ub +
  cfg.L2_r * Q.frac 31 8 * L2_hi +
  cfg.L2_r * Q.frac 23 12 * L3_hi +
  Q.frac 1 120000  -- absorbs `(1/12) log(1 + u)` for `u < 10^{-4}` in `x^2 > p^n`!

/-- **Table 1 & Theorem 1 Master Spectral Certificates (Profiles A & B):**
    Pure-kernel `decide`, matching every strictly outward-rounded entry of `paper.tex` Table 1! -/
theorem profile_A_B_master_certs :
    -- Profile A (`paper.tex` Table 1, Column 1):
    cfgA.Phi_ub ≤ -(Q.frac 345442 1000000) ∧
    cfgA.R01_ub + cfgA.Phi_ub ≤ Q.frac 220806 1000000 ∧
    Q.frac 382695 1000000 ≤ cfgA.g0_lo ∧
    Q.frac 190955 1000000 ≤ cfgA.g1_lo ∧
    Q.frac 956084 10000000 ≤ cfgA.rate_inf ∧
    Q.frac 122750 10000000 ≤ cfgA.marg_inf ∧
    Q.frac 72968 1000000 ≤ cfgA.delta ∧
    cfgA.beta ≤ Q.frac 137046 10000 ∧
    (1 - cfgA.delta) / Q.ofInt 2 ≤ Q.frac 463516 1000000 ∧
    (1 - cfgA.delta) ≤ Q.frac 927032 1000000 ∧
    Q.frac 107871 100000 ≤ Q.inv (1 - cfgA.delta) ∧
    Q.frac 215742 100000 ≤ Q.ofInt 2 / (1 - cfgA.delta) ∧
    cfgA.kappa_A ≤ Q.frac 318782 1000000 ∧
    cfgA.disc_exp ≤ Q.frac 18950 10000 ∧
    cfgA.disc_exp / Q.ofInt 2 ≤ Q.frac 9475 10000 ∧
    cfgA.C0_ub ≤ Q.frac 85000 10000 ∧
    -- Profile B (`paper.tex` Table 1, Column 2):
    cfgB.Phi_ub ≤ -(Q.frac 426061 1000000) ∧
    cfgB.R01_ub + cfgB.Phi_ub ≤ Q.frac 140187 1000000 ∧
    Q.frac 366025 1000000 ≤ cfgB.g0_lo ∧
    Q.frac 228237 1000000 ≤ cfgB.g1_lo ∧
    Q.frac 990437 10000000 ≤ cfgB.rate_inf ∧
    Q.frac 157104 10000000 ≤ cfgB.marg_inf ∧
    Q.frac 47131 1000000 ≤ cfgB.delta ∧
    cfgB.beta ≤ Q.frac 212174 10000 ∧
    (1 - cfgB.delta) / Q.ofInt 2 ≤ Q.frac 476435 1000000 ∧
    (1 - cfgB.delta) ≤ Q.frac 952869 1000000 ∧
    Q.frac 104946 100000 ≤ Q.inv (1 - cfgB.delta) ∧
    Q.frac 209892 100000 ≤ Q.ofInt 2 / (1 - cfgB.delta) ∧
    cfgB.kappa_A = Q.frac 1 2 ∧
    cfgB.disc_exp = Q.frac 3 2 ∧
    cfgB.disc_exp / Q.ofInt 2 = Q.frac 3 4 ∧
    cfgB.C0_ub ≤ Q.frac 76080 10000 := by decide

-- ============================================================================
-- PART 3: THEOREM 2 — LPS / CLIFFORD+V & ALL 11 UNIFORM-IN-p TABLE 2 CERTS
-- ============================================================================

/-- Certified finite-`n0` zero-`p`-dependence configuration for Theorem 2(2). -/
structure UniformN0Config (cfg : FX08ProfileConfig) where
  n0 : Nat
  w4 : Q
  w2 : Q
  g4_lo : Q
  g2_lo : Q
  r_n0 : Q
  m_n0 : Q
  delta_n0 : Q
  beta_n0 : Q
  exp_pu2_n0 : Q

/-- Exhaustive non-primitive `p^r || x` absorption check for EVERY `1 ≤ n' < n0`. -/
def nonPrimCheck (cfg : FX08ProfileConfig) (n0 : Nat) (delta_n0 : Q) : Bool :=
  (List.range n0).all fun n' =>
    if n' == 0 then true
    else
      let r_min := max 1 ((n0 - n' + 1) / 2)
      let n_test := n' + 2 * r_min
      let lhs_triv : Q := Q.ofNat (2 * r_min)
      let lhs_atg : Q :=
        if n' ≥ 4 then Q.ofNat (2 * r_min) + Q.ofNat n' * cfg.delta - cfg.disc_exp else 0
      let lhs_best := Q.max lhs_triv lhs_atg
      decide (Q.ofNat n_test * delta_n0 ≤ lhs_best)

abbrev UniformN0Config.Valid {cfg : FX08ProfileConfig} (u : UniformN0Config cfg) : Prop :=
  u.n0 ≥ 10 ∧
  u.r_n0 = (Q.frac 2 3 * u.g4_lo + Q.frac 1 3 * u.g2_lo) / Q.ofNat u.n0 ∧
  u.r_n0 < cfg.rate_inf ∧
  u.m_n0 = u.r_n0 - Q.frac 1 12 ∧
  (0 : Q) < u.m_n0 ∧
  u.delta_n0 = u.m_n0 / cfg.Lk ∧
  u.beta_n0 = cfg.Lk / u.m_n0 ∧
  u.exp_pu2_n0 = (1 - u.delta_n0) / Q.ofInt 2 ∧
  (0 : Q) < u.delta_n0 ∧ u.delta_n0 < cfg.delta ∧
  nonPrimCheck cfg u.n0 u.delta_n0 = true

def mkUnifCfg (prof : List (Q × Q × Nat)) (cfg : FX08ProfileConfig)
    (n0 : Nat) (w4 w2 : Q) : UniformN0Config cfg :=
  let c4 := Q.frac (n0 : Int) 4
  let d4 := c4 - 1
  let c2 := Q.frac (n0 : Int) 2
  let d2 := c2 - 1
  let g4 := fivLoQ (fivGainList prof c4 d4 S0_FIV w4)
  let g2 := fivLoQ (fivGainList prof c2 d2 S1_FIV w2)
  let rn := (Q.frac 2 3 * g4 + Q.frac 1 3 * g2) / Q.ofNat n0
  let mn := rn - Q.frac 1 12
  let dn := mn / cfg.Lk
  { n0 := n0, w4 := w4, w2 := w2, g4_lo := g4, g2_lo := g2,
    r_n0 := rn, m_n0 := mn, delta_n0 := dn,
    beta_n0 := cfg.Lk / mn, exp_pu2_n0 := (1 - dn) / Q.ofInt 2 }

-- All 11 certified rows of `paper.tex` Table 2 (`tab:uniform-p`):
def unifB_10 : UniformN0Config cfgB := mkUnifCfg profB cfgB 10 (Q.frac 13229 10000) (Q.frac 23784 10000)
def unifB_11 : UniformN0Config cfgB := mkUnifCfg profB cfgB 11 (Q.frac 14790 10000) (Q.frac 26257 10000)
def unifB_13 : UniformN0Config cfgB := mkUnifCfg profB cfgB 13 (Q.frac 17854 10000) (Q.frac 31181 10000)
def unifB_15 : UniformN0Config cfgB := mkUnifCfg profB cfgB 15 (Q.frac 20867 10000) (Q.frac 36087 10000)
def unifB_25 : UniformN0Config cfgB := mkUnifCfg profB cfgB 25 (Q.frac 35620 10000) (Q.frac 60492 10000)
def unifB_50 : UniformN0Config cfgB := mkUnifCfg profB cfgB 50 (Q.frac 71937 10000) (Q.frac 121276 10000)

def unifA_11 : UniformN0Config cfgA := mkUnifCfg profA cfgA 11 (Q.frac 17254 10000) (Q.frac 22964 10000)
def unifA_13 : UniformN0Config cfgA := mkUnifCfg profA cfgA 13 (Q.frac 19630 10000) (Q.frac 28067 10000)
def unifA_15 : UniformN0Config cfgA := mkUnifCfg profA cfgA 15 (Q.frac 21939 10000) (Q.frac 33170 10000)
def unifA_25 : UniformN0Config cfgA := mkUnifCfg profA cfgA 25 (Q.frac 33486 10000) (Q.frac 56294 10000)
def unifA_50 : UniformN0Config cfgA := mkUnifCfg profA cfgA 50 (Q.frac 66945 10000) (Q.frac 112860 10000)

theorem unifB_10_valid : unifB_10.Valid := by decide
theorem unifB_11_valid : unifB_11.Valid := by decide
theorem unifB_13_valid : unifB_13.Valid := by decide
theorem unifB_15_valid : unifB_15.Valid := by decide
theorem unifB_25_valid : unifB_25.Valid := by decide
theorem unifB_50_valid : unifB_50.Valid := by decide

theorem unifA_11_valid : unifA_11.Valid := by decide
theorem unifA_13_valid : unifA_13.Valid := by decide
theorem unifA_15_valid : unifA_15.Valid := by decide
theorem unifA_25_valid : unifA_25.Valid := by decide
theorem unifA_50_valid : unifA_50.Valid := by decide

/-- **Theorem 2(1) & 2(4) Exact Exponential & Bourgain-Gamburd Certificates:** -/
theorem theorem2_lps_certs :
    -- Profile A: `c_rad_01 ≥ 2.034e-4`, `c_dist_01 ≥ 1.426e-2`, `c_rad_all ≥ 1.722e-4`:
    cfgA.C0_ub ≤ logLo (Q.inv (Q.frac 2034 10000000)) 6 ∧
    cfgA.C0_ub / Q.ofInt 2 ≤ logLo (Q.inv (Q.frac 1426 100000)) 6 ∧
    cfgA.Call_num_ub / cfgA.Lk ≤ logLo (Q.inv (Q.frac 1722 10000000)) 6 ∧
    -- Profile A Clifford+V (`p = 5`): `c_V5_rad ≥ 9.637e-6`, `c_V5_dist ≥ 3.104e-3`:
    (cfgA.C0_num_ub + cfgA.kappa_A * L5_hi) / cfgA.Lk ≤ logLo (Q.inv (Q.frac 9637 1000000000)) 6 ∧
    (cfgA.C0_num_ub + cfgA.kappa_A * L5_hi) / (Q.ofInt 2 * cfgA.Lk) ≤ logLo (Q.inv (Q.frac 3104 1000000)) 6 ∧
    -- Profile B: `c_rad_01 ≥ 4.964e-4`, `c_dist_01 ≥ 2.228e-2`, `c_rad_all ≥ 4.564e-4`:
    cfgB.C0_ub ≤ logLo (Q.inv (Q.frac 4964 10000000)) 6 ∧
    cfgB.C0_ub / Q.ofInt 2 ≤ logLo (Q.inv (Q.frac 2228 100000)) 6 ∧
    cfgB.Call_num_ub / cfgB.Lk ≤ logLo (Q.inv (Q.frac 4564 10000000)) 6 ∧
    -- Profile B Clifford+V (`p = 5`): `c_V5_rad ≥ 4.440e-5`, `c_V5_dist ≥ 6.663e-3`:
    (cfgB.C0_num_ub + cfgB.kappa_A * L5_hi) / cfgB.Lk ≤ logLo (Q.inv (Q.frac 4440 100000000)) 6 ∧
    (cfgB.C0_num_ub + cfgB.kappa_A * L5_hi) / (Q.ofInt 2 * cfgB.Lk) ≤ logLo (Q.inv (Q.frac 6663 1000000)) 6 ∧
    -- Bourgain-Gamburd exponent comparison (`1 / 0.927032 ∈ (1.07871, 1.07872)` & `1 / 0.952869 ∈ (1.04946, 1.04947)`):
    Q.frac 107871 100000 * Q.frac 927032 1000000 ≤ 1 ∧
    (1 : Q) ≤ Q.frac 107872 100000 * Q.frac 927032 1000000 ∧
    Q.frac 104946 100000 * Q.frac 952869 1000000 ≤ 1 ∧
    (1 : Q) ≤ Q.frac 104947 100000 * Q.frac 952869 1000000 := by decide

/-- **Theorem 2(2) Table 2 (`tab:uniform-p`) Exact Outward-Rounded Certificates (All 11 Rows):** -/
theorem theorem2_uniform_table_certs :
    -- Profile B rows (`n ≥ 10, 11, 13, 15, 25, 50`):
    Q.frac 362 100000 ≤ unifB_10.delta_n0 ∧ unifB_10.beta_n0 ≤ Q.frac 27588 100 ∧ unifB_10.exp_pu2_n0 ≤ Q.frac 49819 100000 ∧
    Q.frac 1141 100000 ≤ unifB_11.delta_n0 ∧ unifB_11.beta_n0 ≤ Q.frac 8758 100 ∧ unifB_11.exp_pu2_n0 ≤ Q.frac 49430 100000 ∧
    Q.frac 2178 100000 ≤ unifB_13.delta_n0 ∧ unifB_13.beta_n0 ≤ Q.frac 4590 100 ∧ unifB_13.exp_pu2_n0 ≤ Q.frac 48911 100000 ∧
    Q.frac 2820 100000 ≤ unifB_15.delta_n0 ∧ unifB_15.beta_n0 ≤ Q.frac 3547 100 ∧ unifB_15.exp_pu2_n0 ≤ Q.frac 48590 100000 ∧
    Q.frac 4038 100000 ≤ unifB_25.delta_n0 ∧ unifB_25.beta_n0 ≤ Q.frac 2477 100 ∧ unifB_25.exp_pu2_n0 ≤ Q.frac 47981 100000 ∧
    Q.frac 4545 100000 ≤ unifB_50.delta_n0 ∧ unifB_50.beta_n0 ≤ Q.frac 2201 100 ∧ unifB_50.exp_pu2_n0 ≤ Q.frac 47728 100000 ∧
    -- Profile A rows (`n ≥ 11, 13, 15, 25, 50`):
    Q.frac 589 100000 ≤ unifA_11.delta_n0 ∧ unifA_11.beta_n0 ≤ Q.frac 16954 100 ∧ unifA_11.exp_pu2_n0 ≤ Q.frac 49706 100000 ∧
    Q.frac 1947 100000 ≤ unifA_13.delta_n0 ∧ unifA_13.beta_n0 ≤ Q.frac 5135 100 ∧ unifA_13.exp_pu2_n0 ≤ Q.frac 49027 100000 ∧
    Q.frac 2942 100000 ≤ unifA_15.delta_n0 ∧ unifA_15.beta_n0 ≤ Q.frac 3399 100 ∧ unifA_15.exp_pu2_n0 ≤ Q.frac 48529 100000 ∧
    Q.frac 5442 100000 ≤ unifA_25.delta_n0 ∧ unifA_25.beta_n0 ≤ Q.frac 1838 100 ∧ unifA_25.exp_pu2_n0 ≤ Q.frac 47279 100000 ∧
    Q.frac 6833 100000 ≤ unifA_50.delta_n0 ∧ unifA_50.beta_n0 ≤ Q.frac 1464 100 ∧ unifA_50.exp_pu2_n0 ≤ Q.frac 46584 100000 := by decide

-- ============================================================================
-- PART 4: THEOREM 3 — CLIFFORD+T (`O_{2O}`) & `m`-QUBIT CLIFFORD+T+CNOT CERTS
-- ============================================================================

def FX08ProfileConfig.C_CT_gen_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  cfg.L2_r * Q.frac 23 12 * L3_hi +
  (Q.frac 7 3 * cfg.g0_lo + cfg.g1_lo) * L2_hi

def FX08ProfileConfig.C_CT_rat_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  cfg.L2_r * Q.frac 23 12 * L3_hi +
  (Q.ofInt 2 * cfg.g0_lo + Q.frac 5 6 * cfg.g1_lo) * L2_hi

/-- **Theorem 3A & 3B Exact Certificates (including `2^27` and `2^22` zero-threshold overlaps):** -/
theorem theorem3_cliffordT_certs :
    -- Profile A — 1-qubit Clifford+T (`O_{2O}`, `3.634e-5`) & small-`m` overlap (`N(A') ≤ 2^27`):
    cfgA.C_CT_gen_ub / cfgA.Lk + Q.ofInt 2 * (1 - cfgA.delta) * L2_hi ≤
      logLo (Q.inv (Q.frac 3634 100000000)) 6 ∧
    Q.ofInt 27 * cfgA.delta * L2_hi < Q.ofInt 2 * cfgA.C_CT_gen_ub / cfgA.Lk ∧
    -- Profile B — 1-qubit Clifford+T (`O_{2O}`, `7.843e-4`) & small-`m` overlap (`N(A') ≤ 2^27`):
    cfgB.C_CT_gen_ub / cfgB.Lk + Q.ofInt 2 * (1 - cfgB.delta) * L2_hi ≤
      logLo (Q.inv (Q.frac 7843 10000000)) 6 ∧
    Q.ofInt 27 * cfgB.delta * L2_hi < Q.ofInt 2 * cfgB.C_CT_gen_ub / cfgB.Lk ∧
    -- Profile A — `m`-qubit Clifford+T+CNOT (`2.534e-4`) & small-`m` overlap (`N(A') ≤ 2^22`):
    cfgA.C_CT_rat_ub / cfgA.Lk ≤ logLo (Q.inv (Q.frac 2534 10000000)) 6 ∧
    Q.ofInt 22 * cfgA.delta * L2_hi < Q.ofInt 2 * cfgA.C_CT_rat_ub / cfgA.Lk ∧
    -- Profile B — `m`-qubit Clifford+T+CNOT (`4.099e-3`) & small-`m` overlap (`N(A') ≤ 2^22`):
    cfgB.C_CT_rat_ub / cfgB.Lk ≤ logLo (Q.inv (Q.frac 4099 1000000)) 6 ∧
    Q.ofInt 22 * cfgB.delta * L2_hi < Q.ofInt 2 * cfgB.C_CT_rat_ub / cfgB.Lk := by decide

-- ============================================================================
-- PART 5: THEOREM 4 — ALL 5 PS SUPER-GOLDEN GATES, DEG-d, PU(3), & CUBIC QUTRIT
-- ============================================================================

def FX08ProfileConfig.C_hurw3_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * L2_hi +
  (Q.ofInt 3 * cfg.rate_inf + Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo) * L3_hi

def FX08ProfileConfig.C_eis2_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  (Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo) * L2_hi +
  cfg.L2_r * Q.frac 23 12 * L3_hi

def FX08ProfileConfig.C_D6_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  (Q.ofInt 2 * cfg.g0_lo + Q.frac 5 6 * cfg.g1_lo) * L2_hi +
  cfg.L2_r * Q.frac 29 12 * L3_hi

def FX08ProfileConfig.C_I2_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  (Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo) * L2_hi +
  cfg.L2_r * Q.frac 23 12 * L3_hi +
  Q.frac 1 2 * cfg.L2_r * L5_hi

def FX08ProfileConfig.C_PU3_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * L2_hi +
  (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) * L3_hi

def FX08ProfileConfig.C_qutrit_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  (Q.ofInt 2 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * L2_hi +
  (Q.ofInt 3 * cfg.rate_inf + Q.frac 5 3 * (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo)) * L3_hi

/-- **Theorem 4(1) & 4(2) Certificates (All 5 Super-Golden-Gate Families + Universal Degree-`d`):** -/
theorem theorem4_ps_and_deg_d_certs :
    -- (1) Hurwitz A_4 (p = 3): `3.397e-3` (A) / `1.643e-2` (B) + overlap `2916 = 2^2 * 3^6`:
    cfgA.C_hurw3_ub / (Q.ofInt 2 * cfgA.Lk) + (1 - cfgA.delta) * L2_hi ≤ logLo (Q.inv (Q.frac 3397 1000000)) 6 ∧
    cfgA.delta * (Q.ofInt 2 * L2_hi + Q.ofInt 6 * L3_hi) < cfgA.C_hurw3_ub / cfgA.Lk ∧
    cfgB.C_hurw3_ub / (Q.ofInt 2 * cfgB.Lk) + (1 - cfgB.delta) * L2_hi ≤ logLo (Q.inv (Q.frac 1643 100000)) 6 ∧
    cfgB.delta * (Q.ofInt 2 * L2_hi + Q.ofInt 6 * L3_hi) < cfgB.C_hurw3_ub / cfgB.Lk ∧
    -- (2) Eisenstein D_3 (p = 2): `1.162e-2` (A) / `3.906e-2` (B) + overlap `512 = 2^9`:
    cfgA.C_eis2_ub / (Q.ofInt 2 * cfgA.Lk) + (1 - cfgA.delta) * L2_hi ≤ logLo (Q.inv (Q.frac 1162 100000)) 6 ∧
    cfgA.delta * (Q.ofInt 9 * L2_hi) < cfgA.C_eis2_ub / cfgA.Lk ∧
    cfgB.C_eis2_ub / (Q.ofInt 2 * cfgB.Lk) + (1 - cfgB.delta) * L2_hi ≤ logLo (Q.inv (Q.frac 3906 100000)) 6 ∧
    cfgB.delta * (Q.ofInt 9 * L2_hi) < cfgB.C_eis2_ub / cfgB.Lk ∧
    -- (4) Dihedral D_6 / Q(√3) (q = 2): `3.075e-5` (A) / `4.799e-4` (B) + overlap `2^23`:
    cfgA.C_D6_ub / cfgA.Lk + Q.ofInt 2 * (1 - cfgA.delta) * L2_hi ≤ logLo (Q.inv (Q.frac 3075 100000000)) 6 ∧
    cfgA.delta * (Q.ofInt 23 * L2_hi) < Q.ofInt 2 * cfgA.C_D6_ub / cfgA.Lk ∧
    cfgB.C_D6_ub / cfgB.Lk + Q.ofInt 2 * (1 - cfgB.delta) * L2_hi ≤ logLo (Q.inv (Q.frac 4799 10000000)) 6 ∧
    cfgB.delta * (Q.ofInt 23 * L2_hi) < Q.ofInt 2 * cfgB.C_D6_ub / cfgB.Lk ∧
    -- (5) Icosahedral I_2 / Q(√5) (q = 2, half-integer `A = 2^{n+2}`): `4.043e-5` (A) / `4.564e-4` (B) + overlap `2^18`:
    cfgA.C_I2_ub / cfgA.Lk + Q.ofInt 2 * (1 - cfgA.delta) * L2_hi ≤ logLo (Q.inv (Q.frac 4043 100000000)) 6 ∧
    cfgA.delta * (Q.ofInt 18 * L2_hi) < Q.ofInt 2 * cfgA.C_I2_ub / cfgA.Lk ∧
    cfgB.C_I2_ub / cfgB.Lk + Q.ofInt 2 * (1 - cfgB.delta) * L2_hi ≤ logLo (Q.inv (Q.frac 4564 10000000)) 6 ∧
    cfgB.delta * (Q.ofInt 18 * L2_hi) < Q.ofInt 2 * cfgB.C_I2_ub / cfgB.Lk ∧
    -- Universal degree-`d` half-integer constant (`0.00505` A / `0.00936` B):
    cfgA.C0_ub / Q.ofInt 2 + cfgA.rate_inf * L2_hi / cfgA.Lk + (1 - cfgA.delta) * L2_hi ≤
      logLo (Q.inv (Q.frac 505 100000)) 6 ∧
    cfgB.C0_ub / Q.ofInt 2 + cfgB.rate_inf * L2_hi / cfgB.Lk + (1 - cfgB.delta) * L2_hi ≤
      logLo (Q.inv (Q.frac 936 100000)) 6 := by decide

/-- **Theorem 4(3) & 4(4) Certificates (Evra-Parzanchevski `PU(3)` & Degree-3 Cubic `m`-Qutrit):** -/
theorem theorem4_pu3_and_cubic_qutrit_certs :
    -- Evra-Parzanchevski PU(3) (`(2/5) * exp(-C_PU3/(2 Lk)) * 36^{-(1-δ)/2} ≥ 3.914e-4` A / `9.491e-4` B):
    -- Equivalently `exp(-C_PU3/(2 Lk) - (1-δ)*(log 2 + log 3)) ≥ (5/2) * c`:
    cfgA.C_PU3_ub / (Q.ofInt 2 * cfgA.Lk) + (1 - cfgA.delta) * (L2_hi + L3_hi) ≤
      logLo (Q.inv (Q.frac 5 2 * Q.frac 3914 10000000)) 6 ∧
    cfgB.C_PU3_ub / (Q.ofInt 2 * cfgB.Lk) + (1 - cfgB.delta) * (L2_hi + L3_hi) ≤
      logLo (Q.inv (Q.frac 5 2 * Q.frac 9491 10000000)) 6 ∧
    -- Degree-3 Cubic `m`-Qutrit Clifford+T+CSUM (`4.889e-9`, `2.78110` A / `1.545e-6`, `2.85861` B):
    -- Plus exact `64 * 3^28` small-valuation overlap covering `m_3' ≤ 28/3` (`6(k+m) - b ≤ 28`)!
    Q.ofInt 3 * (1 - cfgA.delta) ≤ Q.frac 278110 100000 ∧
    Q.ofInt 3 * cfgA.C_qutrit_ub / (Q.ofInt 2 * cfgA.Lk) + Q.ofInt 3 * (1 - cfgA.delta) * L2_hi ≤
      logLo (Q.inv (Q.frac 4889 1000000000000)) 6 ∧
    cfgA.delta * (Q.ofInt 6 * L2_hi + Q.ofInt 28 * L3_hi) < Q.ofInt 3 * cfgA.C_qutrit_ub / cfgA.Lk ∧
    Q.ofInt 3 * (1 - cfgB.delta) ≤ Q.frac 285861 100000 ∧
    Q.ofInt 3 * cfgB.C_qutrit_ub / (Q.ofInt 2 * cfgB.Lk) + Q.ofInt 3 * (1 - cfgB.delta) * L2_hi ≤
      logLo (Q.inv (Q.frac 1545 1000000000)) 6 ∧
    cfgB.delta * (Q.ofInt 6 * L2_hi + Q.ofInt 28 * L3_hi) < Q.ofInt 3 * cfgB.C_qutrit_ub / cfgB.Lk := by decide

-- ============================================================================
-- PART 6: THEOREM 5 — TARGET-GATE CROSS-COMPILATION DEPTH LOWER BOUND CERTS
-- ============================================================================

def FX08ProfileConfig.C_cc_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  (Q.ofInt 9 * cfg.rate_inf + cfg.L2_r * Q.frac 31 8) * L2_hi +
  (Q.ofInt 6 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) * L3_hi

def FX08ProfileConfig.C_cc_CT_ub (cfg : FX08ProfileConfig) : Q :=
  cfg.R01_ub + cfg.Phi_ub +
  (Q.ofInt 13 * cfg.rate_inf + cfg.L2_r * Q.frac 43 8) * L2_hi +
  (Q.ofInt 6 * cfg.rate_inf + cfg.L2_r * Q.frac 23 12) * L3_hi

/-- **Theorem 5(1) & 5(2) Target-Gate Cross-Compilation Certificates (Profiles A & B):** -/
theorem theorem5_synthesis_certs :
    -- Profile A — compiling norm-`q` target into `Γ_p`:
    cfgA.C_cc_ub / (Q.ofInt 2 * cfgA.Lk) ≤ logLo (Q.inv (Q.frac 3722 10000000)) 6 ∧
    cfgA.disc_exp / (1 - cfgA.delta) ≤ Q.frac 20442 10000 ∧
    cfgA.C_cc_ub / (cfgA.Lk * (1 - cfgA.delta)) ≤ Q.frac 1704 100 ∧
    -- Profile B — compiling norm-`q` target into `Γ_p`:
    cfgB.C_cc_ub / (Q.ofInt 2 * cfgB.Lk) ≤ logLo (Q.inv (Q.frac 3312 1000000)) 6 ∧
    cfgB.disc_exp / (1 - cfgB.delta) ≤ Q.frac 15742 10000 ∧
    cfgB.C_cc_ub / (cfgB.Lk * (1 - cfgB.delta)) ≤ Q.frac 1199 100 ∧
    -- Profile A — compiling norm-`q` target into single-qubit Clifford+T (`O_{2O}`):
    Q.ofInt 2 * cfgA.disc_exp / (1 - cfgA.delta) ≤ Q.frac 40883 10000 ∧
    Q.ofInt 4 + Q.ofInt 2 * cfgA.C_cc_CT_ub / (cfgA.Lk * (1 - cfgA.delta) * L2_lo) ≤ Q.frac 6292 100 ∧
    -- Profile B — compiling norm-`q` target into single-qubit Clifford+T (`O_{2O}`):
    Q.ofInt 2 * cfgB.disc_exp / (1 - cfgB.delta) ≤ Q.frac 31484 10000 ∧
    Q.ofInt 4 + Q.ofInt 2 * cfgB.C_cc_CT_ub / (cfgB.Lk * (1 - cfgB.delta) * L2_lo) ≤ Q.frac 4580 100 := by decide

end IntervalCerts
end QuantumGateATG
