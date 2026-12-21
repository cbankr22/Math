/-
  ArithDynamicsATG/IntervalCerts.lean
  100% pure-kernel (`decide`, ZERO `native_decide`, ZERO `sorry`, ZERO axioms)
  `10^12`-scaled `FIV` & exact `Q` certification of:
    1. General order-`≤ 2` spectral engine (`fivPhiList`, `fivIntI1`, `fivIntI2`,
       `fivGainList`, `zeroWeightFpairQ`) for `z_max / z_min ≤ 5` (prime powers 2, 3, 4);
    2. OAI-Beal Section 4 self-tests (`Phi_D`, `Phi_X`, subdivision, Lemma 4.5 `Fpair`);
    3. All four ATG cover profile bundles matching `paper.tex` Tables 2–3 verbatim:
         * `f_24` (uniform profile `[1, 6/5, 16/5, 22/5]` + 6-tier `C_H` cascade),
         * `f_24` (Hall profile `[1, 3/2, 7/2, 5]` for Theorem 2),
         * `f_{X_0(8)}` (Profile A `[1, 8/5, 5/2, 3]` + all 8 Table-3 `m_base` tiers),
         * `f_18` (`[1, 11/10, 19/10, 5]` for Theorem 2 & Szpiro);
    4. Sound `[RealLogField R]` rational log brackets for all concrete integers needed;
    5. Complete Theorem 1A cutoff certification:
         * `d = 2` (`11 ≤ n ≤ 24` incl. exact `c = 1, n = 12` + infinite tail `n ≥ 24`),
         * `3 ≤ d ≤ 31` (`N0_gal d ≤ n ≤ 18`, `N0_ATG d ≤ n ≤ 18`, + tail `n ≥ 18`),
         * Infinite `d ≥ 21` (`n = 3` Galois + `n ≥ 4` all non-PCF `c`);
    6. Theorem 2 (`575, 69.15, 51.86` & `375, 44.63`) and Section 7 (Szpiro `< 628` &
       Mordell `m_base = 12` slopes `≤ 191.82`) clean ceiling certificates.
-/
import ArithDynamicsATG.Covers

namespace ArithDynamicsATG

open RealLogField

-- ============================================================================
-- PART 1: EXACT `FIV` SPECTRAL ENGINE (`z_max / z_min ≤ 5`) & `zeroWeightFpairQ`
-- ============================================================================

/-- Exact reciprocal mass `R(a) = ∑ o_r (1/a_r - 1/b_r)`. -/
def profileR (prof : List (Q × Q × Nat)) : Q :=
  prof.foldl (fun acc seg => acc + Q.ofNat seg.2.2 * (Q.inv seg.1 - Q.inv seg.2.1)) 0

/-- Exact second-layer mass `L_2(a) = ∑_{o_r = 2} (1/a_r - 1/b_r)`. -/
def profileL2 (prof : List (Q × Q × Nat)) : Q :=
  prof.foldl (fun acc seg =>
    if seg.2.2 == 2 then acc + (Q.inv seg.1 - Q.inv seg.2.1) else acc) 0

/-- Exact `FIV` enclosure of `Phi(a) = (C_+(a) + D_+(a) + C_0(a)) / (2 R(a))` for any
    disjoint ascending piecewise order-`≤ 2` profile with `z_max / z_min ≤ 5`
    (so prime-power scalar contacts occur ONLY at `p^k ∈ {2, 3, 4}`).
    Returns `(Phi_FIV, R, L2 / R)`. -/
def fivPhiList (prof : List (Q × Q × Nat)) : FIV × Q × Q :=
  let R := profileR prof
  let L2 := profileL2 prof
  let L2_r := L2 / R
  -- Reciprocal intervals `[1/b_r, 1/a_r]` in ascending order (`h_i ≤ l_j` for `i < j`):
  let recIvs : List (Q × Q × Nat) :=
    prof.reverse.map (fun seg => (Q.inv seg.2.1, Q.inv seg.1, seg.2.2))
  let CP_diag : FIV := recIvs.foldl (fun acc iv =>
    let l := iv.1; let h := iv.2.1; let b := Q.ofNat iv.2.2
    let t1 := fivSub (fivFEnt h) (fivFEnt l)
    let t2 := fivSub t1 (fivFEnt (h - l))
    let t3 := fivSub t2 (fivScale (h - l) GAMMA0_FIV)
    fivAdd acc (fivScale (Q.frac 1 2 * b * b) t3)) (0, 0)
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
  let Dplus : FIV := recIvs.foldl (fun acc1 iv1 =>
    recIvs.foldl (fun acc2 iv2 =>
      let l1 := iv1.1; let h1 := iv1.2.1; let b1 := Q.ofNat iv1.2.2
      let l2 := iv2.1; let h2 := iv2.2.1; let b2 := Q.ofNat iv2.2.2
      let t1 := fivSub (fivFEnt (h1 + h2)) (fivFEnt (h1 + l2))
      let t2 := fivSub t1 (fivFEnt (l1 + h2))
      let t3 := fivAdd t2 (fivFEnt (l1 + l2))
      fivAdd acc2 (fivScale (Q.frac 1 4 * b1 * b2) t3)) acc1) (0, 0)
  -- Scalar contacts `C_0(a)` for prime powers `p^k < 5`, i.e., `(p^k, log p) ∈ [(2, L2), (3, L3), (4, L2)]`:
  let overlapPk (pk : Int) : Q :=
    prof.foldl (fun acc1 s1 =>
      prof.foldl (fun acc2 s2 =>
        let lo := Q.max s1.1 (Q.ofInt pk * s2.1)
        let hi := Q.min s1.2.1 (Q.ofInt pk * s2.2.1)
        if lo < hi then
          acc2 + Q.ofNat (s1.2.2 * s2.2.2) * (Q.inv lo - Q.inv hi)
        else acc2) acc1) 0
  let ov2 := overlapPk 2
  let ov3 := overlapPk 3
  let ov4 := overlapPk 4
  let C0_2 : FIV := if ov2.num > 0 then fivScale ov2 L2_FIV else (0, 0)
  let C0_3 : FIV := if ov3.num > 0 then fivScale ov3 L3_FIV else (0, 0)
  let C0_4 : FIV := if ov4.num > 0 then fivScale ov4 L2_FIV else (0, 0)
  let C0 := fivAdd (fivAdd C0_2 C0_3) C0_4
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

/-- Exact isolated local gain `g(c, d; S; w)` in `FIV` for any piecewise order-`≤ 2` profile. -/
def fivGainList (prof : List (Q × Q × Nat)) (c d : Q) (S_fiv : FIV) (w : Q) : FIV :=
  let R := profileR prof
  let base := fivNeg (fivScale w S_fiv)
  let total := prof.foldl (fun acc seg =>
    let contrib := if seg.2.2 == 1 then fivIntI1 seg.1 seg.2.1 w c else fivIntI2 seg.1 seg.2.1 w c d
    fivAdd acc contrib) base
  fivScale (Q.inv R) total

/-- Insertion sort + deduplication for small rational breakpoint lists (used by `zeroWeightFpairQ`). -/
def insertSortedDedupQ (x : Q) : List Q → List Q
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSortedDedupQ x ys

def sortDedupQ (L : List Q) : List Q :=
  L.foldl (fun acc x => insertSortedDedupQ x acc) []

/-- Profile order `a(z) ∈ {0, 1, 2}` at rational `z`. -/
def profileOrderAt (prof : List (Q × Q × Nat)) (z : Q) : Nat :=
  match prof with
  | [] => 0
  | seg :: rest => if seg.1 ≤ z && z < seg.2.1 then seg.2.2 else profileOrderAt rest z

/-- Exact rational `OAI-Beal` Lemma 4.2 (`lem:Fpair`) zero-weight paired lower bound
    on `g_v` at `c = w = 0, d = -ell ≤ 0` for any prime `p` and profile with `z_max / z_min ≤ 5`. -/
def zeroWeightFpairQ (prof : List (Q × Q × Nat)) (ell : Q) (p : Nat) : Q :=
  if ell ≤ 0 then 0
  else
    let R := profileR prof
    let L2 := profileL2 prof
    let isoVal := (-ell) * L2
    if p > 3 then isoVal / R
    else
      let qp := Q.ofNat p
      let pks : List Q := [1, qp, qp * qp]
      let rawPts : List Q :=
        prof.foldl (fun acc seg =>
          pks.foldl (fun acc2 pk =>
            let x1 := seg.1 / pk
            let x2 := seg.2.1 / pk
            let acc3 := if (1 : Q) < x1 && x1 < qp then x1 :: acc2 else acc2
            if (1 : Q) < x2 && x2 < qp then x2 :: acc3 else acc3) acc) [1, qp]
      let pts := sortDedupQ rawPts
      let rec go : List Q → Q
        | u0 :: u1 :: rest =>
          let um := (u0 + u1) / Q.ofInt 2
          let o0 := profileOrderAt prof um
          let o1 := profileOrderAt prof (qp * um)
          let meas := Q.inv u0 - Q.inv u1
          let delta : Q :=
            if o0 == 2 && o1 == 1 then
              Q.min 0 (-ell + Q.inv qp) - (-ell)
            else if o0 == 2 && o1 == 2 then
              let isoPair := (-ell) * (1 + Q.inv qp)
              let paired := Q.min 0 ((Q.ofInt 2 - Q.ofNat (p + 1) * ell) / qp)
              paired - isoPair
            else 0
          meas * delta + go (u1 :: rest)
        | _ => 0
      (isoVal + go pts) / R

-- ============================================================================
-- PART 2: PURE-KERNEL `OAI-Beal` SECTION 4 SELF-TESTS
-- ============================================================================

def prof_D : List (Q × Q × Nat) := [(1, 2, 2), (2, 5, 1)]
def prof_X : List (Q × Q × Nat) := [(1, 4, 2)]
def prof_X_sub : List (Q × Q × Nat) := [(1, 2, 2), (2, 4, 2)]

def Phi_D_FIV : FIV := (fivPhiList prof_D).1
def Phi_X_FIV : FIV := (fivPhiList prof_X).1
def Phi_X_sub_FIV : FIV := (fivPhiList prof_X_sub).1

-- Exact closed forms from OAI-Beal Section 4:
--   Phi_D = (132 log 2 - 137 log 3 + 90 log 5 + 21 log 7 - 69 Gamma_0) / 156
--   Phi_X = (69 log 2 - 7 log 3 - 15 log 5 - 9 Gamma_0) / 18
def Phi_D_exact_FIV : FIV :=
  fivDivNat
    (fivSub
      (fivAdd
        (fivAdd (fivSub (fivScale 132 L2_FIV) (fivScale 137 L3_FIV)) (fivScale 90 L5_FIV))
        (fivScale 21 L7_FIV))
      (fivScale 69 GAMMA0_FIV)) 156

def Phi_X_exact_FIV : FIV :=
  fivDivNat
    (fivSub
      (fivSub (fivSub (fivScale 69 L2_FIV) (fivScale 7 L3_FIV)) (fivScale 15 L5_FIV))
      (fivScale 9 GAMMA0_FIV)) 18

/-- Exact agreement of our `FIV` spectral engine and `zeroWeightFpairQ` with `OAI-Beal` Section 4! -/
theorem oai_beal_section4_self_tests :
    Phi_D_FIV.1 ≤ Phi_D_exact_FIV.2 ∧ Phi_D_exact_FIV.1 ≤ Phi_D_FIV.2 ∧
    Phi_X_FIV.1 ≤ Phi_X_exact_FIV.2 ∧ Phi_X_exact_FIV.1 ≤ Phi_X_FIV.2 ∧
    Phi_X_FIV.1 ≤ Phi_X_sub_FIV.2 ∧ Phi_X_sub_FIV.1 ≤ Phi_X_FIV.2 ∧
    zeroWeightFpairQ prof_D (Q.frac 1 2) 2 = -(Q.frac 5 13) * Q.frac 1 2 + Q.frac 5 13 * Q.frac 1 2 ∧
    zeroWeightFpairQ prof_D 1 2 = -(Q.frac 5 13) + Q.frac 5 13 * Q.frac 1 2 ∧
    zeroWeightFpairQ prof_D 2 2 = -(Q.frac 10 13) + Q.frac 5 13 * Q.frac 1 2 ∧
    zeroWeightFpairQ prof_D (Q.frac 1 2) 3 = -(Q.frac 5 13) * Q.frac 1 2 + Q.frac 4 13 * Q.frac 1 3 ∧
    zeroWeightFpairQ prof_D 1 3 = -(Q.frac 5 13) + Q.frac 4 13 * Q.frac 1 3 ∧
    zeroWeightFpairQ prof_X (Q.frac 1 2) 2 = Q.min 0 (Q.frac 1 3 - Q.frac 1 4) ∧
    zeroWeightFpairQ prof_X 1 2 = Q.min 0 (Q.frac 1 3 - Q.frac 1 2) ∧
    zeroWeightFpairQ prof_X (Q.frac 1 2) 3 = -(Q.frac 5 18) * Q.frac 1 2 ∧
    zeroWeightFpairQ prof_X 1 3 = -(Q.frac 5 18) + -(Q.frac 1 9) := by decide

-- ============================================================================
-- PART 3: CERTIFIED SPECTRAL BUNDLES FOR ALL 4 COVER PROFILES (TABLES 2 & 3)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- 3A. Cover `f_24` Uniform Profile `[1, 6/5, 16/5, 22/5]` (Theorem 1A)
-- ----------------------------------------------------------------------------
def prof_f24_unif : List (Q × Q × Nat) :=
  [(1, Q.frac 6 5, 1), (Q.frac 6 5, Q.frac 16 5, 2), (Q.frac 16 5, Q.frac 22 5, 1)]

def f24_unif_Phi : FIV := (fivPhiList prof_f24_unif).1
def f24_unif_L2r : Q := Q.frac 275 683

def f24_unif_g0 : FIV := fivGainList prof_f24_unif 3 2 S0_HEX_FIV (Q.frac 673 500)
def f24_unif_g1 : FIV := fivGainList prof_f24_unif 3 2 S1_HEX_FIV (Q.frac 1771 2000)

def f24_unif_g0_lo : Q := fivLoQ f24_unif_g0
def f24_unif_g1_lo : Q := fivLoQ f24_unif_g1
def f24_unif_rate : Q := (f24_unif_g0_lo + f24_unif_g1_lo) / Q.ofInt 24
def f24_unif_marg : Q := f24_unif_rate - Q.frac 1 24

-- Exact `q = 3` and `q = 2` wild-ramification bounds for `f_24_unif`:
def f24_unif_O3_76 : Q := zeroWeightFpairQ prof_f24_unif (Q.frac 7 6) 3
def f24_unif_g0_r1_lo : Q := fivLoQ (fivGainList prof_f24_unif (Q.frac 3 2) (Q.frac 1 2) S0_HEX_FIV (Q.frac 103 250))
def f24_unif_g1_r1_lo : Q := fivLoQ (fivGainList prof_f24_unif (Q.frac 5 2) (Q.frac 3 2) S1_HEX_FIV (Q.frac 7 10))
def f24_unif_l3_r1 : Q :=
  Q.ofInt 3 * f24_unif_rate -
    (Q.ofInt 3 * (f24_unif_g0_r1_lo + Q.frac 1 2) + Q.ofInt 3 * f24_unif_g1_r1_lo + Q.ofInt 18 * f24_unif_O3_76) / Q.ofInt 24

def f24_unif_g0_m4_lo : Q := fivLoQ (fivGainList prof_f24_unif (Q.frac 5 2) (Q.frac 3 2) S0_HEX_FIV (Q.frac 1087 1000))
def f24_unif_g1_m4_lo : Q := fivLoQ (fivGainList prof_f24_unif (Q.frac 7 2) (Q.frac 5 2) S1_HEX_FIV (Q.frac 1069 1000))
def f24_unif_l3_m4 : Q :=
  Q.ofInt 4 * f24_unif_rate -
    (Q.ofInt 3 * (f24_unif_g0_m4_lo + Q.frac 1 2) + Q.ofInt 3 * f24_unif_g1_m4_lo + Q.ofInt 18 * f24_unif_O3_76) / Q.ofInt 24

def f24_unif_l3_r2 : Q :=
  (Q.frac 3 2 * f24_unif_g0_lo + Q.frac 1 2 * f24_unif_g1_lo) / Q.ofInt 24 - Q.frac 1 16 - Q.frac 3 4 * f24_unif_O3_76
def f24_unif_l3_m12 : Q := Q.ofInt 2 * f24_unif_rate - zeroWeightFpairQ prof_f24_unif (Q.frac 107 36) 3
def f24_unif_l3_Y : Q := -(zeroWeightFpairQ prof_f24_unif (Q.frac 5 4) 3)
def f24_unif_l3_u : Q :=
  -(Q.frac 1 4 * zeroWeightFpairQ prof_f24_unif (Q.frac 1 2) 3 +
    Q.frac 3 4 * zeroWeightFpairQ prof_f24_unif (Q.frac 3 2) 3)
def f24_unif_l3_k_all : Q :=
  -(Q.frac 1 4 * zeroWeightFpairQ prof_f24_unif (Q.frac 4 3) 3 +
    Q.frac 3 4 * zeroWeightFpairQ prof_f24_unif (Q.frac 19 9) 3)
def f24_unif_l3_k_m30 : Q := -(zeroWeightFpairQ prof_f24_unif (Q.frac 1 2) 3)

def f24_unif_l2_X_m9 : Q := Q.ofInt 4 * f24_unif_rate - Q.frac 3 4 * zeroWeightFpairQ prof_f24_unif (Q.frac 2 3) 2
def f24_unif_l2_X_all : Q := Q.max (Q.ofInt 8 * f24_unif_rate - zeroWeightFpairQ prof_f24_unif (Q.frac 9 4) 2) f24_unif_l2_X_m9
def f24_unif_l2_Y : Q := -(zeroWeightFpairQ prof_f24_unif (Q.frac 5 2) 2)
def f24_unif_l2_K_all : Q := -(zeroWeightFpairQ prof_f24_unif (Q.frac 15 4) 2)
def f24_unif_l2_K_m39 : Q := -(Q.frac 3 4 * zeroWeightFpairQ prof_f24_unif (Q.frac 7 6) 2)

/-- Exact outward-rounded `C_H` ceiling for `f_24_unif` given `(min_vX, min_mK, b_is_1)`. -/
def f24_unif_CH_raw (min_vX min_mK : Nat) (b_is_1 : Bool) : Q :=
  let l2_X := if min_vX ≥ 9 then f24_unif_l2_X_m9 else f24_unif_l2_X_all
  let l2_K := if b_is_1 then 0 else if min_mK ≥ 60 then 0 else if min_mK ≥ 39 then f24_unif_l2_K_m39 else f24_unif_l2_K_all
  let l2 := Q.max l2_X (Q.max f24_unif_l2_Y l2_K)
  let l3_X :=
    if min_vX ≥ 5 then f24_unif_l3_r2
    else if min_vX ≥ 3 then Q.max f24_unif_l3_r1 (Q.max f24_unif_l3_m4 f24_unif_l3_r2)
    else Q.max f24_unif_l3_m12 (Q.max f24_unif_l3_r1 (Q.max f24_unif_l3_m4 f24_unif_l3_r2))
  let l3_K := if b_is_1 then 0 else if min_mK ≥ 30 then f24_unif_l3_k_m30 else f24_unif_l3_k_all
  let l3 := Q.max l3_X (Q.max f24_unif_l3_Y (Q.max f24_unif_l3_u l3_K))
  let C_num := fivHiQ R_f24_FIV + fivHiQ f24_unif_Phi + l2 * L2_hi + l3 * L3_hi + f24_unif_rate * L2_hi
  C_num / f24_unif_marg

-- Clean `paper.tex` Table 2 outward-rounded ceilings for `f_24_unif`:
def F24_cU_d2_Q : Q := Q.frac 320324 10000
def F24_ca_d2_Q : Q := Q.frac 257110 10000
def F24_cU_d3_Q : Q := Q.frac 257110 10000
def F24_ca_d3_Q : Q := Q.frac 254983 10000
def F24_cb_small_Q : Q := Q.frac 471368 10000

def F24_CH_clean (min_vX min_mK : Nat) (b_is_1 : Bool) : Q :=
  if min_vX ≥ 9 && (b_is_1 || min_mK ≥ 60) then Q.frac 20192 100
  else if min_vX ≥ 3 && (b_is_1 || min_mK ≥ 60) then Q.frac 22806 100
  else if min_vX ≥ 5 && min_mK ≥ 35 then Q.frac 24647 100
  else if min_vX ≥ 3 && min_mK ≥ 15 then Q.frac 28414 100
  else if b_is_1 || min_mK ≥ 60 then Q.frac 33925 100
  else Q.frac 35766 100

theorem f24_unif_table2_cert :
    (fivPhiList prof_f24_unif).2.1 = Q.frac 683 528 ∧
    (fivPhiList prof_f24_unif).2.2 = f24_unif_L2r ∧
    fivHiQ f24_unif_Phi < -(Q.frac 360634 1000000) ∧
    Q.frac 49496 1000000 < f24_unif_rate ∧
    Q.frac 7830 1000000 < f24_unif_marg ∧
    f24_unif_l3_k_m30 ≤ f24_unif_l3_u ∧
    -- Certified slopes matching `paper.tex` Proposition 2.5:
    (f24_unif_rate + Q.frac 1 2 * f24_unif_L2r) / f24_unif_marg < F24_cU_d2_Q ∧
    (Q.frac 1 2 * f24_unif_L2r) / f24_unif_marg < F24_ca_d2_Q ∧
    (Q.ofInt 2 * f24_unif_rate + Q.frac 1 4 * f24_unif_L2r) / f24_unif_marg < F24_ca_d3_Q ∧
    (Q.frac 11 12 * f24_unif_L2r) / f24_unif_marg < F24_cb_small_Q ∧
    -- All 6 Table-2 `C_H` cascade ceilings:
    f24_unif_CH_raw 1 1 false < F24_CH_clean 1 1 false ∧
    f24_unif_CH_raw 1 60 false < F24_CH_clean 1 60 false ∧
    f24_unif_CH_raw 1 1 true < F24_CH_clean 1 1 true ∧
    f24_unif_CH_raw 3 15 false < F24_CH_clean 3 15 false ∧
    f24_unif_CH_raw 5 39 false < F24_CH_clean 5 39 false ∧
    f24_unif_CH_raw 3 60 false < F24_CH_clean 3 60 false ∧
    f24_unif_CH_raw 3 1 true < F24_CH_clean 3 1 true ∧
    f24_unif_CH_raw 9 60 false < F24_CH_clean 9 60 false ∧
    f24_unif_CH_raw 9 1 true < F24_CH_clean 9 1 true := by decide

-- ----------------------------------------------------------------------------
-- 3B. Cover `f_24` Hall Profile `[1, 3/2, 7/2, 5]` (Theorem 2)
-- ----------------------------------------------------------------------------
def prof_f24_hall : List (Q × Q × Nat) :=
  [(1, Q.frac 3 2, 1), (Q.frac 3 2, Q.frac 7 2, 2), (Q.frac 7 2, 5, 1)]

def f24_hall_Phi : FIV := (fivPhiList prof_f24_hall).1
def f24_hall_L2r : Q := Q.frac 10 31

def f24_hall_g0_lo : Q := fivLoQ (fivGainList prof_f24_hall 3 2 S0_HEX_FIV (Q.frac 2411 2000))
def f24_hall_g1_lo : Q := fivLoQ (fivGainList prof_f24_hall 3 2 S1_HEX_FIV (Q.frac 793 1000))
def f24_hall_rate : Q := (f24_hall_g0_lo + f24_hall_g1_lo) / Q.ofInt 24
def f24_hall_marg : Q := f24_hall_rate - Q.frac 1 24

def f24_hall_O3_76 : Q := zeroWeightFpairQ prof_f24_hall (Q.frac 7 6) 3
def f24_hall_g0_r1_lo : Q := fivLoQ (fivGainList prof_f24_hall (Q.frac 3 2) (Q.frac 1 2) S0_HEX_FIV (Q.frac 409 1000))
def f24_hall_g1_r1_lo : Q := fivLoQ (fivGainList prof_f24_hall (Q.frac 5 2) (Q.frac 3 2) S1_HEX_FIV (Q.frac 627 1000))
def f24_hall_l3_r1 : Q :=
  Q.ofInt 3 * f24_hall_rate -
    (Q.ofInt 3 * (f24_hall_g0_r1_lo + Q.frac 1 2) + Q.ofInt 3 * f24_hall_g1_r1_lo + Q.ofInt 18 * f24_hall_O3_76) / Q.ofInt 24

def f24_hall_g0_m4_lo : Q := fivLoQ (fivGainList prof_f24_hall (Q.frac 5 2) (Q.frac 3 2) S0_HEX_FIV (Q.frac 477 500))
def f24_hall_g1_m4_lo : Q := fivLoQ (fivGainList prof_f24_hall (Q.frac 7 2) (Q.frac 5 2) S1_HEX_FIV (Q.frac 479 500))
def f24_hall_l3_m4 : Q :=
  Q.ofInt 4 * f24_hall_rate -
    (Q.ofInt 3 * (f24_hall_g0_m4_lo + Q.frac 1 2) + Q.ofInt 3 * f24_hall_g1_m4_lo + Q.ofInt 18 * f24_hall_O3_76) / Q.ofInt 24

def f24_hall_l3_r2 : Q :=
  (Q.frac 3 2 * f24_hall_g0_lo + Q.frac 1 2 * f24_hall_g1_lo) / Q.ofInt 24 - Q.frac 1 16 - Q.frac 3 4 * f24_hall_O3_76
def f24_hall_l3_m12 : Q := Q.ofInt 2 * f24_hall_rate - zeroWeightFpairQ prof_f24_hall (Q.frac 107 36) 3
def f24_hall_l3_Y : Q := -(zeroWeightFpairQ prof_f24_hall (Q.frac 5 4) 3)
def f24_hall_l3_u : Q :=
  -(Q.frac 1 4 * zeroWeightFpairQ prof_f24_hall (Q.frac 1 2) 3 +
    Q.frac 3 4 * zeroWeightFpairQ prof_f24_hall (Q.frac 3 2) 3)
def f24_hall_l3_k_all : Q :=
  -(Q.frac 1 4 * zeroWeightFpairQ prof_f24_hall (Q.frac 4 3) 3 +
    Q.frac 3 4 * zeroWeightFpairQ prof_f24_hall (Q.frac 19 9) 3)

def f24_hall_l2_max : Q :=
  let l2_X := Q.max (Q.ofInt 8 * f24_hall_rate - zeroWeightFpairQ prof_f24_hall (Q.frac 9 4) 2)
                    (Q.ofInt 4 * f24_hall_rate - Q.frac 3 4 * zeroWeightFpairQ prof_f24_hall (Q.frac 2 3) 2)
  let l2_Y := -(zeroWeightFpairQ prof_f24_hall (Q.frac 5 2) 2)
  let l2_K := -(zeroWeightFpairQ prof_f24_hall (Q.frac 15 4) 2)
  Q.max l2_X (Q.max l2_Y l2_K)

def f24_hall_l3_max : Q :=
  let l3_X := Q.max f24_hall_l3_m12 (Q.max f24_hall_l3_r1 (Q.max f24_hall_l3_m4 f24_hall_l3_r2))
  Q.max l3_X (Q.max f24_hall_l3_Y (Q.max f24_hall_l3_u f24_hall_l3_k_all))

def f24_hall_CH_raw : Q :=
  (fivHiQ R_f24_FIV + fivHiQ f24_hall_Phi + f24_hall_l2_max * L2_hi + f24_hall_l3_max * L3_hi +
    f24_hall_rate * L2_hi) / f24_hall_marg

def f24_hall_beta_raw : Q := (Q.frac 11 12 * f24_hall_L2r) / f24_hall_marg

theorem f24_hall_table2_cert :
    (fivPhiList prof_f24_hall).2.1 = Q.frac 124 105 ∧
    (fivPhiList prof_f24_hall).2.2 = f24_hall_L2r ∧
    fivHiQ f24_hall_Phi < -(Q.frac 294572 1000000) ∧
    Q.frac 48292 1000000 < f24_hall_rate ∧
    Q.frac 6626 1000000 < f24_hall_marg ∧
    -- Additive/small-valuation primes at X_0 and Y_0 are strictly dominated by `(11/12) L2/R`:
    f24_hall_rate + Q.frac 1 2 * f24_hall_L2r ≤ Q.frac 11 12 * f24_hall_L2r ∧
    Q.ofInt 2 * f24_hall_rate + Q.frac 1 4 * f24_hall_L2r ≤ Q.frac 11 12 * f24_hall_L2r ∧
    -- Theorem 2 higher-degree ceilings:
    f24_hall_CH_raw < Q.frac 37489 100 ∧
    f24_hall_CH_raw < 375 ∧
    f24_hall_beta_raw < Q.frac 446266 10000 ∧
    f24_hall_beta_raw < Q.frac 4463 100 := by decide

-- ----------------------------------------------------------------------------
-- 3C. Cover `f_{X_0(8)}` Profile A `[1, 8/5, 5/2, 3]` + All 8 Table-3 Tiers
-- ----------------------------------------------------------------------------
def prof_x08 : List (Q × Q × Nat) :=
  [(1, Q.frac 8 5, 1), (Q.frac 8 5, Q.frac 5 2, 2), (Q.frac 5 2, 3, 1)]

def x08_Phi : FIV := (fivPhiList prof_x08).1
def x08_L2r : Q := Q.frac 27 107

def x08_g0_inf_lo : Q := fivLoQ (fivGainList prof_x08 1 1 S0_EUC_FIV (Q.frac 43 80))
def x08_g1_inf_lo : Q := fivLoQ (fivGainList prof_x08 1 1 S1_EUC_FIV (Q.frac 113 250))
def x08_rate_inf : Q := (x08_g0_inf_lo + x08_g1_inf_lo) / Q.ofInt 6
def x08_marg_inf : Q := x08_rate_inf - Q.frac 1 12

def x08_lam2_hi : Q :=
  Q.max (-(zeroWeightFpairQ prof_x08 (Q.frac 31 8) 2))
        (Q.frac 5 3 * x08_g0_inf_lo + Q.frac 2 3 * x08_g1_inf_lo)

def x08_lam3_hi : Q :=
  Q.max (-(zeroWeightFpairQ prof_x08 (Q.frac 23 12) 3))
        (Q.frac 7 6 * x08_g0_inf_lo + Q.frac 5 6 * x08_g1_inf_lo)

/-- Exact finite-`m_base` certification structure for `f_{X_0(8)}`. -/
structure X08Tier where
  m_base : Nat
  rate_lo : Q
  marg_lo : Q
  CH_hi : Q
  ce3_hi : Q
  ce2_hi : Q
  ce3m2_hi : Q

def buildX08Tier (m_base : Nat) (w4 w2 : Q) : X08Tier :=
  let c4 := Q.frac m_base 4
  let d4 := c4 - 1
  let c2 := Q.frac m_base 2
  let d2 := c2 - 1
  let g4 := fivLoQ (fivGainList prof_x08 c4 d4 S0_EUC_FIV w4)
  let g2 := fivLoQ (fivGainList prof_x08 c2 d2 S1_EUC_FIV w2)
  let rate := (Q.frac 2 3 * g4 + Q.frac 1 3 * g2) / Q.ofNat m_base
  let marg := rate - Q.frac 1 12
  let C_num := fivHiQ R_x08_FIV + fivHiQ x08_Phi + x08_lam2_hi * L2_hi + x08_lam3_hi * L3_hi + rate * L2_hi
  { m_base := m_base
    rate_lo := rate
    marg_lo := marg
    CH_hi := C_num / marg
    ce3_hi := (Q.frac 2 3 * x08_L2r) / marg
    ce2_hi := (Q.frac 1 2 * x08_L2r) / marg
    ce3m2_hi := (Q.frac 1 3 * x08_L2r) / marg }

def x08_t12   : X08Tier := buildX08Tier 12   (Q.frac 739 400)     (Q.frac 5103 2000)
def x08_t15   : X08Tier := buildX08Tier 15   (Q.frac 1097 500)    (Q.frac 3317 1000)
def x08_t24   : X08Tier := buildX08Tier 24   (Q.frac 3233 1000)   (Q.frac 5403 1000)
def x08_t63   : X08Tier := buildX08Tier 63   (Q.frac 1689 200)    (Q.frac 28449 2000)
def x08_t124  : X08Tier := buildX08Tier 124  (Q.frac 16647 1000)  (Q.frac 3501 125)
def x08_t440  : X08Tier := buildX08Tier 440  (Q.frac 59099 1000)  (Q.frac 19879 200)
def x08_t1023 : X08Tier := buildX08Tier 1023 (Q.frac 274819 2000) (Q.frac 28887 125)
def x08_t2000 : X08Tier := buildX08Tier 2000 (Q.frac 134321 500)  (Q.frac 451801 1000)

/-- Clean outward-rounded Table-3 ceilings `(CH, ce3, ce2, ce3m2)` for `f_{X_0(8)}` by `m_b ≥ 12`. -/
def X08_clean_bounds (m_b : Nat) : Q × Q × Q × Q :=
  if m_b ≥ 2000 then (Q.frac 13370 100, Q.frac 1371 100, Q.frac 1029 100, Q.frac 686 100)
  else if m_b ≥ 1023 then (Q.frac 13372 100, Q.frac 1372 100, Q.frac 1029 100, Q.frac 686 100)
  else if m_b ≥ 440 then (Q.frac 13381 100, Q.frac 1373 100, Q.frac 1030 100, Q.frac 687 100)
  else if m_b ≥ 124 then (Q.frac 13508 100, Q.frac 1386 100, Q.frac 1040 100, Q.frac 693 100)
  else if m_b ≥ 63 then (Q.frac 13923 100, Q.frac 1428 100, Q.frac 1071 100, Q.frac 714 100)
  else if m_b ≥ 24 then (Q.frac 18399 100, Q.frac 1890 100, Q.frac 1418 100, Q.frac 945 100)
  else if m_b ≥ 15 then (Q.frac 33049 100, Q.frac 3399 100, Q.frac 2550 100, Q.frac 1700 100)
  else (Q.frac 73267 100, Q.frac 7543 100, Q.frac 5658 100, Q.frac 3772 100)

/-- Certify ALL 8 rows of `paper.tex` Table 3 and asymptotic `f_{X_0(8)}` constants by `decide`! -/
theorem fX08_table3_cert :
    (fivPhiList prof_x08).2.1 = Q.frac 107 120 ∧
    (fivPhiList prof_x08).2.2 = x08_L2r ∧
    fivHiQ x08_Phi < -(Q.frac 345442 1000000) ∧
    Q.frac 95608 1000000 < x08_rate_inf ∧
    (Q.frac 2 3 * x08_L2r) / x08_marg_inf < Q.frac 137046 10000 ∧
    -- m = 12 (Mordell powerful EDS):
    Q.frac 85563 1000000 < x08_t12.rate_lo ∧ Q.frac 2230 1000000 < x08_t12.marg_lo ∧
    x08_t12.CH_hi < Q.frac 73267 100 ∧ x08_t12.ce3_hi < Q.frac 7543 100 ∧
    x08_t12.ce2_hi < Q.frac 5658 100 ∧ x08_t12.ce3m2_hi < Q.frac 3772 100 ∧
    -- m = 15:
    Q.frac 88283 1000000 < x08_t15.rate_lo ∧ Q.frac 4950 1000000 < x08_t15.marg_lo ∧
    x08_t15.CH_hi < Q.frac 33049 100 ∧ x08_t15.ce3_hi < Q.frac 3399 100 ∧
    x08_t15.ce2_hi < Q.frac 2550 100 ∧ x08_t15.ce3m2_hi < Q.frac 1700 100 ∧
    -- m = 24:
    Q.frac 92239 1000000 < x08_t24.rate_lo ∧ Q.frac 8906 1000000 < x08_t24.marg_lo ∧
    x08_t24.CH_hi < Q.frac 18399 100 ∧ x08_t24.ce3_hi < Q.frac 1890 100 ∧
    x08_t24.ce2_hi < Q.frac 1418 100 ∧ x08_t24.ce3m2_hi < Q.frac 945 100 ∧
    -- m = 63:
    Q.frac 95118 1000000 < x08_t63.rate_lo ∧ Q.frac 11784 1000000 < x08_t63.marg_lo ∧
    x08_t63.CH_hi < Q.frac 13923 100 ∧ x08_t63.ce3_hi < Q.frac 1428 100 ∧
    x08_t63.ce2_hi < Q.frac 1071 100 ∧ x08_t63.ce3m2_hi < Q.frac 714 100 ∧
    -- m = 124:
    Q.frac 95481 1000000 < x08_t124.rate_lo ∧ Q.frac 12148 1000000 < x08_t124.marg_lo ∧
    x08_t124.CH_hi < Q.frac 13508 100 ∧ x08_t124.ce3_hi < Q.frac 1386 100 ∧
    x08_t124.ce2_hi < Q.frac 1040 100 ∧ x08_t124.ce3m2_hi < Q.frac 693 100 ∧
    -- m = 440:
    Q.frac 95598 1000000 < x08_t440.rate_lo ∧ Q.frac 12264 1000000 < x08_t440.marg_lo ∧
    x08_t440.CH_hi < Q.frac 13381 100 ∧ x08_t440.ce3_hi < Q.frac 1373 100 ∧
    x08_t440.ce2_hi < Q.frac 1030 100 ∧ x08_t440.ce3m2_hi < Q.frac 687 100 ∧
    -- m = 1023:
    Q.frac 95606 1000000 < x08_t1023.rate_lo ∧ Q.frac 12273 1000000 < x08_t1023.marg_lo ∧
    x08_t1023.CH_hi < Q.frac 13372 100 ∧ x08_t1023.ce3_hi < Q.frac 1372 100 ∧
    x08_t1023.ce2_hi < Q.frac 1029 100 ∧ x08_t1023.ce3m2_hi < Q.frac 686 100 ∧
    -- m = 2000:
    Q.frac 95607 1000000 < x08_t2000.rate_lo ∧ Q.frac 12274 1000000 < x08_t2000.marg_lo ∧
    x08_t2000.CH_hi < Q.frac 13370 100 ∧ x08_t2000.ce3_hi < Q.frac 1371 100 ∧
    x08_t2000.ce2_hi < Q.frac 1029 100 ∧ x08_t2000.ce3m2_hi < Q.frac 686 100 := by decide

-- ----------------------------------------------------------------------------
-- 3D. Cover `f_18` Profile `[1, 11/10, 19/10, 5]` (Theorem 2 & Section 7 Szpiro)
-- ----------------------------------------------------------------------------
def prof_f18 : List (Q × Q × Nat) :=
  [(1, Q.frac 11 10, 1), (Q.frac 11 10, Q.frac 19 10, 2), (Q.frac 19 10, 5, 1)]

def f18_Phi : FIV := (fivPhiList prof_f18).1
def f18_L2r : Q := Q.frac 100 309

def f18_g0_lo : Q := fivLoQ (fivGainList prof_f18 2 1 S0_HEX_FIV (Q.frac 759 1000))
def f18_g1_lo : Q := fivLoQ (fivGainList prof_f18 2 1 S1_HEX_FIV (Q.frac 1153 2000))
def f18_rate : Q := (f18_g0_lo + f18_g1_lo) / Q.ofInt 12
def f18_marg : Q := f18_rate - Q.frac 1 18
def f18_Lk : Q := Q.frac 8 9 * f18_L2r
def f18_Lx : Q := Q.frac 2 3 * f18_L2r
def f18_beta_raw : Q := f18_Lk / f18_marg
def f18_betaS_raw : Q := f18_Lx / f18_marg

def f18_l2_max : Q :=
  Q.max (Q.ofInt 3 * f18_rate - zeroWeightFpairQ prof_f18 (Q.frac 35 12) 2)
        (f18_rate - Q.frac 2 3 * zeroWeightFpairQ prof_f18 (Q.frac 35 12) 2)

def f18_O3_half : Q := zeroWeightFpairQ prof_f18 (Q.frac 1 2) 3
def f18_g0_m4_lo : Q := fivLoQ (fivGainList prof_f18 (Q.frac 3 2) (Q.frac 1 2) S0_HEX_FIV (Q.frac 19 40))
def f18_g1_m4_lo : Q := fivLoQ (fivGainList prof_f18 (Q.frac 5 2) (Q.frac 3 2) S1_HEX_FIV (Q.frac 789 1000))
def f18_l3_m4 : Q :=
  Q.ofInt 4 * f18_rate -
    (Q.ofInt 3 * (f18_g0_m4_lo + Q.frac 1 2) + Q.ofInt 3 * f18_g1_m4_lo + Q.ofInt 12 * f18_O3_half) / Q.ofInt 18
def f18_l3_m5 : Q :=
  (Q.frac 5 24 * f18_g0_lo + Q.frac 3 24 * f18_g1_lo) - Q.frac 1 12 - Q.frac 2 3 * f18_O3_half
def f18_l3_max : Q :=
  Q.max (Q.ofInt 3 * f18_rate - zeroWeightFpairQ prof_f18 (Q.frac 107 36) 3)
        (Q.max f18_l3_m4 f18_l3_m5)

def f18_C_glob_raw : Q :=
  (fivHiQ R_f18_glob_FIV + fivHiQ f18_Phi + f18_l2_max * L2_hi + f18_l3_max * L3_hi + f18_rate * L2_hi) / f18_marg

def f18_C_YgeX_raw : Q :=
  (fivHiQ R_f18_YgeX_FIV + fivHiQ f18_Phi + f18_l2_max * L2_hi + f18_l3_max * L3_hi + f18_rate * L2_hi) / f18_marg

theorem f18_table2_and_thm2_cert :
    (fivPhiList prof_f18).2.1 = Q.frac 1236 1045 ∧
    (fivPhiList prof_f18).2.2 = f18_L2r ∧
    fivHiQ f18_Phi < -(Q.frac 248821 1000000) ∧
    Q.frac 57635 1000000 < f18_rate ∧
    Q.frac 2080 1000000 < f18_marg ∧
    -- `v_p(Y_0) = 1` loss is strictly `≤ Lk_18`:
    f18_rate + Q.frac 1 3 * f18_L2r ≤ f18_Lk ∧
    -- `paper.tex` Proposition 2.7 & Theorem 2 ceilings:
    f18_C_glob_raw < Q.frac 114962 100 ∧
    f18_C_glob_raw < 1150 ∧
    f18_C_YgeX_raw < Q.frac 114945 100 ∧
    f18_beta_raw < Q.frac 1382897 10000 ∧
    f18_beta_raw < Q.frac 13829 100 ∧
    f18_betaS_raw < Q.frac 1037173 10000 ∧
    f18_betaS_raw < Q.frac 10372 100 ∧
    -- Strict dominance of Regime 2 (`f_24_hall`) by Regime 1 (`f_18`) in EVERY term:
    f24_hall_CH_raw < f18_C_glob_raw ∧
    f24_hall_beta_raw < f18_betaS_raw ∧
    f18_betaS_raw < f18_beta_raw ∧
    -- Clean Theorem 2 quadratic ceilings (`h(w_{n-1}) ≤ 575 + 69.15 log rad_{>3}(...) + (1/2) h(c') + 51.86 log rad_{>3}(P_{S'})`):
    f18_C_glob_raw / Q.ofInt 2 < 575 ∧
    f18_beta_raw / Q.ofInt 2 < Q.frac 6915 100 ∧
    f18_betaS_raw / Q.ofInt 2 < Q.frac 5186 100 := by decide

-- ============================================================================
-- PART 4: SOUND `[RealLogField R]` RATIONAL LOG BRACKETS (11 CONCRETE INTEGERS)
-- ============================================================================

def L2_lo_Q : Q := Q.frac 693147 1000000
def L2_hi_Q : Q := Q.frac 693148 1000000
def L3_hi_Q : Q := Q.frac 1098613 1000000
def L5_lo_Q : Q := Q.frac 1609437 1000000
def L5_hi_Q : Q := Q.frac 1609438 1000000
def L7_hi_Q : Q := Q.frac 1945911 1000000
def L11_lo_Q : Q := Q.frac 2397895 1000000
def L11_hi_Q : Q := Q.frac 2397896 1000000
def L13_hi_Q : Q := Q.frac 2564950 1000000
def L17_hi_Q : Q := Q.frac 2833214 1000000
def L19_hi_Q : Q := Q.frac 2944439 1000000
def L21_hi_Q : Q := Q.frac 3044524 1000000 -- ≥ L3_hi_Q + L7_hi_Q
def L23_hi_Q : Q := Q.frac 3135495 1000000
def L29_hi_Q : Q := Q.frac 3367296 1000000
def L31_hi_Q : Q := Q.frac 3433988 1000000
def L677_lo_Q : Q := Q.frac 6517671 1000000
def L1446_lo_Q : Q := Q.frac 7276556 1000000
def LU12_hi_Q : Q := Q.frac 14907147 1000000
def L786856_lo_Q : Q := Q.frac 13575800 1000000

def R52_Q : Q := L5_hi_Q / L2_lo_Q
def R32_Q : Q := L3_hi_Q / L2_lo_Q

/-- Exact upper bound on `log(radGt3 d)` for `3 ≤ d ≤ 31` (`radGt3 d ∈ {1,5,7,11,13,17,19,23,29,31}`). -/
def logRadGt3HiQ (d : Nat) : Q :=
  match radGt3 d with
  | 1 => 0
  | 5 => L5_hi_Q
  | 7 => L7_hi_Q
  | 11 => L11_hi_Q
  | 13 => L13_hi_Q
  | 17 => L17_hi_Q
  | 19 => L19_hi_Q
  | 23 => L23_hi_Q
  | 29 => L29_hi_Q
  | 31 => L31_hi_Q
  | _ => L31_hi_Q

/-- Pure-kernel `decide` verification of all 11 concrete `logLo`/`logHi` brackets (using `N = 4`). -/
theorem concrete_log_brackets_cert :
    L2_lo_Q ≤ L2_lo ∧ L2_hi ≤ L2_hi_Q ∧
    L3_hi ≤ L3_hi_Q ∧
    L5_lo_Q ≤ L5_lo ∧ L5_hi ≤ L5_hi_Q ∧
    L7_hi ≤ L7_hi_Q ∧
    L3_hi_Q + L7_hi_Q ≤ L21_hi_Q ∧
    L11_lo_Q ≤ logLo (Q.ofNat 11) 4 ∧ logHi (Q.ofNat 11) 4 ≤ L11_hi_Q ∧
    logHi (Q.ofNat 13) 4 ≤ L13_hi_Q ∧
    logHi (Q.ofNat 17) 4 ≤ L17_hi_Q ∧
    logHi (Q.ofNat 19) 4 ≤ L19_hi_Q ∧
    logHi (Q.ofNat 23) 4 ≤ L23_hi_Q ∧
    logHi (Q.ofNat 29) 4 ≤ L29_hi_Q ∧
    logHi (Q.ofNat 31) 4 ≤ L31_hi_Q ∧
    L677_lo_Q ≤ logLo (Q.ofNat 677) 4 ∧
    L1446_lo_Q ≤ logLo (Q.ofNat 1446) 4 ∧
    logHi (Q.ofNat 2979145) 4 ≤ LU12_hi_Q ∧
    L786856_lo_Q ≤ logLo (Q.ofNat 786856) 4 := by decide

section ConcreteLogSoundness

variable {R : Type} [RealLogField R]

theorem log2_bounds_R :
    RealLogField.ofQ (R := R) L2_lo_Q ≤ RealLogField.log (ofNatR 2) ∧
    RealLogField.log (ofNatR (R := R) 2) ≤ RealLogField.ofQ L2_hi_Q := by
  have ⟨h1, h2⟩ := RealLogField.log_L2_bounds (R := R)
  have hc := concrete_log_brackets_cert
  exact ⟨RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr hc.1) h1,
         RealLogField.le_trans h2 (RealLogField.ofQ_le_iff.mpr hc.2.1)⟩

theorem log3_hi_R : RealLogField.log (ofNatR (R := R) 3) ≤ RealLogField.ofQ L3_hi_Q :=
  RealLogField.le_trans (RealLogField.log_L3_bounds (R := R)).2
    (RealLogField.ofQ_le_iff.mpr concrete_log_brackets_cert.2.2.1)

theorem log5_bounds_R :
    RealLogField.ofQ (R := R) L5_lo_Q ≤ RealLogField.log (ofNatR 5) ∧
    RealLogField.log (ofNatR (R := R) 5) ≤ RealLogField.ofQ L5_hi_Q := by
  have ⟨h1, h2⟩ := RealLogField.log_L5_bounds (R := R)
  have hc := concrete_log_brackets_cert
  exact ⟨RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr hc.2.2.2.1) h1,
         RealLogField.le_trans h2 (RealLogField.ofQ_le_iff.mpr hc.2.2.2.2.1)⟩

theorem log7_hi_R : RealLogField.log (ofNatR (R := R) 7) ≤ RealLogField.ofQ L7_hi_Q :=
  RealLogField.le_trans (RealLogField.log_L7_bounds (R := R)).2
    (RealLogField.ofQ_le_iff.mpr concrete_log_brackets_cert.2.2.2.2.2.1)

theorem log21_hi_R : RealLogField.log (ofNatR (R := R) 21) ≤ RealLogField.ofQ L21_hi_Q := by
  have h21 : ofNatR (R := R) 21 = ofNatR 3 * ofNatR 7 := by rw [← ofNatR_mul]
  rw [h21, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (by decide))]
  have hsum := add_le_add' (log3_hi_R (R := R)) (log7_hi_R (R := R))
  rw [← RealLogField.ofQ_add] at hsum
  exact RealLogField.le_trans hsum (RealLogField.ofQ_le_iff.mpr concrete_log_brackets_cert.2.2.2.2.2.2.1)

theorem log_ofNat_lo_of_logLo {m : Nat} {q : Q} (hm : m > 0) (h : q ≤ logLo (Q.ofNat m) 4) :
    RealLogField.ofQ (R := R) q ≤ RealLogField.log (ofNatR m) :=
  RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr h)
    (RealLogField.log_ofQ_bounds (R := R) (Q.ofNat m) (by
      show (0 : Int) * (Q.ofNat m).den < (Q.ofNat m).num * 1; simp [Q.ofNat]; omega) 4).1

theorem log_ofNat_hi_of_logHi {m : Nat} {q : Q} (hm : m > 0) (h : logHi (Q.ofNat m) 4 ≤ q) :
    RealLogField.log (ofNatR (R := R) m) ≤ RealLogField.ofQ q :=
  RealLogField.le_trans
    (RealLogField.log_ofQ_bounds (R := R) (Q.ofNat m) (by
      show (0 : Int) * (Q.ofNat m).den < (Q.ofNat m).num * 1; simp [Q.ofNat]; omega) 4).2
    (RealLogField.ofQ_le_iff.mpr h)

theorem log11_lo_R : RealLogField.ofQ (R := R) L11_lo_Q ≤ RealLogField.log (ofNatR 11) :=
  log_ofNat_lo_of_logLo (by decide) (by decide)

theorem log677_lo_R : RealLogField.ofQ (R := R) L677_lo_Q ≤ RealLogField.log (ofNatR 677) :=
  log_ofNat_lo_of_logLo (by decide) (by decide)

theorem log1446_lo_R : RealLogField.ofQ (R := R) L1446_lo_Q ≤ RealLogField.log (ofNatR 1446) :=
  log_ofNat_lo_of_logLo (by decide) (by decide)

theorem logU12_hi_R : RealLogField.log (ofNatR (R := R) 2979145) ≤ RealLogField.ofQ LU12_hi_Q :=
  log_ofNat_hi_of_logHi (by decide) (by decide)

theorem log786856_lo_R : RealLogField.ofQ (R := R) L786856_lo_Q ≤ RealLogField.log (ofNatR 786856) :=
  log_ofNat_lo_of_logLo (by decide) (by decide)

/-- Soundness of `logRadGt3HiQ d` for EVERY `3 ≤ d ≤ 31` over any `[RealLogField R]`. -/
theorem log_radGt3_le_hiQ {d : Nat} (hd3 : 3 ≤ d) (hd31 : d ≤ 31) :
    RealLogField.log (ofNatR (R := R) (radGt3 d)) ≤ RealLogField.ofQ (logRadGt3HiQ d) := by
  have hall : (List.range 29).all (fun k =>
    let r := radGt3 (k + 3)
    r == 1 || r == 5 || r == 7 || r == 11 || r == 13 ||
    r == 17 || r == 19 || r == 23 || r == 29 || r == 31) = true := by decide
  have hmem : d - 3 ∈ List.range 29 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall (d - 3) hmem
  have heq : d - 3 + 3 = d := by omega
  rw [heq] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  unfold logRadGt3HiQ
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · rw [h]; simp only [ofNatR_one, RealLogField.log_one, RealLogField.ofQ_zero]; exact RealLogField.le_refl 0
  · rw [h]; exact (log5_bounds_R (R := R)).2
  · rw [h]; exact log7_hi_R
  · rw [h]; exact log_ofNat_hi_of_logHi (by decide) (by decide)
  · rw [h]; exact log_ofNat_hi_of_logHi (by decide) (by decide)
  · rw [h]; exact log_ofNat_hi_of_logHi (by decide) (by decide)
  · rw [h]; exact log_ofNat_hi_of_logHi (by decide) (by decide)
  · rw [h]; exact log_ofNat_hi_of_logHi (by decide) (by decide)
  · rw [h]; exact log_ofNat_hi_of_logHi (by decide) (by decide)
  · rw [h]; exact log_ofNat_hi_of_logHi (by decide) (by decide)

theorem ratio_log5_log2_R :
    RealLogField.log (ofNatR (R := R) 5) / RealLogField.log (ofNatR 2) ≤ RealLogField.ofQ R52_Q := by
  have hL2_pos : (0 : R) < RealLogField.ofQ L2_lo_Q := ofQ_pos (by decide)
  have h5 := (log5_bounds_R (R := R)).2
  have h2 := (log2_bounds_R (R := R)).1
  have h2pos := lt_of_lt_of_le' hL2_pos h2
  have hstep1 := div_le_div_of_pos_right h2pos h5
  have hdiv_eq : RealLogField.ofQ (R := R) R52_Q = RealLogField.ofQ L5_hi_Q / RealLogField.ofQ L2_lo_Q :=
    ofQ_div L5_hi_Q L2_lo_Q (by decide)
  have hstep2 : RealLogField.ofQ (R := R) L5_hi_Q / RealLogField.log (ofNatR 2) ≤ RealLogField.ofQ R52_Q := by
    apply div_le_of_le_mul' h2pos
    have hmul := mul_le_mul_of_nonneg_left' (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ R52_Q)) h2
    have hcan : RealLogField.ofQ (R := R) R52_Q * RealLogField.ofQ L2_lo_Q = RealLogField.ofQ L5_hi_Q := by
      rw [hdiv_eq, div_mul_cancel' (ne_of_gt hL2_pos)]
    rwa [hcan] at hmul
  exact RealLogField.le_trans hstep1 hstep2

theorem ratio_log3_log2_R :
    RealLogField.log (ofNatR (R := R) 3) / RealLogField.log (ofNatR 2) ≤ RealLogField.ofQ R32_Q := by
  have hL2_pos : (0 : R) < RealLogField.ofQ L2_lo_Q := ofQ_pos (by decide)
  have h3 := log3_hi_R (R := R)
  have h2 := (log2_bounds_R (R := R)).1
  have h2pos := lt_of_lt_of_le' hL2_pos h2
  have hstep1 := div_le_div_of_pos_right h2pos h3
  have hdiv_eq : RealLogField.ofQ (R := R) R32_Q = RealLogField.ofQ L3_hi_Q / RealLogField.ofQ L2_lo_Q :=
    ofQ_div L3_hi_Q L2_lo_Q (by decide)
  have hstep2 : RealLogField.ofQ (R := R) L3_hi_Q / RealLogField.log (ofNatR 2) ≤ RealLogField.ofQ R32_Q := by
    apply div_le_of_le_mul' h2pos
    have hmul := mul_le_mul_of_nonneg_left' (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ R32_Q)) h2
    have hcan : RealLogField.ofQ (R := R) R32_Q * RealLogField.ofQ L2_lo_Q = RealLogField.ofQ L3_hi_Q := by
      rw [hdiv_eq, div_mul_cancel' (ne_of_gt hL2_pos)]
    rwa [hcan] at hmul
  exact RealLogField.le_trans hstep1 hstep2

end ConcreteLogSoundness

-- ============================================================================
-- PART 5: COMPLETE THEOREM 1A CUTOFF CERTIFICATION (TABLE 1 + INFINITE TAILS)
-- ============================================================================

/-- Exact pure-ATG cutoff `N_0^ATG(d)` (ALL non-PCF `c ∈ Q`, `p ∥ A_n`, `p ∤ d`) matching Table 1! -/
def N0_ATG (d : Nat) : Nat :=
  if d == 2 then 11
  else if d == 3 then 8
  else if d == 4 then 7
  else if d ≤ 7 then 6
  else if d ≤ 17 then 5
  else if d == 18 then 4
  else if d == 19 then 5
  else 4

/-- Exact witnessed cutoff `N_0(d)` (with the 5 modular witnesses `(3,7,1181), (5,5,13), (6,5,41), (7,5,257), (19,4,5)`):
    `N_0(d) = 4` for EVERY `d ≥ 18` to infinity! -/
def N0_witnessed (d : Nat) : Nat :=
  if d == 2 then 11
  else if d == 3 then 7
  else if d == 4 then 7
  else if d ≤ 8 then 5
  else if d ≤ 17 then 5
  else 4

/-- Exact Galois-mode cutoff `N_0^gal(d)` (`c ≠ ±1`, `p ∥ A_n`, `p ∤ d`):
    `N_0^gal(d) = 3` for EVERY `d ≥ 20` (hence EVERY odd prime `d ≥ 23`) to infinity! -/
def N0_gal (d : Nat) : Nat :=
  if d == 2 then 11
  else if d == 3 then 7
  else if d == 4 then 6
  else if d ≤ 8 then 5
  else if d ≤ 17 then 4
  else if d == 18 then 3
  else if d == 19 then 4
  else 3

-- ----------------------------------------------------------------------------
-- 5A. Degree `d = 2` (Mandelbrot `z^2 + c`): EVERY `11 ≤ n ≤ 24` + Tail `n ≥ 24`
-- ----------------------------------------------------------------------------
def d2_lhs_B1 (n : Nat) : Q :=
  let mb := 2 ^ (n - 1) - 1
  let rU := Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))
  F24_cU_d2_Q * rU + F24_ca_d2_Q * (R52_Q / Q.ofNat mb) +
    F24_CH_clean 1 60 false / (Q.ofNat mb * L2_lo_Q)

def d2_lhs_B2 (n : Nat) : Q :=
  let rU := Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))
  let den := Q.ofNat (2 ^ (n - 1)) - R32_Q
  F24_cU_d2_Q * rU + F24_ca_d2_Q * (R32_Q / den) +
    F24_CH_clean 1 60 false / (den * L2_lo_Q)

def d2_lhs_R2 (n : Nat) : Q :=
  let mb := 2 ^ (n - 1) - 1
  let rU := Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))
  let (Cx, ce3, ce2, _) := X08_clean_bounds mb
  ce3 * rU + ce2 * (R52_Q / Q.ofNat mb) + Cx / (Q.ofNat mb * L2_lo_Q)

def d2_lhs_c1 (n : Nat) : Q :=
  if n == 12 then
    (F24_cU_d2_Q * LU12_hi_Q + F24_CH_clean 1 60 true) /
      (Q.ofNat 1184 * L2_lo_Q + L786856_lo_Q)
  else
    let rU := Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))
    F24_cU_d2_Q * rU + F24_CH_clean 1 60 true / (Q.ofNat (2 ^ (n - 5)) * L677_lo_Q)

def d2_lhs_c2 (n : Nat) : Q :=
  let rU := Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))
  F24_cU_d2_Q * rU + F24_CH_clean 1 60 true / (Q.ofNat (2 ^ (n - 4)) * L1446_lo_Q - L2_hi_Q)

theorem d2_range_11_24_cert :
    (List.range 14).all (fun k =>
      let n := k + 11
      decide (d2_lhs_B1 n < 1) &&
      decide (d2_lhs_B2 n < 1) &&
      decide (d2_lhs_R2 n < 1) &&
      decide (d2_lhs_c1 n < 1) &&
      decide (d2_lhs_c2 n < 1)) = true ∧
    d2_lhs_c1 12 < Q.frac 97903 100000 := by decide

theorem d2_range_11_24_sound {n : Nat} (h1 : 11 ≤ n) (h2 : n ≤ 24) :
    d2_lhs_B1 n < 1 ∧ d2_lhs_B2 n < 1 ∧ d2_lhs_R2 n < 1 ∧ d2_lhs_c1 n < 1 ∧ d2_lhs_c2 n < 1 := by
  have h := List.all_eq_true.mp d2_range_11_24_cert.1 (n - 11) (List.mem_range.mpr (by omega))
  have heq : n - 11 + 11 = n := by omega
  rw [heq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Infinite tail certification for `d = 2, n ≥ 24`: `r_U ≤ 1 / 2048`, `m_b ≥ 2^23 - 1`. -/
def d2_tail_B1 : Q :=
  let mb := 2 ^ 23 - 1
  F24_cU_d2_Q * Q.frac 1 2048 + F24_ca_d2_Q * (R52_Q / Q.ofNat mb) +
    F24_CH_clean 1 60 false / (Q.ofNat mb * L2_lo_Q)

def d2_tail_B2 : Q :=
  let den := Q.ofNat (2 ^ 23) - R32_Q
  F24_cU_d2_Q * Q.frac 1 2048 + F24_ca_d2_Q * (R32_Q / den) +
    F24_CH_clean 1 60 false / (den * L2_lo_Q)

def d2_tail_R2 : Q :=
  let mb := 2 ^ 23 - 1
  let (Cx, ce3, ce2, _) := X08_clean_bounds mb
  ce3 * Q.frac 1 2048 + ce2 * (R52_Q / Q.ofNat mb) + Cx / (Q.ofNat mb * L2_lo_Q)

def d2_tail_c1 : Q :=
  F24_cU_d2_Q * Q.frac 1 2048 + F24_CH_clean 1 60 true / (Q.ofNat (2 ^ 19) * L677_lo_Q)

def d2_tail_c2 : Q :=
  F24_cU_d2_Q * Q.frac 1 2048 + F24_CH_clean 1 60 true / (Q.ofNat (2 ^ 20) * L1446_lo_Q - L2_hi_Q)

theorem d2_tail_cert :
    d2_tail_B1 < 1 ∧ d2_tail_B2 < 1 ∧ d2_tail_R2 < 1 ∧ d2_tail_c1 < 1 ∧ d2_tail_c2 < 1 := by decide

-- ----------------------------------------------------------------------------
-- 5B. Degrees `3 ≤ d ≤ 31`: EVERY `(d, n)` up to `n = 18` + Tail `n ≥ 18`
-- ----------------------------------------------------------------------------
def d3_lhs_B1 (d n : Nat) : Q :=
  let mb := d ^ (n - 1) - 1
  let rU := Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))
  let ca := if d == 3 then F24_ca_d3_Q else 0
  let cb := if mb < 18 then F24_cb_small_Q else 0
  F24_cU_d3_Q * rU + ca * (R52_Q / Q.ofNat mb) + cb * (1 / Q.ofNat mb) +
    (F24_CH_clean (d - 1) mb false + F24_cU_d3_Q * logRadGt3HiQ d) / (Q.ofNat mb * L2_lo_Q)

def d3_lhs_B2 (d n : Nat) : Q :=
  let mb := d ^ (n - 1) - 1
  let rU := Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))
  let den := Q.ofNat (d ^ (n - 1)) - R32_Q
  let ca := if d == 3 then F24_ca_d3_Q else 0
  let cb := if mb < 18 then F24_cb_small_Q else 0
  F24_cU_d3_Q * rU + ca * (R32_Q / den) + cb * (1 / den) +
    (F24_CH_clean (d - 1) mb false + F24_cU_d3_Q * logRadGt3HiQ d) / (den * L2_lo_Q)

def d3_lhs_R2 (d n : Nat) : Q :=
  let mb := d ^ (n - 1) - 1
  let rU := Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))
  let (Cx, _, ce2, ce3m2) := X08_clean_bounds mb
  let ca := if d == 3 then ce3m2 else 0
  ce2 * rU + ca * (R52_Q / Q.ofNat mb) +
    (Cx + ce2 * logRadGt3HiQ d) / (Q.ofNat mb * L2_lo_Q)

def d3_lhs_c2 (d n : Nat) : Q :=
  let mb := d ^ (n - 1) - 1
  let rU := Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))
  let Hlo :=
    if d == 3 && n == 7 then Q.ofNat 242 * L2_lo_Q + Q.ofNat 243 * L5_lo_Q
    else Q.ofNat (d ^ (n - 2) * (d - 1)) * L2_lo_Q
  F24_cU_d3_Q * rU + (F24_CH_clean (d - 1) mb true + F24_cU_d3_Q * logRadGt3HiQ d) / Hlo

def d3_lhs_c1 (d n : Nat) : Q :=
  let mb := d ^ (n - 1) - 1
  let rU := Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))
  let Hlo := Q.ofNat (d ^ (n - 2)) * L2_lo_Q
  F24_cU_d3_Q * rU + (F24_CH_clean (d - 1) mb true + F24_cU_d3_Q * logRadGt3HiQ d) / Hlo

-- Fast tail bounds for `3 ≤ d ≤ 31, n ≥ 18` (`r_U ≤ 1 / ((d-1)*d^8)`, `m_b ≥ d^17 - 1`, `H_c1 ≥ d^16 * L2_lo`):
def d3_tail_B1 (d : Nat) : Q :=
  let mt := d ^ 17 - 1
  let rUt := 1 / Q.ofNat ((d - 1) * d ^ 8)
  let ca := if d == 3 then F24_ca_d3_Q else 0
  F24_cU_d3_Q * rUt + ca * (R52_Q / Q.ofNat mt) +
    (F24_CH_clean (d - 1) 60 false + F24_cU_d3_Q * logRadGt3HiQ d) / (Q.ofNat mt * L2_lo_Q)

def d3_tail_B2 (d : Nat) : Q :=
  let rUt := 1 / Q.ofNat ((d - 1) * d ^ 8)
  let den := Q.ofNat (d ^ 17) - R32_Q
  let ca := if d == 3 then F24_ca_d3_Q else 0
  F24_cU_d3_Q * rUt + ca * (R32_Q / den) +
    (F24_CH_clean (d - 1) 60 false + F24_cU_d3_Q * logRadGt3HiQ d) / (den * L2_lo_Q)

def d3_tail_R2 (d : Nat) : Q :=
  let mt := d ^ 17 - 1
  let rUt := 1 / Q.ofNat ((d - 1) * d ^ 8)
  let (Cx, _, ce2, ce3m2) := X08_clean_bounds 2000
  let ca := if d == 3 then ce3m2 else 0
  ce2 * rUt + ca * (R52_Q / Q.ofNat mt) + (Cx + ce2 * logRadGt3HiQ d) / (Q.ofNat mt * L2_lo_Q)

def d3_tail_c1 (d : Nat) : Q :=
  let rUt := 1 / Q.ofNat ((d - 1) * d ^ 8)
  F24_cU_d3_Q * rUt +
    (F24_CH_clean (d - 1) 60 true + F24_cU_d3_Q * logRadGt3HiQ d) / (Q.ofNat (d ^ 16) * L2_lo_Q)

-- Check `3 ≤ d ≤ 20` individually (since `d ≥ 21` is ALREADY closed uniformly by the infinite-`d` theorem below!
-- Wait: we ALSO certify `21 ≤ d ≤ 31` for exact agreement with `paper.tex` Table 1 & `verify_arith_dynamics.py`!):
def checkOneD (d : Nat) : Bool :=
  let ng := N0_gal d
  let na := N0_ATG d
  ((List.range (19 - ng)).all fun k =>
    let n := k + ng
    decide (d3_lhs_B1 d n < 1) &&
    decide (d3_lhs_B2 d n < 1) &&
    decide (d3_lhs_R2 d n < 1) &&
    decide (d3_lhs_c2 d n < 1)) &&
  ((List.range (19 - na)).all fun k =>
    let n := k + na
    decide (d3_lhs_c1 d n < 1)) &&
  decide (d3_tail_B1 d < 1) &&
  decide (d3_tail_B2 d < 1) &&
  decide (d3_tail_R2 d < 1) &&
  decide (d3_tail_c1 d < 1)

theorem d3_to_20_cert :
    (List.range 18).all (fun k => checkOneD (k + 3)) = true := by decide

theorem d21_to_31_cert :
    (List.range 11).all (fun k => checkOneD (k + 21)) = true := by decide

theorem d3_range_sound {d : Nat} (hd3 : 3 ≤ d) (hd31 : d ≤ 31) :
    (∀ n : Nat, N0_gal d ≤ n → n ≤ 18 →
      d3_lhs_B1 d n < 1 ∧ d3_lhs_B2 d n < 1 ∧ d3_lhs_R2 d n < 1 ∧ d3_lhs_c2 d n < 1) ∧
    (∀ n : Nat, N0_ATG d ≤ n → n ≤ 18 → d3_lhs_c1 d n < 1) ∧
    (d3_tail_B1 d < 1 ∧ d3_tail_B2 d < 1 ∧ d3_tail_R2 d < 1 ∧ d3_tail_c1 d < 1) := by
  have hchk : checkOneD d = true := by
    by_cases h20 : d ≤ 20
    · have h := List.all_eq_true.mp d3_to_20_cert (d - 3) (List.mem_range.mpr (by omega))
      have heq : d - 3 + 3 = d := by omega
      rwa [heq] at h
    · have h := List.all_eq_true.mp d21_to_31_cert (d - 21) (List.mem_range.mpr (by omega))
      have heq : d - 21 + 21 = d := by omega
      rwa [heq] at h
  unfold checkOneD at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hgal, hc1⟩, htB1⟩, htB2⟩, htR2⟩, htc1⟩
  refine ⟨fun n hn1 hn2 => ?_, fun n hn1 hn2 => ?_, ⟨htB1, htB2, htR2, htc1⟩⟩
  · have h := hgal (n - N0_gal d) (List.mem_range.mpr (by omega))
    have heq : n - N0_gal d + N0_gal d = n := by omega
    rw [heq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · have h := hc1 (n - N0_ATG d) (List.mem_range.mpr (by omega))
    have heq : n - N0_ATG d + N0_ATG d = n := by omega
    rwa [heq] at h

-- ----------------------------------------------------------------------------
-- 5C. Infinite `d ≥ 21` Analytic Tail Certification (ALL `d ≥ 21 → ∞`!)
-- ----------------------------------------------------------------------------
def inf_d21_n3_B1 : Q :=
  (F24_CH_clean 9 60 false + F24_cU_d3_Q * L21_hi_Q) / (Q.ofNat 440 * L2_lo_Q)
def inf_d21_n3_B2 : Q :=
  (F24_CH_clean 9 60 false + F24_cU_d3_Q * L21_hi_Q) / ((Q.ofNat 441 - R32_Q) * L2_lo_Q)
def inf_d21_n3_R2 : Q :=
  let (Cx, _, ce2, _) := X08_clean_bounds 440
  (Cx + ce2 * L21_hi_Q) / (Q.ofNat 440 * L2_lo_Q)
def inf_d21_n3_c2 : Q :=
  (F24_CH_clean 9 60 true + F24_cU_d3_Q * L21_hi_Q) / (Q.ofNat 420 * L2_lo_Q)

def inf_d21_n4_B1 : Q :=
  F24_cU_d3_Q * Q.frac 1 441 +
    (F24_CH_clean 9 60 false + F24_cU_d3_Q * L21_hi_Q) / (Q.ofNat 9260 * L2_lo_Q)
def inf_d21_n4_B2 : Q :=
  F24_cU_d3_Q * Q.frac 1 441 +
    (F24_CH_clean 9 60 false + F24_cU_d3_Q * L21_hi_Q) / ((Q.ofNat 9261 - R32_Q) * L2_lo_Q)
def inf_d21_n4_R2 : Q :=
  let (Cx, _, ce2, _) := X08_clean_bounds 440
  ce2 * Q.frac 1 441 + (Cx + ce2 * L21_hi_Q) / (Q.ofNat 9260 * L2_lo_Q)
def inf_d21_n4_c1 : Q :=
  F24_cU_d3_Q * Q.frac 1 441 +
    (F24_CH_clean 9 60 true + F24_cU_d3_Q * L21_hi_Q) / (Q.ofNat 441 * L2_lo_Q)

theorem inf_d21_tail_cert :
    inf_d21_n3_B1 < 1 ∧ inf_d21_n3_B2 < 1 ∧ inf_d21_n3_R2 < 1 ∧ inf_d21_n3_c2 < 1 ∧
    inf_d21_n4_B1 < 1 ∧ inf_d21_n4_B2 < 1 ∧ inf_d21_n4_R2 < 1 ∧ inf_d21_n4_c1 < 1 := by decide

-- ============================================================================
-- PART 6: SECTION 7 COMPANION ELLIPTIC DYNAMICS CERTIFICATES (SZPIRO & MORDELL)
-- ============================================================================

/-- Mordell `f_{X_0(8)}` at `m_base = 12`: slope for prime `q ≥ 5` with `v_q(B) = m ∈ {1, 2, 3, 4, 5}`
    and `q ∤ D_n` (`paper.tex` Proposition 7.2). -/
def mordell_m12_slope (m : Nat) : Q :=
  let loss4 := Q.max 0 (1 - Q.frac m 4)
  let loss2 := Q.max 0 (1 - Q.frac m 2)
  let num := Q.ofNat m * x08_t12.rate_lo + (Q.frac 2 3 * loss4 + Q.frac 1 3 * loss2) * x08_L2r
  num / x08_t12.marg_lo

/-- Pure-kernel `decide` certification of Section 7 universal Szpiro ratio `< 628`
    and all five Mordell powerful-EDS slopes `≤ 191.82`! -/
theorem section7_szpiro_and_mordell_cert :
    -- Universal Szpiro ratio over ALL E/Q (`N_E ≥ 11`):
    Q.ofInt 15 * L2_hi + Q.ofInt 13 * L3_hi < Q.frac 246792 10000 ∧
    f18_C_YgeX_raw + Q.ofInt 15 * L2_hi + Q.ofInt 13 * L3_hi < Q.frac 117413 100 ∧
    Q.frac 1382898 10000 + Q.frac 117413 100 / L11_lo_Q < Q.frac 62795 100 ∧
    Q.frac 1382898 10000 + Q.frac 117413 100 / L11_lo_Q < 628 ∧
    -- Additive prime absorption (`beta_18 + 10 < 2 * beta_18`):
    Q.frac 1382898 10000 + 10 < Q.ofInt 2 * Q.frac 1382897 10000 ∧
    -- Mordell `m_base = 12` slopes for `m ∈ {1, 2, 3, 4, 5}` (`paper.tex` Proposition 7.2):
    mordell_m12_slope 1 < Q.frac 11379 100 ∧
    mordell_m12_slope 2 < Q.frac 11445 100 ∧
    mordell_m12_slope 3 < Q.frac 13395 100 ∧
    mordell_m12_slope 4 < Q.frac 15346 100 ∧
    mordell_m12_slope 5 < Q.frac 19182 100 := by decide

end ArithDynamicsATG
