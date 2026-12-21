/-
  QuantumGateATG/LocalAndUnitarity.lean
  100% AXIOM-FREE local spectral accounting, unitarity, metric equivalence,
  and exact quaternion / matrix algebraic identities for Flagship Family 005:
    1. Finite-place model `NFPlace` and computable `localGainFX08` implementing
       Lemma 3.2(1)-(5) + finite-`n0` uniform-in-`p` mode.
    2. Universal all-`m > 0` good-prime penalty law `m * rate_inf - g_bar ≤ kappa_A * h_K(v)`
       (proved over both `Q` and arbitrary `[RealLogField R]`).
    3. Odd-gcd tame quadratic ramification absorption (`Lemma 3.2(1b)`, `δ + 3/4 < 1`).
    4. Active `2`-adic and `3`-adic flag bounds and universal bad-prime bounds (Lemma 8.1),
       including the exact half-integer `m̃ = 27/2` boundary in `Q(√2)` and the exact
       cubic `m_3' = 28/3` vs `29/3` boundary in `Q(2 cos(2π/9))`.
    5. Unitarity vanishing of `Δ_∞` and exact norm-to-distance reduction `N(K)/N(A) < ι_1(K)/ι_1(A)`.
    6. `PU(2)` metric equivalence (Lemma 5.1) and exact `SU(3) → PU(3)` factor `2/5` (Lemma 7.1).
    7. Exact quaternion & matrix identities: `Nrd(α_T) = 2 + √2` (field norm `2`), universal
       quaternion trace identity, Euler's 4-square norm multiplicativity `Nrd(α β̄) = Nrd(α) Nrd(β)`,
       multi-qubit `U(2^m)`, `PU(3)`, and cubic `U(3^m)` trace-to-operator inequalities,
       plus exact `Z[ζ_8]` and `Z[ζ_9]` Galois-unitarity generator verification (`by decide`).
-/
import QuantumGateATG.IntervalCerts

namespace QuantumGateATG

open RealLogField
open IntervalCerts

-- ============================================================================
-- PART 1: FINITE-PLACE DATA `NFPlace` & `localGainFX08` (LEMMA 3.2)
-- ============================================================================

/-- Normalized finite-place invariants of a triple `(A, X^2, K_rem)` at a finite place
    `v ∣ p ∣ q` of a totally real number field `K` of degree `d ≥ 1`. -/
structure NFPlace where
  q : Nat               -- rational prime below `v`
  hq : IsPrime q
  e0 : Nat              -- ramification index `e(p ∣ q) ≥ 1`
  he0 : e0 > 0
  fdeg : Nat            -- inertia degree `f(p ∣ q) ≥ 1`
  hfdeg : fdeg > 0
  ellK : Q              -- normalized local different valuation `ℓ_K(v) = v_q(D_{K_p/Q_q}) ≥ 0`
  hellK : (0 : Q) ≤ ellK
  vA : Nat              -- normalized valuation `ṽ_p(A) = v_p(A) - v_p(g)`
  vX2 : Nat             -- normalized valuation `ṽ_p(X^2) = 2 v_p(X) - v_p(g)`
  vK : Nat              -- normalized valuation `ṽ_p(K_rem) = v_p(K_rem) - v_p(g)`
  vg : Nat              -- ideal gcd valuation `v_p(g) = min(v_p(A), v_p(X^2), v_p(K_rem))`
  hprim : vA = 0 ∨ vX2 = 0 ∨ vK = 0
  hparity : vA = 0 → vK = 0 → vX2 % 2 = 1 → vg ≥ 1
  ratA2 : Bool          -- true if `q = 2` and normalized `A'` is a rational power of `2`

namespace NFPlace

/-- Normalized place weight `n_v = e_0 * f_p / d`. -/
def nv (v : NFPlace) (d : Nat) (hd : d > 0) : Q :=
  Q.frac ((v.e0 * v.fdeg : Nat) : Int) d hd

/-- Ideal-norm log weight `n_v / e_0 = f_p / d` (so `(f_p / d) log q = (1/d) log N(p)`). -/
def nNorm (v : NFPlace) (d : Nat) (hd : d > 0) : Q :=
  Q.frac (v.fdeg : Int) d hd

/-- Normalized logarithmic different invariant `h_K(v) = ℓ_K(v) + 1/e_0`. -/
def hK (v : NFPlace) : Q :=
  v.ellK + Q.frac 1 v.e0 v.he0

/-- Normalized `q`-adic valuation `m = ṽ_p(A) / e_0`. -/
def mA (v : NFPlace) : Q :=
  Q.frac (v.vA : Int) v.e0 v.he0

/-- Effective `2`-adic derivative offset `η_2` (Lemma 3.2(4)): `max(1, ℓ_K)` for rational `A'`, else `h_K`. -/
def eta2 (v : NFPlace) : Q :=
  if v.ratA2 then Q.max 1 v.ellK else v.hK

theorem Q_frac_den_eq (n : Int) {d1 d2 : Nat} (h1 : d1 > 0) (h2 : d2 > 0) (heq : d1 = d2) :
    Q.frac n d1 h1 = Q.frac n d2 h2 := by
  subst heq; rfl

theorem ofQ_frac_one_eq_inv {R : Type} [RealLogField R] (d : Nat) (hd : d > 0) :
    RealLogField.ofQ (R := R) (Q.frac 1 d hd) = 1 / ofNatR d := by
  have h := ofQ_frac_nat_eq_div (R := R) 1 d hd
  rwa [ofNatR_one] at h

theorem nv_pos (v : NFPlace) (d : Nat) (hd : d > 0) : (0 : Q) < v.nv d hd := by
  unfold nv Q.frac
  have hnum : v.e0 * v.fdeg > 0 := Nat.mul_pos v.he0 v.hfdeg
  have hspec := Q.mk'_spec ((v.e0 * v.fdeg : Nat) : Int) d hd
  have hden := Q.den_pos_int (Q.mk' ((v.e0 * v.fdeg : Nat) : Int) d hd)
  show (0 : Int) * ((Q.mk' ((v.e0 * v.fdeg : Nat) : Int) d hd).den : Int) <
       (Q.mk' ((v.e0 * v.fdeg : Nat) : Int) d hd).num * 1
  have hprod : ((v.e0 * v.fdeg : Nat) : Int) * ((Q.mk' ((v.e0 * v.fdeg : Nat) : Int) d hd).den : Int) > 0 :=
    Int.mul_pos (by omega) hden
  by_cases hle : (Q.mk' ((v.e0 * v.fdeg : Nat) : Int) d hd).num ≤ 0
  · exfalso
    have hm := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ d)
    omega
  · omega

theorem inv_e0_pos (v : NFPlace) : (0 : Q) < Q.frac 1 v.e0 v.he0 := by
  unfold Q.frac
  have hspec := Q.mk'_spec 1 v.e0 v.he0
  have hden := Q.den_pos_int (Q.mk' 1 v.e0 v.he0)
  show (0 : Int) * ((Q.mk' 1 v.e0 v.he0).den : Int) < (Q.mk' 1 v.e0 v.he0).num * 1
  by_cases hle : (Q.mk' 1 v.e0 v.he0).num ≤ 0
  · exfalso
    have hm := Int.mul_nonpos_of_nonpos_of_nonneg hle (by have := v.he0; omega : (0 : Int) ≤ v.e0)
    omega
  · omega

theorem hK_pos (v : NFPlace) : (0 : Q) < v.hK := by
  unfold hK
  have h1 := v.hellK
  have h2 := v.inv_e0_pos
  -- `0 ≤ ellK` and `0 < 1/e0` imply `0 < ellK + 1/e0`:
  have hspec := Q.mk'_spec (v.ellK.num * ((Q.frac 1 v.e0 v.he0).den : Int) +
    (Q.frac 1 v.e0 v.he0).num * (v.ellK.den : Int)) (v.ellK.den * (Q.frac 1 v.e0 v.he0).den)
    (Nat.mul_pos v.ellK.hden (Q.frac 1 v.e0 v.he0).hden)
  have hda : (v.ellK.den : Int) > 0 := Q.den_pos_int v.ellK
  have hdb : ((Q.frac 1 v.e0 v.he0).den : Int) > 0 := Q.den_pos_int _
  have hna : v.ellK.num ≥ 0 := by
    have : (0 : Int) * (v.ellK.den : Int) ≤ v.ellK.num * 1 := h1; omega
  have hnb : (Q.frac 1 v.e0 v.he0).num > 0 := Q.pos_num_pos h2
  have hsum_pos : v.ellK.num * ((Q.frac 1 v.e0 v.he0).den : Int) +
      (Q.frac 1 v.e0 v.he0).num * (v.ellK.den : Int) > 0 := by
    have p1 : v.ellK.num * ((Q.frac 1 v.e0 v.he0).den : Int) ≥ 0 := Int.mul_nonneg hna (by omega)
    have p2 : (Q.frac 1 v.e0 v.he0).num * (v.ellK.den : Int) > 0 := Int.mul_pos hnb hda
    omega
  show (0 : Int) * ((v.ellK + Q.frac 1 v.e0 v.he0).den : Int) < (v.ellK + Q.frac 1 v.e0 v.he0).num * 1
  have hd_add := Q.den_pos_int (v.ellK + Q.frac 1 v.e0 v.he0)
  have hprod : (v.ellK.num * ((Q.frac 1 v.e0 v.he0).den : Int) +
      (Q.frac 1 v.e0 v.he0).num * (v.ellK.den : Int)) * ((v.ellK + Q.frac 1 v.e0 v.he0).den : Int) > 0 :=
    Int.mul_pos hsum_pos hd_add
  by_cases hle : (v.ellK + Q.frac 1 v.e0 v.he0).num ≤ 0
  · exfalso
    have hm := Int.mul_nonpos_of_nonpos_of_nonneg hle
      (Int.natCast_nonneg (v.ellK.den * (Q.frac 1 v.e0 v.he0).den))
    show False
    have hsp : (v.ellK + Q.frac 1 v.e0 v.he0).num * ((v.ellK.den * (Q.frac 1 v.e0 v.he0).den : Nat) : Int) =
        (v.ellK.num * ((Q.frac 1 v.e0 v.he0).den : Int) + (Q.frac 1 v.e0 v.he0).num * (v.ellK.den : Int)) *
        ((v.ellK + Q.frac 1 v.e0 v.he0).den : Int) := hspec
    omega
  · omega

theorem nv_mul_inv_e0_R {R : Type} [RealLogField R] (v : NFPlace) (d : Nat) (hd : d > 0) :
    RealLogField.ofQ (R := R) (v.nv d hd) * RealLogField.ofQ (Q.frac 1 v.e0 v.he0) =
    RealLogField.ofQ (v.nNorm d hd) := by
  unfold nv nNorm
  rw [ofQ_frac_nat_eq_div (v.e0 * v.fdeg) d hd,
      ofQ_frac_one_eq_inv v.e0 v.he0,
      ofQ_frac_nat_eq_div v.fdeg d hd,
      ofNatR_mul,
      RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
      RealLogField.one_mul]
  have e : ofNatR (R := R) v.e0 * ofNatR v.fdeg * RealLogField.inv (ofNatR d) * RealLogField.inv (ofNatR v.e0) =
      (ofNatR v.e0 * RealLogField.inv (ofNatR v.e0)) * (ofNatR v.fdeg * RealLogField.inv (ofNatR d)) := by ac_rfl
  rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt (ofNatR_pos v.he0)), RealLogField.one_mul]

end NFPlace

/-- Complete computable local spectral gain lower bound `localGainFX08` at a finite place `v`
    for profile `cfg` and optional finite-`n0` uniform config `unif` (`paper.tex` Lemma 3.2 & Section 5.3). -/
def localGainFX08 (cfg : FX08ProfileConfig) (unif : Option (UniformN0Config cfg)) (v : NFPlace) : Q :=
  let m := v.mA
  let h := v.hK
  if v.q == 2 then
    if v.vA == 0 then
      -(cfg.L2_r * (v.ellK + Q.frac 31 8))
    else
      let e2 := v.eta2
      if Q.ofInt 6 + Q.ofInt 4 * e2 ≤ m then
        -- Lemma 3.2(4): both `q = 2` flags active (`d_0 ≥ 0`, `d_1 ≥ 0`)
        Q.frac 2 3 * ((m + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - e2) * cfg.g0_lo +
        Q.frac 1 3 * (m / Q.ofInt 2 - 1 - e2) * cfg.g1_lo
      else if Q.ofInt 2 + Q.ofInt 2 * e2 ≤ m then
        -- Intermediate `q = 2` regime (includes half-integer `m̃ = 27/2` in `Q(√2)`!):
        -- `±1` active (`d_1 ≥ 0`), `{0, ∞}` at `w = 0` (`d_0 < 0`)
        Q.frac 1 3 * (m / Q.ofInt 2 - 1 - e2) * cfg.g1_lo +
        Q.frac 2 3 * cfg.L2_r * ((m + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - e2)
      else
        -- Small `m`: `w_2 = 0` via tower-of-different bound `31/8`
        -(cfg.L2_r * (v.ellK + Q.frac 31 8))
  else if v.q == 3 then
    if v.vA == 0 then
      -(cfg.L2_r * (v.ellK + Q.frac 23 12))
    else if Q.ofInt 3 + Q.ofInt 4 * h ≤ m then
      -- Lemma 3.2(5): both `q = 3` flags active (`d_0 ≥ 0`, `d_1 ≥ 0`)
      Q.frac 2 3 * ((m - Q.ofInt 3) / Q.ofInt 4 - h) * cfg.g0_lo +
      Q.frac 1 3 * ((m - Q.ofInt 3) / Q.ofInt 2 - h) * cfg.g1_lo
    else
      -(cfg.L2_r * (v.ellK + Q.frac 23 12))
  else
    -- Good prime `q ≥ 5`:
    if v.vA == 0 then
      if v.vK == 0 then
        if v.vX2 == 1 then
          -- Lemma 3.2(1b): odd-gcd tame quadratic ramification (`ṽ_p(X^2) = 1`)
          -(cfg.L2_r * (v.ellK + Q.frac 1 2 * Q.frac 1 v.e0 v.he0))
        else
          -- Lemma 3.2(1a) & (1b) `r_p ≥ 3`: zero extra loss on `X^2`
          -(cfg.L2_r * v.ellK)
      else if v.vK == 1 then
        -(cfg.L2_r * (v.ellK + Q.frac 2 3 * Q.frac 1 v.e0 v.he0))
      else if v.vK == 2 then
        -(cfg.L2_r * (v.ellK + Q.frac 1 3 * Q.frac 1 v.e0 v.he0))
      else
        -(cfg.L2_r * v.ellK)
    else
      -- Good prime `q ≥ 5`, `ṽ_p(A) > 0`: check optional finite-`n0` uniform mode first!
      match unif with
      | some u =>
        if v.e0 == 1 && v.ellK == 0 && u.n0 ≤ v.vA then
          Q.ofNat v.vA * u.r_n0
        else if Q.ofInt 4 * h ≤ m then
          Q.frac 2 3 * (m / Q.ofInt 4 - h) * cfg.g0_lo + Q.frac 1 3 * (m / Q.ofInt 2 - h) * cfg.g1_lo
        else if Q.ofInt 2 * h ≤ m then
          Q.frac 1 3 * (m / Q.ofInt 2 - h) * cfg.g1_lo + Q.frac 2 3 * cfg.L2_r * (m / Q.ofInt 4 - h)
        else
          cfg.L2_r * (m / Q.ofInt 3 - h)
      | none =>
        if Q.ofInt 4 * h ≤ m then
          Q.frac 2 3 * (m / Q.ofInt 4 - h) * cfg.g0_lo + Q.frac 1 3 * (m / Q.ofInt 2 - h) * cfg.g1_lo
        else if Q.ofInt 2 * h ≤ m then
          Q.frac 1 3 * (m / Q.ofInt 2 - h) * cfg.g1_lo + Q.frac 2 3 * cfg.L2_r * (m / Q.ofInt 4 - h)
        else
          cfg.L2_r * (m / Q.ofInt 3 - h)

-- ============================================================================
-- PART 2: UNIVERSAL LOCAL PENALTY LAWS & ODD-GCD ABSORPTION (ZERO AXIOMS!)
-- ============================================================================

section LocalLaws

variable {R : Type} [RealLogField R]

/-- Helper: affine interpolation bound on `[a, b]` in any `[RealLogField R]`.
    If `a ≤ x ≤ b` and both `f a ≤ M` and `f b ≤ M` for an affine function `f(t) = c0 + c1 * t`,
    then `f x ≤ M`. -/
theorem affine_le_of_endpoints {c0 c1 a b x M : R}
    (hax : a ≤ x) (hxb : x ≤ b) (ha : c0 + c1 * a ≤ M) (hb : c0 + c1 * b ≤ M) :
    c0 + c1 * x ≤ M := by
  rcases RealLogField.le_total 0 c1 with hc1 | hc1
  · exact RealLogField.le_trans
      (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' hc1 hxb) c0) hb
  · have hneg : 0 ≤ -c1 := by
      have h := RealLogField.add_le_add_left hc1 (-c1); rwa [neg_add_cancel', add_zero'] at h
    have hmul : (-c1) * a ≤ (-c1) * x := mul_le_mul_of_nonneg_left' hneg hax
    rw [neg_mul', neg_mul'] at hmul
    have hle : c1 * x ≤ c1 * a := by
      have hn := neg_le_neg' hmul; rwa [neg_neg', neg_neg'] at hn
    exact RealLogField.le_trans (RealLogField.add_le_add_left hle c0) ha

/-- **Lemma 3.2(2) — Universal All-`m > 0` Good-Prime Penalty Law (Over Any `[RealLogField R]`):**
    For any `0 ≤ g1 ≤ g0`, `0 < L2_r`, `0 < h`, and ALL `m > 0`, the three-regime active gain
    satisfies `m * ((g0 + g1) / 6) - g_bar ≤ kappa_A * h` where `kappa_A ≥ max((2/3)g0 + (1/3)g1, L2_r)`. -/
theorem good_prime_active_penalty_law_R {g0 g1 L2_r h m kappa_A : R}
    (hg1_le_g0 : g1 ≤ g0)
    (hh : 0 < h) (hm : 0 ≤ m)
    (hk1 : RealLogField.ofQ (Q.frac 2 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1 ≤ kappa_A)
    (hk2 : L2_r ≤ kappa_A) :
    let rate := (g0 + g1) / ofNatR 6
    let g_reg1 := RealLogField.ofQ (Q.frac 2 3) * (m / ofNatR 4 - h) * g0 +
                  RealLogField.ofQ (Q.frac 1 3) * (m / ofNatR 2 - h) * g1
    let g_reg2 := RealLogField.ofQ (Q.frac 1 3) * (m / ofNatR 2 - h) * g1 +
                  RealLogField.ofQ (Q.frac 2 3) * L2_r * (m / ofNatR 4 - h)
    let g_reg3 := L2_r * (m / ofNatR 3 - h)
    (ofNatR 4 * h ≤ m → m * rate - g_reg1 ≤ kappa_A * h) ∧
    (ofNatR 2 * h ≤ m → m ≤ ofNatR 4 * h → m * rate - g_reg2 ≤ kappa_A * h) ∧
    (m ≤ ofNatR 2 * h → m * rate - g_reg3 ≤ kappa_A * h) := by
  intro rate g_reg1 g_reg2 g_reg3
  -- Useful rational fraction identities in `R`:
  have h23_14 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 4) =
      RealLogField.ofQ (Q.frac 1 6) := by
    rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
  have h13_12 : RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ (Q.frac 1 2) =
      RealLogField.ofQ (Q.frac 1 6) := by
    rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
  have h23_add_13 : RealLogField.ofQ (R := R) (Q.frac 2 3) + RealLogField.ofQ (Q.frac 1 3) = 1 := by
    rw [← RealLogField.ofQ_add, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
  have hdiv_eq : ∀ (x : R) (k : Nat) (hk : k > 0), x / ofNatR k = RealLogField.ofQ (Q.frac 1 k hk) * x := by
    intro x k hk
    rw [NFPlace.ofQ_frac_one_eq_inv k hk, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
        RealLogField.one_mul, RealLogField.mul_comm]
  -- Middle endpoint bound: `(1/3)g0 + (1/3)g1 + (1/3)L2_r ≤ kappa_A` (uses ONLY `g1 ≤ g0`!):
  have hmid_le :
      RealLogField.ofQ (Q.frac 1 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1 +
      RealLogField.ofQ (Q.frac 1 3) * L2_r ≤ kappa_A := by
    have h1 : RealLogField.ofQ (Q.frac 1 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1 ≤
        RealLogField.ofQ (Q.frac 2 3) * (RealLogField.ofQ (Q.frac 2 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1) := by
      have hdiff :
          RealLogField.ofQ (Q.frac 2 3) * (RealLogField.ofQ (Q.frac 2 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1) -
          (RealLogField.ofQ (Q.frac 1 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1) =
          RealLogField.ofQ (Q.frac 1 9) * (g0 - g1) := by
        have c49 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ (Q.frac 2 3) -
            RealLogField.ofQ (Q.frac 1 3) = RealLogField.ofQ (Q.frac 1 9) := by
          rw [← RealLogField.ofQ_mul, ← ofQ_sub]; apply ofQ_eq_of_cross; decide
        have c29 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 3) -
            RealLogField.ofQ (Q.frac 1 3) = -(RealLogField.ofQ (Q.frac 1 9)) := by
          rw [← RealLogField.ofQ_mul, ← ofQ_sub, ← RealLogField.ofQ_neg]; apply ofQ_eq_of_cross; decide
        rw [RealLogField.left_distrib, ← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
            mul_sub', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add']
        have hstep :
            RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ (Q.frac 2 3) * g0 +
            RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 3) * g1 +
            (-(RealLogField.ofQ (Q.frac 1 3) * g0) + -(RealLogField.ofQ (Q.frac 1 3) * g1)) =
            (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ (Q.frac 2 3) - RealLogField.ofQ (Q.frac 1 3)) * g0 +
            (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 3) - RealLogField.ofQ (Q.frac 1 3)) * g1 := by
          rw [sub_mul', sub_mul', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
          ac_rfl
        rw [hstep, c49, c29, neg_mul']
      apply le_of_sub_nonneg; rw [hdiff]
      exact RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (sub_nonneg_of_le hg1_le_g0)
    have h2 : RealLogField.ofQ (Q.frac 2 3) * (RealLogField.ofQ (Q.frac 2 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1) ≤
        RealLogField.ofQ (Q.frac 2 3) * kappa_A :=
      mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hk1
    have h3 : RealLogField.ofQ (Q.frac 1 3) * L2_r ≤ RealLogField.ofQ (Q.frac 1 3) * kappa_A :=
      mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hk2
    have hsum := add_le_add' (RealLogField.le_trans h1 h2) h3
    rw [← right_distrib', h23_add_13, RealLogField.one_mul] at hsum
    exact hsum
  have hrate_eq : ∀ t : R, t * rate = RealLogField.ofQ (Q.frac 1 6) * g0 * t + RealLogField.ofQ (Q.frac 1 6) * g1 * t := by
    intro t
    show t * ((g0 + g1) / ofNatR 6) = _
    rw [hdiv_eq (g0 + g1) 6 (by decide), RealLogField.left_distrib, RealLogField.left_distrib]
    have e1 : t * (RealLogField.ofQ (Q.frac 1 6) * g0) = RealLogField.ofQ (Q.frac 1 6) * g0 * t := by ac_rfl
    have e2 : t * (RealLogField.ofQ (Q.frac 1 6) * g1) = RealLogField.ofQ (Q.frac 1 6) * g1 * t := by ac_rfl
    rw [e1, e2]
  -- Regime 1 (`m ≥ 4h`): exact identity `m * rate - g_reg1 = ((2/3)g0 + (1/3)g1) * h`:
  have hreg1 : ∀ t : R, t * rate - (RealLogField.ofQ (Q.frac 2 3) * (t / ofNatR 4 - h) * g0 +
      RealLogField.ofQ (Q.frac 1 3) * (t / ofNatR 2 - h) * g1) =
      (RealLogField.ofQ (Q.frac 2 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1) * h := by
    intro t
    rw [hrate_eq t, hdiv_eq t 4 (by decide), hdiv_eq t 2 (by decide),
        mul_sub', mul_sub', sub_mul', sub_mul',
        ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 2 3)), h23_14,
        ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 3)), h13_12,
        RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
        neg_add', neg_add', neg_add', neg_neg', neg_neg', right_distrib']
    have c1 : RealLogField.ofQ (R := R) (Q.frac 1 6) * t * g0 = RealLogField.ofQ (Q.frac 1 6) * g0 * t := by ac_rfl
    have c2 : RealLogField.ofQ (R := R) (Q.frac 1 6) * t * g1 = RealLogField.ofQ (Q.frac 1 6) * g1 * t := by ac_rfl
    have c3 : RealLogField.ofQ (R := R) (Q.frac 2 3) * h * g0 = RealLogField.ofQ (Q.frac 2 3) * g0 * h := by ac_rfl
    have c4 : RealLogField.ofQ (R := R) (Q.frac 1 3) * h * g1 = RealLogField.ofQ (Q.frac 1 3) * g1 * h := by ac_rfl
    rw [c1, c2, c3, c4]
    have e :
        RealLogField.ofQ (Q.frac 1 6) * g0 * t + RealLogField.ofQ (Q.frac 1 6) * g1 * t +
        (-(RealLogField.ofQ (Q.frac 1 6) * g0 * t) + RealLogField.ofQ (Q.frac 2 3) * g0 * h +
         (-(RealLogField.ofQ (Q.frac 1 6) * g1 * t) + RealLogField.ofQ (Q.frac 1 3) * g1 * h)) =
        (RealLogField.ofQ (Q.frac 1 6) * g0 * t + -(RealLogField.ofQ (Q.frac 1 6) * g0 * t)) +
        (RealLogField.ofQ (Q.frac 1 6) * g1 * t + -(RealLogField.ofQ (Q.frac 1 6) * g1 * t)) +
        (RealLogField.ofQ (Q.frac 2 3) * g0 * h + RealLogField.ofQ (Q.frac 1 3) * g1 * h) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add, RealLogField.zero_add]
  -- Regime 2 (`2h ≤ m ≤ 4h`): affine in `m`, endpoints at `2h` (`hmid_le * h`) and `4h` (`hk1 * h`):
  have hreg2_aff : ∀ t : R, t * rate - (RealLogField.ofQ (Q.frac 1 3) * (t / ofNatR 2 - h) * g1 +
      RealLogField.ofQ (Q.frac 2 3) * L2_r * (t / ofNatR 4 - h)) =
      (RealLogField.ofQ (Q.frac 1 3) * g1 + RealLogField.ofQ (Q.frac 2 3) * L2_r) * h +
      (RealLogField.ofQ (Q.frac 1 6) * g0 - RealLogField.ofQ (Q.frac 1 6) * L2_r) * t := by
    intro t
    rw [hrate_eq t, hdiv_eq t 2 (by decide), hdiv_eq t 4 (by decide),
        mul_sub', mul_sub', sub_mul',
        ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 3)), h13_12,
        RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
        neg_add', neg_add', neg_add', neg_neg', neg_neg', right_distrib', sub_mul', RealLogField.sub_eq_add_neg]
    have c1 : RealLogField.ofQ (R := R) (Q.frac 1 6) * t * g1 = RealLogField.ofQ (Q.frac 1 6) * g1 * t := by ac_rfl
    have c2 : RealLogField.ofQ (R := R) (Q.frac 1 3) * h * g1 = RealLogField.ofQ (Q.frac 1 3) * g1 * h := by ac_rfl
    have c3 : RealLogField.ofQ (R := R) (Q.frac 2 3) * L2_r * (RealLogField.ofQ (Q.frac 1 4) * t) =
        RealLogField.ofQ (Q.frac 1 6) * L2_r * t := by
      have e : RealLogField.ofQ (R := R) (Q.frac 2 3) * L2_r * (RealLogField.ofQ (Q.frac 1 4) * t) =
          (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 4)) * L2_r * t := by ac_rfl
      rw [e, h23_14]
    rw [c1, c2, c3]
    have e :
        RealLogField.ofQ (Q.frac 1 6) * g0 * t + RealLogField.ofQ (Q.frac 1 6) * g1 * t +
        (-(RealLogField.ofQ (Q.frac 1 6) * g1 * t) + RealLogField.ofQ (Q.frac 1 3) * g1 * h +
         (-(RealLogField.ofQ (Q.frac 1 6) * L2_r * t) + RealLogField.ofQ (Q.frac 2 3) * L2_r * h)) =
        (RealLogField.ofQ (Q.frac 1 6) * g1 * t + -(RealLogField.ofQ (Q.frac 1 6) * g1 * t)) +
        (RealLogField.ofQ (Q.frac 1 3) * g1 * h + RealLogField.ofQ (Q.frac 2 3) * L2_r * h +
         (RealLogField.ofQ (Q.frac 1 6) * g0 * t + -(RealLogField.ofQ (Q.frac 1 6) * L2_r * t))) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, RealLogField.zero_add]
  -- Regime 3 (`0 ≤ m ≤ 2h`): affine in `m`, endpoints at `0` (`L2_r * h`) and `2h` (`hmid_le * h`):
  have hreg3_aff : ∀ t : R, t * rate - L2_r * (t / ofNatR 3 - h) =
      L2_r * h + (rate - RealLogField.ofQ (Q.frac 1 3) * L2_r) * t := by
    intro t
    rw [hdiv_eq t 3 (by decide), mul_sub', sub_mul', RealLogField.sub_eq_add_neg,
        RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg']
    have c1 : L2_r * (RealLogField.ofQ (R := R) (Q.frac 1 3) * t) =
        RealLogField.ofQ (Q.frac 1 3) * L2_r * t := by ac_rfl
    have c2 : t * rate = rate * t := RealLogField.mul_comm _ _
    rw [c1, c2]; ac_rfl
  -- Evaluate the exact endpoints at `t = 0`, `t = 2h`, `t = 4h`:
  have h4h_div4 : ofNatR (R := R) 4 * h / ofNatR 4 = h := by
    rw [RealLogField.mul_comm, mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 4 > 0)))]
  have h2h_div2 : ofNatR (R := R) 2 * h / ofNatR 2 = h := by
    rw [RealLogField.mul_comm, mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 2 > 0)))]
  have h4h_div2 : ofNatR (R := R) 4 * h / ofNatR 2 = ofNatR 2 * h := by
    have h4 : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := by rw [← ofNatR_mul]
    rw [h4, RealLogField.mul_assoc, RealLogField.mul_comm (ofNatR 2) (ofNatR 2 * h),
        mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 2 > 0)))]
  have h2h_div4 : ofNatR (R := R) 2 * h / ofNatR 4 = RealLogField.ofQ (Q.frac 1 2) * h := by
    rw [hdiv_eq _ 4 (by decide), ← RealLogField.mul_assoc]
    have h24 : RealLogField.ofQ (R := R) (Q.frac 1 4) * ofNatR 2 = RealLogField.ofQ (Q.frac 1 2) := by
      show RealLogField.ofQ (Q.frac 1 4) * RealLogField.ofQ (Q.ofNat 2) = _; rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
    rw [h24]
  have h2h_div3 : ofNatR (R := R) 2 * h / ofNatR 3 = RealLogField.ofQ (Q.frac 2 3) * h := by
    rw [hdiv_eq _ 3 (by decide), ← RealLogField.mul_assoc]
    have h23 : RealLogField.ofQ (R := R) (Q.frac 1 3) * ofNatR 2 = RealLogField.ofQ (Q.frac 2 3) := by
      show RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ (Q.ofNat 2) = _; rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
    rw [h23]
  have hend_4h : (ofNatR 4 * h) * rate - (RealLogField.ofQ (Q.frac 1 3) * ((ofNatR 4 * h) / ofNatR 2 - h) * g1 +
      RealLogField.ofQ (Q.frac 2 3) * L2_r * ((ofNatR 4 * h) / ofNatR 4 - h)) ≤ kappa_A * h := by
    have heq : (ofNatR 4 * h) * rate - (RealLogField.ofQ (Q.frac 1 3) * ((ofNatR 4 * h) / ofNatR 2 - h) * g1 +
        RealLogField.ofQ (Q.frac 2 3) * L2_r * ((ofNatR 4 * h) / ofNatR 4 - h)) =
        (RealLogField.ofQ (Q.frac 2 3) * g0 + RealLogField.ofQ (Q.frac 1 3) * g1) * h := by
      have h0 := hreg1 (ofNatR 4 * h)
      rw [h4h_div4, sub_self', mul_zero', zero_mul', RealLogField.zero_add] at h0
      rw [h4h_div4, sub_self', mul_zero', add_zero']
      exact h0
    rw [heq]
    exact mul_le_mul_of_nonneg_right' (le_of_lt' hh) hk1
  have hend_2h_r2 : (ofNatR 2 * h) * rate - (RealLogField.ofQ (Q.frac 1 3) * ((ofNatR 2 * h) / ofNatR 2 - h) * g1 +
      RealLogField.ofQ (Q.frac 2 3) * L2_r * ((ofNatR 2 * h) / ofNatR 4 - h)) ≤ kappa_A * h := by
    rw [h2h_div2, sub_self', mul_zero', zero_mul', RealLogField.zero_add, h2h_div4, hrate_eq (ofNatR 2 * h)]
    have h26 : RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR 2 = RealLogField.ofQ (Q.frac 1 3) := by
      show RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ (Q.ofNat 2) = _; rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
    have hhalf_sub : RealLogField.ofQ (R := R) (Q.frac 1 2) * h - h = -(RealLogField.ofQ (Q.frac 1 2) * h) := by
      have c : RealLogField.ofQ (R := R) (Q.frac 1 2) - 1 = -(RealLogField.ofQ (Q.frac 1 2)) := by
        rw [← RealLogField.ofQ_one, ← ofQ_sub, ← RealLogField.ofQ_neg]; apply ofQ_eq_of_cross; decide
      have h1 : RealLogField.ofQ (Q.frac 1 2) * h - h = (RealLogField.ofQ (Q.frac 1 2) - 1) * h := by
        rw [sub_mul', RealLogField.one_mul]
      rw [h1, c, neg_mul']
    have h23_12 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 2) = RealLogField.ofQ (Q.frac 1 3) := by
      rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
    rw [hhalf_sub, mul_neg', RealLogField.sub_eq_add_neg, neg_neg']
    have e1 : RealLogField.ofQ (Q.frac 1 6) * g0 * (ofNatR 2 * h) = RealLogField.ofQ (Q.frac 1 3) * g0 * h := by
      have e : RealLogField.ofQ (Q.frac 1 6) * g0 * (ofNatR 2 * h) = (RealLogField.ofQ (Q.frac 1 6) * ofNatR 2) * g0 * h := by ac_rfl
      rw [e, h26]
    have e2 : RealLogField.ofQ (Q.frac 1 6) * g1 * (ofNatR 2 * h) = RealLogField.ofQ (Q.frac 1 3) * g1 * h := by
      have e : RealLogField.ofQ (Q.frac 1 6) * g1 * (ofNatR 2 * h) = (RealLogField.ofQ (Q.frac 1 6) * ofNatR 2) * g1 * h := by ac_rfl
      rw [e, h26]
    have e3 : RealLogField.ofQ (Q.frac 2 3) * L2_r * (RealLogField.ofQ (Q.frac 1 2) * h) = RealLogField.ofQ (Q.frac 1 3) * L2_r * h := by
      have e : RealLogField.ofQ (Q.frac 2 3) * L2_r * (RealLogField.ofQ (Q.frac 1 2) * h) =
          (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 2)) * L2_r * h := by ac_rfl
      rw [e, h23_12]
    rw [e1, e2, e3, ← right_distrib', ← right_distrib']
    exact mul_le_mul_of_nonneg_right' (le_of_lt' hh) hmid_le
  have hend_2h_r3 : (ofNatR 2 * h) * rate - L2_r * ((ofNatR 2 * h) / ofNatR 3 - h) ≤ kappa_A * h := by
    rw [h2h_div3, hrate_eq (ofNatR 2 * h)]
    have h26 : RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR 2 = RealLogField.ofQ (Q.frac 1 3) := by
      show RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ (Q.ofNat 2) = _; rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
    have h23_sub : RealLogField.ofQ (R := R) (Q.frac 2 3) * h - h = -(RealLogField.ofQ (Q.frac 1 3) * h) := by
      have c : RealLogField.ofQ (R := R) (Q.frac 2 3) - 1 = -(RealLogField.ofQ (Q.frac 1 3)) := by
        rw [← RealLogField.ofQ_one, ← ofQ_sub, ← RealLogField.ofQ_neg]; apply ofQ_eq_of_cross; decide
      have h1 : RealLogField.ofQ (Q.frac 2 3) * h - h = (RealLogField.ofQ (Q.frac 2 3) - 1) * h := by
        rw [sub_mul', RealLogField.one_mul]
      rw [h1, c, neg_mul']
    rw [h23_sub, mul_neg', RealLogField.sub_eq_add_neg, neg_neg']
    have e1 : RealLogField.ofQ (Q.frac 1 6) * g0 * (ofNatR 2 * h) = RealLogField.ofQ (Q.frac 1 3) * g0 * h := by
      have e : RealLogField.ofQ (Q.frac 1 6) * g0 * (ofNatR 2 * h) = (RealLogField.ofQ (Q.frac 1 6) * ofNatR 2) * g0 * h := by ac_rfl
      rw [e, h26]
    have e2 : RealLogField.ofQ (Q.frac 1 6) * g1 * (ofNatR 2 * h) = RealLogField.ofQ (Q.frac 1 3) * g1 * h := by
      have e : RealLogField.ofQ (Q.frac 1 6) * g1 * (ofNatR 2 * h) = (RealLogField.ofQ (Q.frac 1 6) * ofNatR 2) * g1 * h := by ac_rfl
      rw [e, h26]
    have e3 : L2_r * (RealLogField.ofQ (Q.frac 1 3) * h) = RealLogField.ofQ (Q.frac 1 3) * L2_r * h := by ac_rfl
    rw [e1, e2, e3, ← right_distrib', ← right_distrib']
    exact mul_le_mul_of_nonneg_right' (le_of_lt' hh) hmid_le
  have hend_0 : (0 : R) * rate - L2_r * ((0 : R) / ofNatR 3 - h) ≤ kappa_A * h := by
    rw [zero_mul', hdiv_eq 0 3 (by decide), mul_zero',
        RealLogField.sub_eq_add_neg 0 h, RealLogField.zero_add,
        mul_neg', RealLogField.sub_eq_add_neg, RealLogField.zero_add, neg_neg']
    exact mul_le_mul_of_nonneg_right' (le_of_lt' hh) hk2
  refine ⟨fun _ => ?_, fun h2m hm4 => ?_, fun hm2 => ?_⟩
  · rw [hreg1 m]
    exact mul_le_mul_of_nonneg_right' (le_of_lt' hh) hk1
  · rw [hreg2_aff m]
    rw [hreg2_aff (ofNatR 2 * h)] at hend_2h_r2
    rw [hreg2_aff (ofNatR 4 * h)] at hend_4h
    exact affine_le_of_endpoints h2m hm4 hend_2h_r2 hend_4h
  · rw [hreg3_aff m]
    rw [hreg3_aff 0] at hend_0
    rw [hreg3_aff (ofNatR 2 * h)] at hend_2h_r3
    exact affine_le_of_endpoints hm hm2 hend_0 hend_2h_r3

/-- Instantiation of `good_prime_active_penalty_law_R` directly on `localGainFX08` at good primes `q ≥ 5`, `vA > 0`. -/
theorem good_prime_active_penalty_localGain {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (v : NFPlace) (hq5 : v.q ≥ 5) (hvA : v.vA > 0) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤
    RealLogField.ofQ (cfg.kappa_A * v.hK) := by
  have hg1_le_g0 : cfg.g1_lo ≤ cfg.g0_lo := hcfg.2.2.2.2.2.1
  have hrate_eq : cfg.rate_inf = (cfg.g0_lo + cfg.g1_lo) / Q.ofInt 6 := hcfg.2.2.2.2.2.2.1
  have hkap_eq : cfg.kappa_A = Q.max (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo) cfg.L2_r :=
    hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk1 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ cfg.g0_lo +
      RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.g1_lo ≤ RealLogField.ofQ cfg.kappa_A := by
    rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_add, hkap_eq]
    exact RealLogField.ofQ_le_iff.mpr (Q.le_max_left _ _)
  have hk2 : RealLogField.ofQ (R := R) cfg.L2_r ≤ RealLogField.ofQ cfg.kappa_A := by
    rw [hkap_eq]; exact RealLogField.ofQ_le_iff.mpr (Q.le_max_right _ _)
  have hh_pos : (0 : R) < RealLogField.ofQ v.hK := ofQ_pos v.hK_pos
  have hm_nn : (0 : R) ≤ RealLogField.ofQ v.mA := by
    unfold NFPlace.mA
    rw [ofQ_frac_nat_eq_div v.vA v.e0 v.he0]
    exact div_nonneg' (ofNatR_nonneg v.vA) (ofNatR_pos v.he0)
  have hlaw := good_prime_active_penalty_law_R (R := R)
    (RealLogField.ofQ_le_iff.mpr hg1_le_g0) hh_pos hm_nn hk1 hk2
  have hrateR : RealLogField.ofQ (R := R) cfg.rate_inf =
      (RealLogField.ofQ cfg.g0_lo + RealLogField.ofQ cfg.g1_lo) / ofNatR 6 := by
    rw [hrate_eq, ofQ_div _ _ (by decide), RealLogField.ofQ_add]; rfl
  have hq2 : (v.q == 2) = false := beq_false_of_ne (by omega)
  have hq3 : (v.q == 3) = false := beq_false_of_ne (by omega)
  have hvA0 : (v.vA == 0) = false := beq_false_of_ne (by omega)
  unfold localGainFX08
  simp only [hq2, hq3, hvA0, Bool.false_eq_true, ↓reduceIte]
  rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_mul, hrateR]
  by_cases h4 : Q.ofInt 4 * v.hK ≤ v.mA
  · simp only [h4, ↓reduceIte]
    have h4R : ofNatR (R := R) 4 * RealLogField.ofQ v.hK ≤ RealLogField.ofQ v.mA := by
      have h := RealLogField.ofQ_le_iff (R := R).mpr h4; rwa [RealLogField.ofQ_mul] at h
    have h1 := hlaw.1 h4R
    rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
        RealLogField.ofQ_mul, RealLogField.ofQ_mul,
        ofQ_sub, ofQ_sub, ofQ_div _ _ (by decide), ofQ_div _ _ (by decide)]
    exact h1
  · simp only [h4, ↓reduceIte]
    have hm_le_4 : RealLogField.ofQ (R := R) v.mA ≤ ofNatR 4 * RealLogField.ofQ v.hK := by
      rcases Q.le_total v.mA (Q.ofInt 4 * v.hK) with hle | hge
      · have h := RealLogField.ofQ_le_iff (R := R).mpr hle; rwa [RealLogField.ofQ_mul] at h
      · exact absurd hge h4
    by_cases h2 : Q.ofInt 2 * v.hK ≤ v.mA
    · simp only [h2, ↓reduceIte]
      have h2R : ofNatR (R := R) 2 * RealLogField.ofQ v.hK ≤ RealLogField.ofQ v.mA := by
        have h := RealLogField.ofQ_le_iff (R := R).mpr h2; rwa [RealLogField.ofQ_mul] at h
      have h2' := hlaw.2.1 h2R hm_le_4
      rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
          RealLogField.ofQ_mul, RealLogField.ofQ_mul,
          ofQ_sub, ofQ_sub, ofQ_div _ _ (by decide), ofQ_div _ _ (by decide)]
      exact h2'
    · simp only [h2, ↓reduceIte]
      have hm_le_2 : RealLogField.ofQ (R := R) v.mA ≤ ofNatR 2 * RealLogField.ofQ v.hK := by
        rcases Q.le_total v.mA (Q.ofInt 2 * v.hK) with hle | hge
        · have h := RealLogField.ofQ_le_iff (R := R).mpr hle; rwa [RealLogField.ofQ_mul] at h
        · exact absurd hge h2
      have h3' := hlaw.2.2 hm_le_2
      rw [RealLogField.ofQ_mul, ofQ_sub, ofQ_div _ _ (by decide)]
      exact h3'

/-- **Lemma 3.2(1) — Good-Prime Inactive Loss Bound (`vA = 0`, `q ≥ 5`):**
    Captures zero extra loss on `X^2` (even `vX2`), `(3/4) L_k / e_0` on odd-gcd `vX2 = 1`,
    and `L_k / e_0` on cube-free `1 ≤ vK ≤ 2`. -/
theorem good_prime_inactive_loss {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (v : NFPlace) (hq5 : v.q ≥ 5) (hvA : v.vA = 0) :
    -(RealLogField.ofQ (R := R) (localGainFX08 cfg none v)) ≤
    RealLogField.ofQ cfg.L2_r * RealLogField.ofQ v.ellK +
    (if 1 ≤ v.vK ∧ v.vK ≤ 2 then RealLogField.ofQ cfg.Lk * RealLogField.ofQ (Q.frac 1 v.e0 v.he0) else 0) +
    (if v.vK = 0 ∧ v.vX2 = 1 then RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ cfg.Lk * RealLogField.ofQ (Q.frac 1 v.e0 v.he0) else 0) := by
  have hLk_eq : cfg.Lk = Q.frac 2 3 * cfg.L2_r := hcfg.2.2.1
  have hL2_nn : (0 : R) ≤ RealLogField.ofQ cfg.L2_r := ofQ_nonneg (Q.le_of_lt hcfg.2.1)
  have hLk_nn : (0 : R) ≤ RealLogField.ofQ cfg.Lk := ofQ_nonneg (Q.le_of_lt hcfg.2.2.2.1)
  have he0_nn : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 v.e0 v.he0) := ofQ_nonneg (Q.le_of_lt v.inv_e0_pos)
  have hq2 : (v.q == 2) = false := beq_false_of_ne (by omega)
  have hq3 : (v.q == 3) = false := beq_false_of_ne (by omega)
  unfold localGainFX08
  simp only [hq2, hq3, hvA, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hvK0 : v.vK = 0
  · simp only [hvK0, beq_self_eq_true, ↓reduceIte]
    have hnot12 : ¬ (1 ≤ (0 : Nat) ∧ (0 : Nat) ≤ 2) := by omega
    simp only [hnot12, ↓reduceIte, add_zero']
    by_cases hvX1 : v.vX2 = 1
    · simp only [hvX1, beq_self_eq_true, and_self, ↓reduceIte]
      rw [RealLogField.ofQ_neg, neg_neg', RealLogField.ofQ_mul, RealLogField.ofQ_add,
          RealLogField.left_distrib, RealLogField.ofQ_mul, hLk_eq, RealLogField.ofQ_mul]
      have h34_23 : RealLogField.ofQ (R := R) (Q.frac 3 4) * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.L2_r) =
          RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 1 2) := by
        rw [← RealLogField.mul_assoc, ← RealLogField.ofQ_mul, RealLogField.mul_comm _ (RealLogField.ofQ cfg.L2_r)]
        congr 1
      rw [h34_23, RealLogField.mul_assoc]
      exact RealLogField.le_refl _
    · have hvX1b : (v.vX2 == 1) = false := beq_false_of_ne hvX1
      simp only [hvX1b, hvX1, and_false, Bool.false_eq_true, ↓reduceIte, add_zero']
      rw [RealLogField.ofQ_neg, neg_neg', RealLogField.ofQ_mul]
      exact RealLogField.le_refl _
  · have hvK0b : (v.vK == 0) = false := beq_false_of_ne hvK0
    simp only [hvK0b, hvK0, false_and, Bool.false_eq_true, ↓reduceIte, add_zero']
    by_cases hvK1 : v.vK = 1
    · simp only [hvK1, beq_self_eq_true, ↓reduceIte]
      have h12 : (1 : Nat) ≤ 1 ∧ (1 : Nat) ≤ 2 := by decide
      simp only [h12, and_self, ↓reduceIte]
      rw [RealLogField.ofQ_neg, neg_neg', RealLogField.ofQ_mul, RealLogField.ofQ_add,
          RealLogField.left_distrib, RealLogField.ofQ_mul, hLk_eq, RealLogField.ofQ_mul]
      have e : RealLogField.ofQ (R := R) cfg.L2_r * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 v.e0 v.he0)) =
          RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 1 v.e0 v.he0) := by ac_rfl
      rw [e]; exact RealLogField.le_refl _
    · have hvK1b : (v.vK == 1) = false := beq_false_of_ne hvK1
      simp only [hvK1b, Bool.false_eq_true, ↓reduceIte]
      by_cases hvK2 : v.vK = 2
      · simp only [hvK2, beq_self_eq_true, ↓reduceIte]
        have h12 : (1 : Nat) ≤ 2 ∧ (2 : Nat) ≤ 2 := by decide
        simp only [h12, and_self, ↓reduceIte]
        rw [RealLogField.ofQ_neg, neg_neg', RealLogField.ofQ_mul, RealLogField.ofQ_add,
            RealLogField.left_distrib, RealLogField.ofQ_mul, hLk_eq, RealLogField.ofQ_mul]
        apply RealLogField.add_le_add_left
        have e : RealLogField.ofQ (R := R) cfg.L2_r * (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ (Q.frac 1 v.e0 v.he0)) =
            RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ (Q.frac 1 v.e0 v.he0) := by ac_rfl
        rw [e]
        exact mul_le_mul_of_nonneg_right' he0_nn
          (mul_le_mul_of_nonneg_right' hL2_nn (RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1 3 ≤ Q.frac 2 3)))
      · have hvK2b : (v.vK == 2) = false := beq_false_of_ne hvK2
        have hnot12 : ¬ (1 ≤ v.vK ∧ v.vK ≤ 2) := by omega
        simp only [hvK2b, hnot12, Bool.false_eq_true, ↓reduceIte, add_zero']
        rw [RealLogField.ofQ_neg, neg_neg', RealLogField.ofQ_mul]
        exact RealLogField.le_refl _

/-- **Odd-gcd Tame Quadratic Ramification Absorption (`paper.tex` Theorem 1.1(2)):**
    Since `δ < 1/4`, `δ + 3/4 < 1`, so `log rad_3^*(K/g) + (3/4) log N(g_odd) + δ log N(g) ≤ log N(K)`. -/
theorem odd_gcd_tame_absorption {δ log_rad3 log_Ng_odd log_Ng log_NK : R}
    (hδ : δ + RealLogField.ofQ (Q.frac 3 4) ≤ 1)
    (hNg_nn : 0 ≤ log_Ng)
    (hodd_le : log_Ng_odd ≤ log_Ng)
    (hsum_le : log_rad3 + log_Ng ≤ log_NK) :
    log_rad3 + RealLogField.ofQ (Q.frac 3 4) * log_Ng_odd + δ * log_Ng ≤ log_NK := by
  have h1 : RealLogField.ofQ (Q.frac 3 4) * log_Ng_odd ≤ RealLogField.ofQ (Q.frac 3 4) * log_Ng :=
    mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hodd_le
  have h2 : log_rad3 + RealLogField.ofQ (Q.frac 3 4) * log_Ng_odd + δ * log_Ng ≤
      log_rad3 + (δ + RealLogField.ofQ (Q.frac 3 4)) * log_Ng := by
    rw [right_distrib']
    have e : log_rad3 + (δ * log_Ng + RealLogField.ofQ (Q.frac 3 4) * log_Ng) =
        log_rad3 + RealLogField.ofQ (Q.frac 3 4) * log_Ng + δ * log_Ng := by ac_rfl
    rw [e]
    exact add_le_add_right' (RealLogField.add_le_add_left h1 log_rad3) (δ * log_Ng)
  have h3 : (δ + RealLogField.ofQ (Q.frac 3 4)) * log_Ng ≤ 1 * log_Ng :=
    mul_le_mul_of_nonneg_right' hNg_nn hδ
  rw [RealLogField.one_mul] at h3
  exact RealLogField.le_trans h2 (RealLogField.le_trans (RealLogField.add_le_add_left h3 log_rad3) hsum_le)

/-- **Lemma 3.2(4) — Active `2`-Adic Flag Penalty (`m ≥ 6 + 4 η_2`):** -/
theorem active_q2_penalty_eq {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (v : NFPlace) (hq2 : v.q = 2) (hm : Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) =
    RealLogField.ofQ (Q.frac 2 3 * (Q.frac 3 2 + v.eta2) * cfg.g0_lo +
                      Q.frac 1 3 * (1 + v.eta2) * cfg.g1_lo) := by
  have hvA_pos : v.vA > 0 := by
    by_cases h0 : v.vA = 0
    · exfalso
      have hm0 : v.mA = 0 := by
        unfold NFPlace.mA; rw [h0]; show Q.mk' 0 v.e0 v.he0 = 0
        unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
      rw [hm0] at hm
      have he2_nn : (0 : Q) ≤ v.eta2 := by
        unfold NFPlace.eta2; split
        · exact Q.le_trans (by decide : (0 : Q) ≤ 1) (Q.le_max_left 1 v.ellK)
        · exact Q.le_of_lt v.hK_pos
      have hpos : (0 : Q) < Q.ofInt 6 + Q.ofInt 4 * v.eta2 := by
        have hR : (0 : R) < RealLogField.ofQ (Q.ofInt 6 + Q.ofInt 4 * v.eta2) := by
          rw [RealLogField.ofQ_add, RealLogField.ofQ_mul]
          have h4 : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 4) * RealLogField.ofQ v.eta2 :=
            RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (ofQ_nonneg he2_nn)
          exact lt_of_lt_of_le' (ofQ_pos (by decide : (0 : Q) < Q.ofInt 6))
            (by have h := RealLogField.add_le_add_left h4 (RealLogField.ofQ (Q.ofInt 6)); rwa [add_zero'] at h)
        exact ofQ_lt_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
      have hlt : (0 : Q) < 0 := Q.lt_of_lt_of_le hpos hm
      have : (0 : Int) * 1 < 0 * 1 := hlt
      omega
    · omega
  have hvA0 : (v.vA == 0) = false := beq_false_of_ne (by omega)
  unfold localGainFX08
  simp only [hq2, beq_self_eq_true, hvA0, Bool.false_eq_true, hm, ↓reduceIte]
  have hrate_eq : cfg.rate_inf = (cfg.g0_lo + cfg.g1_lo) / Q.ofInt 6 := hcfg.2.2.2.2.2.2.1
  rw [ofQ_sub, RealLogField.ofQ_mul, hrate_eq, ofQ_div _ _ (by decide), RealLogField.ofQ_add]
  rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
      RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
      RealLogField.ofQ_mul, RealLogField.ofQ_mul,
      ofQ_sub, ofQ_sub, ofQ_sub, ofQ_sub,
      ofQ_div _ _ (by decide), ofQ_div _ _ (by decide),
      RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_one]
  have hdiv : ∀ (x : R) (k : Nat) (hk : k > 0), x / ofNatR k = RealLogField.ofQ (Q.frac 1 k hk) * x := by
    intro x k hk
    rw [NFPlace.ofQ_frac_one_eq_inv k hk, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
        RealLogField.one_mul, RealLogField.mul_comm]
  show RealLogField.ofQ (R := R) v.mA * ((RealLogField.ofQ cfg.g0_lo + RealLogField.ofQ cfg.g1_lo) / ofNatR 6) -
      (RealLogField.ofQ (Q.frac 2 3) * ((RealLogField.ofQ v.mA + ofNatR 2) / ofNatR 4 - ofNatR 2 - RealLogField.ofQ v.eta2) * RealLogField.ofQ cfg.g0_lo +
       RealLogField.ofQ (Q.frac 1 3) * (RealLogField.ofQ v.mA / ofNatR 2 - 1 - RealLogField.ofQ v.eta2) * RealLogField.ofQ cfg.g1_lo) =
      RealLogField.ofQ (Q.frac 2 3) * (RealLogField.ofQ (Q.frac 3 2) + RealLogField.ofQ v.eta2) * RealLogField.ofQ cfg.g0_lo +
      RealLogField.ofQ (Q.frac 1 3) * (1 + RealLogField.ofQ v.eta2) * RealLogField.ofQ cfg.g1_lo
  -- Reduce to elementary rational coefficient identities:
  have h24 : (RealLogField.ofQ (R := R) v.mA + ofNatR 2) / ofNatR 4 - ofNatR 2 - RealLogField.ofQ v.eta2 =
      RealLogField.ofQ (Q.frac 1 4) * RealLogField.ofQ v.mA - (RealLogField.ofQ (Q.frac 3 2) + RealLogField.ofQ v.eta2) := by
    rw [hdiv _ 4 (by decide), RealLogField.left_distrib]
    have c1 : RealLogField.ofQ (R := R) (Q.frac 1 4) * ofNatR 2 - ofNatR 2 = -(RealLogField.ofQ (Q.frac 3 2)) := by
      show RealLogField.ofQ (Q.frac 1 4) * RealLogField.ofQ (Q.ofNat 2) - RealLogField.ofQ (Q.ofNat 2) = _
      rw [← RealLogField.ofQ_mul, ← ofQ_sub, ← RealLogField.ofQ_neg]; apply ofQ_eq_of_cross; decide
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add']
    have e : RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ v.mA + RealLogField.ofQ (Q.frac 1 4) * ofNatR 2 + -(ofNatR 2) + -(RealLogField.ofQ v.eta2) =
        RealLogField.ofQ (Q.frac 1 4) * RealLogField.ofQ v.mA + (RealLogField.ofQ (Q.frac 1 4) * ofNatR 2 - ofNatR 2) + -(RealLogField.ofQ v.eta2) := by
      rw [RealLogField.sub_eq_add_neg]; ac_rfl
    rw [e, c1, RealLogField.add_assoc]
  have h12 : RealLogField.ofQ (R := R) v.mA / ofNatR 2 - 1 - RealLogField.ofQ v.eta2 =
      RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ v.mA - (1 + RealLogField.ofQ v.eta2) := by
    rw [hdiv _ 2 (by decide), RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
        RealLogField.sub_eq_add_neg, neg_add', RealLogField.add_assoc]
  rw [h24, h12, hdiv (RealLogField.ofQ cfg.g0_lo + RealLogField.ofQ cfg.g1_lo) 6 (by decide),
      RealLogField.left_distrib, RealLogField.left_distrib,
      mul_sub', mul_sub', sub_mul', sub_mul',
      ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 2 3)),
      ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 3))]
  have h23_14 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 4) = RealLogField.ofQ (Q.frac 1 6) := by
    rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
  have h13_12 : RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ (Q.frac 1 2) = RealLogField.ofQ (Q.frac 1 6) := by
    rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
  rw [h23_14, h13_12, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      neg_add', neg_add', neg_add', neg_neg', neg_neg']
  have c0 : RealLogField.ofQ (R := R) v.mA * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g0_lo) =
      RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g0_lo := by ac_rfl
  have c1 : RealLogField.ofQ (R := R) v.mA * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g1_lo) =
      RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g1_lo := by ac_rfl
  rw [c0, c1]
  have e :
      RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g0_lo +
      RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g1_lo +
      (-(RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g0_lo) +
       RealLogField.ofQ (Q.frac 2 3) * (RealLogField.ofQ (Q.frac 3 2) + RealLogField.ofQ v.eta2) * RealLogField.ofQ cfg.g0_lo +
       (-(RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g1_lo) +
        RealLogField.ofQ (Q.frac 1 3) * (1 + RealLogField.ofQ v.eta2) * RealLogField.ofQ cfg.g1_lo)) =
      (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g0_lo +
       -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g0_lo)) +
      (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g1_lo +
       -(RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g1_lo)) +
      (RealLogField.ofQ (Q.frac 2 3) * (RealLogField.ofQ (Q.frac 3 2) + RealLogField.ofQ v.eta2) * RealLogField.ofQ cfg.g0_lo +
       RealLogField.ofQ (Q.frac 1 3) * (1 + RealLogField.ofQ v.eta2) * RealLogField.ofQ cfg.g1_lo) := by ac_rfl
  rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add, RealLogField.zero_add]

/-- **Lemma 3.2(5) — Active `3`-Adic Flag Penalty (`m ≥ 3 + 4 h_K`):** -/
theorem active_q3_penalty_eq {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (v : NFPlace) (hq3 : v.q = 3) (hm : Q.ofInt 3 + Q.ofInt 4 * v.hK ≤ v.mA) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) =
    RealLogField.ofQ (Q.ofInt 3 * cfg.rate_inf + v.hK * (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo)) := by
  have hvA_pos : v.vA > 0 := by
    by_cases h0 : v.vA = 0
    · exfalso
      have hm0 : v.mA = 0 := by
        unfold NFPlace.mA; rw [h0]; show Q.mk' 0 v.e0 v.he0 = 0
        unfold Q.mk'; simp [Nat.gcd_zero_left, Nat.div_self v.he0]; rfl
      rw [hm0] at hm
      have hpos : (0 : Q) < Q.ofInt 3 + Q.ofInt 4 * v.hK := by
        have hR : (0 : R) < RealLogField.ofQ (Q.ofInt 3 + Q.ofInt 4 * v.hK) := by
          rw [RealLogField.ofQ_add, RealLogField.ofQ_mul]
          have h4 : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 4) * RealLogField.ofQ v.hK :=
            RealLogField.mul_nonneg (ofQ_nonneg (by decide)) (ofQ_nonneg (Q.le_of_lt v.hK_pos))
          exact lt_of_lt_of_le' (ofQ_pos (by decide : (0 : Q) < Q.ofInt 3))
            (by have h := RealLogField.add_le_add_left h4 (RealLogField.ofQ (Q.ofInt 3)); rwa [add_zero'] at h)
        exact ofQ_lt_iff (R := R).mp (by rwa [RealLogField.ofQ_zero])
      have hlt : (0 : Q) < 0 := Q.lt_of_lt_of_le hpos hm
      have : (0 : Int) * 1 < 0 * 1 := hlt
      omega
    · omega
  have hvA0 : (v.vA == 0) = false := beq_false_of_ne (by omega)
  have h32 : ((3 : Nat) == 2) = false := by decide
  unfold localGainFX08
  simp only [hq3, h32, beq_self_eq_true, hvA0, Bool.false_eq_true, hm, ↓reduceIte]
  have hrate_eq : cfg.rate_inf = (cfg.g0_lo + cfg.g1_lo) / Q.ofInt 6 := hcfg.2.2.2.2.2.2.1
  have hdiv : ∀ (x : R) (k : Nat) (hk : k > 0), x / ofNatR k = RealLogField.ofQ (Q.frac 1 k hk) * x := by
    intro x k hk
    rw [NFPlace.ofQ_frac_one_eq_inv k hk, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
        RealLogField.one_mul, RealLogField.mul_comm]
  have h23_14 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ (Q.frac 1 4) = RealLogField.ofQ (Q.frac 1 6) := by
    rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
  have h13_12 : RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ (Q.frac 1 2) = RealLogField.ofQ (Q.frac 1 6) := by
    rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
  rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_add,
      RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
      RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_add,
      RealLogField.ofQ_mul, RealLogField.ofQ_mul,
      ofQ_sub, ofQ_sub, ofQ_div _ _ (by decide), ofQ_div _ _ (by decide), ofQ_sub,
      hrate_eq, ofQ_div _ _ (by decide), RealLogField.ofQ_add]
  show RealLogField.ofQ v.mA * ((RealLogField.ofQ cfg.g0_lo + RealLogField.ofQ cfg.g1_lo) / ofNatR 6) -
      (RealLogField.ofQ (Q.frac 2 3) * ((RealLogField.ofQ v.mA - ofNatR 3) / ofNatR 4 - RealLogField.ofQ v.hK) * RealLogField.ofQ cfg.g0_lo +
       RealLogField.ofQ (Q.frac 1 3) * ((RealLogField.ofQ v.mA - ofNatR 3) / ofNatR 2 - RealLogField.ofQ v.hK) * RealLogField.ofQ cfg.g1_lo) =
      ofNatR 3 * ((RealLogField.ofQ cfg.g0_lo + RealLogField.ofQ cfg.g1_lo) / ofNatR 6) +
      RealLogField.ofQ v.hK * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.g0_lo + RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.g1_lo)
  rw [hdiv (RealLogField.ofQ v.mA - ofNatR 3) 4 (by decide),
      hdiv (RealLogField.ofQ v.mA - ofNatR 3) 2 (by decide),
      hdiv (RealLogField.ofQ cfg.g0_lo + RealLogField.ofQ cfg.g1_lo) 6 (by decide),
      mul_sub' (RealLogField.ofQ (Q.frac 1 4)), mul_sub' (RealLogField.ofQ (Q.frac 1 2)),
      mul_sub' (RealLogField.ofQ (Q.frac 2 3)), mul_sub' (RealLogField.ofQ (Q.frac 2 3)),
      mul_sub' (RealLogField.ofQ (Q.frac 1 3)), mul_sub' (RealLogField.ofQ (Q.frac 1 3)),
      sub_mul', sub_mul', sub_mul', sub_mul',
      ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 2 3)),
      ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 2 3)),
      ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 3)),
      ← RealLogField.mul_assoc (RealLogField.ofQ (Q.frac 1 3)),
      h23_14, h13_12,
      RealLogField.left_distrib, RealLogField.left_distrib, RealLogField.left_distrib, RealLogField.left_distrib]
  -- Simplify `(1/6) * (m - 3) = (1/6) m - (1/6) * 3`:
  have s0 : RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g0_lo =
      RealLogField.ofQ v.mA * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g0_lo) := by ac_rfl
  have s1 : RealLogField.ofQ (R := R) (Q.frac 1 6) * RealLogField.ofQ v.mA * RealLogField.ofQ cfg.g1_lo =
      RealLogField.ofQ v.mA * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g1_lo) := by ac_rfl
  have s2 : RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR 3 * RealLogField.ofQ cfg.g0_lo =
      ofNatR 3 * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g0_lo) := by ac_rfl
  have s3 : RealLogField.ofQ (R := R) (Q.frac 1 6) * ofNatR 3 * RealLogField.ofQ cfg.g1_lo =
      ofNatR 3 * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g1_lo) := by ac_rfl
  have s4 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ v.hK * RealLogField.ofQ cfg.g0_lo =
      RealLogField.ofQ v.hK * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.g0_lo) := by ac_rfl
  have s5 : RealLogField.ofQ (R := R) (Q.frac 1 3) * RealLogField.ofQ v.hK * RealLogField.ofQ cfg.g1_lo =
      RealLogField.ofQ v.hK * (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.g1_lo) := by ac_rfl
  rw [s0, s1, s2, s3, s4, s5,
      RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      neg_add', neg_add', neg_add', neg_add', neg_add', neg_neg', neg_neg', neg_neg', neg_neg']
  let A0 := RealLogField.ofQ (R := R) v.mA * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g0_lo)
  let A1 := RealLogField.ofQ (R := R) v.mA * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g1_lo)
  let B0 := ofNatR (R := R) 3 * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g0_lo)
  let B1 := ofNatR (R := R) 3 * (RealLogField.ofQ (Q.frac 1 6) * RealLogField.ofQ cfg.g1_lo)
  let H0 := RealLogField.ofQ (R := R) v.hK * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.g0_lo)
  let H1 := RealLogField.ofQ (R := R) v.hK * (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ cfg.g1_lo)
  show A0 + A1 + ((-A0 + B0 + H0) + (-A1 + B1 + H1)) = B0 + B1 + (H0 + H1)
  have e : A0 + A1 + ((-A0 + B0 + H0) + (-A1 + B1 + H1)) =
      (A0 + -A0) + (A1 + -A1) + (B0 + B1 + (H0 + H1)) := by ac_rfl
  rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add, RealLogField.zero_add]

/-- **Lemma 8.1(1a) — Universal `q = 2` Penalty Over `Q` (`e_0 = 1, ℓ_K = 0`, ALL `m ∈ Z_{≥0}`):** -/
theorem univ_q2_penalty_Q {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (v : NFPlace) (hq2 : v.q = 2) (he0 : v.e0 = 1) (hell : v.ellK = 0) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤
    RealLogField.ofQ (Q.ofInt 9 * cfg.rate_inf + Q.frac 31 8 * cfg.L2_r) := by
  have hhK : v.hK = 1 := by
    unfold NFPlace.hK; rw [hell, NFPlace.Q_frac_den_eq 1 v.he0 (by decide) he0]; decide
  have heta : v.eta2 = 1 := by
    unfold NFPlace.eta2; rw [hell, hhK]; split <;> decide
  have hm_eq : v.mA = Q.ofNat v.vA := by
    unfold NFPlace.mA; rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) he0]
    show Q.mk' (v.vA : Int) 1 _ = Q.ofNat v.vA
    unfold Q.mk' Q.ofNat; simp
  have hrate_nn : (0 : R) ≤ RealLogField.ofQ cfg.rate_inf := by
    have h1 : Q.frac 1 12 < cfg.rate_inf := by
      have hm := hcfg.2.2.2.2.2.2.2.2.1
      have hmeq := hcfg.2.2.2.2.2.2.2.1
      have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
        rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
      exact ofQ_lt_iff (R := R).mp (lt_of_sub_pos hR)
    exact ofQ_nonneg (Q.le_of_lt (Q.lt_trans (by decide : (0 : Q) < Q.frac 1 12) h1))
  by_cases hm10 : v.vA ≥ 10
  · have hm_ge : Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA := by
      rw [heta, hm_eq]; show (10 : Int) * 1 ≤ (v.vA : Int) * 1; omega
    rw [active_q2_penalty_eq hcfg v hq2 hm_ge, heta]
    have hcert := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsimp : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + 1) * cfg.g0_lo +
        Q.frac 1 3 * (1 + 1) * cfg.g1_lo) =
        RealLogField.ofQ (Q.frac 5 3 * cfg.g0_lo + Q.frac 2 3 * cfg.g1_lo) := by
      rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
          RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo,
          RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo]
      have c1 : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + 1)) = RealLogField.ofQ (Q.frac 5 3) := by
        apply ofQ_eq_of_cross; decide
      have c2 : RealLogField.ofQ (R := R) (Q.frac 1 3 * (1 + 1)) = RealLogField.ofQ (Q.frac 2 3) := by
        apply ofQ_eq_of_cross; decide
      rw [c1, c2]
    rw [hsimp]
    exact RealLogField.ofQ_le_iff.mpr hcert
  · -- `v.vA ≤ 9`: `localGainFX08` is either `-(L2_r * 31/8)` (for `vA ≤ 3`) or intermediate (`4 ≤ vA ≤ 9`)!
    -- Wait: for `4 ≤ vA ≤ 9`, intermediate gain has `d_1 = (vA - 4)/2 ≥ 0` and `d_0 = (vA - 10)/4 ≥ -6/4 = -3/2 > -31/8`!
    -- Even better: directly check all 10 finite cases `vA = 0..9`!
    have hm_lt : ¬ (Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA) := by
      rw [heta, hm_eq]; show ¬ ((10 : Int) * 1 ≤ (v.vA : Int) * 1); omega
    have hpen_le : RealLogField.ofQ (R := R) (-(cfg.L2_r * (v.ellK + Q.frac 31 8))) ≤
        RealLogField.ofQ (localGainFX08 cfg none v) := by
      unfold localGainFX08
      simp only [hq2, beq_self_eq_true, ↓reduceIte, hm_lt]
      by_cases hv0 : v.vA = 0
      · simp only [hv0, beq_self_eq_true, ↓reduceIte]; exact RealLogField.le_refl _
      · have hv0b : (v.vA == 0) = false := beq_false_of_ne hv0
        simp only [hv0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hmid : Q.ofInt 2 + Q.ofInt 2 * v.eta2 ≤ v.mA
        · simp only [hmid, ↓reduceIte]
          -- `d_1 ≥ 0`, `g1_lo ≥ 0`, and `(2/3) * ((m+2)/4 - 3) ≥ -(31/8)` since `m ≥ 4`:
          rw [hell, heta, RealLogField.ofQ_neg, RealLogField.ofQ_mul, RealLogField.ofQ_add,
              RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add,
              RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
          have h1nn : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ (v.mA / Q.ofInt 2 - 1 - 1) * RealLogField.ofQ cfg.g1_lo := by
            apply RealLogField.mul_nonneg _ (ofQ_nonneg hcfg.2.2.2.2.1)
            apply RealLogField.mul_nonneg (ofQ_nonneg (by decide))
            rw [hm_eq]
            rw [heta, hm_eq] at hmid
            have hv4 : v.vA ≥ 4 := by have : (4 : Int) * 1 ≤ (v.vA : Int) * 1 := hmid; omega
            rw [ofQ_sub, ofQ_sub, ofQ_div _ _ (by decide)]
            apply sub_nonneg_of_le
            have h2 : ofNatR (R := R) 4 / ofNatR 2 ≤ ofNatR v.vA / ofNatR 2 :=
              div_le_div_of_pos_right (ofNatR_pos (by decide)) (ofNatR_le hv4)
            have h42 : ofNatR (R := R) 4 / ofNatR 2 - 1 = 1 := by
              have hc : Q.ofInt 4 / Q.ofInt 2 - 1 = 1 := by decide
              have h := congrArg (RealLogField.ofQ (R := R)) hc
              rw [ofQ_sub, ofQ_div _ _ (by decide), RealLogField.ofQ_one] at h; exact h
            have hsub := sub_le_sub' h2 (RealLogField.le_refl (1 : R))
            rw [h42] at hsub
            rwa [RealLogField.ofQ_one]
          have h2ge : -(RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 31 8)) ≤
              RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.L2_r *
              RealLogField.ofQ ((v.mA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 1) := by
            have hL2_nn : (0 : R) ≤ RealLogField.ofQ cfg.L2_r := ofQ_nonneg (Q.le_of_lt hcfg.2.1)
            have hcoeff : -(RealLogField.ofQ (R := R) (Q.frac 31 8)) ≤
                RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ ((v.mA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 1) := by
              rw [← RealLogField.ofQ_neg, ← RealLogField.ofQ_mul, hm_eq]
              apply RealLogField.ofQ_le_iff.mpr
              -- Since `v.vA ≥ 0`, `(vA + 2)/4 - 3 ≥ 2/4 - 3 = -5/2`, and `(2/3)*(-5/2) = -5/3 > -31/8`!
              have hlo : -(Q.frac 31 8) ≤ Q.frac 2 3 * ((Q.ofNat 0 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 1) := by decide
              apply Q.le_trans hlo
              have hR : RealLogField.ofQ (R := R) (Q.frac 2 3 * ((Q.ofNat 0 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 1)) ≤
                  RealLogField.ofQ (Q.frac 2 3 * ((Q.ofNat v.vA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 1)) := by
                rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul]
                apply mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide))
                rw [ofQ_sub, ofQ_sub, ofQ_sub, ofQ_sub, ofQ_div _ _ (by decide), ofQ_div _ _ (by decide),
                    RealLogField.ofQ_add, RealLogField.ofQ_add]
                exact sub_le_sub' (sub_le_sub' (div_le_div_of_pos_right (ofNatR_pos (by decide))
                  (add_le_add_right' (ofNatR_le (Nat.zero_le v.vA)) _)) (RealLogField.le_refl _)) (RealLogField.le_refl _)
              exact RealLogField.ofQ_le_iff (R := R).mp hR
            have hm := mul_le_mul_of_nonneg_left' hL2_nn hcoeff
            rw [mul_neg'] at hm
            have e : RealLogField.ofQ (R := R) cfg.L2_r * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ ((v.mA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 1)) =
                RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ ((v.mA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 1) := by ac_rfl
            rwa [e] at hm
          have hsum := add_le_add' h1nn h2ge
          rwa [RealLogField.zero_add] at hsum
        · simp only [hmid, ↓reduceIte]; exact RealLogField.le_refl _
    rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
    have hm_le9 : RealLogField.ofQ (R := R) v.mA ≤ RealLogField.ofQ (Q.ofInt 9) := by
      rw [hm_eq]; exact RealLogField.ofQ_le_iff.mpr (by show (v.vA : Int) * 1 ≤ 9 * 1; omega)
    have h1 := mul_le_mul_of_nonneg_right' hrate_nn hm_le9
    have h2 : -(RealLogField.ofQ (R := R) (localGainFX08 cfg none v)) ≤
        RealLogField.ofQ (Q.frac 31 8) * RealLogField.ofQ cfg.L2_r := by
      have hn := neg_le_neg' hpen_le
      rw [hell, RealLogField.ofQ_neg, neg_neg', RealLogField.ofQ_mul, RealLogField.ofQ_add,
          RealLogField.ofQ_zero, RealLogField.zero_add, RealLogField.mul_comm] at hn
      exact hn
    rw [RealLogField.sub_eq_add_neg]
    exact add_le_add' h1 h2

/-- **Lemma 8.1(1b) & (2b) — Universal `q = 3` Penalty Over `Q` & `Q(√2)` (`e_0 = 1, ℓ_K = 0`):** -/
theorem univ_q3_penalty_unram {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (v : NFPlace) (hq3 : v.q = 3) (he0 : v.e0 = 1) (hell : v.ellK = 0) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤
    RealLogField.ofQ (Q.ofInt 6 * cfg.rate_inf + Q.frac 23 12 * cfg.L2_r) := by
  have hhK : v.hK = 1 := by
    unfold NFPlace.hK; rw [hell, NFPlace.Q_frac_den_eq 1 v.he0 (by decide) he0]; decide
  have hm_eq : v.mA = Q.ofNat v.vA := by
    unfold NFPlace.mA; rw [NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) he0]
    show Q.mk' (v.vA : Int) 1 _ = Q.ofNat v.vA
    unfold Q.mk' Q.ofNat; simp
  by_cases hm7 : v.vA ≥ 7
  · have hm_ge : Q.ofInt 3 + Q.ofInt 4 * v.hK ≤ v.mA := by
      rw [hhK, hm_eq]; show (7 : Int) * 1 ≤ (v.vA : Int) * 1; omega
    rw [active_q3_penalty_eq hcfg v hq3 hm_ge, hhK]
    have hcert := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsimp : RealLogField.ofQ (R := R) (Q.ofInt 3 * cfg.rate_inf +
        1 * (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo)) =
        RealLogField.ofQ (Q.ofInt 3 * cfg.rate_inf + Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo) := by
      rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
          RealLogField.ofQ_mul 1, RealLogField.ofQ_one, RealLogField.one_mul,
          RealLogField.ofQ_add, RealLogField.add_assoc]
    rw [hsimp]
    exact RealLogField.ofQ_le_iff.mpr hcert
  · have hm_lt : ¬ (Q.ofInt 3 + Q.ofInt 4 * v.hK ≤ v.mA) := by
      rw [hhK, hm_eq]; show ¬ ((7 : Int) * 1 ≤ (v.vA : Int) * 1); omega
    have h32 : ((3 : Nat) == 2) = false := by decide
    have hloc : localGainFX08 cfg none v = -(cfg.L2_r * (v.ellK + Q.frac 23 12)) := by
      unfold localGainFX08
      simp only [hq3, h32, beq_self_eq_true, Bool.false_eq_true, hm_lt, ↓reduceIte]
      split <;> rfl
    rw [hloc, hell, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_neg, RealLogField.sub_eq_add_neg,
        neg_neg', RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_zero, RealLogField.zero_add,
        RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
        RealLogField.mul_comm (RealLogField.ofQ cfg.L2_r)]
    apply add_le_add_right'
    have hrate_nn : (0 : R) ≤ RealLogField.ofQ cfg.rate_inf := by
      have hm := hcfg.2.2.2.2.2.2.2.2.1
      have hmeq := hcfg.2.2.2.2.2.2.2.1
      have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
        rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
      exact le_of_lt' (lt_trans' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 12)) (lt_of_sub_pos hR))
    have hm_le6 : RealLogField.ofQ (R := R) v.mA ≤ RealLogField.ofQ (Q.ofInt 6) := by
      rw [hm_eq]; exact RealLogField.ofQ_le_iff.mpr (by show (v.vA : Int) * 1 ≤ 6 * 1; omega)
    exact mul_le_mul_of_nonneg_right' hrate_nn hm_le6

/-- **Lemma 8.1(2a) — Universal `q = 2` Half-Integer Penalty Over `Q(√2)` (Including `m̃ = 27/2`!):**
    Covers ALL `v.vA : Nat` (`m̃ = v.vA / 2 ∈ (1/2) Z_{≥0}`): `vA ≤ 26` (`m̃ ≤ 13`),
    exact boundary **`vA = 27` (`m̃ = 27/2 = 13.5`)**, and `vA ≥ 28` (`m̃ ≥ 14`). -/
theorem univ_q2_penalty_Qsqrt2_halfint {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (v : NFPlace) (hq2 : v.q = 2) (he0 : v.e0 = 2) (hell : v.ellK = Q.frac 3 2) (hrat : v.ratA2 = false) :
    RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) ≤
    RealLogField.ofQ (Q.ofInt 13 * cfg.rate_inf + Q.frac 43 8 * cfg.L2_r) := by
  have hhK : v.hK = 2 := by
    unfold NFPlace.hK; rw [hell, NFPlace.Q_frac_den_eq 1 v.he0 (by decide) he0]; decide
  have heta : v.eta2 = 2 := by unfold NFPlace.eta2; rw [hrat, hhK]; rfl
  have hm_eq : v.mA = Q.frac (v.vA : Int) 2 := by
    unfold NFPlace.mA; exact NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) he0
  have hrate_nn : (0 : R) ≤ RealLogField.ofQ cfg.rate_inf := by
    have hm := hcfg.2.2.2.2.2.2.2.2.1
    have hmeq := hcfg.2.2.2.2.2.2.2.1
    have hR : (0 : R) < RealLogField.ofQ cfg.rate_inf - RealLogField.ofQ (Q.frac 1 12) := by
      rw [← ofQ_sub, ← hmeq]; exact ofQ_pos hm
    exact le_of_lt' (lt_trans' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 12)) (lt_of_sub_pos hR))
  by_cases hv28 : v.vA ≥ 28
  · -- Case 3 (`m̃ ≥ 14`): both flags active, penalty `(7/3) g0 + g1 ≤ 13 rate_inf + (43/8) L2_r`
    have hm_ge : Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA := by
      rw [heta, hm_eq]
      have hspec := Q.mk'_spec (v.vA : Int) 2 (by decide)
      have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 2 (by decide))
      show (14 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤
           (Q.mk' (v.vA : Int) 2 (by decide)).num * 1
      have : (28 : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) ≤
          (v.vA : Int) * ((Q.mk' (v.vA : Int) 2 (by decide)).den : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    rw [active_q2_penalty_eq hcfg v hq2 hm_ge, heta]
    have hcert := hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsimp : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + 2) * cfg.g0_lo +
        Q.frac 1 3 * (1 + 2) * cfg.g1_lo) =
        RealLogField.ofQ (Q.frac 7 3 * cfg.g0_lo + cfg.g1_lo) := by
      rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
          RealLogField.ofQ_mul _ cfg.g0_lo, RealLogField.ofQ_mul _ cfg.g1_lo,
          RealLogField.ofQ_mul _ cfg.g0_lo]
      have c1 : RealLogField.ofQ (R := R) (Q.frac 2 3 * (Q.frac 3 2 + 2)) = RealLogField.ofQ (Q.frac 7 3) := by
        apply ofQ_eq_of_cross; decide
      have c2 : RealLogField.ofQ (R := R) (Q.frac 1 3 * (1 + 2)) = 1 := by
        rw [← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
      rw [c1, c2, RealLogField.one_mul]
    rw [hsimp]
    exact RealLogField.ofQ_le_iff.mpr hcert
  · by_cases hv27 : v.vA = 27
    · -- **EXACT HALF-INTEGER BOUNDARY `m̃ = 27/2 = 13.5`!**
      have hm27 : v.mA = Q.frac 27 2 := by rw [hm_eq, hv27]; rfl
      have hloc : localGainFX08 cfg none v =
          Q.frac 1 3 * (Q.frac 27 2 / Q.ofInt 2 - 1 - 2) * cfg.g1_lo +
          Q.frac 2 3 * cfg.L2_r * ((Q.frac 27 2 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2) := by
        unfold localGainFX08
        simp only [hq2, hv27, beq_self_eq_true, heta, hm27, ↓reduceIte]
        rfl
      rw [hloc, hm27]
      have hloc_eq : RealLogField.ofQ (R := R)
          (Q.frac 27 2 * cfg.rate_inf -
           (Q.frac 1 3 * (Q.frac 27 2 / Q.ofInt 2 - 1 - 2) * cfg.g1_lo +
            Q.frac 2 3 * cfg.L2_r * ((Q.frac 27 2 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2))) =
          RealLogField.ofQ (Q.frac 27 2 * cfg.rate_inf - (Q.frac 5 4 * cfg.g1_lo - Q.frac 1 12 * cfg.L2_r)) := by
        rw [ofQ_sub, ofQ_sub, RealLogField.ofQ_add, ofQ_sub,
            RealLogField.ofQ_mul _ cfg.g1_lo, RealLogField.ofQ_mul _ cfg.g1_lo,
            RealLogField.ofQ_mul _ cfg.L2_r,
            RealLogField.ofQ_mul (Q.frac 2 3 * cfg.L2_r), RealLogField.ofQ_mul (Q.frac 2 3)]
        have c1 : RealLogField.ofQ (R := R) (Q.frac 1 3 * (Q.frac 27 2 / Q.ofInt 2 - 1 - 2)) =
            RealLogField.ofQ (Q.frac 5 4) := by apply ofQ_eq_of_cross; decide
        have c2 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ cfg.L2_r *
            RealLogField.ofQ ((Q.frac 27 2 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2) =
            -(RealLogField.ofQ (Q.frac 1 12) * RealLogField.ofQ cfg.L2_r) := by
          have e : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ cfg.L2_r *
              RealLogField.ofQ ((Q.frac 27 2 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2) =
              RealLogField.ofQ (Q.frac 2 3 * ((Q.frac 27 2 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2)) *
              RealLogField.ofQ cfg.L2_r := by rw [RealLogField.ofQ_mul]; ac_rfl
          rw [e]
          have cm : RealLogField.ofQ (R := R) (Q.frac 2 3 * ((Q.frac 27 2 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2)) =
              -(RealLogField.ofQ (Q.frac 1 12)) := by
            rw [← RealLogField.ofQ_neg]; apply ofQ_eq_of_cross; decide
          rw [cm, neg_mul']
        rw [c1, c2, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
      rw [hloc_eq]
      exact RealLogField.ofQ_le_iff.mpr hcfg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · -- Case 1 (`v.vA ≤ 26`, i.e. `m̃ ≤ 13`): `localGainFX08 ≥ -(L2_r * 43/8)`!
      have hv26 : v.vA ≤ 26 := by omega
      have hm_le13 : RealLogField.ofQ (R := R) v.mA ≤ RealLogField.ofQ (Q.ofInt 13) := by
        rw [hm_eq, ofQ_frac_nat_eq_div v.vA 2 (by decide)]
        apply div_le_of_le_mul' (ofNatR_pos (by decide))
        show ofNatR v.vA ≤ ofNatR 13 * ofNatR 2
        rw [← ofNatR_mul]; exact ofNatR_le hv26
      have hm_lt14 : ¬ (Q.ofInt 6 + Q.ofInt 4 * v.eta2 ≤ v.mA) := by
        intro hle
        have hR := RealLogField.ofQ_le_iff (R := R).mpr hle
        rw [heta] at hR
        have h14 : RealLogField.ofQ (R := R) (Q.ofInt 6 + Q.ofInt 4 * 2) = RealLogField.ofQ (Q.ofInt 14) := by
          apply ofQ_eq_of_cross; decide
        rw [h14] at hR
        have hlt : RealLogField.ofQ (R := R) (Q.ofInt 13) < RealLogField.ofQ (Q.ofInt 14) := ofQ_lt_iff.mpr (by decide)
        exact not_le_of_lt hlt (RealLogField.le_trans hR hm_le13)
      have hpen_le : RealLogField.ofQ (R := R) (-(cfg.L2_r * (v.ellK + Q.frac 31 8))) ≤
          RealLogField.ofQ (localGainFX08 cfg none v) := by
        unfold localGainFX08
        simp only [hq2, beq_self_eq_true, ↓reduceIte, hm_lt14]
        by_cases hv0 : v.vA = 0
        · simp only [hv0, beq_self_eq_true, ↓reduceIte]; exact RealLogField.le_refl _
        · have hv0b : (v.vA == 0) = false := beq_false_of_ne hv0
          simp only [hv0b, Bool.false_eq_true, ↓reduceIte]
          by_cases hmid : Q.ofInt 2 + Q.ofInt 2 * v.eta2 ≤ v.mA
          · simp only [hmid, ↓reduceIte]
            rw [hell, heta, RealLogField.ofQ_neg, RealLogField.ofQ_mul, RealLogField.ofQ_add,
                RealLogField.ofQ_add,
                RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
            have h1nn : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ (v.mA / Q.ofInt 2 - 1 - 2) * RealLogField.ofQ cfg.g1_lo := by
              apply RealLogField.mul_nonneg _ (ofQ_nonneg hcfg.2.2.2.2.1)
              apply RealLogField.mul_nonneg (ofQ_nonneg (by decide))
              rw [heta] at hmid
              have h6_le : RealLogField.ofQ (R := R) (Q.ofInt 6) ≤ RealLogField.ofQ v.mA := by
                have h := RealLogField.ofQ_le_iff (R := R).mpr hmid
                have c6 : RealLogField.ofQ (R := R) (Q.ofInt 2 + Q.ofInt 2 * 2) = RealLogField.ofQ (Q.ofInt 6) := by
                  apply ofQ_eq_of_cross; decide
                rwa [c6] at h
              rw [ofQ_sub, ofQ_sub, ofQ_div _ _ (by decide)]
              apply sub_nonneg_of_le
              have hdiv6 : ofNatR (R := R) 6 / ofNatR 2 ≤ RealLogField.ofQ v.mA / ofNatR 2 :=
                div_le_div_of_pos_right (ofNatR_pos (by decide)) h6_le
              have h62 : ofNatR (R := R) 6 / ofNatR 2 - 1 = ofNatR 2 := by
                have hc : Q.ofInt 6 / Q.ofInt 2 - 1 = Q.ofInt 2 := by decide
                have h := congrArg (RealLogField.ofQ (R := R)) hc
                rw [ofQ_sub, ofQ_div _ _ (by decide), RealLogField.ofQ_one] at h; exact h
              have hsub := sub_le_sub' hdiv6 (RealLogField.le_refl (1 : R))
              rw [h62] at hsub
              rw [RealLogField.ofQ_one]; exact hsub
            have h2ge : -(RealLogField.ofQ (R := R) cfg.L2_r * RealLogField.ofQ (Q.frac 3 2 + Q.frac 31 8)) ≤
                RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.L2_r *
                RealLogField.ofQ ((v.mA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2) := by
              have hL2_nn : (0 : R) ≤ RealLogField.ofQ cfg.L2_r := ofQ_nonneg (Q.le_of_lt hcfg.2.1)
              have hcoeff : -(RealLogField.ofQ (R := R) (Q.frac 3 2 + Q.frac 31 8)) ≤
                  RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ ((v.mA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2) := by
                have hlo : -(Q.frac 3 2 + Q.frac 31 8) ≤ Q.frac 2 3 * ((0 + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2) := by decide
                apply RealLogField.le_trans (by rw [← RealLogField.ofQ_neg]; exact RealLogField.ofQ_le_iff.mpr hlo)
                rw [RealLogField.ofQ_mul]
                apply mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide))
                rw [ofQ_sub, ofQ_sub, ofQ_sub, ofQ_sub, ofQ_div _ _ (by decide), ofQ_div _ _ (by decide),
                    RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_zero]
                have hm_nn : (0 : R) ≤ RealLogField.ofQ v.mA := by
                  rw [hm_eq, ofQ_frac_nat_eq_div v.vA 2 (by decide)]
                  exact div_nonneg' (ofNatR_nonneg v.vA) (ofNatR_pos (by decide))
                exact sub_le_sub' (sub_le_sub' (div_le_div_of_pos_right (ofNatR_pos (by decide))
                  (add_le_add_right' hm_nn _)) (RealLogField.le_refl _)) (RealLogField.le_refl _)
              have hm := mul_le_mul_of_nonneg_left' hL2_nn hcoeff
              rw [mul_neg'] at hm
              have e : RealLogField.ofQ (R := R) cfg.L2_r * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ ((v.mA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2)) =
                  RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ cfg.L2_r * RealLogField.ofQ ((v.mA + Q.ofInt 2) / Q.ofInt 4 - Q.ofInt 2 - 2) := by ac_rfl
              rwa [e] at hm
            have hsum := add_le_add' h1nn h2ge
            rw [RealLogField.zero_add, RealLogField.ofQ_add] at hsum
            exact hsum
          · simp only [hmid, ↓reduceIte]; exact RealLogField.le_refl _
      rw [ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
          RealLogField.sub_eq_add_neg]
      have h1 := mul_le_mul_of_nonneg_right' hrate_nn hm_le13
      have h2 : -(RealLogField.ofQ (R := R) (localGainFX08 cfg none v)) ≤
          RealLogField.ofQ (Q.frac 43 8) * RealLogField.ofQ cfg.L2_r := by
        have hn := neg_le_neg' hpen_le
        rw [hell, RealLogField.ofQ_neg, neg_neg', RealLogField.ofQ_mul, RealLogField.mul_comm] at hn
        have c43 : RealLogField.ofQ (R := R) (Q.frac 3 2 + Q.frac 31 8) = RealLogField.ofQ (Q.frac 43 8) := by
          apply ofQ_eq_of_cross; decide
        rwa [c43] at hn
      exact add_le_add' h1 h2

/-- **Cubic `m`-Qutrit Boundary Lemma (`Q(2 cos(2π/9))`, `e_0(3) = 3, h_K(3) = 5/3`):**
    Exact split at `v.vA ≥ 29` (`m_3' ≥ 29/3 = 3 + 4 h_K(3)`, active `3`-adic flags) vs
    `v.vA ≤ 28` (including `m_3' = 28/3`, where `64 * 3^{v.vA} ≤ 64 * 3^28`). -/
theorem cubic_qutrit_m3_boundary {cfg : FX08ProfileConfig} (hcfg : cfg.Valid)
    (v : NFPlace) (hq3 : v.q = 3) (he0 : v.e0 = 3) (hell : v.ellK = Q.frac 4 3) :
    (v.vA ≥ 29 →
      RealLogField.ofQ (R := R) (v.mA * cfg.rate_inf - localGainFX08 cfg none v) =
      RealLogField.ofQ (Q.ofInt 3 * cfg.rate_inf + Q.frac 5 3 * (Q.frac 2 3 * cfg.g0_lo + Q.frac 1 3 * cfg.g1_lo))) ∧
    (v.vA ≤ 28 → 64 * 3 ^ v.vA ≤ 64 * 3 ^ 28) := by
  constructor
  · intro hv29
    have hhK : v.hK = Q.frac 5 3 := by
      unfold NFPlace.hK; rw [hell, NFPlace.Q_frac_den_eq 1 v.he0 (by decide) he0]; decide
    have hm_eq : v.mA = Q.frac (v.vA : Int) 3 := by
      unfold NFPlace.mA; exact NFPlace.Q_frac_den_eq (v.vA : Int) v.he0 (by decide) he0
    have hm_ge : Q.ofInt 3 + Q.ofInt 4 * v.hK ≤ v.mA := by
      rw [hhK, hm_eq]
      have hspec := Q.mk'_spec (v.vA : Int) 3 (by decide)
      have hden := Q.den_pos_int (Q.mk' (v.vA : Int) 3 (by decide))
      have hc29 : Q.ofInt 3 + Q.ofInt 4 * Q.frac 5 3 = Q.frac 29 3 := by decide
      rw [hc29]
      show (29 : Int) * ((Q.mk' (v.vA : Int) 3 (by decide)).den : Int) ≤
           (Q.mk' (v.vA : Int) 3 (by decide)).num * 3
      have hle : (29 : Int) * ((Q.mk' (v.vA : Int) 3 (by decide)).den : Int) ≤
          (v.vA : Int) * ((Q.mk' (v.vA : Int) 3 (by decide)).den : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    rw [active_q3_penalty_eq hcfg v hq3 hm_ge, hhK]
  · intro hv28
    exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) hv28)

/-- Uniform-in-`p` active gain lemma: at good unramified `q ≥ 5, e_0 = 1, ℓ_K = 0, vA ≥ n0`,
    `localGainFX08 cfg (some u) v = vA * u.r_n0`. -/
theorem uniform_n0_active_gain_eq {cfg : FX08ProfileConfig} (u : UniformN0Config cfg)
    (v : NFPlace) (hq5 : v.q ≥ 5) (he0 : v.e0 = 1) (hell : v.ellK = 0) (hvA : u.n0 ≤ v.vA)
    (hu10 : u.n0 ≥ 10) :
    localGainFX08 cfg (some u) v = Q.ofNat v.vA * u.r_n0 := by
  have hq2 : (v.q == 2) = false := beq_false_of_ne (by omega)
  have hq3 : (v.q == 3) = false := beq_false_of_ne (by omega)
  have hv0 : (v.vA == 0) = false := beq_false_of_ne (by omega)
  unfold localGainFX08
  simp only [hq2, hq3, hv0, he0, hell, beq_self_eq_true, Bool.false_eq_true, Bool.true_and,
             decide_eq_true_eq, hvA, ↓reduceIte]

end LocalLaws

-- ============================================================================
-- PART 3: UNITARITY VANISHING OF `Δ_∞` & EXACT NORM-TO-DISTANCE REDUCTION
-- ============================================================================

section UnitarityAndMetrics

variable {R : Type} [RealLogField R]

/-- Maximum of three elements in `[RealLogField R]`. -/
def max2R (a b : R) : R := b + (a - b) -- unused; we state `max` explicitly via hypotheses or `Classical`
-- Even better: keep ZERO `Classical.choice` by computing `max3` directly using the unitarity theorem!

/-- **Theorem 1.1(1) — Unitarity Annihilates the Archimedean Deficit (`Δ_∞ ≡ 0`):**
    If at every real embedding `(A_j, X_j, K_j)` we have `A_j = X_j^2 + K_j` and `0 < X_j^2 < A_j`,
    then `0 < K_j < A_j`, every archimedean max equals `A_j`, and `Δ_∞ = (1/d) ∑ log(A_j / A_j) = 0`. -/
theorem unitarity_delta_inf_zero {d : Nat} (_hd : d > 0) (embs : List (R × R × R))
    (hunit : ∀ e ∈ embs, e.1 = e.2.1 * e.2.1 + e.2.2 ∧ 0 < e.2.1 * e.2.1 ∧ e.2.1 * e.2.1 < e.1) :
    (∀ e ∈ embs, 0 < e.2.2 ∧ e.2.2 < e.1 ∧ 0 < e.1) ∧
    (∀ (M : R × R × R → R),
      (∀ e ∈ embs, e.1 ≤ M e ∧ e.2.1 * e.2.1 ≤ M e ∧ e.2.2 ≤ M e ∧
        (M e ≤ e.1 ∨ M e ≤ e.2.1 * e.2.1 ∨ M e ≤ e.2.2)) →
      (1 / ofNatR d) * sumMapR (fun e => RealLogField.log (M e / e.1)) embs = 0) := by
  have hpos : ∀ e ∈ embs, 0 < e.2.2 ∧ e.2.2 < e.1 ∧ 0 < e.1 := by
    intro e he
    rcases hunit e he with ⟨hsum, hXpos, hXlt⟩
    have hApos : 0 < e.1 := lt_trans' hXpos hXlt
    have hKpos : 0 < e.2.2 := by
      have hsub : 0 < e.1 - e.2.1 * e.2.1 := sub_pos_of_lt hXlt
      have hKeq : e.1 - e.2.1 * e.2.1 = e.2.2 := by
        rw [hsum, RealLogField.add_comm, add_neg_cancel_right']
      rwa [hKeq] at hsub
    have hKlt : e.2.2 < e.1 := by
      have h := add_lt_add_right' hXpos e.2.2
      rwa [RealLogField.zero_add, ← hsum] at h
    exact ⟨hKpos, hKlt, hApos⟩
  refine ⟨hpos, fun M hM => ?_⟩
  have hsum0 : sumMapR (fun e => RealLogField.log (M e / e.1)) embs = 0 := by
    apply sumMapR_zero
    intro e he
    rcases hunit e he with ⟨_, _, hXlt⟩
    rcases hpos e he with ⟨_, hKlt, hApos⟩
    rcases hM e he with ⟨hAM, _, _, hcases⟩
    have hMA : M e ≤ e.1 := by
      rcases hcases with h1 | h2 | h3
      · exact h1
      · exact RealLogField.le_trans h2 (le_of_lt' hXlt)
      · exact RealLogField.le_trans h3 (le_of_lt' hKlt)
    have hEq : M e = e.1 := RealLogField.le_antisymm hMA hAM
    rw [hEq, div_self' (ne_of_gt hApos), RealLogField.log_one]
  rw [hsum0, mul_zero']

/-- **Theorem 1.1(3) — Exact Norm-to-Distance Reduction:**
    If `0 < K_j < A_j` at every embedding `(A_j, K_j)` in `(A1, K1) :: rest`, then
    `N(K) / N(A) ≤ K1 / A1`, with STRICT inequality `N(K) / N(A) < K1 / A1` whenever `d ≥ 2` (`rest ≠ []`)! -/
theorem unitarity_norm_to_distance {A1 K1 : R} (rest : List (R × R))
    (h1 : 0 < K1 ∧ K1 < A1)
    (hrest : ∀ e ∈ rest, 0 < e.2 ∧ e.2 < e.1) :
    let N_K := K1 * prodMapR (fun e => e.2) rest
    let N_A := A1 * prodMapR (fun e => e.1) rest
    N_K / N_A ≤ K1 / A1 ∧ (rest ≠ [] → N_K / N_A < K1 / A1) := by
  intro N_K N_A
  have hA1_pos : 0 < A1 := lt_trans' h1.1 h1.2
  have hPK_pos : 0 < prodMapR (fun e => e.2) rest := prodMapR_pos rest (fun e he => (hrest e he).1)
  have hPA_pos : 0 < prodMapR (fun e => e.1) rest :=
    prodMapR_pos rest (fun e he => lt_trans' (hrest e he).1 (hrest e he).2)
  have hNA_pos : 0 < N_A := RealLogField.mul_pos hA1_pos hPA_pos
  have hPK_le_PA : prodMapR (fun e => e.2) rest ≤ prodMapR (fun e => e.1) rest :=
    prodMapR_le_prodMapR rest (fun e he => ⟨le_of_lt' (hrest e he).1, le_of_lt' (hrest e he).2⟩)
  constructor
  · -- `N_K / N_A ≤ K1 / A1` <=> `K1 * prod K * A1 ≤ K1 * (A1 * prod A)`:
    apply div_le_of_le_mul' hNA_pos
    have hrhs : (K1 / A1) * N_A = K1 * prodMapR (fun e => e.1) rest := by
      show (K1 / A1) * (A1 * prodMapR (fun e => e.1) rest) = _
      rw [← RealLogField.mul_assoc, div_mul_cancel' (ne_of_gt hA1_pos)]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left' (le_of_lt' h1.1) hPK_le_PA
  · intro hne
    have hPK_lt_PA : prodMapR (fun e => e.2) rest < prodMapR (fun e => e.1) rest :=
      prodMapR_lt_prodMapR_of_nonempty rest hne hrest
    apply div_lt_of_lt_mul' hNA_pos
    have hrhs : (K1 / A1) * N_A = K1 * prodMapR (fun e => e.1) rest := by
      show (K1 / A1) * (A1 * prodMapR (fun e => e.1) rest) = _
      rw [← RealLogField.mul_assoc, div_mul_cancel' (ne_of_gt hA1_pos)]
    rw [hrhs]
    exact mul_lt_mul_of_pos_left' h1.1 hPK_lt_PA

-- ============================================================================
-- PART 4: `PU(2)` METRIC EQUIVALENCE (LEMMA 5.1) & `SU(3) → PU(3)` FACTOR 2/5 (LEMMA 7.1)
-- ============================================================================

/-- **Lemma 5.1 — Metric Equivalence on `PU(2)`:**
    For `0 ≤ c ≤ 1`, `d_proj = √(1 - c^2)` and `d_op = √(2(1 - c))` satisfy
    `d_proj ≤ d_op ≤ √2 * d_proj`. -/
theorem pu2_metric_equivalence {c : R} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    RealLogField.sqrt (1 - c * c) ≤ RealLogField.sqrt (ofNatR 2 * (1 - c)) ∧
    RealLogField.sqrt (ofNatR 2 * (1 - c)) ≤ RealLogField.sqrt (ofNatR 2) * RealLogField.sqrt (1 - c * c) := by
  have h1mc_nn : 0 ≤ 1 - c := sub_nonneg_of_le hc1
  have h1pc_ge1 : 1 ≤ 1 + c := by have h := RealLogField.add_le_add_left hc0 1; rwa [add_zero'] at h
  have h1pc_le2 : 1 + c ≤ ofNatR 2 := by
    have h2 : ofNatR (R := R) 2 = 1 + 1 := by have h := ofNatR_add (R := R) 1 1; rwa [ofNatR_one] at h
    rw [h2]; exact RealLogField.add_le_add_left hc1 1
  have hdiff_sq : 1 - c * c = (1 + c) * (1 - c) := by
    rw [right_distrib', mul_sub', mul_sub', RealLogField.one_mul, RealLogField.one_mul, mul_one',
        RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
    have e : 1 + -c + (c + -(c * c)) = (1 + -(c * c)) + (c + -c) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  have h1mc2_nn : 0 ≤ 1 - c * c := by
    rw [hdiff_sq]; exact RealLogField.mul_nonneg (RealLogField.le_trans (le_of_lt' RealLogField.zero_lt_one) h1pc_ge1) h1mc_nn
  constructor
  · apply sqrt_mono h1mc2_nn
    rw [hdiff_sq]
    exact mul_le_mul_of_nonneg_right' h1mc_nn h1pc_le2
  · rw [← sqrt_mul (ofNatR_nonneg 2) h1mc2_nn]
    apply sqrt_mono (RealLogField.mul_nonneg (ofNatR_nonneg 2) h1mc_nn)
    rw [hdiff_sq]
    have hge : 1 - c ≤ (1 + c) * (1 - c) := by
      have h := mul_le_mul_of_nonneg_right' h1mc_nn h1pc_ge1; rwa [RealLogField.one_mul] at h
    exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) hge

/-- Exact Chebyshev triple-angle polynomial identity `3 s - 4 s^3 = (3 - 4 s^2) s` and
    `2 ≤ 3 - 4 s^2` on `0 ≤ s ≤ 1/2`. -/
theorem chebyshev_triple_angle_ge_two {s : R} (hs0 : 0 ≤ s) (hs_half : s ≤ RealLogField.ofQ (Q.frac 1 2)) :
    ofNatR 3 * s - ofNatR 4 * (s * s * s) = (ofNatR 3 - ofNatR 4 * (s * s)) * s ∧
    ofNatR 2 ≤ ofNatR 3 - ofNatR 4 * (s * s) := by
  constructor
  · rw [sub_mul']; congr 1; ac_rfl
  · have hsq : s * s ≤ RealLogField.ofQ (Q.frac 1 4) := by
      have h := mul_le_mul_nonneg' hs0 hs0 hs_half hs_half
      rw [← RealLogField.ofQ_mul] at h
      have h14 : RealLogField.ofQ (R := R) (Q.frac 1 2 * Q.frac 1 2) = RealLogField.ofQ (Q.frac 1 4) := by
        apply ofQ_eq_of_cross; decide
      rwa [h14] at h
    have h4sq : ofNatR 4 * (s * s) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left' (ofNatR_nonneg 4) hsq
      have h414 : ofNatR (R := R) 4 * RealLogField.ofQ (Q.frac 1 4) = 1 := by
        show RealLogField.ofQ (Q.ofNat 4) * RealLogField.ofQ (Q.frac 1 4) = _
        rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
      rwa [h414] at h
    have hsub := sub_le_sub' (RealLogField.le_refl (ofNatR (R := R) 3)) h4sq
    have h3m1 : ofNatR (R := R) 3 - 1 = ofNatR 2 := by
      rw [← ofNatR_one, ← ofNatR_sub (by decide : 1 ≤ 3)]
    rwa [h3m1] at hsub

/-- **Lemma 7.1 — Exact `SU(3) → PU(3)` Projection Lemma (Optimal Constant `2/5`):**
    From `|e^{3iφ} - 1| = 2 (3 - 4 sin^2 u) |sin u| ≤ 3 ε` (`det U = 1` telescoping),
    `|e^{iφ} - ζ_3^r| = 2 |sin u|` (`|sin u| ≤ 1/2`), and triangle inequality
    `||U - ζ_3^r I_3||_op ≤ ε + |e^{iφ} - ζ_3^r|`, we prove unconditionally:
      `(2/5) * ||U - ζ_3^r I_3||_op ≤ d_{PU(3),op}(U, I_3)`. -/
theorem su3_to_pu3_two_fifths {s d3 d1 eps dist_r : R}
    (hs0 : 0 ≤ s) (hs_half : s ≤ RealLogField.ofQ (Q.frac 1 2))
    (h_cheb : d3 = ofNatR 2 * ((ofNatR 3 - ofNatR 4 * (s * s)) * s))
    (h_d1 : d1 = ofNatR 2 * s)
    (h_det : d3 ≤ ofNatR 3 * eps)
    (h_tri : dist_r ≤ eps + d1) :
    RealLogField.ofQ (Q.frac 2 5) * dist_r ≤ eps := by
  have hge2 := (chebyshev_triple_angle_ge_two hs0 hs_half).2
  -- `2 * d1 = 4 * s ≤ 2 * (3 - 4 s^2) * s = d3 ≤ 3 * eps`:
  have hd1_le : ofNatR 2 * d1 ≤ ofNatR 3 * eps := by
    have h1 : ofNatR 2 * s ≤ (ofNatR 3 - ofNatR 4 * (s * s)) * s :=
      mul_le_mul_of_nonneg_right' hs0 hge2
    have h2 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) h1
    rw [← h_d1, ← h_cheb] at h2
    exact RealLogField.le_trans h2 h_det
  -- `2 * dist_r ≤ 2 * eps + 2 * d1 ≤ 5 * eps`:
  have h5 : ofNatR 2 * dist_r ≤ ofNatR 5 * eps := by
    have h1 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) h_tri
    rw [RealLogField.left_distrib] at h1
    have h2 := RealLogField.add_le_add_left hd1_le (ofNatR 2 * eps)
    rw [← right_distrib', ← ofNatR_add] at h2
    exact RealLogField.le_trans h1 h2
  -- Multiply by `1/5`:
  have h15 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 1 5)) h5
  have hlhs : RealLogField.ofQ (R := R) (Q.frac 1 5) * (ofNatR 2 * dist_r) =
      RealLogField.ofQ (Q.frac 2 5) * dist_r := by
    rw [← RealLogField.mul_assoc]
    congr 1
    show RealLogField.ofQ (Q.frac 1 5) * RealLogField.ofQ (Q.ofNat 2) = _
    rw [← RealLogField.ofQ_mul]; apply ofQ_eq_of_cross; decide
  have hrhs : RealLogField.ofQ (R := R) (Q.frac 1 5) * (ofNatR 5 * eps) = eps := by
    rw [← RealLogField.mul_assoc]
    have h1 : RealLogField.ofQ (R := R) (Q.frac 1 5) * ofNatR 5 = 1 := by
      show RealLogField.ofQ (Q.frac 1 5) * RealLogField.ofQ (Q.ofNat 5) = _
      rw [← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]; apply ofQ_eq_of_cross; decide
    rw [h1, RealLogField.one_mul]
  rwa [hlhs, hrhs] at h15

-- ============================================================================
-- PART 5: EXACT QUATERNION & MATRIX ALGEBRAIC IDENTITIES
-- ============================================================================

/-- Exact `Z[√2]` arithmetic: `(a, b)` represents `a + b √2`, field norm `a^2 - 2 b^2`. -/
abbrev ZSqrt2 := Int × Int
def z2Add (x y : ZSqrt2) : ZSqrt2 := (x.1 + y.1, x.2 + y.2)
def z2Mul (x y : ZSqrt2) : ZSqrt2 := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def z2Norm (x : ZSqrt2) : Int := x.1 * x.1 - 2 * x.2 * x.2

/-- Exact octahedral `T`-gate quaternion norm identity (`paper.tex` Eq. (6.2)):
    `2 α_T = (2 + √2) + √2 k` has `4 Nrd(α_T) = (2 + √2)^2 + (√2)^2 = 4(2 + √2)`
    and field norm `N_{Q(√2)/Q}(2 + √2) = 2` (NOT `4`!). -/
theorem alpha_T_norm_exact :
    let xT : ZSqrt2 := (2, 1)    -- 2 + √2
    let zT : ZSqrt2 := (0, 1)    -- √2
    z2Add (z2Mul xT xT) (z2Mul zT zT) = (8, 4) ∧
    z2Mul (4, 0) xT = (8, 4) ∧
    z2Norm xT = 2 ∧
    z2Norm (8, 4) = 32 := by decide

/-- Exact universal quaternion trace identity (`paper.tex` Eq. (7.1)) & Euler's 4-square
    norm multiplicativity `Nrd(α β̄) = Nrd(α) * Nrd(β)` over `Int` (and `[RealLogField R]`). -/
theorem quat_nrd_mul_int (a1 b1 c1 d1 a2 b2 c2 d2 : Int) :
    let p0 := a1 * a2 + b1 * b2 + c1 * c2 + d1 * d2
    let p1 := -a1 * b2 + b1 * a2 - c1 * d2 + d1 * c2
    let p2 := -a1 * c2 + b1 * d2 + c1 * a2 - d1 * b2
    let p3 := -a1 * d2 - b1 * c2 + c1 * b2 + d1 * a2
    p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3 =
    (a1 * a1 + b1 * b1 + c1 * c1 + d1 * d1) * (a2 * a2 + b2 * b2 + c2 * c2 + d2 * d2) := by
  grind

/-- Universal quaternion trace decomposition `4 Nrd(α) = X^2 + K_pure` (`K_pure = Y^2 + U0^2 + V0^2`). -/
theorem quat_trace_decomp_R {X Y U0 V0 : R} :
    let A := X * X + Y * Y + U0 * U0 + V0 * V0
    let K := Y * Y + U0 * U0 + V0 * V0
    A = X * X + K ∧ 0 ≤ K := by
  intro A K
  constructor
  · show X * X + Y * Y + U0 * U0 + V0 * V0 = X * X + (Y * Y + U0 * U0 + V0 * V0); ac_rfl
  · have h1 := add_le_add' (sq_nonneg' Y) (sq_nonneg' U0); rw [RealLogField.zero_add] at h1
    have h2 := add_le_add' h1 (sq_nonneg' V0); rwa [RealLogField.zero_add] at h2

/-- **General Unitary Trace-to-Operator Inequality (Covers `m`-Qubit, `PU(3)`, and Cubic `m`-Qutrit!):**
    For any unitary `V ∈ U(N)` with `F2 = ||V - I||_F^2 = 2(N - ReTrV)`, `F2 ≤ N * op^2`,
    `ReTrV ≤ N`, and scaling `S > 0`:
      `K := 4 * S * (N^2 - ReTrV^2) = 2 * S * F2 * (N + ReTrV) ≤ 4 * S * N * F2 ≤ (4 * S * N^2) * op^2`!
    Hence `K / A ≤ op^2` (and `N * (K / A) ≤ F2`) for `A = 4 * S * N^2`! -/
theorem unitary_trace_to_op_ineq {S N ReTrV F2 op : R}
    (hS : 0 < S) (hN : 0 < N)
    (hF2 : F2 = ofNatR 2 * (N - ReTrV))
    (hRe_le : ReTrV ≤ N)
    (hF2_op : F2 ≤ N * (op * op)) :
    let A := ofNatR 4 * S * (N * N)
    let K := A - (ofNatR 4 * S) * (ReTrV * ReTrV)
    K = ofNatR 2 * S * F2 * (N + ReTrV) ∧
    K ≤ ofNatR 4 * S * N * F2 ∧
    K ≤ A * (op * op) ∧
    K / A ≤ op * op := by
  intro A K
  have hF2_nn : 0 ≤ F2 := by
    rw [hF2]; exact RealLogField.mul_nonneg (ofNatR_nonneg 2) (sub_nonneg_of_le hRe_le)
  have hN_add : N + ReTrV ≤ ofNatR 2 * N := by
    have h2 : ofNatR (R := R) 2 * N = N + N := by
      have h21 : ofNatR (R := R) 2 = 1 + 1 := by have h := ofNatR_add (R := R) 1 1; rwa [ofNatR_one] at h
      rw [h21, right_distrib', RealLogField.one_mul]
    rw [h2]; exact RealLogField.add_le_add_left hRe_le N
  have hdiff_sq : N * N - ReTrV * ReTrV = (N - ReTrV) * (N + ReTrV) := by
    rw [sub_mul', RealLogField.left_distrib, RealLogField.left_distrib, RealLogField.mul_comm ReTrV N,
        RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add']
    have e : N * N + N * ReTrV + (-(N * ReTrV) + -(ReTrV * ReTrV)) =
        (N * N + -(ReTrV * ReTrV)) + (N * ReTrV + -(N * ReTrV)) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  have hK_eq : K = ofNatR 2 * S * F2 * (N + ReTrV) := by
    show ofNatR 4 * S * (N * N) - ofNatR 4 * S * (ReTrV * ReTrV) = _
    rw [← mul_sub', hdiff_sq, hF2]
    have h4 : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := by rw [← ofNatR_mul]
    rw [h4]; ac_rfl
  have hK_F2 : K ≤ ofNatR 4 * S * N * F2 := by
    rw [hK_eq]
    have h2SF2_nn : 0 ≤ ofNatR 2 * S * F2 :=
      RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofNatR_nonneg 2) (le_of_lt' hS)) hF2_nn
    have hle := mul_le_mul_of_nonneg_left' h2SF2_nn hN_add
    have hrhs : ofNatR 2 * S * F2 * (ofNatR 2 * N) = ofNatR 4 * S * N * F2 := by
      have h4 : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := by rw [← ofNatR_mul]
      rw [h4]; ac_rfl
    rwa [hrhs] at hle
  have hK_op : K ≤ A * (op * op) := by
    apply RealLogField.le_trans hK_F2
    have h4SN_nn : 0 ≤ ofNatR 4 * S * N :=
      RealLogField.mul_nonneg (RealLogField.mul_nonneg (ofNatR_nonneg 4) (le_of_lt' hS)) (le_of_lt' hN)
    have hle := mul_le_mul_of_nonneg_left' h4SN_nn hF2_op
    have hrhs : ofNatR 4 * S * N * (N * (op * op)) = A * (op * op) := by
      show ofNatR 4 * S * N * (N * (op * op)) = ofNatR 4 * S * (N * N) * (op * op); ac_rfl
    rwa [hrhs] at hle
  have hA_pos : 0 < A :=
    RealLogField.mul_pos (RealLogField.mul_pos (ofNatR_pos (by decide)) hS) (RealLogField.mul_pos hN hN)
  have hK_op' : K ≤ (op * op) * A := by rwa [RealLogField.mul_comm] at hK_op
  exact ⟨hK_eq, hK_F2, hK_op, div_le_of_le_mul' hA_pos hK_op'⟩

/-- **Theorem 3B Specialty — `m`-Qubit Clifford+T+CNOT Trace Inequality (`A = 2^{s+2m+1}`):** -/
theorem mqubit_trace_op_ineq (m s : Nat) {ReTrV F2 op : R}
    (hF2 : F2 = ofNatR 2 * (ofNatR (2 ^ m) - ReTrV))
    (hRe_le : ReTrV ≤ ofNatR (2 ^ m))
    (hF2_op : F2 ≤ ofNatR (2 ^ m) * (op * op)) :
    let A : R := ofNatR (2 ^ (s + 2 * m + 1))
    let X : R := RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * ReTrV
    let K : R := A - X * X
    K ≤ A * (op * op) ∧ K / A ≤ op * op := by
  intro A X K
  -- Set `S = 2^{s+1} / 4` so `4 * S = 2^{s+1}` and `4 * S * (2^m)^2 = 2^{s+2m+1} = A`!
  let S : R := ofNatR (2 ^ (s + 1)) / ofNatR 4
  have h2s1_pos : (0 : R) < ofNatR (2 ^ (s + 1)) := ofNatR_pos (Nat.pow_pos (by decide))
  have hS_pos : 0 < S := div_pos' h2s1_pos (ofNatR_pos (by decide))
  have h4S : ofNatR 4 * S = ofNatR (2 ^ (s + 1)) := by
    show ofNatR 4 * (ofNatR (2 ^ (s + 1)) / ofNatR 4) = _
    rw [RealLogField.mul_comm, div_mul_cancel' (ne_of_gt (ofNatR_pos (by decide : 4 > 0)))]
  have hA_eq : A = ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m)) := by
    rw [h4S, ← ofNatR_mul, ← ofNatR_mul]
    show ofNatR (2 ^ (s + 2 * m + 1)) = ofNatR (2 ^ (s + 1) * (2 ^ m * 2 ^ m))
    congr 1
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hX2_eq : X * X = ofNatR 4 * S * (ReTrV * ReTrV) := by
    show (RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * ReTrV) * (RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * ReTrV) = _
    have e : (RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * ReTrV) * (RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * ReTrV) =
        (RealLogField.sqrt (ofNatR (2 ^ (s + 1))) * RealLogField.sqrt (ofNatR (2 ^ (s + 1)))) * (ReTrV * ReTrV) := by ac_rfl
    rw [e, RealLogField.sqrt_sq (le_of_lt' h2s1_pos), h4S]
  have hmain := unitary_trace_to_op_ineq hS_pos (ofNatR_pos (Nat.pow_pos (by decide : 2 > 0))) hF2 hRe_le hF2_op
  have hK_eq : K = ofNatR 4 * S * (ofNatR (2 ^ m) * ofNatR (2 ^ m)) - ofNatR 4 * S * (ReTrV * ReTrV) := by
    show A - X * X = _; rw [hA_eq, hX2_eq]
  rw [hK_eq, hA_eq]
  exact ⟨hmain.2.2.1, hmain.2.2.2⟩

/-- **Theorem 4(3) Specialty — Evra-Parzanchevski `PU(3)` Trace Inequality (`A = 36 * p^n`):** -/
theorem pu3_trace_op_ineq {p n : Nat} (hp : p > 0) {ReTrV F2 op : R}
    (hF2 : F2 = ofNatR 2 * (ofNatR 3 - ReTrV))
    (hRe_le : ReTrV ≤ ofNatR 3)
    (hF2_op : F2 ≤ ofNatR 3 * (op * op)) :
    let A : R := ofNatR (36 * p ^ n)
    let X : R := ofNatR 2 * RealLogField.sqrt (ofNatR (p ^ n)) * ReTrV
    let K : R := A - X * X
    K ≤ A * (op * op) ∧ K / A ≤ op * op := by
  intro A X K
  have hpn_pos : (0 : R) < ofNatR (p ^ n) := ofNatR_pos (Nat.pow_pos hp)
  have hA_eq : A = ofNatR 4 * ofNatR (p ^ n) * (ofNatR 3 * ofNatR 3) := by
    rw [← ofNatR_mul, ← ofNatR_mul, ← ofNatR_mul]
    congr 1; grind
  have hX2_eq : X * X = ofNatR 4 * ofNatR (p ^ n) * (ReTrV * ReTrV) := by
    show (ofNatR 2 * RealLogField.sqrt (ofNatR (p ^ n)) * ReTrV) *
         (ofNatR 2 * RealLogField.sqrt (ofNatR (p ^ n)) * ReTrV) = _
    have e : (ofNatR 2 * RealLogField.sqrt (ofNatR (p ^ n)) * ReTrV) *
             (ofNatR 2 * RealLogField.sqrt (ofNatR (p ^ n)) * ReTrV) =
             (ofNatR 2 * ofNatR 2) * (RealLogField.sqrt (ofNatR (p ^ n)) * RealLogField.sqrt (ofNatR (p ^ n))) *
             (ReTrV * ReTrV) := by ac_rfl
    rw [e, ← ofNatR_mul, RealLogField.sqrt_sq (le_of_lt' hpn_pos)]
  have hmain := unitary_trace_to_op_ineq hpn_pos (ofNatR_pos (by decide : 3 > 0)) hF2 hRe_le hF2_op
  have hK_eq : K = ofNatR 4 * ofNatR (p ^ n) * (ofNatR 3 * ofNatR 3) - ofNatR 4 * ofNatR (p ^ n) * (ReTrV * ReTrV) := by
    show A - X * X = _; rw [hA_eq, hX2_eq]
  rw [hK_eq, hA_eq]
  exact ⟨hmain.2.2.1, hmain.2.2.2⟩

/-- **Theorem 4(4) Specialty — Cubic `m`-Qutrit Trace Inequality (`A = 4 * 3^{2(k+m)}`):** -/
theorem cubic_qutrit_trace_op_ineq (k m : Nat) {ReTrV F2 op : R}
    (hF2 : F2 = ofNatR 2 * (ofNatR (3 ^ m) - ReTrV))
    (hRe_le : ReTrV ≤ ofNatR (3 ^ m))
    (hF2_op : F2 ≤ ofNatR (3 ^ m) * (op * op)) :
    let A : R := ofNatR (4 * 3 ^ (2 * (k + m)))
    let X : R := ofNatR 2 * ofNatR (3 ^ k) * ReTrV
    let K : R := A - X * X
    K ≤ A * (op * op) ∧ K / A ≤ op * op := by
  intro A X K
  have h3_2k_pos : (0 : R) < ofNatR (3 ^ (2 * k)) := ofNatR_pos (Nat.pow_pos (by decide))
  have hA_eq : A = ofNatR 4 * ofNatR (3 ^ (2 * k)) * (ofNatR (3 ^ m) * ofNatR (3 ^ m)) := by
    rw [← ofNatR_mul, ← ofNatR_mul, ← ofNatR_mul]
    show ofNatR (4 * 3 ^ (2 * (k + m))) = ofNatR (4 * 3 ^ (2 * k) * (3 ^ m * 3 ^ m))
    congr 1
    rw [← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  have hX2_eq : X * X = ofNatR 4 * ofNatR (3 ^ (2 * k)) * (ReTrV * ReTrV) := by
    show (ofNatR 2 * ofNatR (3 ^ k) * ReTrV) * (ofNatR 2 * ofNatR (3 ^ k) * ReTrV) = _
    have e : (ofNatR 2 * ofNatR (3 ^ k) * ReTrV) * (ofNatR 2 * ofNatR (3 ^ k) * ReTrV) =
        (ofNatR 2 * ofNatR 2) * (ofNatR (3 ^ k) * ofNatR (3 ^ k)) * (ReTrV * ReTrV) := by ac_rfl
    rw [e, ← ofNatR_mul, ← ofNatR_mul, ← Nat.pow_add]
    have h2k : k + k = 2 * k := by omega
    rw [h2k]
  have hmain := unitary_trace_to_op_ineq h3_2k_pos (ofNatR_pos (Nat.pow_pos (by decide : 3 > 0))) hF2 hRe_le hF2_op
  have hK_eq : K = ofNatR 4 * ofNatR (3 ^ (2 * k)) * (ofNatR (3 ^ m) * ofNatR (3 ^ m)) -
      ofNatR 4 * ofNatR (3 ^ (2 * k)) * (ReTrV * ReTrV) := by
    show A - X * X = _; rw [hA_eq, hX2_eq]
  rw [hK_eq, hA_eq]
  exact ⟨hmain.2.2.1, hmain.2.2.2⟩

end UnitarityAndMetrics

-- ============================================================================
-- PART 6: EXACT ALGEBRAIC GALOIS-UNITARITY VERIFICATION IN `Z[ζ_8]` & `Z[ζ_9]`
-- ============================================================================

-- Exact `Z[ζ_8]` arithmetic (`ζ_8^4 = -1`, basis `1, ζ_8, ζ_8^2, ζ_8^3`):
abbrev Z8 := Int × Int × Int × Int
def z8Add (a b : Z8) : Z8 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def z8Mul (a b : Z8) : Z8 :=
  ( a.1 * b.1 - a.2.1 * b.2.2.2 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.1,
    a.1 * b.2.1 + a.2.1 * b.1 - a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
    a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1 - a.2.2.2 * b.2.2.2,
    a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1 )
def z8Conj (a : Z8) : Z8 := (a.1, -a.2.2.2, -a.2.2.1, -a.2.1)
def z8Sig (a : Z8) : Z8 := (a.1, a.2.2.2, -a.2.2.1, a.2.1) -- `ζ_8 ↦ ζ_8^3`

/-- Exact Galois unitarity of Clifford+T generators in `Z[ζ_8]` under `σ : ζ_8 ↦ ζ_8^3` (`by decide`):
    `σ` commutes with conjugation, `σ(√2) = -√2`, `σ(H)^* σ(H) = 2 I_2`, `σ(S)^* σ(S) = I_2`,
    `σ(T)^* σ(T) = I_2`! -/
theorem cliffordT_z8_galois_unitarity_cert :
    let z0 : Z8 := (0, 0, 0, 0)
    let z1 : Z8 := (1, 0, 0, 0)
    let zm1 : Z8 := (-1, 0, 0, 0)
    let zw : Z8 := (0, 1, 0, 0)
    let zi : Z8 := (0, 0, 1, 0)
    let s2 : Z8 := (0, 1, 0, -1) -- ζ_8 - ζ_8^3 = √2
    z8Mul s2 s2 = (2, 0, 0, 0) ∧
    z8Sig s2 = (0, -1, 0, 1) ∧
    z8Mul (z8Conj (z8Sig zw)) (z8Sig zw) = z1 ∧
    z8Mul (z8Conj (z8Sig zi)) (z8Sig zi) = z1 ∧
    -- `H_scaled = [[1, 1], [1, -1]]`: `σ(H)^* σ(H) = [[2, 0], [0, 2]]`
    z8Add (z8Mul (z8Conj (z8Sig z1)) (z8Sig z1)) (z8Mul (z8Conj (z8Sig z1)) (z8Sig z1)) = (2, 0, 0, 0) ∧
    z8Add (z8Mul (z8Conj (z8Sig z1)) (z8Sig z1)) (z8Mul (z8Conj (z8Sig z1)) (z8Sig zm1)) = z0 ∧
    z8Add (z8Mul (z8Conj (z8Sig z1)) (z8Sig z1)) (z8Mul (z8Conj (z8Sig zm1)) (z8Sig zm1)) = (2, 0, 0, 0) := by
  decide

-- Exact `Z[ζ_9]` arithmetic (`ζ_9^6 = -ζ_9^3 - 1`, basis `1, z, z^2, z^3, z^4, z^5`):
abbrev Z9 := List Int
def z9Add (a b : Z9) : Z9 := (List.range 6).map (fun i => a.getD i 0 + b.getD i 0)
def z9Mul (a b : Z9) : Z9 :=
  let raw := (List.range 11).map fun k =>
    (List.range 6).foldl (fun acc i =>
      if i ≤ k && k - i < 6 then acc + a.getD i 0 * b.getD (k - i) 0 else acc) 0
  -- Reduce `z^6 = -z^3 - 1`, `z^7 = -z^4 - z`, `z^8 = -z^5 - z^2`, `z^9 = 1`, `z^10 = z`:
  [ raw.getD 0 0 - raw.getD 6 0 + raw.getD 9 0,
    raw.getD 1 0 - raw.getD 7 0 + raw.getD 10 0,
    raw.getD 2 0 - raw.getD 8 0,
    raw.getD 3 0 - raw.getD 6 0,
    raw.getD 4 0 - raw.getD 7 0,
    raw.getD 5 0 - raw.getD 8 0 ]
def z9Conj (a : Z9) : Z9 :=
  let a0 := a.getD 0 0; let a1 := a.getD 1 0; let a2 := a.getD 2 0
  let a3 := a.getD 3 0; let a4 := a.getD 4 0; let a5 := a.getD 5 0
  [a0 - a3, -a2, -a1, -a3, a5 - a2, a4 - a1]
def z9Pow (z : Z9) : Nat → Z9
  | 0 => [1, 0, 0, 0, 0, 0]
  | n + 1 => z9Mul (z9Pow z n) z
def z9Aut (a : Z9) (e : Nat) : Z9 :=
  let ze := z9Pow [0, 1, 0, 0, 0, 0] e
  (List.range 6).foldl (fun acc i =>
    let ci := a.getD i 0
    let p := z9Pow ze i
    z9Add acc (p.map (fun x => ci * x))) [0, 0, 0, 0, 0, 0]

/-- Exact Galois unitarity of cubic qutrit Clifford+T generators in `Z[ζ_9]` at ALL THREE
    real embeddings `σ_a` (`a ∈ {1, 2, 4}`) of `K = Q(2 cos(2π/9))`, plus minimal polynomial
    `α^3 - 3α + 1 = 0` (`by decide`)! -/
theorem qutrit_z9_galois_unitarity_cert :
    let z1 : Z9 := [1, 0, 0, 0, 0, 0]
    let z9 : Z9 := [0, 1, 0, 0, 0, 0]
    let w3 : Z9 := [0, 0, 0, 1, 0, 0]
    let w3_2 : Z9 := [-1, 0, 0, -1, 0, 0]
    let alpha : Z9 := z9Add z9 (z9Conj z9)       -- α = ζ_9 + ζ_9^{-1} = 2 cos(2π/9)
    let sm3 : Z9 := [1, 0, 0, 2, 0, 0]           -- ω - ω^2 = 1 + 2 ω = √(-3)
    -- `α^3 - 3α + 1 = 0` in `Z[ζ_9]`:
    z9Add (z9Add (z9Pow alpha 3) (alpha.map (fun x => -3 * x))) z1 = [0, 0, 0, 0, 0, 0] ∧
    -- `√(-3) * conj(√(-3)) = 3`:
    z9Mul sm3 (z9Conj sm3) = [3, 0, 0, 0, 0, 0] ∧
    -- All 3 Galois conjugates `σ_a` (`a ∈ {1, 2, 4}`) preserve unitarity of `H̃_3`, `S_3`, `T_3`:
    ([1, 2, 4].all fun ea =>
      let sa_w := z9Aut w3 ea
      let sa_w2 := z9Aut w3_2 ea
      let sa_z9 := z9Aut z9 ea
      let sa_sm3 := z9Aut sm3 ea
      decide (z9Mul sa_sm3 (z9Conj sa_sm3) = [3, 0, 0, 0, 0, 0]) &&
      decide (z9Mul sa_w (z9Conj sa_w) = z1) &&
      decide (z9Mul sa_z9 (z9Conj sa_z9) = z1) &&
      -- Off-diagonal orthogonality of `σ_a(H̃_3)`: `1 + ω^a + ω^{2a} = 0`!
      decide (z9Add z1 (z9Add sa_w sa_w2) = [0, 0, 0, 0, 0, 0])) = true := by
  decide

end QuantumGateATG
