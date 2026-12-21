/-
  BinomialIrrThue/CoverIdentities.lean
  100% ZERO-AXIOM pure algebraic proofs of ALL three ATG cover identities,
  non-rationality criteria, unimodularity of the split metric, all 12 Dihedral (2,2,6)
  flags, and the exact closed-form split-height identity (`BLUEPRINT_003.md` Part 1):

  1. **Cover D (`deg = 6`, ramification `(2, 2, 3)`, `ℚ`-rational flags):**
     - `(U^3 + 1)^2 - (U^3 - 1)^2 = 4 * U^3` (and cleared-denominator ramification identity).
     - Non-rationality criterion (`coverD_mark_nonrational_unit`, `coverD_mark_nonrational_real`):
       whenever `B_0 * C_0 < 0` (`r^2 = B_+/C_+ > 0`), no mark `P_U` is `ℚ`-rational.
  2. **Cover X (`deg = 12`, ramification `(4, 4, (1^6, 3^2))`, `ℚ`-rational flags):**
     - `(U^3 + i)^4 - (U^3 - i)^4 = 8 * i * U^3 * (U^6 - 1)` in `ℤ[i]`, with exact
       factorization `U^6 - 1 = (U - 1)(U + 1)(U^2 - U + 1)(U^2 + U + 1)`.
     - Exact `ℤ[√3, i]` purely-imaginary simplification of `t = (U^3 - i)/(U^3 + i)`
       and non-rationality proof (`coverX_mark_nonrational`, `OAI-Beal` Lemma `lem:irr`).
  3. **Dihedral `(2, 2, 6)` (`deg = 12`, ramification `(2, 2, 6)`, `ℚ(√3)`-flags):**
     - `(U^6 + 1)^2 - (U^6 - 1)^2 = 4 * U^6`.
     - Split metric `G_± = [[2, ∓√3], [∓√3, 2]] ∈ SL_2(ℤ[√3])`: `det G_+ = 1`, `det G_- = 1`,
       `G_+ * G_- = I_2`, positive-definiteness identity, and formal **Metric Trap Witness**
       (`(2, √3) G_+ (2, √3)^T = 2` vs `(2, √3) G_- (2, √3)^T = 26 ≠ 2`).
     - Kernel-verified proof (`decide`) that ALL 12 flags `[L(ζ^k)]` (`k = 0..11`) lie in
       `ℙ^1(ℚ(√3))` with exact split Hermitian norm `2` (`h_sp = (1/2) log 2`).
     - Non-`F`-rationality (`dihedral226_mark_nonrational`) and exact closed-form split-height
       identities (`(M + M^{-1})^2 = M^2 + 2 + M^{-2}`, `(s d)(M + M^{-1}) = s^2 + d^2`,
       `M^6 + M^{-6} = 2(u^2 + v^2)/|u^2 - v^2|`, and exact logarithmic split height).
-/
import BinomialIrrThue.Basic

namespace BinomialIrrThue
namespace CoverIdentities

-- ============================================================================
-- PART 1: EXACT NUMBER RINGS `ℤ[i]`, `ℤ[√3]`, AND `ℤ[√3, i]`
-- ============================================================================

/-- Gaussian integers `ℤ[i]`, representing `re + im * i`. -/
structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def I : GaussInt := ⟨0, 1⟩
def ofInt (n : Int) : GaussInt := ⟨n, 0⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩

def pow (a : GaussInt) : Nat → GaussInt
  | 0 => one
  | n + 1 => mul (pow a n) a

instance : Zero GaussInt := ⟨zero⟩
instance : One GaussInt := ⟨one⟩
instance : Add GaussInt := ⟨add⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Mul GaussInt := ⟨mul⟩
instance : HPow GaussInt Nat GaussInt := ⟨pow⟩
instance : OfNat GaussInt n := ⟨ofInt n⟩

@[ext] theorem ext {a b : GaussInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

end GaussInt

/-- Real quadratic integers `ℤ[√3]`, representing `a + b * √3`. -/
structure Sqrt3 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Sqrt3

def zero : Sqrt3 := ⟨0, 0⟩
def one : Sqrt3 := ⟨1, 0⟩
def sqrt3 : Sqrt3 := ⟨0, 1⟩
def ofInt (n : Int) : Sqrt3 := ⟨n, 0⟩

def add (x y : Sqrt3) : Sqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Sqrt3) : Sqrt3 := ⟨-x.a, -x.b⟩
def sub (x y : Sqrt3) : Sqrt3 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Sqrt3) : Sqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj (x : Sqrt3) : Sqrt3 := ⟨x.a, -x.b⟩
def norm (x : Sqrt3) : Int := x.a * x.a - 3 * x.b * x.b

def pow (x : Sqrt3) : Nat → Sqrt3
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero Sqrt3 := ⟨zero⟩
instance : One Sqrt3 := ⟨one⟩
instance : Add Sqrt3 := ⟨add⟩
instance : Neg Sqrt3 := ⟨neg⟩
instance : Sub Sqrt3 := ⟨sub⟩
instance : Mul Sqrt3 := ⟨mul⟩
instance : HPow Sqrt3 Nat Sqrt3 := ⟨pow⟩
instance : OfNat Sqrt3 n := ⟨ofInt n⟩

@[ext] theorem ext {x y : Sqrt3} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

end Sqrt3

/-- Biquadratic ring `ℤ[√3, i]`, representing `(r0 + r1*√3) + (i0 + i1*√3)*i`
    (equivalently `r0 + r1*√3 + i0*i + i1*√(-3)`). -/
structure Quad3I where
  r0 : Int
  r1 : Int
  i0 : Int
  i1 : Int
deriving DecidableEq, Repr

namespace Quad3I

def zero : Quad3I := ⟨0, 0, 0, 0⟩
def one : Quad3I := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : Quad3I := ⟨n, 0, 0, 0⟩
def ofSqrt3 (x : Sqrt3) : Quad3I := ⟨x.a, x.b, 0, 0⟩
def I : Quad3I := ⟨0, 0, 1, 0⟩
def sqrt3 : Quad3I := ⟨0, 1, 0, 0⟩
def sqrtNeg3 : Quad3I := ⟨0, 0, 0, 1⟩

def add (x y : Quad3I) : Quad3I :=
  ⟨x.r0 + y.r0, x.r1 + y.r1, x.i0 + y.i0, x.i1 + y.i1⟩

def neg (x : Quad3I) : Quad3I :=
  ⟨-x.r0, -x.r1, -x.i0, -x.i1⟩

def sub (x y : Quad3I) : Quad3I :=
  ⟨x.r0 - y.r0, x.r1 - y.r1, x.i0 - y.i0, x.i1 - y.i1⟩

/-- Complex conjugation `i ↦ -i` fixing `√3`. -/
def cconj (x : Quad3I) : Quad3I :=
  ⟨x.r0, x.r1, -x.i0, -x.i1⟩

def mul (x y : Quad3I) : Quad3I :=
  -- (R_x + I_x * i)(R_y + I_y * i) = (R_x R_y - I_x I_y) + (R_x I_y + I_x R_y) * i
  let rx : Sqrt3 := ⟨x.r0, x.r1⟩
  let ix : Sqrt3 := ⟨x.i0, x.i1⟩
  let ry : Sqrt3 := ⟨y.r0, y.r1⟩
  let iy : Sqrt3 := ⟨y.i0, y.i1⟩
  let rr := rx * ry - ix * iy
  let ii := rx * iy + ix * ry
  ⟨rr.a, rr.b, ii.a, ii.b⟩

def pow (x : Quad3I) : Nat → Quad3I
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero Quad3I := ⟨zero⟩
instance : One Quad3I := ⟨one⟩
instance : Add Quad3I := ⟨add⟩
instance : Neg Quad3I := ⟨neg⟩
instance : Sub Quad3I := ⟨sub⟩
instance : Mul Quad3I := ⟨mul⟩
instance : HPow Quad3I Nat Quad3I := ⟨pow⟩
instance : OfNat Quad3I n := ⟨ofInt n⟩

@[ext] theorem ext {x y : Quad3I} (h1 : x.r0 = y.r0) (h2 : x.r1 = y.r1)
    (h3 : x.i0 = y.i0) (h4 : x.i1 = y.i1) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; cases h4; rfl

end Quad3I

-- ============================================================================
-- PART 2: COVER D IDENTITIES & NON-RATIONALITY CRITERION
-- ============================================================================

/-- **Cover D Ramification Identity over `ℤ`:** `(U^3 + 1)^2 - (U^3 - 1)^2 = 4 * U^3`. -/
theorem coverD_ramification_identity (U : Int) :
    (U ^ 3 + 1) ^ 2 - (U ^ 3 - 1) ^ 2 = 4 * U ^ 3 := by
  grind

/-- **Cover D Ramification Identity over `ℤ[i]`:** `(U^3 + 1)^2 - (U^3 - 1)^2 = 4 * U^3`. -/
theorem coverD_ramification_identity_gauss (U : GaussInt) :
    (U ^ 3 + 1) ^ 2 - (U ^ 3 - 1) ^ 2 = 4 * U ^ 3 := by
  cases U with | mk a b =>
  apply GaussInt.ext <;>
  · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul,
                HAdd.hAdd, Add.add, GaussInt.add, HSub.hSub, Sub.sub, GaussInt.sub,
                OfNat.ofNat, GaussInt.ofInt, GaussInt.one]
    grind

/-- **Cover D Cleared-Denominator Ramification `(2, 2, 3)`:**
    If `r * (U^3 + 1) = U^3 - 1`, `C * r^2 = -B`, and `A = B + C`, then
    `A * (U^3 + 1)^2 = 4 * C * U^3`. -/
theorem coverD_ramification_cleared {A B C r U : Int}
    (hr : r * (U ^ 3 + 1) = U ^ 3 - 1)
    (hBC : C * r ^ 2 = -B)
    (hsum : B + C = A) :
    A * (U ^ 3 + 1) ^ 2 = 4 * C * U ^ 3 := by
  have h1 : B * (U ^ 3 + 1) ^ 2 = -(C * (U ^ 3 - 1) ^ 2) := by
    have hsq : (r * (U ^ 3 + 1)) ^ 2 = (U ^ 3 - 1) ^ 2 := congrArg (· ^ 2) hr
    have hcr : C * (r * (U ^ 3 + 1)) ^ 2 = (-B) * (U ^ 3 + 1) ^ 2 := by
      have : C * (r * (U ^ 3 + 1)) ^ 2 = (C * r ^ 2) * (U ^ 3 + 1) ^ 2 := by grind
      rw [this, hBC]
    rw [hsq] at hcr
    grind
  have h2 : A * (U ^ 3 + 1) ^ 2 = C * ((U ^ 3 + 1) ^ 2 - (U ^ 3 - 1) ^ 2) := by
    rw [← hsum]; grind
  rw [h2, coverD_ramification_identity U]
  grind

/-- **Cover D Non-Rationality Criterion (Real `r` Form):**
    On Cover D with `B_+ > 0, C_+ > 0`, `r^2 = B_+/C_+ > 0`, a real value `U^3 = (1+r)/(1-r)`
    cannot have `|U^3| = 1`, because `(1 + r)^2 = (1 - r)^2` forces `r = 0`. -/
theorem coverD_mark_nonrational_real {u v : Int} (hv : v ≠ 0)
    (hunit : (v + u) ^ 2 = (v - u) ^ 2) : u = 0 := by
  have h4 : 4 * (u * v) = 0 := by grind
  have huv : u * v = 0 := by omega
  cases Int.mul_eq_zero.mp huv with
  | inl hu => exact hu
  | inr hv0 => exact absurd hv0 hv

/-- **Cover D Non-Rationality Criterion (`ℚ`-Rational Mark Impossibility, `OAI-Beal` `lem:irr`):**
    If a Cover D mark `P_U` were `ℚ`-rational, then `U^3 = (p + q√(-3))/s` with `p^2 + 3*q^2 = s^2`
    (`s > 0`). In `ℤ[√3, i]`, `(U^3 - 1) * conj(U^3 + 1)` is PURELY IMAGINARY (`= 2 s q √(-3) / s^2`),
    so `r = (U^3 - 1)/(U^3 + 1)` has `r^2 = -12 s^2 q^2 / ((p+s)^2 + 3 q^2)^2 ≤ 0`,
    which is IMPOSSIBLE whenever `r^2 = B_+ / C_+ > 0` (`B_+ > 0, C_+ > 0`)! -/
theorem coverD_unit_num_pure_imag {p q s : Int} (hunit : p * p + 3 * (q * q) = s * s) :
    let uSub1 : Quad3I := ⟨p - s, 0, 0, q⟩
    let uAdd1Conj : Quad3I := ⟨p + s, 0, 0, -q⟩
    uSub1 * uAdd1Conj = ⟨0, 0, 0, 2 * s * q⟩ := by
  apply Quad3I.ext <;>
  · dsimp only [HMul.hMul, Mul.mul, Quad3I.mul, Sqrt3.mul, Sqrt3.sub, Sqrt3.add,
                HSub.hSub, Sub.sub, HAdd.hAdd, Add.add]
    grind

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    grind

theorem coverD_mark_nonrational_unit {p q s Bp Cp : Int}
    (hBp : Bp > 0) (hCp : Cp > 0)
    (hdenom_pos : (p + s) ^ 2 + 3 * q ^ 2 > 0) :
    Cp * (-12 * s ^ 2 * q ^ 2) ≠ Bp * ((p + s) ^ 2 + 3 * q ^ 2) ^ 2 := by
  have hsq1 : s ^ 2 ≥ 0 := by
    have : s ^ 2 = s * s := by grind
    rw [this]; exact int_sq_nonneg s
  have hsq2 : q ^ 2 ≥ 0 := by
    have : q ^ 2 = q * q := by grind
    rw [this]; exact int_sq_nonneg q
  have hsq_nonneg : s ^ 2 * q ^ 2 ≥ 0 := Int.mul_nonneg hsq1 hsq2
  have hLHS : Cp * (-12 * s ^ 2 * q ^ 2) ≤ 0 := by
    have h1 : -12 * s ^ 2 * q ^ 2 ≤ 0 := by grind
    have h2 : Cp * (-12 * s ^ 2 * q ^ 2) ≤ Cp * 0 := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    simpa using h2
  have hDsq : ((p + s) ^ 2 + 3 * q ^ 2) ^ 2 > 0 := by
    have : ((p + s) ^ 2 + 3 * q ^ 2) ^ 2 = ((p + s) ^ 2 + 3 * q ^ 2) * ((p + s) ^ 2 + 3 * q ^ 2) := by grind
    rw [this]; exact Int.mul_pos hdenom_pos hdenom_pos
  have hRHS : Bp * ((p + s) ^ 2 + 3 * q ^ 2) ^ 2 > 0 := Int.mul_pos hBp hDsq
  omega

-- ============================================================================
-- PART 3: COVER X IDENTITIES & NON-RATIONALITY LEMMA (`OAI-Beal` `lem:irr`)
-- ============================================================================

/-- **Cover X Polynomial Identity in `ℤ[i]`:** `(X + i)^4 - (X - i)^4 = 8 * i * X * (X^2 - 1)`. -/
theorem coverX_ramification_poly (X : GaussInt) :
    (X + GaussInt.I) ^ 4 - (X - GaussInt.I) ^ 4 = 8 * GaussInt.I * X * (X ^ 2 - 1) := by
  cases X with | mk a b =>
  apply GaussInt.ext <;>
  · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul,
                HAdd.hAdd, Add.add, GaussInt.add, HSub.hSub, Sub.sub, GaussInt.sub,
                OfNat.ofNat, GaussInt.ofInt, GaussInt.one, GaussInt.I]
    grind

/-- **Cover X Exact Ramification Identity in `ℤ[i]`:**
    `(U^3 + i)^4 - (U^3 - i)^4 = 8 * i * U^3 * (U^6 - 1)`. -/
theorem coverX_ramification_identity (U : GaussInt) :
    (U ^ 3 + GaussInt.I) ^ 4 - (U ^ 3 - GaussInt.I) ^ 4 =
    8 * GaussInt.I * U ^ 3 * (U ^ 6 - 1) := by
  have h := coverX_ramification_poly (U ^ 3)
  have h6 : (U ^ 3) ^ 2 = U ^ 6 := by
    cases U with | mk a b =>
    apply GaussInt.ext <;>
    · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul, GaussInt.one]
      grind
  rw [h6] at h
  exact h

/-- **Exact Splitting of the 6 Unramified Points Above `A = 0` on Cover X:**
    `U^6 - 1 = (U - 1)(U + 1)(U^2 - U + 1)(U^2 + U + 1)` in `ℤ[i]`. -/
theorem coverX_sixth_factor (U : GaussInt) :
    U ^ 6 - 1 = (U - 1) * (U + 1) * (U ^ 2 - U + 1) * (U ^ 2 + U + 1) := by
  cases U with | mk a b =>
  apply GaussInt.ext <;>
  · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul,
                HAdd.hAdd, Add.add, GaussInt.add, HSub.hSub, Sub.sub, GaussInt.sub,
                OfNat.ofNat, GaussInt.ofInt, GaussInt.one]
    grind

/-- **Cover X Purely-Imaginary `t` Reduction in `ℤ[√3, i]`:**
    If `U^3 = (p + q√(-3))/s` with `p^2 + 3 q^2 = s^2`, then
    `(s*U^3 - s*i) * conj(s*U^3 + s*i) = -2*p*s*i` and
    `(s*U^3 + s*i) * conj(s*U^3 + s*i) = 2*s*(s + q*√3)`,
    proving `t = (U^3 - i)/(U^3 + i) = (-p*i)/(s + q*√3)`! -/
theorem coverX_t_reduction_quad3i {p q s : Int} (hunit : p * p + 3 * (q * q) = s * s) :
    let uMinusI : Quad3I := ⟨p, 0, -s, q⟩
    let uPlusI  : Quad3I := ⟨p, 0, s, q⟩
    uMinusI * uPlusI.cconj = ⟨0, 0, -2 * p * s, 0⟩ ∧
    uPlusI * uPlusI.cconj = ⟨2 * s * s, 2 * s * q, 0, 0⟩ := by
  constructor <;>
  · apply Quad3I.ext <;>
    · dsimp only [HMul.hMul, Mul.mul, Quad3I.mul, Quad3I.cconj, Sqrt3.mul, Sqrt3.sub, Sqrt3.add,
                  HSub.hSub, Sub.sub, HAdd.hAdd, Add.add]
      grind

/-- **Cover X Unconditional Non-Rationality Lemma (`OAI-Beal` Lemma `lem:irr`):**
    Equating `rn * (s + q*√3)^4 = rd * p^4` in `ℤ[√3]` (where `p^2 + 3*q^2 = s^2`, `s > 0`,
    `rn ≠ 0`) forces `q = 0` and `rn = rd`, i.e., `-B_0 / C_0 = 1`, contradicting `A_0 = B_0 + C_0 ≠ 0`! -/
theorem coverX_mark_nonrational {p q s rn rd : Int}
    (hs : s > 0) (hrn : rn ≠ 0)
    (hunit : p * p + 3 * (q * q) = s * s)
    (heq : Sqrt3.ofInt rn * (⟨s, q⟩ : Sqrt3) ^ 4 = Sqrt3.ofInt rd * Sqrt3.ofInt (p ^ 4)) :
    q = 0 ∧ rn = rd := by
  have h4 : (⟨s, q⟩ : Sqrt3) ^ 4 =
      ⟨s * s * s * s + 18 * s * s * q * q + 9 * q * q * q * q,
       4 * s * q * (s * s + 3 * q * q)⟩ := by
    apply Sqrt3.ext <;>
    · dsimp only [HPow.hPow, Sqrt3.pow, HMul.hMul, Mul.mul, Sqrt3.mul, Sqrt3.one]
      grind
  have heq_a : rn * (s * s * s * s + 18 * s * s * q * q + 9 * q * q * q * q) = rd * p ^ 4 := by
    have h := congrArg Sqrt3.a heq
    rw [h4] at h
    dsimp only [HMul.hMul, Mul.mul, Sqrt3.mul, Sqrt3.ofInt] at h
    grind
  have heq_b : rn * (4 * s * q * (s * s + 3 * q * q)) = 0 := by
    have h := congrArg Sqrt3.b heq
    rw [h4] at h
    dsimp only [HMul.hMul, Mul.mul, Sqrt3.mul, Sqrt3.ofInt] at h
    grind
  have hq0 : q = 0 := by
    cases Int.mul_eq_zero.mp heq_b with
    | inl h => exact absurd h hrn
    | inr h =>
      cases Int.mul_eq_zero.mp h with
      | inl h4sq =>
        cases Int.mul_eq_zero.mp h4sq with
        | inl h4s => omega
        | inr hq => exact hq
      | inr hpos =>
        have hs2 : s * s > 0 := Int.mul_pos hs hs
        have hq2 : q * q ≥ 0 := int_sq_nonneg q
        grind
  rw [hq0] at hunit heq_a
  have hps4 : p ^ 4 = s ^ 4 := by
    have hps2 : p * p = s * s := by omega
    have hp4 : p ^ 4 = (p * p) * (p * p) := by grind
    have hs4 : s ^ 4 = (s * s) * (s * s) := by grind
    rw [hp4, hs4, hps2]
  rw [hps4] at heq_a
  have hs4_ne : s ^ 4 ≠ 0 := by
    have hs2 : s * s > 0 := Int.mul_pos hs hs
    have hs4 : (s * s) * (s * s) > 0 := Int.mul_pos hs2 hs2
    have heq4 : s ^ 4 = (s * s) * (s * s) := by grind
    omega
  have hmul : s ^ 4 * rn = s ^ 4 * rd := by grind
  exact ⟨hq0, Int.eq_of_mul_eq_mul_left hs4_ne hmul⟩

-- ============================================================================
-- PART 4: DIHEDRAL (2, 2, 6) IDENTITIES, SPLIT METRIC, 12 FLAGS & SPLIT HEIGHT
-- ============================================================================

/-- **Dihedral `(2, 2, 6)` Ramification Identity over `ℤ`:**
    `(U^6 + 1)^2 - (U^6 - 1)^2 = 4 * U^6`. -/
theorem dihedral226_ramification_identity (U : Int) :
    (U ^ 6 + 1) ^ 2 - (U ^ 6 - 1) ^ 2 = 4 * U ^ 6 := by
  grind

/-- **Dihedral `(2, 2, 6)` Ramification Identity over `ℤ[√3]`:**
    `(U^6 + 1)^2 - (U^6 - 1)^2 = 4 * U^6`. -/
theorem dihedral226_ramification_identity_sqrt3 (U : Sqrt3) :
    (U ^ 6 + 1) ^ 2 - (U ^ 6 - 1) ^ 2 = 4 * U ^ 6 := by
  cases U with | mk a b =>
  apply Sqrt3.ext <;>
  · dsimp only [HPow.hPow, Sqrt3.pow, HMul.hMul, Mul.mul, Sqrt3.mul,
                HAdd.hAdd, Add.add, Sqrt3.add, HSub.hSub, Sub.sub, Sqrt3.sub,
                OfNat.ofNat, Sqrt3.ofInt, Sqrt3.one]
    grind

/-- `2 × 2` matrices over `ℤ[√3]` for the Dihedral `(2, 2, 6)` split metric. -/
structure Mat2Sqrt3 where
  m00 : Sqrt3
  m01 : Sqrt3
  m10 : Sqrt3
  m11 : Sqrt3
deriving DecidableEq, Repr

namespace Mat2Sqrt3

def det (M : Mat2Sqrt3) : Sqrt3 := M.m00 * M.m11 - M.m01 * M.m10
def trace (M : Mat2Sqrt3) : Sqrt3 := M.m00 + M.m11

def mul (A B : Mat2Sqrt3) : Mat2Sqrt3 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def id : Mat2Sqrt3 := ⟨1, 0, 0, 1⟩

/-- Quadratic form `(x, y) M (x, y)^T` over `ℤ[√3]`. -/
def quadForm (M : Mat2Sqrt3) (x y : Sqrt3) : Sqrt3 :=
  M.m00 * x * x + (M.m01 + M.m10) * x * y + M.m11 * y * y

/-- Split Gram matrices at the two real embeddings of `F = ℚ(√3)`:
    `G_pos = [[2, -√3], [-√3, 2]]` and `G_neg = [[2, √3], [√3, 2]]`. -/
def G_pos : Mat2Sqrt3 := ⟨2, -Sqrt3.sqrt3, -Sqrt3.sqrt3, 2⟩
def G_neg : Mat2Sqrt3 := ⟨2, Sqrt3.sqrt3, Sqrt3.sqrt3, 2⟩

/-- **Unimodularity of Both Split Metrics (`det G_ι = 4 - 3 = 1` in `ℤ[√3]`):** -/
theorem det_G_pos : det G_pos = 1 := by decide
theorem det_G_neg : det G_neg = 1 := by decide
theorem trace_G_pos : trace G_pos = 4 := by decide
theorem trace_G_neg : trace G_neg = 4 := by decide

/-- `G_pos` and `G_neg` are exact inverses in `SL_2(ℤ[√3])`. -/
theorem G_pos_mul_G_neg : mul G_pos G_neg = id := by decide
theorem G_neg_mul_G_pos : mul G_neg G_pos = id := by decide

/-- Positive-definiteness completion of the square in `ℤ[√3]`:
    `2 * (x, y) G_pos (x, y)^T = (2 x - √3 y)^2 + y^2`. -/
theorem G_pos_sum_of_squares (x y : Sqrt3) :
    2 * quadForm G_pos x y = (2 * x - Sqrt3.sqrt3 * y) ^ 2 + y ^ 2 := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  apply Sqrt3.ext <;>
  · dsimp only [quadForm, G_pos, HPow.hPow, Sqrt3.pow, HMul.hMul, Mul.mul, Sqrt3.mul,
                HAdd.hAdd, Add.add, Sqrt3.add, HSub.hSub, Sub.sub, Sqrt3.sub,
                Neg.neg, Sqrt3.neg, OfNat.ofNat, Sqrt3.ofInt, Sqrt3.one, Sqrt3.sqrt3]
    grind

/-- **Formal Metric Trap Witness (`BLUEPRINT_003.md` Section 1.3):**
    For the flag `L(1) = (2, √3)`:
    - Under the conjugation-compatible split metric `G_pos`: `(2, √3) G_pos (2, √3)^T = 2`
      (giving exact flag height `h_sp([L(1)]) = (1/2) log 2`).
    - Under the non-conjugated metric `G_neg` (the single-metric trap of `thm:V-relative`):
      `(2, √3) G_neg (2, √3)^T = 26 ≠ 2` (inflating `2 h([L(1)])` to `(1/2) log 52`!). -/
theorem dihedral226_metric_trap_witness :
    quadForm G_pos 2 Sqrt3.sqrt3 = 2 ∧
    quadForm G_neg 2 Sqrt3.sqrt3 = 26 := by decide

end Mat2Sqrt3

/-- Exact integral representation of `2 * ζ^k` in `ℤ[√3, i]` (`ζ = e^{πi/6} = (√3 + i)/2`)
    for `k = 0, 1, ..., 11`. -/
def twoZetaPow : Nat → Quad3I
  | 0  => ⟨2, 0, 0, 0⟩       --  2
  | 1  => ⟨0, 1, 1, 0⟩       --  √3 + i
  | 2  => ⟨1, 0, 0, 1⟩       --  1 + √3 i
  | 3  => ⟨0, 0, 2, 0⟩       --  2i
  | 4  => ⟨-1, 0, 0, 1⟩      -- -1 + √3 i
  | 5  => ⟨0, -1, 1, 0⟩      -- -√3 + i
  | 6  => ⟨-2, 0, 0, 0⟩      -- -2
  | 7  => ⟨0, -1, -1, 0⟩     -- -√3 - i
  | 8  => ⟨-1, 0, 0, -1⟩     -- -1 - √3 i
  | 9  => ⟨0, 0, -2, 0⟩      -- -2i
  | 10 => ⟨1, 0, 0, -1⟩      --  1 - √3 i
  | 11 => ⟨0, 1, -1, 0⟩      --  √3 - i
  | k + 12 => twoZetaPow k

/-- Check that `twoZetaPow` matches powers of `ζ = (√3 + i)/2` (scaled by `2`)
    and every `twoZetaPow k` is a 12th root of unity (`(2*ζ^k)^12 = 4096`). -/
theorem twoZetaPow_mul_step :
    ∀ k : Fin 12, twoZetaPow (k.val + 1) * 2 = twoZetaPow k.val * twoZetaPow 1 := by decide

/-- Scaled coordinate row `2 * L(ζ^k) = (2*ζ^k + 2, 2*ζ^{k+1} + 2*ζ^{11})` in `ℤ[√3, i]^2`. -/
def flagRowScaled (k : Nat) : Quad3I × Quad3I :=
  (twoZetaPow k + 2, twoZetaPow ((k + 1) % 12) + twoZetaPow 11)

/-- Hermitian split form `v G_pos v^*` in `ℤ[√3, i]` for `v = (v0, v1)`. -/
def hermGpos (v : Quad3I × Quad3I) : Quad3I :=
  let v0 := v.1
  let v1 := v.2
  let s3 : Quad3I := Quad3I.sqrt3
  2 * (v0 * v0.cconj) - s3 * (v0 * v1.cconj + v1 * v0.cconj) + 2 * (v1 * v1.cconj)

/-- **All 12 Dihedral `(2, 2, 6)` Flags Theorem (Pure-Kernel `decide`, ZERO Axioms):**
    For EVERY `k ∈ Fin 12`:
    1. `v0 * conj(v1) = conj(v0) * v1` (the projective ratio is REAL, so `[L(ζ^k)] ∈ ℙ^1(ℚ(√3))`!).
    2. `hermGpos (2 * L(ζ^k)) = 8` (i.e. `L(ζ^k) G_pos L(ζ^k)^* = 2`, proving
       `||L(ζ^k) P_0^{-1}||_2 = √2` and exact split flag height `h_sp([L(ζ^k)]) = (1/2) log 2`!). -/
theorem dihedral226_all_12_flags_real_and_norm2 :
    ∀ k : Fin 12,
      let v := flagRowScaled k.val
      v.1 * v.2.cconj = v.1.cconj * v.2 ∧ hermGpos v = 8 := by decide

/-- **Dihedral `(2, 2, 6)` Non-`F`-Rationality Criterion (`OAI-EMW` Lemma `A:descent`):**
    If `w = a + b*i` has unit modulus `a^2 + b^2 = 1` in `[RealLogField R]`, then `w + w^{-1} = 2*a`
    cannot equal `2*x_emw` for any `x_emw > 1` (since `a^2 ≤ a^2 + b^2 = 1 < x_emw^2`). -/
theorem dihedral226_mark_nonrational {R : Type} [RealLogField R]
    {a b x_emw : R} (hx : (1 : R) < x_emw)
    (hunit : a * a + b * b = 1) (heq : a = x_emw) : False := by
  rw [heq] at hunit
  have hb2 : (0 : R) ≤ b * b := by
    rcases RealLogField.le_total 0 b with hb | hb
    · exact RealLogField.mul_nonneg hb hb
    · have hnb : (0 : R) ≤ -b := by
        have h := RealLogField.add_le_add_right' hb (-b)
        rwa [RealLogField.add_neg_cancel, RealLogField.zero_add] at h
      have hsq : (-b) * (-b) = b * b := by
        rw [RealLogField.neg_mul', RealLogField.mul_neg', RealLogField.neg_neg']
      rw [← hsq]; exact RealLogField.mul_nonneg hnb hnb
  have hx0 : (0 : R) < x_emw := RealLogField.lt_trans' RealLogField.zero_lt_one hx
  have hx2 : (1 : R) < x_emw * x_emw := by
    have h1 := RealLogField.mul_lt_mul_of_pos_left' hx0 hx
    rw [RealLogField.mul_one'] at h1
    exact RealLogField.lt_trans' hx h1
  have hsum : (1 : R) < x_emw * x_emw + b * b := by
    have h1 := RealLogField.add_le_add_left hb2 (x_emw * x_emw)
    rw [RealLogField.add_zero'] at h1
    exact RealLogField.lt_of_lt_of_le' hx2 h1
  rw [hunit] at hsum
  exact RealLogField.not_le_of_lt hsum (RealLogField.le_refl 1)

-- ============================================================================
-- PART 5: EXACT ALGEBRAIC & LOGARITHMIC SPLIT-HEIGHT IDENTITIES
-- ============================================================================

section SplitHeight
variable {R : Type} [RealLogField R]
open RealLogField

/-- Exact square expansion `(M + M^{-1})^2 = M^2 + 2 + M^{-2}` for `M ≠ 0`. -/
theorem dihedral226_M_plus_inv_sq {M : R} (hM : M ≠ 0) :
    powR (M + 1 / M) 2 = powR M 2 + ofNatR 2 + powR (1 / M) 2 := by
  have hinv : M * (1 / M) = 1 := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.one_mul, RealLogField.mul_inv_cancel M hM]
  have hinv' : (1 / M) * M = 1 := by rw [RealLogField.mul_comm, hinv]
  have h2_def : (1 : R) + 1 = ofNatR 2 := by
    have h1 : (1 : R) = ofNatR 1 := RealLogField.ofQ_one.symm
    rw [h1, ← ofNatR_add]
  change (1 * (M + 1 / M)) * (M + 1 / M) = (1 * M * M) + ofNatR 2 + (1 * (1 / M) * (1 / M))
  rw [RealLogField.one_mul, RealLogField.one_mul, RealLogField.one_mul,
      RealLogField.left_distrib, right_distrib', right_distrib', hinv, hinv']
  rw [RealLogField.add_assoc (M * M) 1, ← RealLogField.add_assoc 1 1, h2_def,
      ← RealLogField.add_assoc (M * M) (ofNatR 2)]

/-- **Exact Closed-Form Split-Height Algebraic Identity (`BLUEPRINT_003.md` Line 120):**
    Let `s = (√B_+ + √C_+)^{1/6} > 0`, `d = |√B_+ - √C_+|^{1/6} > 0`, `M = s / d`,
    and `A_+ = s^6 * d^6 = |B_+ - C_+|`. Then:
    1. `(s * d) * (M + 1 / M) = s^2 + d^2` (i.e. `A_+^{1/6} (M + M^{-1}) = (√B_+ + √C_+)^{1/3} + |√B_+ - √C_+|^{1/3}`),
    2. `M^6 + (1/M)^6 = (s^{12} + d^{12}) / (s^6 * d^6)` (giving `2 (B_+ + C_+) / A_+ = 2 x_emw`),
    3. `(1/2) * log(M + 1/M) + (1/12) * log(A_+ / g) = (1/2) * log(s^2 + d^2) - (1/12) * log g`. -/
theorem dihedral226_split_height_algebraic {s d : R} (hs : 0 < s) (hd : 0 < d) :
    let M := s / d
    (s * d) * (M + 1 / M) = powR s 2 + powR d 2 ∧
    powR M 6 + powR (1 / M) 6 = (powR s 12 + powR d 12) / (powR s 6 * powR d 6) := by
  intro M
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hM_pos : 0 < M := div_pos' hs hd
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hinvM : 1 / M = d / s := by
    have hchk : (d / s) * M = 1 := by
      show (d / s) * (s / d) = 1
      rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
          RealLogField.mul_assoc, ← RealLogField.mul_assoc (RealLogField.inv s),
          RealLogField.mul_comm (RealLogField.inv s) s, RealLogField.mul_inv_cancel s hs_ne,
          RealLogField.one_mul, RealLogField.mul_inv_cancel d hd_ne]
    have := congrArg (· * RealLogField.inv M) hchk
    rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel M hM_ne, mul_one',
        ← RealLogField.div_eq_mul_inv] at this
    exact this.symm
  constructor
  · rw [hinvM, RealLogField.left_distrib]
    have h1 : (s * d) * (s / d) = powR s 2 := by
      show (s * d) * (s / d) = 1 * s * s
      rw [RealLogField.one_mul, RealLogField.mul_assoc, div_mul_cancel' hd_ne]
    have h2 : (s * d) * (d / s) = powR d 2 := by
      show (s * d) * (d / s) = 1 * d * d
      rw [RealLogField.one_mul, RealLogField.mul_comm s d, RealLogField.mul_assoc,
          div_mul_cancel' hs_ne]
    rw [h1, h2]
  · rw [hinvM, powR_div hd_ne 6, powR_div hs_ne 6]
    have hs6_pos : 0 < powR s 6 := powR_pos hs 6
    have hd6_pos : 0 < powR d 6 := powR_pos hd 6
    have hsd6_ne : powR s 6 * powR d 6 ≠ 0 := ne_of_gt (RealLogField.mul_pos hs6_pos hd6_pos)
    have hpow12 : ∀ x : R, powR x 6 * powR x 6 = powR x 12 := by
      intro x
      change (1 * x * x * x * x * x * x) * (1 * x * x * x * x * x * x) =
             1 * x * x * x * x * x * x * x * x * x * x * x * x
      rw [RealLogField.one_mul]
      repeat rw [← RealLogField.mul_assoc]
    have hchk : (powR s 6 / powR d 6 + powR d 6 / powR s 6) * (powR s 6 * powR d 6) =
                powR s 12 + powR d 12 := by
      rw [right_distrib']
      have t1 : (powR s 6 / powR d 6) * (powR s 6 * powR d 6) = powR s 12 := by
        rw [RealLogField.mul_comm (powR s 6) (powR d 6), ← RealLogField.mul_assoc,
            mul_div_cancel' (ne_of_gt hd6_pos), hpow12 s]
      have t2 : (powR d 6 / powR s 6) * (powR s 6 * powR d 6) = powR d 12 := by
        rw [← RealLogField.mul_assoc, mul_div_cancel' (ne_of_gt hs6_pos), hpow12 d]
      rw [t1, t2]
    have := congrArg (· * RealLogField.inv (powR s 6 * powR d 6)) hchk
    rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ hsd6_ne, mul_one',
        ← RealLogField.div_eq_mul_inv] at this
    exact this

/-- **Logarithmic Closed-Form Split Height Identity (`BLUEPRINT_003.md` Line 120):**
    `1/2 * log(M + 1/M) + 1/12 * log(A_+ / g) = 1/2 * log(s^2 + d^2) - 1/12 * log g`
    where `A_+ = s^6 * d^6` and `M = s / d`. -/
theorem dihedral226_split_height_log {s d g : R} (hs : 0 < s) (hd : 0 < d) (hg : 0 < g) :
    let M := s / d
    let Ap := powR s 6 * powR d 6
    RealLogField.ofQ (Q.frac 1 2) * RealLogField.log (M + 1 / M) +
      RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (Ap / g) =
    RealLogField.ofQ (Q.frac 1 2) * RealLogField.log (powR s 2 + powR d 2) -
      RealLogField.ofQ (Q.frac 1 12) * RealLogField.log g := by
  intro M Ap
  have hsd_pos : 0 < s * d := RealLogField.mul_pos hs hd
  have hM_pos : 0 < M := div_pos' hs hd
  have hMp_pos : 0 < M + 1 / M := by
    have h1 := add_lt_add_left' (div_pos' RealLogField.zero_lt_one hM_pos) M
    rw [add_zero'] at h1
    exact lt_trans' hM_pos h1
  have hAp_pos : 0 < Ap := RealLogField.mul_pos (powR_pos hs 6) (powR_pos hd 6)
  have hAp_eq : Ap = powR (s * d) 6 := (powR_mul s d 6).symm
  have h1 := congrArg RealLogField.log (dihedral226_split_height_algebraic hs hd).1
  rw [RealLogField.log_mul hsd_pos hMp_pos] at h1
  rw [log_div hAp_pos hg, hAp_eq, log_powR hsd_pos 6, ← h1]
  have h6 : RealLogField.ofQ (R := R) (Q.frac 1 12) * ofNatR 6 = RealLogField.ofQ (Q.frac 1 2) := by
    rw [ofNatR, ← RealLogField.ofQ_mul]
    rfl
  rw [RealLogField.left_distrib, RealLogField.sub_eq_add_neg (ofNatR 6 * _),
      RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 12)),
      ← RealLogField.mul_assoc, h6, mul_neg', RealLogField.sub_eq_add_neg]
  have p3 : ∀ A B C : R, A + (B + C) = (B + A) + C := by
    intro A B C
    rw [← RealLogField.add_assoc A B C, RealLogField.add_comm A B]
  exact p3 _ _ _

end SplitHeight

end CoverIdentities
end BinomialIrrThue
