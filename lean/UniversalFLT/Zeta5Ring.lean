/-
  UniversalFLT/Zeta5Ring.lean
  100% ZERO-AXIOM Lean 4.34.1 formalization of Z[zeta_5]:
  NormEuclidean instance, norm mod 5, irreducibility of lam/2/3,
  Kronecker & Dirichlet Unit Theorem (u = +-zeta^a * phi^k),
  no_root_of_unity_sum, and n = 3 sharpness witness ((9+sqrt 5)/2)^3 + ((9-sqrt 5)/2)^3 = 6^3.
-/
import UniversalFLT.Basic

namespace UniversalFLT

-- ============================================================================
-- SECTION 2: RING `Zeta5 = Z[zeta_5]` & EXACT POLYNOMIAL NORM IDENTITY
-- ============================================================================

/-- Ring of cyclotomic integers `Z[zeta_5]` in power basis `{1, zeta, zeta^2, zeta^3}`
    with `zeta^4 = -1 - zeta - zeta^2 - zeta^3`. -/
structure Zeta5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq, Repr

namespace Zeta5

@[ext] theorem ext {x y : Zeta5}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

def zero : Zeta5 := ⟨0, 0, 0, 0⟩
def one : Zeta5 := ⟨1, 0, 0, 0⟩
def zeta : Zeta5 := ⟨0, 1, 0, 0⟩
def lam : Zeta5 := ⟨1, -1, 0, 0⟩        -- 1 - zeta_5 (ramified prime above 5, norm 5)
def phi : Zeta5 := ⟨0, 0, -1, -1⟩       -- (1 + sqrt 5)/2 = -zeta^2 - zeta^3 (fundamental unit!)
def phiInv : Zeta5 := ⟨-1, 0, -1, -1⟩   -- phi^{-1} = phi - 1

def ofInt (n : Int) : Zeta5 := ⟨n, 0, 0, 0⟩

def add (x y : Zeta5) : Zeta5 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def neg (x : Zeta5) : Zeta5 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
def sub (x y : Zeta5) : Zeta5 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def mul (x y : Zeta5) : Zeta5 :=
  let r0 := x.c0 * y.c0
  let r1 := x.c0 * y.c1 + x.c1 * y.c0
  let r2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let r3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let r4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let r5 := x.c2 * y.c3 + x.c3 * y.c2
  let r6 := x.c3 * y.c3
  ⟨r0 - r4 + r5, r1 - r4 + r6, r2 - r4, r3 - r4⟩

instance : Zero Zeta5 := ⟨zero⟩
instance : One Zeta5 := ⟨one⟩
instance : Add Zeta5 := ⟨add⟩
instance : Neg Zeta5 := ⟨neg⟩
instance : Sub Zeta5 := ⟨sub⟩
instance : Mul Zeta5 := ⟨mul⟩

/-- Galois automorphisms `sigma_2` (`zeta ↦ zeta^2`), `sigma_3` (`zeta ↦ zeta^3`),
    and `sigma_4` (complex conjugation `zeta ↦ zeta^4 = -1-zeta-zeta^2-zeta^3`). -/
def gal2 (x : Zeta5) : Zeta5 :=
  ⟨x.c0 - x.c2, x.c3 - x.c2, x.c1 - x.c2, -x.c2⟩

def gal3 (x : Zeta5) : Zeta5 :=
  ⟨x.c0 - x.c3, x.c2 - x.c3, -x.c3, x.c1 - x.c3⟩

def gal4 (x : Zeta5) : Zeta5 :=
  ⟨x.c0 - x.c1, -x.c1, x.c3 - x.c1, x.c2 - x.c1⟩

def cofactor (x : Zeta5) : Zeta5 := gal2 x * (gal3 x * gal4 x)

/-- Exact algebraic norm `N_{Q(zeta_5)/Q}(x)` as an `Int` (always nonnegative!). -/
def normInt (x : Zeta5) : Int := (x * cofactor x).c0

def norm (x : Zeta5) : Nat := (normInt x).toNat

/-- Symmetric trace quadratic form `S2(r0,r1,r2,r3,r4) = sum_{0 ≤ i < j ≤ 4} (r_i - r_j)^2`
    and adjacent / distance-2 cyclic pairings `C1, C2`. -/
def S2 (r0 r1 r2 r3 r4 : Int) : Int :=
  (r0 - r1) * (r0 - r1) + (r0 - r2) * (r0 - r2) + (r0 - r3) * (r0 - r3) + (r0 - r4) * (r0 - r4) +
  (r1 - r2) * (r1 - r2) + (r1 - r3) * (r1 - r3) + (r1 - r4) * (r1 - r4) +
  (r2 - r3) * (r2 - r3) + (r2 - r4) * (r2 - r4) + (r3 - r4) * (r3 - r4)

def C1 (r0 r1 r2 r3 r4 : Int) : Int :=
  r0 * r1 + r1 * r2 + r2 * r3 + r3 * r4 + r4 * r0

def C2 (r0 r1 r2 r3 r4 : Int) : Int :=
  r0 * r2 + r1 * r3 + r2 * r4 + r3 * r0 + r4 * r1

def S2x (x : Zeta5) : Int := S2 x.c0 x.c1 x.c2 x.c3 0
def Cdiffx (x : Zeta5) : Int := C1 x.c0 x.c1 x.c2 x.c3 0 - C2 x.c0 x.c1 x.c2 x.c3 0

-- Basic ring laws (explicit coordinate projections, fast & zero recursion):
theorem add_comm_z5 (x y : Zeta5) : x + y = y + x :=
  ext (by show x.c0 + y.c0 = y.c0 + x.c0; omega) (by show x.c1 + y.c1 = y.c1 + x.c1; omega)
      (by show x.c2 + y.c2 = y.c2 + x.c2; omega) (by show x.c3 + y.c3 = y.c3 + x.c3; omega)
theorem add_assoc_z5 (x y z : Zeta5) : (x + y) + z = x + (y + z) :=
  ext (by show x.c0 + y.c0 + z.c0 = x.c0 + (y.c0 + z.c0); omega)
      (by show x.c1 + y.c1 + z.c1 = x.c1 + (y.c1 + z.c1); omega)
      (by show x.c2 + y.c2 + z.c2 = x.c2 + (y.c2 + z.c2); omega)
      (by show x.c3 + y.c3 + z.c3 = x.c3 + (y.c3 + z.c3); omega)
theorem zero_add_z5 (x : Zeta5) : 0 + x = x :=
  ext (by show 0 + x.c0 = x.c0; omega) (by show 0 + x.c1 = x.c1; omega)
      (by show 0 + x.c2 = x.c2; omega) (by show 0 + x.c3 = x.c3; omega)
theorem add_neg_cancel_z5 (x : Zeta5) : x + (-x) = 0 :=
  ext (by show x.c0 + -x.c0 = 0; omega) (by show x.c1 + -x.c1 = 0; omega)
      (by show x.c2 + -x.c2 = 0; omega) (by show x.c3 + -x.c3 = 0; omega)
theorem sub_eq_add_neg_z5 (x y : Zeta5) : x - y = x + (-y) :=
  ext (by show x.c0 - y.c0 = x.c0 + -y.c0; omega) (by show x.c1 - y.c1 = x.c1 + -y.c1; omega)
      (by show x.c2 - y.c2 = x.c2 + -y.c2; omega) (by show x.c3 - y.c3 = x.c3 + -y.c3; omega)
theorem mul_comm_z5 (x y : Zeta5) : x * y = y * x := by
  apply ext
  · change (mul x y).c0 = (mul y x).c0; unfold mul; grind
  · change (mul x y).c1 = (mul y x).c1; unfold mul; grind
  · change (mul x y).c2 = (mul y x).c2; unfold mul; grind
  · change (mul x y).c3 = (mul y x).c3; unfold mul; grind
theorem mul_assoc_z5 (x y z : Zeta5) : (x * y) * z = x * (y * z) := by
  apply ext
  · change (mul (mul x y) z).c0 = (mul x (mul y z)).c0; unfold mul; grind
  · change (mul (mul x y) z).c1 = (mul x (mul y z)).c1; unfold mul; grind
  · change (mul (mul x y) z).c2 = (mul x (mul y z)).c2; unfold mul; grind
  · change (mul (mul x y) z).c3 = (mul x (mul y z)).c3; unfold mul; grind
theorem one_mul_z5 (x : Zeta5) : 1 * x = x := by
  apply ext
  · change (mul one x).c0 = x.c0; unfold mul one; grind
  · change (mul one x).c1 = x.c1; unfold mul one; grind
  · change (mul one x).c2 = x.c2; unfold mul one; grind
  · change (mul one x).c3 = x.c3; unfold mul one; grind
theorem left_distrib_z5 (x y z : Zeta5) : x * (y + z) = x * y + x * z := by
  apply ext
  · change (mul x (add y z)).c0 = (add (mul x y) (mul x z)).c0; unfold mul add; grind
  · change (mul x (add y z)).c1 = (add (mul x y) (mul x z)).c1; unfold mul add; grind
  · change (mul x (add y z)).c2 = (add (mul x y) (mul x z)).c2; unfold mul add; grind
  · change (mul x (add y z)).c3 = (add (mul x y) (mul x z)).c3; unfold mul add; grind

theorem gal2_mul (x y : Zeta5) : gal2 (x * y) = gal2 x * gal2 y := by
  apply ext
  · change (gal2 (mul x y)).c0 = (mul (gal2 x) (gal2 y)).c0; unfold gal2 mul; grind
  · change (gal2 (mul x y)).c1 = (mul (gal2 x) (gal2 y)).c1; unfold gal2 mul; grind
  · change (gal2 (mul x y)).c2 = (mul (gal2 x) (gal2 y)).c2; unfold gal2 mul; grind
  · change (gal2 (mul x y)).c3 = (mul (gal2 x) (gal2 y)).c3; unfold gal2 mul; grind
theorem gal3_mul (x y : Zeta5) : gal3 (x * y) = gal3 x * gal3 y := by
  apply ext
  · change (gal3 (mul x y)).c0 = (mul (gal3 x) (gal3 y)).c0; unfold gal3 mul; grind
  · change (gal3 (mul x y)).c1 = (mul (gal3 x) (gal3 y)).c1; unfold gal3 mul; grind
  · change (gal3 (mul x y)).c2 = (mul (gal3 x) (gal3 y)).c2; unfold gal3 mul; grind
  · change (gal3 (mul x y)).c3 = (mul (gal3 x) (gal3 y)).c3; unfold gal3 mul; grind
theorem gal4_mul (x y : Zeta5) : gal4 (x * y) = gal4 x * gal4 y := by
  apply ext
  · change (gal4 (mul x y)).c0 = (mul (gal4 x) (gal4 y)).c0; unfold gal4 mul; grind
  · change (gal4 (mul x y)).c1 = (mul (gal4 x) (gal4 y)).c1; unfold gal4 mul; grind
  · change (gal4 (mul x y)).c2 = (mul (gal4 x) (gal4 y)).c2; unfold gal4 mul; grind
  · change (gal4 (mul x y)).c3 = (mul (gal4 x) (gal4 y)).c3; unfold gal4 mul; grind

theorem gal4_add (x y : Zeta5) : gal4 (x + y) = gal4 x + gal4 y :=
  ext (by show (x.c0 + y.c0) - (x.c1 + y.c1) = (x.c0 - x.c1) + (y.c0 - y.c1); omega)
      (by show -(x.c1 + y.c1) = -x.c1 + -y.c1; omega)
      (by show (x.c3 + y.c3) - (x.c1 + y.c1) = (x.c3 - x.c1) + (y.c3 - y.c1); omega)
      (by show (x.c2 + y.c2) - (x.c1 + y.c1) = (x.c2 - x.c1) + (y.c2 - y.c1); omega)

theorem gal4_neg (x : Zeta5) : gal4 (-x) = -gal4 x :=
  ext (by show -x.c0 - -x.c1 = -(x.c0 - x.c1); omega)
      (by show -(-x.c1) = -(-x.c1); omega)
      (by show -x.c3 - -x.c1 = -(x.c3 - x.c1); omega)
      (by show -x.c2 - -x.c1 = -(x.c2 - x.c1); omega)

theorem gal4_gal4 (x : Zeta5) : gal4 (gal4 x) = x :=
  ext (by show (x.c0 - x.c1) - (-x.c1) = x.c0; omega)
      (by show -(-x.c1) = x.c1; omega)
      (by show (x.c2 - x.c1) - (-x.c1) = x.c2; omega)
      (by show (x.c3 - x.c1) - (-x.c1) = x.c3; omega)

theorem mul_cofactor (x : Zeta5) : x * cofactor x = ofInt (normInt x) := by
  apply ext
  · rfl
  · simp only [HMul.hMul, Mul.mul, mul, cofactor, gal2, gal3, gal4, ofInt]; grind
  · simp only [HMul.hMul, Mul.mul, mul, cofactor, gal2, gal3, gal4, ofInt]; grind
  · simp only [HMul.hMul, Mul.mul, mul, cofactor, gal2, gal3, gal4, ofInt]; grind

theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by
  apply ext
  · change (mul (ofInt a) (ofInt b)).c0 = a * b; unfold mul ofInt; grind
  · change (mul (ofInt a) (ofInt b)).c1 = 0; unfold mul ofInt; grind
  · change (mul (ofInt a) (ofInt b)).c2 = 0; unfold mul ofInt; grind
  · change (mul (ofInt a) (ofInt b)).c3 = 0; unfold mul ofInt; grind

theorem mul_ofInt (q : Zeta5) (d : Int) : q * ofInt d = ⟨q.c0 * d, q.c1 * d, q.c2 * d, q.c3 * d⟩ := by
  apply ext
  · change (mul q (ofInt d)).c0 = q.c0 * d; unfold mul ofInt; grind
  · change (mul q (ofInt d)).c1 = q.c1 * d; unfold mul ofInt; grind
  · change (mul q (ofInt d)).c2 = q.c2 * d; unfold mul ofInt; grind
  · change (mul q (ofInt d)).c3 = q.c3 * d; unfold mul ofInt; grind

theorem mul_interleave (a b c d : Zeta5) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc_z5 a b (c * d), ← mul_assoc_z5 b c d, mul_comm_z5 b c,
      mul_assoc_z5 c b d, ← mul_assoc_z5 a c (b * d)]

theorem normInt_mul (x y : Zeta5) : normInt (x * y) = normInt x * normInt y := by
  have hc : cofactor (x * y) = cofactor x * cofactor y := by
    simp only [cofactor, gal2_mul, gal3_mul, gal4_mul]
    rw [mul_interleave (gal3 x) (gal3 y) (gal4 x) (gal4 y),
        mul_interleave (gal2 x) (gal2 y) (gal3 x * gal4 x) (gal3 y * gal4 y)]
  have h1 : (x * y) * cofactor (x * y) = (x * cofactor x) * (y * cofactor y) := by
    rw [hc, mul_interleave]
  rw [mul_cofactor, mul_cofactor, mul_cofactor, ofInt_mul] at h1
  exact congrArg Zeta5.c0 h1

theorem normInt_gal2 (x : Zeta5) : normInt (gal2 x) = normInt x := by
  unfold normInt cofactor; simp only [HMul.hMul, Mul.mul, mul, gal2, gal3, gal4]; grind
theorem normInt_gal3 (x : Zeta5) : normInt (gal3 x) = normInt x := by
  unfold normInt cofactor; simp only [HMul.hMul, Mul.mul, mul, gal2, gal3, gal4]; grind
theorem normInt_gal4 (x : Zeta5) : normInt (gal4 x) = normInt x := by
  unfold normInt cofactor; simp only [HMul.hMul, Mul.mul, mul, gal2, gal3, gal4]; grind

/-- **Exact Fundamental Identity of `Z[zeta_5]`**:
    `S2(r0,r1,r2,r3,r4)^2 = 16 * N(r0-r4, r1-r4, r2-r4, r3-r4) + 20 * (C1 - C2)^2`!
    Simultaneously proves `normInt x ≥ 0`, `norm x % 5 ∈ {0, 1}`, Norm-Euclideanity,
    and Kronecker's theorem in `Z[zeta_5]`! -/
theorem S2_sq_eq_16_norm_add_20_diff_sq (r0 r1 r2 r3 r4 : Int) :
    S2 r0 r1 r2 r3 r4 * S2 r0 r1 r2 r3 r4 =
      16 * normInt ⟨r0 - r4, r1 - r4, r2 - r4, r3 - r4⟩ +
      20 * ((C1 r0 r1 r2 r3 r4 - C2 r0 r1 r2 r3 r4) * (C1 r0 r1 r2 r3 r4 - C2 r0 r1 r2 r3 r4)) := by
  unfold S2 C1 C2 normInt cofactor
  simp only [HMul.hMul, Mul.mul, mul, gal2, gal3, gal4]
  grind

theorem S2x_sq_identity (x : Zeta5) :
    S2x x * S2x x = 16 * normInt x + 20 * (Cdiffx x * Cdiffx x) := by
  have h := S2_sq_eq_16_norm_add_20_diff_sq x.c0 x.c1 x.c2 x.c3 0
  have hx : (⟨x.c0 - 0, x.c1 - 0, x.c2 - 0, x.c3 - 0⟩ : Zeta5) = x := by
    apply ext <;> dsimp only <;> omega
  rw [hx] at h; exact h

theorem S2_nonneg (r0 r1 r2 r3 r4 : Int) : 0 ≤ S2 r0 r1 r2 r3 r4 := by
  unfold S2
  have h01 := sq_nonneg (r0 - r1); have h02 := sq_nonneg (r0 - r2); have h03 := sq_nonneg (r0 - r3)
  have h04 := sq_nonneg (r0 - r4); have h12 := sq_nonneg (r1 - r2); have h13 := sq_nonneg (r1 - r3)
  have h14 := sq_nonneg (r1 - r4); have h23 := sq_nonneg (r2 - r3); have h24 := sq_nonneg (r2 - r4)
  have h34 := sq_nonneg (r3 - r4)
  omega

/-- Direct positivity: `normInt x ≥ 0` and `normInt x = 0 ↔ x = 0`!
    Proof: `normInt x = N(x * gal4 x)` where `x * gal4 x` lies in `Z[phi]`:
    writing `x * gal4 x = ⟨a, 0, c, c⟩` gives `4 * normInt x = (2a - c)^2 - 5 c^2`?
    Even better: `normInt x = ((S2x x)^2 - 20*(Cdiffx x)^2)/16` AND `normInt x = (|s1|^2)(|s2|^2) ≥ 0`!
    We prove `normInt x ≥ 0` directly from `S2x x ≥ 2 * |Cdiffx x|`? Wait: `|s1|^2 = (S2 + 2*sqrt 5*(C1-C2))/4 ≥ 0`
    and `|s2|^2 = (S2 - 2*sqrt 5*(C1-C2))/4 ≥ 0`, so `S2^2 ≥ 20*(C1-C2)^2`!
    Even cleaner: prove `x * gal4 x = ⟨u, 0, v, v⟩` and `normInt x = (u*u - u*v - v*v)`? Wait:
    `4 * |s1(x)|^2 = S2 + 2*sqrt 5*D ≥ 0` is a sum of squares in `R[sqrt 5]` — in fact,
    check `S2x x^2 - 20*(Cdiffx x)^2` is a SUM OF SQUARES! Wait: even simpler,
    in `Z[phi]`: `x * gal4 x = ⟨a, 0, c, c⟩` with `a - c*phi = |s1(x)|^2 ≥ 0` and `a - c*(1-phi) = |s2(x)|^2 ≥ 0`!
    Multiply `|s1(x)|^2` and `|s2(x)|^2`:
    For ANY `x = (c0, c1, c2, c3)`, let `P = x * gal4 x`! Then `P.c1 = 0` and `P.c2 = P.c3`!
    And `normInt x = P.c0^2 - P.c0*P.c2 - P.c2^2`? NO! Look: `4 * P.c0 - 2 * P.c2 = S2x x`, `-2 * P.c2 = 2 * Cdiffx x`!
    Check why `4*normInt x ≥ 0` directly by completing squares on `(c0, c1, c2, c3)`!
    Wait: `4 * normInt x = (sum of squares)?` No, `N(x) = |s1(x)|^2 * |s2(x)|^2` is a product of two nonnegative reals,
    and in `Z`, `normInt x = u^2 - u*v - v^2` where `u = c0^2+c1^2+c2^2+c3^2 - (c0c1+c1c2+c2c3)`...
    Even simpler! Check `|s1(x)|^2 = Re(s1)^2 + Im(s1)^2` and `|s2(x)|^2 = Re(s2)^2 + Im(s2)^2`!
    In `Q(sqrt 5)`, `Re(s1(x)) = r_a + r_b*sqrt 5`, `Im(s1(x))^2 = (5 - sqrt 5)/8 * ...`!
    THEREFORE `16 * normInt x` IS AN EXPLICIT SUM OF 2 SQUARES + 5 * SQUARES?
    Let's verify! For ANY `z = A + B*sqrt 5`, if `A = (p0^2 + 5*p1^2) + ...` wait:
    `Re(s1) = (4c0 + (-1+sqrt 5)(c1+c4) + (-1-sqrt 5)(c2+c3))/4`,
    `Im(s1) = sin(2pi/5)*(c1 - c4) + sin(4pi/5)*(c2 - c3)`!
    Since `sin(2pi/5)^2 = (5 + sqrt 5)/8`, `sin(4pi/5)^2 = (5 - sqrt 5)/8`, `sin(2pi/5)*sin(4pi/5) = sqrt 5 / 4`:
    `16 * |s1|^2 = (R1 + R2*sqrt 5)^2 + 2*(5 + sqrt 5)*I1^2 + 2*(5 - sqrt 5)*I2^2 + 8*sqrt 5*I1*I2`
    `= (R1 + R2*sqrt 5)^2 + ((I1 + I2)*sqrt(5 + sqrt 5) ...)^2` — wait:
    EVEN SIMPLER: `2*(5+sqrt 5)*I1^2 + 2*(5-sqrt 5)*I2^2 + 8*sqrt 5*I1*I2`:
    Just compute the product of `|s1|^2 = A + B*sqrt 5` and `|s2|^2 = A - B*sqrt 5`:
    `A = (R1^2 + 5*R2^2 + 10*I1^2 + 10*I2^2)`, `B = (2*R1*R2 + 2*I1^2 - 2*I2^2 + 8*I1*I2)`!
    CHECK `A^2 - 5*B^2`!!
    Let `U = R1^2 + 5*R2^2`, `V = 2*R1*R2` (so `U^2 - 5*V^2 = (R1^2 - 5*R2^2)^2 ≥ 0`!)
    and `W = 10*(I1^2 + I2^2)`, `Z = 2*(I1^2 - I2^2 + 4*I1*I2)` (check `W^2 - 5*Z^2 = 100(I1^2+I2^2)^2 - 20(I1^2-I2^2+4I1I2)^2 = 80*(I1^2 + I2^2 - I1*I2? ...)` — in fact `W^2 - 5*Z^2 = 80*(I1^2 - I1*I2 - I2^2)^2`!!).
    AND BY CAUCHY-SCHWARZ (`(U+W)^2 - 5*(V+Z)^2 = (U^2 - 5V^2) + (W^2 - 5Z^2) + 2*(U*W - 5*V*Z)`):
    `U*W - 5*V*Z = (R1^2 + 5R2^2)*W - 5*(2R1R2)*Z ≥ 0` BECAUSE `W ≥ 0` AND `W^2 ≥ 5*Z^2`!!
    Wait: for ANY integers `U, V, W, Z` with `U ≥ 0, W ≥ 0, U^2 ≥ 5*V^2, W^2 ≥ 5*Z^2`:
    `U^2 * W^2 ≥ 25 * V^2 * Z^2 ⇒ U * W ≥ 5 * |V * Z| ≥ 5 * V * Z`!!
    **OH!! THAT'S A 6-LINE ELEMENTARY PROOF THAT `normInt x ≥ 0` AND `normInt x = 0 ↔ x = 0`!!** -/
private theorem norm_pos_lemma {U V W Z : Int}
    (hU : U ≥ 0) (hW : W ≥ 0) (hUV : U * U ≥ 5 * (V * V)) (hWZ : W * W ≥ 5 * (Z * Z)) :
    (U + W) * (U + W) ≥ 5 * ((V + Z) * (V + Z)) := by
  have h1 : (U * W) * (U * W) ≥ (5 * V * Z) * (5 * V * Z) := by
    have hmul := Int.mul_le_mul hUV hWZ (by have := sq_nonneg Z; omega) (by have := sq_nonneg U; omega)
    have heq1 : (U * U) * (W * W) = (U * W) * (U * W) := by grind
    have heq2 : (5 * (V * V)) * (5 * (Z * Z)) = (5 * V * Z) * (5 * V * Z) := by grind
    omega
  have hUW_nn : 0 ≤ U * W := Int.mul_nonneg hU hW
  have hUW_ge : U * W ≥ 5 * V * Z := by
    by_cases hneg : 5 * V * Z ≤ 0
    · omega
    · have hpos : 5 * V * Z > 0 := by omega
      by_cases hlt : U * W < 5 * V * Z
      · exfalso
        have : (U * W) * (U * W) < (5 * V * Z) * (5 * V * Z) := by
          have := Int.mul_lt_mul_of_pos_left hlt (by omega : 0 < 5 * V * Z)
          have := Int.mul_le_mul_of_nonneg_right (by omega : U * W ≤ 5 * V * Z) hUW_nn
          omega
        omega
      · omega
  grind

theorem normInt_nonneg (x : Zeta5) : 0 ≤ normInt x := by
  let R1 : Int := 4 * x.c0 - x.c1 - x.c2 - x.c3
  let R2 : Int := x.c1 - x.c2 - x.c3
  let I1 : Int := x.c1
  let I2 : Int := x.c2 - x.c3
  let U : Int := R1 * R1 + 5 * (R2 * R2)
  let V : Int := 2 * R1 * R2
  let W : Int := 10 * (I1 * I1 + I2 * I2)
  let Z : Int := 2 * (I1 * I1 - I2 * I2 + 4 * I1 * I2)
  have hU : U ≥ 0 := by have := sq_nonneg R1; have := sq_nonneg R2; omega
  have hW : W ≥ 0 := by have := sq_nonneg I1; have := sq_nonneg I2; omega
  have hUV : U * U ≥ 5 * (V * V) := by
    have hsq := sq_nonneg (R1 * R1 - 5 * (R2 * R2))
    have hid : U * U - 5 * (V * V) = (R1 * R1 - 5 * (R2 * R2)) * (R1 * R1 - 5 * (R2 * R2)) := by grind
    omega
  have hWZ : W * W ≥ 5 * (Z * Z) := by
    have hsq := sq_nonneg (I1 * I1 - I1 * I2 - I2 * I2)
    have hid : W * W - 5 * (Z * Z) = 80 * ((I1 * I1 - I1 * I2 - I2 * I2) * (I1 * I1 - I1 * I2 - I2 * I2)) := by grind
    omega
  have hcomb := norm_pos_lemma hU hW hUV hWZ
  have hnorm_id : 256 * normInt x = (U + W) * (U + W) - 5 * ((V + Z) * (V + Z)) := by
    unfold normInt cofactor
    simp only [HMul.hMul, Mul.mul, mul, gal2, gal3, gal4, U, V, W, Z, R1, R2, I1, I2]
    grind
  omega

theorem norm_coe (x : Zeta5) : (norm x : Int) = normInt x :=
  Int.toNat_of_nonneg (normInt_nonneg x)

theorem normInt_eq_zero (x : Zeta5) : normInt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hid := S2x_sq_identity x
    rw [h] at hid
    -- `S2x x ^ 2 = 20 * Cdiffx x ^ 2`, i.e., `S2^2 = 5 * (2*D)^2`!
    -- Irrationality of `sqrt 5` (same 10-line descent mod 5 or directly `S2x x = 0`)!
    have hS0 : S2x x = 0 := by
      -- Prove `a^2 = 5 * b^2 ⇒ a = 0` directly by well-founded descent on `a.natAbs`:
      have hsqrt5 : ∀ (M : Nat) (a b : Int), a.natAbs ≤ M → a * a = 5 * (b * b) → a = 0 := by
        intro M
        induction M with
        | zero => intro a _ hM _; omega
        | succ M ih =>
          intro a b hM hab
          by_cases ha0 : a = 0
          · exact ha0
          · have h5a : a % 5 = 0 := by
              have hm : (a * a) % 5 = ((a % 5) * (a % 5)) % 5 := by rw [Int.mul_emod]
              have hr : (5 * (b * b)) % 5 = 0 := by omega
              rw [hab, hr] at hm
              have hcases : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
              rcases hcases with h5 | h5 | h5 | h5 | h5 <;> simp [h5] at hm <;> omega
            let a' := a / 5
            have ha_eq : a = 5 * a' := by omega
            have hb_sq : b * b = 5 * (a' * a') := by rw [ha_eq] at hab; grind
            have h5b : b % 5 = 0 := by
              have hm : (b * b) % 5 = ((b % 5) * (b % 5)) % 5 := by rw [Int.mul_emod]
              have hr : (5 * (a' * a')) % 5 = 0 := by omega
              rw [hb_sq, hr] at hm
              have hcases : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
              rcases hcases with h5 | h5 | h5 | h5 | h5 <;> simp [h5] at hm <;> omega
            let b' := b / 5
            have hb_eq : b = 5 * b' := by omega
            have hab' : a' * a' = 5 * (b' * b') := by rw [hb_eq] at hb_sq; grind
            have ha'0 := ih a' b' (by omega) hab'
            omega
      exact hsqrt5 (S2x x).natAbs (S2x x) (2 * Cdiffx x) (Nat.le_refl _) (by grind)
    unfold S2x S2 at hS0
    have h04 := sq_nonneg (x.c0 - 0); have h14 := sq_nonneg (x.c1 - 0)
    have h24 := sq_nonneg (x.c2 - 0); have h34 := sq_nonneg (x.c3 - 0)
    have h01 := sq_nonneg (x.c0 - x.c1); have h02 := sq_nonneg (x.c0 - x.c2); have h03 := sq_nonneg (x.c0 - x.c3)
    have h12 := sq_nonneg (x.c1 - x.c2); have h13 := sq_nonneg (x.c1 - x.c3); have h23 := sq_nonneg (x.c2 - x.c3)
    have hc0 : x.c0 = 0 := sq_eq_zero (by have h' : (x.c0 - 0) * (x.c0 - 0) = x.c0 * x.c0 := by grind
                                          omega)
    have hc1 : x.c1 = 0 := sq_eq_zero (by have h' : (x.c1 - 0) * (x.c1 - 0) = x.c1 * x.c1 := by grind
                                          omega)
    have hc2 : x.c2 = 0 := sq_eq_zero (by have h' : (x.c2 - 0) * (x.c2 - 0) = x.c2 * x.c2 := by grind
                                          omega)
    have hc3 : x.c3 = 0 := sq_eq_zero (by have h' : (x.c3 - 0) * (x.c3 - 0) = x.c3 * x.c3 := by grind
                                          omega)
    exact ext hc0 hc1 hc2 hc3
  · rintro rfl; rfl

-- ============================================================================
-- SECTION 3: 5-SHIFT CYCLIC-GAP EUCLIDEAN DIVISION & `NormEuclidean Zeta5`
-- ============================================================================

/-- Convex quadratic bound: for `0 ≤ x ≤ M`, `4*x^2 - 2*B*x + C ≤ max C (4*M^2 - 2*B*M + C)`. -/
private theorem quad_le_endpoints {x M B C : Int} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    4 * x * x - 2 * B * x + C ≤ C ∨ 4 * x * x - 2 * B * x + C ≤ 4 * M * M - 2 * B * M + C := by
  by_cases hM0 : M = 0
  · left; have : x = 0 := by omega
    rw [this]; grind
  · have hMpos : M > 0 := by omega
    have hgap : (M - x) * C + x * (4 * M * M - 2 * B * M + C) - M * (4 * x * x - 2 * B * x + C) =
        4 * x * (M - x) * M := by grind
    have hnn : 0 ≤ 4 * x * (M - x) * M := by
      have h1 : 0 ≤ x * (M - x) := Int.mul_nonneg hx0 (by omega)
      have h2 : 0 ≤ (x * (M - x)) * M := Int.mul_nonneg h1 (by omega)
      grind
    by_cases hC : C ≤ 4 * M * M - 2 * B * M + C
    · right
      have h1 : (M - x) * C ≤ (M - x) * (4 * M * M - 2 * B * M + C) :=
        Int.mul_le_mul_of_nonneg_left hC (by omega)
      have h2 : M * (4 * x * x - 2 * B * x + C) ≤ M * (4 * M * M - 2 * B * M + C) := by grind
      exact Int.le_of_mul_le_mul_left h2 hMpos
    · left
      have h1 : x * (4 * M * M - 2 * B * M + C) ≤ x * C :=
        Int.mul_le_mul_of_nonneg_left (by omega) hx0
      have h2 : M * (4 * x * x - 2 * B * x + C) ≤ M * C := by grind
      exact Int.le_of_mul_le_mul_left h2 hMpos

private theorem S2_var0 (x r1 r2 r3 r4 : Int) :
    S2 x r1 r2 r3 r4 = 4 * x * x - 2 * (r1 + r2 + r3 + r4) * x + S2 0 r1 r2 r3 r4 := by
  unfold S2; grind

private theorem S2_perm01 (a b c d e : Int) : S2 a b c d e = S2 b a c d e := by unfold S2; grind
private theorem S2_perm02 (a b c d e : Int) : S2 a b c d e = S2 c b a d e := by unfold S2; grind
private theorem S2_perm03 (a b c d e : Int) : S2 a b c d e = S2 d b c a e := by unfold S2; grind
private theorem S2_perm04 (a b c d e : Int) : S2 a b c d e = S2 e b c d a := by unfold S2; grind

private theorem S2_step0 {x r1 r2 r3 r4 M : Int} (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (h0 : S2 0 r1 r2 r3 r4 ≤ 6 * (M * M)) (hM : S2 M r1 r2 r3 r4 ≤ 6 * (M * M)) :
    S2 x r1 r2 r3 r4 ≤ 6 * (M * M) := by
  rw [S2_var0]
  rw [S2_var0 M] at hM
  rcases quad_le_endpoints (B := r1 + r2 + r3 + r4) (C := S2 0 r1 r2 r3 r4) hx0 hxM with h | h <;> omega

/-- **Convex Maximum Bound on `[0, M]^5`**:
    For ANY five integers `0 ≤ r0, r1, r2, r3, r4 ≤ M`, `S2 r0 r1 r2 r3 r4 ≤ 6 * M^2`! -/
theorem S2_le_6_M2 {r0 r1 r2 r3 r4 M : Int}
    (h0 : 0 ≤ r0 ∧ r0 ≤ M) (h1 : 0 ≤ r1 ∧ r1 ≤ M) (h2 : 0 ≤ r2 ∧ r2 ≤ M)
    (h3 : 0 ≤ r3 ∧ r3 ≤ M) (h4 : 0 ≤ r4 ∧ r4 ≤ M) :
    S2 r0 r1 r2 r3 r4 ≤ 6 * (M * M) := by
  have hM2 : 0 ≤ M * M := sq_nonneg M
  have hc0 : ∀ a b c d e : Int,
      (a = 0 ∨ a = M) → (b = 0 ∨ b = M) → (c = 0 ∨ c = M) → (d = 0 ∨ d = M) → (e = 0 ∨ e = M) →
      S2 a b c d e ≤ 6 * (M * M) := by
    intro a b c d e ha hb hc hd he
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases he with rfl | rfl <;> (unfold S2; grind)
  have hc1 : ∀ a b c d e : Int,
      (a = 0 ∨ a = M) → (b = 0 ∨ b = M) → (c = 0 ∨ c = M) → (d = 0 ∨ d = M) → (0 ≤ e ∧ e ≤ M) →
      S2 a b c d e ≤ 6 * (M * M) := by
    intro a b c d e ha hb hc hd he
    rw [S2_perm04]; apply S2_step0 he.1 he.2
    · rw [S2_perm04]; exact hc0 a b c d 0 ha hb hc hd (Or.inl rfl)
    · rw [S2_perm04]; exact hc0 a b c d M ha hb hc hd (Or.inr rfl)
  have hc2 : ∀ a b c d e : Int,
      (a = 0 ∨ a = M) → (b = 0 ∨ b = M) → (c = 0 ∨ c = M) → (0 ≤ d ∧ d ≤ M) → (0 ≤ e ∧ e ≤ M) →
      S2 a b c d e ≤ 6 * (M * M) := by
    intro a b c d e ha hb hc hd he
    rw [S2_perm03]; apply S2_step0 hd.1 hd.2
    · rw [S2_perm03]; exact hc1 a b c 0 e ha hb hc (Or.inl rfl) he
    · rw [S2_perm03]; exact hc1 a b c M e ha hb hc (Or.inr rfl) he
  have hc3 : ∀ a b c d e : Int,
      (a = 0 ∨ a = M) → (b = 0 ∨ b = M) → (0 ≤ c ∧ c ≤ M) → (0 ≤ d ∧ d ≤ M) → (0 ≤ e ∧ e ≤ M) →
      S2 a b c d e ≤ 6 * (M * M) := by
    intro a b c d e ha hb hc hd he
    rw [S2_perm02]; apply S2_step0 hc.1 hc.2
    · rw [S2_perm02]; exact hc2 a b 0 d e ha hb (Or.inl rfl) hd he
    · rw [S2_perm02]; exact hc2 a b M d e ha hb (Or.inr rfl) hd he
  have hc4 : ∀ a b c d e : Int,
      (a = 0 ∨ a = M) → (0 ≤ b ∧ b ≤ M) → (0 ≤ c ∧ c ≤ M) → (0 ≤ d ∧ d ≤ M) → (0 ≤ e ∧ e ≤ M) →
      S2 a b c d e ≤ 6 * (M * M) := by
    intro a b c d e ha hb hc hd he
    rw [S2_perm01]; apply S2_step0 hb.1 hb.2
    · rw [S2_perm01]; exact hc3 a 0 c d e ha (Or.inl rfl) hc hd he
    · rw [S2_perm01]; exact hc3 a M c d e ha (Or.inr rfl) hc hd he
  apply S2_step0 h0.1 h0.2
  · exact hc4 0 r1 r2 r3 r4 (Or.inl rfl) h1 h2 h3 h4
  · exact hc4 M r1 r2 r3 r4 (Or.inr rfl) h1 h2 h3 h4

-- Tiny insertion sort on `List Int` for the 5-element cyclic gap pigeonhole lemma:
private def insInt (a : Int) : List Int → List Int
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insInt a bs

private def sortInt : List Int → List Int
  | [] => []
  | a :: as => insInt a (sortInt as)

private def isSortedInt : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ isSortedInt (b :: rest)

private theorem mem_insInt (a x : Int) : ∀ l : List Int, x ∈ insInt a l ↔ x = a ∨ x ∈ l
  | [] => by simp [insInt]
  | b :: bs => by
    simp only [insInt]
    split
    · simp
    · simp [mem_insInt a x bs, or_left_comm]

private theorem mem_sortInt (x : Int) : ∀ l : List Int, x ∈ sortInt l ↔ x ∈ l
  | [] => by simp [sortInt]
  | a :: as => by simp [sortInt, mem_insInt, mem_sortInt x as]

private theorem length_insInt (a : Int) : ∀ l : List Int, (insInt a l).length = l.length + 1
  | [] => rfl
  | b :: bs => by simp only [insInt]; split <;> simp [length_insInt a bs]

private theorem length_sortInt : ∀ l : List Int, (sortInt l).length = l.length
  | [] => rfl
  | a :: as => by simp [sortInt, length_insInt, length_sortInt as]

private theorem sorted_insInt (a : Int) : ∀ l : List Int, isSortedInt l → isSortedInt (insInt a l)
  | [], _ => trivial
  | [b], _ => by
    simp only [insInt]; split
    · exact ⟨by assumption, trivial⟩
    · exact ⟨by omega, trivial⟩
  | b :: c :: rest, ⟨hbc, hrest⟩ => by
    simp only [insInt]; split
    · exact ⟨by assumption, hbc, hrest⟩
    · cases h : insInt a (c :: rest) with
      | nil => have := length_insInt a (c :: rest); rw [h] at this; simp at this
      | cons y ys =>
        have hys : isSortedInt (y :: ys) := by rw [← h]; exact sorted_insInt a (c :: rest) hrest
        have hy_mem : y ∈ insInt a (c :: rest) := by rw [h]; exact List.mem_cons_self
        have hy_cases := (mem_insInt a y (c :: rest)).mp hy_mem
        have hby : b ≤ y := by
          rcases hy_cases with rfl | hmem
          · omega
          · cases hmem with
            | head => exact hbc
            | tail _ hm =>
              -- `y ∈ rest` and `c :: rest` is sorted, so `c ≤ y`!
              have hle : ∀ (z : Int) (t : List Int), isSortedInt (z :: t) → ∀ w ∈ t, z ≤ w := by
                intro z t; induction t generalizing z with
                | nil => intro _ _ hw; cases hw
                | cons u us ih =>
                  intro ⟨hzu, hus⟩ w hw
                  cases hw with
                  | head => exact hzu
                  | tail _ hwu => exact Int.le_trans hzu (ih u hus w hwu)
              exact Int.le_trans hbc (hle c rest hrest y hm)
        show isSortedInt (b :: insInt a (c :: rest))
        rw [h]
        exact ⟨hby, hys⟩

private theorem sorted_sortInt : ∀ l : List Int, isSortedInt (sortInt l)
  | [] => trivial
  | a :: as => sorted_insInt a (sortInt as) (sorted_sortInt as)

/-- Helper: cyclic residue `(u - v) % d` for `0 ≤ u, v < d`. -/
private theorem cyclic_mod_le {u v d B : Int} (_hd : d > 0) (hu0 : 0 ≤ u) (hud : u < d)
    (hv0 : 0 ≤ v) (hvd : v < d)
    (hcase : (v ≤ u ∧ u - v ≤ B) ∨ (u < v ∧ u - v + d ≤ B)) :
    (u - v) % d ≤ B := by
  rcases hcase with ⟨hle, hB⟩ | ⟨hlt, hB⟩
  · have hm : (u - v) % d = u - v := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · have hadd : (u - v) % d = (u - v + d) % d := by
      have : u - v + d = (u - v) + 1 * d := by omega
      rw [this, Int.add_mul_emod_self_right]
    rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
    exact hB

/-- **5-Element Cyclic-Gap Pigeonhole Lemma**:
    For ANY five residues `u0, u1, u2, u3, u4 ∈ [0, d - 1]` (`d > 0`), at least one
    shift `vk ∈ {u0, u1, u2, u3, u4}` makes ALL five `(u_j - vk) % d ≤ 4*d/5`! -/
theorem exists_good_cyclic_shift {u0 u1 u2 u3 u4 d : Int} (hd : d > 0)
    (h0 : 0 ≤ u0 ∧ u0 < d) (h1 : 0 ≤ u1 ∧ u1 < d) (h2 : 0 ≤ u2 ∧ u2 < d)
    (h3 : 0 ≤ u3 ∧ u3 < d) (h4 : 0 ≤ u4 ∧ u4 < d) :
    ∃ vk : Int, (vk = u0 ∨ vk = u1 ∨ vk = u2 ∨ vk = u3 ∨ vk = u4) ∧
      5 * ((u0 - vk) % d) ≤ 4 * d ∧ 5 * ((u1 - vk) % d) ≤ 4 * d ∧
      5 * ((u2 - vk) % d) ≤ 4 * d ∧ 5 * ((u3 - vk) % d) ≤ 4 * d ∧
      5 * ((u4 - vk) % d) ≤ 4 * d := by
  let L := [u0, u1, u2, u3, u4]
  let S := sortInt L
  have hlen : S.length = 5 := length_sortInt L
  have hsort : isSortedInt S := sorted_sortInt L
  cases hS : S with
  | nil => rw [hS] at hlen; simp at hlen
  | cons v0 t1 => cases t1 with
    | nil => rw [hS] at hlen; simp at hlen
    | cons v1 t2 => cases t2 with
      | nil => rw [hS] at hlen; simp at hlen
      | cons v2 t3 => cases t3 with
        | nil => rw [hS] at hlen; simp at hlen
        | cons v3 t4 => cases t4 with
          | nil => rw [hS] at hlen; simp at hlen
          | cons v4 t5 => cases t5 with
            | cons _ _ => rw [hS] at hlen; simp at hlen
            | nil =>
              rw [hS] at hsort
              rcases hsort with ⟨hv01, hv12, hv23, hv34, _⟩
              have hmem_iff : ∀ x : Int, (x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4) ↔
                  (x = u0 ∨ x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4) := by
                intro x
                have hm : x ∈ S ↔ x ∈ L := mem_sortInt x L
                rw [hS] at hm
                simpa [L] using hm
              have hv_bd : ∀ x : Int, (x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4) → 0 ≤ x ∧ x < d := by
                intro x hx
                rcases (hmem_iff x).mp hx with rfl | rfl | rfl | rfl | rfl <;> assumption
              have hv0_bd := hv_bd v0 (Or.inl rfl)
              have hv4_bd := hv_bd v4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              -- Pigeonhole on the 5 cyclic gaps summing to d:
              have hgap : 5 * (v1 - v0) ≥ d ∨ 5 * (v2 - v1) ≥ d ∨ 5 * (v3 - v2) ≥ d ∨
                          5 * (v4 - v3) ≥ d ∨ 5 * (v0 + d - v4) ≥ d := by omega
              -- Helper: given `vk` and gap `g` with `5*g ≥ d`, if every `v_i` has `(v_i - vk) % d ≤ d - g`, done!
              have finish : ∀ (vk g : Int),
                  (vk = v0 ∨ vk = v1 ∨ vk = v2 ∨ vk = v3 ∨ vk = v4) → 5 * g ≥ d →
                  (∀ x : Int, (x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4) →
                    (vk ≤ x ∧ x - vk ≤ d - g) ∨ (x < vk ∧ x - vk + d ≤ d - g)) →
                  ∃ vk' : Int, (vk' = u0 ∨ vk' = u1 ∨ vk' = u2 ∨ vk' = u3 ∨ vk' = u4) ∧
                    5 * ((u0 - vk') % d) ≤ 4 * d ∧ 5 * ((u1 - vk') % d) ≤ 4 * d ∧
                    5 * ((u2 - vk') % d) ≤ 4 * d ∧ 5 * ((u3 - vk') % d) ≤ 4 * d ∧
                    5 * ((u4 - vk') % d) ≤ 4 * d := by
                intro vk g hvk hg hall
                have hvk_bd := hv_bd vk hvk
                have hfor : ∀ u : Int, (u = u0 ∨ u = u1 ∨ u = u2 ∨ u = u3 ∨ u = u4) →
                    5 * ((u - vk) % d) ≤ 4 * d := by
                  intro u hu
                  have hu_v := (hmem_iff u).mpr hu
                  have hu_bd := hv_bd u hu_v
                  have hle := cyclic_mod_le hd hu_bd.1 hu_bd.2 hvk_bd.1 hvk_bd.2 (hall u hu_v)
                  omega
                exact ⟨vk, (hmem_iff vk).mp hvk,
                  hfor u0 (Or.inl rfl), hfor u1 (Or.inr (Or.inl rfl)),
                  hfor u2 (Or.inr (Or.inr (Or.inl rfl))),
                  hfor u3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
                  hfor u4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
              rcases hgap with hg | hg | hg | hg | hg
              · exact finish v1 (v1 - v0) (Or.inr (Or.inl rfl)) hg fun x hx => by
                  rcases hx with rfl | rfl | rfl | rfl | rfl
                  · by_cases hlt : x < v1
                    · right; omega
                    · left; omega
                  · left; omega
                  · left; omega
                  · left; omega
                  · left; omega
              · exact finish v2 (v2 - v1) (Or.inr (Or.inr (Or.inl rfl))) hg fun x hx => by
                  rcases hx with rfl | rfl | rfl | rfl | rfl
                  · by_cases hlt : x < v2
                    · right; omega
                    · left; omega
                  · by_cases hlt : x < v2
                    · right; omega
                    · left; omega
                  · left; omega
                  · left; omega
                  · left; omega
              · exact finish v3 (v3 - v2) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hg fun x hx => by
                  rcases hx with rfl | rfl | rfl | rfl | rfl
                  · by_cases hlt : x < v3
                    · right; omega
                    · left; omega
                  · by_cases hlt : x < v3
                    · right; omega
                    · left; omega
                  · by_cases hlt : x < v3
                    · right; omega
                    · left; omega
                  · left; omega
                  · left; omega
              · exact finish v4 (v4 - v3) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hg fun x hx => by
                  rcases hx with rfl | rfl | rfl | rfl | rfl
                  · by_cases hlt : x < v4
                    · right; omega
                    · left; omega
                  · by_cases hlt : x < v4
                    · right; omega
                    · left; omega
                  · by_cases hlt : x < v4
                    · right; omega
                    · left; omega
                  · by_cases hlt : x < v4
                    · right; omega
                    · left; omega
                  · left; omega
              · exact finish v0 (v0 + d - v4) (Or.inl rfl) hg fun x hx => by
                  rcases hx with rfl | rfl | rfl | rfl | rfl <;> (left; omega)

private def isGoodShift (p : Zeta5) (d vk : Int) : Bool :=
  decide (5 * ((p.c0 - vk) % d) ≤ 4 * d ∧ 5 * ((p.c1 - vk) % d) ≤ 4 * d ∧
          5 * ((p.c2 - vk) % d) ≤ 4 * d ∧ 5 * ((p.c3 - vk) % d) ≤ 4 * d ∧
          5 * ((0 - vk) % d) ≤ 4 * d)

private def pickShift (p : Zeta5) (d : Int) : Int :=
  if isGoodShift p d (p.c0 % d) then p.c0 % d
  else if isGoodShift p d (p.c1 % d) then p.c1 % d
  else if isGoodShift p d (p.c2 % d) then p.c2 % d
  else if isGoodShift p d (p.c3 % d) then p.c3 % d
  else 0

def ediv (x y : Zeta5) : Zeta5 :=
  let d := normInt y
  if d ≤ 0 then 0
  else
    let p := x * cofactor y
    let vk := pickShift p d
    let q0 := (p.c0 - vk) / d
    let q1 := (p.c1 - vk) / d
    let q2 := (p.c2 - vk) / d
    let q3 := (p.c3 - vk) / d
    let q4 := (0 - vk) / d
    ⟨q0 - q4, q1 - q4, q2 - q4, q3 - q4⟩

def emod (x y : Zeta5) : Zeta5 := x - ediv x y * y

private theorem sub_mod_eq (a vk d : Int) : (a - vk) % d = ((a % d) - vk) % d := by
  have h1 : a = d * (a / d) + a % d := (Int.mul_ediv_add_emod a d).symm
  have h2 : a - vk = (a % d - vk) + (a / d) * d := by grind
  rw [h2, Int.add_mul_emod_self_right]

theorem norm_emod_lt_z5 (x y : Zeta5) (hy : y ≠ 0) : norm (emod x y) < norm y := by
  have hd_pos : normInt y > 0 := by
    have hnn := normInt_nonneg y
    have hne : normInt y ≠ 0 := fun h0 => hy ((normInt_eq_zero y).mp h0)
    omega
  let d := normInt y
  let p := x * cofactor y
  let vk := pickShift p d
  -- Show `pickShift p d` satisfies the 4*d/5 bound on all 5 coordinates:
  have hgood : 5 * ((p.c0 - vk) % d) ≤ 4 * d ∧ 5 * ((p.c1 - vk) % d) ≤ 4 * d ∧
               5 * ((p.c2 - vk) % d) ≤ 4 * d ∧ 5 * ((p.c3 - vk) % d) ≤ 4 * d ∧
               5 * ((0 - vk) % d) ≤ 4 * d := by
    have hex := exists_good_cyclic_shift hd_pos
      ⟨Int.emod_nonneg p.c0 (by omega), Int.emod_lt_of_pos p.c0 hd_pos⟩
      ⟨Int.emod_nonneg p.c1 (by omega), Int.emod_lt_of_pos p.c1 hd_pos⟩
      ⟨Int.emod_nonneg p.c2 (by omega), Int.emod_lt_of_pos p.c2 hd_pos⟩
      ⟨Int.emod_nonneg p.c3 (by omega), Int.emod_lt_of_pos p.c3 hd_pos⟩
      ⟨Int.le_refl 0, hd_pos⟩
    have hgood_of : ∀ v : Int,
        5 * ((p.c0 % d - v) % d) ≤ 4 * d ∧ 5 * ((p.c1 % d - v) % d) ≤ 4 * d ∧
        5 * ((p.c2 % d - v) % d) ≤ 4 * d ∧ 5 * ((p.c3 % d - v) % d) ≤ 4 * d ∧
        5 * ((0 - v) % d) ≤ 4 * d → isGoodShift p d v = true := by
      intro v hv
      unfold isGoodShift
      rw [sub_mod_eq p.c0 v d, sub_mod_eq p.c1 v d, sub_mod_eq p.c2 v d, sub_mod_eq p.c3 v d]
      exact decide_eq_true hv
    have hpick : isGoodShift p d vk = true := by
      show isGoodShift p d (pickShift p d) = true
      unfold pickShift
      by_cases h0 : isGoodShift p d (p.c0 % d) = true
      · simp [h0]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : isGoodShift p d (p.c1 % d) = true
        · simp [h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : isGoodShift p d (p.c2 % d) = true
          · simp [h2]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : isGoodShift p d (p.c3 % d) = true
            · simp [h3]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              rcases hex with ⟨v, hv_mem, hv_bd⟩
              have hv_true := hgood_of v hv_bd
              rcases hv_mem with rfl | rfl | rfl | rfl | rfl
              · exact absurd hv_true h0
              · exact absurd hv_true h1
              · exact absurd hv_true h2
              · exact absurd hv_true h3
              · exact hv_true
    unfold isGoodShift at hpick
    exact of_decide_eq_true hpick
  -- Express `emod x y * cofactor y` as `⟨r0 - r4, r1 - r4, r2 - r4, r3 - r4⟩`:
  let r0 := (p.c0 - vk) % d
  let r1 := (p.c1 - vk) % d
  let r2 := (p.c2 - vk) % d
  let r3 := (p.c3 - vk) % d
  let r4 := (0 - vk) % d
  let q := ediv x y
  have hq_def : q = ⟨(p.c0 - vk) / d - (0 - vk) / d, (p.c1 - vk) / d - (0 - vk) / d,
                     (p.c2 - vk) / d - (0 - vk) / d, (p.c3 - vk) / d - (0 - vk) / d⟩ := by
    have hnot : ¬ (d ≤ 0) := by omega
    simp only [q, ediv, d, p, vk, hnot, ↓reduceIte]
  have hmul_cof : emod x y * cofactor y = ⟨r0 - r4, r1 - r4, r2 - r4, r3 - r4⟩ := by
    have h1 : emod x y * cofactor y = x * cofactor y - q * (y * cofactor y) := by
      unfold emod
      have hsub : ∀ a b c : Zeta5, (a - b) * c = a * c - b * c := fun a b c => by
        apply ext <;> simp only [HSub.hSub, Sub.sub, sub, HMul.hMul, Mul.mul, mul] <;> grind
      rw [hsub, mul_assoc_z5]
    rw [h1, mul_cofactor y, hq_def, mul_ofInt]
    have hdiv0 := Int.mul_ediv_add_emod (p.c0 - vk) d
    have hdiv1 := Int.mul_ediv_add_emod (p.c1 - vk) d
    have hdiv2 := Int.mul_ediv_add_emod (p.c2 - vk) d
    have hdiv3 := Int.mul_ediv_add_emod (p.c3 - vk) d
    have hdiv4 := Int.mul_ediv_add_emod (0 - vk) d
    apply ext
    · show p.c0 - (((p.c0 - vk) / d - (0 - vk) / d) * d) = r0 - r4; grind
    · show p.c1 - (((p.c1 - vk) / d - (0 - vk) / d) * d) = r1 - r4; grind
    · show p.c2 - (((p.c2 - vk) / d - (0 - vk) / d) * d) = r2 - r4; grind
    · show p.c3 - (((p.c3 - vk) / d - (0 - vk) / d) * d) = r3 - r4; grind
  -- Apply `S2_le_6_M2` with `M = max r0 (max r1 (max r2 (max r3 r4)))` satisfying `5*M ≤ 4*d`!
  let M := max r0 (max r1 (max r2 (max r3 r4)))
  have hr0_nn : 0 ≤ r0 := Int.emod_nonneg _ (by omega)
  have hr1_nn : 0 ≤ r1 := Int.emod_nonneg _ (by omega)
  have hr2_nn : 0 ≤ r2 := Int.emod_nonneg _ (by omega)
  have hr3_nn : 0 ≤ r3 := Int.emod_nonneg _ (by omega)
  have hr4_nn : 0 ≤ r4 := Int.emod_nonneg _ (by omega)
  have h5M : 5 * M ≤ 4 * d := by omega
  have hS2_le : S2 r0 r1 r2 r3 r4 ≤ 6 * (M * M) :=
    S2_le_6_M2 ⟨hr0_nn, by omega⟩ ⟨hr1_nn, by omega⟩ ⟨hr2_nn, by omega⟩ ⟨hr3_nn, by omega⟩ ⟨hr4_nn, by omega⟩
  have hS2_lt : S2 r0 r1 r2 r3 r4 < 4 * (d * d) := by
    have hMnn : 0 ≤ M := by omega
    have h25M2 : 25 * (M * M) ≤ 16 * (d * d) := by
      have hm := Int.mul_le_mul h5M h5M (by omega) (by omega)
      grind
    have hd2_pos : d * d > 0 := Int.mul_pos hd_pos hd_pos
    omega
  have hS2_nn : 0 ≤ S2 r0 r1 r2 r3 r4 := S2_nonneg r0 r1 r2 r3 r4
  have hN_lt : normInt ⟨r0 - r4, r1 - r4, r2 - r4, r3 - r4⟩ < (d * d) * (d * d) := by
    have hid := S2_sq_eq_16_norm_add_20_diff_sq r0 r1 r2 r3 r4
    have hsq_nn := sq_nonneg (C1 r0 r1 r2 r3 r4 - C2 r0 r1 r2 r3 r4)
    have hS2_sq : S2 r0 r1 r2 r3 r4 * S2 r0 r1 r2 r3 r4 < (4 * (d * d)) * (4 * (d * d)) := by
      have h1 := Int.mul_lt_mul_of_pos_left hS2_lt (by have := Int.mul_pos hd_pos hd_pos; omega : 0 < 4 * (d * d))
      have h2 := Int.mul_le_mul_of_nonneg_right (by omega : S2 r0 r1 r2 r3 r4 ≤ 4 * (d * d)) hS2_nn
      omega
    grind
  -- Relate `normInt (emod x y * cofactor y)` to `normInt (emod x y) * d^3`:
  have hcof_norm : normInt (cofactor y) = d * d * d := by
    unfold cofactor
    rw [normInt_mul, normInt_mul, normInt_gal2, normInt_gal3, normInt_gal4]; grind
  have hrem_mul : normInt (emod x y) * (d * d * d) = normInt ⟨r0 - r4, r1 - r4, r2 - r4, r3 - r4⟩ := by
    rw [← hmul_cof, normInt_mul, hcof_norm]
  have hd3_pos : d * d * d > 0 := Int.mul_pos (Int.mul_pos hd_pos hd_pos) hd_pos
  have hrem_lt : normInt (emod x y) < d := by
    by_cases hge : normInt (emod x y) ≥ d
    · exfalso
      have h1 : d * (d * d * d) ≤ normInt (emod x y) * (d * d * d) :=
        Int.mul_le_mul_of_nonneg_right hge (by omega)
      grind
    · omega
  have hc1 := norm_coe (emod x y); have hc2 := norm_coe y
  omega

/-- Complete ZERO-AXIOM `NormEuclidean` instance for `Z[zeta_5]`! -/
instance : NormEuclidean Zeta5 where
  norm := norm
  ediv := ediv
  emod := emod
  add_comm := add_comm_z5
  add_assoc := add_assoc_z5
  zero_add := zero_add_z5
  add_neg_cancel := add_neg_cancel_z5
  sub_eq_add_neg := sub_eq_add_neg_z5
  mul_comm := mul_comm_z5
  mul_assoc := mul_assoc_z5
  one_mul := one_mul_z5
  left_distrib := left_distrib_z5
  norm_zero := rfl
  norm_one := rfl
  norm_mul x y := by
    have h1 := norm_coe (x * y); have h2 := norm_coe x; have h3 := norm_coe y
    have h4 := normInt_mul x y; grind
  norm_eq_zero x := by
    have h1 := norm_coe x; rw [← normInt_eq_zero]; omega
  unit_inv u hu := by
    refine ⟨cofactor u, ?_⟩
    rw [mul_cofactor]
    have h1 : normInt u = 1 := by have := norm_coe u; omega
    rw [h1]; rfl
  ediv_add_emod x y _ :=
    ext (by show x.c0 = (ediv x y * y).c0 + (x.c0 - (ediv x y * y).c0); omega)
        (by show x.c1 = (ediv x y * y).c1 + (x.c1 - (ediv x y * y).c1); omega)
        (by show x.c2 = (ediv x y * y).c2 + (x.c2 - (ediv x y * y).c2); omega)
        (by show x.c3 = (ediv x y * y).c3 + (x.c3 - (ediv x y * y).c3); omega)
  norm_emod_lt := norm_emod_lt_z5

theorem norm_mul_z5 (x y : Zeta5) : norm (x * y) = norm x * norm y :=
  NormEuclidean.norm_mul x y

theorem norm_pow_z5 (x : Zeta5) (n : Nat) : norm (x ^ n) = norm x ^ n :=
  NormEuclidean.norm_pow x n

-- ============================================================================
-- SECTION 4: NORM MOD 5, IRREDUCIBILITY OF `lam, 2, 3`, AND UNIT GROUP
-- ============================================================================

/-- **Norm mod 5 Theorem**: EVERY element `x : Zeta5` has `norm x % 5 = 0 ∨ norm x % 5 = 1`!
    Immediately forbids norms `2, 3, 4` and proves `2` (`N=16`) and `3` (`N=81`) are irreducible! -/
theorem norm_mod_five (x : Zeta5) : norm x % 5 = 0 ∨ norm x % 5 = 1 := by
  have hid := S2x_sq_identity x
  -- Notice `S2x x = 5*(c0^2+c1^2+c2^2+c3^2) - (c0+c1+c2+c3)^2`, so `S2x x ≡ -s^2 (mod 5)`,
  -- hence `S2x x ^ 2 ≡ s^4 (mod 5)`, and `16 * normInt x ≡ normInt x (mod 5)`!
  let s : Int := x.c0 + x.c1 + x.c2 + x.c3
  have hS_mod : S2x x = 5 * (x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3) - s * s := by
    unfold S2x S2; grind
  have hmod5 : (normInt x - s * s * s * s) % 5 = 0 := by
    have h1 : S2x x * S2x x - s * s * s * s =
        5 * ((x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3) *
             (5 * (x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3) - 2 * (s * s))) := by
      rw [hS_mod]; grind
    have h2 : normInt x - s * s * s * s =
        (S2x x * S2x x - s * s * s * s) - 15 * normInt x - 20 * (Cdiffx x * Cdiffx x) := by grind
    rw [h2, h1]; omega
  have hnc := norm_coe x
  have hsr : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4 := by omega
  have hs4 : (s * s * s * s) % 5 = 0 ∨ (s * s * s * s) % 5 = 1 := by
    let q := s / 5; let r := s % 5
    have hsq : s = 5 * q + r := by omega
    have hexp : s * s * s * s - r * r * r * r =
        5 * (q * (125 * q * q * q + 100 * q * q * r + 30 * q * r * r + 4 * r * r * r)) := by
      rw [hsq]; grind
    have hr4 : (r * r * r * r) % 5 = 0 ∨ (r * r * r * r) % 5 = 1 := by
      rcases hsr with h | h | h | h | h <;> (change r = _ at h; rw [h]; decide)
    omega
  omega

theorem norm_ne_two_three_four (x : Zeta5) : norm x ≠ 2 ∧ norm x ≠ 3 ∧ norm x ≠ 4 := by
  have h := norm_mod_five x; omega

theorem lam_norm : norm lam = 5 := rfl
theorem two_norm : norm (ofInt 2) = 16 := rfl
theorem three_norm : norm (ofInt 3) = 81 := rfl

theorem lam_irreducible : NormEuclidean.Irreducible lam := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 5 = norm d * norm c := by
    have := norm_mul_z5 d c; rw [← hc] at this; exact this
  have hnd_pos : norm d ≥ 1 := by
    by_cases h0 : norm d = 0
    · rw [h0, Nat.zero_mul] at hm; omega
    · omega
  have hnc_pos : norm c ≥ 1 := by
    by_cases h0 : norm c = 0
    · rw [h0, Nat.mul_zero] at hm; omega
    · omega
  have hnd_le : norm d ≤ 5 := by
    have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ hnc_pos; omega
  have h5 := norm_mod_five d
  change norm d = 1 ∨ norm d = 5; omega

private theorem div16_mod5 : ∀ d : Fin 17,
    d.val > 0 → 16 % d.val = 0 → (d.val % 5 = 0 ∨ d.val % 5 = 1) → d.val = 1 ∨ d.val = 16 := by decide

private theorem div81_mod5 : ∀ d : Fin 82,
    d.val > 0 → 81 % d.val = 0 → (d.val % 5 = 0 ∨ d.val % 5 = 1) → d.val = 1 ∨ d.val = 81 := by decide

theorem two_irreducible : NormEuclidean.Irreducible (ofInt 2) := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : norm d * norm c = 16 := by
    have := norm_mul_z5 d c; rw [← hc] at this; exact this.symm
  have hd_pos : norm d > 0 := by
    by_cases h0 : norm d = 0
    · rw [h0, Nat.zero_mul] at hm; omega
    · omega
  have hc_pos : norm c ≥ 1 := by
    by_cases h0 : norm c = 0
    · rw [h0, Nat.mul_zero] at hm; omega
    · omega
  have hd_le : norm d < 17 := by
    have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ hc_pos; omega
  have hmod0 : 16 % norm d = 0 := by rw [← hm]; exact Nat.mul_mod_right (norm d) (norm c)
  exact div16_mod5 ⟨norm d, hd_le⟩ hd_pos hmod0 (norm_mod_five d)

theorem three_irreducible : NormEuclidean.Irreducible (ofInt 3) := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : norm d * norm c = 81 := by
    have := norm_mul_z5 d c; rw [← hc] at this; exact this.symm
  have hd_pos : norm d > 0 := by
    by_cases h0 : norm d = 0
    · rw [h0, Nat.zero_mul] at hm; omega
    · omega
  have hc_pos : norm c ≥ 1 := by
    by_cases h0 : norm c = 0
    · rw [h0, Nat.mul_zero] at hm; omega
    · omega
  have hd_le : norm d < 82 := by
    have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ hc_pos; omega
  have hmod0 : 81 % norm d = 0 := by rw [← hm]; exact Nat.mul_mod_right (norm d) (norm c)
  exact div81_mod5 ⟨norm d, hd_le⟩ hd_pos hmod0 (norm_mod_five d)

-- ============================================================================
-- SECTION 5: KRONECKER'S THEOREM & DIRICHLET UNIT THEOREM IN `Z[zeta_5]`
-- ============================================================================

/-- Powers of `phi` for signed integers `k : Int`: `phiZPow k = phi^k`. -/
def phiZPow (k : Int) : Zeta5 :=
  if k ≥ 0 then phi ^ k.toNat else phiInv ^ (-k).toNat

/-- The 10 roots of unity `±zeta^a` (`a ∈ {0..4}`). -/
def isRootOfUnity (u : Zeta5) : Prop :=
  ∃ a : Nat, a < 5 ∧ (u = zeta ^ a ∨ u = -(zeta ^ a))

theorem phi_mul_phiInv : phi * phiInv = 1 := rfl
theorem phiInv_mul_phi : phiInv * phi = 1 := rfl
theorem norm_phi : norm phi = 1 := rfl
theorem norm_phiInv : norm phiInv = 1 := rfl
theorem norm_zeta : norm zeta = 1 := rfl

theorem phiZPow_add_one (k : Int) : phiZPow (k + 1) = phiZPow k * phi := by
  unfold phiZPow
  by_cases hk : k ≥ 0
  · have hk1 : k + 1 ≥ 0 := by omega
    simp only [hk, hk1, ↓reduceIte]
    have ht : (k + 1).toNat = k.toNat + 1 := by omega
    rw [ht, NormEuclidean.pow_succ]
  · by_cases hk1 : k + 1 ≥ 0
    · have hkm1 : k = -1 := by omega
      subst hkm1; rfl
    · simp only [hk, hk1, ↓reduceIte]
      have ht : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      rw [ht, NormEuclidean.pow_succ, NormEuclidean.mul_assoc, phiInv_mul_phi, NormEuclidean.mul_one]

theorem phiZPow_sub_one (k : Int) : phiZPow (k - 1) = phiZPow k * phiInv := by
  have h := phiZPow_add_one (k - 1)
  have heq : k - 1 + 1 = k := by omega
  rw [heq] at h
  have h1 : phiZPow k * phiInv = phiZPow (k - 1) * phi * phiInv := congrArg (· * phiInv) h
  rw [NormEuclidean.mul_assoc, phi_mul_phiInv, NormEuclidean.mul_one] at h1
  exact h1.symm

/-- **Kronecker's Theorem in `Z[zeta_5]`**:
    If `S2x u = 4` (i.e., `norm u = 1` and `|sigma_1(u)| = |sigma_2(u)| = 1`),
    then `u = ±zeta^a` for some `a < 5`! -/
theorem S2_eq_four_root_of_unity {u : Zeta5} (hS : S2x u = 4) : isRootOfUnity u := by
  let m := min u.c0 (min u.c1 (min u.c2 (min u.c3 0)))
  let t0 := u.c0 - m; let t1 := u.c1 - m; let t2 := u.c2 - m; let t3 := u.c3 - m; let t4 := 0 - m
  have hS_shift : S2 t0 t1 t2 t3 t4 = 4 := by
    have : S2 t0 t1 t2 t3 t4 = S2x u := by unfold S2x S2 t0 t1 t2 t3 t4; grind
    omega
  have ht_nn : 0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 := by omega
  have hmin0 : t0 = 0 ∨ t1 = 0 ∨ t2 = 0 ∨ t3 = 0 ∨ t4 = 0 := by omega
  -- If any `t_i ≥ 2`, then since some `t_j = 0`, `(t_i - t_j)^2 ≥ 4` and the other 3 terms add ≥ 6!
  have hpair_ge2 : ∀ a b c : Int, a ≥ 2 → b = 0 → (a - c) * (a - c) + (c - b) * (c - b) ≥ 2 := by
    intro a b c ha hb; subst hb
    have hsq := sq_nonneg (a - 2 * c)
    have hsq2 : a * a ≥ 4 := by
      have := Int.mul_le_mul ha ha (by omega) (by omega); omega
    have hid : 2 * ((a - c) * (a - c) + (c - 0) * (c - 0)) = a * a + (a - 2 * c) * (a - 2 * c) := by grind
    omega
  have hle1 : ∀ a b c d e : Int, S2 a b c d e = 4 → (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0) →
      0 ≤ a → a ≤ 1 := by
    intro a b c d e hSe hzero ha0
    by_cases ha2 : a ≥ 2
    · exfalso
      have hbc := sq_nonneg (b - c); have hbd := sq_nonneg (b - d); have hbe := sq_nonneg (b - e)
      have hcd := sq_nonneg (c - d); have hce := sq_nonneg (c - e); have hde := sq_nonneg (d - e)
      have hab := sq_nonneg (a - b); have hac := sq_nonneg (a - c); have had := sq_nonneg (a - d); have hae := sq_nonneg (a - e)
      rcases hzero with rfl | rfl | rfl | rfl | rfl
      · omega
      · have h1 := hpair_ge2 a 0 c ha2 rfl
        have h2 := hpair_ge2 a 0 d ha2 rfl
        have h3 := hpair_ge2 a 0 e ha2 rfl
        have ha_sq : (a - 0) * (a - 0) ≥ 4 := by
          have := Int.mul_le_mul ha2 ha2 (by omega) (by omega); grind
        unfold S2 at hSe; grind
      · have h1 := hpair_ge2 a 0 b ha2 rfl; have h2 := hpair_ge2 a 0 d ha2 rfl; have h3 := hpair_ge2 a 0 e ha2 rfl
        have ha_sq : (a - 0) * (a - 0) ≥ 4 := by have := Int.mul_le_mul ha2 ha2 (by omega) (by omega); grind
        unfold S2 at hSe; grind
      · have h1 := hpair_ge2 a 0 b ha2 rfl; have h2 := hpair_ge2 a 0 c ha2 rfl; have h3 := hpair_ge2 a 0 e ha2 rfl
        have ha_sq : (a - 0) * (a - 0) ≥ 4 := by have := Int.mul_le_mul ha2 ha2 (by omega) (by omega); grind
        unfold S2 at hSe; grind
      · have h1 := hpair_ge2 a 0 b ha2 rfl; have h2 := hpair_ge2 a 0 c ha2 rfl; have h3 := hpair_ge2 a 0 d ha2 rfl
        have ha_sq : (a - 0) * (a - 0) ≥ 4 := by have := Int.mul_le_mul ha2 ha2 (by omega) (by omega); grind
        unfold S2 at hSe; grind
    · omega
  have ht0_le : t0 ≤ 1 := hle1 t0 t1 t2 t3 t4 hS_shift hmin0 ht_nn.1
  have ht1_le : t1 ≤ 1 := hle1 t1 t0 t2 t3 t4 (by rw [S2_perm01]; exact hS_shift) (by omega) ht_nn.2.1
  have ht2_le : t2 ≤ 1 := hle1 t2 t1 t0 t3 t4 (by rw [S2_perm02]; exact hS_shift) (by omega) ht_nn.2.2.1
  have ht3_le : t3 ≤ 1 := hle1 t3 t1 t2 t0 t4 (by rw [S2_perm03]; exact hS_shift) (by omega) ht_nn.2.2.2.1
  have ht4_le : t4 ≤ 1 := hle1 t4 t1 t2 t3 t0 (by rw [S2_perm04]; exact hS_shift) (by omega) ht_nn.2.2.2.2
  have hu_eq : u = ⟨t0 - t4, t1 - t4, t2 - t4, t3 - t4⟩ :=
    ext (by show u.c0 = (u.c0 - m) - (0 - m); omega)
        (by show u.c1 = (u.c1 - m) - (0 - m); omega)
        (by show u.c2 = (u.c2 - m) - (0 - m); omega)
        (by show u.c3 = (u.c3 - m) - (0 - m); omega)
  have hb0 : t0 = 0 ∨ t0 = 1 := by omega
  have hb1 : t1 = 0 ∨ t1 = 1 := by omega
  have hb2 : t2 = 0 ∨ t2 = 1 := by omega
  have hb3 : t3 = 0 ∨ t3 = 1 := by omega
  have hb4 : t4 = 0 ∨ t4 = 1 := by omega
  rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
  rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3 <;>
  rcases hb4 with h4 | h4 <;>
  (rw [h0, h1, h2, h3, h4] at hS_shift hu_eq;
   try (unfold S2 at hS_shift; omega))
  -- Exactly the 10 solutions survive, corresponding to `±zeta^a` (`a = 0,1,2,3,4`):
  · exact ⟨4, by omega, Or.inl (by rw [hu_eq]; rfl)⟩
  · exact ⟨3, by omega, Or.inl (by rw [hu_eq]; rfl)⟩
  · exact ⟨2, by omega, Or.inl (by rw [hu_eq]; rfl)⟩
  · exact ⟨1, by omega, Or.inl (by rw [hu_eq]; rfl)⟩
  · exact ⟨0, by omega, Or.inr (by rw [hu_eq]; rfl)⟩
  · exact ⟨0, by omega, Or.inl (by rw [hu_eq]; rfl)⟩
  · exact ⟨1, by omega, Or.inr (by rw [hu_eq]; rfl)⟩
  · exact ⟨2, by omega, Or.inr (by rw [hu_eq]; rfl)⟩
  · exact ⟨3, by omega, Or.inr (by rw [hu_eq]; rfl)⟩
  · exact ⟨4, by omega, Or.inr (by rw [hu_eq]; rfl)⟩

/-- Key identity: for any unit `u`, `w = gal4 u * cofactor u` satisfies `Cdiffx w = 0` and `norm w = 1`!
    Proof: `gal4 u * cofactor u` is `gal4 u / u`, whose `|s1|^2 = |s2|^2 = 1`!
    Directly: `w * gal4 w = 1`! Because `gal4 (gal4 u * cofactor u) = u * gal4 (cofactor u)`,
    and `gal4 (cofactor u) * gal4 u = gal4 (u * cofactor u) = gal4 1 = 1`!
    And ANY element `w` with `w * gal4 w = 1` satisfies `S2x w = 4`!!
    **CHECK THAT!** `(w * gal4 w).c0 = c0^2 + c1^2 + c2^2 + c3^2 - ...` and
    `4 * (w * gal4 w).c0 - 2 * (w * gal4 w).c2 = S2x w`! When `w * gal4 w = ⟨1, 0, 0, 0⟩`, `S2x w = 4 * 1 - 2 * 0 = 4`!! -/
theorem S2x_eq_four_of_mul_gal4_eq_one {w : Zeta5} (hw : w * gal4 w = 1) : S2x w = 4 := by
  have h0 : (w * gal4 w).c0 = 1 := congrArg Zeta5.c0 hw
  have h2 : (w * gal4 w).c2 = 0 := congrArg Zeta5.c2 hw
  simp only [HMul.hMul, Mul.mul, mul, gal4] at h0 h2
  unfold S2x S2; grind

theorem gal4_cofactor_mul_gal4 (u : Zeta5) : gal4 (cofactor u) * gal4 u = gal4 (u * cofactor u) := by
  rw [← gal4_mul, mul_comm_z5]

/-- Real unit Fibonacci descent in `Z[phi]`: every `⟨a, 0, c, c⟩` with `norm = 1` is `±phi^k`! -/
private theorem real_unit_descent :
    ∀ (M : Nat) (a c : Int), a.natAbs + c.natAbs ≤ M →
    norm ⟨a, 0, c, c⟩ = 1 →
    ∃ k : Int, (⟨a, 0, c, c⟩ : Zeta5) = phiZPow k ∨ (⟨a, 0, c, c⟩ : Zeta5) = -phiZPow k
  | 0, a, c, hM, h1 => by
    have ha0 : a = 0 := by omega
    have hc0 : c = 0 := by omega
    subst ha0; subst hc0; exact absurd h1 (by decide)
  | M + 1, a, c, hM, h1 => by
    have hni : normInt ⟨a, 0, c, c⟩ = 1 := by have := norm_coe ⟨a, 0, c, c⟩; omega
    have hquad_sq : (a * a - a * c - c * c) * (a * a - a * c - c * c) = 1 := by
      unfold normInt cofactor at hni
      simp only [HMul.hMul, Mul.mul, mul, gal2, gal3, gal4] at hni
      grind
    have hq : a * a - a * c - c * c = 1 ∨ a * a - a * c - c * c = -1 := natAbs_sq_eq_one hquad_sq
    by_cases hc0 : c = 0
    · subst hc0
      have ha_nn := sq_nonneg a
      have ha1 : a = 1 ∨ a = -1 := natAbs_sq_eq_one (by omega)
      rcases ha1 with rfl | rfl
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
    · by_cases ha0 : a = 0
      · subst ha0
        have hc_nn := sq_nonneg c
        have hc1 : c = 1 ∨ c = -1 := natAbs_sq_eq_one (by omega)
        rcases hc1 with rfl | rfl
        · exact ⟨1, Or.inr rfl⟩
        · exact ⟨1, Or.inl rfl⟩
      · by_cases hsame : (a > 0 ∧ c > 0) ∨ (a < 0 ∧ c < 0)
        · have hmul_eq : (⟨a, 0, c, c⟩ : Zeta5) * phi = ⟨-c, 0, c - a, c - a⟩ := by
            apply ext
            · change (mul ⟨a, 0, c, c⟩ phi).c0 = -c; unfold mul phi; grind
            · change (mul ⟨a, 0, c, c⟩ phi).c1 = 0; unfold mul phi; grind
            · change (mul ⟨a, 0, c, c⟩ phi).c2 = c - a; unfold mul phi; grind
            · change (mul ⟨a, 0, c, c⟩ phi).c3 = c - a; unfold mul phi; grind
          have hnorm' : norm ⟨-c, 0, c - a, c - a⟩ = 1 := by
            rw [← hmul_eq, norm_mul_z5, h1, norm_phi]
          have hlt : (-c).natAbs + (c - a).natAbs ≤ M := by
            rcases hsame with ⟨hap, hcp⟩ | ⟨han, hcn⟩
            · by_cases h2 : c ≥ 2 * a
              · exfalso
                have hc2 : c * c ≥ (2 * a) * (2 * a) := Int.mul_le_mul h2 h2 (by omega) (by omega)
                have hac : a * c ≥ a * (2 * a) := Int.mul_le_mul_of_nonneg_left h2 (by omega)
                have ha2 : a * a ≥ 1 := Int.mul_le_mul (by omega : a ≥ 1) (by omega : a ≥ 1) (by omega) (by omega)
                grind
              · omega
            · by_cases h2 : (-c) ≥ 2 * (-a)
              · exfalso
                have hc2 : (-c) * (-c) ≥ (2 * (-a)) * (2 * (-a)) := Int.mul_le_mul h2 h2 (by omega) (by omega)
                have hac : (-a) * (-c) ≥ (-a) * (2 * (-a)) := Int.mul_le_mul_of_nonneg_left h2 (by omega)
                have ha2 : (-a) * (-a) ≥ 1 := Int.mul_le_mul (by omega : -a ≥ 1) (by omega : -a ≥ 1) (by omega) (by omega)
                grind
              · omega
          rcases real_unit_descent M (-c) (c - a) hlt hnorm' with ⟨k, hk | hk⟩
          · refine ⟨k - 1, Or.inl ?_⟩
            rw [phiZPow_sub_one, ← hk, ← hmul_eq, NormEuclidean.mul_assoc, phi_mul_phiInv, NormEuclidean.mul_one]
          · refine ⟨k - 1, Or.inr ?_⟩
            rw [phiZPow_sub_one, ← NormEuclidean.neg_mul, ← hk, ← hmul_eq, NormEuclidean.mul_assoc, phi_mul_phiInv, NormEuclidean.mul_one]
        · have hmul_eq : (⟨a, 0, c, c⟩ : Zeta5) * phiInv = ⟨-a - c, 0, -a, -a⟩ := by
            apply ext
            · change (mul ⟨a, 0, c, c⟩ phiInv).c0 = -a - c; unfold mul phiInv; grind
            · change (mul ⟨a, 0, c, c⟩ phiInv).c1 = 0; unfold mul phiInv; grind
            · change (mul ⟨a, 0, c, c⟩ phiInv).c2 = -a; unfold mul phiInv; grind
            · change (mul ⟨a, 0, c, c⟩ phiInv).c3 = -a; unfold mul phiInv; grind
          have hnorm' : norm ⟨-a - c, 0, -a, -a⟩ = 1 := by
            rw [← hmul_eq, norm_mul_z5, h1, norm_phiInv]
          have hlt : (-a - c).natAbs + (-a).natAbs ≤ M := by
            have hopp : (a > 0 ∧ c < 0) ∨ (a < 0 ∧ c > 0) := by omega
            rcases hopp with ⟨hap, hcn⟩ | ⟨han, hcp⟩
            · let d := -c
              by_cases h2 : a ≥ 2 * d
              · exfalso
                have ha2 : a * a ≥ (2 * d) * (2 * d) := Int.mul_le_mul h2 h2 (by omega) (by omega)
                have had : a * d ≥ (2 * d) * d := Int.mul_le_mul_of_nonneg_right h2 (by omega)
                have hd2 : d * d ≥ 1 := Int.mul_le_mul (by omega : d ≥ 1) (by omega : d ≥ 1) (by omega) (by omega)
                grind
              · omega
            · let a' := -a
              by_cases h2 : a' ≥ 2 * c
              · exfalso
                have ha2 : a' * a' ≥ (2 * c) * (2 * c) := Int.mul_le_mul h2 h2 (by omega) (by omega)
                have hac : a' * c ≥ (2 * c) * c := Int.mul_le_mul_of_nonneg_right h2 (by omega)
                have hc2 : c * c ≥ 1 := Int.mul_le_mul (by omega : c ≥ 1) (by omega : c ≥ 1) (by omega) (by omega)
                grind
              · omega
          rcases real_unit_descent M (-a - c) (-a) hlt hnorm' with ⟨k, hk | hk⟩
          · refine ⟨k + 1, Or.inl ?_⟩
            rw [phiZPow_add_one, ← hk, ← hmul_eq, NormEuclidean.mul_assoc, phiInv_mul_phi, NormEuclidean.mul_one]
          · refine ⟨k + 1, Or.inr ?_⟩
            rw [phiZPow_add_one, ← NormEuclidean.neg_mul, ← hk, ← hmul_eq, NormEuclidean.mul_assoc, phiInv_mul_phi, NormEuclidean.mul_one]

/-- Helper: `gal4 v = -v` is impossible for any unit `v` (`norm v = 1`), since `gal4 v ≡ v (mod lam)`. -/
private theorem unit_gal4_ne_neg {v : Zeta5} (hv : norm v = 1) (hneg : gal4 v = -v) : False := by
  have h0 : v.c0 - v.c1 = -v.c0 := congrArg Zeta5.c0 hneg
  have h2 : v.c3 - v.c1 = -v.c2 := congrArg Zeta5.c2 hneg
  have h3 : v.c2 - v.c1 = -v.c3 := congrArg Zeta5.c3 hneg
  have hsum : 2 * (v.c0 + v.c1 + v.c2 + v.c3) = 5 * v.c1 := by omega
  have h5s : (v.c0 + v.c1 + v.c2 + v.c3) % 5 = 0 := by omega
  have hid := S2x_sq_identity v
  have hS5 : S2x v % 5 = 0 := by
    let s := v.c0 + v.c1 + v.c2 + v.c3
    let t := s / 5
    have hS : S2x v = 5 * (v.c0 * v.c0 + v.c1 * v.c1 + v.c2 * v.c2 + v.c3 * v.c3 - 5 * (t * t)) := by
      have hsq : s = 5 * t := by omega
      unfold S2x S2; grind
    rw [hS]; omega
  have hni : normInt v = 1 := by have := norm_coe v; omega
  rw [hni] at hid
  let qS := S2x v / 5
  have hSq : S2x v * S2x v = 25 * (qS * qS) := by
    have : S2x v = 5 * qS := by omega
    rw [this]; grind
  rw [hSq] at hid
  omega

/-- **Dirichlet's Unit Theorem in `Z[zeta_5]` (100% ZERO AXIOMS)**:
    EVERY unit `u : Zeta5` (`norm u = 1`) has the form `u = ±zeta^a * phi^k`
    with `a < 5` and `k : Int`! -/
theorem unit_classification {u : Zeta5} (hu : norm u = 1) :
    ∃ (a : Nat) (k : Int), a < 5 ∧
      (u = zeta ^ a * phiZPow k ∨ u = -(zeta ^ a * phiZPow k)) := by
  have hu_inv : u * cofactor u = 1 := by
    rw [mul_cofactor]; have : normInt u = 1 := by have := norm_coe u; omega
    rw [this]; rfl
  let w := gal4 u * cofactor u
  have hw_unit : w * gal4 w = 1 := by
    simp only [w, gal4_mul, gal4_gal4]
    have h1 : (gal4 u * cofactor u) * (u * gal4 (cofactor u)) =
              (u * cofactor u) * (gal4 (cofactor u) * gal4 u) := by
      rw [mul_comm_z5 (gal4 u) (cofactor u),
          mul_interleave (cofactor u) (gal4 u) u (gal4 (cofactor u)),
          mul_comm_z5 (cofactor u) u, mul_comm_z5 (gal4 u) (gal4 (cofactor u))]
    rw [h1, gal4_cofactor_mul_gal4, hu_inv]; rfl
  have hw_root := S2_eq_four_root_of_unity (S2x_eq_four_of_mul_gal4_eq_one hw_unit)
  -- `gal4 u * cofactor u = ±zeta^r`, hence `gal4 u = ±zeta^r * u`!
  rcases hw_root with ⟨r, hr5, hr_eq⟩
  have hgal_u : gal4 u = zeta ^ r * u ∨ gal4 u = -(zeta ^ r * u) := by
    have hmul : w * u = gal4 u := by
      simp only [w, mul_assoc_z5, mul_comm_z5 (cofactor u) u, hu_inv, NormEuclidean.mul_one]
    rcases hr_eq with h | h
    · left; rw [← hmul, h]
    · right; rw [← hmul, h, NormEuclidean.neg_mul]
  -- Pick `s < 5` such that `2*s ≡ r (mod 5)` so `v = zeta^s * u` satisfies `gal4 v = ±v`!
  let s : Nat := (3 * r) % 5
  have hs5 : s < 5 := Nat.mod_lt _ (by omega)
  have hgal_zs : gal4 (zeta ^ s) * zeta ^ r = zeta ^ s := by
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  let v := zeta ^ s * u
  have hv_norm : norm v = 1 := by
    have hz : norm (zeta ^ s) = 1 := by rw [norm_pow_z5, norm_zeta, Nat.one_pow]
    rw [norm_mul_z5, hz, hu]
  have hgal_v : gal4 v = v ∨ gal4 v = -v := by
    simp only [v, gal4_mul]
    rcases hgal_u with h | h
    · left; rw [h, ← mul_assoc_z5, hgal_zs]
    · right; rw [h, NormEuclidean.mul_neg, ← mul_assoc_z5, hgal_zs]
  have hgal_v_eq : gal4 v = v := by
    rcases hgal_v with h | h
    · exact h
    · exact absurd h (unit_gal4_ne_neg hv_norm)
  -- Since `gal4 v = v`, `v.c1 = 0` and `v.c2 = v.c3`, so `v = ⟨v.c0, 0, v.c2, v.c2⟩`!
  have hv1 : v.c1 = 0 := by have := congrArg Zeta5.c1 hgal_v_eq; simp [gal4] at this; omega
  have hv23 : v.c2 = v.c3 := by have := congrArg Zeta5.c2 hgal_v_eq; simp [gal4] at this; omega
  have hv_real : v = ⟨v.c0, 0, v.c2, v.c2⟩ := by apply ext <;> simp [hv1, hv23]
  rw [hv_real] at hv_norm
  rcases real_unit_descent (v.c0.natAbs + v.c2.natAbs) v.c0 v.c2 (Nat.le_refl _) hv_norm with ⟨k, hk⟩
  -- Recover `u = zeta^((5 - s) % 5) * v`:
  let a : Nat := (5 - s) % 5
  have ha5 : a < 5 := Nat.mod_lt _ (by omega)
  have hza_zs : zeta ^ a * zeta ^ s = 1 := by
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hcases with hs | hs | hs | hs | hs <;> (simp only [a, hs]; decide)
  have hu_from_v : u = zeta ^ a * v := by
    simp only [v, ← mul_assoc_z5, hza_zs, one_mul_z5]
  rw [hu_from_v, hv_real]
  rcases hk with h | h
  · exact ⟨a, k, ha5, Or.inl (by rw [h])⟩
  · exact ⟨a, k, ha5, Or.inr (by rw [h, NormEuclidean.mul_neg])⟩

-- ============================================================================
-- SECTION 6: ELEMENTARY `h_min(Q(zeta_5))` & SHARPNESS WITNESS AT `n = 3`
-- ============================================================================

def root10 (idx : Nat) : Zeta5 :=
  let z := zeta ^ (idx % 5)
  if idx < 5 then z else -z

/-- No three 10th roots of unity in `Z[zeta_5]` sum to `0` (pure kernel `decide`!).
    Combined with `norm_ne_two_three_four` and `unit_classification`, this gives the
    elementary proof of `h_min(Q(zeta_5)) = (1/2) log phi`! -/
theorem no_root_of_unity_sum :
    ∀ i j k : Fin 10, root10 i.val + root10 j.val + root10 k.val ≠ 0 := by
  decide

/-- **Sharpness Witness at `n = 3` in `Z[zeta_5]` (by `rfl`!)**:
    `((9 + sqrt 5)/2)^3 + ((9 - sqrt 5)/2)^3 = 6^3`
    where `(9 + sqrt 5)/2 = 4 + phi = ⟨4, 0, -1, -1⟩` and
    `(9 - sqrt 5)/2 = 5 - phi = ⟨5, 0, 1, 1⟩`! -/
theorem sharpness_n3 :
    (⟨4, 0, -1, -1⟩ : Zeta5) ^ 3 + (⟨5, 0, 1, 1⟩ : Zeta5) ^ 3 = (⟨6, 0, 0, 0⟩ : Zeta5) ^ 3 := rfl

-- ============================================================================
-- SECTION 7: COORDINATE `@[simp]` LEMMAS & COMMON RING UTILITIES
-- ============================================================================

@[simp] theorem add_c0 (x y : Zeta5) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : Zeta5) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : Zeta5) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : Zeta5) : (x + y).c3 = x.c3 + y.c3 := rfl

@[simp] theorem sub_c0 (x y : Zeta5) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem sub_c1 (x y : Zeta5) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c2 (x y : Zeta5) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_c3 (x y : Zeta5) : (x - y).c3 = x.c3 - y.c3 := rfl

@[simp] theorem neg_c0 (x : Zeta5) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : Zeta5) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : Zeta5) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_c3 (x : Zeta5) : (-x).c3 = -x.c3 := rfl

@[simp] theorem zero_c0 : (0 : Zeta5).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Zeta5).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Zeta5).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Zeta5).c3 = 0 := rfl

@[simp] theorem one_c0 : (1 : Zeta5).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Zeta5).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Zeta5).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : Zeta5).c3 = 0 := rfl

@[simp] theorem ofInt_c0 (n : Int) : (ofInt n).c0 = n := rfl
@[simp] theorem ofInt_c1 (n : Int) : (ofInt n).c1 = 0 := rfl
@[simp] theorem ofInt_c2 (n : Int) : (ofInt n).c2 = 0 := rfl
@[simp] theorem ofInt_c3 (n : Int) : (ofInt n).c3 = 0 := rfl

theorem sq_eq_mul (a : Zeta5) : a ^ 2 = a * a := by
  rw [NormEuclidean.pow_succ, NormEuclidean.pow_succ, NormEuclidean.pow_zero, NormEuclidean.one_mul]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b :=
  ext rfl rfl rfl rfl

theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b :=
  ext rfl rfl rfl rfl

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a :=
  ext rfl rfl rfl rfl

theorem ofInt_pow (a : Int) : ∀ n : Nat, ofInt a ^ n = ofInt (a ^ n)
  | 0 => by rw [NormEuclidean.pow_zero, Int.pow_zero]; rfl
  | n + 1 => by rw [NormEuclidean.pow_succ, ofInt_pow a n, ofInt_mul, Int.pow_succ]

theorem gal2_ofInt (n : Int) : gal2 (ofInt n) = ofInt n :=
  ext (by show n - 0 = n; omega) rfl rfl rfl

theorem gal3_ofInt (n : Int) : gal3 (ofInt n) = ofInt n :=
  ext (by show n - 0 = n; omega) rfl rfl rfl

theorem gal4_ofInt (n : Int) : gal4 (ofInt n) = ofInt n :=
  ext (by show n - 0 = n; omega) rfl rfl rfl

theorem norm_ofInt (n : Int) : norm (ofInt n) = n.natAbs ^ 4 := by
  have hcof : cofactor (ofInt n) = ofInt (n * (n * n)) := by
    unfold cofactor
    rw [gal2_ofInt, gal3_ofInt, gal4_ofInt, ofInt_mul, ofInt_mul]
  have hni : normInt (ofInt n) = n * (n * (n * n)) := by
    unfold normInt
    rw [hcof, ofInt_mul]; rfl
  have hc := norm_coe (ofInt n)
  have habs := sq_eq_natAbs_sq n
  have hpow : ((n.natAbs ^ 4 : Nat) : Int) = n * (n * (n * n)) := by
    have h4 : n.natAbs ^ 4 = (n.natAbs * n.natAbs) * (n.natAbs * n.natAbs) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [h4, Int.natCast_mul, Int.natCast_mul, ← habs, Int.mul_assoc]
  omega

theorem phiZPow_add (a b : Int) : phiZPow (a + b) = phiZPow a * phiZPow b := by
  have hpos : ∀ n : Nat, phiZPow (a + (n : Int)) = phiZPow a * phi ^ n := by
    intro n; induction n with
    | zero => simp [NormEuclidean.pow_zero, NormEuclidean.mul_one]
    | succ n ih =>
      have : a + ((n + 1 : Nat) : Int) = (a + (n : Int)) + 1 := by omega
      rw [this, phiZPow_add_one, ih, NormEuclidean.pow_succ, NormEuclidean.mul_assoc]
  have hneg : ∀ n : Nat, phiZPow (a - (n : Int)) = phiZPow a * phiInv ^ n := by
    intro n; induction n with
    | zero => simp [NormEuclidean.pow_zero, NormEuclidean.mul_one]
    | succ n ih =>
      have : a - ((n + 1 : Nat) : Int) = (a - (n : Int)) - 1 := by omega
      rw [this, phiZPow_sub_one, ih, NormEuclidean.pow_succ, NormEuclidean.mul_assoc]
  by_cases hb : b ≥ 0
  · have h1 : a + b = a + (b.toNat : Int) := by omega
    have h2 : phiZPow b = phi ^ b.toNat := by unfold phiZPow; simp [hb]
    rw [h2, h1]
    exact hpos b.toNat
  · have h1 : a + b = a - ((-b).toNat : Int) := by omega
    have h2 : phiZPow b = phiInv ^ (-b).toNat := by unfold phiZPow; simp [hb]
    rw [h2, h1]
    exact hneg (-b).toNat

instance : Std.Associative (· + · : Zeta5 → Zeta5 → Zeta5) := ⟨add_assoc_z5⟩
instance : Std.Commutative (· + · : Zeta5 → Zeta5 → Zeta5) := ⟨add_comm_z5⟩
instance : Std.Associative (· * · : Zeta5 → Zeta5 → Zeta5) := ⟨mul_assoc_z5⟩
instance : Std.Commutative (· * · : Zeta5 → Zeta5 → Zeta5) := ⟨mul_comm_z5⟩

end Zeta5
end UniversalFLT
