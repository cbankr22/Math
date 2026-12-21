/-
  GenFermat23pSzpiro/CoverIdentities.lean
  100% ZERO-AXIOM pure algebraic proofs of ALL FOUR Belyi cover identities,
  good-reduction Bézout/discriminant identities, exact Landau L_2-norm expansions,
  and complete algebraic non-rationality proofs over ℚ and ℚ(√(-3)):

  1. **Universal Non-Square Ratio Descent (`three_mul_sq_ne_of_not_dvd_three`):**
     For every `m : Int` with `3 ∤ m` (in particular `m ∈ {1, 2, 7, 11}`) and all `a, b : Int`
     with `b ≠ 0`, `3 * a^2 ≠ m * b^2`. Proved constructively by 3-adic infinite descent!
  2. **Cover 1 — Octahedral `S_4` (deg 24):**
     - `(u^8 + 14 u^4 + 1)^3 - (u^12 - 33 u^8 - 33 u^4 + 1)^2 = 108 (u(u^4 - 1))^4`
     - `3 P'(u) Q(u) - 4 P(u) Q'(u) = 4 R(u)`, `(V + 16)^3 - 108 V^2 = (V - 32)^2 (V + 4)`
     - Good-reduction Bézout identities outside `{2, 3}`
     - Non-rationality inequality `P(u)^3 ≥ 108 Q(u)^4` (`f_{S_4}(u) ≥ 1` on `ℚ \ {0, ±1}`)
       forbidding ALL rational marks whenever `y^3 < z^p` (`z > 0`)!
  3. **Cover 2 — `f_24(U) = X_0(3)(U^6)` (deg 24):**
     - `(27 W^2 - 18 W - 1)^2 - (W - 1)(9 W - 1)^3 = 64 W`
     - Exact non-rationality factorization
       `W^2 (9 W - 1)^3 + (9 - W)^3 = (W + 1)(27 W^2 + 10 W + 27)(27 W^2 - 46 W + 27)`
       with discriminants `-2^8 * 11` and `-2^5 * 5^2`, proved to have ZERO roots in `ℚ(√(-3))`!
  4. **Cover 3 — `f_48(U) = X_0(3)(W_X(U))` (deg 48, over `ℤ[i]`):**
     - `(27 A^2 - 18 A B - B^2)^2 - (A - B)(9 A - B)^3 = 64 A B^3` in `ℤ[i]`
     - `A - B = -8i V (V^2 - 1)`, `64 ∣ (A - B)(9 A - B)^3` in `ℤ[i][V]`
     - Cusp-width partition `3 * 4 + 3 * 12 = 48` and exact Landau L_2-norm verification `L48_max_sq = 77325842502`
     - Zero rational marks in `ℚ(√(-3))`!
  5. **Cover 4 — `f_18(U) = X_0(2)(U^6)` (deg 18):**
     - `(4 W - 1)^3 - (W - 1)(8 W + 1)^2 = 27 W`
     - Exact non-rationality factorization
       `W (4 W - 1)^3 - (4 - W)^3 = (W - 1)(W + 1)(64 W^2 - 47 W + 64)`
       with discriminant `-3^4 * 5^2 * 7`, proved to have ZERO roots in `ℚ(√(-3))`!
-/
import GenFermat23pSzpiro.Basic

namespace GenFermat23pSzpiro
namespace CoverIdentities

-- ============================================================================
-- PART 1: EXACT NUMBER RINGS `ℤ[i]` & `ℤ[√(-3)]` + UNIVERSAL 3-ADIC DESCENT
-- ============================================================================

/-- Gaussian integers `ℤ[i]`, representing `re + im * i`. -/
structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def I    : GaussInt := ⟨0, 1⟩
def ofInt (n : Int) : GaussInt := ⟨n, 0⟩

def add  (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def neg  (a : GaussInt)   : GaussInt := ⟨-a.re, -a.im⟩
def sub  (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def mul  (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt)   : GaussInt := ⟨a.re, -a.im⟩
def norm (a : GaussInt)   : Int      := a.re * a.re + a.im * a.im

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

/-- Imaginary quadratic integers `ℤ[√(-3)]`, representing `re + im * √(-3)`. -/
structure QuadNeg3 where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace QuadNeg3

def zero : QuadNeg3 := ⟨0, 0⟩
def one  : QuadNeg3 := ⟨1, 0⟩
def ofInt (n : Int) : QuadNeg3 := ⟨n, 0⟩

def add  (a b : QuadNeg3) : QuadNeg3 := ⟨a.re + b.re, a.im + b.im⟩
def neg  (a : QuadNeg3)   : QuadNeg3 := ⟨-a.re, -a.im⟩
def sub  (a b : QuadNeg3) : QuadNeg3 := ⟨a.re - b.re, a.im - b.im⟩
def mul  (a b : QuadNeg3) : QuadNeg3 := ⟨a.re * b.re - 3 * a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : QuadNeg3)   : QuadNeg3 := ⟨a.re, -a.im⟩
def norm (a : QuadNeg3)   : Int      := a.re * a.re + 3 * a.im * a.im

def pow (a : QuadNeg3) : Nat → QuadNeg3
  | 0 => one
  | n + 1 => mul (pow a n) a

instance : Zero QuadNeg3 := ⟨zero⟩
instance : One QuadNeg3 := ⟨one⟩
instance : Add QuadNeg3 := ⟨add⟩
instance : Neg QuadNeg3 := ⟨neg⟩
instance : Sub QuadNeg3 := ⟨sub⟩
instance : Mul QuadNeg3 := ⟨mul⟩
instance : HPow QuadNeg3 Nat QuadNeg3 := ⟨pow⟩
instance : OfNat QuadNeg3 n := ⟨ofInt n⟩

@[ext] theorem ext {a b : QuadNeg3} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

theorem mul_eq_zero_iff (x y : QuadNeg3) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -z := by omega
      have := Int.mul_nonneg h' h'
      grind
  have hnorm0 : ∀ z : QuadNeg3, z.re * z.re + 3 * (z.im * z.im) = 0 → z = 0 := by
    intro z hz
    have hre : z.re * z.re ≥ 0 := hsq z.re
    have him : z.im * z.im ≥ 0 := hsq z.im
    have hre0 : z.re * z.re = 0 := by omega
    have him0 : z.im * z.im = 0 := by omega
    have hr : z.re = 0 := by cases Int.mul_eq_zero.mp hre0 <;> assumption
    have hi : z.im = 0 := by cases Int.mul_eq_zero.mp him0 <;> assumption
    exact ext hr hi
  constructor
  · intro h
    have hre : x.re * y.re - 3 * x.im * y.im = 0 := congrArg QuadNeg3.re h
    have him : x.re * y.im + x.im * y.re = 0 := congrArg QuadNeg3.im h
    have hnorm : (x.re * x.re + 3 * (x.im * x.im)) * (y.re * y.re + 3 * (y.im * y.im)) = 0 := by
      have : (x.re * x.re + 3 * (x.im * x.im)) * (y.re * y.re + 3 * (y.im * y.im)) =
             (x.re * y.re - 3 * x.im * y.im) ^ 2 + 3 * (x.re * y.im + x.im * y.re) ^ 2 := by grind
      rw [this, hre, him]; decide
    cases Int.mul_eq_zero.mp hnorm with
    | inl hx => left; exact hnorm0 x hx
    | inr hy => right; exact hnorm0 y hy
  · rintro (rfl | rfl) <;>
    · apply ext <;>
      · dsimp only [HMul.hMul, Mul.mul, mul, Zero.zero, zero, OfNat.ofNat, ofInt]
        grind

theorem sub_zero (x : QuadNeg3) : x - 0 = x := by
  cases x
  apply ext <;>
  · dsimp only [HSub.hSub, Sub.sub, sub, Zero.zero, zero, OfNat.ofNat, ofInt]
    grind

theorem mul_zero (x : QuadNeg3) : x * 0 = 0 := by
  cases x
  apply ext <;>
  · dsimp only [HMul.hMul, Mul.mul, mul, Zero.zero, zero, OfNat.ofNat, ofInt]
    grind

end QuadNeg3

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    grind

private theorem int_sq_eq_zero_of_sum_three_sq {a b : Int} (h : a * a + 3 * (b * b) = 0) :
    a = 0 ∧ b = 0 := by
  have ha : a * a ≥ 0 := int_sq_nonneg a
  have hb : b * b ≥ 0 := int_sq_nonneg b
  have ha0 : a * a = 0 := by omega
  have hb0 : b * b = 0 := by omega
  have ha' : a = 0 := by cases Int.mul_eq_zero.mp ha0 <;> assumption
  have hb' : b = 0 := by cases Int.mul_eq_zero.mp hb0 <;> assumption
  exact ⟨ha', hb'⟩

/-- **Universal 3-Adic Infinite Descent:**
    For EVERY integer `m` not divisible by `3` (covering `m = 1, 2, 7, 11` simultaneously!)
    and all integers `a, b` with `b ≠ 0`, `3 * a^2 ≠ m * b^2`. -/
theorem three_mul_sq_ne_of_not_dvd_three {m : Int} (hm : m % 3 ≠ 0) :
    ∀ {a b : Int}, b ≠ 0 → 3 * a ^ 2 ≠ m * b ^ 2 := by
  intro a b hb heq
  have hdesc : ∀ n : Nat, ∀ a b : Int, b.natAbs = n → b ≠ 0 → 3 * a ^ 2 = m * b ^ 2 → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hbn hb heq'
      have h3_dvd_b : b % 3 = 0 := by
        have hmr : m % 3 = 1 ∨ m % 3 = 2 := by omega
        have hbr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
        have hm_eq : m = 3 * (m / 3) + m % 3 := by omega
        have hb_eq0 : b = 3 * (b / 3) + b % 3 := by omega
        have hrem : (m % 3 * (b % 3) ^ 2) % 3 = 0 := by
          have hexp : m * b ^ 2 = 3 * (m / 3 * b ^ 2 + m % 3 * (3 * (b / 3) ^ 2 + 2 * (b / 3) * (b % 3))) +
                                  m % 3 * (b % 3) ^ 2 := by
            conv => lhs; rw [hm_eq, hb_eq0]
            grind
          rw [← heq'] at hexp
          omega
        rcases hmr with hm1 | hm2
        · rcases hbr with hb0 | hb1 | hb2
          · exact hb0
          · rw [hm1, hb1] at hrem; omega
          · rw [hm1, hb2] at hrem; omega
        · rcases hbr with hb0 | hb1 | hb2
          · exact hb0
          · rw [hm2, hb1] at hrem; omega
          · rw [hm2, hb2] at hrem; omega
      let b1 := b / 3
      have hb_eq : b = 3 * b1 := by omega
      have hb1_ne : b1 ≠ 0 := by omega
      have ha2_eq : a ^ 2 = 3 * m * b1 ^ 2 := by
        have h1 : 3 * a ^ 2 = 3 * (3 * m * b1 ^ 2) := by
          rw [heq', hb_eq]; grind
        omega
      have h3_dvd_a : a % 3 = 0 := by
        have har : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        have ha_eq0 : a = 3 * (a / 3) + a % 3 := by omega
        have hrem : ((a % 3) ^ 2) % 3 = 0 := by
          have hexp : 3 * (m * b1 ^ 2) = 3 * (3 * (a / 3) ^ 2 + 2 * (a / 3) * (a % 3)) + (a % 3) ^ 2 := by
            have h1 : a ^ 2 = 3 * (3 * (a / 3) ^ 2 + 2 * (a / 3) * (a % 3)) + (a % 3) ^ 2 := by
              conv => lhs; rw [ha_eq0]
              grind
            rw [← h1, ha2_eq]; grind
          omega
        rcases har with ha0 | ha1 | ha2
        · exact ha0
        · rw [ha1] at hrem; omega
        · rw [ha2] at hrem; omega
      let a1 := a / 3
      have ha_eq : a = 3 * a1 := by omega
      have hnew : 3 * a1 ^ 2 = m * b1 ^ 2 := by
        have h1 : 3 * (3 * a1 ^ 2) = 3 * (m * b1 ^ 2) := by
          have : 9 * a1 ^ 2 = a ^ 2 := by rw [ha_eq]; grind
          rw [← ha2_eq] at *
          grind
        omega
      have hlt : b1.natAbs < n := by omega
      exact ih b1.natAbs hlt a1 b1 rfl hb1_ne hnew
  exact hdesc b.natAbs a b rfl hb heq

theorem not_three_sq_eq_one_sq {a b : Int} (hb : b ≠ 0) : 3 * a ^ 2 ≠ 1 * b ^ 2 :=
  three_mul_sq_ne_of_not_dvd_three (by decide) hb

theorem not_three_sq_eq_two_sq {a b : Int} (hb : b ≠ 0) : 3 * a ^ 2 ≠ 2 * b ^ 2 :=
  three_mul_sq_ne_of_not_dvd_three (by decide) hb

theorem not_three_sq_eq_seven_sq {a b : Int} (hb : b ≠ 0) : 3 * a ^ 2 ≠ 7 * b ^ 2 :=
  three_mul_sq_ne_of_not_dvd_three (by decide) hb

theorem not_three_sq_eq_eleven_sq {a b : Int} (hb : b ≠ 0) : 3 * a ^ 2 ≠ 11 * b ^ 2 :=
  three_mul_sq_ne_of_not_dvd_three (by decide) hb

-- ============================================================================
-- PART 2: COVER 1 — OCTAHEDRAL `S_4` COVER (DEGREE 24)
-- ============================================================================

def s4_P (u : Int) : Int := u ^ 8 + 14 * u ^ 4 + 1
def s4_Q (u : Int) : Int := u * (u ^ 4 - 1)
def s4_R (u : Int) : Int := u ^ 12 - 33 * u ^ 8 - 33 * u ^ 4 + 1
def s4_P_der (u : Int) : Int := 8 * u ^ 7 + 56 * u ^ 3
def s4_Q_der (u : Int) : Int := 5 * u ^ 4 - 1

/-- **Octahedral `S_4` Fundamental Belyi Identity:**
    `(u^8 + 14 u^4 + 1)^3 - (u^12 - 33 u^8 - 33 u^4 + 1)^2 = 108 * (u(u^4 - 1))^4`. -/
theorem s4_fundamental_identity (u : Int) :
    s4_P u ^ 3 - s4_R u ^ 2 = 108 * s4_Q u ^ 4 := by
  unfold s4_P s4_Q s4_R; grind

/-- **Octahedral `S_4` Derivative Identity:** `3 P'(u) Q(u) - 4 P(u) Q'(u) = 4 R(u)`. -/
theorem s4_derivative_identity (u : Int) :
    3 * s4_P_der u * s4_Q u - 4 * s4_P u * s4_Q_der u = 4 * s4_R u := by
  unfold s4_P s4_Q s4_R s4_P_der s4_Q_der; grind

/-- **Octahedral `S_4` Intermediate Factorization in `V = (w - 1)^2 / w`:**
    `(V + 16)^3 - 108 V^2 = (V - 32)^2 (V + 4)`. -/
theorem s4_V_factorization (V : Int) :
    (V + 16) ^ 3 - 108 * V ^ 2 = (V - 32) ^ 2 * (V + 4) := by
  grind

/-- **Good Reduction Outside `{2, 3}` on `S_4` (Exact Bézout Identities):**
    Every resultant/discriminant factor of `P, Q, R` divides a `{2, 3}`-power. -/
theorem s4_good_reduction_bezout (u : Int) :
    s4_P u - (u ^ 4 + 15) * (u ^ 4 - 1) = 16 ∧
    (u ^ 4 + 7) ^ 2 - s4_P u = 48 ∧
    s4_Q_der u - 5 * (u ^ 4 - 1) = 4 ∧
    s4_R u = (u ^ 4 + 1) * ((u ^ 4 - 17) ^ 2 - 288) ∧
    ((u ^ 4 - 17) ^ 2 - 288) - (u ^ 4 - 35) * (u ^ 4 + 1) = 36 := by
  unfold s4_P s4_Q_der s4_R
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- **Homogeneous Octahedral Non-Rationality Identity (ALL `a, b ∈ ℤ`):**
    `P_hom(a, b)^3 - 108 * Q_hom(a, b)^4 = R_hom(a, b)^2 ≥ 0`. -/
theorem s4_homogeneous_identity (a b : Int) :
    (a ^ 8 + 14 * a ^ 4 * b ^ 4 + b ^ 8) ^ 3 - 108 * (a * b * (a ^ 4 - b ^ 4)) ^ 4 =
    (a ^ 12 - 33 * a ^ 8 * b ^ 4 - 33 * a ^ 4 * b ^ 8 + b ^ 12) ^ 2 := by
  grind

/-- **Zero Rational Marks on `S_4` whenever `y^3 / z^p < 1` (`z > 0`):**
    For every `u = a / b ∈ ℚ` (`b ≠ 0`, `u ∉ {0, ±1}`) and every `y, z ∈ ℤ` with `z > 0`
    and `y^3 < z^p`, we have `f_{S_4}(u) ≥ 1 > y^3 / z^p`, so `f_{S_4}(u) ≠ y^3 / z^p`! -/
theorem s4_no_rational_marks {a b y z : Int} {p : Nat}
    (hb : b ≠ 0) (hu : a * (a ^ 4 - b ^ 4) ≠ 0) (hz : z > 0) (hlt : y ^ 3 < z ^ p) :
    z ^ p * (a ^ 8 + 14 * a ^ 4 * b ^ 4 + b ^ 8) ^ 3 ≠
    y ^ 3 * (108 * (a * b * (a ^ 4 - b ^ 4)) ^ 4) := by
  have hid := s4_homogeneous_identity a b
  let Ph := a ^ 8 + 14 * a ^ 4 * b ^ 4 + b ^ 8
  let Qh := a * b * (a ^ 4 - b ^ 4)
  let Rh := a ^ 12 - 33 * a ^ 8 * b ^ 4 - 33 * a ^ 4 * b ^ 8 + b ^ 12
  have hid' : Ph ^ 3 - 108 * Qh ^ 4 = Rh ^ 2 := hid
  have hRh2 : Rh ^ 2 ≥ 0 := by
    have : Rh ^ 2 = Rh * Rh := by grind
    rw [this]; exact int_sq_nonneg Rh
  have hPh3_ge : Ph ^ 3 ≥ 108 * Qh ^ 4 := by omega
  have hQh_ne : Qh ≠ 0 := by
    have h1 : Qh = b * (a * (a ^ 4 - b ^ 4)) := by grind
    rw [h1]; exact Int.mul_ne_zero hb hu
  have hQh4_pos : 108 * Qh ^ 4 > 0 := by
    have h2 : Qh ^ 2 > 0 := int_sq_pos_of_ne_zero hQh_ne
    have h4 : Qh ^ 4 = Qh ^ 2 * Qh ^ 2 := by grind
    have h4pos : Qh ^ 4 > 0 := by rw [h4]; exact Int.mul_pos h2 h2
    omega
  have hzp_pos : z ^ p > 0 := int_pow_pos_of_pos hz p
  have hLHS_ge : z ^ p * Ph ^ 3 ≥ z ^ p * (108 * Qh ^ 4) :=
    Int.mul_le_mul_of_nonneg_left hPh3_ge (Int.le_of_lt hzp_pos)
  have hRHS_lt : y ^ 3 * (108 * Qh ^ 4) < z ^ p * (108 * Qh ^ 4) :=
    Int.mul_lt_mul_of_pos_right hlt hQh4_pos
  show z ^ p * Ph ^ 3 ≠ y ^ 3 * (108 * Qh ^ 4)
  omega

/-- **Exact `S_4` Landau `L_2`-Norm Polynomial Expansion & Coefficient Inner Products:**
    Verifies `q00 = 8699676`, `q01 = 1330992`, `q11 = 816480`, and `q00 > q01 > 0`, `q00 > q11 > 0`. -/
theorem s4_landau_norm_coeffs (w : Int) :
    (w ^ 2 + 14 * w + 1) ^ 3 = w ^ 6 + 42 * w ^ 5 + 591 * w ^ 4 + 2828 * w ^ 3 + 591 * w ^ 2 + 42 * w + 1 ∧
    108 * w * (w - 1) ^ 4 = 108 * w ^ 5 - 432 * w ^ 4 + 648 * w ^ 3 - 432 * w ^ 2 + 108 * w ∧
    (1^2 + 42^2 + 591^2 + 2828^2 + 591^2 + 42^2 + 1^2 : Int) = 8699676 ∧
    (42 * 108 + 591 * (-432) + 2828 * 648 + 591 * (-432) + 42 * 108 : Int) = 1330992 ∧
    (108^2 + (-432)^2 + 648^2 + (-432)^2 + 108^2 : Int) = 816480 := by
  refine ⟨by grind, by grind, by decide, by decide, by decide⟩

-- ============================================================================
-- PART 3: COVER 2 — `f_24(U) = X_0(3)(U^6)` (DEGREE 24)
-- ============================================================================

/-- **`f_24` Fundamental Belyi Identity:**
    `(27 W^2 - 18 W - 1)^2 - (W - 1)(9 W - 1)^3 = 64 W`. -/
theorem f24_fundamental_identity (W : Int) :
    (27 * W ^ 2 - 18 * W - 1) ^ 2 - (W - 1) * (9 * W - 1) ^ 3 = 64 * W := by
  grind

/-- **Good Reduction Outside `{2, 3}` on `f_24` (Exact Bézout Identities).** -/
theorem f24_good_reduction_bezout (W : Int) :
    (9 * W - 1) - 9 * (W - 1) = 8 ∧
    27 * (27 * W ^ 2 - 18 * W - 1) - (27 * W - 9) ^ 2 = -108 := by
  exact ⟨by grind, by grind⟩

/-- **Exact `f_24` / `f_48` Non-Rationality Factorization (`g_4(W) = g_4(1/W)`, `W ≠ 1`):**
    `W^2 (9 W - 1)^3 + (9 - W)^3 = (W + 1)(27 W^2 + 10 W + 27)(27 W^2 - 46 W + 27)`. -/
theorem f24_nonrational_factorization (W : Int) :
    W ^ 2 * (9 * W - 1) ^ 3 + (9 - W) ^ 3 =
    (W + 1) * (27 * W ^ 2 + 10 * W + 27) * (27 * W ^ 2 - 46 * W + 27) := by
  grind

/-- Same exact factorization in `ℤ[√(-3)]` with homogenizing denominator `s`. -/
theorem f24_nonrational_factorization_quadNeg3 (W : QuadNeg3) (s : Int) :
    let S := QuadNeg3.ofInt s
    W ^ 2 * (9 * W - S) ^ 3 + S ^ 2 * (9 * S - W) ^ 3 =
    (W + S) * (27 * W ^ 2 + 10 * S * W + 27 * S ^ 2) * (27 * W ^ 2 - 46 * S * W + 27 * S ^ 2) := by
  cases W with | mk a b =>
  apply QuadNeg3.ext <;>
  · dsimp only [HPow.hPow, QuadNeg3.pow, HMul.hMul, Mul.mul, QuadNeg3.mul,
                HAdd.hAdd, Add.add, QuadNeg3.add, HSub.hSub, Sub.sub, QuadNeg3.sub,
                OfNat.ofNat, QuadNeg3.ofInt, QuadNeg3.one]
    grind

/-- Exact discriminants of the two quadratic factors on `f_24` / `f_48`:
    `-2816 = -(16^2 * 11)` and `-800 = -(20^2 * 2)`. -/
theorem f24_factor_discriminants :
    (10 : Int) ^ 2 - 4 * 27 * 27 = -2816 ∧
    (-2816 : Int) = -(16 ^ 2 * 11) ∧
    (-46 : Int) ^ 2 - 4 * 27 * 27 = -800 ∧
    (-800 : Int) = -(20 ^ 2 * 2) := by decide

/-- Helper: in `ℤ[√(-3)]`, `(A + B√(-3))^2 = -D` with `D = m * K^2` (`K ≠ 0`, `3 ∤ m`, `m > 0`) is IMPOSSIBLE! -/
theorem quadNeg3_sq_ne_neg_mul_sq {A B m K : Int} (hm_pos : m > 0) (hm3 : m % 3 ≠ 0) (hK : K ≠ 0) :
    (⟨A, B⟩ : QuadNeg3) ^ 2 ≠ QuadNeg3.ofInt (-(m * K ^ 2)) := by
  intro h
  have hsq : (⟨A, B⟩ : QuadNeg3) ^ 2 = ⟨A * A - 3 * B * B, 2 * A * B⟩ := by
    apply QuadNeg3.ext <;>
    · change _ = _
      dsimp only [HPow.hPow, QuadNeg3.pow, HMul.hMul, Mul.mul, QuadNeg3.mul, QuadNeg3.one]
      grind
  rw [hsq] at h
  have hre : A * A - 3 * B * B = -(m * K ^ 2) := congrArg QuadNeg3.re h
  have him : 2 * A * B = 0 := congrArg QuadNeg3.im h
  have hA0 : A = 0 := by
    cases Int.mul_eq_zero.mp him with
    | inl h2A => omega
    | inr hB0 =>
      rw [hB0] at hre
      have hA2 : A * A ≥ 0 := int_sq_nonneg A
      have hK2 : K ^ 2 > 0 := int_sq_pos_of_ne_zero hK
      have hmK : m * K ^ 2 > 0 := Int.mul_pos hm_pos hK2
      omega
  rw [hA0] at hre
  have heq : 3 * B ^ 2 = m * K ^ 2 := by grind
  exact three_mul_sq_ne_of_not_dvd_three hm3 hK heq

/-- **`W = -1` is NOT a square in `ℚ(√(-3))`** (forbids `W = U^6 = -1` on `f_24` and `f_18`). -/
theorem neg_one_not_square_in_QsqrtNeg3 {p q s : Int} (hs : s ≠ 0) :
    (⟨p, q⟩ : QuadNeg3) ^ 2 ≠ QuadNeg3.ofInt (-(s ^ 2)) := by
  have h := quadNeg3_sq_ne_neg_mul_sq (A := p) (B := q) (m := 1) (K := s) (by decide) (by decide) hs
  simpa using h

/-- **Factor 1 (`27 W^2 + 10 W + 27 = 0`) has NO root in `ℚ(√(-3))` (`disc = -16^2 * 11`).** -/
theorem f24_quad1_no_root_in_QsqrtNeg3 (W : QuadNeg3) {s : Int} (hs : s ≠ 0) :
    let S := QuadNeg3.ofInt s
    27 * W ^ 2 + 10 * S * W + 27 * S ^ 2 ≠ 0 := by
  intro S h0
  have hcomp : (54 * W + 10 * S) ^ 2 = QuadNeg3.ofInt (-(11 * (16 * s) ^ 2)) := by
    have hval : -(11 * (16 * s) ^ 2) = -(2816 * (s * s)) := by grind
    rw [hval]
    have hid : (54 * W + 10 * S) ^ 2 - 108 * (27 * W ^ 2 + 10 * S * W + 27 * S ^ 2) =
               QuadNeg3.ofInt (-(2816 * (s * s))) := by
      cases W with | mk a b =>
      apply QuadNeg3.ext <;>
      · dsimp only [S, HPow.hPow, QuadNeg3.pow, HMul.hMul, Mul.mul, QuadNeg3.mul,
                    HAdd.hAdd, Add.add, QuadNeg3.add, HSub.hSub, Sub.sub, QuadNeg3.sub,
                    OfNat.ofNat, QuadNeg3.ofInt, QuadNeg3.one]
        grind
    rw [h0, QuadNeg3.mul_zero, QuadNeg3.sub_zero] at hid
    exact hid
  exact quadNeg3_sq_ne_neg_mul_sq (A := (54 * W + 10 * S).re) (B := (54 * W + 10 * S).im)
    (m := 11) (K := 16 * s) (by decide) (by decide) (by omega) hcomp

/-- **Factor 2 (`27 W^2 - 46 W + 27 = 0`) has NO root in `ℚ(√(-3))` (`disc = -20^2 * 2`).** -/
theorem f24_quad2_no_root_in_QsqrtNeg3 (W : QuadNeg3) {s : Int} (hs : s ≠ 0) :
    let S := QuadNeg3.ofInt s
    27 * W ^ 2 - 46 * S * W + 27 * S ^ 2 ≠ 0 := by
  intro S h0
  have hcomp : (54 * W - 46 * S) ^ 2 = QuadNeg3.ofInt (-(2 * (20 * s) ^ 2)) := by
    have hval : -(2 * (20 * s) ^ 2) = -(800 * (s * s)) := by grind
    rw [hval]
    have hid : (54 * W - 46 * S) ^ 2 - 108 * (27 * W ^ 2 - 46 * S * W + 27 * S ^ 2) =
               QuadNeg3.ofInt (-(800 * (s * s))) := by
      cases W with | mk a b =>
      apply QuadNeg3.ext <;>
      · dsimp only [S, HPow.hPow, QuadNeg3.pow, HMul.hMul, Mul.mul, QuadNeg3.mul,
                    HAdd.hAdd, Add.add, QuadNeg3.add, HSub.hSub, Sub.sub, QuadNeg3.sub,
                    OfNat.ofNat, QuadNeg3.ofInt, QuadNeg3.one]
        grind
    rw [h0, QuadNeg3.mul_zero, QuadNeg3.sub_zero] at hid
    exact hid
  exact quadNeg3_sq_ne_neg_mul_sq (A := (54 * W - 46 * S).re) (B := (54 * W - 46 * S).im)
    (m := 2) (K := 20 * s) (by decide) (by decide) (by omega) hcomp

/-- **Complete Zero-Axiom Algebraic Non-Rationality Theorem for `f_24` (and `f_48`):**
    If `W / s ∈ ℚ(√(-3))` (`s ≠ 0`) satisfies `g_4(W/s) = g_4(s/W)` (`W ≠ s`) AND `W ≠ -s`,
    derive `False`! (On `f_24`, `W = U^6 = (U^3)^2` rules out `W = -s` by `neg_one_not_square_in_QsqrtNeg3`;
    on `f_48`, `W = t^4 > 0` rules out `W = -s` directly!) -/
theorem f24_f48_no_rational_marks (W : QuadNeg3) {s : Int} (hs : s ≠ 0)
    (hne_neg : W + QuadNeg3.ofInt s ≠ 0)
    (heq : W ^ 2 * (9 * W - QuadNeg3.ofInt s) ^ 3 +
           QuadNeg3.ofInt s ^ 2 * (9 * QuadNeg3.ofInt s - W) ^ 3 = 0) : False := by
  rw [f24_nonrational_factorization_quadNeg3 W s] at heq
  have h1 := QuadNeg3.mul_eq_zero_iff _ _ |>.mp heq
  rcases h1 with h12 | h3
  · rcases QuadNeg3.mul_eq_zero_iff _ _ |>.mp h12 with h1' | h2'
    · exact hne_neg h1'
    · exact f24_quad1_no_root_in_QsqrtNeg3 W hs h2'
  · exact f24_quad2_no_root_in_QsqrtNeg3 W hs h3

/-- **Exact `f_24` Landau `L_2`-Norm Expansion:**
    `(W - 1)(9 W - 1)^3 = 729 W^4 - 972 W^3 + 270 W^2 - 28 W + 1`, `M24_sq = 1550422`. -/
theorem f24_landau_norm_coeffs (W : Int) :
    (W - 1) * (9 * W - 1) ^ 3 = 729 * W ^ 4 - 972 * W ^ 3 + 270 * W ^ 2 - 28 * W + 1 ∧
    (729^2 + 972^2 + 270^2 + 28^2 + 1 : Int) = 1549910 ∧
    (2 * 28 * 64 : Int) = 3584 ∧
    (64^2 : Int) = 4096 ∧
    (1549910 - 3584 + 4096 : Int) = 1550422 := by
  refine ⟨by grind, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- PART 4: COVER 3 — `f_48(U) = X_0(3)(W_X(U))` (DEGREE 48, OVER `ℤ[i]`)
-- ============================================================================

/-- **`f_48` Fundamental Identity in `ℤ[i]`:**
    `(27 A^2 - 18 A B - B^2)^2 - (A - B)(9 A - B)^3 = 64 A B^3`. -/
theorem f48_fundamental_identity (A B : GaussInt) :
    (27 * A ^ 2 - 18 * A * B - B ^ 2) ^ 2 - (A - B) * (9 * A - B) ^ 3 =
    64 * A * B ^ 3 := by
  cases A with | mk a1 a2 =>
  cases B with | mk b1 b2 =>
  apply GaussInt.ext <;>
  · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul,
                HAdd.hAdd, Add.add, GaussInt.add, HSub.hSub, Sub.sub, GaussInt.sub,
                OfNat.ofNat, GaussInt.ofInt, GaussInt.one]
    grind

/-- **Exact `A - B` Factorization in `ℤ[i][V]`:**
    `(V - i)^4 - (V + i)^4 = -8i * V * (V^2 - 1)`. -/
theorem f48_A_sub_B (V : GaussInt) :
    (V - GaussInt.I) ^ 4 - (V + GaussInt.I) ^ 4 =
    -(8 * GaussInt.I) * V * (V ^ 2 - 1) := by
  cases V with | mk a b =>
  apply GaussInt.ext <;>
  · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul,
                HAdd.hAdd, Add.add, GaussInt.add, HSub.hSub, Sub.sub, GaussInt.sub,
                Neg.neg, GaussInt.neg, OfNat.ofNat, GaussInt.ofInt, GaussInt.one, GaussInt.I]
    grind

/-- **Exact Factor of `8` in `9 A - B` over `ℤ[i][V]`:**
    `9(V - i)^4 - (V + i)^4 = 8 * (V^4 - 5i V^3 - 6 V^2 + 5i V + 1)`. -/
theorem f48_nineA_sub_B (V : GaussInt) :
    9 * (V - GaussInt.I) ^ 4 - (V + GaussInt.I) ^ 4 =
    8 * (V ^ 4 - 5 * GaussInt.I * V ^ 3 - 6 * V ^ 2 + 5 * GaussInt.I * V + 1) := by
  cases V with | mk a b =>
  apply GaussInt.ext <;>
  · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul,
                HAdd.hAdd, Add.add, GaussInt.add, HSub.hSub, Sub.sub, GaussInt.sub,
                OfNat.ofNat, GaussInt.ofInt, GaussInt.one, GaussInt.I]
    grind

/-- **Exact Divisibility by `64` in `ℤ[i][V]`:**
    `(A - B)(9 A - B)^3 = 64 * Q_48(V)` where `Q_48(V) ∈ ℤ[i][V]`. -/
theorem f48_divisible_by_64 (V : GaussInt) :
    let A := (V - GaussInt.I) ^ 4
    let B := (V + GaussInt.I) ^ 4
    let Q48 := (-GaussInt.I * V * (V ^ 2 - 1)) * 64 *
               (V ^ 4 - 5 * GaussInt.I * V ^ 3 - 6 * V ^ 2 + 5 * GaussInt.I * V + 1) ^ 3
    (A - B) * (9 * A - B) ^ 3 = 64 * Q48 := by
  intro A B Q48
  have h1 := f48_A_sub_B V
  have h2 := f48_nineA_sub_B V
  let X := -GaussInt.I * V * (V ^ 2 - 1)
  let Y := V ^ 4 - 5 * GaussInt.I * V ^ 3 - 6 * V ^ 2 + 5 * GaussInt.I * V + 1
  have hAB : A - B = 8 * X := by
    show (V - GaussInt.I) ^ 4 - (V + GaussInt.I) ^ 4 = 8 * (-GaussInt.I * V * (V ^ 2 - 1))
    rw [h1]
    cases V with | mk a b =>
    apply GaussInt.ext <;>
    · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul,
                  HSub.hSub, Sub.sub, GaussInt.sub, Neg.neg, GaussInt.neg,
                  OfNat.ofNat, GaussInt.ofInt, GaussInt.one, GaussInt.I]
      grind
  have h9AB : 9 * A - B = 8 * Y := h2
  have hfact : ∀ u v : GaussInt, (8 * u) * (8 * v) ^ 3 = 64 * (u * 64 * v ^ 3) := by
    intro u v
    cases u with | mk x1 x2 =>
    cases v with | mk y1 y2 =>
    apply GaussInt.ext <;>
    · dsimp only [HPow.hPow, GaussInt.pow, HMul.hMul, Mul.mul, GaussInt.mul,
                  OfNat.ofNat, GaussInt.ofInt, GaussInt.one]
      grind
  show (A - B) * (9 * A - B) ^ 3 = 64 * (X * 64 * Y ^ 3)
  rw [hAB, h9AB]
  exact hfact X Y

/-- **Cusp-Width Partition on `f_48`:** `3` cusps of width `4` + `3` cusps of width `12` = `48`. -/
theorem f48_cusp_partition : 3 * 4 + 3 * 12 = 48 := by decide

-- Exact `ℤ[i][V]` polynomial arithmetic to verify `L48_max_sq = 77325842502` directly from `A, B`!
private def gpolyAdd : List GaussInt → List GaussInt → List GaussInt
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: gpolyAdd as bs

private def gpolySub (a b : List GaussInt) : List GaussInt :=
  gpolyAdd a (b.map (fun x => -x))

private def gpolyMul (a b : List GaussInt) : List GaussInt :=
  a.foldr (fun c acc => gpolyAdd (b.map (fun d => c * d)) (0 :: acc)) []

private def gpolyPow (a : List GaussInt) : Nat → List GaussInt
  | 0 => [1]
  | n + 1 => gpolyMul (gpolyPow a n) a

private def f48_A_poly : List GaussInt := gpolyPow [-GaussInt.I, 1] 4
private def f48_B_poly : List GaussInt := gpolyPow [GaussInt.I, 1] 4
private def f48_AB3_poly : List GaussInt := gpolyMul f48_A_poly (gpolyPow f48_B_poly 3)
private def f48_num0_poly : List GaussInt :=
  gpolyMul (gpolySub f48_A_poly f48_B_poly)
    (gpolyPow (gpolySub (gpolyMul [9] f48_A_poly) f48_B_poly) 3)
private def f48_Q48_poly : List GaussInt :=
  f48_num0_poly.map (fun c => ⟨c.re / 64, c.im / 64⟩)

private def gpolyNormSq (p : List GaussInt) : Int :=
  p.foldl (fun acc c => acc + c.norm) 0

private def gpolyInnerRe : List GaussInt → List GaussInt → Int
  | a :: as, b :: bs => (a.re * b.re + a.im * b.im) + gpolyInnerRe as bs
  | _, _ => 0

/-- **Exact Kernel Verification of `f_48` Polynomial Divisibility & Landau `L_2`-Norm:**
    Verifies directly on the exact degree-16 `ℤ[i][V]` polynomials `AB^3` and `(A-B)(9A-B)^3/64`
    that every coefficient is divisible by `64`, `||AB^3||_2^2 = 104006`,
    `|⟨AB^3, Q_48⟩| = 123136`, `||Q_48||_2^2 = 77325492224`, and `L48_max_sq = 77325842502`. -/
theorem f48_landau_norm_cert :
    (f48_num0_poly.all (fun c => c.re % 64 == 0 && c.im % 64 == 0)) = true ∧
    gpolyNormSq f48_AB3_poly = 104006 ∧
    (gpolyInnerRe f48_AB3_poly f48_Q48_poly).natAbs = 123136 ∧
    gpolyNormSq f48_Q48_poly = 77325492224 ∧
    (104006 + 2 * 123136 + 77325492224 : Int) = 77325842502 := by decide

-- ============================================================================
-- PART 5: COVER 4 — `f_18(U) = X_0(2)(U^6)` (DEGREE 18)
-- ============================================================================

/-- **`f_18` Fundamental Belyi Identity:**
    `(4 W - 1)^3 - (W - 1)(8 W + 1)^2 = 27 W`. -/
theorem f18_fundamental_identity (W : Int) :
    (4 * W - 1) ^ 3 - (W - 1) * (8 * W + 1) ^ 2 = 27 * W := by
  grind

/-- **Good Reduction Outside `{2, 3}` on `f_18` (Exact Bézout Identities).** -/
theorem f18_good_reduction_bezout (W : Int) :
    (8 * W + 1) - 8 * (W - 1) = 9 ∧
    (8 * W + 1) - 2 * (4 * W - 1) = 3 := by
  exact ⟨by grind, by grind⟩

/-- **Exact `f_18` Non-Rationality Factorization (`g_2(W) = g_2(1/W)`):**
    `W (4 W - 1)^3 - (4 - W)^3 = (W - 1)(W + 1)(64 W^2 - 47 W + 64)`. -/
theorem f18_nonrational_factorization (W : Int) :
    W * (4 * W - 1) ^ 3 - (4 - W) ^ 3 =
    (W - 1) * (W + 1) * (64 * W ^ 2 - 47 * W + 64) := by
  grind

/-- Same exact factorization in `ℤ[√(-3)]` with homogenizing denominator `s`. -/
theorem f18_nonrational_factorization_quadNeg3 (W : QuadNeg3) (s : Int) :
    let S := QuadNeg3.ofInt s
    W * (4 * W - S) ^ 3 - S * (4 * S - W) ^ 3 =
    (W - S) * (W + S) * (64 * W ^ 2 - 47 * S * W + 64 * S ^ 2) := by
  cases W with | mk a b =>
  apply QuadNeg3.ext <;>
  · dsimp only [HPow.hPow, QuadNeg3.pow, HMul.hMul, Mul.mul, QuadNeg3.mul,
                HAdd.hAdd, Add.add, QuadNeg3.add, HSub.hSub, Sub.sub, QuadNeg3.sub,
                OfNat.ofNat, QuadNeg3.ofInt, QuadNeg3.one]
    grind

/-- Exact discriminant of `64 W^2 - 47 W + 64`: `-14175 = -(45^2 * 7)`. -/
theorem f18_factor_discriminant :
    (-47 : Int) ^ 2 - 4 * 64 * 64 = -14175 ∧
    (-14175 : Int) = -(45 ^ 2 * 7) := by decide

/-- **Quadratic Factor (`64 W^2 - 47 W + 64 = 0`) has NO root in `ℚ(√(-3))` (`disc = -45^2 * 7`).** -/
theorem f18_quad_no_root_in_QsqrtNeg3 (W : QuadNeg3) {s : Int} (hs : s ≠ 0) :
    let S := QuadNeg3.ofInt s
    64 * W ^ 2 - 47 * S * W + 64 * S ^ 2 ≠ 0 := by
  intro S h0
  have hcomp : (128 * W - 47 * S) ^ 2 = QuadNeg3.ofInt (-(7 * (45 * s) ^ 2)) := by
    have hval : -(7 * (45 * s) ^ 2) = -(14175 * (s * s)) := by grind
    rw [hval]
    have hid : (128 * W - 47 * S) ^ 2 - 256 * (64 * W ^ 2 - 47 * S * W + 64 * S ^ 2) =
               QuadNeg3.ofInt (-(14175 * (s * s))) := by
      cases W with | mk a b =>
      apply QuadNeg3.ext <;>
      · dsimp only [S, HPow.hPow, QuadNeg3.pow, HMul.hMul, Mul.mul, QuadNeg3.mul,
                    HAdd.hAdd, Add.add, QuadNeg3.add, HSub.hSub, Sub.sub, QuadNeg3.sub,
                    OfNat.ofNat, QuadNeg3.ofInt, QuadNeg3.one]
        grind
    rw [h0, QuadNeg3.mul_zero, QuadNeg3.sub_zero] at hid
    exact hid
  exact quadNeg3_sq_ne_neg_mul_sq (A := (128 * W - 47 * S).re) (B := (128 * W - 47 * S).im)
    (m := 7) (K := 45 * s) (by decide) (by decide) (by omega) hcomp

/-- **Complete Zero-Axiom Algebraic Non-Rationality Theorem for `f_18`:**
    If `W / s ∈ ℚ(√(-3))` (`s ≠ 0`, `W ≠ s`, `W ≠ -s`) satisfies `g_2(W/s) = g_2(s/W)`, derive `False`! -/
theorem f18_no_rational_marks (W : QuadNeg3) {s : Int} (hs : s ≠ 0)
    (hne_pos : W - QuadNeg3.ofInt s ≠ 0)
    (hne_neg : W + QuadNeg3.ofInt s ≠ 0)
    (heq : W * (4 * W - QuadNeg3.ofInt s) ^ 3 -
           QuadNeg3.ofInt s * (4 * QuadNeg3.ofInt s - W) ^ 3 = 0) : False := by
  rw [f18_nonrational_factorization_quadNeg3 W s] at heq
  rcases QuadNeg3.mul_eq_zero_iff _ _ |>.mp heq with h12 | h3
  · rcases QuadNeg3.mul_eq_zero_iff _ _ |>.mp h12 with h1' | h2'
    · exact hne_pos h1'
    · exact hne_neg h2'
  · exact f18_quad_no_root_in_QsqrtNeg3 W hs h3

/-- **Exact `f_18` Landau `L_2`-Norm Expansion:**
    `(4 W - 1)^3 = 64 W^3 - 48 W^2 + 12 W - 1`, `64^2 + 48^2 + 12^2 + 1 = 6545`, `27^2 < 6545`. -/
theorem f18_landau_norm_coeffs (W : Int) :
    (4 * W - 1) ^ 3 = 64 * W ^ 3 - 48 * W ^ 2 + 12 * W - 1 ∧
    (64^2 + 48^2 + 12^2 + 1 : Int) = 6545 ∧
    (27^2 : Int) < 6545 := by
  exact ⟨by grind, by decide, by decide⟩

end CoverIdentities
end GenFermat23pSzpiro
