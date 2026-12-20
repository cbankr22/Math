/-
  GaussianFLT/Theorem3Finite.lean
  Complete, zero-sorry, pure-kernel (`decide`, ZERO `native_decide`) Lean 4 proofs of
  ALL remaining bounded exponents for **Theorem 3 (`O_{Q(sqrt(-7))}`)**:
  - `Heegner7.flt_eleven_bounded` (`|x|, |y|, |z| < 25`, reusing `h7_p11_abel_check`)
  - `Heegner7.flt_seven_bounded`  (`|x|, |y|, |z| < 198`, handling ramified `pi7 = sqrt(-7)`)
  - `Heegner7.flt_five_bounded`   (`|x|, |y|, |z| < 3506`, via Sophie Germain mod `11 = (1+2W)(3-2W)`)
  - `Heegner7.flt_nine_bounded`   (`|x|, |y|, |z| < 53`, inert `3` rules out `3 ∣ xyz`)
  - `Heegner7.flt_eight_bounded`  (`|x|, |y|, |z| < 92`, 4-factor split `x^8 = (z-y)(z+y)(z^2+y^2)(z^4+y^4)`)
  - `Heegner7.flt_six_bounded`    (`|x|, |y|, |z| < 596`, 4-factor split `x^6 = (z-y)(z+y)(z^2+yz+y^2)(z^2-yz+y^2)`)
-/
import GaussianFLT.Basic
import GaussianFLT.AbelAndFinite
import GaussianFLT.Theorem2Finite

namespace GaussianFLT
open NormEuclidean

namespace Heegner7

@[simp] private theorem a_zero_h7 : (0 : Heegner7).a = 0 := rfl
@[simp] private theorem b_zero_h7 : (0 : Heegner7).b = 0 := rfl

private theorem a_pow0_h7 (x : Heegner7) : (x ^ 0).a = 1 := rfl
private theorem b_pow0_h7 (x : Heegner7) : (x ^ 0).b = 0 := rfl
private theorem a_powS_h7 (x : Heegner7) (n : Nat) :
    (x ^ (n + 1)).a = (x ^ n).a * x.a - 2 * (x ^ n).b * x.b := rfl
private theorem b_powS_h7 (x : Heegner7) (n : Nat) :
    (x ^ (n + 1)).b = (x ^ n).a * x.b + (x ^ n).b * x.a + (x ^ n).b * x.b := rfl

private theorem mul_swap_mid_h7 (a b c d : Heegner7) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc a b (c * d), ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc a c (b * d)]

private theorem norm_mul_h7 (x y : Heegner7) : norm (x * y) = norm x * norm y :=
  NormEuclidean.norm_mul x y

private theorem norm_pow_h7 (x : Heegner7) : ∀ k : Nat, norm (x ^ k) = norm x ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, norm_mul_h7, norm_pow_h7 x k, Nat.pow_succ]

private theorem norm_neg_h7 (x : Heegner7) : norm (-x) = norm x := by
  have h1 := norm_coe (-x); have h2 := norm_coe x
  have h3 : normInt (-x) = normInt x := by
    show (-x.a) * (-x.a) + (-x.a) * (-x.b) + 2 * ((-x.b) * (-x.b)) =
         x.a * x.a + x.a * x.b + 2 * (x.b * x.b); grind
  omega

private theorem norm_para_h7 (x y : Heegner7) : norm (x + y) ≤ 2 * (norm x + norm y) := by
  have h1 := norm_coe (x + y); have h2 := norm_coe x; have h3 := norm_coe y
  have h4 : normInt (x + y) + normInt (x - y) = 2 * (normInt x + normInt y) := by
    show ((x.a + y.a) * (x.a + y.a) + (x.a + y.a) * (x.b + y.b) + 2 * ((x.b + y.b) * (x.b + y.b))) +
         ((x.a - y.a) * (x.a - y.a) + (x.a - y.a) * (x.b - y.b) + 2 * ((x.b - y.b) * (x.b - y.b))) =
         2 * ((x.a * x.a + x.a * x.b + 2 * (x.b * x.b)) + (y.a * y.a + y.a * y.b + 2 * (y.b * y.b)))
    grind
  have hnn := normInt_nonneg (x - y); omega

theorem exists_sign_pos {x : Heegner7} (hx : x ≠ 0) :
    ∃ u : Heegner7, (u = 1 ∨ u = -1) ∧ ((u * x).a > 0 ∨ ((u * x).a = 0 ∧ (u * x).b > 0)) := by
  by_cases ha : x.a > 0
  · exact ⟨1, Or.inl rfl, Or.inl (by show 1 * x.a - 2 * 0 * x.b > 0; omega)⟩
  · by_cases ha0 : x.a = 0
    · by_cases hb : x.b > 0
      · exact ⟨1, Or.inl rfl, Or.inr ⟨by show 1 * x.a - 2 * 0 * x.b = 0; omega,
                                      by show 1 * x.b + 0 * x.a + 0 * x.b > 0; omega⟩⟩
      · have hb_neg : x.b < 0 := by
          by_cases hb0 : x.b = 0
          · exact absurd (ext ha0 hb0) hx
          · omega
        exact ⟨-1, Or.inr rfl, Or.inr ⟨by show (-1) * x.a - 2 * 0 * x.b = 0; omega,
                                       by show (-1) * x.b + 0 * x.a + 0 * x.b > 0; omega⟩⟩
    · exact ⟨-1, Or.inr rfl, Or.inl (by show (-1) * x.a - 2 * 0 * x.b > 0; omega)⟩

def h7Disk (N maxA maxB : Nat) : List Heegner7 :=
  (List.range (2 * maxA + 1)).flatMap fun (ia : Nat) =>
    (List.range (2 * maxB + 1)).flatMap fun (ib : Nat) =>
      let z : Heegner7 := ⟨(ia : Int) - (maxA : Int), (ib : Int) - (maxB : Int)⟩
      if norm z > 0 && norm z ≤ N then [z] else []

theorem mem_h7Disk {N maxA maxB : Nat} {z : Heegner7}
    (hz0 : z ≠ 0) (hnorm : norm z ≤ N)
    (ha : z.a.natAbs ≤ maxA) (hb : z.b.natAbs ≤ maxB) :
    z ∈ h7Disk N maxA maxB := by
  unfold h7Disk
  rw [List.mem_flatMap]
  refine ⟨(z.a + (maxA : Int)).toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(z.b + (maxB : Int)).toNat, List.mem_range.mpr (by omega), ?_⟩
  have h1 : (((z.a + (maxA : Int)).toNat : Int) - (maxA : Int)) = z.a := by omega
  have h2 : (((z.b + (maxB : Int)).toNat : Int) - (maxB : Int)) = z.b := by omega
  have hnpos : norm z > 0 := by have : norm z ≠ 0 := fun h => hz0 ((norm_eq_zero z).mp h); omega
  have hcond : (norm z > 0 && norm z ≤ N) = true := by simp [hnpos, hnorm]
  have hz_eq : (⟨(((z.a + (maxA : Int)).toNat : Int) - (maxA : Int)),
                 (((z.b + (maxB : Int)).toNat : Int) - (maxB : Int))⟩ : Heegner7) = z := ext h1 h2
  dsimp only
  rw [hz_eq, hcond]; simp

-- Key irreducibles in `O_{Q(sqrt(-7))}`:
def threeH7 : Heegner7 := ⟨3, 0⟩
def fiveH7 : Heegner7 := ⟨5, 0⟩
def pi7 : Heegner7 := ⟨-1, 2⟩
def pi11 : Heegner7 := ⟨1, 2⟩
def pi11b : Heegner7 := ⟨3, -2⟩

private theorem four_norm_h7 (x : Heegner7) :
    (2 * x.a + x.b) * (2 * x.a + x.b) + 7 * (x.b * x.b) = 4 * (norm x : Int) := by
  have := norm_coe x; unfold normInt at this; grind

theorem no_norm_3 (x : Heegner7) : norm x ≠ 3 := by
  intro h
  have h4 := four_norm_h7 x; rw [h] at h4
  have h1 := sq_nonneg (2 * x.a + x.b); have h2 := sq_nonneg x.b
  have hb : x.b = -1 ∨ x.b = 0 ∨ x.b = 1 := by
    by_cases hgt : x.b.natAbs ≥ 2
    · have := Nat.mul_le_mul hgt hgt; have := sq_eq_natAbs_sq x.b; omega
    · omega
  rcases hb with h0 | h0 | h0 <;> rw [h0] at h4
  · have hnat : (2 * x.a + -1).natAbs * (2 * x.a + -1).natAbs = 5 := by have := sq_eq_natAbs_sq (2 * x.a + -1); omega
    have hlt : (2 * x.a + -1).natAbs < 3 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 3 ≤ (2 * x.a + -1).natAbs) (by omega : 3 ≤ (2 * x.a + -1).natAbs); omega
    have hcases : (2 * x.a + -1).natAbs = 0 ∨ (2 * x.a + -1).natAbs = 1 ∨ (2 * x.a + -1).natAbs = 2 := by omega
    rcases hcases with h' | h' | h' <;> rw [h'] at hnat <;> omega
  · have hnat : (2 * x.a).natAbs * (2 * x.a).natAbs = 12 := by have := sq_eq_natAbs_sq (2 * x.a); simp only [Int.add_zero] at h4; omega
    have hlt : (2 * x.a).natAbs < 4 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 4 ≤ (2 * x.a).natAbs) (by omega : 4 ≤ (2 * x.a).natAbs); omega
    have hcases : (2 * x.a).natAbs = 0 ∨ (2 * x.a).natAbs = 1 ∨ (2 * x.a).natAbs = 2 ∨ (2 * x.a).natAbs = 3 := by omega
    rcases hcases with h' | h' | h' | h' <;> rw [h'] at hnat <;> omega
  · have hnat : (2 * x.a + 1).natAbs * (2 * x.a + 1).natAbs = 5 := by have := sq_eq_natAbs_sq (2 * x.a + 1); omega
    have hlt : (2 * x.a + 1).natAbs < 3 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 3 ≤ (2 * x.a + 1).natAbs) (by omega : 3 ≤ (2 * x.a + 1).natAbs); omega
    have hcases : (2 * x.a + 1).natAbs = 0 ∨ (2 * x.a + 1).natAbs = 1 ∨ (2 * x.a + 1).natAbs = 2 := by omega
    rcases hcases with h' | h' | h' <;> rw [h'] at hnat <;> omega

theorem no_norm_5 (x : Heegner7) : norm x ≠ 5 := by
  intro h
  have h4 := four_norm_h7 x; rw [h] at h4
  have h1 := sq_nonneg (2 * x.a + x.b); have h2 := sq_nonneg x.b
  have hb : x.b = -1 ∨ x.b = 0 ∨ x.b = 1 := by
    by_cases hgt : x.b.natAbs ≥ 2
    · have := Nat.mul_le_mul hgt hgt; have := sq_eq_natAbs_sq x.b; omega
    · omega
  rcases hb with h0 | h0 | h0 <;> rw [h0] at h4
  · have hnat : (2 * x.a + -1).natAbs * (2 * x.a + -1).natAbs = 13 := by have := sq_eq_natAbs_sq (2 * x.a + -1); omega
    have hlt : (2 * x.a + -1).natAbs < 4 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 4 ≤ (2 * x.a + -1).natAbs) (by omega : 4 ≤ (2 * x.a + -1).natAbs); omega
    have hcases : (2 * x.a + -1).natAbs = 0 ∨ (2 * x.a + -1).natAbs = 1 ∨ (2 * x.a + -1).natAbs = 2 ∨ (2 * x.a + -1).natAbs = 3 := by omega
    rcases hcases with h' | h' | h' | h' <;> rw [h'] at hnat <;> omega
  · have hnat : (2 * x.a).natAbs * (2 * x.a).natAbs = 20 := by have := sq_eq_natAbs_sq (2 * x.a); simp only [Int.add_zero] at h4; omega
    have hlt : (2 * x.a).natAbs < 5 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 5 ≤ (2 * x.a).natAbs) (by omega : 5 ≤ (2 * x.a).natAbs); omega
    have hcases : (2 * x.a).natAbs = 0 ∨ (2 * x.a).natAbs = 1 ∨ (2 * x.a).natAbs = 2 ∨ (2 * x.a).natAbs = 3 ∨ (2 * x.a).natAbs = 4 := by omega
    rcases hcases with h' | h' | h' | h' | h' <;> rw [h'] at hnat <;> omega
  · have hnat : (2 * x.a + 1).natAbs * (2 * x.a + 1).natAbs = 13 := by have := sq_eq_natAbs_sq (2 * x.a + 1); omega
    have hlt : (2 * x.a + 1).natAbs < 4 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 4 ≤ (2 * x.a + 1).natAbs) (by omega : 4 ≤ (2 * x.a + 1).natAbs); omega
    have hcases : (2 * x.a + 1).natAbs = 0 ∨ (2 * x.a + 1).natAbs = 1 ∨ (2 * x.a + 1).natAbs = 2 ∨ (2 * x.a + 1).natAbs = 3 := by omega
    rcases hcases with h' | h' | h' | h' <;> rw [h'] at hnat <;> omega

private theorem irred_of_prime_norm {p : Heegner7} (hn : norm p = 2 ∨ norm p = 7 ∨ norm p = 11) :
    Irreducible p := by
  refine ⟨by change norm p > 1; omega, fun a hd => ?_⟩
  rcases hd with ⟨b, hab⟩
  have h : norm p = norm a * norm b := by rw [hab, norm_mul_h7]
  by_cases ha : norm a = 1
  · exact Or.inl ha
  · right
    have ha2 : norm a ≥ 2 := by
      have : norm a ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at h; omega
      omega
    have hb0 : norm b ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at h; omega
    have hb1 : norm b = 1 := Classical.byContradiction fun hne => by
      have hb2 : norm b ≥ 2 := by omega
      have hle : norm a ≤ 3 ∨ norm b ≤ 3 := Classical.byContradiction fun hge => by
        have := Nat.mul_le_mul (by omega : 4 ≤ norm a) (by omega : 4 ≤ norm b); omega
      rcases hle with h3 | h3
      · have : norm a = 2 ∨ norm a = 3 := by omega
        rcases this with h' | h' <;> (rw [h'] at h; rcases hn with hn' | hn' | hn' <;> omega)
      · have : norm b = 2 ∨ norm b = 3 := by omega
        rcases this with h' | h' <;> (rw [h'] at h; rcases hn with hn' | hn' | hn' <;> omega)
    change norm a = norm p; rw [h, hb1, Nat.mul_one]

theorem W_irred : Irreducible W := irred_of_prime_norm (Or.inl rfl)
theorem Wbar_irred : Irreducible Wbar := irred_of_prime_norm (Or.inl rfl)
theorem pi7_irred : Irreducible pi7 := irred_of_prime_norm (Or.inr (Or.inl rfl))
theorem pi11_irred : Irreducible pi11 := irred_of_prime_norm (Or.inr (Or.inr rfl))
theorem pi11b_irred : Irreducible pi11b := irred_of_prime_norm (Or.inr (Or.inr rfl))

theorem three_irred : Irreducible threeH7 := by
  refine ⟨by decide, fun a hd => ?_⟩
  rcases hd with ⟨b, hab⟩
  have h : 9 = norm a * norm b := by have := norm_mul_h7 a b; rw [← hab] at this; exact this
  by_cases ha : norm a = 1
  · exact Or.inl ha
  · by_cases hb : norm b = 1
    · right; change norm a = 9; rw [hb, Nat.mul_one] at h; omega
    · exfalso
      have ha2 : norm a ≥ 2 := by
        have : norm a ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at h; omega
        omega
      have hb2 : norm b ≥ 2 := by
        have : norm b ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at h; omega
        omega
      have hle : norm a ≤ 3 ∨ norm b ≤ 3 := Classical.byContradiction fun hne => by
        have := Nat.mul_le_mul (by omega : 4 ≤ norm a) (by omega : 4 ≤ norm b); omega
      rcases hle with h3 | h3
      · have : norm a = 2 ∨ norm a = 3 := by omega
        rcases this with h' | h'
        · rw [h'] at h; omega
        · exact no_norm_3 a h'
      · have : norm b = 2 ∨ norm b = 3 := by omega
        rcases this with h' | h'
        · rw [h'] at h; omega
        · exact no_norm_3 b h'

theorem five_irred : Irreducible fiveH7 := by
  refine ⟨by decide, fun a hd => ?_⟩
  rcases hd with ⟨b, hab⟩
  have h : 25 = norm a * norm b := by have := norm_mul_h7 a b; rw [← hab] at this; exact this
  by_cases ha : norm a = 1
  · exact Or.inl ha
  · by_cases hb : norm b = 1
    · right; change norm a = 25; rw [hb, Nat.mul_one] at h; omega
    · exfalso
      have ha2 : norm a ≥ 2 := by
        have : norm a ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at h; omega
        omega
      have hb2 : norm b ≥ 2 := by
        have : norm b ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at h; omega
        omega
      have hle : norm a ≤ 5 ∨ norm b ≤ 5 := Classical.byContradiction fun hne => by
        have := Nat.mul_le_mul (by omega : 6 ≤ norm a) (by omega : 6 ≤ norm b); omega
      rcases hle with h5 | h5
      · have : norm a = 2 ∨ norm a = 3 ∨ norm a = 4 ∨ norm a = 5 := by omega
        rcases this with h' | h' | h' | h'
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · exact no_norm_5 a h'
      · have : norm b = 2 ∨ norm b = 3 ∨ norm b = 4 ∨ norm b = 5 := by omega
        rcases this with h' | h' | h' | h'
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · exact no_norm_5 b h'

theorem W_dvd_iff (x : Heegner7) : Dvd W x ↔ x.a % 2 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have ha := congrArg Heegner7.a hq; simp [W] at ha; omega
  · intro h; refine ⟨⟨x.b + x.a / 2, -(x.a / 2)⟩, ext ?_ ?_⟩
    · show x.a = 0 * (x.b + x.a / 2) - 2 * 1 * (-(x.a / 2)); omega
    · show x.b = 0 * (-(x.a / 2)) + 1 * (x.b + x.a / 2) + 1 * (-(x.a / 2)); omega

theorem Wbar_dvd_iff (x : Heegner7) : Dvd Wbar x ↔ (x.a + x.b) % 2 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have ha := congrArg Heegner7.a hq; have hb := congrArg Heegner7.b hq
    simp [Wbar] at ha hb; omega
  · intro h; refine ⟨⟨-x.b, (x.a + x.b) / 2⟩, ext ?_ ?_⟩
    · show x.a = 1 * (-x.b) - 2 * (-1) * ((x.a + x.b) / 2); omega
    · show x.b = 1 * ((x.a + x.b) / 2) + (-1) * (-x.b) + (-1) * ((x.a + x.b) / 2); omega

theorem pi7_dvd_iff (x : Heegner7) : Dvd pi7 x ↔ (2 * x.a + x.b) % 7 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have ha := congrArg Heegner7.a hq; have hb := congrArg Heegner7.b hq
    simp [pi7] at ha hb; omega
  · intro h; refine ⟨⟨(x.a + 4 * x.b) / 7, -(2 * x.a + x.b) / 7⟩, ext ?_ ?_⟩
    · show x.a = (-1) * ((x.a + 4 * x.b) / 7) - 2 * 2 * (-(2 * x.a + x.b) / 7); omega
    · show x.b = (-1) * (-(2 * x.a + x.b) / 7) + 2 * ((x.a + 4 * x.b) / 7) + 2 * (-(2 * x.a + x.b) / 7); omega

theorem pi11_dvd_iff (x : Heegner7) : Dvd pi11 x ↔ (x.a + 5 * x.b) % 11 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have ha := congrArg Heegner7.a hq; have hb := congrArg Heegner7.b hq
    simp [pi11] at ha hb; omega
  · intro h; refine ⟨⟨(3 * x.a + 4 * x.b) / 11, (x.b - 2 * x.a) / 11⟩, ext ?_ ?_⟩
    · show x.a = 1 * ((3 * x.a + 4 * x.b) / 11) - 2 * 2 * ((x.b - 2 * x.a) / 11); omega
    · show x.b = 1 * ((x.b - 2 * x.a) / 11) + 2 * ((3 * x.a + 4 * x.b) / 11) + 2 * ((x.b - 2 * x.a) / 11); omega

theorem pi11b_dvd_iff (x : Heegner7) : Dvd pi11b x ↔ (x.a + 7 * x.b) % 11 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have ha := congrArg Heegner7.a hq; have hb := congrArg Heegner7.b hq
    simp [pi11b] at ha hb; omega
  · intro h; refine ⟨⟨(x.a - 4 * x.b) / 11, (2 * x.a + 3 * x.b) / 11⟩, ext ?_ ?_⟩
    · show x.a = 3 * ((x.a - 4 * x.b) / 11) - 2 * (-2) * ((2 * x.a + 3 * x.b) / 11); omega
    · show x.b = 3 * ((2 * x.a + 3 * x.b) / 11) + (-2) * ((x.a - 4 * x.b) / 11) + (-2) * ((2 * x.a + 3 * x.b) / 11); omega

private theorem two_eq_W_Wbar : (⟨2, 0⟩ : Heegner7) = W * Wbar := rfl
private theorem eleven_eq_pi11_pi11b : (⟨11, 0⟩ : Heegner7) = pi11 * pi11b := rfl
private theorem seven_eq_neg_pi7_sq : (⟨7, 0⟩ : Heegner7) = -(pi7 * pi7) := rfl
private theorem W_not_dvd_Wbar : ¬ Dvd W Wbar := by rw [W_dvd_iff]; decide
private theorem Wbar_not_dvd_W : ¬ Dvd Wbar W := by rw [Wbar_dvd_iff]; decide
private theorem pi11_not_dvd_pi11b : ¬ Dvd pi11 pi11b := by rw [pi11_dvd_iff]; decide
private theorem pi11b_not_dvd_pi11 : ¬ Dvd pi11b pi11 := by rw [pi11b_dvd_iff]; decide

-- ----------------------------------------------------------------------------
-- SECTION 3A: `p = 11` IN `O_{Q(sqrt(-7))}` (`|x|, |y|, |z| < 25`)
-- ----------------------------------------------------------------------------

-- Generic step for `altSum a b n (mod (a+b)^2)`:
-- For any `a, b : Heegner7`, write `s = a + b` (`a = s - b`):
-- By induction on `n`:
--   `altSum a b n ≡ (-1)^(n-1) * (n * b^(n-1) - (n*(n-1)/2) * s * b^(n-2)) (mod s^2)`
-- We prove `altSum a b 11` mod `s` and mod `s^2` cleanly via `(s - b)^11 + b^11`:
private theorem pow_sub_mod_s2 (s b : Heegner7) :
    ∀ k : Nat, ∃ q : Heegner7,
      (s - b) ^ (k + 1) = (-b) ^ (k + 1) + (⟨(k + 1 : Int), 0⟩ : Heegner7) * s * (-b) ^ k + s ^ 2 * q
  | 0 => ⟨0, by simp [pow_succ, pow_zero]; apply ext <;> simp <;> omega⟩
  | k + 1 => by
    rcases pow_sub_mod_s2 s b k with ⟨q, hq⟩
    let q' := (⟨(k + 1 : Int), 0⟩ : Heegner7) * (-b) ^ k + (s - b) * q
    refine ⟨q', ?_⟩
    rw [pow_succ (s - b) (k + 1), hq]
    have hpow : (-b) ^ (k + 2) = (-b) ^ (k + 1) * (-b) := pow_succ (-b) (k + 1)
    have hpow1 : (-b) ^ (k + 1) = (-b) ^ k * (-b) := pow_succ (-b) k
    have hs2 : s ^ 2 = s * s := by rw [pow_succ, pow_succ, pow_zero, one_mul]
    rw [hpow, hpow1, hs2]; dsimp only [q']
    apply ext <;> simp <;> grind

private theorem altSum11_mod_s (a b : Heegner7) :
    ∃ R : Heegner7, altSum a b 11 = ⟨11, 0⟩ * b ^ 10 + (a + b) * R := by
  let s := a + b
  have ha : a = s - b := by apply ext <;> simp [s] <;> omega
  by_cases hs0 : s = 0
  · have hab : a = -b := by rw [ha, hs0]; apply ext <;> simp
    refine ⟨0, ?_⟩
    have step : ∀ m : Nat, altSum (-b) b (2 * m + 1) = (⟨(2 * m + 1 : Int), 0⟩ : Heegner7) * b ^ (2 * m) := by
      intro m; induction m with
      | zero => simp [altSum, pow_zero]; apply ext <;> simp
      | succ m ih =>
        show (-b) ^ (2 * m + 2) - b * ((-b) ^ (2 * m + 1) - b * altSum (-b) b (2 * m + 1)) = _
        rw [ih, show 2 * m + 2 = 2 * (m + 1) by omega, neg_pow_even b (m + 1), neg_pow_odd b m]
        have h1 : b * -(b ^ (2 * m + 1)) = -(b ^ (2 * m + 2)) := by rw [mul_neg, mul_comm, ← pow_succ]
        have h2 : b * (b * ((⟨(2 * m + 1 : Int), 0⟩ : Heegner7) * b ^ (2 * m))) =
                  (⟨(2 * m + 1 : Int), 0⟩ : Heegner7) * b ^ (2 * m + 2) := by
          have : b ^ (2 * m + 2) = b ^ (2 * m) * (b * b) := by rw [pow_succ, pow_succ, mul_assoc]
          rw [this]; apply ext <;> simp <;> grind
        rw [show b * (-(b ^ (2 * m + 1)) - b * ((⟨(2 * m + 1 : Int), 0⟩ : Heegner7) * b ^ (2 * m))) =
                 b * -(b ^ (2 * m + 1)) - b * (b * ((⟨(2 * m + 1 : Int), 0⟩ : Heegner7) * b ^ (2 * m))) by
              apply ext <;> simp <;> grind]
        rw [h1, h2]
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        apply ext <;> simp <;> grind
    rw [hab, step 5, mul_zero, add_zero]; rfl
  · rcases pow_sub_mod_s2 s b 10 with ⟨q, hq⟩
    have hmul : s * altSum a b 11 = s * (⟨11, 0⟩ * b ^ 10 + s * q) := by
      have h1 : s * altSum a b 11 = a ^ 11 + b ^ 11 := mul_altSum_odd a b 5
      rw [h1, ha, hq, neg_pow_odd b 5, neg_pow_even b 5]
      have hs2 : s ^ 2 = s * s := by rw [pow_succ, pow_succ, pow_zero, one_mul]
      rw [hs2]; apply ext <;> simp <;> grind
    exact ⟨q, mul_left_cancel hs0 hmul⟩

private theorem abel_coprime_11_bounded {a b c : Heegner7} (hc : c ≠ 0) (hcop : IsCoprime a b)
    (hsum_bd : norm (a + b) < 4 * 25 * 25)
    (hprod : (a + b) * altSum a b 11 = (-c) ^ 11) :
    IsCoprime (a + b) (altSum a b 11) := by
  have hsum_ne : a + b ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod
    exact pow_ne_zero (fun h => hc (by rw [← neg_neg c, h, neg_zero'])) 11 hprod.symm
  -- Neither pi11 nor pi11b divides `a + b`! (Wait: if `π ∈ {pi11, pi11b}` divides `a + b`, then
  -- since `norm π = 11`, wait: `norm (a + b) < 2500`, and `π ∣ altSum` has `v_π(altSum) ≥ 1`,
  -- WAIT: could `v_π(altSum) ≥ 2`? No! `v_π(altSum) = 1`! Prove `π^2 ∤ altSum` using mod `s^3`?
  -- EVEN SIMPLER: prove `altSum a b 11 = 11 * b^10 - 55 * s * b^9 + s^2 * q` via `pow_sub_mod_s3`!)
  have pow_sub_mod_s3 : ∀ (s : Heegner7) (k : Nat), ∃ q : Heegner7,
      (s - b) ^ (k + 2) = (-b) ^ (k + 2) + (⟨(k + 2 : Int), 0⟩ : Heegner7) * s * (-b) ^ (k + 1) +
        (⟨(((k + 2) * (k + 1) / 2 : Nat) : Int), 0⟩ : Heegner7) * s ^ 2 * (-b) ^ k + s ^ 3 * q := by
    intro s k; induction k with
    | zero =>
      refine ⟨0, ?_⟩
      apply ext <;> simp [pow_succ, pow_zero] <;> grind
    | succ k ih =>
      rcases ih with ⟨q, hq⟩
      let c2 : Int := (((k + 2) * (k + 1) / 2 : Nat) : Int)
      let c2' : Int := (((k + 3) * (k + 2) / 2 : Nat) : Int)
      have hc2_step : c2' = c2 + (k + 2 : Int) := by
        dsimp only [c2, c2']
        have hdiv : (k + 3) * (k + 2) / 2 = (k + 2) * (k + 1) / 2 + (k + 2) := by
          have : (k + 3) * (k + 2) = (k + 2) * (k + 1) + 2 * (k + 2) := by grind
          rw [this, Nat.add_mul_div_left _ _ (by omega)]
        omega
      refine ⟨⟨c2, 0⟩ * (-b) ^ k + (s - b) * q, ?_⟩
      rw [pow_succ (s - b) (k + 2), hq]
      have h1 : (-b) ^ (k + 3) = (-b) ^ (k + 2) * (-b) := pow_succ (-b) (k + 2)
      have h2 : (-b) ^ (k + 2) = (-b) ^ (k + 1) * (-b) := pow_succ (-b) (k + 1)
      have h3 : (-b) ^ (k + 1) = (-b) ^ k * (-b) := pow_succ (-b) k
      have hs2 : s ^ 2 = s * s := by rw [pow_succ, pow_succ, pow_zero, one_mul]
      have hs3 : s ^ 3 = s * s * s := by rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul]
      rw [h1, h2, h3, hs2, hs3]
      change _ = _ + _ + (⟨c2', 0⟩ : Heegner7) * (s * s) * ((-b) ^ k * -b) + _
      rw [hc2_step]
      apply ext <;> simp <;> grind
  have altSum11_mod_s2 : ∃ q : Heegner7,
      altSum a b 11 = ⟨11, 0⟩ * b ^ 10 - ⟨55, 0⟩ * (a + b) * b ^ 9 + (a + b) ^ 2 * q := by
    let s := a + b
    have ha : a = s - b := by apply ext <;> simp [s] <;> omega
    rcases pow_sub_mod_s3 s 9 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : s * altSum a b 11 = s * (⟨11, 0⟩ * b ^ 10 - ⟨55, 0⟩ * s * b ^ 9 + s ^ 2 * q) := by
      have h1 : s * altSum a b 11 = a ^ 11 + b ^ 11 := mul_altSum_odd a b 5
      rw [h1, ha, hq, neg_pow_odd b 5, neg_pow_even b 5, neg_pow_odd b 4]
      have hs2 : s ^ 2 = s * s := by rw [pow_succ, pow_succ, pow_zero, one_mul]
      have hs3 : s ^ 3 = s * s * s := by rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul]
      rw [hs2, hs3]
      apply ext <;> simp <;> grind
    exact mul_left_cancel hsum_ne hmul
  have no_pi11_div : ∀ {π q : Heegner7}, Irreducible π → norm π = 11 →
      (⟨11, 0⟩ : Heegner7) = π * q → ¬ Dvd π q → ¬ Dvd π (a + b) := by
    intro π q hπ hπn h11 hπnq hπs
    have hπnb : ¬ Dvd π b := fun hπb => by
      have hπa : Dvd π a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hπs hπb
      rcases hcop with ⟨u, v, huv⟩
      exact irred_not_dvd_one hπ (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hπa u) (dvd_mul_of_dvd_right hπb v))
    have hπc : Dvd π (-c) := irreducible_dvd_pow hπ (by rw [← hprod]; exact dvd_mul_of_dvd_left hπs _)
    have hπ11 : Dvd (π ^ 11) ((a + b) * altSum a b 11) := by
      rw [hprod]; rcases hπc with ⟨c', hc'⟩; exact ⟨c' ^ 11, by rw [hc', mul_pow]⟩
    rcases hπs with ⟨k, hk⟩
    rcases altSum11_mod_s2 with ⟨q2, hq2⟩
    let R := q * b ^ 10 - ⟨5, 0⟩ * (π * q) * k * b ^ 9 + π * k ^ 2 * q2
    have halt : altSum a b 11 = π * R := by
      rw [hq2, hk]
      have h55 : (⟨55, 0⟩ : Heegner7) = ⟨5, 0⟩ * ⟨11, 0⟩ := rfl
      rw [h55, h11]; dsimp only [R]; apply ext <;> simp [pow_succ, pow_zero] <;> grind
    have hπnR : ¬ Dvd π R := fun hπR => by
      have hqb10 : Dvd π (q * b ^ 10) := by
        have : q * b ^ 10 = R + ⟨5, 0⟩ * (π * q) * k * b ^ 9 - π * k ^ 2 * q2 := by
          dsimp only [R]; apply ext <;> simp <;> omega
        rw [this]
        refine dvd_sub (dvd_add hπR ?_) ⟨k ^ 2 * q2, by rw [← mul_assoc, mul_assoc]⟩
        exact ⟨⟨5, 0⟩ * q * k * b ^ 9, by apply ext <;> simp <;> grind⟩
      cases irreducible_dvd_mul hπ hqb10 with
      | inl h => exact hπnq h
      | inr h => exact hπnb (irreducible_dvd_pow hπ h)
    have hπ10 : Dvd (π ^ 10) (a + b) := by
      have h9 : Dvd (π ^ 9) (k * R) := by
        rcases hπ11 with ⟨t, ht⟩; refine ⟨t, ?_⟩
        have hmul : π ^ 2 * (k * R) = π ^ 2 * (π ^ 9 * t) := by
          have h1 : π ^ 2 * (k * R) = (π * k) * (π * R) := by rw [pow_succ, pow_succ, pow_zero, one_mul]; apply ext <;> simp <;> grind
          have h2 : π ^ 2 * (π ^ 9 * t) = π ^ 11 * t := by rw [← mul_assoc, ← npow_add]
          rw [h1, ← hk, ← halt, ht, h2]
        exact mul_left_cancel (pow_ne_zero (irred_ne_zero hπ) 2) hmul
      rcases pow_dvd_of_pow_dvd_mul hπ hπnR 9 h9 with ⟨k', hk'⟩
      exact ⟨k', by rw [hk, hk', show π ^ 10 = π * π ^ 9 from by rw [pow_succ, mul_comm], mul_assoc]⟩
    rcases hπ10 with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := fun h0 => hsum_ne (by rw [hm, h0, mul_zero])
    have hnm : norm m ≥ 1 := by have : norm m ≠ 0 := fun h => hm_ne ((norm_eq_zero m).mp h); omega
    have hbd : norm (a + b) = 11 ^ 10 * norm m := by rw [hm, norm_mul_h7, norm_pow_h7, hπn]
    have := Nat.mul_le_mul_left (11 ^ 10) hnm; omega
  have hnp11 : ¬ Dvd pi11 (a + b) := no_pi11_div pi11_irred rfl eleven_eq_pi11_pi11b pi11_not_dvd_pi11b
  have hnp11b : ¬ Dvd pi11b (a + b) := no_pi11_div pi11b_irred rfl (by rw [eleven_eq_pi11_pi11b, mul_comm]) pi11b_not_dvd_pi11
  apply isCoprime_of_no_common_divisor; intro d hd1 hd2
  by_cases h1 : norm d = 1
  · exact h1
  · exfalso
    have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hd1 with ⟨k, hk⟩; rw [zero_mul] at hk; exact hsum_ne hk
    have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
    rcases exists_irreducible_dvd hd_gt with ⟨r, hr, hrd⟩
    have hr1 : Dvd r (a + b) := dvd_trans hrd hd1
    have hr2 : Dvd r (altSum a b 11) := dvd_trans hrd hd2
    rcases altSum11_mod_s a b with ⟨R, hR⟩
    have hr_11b10 : Dvd r (⟨11, 0⟩ * b ^ 10) := by
      have : (⟨11, 0⟩ : Heegner7) * b ^ 10 = altSum a b 11 - (a + b) * R := by
        rw [hR]; apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub hr2 (dvd_mul_of_dvd_left hr1 R)
    cases irreducible_dvd_mul hr hr_11b10 with
    | inl hr11 =>
      rw [eleven_eq_pi11_pi11b] at hr11
      cases irreducible_dvd_mul hr hr11 with
      | inl hp => exact hnp11 (dvd_trans (irred_dvd_irred hr pi11_irred hp) hr1)
      | inr hpb => exact hnp11b (dvd_trans (irred_dvd_irred hr pi11b_irred hpb) hr1)
    | inr hrb10 =>
      have hrb : Dvd r b := irreducible_dvd_pow hr hrb10
      have hra : Dvd r a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hr1 hrb
      rcases hcop with ⟨u, v, huv⟩
      exact irred_not_dvd_one hr (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hra u) (dvd_mul_of_dvd_right hrb v))

private theorem mem_h7Disk2 {t : Heegner7} (ht0 : t ≠ 0) (ht : norm t ≤ 2) : t ∈ h7Disk2 := by
  have h4 := four_norm_h7 t
  have h1 := sq_nonneg (2 * t.a + t.b); have h2 := sq_nonneg t.b
  have hb : t.b.natAbs ≤ 1 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 2 ≤ t.b.natAbs) (by omega : 2 ≤ t.b.natAbs)
    have := sq_eq_natAbs_sq t.b; omega
  have ha : t.a.natAbs ≤ 1 := Classical.byContradiction fun hgt => by
    have h2ab : (2 * t.a + t.b).natAbs ≤ 2 := Classical.byContradiction fun hgt' => by
      have := Nat.mul_le_mul (by omega : 3 ≤ (2 * t.a + t.b).natAbs) (by omega : 3 ≤ (2 * t.a + t.b).natAbs)
      have := sq_eq_natAbs_sq (2 * t.a + t.b); omega
    omega
  have hm := mem_h7Disk ht0 ht ha hb
  have hsub : (h7Disk 2 1 1).all (fun z => decide (z ∈ h7Disk2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hsub t hm)

private theorem mem_h7Disk2Pos {t : Heegner7} (hpos : t.a > 0 ∨ (t.a = 0 ∧ t.b > 0)) (ht : norm t ≤ 2) :
    t ∈ h7Disk2Pos := by
  have ht0 : t ≠ 0 := fun h => by subst h; simp at hpos
  have hm := mem_h7Disk2 ht0 ht
  simp only [h7Disk2, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | (simp at hpos)

/-- **Complete Formal Elimination of `p = 11` over `O_{Q(sqrt(-7))}` below cutoff `|x|,|y|,|z| < 25`**! -/
theorem flt_eleven_bounded {x y z : Heegner7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 25 * 25) (hby : norm y < 25 * 25) (hbz : norm z < 25 * 25)
    (heq : x ^ 11 + y ^ 11 = z ^ 11) : False := by
  let w : Heegner7 := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 25 * 25 := by rw [norm_neg_h7]; exact hbz
  have hsym : x ^ 11 + y ^ 11 + w ^ 11 = 0 := by
    have : w ^ 11 = (-(z ^ 11) : Heegner7) := neg_pow_odd z 5
    rw [this, ← heq, add_neg_cancel]
  have hyw : IsCoprime y w := isCoprime_neg_right hyz
  have hwx : IsCoprime w x := isCoprime_neg_left hzx
  have extract : ∀ {u v r : Heegner7}, r ≠ 0 → IsCoprime u v →
      norm u < 25 * 25 → norm v < 25 * 25 → u ^ 11 + v ^ 11 + r ^ 11 = 0 →
      ∃ t : Heegner7, t ≠ 0 ∧ norm t ≤ 2 ∧ u + v = t ^ 11 := by
    intro u v r hr hcop hu hv h0
    have hprod : (u + v) * altSum u v 11 = (-r) ^ 11 := by
      rw [mul_altSum_odd u v 5, neg_pow_odd r 5]
      change u ^ 11 + v ^ 11 = -(r ^ 11)
      have hr' := congrArg Heegner7.a h0; have hi' := congrArg Heegner7.b h0
      simp only [a_add, b_add] at hr' hi'; change _ = (0 : Int) at hr' hi'
      apply ext <;> simp only [a_add, b_add, a_neg, b_neg] <;> omega
    have hsum_ne : u + v ≠ 0 := fun h0' => by
      rw [h0', zero_mul] at hprod
      exact pow_ne_zero (fun h => hr (by rw [← neg_neg r, h, neg_zero'])) 11 hprod.symm
    have hsum_bd : norm (u + v) < 4 * 25 * 25 := by have := norm_para_h7 u v; omega
    have hcop_f := abel_coprime_11_bounded hr hcop hsum_bd hprod
    rcases coprime_mul_eq_pow (k := 11) (by omega) hsum_ne hcop_f hprod with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_11 : u0 ^ 11 = u0 := by rcases unit_cases ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with rfl | rfl <;> rfl
    let t := u0 * t0
    have ht_eq : u + v = t ^ 11 := by dsimp only [t]; rw [htu0, mul_pow, hu0_11]
    have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht_eq, h0']; decide)
    have ht_bd : norm t ≤ 2 := Classical.byContradiction fun hgt => by
      have h311 : 3 ^ 11 ≤ norm t ^ 11 := Nat.pow_le_pow_left (by omega : 3 ≤ norm t) 11
      have hnm : norm (u + v) = norm t ^ 11 := by rw [ht_eq, norm_pow_h7]
      omega
    exact ⟨t, ht_ne, ht_bd, ht_eq⟩
  rcases extract hx hyw hby hbw (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) with ⟨ta, hta_ne, hta_bd, hta⟩
  rcases extract hy hwx hbw hbx (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) with ⟨tb, htb_ne, htb_bd, htb⟩
  rcases extract hw hxy hbx hby hsym with ⟨tc, htc_ne, htc_bd, htc⟩
  rcases exists_sign_pos hta_ne with ⟨u, hu, hpos⟩
  have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
  have hu11 : u ^ 11 = u := by rcases hu with rfl | rfl <;> rfl
  have hu_ne : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
  let x' := u * x; let y' := u * y; let w' := u * w
  let ta' := u * ta; let tb' := u * tb; let tc' := u * tc
  have hx' : x' ≠ 0 := mul_ne_zero' hu_ne hx
  have hy' : y' ≠ 0 := mul_ne_zero' hu_ne hy
  have hw' : w' ≠ 0 := mul_ne_zero' hu_ne hw
  have hta'_eq : y' + w' = ta' ^ 11 := by dsimp only [y', w', ta']; rw [← left_distrib, hta, mul_pow, hu11]
  have htb'_eq : w' + x' = tb' ^ 11 := by dsimp only [w', x', tb']; rw [← left_distrib, htb, mul_pow, hu11]
  have htc'_eq : x' + y' = tc' ^ 11 := by dsimp only [x', y', tc']; rw [← left_distrib, htc, mul_pow, hu11]
  have hsym' : x' ^ 11 + y' ^ 11 + w' ^ 11 = 0 := by
    have : x' ^ 11 + y' ^ 11 + w' ^ 11 = u ^ 11 * (x ^ 11 + y ^ 11 + w ^ 11) := by
      simp only [x', y', w', mul_pow, left_distrib]
    rw [this, hsym, mul_zero]
  have hsx : ta' ^ 11 ∈ h7Disk2Pos.map (fun t => t ^ 11) := List.mem_map.mpr ⟨ta', mem_h7Disk2Pos hpos (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact hta_bd), rfl⟩
  have hsy : tb' ^ 11 ∈ h7Disk2.map (fun t => t ^ 11) := List.mem_map.mpr ⟨tb', mem_h7Disk2 (mul_ne_zero' hu_ne htb_ne) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htb_bd), rfl⟩
  have hsz : tc' ^ 11 ∈ h7Disk2.map (fun t => t ^ 11) := List.mem_map.mpr ⟨tc', mem_h7Disk2 (mul_ne_zero' hu_ne htc_ne) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htc_bd), rfl⟩
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h7_p11_abel_check _ hsx) _ hsy) _ hsz
  unfold checkH7Abel11 at hchk; dsimp only at hchk
  rw [← hta'_eq, ← htb'_eq, ← htc'_eq] at hchk
  have ha1 : (w' + x').a + (x' + y').a - (y' + w').a = 2 * x'.a := by simp only [a_add]; omega
  have hb1 : (w' + x').b + (x' + y').b - (y' + w').b = 2 * x'.b := by simp only [b_add]; omega
  have ha2 : (x' + y').a + (y' + w').a - (w' + x').a = 2 * y'.a := by simp only [a_add]; omega
  have hb2 : (x' + y').b + (y' + w').b - (w' + x').b = 2 * y'.b := by simp only [b_add]; omega
  have ha3 : (y' + w').a + (w' + x').a - (x' + y').a = 2 * w'.a := by simp only [a_add]; omega
  have hb3 : (y' + w').b + (w' + x').b - (x' + y').b = 2 * w'.b := by simp only [b_add]; omega
  rw [ha1, hb1, ha2, hb2, ha3, hb3] at hchk
  have hm1 : (2 * x'.a) % 2 = 0 := by omega
  have hm2 : (2 * x'.b) % 2 = 0 := by omega
  have hdx : (⟨(2 * x'.a) / 2, (2 * x'.b) / 2⟩ : Heegner7) = x' := by apply ext <;> simp <;> omega
  have hdy : (⟨(2 * y'.a) / 2, (2 * y'.b) / 2⟩ : Heegner7) = y' := by apply ext <;> simp <;> omega
  have hdz : (⟨(2 * w'.a) / 2, (2 * w'.b) / 2⟩ : Heegner7) = w' := by apply ext <;> simp <;> omega
  simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
             beq_false_of_ne hx', beq_false_of_ne hy', beq_false_of_ne hw',
             Bool.or_self, Bool.false_eq_true, hsym', bne_self_eq_false] at hchk

-- ----------------------------------------------------------------------------
-- SECTION 3B: `p = 7` IN `O_{Q(sqrt(-7))}` (`|x|, |y|, |z| < 198`, RAMIFIED `pi7`)
-- ----------------------------------------------------------------------------

private theorem altSum7_expand_h7 (s b : Heegner7) :
    altSum (s - b) b 7 = ⟨7, 0⟩ * b ^ 6 +
      s * (s ^ 5 - ⟨7, 0⟩ * s ^ 4 * b + ⟨21, 0⟩ * s ^ 3 * b ^ 2 -
           ⟨35, 0⟩ * s ^ 2 * b ^ 3 + ⟨35, 0⟩ * s * b ^ 4 - ⟨21, 0⟩ * b ^ 5) := by
  apply ext <;> simp [altSum, a_pow0_h7, b_pow0_h7, a_powS_h7, b_powS_h7] <;> grind

private theorem abel_split_7_h7 {a b c : Heegner7} (hc : c ≠ 0) (hcop : IsCoprime a b)
    (hprod : (a + b) * altSum a b 7 = (-c) ^ 7) :
    (¬ Dvd pi7 (a + b) ∧ ∃ t : Heegner7, a + b = t ^ 7) ∨
    (Dvd pi7 (a + b) ∧ ∃ t : Heegner7, a + b = pi7 ^ 5 * t ^ 7) := by
  have hsum_ne : a + b ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod
    exact pow_ne_zero (fun h => hc (by rw [← neg_neg c, h, neg_zero'])) 7 hprod.symm
  have hno_other : ∀ q : Heegner7, Irreducible q → Dvd q (a + b) → Dvd q (altSum a b 7) → Dvd pi7 q := by
    intro q hq hq1 hq2
    have hq_7b6 : Dvd q (⟨7, 0⟩ * b ^ 6) := by
      have ha_eq : a = (a + b) - b := by apply ext <;> simp <;> omega
      have hexp := altSum7_expand_h7 (a + b) b; rw [← ha_eq] at hexp
      have hdiff : (⟨7, 0⟩ : Heegner7) * b ^ 6 = altSum a b 7 -
        (a + b) * ((a + b) ^ 5 - ⟨7, 0⟩ * (a + b) ^ 4 * b + ⟨21, 0⟩ * (a + b) ^ 3 * b ^ 2 -
          ⟨35, 0⟩ * (a + b) ^ 2 * b ^ 3 + ⟨35, 0⟩ * (a + b) * b ^ 4 - ⟨21, 0⟩ * b ^ 5) := by
        rw [hexp]; apply ext <;> simp <;> omega
      rw [hdiff]; exact dvd_sub hq2 (dvd_mul_of_dvd_left hq1 _)
    cases irreducible_dvd_mul hq hq_7b6 with
    | inl hq7 =>
      rw [seven_eq_neg_pi7_sq, dvd_neg_iff] at hq7
      have hqp : Dvd q pi7 := by cases irreducible_dvd_mul hq hq7 with | inl h => exact h | inr h => exact h
      exact irred_dvd_irred hq pi7_irred hqp
    | inr hqb6 =>
      have hqb : Dvd q b := irreducible_dvd_pow hq hqb6
      have hqa : Dvd q a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hq1 hqb
      rcases hcop with ⟨u, v, huv⟩
      exact absurd (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqa u) (dvd_mul_of_dvd_right hqb v))
                   (irred_not_dvd_one hq)
  by_cases h7 : Dvd pi7 (a + b)
  · right; refine ⟨h7, ?_⟩
    have h7c : Dvd pi7 (-c) := irreducible_dvd_pow pi7_irred (by rw [← hprod]; exact dvd_mul_of_dvd_left h7 _)
    rcases h7c with ⟨c', hc'⟩
    have h77 : Dvd (pi7 ^ 7) ((a + b) * altSum a b 7) := by
      rw [hprod]; exact ⟨c' ^ 7, by rw [hc', mul_pow]⟩
    have h7nb : ¬ Dvd pi7 b := fun h7b => by
      have h7a : Dvd pi7 a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h7 h7b
      rcases hcop with ⟨u, v, huv⟩
      exact irred_not_dvd_one pi7_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h7a u) (dvd_mul_of_dvd_right h7b v))
    rcases h7 with ⟨k, hk⟩
    have h7_alt : ∃ q : Heegner7, altSum a b 7 = pi7 ^ 2 * q ∧ ¬ Dvd pi7 q := by
      have ha_eq : a = pi7 * k - b := by rw [← hk]; apply ext <;> simp <;> omega
      have hexp := altSum7_expand_h7 (pi7 * k) b; rw [← ha_eq] at hexp
      let R := k * (pi7 ^ 3 * k ^ 5 + pi7 ^ 4 * k ^ 4 * b - ⟨3, 0⟩ * pi7 ^ 3 * k ^ 3 * b ^ 2 +
                    ⟨5, 0⟩ * pi7 ^ 2 * k ^ 2 * b ^ 3 - ⟨5, 0⟩ * pi7 * k * b ^ 4 + ⟨3, 0⟩ * b ^ 5)
      have hR : altSum a b 7 = pi7 ^ 2 * (-(b ^ 6) + pi7 * R) := by
        rw [hexp]; apply ext <;> simp [R, pi7, pow_succ, pow_zero] <;> grind
      refine ⟨-(b ^ 6) + pi7 * R, hR, fun h7q => h7nb ?_⟩
      have h7b6 : Dvd pi7 (b ^ 6) := by
        have : b ^ 6 = pi7 * R - (-(b ^ 6) + pi7 * R) := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub ⟨R, rfl⟩ h7q
      exact irreducible_dvd_pow pi7_irred h7b6
    rcases h7_alt with ⟨q, hq, h7nq⟩
    have h74 : Dvd (pi7 ^ 4) (k * q) := by
      rcases h77 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have hmul : pi7 ^ 3 * (k * q) = pi7 ^ 3 * (pi7 ^ 4 * t) := by
        have h1 : pi7 ^ 3 * (k * q) = (pi7 * k) * (pi7 ^ 2 * q) := by apply ext <;> simp [pi7, pow_succ, pow_zero] <;> grind
        have h2 : pi7 ^ 3 * (pi7 ^ 4 * t) = pi7 ^ 7 * t := by rw [← mul_assoc, ← npow_add]
        rw [h1, ← hk, ← hq, ht, h2]
      exact mul_left_cancel (pow_ne_zero (irred_ne_zero pi7_irred) 3) hmul
    rcases pow_dvd_of_pow_dvd_mul pi7_irred h7nq 4 h74 with ⟨s', hs'⟩
    have hs'_eq : a + b = pi7 ^ 5 * s' := by
      rw [hk, hs', show pi7 ^ 5 = pi7 * pi7 ^ 4 from by rw [pow_succ, mul_comm], mul_assoc]
    have hs'_ne : s' ≠ 0 := fun h0 => hsum_ne (by rw [hs'_eq, h0, mul_zero])
    have hcop_sq : IsCoprime s' q := by
      apply isCoprime_of_no_common_divisor; intro d hds hdq
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hds with ⟨m, hm⟩; rw [zero_mul] at hm; exact hs'_ne hm
        have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
        rcases exists_irreducible_dvd hd_gt with ⟨r, hr, hrd⟩
        have hr1 : Dvd r (a + b) := dvd_trans (dvd_trans hrd hds) ⟨pi7 ^ 5, by rw [hs'_eq, mul_comm]⟩
        have hr2 : Dvd r (altSum a b 7) := dvd_trans (dvd_trans hrd hdq) ⟨pi7 ^ 2, by rw [hq, mul_comm]⟩
        exact h7nq (dvd_trans (hno_other r hr hr1 hr2) (dvd_trans hrd hdq))
    have hprod' : s' * q = c' ^ 7 := by
      have hmul : pi7 ^ 7 * (s' * q) = pi7 ^ 7 * (c' ^ 7) := by
        have h1 : pi7 ^ 7 * (s' * q) = (pi7 ^ 5 * s') * (pi7 ^ 2 * q) := by
          have : pi7 ^ 7 = pi7 ^ 5 * pi7 ^ 2 := by rw [← npow_add]
          rw [this]; apply ext <;> simp <;> grind
        rw [h1, ← hs'_eq, ← hq, hprod, hc', mul_pow]
      exact mul_left_cancel (pow_ne_zero (irred_ne_zero pi7_irred) 7) hmul
    rcases coprime_mul_eq_pow (k := 7) (by omega) hs'_ne hcop_sq hprod' with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_7 : u0 ^ 7 = u0 := by rcases unit_cases ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with rfl | rfl <;> rfl
    exact ⟨u0 * t0, by rw [hs'_eq, htu0, mul_pow, hu0_7]⟩
  · left; refine ⟨h7, ?_⟩
    have hcop_f : IsCoprime (a + b) (altSum a b 7) := by
      apply isCoprime_of_no_common_divisor; intro d hd1 hd2
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hd1 with ⟨m, hm⟩; rw [zero_mul] at hm; exact hsum_ne hm
        have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
        rcases exists_irreducible_dvd hd_gt with ⟨r, hr, hrd⟩
        exact h7 (dvd_trans (hno_other r hr (dvd_trans hrd hd1) (dvd_trans hrd hd2)) (dvd_trans hrd hd1))
    rcases coprime_mul_eq_pow (k := 7) (by omega) hsum_ne hcop_f hprod with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_7 : u0 ^ 7 = u0 := by rcases unit_cases ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with rfl | rfl <;> rfl
    exact ⟨u0 * t0, by rw [htu0, mul_pow, hu0_7]⟩

def h7Disk4 : List Heegner7 := h7Disk 4 2 1
def h7Disk4Pos : List Heegner7 :=
  h7Disk4.filter (fun z => decide (z.a > 0) || (decide (z.a = 0) && decide (z.b > 0)))

private theorem mem_h7Disk4 {t : Heegner7} (ht0 : t ≠ 0) (ht : norm t ≤ 4) : t ∈ h7Disk4 := by
  have h4 := four_norm_h7 t
  have h1 := sq_nonneg (2 * t.a + t.b); have h2 := sq_nonneg t.b
  have hb : t.b.natAbs ≤ 1 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 2 ≤ t.b.natAbs) (by omega : 2 ≤ t.b.natAbs)
    have := sq_eq_natAbs_sq t.b; omega
  have ha : t.a.natAbs ≤ 2 := Classical.byContradiction fun hgt => by
    have h2ab : (2 * t.a + t.b).natAbs ≤ 4 := Classical.byContradiction fun hgt' => by
      have := Nat.mul_le_mul (by omega : 5 ≤ (2 * t.a + t.b).natAbs) (by omega : 5 ≤ (2 * t.a + t.b).natAbs)
      have := sq_eq_natAbs_sq (2 * t.a + t.b); omega
    omega
  exact mem_h7Disk ht0 ht ha hb

def h7S7Pos : List Heegner7 := h7Disk4Pos.map (fun t => t ^ 7) ++ [pi7 ^ 5]
def h7S7All : List Heegner7 := h7Disk4.map (fun t => t ^ 7) ++ [pi7 ^ 5, -(pi7 ^ 5)]

def checkH7Abel7 (sx sy sz : Heegner7) : Bool :=
  let tx_a := sy.a + sz.a - sx.a
  let tx_b := sy.b + sz.b - sx.b
  if tx_a % 2 == 0 && tx_b % 2 == 0 then
    let x : Heegner7 := ⟨tx_a / 2, tx_b / 2⟩
    let y : Heegner7 := ⟨(sz.a + sx.a - sy.a) / 2, (sz.b + sx.b - sy.b) / 2⟩
    let z : Heegner7 := ⟨(sx.a + sy.a - sz.a) / 2, (sx.b + sy.b - sz.b) / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 7 + y ^ 7 + z ^ 7 != 0)
  else true

theorem h7_p7_abel_check :
    h7S7Pos.all (fun sx => h7S7All.all (fun sy => h7S7All.all (fun sz => checkH7Abel7 sx sy sz))) = true := by
  decide

/-- **Complete Formal Elimination of `p = 7` over `O_{Q(sqrt(-7))}` below cutoff `|x|,|y|,|z| < 198`**! -/
theorem flt_seven_bounded {x y z : Heegner7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 198 * 198) (hby : norm y < 198 * 198) (hbz : norm z < 198 * 198)
    (heq : x ^ 7 + y ^ 7 = z ^ 7) : False := by
  let w : Heegner7 := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 198 * 198 := by rw [norm_neg_h7]; exact hbz
  have hsym : x ^ 7 + y ^ 7 + w ^ 7 = 0 := by
    have : w ^ 7 = (-(z ^ 7) : Heegner7) := neg_pow_odd z 3
    rw [this, ← heq, add_neg_cancel]
  have hyw : IsCoprime y w := isCoprime_neg_right hyz
  have hwx : IsCoprime w x := isCoprime_neg_left hzx
  have extract : ∀ {u v r : Heegner7}, r ≠ 0 → IsCoprime u v →
      norm u < 198 * 198 → norm v < 198 * 198 → u ^ 7 + v ^ 7 + r ^ 7 = 0 →
      (∃ t : Heegner7, t ≠ 0 ∧ norm t ≤ 4 ∧ u + v = t ^ 7) ∨
      (u + v = pi7 ^ 5 ∨ u + v = -(pi7 ^ 5)) := by
    intro u v r hr hcop hu hv h0
    have hprod : (u + v) * altSum u v 7 = (-r) ^ 7 := by
      rw [mul_altSum_odd u v 3, neg_pow_odd r 3]
      change u ^ 7 + v ^ 7 = -(r ^ 7)
      have hr' := congrArg Heegner7.a h0; have hi' := congrArg Heegner7.b h0
      simp only [a_add, b_add] at hr' hi'; change _ = (0 : Int) at hr' hi'
      apply ext <;> simp only [a_add, b_add, a_neg, b_neg] <;> omega
    have hsum_ne : u + v ≠ 0 := fun h0' => by
      rw [h0', zero_mul] at hprod
      exact pow_ne_zero (fun h => hr (by rw [← neg_neg r, h, neg_zero'])) 7 hprod.symm
    have hsum_bd : norm (u + v) < 4 * 198 * 198 := by have := norm_para_h7 u v; omega
    rcases abel_split_7_h7 hr hcop hprod with ⟨_, t, ht⟩ | ⟨_, t, ht⟩
    · left
      have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht, h0']; decide)
      have ht_le5 : norm t ≤ 5 := Classical.byContradiction fun hgt => by
        have h67 : 6 ^ 7 ≤ norm t ^ 7 := Nat.pow_le_pow_left (by omega : 6 ≤ norm t) 7
        have hnm : norm (u + v) = norm t ^ 7 := by rw [ht, norm_pow_h7]
        omega
      have ht_le4 : norm t ≤ 4 := by
        have hne5 := no_norm_5 t; omega
      exact ⟨t, ht_ne, ht_le4, ht⟩
    · right
      have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht, h0']; decide)
      have hnt_pos : norm t ≥ 1 := by have : norm t ≠ 0 := fun h => ht_ne ((norm_eq_zero t).mp h); omega
      have hnt1 : norm t = 1 := Classical.byContradiction fun hne => by
        have h27 : 2 ^ 7 ≤ norm t ^ 7 := Nat.pow_le_pow_left (by omega : 2 ≤ norm t) 7
        have hnm : norm (u + v) = 7 ^ 5 * norm t ^ 7 := by rw [ht, norm_mul_h7, norm_pow_h7, norm_pow_h7]; rfl
        have := Nat.mul_le_mul_left (7 ^ 5) h27; omega
      rcases unit_cases hnt1 with rfl | rfl
      · left; rw [ht]; decide
      · right; rw [ht]; decide
  have e1 := extract hx hyw hby hbw (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega)
  have e2 := extract hy hwx hbw hbx (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega)
  have e3 := extract hw hxy hbx hby hsym
  have ⟨u, hu, hu_pos⟩ : ∃ u : Heegner7, (u = 1 ∨ u = -1) ∧ u * (y + w) ∈ h7S7Pos := by
    rcases e1 with ⟨t, ht0, htn, ht⟩ | (h | h)
    · rcases exists_sign_pos ht0 with ⟨u, hu, hpos⟩
      have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
      have hu7 : u ^ 7 = u := by rcases hu with rfl | rfl <;> rfl
      have htu0 : u * t ≠ 0 := mul_ne_zero' (by rcases hu with rfl | rfl <;> decide) ht0
      have hflt : (decide ((u * t).a > 0) || (decide ((u * t).a = 0) && decide ((u * t).b > 0))) = true := by
        rcases hpos with h1 | ⟨h1, h2⟩
        · rw [decide_eq_true h1]; rfl
        · rw [decide_eq_true h1, decide_eq_true h2]; simp only [Bool.and_true, Bool.or_true]
      refine ⟨u, hu, List.mem_append_left _ (List.mem_map.mpr ⟨u * t, List.mem_filter.mpr ⟨mem_h7Disk4 htu0 (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htn), hflt⟩, ?_⟩)⟩
      rw [ht, mul_pow, hu7]
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]; exact List.mem_append_right _ (by decide)⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; exact List.mem_append_right _ (by decide)⟩
  have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
  have hu7 : u ^ 7 = u := by rcases hu with rfl | rfl <;> rfl
  have hu_ne : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
  have to_all : ∀ {s : Heegner7},
      ((∃ t : Heegner7, t ≠ 0 ∧ norm t ≤ 4 ∧ s = t ^ 7) ∨ (s = pi7 ^ 5 ∨ s = -(pi7 ^ 5))) →
      u * s ∈ h7S7All := by
    intro s hs
    rcases hs with ⟨t, ht0, htn, ht⟩ | (h | h)
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨u * t, mem_h7Disk4 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htn), ?_⟩)
      rw [ht, mul_pow, hu7]
    · refine List.mem_append_right _ ?_; rw [h]; rcases hu with rfl | rfl <;> decide
    · refine List.mem_append_right _ ?_; rw [h]; rcases hu with rfl | rfl <;> decide
  let x' := u * x; let y' := u * y; let w' := u * w
  have hx' : x' ≠ 0 := mul_ne_zero' hu_ne hx
  have hy' : y' ≠ 0 := mul_ne_zero' hu_ne hy
  have hw' : w' ≠ 0 := mul_ne_zero' hu_ne hw
  have hsym' : x' ^ 7 + y' ^ 7 + w' ^ 7 = 0 := by
    have : x' ^ 7 + y' ^ 7 + w' ^ 7 = u ^ 7 * (x ^ 7 + y ^ 7 + w ^ 7) := by
      simp only [x', y', w', mul_pow, left_distrib]
    rw [this, hsym, mul_zero]
  have hsx : y' + w' ∈ h7S7Pos := by rw [← left_distrib]; exact hu_pos
  have hsy : w' + x' ∈ h7S7All := by rw [← left_distrib]; exact to_all e2
  have hsz : x' + y' ∈ h7S7All := by rw [← left_distrib]; exact to_all e3
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h7_p7_abel_check _ hsx) _ hsy) _ hsz
  unfold checkH7Abel7 at hchk; dsimp only at hchk
  have ha1 : (w' + x').a + (x' + y').a - (y' + w').a = 2 * x'.a := by simp only [a_add]; omega
  have hb1 : (w' + x').b + (x' + y').b - (y' + w').b = 2 * x'.b := by simp only [b_add]; omega
  have ha2 : (x' + y').a + (y' + w').a - (w' + x').a = 2 * y'.a := by simp only [a_add]; omega
  have hb2 : (x' + y').b + (y' + w').b - (w' + x').b = 2 * y'.b := by simp only [b_add]; omega
  have ha3 : (y' + w').a + (w' + x').a - (x' + y').a = 2 * w'.a := by simp only [a_add]; omega
  have hb3 : (y' + w').b + (w' + x').b - (x' + y').b = 2 * w'.b := by simp only [b_add]; omega
  rw [ha1, hb1, ha2, hb2, ha3, hb3] at hchk
  have hm1 : (2 * x'.a) % 2 = 0 := by omega
  have hm2 : (2 * x'.b) % 2 = 0 := by omega
  have hdx : (⟨(2 * x'.a) / 2, (2 * x'.b) / 2⟩ : Heegner7) = x' := by apply ext <;> simp <;> omega
  have hdy : (⟨(2 * y'.a) / 2, (2 * y'.b) / 2⟩ : Heegner7) = y' := by apply ext <;> simp <;> omega
  have hdz : (⟨(2 * w'.a) / 2, (2 * w'.b) / 2⟩ : Heegner7) = w' := by apply ext <;> simp <;> omega
  simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
             beq_false_of_ne hx', beq_false_of_ne hy', beq_false_of_ne hw',
             Bool.or_self, Bool.false_eq_true, hsym', bne_self_eq_false] at hchk

-- ----------------------------------------------------------------------------
-- SECTION 3C: `p = 5` IN `O_{Q(sqrt(-7))}` (`|x|, |y|, |z| < 3506`, MOD 11 BUCKETS)
-- ----------------------------------------------------------------------------

private theorem pow5_mod11_h7 :
    (List.range 11).all (fun a => (List.range 11).all (fun b => (List.range 11).all (fun c =>
      if a == 0 || b == 0 || c == 0 then true
      else ((a ^ 5 + b ^ 5 + c ^ 5) % 11 != 0)))) = true := by decide

private theorem mod11_ring_p_h7 (x y : Heegner7) :
    ((x * y).a + 5 * (x * y).b) % 11 =
    (((x.a + 5 * x.b) % 11) * ((y.a + 5 * y.b) % 11)) % 11 := by
  have hid : (x * y).a + 5 * (x * y).b =
      (x.a + 5 * x.b) * (y.a + 5 * y.b) - 22 * (x.b * y.b) := by
    simp only [a_mul, b_mul]; grind
  rw [hid, Int.sub_emod, show (22 : Int) * (x.b * y.b) = 11 * (2 * (x.b * y.b)) by grind,
      Int.mul_emod_right 11, Int.sub_zero, Int.emod_emod, Int.mul_emod]

private theorem mod11_ring_m_h7 (x y : Heegner7) :
    ((x * y).a + 7 * (x * y).b) % 11 =
    (((x.a + 7 * x.b) % 11) * ((y.a + 7 * y.b) % 11)) % 11 := by
  have hid : (x * y).a + 7 * (x * y).b =
      (x.a + 7 * x.b) * (y.a + 7 * y.b) - 44 * (x.b * y.b) := by
    simp only [a_mul, b_mul]; grind
  rw [hid, Int.sub_emod, show (44 : Int) * (x.b * y.b) = 11 * (4 * (x.b * y.b)) by grind,
      Int.mul_emod_right 11, Int.sub_zero, Int.emod_emod, Int.mul_emod]

private theorem mod11_pow5_p_h7 (x : Heegner7) :
    ((x ^ 5).a + 5 * (x ^ 5).b) % 11 = (((x.a + 5 * x.b) % 11) ^ 5) % 11 := by
  have h5 : x ^ 5 = x * (x * (x * (x * x))) := by
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, mul_assoc, mul_assoc]
  rw [h5, mod11_ring_p_h7, mod11_ring_p_h7, mod11_ring_p_h7, mod11_ring_p_h7]
  generalize (x.a + 5 * x.b) % 11 = r
  have hstep : ∀ a b : Int, (a * (b % 11)) % 11 = (a * b) % 11 := fun a b => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [hstep r (r * r), hstep r (r * (r * r)), hstep r (r * (r * (r * r)))]
  have hr5 : r * (r * (r * (r * r))) = r ^ 5 := by grind
  rw [hr5]

private theorem mod11_pow5_m_h7 (x : Heegner7) :
    ((x ^ 5).a + 7 * (x ^ 5).b) % 11 = (((x.a + 7 * x.b) % 11) ^ 5) % 11 := by
  have h5 : x ^ 5 = x * (x * (x * (x * x))) := by
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, mul_assoc, mul_assoc]
  rw [h5, mod11_ring_m_h7, mod11_ring_m_h7, mod11_ring_m_h7, mod11_ring_m_h7]
  generalize (x.a + 7 * x.b) % 11 = r
  have hstep : ∀ a b : Int, (a * (b % 11)) % 11 = (a * b) % 11 := fun a b => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [hstep r (r * r), hstep r (r * (r * r)), hstep r (r * (r * (r * r)))]
  have hr5 : r * (r * (r * (r * r))) = r ^ 5 := by grind
  rw [hr5]

theorem sophie_germain_mod11_h7 {a b c : Heegner7} (h : a ^ 5 + b ^ 5 + c ^ 5 = 0) :
    (Dvd pi11 a ∨ Dvd pi11 b ∨ Dvd pi11 c) ∧ (Dvd pi11b a ∨ Dvd pi11b b ∨ Dvd pi11b c) := by
  have check_nat : ∀ r1 r2 r3 : Nat, r1 < 11 → r2 < 11 → r3 < 11 →
      (r1 ^ 5 + r2 ^ 5 + r3 ^ 5) % 11 = 0 → r1 = 0 ∨ r2 = 0 ∨ r3 = 0 := by
    intro r1 r2 r3 h1 h2 h3 hsum
    have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pow5_mod11_h7 r1 (List.mem_range.mpr h1)) r2 (List.mem_range.mpr h2)) r3 (List.mem_range.mpr h3)
    by_cases hz : r1 = 0 ∨ r2 = 0 ∨ r3 = 0
    · exact hz
    · have hne1 : r1 ≠ 0 := fun h' => hz (Or.inl h')
      have hne2 : r2 ≠ 0 := fun h' => hz (Or.inr (Or.inl h'))
      have hne3 : r3 ≠ 0 := fun h' => hz (Or.inr (Or.inr h'))
      simp [hne1, hne2, hne3, hsum] at hc
  constructor
  · have ha := congrArg Heegner7.a h; have hb := congrArg Heegner7.b h
    simp only [a_add, b_add] at ha hb; change _ = (0 : Int) at ha hb
    have hsum0 : ((a ^ 5).a + 5 * (a ^ 5).b) + ((b ^ 5).a + 5 * (b ^ 5).b) +
                 ((c ^ 5).a + 5 * (c ^ 5).b) = 0 := by omega
    have hm : (((a.a + 5 * a.b) % 11) ^ 5 + ((b.a + 5 * b.b) % 11) ^ 5 +
               ((c.a + 5 * c.b) % 11) ^ 5) % 11 = 0 := by
      have h1 := mod11_pow5_p_h7 a; have h2 := mod11_pow5_p_h7 b; have h3 := mod11_pow5_p_h7 c; omega
    let r1 := ((a.a + 5 * a.b) % 11).toNat
    let r2 := ((b.a + 5 * b.b) % 11).toNat
    let r3 := ((c.a + 5 * c.b) % 11).toNat
    have hr1 : (r1 : Int) = (a.a + 5 * a.b) % 11 := Int.toNat_of_nonneg (by omega)
    have hr2 : (r2 : Int) = (b.a + 5 * b.b) % 11 := Int.toNat_of_nonneg (by omega)
    have hr3 : (r3 : Int) = (c.a + 5 * c.b) % 11 := Int.toNat_of_nonneg (by omega)
    have hnat : (r1 ^ 5 + r2 ^ 5 + r3 ^ 5) % 11 = 0 := by
      have p5 : ∀ n : Nat, ((n ^ 5 : Nat) : Int) = (n : Int) ^ 5 := fun n => by
        have h1 : n ^ 5 = n * n * n * n * n := by grind
        have h2 : (n : Int) ^ 5 = (n : Int) * n * n * n * n := by grind
        rw [h1, h2]; simp only [Int.natCast_mul]
      have hcast : ((r1 ^ 5 + r2 ^ 5 + r3 ^ 5 : Nat) : Int) = (r1 : Int) ^ 5 + (r2 : Int) ^ 5 + (r3 : Int) ^ 5 := by
        simp only [Int.natCast_add, p5]
      rw [← hr1, ← hr2, ← hr3, ← hcast] at hm; omega
    rcases check_nat r1 r2 r3 (by omega) (by omega) (by omega) hnat with h0 | h0 | h0
    · left; exact (pi11_dvd_iff a).mpr (by omega)
    · right; left; exact (pi11_dvd_iff b).mpr (by omega)
    · right; right; exact (pi11_dvd_iff c).mpr (by omega)
  · have ha := congrArg Heegner7.a h; have hb := congrArg Heegner7.b h
    simp only [a_add, b_add] at ha hb; change _ = (0 : Int) at ha hb
    have hsum0 : ((a ^ 5).a + 7 * (a ^ 5).b) + ((b ^ 5).a + 7 * (b ^ 5).b) +
                 ((c ^ 5).a + 7 * (c ^ 5).b) = 0 := by omega
    have hm : (((a.a + 7 * a.b) % 11) ^ 5 + ((b.a + 7 * b.b) % 11) ^ 5 +
               ((c.a + 7 * c.b) % 11) ^ 5) % 11 = 0 := by
      have h1 := mod11_pow5_m_h7 a; have h2 := mod11_pow5_m_h7 b; have h3 := mod11_pow5_m_h7 c; omega
    let r1 := ((a.a + 7 * a.b) % 11).toNat
    let r2 := ((b.a + 7 * b.b) % 11).toNat
    let r3 := ((c.a + 7 * c.b) % 11).toNat
    have hr1 : (r1 : Int) = (a.a + 7 * a.b) % 11 := Int.toNat_of_nonneg (by omega)
    have hr2 : (r2 : Int) = (b.a + 7 * b.b) % 11 := Int.toNat_of_nonneg (by omega)
    have hr3 : (r3 : Int) = (c.a + 7 * c.b) % 11 := Int.toNat_of_nonneg (by omega)
    have hnat : (r1 ^ 5 + r2 ^ 5 + r3 ^ 5) % 11 = 0 := by
      have p5 : ∀ n : Nat, ((n ^ 5 : Nat) : Int) = (n : Int) ^ 5 := fun n => by
        have h1 : n ^ 5 = n * n * n * n * n := by grind
        have h2 : (n : Int) ^ 5 = (n : Int) * n * n * n * n := by grind
        rw [h1, h2]; simp only [Int.natCast_mul]
      have hcast : ((r1 ^ 5 + r2 ^ 5 + r3 ^ 5 : Nat) : Int) = (r1 : Int) ^ 5 + (r2 : Int) ^ 5 + (r3 : Int) ^ 5 := by
        simp only [Int.natCast_add, p5]
      rw [← hr1, ← hr2, ← hr3, ← hcast] at hm; omega
    rcases check_nat r1 r2 r3 (by omega) (by omega) (by omega) hnat with h0 | h0 | h0
    · left; exact (pi11b_dvd_iff a).mpr (by omega)
    · right; left; exact (pi11b_dvd_iff b).mpr (by omega)
    · right; right; exact (pi11b_dvd_iff c).mpr (by omega)

private theorem altSum5_expand_h7 (s b : Heegner7) :
    altSum (s - b) b 5 = fiveH7 * b ^ 4 +
      s * (s ^ 3 - fiveH7 * s ^ 2 * b + ⟨10, 0⟩ * s * b ^ 2 - ⟨10, 0⟩ * b ^ 3) := by
  apply ext <;> simp [altSum, fiveH7, a_pow0_h7, b_pow0_h7, a_powS_h7, b_powS_h7] <;> grind

private theorem abel_split_5_h7 {a b c : Heegner7} (hc : c ≠ 0) (hcop : IsCoprime a b)
    (hprod : (a + b) * altSum a b 5 = (-c) ^ 5) :
    (¬ Dvd fiveH7 (a + b) ∧ ∃ t : Heegner7, a + b = t ^ 5) ∨
    (Dvd fiveH7 (a + b) ∧ ∃ t : Heegner7, a + b = ⟨625, 0⟩ * t ^ 5) := by
  have hsum_ne : a + b ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod
    exact pow_ne_zero (fun h => hc (by rw [← neg_neg c, h, neg_zero'])) 5 hprod.symm
  have hno_other : ∀ q : Heegner7, Irreducible q → Dvd q (a + b) → Dvd q (altSum a b 5) → Dvd fiveH7 q := by
    intro q hq hq1 hq2
    have hq_5b4 : Dvd q (fiveH7 * b ^ 4) := by
      have ha_eq : a = (a + b) - b := by apply ext <;> simp <;> omega
      have hexp := altSum5_expand_h7 (a + b) b; rw [← ha_eq] at hexp
      have hdiff : fiveH7 * b ^ 4 = altSum a b 5 -
        (a + b) * ((a + b) ^ 3 - fiveH7 * (a + b) ^ 2 * b + ⟨10, 0⟩ * (a + b) * b ^ 2 - ⟨10, 0⟩ * b ^ 3) := by
        rw [hexp]; apply ext <;> simp <;> omega
      rw [hdiff]; exact dvd_sub hq2 (dvd_mul_of_dvd_left hq1 _)
    cases irreducible_dvd_mul hq hq_5b4 with
    | inl hq5 => exact irred_dvd_irred hq five_irred hq5
    | inr hqb4 =>
      have hqb : Dvd q b := irreducible_dvd_pow hq hqb4
      have hqa : Dvd q a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hq1 hqb
      rcases hcop with ⟨u, v, huv⟩
      exact absurd (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqa u) (dvd_mul_of_dvd_right hqb v))
                   (irred_not_dvd_one hq)
  by_cases h5 : Dvd fiveH7 (a + b)
  · right; refine ⟨h5, ?_⟩
    have h5c : Dvd fiveH7 (-c) := irreducible_dvd_pow five_irred (by rw [← hprod]; exact dvd_mul_of_dvd_left h5 _)
    rcases h5c with ⟨c', hc'⟩
    have h55 : Dvd (fiveH7 ^ 5) ((a + b) * altSum a b 5) := by
      rw [hprod]; exact ⟨c' ^ 5, by rw [hc', mul_pow]⟩
    have h5nb : ¬ Dvd fiveH7 b := fun h5b => by
      have h5a : Dvd fiveH7 a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h5 h5b
      rcases hcop with ⟨u, v, huv⟩
      exact irred_not_dvd_one five_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h5a u) (dvd_mul_of_dvd_right h5b v))
    rcases h5 with ⟨k, hk⟩
    have h5_alt : ∃ q : Heegner7, altSum a b 5 = fiveH7 * q ∧ ¬ Dvd fiveH7 q := by
      have ha_eq : a = fiveH7 * k - b := by rw [← hk]; apply ext <;> simp <;> omega
      have hexp := altSum5_expand_h7 (fiveH7 * k) b; rw [← ha_eq] at hexp
      let R := k * (fiveH7 ^ 2 * k ^ 3 - fiveH7 ^ 2 * k ^ 2 * b + ⟨2, 0⟩ * fiveH7 * k * b ^ 2 - ⟨2, 0⟩ * b ^ 3)
      have hR : altSum a b 5 = fiveH7 * (b ^ 4 + fiveH7 * R) := by
        rw [hexp]; apply ext <;> simp [R, fiveH7, a_pow0_h7, b_pow0_h7, a_powS_h7, b_powS_h7] <;> grind
      refine ⟨b ^ 4 + fiveH7 * R, hR, fun h5q => h5nb ?_⟩
      have h5b4 : Dvd fiveH7 (b ^ 4) := by
        have : b ^ 4 = (b ^ 4 + fiveH7 * R) - fiveH7 * R := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h5q ⟨R, rfl⟩
      exact irreducible_dvd_pow five_irred h5b4
    rcases h5_alt with ⟨q, hq, h5nq⟩
    have h53 : Dvd (fiveH7 ^ 3) (k * q) := by
      rcases h55 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have hmul : fiveH7 ^ 2 * (k * q) = fiveH7 ^ 2 * (fiveH7 ^ 3 * t) := by
        have h1 : fiveH7 ^ 2 * (k * q) = (fiveH7 * k) * (fiveH7 * q) := by
          rw [pow_succ, pow_succ, pow_zero, one_mul, mul_swap_mid_h7]
        have h2 : fiveH7 ^ 2 * (fiveH7 ^ 3 * t) = fiveH7 ^ 5 * t := by rw [← mul_assoc, ← npow_add]
        rw [h1, ← hk, ← hq, ht, h2]
      exact mul_left_cancel (by decide : fiveH7 ^ 2 ≠ 0) hmul
    rcases pow_dvd_of_pow_dvd_mul five_irred h5nq 3 h53 with ⟨s', hs'⟩
    have hs'_eq : a + b = fiveH7 ^ 4 * s' := by
      rw [hk, hs', show fiveH7 ^ 4 = fiveH7 * fiveH7 ^ 3 from by rw [pow_succ, mul_comm], mul_assoc]
    have hs'_ne : s' ≠ 0 := fun h0 => hsum_ne (by rw [hs'_eq, h0, mul_zero])
    have hcop_sq : IsCoprime s' q := by
      apply isCoprime_of_no_common_divisor; intro d hds hdq
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hds with ⟨m, hm⟩; rw [zero_mul] at hm; exact hs'_ne hm
        have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
        rcases exists_irreducible_dvd hd_gt with ⟨r, hr, hrd⟩
        have hr1 : Dvd r (a + b) := dvd_trans (dvd_trans hrd hds) ⟨fiveH7 ^ 4, by rw [hs'_eq, mul_comm]⟩
        have hr2 : Dvd r (altSum a b 5) := dvd_trans (dvd_trans hrd hdq) ⟨fiveH7, by rw [hq, mul_comm]⟩
        exact h5nq (dvd_trans (hno_other r hr hr1 hr2) (dvd_trans hrd hdq))
    have hprod' : s' * q = c' ^ 5 := by
      have hmul : fiveH7 ^ 5 * (s' * q) = fiveH7 ^ 5 * (c' ^ 5) := by
        have h1 : fiveH7 ^ 5 * (s' * q) = (fiveH7 ^ 4 * s') * (fiveH7 * q) := by
          rw [pow_succ fiveH7 4, mul_swap_mid_h7]
        rw [h1, ← hs'_eq, ← hq, hprod, hc', mul_pow]
      exact mul_left_cancel (by decide : fiveH7 ^ 5 ≠ 0) hmul
    rcases coprime_mul_eq_pow (k := 5) (by omega) hs'_ne hcop_sq hprod' with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_5 : u0 ^ 5 = u0 := by rcases unit_cases ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with rfl | rfl <;> rfl
    refine ⟨u0 * t0, ?_⟩
    rw [hs'_eq, htu0, mul_pow, hu0_5, show fiveH7 ^ 4 = ⟨625, 0⟩ from rfl]
  · left; refine ⟨h5, ?_⟩
    have hcop_f : IsCoprime (a + b) (altSum a b 5) := by
      apply isCoprime_of_no_common_divisor; intro d hd1 hd2
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hd1 with ⟨m, hm⟩; rw [zero_mul] at hm; exact hsum_ne hm
        have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
        rcases exists_irreducible_dvd hd_gt with ⟨r, hr, hrd⟩
        exact h5 (dvd_trans (hno_other r hr (dvd_trans hrd hd1) (dvd_trans hrd hd2)) (dvd_trans hrd hd1))
    rcases coprime_mul_eq_pow (k := 5) (by omega) hsum_ne hcop_f hprod with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_5 : u0 ^ 5 = u0 := by rcases unit_cases ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with rfl | rfl <;> rfl
    exact ⟨u0 * t0, by rw [htu0, mul_pow, hu0_5]⟩

def h7Disk34 : List Heegner7 := h7Disk 34 7 4
def h7Disk34Pos : List Heegner7 :=
  h7Disk34.filter (fun z => decide (z.a > 0) || (decide (z.a = 0) && decide (z.b > 0)))

private theorem mem_h7Disk34 {z : Heegner7} (hz0 : z ≠ 0) (hn : norm z ≤ 34) : z ∈ h7Disk34 := by
  have h4 := four_norm_h7 z
  have h1 := sq_nonneg (2 * z.a + z.b); have h2 := sq_nonneg z.b
  have hb : z.b.natAbs ≤ 4 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 5 ≤ z.b.natAbs) (by omega : 5 ≤ z.b.natAbs)
    have := sq_eq_natAbs_sq z.b; omega
  have ha : z.a.natAbs ≤ 7 := Classical.byContradiction fun hgt => by
    have h2ab : (2 * z.a + z.b).natAbs ≤ 11 := Classical.byContradiction fun hgt' => by
      have := Nat.mul_le_mul (by omega : 12 ≤ (2 * z.a + z.b).natAbs) (by omega : 12 ≤ (2 * z.a + z.b).natAbs)
      have := sq_eq_natAbs_sq (2 * z.a + z.b); omega
    omega
  exact mem_h7Disk hz0 hn ha hb

def h7S5Pos : List Heegner7 :=
  h7Disk34Pos.map (fun t => t ^ 5) ++ h7Disk2Pos.map (fun t => (⟨625, 0⟩ : Heegner7) * t ^ 5)
def h7S5All : List Heegner7 :=
  h7Disk34.map (fun t => t ^ 5) ++ h7Disk2.map (fun t => (⟨625, 0⟩ : Heegner7) * t ^ 5)

def res11P_h7 (z : Heegner7) : Nat := ((z.a + 5 * z.b) % 11).toNat
def res11M_h7 (z : Heegner7) : Nat := ((z.a + 7 * z.b) % 11).toNat

def h7S5PosR : List (Heegner7 × Nat × Nat) :=
  h7S5Pos.map (fun z => (z, res11P_h7 z, res11M_h7 z))

def h7S5AllR : List (Heegner7 × Nat × Nat) :=
  h7S5All.map (fun z => (z, res11P_h7 z, res11M_h7 z))

def h7Buckets11P : List (List (Heegner7 × Nat)) :=
  (List.range 11).map fun (rp : Nat) =>
    (h7S5AllR.filter (fun t => t.2.1 == rp)).map (fun t => (t.1, t.2.2))

private theorem getD_map_range_h7 {α : Type} (f : Nat → α) (n i : Nat) (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem mem_h7Buckets11P {z : Heegner7} (hz : z ∈ h7S5All) :
    (z, res11M_h7 z) ∈ h7Buckets11P.getD (res11P_h7 z) [] := by
  have hp : res11P_h7 z < 11 := by unfold res11P_h7; omega
  unfold h7Buckets11P
  rw [getD_map_range_h7 _ 11 (res11P_h7 z) hp []]
  refine List.mem_map.mpr ⟨(z, res11P_h7 z, res11M_h7 z), ?_, rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z, hz, rfl⟩, by simp⟩

def checkH7Abel5Core (sx sy sz : Heegner7) : Bool :=
  let tx_a := sy.a + sz.a - sx.a
  let tx_b := sy.b + sz.b - sx.b
  if tx_a % 2 == 0 && tx_b % 2 == 0 then
    let x : Heegner7 := ⟨tx_a / 2, tx_b / 2⟩
    let y : Heegner7 := ⟨(sz.a + sx.a - sy.a) / 2, (sz.b + sx.b - sy.b) / 2⟩
    let z : Heegner7 := ⟨(sx.a + sy.a - sz.a) / 2, (sx.b + sy.b - sz.b) / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 5 + y ^ 5 + z ^ 5 != 0)
  else true

def checkH7Abel5Buckets : Bool :=
  let bk := h7Buckets11P
  h7S5PosR.all fun sxr =>
    h7S5AllR.all fun syr =>
      let rp := (sxr.2.1 + 11 - syr.2.1) % 11
      let rm1 := (sxr.2.2 + 11 - syr.2.2) % 11
      let rm2 := (syr.2.2 + 11 - sxr.2.2) % 11
      (bk.getD rp []).all fun szr =>
        if szr.2 == rm1 || szr.2 == rm2 then checkH7Abel5Core sxr.1 syr.1 szr.1 else true

set_option maxHeartbeats 800000 in
theorem h7_p5_abel_check : checkH7Abel5Buckets = true := by decide

/-- **Complete Formal Elimination of `p = 5` over `O_{Q(sqrt(-7))}` below cutoff `|x|,|y|,|z| < 3506`**! -/
theorem flt_five_bounded {x y z : Heegner7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 3506 * 3506) (hby : norm y < 3506 * 3506) (hbz : norm z < 3506 * 3506)
    (heq : x ^ 5 + y ^ 5 = z ^ 5) : False := by
  have extract : ∀ {u v r : Heegner7}, r ≠ 0 → IsCoprime u v →
      norm u < 3506 * 3506 → norm v < 3506 * 3506 → u ^ 5 + v ^ 5 + r ^ 5 = 0 →
      (∃ t : Heegner7, t ≠ 0 ∧ norm t ≤ 34 ∧ u + v = t ^ 5) ∨
      (∃ t : Heegner7, t ≠ 0 ∧ norm t ≤ 2 ∧ u + v = ⟨625, 0⟩ * t ^ 5) := by
    intro u v r hr hcop hu hv h0
    have hprod : (u + v) * altSum u v 5 = (-r) ^ 5 := by
      rw [mul_altSum_odd u v 2, neg_pow_odd r 2]
      change u ^ 5 + v ^ 5 = -(r ^ 5)
      have hr' := congrArg Heegner7.a h0; have hi' := congrArg Heegner7.b h0
      simp only [a_add, b_add] at hr' hi'; change _ = (0 : Int) at hr' hi'
      apply ext <;> simp only [a_add, b_add, a_neg, b_neg] <;> omega
    have hsum_ne : u + v ≠ 0 := fun h0' => by
      rw [h0', zero_mul] at hprod
      exact pow_ne_zero (fun h => hr (by rw [← neg_neg r, h, neg_zero'])) 5 hprod.symm
    have hsum_bd : norm (u + v) < 4 * 3506 * 3506 := by have := norm_para_h7 u v; omega
    rcases abel_split_5_h7 hr hcop hprod with ⟨_, t, ht⟩ | ⟨_, t, ht⟩
    · left
      have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht, h0']; decide)
      have ht_bd : norm t ≤ 34 := Classical.byContradiction fun hgt => by
        have h35_5 : 35 ^ 5 ≤ norm t ^ 5 := Nat.pow_le_pow_left (by omega : 35 ≤ norm t) 5
        have hnm : norm (u + v) = norm t ^ 5 := by rw [ht, norm_pow_h7]
        omega
      exact ⟨t, ht_ne, ht_bd, ht⟩
    · right
      have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht, h0']; decide)
      have ht_bd : norm t ≤ 2 := Classical.byContradiction fun hgt => by
        have h3_5 : 3 ^ 5 ≤ norm t ^ 5 := Nat.pow_le_pow_left (by omega : 3 ≤ norm t) 5
        have hnm : norm (u + v) = 625 * 625 * norm t ^ 5 := by
          rw [ht, norm_mul_h7, norm_pow_h7]; rfl
        omega
      exact ⟨t, ht_ne, ht_bd, ht⟩
  have kill_ordered : ∀ {a b c : Heegner7},
      a ≠ 0 → b ≠ 0 → c ≠ 0 →
      IsCoprime a b → IsCoprime b c → IsCoprime c a →
      norm a < 3506 * 3506 → norm b < 3506 * 3506 → norm c < 3506 * 3506 →
      a ^ 5 + b ^ 5 + c ^ 5 = 0 →
      Dvd pi11 a → (Dvd pi11b a ∨ Dvd pi11b b) → False := by
    intro a b c ha hb hc hab hbc hca hba hbb hbc_bd h0 hp11a hm11_ab
    have ha_ext := extract ha hbc hbb hbc_bd (by rw [← h0]; apply ext <;> simp only [a_add, b_add] <;> omega)
    have hb_ext := extract hb hca hbc_bd hba (by rw [← h0]; apply ext <;> simp only [a_add, b_add] <;> omega)
    have hc_ext := extract hc hab hba hbb h0
    have ⟨u, hu, hu_mem⟩ : ∃ u : Heegner7, (u = 1 ∨ u = -1) ∧ u * (b + c) ∈ h7S5Pos := by
      rcases ha_ext with ⟨t, ht0, htn, ht⟩ | ⟨t, ht0, htn, ht⟩
      · rcases exists_sign_pos ht0 with ⟨u, hu, hpos⟩
        have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
        have hu5 : u ^ 5 = u := by rcases hu with rfl | rfl <;> rfl
        have htu0 : u * t ≠ 0 := mul_ne_zero' (by rcases hu with rfl | rfl <;> decide) ht0
        have hflt : (decide ((u * t).a > 0) || (decide ((u * t).a = 0) && decide ((u * t).b > 0))) = true := by
          rcases hpos with h1 | ⟨h1, h2⟩
          · rw [decide_eq_true h1]; rfl
          · rw [decide_eq_true h1, decide_eq_true h2]; simp only [Bool.and_true, Bool.or_true]
        refine ⟨u, hu, List.mem_append_left _ (List.mem_map.mpr ⟨u * t, List.mem_filter.mpr ⟨mem_h7Disk34 htu0 (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htn), hflt⟩, ?_⟩)⟩
        rw [ht, mul_pow, hu5]
      · rcases exists_sign_pos ht0 with ⟨u, hu, hpos⟩
        have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
        have hu5 : u ^ 5 = u := by rcases hu with rfl | rfl <;> rfl
        refine ⟨u, hu, List.mem_append_right _ (List.mem_map.mpr ⟨u * t, mem_h7Disk2Pos hpos (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htn), ?_⟩)⟩
        rw [ht, mul_pow, hu5, ← mul_assoc, mul_comm ⟨625, 0⟩ u, mul_assoc]
    have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
    have hu5 : u ^ 5 = u := by rcases hu with rfl | rfl <;> rfl
    have hu_ne : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
    let a' := u * a; let b' := u * b; let c' := u * c
    have ha' : a' ≠ 0 := mul_ne_zero' hu_ne ha
    have hb' : b' ≠ 0 := mul_ne_zero' hu_ne hb
    have hc' : c' ≠ 0 := mul_ne_zero' hu_ne hc
    have h0' : a' ^ 5 + b' ^ 5 + c' ^ 5 = 0 := by
      have : a' ^ 5 + b' ^ 5 + c' ^ 5 = u ^ 5 * (a ^ 5 + b ^ 5 + c ^ 5) := by
        simp only [a', b', c', mul_pow, left_distrib]
      rw [this, h0, mul_zero]
    have hsx_mem : b' + c' ∈ h7S5Pos := by rw [← left_distrib]; exact hu_mem
    have hsy_mem : c' + a' ∈ h7S5All := by
      rw [← left_distrib]
      rcases hb_ext with ⟨t, ht0, htn, ht⟩ | ⟨t, ht0, htn, ht⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨u * t, mem_h7Disk34 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htn), ?_⟩)
        rw [ht, mul_pow, hu5]
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨u * t, mem_h7Disk2 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htn), ?_⟩)
        rw [ht, mul_pow, hu5, ← mul_assoc, mul_comm ⟨625, 0⟩ u, mul_assoc]
    have hsz_mem : a' + b' ∈ h7S5All := by
      rw [← left_distrib]
      rcases hc_ext with ⟨t, ht0, htn, ht⟩ | ⟨t, ht0, htn, ht⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨u * t, mem_h7Disk34 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htn), ?_⟩)
        rw [ht, mul_pow, hu5]
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨u * t, mem_h7Disk2 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htn), ?_⟩)
        rw [ht, mul_pow, hu5, ← mul_assoc, mul_comm ⟨625, 0⟩ u, mul_assoc]
    have hpa' : (a'.a + 5 * a'.b) % 11 = 0 := (pi11_dvd_iff a').mp (dvd_mul_of_dvd_right hp11a u)
    have hrp_eq : res11P_h7 (a' + b') = (res11P_h7 (b' + c') + 11 - res11P_h7 (c' + a')) % 11 := by
      unfold res11P_h7
      have hsum : ((c' + a').a + 5 * (c' + a').b) + ((a' + b').a + 5 * (a' + b').b) -
                  ((b' + c').a + 5 * (b' + c').b) = 2 * (a'.a + 5 * a'.b) := by
        simp only [a_add, b_add]; omega
      omega
    have hcore : checkH7Abel5Core (b' + c') (c' + a') (a' + b') = true := by
      have hall := h7_p5_abel_check
      unfold checkH7Abel5Buckets at hall; dsimp only at hall
      have hx_r : (b' + c', res11P_h7 (b' + c'), res11M_h7 (b' + c')) ∈ h7S5PosR := List.mem_map.mpr ⟨_, hsx_mem, rfl⟩
      have hy_r : (c' + a', res11P_h7 (c' + a'), res11M_h7 (c' + a')) ∈ h7S5AllR := List.mem_map.mpr ⟨_, hsy_mem, rfl⟩
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall _ hx_r) _ hy_r
      have hsz_bk := mem_h7Buckets11P hsz_mem
      rw [hrp_eq] at hsz_bk
      have h2 := List.all_eq_true.mp h1 (a' + b', res11M_h7 (a' + b')) hsz_bk
      dsimp only at h2
      rcases hm11_ab with hma | hmb
      · have hma' : (a'.a + 7 * a'.b) % 11 = 0 := (pi11b_dvd_iff a').mp (dvd_mul_of_dvd_right hma u)
        have hrm_eq : res11M_h7 (a' + b') = (res11M_h7 (b' + c') + 11 - res11M_h7 (c' + a')) % 11 := by
          unfold res11M_h7
          have hsum : ((c' + a').a + 7 * (c' + a').b) + ((a' + b').a + 7 * (a' + b').b) -
                      ((b' + c').a + 7 * (b' + c').b) = 2 * (a'.a + 7 * a'.b) := by
            simp only [a_add, b_add]; omega
          omega
        simp only [hrm_eq, beq_self_eq_true, Bool.true_or, ↓reduceIte] at h2
        exact h2
      · have hmb' : (b'.a + 7 * b'.b) % 11 = 0 := (pi11b_dvd_iff b').mp (dvd_mul_of_dvd_right hmb u)
        have hrm_eq : res11M_h7 (a' + b') = (res11M_h7 (c' + a') + 11 - res11M_h7 (b' + c')) % 11 := by
          unfold res11M_h7
          have hsum : ((a' + b').a + 7 * (a' + b').b) + ((b' + c').a + 7 * (b' + c').b) -
                      ((c' + a').a + 7 * (c' + a').b) = 2 * (b'.a + 7 * b'.b) := by
            simp only [a_add, b_add]; omega
          omega
        simp only [hrm_eq, beq_self_eq_true, Bool.or_true, ↓reduceIte] at h2
        exact h2
    unfold checkH7Abel5Core at hcore; dsimp only at hcore
    have ha1 : (c' + a').a + (a' + b').a - (b' + c').a = 2 * a'.a := by simp only [a_add]; omega
    have hb1 : (c' + a').b + (a' + b').b - (b' + c').b = 2 * a'.b := by simp only [b_add]; omega
    have ha2 : (a' + b').a + (b' + c').a - (c' + a').a = 2 * b'.a := by simp only [a_add]; omega
    have hb2 : (a' + b').b + (b' + c').b - (c' + a').b = 2 * b'.b := by simp only [b_add]; omega
    have ha3 : (b' + c').a + (c' + a').a - (a' + b').a = 2 * c'.a := by simp only [a_add]; omega
    have hb3 : (b' + c').b + (c' + a').b - (a' + b').b = 2 * c'.b := by simp only [b_add]; omega
    rw [ha1, hb1, ha2, hb2, ha3, hb3] at hcore
    have hm1 : (2 * a'.a) % 2 = 0 := by omega
    have hm2 : (2 * a'.b) % 2 = 0 := by omega
    have hdx : (⟨(2 * a'.a) / 2, (2 * a'.b) / 2⟩ : Heegner7) = a' := by apply ext <;> simp <;> omega
    have hdy : (⟨(2 * b'.a) / 2, (2 * b'.b) / 2⟩ : Heegner7) = b' := by apply ext <;> simp <;> omega
    have hdz : (⟨(2 * c'.a) / 2, (2 * c'.b) / 2⟩ : Heegner7) = c' := by apply ext <;> simp <;> omega
    simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
               beq_false_of_ne ha', beq_false_of_ne hb', beq_false_of_ne hc',
               Bool.or_self, Bool.false_eq_true, h0', bne_self_eq_false] at hcore
  let w : Heegner7 := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 3506 * 3506 := by rw [norm_neg_h7]; exact hbz
  have hsym : x ^ 5 + y ^ 5 + w ^ 5 = 0 := by
    have : w ^ 5 = (-(z ^ 5) : Heegner7) := neg_pow_odd z 2
    rw [this, ← heq, add_neg_cancel]
  have hyw : IsCoprime y w := isCoprime_neg_right hyz
  have hwx : IsCoprime w x := isCoprime_neg_left hzx
  rcases sophie_germain_mod11_h7 hsym with ⟨hp_any, hm_any⟩
  rcases hp_any with hpx | hpy | hpw <;> rcases hm_any with hmx | hmy | hmw
  · exact kill_ordered hx hy hw hxy hyw hwx hbx hby hbw hsym hpx (Or.inl hmx)
  · exact kill_ordered hx hy hw hxy hyw hwx hbx hby hbw hsym hpx (Or.inr hmy)
  · exact kill_ordered hx hw hy (isCoprime_symm hwx) (isCoprime_symm hyw) (isCoprime_symm hxy) hbx hbw hby
      (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) hpx (Or.inr hmw)
  · exact kill_ordered hy hx hw (isCoprime_symm hxy) (isCoprime_symm hwx) (isCoprime_symm hyw) hby hbx hbw
      (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) hpy (Or.inr hmx)
  · exact kill_ordered hy hw hx hyw hwx hxy hby hbw hbx
      (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) hpy (Or.inl hmy)
  · exact kill_ordered hy hw hx hyw hwx hxy hby hbw hbx
      (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) hpy (Or.inr hmw)
  · exact kill_ordered hw hx hy hwx hxy hyw hbw hbx hby
      (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) hpw (Or.inr hmx)
  · exact kill_ordered hw hy hx (isCoprime_symm hyw) (isCoprime_symm hxy) (isCoprime_symm hwx) hbw hby hbx
      (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) hpw (Or.inr hmy)
  · exact kill_ordered hw hx hy hwx hxy hyw hbw hbx hby
      (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) hpw (Or.inl hmw)

-- ----------------------------------------------------------------------------
-- SECTION 3D: `n = 9` IN `O_{Q(sqrt(-7))}` (`|x|, |y|, |z| < 53`, INERT `3`)
-- ----------------------------------------------------------------------------

private theorem sum_pow9_factor_h7 (a b : Heegner7) :
    (a + b) * ((a ^ 2 - a * b + b ^ 2) * (a ^ 6 - a ^ 3 * b ^ 3 + b ^ 6)) = a ^ 9 + b ^ 9 := by
  have h1 : (a + b) * (a ^ 2 - a * b + b ^ 2) = a ^ 3 + b ^ 3 := by
    apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have h2 : (a ^ 3 + b ^ 3) * (a ^ 6 - a ^ 3 * b ^ 3 + b ^ 6) = a ^ 9 + b ^ 9 := by
    have ha6 : a ^ 6 = (a ^ 3) ^ 2 := by rw [← npow_mul_gen]
    have hb6 : b ^ 6 = (b ^ 3) ^ 2 := by rw [← npow_mul_gen]
    have ha9 : a ^ 9 = (a ^ 3) ^ 3 := by rw [← npow_mul_gen]
    have hb9 : b ^ 9 = (b ^ 3) ^ 3 := by rw [← npow_mul_gen]
    rw [ha6, hb6, ha9, hb9]
    let u := a ^ 3; let v := b ^ 3
    show (u + v) * (u ^ 2 - u * v + v ^ 2) = u ^ 3 + v ^ 3
    apply ext <;> simp [pow_succ, pow_zero] <;> grind
  rw [← mul_assoc, h1, h2]

private theorem quad3_expand_h7 (a b : Heegner7) :
    a ^ 2 - a * b + b ^ 2 = threeH7 * b ^ 2 - threeH7 * (a + b) * b + (a + b) ^ 2 := by
  apply ext <;> simp [threeH7, pow_succ, pow_zero] <;> grind

private theorem three_dvd_quad3_exact_h7 {a b : Heegner7} (h3nb : ¬ Dvd threeH7 b)
    (h3s : Dvd threeH7 (a + b)) :
    ∃ r : Heegner7, a ^ 2 - a * b + b ^ 2 = threeH7 * r ∧ ¬ Dvd threeH7 r := by
  rcases h3s with ⟨k, hk⟩
  refine ⟨b ^ 2 - threeH7 * k * b + threeH7 * k ^ 2, ?_, fun h3r => ?_⟩
  · rw [quad3_expand_h7 a b, hk]
    apply ext <;> simp [threeH7, pow_succ, pow_zero] <;> grind
  · have hb2 : Dvd threeH7 (b ^ 2) := by
      have : b ^ 2 = (b ^ 2 - threeH7 * k * b + threeH7 * k ^ 2) + threeH7 * k * b - threeH7 * k ^ 2 := by
        apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub (dvd_add h3r ⟨k * b, by rw [mul_assoc]⟩) ⟨k ^ 2, rfl⟩
    exact h3nb (irreducible_dvd_pow three_irred hb2)

def checkH7Abel9 (sx sy sz : Heegner7) : Bool :=
  let tx_a := sy.a + sz.a - sx.a
  let tx_b := sy.b + sz.b - sx.b
  if tx_a % 2 == 0 && tx_b % 2 == 0 then
    let x : Heegner7 := ⟨tx_a / 2, tx_b / 2⟩
    let y : Heegner7 := ⟨(sz.a + sx.a - sy.a) / 2, (sz.b + sx.b - sy.b) / 2⟩
    let z : Heegner7 := ⟨(sx.a + sy.a - sz.a) / 2, (sx.b + sy.b - sz.b) / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 9 + y ^ 9 + z ^ 9 != 0)
  else true

theorem h7_n9_abel_check :
    let p9pos := h7Disk2Pos.map (fun t => t ^ 9)
    let p9all := h7Disk2.map (fun t => t ^ 9)
    p9pos.all (fun sx => p9all.all (fun sy => p9all.all (fun sz => checkH7Abel9 sx sy sz))) = true := by
  decide

/-- **Complete Formal Elimination of `n = 9` over `O_{Q(sqrt(-7))}` below cutoff `|x|,|y|,|z| < 53`**! -/
theorem flt_nine_bounded {x y z : Heegner7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 53 * 53) (hby : norm y < 53 * 53) (hbz : norm z < 53 * 53)
    (heq : x ^ 9 + y ^ 9 = z ^ 9) : False := by
  let w : Heegner7 := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 53 * 53 := by rw [norm_neg_h7]; exact hbz
  have hsym : x ^ 9 + y ^ 9 + w ^ 9 = 0 := by
    have : w ^ 9 = (-(z ^ 9) : Heegner7) := neg_pow_odd z 4
    rw [this, ← heq, add_neg_cancel]
  have hyw : IsCoprime y w := isCoprime_neg_right hyz
  have hwx : IsCoprime w x := isCoprime_neg_left hzx
  have extract : ∀ {u v r : Heegner7}, r ≠ 0 → IsCoprime u v →
      norm u < 53 * 53 → norm v < 53 * 53 → u ^ 9 + v ^ 9 + r ^ 9 = 0 →
      ∃ t : Heegner7, t ≠ 0 ∧ norm t ≤ 2 ∧ u + v = t ^ 9 := by
    intro u v r hr hcop hu hv h0
    let Q1 := u ^ 2 - u * v + v ^ 2
    let Q2 := u ^ 6 - u ^ 3 * v ^ 3 + v ^ 6
    have hprod : (u + v) * (Q1 * Q2) = (-r) ^ 9 := by
      rw [sum_pow9_factor_h7, neg_pow_odd r 4]
      change u ^ 9 + v ^ 9 = -(r ^ 9)
      have hr' := congrArg Heegner7.a h0; have hi' := congrArg Heegner7.b h0
      simp only [a_add, b_add] at hr' hi'; change _ = (0 : Int) at hr' hi'
      apply ext <;> simp only [a_add, b_add, a_neg, b_neg] <;> omega
    have hsum_ne : u + v ≠ 0 := fun h0' => by
      rw [h0', zero_mul] at hprod
      exact pow_ne_zero (fun h => hr (by rw [← neg_neg r, h, neg_zero'])) 9 hprod.symm
    have hsum_bd : norm (u + v) < 4 * 53 * 53 := by have := norm_para_h7 u v; omega
    have hn3 : ¬ Dvd threeH7 (u + v) := fun h3s => by
      have h3nv : ¬ Dvd threeH7 v := fun h3v => by
        have h3u : Dvd threeH7 u := by
          have : u = (u + v) - v := by apply ext <;> simp <;> omega
          rw [this]; exact dvd_sub h3s h3v
        rcases hcop with ⟨p, q, hpq⟩
        exact irred_not_dvd_one three_irred (by rw [← hpq]; exact dvd_add (dvd_mul_of_dvd_right h3u p) (dvd_mul_of_dvd_right h3v q))
      have h3r : Dvd threeH7 (-r) := irreducible_dvd_pow three_irred (by rw [← hprod]; exact dvd_mul_of_dvd_left h3s _)
      have h39 : Dvd (threeH7 ^ 9) ((u + v) * (Q1 * Q2)) := by
        rw [hprod]; rcases h3r with ⟨r', hr'⟩; exact ⟨r' ^ 9, by rw [hr', mul_pow]⟩
      rcases three_dvd_quad3_exact_h7 h3nv h3s with ⟨r1, hr1, h3nr1⟩
      have h3_s3 : Dvd threeH7 (u ^ 3 + v ^ 3) := by
        have : u ^ 3 + v ^ 3 = (u + v) * Q1 := by show _ = (u + v) * (u ^ 2 - u * v + v ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
        rw [this]; exact dvd_mul_of_dvd_left h3s Q1
      rcases three_dvd_quad3_exact_h7 (fun h => h3nv (irreducible_dvd_pow three_irred h)) h3_s3 with ⟨r2, hr2, h3nr2⟩
      have hQ2_eq : Q2 = (u ^ 3) ^ 2 - u ^ 3 * v ^ 3 + (v ^ 3) ^ 2 := by
        show u ^ 6 - u ^ 3 * v ^ 3 + v ^ 6 = _; rw [← npow_mul_gen, ← npow_mul_gen]
      have hQ12 : Q1 * Q2 = threeH7 ^ 2 * (r1 * r2) := by
        rw [hQ2_eq]; dsimp only [Q1]; rw [hr1, hr2, pow_succ, pow_succ, pow_zero, one_mul, mul_swap_mid_h7]
      have h3nr12 : ¬ Dvd threeH7 (r1 * r2) := fun h => by
        cases irreducible_dvd_mul three_irred h with | inl h1 => exact h3nr1 h1 | inr h2 => exact h3nr2 h2
      have h37_mul : Dvd (threeH7 ^ 7) ((u + v) * (r1 * r2)) := by
        rcases h39 with ⟨t, ht⟩; refine ⟨t, ?_⟩
        have hmul : threeH7 ^ 2 * ((u + v) * (r1 * r2)) = threeH7 ^ 2 * (threeH7 ^ 7 * t) := by
          have h1 : threeH7 ^ 2 * ((u + v) * (r1 * r2)) = (u + v) * (threeH7 ^ 2 * (r1 * r2)) := by
            rw [← mul_assoc, mul_comm (threeH7 ^ 2), mul_assoc]
          have h2 : threeH7 ^ 2 * (threeH7 ^ 7 * t) = threeH7 ^ 9 * t := by rw [← mul_assoc, ← npow_add]
          rw [h1, ← hQ12, ht, h2]
        exact mul_left_cancel (pow_ne_zero (irred_ne_zero three_irred) 2) hmul
      rcases pow_dvd_of_pow_dvd_mul three_irred h3nr12 7 h37_mul with ⟨m, hm⟩
      have hm_ne : m ≠ 0 := fun h0' => hsum_ne (by rw [hm, h0', mul_zero])
      have hnm : norm m ≥ 1 := by have : norm m ≠ 0 := fun h => hm_ne ((norm_eq_zero m).mp h); omega
      have hbd : norm (u + v) = 9 ^ 7 * norm m := by rw [hm, norm_mul_h7, norm_pow_h7]; rfl
      have := Nat.mul_le_mul_left (9 ^ 7) hnm; omega
    have hcop_f : IsCoprime (u + v) (Q1 * Q2) := by
      apply isCoprime_of_no_common_divisor; intro d hd1 hd2
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0' => by subst h0'; rcases hd1 with ⟨m, hm⟩; rw [zero_mul] at hm; exact hsum_ne hm
        have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
        rcases exists_irreducible_dvd hd_gt with ⟨q, hq, hqd⟩
        have hq1 : Dvd q (u + v) := dvd_trans hqd hd1
        have hqnv : ¬ Dvd q v := fun hqv => by
          have hqu : Dvd q u := by
            have : u = (u + v) - v := by apply ext <;> simp <;> omega
            rw [this]; exact dvd_sub hq1 hqv
          rcases hcop with ⟨p, s, hps⟩
          exact irred_not_dvd_one hq (by rw [← hps]; exact dvd_add (dvd_mul_of_dvd_right hqu p) (dvd_mul_of_dvd_right hqv s))
        have hq3 : Dvd q threeH7 := by
          cases irreducible_dvd_mul hq (dvd_trans hqd hd2) with
          | inl hqQ1 =>
            have h3v2 : Dvd q (threeH7 * v ^ 2) := by
              have : threeH7 * v ^ 2 = Q1 + threeH7 * (u + v) * v - (u + v) ^ 2 := by
                show _ = (u ^ 2 - u * v + v ^ 2) + _ - _; rw [quad3_expand_h7 u v]; apply ext <;> simp <;> omega
              rw [this]
              exact dvd_sub (dvd_add hqQ1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1 _) _))
                            (by rw [pow_succ]; exact dvd_mul_of_dvd_right hq1 _)
            cases irreducible_dvd_mul hq h3v2 with | inl h => exact h | inr h => exact absurd (irreducible_dvd_pow hq h) hqnv
          | inr hqQ2 =>
            have hq_u3v3 : Dvd q (u ^ 3 + v ^ 3) := by
              have : u ^ 3 + v ^ 3 = (u + v) * Q1 := by show _ = (u + v) * (u ^ 2 - u * v + v ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
              rw [this]; exact dvd_mul_of_dvd_left hq1 Q1
            have h3v6 : Dvd q (threeH7 * v ^ 6) := by
              have hu6 : u ^ 6 = (u ^ 3) ^ 2 := by rw [← npow_mul_gen]
              have hv6 : v ^ 6 = (v ^ 3) ^ 2 := by rw [← npow_mul_gen]
              have hq2_eq : Q2 = threeH7 * (v ^ 3) ^ 2 - threeH7 * (u ^ 3 + v ^ 3) * v ^ 3 + (u ^ 3 + v ^ 3) ^ 2 := by
                show u ^ 6 - u ^ 3 * v ^ 3 + v ^ 6 = _; rw [hu6, hv6]; exact quad3_expand_h7 (u ^ 3) (v ^ 3)
              have : threeH7 * v ^ 6 = Q2 + threeH7 * (u ^ 3 + v ^ 3) * v ^ 3 - (u ^ 3 + v ^ 3) ^ 2 := by
                rw [hv6, hq2_eq]; apply ext <;> simp <;> omega
              rw [this]
              exact dvd_sub (dvd_add hqQ2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq_u3v3 _) _))
                            (by rw [pow_succ]; exact dvd_mul_of_dvd_right hq_u3v3 _)
            cases irreducible_dvd_mul hq h3v6 with | inl h => exact h | inr h => exact absurd (irreducible_dvd_pow hq h) hqnv
        exact hn3 (dvd_trans (irred_dvd_irred hq three_irred hq3) hq1)
    rcases coprime_mul_eq_pow (k := 9) (by omega) hsum_ne hcop_f hprod with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_9 : u0 ^ 9 = u0 := by rcases unit_cases ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with rfl | rfl <;> rfl
    let t := u0 * t0
    have ht_eq : u + v = t ^ 9 := by dsimp only [t]; rw [htu0, mul_pow, hu0_9]
    have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht_eq, h0']; decide)
    have ht_bd : norm t ≤ 2 := Classical.byContradiction fun hgt => by
      have h39 : 3 ^ 9 ≤ norm t ^ 9 := Nat.pow_le_pow_left (by omega : 3 ≤ norm t) 9
      have hnm : norm (u + v) = norm t ^ 9 := by rw [ht_eq, norm_pow_h7]
      omega
    exact ⟨t, ht_ne, ht_bd, ht_eq⟩
  rcases extract hx hyw hby hbw (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) with ⟨ta, hta_ne, hta_bd, hta⟩
  rcases extract hy hwx hbw hbx (by rw [← hsym]; apply ext <;> simp only [a_add, b_add] <;> omega) with ⟨tb, htb_ne, htb_bd, htb⟩
  rcases extract hw hxy hbx hby hsym with ⟨tc, htc_ne, htc_bd, htc⟩
  rcases exists_sign_pos hta_ne with ⟨u, hu, hpos⟩
  have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
  have hu9 : u ^ 9 = u := by rcases hu with rfl | rfl <;> rfl
  have hu_ne : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
  let x' := u * x; let y' := u * y; let w' := u * w
  let ta' := u * ta; let tb' := u * tb; let tc' := u * tc
  have hx' : x' ≠ 0 := mul_ne_zero' hu_ne hx
  have hy' : y' ≠ 0 := mul_ne_zero' hu_ne hy
  have hw' : w' ≠ 0 := mul_ne_zero' hu_ne hw
  have hta'_eq : y' + w' = ta' ^ 9 := by dsimp only [y', w', ta']; rw [← left_distrib, hta, mul_pow, hu9]
  have htb'_eq : w' + x' = tb' ^ 9 := by dsimp only [w', x', tb']; rw [← left_distrib, htb, mul_pow, hu9]
  have htc'_eq : x' + y' = tc' ^ 9 := by dsimp only [x', y', tc']; rw [← left_distrib, htc, mul_pow, hu9]
  have hsym' : x' ^ 9 + y' ^ 9 + w' ^ 9 = 0 := by
    have : x' ^ 9 + y' ^ 9 + w' ^ 9 = u ^ 9 * (x ^ 9 + y ^ 9 + w ^ 9) := by
      simp only [x', y', w', mul_pow, left_distrib]
    rw [this, hsym, mul_zero]
  have hsx : ta' ^ 9 ∈ h7Disk2Pos.map (fun t => t ^ 9) := List.mem_map.mpr ⟨ta', mem_h7Disk2Pos hpos (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact hta_bd), rfl⟩
  have hsy : tb' ^ 9 ∈ h7Disk2.map (fun t => t ^ 9) := List.mem_map.mpr ⟨tb', mem_h7Disk2 (mul_ne_zero' hu_ne htb_ne) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htb_bd), rfl⟩
  have hsz : tc' ^ 9 ∈ h7Disk2.map (fun t => t ^ 9) := List.mem_map.mpr ⟨tc', mem_h7Disk2 (mul_ne_zero' hu_ne htc_ne) (by rw [norm_mul_h7, hu1, Nat.one_mul]; exact htc_bd), rfl⟩
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h7_n9_abel_check _ hsx) _ hsy) _ hsz
  unfold checkH7Abel9 at hchk; dsimp only at hchk
  rw [← hta'_eq, ← htb'_eq, ← htc'_eq] at hchk
  have ha1 : (w' + x').a + (x' + y').a - (y' + w').a = 2 * x'.a := by simp only [a_add]; omega
  have hb1 : (w' + x').b + (x' + y').b - (y' + w').b = 2 * x'.b := by simp only [b_add]; omega
  have ha2 : (x' + y').a + (y' + w').a - (w' + x').a = 2 * y'.a := by simp only [a_add]; omega
  have hb2 : (x' + y').b + (y' + w').b - (w' + x').b = 2 * y'.b := by simp only [b_add]; omega
  have ha3 : (y' + w').a + (w' + x').a - (x' + y').a = 2 * w'.a := by simp only [a_add]; omega
  have hb3 : (y' + w').b + (w' + x').b - (x' + y').b = 2 * w'.b := by simp only [b_add]; omega
  rw [ha1, hb1, ha2, hb2, ha3, hb3] at hchk
  have hm1 : (2 * x'.a) % 2 = 0 := by omega
  have hm2 : (2 * x'.b) % 2 = 0 := by omega
  have hdx : (⟨(2 * x'.a) / 2, (2 * x'.b) / 2⟩ : Heegner7) = x' := by apply ext <;> simp <;> omega
  have hdy : (⟨(2 * y'.a) / 2, (2 * y'.b) / 2⟩ : Heegner7) = y' := by apply ext <;> simp <;> omega
  have hdz : (⟨(2 * w'.a) / 2, (2 * w'.b) / 2⟩ : Heegner7) = w' := by apply ext <;> simp <;> omega
  simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
             beq_false_of_ne hx', beq_false_of_ne hy', beq_false_of_ne hw',
             Bool.or_self, Bool.false_eq_true, hsym', bne_self_eq_false] at hchk

-- ----------------------------------------------------------------------------
-- SECTION 3E: `n = 8` AND `n = 6` IN `O_{Q(sqrt(-7))}` (4-FACTOR UFD SPLITS)
-- ----------------------------------------------------------------------------

-- Key mod-`W^2` and mod-`Wbar^2` lemmas (`W^2 = W - 2`, `Wbar^2 = -W - 1`):
private theorem odd_sq_mod_W2 {u : Heegner7} (hu : ¬ Dvd W u) : Dvd (W ^ 2) (u ^ 2 - 1) := by
  have huo : u.a % 2 = 1 := by have : u.a % 2 ≠ 0 := fun h => hu ((W_dvd_iff u).mpr h); omega
  -- `u = (u.a + 2*u.b) + u.b * W^2` since `W = 2 + W^2`!
  have hu_eq : u = ⟨u.a + 2 * u.b, 0⟩ + ⟨u.b, 0⟩ * W ^ 2 := by
    apply ext <;> simp [W, pow_succ, pow_zero] <;> omega
  let m := u.a + 2 * u.b
  have hm_odd : m % 2 = 1 := by omega
  have hm2 : ∃ k : Int, m * m - 1 = 4 * k := by
    have : (m - 1) % 2 = 0 := by omega
    let t := (m - 1) / 2
    have hmt : m = 2 * t + 1 := by omega
    refine ⟨t * (t + 1), ?_⟩; rw [hmt]; grind
  rcases hm2 with ⟨k, hk⟩
  -- `4 = W^2 * Wbar^2`, so `W^2 ∣ (m^2 - 1)`!
  have h4 : (⟨4, 0⟩ : Heegner7) = W ^ 2 * Wbar ^ 2 := rfl
  have hm2_dvd : Dvd (W ^ 2) ((⟨m, 0⟩ : Heegner7) ^ 2 - 1) := by
    refine ⟨Wbar ^ 2 * ⟨k, 0⟩, ?_⟩
    have h1 : (⟨m, 0⟩ : Heegner7) ^ 2 - 1 = ⟨4, 0⟩ * ⟨k, 0⟩ := by
      apply ext <;> simp [pow_succ, pow_zero] <;> omega
    rw [h1, h4, mul_assoc]
  have hdiff : u ^ 2 - 1 = ((⟨m, 0⟩ : Heegner7) ^ 2 - 1) + W ^ 2 * (⟨2 * m * u.b, 0⟩ + ⟨u.b * u.b, 0⟩ * W ^ 2) := by
    rw [hu_eq]; dsimp only [m]; apply ext <;> simp [W, pow_succ, pow_zero] <;> grind
  rw [hdiff]; exact dvd_add hm2_dvd ⟨_, rfl⟩

private theorem odd_sq_mod_Wbar2 {u : Heegner7} (hu : ¬ Dvd Wbar u) : Dvd (Wbar ^ 2) (u ^ 2 - 1) := by
  have huo : (u.a + u.b) % 2 = 1 := by have : (u.a + u.b) % 2 ≠ 0 := fun h => hu ((Wbar_dvd_iff u).mpr h); omega
  -- `Wbar = 1 - W => Wbar^2 = -1 - W => W = -1 - Wbar^2`, so `u = (u.a - u.b) - u.b * Wbar^2`!
  have hu_eq : u = ⟨u.a - u.b, 0⟩ - ⟨u.b, 0⟩ * Wbar ^ 2 := by
    apply ext <;> simp [Wbar, pow_succ, pow_zero] <;> omega
  let m := u.a - u.b
  have hm_odd : m % 2 = 1 := by omega
  have hm2 : ∃ k : Int, m * m - 1 = 4 * k := by
    let t := (m - 1) / 2
    have hmt : m = 2 * t + 1 := by omega
    refine ⟨t * (t + 1), ?_⟩; rw [hmt]; grind
  rcases hm2 with ⟨k, hk⟩
  have h4 : (⟨4, 0⟩ : Heegner7) = Wbar ^ 2 * W ^ 2 := rfl
  have hm2_dvd : Dvd (Wbar ^ 2) ((⟨m, 0⟩ : Heegner7) ^ 2 - 1) := by
    refine ⟨W ^ 2 * ⟨k, 0⟩, ?_⟩
    have h1 : (⟨m, 0⟩ : Heegner7) ^ 2 - 1 = ⟨4, 0⟩ * ⟨k, 0⟩ := by
      apply ext <;> simp [pow_succ, pow_zero] <;> omega
    rw [h1, h4, mul_assoc]
  have hdiff : u ^ 2 - 1 = ((⟨m, 0⟩ : Heegner7) ^ 2 - 1) + Wbar ^ 2 * (⟨-2 * m * u.b, 0⟩ + ⟨u.b * u.b, 0⟩ * Wbar ^ 2) := by
    rw [hu_eq]; dsimp only [m]; apply ext <;> simp [Wbar, pow_succ, pow_zero] <;> grind
  rw [hdiff]; exact dvd_add hm2_dvd ⟨_, rfl⟩

private theorem dvd_pow_sub_one {π a : Heegner7} (h : Dvd π (a - 1)) : ∀ k : Nat, Dvd π (a ^ k - 1)
  | 0 => by rw [pow_zero, sub_self]; exact dvd_zero π
  | k + 1 => by
    have : a ^ (k + 1) - 1 = a ^ k * (a - 1) + (a ^ k - 1) := by
      rw [pow_succ]; apply ext <;> simp <;> grind
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_pow_sub_one h k)

private theorem W2_not_dvd_two : ¬ Dvd (W ^ 2) (⟨2, 0⟩ : Heegner7) := fun ⟨k, hk⟩ => by
  have : (⟨2, 0⟩ : Heegner7) = W * Wbar := rfl
  rw [this, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc] at hk
  exact W_not_dvd_Wbar ⟨k, mul_left_cancel (irred_ne_zero W_irred) hk⟩

private theorem Wbar2_not_dvd_two : ¬ Dvd (Wbar ^ 2) (⟨2, 0⟩ : Heegner7) := fun ⟨k, hk⟩ => by
  have : (⟨2, 0⟩ : Heegner7) = Wbar * W := rfl
  rw [this, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc] at hk
  exact Wbar_not_dvd_W ⟨k, mul_left_cancel (irred_ne_zero Wbar_irred) hk⟩

-- 3E-1: `n = 8` in `Heegner7` (`|x|, |y|, |z| < 92`)
private theorem diff_pow8_factor (z y : Heegner7) :
    (z - y) * ((z + y) * ((z ^ 2 + y ^ 2) * (z ^ 4 + y ^ 4))) = z ^ 8 - y ^ 8 := by
  have h1 : (z - y) * (z + y) = z ^ 2 - y ^ 2 := by apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have h2 : (z ^ 2 - y ^ 2) * (z ^ 2 + y ^ 2) = z ^ 4 - y ^ 4 := by
    have hz4 : z ^ 4 = (z ^ 2) ^ 2 := by rw [← npow_mul_gen]
    have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by rw [← npow_mul_gen]
    rw [hz4, hy4]; let u := z ^ 2; let v := y ^ 2
    show (u - v) * (u + v) = u ^ 2 - v ^ 2; apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have h3 : (z ^ 4 - y ^ 4) * (z ^ 4 + y ^ 4) = z ^ 8 - y ^ 8 := by
    have hz8 : z ^ 8 = (z ^ 4) ^ 2 := by rw [← npow_mul_gen]
    have hy8 : y ^ 8 = (y ^ 4) ^ 2 := by rw [← npow_mul_gen]
    rw [hz8, hy8]; let u := z ^ 4; let v := y ^ 4
    show (u - v) * (u + v) = u ^ 2 - v ^ 2; apply ext <;> simp [pow_succ, pow_zero] <;> grind
  rw [← mul_assoc, h1, ← mul_assoc, h2, h3]

def h7EightU : List Heegner7 :=
  ([W, W * Wbar, W * Wbar ^ 5] : List Heegner7).flatMap fun f =>
    h7Disk2Pos.map fun a => f * a ^ 8

def h7EightV : List Heegner7 :=
  ([W ^ 5, W ^ 5 * Wbar ^ 5, W ^ 5 * Wbar] : List Heegner7).flatMap fun f =>
    h7Disk2Pos.flatMap fun b =>
      let v := f * b ^ 8
      [v, -v]

def checkH7EightPair (u v : Heegner7) : Bool :=
  let tz_a := u.a + v.a
  let tz_b := u.b + v.b
  if tz_a % 2 == 0 && tz_b % 2 == 0 then
    let z : Heegner7 := ⟨tz_a / 2, tz_b / 2⟩
    let y : Heegner7 := ⟨(v.a - u.a) / 2, (v.b - u.b) / 2⟩
    if y == 0 || z == 0 then true
    else checkNotPowK 8 (norm (z ^ 8 - y ^ 8))
  else true

theorem h7_n8_check :
    h7EightU.all (fun u => h7EightV.all (fun v => checkH7EightPair u v)) = true := by
  decide

/-- **Complete Formal Elimination of `n = 8` over `O_{Q(sqrt(-7))}` below cutoff `|x|,|y|,|z| < 92`**! -/
theorem flt_eight_bounded {x y z : Heegner7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 92 * 92) (hby : norm y < 92 * 92) (hbz : norm z < 92 * 92)
    (heq : x ^ 8 + y ^ 8 = z ^ 8) : False := by
  -- 1. `W` cannot divide `z` (mod `W^2`: odd `x^8 + y^8 ≡ 2 ≢ 0 mod W^2`), so `W ∣ x` or `W ∣ y`!
  have hnWz : ¬ Dvd W z := fun hWz => by
    have hnWx : ¬ Dvd W x := fun h => by
      rcases hzx with ⟨u, v, huv⟩
      exact irred_not_dvd_one W_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hWz u) (dvd_mul_of_dvd_right h v))
    have hnWy : ¬ Dvd W y := fun h => by
      rcases hyz with ⟨u, v, huv⟩
      exact irred_not_dvd_one W_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hWz v))
    have hx8 : Dvd (W ^ 2) (x ^ 8 - 1) := by
      rw [show x ^ 8 = (x ^ 2) ^ 4 from by rw [← npow_mul_gen]]
      exact dvd_pow_sub_one (odd_sq_mod_W2 hnWx) 4
    have hy8 : Dvd (W ^ 2) (y ^ 8 - 1) := by
      rw [show y ^ 8 = (y ^ 2) ^ 4 from by rw [← npow_mul_gen]]
      exact dvd_pow_sub_one (odd_sq_mod_W2 hnWy) 4
    have hz8 : Dvd (W ^ 2) (z ^ 8) := by
      rcases hWz with ⟨k, hk⟩
      exact ⟨W ^ 6 * k ^ 8, by rw [hk, mul_pow, ← mul_assoc, ← npow_add]⟩
    have h2 : Dvd (W ^ 2) (⟨2, 0⟩ : Heegner7) := by
      have : (⟨2, 0⟩ : Heegner7) = z ^ 8 - (x ^ 8 - 1) - (y ^ 8 - 1) := by
        rw [← heq]; apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub (dvd_sub hz8 hx8) hy8
    exact W2_not_dvd_two h2
  have hWx_or_y : Dvd W x ∨ Dvd W y := by
    by_cases hWx : Dvd W x
    · exact Or.inl hWx
    · by_cases hWy : Dvd W y
      · exact Or.inr hWy
      · exfalso; apply hnWz
        have hx1 : x.a % 2 = 1 := by have : x.a % 2 ≠ 0 := fun h => hWx ((W_dvd_iff x).mpr h); omega
        have hy1 : y.a % 2 = 1 := by have : y.a % 2 ≠ 0 := fun h => hWy ((W_dvd_iff y).mpr h); omega
        have hpow_odd : ∀ u : Heegner7, u.a % 2 = 1 → (u ^ 8).a % 2 = 1 := by
          intro u hu
          have step : ∀ k : Nat, (u ^ k).a % 2 = 1 := by
            intro k; induction k with
            | zero => rfl
            | succ k ih =>
              rw [pow_succ, a_mul]
              have h1 : ((u ^ k).a * u.a) % 2 = 1 := by rw [Int.mul_emod, ih, hu]; rfl
              have h2 : (2 * (u ^ k).b * u.b) % 2 = 0 := by rw [Int.mul_assoc]; omega
              omega
          exact step 8
        exact irreducible_dvd_pow W_irred ((W_dvd_iff (z ^ 8)).mpr (by rw [← heq, a_add]; have := hpow_odd x hx1; have := hpow_odd y hy1; omega))
  -- Exact valuation helper at `π ∈ {W, Wbar}` for `x^8 = (z-y)*(z+y)*(z^2+y^2)*(z^4+y^4)`:
  have kill_W_x : ∀ {x y z : Heegner7},
      x ≠ 0 → y ≠ 0 → z ≠ 0 →
      IsCoprime x y → IsCoprime y z → IsCoprime z x →
      norm x < 92 * 92 → norm y < 92 * 92 → norm z < 92 * 92 →
      x ^ 8 + y ^ 8 = z ^ 8 → Dvd W x → False := by
    intro x y z hx hy hz hxy hyz hzx hbx hby hbz heq hWx
    have hnWy : ¬ Dvd W y := fun h => by
      rcases hxy with ⟨u, v, huv⟩; exact irred_not_dvd_one W_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hWx u) (dvd_mul_of_dvd_right h v))
    have hnWz : ¬ Dvd W z := fun h => by
      rcases hzx with ⟨u, v, huv⟩; exact irred_not_dvd_one W_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hWx v))
    -- Given (y, z) with `Dvd (W^2) (z + y)` (swapping `y ↔ -y` guarantees this!):
    have kill_ordered_yz : ∀ {y z : Heegner7},
        y ≠ 0 → z ≠ 0 → IsCoprime y z →
        norm y < 92 * 92 → norm z < 92 * 92 →
        ¬ Dvd W y → ¬ Dvd W z →
        x ^ 8 = z ^ 8 - y ^ 8 → Dvd (W ^ 2) (z + y) → False := by
      intro y z hy hz hyz hby hbz hnWy hnWz heq' hW2_sum
      let Q2 := z ^ 2 + y ^ 2
      let Q4 := z ^ 4 + y ^ 4
      have hfac : (z - y) * ((z + y) * (Q2 * Q4)) = x ^ 8 := by rw [diff_pow8_factor z y, ← heq']
      have hfac2 : (z + y) * ((z - y) * (Q2 * Q4)) = x ^ 8 := by
        rw [← hfac, ← mul_assoc, mul_comm (z + y) (z - y), mul_assoc]
      have hdm_ne : z - y ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfac; exact pow_ne_zero hx 8 hfac.symm
      have hdp_ne : z + y ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfac2; exact pow_ne_zero hx 8 hfac2.symm
      have hdm_bd : norm (z - y) < 33856 := by
        have := norm_para_h7 z (-y); rw [norm_neg_h7] at this
        rw [sub_eq_add_neg]; omega
      have hdp_bd : norm (z + y) < 33856 := by have := norm_para_h7 z y; omega
      -- General valuation lemma at `π ∈ {W, Wbar}` for `z^2 + y^2` and `z^4 + y^4`:
      have val_pi_Q : ∀ {π πb : Heegner7}, Irreducible π → (⟨2, 0⟩ : Heegner7) = π * πb → ¬ Dvd π πb →
          (∀ u, ¬ Dvd π u → Dvd (π ^ 2) (u ^ 2 - 1)) → ¬ Dvd π y → ¬ Dvd π z →
          (∃ q : Heegner7, Q2 * Q4 = π ^ 2 * q ∧ ¬ Dvd π q) := by
        intro π πb hπ h2 hπnb hsq hπny hπnz
        have h2_not_pi2 : ¬ Dvd (π ^ 2) (⟨2, 0⟩ : Heegner7) := fun ⟨k, hk⟩ => by
          rw [h2, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc] at hk
          exact hπnb ⟨k, mul_left_cancel (irred_ne_zero hπ) hk⟩
        have exact1 : ∀ {U : Heegner7}, Dvd (π ^ 2) (U - ⟨2, 0⟩) → ∃ r, U = π * r ∧ ¬ Dvd π r := by
          intro U ⟨k, hk⟩
          have hU : U = π * (πb + π * k) := by
            have : U = ⟨2, 0⟩ + π ^ 2 * k := by rw [← hk]; apply ext <;> simp <;> omega
            rw [this, h2, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, left_distrib]
          refine ⟨πb + π * k, hU, fun h => hπnb ?_⟩
          have : πb = (πb + π * k) - π * k := by apply ext <;> simp <;> omega
          rw [this]; exact dvd_sub h ⟨k, rfl⟩
        have hQ2_2 : Dvd (π ^ 2) (Q2 - ⟨2, 0⟩) := by
          have : Q2 - ⟨2, 0⟩ = (z ^ 2 - 1) + (y ^ 2 - 1) := by show (z ^ 2 + y ^ 2) - _ = _; apply ext <;> simp <;> omega
          rw [this]; exact dvd_add (hsq z hπnz) (hsq y hπny)
        have hQ4_2 : Dvd (π ^ 2) (Q4 - ⟨2, 0⟩) := by
          have : Q4 - ⟨2, 0⟩ = ((z ^ 2) ^ 2 - 1) + ((y ^ 2) ^ 2 - 1) := by
            show (z ^ 4 + y ^ 4) - _ = _; rw [← npow_mul_gen, ← npow_mul_gen]; apply ext <;> simp <;> omega
          rw [this]; exact dvd_add (dvd_pow_sub_one (hsq z hπnz) 2) (dvd_pow_sub_one (hsq y hπny) 2)
        rcases exact1 hQ2_2 with ⟨r1, hr1, hnr1⟩
        rcases exact1 hQ4_2 with ⟨r2, hr2, hnr2⟩
        refine ⟨r1 * r2, ?_, fun h => by cases irreducible_dvd_mul hπ h with | inl h1 => exact hnr1 h1 | inr h2 => exact hnr2 h2⟩
        rw [hr1, hr2, pow_succ, pow_succ, pow_zero, one_mul]; apply ext <;> simp <;> grind
      -- Extract powers of `W` and `Wbar` from `z - y` and `z + y`:
      have split_8 : ∀ (s1 s2 : Heegner7), s1 ≠ 0 → s1 * (s2 * (Q2 * Q4)) = x ^ 8 →
          (s1 = z - y ∧ s2 = z + y) ∨ (s1 = z + y ∧ s2 = z - y) →
          ∃ (e1 e2 : Nat) (u t : Heegner7), (u = 1 ∨ u = -1) ∧ t ≠ 0 ∧
            s1 = u * W ^ e1 * Wbar ^ e2 * t ^ 8 ∧
            (s1 = z - y → e1 = 1) ∧ (s1 = z + y → e1 = 5) ∧
            (e2 = 0 ∨ e2 = 1 ∨ e2 = 5) := by
        intro s1 s2 hs1_ne hpr hcase
        rcases extract_prime W_irred hs1_ne with ⟨ew, r1, hnW_r1, hr1⟩
        have hr1_ne : r1 ≠ 0 := fun h0 => hs1_ne (by rw [hr1, h0, mul_zero])
        rcases extract_prime Wbar_irred hr1_ne with ⟨ewb, r2, hnWb_r2, hr2⟩
        have hnW_r2 : ¬ Dvd W r2 := fun h => hnW_r1 (by rw [hr2]; exact dvd_mul_of_dvd_right h _)
        have hs1_eq : s1 = (W ^ ew * Wbar ^ ewb) * r2 := by rw [hr1, hr2, mul_assoc]
        have hcop_r2 : IsCoprime r2 ((W ^ ew * Wbar ^ ewb) * (s2 * (Q2 * Q4))) := by
          have hr2_ne : r2 ≠ 0 := fun h0 => hs1_ne (by rw [hs1_eq, h0, mul_zero])
          apply isCoprime_of_no_common_divisor; intro d hd1 hd2
          by_cases h1 : norm d = 1
          · exact h1
          · exfalso
            have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hd1 with ⟨k, hk⟩; rw [zero_mul] at hk; exact hr2_ne hk
            have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
            rcases exists_irreducible_dvd hd_gt with ⟨q, hq, hqd⟩
            have hq_r2 : Dvd q r2 := dvd_trans hqd hd1
            have hq_s1 : Dvd q s1 := dvd_trans hq_r2 ⟨_, by rw [hs1_eq, mul_comm]⟩
            have hq_nW : ¬ Dvd q W := fun h => hnW_r2 (dvd_trans (irred_dvd_irred hq W_irred h) hq_r2)
            have hq_nWb : ¬ Dvd q Wbar := fun h => hnWb_r2 (dvd_trans (irred_dvd_irred hq Wbar_irred h) hq_r2)
            have hq_n2 : ¬ Dvd q (⟨2, 0⟩ : Heegner7) := fun h => by
              rw [two_eq_W_Wbar] at h; cases irreducible_dvd_mul hq h with | inl h' => exact hq_nW h' | inr h' => exact hq_nWb h'
            have hq_nyz : ¬ Dvd q y ∧ ¬ Dvd q z := by
              have hboth : Dvd q y → Dvd q z → False := fun h1 h2 => by
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one hq (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))
              constructor
              · intro h1; apply hboth h1
                rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · have : z = (z - y) + y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add hq_s1 h1
                · have : z = (z + y) - y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hq_s1 h1
              · intro h2; apply hboth _ h2
                rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · have : y = z - (z - y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub h2 hq_s1
                · have : y = (z + y) - z := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hq_s1 h2
            cases irreducible_dvd_mul hq (dvd_trans hqd hd2) with
            | inl hq_f =>
              cases irreducible_dvd_mul hq hq_f with
              | inl h => exact hq_nW (irreducible_dvd_pow hq h)
              | inr h => exact hq_nWb (irreducible_dvd_pow hq h)
            | inr hq_rest =>
              cases irreducible_dvd_mul hq hq_rest with
              | inl hq_s2 =>
                have hq_2z : Dvd q (⟨2, 0⟩ * z) := by
                  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have : (⟨2, 0⟩ : Heegner7) * z = (z - y) + (z + y) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hq_s1 hq_s2
                  · have : (⟨2, 0⟩ : Heegner7) * z = (z + y) + (z - y) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hq_s1 hq_s2
                cases irreducible_dvd_mul hq hq_2z with | inl h => exact hq_n2 h | inr h => exact hq_nyz.2 h
              | inr hq_Q =>
                have hq_z2my2 : Dvd q (z ^ 2 - y ^ 2) := by
                  have h1 : z ^ 2 - y ^ 2 = (z - y) * (z + y) := by apply ext <;> simp [pow_succ, pow_zero] <;> grind
                  rw [h1]; rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact dvd_mul_of_dvd_left hq_s1 _
                  · exact dvd_mul_of_dvd_right hq_s1 _
                cases irreducible_dvd_mul hq hq_Q with
                | inl hq_Q2 =>
                  have hq_2z2 : Dvd q (⟨2, 0⟩ * z ^ 2) := by
                    have : (⟨2, 0⟩ : Heegner7) * z ^ 2 = (z ^ 2 - y ^ 2) + Q2 := by show _ = _ + (z ^ 2 + y ^ 2); apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hq_z2my2 hq_Q2
                  cases irreducible_dvd_mul hq hq_2z2 with | inl h => exact hq_n2 h | inr h => exact hq_nyz.2 (irreducible_dvd_pow hq h)
                | inr hq_Q4 =>
                  have hq_z4my4 : Dvd q (z ^ 4 - y ^ 4) := by
                    have : z ^ 4 - y ^ 4 = (z ^ 2 - y ^ 2) * Q2 := by
                      show z ^ 4 - y ^ 4 = (z ^ 2 - y ^ 2) * (z ^ 2 + y ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
                    rw [this]; exact dvd_mul_of_dvd_left hq_z2my2 _
                  have hq_2z4 : Dvd q (⟨2, 0⟩ * z ^ 4) := by
                    have : (⟨2, 0⟩ : Heegner7) * z ^ 4 = (z ^ 4 - y ^ 4) + Q4 := by show _ = _ + (z ^ 4 + y ^ 4); apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hq_z4my4 hq_Q4
                  cases irreducible_dvd_mul hq hq_2z4 with | inl h => exact hq_n2 h | inr h => exact hq_nyz.2 (irreducible_dvd_pow hq h)
        rcases split_coprime_part (k := 8) (by omega) hs1_ne hs1_eq hpr hcop_r2 with ⟨u0, t0, hu0_1, ht0⟩
        -- Determine `ew % 8`!
        have hW_dm : Dvd W (z - y) ∧ ¬ Dvd (W ^ 2) (z - y) := by
          have h2z : (z - y) + (z + y) = W * (Wbar * z) := by rw [← mul_assoc, ← two_eq_W_Wbar]; apply ext <;> simp <;> omega
          constructor
          · have : z - y = W * (Wbar * z) - (z + y) := by rw [← h2z]; apply ext <;> simp <;> omega
            rw [this]; exact dvd_sub ⟨Wbar * z, rfl⟩ (dvd_trans ⟨W, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hW2_sum)
          · intro h2; have hW2_2z : Dvd (W ^ 2) (W * (Wbar * z)) := by rw [← h2z]; exact dvd_add h2 hW2_sum
            rcases hW2_2z with ⟨k, hk⟩
            have hW_wbz : Dvd W (Wbar * z) := ⟨k, mul_left_cancel (irred_ne_zero W_irred) (by rw [hk, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc])⟩
            cases irreducible_dvd_mul W_irred hW_wbz with | inl h => exact W_not_dvd_Wbar h | inr h => exact hnWz h
        have hew_dm : s1 = z - y → ew % 8 = 1 := fun h => by
          subst h
          have he1 : ew = 1 := by
            by_cases h0 : ew = 0
            · subst h0; rw [pow_zero, one_mul] at hr1; rw [hr1] at hW_dm; exact absurd hW_dm.1 hnW_r1
            · by_cases h2 : ew ≥ 2
              · exfalso; apply hW_dm.2; rw [hr1]
                exact ⟨W ^ (ew - 2) * r1, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le h2]⟩
              · omega
          rw [he1]
        have hew_dp : s1 = z + y → ew % 8 = 5 := fun h => by
          subst h
          rcases extract_prime W_irred hx with ⟨ex, x', hnW_x', hx'⟩
          rcases extract_prime W_irred hdm_ne with ⟨em, dm', hnW_dm', hdm'⟩
          have hem : em = 1 := by
            by_cases h0 : em = 0
            · subst h0; rw [pow_zero, one_mul] at hdm'; rw [hdm'] at hW_dm; exact absurd hW_dm.1 hnW_dm'
            · by_cases h2 : em ≥ 2
              · exfalso; apply hW_dm.2; rw [hdm']
                exact ⟨W ^ (em - 2) * dm', by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le h2]⟩
              · omega
          rcases val_pi_Q W_irred two_eq_W_Wbar W_not_dvd_Wbar (fun u => odd_sq_mod_W2) hnWy hnWz with ⟨qQ, hqQ, hnW_qQ⟩
          have hpow_eq : W ^ (ew + em + 2) * (r1 * (dm' * qQ)) = W ^ (8 * ex) * x' ^ 8 := by
            have hl : W ^ (ew + em + 2) * (r1 * (dm' * qQ)) = (W ^ ew * r1) * ((W ^ em * dm') * (W ^ 2 * qQ)) := by
              rw [npow_add, npow_add]; apply ext <;> simp <;> grind
            have hr : W ^ (8 * ex) * x' ^ 8 = (W ^ ex * x') ^ 8 := by rw [mul_pow, ← npow_mul_gen, Nat.mul_comm ex 8]
            have hs2_eq : s2 = z - y := by
              rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
              · exfalso; exact hW_dm.2 (by rw [← h1]; exact hW2_sum)
              · exact h2
            rw [hl, ← hr1, ← hdm', ← hqQ, ← hs2_eq, hpr, hx', hr]
          have hnW_lhs : ¬ Dvd W (r1 * (dm' * qQ)) := fun h => by
            cases irreducible_dvd_mul W_irred h with
            | inl h1 => exact hnW_r1 h1
            | inr h2 => cases irreducible_dvd_mul W_irred h2 with | inl h3 => exact hnW_dm' h3 | inr h4 => exact hnW_qQ h4
          have hnW_rhs : ¬ Dvd W (x' ^ 8) := fun h => hnW_x' (irreducible_dvd_pow W_irred h)
          have hsum_eq : ew + em + 2 = 8 * ex := by
            by_cases hlt : ew + em + 2 < 8 * ex
            · exfalso
              have hd : Dvd (W ^ (ew + em + 2 + 1)) (W ^ (ew + em + 2) * (r1 * (dm' * qQ))) := by
                rw [hpow_eq]; exact ⟨W ^ (8 * ex - (ew + em + 2 + 1)) * x' ^ 8, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le (by omega)]⟩
              rcases hd with ⟨m, hm⟩
              exact hnW_lhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero W_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
            · by_cases hgt : ew + em + 2 > 8 * ex
              · exfalso
                have hd : Dvd (W ^ (8 * ex + 1)) (W ^ (8 * ex) * x' ^ 8) := by
                  rw [← hpow_eq]; exact ⟨W ^ (ew + em + 2 - (8 * ex + 1)) * (r1 * (dm' * qQ)), by rw [← mul_assoc (W ^ (8 * ex + 1)), ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                rcases hd with ⟨m, hm⟩
                exact hnW_rhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero W_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
              · omega
          omega
        -- Determine `ewb % 8 ∈ {0, 1, 5}`!
        have hewb_mod : ewb % 8 = 0 ∨ ewb % 8 = 1 ∨ ewb % 8 = 5 := by
          by_cases h0 : ewb = 0
          · left; rw [h0]
          · by_cases h1 : ewb = 1
            · right; left; rw [h1]
            · right; right
              -- `Wbar^2 ∣ s1`! Since `s1 ∣ x^8`, `Wbar ∣ x`, hence `Wbar ∤ y, z`!
              have hWb2_s1 : Dvd (Wbar ^ 2) s1 := by
                rw [hr1, hr2]; exact ⟨W ^ ew * Wbar ^ (ewb - 2) * r2, by
                  have : Wbar ^ ewb = Wbar ^ 2 * Wbar ^ (ewb - 2) := by rw [← npow_add, Nat.add_sub_of_le (by omega)]
                  rw [this]; apply ext <;> simp <;> grind⟩
              have hWbx : Dvd Wbar x := irreducible_dvd_pow Wbar_irred (by rw [← hpr]; exact dvd_mul_of_dvd_left (dvd_trans ⟨Wbar, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hWb2_s1) _)
              have hnWby : ¬ Dvd Wbar y := fun h => by
                have hWb_s1 : Dvd Wbar s1 := dvd_trans ⟨Wbar, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hWb2_s1
                have hWbz : Dvd Wbar z := by
                  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · have : z = (z - y) + y := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hWb_s1 h
                  · have : z = (z + y) - y := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub hWb_s1 h
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one Wbar_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hWbz v))
              have hnWbz : ¬ Dvd Wbar z := fun h => by
                have hWb_s1 : Dvd Wbar s1 := dvd_trans ⟨Wbar, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hWb2_s1
                have hWby : Dvd Wbar y := by
                  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · have : y = z - (z - y) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub h hWb_s1
                  · have : y = (z + y) - z := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub hWb_s1 h
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one Wbar_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hWby u) (dvd_mul_of_dvd_right h v))
              -- Since `s1 + s2 = 2*z = Wbar * (W * z)` and `Wbar^2 ∣ s1`, we have `v_{Wbar}(s2) = 1`!
              have hs2_ne : s2 ≠ 0 := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hdp_ne; exact hdm_ne
              rcases extract_prime Wbar_irred hs2_ne with ⟨es2, rs2, hnWb_rs2, hrs2⟩
              have h2z_s : s1 + s2 = Wbar * (W * z) := by
                rw [← mul_assoc, mul_comm Wbar W, ← two_eq_W_Wbar]
                rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (apply ext <;> simp <;> omega)
              have hes2 : es2 = 1 := by
                have hWb_s2 : Dvd Wbar s2 := by
                  have : s2 = Wbar * (W * z) - s1 := by rw [← h2z_s]; apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub ⟨W * z, rfl⟩ (dvd_trans ⟨Wbar, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hWb2_s1)
                have hWb2_ns2 : ¬ Dvd (Wbar ^ 2) s2 := fun h2 => by
                  have hWb2_2z : Dvd (Wbar ^ 2) (Wbar * (W * z)) := by rw [← h2z_s]; exact dvd_add hWb2_s1 h2
                  rcases hWb2_2z with ⟨k, hk⟩
                  have hWb_wz : Dvd Wbar (W * z) := ⟨k, mul_left_cancel (irred_ne_zero Wbar_irred) (by rw [hk, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc])⟩
                  cases irreducible_dvd_mul Wbar_irred hWb_wz with | inl h => exact Wbar_not_dvd_W h | inr h => exact hnWbz h
                by_cases h0' : es2 = 0
                · subst h0'; rw [pow_zero, one_mul] at hrs2; rw [hrs2] at hWb_s2; exact absurd hWb_s2 hnWb_rs2
                · by_cases h2' : es2 ≥ 2
                  · exfalso; apply hWb2_ns2; rw [hrs2]
                    exact ⟨Wbar ^ (es2 - 2) * rs2, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le h2']⟩
                  · omega
              rcases val_pi_Q Wbar_irred (by rw [two_eq_W_Wbar, mul_comm]) Wbar_not_dvd_W (fun u => odd_sq_mod_Wbar2) hnWby hnWbz with ⟨qQ, hqQ, hnWb_qQ⟩
              rcases extract_prime Wbar_irred hx with ⟨ex, x', hnWb_x', hx'⟩
              have hpow_eq : Wbar ^ (ewb + es2 + 2) * ((W ^ ew * r2) * (rs2 * qQ)) = Wbar ^ (8 * ex) * x' ^ 8 := by
                have hl : Wbar ^ (ewb + es2 + 2) * ((W ^ ew * r2) * (rs2 * qQ)) = ((W ^ ew * Wbar ^ ewb) * r2) * ((Wbar ^ es2 * rs2) * (Wbar ^ 2 * qQ)) := by
                  rw [npow_add, npow_add]; apply ext <;> simp <;> grind
                have hr : Wbar ^ (8 * ex) * x' ^ 8 = (Wbar ^ ex * x') ^ 8 := by rw [mul_pow, ← npow_mul_gen, Nat.mul_comm ex 8]
                rw [hl, ← hs1_eq, ← hrs2, ← hqQ, hpr, hx', hr]
              have hnWb_lhs : ¬ Dvd Wbar ((W ^ ew * r2) * (rs2 * qQ)) := fun h => by
                cases irreducible_dvd_mul Wbar_irred h with
                | inl h1 => cases irreducible_dvd_mul Wbar_irred h1 with
                  | inl hw => exact Wbar_not_dvd_W (irreducible_dvd_pow Wbar_irred hw)
                  | inr hr2' => exact hnWb_r2 hr2'
                | inr h2 => cases irreducible_dvd_mul Wbar_irred h2 with | inl h3 => exact hnWb_rs2 h3 | inr h4 => exact hnWb_qQ h4
              have hnWb_rhs : ¬ Dvd Wbar (x' ^ 8) := fun h => hnWb_x' (irreducible_dvd_pow Wbar_irred h)
              have hsum_eq : ewb + es2 + 2 = 8 * ex := by
                by_cases hlt : ewb + es2 + 2 < 8 * ex
                · exfalso
                  have hd : Dvd (Wbar ^ (ewb + es2 + 2 + 1)) (Wbar ^ (ewb + es2 + 2) * ((W ^ ew * r2) * (rs2 * qQ))) := by
                    rw [hpow_eq]; exact ⟨Wbar ^ (8 * ex - (ewb + es2 + 2 + 1)) * x' ^ 8, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                  rcases hd with ⟨m, hm⟩
                  exact hnWb_lhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero Wbar_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
                · by_cases hgt : ewb + es2 + 2 > 8 * ex
                  · exfalso
                    have hd : Dvd (Wbar ^ (8 * ex + 1)) (Wbar ^ (8 * ex) * x' ^ 8) := by
                      rw [← hpow_eq]; exact ⟨Wbar ^ (ewb + es2 + 2 - (8 * ex + 1)) * ((W ^ ew * r2) * (rs2 * qQ)), by rw [← mul_assoc (Wbar ^ (8 * ex + 1)), ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                    rcases hd with ⟨m, hm⟩
                    exact hnWb_rhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero Wbar_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
                  · omega
              omega
        let t := W ^ (ew / 8) * Wbar ^ (ewb / 8) * t0
        have ht_ne : t ≠ 0 := mul_ne_zero' (mul_ne_zero' (pow_ne_zero (irred_ne_zero W_irred) _) (pow_ne_zero (irred_ne_zero Wbar_irred) _))
          (fun h0 => hs1_ne (by rw [hs1_eq, ht0, h0, pow_succ, mul_zero, mul_zero, mul_zero]))
        refine ⟨ew % 8, ewb % 8, u0, t, unit_cases hu0_1, ht_ne, ?_, hew_dm, hew_dp, hewb_mod⟩
        have h1 : W ^ ew = W ^ (ew % 8) * (W ^ (ew / 8)) ^ 8 := by rw [← npow_mul_gen, Nat.mul_comm (ew / 8) 8, ← npow_add, Nat.add_comm, Nat.div_add_mod]
        have h2 : Wbar ^ ewb = Wbar ^ (ewb % 8) * (Wbar ^ (ewb / 8)) ^ 8 := by rw [← npow_mul_gen, Nat.mul_comm (ewb / 8) 8, ← npow_add, Nat.add_comm, Nat.div_add_mod]
        rw [hs1_eq, ht0, h1, h2]; dsimp only [t]; rw [mul_pow, mul_pow]
        rw [mul_swap_mid_h7 (W ^ (ew % 8)), mul_swap_mid_h7 (W ^ (ew % 8) * Wbar ^ (ewb % 8))]
        congr 1
        rw [mul_comm _ u0, ← mul_assoc u0 (W ^ (ew % 8))]
      rcases split_8 (z - y) (z + y) hdm_ne hfac (Or.inl ⟨rfl, rfl⟩) with ⟨e1, e2, u1, a, hu1, ha_ne, ha_eq, he1_eq, _, he2_cases⟩
      rcases split_8 (z + y) (z - y) hdp_ne hfac2 (Or.inr ⟨rfl, rfl⟩) with ⟨f1, f2, u2, b, hu2, hb_ne, hb_eq, _, hf1_eq, hf2_cases⟩
      have he1 : e1 = 1 := he1_eq rfl
      have hf1 : f1 = 5 := hf1_eq rfl
      subst he1; subst hf1
      rcases exists_sign_pos ha_ne with ⟨sa, hsa, hpos_a⟩
      rcases exists_sign_pos hb_ne with ⟨sb, hsb, hpos_b⟩
      have hsa8 : sa ^ 8 = 1 := by rcases hsa with rfl | rfl <;> rfl
      have hsb8 : sb ^ 8 = 1 := by rcases hsb with rfl | rfl <;> rfl
      let a' := sa * a; let b' := sb * b
      have ha8' : a' ^ 8 = a ^ 8 := by rw [mul_pow, hsa8, one_mul]
      have hb8' : b' ^ 8 = b ^ 8 := by rw [mul_pow, hsb8, one_mul]
      have ha'_le : norm a' ≤ 2 := by
        have hle3 : norm a' ≤ 3 := Classical.byContradiction fun hgt => by
          have h48 : 4 ^ 8 ≤ norm a' ^ 8 := Nat.pow_le_pow_left (by omega : 4 ≤ norm a') 8
          have hu1_n : norm u1 = 1 := by rcases hu1 with rfl | rfl <;> rfl
          have hnm : norm (z - y) = 2 * 2 ^ e2 * norm a' ^ 8 := by
            rw [ha_eq, ← ha8', norm_mul_h7, norm_mul_h7, norm_mul_h7, hu1_n, Nat.one_mul, norm_pow_h7, norm_pow_h7, norm_pow_h7]; rfl
          have h2e : 2 ≤ 2 * 2 ^ e2 := by have : 1 ≤ 2 ^ e2 := Nat.one_le_pow _ _ (by omega); omega
          have := Nat.mul_le_mul h2e h48; omega
        have hne3 := no_norm_3 a'; omega
      have hb'_le : norm b' ≤ 2 := by
        have hle3 : norm b' ≤ 3 := Classical.byContradiction fun hgt => by
          have h48 : 4 ^ 8 ≤ norm b' ^ 8 := Nat.pow_le_pow_left (by omega : 4 ≤ norm b') 8
          have hu2_n : norm u2 = 1 := by rcases hu2 with rfl | rfl <;> rfl
          have hnm : norm (z + y) = 32 * 2 ^ f2 * norm b' ^ 8 := by
            rw [hb_eq, ← hb8', norm_mul_h7, norm_mul_h7, norm_mul_h7, hu2_n, Nat.one_mul, norm_pow_h7, norm_pow_h7, norm_pow_h7]; rfl
          have h32f : 32 ≤ 32 * 2 ^ f2 := by have : 1 ≤ 2 ^ f2 := Nat.one_le_pow _ _ (by omega); omega
          have := Nat.mul_le_mul h32f h48; omega
        have hne3 := no_norm_3 b'; omega
      let y' := u1 * y; let z' := u1 * z
      have hu1_sq : u1 * u1 = 1 := by rcases hu1 with rfl | rfl <;> rfl
      have hu1_8 : u1 ^ 8 = 1 := by rcases hu1 with rfl | rfl <;> rfl
      have hu1_ne : u1 ≠ 0 := by rcases hu1 with rfl | rfl <;> decide
      have hy' : y' ≠ 0 := mul_ne_zero' hu1_ne hy
      have hz' : z' ≠ 0 := mul_ne_zero' hu1_ne hz
      have hdm' : z' - y' = (W * Wbar ^ e2) * a' ^ 8 := by
        have : z' - y' = u1 * (z - y) := by simp only [y', z', sub_eq_add_neg, left_distrib, mul_neg]
        rw [this, ha_eq, ← ha8']
        rcases hu1 with rfl | rfl <;> (apply ext <;> simp [pow_succ, pow_zero] <;> grind)
      let u12 := u1 * u2
      have hu12 : u12 = 1 ∨ u12 = -1 := by rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> decide
      have hdp' : z' + y' = u12 * ((W ^ 5 * Wbar ^ f2) * b' ^ 8) := by
        have : z' + y' = u1 * (z + y) := (left_distrib u1 z y).symm
        rw [this, hb_eq, ← hb8']; dsimp only [u12]; apply ext <;> simp <;> grind
      have hu_mem : z' - y' ∈ h7EightU := by
        unfold h7EightU; rw [List.mem_flatMap]
        refine ⟨W * Wbar ^ e2, ?_, List.mem_map.mpr ⟨a', mem_h7Disk2Pos hpos_a ha'_le, hdm'.symm⟩⟩
        rcases he2_cases with rfl | rfl | rfl <;> decide
      have hv_mem : z' + y' ∈ h7EightV := by
        unfold h7EightV; rw [List.mem_flatMap]
        refine ⟨W ^ 5 * Wbar ^ f2, ?_, List.mem_flatMap.mpr ⟨b', mem_h7Disk2Pos hpos_b hb'_le, ?_⟩⟩
        · rcases hf2_cases with rfl | rfl | rfl <;> decide
        · rw [hdp']; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases hu12 with h1 | h1 <;> rw [h1]
          · left; rw [one_mul]
          · right; apply ext <;> simp <;> omega
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp h7_n8_check (z' - y') hu_mem) (z' + y') hv_mem
      unfold checkH7EightPair at hchk; dsimp only at hchk
      have ha1 : (z' - y').a + (z' + y').a = 2 * z'.a := by simp only [a_sub, a_add]; omega
      have hb1 : (z' - y').b + (z' + y').b = 2 * z'.b := by simp only [b_sub, b_add]; omega
      have ha2 : (z' + y').a - (z' - y').a = 2 * y'.a := by simp only [a_sub, a_add]; omega
      have hb2 : (z' + y').b - (z' - y').b = 2 * y'.b := by simp only [b_sub, b_add]; omega
      rw [ha1, hb1, ha2, hb2] at hchk
      have hm1 : (2 * z'.a) % 2 = 0 := by omega
      have hm2 : (2 * z'.b) % 2 = 0 := by omega
      have hdz : (⟨(2 * z'.a) / 2, (2 * z'.b) / 2⟩ : Heegner7) = z' := by apply ext <;> simp <;> omega
      have hdy : (⟨(2 * y'.a) / 2, (2 * y'.b) / 2⟩ : Heegner7) = y' := by apply ext <;> simp <;> omega
      simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdz, hdy,
                 beq_false_of_ne hy', beq_false_of_ne hz', Bool.or_self, Bool.false_eq_true] at hchk
      have hnp := not_pow_of_checkNotPowK hchk (norm x)
      have heq_norm : norm x ^ 8 = norm (z' ^ 8 - y' ^ 8) := by
        have hzy' : z' ^ 8 - y' ^ 8 = z ^ 8 - y ^ 8 := by simp only [y', z', mul_pow, hu1_8, one_mul]
        rw [hzy', ← heq', norm_pow_h7]
      exact hnp heq_norm
    -- Ensure `W^2 ∣ (z + y)` (or swap `y ↔ -y` since `W^8 ∣ (z-y)(z+y)(Q2)(Q4)` and `v_W(Q2*Q4) = 2`):
    have heq' : x ^ 8 = z ^ 8 - y ^ 8 := by rw [← heq]; apply ext <;> simp only [a_add, b_add, a_sub, b_sub] <;> omega
    by_cases hW2p : Dvd (W ^ 2) (z + y)
    · exact kill_ordered_yz hy hz hyz hby hbz hnWy hnWz heq' hW2p
    · have hW2m : Dvd (W ^ 2) (z - y) := by
        -- Since `z - y` and `z + y` are both div by `W` and `(z - y) + (z + y) = 2*z = W * (Wbar * z)`,
        -- Wait: `W^8 ∣ (z-y)*(z+y)*(z^2+y^2)*(z^4+y^4)`. Actually `z^2 - y^2 = (z-y)(z+y)` is div by `W^2`
        -- (since `z^2 ≡ 1`, `y^2 ≡ 1` mod `W^2` => `W^2 ∣ (z-y)(z+y)`). If `W^2 ∤ (z+y)` and `W^2 ∤ (z-y)`:
        -- then `v_W(z-y) = 1` and `v_W(z+y) = 1` => `v_W((z-y)(z+y)) = 2`, impossible since `v_W(Q2) = 1`, `v_W(Q4) = 1`, `2+1+1 = 4 < 8`!
        have hW_p : Dvd W (z + y) := (W_dvd_iff _).mpr (by
          have hyo : y.a % 2 ≠ 0 := fun h => hnWy ((W_dvd_iff y).mpr h)
          have hzo : z.a % 2 ≠ 0 := fun h => hnWz ((W_dvd_iff z).mpr h)
          simp only [a_add]; omega)
        rcases hW_p with ⟨kp, hkp⟩
        have hnW_kp : ¬ Dvd W kp := fun ⟨k2, hk2⟩ => hW2p ⟨k2, by rw [hkp, hk2, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc]⟩
        -- `W^8 ∣ x^8 = (z-y)*(W*kp)*(z^2+y^2)*(z^4+y^4)` and `W^3 ∤ (z^2+y^2)*(z^4+y^4)`!
        have hW4_prod : Dvd (W ^ 4) ((z - y) * (z + y)) := by
          have hW8 : Dvd (W ^ 8) (((z - y) * (z + y)) * ((z ^ 2 + y ^ 2) * (z ^ 4 + y ^ 4))) := by
            rw [mul_assoc, diff_pow8_factor, ← heq']
            rcases hWx with ⟨k, hk⟩; exact ⟨k ^ 8, by rw [hk, mul_pow]⟩
          -- `z^2 + y^2 = W * r1` (W ∤ r1), `z^4 + y^4 = W * r2` (W ∤ r2) -> cancel W^2!
          have exact1 : ∀ {U : Heegner7}, Dvd (W ^ 2) (U - ⟨2, 0⟩) → ∃ r, U = W * r ∧ ¬ Dvd W r := by
            intro U ⟨k, hk⟩
            refine ⟨Wbar + W * k, ?_, fun h => W_not_dvd_Wbar ?_⟩
            · have : U = ⟨2, 0⟩ + W ^ 2 * k := by rw [← hk]; apply ext <;> simp <;> omega
              rw [this, two_eq_W_Wbar, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, left_distrib]
            · have : Wbar = (Wbar + W * k) - W * k := by apply ext <;> simp <;> omega
              rw [this]; exact dvd_sub h ⟨k, rfl⟩
          have hQ2_2 : Dvd (W ^ 2) ((z ^ 2 + y ^ 2) - ⟨2, 0⟩) := by
            have : (z ^ 2 + y ^ 2) - ⟨2, 0⟩ = (z ^ 2 - 1) + (y ^ 2 - 1) := by apply ext <;> simp <;> omega
            rw [this]; exact dvd_add (odd_sq_mod_W2 hnWz) (odd_sq_mod_W2 hnWy)
          have hQ4_2 : Dvd (W ^ 2) ((z ^ 4 + y ^ 4) - ⟨2, 0⟩) := by
            have : (z ^ 4 + y ^ 4) - ⟨2, 0⟩ = ((z ^ 2) ^ 2 - 1) + ((y ^ 2) ^ 2 - 1) := by
              rw [← npow_mul_gen, ← npow_mul_gen]; apply ext <;> simp <;> omega
            rw [this]; exact dvd_add (dvd_pow_sub_one (odd_sq_mod_W2 hnWz) 2) (dvd_pow_sub_one (odd_sq_mod_W2 hnWy) 2)
          rcases exact1 hQ2_2 with ⟨r1, hr1, hnr1⟩
          rcases exact1 hQ4_2 with ⟨r2, hr2, hnr2⟩
          have hW6 : Dvd (W ^ 6) (((z - y) * (z + y)) * (r1 * r2)) := by
            rcases hW8 with ⟨t, ht⟩; refine ⟨t, ?_⟩
            have hmul : W ^ 2 * (((z - y) * (z + y)) * (r1 * r2)) = W ^ 2 * (W ^ 6 * t) := by
              have h1 : W ^ 2 * (((z - y) * (z + y)) * (r1 * r2)) = ((z - y) * (z + y)) * ((W * r1) * (W * r2)) := by
                rw [pow_succ, pow_succ, pow_zero, one_mul]; apply ext <;> simp <;> grind
              have h2 : W ^ 2 * (W ^ 6 * t) = W ^ 8 * t := by rw [← mul_assoc, ← npow_add]
              rw [h1, ← hr1, ← hr2, ht, h2]
            exact mul_left_cancel (pow_ne_zero (irred_ne_zero W_irred) 2) hmul
          have hnr12 : ¬ Dvd W (r1 * r2) := fun h => by cases irreducible_dvd_mul W_irred h with | inl h1 => exact hnr1 h1 | inr h2 => exact hnr2 h2
          exact dvd_trans ⟨W ^ 2, by rw [← npow_add]⟩ (pow_dvd_of_pow_dvd_mul W_irred hnr12 6 hW6)
        have hW3 : Dvd (W ^ 3) ((z - y) * kp) := by
          rcases hW4_prod with ⟨t, ht⟩; refine ⟨t, ?_⟩
          have hmul : W * ((z - y) * kp) = W * (W ^ 3 * t) := by
            have h1 : W * ((z - y) * kp) = (z - y) * (W * kp) := by rw [← mul_assoc, mul_comm W, mul_assoc]
            have h2 : W * (W ^ 3 * t) = W ^ 4 * t := by
              rw [← mul_assoc, show W * W ^ 3 = W ^ 4 from by rw [mul_comm, ← pow_succ]]
            rw [h1, ← hkp, ht, h2]
          exact mul_left_cancel (irred_ne_zero W_irred) hmul
        exact dvd_trans ⟨W, by rw [pow_succ]⟩ (pow_dvd_of_pow_dvd_mul W_irred hnW_kp 3 hW3)
      have hny : -y ≠ 0 := fun h => hy (by rw [← neg_neg y, h, neg_zero'])
      exact kill_ordered_yz hny hz (isCoprime_neg_left hyz) (by rw [norm_neg_h7]; exact hby) hbz
        (fun h => hnWy (dvd_neg_iff.mp h)) hnWz (by rw [neg_pow_even y 4]; exact heq')
        (by rw [← sub_eq_add_neg]; exact hW2m)
  rcases hWx_or_y with hWx | hWy
  · exact kill_W_x hx hy hz hxy hyz hzx hbx hby hbz heq hWx
  · exact kill_W_x hy hx hz (isCoprime_symm hxy) (isCoprime_symm hzx) (isCoprime_symm hyz)
      hby hbx hbz (by rw [add_comm]; exact heq) hWy

-- 3E-2: `n = 6` in `Heegner7` (`|x|, |y|, |z| < 596`)
private theorem diff_pow6_factor_h7 (z y : Heegner7) :
    (z - y) * ((z + y) * ((z ^ 2 + y * z + y ^ 2) * (z ^ 2 - y * z + y ^ 2))) = z ^ 6 - y ^ 6 := by
  have h1 : (z - y) * (z ^ 2 + y * z + y ^ 2) = z ^ 3 - y ^ 3 := by
    apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have h2 : (z + y) * (z ^ 2 - y * z + y ^ 2) = z ^ 3 + y ^ 3 := by
    apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have h3 : (z ^ 3 - y ^ 3) * (z ^ 3 + y ^ 3) = z ^ 6 - y ^ 6 := by
    have hz6 : z ^ 6 = (z ^ 3) ^ 2 := by rw [← npow_mul_gen]
    have hy6 : y ^ 6 = (y ^ 3) ^ 2 := by rw [← npow_mul_gen]
    rw [hz6, hy6]; let u := z ^ 3; let v := y ^ 3
    show (u - v) * (u + v) = u ^ 2 - v ^ 2; apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have hre : (z - y) * ((z + y) * ((z ^ 2 + y * z + y ^ 2) * (z ^ 2 - y * z + y ^ 2))) =
             ((z - y) * (z ^ 2 + y * z + y ^ 2)) * ((z + y) * (z ^ 2 - y * z + y ^ 2)) := by
    rw [← mul_assoc (z - y), mul_swap_mid_h7 (z - y) (z + y)]
  rw [hre, h1, h2, h3]

def h7Disk10Pos : List Heegner7 :=
  (h7Disk 10 4 2).filter (fun z => decide (z.a > 0) || (decide (z.a = 0) && decide (z.b > 0)))

private theorem mem_h7Disk10Pos {t : Heegner7} (hpos : t.a > 0 ∨ (t.a = 0 ∧ t.b > 0)) (hn : norm t ≤ 10) :
    t ∈ h7Disk10Pos := by
  have ht0 : t ≠ 0 := fun h => by subst h; simp at hpos
  have h4 := four_norm_h7 t
  have h1 := sq_nonneg (2 * t.a + t.b); have h2 := sq_nonneg t.b
  have hb : t.b.natAbs ≤ 2 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 3 ≤ t.b.natAbs) (by omega : 3 ≤ t.b.natAbs)
    have := sq_eq_natAbs_sq t.b; omega
  have ha : t.a.natAbs ≤ 4 := Classical.byContradiction fun hgt => by
    have h2ab : (2 * t.a + t.b).natAbs ≤ 6 := Classical.byContradiction fun hgt' => by
      have := Nat.mul_le_mul (by omega : 7 ≤ (2 * t.a + t.b).natAbs) (by omega : 7 ≤ (2 * t.a + t.b).natAbs)
      have := sq_eq_natAbs_sq (2 * t.a + t.b); omega
    omega
  have hflt : (decide (t.a > 0) || (decide (t.a = 0) && decide (t.b > 0))) = true := by
    rcases hpos with h1 | ⟨h1, h2⟩
    · rw [decide_eq_true h1]; rfl
    · rw [decide_eq_true h1, decide_eq_true h2]; simp only [Bool.and_true, Bool.or_true]
  exact List.mem_filter.mpr ⟨mem_h7Disk ht0 hn ha hb, hflt⟩

def h7SixU : List Heegner7 :=
  (([W, W * Wbar, W * Wbar ^ 5] : List Heegner7).flatMap fun fw =>
    ([1, threeH7 ^ 5] : List Heegner7).flatMap fun f3 =>
      h7Disk10Pos.map fun a => fw * f3 * a ^ 6).filter (fun u => norm u < 1420864)

def h7SixV : List Heegner7 :=
  (([W ^ 5, W ^ 5 * Wbar ^ 5, W ^ 5 * Wbar] : List Heegner7).flatMap fun fw =>
    ([1, threeH7 ^ 5] : List Heegner7).flatMap fun f3 =>
      h7Disk10Pos.flatMap fun b =>
        let v := fw * f3 * b ^ 6
        [v, -v]).filter (fun v => norm v < 1420864)

def checkH7SixPair (u v : Heegner7) : Bool :=
  let tz_a := u.a + v.a
  let tz_b := u.b + v.b
  if tz_a % 2 == 0 && tz_b % 2 == 0 then
    let z : Heegner7 := ⟨tz_a / 2, tz_b / 2⟩
    let y : Heegner7 := ⟨(v.a - u.a) / 2, (v.b - u.b) / 2⟩
    if y == 0 || z == 0 then true
    else checkNotPowK 6 (norm (z ^ 6 - y ^ 6))
  else true

theorem h7_n6_check :
    h7SixU.all (fun u => h7SixV.all (fun v => checkH7SixPair u v)) = true := by
  decide

/-- **Complete Formal Elimination of `n = 6` over `O_{Q(sqrt(-7))}` below cutoff `|x|,|y|,|z| < 596`**! -/
theorem flt_six_bounded {x y z : Heegner7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 596 * 596) (hby : norm y < 596 * 596) (hbz : norm z < 596 * 596)
    (heq : x ^ 6 + y ^ 6 = z ^ 6) : False := by
  have hnWz : ¬ Dvd W z := fun hWz => by
    have hnWx : ¬ Dvd W x := fun h => by
      rcases hzx with ⟨u, v, huv⟩
      exact irred_not_dvd_one W_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hWz u) (dvd_mul_of_dvd_right h v))
    have hnWy : ¬ Dvd W y := fun h => by
      rcases hyz with ⟨u, v, huv⟩
      exact irred_not_dvd_one W_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hWz v))
    have hx6 : Dvd (W ^ 2) (x ^ 6 - 1) := by
      rw [show x ^ 6 = (x ^ 2) ^ 3 from by rw [← npow_mul_gen]]
      exact dvd_pow_sub_one (odd_sq_mod_W2 hnWx) 3
    have hy6 : Dvd (W ^ 2) (y ^ 6 - 1) := by
      rw [show y ^ 6 = (y ^ 2) ^ 3 from by rw [← npow_mul_gen]]
      exact dvd_pow_sub_one (odd_sq_mod_W2 hnWy) 3
    have hz6 : Dvd (W ^ 2) (z ^ 6) := by
      rcases hWz with ⟨k, hk⟩
      exact ⟨W ^ 4 * k ^ 6, by rw [hk, mul_pow, ← mul_assoc, ← npow_add]⟩
    have h2 : Dvd (W ^ 2) (⟨2, 0⟩ : Heegner7) := by
      have : (⟨2, 0⟩ : Heegner7) = z ^ 6 - (x ^ 6 - 1) - (y ^ 6 - 1) := by
        rw [← heq]; apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub (dvd_sub hz6 hx6) hy6
    exact W2_not_dvd_two h2
  have hWx_or_y : Dvd W x ∨ Dvd W y := by
    by_cases hWx : Dvd W x
    · exact Or.inl hWx
    · by_cases hWy : Dvd W y
      · exact Or.inr hWy
      · exfalso; apply hnWz
        have hx1 : x.a % 2 = 1 := by have : x.a % 2 ≠ 0 := fun h => hWx ((W_dvd_iff x).mpr h); omega
        have hy1 : y.a % 2 = 1 := by have : y.a % 2 ≠ 0 := fun h => hWy ((W_dvd_iff y).mpr h); omega
        have hpow_odd : ∀ u : Heegner7, u.a % 2 = 1 → (u ^ 6).a % 2 = 1 := by
          intro u hu
          have step : ∀ k : Nat, (u ^ k).a % 2 = 1 := by
            intro k; induction k with
            | zero => rfl
            | succ k ih =>
              rw [pow_succ, a_mul]
              have h1 : ((u ^ k).a * u.a) % 2 = 1 := by rw [Int.mul_emod, ih, hu]; rfl
              have h2 : (2 * (u ^ k).b * u.b) % 2 = 0 := by rw [Int.mul_assoc]; omega
              omega
          exact step 6
        exact irreducible_dvd_pow W_irred ((W_dvd_iff (z ^ 6)).mpr (by rw [← heq, a_add]; have := hpow_odd x hx1; have := hpow_odd y hy1; omega))
  have kill_W_x : ∀ {x y z : Heegner7},
      x ≠ 0 → y ≠ 0 → z ≠ 0 →
      IsCoprime x y → IsCoprime y z → IsCoprime z x →
      norm x < 596 * 596 → norm y < 596 * 596 → norm z < 596 * 596 →
      x ^ 6 + y ^ 6 = z ^ 6 → Dvd W x → False := by
    intro x y z hx hy hz hxy hyz hzx hbx hby hbz heq hWx
    have hnWy : ¬ Dvd W y := fun h => by
      rcases hxy with ⟨u, v, huv⟩; exact irred_not_dvd_one W_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hWx u) (dvd_mul_of_dvd_right h v))
    have hnWz : ¬ Dvd W z := fun h => by
      rcases hzx with ⟨u, v, huv⟩; exact irred_not_dvd_one W_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hWx v))
    have kill_ordered_yz : ∀ {y z : Heegner7},
        y ≠ 0 → z ≠ 0 → IsCoprime y z →
        norm y < 596 * 596 → norm z < 596 * 596 →
        ¬ Dvd W y → ¬ Dvd W z →
        x ^ 6 = z ^ 6 - y ^ 6 → Dvd (W ^ 2) (z + y) → False := by
      intro y z hy hz hyz hby hbz hnWy hnWz heq' hW2_sum
      let P1 := z ^ 2 + y * z + y ^ 2
      let P2 := z ^ 2 - y * z + y ^ 2
      have hfac : (z - y) * ((z + y) * (P1 * P2)) = x ^ 6 := by rw [diff_pow6_factor_h7 z y, ← heq']
      have hfac2 : (z + y) * ((z - y) * (P1 * P2)) = x ^ 6 := by
        rw [← hfac, ← mul_assoc, mul_comm (z + y) (z - y), mul_assoc]
      have hdm_ne : z - y ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfac; exact pow_ne_zero hx 6 hfac.symm
      have hdp_ne : z + y ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfac2; exact pow_ne_zero hx 6 hfac2.symm
      have hdm_bd : norm (z - y) < 1420864 := by
        have := norm_para_h7 z (-y); rw [norm_neg_h7] at this; rw [sub_eq_add_neg]; omega
      have hdp_bd : norm (z + y) < 1420864 := by have := norm_para_h7 z y; omega
      have hnW_P : ¬ Dvd W (P1 * P2) := fun h => by
        have hyo : y.a % 2 ≠ 0 := fun h' => hnWy ((W_dvd_iff y).mpr h')
        have hzo : z.a % 2 ≠ 0 := fun h' => hnWz ((W_dvd_iff z).mpr h')
        have hy1 : y.a % 2 = 1 := by omega
        have hz1 : z.a % 2 = 1 := by omega
        have h1 : (y.a * y.a) % 2 = 1 := by rw [Int.mul_emod, hy1]; rfl
        have h2 : (z.a * z.a) % 2 = 1 := by rw [Int.mul_emod, hz1]; rfl
        have h3 : (y.a * z.a) % 2 = 1 := by rw [Int.mul_emod, hy1, hz1]; rfl
        have hz2 : z ^ 2 = z * z := by rw [pow_succ, pow_succ, pow_zero, one_mul]
        have hy2 : y ^ 2 = y * y := by rw [pow_succ, pow_succ, pow_zero, one_mul]
        have hev : ∀ a b : Int, (2 * a * b) % 2 = 0 := fun a b => by rw [Int.mul_assoc]; omega
        have e1 := hev z.b z.b; have e2 := hev y.b z.b; have e3 := hev y.b y.b
        cases irreducible_dvd_mul W_irred h with
        | inl hP1 =>
          have hP1' := (W_dvd_iff _).mp hP1
          dsimp only [P1] at hP1'; rw [hz2, hy2] at hP1'; simp only [a_add, a_mul] at hP1'; omega
        | inr hP2 =>
          have hP2' := (W_dvd_iff _).mp hP2
          dsimp only [P2] at hP2'; rw [hz2, hy2] at hP2'; simp only [a_add, a_sub, a_mul] at hP2'; omega
      have split_6 : ∀ (s1 s2 : Heegner7), s1 ≠ 0 → s1 * (s2 * (P1 * P2)) = x ^ 6 →
          (s1 = z - y ∧ s2 = z + y) ∨ (s1 = z + y ∧ s2 = z - y) →
          ∃ (e1 e2 e3 : Nat) (u t : Heegner7), (u = 1 ∨ u = -1) ∧ t ≠ 0 ∧
            s1 = u * W ^ e1 * Wbar ^ e2 * threeH7 ^ e3 * t ^ 6 ∧
            (s1 = z - y → e1 = 1) ∧ (s1 = z + y → e1 = 5) ∧
            (e2 = 0 ∨ e2 = 1 ∨ e2 = 5) ∧ (e3 = 0 ∨ e3 = 5) := by
        intro s1 s2 hs1_ne hpr hcase
        rcases extract_prime W_irred hs1_ne with ⟨ew, r1, hnW_r1, hr1⟩
        have hr1_ne : r1 ≠ 0 := fun h0 => hs1_ne (by rw [hr1, h0, mul_zero])
        rcases extract_prime Wbar_irred hr1_ne with ⟨ewb, r2, hnWb_r2, hr2⟩
        have hr2_ne : r2 ≠ 0 := fun h0 => hr1_ne (by rw [hr2, h0, mul_zero])
        rcases extract_prime three_irred hr2_ne with ⟨e3, r3, hn3_r3, hr3⟩
        have hnW_r3 : ¬ Dvd W r3 := fun h => hnW_r1 (by rw [hr2, hr3]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
        have hnWb_r3 : ¬ Dvd Wbar r3 := fun h => hnWb_r2 (by rw [hr3]; exact dvd_mul_of_dvd_right h _)
        have hs1_eq : s1 = (W ^ ew * Wbar ^ ewb * threeH7 ^ e3) * r3 := by rw [hr1, hr2, hr3, mul_assoc, mul_assoc]
        have hcop_r3 : IsCoprime r3 ((W ^ ew * Wbar ^ ewb * threeH7 ^ e3) * (s2 * (P1 * P2))) := by
          have hr3_ne : r3 ≠ 0 := fun h0 => hs1_ne (by rw [hs1_eq, h0, mul_zero])
          apply isCoprime_of_no_common_divisor; intro d hd1 hd2
          by_cases h1 : norm d = 1
          · exact h1
          · exfalso
            have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hd1 with ⟨k, hk⟩; rw [zero_mul] at hk; exact hr3_ne hk
            have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
            rcases exists_irreducible_dvd hd_gt with ⟨q, hq, hqd⟩
            have hq_r3 : Dvd q r3 := dvd_trans hqd hd1
            have hq_s1 : Dvd q s1 := dvd_trans hq_r3 ⟨_, by rw [hs1_eq, mul_comm]⟩
            have hq_nW : ¬ Dvd q W := fun h => hnW_r3 (dvd_trans (irred_dvd_irred hq W_irred h) hq_r3)
            have hq_nWb : ¬ Dvd q Wbar := fun h => hnWb_r3 (dvd_trans (irred_dvd_irred hq Wbar_irred h) hq_r3)
            have hq_n3 : ¬ Dvd q threeH7 := fun h => hn3_r3 (dvd_trans (irred_dvd_irred hq three_irred h) hq_r3)
            have hq_n2 : ¬ Dvd q (⟨2, 0⟩ : Heegner7) := fun h => by
              rw [two_eq_W_Wbar] at h; cases irreducible_dvd_mul hq h with | inl h' => exact hq_nW h' | inr h' => exact hq_nWb h'
            have hq_nyz : ¬ Dvd q y ∧ ¬ Dvd q z := by
              have hboth : Dvd q y → Dvd q z → False := fun h1 h2 => by
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one hq (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))
              constructor
              · intro h1; apply hboth h1
                rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · have : z = (z - y) + y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add hq_s1 h1
                · have : z = (z + y) - y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hq_s1 h1
              · intro h2; apply hboth _ h2
                rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · have : y = z - (z - y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub h2 hq_s1
                · have : y = (z + y) - z := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hq_s1 h2
            cases irreducible_dvd_mul hq (dvd_trans hqd hd2) with
            | inl hq_f =>
              cases irreducible_dvd_mul hq hq_f with
              | inl hq_f1 => cases irreducible_dvd_mul hq hq_f1 with
                | inl h => exact hq_nW (irreducible_dvd_pow hq h)
                | inr h => exact hq_nWb (irreducible_dvd_pow hq h)
              | inr h => exact hq_n3 (irreducible_dvd_pow hq h)
            | inr hq_rest =>
              cases irreducible_dvd_mul hq hq_rest with
              | inl hq_s2 =>
                have hq_2z : Dvd q (⟨2, 0⟩ * z) := by
                  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have : (⟨2, 0⟩ : Heegner7) * z = (z - y) + (z + y) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hq_s1 hq_s2
                  · have : (⟨2, 0⟩ : Heegner7) * z = (z + y) + (z - y) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hq_s1 hq_s2
                cases irreducible_dvd_mul hq hq_2z with | inl h => exact hq_n2 h | inr h => exact hq_nyz.2 h
              | inr hq_P =>
                cases irreducible_dvd_mul hq hq_P with
                | inl hq_P1 =>
                  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · have h3yz : Dvd q (threeH7 * (y * z)) := by
                      have : threeH7 * (y * z) = P1 - (z - y) ^ 2 := by
                        show _ = (z ^ 2 + y * z + y ^ 2) - _; apply ext <;> simp [threeH7, pow_succ, pow_zero] <;> grind
                      rw [this]; exact dvd_sub hq_P1 (by rw [pow_succ]; exact dvd_mul_of_dvd_right hq_s1 _)
                    cases irreducible_dvd_mul hq h3yz with
                    | inl h => exact hq_n3 h
                    | inr h => cases irreducible_dvd_mul hq h with | inl h' => exact hq_nyz.1 h' | inr h' => exact hq_nyz.2 h'
                  · have hyz' : Dvd q (y * z) := by
                      have : y * z = (z + y) ^ 2 - P1 := by
                        show _ = _ - (z ^ 2 + y * z + y ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
                      rw [this]; exact dvd_sub (by rw [pow_succ]; exact dvd_mul_of_dvd_right hq_s1 _) hq_P1
                    cases irreducible_dvd_mul hq hyz' with | inl h' => exact hq_nyz.1 h' | inr h' => exact hq_nyz.2 h'
                | inr hq_P2 =>
                  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · have hyz' : Dvd q (y * z) := by
                      have : y * z = P2 - (z - y) ^ 2 := by
                        show _ = (z ^ 2 - y * z + y ^ 2) - _; apply ext <;> simp [pow_succ, pow_zero] <;> grind
                      rw [this]; exact dvd_sub hq_P2 (by rw [pow_succ]; exact dvd_mul_of_dvd_right hq_s1 _)
                    cases irreducible_dvd_mul hq hyz' with | inl h' => exact hq_nyz.1 h' | inr h' => exact hq_nyz.2 h'
                  · have h3yz : Dvd q (threeH7 * (y * z)) := by
                      have : threeH7 * (y * z) = (z + y) ^ 2 - P2 := by
                        show _ = _ - (z ^ 2 - y * z + y ^ 2); apply ext <;> simp [threeH7, pow_succ, pow_zero] <;> grind
                      rw [this]; exact dvd_sub (by rw [pow_succ]; exact dvd_mul_of_dvd_right hq_s1 _) hq_P2
                    cases irreducible_dvd_mul hq h3yz with
                    | inl h => exact hq_n3 h
                    | inr h => cases irreducible_dvd_mul hq h with | inl h' => exact hq_nyz.1 h' | inr h' => exact hq_nyz.2 h'
        rcases split_coprime_part (k := 6) (by omega) hs1_ne hs1_eq hpr hcop_r3 with ⟨u0, t0, hu0_1, ht0⟩
        -- Exact `ew % 6`:
        have hW_dm : Dvd W (z - y) ∧ ¬ Dvd (W ^ 2) (z - y) := by
          have h2z : (z - y) + (z + y) = W * (Wbar * z) := by rw [← mul_assoc, ← two_eq_W_Wbar]; apply ext <;> simp <;> omega
          constructor
          · have : z - y = W * (Wbar * z) - (z + y) := by rw [← h2z]; apply ext <;> simp <;> omega
            rw [this]; exact dvd_sub ⟨Wbar * z, rfl⟩ (dvd_trans ⟨W, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hW2_sum)
          · intro h2; have hW2_2z : Dvd (W ^ 2) (W * (Wbar * z)) := by rw [← h2z]; exact dvd_add h2 hW2_sum
            rcases hW2_2z with ⟨k, hk⟩
            have hW_wbz : Dvd W (Wbar * z) := ⟨k, mul_left_cancel (irred_ne_zero W_irred) (by rw [hk, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc])⟩
            cases irreducible_dvd_mul W_irred hW_wbz with | inl h => exact W_not_dvd_Wbar h | inr h => exact hnWz h
        have hew_dm : s1 = z - y → ew % 6 = 1 := fun h => by
          subst h
          have he1 : ew = 1 := by
            by_cases h0 : ew = 0
            · subst h0; rw [pow_zero, one_mul] at hr1; rw [hr1] at hW_dm; exact absurd hW_dm.1 hnW_r1
            · by_cases h2 : ew ≥ 2
              · exfalso; apply hW_dm.2; rw [hr1]
                exact ⟨W ^ (ew - 2) * r1, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le h2]⟩
              · omega
          rw [he1]
        have hew_dp : s1 = z + y → ew % 6 = 5 := fun h => by
          subst h
          rcases extract_prime W_irred hx with ⟨ex, x', hnW_x', hx'⟩
          rcases extract_prime W_irred hdm_ne with ⟨em, dm', hnW_dm', hdm'⟩
          have hem : em = 1 := by
            by_cases h0 : em = 0
            · subst h0; rw [pow_zero, one_mul] at hdm'; rw [hdm'] at hW_dm; exact absurd hW_dm.1 hnW_dm'
            · by_cases h2 : em ≥ 2
              · exfalso; apply hW_dm.2; rw [hdm']
                exact ⟨W ^ (em - 2) * dm', by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le h2]⟩
              · omega
          have hs2_eq : s2 = z - y := by
            rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
            · exfalso; exact hW_dm.2 (by rw [← h1]; exact hW2_sum)
            · exact h2
          have hpow_eq : W ^ (ew + em) * (r1 * (dm' * (P1 * P2))) = W ^ (6 * ex) * x' ^ 6 := by
            have hl : W ^ (ew + em) * (r1 * (dm' * (P1 * P2))) = (W ^ ew * r1) * ((W ^ em * dm') * (P1 * P2)) := by
              rw [npow_add]; apply ext <;> simp <;> grind
            have hr : W ^ (6 * ex) * x' ^ 6 = (W ^ ex * x') ^ 6 := by rw [mul_pow, ← npow_mul_gen, Nat.mul_comm ex 6]
            rw [hl, ← hr1, ← hdm', ← hs2_eq, hpr, hx', hr]
          have hnW_lhs : ¬ Dvd W (r1 * (dm' * (P1 * P2))) := fun h => by
            cases irreducible_dvd_mul W_irred h with
            | inl h1 => exact hnW_r1 h1
            | inr h2 => cases irreducible_dvd_mul W_irred h2 with | inl h3 => exact hnW_dm' h3 | inr h4 => exact hnW_P h4
          have hnW_rhs : ¬ Dvd W (x' ^ 6) := fun h => hnW_x' (irreducible_dvd_pow W_irred h)
          have hsum_eq : ew + em = 6 * ex := by
            by_cases hlt : ew + em < 6 * ex
            · exfalso
              have hd : Dvd (W ^ (ew + em + 1)) (W ^ (ew + em) * (r1 * (dm' * (P1 * P2)))) := by
                rw [hpow_eq]; exact ⟨W ^ (6 * ex - (ew + em + 1)) * x' ^ 6, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le (by omega)]⟩
              rcases hd with ⟨m, hm⟩
              exact hnW_lhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero W_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
            · by_cases hgt : ew + em > 6 * ex
              · exfalso
                have hd : Dvd (W ^ (6 * ex + 1)) (W ^ (6 * ex) * x' ^ 6) := by
                  rw [← hpow_eq]; exact ⟨W ^ (ew + em - (6 * ex + 1)) * (r1 * (dm' * (P1 * P2))), by rw [← mul_assoc (W ^ (6 * ex + 1)), ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                rcases hd with ⟨m, hm⟩
                exact hnW_rhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero W_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
              · omega
          omega
        -- Exact `ewb % 6 ∈ {0, 1, 5}`:
        have hewb_mod : ewb % 6 = 0 ∨ ewb % 6 = 1 ∨ ewb % 6 = 5 := by
          by_cases h0 : ewb = 0
          · left; rw [h0]
          · by_cases h1 : ewb = 1
            · right; left; rw [h1]
            · right; right
              have hWb2_s1 : Dvd (Wbar ^ 2) s1 := by
                rw [hr1, hr2]; exact ⟨W ^ ew * Wbar ^ (ewb - 2) * r2, by
                  have : Wbar ^ ewb = Wbar ^ 2 * Wbar ^ (ewb - 2) := by rw [← npow_add, Nat.add_sub_of_le (by omega)]
                  rw [this]; apply ext <;> simp <;> grind⟩
              have hnWby : ¬ Dvd Wbar y := fun h => by
                have hWb_s1 : Dvd Wbar s1 := dvd_trans ⟨Wbar, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hWb2_s1
                have hWbz : Dvd Wbar z := by
                  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · have : z = (z - y) + y := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hWb_s1 h
                  · have : z = (z + y) - y := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub hWb_s1 h
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one Wbar_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hWbz v))
              have hnWbz : ¬ Dvd Wbar z := fun h => by
                have hWb_s1 : Dvd Wbar s1 := dvd_trans ⟨Wbar, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hWb2_s1
                have hWby : Dvd Wbar y := by
                  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · have : y = z - (z - y) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub h hWb_s1
                  · have : y = (z + y) - z := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub hWb_s1 h
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one Wbar_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hWby u) (dvd_mul_of_dvd_right h v))
              have hnWb_P : ¬ Dvd Wbar (P1 * P2) := fun h => by
                have hyo : (y.a + y.b) % 2 ≠ 0 := fun h' => hnWby ((Wbar_dvd_iff y).mpr h')
                have hzo : (z.a + z.b) % 2 ≠ 0 := fun h' => hnWbz ((Wbar_dvd_iff z).mpr h')
                have hy1 : (y.a + y.b) % 2 = 1 := by omega
                have hz1 : (z.a + z.b) % 2 = 1 := by omega
                have hmul_ab : ∀ u v : Heegner7, ((u * v).a + (u * v).b) % 2 = (((u.a + u.b) % 2) * ((v.a + v.b) % 2)) % 2 := by
                  intro u v
                  have : (u * v).a + (u * v).b = (u.a + u.b) * (v.a + v.b) - 2 * u.b * v.b := by simp only [a_mul, b_mul]; grind
                  have h2ev : (2 * u.b * v.b) % 2 = 0 := by rw [Int.mul_assoc]; omega
                  rw [this, Int.sub_emod, h2ev, Int.sub_zero, Int.emod_emod, Int.mul_emod]
                have h1 : ((y * y).a + (y * y).b) % 2 = 1 := by rw [hmul_ab, hy1]; rfl
                have h2 : ((z * z).a + (z * z).b) % 2 = 1 := by rw [hmul_ab, hz1]; rfl
                have h3 : ((y * z).a + (y * z).b) % 2 = 1 := by rw [hmul_ab, hy1, hz1]; rfl
                have hy2 : y ^ 2 = y * y := by rw [pow_succ, pow_succ, pow_zero, one_mul]
                have hz2 : z ^ 2 = z * z := by rw [pow_succ, pow_succ, pow_zero, one_mul]
                cases irreducible_dvd_mul Wbar_irred h with
                | inl hP1 =>
                  have hP1' := (Wbar_dvd_iff _).mp hP1
                  dsimp only [P1] at hP1'; rw [hy2, hz2] at hP1'; simp only [a_add, b_add] at hP1'; omega
                | inr hP2 =>
                  have hP2' := (Wbar_dvd_iff _).mp hP2
                  dsimp only [P2] at hP2'; rw [hy2, hz2] at hP2'; simp only [a_add, b_add, a_sub, b_sub] at hP2'; omega
              have hs2_ne : s2 ≠ 0 := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hdp_ne; exact hdm_ne
              rcases extract_prime Wbar_irred hs2_ne with ⟨es2, rs2, hnWb_rs2, hrs2⟩
              have h2z_s : s1 + s2 = Wbar * (W * z) := by
                rw [← mul_assoc, mul_comm Wbar W, ← two_eq_W_Wbar]
                rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (apply ext <;> simp <;> omega)
              have hes2 : es2 = 1 := by
                have hWb_s2 : Dvd Wbar s2 := by
                  have : s2 = Wbar * (W * z) - s1 := by rw [← h2z_s]; apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub ⟨W * z, rfl⟩ (dvd_trans ⟨Wbar, by rw [pow_succ, pow_succ, pow_zero, one_mul]⟩ hWb2_s1)
                have hWb2_ns2 : ¬ Dvd (Wbar ^ 2) s2 := fun h2 => by
                  have hWb2_2z : Dvd (Wbar ^ 2) (Wbar * (W * z)) := by rw [← h2z_s]; exact dvd_add hWb2_s1 h2
                  rcases hWb2_2z with ⟨k, hk⟩
                  have hWb_wz : Dvd Wbar (W * z) := ⟨k, mul_left_cancel (irred_ne_zero Wbar_irred) (by rw [hk, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc])⟩
                  cases irreducible_dvd_mul Wbar_irred hWb_wz with | inl h => exact Wbar_not_dvd_W h | inr h => exact hnWbz h
                by_cases h0' : es2 = 0
                · subst h0'; rw [pow_zero, one_mul] at hrs2; rw [hrs2] at hWb_s2; exact absurd hWb_s2 hnWb_rs2
                · by_cases h2' : es2 ≥ 2
                  · exfalso; apply hWb2_ns2; rw [hrs2]
                    exact ⟨Wbar ^ (es2 - 2) * rs2, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le h2']⟩
                  · omega
              rcases extract_prime Wbar_irred hx with ⟨ex, x', hnWb_x', hx'⟩
              have hpow_eq : Wbar ^ (ewb + es2) * ((W ^ ew * r2) * (rs2 * (P1 * P2))) = Wbar ^ (6 * ex) * x' ^ 6 := by
                have hl : Wbar ^ (ewb + es2) * ((W ^ ew * r2) * (rs2 * (P1 * P2))) = (W ^ ew * (Wbar ^ ewb * r2)) * ((Wbar ^ es2 * rs2) * (P1 * P2)) := by
                  rw [npow_add]; apply ext <;> simp <;> grind
                have hr : Wbar ^ (6 * ex) * x' ^ 6 = (Wbar ^ ex * x') ^ 6 := by rw [mul_pow, ← npow_mul_gen, Nat.mul_comm ex 6]
                rw [hl, ← hr2, ← hr1, ← hrs2, hpr, hx', hr]
              have hnWb_lhs : ¬ Dvd Wbar ((W ^ ew * r2) * (rs2 * (P1 * P2))) := fun h => by
                cases irreducible_dvd_mul Wbar_irred h with
                | inl h1 => cases irreducible_dvd_mul Wbar_irred h1 with
                  | inl hw => exact Wbar_not_dvd_W (irreducible_dvd_pow Wbar_irred hw)
                  | inr hr2' => exact hnWb_r2 hr2'
                | inr h2 => cases irreducible_dvd_mul Wbar_irred h2 with | inl h3 => exact hnWb_rs2 h3 | inr h4 => exact hnWb_P h4
              have hnWb_rhs : ¬ Dvd Wbar (x' ^ 6) := fun h => hnWb_x' (irreducible_dvd_pow Wbar_irred h)
              have hsum_eq : ewb + es2 = 6 * ex := by
                by_cases hlt : ewb + es2 < 6 * ex
                · exfalso
                  have hd : Dvd (Wbar ^ (ewb + es2 + 1)) (Wbar ^ (ewb + es2) * ((W ^ ew * r2) * (rs2 * (P1 * P2)))) := by
                    rw [hpow_eq]; exact ⟨Wbar ^ (6 * ex - (ewb + es2 + 1)) * x' ^ 6, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                  rcases hd with ⟨m, hm⟩
                  exact hnWb_lhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero Wbar_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
                · by_cases hgt : ewb + es2 > 6 * ex
                  · exfalso
                    have hd : Dvd (Wbar ^ (6 * ex + 1)) (Wbar ^ (6 * ex) * x' ^ 6) := by
                      rw [← hpow_eq]; exact ⟨Wbar ^ (ewb + es2 - (6 * ex + 1)) * ((W ^ ew * r2) * (rs2 * (P1 * P2))), by rw [← mul_assoc (Wbar ^ (6 * ex + 1)), ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                    rcases hd with ⟨m, hm⟩
                    exact hnWb_rhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero Wbar_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
                  · omega
              omega
        -- Exact `e3 % 6 ∈ {0, 5}`:
        have he3_mod : e3 % 6 = 0 ∨ e3 % 6 = 5 := by
          by_cases h0 : e3 = 0
          · left; rw [h0]
          · right
            have h3_s1 : Dvd threeH7 s1 := by
              rw [hs1_eq]; cases e3 with | zero => omega | succ e3' =>
                rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl threeH7) _) _) _
            have h3_nyz : ¬ Dvd threeH7 y ∧ ¬ Dvd threeH7 z := by
              have hboth : Dvd threeH7 y → Dvd threeH7 z → False := fun h1 h2 => by
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one three_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))
              constructor
              · intro h1; apply hboth h1
                rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · have : z = (z - y) + y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add h3_s1 h1
                · have : z = (z + y) - y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub h3_s1 h1
              · intro h2; apply hboth _ h2
                rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · have : y = z - (z - y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub h2 h3_s1
                · have : y = (z + y) - z := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub h3_s1 h2
            have h3_n2 : ¬ Dvd threeH7 (⟨2, 0⟩ : Heegner7) := fun ⟨k, hk⟩ => by
              have : 4 = 9 * norm k := by have := norm_mul_h7 threeH7 k; rw [← hk] at this; exact this
              omega
            have h3_ns2 : ¬ Dvd threeH7 s2 := fun h2 => by
              have h2z : Dvd threeH7 (⟨2, 0⟩ * z) := by
                rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have : (⟨2, 0⟩ : Heegner7) * z = (z - y) + (z + y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add h3_s1 h2
                · have : (⟨2, 0⟩ : Heegner7) * z = (z + y) + (z - y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add h3_s1 h2
              cases irreducible_dvd_mul three_irred h2z with | inl h => exact h3_n2 h | inr h => exact h3_nyz.2 h
            have ⟨qP, hqP, h3nqP⟩ : ∃ qP : Heegner7, P1 * P2 = threeH7 * qP ∧ ¬ Dvd threeH7 qP := by
              rcases h3_s1 with ⟨k, hk⟩
              rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · have hP1 : P1 = threeH7 * (threeH7 * k ^ 2 + y * z) := by
                  show z ^ 2 + y * z + y ^ 2 = _
                  have : z ^ 2 + y * z + y ^ 2 = (z - y) ^ 2 + threeH7 * (y * z) := by apply ext <;> simp [threeH7, pow_succ, pow_zero] <;> grind
                  rw [this, hk]; apply ext <;> simp [threeH7, pow_succ, pow_zero] <;> grind
                have h3n1 : ¬ Dvd threeH7 (threeH7 * k ^ 2 + y * z) := fun h => by
                  have hyz' : Dvd threeH7 (y * z) := by
                    have : y * z = (threeH7 * k ^ 2 + y * z) - threeH7 * k ^ 2 := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub h ⟨k ^ 2, rfl⟩
                  cases irreducible_dvd_mul three_irred hyz' with | inl h1 => exact h3_nyz.1 h1 | inr h2 => exact h3_nyz.2 h2
                have h3n2 : ¬ Dvd threeH7 P2 := fun h => by
                  have hyz' : Dvd threeH7 (y * z) := by
                    have : y * z = P2 - (z - y) ^ 2 := by show _ = (z ^ 2 - y * z + y ^ 2) - _; apply ext <;> simp [pow_succ, pow_zero] <;> grind
                    rw [this]; exact dvd_sub h (by rw [hk, pow_succ]; exact dvd_mul_of_dvd_right ⟨k, rfl⟩ _)
                  cases irreducible_dvd_mul three_irred hyz' with | inl h1 => exact h3_nyz.1 h1 | inr h2 => exact h3_nyz.2 h2
                exact ⟨(threeH7 * k ^ 2 + y * z) * P2, by rw [hP1, mul_assoc], fun h => by
                  cases irreducible_dvd_mul three_irred h with | inl h1 => exact h3n1 h1 | inr h2 => exact h3n2 h2⟩
              · have hP2 : P2 = threeH7 * (threeH7 * k ^ 2 - y * z) := by
                  show z ^ 2 - y * z + y ^ 2 = _
                  have : z ^ 2 - y * z + y ^ 2 = (z + y) ^ 2 - threeH7 * (y * z) := by apply ext <;> simp [threeH7, pow_succ, pow_zero] <;> grind
                  rw [this, hk]; apply ext <;> simp [threeH7, pow_succ, pow_zero] <;> grind
                have h3n2 : ¬ Dvd threeH7 (threeH7 * k ^ 2 - y * z) := fun h => by
                  have hyz' : Dvd threeH7 (y * z) := by
                    have : y * z = threeH7 * k ^ 2 - (threeH7 * k ^ 2 - y * z) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub ⟨k ^ 2, rfl⟩ h
                  cases irreducible_dvd_mul three_irred hyz' with | inl h1 => exact h3_nyz.1 h1 | inr h2 => exact h3_nyz.2 h2
                have h3n1 : ¬ Dvd threeH7 P1 := fun h => by
                  have hyz' : Dvd threeH7 (y * z) := by
                    have : y * z = (z + y) ^ 2 - P1 := by show _ = _ - (z ^ 2 + y * z + y ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
                    rw [this]; exact dvd_sub (by rw [hk, pow_succ]; exact dvd_mul_of_dvd_right ⟨k, rfl⟩ _) h
                  cases irreducible_dvd_mul three_irred hyz' with | inl h1 => exact h3_nyz.1 h1 | inr h2 => exact h3_nyz.2 h2
                exact ⟨P1 * (threeH7 * k ^ 2 - y * z), by rw [hP2, ← mul_assoc, mul_comm P1 threeH7, mul_assoc], fun h => by
                  cases irreducible_dvd_mul three_irred h with | inl h1 => exact h3n1 h1 | inr h2 => exact h3n2 h2⟩
            rcases extract_prime three_irred hx with ⟨ex, x', hn3_x', hx'⟩
            have hpow_eq : threeH7 ^ (e3 + 1) * ((W ^ ew * Wbar ^ ewb * r3) * (s2 * qP)) = threeH7 ^ (6 * ex) * x' ^ 6 := by
              have hl : threeH7 ^ (e3 + 1) * ((W ^ ew * Wbar ^ ewb * r3) * (s2 * qP)) =
                        ((W ^ ew * Wbar ^ ewb * threeH7 ^ e3) * r3) * (s2 * (threeH7 * qP)) := by
                rw [pow_succ]; apply ext <;> simp <;> grind
              have hr : threeH7 ^ (6 * ex) * x' ^ 6 = (threeH7 ^ ex * x') ^ 6 := by rw [mul_pow, ← npow_mul_gen, Nat.mul_comm ex 6]
              rw [hl, ← hs1_eq, ← hqP, hpr, hx', hr]
            have h3nW : ¬ Dvd threeH7 W := fun ⟨k, hk⟩ => by have := norm_mul_h7 threeH7 k; rw [← hk] at this; change 2 = 9 * norm k at this; omega
            have h3nWb : ¬ Dvd threeH7 Wbar := fun ⟨k, hk⟩ => by have := norm_mul_h7 threeH7 k; rw [← hk] at this; change 2 = 9 * norm k at this; omega
            have hn3_lhs : ¬ Dvd threeH7 ((W ^ ew * Wbar ^ ewb * r3) * (s2 * qP)) := fun h => by
              cases irreducible_dvd_mul three_irred h with
              | inl h1 => cases irreducible_dvd_mul three_irred h1 with
                | inl h2 => cases irreducible_dvd_mul three_irred h2 with
                  | inl h3 => exact h3nW (irreducible_dvd_pow three_irred h3)
                  | inr h4 => exact h3nWb (irreducible_dvd_pow three_irred h4)
                | inr h5 => exact hn3_r3 h5
              | inr h6 => cases irreducible_dvd_mul three_irred h6 with | inl h7 => exact h3_ns2 h7 | inr h8 => exact h3nqP h8
            have hn3_rhs : ¬ Dvd threeH7 (x' ^ 6) := fun h => hn3_x' (irreducible_dvd_pow three_irred h)
            have hsum_eq : e3 + 1 = 6 * ex := by
              by_cases hlt : e3 + 1 < 6 * ex
              · exfalso
                have hd : Dvd (threeH7 ^ (e3 + 2)) (threeH7 ^ (e3 + 1) * ((W ^ ew * Wbar ^ ewb * r3) * (s2 * qP))) := by
                  rw [hpow_eq]; exact ⟨threeH7 ^ (6 * ex - (e3 + 2)) * x' ^ 6, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                rcases hd with ⟨m, hm⟩
                exact hn3_lhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero three_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
              · by_cases hgt : e3 + 1 > 6 * ex
                · exfalso
                  have hd : Dvd (threeH7 ^ (6 * ex + 1)) (threeH7 ^ (6 * ex) * x' ^ 6) := by
                    rw [← hpow_eq]; exact ⟨threeH7 ^ (e3 + 1 - (6 * ex + 1)) * ((W ^ ew * Wbar ^ ewb * r3) * (s2 * qP)), by rw [← mul_assoc (threeH7 ^ (6 * ex + 1)), ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                  rcases hd with ⟨m, hm⟩
                  exact hn3_rhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero three_irred) _) (by rw [hm, pow_succ, mul_assoc])⟩
                · omega
            omega
        let t := W ^ (ew / 6) * Wbar ^ (ewb / 6) * threeH7 ^ (e3 / 6) * t0
        have ht_ne : t ≠ 0 := mul_ne_zero' (mul_ne_zero' (mul_ne_zero'
          (pow_ne_zero (irred_ne_zero W_irred) _) (pow_ne_zero (irred_ne_zero Wbar_irred) _))
          (pow_ne_zero (irred_ne_zero three_irred) _))
          (fun h0 => hs1_ne (by rw [hs1_eq, ht0, h0, pow_succ, mul_zero, mul_zero, mul_zero]))
        refine ⟨ew % 6, ewb % 6, e3 % 6, u0, t, unit_cases hu0_1, ht_ne, ?_, hew_dm, hew_dp, hewb_mod, he3_mod⟩
        have h1 : W ^ ew = W ^ (ew % 6) * (W ^ (ew / 6)) ^ 6 := by rw [← npow_mul_gen, Nat.mul_comm (ew / 6) 6, ← npow_add, Nat.add_comm, Nat.div_add_mod]
        have h2 : Wbar ^ ewb = Wbar ^ (ewb % 6) * (Wbar ^ (ewb / 6)) ^ 6 := by rw [← npow_mul_gen, Nat.mul_comm (ewb / 6) 6, ← npow_add, Nat.add_comm, Nat.div_add_mod]
        have h3 : threeH7 ^ e3 = threeH7 ^ (e3 % 6) * (threeH7 ^ (e3 / 6)) ^ 6 := by rw [← npow_mul_gen, Nat.mul_comm (e3 / 6) 6, ← npow_add, Nat.add_comm, Nat.div_add_mod]
        rw [hs1_eq, ht0, h1, h2, h3]; dsimp only [t]; rw [mul_pow, mul_pow, mul_pow]
        rw [mul_swap_mid_h7 (W ^ (ew % 6)), mul_swap_mid_h7 (W ^ (ew % 6) * Wbar ^ (ewb % 6)),
            mul_swap_mid_h7 (W ^ (ew % 6) * Wbar ^ (ewb % 6) * threeH7 ^ (e3 % 6))]
        congr 1
        rw [mul_comm _ u0, ← mul_assoc u0 (W ^ (ew % 6) * Wbar ^ (ewb % 6)), ← mul_assoc u0 (W ^ (ew % 6))]
      rcases split_6 (z - y) (z + y) hdm_ne hfac (Or.inl ⟨rfl, rfl⟩) with ⟨e1, e2, e3, u1, a, hu1, ha_ne, ha_eq, he1_eq, _, he2_cases, he3_cases⟩
      rcases split_6 (z + y) (z - y) hdp_ne hfac2 (Or.inr ⟨rfl, rfl⟩) with ⟨f1, f2, f3, u2, b, hu2, hb_ne, hb_eq, _, hf1_eq, hf2_cases, hf3_cases⟩
      have he1 : e1 = 1 := he1_eq rfl
      have hf1 : f1 = 5 := hf1_eq rfl
      subst he1; subst hf1
      rcases exists_sign_pos ha_ne with ⟨sa, hsa, hpos_a⟩
      rcases exists_sign_pos hb_ne with ⟨sb, hsb, hpos_b⟩
      have hsa6 : sa ^ 6 = 1 := by rcases hsa with rfl | rfl <;> rfl
      have hsb6 : sb ^ 6 = 1 := by rcases hsb with rfl | rfl <;> rfl
      let a' := sa * a; let b' := sb * b
      have ha6' : a' ^ 6 = a ^ 6 := by rw [mul_pow, hsa6, one_mul]
      have hb6' : b' ^ 6 = b ^ 6 := by rw [mul_pow, hsb6, one_mul]
      have ha'_le : norm a' ≤ 10 := Classical.byContradiction fun hgt => by
        have h11_6 : 11 ^ 6 ≤ norm a' ^ 6 := Nat.pow_le_pow_left (by omega : 11 ≤ norm a') 6
        have hu1_n : norm u1 = 1 := by rcases hu1 with rfl | rfl <;> rfl
        have hnm : norm (z - y) = 2 * 2 ^ e2 * 9 ^ e3 * norm a' ^ 6 := by
          rw [ha_eq, ← ha6', norm_mul_h7, norm_mul_h7, norm_mul_h7, norm_mul_h7, hu1_n, Nat.one_mul, norm_pow_h7, norm_pow_h7, norm_pow_h7, norm_pow_h7]; rfl
        have hge2 : 2 ≤ 2 * 2 ^ e2 * 9 ^ e3 := by
          have h1 : 1 ≤ 2 ^ e2 := Nat.one_le_pow _ _ (by omega)
          have h2 : 1 ≤ 9 ^ e3 := Nat.one_le_pow _ _ (by omega)
          have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2; omega
        have := Nat.mul_le_mul hge2 h11_6; omega
      have hb'_le : norm b' ≤ 10 := Classical.byContradiction fun hgt => by
        have h11_6 : 11 ^ 6 ≤ norm b' ^ 6 := Nat.pow_le_pow_left (by omega : 11 ≤ norm b') 6
        have hu2_n : norm u2 = 1 := by rcases hu2 with rfl | rfl <;> rfl
        have hnm : norm (z + y) = 32 * 2 ^ f2 * 9 ^ f3 * norm b' ^ 6 := by
          rw [hb_eq, ← hb6', norm_mul_h7, norm_mul_h7, norm_mul_h7, norm_mul_h7, hu2_n, Nat.one_mul, norm_pow_h7, norm_pow_h7, norm_pow_h7, norm_pow_h7]; rfl
        have hge32 : 32 ≤ 32 * 2 ^ f2 * 9 ^ f3 := by
          have h1 : 1 ≤ 2 ^ f2 := Nat.one_le_pow _ _ (by omega)
          have h2 : 1 ≤ 9 ^ f3 := Nat.one_le_pow _ _ (by omega)
          have := Nat.mul_le_mul (Nat.mul_le_mul_left 32 h1) h2; omega
        have := Nat.mul_le_mul hge32 h11_6; omega
      let y' := u1 * y; let z' := u1 * z
      have hu1_6 : u1 ^ 6 = 1 := by rcases hu1 with rfl | rfl <;> rfl
      have hu1_ne : u1 ≠ 0 := by rcases hu1 with rfl | rfl <;> decide
      have hy' : y' ≠ 0 := mul_ne_zero' hu1_ne hy
      have hz' : z' ≠ 0 := mul_ne_zero' hu1_ne hz
      have hdm' : z' - y' = (W * Wbar ^ e2) * threeH7 ^ e3 * a' ^ 6 := by
        have : z' - y' = u1 * (z - y) := by simp only [y', z', sub_eq_add_neg, left_distrib, mul_neg]
        rw [this, ha_eq, ← ha6']
        rcases hu1 with rfl | rfl <;> (apply ext <;> simp [pow_succ, pow_zero] <;> grind)
      let u12 := u1 * u2
      have hu12 : u12 = 1 ∨ u12 = -1 := by rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> decide
      have hdp' : z' + y' = u12 * ((W ^ 5 * Wbar ^ f2) * threeH7 ^ f3 * b' ^ 6) := by
        have : z' + y' = u1 * (z + y) := (left_distrib u1 z y).symm
        rw [this, hb_eq, ← hb6']; dsimp only [u12]; apply ext <;> simp <;> grind
      have hu_mem : z' - y' ∈ h7SixU := by
        unfold h7SixU
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨W * Wbar ^ e2, ?_, List.mem_flatMap.mpr ⟨threeH7 ^ e3, ?_, List.mem_map.mpr ⟨a', mem_h7Disk10Pos hpos_a ha'_le, hdm'.symm⟩⟩⟩
          · rcases he2_cases with rfl | rfl | rfl <;> decide
          · rcases he3_cases with rfl | rfl <;> decide
        · have : norm (z' - y') = norm (z - y) := by
            have : z' - y' = u1 * (z - y) := by simp only [y', z', sub_eq_add_neg, left_distrib, mul_neg]
            rw [this, norm_mul_h7, show norm u1 = 1 from by rcases hu1 with rfl | rfl <;> rfl, Nat.one_mul]
          rw [this]; exact decide_eq_true hdm_bd
      have hv_mem : z' + y' ∈ h7SixV := by
        unfold h7SixV
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨W ^ 5 * Wbar ^ f2, ?_, List.mem_flatMap.mpr ⟨threeH7 ^ f3, ?_, List.mem_flatMap.mpr ⟨b', mem_h7Disk10Pos hpos_b hb'_le, ?_⟩⟩⟩
          · rcases hf2_cases with rfl | rfl | rfl <;> decide
          · rcases hf3_cases with rfl | rfl <;> decide
          · rw [hdp']; simp only [List.mem_cons, List.not_mem_nil, or_false]
            rcases hu12 with h1 | h1 <;> rw [h1]
            · left; rw [one_mul]
            · right; apply ext <;> simp <;> omega
        · have : norm (z' + y') = norm (z + y) := by
            have : z' + y' = u1 * (z + y) := (left_distrib u1 z y).symm
            rw [this, norm_mul_h7, show norm u1 = 1 from by rcases hu1 with rfl | rfl <;> rfl, Nat.one_mul]
          rw [this]; exact decide_eq_true hdp_bd
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp h7_n6_check (z' - y') hu_mem) (z' + y') hv_mem
      unfold checkH7SixPair at hchk; dsimp only at hchk
      have ha1 : (z' - y').a + (z' + y').a = 2 * z'.a := by simp only [a_sub, a_add]; omega
      have hb1 : (z' - y').b + (z' + y').b = 2 * z'.b := by simp only [b_sub, b_add]; omega
      have ha2 : (z' + y').a - (z' - y').a = 2 * y'.a := by simp only [a_sub, a_add]; omega
      have hb2 : (z' + y').b - (z' - y').b = 2 * y'.b := by simp only [b_sub, b_add]; omega
      rw [ha1, hb1, ha2, hb2] at hchk
      have hm1 : (2 * z'.a) % 2 = 0 := by omega
      have hm2 : (2 * z'.b) % 2 = 0 := by omega
      have hdz : (⟨(2 * z'.a) / 2, (2 * z'.b) / 2⟩ : Heegner7) = z' := by apply ext <;> simp <;> omega
      have hdy : (⟨(2 * y'.a) / 2, (2 * y'.b) / 2⟩ : Heegner7) = y' := by apply ext <;> simp <;> omega
      simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdz, hdy,
                 beq_false_of_ne hy', beq_false_of_ne hz', Bool.or_self, Bool.false_eq_true] at hchk
      have hnp := not_pow_of_checkNotPowK hchk (norm x)
      have heq_norm : norm x ^ 6 = norm (z' ^ 6 - y' ^ 6) := by
        have hzy' : z' ^ 6 - y' ^ 6 = z ^ 6 - y ^ 6 := by simp only [y', z', mul_pow, hu1_6, one_mul]
        rw [hzy', ← heq', norm_pow_h7]
      exact hnp heq_norm
    have heq' : x ^ 6 = z ^ 6 - y ^ 6 := by rw [← heq]; apply ext <;> simp only [a_add, b_add, a_sub, b_sub] <;> omega
    by_cases hW2p : Dvd (W ^ 2) (z + y)
    · exact kill_ordered_yz hy hz hyz hby hbz hnWy hnWz heq' hW2p
    · have hW2m : Dvd (W ^ 2) (z - y) := by
        have hW6_prod : Dvd (W ^ 6) ((z - y) * (z + y)) := by
          have h1 : Dvd (W ^ 6) (((z - y) * (z + y)) * ((z ^ 2 + y * z + y ^ 2) * (z ^ 2 - y * z + y ^ 2))) := by
            rw [mul_assoc, diff_pow6_factor_h7, ← heq']
            rcases hWx with ⟨k, hk⟩; exact ⟨k ^ 6, by rw [hk, mul_pow]⟩
          have hnW_P : ¬ Dvd W ((z ^ 2 + y * z + y ^ 2) * (z ^ 2 - y * z + y ^ 2)) := fun h => by
            have hyo : y.a % 2 ≠ 0 := fun h' => hnWy ((W_dvd_iff y).mpr h')
            have hzo : z.a % 2 ≠ 0 := fun h' => hnWz ((W_dvd_iff z).mpr h')
            have hy1 : y.a % 2 = 1 := by omega
            have hz1 : z.a % 2 = 1 := by omega
            have h1' : (y.a * y.a) % 2 = 1 := by rw [Int.mul_emod, hy1]; rfl
            have h2' : (z.a * z.a) % 2 = 1 := by rw [Int.mul_emod, hz1]; rfl
            have h3' : (y.a * z.a) % 2 = 1 := by rw [Int.mul_emod, hy1, hz1]; rfl
            have hz2 : z ^ 2 = z * z := by rw [pow_succ, pow_succ, pow_zero, one_mul]
            have hy2 : y ^ 2 = y * y := by rw [pow_succ, pow_succ, pow_zero, one_mul]
            have hev : ∀ a b : Int, (2 * a * b) % 2 = 0 := fun a b => by rw [Int.mul_assoc]; omega
            have e1 := hev z.b z.b; have e2 := hev y.b z.b; have e3 := hev y.b y.b
            cases irreducible_dvd_mul W_irred h with
            | inl hP1 =>
              have hP1' := (W_dvd_iff _).mp hP1
              rw [hz2, hy2] at hP1'; simp only [a_add, a_mul] at hP1'; omega
            | inr hP2 =>
              have hP2' := (W_dvd_iff _).mp hP2
              rw [hz2, hy2] at hP2'; simp only [a_add, a_sub, a_mul] at hP2'; omega
          exact pow_dvd_of_pow_dvd_mul W_irred hnW_P 6 h1
        have hW_p : Dvd W (z + y) := (W_dvd_iff _).mpr (by
          have hyo : y.a % 2 ≠ 0 := fun h' => hnWy ((W_dvd_iff y).mpr h')
          have hzo : z.a % 2 ≠ 0 := fun h' => hnWz ((W_dvd_iff z).mpr h')
          simp only [a_add]; omega)
        rcases hW_p with ⟨kp, hkp⟩
        have hnW_kp : ¬ Dvd W kp := fun ⟨k2, hk2⟩ => hW2p ⟨k2, by rw [hkp, hk2, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc]⟩
        have hW5 : Dvd (W ^ 5) ((z - y) * kp) := by
          rcases hW6_prod with ⟨t, ht⟩; refine ⟨t, ?_⟩
          have hmul : W * ((z - y) * kp) = W * (W ^ 5 * t) := by
            have h1 : W * ((z - y) * kp) = (z - y) * (W * kp) := by rw [← mul_assoc, mul_comm W, mul_assoc]
            have h2 : W * (W ^ 5 * t) = W ^ 6 * t := by
              rw [← mul_assoc, show W * W ^ 5 = W ^ 6 from by rw [mul_comm, ← pow_succ]]
            rw [h1, ← hkp, ht, h2]
          exact mul_left_cancel (irred_ne_zero W_irred) hmul
        exact dvd_trans ⟨W ^ 3, by rw [← npow_add]⟩ (pow_dvd_of_pow_dvd_mul W_irred hnW_kp 5 hW5)
      have hny : -y ≠ 0 := fun h => hy (by rw [← neg_neg y, h, neg_zero'])
      exact kill_ordered_yz hny hz (isCoprime_neg_left hyz) (by rw [norm_neg_h7]; exact hby) hbz
        (fun h => hnWy (dvd_neg_iff.mp h)) hnWz (by rw [neg_pow_even y 3]; exact heq')
        (by rw [← sub_eq_add_neg]; exact hW2m)
  rcases hWx_or_y with hWx | hWy
  · exact kill_W_x hx hy hz hxy hyz hzx hbx hby hbz heq hWx
  · exact kill_W_x hy hx hz (isCoprime_symm hxy) (isCoprime_symm hzx) (isCoprime_symm hyz)
      hby hbx hbz (by rw [add_comm]; exact heq) hWy

end Heegner7

end GaussianFLT
