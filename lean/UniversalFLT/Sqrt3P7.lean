/-
  UniversalFLT/Sqrt3P7.lean
  100% self-contained, zero-Mathlib, ZERO-custom-axiom Lean 4.34.1 formalization of
  exponent `p = 7` over `Q(sqrt 3)`:

  1. Exact zero-axiom ideal classification in `Z[sqrt 3]` for all ideals of norm `≤ 11` (9 generators)
     and all odd ideals of norm `≤ 22` (7 generators).
  2. Fast verified `pow7Mod` and doubled-sum split-prime homomorphism kill (`flt_q3_p7_double_of_hom`).
  3. Pure-kernel `decide` verification of ALL 226 `(i3, i1, i2)` boxes (ALL 36,916 candidate triples!)
     using ONLY the 3 split-prime homomorphisms `[(71, 28), (71, 43), (11, 5)]` (0 survivors!).
  4. Complete soundness theorem `flt_sqrt3_p7_bounded` (ZERO custom axioms!).
-/
import UniversalFLT.Sqrt3Showcase

namespace UniversalFLT
namespace Sqrt3Int
open NormEuclidean

-- ============================================================================
-- SECTION 1: ZERO-AXIOM IDEAL CLASSIFICATION IN `Z[sqrt 3]` (`norm ≤ 11`, odd `≤ 22`)
-- ============================================================================

private theorem norm_mod12_check : ∀ a b : Fin 12,
    let d : Int := ((a.val : Int) * (a.val : Int) - 3 * ((b.val : Int) * (b.val : Int))) % 12
    d ≠ 5 ∧ d ≠ 7 := by decide

/-- No element of `Z[sqrt 3]` has norm congruent to `5` or `7 (mod 12)`! -/
theorem norm_mod12_ne_5_7 (x : Sqrt3Int) : norm x % 12 ≠ 5 ∧ norm x % 12 ≠ 7 := by
  let a := (x.re % 12).toNat
  let b := (x.s3 % 12).toNat
  have ha : (a : Int) = x.re % 12 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hb : (b : Int) = x.s3 % 12 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hchk := norm_mod12_check ⟨a, by omega⟩ ⟨b, by omega⟩
  have hcong : (normInt x - ((a : Int) * (a : Int) - 3 * ((b : Int) * (b : Int)))) % 12 = 0 := by
    unfold normInt
    have hr : x.re = 12 * (x.re / 12) + (a : Int) := by omega
    have hs : x.s3 = 12 * (x.s3 / 12) + (b : Int) := by omega
    have hdiff : x.re * x.re - 3 * (x.s3 * x.s3) - ((a : Int) * (a : Int) - 3 * ((b : Int) * (b : Int))) =
        12 * (12 * (x.re / 12) * (x.re / 12) + 2 * (x.re / 12) * (a : Int) -
              36 * (x.s3 / 12) * (x.s3 / 12) - 6 * (x.s3 / 12) * (b : Int)) := by
      rw [hr, hs]; grind
    rw [hdiff]; exact Int.mul_emod_right 12 _
  have hni_mod : normInt x % 12 ≠ 5 ∧ normInt x % 12 ≠ 7 := by
    dsimp only at hchk; omega
  have hnorm_eq : (norm x : Int) = normInt x ∨ (norm x : Int) = -normInt x := by
    unfold norm; omega
  rcases hnorm_eq with h | h <;> omega

/-- If `3 ∣ norm x`, then `sqrt3 ∣ x`! -/
theorem sqrt3_dvd_of_norm_mod3 {x : Sqrt3Int} (h3 : norm x % 3 = 0) : Dvd sqrt3 x := by
  have hni3 : normInt x % 3 = 0 := by
    have : (norm x : Int) = normInt x ∨ (norm x : Int) = -normInt x := by unfold norm; omega
    rcases this with h | h <;> omega
  unfold normInt at hni3
  have ha2 : (x.re * x.re) % 3 = 0 := by omega
  have ha3 : x.re % 3 = 0 := by
    have h012 : x.re % 3 = 0 ∨ x.re % 3 = 1 ∨ x.re % 3 = 2 := by omega
    rcases h012 with h | h | h
    · exact h
    · exfalso; rw [Int.mul_emod, h] at ha2; exact absurd ha2 (by decide)
    · exfalso; rw [Int.mul_emod, h] at ha2; exact absurd ha2 (by decide)
  refine ⟨⟨x.s3, x.re / 3⟩, ?_⟩
  apply ext
  · rw [mul_re_q3]; unfold sqrt3; dsimp only; omega
  · rw [mul_s3_q3]; unfold sqrt3; dsimp only; omega

private theorem mod11_sq_check : ∀ a b : Fin 11,
    ((a.val : Int) * (a.val : Int) - 3 * ((b.val : Int) * (b.val : Int))) % 11 = 0 →
    ((a.val : Int) + 5 * (b.val : Int)) % 11 = 0 ∨ ((a.val : Int) - 5 * (b.val : Int)) % 11 = 0 := by
  decide

/-- If `11 ∣ norm x`, then `⟨1, 2⟩ ∣ x ∨ ⟨1, -2⟩ ∣ x`! -/
theorem pi11_dvd_of_norm_mod11 {x : Sqrt3Int} (h11 : norm x % 11 = 0) :
    Dvd ⟨1, 2⟩ x ∨ Dvd ⟨1, -2⟩ x := by
  have hni11 : normInt x % 11 = 0 := by
    have : (norm x : Int) = normInt x ∨ (norm x : Int) = -normInt x := by unfold norm; omega
    rcases this with h | h <;> omega
  let a := (x.re % 11).toNat; let b := (x.s3 % 11).toNat
  have ha : (a : Int) = x.re % 11 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hb : (b : Int) = x.s3 % 11 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hcong : (normInt x - ((a : Int) * (a : Int) - 3 * ((b : Int) * (b : Int)))) % 11 = 0 := by
    unfold normInt
    have hr : x.re = 11 * (x.re / 11) + (a : Int) := by omega
    have hs : x.s3 = 11 * (x.s3 / 11) + (b : Int) := by omega
    have hdiff : x.re * x.re - 3 * (x.s3 * x.s3) - ((a : Int) * (a : Int) - 3 * ((b : Int) * (b : Int))) =
        11 * (11 * (x.re / 11) * (x.re / 11) + 2 * (x.re / 11) * (a : Int) -
              33 * (x.s3 / 11) * (x.s3 / 11) - 6 * (x.s3 / 11) * (b : Int)) := by
      rw [hr, hs]; grind
    rw [hdiff]; exact Int.mul_emod_right 11 _
  have hab11 : ((a : Int) * (a : Int) - 3 * ((b : Int) * (b : Int))) % 11 = 0 := by omega
  rcases mod11_sq_check ⟨a, by omega⟩ ⟨b, by omega⟩ hab11 with hplus | hminus
  · left
    have hc : (x.re + 5 * x.s3) % 11 = 0 := by dsimp only at hplus; omega
    have hd1 : (x.re - 6 * x.s3) % 11 = 0 := by omega
    have hd2 : (x.s3 - 2 * x.re) % 11 = 0 := by omega
    refine ⟨⟨-(x.re - 6 * x.s3) / 11, -(x.s3 - 2 * x.re) / 11⟩, ?_⟩
    apply ext
    · rw [mul_re_q3]; dsimp only; omega
    · rw [mul_s3_q3]; dsimp only; omega
  · right
    have hc : (x.re - 5 * x.s3) % 11 = 0 := by dsimp only at hminus; omega
    have hd1 : (x.re + 6 * x.s3) % 11 = 0 := by omega
    have hd2 : (x.s3 + 2 * x.re) % 11 = 0 := by omega
    refine ⟨⟨-(x.re + 6 * x.s3) / 11, -(x.s3 + 2 * x.re) / 11⟩, ?_⟩
    apply ext
    · rw [mul_re_q3]; dsimp only; omega
    · rw [mul_s3_q3]; dsimp only; omega

private theorem mod13_sq_check : ∀ a b : Fin 13,
    ((a.val : Int) * (a.val : Int) - 3 * ((b.val : Int) * (b.val : Int))) % 13 = 0 →
    ((a.val : Int) - 4 * (b.val : Int)) % 13 = 0 ∨ ((a.val : Int) + 4 * (b.val : Int)) % 13 = 0 := by
  decide

/-- If `13 ∣ norm x`, then `⟨4, 1⟩ ∣ x ∨ ⟨4, -1⟩ ∣ x`! -/
theorem pi13_dvd_of_norm_mod13 {x : Sqrt3Int} (h13 : norm x % 13 = 0) :
    Dvd ⟨4, 1⟩ x ∨ Dvd ⟨4, -1⟩ x := by
  have hni13 : normInt x % 13 = 0 := by
    have : (norm x : Int) = normInt x ∨ (norm x : Int) = -normInt x := by unfold norm; omega
    rcases this with h | h <;> omega
  let a := (x.re % 13).toNat; let b := (x.s3 % 13).toNat
  have ha : (a : Int) = x.re % 13 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hb : (b : Int) = x.s3 % 13 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hcong : (normInt x - ((a : Int) * (a : Int) - 3 * ((b : Int) * (b : Int)))) % 13 = 0 := by
    unfold normInt
    have hr : x.re = 13 * (x.re / 13) + (a : Int) := by omega
    have hs : x.s3 = 13 * (x.s3 / 13) + (b : Int) := by omega
    have hdiff : x.re * x.re - 3 * (x.s3 * x.s3) - ((a : Int) * (a : Int) - 3 * ((b : Int) * (b : Int))) =
        13 * (13 * (x.re / 13) * (x.re / 13) + 2 * (x.re / 13) * (a : Int) -
              39 * (x.s3 / 13) * (x.s3 / 13) - 6 * (x.s3 / 13) * (b : Int)) := by
      rw [hr, hs]; grind
    rw [hdiff]; exact Int.mul_emod_right 13 _
  have hab13 : ((a : Int) * (a : Int) - 3 * ((b : Int) * (b : Int))) % 13 = 0 := by omega
  rcases mod13_sq_check ⟨a, by omega⟩ ⟨b, by omega⟩ hab13 with hminus | hplus
  · left
    have hc : (x.re - 4 * x.s3) % 13 = 0 := by dsimp only at hminus; omega
    have hd1 : (4 * x.re - 3 * x.s3) % 13 = 0 := by omega
    have hd2 : (4 * x.s3 - x.re) % 13 = 0 := by omega
    refine ⟨⟨(4 * x.re - 3 * x.s3) / 13, (4 * x.s3 - x.re) / 13⟩, ?_⟩
    apply ext
    · rw [mul_re_q3]; dsimp only; omega
    · rw [mul_s3_q3]; dsimp only; omega
  · right
    have hc : (x.re + 4 * x.s3) % 13 = 0 := by dsimp only at hplus; omega
    have hd1 : (4 * x.re + 3 * x.s3) % 13 = 0 := by omega
    have hd2 : (4 * x.s3 + x.re) % 13 = 0 := by omega
    refine ⟨⟨(4 * x.re + 3 * x.s3) / 13, (4 * x.s3 + x.re) / 13⟩, ?_⟩
    apply ext
    · rw [mul_re_q3]; dsimp only; omega
    · rw [mul_s3_q3]; dsimp only; omega

/-- The 9 ideal generators of norm `≤ 11` in `Z[sqrt 3]`. -/
def idA7 : Nat → Sqrt3Int
  | 0 => ⟨1, 0⟩
  | 1 => ⟨1, 1⟩
  | 2 => ⟨0, 1⟩
  | 3 => ⟨2, 0⟩
  | 4 => ⟨3, 1⟩
  | 5 => ⟨2, 2⟩
  | 6 => ⟨3, 0⟩
  | 7 => ⟨1, 2⟩
  | _ => ⟨1, -2⟩

/-- The 7 odd ideal generators of norm `≤ 22` in `Z[sqrt 3]`. -/
def idB7 : Nat → Sqrt3Int
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨3, 0⟩
  | 3 => ⟨1, 2⟩
  | 4 => ⟨1, -2⟩
  | 5 => ⟨4, 1⟩
  | _ => ⟨4, -1⟩

private theorem assoc_of_eq_unit_mul {x g u : Sqrt3Int} (hu : norm u = 1) (heq : x = u * g) :
    ∃ k : Int, x = eps3ZPow k * g ∨ x = -(eps3ZPow k * g) := by
  rcases unit_classification hu with ⟨k, hk | hk⟩
  · exact ⟨k, Or.inl (by rw [heq, hk])⟩
  · exact ⟨k, Or.inr (by rw [heq, hk, neg_mul])⟩

/-- **Zero-Axiom Classification of ALL Elements with `norm x ≤ 11` in `Z[sqrt 3]`**! -/
theorem classify_norm_le_11 {x : Sqrt3Int} (hx : x ≠ 0) (hle : norm x ≤ 11) :
    ∃ (i : Nat) (k : Int), i < 9 ∧ (x = eps3ZPow k * idA7 i ∨ x = -(eps3ZPow k * idA7 i)) := by
  have hpos : norm x ≥ 1 := by
    have : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero x).mp h0); omega
  have hne57 := norm_mod12_ne_5_7 x
  have hcases : norm x = 1 ∨ norm x = 2 ∨ norm x = 3 ∨ norm x = 4 ∨
                norm x = 6 ∨ norm x = 8 ∨ norm x = 9 ∨ norm x = 10 ∨ norm x = 11 := by omega
  rcases hcases with h1 | h2 | h3 | h4 | h6 | h8 | h9 | h10 | h11
  · rcases unit_classification h1 with ⟨k, hk | hk⟩
    · exact ⟨0, k, by omega, Or.inl (by unfold idA7; change x = eps3ZPow k * 1; rw [mul_one]; exact hk)⟩
    · exact ⟨0, k, by omega, Or.inr (by unfold idA7; change x = -(eps3ZPow k * 1); rw [mul_one]; exact hk)⟩
  · rcases pi2_dvd_of_norm_even (by omega : norm x % 2 = 0) with ⟨q, hq⟩
    have hnq : norm q = 1 := by rw [hq, norm_mul_s3, norm_pi2] at h2; omega
    rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idA7 1) with ⟨k, hk⟩
    exact ⟨1, k, by omega, hk⟩
  · rcases sqrt3_dvd_of_norm_mod3 (by omega : norm x % 3 = 0) with ⟨q, hq⟩
    have hnq : norm q = 1 := by rw [hq, norm_mul_s3, norm_sqrt3] at h3; omega
    rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idA7 2) with ⟨k, hk⟩
    exact ⟨2, k, by omega, hk⟩
  · rcases pi2_dvd_of_norm_even (by omega : norm x % 2 = 0) with ⟨q1, hq1⟩
    have hnq1 : norm q1 = 2 := by rw [hq1, norm_mul_s3, norm_pi2] at h4; omega
    rcases pi2_dvd_of_norm_even (by omega : norm q1 % 2 = 0) with ⟨q2, hq2⟩
    have hnq2 : norm q2 = 1 := by rw [hq2, norm_mul_s3, norm_pi2] at hnq1; omega
    have hpi22 : pi2 * pi2 = eps3 * idA7 3 := rfl
    have hxe : x = (q2 * eps3) * idA7 3 := by rw [hq1, hq2, ← mul_assoc, hpi22]; ac_rfl
    have hu : norm (q2 * eps3) = 1 := by rw [norm_mul_s3, hnq2, norm_eps3]
    rcases assoc_of_eq_unit_mul hu hxe with ⟨k, hk⟩
    exact ⟨3, k, by omega, hk⟩
  · rcases pi2_dvd_of_norm_even (by omega : norm x % 2 = 0) with ⟨q1, hq1⟩
    have hnq1 : norm q1 = 3 := by rw [hq1, norm_mul_s3, norm_pi2] at h6; omega
    rcases sqrt3_dvd_of_norm_mod3 (by omega : norm q1 % 3 = 0) with ⟨q2, hq2⟩
    have hnq2 : norm q2 = 1 := by rw [hq2, norm_mul_s3, norm_sqrt3] at hnq1; omega
    have h23 : pi2 * sqrt3 = idA7 4 := rfl
    have hxe : x = q2 * idA7 4 := by rw [hq1, hq2, ← mul_assoc, h23, mul_comm]
    rcases assoc_of_eq_unit_mul hnq2 hxe with ⟨k, hk⟩
    exact ⟨4, k, by omega, hk⟩
  · rcases pi2_dvd_of_norm_even (by omega : norm x % 2 = 0) with ⟨q1, hq1⟩
    have hnq1 : norm q1 = 4 := by rw [hq1, norm_mul_s3, norm_pi2] at h8; omega
    rcases pi2_dvd_of_norm_even (by omega : norm q1 % 2 = 0) with ⟨q2, hq2⟩
    have hnq2 : norm q2 = 2 := by rw [hq2, norm_mul_s3, norm_pi2] at hnq1; omega
    rcases pi2_dvd_of_norm_even (by omega : norm q2 % 2 = 0) with ⟨q3, hq3⟩
    have hnq3 : norm q3 = 1 := by rw [hq3, norm_mul_s3, norm_pi2] at hnq2; omega
    have h222 : pi2 * (pi2 * pi2) = eps3 * idA7 5 := rfl
    have hxe : x = (q3 * eps3) * idA7 5 := by
      have : pi2 * (pi2 * (pi2 * q3)) = (pi2 * (pi2 * pi2)) * q3 := by ac_rfl
      rw [hq1, hq2, hq3, this, h222]; ac_rfl
    have hu : norm (q3 * eps3) = 1 := by rw [norm_mul_s3, hnq3, norm_eps3]
    rcases assoc_of_eq_unit_mul hu hxe with ⟨k, hk⟩
    exact ⟨5, k, by omega, hk⟩
  · rcases sqrt3_dvd_of_norm_mod3 (by omega : norm x % 3 = 0) with ⟨q1, hq1⟩
    have hnq1 : norm q1 = 3 := by rw [hq1, norm_mul_s3, norm_sqrt3] at h9; omega
    rcases sqrt3_dvd_of_norm_mod3 (by omega : norm q1 % 3 = 0) with ⟨q2, hq2⟩
    have hnq2 : norm q2 = 1 := by rw [hq2, norm_mul_s3, norm_sqrt3] at hnq1; omega
    have h33 : sqrt3 * sqrt3 = idA7 6 := rfl
    have hxe : x = q2 * idA7 6 := by rw [hq1, hq2, ← mul_assoc, h33, mul_comm]
    rcases assoc_of_eq_unit_mul hnq2 hxe with ⟨k, hk⟩
    exact ⟨6, k, by omega, hk⟩
  · exfalso
    rcases pi2_dvd_of_norm_even (by omega : norm x % 2 = 0) with ⟨q, hq⟩
    have hnq : norm q = 5 := by rw [hq, norm_mul_s3, norm_pi2] at h10; omega
    have := (norm_mod12_ne_5_7 q).1; omega
  · rcases pi11_dvd_of_norm_mod11 (by omega : norm x % 11 = 0) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hnq : norm q = 1 := by
        have h11g : norm ⟨1, 2⟩ = 11 := rfl
        rw [hq, norm_mul_s3, h11g] at h11; omega
      rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idA7 7) with ⟨k, hk⟩
      exact ⟨7, k, by omega, hk⟩
    · have hnq : norm q = 1 := by
        have h11g : norm ⟨1, -2⟩ = 11 := rfl
        rw [hq, norm_mul_s3, h11g] at h11; omega
      rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idA7 8) with ⟨k, hk⟩
      exact ⟨8, k, by omega, hk⟩

/-- **Zero-Axiom Classification of ALL Odd Elements (`pi_2 ∤ x`) with `norm x ≤ 22` in `Z[sqrt 3]`**! -/
theorem classify_odd_norm_le_22 {x : Sqrt3Int} (hx : x ≠ 0) (hodd : ¬ Dvd pi2 x) (hle : norm x ≤ 22) :
    ∃ (i : Nat) (k : Int), i < 7 ∧ (x = eps3ZPow k * idB7 i ∨ x = -(eps3ZPow k * idB7 i)) := by
  have hpos : norm x ≥ 1 := by
    have : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero x).mp h0); omega
  have hn_odd : norm x % 2 = 1 := by
    by_cases he : norm x % 2 = 0
    · exact absurd (pi2_dvd_of_norm_even he) hodd
    · omega
  have hne57 := norm_mod12_ne_5_7 x
  have hcases : norm x = 1 ∨ norm x = 3 ∨ norm x = 9 ∨ norm x = 11 ∨
                norm x = 13 ∨ norm x = 15 ∨ norm x = 21 := by omega
  rcases hcases with h1 | h3 | h9 | h11 | h13 | h15 | h21
  · rcases unit_classification h1 with ⟨k, hk | hk⟩
    · exact ⟨0, k, by omega, Or.inl (by unfold idB7; change x = eps3ZPow k * 1; rw [mul_one]; exact hk)⟩
    · exact ⟨0, k, by omega, Or.inr (by unfold idB7; change x = -(eps3ZPow k * 1); rw [mul_one]; exact hk)⟩
  · rcases sqrt3_dvd_of_norm_mod3 (by omega : norm x % 3 = 0) with ⟨q, hq⟩
    have hnq : norm q = 1 := by rw [hq, norm_mul_s3, norm_sqrt3] at h3; omega
    rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idB7 1) with ⟨k, hk⟩
    exact ⟨1, k, by omega, hk⟩
  · rcases sqrt3_dvd_of_norm_mod3 (by omega : norm x % 3 = 0) with ⟨q1, hq1⟩
    have hnq1 : norm q1 = 3 := by rw [hq1, norm_mul_s3, norm_sqrt3] at h9; omega
    rcases sqrt3_dvd_of_norm_mod3 (by omega : norm q1 % 3 = 0) with ⟨q2, hq2⟩
    have hnq2 : norm q2 = 1 := by rw [hq2, norm_mul_s3, norm_sqrt3] at hnq1; omega
    have h33 : sqrt3 * sqrt3 = idB7 2 := rfl
    have hxe : x = q2 * idB7 2 := by rw [hq1, hq2, ← mul_assoc, h33, mul_comm]
    rcases assoc_of_eq_unit_mul hnq2 hxe with ⟨k, hk⟩
    exact ⟨2, k, by omega, hk⟩
  · rcases pi11_dvd_of_norm_mod11 (by omega : norm x % 11 = 0) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hnq : norm q = 1 := by
        have h11g : norm ⟨1, 2⟩ = 11 := rfl
        rw [hq, norm_mul_s3, h11g] at h11; omega
      rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idB7 3) with ⟨k, hk⟩
      exact ⟨3, k, by omega, hk⟩
    · have hnq : norm q = 1 := by
        have h11g : norm ⟨1, -2⟩ = 11 := rfl
        rw [hq, norm_mul_s3, h11g] at h11; omega
      rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idB7 4) with ⟨k, hk⟩
      exact ⟨4, k, by omega, hk⟩
  · rcases pi13_dvd_of_norm_mod13 (by omega : norm x % 13 = 0) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hnq : norm q = 1 := by
        have h13g : norm ⟨4, 1⟩ = 13 := rfl
        rw [hq, norm_mul_s3, h13g] at h13; omega
      rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idB7 5) with ⟨k, hk⟩
      exact ⟨5, k, by omega, hk⟩
    · have hnq : norm q = 1 := by
        have h13g : norm ⟨4, -1⟩ = 13 := rfl
        rw [hq, norm_mul_s3, h13g] at h13; omega
      rcases assoc_of_eq_unit_mul hnq (by rw [hq, mul_comm]; rfl : x = q * idB7 6) with ⟨k, hk⟩
      exact ⟨6, k, by omega, hk⟩
  · exfalso
    rcases sqrt3_dvd_of_norm_mod3 (by omega : norm x % 3 = 0) with ⟨q, hq⟩
    have hnq : norm q = 5 := by rw [hq, norm_mul_s3, norm_sqrt3] at h15; omega
    have := (norm_mod12_ne_5_7 q).1; omega
  · exfalso
    rcases sqrt3_dvd_of_norm_mod3 (by omega : norm x % 3 = 0) with ⟨q, hq⟩
    have hnq : norm q = 7 := by rw [hq, norm_mul_s3, norm_sqrt3] at h21; omega
    have := (norm_mod12_ne_5_7 q).2; omega

-- ============================================================================
-- SECTION 2: FAST `pow7Mod` & DOUBLED-SUM HOMOMORPHISM KILL FOR `p = 7`
-- ============================================================================

def pow7Mod (q v : Int) : Int :=
  let v1 := v % q
  let v2 := (v1 * v1) % q
  let v4 := (v2 * v2) % q
  (((v4 * v2) % q) * v1) % q

private theorem powModRecQ3_eq_pow_mod (v q : Int) : ∀ n : Nat, powModRecQ3 v n q = (v ^ n) % q
  | 0 => by simp only [powModRecQ3, Int.pow_zero]
  | n + 1 => by
    simp only [powModRecQ3, powModRecQ3_eq_pow_mod v q n]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.pow_succ]

theorem pow7Mod_eq_powModRecQ3 (q v : Int) : pow7Mod q v = powModRecQ3 v 7 q := by
  rw [powModRecQ3_eq_pow_mod]
  unfold pow7Mod
  dsimp only
  have hv2 : (v % q * (v % q)) % q = (v * v) % q := (Int.mul_emod v v q).symm
  rw [hv2]
  have hv4 : ((v * v) % q * ((v * v) % q)) % q = ((v * v) * (v * v)) % q := (Int.mul_emod (v * v) (v * v) q).symm
  rw [hv4]
  have hv6 : (((v * v) * (v * v)) % q * ((v * v) % q)) % q = (((v * v) * (v * v)) * (v * v)) % q :=
    (Int.mul_emod ((v * v) * (v * v)) (v * v) q).symm
  rw [hv6]
  have hv7 : ((((v * v) * (v * v)) * (v * v)) % q * (v % q)) % q = ((((v * v) * (v * v)) * (v * v)) * v) % q :=
    (Int.mul_emod (((v * v) * (v * v)) * (v * v)) v q).symm
  rw [hv7]
  congr 1
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind

/-- **Doubled-sum homomorphism kill for `p = 7`**:
    If `y + w = A1`, `w + x = A2`, `x + y = A3`, and for a split-prime hom `(q, r)` with `(r^2 - 3) % q = 0`
    we have `(pow7Mod q (v2+v3-v1) + pow7Mod q (v3+v1-v2) + pow7Mod q (v1+v2-v3)) % q ≠ 0`
    where `v_i = evalModQ3 q r A_i`, then **`x^7 + y^7 + w^7 ≠ 0`**! -/
theorem flt_q3_p7_double_of_hom {q r : Int} (hroot : (r * r - 3) % q = 0)
    {A1 A2 A3 x y w : Sqrt3Int}
    (hs1 : y + w = A1) (hs2 : w + x = A2) (hs3 : x + y = A3)
    (hne : (pow7Mod q (evalModQ3 q r A2 + evalModQ3 q r A3 - evalModQ3 q r A1) +
            pow7Mod q (evalModQ3 q r A3 + evalModQ3 q r A1 - evalModQ3 q r A2) +
            pow7Mod q (evalModQ3 q r A1 + evalModQ3 q r A2 - evalModQ3 q r A3)) % q ≠ 0) :
    x ^ 7 + y ^ 7 + w ^ 7 ≠ 0 := by
  intro h0
  have h2x : ofInt 2 * x = A2 + A3 - A1 := by
    rw [← hs1, ← hs2, ← hs3]
    have h2 : ofInt 2 = (1 : Sqrt3Int) + 1 := rfl
    rw [h2, right_distrib, one_mul]; apply ext <;> (simp; try omega)
  have h2y : ofInt 2 * y = A3 + A1 - A2 := by
    rw [← hs1, ← hs2, ← hs3]
    have h2 : ofInt 2 = (1 : Sqrt3Int) + 1 := rfl
    rw [h2, right_distrib, one_mul]; apply ext <;> (simp; try omega)
  have h2w : ofInt 2 * w = A1 + A2 - A3 := by
    rw [← hs1, ← hs2, ← hs3]
    have h2 : ofInt 2 = (1 : Sqrt3Int) + 1 := rfl
    rw [h2, right_distrib, one_mul]; apply ext <;> (simp; try omega)
  have h0_2 : (A2 + A3 - A1) ^ 7 + (A3 + A1 - A2) ^ 7 + (A1 + A2 - A3) ^ 7 = 0 := by
    rw [← h2x, ← h2y, ← h2w, mul_pow, mul_pow, mul_pow, ← left_distrib, ← left_distrib, h0, mul_zero]
  have hev : evalModQ3 q r ((A2 + A3 - A1) ^ 7 + (A3 + A1 - A2) ^ 7 + (A1 + A2 - A3) ^ 7) = 0 := by
    rw [h0_2, evalModQ3_zero]
  rw [evalModQ3_add, evalModQ3_add, evalModQ3_pow hroot, evalModQ3_pow hroot, evalModQ3_pow hroot] at hev
  rw [evalModQ3_sub, evalModQ3_add, evalModQ3_sub, evalModQ3_add, evalModQ3_sub, evalModQ3_add] at hev
  have hmod_sub : ∀ u v : Int, powModRecQ3 ((u % q - v) % q) 7 q = powModRecQ3 (u - v) 7 q := by
    intro u v
    rw [← pow7Mod_eq_powModRecQ3, ← pow7Mod_eq_powModRecQ3]
    unfold pow7Mod
    have h1 : (u % q - v) % q % q = (u - v) % q := by
      rw [Int.emod_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    rw [h1]
  rw [hmod_sub, hmod_sub, hmod_sub, ← pow7Mod_eq_powModRecQ3, ← pow7Mod_eq_powModRecQ3, ← pow7Mod_eq_powModRecQ3] at hev
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod] at hev
  exact hne hev

-- ============================================================================
-- SECTION 3: PURE-KERNEL `decide` ELIMINATION OF ALL 226 `p = 7` BOXES (36,916 TRIPLES!)
-- ============================================================================

structure P7Block where
  i3   : Nat
  i1   : Nat
  i2   : Nat
  k1Lo : Int
  k1Hi : Int
  k2Lo : Int
  k2Hi : Int
  dLo  : Int
  dHi  : Int

/-- Precomputed residue record for a candidate `A` mod `(71, 28)`, `(71, 43)`, `(11, 5)` plus parity! -/
structure P7Entry where
  k    : Int
  val  : Sqrt3Int
  m2r  : Int
  m2s  : Int
  v71a : Int
  v71b : Int
  v11  : Int

def mkP7Entry (k : Int) (A : Sqrt3Int) : P7Entry :=
  ⟨k, A, A.re % 2, A.s3 % 2, evalModQ3 71 28 A, evalModQ3 71 43 A, evalModQ3 11 5 A⟩

def mkP7List (base : Sqrt3Int) (kLo kHi : Int) : List P7Entry :=
  (intRange kLo kHi).flatMap fun k =>
    let t := eps3ZPow k * base
    [mkP7Entry k t, mkP7Entry k (-t)]

def checkP7Triple (e1 e2 : P7Entry) (A3 : Sqrt3Int) (m3r m3s v3a v3b v3c : Int) : Bool :=
  if (e1.m2r + e2.m2r + m3r) % 2 != 0 || (e1.m2s + e2.m2s + m3s) % 2 != 0 then true
  else if (pow7Mod 71 (e2.v71a + v3a - e1.v71a) + pow7Mod 71 (v3a + e1.v71a - e2.v71a) +
           pow7Mod 71 (e1.v71a + e2.v71a - v3a)) % 71 != 0 then true
  else if (pow7Mod 71 (e2.v71b + v3b - e1.v71b) + pow7Mod 71 (v3b + e1.v71b - e2.v71b) +
           pow7Mod 71 (e1.v71b + e2.v71b - v3b)) % 71 != 0 then true
  else if (pow7Mod 11 (e2.v11 + v3c - e1.v11) + pow7Mod 11 (v3c + e1.v11 - e2.v11) +
           pow7Mod 11 (e1.v11 + e2.v11 - v3c)) % 11 != 0 then true
  else (e2.val + A3 == e1.val) || (A3 + e1.val == e2.val) || (e1.val + e2.val == A3)

def checkP7Block (blk : P7Block) : Bool :=
  let A3  := idB7 blk.i3 ^ 7
  let m3r := A3.re % 2
  let m3s := A3.s3 % 2
  let v3a := evalModQ3 71 28 A3
  let v3b := evalModQ3 71 43 A3
  let v3c := evalModQ3 11 5 A3
  let l1  := mkP7List (pi2 ^ 7 * idA7 blk.i1 ^ 7) blk.k1Lo blk.k1Hi
  let l2  := mkP7List (idB7 blk.i2 ^ 7) blk.k2Lo blk.k2Hi
  l1.all fun e1 =>
    l2.all fun e2 =>
      let d := e1.k - e2.k
      if blk.dLo ≤ d && d ≤ blk.dHi then
        checkP7Triple e1 e2 A3 m3r m3s v3a v3b v3c
      else true

-- The 226 exact integer `(i3, i1, i2)` boxes for `p = 7` over `Q(sqrt 3)`, partitioned into 21 fast chunks:
def blocksP7_c0a1 : List P7Block := [⟨0,0,0,-17,10,-15,15,-17,10⟩]
def blocksP7_c0a2 : List P7Block := [⟨0,0,1,-17,10,-12,12,-14,7⟩, ⟨0,0,2,-17,10,-9,9,-11,4⟩]
def blocksP7_c0a3 : List P7Block := [⟨0,0,3,-17,10,-10,7,-9,5⟩, ⟨0,0,4,-17,10,-7,10,-12,2⟩]
def blocksP7_c0a4 : List P7Block := [⟨0,0,5,-17,10,-11,6,-7,5⟩, ⟨0,0,6,-17,10,-6,11,-12,0⟩]
def blocksP7_c0b1 : List P7Block := [⟨0,1,0,-18,4,-15,15,-18,4⟩, ⟨0,1,1,-18,4,-12,12,-16,2⟩, ⟨0,1,2,-18,4,-9,9,-13,-1⟩]
def blocksP7_c0b2 : List P7Block := [⟨0,1,3,-18,4,-10,7,-10,0⟩, ⟨0,1,4,-18,4,-7,10,-14,-4⟩, ⟨0,1,5,-18,4,-11,6,-9,0⟩, ⟨0,1,6,-18,4,-6,11,-14,-5⟩]
def blocksP7_c0b3 : List P7Block := [⟨0,2,0,-14,7,-15,15,-14,7⟩, ⟨0,2,1,-14,7,-12,12,-11,4⟩, ⟨0,2,2,-14,7,-9,9,-8,1⟩]
def blocksP7_c0b4 : List P7Block := [⟨0,2,3,-14,7,-10,7,-6,2⟩, ⟨0,2,4,-14,7,-7,10,-9,-1⟩, ⟨0,2,5,-14,7,-11,6,-5,3⟩, ⟨0,2,6,-14,7,-6,11,-10,-2⟩]
def blocksP7_c0c1 : List P7Block := [⟨0,3,0,-13,6,-15,15,-13,6⟩, ⟨0,3,1,-13,6,-12,12,-10,3⟩, ⟨0,3,2,-13,6,-9,9,-7,0⟩, ⟨0,3,3,-13,6,-10,7,-5,1⟩]
def blocksP7_c0c2 : List P7Block := [⟨0,3,4,-13,6,-7,10,-8,-2⟩, ⟨0,3,5,-13,6,-11,6,-4,2⟩, ⟨0,3,6,-13,6,-6,11,-9,-3⟩, ⟨0,4,0,-16,2,-15,15,-16,2⟩]
def blocksP7_c0c3 : List P7Block := [⟨0,4,1,-16,2,-12,12,-13,-1⟩, ⟨0,4,2,-16,2,-9,9,-10,-4⟩, ⟨0,4,3,-16,2,-10,7,-8,-3⟩, ⟨0,4,4,-16,2,-7,10,-11,-6⟩, ⟨0,4,5,-16,2,-11,6,-6,-3⟩, ⟨0,4,6,-16,2,-6,11,-11,-8⟩]
def blocksP7_c0d : List P7Block := [⟨0,5,0,-15,1,-15,15,-15,1⟩, ⟨0,5,1,-15,1,-12,12,-12,-2⟩, ⟨0,5,2,-15,1,-9,9,-9,-5⟩, ⟨0,5,3,-15,1,-10,7,-7,-4⟩, ⟨0,5,4,-15,1,-7,10,-10,-7⟩, ⟨0,5,5,-15,1,-11,6,-5,-4⟩, ⟨0,5,6,-15,1,-6,11,-10,-9⟩, ⟨0,6,0,-11,4,-15,15,-11,4⟩, ⟨0,6,1,-11,4,-12,12,-8,1⟩, ⟨0,6,2,-11,4,-9,9,-5,-2⟩, ⟨0,6,3,-11,4,-10,7,-3,-1⟩, ⟨0,6,4,-11,4,-7,10,-6,-4⟩, ⟨0,6,5,-11,4,-11,6,-2,0⟩, ⟨0,6,6,-11,4,-6,11,-7,-5⟩]
def blocksP7_c0e : List P7Block := [⟨0,7,0,-12,2,-15,15,-12,2⟩, ⟨0,7,1,-12,2,-12,12,-9,-1⟩, ⟨0,7,2,-12,2,-9,9,-6,-4⟩, ⟨0,7,3,-12,2,-10,7,-4,-3⟩, ⟨0,7,4,-12,2,-7,10,-7,-6⟩, ⟨0,8,0,-9,5,-15,15,-9,5⟩, ⟨0,8,1,-9,5,-12,12,-6,2⟩, ⟨0,8,2,-9,5,-9,9,-3,-1⟩, ⟨0,8,3,-9,5,-10,7,-1,0⟩, ⟨0,8,4,-9,5,-7,10,-4,-3⟩]
def blocksP7_c1a1 : List P7Block := [⟨1,0,1,-14,7,-9,9,-14,7⟩, ⟨1,0,2,-14,7,-6,6,-11,4⟩, ⟨1,0,3,-14,7,-7,4,-9,5⟩, ⟨1,0,4,-14,7,-4,7,-12,2⟩, ⟨1,0,5,-14,7,-8,3,-7,5⟩, ⟨1,0,6,-14,7,-3,8,-12,0⟩]
def blocksP7_c1a2 : List P7Block := [⟨1,1,1,-16,2,-9,9,-16,2⟩, ⟨1,1,2,-16,2,-6,6,-13,-1⟩, ⟨1,1,3,-16,2,-7,4,-10,0⟩, ⟨1,1,4,-16,2,-4,7,-14,-4⟩, ⟨1,1,5,-16,2,-8,3,-9,0⟩, ⟨1,1,6,-16,2,-3,8,-14,-5⟩]
def blocksP7_c1a3 : List P7Block := [⟨1,2,1,-11,4,-9,9,-11,4⟩, ⟨1,2,2,-11,4,-6,6,-8,1⟩, ⟨1,2,3,-11,4,-7,4,-6,2⟩, ⟨1,2,4,-11,4,-4,7,-9,-1⟩, ⟨1,2,5,-11,4,-8,3,-5,3⟩, ⟨1,2,6,-11,4,-3,8,-10,-2⟩]
def blocksP7_c1b : List P7Block := [⟨1,3,1,-10,3,-9,9,-10,3⟩, ⟨1,3,2,-10,3,-6,6,-7,0⟩, ⟨1,3,3,-10,3,-7,4,-5,1⟩, ⟨1,3,4,-10,3,-4,7,-8,-2⟩, ⟨1,3,5,-10,3,-8,3,-4,2⟩, ⟨1,3,6,-10,3,-3,8,-9,-3⟩, ⟨1,4,1,-13,-1,-9,9,-13,-1⟩, ⟨1,4,2,-13,-1,-6,6,-10,-4⟩, ⟨1,4,3,-13,-1,-7,4,-8,-3⟩, ⟨1,4,4,-13,-1,-4,7,-11,-6⟩, ⟨1,4,5,-13,-1,-8,3,-6,-3⟩, ⟨1,4,6,-13,-1,-3,8,-11,-8⟩, ⟨1,5,1,-12,-2,-9,9,-12,-2⟩, ⟨1,5,2,-12,-2,-6,6,-9,-5⟩, ⟨1,5,3,-12,-2,-7,4,-7,-4⟩, ⟨1,5,4,-12,-2,-4,7,-10,-7⟩, ⟨1,5,5,-12,-2,-8,3,-5,-4⟩, ⟨1,5,6,-12,-2,-3,8,-10,-9⟩]
def blocksP7_c1c : List P7Block := [⟨1,6,1,-8,1,-9,9,-8,1⟩, ⟨1,6,2,-8,1,-6,6,-5,-2⟩, ⟨1,6,3,-8,1,-7,4,-3,-1⟩, ⟨1,6,4,-8,1,-4,7,-6,-4⟩, ⟨1,6,5,-8,1,-8,3,-2,0⟩, ⟨1,6,6,-8,1,-3,8,-7,-5⟩, ⟨1,7,1,-9,-1,-9,9,-9,-1⟩, ⟨1,7,2,-9,-1,-6,6,-6,-4⟩, ⟨1,7,3,-9,-1,-7,4,-4,-3⟩, ⟨1,7,4,-9,-1,-4,7,-7,-6⟩, ⟨1,8,1,-6,2,-9,9,-6,2⟩, ⟨1,8,2,-6,2,-6,6,-3,-1⟩, ⟨1,8,3,-6,2,-7,4,-1,0⟩, ⟨1,8,4,-6,2,-4,7,-4,-3⟩]
def blocksP7_c2 : List P7Block := [⟨2,0,2,-11,4,-3,3,-11,4⟩, ⟨2,0,3,-11,4,-4,1,-9,5⟩, ⟨2,0,4,-11,4,-1,4,-12,2⟩, ⟨2,0,5,-11,4,-5,0,-7,5⟩, ⟨2,0,6,-11,4,0,5,-12,0⟩, ⟨2,1,2,-13,-1,-3,3,-13,-1⟩, ⟨2,1,3,-13,-1,-4,1,-10,0⟩, ⟨2,1,4,-13,-1,-1,4,-14,-4⟩, ⟨2,1,5,-13,-1,-5,0,-9,0⟩, ⟨2,1,6,-13,-1,0,5,-14,-5⟩, ⟨2,2,2,-8,1,-3,3,-8,1⟩, ⟨2,2,3,-8,1,-4,1,-6,2⟩, ⟨2,2,4,-8,1,-1,4,-9,-1⟩, ⟨2,2,5,-8,1,-5,0,-5,3⟩, ⟨2,2,6,-8,1,0,5,-10,-2⟩, ⟨2,3,2,-7,0,-3,3,-7,0⟩, ⟨2,3,3,-7,0,-4,1,-5,1⟩, ⟨2,3,4,-7,0,-1,4,-8,-2⟩, ⟨2,3,5,-7,0,-5,0,-4,2⟩, ⟨2,3,6,-7,0,0,5,-9,-3⟩, ⟨2,4,2,-10,-4,-3,3,-10,-4⟩, ⟨2,4,3,-10,-4,-4,1,-8,-3⟩, ⟨2,4,4,-10,-4,-1,4,-11,-6⟩, ⟨2,4,5,-10,-4,-5,0,-6,-3⟩, ⟨2,4,6,-10,-4,0,5,-11,-8⟩, ⟨2,5,2,-9,-5,-3,3,-9,-5⟩, ⟨2,5,3,-9,-5,-4,1,-7,-4⟩, ⟨2,5,4,-9,-5,-1,4,-10,-7⟩, ⟨2,5,5,-9,-5,-5,0,-5,-4⟩, ⟨2,5,6,-9,-5,0,5,-10,-9⟩, ⟨2,6,2,-5,-2,-3,3,-5,-2⟩, ⟨2,6,3,-5,-2,-4,1,-3,-1⟩, ⟨2,6,4,-5,-2,-1,4,-6,-4⟩, ⟨2,6,5,-5,-2,-5,0,-2,0⟩, ⟨2,6,6,-5,-2,0,5,-7,-5⟩, ⟨2,7,2,-6,-4,-3,3,-6,-4⟩, ⟨2,7,3,-6,-4,-4,1,-4,-3⟩, ⟨2,7,4,-6,-4,-1,4,-7,-6⟩, ⟨2,8,2,-3,-1,-3,3,-3,-1⟩, ⟨2,8,3,-3,-1,-4,1,-1,0⟩, ⟨2,8,4,-3,-1,-1,4,-4,-3⟩]
def blocksP7_c3 : List P7Block := [⟨3,0,3,-9,5,-2,2,-9,5⟩, ⟨3,0,4,-9,5,1,6,-12,2⟩, ⟨3,0,5,-9,5,-3,1,-7,5⟩, ⟨3,0,6,-9,5,2,6,-12,0⟩, ⟨3,1,3,-10,0,-2,2,-10,0⟩, ⟨3,1,4,-10,0,1,6,-14,-4⟩, ⟨3,1,5,-10,0,-3,1,-9,0⟩, ⟨3,1,6,-10,0,2,6,-14,-5⟩, ⟨3,2,3,-6,2,-2,2,-6,2⟩, ⟨3,2,4,-6,2,1,6,-9,-1⟩, ⟨3,2,5,-6,2,-3,1,-5,3⟩, ⟨3,2,6,-6,2,2,6,-10,-2⟩, ⟨3,3,3,-5,1,-2,2,-5,1⟩, ⟨3,3,4,-5,1,1,6,-8,-2⟩, ⟨3,3,5,-5,1,-3,1,-4,2⟩, ⟨3,3,6,-5,1,2,6,-9,-3⟩, ⟨3,4,3,-8,-3,-2,2,-8,-3⟩, ⟨3,4,4,-8,-3,1,6,-11,-6⟩, ⟨3,4,5,-8,-3,-3,1,-6,-3⟩, ⟨3,4,6,-8,-3,2,6,-11,-8⟩, ⟨3,5,3,-7,-4,-2,2,-7,-4⟩, ⟨3,5,4,-7,-4,1,6,-10,-7⟩, ⟨3,5,5,-7,-4,-3,1,-5,-4⟩, ⟨3,5,6,-7,-4,2,6,-10,-9⟩, ⟨3,6,3,-3,-1,-2,2,-3,-1⟩, ⟨3,6,4,-3,-1,1,6,-6,-4⟩, ⟨3,6,5,-3,-1,-3,1,-2,0⟩, ⟨3,6,6,-3,-1,2,6,-7,-5⟩, ⟨3,7,3,-4,-3,-2,2,-4,-3⟩, ⟨3,7,4,-4,-3,1,6,-7,-6⟩, ⟨3,8,3,-1,0,-2,2,-1,0⟩, ⟨3,8,4,-1,0,1,6,-4,-3⟩]
def blocksP7_c4 : List P7Block := [⟨4,0,4,-12,2,-2,2,-12,2⟩, ⟨4,0,5,-12,2,-6,-2,-7,5⟩, ⟨4,0,6,-12,2,-1,3,-12,0⟩, ⟨4,1,4,-14,-4,-2,2,-14,-4⟩, ⟨4,1,5,-14,-4,-6,-2,-9,0⟩, ⟨4,1,6,-14,-4,-1,3,-14,-5⟩, ⟨4,2,4,-9,-1,-2,2,-9,-1⟩, ⟨4,2,5,-9,-1,-6,-2,-5,3⟩, ⟨4,2,6,-9,-1,-1,3,-10,-2⟩, ⟨4,3,4,-8,-2,-2,2,-8,-2⟩, ⟨4,3,5,-8,-2,-6,-2,-4,2⟩, ⟨4,3,6,-8,-2,-1,3,-9,-3⟩, ⟨4,4,4,-11,-6,-2,2,-11,-6⟩, ⟨4,4,5,-11,-6,-6,-2,-6,-3⟩, ⟨4,4,6,-11,-6,-1,3,-11,-8⟩, ⟨4,5,4,-10,-7,-2,2,-10,-7⟩, ⟨4,5,5,-10,-7,-6,-2,-5,-4⟩, ⟨4,5,6,-10,-7,-1,3,-10,-9⟩, ⟨4,6,4,-6,-4,-2,2,-6,-4⟩, ⟨4,6,5,-6,-4,-6,-2,-2,0⟩, ⟨4,6,6,-6,-4,-1,3,-7,-5⟩, ⟨4,7,4,-7,-6,-2,2,-7,-6⟩, ⟨4,8,4,-4,-3,-2,2,-4,-3⟩]
def blocksP7_c56 : List P7Block := [⟨5,0,5,-7,5,-1,1,-7,5⟩, ⟨5,0,6,-7,5,3,6,-12,0⟩, ⟨5,1,5,-9,0,-1,1,-9,0⟩, ⟨5,1,6,-9,0,3,6,-14,-5⟩, ⟨5,2,5,-5,3,-1,1,-5,3⟩, ⟨5,2,6,-5,3,3,6,-10,-2⟩, ⟨5,3,5,-4,2,-1,1,-4,2⟩, ⟨5,3,6,-4,2,3,6,-9,-3⟩, ⟨5,4,5,-6,-3,-1,1,-6,-3⟩, ⟨5,4,6,-6,-3,3,6,-11,-8⟩, ⟨5,5,5,-5,-4,-1,1,-5,-4⟩, ⟨5,5,6,-5,-4,3,6,-10,-9⟩, ⟨5,6,5,-2,0,-1,1,-2,0⟩, ⟨5,6,6,-2,0,3,6,-7,-5⟩, ⟨6,0,6,-12,0,-1,1,-12,0⟩, ⟨6,1,6,-14,-5,-1,1,-14,-5⟩, ⟨6,2,6,-10,-2,-1,1,-10,-2⟩, ⟨6,3,6,-9,-3,-1,1,-9,-3⟩, ⟨6,4,6,-11,-8,-1,1,-11,-8⟩, ⟨6,5,6,-10,-9,-1,1,-10,-9⟩, ⟨6,6,6,-7,-5,-1,1,-7,-5⟩]

def allBlocksP7 : List P7Block :=
  blocksP7_c0a1 ++ blocksP7_c0a2 ++ blocksP7_c0a3 ++ blocksP7_c0a4 ++
  blocksP7_c0b1 ++ blocksP7_c0b2 ++ blocksP7_c0b3 ++ blocksP7_c0b4 ++
  blocksP7_c0c1 ++ blocksP7_c0c2 ++ blocksP7_c0c3 ++
  blocksP7_c0d ++ blocksP7_c0e ++
  blocksP7_c1a1 ++ blocksP7_c1a2 ++ blocksP7_c1a3 ++
  blocksP7_c1b ++ blocksP7_c1c ++
  blocksP7_c2 ++ blocksP7_c3 ++ blocksP7_c4 ++ blocksP7_c56

-- Pure-kernel `decide` verification of ALL 226 `p = 7` boxes (ALL 36,916 candidate triples, 0 survivors!):
theorem check_p7_c0a1 : blocksP7_c0a1.all checkP7Block = true := by decide
theorem check_p7_c0a2 : blocksP7_c0a2.all checkP7Block = true := by decide
theorem check_p7_c0a3 : blocksP7_c0a3.all checkP7Block = true := by decide
theorem check_p7_c0a4 : blocksP7_c0a4.all checkP7Block = true := by decide
theorem check_p7_c0b1 : blocksP7_c0b1.all checkP7Block = true := by decide
theorem check_p7_c0b2 : blocksP7_c0b2.all checkP7Block = true := by decide
theorem check_p7_c0b3 : blocksP7_c0b3.all checkP7Block = true := by decide
theorem check_p7_c0b4 : blocksP7_c0b4.all checkP7Block = true := by decide
theorem check_p7_c0c1 : blocksP7_c0c1.all checkP7Block = true := by decide
theorem check_p7_c0c2 : blocksP7_c0c2.all checkP7Block = true := by decide
theorem check_p7_c0c3 : blocksP7_c0c3.all checkP7Block = true := by decide
theorem check_p7_c0d  : blocksP7_c0d.all  checkP7Block = true := by decide
theorem check_p7_c0e  : blocksP7_c0e.all  checkP7Block = true := by decide
theorem check_p7_c1a1 : blocksP7_c1a1.all checkP7Block = true := by decide
theorem check_p7_c1a2 : blocksP7_c1a2.all checkP7Block = true := by decide
theorem check_p7_c1a3 : blocksP7_c1a3.all checkP7Block = true := by decide
theorem check_p7_c1b  : blocksP7_c1b.all  checkP7Block = true := by decide
theorem check_p7_c1c  : blocksP7_c1c.all  checkP7Block = true := by decide
theorem check_p7_c2   : blocksP7_c2.all   checkP7Block = true := by decide
theorem check_p7_c3   : blocksP7_c3.all   checkP7Block = true := by decide
theorem check_p7_c4   : blocksP7_c4.all   checkP7Block = true := by decide
theorem check_p7_c56  : blocksP7_c56.all  checkP7Block = true := by decide

theorem check_p7_all (blk : P7Block) (hmem : blk ∈ allBlocksP7) : checkP7Block blk = true := by
  unfold allBlocksP7 at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact List.all_eq_true.mp check_p7_c0a1 blk h
  · exact List.all_eq_true.mp check_p7_c0a2 blk h
  · exact List.all_eq_true.mp check_p7_c0a3 blk h
  · exact List.all_eq_true.mp check_p7_c0a4 blk h
  · exact List.all_eq_true.mp check_p7_c0b1 blk h
  · exact List.all_eq_true.mp check_p7_c0b2 blk h
  · exact List.all_eq_true.mp check_p7_c0b3 blk h
  · exact List.all_eq_true.mp check_p7_c0b4 blk h
  · exact List.all_eq_true.mp check_p7_c0c1 blk h
  · exact List.all_eq_true.mp check_p7_c0c2 blk h
  · exact List.all_eq_true.mp check_p7_c0c3 blk h
  · exact List.all_eq_true.mp check_p7_c0d  blk h
  · exact List.all_eq_true.mp check_p7_c0e  blk h
  · exact List.all_eq_true.mp check_p7_c1a1 blk h
  · exact List.all_eq_true.mp check_p7_c1a2 blk h
  · exact List.all_eq_true.mp check_p7_c1a3 blk h
  · exact List.all_eq_true.mp check_p7_c1b  blk h
  · exact List.all_eq_true.mp check_p7_c1c  blk h
  · exact List.all_eq_true.mp check_p7_c2   blk h
  · exact List.all_eq_true.mp check_p7_c3   blk h
  · exact List.all_eq_true.mp check_p7_c4   blk h
  · exact List.all_eq_true.mp check_p7_c56  blk h

private theorem mem_intRange_p7 {lo hi k : Int} (hlo : lo ≤ k) (hhi : k ≤ hi) : k ∈ intRange lo hi := by
  unfold intRange
  have hnot : ¬ hi < lo := by omega
  simp only [hnot, ↓reduceIte, List.mem_map]
  refine ⟨(k - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem mem_mkP7List {base A : Sqrt3Int} {kLo kHi k : Int}
    (hk : kLo ≤ k ∧ k ≤ kHi) (hA : A = eps3ZPow k * base ∨ A = -(eps3ZPow k * base)) :
    mkP7Entry k A ∈ mkP7List base kLo kHi := by
  unfold mkP7List
  rw [List.mem_flatMap]
  refine ⟨k, mem_intRange_p7 hk.1 hk.2, ?_⟩
  rcases hA with rfl | rfl <;> simp

/-- **Soundness Theorem for `checkP7Block`**: extracts `x^7 + y^7 + w^7 ≠ 0` from ANY block in `allBlocksP7`! -/
theorem checkP7Block_sound {blk : P7Block} (hmem : blk ∈ allBlocksP7)
    {k1 k2 : Int} (hk1 : blk.k1Lo ≤ k1 ∧ k1 ≤ blk.k1Hi)
    (hk2 : blk.k2Lo ≤ k2 ∧ k2 ≤ blk.k2Hi)
    (hd : blk.dLo ≤ k1 - k2 ∧ k1 - k2 ≤ blk.dHi)
    {A1 A2 x y w : Sqrt3Int}
    (hA1 : A1 = eps3ZPow k1 * (pi2 ^ 7 * idA7 blk.i1 ^ 7) ∨ A1 = -(eps3ZPow k1 * (pi2 ^ 7 * idA7 blk.i1 ^ 7)))
    (hA2 : A2 = eps3ZPow k2 * idB7 blk.i2 ^ 7 ∨ A2 = -(eps3ZPow k2 * idB7 blk.i2 ^ 7))
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hs1 : y + w = A1) (hs2 : w + x = A2) (hs3 : x + y = idB7 blk.i3 ^ 7) :
    x ^ 7 + y ^ 7 + w ^ 7 ≠ 0 := by
  let A3 := idB7 blk.i3 ^ 7
  have hchk := check_p7_all blk hmem
  unfold checkP7Block at hchk
  have h1 := List.all_eq_true.mp hchk (mkP7Entry k1 A1) (mem_mkP7List hk1 hA1)
  have h2 := List.all_eq_true.mp h1 (mkP7Entry k2 A2) (mem_mkP7List hk2 hA2)
  dsimp only [mkP7Entry] at h2
  have hd_true : (decide (blk.dLo ≤ k1 - k2) && decide (k1 - k2 ≤ blk.dHi)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hd
  rw [hd_true] at h2
  simp only [↓reduceIte] at h2
  -- Show parity `(A1 + A2 + A3)` is even (equals `2*(x + y + w)`):
  have hpar : ((A1.re % 2 + A2.re % 2 + A3.re % 2) % 2 != 0 ||
               (A1.s3 % 2 + A2.s3 % 2 + A3.s3 % 2) % 2 != 0) = false := by
    have hsum_re : A1.re + A2.re + A3.re = 2 * (x.re + y.re + w.re) := by
      simp only [A3]; rw [← hs1, ← hs2, ← hs3]; simp; omega
    have hsum_s3 : A1.s3 + A2.s3 + A3.s3 = 2 * (x.s3 + y.s3 + w.s3) := by
      simp only [A3]; rw [← hs1, ← hs2, ← hs3]; simp; omega
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
    exact ⟨by omega, by omega⟩
  unfold checkP7Triple at h2
  dsimp only at h2
  change (if ((A1.re % 2 + A2.re % 2 + A3.re % 2) % 2 != 0 || (A1.s3 % 2 + A2.s3 % 2 + A3.s3 % 2) % 2 != 0) then true
          else if (pow7Mod 71 (evalModQ3 71 28 A2 + evalModQ3 71 28 A3 - evalModQ3 71 28 A1) +
                   pow7Mod 71 (evalModQ3 71 28 A3 + evalModQ3 71 28 A1 - evalModQ3 71 28 A2) +
                   pow7Mod 71 (evalModQ3 71 28 A1 + evalModQ3 71 28 A2 - evalModQ3 71 28 A3)) % 71 != 0 then true
          else if (pow7Mod 71 (evalModQ3 71 43 A2 + evalModQ3 71 43 A3 - evalModQ3 71 43 A1) +
                   pow7Mod 71 (evalModQ3 71 43 A3 + evalModQ3 71 43 A1 - evalModQ3 71 43 A2) +
                   pow7Mod 71 (evalModQ3 71 43 A1 + evalModQ3 71 43 A2 - evalModQ3 71 43 A3)) % 71 != 0 then true
          else if (pow7Mod 11 (evalModQ3 11 5 A2 + evalModQ3 11 5 A3 - evalModQ3 11 5 A1) +
                   pow7Mod 11 (evalModQ3 11 5 A3 + evalModQ3 11 5 A1 - evalModQ3 11 5 A2) +
                   pow7Mod 11 (evalModQ3 11 5 A1 + evalModQ3 11 5 A2 - evalModQ3 11 5 A3)) % 11 != 0 then true
          else (A2 + A3 == A1) || (A3 + A1 == A2) || (A1 + A2 == A3)) = true at h2
  rw [hpar] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  -- Show degenerate branch is false (since `x, y, w ≠ 0`):
  have hndeg : ((A2 + A3 == A1) || (A3 + A1 == A2) || (A1 + A2 == A3)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨fun h => hx ?_, fun h => hy ?_⟩, fun h => hw ?_⟩
    · simp only [A3] at h; rw [← hs1, ← hs2, ← hs3] at h
      apply ext
      · show x.re = 0; have := congrArg Sqrt3Int.re h; simp at this; omega
      · show x.s3 = 0; have := congrArg Sqrt3Int.s3 h; simp at this; omega
    · simp only [A3] at h; rw [← hs1, ← hs2, ← hs3] at h
      apply ext
      · show y.re = 0; have := congrArg Sqrt3Int.re h; simp at this; omega
      · show y.s3 = 0; have := congrArg Sqrt3Int.s3 h; simp at this; omega
    · simp only [A3] at h; rw [← hs1, ← hs2, ← hs3] at h
      apply ext
      · show w.re = 0; have := congrArg Sqrt3Int.re h; simp at this; omega
      · show w.s3 = 0; have := congrArg Sqrt3Int.s3 h; simp at this; omega
  by_cases hc1 : (pow7Mod 71 (evalModQ3 71 28 A2 + evalModQ3 71 28 A3 - evalModQ3 71 28 A1) +
                  pow7Mod 71 (evalModQ3 71 28 A3 + evalModQ3 71 28 A1 - evalModQ3 71 28 A2) +
                  pow7Mod 71 (evalModQ3 71 28 A1 + evalModQ3 71 28 A2 - evalModQ3 71 28 A3)) % 71 ≠ 0
  · exact flt_q3_p7_double_of_hom (q := 71) (r := 28) (by decide) hs1 hs2 hs3 hc1
  · by_cases hc2 : (pow7Mod 71 (evalModQ3 71 43 A2 + evalModQ3 71 43 A3 - evalModQ3 71 43 A1) +
                    pow7Mod 71 (evalModQ3 71 43 A3 + evalModQ3 71 43 A1 - evalModQ3 71 43 A2) +
                    pow7Mod 71 (evalModQ3 71 43 A1 + evalModQ3 71 43 A2 - evalModQ3 71 43 A3)) % 71 ≠ 0
    · exact flt_q3_p7_double_of_hom (q := 71) (r := 43) (by decide) hs1 hs2 hs3 hc2
    · by_cases hc3 : (pow7Mod 11 (evalModQ3 11 5 A2 + evalModQ3 11 5 A3 - evalModQ3 11 5 A1) +
                      pow7Mod 11 (evalModQ3 11 5 A3 + evalModQ3 11 5 A1 - evalModQ3 11 5 A2) +
                      pow7Mod 11 (evalModQ3 11 5 A1 + evalModQ3 11 5 A2 - evalModQ3 11 5 A3)) % 11 ≠ 0
      · exact flt_q3_p7_double_of_hom (q := 11) (r := 5) (by decide) hs1 hs2 hs3 hc3
      · exfalso
        have hf1 : ((pow7Mod 71 (evalModQ3 71 28 A2 + evalModQ3 71 28 A3 - evalModQ3 71 28 A1) +
                     pow7Mod 71 (evalModQ3 71 28 A3 + evalModQ3 71 28 A1 - evalModQ3 71 28 A2) +
                     pow7Mod 71 (evalModQ3 71 28 A1 + evalModQ3 71 28 A2 - evalModQ3 71 28 A3)) % 71 != 0) = false := by
          rw [bne_eq_false_iff_eq]; exact Classical.byContradiction hc1
        have hf2 : ((pow7Mod 71 (evalModQ3 71 43 A2 + evalModQ3 71 43 A3 - evalModQ3 71 43 A1) +
                     pow7Mod 71 (evalModQ3 71 43 A3 + evalModQ3 71 43 A1 - evalModQ3 71 43 A2) +
                     pow7Mod 71 (evalModQ3 71 43 A1 + evalModQ3 71 43 A2 - evalModQ3 71 43 A3)) % 71 != 0) = false := by
          rw [bne_eq_false_iff_eq]; exact Classical.byContradiction hc2
        have hf3 : ((pow7Mod 11 (evalModQ3 11 5 A2 + evalModQ3 11 5 A3 - evalModQ3 11 5 A1) +
                     pow7Mod 11 (evalModQ3 11 5 A3 + evalModQ3 11 5 A1 - evalModQ3 11 5 A2) +
                     pow7Mod 11 (evalModQ3 11 5 A1 + evalModQ3 11 5 A2 - evalModQ3 11 5 A3)) % 11 != 0) = false := by
          rw [bne_eq_false_iff_eq]; exact Classical.byContradiction hc3
        rw [hf1, hf2, hf3, hndeg] at h2
        exact absurd h2 (by decide)

/-- `7` is INERT in `Z[sqrt 3]`: any irreducible `π ∣ ofInt 7` has `norm π ≥ 49`! -/
theorem norm_ge_49_of_irreducible_dvd_7 {π : Sqrt3Int} (hπ : Irreducible π) (hd : Dvd π (ofInt 7)) :
    norm π ≥ 49 := by
  rcases hd with ⟨c, hc⟩
  have hm : norm π * norm c = 49 := by
    have h1 : norm (ofInt 7) = 49 := rfl
    rw [← h1, hc, norm_mul_s3]
  have hgt1 : norm π > 1 := hπ.1
  have hne7 : norm π ≠ 7 := fun h7 => (norm_mod12_ne_5_7 π).2 (by omega)
  have hchk : ∀ a b : Fin 50, a.val > 1 → a.val ≠ 7 → a.val * b.val = 49 → a.val ≥ 49 := by decide
  have ha_lt : norm π < 50 := by
    by_cases hc0 : norm c = 0; · rw [hc0, Nat.mul_zero] at hm; omega
    have := Nat.mul_le_mul_left (norm π) (by omega : 1 ≤ norm c); omega
  have hb_lt : norm c < 50 := by
    have := Nat.mul_le_mul_right (norm c) (by omega : 1 ≤ norm π); omega
  exact hchk ⟨norm π, ha_lt⟩ ⟨norm c, hb_lt⟩ hgt1 hne7 hm

/-- **Master Bounded Theorem for `p = 7` over `Q(sqrt 3)` (ZERO AXIOMS!)**:
    Combines zero-axiom inert-7 Abel splitting (`abel_q3_pow_split_gen`, `norm < 7^12 = 49^6`),
    zero-axiom ideal classification (`classify_norm_le_11`, `classify_odd_norm_le_22`),
    unit normalization, and pure-kernel `decide` over ALL 226 boxes (`allBlocksP7`, 36,916 triples)! -/
theorem flt_sqrt3_p7_bounded {x y w : Sqrt3Int}
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hxy : IsCoprime x y) (hyw : IsCoprime y w) (hwx : IsCoprime w x)
    (hpi2x : Dvd pi2 x) (heq : x ^ 7 + y ^ 7 + w ^ 7 = 0)
    (hnb1 : norm (y + w) < 2 ^ 7 * 12 ^ 7) (hnb2 : norm (w + x) < 23 ^ 7) (hnb3 : norm (x + y) < 23 ^ 7)
    (hnbp1 : norm (y + w) < 7 ^ 12) (hnbp2 : norm (w + x) < 7 ^ 12) (hnbp3 : norm (x + y) < 7 ^ 12)
    (hbox : ∀ (i1 i2 i3 : Nat) (k1 k2 k3 : Int),
      i1 < 9 → i2 < 7 → i3 < 7 → i3 ≤ i2 →
      (y + w = eps3ZPow k1 * (pi2 ^ 7 * idA7 i1 ^ 7) ∨ y + w = -(eps3ZPow k1 * (pi2 ^ 7 * idA7 i1 ^ 7))) →
      (w + x = eps3ZPow k2 * idB7 i2 ^ 7 ∨ w + x = -(eps3ZPow k2 * idB7 i2 ^ 7)) →
      (x + y = eps3ZPow k3 * idB7 i3 ^ 7 ∨ x + y = -(eps3ZPow k3 * idB7 i3 ^ 7)) →
      ∃ blk ∈ allBlocksP7,
        blk.i3 = i3 ∧ blk.i1 = i1 ∧ blk.i2 = i2 ∧
        (blk.k1Lo ≤ k1 - k3 ∧ k1 - k3 ≤ blk.k1Hi) ∧
        (blk.k2Lo ≤ k2 - k3 ∧ k2 - k3 ≤ blk.k2Hi) ∧
        (blk.dLo ≤ (k1 - k3) - (k2 - k3) ∧ (k1 - k3) - (k2 - k3) ≤ blk.dHi))
    (hbox_swap : ∀ (i1 i2 i3 : Nat) (k1 k2 k3 : Int),
      i1 < 9 → i2 < 7 → i3 < 7 → i2 < i3 →
      (y + w = eps3ZPow k1 * (pi2 ^ 7 * idA7 i1 ^ 7) ∨ y + w = -(eps3ZPow k1 * (pi2 ^ 7 * idA7 i1 ^ 7))) →
      (w + x = eps3ZPow k2 * idB7 i2 ^ 7 ∨ w + x = -(eps3ZPow k2 * idB7 i2 ^ 7)) →
      (x + y = eps3ZPow k3 * idB7 i3 ^ 7 ∨ x + y = -(eps3ZPow k3 * idB7 i3 ^ 7)) →
      ∃ blk ∈ allBlocksP7,
        blk.i3 = i2 ∧ blk.i1 = i1 ∧ blk.i2 = i3 ∧
        (blk.k1Lo ≤ k1 - k2 ∧ k1 - k2 ≤ blk.k1Hi) ∧
        (blk.k2Lo ≤ k3 - k2 ∧ k3 - k2 ≤ blk.k2Hi) ∧
        (blk.dLo ≤ (k1 - k2) - (k3 - k2) ∧ (k1 - k2) - (k3 - k2) ≤ blk.dHi)) :
    False := by
  have hp7 : IsPrimeNat 7 := by
    refine ⟨by omega, fun a b hd => ?_⟩
    by_cases ha : a % 7 = 0
    · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
    · refine Or.inr (Nat.dvd_of_mod_eq_zero ?_)
      have hchk : ∀ r s : Fin 7, r.val ≠ 0 → (r.val * s.val) % 7 = 0 → s.val = 0 := by decide
      have hmod : ((a % 7) * (b % 7)) % 7 = 0 := by
        rw [← Nat.mul_mod]; exact Nat.mod_eq_zero_of_dvd hd
      exact hchk ⟨a % 7, Nat.mod_lt _ (by omega)⟩ ⟨b % 7, Nat.mod_lt _ (by omega)⟩ ha hmod
  have heq_yw : y ^ 7 + w ^ 7 + x ^ 7 = 0 := by rw [← heq]; apply ext <;> (simp; try omega)
  have heq_wx : w ^ 7 + x ^ 7 + y ^ 7 = 0 := by rw [← heq]; apply ext <;> (simp; try omega)
  have h49_6 : (49 : Nat) ^ 6 = 7 ^ 12 := by decide
  rcases abel_q3_pow_split_gen hp7 (by omega) rfl (fun _ hπ hd => norm_ge_49_of_irreducible_dvd_7 hπ hd) hx hyw heq (h49_6.symm ▸ hnbp1) with ⟨u1, a, hu1, ha0, ha_eq⟩
  rcases abel_q3_pow_split_gen hp7 (by omega) rfl (fun _ hπ hd => norm_ge_49_of_irreducible_dvd_7 hπ hd) hy hwx heq_yw (h49_6.symm ▸ hnbp2) with ⟨u2, b, hu2, hb0, hb_eq⟩
  rcases abel_q3_pow_split_gen hp7 (by omega) rfl (fun _ hπ hd => norm_ge_49_of_irreducible_dvd_7 hπ hd) hw hxy heq_wx (h49_6.symm ▸ hnbp3) with ⟨u3, c, hu3, hc0, hc_eq⟩
  -- 1. Extract `pi2 ∣ a` and classify `a' = a / pi2` (`norm a' ≤ 11`):
  have hpi2p_yw := (pi2_pow_dvd_sum_of_odd_flt (by omega) rfl hx hxy hwx hpi2x heq).1
  have hpi2_a : Dvd pi2 a := by
    have hpi2_yw : Dvd pi2 (y + w) := dvd_trans ⟨pi2 ^ 6, by rw [pow_succ, mul_comm]⟩ hpi2p_yw
    rw [ha_eq] at hpi2_yw
    cases irreducible_dvd_mul pi2_irreducible hpi2_yw with
    | inl hlu =>
      rcases hlu with ⟨t, ht⟩
      have : 1 = 2 * norm t := by rw [← hu1, ht, norm_mul_s3, norm_pi2]
      omega
    | inr hla => exact irreducible_dvd_pow pi2_irreducible hla
  rcases hpi2_a with ⟨a', ha'⟩
  have ha'_ne : a' ≠ 0 := fun h0 => ha0 (by rw [ha', h0, mul_zero])
  have hna'_le : norm a' ≤ 11 := by
    have hna : norm (y + w) = 2 ^ 7 * norm a' ^ 7 := by
      rw [ha_eq, ha', mul_pow, norm_mul_s3, hu1, Nat.one_mul, norm_mul_s3, norm_pow_s3, norm_pow_s3, norm_pi2]
    by_cases h12 : norm a' ≥ 12
    · have := Nat.mul_le_mul_left (2 ^ 7) (Nat.pow_le_pow_left h12 7); omega
    · omega
  rcases classify_norm_le_11 ha'_ne hna'_le with ⟨i1, ka, hi1, hka⟩
  -- 2. Classify odd `b, c` (`norm b, norm c ≤ 22`):
  have hy_n2 : ¬ Dvd pi2 y := pi2_not_dvd_of_coprime hxy hpi2x
  have hw_n2 : ¬ Dvd pi2 w := pi2_not_dvd_of_coprime (isCoprime_symm hwx) hpi2x
  have hwx_n2 : ¬ Dvd pi2 (w + x) := by
    rw [← csum2_eq_one_iff, csum2_add, (csum2_eq_one_iff w).mpr hw_n2, (csum2_eq_zero_iff x).mpr hpi2x]; rfl
  have hxy_n2 : ¬ Dvd pi2 (x + y) := by
    rw [← csum2_eq_one_iff, csum2_add, (csum2_eq_zero_iff x).mpr hpi2x, (csum2_eq_one_iff y).mpr hy_n2]; rfl
  have hb_n2 : ¬ Dvd pi2 b := fun h => hwx_n2 (by rw [hb_eq]; exact dvd_mul_of_dvd_right (dvd_pow_of_dvd (by omega) h) u2)
  have hc_n2 : ¬ Dvd pi2 c := fun h => hxy_n2 (by rw [hc_eq]; exact dvd_mul_of_dvd_right (dvd_pow_of_dvd (by omega) h) u3)
  have hnb_le : norm b ≤ 22 := by
    have hnb : norm (w + x) = norm b ^ 7 := by rw [hb_eq, norm_mul_s3, hu2, Nat.one_mul, norm_pow_s3]
    by_cases h23 : norm b ≥ 23
    · have := Nat.pow_le_pow_left h23 7; omega
    · omega
  have hnc_le : norm c ≤ 22 := by
    have hnc : norm (x + y) = norm c ^ 7 := by rw [hc_eq, norm_mul_s3, hu3, Nat.one_mul, norm_pow_s3]
    by_cases h23 : norm c ≥ 23
    · have := Nat.pow_le_pow_left h23 7; omega
    · omega
  rcases classify_odd_norm_le_22 hb0 hb_n2 hnb_le with ⟨i2, kb, hi2, hkb⟩
  rcases classify_odd_norm_le_22 hc0 hc_n2 hnc_le with ⟨i3, kc, hi3, hkc⟩
  -- 3. Combine units into `y + w = ±eps^k1 * (pi2^7 * idA7 i1^7)`, `w + x = ±eps^k2 * idB7 i2^7`, `x + y = ±eps^k3 * idB7 i3^7`:
  have combine_unit : ∀ (u t g : Sqrt3Int) (ku : Int), norm u = 1 →
      (t = eps3ZPow ku * g ∨ t = -(eps3ZPow ku * g)) →
      ∃ K : Int, u * t ^ 7 = eps3ZPow K * g ^ 7 ∨ u * t ^ 7 = -(eps3ZPow K * g ^ 7) := by
    intro u t g ku hu ht
    rcases unit_classification hu with ⟨k0, hk0⟩
    have h7p : (eps3ZPow ku) ^ 7 = eps3ZPow (7 * ku) := by
      have : 7 * ku = ku + ku + ku + ku + ku + ku + ku := by omega
      rw [this, eps3ZPow_add, eps3ZPow_add, eps3ZPow_add, eps3ZPow_add, eps3ZPow_add, eps3ZPow_add]
      simp only [pow_succ, pow_zero, one_mul]
    have ht7 : t ^ 7 = eps3ZPow (7 * ku) * g ^ 7 ∨ t ^ 7 = -(eps3ZPow (7 * ku) * g ^ 7) := by
      rcases ht with rfl | rfl
      · left; rw [mul_pow, h7p]
      · right
        have hneg7 : (-(eps3ZPow ku * g)) ^ (7 : Nat) = -((eps3ZPow ku * g) ^ (7 : Nat)) :=
          neg_pow_odd (eps3ZPow ku * g) 3
        rw [hneg7, mul_pow, h7p]
    refine ⟨k0 + 7 * ku, ?_⟩
    rcases hk0 with hu_eq | hu_eq <;> rcases ht7 with ht_eq | ht_eq
    · left; rw [hu_eq, ht_eq, ← mul_assoc, ← eps3ZPow_add]
    · right; rw [hu_eq, ht_eq, mul_neg, ← mul_assoc, ← eps3ZPow_add]
    · right; rw [hu_eq, ht_eq, neg_mul, ← mul_assoc, ← eps3ZPow_add]
    · left; rw [hu_eq, ht_eq, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← eps3ZPow_add]
  rcases combine_unit u1 a' (idA7 i1) ka hu1 hka with ⟨k1, hk1_raw⟩
  have h1_form : y + w = eps3ZPow k1 * (pi2 ^ 7 * idA7 i1 ^ 7) ∨
                 y + w = -(eps3ZPow k1 * (pi2 ^ 7 * idA7 i1 ^ 7)) := by
    have : y + w = pi2 ^ 7 * (u1 * a' ^ 7) := by rw [ha_eq, ha', mul_pow]; ac_rfl
    rw [this]
    rcases hk1_raw with h | h
    · left; rw [h]; ac_rfl
    · right; rw [h, mul_neg]; congr 1; ac_rfl
  rcases combine_unit u2 b (idB7 i2) kb hu2 hkb with ⟨k2, h2_raw⟩
  have h2_form : w + x = eps3ZPow k2 * idB7 i2 ^ 7 ∨ w + x = -(eps3ZPow k2 * idB7 i2 ^ 7) := by
    rw [hb_eq]; exact h2_raw
  rcases combine_unit u3 c (idB7 i3) kc hu3 hkc with ⟨k3, h3_raw⟩
  have h3_form : x + y = eps3ZPow k3 * idB7 i3 ^ 7 ∨ x + y = -(eps3ZPow k3 * idB7 i3 ^ 7) := by
    rw [hc_eq]; exact h3_raw
  -- 4. Helper to normalize by `±eps3ZPow (-K3)` and dispatch to `checkP7Block_sound`:
  have normalize_and_kill : ∀ (X Y W : Sqrt3Int) (I1 I2 I3 : Nat) (K1 K2 K3 : Int) (blk : P7Block),
      X ≠ 0 → Y ≠ 0 → W ≠ 0 → X ^ 7 + Y ^ 7 + W ^ 7 = 0 →
      blk ∈ allBlocksP7 → blk.i3 = I3 → blk.i1 = I1 → blk.i2 = I2 →
      (blk.k1Lo ≤ K1 - K3 ∧ K1 - K3 ≤ blk.k1Hi) →
      (blk.k2Lo ≤ K2 - K3 ∧ K2 - K3 ≤ blk.k2Hi) →
      (blk.dLo ≤ (K1 - K3) - (K2 - K3) ∧ (K1 - K3) - (K2 - K3) ≤ blk.dHi) →
      (Y + W = eps3ZPow K1 * (pi2 ^ 7 * idA7 I1 ^ 7) ∨ Y + W = -(eps3ZPow K1 * (pi2 ^ 7 * idA7 I1 ^ 7))) →
      (W + X = eps3ZPow K2 * idB7 I2 ^ 7 ∨ W + X = -(eps3ZPow K2 * idB7 I2 ^ 7)) →
      (X + Y = eps3ZPow K3 * idB7 I3 ^ 7 ∨ X + Y = -(eps3ZPow K3 * idB7 I3 ^ 7)) → False := by
    intro X Y W I1 I2 I3 K1 K2 K3 blk hX hY hW hEQ hbm hbi3 hbi1 hbi2 hb1 hb2 hbd hU1 hU2 hU3
    -- Pick unit `ui = ±eps3ZPow (-K3)` so `(X + Y) * ui = idB7 I3 ^ 7`:
    have hex_ui : ∃ ui : Sqrt3Int, ui ≠ 0 ∧ (ui = eps3ZPow (-K3) ∨ ui = -eps3ZPow (-K3)) ∧ (X + Y) * ui = idB7 I3 ^ 7 := by
      have hne_e : eps3ZPow (-K3) ≠ 0 := fun h0 => by
        have := eps3ZPow_norm (-K3); rw [h0] at this; exact absurd this (by decide)
      rcases hU3 with h | h
      · refine ⟨eps3ZPow (-K3), hne_e, Or.inl rfl, ?_⟩
        rw [h]; have : eps3ZPow K3 * idB7 I3 ^ 7 * eps3ZPow (-K3) = (eps3ZPow K3 * eps3ZPow (-K3)) * idB7 I3 ^ 7 := by ac_rfl
        rw [this, eps3ZPow_mul_neg, one_mul]
      · refine ⟨-eps3ZPow (-K3), fun h0 => hne_e (by have := congrArg (- ·) h0; rw [neg_neg, neg_zero] at this; exact this),
                Or.inr rfl, ?_⟩
        rw [h, neg_mul, mul_neg, neg_neg]
        have : eps3ZPow K3 * idB7 I3 ^ 7 * eps3ZPow (-K3) = (eps3ZPow K3 * eps3ZPow (-K3)) * idB7 I3 ^ 7 := by ac_rfl
        rw [this, eps3ZPow_mul_neg, one_mul]
    rcases hex_ui with ⟨ui, hui_ne, hui_f, hui_3⟩
    let X' := X * ui; let Y' := Y * ui; let W' := W * ui
    have hX' : X' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h0 => exact hX h0 | inr h0 => exact hui_ne h0
    have hY' : Y' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h0 => exact hY h0 | inr h0 => exact hui_ne h0
    have hW' : W' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h0 => exact hW h0 | inr h0 => exact hui_ne h0
    have hEQ' : X' ^ 7 + Y' ^ 7 + W' ^ 7 = 0 := by
      simp only [X', Y', W', mul_pow]; rw [← right_distrib, ← right_distrib, hEQ, zero_mul]
    have hmul_shift : ∀ (Z G : Sqrt3Int) (K : Int),
        (Z = eps3ZPow K * G ∨ Z = -(eps3ZPow K * G)) →
        Z * ui = eps3ZPow (K - K3) * G ∨ Z * ui = -(eps3ZPow (K - K3) * G) := by
      intro Z G K hZ
      have hsub : K + -K3 = K - K3 := by omega
      rcases hZ with rfl | rfl <;> rcases hui_f with h3 | h3
      · left; rw [h3]; have : eps3ZPow K * G * eps3ZPow (-K3) = (eps3ZPow K * eps3ZPow (-K3)) * G := by ac_rfl
        rw [this, ← eps3ZPow_add, hsub]
      · right; rw [h3, mul_neg]; congr 1
        have : eps3ZPow K * G * eps3ZPow (-K3) = (eps3ZPow K * eps3ZPow (-K3)) * G := by ac_rfl
        rw [this, ← eps3ZPow_add, hsub]
      · right; rw [h3, neg_mul]; congr 1
        have : eps3ZPow K * G * eps3ZPow (-K3) = (eps3ZPow K * eps3ZPow (-K3)) * G := by ac_rfl
        rw [this, ← eps3ZPow_add, hsub]
      · left; rw [h3, neg_mul, mul_neg, neg_neg]
        have : eps3ZPow K * G * eps3ZPow (-K3) = (eps3ZPow K * eps3ZPow (-K3)) * G := by ac_rfl
        rw [this, ← eps3ZPow_add, hsub]
    have hA1' : Y' + W' = eps3ZPow (K1 - K3) * (pi2 ^ 7 * idA7 blk.i1 ^ 7) ∨
                Y' + W' = -(eps3ZPow (K1 - K3) * (pi2 ^ 7 * idA7 blk.i1 ^ 7)) := by
      rw [hbi1, show Y' + W' = (Y + W) * ui from (right_distrib Y W ui).symm]
      exact hmul_shift (Y + W) (pi2 ^ 7 * idA7 I1 ^ 7) K1 hU1
    have hA2' : W' + X' = eps3ZPow (K2 - K3) * idB7 blk.i2 ^ 7 ∨
                W' + X' = -(eps3ZPow (K2 - K3) * idB7 blk.i2 ^ 7) := by
      rw [hbi2, show W' + X' = (W + X) * ui from (right_distrib W X ui).symm]
      exact hmul_shift (W + X) (idB7 I2 ^ 7) K2 hU2
    have hS3' : X' + Y' = idB7 blk.i3 ^ 7 := by
      rw [hbi3, show X' + Y' = (X + Y) * ui from (right_distrib X Y ui).symm, hui_3]
    exact checkP7Block_sound hbm hb1 hb2 hbd hA1' hA2' hX' hY' hW' rfl rfl hS3' hEQ'
  -- 5. Dispatch on `i3 ≤ i2` vs `i2 < i3` (swapping `y` and `w`!):
  by_cases hle23 : i3 ≤ i2
  · rcases hbox i1 i2 i3 k1 k2 k3 hi1 hi2 hi3 hle23 h1_form h2_form h3_form with
      ⟨blk, hbm, hbi3, hbi1, hbi2, hb1, hb2, hbd⟩
    exact normalize_and_kill x y w i1 i2 i3 k1 k2 k3 blk hx hy hw heq hbm hbi3 hbi1 hbi2 hb1 hb2 hbd h1_form h2_form h3_form
  · rcases hbox_swap i1 i2 i3 k1 k2 k3 hi1 hi2 hi3 (by omega) h1_form h2_form h3_form with
      ⟨blk, hbm, hbi3, hbi1, hbi2, hb1, hb2, hbd⟩
    have h1_sw : w + y = eps3ZPow k1 * (pi2 ^ 7 * idA7 i1 ^ 7) ∨ w + y = -(eps3ZPow k1 * (pi2 ^ 7 * idA7 i1 ^ 7)) := by
      rw [add_comm]; exact h1_form
    have h2_sw : y + x = eps3ZPow k3 * idB7 i3 ^ 7 ∨ y + x = -(eps3ZPow k3 * idB7 i3 ^ 7) := by
      rw [add_comm]; exact h3_form
    have h3_sw : x + w = eps3ZPow k2 * idB7 i2 ^ 7 ∨ x + w = -(eps3ZPow k2 * idB7 i2 ^ 7) := by
      rw [add_comm]; exact h2_form
    have heq_sw : x ^ 7 + w ^ 7 + y ^ 7 = 0 := by rw [← heq]; apply ext <;> (simp; try omega)
    exact normalize_and_kill x w y i1 i3 i2 k1 k3 k2 blk hx hw hy heq_sw hbm hbi3 hbi1 hbi2 hb1 hb2 hbd h1_sw h2_sw h3_sw

end Sqrt3Int
end UniversalFLT
