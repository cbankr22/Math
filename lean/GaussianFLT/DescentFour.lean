/-
  GaussianFLT/DescentFour.lean
  Complete, first-principles Lean 4 formal proofs (zero sorry) of:
  1. Hilbert's Theorem (1897): x^4 + y^4 = z^2 has no nonzero solutions in Z[i]
     (hence x^4 + y^4 = z^4 has no nonzero solutions in Q(i)).
  2. Fermat's Classical Theorems over Z: a^4 + b^4 = c^2 and a^4 - b^4 = c^2
     have no nonzero integer solutions.
  3. Our Double-Chord Galois Theorem: x^4 + y^4 = z^2 (and x^4 + y^4 = z^4)
     has no nonzero solutions in Q(sqrt(-2)).
-/
import GaussianFLT.Basic

namespace GaussianFLT
open NormEuclidean

-- ============================================================================
-- CLEAN COORDINATE SIMP LEMMAS FOR GaussInt & SqrtNeg2 (ZERO SIMP LOOPS!)
-- ============================================================================

namespace GaussInt

def two : GaussInt := ⟨2, 0⟩
def four : GaussInt := ⟨4, 0⟩

@[simp] theorem re_zero : (0 : GaussInt).re = 0 := rfl
@[simp] theorem im_zero : (0 : GaussInt).im = 0 := rfl
@[simp] theorem re_one : (1 : GaussInt).re = 1 := rfl
@[simp] theorem im_one : (1 : GaussInt).im = 0 := rfl
@[simp] theorem re_I : I.re = 0 := rfl
@[simp] theorem im_I : I.im = 1 := rfl
@[simp] theorem re_pi : pi.re = 1 := rfl
@[simp] theorem im_pi : pi.im = 1 := rfl
@[simp] theorem re_two : two.re = 2 := rfl
@[simp] theorem im_two : two.im = 0 := rfl
@[simp] theorem re_four : four.re = 4 := rfl
@[simp] theorem im_four : four.im = 0 := rfl
@[simp] theorem re_add (x y : GaussInt) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : GaussInt) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_sub (x y : GaussInt) : (x - y).re = x.re - y.re := rfl
@[simp] theorem im_sub (x y : GaussInt) : (x - y).im = x.im - y.im := rfl
@[simp] theorem re_neg (x : GaussInt) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : GaussInt) : (-x).im = -x.im := rfl
@[simp] theorem re_mul (x y : GaussInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem im_mul (x y : GaussInt) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem re_pow0 (x : GaussInt) : (x ^ 0).re = 1 := rfl
@[simp] theorem im_pow0 (x : GaussInt) : (x ^ 0).im = 0 := rfl
@[simp] theorem re_powS (x : GaussInt) (n : Nat) : (x ^ (n + 1)).re = (x ^ n).re * x.re - (x ^ n).im * x.im := rfl
@[simp] theorem im_powS (x : GaussInt) (n : Nat) : (x ^ (n + 1)).im = (x ^ n).re * x.im + (x ^ n).im * x.re := rfl

-- ============================================================================
-- PART 1: HILBERT'S DESCENT FOR x^4 + y^4 = z^2 OVER Z[i]
-- ============================================================================

theorem pi_dvd_iff (w : GaussInt) : Dvd pi w ↔ (w.re + w.im) % 2 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hre := congrArg GaussInt.re hc
    have him := congrArg GaussInt.im hc
    simp at hre him; omega
  · intro h
    refine ⟨⟨(w.re + w.im) / 2, (w.im - w.re) / 2⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem two_eq_neg_I_pi_sq : two = (-I) * (pi * pi) := rfl

theorem odd_decomp {w : GaussInt} (hodd : ¬ Dvd pi w) :
    (∃ a : GaussInt, w = 1 + two * a) ∨ (∃ a : GaussInt, w = I + two * a) := by
  have hmod : (w.re + w.im) % 2 ≠ 0 := fun h => hodd ((pi_dvd_iff w).mpr h)
  by_cases hre : w.re % 2 = 1
  · left
    refine ⟨⟨(w.re - 1) / 2, w.im / 2⟩, ?_⟩
    apply ext <;> simp <;> omega
  · right
    refine ⟨⟨w.re / 2, (w.im - 1) / 2⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem odd_sq_mod_4pi {w : GaussInt} (hodd : ¬ Dvd pi w) :
    (Dvd (four * pi) (w ^ 2 - 1) ∧ w.re % 2 = 1 ∧ w.im % 2 = 0) ∨
    (Dvd (four * pi) (w ^ 2 + 1) ∧ w.re % 2 = 0 ∧ w.im % 2 = 1) := by
  have h4pi : ∀ a : GaussInt, Dvd (four * pi) (four * (a * (a + 1))) := by
    intro a
    have hpa : Dvd pi (a * (a + 1)) := by
      by_cases hp : Dvd pi a
      · exact dvd_mul_of_dvd_left hp (a + 1)
      · have h1 : (a.re + a.im) % 2 ≠ 0 := fun h => hp ((pi_dvd_iff a).mpr h)
        have h2 : Dvd pi (a + 1) := (pi_dvd_iff (a + 1)).mpr (by simp; omega)
        exact dvd_mul_of_dvd_right h2 a
    rcases hpa with ⟨k, hk⟩
    exact ⟨k, by rw [hk, mul_assoc]⟩
  rcases odd_decomp hodd with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · left
    have hsq : (1 + two * a) ^ 2 - 1 = four * (a * (a + 1)) := by
      apply ext <;> simp <;> grind
    refine ⟨hsq ▸ h4pi a, by simp, by simp⟩
  · right
    have hsq : (I + two * a) ^ 2 + 1 = four * ((a * (-I)) * (a * (-I) + 1)) * (-1) := by
      apply ext <;> simp <;> grind
    refine ⟨by rw [hsq]; exact dvd_mul_of_dvd_left (h4pi (a * (-I))) (-1),
            by simp, by simp⟩

theorem odd_pow4_mod_4pi {w : GaussInt} (hodd : ¬ Dvd pi w) :
    Dvd (four * pi) (w ^ 4 - 1) := by
  have hfac : w ^ 4 - 1 = (w ^ 2 - 1) * (w ^ 2 + 1) := by
    apply ext <;> simp <;> grind
  rw [hfac]
  rcases odd_sq_mod_4pi hodd with ⟨h1, _, _⟩ | ⟨h2, _, _⟩
  · exact dvd_mul_of_dvd_left h1 _
  · exact dvd_mul_of_dvd_right h2 _

theorem sq_ne_two_mod_four (z : GaussInt) : ¬ Dvd four (z ^ 2 - two) := by
  rintro ⟨k, hk⟩
  have hre := congrArg GaussInt.re hk
  have him := congrArg GaussInt.im hk
  simp at hre him
  have hr2 : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
  have hi2 : z.im % 2 = 0 ∨ z.im % 2 = 1 := by omega
  rcases hr2 with hr | hr <;> rcases hi2 with hi | hi
  · have h1 : z.re = 2 * (z.re / 2) := by omega
    have h2 : z.im = 2 * (z.im / 2) := by omega
    rw [h1, h2] at hre; grind
  · have h1 : z.re = 2 * (z.re / 2) := by omega
    have h2 : z.im = 2 * (z.im / 2) + 1 := by omega
    rw [h1, h2] at hre; grind
  · have h1 : z.re = 2 * (z.re / 2) + 1 := by omega
    have h2 : z.im = 2 * (z.im / 2) := by omega
    rw [h1, h2] at hre; grind
  · have h1 : z.re = 2 * (z.re / 2) + 1 := by omega
    have h2 : z.im = 2 * (z.im / 2) + 1 := by omega
    rw [h1, h2] at him; grind

theorem not_four_dvd_two : ¬ Dvd four two := by
  rintro ⟨k, hk⟩
  have := congrArg GaussInt.re hk
  simp at this; omega

theorem normalize_unit_sq {u v a b x y : GaussInt}
    (huv : u * v = 1) (ha : a = u * x ^ 2) (hb : b = v * y ^ 2) :
    (∃ x' y' : GaussInt, a = x' ^ 2 ∧ b = y' ^ 2 ∧ norm x' = norm x ∧ norm y' = norm y) ∨
    (∃ x' y' : GaussInt, a = I * x' ^ 2 ∧ b = (-I) * y' ^ 2 ∧ norm x' = norm x ∧ norm y' = norm y) := by
  have hu1 : norm u = 1 := (isUnit_iff_norm_eq_one u).mp ⟨v, huv⟩
  rcases unit_cases hu1 with rfl | rfl | rfl | rfl
  · have hv : v = 1 := by rw [one_mul] at huv; exact huv
    subst hv
    left; exact ⟨x, y, by rw [ha, one_mul], by rw [hb, one_mul], rfl, rfl⟩
  · have hv : v = -1 := by
      have h : (-1 : GaussInt) * (-1) = 1 := rfl
      exact mul_left_cancel (by decide : (-1 : GaussInt) ≠ 0) (by rw [huv, h])
    subst hv
    left
    refine ⟨I * x, I * y, ?_, ?_, ?_, ?_⟩
    · rw [ha]; apply ext <;> simp <;> grind
    · rw [hb]; apply ext <;> simp <;> grind
    · have := NormEuclidean.norm_mul I x; change norm (I * x) = 1 * norm x at this; omega
    · have := NormEuclidean.norm_mul I y; change norm (I * y) = 1 * norm y at this; omega
  · have hv : v = -I := by
      have h : I * (-I) = 1 := rfl
      exact mul_left_cancel (by decide : I ≠ 0) (by rw [huv, h])
    subst hv
    right; exact ⟨x, y, ha, hb, rfl, rfl⟩
  · have hv : v = I := by
      have h : (-I) * I = 1 := rfl
      exact mul_left_cancel (by decide : (-I) ≠ 0) (by rw [huv, h])
    subst hv
    right
    refine ⟨I * x, I * y, ?_, ?_, ?_, ?_⟩
    · rw [ha]; apply ext <;> simp <;> grind
    · rw [hb]; apply ext <;> simp <;> grind
    · have := NormEuclidean.norm_mul I x; change norm (I * x) = 1 * norm x at this; omega
    · have := NormEuclidean.norm_mul I y; change norm (I * y) = 1 * norm y at this; omega

theorem hilbert_descent_step {x y z : GaussInt}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcop : IsCoprime x y) (hpx : Dvd pi x) (hpy : ¬ Dvd pi y)
    (heq : x ^ 4 + y ^ 4 = z ^ 2) :
    ∃ r s z' : GaussInt, r ≠ 0 ∧ s ≠ 0 ∧ z' ≠ 0 ∧ IsCoprime r s ∧
      r ^ 4 + s ^ 4 = z' ^ 2 ∧ norm r * norm s < norm x * norm y := by
  have hpz : ¬ Dvd pi z := by
    intro hdz
    have hpx4 : Dvd pi (x ^ 4) := dvd_mul_of_dvd_right hpx (x ^ 3)
    have hpz2 : Dvd pi (z ^ 2) := dvd_mul_of_dvd_right hdz (z ^ 1)
    have hpy4 : Dvd pi (y ^ 4) := by
      have hy4 : y ^ 4 = z ^ 2 - x ^ 4 := by
        rw [← heq]; apply ext <;> simp <;> omega
      rw [hy4]; exact dvd_sub hpz2 hpx4
    exact hpy (irreducible_dvd_pow pi_irreducible hpy4)
  rcases hpx with ⟨x1, hx1⟩
  have hx1_ne : x1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx1; exact hx hx1
  have hx4_eq : x ^ 4 = (-four) * x1 ^ 4 := by
    rw [hx1, mul_pow]; apply ext <;> simp <;> grind
  have h4_x4 : Dvd four (x ^ 4) := ⟨(-1) * x1 ^ 4, by
    rw [hx4_eq]; apply ext <;> simp <;> grind⟩
  have h4pi_x4 : Dvd (four * pi) (x ^ 4) := by
    have h1 := odd_pow4_mod_4pi hpy
    rcases odd_sq_mod_4pi hpz with ⟨h2, _, _⟩ | ⟨h2, _, _⟩
    · have hd : x ^ 4 = (z ^ 2 - 1) - (y ^ 4 - 1) := by
        rw [← heq]; apply ext <;> simp <;> omega
      rw [hd]; exact dvd_sub h2 h1
    · exfalso
      have hd : x ^ 4 + two = (z ^ 2 + 1) - (y ^ 4 - 1) := by
        rw [← heq]; apply ext <;> simp <;> omega
      have h4_sum : Dvd four (x ^ 4 + two) := by
        rw [hd]
        exact dvd_sub (dvd_trans (dvd_mul_right four pi) h2) (dvd_trans (dvd_mul_right four pi) h1)
      have h4_two : Dvd four two := by
        have ht : two = (x ^ 4 + two) - x ^ 4 := by apply ext <;> simp <;> omega
        rw [ht]; exact dvd_sub h4_sum h4_x4
      exact not_four_dvd_two h4_two
  have hpi_x1 : Dvd pi x1 := by
    rcases h4pi_x4 with ⟨k, hk⟩
    have h1 : four * (pi * k) = four * ((-1) * x1 ^ 4) := by
      rw [← mul_assoc, ← hk, hx4_eq]; apply ext <;> simp <;> grind
    have h2 : pi * k = (-1) * x1 ^ 4 := mul_left_cancel (by decide : four ≠ 0) h1
    have h3 : Dvd pi (x1 ^ 4) := ⟨(-1) * k, by
      have : (-1 : GaussInt) * ((-1) * x1 ^ 4) = x1 ^ 4 := by apply ext <;> simp
      rw [← this, ← h2]; apply ext <;> simp <;> grind⟩
    exact irreducible_dvd_pow pi_irreducible h3
  have h4_x2 : Dvd four (x ^ 2) := by
    rcases hpi_x1 with ⟨x2, hx2⟩
    refine ⟨(-1) * x2 ^ 2, ?_⟩
    rw [hx1, hx2]; apply ext <;> simp <;> grind
  let A := x ^ 2 + I * y ^ 2
  let B := x ^ 2 - I * y ^ 2
  have hAB : A * B = z ^ 2 := by
    rw [← heq]; apply ext <;> simp [A, B] <;> grind
  have hcopAB : IsCoprime A B := by
    apply isCoprime_of_no_common_divisor
    intro d hdA hdB
    by_cases hd1 : norm d = 1
    · exact hd1
    · exfalso
      have hd0 : d ≠ 0 := by
        intro h0; subst h0; rcases hdA with ⟨c, hc⟩; rw [zero_mul] at hc
        exact pow_ne_zero hz 2 (by rw [← hAB, hc, zero_mul])
      have hd_gt : NormEuclidean.norm d > 1 := by
        have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
      rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
      have hpA : Dvd p A := dvd_trans hpd hdA
      have hpB : Dvd p B := dvd_trans hpd hdB
      have hp2x2 : Dvd p (two * x ^ 2) := by
        have hsum : two * x ^ 2 = A + B := by apply ext <;> simp [A, B] <;> omega
        rw [hsum]; exact dvd_add hpA hpB
      have hp2iy2 : Dvd p ((two * I) * y ^ 2) := by
        have hdiff : (two * I) * y ^ 2 = A - B := by apply ext <;> simp [A, B] <;> omega
        rw [hdiff]; exact dvd_sub hpA hpB
      have hnot_pi : ¬ Dvd p pi := by
        intro hppi
        have hp_norm2 : norm p = 2 := by
          cases pi_irreducible.2 p hppi with
          | inl h1 => have := hp.1; omega
          | inr h2 => exact h2
        rcases hppi with ⟨u, hu⟩
        have hu1 : norm u = 1 := by
          have : 2 = norm p * norm u := by have := norm_mul p u; rw [← hu] at this; exact this
          rw [hp_norm2] at this; omega
        rcases (isUnit_iff_norm_eq_one u).mpr hu1 with ⟨ui, hui⟩
        have hpi_p : Dvd pi p := ⟨ui, by rw [hu, mul_assoc, hui, mul_one]⟩
        have hpi_A : Dvd pi A := dvd_trans hpi_p hpA
        have hpi_x2 : Dvd pi (x ^ 2) := dvd_mul_of_dvd_right ⟨x1, hx1⟩ (x ^ 1)
        have hpi_iy2 : Dvd pi (I * y ^ 2) := by
          have : I * y ^ 2 = A - x ^ 2 := by apply ext <;> simp [A] <;> omega
          rw [this]; exact dvd_sub hpi_A hpi_x2
        have hpi_y2 : Dvd pi (y ^ 2) := by
          have : y ^ 2 = (-I) * (I * y ^ 2) := by apply ext <;> simp
          rw [this]; exact dvd_mul_of_dvd_right hpi_iy2 (-I)
        exact hpy (irreducible_dvd_pow pi_irreducible hpi_y2)
      have hp_not_two : ¬ Dvd p two := by
        intro hpt
        rw [two_eq_neg_I_pi_sq] at hpt
        cases irreducible_dvd_mul hp hpt with
        | inl hpi_negI =>
          rcases hpi_negI with ⟨c, hc⟩
          have : 1 = norm p * norm c := by have := norm_mul p c; rw [← hc] at this; exact this
          have h1 := (nat_mul_eq_one this.symm).1; have hgt : norm p > 1 := hp.1; omega
        | inr hppi2 =>
          cases irreducible_dvd_mul hp hppi2 with
          | inl h => exact hnot_pi h
          | inr h => exact hnot_pi h
      have hpx_p : Dvd p x := by
        cases irreducible_dvd_mul hp hp2x2 with
        | inl h => exact absurd h hp_not_two
        | inr h => exact irreducible_dvd_pow hp h
      have hpy_p : Dvd p y := by
        have hp2i : ¬ Dvd p (two * I) := by
          intro h
          cases irreducible_dvd_mul hp h with
          | inl h2 => exact hp_not_two h2
          | inr hi =>
            rcases hi with ⟨c, hc⟩
            have : 1 = norm p * norm c := by have := norm_mul p c; rw [← hc] at this; exact this
            have h1 := (nat_mul_eq_one this.symm).1; have hgt : norm p > 1 := hp.1; omega
        cases irreducible_dvd_mul hp hp2iy2 with
        | inl h => exact absurd h hp2i
        | inr h => exact irreducible_dvd_pow hp h
      rcases hcop with ⟨u, v, huv⟩
      have hp1 : Dvd p 1 := by
        rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpx_p u) (dvd_mul_of_dvd_right hpy_p v)
      rcases hp1 with ⟨w, hw⟩
      have : 1 = norm p * norm w := by have := norm_mul p w; rw [← hw] at this; exact this
      have h1 := (nat_mul_eq_one this.symm).1; have hgt : norm p > 1 := hp.1; omega
  have hA_ne : A ≠ 0 := fun h0 => pow_ne_zero hz 2 (by rw [← hAB, h0, zero_mul])
  rcases coprime_mul_eq_pow (k := 2) (by omega) hA_ne hcopAB hAB with ⟨u, v, a0, b0, huv, hAu, hBv⟩
  rcases normalize_unit_sq huv hAu hBv with ⟨a, b, hAa, hBb, _, _⟩ | ⟨a, b, hAa, hBb, _, _⟩
  · exfalso
    have hpa : ¬ Dvd pi a := by
      intro hd
      have hpi_A : Dvd pi A := by rw [hAa]; exact dvd_mul_of_dvd_right hd (a ^ 1)
      exact hpz (irreducible_dvd_pow pi_irreducible (by rw [← hAB]; exact dvd_mul_of_dvd_left hpi_A B))
    have h4_A : Dvd four (a ^ 2 - I * y ^ 2) := by
      have : a ^ 2 - I * y ^ 2 = x ^ 2 := by rw [← hAa]; apply ext <;> simp [A] <;> omega
      rw [this]; exact h4_x2
    have h_mod4 : ∀ w : GaussInt, ¬ Dvd pi w → Dvd four (w ^ 2 - 1) ∨ Dvd four (w ^ 2 + 1) := by
      intro w hw
      rcases odd_sq_mod_4pi hw with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact Or.inl (dvd_trans (dvd_mul_right four pi) h)
      · exact Or.inr (dvd_trans (dvd_mul_right four pi) h)
    have hnot4 : ∀ s1 s2 : GaussInt, (s1 = 1 ∨ s1 = -1) → (s2 = I ∨ s2 = -I) → ¬ Dvd four (s1 - s2) := by
      rintro s1 s2 (rfl | rfl) (rfl | rfl) ⟨k, hk⟩ <;> (have := congrArg GaussInt.re hk; simp at this; omega)
    rcases h_mod4 a hpa with ha4 | ha4 <;> rcases h_mod4 y hpy with hy4 | hy4
    · have : Dvd four ((1 : GaussInt) - I) := by
        have h : (1 : GaussInt) - I = (a ^ 2 - I * y ^ 2) - (a ^ 2 - 1) + I * (y ^ 2 - 1) := by
          apply ext <;> simp <;> omega
        rw [h]; exact dvd_add (dvd_sub h4_A ha4) (dvd_mul_of_dvd_right hy4 I)
      exact hnot4 1 I (Or.inl rfl) (Or.inl rfl) this
    · have : Dvd four ((1 : GaussInt) - (-I)) := by
        have h : (1 : GaussInt) - (-I) = (a ^ 2 - I * y ^ 2) - (a ^ 2 - 1) + I * (y ^ 2 + 1) := by
          apply ext <;> simp <;> omega
        rw [h]; exact dvd_add (dvd_sub h4_A ha4) (dvd_mul_of_dvd_right hy4 I)
      exact hnot4 1 (-I) (Or.inl rfl) (Or.inr rfl) this
    · have : Dvd four ((-1 : GaussInt) - I) := by
        have h : (-1 : GaussInt) - I = (a ^ 2 - I * y ^ 2) - (a ^ 2 + 1) + I * (y ^ 2 - 1) := by
          apply ext <;> simp <;> omega
        rw [h]; exact dvd_add (dvd_sub h4_A ha4) (dvd_mul_of_dvd_right hy4 I)
      exact hnot4 (-1) I (Or.inr rfl) (Or.inl rfl) this
    · have : Dvd four ((-1 : GaussInt) - (-I)) := by
        have h : (-1 : GaussInt) - (-I) = (a ^ 2 - I * y ^ 2) - (a ^ 2 + 1) + I * (y ^ 2 + 1) := by
          apply ext <;> simp <;> omega
        rw [h]; exact dvd_add (dvd_sub h4_A ha4) (dvd_mul_of_dvd_right hy4 I)
      exact hnot4 (-1) (-I) (Or.inr rfl) (Or.inr rfl) this
  · have ha2_add_b2 : a ^ 2 + b ^ 2 = two * y ^ 2 := by
      have h1 : I * (a ^ 2 + b ^ 2) = I * (two * y ^ 2) := by
        have hdiff : A - B = I * (a ^ 2 + b ^ 2) := by
          rw [hAa, hBb]; apply ext <;> simp <;> omega
        rw [← hdiff]; apply ext <;> simp [A, B] <;> omega
      exact mul_left_cancel (by decide : I ≠ 0) h1
    have ha2_sub_b2 : a ^ 2 - b ^ 2 = four * x1 ^ 2 := by
      have h1 : I * (a ^ 2 - b ^ 2) = I * (four * x1 ^ 2) := by
        have hsum : A + B = I * (a ^ 2 - b ^ 2) := by
          rw [hAa, hBb]; apply ext <;> simp <;> omega
        rw [← hsum]; dsimp only [A, B]; rw [hx1]; apply ext <;> simp <;> grind
      exact mul_left_cancel (by decide : I ≠ 0) h1
    have hpa : ¬ Dvd pi a := by
      intro hd
      have hpi_A : Dvd pi A := by rw [hAa]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd (a ^ 1)) I
      exact hpz (irreducible_dvd_pow pi_irreducible (by rw [← hAB]; exact dvd_mul_of_dvd_left hpi_A B))
    have hpb : ¬ Dvd pi b := by
      intro hd
      have hpi_B : Dvd pi B := by rw [hBb]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd (b ^ 1)) (-I)
      exact hpz (irreducible_dvd_pow pi_irreducible (by rw [← hAB]; exact dvd_mul_of_dvd_right hpi_B A))
    have hcop_ab : IsCoprime a b := by
      have h1 : IsCoprime (I * a ^ 2) ((-I) * b ^ 2) := by rw [← hAa, ← hBb]; exact hcopAB
      have h2 : IsCoprime a ((-I) * b ^ 2) :=
        isCoprime_of_dvd_left ⟨I * a, by apply ext <;> simp <;> grind⟩ h1
      exact isCoprime_symm (isCoprime_of_dvd_left ⟨(-I) * b, by apply ext <;> simp <;> grind⟩ (isCoprime_symm h2))
    have hab_mod2 : a.re % 2 = b.re % 2 ∧ a.im % 2 = b.im % 2 := by
      rcases odd_sq_mod_4pi hpa with ⟨ha1, har, hai⟩ | ⟨ha1, har, hai⟩ <;>
      rcases odd_sq_mod_4pi hpb with ⟨hb1, hbr, hbi⟩ | ⟨hb1, hbr, hbi⟩
      · exact ⟨by omega, by omega⟩
      · exfalso
        have h4_2y2 : Dvd four (two * y ^ 2) := by
          rw [← ha2_add_b2]
          have : a ^ 2 + b ^ 2 = (a ^ 2 - 1) + (b ^ 2 + 1) := by apply ext <;> simp <;> omega
          rw [this]; exact dvd_add (dvd_trans (dvd_mul_right four pi) ha1) (dvd_trans (dvd_mul_right four pi) hb1)
        rcases h4_2y2 with ⟨k, hk⟩
        have h2_y2 : Dvd two (y ^ 2) := ⟨k, mul_left_cancel (by decide : two ≠ 0) (by rw [hk]; apply ext <;> simp <;> omega)⟩
        exact hpy (irreducible_dvd_pow pi_irreducible (dvd_trans (⟨⟨1, -1⟩, rfl⟩ : Dvd pi two) h2_y2))
      · exfalso
        have h4_2y2 : Dvd four (two * y ^ 2) := by
          rw [← ha2_add_b2]
          have : a ^ 2 + b ^ 2 = (a ^ 2 + 1) + (b ^ 2 - 1) := by apply ext <;> simp <;> omega
          rw [this]; exact dvd_add (dvd_trans (dvd_mul_right four pi) ha1) (dvd_trans (dvd_mul_right four pi) hb1)
        rcases h4_2y2 with ⟨k, hk⟩
        have h2_y2 : Dvd two (y ^ 2) := ⟨k, mul_left_cancel (by decide : two ≠ 0) (by rw [hk]; apply ext <;> simp <;> omega)⟩
        exact hpy (irreducible_dvd_pow pi_irreducible (dvd_trans (⟨⟨1, -1⟩, rfl⟩ : Dvd pi two) h2_y2))
      · exact ⟨by omega, by omega⟩
    let c : GaussInt := ⟨(a.re + b.re) / 2, (a.im + b.im) / 2⟩
    let d : GaussInt := ⟨(a.re - b.re) / 2, (a.im - b.im) / 2⟩
    have ha_cd : a = c + d := by apply ext <;> simp [c, d] <;> omega
    have hb_cd : b = c - d := by apply ext <;> simp [c, d] <;> omega
    have hcop_cd : IsCoprime c d := by
      rcases hcop_ab with ⟨u, v, huv⟩
      refine ⟨u + v, u - v, ?_⟩
      rw [ha_cd, hb_cd] at huv; rw [← huv]; apply ext <;> simp <;> grind
    have hcd_sq : c ^ 2 + d ^ 2 = y ^ 2 := by
      have h2 : two * (c ^ 2 + d ^ 2) = two * y ^ 2 := by
        rw [← ha2_add_b2, ha_cd, hb_cd]; apply ext <;> simp <;> grind
      exact mul_left_cancel (by decide : two ≠ 0) h2
    have hcd_mul : c * d = x1 ^ 2 := by
      have h4 : four * (c * d) = four * x1 ^ 2 := by
        rw [← ha2_sub_b2, ha_cd, hb_cd]; apply ext <;> simp <;> grind
      exact mul_left_cancel (by decide : four ≠ 0) h4
    have hc_ne : c ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hcd_mul; exact pow_ne_zero hx1_ne 2 hcd_mul.symm
    rcases coprime_mul_eq_pow (k := 2) (by omega) hc_ne hcop_cd hcd_mul with ⟨u2, v2, r0, s0, huv2, hc_u, hd_v⟩
    have hrs0_norm : norm r0 * norm s0 = norm x1 := by
      have hprod : (r0 * s0) ^ 2 = x1 ^ 2 := by
        rw [mul_pow, ← hcd_mul, hc_u, hd_v]
        have : u2 * r0 ^ 2 * (v2 * s0 ^ 2) = (u2 * v2) * (r0 ^ 2 * s0 ^ 2) := by
          rw [mul_assoc, ← mul_assoc (r0 ^ 2) v2, mul_comm (r0 ^ 2) v2, mul_assoc v2, ← mul_assoc]
        rw [this, huv2, one_mul]
      have hn : (norm r0 * norm s0) * (norm r0 * norm s0) = norm x1 * norm x1 := by
        have h1 : norm ((r0 * s0) ^ 2) = norm (x1 ^ 2) := congrArg norm hprod
        have h2 : norm ((r0 * s0) ^ 2) = (norm r0 * norm s0) ^ 2 := by
          change NormEuclidean.norm ((r0 * s0) ^ 2) = _
          rw [NormEuclidean.norm_pow, NormEuclidean.norm_mul]; rfl
        have h3 : norm (x1 ^ 2) = norm x1 ^ 2 := NormEuclidean.norm_pow x1 2
        rw [h2, h3] at h1
        have hp1 : (norm r0 * norm s0) ^ 2 = (norm r0 * norm s0) * (norm r0 * norm s0) := by
          simp [Nat.pow_succ]
        have hp2 : norm x1 ^ 2 = norm x1 * norm x1 := by simp [Nat.pow_succ]
        omega
      by_cases hlt : norm r0 * norm s0 < norm x1
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · by_cases hgt : norm x1 < norm r0 * norm s0
        · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
        · omega
    have hnorm_lt : norm x1 < norm x * norm y := by
      have hnx : norm x = 2 * norm x1 := by
        have := NormEuclidean.norm_mul pi x1; rw [← hx1] at this; exact this
      have hnx1_pos : norm x1 ≥ 1 := by have : norm x1 ≠ 0 := fun h0 => hx1_ne ((norm_eq_zero x1).mp h0); omega
      have hny_pos : norm y ≥ 1 := by have : norm y ≠ 0 := fun h0 => hy ((norm_eq_zero y).mp h0); omega
      have : norm x * 1 ≤ norm x * norm y := Nat.mul_le_mul_left (norm x) hny_pos
      omega
    rcases normalize_unit_sq huv2 hc_u hd_v with ⟨r, s, hcr, hds, hnr, hns⟩ | ⟨r, s, hcr, hds, hnr, hns⟩
    · have hr_ne : r ≠ 0 := fun h0 => by rw [h0] at hcr; exact hc_ne (by rw [hcr]; rfl)
      have hs_ne : s ≠ 0 := fun h0 => by
        rw [h0] at hds; have hd0 : d = 0 := by rw [hds]; rfl
        rw [hd0, mul_zero] at hcd_mul; exact pow_ne_zero hx1_ne 2 hcd_mul.symm
      have hcop_rs : IsCoprime r s := by
        rw [hcr, hds] at hcop_cd
        have h1 : IsCoprime r (s ^ 2) := isCoprime_of_dvd_left ⟨r, by apply ext <;> simp <;> grind⟩ hcop_cd
        exact isCoprime_symm (isCoprime_of_dvd_left ⟨s, by apply ext <;> simp <;> grind⟩ (isCoprime_symm h1))
      refine ⟨r, s, y, hr_ne, hs_ne, hy, hcop_rs, ?_, by rw [hnr, hns, hrs0_norm]; exact hnorm_lt⟩
      rw [← hcd_sq, hcr, hds]; apply ext <;> simp <;> grind
    · have hr_ne : r ≠ 0 := fun h0 => by rw [h0] at hcr; exact hc_ne (by rw [hcr]; rfl)
      have hs_ne : s ≠ 0 := fun h0 => by
        rw [h0] at hds; have hd0 : d = 0 := by rw [hds]; rfl
        rw [hd0, mul_zero] at hcd_mul; exact pow_ne_zero hx1_ne 2 hcd_mul.symm
      have hcop_rs : IsCoprime r s := by
        rw [hcr, hds] at hcop_cd
        have h1 : IsCoprime r ((-I) * s ^ 2) :=
          isCoprime_of_dvd_left ⟨I * r, by apply ext <;> simp <;> grind⟩ hcop_cd
        exact isCoprime_symm (isCoprime_of_dvd_left ⟨(-I) * s, by apply ext <;> simp <;> grind⟩ (isCoprime_symm h1))
      have hiy_ne : I * y ≠ 0 := fun h0 => by
        cases mul_eq_zero h0 with | inl h => exact absurd h (by decide) | inr h => exact hy h
      refine ⟨r, s, I * y, hr_ne, hs_ne, hiy_ne, hcop_rs, ?_, by rw [hnr, hns, hrs0_norm]; exact hnorm_lt⟩
      have hneg : -((r ^ 4 + s ^ 4 : GaussInt)) = y ^ 2 := by
        rw [← hcd_sq, hcr, hds]; apply ext <;> simp <;> grind
      have hpos_eq : (r ^ 4 + s ^ 4 : GaussInt) = -(y ^ 2) := by
        have := congrArg Neg.neg hneg; rw [neg_neg] at this; exact this
      rw [hpos_eq]; apply ext <;> simp <;> grind

theorem hilbert_fourth_coprime_aux :
    ∀ (N : Nat) (x y z : GaussInt), norm x * norm y ≤ N →
      x ≠ 0 → y ≠ 0 → z ≠ 0 → IsCoprime x y → x ^ 4 + y ^ 4 ≠ z ^ 2
  | 0, x, y, _, hN, hx, hy, _, _, _ => by
    have hnx : norm x ≥ 1 := by have : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero x).mp h0); omega
    have hny : norm y ≥ 1 := by have : norm y ≠ 0 := fun h0 => hy ((norm_eq_zero y).mp h0); omega
    have : norm x * norm y ≥ 1 := Nat.mul_le_mul hnx hny
    omega
  | N + 1, x, y, z, hN, hx, hy, hz, hcop, heq => by
    by_cases hpx : Dvd pi x
    · have hpy : ¬ Dvd pi y := by
        intro hdy
        rcases hcop with ⟨u, v, huv⟩
        have hp1 : Dvd pi 1 := by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpx u) (dvd_mul_of_dvd_right hdy v)
        rcases hp1 with ⟨w, hw⟩
        have : 1 = 2 * norm w := by have := norm_mul pi w; rw [← hw] at this; exact this
        omega
      rcases hilbert_descent_step hx hy hz hcop hpx hpy heq with
        ⟨r, s, z', hr, hs, hz', hcop', heq', hlt⟩
      exact hilbert_fourth_coprime_aux N r s z' (by omega) hr hs hz' hcop' heq'
    · by_cases hpy : Dvd pi y
      · have heq' : y ^ 4 + x ^ 4 = z ^ 2 := by rw [add_comm, heq]
        rcases hilbert_descent_step hy hx hz (isCoprime_symm hcop) hpy hpx heq' with
          ⟨r, s, z', hr, hs, hz', hcop', heq'', hlt⟩
        have hN' : norm y * norm x ≤ N + 1 := by rw [Nat.mul_comm]; exact hN
        exact hilbert_fourth_coprime_aux N r s z' (by omega) hr hs hz' hcop' heq''
      · have h4x : Dvd four (x ^ 4 - 1) := dvd_trans (dvd_mul_right four pi) (odd_pow4_mod_4pi hpx)
        have h4y : Dvd four (y ^ 4 - 1) := dvd_trans (dvd_mul_right four pi) (odd_pow4_mod_4pi hpy)
        have h4z : Dvd four (z ^ 2 - two) := by
          have : z ^ 2 - two = (x ^ 4 - 1) + (y ^ 4 - 1) := by rw [← heq]; apply ext <;> simp <;> omega
          rw [this]; exact dvd_add h4x h4y
        exact sq_ne_two_mod_four z h4z

/-- Hilbert's Theorem (1897): `x^4 + y^4 = z^2` has NO nonzero solutions in `Z[i]`. -/
theorem hilbert_fourth_sq (x y z : GaussInt) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  intro heq
  rcases reduce_coprime (a := x) (b := y) hx with ⟨g, x', y', hg, hx', hy', hcop⟩
  have hx'_ne : x' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx'; exact hx hx'
  have hy'_ne : y' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy'; exact hy hy'
  have hg2_z : Dvd (g ^ 2) z := by
    have h4 : Dvd (g ^ 4) (z ^ 2) := ⟨x' ^ 4 + y' ^ 4, by
      rw [← heq, hx', hy', mul_pow, mul_pow, left_distrib]⟩
    have sq_dvd_sq : ∀ (M : Nat) (d c : GaussInt), norm d ≤ M → Dvd (d ^ 2) (c ^ 2) → Dvd d c := by
      intro M; induction M with
      | zero =>
        intro d c hM h
        have hd0 : d = 0 := (norm_eq_zero d).mp (Nat.eq_zero_of_le_zero hM)
        subst hd0; rcases h with ⟨k, hk⟩
        have hc2 : c ^ 2 = 0 := by rw [hk]; apply ext <;> simp
        have hc0 : c = 0 := by
          have : c * c = 0 := by rw [← hc2]; apply ext <;> simp
          cases mul_eq_zero this with | inl h0 => exact h0 | inr h0 => exact h0
        rw [hc0]; exact dvd_refl 0
      | succ M ih =>
        intro d c hM h
        by_cases hd0 : d = 0
        · subst hd0; rcases h with ⟨k, hk⟩
          have hc2 : c ^ 2 = 0 := by rw [hk]; apply ext <;> simp
          have hc0 : c = 0 := by
            have : c * c = 0 := by rw [← hc2]; apply ext <;> simp
            cases mul_eq_zero this with | inl h0 => exact h0 | inr h0 => exact h0
          rw [hc0]; exact dvd_refl 0
        · by_cases hd1 : norm d = 1
          · rcases (isUnit_iff_norm_eq_one d).mpr hd1 with ⟨di, hdi⟩
            exact ⟨di * c, by rw [← mul_assoc, hdi, one_mul]⟩
          · have hd_gt : NormEuclidean.norm d > 1 := by
              have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
            rcases exists_irreducible_dvd hd_gt with ⟨p, hp, ⟨d', hd'⟩⟩
            have hp_ne : p ≠ 0 := fun h0 => by have := hp.1; rw [h0, norm_zero] at this; omega
            have hpc2 : Dvd p (c ^ 2) := by
              rcases h with ⟨k, hk⟩
              refine ⟨p * (d' ^ 2 * k), ?_⟩
              rw [hk, hd', mul_pow, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, mul_assoc]
            rcases irreducible_dvd_pow hp hpc2 with ⟨c', hc'⟩
            have h' : Dvd (d' ^ 2) (c' ^ 2) := by
              rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩
              have hmul : p ^ 2 * c' ^ 2 = p ^ 2 * (d' ^ 2 * k) := by
                rw [← mul_pow, ← hc', hk, hd', mul_pow, mul_assoc]
              exact mul_left_cancel (pow_ne_zero hp_ne 2) hmul
            have hd'_lt : norm d' < norm d := by
              have hm : norm d = norm p * norm d' := by rw [hd']; exact NormEuclidean.norm_mul p d'
              have hd'_ne : d' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd'; exact hd0 hd'
              have hd'_pos : norm d' ≥ 1 := by have : norm d' ≠ 0 := fun h0 => hd'_ne ((norm_eq_zero d').mp h0); omega
              have hp2 : norm p ≥ 2 := hp.1
              have : 2 * norm d' ≤ norm p * norm d' := Nat.mul_le_mul_right _ hp2
              omega
            rcases ih d' c' (by omega) h' with ⟨q, hq⟩
            exact ⟨q, by rw [hc', hq, hd', mul_assoc]⟩
    have h4' : Dvd ((g ^ 2) ^ 2) (z ^ 2) := by
      have : (g ^ 2) ^ 2 = g ^ 4 := by apply ext <;> simp <;> grind
      rw [this]; exact h4
    exact sq_dvd_sq (norm (g ^ 2)) (g ^ 2) z (Nat.le_refl _) h4'
  rcases hg2_z with ⟨z', hz'⟩
  have hz'_ne : z' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hz'; exact hz hz'
  have heq' : x' ^ 4 + y' ^ 4 = z' ^ 2 := by
    have hmul : g ^ 4 * (x' ^ 4 + y' ^ 4) = g ^ 4 * z' ^ 2 := by
      rw [left_distrib, ← mul_pow, ← mul_pow, ← hx', ← hy', heq, hz', mul_pow]
      have : (g ^ 2) ^ 2 = g ^ 4 := by apply ext <;> simp <;> grind
      rw [this]
    exact mul_left_cancel (pow_ne_zero hg 4) hmul
  exact hilbert_fourth_coprime_aux (norm x' * norm y') x' y' z' (Nat.le_refl _) hx'_ne hy'_ne hz'_ne hcop heq'

/-- Fermat's Last Theorem for n = 4 over Z[i] (hence Q(i)). -/
theorem flt_four_gaussian (x y z : GaussInt) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 + y ^ 4 ≠ z ^ 4 := by
  intro heq
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero hz 2
  have h4 : z ^ 4 = (z ^ 2) ^ 2 := by apply ext <;> simp <;> grind
  rw [h4] at heq
  exact hilbert_fourth_sq x y (z ^ 2) hx hy hz2 heq

end GaussInt

-- ============================================================================
-- PART 2: FERMAT'S CLASSICAL THEOREMS OVER Z (a^4 ± b^4 = c^2)
-- ============================================================================

theorem fermat_fourth_sum_int (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * a * a * a + b * b * b * b ≠ c * c := by
  intro heq
  apply GaussInt.hilbert_fourth_sq ⟨a, 0⟩ ⟨b, 0⟩ ⟨c, 0⟩
    (fun h => ha (congrArg GaussInt.re h))
    (fun h => hb (congrArg GaussInt.re h))
    (fun h => hc (congrArg GaussInt.re h))
  apply GaussInt.ext <;> simp <;> grind

theorem int_coprime_sq_pos {a b c : Int} (ha : a > 0) (hb : b > 0)
    (hcop : IsCoprime a b) (heq : a * b = c * c) :
    ∃ x y : Int, x > 0 ∧ y > 0 ∧ IsCoprime x y ∧ a = x * x ∧ b = y * y := by
  have heq' : a * b = NormEuclidean.npow c 2 := by
    change a * b = ((1 : Int) * c) * c; grind
  rcases coprime_mul_eq_pow (R := Int) (k := 2) (by omega) (by omega) hcop heq' with ⟨u, v, x, y, huv, hax, hby⟩
  have hu : u = 1 ∨ u = -1 := by
    have := (isUnit_iff_norm_eq_one u).mp ⟨v, huv⟩
    change u.natAbs = 1 at this; omega
  have hax' : a = u * (x * x) := by rw [hax]; change u * ((1 * x) * x) = _; grind
  have hby' : b = v * (y * y) := by rw [hby]; change v * ((1 * y) * y) = _; grind
  have hx2 : 0 ≤ x * x := sq_nonneg x
  rcases hu with rfl | rfl
  · have hv : v = 1 := by omega
    subst hv
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0] at hax'; omega
    have hy_ne : y ≠ 0 := fun h0 => by rw [h0] at hby'; omega
    let x' : Int := x.natAbs
    let y' : Int := y.natAbs
    have hx'_sq : x' * x' = x * x := (sq_eq_natAbs_sq x).symm
    have hy'_sq : y' * y' = y * y := (sq_eq_natAbs_sq y).symm
    have hcop_xy : IsCoprime x' y' := by
      have h1 : IsCoprime (x' * x') (y' * y') := by rw [hx'_sq, hy'_sq]; grind
      have h2 : IsCoprime x' (y' * y') := isCoprime_of_dvd_left ⟨x', rfl⟩ h1
      exact isCoprime_symm (isCoprime_of_dvd_left ⟨y', rfl⟩ (isCoprime_symm h2))
    exact ⟨x', y', by omega, by omega, hcop_xy, by omega, by omega⟩
  · omega

theorem fermat_fourth_diff_coprime_aux :
    ∀ (N : Nat) (a b c : Int), a.natAbs ≤ N → a > 0 → b > 0 → c > 0 →
      IsCoprime a b → a * a * a * a - b * b * b * b ≠ c * c
  | 0, a, _, _, hN, ha, _, _, _, _ => by omega
  | N + 1, a, b, c, hN, ha, hb, hc, hcop, heq => by
    have hab_gt : a > b := Classical.byContradiction fun hle => by
      have h1 : a ≤ b := by omega
      have h2 : a * a ≤ b * b := Int.mul_le_mul h1 h1 (by omega) (by omega)
      have h4 : (a * a) * (a * a) ≤ (b * b) * (b * b) := Int.mul_le_mul h2 h2 (sq_nonneg a) (sq_nonneg b)
      have hc2 : 1 ≤ c * c := Int.mul_le_mul (by omega : 1 ≤ c) (by omega : 1 ≤ c) (by omega) (by omega)
      grind
    have ha_odd : a % 2 = 1 := by
      by_cases ha2 : a % 2 = 0
      · exfalso
        have hb_odd : b % 2 = 1 := by
          by_cases hb2 : b % 2 = 0
          · rcases hcop with ⟨u, v, huv⟩
            have h1 : a = 2 * (a / 2) := by omega
            have h2 : b = 2 * (b / 2) := by omega
            rw [h1, h2] at huv; grind
          · omega
        have h1 : a = 2 * (a / 2) := by omega
        have h2 : b = 2 * (b / 2) + 1 := by omega
        have h3 : c = 2 * (c / 2) + (c % 2) := by omega
        have hc_mod : c % 2 = 0 ∨ c % 2 = 1 := by omega
        rcases hc_mod with hm | hm <;> (rw [h1, h2, h3, hm] at heq; grind)
      · omega
    have hfac : (a * a - b * b) * (a * a + b * b) = c * c := by grind
    have hdiff_pos : a * a - b * b > 0 := by
      have h1 : b + 1 ≤ a := by omega
      have h2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
      grind
    have hsum_pos : a * a + b * b > 0 := by
      have h1 := sq_nonneg a; have h2 := sq_nonneg b; omega
    by_cases hb_odd : b % 2 = 1
    · have hc_even : c % 2 = 0 := by
        have h1 : a = 2 * (a / 2) + 1 := by omega
        have h2 : b = 2 * (b / 2) + 1 := by omega
        have h3 : c = 2 * (c / 2) + (c % 2) := by omega
        by_cases hm : c % 2 = 1
        · rw [h1, h2, h3, hm] at heq; grind
        · omega
      let U := (a * a + b * b) / 2
      let V := (a * a - b * b) / 2
      have hU2 : 2 * U = a * a + b * b := by
        have h1 : a = 2 * (a / 2) + 1 := by omega
        have h2 : b = 2 * (b / 2) + 1 := by omega
        show 2 * ((a * a + b * b) / 2) = a * a + b * b; rw [h1, h2]; grind
      have hV2 : 2 * V = a * a - b * b := by
        have h1 : a = 2 * (a / 2) + 1 := by omega
        have h2 : b = 2 * (b / 2) + 1 := by omega
        show 2 * ((a * a - b * b) / 2) = a * a - b * b; rw [h1, h2]; grind
      have hUV_sq : U * V = (c / 2) * (c / 2) := by
        have : 4 * (U * V) = 4 * ((c / 2) * (c / 2)) := by
          have hc2 : c = 2 * (c / 2) := by omega
          grind
        omega
      have hcop_UV : IsCoprime U V := by
        have hcop_sq : IsCoprime (a * a) (b * b) := by
          have h1 : IsCoprime (a * a) b := isCoprime_mul_left hcop hcop
          exact isCoprime_symm (isCoprime_mul_left (isCoprime_symm h1) (isCoprime_symm h1))
        rcases hcop_sq with ⟨x1, y1, hxy⟩
        refine ⟨x1 + y1, x1 - y1, ?_⟩
        have hUV1 : U + V = a * a := by omega
        have hUV2 : U - V = b * b := by omega
        grind
      rcases int_coprime_sq_pos (by omega : U > 0) (by omega : V > 0) hcop_UV hUV_sq with
        ⟨r, s, hr, hs, hcop_rs, hUr, hVs⟩
      have heq' : r * r * r * r - s * s * s * s = (a * b) * (a * b) := by
        have h1 : r * r + s * s = a * a := by omega
        have h2 : r * r - s * s = b * b := by omega
        grind
      have hr_lt : r < a := Classical.byContradiction fun hge => by
        have h1 : a ≤ r := by omega
        have h2 : a * a ≤ r * r := Int.mul_le_mul h1 h1 (by omega) (by omega)
        have h3 : 1 ≤ s * s := Int.mul_le_mul (by omega : 1 ≤ s) (by omega : 1 ≤ s) (by omega) (by omega)
        omega
      exact fermat_fourth_diff_coprime_aux N r s (a * b) (by omega) hr hs (Int.mul_pos ha hb) hcop_rs heq'
    · have hb_even : b % 2 = 0 := by omega
      have hcop_ds : IsCoprime (a * a - b * b) (a * a + b * b) := by
        apply isCoprime_of_no_common_divisor
        intro d hd1 hd2
        by_cases h1 : d.natAbs = 1
        · exact h1
        · exfalso
          have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hd2 with ⟨k, hk⟩; omega
          rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, hpd⟩
          have hp1 : Dvd p (a * a - b * b) := dvd_trans hpd hd1
          have hp2 : Dvd p (a * a + b * b) := dvd_trans hpd hd2
          have hp_2a2 : Dvd p (2 * (a * a)) := by
            have : 2 * (a * a) = (a * a - b * b) + (a * a + b * b) := by omega
            rw [this]; exact dvd_add hp1 hp2
          have hp_2b2 : Dvd p (2 * (b * b)) := by
            have : 2 * (b * b) = (a * a + b * b) - (a * a - b * b) := by omega
            rw [this]; exact dvd_sub hp2 hp1
          have hp_not_2 : ¬ Dvd p (2 : Int) := by
            rintro ⟨k, hk⟩
            have hpn : p.natAbs = 2 := by
              have hm : (2 : Nat) = p.natAbs * k.natAbs := by
                have := congrArg Int.natAbs hk; rw [Int.natAbs_mul] at this; exact this
              have hp1' : p.natAbs > 1 := hp.1
              have hk0 : k.natAbs ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
              have : p.natAbs * 1 ≤ p.natAbs * k.natAbs := Nat.mul_le_mul_left _ (by omega)
              omega
            rcases hp2 with ⟨m, hm⟩
            have h2_div : (a * a + b * b) % 2 = 0 := by
              have : p = 2 ∨ p = -2 := by omega
              rcases this with rfl | rfl <;> omega
            have h1' : a = 2 * (a / 2) + 1 := by omega
            have h2' : b = 2 * (b / 2) := by omega
            rw [h1', h2'] at h2_div; grind
          have hpa : Dvd p a := by
            cases irreducible_dvd_mul hp hp_2a2 with
            | inl h => exact absurd h hp_not_2
            | inr h => cases irreducible_dvd_mul hp h with | inl h1 => exact h1 | inr h1 => exact h1
          have hpb : Dvd p b := by
            cases irreducible_dvd_mul hp hp_2b2 with
            | inl h => exact absurd h hp_not_2
            | inr h => cases irreducible_dvd_mul hp h with | inl h1 => exact h1 | inr h1 => exact h1
          rcases hcop with ⟨u, v, huv⟩
          have hp_one : Dvd p 1 := by
            rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v)
          rcases hp_one with ⟨w, hw⟩
          have : (1 : Nat) = p.natAbs * w.natAbs := by
            have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
          have h1 := (nat_mul_eq_one this.symm).1; have hp1' : p.natAbs > 1 := hp.1; omega
      rcases int_coprime_sq_pos hdiff_pos hsum_pos hcop_ds hfac with
        ⟨u, v, hu, hv, hcop_uv, hdu, hsv⟩
      have hv_gt_u : v > u := Classical.byContradiction fun hle => by
        have h1 : v ≤ u := by omega
        have h2 : v * v ≤ u * u := Int.mul_le_mul h1 h1 (by omega) (by omega)
        have hb2 : 1 ≤ b * b := Int.mul_le_mul (by omega : 1 ≤ b) (by omega : 1 ≤ b) (by omega) (by omega)
        omega
      have hu_odd : u % 2 = 1 := by
        by_cases h2 : u % 2 = 0
        · exfalso
          have : u = 2 * (u / 2) := by omega
          have h1' : a = 2 * (a / 2) + 1 := by omega
          have h2' : b = 2 * (b / 2) := by omega
          rw [this, h1', h2'] at hdu; grind
        · omega
      have hv_odd : v % 2 = 1 := by
        by_cases h2 : v % 2 = 0
        · exfalso
          have : v = 2 * (v / 2) := by omega
          have h1' : a = 2 * (a / 2) + 1 := by omega
          have h2' : b = 2 * (b / 2) := by omega
          rw [this, h1', h2'] at hsv; grind
        · omega
      let r := (v + u) / 2
      let s := (v - u) / 2
      have hv_rs : v = r + s := by omega
      have hu_rs : u = r - s := by omega
      have hr_pos : r > 0 := by omega
      have hs_pos : s > 0 := by omega
      have hcop_rs : IsCoprime r s := by
        rcases hcop_uv with ⟨x1, y1, hxy⟩
        refine ⟨y1 + x1, y1 - x1, ?_⟩
        rw [hv_rs, hu_rs] at hxy; grind
      have hrs_a2 : r * r + s * s = a * a := by
        have : 2 * (r * r + s * s) = 2 * (a * a) := by
          have : v * v + u * u = 2 * (a * a) := by omega
          rw [hv_rs, hu_rs] at this; grind
        omega
      have hrs_b2 : 2 * (r * s) = b * b := by
        have : 2 * (2 * (r * s)) = 2 * (b * b) := by
          have : v * v - u * u = 2 * (b * b) := by omega
          rw [hv_rs, hu_rs] at this; grind
        omega
      have hrs_even : r % 2 = 0 ∨ s % 2 = 0 := by
        have hb2 : b = 2 * (b / 2) := by omega
        rw [hb2] at hrs_b2
        by_cases hr2 : r % 2 = 0
        · exact Or.inl hr2
        · by_cases hs2 : s % 2 = 0
          · exact Or.inr hs2
          · exfalso
            have hr1 : r = 2 * (r / 2) + 1 := by omega
            have hs1 : s = 2 * (s / 2) + 1 := by omega
            rw [hr1, hs1] at hrs_b2; grind
      have finish_PQ : ∀ P Q : Int, P > 0 → Q > 0 → IsCoprime P Q → P % 2 = 0 →
          2 * (P * Q) = b * b → P * P + Q * Q = a * a → False := by
        intro P Q hP hQ hcopPQ hPeven h2PQ hPQa
        have hQodd : Q % 2 = 1 := by
          by_cases h2 : Q % 2 = 0
          · rcases hcopPQ with ⟨x1, y1, hxy⟩
            have h1 : P = 2 * (P / 2) := by omega
            have h2' : Q = 2 * (Q / 2) := by omega
            rw [h1, h2'] at hxy; grind
          · omega
        let P' := P / 2
        have hP2 : P = 2 * P' := by omega
        have hP'Q : P' * Q = (b / 2) * (b / 2) := by
          have hb2 : b = 2 * (b / 2) := by omega
          rw [hP2, hb2] at h2PQ; grind
        have hcop_P'Q : IsCoprime P' Q := isCoprime_of_dvd_left ⟨2, by omega⟩ hcopPQ
        rcases int_coprime_sq_pos (by omega : P' > 0) hQ hcop_P'Q hP'Q with
          ⟨p, q, hp, hq, hcop_pq, hP'p, hQq⟩
        have ha_gt_q2 : a > q * q := Classical.byContradiction fun hle => by
          have h1 : a ≤ q * q := by omega
          have h2 : a * a ≤ (q * q) * (q * q) := Int.mul_le_mul h1 h1 (by omega) (by omega)
          have hP2pos : 1 ≤ P * P := Int.mul_le_mul (by omega : 1 ≤ P) (by omega : 1 ≤ P) (by omega) (by omega)
          rw [hQq] at hPQa; omega
        have hq_odd : q % 2 = 1 := by
          by_cases h2 : q % 2 = 0
          · have : q = 2 * (q / 2) := by omega
            rw [this] at hQq; grind
          · omega
        let M1 := (a + q * q) / 2
        let M2 := (a - q * q) / 2
        have hM12 : 2 * M1 = a + q * q := by
          have hq1 : q = 2 * (q / 2) + 1 := by omega
          show 2 * ((a + q * q) / 2) = a + q * q; rw [hq1]; grind
        have hM22 : 2 * M2 = a - q * q := by
          have hq1 : q = 2 * (q / 2) + 1 := by omega
          show 2 * ((a - q * q) / 2) = a - q * q; rw [hq1]; grind
        have hM_prod : M1 * M2 = (p * p) * (p * p) := by
          have : 4 * (M1 * M2) = 4 * ((p * p) * (p * p)) := by
            have : P = 2 * (p * p) := by omega
            grind
          omega
        have hcop_aQ : IsCoprime a Q := by
          apply isCoprime_of_no_common_divisor
          intro d hda hdQ
          by_cases h1 : d.natAbs = 1
          · exact h1
          · exfalso
            have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hda with ⟨k, hk⟩; omega
            rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨l, hl, hld⟩
            have hla : Dvd l a := dvd_trans hld hda
            have hlQ : Dvd l Q := dvd_trans hld hdQ
            have hlP2 : Dvd l (P * P) := by
              have : P * P = a * a - Q * Q := by omega
              rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hla a) (dvd_mul_of_dvd_left hlQ Q)
            have hlP : Dvd l P := by
              cases irreducible_dvd_mul hl hlP2 with | inl h => exact h | inr h => exact h
            rcases hcopPQ with ⟨x1, y1, hxy⟩
            have hl1 : Dvd l 1 := by
              rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hlP x1) (dvd_mul_of_dvd_right hlQ y1)
            rcases hl1 with ⟨w, hw⟩
            have : (1 : Nat) = l.natAbs * w.natAbs := by
              have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
            have h1 := (nat_mul_eq_one this.symm).1; have hl1' : l.natAbs > 1 := hl.1; omega
        have hcop_M : IsCoprime M1 M2 := by
          rcases hcop_aQ with ⟨x1, y1, hxy⟩
          refine ⟨x1 + y1, x1 - y1, ?_⟩
          have : M1 + M2 = a := by omega
          have : M1 - M2 = Q := by omega
          grind
        have hM_pow4 : M1 * M2 = NormEuclidean.npow p 4 := by
          rw [hM_prod]; change (p * p) * (p * p) = ((((1 : Int) * p) * p) * p) * p; grind
        rcases coprime_mul_eq_pow (R := Int) (k := 4) (by omega) (by omega) hcop_M hM_pow4 with
          ⟨u4, v4, m1, m2, huv4, hM1u, hM2v⟩
        have hu4 : u4 = 1 ∨ u4 = -1 := by
          have := (isUnit_iff_norm_eq_one u4).mp ⟨v4, huv4⟩
          change u4.natAbs = 1 at this; omega
        have hm1_4 : M1 = u4 * (m1 * m1 * m1 * m1) := by
          rw [hM1u]; change u4 * (((((1 : Int) * m1) * m1) * m1) * m1) = _; grind
        have hm2_4 : M2 = v4 * (m2 * m2 * m2 * m2) := by
          rw [hM2v]; change v4 * (((((1 : Int) * m2) * m2) * m2) * m2) = _; grind
        have hm1_nn : 0 ≤ m1 * m1 * m1 * m1 := by have := sq_nonneg (m1 * m1); grind
        rcases hu4 with rfl | rfl
        · have hv4 : v4 = 1 := by omega
          subst hv4
          let n1 : Int := m1.natAbs
          let n2 : Int := m2.natAbs
          have hn1_4 : n1 * n1 * n1 * n1 = m1 * m1 * m1 * m1 := by have := sq_eq_natAbs_sq m1; grind
          have hn2_4 : n2 * n2 * n2 * n2 = m2 * m2 * m2 * m2 := by have := sq_eq_natAbs_sq m2; grind
          have hn1_pos : n1 > 0 := by
            have hm1_ne : m1 ≠ 0 := fun h0 => by rw [h0] at hm1_4; omega
            omega
          have hn2_pos : n2 > 0 := by
            have hm2_ne : m2 ≠ 0 := fun h0 => by rw [h0] at hm2_4; omega
            omega
          have hcop_n : IsCoprime n1 n2 := by
            have h1 : IsCoprime (n1 * n1 * n1 * n1) (n2 * n2 * n2 * n2) := by
              have e1 : n1 * n1 * n1 * n1 = M1 := by grind
              have e2 : n2 * n2 * n2 * n2 = M2 := by grind
              rw [e1, e2]; exact hcop_M
            have h2 : IsCoprime n1 (n2 * n2 * n2 * n2) :=
              isCoprime_of_dvd_left ⟨n1 * n1 * n1, by grind⟩ h1
            exact isCoprime_symm (isCoprime_of_dvd_left ⟨n2 * n2 * n2, by grind⟩ (isCoprime_symm h2))
          have heq_n : n1 * n1 * n1 * n1 - n2 * n2 * n2 * n2 = q * q := by omega
          have hn1_lt : n1 < a := by
            have h1 : n1 ≤ n1 * n1 := by
              have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ n1) (by omega : 0 ≤ n1); omega
            have h2 : n1 * n1 ≤ (n1 * n1) * (n1 * n1) := by
              have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ n1 * n1) (by omega : 0 ≤ n1 * n1); omega
            grind
          exact fermat_fourth_diff_coprime_aux N n1 n2 q (by omega) hn1_pos hn2_pos hq hcop_n heq_n
        · omega
      rcases hrs_even with hr_even | hs_even
      · exact finish_PQ r s hr_pos hs_pos hcop_rs hr_even hrs_b2 hrs_a2
      · exact finish_PQ s r hs_pos hr_pos (isCoprime_symm hcop_rs) hs_even (by grind) (by grind)

theorem fermat_fourth_diff_int (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * a * a * a - b * b * b * b ≠ c * c := by
  intro heq
  let A : Int := a.natAbs
  let B : Int := b.natAbs
  let C : Int := c.natAbs
  have hABC : A * A * A * A - B * B * B * B = C * C := by
    have h1 := sq_eq_natAbs_sq a; have h2 := sq_eq_natAbs_sq b; have h3 := sq_eq_natAbs_sq c; grind
  rcases reduce_coprime (a := A) (b := B) (by omega) with ⟨g, a', b', hg, hAg, hBg, hcop⟩
  let G : Int := g.natAbs
  let A' : Int := a'.natAbs
  let B' : Int := b'.natAbs
  have hA' : A = G * A' := by
    have h1 : A.natAbs = g.natAbs * a'.natAbs := by
      have := congrArg Int.natAbs hAg; rw [Int.natAbs_mul] at this; exact this
    have h2 : (A.natAbs : Int) = A := by omega
    rw [← h2, h1]; exact Int.natCast_mul g.natAbs a'.natAbs
  have hB' : B = G * B' := by
    have h1 : B.natAbs = g.natAbs * b'.natAbs := by
      have := congrArg Int.natAbs hBg; rw [Int.natAbs_mul] at this; exact this
    have h2 : (B.natAbs : Int) = B := by omega
    rw [← h2, h1]; exact Int.natCast_mul g.natAbs b'.natAbs
  have hG2_C : Dvd (G * G) C := by
    have hdiv : (G * G) * (G * G) * (A' * A' * A' * A' - B' * B' * B' * B') = C * C := by
      rw [← hABC, hA', hB']; grind
    have sq_dvd_sq : ∀ (M : Nat) (d m : Int), d.natAbs ≤ M → Dvd (d * d) (m * m) → Dvd d m := by
      intro M; induction M with
      | zero =>
        intro d m hM h; have hd0 : d = 0 := by omega
        subst hd0; rcases h with ⟨k, hk⟩; rw [sq_eq_zero (by omega : m * m = 0)]; exact dvd_refl 0
      | succ M ih =>
        intro d m hM h
        by_cases hd0 : d = 0
        · subst hd0; rcases h with ⟨k, hk⟩; rw [sq_eq_zero (by omega : m * m = 0)]; exact dvd_refl 0
        · by_cases hd1 : d.natAbs = 1
          · rcases (isUnit_iff_norm_eq_one d).mpr hd1 with ⟨di, hdi⟩
            exact ⟨di * m, by rw [← mul_assoc, hdi, one_mul]⟩
          · rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, ⟨d', hd'⟩⟩
            have hp_ne : p ≠ 0 := fun h0 => by have := hp.1; subst h0; simp [norm] at this
            have hpm2 : Dvd p (m * m) := by
              rcases h with ⟨k, hk⟩; exact ⟨p * (d' * d' * k), by rw [hk, hd']; grind⟩
            rcases (by cases irreducible_dvd_mul hp hpm2 with | inl h1 => exact h1 | inr h1 => exact h1 : Dvd p m) with ⟨m', hm'⟩
            have h' : Dvd (d' * d') (m' * m') := by
              rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩
              have hmul : (p * p) * (m' * m') = (p * p) * (d' * d' * k) := by
                have h1 : m * m = d * d * k := hk; rw [hd', hm'] at h1; grind
              exact mul_left_cancel (by intro h0; cases Int.mul_eq_zero.mp h0 with | inl h => exact hp_ne h | inr h => exact hp_ne h) hmul
            have hd'_lt : d'.natAbs < d.natAbs := by
              have hm : d.natAbs = p.natAbs * d'.natAbs := by rw [hd', Int.natAbs_mul]
              have hd'_ne : d' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd'; exact hd0 hd'
              have : 2 * d'.natAbs ≤ p.natAbs * d'.natAbs := Nat.mul_le_mul_right _ hp.1
              omega
            rcases ih d' m' (by omega) h' with ⟨q, hq⟩
            exact ⟨q, by rw [hm', hq, hd', mul_assoc]⟩
    exact sq_dvd_sq (G * G).natAbs (G * G) C (Nat.le_refl _) ⟨A' * A' * A' * A' - B' * B' * B' * B', hdiv.symm⟩
  rcases hG2_C with ⟨C', hC'⟩
  have hC'_pos : C' > 0 := by
    have hGG : G * G > 0 := Int.mul_pos (by omega) (by omega)
    by_cases hle : C' ≤ 0
    · have : (G * G) * C' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle; omega
    · omega
  have hcop' : IsCoprime A' B' := by
    rcases hcop with ⟨u, v, huv⟩
    have ha_sgn : A' = a' ∨ A' = -a' := by omega
    have hb_sgn : B' = b' ∨ B' = -b' := by omega
    rcases ha_sgn with ha1 | ha1 <;> rcases hb_sgn with hb1 | hb1
    · exact ⟨u, v, by rw [ha1, hb1]; exact huv⟩
    · exact ⟨u, -v, by rw [ha1, hb1]; grind⟩
    · exact ⟨-u, v, by rw [ha1, hb1]; grind⟩
    · exact ⟨-u, -v, by rw [ha1, hb1]; grind⟩
  have heq' : A' * A' * A' * A' - B' * B' * B' * B' = C' * C' := by
    have hmul : (G * G * G * G) * (A' * A' * A' * A' - B' * B' * B' * B') = (G * G * G * G) * (C' * C') := by
      have : (G * G) * (G * G) * (A' * A' * A' * A' - B' * B' * B' * B') = C * C := by rw [← hABC, hA', hB']; grind
      rw [hC'] at this; grind
    have hG4 : G * G * G * G ≠ 0 := by
      have h1 : G > 0 := by omega
      have h2 := Int.mul_pos h1 h1; have h4 := Int.mul_pos h2 h2; grind
    exact mul_left_cancel hG4 hmul
  have hA'_pos : A' > 0 := by
    by_cases h0 : A' = 0
    · rw [h0, Int.mul_zero] at hA'; omega
    · omega
  have hB'_pos : B' > 0 := by
    by_cases h0 : B' = 0
    · rw [h0, Int.mul_zero] at hB'; omega
    · omega
  exact fermat_fourth_diff_coprime_aux A'.natAbs A' B' C' (Nat.le_refl _) hA'_pos hB'_pos hC'_pos hcop' heq'

theorem int_sq_ne_two_sq (a b : Int) (hb : b ≠ 0) : a * a ≠ 2 * (b * b) := by
  have aux : ∀ (n : Nat) (x y : Int), x.natAbs ≤ n → y ≠ 0 → x * x ≠ 2 * (y * y) := by
    intro n; induction n with
    | zero =>
      intro x y hn hy he; have hx : x = 0 := by omega
      rw [hx] at he; exact hy (sq_eq_zero (by omega))
    | succ n ih =>
      intro x y hn hy he
      have hx2 : x % 2 = 0 := by
        by_cases hm : x % 2 = 1
        · have : x = 2 * (x / 2) + 1 := by omega
          rw [this] at he; grind
        · omega
      let x' := x / 2
      have hx_eq : x = 2 * x' := by omega
      have hy_sq : y * y = 2 * (x' * x') := by rw [hx_eq] at he; grind
      have hy2 : y % 2 = 0 := by
        by_cases hm : y % 2 = 1
        · have : y = 2 * (y / 2) + 1 := by omega
          rw [this] at hy_sq; grind
        · omega
      let y' := y / 2
      have hy_eq : y = 2 * y' := by omega
      have he' : x' * x' = 2 * (y' * y') := by rw [hy_eq] at hy_sq; grind
      have hx_ne : x ≠ 0 := fun h0 => by rw [h0] at he; exact hy (sq_eq_zero (by omega))
      exact ih x' y' (by omega) (by omega) he'
  exact aux a.natAbs a b (Nat.le_refl _) hb

/-- Cleared-denominator form of `Y^2 = X^3 - 4X` over Q. -/
theorem curve_X3_sub_4X_int (D x y : Int) (hD : D > 0) (hy : y ≠ 0)
    (heq : y * y * D = x * x * x - 4 * D * D * x) : False := by
  have hx : x ≠ 0 := by
    intro h0; rw [h0] at heq
    have : (y * y) * D = 0 := by grind
    cases Int.mul_eq_zero.mp this with | inl h => exact hy (sq_eq_zero h) | inr h => omega
  let A : Int := y * D
  let B : Int := 2 * x * D
  let C : Int := x * D * (x * x + 4 * D * D)
  have hA : A ≠ 0 := fun h0 => by cases Int.mul_eq_zero.mp h0 with | inl h => exact hy h | inr h => omega
  have hB : B ≠ 0 := fun h0 => by
    have : x * (2 * D) = 0 := by grind
    cases Int.mul_eq_zero.mp this with | inl h => exact hx h | inr h => omega
  have hC : C ≠ 0 := fun h0 => by
    have hpos : D * (x * x + 4 * D * D) > 0 := by
      have s1 := sq_nonneg x; have s2 := Int.mul_pos hD hD
      have s3 : 4 * D * D = 4 * (D * D) := by grind
      exact Int.mul_pos hD (by omega)
    have : x * (D * (x * x + 4 * D * D)) = 0 := by grind
    cases Int.mul_eq_zero.mp this with | inl h => exact hx h | inr h => omega
  have hABC : A * A * A * A + B * B * B * B = C * C := by
    have hsq := congrArg (fun t => t * t) heq
    grind
  exact fermat_fourth_sum_int A B C hA hB hC hABC

/-- Cleared-denominator form of `Y^2 = X^3 - X` over Q. -/
theorem curve_X3_sub_X_int (D x y : Int) (hD : D > 0) (hy : y ≠ 0)
    (heq : y * y * D = x * x * x - D * D * x) : False := by
  have hx : x ≠ 0 := by
    intro h0; rw [h0] at heq
    have : (y * y) * D = 0 := by grind
    cases Int.mul_eq_zero.mp this with | inl h => exact hy (sq_eq_zero h) | inr h => omega
  rcases reduce_coprime (a := x) (b := D) hx with ⟨g, n0, d0, hg, hn0, hd0, hcop0⟩
  have hex : ∃ n d : Int, d > 0 ∧ n ≠ 0 ∧ IsCoprime n d ∧ x * d = n * D := by
    by_cases hdpos : d0 > 0
    · exact ⟨n0, d0, hdpos, fun h => hx (by rw [hn0, h, mul_zero]), hcop0, by rw [hn0, hd0]; grind⟩
    · have hdneg : d0 < 0 := by
        have hne : d0 ≠ 0 := fun h => by rw [h, mul_zero] at hd0; omega
        omega
      refine ⟨-n0, -d0, by omega, fun h => by
        have hn0_0 : n0 = 0 := by omega
        exact hx (by rw [hn0, hn0_0, mul_zero]),
        ?_, by rw [hn0, hd0]; grind⟩
      rcases hcop0 with ⟨u, v, huv⟩; exact ⟨-u, -v, by grind⟩
  rcases hex with ⟨n, d, hd_pos, hn_ne, hcop_nd, hxd⟩
  have hYeq : (y * d * d) * (y * d * d) = (D * D) * (d * n * (n * n - d * d)) := by
    have hmul : D * ((y * d * d) * (y * d * d)) = D * ((D * D) * (d * n * (n * n - d * d))) := by
      have h1 : (x * d) * (x * d) * (x * d) = (n * D) * (n * D) * (n * D) := by rw [hxd]
      grind
    exact mul_left_cancel (by omega) hmul
  have hD_dvd : Dvd D (y * d * d) := by
    have sq_dvd_sq : ∀ (M : Nat) (a b : Int), a.natAbs ≤ M → Dvd (a * a) (b * b) → Dvd a b := by
      intro M; induction M with
      | zero =>
        intro a b hM h; have ha0 : a = 0 := by omega
        subst ha0; rcases h with ⟨k, hk⟩; rw [sq_eq_zero (by omega : b * b = 0)]; exact dvd_refl 0
      | succ M ih =>
        intro a b hM h
        by_cases ha0 : a = 0
        · subst ha0; rcases h with ⟨k, hk⟩; rw [sq_eq_zero (by omega : b * b = 0)]; exact dvd_refl 0
        · by_cases ha1 : a.natAbs = 1
          · rcases (isUnit_iff_norm_eq_one a).mpr ha1 with ⟨ai, hai⟩
            exact ⟨ai * b, by rw [← mul_assoc, hai, one_mul]⟩
          · rcases exists_irreducible_dvd (R := Int) (by omega : a.natAbs > 1) with ⟨p, hp, ⟨a', ha'⟩⟩
            have hp_ne : p ≠ 0 := fun h0 => by have := hp.1; subst h0; simp [norm] at this
            have hpb2 : Dvd p (b * b) := by
              rcases h with ⟨k, hk⟩; exact ⟨p * (a' * a' * k), by rw [hk, ha']; grind⟩
            rcases (by cases irreducible_dvd_mul hp hpb2 with | inl h1 => exact h1 | inr h1 => exact h1 : Dvd p b) with ⟨b', hb'⟩
            have h' : Dvd (a' * a') (b' * b') := by
              rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩
              have hmul : (p * p) * (b' * b') = (p * p) * (a' * a' * k) := by
                have h1 : b * b = a * a * k := hk; rw [ha', hb'] at h1; grind
              exact mul_left_cancel (by intro h0; cases Int.mul_eq_zero.mp h0 with | inl h => exact hp_ne h | inr h => exact hp_ne h) hmul
            have ha'_lt : a'.natAbs < a.natAbs := by
              have hm : a.natAbs = p.natAbs * a'.natAbs := by rw [ha', Int.natAbs_mul]
              have ha'_ne : a' ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha'; exact ha0 ha'
              have : 2 * a'.natAbs ≤ p.natAbs * a'.natAbs := Nat.mul_le_mul_right _ hp.1
              omega
            rcases ih a' b' (by omega) h' with ⟨q, hq⟩
            exact ⟨q, by rw [hb', hq, ha', mul_assoc]⟩
    exact sq_dvd_sq D.natAbs D (y * d * d) (Nat.le_refl _) ⟨d * n * (n * n - d * d), hYeq⟩
  rcases hD_dvd with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hk
    have : y * (d * d) = 0 := by grind
    cases Int.mul_eq_zero.mp this with | inl h => exact hy h | inr h => exact absurd (sq_eq_zero h) (by omega)
  have hprod_k2 : d * n * (n * n - d * d) = k * k := by
    have hmul : (D * D) * (d * n * (n * n - d * d)) = (D * D) * (k * k) := by rw [← hYeq, hk]; grind
    exact mul_left_cancel (by have := Int.mul_pos hD hD; omega) hmul
  have hcop_d_diff : IsCoprime d (n * n - d * d) := by
    rcases isCoprime_symm (isCoprime_pow_left hcop_nd 2) with ⟨u, v, huv⟩
    refine ⟨u + v * d, v, ?_⟩
    change u * d + v * ((1 * n) * n) = 1 at huv; grind
  have hcop_n_diff : IsCoprime n (n * n - d * d) := by
    rcases isCoprime_symm (isCoprime_pow_left (isCoprime_symm hcop_nd) 2) with ⟨u, v, huv⟩
    refine ⟨u + v * n, -v, ?_⟩
    change u * n + v * ((1 * d) * d) = 1 at huv; grind
  have hcop_dn_diff : IsCoprime (d * n) (n * n - d * d) := isCoprime_mul_left hcop_d_diff hcop_n_diff
  have hdn_ne : d * n ≠ 0 := fun h0 => by cases Int.mul_eq_zero.mp h0 with | inl h => omega | inr h => exact hn_ne h
  have hprod_pow : (d * n) * (n * n - d * d) = NormEuclidean.npow k 2 := by
    rw [hprod_k2]; change k * k = ((1 : Int) * k) * k; grind
  rcases coprime_mul_eq_pow (R := Int) (k := 2) (by omega) hdn_ne hcop_dn_diff hprod_pow with
    ⟨u1, v1, s1, t1, huv1, hdn_u, hdiff_v⟩
  have hu1 : u1 = 1 ∨ u1 = -1 := by
    have := (isUnit_iff_norm_eq_one u1).mp ⟨v1, huv1⟩; change u1.natAbs = 1 at this; omega
  have hdn_sq : d * n = u1 * (s1 * s1) := by rw [hdn_u]; change u1 * ((1 * s1) * s1) = _; grind
  have hdiff_sq : n * n - d * d = v1 * (t1 * t1) := by rw [hdiff_v]; change v1 * ((1 * t1) * t1) = _; grind
  have hs1_ne : s1 ≠ 0 := fun h0 => by rw [h0] at hdn_sq; grind
  have ht1_ne : t1 ≠ 0 := fun h0 => by
    rw [h0] at hdiff_sq
    have : n * n - d * d = 0 := by grind
    rw [this] at hprod_k2; exact hk_ne (sq_eq_zero (by grind))
  rcases hu1 with rfl | rfl
  · have hv1 : v1 = 1 := by omega
    subst hv1
    have hn_pos : n > 0 := by
      have hs1_pos : s1 * s1 > 0 := by have := sq_nonneg s1; have : s1 * s1 ≠ 0 := fun h => hs1_ne (sq_eq_zero h); omega
      by_cases hle : n ≤ 0
      · have : d * n ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle; omega
      · omega
    rcases int_coprime_sq_pos hd_pos hn_pos (isCoprime_symm hcop_nd) (by omega : d * n = s1 * s1) with
      ⟨p, q, hp, hq, _, hdp, hnq⟩
    exact fermat_fourth_diff_int q p t1 (by omega) (by omega) ht1_ne (by grind)
  · have hv1 : v1 = -1 := by omega
    subst hv1
    have hmn_pos : -n > 0 := by
      have hs1_pos : s1 * s1 > 0 := by have := sq_nonneg s1; have : s1 * s1 ≠ 0 := fun h => hs1_ne (sq_eq_zero h); omega
      by_cases hle : -n ≤ 0
      · have : d * (-n) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle; grind
      · omega
    have hcop_d_mn : IsCoprime d (-n) := by rcases hcop_nd with ⟨x1, y1, hxy⟩; exact ⟨y1, -x1, by grind⟩
    rcases int_coprime_sq_pos hd_pos hmn_pos hcop_d_mn (by grind : d * (-n) = s1 * s1) with
      ⟨p, q, hp, hq, _, hdp, hmnq⟩
    exact fermat_fourth_diff_int p q t1 (by omega) (by omega) ht1_ne (by grind)

/-- Our Double-Chord Galois Theorem in cleared integer coordinates (ZERO denominator bloat!):
    No point `(X, Y) = ((xr + xi*w)/D, (yr + yi*w)/D)` with `D > 0` and `(yr, yi) ≠ (0, 0)`
    lies on `Y^2 = X^3 - 4*X` over `Q(sqrt(-2))`! -/
-- Standalone polynomial identities (proven in < 5ms with zero extra hypotheses).
private theorem chord_p_id (D xr xi yr yi : Int) :
    let Dp := D * (xi * xi)
    let Xp := yi * yi * D - 2 * xr * xi * xi
    let Yp := yi * yi * yi * D - 3 * xr * yi * xi * xi + yr * xi * xi * xi
    (Yp * Yp * D - (Xp * Xp * Xp - 4 * Dp * Dp * Xp)) =
    (xi * xi * xi * xi * xi * xi) * ((yr * yr - 2 * yi * yi) * D - (xr * xr * xr - 6 * xr * xi * xi - 4 * D * D * xr)) +
    (xi * xi * xi * (yi * yi * D - 3 * xr * xi * xi)) * ((2 * yr * yi) * D - (3 * xr * xr * xi - 2 * xi * xi * xi - 4 * D * D * xi)) := by
  dsimp only; grind

private theorem chord_m_id (D xr xi yr yi : Int) :
    let Dp := D * (xi * xi)
    let Xm := -yr * yr * D - 4 * xr * xi * xi
    let Ym := yr * yr * yr * D + 6 * xr * yr * xi * xi + 4 * yi * xi * xi * xi
    (-(Ym * Ym * D) - (Xm * Xm * Xm - 16 * Dp * Dp * Xm)) =
    (8 * xi * xi * xi * xi * xi * xi) * ((yr * yr - 2 * yi * yi) * D - (xr * xr * xr - 6 * xr * xi * xi - 4 * D * D * xr)) -
    (4 * xi * xi * xi * (yr * yr * D + 6 * xr * xi * xi)) * ((2 * yr * yi) * D - (3 * xr * xr * xi - 2 * xi * xi * xi - 4 * D * D * xi)) := by
  dsimp only; grind

theorem double_chord_sqrt_neg2 (D xr xi yr yi : Int) (hD : D > 0)
    (hy_ne : yr ≠ 0 ∨ yi ≠ 0)
    (hE_re : (yr * yr - 2 * yi * yi) * D = xr * xr * xr - 6 * xr * xi * xi - 4 * D * D * xr)
    (hE_im : (2 * yr * yi) * D = 3 * xr * xr * xi - 2 * xi * xi * xi - 4 * D * D * xi) : False := by
  by_cases hxi0 : xi = 0
  · rw [hxi0] at hE_re hE_im
    have hyri : yr * yi = 0 := by
      have : (yr * yi) * (2 * D) = 0 := by grind
      cases Int.mul_eq_zero.mp this with | inl h => exact h | inr h => omega
    cases Int.mul_eq_zero.mp hyri with
    | inl hyr0 =>
      have hyi_ne : yi ≠ 0 := by cases hy_ne with | inl h => exact absurd hyr0 h | inr h => exact h
      rw [hyr0] at hE_re
      exact curve_X3_sub_X_int (2 * D) (-xr) yi (by omega) hyi_ne (by grind)
    | inr hyi0 =>
      have hyr_ne : yr ≠ 0 := by cases hy_ne with | inl h => exact h | inr h => exact absurd hyi0 h
      rw [hyi0] at hE_re
      exact curve_X3_sub_4X_int D xr yr hD hyr_ne (by grind)
  · have hxi2_pos : xi * xi > 0 := by
      have := sq_nonneg xi; have : xi * xi ≠ 0 := fun h => hxi0 (sq_eq_zero h); omega
    have hxi4_pos : xi * xi * xi * xi > 0 := by
      have := Int.mul_pos hxi2_pos hxi2_pos; grind
    let Dp : Int := D * (xi * xi)
    have hDp_pos : Dp > 0 := Int.mul_pos hD hxi2_pos
    let Xp : Int := yi * yi * D - 2 * xr * xi * xi
    let Yp : Int := yi * yi * yi * D - 3 * xr * yi * xi * xi + yr * xi * xi * xi
    have hpoly_p : Yp * Yp * D = Xp * Xp * Xp - 4 * Dp * Dp * Xp := by
      have hdiff := chord_p_id D xr xi yr yi
      have h1 : (yr * yr - 2 * yi * yi) * D - (xr * xr * xr - 6 * xr * xi * xi - 4 * D * D * xr) = 0 := by omega
      have h2 : (2 * yr * yi) * D - (3 * xr * xr * xi - 2 * xi * xi * xi - 4 * D * D * xi) = 0 := by omega
      dsimp only at hdiff; rw [h1, h2] at hdiff
      change Yp * Yp * D = Xp * Xp * Xp - 4 * Dp * Dp * Xp
      dsimp only [Yp, Xp, Dp]; omega
    have hYp0 : Yp = 0 := by
      by_cases h0 : Yp = 0
      · exact h0
      · exfalso
        have hDc : D * (xi * xi * xi * xi) > 0 := Int.mul_pos hD hxi4_pos
        have hYc : Yp * xi ≠ 0 := fun h => by
          cases Int.mul_eq_zero.mp h with | inl h1 => exact h0 h1 | inr h2 => exact hxi0 h2
        exact curve_X3_sub_4X_int (D * (xi * xi * xi * xi)) (Xp * (xi * xi)) (Yp * xi) hDc hYc (by
          have h1 : (Yp * xi) * (Yp * xi) * (D * (xi * xi * xi * xi)) = (Yp * Yp * D) * (xi * xi * xi * xi * xi * xi) := by
            clear hE_re hE_im hpoly_p; grind
          rw [h1, hpoly_p]; clear hE_re hE_im hpoly_p h1; dsimp only [Dp]; grind)
    have hXp_root : Xp = 0 ∨ Xp = 2 * Dp ∨ Xp = -2 * Dp := by
      rw [hYp0] at hpoly_p
      have h0 : Xp * (Xp - 2 * Dp) * (Xp + 2 * Dp) = 0 := by
        clear hE_re hE_im hYp0; grind
      cases Int.mul_eq_zero.mp h0 with
      | inl h12 => cases Int.mul_eq_zero.mp h12 with | inl h1 => exact Or.inl h1 | inr h2 => exact Or.inr (Or.inl (by omega))
      | inr h3 => exact Or.inr (Or.inr (by omega))
    let Xm : Int := -yr * yr * D - 4 * xr * xi * xi
    let Ym : Int := yr * yr * yr * D + 6 * xr * yr * xi * xi + 4 * yi * xi * xi * xi
    have hpoly_m : -(Ym * Ym * D) = Xm * Xm * Xm - 16 * Dp * Dp * Xm := by
      have hdiff := chord_m_id D xr xi yr yi
      have h1 : (yr * yr - 2 * yi * yi) * D - (xr * xr * xr - 6 * xr * xi * xi - 4 * D * D * xr) = 0 := by omega
      have h2 : (2 * yr * yi) * D - (3 * xr * xr * xi - 2 * xi * xi * xi - 4 * D * D * xi) = 0 := by omega
      dsimp only at hdiff; rw [h1, h2] at hdiff
      change -(Ym * Ym * D) = Xm * Xm * Xm - 16 * Dp * Dp * Xm
      dsimp only [Ym, Xm, Dp]; omega
    have hYm0 : Ym = 0 := by
      by_cases h0 : Ym = 0
      · exact h0
      · exfalso
        have hDc : 16 * D * (xi * xi * xi * xi) > 0 := Int.mul_pos (by omega) hxi4_pos
        have hYc : 2 * Ym * xi ≠ 0 := fun h => by
          have : Ym * (2 * xi) = 0 := by clear hE_re hE_im hpoly_p hpoly_m; grind
          cases Int.mul_eq_zero.mp this with | inl h1 => exact h0 h1 | inr h2 => omega
        exact curve_X3_sub_X_int (16 * D * (xi * xi * xi * xi)) (4 * (-Xm) * (xi * xi)) (2 * Ym * xi) hDc hYc (by
          have h1 : (2 * Ym * xi) * (2 * Ym * xi) * (16 * D * (xi * xi * xi * xi)) = 64 * (Ym * Ym * D) * (xi * xi * xi * xi * xi * xi) := by
            clear hE_re hE_im hpoly_p hpoly_m; grind
          have h2 : Ym * Ym * D = -(Xm * Xm * Xm - 16 * Dp * Dp * Xm) := by omega
          rw [h1, h2]; clear hE_re hE_im hpoly_p hpoly_m h1 h2; dsimp only [Dp]; grind)
    have hXm_root : Xm = 0 ∨ Xm = 4 * Dp ∨ Xm = -4 * Dp := by
      rw [hYm0] at hpoly_m
      have h0 : Xm * (Xm - 4 * Dp) * (Xm + 4 * Dp) = 0 := by
        clear hE_re hE_im hpoly_p hYm0 hYp0; grind
      cases Int.mul_eq_zero.mp h0 with
      | inl h12 => cases Int.mul_eq_zero.mp h12 with | inl h1 => exact Or.inl h1 | inr h2 => exact Or.inr (Or.inl (by omega))
      | inr h3 => exact Or.inr (Or.inr (by omega))
    have hyi_ne : yi ≠ 0 := by
      intro h0
      have hYp' : yi * yi * yi * D - 3 * xr * yi * xi * xi + yr * xi * xi * xi = 0 := hYp0
      rw [h0] at hYp'
      have hxi3 : xi * xi * xi ≠ 0 := fun h => by
        cases Int.mul_eq_zero.mp h with | inl h2 => exact hxi0 (sq_eq_zero h2) | inr h1 => exact hxi0 h1
      have hyr0 : yr = 0 := by
        have : yr * (xi * xi * xi) = 0 := by clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0; grind
        cases Int.mul_eq_zero.mp this with | inl h => exact h | inr h => exact absurd h hxi3
      cases hy_ne with | inl h => exact h hyr0 | inr h => exact h h0
    have hyr_ne : yr ≠ 0 := by
      intro h0
      have hYm' : yr * yr * yr * D + 6 * xr * yr * xi * xi + 4 * yi * xi * xi * xi = 0 := hYm0
      rw [h0] at hYm'
      have hxi3 : xi * xi * xi ≠ 0 := fun h => by
        cases Int.mul_eq_zero.mp h with | inl h2 => exact hxi0 (sq_eq_zero h2) | inr h1 => exact hxi0 h1
      have : yi * (4 * (xi * xi * xi)) = 0 := by clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0; grind
      cases Int.mul_eq_zero.mp this with | inl h => exact hyi_ne h | inr h => omega
    have hyi2_pos : yi * yi > 0 := by have := sq_nonneg yi; have : yi * yi ≠ 0 := fun h => hyi_ne (sq_eq_zero h); omega
    have hyr2_pos : yr * yr > 0 := by have := sq_nonneg yr; have : yr * yr ≠ 0 := fun h => hyr_ne (sq_eq_zero h); omega
    have key_id : ∀ sp sm : Int,
        (sp = 0 ∨ sp = 2 ∨ sp = -2) → (sm = 0 ∨ sm = 2 ∨ sm = -2) →
        Xp = sp * Dp → Xm = 2 * sm * Dp → False := by
      intro sp sm hsp hsm h1 h2
      have h1' : yi * yi * D - 2 * xr * xi * xi = sp * (D * (xi * xi)) := h1
      have h2' : -yr * yr * D - 4 * xr * xi * xi = 2 * sm * (D * (xi * xi)) := h2
      have hsp_gt : (sp - sm) * Dp > 0 := by
        have hpos1 : yi * yi * D > 0 := Int.mul_pos hyi2_pos hD
        have hpos2 : yr * yr * D > 0 := Int.mul_pos hyr2_pos hD
        dsimp only [Dp]
        have : 2 * ((sp - sm) * (D * (xi * xi))) = 2 * (yi * yi * D) + yr * yr * D := by
          clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2; grind
        omega
      have hsp_gt_sm : sp > sm := by
        by_cases hle : sp - sm ≤ 0
        · have : (sp - sm) * Dp ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega); omega
        · omega
      have hlin1 : yi * (sp * D - xr) = -yr * xi := by
        have hYp' : yi * yi * yi * D - 3 * xr * yi * xi * xi + yr * xi * xi * xi = 0 := hYp0
        have : (xi * xi) * (yi * (sp * D - xr) + yr * xi) = 0 := by
          clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2 h2'; grind
        cases Int.mul_eq_zero.mp this with | inl h => omega | inr h => clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2 h2' hYp'; grind
      have hlin2 : yr * (xr - sm * D) = -2 * yi * xi := by
        have hYm' : yr * yr * yr * D + 6 * xr * yr * xi * xi + 4 * yi * xi * xi * xi = 0 := hYm0
        have : (xi * xi) * (yr * (xr - sm * D) + 2 * yi * xi) = 0 := by
          clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2 h1'; grind
        cases Int.mul_eq_zero.mp this with | inl h => omega | inr h => clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2 h1' hYm'; grind
      have hprod_lin : (sp * D - xr) * (xr - sm * D) = 2 * xi * xi := by
        have hmul : (yr * yi) * ((sp * D - xr) * (xr - sm * D)) = (yr * yi) * (2 * xi * xi) := by
          clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2 h1' h2'; grind
        have hyryi : yr * yi ≠ 0 := fun h0 => by
          cases Int.mul_eq_zero.mp h0 with | inl h => exact hyr_ne h | inr h => exact hyi_ne h
        exact mul_left_cancel hyryi hmul
      have hstep : (xi * xi) * ((2 * xr + sp * D) * (2 * (sp * D - xr)) + (3 * xr * xr - 2 * xi * xi - 4 * D * D)) = 0 := by
        have h0 : 2 * (yi * yi * D) * (sp * D - xr) + (2 * yr * yi * D) * xi = 0 := by
          clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2 h1' h2' hlin2 hprod_lin; grind
        rw [hE_im] at h0
        clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2 h2' hlin1 hlin2 hprod_lin; grind
      have hstep2 : (2 * xr + sp * D) * (2 * (sp * D - xr)) + (3 * xr * xr - 2 * xi * xi - 4 * D * D) = 0 := by
        cases Int.mul_eq_zero.mp hstep with | inl h => omega | inr h => exact h
      rw [← hprod_lin] at hstep2
      clear hE_re hE_im hpoly_p hpoly_m hYp0 hYm0 h1 h2 h2' hlin1 hlin2 hstep
      rcases hsp with rfl | rfl | rfl <;> rcases hsm with rfl | rfl | rfl <;> (try omega)
      · have hD2 : D * D > 0 := Int.mul_pos hD hD
        have hlin : (2 * D) * (xr - 2 * D) = 0 := by clear h1' hprod_lin; grind
        have hxr2 : xr = 2 * D := by cases Int.mul_eq_zero.mp hlin with | inl h => omega | inr h => omega
        rw [hxr2] at hprod_lin; clear h1' hstep2 hlin; grind
      · have hD2 : D * D > 0 := Int.mul_pos hD hD
        have hlin : (2 * D) * (xr + 2 * D) = 0 := by clear h1' hprod_lin; grind
        have hxr2 : xr = -2 * D := by cases Int.mul_eq_zero.mp hlin with | inl h => omega | inr h => omega
        rw [hxr2] at hprod_lin; clear h1' hstep2 hlin; grind
      · have h4Dxr : (4 * D) * xr = 0 := by clear h1' hprod_lin; grind
        have hxr0 : xr = 0 := by cases Int.mul_eq_zero.mp h4Dxr with | inl h => omega | inr h => exact h
        rw [hxr0] at h1'
        have hyi_2xi : yi * yi = 2 * (xi * xi) := by
          have : D * (yi * yi) = D * (2 * (xi * xi)) := by clear hstep2 hprod_lin h4Dxr; grind
          exact mul_left_cancel (by omega) this
        exact int_sq_ne_two_sq yi xi hxi0 hyi_2xi
    rcases hXp_root with h1 | h1 | h1 <;> rcases hXm_root with h2 | h2 | h2
    · exact key_id 0 0 (Or.inl rfl) (Or.inl rfl) (by omega) (by omega)
    · exact key_id 0 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) (by omega)
    · exact key_id 0 (-2) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega) (by omega)
    · exact key_id 2 0 (Or.inr (Or.inl rfl)) (Or.inl rfl) (by omega) (by omega)
    · exact key_id 2 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by omega) (by omega)
    · exact key_id 2 (-2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by omega) (by omega)
    · exact key_id (-2) 0 (Or.inr (Or.inr rfl)) (Or.inl rfl) (by omega) (by omega)
    · exact key_id (-2) 2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by omega) (by omega)
    · exact key_id (-2) (-2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (by omega) (by omega)

namespace SqrtNeg2

@[simp] theorem re_zero : (0 : SqrtNeg2).re = 0 := rfl
@[simp] theorem im_zero : (0 : SqrtNeg2).im = 0 := rfl
@[simp] theorem re_one : (1 : SqrtNeg2).re = 1 := rfl
@[simp] theorem im_one : (1 : SqrtNeg2).im = 0 := rfl
@[simp] theorem re_add (x y : SqrtNeg2) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : SqrtNeg2) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_sub (x y : SqrtNeg2) : (x - y).re = x.re - y.re := rfl
@[simp] theorem im_sub (x y : SqrtNeg2) : (x - y).im = x.im - y.im := rfl
@[simp] theorem re_neg (x : SqrtNeg2) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : SqrtNeg2) : (-x).im = -x.im := rfl
@[simp] theorem re_mul (x y : SqrtNeg2) : (x * y).re = x.re * y.re - 2 * x.im * y.im := rfl
@[simp] theorem im_mul (x y : SqrtNeg2) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem re_conj (x : SqrtNeg2) : (conj x).re = x.re := rfl
@[simp] theorem im_conj (x : SqrtNeg2) : (conj x).im = -x.im := rfl
@[simp] theorem re_pow0 (x : SqrtNeg2) : (x ^ 0).re = 1 := rfl
@[simp] theorem im_pow0 (x : SqrtNeg2) : (x ^ 0).im = 0 := rfl
@[simp] theorem re_powS (x : SqrtNeg2) (n : Nat) : (x ^ (n + 1)).re = (x ^ n).re * x.re - 2 * (x ^ n).im * x.im := rfl
@[simp] theorem im_powS (x : SqrtNeg2) (n : Nat) : (x ^ (n + 1)).im = (x ^ n).re * x.im + (x ^ n).im * x.re := rfl

/-- Theorem: `x^4 + y^4 = z^2` has NO nonzero solutions in `Z[sqrt(-2)]` (hence `Q(sqrt(-2))`). -/
theorem fourth_sq_sqrt_neg2 (x y z : SqrtNeg2) (hx : x ≠ 0) (hy : y ≠ 0) (_hz : z ≠ 0) :
    x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  intro heq
  have hzy_ne : z + y ^ 2 ≠ 0 := by
    intro h0
    have hdiff : (z + y ^ 2) * (z - y ^ 2) = z ^ 2 - y ^ 4 := by apply ext <;> simp <;> grind
    have h1 : (z + y ^ 2) * (z - y ^ 2) = x ^ 4 := by
      rw [hdiff, ← heq]; apply ext <;> simp <;> omega
    rw [h0, zero_mul] at h1
    exact pow_ne_zero hx 4 h1.symm
  let x3 := x ^ 3
  have hx3_ne : x3 ≠ 0 := pow_ne_zero hx 3
  let D : Int := normInt x3
  have hD_pos : D > 0 := by
    have h1 := normInt_nonneg x3; have h2 : normInt x3 ≠ 0 := fun h => hx3_ne ((normInt_eq_zero x3).mp h); omega
  let A := (⟨2, 0⟩ : SqrtNeg2) * (z + y ^ 2)
  let B := (⟨4, 0⟩ : SqrtNeg2) * y * (z + y ^ 2)
  let Xn := A * x * conj x3
  let Yn := B * conj x3
  have hYn_ne : Yn ≠ 0 := by
    intro h0
    have hconj3_ne : conj x3 ≠ 0 := fun h => hx3_ne (ext
      (by have := congrArg SqrtNeg2.re h; simp at this; exact this)
      (by have := congrArg SqrtNeg2.im h; simp at this; show x3.im = 0; omega))
    have h4y_ne : (⟨4, 0⟩ : SqrtNeg2) * y ≠ 0 := fun h => by
      cases mul_eq_zero h with | inl h4 => exact absurd h4 (by decide) | inr h => exact hy h
    have hB_ne : B ≠ 0 := fun h => by
      cases mul_eq_zero h with | inl h1 => exact h4y_ne h1 | inr h2 => exact hzy_ne h2
    cases mul_eq_zero h0 with | inl h1 => exact hB_ne h1 | inr h2 => exact hconj3_ne h2
  have hy_ne : Yn.re ≠ 0 ∨ Yn.im ≠ 0 := by
    by_cases h1 : Yn.re = 0
    · right; intro h2; exact hYn_ne (ext h1 h2)
    · exact Or.inl h1
  -- Key ring identity: B^2 = A^3 - 4 * A * x^4
  have hAB_id : B ^ 2 = A ^ 3 - (⟨4, 0⟩ : SqrtNeg2) * A * x ^ 4 := by
    have hre := congrArg SqrtNeg2.re heq; have him := congrArg SqrtNeg2.im heq
    simp at hre him
    apply ext <;> simp [A, B] <;> grind
  -- Multiply by x^3 * (conj x^3)^3 = ⟨D, 0⟩ * (conj x^3)^2:
  -- Wait: Xn = A * x * conj x^3, so:
  --   Xn^3 = A^3 * x^3 * (conj x^3)^3 = A^3 * ⟨D, 0⟩ * (conj x^3)^2
  --   4 * D^2 * Xn = 4 * A * x * (x^3 * conj x^3)^2 * conj x^3 = 4 * A * x^7 * (conj x^3)^3
  --                = 4 * A * x^4 * ⟨D, 0⟩ * (conj x^3)^2!
  --   Yn^2 * ⟨D, 0⟩ = B^2 * ⟨D, 0⟩ * (conj x^3)^2!
  -- SO: Yn * Yn * ⟨D, 0⟩ = Xn * Xn * Xn - ⟨4 * D * D, 0⟩ * Xn!!
  have hD_eq : x3 * conj x3 = ⟨D, 0⟩ := by
    apply ext <;> simp [D, normInt] <;> grind
  have hcurve : Yn * Yn * ⟨D, 0⟩ = Xn * Xn * Xn - ⟨4 * D * D, 0⟩ * Xn := by
    have h1 : Yn * Yn * ⟨D, 0⟩ = B ^ 2 * (⟨D, 0⟩ * (conj x3 * conj x3)) := by
      apply ext <;> simp [Yn] <;> grind
    have h2 : Xn * Xn * Xn = A ^ 3 * (⟨D, 0⟩ * (conj x3 * conj x3)) := by
      -- (A * x * conj x3)^3 = A^3 * x^3 * (conj x3)^3 = A^3 * (x3 * conj x3) * (conj x3)^2!
      have hx3_eq : x * x * x = x3 := by apply ext <;> simp [x3] <;> grind
      have hprod : (A * x * conj x3) * (A * x * conj x3) * (A * x * conj x3) =
                   A ^ 3 * ((x * x * x) * conj x3 * (conj x3 * conj x3)) := by
        apply ext <;> simp <;> grind
      show (A * x * conj x3) * (A * x * conj x3) * (A * x * conj x3) = _
      rw [hprod, hx3_eq, hD_eq]
    have h3 : (⟨4 * D * D, 0⟩ : SqrtNeg2) * Xn =
              ((⟨4, 0⟩ : SqrtNeg2) * A * x ^ 4) * (⟨D, 0⟩ * (conj x3 * conj x3)) := by
      have h4DD : (⟨4 * D * D, 0⟩ : SqrtNeg2) = (⟨4, 0⟩ : SqrtNeg2) * (⟨D, 0⟩ * ⟨D, 0⟩) := by
        apply ext <;> simp <;> grind
      rw [h4DD, ← hD_eq]
      have hx4 : x ^ 4 = x3 * x := by apply ext <;> simp [x3] <;> grind
      rw [hx4]
      show ((⟨4, 0⟩ : SqrtNeg2) * (x3 * conj x3 * (x3 * conj x3))) * (A * x * conj x3) =
           ((⟨4, 0⟩ : SqrtNeg2) * A * (x3 * x)) * (x3 * conj x3 * (conj x3 * conj x3))
      apply ext <;> simp <;> grind
    rw [h1, h2, h3, ← sub_mul, ← hAB_id]
  have hE_re : (Yn.re * Yn.re - 2 * Yn.im * Yn.im) * D =
      Xn.re * Xn.re * Xn.re - 6 * Xn.re * Xn.im * Xn.im - 4 * D * D * Xn.re := by
    have := congrArg SqrtNeg2.re hcurve; simp at this; grind
  have hE_im : (2 * Yn.re * Yn.im) * D =
      3 * Xn.re * Xn.re * Xn.im - 2 * Xn.im * Xn.im * Xn.im - 4 * D * D * Xn.im := by
    have := congrArg SqrtNeg2.im hcurve; simp at this; grind
  exact double_chord_sqrt_neg2 D Xn.re Xn.im Yn.re Yn.im hD_pos hy_ne hE_re hE_im

/-- Fermat's Last Theorem for n = 4 over Z[sqrt(-2)] (hence Q(sqrt(-2))). -/
theorem flt_four_sqrt_neg2 (x y z : SqrtNeg2) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 + y ^ 4 ≠ z ^ 4 := by
  intro heq
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero hz 2
  have h4 : z ^ 4 = (z ^ 2) ^ 2 := by apply ext <;> simp <;> grind
  rw [h4] at heq
  exact fourth_sq_sqrt_neg2 x y (z ^ 2) hx hy hz2 heq

end SqrtNeg2

end GaussianFLT
