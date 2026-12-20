/-
  GaussianFLT/Theorem2Finite.lean
  Complete, zero-sorry, pure-kernel (`decide`, ZERO `native_decide`) Lean 4 proofs of:
  1. Generic `NormEuclidean` utilities:
     - `extract_prime`: exact prime-power extraction in any norm-Euclidean UFD
     - `altSum_mod_s3_{5,7,9,11}`: exact congruence `altSum a b n ≡ n b^{n-1} - C(n,2) s b^{n-2} + C(n,3) s^2 b^{n-3} (mod s^3)`
     - `checkNotPowK` & `not_pow_of_checkNotPowK`: certified non-`k`-th-power tester via `r^k < m < (r+1)^k`
  2. Complete bounded eliminations for **Theorem 2 (`Z[sqrt(-2)]`)**:
     - `SqrtNeg2.flt_seven_bounded` (`|x|, |y|, |z| < 125`, reusing `z2_p7_abel_check`)
     - `SqrtNeg2.flt_five_bounded`  (`|x|, |y|, |z| < 3259`, via Sophie Germain mod `11 = (3+w)(3-w)`)
     - `SqrtNeg2.flt_nine_bounded`  (`|x|, |y|, |z| < 28`, via `3 = (1+w)(1-w)` Abel splitting)
     - `SqrtNeg2.flt_six_bounded`   (`|x|, |y|, |z| < 342`, via 4-factor UFD splitting `x^6 = (z-y)(z+y)(z^2+yz+y^2)(z^2-yz+y^2)`)
-/
import GaussianFLT.Basic
import GaussianFLT.AbelAndFinite

namespace GaussianFLT
open NormEuclidean

-- ============================================================================
-- PART 1: GENERIC UFD, ABEL MOD-s^3, AND CERTIFIED NON-k-TH-POWER UTILITIES
-- ============================================================================

section GenericHelpers
variable {R : Type} [NormEuclidean R]

theorem npow_add (x : R) (a : Nat) : ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by simp [pow_zero, mul_one]
  | b + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, npow_add x a b, mul_assoc]

theorem npow_mul_gen (x : R) (k : Nat) : ∀ d : Nat, x ^ (k * d) = (x ^ k) ^ d
  | 0 => by simp [pow_zero]
  | d + 1 => by rw [Nat.mul_succ, npow_add, pow_succ, npow_mul_gen x k d]

theorem neg_pow_even (a : R) : ∀ m : Nat, (-a) ^ (2 * m) = a ^ (2 * m)
  | 0 => by simp [pow_zero]
  | m + 1 => by
    have ih := neg_pow_even a m
    have h1 : (-a) ^ (2 * (m + 1)) = (-a) ^ (2 * m) * ((-a) * (-a)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 from rfl, pow_succ, pow_succ, mul_assoc]
    have h2 : a ^ (2 * (m + 1)) = a ^ (2 * m) * (a * a) := by
      rw [show 2 * (m + 1) = 2 * m + 2 from rfl, pow_succ, pow_succ, mul_assoc]
    have hsq : (-a) * (-a) = a * a := by rw [neg_mul, mul_neg, neg_neg]
    rw [h1, h2, ih, hsq]

theorem dvd_neg_right {d a : R} (h : Dvd d a) : Dvd d (-a) := by
  rcases h with ⟨k, hk⟩; exact ⟨-k, by rw [mul_neg, ← hk]⟩

theorem dvd_neg_iff {d a : R} : Dvd d (-a) ↔ Dvd d a :=
  ⟨fun h => by have := dvd_neg_right h; rw [neg_neg] at this; exact this, dvd_neg_right⟩

theorem isCoprime_neg_right {a b : R} (h : IsCoprime a b) : IsCoprime a (-b) := by
  rcases h with ⟨u, v, huv⟩; exact ⟨u, -v, by rw [mul_neg, neg_mul, neg_neg, huv]⟩

theorem isCoprime_neg_left {a b : R} (h : IsCoprime a b) : IsCoprime (-a) b := by
  rcases h with ⟨u, v, huv⟩; exact ⟨-u, v, by rw [neg_mul, mul_neg, neg_neg, huv]⟩

theorem isCoprime_mul_right {a b c : R} (hab : IsCoprime a b) (hac : IsCoprime a c) :
    IsCoprime a (b * c) := by
  rcases hab with ⟨u1, v1, h1⟩
  rcases hac with ⟨u2, v2, h2⟩
  refine ⟨u1 * u2 * a + u1 * v2 * c + v1 * u2 * b, v1 * v2, ?_⟩
  have hprod : (u1 * a + v1 * b) * (u2 * a + v2 * c) = 1 := by rw [h1, h2, mul_one]
  have t1 : u1 * a * (u2 * a) = u1 * u2 * a * a := by
    rw [mul_assoc, mul_comm a (u2 * a), ← mul_assoc u1 (u2 * a) a, ← mul_assoc u1 u2 a]
  have t2 : u1 * a * (v2 * c) = u1 * v2 * c * a := by
    rw [mul_assoc, mul_comm a (v2 * c), ← mul_assoc u1 (v2 * c) a, ← mul_assoc u1 v2 c]
  have t3 : v1 * b * (u2 * a) = v1 * u2 * b * a := by
    rw [mul_assoc, mul_comm b (u2 * a), ← mul_assoc v1 (u2 * a) b, ← mul_assoc v1 u2 a,
        mul_assoc (v1 * u2) a b, mul_comm a b, ← mul_assoc (v1 * u2) b a]
  have t4 : v1 * b * (v2 * c) = v1 * v2 * (b * c) := by
    rw [mul_assoc, mul_comm b (v2 * c), mul_assoc v2 c b, mul_comm c b, ← mul_assoc v1 v2 (b * c)]
  have hexp : (u1 * a + v1 * b) * (u2 * a + v2 * c) =
      (u1 * u2 * a + u1 * v2 * c + v1 * u2 * b) * a + v1 * v2 * (b * c) := by
    rw [left_distrib, right_distrib, right_distrib, t1, t2, t3, t4,
        right_distrib, right_distrib, add_assoc]
    rw [add_assoc (u1 * u2 * a * a + u1 * v2 * c * a)]
    rw [← add_assoc (u1 * u2 * a * a) (v1 * u2 * b * a),
        add_assoc (u1 * u2 * a * a) (u1 * v2 * c * a)]
    rw [add_assoc (u1 * u2 * a * a) (v1 * u2 * b * a),
        ← add_assoc (v1 * u2 * b * a) (u1 * v2 * c * a),
        add_comm (v1 * u2 * b * a) (u1 * v2 * c * a),
        add_assoc (u1 * v2 * c * a)]
  rw [← hexp, hprod]

private theorem mul_swap_mid {R : Type} [NormEuclidean R] (a b c d : R) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc a b (c * d), ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc a c (b * d)]

theorem isCoprime_pow_right {a b : R} (h : IsCoprime a b) : ∀ k : Nat, IsCoprime a (b ^ k)
  | 0 => by rw [pow_zero]; exact ⟨0, 1, by rw [zero_mul, one_mul, zero_add]⟩
  | k + 1 => by rw [pow_succ]; exact isCoprime_mul_right (isCoprime_pow_right h k) h

theorem irred_dvd_irred {q p : R} (hq : Irreducible q) (hp : Irreducible p) (h : Dvd q p) : Dvd p q := by
  rcases h with ⟨k, hk⟩
  have hnorm : norm q = norm p := (hp.2 q ⟨k, hk⟩).resolve_left (by have := hq.1; omega)
  have hk1 : norm k = 1 := by
    have hm : norm p = norm q * norm k := by rw [hk, norm_mul]
    rw [hnorm] at hm
    have hpos : norm p > 0 := by have := hp.1; omega
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [Nat.mul_one]; exact hm.symm)
  rcases (isUnit_iff_norm_eq_one k).mpr hk1 with ⟨ki, hki⟩
  exact ⟨ki, by rw [hk, mul_assoc, hki, mul_one]⟩

theorem isCoprime_of_irreducible_not_dvd {p a : R} (hp : Irreducible p) (hnd : ¬ Dvd p a) :
    IsCoprime p a := by
  apply isCoprime_of_no_common_divisor; intro d hdp hda
  rcases hp.2 d hdp with hd1 | hdpn
  · exact hd1
  · exfalso
    rcases hdp with ⟨k, hk⟩
    have hk1 : norm k = 1 := by
      have hm : norm p = norm d * norm k := by rw [hk, norm_mul]
      rw [hdpn] at hm
      have hpos : norm p > 0 := by have := hp.1; omega
      exact Nat.eq_of_mul_eq_mul_left hpos (by rw [Nat.mul_one]; exact hm.symm)
    rcases (isUnit_iff_norm_eq_one k).mpr hk1 with ⟨ki, hki⟩
    have hpd : Dvd p d := ⟨ki, by rw [hk, mul_assoc, hki, mul_one]⟩
    exact hnd (dvd_trans hpd hda)

theorem extract_prime_aux {π : R} (hπ : Irreducible π) :
    ∀ (M : Nat) (a : R), a ≠ 0 → norm a ≤ M →
    ∃ (e : Nat) (b : R), ¬ Dvd π b ∧ a = π ^ e * b
  | 0, a, ha, hM => by
    have : norm a = 0 := Nat.eq_zero_of_le_zero hM
    exact absurd ((norm_eq_zero a).mp this) ha
  | M + 1, a, ha, hM => by
    by_cases hdiv : Dvd π a
    · rcases hdiv with ⟨a', ha'⟩
      have ha'_ne : a' ≠ 0 := fun h0 => ha (by rw [ha', h0, mul_zero])
      have hna'_lt : norm a' < norm a := by
        have hnm : norm a = norm π * norm a' := by rw [ha', norm_mul]
        have hna'_pos : norm a' ≥ 1 := by
          have : norm a' ≠ 0 := fun h0 => ha'_ne ((norm_eq_zero a').mp h0); omega
        have : 2 * norm a' ≤ norm π * norm a' := Nat.mul_le_mul_right _ hπ.1
        omega
      rcases extract_prime_aux hπ M a' ha'_ne (by omega) with ⟨e, b, hnb, hb⟩
      exact ⟨e + 1, b, hnb, by rw [ha', hb, pow_succ, mul_comm (π ^ e) π, mul_assoc]⟩
    · exact ⟨0, a, hdiv, by rw [pow_zero, one_mul]⟩

theorem extract_prime {π : R} (hπ : Irreducible π) {a : R} (ha : a ≠ 0) :
    ∃ (e : Nat) (b : R), ¬ Dvd π b ∧ a = π ^ e * b :=
  extract_prime_aux hπ (norm a) a ha (Nat.le_refl _)

theorem mul_ne_zero' {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  cases mul_eq_zero h with | inl h0 => exact ha h0 | inr h0 => exact hb h0

theorem irred_not_dvd_one {p : R} (hp : Irreducible p) : ¬ Dvd p 1 := fun ⟨k, hk⟩ => by
  have : 1 = norm p * norm k := by rw [← norm_mul, ← hk, norm_one]
  have := (nat_mul_eq_one this.symm).1; have := hp.1; omega

theorem irred_ne_zero {p : R} (hp : Irreducible p) : p ≠ 0 := fun h0 => by
  have := hp.1; rw [h0, (norm_eq_zero 0).mpr rfl] at this; omega

/-- If `a * b = c ^ k` (`a ≠ 0`, `k ≥ 1`) and `a = f * a'` where `a'` is coprime to `f * b`,
    then `∃ u t, norm u = 1 ∧ a' = u * t ^ k`! -/
theorem split_coprime_part {k : Nat} (hk : k ≥ 1) {a b c f a' : R}
    (ha : a ≠ 0) (hfa : a = f * a') (hprod : a * b = c ^ k)
    (hcop : IsCoprime a' (f * b)) :
    ∃ (u t : R), norm u = 1 ∧ a' = u * t ^ k := by
  have ha' : a' ≠ 0 := fun h0 => ha (by rw [hfa, h0, mul_zero])
  have hprod' : a' * (f * b) = c ^ k := by
    rw [← hprod, hfa, mul_assoc, mul_comm a' (f * b), mul_assoc, mul_comm b a', ← mul_assoc]
  rcases coprime_mul_eq_pow hk ha' hcop hprod' with ⟨u, v, t, _, huv, ht, _⟩
  exact ⟨u, t, (isUnit_iff_norm_eq_one u).mp ⟨v, huv⟩, ht⟩

end GenericHelpers

-- Certified non-k-th-power checker on Nat via integer root bracketing `r^k < m < (r+1)^k`:
def findPowHi : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, hi => hi
  | fuel + 1, k, m, hi =>
    if m < hi ^ k then hi else findPowHi fuel k m (hi * 2)

def bsearchRoot : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, lo, _ => lo
  | fuel + 1, k, m, lo, hi =>
    if lo + 1 >= hi then lo
    else
      let mid := (lo + hi) / 2
      if mid ^ k <= m then bsearchRoot fuel k m mid hi
      else bsearchRoot fuel k m lo mid

def irootK (k m : Nat) : Nat :=
  let hi := findPowHi 64 k m 1
  bsearchRoot 64 k m 0 hi

def checkNotPowK (k m : Nat) : Bool :=
  let r := irootK k m
  decide (r ^ k < m) && decide (m < (r + 1) ^ k)

theorem not_pow_of_checkNotPowK {k m : Nat} (h : checkNotPowK k m = true) :
    ∀ x : Nat, x ^ k ≠ m := by
  unfold checkNotPowK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlo, hhi⟩
  intro x hx
  by_cases hle : x ≤ irootK k m
  · have : x ^ k ≤ (irootK k m) ^ k := Nat.pow_le_pow_left hle k
    omega
  · have hge : irootK k m + 1 ≤ x := by omega
    have : (irootK k m + 1) ^ k ≤ x ^ k := Nat.pow_le_pow_left hge k
    omega

theorem int_natCast_pow (n : Nat) : ∀ k : Nat, ((n ^ k : Nat) : Int) = (n : Int) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Int.natCast_mul, int_natCast_pow n k]
    rfl

-- ============================================================================
-- PART 2: THEOREM 2 — COMPLETE FINITE ELIMINATIONS OVER `Z[sqrt(-2)]`
-- ============================================================================

namespace SqrtNeg2

private theorem norm_mul_z2 (a b : SqrtNeg2) : norm (a * b) = norm a * norm b :=
  NormEuclidean.norm_mul a b

private theorem norm_pow_z2 (a : SqrtNeg2) : ∀ k : Nat, norm (a ^ k) = norm a ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, norm_mul_z2, norm_pow_z2 a k, Nat.pow_succ]

private theorem norm_neg_z2 (a : SqrtNeg2) : norm (-a) = norm a := by
  have h1 := norm_coe (-a); have h2 := norm_coe a
  have h3 : normInt (-a) = normInt a := by
    show (-a.re) * (-a.re) + 2 * ((-a.im) * (-a.im)) = a.re * a.re + 2 * (a.im * a.im); grind
  omega

private theorem norm_para_z2 (a b : SqrtNeg2) : norm (a + b) ≤ 2 * (norm a + norm b) := by
  have h1 := norm_coe (a + b); have h2 := norm_coe a; have h3 := norm_coe b
  have h4 : normInt (a + b) + normInt (a - b) = 2 * (normInt a + normInt b) := by
    show ((a.re + b.re) * (a.re + b.re) + 2 * ((a.im + b.im) * (a.im + b.im))) +
         ((a.re - b.re) * (a.re - b.re) + 2 * ((a.im - b.im) * (a.im - b.im))) =
         2 * ((a.re * a.re + 2 * (a.im * a.im)) + (b.re * b.re + 2 * (b.im * b.im))); grind
  have hnn := normInt_nonneg (a - b); omega

-- Helper: any element `x ≠ 0` can be negated to have `x.re > 0 ∨ (x.re = 0 ∧ x.im > 0)`:
theorem exists_sign_pos {x : SqrtNeg2} (hx : x ≠ 0) :
    ∃ u : SqrtNeg2, (u = 1 ∨ u = -1) ∧ ((u * x).re > 0 ∨ ((u * x).re = 0 ∧ (u * x).im > 0)) := by
  by_cases hr : x.re > 0
  · exact ⟨1, Or.inl rfl, Or.inl (by show 1 * x.re - 2 * 0 * x.im > 0; omega)⟩
  · by_cases hr0 : x.re = 0
    · by_cases hi : x.im > 0
      · exact ⟨1, Or.inl rfl, Or.inr ⟨by show 1 * x.re - 2 * 0 * x.im = 0; omega,
                                      by show 1 * x.im + 0 * x.re > 0; omega⟩⟩
      · have hi_neg : x.im < 0 := by
          by_cases hi0 : x.im = 0
          · exact absurd (ext hr0 hi0) hx
          · omega
        exact ⟨-1, Or.inr rfl, Or.inr ⟨by show (-1) * x.re - 2 * 0 * x.im = 0; omega,
                                       by show (-1) * x.im + 0 * x.re > 0; omega⟩⟩
    · exact ⟨-1, Or.inr rfl, Or.inl (by show (-1) * x.re - 2 * 0 * x.im > 0; omega)⟩

-- Generic norm-bounded disk generator & membership proof for `SqrtNeg2`:
def z2Disk (N maxA maxB : Nat) : List SqrtNeg2 :=
  (List.range (2 * maxA + 1)).flatMap fun (ia : Nat) =>
    (List.range (2 * maxB + 1)).flatMap fun (ib : Nat) =>
      let z : SqrtNeg2 := ⟨(ia : Int) - (maxA : Int), (ib : Int) - (maxB : Int)⟩
      if norm z > 0 && norm z ≤ N then [z] else []

theorem mem_z2Disk {N maxA maxB : Nat} {z : SqrtNeg2}
    (hz0 : z ≠ 0) (hnorm : norm z ≤ N)
    (ha : z.re.natAbs ≤ maxA) (hb : z.im.natAbs ≤ maxB) :
    z ∈ z2Disk N maxA maxB := by
  unfold z2Disk
  rw [List.mem_flatMap]
  refine ⟨(z.re + (maxA : Int)).toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(z.im + (maxB : Int)).toNat, List.mem_range.mpr (by omega), ?_⟩
  have h1 : (((z.re + (maxA : Int)).toNat : Int) - (maxA : Int)) = z.re := by omega
  have h2 : (((z.im + (maxB : Int)).toNat : Int) - (maxB : Int)) = z.im := by omega
  have hnpos : norm z > 0 := by
    have : norm z ≠ 0 := fun h => hz0 ((norm_eq_zero z).mp h); omega
  have hcond : (norm z > 0 && norm z ≤ N) = true := by simp [hnpos, hnorm]
  have hz_eq : (⟨(((z.re + (maxA : Int)).toNat : Int) - (maxA : Int)),
                 (((z.im + (maxB : Int)).toNat : Int) - (maxB : Int))⟩ : SqrtNeg2) = z := ext h1 h2
  dsimp only
  rw [hz_eq, hcond]; simp

-- Key irreducibles in `Z[sqrt(-2)]`:
def w2 : SqrtNeg2 := ⟨0, 1⟩
def p3 : SqrtNeg2 := ⟨1, 1⟩
def p3b : SqrtNeg2 := ⟨1, -1⟩
def fiveZ2 : SqrtNeg2 := ⟨5, 0⟩
def sevenZ2 : SqrtNeg2 := ⟨7, 0⟩
def pi11 : SqrtNeg2 := ⟨3, 1⟩
def pi11b : SqrtNeg2 := ⟨3, -1⟩

private theorem irred_of_prime_norm_z2 {p : SqrtNeg2} (hn : norm p = 2 ∨ norm p = 3 ∨ norm p = 11) :
    Irreducible p := by
  refine ⟨by change norm p > 1; omega, fun a hd => ?_⟩
  rcases hd with ⟨b, hab⟩
  have h : norm p = norm a * norm b := by rw [hab, norm_mul_z2]
  by_cases ha : norm a = 1
  · exact Or.inl ha
  · right
    have ha2 : norm a ≥ 2 := by
      have : norm a ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at h; omega
      omega
    have hb0 : norm b ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at h; omega
    have hb1 : norm b = 1 := Classical.byContradiction fun hne => by
      have hb2 : norm b ≥ 2 := by omega
      rcases hn with hn' | hn' | hn'
      · have := Nat.mul_le_mul ha2 hb2; omega
      · have := Nat.mul_le_mul ha2 hb2; omega
      · have hle : norm a ≤ 3 ∨ norm b ≤ 3 := Classical.byContradiction fun hge => by
          have := Nat.mul_le_mul (by omega : 4 ≤ norm a) (by omega : 4 ≤ norm b); omega
        rcases hle with h3 | h3
        · have : norm a = 2 ∨ norm a = 3 := by omega
          rcases this with h' | h' <;> rw [h'] at h <;> omega
        · have : norm b = 2 ∨ norm b = 3 := by omega
          rcases this with h' | h' <;> rw [h'] at h <;> omega
    change norm a = norm p; rw [h, hb1, Nat.mul_one]

theorem w2_irred : Irreducible w2 := irred_of_prime_norm_z2 (Or.inl rfl)
theorem p3_irred : Irreducible p3 := irred_of_prime_norm_z2 (Or.inr (Or.inl rfl))
theorem p3b_irred : Irreducible p3b := irred_of_prime_norm_z2 (Or.inr (Or.inl rfl))
theorem pi11_irred : Irreducible pi11 := irred_of_prime_norm_z2 (Or.inr (Or.inr rfl))
theorem pi11b_irred : Irreducible pi11b := irred_of_prime_norm_z2 (Or.inr (Or.inr rfl))

private theorem no_norm_5 (a : SqrtNeg2) : norm a ≠ 5 := by
  intro h
  have hsq : a.re * a.re + 2 * (a.im * a.im) = 5 := by have := norm_coe a; unfold normInt at this; omega
  have h1 := sq_nonneg a.re; have h2 := sq_nonneg a.im
  have hb : a.im = -1 ∨ a.im = 0 ∨ a.im = 1 := by
    by_cases hgt : a.im.natAbs ≥ 2
    · have := Nat.mul_le_mul hgt hgt; have := sq_eq_natAbs_sq a.im; omega
    · omega
  rcases hb with h0 | h0 | h0 <;> rw [h0] at hsq
  · have hnat : a.re.natAbs * a.re.natAbs = 3 := by have := sq_eq_natAbs_sq a.re; omega
    have hlt : a.re.natAbs < 2 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 2 ≤ a.re.natAbs) (by omega : 2 ≤ a.re.natAbs); omega
    have hcases : a.re.natAbs = 0 ∨ a.re.natAbs = 1 := by omega
    rcases hcases with h' | h' <;> rw [h'] at hnat <;> omega
  · have hnat : a.re.natAbs * a.re.natAbs = 5 := by have := sq_eq_natAbs_sq a.re; omega
    have hlt : a.re.natAbs < 3 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 3 ≤ a.re.natAbs) (by omega : 3 ≤ a.re.natAbs); omega
    have hcases : a.re.natAbs = 0 ∨ a.re.natAbs = 1 ∨ a.re.natAbs = 2 := by omega
    rcases hcases with h' | h' | h' <;> rw [h'] at hnat <;> omega
  · have hnat : a.re.natAbs * a.re.natAbs = 3 := by have := sq_eq_natAbs_sq a.re; omega
    have hlt : a.re.natAbs < 2 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 2 ≤ a.re.natAbs) (by omega : 2 ≤ a.re.natAbs); omega
    have hcases : a.re.natAbs = 0 ∨ a.re.natAbs = 1 := by omega
    rcases hcases with h' | h' <;> rw [h'] at hnat <;> omega

theorem five_irred : Irreducible fiveZ2 := by
  refine ⟨by decide, fun a hd => ?_⟩
  rcases hd with ⟨b, hab⟩
  have h : 25 = norm a * norm b := by have := norm_mul_z2 a b; rw [← hab] at this; exact this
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
      have ha5 : norm a ≤ 5 ∨ norm b ≤ 5 := Classical.byContradiction fun hne => by
        have := Nat.mul_le_mul (by omega : 6 ≤ norm a) (by omega : 6 ≤ norm b); omega
      rcases ha5 with hle | hle
      · have : norm a = 2 ∨ norm a = 3 ∨ norm a = 4 ∨ norm a = 5 := by omega
        rcases this with h2 | h3 | h4 | h5
        · rw [h2] at h; omega
        · rw [h3] at h; omega
        · rw [h4] at h; omega
        · exact no_norm_5 a h5
      · have : norm b = 2 ∨ norm b = 3 ∨ norm b = 4 ∨ norm b = 5 := by omega
        rcases this with h2 | h3 | h4 | h5
        · rw [h2] at h; omega
        · rw [h3] at h; omega
        · rw [h4] at h; omega
        · exact no_norm_5 b h5

private theorem no_norm_7 (a : SqrtNeg2) : norm a ≠ 7 := by
  intro h
  have hsq : a.re * a.re + 2 * (a.im * a.im) = 7 := by have := norm_coe a; unfold normInt at this; omega
  have h1 := sq_nonneg a.re; have h2 := sq_nonneg a.im
  have hb : a.im = -1 ∨ a.im = 0 ∨ a.im = 1 := by
    by_cases hgt : a.im.natAbs ≥ 2
    · have := Nat.mul_le_mul hgt hgt; have := sq_eq_natAbs_sq a.im; omega
    · omega
  rcases hb with h0 | h0 | h0 <;> rw [h0] at hsq
  · have hnat : a.re.natAbs * a.re.natAbs = 5 := by have := sq_eq_natAbs_sq a.re; omega
    have hlt : a.re.natAbs < 3 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 3 ≤ a.re.natAbs) (by omega : 3 ≤ a.re.natAbs); omega
    have hcases : a.re.natAbs = 0 ∨ a.re.natAbs = 1 ∨ a.re.natAbs = 2 := by omega
    rcases hcases with h' | h' | h' <;> rw [h'] at hnat <;> omega
  · have hnat : a.re.natAbs * a.re.natAbs = 7 := by have := sq_eq_natAbs_sq a.re; omega
    have hlt : a.re.natAbs < 3 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 3 ≤ a.re.natAbs) (by omega : 3 ≤ a.re.natAbs); omega
    have hcases : a.re.natAbs = 0 ∨ a.re.natAbs = 1 ∨ a.re.natAbs = 2 := by omega
    rcases hcases with h' | h' | h' <;> rw [h'] at hnat <;> omega
  · have hnat : a.re.natAbs * a.re.natAbs = 5 := by have := sq_eq_natAbs_sq a.re; omega
    have hlt : a.re.natAbs < 3 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul (by omega : 3 ≤ a.re.natAbs) (by omega : 3 ≤ a.re.natAbs); omega
    have hcases : a.re.natAbs = 0 ∨ a.re.natAbs = 1 ∨ a.re.natAbs = 2 := by omega
    rcases hcases with h' | h' | h' <;> rw [h'] at hnat <;> omega

theorem seven_irred : Irreducible sevenZ2 := by
  refine ⟨by decide, fun a hd => ?_⟩
  rcases hd with ⟨b, hab⟩
  have h : 49 = norm a * norm b := by have := norm_mul_z2 a b; rw [← hab] at this; exact this
  by_cases ha : norm a = 1
  · exact Or.inl ha
  · by_cases hb : norm b = 1
    · right; change norm a = 49; rw [hb, Nat.mul_one] at h; omega
    · exfalso
      have ha2 : norm a ≥ 2 := by
        have : norm a ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at h; omega
        omega
      have hb2 : norm b ≥ 2 := by
        have : norm b ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at h; omega
        omega
      have hle : norm a ≤ 7 ∨ norm b ≤ 7 := Classical.byContradiction fun hne => by
        have := Nat.mul_le_mul (by omega : 8 ≤ norm a) (by omega : 8 ≤ norm b); omega
      rcases hle with h7 | h7
      · have : norm a = 2 ∨ norm a = 3 ∨ norm a = 4 ∨ norm a = 5 ∨ norm a = 6 ∨ norm a = 7 := by omega
        rcases this with h' | h' | h' | h' | h' | h'
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · exact no_norm_7 a h'
      · have : norm b = 2 ∨ norm b = 3 ∨ norm b = 4 ∨ norm b = 5 ∨ norm b = 6 ∨ norm b = 7 := by omega
        rcases this with h' | h' | h' | h' | h' | h'
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · rw [h'] at h; omega
        · exact no_norm_7 b h'

theorem w2_dvd_iff (x : SqrtNeg2) : Dvd w2 x ↔ x.re % 2 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have hr := congrArg SqrtNeg2.re hq; simp [w2] at hr; omega
  · intro h; refine ⟨⟨x.im, -(x.re / 2)⟩, ext ?_ ?_⟩
    · show x.re = 0 * x.im - 2 * 1 * (-(x.re / 2)); omega
    · show x.im = 0 * (-(x.re / 2)) + 1 * x.im; omega

theorem p3_dvd_iff (x : SqrtNeg2) : Dvd p3 x ↔ (x.re - x.im) % 3 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have hr := congrArg SqrtNeg2.re hq; have hi := congrArg SqrtNeg2.im hq
    simp [p3] at hr hi; omega
  · intro h; refine ⟨⟨(x.re + 2 * x.im) / 3, (x.im - x.re) / 3⟩, ext ?_ ?_⟩
    · show x.re = 1 * ((x.re + 2 * x.im) / 3) - 2 * 1 * ((x.im - x.re) / 3); omega
    · show x.im = 1 * ((x.im - x.re) / 3) + 1 * ((x.re + 2 * x.im) / 3); omega

theorem p3b_dvd_iff (x : SqrtNeg2) : Dvd p3b x ↔ (x.re + x.im) % 3 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have hr := congrArg SqrtNeg2.re hq; have hi := congrArg SqrtNeg2.im hq
    simp [p3b] at hr hi; omega
  · intro h; refine ⟨⟨(x.re - 2 * x.im) / 3, (x.re + x.im) / 3⟩, ext ?_ ?_⟩
    · show x.re = 1 * ((x.re - 2 * x.im) / 3) - 2 * (-1) * ((x.re + x.im) / 3); omega
    · show x.im = 1 * ((x.re + x.im) / 3) + (-1) * ((x.re - 2 * x.im) / 3); omega

theorem pi11_dvd_iff (x : SqrtNeg2) : Dvd pi11 x ↔ (x.re - 3 * x.im) % 11 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have hr := congrArg SqrtNeg2.re hq; have hi := congrArg SqrtNeg2.im hq
    simp [pi11] at hr hi; omega
  · intro h; refine ⟨⟨(3 * x.re + 2 * x.im) / 11, (3 * x.im - x.re) / 11⟩, ext ?_ ?_⟩
    · show x.re = 3 * ((3 * x.re + 2 * x.im) / 11) - 2 * 1 * ((3 * x.im - x.re) / 11); omega
    · show x.im = 3 * ((3 * x.im - x.re) / 11) + 1 * ((3 * x.re + 2 * x.im) / 11); omega

theorem pi11b_dvd_iff (x : SqrtNeg2) : Dvd pi11b x ↔ (x.re + 3 * x.im) % 11 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have hr := congrArg SqrtNeg2.re hq; have hi := congrArg SqrtNeg2.im hq
    simp [pi11b] at hr hi; omega
  · intro h; refine ⟨⟨(3 * x.re - 2 * x.im) / 11, (x.re + 3 * x.im) / 11⟩, ext ?_ ?_⟩
    · show x.re = 3 * ((3 * x.re - 2 * x.im) / 11) - 2 * (-1) * ((x.re + 3 * x.im) / 11); omega
    · show x.im = 3 * ((x.re + 3 * x.im) / 11) + (-1) * ((3 * x.re - 2 * x.im) / 11); omega

theorem five_dvd_iff (x : SqrtNeg2) : Dvd fiveZ2 x ↔ x.re % 5 = 0 ∧ x.im % 5 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have hr := congrArg SqrtNeg2.re hq; have hi := congrArg SqrtNeg2.im hq
    simp [fiveZ2] at hr hi; omega
  · rintro ⟨hr, hi⟩; refine ⟨⟨x.re / 5, x.im / 5⟩, ext ?_ ?_⟩
    · show x.re = 5 * (x.re / 5) - 2 * 0 * (x.im / 5); omega
    · show x.im = 5 * (x.im / 5) + 0 * (x.re / 5); omega

theorem seven_dvd_iff (x : SqrtNeg2) : Dvd sevenZ2 x ↔ x.re % 7 = 0 ∧ x.im % 7 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1⟩, hq⟩
    have hr := congrArg SqrtNeg2.re hq; have hi := congrArg SqrtNeg2.im hq
    simp [sevenZ2] at hr hi; omega
  · rintro ⟨hr, hi⟩; refine ⟨⟨x.re / 7, x.im / 7⟩, ext ?_ ?_⟩
    · show x.re = 7 * (x.re / 7) - 2 * 0 * (x.im / 7); omega
    · show x.im = 7 * (x.im / 7) + 0 * (x.re / 7); omega

-- ----------------------------------------------------------------------------
-- SECTION 2A: `p = 7` IN `Z[sqrt(-2)]` (`|x|, |y|, |z| < 125`)
-- ----------------------------------------------------------------------------

private theorem altSum7_expand (s b : SqrtNeg2) :
    altSum (s - b) b 7 = sevenZ2 * b ^ 6 +
      s * (s ^ 5 - sevenZ2 * s ^ 4 * b + ⟨21, 0⟩ * s ^ 3 * b ^ 2 -
           ⟨35, 0⟩ * s ^ 2 * b ^ 3 + ⟨35, 0⟩ * s * b ^ 4 - ⟨21, 0⟩ * b ^ 5) := by
  apply ext <;> simp [altSum, sevenZ2] <;> grind

private theorem abel_coprime_7 {a b : SqrtNeg2} (hcop : IsCoprime a b) (hn7 : ¬ Dvd sevenZ2 (a + b)) :
    IsCoprime (a + b) (altSum a b 7) := by
  apply isCoprime_of_no_common_divisor; intro d hd1 hd2
  by_cases h1 : norm d = 1
  · exact h1
  · exfalso
    have hd0 : d ≠ 0 := fun h0 => by
      subst h0; rcases hd1 with ⟨k, hk⟩; rw [zero_mul] at hk
      exact hn7 (by rw [hk]; exact dvd_zero sevenZ2)
    have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
    rcases exists_irreducible_dvd hd_gt with ⟨q, hq, hqd⟩
    have hq1 : Dvd q (a + b) := dvd_trans hqd hd1
    have hq2 : Dvd q (altSum a b 7) := dvd_trans hqd hd2
    have hq_7b6 : Dvd q (sevenZ2 * b ^ 6) := by
      have ha_eq : a = (a + b) - b := by apply ext <;> simp <;> omega
      have hexp := altSum7_expand (a + b) b
      rw [← ha_eq] at hexp
      have hdiff : sevenZ2 * b ^ 6 = altSum a b 7 -
        (a + b) * ((a + b) ^ 5 - sevenZ2 * (a + b) ^ 4 * b + ⟨21, 0⟩ * (a + b) ^ 3 * b ^ 2 -
          ⟨35, 0⟩ * (a + b) ^ 2 * b ^ 3 + ⟨35, 0⟩ * (a + b) * b ^ 4 - ⟨21, 0⟩ * b ^ 5) := by
        rw [hexp]; apply ext <;> simp <;> omega
      rw [hdiff]; exact dvd_sub hq2 (dvd_mul_of_dvd_left hq1 _)
    cases irreducible_dvd_mul hq hq_7b6 with
    | inl hq7 => exact hn7 (dvd_trans (irred_dvd_irred hq seven_irred hq7) hq1)
    | inr hqb6 =>
      have hqb : Dvd q b := irreducible_dvd_pow hq hqb6
      have hqa : Dvd q a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hq1 hqb
      rcases hcop with ⟨u, v, huv⟩
      exact irred_not_dvd_one hq (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqa u) (dvd_mul_of_dvd_right hqb v))

private theorem abel_div_7 {a b c : SqrtNeg2} (hcop : IsCoprime a b) (h7 : Dvd sevenZ2 (a + b))
    (hprod : (a + b) * altSum a b 7 = c ^ 7) : Dvd (sevenZ2 ^ 6) (a + b) := by
  have h7c : Dvd sevenZ2 c := irreducible_dvd_pow seven_irred (by rw [← hprod]; exact dvd_mul_of_dvd_left h7 _)
  have h77 : Dvd (sevenZ2 ^ 7) ((a + b) * altSum a b 7) := by
    rw [hprod]; rcases h7c with ⟨c', hc'⟩; exact ⟨c' ^ 7, by rw [hc', mul_pow]⟩
  have h7nb : ¬ Dvd sevenZ2 b := fun h7b => by
    have h7a : Dvd sevenZ2 a := by
      have : a = (a + b) - b := by apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub h7 h7b
    rcases hcop with ⟨u, v, huv⟩
    exact irred_not_dvd_one seven_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h7a u) (dvd_mul_of_dvd_right h7b v))
  rcases h7 with ⟨k, hk⟩
  have h7_alt : ∃ q : SqrtNeg2, altSum a b 7 = sevenZ2 * q ∧ ¬ Dvd sevenZ2 q := by
    have ha_eq : a = sevenZ2 * k - b := by rw [← hk]; apply ext <;> simp <;> omega
    have hexp := altSum7_expand (sevenZ2 * k) b
    rw [← ha_eq] at hexp
    let R := k * (sevenZ2 ^ 4 * k ^ 5 - sevenZ2 ^ 4 * k ^ 4 * b + ⟨3, 0⟩ * sevenZ2 ^ 3 * k ^ 3 * b ^ 2 -
                  ⟨5, 0⟩ * sevenZ2 ^ 2 * k ^ 2 * b ^ 3 + ⟨5, 0⟩ * sevenZ2 * k * b ^ 4 - ⟨3, 0⟩ * b ^ 5)
    have hR : altSum a b 7 = sevenZ2 * (b ^ 6 + sevenZ2 * R) := by
      rw [hexp]; apply ext <;> simp [R, sevenZ2, pow_succ, pow_zero] <;> grind
    refine ⟨b ^ 6 + sevenZ2 * R, hR, fun h7q => h7nb ?_⟩
    have h7b6 : Dvd sevenZ2 (b ^ 6) := by
      have : b ^ 6 = (b ^ 6 + sevenZ2 * R) - sevenZ2 * R := by apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub h7q ⟨R, rfl⟩
    exact irreducible_dvd_pow seven_irred h7b6
  rcases h7_alt with ⟨q, hq, h7nq⟩
  have h75 : Dvd (sevenZ2 ^ 5) (k * q) := by
    rcases h77 with ⟨t, ht⟩; refine ⟨t, ?_⟩
    have hmul : sevenZ2 ^ 2 * (k * q) = sevenZ2 ^ 2 * (sevenZ2 ^ 5 * t) := by
      have h1 : sevenZ2 ^ 2 * (k * q) = (sevenZ2 * k) * (sevenZ2 * q) := by apply ext <;> simp [sevenZ2] <;> grind
      have h2 : sevenZ2 ^ 2 * (sevenZ2 ^ 5 * t) = sevenZ2 ^ 7 * t := by apply ext <;> simp [sevenZ2] <;> grind
      rw [h1, ← hk, ← hq, ht, h2]
    exact mul_left_cancel (by decide : sevenZ2 ^ 2 ≠ 0) hmul
  rcases pow_dvd_of_pow_dvd_mul seven_irred h7nq 5 h75 with ⟨k', hk'⟩
  exact ⟨k', by rw [hk, hk', show sevenZ2 ^ 6 = sevenZ2 * sevenZ2 ^ 5 from by rw [pow_succ, mul_comm], mul_assoc]⟩

private theorem mem_z2Disk4 {t : SqrtNeg2} (ht0 : t ≠ 0) (ht : norm t ≤ 4) : t ∈ z2Disk4 := by
  have hsq : t.re * t.re + 2 * (t.im * t.im) ≤ 4 := by have := norm_coe t; unfold normInt at this; omega
  have hr : t.re = -2 ∨ t.re = -1 ∨ t.re = 0 ∨ t.re = 1 ∨ t.re = 2 := by
    by_cases hgt : t.re.natAbs ≥ 3
    · have := Nat.mul_le_mul hgt hgt; have := sq_eq_natAbs_sq t.re; have := sq_nonneg t.im; omega
    · omega
  have hi : t.im = -1 ∨ t.im = 0 ∨ t.im = 1 := by
    by_cases hgt : t.im.natAbs ≥ 2
    · have := Nat.mul_le_mul hgt hgt; have := sq_eq_natAbs_sq t.im; have := sq_nonneg t.re; omega
    · omega
  rcases t with ⟨r, i⟩; simp at hr hi hsq
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl
  all_goals first | decide | omega | exact absurd rfl ht0

private theorem mem_z2Disk4Pos {t : SqrtNeg2} (hpos : t.re > 0 ∨ (t.re = 0 ∧ t.im > 0)) (ht : norm t ≤ 4) :
    t ∈ z2Disk4Pos := by
  have ht0 : t ≠ 0 := fun h => by subst h; simp at hpos
  have hm := mem_z2Disk4 ht0 ht
  simp only [z2Disk4, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | (simp at hpos)

/-- **Complete Formal Elimination of `p = 7` over `Z[sqrt(-2)]` below cutoff `|x|,|y|,|z| < 125`**! -/
theorem flt_seven_bounded {x y z : SqrtNeg2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 125 * 125) (hby : norm y < 125 * 125) (hbz : norm z < 125 * 125)
    (heq : x ^ 7 + y ^ 7 = z ^ 7) : False := by
  let w : SqrtNeg2 := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 125 * 125 := by rw [norm_neg_z2]; exact hbz
  have hsym : x ^ 7 + y ^ 7 + w ^ 7 = 0 := by
    have : w ^ 7 = (-(z ^ 7) : SqrtNeg2) := neg_pow_odd z 3
    rw [this, ← heq, add_neg_cancel]
  have hyw : IsCoprime y w := isCoprime_neg_right hyz
  have hwx : IsCoprime w x := isCoprime_neg_left hzx
  have extract : ∀ {u v r : SqrtNeg2}, u ≠ 0 → v ≠ 0 → r ≠ 0 → IsCoprime u v →
      norm u < 125 * 125 → norm v < 125 * 125 → u ^ 7 + v ^ 7 + r ^ 7 = 0 →
      ∃ t : SqrtNeg2, t ≠ 0 ∧ norm t ≤ 4 ∧ u + v = t ^ 7 := by
    intro u v r _ _ hr hcop hu hv h0
    have hprod : (u + v) * altSum u v 7 = (-r) ^ 7 := by
      rw [mul_altSum_odd u v 3, neg_pow_odd r 3]
      change u ^ 7 + v ^ 7 = -(r ^ 7)
      have hr' := congrArg SqrtNeg2.re h0; have hi' := congrArg SqrtNeg2.im h0
      simp only [re_add, im_add] at hr' hi'
      change _ = (0 : Int) at hr' hi'
      apply ext <;> simp only [re_add, im_add, re_neg, im_neg] <;> omega
    have hsum_ne : u + v ≠ 0 := fun h0' => by
      rw [h0', zero_mul] at hprod
      exact pow_ne_zero (fun h => hr (by rw [← neg_neg r, h, neg_zero'])) 7 hprod.symm
    have hsum_bd : norm (u + v) < 4 * 125 * 125 := by have := norm_para_z2 u v; omega
    have hn7 : ¬ Dvd sevenZ2 (u + v) := fun h7 => by
      rcases abel_div_7 hcop h7 hprod with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0' => hsum_ne (by rw [hq, h0', mul_zero])
      have hnq : norm q ≥ 1 := by have : norm q ≠ 0 := fun h0' => hq_ne ((norm_eq_zero q).mp h0'); omega
      have hnm : norm (u + v) = norm (sevenZ2 ^ 6) * norm q := by rw [hq, norm_mul_z2]
      have h496 : norm (sevenZ2 ^ 6) = 49 ^ 6 := by decide
      rw [h496] at hnm
      have := Nat.mul_le_mul_left (49 ^ 6) hnq; omega
    have hcop_f := abel_coprime_7 hcop hn7
    rcases coprime_mul_eq_pow (k := 7) (by omega) hsum_ne hcop_f hprod with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_1 : norm u0 = 1 := (isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩
    have hu0_7 : u0 ^ 7 = u0 := by rcases unit_cases hu0_1 with rfl | rfl <;> rfl
    let t := u0 * t0
    have ht_eq : u + v = t ^ 7 := by rw [htu0, ← hu0_7, ← mul_pow]
    have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht_eq, h0']; decide)
    have ht_bd : norm t ≤ 4 := Classical.byContradiction fun hgt => by
      have h5 : norm t ≥ 5 := by omega
      have h57 : 5 ^ 7 ≤ norm t ^ 7 := Nat.pow_le_pow_left h5 7
      have hnm : norm (u + v) = norm t ^ 7 := by rw [ht_eq, norm_pow_z2]
      omega
    exact ⟨t, ht_ne, ht_bd, ht_eq⟩
  rcases extract hy hw hx hyw hby hbw (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) with ⟨ta, hta_ne, hta_bd, hta⟩
  rcases extract hw hx hy hwx hbw hbx (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) with ⟨tb, htb_ne, htb_bd, htb⟩
  rcases extract hx hy hw hxy hbx hby hsym with ⟨tc, htc_ne, htc_bd, htc⟩
  rcases exists_sign_pos hta_ne with ⟨u, hu, hpos⟩
  have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
  have hu7 : u ^ 7 = u := by rcases hu with rfl | rfl <;> rfl
  have hu_ne : u ≠ 0 := fun h0 => by rcases hu with rfl | rfl <;> exact absurd h0 (by decide)
  let x' := u * x; let y' := u * y; let w' := u * w
  let ta' := u * ta; let tb' := u * tb; let tc' := u * tc
  have hx' : x' ≠ 0 := mul_ne_zero' hu_ne hx
  have hy' : y' ≠ 0 := mul_ne_zero' hu_ne hy
  have hw' : w' ≠ 0 := mul_ne_zero' hu_ne hw
  have hta'_eq : y' + w' = ta' ^ 7 := by rw [← left_distrib, hta, ← hu7, ← mul_pow]
  have htb'_eq : w' + x' = tb' ^ 7 := by rw [← left_distrib, htb, ← hu7, ← mul_pow]
  have htc'_eq : x' + y' = tc' ^ 7 := by rw [← left_distrib, htc, ← hu7, ← mul_pow]
  have hta'_bd : norm ta' ≤ 4 := by rw [norm_mul_z2, hu1, Nat.one_mul]; exact hta_bd
  have htb'_bd : norm tb' ≤ 4 := by rw [norm_mul_z2, hu1, Nat.one_mul]; exact htb_bd
  have htc'_bd : norm tc' ≤ 4 := by rw [norm_mul_z2, hu1, Nat.one_mul]; exact htc_bd
  have hsym' : x' ^ 7 + y' ^ 7 + w' ^ 7 = 0 := by
    have : x' ^ 7 + y' ^ 7 + w' ^ 7 = u ^ 7 * (x ^ 7 + y ^ 7 + w ^ 7) := by
      simp only [x', y', w', mul_pow, left_distrib]
    rw [this, hsym, mul_zero]
  have hsx : ta' ^ 7 ∈ z2Disk4Pos.map (fun t => t ^ 7) := List.mem_map.mpr ⟨ta', mem_z2Disk4Pos hpos hta'_bd, rfl⟩
  have hsy : tb' ^ 7 ∈ z2Disk4.map (fun t => t ^ 7) := List.mem_map.mpr ⟨tb', mem_z2Disk4 (mul_ne_zero' hu_ne htb_ne) htb'_bd, rfl⟩
  have hsz : tc' ^ 7 ∈ z2Disk4.map (fun t => t ^ 7) := List.mem_map.mpr ⟨tc', mem_z2Disk4 (mul_ne_zero' hu_ne htc_ne) htc'_bd, rfl⟩
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp z2_p7_abel_check _ hsx) _ hsy) _ hsz
  unfold checkZ2Abel7 at hchk; dsimp only at hchk
  rw [← hta'_eq, ← htb'_eq, ← htc'_eq] at hchk
  have hr1 : (w' + x').re + (x' + y').re - (y' + w').re = 2 * x'.re := by simp only [re_add]; omega
  have hi1 : (w' + x').im + (x' + y').im - (y' + w').im = 2 * x'.im := by simp only [im_add]; omega
  have hr2 : (x' + y').re + (y' + w').re - (w' + x').re = 2 * y'.re := by simp only [re_add]; omega
  have hi2 : (x' + y').im + (y' + w').im - (w' + x').im = 2 * y'.im := by simp only [im_add]; omega
  have hr3 : (y' + w').re + (w' + x').re - (x' + y').re = 2 * w'.re := by simp only [re_add]; omega
  have hi3 : (y' + w').im + (w' + x').im - (x' + y').im = 2 * w'.im := by simp only [im_add]; omega
  rw [hr1, hi1, hr2, hi2, hr3, hi3] at hchk
  have hm1 : (2 * x'.re) % 2 = 0 := by omega
  have hm2 : (2 * x'.im) % 2 = 0 := by omega
  have hdx : (⟨(2 * x'.re) / 2, (2 * x'.im) / 2⟩ : SqrtNeg2) = x' := by apply ext <;> simp <;> omega
  have hdy : (⟨(2 * y'.re) / 2, (2 * y'.im) / 2⟩ : SqrtNeg2) = y' := by apply ext <;> simp <;> omega
  have hdz : (⟨(2 * w'.re) / 2, (2 * w'.im) / 2⟩ : SqrtNeg2) = w' := by apply ext <;> simp <;> omega
  simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
             beq_false_of_ne hx', beq_false_of_ne hy', beq_false_of_ne hw',
             Bool.or_self, Bool.false_eq_true, hsym', bne_self_eq_false] at hchk

-- ----------------------------------------------------------------------------
-- SECTION 2B: `p = 5` IN `Z[sqrt(-2)]` (`|x|, |y|, |z| < 3259`, SOPHIE GERMAIN MOD 11)
-- ----------------------------------------------------------------------------

private theorem pow5_mod11_z2 :
    (List.range 11).all (fun a => (List.range 11).all (fun b => (List.range 11).all (fun c =>
      if a == 0 || b == 0 || c == 0 then true
      else ((a ^ 5 + b ^ 5 + c ^ 5) % 11 != 0)))) = true := by decide

private theorem mod11_ring_p (x y : SqrtNeg2) :
    ((x * y).re - 3 * (x * y).im) % 11 =
    (((x.re - 3 * x.im) % 11) * ((y.re - 3 * y.im) % 11)) % 11 := by
  have hid : (x * y).re - 3 * (x * y).im =
      (x.re - 3 * x.im) * (y.re - 3 * y.im) - 11 * (x.im * y.im) := by
    simp only [re_mul, im_mul]; grind
  rw [hid, Int.sub_emod, Int.mul_emod_right 11, Int.sub_zero, Int.emod_emod, Int.mul_emod]

private theorem mod11_ring_m (x y : SqrtNeg2) :
    ((x * y).re + 3 * (x * y).im) % 11 =
    (((x.re + 3 * x.im) % 11) * ((y.re + 3 * y.im) % 11)) % 11 := by
  have hid : (x * y).re + 3 * (x * y).im =
      (x.re + 3 * x.im) * (y.re + 3 * y.im) - 11 * (x.im * y.im) := by
    simp only [re_mul, im_mul]; grind
  rw [hid, Int.sub_emod, Int.mul_emod_right 11, Int.sub_zero, Int.emod_emod, Int.mul_emod]

private theorem mod11_pow5_p (x : SqrtNeg2) :
    ((x ^ 5).re - 3 * (x ^ 5).im) % 11 = (((x.re - 3 * x.im) % 11) ^ 5) % 11 := by
  have h5 : x ^ 5 = x * (x * (x * (x * x))) := by
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, mul_assoc, mul_assoc]
  rw [h5, mod11_ring_p, mod11_ring_p, mod11_ring_p, mod11_ring_p]
  generalize (x.re - 3 * x.im) % 11 = r
  have hstep : ∀ a b : Int, (a * (b % 11)) % 11 = (a * b) % 11 := fun a b => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [hstep r (r * r), hstep r (r * (r * r)), hstep r (r * (r * (r * r)))]
  have hr5 : r * (r * (r * (r * r))) = r ^ 5 := by grind
  rw [hr5]

private theorem mod11_pow5_m (x : SqrtNeg2) :
    ((x ^ 5).re + 3 * (x ^ 5).im) % 11 = (((x.re + 3 * x.im) % 11) ^ 5) % 11 := by
  have h5 : x ^ 5 = x * (x * (x * (x * x))) := by
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, mul_assoc, mul_assoc]
  rw [h5, mod11_ring_m, mod11_ring_m, mod11_ring_m, mod11_ring_m]
  generalize (x.re + 3 * x.im) % 11 = r
  have hstep : ∀ a b : Int, (a * (b % 11)) % 11 = (a * b) % 11 := fun a b => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [hstep r (r * r), hstep r (r * (r * r)), hstep r (r * (r * (r * r)))]
  have hr5 : r * (r * (r * (r * r))) = r ^ 5 := by grind
  rw [hr5]

theorem sophie_germain_mod11 {a b c : SqrtNeg2} (h : a ^ 5 + b ^ 5 + c ^ 5 = 0) :
    (Dvd pi11 a ∨ Dvd pi11 b ∨ Dvd pi11 c) ∧ (Dvd pi11b a ∨ Dvd pi11b b ∨ Dvd pi11b c) := by
  have check_nat : ∀ r1 r2 r3 : Nat, r1 < 11 → r2 < 11 → r3 < 11 →
      (r1 ^ 5 + r2 ^ 5 + r3 ^ 5) % 11 = 0 → r1 = 0 ∨ r2 = 0 ∨ r3 = 0 := by
    intro r1 r2 r3 h1 h2 h3 hsum
    have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pow5_mod11_z2 r1 (List.mem_range.mpr h1)) r2 (List.mem_range.mpr h2)) r3 (List.mem_range.mpr h3)
    by_cases hz : r1 = 0 ∨ r2 = 0 ∨ r3 = 0
    · exact hz
    · have hne1 : r1 ≠ 0 := fun h' => hz (Or.inl h')
      have hne2 : r2 ≠ 0 := fun h' => hz (Or.inr (Or.inl h'))
      have hne3 : r3 ≠ 0 := fun h' => hz (Or.inr (Or.inr h'))
      simp [hne1, hne2, hne3, hsum] at hc
  constructor
  · have hr := congrArg SqrtNeg2.re h; have hi := congrArg SqrtNeg2.im h
    simp only [re_add, im_add] at hr hi; change _ = (0 : Int) at hr hi
    have hsum0 : ((a ^ 5).re - 3 * (a ^ 5).im) + ((b ^ 5).re - 3 * (b ^ 5).im) +
                 ((c ^ 5).re - 3 * (c ^ 5).im) = 0 := by omega
    have hm : (((a.re - 3 * a.im) % 11) ^ 5 + ((b.re - 3 * b.im) % 11) ^ 5 +
               ((c.re - 3 * c.im) % 11) ^ 5) % 11 = 0 := by
      have ha := mod11_pow5_p a; have hb := mod11_pow5_p b; have hc := mod11_pow5_p c
      omega
    let r1 := ((a.re - 3 * a.im) % 11).toNat
    let r2 := ((b.re - 3 * b.im) % 11).toNat
    let r3 := ((c.re - 3 * c.im) % 11).toNat
    have hr1 : (r1 : Int) = (a.re - 3 * a.im) % 11 := Int.toNat_of_nonneg (by omega)
    have hr2 : (r2 : Int) = (b.re - 3 * b.im) % 11 := Int.toNat_of_nonneg (by omega)
    have hr3 : (r3 : Int) = (c.re - 3 * c.im) % 11 := Int.toNat_of_nonneg (by omega)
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
  · have hr := congrArg SqrtNeg2.re h; have hi := congrArg SqrtNeg2.im h
    simp only [re_add, im_add] at hr hi; change _ = (0 : Int) at hr hi
    have hsum0 : ((a ^ 5).re + 3 * (a ^ 5).im) + ((b ^ 5).re + 3 * (b ^ 5).im) +
                 ((c ^ 5).re + 3 * (c ^ 5).im) = 0 := by omega
    have hm : (((a.re + 3 * a.im) % 11) ^ 5 + ((b.re + 3 * b.im) % 11) ^ 5 +
               ((c.re + 3 * c.im) % 11) ^ 5) % 11 = 0 := by
      have ha := mod11_pow5_m a; have hb := mod11_pow5_m b; have hc := mod11_pow5_m c
      omega
    let r1 := ((a.re + 3 * a.im) % 11).toNat
    let r2 := ((b.re + 3 * b.im) % 11).toNat
    let r3 := ((c.re + 3 * c.im) % 11).toNat
    have hr1 : (r1 : Int) = (a.re + 3 * a.im) % 11 := Int.toNat_of_nonneg (by omega)
    have hr2 : (r2 : Int) = (b.re + 3 * b.im) % 11 := Int.toNat_of_nonneg (by omega)
    have hr3 : (r3 : Int) = (c.re + 3 * c.im) % 11 := Int.toNat_of_nonneg (by omega)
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

private theorem altSum5_expand (s b : SqrtNeg2) :
    altSum (s - b) b 5 = fiveZ2 * b ^ 4 +
      s * (s ^ 3 - fiveZ2 * s ^ 2 * b + ⟨10, 0⟩ * s * b ^ 2 - ⟨10, 0⟩ * b ^ 3) := by
  apply ext <;> simp [altSum, fiveZ2] <;> grind

private theorem abel_split_5 {a b c : SqrtNeg2} (hc : c ≠ 0) (hcop : IsCoprime a b)
    (hprod : (a + b) * altSum a b 5 = (-c) ^ 5) :
    (¬ Dvd fiveZ2 (a + b) ∧ ∃ t : SqrtNeg2, a + b = t ^ 5) ∨
    (Dvd fiveZ2 (a + b) ∧ ∃ t : SqrtNeg2, a + b = ⟨625, 0⟩ * t ^ 5) := by
  have hsum_ne : a + b ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod
    exact pow_ne_zero (fun h => hc (by rw [← neg_neg c, h, neg_zero'])) 5 hprod.symm
  have hno_other : ∀ q : SqrtNeg2, Irreducible q → Dvd q (a + b) → Dvd q (altSum a b 5) → Dvd fiveZ2 q := by
    intro q hq hq1 hq2
    have hq_5b4 : Dvd q (fiveZ2 * b ^ 4) := by
      have ha_eq : a = (a + b) - b := by apply ext <;> simp <;> omega
      have hexp := altSum5_expand (a + b) b; rw [← ha_eq] at hexp
      have hdiff : fiveZ2 * b ^ 4 = altSum a b 5 -
        (a + b) * ((a + b) ^ 3 - fiveZ2 * (a + b) ^ 2 * b + ⟨10, 0⟩ * (a + b) * b ^ 2 - ⟨10, 0⟩ * b ^ 3) := by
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
  by_cases h5 : Dvd fiveZ2 (a + b)
  · right; refine ⟨h5, ?_⟩
    have h5c : Dvd fiveZ2 (-c) := irreducible_dvd_pow five_irred (by rw [← hprod]; exact dvd_mul_of_dvd_left h5 _)
    rcases h5c with ⟨c', hc'⟩
    have h55 : Dvd (fiveZ2 ^ 5) ((a + b) * altSum a b 5) := by
      rw [hprod]; exact ⟨c' ^ 5, by rw [hc', mul_pow]⟩
    have h5nb : ¬ Dvd fiveZ2 b := fun h5b => by
      have h5a : Dvd fiveZ2 a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h5 h5b
      rcases hcop with ⟨u, v, huv⟩
      exact irred_not_dvd_one five_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h5a u) (dvd_mul_of_dvd_right h5b v))
    rcases h5 with ⟨k, hk⟩
    have h5_alt : ∃ q : SqrtNeg2, altSum a b 5 = fiveZ2 * q ∧ ¬ Dvd fiveZ2 q := by
      have ha_eq : a = fiveZ2 * k - b := by rw [← hk]; apply ext <;> simp <;> omega
      have hexp := altSum5_expand (fiveZ2 * k) b; rw [← ha_eq] at hexp
      let R := k * (fiveZ2 ^ 2 * k ^ 3 - fiveZ2 ^ 2 * k ^ 2 * b + ⟨2, 0⟩ * fiveZ2 * k * b ^ 2 - ⟨2, 0⟩ * b ^ 3)
      have hR : altSum a b 5 = fiveZ2 * (b ^ 4 + fiveZ2 * R) := by
        rw [hexp]; apply ext <;> simp [R, fiveZ2] <;> grind
      refine ⟨b ^ 4 + fiveZ2 * R, hR, fun h5q => h5nb ?_⟩
      have h5b4 : Dvd fiveZ2 (b ^ 4) := by
        have : b ^ 4 = (b ^ 4 + fiveZ2 * R) - fiveZ2 * R := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h5q ⟨R, rfl⟩
      exact irreducible_dvd_pow five_irred h5b4
    rcases h5_alt with ⟨q, hq, h5nq⟩
    have h53 : Dvd (fiveZ2 ^ 3) (k * q) := by
      rcases h55 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have hmul : fiveZ2 ^ 2 * (k * q) = fiveZ2 ^ 2 * (fiveZ2 ^ 3 * t) := by
        have h1 : fiveZ2 ^ 2 * (k * q) = (fiveZ2 * k) * (fiveZ2 * q) := by apply ext <;> simp [fiveZ2] <;> grind
        have h2 : fiveZ2 ^ 2 * (fiveZ2 ^ 3 * t) = fiveZ2 ^ 5 * t := by apply ext <;> simp [fiveZ2] <;> grind
        rw [h1, ← hk, ← hq, ht, h2]
      exact mul_left_cancel (by decide : fiveZ2 ^ 2 ≠ 0) hmul
    rcases pow_dvd_of_pow_dvd_mul five_irred h5nq 3 h53 with ⟨s', hs'⟩
    have hs'_eq : a + b = fiveZ2 ^ 4 * s' := by
      rw [hk, hs', show fiveZ2 ^ 4 = fiveZ2 * fiveZ2 ^ 3 from by rw [pow_succ, mul_comm], mul_assoc]
    have hs'_ne : s' ≠ 0 := fun h0 => hsum_ne (by rw [hs'_eq, h0, mul_zero])
    have hcop_sq : IsCoprime s' q := by
      apply isCoprime_of_no_common_divisor; intro d hds hdq
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hds with ⟨m, hm⟩; rw [zero_mul] at hm; exact hs'_ne hm
        have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
        rcases exists_irreducible_dvd hd_gt with ⟨r, hr, hrd⟩
        have hr1 : Dvd r (a + b) := dvd_trans (dvd_trans hrd hds) ⟨fiveZ2 ^ 4, by rw [hs'_eq, mul_comm]⟩
        have hr2 : Dvd r (altSum a b 5) := dvd_trans (dvd_trans hrd hdq) ⟨fiveZ2, by rw [hq, mul_comm]⟩
        exact h5nq (dvd_trans (hno_other r hr hr1 hr2) (dvd_trans hrd hdq))
    have hprod' : s' * q = c' ^ 5 := by
      have hmul : fiveZ2 ^ 5 * (s' * q) = fiveZ2 ^ 5 * (c' ^ 5) := by
        have h1 : fiveZ2 ^ 5 * (s' * q) = (fiveZ2 ^ 4 * s') * (fiveZ2 * q) := by apply ext <;> simp [fiveZ2] <;> grind
        rw [h1, ← hs'_eq, ← hq, hprod, hc', mul_pow]
      exact mul_left_cancel (by decide : fiveZ2 ^ 5 ≠ 0) hmul
    rcases coprime_mul_eq_pow (k := 5) (by omega) hs'_ne hcop_sq hprod' with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_5 : u0 ^ 5 = u0 := by rcases unit_cases ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with rfl | rfl <;> rfl
    refine ⟨u0 * t0, ?_⟩
    rw [hs'_eq, htu0, mul_pow, hu0_5, show fiveZ2 ^ 4 = ⟨625, 0⟩ from rfl]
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

def z2Disk33 : List SqrtNeg2 := z2Disk 33 5 4
def z2Disk33Pos : List SqrtNeg2 :=
  z2Disk33.filter (fun z => decide (z.re > 0) || (decide (z.re = 0) && decide (z.im > 0)))
def z2Disk2 : List SqrtNeg2 := z2Disk 2 1 1
def z2Disk2Pos : List SqrtNeg2 :=
  z2Disk2.filter (fun z => decide (z.re > 0) || (decide (z.re = 0) && decide (z.im > 0)))

private theorem mem_z2Disk33 {z : SqrtNeg2} (hz0 : z ≠ 0) (hn : norm z ≤ 33) : z ∈ z2Disk33 := by
  have hsq : z.re * z.re + 2 * (z.im * z.im) ≤ 33 := by have := norm_coe z; unfold normInt at this; omega
  have ha : z.re.natAbs ≤ 5 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 6 ≤ z.re.natAbs) (by omega : 6 ≤ z.re.natAbs)
    have := sq_eq_natAbs_sq z.re; have := sq_nonneg z.im; omega
  have hb : z.im.natAbs ≤ 4 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 5 ≤ z.im.natAbs) (by omega : 5 ≤ z.im.natAbs)
    have := sq_eq_natAbs_sq z.im; have := sq_nonneg z.re; omega
  exact mem_z2Disk hz0 hn ha hb

private theorem mem_z2Disk2 {z : SqrtNeg2} (hz0 : z ≠ 0) (hn : norm z ≤ 2) : z ∈ z2Disk2 := by
  have hsq : z.re * z.re + 2 * (z.im * z.im) ≤ 2 := by have := norm_coe z; unfold normInt at this; omega
  have ha : z.re.natAbs ≤ 1 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 2 ≤ z.re.natAbs) (by omega : 2 ≤ z.re.natAbs)
    have := sq_eq_natAbs_sq z.re; have := sq_nonneg z.im; omega
  have hb : z.im.natAbs ≤ 1 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 2 ≤ z.im.natAbs) (by omega : 2 ≤ z.im.natAbs)
    have := sq_eq_natAbs_sq z.im; have := sq_nonneg z.re; omega
  exact mem_z2Disk hz0 hn ha hb

def z2S5Pos : List SqrtNeg2 :=
  z2Disk33Pos.map (fun t => t ^ 5) ++ z2Disk2Pos.map (fun t => (⟨625, 0⟩ : SqrtNeg2) * t ^ 5)

def z2S5All : List SqrtNeg2 :=
  z2Disk33.map (fun t => t ^ 5) ++ z2Disk2.map (fun t => (⟨625, 0⟩ : SqrtNeg2) * t ^ 5)

def res11P (z : SqrtNeg2) : Nat := ((z.re - 3 * z.im) % 11).toNat
def res11M (z : SqrtNeg2) : Nat := ((z.re + 3 * z.im) % 11).toNat

def z2S5PosR : List (SqrtNeg2 × Nat × Nat) :=
  z2S5Pos.map (fun z => (z, res11P z, res11M z))

def z2S5AllR : List (SqrtNeg2 × Nat × Nat) :=
  z2S5All.map (fun z => (z, res11P z, res11M z))

def z2Buckets11P : List (List (SqrtNeg2 × Nat)) :=
  (List.range 11).map fun (rp : Nat) =>
    (z2S5AllR.filter (fun t => t.2.1 == rp)).map (fun t => (t.1, t.2.2))

private theorem getD_map_range {α : Type} (f : Nat → α) (n i : Nat) (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem mem_z2Buckets11P {z : SqrtNeg2} (hz : z ∈ z2S5All) :
    (z, res11M z) ∈ z2Buckets11P.getD (res11P z) [] := by
  have hp : res11P z < 11 := by unfold res11P; omega
  unfold z2Buckets11P
  rw [getD_map_range _ 11 (res11P z) hp []]
  refine List.mem_map.mpr ⟨(z, res11P z, res11M z), ?_, rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z, hz, rfl⟩, by simp⟩

def checkZ2Abel5Core (sx sy sz : SqrtNeg2) : Bool :=
  let tx_re := sy.re + sz.re - sx.re
  let tx_im := sy.im + sz.im - sx.im
  if tx_re % 2 == 0 && tx_im % 2 == 0 then
    let x : SqrtNeg2 := ⟨tx_re / 2, tx_im / 2⟩
    let y : SqrtNeg2 := ⟨(sz.re + sx.re - sy.re) / 2, (sz.im + sx.im - sy.im) / 2⟩
    let z : SqrtNeg2 := ⟨(sx.re + sy.re - sz.re) / 2, (sx.im + sy.im - sz.im) / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 5 + y ^ 5 + z ^ 5 != 0)
  else true

def checkZ2Abel5Buckets : Bool :=
  let bk := z2Buckets11P
  z2S5PosR.all fun sxr =>
    z2S5AllR.all fun syr =>
      let rp := (sxr.2.1 + 11 - syr.2.1) % 11
      let rm1 := (sxr.2.2 + 11 - syr.2.2) % 11
      let rm2 := (syr.2.2 + 11 - sxr.2.2) % 11
      (bk.getD rp []).all fun szr =>
        if szr.2 == rm1 || szr.2 == rm2 then checkZ2Abel5Core sxr.1 syr.1 szr.1 else true

set_option maxHeartbeats 800000 in
theorem z2_p5_abel_check : checkZ2Abel5Buckets = true := by decide

/-- **Complete Formal Elimination of `p = 5` over `Z[sqrt(-2)]` below cutoff `|x|,|y|,|z| < 3259`**! -/
theorem flt_five_bounded {x y z : SqrtNeg2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 3259 * 3259) (hby : norm y < 3259 * 3259) (hbz : norm z < 3259 * 3259)
    (heq : x ^ 5 + y ^ 5 = z ^ 5) : False := by
  have extract : ∀ {u v r : SqrtNeg2}, r ≠ 0 → IsCoprime u v →
      norm u < 3259 * 3259 → norm v < 3259 * 3259 → u ^ 5 + v ^ 5 + r ^ 5 = 0 →
      (∃ t : SqrtNeg2, t ≠ 0 ∧ norm t ≤ 33 ∧ u + v = t ^ 5) ∨
      (∃ t : SqrtNeg2, t ≠ 0 ∧ norm t ≤ 2 ∧ u + v = ⟨625, 0⟩ * t ^ 5) := by
    intro u v r hr hcop hu hv h0
    have hprod : (u + v) * altSum u v 5 = (-r) ^ 5 := by
      rw [mul_altSum_odd u v 2, neg_pow_odd r 2]
      change u ^ 5 + v ^ 5 = -(r ^ 5)
      have hr' := congrArg SqrtNeg2.re h0; have hi' := congrArg SqrtNeg2.im h0
      simp only [re_add, im_add] at hr' hi'; change _ = (0 : Int) at hr' hi'
      apply ext <;> simp only [re_add, im_add, re_neg, im_neg] <;> omega
    have hsum_ne : u + v ≠ 0 := fun h0' => by
      rw [h0', zero_mul] at hprod
      exact pow_ne_zero (fun h => hr (by rw [← neg_neg r, h, neg_zero'])) 5 hprod.symm
    have hsum_bd : norm (u + v) < 4 * 3259 * 3259 := by have := norm_para_z2 u v; omega
    rcases abel_split_5 hr hcop hprod with ⟨_, t, ht⟩ | ⟨_, t, ht⟩
    · left
      have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht, h0']; decide)
      have ht_bd : norm t ≤ 33 := Classical.byContradiction fun hgt => by
        have h34 : norm t ≥ 34 := by omega
        have h34_5 : 34 ^ 5 ≤ norm t ^ 5 := Nat.pow_le_pow_left h34 5
        have hnm : norm (u + v) = norm t ^ 5 := by rw [ht, norm_pow_z2]
        omega
      exact ⟨t, ht_ne, ht_bd, ht⟩
    · right
      have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht, h0']; decide)
      have ht_bd : norm t ≤ 2 := Classical.byContradiction fun hgt => by
        have h3 : norm t ≥ 3 := by omega
        have h3_5 : 3 ^ 5 ≤ norm t ^ 5 := Nat.pow_le_pow_left h3 5
        have hnm : norm (u + v) = 625 * 625 * norm t ^ 5 := by
          rw [ht, norm_mul_z2, norm_pow_z2]; rfl
        omega
      exact ⟨t, ht_ne, ht_bd, ht⟩
  have kill_ordered : ∀ {a b c : SqrtNeg2},
      a ≠ 0 → b ≠ 0 → c ≠ 0 →
      IsCoprime a b → IsCoprime b c → IsCoprime c a →
      norm a < 3259 * 3259 → norm b < 3259 * 3259 → norm c < 3259 * 3259 →
      a ^ 5 + b ^ 5 + c ^ 5 = 0 →
      Dvd pi11 a → (Dvd pi11b a ∨ Dvd pi11b b) → False := by
    intro a b c ha hb hc hab hbc hca hba hbb hbc_bd h0 hp11a hm11_ab
    have h0_bc : b ^ 5 + c ^ 5 + a ^ 5 = 0 := by rw [← h0]; apply ext <;> simp only [re_add, im_add] <;> omega
    have h0_ca : c ^ 5 + a ^ 5 + b ^ 5 = 0 := by rw [← h0]; apply ext <;> simp only [re_add, im_add] <;> omega
    have ha_ext := extract ha hbc hbb hbc_bd h0_bc
    have hb_ext := extract hb hca hbc_bd hba h0_ca
    have hc_ext := extract hc hab hba hbb h0
    -- Obtain sign `u ∈ {1, -1}` making `b + c` positive in `z2S5Pos`:
    have ⟨u, hu, hu_mem⟩ : ∃ u : SqrtNeg2, (u = 1 ∨ u = -1) ∧ u * (b + c) ∈ z2S5Pos := by
      rcases ha_ext with ⟨t, ht0, htn, ht⟩ | ⟨t, ht0, htn, ht⟩
      · rcases exists_sign_pos ht0 with ⟨u, hu, hpos⟩
        have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
        have hu5 : u ^ 5 = u := by rcases hu with rfl | rfl <;> rfl
        have htu0 : u * t ≠ 0 := mul_ne_zero' (by rcases hu with rfl | rfl <;> decide) ht0
        have htun : norm (u * t) ≤ 33 := by rw [norm_mul_z2, hu1, Nat.one_mul]; exact htn
        have hflt : (decide ((u * t).re > 0) || (decide ((u * t).re = 0) && decide ((u * t).im > 0))) = true := by
          rcases hpos with h1 | ⟨h1, h2⟩
          · rw [decide_eq_true h1]; rfl
          · rw [decide_eq_true h1, decide_eq_true h2]; simp only [Bool.and_true, Bool.or_true]
        refine ⟨u, hu, List.mem_append_left _ (List.mem_map.mpr ⟨u * t, List.mem_filter.mpr ⟨mem_z2Disk33 htu0 htun, hflt⟩, ?_⟩)⟩
        rw [ht, mul_pow, hu5]
      · rcases exists_sign_pos ht0 with ⟨u, hu, hpos⟩
        have hu1 : norm u = 1 := by rcases hu with rfl | rfl <;> rfl
        have hu5 : u ^ 5 = u := by rcases hu with rfl | rfl <;> rfl
        have htu0 : u * t ≠ 0 := mul_ne_zero' (by rcases hu with rfl | rfl <;> decide) ht0
        have htun : norm (u * t) ≤ 2 := by rw [norm_mul_z2, hu1, Nat.one_mul]; exact htn
        have hflt : (decide ((u * t).re > 0) || (decide ((u * t).re = 0) && decide ((u * t).im > 0))) = true := by
          rcases hpos with h1 | ⟨h1, h2⟩
          · rw [decide_eq_true h1]; rfl
          · rw [decide_eq_true h1, decide_eq_true h2]; simp only [Bool.and_true, Bool.or_true]
        refine ⟨u, hu, List.mem_append_right _ (List.mem_map.mpr ⟨u * t, List.mem_filter.mpr ⟨mem_z2Disk2 htu0 htun, hflt⟩, ?_⟩)⟩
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
    have hsx_mem : b' + c' ∈ z2S5Pos := by rw [← left_distrib]; exact hu_mem
    have hsy_mem : c' + a' ∈ z2S5All := by
      rw [← left_distrib]
      rcases hb_ext with ⟨t, ht0, htn, ht⟩ | ⟨t, ht0, htn, ht⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨u * t, mem_z2Disk33 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_z2, hu1, Nat.one_mul]; exact htn), ?_⟩)
        rw [ht, mul_pow, hu5]
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨u * t, mem_z2Disk2 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_z2, hu1, Nat.one_mul]; exact htn), ?_⟩)
        rw [ht, mul_pow, hu5, ← mul_assoc, mul_comm ⟨625, 0⟩ u, mul_assoc]
    have hsz_mem : a' + b' ∈ z2S5All := by
      rw [← left_distrib]
      rcases hc_ext with ⟨t, ht0, htn, ht⟩ | ⟨t, ht0, htn, ht⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨u * t, mem_z2Disk33 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_z2, hu1, Nat.one_mul]; exact htn), ?_⟩)
        rw [ht, mul_pow, hu5]
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨u * t, mem_z2Disk2 (mul_ne_zero' hu_ne ht0) (by rw [norm_mul_z2, hu1, Nat.one_mul]; exact htn), ?_⟩)
        rw [ht, mul_pow, hu5, ← mul_assoc, mul_comm ⟨625, 0⟩ u, mul_assoc]
    -- Compute bucket indices from `pi11 ∣ a'` and (`pi11b ∣ a'` or `pi11b ∣ b'`):
    have hpa' : (a'.re - 3 * a'.im) % 11 = 0 := (pi11_dvd_iff a').mp (dvd_mul_of_dvd_right hp11a u)
    have hrp_eq : res11P (a' + b') = (res11P (b' + c') + 11 - res11P (c' + a')) % 11 := by
      unfold res11P
      have hsum : ((c' + a').re - 3 * (c' + a').im) + ((a' + b').re - 3 * (a' + b').im) -
                  ((b' + c').re - 3 * (b' + c').im) = 2 * (a'.re - 3 * a'.im) := by
        simp only [re_add, im_add]; omega
      omega
    have hcore : checkZ2Abel5Core (b' + c') (c' + a') (a' + b') = true := by
      have hall := z2_p5_abel_check
      unfold checkZ2Abel5Buckets at hall
      dsimp only at hall
      have hx_r : (b' + c', res11P (b' + c'), res11M (b' + c')) ∈ z2S5PosR := List.mem_map.mpr ⟨_, hsx_mem, rfl⟩
      have hy_r : (c' + a', res11P (c' + a'), res11M (c' + a')) ∈ z2S5AllR := List.mem_map.mpr ⟨_, hsy_mem, rfl⟩
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall _ hx_r) _ hy_r
      have hsz_bk := mem_z2Buckets11P hsz_mem
      rw [hrp_eq] at hsz_bk
      have h2 := List.all_eq_true.mp h1 (a' + b', res11M (a' + b')) hsz_bk
      dsimp only at h2
      rcases hm11_ab with hma | hmb
      · have hma' : (a'.re + 3 * a'.im) % 11 = 0 := (pi11b_dvd_iff a').mp (dvd_mul_of_dvd_right hma u)
        have hrm_eq : res11M (a' + b') = (res11M (b' + c') + 11 - res11M (c' + a')) % 11 := by
          unfold res11M
          have hsum : ((c' + a').re + 3 * (c' + a').im) + ((a' + b').re + 3 * (a' + b').im) -
                      ((b' + c').re + 3 * (b' + c').im) = 2 * (a'.re + 3 * a'.im) := by
            simp only [re_add, im_add]; omega
          omega
        simp only [hrm_eq, beq_self_eq_true, Bool.true_or, ↓reduceIte] at h2
        exact h2
      · have hmb' : (b'.re + 3 * b'.im) % 11 = 0 := (pi11b_dvd_iff b').mp (dvd_mul_of_dvd_right hmb u)
        have hrm_eq : res11M (a' + b') = (res11M (c' + a') + 11 - res11M (b' + c')) % 11 := by
          unfold res11M
          have hsum : ((a' + b').re + 3 * (a' + b').im) + ((b' + c').re + 3 * (b' + c').im) -
                      ((c' + a').re + 3 * (c' + a').im) = 2 * (b'.re + 3 * b'.im) := by
            simp only [re_add, im_add]; omega
          omega
        simp only [hrm_eq, beq_self_eq_true, Bool.or_true, ↓reduceIte] at h2
        exact h2
    unfold checkZ2Abel5Core at hcore; dsimp only at hcore
    have hr1 : (c' + a').re + (a' + b').re - (b' + c').re = 2 * a'.re := by simp only [re_add]; omega
    have hi1 : (c' + a').im + (a' + b').im - (b' + c').im = 2 * a'.im := by simp only [im_add]; omega
    have hr2 : (a' + b').re + (b' + c').re - (c' + a').re = 2 * b'.re := by simp only [re_add]; omega
    have hi2 : (a' + b').im + (b' + c').im - (c' + a').im = 2 * b'.im := by simp only [im_add]; omega
    have hr3 : (b' + c').re + (c' + a').re - (a' + b').re = 2 * c'.re := by simp only [re_add]; omega
    have hi3 : (b' + c').im + (c' + a').im - (a' + b').im = 2 * c'.im := by simp only [im_add]; omega
    rw [hr1, hi1, hr2, hi2, hr3, hi3] at hcore
    have hm1 : (2 * a'.re) % 2 = 0 := by omega
    have hm2 : (2 * a'.im) % 2 = 0 := by omega
    have hdx : (⟨(2 * a'.re) / 2, (2 * a'.im) / 2⟩ : SqrtNeg2) = a' := by apply ext <;> simp <;> omega
    have hdy : (⟨(2 * b'.re) / 2, (2 * b'.im) / 2⟩ : SqrtNeg2) = b' := by apply ext <;> simp <;> omega
    have hdz : (⟨(2 * c'.re) / 2, (2 * c'.im) / 2⟩ : SqrtNeg2) = c' := by apply ext <;> simp <;> omega
    simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
               beq_false_of_ne ha', beq_false_of_ne hb', beq_false_of_ne hc',
               Bool.or_self, Bool.false_eq_true, h0', bne_self_eq_false] at hcore
  let w : SqrtNeg2 := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 3259 * 3259 := by rw [norm_neg_z2]; exact hbz
  have hsym : x ^ 5 + y ^ 5 + w ^ 5 = 0 := by
    have : w ^ 5 = (-(z ^ 5) : SqrtNeg2) := neg_pow_odd z 2
    rw [this, ← heq, add_neg_cancel]
  have hyw : IsCoprime y w := isCoprime_neg_right hyz
  have hwx : IsCoprime w x := isCoprime_neg_left hzx
  rcases sophie_germain_mod11 hsym with ⟨hp_any, hm_any⟩
  rcases hp_any with hpx | hpy | hpw <;> rcases hm_any with hmx | hmy | hmw
  · exact kill_ordered hx hy hw hxy hyw hwx hbx hby hbw hsym hpx (Or.inl hmx)
  · exact kill_ordered hx hy hw hxy hyw hwx hbx hby hbw hsym hpx (Or.inr hmy)
  · exact kill_ordered hx hw hy (isCoprime_symm hwx) (isCoprime_symm hyw) (isCoprime_symm hxy) hbx hbw hby
      (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) hpx (Or.inr hmw)
  · exact kill_ordered hy hx hw (isCoprime_symm hxy) (isCoprime_symm hwx) (isCoprime_symm hyw) hby hbx hbw
      (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) hpy (Or.inr hmx)
  · exact kill_ordered hy hw hx hyw hwx hxy hby hbw hbx
      (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) hpy (Or.inl hmy)
  · exact kill_ordered hy hw hx hyw hwx hxy hby hbw hbx
      (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) hpy (Or.inr hmw)
  · exact kill_ordered hw hx hy hwx hxy hyw hbw hbx hby
      (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) hpw (Or.inr hmx)
  · exact kill_ordered hw hy hx (isCoprime_symm hyw) (isCoprime_symm hxy) (isCoprime_symm hwx) hbw hby hbx
      (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) hpw (Or.inr hmy)
  · exact kill_ordered hw hx hy hwx hxy hyw hbw hbx hby
      (by rw [← hsym]; apply ext <;> simp only [re_add, im_add] <;> omega) hpw (Or.inl hmw)

-- ----------------------------------------------------------------------------
-- SECTION 2C: `n = 9` IN `Z[sqrt(-2)]` (`|x|, |y|, |z| < 28`)
-- ----------------------------------------------------------------------------

private theorem sum_pow9_factor (a b : SqrtNeg2) :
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

private theorem quad3_expand (a b : SqrtNeg2) :
    a ^ 2 - a * b + b ^ 2 = ⟨3, 0⟩ * b ^ 2 - ⟨3, 0⟩ * (a + b) * b + (a + b) ^ 2 := by
  apply ext <;> simp [pow_succ, pow_zero] <;> grind

private theorem p3_dvd_quad3_exact {π q a b : SqrtNeg2} (hπ : Irreducible π)
    (h3 : (⟨3, 0⟩ : SqrtNeg2) = π * q) (hπ_nq : ¬ Dvd π q) (hπ_nb : ¬ Dvd π b)
    (hπ_s : Dvd π (a + b)) :
    ∃ r : SqrtNeg2, a ^ 2 - a * b + b ^ 2 = π * r ∧ ¬ Dvd π r := by
  rcases hπ_s with ⟨k, hk⟩
  refine ⟨q * b ^ 2 - ⟨3, 0⟩ * k * b + π * k ^ 2, ?_, fun hπr => ?_⟩
  · rw [quad3_expand a b, hk, h3]
    apply ext <;> simp [pow_succ, pow_zero] <;> grind
  · have hqb2 : Dvd π (q * b ^ 2) := by
      have : q * b ^ 2 = (q * b ^ 2 - ⟨3, 0⟩ * k * b + π * k ^ 2) + ⟨3, 0⟩ * k * b - π * k ^ 2 := by
        apply ext <;> simp <;> omega
      rw [this]
      refine dvd_sub (dvd_add hπr ?_) ⟨k ^ 2, rfl⟩
      rw [h3]; exact ⟨q * k * b, by apply ext <;> simp <;> grind⟩
    cases irreducible_dvd_mul hπ hqb2 with
    | inl hq' => exact hπ_nq hq'
    | inr hb2 => exact hπ_nb (irreducible_dvd_pow hπ hb2)

private theorem p3_not_dvd_p3b : ¬ Dvd p3 p3b := by
  rw [p3_dvd_iff]; decide

private theorem p3b_not_dvd_p3 : ¬ Dvd p3b p3 := by
  rw [p3b_dvd_iff]; decide

private theorem three_eq_p3_p3b : (⟨3, 0⟩ : SqrtNeg2) = p3 * p3b := rfl

private theorem z2_nine_extract {a b c : SqrtNeg2} (hc : c ≠ 0) (hcop : IsCoprime a b)
    (hba : norm a < 28 * 28) (hbb : norm b < 28 * 28)
    (hprod : (a + b) * ((a ^ 2 - a * b + b ^ 2) * (a ^ 6 - a ^ 3 * b ^ 3 + b ^ 6)) = (-c) ^ 9) :
    (a + b) ∈ ([1, -1, w2 ^ 9, -(w2 ^ 9), p3 ^ 7, -(p3 ^ 7), p3b ^ 7, -(p3b ^ 7)] : List SqrtNeg2) := by
  let Q1 := a ^ 2 - a * b + b ^ 2
  let Q2 := a ^ 6 - a ^ 3 * b ^ 3 + b ^ 6
  have hsum_ne : a + b ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod
    exact pow_ne_zero (fun h => hc (by rw [← neg_neg c, h, neg_zero'])) 9 hprod.symm
  have hsum_bd : norm (a + b) < 4 * 28 * 28 := by have := norm_para_z2 a b; omega
  -- Any irreducible dividing both (a + b) and Q1 * Q2 divides 3 = p3 * p3b!
  have hcommon : ∀ r : SqrtNeg2, Irreducible r → Dvd r (a + b) → Dvd r (Q1 * Q2) → Dvd p3 r ∨ Dvd p3b r := by
    intro r hr hr1 hr2
    have hr_3 : Dvd r (⟨3, 0⟩ : SqrtNeg2) := by
      have hr_nb : ¬ Dvd r b := fun hrb => by
        have hra : Dvd r a := by
          have : a = (a + b) - b := by apply ext <;> simp <;> omega
          rw [this]; exact dvd_sub hr1 hrb
        rcases hcop with ⟨u, v, huv⟩
        exact irred_not_dvd_one hr (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hra u) (dvd_mul_of_dvd_right hrb v))
      cases irreducible_dvd_mul hr hr2 with
      | inl hrQ1 =>
        have h3b2 : Dvd r (⟨3, 0⟩ * b ^ 2) := by
          have : (⟨3, 0⟩ : SqrtNeg2) * b ^ 2 = Q1 + ⟨3, 0⟩ * (a + b) * b - (a + b) ^ 2 := by
            show _ = (a ^ 2 - a * b + b ^ 2) + _ - _; rw [quad3_expand a b]; apply ext <;> simp <;> omega
          rw [this]
          exact dvd_sub (dvd_add hrQ1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr1 _) _))
                        (by rw [pow_succ]; exact dvd_mul_of_dvd_right hr1 _)
        cases irreducible_dvd_mul hr h3b2 with
        | inl h3 => exact h3
        | inr hb2 => exact absurd (irreducible_dvd_pow hr hb2) hr_nb
      | inr hrQ2 =>
        have hr_a3b3 : Dvd r (a ^ 3 + b ^ 3) := by
          have : a ^ 3 + b ^ 3 = (a + b) * Q1 := by show _ = (a + b) * (a ^ 2 - a * b + b ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
          rw [this]; exact dvd_mul_of_dvd_left hr1 Q1
        have h3b6 : Dvd r (⟨3, 0⟩ * b ^ 6) := by
          have ha6 : a ^ 6 = (a ^ 3) ^ 2 := by rw [← npow_mul_gen]
          have hb6 : b ^ 6 = (b ^ 3) ^ 2 := by rw [← npow_mul_gen]
          have hq2_eq : Q2 = ⟨3, 0⟩ * (b ^ 3) ^ 2 - ⟨3, 0⟩ * (a ^ 3 + b ^ 3) * b ^ 3 + (a ^ 3 + b ^ 3) ^ 2 := by
            show a ^ 6 - a ^ 3 * b ^ 3 + b ^ 6 = _; rw [ha6, hb6]; exact quad3_expand (a ^ 3) (b ^ 3)
          have : (⟨3, 0⟩ : SqrtNeg2) * b ^ 6 = Q2 + ⟨3, 0⟩ * (a ^ 3 + b ^ 3) * b ^ 3 - (a ^ 3 + b ^ 3) ^ 2 := by
            rw [hb6, hq2_eq]; apply ext <;> simp <;> omega
          rw [this]
          exact dvd_sub (dvd_add hrQ2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_a3b3 _) _))
                        (by rw [pow_succ]; exact dvd_mul_of_dvd_right hr_a3b3 _)
        cases irreducible_dvd_mul hr h3b6 with
        | inl h3 => exact h3
        | inr hb6 => exact absurd (irreducible_dvd_pow hr hb6) hr_nb
    rw [three_eq_p3_p3b] at hr_3
    cases irreducible_dvd_mul hr hr_3 with
    | inl hp => exact Or.inl (irred_dvd_irred hr p3_irred hp)
    | inr hpb => exact Or.inr (irred_dvd_irred hr p3b_irred hpb)
  -- Helper: if `π ∈ {p3, p3b}` divides `a + b`, then `π ^ 7 ∣ (a + b)`!
  have val7 : ∀ {π q : SqrtNeg2}, Irreducible π → (⟨3, 0⟩ : SqrtNeg2) = π * q → ¬ Dvd π q →
      Dvd π (a + b) → Dvd (π ^ 7) (a + b) := by
    intro π q hπ h3 hπnq hπs
    have hπnb : ¬ Dvd π b := fun hπb => by
      have hπa : Dvd π a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hπs hπb
      rcases hcop with ⟨u, v, huv⟩
      exact irred_not_dvd_one hπ (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hπa u) (dvd_mul_of_dvd_right hπb v))
    have hπc : Dvd π (-c) := irreducible_dvd_pow hπ (by rw [← hprod]; exact dvd_mul_of_dvd_left hπs _)
    have hπ9 : Dvd (π ^ 9) ((a + b) * (Q1 * Q2)) := by
      rw [hprod]; rcases hπc with ⟨c', hc'⟩; exact ⟨c' ^ 9, by rw [hc', mul_pow]⟩
    rcases p3_dvd_quad3_exact hπ h3 hπnq hπnb hπs with ⟨r1, hr1, hπnr1⟩
    have hπ_s3 : Dvd π (a ^ 3 + b ^ 3) := by
      have : a ^ 3 + b ^ 3 = (a + b) * Q1 := by show _ = (a + b) * (a ^ 2 - a * b + b ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
      rw [this]; exact dvd_mul_of_dvd_left hπs Q1
    have hπnb3 : ¬ Dvd π (b ^ 3) := fun h => hπnb (irreducible_dvd_pow hπ h)
    rcases p3_dvd_quad3_exact hπ h3 hπnq hπnb3 hπ_s3 with ⟨r2, hr2, hπnr2⟩
    have hQ2_eq : Q2 = (a ^ 3) ^ 2 - a ^ 3 * b ^ 3 + (b ^ 3) ^ 2 := by
      show a ^ 6 - a ^ 3 * b ^ 3 + b ^ 6 = _; rw [← npow_mul_gen, ← npow_mul_gen]
    have hQ12 : Q1 * Q2 = π ^ 2 * (r1 * r2) := by
      have hq1_eq : Q1 = π * r1 := hr1
      have hq2_eq : Q2 = π * r2 := by rw [hQ2_eq]; exact hr2
      rw [hq1_eq, hq2_eq]
      have : π ^ 2 = π * π := by rw [pow_succ, pow_succ, pow_zero, one_mul]
      rw [this]; apply ext <;> simp <;> grind
    have hπnr12 : ¬ Dvd π (r1 * r2) := fun h => by
      cases irreducible_dvd_mul hπ h with | inl h1 => exact hπnr1 h1 | inr h2 => exact hπnr2 h2
    have hπ7_mul : Dvd (π ^ 7) ((a + b) * (r1 * r2)) := by
      rcases hπ9 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have hmul : π ^ 2 * ((a + b) * (r1 * r2)) = π ^ 2 * (π ^ 7 * t) := by
        have h1 : π ^ 2 * ((a + b) * (r1 * r2)) = (a + b) * (π ^ 2 * (r1 * r2)) := by
          rw [← mul_assoc, mul_comm (π ^ 2) (a + b), mul_assoc]
        have h2 : π ^ 2 * (π ^ 7 * t) = π ^ 9 * t := by
          rw [← mul_assoc, ← npow_add]
        rw [h1, ← hQ12, ht, h2]
      exact mul_left_cancel (pow_ne_zero (irred_ne_zero hπ) 2) hmul
    exact pow_dvd_of_pow_dvd_mul hπ hπnr12 7 hπ7_mul
  -- Extract powers of p3 and p3b from (a + b):
  rcases extract_prime p3_irred hsum_ne with ⟨e1, s1, hnp3_s1, hs1⟩
  have hs1_ne : s1 ≠ 0 := fun h0 => hsum_ne (by rw [hs1, h0, mul_zero])
  rcases extract_prime p3b_irred hs1_ne with ⟨e2, s2, hnp3b_s2, hs2⟩
  have hnp3_s2 : ¬ Dvd p3 s2 := fun h => hnp3_s1 (by rw [hs2]; exact dvd_mul_of_dvd_right h _)
  have hs2_eq : a + b = (p3 ^ e1 * p3b ^ e2) * s2 := by rw [hs1, hs2, mul_assoc]
  have hcop_s2 : IsCoprime s2 ((p3 ^ e1 * p3b ^ e2) * (Q1 * Q2)) := by
    have hs2_ne : s2 ≠ 0 := fun h0 => hsum_ne (by rw [hs2_eq, h0, mul_zero])
    apply isCoprime_of_no_common_divisor; intro d hd1 hd2
    by_cases h1 : norm d = 1
    · exact h1
    · exfalso
      have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hd1 with ⟨k, hk⟩; rw [zero_mul] at hk; exact hs2_ne hk
      have hd_gt : NormEuclidean.norm d > 1 := by change norm d > 1; have : norm d ≠ 0 := fun h => hd0 ((norm_eq_zero d).mp h); omega
      rcases exists_irreducible_dvd hd_gt with ⟨r, hr, hrd⟩
      have hr_s2 : Dvd r s2 := dvd_trans hrd hd1
      have hr_sum : Dvd r (a + b) := dvd_trans hr_s2 ⟨p3 ^ e1 * p3b ^ e2, by rw [hs2_eq, mul_comm]⟩
      cases irreducible_dvd_mul hr (dvd_trans hrd hd2) with
      | inl hr_f =>
        cases irreducible_dvd_mul hr hr_f with
        | inl hr_e1 =>
          exact hnp3_s2 (dvd_trans (irred_dvd_irred hr p3_irred (irreducible_dvd_pow hr hr_e1)) hr_s2)
        | inr hr_e2 =>
          exact hnp3b_s2 (dvd_trans (irred_dvd_irred hr p3b_irred (irreducible_dvd_pow hr hr_e2)) hr_s2)
      | inr hr_Q =>
        rcases hcommon r hr hr_sum hr_Q with hp | hpb
        · exact hnp3_s2 (dvd_trans hp hr_s2)
        · exact hnp3b_s2 (dvd_trans hpb hr_s2)
  rcases split_coprime_part (k := 9) (by omega) hsum_ne hs2_eq hprod hcop_s2 with ⟨u0, t0, hu0_1, ht0⟩
  have hu0_9 : u0 ^ 9 = u0 := by rcases unit_cases hu0_1 with rfl | rfl <;> rfl
  let t := u0 * t0
  have ht_eq : s2 = t ^ 9 := by rw [ht0, ← hu0_9, ← mul_pow]
  have ht_ne : t ≠ 0 := fun h0 => hsum_ne (by rw [hs2_eq, ht_eq, h0, pow_succ, mul_zero, mul_zero])
  have hnt_pos : norm t ≥ 1 := by have : norm t ≠ 0 := fun h => ht_ne ((norm_eq_zero t).mp h); omega
  -- Check e1 and e2!
  have he1_cases : e1 = 0 ∨ e1 ≥ 7 := by
    by_cases h0 : e1 = 0
    · exact Or.inl h0
    · right
      have hp3_sum : Dvd p3 (a + b) := by
        rw [hs1]; cases e1 with | zero => omega | succ e1' => rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl p3) _) _
      have hp3_7 : Dvd (p3 ^ 7) (a + b) := val7 p3_irred three_eq_p3_p3b p3_not_dvd_p3b hp3_sum
      -- If e1 < 7, cancelling p3^e1 gives p3 ∣ s1, contradiction!
      by_cases hge : e1 ≥ 7
      · exact hge
      · exfalso
        have hle : e1 + 1 ≤ 7 := by omega
        have hd : Dvd (p3 ^ (e1 + 1)) (p3 ^ e1 * s1) := by
          rw [← hs1]; exact dvd_trans ⟨p3 ^ (7 - (e1 + 1)), by rw [← npow_add, Nat.add_sub_cancel' hle]⟩ hp3_7
        rcases hd with ⟨m, hm⟩
        have hm' : p3 ^ e1 * s1 = p3 ^ e1 * (p3 * m) := by
          rw [hm, pow_succ, mul_assoc]
        exact hnp3_s1 ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero p3_irred) e1) hm'⟩
  have he2_cases : e2 = 0 ∨ e2 ≥ 7 := by
    by_cases h0 : e2 = 0
    · exact Or.inl h0
    · right
      have hp3b_sum : Dvd p3b (a + b) := by
        rw [hs1, hs2]; cases e2 with | zero => omega | succ e2' =>
          rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl p3b) _) _) _
      have hp3b_7 : Dvd (p3b ^ 7) (a + b) := val7 p3b_irred (by rw [three_eq_p3_p3b, mul_comm]) p3b_not_dvd_p3 hp3b_sum
      by_cases hge : e2 ≥ 7
      · exact hge
      · exfalso
        have hle : e2 + 1 ≤ 7 := by omega
        have hd : Dvd (p3b ^ (e2 + 1)) (p3 ^ e1 * (p3b ^ e2 * s2)) := by
          rw [← hs2, ← hs1]; exact dvd_trans ⟨p3b ^ (7 - (e2 + 1)), by rw [← npow_add, Nat.add_sub_cancel' hle]⟩ hp3b_7
        have hnp3b_e1 : ¬ Dvd p3b (p3 ^ e1) := fun h => p3b_not_dvd_p3 (irreducible_dvd_pow p3b_irred h)
        have hd' : Dvd (p3b ^ (e2 + 1)) (p3b ^ e2 * s2) :=
          pow_dvd_of_pow_dvd_mul p3b_irred hnp3b_e1 (e2 + 1) (by rw [mul_comm]; exact hd)
        rcases hd' with ⟨m, hm⟩
        have hm' : p3b ^ e2 * s2 = p3b ^ e2 * (p3b * m) := by rw [hm, pow_succ, mul_assoc]
        exact hnp3b_s2 ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero p3b_irred) e2) hm'⟩
  have hnorm_ab : norm (a + b) = 3 ^ e1 * 3 ^ e2 * norm t ^ 9 := by
    rw [hs2_eq, ht_eq, norm_mul_z2, norm_mul_z2, norm_pow_z2, norm_pow_z2, norm_pow_z2]; rfl
  rcases he1_cases with rfl | he1_7 <;> rcases he2_cases with rfl | he2_7
  · -- e1 = 0, e2 = 0: a + b = t^9 with norm t ≤ 2!
    have hnt_le : norm t ≤ 2 := Classical.byContradiction fun hgt => by
      have h39 : 3 ^ 9 ≤ norm t ^ 9 := Nat.pow_le_pow_left (by omega : 3 ≤ norm t) 9
      simp at hnorm_ab; omega
    have hab_eq : a + b = t ^ 9 := by rw [hs2_eq, ht_eq, pow_zero, pow_zero, mul_one, one_mul]
    have hmem := mem_z2Disk2 ht_ne hnt_le
    rw [hab_eq]
    have : t ∈ ([⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩] : List SqrtNeg2) := by
      have hsub : z2Disk2.all (fun z => decide (z ∈ ([⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩] : List SqrtNeg2))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hsub t hmem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h <;> rw [h] <;> decide
  · -- e1 = 0, e2 ≥ 7: norm(p3b^e2) * norm t^9 < 3136 => e2 = 7 and norm t = 1!
    have he2_eq : e2 = 7 := Classical.byContradiction fun hne => by
      have h38 : 3 ^ 8 ≤ 3 ^ e2 := Nat.pow_le_pow_right (by omega) (by omega)
      have ht1 : 1 ≤ norm t ^ 9 := Nat.pow_le_pow_left hnt_pos 9
      have := Nat.mul_le_mul h38 ht1
      simp at hnorm_ab; omega
    subst he2_eq
    have hnt1 : norm t = 1 := Classical.byContradiction fun hne => by
      have h29 : 2 ^ 9 ≤ norm t ^ 9 := Nat.pow_le_pow_left (by omega : 2 ≤ norm t) 9
      have := Nat.mul_le_mul_left (3 ^ 7) h29
      simp at hnorm_ab; omega
    have hab_eq : a + b = p3b ^ 7 * t ^ 9 := by rw [hs2_eq, ht_eq, pow_zero, one_mul]
    rw [hab_eq]
    rcases unit_cases hnt1 with h | h <;> rw [h] <;> decide
  · -- e1 ≥ 7, e2 = 0: e1 = 7 and norm t = 1!
    have he1_eq : e1 = 7 := Classical.byContradiction fun hne => by
      have h38 : 3 ^ 8 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by omega) (by omega)
      have ht1 : 1 ≤ norm t ^ 9 := Nat.pow_le_pow_left hnt_pos 9
      have := Nat.mul_le_mul h38 ht1
      simp at hnorm_ab; omega
    subst he1_eq
    have hnt1 : norm t = 1 := Classical.byContradiction fun hne => by
      have h29 : 2 ^ 9 ≤ norm t ^ 9 := Nat.pow_le_pow_left (by omega : 2 ≤ norm t) 9
      have := Nat.mul_le_mul_left (3 ^ 7) h29
      simp at hnorm_ab; omega
    have hab_eq : a + b = p3 ^ 7 * t ^ 9 := by rw [hs2_eq, ht_eq, pow_zero, mul_one]
    rw [hab_eq]
    rcases unit_cases hnt1 with h | h <;> rw [h] <;> decide
  · -- e1 ≥ 7, e2 ≥ 7: 3^14 > 3136, impossible!
    have h1 : 3 ^ 7 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by omega) he1_7
    have h2 : 3 ^ 7 ≤ 3 ^ e2 := Nat.pow_le_pow_right (by omega) he2_7
    have h3 : 1 ≤ norm t ^ 9 := Nat.pow_le_pow_left hnt_pos 9
    have h12 := Nat.mul_le_mul h1 h2
    have h123 := Nat.mul_le_mul h12 h3
    omega

def z2S9Pos : List SqrtNeg2 := [1, w2 ^ 9, p3 ^ 7, p3b ^ 7]
def z2S9All : List SqrtNeg2 := [1, -1, w2 ^ 9, -(w2 ^ 9), p3 ^ 7, -(p3 ^ 7), p3b ^ 7, -(p3b ^ 7)]

def checkZ2Abel9 (sx sy sz : SqrtNeg2) : Bool :=
  let tx_re := sy.re + sz.re - sx.re
  let tx_im := sy.im + sz.im - sx.im
  if tx_re % 2 == 0 && tx_im % 2 == 0 then
    let x : SqrtNeg2 := ⟨tx_re / 2, tx_im / 2⟩
    let y : SqrtNeg2 := ⟨(sz.re + sx.re - sy.re) / 2, (sz.im + sx.im - sy.im) / 2⟩
    let z : SqrtNeg2 := ⟨(sx.re + sy.re - sz.re) / 2, (sx.im + sy.im - sz.im) / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 9 + y ^ 9 + z ^ 9 != 0)
  else true

theorem z2_n9_abel_check :
    z2S9Pos.all (fun sx => z2S9All.all (fun sy => z2S9All.all (fun sz => checkZ2Abel9 sx sy sz))) = true := by
  decide

/-- **Complete Formal Elimination of `n = 9` over `Z[sqrt(-2)]` below cutoff `|x|,|y|,|z| < 28`**! -/
theorem flt_nine_bounded {x y z : SqrtNeg2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 28 * 28) (hby : norm y < 28 * 28) (hbz : norm z < 28 * 28)
    (heq : x ^ 9 + y ^ 9 = z ^ 9) : False := by
  let w : SqrtNeg2 := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 28 * 28 := by rw [norm_neg_z2]; exact hbz
  have hsym : x ^ 9 + y ^ 9 + w ^ 9 = 0 := by
    have : w ^ 9 = (-(z ^ 9) : SqrtNeg2) := neg_pow_odd z 4
    rw [this, ← heq, add_neg_cancel]
  have hyw : IsCoprime y w := isCoprime_neg_right hyz
  have hwx : IsCoprime w x := isCoprime_neg_left hzx
  have hprod_yw : (y + w) * ((y ^ 2 - y * w + w ^ 2) * (y ^ 6 - y ^ 3 * w ^ 3 + w ^ 6)) = (-x) ^ 9 := by
    rw [sum_pow9_factor, neg_pow_odd x 4]
    change y ^ 9 + w ^ 9 = -(x ^ 9)
    have hr' := congrArg SqrtNeg2.re hsym; have hi' := congrArg SqrtNeg2.im hsym
    simp only [re_add, im_add] at hr' hi'; change _ = (0 : Int) at hr' hi'
    apply ext <;> simp only [re_add, im_add, re_neg, im_neg] <;> omega
  have hprod_wx : (w + x) * ((w ^ 2 - w * x + x ^ 2) * (w ^ 6 - w ^ 3 * x ^ 3 + x ^ 6)) = (-y) ^ 9 := by
    rw [sum_pow9_factor, neg_pow_odd y 4]
    change w ^ 9 + x ^ 9 = -(y ^ 9)
    have hr' := congrArg SqrtNeg2.re hsym; have hi' := congrArg SqrtNeg2.im hsym
    simp only [re_add, im_add] at hr' hi'; change _ = (0 : Int) at hr' hi'
    apply ext <;> simp only [re_add, im_add, re_neg, im_neg] <;> omega
  have hprod_xy : (x + y) * ((x ^ 2 - x * y + y ^ 2) * (x ^ 6 - x ^ 3 * y ^ 3 + y ^ 6)) = (-w) ^ 9 := by
    rw [sum_pow9_factor, neg_pow_odd w 4]
    change x ^ 9 + y ^ 9 = -(w ^ 9)
    have hr' := congrArg SqrtNeg2.re hsym; have hi' := congrArg SqrtNeg2.im hsym
    simp only [re_add, im_add] at hr' hi'; change _ = (0 : Int) at hr' hi'
    apply ext <;> simp only [re_add, im_add, re_neg, im_neg] <;> omega
  have h1 : y + w ∈ z2S9All := z2_nine_extract hx hyw hby hbw hprod_yw
  have h2 : w + x ∈ z2S9All := z2_nine_extract hy hwx hbw hbx hprod_wx
  have h3 : x + y ∈ z2S9All := z2_nine_extract hw hxy hbx hby hprod_xy
  -- Negate (x, y, w) if needed so `y + w ∈ z2S9Pos`:
  have ⟨u, hu, hu_pos⟩ : ∃ u : SqrtNeg2, (u = 1 ∨ u = -1) ∧ u * (y + w) ∈ z2S9Pos := by
    simp only [z2S9All, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h | h | h | h | h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; decide⟩
  have hu9 : u ^ 9 = u := by rcases hu with rfl | rfl <;> rfl
  have hu_ne : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
  have neg_mem : ∀ s ∈ z2S9All, u * s ∈ z2S9All := by
    intro s hs
    rcases hu with rfl | rfl
    · rw [one_mul]; exact hs
    · simp only [z2S9All, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let x' := u * x; let y' := u * y; let w' := u * w
  have hx' : x' ≠ 0 := mul_ne_zero' hu_ne hx
  have hy' : y' ≠ 0 := mul_ne_zero' hu_ne hy
  have hw' : w' ≠ 0 := mul_ne_zero' hu_ne hw
  have hsym' : x' ^ 9 + y' ^ 9 + w' ^ 9 = 0 := by
    have : x' ^ 9 + y' ^ 9 + w' ^ 9 = u ^ 9 * (x ^ 9 + y ^ 9 + w ^ 9) := by
      simp only [x', y', w', mul_pow, left_distrib]
    rw [this, hsym, mul_zero]
  have hsx : y' + w' ∈ z2S9Pos := by rw [← left_distrib]; exact hu_pos
  have hsy : w' + x' ∈ z2S9All := by rw [← left_distrib]; exact neg_mem _ h2
  have hsz : x' + y' ∈ z2S9All := by rw [← left_distrib]; exact neg_mem _ h3
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp z2_n9_abel_check _ hsx) _ hsy) _ hsz
  unfold checkZ2Abel9 at hchk; dsimp only at hchk
  have hr1 : (w' + x').re + (x' + y').re - (y' + w').re = 2 * x'.re := by simp only [re_add]; omega
  have hi1 : (w' + x').im + (x' + y').im - (y' + w').im = 2 * x'.im := by simp only [im_add]; omega
  have hr2 : (x' + y').re + (y' + w').re - (w' + x').re = 2 * y'.re := by simp only [re_add]; omega
  have hi2 : (x' + y').im + (y' + w').im - (w' + x').im = 2 * y'.im := by simp only [im_add]; omega
  have hr3 : (y' + w').re + (w' + x').re - (x' + y').re = 2 * w'.re := by simp only [re_add]; omega
  have hi3 : (y' + w').im + (w' + x').im - (x' + y').im = 2 * w'.im := by simp only [im_add]; omega
  rw [hr1, hi1, hr2, hi2, hr3, hi3] at hchk
  have hm1 : (2 * x'.re) % 2 = 0 := by omega
  have hm2 : (2 * x'.im) % 2 = 0 := by omega
  have hdx : (⟨(2 * x'.re) / 2, (2 * x'.im) / 2⟩ : SqrtNeg2) = x' := by apply ext <;> simp <;> omega
  have hdy : (⟨(2 * y'.re) / 2, (2 * y'.im) / 2⟩ : SqrtNeg2) = y' := by apply ext <;> simp <;> omega
  have hdz : (⟨(2 * w'.re) / 2, (2 * w'.im) / 2⟩ : SqrtNeg2) = w' := by apply ext <;> simp <;> omega
  simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
             beq_false_of_ne hx', beq_false_of_ne hy', beq_false_of_ne hw',
             Bool.or_self, Bool.false_eq_true, hsym', bne_self_eq_false] at hchk

-- ----------------------------------------------------------------------------
-- SECTION 2D: `n = 6` IN `Z[sqrt(-2)]` (`|x|, |y|, |z| < 342`)
-- ----------------------------------------------------------------------------

private theorem odd_pow6_mod8_z2 :
    (List.range 8).all (fun (a1 : Nat) => (List.range 8).all (fun (b1 : Nat) =>
    (List.range 8).all (fun (a2 : Nat) => (List.range 8).all (fun (b2 : Nat) =>
      if a1 % 2 == 0 || a2 % 2 == 0 then true
      else
        let s := (⟨(a1 : Int), (b1 : Int)⟩ : SqrtNeg2) ^ 6 + (⟨(a2 : Int), (b2 : Int)⟩ : SqrtNeg2) ^ 6
        (s.re % 8 != 0) || (s.im % 8 != 0))))) = true := by decide

private theorem pow6_mod8_eq (a : SqrtNeg2) :
    ((a ^ 6).re % 8 = (((⟨a.re % 8, a.im % 8⟩ : SqrtNeg2) ^ 6).re % 8)) ∧
    ((a ^ 6).im % 8 = (((⟨a.re % 8, a.im % 8⟩ : SqrtNeg2) ^ 6).im % 8)) := by
  have step : ∀ (u v : SqrtNeg2),
      u.re % 8 = v.re % 8 → u.im % 8 = v.im % 8 →
      ∀ k : Nat, (u ^ k).re % 8 = (v ^ k).re % 8 ∧ (u ^ k).im % 8 = (v ^ k).im % 8 := by
    intro u v hr hi k; induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨ihr, ihi⟩
      constructor
      · simp only [pow_succ, re_mul]
        have h1 : ((u ^ k).re * u.re) % 8 = ((v ^ k).re * v.re) % 8 := by
          rw [Int.mul_emod, Int.mul_emod (v ^ k).re, ihr, hr]
        have h2 : ((u ^ k).im * u.im) % 8 = ((v ^ k).im * v.im) % 8 := by
          rw [Int.mul_emod, Int.mul_emod (v ^ k).im, ihi, hi]
        have h3 : (2 * (u ^ k).im * u.im) % 8 = (2 * (v ^ k).im * v.im) % 8 := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_emod 2, Int.mul_emod 2, h2]
        omega
      · simp only [pow_succ, im_mul]
        have h1 : ((u ^ k).re * u.im) % 8 = ((v ^ k).re * v.im) % 8 := by
          rw [Int.mul_emod, Int.mul_emod (v ^ k).re, ihr, hi]
        have h2 : ((u ^ k).im * u.re) % 8 = ((v ^ k).im * v.re) % 8 := by
          rw [Int.mul_emod, Int.mul_emod (v ^ k).im, ihi, hr]
        omega
  exact step a ⟨a.re % 8, a.im % 8⟩ (by simp) (by simp) 6

private theorem diff_pow6_factor (z y : SqrtNeg2) :
    (z - y) * ((z + y) * ((z ^ 2 + y * z + y ^ 2) * (z ^ 2 - y * z + y ^ 2))) = z ^ 6 - y ^ 6 := by
  have h1 : (z - y) * (z ^ 2 + y * z + y ^ 2) = z ^ 3 - y ^ 3 := by
    apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have h2 : (z + y) * (z ^ 2 - y * z + y ^ 2) = z ^ 3 + y ^ 3 := by
    apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have h3 : (z ^ 3 - y ^ 3) * (z ^ 3 + y ^ 3) = z ^ 6 - y ^ 6 := by
    have hz6 : z ^ 6 = (z ^ 3) ^ 2 := by rw [← npow_mul_gen]
    have hy6 : y ^ 6 = (y ^ 3) ^ 2 := by rw [← npow_mul_gen]
    rw [hz6, hy6]; let u := z ^ 3; let v := y ^ 3
    show (u - v) * (u + v) = u ^ 2 - v ^ 2
    apply ext <;> simp [pow_succ, pow_zero] <;> grind
  have hre : (z - y) * ((z + y) * ((z ^ 2 + y * z + y ^ 2) * (z ^ 2 - y * z + y ^ 2))) =
             ((z - y) * (z ^ 2 + y * z + y ^ 2)) * ((z + y) * (z ^ 2 - y * z + y ^ 2)) := by
    apply ext <;> simp <;> grind
  rw [hre, h1, h2, h3]

def z2Disk8Pos : List SqrtNeg2 :=
  [⟨0, 1⟩, ⟨0, 2⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, -1⟩, ⟨2, 0⟩, ⟨2, 1⟩]

private theorem mem_z2Disk8Pos {t : SqrtNeg2} (hpos : t.re > 0 ∨ (t.re = 0 ∧ t.im > 0)) (hn : norm t ≤ 8) :
    t ∈ z2Disk8Pos := by
  have ht0 : t ≠ 0 := fun h => by subst h; simp at hpos
  have hsq : t.re * t.re + 2 * (t.im * t.im) ≤ 8 := by have := norm_coe t; unfold normInt at this; omega
  have ha : t.re.natAbs ≤ 2 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 3 ≤ t.re.natAbs) (by omega : 3 ≤ t.re.natAbs)
    have := sq_eq_natAbs_sq t.re; have := sq_nonneg t.im; omega
  have hb : t.im.natAbs ≤ 2 := Classical.byContradiction fun hgt => by
    have := Nat.mul_le_mul (by omega : 3 ≤ t.im.natAbs) (by omega : 3 ≤ t.im.natAbs)
    have := sq_eq_natAbs_sq t.im; have := sq_nonneg t.re; omega
  have hm := mem_z2Disk ht0 hn ha hb
  have hsub : ((z2Disk 8 2 2).filter (fun z => decide (z.re > 0) || (decide (z.re = 0) && decide (z.im > 0)))).all
      (fun z => decide (z ∈ z2Disk8Pos)) = true := by decide
  have hflt : (decide (t.re > 0) || (decide (t.re = 0) && decide (t.im > 0))) = true := by
    rcases hpos with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2]
  exact of_decide_eq_true (List.all_eq_true.mp hsub t (List.mem_filter.mpr ⟨hm, hflt⟩))

def z2SixF3 : List SqrtNeg2 := [1, p3 ^ 5, p3b ^ 5, ⟨243, 0⟩]

def z2SixU : List SqrtNeg2 :=
  (z2SixF3.flatMap fun g =>
    z2Disk8Pos.map fun a => (⟨2, 0⟩ : SqrtNeg2) * g * a ^ 6).filter (fun u => norm u < 467856)

def z2SixV : List SqrtNeg2 :=
  (z2SixF3.flatMap fun g =>
    z2Disk8Pos.flatMap fun b =>
      let v := (⟨4, 0⟩ : SqrtNeg2) * g * b ^ 6
      [v, -v]).filter (fun v => norm v < 467856)

def checkZ2SixPair (u v : SqrtNeg2) : Bool :=
  let tz_re := u.re + v.re
  let tz_im := u.im + v.im
  if tz_re % 2 == 0 && tz_im % 2 == 0 then
    let z : SqrtNeg2 := ⟨tz_re / 2, tz_im / 2⟩
    let y : SqrtNeg2 := ⟨(v.re - u.re) / 2, (v.im - u.im) / 2⟩
    if y == 0 || z == 0 then true
    else checkNotPowK 6 (norm (z ^ 6 - y ^ 6))
  else true

theorem z2_n6_check :
    z2SixU.all (fun u => z2SixV.all (fun v => checkZ2SixPair u v)) = true := by
  decide

/-- **Complete Formal Elimination of `n = 6` over `Z[sqrt(-2)]` below cutoff `|x|,|y|,|z| < 342`**! -/
theorem flt_six_bounded {x y z : SqrtNeg2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 342 * 342) (hby : norm y < 342 * 342) (hbz : norm z < 342 * 342)
    (heq : x ^ 6 + y ^ 6 = z ^ 6) : False := by
  -- 1. `w2` cannot divide `z` (mod 8 check on odd `x^6 + y^6`), so `w2` divides `x` or `y`!
  have hnwz : ¬ Dvd w2 z := fun hwz => by
    have hnwx : ¬ Dvd w2 x := fun hwx => by
      rcases hzx with ⟨u, v, huv⟩
      exact irred_not_dvd_one w2_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hwz u) (dvd_mul_of_dvd_right hwx v))
    have hnwy : ¬ Dvd w2 y := fun hwy => by
      rcases hyz with ⟨u, v, huv⟩
      exact irred_not_dvd_one w2_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hwy u) (dvd_mul_of_dvd_right hwz v))
    have h8z : Dvd (⟨8, 0⟩ : SqrtNeg2) (z ^ 6) := by
      rcases hwz with ⟨k, hk⟩
      refine ⟨-(k ^ 6), ?_⟩
      rw [hk, mul_pow]
      have hw6 : w2 ^ 6 = ⟨-8, 0⟩ := rfl
      rw [hw6]; apply ext <;> simp <;> omega
    rcases h8z with ⟨q, hq⟩
    have hsum8 : (x ^ 6 + y ^ 6).re % 8 = 0 ∧ (x ^ 6 + y ^ 6).im % 8 = 0 := by
      rw [heq, hq]; constructor <;> simp [re_mul, im_mul]
    have hx_odd : x.re % 2 ≠ 0 := fun h => hnwx ((w2_dvd_iff x).mpr h)
    have hy_odd : y.re % 2 ≠ 0 := fun h => hnwy ((w2_dvd_iff y).mpr h)
    let a1 := (x.re % 8).toNat; let b1 := (x.im % 8).toNat
    let a2 := (y.re % 8).toNat; let b2 := (y.im % 8).toNat
    have ha1 : a1 < 8 := by omega
    have hb1 : b1 < 8 := by omega
    have ha2 : a2 < 8 := by omega
    have hb2 : b2 < 8 := by omega
    have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp odd_pow6_mod8_z2 a1 (List.mem_range.mpr ha1)) b1 (List.mem_range.mpr hb1)) a2 (List.mem_range.mpr ha2)) b2 (List.mem_range.mpr hb2)
    have hmod1 : a1 % 2 ≠ 0 := by omega
    have hmod2 : a2 % 2 ≠ 0 := by omega
    have hpx := pow6_mod8_eq x; have hpy := pow6_mod8_eq y
    have hca1 : (a1 : Int) = x.re % 8 := Int.toNat_of_nonneg (by omega)
    have hcb1 : (b1 : Int) = x.im % 8 := Int.toNat_of_nonneg (by omega)
    have hca2 : (a2 : Int) = y.re % 8 := Int.toNat_of_nonneg (by omega)
    have hcb2 : (b2 : Int) = y.im % 8 := Int.toNat_of_nonneg (by omega)
    rw [← hca1, ← hcb1] at hpx; rw [← hca2, ← hcb2] at hpy
    have hr0 : (((⟨(a1 : Int), (b1 : Int)⟩ : SqrtNeg2) ^ 6 + (⟨(a2 : Int), (b2 : Int)⟩ : SqrtNeg2) ^ 6).re) % 8 = 0 := by
      simp only [re_add] at hsum8 ⊢; omega
    have hi0 : (((⟨(a1 : Int), (b1 : Int)⟩ : SqrtNeg2) ^ 6 + (⟨(a2 : Int), (b2 : Int)⟩ : SqrtNeg2) ^ 6).im) % 8 = 0 := by
      simp only [im_add] at hsum8 ⊢; omega
    have h1f : (a1 % 2 == 0) = false := beq_false_of_ne hmod1
    have h2f : (a2 % 2 == 0) = false := beq_false_of_ne hmod2
    dsimp only at hc
    rw [h1f, h2f] at hc
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hr0, hi0, bne_self_eq_false] at hc
  have hwx_or_y : Dvd w2 x ∨ Dvd w2 y := by
    by_cases hwx : Dvd w2 x
    · exact Or.inl hwx
    · by_cases hwy : Dvd w2 y
      · exact Or.inr hwy
      · exfalso; apply hnwz
        have hx1 : x.re % 2 = 1 := by have : x.re % 2 ≠ 0 := fun h => hwx ((w2_dvd_iff x).mpr h); omega
        have hy1 : y.re % 2 = 1 := by have : y.re % 2 ≠ 0 := fun h => hwy ((w2_dvd_iff y).mpr h); omega
        have hpow_odd : ∀ u : SqrtNeg2, u.re % 2 = 1 → (u ^ 6).re % 2 = 1 := by
          intro u hu
          have step : ∀ k : Nat, (u ^ k).re % 2 = 1 := by
            intro k; induction k with
            | zero => rfl
            | succ k ih =>
              rw [pow_succ, re_mul]
              have h1 : ((u ^ k).re * u.re) % 2 = 1 := by rw [Int.mul_emod, ih, hu]; rfl
              have h2 : (2 * (u ^ k).im * u.im) % 2 = 0 := by rw [Int.mul_assoc]; omega
              omega
          exact step 6
        have hz6 : Dvd w2 (z ^ 6) := (w2_dvd_iff (z ^ 6)).mpr (by rw [← heq, re_add]; have := hpow_odd x hx1; have := hpow_odd y hy1; omega)
        exact irreducible_dvd_pow w2_irred hz6
  -- Main ordered solver assuming `Dvd w2 x` (so `w2 ∤ y, z`):
  have kill_w2_x : ∀ {x y z : SqrtNeg2},
      x ≠ 0 → y ≠ 0 → z ≠ 0 →
      IsCoprime x y → IsCoprime y z → IsCoprime z x →
      norm x < 342 * 342 → norm y < 342 * 342 → norm z < 342 * 342 →
      x ^ 6 + y ^ 6 = z ^ 6 → Dvd w2 x → False := by
    intro x y z hx hy hz hxy hyz hzx hbx hby hbz heq hwx
    have hnwy : ¬ Dvd w2 y := fun h => by
      rcases hxy with ⟨u, v, huv⟩
      exact irred_not_dvd_one w2_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hwx u) (dvd_mul_of_dvd_right h v))
    have hnwz : ¬ Dvd w2 z := fun h => by
      rcases hzx with ⟨u, v, huv⟩
      exact irred_not_dvd_one w2_irred (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hwx v))
    -- Given (y, z) with `x^6 = z^6 - y^6`, show `w2^2` divides one of `z-y, z+y` exactly and `w2^4` divides the other!
    -- Even better: write helper assuming `Dvd (w2^3) (z + y)` (swapping `y ↔ -y` guarantees this!):
    have kill_ordered_yz : ∀ {y z : SqrtNeg2},
        y ≠ 0 → z ≠ 0 → IsCoprime y z →
        norm y < 342 * 342 → norm z < 342 * 342 →
        ¬ Dvd w2 y → ¬ Dvd w2 z →
        x ^ 6 = z ^ 6 - y ^ 6 → Dvd (w2 ^ 3) (z + y) → False := by
      intro y z hy hz hyz hby hbz hnwy hnwz heq' hw3_sum
      let P1 := z ^ 2 + y * z + y ^ 2
      let P2 := z ^ 2 - y * z + y ^ 2
      have hfac : (z - y) * ((z + y) * (P1 * P2)) = x ^ 6 := by rw [diff_pow6_factor z y, ← heq']
      have hfac2 : (z + y) * ((z - y) * (P1 * P2)) = x ^ 6 := by
        rw [← hfac, ← mul_assoc, mul_comm (z + y) (z - y), mul_assoc]
      have hdm_ne : z - y ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfac; exact pow_ne_zero hx 6 hfac.symm
      have hdp_ne : z + y ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfac2; exact pow_ne_zero hx 6 hfac2.symm
      have hdm_bd : norm (z - y) < 467856 := by
        have := norm_para_z2 z (-y); rw [norm_neg_z2] at this
        have hsub : z - y = z + (-y) := sub_eq_add_neg z y
        rw [hsub]; omega
      have hdp_bd : norm (z + y) < 467856 := by have := norm_para_z2 z y; omega
      -- Neither P1 nor P2 is divisible by w2 (mod w2: 1 ± 1 + 1 = 1)!
      have hnw_P1 : ¬ Dvd w2 P1 := by
        rw [w2_dvd_iff]
        have hyo : y.re % 2 ≠ 0 := fun h => hnwy ((w2_dvd_iff y).mpr h)
        have hzo : z.re % 2 ≠ 0 := fun h => hnwz ((w2_dvd_iff z).mpr h)
        have hz2 : z ^ 2 = z * z := by rw [pow_succ, pow_succ, pow_zero, one_mul]
        have hy2 : y ^ 2 = y * y := by rw [pow_succ, pow_succ, pow_zero, one_mul]
        show (z ^ 2 + y * z + y ^ 2).re % 2 ≠ 0
        rw [hz2, hy2]; simp only [re_add, re_mul]
        have hy1 : y.re % 2 = 1 := by omega
        have hz1 : z.re % 2 = 1 := by omega
        have h1 : (y.re * y.re) % 2 = 1 := by rw [Int.mul_emod, hy1]; rfl
        have h2 : (z.re * z.re) % 2 = 1 := by rw [Int.mul_emod, hz1]; rfl
        have h3 : (y.re * z.re) % 2 = 1 := by rw [Int.mul_emod, hy1, hz1]; rfl
        have hev : ∀ a b : Int, (2 * a * b) % 2 = 0 := fun a b => by rw [Int.mul_assoc]; omega
        have e1 := hev z.im z.im; have e2 := hev y.im z.im; have e3 := hev y.im y.im
        omega
      have hnw_P2 : ¬ Dvd w2 P2 := by
        rw [w2_dvd_iff]
        have hyo : y.re % 2 ≠ 0 := fun h => hnwy ((w2_dvd_iff y).mpr h)
        have hzo : z.re % 2 ≠ 0 := fun h => hnwz ((w2_dvd_iff z).mpr h)
        have hz2 : z ^ 2 = z * z := by rw [pow_succ, pow_succ, pow_zero, one_mul]
        have hy2 : y ^ 2 = y * y := by rw [pow_succ, pow_succ, pow_zero, one_mul]
        show (z ^ 2 - y * z + y ^ 2).re % 2 ≠ 0
        rw [hz2, hy2]; simp only [re_add, re_sub, re_mul]
        have hy1 : y.re % 2 = 1 := by omega
        have hz1 : z.re % 2 = 1 := by omega
        have h1 : (y.re * y.re) % 2 = 1 := by rw [Int.mul_emod, hy1]; rfl
        have h2 : (z.re * z.re) % 2 = 1 := by rw [Int.mul_emod, hz1]; rfl
        have h3 : (y.re * z.re) % 2 = 1 := by rw [Int.mul_emod, hy1, hz1]; rfl
        have hev : ∀ a b : Int, (2 * a * b) % 2 = 0 := fun a b => by rw [Int.mul_assoc]; omega
        have e1 := hev z.im z.im; have e2 := hev y.im z.im; have e3 := hev y.im y.im
        omega
      -- Since (z - y) + (z + y) = 2 * z = -w2^2 * z and w2^3 ∣ (z + y), `v_{w2}(z - y) = 2` EXACTLY!
      have hw2_2z : (z - y) + (z + y) = -(w2 ^ 2) * z := by apply ext <;> simp [w2, pow_succ, pow_zero] <;> omega
      have hw2_dm : Dvd (w2 ^ 2) (z - y) := by
        have : z - y = -(w2 ^ 2) * z - (z + y) := by rw [← hw2_2z]; apply ext <;> simp <;> omega
        rw [this]
        refine dvd_sub ⟨-z, by rw [neg_mul, mul_neg]⟩ (dvd_trans ⟨w2, by rw [pow_succ]⟩ hw3_sum)
      have hnw3_dm : ¬ Dvd (w2 ^ 3) (z - y) := fun h => by
        have hw3_2z : Dvd (w2 ^ 3) (-(w2 ^ 2) * z) := by rw [← hw2_2z]; exact dvd_add h hw3_sum
        rcases hw3_2z with ⟨k, hk⟩
        have hmul : w2 ^ 2 * (-z) = w2 ^ 2 * (w2 * k) := by
          rw [mul_neg, ← neg_mul, hk, pow_succ, mul_assoc]
        exact hnwz (dvd_neg_iff.mp ⟨k, mul_left_cancel (pow_ne_zero (irred_ne_zero w2_irred) 2) hmul⟩)
      -- Generic helper to extract `z - y` (with `e_w = 2`) and `z + y` (with `e_w ≡ 4 mod 6`) into `u * 2 * g * a^6` / `u * 4 * g * b^6`:
      have extract_factor : ∀ (s1 s2 : SqrtNeg2) (e_w_target : Nat),
          s1 ≠ 0 → s1 * (s2 * (P1 * P2)) = x ^ 6 →
          (s1 = z - y ∧ s2 = z + y ∧ e_w_target = 2) ∨ (s1 = z + y ∧ s2 = z - y ∧ e_w_target = 4) →
          ∃ (u g t : SqrtNeg2), (u = 1 ∨ u = -1) ∧ g ∈ z2SixF3 ∧ t ≠ 0 ∧
            s1 = u * (⟨e_w_target, 0⟩ : SqrtNeg2) * g * t ^ 6 := by
        intro s1 s2 ew hs1_ne hpr hcase
        rcases extract_prime w2_irred hs1_ne with ⟨ew0, r1, hnw_r1, hr1⟩
        have hr1_ne : r1 ≠ 0 := fun h0 => hs1_ne (by rw [hr1, h0, mul_zero])
        rcases extract_prime p3_irred hr1_ne with ⟨e3, r2, hnp3_r2, hr2⟩
        have hr2_ne : r2 ≠ 0 := fun h0 => hr1_ne (by rw [hr2, h0, mul_zero])
        rcases extract_prime p3b_irred hr2_ne with ⟨e3b, r3, hnp3b_r3, hr3⟩
        have hnw_r3 : ¬ Dvd w2 r3 := fun h => hnw_r1 (by rw [hr2, hr3]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
        have hnp3_r3 : ¬ Dvd p3 r3 := fun h => hnp3_r2 (by rw [hr3]; exact dvd_mul_of_dvd_right h _)
        have hs1_eq : s1 = (w2 ^ ew0 * p3 ^ e3 * p3b ^ e3b) * r3 := by
          rw [hr1, hr2, hr3]; apply ext <;> simp <;> grind
        -- Show `r3` is coprime to `(w2^ew0 * p3^e3 * p3b^e3b) * (s2 * (P1 * P2))`:
        have hcop_r3 : IsCoprime r3 ((w2 ^ ew0 * p3 ^ e3 * p3b ^ e3b) * (s2 * (P1 * P2))) := by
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
            have hq_nw : ¬ Dvd q w2 := fun h => hnw_r3 (dvd_trans (irred_dvd_irred hq w2_irred h) hq_r3)
            have hq_np3 : ¬ Dvd q p3 := fun h => hnp3_r3 (dvd_trans (irred_dvd_irred hq p3_irred h) hq_r3)
            have hq_np3b : ¬ Dvd q p3b := fun h => hnp3b_r3 (dvd_trans (irred_dvd_irred hq p3b_irred h) hq_r3)
            have hq_n2 : ¬ Dvd q (⟨2, 0⟩ : SqrtNeg2) := fun h => by
              have h2 : (⟨2, 0⟩ : SqrtNeg2) = -(w2 * w2) := rfl
              rw [h2, dvd_neg_iff] at h
              cases irreducible_dvd_mul hq h with | inl h' => exact hq_nw h' | inr h' => exact hq_nw h'
            have hq_n3 : ¬ Dvd q (⟨3, 0⟩ : SqrtNeg2) := fun h => by
              rw [three_eq_p3_p3b] at h
              cases irreducible_dvd_mul hq h with | inl h' => exact hq_np3 h' | inr h' => exact hq_np3b h'
            have hq_nyz : ¬ Dvd q y ∧ ¬ Dvd q z := by
              have hboth : Dvd q y → Dvd q z → False := fun hqy hqz => by
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one hq (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqy u) (dvd_mul_of_dvd_right hqz v))
              constructor
              · intro hqy; apply hboth hqy
                rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                · have : z = (z - y) + y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add hq_s1 hqy
                · have : z = (z + y) - y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hq_s1 hqy
              · intro hqz; apply hboth _ hqz
                rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                · have : y = z - (z - y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hqz hq_s1
                · have : y = (z + y) - z := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hq_s1 hqz
            cases irreducible_dvd_mul hq (dvd_trans hqd hd2) with
            | inl hq_f =>
              cases irreducible_dvd_mul hq hq_f with
              | inl hq_f1 =>
                cases irreducible_dvd_mul hq hq_f1 with
                | inl h => exact hq_nw (irreducible_dvd_pow hq h)
                | inr h => exact hq_np3 (irreducible_dvd_pow hq h)
              | inr h => exact hq_np3b (irreducible_dvd_pow hq h)
            | inr hq_rest =>
              cases irreducible_dvd_mul hq hq_rest with
              | inl hq_s2 =>
                have hq_2z : Dvd q (⟨2, 0⟩ * z) := by
                  rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                  · have : (⟨2, 0⟩ : SqrtNeg2) * z = (z - y) + (z + y) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hq_s1 hq_s2
                  · have : (⟨2, 0⟩ : SqrtNeg2) * z = (z + y) + (z - y) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_add hq_s1 hq_s2
                cases irreducible_dvd_mul hq hq_2z with
                | inl h => exact hq_n2 h
                | inr h => exact hq_nyz.2 h
              | inr hq_P =>
                cases irreducible_dvd_mul hq hq_P with
                | inl hq_P1 =>
                  rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                  · have h3yz : Dvd q (⟨3, 0⟩ * (y * z)) := by
                      have : (⟨3, 0⟩ : SqrtNeg2) * (y * z) = P1 - (z - y) ^ 2 := by
                        show _ = (z ^ 2 + y * z + y ^ 2) - _; apply ext <;> simp [pow_succ, pow_zero] <;> grind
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
                  rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                  · have hyz' : Dvd q (y * z) := by
                      have : y * z = P2 - (z - y) ^ 2 := by
                        show _ = (z ^ 2 - y * z + y ^ 2) - _; apply ext <;> simp [pow_succ, pow_zero] <;> grind
                      rw [this]; exact dvd_sub hq_P2 (by rw [pow_succ]; exact dvd_mul_of_dvd_right hq_s1 _)
                    cases irreducible_dvd_mul hq hyz' with | inl h' => exact hq_nyz.1 h' | inr h' => exact hq_nyz.2 h'
                  · have h3yz : Dvd q (⟨3, 0⟩ * (y * z)) := by
                      have : (⟨3, 0⟩ : SqrtNeg2) * (y * z) = (z + y) ^ 2 - P2 := by
                        show _ = _ - (z ^ 2 - y * z + y ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
                      rw [this]; exact dvd_sub (by rw [pow_succ]; exact dvd_mul_of_dvd_right hq_s1 _) hq_P2
                    cases irreducible_dvd_mul hq h3yz with
                    | inl h => exact hq_n3 h
                    | inr h => cases irreducible_dvd_mul hq h with | inl h' => exact hq_nyz.1 h' | inr h' => exact hq_nyz.2 h'
        rcases split_coprime_part (k := 6) (by omega) hs1_ne hs1_eq hpr hcop_r3 with ⟨u0, t0, hu0_1, ht0⟩
        -- Determine ew0 % 6, e3 % 6, e3b % 6!
        have hew_mod : ew0 % 6 = ew := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · -- ew0 = 2 since w2^2 ∣ (z-y) and w2^3 ∤ (z-y)
            have he2 : ew0 = 2 := by
              by_cases hlt : ew0 < 2
              · exfalso
                have hd : Dvd (w2 ^ (ew0 + 1)) (w2 ^ ew0 * r1) := by
                  rw [← hr1]; exact dvd_trans ⟨w2 ^ (2 - (ew0 + 1)), by rw [← npow_add, Nat.add_sub_cancel' (by omega)]⟩ hw2_dm
                rcases hd with ⟨m, hm⟩
                exact hnw_r1 ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero w2_irred) ew0) (by rw [hm, pow_succ, mul_assoc])⟩
              · by_cases hgt : ew0 ≥ 3
                · exfalso; apply hnw3_dm; rw [hr1]
                  exact ⟨w2 ^ (ew0 - 3) * r1, by rw [← mul_assoc, ← npow_add, Nat.add_sub_cancel' hgt]⟩
                · omega
            rw [he2]
          · -- `s1 = z + y`: `v_{w2}(z - y) = 2`, `v_{w2}(P1*P2) = 0`, `v_{w2}(x^6) = 6 * ex` => `ew0 + 2 = 6 * ex` => `ew0 % 6 = 4`!
            rcases extract_prime w2_irred hx with ⟨ex, x', hnw_x', hx'⟩
            rcases extract_prime w2_irred hdm_ne with ⟨em, dm', hnw_dm', hdm'⟩
            have hem : em = 2 := by
              by_cases hlt : em < 2
              · exfalso
                have hd : Dvd (w2 ^ (em + 1)) (w2 ^ em * dm') := by
                  rw [← hdm']; exact dvd_trans ⟨w2 ^ (2 - (em + 1)), by rw [← npow_add, Nat.add_sub_cancel' (by omega)]⟩ hw2_dm
                rcases hd with ⟨m, hm⟩
                exact hnw_dm' ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero w2_irred) em) (by rw [hm, pow_succ, mul_assoc])⟩
              · by_cases hgt : em ≥ 3
                · exfalso; apply hnw3_dm; rw [hdm']
                  exact ⟨w2 ^ (em - 3) * dm', by rw [← mul_assoc, ← npow_add, Nat.add_sub_cancel' hgt]⟩
                · omega
            -- Compare `v_{w2}` of both sides of `(z+y) * ((z-y) * (P1*P2)) = x^6`!
            have hnw_rhs : ¬ Dvd w2 (x' ^ 6) := fun h => hnw_x' (irreducible_dvd_pow w2_irred h)
            have hnw_lhs : ¬ Dvd w2 (r1 * (dm' * (P1 * P2))) := fun h => by
              cases irreducible_dvd_mul w2_irred h with
              | inl h1 => exact hnw_r1 h1
              | inr h2 => cases irreducible_dvd_mul w2_irred h2 with
                | inl h3 => exact hnw_dm' h3
                | inr h4 => cases irreducible_dvd_mul w2_irred h4 with | inl h5 => exact hnw_P1 h5 | inr h6 => exact hnw_P2 h6
            have hpow_eq : w2 ^ (ew0 + em) * (r1 * (dm' * (P1 * P2))) = w2 ^ (6 * ex) * x' ^ 6 := by
              have hl : w2 ^ (ew0 + em) * (r1 * (dm' * (P1 * P2))) = (w2 ^ ew0 * r1) * ((w2 ^ em * dm') * (P1 * P2)) := by
                rw [npow_add]; apply ext <;> simp <;> grind
              have hr : w2 ^ (6 * ex) * x' ^ 6 = (w2 ^ ex * x') ^ 6 := by
                rw [mul_pow, ← npow_mul_gen, Nat.mul_comm ex 6]
              rw [hl, ← hr1, ← hdm', hpr, hx', hr]
            have hsum_eq : ew0 + em = 6 * ex := by
              by_cases hlt : ew0 + em < 6 * ex
              · exfalso
                have hd' : Dvd (w2 ^ (ew0 + em + 1)) (w2 ^ (ew0 + em) * (r1 * (dm' * (P1 * P2)))) := by
                  rw [hpow_eq]; exact ⟨w2 ^ (6 * ex - (ew0 + em + 1)) * x' ^ 6, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                rcases hd' with ⟨m, hm⟩
                exact hnw_lhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero w2_irred) (ew0 + em)) (by rw [hm, pow_succ, mul_assoc])⟩
              · by_cases hgt : ew0 + em > 6 * ex
                · exfalso
                  have hd' : Dvd (w2 ^ (6 * ex + 1)) (w2 ^ (6 * ex) * x' ^ 6) := by
                    rw [← hpow_eq]; exact ⟨w2 ^ (ew0 + em - (6 * ex + 1)) * (r1 * (dm' * (P1 * P2))), by rw [← mul_assoc (w2 ^ (6 * ex + 1)), ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                  rcases hd' with ⟨m, hm⟩
                  exact hnw_rhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero w2_irred) (6 * ex)) (by rw [hm, pow_succ, mul_assoc])⟩
                · omega
            omega
        -- Helper: for `π ∈ {p3, p3b}`, its exponent in `s1` is `0` or `≡ 5 (mod 6)`!
        have val3_mod : ∀ {π q : SqrtNeg2} (e : Nat) (r_rem : SqrtNeg2),
            Irreducible π → norm π = 3 → (⟨3, 0⟩ : SqrtNeg2) = π * q → ¬ Dvd π q →
            ¬ Dvd π r_rem → s1 = π ^ e * r_rem → e % 6 = 0 ∨ e % 6 = 5 := by
          intro π q e r_rem hπ hπn h3 hπnq hπnr hs1_π
          by_cases he0 : e = 0
          · left; rw [he0]
          · right
            have hπ_s1 : Dvd π s1 := by
              rw [hs1_π]; cases e with | zero => omega | succ e' => rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl π) _) _
            have hπ_nyz : ¬ Dvd π y ∧ ¬ Dvd π z := by
              have hboth : Dvd π y → Dvd π z → False := fun h1 h2 => by
                rcases hyz with ⟨u, v, huv⟩
                exact irred_not_dvd_one hπ (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))
              constructor
              · intro h1; apply hboth h1
                rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                · have : z = (z - y) + y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add hπ_s1 h1
                · have : z = (z + y) - y := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hπ_s1 h1
              · intro h2; apply hboth _ h2
                rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                · have : y = z - (z - y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub h2 hπ_s1
                · have : y = (z + y) - z := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_sub hπ_s1 h2
            have hπ_n2 : ¬ Dvd π (⟨2, 0⟩ : SqrtNeg2) := fun ⟨k, hk⟩ => by
              have : 4 = norm π * norm k := by have := norm_mul_z2 π k; rw [← hk] at this; exact this
              rw [hπn] at this; omega
            have hπ_ns2 : ¬ Dvd π s2 := fun h2 => by
              have h2z : Dvd π (⟨2, 0⟩ * z) := by
                rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                · have : (⟨2, 0⟩ : SqrtNeg2) * z = (z - y) + (z + y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add hπ_s1 h2
                · have : (⟨2, 0⟩ : SqrtNeg2) * z = (z + y) + (z - y) := by apply ext <;> simp <;> omega
                  rw [this]; exact dvd_add hπ_s1 h2
              cases irreducible_dvd_mul hπ h2z with | inl h => exact hπ_n2 h | inr h => exact hπ_nyz.2 h
            -- Show `v_π(P1 * P2) = 1`:
            have ⟨qP, hqP, hπnqP⟩ : ∃ qP : SqrtNeg2, P1 * P2 = π * qP ∧ ¬ Dvd π qP := by
              rcases hπ_s1 with ⟨k, hk⟩
              rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
              · -- P1 = (z-y)^2 + 3*y*z = π * (π*k^2 + q*y*z); P2 = (z-y)^2 + y*z (not div by π!)
                have hP1 : P1 = π * (π * k ^ 2 + q * (y * z)) := by
                  show z ^ 2 + y * z + y ^ 2 = _
                  have : z ^ 2 + y * z + y ^ 2 = (z - y) ^ 2 + ⟨3, 0⟩ * (y * z) := by apply ext <;> simp [pow_succ, pow_zero] <;> grind
                  rw [this, hk, h3]; apply ext <;> simp [pow_succ, pow_zero] <;> grind
                have hπn1 : ¬ Dvd π (π * k ^ 2 + q * (y * z)) := fun h => by
                  have hqyz : Dvd π (q * (y * z)) := by
                    have : q * (y * z) = (π * k ^ 2 + q * (y * z)) - π * k ^ 2 := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub h ⟨k ^ 2, rfl⟩
                  cases irreducible_dvd_mul hπ hqyz with
                  | inl h' => exact hπnq h'
                  | inr h' => cases irreducible_dvd_mul hπ h' with | inl h1 => exact hπ_nyz.1 h1 | inr h2 => exact hπ_nyz.2 h2
                have hπn2 : ¬ Dvd π P2 := fun h => by
                  have hyz' : Dvd π (y * z) := by
                    have : y * z = P2 - (z - y) ^ 2 := by show _ = (z ^ 2 - y * z + y ^ 2) - _; apply ext <;> simp [pow_succ, pow_zero] <;> grind
                    rw [this]; exact dvd_sub h (by rw [hk, pow_succ]; exact dvd_mul_of_dvd_right ⟨k, rfl⟩ _)
                  cases irreducible_dvd_mul hπ hyz' with | inl h1 => exact hπ_nyz.1 h1 | inr h2 => exact hπ_nyz.2 h2
                exact ⟨(π * k ^ 2 + q * (y * z)) * P2, by rw [hP1, mul_assoc], fun h => by
                  cases irreducible_dvd_mul hπ h with | inl h1 => exact hπn1 h1 | inr h2 => exact hπn2 h2⟩
              · -- P2 = (z+y)^2 - 3*y*z = π * (π*k^2 - q*y*z); P1 = (z+y)^2 - y*z (not div by π!)
                have hP2 : P2 = π * (π * k ^ 2 - q * (y * z)) := by
                  show z ^ 2 - y * z + y ^ 2 = _
                  have : z ^ 2 - y * z + y ^ 2 = (z + y) ^ 2 - ⟨3, 0⟩ * (y * z) := by apply ext <;> simp [pow_succ, pow_zero] <;> grind
                  rw [this, hk, h3]; apply ext <;> simp [pow_succ, pow_zero] <;> grind
                have hπn2 : ¬ Dvd π (π * k ^ 2 - q * (y * z)) := fun h => by
                  have hqyz : Dvd π (q * (y * z)) := by
                    have : q * (y * z) = π * k ^ 2 - (π * k ^ 2 - q * (y * z)) := by apply ext <;> simp <;> omega
                    rw [this]; exact dvd_sub ⟨k ^ 2, rfl⟩ h
                  cases irreducible_dvd_mul hπ hqyz with
                  | inl h' => exact hπnq h'
                  | inr h' => cases irreducible_dvd_mul hπ h' with | inl h1 => exact hπ_nyz.1 h1 | inr h2 => exact hπ_nyz.2 h2
                have hπn1 : ¬ Dvd π P1 := fun h => by
                  have hyz' : Dvd π (y * z) := by
                    have : y * z = (z + y) ^ 2 - P1 := by show _ = _ - (z ^ 2 + y * z + y ^ 2); apply ext <;> simp [pow_succ, pow_zero] <;> grind
                    rw [this]; exact dvd_sub (by rw [hk, pow_succ]; exact dvd_mul_of_dvd_right ⟨k, rfl⟩ _) h
                  cases irreducible_dvd_mul hπ hyz' with | inl h1 => exact hπ_nyz.1 h1 | inr h2 => exact hπ_nyz.2 h2
                exact ⟨P1 * (π * k ^ 2 - q * (y * z)), by rw [hP2, ← mul_assoc, mul_comm P1 π, mul_assoc], fun h => by
                  cases irreducible_dvd_mul hπ h with | inl h1 => exact hπn1 h1 | inr h2 => exact hπn2 h2⟩
            -- Compare `v_π` on both sides of `s1 * (s2 * (P1 * P2)) = x^6`!
            rcases extract_prime hπ hx with ⟨ex, x', hπnx', hx'⟩
            have hpow_eq : π ^ (e + 1) * (r_rem * (s2 * qP)) = π ^ (6 * ex) * x' ^ 6 := by
              have hl : π ^ (e + 1) * (r_rem * (s2 * qP)) = (π ^ e * r_rem) * (s2 * (π * qP)) := by
                rw [pow_succ]; apply ext <;> simp <;> grind
              have hr : π ^ (6 * ex) * x' ^ 6 = (π ^ ex * x') ^ 6 := by
                rw [mul_pow, ← npow_mul_gen, Nat.mul_comm ex 6]
              rw [hl, ← hs1_π, ← hqP, hpr, hx', hr]
            have hπnlhs : ¬ Dvd π (r_rem * (s2 * qP)) := fun h => by
              cases irreducible_dvd_mul hπ h with
              | inl h1 => exact hπnr h1
              | inr h2 => cases irreducible_dvd_mul hπ h2 with | inl h3 => exact hπ_ns2 h3 | inr h4 => exact hπnqP h4
            have hπnrhs : ¬ Dvd π (x' ^ 6) := fun h => hπnx' (irreducible_dvd_pow hπ h)
            have heq_exp : e + 1 = 6 * ex := by
              by_cases hlt : e + 1 < 6 * ex
              · exfalso
                have hd : Dvd (π ^ (e + 2)) (π ^ (e + 1) * (r_rem * (s2 * qP))) := by
                  rw [hpow_eq]; exact ⟨π ^ (6 * ex - (e + 2)) * x' ^ 6, by rw [← mul_assoc, ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                rcases hd with ⟨m, hm⟩
                exact hπnlhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero hπ) (e + 1)) (by rw [hm, pow_succ, mul_assoc])⟩
              · by_cases hgt : e + 1 > 6 * ex
                · exfalso
                  have hd : Dvd (π ^ (6 * ex + 1)) (π ^ (6 * ex) * x' ^ 6) := by
                    rw [← hpow_eq]; exact ⟨π ^ (e + 1 - (6 * ex + 1)) * (r_rem * (s2 * qP)), by rw [← mul_assoc (π ^ (6 * ex + 1)), ← npow_add, Nat.add_sub_of_le (by omega)]⟩
                  rcases hd with ⟨m, hm⟩
                  exact hπnrhs ⟨m, mul_left_cancel (pow_ne_zero (irred_ne_zero hπ) (6 * ex)) (by rw [hm, pow_succ, mul_assoc])⟩
                · omega
            omega
        have he3_mod : e3 % 6 = 0 ∨ e3 % 6 = 5 := by
          have hs1_p3 : s1 = p3 ^ e3 * (w2 ^ ew0 * r2) := by
            rw [hr1, hr2, ← mul_assoc, mul_comm (w2 ^ ew0) (p3 ^ e3), mul_assoc]
          have hnp3_rem : ¬ Dvd p3 (w2 ^ ew0 * r2) := fun h => by
            cases irreducible_dvd_mul p3_irred h with
            | inl hw => have hpw : Dvd p3 w2 := irreducible_dvd_pow p3_irred hw
                        have : (0 - 1 : Int) % 3 = 0 := (p3_dvd_iff w2).mp hpw; omega
            | inr hr => exact hnp3_r2 hr
          exact val3_mod e3 (w2 ^ ew0 * r2) p3_irred rfl three_eq_p3_p3b p3_not_dvd_p3b hnp3_rem hs1_p3
        have he3b_mod : e3b % 6 = 0 ∨ e3b % 6 = 5 := by
          have hs1_p3b : s1 = p3b ^ e3b * (w2 ^ ew0 * p3 ^ e3 * r3) := by
            rw [hs1_eq]; apply ext <;> simp <;> grind
          have hnp3b_rem : ¬ Dvd p3b (w2 ^ ew0 * p3 ^ e3 * r3) := fun h => by
            cases irreducible_dvd_mul p3b_irred h with
            | inl h1 => cases irreducible_dvd_mul p3b_irred h1 with
              | inl hw => have hpw : Dvd p3b w2 := irreducible_dvd_pow p3b_irred hw
                          have : (0 + 1 : Int) % 3 = 0 := (p3b_dvd_iff w2).mp hpw; omega
              | inr hp => exact p3b_not_dvd_p3 (irreducible_dvd_pow p3b_irred hp)
            | inr hr => exact hnp3b_r3 hr
          exact val3_mod e3b (w2 ^ ew0 * p3 ^ e3 * r3) p3b_irred rfl (by rw [three_eq_p3_p3b, mul_comm]) p3b_not_dvd_p3 hnp3b_rem hs1_p3b
        -- Assemble `s1 = u * ⟨ew, 0⟩ * g * t^6`!
        let t := w2 ^ (ew0 / 6) * p3 ^ (e3 / 6) * p3b ^ (e3b / 6) * t0
        have ht_ne : t ≠ 0 := mul_ne_zero' (mul_ne_zero' (mul_ne_zero'
          (pow_ne_zero (irred_ne_zero w2_irred) _) (pow_ne_zero (irred_ne_zero p3_irred) _))
          (pow_ne_zero (irred_ne_zero p3b_irred) _))
          (fun h0 => hs1_ne (by rw [hs1_eq, ht0, h0, pow_succ, mul_zero, mul_zero, mul_zero]))
        have hew_split : w2 ^ ew0 = w2 ^ ew * (w2 ^ (ew0 / 6)) ^ 6 := by
          rw [← npow_mul_gen, Nat.mul_comm (ew0 / 6) 6, ← npow_add, ← hew_mod, Nat.add_comm, Nat.div_add_mod]
        have he3_split : p3 ^ e3 = p3 ^ (e3 % 6) * (p3 ^ (e3 / 6)) ^ 6 := by
          rw [← npow_mul_gen, Nat.mul_comm (e3 / 6) 6, ← npow_add, Nat.add_comm, Nat.div_add_mod]
        have he3b_split : p3b ^ e3b = p3b ^ (e3b % 6) * (p3b ^ (e3b / 6)) ^ 6 := by
          rw [← npow_mul_gen, Nat.mul_comm (e3b / 6) 6, ← npow_add, Nat.add_comm, Nat.div_add_mod]
        have hunit_ew : ∃ sgn : SqrtNeg2, (sgn = 1 ∨ sgn = -1) ∧ w2 ^ ew = sgn * ⟨ew, 0⟩ := by
          rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · exact ⟨-1, Or.inr rfl, rfl⟩
          · exact ⟨1, Or.inl rfl, rfl⟩
        rcases hunit_ew with ⟨sgn, hsgn, hwew⟩
        let u := u0 * sgn
        have hu_pm : u = 1 ∨ u = -1 := by
          rcases unit_cases hu0_1 with rfl | rfl <;> rcases hsgn with rfl | rfl <;> decide
        let g := p3 ^ (e3 % 6) * p3b ^ (e3b % 6)
        have hg_mem : g ∈ z2SixF3 := by
          dsimp only [g]
          rcases he3_mod with h1 | h1 <;> rcases he3b_mod with h2 | h2 <;> rw [h1, h2] <;> decide
        refine ⟨u, g, t, hu_pm, hg_mem, ht_ne, ?_⟩
        rw [hs1_eq, ht0, hew_split, he3_split, he3b_split, hwew]
        dsimp only [u, g, t]
        have ht6 : (w2 ^ (ew0 / 6) * p3 ^ (e3 / 6) * p3b ^ (e3b / 6) * t0) ^ 6 =
                   (w2 ^ (ew0 / 6)) ^ 6 * (p3 ^ (e3 / 6)) ^ 6 * (p3b ^ (e3b / 6)) ^ 6 * t0 ^ 6 := by
          rw [mul_pow, mul_pow, mul_pow]
        rw [ht6]
        rw [mul_swap_mid (sgn * ⟨ew, 0⟩), mul_swap_mid ((sgn * ⟨ew, 0⟩) * p3 ^ (e3 % 6)),
            mul_swap_mid (((sgn * ⟨ew, 0⟩) * p3 ^ (e3 % 6)) * p3b ^ (e3b % 6))]
        congr 1
        rw [mul_comm (((sgn * ⟨ew, 0⟩) * p3 ^ (e3 % 6)) * p3b ^ (e3b % 6)) u0,
            mul_assoc (sgn * ⟨ew, 0⟩) (p3 ^ (e3 % 6)) (p3b ^ (e3b % 6)),
            ← mul_assoc u0 (sgn * ⟨ew, 0⟩), ← mul_assoc u0 sgn ⟨ew, 0⟩]
      rcases extract_factor (z - y) (z + y) 2 hdm_ne hfac (Or.inl ⟨rfl, rfl, rfl⟩) with ⟨u1, g1, a, hu1, hg1, ha_ne, ha_eq⟩
      rcases extract_factor (z + y) (z - y) 4 hdp_ne hfac2 (Or.inr ⟨rfl, rfl, rfl⟩) with ⟨u2, g2, b, hu2, hg2, hb_ne, hb_eq⟩
      -- Make `a`, `b` positive (since `(-a)^6 = a^6`!) and multiply `(y, z)` by `u1` so `u1 = 1`!
      rcases exists_sign_pos ha_ne with ⟨sa, hsa, hpos_a⟩
      rcases exists_sign_pos hb_ne with ⟨sb, hsb, hpos_b⟩
      have hsa6 : sa ^ 6 = 1 := by rcases hsa with rfl | rfl <;> rfl
      have hsb6 : sb ^ 6 = 1 := by rcases hsb with rfl | rfl <;> rfl
      let a' := sa * a; let b' := sb * b
      have ha6' : a' ^ 6 = a ^ 6 := by rw [mul_pow, hsa6, one_mul]
      have hb6' : b' ^ 6 = b ^ 6 := by rw [mul_pow, hsb6, one_mul]
      have ha'_le : norm a' ≤ 8 := Classical.byContradiction fun hgt => by
        have h96 : 9 ^ 6 ≤ norm a' ^ 6 := Nat.pow_le_pow_left (by omega : 9 ≤ norm a') 6
        have hg1_pos : norm g1 ≥ 1 := by
          simp only [z2SixF3, List.mem_cons, List.not_mem_nil, or_false] at hg1
          rcases hg1 with rfl | rfl | rfl | rfl <;> decide
        have hu1_n : norm u1 = 1 := by rcases hu1 with rfl | rfl <;> rfl
        have hnm : norm (z - y) = 4 * norm g1 * norm a' ^ 6 := by
          rw [ha_eq, ← ha6', norm_mul_z2, norm_mul_z2, norm_mul_z2, hu1_n, Nat.one_mul, norm_pow_z2]; rfl
        have h4g : 4 ≤ 4 * norm g1 := by omega
        have := Nat.mul_le_mul h4g h96; omega
      have hb'_le : norm b' ≤ 8 := Classical.byContradiction fun hgt => by
        have h96 : 9 ^ 6 ≤ norm b' ^ 6 := Nat.pow_le_pow_left (by omega : 9 ≤ norm b') 6
        have hg2_pos : norm g2 ≥ 1 := by
          simp only [z2SixF3, List.mem_cons, List.not_mem_nil, or_false] at hg2
          rcases hg2 with rfl | rfl | rfl | rfl <;> decide
        have hu2_n : norm u2 = 1 := by rcases hu2 with rfl | rfl <;> rfl
        have hnm : norm (z + y) = 16 * norm g2 * norm b' ^ 6 := by
          rw [hb_eq, ← hb6', norm_mul_z2, norm_mul_z2, norm_mul_z2, hu2_n, Nat.one_mul, norm_pow_z2]; rfl
        have h16g : 16 ≤ 16 * norm g2 := by omega
        have := Nat.mul_le_mul h16g h96; omega
      let y' := u1 * y; let z' := u1 * z
      have hu1_sq : u1 * u1 = 1 := by rcases hu1 with rfl | rfl <;> rfl
      have hu1_6 : u1 ^ 6 = 1 := by rcases hu1 with rfl | rfl <;> rfl
      have hu1_ne : u1 ≠ 0 := by rcases hu1 with rfl | rfl <;> decide
      have hy' : y' ≠ 0 := mul_ne_zero' hu1_ne hy
      have hz' : z' ≠ 0 := mul_ne_zero' hu1_ne hz
      have hdm' : z' - y' = ⟨2, 0⟩ * g1 * a' ^ 6 := by
        have : z' - y' = u1 * (z - y) := by simp only [y', z', sub_eq_add_neg, left_distrib, mul_neg]
        rw [this, ha_eq, ← ha6']
        rcases hu1 with rfl | rfl <;> (apply ext <;> simp <;> grind)
      let u12 := u1 * u2
      have hu12 : u12 = 1 ∨ u12 = -1 := by rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> decide
      have hdp' : z' + y' = u12 * (⟨4, 0⟩ * g2 * b' ^ 6) := by
        have : z' + y' = u1 * (z + y) := (left_distrib u1 z y).symm
        rw [this, hb_eq, ← hb6']; dsimp only [u12]; apply ext <;> simp <;> grind
      have hu_mem : z' - y' ∈ z2SixU := by
        unfold z2SixU
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨g1, hg1, List.mem_map.mpr ⟨a', mem_z2Disk8Pos hpos_a ha'_le, hdm'.symm⟩⟩
        · have : norm (z' - y') = norm (z - y) := by
            have : z' - y' = u1 * (z - y) := by simp only [y', z', sub_eq_add_neg, left_distrib, mul_neg]
            rw [this, norm_mul_z2, show norm u1 = 1 from by rcases hu1 with rfl | rfl <;> rfl, Nat.one_mul]
          rw [this]; exact decide_eq_true hdm_bd
      have hv_mem : z' + y' ∈ z2SixV := by
        unfold z2SixV
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨g2, hg2, List.mem_flatMap.mpr ⟨b', mem_z2Disk8Pos hpos_b hb'_le, ?_⟩⟩
          rw [hdp']
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases hu12 with h1 | h1 <;> rw [h1]
          · left; rw [one_mul]
          · right; apply ext <;> simp <;> omega
        · have : norm (z' + y') = norm (z + y) := by
            have : z' + y' = u1 * (z + y) := (left_distrib u1 z y).symm
            rw [this, norm_mul_z2, show norm u1 = 1 from by rcases hu1 with rfl | rfl <;> rfl, Nat.one_mul]
          rw [this]; exact decide_eq_true hdp_bd
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp z2_n6_check (z' - y') hu_mem) (z' + y') hv_mem
      unfold checkZ2SixPair at hchk; dsimp only at hchk
      have hr1 : (z' - y').re + (z' + y').re = 2 * z'.re := by simp only [re_sub, re_add]; omega
      have hi1 : (z' - y').im + (z' + y').im = 2 * z'.im := by simp only [im_sub, im_add]; omega
      have hr2 : (z' + y').re - (z' - y').re = 2 * y'.re := by simp only [re_sub, re_add]; omega
      have hi2 : (z' + y').im - (z' - y').im = 2 * y'.im := by simp only [im_sub, im_add]; omega
      rw [hr1, hi1, hr2, hi2] at hchk
      have hm1 : (2 * z'.re) % 2 = 0 := by omega
      have hm2 : (2 * z'.im) % 2 = 0 := by omega
      have hdz : (⟨(2 * z'.re) / 2, (2 * z'.im) / 2⟩ : SqrtNeg2) = z' := by apply ext <;> simp <;> omega
      have hdy : (⟨(2 * y'.re) / 2, (2 * y'.im) / 2⟩ : SqrtNeg2) = y' := by apply ext <;> simp <;> omega
      simp only [hm1, hm2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdz, hdy,
                 beq_false_of_ne hy', beq_false_of_ne hz', Bool.or_self, Bool.false_eq_true] at hchk
      have hnp := not_pow_of_checkNotPowK hchk (norm x)
      have heq_norm : norm x ^ 6 = norm (z' ^ 6 - y' ^ 6) := by
        have hzy' : z' ^ 6 - y' ^ 6 = z ^ 6 - y ^ 6 := by
          simp only [y', z', mul_pow, hu1_6, one_mul]
        rw [hzy', ← heq', norm_pow_z2]
      exact hnp heq_norm
    -- Show `w2^3 ∣ (z + y)` OR `w2^3 ∣ (z - y)` (since `w2^6 ∣ x^6 = (z-y)*(z+y)*(P1*P2)` and `w2 ∤ P1*P2`):
    have heq' : x ^ 6 = z ^ 6 - y ^ 6 := by
      rw [← heq]; apply ext <;> simp only [re_add, im_add, re_sub, im_sub] <;> omega
    have hw6_prod : Dvd (w2 ^ 6) ((z - y) * (z + y)) := by
      have h1 : Dvd (w2 ^ 6) (((z - y) * (z + y)) * ((z ^ 2 + y * z + y ^ 2) * (z ^ 2 - y * z + y ^ 2))) := by
        rw [mul_assoc, diff_pow6_factor, ← heq']
        rcases hwx with ⟨k, hk⟩; exact ⟨k ^ 6, by rw [hk, mul_pow]⟩
      have hnw_P : ¬ Dvd w2 ((z ^ 2 + y * z + y ^ 2) * (z ^ 2 - y * z + y ^ 2)) := fun h => by
        have hyo : y.re % 2 ≠ 0 := fun h' => hnwy ((w2_dvd_iff y).mpr h')
        have hzo : z.re % 2 ≠ 0 := fun h' => hnwz ((w2_dvd_iff z).mpr h')
        have hy1 : y.re % 2 = 1 := by omega
        have hz1 : z.re % 2 = 1 := by omega
        have h1' : (y.re * y.re) % 2 = 1 := by rw [Int.mul_emod, hy1]; rfl
        have h2' : (z.re * z.re) % 2 = 1 := by rw [Int.mul_emod, hz1]; rfl
        have h3' : (y.re * z.re) % 2 = 1 := by rw [Int.mul_emod, hy1, hz1]; rfl
        have hz2 : z ^ 2 = z * z := by rw [pow_succ, pow_succ, pow_zero, one_mul]
        have hy2 : y ^ 2 = y * y := by rw [pow_succ, pow_succ, pow_zero, one_mul]
        have hev : ∀ a b : Int, (2 * a * b) % 2 = 0 := fun a b => by rw [Int.mul_assoc]; omega
        have e1 := hev z.im z.im; have e2 := hev y.im z.im; have e3 := hev y.im y.im
        cases irreducible_dvd_mul w2_irred h with
        | inl hP1 =>
          have hP1' := (w2_dvd_iff _).mp hP1
          rw [hz2, hy2] at hP1'; simp only [re_add, re_mul] at hP1'; omega
        | inr hP2 =>
          have hP2' := (w2_dvd_iff _).mp hP2
          rw [hz2, hy2] at hP2'; simp only [re_add, re_sub, re_mul] at hP2'; omega
      exact pow_dvd_of_pow_dvd_mul w2_irred hnw_P 6 h1
    by_cases hw3p : Dvd (w2 ^ 3) (z + y)
    · exact kill_ordered_yz hy hz hyz hby hbz hnwy hnwz heq' hw3p
    · -- Since `w2^3 ∤ (z + y)`, `v_{w2}(z + y) ≤ 2`, so `v_{w2}(z - y) ≥ 4 ≥ 3`! Swap `y ↔ -y`!
      have hdp_ne : z + y ≠ 0 := fun h0 => hw3p (by rw [h0]; exact dvd_zero _)
      rcases extract_prime w2_irred hdp_ne with ⟨ep, rp, hnw_rp, hrp⟩
      have hep_le : ep ≤ 2 := Classical.byContradiction fun hgt =>
        hw3p ⟨w2 ^ (ep - 3) * rp, by rw [hrp, ← mul_assoc, ← npow_add, Nat.add_sub_cancel' (by omega)]⟩
      have hw3m : Dvd (w2 ^ 3) (z - y) := by
        have h4 : Dvd (w2 ^ (6 - ep)) (z - y) := by
          have hd : Dvd (w2 ^ 6) ((z - y) * (w2 ^ ep * rp)) := by rw [← hrp]; exact hw6_prod
          rcases hd with ⟨m, hm⟩
          have hd' : Dvd (w2 ^ (6 - ep)) ((z - y) * rp) := by
            refine ⟨m, ?_⟩
            have hmul : w2 ^ ep * ((z - y) * rp) = w2 ^ ep * (w2 ^ (6 - ep) * m) := by
              have h1 : w2 ^ ep * ((z - y) * rp) = (z - y) * (w2 ^ ep * rp) := by
                rw [← mul_assoc, mul_comm (w2 ^ ep) (z - y), mul_assoc]
              have h2 : w2 ^ ep * (w2 ^ (6 - ep) * m) = w2 ^ 6 * m := by
                rw [← mul_assoc, ← npow_add, Nat.add_sub_cancel' (by omega)]
              rw [h1, hm, h2]
            exact mul_left_cancel (pow_ne_zero (irred_ne_zero w2_irred) ep) hmul
          exact pow_dvd_of_pow_dvd_mul w2_irred hnw_rp (6 - ep) hd'
        exact dvd_trans ⟨w2 ^ (6 - ep - 3), by rw [← npow_add, Nat.add_sub_cancel' (by omega)]⟩ h4
      have hny : -y ≠ 0 := fun h => hy (by rw [← neg_neg y, h, neg_zero'])
      have heq_ny : x ^ 6 = z ^ 6 - (-y) ^ 6 := by rw [neg_pow_even y 3]; exact heq'
      have hsum_ny : z + (-y) = z - y := (sub_eq_add_neg z y).symm
      exact kill_ordered_yz hny hz (isCoprime_neg_left hyz) (by rw [norm_neg_z2]; exact hby) hbz
        (fun h => hnwy (dvd_neg_iff.mp h)) hnwz heq_ny (by rw [hsum_ny]; exact hw3m)
  rcases hwx_or_y with hwx | hwy
  · exact kill_w2_x hx hy hz hxy hyz hzx hbx hby hbz heq hwx
  · exact kill_w2_x hy hx hz (isCoprime_symm hxy) (isCoprime_symm hzx) (isCoprime_symm hyz)
      hby hbx hbz (by rw [add_comm]; exact heq) hwy

end SqrtNeg2

end GaussianFLT
