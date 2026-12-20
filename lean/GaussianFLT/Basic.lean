/-
  GaussianFLT/Basic.lean
  Core algebraic infrastructure (100% self-contained in Lean 4.34.1, zero sorry):
  - Generic Norm-Euclidean Domain interface with Bezout's identity, Euclid's lemma,
    prime = irreducible, and coprime k-th power splitting.
  - Concrete Norm-Euclidean rings: Int, Z[i] (GaussInt), Z[sqrt(-2)] (SqrtNeg2),
    Z[sqrt(3)] (Sqrt3), O_{Q(sqrt(-7))} (Heegner7), Z[zeta_3] (EisenInt).
  - Kernel-verified sharp counterexamples for all theorems.
-/

namespace GaussianFLT

-- ============================================================================
-- ELEMENTARY INTEGER / NAT HELPERS
-- ============================================================================

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    grind

theorem sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl h0 => exact h0
  | inr h0 => exact h0

theorem sq_eq_natAbs_sq (x : Int) : x * x = (x.natAbs : Int) * (x.natAbs : Int) := by
  by_cases h : 0 ≤ x
  · have : (x.natAbs : Int) = x := Int.natAbs_of_nonneg h
    rw [this]
  · have : (x.natAbs : Int) = -x := by omega
    rw [this]; grind

theorem nat_mul_eq_one {a b : Nat} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  cases a with
  | zero => simp at h
  | succ a' =>
    cases b with
    | zero => simp at h
    | succ b' =>
      cases a' with
      | zero => simp at h; exact ⟨rfl, by omega⟩
      | succ a'' =>
        have hge : (a'' + 2) * (b' + 1) ≥ 2 * 1 := Nat.mul_le_mul (by omega) (by omega)
        change (a'' + 2) * (b' + 1) = 1 at h
        omega

theorem nat_pow_ne_zero {a : Nat} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    intro h
    cases Nat.mul_eq_zero.mp h with
    | inl h1 => exact nat_pow_ne_zero ha n h1
    | inr h2 => exact ha h2

theorem natAbs_sq_eq_one {x : Int} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have h1 : (x.natAbs : Int) * (x.natAbs : Int) = 1 := by rw [← sq_eq_natAbs_sq, h]
  have h2 : x.natAbs * x.natAbs = 1 := by omega
  have h3 : x.natAbs = 1 := (nat_mul_eq_one h2).1
  omega

/-- Nearest-integer rounding division: satisfies `2 * (a - roundDiv a b * b).natAbs ≤ b.natAbs`
    for every nonzero integer `b`. -/
def roundDiv (a b : Int) : Int :=
  if b > 0 then (2 * a + b) / (2 * b)
  else if b < 0 then -((2 * a + (-b)) / (2 * (-b)))
  else 0

theorem roundDiv_rem_bound (a b : Int) (hb : b > 0) :
    2 * ((a - roundDiv a b * b).natAbs : Int) ≤ b := by
  simp only [roundDiv, hb, ↓reduceIte]
  have h1 : (2 * b) * ((2 * a + b) / (2 * b)) + (2 * a + b) % (2 * b) = 2 * a + b :=
    Int.mul_ediv_add_emod (2 * a + b) (2 * b)
  have h2 : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg (2 * a + b) (by omega)
  have h3 : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos (2 * a + b) (by omega)
  have h4 : (2 * b) * ((2 * a + b) / (2 * b)) = 2 * (((2 * a + b) / (2 * b)) * b) := by grind
  omega

theorem roundDiv_rem_bound_nz (a b : Int) (hb : b ≠ 0) :
    2 * ((a - roundDiv a b * b).natAbs : Int) ≤ (b.natAbs : Int) := by
  by_cases hpos : b > 0
  · have := roundDiv_rem_bound a b hpos
    omega
  · have hneg : b < 0 := by omega
    have hpos' : -b > 0 := by omega
    have h1 := roundDiv_rem_bound a (-b) hpos'
    simp only [roundDiv, hpos, ↓reduceIte, hneg, hpos'] at h1 ⊢
    have hmul : -((2 * a + -b) / (2 * -b)) * b = (2 * a + -b) / (2 * -b) * -b := by grind
    rw [hmul]
    omega

theorem sq_bound_of_round (r d : Int) (h : 2 * (r.natAbs : Int) ≤ (d.natAbs : Int)) :
    4 * (r * r) ≤ d * d := by
  have ha := Int.mul_le_mul h h (by omega) (by omega)
  have hr := sq_eq_natAbs_sq r
  have hd := sq_eq_natAbs_sq d
  grind

-- ============================================================================
-- GENERIC NORM-EUCLIDEAN DOMAIN INTERFACE
-- ============================================================================

class NormEuclidean (R : Type) extends Zero R, One R, Add R, Sub R, Neg R, Mul R where
  norm : R → Nat
  ediv : R → R → R
  emod : R → R → R
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  norm_zero : norm 0 = 0
  norm_one : norm 1 = 1
  norm_mul : ∀ a b : R, norm (a * b) = norm a * norm b
  norm_eq_zero : ∀ a : R, norm a = 0 ↔ a = 0
  unit_inv : ∀ u : R, norm u = 1 → ∃ v : R, u * v = 1
  ediv_add_emod : ∀ a b : R, b ≠ 0 → a = ediv a b * b + emod a b
  norm_emod_lt : ∀ a b : R, b ≠ 0 → norm (emod a b) < norm b

namespace NormEuclidean

variable {R : Type} [NormEuclidean R]

def npow : R → Nat → R
  | _, 0 => 1
  | a, n + 1 => npow a n * a

instance : HPow R Nat R := ⟨npow⟩

theorem pow_zero (a : R) : a ^ 0 = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add_cancel (a : R) : -a + a = 0 := by rw [add_comm, add_neg_cancel]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = a * b + -(a * b) := by
    rw [← left_distrib, add_neg_cancel, mul_zero, add_neg_cancel]
  exact add_left_cancel h

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : -a + -(-a) = -a + a := by rw [add_neg_cancel, neg_add_cancel]
  exact add_left_cancel h

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem mul_eq_zero {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hn : norm a * norm b = 0 := by rw [← norm_mul, h, norm_zero]
  cases Nat.mul_eq_zero.mp hn with
  | inl ha => exact Or.inl ((norm_eq_zero a).mp ha)
  | inr hb => exact Or.inr ((norm_eq_zero b).mp hb)

theorem mul_left_cancel {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  cases mul_eq_zero h1 with
  | inl h0 => exact absurd h0 ha
  | inr hbc => exact eq_of_sub_eq_zero hbc

theorem mul_right_cancel {a b c : R} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem norm_pow (a : R) : ∀ n : Nat, norm (a ^ n) = norm a ^ n
  | 0 => by simp [pow_zero, norm_one]
  | n + 1 => by simp [pow_succ, norm_mul, norm_pow a n, Nat.pow_succ]

theorem mul_pow (a b : R) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp [pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow a b n]
    rw [mul_assoc, ← mul_assoc (b ^ n) a b, mul_comm (b ^ n) a, mul_assoc, ← mul_assoc]

theorem one_pow : ∀ n : Nat, (1 : R) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, one_pow n, one_mul]

theorem pow_ne_zero {a : R} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  intro h
  have hn := norm_pow a n
  rw [h, norm_zero] at hn
  have hna : norm a ≠ 0 := fun h0 => ha ((norm_eq_zero a).mp h0)
  exact nat_pow_ne_zero hna n hn.symm

def Dvd (a b : R) : Prop := ∃ c : R, b = a * c
def IsUnit (u : R) : Prop := ∃ v : R, u * v = 1
def IsCoprime (a b : R) : Prop := ∃ u v : R, u * a + v * b = 1
def Irreducible (p : R) : Prop :=
  norm p > 1 ∧ ∀ d : R, Dvd d p → norm d = 1 ∨ norm d = norm p

theorem isUnit_iff_norm_eq_one (u : R) : IsUnit u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have hn : norm u * norm v = 1 := by rw [← norm_mul, hv, norm_one]
    exact (nat_mul_eq_one hn).1
  · exact unit_inv u

theorem dvd_refl (a : R) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_zero (a : R) : Dvd a 0 := ⟨0, (mul_zero a).symm⟩
theorem one_dvd (a : R) : Dvd 1 a := ⟨a, (one_mul a).symm⟩

theorem dvd_trans {a b c : R} (hab : Dvd a b) (hbc : Dvd b c) : Dvd a c := by
  rcases hab with ⟨x, rfl⟩; rcases hbc with ⟨y, rfl⟩
  exact ⟨x * y, mul_assoc a x y⟩

theorem dvd_mul_right (a b : R) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : R) : Dvd b (a * b) := ⟨a, mul_comm a b⟩

theorem dvd_add {a b c : R} (hab : Dvd a b) (hac : Dvd a c) : Dvd a (b + c) := by
  rcases hab with ⟨x, rfl⟩; rcases hac with ⟨y, rfl⟩
  exact ⟨x + y, (left_distrib a x y).symm⟩

theorem dvd_sub {a b c : R} (hab : Dvd a b) (hac : Dvd a c) : Dvd a (b - c) := by
  rcases hab with ⟨x, rfl⟩; rcases hac with ⟨y, rfl⟩
  exact ⟨x - y, (mul_sub a x y).symm⟩

theorem dvd_mul_of_dvd_left {a b : R} (hab : Dvd a b) (c : R) : Dvd a (b * c) :=
  dvd_trans hab (dvd_mul_right b c)

theorem dvd_mul_of_dvd_right {a b : R} (hab : Dvd a b) (c : R) : Dvd a (c * b) :=
  dvd_trans hab (dvd_mul_left c b)

theorem isCoprime_symm {a b : R} (h : IsCoprime a b) : IsCoprime b a := by
  rcases h with ⟨u, v, huv⟩
  exact ⟨v, u, by rw [add_comm, huv]⟩

theorem isCoprime_one_left (a : R) : IsCoprime 1 a :=
  ⟨1, 0, by rw [one_mul, zero_mul, add_zero]⟩

theorem isCoprime_of_dvd_left {a a' b : R} (hd : Dvd a' a) (h : IsCoprime a b) : IsCoprime a' b := by
  rcases hd with ⟨c, rfl⟩
  rcases h with ⟨u, v, huv⟩
  refine ⟨u * c, v, ?_⟩
  have heq : u * c * a' = u * (a' * c) := by rw [mul_assoc, mul_comm c a']
  rw [heq, huv]

theorem isCoprime_mul_left {a b c : R} (ha : IsCoprime a c) (hb : IsCoprime b c) :
    IsCoprime (a * b) c := by
  rcases ha with ⟨u1, v1, h1⟩
  rcases hb with ⟨u2, v2, h2⟩
  refine ⟨u1 * u2, u1 * a * v2 + v1 * u2 * b + v1 * v2 * c, ?_⟩
  have hprod : (u1 * a + v1 * c) * (u2 * b + v2 * c) = 1 := by rw [h1, h2, one_mul]
  rw [left_distrib, right_distrib, right_distrib] at hprod
  have e1 : u1 * a * (u2 * b) = u1 * u2 * (a * b) := by
    rw [mul_assoc u1 a (u2 * b), ← mul_assoc a u2 b, mul_comm a u2, mul_assoc u2 a b, ← mul_assoc u1 u2 (a * b)]
  have e2 : v1 * c * (u2 * b) = v1 * u2 * b * c := by
    rw [mul_assoc v1 c (u2 * b), mul_comm c (u2 * b), ← mul_assoc v1 (u2 * b) c, ← mul_assoc v1 u2 b]
  have e3 : u1 * a * (v2 * c) = u1 * a * v2 * c := by
    rw [← mul_assoc (u1 * a) v2 c]
  have e4 : v1 * c * (v2 * c) = v1 * v2 * c * c := by
    rw [mul_assoc v1 c (v2 * c), ← mul_assoc c v2 c, mul_comm c v2, mul_assoc v2 c c, ← mul_assoc v1 v2 (c * c), ← mul_assoc (v1 * v2) c c]
  rw [e1, e2, e3, e4] at hprod
  rw [right_distrib, right_distrib]
  rw [add_assoc (u1 * u2 * (a * b)) (v1 * u2 * b * c),
      ← add_assoc (v1 * u2 * b * c) (u1 * a * v2 * c) (v1 * v2 * c * c),
      add_comm (v1 * u2 * b * c) (u1 * a * v2 * c)] at hprod
  exact hprod

theorem isCoprime_pow_left {a b : R} (h : IsCoprime a b) : ∀ n : Nat, IsCoprime (a ^ n) b
  | 0 => isCoprime_one_left b
  | n + 1 => by rw [pow_succ]; exact isCoprime_mul_left (isCoprime_pow_left h n) h

theorem bezout_aux : ∀ (n : Nat) (a b : R), norm b ≤ n →
    ∃ g u v : R, Dvd g a ∧ Dvd g b ∧ g = u * a + v * b
  | 0, a, b, hnb => by
    have hb0 : b = 0 := (norm_eq_zero b).mp (Nat.eq_zero_of_le_zero hnb)
    subst hb0
    exact ⟨a, 1, 0, dvd_refl a, dvd_zero a, by rw [one_mul, zero_mul, add_zero]⟩
  | n + 1, a, b, hnb => by
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨a, 1, 0, dvd_refl a, dvd_zero a, by rw [one_mul, zero_mul, add_zero]⟩
    · have hlt : norm (emod a b) < norm b := norm_emod_lt a b hb0
      have hle : norm (emod a b) ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hnb)
      rcases bezout_aux n b (emod a b) hle with ⟨g, u, v, hgb, hgr, hlin⟩
      have ha_eq : a = ediv a b * b + emod a b := ediv_add_emod a b hb0
      have hga : Dvd g a := by
        rw [ha_eq]
        exact dvd_add (dvd_mul_of_dvd_right hgb (ediv a b)) hgr
      have hrem : emod a b = a - ediv a b * b := by
        apply add_left_cancel (a := ediv a b * b)
        rw [← ha_eq, sub_eq_add_neg, add_comm a, ← add_assoc, add_neg_cancel, zero_add]
      refine ⟨g, v, u - v * ediv a b, hga, hgb, ?_⟩
      rw [hlin, hrem, mul_sub, sub_mul, mul_assoc v (ediv a b) b]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      rw [add_comm (u * b) (v * a + -(v * (ediv a b * b)))]
      rw [add_assoc (v * a) (-(v * (ediv a b * b))) (u * b)]
      rw [add_comm (-(v * (ediv a b * b))) (u * b)]

theorem bezout (a b : R) : ∃ g u v : R, Dvd g a ∧ Dvd g b ∧ g = u * a + v * b :=
  bezout_aux (norm b) a b (Nat.le_refl _)

theorem isCoprime_of_no_common_divisor {a b : R}
    (h : ∀ d : R, Dvd d a → Dvd d b → norm d = 1) : IsCoprime a b := by
  rcases bezout a b with ⟨g, u, v, hga, hgb, hlin⟩
  have hg1 : norm g = 1 := h g hga hgb
  rcases (isUnit_iff_norm_eq_one g).mpr hg1 with ⟨gi, hgi⟩
  refine ⟨gi * u, gi * v, ?_⟩
  rw [mul_assoc, mul_assoc, ← left_distrib, ← hlin, mul_comm, hgi]

theorem dvd_of_dvd_mul_left {a b c : R} (hcop : IsCoprime a b) (hd : Dvd a (b * c)) : Dvd a c := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hd with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  rw [left_distrib]
  have h1 : a * (u * c) = u * a * c := by rw [← mul_assoc, mul_comm a u]
  have h2 : a * (v * k) = v * (a * k) := by rw [← mul_assoc, mul_comm a v, mul_assoc]
  rw [h1, h2, ← hk, ← mul_assoc v b c, ← right_distrib, huv, one_mul]

theorem isCoprime_of_irreducible_not_dvd {p b : R} (hp : Irreducible p) (hnd : ¬ Dvd p b) :
    IsCoprime p b := by
  rcases bezout p b with ⟨g, u, v, hgp, hgb, hlin⟩
  cases hp.2 g hgp with
  | inl hgu =>
    rcases (isUnit_iff_norm_eq_one g).mpr hgu with ⟨gi, hgi⟩
    refine ⟨gi * u, gi * v, ?_⟩
    rw [mul_assoc, mul_assoc, ← left_distrib, ← hlin, mul_comm, hgi]
  | inr hgp_eq =>
    exfalso
    rcases hgp with ⟨c, hpc⟩
    have hn : norm p = norm g * norm c := by rw [hpc, norm_mul]
    rw [hgp_eq] at hn
    have hp1 : norm p > 1 := hp.1
    have hng_pos : 0 < norm g := by omega
    have hnc1 : norm c = 1 := by
      have : norm p * 1 = norm p * norm c := by rw [Nat.mul_one]; exact hn
      exact (Nat.mul_left_cancel (by omega : 0 < norm p) this).symm
    rcases (isUnit_iff_norm_eq_one c).mpr hnc1 with ⟨ci, hci⟩
    have hpg : Dvd p g := ⟨ci, by rw [hpc, mul_assoc, hci, mul_one]⟩
    exact hnd (dvd_trans hpg hgb)

theorem irreducible_dvd_mul {p a b : R} (hp : Irreducible p) (hd : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases hpa : Dvd p a
  · exact Or.inl hpa
  · exact Or.inr (dvd_of_dvd_mul_left (isCoprime_of_irreducible_not_dvd hp hpa) hd)

theorem irreducible_dvd_pow {p a : R} (hp : Irreducible p) :
    ∀ {n : Nat}, Dvd p (a ^ n) → Dvd p a
  | 0, h => by
    exfalso
    rcases h with ⟨c, hc⟩
    have hn : (1 : Nat) = norm p * norm c := by
      rw [← norm_one (R := R), ← pow_zero a, hc, norm_mul]
    have hp1 := hp.1
    have h1 := (nat_mul_eq_one hn.symm).1
    omega
  | n + 1, h => by
    rw [pow_succ] at h
    cases irreducible_dvd_mul hp h with
    | inl h1 => exact irreducible_dvd_pow hp h1
    | inr h2 => exact h2

theorem exists_irreducible_dvd_aux : ∀ (n : Nat) (a : R), norm a ≤ n → norm a > 1 →
    ∃ p : R, Irreducible p ∧ Dvd p a
  | 0, a, hn, h1 => by omega
  | n + 1, a, hn, h1 => by
    by_cases hirr : Irreducible a
    · exact ⟨a, hirr, dvd_refl a⟩
    · unfold Irreducible at hirr
      have hex : ∃ d : R, Dvd d a ∧ norm d ≠ 1 ∧ norm d ≠ norm a := by
        exact Classical.byContradiction fun hne => hirr ⟨h1, fun d hd => by
          by_cases h1d : norm d = 1
          · exact Or.inl h1d
          · by_cases had : norm d = norm a
            · exact Or.inr had
            · exact absurd ⟨d, hd, h1d, had⟩ hne⟩
      rcases hex with ⟨d, hd, hd1, hda⟩
      rcases hd with ⟨c, hca⟩
      have hmul : norm a = norm d * norm c := by rw [hca, norm_mul]
      have hd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hmul; omega
      have hc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hmul; omega
      have hc1 : norm c ≠ 1 := fun h1c => by rw [h1c, Nat.mul_one] at hmul; exact hda hmul.symm
      have hd_gt : norm d > 1 := by omega
      have hc_gt : norm c > 1 := by omega
      have hd_lt : norm d < norm a := by
        have : norm d * 2 ≤ norm d * norm c := Nat.mul_le_mul_left (norm d) hc_gt
        omega
      rcases exists_irreducible_dvd_aux n d (by omega) hd_gt with ⟨p, hp, hpd⟩
      exact ⟨p, hp, dvd_trans hpd ⟨c, hca⟩⟩

theorem exists_irreducible_dvd {a : R} (ha : norm a > 1) : ∃ p : R, Irreducible p ∧ Dvd p a :=
  exists_irreducible_dvd_aux (norm a) a (Nat.le_refl _) ha

theorem coprime_mul_eq_pow_aux (k : Nat) (hk : k ≥ 1) :
    ∀ (n : Nat) (a b c : R), norm a ≤ n → a ≠ 0 → IsCoprime a b → a * b = c ^ k →
    ∃ u v x y : R, u * v = 1 ∧ a = u * x ^ k ∧ b = v * y ^ k
  | 0, a, _, _, hna, ha0, _, _ =>
    absurd ((norm_eq_zero a).mp (Nat.eq_zero_of_le_zero hna)) ha0
  | n + 1, a, b, c, hna, ha0, hcop, heq => by
    by_cases h1 : norm a = 1
    · rcases (isUnit_iff_norm_eq_one a).mpr h1 with ⟨v, hv⟩
      refine ⟨a, v, 1, c, hv, ?_, ?_⟩
      · rw [one_pow, mul_one]
      · have h2 : v * (a * b) = v * (c ^ k) := congrArg (v * ·) heq
        rw [← mul_assoc, mul_comm v a, hv, one_mul] at h2
        exact h2
    · have ha_gt : norm a > 1 := by
        have : norm a ≠ 0 := fun h0 => ha0 ((norm_eq_zero a).mp h0)
        omega
      rcases exists_irreducible_dvd ha_gt with ⟨p, hp, hpa⟩
      have hp_ne : p ≠ 0 := fun h0 => by have := hp.1; rw [h0, norm_zero] at this; omega
      have hpc_pow : Dvd p (c ^ k) := by
        rw [← heq]; exact dvd_mul_of_dvd_left hpa b
      have hpc : Dvd p c := irreducible_dvd_pow hp hpc_pow
      rcases hpc with ⟨c', hc'⟩
      have hpk_ab : Dvd (p ^ k) (a * b) := by
        refine ⟨c' ^ k, ?_⟩
        rw [heq, hc', mul_pow]
      have hp_nb : ¬ Dvd p b := by
        intro hpb
        rcases hcop with ⟨u, v, huv⟩
        have hp1 : Dvd p 1 := by
          rw [← huv]
          exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v)
        rcases hp1 with ⟨w, hw⟩
        have hnw : (1 : Nat) = norm p * norm w := by rw [← norm_one (R := R), hw, norm_mul]
        have h1 := (nat_mul_eq_one hnw.symm).1
        have := hp.1; omega
      have hpk_cop_b : IsCoprime (p ^ k) b :=
        isCoprime_pow_left (isCoprime_of_irreducible_not_dvd hp hp_nb) k
      have hpk_a : Dvd (p ^ k) a := by
        rw [mul_comm] at hpk_ab
        exact dvd_of_dvd_mul_left hpk_cop_b hpk_ab
      rcases hpk_a with ⟨a', ha'⟩
      have ha'_ne : a' ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha'; exact ha0 ha'
      have hna'_lt : norm a' < norm a := by
        have hm : norm a = norm p ^ k * norm a' := by rw [ha', norm_mul, norm_pow]
        have hpk_gt : norm p ^ k > 1 := by
          have hp2 : norm p ≥ 2 := hp.1
          have : 2 ^ 1 ≤ norm p ^ k :=
            Nat.le_trans (Nat.pow_le_pow_left hp2 1) (Nat.pow_le_pow_right (by omega) hk)
          omega
        have hna'_pos : norm a' ≥ 1 := by
          have : norm a' ≠ 0 := fun h0 => ha'_ne ((norm_eq_zero a').mp h0)
          omega
        have : 2 * norm a' ≤ norm p ^ k * norm a' := Nat.mul_le_mul_right (norm a') hpk_gt
        omega
      have heq' : a' * b = c' ^ k := by
        have h1 : p ^ k * (a' * b) = p ^ k * (c' ^ k) := by
          rw [← mul_assoc, ← ha', heq, hc', mul_pow]
        exact mul_left_cancel (pow_ne_zero hp_ne k) h1
      have hcop' : IsCoprime a' b := isCoprime_of_dvd_left ⟨p ^ k, by rw [mul_comm, ha']⟩ hcop
      rcases coprime_mul_eq_pow_aux k hk n a' b c' (by omega) ha'_ne hcop' heq' with
        ⟨u, v, x', y, huv, hax', hby⟩
      refine ⟨u, v, p * x', y, huv, ?_, hby⟩
      rw [ha', hax', mul_pow, ← mul_assoc, mul_comm (p ^ k) u, mul_assoc]

theorem coprime_mul_eq_pow {a b c : R} {k : Nat} (hk : k ≥ 1)
    (ha : a ≠ 0) (hcop : IsCoprime a b) (heq : a * b = c ^ k) :
    ∃ u v x y : R, u * v = 1 ∧ a = u * x ^ k ∧ b = v * y ^ k :=
  coprime_mul_eq_pow_aux k hk (norm a) a b c (Nat.le_refl _) ha hcop heq

theorem reduce_coprime {a b : R} (ha : a ≠ 0) :
    ∃ g a' b' : R, g ≠ 0 ∧ a = g * a' ∧ b = g * b' ∧ IsCoprime a' b' := by
  rcases bezout a b with ⟨g, u, v, ⟨a', ha'⟩, ⟨b', hb'⟩, hlin⟩
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, zero_mul] at ha'; exact ha ha'
  refine ⟨g, a', b', hg0, ha', hb', ⟨u, v, ?_⟩⟩
  have h1 : g * (u * a' + v * b') = g * 1 := by
    rw [left_distrib, mul_one]
    have e1 : g * (u * a') = u * (g * a') := by rw [← mul_assoc, mul_comm g u, mul_assoc]
    have e2 : g * (v * b') = v * (g * b') := by rw [← mul_assoc, mul_comm g v, mul_assoc]
    rw [e1, e2, ← ha', ← hb', ← hlin]
  exact mul_left_cancel hg0 h1

end NormEuclidean

-- ============================================================================
-- 1. RATIONAL INTEGERS `Int`
-- ============================================================================

instance : NormEuclidean Int where
  norm a := a.natAbs
  ediv a b := roundDiv a b
  emod a b := a - roundDiv a b * b
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg a b := Int.sub_eq_add_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  norm_zero := rfl
  norm_one := rfl
  norm_mul := Int.natAbs_mul
  norm_eq_zero _ := Int.natAbs_eq_zero
  unit_inv u hu := by
    have h : u = 1 ∨ u = -1 := by omega
    cases h with
    | inl h1 => exact ⟨1, by rw [h1]; rfl⟩
    | inr h2 => exact ⟨-1, by rw [h2]; rfl⟩
  ediv_add_emod a b _ := by omega
  norm_emod_lt a b hb := by
    have h := roundDiv_rem_bound_nz a b hb
    omega

-- ============================================================================
-- 2. GAUSSIAN INTEGERS Z[i]
-- ============================================================================

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

@[ext] theorem ext {x y : GaussInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def I : GaussInt := ⟨0, 1⟩
def pi : GaussInt := ⟨1, 1⟩
def add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def sub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : GaussInt) : GaussInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GaussInt) : GaussInt := ⟨x.re, -x.im⟩
def normInt (x : GaussInt) : Int := x.re * x.re + x.im * x.im
def norm (x : GaussInt) : Nat := (normInt x).toNat

instance : Zero GaussInt := ⟨zero⟩
instance : One GaussInt := ⟨one⟩
instance : Add GaussInt := ⟨add⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Mul GaussInt := ⟨mul⟩

def ediv (x y : GaussInt) : GaussInt :=
  let d := normInt y
  let p := mul x (conj y)
  ⟨roundDiv p.re d, roundDiv p.im d⟩

def emod (x y : GaussInt) : GaussInt := sub x (mul (ediv x y) y)

theorem normInt_nonneg (x : GaussInt) : 0 ≤ normInt x := by
  unfold normInt
  have h1 := sq_nonneg x.re
  have h2 := sq_nonneg x.im
  omega

theorem norm_coe (x : GaussInt) : (norm x : Int) = normInt x :=
  Int.toNat_of_nonneg (normInt_nonneg x)

theorem normInt_mul (x y : GaussInt) : normInt (x * y) = normInt x * normInt y := by
  show (x.re * y.re - x.im * y.im) * (x.re * y.re - x.im * y.im) +
       (x.re * y.im + x.im * y.re) * (x.re * y.im + x.im * y.re) =
       (x.re * x.re + x.im * x.im) * (y.re * y.re + y.im * y.im)
  grind

theorem normInt_eq_zero (x : GaussInt) : normInt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := sq_nonneg x.re
    have h2 := sq_nonneg x.im
    unfold normInt at h
    exact ext (sq_eq_zero (by omega)) (sq_eq_zero (by omega))
  · rintro rfl; rfl

theorem unit_cases {u : GaussInt} (hu : norm u = 1) :
    u = 1 ∨ u = -1 ∨ u = I ∨ u = -I := by
  have hni : u.re * u.re + u.im * u.im = 1 := by
    have := norm_coe u; unfold normInt at this; omega
  have h1 := sq_nonneg u.re
  have h2 := sq_nonneg u.im
  by_cases hr0 : u.re = 0
  · rw [hr0] at hni
    rcases natAbs_sq_eq_one (by omega : u.im * u.im = 1) with h | h
    · right; right; left; exact ext hr0 h
    · right; right; right; exact ext hr0 h
  · have hre_ge : u.re * u.re ≥ 1 := by
      have hs := sq_eq_natAbs_sq u.re
      have : (u.re.natAbs : Int) ≥ 1 := by omega
      have := Int.mul_le_mul this this (by omega) (by omega)
      omega
    have hi0 : u.im = 0 := sq_eq_zero (by omega)
    rw [hi0] at hni
    rcases natAbs_sq_eq_one (by omega : u.re * u.re = 1) with h | h
    · left; exact ext h hi0
    · right; left; exact ext h hi0

instance : NormEuclidean GaussInt where
  norm := norm
  ediv := ediv
  emod := emod
  add_comm x y := ext (by show x.re + y.re = y.re + x.re; omega) (by show x.im + y.im = y.im + x.im; omega)
  add_assoc x y z := ext (by show x.re + y.re + z.re = x.re + (y.re + z.re); omega) (by show x.im + y.im + z.im = x.im + (y.im + z.im); omega)
  zero_add x := ext (by show 0 + x.re = x.re; omega) (by show 0 + x.im = x.im; omega)
  add_neg_cancel x := ext (by show x.re + -x.re = 0; omega) (by show x.im + -x.im = 0; omega)
  sub_eq_add_neg x y := ext (by show x.re - y.re = x.re + -y.re; omega) (by show x.im - y.im = x.im + -y.im; omega)
  mul_comm x y := ext (by show x.re * y.re - x.im * y.im = y.re * x.re - y.im * x.im; grind)
                      (by show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re; grind)
  mul_assoc x y z := ext
    (by show (x.re * y.re - x.im * y.im) * z.re - (x.re * y.im + x.im * y.re) * z.im =
             x.re * (y.re * z.re - y.im * z.im) - x.im * (y.re * z.im + y.im * z.re); grind)
    (by show (x.re * y.re - x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
             x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re - y.im * z.im); grind)
  one_mul x := ext (by show 1 * x.re - 0 * x.im = x.re; omega) (by show 1 * x.im + 0 * x.re = x.im; omega)
  left_distrib x y z := ext
    (by show x.re * (y.re + z.re) - x.im * (y.im + z.im) = (x.re * y.re - x.im * y.im) + (x.re * z.re - x.im * z.im); grind)
    (by show x.re * (y.im + z.im) + x.im * (y.re + z.re) = (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re); grind)
  norm_zero := rfl
  norm_one := rfl
  norm_mul x y := by
    have h1 := norm_coe (x * y); have h2 := norm_coe x; have h3 := norm_coe y
    have h4 := normInt_mul x y; grind
  norm_eq_zero x := by
    have h1 := norm_coe x; rw [← normInt_eq_zero]; omega
  unit_inv u hu := by
    rcases unit_cases hu with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
    · exact ⟨-I, rfl⟩
    · exact ⟨I, rfl⟩
  ediv_add_emod x y _ := ext
    (by show x.re = (ediv x y * y).re + (x.re - (ediv x y * y).re); omega)
    (by show x.im = (ediv x y * y).im + (x.im - (ediv x y * y).im); omega)
  norm_emod_lt x y hy := by
    have hd_pos : normInt y > 0 := by
      have hnn := normInt_nonneg y
      have hne : normInt y ≠ 0 := fun h0 => hy ((normInt_eq_zero y).mp h0)
      omega
    let q := ediv x y
    let r := emod x y
    let d := normInt y
    let p := mul x (conj y)
    have hrc : mul r (conj y) = ⟨p.re - q.re * d, p.im - q.im * d⟩ := by
      apply ext
      · show (x.re - (q.re * y.re - q.im * y.im)) * y.re - (x.im - (q.re * y.im + q.im * y.re)) * (-y.im) =
             (x.re * y.re - x.im * (-y.im)) - q.re * (y.re * y.re + y.im * y.im); grind
      · show (x.re - (q.re * y.re - q.im * y.im)) * (-y.im) + (x.im - (q.re * y.im + q.im * y.re)) * y.re =
             (x.re * (-y.im) + x.im * y.re) - q.im * (y.re * y.re + y.im * y.im); grind
    have hsq1 : 4 * ((p.re - q.re * d) * (p.re - q.re * d)) ≤ d * d :=
      sq_bound_of_round (p.re - q.re * d) d (by
        change 2 * ((p.re - roundDiv p.re d * d).natAbs : Int) ≤ (d.natAbs : Int)
        have := roundDiv_rem_bound p.re d hd_pos; omega)
    have hsq2 : 4 * ((p.im - q.im * d) * (p.im - q.im * d)) ≤ d * d :=
      sq_bound_of_round (p.im - q.im * d) d (by
        change 2 * ((p.im - roundDiv p.im d * d).natAbs : Int) ≤ (d.natAbs : Int)
        have := roundDiv_rem_bound p.im d hd_pos; omega)
    have hnr_mul : normInt r * d = (p.re - q.re * d) * (p.re - q.re * d) +
                                   (p.im - q.im * d) * (p.im - q.im * d) := by
      have hc : normInt (conj y) = d := by
        show y.re * y.re + (-y.im) * (-y.im) = y.re * y.re + y.im * y.im; grind
      have h1 := normInt_mul r (conj y)
      change normInt (mul r (conj y)) = normInt r * normInt (conj y) at h1
      rw [hrc, hc] at h1
      exact h1.symm
    have hlt : normInt r < d := Classical.byContradiction fun hge => by
      have : normInt r * d ≥ d * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have : d * d ≥ 1 := Int.mul_le_mul hd_pos hd_pos (by omega) (by omega)
      omega
    have hc1 := norm_coe r; have hc2 := norm_coe y
    change norm r < norm y; omega

theorem pi_irreducible : NormEuclidean.Irreducible pi := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 2 = norm d * norm c := by
    have := NormEuclidean.norm_mul d c
    rw [← hc] at this
    exact this
  have h1 : norm d ≤ 2 := by
    by_cases hc0 : norm c = 0
    · rw [hc0, Nat.mul_zero] at hm; omega
    · have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ (by omega)
      omega
  have hnd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hm; omega
  change norm d = 1 ∨ norm d = 2
  omega

/-- Gaussian Beal (3,3,4) sharpness counterexample: (-2-i)^3 + (-2+i)^3 = (1+i)^4. -/
theorem sharpness_counterexample_334 :
    (⟨-2, -1⟩ : GaussInt) ^ 3 + (⟨-2, 1⟩ : GaussInt) ^ 3 = pi ^ 4 := rfl

end GaussInt

-- ============================================================================
-- 3. RING Z[sqrt(-2)]
-- ============================================================================

structure SqrtNeg2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace SqrtNeg2

@[ext] theorem ext {x y : SqrtNeg2} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

def zero : SqrtNeg2 := ⟨0, 0⟩
def one : SqrtNeg2 := ⟨1, 0⟩
def W : SqrtNeg2 := ⟨0, 1⟩
def add (x y : SqrtNeg2) : SqrtNeg2 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : SqrtNeg2) : SqrtNeg2 := ⟨-x.re, -x.im⟩
def sub (x y : SqrtNeg2) : SqrtNeg2 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : SqrtNeg2) : SqrtNeg2 := ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : SqrtNeg2) : SqrtNeg2 := ⟨x.re, -x.im⟩
def normInt (x : SqrtNeg2) : Int := x.re * x.re + 2 * (x.im * x.im)
def norm (x : SqrtNeg2) : Nat := (normInt x).toNat

instance : Zero SqrtNeg2 := ⟨zero⟩
instance : One SqrtNeg2 := ⟨one⟩
instance : Add SqrtNeg2 := ⟨add⟩
instance : Neg SqrtNeg2 := ⟨neg⟩
instance : Sub SqrtNeg2 := ⟨sub⟩
instance : Mul SqrtNeg2 := ⟨mul⟩

def ediv (x y : SqrtNeg2) : SqrtNeg2 :=
  let d := normInt y
  let p := mul x (conj y)
  ⟨roundDiv p.re d, roundDiv p.im d⟩

def emod (x y : SqrtNeg2) : SqrtNeg2 := sub x (mul (ediv x y) y)

theorem normInt_nonneg (x : SqrtNeg2) : 0 ≤ normInt x := by
  unfold normInt; have h1 := sq_nonneg x.re; have h2 := sq_nonneg x.im; omega

theorem norm_coe (x : SqrtNeg2) : (norm x : Int) = normInt x :=
  Int.toNat_of_nonneg (normInt_nonneg x)

theorem normInt_mul (x y : SqrtNeg2) : normInt (x * y) = normInt x * normInt y := by
  show (x.re * y.re - 2 * x.im * y.im) * (x.re * y.re - 2 * x.im * y.im) +
       2 * ((x.re * y.im + x.im * y.re) * (x.re * y.im + x.im * y.re)) =
       (x.re * x.re + 2 * (x.im * x.im)) * (y.re * y.re + 2 * (y.im * y.im))
  grind

theorem normInt_eq_zero (x : SqrtNeg2) : normInt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := sq_nonneg x.re; have h2 := sq_nonneg x.im
    unfold normInt at h
    exact ext (sq_eq_zero (by omega)) (sq_eq_zero (by omega))
  · rintro rfl; rfl

theorem unit_cases {u : SqrtNeg2} (hu : norm u = 1) : u = 1 ∨ u = -1 := by
  have hni : u.re * u.re + 2 * (u.im * u.im) = 1 := by
    have := norm_coe u; unfold normInt at this; omega
  have h1 := sq_nonneg u.re; have h2 := sq_nonneg u.im
  have hi0 : u.im = 0 := sq_eq_zero (by omega)
  rw [hi0] at hni
  rcases natAbs_sq_eq_one (by omega : u.re * u.re = 1) with h | h
  · left; exact ext h hi0
  · right; exact ext h hi0

instance : NormEuclidean SqrtNeg2 where
  norm := norm
  ediv := ediv
  emod := emod
  add_comm x y := ext (by show x.re + y.re = y.re + x.re; omega) (by show x.im + y.im = y.im + x.im; omega)
  add_assoc x y z := ext (by show x.re + y.re + z.re = x.re + (y.re + z.re); omega) (by show x.im + y.im + z.im = x.im + (y.im + z.im); omega)
  zero_add x := ext (by show 0 + x.re = x.re; omega) (by show 0 + x.im = x.im; omega)
  add_neg_cancel x := ext (by show x.re + -x.re = 0; omega) (by show x.im + -x.im = 0; omega)
  sub_eq_add_neg x y := ext (by show x.re - y.re = x.re + -y.re; omega) (by show x.im - y.im = x.im + -y.im; omega)
  mul_comm x y := ext (by show x.re * y.re - 2 * x.im * y.im = y.re * x.re - 2 * y.im * x.im; grind)
                      (by show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re; grind)
  mul_assoc x y z := ext
    (by show (x.re * y.re - 2 * x.im * y.im) * z.re - 2 * (x.re * y.im + x.im * y.re) * z.im =
             x.re * (y.re * z.re - 2 * y.im * z.im) - 2 * x.im * (y.re * z.im + y.im * z.re); grind)
    (by show (x.re * y.re - 2 * x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
             x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re - 2 * y.im * z.im); grind)
  one_mul x := ext (by show 1 * x.re - 2 * 0 * x.im = x.re; omega) (by show 1 * x.im + 0 * x.re = x.im; omega)
  left_distrib x y z := ext
    (by show x.re * (y.re + z.re) - 2 * x.im * (y.im + z.im) = (x.re * y.re - 2 * x.im * y.im) + (x.re * z.re - 2 * x.im * z.im); grind)
    (by show x.re * (y.im + z.im) + x.im * (y.re + z.re) = (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re); grind)
  norm_zero := rfl
  norm_one := rfl
  norm_mul x y := by
    have h1 := norm_coe (x * y); have h2 := norm_coe x; have h3 := norm_coe y
    have h4 := normInt_mul x y; grind
  norm_eq_zero x := by
    have h1 := norm_coe x; rw [← normInt_eq_zero]; omega
  unit_inv u hu := by
    rcases unit_cases hu with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  ediv_add_emod x y _ := ext
    (by show x.re = (ediv x y * y).re + (x.re - (ediv x y * y).re); omega)
    (by show x.im = (ediv x y * y).im + (x.im - (ediv x y * y).im); omega)
  norm_emod_lt x y hy := by
    have hd_pos : normInt y > 0 := by
      have hnn := normInt_nonneg y
      have hne : normInt y ≠ 0 := fun h0 => hy ((normInt_eq_zero y).mp h0)
      omega
    let q := ediv x y
    let r := emod x y
    let d := normInt y
    let p := mul x (conj y)
    have hrc : mul r (conj y) = ⟨p.re - q.re * d, p.im - q.im * d⟩ := by
      apply ext
      · show (x.re - (q.re * y.re - 2 * q.im * y.im)) * y.re - 2 * (x.im - (q.re * y.im + q.im * y.re)) * (-y.im) =
             (x.re * y.re - 2 * x.im * (-y.im)) - q.re * (y.re * y.re + 2 * (y.im * y.im)); grind
      · show (x.re - (q.re * y.re - 2 * q.im * y.im)) * (-y.im) + (x.im - (q.re * y.im + q.im * y.re)) * y.re =
             (x.re * (-y.im) + x.im * y.re) - q.im * (y.re * y.re + 2 * (y.im * y.im)); grind
    have hsq1 : 4 * ((p.re - q.re * d) * (p.re - q.re * d)) ≤ d * d :=
      sq_bound_of_round (p.re - q.re * d) d (by
        change 2 * ((p.re - roundDiv p.re d * d).natAbs : Int) ≤ (d.natAbs : Int)
        have := roundDiv_rem_bound p.re d hd_pos; omega)
    have hsq2 : 4 * ((p.im - q.im * d) * (p.im - q.im * d)) ≤ d * d :=
      sq_bound_of_round (p.im - q.im * d) d (by
        change 2 * ((p.im - roundDiv p.im d * d).natAbs : Int) ≤ (d.natAbs : Int)
        have := roundDiv_rem_bound p.im d hd_pos; omega)
    have hnr_mul : normInt r * d = (p.re - q.re * d) * (p.re - q.re * d) +
                                   2 * ((p.im - q.im * d) * (p.im - q.im * d)) := by
      have hc : normInt (conj y) = d := by
        show y.re * y.re + 2 * ((-y.im) * (-y.im)) = y.re * y.re + 2 * (y.im * y.im); grind
      have h1 := normInt_mul r (conj y)
      change normInt (mul r (conj y)) = normInt r * normInt (conj y) at h1
      rw [hrc, hc] at h1
      exact h1.symm
    have hlt : normInt r < d := Classical.byContradiction fun hge => by
      have : normInt r * d ≥ d * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have : d * d ≥ 1 := Int.mul_le_mul hd_pos hd_pos (by omega) (by omega)
      omega
    have hc1 := norm_coe r; have hc2 := norm_coe y
    change norm r < norm y; omega

theorem sharpness_cube_solution :
    (⟨1, 1⟩ : SqrtNeg2) ^ 3 + (⟨-1, 1⟩ : SqrtNeg2) ^ 3 = (⟨0, -1⟩ : SqrtNeg2) ^ 3 := rfl

theorem sharpness_beal_447 :
    (⟨1, 1⟩ : SqrtNeg2) ^ 4 + (⟨0, -1⟩ : SqrtNeg2) ^ 7 = (⟨1, -1⟩ : SqrtNeg2) ^ 4 := rfl

end SqrtNeg2

-- ============================================================================
-- 4. RING Z[sqrt(3)]
-- ============================================================================

structure Sqrt3 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace Sqrt3

@[ext] theorem ext {x y : Sqrt3} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

def zero : Sqrt3 := ⟨0, 0⟩
def one : Sqrt3 := ⟨1, 0⟩
def eps : Sqrt3 := ⟨2, 1⟩
def add (x y : Sqrt3) : Sqrt3 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : Sqrt3) : Sqrt3 := ⟨-x.re, -x.im⟩
def sub (x y : Sqrt3) : Sqrt3 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : Sqrt3) : Sqrt3 := ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : Sqrt3) : Sqrt3 := ⟨x.re, -x.im⟩
def normInt (x : Sqrt3) : Int := x.re * x.re - 3 * (x.im * x.im)
def norm (x : Sqrt3) : Nat := (normInt x).natAbs

instance : Zero Sqrt3 := ⟨zero⟩
instance : One Sqrt3 := ⟨one⟩
instance : Add Sqrt3 := ⟨add⟩
instance : Neg Sqrt3 := ⟨neg⟩
instance : Sub Sqrt3 := ⟨sub⟩
instance : Mul Sqrt3 := ⟨mul⟩

def ediv (x y : Sqrt3) : Sqrt3 :=
  let d := normInt y
  let p := mul x (conj y)
  ⟨roundDiv p.re d, roundDiv p.im d⟩

def emod (x y : Sqrt3) : Sqrt3 := sub x (mul (ediv x y) y)

theorem normInt_mul (x y : Sqrt3) : normInt (x * y) = normInt x * normInt y := by
  show (x.re * y.re + 3 * x.im * y.im) * (x.re * y.re + 3 * x.im * y.im) -
       3 * ((x.re * y.im + x.im * y.re) * (x.re * y.im + x.im * y.re)) =
       (x.re * x.re - 3 * (x.im * x.im)) * (y.re * y.re - 3 * (y.im * y.im))
  grind

theorem sq_eq_three_sq_aux : ∀ (n : Nat) (a b : Int), a.natAbs ≤ n → a * a = 3 * (b * b) → a = 0 ∧ b = 0
  | 0, a, b, hn, h => by
    have ha : a = 0 := by omega
    rw [ha] at h
    exact ⟨ha, sq_eq_zero (by omega)⟩
  | n + 1, a, b, hn, h => by
    by_cases ha0 : a = 0
    · rw [ha0] at h; exact ⟨ha0, sq_eq_zero (by omega)⟩
    · have ha3 : a % 3 = 0 := by
        have hm := congrArg (· % 3) h
        have h1 : (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := Int.mul_emod a a 3
        have h2 : (3 * (b * b)) % 3 = 0 := Int.mul_emod_right 3 (b * b)
        have h3 : ((a % 3) * (a % 3)) % 3 = 0 := by rw [← h1, hm, h2]
        have h4 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases h4 with h0 | h1' | h2'
        · exact h0
        · rw [h1'] at h3; omega
        · rw [h2'] at h3; omega
      let a' := a / 3
      have ha_eq : a = 3 * a' := by omega
      have hb_sq : b * b = 3 * (a' * a') := by rw [ha_eq] at h; grind
      have hb3 : b % 3 = 0 := by
        have hm := congrArg (· % 3) hb_sq
        have h1 : (b * b) % 3 = ((b % 3) * (b % 3)) % 3 := Int.mul_emod b b 3
        have h2 : (3 * (a' * a')) % 3 = 0 := Int.mul_emod_right 3 (a' * a')
        have h3 : ((b % 3) * (b % 3)) % 3 = 0 := by rw [← h1, hm, h2]
        have h4 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases h4 with h0 | h1' | h2'
        · exact h0
        · rw [h1'] at h3; omega
        · rw [h2'] at h3; omega
      let b' := b / 3
      have hb_eq : b = 3 * b' := by omega
      have h' : a' * a' = 3 * (b' * b') := by rw [hb_eq] at hb_sq; grind
      have hlt : a'.natAbs ≤ n := by omega
      rcases sq_eq_three_sq_aux n a' b' hlt h' with ⟨ha', hb'⟩
      exact ⟨by omega, by omega⟩

theorem normInt_eq_zero (x : Sqrt3) : normInt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold normInt at h
    rcases sq_eq_three_sq_aux x.re.natAbs x.re x.im (Nat.le_refl _) (by omega) with ⟨hr, hi⟩
    exact ext hr hi
  · rintro rfl; rfl

instance : NormEuclidean Sqrt3 where
  norm := norm
  ediv := ediv
  emod := emod
  add_comm x y := ext (by show x.re + y.re = y.re + x.re; omega) (by show x.im + y.im = y.im + x.im; omega)
  add_assoc x y z := ext (by show x.re + y.re + z.re = x.re + (y.re + z.re); omega) (by show x.im + y.im + z.im = x.im + (y.im + z.im); omega)
  zero_add x := ext (by show 0 + x.re = x.re; omega) (by show 0 + x.im = x.im; omega)
  add_neg_cancel x := ext (by show x.re + -x.re = 0; omega) (by show x.im + -x.im = 0; omega)
  sub_eq_add_neg x y := ext (by show x.re - y.re = x.re + -y.re; omega) (by show x.im - y.im = x.im + -y.im; omega)
  mul_comm x y := ext (by show x.re * y.re + 3 * x.im * y.im = y.re * x.re + 3 * y.im * x.im; grind)
                      (by show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re; grind)
  mul_assoc x y z := ext
    (by show (x.re * y.re + 3 * x.im * y.im) * z.re + 3 * (x.re * y.im + x.im * y.re) * z.im =
             x.re * (y.re * z.re + 3 * y.im * z.im) + 3 * x.im * (y.re * z.im + y.im * z.re); grind)
    (by show (x.re * y.re + 3 * x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
             x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re + 3 * y.im * z.im); grind)
  one_mul x := ext (by show 1 * x.re + 3 * 0 * x.im = x.re; omega) (by show 1 * x.im + 0 * x.re = x.im; omega)
  left_distrib x y z := ext
    (by show x.re * (y.re + z.re) + 3 * x.im * (y.im + z.im) = (x.re * y.re + 3 * x.im * y.im) + (x.re * z.re + 3 * x.im * z.im); grind)
    (by show x.re * (y.im + z.im) + x.im * (y.re + z.re) = (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re); grind)
  norm_zero := rfl
  norm_one := rfl
  norm_mul x y := by unfold norm; rw [normInt_mul, Int.natAbs_mul]
  norm_eq_zero x := by unfold norm; rw [Int.natAbs_eq_zero, normInt_eq_zero]
  unit_inv u hu := by
    have hni : normInt u = 1 ∨ normInt u = -1 := by unfold norm at hu; omega
    cases hni with
    | inl h1 =>
      refine ⟨conj u, ext ?_ ?_⟩
      · show u.re * u.re + 3 * u.im * (-u.im) = 1; unfold normInt at h1; grind
      · show u.re * (-u.im) + u.im * u.re = 0; grind
    | inr h2 =>
      refine ⟨neg (conj u), ext ?_ ?_⟩
      · show u.re * (-u.re) + 3 * u.im * (-(-u.im)) = 1; unfold normInt at h2; grind
      · show u.re * (-(-u.im)) + u.im * (-u.re) = 0; grind
  ediv_add_emod x y _ := ext
    (by show x.re = (ediv x y * y).re + (x.re - (ediv x y * y).re); omega)
    (by show x.im = (ediv x y * y).im + (x.im - (ediv x y * y).im); omega)
  norm_emod_lt x y hy := by
    have hd_nz : normInt y ≠ 0 := fun h0 => hy ((normInt_eq_zero y).mp h0)
    let q := ediv x y
    let r := emod x y
    let d := normInt y
    let p := mul x (conj y)
    have hrc : mul r (conj y) = ⟨p.re - q.re * d, p.im - q.im * d⟩ := by
      apply ext
      · show (x.re - (q.re * y.re + 3 * q.im * y.im)) * y.re + 3 * (x.im - (q.re * y.im + q.im * y.re)) * (-y.im) =
             (x.re * y.re + 3 * x.im * (-y.im)) - q.re * (y.re * y.re - 3 * (y.im * y.im)); grind
      · show (x.re - (q.re * y.re + 3 * q.im * y.im)) * (-y.im) + (x.im - (q.re * y.im + q.im * y.re)) * y.re =
             (x.re * (-y.im) + x.im * y.re) - q.im * (y.re * y.re - 3 * (y.im * y.im)); grind
    have hsq1 : 4 * ((p.re - q.re * d) * (p.re - q.re * d)) ≤ d * d :=
      sq_bound_of_round (p.re - q.re * d) d (roundDiv_rem_bound_nz p.re d hd_nz)
    have hsq2 : 4 * ((p.im - q.im * d) * (p.im - q.im * d)) ≤ d * d :=
      sq_bound_of_round (p.im - q.im * d) d (roundDiv_rem_bound_nz p.im d hd_nz)
    have hnr_mul : normInt r * d = (p.re - q.re * d) * (p.re - q.re * d) -
                                   3 * ((p.im - q.im * d) * (p.im - q.im * d)) := by
      have hc : normInt (conj y) = d := by
        show y.re * y.re - 3 * ((-y.im) * (-y.im)) = y.re * y.re - 3 * (y.im * y.im); grind
      have h1 := normInt_mul r (conj y)
      change normInt (mul r (conj y)) = normInt r * normInt (conj y) at h1
      rw [hrc, hc] at h1
      exact h1.symm
    have hnn1 := sq_nonneg (p.re - q.re * d)
    have hnn2 := sq_nonneg (p.im - q.im * d)
    have hbound : 4 * ((normInt r * d).natAbs : Int) ≤ 3 * (d * d) := by omega
    have hdd : d * d = (d.natAbs : Int) * (d.natAbs : Int) := sq_eq_natAbs_sq d
    have habs_mul : ((normInt r * d).natAbs : Int) = ((normInt r).natAbs : Int) * (d.natAbs : Int) := by
      rw [Int.natAbs_mul]; omega
    rw [habs_mul, hdd] at hbound
    have hd_abs_pos : (d.natAbs : Int) > 0 := by omega
    have hlt_abs : ((normInt r).natAbs : Int) < (d.natAbs : Int) := Classical.byContradiction fun hge => by
      have : ((normInt r).natAbs : Int) * (d.natAbs : Int) ≥ (d.natAbs : Int) * (d.natAbs : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have : (d.natAbs : Int) * (d.natAbs : Int) ≥ 1 :=
        Int.mul_le_mul hd_abs_pos hd_abs_pos (by omega) (by omega)
      omega
    change norm r < norm y; unfold norm; omega

end Sqrt3

-- ============================================================================
-- 5. RING O_{Q(sqrt(-7))} = Z[(1 + sqrt(-7))/2]
-- ============================================================================

structure Heegner7 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Heegner7

@[ext] theorem ext {x y : Heegner7} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def zero : Heegner7 := ⟨0, 0⟩
def one : Heegner7 := ⟨1, 0⟩
def W : Heegner7 := ⟨0, 1⟩
def Wbar : Heegner7 := ⟨1, -1⟩
def add (x y : Heegner7) : Heegner7 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Heegner7) : Heegner7 := ⟨-x.a, -x.b⟩
def sub (x y : Heegner7) : Heegner7 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Heegner7) : Heegner7 := ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : Heegner7) : Heegner7 := ⟨x.a + x.b, -x.b⟩
def normInt (x : Heegner7) : Int := x.a * x.a + x.a * x.b + 2 * (x.b * x.b)
def norm (x : Heegner7) : Nat := (normInt x).toNat

instance : Zero Heegner7 := ⟨zero⟩
instance : One Heegner7 := ⟨one⟩
instance : Add Heegner7 := ⟨add⟩
instance : Neg Heegner7 := ⟨neg⟩
instance : Sub Heegner7 := ⟨sub⟩
instance : Mul Heegner7 := ⟨mul⟩

def ediv (x y : Heegner7) : Heegner7 :=
  let d := normInt y
  let p := mul x (conj y)
  let qb := roundDiv p.b d
  let rb := p.b - qb * d
  let qa := roundDiv (2 * p.a + rb) (2 * d)
  ⟨qa, qb⟩

def emod (x y : Heegner7) : Heegner7 := sub x (mul (ediv x y) y)

theorem normInt_nonneg (x : Heegner7) : 0 ≤ normInt x := by
  have h4 : 4 * normInt x = (2 * x.a + x.b) * (2 * x.a + x.b) + 7 * (x.b * x.b) := by
    unfold normInt; grind
  have h1 := sq_nonneg (2 * x.a + x.b); have h2 := sq_nonneg x.b; omega

theorem norm_coe (x : Heegner7) : (norm x : Int) = normInt x :=
  Int.toNat_of_nonneg (normInt_nonneg x)

theorem normInt_mul (x y : Heegner7) : normInt (x * y) = normInt x * normInt y := by
  show (x.a * y.a - 2 * x.b * y.b) * (x.a * y.a - 2 * x.b * y.b) +
       (x.a * y.a - 2 * x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) +
       2 * ((x.a * y.b + x.b * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b)) =
       (x.a * x.a + x.a * x.b + 2 * (x.b * x.b)) * (y.a * y.a + y.a * y.b + 2 * (y.b * y.b))
  grind

theorem normInt_eq_zero (x : Heegner7) : normInt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 : 4 * normInt x = (2 * x.a + x.b) * (2 * x.a + x.b) + 7 * (x.b * x.b) := by
      unfold normInt; grind
    have h1 := sq_nonneg (2 * x.a + x.b); have h2 := sq_nonneg x.b
    have hb0 : x.b = 0 := sq_eq_zero (by omega)
    have ha0 : 2 * x.a + x.b = 0 := sq_eq_zero (by omega)
    exact ext (by show x.a = 0; omega) hb0
  · rintro rfl; rfl

theorem unit_cases {u : Heegner7} (hu : norm u = 1) : u = 1 ∨ u = -1 := by
  have h4 : (2 * u.a + u.b) * (2 * u.a + u.b) + 7 * (u.b * u.b) = 4 := by
    have := norm_coe u; unfold normInt at this; grind
  have h1 := sq_nonneg (2 * u.a + u.b); have h2 := sq_nonneg u.b
  have hb0 : u.b = 0 := sq_eq_zero (by omega)
  rw [hb0] at h4
  rcases natAbs_sq_eq_one (by grind : u.a * u.a = 1) with h | h
  · left; exact ext h hb0
  · right; exact ext h hb0

instance : NormEuclidean Heegner7 where
  norm := norm
  ediv := ediv
  emod := emod
  add_comm x y := ext (by show x.a + y.a = y.a + x.a; omega) (by show x.b + y.b = y.b + x.b; omega)
  add_assoc x y z := ext (by show x.a + y.a + z.a = x.a + (y.a + z.a); omega) (by show x.b + y.b + z.b = x.b + (y.b + z.b); omega)
  zero_add x := ext (by show 0 + x.a = x.a; omega) (by show 0 + x.b = x.b; omega)
  add_neg_cancel x := ext (by show x.a + -x.a = 0; omega) (by show x.b + -x.b = 0; omega)
  sub_eq_add_neg x y := ext (by show x.a - y.a = x.a + -y.a; omega) (by show x.b - y.b = x.b + -y.b; omega)
  mul_comm x y := ext (by show x.a * y.a - 2 * x.b * y.b = y.a * x.a - 2 * y.b * x.b; grind)
                      (by show x.a * y.b + x.b * y.a + x.b * y.b = y.a * x.b + y.b * x.a + y.b * x.b; grind)
  mul_assoc x y z := ext
    (by show (x.a * y.a - 2 * x.b * y.b) * z.a - 2 * (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
             x.a * (y.a * z.a - 2 * y.b * z.b) - 2 * x.b * (y.a * z.b + y.b * z.a + y.b * z.b); grind)
    (by show (x.a * y.a - 2 * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a + x.b * y.b) * z.a + (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
             x.a * (y.a * z.b + y.b * z.a + y.b * z.b) + x.b * (y.a * z.a - 2 * y.b * z.b) + x.b * (y.a * z.b + y.b * z.a + y.b * z.b); grind)
  one_mul x := ext (by show 1 * x.a - 2 * 0 * x.b = x.a; omega) (by show 1 * x.b + 0 * x.a + 0 * x.b = x.b; omega)
  left_distrib x y z := ext
    (by show x.a * (y.a + z.a) - 2 * x.b * (y.b + z.b) = (x.a * y.a - 2 * x.b * y.b) + (x.a * z.a - 2 * x.b * z.b); grind)
    (by show x.a * (y.b + z.b) + x.b * (y.a + z.a) + x.b * (y.b + z.b) = (x.a * y.b + x.b * y.a + x.b * y.b) + (x.a * z.b + x.b * z.a + x.b * z.b); grind)
  norm_zero := rfl
  norm_one := rfl
  norm_mul x y := by
    have h1 := norm_coe (x * y); have h2 := norm_coe x; have h3 := norm_coe y
    have h4 := normInt_mul x y; grind
  norm_eq_zero x := by
    have h1 := norm_coe x; rw [← normInt_eq_zero]; omega
  unit_inv u hu := by
    rcases unit_cases hu with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  ediv_add_emod x y _ := ext
    (by show x.a = (ediv x y * y).a + (x.a - (ediv x y * y).a); omega)
    (by show x.b = (ediv x y * y).b + (x.b - (ediv x y * y).b); omega)
  norm_emod_lt x y hy := by
    have hd_pos : normInt y > 0 := by
      have hnn := normInt_nonneg y
      have hne : normInt y ≠ 0 := fun h0 => hy ((normInt_eq_zero y).mp h0)
      omega
    let q := ediv x y
    let r := emod x y
    let d := normInt y
    let p := mul x (conj y)
    let rb := p.b - q.b * d
    let ra := p.a - q.a * d
    have hrc : mul r (conj y) = ⟨ra, rb⟩ := by
      apply ext
      · show (x.a - (q.a * y.a - 2 * q.b * y.b)) * (y.a + y.b) - 2 * (x.b - (q.a * y.b + q.b * y.a + q.b * y.b)) * (-y.b) =
             (x.a * (y.a + y.b) - 2 * x.b * (-y.b)) - q.a * (y.a * y.a + y.a * y.b + 2 * (y.b * y.b)); grind
      · show (x.a - (q.a * y.a - 2 * q.b * y.b)) * (-y.b) + (x.b - (q.a * y.b + q.b * y.a + q.b * y.b)) * (y.a + y.b) + (x.b - (q.a * y.b + q.b * y.a + q.b * y.b)) * (-y.b) =
             (x.a * (-y.b) + x.b * (y.a + y.b) + x.b * (-y.b)) - q.b * (y.a * y.a + y.a * y.b + 2 * (y.b * y.b)); grind
    have hsq_b : 4 * (rb * rb) ≤ d * d :=
      sq_bound_of_round rb d (by
        change 2 * ((p.b - roundDiv p.b d * d).natAbs : Int) ≤ (d.natAbs : Int)
        have := roundDiv_rem_bound p.b d hd_pos; omega)
    have hsq_a : (2 * ra + rb) * (2 * ra + rb) ≤ d * d := by
      have h := roundDiv_rem_bound (2 * p.a + rb) (2 * d) (by omega)
      have heq : (2 * p.a + rb) - roundDiv (2 * p.a + rb) (2 * d) * (2 * d) = 2 * ra + rb := by
        change (2 * p.a + rb) - q.a * (2 * d) = 2 * (p.a - q.a * d) + rb; grind
      rw [heq] at h
      have h4 := sq_bound_of_round (2 * ra + rb) (2 * d) (by omega)
      grind
    have hnr_mul : 4 * (normInt r * d) = (2 * ra + rb) * (2 * ra + rb) + 7 * (rb * rb) := by
      have hc : normInt (conj y) = d := by
        show (y.a + y.b) * (y.a + y.b) + (y.a + y.b) * (-y.b) + 2 * ((-y.b) * (-y.b)) =
             y.a * y.a + y.a * y.b + 2 * (y.b * y.b); grind
      have h1 := normInt_mul r (conj y)
      change normInt (mul r (conj y)) = normInt r * normInt (conj y) at h1
      rw [hrc, hc] at h1
      have h2 : 4 * normInt ⟨ra, rb⟩ = (2 * ra + rb) * (2 * ra + rb) + 7 * (rb * rb) := by
        show 4 * (ra * ra + ra * rb + 2 * (rb * rb)) = _; grind
      grind
    have hlt : normInt r < d := Classical.byContradiction fun hge => by
      have : normInt r * d ≥ d * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have : d * d ≥ 1 := Int.mul_le_mul hd_pos hd_pos (by omega) (by omega)
      omega
    have hc1 := norm_coe r; have hc2 := norm_coe y
    change norm r < norm y; omega

theorem sharpness_fourth_solution :
    W ^ 4 + Wbar ^ 4 = (1 : Heegner7) ^ 4 := rfl

end Heegner7

-- ============================================================================
-- 6. EISENSTEIN INTEGERS Z[zeta_3]
-- ============================================================================

structure EisenInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace EisenInt

@[ext] theorem ext {x y : EisenInt} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def zero : EisenInt := ⟨0, 0⟩
def one : EisenInt := ⟨1, 0⟩
def zeta : EisenInt := ⟨0, 1⟩
def lam : EisenInt := ⟨1, -1⟩
def add (x y : EisenInt) : EisenInt := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : EisenInt) : EisenInt := ⟨-x.a, -x.b⟩
def sub (x y : EisenInt) : EisenInt := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : EisenInt) : EisenInt := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : EisenInt) : EisenInt := ⟨x.a - x.b, -x.b⟩
def normInt (x : EisenInt) : Int := x.a * x.a - x.a * x.b + x.b * x.b
def norm (x : EisenInt) : Nat := (normInt x).toNat

instance : Zero EisenInt := ⟨zero⟩
instance : One EisenInt := ⟨one⟩
instance : Add EisenInt := ⟨add⟩
instance : Neg EisenInt := ⟨neg⟩
instance : Sub EisenInt := ⟨sub⟩
instance : Mul EisenInt := ⟨mul⟩

def ediv (x y : EisenInt) : EisenInt :=
  let d := normInt y
  let p := mul x (conj y)
  let qb := roundDiv p.b d
  let rb := p.b - qb * d
  let qa := roundDiv (2 * p.a - rb) (2 * d)
  ⟨qa, qb⟩

def emod (x y : EisenInt) : EisenInt := sub x (mul (ediv x y) y)

theorem normInt_nonneg (x : EisenInt) : 0 ≤ normInt x := by
  have h4 : 4 * normInt x = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) := by
    unfold normInt; grind
  have h1 := sq_nonneg (2 * x.a - x.b); have h2 := sq_nonneg x.b; omega

theorem norm_coe (x : EisenInt) : (norm x : Int) = normInt x :=
  Int.toNat_of_nonneg (normInt_nonneg x)

theorem normInt_mul (x y : EisenInt) : normInt (x * y) = normInt x * normInt y := by
  show (x.a * y.a - x.b * y.b) * (x.a * y.a - x.b * y.b) -
       (x.a * y.a - x.b * y.b) * (x.a * y.b + x.b * y.a - x.b * y.b) +
       (x.a * y.b + x.b * y.a - x.b * y.b) * (x.a * y.b + x.b * y.a - x.b * y.b) =
       (x.a * x.a - x.a * x.b + x.b * x.b) * (y.a * y.a - y.a * y.b + y.b * y.b)
  grind

theorem normInt_eq_zero (x : EisenInt) : normInt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 : 4 * normInt x = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) := by
      unfold normInt; grind
    have h1 := sq_nonneg (2 * x.a - x.b); have h2 := sq_nonneg x.b
    have hb0 : x.b = 0 := sq_eq_zero (by omega)
    have ha0 : 2 * x.a - x.b = 0 := sq_eq_zero (by omega)
    exact ext (by show x.a = 0; omega) hb0
  · rintro rfl; rfl

theorem unit_cases {u : EisenInt} (hu : norm u = 1) :
    u = 1 ∨ u = -1 ∨ u = zeta ∨ u = -zeta ∨ u = ⟨-1, -1⟩ ∨ u = ⟨1, 1⟩ := by
  have h4 : (2 * u.a - u.b) * (2 * u.a - u.b) + 3 * (u.b * u.b) = 4 := by
    have := norm_coe u; unfold normInt at this; grind
  have h1 := sq_nonneg (2 * u.a - u.b); have h2 := sq_nonneg u.b
  have hbc : u.b = 0 ∨ u.b = 1 ∨ u.b = -1 := by
    have hsq := sq_eq_natAbs_sq u.b
    have hle : u.b.natAbs * u.b.natAbs ≤ 1 := by omega
    have : u.b.natAbs ≤ 1 := Classical.byContradiction fun hgt => by
      have : u.b.natAbs * u.b.natAbs ≥ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega
  rcases hbc with hb | hb | hb
  · rw [hb] at h4
    rcases natAbs_sq_eq_one (by grind : u.a * u.a = 1) with ha | ha
    · left; exact ext ha hb
    · right; left; exact ext ha hb
  · rw [hb] at h4
    rcases natAbs_sq_eq_one (by grind : (2 * u.a - 1) * (2 * u.a - 1) = 1) with ha | ha
    · right; right; right; right; right; exact ext (by show u.a = 1; omega) hb
    · right; right; left; exact ext (by show u.a = 0; omega) hb
  · rw [hb] at h4
    rcases natAbs_sq_eq_one (by grind : (2 * u.a + 1) * (2 * u.a + 1) = 1) with ha | ha
    · right; right; right; left; exact ext (by show u.a = 0; omega) hb
    · right; right; right; right; left; exact ext (by show u.a = -1; omega) hb

instance : NormEuclidean EisenInt where
  norm := norm
  ediv := ediv
  emod := emod
  add_comm x y := ext (by show x.a + y.a = y.a + x.a; omega) (by show x.b + y.b = y.b + x.b; omega)
  add_assoc x y z := ext (by show x.a + y.a + z.a = x.a + (y.a + z.a); omega) (by show x.b + y.b + z.b = x.b + (y.b + z.b); omega)
  zero_add x := ext (by show 0 + x.a = x.a; omega) (by show 0 + x.b = x.b; omega)
  add_neg_cancel x := ext (by show x.a + -x.a = 0; omega) (by show x.b + -x.b = 0; omega)
  sub_eq_add_neg x y := ext (by show x.a - y.a = x.a + -y.a; omega) (by show x.b - y.b = x.b + -y.b; omega)
  mul_comm x y := ext (by show x.a * y.a - x.b * y.b = y.a * x.a - y.b * x.b; grind)
                      (by show x.a * y.b + x.b * y.a - x.b * y.b = y.a * x.b + y.b * x.a - y.b * x.b; grind)
  mul_assoc x y z := ext
    (by show (x.a * y.a - x.b * y.b) * z.a - (x.a * y.b + x.b * y.a - x.b * y.b) * z.b =
             x.a * (y.a * z.a - y.b * z.b) - x.b * (y.a * z.b + y.b * z.a - y.b * z.b); grind)
    (by show (x.a * y.a - x.b * y.b) * z.b + (x.a * y.b + x.b * y.a - x.b * y.b) * z.a - (x.a * y.b + x.b * y.a - x.b * y.b) * z.b =
             x.a * (y.a * z.b + y.b * z.a - y.b * z.b) + x.b * (y.a * z.a - y.b * z.b) - x.b * (y.a * z.b + y.b * z.a - y.b * z.b); grind)
  one_mul x := ext (by show 1 * x.a - 0 * x.b = x.a; omega) (by show 1 * x.b + 0 * x.a - 0 * x.b = x.b; omega)
  left_distrib x y z := ext
    (by show x.a * (y.a + z.a) - x.b * (y.b + z.b) = (x.a * y.a - x.b * y.b) + (x.a * z.a - x.b * z.b); grind)
    (by show x.a * (y.b + z.b) + x.b * (y.a + z.a) - x.b * (y.b + z.b) = (x.a * y.b + x.b * y.a - x.b * y.b) + (x.a * z.b + x.b * z.a - x.b * z.b); grind)
  norm_zero := rfl
  norm_one := rfl
  norm_mul x y := by
    have h1 := norm_coe (x * y); have h2 := norm_coe x; have h3 := norm_coe y
    have h4 := normInt_mul x y; grind
  norm_eq_zero x := by
    have h1 := norm_coe x; rw [← normInt_eq_zero]; omega
  unit_inv u hu := by
    rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
    · exact ⟨⟨-1, -1⟩, rfl⟩
    · exact ⟨⟨1, 1⟩, rfl⟩
    · exact ⟨zeta, rfl⟩
    · exact ⟨-zeta, rfl⟩
  ediv_add_emod x y _ := ext
    (by show x.a = (ediv x y * y).a + (x.a - (ediv x y * y).a); omega)
    (by show x.b = (ediv x y * y).b + (x.b - (ediv x y * y).b); omega)
  norm_emod_lt x y hy := by
    have hd_pos : normInt y > 0 := by
      have hnn := normInt_nonneg y
      have hne : normInt y ≠ 0 := fun h0 => hy ((normInt_eq_zero y).mp h0)
      omega
    let q := ediv x y
    let r := emod x y
    let d := normInt y
    let p := mul x (conj y)
    let rb := p.b - q.b * d
    let ra := p.a - q.a * d
    have hrc : mul r (conj y) = ⟨ra, rb⟩ := by
      apply ext
      · show (x.a - (q.a * y.a - q.b * y.b)) * (y.a - y.b) - (x.b - (q.a * y.b + q.b * y.a - q.b * y.b)) * (-y.b) =
             (x.a * (y.a - y.b) - x.b * (-y.b)) - q.a * (y.a * y.a - y.a * y.b + y.b * y.b); grind
      · show (x.a - (q.a * y.a - q.b * y.b)) * (-y.b) + (x.b - (q.a * y.b + q.b * y.a - q.b * y.b)) * (y.a - y.b) - (x.b - (q.a * y.b + q.b * y.a - q.b * y.b)) * (-y.b) =
             (x.a * (-y.b) + x.b * (y.a - y.b) - x.b * (-y.b)) - q.b * (y.a * y.a - y.a * y.b + y.b * y.b); grind
    have hsq_b : 4 * (rb * rb) ≤ d * d :=
      sq_bound_of_round rb d (by
        change 2 * ((p.b - roundDiv p.b d * d).natAbs : Int) ≤ (d.natAbs : Int)
        have := roundDiv_rem_bound p.b d hd_pos; omega)
    have hsq_a : (2 * ra - rb) * (2 * ra - rb) ≤ d * d := by
      have h := roundDiv_rem_bound (2 * p.a - rb) (2 * d) (by omega)
      have heq : (2 * p.a - rb) - roundDiv (2 * p.a - rb) (2 * d) * (2 * d) = 2 * ra - rb := by
        change (2 * p.a - rb) - q.a * (2 * d) = 2 * (p.a - q.a * d) - rb; grind
      rw [heq] at h
      have h4 := sq_bound_of_round (2 * ra - rb) (2 * d) (by omega)
      grind
    have hnr_mul : 4 * (normInt r * d) = (2 * ra - rb) * (2 * ra - rb) + 3 * (rb * rb) := by
      have hc : normInt (conj y) = d := by
        show (y.a - y.b) * (y.a - y.b) - (y.a - y.b) * (-y.b) + (-y.b) * (-y.b) =
             y.a * y.a - y.a * y.b + y.b * y.b; grind
      have h1 := normInt_mul r (conj y)
      change normInt (mul r (conj y)) = normInt r * normInt (conj y) at h1
      rw [hrc, hc] at h1
      have h2 : 4 * normInt ⟨ra, rb⟩ = (2 * ra - rb) * (2 * ra - rb) + 3 * (rb * rb) := by
        show 4 * (ra * ra - ra * rb + rb * rb) = _; grind
      grind
    have hlt : normInt r < d := Classical.byContradiction fun hge => by
      have : normInt r * d ≥ d * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have : d * d ≥ 1 := Int.mul_le_mul hd_pos hd_pos (by omega) (by omega)
      omega
    have hc1 := norm_coe r; have hc2 := norm_coe y
    change norm r < norm y; omega

end EisenInt

end GaussianFLT
