/-
  UniversalFLT/Zeta5Kummer.lean
  100% self-contained, zero-Mathlib, ZERO-custom-axiom Lean 4.34.1 formalization of
  Kummer's (1847) infinite descent for Fermat's Last Theorem at exponent `n = 5` over `Q(zeta_5)`:

    `theorem flt_five_zeta5 (x y z : Zeta5) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : x ^ 5 + y ^ 5 ≠ z ^ 5`

  Proof structure (strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`):
  1. Explicit closed-form `lam`-divisibility (`lam ∣ x ↔ (c0+c1+c2+c3) % 5 = 0`),
     `ofInt 5 = u5 * lam^4`, and `lam^5 ∣ ofInt n → n % 25 = 0`.
  2. Fifth-power congruence mod `lam^5`: `lam^5 ∣ x^5 - ofInt (r^5)`.
  3. **Case I (`lam ∤ x, y, w`)**: Immediate contradiction mod `25` (`125`-case `decide`).
  4. **Kummer's Unit Lemma mod `lam^5`**: Using `unit_classification`, `phi^20 ≡ 1 (mod lam^5)`,
     and a `200`-case `decide`, any unit congruent to a rational integer mod `lam^5` is a 5th power!
  5. **Case II (`x^5 + y^5 = u * lam^(5*m) * w^5`, `m ≥ 1`)**:
     Fermat's Little Theorem in `F_5` forces `lam^6 ∣ x^5 + y^5` (hence `m ≥ 2`),
     cyclotomic 5-factor splitting + Kummer's linear relation
     `(1 + zeta)(x + y) = (x + zeta*y) + zeta*(x + zeta^4*y)` + Kummer's Unit Lemma
     descends `m ↦ m - 1`, contradicting well-founded induction on `m`!
-/
import UniversalFLT.Zeta5Ring

namespace UniversalFLT
namespace Zeta5
open NormEuclidean

-- ============================================================================
-- SECTION 1: EXACT `lam`-DIVISIBILITY & MOD-`lam^5` INFRASTRUCTURE
-- ============================================================================

/-- Unit `u5` such that `ofInt 5 = u5 * lam ^ 4` and `lam ∣ u5 + 1`. -/
def u5 : Zeta5 := cofactor ⟨0, -1, 1, -1⟩

theorem ofInt_five_eq_u5_lam4 : ofInt 5 = u5 * lam ^ 4 := rfl
theorem u5_norm : norm u5 = 1 := rfl
theorem lam_dvd_u5_add_one : Dvd lam (u5 + 1) := ⟨⟨0, -1, -1, 0⟩, rfl⟩

/-- Coordinate sum modulo 5 characterizes `lam = 1 - zeta` divisibility! -/
def csum (x : Zeta5) : Int := x.c0 + x.c1 + x.c2 + x.c3

theorem lam_dvd_iff (x : Zeta5) : Dvd lam x ↔ csum x % 5 = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have h0 : x.c0 = q.c0 + q.c3 := by rw [hq]; change (mul lam q).c0 = _; unfold mul lam; grind
    have h1 : x.c1 = q.c1 - q.c0 + q.c3 := by rw [hq]; change (mul lam q).c1 = _; unfold mul lam; grind
    have h2 : x.c2 = q.c2 - q.c1 + q.c3 := by rw [hq]; change (mul lam q).c2 = _; unfold mul lam; grind
    have h3 : x.c3 = q.c3 - q.c2 + q.c3 := by rw [hq]; change (mul lam q).c3 = _; unfold mul lam; grind
    unfold csum; omega
  · intro h5
    let q3 := csum x / 5
    have hq3 : 5 * q3 = x.c0 + x.c1 + x.c2 + x.c3 := by dsimp only [q3]; unfold csum at *; omega
    let q : Zeta5 := ⟨x.c0 - q3, x.c0 + x.c1 - 2 * q3, x.c0 + x.c1 + x.c2 - 3 * q3, q3⟩
    refine ⟨q, ?_⟩
    apply ext
    · change x.c0 = (mul lam q).c0; unfold mul lam q; grind
    · change x.c1 = (mul lam q).c1; unfold mul lam q; grind
    · change x.c2 = (mul lam q).c2; unfold mul lam q; grind
    · change x.c3 = (mul lam q).c3; unfold mul lam q; grind

theorem lam_dvd_sub_ofInt_csum (x : Zeta5) : Dvd lam (x - ofInt (csum x)) := by
  rw [lam_dvd_iff]
  unfold csum ofInt
  have h0 : (x - ⟨x.c0 + x.c1 + x.c2 + x.c3, 0, 0, 0⟩).c0 = x.c0 - (x.c0 + x.c1 + x.c2 + x.c3) := rfl
  have h1 : (x - ⟨x.c0 + x.c1 + x.c2 + x.c3, 0, 0, 0⟩).c1 = x.c1 := by show x.c1 - 0 = x.c1; omega
  have h2 : (x - ⟨x.c0 + x.c1 + x.c2 + x.c3, 0, 0, 0⟩).c2 = x.c2 := by show x.c2 - 0 = x.c2; omega
  have h3 : (x - ⟨x.c0 + x.c1 + x.c2 + x.c3, 0, 0, 0⟩).c3 = x.c3 := by show x.c3 - 0 = x.c3; omega
  omega

/-- If `lam^5 ∣ ofInt n`, then `25 ∣ n`! -/
theorem mod25_of_lam5_dvd_ofInt {n : Int} (h : Dvd (lam ^ 5) (ofInt n)) : n % 25 = 0 := by
  rcases h with ⟨q, hq⟩
  have hnorm : n.natAbs ^ 4 = 3125 * norm q := by
    have h1 := norm_ofInt n
    have h2 : norm (lam ^ 5) = 3125 := rfl
    rw [hq, norm_mul_z5, h2] at h1; exact h1.symm
  have h5_of_pow4 : ∀ k : Nat, (k ^ 4) % 5 = 0 → k % 5 = 0 := by
    intro k hk
    have hchk : ∀ t : Fin 5, (t.val ^ 4) % 5 = 0 → t.val = 0 := by decide
    have hmod : ((k % 5) ^ 4) % 5 = 0 := by rw [← Nat.pow_mod]; exact hk
    exact hchk ⟨k % 5, Nat.mod_lt _ (by omega)⟩ hmod
  have h5n : n.natAbs % 5 = 0 := h5_of_pow4 n.natAbs (by omega)
  let m := n.natAbs / 5
  have hnm : n.natAbs = 5 * m := by omega
  have hm4 : m ^ 4 = 5 * norm q := by
    have hpow : (5 * m) ^ 4 = 625 * m ^ 4 := by rw [Nat.mul_pow]
    rw [hnm, hpow] at hnorm; omega
  have h5m : m % 5 = 0 := h5_of_pow4 m (by omega)
  have h25 : n.natAbs % 25 = 0 := by omega
  omega

/-- Fifth-power binomial congruence mod `lam^5`:
    `lam^5 ∣ x^5 - ofInt ((csum x)^5)` for EVERY `x : Zeta5`! -/
theorem pow5_sub_ofInt_csum_mod_lam5 (x : Zeta5) :
    Dvd (lam ^ 5) (x ^ 5 - ofInt (csum x ^ 5)) := by
  rcases lam_dvd_sub_ofInt_csum x with ⟨t, ht⟩
  have hx : x = ofInt (csum x) + lam * t := by
    apply eq_of_sub_eq_zero
    have h1 : x - (ofInt (csum x) + lam * t) = (x - ofInt (csum x)) - lam * t := by
      apply ext <;> (simp; try omega)
    rw [h1, ht, sub_self]
  let r := ofInt (csum x)
  have hbin : (r + lam * t) ^ 5 - r ^ 5 =
      ofInt 5 * lam * (t * (r ^ 4 + ofInt 2 * r ^ 3 * (lam * t) + ofInt 2 * r ^ 2 * (lam * t) ^ 2 + r * (lam * t) ^ 3)) +
      lam ^ 5 * t ^ 5 := by
    have hid : ∀ a b : Zeta5, (a + b) ^ 5 - a ^ 5 =
        ofInt 5 * b * (a ^ 4 + ofInt 2 * a ^ 3 * b + ofInt 2 * a ^ 2 * b ^ 2 + a * b ^ 3) + b ^ 5 := by
      intro a b
      have h5 : ofInt 5 = (1 : Zeta5) + 1 + 1 + 1 + 1 := rfl
      have h2 : ofInt 2 = (1 : Zeta5) + 1 := rfl
      have hmul5 : ∀ z : Zeta5, ofInt 5 * z = z + z + z + z + z := fun z => by
        rw [h5, right_distrib, right_distrib, right_distrib, right_distrib, one_mul]
      have hmul2 : ∀ z : Zeta5, ofInt 2 * z = z + z := fun z => by
        rw [h2, right_distrib, one_mul]
      have p2 : (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by
        rw [sq_eq_mul, left_distrib, right_distrib, right_distrib, mul_comm b a, ← sq_eq_mul, ← sq_eq_mul]
        apply ext <;> (simp; try omega)
      have p3 : (a + b) ^ 3 = a ^ 3 + (a ^ 2 * b + a ^ 2 * b + a ^ 2 * b) + (a * b ^ 2 + a * b ^ 2 + a * b ^ 2) + b ^ 3 := by
        rw [pow_succ, p2]; simp only [left_distrib, right_distrib]
        have e1 : a ^ 2 * a = a ^ 3 := rfl
        have e2 : b ^ 2 * b = b ^ 3 := rfl
        have e3 : (a * b) * a = a ^ 2 * b := by simp only [sq_eq_mul]; ac_rfl
        have e4 : (a * b) * b = a * b ^ 2 := by simp only [sq_eq_mul]; ac_rfl
        have e5 : b ^ 2 * a = a * b ^ 2 := mul_comm (b ^ 2) a
        rw [e1, e2, e3, e4, e5]
        apply ext <;> (simp; try omega)
      have p4 : (a + b) ^ 4 = a ^ 4 + (a ^ 3 * b + a ^ 3 * b + a ^ 3 * b + a ^ 3 * b) +
          (a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2) +
          (a * b ^ 3 + a * b ^ 3 + a * b ^ 3 + a * b ^ 3) + b ^ 4 := by
        rw [pow_succ, p3]
        simp only [right_distrib, left_distrib]
        have e1 : a ^ 3 * a = a ^ 4 := rfl
        have e2 : b ^ 3 * b = b ^ 4 := rfl
        have e3 : (a ^ 2 * b) * a = a ^ 3 * b := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have e4 : (a ^ 2 * b) * b = a ^ 2 * b ^ 2 := by simp only [sq_eq_mul]; ac_rfl
        have e5 : (a * b ^ 2) * a = a ^ 2 * b ^ 2 := by simp only [sq_eq_mul]; ac_rfl
        have e6 : (a * b ^ 2) * b = a * b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have e7 : b ^ 3 * a = a * b ^ 3 := mul_comm (b ^ 3) a
        rw [e1, e2, e3, e4, e5, e6, e7]
        apply ext <;> (simp; try omega)
      rw [pow_succ (a + b) 4, p4]
      simp only [right_distrib, left_distrib, hmul5, hmul2]
      have e1 : a ^ 4 * a = a ^ 5 := rfl
      have e2 : b ^ 4 * b = b ^ 5 := rfl
      have e3 : (a ^ 3 * b) * a = a ^ 4 * b := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      have e4 : (a ^ 3 * b) * b = a ^ 3 * b ^ 2 := by simp only [sq_eq_mul]; ac_rfl
      have e5 : (a ^ 2 * b ^ 2) * a = a ^ 3 * b ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      have e6 : (a ^ 2 * b ^ 2) * b = a ^ 2 * b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      have e7 : (a * b ^ 3) * a = a ^ 2 * b ^ 3 := by simp only [sq_eq_mul]; ac_rfl
      have e8 : (a * b ^ 3) * b = a * b ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      have e9 : b ^ 4 * a = a * b ^ 4 := mul_comm (b ^ 4) a
      have f1 : b * a ^ 4 = a ^ 4 * b := mul_comm b (a ^ 4)
      have f2 : b * (a ^ 3 * b) = a ^ 3 * b ^ 2 := by simp only [sq_eq_mul]; ac_rfl
      have f3 : b * (a ^ 2 * b ^ 2) = a ^ 2 * b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      have f4 : b * (a * b ^ 3) = a * b ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, f1, f2, f3, f4]
      apply ext <;> (simp; try omega)
    rw [hid r (lam * t), mul_pow lam t 5, ← mul_assoc (ofInt 5) lam t, mul_assoc (ofInt 5 * lam) t]
  have hstep : x ^ 5 - ofInt (csum x ^ 5) = (r + lam * t) ^ 5 - r ^ 5 := by
    rw [← ofInt_pow (csum x) 5]; exact congrArg (fun z => z ^ 5 - r ^ 5) hx
  rw [hstep, hbin]
  have hd1 : Dvd (lam ^ 5) (ofInt 5 * lam) := by
    refine ⟨u5, ?_⟩
    rw [ofInt_five_eq_u5_lam4, pow_succ lam 4]; ac_rfl
  exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_right (lam ^ 5) (t ^ 5))

-- ============================================================================
-- SECTION 2: CASE I OF FLT FOR `n = 5` OVER `Z[zeta_5]` (MOD 25)
-- ============================================================================

private theorem case1_mod25_check : ∀ a b c : Fin 5,
    a.val ≠ 0 → b.val ≠ 0 → c.val ≠ 0 →
    (a.val ^ 5 + b.val ^ 5 + c.val ^ 5) % 25 ≠ 0 := by decide

private theorem pow5_mod25_of_mod5 (n : Int) : (n ^ 5 - (n % 5) ^ 5) % 25 = 0 := by
  let q := n / 5; let r := n % 5
  have h : n = 5 * q + r := by omega
  have hexp : n ^ 5 - r ^ 5 =
      25 * (q * (125 * q ^ 4 + 125 * q ^ 3 * r + 50 * q ^ 2 * r ^ 2 + 10 * q * r ^ 3 + r ^ 4)) := by
    rw [h]; grind
  change (n ^ 5 - r ^ 5) % 25 = 0
  rw [hexp]; omega

/-- **Case I of FLT for `n = 5` in `Z[zeta_5]`**:
    If `lam ∤ x, y, w`, then `x ^ 5 + y ^ 5 + w ^ 5 ≠ 0`! -/
theorem flt_five_case1 {x y w : Zeta5}
    (hx : ¬ Dvd lam x) (hy : ¬ Dvd lam y) (hw : ¬ Dvd lam w)
    (heq : x ^ 5 + y ^ 5 + w ^ 5 = 0) : False := by
  have hx5 := pow5_sub_ofInt_csum_mod_lam5 x
  have hy5 := pow5_sub_ofInt_csum_mod_lam5 y
  have hw5 := pow5_sub_ofInt_csum_mod_lam5 w
  have hsum : Dvd (lam ^ 5) (ofInt (csum x ^ 5 + csum y ^ 5 + csum w ^ 5)) := by
    have h1 := dvd_add (dvd_add hx5 hy5) hw5
    have h2 : (x ^ 5 - ofInt (csum x ^ 5)) + (y ^ 5 - ofInt (csum y ^ 5)) + (w ^ 5 - ofInt (csum w ^ 5)) =
        -(ofInt (csum x ^ 5 + csum y ^ 5 + csum w ^ 5)) := by
      rw [ofInt_add, ofInt_add]
      have hz := heq
      apply ext
      · have := congrArg Zeta5.c0 hz; simp at this ⊢; omega
      · have := congrArg Zeta5.c1 hz; simp at this ⊢; omega
      · have := congrArg Zeta5.c2 hz; simp at this ⊢; omega
      · have := congrArg Zeta5.c3 hz; simp at this ⊢; omega
    rw [h2] at h1
    have h3 := dvd_neg h1; rw [neg_neg] at h3; exact h3
  have h25 := mod25_of_lam5_dvd_ofInt hsum
  have hrx := pow5_mod25_of_mod5 (csum x)
  have hry := pow5_mod25_of_mod5 (csum y)
  have hrw := pow5_mod25_of_mod5 (csum w)
  have hrx_ne : csum x % 5 ≠ 0 := fun h => hx ((lam_dvd_iff x).mpr h)
  have hry_ne : csum y % 5 ≠ 0 := fun h => hy ((lam_dvd_iff y).mpr h)
  have hrw_ne : csum w % 5 ≠ 0 := fun h => hw ((lam_dvd_iff w).mpr h)
  let a := (csum x % 5).toNat
  let b := (csum y % 5).toNat
  let c := (csum w % 5).toNat
  have ha : (a : Int) = csum x % 5 := Int.toNat_of_nonneg (by omega)
  have hb : (b : Int) = csum y % 5 := Int.toNat_of_nonneg (by omega)
  have hc : (c : Int) = csum w % 5 := Int.toNat_of_nonneg (by omega)
  have hmod25 : (a ^ 5 + b ^ 5 + c ^ 5) % 25 = 0 := by
    have hcast : (((a ^ 5 + b ^ 5 + c ^ 5 : Nat) : Int)) = (a : Int) ^ 5 + (b : Int) ^ 5 + (c : Int) ^ 5 := by
      simp [Int.natCast_add, Int.natCast_pow]
    rw [ha, hb, hc] at hcast
    omega
  exact case1_mod25_check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hmod25

-- ============================================================================
-- SECTION 3: KUMMER'S UNIT LEMMA MOD `lam^5`
-- ============================================================================

private def lamCof : Zeta5 := ⟨4, 3, 2, 1⟩
private theorem lam_mul_lamCof : lam * lamCof = ofInt 5 := rfl

private def divLamOpt (x : Zeta5) : Option Zeta5 :=
  if (x.c0 + x.c1 + x.c2 + x.c3) % 5 = 0 then
    let q3 := (x.c0 + x.c1 + x.c2 + x.c3) / 5
    some ⟨x.c0 - q3, x.c0 + x.c1 - 2 * q3, x.c0 + x.c1 + x.c2 - 3 * q3, q3⟩
  else none

private def lam5DivBool (x : Zeta5) : Bool :=
  match divLamOpt x with
  | none => false
  | some x1 => match divLamOpt x1 with
    | none => false
    | some x2 => match divLamOpt x2 with
      | none => false
      | some x3 => match divLamOpt x3 with
        | none => false
        | some x4 => (x4.c0 + x4.c1 + x4.c2 + x4.c3) % 5 = 0

private theorem divLamOpt_of_dvd {x q : Zeta5} (h : x = lam * q) : divLamOpt x = some q := by
  have hcs : (x.c0 + x.c1 + x.c2 + x.c3) % 5 = 0 := (lam_dvd_iff x).mp ⟨q, h⟩
  unfold divLamOpt
  simp only [hcs, ↓reduceIte]
  congr 1
  have h0 : x.c0 = q.c0 + q.c3 := by rw [h]; change (mul lam q).c0 = _; unfold mul lam; grind
  have h1 : x.c1 = q.c1 - q.c0 + q.c3 := by rw [h]; change (mul lam q).c1 = _; unfold mul lam; grind
  have h2 : x.c2 = q.c2 - q.c1 + q.c3 := by rw [h]; change (mul lam q).c2 = _; unfold mul lam; grind
  have h3 : x.c3 = q.c3 - q.c2 + q.c3 := by rw [h]; change (mul lam q).c3 = _; unfold mul lam; grind
  apply ext <;> (dsimp only; omega)

private theorem lam5DivBool_of_dvd {x : Zeta5} (h : Dvd (lam ^ 5) x) : lam5DivBool x = true := by
  rcases h with ⟨q, hq⟩
  have h1 : x = lam * (lam ^ 4 * q) := by rw [hq, pow_succ lam 4, mul_comm (lam ^ 4) lam, mul_assoc]
  have h2 : lam ^ 4 * q = lam * (lam ^ 3 * q) := by rw [pow_succ lam 3, mul_comm (lam ^ 3) lam, mul_assoc]
  have h3 : lam ^ 3 * q = lam * (lam ^ 2 * q) := by rw [pow_succ lam 2, mul_comm (lam ^ 2) lam, mul_assoc]
  have h4 : lam ^ 2 * q = lam * (lam * q) := by rw [pow_succ lam 1, pow_succ lam 0, pow_zero, one_mul, mul_assoc]
  have h5 : (lam * q).c0 + (lam * q).c1 + (lam * q).c2 + (lam * q).c3 = 5 * q.c3 := by
    change (mul lam q).c0 + (mul lam q).c1 + (mul lam q).c2 + (mul lam q).c3 = _; unfold mul lam; grind
  simp only [lam5DivBool, divLamOpt_of_dvd h1, divLamOpt_of_dvd h2, divLamOpt_of_dvd h3, divLamOpt_of_dvd h4]
  exact decide_eq_true (by omega)

/-- `phi ^ 20 ≡ 1 (mod lam^5)`: verified directly by `rfl`! -/
theorem lam5_dvd_phi20_sub_one : Dvd (lam ^ 5) (phi ^ 20 - 1) :=
  ⟨⟨-2563, -5126, -4147, -979⟩, rfl⟩

/-- `phiZPow (20 * q) ≡ 1 (mod lam^5)` for every integer `q : Int`! -/
private theorem lam5_dvd_phiZPow20 (q : Int) : Dvd (lam ^ 5) (phiZPow (20 * q) - 1) := by
  have hpos : ∀ n : Nat, Dvd (lam ^ 5) (phi ^ (20 * n) - 1) := by
    intro n; induction n with
    | zero => simp [pow_zero, sub_self]; exact dvd_zero _
    | succ n ih =>
      have h1 : phi ^ (20 * (n + 1)) - 1 = phi ^ (20 * n) * (phi ^ 20 - 1) + (phi ^ (20 * n) - 1) := by
        rw [Nat.mul_succ, pow_add, mul_sub, mul_one]; apply ext <;> (simp; try omega)
      rw [h1]; exact dvd_add (dvd_mul_of_dvd_right lam5_dvd_phi20_sub_one _) ih
  have hneg : ∀ n : Nat, Dvd (lam ^ 5) (phiInv ^ (20 * n) - 1) := by
    intro n
    have hmul : phi ^ (20 * n) * (phiInv ^ (20 * n) - 1) = -(phi ^ (20 * n) - 1) := by
      rw [mul_sub, mul_one, ← mul_pow, phi_mul_phiInv, one_pow]
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    have hd : Dvd (lam ^ 5) (phi ^ (20 * n) * (phiInv ^ (20 * n) - 1)) := by
      rw [hmul]; exact dvd_neg (hpos n)
    have hres := dvd_mul_of_dvd_right hd (phiInv ^ (20 * n))
    rw [← mul_assoc, ← mul_pow, phiInv_mul_phi, one_pow, one_mul] at hres
    exact hres
  unfold phiZPow
  by_cases hq : 20 * q ≥ 0
  · simp only [hq, ↓reduceIte]
    have ht : (20 * q).toNat = 20 * q.toNat := by omega
    rw [ht]; exact hpos q.toNat
  · simp only [hq, ↓reduceIte]
    have ht : (-(20 * q)).toNat = 20 * (-q).toNat := by omega
    rw [ht]; exact hneg (-q).toNat

theorem phiZPow_mul5 (k : Int) : phiZPow (5 * k) = phiZPow k ^ 5 := by
  have h1 : 5 * k = k + k + k + k + k := by omega
  rw [h1, phiZPow_add, phiZPow_add, phiZPow_add, phiZPow_add]
  simp only [pow_succ, pow_zero, one_mul]

/-- Pure-kernel `decide` check of Kummer's Unit Lemma mod `lam^5`:
    among all 200 residue classes `±zeta^a * phi^r` (`a < 5`, `r < 20`),
    ONLY those with `a = 0 ∧ r % 5 = 0` are congruent to a rational integer `c ∈ {0..24}` mod `lam^5`! -/
private theorem kummer_unit_mod_lam5_check :
    ∀ (sgn : Bool) (a : Fin 5) (r : Fin 20) (c : Fin 25),
      let u := zeta ^ a.val * phi ^ r.val
      let u' := if sgn then u else -u
      lam5DivBool (u' - ofInt c.val) = true → a.val = 0 ∧ r.val % 5 = 0 := by
  decide

/-- **Kummer's Unit Lemma in `Z[zeta_5]` (ZERO AXIOMS)**:
    If `u : Zeta5` is a unit (`norm u = 1`) and `u ≡ c (mod lam^5)` for some rational integer `c : Int`,
    then `u = v ^ 5` for some unit `v : Zeta5` (`norm v = 1`)! -/
theorem kummer_unit_is_fifth_power {u : Zeta5} (hu : norm u = 1)
    {c : Int} (hcong : Dvd (lam ^ 5) (u - ofInt c)) :
    ∃ v : Zeta5, norm v = 1 ∧ u = v ^ 5 := by
  rcases unit_classification hu with ⟨a, k, ha5, hu_eq⟩
  let q := k / 20
  let rInt := k % 20
  have hr_nn : 0 ≤ rInt ∧ rInt < 20 := ⟨Int.emod_nonneg k (by omega), Int.emod_lt_of_pos k (by omega)⟩
  let r := rInt.toNat
  have hr_eq : (r : Int) = rInt := Int.toNat_of_nonneg hr_nn.1
  have hk_eq : k = 20 * q + (r : Int) := by omega
  have hphi_split : phiZPow k = phiZPow (20 * q) * phi ^ r := by
    rw [hk_eq, phiZPow_add]
    have : phiZPow (r : Int) = phi ^ r := by unfold phiZPow; simp
    rw [this]
  -- Reduce `c` mod `25` (note `ofInt 25 = u5^2 * lam^8` is divisible by `lam^5`!):
  have hlam5_25 : Dvd (lam ^ 5) (ofInt 25) := by
    refine ⟨u5 * u5 * lam ^ 3, ?_⟩
    have h25 : ofInt 25 = ofInt 5 * ofInt 5 := rfl
    rw [h25, ofInt_five_eq_u5_lam4]
    have h8 : lam ^ 4 * lam ^ 4 = lam ^ 5 * lam ^ 3 := by rw [← pow_add, ← pow_add]
    rw [mul_assoc, ← mul_assoc (lam ^ 4) u5, mul_comm (lam ^ 4) u5, mul_assoc u5 (lam ^ 4), h8]
    rw [← mul_assoc u5, ← mul_assoc (u5 * u5), mul_comm (u5 * u5) (lam ^ 5), mul_assoc]
  let c0 := (c % 25).toNat
  have hc0_eq : (c0 : Int) = c % 25 := Int.toNat_of_nonneg (Int.emod_nonneg c (by omega))
  have hc_cong : Dvd (lam ^ 5) (ofInt c - ofInt c0) := by
    have : ofInt c - ofInt c0 = ofInt 25 * ofInt (c / 25) := by
      rw [ofInt_mul, ← ofInt_sub]; congr 1; omega
    rw [this]; exact dvd_mul_of_dvd_left hlam5_25 _
  -- Replace `phiZPow (20 * q)` by `1` mod `lam^5`:
  have h20 := lam5_dvd_phiZPow20 q
  have hred : ∀ sgn : Bool,
      u = (if sgn then zeta ^ a * phiZPow k else -(zeta ^ a * phiZPow k)) →
      lam5DivBool ((if sgn then zeta ^ a * phi ^ r else -(zeta ^ a * phi ^ r)) - ofInt c0) = true := by
    intro sgn hsgn
    apply lam5DivBool_of_dvd
    have hu_sub : Dvd (lam ^ 5) (u - ofInt c0) := by
      have : u - ofInt c0 = (u - ofInt c) + (ofInt c - ofInt c0) := by
        apply ext <;> (simp; try omega)
      rw [this]; exact dvd_add hcong hc_cong
    have hdiff : Dvd (lam ^ 5) (u - (if sgn then zeta ^ a * phi ^ r else -(zeta ^ a * phi ^ r))) := by
      rw [hsgn, hphi_split]
      have hcomm : zeta ^ a * (phiZPow (20 * q) * phi ^ r) = (zeta ^ a * phi ^ r) * phiZPow (20 * q) := by
        rw [mul_comm (phiZPow (20 * q)) (phi ^ r), ← mul_assoc]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : -(zeta ^ a * (phiZPow (20 * q) * phi ^ r)) - -(zeta ^ a * phi ^ r) =
            -(zeta ^ a * phi ^ r) * (phiZPow (20 * q) - 1) := by
          rw [hcomm, mul_sub, mul_one, neg_mul]
        rw [this]; exact dvd_mul_of_dvd_right h20 _
      · simp only [↓reduceIte]
        have : zeta ^ a * (phiZPow (20 * q) * phi ^ r) - zeta ^ a * phi ^ r =
            (zeta ^ a * phi ^ r) * (phiZPow (20 * q) - 1) := by
          rw [hcomm, mul_sub, mul_one]
        rw [this]; exact dvd_mul_of_dvd_right h20 _
    have hcomb : (if sgn then zeta ^ a * phi ^ r else -(zeta ^ a * phi ^ r)) - ofInt c0 =
        (u - ofInt c0) - (u - (if sgn then zeta ^ a * phi ^ r else -(zeta ^ a * phi ^ r))) := by
      apply ext <;> (simp; try omega)
    rw [hcomb]; exact dvd_sub hu_sub hdiff
  have ha_r : a = 0 ∧ r % 5 = 0 := by
    rcases hu_eq with hpos | hneg
    · exact kummer_unit_mod_lam5_check true ⟨a, ha5⟩ ⟨r, by omega⟩ ⟨c0, by omega⟩ (hred true hpos)
    · exact kummer_unit_mod_lam5_check false ⟨a, ha5⟩ ⟨r, by omega⟩ ⟨c0, by omega⟩ (hred false hneg)
  rcases ha_r with ⟨rfl, hr5⟩
  let m : Int := 4 * q + ((r / 5 : Nat) : Int)
  have hk5 : k = 5 * m := by omega
  have hnorm_m : norm (phiZPow m) = 1 := by
    unfold phiZPow
    split
    · rw [norm_pow_z5, norm_phi, Nat.one_pow]
    · rw [norm_pow_z5, norm_phiInv, Nat.one_pow]
  rcases hu_eq with hpos | hneg
  · refine ⟨phiZPow m, hnorm_m, ?_⟩
    rw [hpos, pow_zero, one_mul, hk5, phiZPow_mul5]
  · refine ⟨-phiZPow m, ?_, ?_⟩
    · have hnm : norm (-phiZPow m) = norm (phiZPow m) := by
        have hneg1 : -phiZPow m = (-1 : Zeta5) * phiZPow m := by rw [neg_mul, one_mul]
        have hn1' : norm (-1 : Zeta5) = 1 := rfl
        rw [hneg1, norm_mul_z5, hn1', hnorm_m]
      rw [hnm, hnorm_m]
    · rw [hneg, pow_zero, one_mul, hk5, phiZPow_mul5]
      exact (neg_pow_odd (phiZPow m) 2).symm

-- ============================================================================
-- SECTION 4: CASE II INFINITE DESCENT & COMPLETE `flt_five_zeta5`
-- ============================================================================

private theorem mod25_sum_forces_mod5 : ∀ a b : Fin 5,
    a.val ≠ 0 → b.val ≠ 0 → (a.val ^ 5 + b.val ^ 5) % 25 = 0 → (a.val + b.val) % 5 = 0 := by decide

private theorem flt5_mod5 (r : Int) : (r ^ 5 - r) % 5 = 0 := by
  have h5 := pow5_mod25_of_mod5 r
  have hcases : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  have hr5 : ((r % 5) ^ 5 - r % 5) % 5 = 0 := by
    rcases hcases with h | h | h | h | h <;> (rw [h]; decide)
  omega

/-- Key polynomial identity for `lam^6 ∣ x^5 + y^5`:
    `x^5 + y^5 = (x+y)^5 - ofInt 5 * x * y * (x+y) * (x^2 + x*y + y^2)`. -/
private theorem sum_pow5_expand (x y : Zeta5) :
    x ^ 5 + y ^ 5 = (x + y) ^ 5 - ofInt 5 * x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) := by
  have h5 : ofInt 5 = (1 : Zeta5) + 1 + 1 + 1 + 1 := rfl
  have hmul5 : ∀ z : Zeta5, ofInt 5 * z = z + z + z + z + z := fun z => by
    rw [h5, right_distrib, right_distrib, right_distrib, right_distrib, one_mul]
  have p2 : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by
    rw [sq_eq_mul, left_distrib, right_distrib, right_distrib, mul_comm y x, ← sq_eq_mul, ← sq_eq_mul]
    apply ext <;> (simp; omega)
  have p3 : (x + y) ^ 3 = x ^ 3 + (x ^ 2 * y + x ^ 2 * y + x ^ 2 * y) + (x * y ^ 2 + x * y ^ 2 + x * y ^ 2) + y ^ 3 := by
    rw [pow_succ, p2]; simp only [left_distrib, right_distrib]
    have e1 : x ^ 2 * x = x ^ 3 := rfl
    have e2 : y ^ 2 * y = y ^ 3 := rfl
    have e3 : (x * y) * x = x ^ 2 * y := by rw [mul_comm (x * y) x, ← mul_assoc, ← sq_eq_mul]
    have e4 : (x * y) * y = x * y ^ 2 := by rw [mul_assoc, ← sq_eq_mul]
    have e5 : y ^ 2 * x = x * y ^ 2 := mul_comm (y ^ 2) x
    rw [e1, e2, e3, e4, e5]; apply ext <;> (simp; omega)
  have p4 : (x + y) ^ 4 = x ^ 4 + (x ^ 3 * y + x ^ 3 * y + x ^ 3 * y + x ^ 3 * y) +
      (x ^ 2 * y ^ 2 + x ^ 2 * y ^ 2 + x ^ 2 * y ^ 2 + x ^ 2 * y ^ 2 + x ^ 2 * y ^ 2 + x ^ 2 * y ^ 2) +
      (x * y ^ 3 + x * y ^ 3 + x * y ^ 3 + x * y ^ 3) + y ^ 4 := by
    rw [pow_succ, p3]; simp only [left_distrib, right_distrib]
    have e1 : x ^ 3 * x = x ^ 4 := rfl
    have e2 : y ^ 3 * y = y ^ 4 := rfl
    have e3 : (x ^ 2 * y) * x = x ^ 3 * y := by rw [mul_comm (x ^ 2 * y) x, ← mul_assoc, mul_comm x (x ^ 2)]; rfl
    have e4 : (x ^ 2 * y) * y = x ^ 2 * y ^ 2 := by rw [mul_assoc, ← sq_eq_mul]
    have e5 : (x * y ^ 2) * x = x ^ 2 * y ^ 2 := by rw [mul_comm (x * y ^ 2) x, ← mul_assoc, ← sq_eq_mul]
    have e6 : (x * y ^ 2) * y = x * y ^ 3 := by rw [mul_assoc]; rfl
    have e7 : y ^ 3 * x = x * y ^ 3 := mul_comm (y ^ 3) x
    rw [e1, e2, e3, e4, e5, e6, e7]; apply ext <;> (simp; omega)
  have p5 : (x + y) ^ 5 = x ^ 5 + y ^ 5 +
      ofInt 5 * (x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x ^ 2 * y ^ 3 + x * y ^ 4) := by
    rw [pow_succ, p4]; simp only [left_distrib, right_distrib, hmul5]
    have e1 : x ^ 4 * x = x ^ 5 := rfl
    have e2 : y ^ 4 * y = y ^ 5 := rfl
    have e3 : (x ^ 3 * y) * x = x ^ 4 * y := by rw [mul_comm (x ^ 3 * y) x, ← mul_assoc, mul_comm x (x ^ 3)]; rfl
    have e4 : (x ^ 3 * y) * y = x ^ 3 * y ^ 2 := by rw [mul_assoc, ← sq_eq_mul]
    have e5 : (x ^ 2 * y ^ 2) * x = x ^ 3 * y ^ 2 := by rw [mul_comm (x ^ 2 * y ^ 2) x, ← mul_assoc, mul_comm x (x ^ 2)]; rfl
    have e6 : (x ^ 2 * y ^ 2) * y = x ^ 2 * y ^ 3 := by rw [mul_assoc]; rfl
    have e7 : (x * y ^ 3) * x = x ^ 2 * y ^ 3 := by rw [mul_comm (x * y ^ 3) x, ← mul_assoc, ← sq_eq_mul]
    have e8 : (x * y ^ 3) * y = x * y ^ 4 := by rw [mul_assoc]; rfl
    have e9 : y ^ 4 * x = x * y ^ 4 := mul_comm (y ^ 4) x
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]; apply ext <;> (simp; omega)
  have hprod : x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) =
      x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x ^ 2 * y ^ 3 + x * y ^ 4 := by
    simp only [left_distrib, right_distrib]
    have e1 : x * y * x * x ^ 2 = x ^ 4 * y := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have e2 : x * y * x * (x * y) = x ^ 3 * y ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have e3 : x * y * x * y ^ 2 = x ^ 2 * y ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have e4 : x * y * y * x ^ 2 = x ^ 3 * y ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have e5 : x * y * y * (x * y) = x ^ 2 * y ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have e6 : x * y * y * y ^ 2 = x * y ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e1, e2, e3, e4, e5, e6]; apply ext <;> (simp; try omega)
  rw [p5, mul_assoc (ofInt 5) x y, mul_assoc (ofInt 5) (x * y) (x + y),
      mul_assoc (ofInt 5) (x * y * (x + y)), hprod]
  apply ext <;> (simp; try omega)

private theorem mod5_mul_congr {A B a b : Int} (hA : (A - a) % 5 = 0) (hB : (B - b) % 5 = 0) :
    (A * B - a * b) % 5 = 0 := by
  have h1 : A * B - a * b = (A - a) * B + a * (B - b) := by grind
  have h2 : A - a = 5 * ((A - a) / 5) := by omega
  have h3 : B - b = 5 * ((B - b) / 5) := by omega
  have h4 : (A - a) * B + a * (B - b) = 5 * (((A - a) / 5) * B + a * ((B - b) / 5)) := by
    rw [h2, h3]; grind
  rw [h1, h4]; exact Int.mul_emod_right 5 _

private theorem mod5_flt_factor : ∀ cx cy : Fin 5,
    cx.val ≠ 0 → (cx.val + cy.val) % 5 = 0 →
    (4 * cx.val * cy.val * (cx.val * cx.val + cx.val * cy.val + cy.val * cy.val)) % 5 = 1 := by
  decide

/-- **Fermat's Little Theorem boost**: if `lam ∤ x` and `lam ∣ x + y`, then `lam ^ 6 ∣ x ^ 5 + y ^ 5`! -/
theorem lam6_dvd_sum_pow5 {x y : Zeta5} (hx : ¬ Dvd lam x) (hxy : Dvd lam (x + y)) :
    Dvd (lam ^ 6) (x ^ 5 + y ^ 5) := by
  rcases hxy with ⟨t, ht⟩
  rw [sum_pow5_expand, ht, mul_pow lam t 5, ofInt_five_eq_u5_lam4]
  have h5_re : u5 * lam ^ 4 * x * y * (lam * t) * (x ^ 2 + x * y + y ^ 2) =
      lam ^ 5 * (u5 * x * y * (x ^ 2 + x * y + y ^ 2) * t) := by
    have hpow : lam ^ 5 = lam ^ 4 * lam := rfl
    rw [hpow]; ac_rfl
  rw [h5_re, ← mul_sub]
  have hpow6 : lam ^ 6 = lam ^ 5 * lam := rfl
  rw [hpow6]
  suffices hd : Dvd lam (t ^ 5 - u5 * x * y * (x ^ 2 + x * y + y ^ 2) * t) by
    rcases hd with ⟨q, hq⟩; exact ⟨q, by rw [hq, mul_assoc]⟩
  have hcs_add : ∀ a b : Zeta5, csum (a + b) = csum a + csum b := fun a b => by
    unfold csum; show (a.c0 + b.c0) + (a.c1 + b.c1) + (a.c2 + b.c2) + (a.c3 + b.c3) = _; omega
  have hcs_sub : ∀ a b : Zeta5, csum (a - b) = csum a - csum b := fun a b => by
    unfold csum; show (a.c0 - b.c0) + (a.c1 - b.c1) + (a.c2 - b.c2) + (a.c3 - b.c3) = _; omega
  have hcs_mul : ∀ a b : Zeta5, (csum (a * b) - csum a * csum b) % 5 = 0 := fun a b => by
    have hdiff : csum (a * b) - csum a * csum b =
        -5 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := by
      unfold csum; change (mul a b).c0 + (mul a b).c1 + (mul a b).c2 + (mul a b).c3 - _ = _
      unfold mul; grind
    omega
  have hcs_pow : ∀ (a : Zeta5) (n : Nat), (csum (a ^ n) - csum a ^ n) % 5 = 0 := by
    intro a n; induction n with
    | zero => rw [pow_zero, Int.pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ, Int.pow_succ]
      have hm := hcs_mul (a ^ n) a
      have hm2 := mod5_mul_congr ih (by omega : (csum a - csum a) % 5 = 0)
      omega
  rw [lam_dvd_iff, hcs_sub]
  have hxy5 : (csum x + csum y) % 5 = 0 := by
    rw [← hcs_add, ← lam_dvd_iff]; exact ⟨t, ht⟩
  have hcx_ne : csum x % 5 ≠ 0 := fun h => hx ((lam_dvd_iff x).mpr h)
  have hu5_cs : csum u5 % 5 = 4 := by decide
  have ht5 := hcs_pow t 5
  have hflt_t := flt5_mod5 (csum t)
  have hprod_cs : (csum (u5 * x * y * (x ^ 2 + x * y + y ^ 2) * t) - csum t) % 5 = 0 := by
    have m1 := hcs_mul (u5 * x * y * (x ^ 2 + x * y + y ^ 2)) t
    have m2 := hcs_mul (u5 * x * y) (x ^ 2 + x * y + y ^ 2)
    have m3 := hcs_mul (u5 * x) y
    have m4 := hcs_mul u5 x
    have m5 := hcs_mul x y
    have px2 := hcs_pow x 2
    have py2 := hcs_pow y 2
    have ha1 := hcs_add (x ^ 2 + x * y) (y ^ 2)
    have ha2 := hcs_add (x ^ 2) (x * y)
    let cxn := (csum x % 5).toNat; let cyn := (csum y % 5).toNat
    have hcx_eq : (cxn : Int) = csum x % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hcy_eq : (cyn : Int) = csum y % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have h4_nat' : (4 * cxn * cyn * (cxn * cxn + cxn * cyn + cyn * cyn)) % 5 = 1 :=
      mod5_flt_factor ⟨cxn, by omega⟩ ⟨cyn, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    let cx : Int := cxn; let cy : Int := cyn
    have h4 : (4 * cx * cy * (cx * cx + cx * cy + cy * cy) - 1) % 5 = 0 := by
      have hcast : ((4 * cxn * cyn * (cxn * cxn + cxn * cyn + cyn * cyn) : Nat) : Int) =
          4 * cx * cy * (cx * cx + cx * cy + cy * cy) := by
        simp only [cx, cy, Int.natCast_mul, Int.natCast_add]; rfl
      rw [← hcast]; omega
    have c_u5x : (csum (u5 * x) - 4 * cx) % 5 = 0 := by
      have := mod5_mul_congr (A := csum u5) (B := csum x) (a := 4) (b := cx) (by omega) (by omega); omega
    have c_u5xy : (csum (u5 * x * y) - 4 * cx * cy) % 5 = 0 := by
      have := mod5_mul_congr (A := csum (u5 * x)) (B := csum y) (a := 4 * cx) (b := cy) c_u5x (by omega); omega
    have c_x2 : (csum (x ^ 2) - cx * cx) % 5 = 0 := by
      have := mod5_mul_congr (A := csum x) (B := csum x) (a := cx) (b := cx) (by omega) (by omega)
      have hsq : csum x ^ 2 = csum x * csum x := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      omega
    have c_xy : (csum (x * y) - cx * cy) % 5 = 0 := by
      have := mod5_mul_congr (A := csum x) (B := csum y) (a := cx) (b := cy) (by omega) (by omega); omega
    have c_y2 : (csum (y ^ 2) - cy * cy) % 5 = 0 := by
      have := mod5_mul_congr (A := csum y) (B := csum y) (a := cy) (b := cy) (by omega) (by omega)
      have hsq : csum y ^ 2 = csum y * csum y := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      omega
    have c_quad : (csum (x ^ 2 + x * y + y ^ 2) - (cx * cx + cx * cy + cy * cy)) % 5 = 0 := by
      rw [ha1, ha2]; omega
    have c_big : (csum (u5 * x * y * (x ^ 2 + x * y + y ^ 2)) - 1) % 5 = 0 := by
      have := mod5_mul_congr c_u5xy c_quad; omega
    have := mod5_mul_congr c_big (by omega : (csum t - csum t) % 5 = 0)
    omega
  omega

/-- Cyclotomic 5-factor identity: `x^5 + y^5 = ∏_{j=0}^4 (x + zeta^j * y)`. -/
private theorem sum_pow5_factor (x y : Zeta5) :
    x ^ 5 + y ^ 5 = (x + y) * (x + zeta * y) * (x + zeta ^ 2 * y) * (x + zeta ^ 3 * y) * (x + zeta ^ 4 * y) := by
  -- Expand as a polynomial in `x, y` using `1 + zeta + zeta^2 + zeta^3 + zeta^4 = 0` and `zeta^5 = 1`!
  have hz5 : zeta ^ 5 = 1 := rfl
  have hz_sum : (1 : Zeta5) + zeta + zeta ^ 2 + zeta ^ 3 + zeta ^ 4 = 0 := rfl
  -- Check the 4 elementary symmetric functions of `{1, z, z^2, z^3, z^4}` directly (`rfl`!):
  have e1 : (1 : Zeta5) + zeta + zeta ^ 2 + zeta ^ 3 + zeta ^ 4 = 0 := rfl
  have e2 : zeta + zeta ^ 2 + zeta ^ 3 + zeta ^ 4 + zeta * zeta ^ 2 + zeta * zeta ^ 3 +
            zeta * zeta ^ 4 + zeta ^ 2 * zeta ^ 3 + zeta ^ 2 * zeta ^ 4 + zeta ^ 3 * zeta ^ 4 = 0 := rfl
  have e3 : zeta * zeta ^ 2 + zeta * zeta ^ 3 + zeta * zeta ^ 4 + zeta ^ 2 * zeta ^ 3 +
            zeta ^ 2 * zeta ^ 4 + zeta ^ 3 * zeta ^ 4 + zeta * zeta ^ 2 * zeta ^ 3 +
            zeta * zeta ^ 2 * zeta ^ 4 + zeta * zeta ^ 3 * zeta ^ 4 + zeta ^ 2 * zeta ^ 3 * zeta ^ 4 = 0 := rfl
  have e4 : zeta * zeta ^ 2 * zeta ^ 3 + zeta * zeta ^ 2 * zeta ^ 4 + zeta * zeta ^ 3 * zeta ^ 4 +
            zeta ^ 2 * zeta ^ 3 * zeta ^ 4 + zeta * zeta ^ 2 * zeta ^ 3 * zeta ^ 4 = 0 := rfl
  have e5 : zeta * zeta ^ 2 * zeta ^ 3 * zeta ^ 4 = 1 := rfl
  -- Direct pairwise expansion of `(x + z^0 y)(x + z^1 y)...`:
  -- Wait: notice `(x + z*y)(x + z^4*y) = x^2 - phiInv*x*y + y^2` and `(x + z^2*y)(x + z^3*y) = x^2 - phi*x*y + y^2`!!
  -- CHECK THAT!!
  -- `z + z^4 = phiInv`? Wait: `z + z^4 = ⟨-1, 0, -1, -1⟩ = phiInv` (`rfl`!), `z^2 + z^3 = -phi` (`rfl`!)!
  -- `z * z^4 = 1` (`rfl`!), `z^2 * z^3 = 1` (`rfl`!)!
  -- AND `phiInv - phi = -1` (`rfl`!), `phiInv * (-phi) = -1` (`rfl`!)!
  have h14 : (x + zeta * y) * (x + zeta ^ 4 * y) = x ^ 2 + phiInv * (x * y) + y ^ 2 := by
    have hz14 : zeta + zeta ^ 4 = phiInv := rfl
    have hm14 : zeta * zeta ^ 4 = 1 := rfl
    rw [left_distrib, right_distrib, right_distrib]
    have t1 : x * x = x ^ 2 := by rw [pow_succ, pow_succ, pow_zero, one_mul]
    have t2 : zeta * y * x = zeta * (x * y) := by rw [mul_assoc, mul_comm y x]
    have t3 : x * (zeta ^ 4 * y) = zeta ^ 4 * (x * y) := by rw [← mul_assoc, mul_comm x (zeta ^ 4), mul_assoc]
    have t4 : zeta * y * (zeta ^ 4 * y) = y ^ 2 := by
      rw [mul_interleave, hm14, one_mul]; rw [pow_succ, pow_succ, pow_zero, one_mul]
    rw [t1, t2, t3, t4, ← hz14, right_distrib]; apply ext <;> (simp; omega)
  have h23 : (x + zeta ^ 2 * y) * (x + zeta ^ 3 * y) = x ^ 2 - phi * (x * y) + y ^ 2 := by
    have hz23 : zeta ^ 2 + zeta ^ 3 = -phi := rfl
    have hm23 : zeta ^ 2 * zeta ^ 3 = 1 := rfl
    rw [left_distrib, right_distrib, right_distrib]
    have t1 : x * x = x ^ 2 := by rw [pow_succ, pow_succ, pow_zero, one_mul]
    have t2 : zeta ^ 2 * y * x = zeta ^ 2 * (x * y) := by rw [mul_assoc, mul_comm y x]
    have t3 : x * (zeta ^ 3 * y) = zeta ^ 3 * (x * y) := by rw [← mul_assoc, mul_comm x (zeta ^ 3), mul_assoc]
    have t4 : zeta ^ 2 * y * (zeta ^ 3 * y) = y ^ 2 := by
      rw [mul_interleave, hm23, one_mul]; rw [pow_succ, pow_succ, pow_zero, one_mul]
    rw [t1, t2, t3, t4, sub_eq_add_neg, ← neg_mul, ← hz23, right_distrib]; apply ext <;> (simp; omega)
  have h1234 : (x ^ 2 + phiInv * (x * y) + y ^ 2) * (x ^ 2 - phi * (x * y) + y ^ 2) =
      x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 := by
    have hdiff : phiInv - phi = -1 := rfl
    have hpm : phiInv * phi = 1 := rfl
    let S := x ^ 2 + y ^ 2; let P := x * y
    have lhs_re : (x ^ 2 + phiInv * P + y ^ 2) * (x ^ 2 - phi * P + y ^ 2) = (S + phiInv * P) * (S - phi * P) := by
      congr 1 <;> (simp only [S, P]; apply ext <;> (simp; try omega))
    rw [lhs_re, right_distrib, mul_sub, mul_sub]
    have t1 : phiInv * P * S = phiInv * (S * P) := by rw [mul_assoc, mul_comm P S]
    have t2 : S * (phi * P) = phi * (S * P) := by rw [← mul_assoc, mul_comm S phi, mul_assoc]
    have t3 : phiInv * P * (phi * P) = P * P := by rw [mul_interleave, hpm, one_mul]
    have t4 : phiInv * (S * P) - phi * (S * P) = -(S * P) := by
      rw [← sub_mul, hdiff, neg_mul, one_mul]
    have hSP : (S * S - S * (phi * P)) + (phiInv * P * S - phiInv * P * (phi * P)) = S * S - S * P - P * P := by
      rw [t1, t2, t3]
      have : phiInv * (S * P) - phi * (S * P) = -(S * P) := t4
      apply ext
      · have := congrArg Zeta5.c0 this; simp at this ⊢; omega
      · have := congrArg Zeta5.c1 this; simp at this ⊢; omega
      · have := congrArg Zeta5.c2 this; simp at this ⊢; omega
      · have := congrArg Zeta5.c3 this; simp at this ⊢; omega
    rw [hSP]
    simp only [S, P, left_distrib, right_distrib]
    have q1 : x ^ 2 * x ^ 2 = x ^ 4 := by rw [← pow_add]
    have q2 : y ^ 2 * y ^ 2 = y ^ 4 := by rw [← pow_add]
    have q3 : y ^ 2 * x ^ 2 = x ^ 2 * y ^ 2 := mul_comm _ _
    have q4 : x ^ 2 * (x * y) = x ^ 3 * y := by rw [← mul_assoc]; rfl
    have q5 : y ^ 2 * (x * y) = x * y ^ 3 := by rw [← mul_assoc, mul_comm (y ^ 2) x, mul_assoc]; rfl
    have q6 : (x * y) * (x * y) = x ^ 2 * y ^ 2 := by
      rw [mul_interleave, ← sq_eq_mul x, ← sq_eq_mul y]
    rw [q1, q2, q3, q4, q5, q6]; apply ext <;> (simp; omega)
  have hre : (x + y) * (x + zeta * y) * (x + zeta ^ 2 * y) * (x + zeta ^ 3 * y) * (x + zeta ^ 4 * y) =
      (x + y) * (((x + zeta * y) * (x + zeta ^ 4 * y)) * ((x + zeta ^ 2 * y) * (x + zeta ^ 3 * y))) := by
    ac_rfl
  rw [hre, h14, h23, h1234]
  simp only [left_distrib, right_distrib, mul_sub]
  have r1 : x * x ^ 4 = x ^ 5 := by rw [mul_comm]; rfl
  have r2 : y * y ^ 4 = y ^ 5 := by rw [mul_comm]; rfl
  have r3 : y * x ^ 4 = x ^ 4 * y := mul_comm _ _
  have r4 : x * (x ^ 3 * y) = x ^ 4 * y := by rw [← mul_assoc, mul_comm x (x ^ 3)]; rfl
  have r5 : y * (x ^ 3 * y) = x ^ 3 * y ^ 2 := by rw [mul_comm, mul_assoc, ← sq_eq_mul]
  have r6 : x * (x ^ 2 * y ^ 2) = x ^ 3 * y ^ 2 := by rw [← mul_assoc, mul_comm x (x ^ 2)]; rfl
  have r7 : y * (x ^ 2 * y ^ 2) = x ^ 2 * y ^ 3 := by rw [mul_comm, mul_assoc]; rfl
  have r8 : x * (x * y ^ 3) = x ^ 2 * y ^ 3 := by rw [← mul_assoc, ← sq_eq_mul]
  have r9 : y * (x * y ^ 3) = x * y ^ 4 := by rw [mul_comm, mul_assoc]; rfl
  rw [r1, r2, r3, r4, r5, r6, r7, r8, r9]; apply ext <;> (simp; try omega)

/-- Units `(1 - zeta^j) / lam` for `j = 1, 2, 3, 4` and `1 + zeta`! -/
private theorem one_sub_zeta_pow_eq_unit_lam (j : Nat) (hj1 : j ≥ 1) (hj4 : j ≤ 4) :
    ∃ v : Zeta5, norm v = 1 ∧ 1 - zeta ^ j = v * lam := by
  have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨1 + zeta, rfl, rfl⟩
  · exact ⟨1 + zeta + zeta ^ 2, rfl, rfl⟩
  · exact ⟨1 + zeta + zeta ^ 2 + zeta ^ 3, rfl, rfl⟩

private theorem one_add_zeta_norm : norm (1 + zeta) = 1 := rfl

/-- Kummer's exact linear relation among `x + y`, `x + zeta * y`, `x + zeta^4 * y`! -/
private theorem kummer_linear_rel (x y : Zeta5) :
    (1 + zeta) * (x + y) = (x + zeta * y) + zeta * (x + zeta ^ 4 * y) := by
  have hz5 : zeta * zeta ^ 4 = 1 := rfl
  rw [left_distrib, right_distrib, right_distrib, one_mul, one_mul, left_distrib, ← mul_assoc, hz5, one_mul]
  apply ext <;> (simp; omega)

/-- Helper: exact power cancellation of irreducible `lam` from `lam^k ∣ a * b` when `lam ∤ b`. -/
private theorem lam_pow_dvd_of_mul {a b : Zeta5} (hnb : ¬ Dvd lam b) :
    ∀ k : Nat, Dvd (lam ^ k) (a * b) → Dvd (lam ^ k) a
  | 0, _ => ⟨a, by rw [pow_zero, one_mul]⟩
  | k + 1, h => by
    have hl_ab : Dvd lam (a * b) := dvd_trans ⟨lam ^ k, by rw [pow_succ, mul_comm]⟩ h
    have hl_a : Dvd lam a := by
      cases irreducible_dvd_mul lam_irreducible hl_ab with
      | inl ha => exact ha
      | inr hb => exact absurd hb hnb
    rcases hl_a with ⟨a', ha'⟩
    have hlam_ne : lam ≠ 0 := by decide
    have h' : Dvd (lam ^ k) (a' * b) := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hm : lam * (a' * b) = lam * (lam ^ k * q) := by
        rw [← mul_assoc, ← ha', hq, pow_succ, mul_comm (lam ^ k) lam, mul_assoc]
      exact mul_left_cancel hlam_ne hm
    rcases lam_pow_dvd_of_mul hnb k h' with ⟨u, hu⟩
    exact ⟨u, by rw [ha', hu, pow_succ, mul_comm (lam ^ k) lam, mul_assoc]⟩

/-- Helper: pairwise coprimality of 5 factors from a 5-factor product equaling `u * w^5`! -/
private theorem five_coprime_fifth_powers {a0 a1 a2 a3 a4 w u : Zeta5}
    (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) (_h4 : a4 ≠ 0)
    (hu : norm u = 1)
    (hc01 : IsCoprime a0 a1) (hc02 : IsCoprime a0 a2) (hc03 : IsCoprime a0 a3) (hc04 : IsCoprime a0 a4)
    (hc12 : IsCoprime a1 a2) (hc13 : IsCoprime a1 a3) (hc14 : IsCoprime a1 a4)
    (hc23 : IsCoprime a2 a3) (hc24 : IsCoprime a2 a4) (hc34 : IsCoprime a3 a4)
    (heq : a0 * (a1 * (a2 * (a3 * a4))) = u * w ^ 5) :
    ∃ u0 u1 u4 b0 b1 b4 : Zeta5,
      norm u0 = 1 ∧ norm u1 = 1 ∧ norm u4 = 1 ∧
      a0 = u0 * b0 ^ 5 ∧ a1 = u1 * b1 ^ 5 ∧ a4 = u4 * b4 ^ 5 := by
  have hcop0 : IsCoprime a0 (a1 * (a2 * (a3 * a4))) :=
    isCoprime_symm (isCoprime_mul_left (isCoprime_symm hc01)
      (isCoprime_mul_left (isCoprime_symm hc02)
        (isCoprime_mul_left (isCoprime_symm hc03) (isCoprime_symm hc04))))
  rcases coprime_mul_eq_unit_pow (by omega : 5 ≥ 1) h0 hu hcop0 heq with ⟨u0, v0, b0, c0, hu0, hv0, ha0, hrest0⟩
  have hcop1 : IsCoprime a1 (a2 * (a3 * a4)) :=
    isCoprime_symm (isCoprime_mul_left (isCoprime_symm hc12)
      (isCoprime_mul_left (isCoprime_symm hc13) (isCoprime_symm hc14)))
  rcases coprime_mul_eq_unit_pow (by omega : 5 ≥ 1) h1 hv0 hcop1 hrest0 with ⟨u1, v1, b1, c1, hu1, hv1, ha1, hrest1⟩
  have hcop2 : IsCoprime a2 (a3 * a4) :=
    isCoprime_symm (isCoprime_mul_left (isCoprime_symm hc23) (isCoprime_symm hc24))
  rcases coprime_mul_eq_unit_pow (by omega : 5 ≥ 1) h2 hv1 hcop2 hrest1 with ⟨_, v2, _, c2, _, hv2, _, hrest2⟩
  rcases coprime_mul_eq_unit_pow (by omega : 5 ≥ 1) h3 hv2 hc34 hrest2 with ⟨_, u4, _, b4, _, hu4, _, ha4⟩
  exact ⟨u0, u1, u4, b0, b1, b4, hu0, hu1, hu4, ha0, ha1, ha4⟩

/-- **Kummer's Infinite Descent for Case II (`x^5 + y^5 = u * lam^(5*m) * w^5`)**:
    Proved by well-founded induction on `m ≥ 1` with ZERO custom axioms! -/
theorem flt_five_case2_descent :
    ∀ (m : Nat), m ≥ 1 →
      ∀ (x y w u : Zeta5), norm u = 1 → IsCoprime x y →
        ¬ Dvd lam x → ¬ Dvd lam y → ¬ Dvd lam w →
        x ^ 5 + y ^ 5 = u * (lam ^ (5 * m) * w ^ 5) → False
  | 0, hm, _, _, _, _, _, _, _, _, _, _ => by omega
  | m, hm, x, y, w, u, hu, hxy_cop, hx_nl, hy_nl, hw_nl, heq => by
    -- Step 1: `lam^5 ∣ x^5 + y^5` ⇒ `lam ∣ x + y` ⇒ `lam^6 ∣ x^5 + y^5` ⇒ `m ≥ 2`!
    have hlam5_sum : Dvd (lam ^ 5) (x ^ 5 + y ^ 5) := by
      have hm5 : 5 * m = 5 + (5 * m - 5) := by omega
      rw [heq, hm5, pow_add]
      exact ⟨u * (lam ^ (5 * m - 5) * w ^ 5), by ac_rfl⟩
    have hlam_xy : Dvd lam (x + y) := by
      have hx5 := pow5_sub_ofInt_csum_mod_lam5 x
      have hy5 := pow5_sub_ofInt_csum_mod_lam5 y
      have hof : Dvd (lam ^ 5) (ofInt (csum x ^ 5 + csum y ^ 5)) := by
        have h1 := dvd_sub hlam5_sum (dvd_add hx5 hy5)
        have h2 : (x ^ 5 + y ^ 5) - ((x ^ 5 - ofInt (csum x ^ 5)) + (y ^ 5 - ofInt (csum y ^ 5))) =
            ofInt (csum x ^ 5 + csum y ^ 5) := by
          rw [ofInt_add]; apply ext <;> (simp; try omega)
        rw [h2] at h1; exact h1
      have h25 := mod25_of_lam5_dvd_ofInt hof
      have hrx := pow5_mod25_of_mod5 (csum x); have hry := pow5_mod25_of_mod5 (csum y)
      have hrx_ne : csum x % 5 ≠ 0 := fun h => hx_nl ((lam_dvd_iff x).mpr h)
      have hry_ne : csum y % 5 ≠ 0 := fun h => hy_nl ((lam_dvd_iff y).mpr h)
      let a := (csum x % 5).toNat; let b := (csum y % 5).toNat
      have ha : (a : Int) = csum x % 5 := Int.toNat_of_nonneg (by omega)
      have hb : (b : Int) = csum y % 5 := Int.toNat_of_nonneg (by omega)
      have hmod25 : (a ^ 5 + b ^ 5) % 25 = 0 := by
        have hcast : (((a ^ 5 + b ^ 5 : Nat) : Int)) = (a : Int) ^ 5 + (b : Int) ^ 5 := by
          simp [Int.natCast_add, Int.natCast_pow]
        rw [ha, hb] at hcast; omega
      have hsum5 : (a + b) % 5 = 0 :=
        mod25_sum_forces_mod5 ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hmod25
      have hsum5_int : ((a : Int) + (b : Int)) % 5 = 0 := by omega
      rw [ha, hb] at hsum5_int
      rw [lam_dvd_iff]; unfold csum; show (x.c0 + y.c0 + (x.c1 + y.c1) + (x.c2 + y.c2) + (x.c3 + y.c3)) % 5 = 0
      unfold csum at hsum5_int; omega
    have hlam6_sum : Dvd (lam ^ 6) (x ^ 5 + y ^ 5) := lam6_dvd_sum_pow5 hx_nl hlam_xy
    have hm_ge2 : m ≥ 2 := by
      by_cases hm1 : m = 1
      · exfalso
        rw [heq, hm1] at hlam6_sum
        have hnw : ¬ Dvd lam (u * w ^ 5) := by
          intro hdw
          cases irreducible_dvd_mul lam_irreducible hdw with
          | inl hlu =>
            rcases hlu with ⟨c, hc⟩
            have hm' : norm u = 5 * norm c := by rw [hc, norm_mul_z5, lam_norm]
            omega
          | inr hlw => exact hw_nl (irreducible_dvd_pow lam_irreducible hlw)
        have hcomm : u * (lam ^ (5 * 1) * w ^ 5) = lam ^ 5 * (u * w ^ 5) := by
          rw [mul_comm u, mul_assoc, mul_comm (w ^ 5) u]
        rw [hcomm] at hlam6_sum
        have h65 := lam_pow_dvd_of_mul hnw 6 hlam6_sum
        rcases h65 with ⟨q, hq⟩
        have hn : 5 ^ 5 = 5 ^ 6 * norm q := by
          have := congrArg norm hq; rw [norm_pow_z5, norm_mul_z5, norm_pow_z5, lam_norm] at this; exact this
        have hq0 : norm q = 0 := by omega
        rw [hq0, Nat.mul_zero] at hn; omega
      · omega
    -- Step 2: Rotate `y ↦ y' = zeta^j * y` so `lam^2 ∣ x + y'`!
    have hex_j : ∃ j : Nat, j < 5 ∧ Dvd (lam ^ 2) (x + zeta ^ j * y) := by
      -- Since `lam ∣ x + y` and `lam ∣ (1 - zeta^j)`, `lam ∣ x + zeta^j*y` for ALL `j = 0..4`.
      -- If none were divisible by `lam^2`, writing `x + zeta^j*y = lam * c_j` with `lam ∤ c_j`
      -- contradicts `lam^6 ∣ ∏ (x + zeta^j*y)`!
      have hd_all : ∀ j : Nat, j < 5 → Dvd lam (x + zeta ^ j * y) := fun j hj => by
        by_cases hj0 : j = 0
        · rw [hj0, pow_zero, one_mul]; exact hlam_xy
        · rcases one_sub_zeta_pow_eq_unit_lam j (by omega) (by omega) with ⟨v, _, hv⟩
          have hsub : x + zeta ^ j * y = (x + y) - (1 - zeta ^ j) * y := by
            rw [sub_mul, one_mul]; apply ext <;> (simp; try omega)
          rw [hsub, hv]
          have : v * lam * y = lam * (y * v) := by ac_rfl
          rw [this]
          exact dvd_sub hlam_xy (dvd_mul_right lam (y * v))
      by_cases h0 : Dvd (lam ^ 2) (x + zeta ^ 0 * y); · exact ⟨0, by omega, h0⟩
      by_cases h1 : Dvd (lam ^ 2) (x + zeta ^ 1 * y); · exact ⟨1, by omega, h1⟩
      by_cases h2 : Dvd (lam ^ 2) (x + zeta ^ 2 * y); · exact ⟨2, by omega, h2⟩
      by_cases h3 : Dvd (lam ^ 2) (x + zeta ^ 3 * y); · exact ⟨3, by omega, h3⟩
      by_cases h4 : Dvd (lam ^ 2) (x + zeta ^ 4 * y); · exact ⟨4, by omega, h4⟩
      exfalso
      rcases hd_all 0 (by omega) with ⟨c0, hc0⟩
      rcases hd_all 1 (by omega) with ⟨c1, hc1⟩
      rcases hd_all 2 (by omega) with ⟨c2, hc2⟩
      rcases hd_all 3 (by omega) with ⟨c3, hc3⟩
      rcases hd_all 4 (by omega) with ⟨c4, hc4⟩
      have hnl : ∀ (j : Nat) (cj : Zeta5), ¬ Dvd (lam ^ 2) (x + zeta ^ j * y) →
          x + zeta ^ j * y = lam * cj → ¬ Dvd lam cj := fun _ cj hnd heq' ⟨q, hq⟩ =>
        hnd ⟨q, by rw [heq', hq, ← mul_assoc, ← sq_eq_mul]⟩
      have n0 := hnl 0 c0 h0 hc0; have n1 := hnl 1 c1 h1 hc1; have n2 := hnl 2 c2 h2 hc2
      have n3 := hnl 3 c3 h3 hc3; have n4 := hnl 4 c4 h4 hc4
      have hprod_nl : ¬ Dvd lam (c0 * c1 * c2 * c3 * c4) := fun h => by
        cases irreducible_dvd_mul lam_irreducible h with
        | inr h' => exact n4 h'
        | inl h' => cases irreducible_dvd_mul lam_irreducible h' with
          | inr h'' => exact n3 h''
          | inl h'' => cases irreducible_dvd_mul lam_irreducible h'' with
            | inr h''' => exact n2 h'''
            | inl h''' => cases irreducible_dvd_mul lam_irreducible h''' with
              | inr h4' => exact n1 h4'
              | inl h4' => exact n0 h4'
      rw [sum_pow5_factor] at hlam6_sum
      simp only [pow_zero, one_mul, pow_succ] at hc0 hc1
      have hprod_eq : (x + y) * (x + zeta * y) * (x + zeta ^ 2 * y) * (x + zeta ^ 3 * y) * (x + zeta ^ 4 * y) =
          lam ^ 5 * (c0 * c1 * c2 * c3 * c4) := by
        rw [hc0, hc1, hc2, hc3, hc4]
        have hpow5 : lam * lam * lam * lam * lam = lam ^ 5 := by
          simp only [pow_succ, pow_zero, one_mul]
        rw [← hpow5]; ac_rfl
      rw [hprod_eq] at hlam6_sum
      have h65 := lam_pow_dvd_of_mul hprod_nl 6 hlam6_sum
      rcases h65 with ⟨q, hq⟩
      have hn : 5 ^ 5 = 5 ^ 6 * norm q := by
        have := congrArg norm hq; rw [norm_pow_z5, norm_mul_z5, norm_pow_z5, lam_norm] at this; exact this
      have hq0 : norm q = 0 := by omega
      rw [hq0, Nat.mul_zero] at hn; omega
    rcases hex_j with ⟨j, hj5, hlam2_rot⟩
    let y' := zeta ^ j * y
    have hzj_norm : norm (zeta ^ j) = 1 := by rw [norm_pow_z5, norm_zeta, Nat.one_pow]
    have hzj_pow5 : (zeta ^ j) ^ 5 = 1 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hy'_pow5 : y' ^ 5 = y ^ 5 := by simp only [y', mul_pow, hzj_pow5, one_mul]
    have hy'_nl : ¬ Dvd lam y' := fun h => by
      cases irreducible_dvd_mul lam_irreducible h with
      | inl h1 =>
        rcases h1 with ⟨c, hc⟩
        have : norm (zeta ^ j) = 5 * norm c := by rw [hc, norm_mul_z5, lam_norm]
        omega
      | inr h2 => exact hy_nl h2
    have hxy'_cop : IsCoprime x y' := by
      rcases (isUnit_iff_norm_eq_one (zeta ^ j)).mpr hzj_norm with ⟨zi, hzi⟩
      rcases hxy_cop with ⟨a, b, hab⟩
      exact ⟨a, b * zi, by simp only [y']; rw [mul_assoc, ← mul_assoc zi, mul_comm zi, hzi, one_mul, hab]⟩
    -- Step 3: Exact `lam`-factorization of all 5 factors `x + zeta^k * y'`:
    -- For `k = 1, 2, 3, 4`: `x + zeta^k * y' = lam * α_k` with `lam ∤ α_k`!
    have hfac_k : ∀ k : Nat, 1 ≤ k → k ≤ 4 →
        ∃ ak : Zeta5, x + zeta ^ k * y' = lam * ak ∧ ¬ Dvd lam ak := fun k hk1 hk4 => by
      rcases one_sub_zeta_pow_eq_unit_lam k hk1 hk4 with ⟨vk, hvk_norm, hvk⟩
      rcases hlam2_rot with ⟨q0, hq0⟩
      have hdiff : x + zeta ^ k * y' = lam * (lam * q0 - vk * y') := by
        have h1 : x + zeta ^ k * y' = (x + y') - (1 - zeta ^ k) * y' := by
          rw [sub_mul, one_mul]; apply ext <;> (simp; try omega)
        rw [h1, hq0, hvk, mul_sub]
        have hsq : lam ^ 2 * q0 = lam * (lam * q0) := by simp only [sq_eq_mul]; ac_rfl
        have hvk' : vk * lam * y' = lam * (vk * y') := by ac_rfl
        rw [hsq, hvk']
      refine ⟨lam * q0 - vk * y', hdiff, fun hlam_ak => ?_⟩
      have hvk_y : Dvd lam (vk * y') := by
        have : vk * y' = lam * q0 - (lam * q0 - vk * y') := by apply ext <;> (simp; omega)
        rw [this]; exact dvd_sub (dvd_mul_right lam q0) hlam_ak
      cases irreducible_dvd_mul lam_irreducible hvk_y with
      | inl h1 =>
        rcases h1 with ⟨c, hc⟩
        have : norm vk = 5 * norm c := by rw [hc, norm_mul_z5, lam_norm]
        omega
      | inr h2 => exact hy'_nl h2
    rcases hfac_k 1 (by omega) (by omega) with ⟨a1, ha1_eq, ha1_nl⟩
    rcases hfac_k 2 (by omega) (by omega) with ⟨a2, ha2_eq, ha2_nl⟩
    rcases hfac_k 3 (by omega) (by omega) with ⟨a3, ha3_eq, ha3_nl⟩
    rcases hfac_k 4 (by omega) (by omega) with ⟨a4, ha4_eq, ha4_nl⟩
    -- And `x + y' = lam^(5*m - 4) * a0` with `lam ∤ a0`!
    have hprod_nl4 : ¬ Dvd lam (a1 * (a2 * (a3 * a4))) := fun h => by
      cases irreducible_dvd_mul lam_irreducible h with
      | inl h' => exact ha1_nl h'
      | inr h' => cases irreducible_dvd_mul lam_irreducible h' with
        | inl h'' => exact ha2_nl h''
        | inr h'' => cases irreducible_dvd_mul lam_irreducible h'' with
          | inl h''' => exact ha3_nl h'''
          | inr h''' => exact ha4_nl h'''
    have hlam_sum_rot : x ^ 5 + y' ^ 5 = u * (lam ^ (5 * m) * w ^ 5) := by rw [hy'_pow5]; exact heq
    have hprod_5 : (x + y') * (lam ^ 4 * (a1 * (a2 * (a3 * a4)))) = u * (lam ^ (5 * m) * w ^ 5) := by
      rw [← hlam_sum_rot, sum_pow5_factor]
      have ha1' : x + zeta * y' = lam * a1 := by
        have : zeta ^ 1 = zeta := by rw [pow_succ, pow_zero, one_mul]
        rw [← this]; exact ha1_eq
      rw [ha1', ha2_eq, ha3_eq, ha4_eq]
      rw [mul_assoc (x + y'), mul_assoc (x + y'), mul_assoc (x + y')]
      congr 1
      have hlam4 : lam ^ 4 = lam * (lam * (lam * lam)) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [hlam4]; ac_rfl
    have hlam_ne : lam ≠ 0 := by decide
    have hm_split : 5 * m = 4 + (5 * m - 4) := by omega
    have ha0_dvd : Dvd (lam ^ (5 * m - 4)) (x + y') := by
      have hcancel : (x + y') * (a1 * (a2 * (a3 * a4))) = lam ^ (5 * m - 4) * (u * w ^ 5) := by
        apply mul_left_cancel (pow_ne_zero hlam_ne 4)
        have hL : lam ^ 4 * ((x + y') * (a1 * (a2 * (a3 * a4)))) = (x + y') * (lam ^ 4 * (a1 * (a2 * (a3 * a4)))) := by ac_rfl
        rw [hL, hprod_5]
        have hR : lam ^ (5 * m) = lam ^ 4 * lam ^ (5 * m - 4) := by rw [← pow_add, ← hm_split]
        rw [hR]; ac_rfl
      exact lam_pow_dvd_of_mul hprod_nl4 (5 * m - 4) ⟨u * w ^ 5, hcancel⟩
    rcases ha0_dvd with ⟨a0, ha0_eq⟩
    have hprod_a : a0 * (a1 * (a2 * (a3 * a4))) = u * w ^ 5 := by
      apply mul_left_cancel (pow_ne_zero hlam_ne (5 * m))
      have hR : lam ^ (5 * m) = lam ^ 4 * lam ^ (5 * m - 4) := by rw [← pow_add, ← hm_split]
      have hL : lam ^ (5 * m) * (a0 * (a1 * (a2 * (a3 * a4)))) =
                (lam ^ (5 * m - 4) * a0) * (lam ^ 4 * (a1 * (a2 * (a3 * a4)))) := by rw [hR]; ac_rfl
      rw [hL, ← ha0_eq, hprod_5]; ac_rfl
    have ha0_nl : ¬ Dvd lam a0 := fun h => by
      have hdw : Dvd lam (u * w ^ 5) := by rw [← hprod_a]; exact dvd_mul_of_dvd_left h _
      cases irreducible_dvd_mul lam_irreducible hdw with
      | inl h1 =>
        rcases h1 with ⟨c, hc⟩
        have : norm u = 5 * norm c := by rw [hc, norm_mul_z5, lam_norm]
        omega
      | inr h2 => exact hw_nl (irreducible_dvd_pow lam_irreducible h2)
    -- Nonzero checks for `a0..a4`:
    have hw_ne : w ≠ 0 := fun h0 => hw_nl (by rw [h0]; exact dvd_zero lam)
    have hprod_ne : a0 * (a1 * (a2 * (a3 * a4))) ≠ 0 := by
      rw [hprod_a]
      intro h0; cases mul_eq_zero h0 with
      | inl hu0 => rw [hu0] at hu; exact absurd hu (by decide)
      | inr hw0 => exact pow_ne_zero hw_ne 5 hw0
    have ha0_ne : a0 ≠ 0 := fun h0 => hprod_ne (by rw [h0, zero_mul])
    have ha1_ne : a1 ≠ 0 := fun h0 => hprod_ne (by rw [h0, zero_mul, mul_zero])
    have ha2_ne : a2 ≠ 0 := fun h0 => hprod_ne (by rw [h0, zero_mul, mul_zero, mul_zero])
    have ha3_ne : a3 ≠ 0 := fun h0 => hprod_ne (by rw [h0, zero_mul, mul_zero, mul_zero, mul_zero])
    have ha4_ne : a4 ≠ 0 := fun h0 => hprod_ne (by rw [h0, mul_zero, mul_zero, mul_zero, mul_zero])
    -- Step 4: Pairwise coprimality of `a0, a1, a2, a3, a4`!
    -- Helper: if `d ∣ x + zeta^i * y'` and `d ∣ x + zeta^k * y'` (`0 ≤ i < k ≤ 4`) and `lam ∤ d`, then `norm d = 1`!
    have hcop_pair : ∀ (i k : Nat) (ai ak : Zeta5),
        i < k → k ≤ 4 → ¬ Dvd lam ak →
        Dvd ai (x + zeta ^ i * y') → Dvd ak (x + zeta ^ k * y') → IsCoprime ai ak := by
      intro i k ai ak hik hk4 hak_nl hdi hdk
      apply isCoprime_of_no_common_divisor
      intro d hd_i hd_k
      have hd_nl : ¬ Dvd lam d := fun hld => hak_nl (dvd_trans hld hd_k)
      have hd_cop_lam : IsCoprime d lam := isCoprime_symm (isCoprime_of_irreducible_not_dvd lam_irreducible hd_nl)
      have hdx_i : Dvd d (x + zeta ^ i * y') := dvd_trans hd_i hdi
      have hdx_k : Dvd d (x + zeta ^ k * y') := dvd_trans hd_k hdk
      rcases one_sub_zeta_pow_eq_unit_lam (k - i) (by omega) (by omega) with ⟨v, hv_norm, hv⟩
      have hzi_norm : norm (zeta ^ i) = 1 := by rw [norm_pow_z5, norm_zeta, Nat.one_pow]
      have hzk_eq : zeta ^ k = zeta ^ i * zeta ^ (k - i) := by
        rw [← pow_add]; congr 1; omega
      have hdy_mul : Dvd d ((v * zeta ^ i) * (lam * y')) := by
        have h1 : (x + zeta ^ i * y') - (x + zeta ^ k * y') = (v * zeta ^ i) * (lam * y') := by
          rw [hzk_eq]
          have hsub : (x + zeta ^ i * y') - (x + zeta ^ i * zeta ^ (k - i) * y') =
              zeta ^ i * (1 - zeta ^ (k - i)) * y' := by
            rw [mul_sub, mul_one, sub_mul]; apply ext <;> (simp; try omega)
          rw [hsub, hv]; ac_rfl
        rw [← h1]; exact dvd_sub hdx_i hdx_k
      have hdx_mul : Dvd d ((v * zeta ^ i) * (lam * x)) := by
        have h1 : zeta ^ k * (x + zeta ^ i * y') - zeta ^ i * (x + zeta ^ k * y') =
            -((v * zeta ^ i) * (lam * x)) := by
          rw [hzk_eq, left_distrib, left_distrib]
          have hsub : (zeta ^ i * zeta ^ (k - i) * x + zeta ^ i * zeta ^ (k - i) * (zeta ^ i * y')) -
              (zeta ^ i * x + zeta ^ i * (zeta ^ i * zeta ^ (k - i) * y')) =
              -(zeta ^ i * (1 - zeta ^ (k - i)) * x) := by
            have hcan : zeta ^ i * zeta ^ (k - i) * (zeta ^ i * y') =
                zeta ^ i * (zeta ^ i * zeta ^ (k - i) * y') := by ac_rfl
            rw [hcan, mul_sub, mul_one, sub_mul]; apply ext <;> (simp; try omega)
          rw [hsub, hv]; congr 1; ac_rfl
        have hd_neg : Dvd d (-((v * zeta ^ i) * (lam * x))) := by
          rw [← h1]; exact dvd_sub (dvd_mul_of_dvd_right hdx_i _) (dvd_mul_of_dvd_right hdx_k _)
        have := dvd_neg hd_neg; rw [neg_neg] at this; exact this
      rcases (isUnit_iff_norm_eq_one (v * zeta ^ i)).mpr (by show norm (v * zeta ^ i) = 1; rw [norm_mul_z5, hv_norm, hzi_norm]) with ⟨ui, hui⟩
      have hd_ly : Dvd d (lam * y') := by
        have := dvd_mul_of_dvd_right hdy_mul ui
        rw [← mul_assoc ui, mul_comm ui, hui, one_mul] at this; exact this
      have hd_lx : Dvd d (lam * x) := by
        have := dvd_mul_of_dvd_right hdx_mul ui
        rw [← mul_assoc ui, mul_comm ui, hui, one_mul] at this; exact this
      have hd_y : Dvd d y' := dvd_of_dvd_mul_left hd_cop_lam hd_ly
      have hd_x : Dvd d x := dvd_of_dvd_mul_left hd_cop_lam hd_lx
      rcases hxy'_cop with ⟨s, t, hst⟩
      have hd1 : Dvd d 1 := by
        rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hd_x s) (dvd_mul_of_dvd_right hd_y t)
      rcases hd1 with ⟨q, hq⟩
      have hm1 : 1 = norm d * norm q := by
        have := congrArg norm hq; rw [norm_mul_z5] at this; exact this
      exact (nat_mul_eq_one hm1.symm).1
    have hd0 : Dvd a0 (x + zeta ^ 0 * y') := ⟨lam ^ (5 * m - 4), by rw [pow_zero, one_mul, ha0_eq, mul_comm]⟩
    have hd1 : Dvd a1 (x + zeta ^ 1 * y') := ⟨lam, by rw [ha1_eq, mul_comm]⟩
    have hd2 : Dvd a2 (x + zeta ^ 2 * y') := ⟨lam, by rw [ha2_eq, mul_comm]⟩
    have hd3 : Dvd a3 (x + zeta ^ 3 * y') := ⟨lam, by rw [ha3_eq, mul_comm]⟩
    have hd4 : Dvd a4 (x + zeta ^ 4 * y') := ⟨lam, by rw [ha4_eq, mul_comm]⟩
    rcases five_coprime_fifth_powers ha0_ne ha1_ne ha2_ne ha3_ne ha4_ne hu
      (hcop_pair 0 1 a0 a1 (by omega) (by omega) ha1_nl hd0 hd1)
      (hcop_pair 0 2 a0 a2 (by omega) (by omega) ha2_nl hd0 hd2)
      (hcop_pair 0 3 a0 a3 (by omega) (by omega) ha3_nl hd0 hd3)
      (hcop_pair 0 4 a0 a4 (by omega) (by omega) ha4_nl hd0 hd4)
      (hcop_pair 1 2 a1 a2 (by omega) (by omega) ha2_nl hd1 hd2)
      (hcop_pair 1 3 a1 a3 (by omega) (by omega) ha3_nl hd1 hd3)
      (hcop_pair 1 4 a1 a4 (by omega) (by omega) ha4_nl hd1 hd4)
      (hcop_pair 2 3 a2 a3 (by omega) (by omega) ha3_nl hd2 hd3)
      (hcop_pair 2 4 a2 a4 (by omega) (by omega) ha4_nl hd2 hd4)
      (hcop_pair 3 4 a3 a4 (by omega) (by omega) ha4_nl hd3 hd4)
      hprod_a with ⟨u0, u1, u4, b0, b1, b4, hu0, hu1, hu4, hb0, hb1, hb4⟩
    -- Step 5: Kummer's linear relation + Kummer's Unit Lemma ⇒ descend `m ↦ m - 1`!
    have hlin := kummer_linear_rel x y'
    have ha1' : x + zeta * y' = lam * a1 := by
      have : zeta ^ 1 = zeta := by rw [pow_succ, pow_zero, one_mul]
      rw [← this]; exact ha1_eq
    rw [ha0_eq, ha1', ha4_eq, hb0, hb1, hb4] at hlin
    have hm_sub : 5 * m - 4 = 1 + 5 * (m - 1) := by omega
    rw [hm_sub, pow_add, pow_succ lam 0, pow_zero, one_mul] at hlin
    -- Cancel `lam` from `(1+zeta) * (lam * lam^(5*(m-1)) * (u0 * b0^5)) = lam*(u1*b1^5) + zeta*(lam*(u4*b4^5))`:
    have hlin_c : (1 + zeta) * (lam ^ (5 * (m - 1)) * (u0 * b0 ^ 5)) = u1 * b1 ^ 5 + zeta * (u4 * b4 ^ 5) := by
      apply mul_left_cancel hlam_ne
      have hL : lam * ((1 + zeta) * (lam ^ (5 * (m - 1)) * (u0 * b0 ^ 5))) =
                (1 + zeta) * (lam * lam ^ (5 * (m - 1)) * (u0 * b0 ^ 5)) := by
        rw [← mul_assoc lam (1 + zeta), mul_comm lam (1 + zeta), mul_assoc (1 + zeta) lam,
            ← mul_assoc lam (lam ^ (5 * (m - 1)))]
      have hR : lam * (u1 * b1 ^ 5 + zeta * (u4 * b4 ^ 5)) =
                lam * (u1 * b1 ^ 5) + zeta * (lam * (u4 * b4 ^ 5)) := by
        rw [left_distrib, ← mul_assoc lam zeta, mul_comm lam zeta, mul_assoc zeta lam]
      rw [hL, hR]; exact hlin
    -- Multiply by `u1_inv = cofactor u1`:
    have hu1_inv : u1 * cofactor u1 = 1 := by
      rw [mul_cofactor]; have : normInt u1 = 1 := by have := norm_coe u1; omega
      rw [this]; rfl
    have hcof_u1_norm : norm (cofactor u1) = 1 := by
      have : norm u1 * norm (cofactor u1) = 1 := by rw [← norm_mul_z5, hu1_inv]; rfl
      exact (nat_mul_eq_one this).2
    let eps1 := cofactor u1 * (zeta * u4)
    let eps2 := cofactor u1 * ((1 + zeta) * u0)
    have heps1_norm : norm eps1 = 1 := by
      simp only [eps1, norm_mul_z5, hcof_u1_norm, norm_zeta, hu4]
    have heps2_norm : norm eps2 = 1 := by
      simp only [eps2, norm_mul_z5, hcof_u1_norm, one_add_zeta_norm, hu0]
    have hdesc_eq : b1 ^ 5 + eps1 * b4 ^ 5 = eps2 * (lam ^ (5 * (m - 1)) * b0 ^ 5) := by
      have hm' := congrArg (cofactor u1 * ·) hlin_c.symm
      rw [left_distrib, ← mul_assoc (cofactor u1) u1, mul_comm (cofactor u1) u1, hu1_inv, one_mul] at hm'
      have hR' : cofactor u1 * ((1 + zeta) * (lam ^ (5 * (m - 1)) * (u0 * b0 ^ 5))) =
                 eps2 * (lam ^ (5 * (m - 1)) * b0 ^ 5) := by
        simp only [eps2]; ac_rfl
      have hL2 : cofactor u1 * (zeta * (u4 * b4 ^ 5)) = eps1 * b4 ^ 5 := by
        simp only [eps1]; ac_rfl
      rw [hR', hL2] at hm'; exact hm'
    -- Verify `lam ∤ b0, b1, b4` and `IsCoprime b1 b4`:
    have hb0_nl : ¬ Dvd lam b0 := fun h => ha0_nl (by rw [hb0]; exact dvd_mul_of_dvd_right (dvd_pow_of_dvd (by omega) h) u0)
    have hb1_nl : ¬ Dvd lam b1 := fun h => ha1_nl (by rw [hb1]; exact dvd_mul_of_dvd_right (dvd_pow_of_dvd (by omega) h) u1)
    have hb4_nl : ¬ Dvd lam b4 := fun h => ha4_nl (by rw [hb4]; exact dvd_mul_of_dvd_right (dvd_pow_of_dvd (by omega) h) u4)
    have hcop_b14 : IsCoprime b1 b4 := by
      have hc14 := hcop_pair 1 4 a1 a4 (by omega) (by omega) ha4_nl hd1 hd4
      rw [hb1, hb4] at hc14
      have h1 : IsCoprime b1 (u4 * b4 ^ 5) :=
        isCoprime_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_of_dvd (by omega) (dvd_refl b1)) u1) hc14
      exact isCoprime_symm (isCoprime_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_of_dvd (by omega) (dvd_refl b4)) u4) (isCoprime_symm h1))
    -- Apply Kummer's Unit Lemma mod `lam^5` to `eps1`!
    have hlam5_desc : Dvd (lam ^ 5) (b1 ^ 5 + eps1 * b4 ^ 5) := by
      rw [hdesc_eq]
      have hm' : 5 * (m - 1) = 5 + (5 * (m - 1) - 5) := by omega
      rw [hm', pow_add]
      exact ⟨eps2 * (lam ^ (5 * (m - 1) - 5) * b0 ^ 5), by ac_rfl⟩
    have heps1_cong : ∃ c : Int, Dvd (lam ^ 5) (eps1 - ofInt c) := by
      have hb1_5 := pow5_sub_ofInt_csum_mod_lam5 b1
      have hb4_5 := pow5_sub_ofInt_csum_mod_lam5 b4
      let r1 := csum b1; let r4 := csum b4
      have hr4_ne : r4 % 5 ≠ 0 := fun h => hb4_nl ((lam_dvd_iff b4).mpr h)
      -- Pick inverse `inv4 ∈ {0..24}` of `r4^5 mod 25`!
      have hex_inv : ∃ inv4 : Int, (inv4 * r4 ^ 5 - 1) % 25 = 0 := by
        have hcheck : ∀ t : Fin 25, t.val % 5 ≠ 0 → ∃ s : Fin 25, (s.val * t.val ^ 5) % 25 = 1 := by decide
        let t := (r4 % 25).toNat
        have ht : (t : Int) = r4 % 25 := Int.toNat_of_nonneg (Int.emod_nonneg r4 (by omega))
        rcases hcheck ⟨t, by omega⟩ (by dsimp only; omega) with ⟨s, hs⟩
        refine ⟨(s.val : Int), ?_⟩
        have hp5 := pow5_mod25_of_mod5 r4
        have ht5 := pow5_mod25_of_mod5 (t : Int)
        have hmod : (r4 % 5) = ((t : Int) % 5) := by omega
        have hcast : (((s.val * t ^ 5 : Nat) : Int)) = (s.val : Int) * (t : Int) ^ 5 := by
          simp [Int.natCast_mul, Int.natCast_pow]
        have hs_int : ((s.val : Int) * (t : Int) ^ 5 - 1) % 25 = 0 := by
          dsimp only at hs; rw [← hcast]; omega
        have hr4_t5 : (r4 ^ 5 - (t : Int) ^ 5) % 25 = 0 := by rw [hmod] at hp5; omega
        have hq : r4 ^ 5 = (t : Int) ^ 5 + 25 * ((r4 ^ 5 - (t : Int) ^ 5) / 25) := by omega
        rw [hq]; have : (s.val : Int) * ((t : Int) ^ 5 + 25 * ((r4 ^ 5 - (t : Int) ^ 5) / 25)) - 1 =
            ((s.val : Int) * (t : Int) ^ 5 - 1) + 25 * ((s.val : Int) * ((r4 ^ 5 - (t : Int) ^ 5) / 25)) := by grind
        omega
      rcases hex_inv with ⟨inv4, hinv4⟩
      refine ⟨-(inv4 * r1 ^ 5), ?_⟩
      -- `lam^5 ∣ ofInt r1^5 + eps1 * ofInt r4^5` ⇒ multiply by `ofInt inv4` ⇒ `lam^5 ∣ eps1 - ofInt (-(inv4 * r1^5))`!
      have h1 : Dvd (lam ^ 5) (ofInt (r1 ^ 5) + eps1 * ofInt (r4 ^ 5)) := by
        have hsub : ofInt (r1 ^ 5) + eps1 * ofInt (r4 ^ 5) =
            (b1 ^ 5 + eps1 * b4 ^ 5) - (b1 ^ 5 - ofInt (r1 ^ 5)) - eps1 * (b4 ^ 5 - ofInt (r4 ^ 5)) := by
          rw [mul_sub]; apply ext <;> (simp; omega)
        rw [hsub]; exact dvd_sub (dvd_sub hlam5_desc hb1_5) (dvd_mul_of_dvd_right hb4_5 eps1)
      have h2 := dvd_mul_of_dvd_right h1 (ofInt inv4)
      have hlam5_25 : Dvd (lam ^ 5) (ofInt 25) := by
        refine ⟨u5 * u5 * lam ^ 3, ?_⟩
        have h25 : ofInt 25 = ofInt 5 * ofInt 5 := rfl
        rw [h25, ofInt_five_eq_u5_lam4]
        have h8 : lam ^ 4 * lam ^ 4 = lam ^ 5 * lam ^ 3 := by rw [← pow_add, ← pow_add]
        rw [mul_assoc, ← mul_assoc (lam ^ 4) u5, mul_comm (lam ^ 4) u5, mul_assoc u5 (lam ^ 4), h8]
        rw [← mul_assoc u5, ← mul_assoc (u5 * u5), mul_comm (u5 * u5) (lam ^ 5), mul_assoc]
      have h3 : Dvd (lam ^ 5) (eps1 * (ofInt (inv4 * r4 ^ 5) - 1)) := by
        have : ofInt (inv4 * r4 ^ 5) - 1 = ofInt 25 * ofInt ((inv4 * r4 ^ 5 - 1) / 25) := by
          rw [ofInt_mul]; change ofInt (inv4 * r4 ^ 5) - ofInt 1 = _; rw [← ofInt_sub]; congr 1; omega
        rw [this]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hlam5_25 _) eps1
      have hcomb : eps1 - ofInt (-(inv4 * r1 ^ 5)) =
          ofInt inv4 * (ofInt (r1 ^ 5) + eps1 * ofInt (r4 ^ 5)) - eps1 * (ofInt (inv4 * r4 ^ 5) - 1) := by
        rw [left_distrib, ofInt_mul, mul_comm (ofInt inv4) (eps1 * ofInt (r4 ^ 5)), mul_assoc eps1,
            mul_comm (ofInt (r4 ^ 5)) (ofInt inv4), ofInt_mul, mul_sub, mul_one, ofInt_neg]
        apply ext <;> (simp; omega)
      rw [hcomb]; exact dvd_sub h2 h3
    rcases heps1_cong with ⟨c, hc⟩
    rcases kummer_unit_is_fifth_power heps1_norm hc with ⟨v, hv_norm, hv_eq⟩
    have hdesc_final : b1 ^ 5 + (v * b4) ^ 5 = eps2 * (lam ^ (5 * (m - 1)) * b0 ^ 5) := by
      rw [mul_pow, ← hv_eq]; exact hdesc_eq
    have hcop_final : IsCoprime b1 (v * b4) := by
      rcases (isUnit_iff_norm_eq_one v).mpr hv_norm with ⟨vi, hvi⟩
      rcases hcop_b14 with ⟨s, t, hst⟩
      exact ⟨s, t * vi, by rw [mul_assoc, ← mul_assoc vi, mul_comm vi, hvi, one_mul, hst]⟩
    have hvb4_nl : ¬ Dvd lam (v * b4) := fun h => by
      cases irreducible_dvd_mul lam_irreducible h with
      | inl h1 =>
        rcases h1 with ⟨q, hq⟩
        have : norm v = 5 * norm q := by rw [hq, norm_mul_z5, lam_norm]
        omega
      | inr h2 => exact hb4_nl h2
    -- Apply well-founded induction at `m - 1 < m`!
    exact flt_five_case2_descent (m - 1) (by omega) b1 (v * b4) b0 eps2
      heps2_norm hcop_final hb1_nl hvb4_nl hb0_nl hdesc_final
termination_by m => m

/-- Helper: extract the exact `lam`-adic valuation `k` of a nonzero `a : Zeta5`. -/
private theorem extract_lam_val_aux : ∀ (M : Nat) (a : Zeta5), norm a ≤ M → a ≠ 0 →
    ∃ (k : Nat) (a' : Zeta5), ¬ Dvd lam a' ∧ a = lam ^ k * a'
  | 0, a, hM, ha0 => absurd ((norm_eq_zero a).mp (Nat.eq_zero_of_le_zero hM)) ha0
  | M + 1, a, hM, ha0 => by
    by_cases hl : Dvd lam a
    · rcases hl with ⟨b, hb⟩
      have hb_ne : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hb; exact ha0 hb
      have hnb_lt : norm b < norm a := by
        have hm : norm a = 5 * norm b := by rw [hb, norm_mul_z5, lam_norm]
        have hnb_pos : norm b ≥ 1 := by
          have : norm b ≠ 0 := fun h0 => hb_ne ((norm_eq_zero b).mp h0)
          omega
        omega
      rcases extract_lam_val_aux M b (by omega) hb_ne with ⟨k, a', hnl, hba⟩
      exact ⟨k + 1, a', hnl, by rw [hb, hba, pow_succ, mul_comm (lam ^ k) lam, mul_assoc]⟩
    · exact ⟨0, a, hl, by rw [pow_zero, one_mul]⟩

private theorem extract_lam_val {a : Zeta5} (ha : a ≠ 0) :
    ∃ (k : Nat) (a' : Zeta5), ¬ Dvd lam a' ∧ a = lam ^ k * a' :=
  extract_lam_val_aux (norm a) a (Nat.le_refl _) ha

/-- **Theorem (Kummer 1847, ZERO CUSTOM AXIOMS)**:
    Fermat's Last Theorem for exponent `n = 5` holds unconditionally over `Z[zeta_5]` (and `Q(zeta_5)^×`):
    `∀ x y z : Zeta5, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 5 + y ^ 5 ≠ z ^ 5`! -/
theorem flt_five_zeta5 (x y z : Zeta5) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  intro heq
  rcases reduce_coprime_flt (by omega : 5 ≥ 1) hx hy hz heq with
    ⟨a, b, c, ha, hb, hc, hab, hbc, hca, habc⟩
  -- Rewrite symmetrically as `a^5 + b^5 + w^5 = 0` with `w = -c`:
  let w := -c
  have hw : w ≠ 0 := fun h0 => hc (by have := congrArg (- ·) h0; rw [neg_neg, neg_zero] at this; exact this)
  have hsum0 : a ^ 5 + b ^ 5 + w ^ 5 = 0 := by
    have hwp : (w ^ 5 : Zeta5) = -(c ^ 5) := neg_pow_odd c 2
    rw [hwp, habc, add_neg_cancel]
  have hbw : IsCoprime b w := by
    rcases hbc with ⟨s, t, hst⟩
    exact ⟨s, -t, by simp only [w]; rw [mul_neg, neg_mul, neg_neg, hst]⟩
  have hwa : IsCoprime w a := by
    rcases hca with ⟨s, t, hst⟩
    exact ⟨-s, t, by simp only [w]; rw [mul_neg, neg_mul, neg_neg, hst]⟩
  -- Helper: if `lam ∣ t3` in `t1^5 + t2^5 + t3^5 = 0` (coprime), Case II descent gives `False`!
  have kill_div : ∀ t1 t2 t3 : Zeta5, t3 ≠ 0 → IsCoprime t1 t2 → IsCoprime t2 t3 → IsCoprime t3 t1 →
      Dvd lam t3 → t1 ^ 5 + t2 ^ 5 + t3 ^ 5 = 0 → False := by
    intro t1 t2 t3 ht3 h12 h23 h31 hl3 h0
    have hl1 : ¬ Dvd lam t1 := fun h => by
      rcases h31 with ⟨s, t, hst⟩
      have hd1 : Dvd lam 1 := by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hl3 s) (dvd_mul_of_dvd_right h t)
      rcases hd1 with ⟨q, hq⟩
      have : 1 = 5 * norm q := by have := congrArg norm hq; rw [norm_mul_z5, lam_norm] at this; exact this
      omega
    have hl2 : ¬ Dvd lam t2 := fun h => by
      rcases h23 with ⟨s, t, hst⟩
      have hd1 : Dvd lam 1 := by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right h s) (dvd_mul_of_dvd_right hl3 t)
      rcases hd1 with ⟨q, hq⟩
      have : 1 = 5 * norm q := by have := congrArg norm hq; rw [norm_mul_z5, lam_norm] at this; exact this
      omega
    rcases extract_lam_val ht3 with ⟨m, t3', ht3'_nl, ht3_eq⟩
    have hm1 : m ≥ 1 := by
      by_cases hm0 : m = 0
      · rw [hm0, pow_zero, one_mul] at ht3_eq; rw [ht3_eq] at hl3; exact absurd hl3 ht3'_nl
      · omega
    have heq' : t1 ^ 5 + t2 ^ 5 = (-1 : Zeta5) * (lam ^ (5 * m) * t3' ^ 5) := by
      have h1 : (t1 ^ 5 + t2 ^ 5 : Zeta5) = -(t3 ^ 5) :=
        eq_of_sub_eq_zero (by rw [sub_eq_add_neg, neg_neg]; exact h0)
      rw [h1, ht3_eq, mul_pow, ← npow_mul, Nat.mul_comm m 5, neg_mul, one_mul]
    exact flt_five_case2_descent m hm1 t1 t2 t3' (-1) rfl h12 hl1 hl2 ht3'_nl heq'
  by_cases hla : Dvd lam a
  · exact kill_div b w a ha hbw hwa hab hla (by
      rw [← hsum0]; apply ext <;> (simp; try omega))
  · by_cases hlb : Dvd lam b
    · exact kill_div w a b hb hwa hab hbw hlb (by
        rw [← hsum0]; apply ext <;> (simp; try omega))
    · by_cases hlw : Dvd lam w
      · exact kill_div a b w hw hab hbw hwa hlw hsum0
      · exact flt_five_case1 hla hlb hlw hsum0

end Zeta5
end UniversalFLT
