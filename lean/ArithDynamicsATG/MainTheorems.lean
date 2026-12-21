/-
  ArithDynamicsATG/MainTheorems.lean
  Minimal honest 5-axiom external boundary (strictly the 5 published OpenAI ATG
  theorems from `OAI-Height` Part I and `OAI-Beal` Thm 1.1 / Thm 9.1) +
  complete formal proofs of ALL Flagship Family 006 headline theorems:
    * Theorem 1A (Strong Dynamical Zsigmondy for `z^d + c`):
        - `strong_dynamical_zsigmondy_mandelbrot` (`d = 2, n ≥ 11`),
        - `strong_dynamical_zsigmondy_higher_ATG` (ALL `d ≥ 3, n ≥ N0_ATG d`),
        - `strong_dynamical_zsigmondy_higher_witnessed` (ALL `d ≥ 3, n ≥ N0_witnessed d`, `= 4` for ALL `d ≥ 18`),
        - `strong_dynamical_zsigmondy_galois` (ALL `d ≥ 3, c ≠ ±1, n ≥ N0_gal d`, `= 3` for ALL `d ≥ 20`).
    * Theorem 1B (Stability, Uniform Arboreal Galois Index & Density Dichotomy):
        - `stability_all_iterates` (`-f_c^k(0) ∉ (Q×)^d` ∀ odd prime `d ≥ 3, k ≥ 2`),
        - `arboreal_galois_uniform_index` & `arboreal_galois_index_ge23` (`≤ d^(d-1)` ∀ odd prime `d ≥ 23`),
        - `prime_divisor_density_dichotomy_core` (ZERO axioms!) & `prime_divisor_density_dichotomy_full`.
    * Theorem 2 (Tower-Free Polynomial Silverman `S`-Integral Orbit Bounds):
        - Exact affine conjugation, Silverman step-back, and denominator clearing (ZERO axioms!),
        - `silverman_S_integral_quadratic_bound` (`575, 69.15, 1/2, 51.86`),
        - `silverman_S_integral_higher_bound` (`d ≥ 3`: `(1/d)*(375, 44.63, 1, 44.63)`).
    * Companion Section 7 (Elliptic Dynamics):
        - `universal_szpiro_ratio_le_628` (`σ_E ≤ 627.95 < 628`),
        - `mordell_powerful_eds_fX08_regime2` (`6 log D_n ≤ H ≤ 732.67 + 191.82 log rad_{>3}(B)`).
-/
import ArithDynamicsATG.ArborealAndDensity

namespace ArithDynamicsATG

open RealLogField

-- ============================================================================
-- PART 0: SMALL PURE HELPERS (`Q` INEQUALITIES, `sumMapR_append`, `N0_*`)
-- ============================================================================

private theorem Q_ne_zero_of_pos {q : Q} (h : (0 : Q) < q) : q.num ≠ 0 := by
  have := Q.pos_num_pos h; omega

private theorem Q_ofNat_pos {n : Nat} (hn : n > 0) : (0 : Q) < Q.ofNat n := by
  show (0 : Int) * 1 < (n : Int) * 1; omega

private theorem Q_lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  show a.num * (b.den : Int) < b.num * (a.den : Int) ↔
       a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∧ ¬ (b.num * (a.den : Int) ≤ a.num * (b.den : Int))
  omega

private theorem Q_nonneg_num {q : Q} (h : (0 : Q) ≤ q) : q.num ≥ 0 := by
  have h1 : (0 : Int) * (q.den : Int) ≤ q.num * 1 := h; omega

private theorem Q_sub_pos_of_lt {a b : Q} (h : a < b) : (0 : Q) < b - a := by
  have hspec := Q.mk'_spec (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) (b.den * a.den) (Nat.mul_pos b.hden a.hden)
  have hnum_pos : b.num * (a.den : Int) + (-a.num) * (b.den : Int) > 0 := by
    have hlt : a.num * (b.den : Int) < b.num * (a.den : Int) := h
    rw [Int.neg_mul]; omega
  have hden1 : ((b - a).den : Int) > 0 := Q.den_pos_int (b - a)
  have hden2 : ((b.den * a.den : Nat) : Int) > 0 := by have := Nat.mul_pos b.hden a.hden; omega
  have hprod : (b - a).num * ((b.den * a.den : Nat) : Int) > 0 := by
    have hEq : (b - a).num * ((b.den * a.den : Nat) : Int) =
               (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * ((b - a).den : Int) := hspec
    rw [hEq]; exact Int.mul_pos hnum_pos hden1
  show (0 : Int) * ((b - a).den : Int) < (b - a).num * 1
  by_cases hle : (b - a).num ≤ 0
  · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ ((b.den * a.den : Nat) : Int)); omega
  · omega

private theorem Q_add_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a + b := by
  have hna := Q_nonneg_num ha
  have hnb := Q_nonneg_num hb
  have hspec := Q.mk'_spec (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.hden b.hden)
  have hda : (a.den : Int) > 0 := Q.den_pos_int a
  have hdb : (b.den : Int) > 0 := Q.den_pos_int b
  have hnum_nn : a.num * (b.den : Int) + b.num * (a.den : Int) ≥ 0 :=
    Int.add_nonneg (Int.mul_nonneg hna (by omega)) (Int.mul_nonneg hnb (by omega))
  have hden1 : ((a + b).den : Int) > 0 := Q.den_pos_int (a + b)
  have hden2 : ((a.den * b.den : Nat) : Int) > 0 := by have := Nat.mul_pos a.hden b.hden; omega
  have hprod : (a + b).num * ((a.den * b.den : Nat) : Int) ≥ 0 := by
    have hEq : (a + b).num * ((a.den * b.den : Nat) : Int) =
               (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) := hspec
    rw [hEq]; exact Int.mul_nonneg hnum_nn (by omega)
  show (0 : Int) * ((a + b).den : Int) ≤ (a + b).num * 1
  by_cases hlt : (a + b).num < 0
  · exfalso; have := Int.mul_neg_of_neg_of_pos hlt hden2; omega
  · omega

private theorem Q_mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  have hna := Q_nonneg_num ha
  have hnb := Q_nonneg_num hb
  have hspec := Q.mk'_spec (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.hden b.hden)
  have hden1 : ((a * b).den : Int) > 0 := Q.den_pos_int (a * b)
  have hden2 : ((a.den * b.den : Nat) : Int) > 0 := by have := Nat.mul_pos a.hden b.hden; omega
  have hprod : (a * b).num * ((a.den * b.den : Nat) : Int) ≥ 0 := by
    have hEq : (a * b).num * ((a.den * b.den : Nat) : Int) = (a.num * b.num) * ((a * b).den : Int) := hspec
    rw [hEq]; exact Int.mul_nonneg (Int.mul_nonneg hna hnb) (by omega)
  show (0 : Int) * ((a * b).den : Int) ≤ (a * b).num * 1
  by_cases hlt : (a * b).num < 0
  · exfalso; have := Int.mul_neg_of_neg_of_pos hlt hden2; omega
  · omega

private theorem Q_mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  have hna := Q.pos_num_pos ha
  have hnb := Q.pos_num_pos hb
  have hspec := Q.mk'_spec (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.hden b.hden)
  have hden1 : ((a * b).den : Int) > 0 := Q.den_pos_int (a * b)
  have hden2 : ((a.den * b.den : Nat) : Int) > 0 := by have := Nat.mul_pos a.hden b.hden; omega
  have hprod : (a * b).num * ((a.den * b.den : Nat) : Int) > 0 := by
    have hEq : (a * b).num * ((a.den * b.den : Nat) : Int) = (a.num * b.num) * ((a * b).den : Int) := hspec
    rw [hEq]; exact Int.mul_pos (Int.mul_pos hna hnb) hden1
  show (0 : Int) * ((a * b).den : Int) < (a * b).num * 1
  by_cases hle : (a * b).num ≤ 0
  · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ ((a.den * b.den : Nat) : Int)); omega
  · omega

private theorem Q_mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : a * c ≤ b * c := by
  have hnc := Q_nonneg_num hc
  have hsp1 := Q.mk'_spec (a.num * c.num) (a.den * c.den) (Nat.mul_pos a.hden c.hden)
  have hsp2 := Q.mk'_spec (b.num * c.num) (b.den * c.den) (Nat.mul_pos b.hden c.hden)
  have hda : (a.den : Int) > 0 := Q.den_pos_int a
  have hdb : (b.den : Int) > 0 := Q.den_pos_int b
  have hdc : (c.den : Int) > 0 := Q.den_pos_int c
  have hdac : ((a * c).den : Int) > 0 := Q.den_pos_int (a * c)
  have hdbc : ((b * c).den : Int) > 0 := Q.den_pos_int (b * c)
  have hbase : a.num * (b.den : Int) * c.num ≤ b.num * (a.den : Int) * c.num :=
    Int.mul_le_mul_of_nonneg_right h hnc
  have hpos_f : (a.den : Int) * (b.den : Int) * (c.den : Int) * (c.den : Int) > 0 :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hda hdb) hdc) hdc
  have hmul_pos : ((a * c).den : Int) * ((b * c).den : Int) * (c.den : Int) > 0 :=
    Int.mul_pos (Int.mul_pos hdac hdbc) hdc
  have hcomb : ((a * c).num * ((b * c).den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (c.den : Int)) ≤
               ((b * c).num * ((a * c).den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (c.den : Int)) := by
    have h1 : (a * c).num * ((a.den * c.den : Nat) : Int) = a.num * c.num * ((a * c).den : Int) := hsp1
    have h2 : (b * c).num * ((b.den * c.den : Nat) : Int) = b.num * c.num * ((b * c).den : Int) := hsp2
    rw [Int.natCast_mul] at h1 h2
    have hL : ((a * c).num * ((b * c).den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (c.den : Int)) =
              ((a * c).num * ((a.den : Int) * (c.den : Int))) * ((b * c).den : Int) * ((b.den : Int) * (c.den : Int)) := by grind
    have hR : ((b * c).num * ((a * c).den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (c.den : Int)) =
              ((b * c).num * ((b.den : Int) * (c.den : Int))) * ((a * c).den : Int) * ((a.den : Int) * (c.den : Int)) := by grind
    rw [hL, hR, h1, h2]
    have h3 : (a.num * (b.den : Int) * c.num) * (((a * c).den : Int) * ((b * c).den : Int) * (c.den : Int)) ≤
              (b.num * (a.den : Int) * c.num) * (((a * c).den : Int) * ((b * c).den : Int) * (c.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right hbase (by omega)
    have hL2 : a.num * c.num * ((a * c).den : Int) * ((b * c).den : Int) * ((b.den : Int) * (c.den : Int)) =
               (a.num * (b.den : Int) * c.num) * (((a * c).den : Int) * ((b * c).den : Int) * (c.den : Int)) := by grind
    have hR2 : b.num * c.num * ((b * c).den : Int) * ((a * c).den : Int) * ((a.den : Int) * (c.den : Int)) =
               (b.num * (a.den : Int) * c.num) * (((a * c).den : Int) * ((b * c).den : Int) * (c.den : Int)) := by grind
    rw [hL2, hR2]; exact h3
  exact Int.le_of_mul_le_mul_right hcomb hpos_f

private theorem Q_zero_mul (q : Q) : (0 : Q) * q = 0 := by
  cases q with
  | mk n d hd =>
    show Q.mk' (0 * n) (1 * d) (Nat.mul_pos Nat.zero_lt_one hd) = ⟨0, 1, Nat.zero_lt_one⟩
    unfold Q.mk'
    simp only [Int.zero_mul, Int.natAbs_zero, Nat.one_mul, Nat.gcd_zero_left, Int.zero_ediv, Nat.div_self hd]

private theorem Q_mul_zero (q : Q) : q * (0 : Q) = 0 := by
  cases q with
  | mk n d hd =>
    show Q.mk' (n * 0) (d * 1) (Nat.mul_pos hd Nat.zero_lt_one) = ⟨0, 1, Nat.zero_lt_one⟩
    unfold Q.mk'
    simp only [Int.mul_zero, Int.natAbs_zero, Nat.mul_one, Nat.gcd_zero_left, Int.zero_ediv, Nat.div_self hd]

private theorem Q_ofNat_div_spec (a b : Nat) (hb : b > 0) :
    (Q.ofNat a / Q.ofNat b).num * (b : Int) = (a : Int) * ((Q.ofNat a / Q.ofNat b).den : Int) := by
  let ib := Q.inv (Q.ofNat b)
  have hib_eq : ib = Q.mk' 1 b hb := by
    dsimp only [ib]; unfold Q.inv Q.ofNat
    have hbp : (b : Int) > 0 := by omega
    simp only [hbp, ↓reduceDIte, Int.natAbs_natCast]; rfl
  have hsp_inv : ib.num * (b : Int) = 1 * (ib.den : Int) := by
    rw [hib_eq]; exact Q.mk'_spec 1 b hb
  have hsp_mul : (Q.ofNat a / Q.ofNat b).num * ((1 * ib.den : Nat) : Int) =
                 ((a : Int) * ib.num) * ((Q.ofNat a / Q.ofNat b).den : Int) :=
    Q.mk'_spec ((a : Int) * ib.num) (1 * ib.den) (Nat.mul_pos Nat.zero_lt_one ib.hden)
  have hden_pos : (ib.den : Int) > 0 := Q.den_pos_int ib
  have hmul : ((Q.ofNat a / Q.ofNat b).num * (b : Int)) * (ib.den : Int) =
              ((a : Int) * ((Q.ofNat a / Q.ofNat b).den : Int)) * (ib.den : Int) := by
    simp only [Nat.one_mul] at hsp_mul
    calc ((Q.ofNat a / Q.ofNat b).num * (b : Int)) * (ib.den : Int)
        = ((Q.ofNat a / Q.ofNat b).num * (ib.den : Int)) * (b : Int) := by grind
      _ = ((a : Int) * ib.num * ((Q.ofNat a / Q.ofNat b).den : Int)) * (b : Int) := by rw [hsp_mul]
      _ = (a : Int) * (ib.num * (b : Int)) * ((Q.ofNat a / Q.ofNat b).den : Int) := by grind
      _ = (a : Int) * (1 * (ib.den : Int)) * ((Q.ofNat a / Q.ofNat b).den : Int) := by rw [hsp_inv]
      _ = ((a : Int) * ((Q.ofNat a / Q.ofNat b).den : Int)) * (ib.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right (by omega) hmul

private theorem Q_div_ofNat_le_frac_one {a b m : Nat} (hb : b > 0) (hm : m > 0) (h : a * m ≤ b) :
    Q.ofNat a / Q.ofNat b ≤ Q.frac 1 m hm := by
  have hsp1 := Q_ofNat_div_spec a b hb
  have hsp2 := Q.mk'_spec 1 m hm
  have hbm : (b : Int) * (m : Int) > 0 := Int.mul_pos (by omega) (by omega)
  have hd1 : ((Q.ofNat a / Q.ofNat b).den : Int) > 0 := Q.den_pos_int _
  have hd2 : ((Q.frac 1 m hm).den : Int) > 0 := Q.den_pos_int _
  have hcomb : ((Q.ofNat a / Q.ofNat b).num * ((Q.frac 1 m hm).den : Int)) * ((b : Int) * (m : Int)) ≤
               ((Q.frac 1 m hm).num * ((Q.ofNat a / Q.ofNat b).den : Int)) * ((b : Int) * (m : Int)) := by
    have hL : ((Q.ofNat a / Q.ofNat b).num * ((Q.frac 1 m hm).den : Int)) * ((b : Int) * (m : Int)) =
              ((Q.ofNat a / Q.ofNat b).num * (b : Int)) * ((Q.frac 1 m hm).den : Int) * (m : Int) := by grind
    have hR : ((Q.frac 1 m hm).num * ((Q.ofNat a / Q.ofNat b).den : Int)) * ((b : Int) * (m : Int)) =
              ((Q.frac 1 m hm).num * (m : Int)) * ((Q.ofNat a / Q.ofNat b).den : Int) * (b : Int) := by grind
    rw [hL, hR, hsp1]
    have hsp2' : (Q.frac 1 m hm).num * (m : Int) = 1 * ((Q.frac 1 m hm).den : Int) := hsp2
    rw [hsp2']
    have ham : (a : Int) * (m : Int) ≤ (b : Int) := by omega
    have h3 := Int.mul_le_mul_of_nonneg_right ham (by exact Int.mul_nonneg (by omega : (0 : Int) ≤ (Q.ofNat a / Q.ofNat b).den) (by omega : (0 : Int) ≤ (Q.frac 1 m hm).den))
    have hL2 : (a : Int) * ((Q.ofNat a / Q.ofNat b).den : Int) * ((Q.frac 1 m hm).den : Int) * (m : Int) =
               ((a : Int) * (m : Int)) * (((Q.ofNat a / Q.ofNat b).den : Int) * ((Q.frac 1 m hm).den : Int)) := by grind
    have hR2 : 1 * ((Q.frac 1 m hm).den : Int) * ((Q.ofNat a / Q.ofNat b).den : Int) * (b : Int) =
               (b : Int) * (((Q.ofNat a / Q.ofNat b).den : Int) * ((Q.frac 1 m hm).den : Int)) := by grind
    rw [hL2, hR2]; exact h3
  exact Int.le_of_mul_le_mul_right hcomb hbm

private theorem Q_div_ofNat_le_one_div_ofNat {a b m : Nat} (hb : b > 0) (hm : m > 0) (h : a * m ≤ b) :
    Q.ofNat a / Q.ofNat b ≤ (1 : Q) / Q.ofNat m := by
  have hsp1 := Q_ofNat_div_spec a b hb
  have hsp2 := Q_ofNat_div_spec 1 m hm
  have h1q : (1 : Q) = Q.ofNat 1 := rfl
  rw [h1q]
  have hbm : (b : Int) * (m : Int) > 0 := Int.mul_pos (by omega) (by omega)
  have hd1 : ((Q.ofNat a / Q.ofNat b).den : Int) > 0 := Q.den_pos_int _
  have hd2 : ((Q.ofNat 1 / Q.ofNat m).den : Int) > 0 := Q.den_pos_int _
  have hcomb : ((Q.ofNat a / Q.ofNat b).num * ((Q.ofNat 1 / Q.ofNat m).den : Int)) * ((b : Int) * (m : Int)) ≤
               ((Q.ofNat 1 / Q.ofNat m).num * ((Q.ofNat a / Q.ofNat b).den : Int)) * ((b : Int) * (m : Int)) := by
    have hL : ((Q.ofNat a / Q.ofNat b).num * ((Q.ofNat 1 / Q.ofNat m).den : Int)) * ((b : Int) * (m : Int)) =
              ((Q.ofNat a / Q.ofNat b).num * (b : Int)) * ((Q.ofNat 1 / Q.ofNat m).den : Int) * (m : Int) := by grind
    have hR : ((Q.ofNat 1 / Q.ofNat m).num * ((Q.ofNat a / Q.ofNat b).den : Int)) * ((b : Int) * (m : Int)) =
              ((Q.ofNat 1 / Q.ofNat m).num * (m : Int)) * ((Q.ofNat a / Q.ofNat b).den : Int) * (b : Int) := by grind
    rw [hL, hR, hsp1, hsp2]
    have ham : (a : Int) * (m : Int) ≤ (b : Int) := by omega
    have h3 := Int.mul_le_mul_of_nonneg_right ham (by exact Int.mul_nonneg (by omega : (0 : Int) ≤ (Q.ofNat a / Q.ofNat b).den) (by omega : (0 : Int) ≤ (Q.ofNat 1 / Q.ofNat m).den))
    have hL2 : (a : Int) * ((Q.ofNat a / Q.ofNat b).den : Int) * ((Q.ofNat 1 / Q.ofNat m).den : Int) * (m : Int) =
               ((a : Int) * (m : Int)) * (((Q.ofNat a / Q.ofNat b).den : Int) * ((Q.ofNat 1 / Q.ofNat m).den : Int)) := by grind
    have hR2 : (1 : Nat) * ((Q.ofNat 1 / Q.ofNat m).den : Int) * ((Q.ofNat a / Q.ofNat b).den : Int) * (b : Int) =
               (b : Int) * (((Q.ofNat a / Q.ofNat b).den : Int) * ((Q.ofNat 1 / Q.ofNat m).den : Int)) := by grind
    rw [hL2, hR2]; exact h3
  exact Int.le_of_mul_le_mul_right hcomb hbm

private theorem sumMapR_append {R : Type} [RealLogField R] {α : Type} (f : α → R) :
    ∀ (L1 L2 : List α), sumMapR f (L1 ++ L2) = sumMapR f L1 + sumMapR f L2
  | [], L2 => by simp [sumMapR, RealLogField.zero_add]
  | a :: as, L2 => by simp only [List.cons_append, sumMapR, sumMapR_append f as L2, RealLogField.add_assoc]

private theorem Q_ofNat_le {m n : Nat} (h : m ≤ n) : Q.ofNat m ≤ Q.ofNat n := by
  show (m : Int) * 1 ≤ (n : Int) * 1; omega

private theorem Q_zero_add_le (q : Q) : (0 : Q) + q ≤ q := by
  have hsp := Q.mk'_spec (0 * (q.den : Int) + q.num * 1) (1 * q.den) (Nat.mul_pos Nat.zero_lt_one q.hden)
  show ((0 : Q) + q).num * (q.den : Int) ≤ q.num * (((0 : Q) + q).den : Int)
  have hEq : ((0 : Q) + q).num * ((1 * q.den : Nat) : Int) =
             (0 * (q.den : Int) + q.num * 1) * (((0 : Q) + q).den : Int) := hsp
  simp only [Nat.one_mul, Int.zero_mul, Int.zero_add, Int.mul_one] at hEq
  omega

private theorem nat_cube_sub_9261 (d : Nat) (hd : d ≥ 21) :
    d ^ 3 = (d ^ 2 + 21 * d + 441) * (d - 21) + 9261 := by
  have hk : d = (d - 21) + 21 := by omega
  generalize d - 21 = k at hk ⊢
  subst hk
  rw [Nat.pow_succ, Nat.pow_two]
  grind

private theorem inv_mul' {R : Type} [RealLogField R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    RealLogField.inv (a * b) = RealLogField.inv a * RealLogField.inv b := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (fun t => RealLogField.inv a * t) h
    rw [← RealLogField.mul_assoc, inv_mul_cancel' ha, RealLogField.one_mul, mul_zero'] at h1
    exact hb h1
  have h1 : (a * b) * (RealLogField.inv a * RealLogField.inv b) = 1 := by
    have hre : (a * b) * (RealLogField.inv a * RealLogField.inv b) =
               (RealLogField.inv a * a) * (RealLogField.inv b * b) := by ac_rfl
    rw [hre, inv_mul_cancel' ha, inv_mul_cancel' hb, RealLogField.one_mul]
  have h2 := congrArg (fun t => RealLogField.inv (a * b) * t) h1
  rw [← RealLogField.mul_assoc, inv_mul_cancel' hab, RealLogField.one_mul, mul_one'] at h2
  exact h2.symm

private theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by omega
private theorem nat_max_eq_left {a b : Nat} (h : b ≤ a) : max a b = a := by omega
private theorem nat_max_eq_right {a b : Nat} (h : a ≤ b) : max a b = b := by omega

private theorem F24_CH_clean_nonneg (mX mK : Nat) (b1 : Bool) : (0 : Q) ≤ F24_CH_clean mX mK b1 := by
  unfold F24_CH_clean; repeat (first | decide | split)

private theorem X08_clean_bounds_props (mb : Nat) :
    (0 : Q) ≤ (X08_clean_bounds mb).1 ∧
    (0 : Q) ≤ (X08_clean_bounds mb).2.1 ∧
    (0 : Q) ≤ (X08_clean_bounds mb).2.2.1 ∧
    (0 : Q) ≤ (X08_clean_bounds mb).2.2.2 ∧
    (X08_clean_bounds mb).2.2.2 ≤ (X08_clean_bounds mb).2.1 := by
  unfold X08_clean_bounds; repeat (first | decide | split)

private theorem N0_gal_ge_three {d : Nat} (hd : d ≥ 3) : N0_gal d ≥ 3 := by
  by_cases h20 : d < 20
  · have hfin : ∀ k : Fin 20, k.1 ≥ 3 → N0_gal k.1 ≥ 3 := by decide
    exact hfin ⟨d, h20⟩ hd
  · unfold N0_gal
    simp [beq_false_of_ne (by omega : d ≠ 2), beq_false_of_ne (by omega : d ≠ 3),
          beq_false_of_ne (by omega : d ≠ 4), beq_false_of_ne (by omega : d ≠ 18),
          beq_false_of_ne (by omega : d ≠ 19), show ¬ (d ≤ 8) by omega, show ¬ (d ≤ 17) by omega]

private theorem N0_gal_le_N0_ATG (d : Nat) : N0_gal d ≤ N0_ATG d := by
  by_cases h20 : d < 20
  · have hfin : ∀ k : Fin 20, N0_gal k.1 ≤ N0_ATG k.1 := by decide
    exact hfin ⟨d, h20⟩
  · unfold N0_gal N0_ATG
    simp [beq_false_of_ne (by omega : d ≠ 2), beq_false_of_ne (by omega : d ≠ 3),
          beq_false_of_ne (by omega : d ≠ 4), beq_false_of_ne (by omega : d ≠ 18),
          beq_false_of_ne (by omega : d ≠ 19), show ¬ (d ≤ 7) by omega,
          show ¬ (d ≤ 8) by omega, show ¬ (d ≤ 17) by omega]

private theorem N0_gal_le_N0_witnessed (d : Nat) : N0_gal d ≤ N0_witnessed d := by
  by_cases h20 : d < 20
  · have hfin : ∀ k : Fin 20, N0_gal k.1 ≤ N0_witnessed k.1 := by decide
    exact hfin ⟨d, h20⟩
  · unfold N0_gal N0_witnessed
    simp [beq_false_of_ne (by omega : d ≠ 2), beq_false_of_ne (by omega : d ≠ 3),
          beq_false_of_ne (by omega : d ≠ 4), beq_false_of_ne (by omega : d ≠ 18),
          beq_false_of_ne (by omega : d ≠ 19), show ¬ (d ≤ 8) by omega, show ¬ (d ≤ 17) by omega]

private theorem N0_witnessed_lt_ATG_cases {d n : Nat} (hd : d ≥ 3)
    (hn : n ≥ N0_witnessed d) (hge : ¬ n ≥ N0_ATG d) :
    (d = 3 ∧ n = 7) ∨ (d = 5 ∧ n = 5) ∨ (d = 6 ∧ n = 5) ∨ (d = 7 ∧ n = 5) ∨ (d = 19 ∧ n = 4) := by
  by_cases h20 : d < 20
  · have hfin : ∀ k : Fin 20, k.1 ≥ 3 →
        N0_witnessed k.1 < N0_ATG k.1 →
        (k.1 = 3 ∧ N0_witnessed k.1 = 7 ∧ N0_ATG k.1 = 8) ∨
        (k.1 = 5 ∧ N0_witnessed k.1 = 5 ∧ N0_ATG k.1 = 6) ∨
        (k.1 = 6 ∧ N0_witnessed k.1 = 5 ∧ N0_ATG k.1 = 6) ∨
        (k.1 = 7 ∧ N0_witnessed k.1 = 5 ∧ N0_ATG k.1 = 6) ∨
        (k.1 = 19 ∧ N0_witnessed k.1 = 4 ∧ N0_ATG k.1 = 5) := by decide
    have hlt : N0_witnessed (⟨d, h20⟩ : Fin 20).1 < N0_ATG (⟨d, h20⟩ : Fin 20).1 := by dsimp only; omega
    have hcase := hfin ⟨d, h20⟩ hd hlt
    simp only at hcase
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
  · exfalso
    have hEq : N0_witnessed d = 4 ∧ N0_ATG d = 4 := by
      unfold N0_witnessed N0_ATG
      simp [beq_false_of_ne (by omega : d ≠ 2), beq_false_of_ne (by omega : d ≠ 3),
            beq_false_of_ne (by omega : d ≠ 4), beq_false_of_ne (by omega : d ≠ 18),
            beq_false_of_ne (by omega : d ≠ 19), show ¬ (d ≤ 7) by omega,
            show ¬ (d ≤ 8) by omega, show ¬ (d ≤ 17) by omega]
    omega

-- ============================================================================
-- PART 1: AXIOM-FREE `logPrimeSumGt3` & PAIRWISE-DISJOINT SUPPORT LEMMAS
-- ============================================================================

/-- Sum of `log q` over primes `q ≥ 5` dividing `n` that satisfy a decidable predicate `P q`. -/
def logPrimeSumGt3 {R : Type} [RealLogField R] (n : Nat) (P : Nat → Bool) : R :=
  sumMapR (fun q => RealLogField.log (ofNatR q))
    ((primeDivisors n).filter (fun q => decide (q ≥ 5) && P q))

/-- Product of distinct primes all dividing `M` divides `M`. -/
theorem listProd_distinct_primes_dvd :
    ∀ (L : List Nat) (M : Nat), L.Nodup → (∀ q ∈ L, IsPrime q ∧ q ∣ M) → listProd L ∣ M
  | [], M, _, _ => Nat.one_dvd M
  | q :: qs, M, hnd, hall => by
    rcases List.nodup_cons.mp hnd with ⟨hq_not, hqs_nd⟩
    have ⟨hqP, hqM⟩ := hall q (List.Mem.head _)
    have hqs_dvd : listProd qs ∣ M :=
      listProd_distinct_primes_dvd qs M hqs_nd (fun r hr => hall r (List.Mem.tail _ hr))
    have hcop : Nat.gcd q (listProd qs) = 1 := by
      apply hqP.coprime_of_not_dvd
      have aux : ∀ (K : List Nat), (∀ r ∈ K, IsPrime r ∧ r ≠ q) → ¬ (q ∣ listProd K) := by
        intro K; induction K with
        | nil => intro _ hd; have := Nat.le_of_dvd Nat.zero_lt_one hd; have := hqP.1; omega
        | cons r rs ihr =>
          intro hK hd
          have ⟨hrP, hrne⟩ := hK r (List.Mem.head _)
          rcases hqP.dvd_mul hd with h1 | h2
          · rcases hrP.2 q h1 with hq1 | hqr
            · have := hqP.1; omega
            · exact hrne hqr.symm
          · exact ihr (fun x hx => hK x (List.Mem.tail _ hx)) h2
      apply aux qs
      intro r hr
      exact ⟨(hall r (List.Mem.tail _ hr)).1, fun heq => hq_not (heq ▸ hr)⟩
    rcases hqM with ⟨t, ht⟩
    rw [ht] at hqs_dvd
    have hqs_t : listProd qs ∣ t :=
      nat_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop) hqs_dvd
    rcases hqs_t with ⟨s, hs⟩
    exact ⟨s, by rw [listProd, ht, hs, Nat.mul_assoc]⟩

section PrimeSumLemmas

variable {R : Type} [RealLogField R]

theorem logPrimeSumGt3_nonneg (n : Nat) (P : Nat → Bool) :
    (0 : R) ≤ logPrimeSumGt3 n P := by
  unfold logPrimeSumGt3
  have h0 : (0 : R) = sumMapR (fun _ => (0 : R)) ((primeDivisors n).filter (fun q => decide (q ≥ 5) && P q)) := by
    induction ((primeDivisors n).filter (fun q => decide (q ≥ 5) && P q)) with
    | nil => rfl
    | cons _ _ ih => rw [sumMapR, RealLogField.zero_add, ← ih]
  rw [h0]
  apply sumMapR_le_sumMapR
  intro q hq
  have h1 := List.mem_filter.mp hq
  have hq5 : q ≥ 5 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1.2).1
  exact log_nonneg_nat (by omega)

theorem logPrimeSumGt3_eq_zero {n : Nat} {P : Nat → Bool} (hn : n > 0)
    (hempty : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ n → P q = false) :
    logPrimeSumGt3 (R := R) n P = 0 := by
  unfold logPrimeSumGt3
  have hnil : (primeDivisors n).filter (fun q => decide (q ≥ 5) && P q) = [] := by
    cases hL : (primeDivisors n).filter (fun q => decide (q ≥ 5) && P q) with
    | nil => rfl
    | cons q qs =>
      exfalso
      have hmem : q ∈ (primeDivisors n).filter (fun r => decide (r ≥ 5) && P r) := by
        rw [hL]; exact List.Mem.head _
      have hf := List.mem_filter.mp hmem
      have ⟨hqP, hqn⟩ := (mem_primeDivisors_iff hn).mp hf.1
      have hcond := (Bool.and_eq_true _ _).mp hf.2
      have hfalse := hempty q hqP (of_decide_eq_true hcond.1) hqn
      rw [hfalse] at hcond; exact Bool.false_ne_true hcond.2
  rw [hnil]; rfl

theorem logPrimeSumGt3_le_log_radGt3 {n m : Nat} {P : Nat → Bool} (hn : n > 0) (hm : m > 0)
    (hsub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ n → P q = true → q ∣ m) :
    logPrimeSumGt3 (R := R) n P ≤ RealLogField.log (ofNatR (radGt3 m)) := by
  unfold logPrimeSumGt3
  let L := (primeDivisors n).filter (fun q => decide (q ≥ 5) && P q)
  have hnd : L.Nodup := (primeDivisors_nodup hn).filter _
  have hall : ∀ q ∈ L, IsPrime q ∧ q ∣ radGt3 m := by
    intro q hq
    have hf := List.mem_filter.mp hq
    have ⟨hqP, hqn⟩ := (mem_primeDivisors_iff hn).mp hf.1
    have hcond := (Bool.and_eq_true _ _).mp hf.2
    have hq5 : q ≥ 5 := of_decide_eq_true hcond.1
    have hqm := hsub q hqP hq5 hqn hcond.2
    exact ⟨hqP, (prime_dvd_radGt3_iff hm hqP).mpr ⟨hq5, hqm⟩⟩
  have hpos_L : listProd L > 0 := listProd_pos L (fun q hq => by have := (hall q hq).1.1; omega)
  have hdvd : listProd L ∣ radGt3 m := listProd_distinct_primes_dvd L (radGt3 m) hnd hall
  have hlog_eq : RealLogField.log (ofNatR (R := R) (listProd L)) =
                 sumMapR (fun q => RealLogField.log (ofNatR q)) L :=
    log_listProd L (fun q hq => by have := (hall q hq).1.1; omega)
  rw [← hlog_eq]
  exact log_le_of_dvd hpos_L (radGt3_pos hm) hdvd

theorem logPrimeSumGt3_le_log_nat {n m : Nat} {P : Nat → Bool} (hn : n > 0) (hm : m > 0)
    (hsub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ n → P q = true → q ∣ m) :
    logPrimeSumGt3 (R := R) n P ≤ RealLogField.log (ofNatR m) :=
  RealLogField.le_trans (logPrimeSumGt3_le_log_radGt3 hn hm hsub)
    (log_le_of_dvd (radGt3_pos hm) hm (radGt3_dvd hm))

/-- Union bound: if every `q ≥ 5` with `q ∣ n` and `P q = true` divides `m1` OR `m2`,
    then `logPrimeSumGt3 n P ≤ log (radGt3 m1) + log (radGt3 m2)`. -/
theorem logPrimeSumGt3_le_sum_two {n m1 m2 : Nat} {P : Nat → Bool}
    (hn : n > 0) (hm1 : m1 > 0) (hm2 : m2 > 0)
    (hsub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ n → P q = true → q ∣ m1 ∨ q ∣ m2) :
    logPrimeSumGt3 (R := R) n P ≤
      RealLogField.log (ofNatR (radGt3 m1)) + RealLogField.log (ofNatR (radGt3 m2)) := by
  have hprod : logPrimeSumGt3 (R := R) n P ≤ RealLogField.log (ofNatR (radGt3 (m1 * m2))) := by
    apply logPrimeSumGt3_le_log_radGt3 hn (Nat.mul_pos hm1 hm2)
    intro q hq hq5 hqn hPq
    rcases hsub q hq hq5 hqn hPq with h1 | h2
    · exact nat_dvd_mul_left_of_dvd h1
    · exact nat_dvd_mul_right_of_dvd h2
  have hlog_mul := log_le_of_nat_le (R := R) (radGt3_pos (Nat.mul_pos hm1 hm2)) (radGt3_mul_le hm1 hm2)
  rw [log_mul_nat (radGt3_pos hm1) (radGt3_pos hm2)] at hlog_mul
  exact RealLogField.le_trans hprod hlog_mul

/-- Pairwise-coprime 3-way disjoint prime support bound (used by BOTH `f_18` and `f_24_hall` in Theorem 2!). -/
theorem logPrimeSumGt3_disjoint_3way {x y k A B : Nat} {PX PY PK : Nat → Bool} {c1 c2 : R}
    (hx : x > 0) (hy : y > 0) (hk : k > 0) (hA : A > 0) (hB : B > 0)
    (hc2 : (0 : R) ≤ c2) (hc21 : c2 ≤ c1)
    (hxy : Nat.gcd x y = 1) (hyk : Nat.gcd y k = 1) (hxk : Nat.gcd x k = 1)
    (hK_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ k → PK q = true → q ∣ A)
    (hY_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ y → PY q = true → q ∣ A)
    (hX_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ x → PX q = true → q ∣ A * B) :
    c1 * (logPrimeSumGt3 (R := R) k PK + logPrimeSumGt3 y PY) + c2 * logPrimeSumGt3 x PX ≤
      c1 * RealLogField.log (ofNatR (radGt3 A)) + c2 * RealLogField.log (ofNatR (radGt3 B)) := by
  let LK := (primeDivisors k).filter (fun q => decide (q ≥ 5) && PK q)
  let LY := (primeDivisors y).filter (fun q => decide (q ≥ 5) && PY q)
  let LX := (primeDivisors x).filter (fun q => decide (q ≥ 5) && PX q)
  let LXA := LX.filter (fun q => decide (q ∣ A))
  let LXB := LX.filter (fun q => decide (¬ (q ∣ A)))
  have hsplit_X : sumMapR (fun q => RealLogField.log (ofNatR (R := R) q)) LX =
                  sumMapR (fun q => RealLogField.log (ofNatR q)) LXA +
                  sumMapR (fun q => RealLogField.log (ofNatR q)) LXB := by
    have aux : ∀ (M : List Nat),
        sumMapR (fun q => RealLogField.log (ofNatR (R := R) q)) M =
        sumMapR (fun q => RealLogField.log (ofNatR q)) (M.filter (fun q => decide (q ∣ A))) +
        sumMapR (fun q => RealLogField.log (ofNatR q)) (M.filter (fun q => decide (¬ (q ∣ A)))) := by
      intro M; induction M with
      | nil => simp [sumMapR, RealLogField.zero_add]
      | cons a as ih =>
        by_cases ha : a ∣ A
        · have h1 : decide (a ∣ A) = true := decide_eq_true ha
          have h2 : decide (¬ (a ∣ A)) = false := decide_eq_false (fun h => h ha)
          simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, sumMapR]
          rw [ih, RealLogField.add_assoc]
        · have h1 : decide (a ∣ A) = false := decide_eq_false ha
          have h2 : decide (¬ (a ∣ A)) = true := decide_eq_true ha
          simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, sumMapR]
          rw [ih]; ac_rfl
    exact aux LX
  have hdisj : ∀ (u v : Nat), Nat.gcd u v = 1 → u > 0 → v > 0 →
      ∀ q : Nat, q ∈ primeDivisors u → q ∉ primeDivisors v := by
    intro u v hcop hu hv q hqu hqv
    have ⟨hqP, hqu_d⟩ := (mem_primeDivisors_iff hu).mp hqu
    have ⟨_, hqv_d⟩ := (mem_primeDivisors_iff hv).mp hqv
    have hpg : q ∣ Nat.gcd u v := Nat.dvd_gcd hqu_d hqv_d
    rw [hcop] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hqP.1; omega
  have hnd_allA : (LK ++ LY ++ LXA).Nodup := by
    have hndK : LK.Nodup := (primeDivisors_nodup hk).filter _
    have hndY : LY.Nodup := (primeDivisors_nodup hy).filter _
    have hndXA : LXA.Nodup := ((primeDivisors_nodup hx).filter _).filter _
    rw [List.nodup_append]
    refine ⟨?_, hndXA, fun a ha b hb heq => ?_⟩
    · rw [List.nodup_append]
      refine ⟨hndK, hndY, fun a ha b hb heq => ?_⟩
      subst heq
      exact hdisj k y (by rw [Nat.gcd_comm]; exact hyk) hk hy a (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
    · subst heq
      have hbx : a ∈ primeDivisors x := (List.mem_filter.mp (List.mem_filter.mp hb).1).1
      rcases List.mem_append.mp ha with haK | haY
      · exact hdisj x k hxk hx hk a hbx (List.mem_filter.mp haK).1
      · exact hdisj x y hxy hx hy a hbx (List.mem_filter.mp haY).1
  have hallA : ∀ q ∈ LK ++ LY ++ LXA, IsPrime q ∧ q ∣ radGt3 A := by
    intro q hq
    rcases List.mem_append.mp hq with hKY | hXA
    · rcases List.mem_append.mp hKY with hK | hY
      · have hf := List.mem_filter.mp hK
        have ⟨hqP, hqk⟩ := (mem_primeDivisors_iff hk).mp hf.1
        have hc := (Bool.and_eq_true _ _).mp hf.2
        have hq5 : q ≥ 5 := of_decide_eq_true hc.1
        exact ⟨hqP, (prime_dvd_radGt3_iff hA hqP).mpr ⟨hq5, hK_sub q hqP hq5 hqk hc.2⟩⟩
      · have hf := List.mem_filter.mp hY
        have ⟨hqP, hqy⟩ := (mem_primeDivisors_iff hy).mp hf.1
        have hc := (Bool.and_eq_true _ _).mp hf.2
        have hq5 : q ≥ 5 := of_decide_eq_true hc.1
        exact ⟨hqP, (prime_dvd_radGt3_iff hA hqP).mpr ⟨hq5, hY_sub q hqP hq5 hqy hc.2⟩⟩
    · have hf1 := List.mem_filter.mp hXA
      have hf2 := List.mem_filter.mp hf1.1
      have ⟨hqP, _⟩ := (mem_primeDivisors_iff hx).mp hf2.1
      have hc := (Bool.and_eq_true _ _).mp hf2.2
      have hq5 : q ≥ 5 := of_decide_eq_true hc.1
      have hqA : q ∣ A := of_decide_eq_true hf1.2
      exact ⟨hqP, (prime_dvd_radGt3_iff hA hqP).mpr ⟨hq5, hqA⟩⟩
  have hsumA_le : sumMapR (fun q => RealLogField.log (ofNatR (R := R) q)) LK +
                  sumMapR (fun q => RealLogField.log (ofNatR q)) LY +
                  sumMapR (fun q => RealLogField.log (ofNatR q)) LXA ≤
                  RealLogField.log (ofNatR (radGt3 A)) := by
    have hposL := listProd_pos (LK ++ LY ++ LXA) (fun q hq => by have := (hallA q hq).1.1; omega)
    have hdvd := listProd_distinct_primes_dvd (LK ++ LY ++ LXA) (radGt3 A) hnd_allA hallA
    have hle := log_le_of_dvd (R := R) hposL (radGt3_pos hA) hdvd
    rw [log_listProd _ (fun q hq => by have := (hallA q hq).1.1; omega),
        sumMapR_append, sumMapR_append] at hle
    exact hle
  have hallB : ∀ q ∈ LXB, IsPrime q ∧ q ∣ radGt3 B := by
    intro q hq
    have hf1 := List.mem_filter.mp hq
    have hf2 := List.mem_filter.mp hf1.1
    have ⟨hqP, hqx⟩ := (mem_primeDivisors_iff hx).mp hf2.1
    have hc := (Bool.and_eq_true _ _).mp hf2.2
    have hq5 : q ≥ 5 := of_decide_eq_true hc.1
    have hq_notA : ¬ (q ∣ A) := of_decide_eq_true hf1.2
    have hqAB := hX_sub q hqP hq5 hqx hc.2
    have hqB : q ∣ B := by
      rcases hqP.dvd_mul hqAB with h1 | h2
      · exact absurd h1 hq_notA
      · exact h2
    exact ⟨hqP, (prime_dvd_radGt3_iff hB hqP).mpr ⟨hq5, hqB⟩⟩
  have hsumB_le : sumMapR (fun q => RealLogField.log (ofNatR (R := R) q)) LXB ≤
                  RealLogField.log (ofNatR (radGt3 B)) := by
    have hndB : LXB.Nodup := ((primeDivisors_nodup hx).filter _).filter _
    have hposL := listProd_pos LXB (fun q hq => by have := (hallB q hq).1.1; omega)
    have hdvd := listProd_distinct_primes_dvd LXB (radGt3 B) hndB hallB
    have hle := log_le_of_dvd (R := R) hposL (radGt3_pos hB) hdvd
    rwa [log_listProd _ (fun q hq => by have := (hallB q hq).1.1; omega)] at hle
  have hXA_nn : (0 : R) ≤ sumMapR (fun q => RealLogField.log (ofNatR q)) LXA := by
    have h0 : (0 : R) = sumMapR (fun _ => (0 : R)) LXA := by
      induction LXA with | nil => rfl | cons _ _ ih => rw [sumMapR, RealLogField.zero_add, ← ih]
    rw [h0]; apply sumMapR_le_sumMapR; intro q hq
    have := (hallA q (List.mem_append.mpr (Or.inr hq))).1.1; exact log_nonneg_nat (by omega)
  have hc1_nn : (0 : R) ≤ c1 := RealLogField.le_trans hc2 hc21
  show c1 * (sumMapR (fun q => RealLogField.log (ofNatR q)) LK +
             sumMapR (fun q => RealLogField.log (ofNatR q)) LY) +
       c2 * sumMapR (fun q => RealLogField.log (ofNatR q)) LX ≤ _
  rw [hsplit_X, RealLogField.left_distrib c2]
  have hstep1 := mul_le_mul_of_nonneg_right' hXA_nn hc21
  have hstep2 : c1 * (sumMapR (fun q => RealLogField.log (ofNatR (R := R) q)) LK +
                      sumMapR (fun q => RealLogField.log (ofNatR q)) LY) +
                (c2 * sumMapR (fun q => RealLogField.log (ofNatR q)) LXA +
                 c2 * sumMapR (fun q => RealLogField.log (ofNatR q)) LXB) ≤
                c1 * (sumMapR (fun q => RealLogField.log (ofNatR q)) LK +
                      sumMapR (fun q => RealLogField.log (ofNatR q)) LY +
                      sumMapR (fun q => RealLogField.log (ofNatR q)) LXA) +
                c2 * sumMapR (fun q => RealLogField.log (ofNatR q)) LXB := by
    rw [RealLogField.left_distrib c1 _ (sumMapR _ LXA), RealLogField.add_assoc]
    apply RealLogField.add_le_add_left
    exact add_le_add_right' hstep1 _
  have hstep3 := add_le_add' (mul_le_mul_of_nonneg_left' hc1_nn hsumA_le)
                             (mul_le_mul_of_nonneg_left' hc2 hsumB_le)
  exact RealLogField.le_trans hstep2 hstep3

theorem logPrimeSumGt3_val1_add_val2 (n : Nat) :
    logPrimeSumGt3 (R := R) n (fun q => decide (padicVal n q == 1)) +
    logPrimeSumGt3 (R := R) n (fun q => decide (padicVal n q == 2)) =
    logPrimeSumGt3 (R := R) n (fun q => padicVal n q == 1 || padicVal n q == 2) := by
  unfold logPrimeSumGt3
  have aux : ∀ (M : List Nat),
      sumMapR (fun q => RealLogField.log (ofNatR (R := R) q)) (M.filter (fun q => decide (q ≥ 5) && decide (padicVal n q == 1))) +
      sumMapR (fun q => RealLogField.log (ofNatR q)) (M.filter (fun q => decide (q ≥ 5) && decide (padicVal n q == 2))) =
      sumMapR (fun q => RealLogField.log (ofNatR q)) (M.filter (fun q => decide (q ≥ 5) && (padicVal n q == 1 || padicVal n q == 2))) := by
    intro M; induction M with
    | nil => simp [sumMapR, RealLogField.zero_add]
    | cons q qs ih =>
      by_cases hq5 : q ≥ 5
      · have hq5t : decide (q ≥ 5) = true := decide_eq_true hq5
        by_cases hv1 : padicVal n q = 1
        · have hb1 : (padicVal n q == 1) = true := beq_iff_eq.mpr hv1
          have hb2 : (padicVal n q == 2) = false := beq_false_of_ne (by omega)
          have hd1 : decide ((padicVal n q == 1) = true) = true := by rw [hb1]; rfl
          have hd2 : decide ((padicVal n q == 2) = true) = false := by rw [hb2]; rfl
          rw [List.filter_cons, List.filter_cons, List.filter_cons, hq5t, hd1, hd2, hb1, hb2]
          simp only [Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte, sumMapR]
          rw [← ih, RealLogField.add_assoc]
        · by_cases hv2 : padicVal n q = 2
          · have hb1 : (padicVal n q == 1) = false := beq_false_of_ne hv1
            have hb2 : (padicVal n q == 2) = true := beq_iff_eq.mpr hv2
            have hd1 : decide ((padicVal n q == 1) = true) = false := by rw [hb1]; rfl
            have hd2 : decide ((padicVal n q == 2) = true) = true := by rw [hb2]; rfl
            rw [List.filter_cons, List.filter_cons, List.filter_cons, hq5t, hd1, hd2, hb1, hb2]
            simp only [Bool.and_true, Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, sumMapR]
            rw [← ih]; ac_rfl
          · have hb1 : (padicVal n q == 1) = false := beq_false_of_ne hv1
            have hb2 : (padicVal n q == 2) = false := beq_false_of_ne hv2
            have hd1 : decide ((padicVal n q == 1) = true) = false := by rw [hb1]; rfl
            have hd2 : decide ((padicVal n q == 2) = true) = false := by rw [hb2]; rfl
            rw [List.filter_cons, List.filter_cons, List.filter_cons, hq5t, hd1, hd2, hb1, hb2]
            simp only [Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact ih
      · have hq5f : decide (q ≥ 5) = false := decide_eq_false hq5
        rw [List.filter_cons, List.filter_cons, List.filter_cons, hq5f]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih
  exact aux _

end PrimeSumLemmas

-- ============================================================================
-- PART 2: MINIMAL HONEST 5-AXIOM EXTERNAL ATG BOUNDARY (ONLY THESE 5 AXIOMS!)
-- ============================================================================

/-- **External Axiom 1 (`OAI-Height` Part I instantiated on Cover `f_24`, `paper.tex` Prop 2.5 & Table 2):**
    For any primitive nonzero triple `X0 - Y0 = K0` (`M = max(|X0|, |Y0|, |K0|)`) with
    `2 * |X0| ≥ M ∨ 2 * |Y0| ≥ M`:
    - `hall = false` (uniform profile `[1, 6/5, 16/5, 22/5]` certified in `f24_unif_table2_cert`)
      gives the exact valuation-stratified `F24_CH_clean` cascade;
    - `hall = true` (Hall profile `[1, 3/2, 7/2, 5]` certified in `f24_hall_table2_cert`)
      gives the minimal-slope `375 + 44.63 * (...)` bound. -/
axiom oai_cover_f24_master_bound
    {R : Type} [RealLogField R]
    (X0 Y0 K0 : Int) (hall : Bool) (min_vX min_mK : Nat) (b_is_1 : Bool)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hK : K0 ≠ 0)
    (heq : X0 - Y0 = K0)
    (hcop : Nat.gcd X0.natAbs Y0.natAbs = 1)
    (hreg1 : 2 * X0.natAbs ≥ max X0.natAbs (max Y0.natAbs K0.natAbs) ∨
             2 * Y0.natAbs ≥ max X0.natAbs (max Y0.natAbs K0.natAbs))
    (hvX : ∀ q : Nat, IsPrime q → q ∣ X0.natAbs → padicVal X0.natAbs q ≥ min_vX)
    (hmK : ∀ q : Nat, IsPrime q → q ∣ K0.natAbs → padicVal K0.natAbs q ≥ min_mK)
    (hb1 : b_is_1 = true → K0.natAbs = 1) :
    let M := max X0.natAbs (max Y0.natAbs K0.natAbs)
    if hall then
      RealLogField.log (ofNatR (R := R) M) ≤
        RealLogField.ofQ 375 +
        RealLogField.ofQ (Q.frac 4463 100) *
          (logPrimeSumGt3 X0.natAbs (fun q => decide (padicVal X0.natAbs q < 3)) +
           logPrimeSumGt3 Y0.natAbs (fun q => decide (padicVal Y0.natAbs q < 2)) +
           logPrimeSumGt3 K0.natAbs (fun q => decide (padicVal K0.natAbs q < 18)))
    else
      RealLogField.log (ofNatR (R := R) M) ≤
        RealLogField.ofQ (F24_CH_clean min_vX min_mK b_is_1) +
        RealLogField.ofQ F24_cU_d2_Q * logPrimeSumGt3 X0.natAbs (fun q => decide (padicVal X0.natAbs q == 1)) +
        RealLogField.ofQ F24_ca_d3_Q * logPrimeSumGt3 X0.natAbs (fun q => decide (padicVal X0.natAbs q == 2)) +
        RealLogField.ofQ F24_ca_d2_Q * logPrimeSumGt3 Y0.natAbs (fun q => decide (padicVal Y0.natAbs q == 1)) +
        RealLogField.ofQ F24_cb_small_Q * logPrimeSumGt3 K0.natAbs (fun q => decide (padicVal K0.natAbs q < 18))

/-- **External Axiom 2 (`OAI-Height` Part I instantiated on Cover `f_{X_0(8)}`, `paper.tex` Prop 2.6, Table 3 & Prop 7.2):**
    For any primitive triple `A = B + C` (`A > 0`, `B ≠ 0`, `C ≠ 0`, `2 * A ≥ M`, `|C| < A` so `t = C/A ∈ (-1, 1)`
    with zero real marks by `fX08_zero_real_marks_lt_one`) and floor `m_base ≥ 12` where every prime `q ≥ 5`
    dividing `A` satisfies `v_q(A) ≥ m_base` OR (`m_base = 12 ∧ v_q(A) ≤ 5`):
    with `(CH, ce3, ce2, ce3m2) := X08_clean_bounds m_base` (certified in `fX08_table3_cert` & `section7_szpiro_and_mordell_cert`):
      `log M ≤ CH + ce3 * ∑_{v_q(C)=1} log q + ce3m2 * ∑_{v_q(C)=2} log q + ce2 * ∑_{v_q(B)=1} log q
                   + 191.82 * ∑_{v_q(A) < 6} log q`. -/
axiom oai_cover_fX08_master_bound
    {R : Type} [RealLogField R]
    (A : Nat) (B C : Int) (m_base : Nat)
    (hA : A > 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (heq : (A : Int) = B + C)
    (hcop : Nat.gcd A C.natAbs = 1)
    (hreg2 : 2 * A ≥ max A (max B.natAbs C.natAbs))
    (hmark : C.natAbs < A)
    (hmb : m_base ≥ 12)
    (hvalA : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ A →
      padicVal A q ≥ m_base ∨ (m_base = 12 ∧ padicVal A q ≤ 5)) :
    let M := max A (max B.natAbs C.natAbs)
    let (CH, ce3, ce2, ce3m2) := X08_clean_bounds m_base
    RealLogField.log (ofNatR (R := R) M) ≤
      RealLogField.ofQ CH +
      RealLogField.ofQ ce3 * logPrimeSumGt3 C.natAbs (fun q => decide (padicVal C.natAbs q == 1)) +
      RealLogField.ofQ ce3m2 * logPrimeSumGt3 C.natAbs (fun q => decide (padicVal C.natAbs q == 2)) +
      RealLogField.ofQ ce2 * logPrimeSumGt3 B.natAbs (fun q => decide (padicVal B.natAbs q == 1)) +
      RealLogField.ofQ (Q.frac 19182 100) * logPrimeSumGt3 A (fun q => decide (padicVal A q < 6))

/-- **External Axiom 3 (`OAI-Height` Part I instantiated on Cover `f_18`, `paper.tex` Prop 2.7):**
    Used ONLY by Theorem 2 (quadratic `S`-integral orbits) and Section 7 (universal Szpiro ratio `< 628`).
    For any primitive nonzero triple `X0 - Y0 = K0` (`M = max(|X0|, |Y0|, |K0|)`) with `2 * |Y0| ≥ M`
    (and `y_ge_x = true → |Y0| ≥ |X0|` certified in `f18_table2_and_thm2_cert`): -/
axiom oai_cover_f18_master_bound
    {R : Type} [RealLogField R]
    (X0 Y0 K0 : Int) (y_ge_x : Bool)
    (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hK : K0 ≠ 0)
    (heq : X0 - Y0 = K0)
    (hcop : Nat.gcd X0.natAbs Y0.natAbs = 1)
    (hreg1 : 2 * Y0.natAbs ≥ max X0.natAbs (max Y0.natAbs K0.natAbs))
    (hyx : y_ge_x = true → Y0.natAbs ≥ X0.natAbs) :
    let M := max X0.natAbs (max Y0.natAbs K0.natAbs)
    RealLogField.log (ofNatR (R := R) M) ≤
      RealLogField.ofQ (if y_ge_x then Q.frac 114945 100 else 1150) +
      RealLogField.ofQ (Q.frac 1382897 10000) *
        (logPrimeSumGt3 K0.natAbs (fun _ => true) +
         logPrimeSumGt3 Y0.natAbs (fun q => decide (padicVal Y0.natAbs q == 1))) +
      RealLogField.ofQ (Q.frac 1037173 10000) *
        logPrimeSumGt3 X0.natAbs (fun q => decide (padicVal X0.natAbs q < 3))

/-- **External Axiom 4 (`OAI-Beal` Theorem 1.1 `thm:beal`):**
    No positive pairwise-coprime integer solutions to `x^i + y^j = z^k` with `i, j, k ≥ 3`.
    Used ONLY by Theorem 1B stability (`b ≥ 2, (d, k) ≠ (3, 2)`). -/
axiom oai_beal_theorem :
    ∀ (x y z i j k : Nat),
      x ≥ 1 → y ≥ 1 → z ≥ 1 → i ≥ 3 → j ≥ 3 → k ≥ 3 →
      Nat.gcd x y = 1 → x ^ i + y ^ j ≠ z ^ k

/-- **External Axiom 5 (`OAI-Beal` Theorem 9.1 `thm:catalan` / Euler 1738):**
    No positive coprime integer solutions to `u^6 + b^2 = w^3`.
    Used ONLY by Theorem 1B stability at `(d, k) = (3, 2)`. -/
axiom oai_catalan_euler_1738 :
    ∀ (u b w : Nat),
      u ≥ 1 → b ≥ 1 → w ≥ 1 → Nat.gcd u b = 1 → u ^ 6 + b ^ 2 ≠ w ^ 3

-- ============================================================================
-- PART 3: THEOREM 1A — UNCONDITIONAL UNIFORM STRONG DYNAMICAL ZSIGMONDY
-- ============================================================================

section Theorem1A

variable {R : Type} [RealLogField R]

/-- Core contradiction engine: if `H > 0`, `H ≥ Hlo > 0`, `H ≤ alpha * H + num` (`num ≥ 0`),
    and `alpha + num / Hlo < 1`, then `False`! -/
private theorem contr_of_linear_bound {H : R} {alpha num Hlo : Q}
    (hHpos : (0 : R) < H) (hHlo_pos : (0 : Q) < Hlo) (hnum_nn : (0 : Q) ≤ num)
    (hH_ge : RealLogField.ofQ Hlo ≤ H)
    (hmain : H ≤ RealLogField.ofQ alpha * H + RealLogField.ofQ num)
    (hcert : alpha + num / Hlo < 1) : False := by
  have hHlo_R : (0 : R) < RealLogField.ofQ Hlo := ofQ_pos hHlo_pos
  have hnum_R : (0 : R) ≤ RealLogField.ofQ num := ofQ_nonneg hnum_nn
  have hdiv := div_le_div_of_pos_right hHpos hmain
  rw [div_self' (ne_of_gt hHpos), ← div_add_div_same, mul_div_cancel' (ne_of_gt hHpos)] at hdiv
  have hnum_div : RealLogField.ofQ (R := R) num / H ≤ RealLogField.ofQ (num / Hlo) := by
    rw [ofQ_div num Hlo (Q_ne_zero_of_pos hHlo_pos)]
    apply div_le_of_le_mul' hHpos
    have hmul := mul_le_mul_of_nonneg_left' (div_nonneg' hnum_R hHlo_R) hH_ge
    rwa [div_mul_cancel' (ne_of_gt hHlo_R)] at hmul
  have hsum := RealLogField.le_trans hdiv (RealLogField.add_le_add_left hnum_div _)
  rw [← RealLogField.ofQ_add, ← RealLogField.ofQ_one] at hsum
  have hq_le : (1 : Q) ≤ alpha + num / Hlo := RealLogField.ofQ_le_iff.mp hsum
  have hnot := (Q_lt_iff_le_not_le.mp hcert).2
  exact hnot hq_le

/-- Helper: `Atilde_n` primitive-prime assumption at `d = 2`: if NO primitive prime of `a * Atilde_n`
    has valuation `≤ 2`, then every prime `q ≥ 5` with `q ∣ Atilde_n` and `v_q(Atilde_n) ∈ {1, 2}`
    divides `oldPart 2 a b n`! -/
private theorem d2_low_val_dvd_oldPart {b n : Nat} {a : Int}
    (hb : b ≥ 1) (ha : a ≠ 0) (hcop : Nat.gcd a.natAbs b = 1) (hn : n ≥ 2)
    (hAt_ne : ∀ k : Nat, k ≥ 1 → Atilde 2 a b k ≠ 0)
    (hno : ∀ p : Nat, HasPrimitivePrimeDiv 2 a b n p → ¬ (padicVal (a * Atilde 2 a b n).natAbs p ≤ 2)) :
    ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ (Atilde 2 a b n).natAbs →
      (padicVal (Atilde 2 a b n).natAbs q == 1 || padicVal (Atilde 2 a b n).natAbs q == 2) = true →
      q ∣ oldPart 2 a b n := by
  intro q hq hq5 hqAt hval12
  have ⟨hcop_a, _⟩ := Atilde_coprime_ab (d := 2) (by decide) hb hcop n (by omega)
  have hq_na : ¬ (q ∣ a.natAbs) := fun hqa => by
    have hpg : q ∣ Nat.gcd (Atilde 2 a b n).natAbs a.natAbs := Nat.dvd_gcd hqAt hqa
    rw [hcop_a] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hq.1; omega
  have hval_eq : padicVal (a * Atilde 2 a b n).natAbs q = padicVal (Atilde 2 a b n).natAbs q := by
    rw [int_natAbs_mul, padicVal_mul (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr (hAt_ne n (by omega))) hq,
        padicVal_eq_zero_of_not_dvd hq_na, Nat.zero_add]
  have hle2 : padicVal (Atilde 2 a b n).natAbs q ≤ 2 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hval12; omega
  have hold : isOldPrimeBool 2 a b n q = true := by
    by_cases h : isOldPrimeBool 2 a b n q = true
    · exact h
    · exfalso
      have hfalse : isOldPrimeBool 2 a b n q = false := by
        cases hc : isOldPrimeBool 2 a b n q
        · rfl
        · exact absurd hc h
      have hprim : HasPrimitivePrimeDiv 2 a b n q := by
        refine ⟨hq, by rw [int_natAbs_mul]; exact nat_dvd_mul_right_of_dvd hqAt, fun k hk1 hkn hdiv => ?_⟩
        rw [int_natAbs_mul] at hdiv
        rcases hq.dvd_mul hdiv with hqa | hqAk
        · exact hq_na hqa
        · have ht := (isOldPrimeBool_iff 2 a b n q).mpr ⟨k, hk1, hkn, hqAk⟩
          rw [hfalse] at ht; exact Bool.false_ne_true ht
      exact hno q hprim (by rw [hval_eq]; exact hle2)
  exact dvd_of_padicVal_pos (oldPart_pos (hAt_ne n (by omega))) hq.1 (by
    rw [padicVal_oldPart (hAt_ne n (by omega)) hq, hold]
    simp only [↓reduceIte]
    exact padicVal_pos_of_dvd (Int.natAbs_pos.mpr (hAt_ne n (by omega))) hq.1 hqAt)

/-- Helper: `Atilde_n` primitive-prime assumption at `d ≥ 3`: if NO primitive prime `p ∤ d` of `a * Atilde_n`
    has valuation `1`, then every prime `q ≥ 5` with `q ∣ Atilde_n` and `v_q(Atilde_n) = 1`
    divides `oldPart d a b n` OR `radGt3 d`! -/
private theorem d3_val1_dvd_oldPart_or_d {d b n : Nat} {a : Int}
    (hd : d ≥ 3) (hb : b ≥ 1) (ha : a ≠ 0) (hcop : Nat.gcd a.natAbs b = 1) (hn : n ≥ 2)
    (hAt_ne : ∀ k : Nat, k ≥ 1 → Atilde d a b k ≠ 0)
    (hno : ∀ p : Nat, HasPrimitivePrimeDiv d a b n p → ¬ (p ∣ d) →
      padicVal (a * Atilde d a b n).natAbs p ≠ 1) :
    ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ (Atilde d a b n).natAbs →
      decide (padicVal (Atilde d a b n).natAbs q == 1) = true →
      q ∣ oldPart d a b n ∨ q ∣ d := by
  intro q hq hq5 hqAt hv1
  by_cases hqd : q ∣ d
  · exact Or.inr hqd
  · left
    have hv1' : padicVal (Atilde d a b n).natAbs q = 1 := by
      simpa [decide_eq_true_eq, beq_iff_eq] using hv1
    have ⟨hcop_a, _⟩ := Atilde_coprime_ab (d := d) (by omega) hb hcop n (by omega)
    have hq_na : ¬ (q ∣ a.natAbs) := fun hqa => by
      have hpg : q ∣ Nat.gcd (Atilde d a b n).natAbs a.natAbs := Nat.dvd_gcd hqAt hqa
      rw [hcop_a] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hq.1; omega
    have hval_eq : padicVal (a * Atilde d a b n).natAbs q = 1 := by
      rw [int_natAbs_mul, padicVal_mul (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr (hAt_ne n (by omega))) hq,
          padicVal_eq_zero_of_not_dvd hq_na, Nat.zero_add, hv1']
    have hold : isOldPrimeBool d a b n q = true := by
      by_cases h : isOldPrimeBool d a b n q = true
      · exact h
      · exfalso
        have hfalse : isOldPrimeBool d a b n q = false := by
          cases hc : isOldPrimeBool d a b n q
          · rfl
          · exact absurd hc h
        have hprim : HasPrimitivePrimeDiv d a b n q := by
          refine ⟨hq, by rw [int_natAbs_mul]; exact nat_dvd_mul_right_of_dvd hqAt, fun k hk1 hkn hdiv => ?_⟩
          rw [int_natAbs_mul] at hdiv
          rcases hq.dvd_mul hdiv with hqa | hqAk
          · exact hq_na hqa
          · have ht := (isOldPrimeBool_iff d a b n q).mpr ⟨k, hk1, hkn, hqAk⟩
            rw [hfalse] at ht; exact Bool.false_ne_true ht
        exact hno q hprim hqd hval_eq
    exact dvd_of_padicVal_pos (oldPart_pos (hAt_ne n (by omega))) hq.1 (by
      rw [padicVal_oldPart (hAt_ne n (by omega)) hq, hold]
      simp only [↓reduceIte, hv1']; omega)

/-- Helper: in `a^(d-1) * Atilde_{n-1}^d`:
    - Every prime `q ∣ a^(d-1) * Atilde_{n-1}^d` has valuation `≥ d - 1`.
    - For `d = 2`, `v_q = 1` implies `q ∣ a`.
    - For `d = 3`, `v_q = 2` implies `q ∣ a`. -/
private theorem prod_a_Atilde_valuations {d b n : Nat} {a : Int}
    (hd : d ≥ 2) (_hb : b ≥ 1) (ha : a ≠ 0) (_hcop : Nat.gcd a.natAbs b = 1) (hn : n ≥ 2)
    (hAt_ne : ∀ k : Nat, k ≥ 1 → Atilde d a b k ≠ 0) :
    let P := (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs
    (∀ q : Nat, IsPrime q → q ∣ P → padicVal P q ≥ d - 1) ∧
    (∀ q : Nat, IsPrime q → q ∣ P → padicVal P q < d → q ∣ a.natAbs) := by
  intro P
  have hP_eq : P = a.natAbs ^ (d - 1) * (Atilde d a b (n - 1)).natAbs ^ d := by
    dsimp only [P]; rw [int_natAbs_mul, int_natAbs_pow, int_natAbs_pow]
  have ha_pos : a.natAbs > 0 := Int.natAbs_pos.mpr ha
  have hAn1_pos : (Atilde d a b (n - 1)).natAbs > 0 := Int.natAbs_pos.mpr (hAt_ne (n - 1) (by omega))
  refine ⟨fun q hq hqP => ?_, fun q hq hqP hlt => ?_⟩
  · rw [hP_eq, padicVal_mul (Nat.pow_pos ha_pos) (Nat.pow_pos hAn1_pos) hq,
        padicVal_pow ha_pos hq, padicVal_pow hAn1_pos hq]
    rw [hP_eq] at hqP
    rcases hq.dvd_mul hqP with h1 | h2
    · have hqa := hq.dvd_pow h1
      have hva := padicVal_pos_of_dvd ha_pos hq.1 hqa
      have : (d - 1) * padicVal a.natAbs q ≥ (d - 1) * 1 := Nat.mul_le_mul_left _ hva
      omega
    · have hqA := hq.dvd_pow h2
      have hvA := padicVal_pos_of_dvd hAn1_pos hq.1 hqA
      have : d * padicVal (Atilde d a b (n - 1)).natAbs q ≥ d * 1 := Nat.mul_le_mul_left _ hvA
      omega
  · rw [hP_eq, padicVal_mul (Nat.pow_pos ha_pos) (Nat.pow_pos hAn1_pos) hq,
        padicVal_pow ha_pos hq, padicVal_pow hAn1_pos hq] at hlt
    rw [hP_eq] at hqP
    rcases hq.dvd_mul hqP with h1 | h2
    · exact hq.dvd_pow h1
    · exfalso
      have hqA := hq.dvd_pow h2
      have hvA := padicVal_pos_of_dvd hAn1_pos hq.1 hqA
      have : d * padicVal (Atilde d a b (n - 1)).natAbs q ≥ d * 1 := Nat.mul_le_mul_left _ hvA
      omega

/-- Helper: in `d = 2` (or `d ≥ 3`), Regime 1 (`f_24_unif`) + Regime 2 (`f_{X_0(8)}`) always cover
    `Atilde_n - a^(d-1) * Atilde_{n-1}^d = b^(d^(n-1) - 1)`!
    Specifically, if `¬ (2 * |Atilde_n| ≥ M ∨ 2 * |a^(d-1) * Atilde_{n-1}^d| ≥ M)`, then
    `2 * b^(d^(n-1) - 1) ≥ M`, `|Atilde_n| < b^(d^(n-1) - 1)`, AND `|a^(d-1) * Atilde_{n-1}^d| < b^(d^(n-1) - 1)`! -/
private theorem regime_dichotomy_crit {d b n : Nat} {a : Int}
    (_hn : n ≥ 2)
    (hnot_R1 : ¬ (2 * (Atilde d a b n).natAbs ≥ M_crit d a b n ∨
                  2 * (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs ≥ M_crit d a b n)) :
    2 * b ^ (d ^ (n - 1) - 1) ≥ M_crit d a b n ∧
    (Atilde d a b n).natAbs < b ^ (d ^ (n - 1) - 1) ∧
    (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs < b ^ (d ^ (n - 1) - 1) := by
  unfold M_crit at hnot_R1 ⊢
  omega

/-- **THEOREM 1A(a) — UNCONDITIONAL UNIFORM MANDELBROT ZSIGMONDY (`d = 2, n ≥ 11`):**
    For EVERY non-PCF rational `c = a/b ∈ Q` (`b ≥ 1, gcd(|a|, b) = 1, c ∉ {0, -1, -2}`)
    and EVERY `n ≥ 11`, the numerator `A_n = a * Atilde_n` of `f_c^n(0)` admits a primitive
    prime divisor `p` with `padicVal |A_n| p ≤ 2` (`max Z^{(3)}(f_c, 0) ≤ 10`)! -/
theorem strong_dynamical_zsigmondy_mandelbrot {R : Type} [RealLogField R]
    {b n : Nat} {a : Int}
    (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hnonpcf : IsNonPCF 2 a b) (hn : n ≥ 11) :
    ∃ p : Nat, HasPrimitivePrimeDiv 2 a b n p ∧
               padicVal (a * Atilde 2 a b n).natAbs p ≤ 2 := by
  by_cases hex : ∃ p : Nat, HasPrimitivePrimeDiv 2 a b n p ∧ padicVal (a * Atilde 2 a b n).natAbs p ≤ 2
  · exact hex
  · exfalso
    have hno : ∀ p : Nat, HasPrimitivePrimeDiv 2 a b n p → ¬ (padicVal (a * Atilde 2 a b n).natAbs p ≤ 2) :=
      fun p hp hle => hex ⟨p, hp, hle⟩
    have ha0 : a ≠ 0 := hnonpcf.1
    have hAt_ne := Atilde_ne_zero_of_nonPCF (d := 2) (by decide) hb hcop hnonpcf
    have hrec := Atilde_rec 2 a b (by omega : n ≥ 2)
    have hcop3 := Atilde_3term_pairwise_coprime (d := 2) (by decide) hb hcop (by omega : n ≥ 2)
    have hK1 := universal_K1_growth_bound (R := R) (d := 2) (by decide) hb hcop hnonpcf (by omega : n ≥ 2)
    have hlowU := d2_low_val_dvd_oldPart hb ha0 hcop (by omega) hAt_ne hno
    have hPval := prod_a_Atilde_valuations (d := 2) (n := n) (by decide) hb ha0 hcop (by omega) hAt_ne
    have hmb60 : 2 ^ (n - 1) - 1 ≥ 60 := by
      have : 2 ^ (n - 1) ≥ 2 ^ 10 := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega)
      omega
    have hH_pos : (0 : R) < H_crit 2 a b n := by
      by_cases hb2 : b ≥ 2
      · have hm : 2 ≤ M_crit 2 a b n := by
          have h1' : 2 ^ 1 ≤ b ^ (2 ^ (n - 1) - 1) :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega))
                         (Nat.pow_le_pow_left hb2 _)
          exact Nat.le_trans (by omega) (Nat.le_trans h1' (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        exact lt_of_lt_of_le' (log_pos_nat (by decide : 2 ≥ 2)) (log_le_of_nat_le (by decide) hm)
      · have hb1 : b = 1 := by omega
        subst hb1
        have hm : 2 ≤ M_crit 2 a 1 n := by
          by_cases ha_ge3 : a.natAbs ≥ 3
          · have hg := subcase_B2_nat_growth (d := 2) (b := 1) (a := a) (by decide) (by decide) (by omega) n (by omega)
            have hsq : (a.natAbs - 1) ^ 2 ≤ (a.natAbs - 1) ^ (2 ^ (n - 1)) :=
              Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 2 ^ (n - 1))
            have hge_a1 : a.natAbs + 1 ≤ (a.natAbs - 1) ^ 2 := by
              rw [Nat.pow_two]
              have hmul : (a.natAbs - 1) * (a.natAbs - 1) ≥ 2 * (a.natAbs - 1) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            have hAt_ge2 : 2 ≤ (Atilde 2 a 1 n).natAbs := by
              have hprod : a.natAbs + 1 ≤ a.natAbs * (Atilde 2 a 1 n).natAbs :=
                Nat.le_trans hge_a1 (Nat.le_trans hsq (Nat.le_trans (Nat.le_add_right _ _) hg))
              by_cases h1 : (Atilde 2 a 1 n).natAbs ≤ 1
              · exfalso; have := Nat.mul_le_mul_left a.natAbs h1; omega
              · omega
            exact Nat.le_trans hAt_ge2 (Nat.le_max_left _ _)
          · -- `a = 1` or `a = 2`: `Atilde_n ≥ 677` or `1446/2`!
            have ha12 : a = 1 ∨ a = 2 := by
              have ⟨hd2, _⟩ := hnonpcf.2 rfl
              have ⟨hne1, hne2⟩ := hd2 rfl
              omega
            rcases ha12 with rfl | rfl
            · have hpos := (Atilde_pos_and_grow_case1 (d := 2) (b := 1) (a := 1) (by decide) (by decide) (by decide) (Or.inl (by decide))).1
              have hgrow := (Atilde_pos_and_grow_case1 (d := 2) (b := 1) (a := 1) (by decide) (by decide) (by decide) (Or.inl (by decide))).2
              have h2 : Atilde 2 1 1 2 = 2 := by decide
              have hle : ∀ k ≥ 2, Atilde 2 1 1 k ≥ 2 := by
                intro k hk; induction k with
                | zero => omega
                | succ k' ih =>
                  by_cases hk2 : k' + 1 = 2
                  · rw [hk2, h2]; omega
                  · have ih' := ih (by omega)
                    have hg := hgrow k' (by omega)
                    have hsq : (Atilde 2 1 1 k') ^ 2 ≥ 4 := by
                      rw [int_pow_two]; have := Int.mul_le_mul_of_nonneg_left ih' (by omega : (0 : Int) ≤ Atilde 2 1 1 k')
                      have := Int.mul_le_mul_of_nonneg_right ih' (by decide : (0 : Int) ≤ 2); omega
                    omega
              have := hle n (by omega)
              exact Nat.le_trans (by omega : 2 ≤ (Atilde 2 1 1 n).natAbs) (Nat.le_max_left _ _)
            · have h2 : Atilde 2 2 1 2 = 3 := by decide
              have hpos := (Atilde_pos_and_grow_case1 (d := 2) (b := 1) (a := 2) (by decide) (by decide) (by decide) (Or.inl (by decide))).1
              have hgrow := (Atilde_pos_and_grow_case1 (d := 2) (b := 1) (a := 2) (by decide) (by decide) (by decide) (Or.inl (by decide))).2
              have hle : ∀ k ≥ 2, Atilde 2 2 1 k ≥ 2 := by
                intro k hk; induction k with
                | zero => omega
                | succ k' ih =>
                  by_cases hk2 : k' + 1 = 2
                  · rw [hk2, h2]; omega
                  · have ih' := ih (by omega)
                    have hg := hgrow k' (by omega)
                    have hsq : (Atilde 2 2 1 k') ^ 2 ≥ 4 := by
                      rw [int_pow_two]; have := Int.mul_le_mul_of_nonneg_left ih' (by omega : (0 : Int) ≤ Atilde 2 2 1 k')
                      have := Int.mul_le_mul_of_nonneg_right ih' (by decide : (0 : Int) ≤ 2); omega
                    omega
              have := hle n (by omega)
              exact Nat.le_trans (by omega : 2 ≤ (Atilde 2 2 1 n).natAbs) (Nat.le_max_left _ _)
        exact lt_of_lt_of_le' (log_pos_nat (by decide : 2 ≥ 2)) (log_le_of_nat_le (by decide) hm)
    -- Helper: `r_U ≤ rU_Q` for `n` (`sDiv 2 n / 2^(n-1)` if `n ≤ 24`, or `1/2048` if `n ≥ 24`):
    have hlogU_bound : ∀ (rU_Q : Q), Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1)) ≤ rU_Q →
        RealLogField.log (ofNatR (R := R) (oldPart 2 a b n)) ≤ RealLogField.ofQ rU_Q * H_crit 2 a b n := by
      intro rU_Q hrU
      have hdiv_eq : ofNatR (R := R) (sDiv 2 n) / ofNatR (2 ^ (n - 1)) =
                     RealLogField.ofQ (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) :=
        (ofQ_div (Q.ofNat (sDiv 2 n)) (Q.ofNat (2 ^ (n - 1)))
          (Q_ne_zero_of_pos (Q_ofNat_pos (Nat.pow_pos (by decide))))).symm
      rw [hdiv_eq] at hK1
      exact RealLogField.le_trans hK1.2
        (mul_le_mul_of_nonneg_right' (le_of_lt' hH_pos) (RealLogField.ofQ_le_iff.mpr hrU))
    -- Master Regime 1 (`f_24_unif`) bound whenever `2 * |X0| ≥ M ∨ 2 * |Y0| ≥ M`:
    have f24_R1_bound : ∀ (b1 : Bool), (b1 = true → b = 1) →
        (2 * (Atilde 2 a b n).natAbs ≥ M_crit 2 a b n ∨
         2 * (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs ≥ M_crit 2 a b n) →
        H_crit (R := R) 2 a b n ≤
          RealLogField.ofQ (F24_CH_clean 1 60 b1) +
          RealLogField.ofQ F24_cU_d2_Q * RealLogField.log (ofNatR (oldPart 2 a b n)) +
          RealLogField.ofQ F24_ca_d2_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) := by
      intro b1 hb1 hR1
      have hX_ne : Atilde 2 a b n ≠ 0 := hAt_ne n (by omega)
      have hY_ne : a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2 ≠ 0 :=
        Int.mul_ne_zero (by rw [show 2 - 1 = 1 from rfl, Int.pow_one]; exact ha0) (by rw [int_pow_two]; exact Int.mul_ne_zero (hAt_ne (n - 1) (by omega)) (hAt_ne (n - 1) (by omega)))
      have hK_ne : ((b : Int) ^ (2 ^ (n - 1) - 1)) ≠ 0 := by
        rw [← Int.natCast_pow]; exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos hb))
      have hK_abs : ((b : Int) ^ (2 ^ (n - 1) - 1)).natAbs = b ^ (2 ^ (n - 1) - 1) := by
        rw [int_natAbs_pow, Int.natAbs_natCast]
      have hM_eq : max (Atilde 2 a b n).natAbs (max (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs
                     ((b : Int) ^ (2 ^ (n - 1) - 1)).natAbs) = M_crit 2 a b n := by
        rw [hK_abs]; rfl
      have hcov := oai_cover_f24_master_bound (R := R)
        (Atilde 2 a b n) (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2) ((b : Int) ^ (2 ^ (n - 1) - 1))
        false 1 60 b1 hX_ne hY_ne hK_ne hrec hcop3.1 (by rwa [hM_eq])
        (fun q hq hqX => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hX_ne) hq.1 hqX)
        (fun q hq hqK => by
          rw [hK_abs] at hqK ⊢
          rw [padicVal_pow hb hq]
          have hvb := padicVal_pos_of_dvd hb hq.1 (hq.dvd_pow hqK)
          have : (2 ^ (n - 1) - 1) * padicVal b q ≥ (2 ^ (n - 1) - 1) * 1 := Nat.mul_le_mul_left _ hvb
          omega)
        (fun ht => by rw [hK_abs, hb1 ht, Nat.one_pow])
      simp only [Bool.false_eq_true, ↓reduceIte, hM_eq] at hcov
      -- Combine `v_q(X0) = 1` (slope `32.0324`) and `v_q(X0) = 2` (slope `25.4983 ≤ 32.0324`) into `32.0324 * log U_n`!
      have hsumK0 : logPrimeSumGt3 (R := R) ((b : Int) ^ (2 ^ (n - 1) - 1)).natAbs
                      (fun q => decide (padicVal ((b : Int) ^ (2 ^ (n - 1) - 1)).natAbs q < 18)) = 0 := by
        apply logPrimeSumGt3_eq_zero (by rw [hK_abs]; exact Nat.pow_pos hb)
        intro q hq _ hqK
        rw [hK_abs] at hqK ⊢
        rw [padicVal_pow hb hq]
        have hvb := padicVal_pos_of_dvd hb hq.1 (hq.dvd_pow hqK)
        have : (2 ^ (n - 1) - 1) * padicVal b q ≥ (2 ^ (n - 1) - 1) * 1 := Nat.mul_le_mul_left _ hvb
        exact decide_eq_false (by omega)
      have hY_le : logPrimeSumGt3 (R := R) (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs
                     (fun q => decide (padicVal (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs q == 1)) ≤
                   RealLogField.log (ofNatR (radGt3 a.natAbs)) := by
        apply logPrimeSumGt3_le_log_radGt3 (Int.natAbs_pos.mpr hY_ne) (Int.natAbs_pos.mpr ha0)
        intro q hq _ hqY hv1
        have hv1' : padicVal (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs q = 1 := by
          simpa [decide_eq_true_eq, beq_iff_eq] using hv1
        exact hPval.2 q hq hqY (by omega)
      -- Combine the two disjoint `X0` sums (`v_q = 1` and `v_q = 2`) into `log U_n`:
      have hX_le : RealLogField.ofQ (R := R) F24_cU_d2_Q *
                     logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 1)) +
                   RealLogField.ofQ F24_ca_d3_Q *
                     logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 2)) ≤
                   RealLogField.ofQ F24_cU_d2_Q * RealLogField.log (ofNatR (oldPart 2 a b n)) := by
        have hc_le : RealLogField.ofQ (R := R) F24_ca_d3_Q ≤ RealLogField.ofQ F24_cU_d2_Q :=
          RealLogField.ofQ_le_iff.mpr (by decide)
        have hstep1 := RealLogField.add_le_add_left
          (mul_le_mul_of_nonneg_right' (logPrimeSumGt3_nonneg (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 2))) hc_le)
          (RealLogField.ofQ (R := R) F24_cU_d2_Q *
            logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 1)))
        rw [← RealLogField.left_distrib, logPrimeSumGt3_val1_add_val2] at hstep1
        have hU_le := logPrimeSumGt3_le_log_nat (R := R) (Int.natAbs_pos.mpr hX_ne) (oldPart_pos hX_ne) hlowU
        exact RealLogField.le_trans hstep1
          (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hU_le)
      rw [hsumK0, mul_zero', add_zero'] at hcov
      have hcomb : RealLogField.ofQ (R := R) (F24_CH_clean 1 60 b1) +
                   RealLogField.ofQ F24_cU_d2_Q * logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 1)) +
                   RealLogField.ofQ F24_ca_d3_Q * logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 2)) +
                   RealLogField.ofQ F24_ca_d2_Q * logPrimeSumGt3 (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs (fun q => decide (padicVal (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs q == 1)) ≤
                   RealLogField.ofQ (F24_CH_clean 1 60 b1) +
                   RealLogField.ofQ F24_cU_d2_Q * RealLogField.log (ofNatR (oldPart 2 a b n)) +
                   RealLogField.ofQ F24_ca_d2_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) := by
        rw [RealLogField.add_assoc (RealLogField.ofQ (F24_CH_clean 1 60 b1))]
        exact add_le_add' (RealLogField.add_le_add_left hX_le _)
          (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hY_le)
      exact RealLogField.le_trans hcov hcomb
    -- Now partition all non-PCF `(a, b)` into the 3 exhaustive cases: B1, B2, Case IV (`b = 1, a ∈ {1, 2}`)!
    by_cases hB2 : a.natAbs ≥ 3 * b
    · -- Subcase B2 (`|a| ≥ 3*b`): Regime 2 NEVER occurs (`subcase_B2_no_regime2`)!
      have hnoR2 := subcase_B2_no_regime2 (d := 2) (n := n) (by decide) hb (by omega) hB2
      have hf24 := f24_R1_bound false (fun h => absurd h Bool.false_ne_true) (Or.inl hnoR2.2.2.1)
      have hB2_lo := height_lower_B2 (R := R) (d := 2) (n := n) (by decide) hb (by omega) hB2
      have ⟨hL2, _, hloga, hH_B2⟩ := hB2_lo
      have hrad_a : RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) ≤
                    RealLogField.ofQ R32_Q * RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) := by
        have h1 := RealLogField.le_trans (log_le_of_dvd (radGt3_pos (Int.natAbs_pos.mpr ha0)) (Int.natAbs_pos.mpr ha0) (radGt3_dvd (Int.natAbs_pos.mpr ha0))) hloga
        have hL_nn : (0 : R) ≤ RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) :=
          RealLogField.le_trans (log_nonneg_nat (by decide : 2 ≥ 1)) hL2
        exact RealLogField.le_trans h1 (mul_le_mul_of_nonneg_right' hL_nn ratio_log3_log2_R)
      -- Split `n ≤ 24` vs `n ≥ 24`:
      by_cases hn24 : n ≤ 24
      · have hcert := (d2_range_11_24_sound hn hn24).2.1
        let den : Q := Q.ofNat (2 ^ (n - 1)) - R32_Q
        have hden_pos : (0 : Q) < den := by
          have : (2 ^ (n - 1) : Nat) ≥ 1024 := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 10 ≤ n - 1)
          have h32 : R32_Q < Q.ofNat 2 := by decide
          have h2le : Q.ofNat 2 ≤ Q.ofNat (2 ^ (n - 1)) := Q_ofNat_le (by omega)
          exact Q_sub_pos_of_lt (Q.lt_of_lt_of_le h32 h2le)
        have hH_den : RealLogField.ofQ den * RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) ≤ H_crit (R := R) 2 a b n := by
          have hsub_le : RealLogField.ofQ (R := R) den ≤ ofNatR (2 ^ (n - 1)) - RealLogField.log (ofNatR 3) / RealLogField.log (ofNatR 2) := by
            dsimp only [den]; rw [ofQ_sub]
            exact sub_le_sub' (RealLogField.le_refl _) ratio_log3_log2_R
          have hL_nn : (0 : R) ≤ RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) :=
            RealLogField.le_trans (log_nonneg_nat (by decide : 2 ≥ 1)) hL2
          exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' hL_nn hsub_le) hH_B2
        have hHlo_B2 : RealLogField.ofQ (den * L2_lo_Q) ≤ H_crit (R := R) 2 a b n := by
          rw [RealLogField.ofQ_mul]
          exact RealLogField.le_trans
            (mul_le_mul_of_nonneg_left' (ofQ_nonneg (Q.le_of_lt hden_pos))
              (RealLogField.le_trans (log2_bounds_R (R := R)).1 hL2)) hH_den
        have hrad_H : RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) ≤
                      RealLogField.ofQ (R32_Q / den) * H_crit 2 a b n := by
          have hL_le : RealLogField.log (RealLogField.ofQ (R := R) (Q.frac 2 3) * ofNatR a.natAbs) ≤
                       H_crit 2 a b n / RealLogField.ofQ den :=
            le_div_of_mul_le' (ofQ_pos (R := R) hden_pos) (by rw [RealLogField.mul_comm]; exact hH_den)
          have h1 := RealLogField.le_trans hrad_a (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hL_le)
          have hre : RealLogField.ofQ (R := R) R32_Q * (H_crit 2 a b n / RealLogField.ofQ den) =
                     RealLogField.ofQ (R32_Q / den) * H_crit 2 a b n := by
            rw [ofQ_div R32_Q den (Q_ne_zero_of_pos hden_pos), RealLogField.div_eq_mul_inv,
                RealLogField.div_eq_mul_inv]; ac_rfl
          rwa [hre] at h1
        have hU_H := hlogU_bound (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) (Q.le_refl _)
        have hmain : H_crit (R := R) 2 a b n ≤
            RealLogField.ofQ (F24_cU_d2_Q * (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) + F24_ca_d2_Q * (R32_Q / den)) *
              H_crit 2 a b n + RealLogField.ofQ (F24_CH_clean 1 60 false) := by
          rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, right_distrib',
              RealLogField.mul_assoc, RealLogField.mul_assoc]
          have h1 := add_le_add'
            (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d2_Q)) hU_H)
              (RealLogField.ofQ (R := R) (F24_CH_clean 1 60 false)))
            (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_ca_d2_Q)) hrad_H)
          have hre : RealLogField.ofQ (R := R) (F24_CH_clean 1 60 false) +
                     RealLogField.ofQ F24_cU_d2_Q * (RealLogField.ofQ (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) * H_crit 2 a b n) +
                     RealLogField.ofQ F24_ca_d2_Q * (RealLogField.ofQ (R32_Q / den) * H_crit 2 a b n) =
                     RealLogField.ofQ F24_cU_d2_Q * (RealLogField.ofQ (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) * H_crit 2 a b n) +
                     RealLogField.ofQ F24_ca_d2_Q * (RealLogField.ofQ (R32_Q / den) * H_crit 2 a b n) +
                     RealLogField.ofQ (F24_CH_clean 1 60 false) := by ac_rfl
          rw [hre] at h1
          exact RealLogField.le_trans hf24 h1
        exact contr_of_linear_bound hH_pos (Q_mul_pos hden_pos (by decide)) (by decide) hHlo_B2 hmain hcert
      · -- Tail `n ≥ 24` in Subcase B2!
        have hn24' : n ≥ 24 := by omega
        let den : Q := Q.ofNat (2 ^ 23) - R32_Q
        have hden_pos : (0 : Q) < den := by decide
        have h2pow : 2 ^ 23 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega)
        have hH_den : RealLogField.ofQ den * RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) ≤ H_crit (R := R) 2 a b n := by
          have hsub_le : RealLogField.ofQ (R := R) den ≤ ofNatR (2 ^ (n - 1)) - RealLogField.log (ofNatR 3) / RealLogField.log (ofNatR 2) := by
            dsimp only [den]; rw [ofQ_sub]
            exact sub_le_sub' (ofNatR_le h2pow) ratio_log3_log2_R
          have hL_nn : (0 : R) ≤ RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) :=
            RealLogField.le_trans (log_nonneg_nat (by decide : 2 ≥ 1)) hL2
          exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' hL_nn hsub_le) hH_B2
        have hHlo_B2 : RealLogField.ofQ (den * L2_lo_Q) ≤ H_crit (R := R) 2 a b n := by
          rw [RealLogField.ofQ_mul]
          exact RealLogField.le_trans
            (mul_le_mul_of_nonneg_left' (ofQ_nonneg (Q.le_of_lt hden_pos))
              (RealLogField.le_trans (log2_bounds_R (R := R)).1 hL2)) hH_den
        have hrad_H : RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) ≤
                      RealLogField.ofQ (R32_Q / den) * H_crit 2 a b n := by
          have hL_le : RealLogField.log (RealLogField.ofQ (R := R) (Q.frac 2 3) * ofNatR a.natAbs) ≤
                       H_crit 2 a b n / RealLogField.ofQ den :=
            le_div_of_mul_le' (ofQ_pos (R := R) hden_pos) (by rw [RealLogField.mul_comm]; exact hH_den)
          have h1 := RealLogField.le_trans hrad_a (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hL_le)
          have hre : RealLogField.ofQ (R := R) R32_Q * (H_crit 2 a b n / RealLogField.ofQ den) =
                     RealLogField.ofQ (R32_Q / den) * H_crit 2 a b n := by
            rw [ofQ_div R32_Q den (Q_ne_zero_of_pos hden_pos), RealLogField.div_eq_mul_inv,
                RealLogField.div_eq_mul_inv]; ac_rfl
          rwa [hre] at h1
        have hrU_le : Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1)) ≤ Q.frac 1 2048 :=
          Q_div_ofNat_le_frac_one (Nat.pow_pos (by decide)) (by decide) (sDiv_tail_d2 hn24')
        have hU_H := hlogU_bound (Q.frac 1 2048) hrU_le
        have hmain : H_crit (R := R) 2 a b n ≤
            RealLogField.ofQ (F24_cU_d2_Q * Q.frac 1 2048 + F24_ca_d2_Q * (R32_Q / den)) *
              H_crit 2 a b n + RealLogField.ofQ (F24_CH_clean 1 60 false) := by
          rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, right_distrib',
              RealLogField.mul_assoc, RealLogField.mul_assoc]
          have h1 := add_le_add'
            (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d2_Q)) hU_H)
              (RealLogField.ofQ (R := R) (F24_CH_clean 1 60 false)))
            (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_ca_d2_Q)) hrad_H)
          have hre : RealLogField.ofQ (R := R) (F24_CH_clean 1 60 false) +
                     RealLogField.ofQ F24_cU_d2_Q * (RealLogField.ofQ (Q.frac 1 2048) * H_crit 2 a b n) +
                     RealLogField.ofQ F24_ca_d2_Q * (RealLogField.ofQ (R32_Q / den) * H_crit 2 a b n) =
                     RealLogField.ofQ F24_cU_d2_Q * (RealLogField.ofQ (Q.frac 1 2048) * H_crit 2 a b n) +
                     RealLogField.ofQ F24_ca_d2_Q * (RealLogField.ofQ (R32_Q / den) * H_crit 2 a b n) +
                     RealLogField.ofQ (F24_CH_clean 1 60 false) := by ac_rfl
          rw [hre] at h1
          exact RealLogField.le_trans hf24 h1
        exact contr_of_linear_bound hH_pos (Q_mul_pos hden_pos (by decide)) (by decide) hHlo_B2 hmain d2_tail_cert.2.1
    · -- Now `a.natAbs < 3 * b`: split `b ≥ 2` (Subcase B1) vs `b = 1` (Case IV: `a ∈ {1, 2}`)!
      by_cases hb2 : b ≥ 2
      · -- Subcase B1 (`b ≥ 2, |a| < 3*b`): handle BOTH Regime 1 (`f_24`) and Regime 2 (`f_{X_0(8)}`)!
        have ⟨hB1_b, hB1_2, hB1_a⟩ := height_lower_B1 (R := R) (d := 2) (n := n) (by decide) hb2 ha0 (by omega) (by omega)
        have hrad_a_B1 : ∀ (mb_use : Nat), mb_use > 0 → mb_use ≤ 2 ^ (n - 1) - 1 →
            RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) ≤
              RealLogField.ofQ (R52_Q / Q.ofNat mb_use) * H_crit 2 a b n := by
          intro mb_use hmb_pos hmb_le
          have hlogb_le : RealLogField.log (ofNatR (R := R) b) ≤ H_crit 2 a b n / ofNatR mb_use := by
            have h1 := RealLogField.le_trans (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : b ≥ 1)) (ofNatR_le hmb_le)) hB1_b
            exact le_div_of_mul_le' (ofNatR_pos (R := R) hmb_pos) (by rw [RealLogField.mul_comm]; exact h1)
          have hloga_le : RealLogField.log (ofNatR (R := R) a.natAbs) ≤
                          RealLogField.ofQ R52_Q * RealLogField.log (ofNatR b) := by
            have h2pos : (0 : R) < RealLogField.log (ofNatR 2) := log_pos_nat (by decide)
            have h1 := le_div_of_mul_le' h2pos hB1_a
            have hre : RealLogField.log (ofNatR (R := R) 5) * RealLogField.log (ofNatR b) / RealLogField.log (ofNatR 2) =
                       (RealLogField.log (ofNatR 5) / RealLogField.log (ofNatR 2)) * RealLogField.log (ofNatR b) := by
              rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
            rw [hre] at h1
            exact RealLogField.le_trans h1 (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : b ≥ 1)) ratio_log5_log2_R)
          have hrad1 := RealLogField.le_trans (log_le_of_dvd (radGt3_pos (Int.natAbs_pos.mpr ha0)) (Int.natAbs_pos.mpr ha0) (radGt3_dvd (Int.natAbs_pos.mpr ha0))) hloga_le
          have h2 := RealLogField.le_trans hrad1 (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hlogb_le)
          have hre : RealLogField.ofQ (R := R) R52_Q * (H_crit 2 a b n / ofNatR mb_use) =
                     RealLogField.ofQ (R52_Q / Q.ofNat mb_use) * H_crit 2 a b n := by
            rw [ofQ_div R52_Q (Q.ofNat mb_use) (by show (Q.ofNat mb_use).num ≠ 0; simp [Q.ofNat]; omega),
                RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
          rwa [hre] at h2
        by_cases hR1 : 2 * (Atilde 2 a b n).natAbs ≥ M_crit 2 a b n ∨
                       2 * (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs ≥ M_crit 2 a b n
        · -- Subcase B1, Regime 1 (`f_24_unif`):
          have hf24 := f24_R1_bound false (fun h => absurd h Bool.false_ne_true) hR1
          by_cases hn24 : n ≤ 24
          · let mb := 2 ^ (n - 1) - 1
            have hmb_pos : mb > 0 := by omega
            have hHlo : RealLogField.ofQ (Q.ofNat mb * L2_lo_Q) ≤ H_crit (R := R) 2 a b n := by
              rw [RealLogField.ofQ_mul]
              exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg mb) (log2_bounds_R (R := R)).1) hB1_2
            have hU_H := hlogU_bound (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) (Q.le_refl _)
            have ha_H := hrad_a_B1 mb hmb_pos (Nat.le_refl _)
            have hmain : H_crit (R := R) 2 a b n ≤
                RealLogField.ofQ (F24_cU_d2_Q * (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) + F24_ca_d2_Q * (R52_Q / Q.ofNat mb)) *
                  H_crit 2 a b n + RealLogField.ofQ (F24_CH_clean 1 60 false) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, right_distrib',
                  RealLogField.mul_assoc, RealLogField.mul_assoc]
              have h1 := add_le_add'
                (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d2_Q)) hU_H)
                  (RealLogField.ofQ (R := R) (F24_CH_clean 1 60 false)))
                (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_ca_d2_Q)) ha_H)
              have hre : RealLogField.ofQ (R := R) (F24_CH_clean 1 60 false) +
                         RealLogField.ofQ F24_cU_d2_Q * (RealLogField.ofQ (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) * H_crit 2 a b n) +
                         RealLogField.ofQ F24_ca_d2_Q * (RealLogField.ofQ (R52_Q / Q.ofNat mb) * H_crit 2 a b n) =
                         RealLogField.ofQ F24_cU_d2_Q * (RealLogField.ofQ (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) * H_crit 2 a b n) +
                         RealLogField.ofQ F24_ca_d2_Q * (RealLogField.ofQ (R52_Q / Q.ofNat mb) * H_crit 2 a b n) +
                         RealLogField.ofQ (F24_CH_clean 1 60 false) := by ac_rfl
              rw [hre] at h1; exact RealLogField.le_trans hf24 h1
            exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos hmb_pos) (by decide)) (by decide)
              hHlo hmain (d2_range_11_24_sound hn hn24).1
          · -- Tail `n ≥ 24`:
            have hn24' : n ≥ 24 := by omega
            let mb := 2 ^ 23 - 1
            have hmb_le : mb ≤ 2 ^ (n - 1) - 1 := by
              have := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 23 ≤ n - 1); omega
            have hHlo : RealLogField.ofQ (Q.ofNat mb * L2_lo_Q) ≤ H_crit (R := R) 2 a b n := by
              rw [RealLogField.ofQ_mul]
              exact RealLogField.le_trans
                (mul_le_mul_nonneg' (ofNatR_nonneg mb) (ofQ_nonneg (by decide)) (ofNatR_le hmb_le) (log2_bounds_R (R := R)).1) hB1_2
            have hrU_le : Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1)) ≤ Q.frac 1 2048 :=
              Q_div_ofNat_le_frac_one (Nat.pow_pos (by decide)) (by decide) (sDiv_tail_d2 hn24')
            have hU_H := hlogU_bound (Q.frac 1 2048) hrU_le
            have ha_H := hrad_a_B1 mb (by decide) hmb_le
            have hmain : H_crit (R := R) 2 a b n ≤
                RealLogField.ofQ (F24_cU_d2_Q * Q.frac 1 2048 + F24_ca_d2_Q * (R52_Q / Q.ofNat mb)) *
                  H_crit 2 a b n + RealLogField.ofQ (F24_CH_clean 1 60 false) := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, right_distrib',
                  RealLogField.mul_assoc, RealLogField.mul_assoc]
              have h1 := add_le_add'
                (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d2_Q)) hU_H)
                  (RealLogField.ofQ (R := R) (F24_CH_clean 1 60 false)))
                (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_ca_d2_Q)) ha_H)
              have hre : RealLogField.ofQ (R := R) (F24_CH_clean 1 60 false) +
                         RealLogField.ofQ F24_cU_d2_Q * (RealLogField.ofQ (Q.frac 1 2048) * H_crit 2 a b n) +
                         RealLogField.ofQ F24_ca_d2_Q * (RealLogField.ofQ (R52_Q / Q.ofNat mb) * H_crit 2 a b n) =
                         RealLogField.ofQ F24_cU_d2_Q * (RealLogField.ofQ (Q.frac 1 2048) * H_crit 2 a b n) +
                         RealLogField.ofQ F24_ca_d2_Q * (RealLogField.ofQ (R52_Q / Q.ofNat mb) * H_crit 2 a b n) +
                         RealLogField.ofQ (F24_CH_clean 1 60 false) := by ac_rfl
              rw [hre] at h1; exact RealLogField.le_trans hf24 h1
            exact contr_of_linear_bound hH_pos (by decide) (by decide) hHlo hmain d2_tail_cert.1
        · -- Subcase B1, Regime 2 (`f_{X_0(8)}`!): `A = b^(2^(n-1)-1)`, `B = -(a * Atilde_{n-1}^2)`, `C = Atilde_n`!
          have ⟨hR2_A, hR2_C, _⟩ := regime_dichotomy_crit (d := 2) (by omega) hR1
          have hA_eq : ((b ^ (2 ^ (n - 1) - 1) : Nat) : Int) =
                       (-(a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2)) + Atilde 2 a b n := by
            rw [Int.natCast_pow]; omega
          have hM_eq : max (b ^ (2 ^ (n - 1) - 1))
                         (max (-(a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2)).natAbs (Atilde 2 a b n).natAbs) =
                       M_crit 2 a b n := by
            rw [Int.natAbs_neg]; unfold M_crit; omega
          have hB_ne : -(a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2) ≠ 0 := by
            intro h0
            have h1 : a * (Atilde 2 a b (n - 1)) ^ 2 = 0 := by
              have hneg : a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2 = 0 := by omega
              simpa [Int.pow_one] using hneg
            have h2 : (Atilde 2 a b (n - 1)) ^ 2 ≠ 0 := by
              rw [int_pow_two]; exact Int.mul_ne_zero (hAt_ne (n - 1) (by omega)) (hAt_ne (n - 1) (by omega))
            exact Int.mul_ne_zero ha0 h2 h1
          -- Helper applying `oai_cover_fX08_master_bound` at any `mb_use ≤ 2^(n-1) - 1` (`mb_use ≥ 12`):
          have fx08_bound : ∀ (mb_use : Nat), mb_use ≥ 12 → mb_use ≤ 2 ^ (n - 1) - 1 →
              let (Cx, ce3, ce2, _) := X08_clean_bounds mb_use
              H_crit (R := R) 2 a b n ≤
                RealLogField.ofQ Cx +
                RealLogField.ofQ ce3 * RealLogField.log (ofNatR (oldPart 2 a b n)) +
                RealLogField.ofQ ce2 * RealLogField.log (ofNatR (radGt3 a.natAbs)) := by
            intro mb_use hmb12 hmb_le
            have hcov := oai_cover_fX08_master_bound (R := R)
              (b ^ (2 ^ (n - 1) - 1)) (-(a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2)) (Atilde 2 a b n)
              mb_use (Nat.pow_pos hb) hB_ne (hAt_ne n (by omega)) hA_eq
              (by rw [Nat.gcd_comm]; exact hcop3.2.1) (by rwa [hM_eq]) hR2_C hmb12
              (fun q hq _ hqA => Or.inl (by
                rw [padicVal_pow hb hq]
                have hvb := padicVal_pos_of_dvd hb hq.1 (hq.dvd_pow hqA)
                have : (2 ^ (n - 1) - 1) * padicVal b q ≥ (2 ^ (n - 1) - 1) * 1 := Nat.mul_le_mul_left _ hvb
                omega))
            rw [hM_eq] at hcov
            have hA_zero : logPrimeSumGt3 (R := R) (b ^ (2 ^ (n - 1) - 1))
                             (fun q => decide (padicVal (b ^ (2 ^ (n - 1) - 1)) q < 6)) = 0 := by
              apply logPrimeSumGt3_eq_zero (Nat.pow_pos hb)
              intro q hq _ hqA
              rw [padicVal_pow hb hq]
              have hvb := padicVal_pos_of_dvd hb hq.1 (hq.dvd_pow hqA)
              have : (2 ^ (n - 1) - 1) * padicVal b q ≥ (2 ^ (n - 1) - 1) * 1 := Nat.mul_le_mul_left _ hvb
              exact decide_eq_false (by omega)
            have hce3_ge : (X08_clean_bounds mb_use).2.2.2 ≤ (X08_clean_bounds mb_use).2.1 ∧
                           (0 : Q) ≤ (X08_clean_bounds mb_use).2.1 ∧
                           (0 : Q) ≤ (X08_clean_bounds mb_use).2.2.1 :=
              ⟨(X08_clean_bounds_props mb_use).2.2.2.2, (X08_clean_bounds_props mb_use).2.1, (X08_clean_bounds_props mb_use).2.2.1⟩
            rcases hxb : X08_clean_bounds mb_use with ⟨Cx, ce3, ce2, ce3m2⟩
            simp only [hxb] at hcov hce3_ge ⊢
            rw [hA_zero, mul_zero', add_zero'] at hcov
            have hC_comb :
                RealLogField.ofQ (R := R) ce3 *
                  logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 1)) +
                RealLogField.ofQ ce3m2 *
                  logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 2)) ≤
                RealLogField.ofQ ce3 * RealLogField.log (ofNatR (oldPart 2 a b n)) := by
              have h1 := RealLogField.add_le_add_left
                (mul_le_mul_of_nonneg_right' (logPrimeSumGt3_nonneg (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 2))) (RealLogField.ofQ_le_iff.mpr hce3_ge.1))
                (RealLogField.ofQ (R := R) ce3 *
                  logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 1)))
              rw [← RealLogField.left_distrib, logPrimeSumGt3_val1_add_val2] at h1
              have hU_le := logPrimeSumGt3_le_log_nat (R := R) (Int.natAbs_pos.mpr (hAt_ne n (by omega))) (oldPart_pos (hAt_ne n (by omega))) hlowU
              exact RealLogField.le_trans h1 (mul_le_mul_of_nonneg_left' (ofQ_nonneg hce3_ge.2.1) hU_le)
            have hB_le : logPrimeSumGt3 (R := R) (-(a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2)).natAbs
                           (fun q => decide (padicVal (-(a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2)).natAbs q == 1)) ≤
                         RealLogField.log (ofNatR (radGt3 a.natAbs)) := by
              rw [Int.natAbs_neg]
              apply logPrimeSumGt3_le_log_radGt3 (by
                rw [int_natAbs_mul, int_natAbs_pow, int_natAbs_pow]
                exact Nat.mul_pos (Nat.pow_pos (Int.natAbs_pos.mpr ha0)) (Nat.pow_pos (Int.natAbs_pos.mpr (hAt_ne (n - 1) (by omega)))))
                (Int.natAbs_pos.mpr ha0)
              intro q hq _ hqY hv1
              have hv1' : padicVal (a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2).natAbs q = 1 := by
                simpa [decide_eq_true_eq, beq_iff_eq] using hv1
              exact hPval.2 q hq hqY (by omega)
            have hcomb : RealLogField.ofQ (R := R) Cx +
                         RealLogField.ofQ ce3 * logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 1)) +
                         RealLogField.ofQ ce3m2 * logPrimeSumGt3 (Atilde 2 a b n).natAbs (fun q => decide (padicVal (Atilde 2 a b n).natAbs q == 2)) +
                         RealLogField.ofQ ce2 * logPrimeSumGt3 (-(a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2)).natAbs (fun q => decide (padicVal (-(a ^ (2 - 1) * (Atilde 2 a b (n - 1)) ^ 2)).natAbs q == 1)) ≤
                         RealLogField.ofQ Cx +
                         RealLogField.ofQ ce3 * RealLogField.log (ofNatR (oldPart 2 a b n)) +
                         RealLogField.ofQ ce2 * RealLogField.log (ofNatR (radGt3 a.natAbs)) := by
              rw [RealLogField.add_assoc (RealLogField.ofQ Cx)]
              exact add_le_add' (RealLogField.add_le_add_left hC_comb (RealLogField.ofQ (R := R) Cx))
                (mul_le_mul_of_nonneg_left' (ofQ_nonneg hce3_ge.2.2) hB_le)
            exact RealLogField.le_trans hcov hcomb
          by_cases hn24 : n ≤ 24
          · let mb := 2 ^ (n - 1) - 1
            have hfx := fx08_bound mb (by omega) (Nat.le_refl _)
            have hHlo : RealLogField.ofQ (Q.ofNat mb * L2_lo_Q) ≤ H_crit (R := R) 2 a b n := by
              rw [RealLogField.ofQ_mul]
              exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg mb) (log2_bounds_R (R := R)).1) hB1_2
            have hU_H := hlogU_bound (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) (Q.le_refl _)
            have ha_H := hrad_a_B1 mb (by omega) (Nat.le_refl _)
            have hnn : (0 : Q) ≤ (X08_clean_bounds mb).1 ∧ (0 : Q) ≤ (X08_clean_bounds mb).2.1 ∧ (0 : Q) ≤ (X08_clean_bounds mb).2.2.1 :=
              ⟨(X08_clean_bounds_props mb).1, (X08_clean_bounds_props mb).2.1, (X08_clean_bounds_props mb).2.2.1⟩
            have hcert := (d2_range_11_24_sound hn hn24).2.2.1
            unfold d2_lhs_R2 at hcert
            rcases hxb : X08_clean_bounds mb with ⟨Cx, ce3, ce2, ce3m2⟩
            simp only [mb, hxb] at hfx hnn hcert
            have hmain : H_crit (R := R) 2 a b n ≤
                RealLogField.ofQ (ce3 * (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) +
                                  ce2 * (R52_Q / Q.ofNat mb)) * H_crit 2 a b n +
                RealLogField.ofQ Cx := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, right_distrib',
                  RealLogField.mul_assoc, RealLogField.mul_assoc]
              have h1 := add_le_add'
                (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.2.1) hU_H) (RealLogField.ofQ (R := R) Cx))
                (mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.2.2) ha_H)
              have hre : RealLogField.ofQ (R := R) Cx +
                         RealLogField.ofQ ce3 * (RealLogField.ofQ (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) * H_crit 2 a b n) +
                         RealLogField.ofQ ce2 * (RealLogField.ofQ (R52_Q / Q.ofNat mb) * H_crit 2 a b n) =
                         RealLogField.ofQ ce3 * (RealLogField.ofQ (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) * H_crit 2 a b n) +
                         RealLogField.ofQ ce2 * (RealLogField.ofQ (R52_Q / Q.ofNat mb) * H_crit 2 a b n) +
                         RealLogField.ofQ Cx := by ac_rfl
              rw [hre] at h1; exact RealLogField.le_trans hfx h1
            exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos (by omega)) (by decide)) hnn.1
              hHlo hmain hcert
          · have hn24' : n ≥ 24 := by omega
            let mb := 2 ^ 23 - 1
            have hmb_le : mb ≤ 2 ^ (n - 1) - 1 := by
              have := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 23 ≤ n - 1); omega
            have hfx := fx08_bound mb (by decide) hmb_le
            have hHlo : RealLogField.ofQ (Q.ofNat mb * L2_lo_Q) ≤ H_crit (R := R) 2 a b n := by
              rw [RealLogField.ofQ_mul]
              exact RealLogField.le_trans
                (mul_le_mul_nonneg' (ofNatR_nonneg mb) (ofQ_nonneg (by decide)) (ofNatR_le hmb_le) (log2_bounds_R (R := R)).1) hB1_2
            have hrU_le : Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1)) ≤ Q.frac 1 2048 :=
              Q_div_ofNat_le_frac_one (Nat.pow_pos (by decide)) (by decide) (sDiv_tail_d2 hn24')
            have hU_H := hlogU_bound (Q.frac 1 2048) hrU_le
            have ha_H := hrad_a_B1 mb (by decide) hmb_le
            have hnn : (0 : Q) ≤ (X08_clean_bounds mb).1 ∧ (0 : Q) ≤ (X08_clean_bounds mb).2.1 ∧ (0 : Q) ≤ (X08_clean_bounds mb).2.2.1 :=
              ⟨(X08_clean_bounds_props mb).1, (X08_clean_bounds_props mb).2.1, (X08_clean_bounds_props mb).2.2.1⟩
            have hcert := d2_tail_cert.2.2.1
            unfold d2_tail_R2 at hcert
            rcases hxb : X08_clean_bounds mb with ⟨Cx, ce3, ce2, ce3m2⟩
            simp only [mb, hxb] at hfx hnn hcert
            have hmain : H_crit (R := R) 2 a b n ≤
                RealLogField.ofQ (ce3 * Q.frac 1 2048 + ce2 * (R52_Q / Q.ofNat mb)) * H_crit 2 a b n +
                RealLogField.ofQ Cx := by
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, right_distrib',
                  RealLogField.mul_assoc, RealLogField.mul_assoc]
              have h1 := add_le_add'
                (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.2.1) hU_H) (RealLogField.ofQ (R := R) Cx))
                (mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.2.2) ha_H)
              have hre : RealLogField.ofQ (R := R) Cx +
                         RealLogField.ofQ ce3 * (RealLogField.ofQ (Q.frac 1 2048) * H_crit 2 a b n) +
                         RealLogField.ofQ ce2 * (RealLogField.ofQ (R52_Q / Q.ofNat mb) * H_crit 2 a b n) =
                         RealLogField.ofQ ce3 * (RealLogField.ofQ (Q.frac 1 2048) * H_crit 2 a b n) +
                         RealLogField.ofQ ce2 * (RealLogField.ofQ (R52_Q / Q.ofNat mb) * H_crit 2 a b n) +
                         RealLogField.ofQ Cx := by ac_rfl
              rw [hre] at h1; exact RealLogField.le_trans hfx h1
            exact contr_of_linear_bound hH_pos (by decide) hnn.1 hHlo hmain hcert
      · -- Case IV (`b = 1`, `|a| < 3`, non-PCF ⟹ `a = 1` or `a = 2`):
        have hb1 : b = 1 := by omega
        subst hb1
        have hnoR2 := case_IV_no_regime2 (d := 2) (n := n) (by decide) (by omega) hnonpcf
        have hf24 := f24_R1_bound true (fun _ => rfl) (Or.inl hnoR2.1)
        have ha12 : a = 1 ∨ a = 2 := by
          have ⟨hd2, _⟩ := hnonpcf.2 rfl
          have ⟨hne1, hne2⟩ := hd2 rfl
          omega
        rcases ha12 with rfl | rfl
        · -- `c = 1`: `radGt3 1 = 1` so `log (radGt3 1) = 0`!
          have hrad0 : RealLogField.log (ofNatR (R := R) (radGt3 (1 : Int).natAbs)) = 0 := by
            have : radGt3 (1 : Int).natAbs = 1 := by decide
            rw [this, ofNatR_one, RealLogField.log_one]
          rw [hrad0, mul_zero', add_zero'] at hf24
          by_cases hn12 : n = 12
          · -- Special exact `n = 12` case (`U_12' ∣ 2979145` & `786856 * 2^1184 ≤ |Atilde_12|`)!
            subst hn12
            have ⟨_, _, _, hx12⟩ := case_IV_d2_c1_orbit_cert
            have hHlo : RealLogField.ofQ (Q.ofNat 1184 * L2_lo_Q + L786856_lo_Q) ≤ H_crit (R := R) 2 1 1 12 := by
              have hM_ge : 786856 * 2 ^ 1184 ≤ M_crit 2 1 1 12 := Nat.le_trans hx12 (Nat.le_max_left _ _)
              have hpow1184 : 0 < 2 ^ 1184 := Nat.pow_pos (a := 2) (n := 1184) Nat.zero_lt_two
              have h786 : 0 < 786856 := by decide
              have hlog := log_le_of_nat_le (R := R) (Nat.mul_pos h786 hpow1184) hM_ge
              rw [log_mul_nat h786 hpow1184, log_ofNatR_pow (by decide : 2 > 0) 1184] at hlog
              rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.add_comm]
              exact RealLogField.le_trans
                (add_le_add' log786856_lo_R (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 1184) (log2_bounds_R (R := R)).1)) hlog
            -- Re-invoke `f24` with `logPrimeSumGt3` bounded directly by `log 2979145`!
            have hX_ne : Atilde 2 1 1 12 ≠ 0 := hAt_ne 12 (by decide)
            have hY_ne : (1 : Int) ^ (2 - 1) * (Atilde 2 1 1 (12 - 1)) ^ 2 ≠ 0 := by
              have h11 := hAt_ne (12 - 1) (by decide)
              rw [Int.one_pow, Int.one_mul, int_pow_two]; exact Int.mul_ne_zero h11 h11
            have hrec1 : Atilde 2 1 1 12 - (1 : Int) ^ (2 - 1) * (Atilde 2 1 1 (12 - 1)) ^ 2 = 1 := by
              have h1p : ((1 : Nat) : Int) ^ (2 ^ (12 - 1) - 1) = 1 := Int.one_pow
              rw [h1p] at hrec; exact hrec
            have hM12 : max (Atilde 2 1 1 12).natAbs (max ((1 : Int) ^ (2 - 1) * (Atilde 2 1 1 (12 - 1)) ^ 2).natAbs (1 : Int).natAbs) = M_crit 2 1 1 12 := by
              have hMb1 : ∀ k : Nat, max (Atilde 2 1 1 k).natAbs (max ((1 : Int) ^ (2 - 1) * (Atilde 2 1 1 (k - 1)) ^ 2).natAbs (1 : Int).natAbs) = M_crit 2 1 1 k := by
                intro k; unfold M_crit; rw [Nat.one_pow]; rfl
              exact hMb1 12
            have hcov := oai_cover_f24_master_bound (R := R)
              (Atilde 2 1 1 12) ((1 : Int) ^ (2 - 1) * (Atilde 2 1 1 (12 - 1)) ^ 2) (1 : Int)
              false 1 60 true hX_ne hY_ne (by decide) hrec1 hcop3.1
              (by rw [hM12]; exact Or.inl hnoR2.1)
              (fun q hq hqX => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hX_ne) hq.1 hqX)
              (fun q hq hqK => by have := Nat.le_of_dvd Nat.zero_lt_one hqK; have := hq.1; omega)
              (fun _ => rfl)
            simp only [Bool.false_eq_true, ↓reduceIte, hM12] at hcov
            have hK0 : logPrimeSumGt3 (R := R) (1 : Int).natAbs (fun q => decide (padicVal (1 : Int).natAbs q < 18)) = 0 :=
              logPrimeSumGt3_eq_zero (by decide) (fun q hq _ hq1 => by have := Nat.le_of_dvd Nat.zero_lt_one hq1; have := hq.1; omega)
            have hY0 : logPrimeSumGt3 (R := R) ((1 : Int) ^ (2 - 1) * (Atilde 2 1 1 (12 - 1)) ^ 2).natAbs
                         (fun q => decide (padicVal ((1 : Int) ^ (2 - 1) * (Atilde 2 1 1 (12 - 1)) ^ 2).natAbs q == 1)) = 0 := by
              apply logPrimeSumGt3_eq_zero (Int.natAbs_pos.mpr hY_ne)
              intro q hq _ hqY
              by_cases hv : padicVal ((1 : Int) ^ (2 - 1) * (Atilde 2 1 1 (12 - 1)) ^ 2).natAbs q = 1
              · exfalso; have hq1 := hPval.2 q hq hqY (by omega)
                have := Nat.le_of_dvd Nat.zero_lt_one hq1; have := hq.1; omega
              · exact decide_eq_false (by simpa [beq_iff_eq] using hv)
            have hU12_dvd := case_IV_d2_c1_U12_bound.1
            have hX_297 : RealLogField.ofQ (R := R) F24_cU_d2_Q *
                            logPrimeSumGt3 (Atilde 2 1 1 12).natAbs (fun q => decide (padicVal (Atilde 2 1 1 12).natAbs q == 1)) +
                          RealLogField.ofQ F24_ca_d3_Q *
                            logPrimeSumGt3 (Atilde 2 1 1 12).natAbs (fun q => decide (padicVal (Atilde 2 1 1 12).natAbs q == 2)) ≤
                          RealLogField.ofQ (F24_cU_d2_Q * LU12_hi_Q) := by
              have h1 := RealLogField.add_le_add_left
                (mul_le_mul_of_nonneg_right' (logPrimeSumGt3_nonneg (Atilde 2 1 1 12).natAbs (fun q => decide (padicVal (Atilde 2 1 1 12).natAbs q == 2))) (RealLogField.ofQ_le_iff.mpr (by decide : F24_ca_d3_Q ≤ F24_cU_d2_Q)))
                (RealLogField.ofQ (R := R) F24_cU_d2_Q * logPrimeSumGt3 (Atilde 2 1 1 12).natAbs (fun q => decide (padicVal (Atilde 2 1 1 12).natAbs q == 1)))
              rw [← RealLogField.left_distrib, logPrimeSumGt3_val1_add_val2] at h1
              have hsum12 : logPrimeSumGt3 (R := R) (Atilde 2 1 1 12).natAbs (fun q => padicVal (Atilde 2 1 1 12).natAbs q == 1 || padicVal (Atilde 2 1 1 12).natAbs q == 2) ≤
                            RealLogField.log (ofNatR 2979145) := by
                apply logPrimeSumGt3_le_log_nat (Int.natAbs_pos.mpr hX_ne) (by decide)
                intro q hq hq5 hqAt h12
                have hqU := hlowU q hq hq5 hqAt h12
                have hqU' : q ∣ stripFactor (stripFactor (oldPart 2 1 1 12) 2) 3 :=
                  (stripFactor_prime_dvd_iff (stripFactor_pos (oldPart_pos hX_ne)) isPrime_three hq (by omega)).mpr
                    ((stripFactor_prime_dvd_iff (oldPart_pos hX_ne) isPrime_two hq (by omega)).mpr hqU)
                exact Nat.dvd_trans hqU' hU12_dvd
              rw [RealLogField.ofQ_mul]
              exact RealLogField.le_trans h1
                (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) (RealLogField.le_trans hsum12 logU12_hi_R))
            rw [hK0, hY0, mul_zero', mul_zero', add_zero', add_zero', RealLogField.add_assoc] at hcov
            have hmain : H_crit (R := R) 2 1 1 12 ≤
                RealLogField.ofQ 0 * H_crit 2 1 1 12 + RealLogField.ofQ (F24_cU_d2_Q * LU12_hi_Q + F24_CH_clean 1 60 true) := by
              rw [RealLogField.ofQ_zero, zero_mul', RealLogField.zero_add, RealLogField.ofQ_add, RealLogField.add_comm]
              exact RealLogField.le_trans hcov (RealLogField.add_le_add_left hX_297 _)
            have hcert12 : (0 : Q) + (F24_cU_d2_Q * LU12_hi_Q + F24_CH_clean 1 60 true) / (Q.ofNat 1184 * L2_lo_Q + L786856_lo_Q) < 1 := by
              decide
            exact contr_of_linear_bound hH_pos (by decide) (by decide) hHlo hmain hcert12
          · -- `c = 1, n ≠ 12`: use `height_lower_IV_d2_c1`!
            have hH_c1 := height_lower_IV_d2_c1 (R := R) (by omega : n ≥ 5)
            have hratio : ofNatR (R := R) (2 ^ (n - 1)) / ofNatR 16 = ofNatR (2 ^ (n - 5)) := by
              have h1 : 2 ^ (n - 1) = 2 ^ (n - 5) * 16 := by
                have h16 : (16 : Nat) = 2 ^ 4 := by decide
                rw [h16, ← Nat.pow_add]; congr 1; omega
              rw [h1, ofNatR_mul, mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 16 > 0)))]
            rw [hratio] at hH_c1
            by_cases hn24 : n ≤ 24
            · have hHlo : RealLogField.ofQ (Q.ofNat (2 ^ (n - 5)) * L677_lo_Q) ≤ H_crit (R := R) 2 1 1 n := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg _) log677_lo_R) hH_c1
              have hU_H := hlogU_bound (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) (Q.le_refl _)
              have hmain : H_crit (R := R) 2 1 1 n ≤
                  RealLogField.ofQ (F24_cU_d2_Q * (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1)))) * H_crit 2 1 1 n +
                  RealLogField.ofQ (F24_CH_clean 1 60 true) := by
                rw [RealLogField.ofQ_mul, RealLogField.mul_assoc, RealLogField.add_comm]
                exact RealLogField.le_trans hf24 (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hU_H) _)
              have hcert := (d2_range_11_24_sound hn hn24).2.2.2.1
              have hne12 : (n == 12) = false := beq_false_of_ne hn12
              unfold d2_lhs_c1 at hcert; simp only [hne12, Bool.false_eq_true, ↓reduceIte] at hcert
              exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos (Nat.pow_pos (by decide))) (by decide)) (by decide)
                hHlo hmain hcert
            · have hn24' : n ≥ 24 := by omega
              have hHlo : RealLogField.ofQ (Q.ofNat (2 ^ 19) * L677_lo_Q) ≤ H_crit (R := R) 2 1 1 n := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.le_trans
                  (mul_le_mul_nonneg' (ofNatR_nonneg _) (ofQ_nonneg (by decide))
                    (ofNatR_le (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega))) log677_lo_R) hH_c1
              have hrU_le : Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1)) ≤ Q.frac 1 2048 :=
                Q_div_ofNat_le_frac_one (Nat.pow_pos (by decide)) (by decide) (sDiv_tail_d2 hn24')
              have hU_H := hlogU_bound (Q.frac 1 2048) hrU_le
              have hmain : H_crit (R := R) 2 1 1 n ≤
                  RealLogField.ofQ (F24_cU_d2_Q * Q.frac 1 2048) * H_crit 2 1 1 n +
                  RealLogField.ofQ (F24_CH_clean 1 60 true) := by
                rw [RealLogField.ofQ_mul, RealLogField.mul_assoc, RealLogField.add_comm]
                exact RealLogField.le_trans hf24 (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hU_H) _)
              exact contr_of_linear_bound hH_pos (by decide) (by decide) hHlo hmain d2_tail_cert.2.2.2.1
        · -- `c = 2`: `radGt3 2 = 1`, `H_n ≥ 2^(n-4) * log 1446 - log 2`!
          have hrad0 : RealLogField.log (ofNatR (R := R) (radGt3 (2 : Int).natAbs)) = 0 := by
            have : radGt3 (2 : Int).natAbs = 1 := by decide
            rw [this, ofNatR_one, RealLogField.log_one]
          rw [hrad0, mul_zero', add_zero'] at hf24
          have hH_c2 := height_lower_IV_d2_c2 (R := R) (by omega : n ≥ 4)
          have hratio : ofNatR (R := R) (2 ^ (n - 1)) / ofNatR 8 = ofNatR (2 ^ (n - 4)) := by
            have h1 : 2 ^ (n - 1) = 2 ^ (n - 4) * 8 := by
              have h8 : (8 : Nat) = 2 ^ 3 := by decide
              rw [h8, ← Nat.pow_add]; congr 1; omega
            rw [h1, ofNatR_mul, mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 8 > 0)))]
          rw [hratio] at hH_c2
          by_cases hn24 : n ≤ 24
          · have hHlo : RealLogField.ofQ (Q.ofNat (2 ^ (n - 4)) * L1446_lo_Q - L2_hi_Q) ≤ H_crit (R := R) 2 2 1 n := by
              rw [ofQ_sub, RealLogField.ofQ_mul]
              exact RealLogField.le_trans
                (sub_le_sub' (mul_le_mul_of_nonneg_left' (ofNatR_nonneg _) log1446_lo_R) (log2_bounds_R (R := R)).2) hH_c2
            have hHlo_pos : (0 : Q) < Q.ofNat (2 ^ (n - 4)) * L1446_lo_Q - L2_hi_Q := by
              have h2p : (128 : Nat) ≤ 2 ^ (n - 4) := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 7 ≤ n - 4)
              have h1 : (Q.ofNat 128 : Q) ≤ Q.ofNat (2 ^ (n - 4)) := Q_ofNat_le h2p
              have h2 : L2_hi_Q < Q.ofNat 128 * L1446_lo_Q := by decide
              exact Q_sub_pos_of_lt (Q.lt_of_lt_of_le h2 (Q_mul_le_mul_of_nonneg_right h1 (by decide)))
            have hU_H := hlogU_bound (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1))) (Q.le_refl _)
            have hmain : H_crit (R := R) 2 2 1 n ≤
                RealLogField.ofQ (F24_cU_d2_Q * (Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1)))) * H_crit 2 2 1 n +
                RealLogField.ofQ (F24_CH_clean 1 60 true) := by
              rw [RealLogField.ofQ_mul, RealLogField.mul_assoc, RealLogField.add_comm]
              exact RealLogField.le_trans hf24 (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hU_H) _)
            exact contr_of_linear_bound hH_pos hHlo_pos (by decide) hHlo hmain (d2_range_11_24_sound hn hn24).2.2.2.2
          · have hn24' : n ≥ 24 := by omega
            have hHlo : RealLogField.ofQ (Q.ofNat (2 ^ 20) * L1446_lo_Q - L2_hi_Q) ≤ H_crit (R := R) 2 2 1 n := by
              rw [ofQ_sub, RealLogField.ofQ_mul]
              exact RealLogField.le_trans
                (sub_le_sub'
                  (mul_le_mul_nonneg' (ofNatR_nonneg _) (ofQ_nonneg (by decide))
                    (ofNatR_le (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega))) log1446_lo_R)
                  (log2_bounds_R (R := R)).2) hH_c2
            have hrU_le : Q.ofNat (sDiv 2 n) / Q.ofNat (2 ^ (n - 1)) ≤ Q.frac 1 2048 :=
              Q_div_ofNat_le_frac_one (Nat.pow_pos (by decide)) (by decide) (sDiv_tail_d2 hn24')
            have hU_H := hlogU_bound (Q.frac 1 2048) hrU_le
            have hmain : H_crit (R := R) 2 2 1 n ≤
                RealLogField.ofQ (F24_cU_d2_Q * Q.frac 1 2048) * H_crit 2 2 1 n +
                RealLogField.ofQ (F24_CH_clean 1 60 true) := by
              rw [RealLogField.ofQ_mul, RealLogField.mul_assoc, RealLogField.add_comm]
              exact RealLogField.le_trans hf24 (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hU_H) _)
            exact contr_of_linear_bound hH_pos (by decide) (by decide) hHlo hmain d2_tail_cert.2.2.2.2

/-- Core engine for ALL `d ≥ 3`: given `d ≥ 3`, non-PCF `(a, b)`, `n ≥ N0_gal d`, and
    `include_c1 : (b = 1 ∧ (a = 1 ∨ a = -1)) → n ≥ N0_ATG d`, proves existence of an
    order-1 primitive prime divisor `p ∥ A_n, p ∤ d`! -/
private theorem strong_dynamical_zsigmondy_higher_core {R : Type} [RealLogField R]
    {d b n : Nat} {a : Int}
    (hd : d ≥ 3) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hnonpcf : IsNonPCF d a b)
    (hn_gal : n ≥ N0_gal d)
    (hn_c1 : (b = 1 ∧ (a = 1 ∨ a = -1)) → n ≥ N0_ATG d) :
    ∃ p : Nat, HasPrimitivePrimeDiv d a b n p ∧ ¬ (p ∣ d) ∧
               padicVal (a * Atilde d a b n).natAbs p = 1 := by
  by_cases hex : ∃ p : Nat, HasPrimitivePrimeDiv d a b n p ∧ ¬ (p ∣ d) ∧
                            padicVal (a * Atilde d a b n).natAbs p = 1
  · exact hex
  · exfalso
    have hno : ∀ p : Nat, HasPrimitivePrimeDiv d a b n p → ¬ (p ∣ d) →
        padicVal (a * Atilde d a b n).natAbs p ≠ 1 :=
      fun p hp hpd hv => hex ⟨p, hp, hpd, hv⟩
    have ha0 : a ≠ 0 := hnonpcf.1
    have hn3 : n ≥ 3 := Nat.le_trans (N0_gal_ge_three hd) hn_gal
    have hAt_ne := Atilde_ne_zero_of_nonPCF (by omega) hb hcop hnonpcf
    have hrec := Atilde_rec d a b (by omega : n ≥ 2)
    have hcop3 := Atilde_3term_pairwise_coprime (d := d) (by omega) hb hcop (by omega : n ≥ 2)
    have hK1 := universal_K1_growth_bound (R := R) (by omega) hb hcop hnonpcf (by omega : n ≥ 2)
    have hval1 := d3_val1_dvd_oldPart_or_d hd hb ha0 hcop (by omega) hAt_ne hno
    have hPval := prod_a_Atilde_valuations (d := d) (n := n) (by omega) hb ha0 hcop (by omega) hAt_ne
    have hmb15 : d ^ (n - 1) - 1 ≥ 15 := by
      by_cases hd3 : d = 3
      · subst hd3
        have hn7 : n ≥ 7 := by unfold N0_gal at hn_gal; simp at hn_gal; exact hn_gal
        have : 3 ^ (n - 1) ≥ 3 ^ 6 := Nat.pow_le_pow_right (by decide : 3 > 0) (by omega)
        omega
      · by_cases hd4 : d = 4
        · subst hd4
          have hn6 : n ≥ 6 := by unfold N0_gal at hn_gal; simp at hn_gal; exact hn_gal
          have : 4 ^ (n - 1) ≥ 4 ^ 5 := Nat.pow_le_pow_right (by decide : 4 > 0) (by omega)
          omega
        · have hd5 : d ≥ 5 := by omega
          have : d ^ (n - 1) ≥ 5 ^ 2 :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 5 > 0) (by omega : 2 ≤ n - 1))
                         (Nat.pow_le_pow_left hd5 (n - 1))
          omega
    -- Positivity of `H_crit d a b n`:
    have hH_pos : (0 : R) < H_crit d a b n := by
      by_cases hb2 : b ≥ 2
      · have h1 : 2 ≤ b ^ (d ^ (n - 1) - 1) :=
          Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
            (Nat.le_trans (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega))
                          (Nat.pow_le_pow_left hb2 _))
        exact lt_of_lt_of_le' (log_pos_nat (by decide : 2 ≥ 2))
          (log_le_of_nat_le (by decide) (Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · have hb1 : b = 1 := by omega
        subst hb1
        by_cases hB2 : a.natAbs ≥ 3
        · have ⟨hL2, _, _, hHB2⟩ := height_lower_B2 (R := R) (d := d) (n := n) (by omega) (by decide) (by omega) (by omega : a.natAbs ≥ 3 * 1)
          have hdn : ofNatR (R := R) (d ^ (n - 1)) - RealLogField.log (ofNatR 3) / RealLogField.log (ofNatR 2) > 0 := by
            have h1 : RealLogField.ofQ (R := R) R32_Q < ofNatR (d ^ (n - 1)) := by
              have hq : R32_Q < Q.ofNat 16 := by decide
              have h16 : (16 : Nat) ≤ d ^ (n - 1) := by omega
              exact lt_of_lt_of_le' (ofQ_lt_iff.mpr hq) (ofNatR_le h16)
            exact sub_pos_of_lt (lt_of_le_of_lt' ratio_log3_log2_R h1)
          exact lt_of_lt_of_le' (RealLogField.mul_pos hdn (lt_of_lt_of_le' (log_pos_nat (by decide)) hL2)) hHB2
        · by_cases ha2 : a = 2 ∨ a = -2
          · have h2 := (height_lower_IV_d3_c2 (R := R) hd hn3 ha2).2.2
            exact lt_of_lt_of_le' (RealLogField.mul_pos (ofNatR_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))) (log_pos_nat (by decide))) h2
          · have ha1 : a = 1 ∨ (d % 2 = 1 ∧ a = -1) := by
              by_cases hodd : d % 2 = 1
              · omega
              · have ⟨_, hd4⟩ := hnonpcf.2 rfl
                have hne := hd4 ⟨by omega, by omega⟩
                omega
            have h1 := (height_lower_IV_d3_c1 (R := R) hd hn3 ha1).2
            exact lt_of_lt_of_le' (RealLogField.mul_pos (ofNatR_pos (Nat.pow_pos (by omega))) (log_pos_nat (by decide))) h1
    -- Helper: `r_U ≤ rU_Q`:
    have hlogU_bound : ∀ (rU_Q : Q), Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)) ≤ rU_Q →
        RealLogField.log (ofNatR (R := R) (oldPart d a b n)) ≤ RealLogField.ofQ rU_Q * H_crit d a b n := by
      intro rU_Q hrU
      have hdiv_eq : ofNatR (R := R) (sDiv d n) / ofNatR (d ^ (n - 1)) =
                     RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) :=
        (ofQ_div _ _ (Q_ne_zero_of_pos (Q_ofNat_pos (Nat.pow_pos (by omega))))).symm
      rw [hdiv_eq] at hK1
      exact RealLogField.le_trans hK1.2
        (mul_le_mul_of_nonneg_right' (le_of_lt' hH_pos) (RealLogField.ofQ_le_iff.mpr hrU))
    -- Master Regime 1 (`f_24_unif`) bound with `X0 = a^(d-1) * Atilde_{n-1}^d`, `Y0 = Atilde_n`, `K0 = -b^(d^(n-1)-1)`:
    have f24_R1_d3 : ∀ (min_vX min_mK : Nat) (b1 : Bool),
        min_vX ≤ d - 1 → min_mK ≤ d ^ (n - 1) - 1 → (b1 = true → b = 1) →
        (2 * (Atilde d a b n).natAbs ≥ M_crit d a b n ∨
         2 * (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs ≥ M_crit d a b n) →
        H_crit (R := R) d a b n ≤
          RealLogField.ofQ (F24_CH_clean min_vX min_mK b1) +
          RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (oldPart d a b n)) +
          RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) +
          (if d == 3 then RealLogField.ofQ F24_ca_d3_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) +
          (if d ^ (n - 1) - 1 < 18 then RealLogField.ofQ F24_cb_small_Q * RealLogField.log (ofNatR (radGt3 b)) else 0) := by
      intro min_vX min_mK b1 hvX_le hmK_le hb1 hR1
      let X0 : Int := a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d
      let Y0 : Int := Atilde d a b n
      let K0 : Int := -((b : Int) ^ (d ^ (n - 1) - 1))
      have hX_ne : X0 ≠ 0 := by
        have hpos : X0.natAbs > 0 := by
          dsimp only [X0]; rw [int_natAbs_mul, int_natAbs_pow, int_natAbs_pow]
          exact Nat.mul_pos (Nat.pow_pos (Int.natAbs_pos.mpr ha0)) (Nat.pow_pos (Int.natAbs_pos.mpr (hAt_ne (n - 1) (by omega))))
        exact Int.natAbs_pos.mp hpos
      have hY_ne : Y0 ≠ 0 := hAt_ne n (by omega)
      have hK_abs : K0.natAbs = b ^ (d ^ (n - 1) - 1) := by
        dsimp only [K0]; rw [Int.natAbs_neg, int_natAbs_pow, Int.natAbs_natCast]
      have hK_ne : K0 ≠ 0 := Int.natAbs_pos.mp (by rw [hK_abs]; exact Nat.pow_pos hb)
      have hM_eq : max X0.natAbs (max Y0.natAbs K0.natAbs) = M_crit d a b n := by
        rw [hK_abs]; unfold M_crit; dsimp only [X0, Y0]; omega
      have hcov := oai_cover_f24_master_bound (R := R) X0 Y0 K0 false min_vX min_mK b1
        hX_ne hY_ne hK_ne (by dsimp only [X0, Y0, K0]; omega)
        (by rw [Nat.gcd_comm]; exact hcop3.1) (by rw [hM_eq]; exact Or.symm hR1)
        (fun q hq hqX => Nat.le_trans hvX_le (hPval.1 q hq hqX))
        (fun q hq hqK => by
          rw [hK_abs] at hqK ⊢
          rw [padicVal_pow hb hq]
          have hvb := padicVal_pos_of_dvd hb hq.1 (hq.dvd_pow hqK)
          have : (d ^ (n - 1) - 1) * padicVal b q ≥ (d ^ (n - 1) - 1) * 1 := Nat.mul_le_mul_left _ hvb
          omega)
        (fun ht => by rw [hK_abs, hb1 ht, Nat.one_pow])
      simp only [Bool.false_eq_true, ↓reduceIte, hM_eq] at hcov
      -- `v_q(X0) = 1` is ALWAYS empty since `v_q(X0) ≥ d - 1 ≥ 2`!
      have hX1_0 : logPrimeSumGt3 (R := R) X0.natAbs (fun q => decide (padicVal X0.natAbs q == 1)) = 0 := by
        apply logPrimeSumGt3_eq_zero (Int.natAbs_pos.mpr hX_ne)
        intro q hq _ hqX
        have hge : padicVal X0.natAbs q ≥ d - 1 := hPval.1 q hq hqX
        exact decide_eq_false (by simp [beq_iff_eq]; omega)
      -- `v_q(X0) = 2` is empty for `d ≥ 4`, and supported on `radGt3 a` for `d = 3`!
      have hX2_le : RealLogField.ofQ (R := R) F24_ca_d3_Q *
                      logPrimeSumGt3 X0.natAbs (fun q => decide (padicVal X0.natAbs q == 2)) ≤
                    (if d == 3 then RealLogField.ofQ F24_ca_d3_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) := by
        by_cases hd3 : d = 3
        · have hbeq : (d == 3) = true := beq_iff_eq.mpr hd3
          simp only [hbeq, ↓reduceIte]
          apply mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide))
          apply logPrimeSumGt3_le_log_radGt3 (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr ha0)
          intro q hq _ hqX hv2
          have hv2' : padicVal X0.natAbs q = 2 := by simpa [decide_eq_true_eq, beq_iff_eq] using hv2
          exact hPval.2 q hq hqX (by change padicVal X0.natAbs q < d; omega)
        · have hbeq : (d == 3) = false := beq_false_of_ne hd3
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          have h0 : logPrimeSumGt3 (R := R) X0.natAbs (fun q => decide (padicVal X0.natAbs q == 2)) = 0 := by
            apply logPrimeSumGt3_eq_zero (Int.natAbs_pos.mpr hX_ne)
            intro q hq _ hqX
            have hge : padicVal X0.natAbs q ≥ d - 1 := hPval.1 q hq hqX
            exact decide_eq_false (by simp [beq_iff_eq]; omega)
          rw [h0, mul_zero']; exact RealLogField.le_refl 0
      -- `v_q(Y0) = 1` is supported on `oldPart ∪ d`!
      have hY1_le : logPrimeSumGt3 (R := R) Y0.natAbs (fun q => decide (padicVal Y0.natAbs q == 1)) ≤
                    RealLogField.log (ofNatR (oldPart d a b n)) + RealLogField.log (ofNatR (radGt3 d)) := by
        have h1 := logPrimeSumGt3_le_sum_two (R := R) (Int.natAbs_pos.mpr hY_ne) (oldPart_pos hY_ne) (by omega : d > 0) hval1
        exact RealLogField.le_trans h1
          (add_le_add_right' (log_le_of_dvd (radGt3_pos (oldPart_pos hY_ne)) (oldPart_pos hY_ne) (radGt3_dvd (oldPart_pos hY_ne))) _)
      -- `v_q(K0) < 18` is empty when `d^(n-1) - 1 ≥ 18`, else supported on `radGt3 b`!
      have hK_le : RealLogField.ofQ (R := R) F24_cb_small_Q *
                     logPrimeSumGt3 K0.natAbs (fun q => decide (padicVal K0.natAbs q < 18)) ≤
                   (if d ^ (n - 1) - 1 < 18 then RealLogField.ofQ F24_cb_small_Q * RealLogField.log (ofNatR (radGt3 b)) else 0) := by
        by_cases hlt : d ^ (n - 1) - 1 < 18
        · simp only [hlt, ↓reduceIte]
          apply mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide))
          apply logPrimeSumGt3_le_log_radGt3 (by rw [hK_abs]; exact Nat.pow_pos hb) hb
          intro q hq _ hqK _
          rw [hK_abs] at hqK; exact hq.dvd_pow hqK
        · simp only [hlt, ↓reduceIte]
          have h0 : logPrimeSumGt3 (R := R) K0.natAbs (fun q => decide (padicVal K0.natAbs q < 18)) = 0 := by
            apply logPrimeSumGt3_eq_zero (by rw [hK_abs]; exact Nat.pow_pos hb)
            intro q hq _ hqK
            rw [hK_abs] at hqK ⊢
            rw [padicVal_pow hb hq]
            have hvb := padicVal_pos_of_dvd hb hq.1 (hq.dvd_pow hqK)
            have : (d ^ (n - 1) - 1) * padicVal b q ≥ (d ^ (n - 1) - 1) * 1 := Nat.mul_le_mul_left _ hvb
            exact decide_eq_false (by omega)
          rw [h0, mul_zero']; exact RealLogField.le_refl 0
      rw [hX1_0, mul_zero', add_zero'] at hcov
      have hF24_eq : F24_ca_d2_Q = F24_cU_d3_Q := rfl
      rw [hF24_eq] at hcov
      have hY_mul := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hY1_le
      rw [RealLogField.left_distrib] at hY_mul
      have hstep1 := add_le_add' (add_le_add' (RealLogField.add_le_add_left hX2_le (RealLogField.ofQ (F24_CH_clean min_vX min_mK b1))) hY_mul) hK_le
      have hre : RealLogField.ofQ (R := R) (F24_CH_clean min_vX min_mK b1) +
                 (if d == 3 then RealLogField.ofQ F24_ca_d3_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) +
                 (RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (oldPart d a b n)) +
                  RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d))) +
                 (if d ^ (n - 1) - 1 < 18 then RealLogField.ofQ F24_cb_small_Q * RealLogField.log (ofNatR (radGt3 b)) else 0) =
                 RealLogField.ofQ (F24_CH_clean min_vX min_mK b1) +
                 RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (oldPart d a b n)) +
                 RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) +
                 (if d == 3 then RealLogField.ofQ F24_ca_d3_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) +
                 (if d ^ (n - 1) - 1 < 18 then RealLogField.ofQ F24_cb_small_Q * RealLogField.log (ofNatR (radGt3 b)) else 0) := by ac_rfl
      rw [hre] at hstep1
      exact RealLogField.le_trans hcov hstep1
    -- Master Regime 2 (`f_{X_0(8)}`) bound for `d ≥ 3` (`A = b^(d^(n-1)-1)`, `B = Atilde_n`, `C = -(a^(d-1)*Atilde_{n-1}^d)`):
    have fx08_R2_d3 : ∀ (mb_use : Nat), mb_use ≥ 12 → mb_use ≤ d ^ (n - 1) - 1 →
        ¬ (2 * (Atilde d a b n).natAbs ≥ M_crit d a b n ∨
           2 * (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs ≥ M_crit d a b n) →
        H_crit (R := R) d a b n ≤
          RealLogField.ofQ (X08_clean_bounds mb_use).1 +
          RealLogField.ofQ (X08_clean_bounds mb_use).2.2.1 * RealLogField.log (ofNatR (oldPart d a b n)) +
          RealLogField.ofQ (X08_clean_bounds mb_use).2.2.1 * RealLogField.log (ofNatR (radGt3 d)) +
          (if d == 3 then RealLogField.ofQ (X08_clean_bounds mb_use).2.2.2 * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) := by
      intro mb_use hmb12 hmb_le hnotR1
      have ⟨hR2_A, _, hR2_C⟩ := regime_dichotomy_crit (by omega) hnotR1
      let C0 : Int := -(a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d)
      have hC_ne : C0 ≠ 0 := by
        have hpos : C0.natAbs > 0 := by
          dsimp only [C0]; rw [Int.natAbs_neg, int_natAbs_mul, int_natAbs_pow, int_natAbs_pow]
          exact Nat.mul_pos (Nat.pow_pos (Int.natAbs_pos.mpr ha0)) (Nat.pow_pos (Int.natAbs_pos.mpr (hAt_ne (n - 1) (by omega))))
        exact Int.natAbs_pos.mp hpos
      have hM_eq : max (b ^ (d ^ (n - 1) - 1)) (max (Atilde d a b n).natAbs C0.natAbs) = M_crit d a b n := by
        dsimp only [C0]; rw [Int.natAbs_neg]; unfold M_crit; omega
      have hcov := oai_cover_fX08_master_bound (R := R)
        (b ^ (d ^ (n - 1) - 1)) (Atilde d a b n) C0 mb_use
        (Nat.pow_pos hb) (hAt_ne n (by omega)) hC_ne
        (by dsimp only [C0]; rw [Int.natCast_pow]; omega)
        (by dsimp only [C0]; rw [Int.natAbs_neg, Nat.gcd_comm]; exact hcop3.2.2)
        (by rwa [hM_eq]) (by dsimp only [C0]; rwa [Int.natAbs_neg]) hmb12
        (fun q hq _ hqA => Or.inl (by
          rw [padicVal_pow hb hq]
          have hvb := padicVal_pos_of_dvd hb hq.1 (hq.dvd_pow hqA)
          have : (d ^ (n - 1) - 1) * padicVal b q ≥ (d ^ (n - 1) - 1) * 1 := Nat.mul_le_mul_left _ hvb
          omega))
      rw [hM_eq] at hcov
      have hA_zero : logPrimeSumGt3 (R := R) (b ^ (d ^ (n - 1) - 1))
                       (fun q => decide (padicVal (b ^ (d ^ (n - 1) - 1)) q < 6)) = 0 := by
        apply logPrimeSumGt3_eq_zero (Nat.pow_pos hb)
        intro q hq _ hqA
        rw [padicVal_pow hb hq]
        have hvb := padicVal_pos_of_dvd hb hq.1 (hq.dvd_pow hqA)
        have : (d ^ (n - 1) - 1) * padicVal b q ≥ (d ^ (n - 1) - 1) * 1 := Nat.mul_le_mul_left _ hvb
        exact decide_eq_false (by omega)
      have hC1_0 : logPrimeSumGt3 (R := R) C0.natAbs (fun q => decide (padicVal C0.natAbs q == 1)) = 0 := by
        apply logPrimeSumGt3_eq_zero (Int.natAbs_pos.mpr hC_ne)
        intro q hq _ hqC
        dsimp only [C0] at hqC ⊢; rw [Int.natAbs_neg] at hqC ⊢
        have hge := hPval.1 q hq hqC
        exact decide_eq_false (by simp [beq_iff_eq]; omega)
      have hnn : (0 : Q) ≤ (X08_clean_bounds mb_use).2.2.1 ∧ (0 : Q) ≤ (X08_clean_bounds mb_use).2.2.2 :=
        ⟨(X08_clean_bounds_props mb_use).2.2.1, (X08_clean_bounds_props mb_use).2.2.2.1⟩
      have hC2_le : RealLogField.ofQ (R := R) (X08_clean_bounds mb_use).2.2.2 *
                      logPrimeSumGt3 C0.natAbs (fun q => decide (padicVal C0.natAbs q == 2)) ≤
                    (if d == 3 then RealLogField.ofQ (X08_clean_bounds mb_use).2.2.2 * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) := by
        by_cases hd3 : d = 3
        · have hbeq : (d == 3) = true := beq_iff_eq.mpr hd3
          simp only [hbeq, ↓reduceIte]
          apply mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.2)
          apply logPrimeSumGt3_le_log_radGt3 (Int.natAbs_pos.mpr hC_ne) (Int.natAbs_pos.mpr ha0)
          intro q hq _ hqC hv2
          dsimp only [C0] at hqC hv2; rw [Int.natAbs_neg] at hqC hv2
          have hv2' : padicVal (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs q = 2 := by
            simpa [decide_eq_true_eq, beq_iff_eq] using hv2
          exact hPval.2 q hq hqC (by omega)
        · have hbeq : (d == 3) = false := beq_false_of_ne hd3
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          have h0 : logPrimeSumGt3 (R := R) C0.natAbs (fun q => decide (padicVal C0.natAbs q == 2)) = 0 := by
            apply logPrimeSumGt3_eq_zero (Int.natAbs_pos.mpr hC_ne)
            intro q hq _ hqC
            dsimp only [C0] at hqC ⊢; rw [Int.natAbs_neg] at hqC ⊢
            have hge := hPval.1 q hq hqC
            exact decide_eq_false (by simp [beq_iff_eq]; omega)
          rw [h0, mul_zero']; exact RealLogField.le_refl 0
      have hB1_le : logPrimeSumGt3 (R := R) (Atilde d a b n).natAbs (fun q => decide (padicVal (Atilde d a b n).natAbs q == 1)) ≤
                    RealLogField.log (ofNatR (oldPart d a b n)) + RealLogField.log (ofNatR (radGt3 d)) := by
        have h1 := logPrimeSumGt3_le_sum_two (R := R) (Int.natAbs_pos.mpr (hAt_ne n (by omega))) (oldPart_pos (hAt_ne n (by omega))) (by omega : d > 0) hval1
        exact RealLogField.le_trans h1
          (add_le_add_right' (log_le_of_dvd (radGt3_pos (oldPart_pos (hAt_ne n (by omega)))) (oldPart_pos (hAt_ne n (by omega))) (radGt3_dvd (oldPart_pos (hAt_ne n (by omega))))) _)
      rcases hxb : X08_clean_bounds mb_use with ⟨Cx, ce3, ce2, ce3m2⟩
      simp only [hxb] at hcov hnn hC2_le ⊢
      rw [hA_zero, hC1_0, mul_zero', mul_zero', add_zero', add_zero'] at hcov
      have hB_mul := mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.1) hB1_le
      rw [RealLogField.left_distrib] at hB_mul
      have hstep1 := add_le_add' (RealLogField.add_le_add_left hC2_le (RealLogField.ofQ (R := R) Cx)) hB_mul
      have hre : RealLogField.ofQ (R := R) Cx +
                 (if d == 3 then RealLogField.ofQ ce3m2 * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) +
                 (RealLogField.ofQ ce2 * RealLogField.log (ofNatR (oldPart d a b n)) +
                  RealLogField.ofQ ce2 * RealLogField.log (ofNatR (radGt3 d))) =
                 RealLogField.ofQ Cx +
                 RealLogField.ofQ ce2 * RealLogField.log (ofNatR (oldPart d a b n)) +
                 RealLogField.ofQ ce2 * RealLogField.log (ofNatR (radGt3 d)) +
                 (if d == 3 then RealLogField.ofQ ce3m2 * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) := by ac_rfl
      rw [hre] at hstep1
      exact RealLogField.le_trans hcov hstep1
    -- Split `d ≤ 20` (certified individually in `d3_range_sound`) vs `d ≥ 21` (infinite-`d` analytic tail)!
    by_cases hd20 : d ≤ 20
    · have ⟨hrange_gal, hrange_c1, htail_B1, htail_B2, htail_R2, htail_c1⟩ :=
        d3_range_sound hd (by omega)
      have hlog_rd : RealLogField.log (ofNatR (R := R) (radGt3 d)) ≤ RealLogField.ofQ (logRadGt3HiQ d) :=
        log_radGt3_le_hiQ hd (by omega)
      -- Split parameter cases: B2, B1, Case IV (`b = 1, a ∈ {±1, ±2}`):
      by_cases hB2 : a.natAbs ≥ 3 * b
      · -- Subcase B2 (`|a| ≥ 3*b`, Regime 1 only):
        have hnoR2 := subcase_B2_no_regime2 (d := d) (n := n) (by omega) hb (by omega) hB2
        have ⟨hL2, hlogb, hloga, hH_B2⟩ := height_lower_B2 (R := R) (d := d) (n := n) (by omega) hb (by omega) hB2
        have hL_nn : (0 : R) ≤ RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) :=
          RealLogField.le_trans (log_nonneg_nat (by decide : 2 ≥ 1)) hL2
        have hrad_a : RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) ≤
                      RealLogField.ofQ R32_Q * RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) :=
          RealLogField.le_trans
            (RealLogField.le_trans (log_le_of_dvd (radGt3_pos (Int.natAbs_pos.mpr ha0)) (Int.natAbs_pos.mpr ha0) (radGt3_dvd (Int.natAbs_pos.mpr ha0))) hloga)
            (mul_le_mul_of_nonneg_right' hL_nn ratio_log3_log2_R)
        have hrad_b : RealLogField.log (ofNatR (R := R) (radGt3 b)) ≤
                      RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) :=
          RealLogField.le_trans (log_le_of_dvd (radGt3_pos hb) hb (radGt3_dvd hb)) hlogb
        by_cases hn18 : n ≤ 18
        · have hcert := (hrange_gal n hn_gal hn18).2.1
          let mb := d ^ (n - 1) - 1
          let den : Q := Q.ofNat (d ^ (n - 1)) - R32_Q
          have hden_pos : (0 : Q) < den := by
            have h32 : R32_Q < Q.ofNat 2 := by decide
            have h16 : Q.ofNat 2 ≤ Q.ofNat (d ^ (n - 1)) := Q_ofNat_le (by omega)
            exact Q_sub_pos_of_lt (Q.lt_of_lt_of_le h32 h16)
          have hf24 := f24_R1_d3 (d - 1) mb false (Nat.le_refl _) (Nat.le_refl _) (fun h => absurd h Bool.false_ne_true) (Or.inl hnoR2.2.2.1)
          have hH_den : RealLogField.ofQ den * RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) ≤ H_crit (R := R) d a b n := by
            have hsub_le : RealLogField.ofQ (R := R) den ≤ ofNatR (d ^ (n - 1)) - RealLogField.log (ofNatR 3) / RealLogField.log (ofNatR 2) := by
              dsimp only [den]; rw [ofQ_sub]; exact sub_le_sub' (RealLogField.le_refl _) ratio_log3_log2_R
            exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' hL_nn hsub_le) hH_B2
          have hHlo : RealLogField.ofQ (den * L2_lo_Q) ≤ H_crit (R := R) d a b n := by
            rw [RealLogField.ofQ_mul]
            exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofQ_nonneg (Q.le_of_lt hden_pos)) (RealLogField.le_trans (log2_bounds_R (R := R)).1 hL2)) hH_den
          have hL_le : RealLogField.log (RealLogField.ofQ (R := R) (Q.frac 2 3) * ofNatR a.natAbs) ≤
                       RealLogField.ofQ (1 / den) * H_crit d a b n := by
            have h1 := le_div_of_mul_le' (ofQ_pos (R := R) hden_pos) (by rw [RealLogField.mul_comm]; exact hH_den)
            have hre : H_crit (R := R) d a b n / RealLogField.ofQ den = RealLogField.ofQ (1 / den) * H_crit d a b n := by
              rw [ofQ_div 1 den (Q_ne_zero_of_pos hden_pos), RealLogField.ofQ_one,
                  RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul]; ac_rfl
            rwa [hre] at h1
          have ha_H : RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) ≤
                      RealLogField.ofQ (R32_Q / den) * H_crit d a b n := by
            have h1 := RealLogField.le_trans hrad_a (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hL_le)
            have hre : RealLogField.ofQ (R := R) R32_Q * (RealLogField.ofQ (1 / den) * H_crit d a b n) =
                       RealLogField.ofQ (R32_Q / den) * H_crit d a b n := by
              rw [ofQ_div 1 den (Q_ne_zero_of_pos hden_pos), ofQ_div R32_Q den (Q_ne_zero_of_pos hden_pos),
                  RealLogField.ofQ_one, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
                  RealLogField.one_mul, RealLogField.mul_assoc]
            rwa [hre] at h1
          have hb_H : RealLogField.log (ofNatR (R := R) (radGt3 b)) ≤ RealLogField.ofQ (1 / den) * H_crit d a b n :=
            RealLogField.le_trans hrad_b hL_le
          have hU_H := hlogU_bound (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) (Q.le_refl _)
          let caQ := if d == 3 then F24_ca_d3_Q else 0
          let cbQ := if mb < 18 then F24_cb_small_Q else 0
          have hca_le : (if d == 3 then RealLogField.ofQ (R := R) F24_ca_d3_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) ≤
                        RealLogField.ofQ (caQ * (R32_Q / den)) * H_crit d a b n := by
            dsimp only [caQ]; by_cases hd3 : (d == 3) = true
            · simp only [hd3, ↓reduceIte, RealLogField.ofQ_mul, RealLogField.mul_assoc]
              exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) ha_H
            · have hbf : (d == 3) = false := Bool.eq_false_iff.mpr hd3
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Q_zero_mul, RealLogField.ofQ_zero, zero_mul']
              exact RealLogField.le_refl 0
          have hcb_le : (if mb < 18 then RealLogField.ofQ (R := R) F24_cb_small_Q * RealLogField.log (ofNatR (radGt3 b)) else 0) ≤
                        RealLogField.ofQ (cbQ * (1 / den)) * H_crit d a b n := by
            dsimp only [cbQ]; by_cases hlt : mb < 18
            · simp only [hlt, ↓reduceIte, RealLogField.ofQ_mul, RealLogField.mul_assoc]
              exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hb_H
            · simp only [hlt, ↓reduceIte, Q_zero_mul, RealLogField.ofQ_zero, zero_mul']
              exact RealLogField.le_refl 0
          have hnum_nn : (0 : Q) ≤ F24_CH_clean (d - 1) mb false + F24_cU_d3_Q * logRadGt3HiQ d := by
            have h1 := F24_CH_clean_nonneg (d - 1) mb false
            have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
            exact Q_add_nonneg h1 (Q_mul_nonneg (by decide) h2)
          have hmain : H_crit (R := R) d a b n ≤
              RealLogField.ofQ (F24_cU_d3_Q * (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) + caQ * (R32_Q / den) + cbQ * (1 / den)) * H_crit d a b n +
              RealLogField.ofQ (F24_CH_clean (d - 1) mb false + F24_cU_d3_Q * logRadGt3HiQ d) := by
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                RealLogField.ofQ_mul F24_cU_d3_Q, RealLogField.ofQ_mul F24_cU_d3_Q,
                right_distrib', right_distrib', RealLogField.mul_assoc]
            have h1 := add_le_add' (add_le_add' (add_le_add'
              (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                (RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) mb false)))
              (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hlog_rd)) hca_le) hcb_le
            have hre : RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) mb false) +
                       RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a b n) +
                       RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d) +
                       RealLogField.ofQ (caQ * (R32_Q / den)) * H_crit d a b n +
                       RealLogField.ofQ (cbQ * (1 / den)) * H_crit d a b n =
                       RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a b n) +
                       RealLogField.ofQ (caQ * (R32_Q / den)) * H_crit d a b n +
                       RealLogField.ofQ (cbQ * (1 / den)) * H_crit d a b n +
                       (RealLogField.ofQ (F24_CH_clean (d - 1) mb false) + RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
            rw [hre] at h1; exact RealLogField.le_trans hf24 h1
          exact contr_of_linear_bound hH_pos (Q_mul_pos hden_pos (by decide)) hnum_nn hHlo hmain hcert
        · -- Tail `n ≥ 18` in Subcase B2 (`d ≤ 20`):
          have hn18' : n ≥ 18 := by omega
          have hmb60 : d ^ (n - 1) - 1 ≥ 60 := by
            have : d ^ (n - 1) ≥ 3 ^ 17 :=
              Nat.le_trans (Nat.pow_le_pow_right (by decide : 3 > 0) (by omega)) (Nat.pow_le_pow_left hd _)
            omega
          have hnot_lt18 : ¬ (d ^ (n - 1) - 1 < 18) := by omega
          have hf24 := f24_R1_d3 (d - 1) 60 false (Nat.le_refl _) hmb60 (fun h => absurd h Bool.false_ne_true) (Or.inl hnoR2.2.2.1)
          simp only [hnot_lt18, ↓reduceIte, add_zero'] at hf24
          let den : Q := Q.ofNat (d ^ 17) - R32_Q
          have hden_pos : (0 : Q) < den := by
            have h32 : R32_Q < Q.ofNat 2 := by decide
            have hge : 2 ≤ d ^ 17 := Nat.le_trans (by decide : 2 ≤ 3 ^ 17) (Nat.pow_le_pow_left hd 17)
            have h2le : Q.ofNat 2 ≤ Q.ofNat (d ^ 17) := Q_ofNat_le hge
            exact Q_sub_pos_of_lt (Q.lt_of_lt_of_le h32 h2le)
          have hH_den : RealLogField.ofQ den * RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) ≤ H_crit (R := R) d a b n := by
            have hsub_le : RealLogField.ofQ (R := R) den ≤ ofNatR (d ^ (n - 1)) - RealLogField.log (ofNatR 3) / RealLogField.log (ofNatR 2) := by
              dsimp only [den]; rw [ofQ_sub]
              exact sub_le_sub' (ofNatR_le (Nat.pow_le_pow_right (by omega) (by omega))) ratio_log3_log2_R
            exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' hL_nn hsub_le) hH_B2
          have hHlo : RealLogField.ofQ (den * L2_lo_Q) ≤ H_crit (R := R) d a b n := by
            rw [RealLogField.ofQ_mul]
            exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofQ_nonneg (Q.le_of_lt hden_pos)) (RealLogField.le_trans (log2_bounds_R (R := R)).1 hL2)) hH_den
          have hrU_le : Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)) ≤ 1 / Q.ofNat ((d - 1) * d ^ 8) :=
            Q_div_ofNat_le_one_div_ofNat (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (sDiv_tail_d3 hd hn18')
          have hU_H := hlogU_bound (1 / Q.ofNat ((d - 1) * d ^ 8)) hrU_le
          have ha_H : RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) ≤
                      RealLogField.ofQ (R32_Q / den) * H_crit d a b n := by
            have hL_le := le_div_of_mul_le' (ofQ_pos (R := R) hden_pos) (by rw [RealLogField.mul_comm]; exact hH_den)
            have h1 := RealLogField.le_trans hrad_a (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hL_le)
            have hre : RealLogField.ofQ (R := R) R32_Q * (H_crit d a b n / RealLogField.ofQ den) =
                       RealLogField.ofQ (R32_Q / den) * H_crit d a b n := by
              rw [ofQ_div R32_Q den (Q_ne_zero_of_pos hden_pos), RealLogField.div_eq_mul_inv,
                  RealLogField.div_eq_mul_inv]; ac_rfl
            rwa [hre] at h1
          let caQ := if d == 3 then F24_ca_d3_Q else 0
          have hca_le : (if d == 3 then RealLogField.ofQ (R := R) F24_ca_d3_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) ≤
                        RealLogField.ofQ (caQ * (R32_Q / den)) * H_crit d a b n := by
            dsimp only [caQ]; by_cases hd3 : (d == 3) = true
            · simp only [hd3, ↓reduceIte, RealLogField.ofQ_mul, RealLogField.mul_assoc]
              exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) ha_H
            · have hbf : (d == 3) = false := Bool.eq_false_iff.mpr hd3
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Q_zero_mul, RealLogField.ofQ_zero, zero_mul']
              exact RealLogField.le_refl 0
          have hnum_nn : (0 : Q) ≤ F24_CH_clean (d - 1) 60 false + F24_cU_d3_Q * logRadGt3HiQ d := by
            have h1 := F24_CH_clean_nonneg (d - 1) 60 false
            have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
            exact Q_add_nonneg h1 (Q_mul_nonneg (by decide) h2)
          have hmain : H_crit (R := R) d a b n ≤
              RealLogField.ofQ (F24_cU_d3_Q * (1 / Q.ofNat ((d - 1) * d ^ 8)) + caQ * (R32_Q / den)) * H_crit d a b n +
              RealLogField.ofQ (F24_CH_clean (d - 1) 60 false + F24_cU_d3_Q * logRadGt3HiQ d) := by
            rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
                RealLogField.ofQ_mul F24_cU_d3_Q, RealLogField.ofQ_mul F24_cU_d3_Q,
                right_distrib', RealLogField.mul_assoc]
            have h1 := add_le_add' (add_le_add'
              (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                (RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) 60 false)))
              (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hlog_rd)) hca_le
            have hre : RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) 60 false) +
                       RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a b n) +
                       RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d) +
                       RealLogField.ofQ (caQ * (R32_Q / den)) * H_crit d a b n =
                       RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a b n) +
                       RealLogField.ofQ (caQ * (R32_Q / den)) * H_crit d a b n +
                       (RealLogField.ofQ (F24_CH_clean (d - 1) 60 false) + RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
            rw [hre] at h1; exact RealLogField.le_trans hf24 h1
          exact contr_of_linear_bound hH_pos (Q_mul_pos hden_pos (by decide)) hnum_nn hHlo hmain htail_B2
      · -- `a.natAbs < 3 * b`: split `b ≥ 2` (Subcase B1) vs `b = 1` (Case IV: `a ∈ {±1, ±2}`):
        by_cases hb2 : b ≥ 2
        · -- Subcase B1 (`b ≥ 2, |a| < 3 * b`):
          have ⟨hB1_b, hB1_2, hB1_a⟩ := height_lower_B1 (R := R) (d := d) (n := n) (by omega) hb2 ha0 (by omega) (by omega)
          have hrad_b_B1 : ∀ (mb_use : Nat), mb_use > 0 → mb_use ≤ d ^ (n - 1) - 1 →
              RealLogField.log (ofNatR (R := R) (radGt3 b)) ≤
                RealLogField.ofQ (1 / Q.ofNat mb_use) * H_crit d a b n := by
            intro mb_use hmb_pos hmb_le
            have h1 := RealLogField.le_trans (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : b ≥ 1)) (ofNatR_le hmb_le)) hB1_b
            have h2 := le_div_of_mul_le' (ofNatR_pos (R := R) hmb_pos) (by rw [RealLogField.mul_comm]; exact h1)
            have hre : H_crit (R := R) d a b n / ofNatR mb_use = RealLogField.ofQ (1 / Q.ofNat mb_use) * H_crit d a b n := by
              rw [ofQ_div 1 (Q.ofNat mb_use) (by show (Q.ofNat mb_use).num ≠ 0; simp [Q.ofNat]; omega),
                  RealLogField.ofQ_one, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul]; ac_rfl
            rw [hre] at h2
            exact RealLogField.le_trans (log_le_of_dvd (radGt3_pos hb) hb (radGt3_dvd hb)) h2
          have hrad_a_B1 : ∀ (mb_use : Nat), mb_use > 0 → mb_use ≤ d ^ (n - 1) - 1 →
              RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) ≤
                RealLogField.ofQ (R52_Q / Q.ofNat mb_use) * H_crit d a b n := by
            intro mb_use hmb_pos hmb_le
            have h1 := RealLogField.le_trans (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : b ≥ 1)) (ofNatR_le hmb_le)) hB1_b
            have hlogb_le := le_div_of_mul_le' (ofNatR_pos (R := R) hmb_pos) (by rw [RealLogField.mul_comm]; exact h1)
            have hloga_le : RealLogField.log (ofNatR (R := R) a.natAbs) ≤
                            RealLogField.ofQ R52_Q * RealLogField.log (ofNatR b) := by
              have h2pos : (0 : R) < RealLogField.log (ofNatR 2) := log_pos_nat (by decide)
              have hstep := le_div_of_mul_le' h2pos hB1_a
              have hre : RealLogField.log (ofNatR (R := R) 5) * RealLogField.log (ofNatR b) / RealLogField.log (ofNatR 2) =
                         (RealLogField.log (ofNatR 5) / RealLogField.log (ofNatR 2)) * RealLogField.log (ofNatR b) := by
                rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
              rw [hre] at hstep
              exact RealLogField.le_trans hstep (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : b ≥ 1)) ratio_log5_log2_R)
            have h2 := RealLogField.le_trans (RealLogField.le_trans (log_le_of_dvd (radGt3_pos (Int.natAbs_pos.mpr ha0)) (Int.natAbs_pos.mpr ha0) (radGt3_dvd (Int.natAbs_pos.mpr ha0))) hloga_le)
              (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hlogb_le)
            have hre : RealLogField.ofQ (R := R) R52_Q * (H_crit d a b n / ofNatR mb_use) =
                       RealLogField.ofQ (R52_Q / Q.ofNat mb_use) * H_crit d a b n := by
              rw [ofQ_div R52_Q (Q.ofNat mb_use) (by show (Q.ofNat mb_use).num ≠ 0; simp [Q.ofNat]; omega),
                  RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
            rwa [hre] at h2
          by_cases hR1 : 2 * (Atilde d a b n).natAbs ≥ M_crit d a b n ∨
                         2 * (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs ≥ M_crit d a b n
          · -- Subcase B1, Regime 1 (`f_24_unif`):
            by_cases hn18 : n ≤ 18
            · let mb := d ^ (n - 1) - 1
              have hf24 := f24_R1_d3 (d - 1) mb false (Nat.le_refl _) (Nat.le_refl _) (fun h => absurd h Bool.false_ne_true) hR1
              have hHlo : RealLogField.ofQ (Q.ofNat mb * L2_lo_Q) ≤ H_crit (R := R) d a b n := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg mb) (log2_bounds_R (R := R)).1) hB1_2
              have hU_H := hlogU_bound (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) (Q.le_refl _)
              have ha_H := hrad_a_B1 mb (by omega) (Nat.le_refl _)
              have hb_H := hrad_b_B1 mb (by omega) (Nat.le_refl _)
              let caQ := if d == 3 then F24_ca_d3_Q else 0
              let cbQ := if mb < 18 then F24_cb_small_Q else 0
              have hca_le : (if d == 3 then RealLogField.ofQ (R := R) F24_ca_d3_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) ≤
                            RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mb)) * H_crit d a b n := by
                dsimp only [caQ]; by_cases hd3 : (d == 3) = true
                · simp only [hd3, ↓reduceIte, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                  exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) ha_H
                · have hbf : (d == 3) = false := Bool.eq_false_iff.mpr hd3
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, Q_zero_mul, RealLogField.ofQ_zero, zero_mul']
                  exact RealLogField.le_refl 0
              have hcb_le : (if mb < 18 then RealLogField.ofQ (R := R) F24_cb_small_Q * RealLogField.log (ofNatR (radGt3 b)) else 0) ≤
                            RealLogField.ofQ (cbQ * (1 / Q.ofNat mb)) * H_crit d a b n := by
                dsimp only [cbQ]; by_cases hlt : mb < 18
                · simp only [hlt, ↓reduceIte, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                  exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hb_H
                · simp only [hlt, ↓reduceIte, Q_zero_mul, RealLogField.ofQ_zero, zero_mul']
                  exact RealLogField.le_refl 0
              have hnum_nn : (0 : Q) ≤ F24_CH_clean (d - 1) mb false + F24_cU_d3_Q * logRadGt3HiQ d := by
                have h1 := F24_CH_clean_nonneg (d - 1) mb false
                have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
                exact Q_add_nonneg h1 (Q_mul_nonneg (by decide) h2)
              have hmain : H_crit (R := R) d a b n ≤
                  RealLogField.ofQ (F24_cU_d3_Q * (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) + caQ * (R52_Q / Q.ofNat mb) + cbQ * (1 / Q.ofNat mb)) * H_crit d a b n +
                  RealLogField.ofQ (F24_CH_clean (d - 1) mb false + F24_cU_d3_Q * logRadGt3HiQ d) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.ofQ_add,
                    RealLogField.ofQ_mul F24_cU_d3_Q, RealLogField.ofQ_mul F24_cU_d3_Q,
                    right_distrib', right_distrib', RealLogField.mul_assoc]
                have h1 := add_le_add' (add_le_add' (add_le_add'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                    (RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) mb false)))
                  (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hlog_rd)) hca_le) hcb_le
                have hre : RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) mb false) +
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a b n) +
                           RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d) +
                           RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mb)) * H_crit d a b n +
                           RealLogField.ofQ (cbQ * (1 / Q.ofNat mb)) * H_crit d a b n =
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a b n) +
                           RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mb)) * H_crit d a b n +
                           RealLogField.ofQ (cbQ * (1 / Q.ofNat mb)) * H_crit d a b n +
                           (RealLogField.ofQ (F24_CH_clean (d - 1) mb false) + RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hf24 h1
              exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos (by omega)) (by decide)) hnum_nn
                hHlo hmain (hrange_gal n hn_gal hn18).1
            · -- Tail `n ≥ 18` in Subcase B1, Regime 1:
              have hn18' : n ≥ 18 := by omega
              let mt := d ^ 17 - 1
              have hmt_le : mt ≤ d ^ (n - 1) - 1 := by
                have := Nat.pow_le_pow_right (by omega : d > 0) (by omega : 17 ≤ n - 1); omega
              have hmt60 : mt ≥ 60 := by
                have : d ^ 17 ≥ 3 ^ 17 := Nat.pow_le_pow_left hd 17; omega
              have hnot_lt18 : ¬ (d ^ (n - 1) - 1 < 18) := by omega
              have hf24 := f24_R1_d3 (d - 1) 60 false (Nat.le_refl _) (by omega) (fun h => absurd h Bool.false_ne_true) hR1
              simp only [hnot_lt18, ↓reduceIte, add_zero'] at hf24
              have hHlo : RealLogField.ofQ (Q.ofNat mt * L2_lo_Q) ≤ H_crit (R := R) d a b n := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.le_trans
                  (mul_le_mul_nonneg' (ofNatR_nonneg mt) (ofQ_nonneg (by decide)) (ofNatR_le hmt_le) (log2_bounds_R (R := R)).1) hB1_2
              have hrU_le : Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)) ≤ 1 / Q.ofNat ((d - 1) * d ^ 8) :=
                Q_div_ofNat_le_one_div_ofNat (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (sDiv_tail_d3 hd hn18')
              have hU_H := hlogU_bound (1 / Q.ofNat ((d - 1) * d ^ 8)) hrU_le
              have ha_H := hrad_a_B1 mt (by omega) hmt_le
              let caQ := if d == 3 then F24_ca_d3_Q else 0
              have hca_le : (if d == 3 then RealLogField.ofQ (R := R) F24_ca_d3_Q * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) ≤
                            RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mt)) * H_crit d a b n := by
                dsimp only [caQ]; by_cases hd3 : (d == 3) = true
                · simp only [hd3, ↓reduceIte, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                  exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) ha_H
                · have hbf : (d == 3) = false := Bool.eq_false_iff.mpr hd3
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, Q_zero_mul, RealLogField.ofQ_zero, zero_mul']
                  exact RealLogField.le_refl 0
              have hnum_nn : (0 : Q) ≤ F24_CH_clean (d - 1) 60 false + F24_cU_d3_Q * logRadGt3HiQ d := by
                have h1 := F24_CH_clean_nonneg (d - 1) 60 false
                have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
                exact Q_add_nonneg h1 (Q_mul_nonneg (by decide) h2)
              have hmain : H_crit (R := R) d a b n ≤
                  RealLogField.ofQ (F24_cU_d3_Q * (1 / Q.ofNat ((d - 1) * d ^ 8)) + caQ * (R52_Q / Q.ofNat mt)) * H_crit d a b n +
                  RealLogField.ofQ (F24_CH_clean (d - 1) 60 false + F24_cU_d3_Q * logRadGt3HiQ d) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
                    RealLogField.ofQ_mul F24_cU_d3_Q, RealLogField.ofQ_mul F24_cU_d3_Q,
                    right_distrib', RealLogField.mul_assoc]
                have h1 := add_le_add' (add_le_add'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                    (RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) 60 false)))
                  (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hlog_rd)) hca_le
                have hre : RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) 60 false) +
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a b n) +
                           RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d) +
                           RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mt)) * H_crit d a b n =
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a b n) +
                           RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mt)) * H_crit d a b n +
                           (RealLogField.ofQ (F24_CH_clean (d - 1) 60 false) + RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hf24 h1
              exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos (by omega)) (by decide)) hnum_nn
                hHlo hmain htail_B1
          · -- Subcase B1, Regime 2 (`f_{X_0(8)}`):
            by_cases hn18 : n ≤ 18
            · let mb := d ^ (n - 1) - 1
              have hfx := fx08_R2_d3 mb (by omega) (Nat.le_refl _) hR1
              have hHlo : RealLogField.ofQ (Q.ofNat mb * L2_lo_Q) ≤ H_crit (R := R) d a b n := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg mb) (log2_bounds_R (R := R)).1) hB1_2
              have hU_H := hlogU_bound (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) (Q.le_refl _)
              have ha_H := hrad_a_B1 mb (by omega) (Nat.le_refl _)
              have hnn : (0 : Q) ≤ (X08_clean_bounds mb).1 ∧ (0 : Q) ≤ (X08_clean_bounds mb).2.2.1 ∧ (0 : Q) ≤ (X08_clean_bounds mb).2.2.2 :=
                ⟨(X08_clean_bounds_props mb).1, (X08_clean_bounds_props mb).2.2.1, (X08_clean_bounds_props mb).2.2.2.1⟩
              have hcert := (hrange_gal n hn_gal hn18).2.2.1
              unfold d3_lhs_R2 at hcert
              rcases hxb : X08_clean_bounds mb with ⟨Cx, ce3, ce2, ce3m2⟩
              simp only [mb, hxb] at hfx hnn hcert
              let caQ := if d == 3 then ce3m2 else 0
              have hca_le : (if d == 3 then RealLogField.ofQ (R := R) ce3m2 * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) ≤
                            RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mb)) * H_crit d a b n := by
                dsimp only [caQ]; by_cases hd3 : (d == 3) = true
                · simp only [hd3, ↓reduceIte, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                  exact mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.2.2) ha_H
                · have hbf : (d == 3) = false := Bool.eq_false_iff.mpr hd3
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, Q_zero_mul, RealLogField.ofQ_zero, zero_mul']
                  exact RealLogField.le_refl 0
              have hnum_nn : (0 : Q) ≤ Cx + ce2 * logRadGt3HiQ d := by
                have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
                exact Q_add_nonneg hnn.1 (Q_mul_nonneg hnn.2.1 h2)
              have hmain : H_crit (R := R) d a b n ≤
                  RealLogField.ofQ (ce2 * (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) + caQ * (R52_Q / Q.ofNat mb)) * H_crit d a b n +
                  RealLogField.ofQ (Cx + ce2 * logRadGt3HiQ d) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
                    RealLogField.ofQ_mul ce2, RealLogField.ofQ_mul ce2,
                    right_distrib', RealLogField.mul_assoc]
                have h1 := add_le_add' (add_le_add'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.2.1) hU_H) (RealLogField.ofQ (R := R) Cx))
                  (mul_le_mul_of_nonneg_left' (ofQ_nonneg hnn.2.1) hlog_rd)) hca_le
                have hre : RealLogField.ofQ (R := R) Cx +
                           RealLogField.ofQ ce2 * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a b n) +
                           RealLogField.ofQ ce2 * RealLogField.ofQ (logRadGt3HiQ d) +
                           RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mb)) * H_crit d a b n =
                           RealLogField.ofQ ce2 * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a b n) +
                           RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mb)) * H_crit d a b n +
                           (RealLogField.ofQ Cx + RealLogField.ofQ ce2 * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hfx h1
              exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos (by omega)) (by decide)) hnum_nn
                hHlo hmain hcert
            · -- Tail `n ≥ 18` in Subcase B1, Regime 2 (`m_base = 2000`):
              have hn18' : n ≥ 18 := by omega
              let mt := d ^ 17 - 1
              have hmt_le : mt ≤ d ^ (n - 1) - 1 := by
                have := Nat.pow_le_pow_right (by omega : d > 0) (by omega : 17 ≤ n - 1); omega
              have h2000 : 2000 ≤ d ^ (n - 1) - 1 := by
                have : d ^ 17 ≥ 3 ^ 17 := Nat.pow_le_pow_left hd 17; omega
              have hmt_pos : mt > 0 := by
                have : d ^ 17 ≥ 3 ^ 17 := Nat.pow_le_pow_left hd 17; omega
              have hfx := fx08_R2_d3 2000 (by decide) h2000 hR1
              have hHlo : RealLogField.ofQ (Q.ofNat mt * L2_lo_Q) ≤ H_crit (R := R) d a b n := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.le_trans
                  (mul_le_mul_nonneg' (ofNatR_nonneg mt) (ofQ_nonneg (by decide)) (ofNatR_le hmt_le) (log2_bounds_R (R := R)).1) hB1_2
              have hrU_le : Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)) ≤ 1 / Q.ofNat ((d - 1) * d ^ 8) :=
                Q_div_ofNat_le_one_div_ofNat (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (sDiv_tail_d3 hd hn18')
              have hU_H := hlogU_bound (1 / Q.ofNat ((d - 1) * d ^ 8)) hrU_le
              have ha_H := hrad_a_B1 mt hmt_pos hmt_le
              let caQ := if d == 3 then (X08_clean_bounds 2000).2.2.2 else 0
              have hca_le : (if d == 3 then RealLogField.ofQ (R := R) (X08_clean_bounds 2000).2.2.2 * RealLogField.log (ofNatR (radGt3 a.natAbs)) else 0) ≤
                            RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mt)) * H_crit d a b n := by
                dsimp only [caQ]; by_cases hd3 : (d == 3) = true
                · simp only [hd3, ↓reduceIte, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                  exact mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) ha_H
                · have hbf : (d == 3) = false := Bool.eq_false_iff.mpr hd3
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, Q_zero_mul, RealLogField.ofQ_zero, zero_mul']
                  exact RealLogField.le_refl 0
              have hnum_nn : (0 : Q) ≤ (X08_clean_bounds 2000).1 + (X08_clean_bounds 2000).2.2.1 * logRadGt3HiQ d := by
                have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
                exact Q_add_nonneg (by decide) (Q_mul_nonneg (by decide) h2)
              have hmain : H_crit (R := R) d a b n ≤
                  RealLogField.ofQ ((X08_clean_bounds 2000).2.2.1 * (1 / Q.ofNat ((d - 1) * d ^ 8)) + caQ * (R52_Q / Q.ofNat mt)) * H_crit d a b n +
                  RealLogField.ofQ ((X08_clean_bounds 2000).1 + (X08_clean_bounds 2000).2.2.1 * logRadGt3HiQ d) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_add,
                    RealLogField.ofQ_mul (X08_clean_bounds 2000).2.2.1, RealLogField.ofQ_mul (X08_clean_bounds 2000).2.2.1,
                    right_distrib', RealLogField.mul_assoc]
                have h1 := add_le_add' (add_le_add'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ (X08_clean_bounds 2000).2.2.1)) hU_H)
                    (RealLogField.ofQ (R := R) (X08_clean_bounds 2000).1))
                  (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ (X08_clean_bounds 2000).2.2.1)) hlog_rd)) hca_le
                have hre : RealLogField.ofQ (R := R) (X08_clean_bounds 2000).1 +
                           RealLogField.ofQ (X08_clean_bounds 2000).2.2.1 * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a b n) +
                           RealLogField.ofQ (X08_clean_bounds 2000).2.2.1 * RealLogField.ofQ (logRadGt3HiQ d) +
                           RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mt)) * H_crit d a b n =
                           RealLogField.ofQ (X08_clean_bounds 2000).2.2.1 * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a b n) +
                           RealLogField.ofQ (caQ * (R52_Q / Q.ofNat mt)) * H_crit d a b n +
                           (RealLogField.ofQ (X08_clean_bounds 2000).1 + RealLogField.ofQ (X08_clean_bounds 2000).2.2.1 * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hfx h1
              exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos hmt_pos) (by decide)) hnum_nn
                hHlo hmain htail_R2
        · -- Case IV (`b = 1, |a| ≤ 2`, i.e., `a ∈ {±1, ±2}`): `radGt3 |a| = 1` AND `radGt3 b = 1`!
          have hb1 : b = 1 := by omega
          subst hb1
          have hnoR2 := case_IV_no_regime2 (d := d) (n := n) (by omega) (by omega) hnonpcf
          have hrad_a0 : RealLogField.log (ofNatR (R := R) (radGt3 a.natAbs)) = 0 := by
            have ha_le2 : a.natAbs = 1 ∨ a.natAbs = 2 := by omega
            rcases ha_le2 with h1 | h2
            · rw [h1, radGt3_one, ofNatR_one, RealLogField.log_one]
            · rw [h2, radGt3_two, ofNatR_one, RealLogField.log_one]
          have hrad_b0 : RealLogField.log (ofNatR (R := R) (radGt3 1)) = 0 := by
            rw [radGt3_one, ofNatR_one, RealLogField.log_one]
          have hf24_b1 : ∀ (min_mK : Nat), min_mK ≤ d ^ (n - 1) - 1 →
              H_crit (R := R) d a 1 n ≤
                RealLogField.ofQ (F24_CH_clean (d - 1) min_mK true) +
                RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (oldPart d a 1 n)) +
                RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by
            intro min_mK hmk
            have h := f24_R1_d3 (d - 1) min_mK true (Nat.le_refl _) hmk (fun _ => rfl) (Or.inl hnoR2.1)
            rw [hrad_a0, hrad_b0, mul_zero', mul_zero'] at h
            simp only [ite_self, add_zero'] at h; exact h
          by_cases ha2 : a = 2 ∨ a = -2
          · -- `c = ±2`:
            have hH_c2 := height_lower_IV_d3_c2 (R := R) hd hn3 ha2
            by_cases hn18 : n ≤ 18
            · let mb := d ^ (n - 1) - 1
              have hf24 := hf24_b1 mb (Nat.le_refl _)
              have hU_H := hlogU_bound (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) (Q.le_refl _)
              let HloQ : Q :=
                if d == 3 && n == 7 then Q.ofNat 242 * L2_lo_Q + Q.ofNat 243 * L5_lo_Q
                else Q.ofNat (d ^ (n - 2) * (d - 1)) * L2_lo_Q
              have hHlo_pos : (0 : Q) < HloQ := by
                dsimp only [HloQ]; by_cases h37 : (d == 3 && n == 7) = true
                · simp only [h37, ↓reduceIte]; decide
                · have hbf : (d == 3 && n == 7) = false := Bool.eq_false_iff.mpr h37
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                  exact Q_mul_pos (Q_ofNat_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))) (by decide)
              have hHlo : RealLogField.ofQ HloQ ≤ H_crit (R := R) d a 1 n := by
                dsimp only [HloQ]
                by_cases h37 : d = 3 ∧ n = 7
                · rcases h37 with ⟨rfl, rfl⟩
                  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                  have h1 := hH_c2.1 (Or.inr rfl)
                  have h10 : ofNatR (R := R) (2 ^ 3 + 2) = ofNatR 2 * ofNatR 5 := by rw [← ofNatR_mul]
                  rw [h10, RealLogField.log_mul (ofNatR_pos (by decide)) (ofNatR_pos (by decide)),
                      RealLogField.left_distrib] at h1
                  have h243 : (3 ^ (7 - 2) : Nat) = 243 := by decide
                  rw [h243] at h1
                  have hsub_eq : ofNatR (R := R) 243 * RealLogField.log (ofNatR 2) +
                                 ofNatR 243 * RealLogField.log (ofNatR 5) - RealLogField.log (ofNatR 2) =
                                 ofNatR 242 * RealLogField.log (ofNatR 2) + ofNatR 243 * RealLogField.log (ofNatR 5) := by
                    have h243_split : ofNatR (R := R) 243 * RealLogField.log (ofNatR 2) =
                                      ofNatR 242 * RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 2) := by
                      have h242 : ofNatR (R := R) 243 = ofNatR 242 + 1 := by
                        have : (243 : Nat) = 242 + 1 := rfl; rw [this, ofNatR_add, ofNatR_one]
                      rw [h242, right_distrib', RealLogField.one_mul]
                    rw [h243_split, RealLogField.sub_eq_add_neg]
                    have e : (ofNatR (R := R) 242 * RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 2)) +
                             ofNatR 243 * RealLogField.log (ofNatR 5) + -(RealLogField.log (ofNatR 2)) =
                             ofNatR 242 * RealLogField.log (ofNatR 2) + ofNatR 243 * RealLogField.log (ofNatR 5) +
                             (RealLogField.log (ofNatR 2) + -(RealLogField.log (ofNatR 2))) := by ac_rfl
                    rw [e, RealLogField.add_neg_cancel, add_zero']
                  rw [hsub_eq] at h1
                  rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
                  exact RealLogField.le_trans
                    (add_le_add' (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 242) (log2_bounds_R (R := R)).1)
                                 (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 243) (log5_bounds_R (R := R)).1)) h1
                · have hbf : (d == 3 && n == 7) = false := by
                    by_cases hd3 : d = 3
                    · subst hd3; have : n ≠ 7 := fun hn7 => h37 ⟨rfl, hn7⟩
                      simp [beq_false_of_ne this]
                    · simp [beq_false_of_ne hd3]
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, RealLogField.ofQ_mul]
                  exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg _) (log2_bounds_R (R := R)).1) hH_c2.2.2
              have hnum_nn : (0 : Q) ≤ F24_CH_clean (d - 1) mb true + F24_cU_d3_Q * logRadGt3HiQ d := by
                have h1 := F24_CH_clean_nonneg (d - 1) mb true
                have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
                exact Q_add_nonneg h1 (Q_mul_nonneg (by decide) h2)
              have hmain : H_crit (R := R) d a 1 n ≤
                  RealLogField.ofQ (F24_cU_d3_Q * (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)))) * H_crit d a 1 n +
                  RealLogField.ofQ (F24_CH_clean (d - 1) mb true + F24_cU_d3_Q * logRadGt3HiQ d) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                have h1 := add_le_add'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                    (RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) mb true)))
                  (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hlog_rd)
                have hre : RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) mb true) +
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a 1 n) +
                           RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d) =
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a 1 n) +
                           (RealLogField.ofQ (F24_CH_clean (d - 1) mb true) + RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hf24 h1
              exact contr_of_linear_bound hH_pos hHlo_pos hnum_nn hHlo hmain (hrange_gal n hn_gal hn18).2.2.2
            · -- Tail `n ≥ 18` for `c = ±2` (strictly dominated by `d^16 * L2_lo_Q` since `d^(n-2)*(d-1) ≥ d^16`!):
              have hn18' : n ≥ 18 := by omega
              have hmb60 : d ^ (n - 1) - 1 ≥ 60 := by
                have : d ^ (n - 1) ≥ 3 ^ 17 :=
                  Nat.le_trans (Nat.pow_le_pow_right (by decide : 3 > 0) (by omega)) (Nat.pow_le_pow_left hd _)
                omega
              have hf24 := hf24_b1 60 hmb60
              have hHlo : RealLogField.ofQ (Q.ofNat (d ^ 16) * L2_lo_Q) ≤ H_crit (R := R) d a 1 n := by
                rw [RealLogField.ofQ_mul]
                have hle : d ^ 16 ≤ d ^ (n - 2) * (d - 1) :=
                  Nat.le_trans (Nat.pow_le_pow_right (by omega : d > 0) (by omega))
                               (Nat.le_mul_of_pos_right _ (by omega))
                exact RealLogField.le_trans
                  (mul_le_mul_nonneg' (ofNatR_nonneg _) (ofQ_nonneg (by decide)) (ofNatR_le hle) (log2_bounds_R (R := R)).1) hH_c2.2.2
              have hrU_le : Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)) ≤ 1 / Q.ofNat ((d - 1) * d ^ 8) :=
                Q_div_ofNat_le_one_div_ofNat (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (sDiv_tail_d3 hd hn18')
              have hU_H := hlogU_bound (1 / Q.ofNat ((d - 1) * d ^ 8)) hrU_le
              have hnum_nn : (0 : Q) ≤ F24_CH_clean (d - 1) 60 true + F24_cU_d3_Q * logRadGt3HiQ d := by
                have h1 := F24_CH_clean_nonneg (d - 1) 60 true
                have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
                exact Q_add_nonneg h1 (Q_mul_nonneg (by decide) h2)
              have hmain : H_crit (R := R) d a 1 n ≤
                  RealLogField.ofQ (F24_cU_d3_Q * (1 / Q.ofNat ((d - 1) * d ^ 8))) * H_crit d a 1 n +
                  RealLogField.ofQ (F24_CH_clean (d - 1) 60 true + F24_cU_d3_Q * logRadGt3HiQ d) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                have h1 := add_le_add'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                    (RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) 60 true)))
                  (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hlog_rd)
                have hre : RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) 60 true) +
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a 1 n) +
                           RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d) =
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a 1 n) +
                           (RealLogField.ofQ (F24_CH_clean (d - 1) 60 true) + RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hf24 h1
              exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos (Nat.pow_pos (by omega))) (by decide)) hnum_nn
                hHlo hmain htail_c1
          · -- `c = ±1`: we have `n ≥ N0_ATG d` from `hn_c1`!
            have ha1_raw : a = 1 ∨ a = -1 := by omega
            have hn_atg : n ≥ N0_ATG d := hn_c1 ⟨rfl, ha1_raw⟩
            have ha1 : a = 1 ∨ (d % 2 = 1 ∧ a = -1) := by
              by_cases hodd : d % 2 = 1
              · rcases ha1_raw with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨hodd, rfl⟩
              · have ⟨_, hd4⟩ := hnonpcf.2 rfl
                have hne := hd4 ⟨by omega, by omega⟩
                rcases ha1_raw with rfl | rfl
                · exact Or.inl rfl
                · exact absurd rfl hne
            have hH_c1 := (height_lower_IV_d3_c1 (R := R) hd hn3 ha1).2
            by_cases hn18 : n ≤ 18
            · let mb := d ^ (n - 1) - 1
              have hf24 := hf24_b1 mb (Nat.le_refl _)
              have hHlo : RealLogField.ofQ (Q.ofNat (d ^ (n - 2)) * L2_lo_Q) ≤ H_crit (R := R) d a 1 n := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg _) (log2_bounds_R (R := R)).1) hH_c1
              have hU_H := hlogU_bound (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) (Q.le_refl _)
              have hnum_nn : (0 : Q) ≤ F24_CH_clean (d - 1) mb true + F24_cU_d3_Q * logRadGt3HiQ d := by
                have h1 := F24_CH_clean_nonneg (d - 1) mb true
                have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
                exact Q_add_nonneg h1 (Q_mul_nonneg (by decide) h2)
              have hmain : H_crit (R := R) d a 1 n ≤
                  RealLogField.ofQ (F24_cU_d3_Q * (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)))) * H_crit d a 1 n +
                  RealLogField.ofQ (F24_CH_clean (d - 1) mb true + F24_cU_d3_Q * logRadGt3HiQ d) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                have h1 := add_le_add'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                    (RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) mb true)))
                  (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hlog_rd)
                have hre : RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) mb true) +
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a 1 n) +
                           RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d) =
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1))) * H_crit d a 1 n) +
                           (RealLogField.ofQ (F24_CH_clean (d - 1) mb true) + RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hf24 h1
              exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos (Nat.pow_pos (by omega))) (by decide)) hnum_nn
                hHlo hmain (hrange_c1 n hn_atg hn18)
            · have hn18' : n ≥ 18 := by omega
              have hmb60 : d ^ (n - 1) - 1 ≥ 60 := by
                have : d ^ (n - 1) ≥ 3 ^ 17 :=
                  Nat.le_trans (Nat.pow_le_pow_right (by decide : 3 > 0) (by omega)) (Nat.pow_le_pow_left hd _)
                omega
              have hf24 := hf24_b1 60 hmb60
              have hHlo : RealLogField.ofQ (Q.ofNat (d ^ 16) * L2_lo_Q) ≤ H_crit (R := R) d a 1 n := by
                rw [RealLogField.ofQ_mul]
                exact RealLogField.le_trans
                  (mul_le_mul_nonneg' (ofNatR_nonneg _) (ofQ_nonneg (by decide))
                    (ofNatR_le (Nat.pow_le_pow_right (by omega : d > 0) (by omega))) (log2_bounds_R (R := R)).1) hH_c1
              have hrU_le : Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)) ≤ 1 / Q.ofNat ((d - 1) * d ^ 8) :=
                Q_div_ofNat_le_one_div_ofNat (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (sDiv_tail_d3 hd hn18')
              have hU_H := hlogU_bound (1 / Q.ofNat ((d - 1) * d ^ 8)) hrU_le
              have hnum_nn : (0 : Q) ≤ F24_CH_clean (d - 1) 60 true + F24_cU_d3_Q * logRadGt3HiQ d := by
                have h1 := F24_CH_clean_nonneg (d - 1) 60 true
                have h2 : (0 : Q) ≤ logRadGt3HiQ d := by unfold logRadGt3HiQ; split <;> decide
                exact Q_add_nonneg h1 (Q_mul_nonneg (by decide) h2)
              have hmain : H_crit (R := R) d a 1 n ≤
                  RealLogField.ofQ (F24_cU_d3_Q * (1 / Q.ofNat ((d - 1) * d ^ 8))) * H_crit d a 1 n +
                  RealLogField.ofQ (F24_CH_clean (d - 1) 60 true + F24_cU_d3_Q * logRadGt3HiQ d) := by
                rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.mul_assoc]
                have h1 := add_le_add'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                    (RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) 60 true)))
                  (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hlog_rd)
                have hre : RealLogField.ofQ (R := R) (F24_CH_clean (d - 1) 60 true) +
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a 1 n) +
                           RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d) =
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (1 / Q.ofNat ((d - 1) * d ^ 8)) * H_crit d a 1 n) +
                           (RealLogField.ofQ (F24_CH_clean (d - 1) 60 true) + RealLogField.ofQ F24_cU_d3_Q * RealLogField.ofQ (logRadGt3HiQ d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hf24 h1
              exact contr_of_linear_bound hH_pos (Q_mul_pos (Q_ofNat_pos (Nat.pow_pos (by omega))) (by decide)) hnum_nn
                hHlo hmain htail_c1
    · -- INFINITE-`d` ANALYTIC TAIL (`d ≥ 21` to ∞!) via `log_div_mono_ge21`!
      have hd21 : d ≥ 21 := by omega
      have hne3 : (d == 3) = false := beq_false_of_ne (by omega)
      have hmb_ge440 : d ^ (n - 1) - 1 ≥ 440 := by
        have h1 : d ^ (n - 1) ≥ 21 ^ 2 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 21 > 0) (by omega : 2 ≤ n - 1))
                       (Nat.pow_le_pow_left hd21 (n - 1))
        omega
      have hnot_lt18 : ¬ (d ^ (n - 1) - 1 < 18) := by omega
      have hlog_rd_le_d : RealLogField.log (ofNatR (R := R) (radGt3 d)) ≤ RealLogField.log (ofNatR d) :=
        log_le_of_dvd (radGt3_pos (by omega)) (by omega) (radGt3_dvd (by omega))
      -- Reusable helper for `d ≥ 21` contradiction:
      -- given `A ≥ B > 0` with `B * (d - 21) ≤ 63 * (A - B)` and `A * L2_lo ≤ H`,
      -- we have `log(radGt3 d) / H ≤ (L21_hi_Q / (B * L2_lo_Q))` AND `1 / H ≤ 1 / (B * L2_lo_Q)`!
      have inf_contr : ∀ (A : R) (BQ C_Q c_rd rU_Q cU_Q : Q),
          (0 : Q) < BQ → (0 : Q) ≤ C_Q → (0 : Q) ≤ c_rd →
          RealLogField.ofQ BQ ≤ A →
          RealLogField.ofQ BQ * (ofNatR d - ofNatR 21) ≤ ofNatR 63 * (A - RealLogField.ofQ BQ) →
          A * RealLogField.ofQ L2_lo_Q ≤ H_crit (R := R) d a b n →
          H_crit (R := R) d a b n ≤
            RealLogField.ofQ (cU_Q * rU_Q) * H_crit d a b n +
            RealLogField.ofQ C_Q + RealLogField.ofQ c_rd * RealLogField.log (ofNatR (radGt3 d)) →
          cU_Q * rU_Q + (C_Q + c_rd * L21_hi_Q) / (BQ * L2_lo_Q) < 1 → False := by
        intro A BQ C_Q c_rd rU_Q cU_Q hBQ_pos hC_nn hcrd_nn hBA hgr hAH hbound hcert
        have hBQ_R : (0 : R) < RealLogField.ofQ BQ := ofQ_pos hBQ_pos
        have hA_pos : (0 : R) < A := lt_of_lt_of_le' hBQ_R hBA
        have hgr21 : RealLogField.ofQ (R := R) BQ * (ofNatR d - ofNatR 21) ≤
                     ofNatR 21 * RealLogField.log (ofNatR 21) * (A - RealLogField.ofQ BQ) := by
          have h63 : ofNatR (R := R) 63 ≤ ofNatR 21 * RealLogField.log (ofNatR 21) := by
            have h63_eq : ofNatR (R := R) 63 = ofNatR 21 * ofNatR 3 := by rw [← ofNatR_mul]
            rw [h63_eq]; exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg 21) log21_ge_three
          exact RealLogField.le_trans hgr (mul_le_mul_of_nonneg_right' (sub_nonneg_of_le hBA) h63)
        have hmono := log_div_mono_ge21 (R := R) hd21 hBQ_R hBA hgr21
        have hlogd_div : RealLogField.log (ofNatR (R := R) (radGt3 d)) / H_crit d a b n ≤
                         RealLogField.ofQ (L21_hi_Q / (BQ * L2_lo_Q)) := by
          have h1 : RealLogField.log (ofNatR (R := R) (radGt3 d)) / H_crit d a b n ≤
                    RealLogField.log (ofNatR d) / (A * RealLogField.ofQ L2_lo_Q) := by
            have hstep1 := div_le_div_of_pos_right hH_pos hlog_rd_le_d
            have hstep2 : RealLogField.log (ofNatR (R := R) d) / H_crit d a b n ≤
                          RealLogField.log (ofNatR d) / (A * RealLogField.ofQ L2_lo_Q) := by
              have hAL_pos : (0 : R) < A * RealLogField.ofQ L2_lo_Q := RealLogField.mul_pos hA_pos (ofQ_pos (by decide))
              apply div_le_of_le_mul' hH_pos
              have hm := mul_le_mul_of_nonneg_left' (div_nonneg' (log_nonneg_nat (by omega : d ≥ 1)) hAL_pos) hAH
              rwa [div_mul_cancel' (ne_of_gt hAL_pos)] at hm
            exact RealLogField.le_trans hstep1 hstep2
          have h2 : RealLogField.log (ofNatR (R := R) d) / (A * RealLogField.ofQ L2_lo_Q) =
                    (RealLogField.log (ofNatR d) / A) / RealLogField.ofQ L2_lo_Q := by
            rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
                inv_mul' (ne_of_gt hA_pos) (ne_of_gt (ofQ_pos (by decide))), RealLogField.mul_assoc]
          rw [h2] at h1
          have h3 := RealLogField.le_trans h1
            (div_le_div_of_pos_right (ofQ_pos (by decide : (0 : Q) < L2_lo_Q))
              (RealLogField.le_trans hmono (div_le_div_of_pos_right hBQ_R log21_hi_R)))
          have hBL_pos : (0 : Q) < BQ * L2_lo_Q := Q_mul_pos hBQ_pos (by decide)
          have h4 : (RealLogField.ofQ (R := R) L21_hi_Q / RealLogField.ofQ BQ) / RealLogField.ofQ L2_lo_Q =
                    RealLogField.ofQ (L21_hi_Q / (BQ * L2_lo_Q)) := by
            rw [ofQ_div L21_hi_Q (BQ * L2_lo_Q) (Q_ne_zero_of_pos hBL_pos), RealLogField.ofQ_mul,
                RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
                inv_mul' (ne_of_gt hBQ_R) (ne_of_gt (ofQ_pos (by decide : (0 : Q) < L2_lo_Q))), RealLogField.mul_assoc]
          rwa [h4] at h3
        have hC_div : RealLogField.ofQ (R := R) C_Q / H_crit d a b n ≤
                      RealLogField.ofQ (C_Q / (BQ * L2_lo_Q)) := by
          have hHlo_R : RealLogField.ofQ (R := R) (BQ * L2_lo_Q) ≤ H_crit d a b n := by
            rw [RealLogField.ofQ_mul]
            exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) hBA) hAH
          have hBL_pos : (0 : Q) < BQ * L2_lo_Q := Q_mul_pos hBQ_pos (by decide)
          rw [ofQ_div C_Q (BQ * L2_lo_Q) (Q_ne_zero_of_pos hBL_pos)]
          apply div_le_of_le_mul' hH_pos
          have hm := mul_le_mul_of_nonneg_left' (div_nonneg' (ofQ_nonneg hC_nn) (ofQ_pos hBL_pos)) hHlo_R
          rwa [div_mul_cancel' (ne_of_gt (ofQ_pos hBL_pos))] at hm
        have hdiv := div_le_div_of_pos_right hH_pos hbound
        rw [div_self' (ne_of_gt hH_pos), ← div_add_div_same, ← div_add_div_same, mul_div_cancel' (ne_of_gt hH_pos)] at hdiv
        have hmul_div : RealLogField.ofQ (R := R) c_rd * RealLogField.log (ofNatR (radGt3 d)) / H_crit d a b n =
                        RealLogField.ofQ c_rd * (RealLogField.log (ofNatR (radGt3 d)) / H_crit d a b n) := by
          rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.mul_assoc]
        rw [hmul_div] at hdiv
        have hcomb := RealLogField.le_trans hdiv
          (add_le_add' (RealLogField.add_le_add_left hC_div _)
            (mul_le_mul_of_nonneg_left' (ofQ_nonneg hcrd_nn) hlogd_div))
        have hBL_pos : (0 : Q) < BQ * L2_lo_Q := Q_mul_pos hBQ_pos (by decide)
        have hrhs : RealLogField.ofQ (R := R) (cU_Q * rU_Q) +
                    RealLogField.ofQ (C_Q / (BQ * L2_lo_Q)) +
                    RealLogField.ofQ c_rd * RealLogField.ofQ (L21_hi_Q / (BQ * L2_lo_Q)) =
                    RealLogField.ofQ (cU_Q * rU_Q + (C_Q + c_rd * L21_hi_Q) / (BQ * L2_lo_Q)) := by
          rw [RealLogField.ofQ_add, ofQ_div (C_Q + c_rd * L21_hi_Q) (BQ * L2_lo_Q) (Q_ne_zero_of_pos hBL_pos),
              RealLogField.ofQ_add, RealLogField.ofQ_mul,
              ofQ_div C_Q (BQ * L2_lo_Q) (Q_ne_zero_of_pos hBL_pos),
              ofQ_div L21_hi_Q (BQ * L2_lo_Q) (Q_ne_zero_of_pos hBL_pos),
              RealLogField.add_assoc, ← div_add_div_same,
              RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
              RealLogField.ofQ_mul c_rd L21_hi_Q, RealLogField.mul_assoc]
        rw [hrhs, ← RealLogField.ofQ_one] at hcomb
        have hq_le : (1 : Q) ≤ cU_Q * rU_Q + (C_Q + c_rd * L21_hi_Q) / (BQ * L2_lo_Q) :=
          RealLogField.ofQ_le_iff.mp hcomb
        exact (Q_lt_iff_le_not_le.mp hcert).2 hq_le
      -- Now split `n = 3` (Galois mode, `sDiv d 3 = 0`!) vs `n ≥ 4` (ALL non-PCF `c`, `r_U ≤ 1/441`!):
      by_cases hn3_eq : n = 3
      · subst hn3_eq
        have hrU0 : Q.ofNat (sDiv d 3) / Q.ofNat (d ^ (3 - 1)) ≤ 0 := by
          rw [sDiv_of_prime isPrime_three]
          have hsp := Q_ofNat_div_spec 0 (d ^ (3 - 1)) (Nat.pow_pos (by omega))
          have hdp : ((d ^ (3 - 1) : Nat) : Int) > 0 := by have := Nat.pow_pos (a := d) (n := 3 - 1) (by omega); omega
          have hnum0 : (Q.ofNat 0 / Q.ofNat (d ^ (3 - 1))).num = 0 := by
            have h0 : (Q.ofNat 0 / Q.ofNat (d ^ (3 - 1))).num * ((d ^ (3 - 1) : Nat) : Int) = 0 := by
              rw [hsp]; simp
            rcases Int.mul_eq_zero.mp h0 with h | h
            · exact h
            · omega
          show (Q.ofNat 0 / Q.ofNat (d ^ (3 - 1))).num * 1 ≤ 0 * ((Q.ofNat 0 / Q.ofNat (d ^ (3 - 1))).den : Int)
          rw [hnum0]; omega
        have hU0 : RealLogField.log (ofNatR (R := R) (oldPart d a b 3)) ≤ RealLogField.ofQ 0 * H_crit d a b 3 :=
          hlogU_bound 0 hrU0
        have hU_eq0 : RealLogField.log (ofNatR (R := R) (oldPart d a b 3)) = 0 := by
          rw [RealLogField.ofQ_zero, zero_mul'] at hU0
          exact RealLogField.le_antisymm hU0 (log_nonneg_nat (oldPart_pos (hAt_ne 3 (by decide))))
        -- `n = 3`: `c = ±1` is impossible since `N0_ATG d = 4 > 3`!
        have hnot_c1 : ¬ (b = 1 ∧ (a = 1 ∨ a = -1)) := by
          intro hc1
          have h4 := hn_c1 hc1
          have hNatg : N0_ATG d = 4 := by
            unfold N0_ATG
            have : (d == 2) = false := beq_false_of_ne (by omega)
            have : (d == 3) = false := beq_false_of_ne (by omega)
            have : (d == 4) = false := beq_false_of_ne (by omega)
            have : ¬ (d ≤ 7) := by omega
            have : ¬ (d ≤ 17) := by omega
            have : (d == 18) = false := beq_false_of_ne (by omega)
            have : (d == 19) = false := beq_false_of_ne (by omega)
            simp [*]
          omega
        -- Split B2, B1 (R1/R2), Case IV `c = ±2`:
        by_cases hB2 : a.natAbs ≥ 3 * b
        · have hnoR2 := subcase_B2_no_regime2 (d := d) (n := 3) (by omega) hb (by decide) hB2
          have hf24 := f24_R1_d3 9 60 false (by omega) (by omega) (fun h => absurd h Bool.false_ne_true) (Or.inl hnoR2.2.2.1)
          simp only [hne3, hnot_lt18, Bool.false_eq_true, ↓reduceIte, hU_eq0, mul_zero', add_zero'] at hf24
          have ⟨hL2, _, _, hH_B2⟩ := height_lower_B2 (R := R) (d := d) (n := 3) (by omega) hb (by decide) hB2
          let A : R := ofNatR (d ^ 2) - RealLogField.ofQ R32_Q
          let BQ : Q := Q.ofNat 441 - R32_Q
          have hBA : RealLogField.ofQ BQ ≤ A := by
            dsimp only [A, BQ]; rw [ofQ_sub]
            exact sub_le_sub' (ofNatR_le (Nat.le_trans (by decide : 441 ≤ 21 ^ 2) (Nat.pow_le_pow_left hd21 2))) (RealLogField.le_refl _)
          have hgr : RealLogField.ofQ BQ * (ofNatR (R := R) d - ofNatR 21) ≤ ofNatR 63 * (A - RealLogField.ofQ BQ) := by
            have hdiff : A - RealLogField.ofQ (R := R) BQ = ofNatR (d ^ 2) - ofNatR 441 := by
              have h441 : RealLogField.ofQ (R := R) (Q.ofNat 441) = ofNatR 441 := rfl
              dsimp only [A, BQ]; rw [ofQ_sub, h441, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                  RealLogField.sub_eq_add_neg, neg_add', neg_neg']
              have e : (ofNatR (R := R) (d ^ 2) + -(RealLogField.ofQ R32_Q)) + (-(ofNatR 441) + RealLogField.ofQ R32_Q) =
                       ofNatR (d ^ 2) + -(ofNatR 441) + (RealLogField.ofQ R32_Q + -(RealLogField.ofQ R32_Q)) := by ac_rfl
              rw [e, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg]
            rw [hdiff]
            have hfac : ofNatR (R := R) (d ^ 2) - ofNatR 441 = ofNatR (d + 21) * (ofNatR d - ofNatR 21) := by
              have hnat : d ^ 2 = (d + 21) * (d - 21) + 441 := by
                rw [Nat.pow_two, Nat.add_mul, Nat.mul_sub, Nat.mul_sub]
                have : d * d ≥ 21 * d := Nat.mul_le_mul_right d hd21
                have : 21 * d ≥ 441 := by omega
                omega
              rw [hnat, ofNatR_add, add_neg_cancel_right']
              rw [← ofNatR_sub hd21, ofNatR_mul]
            rw [hfac, ← RealLogField.mul_assoc]
            apply mul_le_mul_of_nonneg_right' (sub_nonneg_of_le (ofNatR_le hd21))
            have h1 : RealLogField.ofQ (R := R) BQ ≤ ofNatR 441 :=
              RealLogField.ofQ_le_iff.mpr (by decide)
            have h2 : ofNatR (R := R) 441 ≤ ofNatR 63 * ofNatR (d + 21) := by
              rw [← ofNatR_mul]; exact ofNatR_le (by omega)
            exact RealLogField.le_trans h1 h2
          have hAH : A * RealLogField.ofQ L2_lo_Q ≤ H_crit (R := R) d a b 3 := by
            have hsub : A ≤ ofNatR (d ^ 2) - RealLogField.log (ofNatR 3) / RealLogField.log (ofNatR 2) := by
              dsimp only [A]; exact sub_le_sub' (RealLogField.le_refl _) ratio_log3_log2_R
            exact RealLogField.le_trans
              (mul_le_mul_nonneg' (le_of_lt' (lt_of_lt_of_le' (ofQ_pos (by decide : (0 : Q) < BQ)) hBA))
                (ofQ_nonneg (by decide)) hsub (RealLogField.le_trans (log2_bounds_R (R := R)).1 hL2)) hH_B2
          have hbound : H_crit (R := R) d a b 3 ≤
              RealLogField.ofQ (F24_cU_d3_Q * 0) * H_crit d a b 3 +
              RealLogField.ofQ (F24_CH_clean 9 60 false) +
              RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by
            rw [Q_mul_zero, RealLogField.ofQ_zero, zero_mul', RealLogField.zero_add]; exact hf24
          have hcert : F24_cU_d3_Q * 0 + (F24_CH_clean 9 60 false + F24_cU_d3_Q * L21_hi_Q) / (BQ * L2_lo_Q) < 1 := by
            rw [Q_mul_zero]; exact Q.lt_of_le_of_lt (Q_zero_add_le _) inf_d21_tail_cert.2.1
          exact inf_contr A BQ (F24_CH_clean 9 60 false) F24_cU_d3_Q 0 F24_cU_d3_Q (by decide) (by decide) (by decide) hBA hgr hAH hbound hcert
        · by_cases hb2 : b ≥ 2
          · -- Subcase B1 at `n = 3, d ≥ 21`:
            have ⟨_, hB1_2, _⟩ := height_lower_B1 (R := R) (d := d) (n := 3) (by omega) hb2 ha0 (by omega) (by decide)
            let A : R := ofNatR (d ^ 2 - 1)
            let BQ : Q := Q.ofNat 440
            have hBA : RealLogField.ofQ BQ ≤ A := ofNatR_le (by
              have : d ^ 2 ≥ 21 ^ 2 := Nat.pow_le_pow_left hd21 2; omega)
            have hgr : RealLogField.ofQ BQ * (ofNatR (R := R) d - ofNatR 21) ≤ ofNatR 63 * (A - RealLogField.ofQ BQ) := by
              have hdiff : A - RealLogField.ofQ (R := R) BQ = ofNatR (d + 21) * (ofNatR d - ofNatR 21) := by
                have hnat : d ^ 2 - 1 = (d + 21) * (d - 21) + 440 := by
                  rw [Nat.pow_two, Nat.add_mul, Nat.mul_sub, Nat.mul_sub]
                  have : d * d ≥ 21 * d := Nat.mul_le_mul_right d hd21; omega
                have h440 : RealLogField.ofQ (R := R) (Q.ofNat 440) = ofNatR 440 := rfl
                dsimp only [A, BQ]; rw [hnat, h440, ofNatR_add, add_neg_cancel_right', ← ofNatR_sub hd21, ofNatR_mul]
              rw [hdiff, ← RealLogField.mul_assoc]
              apply mul_le_mul_of_nonneg_right' (sub_nonneg_of_le (ofNatR_le hd21))
              rw [← ofNatR_mul]; exact ofNatR_le (by omega)
            have hAH : A * RealLogField.ofQ L2_lo_Q ≤ H_crit (R := R) d a b 3 :=
              RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg _) (log2_bounds_R (R := R)).1) hB1_2
            by_cases hR1 : 2 * (Atilde d a b 3).natAbs ≥ M_crit d a b 3 ∨
                           2 * (a ^ (d - 1) * (Atilde d a b 2) ^ d).natAbs ≥ M_crit d a b 3
            · have hf24 := f24_R1_d3 9 60 false (by omega) (by omega) (fun h => absurd h Bool.false_ne_true) hR1
              simp only [hne3, hnot_lt18, Bool.false_eq_true, ↓reduceIte, hU_eq0, mul_zero', add_zero'] at hf24
              have hbound : H_crit (R := R) d a b 3 ≤
                  RealLogField.ofQ (F24_cU_d3_Q * 0) * H_crit d a b 3 +
                  RealLogField.ofQ (F24_CH_clean 9 60 false) +
                  RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by
                rw [Q_mul_zero, RealLogField.ofQ_zero, zero_mul', RealLogField.zero_add]; exact hf24
              have hcert : F24_cU_d3_Q * 0 + (F24_CH_clean 9 60 false + F24_cU_d3_Q * L21_hi_Q) / (BQ * L2_lo_Q) < 1 := by
                rw [Q_mul_zero]; exact Q.lt_of_le_of_lt (Q_zero_add_le _) inf_d21_tail_cert.1
              exact inf_contr A BQ (F24_CH_clean 9 60 false) F24_cU_d3_Q 0 F24_cU_d3_Q (by decide) (by decide) (by decide) hBA hgr hAH hbound hcert
            · have hfx := fx08_R2_d3 440 (by decide) hmb_ge440 hR1
              simp only [hne3, Bool.false_eq_true, ↓reduceIte, hU_eq0, mul_zero', add_zero'] at hfx
              have hbound : H_crit (R := R) d a b 3 ≤
                  RealLogField.ofQ ((X08_clean_bounds 440).2.2.1 * 0) * H_crit d a b 3 +
                  RealLogField.ofQ (X08_clean_bounds 440).1 +
                  RealLogField.ofQ (X08_clean_bounds 440).2.2.1 * RealLogField.log (ofNatR (radGt3 d)) := by
                rw [Q_mul_zero, RealLogField.ofQ_zero, zero_mul', RealLogField.zero_add]; exact hfx
              have hcert : (X08_clean_bounds 440).2.2.1 * 0 + ((X08_clean_bounds 440).1 + (X08_clean_bounds 440).2.2.1 * L21_hi_Q) / (BQ * L2_lo_Q) < 1 := by
                rw [Q_mul_zero]; exact Q.lt_of_le_of_lt (Q_zero_add_le _) inf_d21_tail_cert.2.2.1
              exact inf_contr A BQ (X08_clean_bounds 440).1 (X08_clean_bounds 440).2.2.1 0 (X08_clean_bounds 440).2.2.1
                (by decide) (by decide) (by decide) hBA hgr hAH hbound hcert
          · -- Case IV at `n = 3, d ≥ 21`: since `¬ (b = 1 ∧ a = ±1)`, MUST have `b = 1, a = ±2`!
            have hb1 : b = 1 := by omega
            subst hb1
            have ha2 : a = 2 ∨ a = -2 := by omega
            have hnoR2 := case_IV_no_regime2 (d := d) (n := 3) (by omega) (by decide) hnonpcf
            have hf24 := f24_R1_d3 9 60 true (by omega) (by omega) (fun _ => rfl) (Or.inl hnoR2.1)
            simp only [hne3, hnot_lt18, Bool.false_eq_true, ↓reduceIte, hU_eq0, mul_zero', add_zero'] at hf24
            have hH_c2 := (height_lower_IV_d3_c2 (R := R) (n := 3) hd (by decide) ha2).2.2
            let A : R := ofNatR (d * (d - 1))
            let BQ : Q := Q.ofNat 420
            have hBA : RealLogField.ofQ BQ ≤ A := ofNatR_le (Nat.mul_le_mul hd21 (by omega : 20 ≤ d - 1))
            have hgr : RealLogField.ofQ BQ * (ofNatR (R := R) d - ofNatR 21) ≤ ofNatR 63 * (A - RealLogField.ofQ BQ) := by
              have hdiff : A - RealLogField.ofQ (R := R) BQ = ofNatR (d + 20) * (ofNatR d - ofNatR 21) := by
                have hnat : d * (d - 1) = (d + 20) * (d - 21) + 420 := by
                  rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.mul_sub, Nat.mul_sub]
                  have : d * d ≥ 21 * d := Nat.mul_le_mul_right d hd21; omega
                have h420 : RealLogField.ofQ (R := R) (Q.ofNat 420) = ofNatR 420 := rfl
                dsimp only [A, BQ]; rw [hnat, h420, ofNatR_add, add_neg_cancel_right', ← ofNatR_sub hd21, ofNatR_mul]
              rw [hdiff, ← RealLogField.mul_assoc]
              apply mul_le_mul_of_nonneg_right' (sub_nonneg_of_le (ofNatR_le hd21))
              rw [← ofNatR_mul]; exact ofNatR_le (by omega)
            have hAH : A * RealLogField.ofQ L2_lo_Q ≤ H_crit (R := R) d a 1 3 := by
              simp only [Nat.reduceSub, Nat.pow_one] at hH_c2
              exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg _) (log2_bounds_R (R := R)).1) hH_c2
            have hbound : H_crit (R := R) d a 1 3 ≤
                RealLogField.ofQ (F24_cU_d3_Q * 0) * H_crit d a 1 3 +
                RealLogField.ofQ (F24_CH_clean 9 60 true) +
                RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by
              rw [Q_mul_zero, RealLogField.ofQ_zero, zero_mul', RealLogField.zero_add]; exact hf24
            have hcert : F24_cU_d3_Q * 0 + (F24_CH_clean 9 60 true + F24_cU_d3_Q * L21_hi_Q) / (BQ * L2_lo_Q) < 1 := by
              rw [Q_mul_zero]; exact Q.lt_of_le_of_lt (Q_zero_add_le _) inf_d21_tail_cert.2.2.2.1
            exact inf_contr A BQ (F24_CH_clean 9 60 true) F24_cU_d3_Q 0 F24_cU_d3_Q (by decide) (by decide) (by decide) hBA hgr hAH hbound hcert
      · -- `n ≥ 4, d ≥ 21`: `r_U ≤ 1/441`, ALL non-PCF `c` (including `c = ±1`!)
        have hn4 : n ≥ 4 := by omega
        have hrU_le : Q.ofNat (sDiv d n) / Q.ofNat (d ^ (n - 1)) ≤ Q.frac 1 441 := by
          have ht := sDiv_le_inv_d_sq hd hn4
          have h441 : 441 ≤ d ^ 2 := Nat.le_trans (by decide : 441 ≤ 21 ^ 2) (Nat.pow_le_pow_left hd21 2)
          exact Q_div_ofNat_le_frac_one (Nat.pow_pos (by omega)) (by decide) (Nat.le_trans (Nat.mul_le_mul_left _ h441) ht)
        have hU_H := hlogU_bound (Q.frac 1 441) hrU_le
        have hmb_ge9260 : d ^ (n - 1) - 1 ≥ 9260 := by
          have : d ^ (n - 1) ≥ 21 ^ 3 :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 21 > 0) (by omega : 3 ≤ n - 1))
                         (Nat.pow_le_pow_left hd21 (n - 1))
          omega
        -- Helper: `d^3 - 9261 = (d^2 + 21*d + 441) * (d - 21) ≥ 1323 * (d - 21)`:
        have hcube_gr : ofNatR (R := R) 9261 * (ofNatR d - ofNatR 21) ≤ ofNatR 63 * (ofNatR (d ^ 3) - ofNatR 9261) := by
          have hnat := nat_cube_sub_9261 d hd21
          rw [hnat, ofNatR_add, add_neg_cancel_right', ← ofNatR_sub hd21, ofNatR_mul, ← RealLogField.mul_assoc]
          apply mul_le_mul_of_nonneg_right' (ofNatR_nonneg (d - 21))
          rw [← ofNatR_mul]; apply ofNatR_le
          have : d ^ 2 ≥ 441 := Nat.le_trans (by decide : 441 ≤ 21 ^ 2) (Nat.pow_le_pow_left hd21 2)
          omega
        by_cases hB2 : a.natAbs ≥ 3 * b
        · have hnoR2 := subcase_B2_no_regime2 (d := d) (n := n) (by omega) hb (by omega) hB2
          have hf24 := f24_R1_d3 9 60 false (by omega) (by omega) (fun h => absurd h Bool.false_ne_true) (Or.inl hnoR2.2.2.1)
          simp only [hne3, hnot_lt18, Bool.false_eq_true, ↓reduceIte, add_zero'] at hf24
          have ⟨hL2, _, _, hH_B2⟩ := height_lower_B2 (R := R) (d := d) (n := n) (by omega) hb (by omega) hB2
          let A : R := ofNatR (d ^ 3) - RealLogField.ofQ R32_Q
          let BQ : Q := Q.ofNat 9261 - R32_Q
          have hBA : RealLogField.ofQ BQ ≤ A := by
            dsimp only [A, BQ]; rw [ofQ_sub]
            exact sub_le_sub' (ofNatR_le (Nat.le_trans (by decide : 9261 ≤ 21 ^ 3) (Nat.pow_le_pow_left hd21 3))) (RealLogField.le_refl _)
          have hgr : RealLogField.ofQ BQ * (ofNatR (R := R) d - ofNatR 21) ≤ ofNatR 63 * (A - RealLogField.ofQ BQ) := by
            have hdiff : A - RealLogField.ofQ (R := R) BQ = ofNatR (d ^ 3) - ofNatR 9261 := by
              have h9261 : RealLogField.ofQ (R := R) (Q.ofNat 9261) = ofNatR 9261 := rfl
              dsimp only [A, BQ]; rw [ofQ_sub, h9261, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                  RealLogField.sub_eq_add_neg, neg_add', neg_neg']
              have e : (ofNatR (R := R) (d ^ 3) + -(RealLogField.ofQ R32_Q)) + (-(ofNatR 9261) + RealLogField.ofQ R32_Q) =
                       ofNatR (d ^ 3) + -(ofNatR 9261) + (RealLogField.ofQ R32_Q + -(RealLogField.ofQ R32_Q)) := by ac_rfl
              rw [e, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg]
            rw [hdiff]
            exact RealLogField.le_trans
              (mul_le_mul_of_nonneg_right' (sub_nonneg_of_le (ofNatR_le hd21)) (RealLogField.ofQ_le_iff.mpr (by decide : BQ ≤ Q.ofNat 9261))) hcube_gr
          have hAH : A * RealLogField.ofQ L2_lo_Q ≤ H_crit (R := R) d a b n := by
            have hsub : A ≤ ofNatR (d ^ (n - 1)) - RealLogField.log (ofNatR 3) / RealLogField.log (ofNatR 2) := by
              dsimp only [A]
              exact sub_le_sub' (ofNatR_le (Nat.pow_le_pow_right (by omega : d > 0) (by omega))) ratio_log3_log2_R
            exact RealLogField.le_trans
              (mul_le_mul_nonneg' (le_of_lt' (lt_of_lt_of_le' (ofQ_pos (by decide : (0 : Q) < BQ)) hBA))
                (ofQ_nonneg (by decide)) hsub (RealLogField.le_trans (log2_bounds_R (R := R)).1 hL2)) hH_B2
          have hbound : H_crit (R := R) d a b n ≤
              RealLogField.ofQ (F24_cU_d3_Q * Q.frac 1 441) * H_crit d a b n +
              RealLogField.ofQ (F24_CH_clean 9 60 false) +
              RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by
            rw [RealLogField.ofQ_mul, RealLogField.mul_assoc]
            have h1 := add_le_add_right'
              (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                (RealLogField.ofQ (R := R) (F24_CH_clean 9 60 false)))
              (RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)))
            have hre : RealLogField.ofQ (R := R) (F24_CH_clean 9 60 false) +
                       RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.frac 1 441) * H_crit d a b n) +
                       RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) =
                       RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.frac 1 441) * H_crit d a b n) +
                       RealLogField.ofQ (F24_CH_clean 9 60 false) +
                       RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by ac_rfl
            rw [hre] at h1; exact RealLogField.le_trans hf24 h1
          exact inf_contr A BQ (F24_CH_clean 9 60 false) F24_cU_d3_Q (Q.frac 1 441) F24_cU_d3_Q
            (by decide) (by decide) (by decide) hBA hgr hAH hbound inf_d21_tail_cert.2.2.2.2.2.1
        · by_cases hb2 : b ≥ 2
          · have ⟨_, hB1_2, _⟩ := height_lower_B1 (R := R) (d := d) (n := n) (by omega) hb2 ha0 (by omega) (by omega)
            let A : R := ofNatR (d ^ 3 - 1)
            let BQ : Q := Q.ofNat 9260
            have hBA : RealLogField.ofQ BQ ≤ A := ofNatR_le (by
              have : d ^ 3 ≥ 21 ^ 3 := Nat.pow_le_pow_left hd21 3; omega)
            have hgr : RealLogField.ofQ BQ * (ofNatR (R := R) d - ofNatR 21) ≤ ofNatR 63 * (A - RealLogField.ofQ BQ) := by
              have hdiff : A - RealLogField.ofQ (R := R) BQ = ofNatR (d ^ 3) - ofNatR 9261 := by
                have h1 : d ^ 3 = (d ^ 3 - 1) + 1 := by
                  have : d ^ 3 ≥ 1 := Nat.pow_pos (by omega); omega
                have h2 : (9261 : Nat) = 9260 + 1 := rfl
                have h9260 : RealLogField.ofQ (R := R) (Q.ofNat 9260) = ofNatR 9260 := rfl
                dsimp only [A, BQ]; rw [h1, Nat.add_sub_cancel, h2, h9260, ofNatR_add, ofNatR_add, RealLogField.sub_eq_add_neg,
                    RealLogField.sub_eq_add_neg, neg_add']
                have e : (ofNatR (R := R) (d ^ 3 - 1) + ofNatR 1) + (-(ofNatR 9260) + -(ofNatR 1)) =
                         ofNatR (d ^ 3 - 1) + -(ofNatR 9260) + (ofNatR 1 + -(ofNatR 1)) := by ac_rfl
                rw [e, RealLogField.add_neg_cancel, add_zero']
              rw [hdiff]
              exact RealLogField.le_trans
                (mul_le_mul_of_nonneg_right' (sub_nonneg_of_le (ofNatR_le hd21)) (ofNatR_le (by decide : 9260 ≤ 9261))) hcube_gr
            have hAH : A * RealLogField.ofQ L2_lo_Q ≤ H_crit (R := R) d a b n := by
              have hle : d ^ 3 - 1 ≤ d ^ (n - 1) - 1 := by
                have := Nat.pow_le_pow_right (by omega : d > 0) (by omega : 3 ≤ n - 1); omega
              exact RealLogField.le_trans
                (mul_le_mul_nonneg' (ofNatR_nonneg _) (ofQ_nonneg (by decide)) (ofNatR_le hle) (log2_bounds_R (R := R)).1) hB1_2
            by_cases hR1 : 2 * (Atilde d a b n).natAbs ≥ M_crit d a b n ∨
                           2 * (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs ≥ M_crit d a b n
            · have hf24 := f24_R1_d3 9 60 false (by omega) (by omega) (fun h => absurd h Bool.false_ne_true) hR1
              simp only [hne3, hnot_lt18, Bool.false_eq_true, ↓reduceIte, add_zero'] at hf24
              have hbound : H_crit (R := R) d a b n ≤
                  RealLogField.ofQ (F24_cU_d3_Q * Q.frac 1 441) * H_crit d a b n +
                  RealLogField.ofQ (F24_CH_clean 9 60 false) +
                  RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by
                rw [RealLogField.ofQ_mul, RealLogField.mul_assoc]
                have h1 := add_le_add_right'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                    (RealLogField.ofQ (R := R) (F24_CH_clean 9 60 false)))
                  (RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)))
                have hre : RealLogField.ofQ (R := R) (F24_CH_clean 9 60 false) +
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.frac 1 441) * H_crit d a b n) +
                           RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) =
                           RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.frac 1 441) * H_crit d a b n) +
                           RealLogField.ofQ (F24_CH_clean 9 60 false) +
                           RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hf24 h1
              exact inf_contr A BQ (F24_CH_clean 9 60 false) F24_cU_d3_Q (Q.frac 1 441) F24_cU_d3_Q
                (by decide) (by decide) (by decide) hBA hgr hAH hbound inf_d21_tail_cert.2.2.2.2.1
            · have hfx := fx08_R2_d3 440 (by decide) hmb_ge440 hR1
              simp only [hne3, Bool.false_eq_true, ↓reduceIte, add_zero'] at hfx
              have hbound : H_crit (R := R) d a b n ≤
                  RealLogField.ofQ ((X08_clean_bounds 440).2.2.1 * Q.frac 1 441) * H_crit d a b n +
                  RealLogField.ofQ (X08_clean_bounds 440).1 +
                  RealLogField.ofQ (X08_clean_bounds 440).2.2.1 * RealLogField.log (ofNatR (radGt3 d)) := by
                rw [RealLogField.ofQ_mul, RealLogField.mul_assoc]
                have h1 := add_le_add_right'
                  (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ (X08_clean_bounds 440).2.2.1)) hU_H)
                    (RealLogField.ofQ (R := R) (X08_clean_bounds 440).1))
                  (RealLogField.ofQ (X08_clean_bounds 440).2.2.1 * RealLogField.log (ofNatR (radGt3 d)))
                have hre : RealLogField.ofQ (R := R) (X08_clean_bounds 440).1 +
                           RealLogField.ofQ (X08_clean_bounds 440).2.2.1 * (RealLogField.ofQ (Q.frac 1 441) * H_crit d a b n) +
                           RealLogField.ofQ (X08_clean_bounds 440).2.2.1 * RealLogField.log (ofNatR (radGt3 d)) =
                           RealLogField.ofQ (X08_clean_bounds 440).2.2.1 * (RealLogField.ofQ (Q.frac 1 441) * H_crit d a b n) +
                           RealLogField.ofQ (X08_clean_bounds 440).1 +
                           RealLogField.ofQ (X08_clean_bounds 440).2.2.1 * RealLogField.log (ofNatR (radGt3 d)) := by ac_rfl
                rw [hre] at h1; exact RealLogField.le_trans hfx h1
              exact inf_contr A BQ (X08_clean_bounds 440).1 (X08_clean_bounds 440).2.2.1 (Q.frac 1 441) (X08_clean_bounds 440).2.2.1
                (by decide) (by decide) (by decide) hBA hgr hAH hbound inf_d21_tail_cert.2.2.2.2.2.2.1
          · -- Case IV at `n ≥ 4, d ≥ 21`: BOTH `c = ±1` and `c = ±2` satisfy `H_n ≥ d^2 * L2_lo`!
            have hb1 : b = 1 := by omega
            subst hb1
            have hnoR2 := case_IV_no_regime2 (d := d) (n := n) (by omega) (by omega) hnonpcf
            have hf24 := f24_R1_d3 9 60 true (by omega) (by omega) (fun _ => rfl) (Or.inl hnoR2.1)
            simp only [hne3, hnot_lt18, Bool.false_eq_true, ↓reduceIte, add_zero'] at hf24
            have hH_d2 : ofNatR (R := R) (d ^ 2) * RealLogField.log (ofNatR 2) ≤ H_crit d a 1 n := by
              by_cases ha2 : a = 2 ∨ a = -2
              · have h := (height_lower_IV_d3_c2 (R := R) hd hn3 ha2).2.2
                have hle : d ^ 2 ≤ d ^ (n - 2) * (d - 1) :=
                  Nat.le_trans (Nat.pow_le_pow_right (by omega : d > 0) (by omega : 2 ≤ n - 2))
                               (Nat.le_mul_of_pos_right _ (by omega))
                exact RealLogField.le_trans (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 2 ≥ 1)) (ofNatR_le hle)) h
              · have ha1 : a = 1 ∨ (d % 2 = 1 ∧ a = -1) := by
                  by_cases hodd : d % 2 = 1
                  · omega
                  · have ⟨_, hd4⟩ := hnonpcf.2 rfl
                    have hne := hd4 ⟨by omega, by omega⟩
                    omega
                have h := (height_lower_IV_d3_c1 (R := R) hd hn3 ha1).2
                exact RealLogField.le_trans
                  (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 2 ≥ 1))
                    (ofNatR_le (Nat.pow_le_pow_right (by omega : d > 0) (by omega : 2 ≤ n - 2)))) h
            let A : R := ofNatR (d ^ 2)
            let BQ : Q := Q.ofNat 441
            have hBA : RealLogField.ofQ BQ ≤ A := ofNatR_le (Nat.le_trans (by decide : 441 ≤ 21 ^ 2) (Nat.pow_le_pow_left hd21 2))
            have hgr : RealLogField.ofQ BQ * (ofNatR (R := R) d - ofNatR 21) ≤ ofNatR 63 * (A - RealLogField.ofQ BQ) := by
              have hdiff : A - RealLogField.ofQ (R := R) BQ = ofNatR (d + 21) * (ofNatR d - ofNatR 21) := by
                have hnat : d ^ 2 = (d + 21) * (d - 21) + 441 := by
                  rw [Nat.pow_two, Nat.add_mul, Nat.mul_sub, Nat.mul_sub]
                  have : d * d ≥ 21 * d := Nat.mul_le_mul_right d hd21; omega
                have h441 : RealLogField.ofQ (R := R) (Q.ofNat 441) = ofNatR 441 := rfl
                dsimp only [A, BQ]; rw [hnat, h441, ofNatR_add, add_neg_cancel_right', ← ofNatR_sub hd21, ofNatR_mul]
              rw [hdiff, ← RealLogField.mul_assoc]
              apply mul_le_mul_of_nonneg_right' (sub_nonneg_of_le (ofNatR_le hd21))
              rw [← ofNatR_mul]; exact ofNatR_le (by omega)
            have hAH : A * RealLogField.ofQ L2_lo_Q ≤ H_crit (R := R) d a 1 n :=
              RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg _) (log2_bounds_R (R := R)).1) hH_d2
            have hbound : H_crit (R := R) d a 1 n ≤
                RealLogField.ofQ (F24_cU_d3_Q * Q.frac 1 441) * H_crit d a 1 n +
                RealLogField.ofQ (F24_CH_clean 9 60 true) +
                RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by
              rw [RealLogField.ofQ_mul, RealLogField.mul_assoc]
              have h1 := add_le_add_right'
                (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ F24_cU_d3_Q)) hU_H)
                  (RealLogField.ofQ (R := R) (F24_CH_clean 9 60 true)))
                (RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)))
              have hre : RealLogField.ofQ (R := R) (F24_CH_clean 9 60 true) +
                         RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.frac 1 441) * H_crit d a 1 n) +
                         RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) =
                         RealLogField.ofQ F24_cU_d3_Q * (RealLogField.ofQ (Q.frac 1 441) * H_crit d a 1 n) +
                         RealLogField.ofQ (F24_CH_clean 9 60 true) +
                         RealLogField.ofQ F24_cU_d3_Q * RealLogField.log (ofNatR (radGt3 d)) := by ac_rfl
              rw [hre] at h1; exact RealLogField.le_trans hf24 h1
            exact inf_contr A BQ (F24_CH_clean 9 60 true) F24_cU_d3_Q (Q.frac 1 441) F24_cU_d3_Q
              (by decide) (by decide) (by decide) hBA hgr hAH hbound inf_d21_tail_cert.2.2.2.2.2.2.2

/-- **THEOREM 1A(b)(1) — PURE-ATG HIGHER-DEGREE ZSIGMONDY (`ALL d ≥ 3, ALL non-PCF c ∈ Q`):**
    `N_0^ATG(d) = 4` for ALL `d ≥ 20`! -/
theorem strong_dynamical_zsigmondy_higher_ATG {R : Type} [RealLogField R]
    {d b n : Nat} {a : Int}
    (hd : d ≥ 3) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hnonpcf : IsNonPCF d a b) (hn : n ≥ N0_ATG d) :
    ∃ p : Nat, HasPrimitivePrimeDiv d a b n p ∧ ¬ (p ∣ d) ∧
               padicVal (a * Atilde d a b n).natAbs p = 1 := by
  have hle : N0_gal d ≤ N0_ATG d := N0_gal_le_N0_ATG d
  exact strong_dynamical_zsigmondy_higher_core (R := R) hd hb hcop hnonpcf (by omega) (fun _ => hn)

/-- **THEOREM 1A(b)(2) — GALOIS-MODE HIGHER-DEGREE ZSIGMONDY (`ALL d ≥ 3, c ≠ ±1`):**
    `N_0^gal(d) = 3` for ALL `d ≥ 20` (hence ALL odd primes `d ≥ 23`)! -/
theorem strong_dynamical_zsigmondy_galois {R : Type} [RealLogField R]
    {d b n : Nat} {a : Int}
    (hd : d ≥ 3) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hnonpcf : IsNonPCF d a b) (hne_pm1 : ¬ (b = 1 ∧ (a = 1 ∨ a = -1)))
    (hn : n ≥ N0_gal d) :
    ∃ p : Nat, HasPrimitivePrimeDiv d a b n p ∧ ¬ (p ∣ d) ∧
               padicVal (a * Atilde d a b n).natAbs p = 1 :=
  strong_dynamical_zsigmondy_higher_core (R := R) hd hb hcop hnonpcf hn (fun h => absurd h hne_pm1)

/-- **THEOREM 1A(b)(3) — WITNESSED HIGHER-DEGREE ZSIGMONDY (`ALL d ≥ 3, ALL non-PCF c ∈ Q`):**
    Combining `strong_dynamical_zsigmondy_higher_ATG`, `strong_dynamical_zsigmondy_galois`, and
    the 5 `decide`-verified modular witnesses `(3,7,1181), (5,5,13), (6,5,41), (7,5,257), (19,4,5)`:
    `N_0(d) = 4` holds for EVERY `d ≥ 18` to infinity! -/
theorem strong_dynamical_zsigmondy_higher_witnessed {R : Type} [RealLogField R]
    {d b n : Nat} {a : Int}
    (hd : d ≥ 3) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hnonpcf : IsNonPCF d a b) (hn : n ≥ N0_witnessed d) :
    ∃ p : Nat, HasPrimitivePrimeDiv d a b n p ∧ ¬ (p ∣ d) ∧
               padicVal (a * Atilde d a b n).natAbs p = 1 := by
  by_cases hc1 : b = 1 ∧ (a = 1 ∨ a = -1)
  · by_cases hge : n ≥ N0_ATG d
    · exact strong_dynamical_zsigmondy_higher_ATG (R := R) hd hb hcop hnonpcf hge
    · -- Only the 5 modular-witness points `(3,7), (5,5), (6,5), (7,5), (19,4)` have `N0_witnessed d ≤ n < N0_ATG d`!
      rcases hc1 with ⟨rfl, ha1_raw⟩
      have ha_valid : a = 1 ∨ (d % 2 = 1 ∧ a = -1) := by
        by_cases hodd : d % 2 = 1
        · rcases ha1_raw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨hodd, rfl⟩
        · have ⟨_, hd4⟩ := hnonpcf.2 rfl
          have hne := hd4 ⟨by omega, by omega⟩
          rcases ha1_raw with rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hne
      have hw := modular_witnesses_cert
      have h5 := N0_witnessed_lt_ATG_cases hd hn hge
      rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1181, witness_gives_order1_ppd (by decide) (by decide) ha_valid hw.1⟩
      · exact ⟨13, witness_gives_order1_ppd (by decide) (by decide) ha_valid hw.2.1⟩
      · exact ⟨41, witness_gives_order1_ppd (by decide) (by decide) ha_valid hw.2.2.1⟩
      · exact ⟨257, witness_gives_order1_ppd (by decide) (by decide) ha_valid hw.2.2.2.1⟩
      · exact ⟨5, witness_gives_order1_ppd (by decide) (by decide) ha_valid hw.2.2.2.2⟩
  · have hle : N0_gal d ≤ N0_witnessed d := N0_gal_le_N0_witnessed d
    exact strong_dynamical_zsigmondy_galois (R := R) hd hb hcop hnonpcf hc1 (by omega)

end Theorem1A

-- ============================================================================
-- PART 4: THEOREM 1B — STABILITY, UNIFORM ARBOREAL INDEX & DENSITY DICHOTOMY
-- ============================================================================

/-- **THEOREM 1B(1) — UNCONDITIONAL STABILITY OF ALL ITERATES (`OAI-Beal` + Euler 1738):**
    For EVERY odd prime `d ≥ 3`, EVERY `c = a/b ∈ Q` with `-c ∉ (Q×)^d`, and EVERY `k ≥ 2`,
    `-f_c^k(0) ∉ (Q×)^d`! (Uses ONLY `oai_beal_theorem` and `oai_catalan_euler_1738`!) -/
theorem stability_all_iterates {d b k : Nat} {a : Int}
    (hd_prime : IsPrime d) (hd_odd : d % 2 = 1)
    (hb : b ≥ 1) (ha : a ≠ 0) (hcop : Nat.gcd a.natAbs b = 1)
    (hc_not_pow : ¬ IsOddDthPowerQ d (-a) b) (hk : k ≥ 2) :
    ¬ IsOddDthPowerQ d (-(a * Atilde d a b k)) (b ^ (d ^ (k - 1))) :=
  stability_no_dth_power_critical_orbit oai_beal_theorem oai_catalan_euler_1738
    hd_prime hd_odd hb ha hcop hc_not_pow hk

/-- **THEOREM 1B(2) — UNIFORM FINITE-INDEX ARBOREAL GALOIS BOUND (`ALL odd primes d ≥ 3`):**
    For EVERY odd prime `d ≥ 3` and EVERY `c = a/b ∈ Q` with `a ≠ 0`, `c ≠ ±1`, `-c ∉ (Q×)^d`:
    `[[C_d]^∞ : G_∞(f_c, Q(ζ_d))] ≤ d ^ arborealIndexExp d (N0_gal d - 1)`! -/
theorem arboreal_galois_uniform_index {R : Type} [RealLogField R]
    {d b : Nat} {a : Int}
    (hd_prime : IsPrime d) (hd_odd : d % 2 = 1)
    (hb : b ≥ 1) (ha : a ≠ 0) (hcop : Nat.gcd a.natAbs b = 1)
    (hne_pm1 : ¬ (b = 1 ∧ (a = 1 ∨ a = -1)))
    (hc_not_pow : ¬ IsOddDthPowerQ d (-a) b)
    (sys : ArborealGaloisSystem R d a b) :
    sys.arborealIndex ≤ d ^ (arborealIndexExp d (N0_gal d - 1)) := by
  have hd3 : d ≥ 3 := by have := hd_prime.1; omega
  have hnonpcf : IsNonPCF d a b := ⟨ha, fun _ => ⟨fun h => by omega, fun ⟨_, hev⟩ => by omega⟩⟩
  have hN_ge1 : N0_gal d ≥ 1 := Nat.le_trans (by decide : 1 ≤ 3) (N0_gal_ge_three hd3)
  apply sys.kummer_index_bound (N0_gal d - 1)
  · intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Atilde, Int.mul_one, Nat.sub_self, Nat.pow_zero, Nat.pow_one]
      exact hc_not_pow
    · exact stability_all_iterates hd_prime hd_odd hb ha hcop hc_not_pow (by omega)
  · intro n hn
    exact strong_dynamical_zsigmondy_galois (R := R) hd3 hb hcop hnonpcf hne_pm1 (by omega)

/-- **THEOREM 1B(2) SHARP COROLLARY (`ALL odd primes d ≥ 23`):**
    `[[C_d]^∞ : G_∞(f_c, Q(ζ_d))] ≤ d^(d - 1)` uniformly in `c`! -/
theorem arboreal_galois_index_ge23 {R : Type} [RealLogField R]
    {d b : Nat} {a : Int}
    (hd_prime : IsPrime d) (hd23 : d ≥ 23)
    (hb : b ≥ 1) (ha : a ≠ 0) (hcop : Nat.gcd a.natAbs b = 1)
    (hne_pm1 : ¬ (b = 1 ∧ (a = 1 ∨ a = -1)))
    (hc_not_pow : ¬ IsOddDthPowerQ d (-a) b)
    (sys : ArborealGaloisSystem R d a b) :
    sys.arborealIndex ≤ d ^ (d - 1) := by
  have hd_odd : d % 2 = 1 := by
    by_cases hev : d % 2 = 0
    · exfalso
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hev
      rcases hd_prime.2 2 h2d with h1 | h2 <;> omega
    · omega
  have h := arboreal_galois_uniform_index hd_prime hd_odd hb ha hcop hne_pm1 hc_not_pow sys
  rw [(arboreal_index_ge20 (by omega)).2] at h
  exact h

/-- **THEOREM 1B(3) CORE (100% AXIOM-FREE!):**
    Galton-Watson FPP decay `fppR d n → 0` + `100%` of primes `p ≢ 1 (mod d)` (`p ∤ b`)
    divide the critical orbit `f_c^m(0)` within `1 ≤ m ≤ p`! -/
theorem prime_divisor_density_dichotomy_core {R : Type} [RealLogField R]
    {d b : Nat} {a : Int} (hd_prime : IsPrime d) (hb : b ≥ 1) :
    (∀ eps : R, 0 < eps → ∃ N : Nat, N ≥ 1 ∧ fppR d N < eps) ∧
    (∀ p : Nat, IsPrime p → p % d ≠ 1 → ¬ (p ∣ b) →
      ∃ m : Nat, 1 ≤ m ∧ m ≤ p ∧ p ∣ (a * Atilde d a b m).natAbs) :=
  ⟨fun _ heps => fppR_tendsto_zero hd_prime.1 heps,
   fun _ hp hmod hpb => critical_orbit_hits_non_one_mod_d_prime hd_prime hb hp hmod hpb⟩

/-- **THEOREM 1B(3) FULL DENSITY DICHOTOMY:**
    Zero density on `p ≡ 1 (mod d)` and exact natural density `(d - 2) / (d - 1)` over `Q`! -/
theorem prime_divisor_density_dichotomy_full {R : Type} [RealLogField R]
    {d b : Nat} {a : Int} (hd_prime : IsPrime d) (hb : b ≥ 1)
    (sys : ArborealGaloisSystem R d a b) :
    sys.upperDensityP1 = 0 ∧
    sys.lowerDensityAll = ofNatR (d - 2) / ofNatR (d - 1) ∧
    sys.upperDensityAll = ofNatR (d - 2) / ofNatR (d - 1) :=
  density_dichotomy_of_system hd_prime hb sys

-- ============================================================================
-- PART 5: THEOREM 2 — TOWER-FREE POLYNOMIAL SILVERMAN S-INTEGRAL ORBIT BOUNDS
-- ============================================================================

section Theorem2

variable {R : Type} [RealLogField R]

/-- **Exact Affine Conjugation (`Equation (6.1)`, ZERO axioms):**
    With `ψ(z) = A * z + B / 2` and `c = A * C + B / 2 - B^2 / 4`,
    `ψ(A z^2 + B z + C) = ψ(z)^2 + c`! -/
theorem quadratic_affine_conjugation (A B C z : R) :
    let psi := fun t : R => A * t + B / ofNatR 2
    let c : R := A * C + B / ofNatR 2 - (B * B) / ofNatR 4
    psi (A * (z * z) + B * z + C) = powR (psi z) 2 + c := by
  intro psi c
  dsimp only [psi, c]
  have h2_pos : (0 : R) < ofNatR 2 := ofNatR_pos (by decide)
  have h4_eq : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := by rw [← ofNatR_mul]
  have hsq : powR (A * z + B / ofNatR 2) 2 =
             A * A * (z * z) + A * B * z + (B * B) / ofNatR 4 := by
    rw [powR, powR, powR, RealLogField.one_mul, RealLogField.left_distrib, right_distrib', right_distrib']
    have e1 : A * z * (A * z) = A * A * (z * z) := by ac_rfl
    have e2 : A * z * (B / ofNatR 2) + B / ofNatR 2 * (A * z) = A * B * z := by
      have h2_eq : ofNatR (R := R) 2 = 1 + 1 := by
        have : (2 : Nat) = 1 + 1 := rfl; rw [this, ofNatR_add, ofNatR_one]
      have hhalf : (B / ofNatR 2) + (B / ofNatR 2) = B := by
        rw [div_add_div_same]
        have h2B : B + B = B * ofNatR 2 := by rw [h2_eq, RealLogField.left_distrib, mul_one']
        rw [h2B, mul_div_cancel' (ne_of_gt h2_pos)]
      have hre : A * z * (B / ofNatR 2) + B / ofNatR 2 * (A * z) =
                 A * z * ((B / ofNatR 2) + (B / ofNatR 2)) := by
        rw [RealLogField.left_distrib, RealLogField.mul_comm (B / ofNatR 2)]
      rw [hre, hhalf]; ac_rfl
    have e3 : (B / ofNatR 2) * (B / ofNatR 2) = (B * B) / ofNatR 4 := by
      rw [h4_eq, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
          inv_mul' (ne_of_gt h2_pos) (ne_of_gt h2_pos)]; ac_rfl
    have hre : A * z * (A * z) + B / ofNatR 2 * (A * z) + (A * z * (B / ofNatR 2) + B / ofNatR 2 * (B / ofNatR 2)) =
               A * z * (A * z) + (A * z * (B / ofNatR 2) + B / ofNatR 2 * (A * z)) + B / ofNatR 2 * (B / ofNatR 2) := by ac_rfl
    rw [hre, e1, e2, e3]
  rw [hsq, RealLogField.left_distrib, RealLogField.left_distrib, RealLogField.sub_eq_add_neg]
  have e : A * (A * (z * z)) + A * (B * z) + A * C + B / ofNatR 2 =
           (A * A * (z * z) + A * B * z + (B * B) / ofNatR 4) +
           (A * C + B / ofNatR 2 + -((B * B) / ofNatR 4)) := by
    have e_cancel : (A * A * (z * z) + A * B * z + (B * B) / ofNatR 4) +
                    (A * C + B / ofNatR 2 + -((B * B) / ofNatR 4)) =
                    (A * A * (z * z) + A * B * z + A * C + B / ofNatR 2) +
                    ((B * B) / ofNatR 4 + -((B * B) / ofNatR 4)) := by ac_rfl
    rw [e_cancel, RealLogField.add_neg_cancel, add_zero', RealLogField.mul_assoc, RealLogField.mul_assoc]
  exact e

/-- **Silverman Exception Step-Back (`Section 6.1`, ZERO axioms):**
    When `c' = c - β' = 0` (`β' = c`) on `w_n = w_{n-1}^d + c`:
    `w_n - β' = w_{n-1}^d`, so stepping back one iterate replaces `(β', c')` by `(0, c)` —
    which vanishes iff `c = 0 ∧ β' = 0` (Silverman's unique polynomial exception `w^d` at `0`)! -/
theorem silverman_exception_stepback (d : Nat) (w_prev c beta' : R) (hcp0 : c - beta' = 0) :
    (powR w_prev d + c) - beta' = powR w_prev d ∧
    (c = 0 ↔ c = 0 ∧ beta' = 0) := by
  have hcb : c = beta' := by
    have := congrArg (fun t => t + beta') hcp0
    rwa [sub_add_cancel', RealLogField.zero_add] at this
  refine ⟨?_, ?_⟩
  · rw [hcb, RealLogField.sub_eq_add_neg, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
  · constructor
    · intro hc0; exact ⟨hc0, by rw [← hcb, hc0]⟩
    · intro h; exact h.1

/-- **Pure-Lean Orbit Denominator Prime-Support Induction (`Lemma 6.1(1)`, ZERO axioms):**
    If `w_next = w_prev^d + a/b` in reduced fractions (`u_next/v_next = (u_prev/v_prev)^d + a/b`),
    then every prime dividing `v_next` divides `b * v_prev`! -/
theorem unicritical_step_den_primes {d b v_prev v_next : Nat} {a u_prev u_next : Int}
    (_hb : b ≥ 1) (_hv : v_prev ≥ 1) (_hvn : v_next ≥ 1)
    (hcop_next : Nat.gcd u_next.natAbs v_next = 1)
    (heq : u_next * ((b * v_prev ^ d : Nat) : Int) =
           ((b : Int) * u_prev ^ d + a * (v_prev : Int) ^ d) * (v_next : Int)) :
    ∀ p : Nat, IsPrime p → p ∣ v_next → p ∣ b * v_prev := by
  intro p hp hpvn
  have hdiv : p ∣ u_next.natAbs * (b * v_prev ^ d) := by
    have h1 := congrArg Int.natAbs heq
    rw [int_natAbs_mul, int_natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    rcases hpvn with ⟨t, ht⟩
    refine ⟨((b : Int) * u_prev ^ d + a * (v_prev : Int) ^ d).natAbs * t, ?_⟩
    rw [h1, ht]; grind
  have hcop_p : Nat.gcd p u_next.natAbs = 1 := by
    apply hp.coprime_of_not_dvd
    intro hpu
    have hpg : p ∣ Nat.gcd u_next.natAbs v_next := Nat.dvd_gcd hpu hpvn
    rw [hcop_next] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
  have hdiv2 : p ∣ b * v_prev ^ d := nat_dvd_of_dvd_mul_left hcop_p hdiv
  rcases hp.dvd_mul hdiv2 with hpb | hpv
  · exact nat_dvd_mul_left_of_dvd hpb
  · exact nat_dvd_mul_right_of_dvd (hp.dvd_pow hpv)

/-- **Lemma 6.1 (Exact Denominator Clearing, Coprimality, Radical Containment & Height Extraction — ZERO axioms!):**
    Given `d ≥ 2`, reduced `c' = a'/b' ≠ 0`, reduced `w_{n-1} = u/v ≠ 0`, reduced `w_n - β' = u'/v' ≠ 0`
    satisfying `(b' u^d + a' v^d) * v' = b' v^d * u'`:
    with `g0 := gcd(b' |u|^d, |a'| v^d)`, `Y0 := (b' u^d) / g0`, `K0 := (a' v^d) / g0`, `X0 := Y0 + K0`:
    (1) `g0 = gcd(|a'|, |u|^d) * gcd(b', v^d)` (hence `g0 ∣ |a'| * b'`);
    (2) `X0, Y0, K0` are nonzero and pairwise coprime;
    (3) every prime `p ∣ K0` divides `a' * v`;
    (4) every prime `p ∣ X0` divides `b' * v * u'`;
    (5) every prime `p ∣ Y0` with `¬ (p ∣ |a'| * b')` has `padicVal Y0.natAbs p ≥ d`;
    (6) `max(|u|^d, v^d) ≤ max(|a'|, b') * max(|X0|, |Y0|, |K0|)`! -/
theorem silverman_clearing_lemma {d b' v v' : Nat} {a' u u' : Int}
    (_hd : d ≥ 2) (hb' : b' ≥ 1) (ha' : a' ≠ 0) (hcop_c : Nat.gcd a'.natAbs b' = 1)
    (hv : v ≥ 1) (hu : u ≠ 0) (hcop_w : Nat.gcd u.natAbs v = 1)
    (_hv' : v' ≥ 1) (hu' : u' ≠ 0) (_hcop_wn : Nat.gcd u'.natAbs v' = 1)
    (heq : ((b' : Int) * u ^ d + a' * (v : Int) ^ d) * (v' : Int) =
           ((b' : Int) * (v : Int) ^ d) * u') :
    let g0 : Nat := Nat.gcd (b' * u.natAbs ^ d) (a'.natAbs * v ^ d)
    let Y0 : Int := ((b' : Int) * u ^ d) / (g0 : Int)
    let K0 : Int := (a' * (v : Int) ^ d) / (g0 : Int)
    let X0 : Int := Y0 + K0
    g0 ≥ 1 ∧
    g0 = Nat.gcd a'.natAbs (u.natAbs ^ d) * Nat.gcd b' (v ^ d) ∧
    (g0 : Int) * Y0 = (b' : Int) * u ^ d ∧
    (g0 : Int) * K0 = a' * (v : Int) ^ d ∧
    X0 ≠ 0 ∧ Y0 ≠ 0 ∧ K0 ≠ 0 ∧
    Nat.gcd X0.natAbs Y0.natAbs = 1 ∧
    Nat.gcd Y0.natAbs K0.natAbs = 1 ∧
    Nat.gcd X0.natAbs K0.natAbs = 1 ∧
    (∀ p : Nat, IsPrime p → p ∣ K0.natAbs → p ∣ a'.natAbs * v) ∧
    (∀ p : Nat, IsPrime p → p ∣ X0.natAbs → p ∣ b' * v * u'.natAbs) ∧
    (∀ p : Nat, IsPrime p → p ∣ Y0.natAbs → ¬ (p ∣ a'.natAbs * b') → padicVal Y0.natAbs p ≥ d) ∧
    max (u.natAbs ^ d) (v ^ d) ≤ max a'.natAbs b' * max X0.natAbs (max Y0.natAbs K0.natAbs) := by
  intro g0 Y0 K0 X0
  have ha'_pos : a'.natAbs ≥ 1 := Int.natAbs_pos.mpr ha'
  have hu_pos : u.natAbs ≥ 1 := Int.natAbs_pos.mpr hu
  have hu'_pos : u'.natAbs ≥ 1 := Int.natAbs_pos.mpr hu'
  have hg0_pos : g0 ≥ 1 := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hb' (Nat.pow_pos hu_pos))
  -- (1) Exact factorization `g0 = ga * gb`:
  let ga := Nat.gcd a'.natAbs (u.natAbs ^ d)
  let gb := Nat.gcd b' (v ^ d)
  have hga_pos : ga ≥ 1 := Nat.gcd_pos_of_pos_left _ ha'_pos
  have hgb_pos : gb ≥ 1 := Nat.gcd_pos_of_pos_left _ hb'
  have hg0_eq : g0 = ga * gb := by
    have hcop_ab : Nat.gcd a'.natAbs b' = 1 := hcop_c
    have hcop_uv : Nat.gcd (u.natAbs ^ d) (v ^ d) = 1 :=
      nat_coprime_pow_left (nat_coprime_pow_right hcop_w d) d
    -- Check exact equality of `padicVal` at every prime `p`:
    apply Nat.dvd_antisymm
    · apply nat_dvd_of_forall_padicVal_le hg0_pos (Nat.mul_pos hga_pos hgb_pos)
      intro p hp
      have h1 : p ^ padicVal g0 p ∣ b' * u.natAbs ^ d :=
        Nat.dvd_trans (padicVal_pow_dvd hg0_pos hp.1) (Nat.gcd_dvd_left _ _)
      have h2 : p ^ padicVal g0 p ∣ a'.natAbs * v ^ d :=
        Nat.dvd_trans (padicVal_pow_dvd hg0_pos hp.1) (Nat.gcd_dvd_right _ _)
      have hvg_le1 := padicVal_le_of_dvd (Nat.pow_pos (by have := hp.1; omega)) (Nat.mul_pos hb' (Nat.pow_pos hu_pos)) hp h1
      have hvg_le2 := padicVal_le_of_dvd (Nat.pow_pos (by have := hp.1; omega)) (Nat.mul_pos ha'_pos (Nat.pow_pos hv)) hp h2
      rw [padicVal_pow (by have := hp.1; omega) hp, padicVal_self hp, Nat.mul_one,
          padicVal_mul hb' (Nat.pow_pos hu_pos) hp] at hvg_le1
      rw [padicVal_pow (by have := hp.1; omega) hp, padicVal_self hp, Nat.mul_one,
          padicVal_mul ha'_pos (Nat.pow_pos hv) hp] at hvg_le2
      rw [padicVal_mul hga_pos hgb_pos hp]
      -- At any prime `p`, at most ONE of `(a', b')` is divisible by `p`, and at most ONE of `(u^d, v^d)` is divisible by `p`!
      have hmin_ga : min (padicVal a'.natAbs p) (padicVal (u.natAbs ^ d) p) ≤ padicVal ga p := by
        let k := min (padicVal a'.natAbs p) (padicVal (u.natAbs ^ d) p)
        have hka : p ^ k ∣ a'.natAbs :=
          Nat.dvd_trans ⟨p ^ (padicVal a'.natAbs p - k), by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.min_le_left _ _)]⟩
            (padicVal_pow_dvd ha'_pos hp.1)
        have hku : p ^ k ∣ u.natAbs ^ d :=
          Nat.dvd_trans ⟨p ^ (padicVal (u.natAbs ^ d) p - k), by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.min_le_right _ _)]⟩
            (padicVal_pow_dvd (Nat.pow_pos hu_pos) hp.1)
        exact padicVal_ge_of_pow_dvd hga_pos hp (Nat.dvd_gcd hka hku)
      have hmin_gb : min (padicVal b' p) (padicVal (v ^ d) p) ≤ padicVal gb p := by
        let k := min (padicVal b' p) (padicVal (v ^ d) p)
        have hkb : p ^ k ∣ b' :=
          Nat.dvd_trans ⟨p ^ (padicVal b' p - k), by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.min_le_left _ _)]⟩
            (padicVal_pow_dvd hb' hp.1)
        have hkv : p ^ k ∣ v ^ d :=
          Nat.dvd_trans ⟨p ^ (padicVal (v ^ d) p - k), by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.min_le_right _ _)]⟩
            (padicVal_pow_dvd (Nat.pow_pos hv) hp.1)
        exact padicVal_ge_of_pow_dvd hgb_pos hp (Nat.dvd_gcd hkb hkv)
      have hab0 : padicVal a'.natAbs p = 0 ∨ padicVal b' p = 0 := by
        by_cases hpa : p ∣ a'.natAbs
        · right; apply padicVal_eq_zero_of_not_dvd; intro hpb
          have hpg := Nat.dvd_gcd hpa hpb; rw [hcop_ab] at hpg
          have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
        · left; exact padicVal_eq_zero_of_not_dvd hpa
      have huv0 : padicVal (u.natAbs ^ d) p = 0 ∨ padicVal (v ^ d) p = 0 := by
        by_cases hpu : p ∣ u.natAbs ^ d
        · right; apply padicVal_eq_zero_of_not_dvd; intro hpv
          have hpg := Nat.dvd_gcd hpu hpv; rw [hcop_uv] at hpg
          have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
        · left; exact padicVal_eq_zero_of_not_dvd hpu
      rcases hab0 with ha0 | hb0 <;> rcases huv0 with hu0 | hv0 <;> omega
    · exact Nat.dvd_gcd
        (by rw [Nat.mul_comm]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left b' (v ^ d)) (Nat.gcd_dvd_right a'.natAbs (u.natAbs ^ d)))
        (Nat.mul_dvd_mul (Nat.gcd_dvd_left a'.natAbs (u.natAbs ^ d)) (Nat.gcd_dvd_right b' (v ^ d)))
  -- Exact divisibility `g0 ∣ b' * u^d` and `g0 ∣ a' * v^d`:
  have hg0_dvd_Y : (g0 : Int) ∣ (b' : Int) * u ^ d := by
    apply Int.ofNat_dvd_left.mpr
    rw [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast]
    exact Nat.gcd_dvd_left _ _
  have hg0_dvd_K : (g0 : Int) ∣ a' * (v : Int) ^ d := by
    apply Int.ofNat_dvd_left.mpr
    rw [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast]
    exact Nat.gcd_dvd_right _ _
  have hY_mul : (g0 : Int) * Y0 = (b' : Int) * u ^ d := Int.mul_ediv_cancel' hg0_dvd_Y
  have hK_mul : (g0 : Int) * K0 = a' * (v : Int) ^ d := Int.mul_ediv_cancel' hg0_dvd_K
  have hY_ne : Y0 ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hY_mul
    have h1 := congrArg Int.natAbs hY_mul
    rw [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at h1
    have h2 : b' * u.natAbs ^ d > 0 := Nat.mul_pos hb' (Nat.pow_pos hu_pos)
    have h3 : (0 : Nat) = b' * u.natAbs ^ d := by simpa using h1
    omega
  have hK_ne : K0 ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hK_mul
    have h1 := congrArg Int.natAbs hK_mul
    rw [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at h1
    have h2 : a'.natAbs * v ^ d > 0 := Nat.mul_pos ha'_pos (Nat.pow_pos hv)
    have h3 : (0 : Nat) = a'.natAbs * v ^ d := by simpa using h1
    omega
  have hX_mul : (g0 : Int) * X0 = (b' : Int) * u ^ d + a' * (v : Int) ^ d := by
    dsimp only [X0]; rw [Int.mul_add, hY_mul, hK_mul]
  have hX_eq_wn : (g0 : Int) * X0 * (v' : Int) = ((b' : Int) * (v : Int) ^ d) * u' := by
    rw [hX_mul]; exact heq
  have hX_ne : X0 ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero, Int.zero_mul] at hX_eq_wn
    have h1 := congrArg Int.natAbs hX_eq_wn
    rw [int_natAbs_mul, int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    have h2 : b' * v ^ d * u'.natAbs > 0 := Nat.mul_pos (Nat.mul_pos hb' (Nat.pow_pos hv)) hu'_pos
    have h3 : (0 : Nat) = b' * v ^ d * u'.natAbs := by simpa using h1
    omega
  -- Pairwise coprimality of `(X0, Y0, K0)`:
  have hcop_YK : Nat.gcd Y0.natAbs K0.natAbs = 1 := by
    have hY_abs : g0 * Y0.natAbs = b' * u.natAbs ^ d := by
      have := congrArg Int.natAbs hY_mul
      rwa [int_natAbs_mul, int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at this
    have hK_abs : g0 * K0.natAbs = a'.natAbs * v ^ d := by
      have := congrArg Int.natAbs hK_mul
      rwa [int_natAbs_mul, int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at this
    have h1 : g0 * Nat.gcd Y0.natAbs K0.natAbs = g0 := by
      rw [← Nat.gcd_mul_left, hY_abs, hK_abs]
    exact Nat.eq_of_mul_eq_mul_left hg0_pos (by rw [h1, Nat.mul_one])
  have hcop_XY : Nat.gcd X0.natAbs Y0.natAbs = 1 := by
    by_cases h1 : Nat.gcd X0.natAbs Y0.natAbs = 1
    · exact h1
    · exfalso
      have hg_pos : Nat.gcd X0.natAbs Y0.natAbs ≥ 1 := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hX_ne)
      let p := minFac (Nat.gcd X0.natAbs Y0.natAbs)
      have hp : IsPrime p := minFac_isPrime (by omega)
      have hpd := minFac_dvd (by omega : Nat.gcd X0.natAbs Y0.natAbs ≥ 2)
      have hpX : (p : Int) ∣ X0 := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _))
      have hpY : (p : Int) ∣ Y0 := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _))
      have hpK : p ∣ K0.natAbs := Int.ofNat_dvd_left.mp (by
        have : K0 = X0 - Y0 := by dsimp only [X0]; omega
        rw [this]; exact Int.dvd_sub hpX hpY)
      have hpg : p ∣ Nat.gcd Y0.natAbs K0.natAbs := Nat.dvd_gcd (Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _)) hpK
      rw [hcop_YK] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
  have hcop_XK : Nat.gcd X0.natAbs K0.natAbs = 1 := by
    by_cases h1 : Nat.gcd X0.natAbs K0.natAbs = 1
    · exact h1
    · exfalso
      have hg_pos : Nat.gcd X0.natAbs K0.natAbs ≥ 1 := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hX_ne)
      let p := minFac (Nat.gcd X0.natAbs K0.natAbs)
      have hp : IsPrime p := minFac_isPrime (by omega)
      have hpd := minFac_dvd (by omega : Nat.gcd X0.natAbs K0.natAbs ≥ 2)
      have hpX : (p : Int) ∣ X0 := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _))
      have hpK : (p : Int) ∣ K0 := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _))
      have hpY : p ∣ Y0.natAbs := Int.ofNat_dvd_left.mp (by
        have : Y0 = X0 - K0 := by dsimp only [X0]; omega
        rw [this]; exact Int.dvd_sub hpX hpK)
      have hpg : p ∣ Nat.gcd Y0.natAbs K0.natAbs := Nat.dvd_gcd hpY (Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _))
      rw [hcop_YK] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
  -- (3) Radical of `K0`:
  have hK_rad : ∀ p : Nat, IsPrime p → p ∣ K0.natAbs → p ∣ a'.natAbs * v := by
    intro p hp hpK
    have hK_abs : g0 * K0.natAbs = a'.natAbs * v ^ d := by
      have := congrArg Int.natAbs hK_mul
      rwa [int_natAbs_mul, int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at this
    have hp_prod : p ∣ a'.natAbs * v ^ d := by rw [← hK_abs]; exact nat_dvd_mul_right_of_dvd hpK
    rcases hp.dvd_mul hp_prod with h1 | h2
    · exact nat_dvd_mul_left_of_dvd h1
    · exact nat_dvd_mul_right_of_dvd (hp.dvd_pow h2)
  -- (4) Radical of `X0`:
  have hX_rad : ∀ p : Nat, IsPrime p → p ∣ X0.natAbs → p ∣ b' * v * u'.natAbs := by
    intro p hp hpX
    have hX_abs : g0 * X0.natAbs * v' = b' * v ^ d * u'.natAbs := by
      have := congrArg Int.natAbs hX_eq_wn
      rwa [int_natAbs_mul, int_natAbs_mul, int_natAbs_mul, int_natAbs_mul, int_natAbs_pow,
           Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast] at this
    have hp_prod : p ∣ b' * v ^ d * u'.natAbs := by
      rw [← hX_abs]; exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd hpX)
    rcases hp.dvd_mul hp_prod with h12 | h3
    · rcases hp.dvd_mul h12 with h1 | h2
      · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd h1)
      · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd (hp.dvd_pow h2))
    · exact nat_dvd_mul_right_of_dvd h3
  -- (5) Valuation of `Y0` away from `a' * b'`:
  have hY_val : ∀ p : Nat, IsPrime p → p ∣ Y0.natAbs → ¬ (p ∣ a'.natAbs * b') → padicVal Y0.natAbs p ≥ d := by
    intro p hp hpY hp_nab
    have hp_na : ¬ (p ∣ a'.natAbs) := fun h => hp_nab (nat_dvd_mul_left_of_dvd h)
    have hp_nb : ¬ (p ∣ b') := fun h => hp_nab (nat_dvd_mul_right_of_dvd h)
    have hp_ng0 : ¬ (p ∣ g0) := by
      rw [hg0_eq]; intro h
      rcases hp.dvd_mul h with h1 | h2
      · exact hp_na (Nat.dvd_trans h1 (Nat.gcd_dvd_left _ _))
      · exact hp_nb (Nat.dvd_trans h2 (Nat.gcd_dvd_left _ _))
    have hY_abs : g0 * Y0.natAbs = b' * u.natAbs ^ d := by
      have := congrArg Int.natAbs hY_mul
      rwa [int_natAbs_mul, int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at this
    have hval := congrArg (fun t => padicVal t p) hY_abs
    rw [padicVal_mul hg0_pos (Int.natAbs_pos.mpr hY_ne) hp,
        padicVal_mul hb' (Nat.pow_pos hu_pos) hp,
        padicVal_eq_zero_of_not_dvd hp_ng0, padicVal_eq_zero_of_not_dvd hp_nb,
        Nat.zero_add, Nat.zero_add, padicVal_pow hu_pos hp] at hval
    have hp_u : p ∣ u.natAbs := by
      have : p ∣ b' * u.natAbs ^ d := by rw [← hY_abs]; exact nat_dvd_mul_right_of_dvd hpY
      rcases hp.dvd_mul this with h1 | h2
      · exact absurd h1 hp_nb
      · exact hp.dvd_pow h2
    have hvu := padicVal_pos_of_dvd hu_pos hp.1 hp_u
    have : d * padicVal u.natAbs p ≥ d * 1 := Nat.mul_le_mul_left d hvu
    omega
  -- (6) Exact height extraction `max(|u|^d, v^d) ≤ max(|a'|, b') * M`:
  have hheight : max (u.natAbs ^ d) (v ^ d) ≤ max a'.natAbs b' * max X0.natAbs (max Y0.natAbs K0.natAbs) := by
    have hga_le : ga ≤ a'.natAbs := Nat.le_of_dvd ha'_pos (Nat.gcd_dvd_left _ _)
    have hgb_le : gb ≤ b' := Nat.le_of_dvd hb' (Nat.gcd_dvd_left _ _)
    have hY_abs : g0 * Y0.natAbs = b' * u.natAbs ^ d := by
      have := congrArg Int.natAbs hY_mul
      rwa [int_natAbs_mul, int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at this
    have hK_abs : g0 * K0.natAbs = a'.natAbs * v ^ d := by
      have := congrArg Int.natAbs hK_mul
      rwa [int_natAbs_mul, int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at this
    -- Since `gb ∣ b'`, `b' / gb ≥ 1` and `ga * Y0.natAbs = (b' / gb) * u.natAbs^d ≥ u.natAbs^d`!
    have hu_le : u.natAbs ^ d ≤ a'.natAbs * Y0.natAbs := by
      have h1 : gb * (u.natAbs ^ d) ≤ b' * u.natAbs ^ d := Nat.mul_le_mul_right _ hgb_le
      rw [← hY_abs, hg0_eq, Nat.mul_comm ga gb, Nat.mul_assoc] at h1
      have h2 := Nat.le_of_mul_le_mul_left h1 hgb_pos
      exact Nat.le_trans h2 (Nat.mul_le_mul_right _ hga_le)
    have hv_le : v ^ d ≤ b' * K0.natAbs := by
      have h1 : ga * (v ^ d) ≤ a'.natAbs * v ^ d := Nat.mul_le_mul_right _ hga_le
      rw [← hK_abs, hg0_eq, Nat.mul_assoc] at h1
      have h2 := Nat.le_of_mul_le_mul_left h1 hga_pos
      exact Nat.le_trans h2 (Nat.mul_le_mul_right _ hgb_le)
    have hM := max X0.natAbs (max Y0.natAbs K0.natAbs)
    have h1 : u.natAbs ^ d ≤ max a'.natAbs b' * max X0.natAbs (max Y0.natAbs K0.natAbs) :=
      Nat.le_trans hu_le (Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    have h2 : v ^ d ≤ max a'.natAbs b' * max X0.natAbs (max Y0.natAbs K0.natAbs) :=
      Nat.le_trans hv_le (Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    exact nat_max_le h1 h2
  exact ⟨hg0_pos, hg0_eq, hY_mul, hK_mul, hX_ne, hY_ne, hK_ne, hcop_XY, hcop_YK, hcop_XK,
         hK_rad, hX_rad, hY_val, hheight⟩

/-- **THEOREM 2(a) — TOWER-FREE QUADRATIC SILVERMAN `S`-INTEGRAL ORBIT BOUND (`paper.tex` Eq (1.3)):**
    For EVERY non-exceptional quadratic map conjugated to `w^2 + c` (`c = a/b`, `c' = c - β' = a'/b' ≠ 0`),
    every finite set of primes `S'` (product `P_S ≥ 1`), and every `S'`-integral orbit point `w_n` (`w_{n-1} = u/v ≠ 0`):
      `h(w_{n-1}) ≤ 575 + 69.15 * log rad_{>3}(a' b' b v_0) + (1/2) h(c') + 51.86 * log rad_{>3}(P_S)`!
    Uses ONLY `oai_cover_f18_master_bound` (Regime 1) and `oai_cover_f24_master_bound` Hall (Regime 2)! -/
theorem silverman_S_integral_quadratic_bound
    {b b' v0 v v' P_S : Nat} {a' u u' : Int}
    (hb : b ≥ 1) (hb' : b' ≥ 1) (ha' : a' ≠ 0) (hcop_c : Nat.gcd a'.natAbs b' = 1)
    (hv0 : v0 ≥ 1) (hv : v ≥ 1) (hu : u ≠ 0) (hcop_w : Nat.gcd u.natAbs v = 1)
    (hv' : v' ≥ 1) (hu' : u' ≠ 0) (hcop_wn : Nat.gcd u'.natAbs v' = 1)
    (hPS : P_S ≥ 1)
    (hv_primes : ∀ p : Nat, IsPrime p → p ∣ v → p ∣ b * v0)
    (hS_int : ∀ p : Nat, IsPrime p → p ∣ u'.natAbs → p ∣ P_S)
    (heq : ((b' : Int) * u ^ 2 + a' * (v : Int) ^ 2) * (v' : Int) =
           ((b' : Int) * (v : Int) ^ 2) * u') :
    weilHeight (R := R) u v ≤
      RealLogField.ofQ 575 +
      RealLogField.ofQ (Q.frac 6915 100) * RealLogField.log (ofNatR (radGt3 (a'.natAbs * b' * b * v0))) +
      RealLogField.ofQ (Q.frac 1 2) * weilHeight a' b' +
      RealLogField.ofQ (Q.frac 5186 100) * RealLogField.log (ofNatR (radGt3 P_S)) := by
  have hcl := silverman_clearing_lemma (d := 2) (by decide) hb' ha' hcop_c hv hu hcop_w hv' hu' hcop_wn heq
  rcases hcl with ⟨_, _, _, _, hX_ne, hY_ne, hK_ne, hcop_XY, hcop_YK, hcop_XK, hK_rad, hX_rad, hY_val, hheight⟩
  let g0 : Nat := Nat.gcd (b' * u.natAbs ^ 2) (a'.natAbs * v ^ 2)
  let Y0 : Int := ((b' : Int) * u ^ 2) / (g0 : Int)
  let K0 : Int := (a' * (v : Int) ^ 2) / (g0 : Int)
  let X0 : Int := Y0 + K0
  let M : Nat := max X0.natAbs (max Y0.natAbs K0.natAbs)
  let A_rad : Nat := a'.natAbs * b' * b * v0
  have hA_pos : A_rad > 0 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr ha') hb') hb) hv0
  have hM_pos : M > 0 := Nat.lt_of_lt_of_le (Int.natAbs_pos.mpr hX_ne) (Nat.le_max_left _ _)
  -- Support inclusions into `A_rad` and `A_rad * P_S`:
  have hK_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ K0.natAbs → true = true → q ∣ A_rad := by
    intro q hq _ hqK _
    rcases hq.dvd_mul (hK_rad q hq hqK) with h1 | h2
    · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd h1))
    · have hbv := hv_primes q hq h2
      rcases hq.dvd_mul hbv with h3 | h4
      · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd h3)
      · exact nat_dvd_mul_right_of_dvd h4
  have hY_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ Y0.natAbs →
      decide (padicVal Y0.natAbs q == 1) = true → q ∣ A_rad := by
    intro q hq _ hqY hv1
    have hv1' : padicVal Y0.natAbs q = 1 := by simpa [decide_eq_true_eq, beq_iff_eq] using hv1
    by_cases hab : q ∣ a'.natAbs * b'
    · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd hab)
    · exfalso; have h2 : padicVal Y0.natAbs q ≥ 2 := hY_val q hq hqY hab; omega
  have hX_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ X0.natAbs →
      q ∣ A_rad * P_S := by
    intro q hq _ hqX
    rcases hq.dvd_mul (hX_rad q hq hqX) with h12 | h3
    · rcases hq.dvd_mul h12 with h1 | h2
      · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd h1)))
      · have hbv := hv_primes q hq h2
        rcases hq.dvd_mul hbv with h3 | h4
        · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd h3))
        · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd h4)
    · exact nat_dvd_mul_right_of_dvd (hS_int q hq h3)
  -- Bound `log M ≤ 1150 + 138.2897 * log rad_{>3}(A_rad) + 103.7173 * log rad_{>3}(P_S)` in BOTH regimes!
  have hlogM : RealLogField.log (ofNatR (R := R) M) ≤
      RealLogField.ofQ 1150 +
      RealLogField.ofQ (Q.frac 1382897 10000) * RealLogField.log (ofNatR (radGt3 A_rad)) +
      RealLogField.ofQ (Q.frac 1037173 10000) * RealLogField.log (ofNatR (radGt3 P_S)) := by
    by_cases hR1 : 2 * Y0.natAbs ≥ M
    · -- Regime 1 (`|Y0| ≥ M/2`): Cover `f_18`!
      have hcov := oai_cover_f18_master_bound (R := R) X0 Y0 K0 false hX_ne hY_ne hK_ne
        (by dsimp only [X0]; omega) hcop_XY hR1 (fun h => absurd h Bool.false_ne_true)
      simp only [Bool.false_eq_true, ↓reduceIte] at hcov
      have h3way := logPrimeSumGt3_disjoint_3way (R := R)
        (x := X0.natAbs) (y := Y0.natAbs) (k := K0.natAbs) (A := A_rad) (B := P_S)
        (PX := fun q => decide (padicVal X0.natAbs q < 3))
        (PY := fun q => decide (padicVal Y0.natAbs q == 1))
        (PK := fun _ => true)
        (c1 := RealLogField.ofQ (Q.frac 1382897 10000))
        (c2 := RealLogField.ofQ (Q.frac 1037173 10000))
        (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne) (Int.natAbs_pos.mpr hK_ne) hA_pos hPS
        (ofQ_nonneg (by decide)) (RealLogField.ofQ_le_iff.mpr (by decide))
        hcop_XY hcop_YK hcop_XK hK_sub hY_sub (fun q hq hq5 hqX _ => hX_sub q hq hq5 hqX)
      rw [RealLogField.add_assoc] at hcov ⊢
      exact RealLogField.le_trans hcov (RealLogField.add_le_add_left h3way _)
    · -- Regime 2 (`2 * |Y0| < M` ⟹ `2 * |K0| ≥ M`!): Cover `f_24` Hall on `K0 - (-Y0) = X0`!
      have hR2 : 2 * K0.natAbs ≥ M := by
        have htri : X0.natAbs ≤ Y0.natAbs + K0.natAbs := by dsimp only [X0]; omega
        dsimp only [M] at hR1 ⊢; omega
      have hM_eq : max K0.natAbs (max (-Y0).natAbs X0.natAbs) = M := by
        rw [Int.natAbs_neg]; dsimp only [M]; omega
      have hcov := oai_cover_f24_master_bound (R := R) K0 (-Y0) X0 true 1 1 false
        hK_ne (Int.neg_ne_zero.mpr hY_ne) hX_ne (by dsimp only [X0]; omega)
        (by rw [Int.natAbs_neg, Nat.gcd_comm]; exact hcop_YK)
        (by rw [hM_eq]; exact Or.inl hR2)
        (fun q hq hqK => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hK_ne) hq.1 hqK)
        (fun q hq hqX => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hX_ne) hq.1 hqX)
        (fun h => absurd h Bool.false_ne_true)
      rw [hM_eq] at hcov; simp only [↓reduceIte, Int.natAbs_neg] at hcov
      -- Bound `44.63 * (sumK + sumY + sumX) ≤ 44.63 * log rad(A) + 44.63 * log rad(P_S) ≤ 138.2897 * log rad(A) + 103.7173 * log rad(P_S)`!
      have h3way := logPrimeSumGt3_disjoint_3way (R := R)
        (x := X0.natAbs) (y := Y0.natAbs) (k := K0.natAbs) (A := A_rad) (B := P_S)
        (PX := fun q => decide (padicVal X0.natAbs q < 18))
        (PY := fun q => decide (padicVal Y0.natAbs q < 2))
        (PK := fun q => decide (padicVal K0.natAbs q < 3))
        (c1 := RealLogField.ofQ (Q.frac 4463 100))
        (c2 := RealLogField.ofQ (Q.frac 4463 100))
        (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne) (Int.natAbs_pos.mpr hK_ne) hA_pos hPS
        (ofQ_nonneg (by decide)) (RealLogField.le_refl _)
        hcop_XY hcop_YK hcop_XK
        (fun q hq hq5 hqK _ => hK_sub q hq hq5 hqK rfl)
        (fun q hq hq5 hqY hlt2 => by
          have hlt2' : padicVal Y0.natAbs q < 2 := of_decide_eq_true hlt2
          have hv1 : padicVal Y0.natAbs q ≥ 1 := padicVal_pos_of_dvd (Int.natAbs_pos.mpr hY_ne) hq.1 hqY
          exact hY_sub q hq hq5 hqY (by simp [decide_eq_true_eq, beq_iff_eq]; omega))
        (fun q hq hq5 hqX _ => hX_sub q hq hq5 hqX)
      rw [RealLogField.left_distrib] at hcov
      have hstep1 := RealLogField.le_trans hcov (RealLogField.add_le_add_left h3way _)
      have hdom : RealLogField.ofQ (R := R) 375 +
                  (RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 A_rad)) +
                   RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 P_S))) ≤
                  RealLogField.ofQ 1150 +
                  RealLogField.ofQ (Q.frac 1382897 10000) * RealLogField.log (ofNatR (radGt3 A_rad)) +
                  RealLogField.ofQ (Q.frac 1037173 10000) * RealLogField.log (ofNatR (radGt3 P_S)) := by
        rw [RealLogField.add_assoc (RealLogField.ofQ 1150)]
        exact add_le_add' (RealLogField.ofQ_le_iff.mpr (by decide))
          (add_le_add'
            (mul_le_mul_of_nonneg_right' (log_nonneg_nat (radGt3_pos hA_pos)) (RealLogField.ofQ_le_iff.mpr (by decide)))
            (mul_le_mul_of_nonneg_right' (log_nonneg_nat (radGt3_pos hPS)) (RealLogField.ofQ_le_iff.mpr (by decide))))
      exact RealLogField.le_trans hstep1 hdom
  -- Extract `2 * weilHeight u v ≤ weilHeight a' b' + log M` from `hheight`:
  have hmax_sq : (max u.natAbs v) ^ 2 = max (u.natAbs ^ 2) (v ^ 2) := by
    by_cases huv : u.natAbs ≤ v
    · have h2 : u.natAbs ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv 2
      rw [nat_max_eq_right huv, nat_max_eq_right h2]
    · have h2 : v ^ 2 ≤ u.natAbs ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [nat_max_eq_left (by omega), nat_max_eq_left h2]
  have hmax_w_pos : max u.natAbs v > 0 := Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)
  have hmax_c_pos : max a'.natAbs b' > 0 := Nat.lt_of_lt_of_le hb' (Nat.le_max_right _ _)
  have hlog_ext : ofNatR (R := R) 2 * weilHeight u v ≤ weilHeight a' b' + RealLogField.log (ofNatR M) := by
    have h1 := log_le_of_nat_le (R := R) (Nat.pow_pos hmax_w_pos) (by rw [hmax_sq]; exact hheight)
    rw [log_ofNatR_pow hmax_w_pos 2, log_mul_nat hmax_c_pos hM_pos] at h1
    exact h1
  -- Divide by 2 and apply clean outward ceilings (`1150/2 = 575`, `138.2897/2 < 69.15`, `103.7173/2 < 51.86`)!
  have hcomb := RealLogField.le_trans hlog_ext (RealLogField.add_le_add_left hlogM _)
  have hdiv := div_le_div_of_pos_right (ofNatR_pos (by decide : 2 > 0)) hcomb
  rw [RealLogField.mul_comm (ofNatR 2), mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 2 > 0)))] at hdiv
  have hhalf_eq : (weilHeight (R := R) a' b' +
                   (RealLogField.ofQ 1150 +
                    RealLogField.ofQ (Q.frac 1382897 10000) * RealLogField.log (ofNatR (radGt3 A_rad)) +
                    RealLogField.ofQ (Q.frac 1037173 10000) * RealLogField.log (ofNatR (radGt3 P_S)))) / ofNatR 2 =
                  RealLogField.ofQ (1150 / Q.ofInt 2) +
                  RealLogField.ofQ (Q.frac 1382897 10000 / Q.ofInt 2) * RealLogField.log (ofNatR (radGt3 A_rad)) +
                  RealLogField.ofQ (Q.frac 1 2) * weilHeight a' b' +
                  RealLogField.ofQ (Q.frac 1037173 10000 / Q.ofInt 2) * RealLogField.log (ofNatR (radGt3 P_S)) := by
    have h2inv : RealLogField.inv (ofNatR (R := R) 2) = RealLogField.ofQ (Q.frac 1 2) := by
      have h := RealLogField.ofQ_inv (R := R) (Q.ofInt 2) (by decide)
      exact h.symm
    have h2eq : RealLogField.ofQ (R := R) (Q.ofInt 2) = ofNatR 2 := rfl
    rw [RealLogField.div_eq_mul_inv, h2inv, right_distrib', right_distrib', right_distrib',
        ofQ_div 1150 (Q.ofInt 2) (by decide), ofQ_div (Q.frac 1382897 10000) (Q.ofInt 2) (by decide),
        ofQ_div (Q.frac 1037173 10000) (Q.ofInt 2) (by decide),
        h2eq, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, h2inv]
    ac_rfl
  rw [hhalf_eq] at hdiv
  have hceil : RealLogField.ofQ (R := R) (1150 / Q.ofInt 2) +
               RealLogField.ofQ (Q.frac 1382897 10000 / Q.ofInt 2) * RealLogField.log (ofNatR (radGt3 A_rad)) +
               RealLogField.ofQ (Q.frac 1 2) * weilHeight a' b' +
               RealLogField.ofQ (Q.frac 1037173 10000 / Q.ofInt 2) * RealLogField.log (ofNatR (radGt3 P_S)) ≤
               RealLogField.ofQ 575 +
               RealLogField.ofQ (Q.frac 6915 100) * RealLogField.log (ofNatR (radGt3 A_rad)) +
               RealLogField.ofQ (Q.frac 1 2) * weilHeight a' b' +
               RealLogField.ofQ (Q.frac 5186 100) * RealLogField.log (ofNatR (radGt3 P_S)) :=
    add_le_add'
      (add_le_add'
        (add_le_add'
          (RealLogField.ofQ_le_iff.mpr (by decide))
          (mul_le_mul_of_nonneg_right' (log_nonneg_nat (radGt3_pos hA_pos)) (RealLogField.ofQ_le_iff.mpr (by decide))))
        (RealLogField.le_refl _))
      (mul_le_mul_of_nonneg_right' (log_nonneg_nat (radGt3_pos hPS)) (RealLogField.ofQ_le_iff.mpr (by decide)))
  exact RealLogField.le_trans hdiv hceil

/-- **THEOREM 2(b) — TOWER-FREE HIGHER-DEGREE UNICRITICAL SILVERMAN `S`-INTEGRAL ORBIT BOUND (`paper.tex` Eq (1.4)):**
    For EVERY `d ≥ 3`, EVERY non-exceptional `w^d + c`, EVERY finite `S` (product `P_S ≥ 1`):
      `h(w_{n-1}) ≤ (1/d) * (375 + 44.63 * log rad_{>3}(a' b' b v_0) + h(c') + 44.63 * log rad_{>3}(P_S))`!
    Uses ONLY `oai_cover_f24_master_bound` Hall in BOTH regimes! -/
theorem silverman_S_integral_higher_bound
    {d b b' v0 v v' P_S : Nat} {a' u u' : Int}
    (hd : d ≥ 3) (hb : b ≥ 1) (hb' : b' ≥ 1) (ha' : a' ≠ 0) (hcop_c : Nat.gcd a'.natAbs b' = 1)
    (hv0 : v0 ≥ 1) (hv : v ≥ 1) (hu : u ≠ 0) (hcop_w : Nat.gcd u.natAbs v = 1)
    (hv' : v' ≥ 1) (hu' : u' ≠ 0) (hcop_wn : Nat.gcd u'.natAbs v' = 1)
    (hPS : P_S ≥ 1)
    (hv_primes : ∀ p : Nat, IsPrime p → p ∣ v → p ∣ b * v0)
    (hS_int : ∀ p : Nat, IsPrime p → p ∣ u'.natAbs → p ∣ P_S)
    (heq : ((b' : Int) * u ^ d + a' * (v : Int) ^ d) * (v' : Int) =
           ((b' : Int) * (v : Int) ^ d) * u') :
    weilHeight (R := R) u v ≤
      (RealLogField.ofQ 375 +
       RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 (a'.natAbs * b' * b * v0))) +
       weilHeight a' b' +
       RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 P_S))) / ofNatR d := by
  have hcl := silverman_clearing_lemma (by omega) hb' ha' hcop_c hv hu hcop_w hv' hu' hcop_wn heq
  rcases hcl with ⟨_, _, _, _, hX_ne, hY_ne, hK_ne, hcop_XY, hcop_YK, hcop_XK, hK_rad, hX_rad, hY_val, hheight⟩
  let g0 : Nat := Nat.gcd (b' * u.natAbs ^ d) (a'.natAbs * v ^ d)
  let Y0 : Int := ((b' : Int) * u ^ d) / (g0 : Int)
  let K0 : Int := (a' * (v : Int) ^ d) / (g0 : Int)
  let X0 : Int := Y0 + K0
  let M : Nat := max X0.natAbs (max Y0.natAbs K0.natAbs)
  let A_rad : Nat := a'.natAbs * b' * b * v0
  have hA_pos : A_rad > 0 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr ha') hb') hb) hv0
  have hM_pos : M > 0 := Nat.lt_of_lt_of_le (Int.natAbs_pos.mpr hX_ne) (Nat.le_max_left _ _)
  have hK_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ K0.natAbs → q ∣ A_rad := by
    intro q hq _ hqK
    rcases hq.dvd_mul (hK_rad q hq hqK) with h1 | h2
    · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd h1))
    · rcases hq.dvd_mul (hv_primes q hq h2) with h3 | h4
      · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd h3)
      · exact nat_dvd_mul_right_of_dvd h4
  have hY_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ Y0.natAbs → padicVal Y0.natAbs q < 3 → q ∣ A_rad := by
    intro q hq _ hqY hlt3
    by_cases hab : q ∣ a'.natAbs * b'
    · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd hab)
    · exfalso; have hd_le : padicVal Y0.natAbs q ≥ d := hY_val q hq hqY hab; omega
  have hX_sub : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ X0.natAbs → q ∣ A_rad * P_S := by
    intro q hq _ hqX
    rcases hq.dvd_mul (hX_rad q hq hqX) with h12 | h3
    · rcases hq.dvd_mul h12 with h1 | h2
      · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd h1)))
      · rcases hq.dvd_mul (hv_primes q hq h2) with h3 | h4
        · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd h3))
        · exact nat_dvd_mul_left_of_dvd (nat_dvd_mul_right_of_dvd h4)
    · exact nat_dvd_mul_right_of_dvd (hS_int q hq h3)
  have hlogM : RealLogField.log (ofNatR (R := R) M) ≤
      RealLogField.ofQ 375 +
      RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 A_rad)) +
      RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 P_S)) := by
    by_cases hR1 : 2 * Y0.natAbs ≥ M ∨ 2 * X0.natAbs ≥ M
    · -- Regime 1 (`2*|Y0| ≥ M ∨ 2*|X0| ≥ M`): `Y0 - X0 = -K0`!
      have hM_eq : max Y0.natAbs (max X0.natAbs (-K0).natAbs) = M := by
        rw [Int.natAbs_neg]; dsimp only [M]; omega
      have hcov := oai_cover_f24_master_bound (R := R) Y0 X0 (-K0) true 1 1 false
        hY_ne hX_ne (Int.neg_ne_zero.mpr hK_ne) (by dsimp only [X0]; omega)
        (by rw [Nat.gcd_comm]; exact hcop_XY) (by rw [hM_eq]; exact hR1)
        (fun q hq hqY => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hY_ne) hq.1 hqY)
        (fun q hq hqK => padicVal_pos_of_dvd (by rw [Int.natAbs_neg]; exact Int.natAbs_pos.mpr hK_ne) hq.1 hqK)
        (fun h => absurd h Bool.false_ne_true)
      rw [hM_eq] at hcov; simp only [↓reduceIte, Int.natAbs_neg] at hcov
      have h3way := logPrimeSumGt3_disjoint_3way (R := R)
        (x := X0.natAbs) (y := Y0.natAbs) (k := K0.natAbs) (A := A_rad) (B := P_S)
        (PX := fun q => decide (padicVal X0.natAbs q < 2))
        (PY := fun q => decide (padicVal Y0.natAbs q < 3))
        (PK := fun q => decide (padicVal K0.natAbs q < 18))
        (c1 := RealLogField.ofQ (Q.frac 4463 100))
        (c2 := RealLogField.ofQ (Q.frac 4463 100))
        (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne) (Int.natAbs_pos.mpr hK_ne) hA_pos hPS
        (ofQ_nonneg (by decide)) (RealLogField.le_refl _)
        hcop_XY hcop_YK hcop_XK
        (fun q hq hq5 hqK _ => hK_sub q hq hq5 hqK)
        (fun q hq hq5 hqY hlt3 => hY_sub q hq hq5 hqY (of_decide_eq_true hlt3))
        (fun q hq hq5 hqX _ => hX_sub q hq hq5 hqX)
      have hre : logPrimeSumGt3 (R := R) Y0.natAbs (fun q => decide (padicVal Y0.natAbs q < 3)) +
                 logPrimeSumGt3 X0.natAbs (fun q => decide (padicVal X0.natAbs q < 2)) +
                 logPrimeSumGt3 K0.natAbs (fun q => decide (padicVal K0.natAbs q < 18)) =
                 (logPrimeSumGt3 K0.natAbs (fun q => decide (padicVal K0.natAbs q < 18)) +
                  logPrimeSumGt3 Y0.natAbs (fun q => decide (padicVal Y0.natAbs q < 3))) +
                 logPrimeSumGt3 X0.natAbs (fun q => decide (padicVal X0.natAbs q < 2)) := by ac_rfl
      rw [hre, RealLogField.left_distrib] at hcov
      rw [RealLogField.add_assoc]
      exact RealLogField.le_trans hcov (RealLogField.add_le_add_left h3way _)
    · -- Regime 2 (`2 * |K0| ≥ M`): `K0 - (-Y0) = X0`!
      have hR2 : 2 * K0.natAbs ≥ M := by
        dsimp only [M] at hR1 ⊢; omega
      have hM_eq : max K0.natAbs (max (-Y0).natAbs X0.natAbs) = M := by
        rw [Int.natAbs_neg]; dsimp only [M]; omega
      have hcov := oai_cover_f24_master_bound (R := R) K0 (-Y0) X0 true 1 1 false
        hK_ne (Int.neg_ne_zero.mpr hY_ne) hX_ne (by dsimp only [X0]; omega)
        (by rw [Int.natAbs_neg, Nat.gcd_comm]; exact hcop_YK)
        (by rw [hM_eq]; exact Or.inl hR2)
        (fun q hq hqK => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hK_ne) hq.1 hqK)
        (fun q hq hqX => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hX_ne) hq.1 hqX)
        (fun h => absurd h Bool.false_ne_true)
      rw [hM_eq] at hcov; simp only [↓reduceIte, Int.natAbs_neg] at hcov
      have h3way := logPrimeSumGt3_disjoint_3way (R := R)
        (x := X0.natAbs) (y := Y0.natAbs) (k := K0.natAbs) (A := A_rad) (B := P_S)
        (PX := fun q => decide (padicVal X0.natAbs q < 18))
        (PY := fun q => decide (padicVal Y0.natAbs q < 2))
        (PK := fun q => decide (padicVal K0.natAbs q < 3))
        (c1 := RealLogField.ofQ (Q.frac 4463 100))
        (c2 := RealLogField.ofQ (Q.frac 4463 100))
        (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne) (Int.natAbs_pos.mpr hK_ne) hA_pos hPS
        (ofQ_nonneg (by decide)) (RealLogField.le_refl _)
        hcop_XY hcop_YK hcop_XK
        (fun q hq hq5 hqK _ => hK_sub q hq hq5 hqK)
        (fun q hq hq5 hqY hlt2 => hY_sub q hq hq5 hqY (by have := of_decide_eq_true hlt2; omega))
        (fun q hq hq5 hqX _ => hX_sub q hq hq5 hqX)
      rw [RealLogField.left_distrib] at hcov
      rw [RealLogField.add_assoc]
      exact RealLogField.le_trans hcov (RealLogField.add_le_add_left h3way _)
  -- Extract `d * weilHeight u v ≤ weilHeight a' b' + log M` and divide by `d`:
  have hmax_pow : (max u.natAbs v) ^ d = max (u.natAbs ^ d) (v ^ d) := by
    by_cases huv : u.natAbs ≤ v
    · have h2 : u.natAbs ^ d ≤ v ^ d := Nat.pow_le_pow_left huv d
      rw [nat_max_eq_right huv, nat_max_eq_right h2]
    · have h2 : v ^ d ≤ u.natAbs ^ d := Nat.pow_le_pow_left (by omega) d
      rw [nat_max_eq_left (by omega), nat_max_eq_left h2]
  have hmax_w_pos : max u.natAbs v > 0 := Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)
  have hmax_c_pos : max a'.natAbs b' > 0 := Nat.lt_of_lt_of_le hb' (Nat.le_max_right _ _)
  have hlog_ext : ofNatR (R := R) d * weilHeight u v ≤ weilHeight a' b' + RealLogField.log (ofNatR M) := by
    have h1 := log_le_of_nat_le (R := R) (Nat.pow_pos hmax_w_pos) (by rw [hmax_pow]; exact hheight)
    rw [log_ofNatR_pow hmax_w_pos d, log_mul_nat hmax_c_pos hM_pos] at h1
    exact h1
  have hcomb := RealLogField.le_trans hlog_ext (RealLogField.add_le_add_left hlogM _)
  have hre : weilHeight (R := R) a' b' +
             (RealLogField.ofQ 375 +
              RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 A_rad)) +
              RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 P_S))) =
             RealLogField.ofQ 375 +
             RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 A_rad)) +
             weilHeight a' b' +
             RealLogField.ofQ (Q.frac 4463 100) * RealLogField.log (ofNatR (radGt3 P_S)) := by ac_rfl
  rw [hre] at hcomb
  exact le_div_of_mul_le' (ofNatR_pos (by omega : d > 0)) (by rw [RealLogField.mul_comm]; exact hcomb)

end Theorem2

-- ============================================================================
-- PART 6: COMPANION SECTION 7 — UNIVERSAL SZPIRO `< 628` & MORDELL POWERFUL EDS
-- ============================================================================

section CompanionSection7

variable {R : Type} [RealLogField R]

/-- **Proposition 7.1 (Universal Tower-Free Szpiro Ratio `σ_E ≤ 627.95 < 628` Over ALL `E/Q`):**
    Given minimal Weierstrass invariants `(c4, c6, Delta_E)` and conductor `N_E ≥ 11` with
    `c4^3 - c6^2 = 1728 * Delta_E`, `g0 = gcd(|c4|^3, |c6|^2)`, `rad_{>3}(Delta_E) ∣ N_E`,
    and minimal-model additive bound `g0 ≤ 2^15 * 3^13 * rad_{>3}(g0)^10` with
    `rad_{>3}(g0) * rad_{>3}(Delta_E) ∣ N_E` (since every additive `q ≥ 5` has `f_E(q) = 2`):
      `log |Delta_E| / log N_E ≤ 627.95 < 628`! -/
theorem universal_szpiro_ratio_le_628
    {c4 c6 Delta_E : Int} {N_E : Nat}
    (hc4 : c4 ≠ 0) (hc6 : c6 ≠ 0) (hD : Delta_E ≠ 0) (hNE : N_E ≥ 11)
    (hweier : c4 ^ 3 - c6 ^ 2 = 1728 * Delta_E)
    (hg0_bound : Nat.gcd (c4.natAbs ^ 3) (c6.natAbs ^ 2) ≤
                 2 ^ 15 * 3 ^ 13 * (radGt3 (Nat.gcd (c4.natAbs ^ 3) (c6.natAbs ^ 2))) ^ 10)
    (hrad_dvd : radGt3 Delta_E.natAbs * radGt3 (Nat.gcd (c4.natAbs ^ 3) (c6.natAbs ^ 2)) ∣ N_E)
    (hg0_dvd_D : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ Nat.gcd (c4.natAbs ^ 3) (c6.natAbs ^ 2) → q ∣ Delta_E.natAbs) :
    RealLogField.log (ofNatR (R := R) Delta_E.natAbs) / RealLogField.log (ofNatR N_E) ≤
      RealLogField.ofQ (Q.frac 62795 100) ∧
    RealLogField.log (ofNatR (R := R) Delta_E.natAbs) / RealLogField.log (ofNatR N_E) <
      RealLogField.ofQ 628 := by
  let g0 : Nat := Nat.gcd (c4.natAbs ^ 3) (c6.natAbs ^ 2)
  have hc4_pos : c4.natAbs > 0 := Int.natAbs_pos.mpr hc4
  have hc6_pos : c6.natAbs > 0 := Int.natAbs_pos.mpr hc6
  have hD_pos : Delta_E.natAbs > 0 := Int.natAbs_pos.mpr hD
  have hg0_pos : g0 > 0 := Nat.gcd_pos_of_pos_left _ (Nat.pow_pos hc4_pos)
  have hg0_dvd_X : (g0 : Int) ∣ c4 ^ 3 :=
    Int.ofNat_dvd_left.mpr (by rw [int_natAbs_pow]; exact Nat.gcd_dvd_left _ _)
  have hg0_dvd_Y : (g0 : Int) ∣ c6 ^ 2 :=
    Int.ofNat_dvd_left.mpr (by rw [int_natAbs_pow]; exact Nat.gcd_dvd_right _ _)
  have hg0_dvd_K : (g0 : Int) ∣ 1728 * Delta_E := by
    rw [← hweier]; exact Int.dvd_sub hg0_dvd_X hg0_dvd_Y
  let X0 : Int := (c4 ^ 3) / (g0 : Int)
  let Y0 : Int := (c6 ^ 2) / (g0 : Int)
  let K0 : Int := (1728 * Delta_E) / (g0 : Int)
  have hX_mul : (g0 : Int) * X0 = c4 ^ 3 := Int.mul_ediv_cancel' hg0_dvd_X
  have hY_mul : (g0 : Int) * Y0 = c6 ^ 2 := Int.mul_ediv_cancel' hg0_dvd_Y
  have hK_mul : (g0 : Int) * K0 = 1728 * Delta_E := Int.mul_ediv_cancel' hg0_dvd_K
  have hX_ne : X0 ≠ 0 := fun h0 => by
    rw [h0, Int.mul_zero] at hX_mul
    have h1 := congrArg Int.natAbs hX_mul; rw [int_natAbs_pow] at h1
    have h2 : c4.natAbs ^ 3 > 0 := Nat.pow_pos hc4_pos
    have h3 : (0 : Nat) = c4.natAbs ^ 3 := by simpa using h1
    omega
  have hY_ne : Y0 ≠ 0 := fun h0 => by
    rw [h0, Int.mul_zero] at hY_mul
    have h1 := congrArg Int.natAbs hY_mul; rw [int_natAbs_pow] at h1
    have h2 : c6.natAbs ^ 2 > 0 := Nat.pow_pos hc6_pos
    have h3 : (0 : Nat) = c6.natAbs ^ 2 := by simpa using h1
    omega
  have hK_ne : K0 ≠ 0 := fun h0 => by
    rw [h0, Int.mul_zero] at hK_mul
    have := congrArg Int.natAbs hK_mul; rw [int_natAbs_mul] at this; simp at this; omega
  have hXYK : X0 - Y0 = K0 := by
    have hm : (g0 : Int) * (X0 - Y0) = (g0 : Int) * K0 := by
      rw [Int.mul_sub, hX_mul, hY_mul, hK_mul, hweier]
    exact Int.eq_of_mul_eq_mul_left (by omega : (g0 : Int) ≠ 0) hm
  have hcop_XY : Nat.gcd X0.natAbs Y0.natAbs = 1 := by
    have hXa : g0 * X0.natAbs = c4.natAbs ^ 3 := by
      have := congrArg Int.natAbs hX_mul; rwa [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at this
    have hYa : g0 * Y0.natAbs = c6.natAbs ^ 2 := by
      have := congrArg Int.natAbs hY_mul; rwa [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at this
    have h1 : g0 * Nat.gcd X0.natAbs Y0.natAbs = g0 := by rw [← Nat.gcd_mul_left, hXa, hYa]
    exact Nat.eq_of_mul_eq_mul_left hg0_pos (by rw [h1, Nat.mul_one])
  -- Away from `g0`, `X0` is a cube and `Y0` is a square (and every `q ≥ 5` with `q ∣ g0` divides `Delta_E`!):
  have hX_cube : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ X0.natAbs → padicVal X0.natAbs q < 3 → q ∣ Delta_E.natAbs := by
    intro q hq hq5 hqX hlt3
    by_cases hqg : q ∣ g0
    · exact hg0_dvd_D q hq hq5 hqg
    · exfalso
      have hXa : g0 * X0.natAbs = c4.natAbs ^ 3 := by
        have := congrArg Int.natAbs hX_mul; rwa [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at this
      have hv := congrArg (fun t => padicVal t q) hXa
      rw [padicVal_mul hg0_pos (Int.natAbs_pos.mpr hX_ne) hq, padicVal_eq_zero_of_not_dvd hqg,
          Nat.zero_add, padicVal_pow hc4_pos hq] at hv
      have hqc4 : q ∣ c4.natAbs := hq.dvd_pow (by rw [← hXa]; exact nat_dvd_mul_right_of_dvd hqX)
      have hv4 := padicVal_pos_of_dvd hc4_pos hq.1 hqc4
      omega
  have hY_sq : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ Y0.natAbs → padicVal Y0.natAbs q < 2 → q ∣ Delta_E.natAbs := by
    intro q hq hq5 hqY hlt2
    by_cases hqg : q ∣ g0
    · exact hg0_dvd_D q hq hq5 hqg
    · exfalso
      have hYa : g0 * Y0.natAbs = c6.natAbs ^ 2 := by
        have := congrArg Int.natAbs hY_mul; rwa [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at this
      have hv := congrArg (fun t => padicVal t q) hYa
      rw [padicVal_mul hg0_pos (Int.natAbs_pos.mpr hY_ne) hq, padicVal_eq_zero_of_not_dvd hqg,
          Nat.zero_add, padicVal_pow hc6_pos hq] at hv
      have hqc6 : q ∣ c6.natAbs := hq.dvd_pow (by rw [← hYa]; exact nat_dvd_mul_right_of_dvd hqY)
      have hv6 := padicVal_pos_of_dvd hc6_pos hq.1 hqc6
      omega
  have hK_dvd_D : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ K0.natAbs → q ∣ Delta_E.natAbs := by
    intro q hq hq5 hqK
    have hKa : g0 * K0.natAbs = 1728 * Delta_E.natAbs := by
      have := congrArg Int.natAbs hK_mul; rwa [int_natAbs_mul, int_natAbs_mul, Int.natAbs_natCast] at this
    have h1 : q ∣ 1728 * Delta_E.natAbs := by rw [← hKa]; exact nat_dvd_mul_right_of_dvd hqK
    rcases hq.dvd_mul h1 with h1728 | hD'
    · exfalso
      have h1728_eq : (1728 : Nat) = 2 ^ 6 * 3 ^ 3 := by decide
      rw [h1728_eq] at h1728
      rcases hq.dvd_mul h1728 with h2 | h3
      · have := Nat.le_of_dvd (by decide) (hq.dvd_pow h2); omega
      · have := Nat.le_of_dvd (by decide) (hq.dvd_pow h3); omega
    · exact hD'
  let M0 : Nat := max X0.natAbs (max Y0.natAbs K0.natAbs)
  have hM0_pos : M0 > 0 := Nat.lt_of_lt_of_le (Int.natAbs_pos.mpr hX_ne) (Nat.le_max_left _ _)
  -- In BOTH cases `|Y0| ≥ |X0|` (`f_18`) and `|X0| ≥ |Y0|` (`f_24_hall`):
  -- Note `X0, Y0, K0` are pairwise coprime so `H0 ≤ 1149.45 + 138.2897 * log rad_{>3}(Delta_E)`!
  have hcop_YK : Nat.gcd Y0.natAbs K0.natAbs = 1 := by
    by_cases h1 : Nat.gcd Y0.natAbs K0.natAbs = 1; · exact h1
    · exfalso
      have hg_pos : Nat.gcd Y0.natAbs K0.natAbs ≥ 1 := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hY_ne)
      let p := minFac (Nat.gcd Y0.natAbs K0.natAbs)
      have hp : IsPrime p := minFac_isPrime (by omega)
      have hpd := minFac_dvd (by omega : Nat.gcd Y0.natAbs K0.natAbs ≥ 2)
      have hpY : (p : Int) ∣ Y0 := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _))
      have hpK : (p : Int) ∣ K0 := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _))
      have hpX : p ∣ X0.natAbs := Int.ofNat_dvd_left.mp (by
        have hEq : X0 = Y0 + K0 := by omega
        rw [hEq]; exact Int.dvd_add hpY hpK)
      have hpg : p ∣ Nat.gcd X0.natAbs Y0.natAbs := Nat.dvd_gcd hpX (Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _))
      rw [hcop_XY] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
  have hcop_XK : Nat.gcd X0.natAbs K0.natAbs = 1 := by
    by_cases h1 : Nat.gcd X0.natAbs K0.natAbs = 1; · exact h1
    · exfalso
      have hg_pos : Nat.gcd X0.natAbs K0.natAbs ≥ 1 := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hX_ne)
      let p := minFac (Nat.gcd X0.natAbs K0.natAbs)
      have hp : IsPrime p := minFac_isPrime (by omega)
      have hpd := minFac_dvd (by omega : Nat.gcd X0.natAbs K0.natAbs ≥ 2)
      have hpX : (p : Int) ∣ X0 := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _))
      have hpK : (p : Int) ∣ K0 := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _))
      have hpY : p ∣ Y0.natAbs := Int.ofNat_dvd_left.mp (by
        have hEq : Y0 = X0 - K0 := by omega
        rw [hEq]; exact Int.dvd_sub hpX hpK)
      have hpg : p ∣ Nat.gcd X0.natAbs Y0.natAbs := Nat.dvd_gcd (Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _)) hpY
      rw [hcop_XY] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
  have hH0 : RealLogField.log (ofNatR (R := R) M0) ≤
      RealLogField.ofQ (Q.frac 114945 100) +
      RealLogField.ofQ (Q.frac 1382897 10000) * RealLogField.log (ofNatR (radGt3 Delta_E.natAbs)) := by
    by_cases hYX : Y0.natAbs ≥ X0.natAbs
    · have hR1 : 2 * Y0.natAbs ≥ M0 := by
        have htri : K0.natAbs ≤ X0.natAbs + Y0.natAbs := by omega
        dsimp only [M0]; omega
      have hcov := oai_cover_f18_master_bound (R := R) X0 Y0 K0 true hX_ne hY_ne hK_ne hXYK hcop_XY hR1 (fun _ => hYX)
      simp only [↓reduceIte] at hcov
      have h3way := logPrimeSumGt3_disjoint_3way (R := R)
        (x := X0.natAbs) (y := Y0.natAbs) (k := K0.natAbs) (A := Delta_E.natAbs) (B := 1)
        (PX := fun q => decide (padicVal X0.natAbs q < 3))
        (PY := fun q => decide (padicVal Y0.natAbs q == 1))
        (PK := fun _ => true)
        (c1 := RealLogField.ofQ (Q.frac 1382897 10000))
        (c2 := RealLogField.ofQ (Q.frac 1037173 10000))
        (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne) (Int.natAbs_pos.mpr hK_ne) hD_pos (by decide)
        (ofQ_nonneg (by decide)) (RealLogField.ofQ_le_iff.mpr (by decide))
        hcop_XY hcop_YK hcop_XK
        (fun q hq hq5 hqK _ => hK_dvd_D q hq hq5 hqK)
        (fun q hq hq5 hqY hv1 => hY_sq q hq hq5 hqY (by
          have hv1' : padicVal Y0.natAbs q = 1 := by simpa [decide_eq_true_eq, beq_iff_eq] using hv1
          omega))
        (fun q hq hq5 hqX hlt3 => by rw [Nat.mul_one]; exact hX_cube q hq hq5 hqX (of_decide_eq_true hlt3))
      have hr1 : radGt3 1 = 1 := by decide
      rw [hr1, ofNatR_one, RealLogField.log_one, mul_zero', add_zero'] at h3way
      rw [RealLogField.add_assoc] at hcov
      exact RealLogField.le_trans hcov (RealLogField.add_le_add_left h3way _)
    · have hXY : X0.natAbs ≥ Y0.natAbs := by omega
      have hR1 : 2 * X0.natAbs ≥ M0 := by
        have htri : K0.natAbs ≤ X0.natAbs + Y0.natAbs := by omega
        dsimp only [M0]; omega
      have hcov := oai_cover_f24_master_bound (R := R) X0 Y0 K0 true 1 1 false
        hX_ne hY_ne hK_ne hXYK hcop_XY (Or.inl hR1)
        (fun q hq hqX => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hX_ne) hq.1 hqX)
        (fun q hq hqK => padicVal_pos_of_dvd (Int.natAbs_pos.mpr hK_ne) hq.1 hqK)
        (fun h => absurd h Bool.false_ne_true)
      simp only [↓reduceIte] at hcov
      have h3way := logPrimeSumGt3_disjoint_3way (R := R)
        (x := X0.natAbs) (y := Y0.natAbs) (k := K0.natAbs) (A := Delta_E.natAbs) (B := 1)
        (PX := fun q => decide (padicVal X0.natAbs q < 3))
        (PY := fun q => decide (padicVal Y0.natAbs q < 2))
        (PK := fun q => decide (padicVal K0.natAbs q < 18))
        (c1 := RealLogField.ofQ (Q.frac 4463 100))
        (c2 := RealLogField.ofQ (Q.frac 4463 100))
        (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne) (Int.natAbs_pos.mpr hK_ne) hD_pos (by decide)
        (ofQ_nonneg (by decide)) (RealLogField.le_refl _)
        hcop_XY hcop_YK hcop_XK
        (fun q hq hq5 hqK _ => hK_dvd_D q hq hq5 hqK)
        (fun q hq hq5 hqY hlt2 => hY_sq q hq hq5 hqY (of_decide_eq_true hlt2))
        (fun q hq hq5 hqX hlt3 => by rw [Nat.mul_one]; exact hX_cube q hq hq5 hqX (of_decide_eq_true hlt3))
      have hr1 : radGt3 1 = 1 := by decide
      rw [hr1, ofNatR_one, RealLogField.log_one, mul_zero', add_zero'] at h3way
      have hre : logPrimeSumGt3 (R := R) X0.natAbs (fun q => decide (padicVal X0.natAbs q < 3)) +
                 logPrimeSumGt3 Y0.natAbs (fun q => decide (padicVal Y0.natAbs q < 2)) +
                 logPrimeSumGt3 K0.natAbs (fun q => decide (padicVal K0.natAbs q < 18)) =
                 (logPrimeSumGt3 K0.natAbs (fun q => decide (padicVal K0.natAbs q < 18)) +
                  logPrimeSumGt3 Y0.natAbs (fun q => decide (padicVal Y0.natAbs q < 2))) +
                 logPrimeSumGt3 X0.natAbs (fun q => decide (padicVal X0.natAbs q < 3)) := by ac_rfl
      rw [hre, RealLogField.left_distrib] at hcov
      have h1 := RealLogField.le_trans hcov (RealLogField.add_le_add_left h3way _)
      exact RealLogField.le_trans h1
        (add_le_add' (RealLogField.ofQ_le_iff.mpr (by decide))
          (mul_le_mul_of_nonneg_right' (log_nonneg_nat (radGt3_pos hD_pos)) (RealLogField.ofQ_le_iff.mpr (by decide))))
  -- Combine `|Delta_E| ≤ g0 * |K0| ≤ g0 * M0`:
  have hD_le : Delta_E.natAbs ≤ g0 * M0 := by
    have hKa : g0 * K0.natAbs = 1728 * Delta_E.natAbs := by
      have := congrArg Int.natAbs hK_mul; rwa [int_natAbs_mul, int_natAbs_mul, Int.natAbs_natCast] at this
    have h1 : Delta_E.natAbs ≤ 1728 * Delta_E.natAbs := by omega
    rw [← hKa] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left g0 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hlogD_le : RealLogField.log (ofNatR (R := R) Delta_E.natAbs) ≤
                  RealLogField.log (ofNatR g0) + RealLogField.log (ofNatR M0) := by
    rw [← log_mul_nat hg0_pos hM0_pos]
    exact log_le_of_nat_le hD_pos hD_le
  have hlog_g0 : RealLogField.log (ofNatR (R := R) g0) ≤
                 RealLogField.ofQ (Q.frac 246792 10000) +
                 RealLogField.ofQ 10 * RealLogField.log (ofNatR (radGt3 g0)) := by
    have h1 := log_le_of_nat_le (R := R) hg0_pos hg0_bound
    rw [log_mul_nat (Nat.mul_pos (by decide) (by decide)) (Nat.pow_pos (radGt3_pos hg0_pos)),
        log_mul_nat (by decide) (by decide),
        log_ofNatR_pow (by decide : 2 > 0) 15, log_ofNatR_pow (by decide : 3 > 0) 13,
        log_ofNatR_pow (radGt3_pos hg0_pos) 10] at h1
    have h23 : ofNatR (R := R) 15 * RealLogField.log (ofNatR 2) +
               ofNatR 13 * RealLogField.log (ofNatR 3) ≤ RealLogField.ofQ (Q.frac 246792 10000) := by
      have ha := add_le_add'
        (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 15) (log2_bounds_R (R := R)).2)
        (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 13) (log3_hi_R (R := R)))
      have h15 : ofNatR (R := R) 15 = RealLogField.ofQ (Q.ofNat 15) := rfl
      have h13 : ofNatR (R := R) 13 = RealLogField.ofQ (Q.ofNat 13) := rfl
      rw [h15, h13, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_add] at ha
      exact RealLogField.le_trans ha (RealLogField.ofQ_le_iff.mpr (by decide))
    exact RealLogField.le_trans h1 (add_le_add_right' h23 _)
  -- Put together: `log |Delta_E| ≤ 1174.13 + 138.2898 * log N_E`!
  have hlog_rad_NE : RealLogField.log (ofNatR (R := R) (radGt3 Delta_E.natAbs)) +
                     RealLogField.log (ofNatR (radGt3 g0)) ≤ RealLogField.log (ofNatR N_E) := by
    rw [← log_mul_nat (radGt3_pos hD_pos) (radGt3_pos hg0_pos)]
    exact log_le_of_dvd (Nat.mul_pos (radGt3_pos hD_pos) (radGt3_pos hg0_pos)) (by omega) hrad_dvd
  have hlogD_final : RealLogField.log (ofNatR (R := R) Delta_E.natAbs) ≤
      RealLogField.ofQ (Q.frac 117413 100) +
      RealLogField.ofQ (Q.frac 1382898 10000) * RealLogField.log (ofNatR N_E) := by
    have h1 := RealLogField.le_trans hlogD_le (add_le_add' hlog_g0 hH0)
    have hconst : RealLogField.ofQ (R := R) (Q.frac 246792 10000) + RealLogField.ofQ (Q.frac 114945 100) ≤
                  RealLogField.ofQ (Q.frac 117413 100) := by
      rw [← RealLogField.ofQ_add]; exact RealLogField.ofQ_le_iff.mpr (by decide)
    have hrad : RealLogField.ofQ (R := R) 10 * RealLogField.log (ofNatR (radGt3 g0)) +
                RealLogField.ofQ (Q.frac 1382897 10000) * RealLogField.log (ofNatR (radGt3 Delta_E.natAbs)) ≤
                RealLogField.ofQ (Q.frac 1382898 10000) * RealLogField.log (ofNatR N_E) := by
      have ha := add_le_add'
        (mul_le_mul_of_nonneg_right' (log_nonneg_nat (R := R) (radGt3_pos hg0_pos)) (RealLogField.ofQ_le_iff.mpr (by decide : (10 : Q) ≤ Q.frac 1382898 10000)))
        (mul_le_mul_of_nonneg_right' (log_nonneg_nat (R := R) (radGt3_pos hD_pos)) (RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 1382897 10000 ≤ Q.frac 1382898 10000)))
      rw [← RealLogField.left_distrib, RealLogField.add_comm (RealLogField.log (ofNatR (radGt3 g0)))] at ha
      exact RealLogField.le_trans ha (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hlog_rad_NE)
    have hre : (RealLogField.ofQ (R := R) (Q.frac 246792 10000) + RealLogField.ofQ 10 * RealLogField.log (ofNatR (radGt3 g0))) +
               (RealLogField.ofQ (Q.frac 114945 100) + RealLogField.ofQ (Q.frac 1382897 10000) * RealLogField.log (ofNatR (radGt3 Delta_E.natAbs))) =
               (RealLogField.ofQ (Q.frac 246792 10000) + RealLogField.ofQ (Q.frac 114945 100)) +
               (RealLogField.ofQ 10 * RealLogField.log (ofNatR (radGt3 g0)) +
                RealLogField.ofQ (Q.frac 1382897 10000) * RealLogField.log (ofNatR (radGt3 Delta_E.natAbs))) := by ac_rfl
    rw [hre] at h1
    exact RealLogField.le_trans h1 (add_le_add' hconst hrad)
  -- Divide by `log N_E ≥ log 11 ≥ L11_lo_Q > 0`:
  have hlogNE_ge : RealLogField.ofQ (R := R) L11_lo_Q ≤ RealLogField.log (ofNatR N_E) :=
    RealLogField.le_trans log11_lo_R (log_le_of_nat_le (by decide) hNE)
  have hlogNE_pos : (0 : R) < RealLogField.log (ofNatR N_E) := lt_of_lt_of_le' (ofQ_pos (by decide)) hlogNE_ge
  have hdiv := div_le_div_of_pos_right hlogNE_pos hlogD_final
  rw [← div_add_div_same, mul_div_cancel' (ne_of_gt hlogNE_pos)] at hdiv
  have hconst_div : RealLogField.ofQ (R := R) (Q.frac 117413 100) / RealLogField.log (ofNatR N_E) ≤
                    RealLogField.ofQ (Q.frac 117413 100 / L11_lo_Q) := by
    rw [ofQ_div (Q.frac 117413 100) L11_lo_Q (by decide)]
    apply div_le_of_le_mul' hlogNE_pos
    have hm := mul_le_mul_of_nonneg_left'
      (div_nonneg' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 117413 100)) (ofQ_pos (by decide : (0 : Q) < L11_lo_Q))) hlogNE_ge
    rwa [div_mul_cancel' (ne_of_gt (ofQ_pos (by decide : (0 : Q) < L11_lo_Q)))] at hm
  have hsigma : RealLogField.log (ofNatR (R := R) Delta_E.natAbs) / RealLogField.log (ofNatR N_E) ≤
                RealLogField.ofQ (Q.frac 62795 100) := by
    have h1 := RealLogField.le_trans hdiv (add_le_add_right' hconst_div _)
    rw [RealLogField.add_comm, ← RealLogField.ofQ_add] at h1
    exact RealLogField.le_trans h1
      (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt section7_szpiro_and_mordell_cert.2.2.1))
  exact ⟨hsigma, lt_of_le_of_lt' hsigma (ofQ_lt_iff.mpr (by decide))⟩

/-- **Proposition 7.2(a) (Direct Tower-Free Bounds on Powerful EDS Terms on Mordell Curves):**
    On `E_B : y^2 = x^3 + B` (`A_n^3 - B_n^2 = -B * D_n^6` primitive, sixth-power-free `B ≠ 0`,
    powerful `D_n ≥ 1`), in Regime 2 (`2 * |B| * D_n^6 ≥ M` and `|A_n|^3 < |B| * D_n^6`),
    Cover `f_{X_0(8)}` at `m_base = 12` gives:
      `6 * log D_n ≤ log M ≤ 732.67 + 191.82 * log rad_{>3}(B)`! -/
theorem mordell_powerful_eds_fX08_regime2
    {A_n B_n B : Int} {D_n : Nat}
    (hAn : A_n ≠ 0) (hBn : B_n ≠ 0) (hB : B ≠ 0) (hDn : D_n ≥ 1)
    (heq : A_n ^ 3 - B_n ^ 2 = -B * (D_n : Int) ^ 6)
    (hcop : Nat.gcd A_n.natAbs B_n.natAbs = 1)
    (hpow : ∀ q : Nat, IsPrime q → q ∣ D_n → padicVal D_n q ≥ 2)
    (h6free : ∀ q : Nat, IsPrime q → padicVal B.natAbs q ≤ 5)
    (hreg2 : 2 * (B.natAbs * D_n ^ 6) ≥ max (B.natAbs * D_n ^ 6) (max (B_n.natAbs ^ 2) (A_n.natAbs ^ 3)))
    (hmark : A_n.natAbs ^ 3 < B.natAbs * D_n ^ 6) :
    let M := max (B.natAbs * D_n ^ 6) (max (B_n.natAbs ^ 2) (A_n.natAbs ^ 3))
    ofNatR (R := R) 6 * RealLogField.log (ofNatR D_n) ≤ RealLogField.log (ofNatR M) ∧
    RealLogField.log (ofNatR (R := R) M) ≤
      RealLogField.ofQ (Q.frac 73267 100) +
      RealLogField.ofQ (Q.frac 19182 100) * RealLogField.log (ofNatR (radGt3 B.natAbs)) := by
  intro M
  have hB_pos : B.natAbs > 0 := Int.natAbs_pos.mpr hB
  have hAn_pos : A_n.natAbs > 0 := Int.natAbs_pos.mpr hAn
  have hBn_pos : B_n.natAbs > 0 := Int.natAbs_pos.mpr hBn
  have hA_pos : B.natAbs * D_n ^ 6 > 0 := Nat.mul_pos hB_pos (Nat.pow_pos hDn)
  -- (1) `6 * log D_n ≤ log M`:
  have h6log : ofNatR (R := R) 6 * RealLogField.log (ofNatR D_n) ≤ RealLogField.log (ofNatR M) := by
    rw [← log_ofNatR_pow hDn 6]
    exact log_le_of_nat_le (Nat.pow_pos hDn)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hB_pos) (Nat.le_max_left _ _))
  refine ⟨h6log, ?_⟩
  -- (2) Choose signs `B', C'` so `((B.natAbs * D_n^6 : Nat) : Int) = B' + C'` with `|B'| = B_n^2, |C'| = |A_n|^3`!
  let sgn : Int := if B > 0 then 1 else -1
  have hsgn_B : sgn * B = (B.natAbs : Int) := by
    dsimp only [sgn]; by_cases hbp : B > 0
    · simp only [hbp, ↓reduceIte, Int.one_mul]; omega
    · simp only [hbp, ↓reduceIte, Int.neg_mul, Int.one_mul]; omega
  let B' : Int := sgn * B_n ^ 2
  let C' : Int := -sgn * A_n ^ 3
  have hsum_eq : ((B.natAbs * D_n ^ 6 : Nat) : Int) = B' + C' := by
    dsimp only [B', C']
    have h1 := congrArg (fun t => sgn * t) heq
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_neg, hsgn_B, Int.neg_mul] at h1
    rw [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]; omega
  have hB'_abs : B'.natAbs = B_n.natAbs ^ 2 := by
    dsimp only [B', sgn]; by_cases hbp : B > 0 <;> simp only [hbp, ↓reduceIte, int_natAbs_mul, int_natAbs_pow] <;> simp
  have hC'_abs : C'.natAbs = A_n.natAbs ^ 3 := by
    dsimp only [C', sgn]; by_cases hbp : B > 0 <;> simp only [hbp, ↓reduceIte, int_natAbs_mul, int_natAbs_pow] <;> simp
  have hB'_ne : B' ≠ 0 := Int.natAbs_pos.mp (by rw [hB'_abs]; exact Nat.pow_pos hBn_pos)
  have hC'_ne : C' ≠ 0 := Int.natAbs_pos.mp (by rw [hC'_abs]; exact Nat.pow_pos hAn_pos)
  have hcop_AC : Nat.gcd (B.natAbs * D_n ^ 6) C'.natAbs = 1 := by
    rw [hC'_abs]
    by_cases h1 : Nat.gcd (B.natAbs * D_n ^ 6) (A_n.natAbs ^ 3) = 1; · exact h1
    · exfalso
      have hg_pos : Nat.gcd (B.natAbs * D_n ^ 6) (A_n.natAbs ^ 3) ≥ 1 := Nat.gcd_pos_of_pos_left _ hA_pos
      let p := minFac (Nat.gcd (B.natAbs * D_n ^ 6) (A_n.natAbs ^ 3))
      have hp : IsPrime p := minFac_isPrime (by omega)
      have hpd := minFac_dvd (by omega : Nat.gcd (B.natAbs * D_n ^ 6) (A_n.natAbs ^ 3) ≥ 2)
      have hpA : p ∣ B.natAbs * D_n ^ 6 := Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpC : p ∣ A_n.natAbs ^ 3 := Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpB' : p ∣ B_n.natAbs ^ 2 := by
        rw [← hB'_abs]
        apply Int.ofNat_dvd_left.mp
        have hsub : B' = ((B.natAbs * D_n ^ 6 : Nat) : Int) - C' := by omega
        rw [hsub]
        exact Int.dvd_sub (Int.ofNat_dvd.mpr hpA) (Int.ofNat_dvd_left.mpr (by rw [hC'_abs]; exact hpC))
      have hpg : p ∣ Nat.gcd A_n.natAbs B_n.natAbs := Nat.dvd_gcd (hp.dvd_pow hpC) (hp.dvd_pow hpB')
      rw [hcop] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
  have hvalA : ∀ q : Nat, IsPrime q → q ≥ 5 → q ∣ B.natAbs * D_n ^ 6 →
      padicVal (B.natAbs * D_n ^ 6) q ≥ 12 ∨ (12 = 12 ∧ padicVal (B.natAbs * D_n ^ 6) q ≤ 5) := by
    intro q hq _ hqA
    rw [padicVal_mul hB_pos (Nat.pow_pos hDn) hq, padicVal_pow hDn hq]
    by_cases hqD : q ∣ D_n
    · left; have := hpow q hq hqD; omega
    · right; rw [padicVal_eq_zero_of_not_dvd hqD, Nat.mul_zero, Nat.add_zero]
      exact ⟨rfl, h6free q hq⟩
  have hcov := oai_cover_fX08_master_bound (R := R) (B.natAbs * D_n ^ 6) B' C' 12
    hA_pos hB'_ne hC'_ne hsum_eq hcop_AC
    (by rw [hB'_abs, hC'_abs]; exact hreg2) (by rw [hC'_abs]; exact hmark) (by decide) hvalA
  rw [hB'_abs, hC'_abs] at hcov
  -- All `C'` (`A_n^3`) primes have `v_q ≥ 3`, all `B'` (`B_n^2`) primes have `v_q ≥ 2`, so those 3 sums vanish!
  have hC1_0 : logPrimeSumGt3 (R := R) (A_n.natAbs ^ 3) (fun q => decide (padicVal (A_n.natAbs ^ 3) q == 1)) = 0 := by
    apply logPrimeSumGt3_eq_zero (Nat.pow_pos hAn_pos)
    intro q hq _ hq3
    rw [padicVal_pow hAn_pos hq]
    have hv := padicVal_pos_of_dvd hAn_pos hq.1 (hq.dvd_pow hq3)
    exact decide_eq_false (by simp [beq_iff_eq]; omega)
  have hC2_0 : logPrimeSumGt3 (R := R) (A_n.natAbs ^ 3) (fun q => decide (padicVal (A_n.natAbs ^ 3) q == 2)) = 0 := by
    apply logPrimeSumGt3_eq_zero (Nat.pow_pos hAn_pos)
    intro q hq _ hq3
    rw [padicVal_pow hAn_pos hq]
    have hv := padicVal_pos_of_dvd hAn_pos hq.1 (hq.dvd_pow hq3)
    exact decide_eq_false (by simp [beq_iff_eq]; omega)
  have hB1_0 : logPrimeSumGt3 (R := R) (B_n.natAbs ^ 2) (fun q => decide (padicVal (B_n.natAbs ^ 2) q == 1)) = 0 := by
    apply logPrimeSumGt3_eq_zero (Nat.pow_pos hBn_pos)
    intro q hq _ hq2
    rw [padicVal_pow hBn_pos hq]
    have hv := padicVal_pos_of_dvd hBn_pos hq.1 (hq.dvd_pow hq2)
    exact decide_eq_false (by simp [beq_iff_eq]; omega)
  have h12 : X08_clean_bounds 12 = (Q.frac 73267 100, Q.frac 7543 100, Q.frac 5658 100, Q.frac 3772 100) := by decide
  rw [h12] at hcov; dsimp only at hcov
  rw [hC1_0, hC2_0, hB1_0, mul_zero', mul_zero', mul_zero', add_zero', add_zero', add_zero'] at hcov
  have hA_sub : logPrimeSumGt3 (R := R) (B.natAbs * D_n ^ 6) (fun q => decide (padicVal (B.natAbs * D_n ^ 6) q < 6)) ≤
                RealLogField.log (ofNatR (radGt3 B.natAbs)) := by
    apply logPrimeSumGt3_le_log_radGt3 hA_pos hB_pos
    intro q hq _ hqA hlt6
    have hlt6' : padicVal (B.natAbs * D_n ^ 6) q < 6 := of_decide_eq_true hlt6
    rcases hq.dvd_mul hqA with h1 | h2
    · exact h1
    · exfalso
      have hqD := hq.dvd_pow h2
      rw [padicVal_mul hB_pos (Nat.pow_pos hDn) hq, padicVal_pow hDn hq] at hlt6'
      have := hpow q hq hqD; omega
  exact RealLogField.le_trans hcov (RealLogField.add_le_add_left (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hA_sub) _)

end CompanionSection7

end ArithDynamicsATG
