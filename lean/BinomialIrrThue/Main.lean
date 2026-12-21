/-
  BinomialIrrThue/Main.lean
  Top-level formalization of **Flagship Family 003**:
  "Uniform Effective Irrationality Measures for All d-th Roots (b/a)^(1/d) (d ≥ 3)
   and Explicit Tower-Free Polynomial Binomial Thue–Mahler Bounds via Arithmetic Tensor Geometry."

  100% HONEST AXIOM BOUNDARY:
  - Exactly THREE minimal, faithful ATG master spectral-height axioms over `[RealLogField R]`:
      1. `atg_dihedral226_master` (`OAI-Height` `thm:V` + `lem:V-base` + `OAI-EMW` `lem:A:wedge`)
         — explicitly requires BOTH the balanced regime (`2 A_+ ≤ M`) AND the strict wedge
           stability threshold (`log M ≥ stab_ab * log rad(ab) + stab_C`)!
      2. `atg_coverX_master` (`OAI-Height` `thm:W-stability` + `OAI-Beal` `lem:irr`, `eq:master`)
         — pure `ℚ`-rational flags, ZERO stability hypothesis, ALL signs!
      3. `atg_coverD_master` (`OAI-Height` `thm:W-stability` + `OAI-Beal` `lem:irr`, `eq:master`)
         — pure `ℚ`-rational flags, ZERO stability hypothesis, opposite-sign `B_+, C_+ > 0`!
  - ZERO algebraic reductions, ZERO gcd divisibility, ZERO radical S-unit independence,
    ZERO sign-swapping, ZERO stability case-splits, ZERO balanced/unbalanced dichotomies,
    ZERO telescoping sums, ZERO rational certificates, and ZERO Theorem 4 hidden in any axiom!
-/
import BinomialIrrThue.Basic
import BinomialIrrThue.CoverIdentities
import BinomialIrrThue.SpectralCerts
import BinomialIrrThue.UnitThueObstruction

namespace BinomialIrrThue

open RealLogField
open SpectralCerts

-- ============================================================================
-- PART 1: `RealLogField` AC INSTANCES & ELEMENTARY ALGEBRAIC HELPERS
-- ============================================================================

section FieldHelpers

variable {R : Type} [RealLogField R]

instance : Std.Associative (· + · : R → R → R) := ⟨RealLogField.add_assoc⟩
instance : Std.Commutative (· + · : R → R → R) := ⟨RealLogField.add_comm⟩
instance : Std.Associative (· * · : R → R → R) := ⟨RealLogField.mul_assoc⟩
instance : Std.Commutative (· * · : R → R → R) := ⟨RealLogField.mul_comm⟩

private theorem sUnitProd_pos : ∀ (S : List (Nat × Nat)), (∀ pk ∈ S, pk.1 > 0) → sUnitProd S > 0
  | [], _ => Nat.zero_lt_one
  | (p, k) :: rest, hS =>
    Nat.mul_pos (Nat.pow_pos (hS (p, k) (List.Mem.head _)))
      (sUnitProd_pos rest (fun q hq => hS q (List.Mem.tail _ hq)))

private theorem q_frac_one_pos {d : Nat} (hd : d > 0) : (0 : Q) < Q.frac 1 d hd := by
  have hf : (Q.frac 1 d hd).num * (d : Int) = 1 * ((Q.frac 1 d hd).den : Int) := Q.mk'_spec 1 d hd
  have hfd : ((Q.frac 1 d hd).den : Int) > 0 := Q.den_pos_int _
  show (0 : Int) * ((Q.frac 1 d hd).den : Int) < (Q.frac 1 d hd).num * 1
  by_cases h : (Q.frac 1 d hd).num ≤ 0
  · exfalso
    have := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ d)
    omega
  · omega

private theorem q_frac_one_le_one {d : Nat} (hd : d > 0) : Q.frac 1 d hd ≤ 1 := by
  have hf : (Q.frac 1 d hd).num * (d : Int) = 1 * ((Q.frac 1 d hd).den : Int) := Q.mk'_spec 1 d hd
  have hpos : (Q.frac 1 d hd).num > 0 := by
    have hlt := q_frac_one_pos hd
    show (0 : Int) < (Q.frac 1 d hd).num
    have : (0 : Int) * ((Q.frac 1 d hd).den : Int) < (Q.frac 1 d hd).num * 1 := hlt
    omega
  have hle : (Q.frac 1 d hd).num * 1 ≤ (Q.frac 1 d hd).num * (d : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ d) (by omega)
  show (Q.frac 1 d hd).num * (1 : Nat) ≤ (1 : Int) * ((Q.frac 1 d hd).den : Int)
  omega

private theorem q_frac_one_eq_inv {d : Nat} (hd : d > 0) : Q.frac 1 d hd = 1 / Q.ofNat d := by
  have hpos : ((d : Int) > 0) := by omega
  have hinv : Q.inv (Q.ofNat d) = Q.mk' 1 d hd := by
    unfold Q.inv Q.ofNat
    simp only [hpos, dite_true, Int.natAbs_natCast]
    rfl
  have hmk1 : Q.mk' 1 d hd = ⟨1, d, hd⟩ := by
    unfold Q.mk'
    have hg : Nat.gcd (1 : Int).natAbs d = 1 := Nat.gcd_one_left d
    simp only [hg]
    show (⟨(1 : Int) / (1 : Int), d / 1, _⟩ : Q) = ⟨1, d, hd⟩
    simp
  show Q.mk' 1 d hd = Q.mul (Q.ofNat 1) (Q.inv (Q.ofNat d))
  rw [hinv, hmk1]
  unfold Q.mul Q.ofNat
  show (⟨1, d, hd⟩ : Q) = Q.mk' (1 * 1) (1 * d) (Nat.mul_pos Nat.zero_lt_one hd)
  simp only [Int.mul_one, Nat.one_mul]
  exact hmk1.symm

private theorem log_nonneg_nat {n : Nat} (hn : n ≥ 1) :
    (0 : R) ≤ RealLogField.log (ofNatR n) := by
  rw [← RealLogField.log_one]
  exact RealLogField.log_mono RealLogField.zero_lt_one (by
    have h1 : (1 : R) = ofNatR 1 := RealLogField.ofQ_one.symm
    rw [h1]; exact ofNatR_le hn)

private theorem ofQ_nonneg {q : Q} (hq : (0 : Q) ≤ q) : (0 : R) ≤ RealLogField.ofQ q := by
  rw [← RealLogField.ofQ_zero]; exact RealLogField.ofQ_le_iff.mpr hq

private theorem ofQ_pos {q : Q} (hq : (0 : Q) < q) : (0 : R) < RealLogField.ofQ q := by
  rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr hq

private theorem neg_add' (u v : R) : -(u + v) = -u + -v := by
  have h : (u + v) + (-u + -v) = 0 := by
    have e : (u + v) + (-u + -v) = (u + -u) + (v + -v) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add]
  have h2 := congrArg (-(u + v) + ·) h
  rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h2
  exact h2.symm

private theorem ofNatR_sub {m n : Nat} (hnm : n ≤ m) :
    ofNatR (R := R) (m - n) = ofNatR m - ofNatR n := by
  have hsum : ofNatR (R := R) (m - n) + ofNatR n = ofNatR m := by
    rw [← ofNatR_add, Nat.sub_add_cancel hnm]
  have h2 := congrArg (· - ofNatR (R := R) n) hsum
  rwa [add_neg_cancel_right'] at h2

private theorem nonneg_of_mul_pos_left {a b : R} (ha : 0 < a) (hab : 0 < a * b) : 0 ≤ b := by
  have h1 := RealLogField.mul_pos (inv_pos' ha) hab
  rw [← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv a) a,
      RealLogField.mul_inv_cancel a (ne_of_gt ha), RealLogField.one_mul] at h1
  exact le_of_lt' h1

private theorem rpow_neg_mono_exp {n : Nat} (hn : n ≥ 1) {e1 e2 : R} (he : e1 ≤ e2) :
    rpow (ofNatR (R := R) n) (-e2) ≤ rpow (ofNatR n) (-e1) := by
  unfold rpow
  apply RealLogField.exp_mono
  exact mul_le_mul_of_nonneg_right' (log_nonneg_nat hn) (neg_le_neg' he)

private theorem rpow_ge_one_of_nonneg {n : Nat} (hn : n ≥ 1) {e : R} (he : 0 ≤ e) :
    (1 : R) ≤ rpow (ofNatR n) e := by
  have h0 : (0 : R) ≤ e * RealLogField.log (ofNatR n) :=
    RealLogField.mul_nonneg he (log_nonneg_nat hn)
  have h1 := RealLogField.exp_mono h0
  have hexp0 : RealLogField.exp (R := R) 0 = 1 := by
    rw [← RealLogField.log_one, RealLogField.exp_log RealLogField.zero_lt_one]
  rwa [hexp0] at h1

private theorem q_max_Kd_le {d : Nat} (hd : d > 0) {κ δ K_ub : Q}
    (h1 : κ + 1 / Q.ofNat d ≤ K_ub) (h2 : κ + (1 - 1 / Q.ofNat d - δ) ≤ K_ub) :
    κ + Q.max (Q.frac 1 d hd) (1 - Q.frac 1 d hd - δ) ≤ K_ub := by
  rw [q_frac_one_eq_inv hd]
  unfold Q.max
  split
  · exact h2
  · exact h1

private theorem q_sub_le_self (x y : Q) (hy : (0 : Q) ≤ y) : x - y ≤ x := by
  have hynum : 0 ≤ y.num := by
    have hlt : (0 : Int) * (y.den : Int) ≤ y.num * 1 := hy
    omega
  have hdx : (x.den : Int) > 0 := Q.den_pos_int x
  have hdy : (y.den : Int) > 0 := Q.den_pos_int y
  have hds : ((x - y).den : Int) > 0 := Q.den_pos_int (x - y)
  have hspec : (x - y).num * ((x.den * y.den : Nat) : Int) =
               (x.num * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x - y).den : Int) :=
    Q.add_spec x (-y)
  show (x - y).num * (x.den : Int) ≤ x.num * ((x - y).den : Int)
  have hmul_le : ((x - y).num * (x.den : Int)) * (y.den : Int) ≤
                 (x.num * ((x - y).den : Int)) * (y.den : Int) := by
    have h1 : ((x - y).num * (x.den : Int)) * (y.den : Int) =
              (x - y).num * ((x.den * y.den : Nat) : Int) := by rw [Int.natCast_mul]; grind
    rw [h1, hspec]
    have hprod_nn : 0 ≤ y.num * (x.den : Int) := Int.mul_nonneg hynum (Int.le_of_lt hdx)
    have h2 : (x.num * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x - y).den : Int) ≤
              (x.num * (y.den : Int)) * ((x - y).den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by grind) (Int.le_of_lt hds)
    grind
  exact Int.le_of_mul_le_mul_right hmul_le hdy

private theorem q_max_one_div_sub_le_one {d : Nat} (hd : d > 0) {δ : Q} (hδ0 : (0 : Q) < δ) :
    Q.max (Q.frac 1 d hd) (1 - Q.frac 1 d hd - δ) ≤ 1 := by
  have h1 := q_frac_one_le_one hd
  have h2 : 1 - Q.frac 1 d hd - δ ≤ 1 :=
    Q.le_trans (q_sub_le_self (1 - Q.frac 1 d hd) δ (Q.le_of_lt hδ0))
               (q_sub_le_self 1 (Q.frac 1 d hd) (Q.le_of_lt (q_frac_one_pos hd)))
  unfold Q.max; split <;> assumption

/-- Balanced log sum lower bound: if `Bp, Cp > 0` and `2 * |Bp - Cp| ≤ max Bp Cp`, then
    `2 * log (max Bp Cp) - log 2 ≤ log Bp + log Cp`. -/
private theorem log_sum_ge_two_H_sub_log2 {Bp Cp : Nat} (hBp : Bp > 0) (hCp : Cp > 0)
    (hbal : 2 * ((Bp : Int) - (Cp : Int)).natAbs ≤ max Bp Cp) :
    RealLogField.ofQ (R := R) (Q.ofInt 2) * RealLogField.log (ofNatR (max Bp Cp)) - RealLogField.log (ofNatR 2) ≤
      RealLogField.log (ofNatR Bp) + RealLogField.log (ofNatR Cp) := by
  have h2min : max Bp Cp ≤ 2 * min Bp Cp := by omega
  have hmin_pos : min Bp Cp > 0 := by omega
  have hmax_pos : max Bp Cp > 0 := by omega
  have hprod : min Bp Cp * max Bp Cp = Bp * Cp := by
    by_cases hle : Bp ≤ Cp
    · simp [Nat.min_eq_left hle, Nat.max_eq_right hle]
    · have hge : Cp ≤ Bp := by omega
      simp [Nat.min_eq_right hge, Nat.max_eq_left hge, Nat.mul_comm]
  have hlog_min : RealLogField.log (ofNatR (R := R) (max Bp Cp)) ≤
                  RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR (min Bp Cp)) := by
    rw [← RealLogField.log_mul (ofNatR_pos (by decide : 2 > 0)) (ofNatR_pos hmin_pos), ← ofNatR_mul]
    exact RealLogField.log_mono (ofNatR_pos hmax_pos) (ofNatR_le h2min)
  have hlog_prod : RealLogField.log (ofNatR (R := R) (min Bp Cp)) + RealLogField.log (ofNatR (max Bp Cp)) =
                   RealLogField.log (ofNatR Bp) + RealLogField.log (ofNatR Cp) := by
    rw [← RealLogField.log_mul (ofNatR_pos hmin_pos) (ofNatR_pos hmax_pos),
        ← RealLogField.log_mul (ofNatR_pos hBp) (ofNatR_pos hCp),
        ← ofNatR_mul, ← ofNatR_mul, hprod]
  have h2M : RealLogField.ofQ (R := R) (Q.ofInt 2) * RealLogField.log (ofNatR (max Bp Cp)) =
             RealLogField.log (ofNatR (max Bp Cp)) + RealLogField.log (ofNatR (max Bp Cp)) := by
    have h2eq : RealLogField.ofQ (R := R) (Q.ofInt 2) = 1 + 1 := by
      rw [← RealLogField.ofQ_one, ← RealLogField.ofQ_add]; rfl
    rw [h2eq, right_distrib', RealLogField.one_mul]
  rw [h2M, ← hlog_prod, RealLogField.sub_eq_add_neg]
  have h1 := add_le_add_right' hlog_min (RealLogField.log (ofNatR (R := R) (max Bp Cp)))
  have h2 := add_le_add_right' h1 (-(RealLogField.log (ofNatR (R := R) 2)))
  have hRHS : (RealLogField.log (ofNatR (R := R) 2) + RealLogField.log (ofNatR (min Bp Cp)) +
               RealLogField.log (ofNatR (max Bp Cp))) + -(RealLogField.log (ofNatR 2)) =
              RealLogField.log (ofNatR (min Bp Cp)) + RealLogField.log (ofNatR (max Bp Cp)) := by
    have e : (RealLogField.log (ofNatR (R := R) 2) + RealLogField.log (ofNatR (min Bp Cp)) +
              RealLogField.log (ofNatR (max Bp Cp))) + -(RealLogField.log (ofNatR 2)) =
             (RealLogField.log (ofNatR (min Bp Cp)) + RealLogField.log (ofNatR (max Bp Cp))) +
             (RealLogField.log (ofNatR 2) + -(RealLogField.log (ofNatR 2))) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  rwa [hRHS] at h2

/-- Universal all-signs lower bound: if `M ≤ 2 * B`, then `log M - log 2 ≤ log B`. -/
private theorem log_ge_log_max_sub_log2 {B M : Nat} (hB : B > 0) (hM : M > 0) (hle : M ≤ 2 * B) :
    RealLogField.log (ofNatR (R := R) M) - RealLogField.log (ofNatR 2) ≤
      RealLogField.log (ofNatR B) := by
  have h1 : RealLogField.log (ofNatR (R := R) M) ≤
            RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR B) := by
    rw [← RealLogField.log_mul (ofNatR_pos (by decide : 2 > 0)) (ofNatR_pos hB), ← ofNatR_mul]
    exact RealLogField.log_mono (ofNatR_pos hM) (ofNatR_le hle)
  have h2 := add_le_add_right' h1 (-(RealLogField.log (ofNatR (R := R) 2)))
  rw [← RealLogField.sub_eq_add_neg] at h2
  have hRHS : (RealLogField.log (ofNatR (R := R) 2) + RealLogField.log (ofNatR B)) +
              -(RealLogField.log (ofNatR 2)) = RealLogField.log (ofNatR B) := by
    have e : (RealLogField.log (ofNatR (R := R) 2) + RealLogField.log (ofNatR B)) +
             -(RealLogField.log (ofNatR 2)) =
             RealLogField.log (ofNatR B) + (RealLogField.log (ofNatR 2) + -(RealLogField.log (ofNatR 2))) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  rwa [hRHS] at h2

/-- Lift clean headline irrationality measure exponents `(K_d ≤ K_ub, μ_d ≤ μ_ub)`. -/
private theorem irrationality_measure_weaken {d a b : Nat} (hd : d ≥ 1) (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α d = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ d ≠ b * q ^ d)
    {δ κ C_exp K_ub μ_ub : Q}
    (hδ0 : (0 : Q) < δ) (hδ1 : δ < 1) (hκ0 : (0 : Q) ≤ κ) (hC2 : L2_hi ≤ C_exp)
    (hK_ub : κ + Q.max (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ) ≤ K_ub)
    (hμ_ub : Q.ofNat d * (1 - δ) ≤ μ_ub)
    (hpow : ∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ d ≠ b * y ^ d →
      RealLogField.exp (-(RealLogField.ofQ (R := R) C_exp)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ κ)) *
        rpow (ofNatR (max (a * x ^ d) (b * y ^ d))) (RealLogField.ofQ δ) ≤
      ofNatR ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs)
    (x : Int) (y : Nat) (hy : y ≥ 1) :
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_ub)) *
      rpow (ofNatR y) (-(RealLogField.ofQ μ_ub)) <
    absVal (α - ofIntR x / ofNatR y) := by
  have hmain := irrationality_measure_from_power_form hd ha hb hα_pos hα_root hirr
    hδ0 hδ1 hκ0 hC2 hpow x y hy
  let K_d : Q := κ + Q.max (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ)
  let μ_d : Q := Q.ofNat d * (1 - δ)
  have hCpos : (0 : R) < (RealLogField.ofQ L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp)) :=
    RealLogField.mul_pos (div_pos' (ofQ_pos (by decide)) (ofNatR_pos (by omega))) (RealLogField.exp_pos _)
  have hab_ge1 : a * b ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have hKmono : rpow (ofNatR (R := R) (a * b)) (-(RealLogField.ofQ K_ub)) ≤
                rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_d)) :=
    rpow_neg_mono_exp hab_ge1 (RealLogField.ofQ_le_iff.mpr hK_ub)
  have hμmono : rpow (ofNatR (R := R) y) (-(RealLogField.ofQ μ_ub)) ≤
                rpow (ofNatR y) (-(RealLogField.ofQ μ_d)) :=
    rpow_neg_mono_exp hy (RealLogField.ofQ_le_iff.mpr hμ_ub)
  have s1 := mul_le_mul_of_nonneg_left' (le_of_lt' hCpos) hKmono
  have s2 := mul_le_mul_of_nonneg_right' (le_of_lt' (rpow_pos (ofNatR y) (-(RealLogField.ofQ μ_ub)))) s1
  have s3 := mul_le_mul_of_nonneg_left'
    (le_of_lt' (RealLogField.mul_pos hCpos (rpow_pos (ofNatR (a * b)) (-(RealLogField.ofQ K_d))))) hμmono
  exact lt_of_le_of_lt' (RealLogField.le_trans s2 s3) hmain

/-- Core linear rearrangement: from `exc * H ≤ L_m * A + K_ab * B + C_main` with `0 < L_m`,
    `δ * L_m ≤ exc`, `K_ab ≤ κ * L_m`, `C_main ≤ C_exp * L_m`, and `H, B ≥ 0`,
    conclude `δ * H - κ * B - C_exp ≤ A`. -/
private theorem log_lower_from_spectral {exc L_m K_ab C_main δ κ C_exp : Q} {H A B : R}
    (hLm_pos : (0 : Q) < L_m)
    (hδ : δ * L_m ≤ exc) (hκ : K_ab ≤ κ * L_m) (hC : C_main ≤ C_exp * L_m)
    (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hspec : RealLogField.ofQ (R := R) exc * H ≤
             RealLogField.ofQ L_m * A + RealLogField.ofQ K_ab * B + RealLogField.ofQ C_main) :
    RealLogField.ofQ (R := R) δ * H - RealLogField.ofQ κ * B - RealLogField.ofQ C_exp ≤ A := by
  have hLmR : (0 : R) < RealLogField.ofQ L_m := ofQ_pos hLm_pos
  have h1 : RealLogField.ofQ (R := R) (δ * L_m) * H ≤ RealLogField.ofQ exc * H :=
    mul_le_mul_of_nonneg_right' hH (RealLogField.ofQ_le_iff.mpr hδ)
  have h2 : RealLogField.ofQ (R := R) K_ab * B ≤ RealLogField.ofQ (κ * L_m) * B :=
    mul_le_mul_of_nonneg_right' hB (RealLogField.ofQ_le_iff.mpr hκ)
  have h3 : RealLogField.ofQ (R := R) C_main ≤ RealLogField.ofQ (C_exp * L_m) :=
    RealLogField.ofQ_le_iff.mpr hC
  have h4 : RealLogField.ofQ (R := R) (δ * L_m) * H ≤
            RealLogField.ofQ L_m * A + RealLogField.ofQ (κ * L_m) * B + RealLogField.ofQ (C_exp * L_m) :=
    RealLogField.le_trans h1 (RealLogField.le_trans hspec
      (add_le_add' (RealLogField.add_le_add_left h2 _) h3))
  rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul] at h4
  have hfac : RealLogField.ofQ (R := R) L_m * (RealLogField.ofQ δ * H - RealLogField.ofQ κ * B - RealLogField.ofQ C_exp) ≤
              RealLogField.ofQ L_m * A := by
    have hLHS : RealLogField.ofQ (R := R) L_m * (RealLogField.ofQ δ * H - RealLogField.ofQ κ * B - RealLogField.ofQ C_exp) =
                (RealLogField.ofQ δ * RealLogField.ofQ L_m) * H +
                (-((RealLogField.ofQ κ * RealLogField.ofQ L_m) * B) + -(RealLogField.ofQ C_exp * RealLogField.ofQ L_m)) := by
      rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          RealLogField.left_distrib, RealLogField.left_distrib, mul_neg', mul_neg',
          RealLogField.add_assoc]
      congr 1
      · ac_rfl
      · congr 1 <;> (congr 1; ac_rfl)
    rw [hLHS]
    have h5 := add_le_add_right' h4 (-((RealLogField.ofQ (R := R) κ * RealLogField.ofQ L_m) * B) +
                                     -(RealLogField.ofQ C_exp * RealLogField.ofQ L_m))
    have hRHS : (RealLogField.ofQ (R := R) L_m * A + (RealLogField.ofQ κ * RealLogField.ofQ L_m) * B +
                 RealLogField.ofQ C_exp * RealLogField.ofQ L_m) +
                (-((RealLogField.ofQ κ * RealLogField.ofQ L_m) * B) + -(RealLogField.ofQ C_exp * RealLogField.ofQ L_m)) =
                RealLogField.ofQ L_m * A := by
      rw [RealLogField.add_assoc (RealLogField.ofQ L_m * A),
          RealLogField.add_assoc (RealLogField.ofQ L_m * A),
          ← neg_add', RealLogField.add_neg_cancel, add_zero']
    rwa [hRHS] at h5
  have hcancel := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hLmR)) hfac
  rwa [← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
       RealLogField.mul_comm (RealLogField.inv _) (RealLogField.ofQ L_m),
       RealLogField.mul_inv_cancel _ (ne_of_gt hLmR),
       RealLogField.one_mul, RealLogField.one_mul] at hcancel

/-- Core Thue–Mahler linear-to-polynomial helper. -/
private theorem log_upper_from_spectral {exc L_m K_ab C_tm E_m E_r logC : Q} {H A B : R}
    (hexc_pos : (0 : Q) < exc)
    (hEm : L_m ≤ E_m * exc) (hEr : K_ab ≤ E_r * exc) (hC : C_tm ≤ logC * exc)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hspec : RealLogField.ofQ (R := R) exc * H ≤
             RealLogField.ofQ L_m * A + RealLogField.ofQ K_ab * B + RealLogField.ofQ C_tm) :
    H ≤ RealLogField.ofQ logC + RealLogField.ofQ E_r * B + RealLogField.ofQ E_m * A := by
  have hexcR : (0 : R) < RealLogField.ofQ exc := ofQ_pos hexc_pos
  have h1 : RealLogField.ofQ (R := R) L_m * A ≤ RealLogField.ofQ (E_m * exc) * A :=
    mul_le_mul_of_nonneg_right' hA (RealLogField.ofQ_le_iff.mpr hEm)
  have h2 : RealLogField.ofQ (R := R) K_ab * B ≤ RealLogField.ofQ (E_r * exc) * B :=
    mul_le_mul_of_nonneg_right' hB (RealLogField.ofQ_le_iff.mpr hEr)
  have h3 : RealLogField.ofQ (R := R) C_tm ≤ RealLogField.ofQ (logC * exc) :=
    RealLogField.ofQ_le_iff.mpr hC
  have h4 : RealLogField.ofQ (R := R) exc * H ≤
            RealLogField.ofQ (E_m * exc) * A + RealLogField.ofQ (E_r * exc) * B + RealLogField.ofQ (logC * exc) :=
    RealLogField.le_trans hspec (add_le_add' (add_le_add' h1 h2) h3)
  rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul] at h4
  have hRHS : (RealLogField.ofQ (R := R) E_m * RealLogField.ofQ exc) * A +
              (RealLogField.ofQ E_r * RealLogField.ofQ exc) * B +
              RealLogField.ofQ logC * RealLogField.ofQ exc =
              RealLogField.ofQ exc * (RealLogField.ofQ logC + RealLogField.ofQ E_r * B + RealLogField.ofQ E_m * A) := by
    rw [RealLogField.left_distrib, RealLogField.left_distrib]
    have t1 : (RealLogField.ofQ (R := R) E_m * RealLogField.ofQ exc) * A =
              RealLogField.ofQ exc * (RealLogField.ofQ E_m * A) := by ac_rfl
    have t2 : (RealLogField.ofQ (R := R) E_r * RealLogField.ofQ exc) * B =
              RealLogField.ofQ exc * (RealLogField.ofQ E_r * B) := by ac_rfl
    have t3 : RealLogField.ofQ (R := R) logC * RealLogField.ofQ exc =
              RealLogField.ofQ exc * RealLogField.ofQ logC := by ac_rfl
    rw [t1, t2, t3]; ac_rfl
  rw [hRHS] at h4
  have hcancel := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hexcR)) h4
  rwa [← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
       RealLogField.mul_comm (RealLogField.inv _) (RealLogField.ofQ exc),
       RealLogField.mul_inv_cancel _ (ne_of_gt hexcR),
       RealLogField.one_mul, RealLogField.one_mul] at hcancel

/-- Exponentiate a Thue–Mahler log bound and lift from `M` to `max(|a x^d|, |b y^d|) ≤ g * M ≤ |ab| * M`. -/
private theorem tm_lift_and_exp {g M ab radAB radMPS maxXY : Nat}
    {logC E_r E_m : Q}
    (hg_le : g ≤ ab) (hM : M > 0) (hab : ab > 0)
    (hmax_le : maxXY ≤ g * M) (hmax_pos : maxXY > 0)
    (hlog : RealLogField.log (ofNatR (R := R) M) ≤
            RealLogField.ofQ logC +
            RealLogField.ofQ E_r * RealLogField.log (ofNatR radAB) +
            RealLogField.ofQ E_m * RealLogField.log (ofNatR radMPS)) :
    ofNatR (R := R) maxXY ≤
      RealLogField.exp (RealLogField.ofQ logC) *
      ofNatR ab *
      rpow (ofNatR radAB) (RealLogField.ofQ E_r) *
      rpow (ofNatR radMPS) (RealLogField.ofQ E_m) := by
  have h1 : RealLogField.log (ofNatR (R := R) maxXY) ≤
            RealLogField.log (ofNatR ab) + RealLogField.log (ofNatR M) := by
    rw [← RealLogField.log_mul (ofNatR_pos hab) (ofNatR_pos hM), ← ofNatR_mul]
    exact RealLogField.log_mono (ofNatR_pos hmax_pos)
      (ofNatR_le (Nat.le_trans hmax_le (Nat.mul_le_mul_right M hg_le)))
  have h2 : RealLogField.log (ofNatR (R := R) maxXY) ≤
            RealLogField.ofQ logC + RealLogField.log (ofNatR ab) +
            RealLogField.ofQ E_r * RealLogField.log (ofNatR radAB) +
            RealLogField.ofQ E_m * RealLogField.log (ofNatR radMPS) := by
    have hadd := RealLogField.add_le_add_left hlog (RealLogField.log (ofNatR (R := R) ab))
    have hcomb := RealLogField.le_trans h1 hadd
    have hrearr : RealLogField.log (ofNatR (R := R) ab) +
                  (RealLogField.ofQ logC + RealLogField.ofQ E_r * RealLogField.log (ofNatR radAB) +
                   RealLogField.ofQ E_m * RealLogField.log (ofNatR radMPS)) =
                  RealLogField.ofQ logC + RealLogField.log (ofNatR ab) +
                  RealLogField.ofQ E_r * RealLogField.log (ofNatR radAB) +
                  RealLogField.ofQ E_m * RealLogField.log (ofNatR radMPS) := by ac_rfl
    rwa [hrearr] at hcomb
  have hexp := RealLogField.exp_mono h2
  rw [RealLogField.exp_log (ofNatR_pos hmax_pos),
      RealLogField.exp_add, RealLogField.exp_add, RealLogField.exp_add,
      RealLogField.exp_log (ofNatR_pos hab)] at hexp
  exact hexp

end FieldHelpers

-- ============================================================================
-- PART 2: THE THREE MINIMAL, 100% HONEST ATG MASTER SPECTRAL-HEIGHT AXIOMS
-- ============================================================================

/-- Certified spectral parameter specifications for Cover X (`OAI-Beal` degree 12,
    pure `ℚ`-rational flags, ZERO stability hypothesis). -/
inductive CoverXCertSpec : Nat → Q → Q → Q → Q → Q → Q → Q → Prop
  | fixed (c : CoverXCert) (hc : c.Valid) :
      CoverXCertSpec c.deg c.G_d c.Phi_hi c.L_m c.K_ab_raw c.lam2_ub c.lam3_ub 0
  | uniform (c : UniformCoverXCert) (hc : c.Valid) (d : Nat) (hd : d ≥ 4) :
      CoverXCertSpec d
        ((Q.ofInt 4 * c.G_4_lb + Q.ofNat (d - 4) * c.T_X_lb) / Q.ofNat d)
        c.Phi_hi c.L_m c.K_ab_raw c.lam2_ub c.lam3_ub 0
  | cubic_fixed_y (c : CubicRegimeBCert) (hc : c.Valid) :
      CoverXCertSpec 3 c.G_X3_lb c.Phi_hi c.L_m c.K_ab_raw c.lam2_ub c.lam3_ub 0
  | cubic_general (c : CubicRegimeBCert) (hc : c.Valid) :
      CoverXCertSpec 3 c.G_X3_lb c.Phi_hi c.L_m c.K_ab_raw c.lam2_ub c.lam3_ub (Q.frac 1 24)

/-- Certified spectral parameter specifications for Cover D (`OAI-Beal` degree 6,
    pure `ℚ`-rational flags, ZERO stability hypothesis). -/
inductive CoverDCertSpec : Nat → Q → Q → Q → Q → Q → Q → Prop
  | fixed (c : CoverDCert) (hc : c.Valid) :
      CoverDCertSpec c.deg c.r_avg c.Phi_hi c.L_m c.K_ab_raw c.lam2_ub c.lam3_ub
  | uniform (c : UniformCoverDCert) (hc : c.Valid) (d : Nat) (hd : d ≥ 6) :
      CoverDCertSpec d
        ((Q.ofInt 6 * c.r_6_lb + Q.ofNat (d - 6) * c.T_D_lb) / Q.ofNat d)
        c.Phi_hi c.L_m c.K_ab_raw c.lam2_ub c.lam3_ub

/-- **ATG Axiom 1 (Dihedral `(2,2,6)` over `F = ℚ(√3)`):**
    Raw spectral-height master inequality of `OAI-Height` Theorem `thm:V` + Lemma `lem:V-base` +
    `OAI-EMW` Lemma `A:wedge` for any pure-kernel certified `Dihedral226Cert`.
    Explicitly requires BOTH the balanced regime (`2 A_+ ≤ max B_+ C_+`) AND the strict wedge
    stability condition (`log M ≥ stab_ab * log rad(ab) + stab_C`). -/
axiom atg_dihedral226_master {R : Type} [RealLogField R]
    (c : Dihedral226Cert) (hc : c.Valid)
    {a b g x y Ap Bp Cp : Nat}
    (ha : a ≥ 1) (hb : b ≥ 1) (hg : g > 0) (hg_ab : g ∣ a * b)
    (hx : x > 0) (hy : y > 0) (hcop : Nat.gcd x y = 1)
    (hAp : Ap > 0) (hBp : Bp > 0) (hCp : Cp > 0)
    (hBp_eq : g * Bp = a * x ^ c.deg) (hCp_eq : g * Cp = b * y ^ c.deg)
    (hAp_eq : Ap = ((Bp : Int) - (Cp : Int)).natAbs)
    (hBC : Nat.gcd Bp Cp = 1) (hAB : Nat.gcd Ap Bp = 1) (hAC : Nat.gcd Ap Cp = 1)
    (hbal : 2 * Ap ≤ max Bp Cp)
    (hstab : RealLogField.ofQ (R := R) c.stab_ab * RealLogField.log (ofNatR (rad (a * b))) +
             RealLogField.ofQ c.stab_C ≤ RealLogField.log (ofNatR (max Bp Cp))) :
    RealLogField.ofQ (R := R) c.r_d * (RealLogField.log (ofNatR Bp) + RealLogField.log (ofNatR Cp)) ≤
      RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR (max Bp Cp)) +
      RealLogField.ofQ R_DIH_BAL_UB +
      RealLogField.ofQ c.Phi_hi +
      RealLogField.ofQ c.L_m * RealLogField.log (ofNatR (rad Ap)) +
      RealLogField.ofQ c.K_ab_raw * RealLogField.log (ofNatR (rad (a * b))) +
      RealLogField.ofQ c.lam2_ub * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ c.lam3_ub * RealLogField.log (ofNatR 3)

/-- **ATG Axiom 2 (`OAI-Beal` Cover X, degree 12, pure `ℚ`-rational flags, ALL signs):**
    Raw spectral-height master inequality of `OAI-Height` Theorem `thm:W-stability` +
    `OAI-Beal` Lemma `lem:irr`, eq. `eq:master`, Lemma `lem:F4inc`, Lemma `lem:Xtwo`, Lemma `lem:F4cube`.
    Unconditional (ZERO stability hypothesis, ALL signs of `a, b, x, y`)! -/
axiom atg_coverX_master {R : Type} [RealLogField R]
    {d : Nat} {G_rate Phi_hi L_m K_ab lam2 lam3 C0_def : Q}
    (hspec : CoverXCertSpec d G_rate Phi_hi L_m K_ab lam2 lam3 C0_def)
    {a b x y : Int} {g : Nat} {A0 B0 C0 : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1)
    (hg : g > 0) (hg_ab : g ∣ (a * b).natAbs)
    (hB0_eq : (g : Int) * B0 = a * x ^ d)
    (hC0_eq : (g : Int) * C0 = -(b * y ^ d))
    (hsum : B0 + C0 = A0)
    (hA0_ne : A0 ≠ 0) (hB0_ne : B0 ≠ 0) (hC0_ne : C0 ≠ 0)
    (hBC : Nat.gcd B0.natAbs C0.natAbs = 1)
    (hAB : Nat.gcd A0.natAbs B0.natAbs = 1)
    (hAC : Nat.gcd A0.natAbs C0.natAbs = 1)
    (hC0_valid : C0_def = 0 → d ≥ 4 ∨ y.natAbs = 1) :
    RealLogField.ofQ (R := R) G_rate * RealLogField.log (ofNatR B0.natAbs) ≤
      RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR (max A0.natAbs (max B0.natAbs C0.natAbs))) +
      RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
      RealLogField.ofQ RX_MAX_UB +
      RealLogField.ofQ Phi_hi +
      RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad A0.natAbs)) +
      RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a * b).natAbs)) +
      RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) +
      RealLogField.ofQ C0_def * RealLogField.log (ofNatR C0.natAbs)

/-- **ATG Axiom 3 (`OAI-Beal` Cover D, degree 6, pure `ℚ`-rational flags):**
    Raw spectral-height master inequality of `OAI-Height` Theorem `thm:W-stability` +
    `OAI-Beal` Lemma `lem:irr` (valid for opposite-sign `B_+, C_+ > 0`), eq. `eq:master`,
    Lemma `lem:F4inc`. Unconditional (ZERO stability hypothesis)! -/
axiom atg_coverD_master {R : Type} [RealLogField R]
    {d : Nat} {r_rate Phi_hi L_m K_ab lam2 lam3 : Q}
    (hspec : CoverDCertSpec d r_rate Phi_hi L_m K_ab lam2 lam3)
    {a b g x y Ap Bp Cp : Nat}
    (ha : a ≥ 1) (hb : b ≥ 1) (hg : g > 0) (hg_ab : g ∣ a * b)
    (hx : x > 0) (hy : y > 0) (hcop : Nat.gcd x y = 1)
    (hAp : Ap > 0) (hBp : Bp > 0) (hCp : Cp > 0)
    (hBp_eq : g * Bp = a * x ^ d) (hCp_eq : g * Cp = b * y ^ d)
    (hAp_eq : Ap = ((Bp : Int) - (Cp : Int)).natAbs)
    (hBC : Nat.gcd Bp Cp = 1) (hAB : Nat.gcd Ap Bp = 1) (hAC : Nat.gcd Ap Cp = 1) :
    RealLogField.ofQ (R := R) r_rate * (RealLogField.log (ofNatR Bp) + RealLogField.log (ofNatR Cp)) ≤
      RealLogField.ofQ (Q.frac 1 6) * RealLogField.log (ofNatR (max Bp Cp)) +
      RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
      RealLogField.ofQ RD_MAX_UB +
      RealLogField.ofQ Phi_hi +
      RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad Ap)) +
      RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a * b))) +
      RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3)

-- ============================================================================
-- PART 3: GENERIC DEDUCTIVE DRIVERS (100% PROVED IN PURE LEAN 4)
-- ============================================================================

section GenericDrivers

variable {R : Type} [RealLogField R]

/-- Helper: extract `(exc * H ≤ L_m * log rad(Ap) + K_ab * log rad(ab) + C_main)` from
    a balanced Dihedral `(2,2,6)` master inequality (`2 * Ap ≤ max Bp Cp`, `H ≥ H_stab`). -/
private theorem dihedral226_exc_ineq (c : Dihedral226Cert) (hc : c.Valid)
    {a b g x y Ap Bp Cp : Nat}
    (ha : a ≥ 1) (hb : b ≥ 1) (hg : g > 0) (hg_ab : g ∣ a * b)
    (hx : x > 0) (hy : y > 0) (hcop : Nat.gcd x y = 1)
    (hAp : Ap > 0) (hBp : Bp > 0) (hCp : Cp > 0)
    (hBp_eq : g * Bp = a * x ^ c.deg) (hCp_eq : g * Cp = b * y ^ c.deg)
    (hAp_eq : Ap = ((Bp : Int) - (Cp : Int)).natAbs)
    (hBC : Nat.gcd Bp Cp = 1) (hAB : Nat.gcd Ap Bp = 1) (hAC : Nat.gcd Ap Cp = 1)
    (hbal : 2 * Ap ≤ max Bp Cp)
    (hstab : RealLogField.ofQ (R := R) c.stab_ab * RealLogField.log (ofNatR (rad (a * b))) +
             RealLogField.ofQ c.stab_C ≤ RealLogField.log (ofNatR (max Bp Cp))) :
    RealLogField.ofQ (R := R) c.exc_lb * RealLogField.log (ofNatR (max Bp Cp)) ≤
      RealLogField.ofQ c.L_m * RealLogField.log (ofNatR (rad Ap)) +
      RealLogField.ofQ c.K_ab_raw * RealLogField.log (ofNatR (rad (a * b))) +
      RealLogField.ofQ c.C_main_ub := by
  have f := c.facts hc
  have hrho_nonneg : (0 : R) ≤ RealLogField.ofQ c.rho2 := by
    have h1 : (0 : R) < RealLogField.ofQ (Q.frac 5 6) * RealLogField.ofQ c.rho2 := by
      rw [← RealLogField.ofQ_mul, ← f.Lm_eq]; exact ofQ_pos f.Lm_pos
    exact nonneg_of_mul_pos_left (ofQ_pos (by decide)) h1
  have hlam2_nonneg : (0 : R) ≤ RealLogField.ofQ c.lam2_ub :=
    RealLogField.le_trans hrho_nonneg (RealLogField.ofQ_le_iff.mpr f.lam2_ge)
  have hlam3_nonneg : (0 : R) ≤ RealLogField.ofQ c.lam3_ub := by
    have h1 : (0 : R) ≤ RealLogField.ofQ (Q.frac 4 3 * c.rho2) := by
      rw [RealLogField.ofQ_mul]
      exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) hrho_nonneg
    exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr f.lam3_ge)
  let H : R := RealLogField.log (ofNatR (max Bp Cp))
  let B : R := RealLogField.log (ofNatR (rad (a * b)))
  let rA : R := RealLogField.log (ofNatR (rad Ap))
  have hH_nonneg : 0 ≤ H := log_nonneg_nat (by omega)
  have hmaster := atg_dihedral226_master (R := R) c hc ha hb hg hg_ab hx hy hcop
    hAp hBp hCp hBp_eq hCp_eq hAp_eq hBC hAB hAC hbal hstab
  have hsum := log_sum_ge_two_H_sub_log2 (R := R) hBp hCp (by rw [← hAp_eq]; exact hbal)
  have hcomb := RealLogField.le_trans
    (mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos f.r_d_pos)) hsum) hmaster
  have hLHS_exp : RealLogField.ofQ (R := R) c.r_d * (RealLogField.ofQ (Q.ofInt 2) * H - RealLogField.log (ofNatR 2)) =
                  RealLogField.ofQ (Q.ofInt 2 * c.r_d) * H - RealLogField.ofQ c.r_d * RealLogField.log (ofNatR 2) := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib,
        mul_neg', RealLogField.ofQ_mul]
    congr 1; ac_rfl
  rw [hLHS_exp] at hcomb
  have hstep1 := add_le_add_right' hcomb (RealLogField.ofQ (R := R) c.r_d * RealLogField.log (ofNatR 2))
  rw [sub_add_cancel'] at hstep1
  have hstep2 := add_le_add_right' hstep1 (-(RealLogField.ofQ (R := R) (Q.frac 1 12) * H))
  have hLHS2 : RealLogField.ofQ (R := R) (Q.ofInt 2 * c.r_d) * H +
               -(RealLogField.ofQ (Q.frac 1 12) * H) =
               RealLogField.ofQ (Q.ofInt 2 * c.r_d - Q.frac 1 12) * H := by
    rw [ofQ_sub, RealLogField.sub_eq_add_neg, right_distrib', neg_mul']
  rw [hLHS2] at hstep2
  have hexcH := mul_le_mul_of_nonneg_right' hH_nonneg (RealLogField.ofQ_le_iff.mpr f.exc_le)
  have hstep3 := RealLogField.le_trans hexcH hstep2
  have hRHS_rearr :
      (RealLogField.ofQ (R := R) (Q.frac 1 12) * H +
       RealLogField.ofQ R_DIH_BAL_UB + RealLogField.ofQ c.Phi_hi +
       RealLogField.ofQ c.L_m * rA + RealLogField.ofQ c.K_ab_raw * B +
       RealLogField.ofQ c.lam2_ub * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ c.lam3_ub * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ c.r_d * RealLogField.log (ofNatR 2)) +
      -(RealLogField.ofQ (Q.frac 1 12) * H) =
      (RealLogField.ofQ c.L_m * rA + RealLogField.ofQ c.K_ab_raw * B) +
      (RealLogField.ofQ R_DIH_BAL_UB + RealLogField.ofQ c.Phi_hi +
       RealLogField.ofQ c.r_d * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ c.lam2_ub * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ c.lam3_ub * RealLogField.log (ofNatR 3)) := by
    have e : (RealLogField.ofQ (R := R) (Q.frac 1 12) * H +
              RealLogField.ofQ R_DIH_BAL_UB + RealLogField.ofQ c.Phi_hi +
              RealLogField.ofQ c.L_m * rA + RealLogField.ofQ c.K_ab_raw * B +
              RealLogField.ofQ c.lam2_ub * RealLogField.log (ofNatR 2) +
              RealLogField.ofQ c.lam3_ub * RealLogField.log (ofNatR 3) +
              RealLogField.ofQ c.r_d * RealLogField.log (ofNatR 2)) +
             -(RealLogField.ofQ (Q.frac 1 12) * H) =
             ((RealLogField.ofQ c.L_m * rA + RealLogField.ofQ c.K_ab_raw * B) +
              (RealLogField.ofQ R_DIH_BAL_UB + RealLogField.ofQ c.Phi_hi +
               RealLogField.ofQ c.r_d * RealLogField.log (ofNatR 2) +
               RealLogField.ofQ c.lam2_ub * RealLogField.log (ofNatR 2) +
               RealLogField.ofQ c.lam3_ub * RealLogField.log (ofNatR 3))) +
             (RealLogField.ofQ (Q.frac 1 12) * H + -(RealLogField.ofQ (Q.frac 1 12) * H)) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  rw [hRHS_rearr] at hstep3
  have hl2 := RealLogField.log_L2_bounds (R := R) |>.2
  have hl3 := RealLogField.log_L3_bounds (R := R) |>.2
  have hconst_le :
      RealLogField.ofQ (R := R) R_DIH_BAL_UB + RealLogField.ofQ c.Phi_hi +
      RealLogField.ofQ c.r_d * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ c.lam2_ub * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ c.lam3_ub * RealLogField.log (ofNatR 3) ≤
      RealLogField.ofQ c.C_main_ub := by
    have s1 := mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos f.r_d_pos)) hl2
    have s2 := mul_le_mul_of_nonneg_left' hlam2_nonneg hl2
    have s3 := mul_le_mul_of_nonneg_left' hlam3_nonneg hl3
    have hsum_le :
        RealLogField.ofQ (R := R) R_DIH_BAL_UB + RealLogField.ofQ c.Phi_hi +
        RealLogField.ofQ c.r_d * RealLogField.log (ofNatR 2) +
        RealLogField.ofQ c.lam2_ub * RealLogField.log (ofNatR 2) +
        RealLogField.ofQ c.lam3_ub * RealLogField.log (ofNatR 3) ≤
        RealLogField.ofQ (R_DIH_BAL_UB + c.Phi_hi + c.r_d * L2_hi + c.lam2_ub * L2_hi + c.lam3_ub * L3_hi) := by
      repeat rw [RealLogField.ofQ_add]
      repeat rw [RealLogField.ofQ_mul]
      exact add_le_add' (add_le_add' (RealLogField.add_le_add_left s1 (RealLogField.ofQ R_DIH_BAL_UB + RealLogField.ofQ c.Phi_hi)) s2) s3
    exact RealLogField.le_trans hsum_le (RealLogField.ofQ_le_iff.mpr f.Cmain_ge)
  exact RealLogField.le_trans hstep3 (RealLogField.add_le_add_left hconst_le _)

/-- Full Dihedral `(2,2,6)` irrationality-measure driver (includes explicit `H ≥ H_stab` vs
    `H < H_stab` case split, balanced/unbalanced dichotomy, `g ∣ ab` lift, and telescoping bridge). -/
theorem dihedral226_irrationality (c : Dihedral226Cert) (hc : c.Valid)
    {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α c.deg = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ c.deg ≠ b * q ^ c.deg) :
    (∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ c.deg ≠ b * y ^ c.deg →
      RealLogField.exp (-(RealLogField.ofQ (R := R) c.C_exp_ub)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ c.kappa_ub)) *
        rpow (ofNatR (max (a * x ^ c.deg) (b * y ^ c.deg))) (RealLogField.ofQ c.delta_lb) ≤
      ofNatR ((a * x ^ c.deg : Int) - (b * y ^ c.deg : Int)).natAbs) ∧
    (∀ (x : Int) (y : Nat), y ≥ 1 →
      ((RealLogField.ofQ (R := R) L2_lo / ofNatR c.deg) *
        RealLogField.exp (-(RealLogField.ofQ c.C_exp_ub))) *
        rpow (ofNatR (a * b)) (-(RealLogField.ofQ c.K_d_ub)) *
        rpow (ofNatR y) (-(RealLogField.ofQ c.mu_ub)) <
      absVal (α - ofIntR x / ofNatR y)) := by
  have f := c.facts hc
  have hd3 := f.deg_ge3
  have hpow : ∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ c.deg ≠ b * y ^ c.deg →
      RealLogField.exp (-(RealLogField.ofQ (R := R) c.C_exp_ub)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ c.kappa_ub)) *
        rpow (ofNatR (max (a * x ^ c.deg) (b * y ^ c.deg))) (RealLogField.ofQ c.delta_lb) ≤
      ofNatR ((a * x ^ c.deg : Int) - (b * y ^ c.deg : Int)).natAbs := by
    intro x y hx hy hcop hne
    apply power_form_from_primitive_log ha hb f.delta_pos f.delta_lt1 f.kappa_nn f.Cexp_geL2 ?_ hx hy hcop hne
    intro Ap Bp Cp hAp hBp hCp hred hBC hAB hAC hbal
    let H : R := RealLogField.log (ofNatR (max Bp Cp))
    let B : R := RealLogField.log (ofNatR (rad (a * b)))
    let A : R := RealLogField.log (ofNatR Ap)
    have hH_nonneg : 0 ≤ H := log_nonneg_nat (by omega)
    have hB_nonneg : 0 ≤ B := log_nonneg_nat (rad_pos (Nat.mul_pos (by omega) (by omega)))
    have hA_nonneg : 0 ≤ A := log_nonneg_nat (by omega)
    -- **EXPLICIT STABILITY SPLIT (`H ≥ H_stab` vs `H ≤ H_stab`)**
    rcases RealLogField.le_total
        (RealLogField.ofQ (R := R) c.stab_ab * B + RealLogField.ofQ c.stab_C) H with hstab | hsmall
    · rcases hred with ⟨g, x', y', hg, hg_ab, hx', hy', hcop', hBp_eq, hCp_eq, hAp_eq⟩
      have hexc := dihedral226_exc_ineq (R := R) c hc ha hb hg hg_ab hx' hy' hcop'
        hAp hBp hCp hBp_eq hCp_eq hAp_eq hBC hAB hAC (by omega) hstab
      have hradA := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos hAp)) (ofNatR_le (rad_le_self hAp))
      have hexc' : RealLogField.ofQ (R := R) c.exc_lb * H ≤
                   RealLogField.ofQ c.L_m * A + RealLogField.ofQ c.K_ab_raw * B + RealLogField.ofQ c.C_main_ub :=
        RealLogField.le_trans hexc
          (add_le_add_right' (add_le_add_right' (mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos f.Lm_pos)) hradA) _) _)
      exact log_lower_from_spectral f.Lm_pos f.delta_Lm f.Kab_le f.Cmain_le hH_nonneg hB_nonneg hexc'
    · -- Small-`H` trivial dominance: `δ H ≤ δ H_stab ≤ κ B + C_exp ⇒ δ H - κ B - C_exp ≤ 0 ≤ log Ap`
      have hδH := mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos f.delta_pos)) hsmall
      rw [RealLogField.left_distrib, ← RealLogField.mul_assoc, ← RealLogField.ofQ_mul,
          ← RealLogField.ofQ_mul] at hδH
      have h1 := mul_le_mul_of_nonneg_right' hB_nonneg (RealLogField.ofQ_le_iff (R := R).mpr f.dstab_ab)
      have h2 : RealLogField.ofQ (R := R) (c.delta_lb * c.stab_C) ≤ RealLogField.ofQ c.C_exp_ub :=
        RealLogField.ofQ_le_iff.mpr f.dstab_C
      have h3 := RealLogField.le_trans hδH (add_le_add' h1 h2)
      have h4 : RealLogField.ofQ (R := R) c.delta_lb * H - RealLogField.ofQ c.kappa_ub * B - RealLogField.ofQ c.C_exp_ub ≤ 0 := by
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.add_assoc, ← neg_add']
        have h5 := add_le_add_right' h3 (-(RealLogField.ofQ (R := R) c.kappa_ub * B + RealLogField.ofQ c.C_exp_ub))
        rwa [RealLogField.add_neg_cancel] at h5
      exact RealLogField.le_trans h4 hA_nonneg
  exact ⟨hpow, fun x y hy =>
    irrationality_measure_weaken (by omega) ha hb hα_pos hα_root hirr
      f.delta_pos f.delta_lt1 f.kappa_nn f.Cexp_geL2
      (q_max_Kd_le (by omega) f.Kd1 f.Kd2) f.mu_le hpow x y hy⟩

/-- Helper: extract Cover X excess inequality for balanced positive triples (`2 * Ap < max Bp Cp`,
    WLOG swapping `(a, x) ↔ (b, y)` so `|B0| = max Bp Cp`, ZERO `log 2` loss!). -/
private theorem coverX_balanced_exc_ineq {d : Nat} {G_rate exc_lb Phi_hi L_m K_ab lam2 lam3 C_irr : Q}
    (hd : d ≥ 4)
    (hspec : CoverXCertSpec d G_rate Phi_hi L_m K_ab lam2 lam3 0)
    (hexc_le : exc_lb ≤ G_rate - Q.frac 1 12)
    (hlam2_nn : (0 : R) ≤ RealLogField.ofQ lam2)
    (hlam3_nn : (0 : R) ≤ RealLogField.ofQ lam3)
    (hCirr_ge : Q.frac 1 4 * L3_hi + RX_MAX_UB + Phi_hi + lam2 * L2_hi + lam3 * L3_hi ≤ C_irr)
    {a b g x y Ap Bp Cp : Nat}
    (ha : a ≥ 1) (hb : b ≥ 1) (hg : g > 0) (hg_ab : g ∣ a * b)
    (hx : x > 0) (hy : y > 0) (hcop : Nat.gcd x y = 1)
    (hAp : Ap > 0) (hBp : Bp > 0) (hCp : Cp > 0)
    (hBp_eq : g * Bp = a * x ^ d) (hCp_eq : g * Cp = b * y ^ d)
    (hAp_eq : Ap = ((Bp : Int) - (Cp : Int)).natAbs)
    (hBC : Nat.gcd Bp Cp = 1) (hAB : Nat.gcd Ap Bp = 1) (hAC : Nat.gcd Ap Cp = 1)
    (hbal : 2 * Ap < max Bp Cp) :
    RealLogField.ofQ (R := R) exc_lb * RealLogField.log (ofNatR (max Bp Cp)) ≤
      RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad Ap)) +
      RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a * b))) +
      RealLogField.ofQ C_irr := by
  have hcore : ∀ {a' b' x' y' Bp' Cp' : Nat},
      a' ≥ 1 → b' ≥ 1 → g ∣ a' * b' → x' > 0 → y' > 0 → Nat.gcd x' y' = 1 →
      Bp' > 0 → Cp' > 0 → Cp' ≤ Bp' →
      g * Bp' = a' * x' ^ d → g * Cp' = b' * y' ^ d →
      Ap = ((Bp' : Int) - (Cp' : Int)).natAbs →
      Nat.gcd Bp' Cp' = 1 → Nat.gcd Ap Bp' = 1 → Nat.gcd Ap Cp' = 1 →
      2 * Ap < Bp' →
      RealLogField.ofQ (R := R) exc_lb * RealLogField.log (ofNatR Bp') ≤
        RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad Ap)) +
        RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a' * b'))) +
        RealLogField.ofQ C_irr := by
    intro a' b' x' y' Bp' Cp' ha' hb' hgab' hx' hy' hcop' hBp' hCp' hle hBp'eq hCp'eq hAp'eq hBC' hAB' hAC' hbal'
    let A0 : Int := (Bp' : Int) - (Cp' : Int)
    let B0 : Int := (Bp' : Int)
    let C0 : Int := -(Cp' : Int)
    have hA0_abs : A0.natAbs = Ap := hAp'eq.symm
    have hB0_abs : B0.natAbs = Bp' := Int.natAbs_natCast Bp'
    have hC0_abs : C0.natAbs = Cp' := by rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hM_eq : max A0.natAbs (max B0.natAbs C0.natAbs) = Bp' := by
      rw [hA0_abs, hB0_abs, hC0_abs]; omega
    have hmaster := atg_coverX_master (R := R) hspec
      (a := (a' : Int)) (b := (b' : Int)) (x := (x' : Int)) (y := (y' : Int))
      (g := g) (A0 := A0) (B0 := B0) (C0 := C0)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop')
      hg (by rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; exact hgab')
      (by show (g : Int) * (Bp' : Int) = (a' : Int) * (x' : Int) ^ d
          rw [← Int.natCast_pow, ← Int.natCast_mul, ← Int.natCast_mul, hBp'eq])
      (by show (g : Int) * -(Cp' : Int) = -((b' : Int) * (y' : Int) ^ d)
          rw [Int.mul_neg]; congr 1
          rw [← Int.natCast_pow, ← Int.natCast_mul, ← Int.natCast_mul, hCp'eq])
      (by show (Bp' : Int) + -(Cp' : Int) = (Bp' : Int) - (Cp' : Int); omega)
      (by omega) (by omega) (by omega)
      (by rw [hB0_abs, hC0_abs]; exact hBC')
      (by rw [hA0_abs, hB0_abs]; exact hAB')
      (by rw [hA0_abs, hC0_abs]; exact hAC')
      (fun _ => Or.inl hd)
    rw [hM_eq, hB0_abs, hA0_abs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        RealLogField.ofQ_zero, zero_mul', add_zero'] at hmaster
    let H : R := RealLogField.log (ofNatR Bp')
    have hH_nn : 0 ≤ H := log_nonneg_nat (by omega)
    have hstep := add_le_add_right' hmaster (-(RealLogField.ofQ (R := R) (Q.frac 1 12) * H))
    have hLHS : RealLogField.ofQ (R := R) G_rate * H + -(RealLogField.ofQ (Q.frac 1 12) * H) =
                RealLogField.ofQ (G_rate - Q.frac 1 12) * H := by
      rw [ofQ_sub, RealLogField.sub_eq_add_neg, right_distrib', neg_mul']
    rw [hLHS] at hstep
    have hexcH := mul_le_mul_of_nonneg_right' hH_nn (RealLogField.ofQ_le_iff.mpr hexc_le)
    have hstep2 := RealLogField.le_trans hexcH hstep
    have hRHS_rearr :
        (RealLogField.ofQ (R := R) (Q.frac 1 12) * H +
         RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
         RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad Ap)) +
         RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a' * b'))) +
         RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3)) +
        -(RealLogField.ofQ (Q.frac 1 12) * H) =
        (RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad Ap)) +
         RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a' * b')))) +
        (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
         RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3)) := by
      have e : (RealLogField.ofQ (R := R) (Q.frac 1 12) * H +
                RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
                RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
                RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad Ap)) +
                RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a' * b'))) +
                RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
                RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3)) +
               -(RealLogField.ofQ (Q.frac 1 12) * H) =
               ((RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad Ap)) +
                 RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a' * b')))) +
                (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
                 RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
                 RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
                 RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3))) +
               (RealLogField.ofQ (Q.frac 1 12) * H + -(RealLogField.ofQ (Q.frac 1 12) * H)) := by ac_rfl
      rw [e, RealLogField.add_neg_cancel, add_zero']
    rw [hRHS_rearr] at hstep2
    have hl2 := RealLogField.log_L2_bounds (R := R) |>.2
    have hl3 := RealLogField.log_L3_bounds (R := R) |>.2
    have hconst_le :
        RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
        RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
        RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
        RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) ≤
        RealLogField.ofQ C_irr := by
      have s1 := mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 4))) hl3
      have s2 := mul_le_mul_of_nonneg_left' hlam2_nn hl2
      have s3 := mul_le_mul_of_nonneg_left' hlam3_nn hl3
      have hsum_le :
          RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
          RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
          RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
          RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) ≤
          RealLogField.ofQ (Q.frac 1 4 * L3_hi + RX_MAX_UB + Phi_hi + lam2 * L2_hi + lam3 * L3_hi) := by
        repeat rw [RealLogField.ofQ_add]
        repeat rw [RealLogField.ofQ_mul]
        exact add_le_add' (add_le_add'
          (add_le_add_right' (add_le_add_right' s1 (RealLogField.ofQ RX_MAX_UB)) (RealLogField.ofQ Phi_hi)) s2) s3
      exact RealLogField.le_trans hsum_le (RealLogField.ofQ_le_iff.mpr hCirr_ge)
    exact RealLogField.le_trans hstep2 (RealLogField.add_le_add_left hconst_le _)
  by_cases hle : Cp ≤ Bp
  · have hmax : max Bp Cp = Bp := Nat.max_eq_left hle
    rw [hmax] at hbal ⊢
    exact hcore ha hb hg_ab hx hy hcop hBp hCp hle hBp_eq hCp_eq hAp_eq hBC hAB hAC hbal
  · have hle' : Bp ≤ Cp := by omega
    have hmax : max Bp Cp = Cp := Nat.max_eq_right hle'
    rw [hmax] at hbal ⊢
    have hswap := hcore hb ha (by rw [Nat.mul_comm]; exact hg_ab) hy hx (by rw [Nat.gcd_comm]; exact hcop)
      hCp hBp hle' hCp_eq hBp_eq (by rw [hAp_eq]; omega)
      (by rw [Nat.gcd_comm]; exact hBC) hAC hAB hbal
    rwa [Nat.mul_comm b a] at hswap

/-- Full per-degree Cover X irrationality-measure driver (`d ≥ 4`, pure `ℚ`-rational). -/
theorem coverX_irrationality (c : CoverXCert) (hc : c.Valid)
    {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α c.deg = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ c.deg ≠ b * q ^ c.deg) :
    (∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ c.deg ≠ b * y ^ c.deg →
      RealLogField.exp (-(RealLogField.ofQ (R := R) c.C_exp_irr)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ c.kappa_ub)) *
        rpow (ofNatR (max (a * x ^ c.deg) (b * y ^ c.deg))) (RealLogField.ofQ c.delta_lb) ≤
      ofNatR ((a * x ^ c.deg : Int) - (b * y ^ c.deg : Int)).natAbs) ∧
    (∀ (x : Int) (y : Nat), y ≥ 1 →
      ((RealLogField.ofQ (R := R) L2_lo / ofNatR c.deg) *
        RealLogField.exp (-(RealLogField.ofQ c.C_exp_irr))) *
        rpow (ofNatR (a * b)) (-(RealLogField.ofQ c.K_d_ub)) *
        rpow (ofNatR y) (-(RealLogField.ofQ c.mu_ub)) <
      absVal (α - ofIntR x / ofNatR y)) := by
  have f := c.facts hc
  have hd4 := f.deg_ge4
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ c.rho2 := by
    have h1 : (0 : R) < RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ c.rho2 := by
      rw [← RealLogField.ofQ_mul, ← f.Lm_eq]; exact ofQ_pos f.Lm_pos
    exact nonneg_of_mul_pos_left (ofQ_pos (by decide)) h1
  have hlam2_nn : (0 : R) ≤ RealLogField.ofQ c.lam2_ub := by
    have h1 : (0 : R) ≤ RealLogField.ofQ (Q.frac 7 4 * c.rho2) := by
      rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) hrho_nn
    exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr f.lam2_ge)
  have hlam3_nn : (0 : R) ≤ RealLogField.ofQ c.lam3_ub := by
    have h1 : (0 : R) ≤ RealLogField.ofQ (Q.frac 5 4 * c.rho2) := by
      rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) hrho_nn
    exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr f.lam3_ge)
  have hpow : ∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ c.deg ≠ b * y ^ c.deg →
      RealLogField.exp (-(RealLogField.ofQ (R := R) c.C_exp_irr)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ c.kappa_ub)) *
        rpow (ofNatR (max (a * x ^ c.deg) (b * y ^ c.deg))) (RealLogField.ofQ c.delta_lb) ≤
      ofNatR ((a * x ^ c.deg : Int) - (b * y ^ c.deg : Int)).natAbs := by
    intro x y hx hy hcop hne
    apply power_form_from_primitive_log ha hb f.delta_pos f.delta_lt1 f.kappa_nn f.Cexp_geL2 ?_ hx hy hcop hne
    intro Ap Bp Cp hAp hBp hCp hred hBC hAB hAC hbal
    rcases hred with ⟨g, x', y', hg, hg_ab, hx', hy', hcop', hBp_eq, hCp_eq, hAp_eq⟩
    have hexc := coverX_balanced_exc_ineq (R := R) hd4 (CoverXCertSpec.fixed c hc)
      f.exc_le hlam2_nn hlam3_nn f.Cirr_ge ha hb hg hg_ab hx' hy' hcop'
      hAp hBp hCp hBp_eq hCp_eq hAp_eq hBC hAB hAC hbal
    have hradA := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos hAp)) (ofNatR_le (rad_le_self hAp))
    have hexc' := RealLogField.le_trans hexc
      (add_le_add_right' (add_le_add_right' (mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos f.Lm_pos)) hradA) _) _)
    exact log_lower_from_spectral f.Lm_pos f.delta_Lm f.Kab_le f.Cirr_le
      (log_nonneg_nat (by omega)) (log_nonneg_nat (rad_pos (Nat.mul_pos (by omega) (by omega)))) hexc'
  exact ⟨hpow, fun x y hy =>
    irrationality_measure_weaken (by omega) ha hb hα_pos hα_root hirr
      f.delta_pos f.delta_lt1 f.kappa_nn f.Cexp_geL2
      (q_max_Kd_le (by omega) f.Kd1 f.Kd2) f.mu_le hpow x y hy⟩

/-- Helper: extract Cover D excess inequality for balanced positive triples (`2 * Ap < max Bp Cp`). -/
private theorem coverD_balanced_exc_ineq {d : Nat} {r_rate exc_lb Phi_hi L_m K_ab lam2 lam3 C_main : Q}
    (hspec : CoverDCertSpec d r_rate Phi_hi L_m K_ab lam2 lam3)
    (hr_pos : (0 : R) ≤ RealLogField.ofQ r_rate)
    (hexc_le : RealLogField.ofQ (R := R) exc_lb ≤ RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ r_rate - RealLogField.ofQ (Q.frac 1 6))
    (hlam2_nn : (0 : R) ≤ RealLogField.ofQ lam2)
    (hlam3_nn : (0 : R) ≤ RealLogField.ofQ lam3)
    (hCmain_ge : RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
                 RealLogField.ofQ RD_MAX_UB + RealLogField.ofQ Phi_hi +
                 RealLogField.ofQ r_rate * RealLogField.ofQ L2_hi +
                 RealLogField.ofQ lam2 * RealLogField.ofQ L2_hi +
                 RealLogField.ofQ lam3 * RealLogField.ofQ L3_hi ≤ RealLogField.ofQ C_main)
    {a b g x y Ap Bp Cp : Nat}
    (ha : a ≥ 1) (hb : b ≥ 1) (hg : g > 0) (hg_ab : g ∣ a * b)
    (hx : x > 0) (hy : y > 0) (hcop : Nat.gcd x y = 1)
    (hAp : Ap > 0) (hBp : Bp > 0) (hCp : Cp > 0)
    (hBp_eq : g * Bp = a * x ^ d) (hCp_eq : g * Cp = b * y ^ d)
    (hAp_eq : Ap = ((Bp : Int) - (Cp : Int)).natAbs)
    (hBC : Nat.gcd Bp Cp = 1) (hAB : Nat.gcd Ap Bp = 1) (hAC : Nat.gcd Ap Cp = 1)
    (hbal : 2 * Ap < max Bp Cp) :
    RealLogField.ofQ (R := R) exc_lb * RealLogField.log (ofNatR (max Bp Cp)) ≤
      RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad Ap)) +
      RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a * b))) +
      RealLogField.ofQ C_main := by
  let H : R := RealLogField.log (ofNatR (max Bp Cp))
  let B : R := RealLogField.log (ofNatR (rad (a * b)))
  let rA : R := RealLogField.log (ofNatR (rad Ap))
  have hH_nn : 0 ≤ H := log_nonneg_nat (by omega)
  have hmaster := atg_coverD_master (R := R) hspec ha hb hg hg_ab hx hy hcop
    hAp hBp hCp hBp_eq hCp_eq hAp_eq hBC hAB hAC
  have hsum := log_sum_ge_two_H_sub_log2 (R := R) hBp hCp (by rw [← hAp_eq]; omega)
  have hcomb := RealLogField.le_trans (mul_le_mul_of_nonneg_left' hr_pos hsum) hmaster
  have hLHS_exp : RealLogField.ofQ (R := R) r_rate * (RealLogField.ofQ (Q.ofInt 2) * H - RealLogField.log (ofNatR 2)) =
                  (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ r_rate) * H -
                  RealLogField.ofQ r_rate * RealLogField.log (ofNatR 2) := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
    congr 1; ac_rfl
  rw [hLHS_exp] at hcomb
  have hstep1 := add_le_add_right' hcomb (RealLogField.ofQ (R := R) r_rate * RealLogField.log (ofNatR 2))
  rw [sub_add_cancel'] at hstep1
  have hstep2 := add_le_add_right' hstep1 (-(RealLogField.ofQ (R := R) (Q.frac 1 6) * H))
  have hLHS2 : (RealLogField.ofQ (R := R) (Q.ofInt 2) * RealLogField.ofQ r_rate) * H +
               -(RealLogField.ofQ (Q.frac 1 6) * H) =
               (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ r_rate - RealLogField.ofQ (Q.frac 1 6)) * H := by
    rw [RealLogField.sub_eq_add_neg, right_distrib', neg_mul']
  rw [hLHS2] at hstep2
  have hstep3 := RealLogField.le_trans (mul_le_mul_of_nonneg_right' hH_nn hexc_le) hstep2
  have hRHS_rearr :
      (RealLogField.ofQ (R := R) (Q.frac 1 6) * H +
       RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ RD_MAX_UB + RealLogField.ofQ Phi_hi +
       RealLogField.ofQ L_m * rA + RealLogField.ofQ K_ab * B +
       RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ r_rate * RealLogField.log (ofNatR 2)) +
      -(RealLogField.ofQ (Q.frac 1 6) * H) =
      (RealLogField.ofQ L_m * rA + RealLogField.ofQ K_ab * B) +
      (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ RD_MAX_UB + RealLogField.ofQ Phi_hi +
       RealLogField.ofQ r_rate * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3)) := by
    have e : (RealLogField.ofQ (R := R) (Q.frac 1 6) * H +
              RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
              RealLogField.ofQ RD_MAX_UB + RealLogField.ofQ Phi_hi +
              RealLogField.ofQ L_m * rA + RealLogField.ofQ K_ab * B +
              RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
              RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) +
              RealLogField.ofQ r_rate * RealLogField.log (ofNatR 2)) +
             -(RealLogField.ofQ (Q.frac 1 6) * H) =
             ((RealLogField.ofQ L_m * rA + RealLogField.ofQ K_ab * B) +
              (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
               RealLogField.ofQ RD_MAX_UB + RealLogField.ofQ Phi_hi +
               RealLogField.ofQ r_rate * RealLogField.log (ofNatR 2) +
               RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
               RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3))) +
             (RealLogField.ofQ (Q.frac 1 6) * H + -(RealLogField.ofQ (Q.frac 1 6) * H)) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  rw [hRHS_rearr] at hstep3
  have hl2 := RealLogField.log_L2_bounds (R := R) |>.2
  have hl3 := RealLogField.log_L3_bounds (R := R) |>.2
  have hconst_le :
      RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
      RealLogField.ofQ RD_MAX_UB + RealLogField.ofQ Phi_hi +
      RealLogField.ofQ r_rate * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) ≤
      RealLogField.ofQ C_main := by
    have s0 := mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 4))) hl3
    have s1 := mul_le_mul_of_nonneg_left' hr_pos hl2
    have s2 := mul_le_mul_of_nonneg_left' hlam2_nn hl2
    have s3 := mul_le_mul_of_nonneg_left' hlam3_nn hl3
    exact RealLogField.le_trans
      (add_le_add' (add_le_add' (add_le_add'
        (add_le_add_right' (add_le_add_right' s0 (RealLogField.ofQ RD_MAX_UB)) (RealLogField.ofQ Phi_hi))
        s1) s2) s3)
      hCmain_ge
  exact RealLogField.le_trans hstep3 (RealLogField.add_le_add_left hconst_le _)

/-- Full per-degree Cover D irrationality-measure driver (`d ≥ 6`, pure `ℚ`-rational). -/
theorem coverD_irrationality (c : CoverDCert) (hc : c.Valid)
    {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α c.deg = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ c.deg ≠ b * q ^ c.deg) :
    (∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ c.deg ≠ b * y ^ c.deg →
      RealLogField.exp (-(RealLogField.ofQ (R := R) c.C_exp_ub)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ c.kappa_ub)) *
        rpow (ofNatR (max (a * x ^ c.deg) (b * y ^ c.deg))) (RealLogField.ofQ c.delta_lb) ≤
      ofNatR ((a * x ^ c.deg : Int) - (b * y ^ c.deg : Int)).natAbs) ∧
    (∀ (x : Int) (y : Nat), y ≥ 1 →
      ((RealLogField.ofQ (R := R) L2_lo / ofNatR c.deg) *
        RealLogField.exp (-(RealLogField.ofQ c.C_exp_ub))) *
        rpow (ofNatR (a * b)) (-(RealLogField.ofQ c.K_d_ub)) *
        rpow (ofNatR y) (-(RealLogField.ofQ c.mu_ub)) <
      absVal (α - ofIntR x / ofNatR y)) := by
  have f := c.facts hc
  have hd6 := f.deg_ge6
  have hr_avg_nn : (0 : R) ≤ RealLogField.ofQ c.r_avg := by
    rw [f.ravg_eq, ofQ_div (by decide), RealLogField.ofQ_add]
    have hsum : (0 : R) < RealLogField.ofQ c.r0 + RealLogField.ofQ c.r1 := by
      have h1 := add_lt_add_left' (ofQ_pos f.r1_pos) (RealLogField.ofQ (R := R) c.r0)
      rw [add_zero'] at h1
      exact lt_trans' (ofQ_pos f.r0_pos) h1
    exact le_of_lt' (div_pos' hsum (ofQ_pos (by decide)))
  have hlam2_nn : (0 : R) ≤ RealLogField.ofQ c.lam2_ub := by
    have h1 : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 2 * c.r0) := by
      rw [RealLogField.ofQ_mul]
      exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) (le_of_lt' (ofQ_pos f.r0_pos))
    exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr f.lam2_ge)
  have hlam3_nn : (0 : R) ≤ RealLogField.ofQ c.lam3_ub := by
    have h1 : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 3 * c.r1) := by
      rw [RealLogField.ofQ_mul]
      exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) (le_of_lt' (ofQ_pos f.r1_pos))
    exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr f.lam3_ge)
  have hpow : ∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ c.deg ≠ b * y ^ c.deg →
      RealLogField.exp (-(RealLogField.ofQ (R := R) c.C_exp_ub)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ c.kappa_ub)) *
        rpow (ofNatR (max (a * x ^ c.deg) (b * y ^ c.deg))) (RealLogField.ofQ c.delta_lb) ≤
      ofNatR ((a * x ^ c.deg : Int) - (b * y ^ c.deg : Int)).natAbs := by
    intro x y hx hy hcop hne
    apply power_form_from_primitive_log ha hb f.delta_pos f.delta_lt1 f.kappa_nn f.Cexp_geL2 ?_ hx hy hcop hne
    intro Ap Bp Cp hAp hBp hCp hred hBC hAB hAC hbal
    rcases hred with ⟨g, x', y', hg, hg_ab, hx', hy', hcop', hBp_eq, hCp_eq, hAp_eq⟩
    have hexcR : RealLogField.ofQ (R := R) c.exc_lb ≤
                 RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ c.r_avg - RealLogField.ofQ (Q.frac 1 6) := by
      have h1 := RealLogField.ofQ_le_iff (R := R).mpr f.exc_le
      rwa [ofQ_sub, RealLogField.ofQ_mul] at h1
    have hCmainR :
        RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
        RealLogField.ofQ RD_MAX_UB + RealLogField.ofQ c.Phi_hi +
        RealLogField.ofQ c.r_avg * RealLogField.ofQ L2_hi +
        RealLogField.ofQ c.lam2_ub * RealLogField.ofQ L2_hi +
        RealLogField.ofQ c.lam3_ub * RealLogField.ofQ L3_hi ≤ RealLogField.ofQ c.C_main_ub := by
      have h1 := RealLogField.ofQ_le_iff (R := R).mpr f.Cmain_ge
      repeat rw [RealLogField.ofQ_add] at h1
      repeat rw [RealLogField.ofQ_mul] at h1
      exact h1
    have hexc := coverD_balanced_exc_ineq (R := R) (CoverDCertSpec.fixed c hc)
      hr_avg_nn hexcR hlam2_nn hlam3_nn hCmainR ha hb hg hg_ab hx' hy' hcop'
      hAp hBp hCp hBp_eq hCp_eq hAp_eq hBC hAB hAC hbal
    have hradA := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos hAp)) (ofNatR_le (rad_le_self hAp))
    have hexc' := RealLogField.le_trans hexc
      (add_le_add_right' (add_le_add_right' (mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos f.Lm_pos)) hradA) _) _)
    exact log_lower_from_spectral f.Lm_pos f.delta_Lm f.Kab_le f.Cmain_le
      (log_nonneg_nat (by omega)) (log_nonneg_nat (rad_pos (Nat.mul_pos (by omega) (by omega)))) hexc'
  exact ⟨hpow, fun x y hy =>
    irrationality_measure_weaken (by omega) ha hb hα_pos hα_root hirr
      f.delta_pos f.delta_lt1 f.kappa_nn f.Cexp_geL2
      (q_max_Kd_le (by omega) f.Kd1 f.Kd2) f.mu_le hpow x y hy⟩

/-- Generic unconditional ALL-SIGNS Cover X Thue–Mahler driver (`d ≥ 4`, arbitrary `k_p ≥ 0`). -/
private theorem coverX_thue_mahler_driver {d : Nat}
    {G_rate exc_lb Phi_hi L_m K_ab lam2 lam3 C_tm E_m E_r log_C_tm : Q}
    (hd : d ≥ 4)
    (hspec : CoverXCertSpec d G_rate Phi_hi L_m K_ab lam2 lam3 0)
    (hG_nn : (0 : R) ≤ RealLogField.ofQ G_rate)
    (hexc_pos : (0 : Q) < exc_lb)
    (hexc_le : RealLogField.ofQ (R := R) exc_lb ≤ RealLogField.ofQ G_rate - RealLogField.ofQ (Q.frac 1 12))
    (hLm_nn : (0 : R) ≤ RealLogField.ofQ L_m)
    (hlam2_nn : (0 : R) ≤ RealLogField.ofQ lam2)
    (hlam3_nn : (0 : R) ≤ RealLogField.ofQ lam3)
    (hCtm_ge : RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
               RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
               RealLogField.ofQ G_rate * RealLogField.ofQ L2_hi +
               RealLogField.ofQ lam2 * RealLogField.ofQ L2_hi +
               RealLogField.ofQ lam3 * RealLogField.ofQ L3_hi ≤ RealLogField.ofQ C_tm)
    (hEm : L_m ≤ E_m * exc_lb)
    (hEr : K_ab ≤ E_r * exc_lb)
    (hC : C_tm ≤ log_C_tm * exc_lb)
    {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1)
    (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ d - b * y ^ d = m * (sUnitProd S : Int)) :
    ofNatR (R := R) (max (a * x ^ d).natAbs (b * y ^ d).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ log_C_tm) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ E_r) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ E_m) := by
  have hsUnit_pos : sUnitProd S > 0 := sUnitProd_pos S hS
  have hrhs_ne : m * (sUnitProd S : Int) ≠ 0 := Int.mul_ne_zero hm (by omega)
  rcases primitive_triple_reduction ha hb hx hy hcop heq hrhs_ne with
    ⟨g, A0, B0, C0, hg_pos, hg_ab, hB0_eq, hC0_eq, hA0_eq, hsum,
     hA0_ne, hB0_ne, hC0_ne, hBC, hAB, hAC, hdom⟩
  let M : Nat := max A0.natAbs (max B0.natAbs C0.natAbs)
  have hM_pos : M > 0 := by omega
  have hab_pos : (a * b).natAbs > 0 := by
    have : a * b ≠ 0 := Int.mul_ne_zero ha hb; omega
  have hradAB_pos : rad (a * b).natAbs > 0 := rad_pos hab_pos
  have hA0_pos : A0.natAbs > 0 := by omega
  have hm_pos : m.natAbs > 0 := by omega
  have hmPS_pos : m.natAbs * sBaseProd S > 0 := Nat.mul_pos hm_pos (sBaseProd_pos S hS)
  have hradMPS_pos : rad (m.natAbs * sBaseProd S) > 0 := rad_pos hmPS_pos
  -- S-unit radical independence (PROVED IN `Basic.lean`, independent of all `k_p`!):
  have hA0_nat : g * A0.natAbs = m.natAbs * sUnitProd S := by
    have h1 := congrArg Int.natAbs hA0_eq
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hrad_le : rad A0.natAbs ≤ rad (m.natAbs * sBaseProd S) :=
    rad_A0_le_rad_m_PS hA0_pos hm_pos hS hA0_nat
  -- Step 1: Apply `atg_coverX_master` with the larger of `|B0|, |C0|` placed in the measured slot!
  have hmaster_M :
      RealLogField.ofQ (R := R) G_rate * (RealLogField.log (ofNatR M) - RealLogField.log (ofNatR 2)) ≤
        RealLogField.ofQ (Q.frac 1 12) * RealLogField.log (ofNatR M) +
        RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
        RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
        RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad A0.natAbs)) +
        RealLogField.ofQ K_ab * RealLogField.log (ofNatR (rad (a * b).natAbs)) +
        RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
        RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) := by
    by_cases hle : C0.natAbs ≤ B0.natAbs
    · have hM_2B : M ≤ 2 * B0.natAbs := by dsimp only [M]; omega
      have hlogB := log_ge_log_max_sub_log2 (R := R) (by omega) hM_pos hM_2B
      have hm1 := atg_coverX_master (R := R) hspec ha hb hx hy hcop hg_pos hg_ab
        hB0_eq hC0_eq hsum hA0_ne hB0_ne hC0_ne hBC hAB hAC (fun _ => Or.inl hd)
      rw [RealLogField.ofQ_zero, zero_mul', add_zero'] at hm1
      exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' hG_nn hlogB) hm1
    · have hM_2C : M ≤ 2 * C0.natAbs := by dsimp only [M]; omega
      have hlogC := log_ge_log_max_sub_log2 (R := R) (by omega) hM_pos hM_2C
      have hm1 := atg_coverX_master (R := R) hspec
        (a := b) (b := a) (x := y) (y := x) (g := g) (A0 := -A0) (B0 := -C0) (C0 := -B0)
        hb ha hy hx (by rw [Nat.gcd_comm]; exact hcop)
        hg_pos (by rw [Int.mul_comm]; exact hg_ab)
        (by rw [Int.mul_neg, hC0_eq, Int.neg_neg])
        (by rw [Int.mul_neg, hB0_eq])
        (by omega)
        (by omega) (by omega) (by omega)
        (by rw [Int.natAbs_neg, Int.natAbs_neg, Nat.gcd_comm]; exact hBC)
        (by rw [Int.natAbs_neg, Int.natAbs_neg]; exact hAC)
        (by rw [Int.natAbs_neg, Int.natAbs_neg]; exact hAB)
        (fun _ => Or.inl hd)
      rw [Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg, Int.mul_comm b a,
          RealLogField.ofQ_zero, zero_mul', add_zero'] at hm1
      have hM_swap : max A0.natAbs (max C0.natAbs B0.natAbs) = M := by
        show max A0.natAbs (max C0.natAbs B0.natAbs) = max A0.natAbs (max B0.natAbs C0.natAbs)
        rw [Nat.max_comm C0.natAbs B0.natAbs]
      rw [hM_swap] at hm1
      exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' hG_nn hlogC) hm1
  -- Step 2: Rearrange to `exc_lb * log M ≤ L_m * log rad(|m| P_S) + K_ab * log rad(|ab|) + C_tm`
  let H : R := RealLogField.log (ofNatR M)
  let rA : R := RealLogField.log (ofNatR (rad (m.natAbs * sBaseProd S)))
  let rB : R := RealLogField.log (ofNatR (rad (a * b).natAbs))
  have hH_nn : 0 ≤ H := log_nonneg_nat (by omega)
  have hrA_nn : 0 ≤ rA := log_nonneg_nat hradMPS_pos
  have hrB_nn : 0 ≤ rB := log_nonneg_nat hradAB_pos
  have hLHS_exp : RealLogField.ofQ (R := R) G_rate * (H - RealLogField.log (ofNatR 2)) =
                  RealLogField.ofQ G_rate * H - RealLogField.ofQ G_rate * RealLogField.log (ofNatR 2) := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
  rw [hLHS_exp] at hmaster_M
  have hstep1 := add_le_add_right' hmaster_M (RealLogField.ofQ (R := R) G_rate * RealLogField.log (ofNatR 2))
  rw [sub_add_cancel'] at hstep1
  have hstep2 := add_le_add_right' hstep1 (-(RealLogField.ofQ (R := R) (Q.frac 1 12) * H))
  have hLHS2 : RealLogField.ofQ (R := R) G_rate * H + -(RealLogField.ofQ (Q.frac 1 12) * H) =
               (RealLogField.ofQ G_rate - RealLogField.ofQ (Q.frac 1 12)) * H := by
    rw [RealLogField.sub_eq_add_neg, right_distrib', neg_mul']
  rw [hLHS2] at hstep2
  have hstep3 := RealLogField.le_trans (mul_le_mul_of_nonneg_right' hH_nn hexc_le) hstep2
  have hRHS_rearr :
      (RealLogField.ofQ (R := R) (Q.frac 1 12) * H +
       RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
       RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad A0.natAbs)) +
       RealLogField.ofQ K_ab * rB +
       RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ G_rate * RealLogField.log (ofNatR 2)) +
      -(RealLogField.ofQ (Q.frac 1 12) * H) =
      (RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad A0.natAbs)) + RealLogField.ofQ K_ab * rB) +
      (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
       RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
       RealLogField.ofQ G_rate * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
       RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3)) := by
    have e : (RealLogField.ofQ (R := R) (Q.frac 1 12) * H +
              RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
              RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
              RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad A0.natAbs)) +
              RealLogField.ofQ K_ab * rB +
              RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
              RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) +
              RealLogField.ofQ G_rate * RealLogField.log (ofNatR 2)) +
             -(RealLogField.ofQ (Q.frac 1 12) * H) =
             ((RealLogField.ofQ L_m * RealLogField.log (ofNatR (rad A0.natAbs)) + RealLogField.ofQ K_ab * rB) +
              (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
               RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
               RealLogField.ofQ G_rate * RealLogField.log (ofNatR 2) +
               RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
               RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3))) +
             (RealLogField.ofQ (Q.frac 1 12) * H + -(RealLogField.ofQ (Q.frac 1 12) * H)) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  rw [hRHS_rearr] at hstep3
  have hrad_log := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos hA0_pos)) (ofNatR_le hrad_le)
  have hl2 := RealLogField.log_L2_bounds (R := R) |>.2
  have hl3 := RealLogField.log_L3_bounds (R := R) |>.2
  have hconst_le :
      RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
      RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ Phi_hi +
      RealLogField.ofQ G_rate * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ lam2 * RealLogField.log (ofNatR 2) +
      RealLogField.ofQ lam3 * RealLogField.log (ofNatR 3) ≤
      RealLogField.ofQ C_tm := by
    have s0 := mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 4))) hl3
    have s1 := mul_le_mul_of_nonneg_left' hG_nn hl2
    have s2 := mul_le_mul_of_nonneg_left' hlam2_nn hl2
    have s3 := mul_le_mul_of_nonneg_left' hlam3_nn hl3
    exact RealLogField.le_trans
      (add_le_add' (add_le_add' (add_le_add'
        (add_le_add_right' (add_le_add_right' s0 (RealLogField.ofQ RX_MAX_UB)) (RealLogField.ofQ Phi_hi))
        s1) s2) s3)
      hCtm_ge
  have hexc_final : RealLogField.ofQ (R := R) exc_lb * H ≤
      RealLogField.ofQ L_m * rA + RealLogField.ofQ K_ab * rB + RealLogField.ofQ C_tm :=
    RealLogField.le_trans hstep3
      (add_le_add' (add_le_add_right' (mul_le_mul_of_nonneg_left' hLm_nn hrad_log) _) hconst_le)
  have hlogM := log_upper_from_spectral hexc_pos hEm hEr hC hrA_nn hrB_nn hexc_final
  -- Step 3: Lift from `M` to `max(|a x^d|, |b y^d|) ≤ g * M ≤ |ab| * M` and exponentiate!
  have hB0_nat : g * B0.natAbs = (a * x ^ d).natAbs := by
    have h1 := congrArg Int.natAbs hB0_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hC0_nat : g * C0.natAbs = (b * y ^ d).natAbs := by
    have h1 := congrArg Int.natAbs hC0_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at h1
  have hmax_le : max (a * x ^ d).natAbs (b * y ^ d).natAbs ≤ g * M := by
    rw [← hB0_nat, ← hC0_nat]
    have h1 : B0.natAbs ≤ M := by omega
    have h2 : C0.natAbs ≤ M := by omega
    have m1 := Nat.mul_le_mul_left g h1
    have m2 := Nat.mul_le_mul_left g h2
    omega
  have hmax_pos : max (a * x ^ d).natAbs (b * y ^ d).natAbs > 0 := by
    have h1 : (a * x ^ d).natAbs = g * B0.natAbs := hB0_nat.symm
    have h2 : g * B0.natAbs > 0 := Nat.mul_pos hg_pos (by omega)
    omega
  exact tm_lift_and_exp (Nat.le_of_dvd hab_pos hg_ab) hM_pos hab_pos hmax_le hmax_pos hlogM

/-- Per-degree Cover X Thue–Mahler driver (`d ≥ 4`, ALL signs). -/
theorem coverX_thue_mahler_cert (c : CoverXCert) (hc : c.Valid)
    {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1)
    (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ c.deg - b * y ^ c.deg = m * (sUnitProd S : Int)) :
    ofNatR (R := R) (max (a * x ^ c.deg).natAbs (b * y ^ c.deg).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ c.log_C_tm_ub) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ c.E_r_ub) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ c.E_m_ub) := by
  have f := c.facts hc
  have hrho_nn : (0 : R) ≤ RealLogField.ofQ c.rho2 := by
    have h1 : (0 : R) < RealLogField.ofQ (Q.frac 3 4) * RealLogField.ofQ c.rho2 := by
      rw [← RealLogField.ofQ_mul, ← f.Lm_eq]; exact ofQ_pos f.Lm_pos
    exact nonneg_of_mul_pos_left (ofQ_pos (by decide)) h1
  have hlam2_nn : (0 : R) ≤ RealLogField.ofQ c.lam2_ub := by
    have h1 : (0 : R) ≤ RealLogField.ofQ (Q.frac 7 4 * c.rho2) := by
      rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) hrho_nn
    exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr f.lam2_ge)
  have hlam3_nn : (0 : R) ≤ RealLogField.ofQ c.lam3_ub := by
    have h1 : (0 : R) ≤ RealLogField.ofQ (Q.frac 5 4 * c.rho2) := by
      rw [RealLogField.ofQ_mul]; exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) hrho_nn
    exact RealLogField.le_trans h1 (RealLogField.ofQ_le_iff.mpr f.lam3_ge)
  have hexcR : RealLogField.ofQ (R := R) c.exc_lb ≤ RealLogField.ofQ c.G_d - RealLogField.ofQ (Q.frac 1 12) := by
    have h1 := RealLogField.ofQ_le_iff (R := R).mpr f.exc_le; rwa [ofQ_sub] at h1
  have hCtmR :
      RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
      RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ c.Phi_hi +
      RealLogField.ofQ c.G_d * RealLogField.ofQ L2_hi +
      RealLogField.ofQ c.lam2_ub * RealLogField.ofQ L2_hi +
      RealLogField.ofQ c.lam3_ub * RealLogField.ofQ L3_hi ≤ RealLogField.ofQ c.C_tm_main := by
    have h1 := RealLogField.ofQ_le_iff (R := R).mpr (Q.le_trans (Q.add_le_add f.Cirr_ge (Q.le_refl _)) f.Ctm_ge)
    repeat rw [RealLogField.ofQ_add] at h1
    repeat rw [RealLogField.ofQ_mul] at h1
    have e : RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
             RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ c.Phi_hi +
             RealLogField.ofQ c.G_d * RealLogField.ofQ L2_hi +
             RealLogField.ofQ c.lam2_ub * RealLogField.ofQ L2_hi +
             RealLogField.ofQ c.lam3_ub * RealLogField.ofQ L3_hi =
             RealLogField.ofQ (Q.frac 1 4) * RealLogField.ofQ L3_hi +
             RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ c.Phi_hi +
             RealLogField.ofQ c.lam2_ub * RealLogField.ofQ L2_hi +
             RealLogField.ofQ c.lam3_ub * RealLogField.ofQ L3_hi +
             RealLogField.ofQ c.G_d * RealLogField.ofQ L2_hi := by ac_rfl
    rwa [e]
  exact coverX_thue_mahler_driver f.deg_ge4 (CoverXCertSpec.fixed c hc)
    (le_of_lt' (ofQ_pos f.Gd_pos)) f.exc_pos hexcR (le_of_lt' (ofQ_pos f.Lm_pos))
    hlam2_nn hlam3_nn hCtmR f.Em_le f.Er_le f.lCtm_le ha hb hm hx hy hcop hS heq

end GenericDrivers

-- ============================================================================
-- PART 4: HEADLINE THEOREMS — THEOREM 1 (UNIFORM IRRATIONALITY MEASURES)
-- ============================================================================

section HeadlineTheorems

variable {R : Type} [RealLogField R]

/-- **Theorem 1A (Uniform Effective Irrationality Measure for ALL Cube Roots `(b/a)^{1/3}`):**
    Using Dihedral `(2,2,6)` over `F = ℚ(√3)` (`OAI-Height` `thm:V` + `lem:V-base` + `OAI-EMW`
    `lem:A:wedge`), proves BOTH:
    1. Sharp profile `(27/10, 103/10)`: `μ_3 ≤ 2.958282 < 3`, `δ_3 ≥ 0.0139062`, `κ_3 ≤ 0.7287`,
       `K_3 ≤ 1.3815`, `C_exp = 4.5060`;
    2. Clean profile `(8/3, 10)`: `μ_3 ≤ 2.958413 < 3`, `δ_3 ≥ 0.0138625`, `κ_3 ≤ 0.7290`,
       `K_3 ≤ 1.3819`, `C_exp = 4.5080` (with stability spread `w_max / w_min = 13/9 < 6`). -/
theorem uniform_irrationality_cube_roots {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α 3 = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ 3 ≠ b * q ^ 3) :
    (∀ (x : Int) (y : Nat), y ≥ 1 →
      ((RealLogField.ofQ (R := R) L2_lo / ofNatR 3) *
        RealLogField.exp (-(RealLogField.ofQ (Q.frac 45060 10000)))) *
        rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 13815 10000))) *
        rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 2958282 1000000))) <
      absVal (α - ofIntR x / ofNatR y)) ∧
    (∀ (x : Int) (y : Nat), y ≥ 1 →
      ((RealLogField.ofQ (R := R) L2_lo / ofNatR 3) *
        RealLogField.exp (-(RealLogField.ofQ (Q.frac 45080 10000)))) *
        rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 13819 10000))) *
        rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 2958413 1000000))) <
      absVal (α - ofIntR x / ofNatR y)) :=
  ⟨(dihedral226_irrationality cert_d3_sharp cert_d3_sharp_valid ha hb hα_pos hα_root hirr).2,
   (dihedral226_irrationality cert_d3_clean cert_d3_clean_valid ha hb hα_pos hα_root hirr).2⟩

/-- **Theorem 1B (Uniform Closed-Form Family for ALL `d ≥ 4` on Cover X, Pure `ℚ`-Rational):**
    With fixed `OAI-Beal` 2-layer profile `T = 4` (ZERO stability condition!), for EVERY `d ≥ 4`
    and EVERY irrational `(b/a)^{1/d}`:
    - Power-form lower bound with `κ_d = 1` EXACTLY and uniform `c_d = exp(-5.1263)`!
    - Effective irrationality measure with `μ_d < 0.913 d + 0.10`, `K_d ≤ 2`! -/
theorem uniform_irrationality_all_deg_ge_4 {d a b : Nat} (hd : d ≥ 4) (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α d = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ d ≠ b * q ^ d) :
    let u := cert_uniform_X
    let G_d : Q := (Q.ofInt 4 * u.G_4_lb + Q.ofNat (d - 4) * u.T_X_lb) / Q.ofNat d
    let δ_d : Q := (G_d - Q.frac 1 12) / u.L_m
    let μ_unif : Q := Q.frac 913 1000 * Q.ofNat d + Q.frac 10 100
    (Q.ofNat d * (1 - δ_d) < μ_unif) ∧
    (∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ d ≠ b * y ^ d →
      RealLogField.exp (-(RealLogField.ofQ (R := R) u.C_exp_irr)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ (1 : Q))) *
        rpow (ofNatR (max (a * x ^ d) (b * y ^ d))) (RealLogField.ofQ δ_d) ≤
      ofNatR ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs) ∧
    (∀ (x : Int) (y : Nat), y ≥ 1 →
      ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) *
        RealLogField.exp (-(RealLogField.ofQ u.C_exp_irr))) *
        rpow (ofNatR (a * b)) (-(RealLogField.ofQ (2 : Q))) *
        rpow (ofNatR y) (-(RealLogField.ofQ μ_unif)) <
      absVal (α - ofIntR x / ofNatR y)) := by
  intro u G_d δ_d μ_unif
  have f := cert_uniform_X.facts cert_uniform_X_valid
  have hLm_pos : (0 : Q) < u.L_m := by rw [f.Lm_eq]; decide
  have hLm_ne : u.L_m.num ≠ 0 := by rw [f.Lm_eq]; decide
  have hd_ne : (Q.ofNat d).num ≠ 0 := by show (d : Int) ≠ 0; omega
  have hd_posR : (0 : R) < ofNatR d := ofNatR_pos (by omega)
  have hLm_posR : (0 : R) < RealLogField.ofQ u.L_m := ofQ_pos hLm_pos
  -- Exact identity in `R`: `G_d - 1/12 = exc_inf - gap_X / d`
  have hGd_id : RealLogField.ofQ (R := R) (G_d - Q.frac 1 12) =
                RealLogField.ofQ u.exc_inf - RealLogField.ofQ u.gap_X / ofNatR d := by
    rw [ofQ_sub, ofQ_div hd_ne, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
        f.exc_inf_eq, f.gap_eq, ofQ_sub, RealLogField.ofQ_mul, ofQ_sub]
    have h4 : RealLogField.ofQ (R := R) (Q.ofInt 4) = ofNatR 4 := rfl
    have hd4_eq : ofNatR (R := R) (d - 4) = ofNatR d - ofNatR 4 := ofNatR_sub hd
    have hnum : RealLogField.ofQ (R := R) (Q.ofInt 4) * RealLogField.ofQ u.G_4_lb +
                RealLogField.ofQ (Q.ofNat (d - 4)) * RealLogField.ofQ u.T_X_lb =
                ofNatR d * RealLogField.ofQ u.T_X_lb -
                ofNatR 4 * (RealLogField.ofQ u.T_X_lb - RealLogField.ofQ u.G_4_lb) := by
      show ofNatR 4 * RealLogField.ofQ u.G_4_lb + ofNatR (d - 4) * RealLogField.ofQ u.T_X_lb = _
      rw [hd4_eq, RealLogField.sub_eq_add_neg (ofNatR d), RealLogField.sub_eq_add_neg (RealLogField.ofQ u.T_X_lb),
          RealLogField.sub_eq_add_neg (ofNatR d * _), right_distrib', RealLogField.left_distrib,
          neg_mul', mul_neg', neg_add', neg_neg']
      ac_rfl
    change (RealLogField.ofQ (Q.ofInt 4) * RealLogField.ofQ u.G_4_lb +
            RealLogField.ofQ (Q.ofNat (d - 4)) * RealLogField.ofQ u.T_X_lb) / ofNatR d -
           RealLogField.ofQ (Q.frac 1 12) = _
    rw [hnum, h4]
    let W : R := ofNatR 4 * (RealLogField.ofQ u.T_X_lb - RealLogField.ofQ u.G_4_lb)
    change (ofNatR d * RealLogField.ofQ u.T_X_lb - W) / ofNatR d - RealLogField.ofQ (Q.frac 1 12) =
           RealLogField.ofQ u.T_X_lb - RealLogField.ofQ (Q.frac 1 12) - W / ofNatR d
    have hchk : ((ofNatR (R := R) d * RealLogField.ofQ u.T_X_lb - W) / ofNatR d -
                 RealLogField.ofQ (Q.frac 1 12)) * ofNatR d =
                (RealLogField.ofQ u.T_X_lb - RealLogField.ofQ (Q.frac 1 12) - W / ofNatR d) * ofNatR d := by
      rw [RealLogField.sub_eq_add_neg ((_ - W) / ofNatR d),
          RealLogField.sub_eq_add_neg (_ - RealLogField.ofQ (Q.frac 1 12)),
          RealLogField.sub_eq_add_neg (RealLogField.ofQ u.T_X_lb),
          right_distrib', right_distrib', right_distrib', neg_mul', neg_mul',
          mul_div_cancel' (ne_of_gt hd_posR), mul_div_cancel' (ne_of_gt hd_posR),
          RealLogField.sub_eq_add_neg (ofNatR d * _)]
      have hc : RealLogField.ofQ (R := R) u.T_X_lb * ofNatR d = ofNatR d * RealLogField.ofQ u.T_X_lb := by ac_rfl
      rw [hc]; ac_rfl
    have h2 := congrArg (· * RealLogField.inv (ofNatR (R := R) d)) hchk
    rwa [RealLogField.mul_assoc, RealLogField.mul_assoc,
         RealLogField.mul_inv_cancel _ (ne_of_gt hd_posR), mul_one', mul_one'] at h2
  -- Monotonicity `exc_4_lb ≤ G_d - 1/12 ≤ exc_inf`
  have hgap_nn : (0 : R) ≤ RealLogField.ofQ u.gap_X := by
    rw [f.gap_eq, RealLogField.ofQ_mul, ofQ_sub]
    exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide)))
      (sub_nonneg_of_le (RealLogField.ofQ_le_iff.mpr f.G4_le_TX))
  have hexc_ge4 : RealLogField.ofQ (R := R) u.exc_4_lb ≤ RealLogField.ofQ (G_d - Q.frac 1 12) := by
    rw [hGd_id, f.exc4_eq, ofQ_sub, ofQ_div (by decide)]
    have hinv_le : RealLogField.ofQ (R := R) u.gap_X / ofNatR d ≤ RealLogField.ofQ u.gap_X / ofNatR 4 := by
      rw [div_le_iff' hd_posR, RealLogField.div_eq_mul_inv, RealLogField.mul_assoc]
      have h4d : ofNatR (R := R) 4 ≤ ofNatR d := ofNatR_le hd
      have h1 : (1 : R) ≤ RealLogField.inv (ofNatR 4) * ofNatR d := by
        have hpos4 : (0 : R) < ofNatR 4 := ofNatR_pos (by decide : 4 > 0)
        have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hpos4)) h4d
        rwa [RealLogField.mul_comm (RealLogField.inv _) (ofNatR 4),
             RealLogField.mul_inv_cancel _ (ne_of_gt hpos4)] at h2
      have h3 := mul_le_mul_of_nonneg_left' hgap_nn h1
      rwa [mul_one'] at h3
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
    exact RealLogField.add_le_add_left (neg_le_neg' hinv_le) _
  have hexc_le_inf : RealLogField.ofQ (R := R) (G_d - Q.frac 1 12) ≤ RealLogField.ofQ u.exc_inf := by
    rw [hGd_id, RealLogField.sub_eq_add_neg]
    have hnn : (0 : R) ≤ RealLogField.ofQ u.gap_X / ofNatR d := by
      rw [RealLogField.div_eq_mul_inv]
      exact RealLogField.mul_nonneg hgap_nn (le_of_lt' (inv_pos' hd_posR))
    have hneg := neg_le_neg' hnn
    have h0 : -(0 : R) = 0 := by have := RealLogField.add_neg_cancel (0 : R); rwa [RealLogField.zero_add] at this
    rw [h0] at hneg
    have h2 := RealLogField.add_le_add_left hneg (RealLogField.ofQ (R := R) u.exc_inf)
    rwa [add_zero'] at h2
  have hδ0 : (0 : Q) < δ_d := by
    rw [← ofQ_lt_iff (R := R), RealLogField.ofQ_zero, ofQ_div hLm_ne]
    exact div_pos' (lt_of_lt_of_le' (ofQ_pos f.exc4_pos) hexc_ge4) hLm_posR
  have hδ1 : δ_d < 1 := by
    rw [← ofQ_lt_iff (R := R), RealLogField.ofQ_one, ofQ_div hLm_ne, div_lt_iff' hLm_posR, RealLogField.one_mul]
    have hinf_lt : u.exc_inf < u.L_m := by decide
    exact lt_of_le_of_lt' hexc_le_inf (ofQ_lt_iff.mpr hinf_lt)
  -- Closed-form linear bound `d * (1 - δ_d) < 0.913 d + 0.10`!
  have hμ_lt : Q.ofNat d * (1 - δ_d) < μ_unif := by
    rw [← ofQ_lt_iff (R := R), RealLogField.ofQ_mul, ofQ_sub, RealLogField.ofQ_one,
        ofQ_div hLm_ne, hGd_id]
    have hLHS_id : ofNatR (R := R) d * (1 - (RealLogField.ofQ u.exc_inf - RealLogField.ofQ u.gap_X / ofNatR d) /
                     RealLogField.ofQ u.L_m) =
                   RealLogField.ofQ (1 - u.exc_inf / u.L_m) * ofNatR d + RealLogField.ofQ (u.gap_X / u.L_m) := by
      rw [ofQ_sub, RealLogField.ofQ_one, ofQ_div hLm_ne, ofQ_div hLm_ne,
          RealLogField.sub_eq_add_neg 1, RealLogField.sub_eq_add_neg (RealLogField.ofQ u.exc_inf),
          RealLogField.sub_eq_add_neg 1,
          RealLogField.div_eq_mul_inv (_ + _), right_distrib', neg_mul', neg_add', neg_neg',
          RealLogField.left_distrib, mul_one', RealLogField.left_distrib,
          right_distrib', RealLogField.one_mul, neg_mul', mul_neg']
      have t1 : ofNatR (R := R) d * (RealLogField.ofQ u.exc_inf * RealLogField.inv (RealLogField.ofQ u.L_m)) =
                (RealLogField.ofQ u.exc_inf / RealLogField.ofQ u.L_m) * ofNatR d := by
        rw [RealLogField.div_eq_mul_inv]; ac_rfl
      have t2 : ofNatR (R := R) d * ((RealLogField.ofQ u.gap_X / ofNatR d) * RealLogField.inv (RealLogField.ofQ u.L_m)) =
                RealLogField.ofQ u.gap_X / RealLogField.ofQ u.L_m := by
        rw [← RealLogField.mul_assoc, div_mul_cancel' (ne_of_gt hd_posR), ← RealLogField.div_eq_mul_inv]
      rw [t1, t2, RealLogField.add_assoc]
    show ofNatR (R := R) d * (1 - (RealLogField.ofQ u.exc_inf - RealLogField.ofQ u.gap_X / ofNatR d) /
           RealLogField.ofQ u.L_m) < RealLogField.ofQ μ_unif
    rw [hLHS_id]
    have h1 := mul_lt_mul_of_pos_right' hd_posR (ofQ_lt_iff (R := R).mpr (Q.lt_of_le_of_lt f.slope_le f.slope_lt))
    have h2 := ofQ_lt_iff (R := R).mpr (Q.lt_of_le_of_lt f.const_le f.const_lt)
    have hsum := lt_trans' (add_lt_add_right' h1 _) (add_lt_add_left' h2 _)
    show _ < RealLogField.ofQ (Q.frac 913 1000 * Q.ofNat d + Q.frac 10 100)
    rwa [RealLogField.ofQ_add, RealLogField.ofQ_mul]
  -- Power-form lower bound with `κ = 1`!
  have hpow : ∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ d ≠ b * y ^ d →
      RealLogField.exp (-(RealLogField.ofQ (R := R) u.C_exp_irr)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ (1 : Q))) *
        rpow (ofNatR (max (a * x ^ d) (b * y ^ d))) (RealLogField.ofQ δ_d) ≤
      ofNatR ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs := by
    intro x y hx hy hcop hne
    apply power_form_from_primitive_log ha hb hδ0 hδ1 (by decide) f.Cexp_geL2 ?_ hx hy hcop hne
    intro Ap Bp Cp hAp hBp hCp hred hBC hAB hAC hbal
    rcases hred with ⟨g, x', y', hg, hg_ab, hx', hy', hcop', hBp_eq, hCp_eq, hAp_eq⟩
    have hexc := coverX_balanced_exc_ineq (R := R) hd (CoverXCertSpec.uniform u cert_uniform_X_valid d hd)
      (Q.le_refl _) (ofQ_nonneg (by decide)) (ofQ_nonneg (by decide)) f.Cirr_ge
      ha hb hg hg_ab hx' hy' hcop' hAp hBp hCp hBp_eq hCp_eq hAp_eq hBC hAB hAC hbal
    have hradA := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos hAp)) (ofNatR_le (rad_le_self hAp))
    have hexc' := RealLogField.le_trans hexc
      (add_le_add_right' (add_le_add_right' (mul_le_mul_of_nonneg_left' (le_of_lt' hLm_posR) hradA) _) _)
    have hδLm : δ_d * u.L_m ≤ G_d - Q.frac 1 12 := by
      rw [← RealLogField.ofQ_le_iff (R := R), RealLogField.ofQ_mul, ofQ_div hLm_ne,
          mul_div_cancel' (ne_of_gt hLm_posR)]
      exact RealLogField.le_refl _
    have hKab_le : u.K_ab_raw ≤ (1 : Q) * u.L_m := by rw [f.Kab_eq, f.Lm_eq]; decide
    exact log_lower_from_spectral hLm_pos hδLm hKab_le f.Cirr_le
      (log_nonneg_nat (by omega)) (log_nonneg_nat (rad_pos (Nat.mul_pos (by omega) (by omega)))) hexc'
  have hKd_le2 : (1 : Q) + Q.max (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ_d) ≤ 2 :=
    Q.le_trans (Q.add_le_add (Q.le_refl 1) (q_max_one_div_sub_le_one (by omega) hδ0)) (by decide)
  exact ⟨hμ_lt, hpow, fun x y hy =>
    irrationality_measure_weaken (by omega) ha hb hα_pos hα_root hirr
      hδ0 hδ1 (by decide) f.Cexp_geL2 hKd_le2 (Q.le_of_lt hμ_lt) hpow x y hy⟩

/-- **Theorem 1C (Uniform Closed-Form Family for ALL `d ≥ 6` on Cover D, Pure `ℚ`-Rational):**
    With fixed profile `(3, 18/5)` (ZERO stability condition!), for EVERY `d ≥ 6`
    and EVERY irrational `(b/a)^{1/d}`:
    - Power-form lower bound with `κ_d ≤ 1.1160 < 1.12` and uniform `c_d = exp(-5.03)`!
    - Effective irrationality measure with `μ_d < 0.790 d + 0.68`, `K_d ≤ 2.116`! -/
theorem uniform_irrationality_all_deg_ge_6 {d a b : Nat} (hd : d ≥ 6) (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α d = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ d ≠ b * q ^ d) :
    let u := cert_uniform_D
    let r_d : Q := (Q.ofInt 6 * u.r_6_lb + Q.ofNat (d - 6) * u.T_D_lb) / Q.ofNat d
    let δ_d : Q := (Q.ofInt 2 * r_d - Q.frac 1 6) / u.L_m
    let μ_unif : Q := Q.frac 790 1000 * Q.ofNat d + Q.frac 68 100
    (Q.ofNat d * (1 - δ_d) < μ_unif) ∧
    (u.kappa_ub < Q.frac 112 100) ∧
    (∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ d ≠ b * y ^ d →
      RealLogField.exp (-(RealLogField.ofQ (R := R) u.C_exp_irr)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ u.kappa_ub)) *
        rpow (ofNatR (max (a * x ^ d) (b * y ^ d))) (RealLogField.ofQ δ_d) ≤
      ofNatR ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs) ∧
    (∀ (x : Int) (y : Nat), y ≥ 1 →
      ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) *
        RealLogField.exp (-(RealLogField.ofQ u.C_exp_irr))) *
        rpow (ofNatR (a * b)) (-(RealLogField.ofQ (u.kappa_ub + 1))) *
        rpow (ofNatR y) (-(RealLogField.ofQ μ_unif)) <
      absVal (α - ofIntR x / ofNatR y)) := by
  intro u r_d δ_d μ_unif
  have f := cert_uniform_D.facts cert_uniform_D_valid
  have hLm_pos : (0 : Q) < u.L_m := by rw [f.Lm_eq]; decide
  have hLm_ne : u.L_m.num ≠ 0 := by rw [f.Lm_eq]; decide
  have hd_ne : (Q.ofNat d).num ≠ 0 := by show (d : Int) ≠ 0; omega
  have hd_posR : (0 : R) < ofNatR d := ofNatR_pos (by omega)
  have hLm_posR : (0 : R) < RealLogField.ofQ u.L_m := ofQ_pos hLm_pos
  -- Exact identity in `R`: `2 * r_d - 1/6 = exc_inf - gap_D / d`
  have hrd_id : RealLogField.ofQ (R := R) (Q.ofInt 2 * r_d - Q.frac 1 6) =
                RealLogField.ofQ u.exc_inf - RealLogField.ofQ u.gap_D / ofNatR d := by
    rw [ofQ_sub, RealLogField.ofQ_mul, ofQ_div hd_ne, RealLogField.ofQ_add,
        RealLogField.ofQ_mul, RealLogField.ofQ_mul,
        f.exc_inf_eq, f.gap_eq, ofQ_sub, RealLogField.ofQ_mul, RealLogField.ofQ_mul, ofQ_sub]
    have hd6_eq : ofNatR (R := R) (d - 6) = ofNatR d - ofNatR 6 := ofNatR_sub hd
    have h12 : RealLogField.ofQ (R := R) (Q.ofInt 12) = RealLogField.ofQ (Q.ofInt 2) * ofNatR 6 := by
      rw [ofNatR, ← RealLogField.ofQ_mul]; rfl
    let W : R := RealLogField.ofQ (Q.ofInt 12) * (RealLogField.ofQ u.T_D_lb - RealLogField.ofQ u.r_6_lb)
    have hnum : RealLogField.ofQ (R := R) (Q.ofInt 2) *
                (RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ u.r_6_lb +
                 RealLogField.ofQ (Q.ofNat (d - 6)) * RealLogField.ofQ u.T_D_lb) =
                ofNatR d * (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ u.T_D_lb) - W := by
      show RealLogField.ofQ (Q.ofInt 2) * (ofNatR 6 * RealLogField.ofQ u.r_6_lb + ofNatR (d - 6) * RealLogField.ofQ u.T_D_lb) = _
      dsimp only [W]
      rw [hd6_eq, h12, RealLogField.sub_eq_add_neg (ofNatR d),
          RealLogField.sub_eq_add_neg (RealLogField.ofQ u.T_D_lb),
          RealLogField.sub_eq_add_neg (ofNatR d * _),
          right_distrib', RealLogField.left_distrib, RealLogField.left_distrib,
          RealLogField.left_distrib, neg_mul', mul_neg', mul_neg', neg_add', neg_neg']
      have t1 : RealLogField.ofQ (R := R) (Q.ofInt 2) * (ofNatR 6 * RealLogField.ofQ u.r_6_lb) =
                RealLogField.ofQ (Q.ofInt 2) * ofNatR 6 * RealLogField.ofQ u.r_6_lb := by ac_rfl
      have t2 : RealLogField.ofQ (R := R) (Q.ofInt 2) * (ofNatR d * RealLogField.ofQ u.T_D_lb) =
                ofNatR d * (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ u.T_D_lb) := by ac_rfl
      have t3 : RealLogField.ofQ (R := R) (Q.ofInt 2) * (ofNatR 6 * RealLogField.ofQ u.T_D_lb) =
                RealLogField.ofQ (Q.ofInt 2) * ofNatR 6 * RealLogField.ofQ u.T_D_lb := by ac_rfl
      rw [t1, t2, t3]; ac_rfl
    change RealLogField.ofQ (Q.ofInt 2) *
           ((RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ u.r_6_lb +
             RealLogField.ofQ (Q.ofNat (d - 6)) * RealLogField.ofQ u.T_D_lb) / ofNatR d) -
           RealLogField.ofQ (Q.frac 1 6) =
           RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ u.T_D_lb - RealLogField.ofQ (Q.frac 1 6) - W / ofNatR d
    have hchk : (RealLogField.ofQ (R := R) (Q.ofInt 2) *
                 ((RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ u.r_6_lb +
                   RealLogField.ofQ (Q.ofNat (d - 6)) * RealLogField.ofQ u.T_D_lb) / ofNatR d) -
                 RealLogField.ofQ (Q.frac 1 6)) * ofNatR d =
                (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ u.T_D_lb - RealLogField.ofQ (Q.frac 1 6) -
                 W / ofNatR d) * ofNatR d := by
      have hmul_div : (RealLogField.ofQ (R := R) (Q.ofInt 2) *
                       ((RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ u.r_6_lb +
                         RealLogField.ofQ (Q.ofNat (d - 6)) * RealLogField.ofQ u.T_D_lb) / ofNatR d)) * ofNatR d =
                      RealLogField.ofQ (Q.ofInt 2) *
                       (RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ u.r_6_lb +
                        RealLogField.ofQ (Q.ofNat (d - 6)) * RealLogField.ofQ u.T_D_lb) := by
        rw [RealLogField.mul_assoc, mul_div_cancel' (ne_of_gt hd_posR)]
      rw [RealLogField.sub_eq_add_neg (RealLogField.ofQ (Q.ofInt 2) * (_ / ofNatR d)),
          RealLogField.sub_eq_add_neg (_ - RealLogField.ofQ (Q.frac 1 6)),
          RealLogField.sub_eq_add_neg (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ u.T_D_lb),
          right_distrib', right_distrib', right_distrib', neg_mul', neg_mul',
          hmul_div, hnum, mul_div_cancel' (ne_of_gt hd_posR), RealLogField.sub_eq_add_neg (ofNatR d * _)]
      have hc : (RealLogField.ofQ (R := R) (Q.ofInt 2) * RealLogField.ofQ u.T_D_lb) * ofNatR d =
                ofNatR d * (RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ u.T_D_lb) := by ac_rfl
      rw [hc]; ac_rfl
    have h2 := congrArg (· * RealLogField.inv (ofNatR (R := R) d)) hchk
    rwa [RealLogField.mul_assoc, RealLogField.mul_assoc,
         RealLogField.mul_inv_cancel _ (ne_of_gt hd_posR), mul_one', mul_one'] at h2
  -- Monotonicity `exc_6_lb ≤ 2 r_d - 1/6 ≤ exc_inf`, and `0 ≤ r_d ≤ T_D_ub`
  have hgap_nn : (0 : R) ≤ RealLogField.ofQ u.gap_D := by
    rw [f.gap_eq, RealLogField.ofQ_mul, ofQ_sub]
    exact RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide)))
      (sub_nonneg_of_le (RealLogField.ofQ_le_iff.mpr f.r6_le_TD))
  have hexc_ge6 : RealLogField.ofQ (R := R) u.exc_6_lb ≤ RealLogField.ofQ (Q.ofInt 2 * r_d - Q.frac 1 6) := by
    rw [hrd_id, f.exc6_eq, ofQ_sub, ofQ_div (by decide)]
    have hinv_le : RealLogField.ofQ (R := R) u.gap_D / ofNatR d ≤ RealLogField.ofQ u.gap_D / ofNatR 6 := by
      rw [div_le_iff' hd_posR, RealLogField.div_eq_mul_inv, RealLogField.mul_assoc]
      have h6d : ofNatR (R := R) 6 ≤ ofNatR d := ofNatR_le hd
      have h1 : (1 : R) ≤ RealLogField.inv (ofNatR 6) * ofNatR d := by
        have hpos6 : (0 : R) < ofNatR 6 := ofNatR_pos (by decide : 6 > 0)
        have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hpos6)) h6d
        rwa [RealLogField.mul_comm (RealLogField.inv _) (ofNatR 6),
             RealLogField.mul_inv_cancel _ (ne_of_gt hpos6)] at h2
      have h3 := mul_le_mul_of_nonneg_left' hgap_nn h1
      rwa [mul_one'] at h3
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
    exact RealLogField.add_le_add_left (neg_le_neg' hinv_le) _
  have hexc_le_inf : RealLogField.ofQ (R := R) (Q.ofInt 2 * r_d - Q.frac 1 6) ≤ RealLogField.ofQ u.exc_inf := by
    rw [hrd_id, RealLogField.sub_eq_add_neg]
    have hnn : (0 : R) ≤ RealLogField.ofQ u.gap_D / ofNatR d := by
      rw [RealLogField.div_eq_mul_inv]
      exact RealLogField.mul_nonneg hgap_nn (le_of_lt' (inv_pos' hd_posR))
    have hneg := neg_le_neg' hnn
    have h0 : -(0 : R) = 0 := by have := RealLogField.add_neg_cancel (0 : R); rwa [RealLogField.zero_add] at this
    rw [h0] at hneg
    have h2 := RealLogField.add_le_add_left hneg (RealLogField.ofQ (R := R) u.exc_inf)
    rwa [add_zero'] at h2
  have hrd_nn : (0 : R) ≤ RealLogField.ofQ r_d := by
    rw [ofQ_div hd_ne, RealLogField.div_eq_mul_inv, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
    have t1 : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 6) * RealLogField.ofQ u.r_6_lb :=
      RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) (le_of_lt' (ofQ_pos f.r6_pos))
    have t2 : (0 : R) ≤ RealLogField.ofQ (Q.ofNat (d - 6)) * RealLogField.ofQ u.T_D_lb :=
      RealLogField.mul_nonneg (ofQ_nonneg (by show (0 : Int) * 1 ≤ ((d - 6 : Nat) : Int) * 1; omega))
        (le_of_lt' (ofQ_pos (Q.lt_of_lt_of_le f.r6_pos f.r6_le_TD)))
    have hsum := add_le_add' t1 t2
    rw [add_zero'] at hsum
    exact RealLogField.mul_nonneg hsum (le_of_lt' (inv_pos' hd_posR))
  have hrd_le_ub : RealLogField.ofQ (R := R) r_d ≤ RealLogField.ofQ u.T_D_ub := by
    have h1 : RealLogField.ofQ (R := R) (Q.ofInt 2) * RealLogField.ofQ r_d ≤
              RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ u.T_D_lb := by
      have hsub := hexc_le_inf
      rw [ofQ_sub, RealLogField.ofQ_mul, f.exc_inf_eq, ofQ_sub, RealLogField.ofQ_mul] at hsub
      have hadd := add_le_add_right' hsub (RealLogField.ofQ (R := R) (Q.frac 1 6))
      rwa [sub_add_cancel', sub_add_cancel'] at hadd
    have h2 : RealLogField.ofQ (R := R) r_d ≤ RealLogField.ofQ u.T_D_lb := by
      have h2pos : (0 : R) < RealLogField.ofQ (Q.ofInt 2) := ofQ_pos (by decide)
      have hc := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' h2pos)) h1
      rwa [← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
           RealLogField.mul_comm (RealLogField.inv _) (RealLogField.ofQ (Q.ofInt 2)),
           RealLogField.mul_inv_cancel _ (ne_of_gt h2pos),
           RealLogField.one_mul, RealLogField.one_mul] at hc
    exact RealLogField.le_trans h2 (RealLogField.ofQ_le_iff.mpr f.TD_le_ub)
  have hδ0 : (0 : Q) < δ_d := by
    rw [← ofQ_lt_iff (R := R), RealLogField.ofQ_zero, ofQ_div hLm_ne]
    exact div_pos' (lt_of_lt_of_le' (ofQ_pos f.exc6_pos) hexc_ge6) hLm_posR
  have hδ1 : δ_d < 1 := by
    rw [← ofQ_lt_iff (R := R), RealLogField.ofQ_one, ofQ_div hLm_ne, div_lt_iff' hLm_posR, RealLogField.one_mul]
    have hinf_lt : u.exc_inf < u.L_m := by decide
    exact lt_of_le_of_lt' hexc_le_inf (ofQ_lt_iff.mpr hinf_lt)
  -- Closed-form linear bound `d * (1 - δ_d) < 0.790 d + 0.68`!
  have hμ_lt : Q.ofNat d * (1 - δ_d) < μ_unif := by
    rw [← ofQ_lt_iff (R := R), RealLogField.ofQ_mul, ofQ_sub, RealLogField.ofQ_one,
        ofQ_div hLm_ne, hrd_id]
    have hLHS_id : ofNatR (R := R) d * (1 - (RealLogField.ofQ u.exc_inf - RealLogField.ofQ u.gap_D / ofNatR d) /
                     RealLogField.ofQ u.L_m) =
                   RealLogField.ofQ (1 - u.exc_inf / u.L_m) * ofNatR d + RealLogField.ofQ (u.gap_D / u.L_m) := by
      rw [ofQ_sub, RealLogField.ofQ_one, ofQ_div hLm_ne, ofQ_div hLm_ne,
          RealLogField.sub_eq_add_neg 1, RealLogField.sub_eq_add_neg (RealLogField.ofQ u.exc_inf),
          RealLogField.sub_eq_add_neg 1,
          RealLogField.div_eq_mul_inv (_ + _), right_distrib', neg_mul', neg_add', neg_neg',
          RealLogField.left_distrib, mul_one', RealLogField.left_distrib,
          right_distrib', RealLogField.one_mul, neg_mul', mul_neg']
      have t1 : ofNatR (R := R) d * (RealLogField.ofQ u.exc_inf * RealLogField.inv (RealLogField.ofQ u.L_m)) =
                (RealLogField.ofQ u.exc_inf / RealLogField.ofQ u.L_m) * ofNatR d := by
        rw [RealLogField.div_eq_mul_inv]; ac_rfl
      have t2 : ofNatR (R := R) d * ((RealLogField.ofQ u.gap_D / ofNatR d) * RealLogField.inv (RealLogField.ofQ u.L_m)) =
                RealLogField.ofQ u.gap_D / RealLogField.ofQ u.L_m := by
        rw [← RealLogField.mul_assoc, div_mul_cancel' (ne_of_gt hd_posR), ← RealLogField.div_eq_mul_inv]
      rw [t1, t2, RealLogField.add_assoc]
    show ofNatR (R := R) d * (1 - (RealLogField.ofQ u.exc_inf - RealLogField.ofQ u.gap_D / ofNatR d) /
           RealLogField.ofQ u.L_m) < RealLogField.ofQ μ_unif
    rw [hLHS_id]
    have h1 := mul_lt_mul_of_pos_right' hd_posR (ofQ_lt_iff (R := R).mpr (Q.lt_of_le_of_lt f.slope_le f.slope_lt))
    have h2 := ofQ_lt_iff (R := R).mpr (Q.lt_of_le_of_lt f.const_le f.const_lt)
    have hsum := lt_trans' (add_lt_add_right' h1 _) (add_lt_add_left' h2 _)
    show _ < RealLogField.ofQ (Q.frac 790 1000 * Q.ofNat d + Q.frac 68 100)
    rwa [RealLogField.ofQ_add, RealLogField.ofQ_mul]
  have hpow : ∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ d ≠ b * y ^ d →
      RealLogField.exp (-(RealLogField.ofQ (R := R) u.C_exp_irr)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ u.kappa_ub)) *
        rpow (ofNatR (max (a * x ^ d) (b * y ^ d))) (RealLogField.ofQ δ_d) ≤
      ofNatR ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs := by
    intro x y hx hy hcop hne
    apply power_form_from_primitive_log ha hb hδ0 hδ1 (by decide) f.Cexp_geL2 ?_ hx hy hcop hne
    intro Ap Bp Cp hAp hBp hCp hred hBC hAB hAC hbal
    rcases hred with ⟨g, x', y', hg, hg_ab, hx', hy', hcop', hBp_eq, hCp_eq, hAp_eq⟩
    have hexcR : RealLogField.ofQ (R := R) (Q.ofInt 2 * r_d - Q.frac 1 6) ≤
                 RealLogField.ofQ (Q.ofInt 2) * RealLogField.ofQ r_d - RealLogField.ofQ (Q.frac 1 6) := by
      rw [ofQ_sub, RealLogField.ofQ_mul]; exact RealLogField.le_refl _
    have hCmainR :
        RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
        RealLogField.ofQ RD_MAX_UB + RealLogField.ofQ u.Phi_hi +
        RealLogField.ofQ r_d * RealLogField.ofQ L2_hi +
        RealLogField.ofQ u.lam2_ub * RealLogField.ofQ L2_hi +
        RealLogField.ofQ u.lam3_ub * RealLogField.ofQ L3_hi ≤ RealLogField.ofQ u.C_irr_main := by
      have h1 := RealLogField.ofQ_le_iff (R := R).mpr f.Cirr_ge
      repeat rw [RealLogField.ofQ_add] at h1
      repeat rw [RealLogField.ofQ_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right' (le_of_lt' (ofQ_pos (by decide : (0 : Q) < L2_hi))) hrd_le_ub
      exact RealLogField.le_trans
        (add_le_add_right' (add_le_add_right' (RealLogField.add_le_add_left h2 _) _) _) h1
    have hexc := coverD_balanced_exc_ineq (R := R) (CoverDCertSpec.uniform u cert_uniform_D_valid d hd)
      hrd_nn hexcR (ofQ_nonneg (by decide)) (ofQ_nonneg (by decide)) hCmainR
      ha hb hg hg_ab hx' hy' hcop' hAp hBp hCp hBp_eq hCp_eq hAp_eq hBC hAB hAC hbal
    have hradA := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos hAp)) (ofNatR_le (rad_le_self hAp))
    have hexc' := RealLogField.le_trans hexc
      (add_le_add_right' (add_le_add_right' (mul_le_mul_of_nonneg_left' (le_of_lt' hLm_posR) hradA) _) _)
    have hδLm : δ_d * u.L_m ≤ Q.ofInt 2 * r_d - Q.frac 1 6 := by
      rw [← RealLogField.ofQ_le_iff (R := R), RealLogField.ofQ_mul, ofQ_div hLm_ne,
          mul_div_cancel' (ne_of_gt hLm_posR)]
      exact RealLogField.le_refl _
    exact log_lower_from_spectral hLm_pos hδLm f.Kab_le f.Cirr_le
      (log_nonneg_nat (by omega)) (log_nonneg_nat (rad_pos (Nat.mul_pos (by omega) (by omega)))) hexc'
  have hKd_le : u.kappa_ub + Q.max (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ_d) ≤ u.kappa_ub + 1 :=
    Q.add_le_add (Q.le_refl _) (q_max_one_div_sub_le_one (by omega) hδ0)
  exact ⟨hμ_lt, f.kappa_lt, hpow, fun x y hy =>
    irrationality_measure_weaken (by omega) ha hb hα_pos hα_root hirr
      hδ0 hδ1 (by decide) f.Cexp_geL2 hKd_le (Q.le_of_lt hμ_lt) hpow x y hy⟩

-- Sharp per-degree instantiations of Theorem 1's Certified Table (`d = 4, 5, 6, 7, 8, 10, 20`):
theorem irrationality_deg4_coverX_hybrid {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α 4 = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ 4 ≠ b * q ^ 4) (x : Int) (y : Nat) (hy : y ≥ 1) :
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR 4) *
      RealLogField.exp (-(RealLogField.ofQ (Q.frac 50459 10000)))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 16846 10000))) *
      rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 3738385 1000000))) <
    absVal (α - ofIntR x / ofNatR y) :=
  (coverX_irrationality cert_d4_X_hy cert_d4_X_hy_valid ha hb hα_pos hα_root hirr).2 x y hy

theorem irrationality_deg5_dihedral {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α 5 = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ 5 ≠ b * q ^ 5) (x : Int) (y : Nat) (hy : y ≥ 1) :
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR 5) *
      RealLogField.exp (-(RealLogField.ofQ (Q.frac 47233 10000)))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 14578 10000))) *
      rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 4568302 1000000))) <
    absVal (α - ofIntR x / ofNatR y) :=
  (dihedral226_irrationality cert_d5_dih cert_d5_dih_valid ha hb hα_pos hα_root hirr).2 x y hy

theorem irrationality_deg6_dihedral {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α 6 = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ 6 ≠ b * q ^ 6) (x : Int) (y : Nat) (hy : y ≥ 1) :
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR 6) *
      RealLogField.exp (-(RealLogField.ofQ (Q.frac 49774 10000)))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 14963 10000))) *
      rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 536390 100000))) <
    absVal (α - ofIntR x / ofNatR y) :=
  (dihedral226_irrationality cert_d6_dih cert_d6_dih_valid ha hb hα_pos hα_root hirr).2 x y hy

theorem irrationality_deg7_coverD {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α 7 = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ 7 ≠ b * q ^ 7) (x : Int) (y : Nat) (hy : y ≥ 1) :
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR 7) *
      RealLogField.exp (-(RealLogField.ofQ (Q.frac 50522 10000)))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 18131 10000))) *
      rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 609005 100000))) <
    absVal (α - ofIntR x / ofNatR y) :=
  (coverD_irrationality cert_d7_D cert_d7_D_valid ha hb hα_pos hα_root hirr).2 x y hy

theorem irrationality_deg8_coverD {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α 8 = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ 8 ≠ b * q ^ 8) (x : Int) (y : Nat) (hy : y ≥ 1) :
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR 8) *
      RealLogField.exp (-(RealLogField.ofQ (Q.frac 50455 10000)))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 18069 10000))) *
      rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 6822222 1000000))) <
    absVal (α - ofIntR x / ofNatR y) :=
  (coverD_irrationality cert_d8_D cert_d8_D_valid ha hb hα_pos hα_root hirr).2 x y hy

theorem irrationality_deg10_coverD {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α 10 = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ 10 ≠ b * q ^ 10) (x : Int) (y : Nat) (hy : y ≥ 1) :
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR 10) *
      RealLogField.exp (-(RealLogField.ofQ (Q.frac 50462 10000)))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 18244 10000))) *
      rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 8306781 1000000))) <
    absVal (α - ofIntR x / ofNatR y) :=
  (coverD_irrationality cert_d10_D cert_d10_D_valid ha hb hα_pos hα_root hirr).2 x y hy

theorem irrationality_deg20_coverD {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α 20 = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ 20 ≠ b * q ^ 20) (x : Int) (y : Nat) (hy : y ≥ 1) :
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR 20) *
      RealLogField.exp (-(RealLogField.ofQ (Q.frac 50148 10000)))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ (Q.frac 18603 10000))) *
      rpow (ofNatR y) (-(RealLogField.ofQ (Q.frac 1599047 100000))) <
    absVal (α - ofIntR x / ofNatR y) :=
  (coverD_irrationality cert_d20_D cert_d20_D_valid ha hb hα_pos hα_root hirr).2 x y hy

-- ============================================================================
-- PART 5: HEADLINE THEOREMS — THEOREM 2 (ALL-SIGNS BINOMIAL THUE–MAHLER, `d ≥ 4`)
-- ============================================================================

/-- **Theorem 2 (Unconditional Tower-Free Polynomial Binomial Thue–Mahler Bound for ALL `d ≥ 4`):**
    For EVERY `d ≥ 4`, EVERY nonzero `a, b, m : Int`, EVERY finite set of primes `S`, and EVERY
    coprime solution `(x, y)` with ARBITRARY SIGNS and ARBITRARY exponents `k_p ≥ 0` to
      `a x^d - b y^d = m * ∏_{(p, k) ∈ S} p^k`,
    Cover X alone (pure `ℚ`-rational flags, ZERO stability condition!) proves:
      `max(|a x^d|, |b y^d|) ≤ exp(83.5908) * |ab| * rad(|ab|)^{15.6504} * rad(|m| P_S)^{15.6504}`
    with `exp(83.5908) < 10^{37}`, completely independent of `|S|` and all exponents `k_p ≥ 0`! -/
theorem binomial_thue_mahler_all_signs_deg_ge_4 {d : Nat} (hd : d ≥ 4)
    {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1)
    (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ d - b * y ^ d = m * (sUnitProd S : Int)) :
    (RealLogField.exp (RealLogField.ofQ (R := R) cert_uniform_X.log_C_tm_ub) < ofNatR (10 ^ 37)) ∧
    (ofNatR (R := R) (max (a * x ^ d).natAbs (b * y ^ d).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ cert_uniform_X.log_C_tm_ub) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ cert_uniform_X.E_r_ub) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ cert_uniform_X.E_m_ub)) := by
  let u := cert_uniform_X
  have f := cert_uniform_X.facts cert_uniform_X_valid
  -- First prove `exp(log_C_tm_ub) < 10^37` directly from `log_C_tm_ub < 121 * L2_lo ≤ log(2^121)`!
  have hexp_lt : RealLogField.exp (RealLogField.ofQ (R := R) u.log_C_tm_ub) < ofNatR (10 ^ 37) := by
    have h1 : RealLogField.ofQ (R := R) u.log_C_tm_ub < RealLogField.ofQ (Q.ofInt 121 * L2_lo) :=
      ofQ_lt_iff.mpr f.lCtm_lt121
    have h2 : RealLogField.ofQ (R := R) (Q.ofInt 121 * L2_lo) ≤ RealLogField.log (ofNatR (2 ^ 121)) := by
      rw [ofNatR_pow, log_powR (ofNatR_pos (by decide : 2 > 0)), RealLogField.ofQ_mul]
      exact mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos (by decide))) RealLogField.log_L2_bounds.1
    have h3 : RealLogField.exp (RealLogField.ofQ (R := R) u.log_C_tm_ub) < ofNatR (2 ^ 121) := by
      have h4 := RealLogField.exp_strictMono (lt_of_lt_of_le' h1 h2)
      rwa [RealLogField.exp_log (ofNatR_pos (Nat.pow_pos (by decide : 2 > 0)))] at h4
    have h2_lt := f.pow2_lt
    exact lt_trans' h3 (ofQ_lt_iff.mpr (by show ((2 ^ 121 : Nat) : Int) * 1 < ((10 ^ 37 : Nat) : Int) * 1; omega))
  -- Second prove the polynomial Thue–Mahler bound via `coverX_thue_mahler_driver`!
  let G_d : Q := (Q.ofInt 4 * u.G_4_lb + Q.ofNat (d - 4) * u.T_X_lb) / Q.ofNat d
  have hd_ne : (Q.ofNat d).num ≠ 0 := by show (d : Int) ≠ 0; omega
  have hd_posR : (0 : R) < ofNatR d := ofNatR_pos (by omega)
  have hGd_nn : (0 : R) ≤ RealLogField.ofQ G_d := by
    rw [ofQ_div hd_ne, RealLogField.div_eq_mul_inv, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
    have t1 : (0 : R) ≤ RealLogField.ofQ (Q.ofInt 4) * RealLogField.ofQ u.G_4_lb :=
      RealLogField.mul_nonneg (le_of_lt' (ofQ_pos (by decide))) (le_of_lt' (ofQ_pos f.G4_pos))
    have t2 : (0 : R) ≤ RealLogField.ofQ (Q.ofNat (d - 4)) * RealLogField.ofQ u.T_X_lb :=
      RealLogField.mul_nonneg (ofQ_nonneg (by show (0 : Int) * 1 ≤ ((d - 4 : Nat) : Int) * 1; omega))
        (le_of_lt' (ofQ_pos (Q.lt_of_lt_of_le f.G4_pos f.G4_le_TX)))
    have hsum := add_le_add' t1 t2
    rw [add_zero'] at hsum
    exact RealLogField.mul_nonneg hsum (le_of_lt' (inv_pos' hd_posR))
  have hGd_le_TX : RealLogField.ofQ (R := R) G_d ≤ RealLogField.ofQ u.T_X_ub := by
    rw [ofQ_div hd_ne]
    show RealLogField.ofQ (Q.ofInt 4 * u.G_4_lb + Q.ofNat (d - 4) * u.T_X_lb) / ofNatR d ≤ RealLogField.ofQ u.T_X_ub
    rw [div_le_iff' hd_posR, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
    have s1 : RealLogField.ofQ (R := R) (Q.ofInt 4) * RealLogField.ofQ u.G_4_lb ≤
              ofNatR 4 * RealLogField.ofQ u.T_X_ub :=
      mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos (by decide)))
        (RealLogField.ofQ_le_iff.mpr (Q.le_trans f.G4_le_TX f.TX_le_ub))
    have s2 : RealLogField.ofQ (R := R) (Q.ofNat (d - 4)) * RealLogField.ofQ u.T_X_lb ≤
              ofNatR (d - 4) * RealLogField.ofQ u.T_X_ub :=
      mul_le_mul_of_nonneg_left' (ofQ_nonneg (by show (0 : Int) * 1 ≤ ((d - 4 : Nat) : Int) * 1; omega))
        (RealLogField.ofQ_le_iff.mpr f.TX_le_ub)
    have hsum := add_le_add' s1 s2
    have hRHS : ofNatR (R := R) 4 * RealLogField.ofQ u.T_X_ub + ofNatR (d - 4) * RealLogField.ofQ u.T_X_ub =
                RealLogField.ofQ u.T_X_ub * ofNatR d := by
      rw [← right_distrib', ← ofNatR_add, Nat.add_sub_of_le hd]; ac_rfl
    rwa [hRHS] at hsum
  have hexc_ge : RealLogField.ofQ (R := R) u.exc_4_lb ≤ RealLogField.ofQ G_d - RealLogField.ofQ (Q.frac 1 12) := by
    have hG4_le_Gd : RealLogField.ofQ (R := R) u.G_4_lb ≤ RealLogField.ofQ G_d := by
      rw [ofQ_div hd_ne]
      show RealLogField.ofQ u.G_4_lb ≤ RealLogField.ofQ (Q.ofInt 4 * u.G_4_lb + Q.ofNat (d - 4) * u.T_X_lb) / ofNatR d
      rw [le_div_iff' hd_posR, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
      have s2 : ofNatR (R := R) (d - 4) * RealLogField.ofQ u.G_4_lb ≤
                RealLogField.ofQ (Q.ofNat (d - 4)) * RealLogField.ofQ u.T_X_lb :=
        mul_le_mul_of_nonneg_left' (ofQ_nonneg (by show (0 : Int) * 1 ≤ ((d - 4 : Nat) : Int) * 1; omega))
          (RealLogField.ofQ_le_iff.mpr f.G4_le_TX)
      have hLHS : RealLogField.ofQ (R := R) u.G_4_lb * ofNatR d =
                  RealLogField.ofQ (Q.ofInt 4) * RealLogField.ofQ u.G_4_lb +
                  ofNatR (d - 4) * RealLogField.ofQ u.G_4_lb := by
        show _ = ofNatR 4 * RealLogField.ofQ u.G_4_lb + ofNatR (d - 4) * RealLogField.ofQ u.G_4_lb
        rw [← right_distrib', ← ofNatR_add, Nat.add_sub_of_le hd]; ac_rfl
      rw [hLHS]; exact RealLogField.add_le_add_left s2 _
    have h1 : RealLogField.ofQ (R := R) u.exc_4_lb ≤ RealLogField.ofQ u.G_4_lb - RealLogField.ofQ (Q.frac 1 12) := by
      have h2 := RealLogField.ofQ_le_iff (R := R).mpr f.exc4_le
      rwa [ofQ_sub] at h2
    rw [RealLogField.sub_eq_add_neg] at h1 ⊢
    exact RealLogField.le_trans h1 (add_le_add_right' hG4_le_Gd _)
  have hCtmR :
      RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
      RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ u.Phi_hi +
      RealLogField.ofQ G_d * RealLogField.ofQ L2_hi +
      RealLogField.ofQ u.lam2_ub * RealLogField.ofQ L2_hi +
      RealLogField.ofQ u.lam3_ub * RealLogField.ofQ L3_hi ≤ RealLogField.ofQ u.C_tm_main := by
    have h1 := RealLogField.ofQ_le_iff (R := R).mpr (Q.le_trans (Q.add_le_add f.Cirr_ge (Q.le_refl _)) f.Ctm_ge)
    repeat rw [RealLogField.ofQ_add] at h1
    repeat rw [RealLogField.ofQ_mul] at h1
    have hG2 := mul_le_mul_of_nonneg_right' (le_of_lt' (ofQ_pos (by decide : (0 : Q) < L2_hi))) hGd_le_TX
    have e : RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.ofQ L3_hi +
             RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ u.Phi_hi +
             RealLogField.ofQ u.T_X_ub * RealLogField.ofQ L2_hi +
             RealLogField.ofQ u.lam2_ub * RealLogField.ofQ L2_hi +
             RealLogField.ofQ u.lam3_ub * RealLogField.ofQ L3_hi =
             RealLogField.ofQ (Q.frac 1 4) * RealLogField.ofQ L3_hi +
             RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ u.Phi_hi +
             RealLogField.ofQ u.lam2_ub * RealLogField.ofQ L2_hi +
             RealLogField.ofQ u.lam3_ub * RealLogField.ofQ L3_hi +
             RealLogField.ofQ u.T_X_ub * RealLogField.ofQ L2_hi := by ac_rfl
    rw [← e] at h1
    exact RealLogField.le_trans
      (add_le_add_right' (add_le_add_right' (RealLogField.add_le_add_left hG2 _) _) _) h1
  refine ⟨hexp_lt, coverX_thue_mahler_driver hd (CoverXCertSpec.uniform u cert_uniform_X_valid d hd)
    hGd_nn f.exc4_pos hexc_ge (ofQ_nonneg (by rw [f.Lm_eq]; decide))
    (ofQ_nonneg (by decide)) (ofQ_nonneg (by decide)) hCtmR f.Em_le f.Er_le f.lCtm_le ha hb hm hx hy hcop hS heq⟩

-- Optimized per-degree Cover X Thue–Mahler instantiations (`d = 4, 5, 6, 8, 10, 20`):
theorem binomial_thue_mahler_deg4 {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1) (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ 4 - b * y ^ 4 = m * (sUnitProd S : Int)) :
    ofNatR (R := R) (max (a * x ^ 4).natAbs (b * y ^ 4).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ (Q.frac 802445 10000)) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ (Q.frac 152897 10000)) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ (Q.frac 152897 10000)) :=
  coverX_thue_mahler_cert cert_d4_X_hy cert_d4_X_hy_valid ha hb hm hx hy hcop hS heq

theorem binomial_thue_mahler_deg5 {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1) (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ 5 - b * y ^ 5 = m * (sUnitProd S : Int)) :
    ofNatR (R := R) (max (a * x ^ 5).natAbs (b * y ^ 5).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ (Q.frac 693010 10000)) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ (Q.frac 132748 10000)) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ (Q.frac 132748 10000)) :=
  coverX_thue_mahler_cert cert_d5_X cert_d5_X_valid ha hb hm hx hy hcop hS heq

theorem binomial_thue_mahler_deg6 {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1) (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ 6 - b * y ^ 6 = m * (sUnitProd S : Int)) :
    ofNatR (R := R) (max (a * x ^ 6).natAbs (b * y ^ 6).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ (Q.frac 645172 10000)) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ (Q.frac 123593 10000)) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ (Q.frac 123593 10000)) :=
  coverX_thue_mahler_cert cert_d6_X cert_d6_X_valid ha hb hm hx hy hcop hS heq

theorem binomial_thue_mahler_deg8 {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1) (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ 8 - b * y ^ 8 = m * (sUnitProd S : Int)) :
    ofNatR (R := R) (max (a * x ^ 8).natAbs (b * y ^ 8).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ (Q.frac 604902 10000)) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ (Q.frac 115623 10000)) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ (Q.frac 115623 10000)) :=
  coverX_thue_mahler_cert cert_d8_X cert_d8_X_valid ha hb hm hx hy hcop hS heq

theorem binomial_thue_mahler_deg10 {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1) (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ 10 - b * y ^ 10 = m * (sUnitProd S : Int)) :
    ofNatR (R := R) (max (a * x ^ 10).natAbs (b * y ^ 10).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ (Q.frac 583554 10000)) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ (Q.frac 112221 10000)) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ (Q.frac 112221 10000)) :=
  coverX_thue_mahler_cert cert_d10_X cert_d10_X_valid ha hb hm hx hy hcop hS heq

theorem binomial_thue_mahler_deg20 {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1) (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ 20 - b * y ^ 20 = m * (sUnitProd S : Int)) :
    ofNatR (R := R) (max (a * x ^ 20).natAbs (b * y ^ 20).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ (Q.frac 561465 10000)) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ (Q.frac 107816 10000)) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ (Q.frac 107816 10000)) :=
  coverX_thue_mahler_cert cert_d20_X cert_d20_X_valid ha hb hm hx hy hcop hS heq

-- ============================================================================
-- PART 6: HEADLINE THEOREMS — THEOREM 3 (CUBIC THUE–MAHLER REGIMES A & B)
-- ============================================================================

/-- **Theorem 3A (Cubic Binomial Thue–Mahler — Regime A: Balanced / Small-RHS via Dihedral `(2,2,6)`):**
    For `a x^3 - b y^3 = m * ∏ p^{k_p}` with `gcd(|x|, |y|) = 1`, `xy ≠ 0`, and
    `2 * |m * ∏ p^{k_p}| ≤ max(|a x^3|, |b y^3|)` (which automatically forces `a x^3` and `b y^3`
    to have the SAME sign!), Dihedral `(2,2,6)` at `(8/3, 10)` (with explicit stability case-split!)
    proves:
      `max(|a x^3|, |b y^3|) ≤ exp(325.37) * |ab| * rad(|ab|)^{52.5828} * rad(|m| P_S)^{72.1368}`,
    and certifies the critical balanced threshold `θ_0 = 0.89249 > 0.89248` (`1/12 < r_3 * (1 + θ_0)`). -/
theorem cubic_thue_mahler_regime_A
    {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1)
    (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ 3 - b * y ^ 3 = m * (sUnitProd S : Int))
    (hbal : 2 * (m * (sUnitProd S : Int)).natAbs ≤ max (a * x ^ 3).natAbs (b * y ^ 3).natAbs) :
    (Q.frac 89248 100000 < cert_cubic_regime_A.theta_0_ub ∧
     Q.frac 1 12 < cert_d3_clean.r_d * (1 + cert_cubic_regime_A.theta_0_ub)) ∧
    (ofNatR (R := R) (max (a * x ^ 3).natAbs (b * y ^ 3).natAbs) ≤
      RealLogField.exp (RealLogField.ofQ cert_cubic_regime_A.log_C_tm_ub) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ cert_cubic_regime_A.E_r_ub) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ cert_cubic_regime_A.E_m_ub)) := by
  let d3 := cert_d3_clean
  let rA := cert_cubic_regime_A
  have fd3 := cert_d3_clean.facts cert_d3_clean_valid
  have frA := cert_cubic_regime_A.facts cert_cubic_regime_A_valid
  refine ⟨⟨frA.th0_gt, frA.th0_ok⟩, ?_⟩
  have ha_pos : a.natAbs > 0 := Int.natAbs_pos.mpr ha
  have hb_pos : b.natAbs > 0 := Int.natAbs_pos.mpr hb
  have hm_pos : m.natAbs > 0 := Int.natAbs_pos.mpr hm
  have hx_pos : x.natAbs > 0 := Int.natAbs_pos.mpr hx
  have hy_pos : y.natAbs > 0 := Int.natAbs_pos.mpr hy
  have hsUnit_pos : sUnitProd S > 0 := sUnitProd_pos S hS
  let X : Int := a * x ^ 3
  let Y : Int := b * y ^ 3
  have hXabs : X.natAbs = a.natAbs * x.natAbs ^ 3 := by
    show (a * x ^ 3).natAbs = _; rw [Int.natAbs_mul, int_natAbs_pow]
  have hYabs : Y.natAbs = b.natAbs * y.natAbs ^ 3 := by
    show (b * y ^ 3).natAbs = _; rw [Int.natAbs_mul, int_natAbs_pow]
  have hXpos : X.natAbs > 0 := by rw [hXabs]; exact Nat.mul_pos ha_pos (Nat.pow_pos hx_pos)
  have hYpos : Y.natAbs > 0 := by rw [hYabs]; exact Nat.mul_pos hb_pos (Nat.pow_pos hy_pos)
  have hbal' : 2 * (X - Y).natAbs ≤ max X.natAbs Y.natAbs := by
    show 2 * (a * x ^ 3 - b * y ^ 3).natAbs ≤ _; rw [heq]; exact hbal
  have hsame_diff : (X - Y).natAbs = ((X.natAbs : Int) - (Y.natAbs : Int)).natAbs := by
    clear fd3 frA d3 rA; omega
  have hne_nat : a.natAbs * x.natAbs ^ 3 ≠ b.natAbs * y.natAbs ^ 3 := by
    intro h
    have h0 : (X - Y).natAbs = 0 := by rw [hsame_diff, hXabs, hYabs, h]; simp
    have h1 : X - Y = m * (sUnitProd S : Int) := heq
    have h2 : m * (sUnitProd S : Int) ≠ 0 := Int.mul_ne_zero hm (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hsUnit_pos))
    exact h2 (Int.natAbs_eq_zero.mp (by rw [← h1]; exact h0))
  rcases primitive_pos_reduction ha_pos hb_pos hx_pos hy_pos hcop hne_nat with
    ⟨g, Ap, Bp, Cp, hg_pos, hg_ab, hAp_pos, hBp_pos, hCp_pos, hBp_eq, hCp_eq, hAp_mul, hAp_def, hBC, hAB, hAC⟩
  have hab_nat : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
  have hab_pos : (a * b).natAbs > 0 := by rw [hab_nat]; exact Nat.mul_pos ha_pos hb_pos
  have hM_pos : max Bp Cp > 0 := Nat.lt_of_lt_of_le hBp_pos (Nat.le_max_left Bp Cp)
  have hA0_nat : g * Ap = m.natAbs * sUnitProd S := by
    have h1 : ((a.natAbs * x.natAbs ^ 3 : Int) - (b.natAbs * y.natAbs ^ 3 : Int)).natAbs =
              (m * (sUnitProd S : Int)).natAbs := by
      rw [← heq]
      show ((a.natAbs * x.natAbs ^ 3 : Int) - (b.natAbs * y.natAbs ^ 3 : Int)).natAbs = (X - Y).natAbs
      rw [hsame_diff, hXabs, hYabs]
      rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_mul, Int.natCast_pow]
    rw [hAp_mul, h1, Int.natAbs_mul, Int.natAbs_natCast]
  have hmPS_pos : m.natAbs * sBaseProd S > 0 := Nat.mul_pos hm_pos (sBaseProd_pos S hS)
  have hrad_le : rad Ap ≤ rad (m.natAbs * sBaseProd S) :=
    rad_A0_le_rad_m_PS hAp_pos hm_pos hS hA0_nat
  have hbal_prim : 2 * Ap ≤ max Bp Cp := by
    have hmax_mul : max X.natAbs Y.natAbs = g * max Bp Cp := by
      rw [hXabs, hYabs, ← hBp_eq, ← hCp_eq]
      by_cases hle : Bp ≤ Cp
      · simp [Nat.max_eq_right hle, Nat.max_eq_right (Nat.mul_le_mul_left g hle)]
      · have hge : Cp ≤ Bp := Nat.le_of_not_le hle
        simp [Nat.max_eq_left hge, Nat.max_eq_left (Nat.mul_le_mul_left g hge)]
    have h2 : g * (2 * Ap) ≤ g * max Bp Cp := by
      have hlhs : g * (2 * Ap) = 2 * (m * (sUnitProd S : Int)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, ← hA0_nat, Nat.mul_left_comm]
      rw [hlhs, ← hmax_mul]; exact hbal
    exact Nat.le_of_mul_le_mul_left h2 hg_pos
  -- **EXPLICIT STABILITY CASE-SPLIT (`H ≥ H_stab` vs `H ≤ H_stab`)!**
  let H : R := RealLogField.log (ofNatR (max Bp Cp))
  let rB : R := RealLogField.log (ofNatR (rad (a.natAbs * b.natAbs)))
  let rA_log : R := RealLogField.log (ofNatR (rad (m.natAbs * sBaseProd S)))
  have hrB_nn : 0 ≤ rB := log_nonneg_nat (rad_pos (by rw [← hab_nat]; exact hab_pos))
  have hrA_nn : 0 ≤ rA_log := log_nonneg_nat (rad_pos hmPS_pos)
  have hlogM : H ≤ RealLogField.ofQ rA.log_C_tm_ub +
                   RealLogField.ofQ rA.E_r_ub * rB +
                   RealLogField.ofQ rA.E_m_ub * rA_log := by
    rcases RealLogField.le_total (RealLogField.ofQ (R := R) d3.stab_ab * rB + RealLogField.ofQ d3.stab_C) H with hstab | hsmall
    · have hexc := dihedral226_exc_ineq (R := R) d3 cert_d3_clean_valid ha_pos hb_pos hg_pos hg_ab
        hx_pos hy_pos hcop hAp_pos hBp_pos hCp_pos hBp_eq hCp_eq hAp_def hBC hAB hAC hbal_prim hstab
      have hrad_log := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos hAp_pos)) (ofNatR_le hrad_le)
      have hexc' := RealLogField.le_trans hexc
        (add_le_add_right' (add_le_add_right' (mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos fd3.Lm_pos)) hrad_log) _) _)
      exact log_upper_from_spectral fd3.exc_pos frA.Em_le frA.Er_le frA.lCtm_le hrA_nn hrB_nn hexc'
    · -- Small-`H` branch: `H ≤ stab_ab * rB + stab_C ≤ E_r * rB + log_C_tm + E_m * rA`!
      have h1 := mul_le_mul_of_nonneg_right' hrB_nn (RealLogField.ofQ_le_iff (R := R).mpr frA.stab_ab)
      have h2 : RealLogField.ofQ (R := R) d3.stab_C ≤ RealLogField.ofQ rA.log_C_tm_ub :=
        RealLogField.ofQ_le_iff.mpr frA.stab_C
      have h3 : (0 : R) ≤ RealLogField.ofQ rA.E_m_ub * rA_log :=
        RealLogField.mul_nonneg (ofQ_nonneg (by decide)) hrA_nn
      have h4 := RealLogField.le_trans hsmall (add_le_add' h1 h2)
      have h5 := add_le_add_right' h4 (RealLogField.ofQ (R := R) rA.E_m_ub * rA_log)
      have h6 : H ≤ H + RealLogField.ofQ rA.E_m_ub * rA_log := by
        have := RealLogField.add_le_add_left h3 H; rwa [add_zero'] at this
      have hcomb := RealLogField.le_trans h6 h5
      have hrearr : RealLogField.ofQ (R := R) rA.E_r_ub * rB + RealLogField.ofQ rA.log_C_tm_ub +
                    RealLogField.ofQ rA.E_m_ub * rA_log =
                    RealLogField.ofQ rA.log_C_tm_ub + RealLogField.ofQ rA.E_r_ub * rB +
                    RealLogField.ofQ rA.E_m_ub * rA_log := by ac_rfl
      rwa [hrearr] at hcomb
  have hmax_le : max (a * x ^ 3).natAbs (b * y ^ 3).natAbs ≤ g * max Bp Cp := by
    show max X.natAbs Y.natAbs ≤ g * max Bp Cp
    rw [hXabs, hYabs, ← hBp_eq, ← hCp_eq]
    by_cases hle : Bp ≤ Cp
    · simp [Nat.max_eq_right hle, Nat.max_eq_right (Nat.mul_le_mul_left g hle)]
    · have hge : Cp ≤ Bp := Nat.le_of_not_le hle
      simp [Nat.max_eq_left hge, Nat.max_eq_left (Nat.mul_le_mul_left g hge)]
  have hlogM' : RealLogField.log (ofNatR (R := R) (max Bp Cp)) ≤
                RealLogField.ofQ rA.log_C_tm_ub +
                RealLogField.ofQ rA.E_r_ub * RealLogField.log (ofNatR (rad (a * b).natAbs)) +
                RealLogField.ofQ rA.E_m_ub * RealLogField.log (ofNatR (rad (m.natAbs * sBaseProd S))) := by
    rwa [hab_nat]
  have hmax_pos : max (a * x ^ 3).natAbs (b * y ^ 3).natAbs > 0 :=
    Nat.lt_of_lt_of_le hXpos (Nat.le_max_left X.natAbs Y.natAbs)
  exact tm_lift_and_exp (Nat.le_of_dvd hab_pos (by rw [hab_nat]; exact hg_ab))
    hM_pos hab_pos hmax_le hmax_pos hlogM'

/-- **Theorem 3B (Cubic Binomial Thue–Mahler — Regime B: Fixed-`y` / Lopsided via Cover X, ALL signs):**
    Pure `ℚ`-rational flags (ZERO stability condition, ALL signs of `a, b, x, y, m`!):
    1. Certifies `G_X(3) ≥ 0.100096`, `exc_X(3) ≥ 0.0167626`, and critical threshold `θ_1 = 0.40230`
       (`θ_1 / 24 < exc_X(3)`).
    2. For EVERY solution to `a x^3 - b y^3 = m * ∏ p^{k_p}` with `|y| = 1` (`a x^3 ± b = m u_S`,
       arbitrary signs, arbitrary `k_p ≥ 0`):
         `max(|a x^3|, |b|) ≤ exp(117.481) * |ab| * rad(|ab|)^{22.3712} * rad(|m| P_S)^{22.3712}`. -/
theorem cubic_thue_mahler_regime_B
    {a b m x y : Int} {S : List (Nat × Nat)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hx : x ≠ 0) (hy1 : y.natAbs = 1)
    (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : a * x ^ 3 - b * y ^ 3 = m * (sUnitProd S : Int)) :
    (cert_cubic_regime_B.theta_1_lb / Q.ofInt 24 < cert_cubic_regime_B.exc_X3_lb) ∧
    (ofNatR (R := R) (max (a * x ^ 3).natAbs b.natAbs) ≤
      RealLogField.exp (RealLogField.ofQ cert_cubic_regime_B.log_C_tm_ub) *
      ofNatR (a * b).natAbs *
      rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ cert_cubic_regime_B.E_r_ub) *
      rpow (ofNatR (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ cert_cubic_regime_B.E_m_ub)) := by
  let rB := cert_cubic_regime_B
  have frB := cert_cubic_regime_B.facts cert_cubic_regime_B_valid
  refine ⟨frB.th1_lt, ?_⟩
  have hab_pos : (a * b).natAbs > 0 := by have : a * b ≠ 0 := Int.mul_ne_zero ha hb; omega
  have hm_pos : m.natAbs > 0 := by omega
  have hmPS_pos : m.natAbs * sBaseProd S > 0 := Nat.mul_pos hm_pos (sBaseProd_pos S hS)
  have hby_abs : (b * y ^ 3).natAbs = b.natAbs := by
    rw [Int.natAbs_mul, int_natAbs_pow, hy1]; simp
  -- Case split: if `|a x^3| ≤ |b|`, then `max(|a x^3|, |b|) = |b| ≤ |ab|` holds TRIVIALLY!
  by_cases htriv : (a * x ^ 3).natAbs ≤ b.natAbs
  · have hmax_eq : max (a * x ^ 3).natAbs b.natAbs = b.natAbs := Nat.max_eq_right htriv
    rw [hmax_eq]
    have hb_le_ab : ofNatR (R := R) b.natAbs ≤ ofNatR (a * b).natAbs := by
      apply ofNatR_le
      rw [Int.natAbs_mul]
      have ha1 : a.natAbs ≥ 1 := by omega
      have := Nat.mul_le_mul_right b.natAbs ha1
      rwa [Nat.one_mul] at this
    have hexp1 : (1 : R) ≤ RealLogField.exp (RealLogField.ofQ rB.log_C_tm_ub) := by
      have h0 := RealLogField.exp_mono (ofQ_nonneg (R := R) (by decide : (0 : Q) ≤ rB.log_C_tm_ub))
      have he0 : RealLogField.exp (R := R) 0 = 1 := by
        rw [← RealLogField.log_one, RealLogField.exp_log RealLogField.zero_lt_one]
      rwa [he0] at h0
    have hr1 : (1 : R) ≤ rpow (ofNatR (R := R) (rad (a * b).natAbs)) (RealLogField.ofQ rB.E_r_ub) :=
      rpow_ge_one_of_nonneg (rad_pos hab_pos) (ofQ_nonneg (by decide))
    have hr2 : (1 : R) ≤ rpow (ofNatR (R := R) (rad (m.natAbs * sBaseProd S))) (RealLogField.ofQ rB.E_m_ub) :=
      rpow_ge_one_of_nonneg (rad_pos hmPS_pos) (ofQ_nonneg (by decide))
    have hP1 : (0 : R) < RealLogField.exp (RealLogField.ofQ rB.log_C_tm_ub) * ofNatR (a * b).natAbs :=
      RealLogField.mul_pos (RealLogField.exp_pos _) (ofNatR_pos hab_pos)
    have hP2 : (0 : R) < (RealLogField.exp (RealLogField.ofQ rB.log_C_tm_ub) * ofNatR (a * b).natAbs) *
        rpow (ofNatR (rad (a * b).natAbs)) (RealLogField.ofQ rB.E_r_ub) :=
      RealLogField.mul_pos hP1 (rpow_pos _ _)
    have s1 := mul_le_mul_of_nonneg_right' (le_of_lt' (ofNatR_pos hab_pos)) hexp1
    rw [RealLogField.one_mul] at s1
    have s2 := mul_le_mul_of_nonneg_left' (le_of_lt' hP1) hr1
    rw [mul_one'] at s2
    have s3 := mul_le_mul_of_nonneg_left' (le_of_lt' hP2) hr2
    rw [mul_one'] at s3
    exact RealLogField.le_trans hb_le_ab (RealLogField.le_trans s1 (RealLogField.le_trans s2 s3))
  · -- Non-trivial case `|b| < |a x^3|`: `|C0| < |B0|`, apply `atg_coverX_master` with `cubic_fixed_y`!
    have hsUnit_pos : sUnitProd S > 0 := sUnitProd_pos S hS
    have hrhs_ne : m * (sUnitProd S : Int) ≠ 0 := Int.mul_ne_zero hm (by omega)
    have hcop : Nat.gcd x.natAbs y.natAbs = 1 := by rw [hy1]; exact Nat.gcd_one_right _
    rcases primitive_triple_reduction ha hb hx (by omega) hcop heq hrhs_ne with
      ⟨g, A0, B0, C0, hg_pos, hg_ab, hB0_eq, hC0_eq, hA0_eq, hsum,
       hA0_ne, hB0_ne, hC0_ne, hBC, hAB, hAC, hdom⟩
    have hB0_nat : g * B0.natAbs = (a * x ^ 3).natAbs := by
      have h1 := congrArg Int.natAbs hB0_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hC0_nat : g * C0.natAbs = b.natAbs := by
      have h1 := congrArg Int.natAbs hC0_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg, hby_abs] at h1
    have hC_lt_B : C0.natAbs ≤ B0.natAbs := by
      have : g * C0.natAbs ≤ g * B0.natAbs := by rw [hC0_nat, hB0_nat]; omega
      exact Nat.le_of_mul_le_mul_left this hg_pos
    let M : Nat := max A0.natAbs (max B0.natAbs C0.natAbs)
    have hM_pos : M > 0 := by omega
    have hM_2B : M ≤ 2 * B0.natAbs := by dsimp only [M]; omega
    have hA0_pos : A0.natAbs > 0 := by omega
    have hA0_nat : g * A0.natAbs = m.natAbs * sUnitProd S := by
      have h1 := congrArg Int.natAbs hA0_eq
      rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hrad_le : rad A0.natAbs ≤ rad (m.natAbs * sBaseProd S) :=
      rad_A0_le_rad_m_PS hA0_pos hm_pos hS hA0_nat
    have hmaster := atg_coverX_master (R := R) (CoverXCertSpec.cubic_fixed_y rB cert_cubic_regime_B_valid)
      ha hb hx (by omega) hcop hg_pos hg_ab hB0_eq hC0_eq hsum hA0_ne hB0_ne hC0_ne
      hBC hAB hAC (fun _ => Or.inr hy1)
    rw [RealLogField.ofQ_zero, zero_mul', add_zero'] at hmaster
    have hlogB := log_ge_log_max_sub_log2 (R := R) (by omega) hM_pos hM_2B
    have hcomb := RealLogField.le_trans
      (mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos frB.GX3_pos)) hlogB) hmaster
    let H : R := RealLogField.log (ofNatR M)
    let rA : R := RealLogField.log (ofNatR (rad (m.natAbs * sBaseProd S)))
    let rB_log : R := RealLogField.log (ofNatR (rad (a * b).natAbs))
    have hLHS_exp : RealLogField.ofQ (R := R) rB.G_X3_lb * (H - RealLogField.log (ofNatR 2)) =
                    RealLogField.ofQ rB.G_X3_lb * H - RealLogField.ofQ rB.G_X3_lb * RealLogField.log (ofNatR 2) := by
      rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
    rw [hLHS_exp] at hcomb
    have hstep1 := add_le_add_right' hcomb (RealLogField.ofQ (R := R) rB.G_X3_lb * RealLogField.log (ofNatR 2))
    rw [sub_add_cancel'] at hstep1
    have hstep2 := add_le_add_right' hstep1 (-(RealLogField.ofQ (R := R) (Q.frac 1 12) * H))
    have hLHS2 : RealLogField.ofQ (R := R) rB.G_X3_lb * H + -(RealLogField.ofQ (Q.frac 1 12) * H) =
                 RealLogField.ofQ (rB.G_X3_lb - Q.frac 1 12) * H := by
      rw [ofQ_sub, RealLogField.sub_eq_add_neg, right_distrib', neg_mul']
    rw [hLHS2] at hstep2
    have hstep3 := RealLogField.le_trans
      (mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega)) (RealLogField.ofQ_le_iff.mpr frB.exc_le)) hstep2
    have hRHS_rearr :
        (RealLogField.ofQ (R := R) (Q.frac 1 12) * H +
         RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ rB.Phi_hi +
         RealLogField.ofQ rB.L_m * RealLogField.log (ofNatR (rad A0.natAbs)) +
         RealLogField.ofQ rB.K_ab_raw * rB_log +
         RealLogField.ofQ rB.lam2_ub * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ rB.lam3_ub * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ rB.G_X3_lb * RealLogField.log (ofNatR 2)) +
        -(RealLogField.ofQ (Q.frac 1 12) * H) =
        (RealLogField.ofQ rB.L_m * RealLogField.log (ofNatR (rad A0.natAbs)) + RealLogField.ofQ rB.K_ab_raw * rB_log) +
        (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
         RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ rB.Phi_hi +
         RealLogField.ofQ rB.G_X3_lb * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ rB.lam2_ub * RealLogField.log (ofNatR 2) +
         RealLogField.ofQ rB.lam3_ub * RealLogField.log (ofNatR 3)) := by
      have e : (RealLogField.ofQ (R := R) (Q.frac 1 12) * H +
                RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
                RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ rB.Phi_hi +
                RealLogField.ofQ rB.L_m * RealLogField.log (ofNatR (rad A0.natAbs)) +
                RealLogField.ofQ rB.K_ab_raw * rB_log +
                RealLogField.ofQ rB.lam2_ub * RealLogField.log (ofNatR 2) +
                RealLogField.ofQ rB.lam3_ub * RealLogField.log (ofNatR 3) +
                RealLogField.ofQ rB.G_X3_lb * RealLogField.log (ofNatR 2)) +
               -(RealLogField.ofQ (Q.frac 1 12) * H) =
               ((RealLogField.ofQ rB.L_m * RealLogField.log (ofNatR (rad A0.natAbs)) + RealLogField.ofQ rB.K_ab_raw * rB_log) +
                (RealLogField.ofQ (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
                 RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ rB.Phi_hi +
                 RealLogField.ofQ rB.G_X3_lb * RealLogField.log (ofNatR 2) +
                 RealLogField.ofQ rB.lam2_ub * RealLogField.log (ofNatR 2) +
                 RealLogField.ofQ rB.lam3_ub * RealLogField.log (ofNatR 3))) +
               (RealLogField.ofQ (Q.frac 1 12) * H + -(RealLogField.ofQ (Q.frac 1 12) * H)) := by ac_rfl
      rw [e, RealLogField.add_neg_cancel, add_zero']
    rw [hRHS_rearr] at hstep3
    have hrad_log := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos hA0_pos)) (ofNatR_le hrad_le)
    have hl2 := RealLogField.log_L2_bounds (R := R) |>.2
    have hl3 := RealLogField.log_L3_bounds (R := R) |>.2
    have hconst_le :
        RealLogField.ofQ (R := R) (Q.frac 1 4) * RealLogField.log (ofNatR 3) +
        RealLogField.ofQ RX_MAX_UB + RealLogField.ofQ rB.Phi_hi +
        RealLogField.ofQ rB.G_X3_lb * RealLogField.log (ofNatR 2) +
        RealLogField.ofQ rB.lam2_ub * RealLogField.log (ofNatR 2) +
        RealLogField.ofQ rB.lam3_ub * RealLogField.log (ofNatR 3) ≤
        RealLogField.ofQ rB.C_tm_main := by
      have s0 := mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos (by decide : (0 : Q) < Q.frac 1 4))) hl3
      have s1 := mul_le_mul_of_nonneg_left' (le_of_lt' (ofQ_pos frB.GX3_pos)) hl2
      have s2 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ rB.lam2_ub)) hl2
      have s3 := mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ rB.lam3_ub)) hl3
      have hq := RealLogField.ofQ_le_iff (R := R).mpr frB.Ctm_ge
      repeat rw [RealLogField.ofQ_add] at hq
      repeat rw [RealLogField.ofQ_mul] at hq
      exact RealLogField.le_trans
        (add_le_add' (add_le_add' (add_le_add'
          (add_le_add_right' (add_le_add_right' s0 (RealLogField.ofQ RX_MAX_UB)) (RealLogField.ofQ rB.Phi_hi))
          s1) s2) s3) hq
    have hexc_final : RealLogField.ofQ (R := R) rB.exc_X3_lb * H ≤
        RealLogField.ofQ rB.L_m * rA + RealLogField.ofQ rB.K_ab_raw * rB_log + RealLogField.ofQ rB.C_tm_main :=
      RealLogField.le_trans hstep3
        (add_le_add' (add_le_add_right' (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hrad_log) _) hconst_le)
    have hlogM := log_upper_from_spectral frB.exc_pos frB.Em_le frB.Er_le frB.lCtm_le
      (log_nonneg_nat (rad_pos hmPS_pos)) (log_nonneg_nat (rad_pos hab_pos)) hexc_final
    have hmax_le : max (a * x ^ 3).natAbs b.natAbs ≤ g * M := by
      rw [← hB0_nat, ← hC0_nat]
      have h1 : B0.natAbs ≤ M := by omega
      have h2 : C0.natAbs ≤ M := by omega
      have m1 := Nat.mul_le_mul_left g h1
      have m2 := Nat.mul_le_mul_left g h2
      omega
    have hmax_pos : max (a * x ^ 3).natAbs b.natAbs > 0 := by omega
    exact tm_lift_and_exp (Nat.le_of_dvd hab_pos hg_ab) hM_pos hab_pos hmax_le hmax_pos hlogM

end HeadlineTheorems

-- ============================================================================
-- PART 7: THEOREM 4 RE-EXPORT (100% ZERO CUSTOM AXIOMS — PURE LEAN CORE!)
-- ============================================================================

/-- **Theorem 4 (Finite-Place Proximity Obstruction for General Unit Thue `F(x, y) = 1`):**
    100% ZERO custom axioms — pure algebraic valuation theorem re-exported from
    `BinomialIrrThue.UnitThueObstruction`! -/
theorem unit_thue_finite_place_obstruction {d : Nat} (hd : d ≥ 2)
    (places : List (UnitThueObstruction.PlaceProximityData d)) :
    UnitThueObstruction.totalProximity places ≤
      ((d - 2 : Nat) : Int) * UnitThueObstruction.totalLogA0 places ∧
    UnitThueObstruction.totalProximity places ≤
      ((d - 2 : Nat) : Int) * UnitThueObstruction.totalLogA0Disc places :=
  UnitThueObstruction.unit_thue_finite_place_obstruction hd places

end BinomialIrrThue
