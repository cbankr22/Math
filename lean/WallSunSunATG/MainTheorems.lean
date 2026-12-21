/-
  WallSunSunATG/MainTheorems.lean
  Unconditional tower-free logarithmic lower bounds for:
    - Theorem 1 (`non_wall_sun_sun_lower_bound`):
        W_Fib(X) > ((5 - √10) / (36 log φ)) log X - 22.15 > 0.106081 log X - 22.15  (∀ X ≥ 2)
    - Theorem 2 (`non_lucas_wieferich_universal`):
        W_{P,Q}(X; 1) > ((5 - √10) / (36 log α)) log X
                        - (18.668 + 2.3875 log(rad_odd Δ)) / (2 log α) - 0.29      (∀ P ≥ 1, Q = ±1, Δ > 0, X ≥ 2)
    - Theorem 3A (`graves_murty_base_a_ap`):
        M_a(X; k, 1) > ((0.119 - σ(k)) / (k log a)) log X - (9.84 / k + 1.119)     (∀ a ≥ 2, odd k with σ(k) < 0.119, X ≥ 2)
    - Theorem 3B (`graves_murty_lucas_ap` & `graves_murty_fibonacci_5pow`):
        W_{P,Q}(X; 4k) > (((5 - √10)/9 - σ(k)) / (4 k log α)) log X - ...          (∀ odd k with σ(k) < (5 - √10)/9, X ≥ 2)
        W_Fib(X; 4·5^m) > (0.0021775 / 5^m) log X - (19.5476 / 5^m + 0.29)         (∀ m ≥ 1, X ≥ 2)

  MINIMAL HONEST AXIOM BOUNDARY:
    ONLY the two published OpenAI ATG theorems from `OAI-EMW` are axiomatized:
      1. `oai_emw_thm_A_progression_bstar` (`OAI-EMW` Theorem `A:progression`, eq. `A:primitive`, at `b_* = 1 + √(5/8)`)
         — used by Theorems 1, 2, and 3B.
      2. `oai_emw_cor_A_wieferich` (`OAI-EMW` Corollary `A:wieferich`, at `b = √3`)
         — used ONLY by Theorem 3A.
    Zero real-analysis axioms (all real/log properties come from the axiom-free `RealLogField` typeclass),
    zero elementary algebra/Lucas/LTE/counting/interval axioms!
-/
import WallSunSunATG.Counting

namespace WallSunSunATG

open RealLogField
open IntervalCerts

-- ============================================================================
-- PART 1: PUBLISHED `OAI-EMW` AXIOM BOUNDARY (EXACTLY 2 EXTERNAL AXIOMS)
-- ============================================================================

/-- **Published External Axiom 1 (`OAI-EMW` Theorem `A:progression`, eq. `A:primitive` at `b_* = 1 + √(5/8)`):**
    For every coprime pair of positive integers `N > D > 0` with `N` odd (`W_*(N) ≥ N` dropped since `A_0 ≥ 0`):
      `A_* log N < C_2(N, D) + Y_* log P(N) + (R_*/2) log P(N^2 - D^2) + (5 R_*/6) log D`. -/
axiom oai_emw_thm_A_progression_bstar {R : Type} [RealLogField R]
    {N D : Nat} (hD_pos : D > 0) (hDN : D < N) (hN_odd : N % 2 = 1) (hcop : Nat.gcd N D = 1) :
    AStarR * RealLogField.log (ofNatR (R := R) N) <
    RealLogField.ofQ (if 2 ∣ D then C2_D_EVEN else C2_D_ODD_N_ODD) +
    YStarR * RealLogField.log (ofNatR (unitaryPart N)) +
    (RStarR / ofNatR 2) * RealLogField.log (ofNatR (unitaryPart (N ^ 2 - D ^ 2))) +
    (RealLogField.ofQ (Q.frac 5 6) * RStarR) * RealLogField.log (ofNatR D)

/-- **Published External Axiom 2 (`OAI-EMW` Corollary `A:wieferich` at `b = √3`):**
    For all integers `a ≥ 2` and `m ≥ 1`:
      `(0.238 m - 9.84) log a < log P(a^{2m} - 1)`. -/
axiom oai_emw_cor_A_wieferich {R : Type} [RealLogField R]
    {a m : Nat} (ha : a ≥ 2) (hm : m ≥ 1) :
    (RealLogField.ofQ (Q.frac 238 1000) * ofNatR m - RealLogField.ofQ (Q.frac 984 100)) *
      RealLogField.log (ofNatR (R := R) a) <
    RealLogField.log (ofNatR (unitaryPart (a ^ (2 * m) - 1)))

-- ============================================================================
-- PART 2: ELEMENTARY ORDERED-FIELD HELPERS (ZERO AXIOMS)
-- ============================================================================

section Helpers

variable {R : Type} [RealLogField R]

private theorem neg_zero' : -(0 : R) = 0 := by
  have h := RealLogField.add_neg_cancel (0 : R)
  rwa [RealLogField.zero_add] at h

private theorem sub_zero' (a : R) : a - 0 = a := by
  rw [RealLogField.sub_eq_add_neg, neg_zero', add_zero']

private theorem sub_le_self_of_nonneg {a b : R} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := sub_le_sub' (RealLogField.le_refl a) hb
  rwa [sub_zero'] at h

private theorem sub_sub_eq_sub_add (a b c : R) : a - b - c = a - (b + c) := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      neg_add', RealLogField.add_assoc]

private theorem sub_lt_sub_left' {a b c : R} (h : b < c) : a - c < a - b := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
  apply add_lt_add_left'
  have h1 : 0 < c - b := sub_pos_of_lt h
  have h2 := add_lt_add_right' h1 (-c)
  have e : (c - b) + -c = -b := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.add_comm c, RealLogField.add_assoc,
        RealLogField.add_neg_cancel, add_zero']
  rw [RealLogField.zero_add, e] at h2
  exact h2

private theorem sub_lt_of_lt_add' {a b c : R} (h : a < c + b) : a - b < c := by
  have h1 := add_lt_add_right' h (-b)
  rw [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg] at h1
  exact h1

private theorem lt_sub_of_add_lt' {a b c : R} (h : a + c < b) : a < b - c := by
  have h1 := add_lt_add_right' h (-c)
  rw [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg] at h1
  exact h1

private theorem div_div' {a b c : R} (hb : b ≠ 0) (hc : c ≠ 0) : a / b / c = a / (b * c) := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
      inv_mul' hb hc, RealLogField.mul_assoc]

private theorem div_mul_eq_mul_div' (a b c : R) : (a / b) * c = (a * c) / b := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl

private theorem div_lt_of_lt_mul' {a b c : R} (hc : 0 < c) (h : a < b * c) : a / c < b := by
  have h1 := div_lt_div_of_pos_right hc h
  rwa [mul_div_cancel' (ne_of_gt hc)] at h1

private theorem lt_div_of_mul_lt' {a b c : R} (hc : 0 < c) (h : a * c < b) : a < b / c := by
  have h1 := div_lt_div_of_pos_right hc h
  rwa [mul_div_cancel' (ne_of_gt hc)] at h1

private theorem eq_of_mul_eq_mul_left_pos {c a b : R} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  have h1 := congrArg (RealLogField.inv c * ·) h
  rwa [← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
       inv_mul_cancel' (ne_of_gt hc), RealLogField.one_mul, RealLogField.one_mul] at h1

private theorem div_sub_one_eq {x : R} (hx1 : x - 1 ≠ 0) : x / (x - 1) = 1 + RealLogField.inv (x - 1) := by
  have h : x = (x - 1) + 1 := (sub_add_cancel' x 1).symm
  calc x / (x - 1) = ((x - 1) + 1) / (x - 1) := by conv => lhs; arg 1; rw [h]
    _ = (x - 1) / (x - 1) + 1 / (x - 1) := (div_add_div_same (x - 1) 1 (x - 1)).symm
    _ = 1 + RealLogField.inv (x - 1) := by
      rw [RealLogField.div_eq_mul_inv (x - 1), RealLogField.mul_inv_cancel _ hx1,
          RealLogField.div_eq_mul_inv 1, RealLogField.one_mul]

private theorem ofQ_sigmaK_nonneg {k : Nat} (hk : k > 0) :
    (0 : R) ≤ RealLogField.ofQ (sigmaK k) := by
  rw [ofQ_sigmaK_eq hk]
  exact sumMapR_nonneg (fun q hq =>
    le_of_lt' (inv_pos' (ofNatR_pos (by have := ((mem_primeDivisors_iff hk).mp hq).1.1; omega))))

end Helpers

-- ============================================================================
-- PART 3: PER-STEP LUCAS LOWER BOUND FROM `oai_emw_thm_A_progression_bstar`
-- ============================================================================

/-- **Fine Per-Step Lucas Lower Bound:**
    For every `(P ≥ 1, Ql = ±1, Δ > 0)` and every `m ≥ 1`:
      `(A_*/Y_*) * (2 m log α) - C_base(P, m) - (R_*/(2 Y_*)) * log P(N_m^2 - D_m^2) < log P(N_m)`
    where `C_base(P, m) = C_UNIV_BASE_1_Q_hi` if `2 ∣ P ∨ 3 ∣ m` (when `D_m = 1`),
    and `C_UNIV_BASE_2_Q_hi` otherwise (when `D_m = 2`). -/
theorem lucas_step_log_lower_fine {R : Type} [RealLogField R]
    {P Ql : Int} (hP : P ≥ 1) (hQ : Ql = 1 ∨ Ql = -1) (hΔ : lucasDelta P Ql > 0)
    {m : Nat} (hm : m ≥ 1) :
    (AStarR / YStarR) * (ofNatR (2 * m) * RealLogField.log (lucasAlpha (R := R) P Ql)) -
    RealLogField.ofQ (if P % 2 = 0 ∨ m % 3 = 0 then C_UNIV_BASE_1_Q_hi else C_UNIV_BASE_2_Q_hi) -
    (RStarR / (ofNatR 2 * YStarR)) *
      RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m ^ 2 - lucasD P m ^ 2))) <
    RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m))) := by
  let α : R := lucasAlpha P Ql
  have hYpos : (0 : R) < YStarR := YStarR_pos
  have hYne : YStarR (R := R) ≠ 0 := ne_of_gt hYpos
  have hApos : (0 : R) < AStarR := AStarR_pos
  have hDpos : lucasD P m > 0 := lucasD_pos P m
  have hDN : lucasD P m < lucasN P Ql m := lucasD_lt_lucasN hP hQ hΔ hm
  have hNodd : lucasN P Ql m % 2 = 1 := lucasN_odd hP hQ hΔ m
  have hcop : Nat.gcd (lucasN P Ql m) (lucasD P m) = 1 := lucasN_coprime_D hP hQ hΔ m
  have hatg := oai_emw_thm_A_progression_bstar (R := R) hDpos hDN hNodd hcop
  have hlogV_lo : ofNatR (2 * m) * RealLogField.log α < RealLogField.log (ofIntR (lucasV P Ql (2 * m))) :=
    (log_lucasV_even_bounds hP hQ hΔ hm).1
  have hscale := lucasV_eq_scale_N hP hQ hΔ m
  have hNpos : lucasN P Ql m > 0 := by have := lucasN_ge_three hP hQ hΔ hm; omega
  have hlog2_le : RealLogField.log (ofNatR (R := R) 2) ≤ RealLogField.ofQ L2_hi := RealLogField.log_L2_bounds.2
  have hY_lo_pos : (0 : R) < RealLogField.ofQ Y_Q_lo := ofQ_pos (by decide)
  have hRdiv_eq : (RStarR (R := R) / ofNatR 2) / YStarR = RStarR / (ofNatR 2 * YStarR) :=
    div_div' (ne_of_gt (ofNatR_pos (by decide : 2 > 0))) hYne
  by_cases hcond : P % 2 = 0 ∨ m % 3 = 0
  · -- Case `D_m = 1` and `2 * N_m = V_{2m}`!
    simp only [hcond, ↓reduceIte]
    have hD1 : lucasD P m = 1 := by unfold lucasD; simp [hcond]
    have hV2N : lucasV P Ql (2 * m) = 2 * (lucasN P Ql m : Int) := by
      rw [← hscale]; simp [hcond]
    have hlogV_eq : RealLogField.log (ofIntR (R := R) (lucasV P Ql (2 * m))) =
        RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR (lucasN P Ql m)) := by
      rw [hV2N, ofIntR_mul, ofIntR_ofNat]
      change RealLogField.log (ofNatR 2 * ofNatR (lucasN P Ql m)) = _
      exact RealLogField.log_mul (ofNatR_pos (by decide : 2 > 0)) (ofNatR_pos hNpos)
    have hlogN_gt : ofNatR (2 * m) * RealLogField.log α - RealLogField.log (ofNatR 2) <
        RealLogField.log (ofNatR (lucasN P Ql m)) := by
      rw [hlogV_eq, RealLogField.add_comm] at hlogV_lo
      exact sub_lt_of_lt_add' hlogV_lo
    have hA_gt : AStarR * (ofNatR (2 * m) * RealLogField.log α) - AStarR * RealLogField.log (ofNatR 2) <
        AStarR * RealLogField.log (ofNatR (lucasN P Ql m)) := by
      have h := mul_lt_mul_of_pos_left' hApos hlogN_gt
      rwa [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg', ← RealLogField.sub_eq_add_neg] at h
    rw [hD1, ofNatR_one, RealLogField.log_one, mul_zero', add_zero'] at hatg
    have hnd2 : ¬ (2 ∣ 1) := by decide
    simp only [hnd2, ↓reduceIte] at hatg
    have hcomb := lt_trans' hA_gt hatg
    have hmove : AStarR * (ofNatR (2 * m) * RealLogField.log α) -
        (RealLogField.ofQ C2_D_ODD_N_ODD + AStarR * RealLogField.log (ofNatR 2)) -
        (RStarR / ofNatR 2) * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m ^ 2 - 1 ^ 2))) <
        YStarR * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m))) := by
      have h1 := add_lt_add_right' hcomb (AStarR * RealLogField.log (ofNatR 2))
      rw [sub_add_cancel'] at h1
      have e : (RealLogField.ofQ (R := R) C2_D_ODD_N_ODD + YStarR * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m))) +
                RStarR / ofNatR 2 * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m ^ 2 - 1 ^ 2)))) +
               AStarR * RealLogField.log (ofNatR 2) =
               YStarR * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m))) +
               ((RealLogField.ofQ C2_D_ODD_N_ODD + AStarR * RealLogField.log (ofNatR 2)) +
                RStarR / ofNatR 2 * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m ^ 2 - 1 ^ 2)))) := by ac_rfl
      rw [e] at h1
      have h2 := sub_lt_of_lt_add' h1
      rwa [← sub_sub_eq_sub_add] at h2
    have hdiv := div_lt_div_of_pos_right hYpos hmove
    rw [← div_sub_div_same, ← div_sub_div_same, RealLogField.mul_comm YStarR, mul_div_cancel' hYne,
        ← div_mul_eq_mul_div', ← div_mul_eq_mul_div', hRdiv_eq] at hdiv
    have hbase_le : (RealLogField.ofQ (R := R) C2_D_ODD_N_ODD + AStarR * RealLogField.log (ofNatR 2)) / YStarR ≤
        RealLogField.ofQ C_UNIV_BASE_1_Q_hi := by
      have hnum : RealLogField.ofQ (R := R) C2_D_ODD_N_ODD + AStarR * RealLogField.log (ofNatR 2) ≤
                  RealLogField.ofQ (C2_D_ODD_N_ODD + A_Q_hi * L2_hi) := by
        rw [RealLogField.ofQ_add, RealLogField.ofQ_mul]
        exact RealLogField.add_le_add_left
          (RealLogField.le_trans (mul_le_mul_of_nonneg_left' (le_of_lt' hApos) hlog2_le)
            (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) (AStarR_boundsR (R := R)).2)) _
      have hnum_nn : (0 : R) ≤ RealLogField.ofQ (C2_D_ODD_N_ODD + A_Q_hi * L2_hi) := ofQ_nonneg (by decide)
      unfold C_UNIV_BASE_1_Q_hi
      rw [ofQ_div _ _ (by decide)]
      exact RealLogField.le_trans (div_le_div_of_pos_right hYpos hnum)
        (div_le_div_of_nonneg_left hnum_nn hY_lo_pos (YStarR_boundsR (R := R)).1)
    rw [hD1]
    exact lt_of_le_of_lt' (sub_le_sub' (sub_le_sub' (RealLogField.le_refl _) hbase_le) (RealLogField.le_refl _)) hdiv
  · -- Case `D_m = 2` and `N_m = V_{2m}`!
    simp only [hcond, ↓reduceIte]
    have hD2 : lucasD P m = 2 := by unfold lucasD; simp [hcond]
    have hVN : lucasV P Ql (2 * m) = (lucasN P Ql m : Int) := by
      rw [← hscale]; simp [hcond]
    rw [hVN, ofIntR_ofNat] at hlogV_lo
    have hA_gt : AStarR * (ofNatR (2 * m) * RealLogField.log α) <
        AStarR * RealLogField.log (ofNatR (lucasN P Ql m)) :=
      mul_lt_mul_of_pos_left' hApos hlogV_lo
    rw [hD2] at hatg
    have hd2 : 2 ∣ 2 := Nat.dvd_refl 2
    simp only [hd2, ↓reduceIte] at hatg
    have hcomb := lt_trans' hA_gt hatg
    have hmove : AStarR * (ofNatR (2 * m) * RealLogField.log α) -
        (RealLogField.ofQ C2_D_EVEN + (RealLogField.ofQ (Q.frac 5 6) * RStarR) * RealLogField.log (ofNatR 2)) -
        (RStarR / ofNatR 2) * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m ^ 2 - 2 ^ 2))) <
        YStarR * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m))) := by
      have e : RealLogField.ofQ (R := R) C2_D_EVEN + YStarR * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m))) +
               RStarR / ofNatR 2 * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m ^ 2 - 2 ^ 2))) +
               RealLogField.ofQ (Q.frac 5 6) * RStarR * RealLogField.log (ofNatR 2) =
               YStarR * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m))) +
               ((RealLogField.ofQ C2_D_EVEN + RealLogField.ofQ (Q.frac 5 6) * RStarR * RealLogField.log (ofNatR 2)) +
                RStarR / ofNatR 2 * RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m ^ 2 - 2 ^ 2)))) := by ac_rfl
      rw [e] at hcomb
      have h2 := sub_lt_of_lt_add' hcomb
      rwa [← sub_sub_eq_sub_add] at h2
    have hdiv := div_lt_div_of_pos_right hYpos hmove
    rw [← div_sub_div_same, ← div_sub_div_same, RealLogField.mul_comm YStarR, mul_div_cancel' hYne,
        ← div_mul_eq_mul_div', ← div_mul_eq_mul_div', hRdiv_eq] at hdiv
    have hRpos : (0 : R) < RStarR :=
      lt_of_lt_of_le' (ofQ_pos (by decide : (0 : Q) < R_Q_lo)) (RStarR_boundsR (R := R)).1
    have hbase_le : (RealLogField.ofQ (R := R) C2_D_EVEN +
        (RealLogField.ofQ (Q.frac 5 6) * RStarR) * RealLogField.log (ofNatR 2)) / YStarR ≤
        RealLogField.ofQ C_UNIV_BASE_2_Q_hi := by
      have hnum : RealLogField.ofQ (R := R) C2_D_EVEN +
          (RealLogField.ofQ (Q.frac 5 6) * RStarR) * RealLogField.log (ofNatR 2) ≤
          RealLogField.ofQ (C2_D_EVEN + Q.frac 5 6 * R_Q_hi * L2_hi) := by
        rw [RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul]
        apply RealLogField.add_le_add_left
        have h1 := mul_le_mul_of_nonneg_left'
          (RealLogField.mul_nonneg (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 5 6)) (le_of_lt' hRpos)) hlog2_le
        have h2 := mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide : (0 : Q) ≤ L2_hi))
          (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 5 6)) (RStarR_boundsR (R := R)).2)
        exact RealLogField.le_trans h1 h2
      have hnum_nn : (0 : R) ≤ RealLogField.ofQ (C2_D_EVEN + Q.frac 5 6 * R_Q_hi * L2_hi) := ofQ_nonneg (by decide)
      unfold C_UNIV_BASE_2_Q_hi
      rw [ofQ_div _ _ (by decide)]
      exact RealLogField.le_trans (div_le_div_of_pos_right hYpos hnum)
        (div_le_div_of_nonneg_left hnum_nn hY_lo_pos (YStarR_boundsR (R := R)).1)
    rw [hD2]
    exact lt_of_le_of_lt' (sub_le_sub' (sub_le_sub' (RealLogField.le_refl _) hbase_le) (RealLogField.le_refl _)) hdiv

/-- **Uniform Per-Step Lucas Lower Bound:** uses `C_UNIV_BASE_1_Q_hi` uniformly for all `m ≥ 1`
    and any upper bound `R_rad` on `log P(N_m^2 - D_m^2)`. -/
theorem lucas_step_log_lower_rad {R : Type} [RealLogField R]
    {P Ql : Int} (hP : P ≥ 1) (hQ : Ql = 1 ∨ Ql = -1) (hΔ : lucasDelta P Ql > 0)
    {m : Nat} (hm : m ≥ 1) {R_rad : R}
    (hR : RealLogField.log (ofNatR (R := R) (unitaryPart (lucasN P Ql m ^ 2 - lucasD P m ^ 2))) ≤ R_rad) :
    (AStarR / YStarR) * (ofNatR (2 * m) * RealLogField.log (lucasAlpha (R := R) P Ql)) -
    RealLogField.ofQ C_UNIV_BASE_1_Q_hi -
    (RStarR / (ofNatR 2 * YStarR)) * R_rad <
    RealLogField.log (ofNatR (unitaryPart (lucasN P Ql m))) := by
  have hfine := lucas_step_log_lower_fine (R := R) hP hQ hΔ hm
  have hC2_le_C1 : RealLogField.ofQ (R := R) (if P % 2 = 0 ∨ m % 3 = 0 then C_UNIV_BASE_1_Q_hi else C_UNIV_BASE_2_Q_hi) ≤
      RealLogField.ofQ C_UNIV_BASE_1_Q_hi := by
    split
    · exact RealLogField.le_refl _
    · exact RealLogField.ofQ_le_iff.mpr (by decide)
  have hR2Y_nn : (0 : R) ≤ RStarR / (ofNatR 2 * YStarR) :=
    RealLogField.le_trans (ofQ_nonneg (by decide : (0 : Q) ≤ R2Y_Q_lo)) (R2Y_star_boundsR (R := R)).1
  exact lt_of_le_of_lt'
    (sub_le_sub' (sub_le_sub' (RealLogField.le_refl _) hC2_le_C1)
      (mul_le_mul_of_nonneg_left' hR2Y_nn hR))
    hfine

-- ============================================================================
-- PART 4: THEOREM 1 — NON-WALL–SUN–SUN PRIMES (`W_Fib(X) > 0.106081 log X - 22.15`)
-- ============================================================================

/-- **Theorem 1 (Exact Algebraic Slope Form — Unconditional for ALL real `X ≥ 2`):**
    `W_Fib(X) > ((5 - √10) / (36 log φ)) * log X - 22.15`.
    Uses BOTH the `3 ∣ k` exact 1/3 density AND the `5 ∣ k` bonus `5^3 ∣ 5 F_{2k}^2 ⇒ P(N_k^2 - D_k^2) = 1`! -/
theorem non_wall_sun_sun_lower_bound_exact {R : Type} [RealLogField R]
    {X : R} (hX2 : ofNatR 2 ≤ X) :
    ((ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log (phiR (R := R)))) *
      RealLogField.log X - RealLogField.ofQ (Q.frac 2215 100) <
    ofNatR (nonWallSunSunCount X) := by
  have hP : (1 : Int) ≥ 1 := by omega
  have hQ : (-1 : Int) = 1 ∨ (-1 : Int) = -1 := Or.inr rfl
  have hΔ : lucasDelta 1 (-1) > 0 := by decide
  have hlogφ_pos : (0 : R) < RealLogField.log (phiR (R := R)) := log_pos_of_gt_one phiR_gt_one
  have hφ_pos : (0 : R) < phiR := lt_trans' RealLogField.zero_lt_one phiR_gt_one
  have h2logφ_pos : (0 : R) < ofNatR 2 * RealLogField.log (phiR (R := R)) :=
    RealLogField.mul_pos (ofNatR_pos (by decide : 2 > 0)) hlogφ_pos
  have hXpos : (0 : R) < X := lt_of_lt_of_le' (ofNatR_pos (by decide : 2 > 0)) hX2
  have hlogX_pos : (0 : R) < RealLogField.log X :=
    log_pos_of_gt_one (lt_of_lt_of_le' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hX2)
  have hslope_eq : (ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR) =
      (AStarR / YStarR) / (ofNatR 4 * RealLogField.log phiR) := by
    rw [AStar_div_YStar_eq, div_div' (ne_of_gt (ofNatR_pos (by decide : 9 > 0)))
          (ne_of_gt (RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) hlogφ_pos))]
    congr 1; rw [← RealLogField.mul_assoc, ← ofNatR_mul]
  have hslope_le_hi : (ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR) ≤
      RealLogField.ofQ CFIB_Q_hi := by
    rw [hslope_eq]
    unfold CFIB_Q_hi
    rw [ofQ_div _ _ (by decide), RealLogField.ofQ_mul]
    have h4log_lo : RealLogField.ofQ (R := R) 4 * RealLogField.ofQ LOGPHI_Q_lo ≤ ofNatR 4 * RealLogField.log phiR :=
      mul_le_mul_of_nonneg_left' (ofNatR_nonneg 4) (log_phiR_boundsR (R := R)).1
    have h4log_lo_pos : (0 : R) < RealLogField.ofQ 4 * RealLogField.ofQ LOGPHI_Q_lo :=
      RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) (ofQ_pos (by decide))
    exact RealLogField.le_trans
      (div_le_div_of_pos_right (RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) hlogφ_pos) (AY_star_boundsR (R := R)).2)
      (div_le_div_of_nonneg_left (ofQ_nonneg (by decide)) h4log_lo_pos h4log_lo)
  -- Regime split at `log X ≤ 200` vs `log X > 200`!
  by_cases hsmall : RealLogField.log X ≤ ofNatR 200
  · -- **Regime 1: `log X ≤ 200`** ⇒ LHS `< 0 ≤ W_Fib(X)`!
    have h1 : ((ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR)) *
              RealLogField.log X ≤ RealLogField.ofQ (CFIB_Q_hi * 200) := by
      rw [RealLogField.ofQ_mul]
      exact RealLogField.le_trans
        (mul_le_mul_of_nonneg_right' (le_of_lt' hlogX_pos) hslope_le_hi)
        (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide : (0 : Q) ≤ CFIB_Q_hi)) hsmall)
    have hlt2215 : ((ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR)) *
                   RealLogField.log X < RealLogField.ofQ (Q.frac 2215 100) :=
      lt_of_le_of_lt' h1 (ofQ_lt_iff.mpr lifted_Q_master_certs.2.2.2.2.2.2.2.2.1)
    have hneg : ((ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR)) *
                RealLogField.log X - RealLogField.ofQ (Q.frac 2215 100) < 0 := by
      have h := sub_lt_sub_right' hlt2215 (RealLogField.ofQ (Q.frac 2215 100))
      rwa [sub_self'] at h
    exact lt_of_lt_of_le' hneg (ofNatR_nonneg _)
  · -- **Regime 2: `log X > 200`** ⇒ `X > 2^37 > 10^10 + 1`, `log X - log(X-1) < 10^{-10}`, `K ≥ 207`!
    have hlogX_gt200 : ofNatR (R := R) 200 < RealLogField.log X := by
      rcases RealLogField.le_total (RealLogField.log X) (ofNatR 200) with h1 | h2
      · exact absurd h1 hsmall
      · rw [RealLogField.lt_iff_le_not_le]; exact ⟨h2, hsmall⟩
    have hX1_pos : (0 : R) < X - 1 :=
      sub_pos_of_lt (lt_of_lt_of_le' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hX2)
    have hX_gt_2pow37 : ofNatR (R := R) (2 ^ 37) < X := by
      have hlog37 : RealLogField.log (ofNatR (R := R) (2 ^ 37)) < RealLogField.log X := by
        rw [log_ofNatR_pow (by decide : 2 > 0) 37]
        have h1 : ofNatR (R := R) 37 * RealLogField.log (ofNatR 2) ≤ RealLogField.ofQ (Q.ofNat 37 * L2_hi) := by
          rw [RealLogField.ofQ_mul]
          exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg 37) RealLogField.log_L2_bounds.2
        have h2 : RealLogField.ofQ (R := R) (Q.ofNat 37 * L2_hi) < ofNatR 200 :=
          ofQ_lt_iff.mpr lifted_Q_master_certs.2.2.2.2.2.2.2.2.2.1
        exact lt_trans' (lt_of_le_of_lt' h1 h2) hlogX_gt200
      have he := RealLogField.exp_strictMono hlog37
      rwa [RealLogField.exp_log (ofNatR_pos (Nat.pow_pos (by decide))), RealLogField.exp_log hXpos] at he
    have hX1_gt_1e10 : ofNatR (R := R) 10000000000 < X - 1 := by
      have hnat : 10000000000 + 1 < 2 ^ 37 := by decide
      have h1 : ofNatR (R := R) 10000000000 + 1 < X := by
        rw [← ofNatR_one, ← ofNatR_add]
        exact lt_trans' (ofNatR_lt hnat) hX_gt_2pow37
      exact lt_sub_of_add_lt' h1
    have hlog_diff_lt : RealLogField.log X - RealLogField.log (X - 1) < RealLogField.ofQ (Q.frac 1 10000000000) := by
      rw [← log_div hXpos hX1_pos, div_sub_one_eq (ne_of_gt hX1_pos)]
      have h1 : RealLogField.log (1 + RealLogField.inv (X - 1)) ≤ RealLogField.inv (X - 1) :=
        log_one_add_le (le_of_lt' (inv_pos' hX1_pos))
      have h2 : RealLogField.inv (X - 1) < RealLogField.inv (ofNatR (R := R) 10000000000) := by
        have hmul := mul_lt_mul_of_pos_left' (inv_pos' (ofNatR_pos (by decide : 10000000000 > 0))) hX1_gt_1e10
        rw [inv_mul_cancel' (ne_of_gt (ofNatR_pos (by decide : 10000000000 > 0)))] at hmul
        have hmul2 := mul_lt_mul_of_pos_right' (inv_pos' hX1_pos) hmul
        rwa [RealLogField.one_mul, RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hX1_pos), mul_one'] at hmul2
      have hq : RealLogField.inv (ofNatR (R := R) 10000000000) = RealLogField.ofQ (Q.frac 1 10000000000) := by
        rw [show Q.frac 1 10000000000 = Q.inv (Q.ofNat 10000000000) by decide,
            RealLogField.ofQ_inv _ (by decide)]; rfl
      rw [hq] at h2
      exact lt_of_le_of_lt' h1 h2
    have hlogX1_gt : RealLogField.log X - RealLogField.ofQ (Q.frac 1 10000000000) < RealLogField.log (X - 1) := by
      have h := add_lt_add_right' hlog_diff_lt (RealLogField.log (X - 1))
      rw [sub_add_cancel'] at h
      exact sub_lt_of_lt_add' (by rwa [RealLogField.add_comm] at h)
    have hlogX1_gt_207 : ofNatR (R := R) 207 * (ofNatR 2 * RealLogField.log phiR) < RealLogField.log (X - 1) := by
      have h1 : ofNatR (R := R) 207 * (ofNatR 2 * RealLogField.log phiR) ≤
                RealLogField.ofQ (Q.ofNat 207 * (2 * LOGPHI_Q_hi)) := by
        rw [RealLogField.ofQ_mul, RealLogField.ofQ_mul]
        exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg 207)
          (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) (log_phiR_boundsR (R := R)).2)
      have h2 : RealLogField.ofQ (R := R) (Q.ofNat 207 * (2 * LOGPHI_Q_hi)) <
                ofNatR 200 - RealLogField.ofQ (Q.frac 1 10000000000) := by
        rw [ofNatR, ← ofQ_sub]
        exact ofQ_lt_iff.mpr lifted_Q_master_certs.2.2.2.2.2.2.2.2.2.2.1
      have h3 : ofNatR (R := R) 200 - RealLogField.ofQ (Q.frac 1 10000000000) <
                RealLogField.log X - RealLogField.ofQ (Q.frac 1 10000000000) :=
        sub_lt_sub_right' hlogX_gt200 _
      exact lt_trans' (lt_of_le_of_lt' h1 h2) (lt_trans' h3 hlogX1_gt)
    -- Let `K := natFloor (log(X - 1) / (2 log φ))`, so `K ≥ 207`!
    let ratio : R := RealLogField.log (X - 1) / (ofNatR 2 * RealLogField.log phiR)
    have hratio_pos : (0 : R) < ratio :=
      div_pos' (lt_trans' (RealLogField.mul_pos (ofNatR_pos (by decide : 207 > 0)) h2logφ_pos) hlogX1_gt_207) h2logφ_pos
    let K : Nat := RealLogField.natFloor ratio
    have hK_ge_207 : K ≥ 207 :=
      (le_natFloor_iff (le_of_lt' hratio_pos) 207).mpr (le_of_lt' (lt_div_of_mul_lt' h2logφ_pos hlogX1_gt_207))
    have hK_pos : K ≥ 1 := by omega
    have hK_le : ofNatR (2 * 1 * K) * RealLogField.log (lucasAlpha (R := R) 1 (-1)) ≤ RealLogField.log (X - 1) := by
      have hfl := RealLogField.natFloor_le ratio (le_of_lt' hratio_pos)
      have hmul := mul_le_mul_of_nonneg_right' (le_of_lt' h2logφ_pos) hfl
      rw [div_mul_cancel' (ne_of_gt h2logφ_pos)] at hmul
      have hLHS : ofNatR (R := R) (2 * 1 * K) * RealLogField.log (lucasAlpha 1 (-1)) =
                  ofNatR K * (ofNatR 2 * RealLogField.log phiR) := by
        rw [Nat.mul_one, ofNatR_mul]; change (ofNatR 2 * ofNatR K) * RealLogField.log phiR = _; ac_rfl
      rwa [hLHS]
    have hlt_Ksucc : ratio < ofNatR (K + 1) := RealLogField.lt_natFloor_succ ratio (le_of_lt' hratio_pos)
    -- Sum `lucas_step_log_lower_fine` over `m ∈ range1 K`!
    have hstep_fib : ∀ m ∈ range1 K,
        (AStarR / YStarR) * (ofNatR (2 * m) * RealLogField.log (phiR (R := R))) -
        (RealLogField.ofQ C_UNIV_BASE_2_Q_hi +
          (if decide (3 ∣ m) then RealLogField.ofQ (C_UNIV_BASE_1_Q_hi - C_UNIV_BASE_2_Q_hi) else 0)) -
        (RealLogField.ofQ S5_Q_hi - (if decide (5 ∣ m) then RealLogField.ofQ S5_Q_hi else 0)) <
        RealLogField.log (ofNatR (unitaryPart (lucasN 1 (-1) m))) := by
      intro m hm_mem
      have ⟨hm1, _⟩ := mem_range1_iff.mp hm_mem
      have hfine := lucas_step_log_lower_fine (R := R) hP hQ hΔ hm1
      have hbase_eq : RealLogField.ofQ (R := R) (if (1 : Int) % 2 = 0 ∨ m % 3 = 0 then C_UNIV_BASE_1_Q_hi else C_UNIV_BASE_2_Q_hi) =
          RealLogField.ofQ C_UNIV_BASE_2_Q_hi +
          (if decide (3 ∣ m) then RealLogField.ofQ (C_UNIV_BASE_1_Q_hi - C_UNIV_BASE_2_Q_hi) else 0) := by
        by_cases h3 : 3 ∣ m
        · have hc : (1 : Int) % 2 = 0 ∨ m % 3 = 0 := Or.inr (Nat.mod_eq_zero_of_dvd h3)
          have hd : decide (3 ∣ m) = true := decide_eq_true h3
          simp only [hc, hd, ↓reduceIte, ofQ_sub]
          rw [RealLogField.add_comm, sub_add_cancel']
        · have hc : ¬ ((1 : Int) % 2 = 0 ∨ m % 3 = 0) := by
            intro h; rcases h with h1 | h2
            · omega
            · exact h3 (Nat.dvd_of_mod_eq_zero h2)
          have hd : decide (3 ∣ m) = false := decide_eq_false h3
          simp only [hc, hd, Bool.false_eq_true, ↓reduceIte, add_zero']
      have hrad_le : (RStarR (R := R) / (ofNatR 2 * YStarR)) *
          RealLogField.log (ofNatR (unitaryPart (lucasN 1 (-1) m ^ 2 - lucasD 1 m ^ 2))) ≤
          RealLogField.ofQ S5_Q_hi - (if decide (5 ∣ m) then RealLogField.ofQ S5_Q_hi else 0) := by
        by_cases h5 : 5 ∣ m
        · have hd : decide (5 ∣ m) = true := decide_eq_true h5
          simp only [hd, ↓reduceIte, sub_self']
          rw [fib_unitaryPart_eq_one_of_five_dvd hm1 h5, ofNatR_one, RealLogField.log_one, mul_zero']
          exact RealLogField.le_refl 0
        · have hd : decide (5 ∣ m) = false := decide_eq_false h5
          simp only [hd, Bool.false_eq_true, ↓reduceIte, sub_zero']
          have hdvd5 : unitaryPart (lucasN 1 (-1) m ^ 2 - lucasD 1 m ^ 2) ∣ 5 := by
            have h := lucasN_sq_sub_D_sq_unitary_dvd_radOdd hP hQ hΔ hm1
            have h5r : radOdd (lucasDelta 1 (-1)).natAbs = 5 := radOdd_five
            rwa [h5r] at h
          have hupos : unitaryPart (lucasN 1 (-1) m ^ 2 - lucasD 1 m ^ 2) > 0 := by
            apply unitaryPart_pos
            have hlt := lucasD_lt_lucasN hP hQ hΔ hm1
            have hsq : lucasD 1 m ^ 2 < lucasN 1 (-1) m ^ 2 := by
              rw [Nat.pow_two, Nat.pow_two]
              exact Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (by omega)
            omega
          have hlog_le5 : RealLogField.log (ofNatR (R := R) (unitaryPart (lucasN 1 (-1) m ^ 2 - lucasD 1 m ^ 2))) ≤
              RealLogField.ofQ L5_hi :=
            RealLogField.le_trans
              (RealLogField.log_mono (ofNatR_pos hupos) (ofNatR_le (Nat.le_of_dvd (by decide) hdvd5)))
              RealLogField.log_L5_bounds.2
          have hR2Y_nn : (0 : R) ≤ RStarR / (ofNatR 2 * YStarR) :=
            RealLogField.le_trans (ofQ_nonneg (by decide : (0 : Q) ≤ R2Y_Q_lo)) (R2Y_star_boundsR (R := R)).1
          unfold S5_Q_hi
          rw [RealLogField.ofQ_mul]
          exact RealLogField.le_trans
            (mul_le_mul_of_nonneg_left' hR2Y_nn hlog_le5)
            (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) (R2Y_star_boundsR (R := R)).2)
      rw [hbase_eq] at hfine
      exact lt_of_le_of_lt' (sub_le_sub' (RealLogField.le_refl _) hrad_le) hfine
    have hsum_lt := sumMapR_lt (L := range1 K) (by
      intro hnil; have hlen := range1_length K; rw [hnil] at hlen; simp at hlen; omega) hstep_fib
    rw [sumMapR_sub, sumMapR_sub] at hsum_lt
    have hmain_sum : sumMapR (range1 K) (fun m => (AStarR / YStarR) * (ofNatR (2 * m) * RealLogField.log (phiR (R := R)))) =
        (AStarR / YStarR) * (ofNatR K * ofNatR (K + 1)) * RealLogField.log phiR := by
      have hrew : sumMapR (range1 K) (fun m => (AStarR / YStarR) * (ofNatR (2 * m) * RealLogField.log (phiR (R := R)))) =
          (AStarR / YStarR) * ((ofNatR 2 * sumMapR (range1 K) (fun m => ofNatR m)) * RealLogField.log phiR) := by
        rw [← sumMapR_mul_left (range1 K) (ofNatR 2), ← sumMapR_mul_right, ← sumMapR_mul_left]
        apply RealLogField.le_antisymm <;> exact sumMapR_le (fun m _ => by
          rw [ofNatR_mul]; have e : (AStarR (R := R) / YStarR) * ((ofNatR 2 * ofNatR m) * RealLogField.log phiR) =
            (AStarR / YStarR) * (ofNatR 2 * ofNatR m * RealLogField.log phiR) := by ac_rfl
          rw [e]; exact RealLogField.le_refl _)
      rw [hrew, sumMapR_range1_id K]; ac_rfl
    have hbase_sum_le : sumMapR (range1 K) (fun m =>
        RealLogField.ofQ (R := R) C_UNIV_BASE_2_Q_hi +
        (if decide (3 ∣ m) then RealLogField.ofQ (C_UNIV_BASE_1_Q_hi - C_UNIV_BASE_2_Q_hi) else 0)) ≤
        ofNatR K * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi +
                    RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_1_Q_hi) := by
      rw [sumMapR_add, sumMapR_const, range1_length, sumMapR_filter_const, count_dvd_range1 (by decide : 3 ≥ 1) K]
      have hK3_le : ofNatR (R := R) (K / 3) ≤ ofNatR K * RealLogField.ofQ (Q.frac 1 3) := by
        apply cancel_pos_left (ofNatR_pos (by decide : 3 > 0))
        rw [← ofNatR_mul]
        have hRHS : ofNatR (R := R) 3 * (ofNatR K * RealLogField.ofQ (Q.frac 1 3)) = ofNatR K := by
          have e : ofNatR (R := R) 3 * (ofNatR K * RealLogField.ofQ (Q.frac 1 3)) =
                   ofNatR K * (RealLogField.ofQ (Q.ofNat 3) * RealLogField.ofQ (Q.frac 1 3)) := by
            show ofNatR 3 * (ofNatR K * RealLogField.ofQ (Q.frac 1 3)) =
                 ofNatR K * (ofNatR 3 * RealLogField.ofQ (Q.frac 1 3)); ac_rfl
          rw [e, ← RealLogField.ofQ_mul, show Q.ofNat 3 * Q.frac 1 3 = 1 by decide, RealLogField.ofQ_one, mul_one']
        rw [hRHS]
        exact ofNatR_le (by have := Nat.div_add_mod K 3; omega)
      have hdiff_nn : (0 : R) ≤ RealLogField.ofQ (C_UNIV_BASE_1_Q_hi - C_UNIV_BASE_2_Q_hi) :=
        ofQ_nonneg (by decide)
      have h1 := RealLogField.add_le_add_left (mul_le_mul_of_nonneg_right' hdiff_nn hK3_le)
        (ofNatR K * RealLogField.ofQ C_UNIV_BASE_2_Q_hi)
      have hRHS_eq : ofNatR (R := R) K * RealLogField.ofQ C_UNIV_BASE_2_Q_hi +
          ofNatR K * RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ (C_UNIV_BASE_1_Q_hi - C_UNIV_BASE_2_Q_hi) =
          ofNatR K * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi +
                      RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_1_Q_hi) := by
        rw [RealLogField.mul_assoc, ← RealLogField.left_distrib]
        congr 1
        rw [ofQ_sub, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
        have h13 : (1 : R) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi + -(RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi) =
                   RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi := by
          rw [← neg_mul', ← right_distrib', ← RealLogField.ofQ_one, ← RealLogField.ofQ_neg, ← RealLogField.ofQ_add,
              show (1 : Q) + -Q.frac 1 3 = Q.frac 2 3 by decide]
        have e : RealLogField.ofQ (R := R) C_UNIV_BASE_2_Q_hi +
                 (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_1_Q_hi +
                  -(RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi)) =
                 ((1 : R) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi +
                  -(RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi)) +
                 RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_1_Q_hi := by
          rw [RealLogField.one_mul]; ac_rfl
        rw [e, h13]
      rwa [hRHS_eq] at h1
    have hrad_sum_le : sumMapR (range1 K) (fun m =>
        RealLogField.ofQ (R := R) S5_Q_hi - (if decide (5 ∣ m) then RealLogField.ofQ S5_Q_hi else 0)) ≤
        ofNatR K * (RealLogField.ofQ S5_Q_hi - RealLogField.ofQ (Q.frac 1 5) * RealLogField.ofQ S5_Q_lo) +
        RealLogField.ofQ S5_Q_hi := by
      rw [sumMapR_sub, sumMapR_const, range1_length, sumMapR_filter_const, count_dvd_range1 (by decide : 5 ≥ 1) K]
      have hK5_ge : ofNatR (R := R) K * RealLogField.ofQ (Q.frac 1 5) - 1 ≤ ofNatR (K / 5) := by
        apply cancel_pos_left (ofNatR_pos (by decide : 5 > 0))
        rw [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg', mul_one', ← RealLogField.sub_eq_add_neg]
        have hLHS : ofNatR (R := R) 5 * (ofNatR K * RealLogField.ofQ (Q.frac 1 5)) = ofNatR K := by
          have e : ofNatR (R := R) 5 * (ofNatR K * RealLogField.ofQ (Q.frac 1 5)) =
                   ofNatR K * (RealLogField.ofQ (Q.ofNat 5) * RealLogField.ofQ (Q.frac 1 5)) := by
            show ofNatR 5 * (ofNatR K * RealLogField.ofQ (Q.frac 1 5)) =
                 ofNatR K * (ofNatR 5 * RealLogField.ofQ (Q.frac 1 5)); ac_rfl
          rw [e, ← RealLogField.ofQ_mul, show Q.ofNat 5 * Q.frac 1 5 = 1 by decide, RealLogField.ofQ_one, mul_one']
        rw [hLHS, ← ofNatR_mul]
        have hnat : K ≤ 5 * (K / 5) + 5 := by have := Nat.div_add_mod K 5; have := Nat.mod_lt K (by decide : 5 > 0); omega
        have hle := ofNatR_le (R := R) hnat
        rw [ofNatR_add] at hle
        have h2 := add_le_add_right' hle (-ofNatR 5)
        rwa [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg] at h2
      have hS5_nn : (0 : R) ≤ RealLogField.ofQ S5_Q_hi := ofQ_nonneg (by decide)
      have h1 := sub_le_sub' (RealLogField.le_refl (ofNatR (R := R) K * RealLogField.ofQ S5_Q_hi))
        (mul_le_mul_of_nonneg_right' hS5_nn hK5_ge)
      have hS5_lo_le : RealLogField.ofQ (R := R) S5_Q_hi - RealLogField.ofQ (Q.frac 1 5) * RealLogField.ofQ S5_Q_hi ≤
          RealLogField.ofQ S5_Q_hi - RealLogField.ofQ (Q.frac 1 5) * RealLogField.ofQ S5_Q_lo :=
        sub_le_sub' (RealLogField.le_refl _)
          (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) (RealLogField.ofQ_le_iff.mpr (by decide)))
      have hEq : ofNatR (R := R) K * RealLogField.ofQ S5_Q_hi -
          (ofNatR K * RealLogField.ofQ (Q.frac 1 5) - 1) * RealLogField.ofQ S5_Q_hi =
          ofNatR K * (RealLogField.ofQ S5_Q_hi - RealLogField.ofQ (Q.frac 1 5) * RealLogField.ofQ S5_Q_hi) +
          RealLogField.ofQ S5_Q_hi := by
        repeat rw [RealLogField.sub_eq_add_neg]
        rw [right_distrib', neg_mul', RealLogField.one_mul, neg_add', neg_neg',
            RealLogField.left_distrib, mul_neg', RealLogField.mul_assoc]
        ac_rfl
      rw [hEq] at h1
      exact RealLogField.le_trans h1
        (add_le_add_right' (mul_le_mul_of_nonneg_left' (ofNatR_nonneg K) hS5_lo_le) _)
    -- Combine RHS with `lucas_counting_upper_bound` at `k = 1`!
    have hRHS_eq : sumMapR (range1 K) (fun m => RealLogField.log (ofNatR (R := R) (unitaryPart (lucasN 1 (-1) m)))) =
        sumMapR (range1 K) (fun m => RealLogField.log (ofNatR (lucasPrimPart 1 (-1) 1 m))) := by
      apply RealLogField.le_antisymm <;> exact sumMapR_le (fun m hm => by
        rw [lucasPrimPart_one_eq hP hQ hΔ (mem_range1_iff.mp hm).1]; exact RealLogField.le_refl _)
    have hcount := lucas_counting_upper_bound hP hQ hΔ (by decide : 1 ≥ 1) hX2 hK_pos hK_le
    rw [Nat.mul_one] at hcount
    have hmono : nonLucasWieferichCount 1 (-1) X 4 ≤ nonWallSunSunCount X :=
      nonLucasWieferichCount_mono_dvd 1 (-1) X (Nat.one_dvd 4)
    have hRHS_le : sumMapR (range1 K) (fun m => RealLogField.log (ofNatR (R := R) (unitaryPart (lucasN 1 (-1) m)))) ≤
        ofNatR (nonWallSunSunCount X) * (ofNatR (2 * K) * RealLogField.log phiR) +
        RealLogField.inv (powR phiR (4 * K)) := by
      rw [hRHS_eq]
      exact RealLogField.le_trans hcount
        (add_le_add_right' (mul_le_mul_of_nonneg_right'
          (RealLogField.mul_nonneg (ofNatR_nonneg _) (le_of_lt' hlogφ_pos)) (ofNatR_le hmono)) _)
    rw [hmain_sum] at hsum_lt
    have hchain := lt_of_le_of_lt'
      (sub_le_sub' (sub_le_sub' (RealLogField.le_refl _) hbase_sum_le) hrad_sum_le)
      (lt_of_lt_of_le' hsum_lt hRHS_le)
    -- Pure algebraic identity matching `C_FIB_AVG_WITH5_Q_hi` (zero big-`Q` `decide`!):
    have hCavg_eq :
        (RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi +
         RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_1_Q_hi) +
        (RealLogField.ofQ S5_Q_hi - RealLogField.ofQ (Q.frac 1 5) * RealLogField.ofQ S5_Q_lo) =
        RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi := by
      unfold C_FIB_AVG_WITH5_Q_hi C_FIB_AVG_NO5_Q_hi
      rw [ofQ_sub, RealLogField.ofQ_add, RealLogField.ofQ_mul, RealLogField.ofQ_mul, RealLogField.ofQ_mul,
          RealLogField.ofQ_add, RealLogField.ofQ_add, RealLogField.left_distrib, RealLogField.left_distrib]
      have h2313 : RealLogField.ofQ (R := R) (Q.frac 2 3) * RealLogField.ofQ S5_Q_hi +
                   RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ S5_Q_hi = RealLogField.ofQ S5_Q_hi := by
        rw [← right_distrib', ← RealLogField.ofQ_add, show Q.frac 2 3 + Q.frac 1 3 = 1 by decide,
            RealLogField.ofQ_one, RealLogField.one_mul]
      repeat rw [RealLogField.sub_eq_add_neg]
      conv => lhs; rw [← h2313]
      ac_rfl
    have h2Klogφ_pos : (0 : R) < ofNatR (2 * K) * RealLogField.log phiR :=
      RealLogField.mul_pos (ofNatR_pos (by omega)) hlogφ_pos
    have h2Klogφ_eq : ofNatR (R := R) (2 * K) * RealLogField.log phiR =
        ofNatR K * (ofNatR 2 * RealLogField.log phiR) := by rw [ofNatR_mul]; ac_rfl
    have hmove : (AStarR (R := R) / YStarR) * (ofNatR K * ofNatR (K + 1)) * RealLogField.log phiR -
        (ofNatR K * RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi +
          (RealLogField.ofQ S5_Q_hi + RealLogField.inv (powR phiR (4 * K)))) <
        ofNatR (nonWallSunSunCount X) * (ofNatR (2 * K) * RealLogField.log phiR) := by
      have h1 := sub_lt_of_lt_add' hchain
      have e : (AStarR (R := R) / YStarR) * (ofNatR K * ofNatR (K + 1)) * RealLogField.log phiR -
          ofNatR K * (RealLogField.ofQ (Q.frac 2 3) * RealLogField.ofQ C_UNIV_BASE_2_Q_hi +
                      RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ C_UNIV_BASE_1_Q_hi) -
          (ofNatR K * (RealLogField.ofQ S5_Q_hi - RealLogField.ofQ (Q.frac 1 5) * RealLogField.ofQ S5_Q_lo) +
            RealLogField.ofQ S5_Q_hi) -
          RealLogField.inv (powR phiR (4 * K)) =
          (AStarR / YStarR) * (ofNatR K * ofNatR (K + 1)) * RealLogField.log phiR -
          (ofNatR K * RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi +
            (RealLogField.ofQ S5_Q_hi + RealLogField.inv (powR phiR (4 * K)))) := by
        rw [← hCavg_eq]
        repeat rw [RealLogField.left_distrib (ofNatR K)]
        repeat rw [RealLogField.sub_eq_add_neg]
        repeat rw [neg_add']
        ac_rfl
      rwa [e] at h1
    have hdiv := div_lt_of_lt_mul' h2Klogφ_pos hmove
    rw [← div_sub_div_same, ← div_add_div_same] at hdiv
    have hq1 : ((AStarR (R := R) / YStarR) * (ofNatR K * ofNatR (K + 1)) * RealLogField.log phiR) /
               (ofNatR (2 * K) * RealLogField.log phiR) =
               ((AStarR / YStarR) / ofNatR 2) * ofNatR (K + 1) := by
      have h2ne : ofNatR (R := R) 2 ≠ 0 := ne_of_gt (ofNatR_pos (by decide : 2 > 0))
      apply eq_of_mul_eq_mul_left_pos h2Klogφ_pos
      rw [RealLogField.mul_comm (ofNatR (2 * K) * _), div_mul_cancel' (ne_of_gt h2Klogφ_pos), h2Klogφ_eq]
      have e : (ofNatR (R := R) K * (ofNatR 2 * RealLogField.log phiR)) * (((AStarR / YStarR) / ofNatR 2) * ofNatR (K + 1)) =
               (((AStarR / YStarR) / ofNatR 2) * ofNatR 2) * (ofNatR K * ofNatR (K + 1)) * RealLogField.log phiR := by ac_rfl
      rw [e, div_mul_cancel' h2ne]
    have hq2 : (ofNatR (R := R) K * RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi) /
               (ofNatR (2 * K) * RealLogField.log phiR) =
               RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR) := by
      apply eq_of_mul_eq_mul_left_pos h2Klogφ_pos
      rw [RealLogField.mul_comm (ofNatR (2 * K) * _), div_mul_cancel' (ne_of_gt h2Klogφ_pos), h2Klogφ_eq]
      have e : (ofNatR (R := R) K * (ofNatR 2 * RealLogField.log phiR)) *
               (RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR)) =
               ofNatR K * ((RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR)) *
                 (ofNatR 2 * RealLogField.log phiR)) := by ac_rfl
      rw [e, div_mul_cancel' (ne_of_gt h2logφ_pos)]
    rw [hq1, hq2] at hdiv
    have hAY_pos : (0 : R) < AStarR / YStarR := div_pos' AStarR_pos YStarR_pos
    have hlead : ((ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR)) *
                 RealLogField.log X - RealLogField.ofQ (CFIB_Q_hi * Q.frac 1 10000000000) <
                 ((AStarR / YStarR) / ofNatR 2) * ofNatR (K + 1) := by
      have h1 : ((AStarR (R := R) / YStarR) / ofNatR 2) * ratio < ((AStarR / YStarR) / ofNatR 2) * ofNatR (K + 1) :=
        mul_lt_mul_of_pos_left' (div_pos' hAY_pos (ofNatR_pos (by decide : 2 > 0))) hlt_Ksucc
      have h2 : ((AStarR (R := R) / YStarR) / ofNatR 2) * ratio =
                ((ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR)) *
                RealLogField.log (X - 1) := by
        rw [hslope_eq]
        show ((AStarR / YStarR) / ofNatR 2) * (RealLogField.log (X - 1) / (ofNatR 2 * RealLogField.log phiR)) = _
        rw [RealLogField.div_eq_mul_inv (AStarR / YStarR), RealLogField.div_eq_mul_inv (RealLogField.log (X - 1)),
            RealLogField.div_eq_mul_inv (AStarR / YStarR)]
        have h4eq : ofNatR (R := R) 4 * RealLogField.log phiR = ofNatR 2 * (ofNatR 2 * RealLogField.log phiR) := by
          rw [← RealLogField.mul_assoc, ← ofNatR_mul]
        rw [h4eq, inv_mul' (ne_of_gt (ofNatR_pos (by decide : 2 > 0))) (ne_of_gt h2logφ_pos)]
        ac_rfl
      rw [h2] at h1
      have hslope_pos : (0 : R) < (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR) := by
        rw [hslope_eq]; exact div_pos' hAY_pos (RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) hlogφ_pos)
      have h3 := mul_lt_mul_of_pos_left' hslope_pos hlogX1_gt
      rw [RealLogField.sub_eq_add_neg (RealLogField.log X), RealLogField.left_distrib, mul_neg', ← RealLogField.sub_eq_add_neg] at h3
      have h4 : ((ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR)) *
                RealLogField.ofQ (Q.frac 1 10000000000) ≤ RealLogField.ofQ (CFIB_Q_hi * Q.frac 1 10000000000) := by
        rw [RealLogField.ofQ_mul]
        exact mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) hslope_le_hi
      exact lt_trans' (lt_of_le_of_lt' (sub_le_sub' (RealLogField.le_refl _) h4) h3) h1
    have hsub_le : RealLogField.ofQ (R := R) C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR) +
        (RealLogField.ofQ S5_Q_hi + RealLogField.inv (powR phiR (4 * K))) / (ofNatR (2 * K) * RealLogField.log phiR) +
        RealLogField.ofQ (CFIB_Q_hi * Q.frac 1 10000000000) < RealLogField.ofQ (Q.frac 2215 100) := by
      have h2L_pos : (0 : R) < RealLogField.ofQ (2 * LOGPHI_Q_lo) := ofQ_pos (by decide)
      have h2L_le : RealLogField.ofQ (R := R) (2 * LOGPHI_Q_lo) ≤ ofNatR 2 * RealLogField.log phiR := by
        rw [RealLogField.ofQ_mul]
        exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) (log_phiR_boundsR (R := R)).1
      have ht1 : RealLogField.ofQ (R := R) C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR) ≤
          RealLogField.ofQ (C_FIB_AVG_WITH5_Q_hi / (2 * LOGPHI_Q_lo)) := by
        rw [ofQ_div _ _ (by decide)]
        exact div_le_div_of_nonneg_left (ofQ_nonneg (by decide)) h2L_pos h2L_le
      have hinv_le : RealLogField.inv (powR (phiR (R := R)) (4 * K)) ≤ RealLogField.ofQ PHI_INV4_Q_hi :=
        RealLogField.le_trans
          (inv_anti_pos (powR_pos hφ_pos 4) (powR_mono_exp (le_of_lt' phiR_gt_one) (by omega : 4 ≤ 4 * K)))
          phiR_inv4_le_Q
      have h414_pos : (0 : R) < RealLogField.ofQ (414 * LOGPHI_Q_lo) := ofQ_pos (by decide)
      have h414_le : RealLogField.ofQ (R := R) (414 * LOGPHI_Q_lo) ≤ ofNatR (2 * K) * RealLogField.log phiR := by
        rw [RealLogField.ofQ_mul]
        exact RealLogField.le_trans
          (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) (ofNatR_le (by omega : 414 ≤ 2 * K)))
          (mul_le_mul_of_nonneg_left' (ofNatR_nonneg (2 * K)) (log_phiR_boundsR (R := R)).1)
      have ht2 : (RealLogField.ofQ (R := R) S5_Q_hi + RealLogField.inv (powR phiR (4 * K))) /
          (ofNatR (2 * K) * RealLogField.log phiR) ≤
          RealLogField.ofQ ((S5_Q_hi + PHI_INV4_Q_hi) / (414 * LOGPHI_Q_lo)) := by
        rw [ofQ_div _ _ (by decide), RealLogField.ofQ_add]
        have hnn : (0 : R) ≤ RealLogField.ofQ S5_Q_hi + RealLogField.ofQ PHI_INV4_Q_hi := by
          rw [← RealLogField.ofQ_add]; exact ofQ_nonneg (by decide)
        exact RealLogField.le_trans
          (div_le_div_of_pos_right h2Klogφ_pos (RealLogField.add_le_add_left hinv_le _))
          (div_le_div_of_nonneg_left hnn h414_pos h414_le)
      have hsum3 : RealLogField.ofQ (R := R) C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR) +
          (RealLogField.ofQ S5_Q_hi + RealLogField.inv (powR phiR (4 * K))) / (ofNatR (2 * K) * RealLogField.log phiR) +
          RealLogField.ofQ (CFIB_Q_hi * Q.frac 1 10000000000) ≤
          RealLogField.ofQ (C_FIB_AVG_WITH5_Q_hi / (2 * LOGPHI_Q_lo) +
            (S5_Q_hi + PHI_INV4_Q_hi) / (414 * LOGPHI_Q_lo) + CFIB_Q_hi * Q.frac 1 10000000000) := by
        rw [RealLogField.ofQ_add, RealLogField.ofQ_add]
        exact add_le_add_right' (add_le_add' ht1 ht2) _
      exact lt_of_le_of_lt' hsum3 (ofQ_lt_iff.mpr lifted_Q_master_certs.2.2.2.2.2.2.2.2.2.2.2.1)
    have hfinal := lt_trans'
      (sub_lt_sub_right' hlead (RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR) +
        (RealLogField.ofQ S5_Q_hi + RealLogField.inv (powR phiR (4 * K))) / (ofNatR (2 * K) * RealLogField.log phiR)))
      hdiv
    have hrearr : ((ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR)) *
        RealLogField.log X - RealLogField.ofQ (CFIB_Q_hi * Q.frac 1 10000000000) -
        (RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR) +
          (RealLogField.ofQ S5_Q_hi + RealLogField.inv (powR phiR (4 * K))) / (ofNatR (2 * K) * RealLogField.log phiR)) =
        ((ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR)) * RealLogField.log X -
        (RealLogField.ofQ C_FIB_AVG_WITH5_Q_hi / (ofNatR 2 * RealLogField.log phiR) +
          (RealLogField.ofQ S5_Q_hi + RealLogField.inv (powR phiR (4 * K))) / (ofNatR (2 * K) * RealLogField.log phiR) +
          RealLogField.ofQ (CFIB_Q_hi * Q.frac 1 10000000000)) := by
      repeat rw [RealLogField.sub_eq_add_neg]
      repeat rw [neg_add']
      ac_rfl
    rw [hrearr] at hfinal
    exact lt_trans' (sub_lt_sub_left' hsub_le) hfinal

/-- **Theorem 1 (Headline Numeric Form — Unconditional for ALL real `X ≥ 2`):**
    `W_Fib(X) > 0.106081 * log X - 22.15`. -/
theorem non_wall_sun_sun_lower_bound {R : Type} [RealLogField R]
    {X : R} (hX2 : ofNatR 2 ≤ X) :
    RealLogField.ofQ (Q.frac 106081 1000000) * RealLogField.log X - RealLogField.ofQ (Q.frac 2215 100) <
    ofNatR (nonWallSunSunCount X) := by
  have hlogφ_pos : (0 : R) < RealLogField.log (phiR (R := R)) := log_pos_of_gt_one phiR_gt_one
  have hlogX_pos : (0 : R) < RealLogField.log X :=
    log_pos_of_gt_one (lt_of_lt_of_le' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hX2)
  have hslope_ge : RealLogField.ofQ (R := R) (Q.frac 106081 1000000) ≤
      (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR) := by
    have h1 : RealLogField.ofQ (R := R) (Q.frac 106081 1000000) ≤ RealLogField.ofQ CFIB_Q_lo :=
      RealLogField.ofQ_le_iff.mpr (Q.le_of_lt lifted_Q_master_certs.2.2.2.1)
    have h2 : RealLogField.ofQ (R := R) CFIB_Q_lo ≤
        (AStarR / YStarR) / (ofNatR 4 * RealLogField.log phiR) := by
      unfold CFIB_Q_lo
      rw [ofQ_div _ _ (by decide), RealLogField.ofQ_mul]
      have h4pos : (0 : R) < ofNatR 4 * RealLogField.log phiR :=
        RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) hlogφ_pos
      have h4le : ofNatR (R := R) 4 * RealLogField.log phiR ≤ RealLogField.ofQ 4 * RealLogField.ofQ LOGPHI_Q_hi :=
        mul_le_mul_of_nonneg_left' (ofNatR_nonneg 4) (log_phiR_boundsR (R := R)).2
      exact RealLogField.le_trans
        (div_le_div_of_nonneg_left (ofQ_nonneg (by decide)) h4pos h4le)
        (div_le_div_of_pos_right h4pos (AY_star_boundsR (R := R)).1)
    have hslope_eq : (AStarR (R := R) / YStarR) / (ofNatR 4 * RealLogField.log phiR) =
        (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log phiR) := by
      rw [AStar_div_YStar_eq, div_div' (ne_of_gt (ofNatR_pos (by decide : 9 > 0)))
            (ne_of_gt (RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) hlogφ_pos))]
      congr 1; rw [← RealLogField.mul_assoc, ← ofNatR_mul]
    rw [← hslope_eq]
    exact RealLogField.le_trans h1 h2
  exact lt_of_le_of_lt'
    (sub_le_sub' (mul_le_mul_of_nonneg_right' (le_of_lt' hlogX_pos) hslope_ge) (RealLogField.le_refl _))
    (non_wall_sun_sun_lower_bound_exact hX2)

/-- **Theorem 1 (Clean Corollary):** `W_Fib(X) > 0.10608 * log X - 23` for all `X ≥ 2`. -/
theorem non_wall_sun_sun_lower_bound_clean {R : Type} [RealLogField R]
    {X : R} (hX2 : ofNatR 2 ≤ X) :
    RealLogField.ofQ (Q.frac 10608 100000) * RealLogField.log X - ofNatR 23 <
    ofNatR (nonWallSunSunCount X) := by
  have hlogX_nn : (0 : R) ≤ RealLogField.log X :=
    log_nonneg_of_ge_one (RealLogField.le_trans (by rw [← ofNatR_one]; exact ofNatR_le (by decide)) hX2)
  exact lt_of_le_of_lt'
    (sub_le_sub' (mul_le_mul_of_nonneg_right' hlogX_nn (RealLogField.ofQ_le_iff.mpr (by decide)))
      (RealLogField.ofQ_le_iff.mpr (by decide : Q.frac 2215 100 ≤ Q.ofNat 23)))
    (non_wall_sun_sun_lower_bound hX2)

-- ============================================================================
-- PART 5: UNIFIED THEOREM 3B CORE, THEOREM 2, & FIBONACCI `k = 5^m`
-- ============================================================================

/-- **Unified Core Theorem for Lucas AP (`Theorem 3B` parameterized by `R_rad`):**
    Covers BOTH general real-quadratic Lucas sequences (`R_rad = log(radOdd Δ)`) AND
    the sharp Fibonacci `5 ∣ k` regime (`R_rad = 0`), for ALL `X ≥ 2` (both `N = 0` and `N ≥ 1`)! -/
theorem graves_murty_lucas_ap_core {R : Type} [RealLogField R]
    {P Ql : Int} (hP : P ≥ 1) (hQ : Ql = 1 ∨ Ql = -1) (hΔ : lucasDelta P Ql > 0)
    {k : Nat} (hk : k ≥ 1) (hk_odd : k % 2 = 1)
    (hσ : RealLogField.ofQ (R := R) (sigmaK k) < AStarR / YStarR)
    {R_rad : R} (hR_nn : 0 ≤ R_rad)
    (hR_bd : ∀ n : Nat, n ≥ 1 →
      RealLogField.log (ofNatR (R := R) (unitaryPart (lucasN P Ql (k * n) ^ 2 - lucasD P (k * n) ^ 2))) ≤ R_rad)
    {X : R} (hX2 : ofNatR 2 ≤ X) :
    ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log (lucasAlpha (R := R) P Ql))) *
      RealLogField.log X -
    (RealLogField.ofQ C_UNIV_BASE_1_Q_hi + (RStarR / (ofNatR 2 * YStarR)) * R_rad +
      sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR (lucasAlpha (R := R) P Ql) (4 * (k / q))))) /
      (ofNatR (2 * k) * RealLogField.log (lucasAlpha (R := R) P Ql)) -
    RealLogField.ofQ (Q.frac 29 100) <
    ofNatR (nonLucasWieferichCount P Ql X (4 * k)) := by
  let α : R := lucasAlpha P Ql
  have hα_ge_φ : phiR (R := R) ≤ α := lucasAlpha_ge_phi hP hQ hΔ
  have hα_gt1 : (1 : R) < α := lucasAlpha_gt_one hP hQ hΔ
  have hα_pos : (0 : R) < α := lucasAlpha_pos hP hQ hΔ
  have hφ_pos : (0 : R) < phiR := lt_trans' RealLogField.zero_lt_one phiR_gt_one
  have hlogα_pos : (0 : R) < RealLogField.log α := log_pos_of_gt_one hα_gt1
  have hlogφ_le_logα : RealLogField.log (phiR (R := R)) ≤ RealLogField.log α :=
    RealLogField.log_mono hφ_pos hα_ge_φ
  have h2klogα_pos : (0 : R) < ofNatR (2 * k) * RealLogField.log α :=
    RealLogField.mul_pos (ofNatR_pos (by omega)) hlogα_pos
  have h4klogα_pos : (0 : R) < ofNatR (4 * k) * RealLogField.log α :=
    RealLogField.mul_pos (ofNatR_pos (by omega)) hlogα_pos
  have hmargin_pos : (0 : R) < AStarR / YStarR - RealLogField.ofQ (sigmaK k) := sub_pos_of_lt hσ
  have hσ_nn : (0 : R) ≤ RealLogField.ofQ (sigmaK k) := ofQ_sigmaK_nonneg hk
  have hmargin_le_AY : AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k) ≤ AStarR / YStarR :=
    sub_le_self_of_nonneg hσ_nn
  have hXpos : (0 : R) < X := lt_of_lt_of_le' (ofNatR_pos (by decide : 2 > 0)) hX2
  have hX1_pos : (0 : R) < X - 1 :=
    sub_pos_of_lt (lt_of_lt_of_le' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hX2)
  have hlogX_pos : (0 : R) < RealLogField.log X :=
    log_pos_of_gt_one (lt_of_lt_of_le' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hX2)
  have hlogX1_nn : (0 : R) ≤ RealLogField.log (X - 1) := by
    have h1 : (1 : R) ≤ X - 1 := le_of_sub_nonneg (by
      have h := sub_nonneg_of_le hX2
      have e : X - 1 - 1 = X - ofNatR (R := R) 2 := by
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.add_assoc, ← neg_add', show (1 : R) + 1 = ofNatR 2 from by rw [← ofNatR_one, ← ofNatR_add]]
      rwa [e])
    exact log_nonneg_of_ge_one h1
  let C_step_k : R := RealLogField.ofQ C_UNIV_BASE_1_Q_hi + (RStarR / (ofNatR 2 * YStarR)) * R_rad +
      sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR α (4 * (k / q))))
  have hCstep_nn : (0 : R) ≤ C_step_k := by
    have h1 : (0 : R) ≤ RealLogField.ofQ C_UNIV_BASE_1_Q_hi := ofQ_nonneg (by decide)
    have h2 : (0 : R) ≤ (RStarR / (ofNatR 2 * YStarR)) * R_rad :=
      RealLogField.mul_nonneg (RealLogField.le_trans (ofQ_nonneg (by decide : (0 : Q) ≤ R2Y_Q_lo)) (R2Y_star_boundsR (R := R)).1) hR_nn
    have h3 : (0 : R) ≤ sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR α (4 * (k / q)))) :=
      sumMapR_nonneg (fun _ _ => le_of_lt' (inv_pos' (powR_pos hα_pos _)))
    have h12 := add_le_add' h1 h2; rw [RealLogField.zero_add] at h12
    have h123 := add_le_add' h12 h3; rwa [RealLogField.zero_add] at h123
  let ratio : R := RealLogField.log (X - 1) / (ofNatR (2 * k) * RealLogField.log α)
  have hratio_nn : (0 : R) ≤ ratio := div_nonneg' hlogX1_nn h2klogα_pos
  let N : Nat := RealLogField.natFloor ratio
  by_cases hN0 : N = 0
  · -- **CASE `N = 0` (`X < α^{2k} + 1`):** Certified `-0.29` offset keeps RHS strictly negative!
    have hratio_lt1 : ratio < 1 := lt_of_natFloor_eq_zero hratio_nn hN0
    have hlogX1_lt : RealLogField.log (X - 1) < ofNatR (2 * k) * RealLogField.log α := by
      have h := mul_lt_mul_of_pos_right' h2klogα_pos hratio_lt1
      rwa [div_mul_cancel' (ne_of_gt h2klogα_pos), RealLogField.one_mul] at h
    have hX1_lt : X - 1 < powR α (2 * k) := by
      have he := RealLogField.exp_strictMono hlogX1_lt
      rwa [RealLogField.exp_log hX1_pos, ← log_powR hα_pos (2 * k), RealLogField.exp_log (powR_pos hα_pos _)] at he
    have hX_lt : X < powR α (2 * k) * (1 + RealLogField.inv (powR (phiR (R := R)) 2)) := by
      have h1 : X < powR α (2 * k) + 1 := by
        have h := add_lt_add_right' hX1_lt (1 : R); rwa [sub_add_cancel'] at h
      have h2 : powR α (2 * k) + 1 = powR α (2 * k) * (1 + RealLogField.inv (powR α (2 * k))) := by
        rw [RealLogField.left_distrib, mul_one', RealLogField.mul_inv_cancel _ (ne_of_gt (powR_pos hα_pos _))]
      have hinv_le : RealLogField.inv (powR α (2 * k)) ≤ RealLogField.inv (powR (phiR (R := R)) 2) :=
        inv_anti_pos (powR_pos hφ_pos 2)
          (RealLogField.le_trans (powR_mono_exp (le_of_lt' phiR_gt_one) (by omega : 2 ≤ 2 * k))
            (powR_mono_base (le_of_lt' hφ_pos) hα_ge_φ _))
      have h3 := mul_le_mul_of_nonneg_left' (le_of_lt' (powR_pos hα_pos (2 * k)))
        (RealLogField.add_le_add_left hinv_le (1 : R))
      rw [← h2] at h3
      exact lt_of_lt_of_le' h1 h3
    have h1p_pos : (0 : R) < 1 + RealLogField.inv (powR (phiR (R := R)) 2) :=
      lt_trans' RealLogField.zero_lt_one (by
        have h := add_lt_add_left' (inv_pos' (powR_pos hφ_pos 2)) (1 : R); rwa [add_zero'] at h)
    have hlogX_lt : RealLogField.log X < ofNatR (2 * k) * RealLogField.log α + RealLogField.ofQ LOG_1_PHI2_Q_hi := by
      have h1 := log_strictMono hXpos hX_lt
      rw [RealLogField.log_mul (powR_pos hα_pos (2 * k)) h1p_pos, log_powR hα_pos (2 * k)] at h1
      exact lt_of_lt_of_le' h1 (RealLogField.add_le_add_left log_one_add_phiInv2_leR _)
    have hfirst_lt : ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) *
        RealLogField.log X < RealLogField.ofQ (Q.frac 29 100) := by
      have h1 : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) *
          RealLogField.log X <
          ((AStarR / YStarR) / (ofNatR (4 * k) * RealLogField.log α)) *
            (ofNatR (2 * k) * RealLogField.log α + RealLogField.ofQ LOG_1_PHI2_Q_hi) := by
        have ha := mul_lt_mul_of_pos_left' (div_pos' hmargin_pos h4klogα_pos) hlogX_lt
        have hb := mul_le_mul_of_nonneg_right'
          (le_of_lt' (lt_trans' hlogX_pos hlogX_lt))
          (div_le_div_of_pos_right h4klogα_pos hmargin_le_AY)
        exact lt_of_lt_of_le' ha hb
      have h2 : ((AStarR (R := R) / YStarR) / (ofNatR (4 * k) * RealLogField.log α)) *
          (ofNatR (2 * k) * RealLogField.log α + RealLogField.ofQ LOG_1_PHI2_Q_hi) =
          ((AStarR / YStarR) / ofNatR 2) *
            (1 + RealLogField.ofQ LOG_1_PHI2_Q_hi / (ofNatR (2 * k) * RealLogField.log α)) := by
        have h4k_eq : ofNatR (R := R) (4 * k) * RealLogField.log α =
            ofNatR 2 * (ofNatR (2 * k) * RealLogField.log α) := by
          rw [← RealLogField.mul_assoc, ← ofNatR_mul, show 2 * (2 * k) = 4 * k by omega]
        rw [h4k_eq, ← div_div' (ne_of_gt (ofNatR_pos (by decide : 2 > 0))) (ne_of_gt h2klogα_pos),
            RealLogField.div_eq_mul_inv ((AStarR / YStarR) / ofNatR 2),
            RealLogField.mul_assoc, RealLogField.left_distrib,
            inv_mul_cancel' (ne_of_gt h2klogα_pos), RealLogField.mul_comm (RealLogField.inv _),
            ← RealLogField.div_eq_mul_inv]
      rw [h2] at h1
      have h2L_pos : (0 : R) < RealLogField.ofQ (2 * LOGPHI_Q_lo) := ofQ_pos (by decide)
      have h2L_le : RealLogField.ofQ (R := R) (2 * LOGPHI_Q_lo) ≤ ofNatR (2 * k) * RealLogField.log α := by
        rw [RealLogField.ofQ_mul]
        exact RealLogField.le_trans
          (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) (ofNatR_le (by omega : 2 ≤ 2 * k)))
          (mul_le_mul_of_nonneg_left' (ofNatR_nonneg (2 * k))
            (RealLogField.le_trans (log_phiR_boundsR (R := R)).1 hlogφ_le_logα))
      have hbr_le : 1 + RealLogField.ofQ (R := R) LOG_1_PHI2_Q_hi / (ofNatR (2 * k) * RealLogField.log α) ≤
          RealLogField.ofQ (1 + LOG_1_PHI2_Q_hi / (2 * LOGPHI_Q_lo)) := by
        rw [RealLogField.ofQ_add, RealLogField.ofQ_one, ofQ_div _ _ (by decide)]
        exact RealLogField.add_le_add_left (div_le_div_of_nonneg_left (ofQ_nonneg (by decide)) h2L_pos h2L_le) _
      have hAY2_le : (AStarR (R := R) / YStarR) / ofNatR 2 ≤ RealLogField.ofQ (AY_Q_hi / 2) := by
        rw [ofQ_div _ _ (by decide)]
        exact div_le_div_of_pos_right (ofNatR_pos (by decide : 2 > 0)) (AY_star_boundsR (R := R)).2
      have h3 : ((AStarR (R := R) / YStarR) / ofNatR 2) *
          (1 + RealLogField.ofQ LOG_1_PHI2_Q_hi / (ofNatR (2 * k) * RealLogField.log α)) ≤
          RealLogField.ofQ ((AY_Q_hi / 2) * (1 + LOG_1_PHI2_Q_hi / (2 * LOGPHI_Q_lo))) := by
        rw [RealLogField.ofQ_mul]
        exact RealLogField.le_trans
          (mul_le_mul_of_nonneg_left' (div_nonneg' (le_of_lt' (div_pos' AStarR_pos YStarR_pos))
            (ofNatR_pos (by decide : 2 > 0))) hbr_le)
          (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) hAY2_le)
      exact lt_trans' (lt_of_lt_of_le' h1 h3)
        (ofQ_lt_iff.mpr lifted_Q_master_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hneg : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) *
        RealLogField.log X - C_step_k / (ofNatR (2 * k) * RealLogField.log α) - RealLogField.ofQ (Q.frac 29 100) < 0 := by
      have h1 : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) *
          RealLogField.log X - RealLogField.ofQ (Q.frac 29 100) < 0 := by
        have h := sub_lt_sub_right' hfirst_lt (RealLogField.ofQ (Q.frac 29 100))
        rwa [sub_self'] at h
      have h2 := sub_le_self_of_nonneg (a := ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) /
        (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.log X) (div_nonneg' hCstep_nn h2klogα_pos)
      exact lt_of_le_of_lt' (sub_le_sub' h2 (RealLogField.le_refl _)) h1
    exact lt_of_lt_of_le' hneg (ofNatR_nonneg _)
  · -- **CASE `N ≥ 1` (`X - 1 ≥ α^{2k} ≥ φ^2`):** Sum primitive lower bounds and divide by `2 k N log α`!
    have hN_pos : N ≥ 1 := by omega
    have hN_le : ofNatR (2 * k * N) * RealLogField.log (lucasAlpha (R := R) P Ql) ≤ RealLogField.log (X - 1) := by
      have hfl := RealLogField.natFloor_le ratio hratio_nn
      have hmul := mul_le_mul_of_nonneg_right' (le_of_lt' h2klogα_pos) hfl
      rw [div_mul_cancel' (ne_of_gt h2klogα_pos)] at hmul
      have hLHS : ofNatR (R := R) (2 * k * N) * RealLogField.log α =
                  ofNatR N * (ofNatR (2 * k) * RealLogField.log α) := by rw [ofNatR_mul]; ac_rfl
      rwa [hLHS]
    have hlt_Nsucc : ratio < ofNatR (N + 1) := RealLogField.lt_natFloor_succ ratio hratio_nn
    have hlogX1_ge : RealLogField.log X - RealLogField.ofQ LOG_1_PHI2_Q_hi ≤ RealLogField.log (X - 1) := by
      have hφ2_le_X1 : powR (phiR (R := R)) 2 ≤ X - 1 := by
        have h2le : 2 ≤ 2 * k * N := by have hkn := Nat.mul_pos hk hN_pos; rw [Nat.mul_assoc]; omega
        have h1 : powR (phiR (R := R)) 2 ≤ powR α (2 * k * N) :=
          RealLogField.le_trans (powR_mono_exp (le_of_lt' phiR_gt_one) h2le)
            (powR_mono_base (le_of_lt' hφ_pos) hα_ge_φ _)
        have h2 : powR α (2 * k * N) ≤ X - 1 := by
          have he := RealLogField.exp_mono hN_le
          rwa [← log_powR hα_pos (2 * k * N), RealLogField.exp_log (powR_pos hα_pos _),
               RealLogField.exp_log hX1_pos] at he
        exact RealLogField.le_trans h1 h2
      have hdiff_le : RealLogField.log X - RealLogField.log (X - 1) ≤ RealLogField.ofQ LOG_1_PHI2_Q_hi := by
        rw [← log_div hXpos hX1_pos, div_sub_one_eq (ne_of_gt hX1_pos)]
        have h1p_pos : (0 : R) < 1 + RealLogField.inv (X - 1) :=
          lt_trans' RealLogField.zero_lt_one (by
            have h := add_lt_add_left' (inv_pos' hX1_pos) (1 : R); rwa [add_zero'] at h)
        exact RealLogField.le_trans
          (RealLogField.log_mono h1p_pos (RealLogField.add_le_add_left (inv_anti_pos (powR_pos hφ_pos 2) hφ2_le_X1) (1 : R)))
          log_one_add_phiInv2_leR
      have h1 := add_le_add_right' hdiff_le (RealLogField.log (X - 1))
      rw [sub_add_cancel', RealLogField.add_comm] at h1
      have h2 := add_le_add_right' h1 (-RealLogField.ofQ LOG_1_PHI2_Q_hi)
      rwa [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg] at h2
    -- Per-step primitive lower bound for every `n ∈ range1 N`:
    have hstep_prim : ∀ n ∈ range1 N,
        (AStarR / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR (2 * k * n) * RealLogField.log α) - C_step_k <
        RealLogField.log (ofNatR (lucasPrimPart P Ql k n)) := by
      intro n hn_mem
      have ⟨hn1, _⟩ := mem_range1_iff.mp hn_mem
      have hkn_pos : k * n ≥ 1 := Nat.mul_pos hk hn1
      have hbase := lucas_step_log_lower_rad (R := R) hP hQ hΔ hkn_pos (hR_bd n hn1)
      have hsieve := lucas_primitive_sieve_log (R := R) hP hQ hΔ hk hk_odd hn1
      have hsieve_sum_le : sumMapR (primeDivisors k) (fun q => RealLogField.log (ofIntR (lucasV P Ql (2 * (k / q) * n)))) ≤
          RealLogField.ofQ (sigmaK k) * (ofNatR (2 * k * n) * RealLogField.log α) +
          sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR α (4 * (k / q)))) := by
        have hterm : ∀ q ∈ primeDivisors k,
            RealLogField.log (ofIntR (R := R) (lucasV P Ql (2 * (k / q) * n))) ≤
            RealLogField.inv (ofNatR q) * (ofNatR (2 * k * n) * RealLogField.log α) +
            RealLogField.inv (powR α (4 * (k / q))) := by
          intro q hq_mem
          have ⟨hqP, hqk⟩ := (mem_primeDivisors_iff (by omega)).mp hq_mem
          have hq_pos : q > 0 := by have := hqP.1; omega
          have hkq_pos : k / q ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hq_pos
          have hidx : 2 * (k / q) * n = 2 * ((k / q) * n) := Nat.mul_assoc 2 (k / q) n
          rw [hidx]
          have hVbd := (log_lucasV_even_bounds (R := R) hP hQ hΔ (Nat.mul_pos hkq_pos hn1)).2
          have hq_eq : ofNatR (R := R) (2 * ((k / q) * n)) * RealLogField.log α =
              RealLogField.inv (ofNatR q) * (ofNatR (2 * k * n) * RealLogField.log α) := by
            apply eq_of_mul_eq_mul_left_pos (ofNatR_pos hq_pos)
            rw [← RealLogField.mul_assoc (ofNatR q) (RealLogField.inv (ofNatR q)),
                RealLogField.mul_inv_cancel _ (ne_of_gt (ofNatR_pos hq_pos)), RealLogField.one_mul,
                ← RealLogField.mul_assoc, ← ofNatR_mul]
            congr 1; congr 1
            have hqmul : q * (k / q) = k := Nat.mul_div_cancel' hqk
            calc q * (2 * ((k / q) * n)) = 2 * ((q * (k / q)) * n) := by grind
              _ = 2 * (k * n) := by rw [hqmul]
              _ = 2 * k * n := (Nat.mul_assoc 2 k n).symm
          have hinv_le : RealLogField.inv (powR α (4 * ((k / q) * n))) ≤ RealLogField.inv (powR α (4 * (k / q))) := by
            have hle : 4 * (k / q) ≤ 4 * ((k / q) * n) :=
              Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right (k / q) hn1)
            exact inv_anti_pos (powR_pos hα_pos _) (powR_mono_exp (le_of_lt' hα_gt1) hle)
          rw [hq_eq] at hVbd
          exact RealLogField.le_trans hVbd (RealLogField.add_le_add_left hinv_le _)
        have hsum := sumMapR_le hterm
        rw [sumMapR_add, sumMapR_mul_right, ← ofQ_sigmaK_eq (by omega)] at hsum
        exact hsum
      have hcomb := lt_of_lt_of_le' hbase (RealLogField.le_trans hsieve (RealLogField.add_le_add_left hsieve_sum_le _))
      have h1 := sub_lt_of_lt_add' hcomb
      have hidx2 : 2 * (k * n) = 2 * k * n := (Nat.mul_assoc 2 k n).symm
      rw [hidx2] at h1
      have e : (AStarR (R := R) / YStarR) * (ofNatR (2 * k * n) * RealLogField.log α) -
          RealLogField.ofQ C_UNIV_BASE_1_Q_hi - (RStarR / (ofNatR 2 * YStarR)) * R_rad -
          (RealLogField.ofQ (sigmaK k) * (ofNatR (2 * k * n) * RealLogField.log α) +
            sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR α (4 * (k / q))))) =
          (AStarR / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR (2 * k * n) * RealLogField.log α) - C_step_k := by
        show _ = _ - (RealLogField.ofQ C_UNIV_BASE_1_Q_hi + (RStarR / (ofNatR 2 * YStarR)) * R_rad +
          sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR α (4 * (k / q)))))
        repeat rw [RealLogField.sub_eq_add_neg]
        rw [right_distrib', neg_mul']
        repeat rw [neg_add']
        ac_rfl
      rwa [e] at h1
    have hsum_lt := sumMapR_lt (L := range1 N) (by
      intro hnil; have hlen := range1_length N; rw [hnil] at hlen; simp at hlen; omega) hstep_prim
    rw [sumMapR_sub, sumMapR_const, range1_length] at hsum_lt
    have hmain_sum : sumMapR (range1 N) (fun n =>
        (AStarR / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR (2 * k * n) * RealLogField.log α)) =
        (AStarR / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR N * ofNatR (N + 1)) * (ofNatR k * RealLogField.log α) := by
      have hrew : sumMapR (range1 N) (fun n =>
          (AStarR / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR (2 * k * n) * RealLogField.log α)) =
          (AStarR / YStarR - RealLogField.ofQ (sigmaK k)) *
            ((ofNatR 2 * sumMapR (range1 N) (fun n => ofNatR n)) * (ofNatR k * RealLogField.log α)) := by
        rw [← sumMapR_mul_left (range1 N) (ofNatR 2), ← sumMapR_mul_right, ← sumMapR_mul_left]
        apply RealLogField.le_antisymm <;> exact sumMapR_le (fun n _ => by
          repeat rw [ofNatR_mul]
          have e : (AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR 2 * ofNatR k * ofNatR n * RealLogField.log α) =
                   (AStarR / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR 2 * ofNatR n * (ofNatR k * RealLogField.log α)) := by ac_rfl
          rw [e]; exact RealLogField.le_refl _)
      rw [hrew, sumMapR_range1_id N]; ac_rfl
    rw [hmain_sum] at hsum_lt
    have hcount := lucas_counting_upper_bound hP hQ hΔ hk hX2 hN_pos hN_le
    have hchain := lt_of_lt_of_le' hsum_lt hcount
    have hmove : (AStarR / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR N * ofNatR (N + 1)) * (ofNatR k * RealLogField.log α) -
        (ofNatR N * C_step_k + RealLogField.inv (powR α (4 * k * N))) <
        ofNatR (nonLucasWieferichCount P Ql X (4 * k)) * (ofNatR (2 * k * N) * RealLogField.log α) := by
      have h1 := sub_lt_of_lt_add' hchain
      rwa [sub_sub_eq_sub_add] at h1
    have h2kNlogα_pos : (0 : R) < ofNatR (2 * k * N) * RealLogField.log α :=
      RealLogField.mul_pos (ofNatR_pos (Nat.mul_pos (by omega) hN_pos)) hlogα_pos
    have h2kNlogα_eq : ofNatR (R := R) (2 * k * N) * RealLogField.log α =
        ofNatR N * (ofNatR (2 * k) * RealLogField.log α) := by rw [ofNatR_mul]; ac_rfl
    have hdiv := div_lt_of_lt_mul' h2kNlogα_pos hmove
    rw [← div_sub_div_same, ← div_add_div_same] at hdiv
    have hq1 : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) * (ofNatR N * ofNatR (N + 1)) * (ofNatR k * RealLogField.log α)) /
        (ofNatR (2 * k * N) * RealLogField.log α) =
        ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / ofNatR 2) * ofNatR (N + 1) := by
      have h2ne : ofNatR (R := R) 2 ≠ 0 := ne_of_gt (ofNatR_pos (by decide : 2 > 0))
      apply eq_of_mul_eq_mul_left_pos h2kNlogα_pos
      rw [RealLogField.mul_comm (ofNatR (2 * k * N) * _), div_mul_cancel' (ne_of_gt h2kNlogα_pos)]
      repeat rw [ofNatR_mul]
      have e : (ofNatR (R := R) 2 * ofNatR k * ofNatR N * RealLogField.log α) *
               (((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / ofNatR 2) * ofNatR (N + 1)) =
               (((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / ofNatR 2) * ofNatR 2) *
               (ofNatR N * ofNatR (N + 1)) * (ofNatR k * RealLogField.log α) := by ac_rfl
      rw [e, div_mul_cancel' h2ne]
    have hq2 : (ofNatR (R := R) N * C_step_k) / (ofNatR (2 * k * N) * RealLogField.log α) =
        C_step_k / (ofNatR (2 * k) * RealLogField.log α) := by
      apply eq_of_mul_eq_mul_left_pos h2kNlogα_pos
      rw [RealLogField.mul_comm (ofNatR (2 * k * N) * _), div_mul_cancel' (ne_of_gt h2kNlogα_pos), h2kNlogα_eq]
      have e : (ofNatR (R := R) N * (ofNatR (2 * k) * RealLogField.log α)) *
               (C_step_k / (ofNatR (2 * k) * RealLogField.log α)) =
               ofNatR N * ((C_step_k / (ofNatR (2 * k) * RealLogField.log α)) *
                 (ofNatR (2 * k) * RealLogField.log α)) := by ac_rfl
      rw [e, div_mul_cancel' (ne_of_gt h2klogα_pos)]
    rw [hq1, hq2] at hdiv
    have hlead : ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.log X -
        ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.ofQ LOG_1_PHI2_Q_hi <
        ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / ofNatR 2) * ofNatR (N + 1) := by
      have h1 := mul_lt_mul_of_pos_left' (div_pos' hmargin_pos (ofNatR_pos (by decide : 2 > 0))) hlt_Nsucc
      have h2 : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) / ofNatR 2) * ratio =
          ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.log (X - 1) := by
        show ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / ofNatR 2) *
             (RealLogField.log (X - 1) / (ofNatR (2 * k) * RealLogField.log α)) = _
        have h4k_eq : ofNatR (R := R) (4 * k) * RealLogField.log α =
            ofNatR 2 * (ofNatR (2 * k) * RealLogField.log α) := by
          rw [← RealLogField.mul_assoc, ← ofNatR_mul, show 2 * (2 * k) = 4 * k by omega]
        rw [h4k_eq, RealLogField.div_eq_mul_inv (AStarR / YStarR - _), RealLogField.div_eq_mul_inv (RealLogField.log (X - 1)),
            RealLogField.div_eq_mul_inv (AStarR / YStarR - _),
            inv_mul' (ne_of_gt (ofNatR_pos (by decide : 2 > 0))) (ne_of_gt h2klogα_pos)]
        ac_rfl
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left' (le_of_lt' (div_pos' hmargin_pos h4klogα_pos)) hlogX1_ge
      have hdist : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) *
          (RealLogField.log X - RealLogField.ofQ LOG_1_PHI2_Q_hi) =
          ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.log X -
          ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.ofQ LOG_1_PHI2_Q_hi := by
        rw [RealLogField.sub_eq_add_neg (RealLogField.log X), RealLogField.left_distrib, mul_neg',
            ← RealLogField.sub_eq_add_neg]
      rw [hdist] at h3
      exact lt_of_le_of_lt' h3 h1
    have herr_lt : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) *
        RealLogField.ofQ LOG_1_PHI2_Q_hi +
        RealLogField.inv (powR α (4 * k * N)) / (ofNatR (2 * k * N) * RealLogField.log α) <
        RealLogField.ofQ (Q.frac 29 100) := by
      have ht1 : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) *
          RealLogField.ofQ LOG_1_PHI2_Q_hi ≤ RealLogField.ofQ (CFIB_Q_hi * LOG_1_PHI2_Q_hi) := by
        rw [RealLogField.ofQ_mul]
        apply mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide))
        unfold CFIB_Q_hi
        rw [ofQ_div _ _ (by decide), RealLogField.ofQ_mul]
        have h4L_pos : (0 : R) < RealLogField.ofQ 4 * RealLogField.ofQ LOGPHI_Q_lo :=
          RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) (ofQ_pos (by decide))
        have h4L_le : RealLogField.ofQ (R := R) 4 * RealLogField.ofQ LOGPHI_Q_lo ≤ ofNatR (4 * k) * RealLogField.log α :=
          RealLogField.le_trans
            (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) (ofNatR_le (by omega : 4 ≤ 4 * k)))
            (mul_le_mul_of_nonneg_left' (ofNatR_nonneg (4 * k))
              (RealLogField.le_trans (log_phiR_boundsR (R := R)).1 hlogφ_le_logα))
        exact RealLogField.le_trans
          (div_le_div_of_pos_right h4klogα_pos (RealLogField.le_trans hmargin_le_AY (AY_star_boundsR (R := R)).2))
          (div_le_div_of_nonneg_left (ofQ_nonneg (by decide)) h4L_pos h4L_le)
      have ht2 : RealLogField.inv (powR α (4 * k * N)) / (ofNatR (2 * k * N) * RealLogField.log α) ≤
          RealLogField.ofQ (PHI_INV4_Q_hi / (2 * LOGPHI_Q_lo)) := by
        have h4le : 4 ≤ 4 * k * N := by have hkn := Nat.mul_pos hk hN_pos; rw [Nat.mul_assoc]; omega
        have hinv_le : RealLogField.inv (powR α (4 * k * N)) ≤ RealLogField.ofQ PHI_INV4_Q_hi :=
          RealLogField.le_trans
            (inv_anti_pos (powR_pos hφ_pos 4)
              (RealLogField.le_trans (powR_mono_exp (le_of_lt' phiR_gt_one) h4le)
                (powR_mono_base (le_of_lt' hφ_pos) hα_ge_φ _)))
            phiR_inv4_le_Q
        have h2L_pos : (0 : R) < RealLogField.ofQ (2 * LOGPHI_Q_lo) := ofQ_pos (by decide)
        have h2L_le : RealLogField.ofQ (R := R) (2 * LOGPHI_Q_lo) ≤ ofNatR (2 * k * N) * RealLogField.log α := by
          have h2le : 2 ≤ 2 * k * N := by have hkn := Nat.mul_pos hk hN_pos; rw [Nat.mul_assoc]; omega
          rw [RealLogField.ofQ_mul]
          exact RealLogField.le_trans
            (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) (ofNatR_le h2le))
            (mul_le_mul_of_nonneg_left' (ofNatR_nonneg (2 * k * N))
              (RealLogField.le_trans (log_phiR_boundsR (R := R)).1 hlogφ_le_logα))
        rw [ofQ_div _ _ (by decide)]
        exact RealLogField.le_trans (div_le_div_of_pos_right h2kNlogα_pos hinv_le)
          (div_le_div_of_nonneg_left (ofQ_nonneg (by decide)) h2L_pos h2L_le)
      have hsum := add_le_add' ht1 ht2
      rw [← RealLogField.ofQ_add] at hsum
      exact lt_of_le_of_lt' hsum
        (ofQ_lt_iff.mpr lifted_Q_master_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hfinal := lt_trans'
      (sub_lt_sub_right' hlead (C_step_k / (ofNatR (2 * k) * RealLogField.log α) +
        RealLogField.inv (powR α (4 * k * N)) / (ofNatR (2 * k * N) * RealLogField.log α)))
      hdiv
    have hrearr : ((AStarR (R := R) / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) *
        RealLogField.log X -
        ((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.ofQ LOG_1_PHI2_Q_hi -
        (C_step_k / (ofNatR (2 * k) * RealLogField.log α) +
          RealLogField.inv (powR α (4 * k * N)) / (ofNatR (2 * k * N) * RealLogField.log α)) =
        (((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.log X -
          C_step_k / (ofNatR (2 * k) * RealLogField.log α)) -
        (((AStarR / YStarR - RealLogField.ofQ (sigmaK k)) / (ofNatR (4 * k) * RealLogField.log α)) * RealLogField.ofQ LOG_1_PHI2_Q_hi +
          RealLogField.inv (powR α (4 * k * N)) / (ofNatR (2 * k * N) * RealLogField.log α)) := by
      repeat rw [RealLogField.sub_eq_add_neg]
      repeat rw [neg_add']
      ac_rfl
    rw [hrearr] at hfinal
    exact lt_trans' (sub_lt_sub_left' herr_lt) hfinal

/-- **Theorem 3B (Graves–Murty Non-Lucas–Wieferich Primes `p ≡ (Δ/p) (mod 4k)`):**
    For EVERY `(P ≥ 1, Ql = ±1, lucasDelta P Ql > 0)`, EVERY odd `k ≥ 1` with `σ(k) < (5 - √10)/9`,
    and EVERY real `X ≥ 2`:
      `W_{P,Ql}(X; 4k) > (((5 - √10)/9 - σ(k)) / (4 k log α)) * log X
                         - (18.668 + 2.3875 log(rad_odd Δ) + ∑_{q ∣ k} α^{-4(k/q)}) / (2 k log α) - 0.29`. -/
theorem graves_murty_lucas_ap {R : Type} [RealLogField R]
    {P Ql : Int} (hP : P ≥ 1) (hQ : Ql = 1 ∨ Ql = -1) (hΔ : lucasDelta P Ql > 0)
    {k : Nat} (hk : k ≥ 1) (hk_odd : k % 2 = 1)
    (hσ : RealLogField.ofQ (R := R) (sigmaK k) < (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / ofNatR 9)
    {X : R} (hX2 : ofNatR 2 ≤ X) :
    (((ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / ofNatR 9 - RealLogField.ofQ (sigmaK k)) /
      (ofNatR (4 * k) * RealLogField.log (lucasAlpha (R := R) P Ql))) * RealLogField.log X -
    (RealLogField.ofQ (Q.frac 18668 1000) +
      RealLogField.ofQ (Q.frac 23875 10000) * RealLogField.log (ofNatR (radOdd (lucasDelta P Ql).natAbs)) +
      sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR (lucasAlpha (R := R) P Ql) (4 * (k / q))))) /
      (ofNatR (2 * k) * RealLogField.log (lucasAlpha (R := R) P Ql)) -
    RealLogField.ofQ (Q.frac 29 100) <
    ofNatR (nonLucasWieferichCount P Ql X (4 * k)) := by
  have hrad_pos : radOdd (lucasDelta P Ql).natAbs ≥ 1 := radOdd_pos (by omega)
  have hR_nn : (0 : R) ≤ RealLogField.log (ofNatR (radOdd (lucasDelta P Ql).natAbs)) := log_nonneg_nat hrad_pos
  have hR_bd : ∀ n : Nat, n ≥ 1 →
      RealLogField.log (ofNatR (R := R) (unitaryPart (lucasN P Ql (k * n) ^ 2 - lucasD P (k * n) ^ 2))) ≤
      RealLogField.log (ofNatR (radOdd (lucasDelta P Ql).natAbs)) := by
    intro n hn
    have hkn := Nat.mul_pos hk hn
    have hdvd := lucasN_sq_sub_D_sq_unitary_dvd_radOdd hP hQ hΔ hkn
    have hupos : unitaryPart (lucasN P Ql (k * n) ^ 2 - lucasD P (k * n) ^ 2) > 0 := by
      apply unitaryPart_pos
      have hlt := lucasD_lt_lucasN hP hQ hΔ hkn
      have hsq : lucasD P (k * n) ^ 2 < lucasN P Ql (k * n) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (by omega)
      omega
    exact RealLogField.log_mono (ofNatR_pos hupos) (ofNatR_le (Nat.le_of_dvd hrad_pos hdvd))
  have hcore := graves_murty_lucas_ap_core hP hQ hΔ hk hk_odd
    (by rwa [AStar_div_YStar_eq]) hR_nn hR_bd hX2
  rw [AStar_div_YStar_eq] at hcore
  have h2klogα_pos : (0 : R) < ofNatR (2 * k) * RealLogField.log (lucasAlpha (R := R) P Ql) :=
    RealLogField.mul_pos (ofNatR_pos (by omega)) (log_pos_of_gt_one (lucasAlpha_gt_one hP hQ hΔ))
  have hC1_le : RealLogField.ofQ (R := R) C_UNIV_BASE_1_Q_hi ≤ RealLogField.ofQ (Q.frac 18668 1000) :=
    RealLogField.ofQ_le_iff.mpr (Q.le_of_lt lifted_Q_master_certs.2.2.2.2.2.2.2.1)
  have hR2Y_le : RStarR (R := R) / (ofNatR 2 * YStarR) ≤ RealLogField.ofQ (Q.frac 23875 10000) :=
    RealLogField.le_trans (R2Y_star_boundsR (R := R)).2
      (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt lifted_Q_master_certs.2.1))
  have hnum_le : RealLogField.ofQ (R := R) C_UNIV_BASE_1_Q_hi +
      (RStarR / (ofNatR 2 * YStarR)) * RealLogField.log (ofNatR (radOdd (lucasDelta P Ql).natAbs)) +
      sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR (lucasAlpha P Ql) (4 * (k / q)))) ≤
      RealLogField.ofQ (Q.frac 18668 1000) +
      RealLogField.ofQ (Q.frac 23875 10000) * RealLogField.log (ofNatR (radOdd (lucasDelta P Ql).natAbs)) +
      sumMapR (primeDivisors k) (fun q => RealLogField.inv (powR (lucasAlpha P Ql) (4 * (k / q)))) :=
    add_le_add_right' (add_le_add' hC1_le (mul_le_mul_of_nonneg_right' hR_nn hR2Y_le)) _
  exact lt_of_le_of_lt'
    (sub_le_sub' (sub_le_sub' (RealLogField.le_refl _) (div_le_div_of_pos_right h2klogα_pos hnum_le))
      (RealLogField.le_refl _))
    hcore

/-- **Theorem 2 (Universal Real-Quadratic Non-Lucas–Wieferich Bound — Unconditional for ALL `X ≥ 2`):**
    For EVERY `(P ≥ 1, Ql = ±1, lucasDelta P Ql > 0)` (which covers the fundamental unit `ε_d`
    of every real quadratic field `ℚ(√d)` — with `Δ` automatically non-square by `lucasDelta_non_square`!)
    and EVERY real `X ≥ 2`:
      `W_{P,Ql}(X; 1) > ((5 - √10) / (36 log α)) * log X
                        - (18.668 + 2.3875 log(rad_odd Δ)) / (2 log α) - 0.29`. -/
theorem non_lucas_wieferich_universal {R : Type} [RealLogField R]
    {P Ql : Int} (hP : P ≥ 1) (hQ : Ql = 1 ∨ Ql = -1) (hΔ : lucasDelta P Ql > 0)
    {X : R} (hX2 : ofNatR 2 ≤ X) :
    ((ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log (lucasAlpha (R := R) P Ql))) *
      RealLogField.log X -
    (RealLogField.ofQ (Q.frac 18668 1000) +
      RealLogField.ofQ (Q.frac 23875 10000) * RealLogField.log (ofNatR (radOdd (lucasDelta P Ql).natAbs))) /
      (ofNatR 2 * RealLogField.log (lucasAlpha (R := R) P Ql)) -
    RealLogField.ofQ (Q.frac 29 100) <
    ofNatR (nonLucasWieferichCount P Ql X 1) := by
  have hpd1 : primeDivisors 1 = [] := by
    cases h : primeDivisors 1 with
    | nil => rfl
    | cons q _ =>
      have ⟨hqP, hq1⟩ := (mem_primeDivisors_iff Nat.zero_lt_one).mp (h ▸ List.Mem.head _)
      have := Nat.le_of_dvd Nat.zero_lt_one hq1; have := hqP.1; omega
  have hσ1 : sigmaK 1 = 0 := by unfold sigmaK; rw [hpd1]; rfl
  have hσ_lt : RealLogField.ofQ (R := R) (sigmaK 1) < (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / ofNatR 9 := by
    rw [hσ1, RealLogField.ofQ_zero, ← AStar_div_YStar_eq]
    exact div_pos' AStarR_pos YStarR_pos
  have h3B := graves_murty_lucas_ap hP hQ hΔ (by decide : 1 ≥ 1) (by decide : 1 % 2 = 1) hσ_lt hX2
  rw [hpd1, sumMapR_nil, add_zero', hσ1, RealLogField.ofQ_zero, sub_zero'] at h3B
  have hlogα_pos : (0 : R) < RealLogField.log (lucasAlpha (R := R) P Ql) :=
    log_pos_of_gt_one (lucasAlpha_gt_one hP hQ hΔ)
  have hslope_eq : ((ofNatR (R := R) 5 - RealLogField.sqrt (ofNatR 10)) / ofNatR 9) /
      (ofNatR (4 * 1) * RealLogField.log (lucasAlpha P Ql)) =
      (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log (lucasAlpha P Ql)) := by
    rw [div_div' (ne_of_gt (ofNatR_pos (by decide : 9 > 0)))
          (ne_of_gt (RealLogField.mul_pos (ofNatR_pos (by decide : 4 * 1 > 0)) hlogα_pos))]
    congr 1; rw [← RealLogField.mul_assoc, ← ofNatR_mul]
  rw [hslope_eq] at h3B
  have hmono : nonLucasWieferichCount P Ql X 4 ≤ nonLucasWieferichCount P Ql X 1 :=
    nonLucasWieferichCount_mono_dvd P Ql X (Nat.one_dvd 4)
  exact lt_of_lt_of_le' h3B (ofNatR_le hmono)

/-- **Theorem 2 (Numeric Slope Form):** `W_{P,Ql}(X; 1) > (0.0510478 / log α) * log X - ...`. -/
theorem non_lucas_wieferich_universal_num {R : Type} [RealLogField R]
    {P Ql : Int} (hP : P ≥ 1) (hQ : Ql = 1 ∨ Ql = -1) (hΔ : lucasDelta P Ql > 0)
    {X : R} (hX2 : ofNatR 2 ≤ X) :
    (RealLogField.ofQ (Q.frac 510478 10000000) / RealLogField.log (lucasAlpha (R := R) P Ql)) * RealLogField.log X -
    (RealLogField.ofQ (Q.frac 18668 1000) +
      RealLogField.ofQ (Q.frac 23875 10000) * RealLogField.log (ofNatR (radOdd (lucasDelta P Ql).natAbs))) /
      (ofNatR 2 * RealLogField.log (lucasAlpha (R := R) P Ql)) -
    RealLogField.ofQ (Q.frac 29 100) <
    ofNatR (nonLucasWieferichCount P Ql X 1) := by
  have hlogα_pos : (0 : R) < RealLogField.log (lucasAlpha (R := R) P Ql) :=
    log_pos_of_gt_one (lucasAlpha_gt_one hP hQ hΔ)
  have hlogX_nn : (0 : R) ≤ RealLogField.log X :=
    log_nonneg_of_ge_one (RealLogField.le_trans (by rw [← ofNatR_one]; exact ofNatR_le (by decide)) hX2)
  have hslope_le : RealLogField.ofQ (R := R) (Q.frac 510478 10000000) / RealLogField.log (lucasAlpha P Ql) ≤
      (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log (lucasAlpha P Ql)) := by
    have h1 : RealLogField.ofQ (R := R) (Q.frac 510478 10000000) ≤ (AStarR / YStarR) / ofNatR 4 :=
      RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt lifted_Q_master_certs.2.2.1))
        (by rw [ofQ_div _ _ (by decide)]; exact div_le_div_of_pos_right (ofNatR_pos (by decide : 4 > 0)) (AY_star_boundsR (R := R)).1)
    have h2 := div_le_div_of_pos_right hlogα_pos h1
    have hEq : ((AStarR (R := R) / YStarR) / ofNatR 4) / RealLogField.log (lucasAlpha P Ql) =
        (ofNatR 5 - RealLogField.sqrt (ofNatR 10)) / (ofNatR 36 * RealLogField.log (lucasAlpha P Ql)) := by
      rw [AStar_div_YStar_eq,
          div_div' (ne_of_gt (ofNatR_pos (by decide : 9 > 0))) (ne_of_gt (ofNatR_pos (by decide : 4 > 0))),
          div_div' (ne_of_gt (RealLogField.mul_pos (ofNatR_pos (by decide : 9 > 0)) (ofNatR_pos (by decide : 4 > 0))))
            (ne_of_gt hlogα_pos), ← ofNatR_mul]
    rwa [hEq] at h2
  exact lt_of_le_of_lt'
    (sub_le_sub' (sub_le_sub' (mul_le_mul_of_nonneg_right' hlogX_nn hslope_le) (RealLogField.le_refl _))
      (RealLogField.le_refl _))
    (non_lucas_wieferich_universal hP hQ hΔ hX2)

/-- **Theorem 3B Fibonacci `k = 5^m` Specialization (Leveraging `5 ∣ k ⇒ P(N_k^2 - D_k^2) = 1`!):**
    For EVERY `m ≥ 1` and EVERY real `X ≥ 2`:
      `W_Fib(X; 4 * 5^m) > (0.0021775 / 5^m) * log X - (19.5476 / 5^m + 0.29)`.
    (Note: `((5 - √10)/9 - 1/5) / (4 log φ) = 0.00217750834... > 0.0021775`, and
     `(C_UNIV_BASE_1 + φ^{-4}) / (2 log φ) = 19.54758... < 19.5476`.) -/
theorem graves_murty_fibonacci_5pow {R : Type} [RealLogField R]
    {m : Nat} (hm : m ≥ 1) {X : R} (hX2 : ofNatR 2 ≤ X) :
    (RealLogField.ofQ (Q.frac 21775 10000000) / ofNatR (5 ^ m)) * RealLogField.log X -
    (RealLogField.ofQ (Q.frac 195476 10000) / ofNatR (5 ^ m) + RealLogField.ofQ (Q.frac 29 100)) <
    ofNatR (nonLucasWieferichCount 1 (-1) X (4 * 5 ^ m)) := by
  have hP : (1 : Int) ≥ 1 := by omega
  have hQ : (-1 : Int) = 1 ∨ (-1 : Int) = -1 := Or.inr rfl
  have hΔ : lucasDelta 1 (-1) > 0 := by decide
  have hk_pos : 5 ^ m ≥ 1 := Nat.pow_pos (by decide : 5 > 0)
  have hk_odd : 5 ^ m % 2 = 1 := by
    have go : ∀ j : Nat, 5 ^ j % 2 = 1 := by
      intro j
      induction j with
      | zero => rfl
      | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    exact go m
  have h5_dvd_k : 5 ∣ 5 ^ m := by
    have heq : 5 ^ m = 5 ^ (m - 1) * 5 := by
      rw [← Nat.pow_succ]; congr 1; omega
    exact ⟨5 ^ (m - 1), by rw [heq, Nat.mul_comm]⟩
  have hσ5 : sigmaK (5 ^ m) = Q.frac 1 5 := sigmaK_prime_pow isPrime_five hm
  have hσ_lt : RealLogField.ofQ (R := R) (sigmaK (5 ^ m)) < AStarR / YStarR := by
    rw [hσ5]
    exact lt_of_lt_of_le' (ofQ_lt_iff.mpr (by decide : Q.frac 1 5 < AY_Q_lo)) (AY_star_boundsR (R := R)).1
  have hR_bd : ∀ n : Nat, n ≥ 1 →
      RealLogField.log (ofNatR (R := R) (unitaryPart (lucasN 1 (-1) (5 ^ m * n) ^ 2 - lucasD 1 (5 ^ m * n) ^ 2))) ≤ 0 := by
    intro n hn
    rw [fib_unitaryPart_eq_one_of_five_dvd (Nat.mul_pos hk_pos hn) (Nat.dvd_mul_right_of_dvd h5_dvd_k n),
        ofNatR_one, RealLogField.log_one]
    exact RealLogField.le_refl 0
  have hcore := graves_murty_lucas_ap_core hP hQ hΔ hk_pos hk_odd hσ_lt (RealLogField.le_refl 0) hR_bd hX2
  rw [mul_zero', add_zero', hσ5] at hcore
  have hpd_iff : ∀ r : Nat, r ∈ primeDivisors (5 ^ m) ↔ r ∈ [5] := by
    intro r
    rw [mem_primeDivisors_iff hk_pos, List.mem_singleton]
    constructor
    · intro ⟨hrP, hrdvd⟩
      have hr5 : r ∣ 5 := hrP.dvd_pow hrdvd
      rcases isPrime_five.2 r hr5 with h1 | h5
      · have := hrP.1; omega
      · exact h5
    · intro rfl; exact ⟨isPrime_five, h5_dvd_k⟩
  have hsum_eq : sumMapR (primeDivisors (5 ^ m)) (fun q => RealLogField.inv (powR (phiR (R := R)) (4 * (5 ^ m / q)))) =
      RealLogField.inv (powR phiR (4 * (5 ^ m / 5))) := by
    rw [sumMapR_eq_of_nodup_perm _ (primeDivisors_nodup hk_pos)
          (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) hpd_iff,
        sumMapR_cons, sumMapR_nil, add_zero']
  have hinv_le : sumMapR (primeDivisors (5 ^ m)) (fun q => RealLogField.inv (powR (phiR (R := R)) (4 * (5 ^ m / q)))) ≤
      RealLogField.ofQ PHI_INV4_Q_hi := by
    rw [hsum_eq]
    have hdiv_ge1 : 5 ^ m / 5 ≥ 1 := Nat.div_pos (Nat.le_of_dvd hk_pos h5_dvd_k) (by decide)
    exact RealLogField.le_trans
      (inv_anti_pos (powR_pos (lt_trans' RealLogField.zero_lt_one phiR_gt_one) 4)
        (powR_mono_exp (le_of_lt' phiR_gt_one) (by omega : 4 ≤ 4 * (5 ^ m / 5))))
      phiR_inv4_le_Q
  have hlogφ_pos : (0 : R) < RealLogField.log (phiR (R := R)) := log_pos_of_gt_one phiR_gt_one
  have h5m_pos : (0 : R) < ofNatR (5 ^ m) := ofNatR_pos hk_pos
  have hlogX_nn : (0 : R) ≤ RealLogField.log X :=
    log_nonneg_of_ge_one (RealLogField.le_trans (by rw [← ofNatR_one]; exact ofNatR_le (by decide)) hX2)
  have hslope_le : RealLogField.ofQ (R := R) (Q.frac 21775 10000000) / ofNatR (5 ^ m) ≤
      (AStarR / YStarR - RealLogField.ofQ (Q.frac 1 5)) / (ofNatR (4 * 5 ^ m) * RealLogField.log phiR) := by
    have h1 : RealLogField.ofQ (R := R) (Q.frac 21775 10000000) ≤
        (AStarR / YStarR - RealLogField.ofQ (Q.frac 1 5)) / (ofNatR 4 * RealLogField.log phiR) := by
      have ha : RealLogField.ofQ (R := R) (Q.frac 21775 10000000) ≤
          RealLogField.ofQ ((AY_Q_lo - Q.frac 1 5) / (4 * LOGPHI_Q_hi)) :=
        RealLogField.ofQ_le_iff.mpr (Q.le_of_lt lifted_Q_master_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      rw [ofQ_div _ _ (by decide), ofQ_sub, RealLogField.ofQ_mul] at ha
      have h4pos : (0 : R) < ofNatR 4 * RealLogField.log phiR :=
        RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) hlogφ_pos
      have h4le : ofNatR (R := R) 4 * RealLogField.log phiR ≤ RealLogField.ofQ 4 * RealLogField.ofQ LOGPHI_Q_hi :=
        mul_le_mul_of_nonneg_left' (ofNatR_nonneg 4) (log_phiR_boundsR (R := R)).2
      have hb := div_le_div_of_nonneg_left (ofQ_nonneg (by decide : (0 : Q) ≤ AY_Q_lo - Q.frac 1 5)) h4pos h4le
      rw [ofQ_sub] at hb
      exact RealLogField.le_trans ha
        (RealLogField.le_trans hb
          (div_le_div_of_pos_right h4pos (sub_le_sub' (AY_star_boundsR (R := R)).1 (RealLogField.le_refl _))))
    have h2 := div_le_div_of_pos_right h5m_pos h1
    have hEq : ((AStarR (R := R) / YStarR - RealLogField.ofQ (Q.frac 1 5)) / (ofNatR 4 * RealLogField.log phiR)) / ofNatR (5 ^ m) =
        (AStarR / YStarR - RealLogField.ofQ (Q.frac 1 5)) / (ofNatR (4 * 5 ^ m) * RealLogField.log phiR) := by
      rw [div_div' (ne_of_gt (RealLogField.mul_pos (ofNatR_pos (by decide : 4 > 0)) hlogφ_pos)) (ne_of_gt h5m_pos)]
      congr 1; rw [ofNatR_mul]; ac_rfl
    rwa [hEq] at h2
  have hadd_le : (RealLogField.ofQ (R := R) C_UNIV_BASE_1_Q_hi +
      sumMapR (primeDivisors (5 ^ m)) (fun q => RealLogField.inv (powR phiR (4 * (5 ^ m / q))))) /
      (ofNatR (2 * 5 ^ m) * RealLogField.log phiR) ≤
      RealLogField.ofQ (Q.frac 195476 10000) / ofNatR (5 ^ m) := by
    have h2pos : (0 : R) < ofNatR (2 * 5 ^ m) * RealLogField.log phiR :=
      RealLogField.mul_pos (ofNatR_pos (Nat.mul_pos (by decide : 2 > 0) hk_pos)) hlogφ_pos
    have h1 := div_le_div_of_pos_right h2pos (RealLogField.add_le_add_left hinv_le (RealLogField.ofQ C_UNIV_BASE_1_Q_hi))
    have h2L_pos : (0 : R) < RealLogField.ofQ (2 * LOGPHI_Q_lo) * ofNatR (5 ^ m) :=
      RealLogField.mul_pos (ofQ_pos (by decide)) h5m_pos
    have h2L_le : RealLogField.ofQ (R := R) (2 * LOGPHI_Q_lo) * ofNatR (5 ^ m) ≤
        ofNatR (2 * 5 ^ m) * RealLogField.log phiR := by
      rw [RealLogField.ofQ_mul, ofNatR_mul]
      have e : (RealLogField.ofQ (R := R) 2 * RealLogField.ofQ LOGPHI_Q_lo) * ofNatR (5 ^ m) =
               (ofNatR 2 * ofNatR (5 ^ m)) * RealLogField.ofQ LOGPHI_Q_lo := by
        show (ofNatR 2 * RealLogField.ofQ LOGPHI_Q_lo) * ofNatR (5 ^ m) = _; ac_rfl
      rw [e]
      exact mul_le_mul_of_nonneg_left' (RealLogField.mul_nonneg (ofNatR_nonneg 2) (ofNatR_nonneg _))
        (log_phiR_boundsR (R := R)).1
    have h2 : (RealLogField.ofQ (R := R) C_UNIV_BASE_1_Q_hi + RealLogField.ofQ PHI_INV4_Q_hi) /
        (ofNatR (2 * 5 ^ m) * RealLogField.log phiR) ≤
        RealLogField.ofQ ((C_UNIV_BASE_1_Q_hi + PHI_INV4_Q_hi) / (2 * LOGPHI_Q_lo)) / ofNatR (5 ^ m) := by
      rw [← RealLogField.ofQ_add, ofQ_div _ _ (by decide),
          div_div' (ne_of_gt (ofQ_pos (by decide : (0 : Q) < 2 * LOGPHI_Q_lo))) (ne_of_gt h5m_pos)]
      exact div_le_div_of_nonneg_left (ofQ_nonneg (by decide)) h2L_pos h2L_le
    have h3 : RealLogField.ofQ (R := R) ((C_UNIV_BASE_1_Q_hi + PHI_INV4_Q_hi) / (2 * LOGPHI_Q_lo)) / ofNatR (5 ^ m) ≤
        RealLogField.ofQ (Q.frac 195476 10000) / ofNatR (5 ^ m) :=
      div_le_div_of_pos_right h5m_pos
        (RealLogField.ofQ_le_iff.mpr (Q.le_of_lt lifted_Q_master_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
    exact RealLogField.le_trans h1 (RealLogField.le_trans h2 h3)
  rw [← sub_sub_eq_sub_add]
  exact lt_of_le_of_lt'
    (sub_le_sub' (sub_le_sub' (mul_le_mul_of_nonneg_right' hlogX_nn hslope_le) hadd_le) (RealLogField.le_refl _))
    hcore

-- ============================================================================
-- PART 6: THEOREM 3A — BASE-`a` GRAVES–MURTY AP (`p ≡ 1 (mod k)`)
-- ============================================================================

/-- **Theorem 3A (Graves–Murty Base-`a` Non-Wieferich Primes `p ≡ 1 (mod k)`):**
    For EVERY integer `a ≥ 2`, EVERY odd `k ≥ 1` with `σ(k) < 0.119`, and EVERY real `X ≥ 2`:
      `M_a(X; k, 1) > ((0.119 - σ(k)) / (k log a)) * log X - (9.84 / k + 1.119)`.
    Depends ONLY on `oai_emw_cor_A_wieferich` (`OAI-EMW` Corollary `A:wieferich`)! -/
theorem graves_murty_base_a_ap {R : Type} [RealLogField R]
    {a k : Nat} (ha : a ≥ 2) (hk : k ≥ 1) (hk_odd : k % 2 = 1)
    (hσ : sigmaK k < Q.frac 119 1000) {X : R} (hX2 : ofNatR 2 ≤ X) :
    ((RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
      (ofNatR k * RealLogField.log (ofNatR (R := R) a))) * RealLogField.log X -
    (RealLogField.ofQ (Q.frac 984 100) / ofNatR k + RealLogField.ofQ (Q.frac 1119 1000)) <
    ofNatR (nonWieferichAPCount a X k) := by
  have hloga_pos : (0 : R) < RealLogField.log (ofNatR (R := R) a) :=
    log_pos_of_gt_one (by rw [← ofNatR_one]; exact ofNatR_lt (by omega))
  have hkloga_pos : (0 : R) < ofNatR k * RealLogField.log (ofNatR (R := R) a) :=
    RealLogField.mul_pos (ofNatR_pos hk) hloga_pos
  have hmargin_pos : (0 : R) < RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k) :=
    sub_pos_of_lt (ofQ_lt_iff.mpr hσ)
  have hσ_nn : (0 : R) ≤ RealLogField.ofQ (sigmaK k) := ofQ_sigmaK_nonneg hk
  have hmargin_le : RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k) ≤
      RealLogField.ofQ (Q.frac 119 1000) := sub_le_self_of_nonneg hσ_nn
  have hXpos : (0 : R) < X := lt_of_lt_of_le' (ofNatR_pos (by decide : 2 > 0)) hX2
  have hX1_pos : (0 : R) < X - 1 :=
    sub_pos_of_lt (lt_of_lt_of_le' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hX2)
  have hlogX1_nn : (0 : R) ≤ RealLogField.log (X - 1) := by
    have h1 : (1 : R) ≤ X - 1 := le_of_sub_nonneg (by
      have h := sub_nonneg_of_le hX2
      have e : X - 1 - 1 = X - ofNatR (R := R) 2 := by
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.add_assoc, ← neg_add', show (1 : R) + 1 = ofNatR 2 from by rw [← ofNatR_one, ← ofNatR_add]]
      rwa [e])
    exact log_nonneg_of_ge_one h1
  let ratio : R := RealLogField.log (X - 1) / (ofNatR k * RealLogField.log (ofNatR a))
  have hratio_nn : (0 : R) ≤ ratio := div_nonneg' hlogX1_nn hkloga_pos
  let N : Nat := RealLogField.natFloor ratio
  by_cases hN0 : N = 0
  · -- **CASE `N = 0` (`X - 1 < a^k ⇒ X < a^{2k} ⇒ log X < 2 k log a`):**
    have hratio_lt1 : ratio < 1 := lt_of_natFloor_eq_zero hratio_nn hN0
    have hlogX1_lt : RealLogField.log (X - 1) < ofNatR k * RealLogField.log (ofNatR a) := by
      have h := mul_lt_mul_of_pos_right' hkloga_pos hratio_lt1
      rwa [div_mul_cancel' (ne_of_gt hkloga_pos), RealLogField.one_mul] at h
    have hX1_lt : X - 1 < ofNatR (a ^ k) := by
      have he := RealLogField.exp_strictMono hlogX1_lt
      rwa [RealLogField.exp_log hX1_pos, ← log_ofNatR_pow (by omega) k,
           RealLogField.exp_log (ofNatR_pos (Nat.pow_pos (by omega)))] at he
    have hak_ge2 : a ^ k ≥ 2 := by
      have h1 : a ^ 1 ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
      rw [Nat.pow_one] at h1; omega
    have hX_lt : X < ofNatR (a ^ (2 * k)) := by
      have h1 : X < ofNatR (a ^ k + 1) := by
        rw [ofNatR_add, ofNatR_one]
        have h := add_lt_add_right' hX1_lt (1 : R); rwa [sub_add_cancel'] at h
      have h2 : a ^ k + 1 ≤ a ^ (2 * k) := by
        rw [show 2 * k = k + k by omega, Nat.pow_add]
        have h3 : 2 * a ^ k ≤ a ^ k * a ^ k := Nat.mul_le_mul_right (a ^ k) hak_ge2
        omega
      exact lt_of_lt_of_le' h1 (ofNatR_le h2)
    have hlogX_lt : RealLogField.log X < ofNatR 2 * (ofNatR k * RealLogField.log (ofNatR a)) := by
      have h1 := log_strictMono hXpos hX_lt
      rw [log_ofNatR_pow (by omega) (2 * k), ofNatR_mul, RealLogField.mul_assoc] at h1
      exact h1
    have hfirst_lt : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
        (ofNatR k * RealLogField.log (ofNatR a))) * RealLogField.log X <
        RealLogField.ofQ (Q.frac 1119 1000) := by
      have h1 := mul_lt_mul_of_pos_left' (div_pos' hmargin_pos hkloga_pos) hlogX_lt
      have h2 : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
          (ofNatR k * RealLogField.log (ofNatR a))) * (ofNatR 2 * (ofNatR k * RealLogField.log (ofNatR a))) =
          ofNatR 2 * (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) := by
        have e : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
            (ofNatR k * RealLogField.log (ofNatR a))) * (ofNatR 2 * (ofNatR k * RealLogField.log (ofNatR a))) =
            ofNatR 2 * (((RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
              (ofNatR k * RealLogField.log (ofNatR a))) * (ofNatR k * RealLogField.log (ofNatR a))) := by ac_rfl
        rw [e, div_mul_cancel' (ne_of_gt hkloga_pos)]
      rw [h2] at h1
      have h3 : ofNatR (R := R) 2 * (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) ≤
          RealLogField.ofQ (Q.ofNat 2 * Q.frac 119 1000) := by
        rw [RealLogField.ofQ_mul]; exact mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) hmargin_le
      exact lt_trans' (lt_of_lt_of_le' h1 h3) (ofQ_lt_iff.mpr (by decide))
    have hsub_ge : RealLogField.ofQ (R := R) (Q.frac 1119 1000) ≤
        RealLogField.ofQ (Q.frac 984 100) / ofNatR k + RealLogField.ofQ (Q.frac 1119 1000) := by
      have h := add_le_add_right' (div_nonneg' (ofQ_nonneg (by decide : (0 : Q) ≤ Q.frac 984 100)) (ofNatR_pos hk))
        (RealLogField.ofQ (R := R) (Q.frac 1119 1000))
      rwa [RealLogField.zero_add] at h
    have hlt_sub : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
        (ofNatR k * RealLogField.log (ofNatR a))) * RealLogField.log X <
        RealLogField.ofQ (Q.frac 984 100) / ofNatR k + RealLogField.ofQ (Q.frac 1119 1000) :=
      lt_of_lt_of_le' hfirst_lt hsub_ge
    have hneg : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
        (ofNatR k * RealLogField.log (ofNatR a))) * RealLogField.log X -
        (RealLogField.ofQ (Q.frac 984 100) / ofNatR k + RealLogField.ofQ (Q.frac 1119 1000)) < 0 := by
      have h := sub_lt_sub_right' hlt_sub (RealLogField.ofQ (Q.frac 984 100) / ofNatR k + RealLogField.ofQ (Q.frac 1119 1000))
      rwa [sub_self'] at h
    exact lt_of_lt_of_le' hneg (ofNatR_nonneg _)
  · -- **CASE `N ≥ 1` (`X - 1 ≥ a^k ≥ 2 ⇒ log X - log(X - 1) ≤ k log a`):**
    have hN_pos : N ≥ 1 := by omega
    have hN_le : ofNatR (k * N) * RealLogField.log (ofNatR (R := R) a) ≤ RealLogField.log (X - 1) := by
      have hfl := RealLogField.natFloor_le ratio hratio_nn
      have hmul := mul_le_mul_of_nonneg_right' (le_of_lt' hkloga_pos) hfl
      rw [div_mul_cancel' (ne_of_gt hkloga_pos)] at hmul
      have hLHS : ofNatR (R := R) (k * N) * RealLogField.log (ofNatR a) =
          ofNatR N * (ofNatR k * RealLogField.log (ofNatR a)) := by rw [ofNatR_mul]; ac_rfl
      rwa [hLHS]
    have hlt_Nsucc : ratio < ofNatR (N + 1) := RealLogField.lt_natFloor_succ ratio hratio_nn
    have hlogX1_ge : RealLogField.log X - ofNatR k * RealLogField.log (ofNatR a) ≤ RealLogField.log (X - 1) := by
      have hak_le_X1 : ofNatR (R := R) (a ^ k) ≤ X - 1 := by
        have h1 : ofNatR (R := R) (a ^ k) ≤ ofNatR (a ^ (k * N)) :=
          ofNatR_le (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right k hN_pos))
        have h2 : ofNatR (R := R) (a ^ (k * N)) ≤ X - 1 := by
          have he := RealLogField.exp_mono hN_le
          rwa [← log_ofNatR_pow (by omega) (k * N),
               RealLogField.exp_log (ofNatR_pos (Nat.pow_pos (by omega))),
               RealLogField.exp_log hX1_pos] at he
        exact RealLogField.le_trans h1 h2
      have h2_le_ak : ofNatR (R := R) 2 ≤ ofNatR (a ^ k) := by
        have h1 : a ^ 1 ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
        rw [Nat.pow_one] at h1; exact ofNatR_le (by omega)
      have h1_le_X1 : (1 : R) ≤ X - 1 :=
        RealLogField.le_trans (by rw [← ofNatR_one]; exact ofNatR_le (by decide : 1 ≤ 2))
          (RealLogField.le_trans h2_le_ak hak_le_X1)
      have hX_le : X ≤ ofNatR (a ^ k) * (X - 1) := by
        have h1 : X ≤ ofNatR 2 * (X - 1) := by
          have h2eq : ofNatR (R := R) 2 * (X - 1) = (X - 1) + (X - 1) := by
            rw [show ofNatR (R := R) 2 = 1 + 1 from by rw [← ofNatR_one, ← ofNatR_add], right_distrib', RealLogField.one_mul]
          rw [h2eq]
          have h := RealLogField.add_le_add_left h1_le_X1 (X - 1)
          rwa [sub_add_cancel'] at h
        exact RealLogField.le_trans h1 (mul_le_mul_of_nonneg_right' (le_of_lt' hX1_pos) h2_le_ak)
      have hlog_le := RealLogField.log_mono hXpos hX_le
      rw [RealLogField.log_mul (ofNatR_pos (Nat.pow_pos (by omega))) hX1_pos, log_ofNatR_pow (by omega) k] at hlog_le
      have h2 := add_le_add_right' hlog_le (-(ofNatR k * RealLogField.log (ofNatR a)))
      have e : ofNatR (R := R) k * RealLogField.log (ofNatR a) + RealLogField.log (X - 1) +
               -(ofNatR k * RealLogField.log (ofNatR a)) = RealLogField.log (X - 1) := by
        rw [RealLogField.add_comm (ofNatR k * _), RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
      rwa [e, ← RealLogField.sub_eq_add_neg] at h2
    have hstep_prim : ∀ n ∈ range1 N,
        ofNatR (R := R) 2 * (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
          (ofNatR (k * n) * RealLogField.log (ofNatR a)) -
        RealLogField.ofQ (Q.frac 984 100) * RealLogField.log (ofNatR a) <
        RealLogField.log (ofNatR (baseAPrimPart a k n)) := by
      intro n hn_mem
      have ⟨hn1, _⟩ := mem_range1_iff.mp hn_mem
      have hkn_pos : k * n ≥ 1 := Nat.mul_pos hk hn1
      have hcor := oai_emw_cor_A_wieferich (R := R) ha hkn_pos
      have hsieve := base_a_primitive_sieve_log (R := R) ha hk hn1
      rw [Nat.mul_assoc 2 k n] at hsieve
      have hsieve_sum_le : sumMapR (primeDivisors k) (fun q => RealLogField.log (ofNatR (R := R) (a ^ (2 * (k / q) * n) - 1))) ≤
          ofNatR 2 * RealLogField.ofQ (sigmaK k) * (ofNatR (k * n) * RealLogField.log (ofNatR a)) := by
        have hterm : ∀ q ∈ primeDivisors k,
            RealLogField.log (ofNatR (R := R) (a ^ (2 * (k / q) * n) - 1)) ≤
            RealLogField.inv (ofNatR q) * (ofNatR 2 * (ofNatR (k * n) * RealLogField.log (ofNatR a))) := by
          intro q hq_mem
          have ⟨hqP, hqk⟩ := (mem_primeDivisors_iff (by omega)).mp hq_mem
          have hq_pos : q > 0 := by have := hqP.1; omega
          have hkq_pos : k / q ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hq_pos
          have h2_pos : 2 * (k / q) * n ≥ 1 := Nat.mul_pos (Nat.mul_pos (by decide : 2 > 0) hkq_pos) hn1
          have hpow_ge2 : a ^ (2 * (k / q) * n) ≥ 2 := by
            have h1 : a ^ 1 ≤ a ^ (2 * (k / q) * n) := Nat.pow_le_pow_right (by omega) h2_pos
            rw [Nat.pow_one] at h1; omega
          have hle1 : RealLogField.log (ofNatR (R := R) (a ^ (2 * (k / q) * n) - 1)) ≤
              ofNatR (2 * (k / q) * n) * RealLogField.log (ofNatR a) := by
            rw [← log_ofNatR_pow (by omega)]
            exact RealLogField.log_mono (ofNatR_pos (by omega)) (ofNatR_le (Nat.sub_le _ 1))
          have hq_eq : ofNatR (R := R) (2 * (k / q) * n) * RealLogField.log (ofNatR a) =
              RealLogField.inv (ofNatR q) * (ofNatR 2 * (ofNatR (k * n) * RealLogField.log (ofNatR a))) := by
            apply eq_of_mul_eq_mul_left_pos (ofNatR_pos hq_pos)
            rw [← RealLogField.mul_assoc (ofNatR q) (RealLogField.inv (ofNatR q)),
                RealLogField.mul_inv_cancel _ (ne_of_gt (ofNatR_pos hq_pos)), RealLogField.one_mul,
                ← RealLogField.mul_assoc, ← RealLogField.mul_assoc, ← ofNatR_mul, ← ofNatR_mul]
            congr 1; congr 1
            have hqmul : q * (k / q) = k := Nat.mul_div_cancel' hqk
            calc q * (2 * (k / q) * n) = 2 * ((q * (k / q)) * n) := by grind
              _ = 2 * (k * n) := by rw [hqmul]
          rwa [hq_eq] at hle1
        have hsum := sumMapR_le hterm
        rw [sumMapR_mul_right, ← ofQ_sigmaK_eq (by omega)] at hsum
        have e : RealLogField.ofQ (R := R) (sigmaK k) * (ofNatR 2 * (ofNatR (k * n) * RealLogField.log (ofNatR a))) =
                 ofNatR 2 * RealLogField.ofQ (sigmaK k) * (ofNatR (k * n) * RealLogField.log (ofNatR a)) := by ac_rfl
        rwa [e] at hsum
      have hcomb := lt_of_lt_of_le' hcor (RealLogField.le_trans hsieve (RealLogField.add_le_add_left hsieve_sum_le _))
      have h1 := sub_lt_of_lt_add' hcomb
      have e : (RealLogField.ofQ (R := R) (Q.frac 238 1000) * ofNatR (k * n) - RealLogField.ofQ (Q.frac 984 100)) *
          RealLogField.log (ofNatR a) -
          ofNatR 2 * RealLogField.ofQ (sigmaK k) * (ofNatR (k * n) * RealLogField.log (ofNatR a)) =
          ofNatR 2 * (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
            (ofNatR (k * n) * RealLogField.log (ofNatR a)) -
          RealLogField.ofQ (Q.frac 984 100) * RealLogField.log (ofNatR a) := by
        have h238 : RealLogField.ofQ (R := R) (Q.frac 238 1000) = ofNatR 2 * RealLogField.ofQ (Q.frac 119 1000) := by
          rw [ofNatR, ← RealLogField.ofQ_mul, show Q.ofNat 2 * Q.frac 119 1000 = Q.frac 238 1000 by decide]
        rw [h238]
        repeat rw [RealLogField.sub_eq_add_neg]
        rw [right_distrib', RealLogField.left_distrib (ofNatR 2), right_distrib', neg_mul', mul_neg', neg_mul']
        ac_rfl
      rwa [e] at h1
    have hsum_lt := sumMapR_lt (L := range1 N) (by
      intro hnil; have hlen := range1_length N; rw [hnil] at hlen; simp at hlen; omega) hstep_prim
    rw [sumMapR_sub, sumMapR_const, range1_length] at hsum_lt
    have hmain_sum : sumMapR (range1 N) (fun n =>
        ofNatR (R := R) 2 * (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
          (ofNatR (k * n) * RealLogField.log (ofNatR a))) =
        (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
          (ofNatR N * ofNatR (N + 1)) * (ofNatR k * RealLogField.log (ofNatR a)) := by
      have hrew : sumMapR (range1 N) (fun n =>
          ofNatR (R := R) 2 * (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
            (ofNatR (k * n) * RealLogField.log (ofNatR a))) =
          (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
            ((ofNatR 2 * sumMapR (range1 N) (fun n => ofNatR n)) * (ofNatR k * RealLogField.log (ofNatR a))) := by
        rw [← sumMapR_mul_left (range1 N) (ofNatR 2), ← sumMapR_mul_right, ← sumMapR_mul_left]
        apply RealLogField.le_antisymm <;> exact sumMapR_le (fun n _ => by
          rw [ofNatR_mul]
          have e : ofNatR (R := R) 2 * (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
                     (ofNatR k * ofNatR n * RealLogField.log (ofNatR a)) =
                   (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
                     (ofNatR 2 * ofNatR n * (ofNatR k * RealLogField.log (ofNatR a))) := by ac_rfl
          rw [e]; exact RealLogField.le_refl _)
      rw [hrew, sumMapR_range1_id N]; ac_rfl
    rw [hmain_sum] at hsum_lt
    have hcount := base_a_counting_upper_bound ha hk hk_odd hX2 hN_pos hN_le
    have hchain := lt_of_lt_of_le' hsum_lt hcount
    have hkNloga_pos : (0 : R) < ofNatR (k * N) * RealLogField.log (ofNatR (R := R) a) :=
      RealLogField.mul_pos (ofNatR_pos (Nat.mul_pos hk hN_pos)) hloga_pos
    have hdiv := div_lt_of_lt_mul' hkNloga_pos hchain
    rw [← div_sub_div_same] at hdiv
    have hq1 : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) *
        (ofNatR N * ofNatR (N + 1)) * (ofNatR k * RealLogField.log (ofNatR a))) /
        (ofNatR (k * N) * RealLogField.log (ofNatR a)) =
        (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) * ofNatR (N + 1) := by
      apply eq_of_mul_eq_mul_left_pos hkNloga_pos
      rw [RealLogField.mul_comm (ofNatR (k * N) * _), div_mul_cancel' (ne_of_gt hkNloga_pos), ofNatR_mul]
      ac_rfl
    have hq2 : (ofNatR (R := R) N * (RealLogField.ofQ (Q.frac 984 100) * RealLogField.log (ofNatR a))) /
        (ofNatR (k * N) * RealLogField.log (ofNatR a)) =
        RealLogField.ofQ (Q.frac 984 100) / ofNatR k := by
      apply eq_of_mul_eq_mul_left_pos hkNloga_pos
      rw [RealLogField.mul_comm (ofNatR (k * N) * _), div_mul_cancel' (ne_of_gt hkNloga_pos), ofNatR_mul]
      have e : (ofNatR (R := R) k * ofNatR N * RealLogField.log (ofNatR a)) *
               (RealLogField.ofQ (Q.frac 984 100) / ofNatR k) =
               ofNatR N * ((RealLogField.ofQ (Q.frac 984 100) / ofNatR k) * ofNatR k * RealLogField.log (ofNatR a)) := by ac_rfl
      rw [e, div_mul_cancel' (ne_of_gt (ofNatR_pos hk))]
    rw [hq1, hq2] at hdiv
    have hdiv1 := sub_lt_of_lt_add' hdiv
    have hlead : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
        (ofNatR k * RealLogField.log (ofNatR a))) * RealLogField.log X - RealLogField.ofQ (Q.frac 119 1000) <
        (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) * ofNatR (N + 1) := by
      have h1 := mul_lt_mul_of_pos_left' hmargin_pos hlt_Nsucc
      have h2 : (RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) * ratio =
          ((RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
            (ofNatR k * RealLogField.log (ofNatR a))) * RealLogField.log (X - 1) := by
        show _ * (RealLogField.log (X - 1) / _) = _
        rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left' (le_of_lt' (div_pos' hmargin_pos hkloga_pos)) hlogX1_ge
      have hdist : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
          (ofNatR k * RealLogField.log (ofNatR a))) * (RealLogField.log X - ofNatR k * RealLogField.log (ofNatR a)) =
          ((RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
            (ofNatR k * RealLogField.log (ofNatR a))) * RealLogField.log X -
          (RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) := by
        rw [RealLogField.sub_eq_add_neg (RealLogField.log X), RealLogField.left_distrib, mul_neg',
            ← RealLogField.sub_eq_add_neg, div_mul_cancel' (ne_of_gt hkloga_pos)]
      rw [hdist] at h3
      exact lt_of_le_of_lt' (RealLogField.le_trans (sub_le_sub' (RealLogField.le_refl _) hmargin_le) h3) h1
    have hfinal := lt_trans'
      (sub_lt_sub_right' (sub_lt_sub_right' hlead (RealLogField.ofQ (Q.frac 984 100) / ofNatR k)) 1)
      hdiv1
    have hrearr : ((RealLogField.ofQ (R := R) (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
        (ofNatR k * RealLogField.log (ofNatR a))) * RealLogField.log X -
        RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (Q.frac 984 100) / ofNatR k - 1 =
        ((RealLogField.ofQ (Q.frac 119 1000) - RealLogField.ofQ (sigmaK k)) /
          (ofNatR k * RealLogField.log (ofNatR a))) * RealLogField.log X -
        (RealLogField.ofQ (Q.frac 984 100) / ofNatR k + RealLogField.ofQ (Q.frac 1119 1000)) := by
      have h1119 : RealLogField.ofQ (R := R) (Q.frac 119 1000) + 1 = RealLogField.ofQ (Q.frac 1119 1000) := by
        rw [← RealLogField.ofQ_one, ← RealLogField.ofQ_add, show Q.frac 119 1000 + 1 = Q.frac 1119 1000 by decide]
      rw [← h1119]
      repeat rw [RealLogField.sub_eq_add_neg]
      repeat rw [neg_add']
      ac_rfl
    rwa [hrearr] at hfinal

end WallSunSunATG
