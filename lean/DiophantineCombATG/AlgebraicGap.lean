/-
  DiophantineCombATG/AlgebraicGap.lean
  100% zero-axiom, zero-calculus proof of the Elementary Algebraic Gap Principle (Lemma 2.1 / Lemma 3.1):
    1. Pure telescoping identity `u^k - v^k = (u - v) * ∑_{j=0}^{k-1} u^j v^{k-1-j}` (both `Nat` and `RealLogField`).
    2. Pure Bernoulli inequality `(1 + x)^k ≥ 1 + k * x` (both homogeneous `Nat` and `RealLogField`).
    3. `quadruple_gap_bound`: for every `k ≥ 3` and `1 ≤ a < b < c < d` with
       `ac + 1 = x2^k`, `bc + 1 = x3^k`, `ad + 1 = y1^k`, `bd + 1 = y2^k`,
         `b * d > k^k * a^(k-1) * c^(k-1)`  and  `d > k^k * a^(k-1) * b^(k-2)`,
       plus its `RealLogField` logarithmic form `quadruple_gap_log_bound`:
         `log d > (k - 1) * log a + (k - 2) * log b + k * log k`.
    4. `quintuple_gap_bound`: iterating on `{a, b, d, e}` gives
         `e > k^(k^2) * a^(k^2 - k) * b^(k^2 - 3*k + 1)`
       (exact exponent `k^2 - k = (k - 1) + (k - 1)^2`), plus `quintuple_gap_log_bound`.
-/
import DiophantineCombATG.Basic

namespace DiophantineCombATG

open RealLogField

-- ============================================================================
-- PART 1: PURE TELESCOPING & BERNOULLI INEQUALITIES (ZERO CALCULUS, ZERO AXIOMS)
-- ============================================================================

/-- Geometric sum `∑_{j=0}^{n-1} u^j v^{n-1-j}` over `Nat`. -/
def geomSumNat (u v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => u ^ n + v * geomSumNat u v n

/-- Exact `Nat` telescoping identity: `v^k + (u - v) * geomSumNat u v k = u^k` for `v ≤ u`. -/
theorem pow_eq_add_mul_geomSumNat {u v : Nat} (hvu : v ≤ u) :
    ∀ k : Nat, v ^ k + (u - v) * geomSumNat u v k = u ^ k
  | 0 => by simp [geomSumNat]
  | k + 1 => by
    unfold geomSumNat
    have ih := pow_eq_add_mul_geomSumNat hvu k
    have hmul : v * (v ^ k + (u - v) * geomSumNat u v k) = v * u ^ k := by rw [ih]
    have hsplit : v * u ^ k + (u - v) * u ^ k = u * u ^ k := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hvu]
    have hvpow : v ^ (k + 1) = v * v ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hupow : u ^ (k + 1) = u * u ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hvpow, hupow]
    calc v * v ^ k + (u - v) * (u ^ k + v * geomSumNat u v k)
        = (v * v ^ k + v * ((u - v) * geomSumNat u v k)) + (u - v) * u ^ k := by grind
      _ = v * (v ^ k + (u - v) * geomSumNat u v k) + (u - v) * u ^ k := by rw [Nat.mul_add]
      _ = v * u ^ k + (u - v) * u ^ k := by rw [hmul]
      _ = u * u ^ k := hsplit

/-- Strict lower bound `k * v^(k-1) < geomSumNat u v k` for `0 < v < u` and `k ≥ 2`. -/
theorem mul_pow_lt_geomSumNat {u v : Nat} (hv : 0 < v) (hvu : v < u) :
    ∀ {k : Nat}, k ≥ 2 → k * v ^ (k - 1) < geomSumNat u v k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by
    unfold geomSumNat geomSumNat geomSumNat
    simp only [Nat.reduceSub, Nat.pow_one, Nat.pow_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    omega
  | k + 3, _ => by
    have ih := mul_pow_lt_geomSumNat hv hvu (k := k + 2) (by omega)
    have hpow_lt : v ^ (k + 2) < u ^ (k + 2) := Nat.pow_lt_pow_left hvu (by omega)
    have hvmul : v * ((k + 2) * v ^ (k + 1)) < v * geomSumNat u v (k + 2) :=
      Nat.mul_lt_mul_of_pos_left ih hv
    have heq : v * ((k + 2) * v ^ (k + 1)) = (k + 2) * v ^ (k + 2) := by
      rw [Nat.pow_succ]; grind
    have hgoal : (k + 3) * v ^ (k + 2) = v ^ (k + 2) + (k + 2) * v ^ (k + 2) := by
      rw [show k + 3 = 1 + (k + 2) by omega, Nat.add_mul, Nat.one_mul]
    unfold geomSumNat
    rw [show k + 3 - 1 = k + 2 by omega, hgoal]
    omega

/-- Strict `Nat` telescoping inequality: for `0 < v < u` and `k ≥ 2`,
    `v^k + (u - v) * k * v^(k-1) < u^k`. -/
theorem pow_sub_pow_gt_nat {u v k : Nat} (hv : 0 < v) (hvu : v < u) (hk : k ≥ 2) :
    v ^ k + (u - v) * (k * v ^ (k - 1)) < u ^ k := by
  have heq := pow_eq_add_mul_geomSumNat (Nat.le_of_lt hvu) k
  have hlt := mul_pow_lt_geomSumNat hv hvu hk
  have hmul : (u - v) * (k * v ^ (k - 1)) < (u - v) * geomSumNat u v k :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  omega

/-- Homogeneous `Nat` Bernoulli inequality: `x^k + k * x^(k-1) ≤ (x + 1)^k` for all `k ≥ 1`. -/
theorem bernoulli_homog_nat (x : Nat) :
    ∀ {k : Nat}, k ≥ 1 → x ^ k + k * x ^ (k - 1) ≤ (x + 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := bernoulli_homog_nat x (k := k + 1) (by omega)
    have hmul : (x ^ (k + 1) + (k + 1) * x ^ k) * (x + 1) ≤ (x + 1) ^ (k + 1) * (x + 1) :=
      Nat.mul_le_mul_right (x + 1) ih
    rw [← Nat.pow_succ] at hmul
    change (x ^ (k + 1) + (k + 1) * x ^ k) * (x + 1) ≤ (x + 1) ^ (k + 2) at hmul
    have hexp : (x ^ (k + 1) + (k + 1) * x ^ k) * (x + 1) =
        x ^ (k + 2) + (k + 2) * x ^ (k + 1) + (k + 1) * x ^ k := by
      rw [Nat.pow_succ x (k + 1), Nat.pow_succ x k]
      grind
    rw [show k + 2 - 1 = k + 1 by omega]
    omega

/-- Geometric sum `∑_{j=0}^{n-1} u^j v^{n-1-j}` over any `[RealLogField R]`. -/
def geomSumR {R : Type} [RealLogField R] (u v : R) : Nat → R
  | 0 => 0
  | n + 1 => powR u n + v * geomSumR u v n

/-- Exact telescoping identity over `[RealLogField R]`:
    `u^k - v^k = (u - v) * ∑_{j=0}^{k-1} u^j v^{k-1-j}`. -/
theorem powR_sub_powR_eq_mul_geomSumR {R : Type} [RealLogField R] (u v : R) :
    ∀ k : Nat, powR u k - powR v k = (u - v) * geomSumR u v k
  | 0 => by
    show (1 : R) - 1 = (u - v) * 0
    rw [sub_self', mul_zero']
  | k + 1 => by
    unfold geomSumR
    have ih := powR_sub_powR_eq_mul_geomSumR u v k
    show powR u k * u - powR v k * v = (u - v) * (powR u k + v * geomSumR u v k)
    calc powR u k * u - powR v k * v
        = (u - v) * powR u k + v * (powR u k - powR v k) := by
          rw [sub_mul', mul_sub', RealLogField.mul_comm u (powR u k),
              RealLogField.mul_comm v (powR u k), RealLogField.mul_comm v (powR v k),
              RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
              RealLogField.sub_eq_add_neg]
          have hcan : powR u k * u + -(powR u k * v) + (powR u k * v + -(powR v k * v)) =
              powR u k * u + (-(powR u k * v) + powR u k * v) + -(powR v k * v) := by ac_rfl
          rw [hcan, neg_add_cancel', add_zero']
      _ = (u - v) * powR u k + v * ((u - v) * geomSumR u v k) := by rw [ih]
      _ = (u - v) * (powR u k + v * geomSumR u v k) := by
          rw [RealLogField.left_distrib]; congr 1; ac_rfl

/-- Bernoulli's inequality over `[RealLogField R]`: `(1 + x)^k ≥ 1 + k * x` for `x ≥ 0`. -/
theorem bernoulli_R {R : Type} [RealLogField R] {x : R} (hx : 0 ≤ x) :
    ∀ k : Nat, (1 : R) + ofNatR k * x ≤ powR (1 + x) k
  | 0 => by
    show (1 : R) + ofNatR 0 * x ≤ 1
    rw [ofNatR_zero, zero_mul', add_zero']
    exact RealLogField.le_refl 1
  | k + 1 => by
    have ih := bernoulli_R hx k
    have h1x : (0 : R) ≤ 1 + x :=
      RealLogField.le_trans (le_of_lt' RealLogField.zero_lt_one)
        (by have h := RealLogField.add_le_add_left hx (1 : R); rwa [add_zero'] at h)
    have hmul := mul_le_mul_of_nonneg_right' h1x ih
    show (1 : R) + ofNatR (k + 1) * x ≤ powR (1 + x) k * (1 + x)
    have hkx2 : (0 : R) ≤ ofNatR k * (x * x) :=
      RealLogField.mul_nonneg (ofNatR_nonneg k) (RealLogField.mul_nonneg hx hx)
    have hexp : ((1 : R) + ofNatR k * x) * (1 + x) =
        ((1 : R) + ofNatR (k + 1) * x) + ofNatR k * (x * x) := by
      rw [ofNatR_add k 1, ofNatR_one, right_distrib', right_distrib',
          RealLogField.left_distrib, RealLogField.left_distrib,
          RealLogField.one_mul, RealLogField.one_mul,
          mul_one', RealLogField.mul_assoc]
      ac_rfl
    have hstep : (1 : R) + ofNatR (k + 1) * x ≤ ((1 : R) + ofNatR k * x) * (1 + x) := by
      rw [hexp]
      have h := RealLogField.add_le_add_left hkx2 ((1 : R) + ofNatR (k + 1) * x)
      rwa [add_zero'] at h
    exact RealLogField.le_trans hstep hmul

-- ============================================================================
-- PART 2: QUADRUPLE ALGEBRAIC GAP BOUND (PURE `Nat` + `RealLogField` LOG FORM)
-- ============================================================================

private theorem nat_lt_of_pow_lt {u v k : Nat} (h : u ^ k < v ^ k) : u < v := by
  by_cases hle : v ≤ u
  · exfalso
    have hpow := Nat.pow_le_pow_left hle k
    omega
  · omega

/-- **Lemma 2.1(i) — Core Quadruple Gap Bound (`b * d > k^k * a^(k-1) * c^(k-1)`):**
    For every `k ≥ 3` and positive integers `1 ≤ a < b < c < d` with
    `a*c + 1 = x2^k`, `b*c + 1 = x3^k`, `a*d + 1 = y1^k`, `b*d + 1 = y2^k`,
    pure telescoping + homogeneous Bernoulli (zero calculus, zero real roots!) proves
    `b * d > k^k * a^(k-1) * c^(k-1)`. -/
theorem quadruple_gap_mul_bound {k a b c d x2 x3 y1 y2 : Nat}
    (hk : k ≥ 3) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : a * c + 1 = x2 ^ k) (hbc1 : b * c + 1 = x3 ^ k)
    (had : a * d + 1 = y1 ^ k) (hbd1 : b * d + 1 = y2 ^ k) :
    k ^ k * a ^ (k - 1) * c ^ (k - 1) < b * d := by
  have hk0 : k ≠ 0 := by omega
  have hb_pos : 0 < b := by omega
  have hx3_pos : 0 < x3 := by
    by_cases h0 : x3 = 0
    · rw [h0, Nat.zero_pow (by omega)] at hbc1; omega
    · omega
  have hy1_pos : 0 < y1 := by
    by_cases h0 : y1 = 0
    · rw [h0, Nat.zero_pow (by omega)] at had; omega
    · omega
  -- Step 1: Eliminate `c` and `d`: `b * x2^k = a * x3^k + (b - a)` and `b * y1^k = a * y2^k + (b - a)`.
  have hx_id : b * x2 ^ k = a * x3 ^ k + (b - a) := by
    rw [← hac, ← hbc1]; grind
  have hy_id : b * y1 ^ k = a * y2 ^ k + (b - a) := by
    rw [← had, ← hbd1]; grind
  -- Step 2: `x3^k < y2^k` and `b * (x2 * y2)^k = b * (x3 * y1)^k + (b - a) * (y2^k - x3^k)`.
  have hx3_lt_y2 : x3 ^ k < y2 ^ k := by
    rw [← hbc1, ← hbd1]
    have : b * c < b * d := Nat.mul_lt_mul_of_pos_left hcd hb_pos
    omega
  have hdiff_id : b * (x2 * y2) ^ k = b * (x3 * y1) ^ k + (b - a) * (y2 ^ k - x3 ^ k) := by
    rw [Nat.mul_pow, Nat.mul_pow]
    have h1 : b * (x2 ^ k * y2 ^ k) = (b * x2 ^ k) * y2 ^ k := by grind
    have h2 : b * (x3 ^ k * y1 ^ k) = x3 ^ k * (b * y1 ^ k) := by grind
    rw [h1, h2, hx_id, hy_id]
    have hle : (b - a) * x3 ^ k ≤ (b - a) * y2 ^ k :=
      Nat.mul_le_mul_left (b - a) (Nat.le_of_lt hx3_lt_y2)
    have hsub : (b - a) * (y2 ^ k - x3 ^ k) = (b - a) * y2 ^ k - (b - a) * x3 ^ k :=
      Nat.mul_sub (b - a) (y2 ^ k) (x3 ^ k)
    rw [hsub]
    have h3 : (a * x3 ^ k + (b - a)) * y2 ^ k = a * x3 ^ k * y2 ^ k + (b - a) * y2 ^ k := by grind
    have h4 : x3 ^ k * (a * y2 ^ k + (b - a)) = a * x3 ^ k * y2 ^ k + (b - a) * x3 ^ k := by grind
    rw [h3, h4]
    omega
  -- Step 3: Strict integer separation `x3 * y1 < x2 * y2`, so `x2 * y2 - x3 * y1 ≥ 1`.
  have hpos_rhs : 0 < (b - a) * (y2 ^ k - x3 ^ k) :=
    Nat.mul_pos (by omega) (by omega)
  have hpow_lt : (x3 * y1) ^ k < (x2 * y2) ^ k := by
    have hbmul : b * (x3 * y1) ^ k < b * (x2 * y2) ^ k := by omega
    exact Nat.lt_of_mul_lt_mul_left hbmul
  have hsep : x3 * y1 < x2 * y2 := nat_lt_of_pow_lt hpow_lt
  -- Step 4: Pure `Nat` telescoping on `U = x2 * y2 > V = x3 * y1 > 0`:
  have hV_pos : 0 < x3 * y1 := Nat.mul_pos hx3_pos hy1_pos
  have hteles := pow_sub_pow_gt_nat hV_pos hsep (by omega : k ≥ 2)
  have hUsubV : 1 ≤ x2 * y2 - x3 * y1 := by omega
  have hkV_lt : k * (x3 * y1) ^ (k - 1) < (x2 * y2) ^ k - (x3 * y1) ^ k := by
    have h1 : 1 * (k * (x3 * y1) ^ (k - 1)) ≤ (x2 * y2 - x3 * y1) * (k * (x3 * y1) ^ (k - 1)) :=
      Nat.mul_le_mul_right _ hUsubV
    omega
  -- Step 5: Multiply by `b` and bound `(b - a) * (y2^k - x3^k) < (b - a) * y2^k`:
  have hstep5 : b * k * (x3 * y1) ^ (k - 1) < (b - a) * y2 ^ k := by
    have h1 : b * (k * (x3 * y1) ^ (k - 1)) < b * ((x2 * y2) ^ k - (x3 * y1) ^ k) :=
      Nat.mul_lt_mul_of_pos_left hkV_lt hb_pos
    have h2 : b * ((x2 * y2) ^ k - (x3 * y1) ^ k) = (b - a) * (y2 ^ k - x3 ^ k) := by
      rw [Nat.mul_sub]; omega
    have hx3k_pos : 0 < x3 ^ k := Nat.pow_pos hx3_pos
    have h3 : (b - a) * (y2 ^ k - x3 ^ k) < (b - a) * y2 ^ k :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [Nat.mul_assoc]
    omega
  -- Step 6: Raise to the `k`-th power and substitute `b * y1^k > a * y2^k`, canceling `(y2^k)^(k-1)`:
  have hstep6_pow : (b * k * (x3 * y1) ^ (k - 1)) ^ k < ((b - a) * y2 ^ k) ^ k :=
    Nat.pow_lt_pow_left hstep5 hk0
  have hlhs_rw : (b * k * (x3 * y1) ^ (k - 1)) ^ k =
      b * k ^ k * (x3 ^ k) ^ (k - 1) * (b * y1 ^ k) ^ (k - 1) := by
    have hbk : b ^ k = b * b ^ (k - 1) := by
      conv => lhs; arg 2; rw [show k = (k - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow b (y1 ^ k) (k - 1), hbk,
        ← Nat.pow_mul x3 (k - 1) k, ← Nat.pow_mul y1 (k - 1) k,
        Nat.mul_comm (k - 1) k, Nat.pow_mul x3 k (k - 1), Nat.pow_mul y1 k (k - 1)]
    grind
  have hrhs_rw : ((b - a) * y2 ^ k) ^ k = (b - a) ^ k * y2 ^ k * (y2 ^ k) ^ (k - 1) := by
    rw [Nat.mul_pow]
    have hy2k : (y2 ^ k) ^ k = y2 ^ k * (y2 ^ k) ^ (k - 1) := by
      conv => lhs; arg 2; rw [show k = (k - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hy2k]; grind
  have hby1_gt : a * y2 ^ k < b * y1 ^ k := by omega
  have hby1_pow_gt : (a * y2 ^ k) ^ (k - 1) < (b * y1 ^ k) ^ (k - 1) :=
    Nat.pow_lt_pow_left hby1_gt (by omega)
  have hcoeff_pos : 0 < b * k ^ k * (x3 ^ k) ^ (k - 1) :=
    Nat.mul_pos (Nat.mul_pos hb_pos (Nat.pow_pos (by omega))) (Nat.pow_pos (Nat.pow_pos hx3_pos))
  have hstep6_chain :
      b * k ^ k * a ^ (k - 1) * (x3 ^ k) ^ (k - 1) * (y2 ^ k) ^ (k - 1) <
      (b - a) ^ k * y2 ^ k * (y2 ^ k) ^ (k - 1) := by
    have h1 : b * k ^ k * (x3 ^ k) ^ (k - 1) * (a * y2 ^ k) ^ (k - 1) <
              b * k ^ k * (x3 ^ k) ^ (k - 1) * (b * y1 ^ k) ^ (k - 1) :=
      Nat.mul_lt_mul_of_pos_left hby1_pow_gt hcoeff_pos
    rw [hlhs_rw, hrhs_rw] at hstep6_pow
    have h2 : b * k ^ k * (x3 ^ k) ^ (k - 1) * (a * y2 ^ k) ^ (k - 1) =
              b * k ^ k * a ^ (k - 1) * (x3 ^ k) ^ (k - 1) * (y2 ^ k) ^ (k - 1) := by
      rw [Nat.mul_pow]; grind
    omega
  have hstep6 : k ^ k * a ^ (k - 1) * b * (b * c + 1) ^ (k - 1) < (b - a) ^ k * (b * d + 1) := by
    have hcan := Nat.lt_of_mul_lt_mul_right hstep6_chain
    rw [← hbc1, ← hbd1] at hcan
    have hrew : b * k ^ k * a ^ (k - 1) * (b * c + 1) ^ (k - 1) =
                k ^ k * a ^ (k - 1) * b * (b * c + 1) ^ (k - 1) := by grind
    omega
  -- Step 7: Use `b * c < b * c + 1` and `b - a ≤ b - 1` to get `k^k * a^(k-1) * c^(k-1) * b^k < (b - 1)^k * (b * d + 1)`:
  have hbc_lt : (b * c) ^ (k - 1) < (b * c + 1) ^ (k - 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have hstep7_l : k ^ k * a ^ (k - 1) * c ^ (k - 1) * b ^ k <
      k ^ k * a ^ (k - 1) * b * (b * c + 1) ^ (k - 1) := by
    have hpos7 : 0 < k ^ k * a ^ (k - 1) * b :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega : 0 < k)) (Nat.pow_pos (by omega : 0 < a))) hb_pos
    have hmul : k ^ k * a ^ (k - 1) * b * (b * c) ^ (k - 1) <
        k ^ k * a ^ (k - 1) * b * (b * c + 1) ^ (k - 1) :=
      Nat.mul_lt_mul_of_pos_left hbc_lt hpos7
    have hbk : b * b ^ (k - 1) = b ^ k := by
      conv => rhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hlhs : k ^ k * a ^ (k - 1) * b * (b * c) ^ (k - 1) =
                k ^ k * a ^ (k - 1) * c ^ (k - 1) * b ^ k := by
      rw [Nat.mul_pow, ← hbk]; grind
    omega
  have hba_le : (b - a) ^ k * (b * d + 1) ≤ (b - 1) ^ k * (b * d + 1) :=
    Nat.mul_le_mul_right (b * d + 1) (Nat.pow_le_pow_left (by omega) k)
  have hstep7 : k ^ k * a ^ (k - 1) * c ^ (k - 1) * b ^ k < (b - 1) ^ k * (b * d + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hstep7_l hstep6) hba_le
  -- Step 8: Homogeneous Bernoulli `b^k ≥ (b - 1)^k + k * (b - 1)^(k-1)` absorbs `+ 1`:
  have hbern : (b - 1) ^ k + k * (b - 1) ^ (k - 1) ≤ b ^ k := by
    have h := bernoulli_homog_nat (b - 1) (k := k) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  have hM_mul := Nat.mul_le_mul_left (k ^ k * a ^ (k - 1) * c ^ (k - 1)) hbern
  have hsurplus : (b - 1) ^ k < k ^ k * a ^ (k - 1) * c ^ (k - 1) * (k * (b - 1) ^ (k - 1)) := by
    have hbm1_pos : 0 < (b - 1) ^ (k - 1) := Nat.pow_pos (by omega)
    have ha_ge : 1 ≤ a ^ (k - 1) := Nat.pow_pos (by omega)
    have hc_ge : b - 1 < c ^ (k - 1) := by
      have hc1 : b - 1 < c := by omega
      have hc2 : c ≤ c ^ (k - 1) := by
        calc c = c ^ 1 := (Nat.pow_one c).symm
          _ ≤ c ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hkk_ge : 1 ≤ k ^ k * k := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hbm1_pow : (b - 1) ^ k = (b - 1) * (b - 1) ^ (k - 1) := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hbm1_pow]
    have h1 : (b - 1) * (b - 1) ^ (k - 1) < c ^ (k - 1) * (b - 1) ^ (k - 1) :=
      Nat.mul_lt_mul_of_pos_right hc_ge hbm1_pos
    have h2 : c ^ (k - 1) * (b - 1) ^ (k - 1) ≤
        (k ^ k * k * a ^ (k - 1)) * (c ^ (k - 1) * (b - 1) ^ (k - 1)) := by
      have hm := Nat.mul_le_mul_right (c ^ (k - 1) * (b - 1) ^ (k - 1))
        (Nat.mul_pos hkk_ge ha_ge)
      simpa using hm
    have hrew : (k ^ k * k * a ^ (k - 1)) * (c ^ (k - 1) * (b - 1) ^ (k - 1)) =
        k ^ k * a ^ (k - 1) * c ^ (k - 1) * (k * (b - 1) ^ (k - 1)) := by grind
    omega
  have hstep8 : (b - 1) ^ k * (k ^ k * a ^ (k - 1) * c ^ (k - 1) + 1) < (b - 1) ^ k * (b * d + 1) := by
    rw [Nat.mul_add] at hM_mul
    have hrew : (b - 1) ^ k * (k ^ k * a ^ (k - 1) * c ^ (k - 1) + 1) =
        k ^ k * a ^ (k - 1) * c ^ (k - 1) * (b - 1) ^ k + (b - 1) ^ k := by grind
    omega
  have hfinal := Nat.lt_of_mul_lt_mul_left hstep8
  omega

/-- **Lemma 2.1(i) — Quadruple Gap Bound (`d > k^k * a^(k-1) * b^(k-2)`):**
    Holds for any bipartite `{a, b} × {c, d}` shifted `k`-th power configuration with `k ≥ 3`. -/
theorem quadruple_gap_bound {k a b c d : Nat} (hk : k ≥ 3)
    (hquad : IsBipartiteKthQuad k a b c d) :
    k ^ k * a ^ (k - 1) * b ^ (k - 2) < d := by
  rcases hquad with ⟨ha, hab, hbc, hcd, ⟨x2, _, hac⟩, ⟨x3, _, hbc1⟩, ⟨y1, _, had⟩, ⟨y2, _, hbd1⟩⟩
  have hmul := quadruple_gap_mul_bound hk ha hab hbc hcd hac.symm hbc1.symm had.symm hbd1.symm
  have hbc_pow : b ^ (k - 1) ≤ c ^ (k - 1) := Nat.pow_le_pow_left (Nat.le_of_lt hbc) (k - 1)
  have hbk1 : b ^ (k - 1) = b * b ^ (k - 2) := by
    conv => lhs; rw [show k - 1 = (k - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hstep : b * (k ^ k * a ^ (k - 1) * b ^ (k - 2)) ≤ k ^ k * a ^ (k - 1) * c ^ (k - 1) := by
    have hm := Nat.mul_le_mul_left (k ^ k * a ^ (k - 1)) hbc_pow
    rw [hbk1] at hm
    have hrew : b * (k ^ k * a ^ (k - 1) * b ^ (k - 2)) =
                k ^ k * a ^ (k - 1) * (b * b ^ (k - 2)) := by grind
    omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hstep hmul)

/-- **Logarithmic form of Lemma 2.1(i):**
    `log d > (k - 1) * log a + (k - 2) * log b + k * log k`. -/
theorem quadruple_gap_log_bound {R : Type} [RealLogField R] {k a b c d : Nat}
    (hk : k ≥ 3) (hquad : IsBipartiteKthQuad k a b c d) :
    ofNatR (k - 1) * RealLogField.log (ofNatR a) +
    ofNatR (k - 2) * RealLogField.log (ofNatR b) +
    ofNatR k * RealLogField.log (ofNatR k) <
    RealLogField.log (ofNatR (R := R) d) := by
  have hnat := quadruple_gap_bound hk hquad
  have ha_pos : 0 < a := by have := hquad.1; omega
  have hb_pos : 0 < b := by have := hquad.1; have := hquad.2.1; omega
  have hk_pos : 0 < k := by omega
  have hlhs_pos : 0 < k ^ k * a ^ (k - 1) * b ^ (k - 2) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hk_pos) (Nat.pow_pos ha_pos)) (Nat.pow_pos hb_pos)
  have hlog := log_strictMono (ofNatR_pos (R := R) hlhs_pos) (ofNatR_lt hnat)
  rw [ofNatR_mul, ofNatR_mul,
      RealLogField.log_mul
        (RealLogField.mul_pos (ofNatR_pos (Nat.pow_pos hk_pos)) (ofNatR_pos (Nat.pow_pos ha_pos)))
        (ofNatR_pos (Nat.pow_pos hb_pos)),
      RealLogField.log_mul (ofNatR_pos (Nat.pow_pos hk_pos)) (ofNatR_pos (Nat.pow_pos ha_pos)),
      log_ofNatR_pow hk_pos k, log_ofNatR_pow ha_pos (k - 1), log_ofNatR_pow hb_pos (k - 2)] at hlog
  have hcomm :
      ofNatR (R := R) (k - 1) * RealLogField.log (ofNatR a) +
      ofNatR (k - 2) * RealLogField.log (ofNatR b) +
      ofNatR k * RealLogField.log (ofNatR k) =
      ofNatR k * RealLogField.log (ofNatR k) +
      ofNatR (k - 1) * RealLogField.log (ofNatR a) +
      ofNatR (k - 2) * RealLogField.log (ofNatR b) := by ac_rfl
  rwa [hcomm]

-- ============================================================================
-- PART 3: QUINTUPLE ALGEBRAIC GAP BOUND (EXACT EXPONENT `k^2 - k`!)
-- ============================================================================

/-- **Lemma 2.1(ii) — Quintuple Gap Bound (`e > k^(k^2) * a^(k^2 - k) * b^(k^2 - 3*k + 1)`):**
    Iterates Lemma 2.1(i) on `{a, b, c, d}` and `{a, b, d, e}`. Note exact exponent `k^2 - k` on `a`. -/
theorem quintuple_gap_bound {k a b c d e : Nat} (hk : k ≥ 3)
    (hquint : IsBipartiteKthQuint k a b c d e) :
    k ^ (k * k) * a ^ (k * k - k) * b ^ (k * k - 3 * k + 1) < e := by
  rcases hquint with ⟨hquad, hde, hae, hbe⟩
  have hd_gt := quadruple_gap_bound hk hquad
  rcases hquad with ⟨ha, hab, hbc, hcd, _, _, ⟨y1, _, had⟩, ⟨y2, _, hbd1⟩⟩
  rcases hae with ⟨z1, _, hae1⟩
  rcases hbe with ⟨z2, _, hbe1⟩
  have hbd : b < d := Nat.lt_trans hbc hcd
  have hmul_e := quadruple_gap_mul_bound hk ha hab hbd hde had.symm hbd1.symm hae1.symm hbe1.symm
  -- Substitute `d > k^k * a^(k-1) * b^(k-2)` into `k^k * a^(k-1) * d^(k-1) < b * e`:
  have hd_pow : (k ^ k * a ^ (k - 1) * b ^ (k - 2)) ^ (k - 1) < d ^ (k - 1) :=
    Nat.pow_lt_pow_left hd_gt (by omega)
  have hcoeff_pos : 0 < k ^ k * a ^ (k - 1) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hchain : k ^ k * a ^ (k - 1) * (k ^ k * a ^ (k - 1) * b ^ (k - 2)) ^ (k - 1) < b * e :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hd_pow hcoeff_pos) hmul_e
  -- Exact exponent identities for `k ≥ 3`:
  have hexp_k : k + k * (k - 1) = k * k := by
    have hle : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  have hexp_a : (k - 1) + (k - 1) * (k - 1) = k * k - k := by
    have h1 : (k - 1) + (k - 1) * (k - 1) = k * (k - 1) := by
      conv => rhs; arg 1; rw [show k = 1 + (k - 1) by omega]
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hexp_b : (k - 2) * (k - 1) = (k * k - 3 * k + 1) + 1 := by
    have hk_eq : k = (k - 2) + 2 := by omega
    have h1 : k * k = ((k - 2) + 2) * ((k - 2) + 2) := by rw [← hk_eq]
    have h2 : (k - 2) * (k - 1) = (k - 2) * ((k - 2) + 1) := by
      rw [show k - 1 = (k - 2) + 1 by omega]
    have h3 : 3 * k = 3 * ((k - 2) + 2) := by rw [← hk_eq]
    grind
  have hlhs_eq :
      k ^ k * a ^ (k - 1) * (k ^ k * a ^ (k - 1) * b ^ (k - 2)) ^ (k - 1) =
      b * (k ^ (k * k) * a ^ (k * k - k) * b ^ (k * k - 3 * k + 1)) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    have hk_comb : k ^ k * k ^ (k * (k - 1)) = k ^ (k * k) := by rw [← Nat.pow_add, hexp_k]
    have ha_comb : a ^ (k - 1) * a ^ ((k - 1) * (k - 1)) = a ^ (k * k - k) := by
      rw [← Nat.pow_add, hexp_a]
    have hb_comb : b ^ ((k - 2) * (k - 1)) = b * b ^ (k * k - 3 * k + 1) := by
      rw [hexp_b, Nat.pow_succ, Nat.mul_comm]
    calc k ^ k * a ^ (k - 1) * (k ^ (k * (k - 1)) * a ^ ((k - 1) * (k - 1)) * b ^ ((k - 2) * (k - 1)))
        = (k ^ k * k ^ (k * (k - 1))) * (a ^ (k - 1) * a ^ ((k - 1) * (k - 1))) * b ^ ((k - 2) * (k - 1)) := by grind
      _ = k ^ (k * k) * a ^ (k * k - k) * (b * b ^ (k * k - 3 * k + 1)) := by
          rw [hk_comb, ha_comb, hb_comb]
      _ = b * (k ^ (k * k) * a ^ (k * k - k) * b ^ (k * k - 3 * k + 1)) := by grind
  rw [hlhs_eq] at hchain
  exact Nat.lt_of_mul_lt_mul_left hchain

/-- **Logarithmic form of Lemma 2.1(ii):**
    `log e > (k^2 - k) * log a + (k^2 - 3k + 1) * log b + k^2 * log k`. -/
theorem quintuple_gap_log_bound {R : Type} [RealLogField R] {k a b c d e : Nat}
    (hk : k ≥ 3) (hquint : IsBipartiteKthQuint k a b c d e) :
    ofNatR (k * k - k) * RealLogField.log (ofNatR a) +
    ofNatR (k * k - 3 * k + 1) * RealLogField.log (ofNatR b) +
    ofNatR (k * k) * RealLogField.log (ofNatR k) <
    RealLogField.log (ofNatR (R := R) e) := by
  have hnat := quintuple_gap_bound hk hquint
  have ha_pos : 0 < a := by have := hquint.1.1; omega
  have hb_pos : 0 < b := by have := hquint.1.1; have := hquint.1.2.1; omega
  have hk_pos : 0 < k := by omega
  have hlhs_pos : 0 < k ^ (k * k) * a ^ (k * k - k) * b ^ (k * k - 3 * k + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hk_pos) (Nat.pow_pos ha_pos)) (Nat.pow_pos hb_pos)
  have hlog := log_strictMono (ofNatR_pos (R := R) hlhs_pos) (ofNatR_lt hnat)
  rw [ofNatR_mul, ofNatR_mul,
      RealLogField.log_mul
        (RealLogField.mul_pos (ofNatR_pos (Nat.pow_pos hk_pos)) (ofNatR_pos (Nat.pow_pos ha_pos)))
        (ofNatR_pos (Nat.pow_pos hb_pos)),
      RealLogField.log_mul (ofNatR_pos (Nat.pow_pos hk_pos)) (ofNatR_pos (Nat.pow_pos ha_pos)),
      log_ofNatR_pow hk_pos (k * k), log_ofNatR_pow ha_pos (k * k - k),
      log_ofNatR_pow hb_pos (k * k - 3 * k + 1)] at hlog
  have hcomm :
      ofNatR (R := R) (k * k - k) * RealLogField.log (ofNatR a) +
      ofNatR (k * k - 3 * k + 1) * RealLogField.log (ofNatR b) +
      ofNatR (k * k) * RealLogField.log (ofNatR k) =
      ofNatR (k * k) * RealLogField.log (ofNatR k) +
      ofNatR (k * k - k) * RealLogField.log (ofNatR a) +
      ofNatR (k * k - 3 * k + 1) * RealLogField.log (ofNatR b) := by ac_rfl
  rwa [hcomm]

end DiophantineCombATG
