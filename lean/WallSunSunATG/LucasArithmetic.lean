/-
  WallSunSunATG/LucasArithmetic.lean
  100% pure-Lean, ZERO-axiom formalization of Lucas sequences `U_n(P, Q), V_n(P, Q)`,
  Fibonacci/Lucas specializations, fundamental identities, exact mod-4 periodicity,
  reduced coprime pairs `(N_k, D_k)`, odd-radical divisibility of `P(N_k^2 - D_k^2)`,
  the Fibonacci `5 ∣ k → 5^3 ∣ 5 F_{2k}^2` bonus lemma, and Binet's formula over `[RealLogField R]`.
-/
import WallSunSunATG.Basic

namespace WallSunSunATG

-- ============================================================================
-- PART 1: DEFINITIONS (`lucasU`, `lucasV`, `fib`, `luc`, `lucasN`, `lucasD`)
-- ============================================================================

/-- Lucas sequence of the first kind `U_n(P, Q)`: `U_0 = 0, U_1 = 1, U_{n+2} = P U_{n+1} - Q U_n`. -/
def lucasU (P Q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- Lucas sequence of the second kind `V_n(P, Q)`: `V_0 = 2, V_1 = P, V_{n+2} = P V_{n+1} - Q V_n`. -/
def lucasV (P Q : Int) : Nat → Int
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

/-- Fibonacci numbers `F_n = U_n(1, -1)`. -/
def fib (n : Nat) : Int := lucasU 1 (-1) n

/-- Lucas numbers `L_n = V_n(1, -1)`. -/
def luc (n : Nat) : Int := lucasV 1 (-1) n

/-- Discriminant `Δ = P^2 - 4 Q`. -/
def lucasDelta (P Q : Int) : Int := P * P - 4 * Q

/-- Reduced denominator `D_k ∈ {1, 2}`: `1` if `2 ∣ P` or `3 ∣ k`, else `2`. -/
def lucasD (P : Int) (k : Nat) : Nat :=
  if P % 2 = 0 ∨ k % 3 = 0 then 1 else 2

/-- Reduced odd numerator `N_k`: `V_{2k} / 2` if `2 ∣ P` or `3 ∣ k`, else `V_{2k}`. -/
def lucasN (P Q : Int) (k : Nat) : Nat :=
  if P % 2 = 0 ∨ k % 3 = 0 then (lucasV P Q (2 * k) / 2).natAbs else (lucasV P Q (2 * k)).natAbs

-- ============================================================================
-- PART 2: FUNDAMENTAL COUPLED RECURRENCES, IDENTITIES, AND ADDITION FORMULAS
-- ============================================================================

/-- Coupled linear recurrences: `2 U_{n+1} = P U_n + V_n` and `2 V_{n+1} = Δ U_n + P V_n`. -/
theorem lucas_coupled_step (P Q : Int) : ∀ n : Nat,
    2 * lucasU P Q (n + 1) = P * lucasU P Q n + lucasV P Q n ∧
    2 * lucasV P Q (n + 1) = lucasDelta P Q * lucasU P Q n + P * lucasV P Q n
  | 0 => by simp [lucasU, lucasV, lucasDelta]; omega
  | n + 1 => by
    have ⟨ihU, ihV⟩ := lucas_coupled_step P Q n
    have hU2 : lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl
    have hV2 : lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := rfl
    unfold lucasDelta at ihV ⊢
    constructor <;> grind

/-- Fundamental Lucas identity for all `n`: `V_n^2 - Δ U_n^2 = 4 Q^n`. -/
theorem lucas_fundamental_gen (P Q : Int) : ∀ n : Nat,
    lucasV P Q n ^ 2 - lucasDelta P Q * lucasU P Q n ^ 2 = 4 * Q ^ n
  | 0 => by simp [lucasU, lucasV]
  | n + 1 => by
    have ih := lucas_fundamental_gen P Q n
    have ⟨hU, hV⟩ := lucas_coupled_step P Q n
    have hpow : Q ^ (n + 1) = Q ^ n * Q := Int.pow_succ Q n
    have h4 : 4 * (lucasV P Q (n + 1) ^ 2 - lucasDelta P Q * lucasU P Q (n + 1) ^ 2) =
              4 * (4 * Q ^ (n + 1)) := by
      have e1 : 4 * lucasV P Q (n + 1) ^ 2 = (2 * lucasV P Q (n + 1)) ^ 2 := by grind
      have e2 : 4 * lucasU P Q (n + 1) ^ 2 = (2 * lucasU P Q (n + 1)) ^ 2 := by grind
      have e3 : 4 * (lucasV P Q (n + 1) ^ 2 - lucasDelta P Q * lucasU P Q (n + 1) ^ 2) =
                (2 * lucasV P Q (n + 1)) ^ 2 - lucasDelta P Q * (2 * lucasU P Q (n + 1)) ^ 2 := by grind
      rw [e3, hU, hV, hpow]
      unfold lucasDelta at ih ⊢
      grind
    omega

theorem unit_pow_even {Q : Int} (hQ : Q = 1 ∨ Q = -1) : ∀ k : Nat, Q ^ (2 * k) = 1
  | 0 => by simp
  | k + 1 => by
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2, Int.pow_succ, Int.pow_succ, unit_pow_even hQ k]
    rcases hQ with rfl | rfl <;> decide

/-- **Fundamental Even-Index Identity:** for `Q = ±1`, `V(2k)^2 - 4 = Δ * U(2k)^2`. -/
theorem lucas_fundamental_id {P Q : Int} (hQ : Q = 1 ∨ Q = -1) (k : Nat) :
    lucasV P Q (2 * k) ^ 2 - 4 = lucasDelta P Q * lucasU P Q (2 * k) ^ 2 := by
  have h := lucas_fundamental_gen P Q (2 * k)
  rw [unit_pow_even hQ k] at h
  omega

/-- Addition formulas for `U` and `V`: `2 U_{m+n} = U_m V_n + V_m U_n` and `2 V_{m+n} = V_m V_n + Δ U_m U_n`. -/
theorem lucas_add_formula (P Q : Int) (m : Nat) : ∀ n : Nat,
    2 * lucasU P Q (m + n) = lucasU P Q m * lucasV P Q n + lucasV P Q m * lucasU P Q n ∧
    2 * lucasV P Q (m + n) = lucasV P Q m * lucasV P Q n + lucasDelta P Q * lucasU P Q m * lucasU P Q n
  | 0 => by simp [lucasU, lucasV]; omega
  | n + 1 => by
    have ⟨ihU, ihV⟩ := lucas_add_formula P Q m n
    have ⟨hUm, hVm⟩ := lucas_coupled_step P Q (m + n)
    have ⟨hUn, hVn⟩ := lucas_coupled_step P Q n
    have hidx : m + (n + 1) = (m + n) + 1 := by omega
    rw [hidx]
    constructor
    · have h4 : 4 * lucasU P Q (m + n + 1) =
                2 * (lucasU P Q m * lucasV P Q (n + 1) + lucasV P Q m * lucasU P Q (n + 1)) := by
        grind
      omega
    · have h4 : 4 * lucasV P Q (m + n + 1) =
                2 * (lucasV P Q m * lucasV P Q (n + 1) + lucasDelta P Q * lucasU P Q m * lucasU P Q (n + 1)) := by
        grind
      omega

/-- Doubling identity: `U(2n) = U(n) * V(n)`. -/
theorem lucasU_two_mul (P Q : Int) (n : Nat) :
    lucasU P Q (2 * n) = lucasU P Q n * lucasV P Q n := by
  have h := (lucas_add_formula P Q n n).1
  have h2 : n + n = 2 * n := by omega
  rw [h2] at h
  grind

/-- Quadrupling identity: `U(4k) = U(2k) * V(2k)`. -/
theorem lucasU_four_mul (P Q : Int) (k : Nat) :
    lucasU P Q (4 * k) = lucasU P Q (2 * k) * lucasV P Q (2 * k) := by
  have h := lucasU_two_mul P Q (2 * k)
  have h4 : 2 * (2 * k) = 4 * k := by omega
  rwa [h4] at h

/-- Even-step recurrence: `V(m + 4) = V(2) * V(m + 2) - Q^2 * V(m)`. -/
theorem lucasV_step_gen (P Q : Int) (m : Nat) :
    lucasV P Q (m + 4) = lucasV P Q 2 * lucasV P Q (m + 2) - Q * Q * lucasV P Q m := by
  have h2 : lucasV P Q 2 = P * P - 2 * Q := by simp [lucasV]; grind
  have h4 : lucasV P Q (m + 4) = P * lucasV P Q (m + 3) - Q * lucasV P Q (m + 2) := rfl
  have h3 : lucasV P Q (m + 3) = P * lucasV P Q (m + 2) - Q * lucasV P Q (m + 1) := rfl
  have h2m : lucasV P Q (m + 2) = P * lucasV P Q (m + 1) - Q * lucasV P Q m := rfl
  rw [h2, h4, h3]
  grind

/-- **Even-Index Recurrence (`Q = ±1`):** `V(2k + 2) = V(2) * V(2k) - V(2k - 2)` for `k ≥ 1`. -/
theorem lucasV_step {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {k : Nat} (hk : k ≥ 1) :
    lucasV P Q (2 * k + 2) = lucasV P Q 2 * lucasV P Q (2 * k) - lucasV P Q (2 * k - 2) := by
  have h := lucasV_step_gen P Q (2 * k - 2)
  have e1 : 2 * k - 2 + 4 = 2 * k + 2 := by omega
  have e2 : 2 * k - 2 + 2 = 2 * k := by omega
  have hQ2 : Q * Q = 1 := by rcases hQ with rfl | rfl <;> decide
  rw [e1, e2, hQ2, Int.one_mul] at h
  exact h

theorem lucasV_two (P Q : Int) : lucasV P Q 2 = P * P - 2 * Q := by
  simp [lucasV]; grind

-- ============================================================================
-- PART 3: EXACT MOD-4 PERIODICITY, POSITIVITY, AND COPRIMALITY
-- ============================================================================

theorem lucasV_two_mod4_evenP {P Q : Int} (hQ : Q = 1 ∨ Q = -1) (hP : P % 2 = 0) :
    lucasV P Q 2 % 4 = 2 := by
  rw [lucasV_two]
  have hP2 : (P * P) % 4 = 0 := by
    have : ∃ m : Int, P = 2 * m := ⟨P / 2, by omega⟩
    rcases this with ⟨m, rfl⟩
    have : (2 * m) * (2 * m) = 4 * (m * m) := by grind
    omega
  rcases hQ with rfl | rfl <;> omega

theorem lucasV_two_mod4_oddP {P Q : Int} (hQ : Q = 1 ∨ Q = -1) (hP : P % 2 ≠ 0) :
    lucasV P Q 2 % 4 = 3 := by
  rw [lucasV_two]
  have hP2 : (P * P) % 4 = 1 := by
    have : ∃ m : Int, P = 2 * m + 1 := ⟨P / 2, by omega⟩
    rcases this with ⟨m, rfl⟩
    have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by grind
    omega
  rcases hQ with rfl | rfl <;> omega

/-- **Mod-4 Periodicity (Even `P`):** `V(2k) ≡ 2 (mod 4)` for ALL `k`. -/
theorem lucasV_mod4_evenP {P Q : Int} (hQ : Q = 1 ∨ Q = -1) (hP : P % 2 = 0) :
    ∀ k : Nat, lucasV P Q (2 * k) % 4 = 2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => show (2 : Int) % 4 = 2; decide
    | 1 => exact lucasV_two_mod4_evenP hQ hP
    | k' + 2 =>
      have hstep := lucasV_step (P := P) hQ (k := k' + 1) (by omega)
      have e1 : 2 * (k' + 2) = 2 * (k' + 1) + 2 := by omega
      have e2 : 2 * (k' + 1) - 2 = 2 * k' := by omega
      rw [e1, hstep, e2]
      have hv2 := lucasV_two_mod4_evenP hQ hP
      have ih1 := ih (k' + 1) (by omega)
      have ih0 := ih k' (by omega)
      have hmul : (lucasV P Q 2 * lucasV P Q (2 * (k' + 1))) % 4 = 0 := by
        rw [Int.mul_emod, hv2, ih1]; decide
      omega

/-- **Mod-4 Periodicity (Odd `P`):** period 3 `(2, 3, 3, 2, 3, 3, ...)`. -/
theorem lucasV_mod4_oddP {P Q : Int} (hQ : Q = 1 ∨ Q = -1) (hP : P % 2 ≠ 0) :
    ∀ k : Nat, lucasV P Q (2 * k) % 4 = if k % 3 = 0 then 2 else 3 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => show (2 : Int) % 4 = if 0 % 3 = 0 then 2 else 3; decide
    | 1 =>
      simp only [Nat.one_mod, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact lucasV_two_mod4_oddP hQ hP
    | k' + 2 =>
      have hstep := lucasV_step (P := P) hQ (k := k' + 1) (by omega)
      have e1 : 2 * (k' + 2) = 2 * (k' + 1) + 2 := by omega
      have e2 : 2 * (k' + 1) - 2 = 2 * k' := by omega
      rw [e1, hstep, e2]
      have hv2 := lucasV_two_mod4_oddP hQ hP
      have ih1 := ih (k' + 1) (by omega)
      have ih0 := ih k' (by omega)
      have hrem : k' % 3 = 0 ∨ k' % 3 = 1 ∨ k' % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2
      · have c1 : (k' + 1) % 3 ≠ 0 := by omega
        have c2 : (k' + 2) % 3 ≠ 0 := by omega
        simp only [h0, c1, c2, ↓reduceIte] at ih0 ih1 ⊢
        have hmul : (lucasV P Q 2 * lucasV P Q (2 * (k' + 1))) % 4 = 1 := by
          rw [Int.mul_emod, hv2, ih1]; decide
        omega
      · have c0 : k' % 3 ≠ 0 := by omega
        have c1 : (k' + 1) % 3 ≠ 0 := by omega
        have c2 : (k' + 2) % 3 = 0 := by omega
        simp only [c0, c1, c2, ↓reduceIte] at ih0 ih1 ⊢
        have hmul : (lucasV P Q 2 * lucasV P Q (2 * (k' + 1))) % 4 = 1 := by
          rw [Int.mul_emod, hv2, ih1]; decide
        omega
      · have c0 : k' % 3 ≠ 0 := by omega
        have c1 : (k' + 1) % 3 = 0 := by omega
        have c2 : (k' + 2) % 3 ≠ 0 := by omega
        simp only [c0, c1, c2, ↓reduceIte] at ih0 ih1 ⊢
        have hmul : (lucasV P Q 2 * lucasV P Q (2 * (k' + 1))) % 4 = 2 := by
          rw [Int.mul_emod, hv2, ih1]; decide
        omega

/-- **`4 ∤ V(2k)` unconditionally for all `k`!** -/
theorem lucasV_not_dvd_four {P Q : Int} (hQ : Q = 1 ∨ Q = -1) (k : Nat) :
    ¬ ((4 : Int) ∣ lucasV P Q (2 * k)) := by
  intro hd
  have hmod : lucasV P Q (2 * k) % 4 = 0 := Int.emod_eq_zero_of_dvd hd
  by_cases hP : P % 2 = 0
  · have := lucasV_mod4_evenP hQ hP k; omega
  · have := lucasV_mod4_oddP hQ hP k; split at this <;> omega

/-- Exact lower bound `V(2) ≥ 3` (and `V(2) ≥ 6` if `P` is even) for every real-quadratic `(P, Q)`. -/
theorem lucasV_two_ge_three {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0) :
    lucasV P Q 2 ≥ 3 := by
  rw [lucasV_two]
  unfold lucasDelta at hΔ
  rcases hQ with rfl | rfl
  · have hP3 : P ≥ 3 := by
      by_cases h : P ≥ 3
      · exact h
      · exfalso
        have : P = 1 ∨ P = 2 := by omega
        rcases this with rfl | rfl <;> omega
    have hsq : P * P ≥ 3 * 3 := Int.mul_le_mul hP3 hP3 (by omega) (by omega)
    omega
  · have : P * P ≥ 1 := Int.mul_le_mul hP hP (by omega) (by omega)
    omega

theorem lucasV_two_ge_six_of_evenP {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1)
    (hΔ : lucasDelta P Q > 0) (heven : P % 2 = 0) : lucasV P Q 2 ≥ 6 := by
  rw [lucasV_two]
  unfold lucasDelta at hΔ
  rcases hQ with rfl | rfl
  · have hP4 : P ≥ 4 := by
      by_cases h : P ≥ 4
      · exact h
      · exfalso
        have : P = 2 := by omega
        subst this; omega
    have hsq : P * P ≥ 4 * 4 := Int.mul_le_mul hP4 hP4 (by omega) (by omega)
    omega
  · have hP2 : P ≥ 2 := by omega
    have hsq : P * P ≥ 2 * 2 := Int.mul_le_mul hP2 hP2 (by omega) (by omega)
    omega

/-- Strict monotonicity `V(2k) < V(2k + 2)` and lower bound `V(2k) ≥ 2` for all `k`. -/
theorem lucasV_even_step_gt {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0) :
    ∀ k : Nat, lucasV P Q (2 * k) ≥ 2 ∧ lucasV P Q (2 * k) < lucasV P Q (2 * (k + 1))
  | 0 => by
    have hv2 := lucasV_two_ge_three hP hQ hΔ
    exact ⟨by show (2 : Int) ≥ 2; omega, by show (2 : Int) < lucasV P Q 2; omega⟩
  | k + 1 => by
    have ⟨hge, hlt⟩ := lucasV_even_step_gt hP hQ hΔ k
    have hv2 := lucasV_two_ge_three hP hQ hΔ
    have hstep := lucasV_step (P := P) hQ (k := k + 1) (by omega)
    have e1 : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
    have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
    rw [e1, hstep, e2]
    have hmul : lucasV P Q 2 * lucasV P Q (2 * (k + 1)) ≥ 3 * lucasV P Q (2 * (k + 1)) :=
      Int.mul_le_mul_of_nonneg_right hv2 (by omega)
    exact ⟨by omega, by omega⟩

theorem lucasV_even_mono {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0) :
    ∀ {a b : Nat}, a ≤ b → lucasV P Q (2 * a) ≤ lucasV P Q (2 * b) := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; exact Int.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]; exact Int.le_refl _
    · have h1 := ih (by omega)
      have h2 := (lucasV_even_step_gt hP hQ hΔ b).2
      omega

theorem lucasV_even_pos {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    (k : Nat) : lucasV P Q (2 * k) > 0 := by
  have := (lucasV_even_step_gt hP hQ hΔ k).1; omega

/-- Fundamental relation between `(N_k, D_k)` and `V(2k)`: `(2 / D_k) * N_k = V(2k)` (as integers). -/
theorem lucasV_eq_scale_N {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    (k : Nat) :
    (if P % 2 = 0 ∨ k % 3 = 0 then (2 : Int) * (lucasN P Q k : Int) else (lucasN P Q k : Int)) =
    lucasV P Q (2 * k) := by
  have hpos := lucasV_even_pos hP hQ hΔ k
  unfold lucasN
  by_cases hc : P % 2 = 0 ∨ k % 3 = 0
  · simp only [hc, ↓reduceIte]
    have hmod4 : lucasV P Q (2 * k) % 4 = 2 := by
      by_cases hPe : P % 2 = 0
      · exact lucasV_mod4_evenP hQ hPe k
      · have hk3 : k % 3 = 0 := by rcases hc with h | h; exact absurd h hPe; exact h
        have hm := lucasV_mod4_oddP hQ hPe k
        simpa [hk3] using hm
    have hdiv_nn : lucasV P Q (2 * k) / 2 ≥ 0 := by omega
    rw [Int.natAbs_of_nonneg hdiv_nn]; omega
  · simp only [hc, ↓reduceIte]
    rw [Int.natAbs_of_nonneg (by omega)]

/-- `D_k = 1 ∨ D_k = 2`. -/
theorem lucasD_cases (P : Int) (k : Nat) : lucasD P k = 1 ∨ lucasD P k = 2 := by
  unfold lucasD; split <;> simp

/-- `N_k` is ALWAYS odd! -/
theorem lucasN_odd {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0) (k : Nat) :
    lucasN P Q k % 2 = 1 := by
  have hpos := lucasV_even_pos hP hQ hΔ k
  unfold lucasN
  by_cases hPe : P % 2 = 0
  · have hc : P % 2 = 0 ∨ k % 3 = 0 := Or.inl hPe
    simp only [hc, ↓reduceIte]
    have hm := lucasV_mod4_evenP hQ hPe k
    have hnn : lucasV P Q (2 * k) / 2 ≥ 0 := by omega
    have hcast : ((lucasV P Q (2 * k) / 2).natAbs : Int) = lucasV P Q (2 * k) / 2 := Int.natAbs_of_nonneg hnn
    omega
  · have hm := lucasV_mod4_oddP hQ hPe k
    by_cases hk3 : k % 3 = 0
    · have hc : P % 2 = 0 ∨ k % 3 = 0 := Or.inr hk3
      simp only [hc, ↓reduceIte]
      simp only [hk3, ↓reduceIte] at hm
      have hnn : lucasV P Q (2 * k) / 2 ≥ 0 := by omega
      have hcast : ((lucasV P Q (2 * k) / 2).natAbs : Int) = lucasV P Q (2 * k) / 2 := Int.natAbs_of_nonneg hnn
      omega
    · have hc : ¬ (P % 2 = 0 ∨ k % 3 = 0) := fun h => h.elim hPe hk3
      simp only [hc, ↓reduceIte]
      simp only [hk3, ↓reduceIte] at hm
      have hcast : ((lucasV P Q (2 * k)).natAbs : Int) = lucasV P Q (2 * k) := Int.natAbs_of_nonneg (by omega)
      omega

/-- `N_k ≥ 3` (hence `N_k > D_k`) for EVERY `k ≥ 1`! -/
theorem lucasN_ge_three {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    {k : Nat} (hk : k ≥ 1) : lucasN P Q k ≥ 3 := by
  have hv2 := lucasV_two_ge_three hP hQ hΔ
  have hpos := lucasV_even_pos hP hQ hΔ k
  have hge_v2 : lucasV P Q (2 * k) ≥ lucasV P Q 2 := lucasV_even_mono hP hQ hΔ (a := 1) (b := k) hk
  unfold lucasN
  by_cases hPe : P % 2 = 0
  · have hc : P % 2 = 0 ∨ k % 3 = 0 := Or.inl hPe
    simp only [hc, ↓reduceIte]
    have hv6 := lucasV_two_ge_six_of_evenP hP hQ hΔ hPe
    have hnn : lucasV P Q (2 * k) / 2 ≥ 3 := by omega
    have hcast : ((lucasV P Q (2 * k) / 2).natAbs : Int) = lucasV P Q (2 * k) / 2 := Int.natAbs_of_nonneg (by omega)
    omega
  · by_cases hk3 : k % 3 = 0
    · have hc : P % 2 = 0 ∨ k % 3 = 0 := Or.inr hk3
      simp only [hc, ↓reduceIte]
      have hk_ge3 : k ≥ 3 := by omega
      have hge_v6 : lucasV P Q (2 * k) ≥ lucasV P Q 6 := lucasV_even_mono hP hQ hΔ (a := 3) (b := k) hk_ge3
      -- `V_4 = V_2^2 - 2 ≥ 7`, `V_6 = V_2 * V_4 - V_2 ≥ 3 * 6 = 18`!
      have hv4_eq : lucasV P Q 4 = lucasV P Q 2 * lucasV P Q 2 - 2 := by
        have h := lucasV_step (P := P) hQ (k := 1) (by omega)
        simpa [lucasV] using h
      have hv6_eq : lucasV P Q 6 = lucasV P Q 2 * lucasV P Q 4 - lucasV P Q 2 := by
        have h := lucasV_step (P := P) hQ (k := 2) (by omega)
        simpa using h
      have hv2_sq : lucasV P Q 2 * lucasV P Q 2 ≥ 3 * 3 := Int.mul_le_mul hv2 hv2 (by omega) (by omega)
      have hv4_ge7 : lucasV P Q 4 ≥ 7 := by omega
      have hv6_mul : lucasV P Q 2 * (lucasV P Q 4 - 1) ≥ 3 * 6 :=
        Int.mul_le_mul hv2 (by omega) (by omega) (by omega)
      have hv6_ge18 : lucasV P Q 6 ≥ 18 := by
        have : lucasV P Q 2 * lucasV P Q 4 - lucasV P Q 2 = lucasV P Q 2 * (lucasV P Q 4 - 1) := by grind
        omega
      have hcast : ((lucasV P Q (2 * k) / 2).natAbs : Int) = lucasV P Q (2 * k) / 2 := Int.natAbs_of_nonneg (by omega)
      omega
    · have hc : ¬ (P % 2 = 0 ∨ k % 3 = 0) := fun h => h.elim hPe hk3
      simp only [hc, ↓reduceIte]
      have hcast : ((lucasV P Q (2 * k)).natAbs : Int) = lucasV P Q (2 * k) := Int.natAbs_of_nonneg (by omega)
      omega

theorem lucasD_lt_lucasN {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    {k : Nat} (hk : k ≥ 1) : lucasD P k < lucasN P Q k := by
  have hN := lucasN_ge_three hP hQ hΔ hk
  rcases lucasD_cases P k with hD | hD <;> omega

theorem lucasD_pos (P : Int) (k : Nat) : lucasD P k > 0 := by
  rcases lucasD_cases P k with h | h <;> omega

/-- `gcd(N_k, D_k) = 1`. -/
theorem lucasN_coprime_D {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    (k : Nat) : Nat.gcd (lucasN P Q k) (lucasD P k) = 1 := by
  have hodd := lucasN_odd hP hQ hΔ k
  rcases lucasD_cases P k with hD | hD
  · rw [hD]; exact Nat.gcd_one_right _
  · rw [hD, Nat.gcd_comm]
    exact isPrime_two.coprime_of_not_dvd (fun hd => by omega)

/-- Exact scaled difference identity: `c * (N_k^2 - D_k^2) = Δ * U(2k)^2` where `c = 4` (if `D_k = 1`) or `1` (if `D_k = 2`). -/
theorem lucasN_sq_sub_D_sq_eq {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    {k : Nat} (hk : k ≥ 1) :
    (if lucasD P k = 1 then 4 else 1) * ((lucasN P Q k ^ 2 - lucasD P k ^ 2 : Nat) : Int) =
    lucasDelta P Q * lucasU P Q (2 * k) ^ 2 := by
  have hlt := lucasD_lt_lucasN hP hQ hΔ hk
  have hsq_le : lucasD P k ^ 2 ≤ lucasN P Q k ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [Int.ofNat_sub hsq_le, Int.natCast_pow, Int.natCast_pow]
  have hid := lucas_fundamental_id (P := P) hQ k
  have hscale := lucasV_eq_scale_N hP hQ hΔ k
  unfold lucasD at hlt hsq_le ⊢
  by_cases hc : P % 2 = 0 ∨ k % 3 = 0
  · simp only [hc, ↓reduceIte] at hscale ⊢
    rw [← hid, ← hscale]; grind
  · simp only [hc, ↓reduceIte, show (2 : Nat) ≠ 1 by decide] at hscale ⊢
    rw [← hid, ← hscale]; grind

/-- `gcd(N_k, 2 * Δ) = 1`. -/
theorem lucasN_coprime_two_delta {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    {k : Nat} (hk : k ≥ 1) : Nat.gcd (lucasN P Q k) (2 * (lucasDelta P Q).natAbs) = 1 := by
  have hodd := lucasN_odd hP hQ hΔ k
  have hcop2 : Nat.gcd (lucasN P Q k) 2 = 1 := by
    rw [Nat.gcd_comm]
    exact isPrime_two.coprime_of_not_dvd (fun hd => by omega)
  have hcopΔ : Nat.gcd (lucasN P Q k) (lucasDelta P Q).natAbs = 1 := by
    by_cases h1 : Nat.gcd (lucasN P Q k) (lucasDelta P Q).natAbs = 1
    · exact h1
    · exfalso
      let g := Nat.gcd (lucasN P Q k) (lucasDelta P Q).natAbs
      have hg_pos : g > 0 := Nat.gcd_pos_of_pos_right _ (by omega)
      have hg2 : g ≥ 2 := by omega
      let p := minFac g
      have hp : IsPrime p := minFac_isPrime hg2
      have hpg : p ∣ g := minFac_dvd hg2
      have hpN : p ∣ lucasN P Q k := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpΔ : p ∣ (lucasDelta P Q).natAbs := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp_ne2 : p ≠ 2 := fun h2 => by rw [h2] at hpN; omega
      have hpN_int : (p : Int) ∣ (lucasN P Q k : Int) := Int.ofNat_dvd.mpr hpN
      have hpΔ_int : (p : Int) ∣ lucasDelta P Q := Int.ofNat_dvd_left.mpr hpΔ
      have hdiff := lucasN_sq_sub_D_sq_eq hP hQ hΔ hk
      have hlt := lucasD_lt_lucasN hP hQ hΔ hk
      have hsq_le : lucasD P k ^ 2 ≤ lucasN P Q k ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have hpc : ¬ ((p : Int) ∣ (if lucasD P k = 1 then (4 : Int) else 1)) := by
        split
        · intro h4
          have h4n : p ∣ 4 := Int.ofNat_dvd.mp h4
          have h2p : p ∣ 2 := hp.dvd_pow (k := 2) h4n
          rcases isPrime_two.2 p h2p with h1' | h2
          · have := hp.1; omega
          · exact hp_ne2 h2
        · intro h1'
          have h1n : p ∣ 1 := Int.ofNat_dvd.mp h1'
          have := Nat.le_of_dvd Nat.zero_lt_one h1n; have := hp.1; omega
      have hp_lhs : (p : Int) ∣ (if lucasD P k = 1 then (4 : Int) else 1) * ((lucasN P Q k ^ 2 - lucasD P k ^ 2 : Nat) : Int) := by
        rw [hdiff]; exact Int.dvd_trans hpΔ_int (Int.dvd_mul_right _ _)
      have hp_sub : (p : Int) ∣ ((lucasN P Q k ^ 2 - lucasD P k ^ 2 : Nat) : Int) := by
        rcases hp.dvd_mul_int hp_lhs with h1' | h2
        · exact absurd h1' hpc
        · exact h2
      rw [Int.ofNat_sub hsq_le, Int.natCast_pow, Int.natCast_pow] at hp_sub
      have hpN2 : (p : Int) ∣ (lucasN P Q k : Int) ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_trans hpN_int (Int.dvd_mul_right _ _)
      have hpD2 : (p : Int) ∣ (lucasD P k : Int) ^ 2 := by
        have : ((lucasD P k : Int) ^ 2) = (lucasN P Q k : Int) ^ 2 - ((lucasN P Q k : Int) ^ 2 - (lucasD P k : Int) ^ 2) := by omega
        rw [this]; exact Int.dvd_sub hpN2 hp_sub
      have hpD : (p : Int) ∣ (lucasD P k : Int) := hp.dvd_pow_int hpD2
      have hpDn : p ∣ lucasD P k := Int.ofNat_dvd.mp hpD
      rcases lucasD_cases P k with hD1 | hD2
      · rw [hD1] at hpDn; have := Nat.le_of_dvd Nat.zero_lt_one hpDn; have := hp.1; omega
      · rw [hD2] at hpDn
        rcases isPrime_two.2 p hpDn with h1' | h2
        · have := hp.1; omega
        · exact hp_ne2 h2
  exact nat_coprime_mul_right hcop2 hcopΔ

/-- When `D_k = 1`, `N_k` is odd so `8 ∣ (N_k^2 - 1)` (hence `2 ∤ P(N_k^2 - 1)`!). -/
theorem lucasN_sq_sub_one_dvd_eight {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1)
    (hΔ : lucasDelta P Q > 0) (k : Nat) (_hD : lucasD P k = 1) :
    8 ∣ (lucasN P Q k ^ 2 - 1) := by
  have hodd := lucasN_odd hP hQ hΔ k
  let m := lucasN P Q k / 2
  have hN : lucasN P Q k = 2 * m + 1 := by omega
  rw [hN]
  have hcalc : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have h1 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by
      rw [Nat.pow_two]; grind
    omega
  rw [hcalc]
  have heven : 2 ∣ m * (m + 1) := by
    by_cases hm : m % 2 = 0
    · refine ⟨(m / 2) * (m + 1), ?_⟩
      have hm_eq : m = 2 * (m / 2) := by omega
      calc m * (m + 1) = (2 * (m / 2)) * (m + 1) := by rw [← hm_eq]
        _ = 2 * ((m / 2) * (m + 1)) := Nat.mul_assoc _ _ _
    · refine ⟨m * ((m + 1) / 2), ?_⟩
      have hm1_eq : m + 1 = 2 * ((m + 1) / 2) := by omega
      calc m * (m + 1) = m * (2 * ((m + 1) / 2)) := by rw [← hm1_eq]
        _ = 2 * (m * ((m + 1) / 2)) := by rw [Nat.mul_left_comm]
  rcases heven with ⟨t, ht⟩
  exact ⟨t, by omega⟩

/-- **Unitary Part Divides Odd Radical:** `P(N_k^2 - D_k^2) ∣ radOdd(Δ)` for ALL `k ≥ 1`. -/
theorem lucasN_sq_sub_D_sq_unitary_dvd_radOdd {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1)
    (hΔ : lucasDelta P Q > 0) {k : Nat} (hk : k ≥ 1) :
    unitaryPart (lucasN P Q k ^ 2 - lucasD P k ^ 2) ∣ radOdd (lucasDelta P Q).natAbs := by
  have hlt := lucasD_lt_lucasN hP hQ hΔ hk
  have hdiff_pos : lucasN P Q k ^ 2 - lucasD P k ^ 2 > 0 := by
    rw [Nat.pow_two, Nat.pow_two]
    have : lucasD P k * lucasD P k < lucasN P Q k * lucasN P Q k :=
      Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  have hu_pos : unitaryPart (lucasN P Q k ^ 2 - lucasD P k ^ 2) > 0 := unitaryPart_pos hdiff_pos
  have hr_pos : radOdd (lucasDelta P Q).natAbs > 0 := radOdd_pos (by omega)
  apply squarefree_dvd_of_prime_imp hu_pos hr_pos
  · exact fun p hp => unitaryPart_squarefree hdiff_pos hp
  · intro p hp hpu
    have ⟨hp_dvd, hp2_nd⟩ := (prime_dvd_unitaryPart_iff hdiff_pos hp).mp hpu
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      rcases lucasD_cases P k with hD1 | hD2
      · have h8 := lucasN_sq_sub_one_dvd_eight hP hQ hΔ k hD1
        rw [hD1, Nat.one_pow] at hp2_nd
        exact hp2_nd (Nat.dvd_trans (by decide : 2 ^ 2 ∣ 8) h8)
      · have hodd := lucasN_odd hP hQ hΔ k
        rw [hD2] at hp_dvd
        have hsq_odd : lucasN P Q k ^ 2 % 2 = 1 := by
          rw [Nat.pow_two, Nat.mul_mod, hodd]
        have : (lucasN P Q k ^ 2 - 2 ^ 2) % 2 = 1 := by
          have hge4 : lucasN P Q k ^ 2 ≥ 4 := by
            have := lucasN_ge_three hP hQ hΔ hk
            rw [Nat.pow_two]; have : lucasN P Q k * lucasN P Q k ≥ 3 * 3 := Nat.mul_le_mul this this; omega
          omega
        omega
    rw [prime_dvd_radOdd_iff (by omega) hp]
    refine ⟨hp_ne2, ?_⟩
    -- From `c * (N^2 - D^2) = Δ * U^2`, if `p ∤ Δ` then `p ∣ U` so `p^2 ∣ c*(N^2 - D^2)` and `p^2 ∣ N^2 - D^2`!
    by_cases hpΔ_dvd : p ∣ (lucasDelta P Q).natAbs
    · exact hpΔ_dvd
    · exfalso
      have hdiff_eq := lucasN_sq_sub_D_sq_eq hP hQ hΔ hk
      have hp_rhs : (p : Int) ∣ lucasDelta P Q * lucasU P Q (2 * k) ^ 2 := by
        rw [← hdiff_eq]
        exact Int.dvd_trans (Int.ofNat_dvd.mpr hp_dvd) (Int.dvd_mul_left _ _)
      have hpU2 : (p : Int) ∣ lucasU P Q (2 * k) ^ 2 := by
        rcases hp.dvd_mul_int hp_rhs with h1 | h2
        · exact absurd (Int.ofNat_dvd_left.mp h1) hpΔ_dvd
        · exact h2
      have hpU : (p : Int) ∣ lucasU P Q (2 * k) := hp.dvd_pow_int hpU2
      have hp2_U2 : ((p ^ 2 : Nat) : Int) ∣ lucasU P Q (2 * k) ^ 2 := by
        rcases hpU with ⟨t, ht⟩
        refine ⟨t * t, ?_⟩
        rw [ht, Int.natCast_pow]; grind
      have hp2_lhs : ((p ^ 2 : Nat) : Int) ∣ (if lucasD P k = 1 then (4 : Int) else 1) * ((lucasN P Q k ^ 2 - lucasD P k ^ 2 : Nat) : Int) := by
        rw [hdiff_eq]; exact Int.dvd_trans hp2_U2 (Int.dvd_mul_left _ _)
      have hp2_nat : p ^ 2 ∣ (if lucasD P k = 1 then 4 else 1) * (lucasN P Q k ^ 2 - lucasD P k ^ 2) := by
        by_cases hD1 : lucasD P k = 1
        · simp only [hD1, ↓reduceIte] at hp2_lhs ⊢
          exact Int.ofNat_dvd.mp (by simpa using hp2_lhs)
        · simp only [hD1, ↓reduceIte] at hp2_lhs ⊢
          exact Int.ofNat_dvd.mp (by simpa using hp2_lhs)
      have hcop_c : Nat.gcd (p ^ 2) (if lucasD P k = 1 then 4 else 1) = 1 := by
        have hp_cop2 : Nat.gcd p 2 = 1 := hp.coprime_of_not_dvd (fun h => by
          rcases isPrime_two.2 p h with h1 | h2
          · have := hp.1; omega
          · exact hp_ne2 h2)
        split
        · exact nat_coprime_pow_both hp_cop2 2 2
        · exact Nat.gcd_one_right _
      exact hp2_nd (nat_dvd_of_dvd_mul_left hcop_c hp2_nat)

/-- `Δ = P^2 - 4Q > 0` with `P ≥ 1, Q = ±1` is NEVER a perfect square! -/
theorem lucasDelta_non_square {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1)
    (hΔ : lucasDelta P Q > 0) : ¬ ∃ m : Int, m * m = lucasDelta P Q := by
  intro ⟨m, hm⟩
  unfold lucasDelta at hm hΔ
  let a : Int := (m.natAbs : Int)
  have ha_sq : a * a = m * m := by
    have : m = a ∨ m = -a := by omega
    rcases this with h | h
    · rw [h]
    · rw [h]; grind
  have ha_pos : a ≥ 1 := by
    by_cases h : a ≥ 1
    · exact h
    · exfalso
      have ha0 : a = 0 := by omega
      rw [ha0] at ha_sq; omega
  rcases hQ with rfl | rfl
  · have hfac : (P - a) * (P + a) = 4 := by grind
    have hma_pos : P - a ≥ 1 := by
      by_cases h : P - a ≥ 1
      · exact h
      · exfalso
        have : (P - a) * (P + a) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    have hpa_le : P + a ≤ 4 := by
      have : 1 * (P + a) ≤ (P - a) * (P + a) := Int.mul_le_mul_of_nonneg_right hma_pos (by omega)
      omega
    have hcases : (P = 2 ∧ a = 1) ∨ (P = 3 ∧ a = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hfac; omega)
  · have hfac : (a - P) * (a + P) = 4 := by grind
    have hmp_pos : a - P ≥ 1 := by
      by_cases h : a - P ≥ 1
      · exact h
      · exfalso
        have : (a - P) * (a + P) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    have hap_le : a + P ≤ 4 := by
      have : 1 * (a + P) ≤ (a - P) * (a + P) := Int.mul_le_mul_of_nonneg_right hmp_pos (by omega)
      omega
    have hcases : (a = 2 ∧ P = 1) ∨ (a = 3 ∧ P = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hfac; omega)

-- ============================================================================
-- PART 4: EXACT FIBONACCI `5 ∣ k` BONUS LEMMA (`5^3 ∣ 5 F_{2k}^2`, `P(N_k^2 - D_k^2) = 1`)
-- ============================================================================

theorem fib_step_five (n : Nat) : fib (n + 5) = 5 * fib (n + 1) + 3 * fib n := by
  unfold fib
  have h5 : lucasU 1 (-1) (n + 5) = lucasU 1 (-1) (n + 4) + lucasU 1 (-1) (n + 3) := by
    show 1 * lucasU 1 (-1) (n + 4) - (-1) * lucasU 1 (-1) (n + 3) = _; omega
  have h4 : lucasU 1 (-1) (n + 4) = lucasU 1 (-1) (n + 3) + lucasU 1 (-1) (n + 2) := by
    show 1 * lucasU 1 (-1) (n + 3) - (-1) * lucasU 1 (-1) (n + 2) = _; omega
  have h3 : lucasU 1 (-1) (n + 3) = lucasU 1 (-1) (n + 2) + lucasU 1 (-1) (n + 1) := by
    show 1 * lucasU 1 (-1) (n + 2) - (-1) * lucasU 1 (-1) (n + 1) = _; omega
  have h2 : lucasU 1 (-1) (n + 2) = lucasU 1 (-1) (n + 1) + lucasU 1 (-1) n := by
    show 1 * lucasU 1 (-1) (n + 1) - (-1) * lucasU 1 (-1) n = _; omega
  omega

theorem fib_five_mul_dvd : ∀ m : Nat, (5 : Int) ∣ fib (5 * m)
  | 0 => ⟨0, by decide⟩
  | m + 1 => by
    have h5 : 5 * (m + 1) = 5 * m + 5 := by omega
    rw [h5, fib_step_five]
    rcases fib_five_mul_dvd m with ⟨t, ht⟩
    exact ⟨fib (5 * m + 1) + 3 * t, by omega⟩

/-- **Fibonacci `5 ∣ k` Bonus Lemma (Part 1):** `5 ∣ k → 5^3 ∣ (5 * F_{2k}^2)`. -/
theorem fib_five_dvd_cube {k : Nat} (hk5 : 5 ∣ k) : (125 : Int) ∣ 5 * fib (2 * k) ^ 2 := by
  rcases hk5 with ⟨m, rfl⟩
  have heq : 2 * (5 * m) = 5 * (2 * m) := by omega
  rw [heq]
  rcases fib_five_mul_dvd (2 * m) with ⟨t, ht⟩
  exact ⟨t * t, by rw [ht]; grind⟩

/-- **Fibonacci `5 ∣ k` Bonus Lemma (Part 2):** `5 ∣ k → P(N_k^2 - D_k^2) = 1` identically! -/
theorem fib_unitaryPart_eq_one_of_five_dvd {k : Nat} (hk : k ≥ 1) (hk5 : 5 ∣ k) :
    unitaryPart (lucasN 1 (-1) k ^ 2 - lucasD 1 k ^ 2) = 1 := by
  have hlt := lucasD_lt_lucasN (P := 1) (Q := -1) (by omega) (Or.inr rfl) (by decide) hk
  have hdiff_pos : lucasN 1 (-1) k ^ 2 - lucasD 1 k ^ 2 > 0 := by
    rw [Nat.pow_two, Nat.pow_two]
    have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
  have hdvd_rad := lucasN_sq_sub_D_sq_unitary_dvd_radOdd (P := 1) (Q := -1) (by omega) (Or.inr rfl) (by decide) hk
  have hrad5 : radOdd (lucasDelta 1 (-1)).natAbs = 5 := radOdd_five
  rw [hrad5] at hdvd_rad
  apply unitaryPart_eq_one_of_no_prime hdiff_pos
  intro p hp hpu
  have hp5 : p ∣ 5 := Nat.dvd_trans hpu hdvd_rad
  rcases isPrime_five.2 p hp5 with h1 | h5
  · have := hp.1; omega
  · subst h5
    have hp2_nd := ((prime_dvd_unitaryPart_iff hdiff_pos hp).mp hpu).2
    have hdiff_eq := lucasN_sq_sub_D_sq_eq (P := 1) (Q := -1) (by omega) (Or.inr rfl) (by decide) hk
    have h125 := fib_five_dvd_cube hk5
    have hdelta5 : lucasDelta 1 (-1) = 5 := rfl
    rw [hdelta5] at hdiff_eq
    have h125_lhs : (125 : Int) ∣ (if lucasD 1 k = 1 then (4 : Int) else 1) * ((lucasN 1 (-1) k ^ 2 - lucasD 1 k ^ 2 : Nat) : Int) := by
      rw [hdiff_eq]; exact h125
    have h25_nat : 5 ^ 2 ∣ (if lucasD 1 k = 1 then 4 else 1) * (lucasN 1 (-1) k ^ 2 - lucasD 1 k ^ 2) := by
      have h25_int : ((5 ^ 2 : Nat) : Int) ∣ (if lucasD 1 k = 1 then (4 : Int) else 1) * ((lucasN 1 (-1) k ^ 2 - lucasD 1 k ^ 2 : Nat) : Int) :=
        Int.dvd_trans (by decide : ((5 ^ 2 : Nat) : Int) ∣ 125) h125_lhs
      by_cases hD1 : lucasD 1 k = 1
      · simp only [hD1, ↓reduceIte] at h25_int ⊢
        exact Int.ofNat_dvd.mp (by simpa using h25_int)
      · simp only [hD1, ↓reduceIte] at h25_int ⊢
        exact Int.ofNat_dvd.mp (by simpa using h25_int)
    have hcop : Nat.gcd (5 ^ 2) (if lucasD 1 k = 1 then 4 else 1) = 1 := by
      split <;> decide
    exact hp2_nd (nat_dvd_of_dvd_mul_left hcop h25_nat)

-- ============================================================================
-- PART 5: BINET FORMULA AND REAL-FIELD LOG BOUNDS OVER `[RealLogField R]`
-- ============================================================================

section RealBinet

variable {R : Type} [RealLogField R]
open RealLogField

/-- Fundamental real quadratic root `α = (P + √Δ) / 2`. -/
def lucasAlpha (P Q : Int) : R :=
  (ofIntR P + RealLogField.sqrt (ofIntR (lucasDelta P Q))) / ofNatR 2

/-- Conjugate root `β = (P - √Δ) / 2`. -/
def lucasBeta (P Q : Int) : R :=
  (ofIntR P - RealLogField.sqrt (ofIntR (lucasDelta P Q))) / ofNatR 2

/-- Golden ratio `φ = (1 + √5) / 2 = lucasAlpha 1 (-1)`. -/
def phiR : R := lucasAlpha 1 (-1)

theorem lucasAlpha_add_beta (P Q : Int) :
    lucasAlpha (R := R) P Q + lucasBeta P Q = ofIntR P := by
  unfold lucasAlpha lucasBeta
  rw [div_add_div_same]
  have hnum : (ofIntR (R := R) P + RealLogField.sqrt (ofIntR (lucasDelta P Q))) +
              (ofIntR P - RealLogField.sqrt (ofIntR (lucasDelta P Q))) =
              ofIntR P * ofNatR 2 := by
    rw [RealLogField.sub_eq_add_neg]
    have e1 : (ofIntR (R := R) P + RealLogField.sqrt (ofIntR (lucasDelta P Q))) +
              (ofIntR P + -RealLogField.sqrt (ofIntR (lucasDelta P Q))) =
              (ofIntR P + ofIntR P) + (RealLogField.sqrt (ofIntR (lucasDelta P Q)) +
                -RealLogField.sqrt (ofIntR (lucasDelta P Q))) := by ac_rfl
    rw [e1, RealLogField.add_neg_cancel, add_zero']
    have h2 : ofNatR (R := R) 2 = 1 + 1 := by
      rw [← ofNatR_one, ← ofNatR_add]
    rw [h2, RealLogField.left_distrib, mul_one']
  rw [hnum, mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 2 > 0)))]

theorem lucasAlpha_mul_beta {P Q : Int} (hΔ : lucasDelta P Q > 0) :
    lucasAlpha (R := R) P Q * lucasBeta P Q = ofIntR Q := by
  unfold lucasAlpha lucasBeta
  have h2ne : ofNatR (R := R) 2 ≠ 0 := ne_of_gt (ofNatR_pos (by decide : 2 > 0))
  have h4ne : ofNatR (R := R) 4 ≠ 0 := ne_of_gt (ofNatR_pos (by decide : 4 > 0))
  have hΔnn : (0 : R) ≤ ofIntR (lucasDelta P Q) := by
    rw [← ofNatR_zero]; exact ofIntR_le (by omega)
  have hsq : RealLogField.sqrt (ofIntR (R := R) (lucasDelta P Q)) *
             RealLogField.sqrt (ofIntR (lucasDelta P Q)) = ofIntR (lucasDelta P Q) :=
    RealLogField.sqrt_sq _ hΔnn
  have hdiff : (ofIntR (R := R) P + RealLogField.sqrt (ofIntR (lucasDelta P Q))) *
               (ofIntR P - RealLogField.sqrt (ofIntR (lucasDelta P Q))) =
               ofIntR P * ofIntR P - ofIntR (lucasDelta P Q) := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
        RealLogField.left_distrib, right_distrib', right_distrib',
        mul_neg', mul_neg', hsq]
    have e : (ofIntR (R := R) P * ofIntR P + RealLogField.sqrt (ofIntR (lucasDelta P Q)) * ofIntR P) +
             (-(ofIntR P * RealLogField.sqrt (ofIntR (lucasDelta P Q))) + -ofIntR (lucasDelta P Q)) =
             (ofIntR P * ofIntR P + -ofIntR (lucasDelta P Q)) +
             (ofIntR P * RealLogField.sqrt (ofIntR (lucasDelta P Q)) +
               -(ofIntR P * RealLogField.sqrt (ofIntR (lucasDelta P Q)))) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, add_zero']
  have h4Q : ofIntR (R := R) P * ofIntR P - ofIntR (lucasDelta P Q) = ofIntR Q * ofNatR 4 := by
    rw [← ofIntR_mul, ← ofIntR_sub]
    have hi : P * P - lucasDelta P Q = Q * 4 := by unfold lucasDelta; omega
    rw [hi, ofIntR_mul]; rfl
  have hdiv_mul : (ofIntR (R := R) P + RealLogField.sqrt (ofIntR (lucasDelta P Q))) / ofNatR 2 *
                  ((ofIntR P - RealLogField.sqrt (ofIntR (lucasDelta P Q))) / ofNatR 2) =
                  ((ofIntR P + RealLogField.sqrt (ofIntR (lucasDelta P Q))) *
                   (ofIntR P - RealLogField.sqrt (ofIntR (lucasDelta P Q)))) / ofNatR 4 := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
    have h4eq : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := by rw [← ofNatR_mul]
    rw [h4eq, inv_mul' h2ne h2ne]; ac_rfl
  rw [hdiv_mul, hdiff, h4Q, mul_div_cancel' h4ne]

/-- Every real-quadratic fundamental root satisfies `α ≥ φ`. -/
theorem lucasAlpha_ge_phi {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0) :
    phiR (R := R) ≤ lucasAlpha P Q := by
  unfold phiR lucasAlpha
  have hΔ5 : lucasDelta P Q ≥ 5 := by
    unfold lucasDelta at hΔ ⊢
    rcases hQ with rfl | rfl
    · have hP3 : P ≥ 3 := by
        by_cases h : P ≥ 3
        · exact h
        · exfalso; have : P = 1 ∨ P = 2 := by omega
          rcases this with rfl | rfl <;> omega
      have hsq : P * P ≥ 3 * 3 := Int.mul_le_mul hP3 hP3 (by omega) (by omega)
      omega
    · have hsq : P * P ≥ 1 * 1 := Int.mul_le_mul hP hP (by omega) (by omega)
      omega
  have h5_nn : (0 : R) ≤ ofIntR (lucasDelta 1 (-1)) := by
    rw [← ofNatR_zero]; exact ofIntR_le (by decide)
  have hsqrt : RealLogField.sqrt (ofIntR (R := R) (lucasDelta 1 (-1))) ≤
               RealLogField.sqrt (ofIntR (lucasDelta P Q)) :=
    sqrt_mono h5_nn (ofIntR_le hΔ5)
  have hP_le : ofIntR (R := R) 1 ≤ ofIntR P := ofIntR_le hP
  exact div_le_div_of_pos_right (ofNatR_pos (by decide : 2 > 0)) (add_le_add' hP_le hsqrt)

/-- `φ > 1` (in fact `φ ≥ 3/2 > 1`). -/
theorem phiR_gt_one : (1 : R) < phiR := by
  unfold phiR lucasAlpha
  have h5 : lucasDelta 1 (-1) = 5 := rfl
  rw [h5]
  have hsqrt5 : ofNatR (R := R) 2 ≤ RealLogField.sqrt (ofIntR 5) := by
    have h5nn : (0 : R) ≤ ofIntR 5 := by rw [← ofNatR_zero]; exact ofIntR_le (by decide)
    apply le_of_sq_le_sq (ofNatR_nonneg 2) (RealLogField.sqrt_nonneg _ h5nn)
    rw [RealLogField.sqrt_sq _ h5nn, ← ofNatR_mul]
    exact ofIntR_le (by decide)
  have hnum : ofNatR (R := R) 3 ≤ ofIntR 1 + RealLogField.sqrt (ofIntR 5) := by
    have e3 : ofNatR (R := R) 3 = ofIntR 1 + ofNatR 2 := by
      show ofNatR 3 = ofNatR 1 + ofNatR 2; rw [← ofNatR_add]
    rw [e3]; exact RealLogField.add_le_add_left hsqrt5 _
  have hdiv : ofNatR (R := R) 3 / ofNatR 2 ≤ (ofIntR 1 + RealLogField.sqrt (ofIntR 5)) / ofNatR 2 :=
    div_le_div_of_pos_right (ofNatR_pos (by decide : 2 > 0)) hnum
  have h1lt : (1 : R) < ofNatR 3 / ofNatR 2 := by
    have h2pos := ofNatR_pos (R := R) (by decide : 2 > 0)
    apply cancel_pos_left_lt h2pos
    rw [mul_one', RealLogField.mul_comm, div_mul_cancel' (ne_of_gt h2pos)]
    exact ofNatR_lt (by decide)
  exact lt_of_lt_of_le' h1lt hdiv

theorem lucasAlpha_gt_one {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0) :
    (1 : R) < lucasAlpha P Q :=
  lt_of_lt_of_le' phiR_gt_one (lucasAlpha_ge_phi hP hQ hΔ)

theorem lucasAlpha_pos {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0) :
    (0 : R) < lucasAlpha P Q :=
  lt_trans' RealLogField.zero_lt_one (lucasAlpha_gt_one hP hQ hΔ)

/-- **Binet's Formula for `V_n`:** `V_n = α^n + β^n` for ALL `n`. -/
theorem lucasV_binet {P Q : Int} (hΔ : lucasDelta P Q > 0) : ∀ n : Nat,
    ofIntR (R := R) (lucasV P Q n) = powR (lucasAlpha P Q) n + powR (lucasBeta P Q) n
  | 0 => by
    show ofNatR 2 = 1 + 1
    rw [← ofNatR_one, ← ofNatR_add]
  | 1 => by
    show ofIntR P = 1 * lucasAlpha P Q + 1 * lucasBeta P Q
    rw [RealLogField.one_mul, RealLogField.one_mul, lucasAlpha_add_beta]
  | n + 2 => by
    have ih1 := lucasV_binet hΔ (n + 1)
    have ih0 := lucasV_binet hΔ n
    have hrec : lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := rfl
    rw [hrec, ofIntR_sub, ofIntR_mul, ofIntR_mul, ih1, ih0,
        ← lucasAlpha_add_beta P Q, ← lucasAlpha_mul_beta hΔ]
    let a := lucasAlpha (R := R) P Q
    let b := lucasBeta (R := R) P Q
    show (a + b) * (powR a n * a + powR b n * b) - a * b * (powR a n + powR b n) =
         powR a n * a * a + powR b n * b * b
    rw [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, right_distrib', right_distrib',
        RealLogField.left_distrib (a * b), neg_add']
    have e : (a * (powR a n * a) + b * (powR a n * a)) + (a * (powR b n * b) + b * (powR b n * b)) +
             (-(a * b * powR a n) + -(a * b * powR b n)) =
             (powR a n * a * a + powR b n * b * b) +
             ((a * b * powR a n + -(a * b * powR a n)) + (a * b * powR b n + -(a * b * powR b n))) := by
      have c1 : a * (powR a n * a) = powR a n * a * a := by ac_rfl
      have c2 : b * (powR a n * a) = a * b * powR a n := by ac_rfl
      have c3 : a * (powR b n * b) = a * b * powR b n := by ac_rfl
      have c4 : b * (powR b n * b) = powR b n * b * b := by ac_rfl
      rw [c1, c2, c3, c4]; ac_rfl
    rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add, add_zero']

/-- **Even-Index Binet Formula (`Q = ±1`):** `V_{2k} = α^{2k} + α^{-2k}`. -/
theorem lucasV_even_binet {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    (k : Nat) :
    ofIntR (R := R) (lucasV P Q (2 * k)) =
    powR (lucasAlpha P Q) (2 * k) + RealLogField.inv (powR (lucasAlpha P Q) (2 * k)) := by
  rw [lucasV_binet hΔ (2 * k)]
  congr 1
  have hα_ne : lucasAlpha (R := R) P Q ≠ 0 := ne_of_gt (lucasAlpha_pos hP hQ hΔ)
  have hα2_ne : powR (lucasAlpha (R := R) P Q) 2 ≠ 0 := powR_ne_zero hα_ne 2
  have hprod : powR (lucasAlpha (R := R) P Q) 2 * powR (lucasBeta P Q) 2 = 1 := by
    rw [← powR_mul_distrib, lucasAlpha_mul_beta hΔ]
    rcases hQ with rfl | rfl
    · show (1 : R) * ofIntR 1 * ofIntR 1 = 1
      have h1 : ofIntR (R := R) 1 = 1 := RealLogField.ofQ_one
      rw [h1, RealLogField.one_mul, RealLogField.one_mul]
    · show (1 : R) * ofIntR (-1) * ofIntR (-1) = 1
      rw [RealLogField.one_mul, ← ofIntR_mul]; exact RealLogField.ofQ_one
  have hβ2 : powR (lucasBeta (R := R) P Q) 2 = RealLogField.inv (powR (lucasAlpha P Q) 2) := by
    have h1 := congrArg (RealLogField.inv (powR (lucasAlpha (R := R) P Q) 2) * ·) hprod
    rw [← RealLogField.mul_assoc, inv_mul_cancel' hα2_ne, RealLogField.one_mul, mul_one'] at h1
    exact h1
  rw [powR_mul, hβ2, powR_inv hα2_ne k, ← powR_mul]

/-- Exact sharp bounds `α^{2k} < V_{2k} < α^{2k} + 1` for all `k ≥ 1`. -/
theorem lucasV_even_bounds {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    {k : Nat} (hk : k ≥ 1) :
    powR (lucasAlpha (R := R) P Q) (2 * k) < ofIntR (R := R) (lucasV P Q (2 * k)) ∧
    ofIntR (R := R) (lucasV P Q (2 * k)) < powR (lucasAlpha (R := R) P Q) (2 * k) + 1 := by
  rw [lucasV_even_binet hP hQ hΔ k]
  have hα1 := lucasAlpha_gt_one (R := R) hP hQ hΔ
  have hαpos := lucasAlpha_pos (R := R) hP hQ hΔ
  have hpow_gt1 : (1 : R) < powR (lucasAlpha (R := R) P Q) (2 * k) :=
    powR_lt_powR_of_gt_one hα1 (m := 0) (n := 2 * k) (by omega)
  have hinv_pos : (0 : R) < RealLogField.inv (powR (lucasAlpha (R := R) P Q) (2 * k)) :=
    inv_pos' (powR_pos hαpos (2 * k))
  have hinv_lt1 : RealLogField.inv (powR (lucasAlpha (R := R) P Q) (2 * k)) < 1 := by
    have h := mul_lt_mul_of_pos_left' hinv_pos hpow_gt1
    rw [mul_one', inv_mul_cancel' (ne_of_gt (powR_pos hαpos (2 * k)))] at h
    exact h
  constructor
  · have h := add_lt_add_left' hinv_pos (powR (lucasAlpha (R := R) P Q) (2 * k))
    rwa [add_zero'] at h
  · exact add_lt_add_left' hinv_lt1 (powR (lucasAlpha (R := R) P Q) (2 * k))

/-- Exact log bounds: `2k log α < log V_{2k} ≤ 2k log α + α^{-4k}`. -/
theorem log_lucasV_even_bounds {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    {k : Nat} (hk : k ≥ 1) :
    ofNatR (R := R) (2 * k) * RealLogField.log (lucasAlpha (R := R) P Q) <
      RealLogField.log (ofIntR (R := R) (lucasV P Q (2 * k))) ∧
    RealLogField.log (ofIntR (R := R) (lucasV P Q (2 * k))) ≤
      ofNatR (R := R) (2 * k) * RealLogField.log (lucasAlpha (R := R) P Q) +
        RealLogField.inv (powR (lucasAlpha (R := R) P Q) (4 * k)) := by
  have hαpos := lucasAlpha_pos (R := R) hP hQ hΔ
  have hpow_pos := powR_pos hαpos (2 * k)
  have hbinet := lucasV_even_binet (R := R) hP hQ hΔ k
  constructor
  · rw [← log_powR hαpos (2 * k)]
    exact log_strictMono hpow_pos (lucasV_even_bounds hP hQ hΔ hk).1
  · have hfac : ofIntR (R := R) (lucasV P Q (2 * k)) =
                powR (lucasAlpha P Q) (2 * k) * (1 + RealLogField.inv (powR (lucasAlpha P Q) (4 * k))) := by
      rw [hbinet, RealLogField.left_distrib, mul_one']
      congr 1
      have h4 : 4 * k = 2 * k + 2 * k := by omega
      rw [h4, powR_add, inv_mul' (ne_of_gt hpow_pos) (ne_of_gt hpow_pos),
          ← RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hpow_pos),
          RealLogField.one_mul]
    rw [hfac]
    have hinv4_pos := inv_pos' (powR_pos hαpos (4 * k))
    have h1plus_pos : (0 : R) < 1 + RealLogField.inv (powR (lucasAlpha P Q) (4 * k)) :=
      lt_trans' RealLogField.zero_lt_one (by
        have h := add_lt_add_left' hinv4_pos (1 : R); rwa [add_zero'] at h)
    rw [RealLogField.log_mul hpow_pos h1plus_pos, log_powR hαpos (2 * k)]
    exact RealLogField.add_le_add_left (log_one_add_le (le_of_lt' hinv4_pos)) _

end RealBinet
end WallSunSunATG
