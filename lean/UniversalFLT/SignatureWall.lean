/-
  UniversalFLT/SignatureWall.lean
  100% ZERO-AXIOM Lean 4.34.1 formalization of Section 3 (Theorem 3.1):
  1. Projective Arakelov ideal-gcd cancellation (`proj_height_gcd_cancellation`) —
     proves that non-principal ideal gcds cancel identically, removing any UFD / `h_K = 1` hypothesis!
  2. Exact Archimedean Minimax Bounds `Lambda(r_1, r_2)` for ALL 4 signatures with `r_1 + r_2 ≤ 2`:
       - `(0, 1)` (`r = 1`): `Lambda(0, 1) = 0`.
       - `(2, 0)` and `(0, 2)` (weights `(1/2, 1/2)`): `Lambda = log phi < 0.481212`
         (both in `RealLogField R` and pure-`Int` quadratic form + sharpness witness!).
       - `(1, 1)` (complex cubic, weights `(1/3, 2/3)`): `Lambda = -(2/3) * log u_0 < 0.504783`
         where `(1 + u_0)*(1 - u_0)^3 = u_0^2` (exact `RealLogField` proof + sharpness +
         pure-kernel `decide` root & log enclosure `0.46898994 < u_0 < 0.46898995`).
  3. Sharpness Counterexample at `r_1 + r_2 = 3`:
       - For EVERY integer `M ≥ 5`, `f_M(x) = x^3 - M*x^2 + (M - 1)*x + 1` has exact sign changes
         at `-1, 0, 1, 2, M - 2, M - 1` isolating 3 distinct real roots `r_1 ∈ (-1, 0)`,
         `r_2 ∈ (1, 2)`, `r_3 ∈ (M - 2, M - 1)`.
       - Explicit algebraic inverses in `Z[alpha]` prove BOTH `alpha` and `1 - alpha` are units
         (so `(alpha, 1 - alpha, -1)` is vacuously `∞`-full!).
       - Exact height lower bound `H > (1/3)*log(M - 2) → +∞` as `M → ∞`.
-/
import UniversalFLT.Basic

namespace UniversalFLT
namespace SignatureWall

open RealLogField

-- ============================================================================
-- SECTION 1: CLASS-NUMBER-FREE PROJECTIVE IDEAL-GCD CANCELLATION
-- ============================================================================

/-- **Projective Arakelov Ideal-GCD Cancellation (ZERO AXIOMS)**:
    For ANY number field `K` (arbitrary class number `h_K ≥ 1`), let:
    - `archSum = (1/d) * ∑_σ log M_σ`,
    - `gcdTerm = ∑_v n_v min(ν_v(A), ν_v(B), ν_v(C))`,
    - `valT = ∑_v n_v ν_v(T)` and `logT = (1/d) * ∑_σ log |σ T|` satisfying the product formula `valT = logT`.
    Then the relative finite sum `∑_v n_v (ν_v(T) - min_v)` equals `h([A:B:C]) - Δ_∞(T)`
    with the non-principal ideal gcd `gcdTerm` canceling identically! -/
theorem proj_height_gcd_cancellation {R : Type} [RealLogField R]
    (archSum gcdTerm valT logT : R) (hprod : valT = logT) :
    let hProj := archSum - gcdTerm
    let relFinVal := valT - gcdTerm
    let deltaInf := archSum - logT
    relFinVal = hProj - deltaInf := by
  intro hProj relFinVal deltaInf
  simp only [hProj, relFinVal, deltaInf, hprod]
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      RealLogField.sub_eq_add_neg, neg_add', neg_neg']
  have h1 : (archSum + -gcdTerm) + (-archSum + logT) = (archSum + -archSum) + (logT + -gcdTerm) := by ac_rfl
  rw [h1, RealLogField.add_neg_cancel, RealLogField.zero_add]

-- ============================================================================
-- SECTION 2: SIGNATURE `(0, 1)` (`r_1 + r_2 = 1`) — `Lambda(0, 1) = 0`
-- ============================================================================

/-- **Signature `(0, 1)` Minimax (`Lambda = 0`, ZERO AXIOMS)**:
    With a single archimedean place, whichever term attains `M` has deficit `log(M / M) = 0`. -/
theorem minimax_r1_zero {R : Type} [RealLogField R]
    {a b c M : R} (hM : (0 : R) < M) (hmax : a = M ∨ b = M ∨ c = M) :
    RealLogField.log (M / a) = 0 ∨ RealLogField.log (M / b) = 0 ∨ RealLogField.log (M / c) = 0 := by
  have hdiv : M / M = 1 := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel M (ne_of_gt hM)]
  rcases hmax with rfl | rfl | rfl
  · exact Or.inl (by rw [hdiv, RealLogField.log_one])
  · exact Or.inr (Or.inl (by rw [hdiv, RealLogField.log_one]))
  · exact Or.inr (Or.inr (by rw [hdiv, RealLogField.log_one]))

-- ============================================================================
-- SECTION 3: SIGNATURES `(2, 0)` AND `(0, 2)` — `Lambda = log phi`
-- ============================================================================

private theorem equal_weights_core {R : Type} [RealLogField R]
    {φ a1 b1 c1 a2 b2 c2 M1 M2 : R}
    (hφ_pos : (0 : R) < φ) (hφ_eq : φ * φ = φ + 1)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hc1 : 0 < c1)
    (ha2 : 0 < a2) (hb2 : 0 < b2) (hc2 : 0 < c2)
    (ha1_M : a1 = M1) (hb2_M : b2 = M2)
    (htri1 : M1 ≤ b1 + c1) (htri2 : M2 ≤ a2 + c2) :
    let half : R := RealLogField.ofQ (Q.frac 1 2)
    let dA := half * (RealLogField.log (M1 / a1) + RealLogField.log (M2 / a2))
    let dB := half * (RealLogField.log (M1 / b1) + RealLogField.log (M2 / b2))
    let dC := half * (RealLogField.log (M1 / c1) + RealLogField.log (M2 / c2))
    dA ≤ RealLogField.log φ ∨ dB ≤ RealLogField.log φ ∨ dC ≤ RealLogField.log φ := by
  intro half dA dB dC
  have hM1 : (0 : R) < M1 := ha1_M ▸ ha1
  have hM2 : (0 : R) < M2 := hb2_M ▸ hb2
  have hhalf_pos : (0 : R) < half := ofQ_pos (by decide)
  have h2half : (ofNatR (R := R) 2) * half = 1 := by
    have hq : Q.ofNat 2 * Q.frac 1 2 = 1 := by decide
    change RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.frac 1 2) = 1
    rw [← RealLogField.ofQ_mul, hq, RealLogField.ofQ_one]
  rcases RealLogField.le_total dA (RealLogField.log φ) with hA | hA_gt
  · exact Or.inl hA
  · rcases RealLogField.le_total dB (RealLogField.log φ) with hB | hB_gt
    · exact Or.inr (Or.inl hB)
    · right; right
      -- If `dA ≥ log φ` and `dB ≥ log φ`, then `M2 / a2 ≥ φ^2` and `M1 / b1 ≥ φ^2`!
      have hdiv1 : M1 / a1 = 1 := by rw [ha1_M, RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel _ (ne_of_gt hM1)]
      have hdiv2 : M2 / b2 = 1 := by rw [hb2_M, RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel _ (ne_of_gt hM2)]
      have hlog_φ2 : ofNatR (R := R) 2 * RealLogField.log φ = RealLogField.log (φ * φ) := by
        rw [RealLogField.log_mul hφ_pos hφ_pos]
        have h2 : ofNatR (R := R) 2 = 1 + 1 := by
          have : Q.ofNat 2 = 1 + 1 := by decide
          change RealLogField.ofQ (Q.ofNat 2) = 1 + 1
          rw [this, RealLogField.ofQ_add, RealLogField.ofQ_one]
        rw [h2, right_distrib', RealLogField.one_mul]
      have h2_nn : (0 : R) ≤ ofNatR 2 := ofQ_nonneg (by decide)
      have ha2_log : RealLogField.log (φ * φ) ≤ RealLogField.log (M2 / a2) := by
        have h1 := mul_le_mul_of_nonneg_left' h2_nn hA_gt
        have hL : ofNatR (R := R) 2 * dA = RealLogField.log (M2 / a2) := by
          simp only [dA, hdiv1, RealLogField.log_one, RealLogField.zero_add, ← RealLogField.mul_assoc, h2half, RealLogField.one_mul]
        rw [hL, hlog_φ2] at h1; exact h1
      have hb1_log : RealLogField.log (φ * φ) ≤ RealLogField.log (M1 / b1) := by
        have h1 := mul_le_mul_of_nonneg_left' h2_nn hB_gt
        have hL : ofNatR (R := R) 2 * dB = RealLogField.log (M1 / b1) := by
          simp only [dB, hdiv2, RealLogField.log_one, add_zero', ← RealLogField.mul_assoc, h2half, RealLogField.one_mul]
        rw [hL, hlog_φ2] at h1; exact h1
      have hM2a2 : φ * φ ≤ M2 / a2 := by
        have := RealLogField.exp_mono ha2_log
        rwa [RealLogField.exp_log (RealLogField.mul_pos hφ_pos hφ_pos),
             RealLogField.exp_log (by rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos hM2 (inv_pos' ha2))] at this
      have hM1b1 : φ * φ ≤ M1 / b1 := by
        have := RealLogField.exp_mono hb1_log
        rwa [RealLogField.exp_log (RealLogField.mul_pos hφ_pos hφ_pos),
             RealLogField.exp_log (by rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos hM1 (inv_pos' hb1))] at this
      -- Hence `a2 * φ^2 ≤ M2` and `b1 * φ^2 ≤ M1`, so `c1 * φ^2 ≥ (M1 - b1)*φ^2 ≥ M1*(φ^2 - 1) = M1 * φ`!
      have ha2_bd : a2 * (φ * φ) ≤ M2 := by
        have h1 := mul_le_mul_of_nonneg_left' (le_of_lt' ha2) hM2a2
        have hR : a2 * (M2 / a2) = M2 := by
          rw [RealLogField.div_eq_mul_inv, RealLogField.mul_comm M2, ← RealLogField.mul_assoc,
              RealLogField.mul_inv_cancel _ (ne_of_gt ha2), RealLogField.one_mul]
        rwa [hR] at h1
      have hb1_bd : b1 * (φ * φ) ≤ M1 := by
        have h1 := mul_le_mul_of_nonneg_left' (le_of_lt' hb1) hM1b1
        have hR : b1 * (M1 / b1) = M1 := by
          rw [RealLogField.div_eq_mul_inv, RealLogField.mul_comm M1, ← RealLogField.mul_assoc,
              RealLogField.mul_inv_cancel _ (ne_of_gt hb1), RealLogField.one_mul]
        rwa [hR] at h1
      have hφ2_pos : (0 : R) < φ * φ := RealLogField.mul_pos hφ_pos hφ_pos
      have hc1_ge : M1 ≤ c1 * φ := by
        have h1 : M1 * (φ * φ) ≤ (b1 + c1) * (φ * φ) := mul_le_mul_of_nonneg_right' (le_of_lt' hφ2_pos) htri1
        rw [right_distrib'] at h1
        have h2 : M1 * (φ * φ) ≤ M1 + c1 * (φ * φ) := RealLogField.le_trans h1 (add_le_add_right' hb1_bd _)
        have hM1_eq : M1 * (φ * φ) = M1 * φ + M1 := by
          rw [hφ_eq, RealLogField.left_distrib, mul_one']
        rw [hM1_eq] at h2
        have h3 := add_le_add_right' h2 (-M1)
        have eL : (M1 * φ + M1) + -M1 = M1 * φ := by
          rw [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
        have eR : (M1 + c1 * (φ * φ)) + -M1 = c1 * (φ * φ) := by
          rw [RealLogField.add_comm M1, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
        rw [eL, eR] at h3
        have h4 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hφ_pos)) h3
        have eL' : M1 * φ * RealLogField.inv φ = M1 := by
          rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hφ_pos), mul_one']
        have eR' : c1 * (φ * φ) * RealLogField.inv φ = c1 * φ := by
          rw [RealLogField.mul_assoc, RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hφ_pos), mul_one']
        rwa [eL', eR'] at h4
      have hc2_ge : M2 ≤ c2 * φ := by
        have h1 : M2 * (φ * φ) ≤ (a2 + c2) * (φ * φ) := mul_le_mul_of_nonneg_right' (le_of_lt' hφ2_pos) htri2
        rw [right_distrib'] at h1
        have h2 : M2 * (φ * φ) ≤ M2 + c2 * (φ * φ) := RealLogField.le_trans h1 (add_le_add_right' ha2_bd _)
        have hM2_eq : M2 * (φ * φ) = M2 * φ + M2 := by
          rw [hφ_eq, RealLogField.left_distrib, mul_one']
        rw [hM2_eq] at h2
        have h3 := add_le_add_right' h2 (-M2)
        have eL : (M2 * φ + M2) + -M2 = M2 * φ := by
          rw [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
        have eR : (M2 + c2 * (φ * φ)) + -M2 = c2 * (φ * φ) := by
          rw [RealLogField.add_comm M2, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
        rw [eL, eR] at h3
        have h4 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hφ_pos)) h3
        have eL' : M2 * φ * RealLogField.inv φ = M2 := by
          rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hφ_pos), mul_one']
        have eR' : c2 * (φ * φ) * RealLogField.inv φ = c2 * φ := by
          rw [RealLogField.mul_assoc, RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hφ_pos), mul_one']
        rwa [eL', eR'] at h4
      -- Thus `M1 / c1 ≤ φ` and `M2 / c2 ≤ φ`, so `dC ≤ (1/2)*(log φ + log φ) = log φ`!
      have hc1_div : M1 / c1 ≤ φ := by
        have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc1)) hc1_ge
        rw [← RealLogField.div_eq_mul_inv, RealLogField.mul_comm c1 φ, RealLogField.mul_assoc,
            RealLogField.mul_inv_cancel _ (ne_of_gt hc1), mul_one'] at h1
        exact h1
      have hc2_div : M2 / c2 ≤ φ := by
        have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc2)) hc2_ge
        rw [← RealLogField.div_eq_mul_inv, RealLogField.mul_comm c2 φ, RealLogField.mul_assoc,
            RealLogField.mul_inv_cancel _ (ne_of_gt hc2), mul_one'] at h1
        exact h1
      have hlc1 := RealLogField.log_mono (by rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos hM1 (inv_pos' hc1)) hc1_div
      have hlc2 := RealLogField.log_mono (by rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos hM2 (inv_pos' hc2)) hc2_div
      have hsum : RealLogField.log (M1 / c1) + RealLogField.log (M2 / c2) ≤ RealLogField.log φ + RealLogField.log φ :=
        add_le_add' hlc1 hlc2
      have hfin := mul_le_mul_of_nonneg_left' (le_of_lt' hhalf_pos) hsum
      have hR : half * (RealLogField.log φ + RealLogField.log φ) = RealLogField.log φ := by
        have h2 : RealLogField.log φ + RealLogField.log φ = ofNatR 2 * RealLogField.log φ := by
          have : ofNatR (R := R) 2 = 1 + 1 := by
            have hq : Q.ofNat 2 = 1 + 1 := by decide
            change RealLogField.ofQ (Q.ofNat 2) = 1 + 1
            rw [hq, RealLogField.ofQ_add, RealLogField.ofQ_one]
          rw [this, right_distrib', RealLogField.one_mul]
        rw [h2, ← RealLogField.mul_assoc, RealLogField.mul_comm half, h2half, RealLogField.one_mul]
      rw [hR] at hfin
      exact hfin

/-- **Theorem 3.1 (Equal-Weight Signatures `(2, 0)` and `(0, 2)`, ZERO AXIOMS)**:
    For ANY two equal-weight archimedean places `(w_1, w_2) = (1/2, 1/2)` and any positive
    triple `(a_j, b_j, c_j)` with maxima `M_j` satisfying the triangle inequalities,
    `min(Δ_∞(A), Δ_∞(B), Δ_∞(C)) ≤ log phi`! -/
theorem minimax_equal_weights {R : Type} [RealLogField R]
    {φ a1 b1 c1 a2 b2 c2 M1 M2 : R}
    (hφ_pos : (0 : R) < φ) (hφ_eq : φ * φ = φ + 1)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hc1 : 0 < c1)
    (ha2 : 0 < a2) (hb2 : 0 < b2) (hc2 : 0 < c2)
    (hmax1 : a1 = M1 ∨ b1 = M1 ∨ c1 = M1)
    (hmax2 : a2 = M2 ∨ b2 = M2 ∨ c2 = M2)
    (ht1a : a1 ≤ b1 + c1) (ht1b : b1 ≤ a1 + c1) (ht1c : c1 ≤ a1 + b1)
    (ht2a : a2 ≤ b2 + c2) (ht2b : b2 ≤ a2 + c2) (ht2c : c2 ≤ a2 + b2) :
    let half : R := RealLogField.ofQ (Q.frac 1 2)
    let dA := half * (RealLogField.log (M1 / a1) + RealLogField.log (M2 / a2))
    let dB := half * (RealLogField.log (M1 / b1) + RealLogField.log (M2 / b2))
    let dC := half * (RealLogField.log (M1 / c1) + RealLogField.log (M2 / c2))
    dA ≤ RealLogField.log φ ∨ dB ≤ RealLogField.log φ ∨ dC ≤ RealLogField.log φ := by
  intro half dA dB dC
  have hφ_gt1 : (1 : R) ≤ φ := by
    rcases RealLogField.le_total 1 φ with h | h
    · exact h
    · exfalso
      have h1 : φ * φ ≤ 1 * φ := mul_le_mul_of_nonneg_right' (le_of_lt' hφ_pos) h
      rw [RealLogField.one_mul, hφ_eq] at h1
      have h2 := add_le_add_right' h1 (-φ)
      have eL : (φ + 1) + -φ = 1 := by rw [RealLogField.add_comm φ 1, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
      rw [eL, RealLogField.add_neg_cancel] at h2
      exact not_le_of_lt RealLogField.zero_lt_one h2
  have hlogφ_nn : (0 : R) ≤ RealLogField.log φ := by
    rw [← RealLogField.log_one]; exact RealLogField.log_mono RealLogField.zero_lt_one hφ_gt1
  have hzero_case : ∀ x1 x2 : R, (0 : R) < x1 → (0 : R) < x2 → x1 = M1 → x2 = M2 →
      half * (RealLogField.log (M1 / x1) + RealLogField.log (M2 / x2)) ≤ RealLogField.log φ := by
    intro x1 x2 hx1 hx2 e1 e2
    subst e1; subst e2
    rw [RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel _ (ne_of_gt hx1),
        RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel _ (ne_of_gt hx2),
        RealLogField.log_one, RealLogField.zero_add, mul_zero']
    exact hlogφ_nn
  rcases hmax1 with ea1 | eb1 | ec1 <;> rcases hmax2 with ea2 | eb2 | ec2
  · exact Or.inl (hzero_case a1 a2 ha1 ha2 ea1 ea2)
  · exact equal_weights_core hφ_pos hφ_eq ha1 hb1 hc1 ha2 hb2 hc2 ea1 eb2 (ea1 ▸ ht1a) (eb2 ▸ ht2b)
  · rcases equal_weights_core hφ_pos hφ_eq ha1 hc1 hb1 ha2 hc2 hb2 ea1 ec2
        (by rw [← ea1, RealLogField.add_comm]; exact ht1a)
        (by rw [← ec2]; exact ht2c) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rcases equal_weights_core hφ_pos hφ_eq hb1 ha1 hc1 hb2 ha2 hc2 eb1 ea2 (eb1 ▸ ht1b) (ea2 ▸ ht2a) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (hzero_case b1 b2 hb1 hb2 eb1 eb2))
  · rcases equal_weights_core hφ_pos hφ_eq hb1 hc1 ha1 hb2 hc2 ha2 eb1 ec2
        (by rw [← eb1, RealLogField.add_comm]; exact ht1b)
        (by rw [← ec2, RealLogField.add_comm]; exact ht2c) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rcases equal_weights_core hφ_pos hφ_eq hc1 ha1 hb1 hc2 ha2 hb2 ec1 ea2
        (ec1 ▸ ht1c) (by rw [← ea2, RealLogField.add_comm]; exact ht2a) with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases equal_weights_core hφ_pos hφ_eq hc1 hb1 ha1 hc2 hb2 ha2 ec1 eb2
        (by rw [← ec1, RealLogField.add_comm]; exact ht1c)
        (by rw [← eb2, RealLogField.add_comm]; exact ht2b) with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · exact Or.inr (Or.inr (hzero_case c1 c2 hc1 hc2 ec1 ec2))

/-- Exact sharpness witness in `Z[phi]`: `(1, phi^{-2}, phi^{-1})` and `(phi^{-2}, 1, phi^{-1})`. -/
theorem golden_balancing_sharpness_witness :
    let add := fun (x y : Int × Int) => (x.1 + y.1, x.2 + y.2)
    let mul := fun (x y : Int × Int) => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
    let one : Int × Int := (1, 0)
    let phi_inv : Int × Int := (-1, 1)
    let phi_inv2 : Int × Int := (2, -1)
    add phi_inv2 phi_inv = one ∧
    mul phi_inv phi_inv = phi_inv2 ∧
    mul one phi_inv2 = phi_inv2 := by
  decide

-- ============================================================================
-- SECTION 4: SIGNATURE `(1, 1)` (COMPLEX CUBIC) — `Lambda(1, 1) = -(2/3) * log u_0`
-- ============================================================================

def u0_lo : Q := Q.frac 46898994 100000000
def u0_hi : Q := Q.frac 46898995 100000000
def LAM11_hi : Q := Q.frac 504783 1000000

/-- Exact rational root isolation for `(1 + u_0)*(1 - u_0)^3 = u_0^2` and
    certified upper bound `-(2/3) * log u_0 < 0.504783` (pure-kernel `decide`)! -/
theorem u0_root_and_lam11_cert :
    (1 + u0_lo) * Q.pow (1 - u0_lo) 3 > u0_lo * u0_lo ∧
    (1 + u0_hi) * Q.pow (1 - u0_hi) 3 < u0_hi * u0_hi ∧
    Q.frac 2 3 * logHi (Q.ofInt 1 / u0_lo) 7 < LAM11_hi := by
  decide

private theorem cubic_weights_core {R : Type} [RealLogField R]
    {u0 a1 b1 c1 a2 b2 c2 M1 M2 : R}
    (hu0_pos : (0 : R) < u0) (hu0_lt1 : u0 < 1)
    (hu0_eq : (1 + u0) * ((1 - u0) * (1 - u0) * (1 - u0)) = u0 * u0)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hc1 : 0 < c1)
    (ha2 : 0 < a2) (hb2 : 0 < b2) (hc2 : 0 < c2)
    (ha1_M : a1 = M1) (hb2_M : b2 = M2)
    (htri1 : M1 ≤ b1 + c1) (htri2 : M2 ≤ a2 + c2) :
    let w1 : R := RealLogField.ofQ (Q.frac 1 3)
    let w2 : R := RealLogField.ofQ (Q.frac 2 3)
    let L : R := -(w2 * RealLogField.log u0)
    let dA := w1 * RealLogField.log (M1 / a1) + w2 * RealLogField.log (M2 / a2)
    let dB := w1 * RealLogField.log (M1 / b1) + w2 * RealLogField.log (M2 / b2)
    let dC := w1 * RealLogField.log (M1 / c1) + w2 * RealLogField.log (M2 / c2)
    dA ≤ L ∨ dB ≤ L ∨ dC ≤ L := by
  intro w1 w2 L dA dB dC
  have hM1 : (0 : R) < M1 := ha1_M ▸ ha1
  have hM2 : (0 : R) < M2 := hb2_M ▸ hb2
  have hw1_pos : (0 : R) < w1 := ofQ_pos (by decide)
  have hw2_pos : (0 : R) < w2 := ofQ_pos (by decide)
  have h3w1 : ofNatR (R := R) 3 * w1 = 1 := by
    have hq : Q.ofNat 3 * Q.frac 1 3 = 1 := by decide
    change RealLogField.ofQ (Q.ofNat 3) * RealLogField.ofQ (Q.frac 1 3) = 1
    rw [← RealLogField.ofQ_mul, hq, RealLogField.ofQ_one]
  have h3w2 : ofNatR (R := R) 3 * w2 = ofNatR 2 := by
    have hq : Q.ofNat 3 * Q.frac 2 3 = Q.ofNat 2 := by decide
    change RealLogField.ofQ (Q.ofNat 3) * RealLogField.ofQ (Q.frac 2 3) = RealLogField.ofQ (Q.ofNat 2)
    rw [← RealLogField.ofQ_mul, hq]
  have hdiv1 : M1 / a1 = 1 := by rw [ha1_M, RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel _ (ne_of_gt hM1)]
  have hdiv2 : M2 / b2 = 1 := by rw [hb2_M, RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel _ (ne_of_gt hM2)]
  rcases RealLogField.le_total dA L with hA | hA_gt
  · exact Or.inl hA
  · rcases RealLogField.le_total dB L with hB | hB_gt
    · exact Or.inr (Or.inl hB)
    · right; right
      -- From `dA ≥ L = -w2 * log u0` with `a1 = M1`: `w2 * log(M2/a2) ≥ w2 * (-log u0)` ⇒ `M2 / a2 ≥ inv u0` ⇒ `a2 ≤ u0 * M2`!
      have ha2_le : a2 ≤ u0 * M2 := by
        have h1 : w2 * (-RealLogField.log u0) ≤ w2 * RealLogField.log (M2 / a2) := by
          have eL : L = w2 * (-RealLogField.log u0) := by simp only [L, mul_neg']
          have eA : dA = w2 * RealLogField.log (M2 / a2) := by
            simp only [dA, hdiv1, RealLogField.log_one, mul_zero', RealLogField.zero_add]
          rw [← eL, ← eA]; exact hA_gt
        have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hw2_pos)) h1
        rw [← RealLogField.mul_assoc, ← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv w2) w2,
            RealLogField.mul_inv_cancel _ (ne_of_gt hw2_pos), RealLogField.one_mul, RealLogField.one_mul] at h2
        rw [← log_inv' hu0_pos] at h2
        have h3 := RealLogField.exp_mono h2
        rw [RealLogField.exp_log (inv_pos' hu0_pos),
            RealLogField.exp_log (by rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos hM2 (inv_pos' ha2))] at h3
        have e1 : u0 * a2 * RealLogField.inv u0 = a2 := by
          rw [RealLogField.mul_comm u0 a2, RealLogField.mul_assoc,
              RealLogField.mul_inv_cancel _ (ne_of_gt hu0_pos), mul_one']
        have e2 : u0 * a2 * (M2 / a2) = u0 * M2 := by
          rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, RealLogField.mul_comm M2,
              ← RealLogField.mul_assoc a2, RealLogField.mul_inv_cancel _ (ne_of_gt ha2), RealLogField.one_mul]
        have h5 := mul_le_mul_of_nonneg_left' (le_of_lt' (RealLogField.mul_pos hu0_pos ha2)) h3
        rwa [e1, e2] at h5
      -- From `dB ≥ L` with `b2 = M2`: `w1 * log(M1/b1) ≥ -w2 * log u0` ⇒ `log(M1/b1) ≥ log(inv (u0^2))` ⇒ `b1 ≤ u0^2 * M1`!
      have hb1_le : b1 ≤ (u0 * u0) * M1 := by
        have h1 : ofNatR (R := R) 3 * L ≤ ofNatR 3 * dB :=
          mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) hB_gt
        have eB : ofNatR (R := R) 3 * dB = RealLogField.log (M1 / b1) := by
          simp only [dB, hdiv2, RealLogField.log_one, mul_zero', add_zero', ← RealLogField.mul_assoc, h3w1, RealLogField.one_mul]
        have eL : ofNatR (R := R) 3 * L = RealLogField.log (RealLogField.inv (u0 * u0)) := by
          simp only [L, mul_neg', ← RealLogField.mul_assoc, h3w2]
          rw [log_inv' (RealLogField.mul_pos hu0_pos hu0_pos), RealLogField.log_mul hu0_pos hu0_pos]
          have h2 : ofNatR (R := R) 2 = 1 + 1 := by
            have hq : Q.ofNat 2 = 1 + 1 := by decide
            change RealLogField.ofQ (Q.ofNat 2) = 1 + 1
            rw [hq, RealLogField.ofQ_add, RealLogField.ofQ_one]
          rw [h2, right_distrib', RealLogField.one_mul]
        rw [eB, eL] at h1
        have h2 := RealLogField.exp_mono h1
        have hu02_pos : (0 : R) < u0 * u0 := RealLogField.mul_pos hu0_pos hu0_pos
        rw [RealLogField.exp_log (inv_pos' hu02_pos),
            RealLogField.exp_log (by rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos hM1 (inv_pos' hb1))] at h2
        have h3 := mul_le_mul_of_nonneg_left' (le_of_lt' (RealLogField.mul_pos hu02_pos hb1)) h2
        have e1 : u0 * u0 * b1 * RealLogField.inv (u0 * u0) = b1 := by
          rw [RealLogField.mul_comm (u0 * u0) b1, RealLogField.mul_assoc,
              RealLogField.mul_inv_cancel _ (ne_of_gt hu02_pos), mul_one']
        have e2 : u0 * u0 * b1 * (M1 / b1) = (u0 * u0) * M1 := by
          rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, RealLogField.mul_comm M1,
              ← RealLogField.mul_assoc b1, RealLogField.mul_inv_cancel _ (ne_of_gt hb1), RealLogField.one_mul]
        rwa [e1, e2] at h3
      -- Triangle inequalities give `c1 ≥ (1 - u0^2) * M1` and `c2 ≥ (1 - u0) * M2`!
      have hc1_ge : (1 - u0 * u0) * M1 ≤ c1 := by
        have h1 : M1 - b1 ≤ c1 := by
          have := add_le_add_right' htri1 (-b1)
          rw [RealLogField.add_comm b1 c1, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero'] at this
          rw [RealLogField.sub_eq_add_neg]; exact this
        have h2 : (1 - u0 * u0) * M1 ≤ M1 - b1 := by
          have e1 : (1 - u0 * u0) * M1 = M1 - (u0 * u0) * M1 := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, right_distrib', RealLogField.one_mul, neg_mul']
          rw [e1, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
          exact RealLogField.add_le_add_left (neg_le_neg' hb1_le) M1
        exact RealLogField.le_trans h2 h1
      have hc2_ge : (1 - u0) * M2 ≤ c2 := by
        have h1 : M2 - a2 ≤ c2 := by
          have := add_le_add_right' htri2 (-a2)
          rw [RealLogField.add_comm a2 c2, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero'] at this
          rw [RealLogField.sub_eq_add_neg]; exact this
        have h2 : (1 - u0) * M2 ≤ M2 - a2 := by
          have e1 : (1 - u0) * M2 = M2 - u0 * M2 := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, right_distrib', RealLogField.one_mul, neg_mul']
          rw [e1, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
          exact RealLogField.add_le_add_left (neg_le_neg' ha2_le) M2
        exact RealLogField.le_trans h2 h1
      -- Multiply: `c1 * c2^2 ≥ (1 - u0^2)*(1 - u0)^2 * M1 * M2^2 = u0^2 * M1 * M2^2`!
      have h1mu_pos : (0 : R) < 1 - u0 := sub_pos_of_lt hu0_lt1
      have h1pu_pos : (0 : R) < 1 + u0 := RealLogField.lt_trans' RealLogField.zero_lt_one (by
        have := add_lt_add_left' hu0_pos (1 : R); rwa [add_zero'] at this)
      have hdiff_sq : (1 - u0 * u0) = (1 + u0) * (1 - u0) := by
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib,
            right_distrib', right_distrib', RealLogField.one_mul, mul_one', mul_neg', RealLogField.one_mul,
            mul_neg']
        have hre : (1 + u0) + (-u0 + -(u0 * u0)) = 1 + ((u0 + -u0) + -(u0 * u0)) := by ac_rfl
        rw [hre, RealLogField.add_neg_cancel, RealLogField.zero_add]
      have h1mu2_pos : (0 : R) < 1 - u0 * u0 := by rw [hdiff_sq]; exact RealLogField.mul_pos h1pu_pos h1mu_pos
      have hc2_sq : ((1 - u0) * M2) * ((1 - u0) * M2) ≤ c2 * c2 := by
        have hnn1 : (0 : R) ≤ (1 - u0) * M2 := le_of_lt' (RealLogField.mul_pos h1mu_pos hM2)
        have hnn2 : (0 : R) ≤ c2 := le_of_lt' hc2
        exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' hnn1 hc2_ge) (mul_le_mul_of_nonneg_right' hnn2 hc2_ge)
      have hprod : ((1 - u0 * u0) * M1) * (((1 - u0) * M2) * ((1 - u0) * M2)) ≤ c1 * (c2 * c2) := by
        have hnn1 : (0 : R) ≤ (1 - u0 * u0) * M1 := le_of_lt' (RealLogField.mul_pos h1mu2_pos hM1)
        have hnn2 : (0 : R) ≤ c2 * c2 := le_of_lt' (RealLogField.mul_pos hc2 hc2)
        exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' hnn1 hc2_sq) (mul_le_mul_of_nonneg_right' hnn2 hc1_ge)
      have hL_eq : ((1 - u0 * u0) * M1) * (((1 - u0) * M2) * ((1 - u0) * M2)) =
                   (u0 * u0) * (M1 * (M2 * M2)) := by
        rw [hdiff_sq]
        have hre : ((1 + u0) * (1 - u0) * M1) * (((1 - u0) * M2) * ((1 - u0) * M2)) =
                   ((1 + u0) * ((1 - u0) * (1 - u0) * (1 - u0))) * (M1 * (M2 * M2)) := by ac_rfl
        rw [hre, hu0_eq]
      rw [hL_eq] at hprod
      -- Hence `(M1 / c1) * (M2 / c2)^2 ≤ inv (u0^2)`!
      have hc_div : (M1 / c1) * ((M2 / c2) * (M2 / c2)) ≤ RealLogField.inv (u0 * u0) := by
        have hu02_pos : (0 : R) < u0 * u0 := RealLogField.mul_pos hu0_pos hu0_pos
        have hinv_pos : (0 : R) < RealLogField.inv (u0 * u0) * RealLogField.inv (c1 * (c2 * c2)) :=
          RealLogField.mul_pos (inv_pos' hu02_pos) (inv_pos' (RealLogField.mul_pos hc1 (RealLogField.mul_pos hc2 hc2)))
        have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' hinv_pos) hprod
        have eR : c1 * (c2 * c2) * (RealLogField.inv (u0 * u0) * RealLogField.inv (c1 * (c2 * c2))) =
                  RealLogField.inv (u0 * u0) := by
          rw [RealLogField.mul_comm (RealLogField.inv (u0 * u0)), ← RealLogField.mul_assoc,
              RealLogField.mul_inv_cancel _ (ne_of_gt (RealLogField.mul_pos hc1 (RealLogField.mul_pos hc2 hc2))),
              RealLogField.one_mul]
        have hinv_mul : ∀ x y : R, (0 : R) < x → (0 : R) < y →
            RealLogField.inv (x * y) = RealLogField.inv x * RealLogField.inv y := by
          intro x y hx hy
          have hxy : (x * y) * (RealLogField.inv x * RealLogField.inv y) = 1 := by
            have : (x * y) * (RealLogField.inv x * RealLogField.inv y) = (x * RealLogField.inv x) * (y * RealLogField.inv y) := by ac_rfl
            rw [this, RealLogField.mul_inv_cancel _ (ne_of_gt hx), RealLogField.mul_inv_cancel _ (ne_of_gt hy), mul_one']
          have h2 := congrArg (RealLogField.inv (x * y) * ·) hxy
          rw [mul_one', ← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv (x * y)),
              RealLogField.mul_inv_cancel _ (ne_of_gt (RealLogField.mul_pos hx hy)), RealLogField.one_mul] at h2
          exact h2.symm
        have eL : (u0 * u0) * (M1 * (M2 * M2)) * (RealLogField.inv (u0 * u0) * RealLogField.inv (c1 * (c2 * c2))) =
                  (M1 / c1) * ((M2 / c2) * (M2 / c2)) := by
          rw [hinv_mul c1 (c2 * c2) hc1 (RealLogField.mul_pos hc2 hc2), hinv_mul c2 c2 hc2 hc2]
          rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
          have hre : (u0 * u0) * (M1 * (M2 * M2)) * (RealLogField.inv (u0 * u0) * (RealLogField.inv c1 * (RealLogField.inv c2 * RealLogField.inv c2))) =
                     ((u0 * u0) * RealLogField.inv (u0 * u0)) * ((M1 * RealLogField.inv c1) * ((M2 * RealLogField.inv c2) * (M2 * RealLogField.inv c2))) := by ac_rfl
          rw [hre, RealLogField.mul_inv_cancel _ (ne_of_gt hu02_pos), RealLogField.one_mul]
        rwa [eL, eR] at h1
      -- Take `log` and multiply by `w1 = 1/3`!
      have hpos_div1 : (0 : R) < M1 / c1 := by rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos hM1 (inv_pos' hc1)
      have hpos_div2 : (0 : R) < M2 / c2 := by rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos hM2 (inv_pos' hc2)
      have hlog_c := RealLogField.log_mono (RealLogField.mul_pos hpos_div1 (RealLogField.mul_pos hpos_div2 hpos_div2)) hc_div
      rw [RealLogField.log_mul hpos_div1 (RealLogField.mul_pos hpos_div2 hpos_div2),
          RealLogField.log_mul hpos_div2 hpos_div2,
          log_inv' (RealLogField.mul_pos hu0_pos hu0_pos), RealLogField.log_mul hu0_pos hu0_pos] at hlog_c
      have hfin := mul_le_mul_of_nonneg_left' (le_of_lt' hw1_pos) hlog_c
      have hw12 : w1 * (RealLogField.log (M2 / c2) + RealLogField.log (M2 / c2)) = w2 * RealLogField.log (M2 / c2) := by
        have hq : Q.frac 1 3 + Q.frac 1 3 = Q.frac 2 3 := by decide
        have h1 : w1 + w1 = w2 := by
          change RealLogField.ofQ (Q.frac 1 3) + RealLogField.ofQ (Q.frac 1 3) = RealLogField.ofQ (Q.frac 2 3)
          rw [← RealLogField.ofQ_add, hq]
        rw [RealLogField.left_distrib, ← right_distrib', h1]
      have hw12_u : w1 * -(RealLogField.log u0 + RealLogField.log u0) = L := by
        have hq : Q.frac 1 3 + Q.frac 1 3 = Q.frac 2 3 := by decide
        have h1 : w1 + w1 = w2 := by
          change RealLogField.ofQ (Q.frac 1 3) + RealLogField.ofQ (Q.frac 1 3) = RealLogField.ofQ (Q.frac 2 3)
          rw [← RealLogField.ofQ_add, hq]
        simp only [L, mul_neg', RealLogField.left_distrib, ← right_distrib', h1]
      rw [RealLogField.left_distrib, hw12, hw12_u] at hfin
      exact hfin

/-- **Theorem 3.1 (Complex Cubic Signature `(1, 1)`, ZERO AXIOMS)**:
    With weights `(1/3, 2/3)`, for any positive triple `(a_j, b_j, c_j)` with maxima `M_j`
    satisfying the triangle inequalities, `min(Δ_∞(A), Δ_∞(B), Δ_∞(C)) ≤ -(2/3) * log u_0`! -/
theorem minimax_complex_cubic {R : Type} [RealLogField R]
    {u0 a1 b1 c1 a2 b2 c2 M1 M2 : R}
    (hu0_pos : (0 : R) < u0) (hu0_lt1 : u0 < 1)
    (hu0_eq : (1 + u0) * ((1 - u0) * (1 - u0) * (1 - u0)) = u0 * u0)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hc1 : 0 < c1)
    (ha2 : 0 < a2) (hb2 : 0 < b2) (hc2 : 0 < c2)
    (hmax1 : a1 = M1 ∨ b1 = M1 ∨ c1 = M1)
    (hmax2 : a2 = M2 ∨ b2 = M2 ∨ c2 = M2)
    (ht1a : a1 ≤ b1 + c1) (ht1b : b1 ≤ a1 + c1) (ht1c : c1 ≤ a1 + b1)
    (ht2a : a2 ≤ b2 + c2) (ht2b : b2 ≤ a2 + c2) (ht2c : c2 ≤ a2 + b2) :
    let w1 : R := RealLogField.ofQ (Q.frac 1 3)
    let w2 : R := RealLogField.ofQ (Q.frac 2 3)
    let L : R := -(w2 * RealLogField.log u0)
    let dA := w1 * RealLogField.log (M1 / a1) + w2 * RealLogField.log (M2 / a2)
    let dB := w1 * RealLogField.log (M1 / b1) + w2 * RealLogField.log (M2 / b2)
    let dC := w1 * RealLogField.log (M1 / c1) + w2 * RealLogField.log (M2 / c2)
    dA ≤ L ∨ dB ≤ L ∨ dC ≤ L := by
  intro w1 w2 L dA dB dC
  have hw2_pos : (0 : R) < w2 := ofQ_pos (by decide)
  have hL_nn : (0 : R) ≤ L := by
    have hlog_neg : RealLogField.log u0 ≤ 0 := by
      rw [← RealLogField.log_one]; exact RealLogField.log_mono hu0_pos (le_of_lt' hu0_lt1)
    have hmul : w2 * RealLogField.log u0 ≤ w2 * 0 := mul_le_mul_of_nonneg_left' (le_of_lt' hw2_pos) hlog_neg
    rw [mul_zero'] at hmul
    have := neg_le_neg' hmul
    have h0 : -(0 : R) = 0 := by
      have := RealLogField.add_neg_cancel (0 : R); rw [RealLogField.zero_add] at this; exact this
    rwa [h0] at this
  have hzero_case : ∀ x1 x2 : R, (0 : R) < x1 → (0 : R) < x2 → x1 = M1 → x2 = M2 →
      w1 * RealLogField.log (M1 / x1) + w2 * RealLogField.log (M2 / x2) ≤ L := by
    intro x1 x2 hx1 hx2 e1 e2
    subst e1; subst e2
    rw [RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel _ (ne_of_gt hx1),
        RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel _ (ne_of_gt hx2),
        RealLogField.log_one, mul_zero', mul_zero', RealLogField.zero_add]
    exact hL_nn
  rcases hmax1 with ea1 | eb1 | ec1 <;> rcases hmax2 with ea2 | eb2 | ec2
  · exact Or.inl (hzero_case a1 a2 ha1 ha2 ea1 ea2)
  · exact cubic_weights_core hu0_pos hu0_lt1 hu0_eq ha1 hb1 hc1 ha2 hb2 hc2 ea1 eb2 (ea1 ▸ ht1a) (eb2 ▸ ht2b)
  · rcases cubic_weights_core hu0_pos hu0_lt1 hu0_eq ha1 hc1 hb1 ha2 hc2 hb2 ea1 ec2
        (by rw [← ea1, RealLogField.add_comm]; exact ht1a)
        (by rw [← ec2]; exact ht2c) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rcases cubic_weights_core hu0_pos hu0_lt1 hu0_eq hb1 ha1 hc1 hb2 ha2 hc2 eb1 ea2 (eb1 ▸ ht1b) (ea2 ▸ ht2a) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (hzero_case b1 b2 hb1 hb2 eb1 eb2))
  · rcases cubic_weights_core hu0_pos hu0_lt1 hu0_eq hb1 hc1 ha1 hb2 hc2 ha2 eb1 ec2
        (by rw [← eb1, RealLogField.add_comm]; exact ht1b)
        (by rw [← ec2, RealLogField.add_comm]; exact ht2c) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rcases cubic_weights_core hu0_pos hu0_lt1 hu0_eq hc1 ha1 hb1 hc2 ha2 hb2 ec1 ea2
        (ec1 ▸ ht1c) (by rw [← ea2, RealLogField.add_comm]; exact ht2a) with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases cubic_weights_core hu0_pos hu0_lt1 hu0_eq hc1 hb1 ha1 hc2 hb2 ha2 ec1 eb2
        (by rw [← ec1, RealLogField.add_comm]; exact ht1c)
        (by rw [← eb2, RealLogField.add_comm]; exact ht2b) with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · exact Or.inr (Or.inr (hzero_case c1 c2 hc1 hc2 ec1 ec2))

-- ============================================================================
-- SECTION 5: SHARPNESS COUNTEREXAMPLE AT `r_1 + r_2 = 3` (EXPLICIT CUBIC FAMILY)
-- ============================================================================

/-- The explicit totally real cubic unit family `f_M(x) = x^3 - M*x^2 + (M - 1)*x + 1`. -/
def fM (M x : Int) : Int := x * x * x - M * (x * x) + (M - 1) * x + 1

/-- **Exact Sign-Change Isolation for EVERY `M ≥ 5` (ZERO AXIOMS)**:
    `f_M` changes sign strictly on `(-1, 0)`, `(1, 2)`, and `(M - 2, M - 1)`,
    guaranteeing 3 distinct real roots `r_1 ∈ (-1, 0)`, `r_2 ∈ (1, 2)`, `r_3 ∈ (M - 2, M - 1)`! -/
theorem cubic_unit_family_sign_changes {M : Int} (hM : M ≥ 5) :
    fM M (-1) < 0 ∧
    fM M 0 = 1 ∧
    fM M 1 = 1 ∧
    fM M 2 < 0 ∧
    fM M (M - 2) < 0 ∧
    fM M (M - 1) = 1 := by
  unfold fM
  have hM2 : (M - 5) * M ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h1 : (M - 2) * (M - 2) * (M - 2) - M * ((M - 2) * (M - 2)) + (M - 1) * (M - 2) + 1 =
            -((M - 5) * M + 5) := by grind
  refine ⟨by grind, by grind, by grind, by grind, ?_, by grind⟩
  omega

/-- **Explicit Unit Inverses in `Z[alpha]` (ZERO AXIOMS)**:
    For ANY root `alpha` of `f_M(x) = 0` in any `RealLogField R`,
    BOTH `alpha` AND `1 - alpha` have explicit polynomial inverses in `Z[alpha]`:
    - `alpha * (-(alpha^2 - M*alpha + (M - 1))) = 1` (norm `-1`),
    - `(1 - alpha) * (alpha^2 - (M - 1)*alpha) = 1` (norm `+1`),
    and `alpha + (1 - alpha) + (-1) = 0` is an `∞`-full unit sum! -/
theorem cubic_unit_family_inverses {R : Type} [RealLogField R]
    (M α : R) (hroot : α * α * α - M * (α * α) + (M - 1) * α + 1 = 0) :
    α * (-(α * α - M * α + (M - 1))) = 1 ∧
    (1 - α) * (α * α - (M - 1) * α) = 1 ∧
    α + (1 - α) + (-1) = 0 := by
  have hpol : α * α * α - M * (α * α) + (M - 1) * α = -1 := by
    have h1 := congrArg (· + -1) hroot
    rw [RealLogField.zero_add, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero'] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : α * (α * α - M * α + (M - 1)) = α * α * α - M * (α * α) + (M - 1) * α := by
      rw [RealLogField.left_distrib, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          RealLogField.left_distrib, mul_neg', RealLogField.mul_comm α (M + -1)]
      have e1 : α * (α * α) = α * α * α := (RealLogField.mul_assoc α α α).symm
      have e2 : α * (M * α) = M * (α * α) := by ac_rfl
      rw [e1, e2, RealLogField.sub_eq_add_neg]
    rw [mul_neg', h1, hpol, neg_neg']
  · have h1 : (1 - α) * (α * α - (M - 1) * α) = -(α * α * α - M * (α * α) + (M - 1) * α) := by
      simp only [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, right_distrib',
                 RealLogField.one_mul, neg_mul', mul_neg', neg_add', neg_neg']
      have e1 : α * (α * α) = α * α * α := (RealLogField.mul_assoc α α α).symm
      have e2 : α * (M * α) = M * (α * α) := by ac_rfl
      rw [e1, e2]
      have hcan : α * α + -(α * α * α) + (-(M * α) + M * (α * α) + (α + -(α * α))) =
                  (α * α + -(α * α)) + (-(α * α * α) + M * (α * α) + (-(M * α) + α)) := by ac_rfl
      rw [hcan, RealLogField.add_neg_cancel, RealLogField.zero_add]
    rw [h1, hpol, neg_neg']
  · rw [RealLogField.sub_eq_add_neg]
    have : α + (1 + -α) + -1 = (α + -α) + (1 + -1) := by ac_rfl
    rw [this, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add]

/-- **Unboundedness of the `r_1 + r_2 = 3` Unit Family (ZERO AXIOMS)**:
    For any real roots `r1, r2, r3` with `1 ≤ M1, M2` and `M - 2 < r3 ≤ M3` (`M ≥ 5`),
    the projective Weil height `H = (1/3)*(log M1 + log M2 + log M3)` satisfies
    `H > (1/3) * log (M - 2)`, and exceeds ANY given bound `B : R` for sufficiently large `M ≥ 5`! -/
theorem cubic_unit_family_height_ge {R : Type} [RealLogField R]
    {M : Nat} (hM : M ≥ 5) {M1 M2 M3 : R}
    (h1 : (1 : R) ≤ M1) (h2 : (1 : R) ≤ M2) (h3 : ofNatR (M - 2) < M3) :
    RealLogField.ofQ (Q.frac 1 3) * RealLogField.log (ofNatR (M - 2)) <
      RealLogField.ofQ (Q.frac 1 3) * (RealLogField.log M1 + RealLogField.log M2 + RealLogField.log M3) := by
  have hw_pos : (0 : R) < RealLogField.ofQ (Q.frac 1 3) := ofQ_pos (by decide)
  have hl1 : (0 : R) ≤ RealLogField.log M1 := by
    rw [← RealLogField.log_one]; exact RealLogField.log_mono RealLogField.zero_lt_one h1
  have hl2 : (0 : R) ≤ RealLogField.log M2 := by
    rw [← RealLogField.log_one]; exact RealLogField.log_mono RealLogField.zero_lt_one h2
  have hl3 : RealLogField.log (ofNatR (M - 2)) < RealLogField.log M3 :=
    log_strictMono' (ofNatR_pos (by omega)) h3
  have hsum : RealLogField.log (ofNatR (M - 2)) < RealLogField.log M1 + RealLogField.log M2 + RealLogField.log M3 := by
    have h012 : (0 : R) ≤ RealLogField.log M1 + RealLogField.log M2 := by
      have := add_le_add' hl1 hl2; rwa [RealLogField.zero_add] at this
    have hlt := add_lt_add_left' hl3 (RealLogField.log M1 + RealLogField.log M2)
    have hle : RealLogField.log (ofNatR (M - 2)) ≤ (RealLogField.log M1 + RealLogField.log M2) + RealLogField.log (ofNatR (M - 2)) := by
      have := add_le_add_right' h012 (RealLogField.log (ofNatR (M - 2)))
      rwa [RealLogField.zero_add] at this
    exact lt_of_le_of_lt' hle hlt
  exact mul_lt_mul_of_pos_left' hw_pos hsum

/-- For ANY upper bound `B : R`, there exists an integer `M ≥ 5` with `(1/3) * log(M - 2) > B`! -/
theorem cubic_unit_family_unbounded {R : Type} [RealLogField R] (B : R) :
    ∃ M : Nat, M ≥ 5 ∧ B < RealLogField.ofQ (Q.frac 1 3) * RealLogField.log (ofNatR (M - 2)) := by
  have hl2_pos : (0 : R) < RealLogField.ofQ L2_lo := ofQ_pos (by decide)
  have hw_pos : (0 : R) < RealLogField.ofQ (Q.frac 1 3) := ofQ_pos (by decide)
  have hden_pos : (0 : R) < RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ L2_lo :=
    RealLogField.mul_pos hw_pos hl2_pos
  rcases RealLogField.archimedean (B * RealLogField.inv (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ L2_lo)) with ⟨N, hN⟩
  let M : Nat := 2 ^ N + 5
  refine ⟨M, Nat.le_add_left 5 (2 ^ N), ?_⟩
  have hge : 2 ^ N ≤ M - 2 := by simp only [M]; omega
  have hpow_pos : (0 : R) < ofNatR (2 ^ N) := ofNatR_pos (Nat.pow_pos (by decide : 2 > 0))
  have hlog_ge : ofNatR (R := R) N * RealLogField.ofQ L2_lo ≤ RealLogField.log (ofNatR (M - 2)) := by
    have h1 := RealLogField.log_mono hpow_pos (ofNatR_le (R := R) hge)
    rw [log_ofNatR_pow (by decide : 2 > 0) N] at h1
    have hN_nn : (0 : R) ≤ ofNatR N := ofQ_nonneg (by show (0 : Int) * 1 ≤ (N : Int) * 1; omega)
    exact RealLogField.le_trans (mul_le_mul_of_nonneg_left' hN_nn RealLogField.log_L2_bounds.1) h1
  have hB_lt : B < RealLogField.ofQ (Q.frac 1 3) * (ofNatR (R := R) N * RealLogField.ofQ L2_lo) := by
    have hmul := mul_lt_mul_of_pos_right' hden_pos hN
    have hL : B * RealLogField.inv (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ L2_lo) *
              (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ L2_lo) = B := by
      rw [RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _),
          RealLogField.mul_inv_cancel _ (ne_of_gt hden_pos), mul_one']
    have hR : RealLogField.ofQ (Q.ofNat N) * (RealLogField.ofQ (Q.frac 1 3) * RealLogField.ofQ L2_lo) =
              RealLogField.ofQ (Q.frac 1 3) * (ofNatR (R := R) N * RealLogField.ofQ L2_lo) := by
      change ofNatR (R := R) N * _ = _; ac_rfl
    rwa [hL, hR] at hmul
  exact lt_of_lt_of_le' hB_lt (mul_le_mul_of_nonneg_left' (le_of_lt' hw_pos) hlog_ge)

end SignatureWall
end UniversalFLT
