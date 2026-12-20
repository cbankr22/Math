/-
  GaussianFLT/AbelAndFinite.lean
  Complete, zero-sorry, pure-kernel Lean 4 proofs of:
  1. Generic odd-power alternating sum factorization `a^(2m+1) + b^(2m+1) = (a + b) * altSum a b (2m+1)`
     and Abel's coprime-gcd bound (`d ∣ a + b ∧ d ∣ altSum a b n → d ∣ n * b^(n-1)`).
  2. Abel's 2-adic lower bound `max (norm x) (norm y) (norm z) ≥ 2^(p - 2)` for EVERY odd
     exponent `p ≥ 3` and coprime nonzero solution `x^p + y^p = z^p` in ALL THREE rings:
       - `GaussInt` (`Z[i]`)
       - `SqrtNeg2` (`Z[sqrt(-2)]`)
       - `Heegner7` (`O_{Q(sqrt(-7))}`)
     Combined with `CoverX`, this formally eliminates ALL primes `p ≥ 11` in `Z[i]` and
     `Z[sqrt(-2)]` and ALL primes `p ≥ 13` in `Q(sqrt(-7))` with ZERO computer search!
  3. Sophie Germain's mod-25 criterion over `Z[i]`, Abel's UFD splitting for `p = 5, 7` in `Z[i]`,
     and 100% pure-kernel (`decide`, ZERO `native_decide`) elimination of:
       - `p = 7` in `GaussInt` (`max norm < 55^2`)
       - `p = 5` in `GaussInt` (`max norm < 913^2`)
       - `p = 7` in `SqrtNeg2` (`42` Abel triples), `p = 11` (`63` triples) and `p = 7` (`546` triples) in `Heegner7`.
-/
import GaussianFLT.Basic
import GaussianFLT.DescentFour
import GaussianFLT.CoverX

namespace GaussianFLT
open NormEuclidean

-- ============================================================================
-- PART 1: GENERIC ODD-POWER ALTERNATING SUM & ABEL'S GCD THEOREM
-- ============================================================================

section GenericAbel
variable {R : Type} [NormEuclidean R]

theorem neg_zero' : -(0 : R) = 0 := by
  have h := add_neg_cancel (0 : R); rw [zero_add] at h; exact h

theorem sub_zero' (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero', add_zero]

theorem neg_add' (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
      rw [add_assoc a, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a), ← add_assoc a]
    rw [h1, add_neg_cancel, add_neg_cancel, add_zero]
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := congrArg (-(a + b) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

/-- Alternating geometric sum: `altSum a b n = sum_{j=0}^{n-1} (-1)^j a^{n-1-j} b^j`. -/
def altSum (a b : R) : Nat → R
  | 0 => 0
  | n + 1 => a ^ n - b * altSum a b n

theorem mul_altSum_even_odd (a b : R) : ∀ n : Nat,
    (a + b) * altSum a b (2 * n) = a ^ (2 * n) - b ^ (2 * n) ∧
    (a + b) * altSum a b (2 * n + 1) = a ^ (2 * n + 1) + b ^ (2 * n + 1)
  | 0 => by
    constructor
    · simp [altSum, mul_zero, pow_zero, sub_self]
    · simp [altSum, pow_zero, mul_zero, sub_zero', mul_one, pow_succ, one_mul]
  | n + 1 => by
    rcases mul_altSum_even_odd a b n with ⟨_, hodd⟩
    have heven : (a + b) * altSum a b (2 * n + 2) = a ^ (2 * n + 2) - b ^ (2 * n + 2) := by
      show (a + b) * (a ^ (2 * n + 1) - b * altSum a b (2 * n + 1)) = _
      have h1 : (a + b) * (a ^ (2 * n + 1) - b * altSum a b (2 * n + 1)) =
          (a + b) * a ^ (2 * n + 1) - b * ((a + b) * altSum a b (2 * n + 1)) := by
        rw [sub_eq_add_neg, left_distrib, sub_eq_add_neg]
        have : (a + b) * -(b * altSum a b (2 * n + 1)) = -(b * ((a + b) * altSum a b (2 * n + 1))) := by
          rw [mul_neg, ← mul_assoc, mul_comm (a + b) b, mul_assoc]
        rw [this]
      rw [h1, hodd, right_distrib, left_distrib]
      have ha : a * a ^ (2 * n + 1) = a ^ (2 * n + 2) := by rw [pow_succ a (2 * n + 1), mul_comm]
      have hb : b * b ^ (2 * n + 1) = b ^ (2 * n + 2) := by rw [pow_succ b (2 * n + 1), mul_comm]
      rw [ha, hb, sub_eq_add_neg, neg_add', add_assoc,
          ← add_assoc (b * a ^ (2 * n + 1)), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    refine ⟨heven, ?_⟩
    show (a + b) * (a ^ (2 * n + 2) - b * altSum a b (2 * n + 2)) = _
    have h1 : (a + b) * (a ^ (2 * n + 2) - b * altSum a b (2 * n + 2)) =
        (a + b) * a ^ (2 * n + 2) - b * ((a + b) * altSum a b (2 * n + 2)) := by
      rw [sub_eq_add_neg, left_distrib]
      have : (a + b) * -(b * altSum a b (2 * n + 2)) = -(b * ((a + b) * altSum a b (2 * n + 2))) := by
        rw [mul_neg, ← mul_assoc, mul_comm (a + b) b, mul_assoc]
      rw [this, ← sub_eq_add_neg]
    rw [h1, heven, right_distrib]
    have hdist : b * (a ^ (2 * n + 2) - b ^ (2 * n + 2)) = b * a ^ (2 * n + 2) - b * b ^ (2 * n + 2) := by
      rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
    rw [hdist]
    have ha : a * a ^ (2 * n + 2) = a ^ (2 * n + 3) := by rw [pow_succ a (2 * n + 2), mul_comm]
    have hb : b * b ^ (2 * n + 2) = b ^ (2 * n + 3) := by rw [pow_succ b (2 * n + 2), mul_comm]
    rw [ha, hb, sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg, add_assoc,
        ← add_assoc (b * a ^ (2 * n + 2)), add_neg_cancel, zero_add]; rfl

theorem mul_altSum_odd (a b : R) (m : Nat) :
    (a + b) * altSum a b (2 * m + 1) = a ^ (2 * m + 1) + b ^ (2 * m + 1) :=
  (mul_altSum_even_odd a b m).2

/-- Repeated cancellation of an irreducible `p` from `p^k ∣ s * q` when `p ∤ q`. -/
theorem pow_dvd_of_pow_dvd_mul {p s q : R} (hp : Irreducible p) (hnq : ¬ Dvd p q) :
    ∀ k : Nat, Dvd (p ^ k) (s * q) → Dvd (p ^ k) s
  | 0, _ => ⟨s, by rw [pow_zero, one_mul]⟩
  | k + 1, h => by
    have hp_sq : Dvd p (s * q) := dvd_trans ⟨p ^ k, by rw [pow_succ, mul_comm]⟩ h
    have hp_s : Dvd p s := by
      cases irreducible_dvd_mul hp hp_sq with
      | inl hs => exact hs
      | inr hq => exact absurd hq hnq
    rcases hp_s with ⟨s', hs'⟩
    have hp_ne : p ≠ 0 := fun h0 => by
      have := hp.1; rw [h0, (norm_eq_zero 0).mpr rfl] at this; omega
    have h' : Dvd (p ^ k) (s' * q) := by
      rcases h with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : p * (s' * q) = p * (p ^ k * t) := by
        rw [← mul_assoc, ← hs', ht, pow_succ, mul_comm (p ^ k) p, mul_assoc]
      exact mul_left_cancel hp_ne hmul
    rcases pow_dvd_of_pow_dvd_mul hp hnq k h' with ⟨u, hu⟩
    exact ⟨u, by rw [hs', hu, pow_succ, mul_comm (p ^ k) p, mul_assoc]⟩

/-- If `π ∣ (a - 1)` and `π ∣ (b - 1)`, then `altSum a b (2*m + 1) ≡ 1 (mod π)` and
    `altSum a b (2*m) ≡ 0 (mod π)`. -/
theorem altSum_mod_pi {π a b : R} (ha : Dvd π (a - 1)) (hb : Dvd π (b - 1)) :
    ∀ m : Nat, Dvd π (altSum a b (2 * m)) ∧ Dvd π (altSum a b (2 * m + 1) - 1) := by
  have pow_mod : ∀ k : Nat, Dvd π (a ^ k - 1) := by
    intro k; induction k with
    | zero => rw [pow_zero, sub_self]; exact dvd_zero π
    | succ k ih =>
      have : a ^ (k + 1) - 1 = a ^ k * (a - 1) + (a ^ k - 1) := by
        rw [pow_succ, sub_eq_add_neg (a ^ k * a), sub_eq_add_neg a, sub_eq_add_neg (a ^ k),
            left_distrib, mul_neg, mul_one, add_assoc, ← add_assoc (-(a ^ k)), neg_add_cancel, zero_add]
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right ha _) ih
  intro m; induction m with
  | zero =>
    constructor
    · exact dvd_zero π
    · simp [altSum, pow_zero, mul_zero, sub_zero', sub_self]; exact dvd_zero π
  | succ m ih =>
    rcases ih with ⟨_, hodd⟩
    have heven : Dvd π (altSum a b (2 * m + 2)) := by
      show Dvd π (a ^ (2 * m + 1) - b * altSum a b (2 * m + 1))
      have : a ^ (2 * m + 1) - b * altSum a b (2 * m + 1) =
          (a ^ (2 * m + 1) - 1) - b * (altSum a b (2 * m + 1) - 1) - (b - 1) := by
        simp only [sub_eq_add_neg]
        rw [left_distrib, mul_neg, mul_one, neg_add', neg_neg, neg_add', neg_neg]
        have h1 : a ^ (2 * m + 1) + -(1 : R) + (-(b * altSum a b (2 * m + 1)) + b) =
                  a ^ (2 * m + 1) + -(b * altSum a b (2 * m + 1)) + (b + -(1 : R)) := by
          rw [add_assoc (a ^ (2 * m + 1)), add_comm (-(1 : R)), ← add_assoc (a ^ (2 * m + 1)),
              add_assoc (a ^ (2 * m + 1)), add_assoc (-(b * altSum a b (2 * m + 1))),
              add_comm b (-(1 : R)), ← add_assoc]
        have h2 : (b + -(1 : R)) + (-b + (1 : R)) = 0 := by
          rw [add_assoc b, ← add_assoc (-(1 : R)) (-b), add_comm (-(1 : R)) (-b),
              add_assoc (-b), neg_add_cancel, add_zero, add_neg_cancel]
        rw [h1, add_assoc, h2, add_zero]
      rw [this]
      exact dvd_sub (dvd_sub (pow_mod (2 * m + 1)) (dvd_mul_of_dvd_right hodd b)) hb
    refine ⟨heven, ?_⟩
    show Dvd π (a ^ (2 * m + 2) - b * altSum a b (2 * m + 2) - 1)
    have : a ^ (2 * m + 2) - b * altSum a b (2 * m + 2) - 1 =
        (a ^ (2 * m + 2) - 1) - b * altSum a b (2 * m + 2) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          add_assoc, add_comm (-(b * altSum a b (2 * m + 2))), ← add_assoc]
    rw [this]
    exact dvd_sub (pow_mod (2 * m + 2)) (dvd_mul_of_dvd_right heven b)

/-- Generic 2-adic Abel lower bound for ANY norm-Euclidean ring `R` having an irreducible `π`
    of norm `2` satisfying `O/(π) ≅ F_2` and the parallelogram norm bound
    `norm (a + b) ≤ 2 * (norm a + norm b)`. -/
theorem generic_abel_two_adic {π : R}
    (hπ_irr : Irreducible π) (hπ_norm : norm π = 2)
    (hmod2 : ∀ a : R, Dvd π a ∨ Dvd π (a - 1))
    (hpara : ∀ a b : R, norm (a + b) ≤ 2 * (norm a + norm b))
    (m : Nat) (hm : m ≥ 1) {a b c : R}
    (_ha : a ≠ 0) (_hb : b ≠ 0) (hc : c ≠ 0)
    (hcop_ab : IsCoprime a b) (hπ_c : Dvd π c)
    (heq : a ^ (2 * m + 1) + b ^ (2 * m + 1) = c ^ (2 * m + 1)) :
    max (norm a) (norm b) ≥ 2 ^ (2 * m - 1) := by
  have hπ_not_1 : ¬ Dvd π 1 := fun h => by
    rcases h with ⟨w, hw⟩
    have : 1 = norm π * norm w := by rw [← norm_mul, ← hw, norm_one]
    rw [hπ_norm] at this; omega
  have hπ_not_a : ¬ Dvd π a := by
    intro hpa
    have hpb_pow : Dvd π (b ^ (2 * m + 1)) := by
      have : b ^ (2 * m + 1) = c ^ (2 * m + 1) - a ^ (2 * m + 1) := by
        rw [← heq, sub_eq_add_neg, add_comm (a ^ (2 * m + 1)), add_assoc, add_neg_cancel, add_zero]
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hπ_c _ |> fun h => by rw [pow_succ]; exact h)
                    (dvd_mul_of_dvd_right hpa _ |> fun h => by rw [pow_succ]; exact h)
    have hpb : Dvd π b := irreducible_dvd_pow hπ_irr hpb_pow
    rcases hcop_ab with ⟨u, v, huv⟩
    exact hπ_not_1 (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v))
  have hπ_not_b : ¬ Dvd π b := by
    intro hpb
    have hpa_pow : Dvd π (a ^ (2 * m + 1)) := by
      have : a ^ (2 * m + 1) = c ^ (2 * m + 1) - b ^ (2 * m + 1) := by
        rw [← heq, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hπ_c _ |> fun h => by rw [pow_succ]; exact h)
                    (dvd_mul_of_dvd_right hpb _ |> fun h => by rw [pow_succ]; exact h)
    have hpa : Dvd π a := irreducible_dvd_pow hπ_irr hpa_pow
    rcases hcop_ab with ⟨u, v, huv⟩
    exact hπ_not_1 (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v))
  have ha1 : Dvd π (a - 1) := (hmod2 a).resolve_left hπ_not_a
  have hb1 : Dvd π (b - 1) := (hmod2 b).resolve_left hπ_not_b
  have halt_mod : Dvd π (altSum a b (2 * m + 1) - 1) := (altSum_mod_pi ha1 hb1 m).2
  have hπ_not_alt : ¬ Dvd π (altSum a b (2 * m + 1)) := fun h => by
    have : (1 : R) = altSum a b (2 * m + 1) - (altSum a b (2 * m + 1) - 1) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg, ← add_assoc, add_neg_cancel, zero_add]
    exact hπ_not_1 (by rw [this]; exact dvd_sub h halt_mod)
  have hπp_prod : Dvd (π ^ (2 * m + 1)) ((a + b) * altSum a b (2 * m + 1)) := by
    rw [mul_altSum_odd, heq]
    rcases hπ_c with ⟨c', hc'⟩
    exact ⟨c' ^ (2 * m + 1), by rw [hc', mul_pow]⟩
  have hπp_sum : Dvd (π ^ (2 * m + 1)) (a + b) :=
    pow_dvd_of_pow_dvd_mul hπ_irr hπ_not_alt (2 * m + 1) hπp_prod
  have hsum_ne : a + b ≠ 0 := fun h0 => by
    have : c ^ (2 * m + 1) = 0 := by rw [← heq, ← mul_altSum_odd, h0, zero_mul]
    exact pow_ne_zero hc (2 * m + 1) this
  rcases hπp_sum with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h0 => hsum_ne (by rw [hq, h0, mul_zero])
  have hnq_pos : norm q ≥ 1 := by
    have : norm q ≠ 0 := fun h0 => hq_ne ((norm_eq_zero q).mp h0); omega
  have hnorm_ge : norm (a + b) ≥ 2 ^ (2 * m + 1) := by
    have h1 : norm (a + b) = norm (π ^ (2 * m + 1)) * norm q := by rw [hq, norm_mul]
    rw [norm_pow, hπ_norm] at h1
    have h2 : 2 ^ (2 * m + 1) * 1 ≤ 2 ^ (2 * m + 1) * norm q := Nat.mul_le_mul_left _ hnq_pos
    omega
  have hpara_ab := hpara a b
  have hpow : 2 ^ (2 * m + 1) = 4 * 2 ^ (2 * m - 1) := by
    have : 2 * m + 1 = (2 * m - 1) + 2 := by omega
    rw [this, Nat.pow_succ, Nat.pow_succ]; omega
  omega

/-- Generic coprime-triple reduction: any solution `x^p + y^p = z^p` (`p ≥ 1`, nonzero `x, y, z`)
    gives a pairwise-coprime solution `x'^p + y'^p = z'^p` with `norm ≤` original norms! -/
theorem reduce_coprime_flt {p : Nat} (hp : p ≥ 1) {x y z : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (heq : x ^ p + y ^ p = z ^ p) :
    ∃ x' y' z' : R, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧
      IsCoprime x' y' ∧ IsCoprime y' z' ∧ IsCoprime z' x' ∧
      x' ^ p + y' ^ p = z' ^ p := by
  rcases reduce_coprime hx (b := y) with ⟨g, x', y', hg, hxg, hyg, hcop_xy⟩
  have hx' : x' ≠ 0 := fun h0 => hx (by rw [hxg, h0, mul_zero])
  have hy' : y' ≠ 0 := fun h0 => hy (by rw [hyg, h0, mul_zero])
  -- Prove g ∣ z from g^p ∣ z^p by strong induction on norm g!
  have pow_dvd_pow_imp : ∀ (M : Nat) (d m : R), norm d ≤ M → Dvd (d ^ p) (m ^ p) → Dvd d m := by
    intro M; induction M with
    | zero =>
      intro d m hM h
      have hd0 : d = 0 := (norm_eq_zero d).mp (Nat.eq_zero_of_le_zero hM)
      subst hd0
      rcases h with ⟨k, hk⟩
      have h0 : (0 : R) ^ p = 0 := by cases p with | zero => omega | succ p' => rw [pow_succ, mul_zero]
      rw [h0, zero_mul] at hk
      have hm0 : m = 0 := Classical.byContradiction fun hne => pow_ne_zero hne p hk
      rw [hm0]; exact dvd_refl 0
    | succ M ih =>
      intro d m hM h
      by_cases hd0 : d = 0
      · subst hd0; rcases h with ⟨k, hk⟩
        have h0 : (0 : R) ^ p = 0 := by cases p with | zero => omega | succ p' => rw [pow_succ, mul_zero]
        rw [h0, zero_mul] at hk
        have hm0 : m = 0 := Classical.byContradiction fun hne => pow_ne_zero hne p hk
        rw [hm0]; exact dvd_refl 0
      · by_cases hd1 : norm d = 1
        · rcases (isUnit_iff_norm_eq_one d).mpr hd1 with ⟨di, hdi⟩
          exact ⟨di * m, by rw [← mul_assoc, hdi, one_mul]⟩
        · have hd_gt : norm d > 1 := by
            have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); omega
          rcases exists_irreducible_dvd hd_gt with ⟨q, hq, ⟨d', hd'⟩⟩
          have hq_ne : q ≠ 0 := fun h0 => by have := hq.1; rw [h0, (norm_eq_zero 0).mpr rfl] at this; omega
          have hq_mp : Dvd q (m ^ p) := by
            rcases h with ⟨k, hk⟩
            have h1 : Dvd q (d ^ p) := by
              cases p with
              | zero => omega
              | succ p' => rw [hd', mul_pow, pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl q) _) _
            exact dvd_trans h1 ⟨k, hk⟩
          rcases irreducible_dvd_pow hq hq_mp with ⟨m', hm'⟩
          have h' : Dvd (d' ^ p) (m' ^ p) := by
            rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩
            have hmul : q ^ p * (m' ^ p) = q ^ p * (d' ^ p * k) := by
              rw [← mul_pow, ← hm', hk, hd', mul_pow, mul_assoc]
            exact mul_left_cancel (pow_ne_zero hq_ne p) hmul
          have hd'_lt : norm d' < norm d := by
            have hnm : norm d = norm q * norm d' := by rw [hd', norm_mul]
            have hd'_ne : d' ≠ 0 := fun h0 => hd0 (by rw [hd', h0, mul_zero])
            have hnd'_pos : norm d' ≥ 1 := by have : norm d' ≠ 0 := fun h0 => hd'_ne ((norm_eq_zero d').mp h0); omega
            have : 2 * norm d' ≤ norm q * norm d' := Nat.mul_le_mul_right _ hq.1
            omega
          rcases ih d' m' (by omega) h' with ⟨t, ht⟩
          exact ⟨t, by rw [hm', ht, hd', mul_assoc]⟩
  have hgp_zp : Dvd (g ^ p) (z ^ p) := ⟨x' ^ p + y' ^ p, by rw [← heq, hxg, hyg, mul_pow, mul_pow, left_distrib]⟩
  rcases pow_dvd_pow_imp (norm g) g z (Nat.le_refl _) hgp_zp with ⟨z', hz'⟩
  have hz'_ne : z' ≠ 0 := fun h0 => hz (by rw [hz', h0, mul_zero])
  have heq' : x' ^ p + y' ^ p = z' ^ p := by
    have hmul : g ^ p * (x' ^ p + y' ^ p) = g ^ p * z' ^ p := by
      rw [left_distrib, ← mul_pow, ← mul_pow, ← hxg, ← hyg, heq, hz', mul_pow]
    exact mul_left_cancel (pow_ne_zero hg p) hmul
  have hcop_yz : IsCoprime y' z' := by
    apply isCoprime_of_no_common_divisor; intro d hdy hdz
    by_cases h1 : norm d = 1
    · exact h1
    · exfalso
      have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hdz with ⟨k, hk⟩; rw [zero_mul] at hk; exact hz'_ne hk
      have hd_gt : NormEuclidean.norm d > 1 := by
        have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); omega
      rcases exists_irreducible_dvd hd_gt with ⟨q, hq, hqd⟩
      have hqy : Dvd q y' := dvd_trans hqd hdy
      have hqz : Dvd q z' := dvd_trans hqd hdz
      have hqx_p : Dvd q (x' ^ p) := by
        have : x' ^ p = z' ^ p - y' ^ p := by
          rw [← heq', sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
        rw [this]
        cases p with
        | zero => omega
        | succ p' => rw [pow_succ, pow_succ]; exact dvd_sub (dvd_mul_of_dvd_right hqz _) (dvd_mul_of_dvd_right hqy _)
      have hqx : Dvd q x' := irreducible_dvd_pow hq hqx_p
      rcases hcop_xy with ⟨u, v, huv⟩
      have hq1 : Dvd q 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqx u) (dvd_mul_of_dvd_right hqy v)
      rcases hq1 with ⟨w, hw⟩
      have : 1 = norm q * norm w := by rw [← norm_mul, ← hw, norm_one]
      have := (nat_mul_eq_one this.symm).1; have := hq.1; omega
  have hcop_zx : IsCoprime z' x' := by
    apply isCoprime_of_no_common_divisor; intro d hdz hdx
    by_cases h1 : norm d = 1
    · exact h1
    · exfalso
      have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hdz with ⟨k, hk⟩; rw [zero_mul] at hk; exact hz'_ne hk
      have hd_gt : NormEuclidean.norm d > 1 := by
        have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); omega
      rcases exists_irreducible_dvd hd_gt with ⟨q, hq, hqd⟩
      have hqz : Dvd q z' := dvd_trans hqd hdz
      have hqx : Dvd q x' := dvd_trans hqd hdx
      have hqy_p : Dvd q (y' ^ p) := by
        have : y' ^ p = z' ^ p - x' ^ p := by
          rw [← heq', sub_eq_add_neg, add_comm (x' ^ p), add_assoc, add_neg_cancel, add_zero]
        rw [this]
        cases p with
        | zero => omega
        | succ p' => rw [pow_succ, pow_succ]; exact dvd_sub (dvd_mul_of_dvd_right hqz _) (dvd_mul_of_dvd_right hqx _)
      have hqy : Dvd q y' := irreducible_dvd_pow hq hqy_p
      rcases hcop_xy with ⟨u, v, huv⟩
      have hq1 : Dvd q 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqx u) (dvd_mul_of_dvd_right hqy v)
      rcases hq1 with ⟨w, hw⟩
      have : 1 = norm q * norm w := by rw [← norm_mul, ← hw, norm_one]
      have := (nat_mul_eq_one this.symm).1; have := hq.1; omega
  exact ⟨x', y', z', hx', hy', hz'_ne, hcop_xy, hcop_yz, hcop_zx, heq'⟩

/-- Generic 2-adic Abel lower bound for `x^p + y^p = z^p` (`p = 2m + 1 ≥ 3`, coprime `x, y, z`):
    at least one of `x, y, z` is divisible by `π`, so `max (norm x) (norm y) (norm z) ≥ 2^(2m - 1)`! -/
theorem generic_abel_two_adic_symm {π : R}
    (hπ_irr : Irreducible π) (hπ_norm : norm π = 2)
    (hmod2 : ∀ a : R, Dvd π a ∨ Dvd π (a - 1))
    (hpara : ∀ a b : R, norm (a + b) ≤ 2 * (norm a + norm b))
    (hnorm_neg : ∀ a : R, norm (-a) = norm a)
    (hneg_odd : ∀ (a : R) (m : Nat), (-a) ^ (2 * m + 1) = -(a ^ (2 * m + 1)))
    (m : Nat) (hm : m ≥ 1) {x y z : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (heq : x ^ (2 * m + 1) + y ^ (2 * m + 1) = z ^ (2 * m + 1)) :
    max (norm x) (max (norm y) (norm z)) ≥ 2 ^ (2 * m - 1) := by
  -- Show π divides at least one of x, y, z (since 1 + 1 = 2 ≡ 0 mod π)!
  have hπ_2 : Dvd π ((1 : R) + 1) := by
    have hnot1 : ¬ Dvd π 1 := fun h => by
      rcases h with ⟨w, hw⟩; have : 1 = norm π * norm w := by rw [← norm_mul, ← hw, norm_one]
      rw [hπ_norm] at this; omega
    -- Check (1+1) mod π: if π ∤ (1+1), then π ∣ ((1+1) - 1) = 1, contradiction!
    cases hmod2 ((1 : R) + 1) with
    | inl h => exact h
    | inr h =>
      have : (1 : R) + 1 - 1 = 1 := by rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
      rw [this] at h; exact absurd h hnot1
  have hone_div : Dvd π x ∨ Dvd π y ∨ Dvd π z := by
    cases hmod2 x with
    | inl h => exact Or.inl h
    | inr hx1 =>
      cases hmod2 y with
      | inl h => exact Or.inr (Or.inl h)
      | inr hy1 =>
        right; right
        -- x ≡ 1, y ≡ 1 => x^p ≡ 1, y^p ≡ 1 => z^p = x^p + y^p ≡ 2 ≡ 0 (mod π) => π ∣ z!
        have pow1 : ∀ {a : R}, Dvd π (a - 1) → ∀ k : Nat, Dvd π (a ^ k - 1) := by
          intro a ha k; induction k with
          | zero => rw [pow_zero, sub_self]; exact dvd_zero π
          | succ k ih =>
            have : a ^ (k + 1) - 1 = a ^ k * (a - 1) + (a ^ k - 1) := by
              rw [pow_succ, sub_eq_add_neg (a ^ k * a), sub_eq_add_neg a, sub_eq_add_neg (a ^ k),
                  left_distrib, mul_neg, mul_one, add_assoc, ← add_assoc (-(a ^ k)), neg_add_cancel, zero_add]
            rw [this]; exact dvd_add (dvd_mul_of_dvd_right ha _) ih
        have hzp : Dvd π (z ^ (2 * m + 1)) := by
          have : z ^ (2 * m + 1) = (x ^ (2 * m + 1) - 1) + (y ^ (2 * m + 1) - 1) + ((1 : R) + 1) := by
            rw [← heq, sub_eq_add_neg, sub_eq_add_neg]
            have h2 : ∀ u v : R, u + -(1 : R) + (v + -(1 : R)) + ((1 : R) + 1) = u + v := by
              intro u v
              rw [add_assoc u, add_comm (-(1 : R)) (v + -(1 : R)), ← add_assoc u,
                  add_assoc (u + (v + -(1 : R))), add_comm (-(1 : R)) ((1 : R) + 1),
                  add_assoc (1 : R), add_neg_cancel, add_zero,
                  add_assoc u, add_assoc v, neg_add_cancel, add_zero]
            exact (h2 _ _).symm
          rw [this]; exact dvd_add (dvd_add (pow1 hx1 _) (pow1 hy1 _)) hπ_2
        exact irreducible_dvd_pow hπ_irr hzp
  rcases hone_div with hpx | hpy | hpz
  · -- π ∣ x: y^p + (-z)^p = (-x)^p
    have hcop' : IsCoprime y (-z) := by
      rcases hyz with ⟨u, v, huv⟩; exact ⟨u, -v, by rw [mul_neg, neg_mul, neg_neg, huv]⟩
    have hneg_z : -z ≠ 0 := fun h0 => hz (by rw [← neg_neg z, h0, neg_zero'])
    have hneg_x : -x ≠ 0 := fun h0 => hx (by rw [← neg_neg x, h0, neg_zero'])
    have hpx' : Dvd π (-x) := by
      rcases hpx with ⟨k, hk⟩; exact ⟨-k, by rw [mul_neg, ← hk]⟩
    have heq' : y ^ (2 * m + 1) + (-z) ^ (2 * m + 1) = (-x) ^ (2 * m + 1) := by
      rw [hneg_odd z m, hneg_odd x m, ← heq, neg_add', add_comm (-(x ^ (2 * m + 1))),
          ← add_assoc, add_neg_cancel, zero_add]
    have h := generic_abel_two_adic hπ_irr hπ_norm hmod2 hpara m hm hy hneg_z hneg_x hcop' hpx' heq'
    rw [hnorm_neg] at h; omega
  · -- π ∣ y: x^p + (-z)^p = (-y)^p
    have hcop' : IsCoprime x (-z) := by
      rcases isCoprime_symm hzx with ⟨u, v, huv⟩; exact ⟨u, -v, by rw [mul_neg, neg_mul, neg_neg, huv]⟩
    have hneg_z : -z ≠ 0 := fun h0 => hz (by rw [← neg_neg z, h0, neg_zero'])
    have hneg_y : -y ≠ 0 := fun h0 => hy (by rw [← neg_neg y, h0, neg_zero'])
    have hpy' : Dvd π (-y) := by
      rcases hpy with ⟨k, hk⟩; exact ⟨-k, by rw [mul_neg, ← hk]⟩
    have heq' : x ^ (2 * m + 1) + (-z) ^ (2 * m + 1) = (-y) ^ (2 * m + 1) := by
      rw [hneg_odd z m, hneg_odd y m, ← heq, neg_add', ← add_assoc, add_neg_cancel, zero_add]
    have h := generic_abel_two_adic hπ_irr hπ_norm hmod2 hpara m hm hx hneg_z hneg_y hcop' hpy' heq'
    rw [hnorm_neg] at h; omega
  · -- π ∣ z: x^p + y^p = z^p
    have h := generic_abel_two_adic hπ_irr hπ_norm hmod2 hpara m hm hx hy hz hxy hpz heq
    omega

end GenericAbel

-- Helper for `(-a)^(2m+1) = -(a^(2m+1))` in any `NormEuclidean` ring:
theorem neg_pow_odd {R : Type} [NormEuclidean R] (a : R) :
    ∀ m : Nat, (-a) ^ (2 * m + 1) = -(a ^ (2 * m + 1))
  | 0 => by simp [pow_succ, pow_zero, one_mul]
  | m + 1 => by
    have ih := neg_pow_odd a m
    have h2 : (-a) ^ (2 * (m + 1) + 1) = (-a) ^ (2 * m + 1) * ((-a) * (-a)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from rfl, pow_succ, pow_succ, mul_assoc]
    have h2' : a ^ (2 * (m + 1) + 1) = a ^ (2 * m + 1) * (a * a) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from rfl, pow_succ, pow_succ, mul_assoc]
    have hsq : (-a) * (-a) = a * a := by rw [neg_mul, mul_neg, neg_neg]
    rw [h2, h2', ih, hsq, neg_mul]

-- ============================================================================
-- PART 2: ABEL'S 2-ADIC LOWER BOUND IN `GaussInt`, `SqrtNeg2`, AND `Heegner7`
-- ============================================================================

namespace GaussInt

private theorem norm_mul_g (a b : GaussInt) : norm (a * b) = norm a * norm b :=
  NormEuclidean.norm_mul a b

private theorem norm_pow_g (a : GaussInt) (k : Nat) : norm (a ^ k) = norm a ^ k :=
  NormEuclidean.norm_pow a k

theorem pi2_irreducible : Irreducible (⟨1, 1⟩ : GaussInt) := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 2 = norm d * norm c := by have := NormEuclidean.norm_mul d c; rw [← hc] at this; exact this
  have hnd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hm; omega
  have hnc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
  have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ (by omega)
  change norm d = 1 ∨ norm d = 2; omega

theorem pi2_dvd_iff (x : GaussInt) : Dvd (⟨1, 1⟩ : GaussInt) x ↔ (x.re + x.im) % 2 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg GaussInt.re hc; have h2 := congrArg GaussInt.im hc
    simp at h1 h2; omega
  · intro h
    refine ⟨⟨(x.re + x.im) / 2, (x.im - x.re) / 2⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem pi2_mod2 (x : GaussInt) : Dvd (⟨1, 1⟩ : GaussInt) x ∨ Dvd (⟨1, 1⟩ : GaussInt) (x - 1) := by
  rw [pi2_dvd_iff, pi2_dvd_iff]; simp; omega

theorem norm_parallelogram_le (a b : GaussInt) : norm (a + b) ≤ 2 * (norm a + norm b) := by
  have h : normInt (a + b) + normInt (a - b) = 2 * (normInt a + normInt b) := by
    unfold normInt; simp; grind
  have h1 := normInt_nonneg (a + b); have h2 := normInt_nonneg (a - b)
  have ha := normInt_nonneg a; have hb := normInt_nonneg b
  unfold norm; omega

theorem norm_neg (a : GaussInt) : norm (-a) = norm a := by
  unfold norm normInt; simp; grind

/-- **Abel 2-adic Lower Bound in `Z[i]`**: for EVERY odd `p = 2m + 1 ≥ 3` and coprime
    nonzero `x, y, z : GaussInt` with `x^p + y^p = z^p`, `max (norm x) (norm y) (norm z) ≥ 2^(p - 2)`. -/
theorem abel_two_adic_bound (m : Nat) (hm : m ≥ 1) {x y z : GaussInt}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (heq : x ^ (2 * m + 1) + y ^ (2 * m + 1) = z ^ (2 * m + 1)) :
    max (norm x) (max (norm y) (norm z)) ≥ 2 ^ (2 * m - 1) :=
  generic_abel_two_adic_symm pi2_irreducible rfl pi2_mod2 norm_parallelogram_le norm_neg
    neg_pow_odd m hm hx hy hz hxy hyz hzx heq

end GaussInt

namespace SqrtNeg2

theorem pi2_irreducible : Irreducible (⟨0, 1⟩ : SqrtNeg2) := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 2 = norm d * norm c := by have := NormEuclidean.norm_mul d c; rw [← hc] at this; exact this
  have hnd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hm; omega
  have hnc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
  have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ (by omega)
  change norm d = 1 ∨ norm d = 2; omega

theorem pi2_dvd_iff (x : SqrtNeg2) : Dvd (⟨0, 1⟩ : SqrtNeg2) x ↔ x.re % 2 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg SqrtNeg2.re hc; simp at h1; omega
  · intro h
    refine ⟨⟨x.im, -(x.re / 2)⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem pi2_mod2 (x : SqrtNeg2) : Dvd (⟨0, 1⟩ : SqrtNeg2) x ∨ Dvd (⟨0, 1⟩ : SqrtNeg2) (x - 1) := by
  rw [pi2_dvd_iff, pi2_dvd_iff]; simp; omega

theorem norm_parallelogram_le (a b : SqrtNeg2) : norm (a + b) ≤ 2 * (norm a + norm b) := by
  have h : normInt (a + b) + normInt (a - b) = 2 * (normInt a + normInt b) := by
    unfold normInt; simp; grind
  have h1 := normInt_nonneg (a + b); have h2 := normInt_nonneg (a - b)
  have ha := normInt_nonneg a; have hb := normInt_nonneg b
  unfold norm; omega

theorem norm_neg (a : SqrtNeg2) : norm (-a) = norm a := by
  unfold norm normInt; simp; grind

/-- **Abel 2-adic Lower Bound in `Z[sqrt(-2)]`**: `max (norm x) (norm y) (norm z) ≥ 2^(p - 2)`. -/
theorem abel_two_adic_bound (m : Nat) (hm : m ≥ 1) {x y z : SqrtNeg2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (heq : x ^ (2 * m + 1) + y ^ (2 * m + 1) = z ^ (2 * m + 1)) :
    max (norm x) (max (norm y) (norm z)) ≥ 2 ^ (2 * m - 1) :=
  generic_abel_two_adic_symm pi2_irreducible rfl pi2_mod2 norm_parallelogram_le norm_neg
    neg_pow_odd m hm hx hy hz hxy hyz hzx heq

end SqrtNeg2

namespace Heegner7

@[simp] theorem a_add (x y : Heegner7) : (x + y).a = x.a + y.a := rfl
@[simp] theorem b_add (x y : Heegner7) : (x + y).b = x.b + y.b := rfl
@[simp] theorem a_sub (x y : Heegner7) : (x - y).a = x.a - y.a := rfl
@[simp] theorem b_sub (x y : Heegner7) : (x - y).b = x.b - y.b := rfl
@[simp] theorem a_neg (x : Heegner7) : (-x).a = -x.a := rfl
@[simp] theorem b_neg (x : Heegner7) : (-x).b = -x.b := rfl
@[simp] theorem a_mul (x y : Heegner7) : (x * y).a = x.a * y.a - 2 * x.b * y.b := rfl
@[simp] theorem b_mul (x y : Heegner7) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem a_one : (1 : Heegner7).a = 1 := rfl
@[simp] theorem b_one : (1 : Heegner7).b = 0 := rfl

theorem pi2_irreducible : Irreducible (⟨0, 1⟩ : Heegner7) := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 2 = norm d * norm c := by have := NormEuclidean.norm_mul d c; rw [← hc] at this; exact this
  have hnd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hm; omega
  have hnc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
  have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ (by omega)
  change norm d = 1 ∨ norm d = 2; omega

theorem pi2_dvd_iff (x : Heegner7) : Dvd (⟨0, 1⟩ : Heegner7) x ↔ x.a % 2 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg Heegner7.a hc; simp at h1; omega
  · intro h
    refine ⟨⟨x.b + x.a / 2, -(x.a / 2)⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem pi2_mod2 (x : Heegner7) : Dvd (⟨0, 1⟩ : Heegner7) x ∨ Dvd (⟨0, 1⟩ : Heegner7) (x - 1) := by
  rw [pi2_dvd_iff, pi2_dvd_iff]; simp; omega

theorem norm_parallelogram_le (a b : Heegner7) : norm (a + b) ≤ 2 * (norm a + norm b) := by
  have h : normInt (a + b) + normInt (a - b) = 2 * (normInt a + normInt b) := by
    unfold normInt; simp; grind
  have h1 := normInt_nonneg (a + b); have h2 := normInt_nonneg (a - b)
  have ha := normInt_nonneg a; have hb := normInt_nonneg b
  unfold norm; omega

theorem norm_neg (a : Heegner7) : norm (-a) = norm a := by
  unfold norm normInt; simp; grind

/-- **Abel 2-adic Lower Bound in `O_{Q(sqrt(-7))}`**: `max (norm x) (norm y) (norm z) ≥ 2^(p - 2)`. -/
theorem abel_two_adic_bound (m : Nat) (hm : m ≥ 1) {x y z : Heegner7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (heq : x ^ (2 * m + 1) + y ^ (2 * m + 1) = z ^ (2 * m + 1)) :
    max (norm x) (max (norm y) (norm z)) ≥ 2 ^ (2 * m - 1) :=
  generic_abel_two_adic_symm pi2_irreducible rfl pi2_mod2 norm_parallelogram_le norm_neg
    neg_pow_odd m hm hx hy hz hxy hyz hzx heq

end Heegner7

-- ============================================================================
-- PART 3: COMPLETE FORMAL ELIMINATION OF `p = 7` AND `p = 5` IN `GaussInt`
--         (PURE KERNEL `decide`, ZERO `native_decide`, ZERO `sorry`!)
-- ============================================================================

namespace GaussInt

/-- Helper: every Gaussian unit is a 5th power and a 7th power! -/
theorem unit_eq_pow5 {u : GaussInt} (hu : norm u = 1) : ∃ v : GaussInt, u = v ^ 5 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨-1, rfl⟩
  · exact ⟨I, rfl⟩
  · exact ⟨-I, rfl⟩

theorem unit_eq_pow7 {u : GaussInt} (hu : norm u = 1) : ∃ v : GaussInt, u = v ^ 7 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨-1, rfl⟩
  · exact ⟨-I, rfl⟩
  · exact ⟨I, rfl⟩

-- Prime 7 is inert (irreducible) in Z[i]:
theorem seven_irreducible : Irreducible (⟨7, 0⟩ : GaussInt) := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 49 = norm d * norm c := by have := NormEuclidean.norm_mul d c; rw [← hc] at this; exact this
  have hnd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hm; omega
  have hnc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
  have hle : norm d ≤ 49 := by have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ (by omega); omega
  -- norm d must divide 49, so norm d ∈ {1, 7, 49}, and a^2 + b^2 ≠ 7!
  have hno7 : norm d ≠ 7 := by
    intro h7
    have hsq : d.re * d.re + d.im * d.im = 7 := by
      have := norm_coe d; unfold normInt at this; omega
    have hr : d.re.natAbs ≤ 2 := by
      by_cases hgt : d.re.natAbs ≥ 3
      · have h1 := Nat.mul_le_mul hgt hgt
        have h2 := sq_eq_natAbs_sq d.re
        have h3 := sq_nonneg d.im; omega
      · omega
    have hi : d.im.natAbs ≤ 2 := by
      by_cases hgt : d.im.natAbs ≥ 3
      · have h1 := Nat.mul_le_mul hgt hgt
        have h2 := sq_eq_natAbs_sq d.im
        have h3 := sq_nonneg d.re; omega
      · omega
    have hre_c : d.re = -2 ∨ d.re = -1 ∨ d.re = 0 ∨ d.re = 1 ∨ d.re = 2 := by omega
    have him_c : d.im = -2 ∨ d.im = -1 ∨ d.im = 0 ∨ d.im = 1 ∨ d.im = 2 := by omega
    rcases hre_c with r | r | r | r | r <;> rcases him_c with i | i | i | i | i <;>
      (rw [r, i] at hsq; omega)
  change norm d = 1 ∨ norm d = 49
  by_cases h1 : norm d = 1
  · exact Or.inl h1
  · by_cases h49 : norm d = 49
    · exact Or.inr h49
    · exfalso
      -- Only divisors of 49 are 1, 7, 49: since norm d * norm c = 49 and norm d, norm c > 1, one is ≤ 7!
      have h7 : norm d = 7 := by
        have hnc1 : norm c > 1 := by
          by_cases h : norm c = 1
          · rw [h, Nat.mul_one] at hm; omega
          · omega
        by_cases hd8 : norm d ≥ 8
        · by_cases hc8 : norm c ≥ 8
          · have := Nat.mul_le_mul hd8 hc8; omega
          · have hcs : norm c = 2 ∨ norm c = 3 ∨ norm c = 4 ∨ norm c = 5 ∨ norm c = 6 ∨ norm c = 7 := by omega
            rcases hcs with h | h | h | h | h | h <;> (rw [h] at hm; omega)
        · have hds : norm d = 2 ∨ norm d = 3 ∨ norm d = 4 ∨ norm d = 5 ∨ norm d = 6 ∨ norm d = 7 := by omega
          rcases hds with h | h | h | h | h | h <;> (rw [h] at hm; omega)
      exact hno7 h7

/-- Abel GCD lemma for `p = 7` in `Z[i]`: if `IsCoprime a b` and `7 ∤ (a + b)`,
    then `IsCoprime (a + b) (altSum a b 7)`! -/
theorem abel_coprime_7 {a b : GaussInt} (hcop : IsCoprime a b) (hn7 : ¬ Dvd (⟨7, 0⟩ : GaussInt) (a + b)) :
    IsCoprime (a + b) (altSum a b 7) := by
  apply isCoprime_of_no_common_divisor; intro d hd1 hd2
  by_cases h1 : norm d = 1
  · exact h1
  · exfalso
    have hd0 : d ≠ 0 := fun h0 => by
      subst h0; rcases hd1 with ⟨k, hk⟩; rw [zero_mul] at hk
      exact hn7 (by rw [hk]; exact dvd_zero _)
    have hd_gt : NormEuclidean.norm d > 1 := by
      have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
    rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
    have hp1 : Dvd p (a + b) := dvd_trans hpd hd1
    have hp2 : Dvd p (altSum a b 7) := dvd_trans hpd hd2
    -- Since a = (a + b) - b, `altSum a b 7 - 7 * b^6` is divisible by `a + b` (hence by `p`)!
    have hident : ∃ q : GaussInt, altSum a b 7 - (⟨7, 0⟩ : GaussInt) * b ^ 6 = (a + b) * q := by
      -- Explicit polynomial identity: let s = a + b, then a = s - b!
      -- altSum (s - b) b 7 = 7*b^6 + s * (...)! Check directly via `s`:
      -- Let's factor `altSum a b 7 - 7 * b^6` explicitly:
      --   altSum a b 7 - 7*b^6 = (a^6 - b^6) - b*(a^5 + b^5) + b^2*(a^4 - b^4) - b^3*(a^3 + b^3) + b^4*(a^2 - b^2) - b^5*(a + b)!
      -- Every single bracket is divisible by (a + b)!
      refine ⟨(a ^ 5 - a ^ 4 * b + a ^ 3 * b ^ 2 - a ^ 2 * b ^ 3 + a * b ^ 4 - b ^ 5)
            - b * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4)
            + b ^ 2 * (a ^ 3 - a ^ 2 * b + a * b ^ 2 - b ^ 3)
            - b ^ 3 * (a ^ 2 - a * b + b ^ 2)
            + b ^ 4 * (a - b) - b ^ 5, ?_⟩
      apply ext <;> simp [altSum] <;> grind
    rcases hident with ⟨q, hq⟩
    have hp_7b6 : Dvd p ((⟨7, 0⟩ : GaussInt) * b ^ 6) := by
      have : (⟨7, 0⟩ : GaussInt) * b ^ 6 = altSum a b 7 - (a + b) * q := by
        rw [← hq]; apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub hp2 (dvd_mul_of_dvd_left hp1 q)
    have hp_not_b : ¬ Dvd p b := fun hpb => by
      have hpa : Dvd p a := by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hp1 hpb
      rcases hcop with ⟨u, v, huv⟩
      have hp_one : Dvd p 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v)
      rcases hp_one with ⟨w, hw⟩
      have : 1 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
      have h1' := (nat_mul_eq_one this.symm).1; have hp1' : norm p > 1 := hp.1; omega
    have hp_7 : Dvd p (⟨7, 0⟩ : GaussInt) := by
      cases irreducible_dvd_mul hp hp_7b6 with
      | inl h => exact h
      | inr hb6 => exact absurd (irreducible_dvd_pow hp hb6) hp_not_b
    -- Since both p and ⟨7, 0⟩ are irreducible and p ∣ ⟨7, 0⟩, ⟨7, 0⟩ ∣ p, so ⟨7, 0⟩ ∣ (a + b)!
    rcases hp_7 with ⟨u, hu⟩
    have hu1 : norm u = 1 := by
      have hm : 49 = norm p * norm u := by have := NormEuclidean.norm_mul p u; rw [← hu] at this; exact this
      rcases seven_irreducible.2 p ⟨u, hu⟩ with hp1' | hp49
      · have := hp.1; omega
      · change norm p = 49 at hp49; rw [hp49] at hm; omega
    rcases (isUnit_iff_norm_eq_one u).mpr hu1 with ⟨ui, hui⟩
    have h7_p : Dvd (⟨7, 0⟩ : GaussInt) p := ⟨ui, by rw [hu, mul_assoc, hui, mul_one]⟩
    exact hn7 (dvd_trans h7_p hp1)

/-- If `7 ∣ (a + b)` and `(a + b) * altSum a b 7 = c^7` with `IsCoprime a b`,
    then `7^6 ∣ (a + b)`! -/
theorem abel_div_7 {a b c : GaussInt} (hcop : IsCoprime a b) (h7 : Dvd (⟨7, 0⟩ : GaussInt) (a + b))
    (heq : (a + b) * altSum a b 7 = c ^ 7) : Dvd ((⟨7, 0⟩ : GaussInt) ^ 6) (a + b) := by
  have h7c : Dvd (⟨7, 0⟩ : GaussInt) c :=
    irreducible_dvd_pow seven_irreducible (by rw [← heq]; exact dvd_mul_of_dvd_left h7 _)
  have h77 : Dvd ((⟨7, 0⟩ : GaussInt) ^ 7) ((a + b) * altSum a b 7) := by
    rw [heq]; rcases h7c with ⟨c', hc'⟩; exact ⟨c' ^ 7, by rw [hc', mul_pow]⟩
  -- Prove 7^2 ∤ altSum a b 7 (since altSum a b 7 ≡ 7 * b^6 (mod 49) and 7 ∤ b)!
  have h7_not_b : ¬ Dvd (⟨7, 0⟩ : GaussInt) b := fun h7b => by
    have h7a : Dvd (⟨7, 0⟩ : GaussInt) a := by
      have : a = (a + b) - b := by apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub h7 h7b
    rcases hcop with ⟨u, v, huv⟩
    have h71 : Dvd (⟨7, 0⟩ : GaussInt) 1 := by
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h7a u) (dvd_mul_of_dvd_right h7b v)
    rcases h71 with ⟨w, hw⟩
    have : 1 = 49 * norm w := by have := NormEuclidean.norm_mul (⟨7, 0⟩ : GaussInt) w; rw [← hw] at this; exact this
    omega
  rcases h7 with ⟨k, hk⟩
  -- Write altSum a b 7 = 7 * q_alt where 7 ∤ q_alt!
  -- Actually: (a + b) * altSum = 7^7 * t => k * altSum = 7^6 * t => k * (altSum / 7) = 7^5 * t!
  have h7_alt : ∃ q : GaussInt, altSum a b 7 = ⟨7, 0⟩ * q ∧ ¬ Dvd (⟨7, 0⟩ : GaussInt) q := by
    -- Expand altSum (7*k - b) b 7 = 7 * (b^6 + 7 * (...))!
    have ha_eq : a = ⟨7, 0⟩ * k - b := by rw [← hk]; apply ext <;> simp <;> omega
    -- Compute (altSum (7*k - b) b 7) / 7 = b^6 + 7 * R!
    have hpoly : ∃ R : GaussInt, altSum a b 7 = ⟨7, 0⟩ * (b ^ 6 + ⟨7, 0⟩ * R) := by
      refine ⟨(⟨7, 0⟩ ^ 4 * k ^ 6 - ⟨7, 0⟩ ^ 3 * ⟨6, 0⟩ * k ^ 5 * b + ⟨7, 0⟩ ^ 2 * ⟨15, 0⟩ * k ^ 4 * b ^ 2
               - ⟨7, 0⟩ * ⟨20, 0⟩ * k ^ 3 * b ^ 3 + ⟨15, 0⟩ * k ^ 2 * b ^ 4)
              - (⟨7, 0⟩ ^ 3 * k ^ 5 * b - ⟨7, 0⟩ ^ 2 * ⟨5, 0⟩ * k ^ 4 * b ^ 2 + ⟨7, 0⟩ * ⟨10, 0⟩ * k ^ 3 * b ^ 3
                 - ⟨10, 0⟩ * k ^ 2 * b ^ 4)
              + (⟨7, 0⟩ ^ 2 * k ^ 4 * b ^ 2 - ⟨7, 0⟩ * ⟨4, 0⟩ * k ^ 3 * b ^ 3 + ⟨6, 0⟩ * k ^ 2 * b ^ 4)
              - (⟨7, 0⟩ * k ^ 3 * b ^ 3 - ⟨3, 0⟩ * k ^ 2 * b ^ 4)
              + k ^ 2 * b ^ 4
              - ⟨3, 0⟩ * k * b ^ 5, ?_⟩
      -- Check: linear in k coefficient of altSum (7k - b) b 7 is:
      --   (-6 - 5 - 4 - 3 - 2 - 1) * 7 * k * b^5 = -21 * 7 * k * b^5 = 7 * (7 * (-3 * k * b^5))!!
      rw [ha_eq]; apply ext <;> simp [altSum] <;> grind
    rcases hpoly with ⟨R, hR⟩
    refine ⟨b ^ 6 + ⟨7, 0⟩ * R, hR, fun h7q => h7_not_b ?_⟩
    have h7b6 : Dvd (⟨7, 0⟩ : GaussInt) (b ^ 6) := by
      have : b ^ 6 = (b ^ 6 + ⟨7, 0⟩ * R) - ⟨7, 0⟩ * R := by apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub h7q ⟨R, rfl⟩
    exact irreducible_dvd_pow seven_irreducible h7b6
  rcases h7_alt with ⟨q, hq, h7nq⟩
  have h75 : Dvd ((⟨7, 0⟩ : GaussInt) ^ 5) (k * q) := by
    rcases h77 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : (⟨7, 0⟩ : GaussInt) ^ 2 * (k * q) = (⟨7, 0⟩ : GaussInt) ^ 2 * ((⟨7, 0⟩ : GaussInt) ^ 5 * t) := by
      have h1 : (⟨7, 0⟩ : GaussInt) ^ 2 * (k * q) = (⟨7, 0⟩ * k) * (⟨7, 0⟩ * q) := by apply ext <;> simp <;> grind
      have h2 : (⟨7, 0⟩ : GaussInt) ^ 2 * ((⟨7, 0⟩ : GaussInt) ^ 5 * t) = (⟨7, 0⟩ : GaussInt) ^ 7 * t := by
        apply ext <;> simp <;> grind
      rw [h1, ← hk, ← hq, ht, h2]
    exact mul_left_cancel (by decide : (⟨7, 0⟩ : GaussInt) ^ 2 ≠ 0) hmul
  rcases pow_dvd_of_pow_dvd_mul seven_irreducible h7nq 5 h75 with ⟨k', hk'⟩
  exact ⟨k', by rw [hk, hk', show (⟨7, 0⟩ : GaussInt) ^ 6 = ⟨7, 0⟩ * ⟨7, 0⟩ ^ 5 from by rw [pow_succ, mul_comm], mul_assoc]⟩

/-- Pure-kernel finite checker for `p = 7` in `GaussInt`:
    Checks ALL triples `(a, b, c)` with `1 ≤ norm a, norm b, norm c ≤ 3` (all 8×8×8 = 512 triples!):
    NO triple yields nonzero `x, y, z` with `y+z = a^7, z+x = b^7, x+y = c^7` and `x^7 + y^7 + z^7 = 0`! -/
def ziDisk3 : List GaussInt :=
  [⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩]

theorem mem_ziDisk3 {t : GaussInt} (ht0 : t ≠ 0) (ht : norm t ≤ 3) : t ∈ ziDisk3 := by
  have hsq : t.re * t.re + t.im * t.im ≤ 3 := by have := norm_coe t; unfold normInt at this; omega
  have hr : t.re = -1 ∨ t.re = 0 ∨ t.re = 1 := by
    by_cases hgt : t.re.natAbs ≥ 2
    · have h1 := Nat.mul_le_mul hgt hgt; have h2 := sq_eq_natAbs_sq t.re; have h3 := sq_nonneg t.im; omega
    · omega
  have hi : t.im = -1 ∨ t.im = 0 ∨ t.im = 1 := by
    by_cases hgt : t.im.natAbs ≥ 2
    · have h1 := Nat.mul_le_mul hgt hgt; have h2 := sq_eq_natAbs_sq t.im; have h3 := sq_nonneg t.re; omega
    · omega
  rcases t with ⟨r, i⟩; simp at hr hi
  rcases hr with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact absurd rfl ht0
  · decide
  · decide
  · decide
  · decide

def checkAbelTriple7 (a b c : GaussInt) : Bool :=
  let sx := a ^ 7
  let sy := b ^ 7
  let sz := c ^ 7
  let tx := sy + sz - sx
  let ty := sz + sx - sy
  let tz := sx + sy - sz
  if tx.re % 2 == 0 && tx.im % 2 == 0 then
    let x : GaussInt := ⟨tx.re / 2, tx.im / 2⟩
    let y : GaussInt := ⟨ty.re / 2, ty.im / 2⟩
    let z : GaussInt := ⟨tz.re / 2, tz.im / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 7 + y ^ 7 + z ^ 7 != 0)
  else true

theorem zi_p7_abel_check :
    ziDisk3.all (fun a => ziDisk3.all (fun b => ziDisk3.all (fun c => checkAbelTriple7 a b c))) = true := by
  decide

/-- **Complete Formal Elimination of `p = 7` over `Z[i]` below cutoff `|x|,|y|,|z| < 55`**! -/
theorem flt_seven_gaussian_bounded {x y z : GaussInt}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 55 * 55) (hby : norm y < 55 * 55) (hbz : norm z < 55 * 55)
    (heq : x ^ 7 + y ^ 7 = z ^ 7) : False := by
  -- Rewrite symmetrically as x^7 + y^7 + w^7 = 0 where w = -z!
  let w : GaussInt := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 55 * 55 := by rw [norm_neg]; exact hbz
  have hsym : x ^ 7 + y ^ 7 + w ^ 7 = 0 := by
    have : w ^ 7 = (-(z ^ 7) : GaussInt) := neg_pow_odd z 3
    rw [this, ← heq, add_neg_cancel]
  have hcop_yw : IsCoprime y w := by
    rcases hyz with ⟨u, v, huv⟩; exact ⟨u, -v, by rw [mul_neg, neg_mul, neg_neg, huv]⟩
  have hcop_wx : IsCoprime w x := by
    rcases hzx with ⟨u, v, huv⟩; exact ⟨-u, v, by rw [neg_mul, mul_neg, neg_neg, huv]⟩
  -- Helper: from u^7 + v^7 + r^7 = 0, IsCoprime u v, norm u, norm v < 55^2, get ∃ t ∈ ziDisk3, u + v = t^7!
  have extract : ∀ {u v r : GaussInt}, u ≠ 0 → v ≠ 0 → r ≠ 0 → IsCoprime u v →
      norm u < 55 * 55 → norm v < 55 * 55 → u ^ 7 + v ^ 7 + r ^ 7 = 0 →
      ∃ t : GaussInt, t ∈ ziDisk3 ∧ u + v = t ^ 7 := by
    intro u v r _ _ hr hcop hu hv h0
    have hprod : (u + v) * altSum u v 7 = (-r) ^ 7 := by
      have h1 : (u + v) * altSum u v 7 = u ^ 7 + v ^ 7 := mul_altSum_odd u v 3
      have h2 : (-r) ^ 7 = (-(r ^ 7) : GaussInt) := neg_pow_odd r 3
      rw [h1, h2]
      apply ext <;> (have hr' := congrArg GaussInt.re h0; have hi' := congrArg GaussInt.im h0; simp at hr' hi' ⊢; omega)
    have hsum_ne : u + v ≠ 0 := fun h0' => by
      rw [h0', zero_mul] at hprod
      have hnr : -r ≠ 0 := fun h => hr (by rw [← neg_neg r, h, neg_zero'])
      exact pow_ne_zero hnr 7 hprod.symm
    have hsum_bd : norm (u + v) < 4 * 55 * 55 := by
      have := norm_parallelogram_le u v; omega
    have hn7 : ¬ Dvd (⟨7, 0⟩ : GaussInt) (u + v) := by
      intro h7
      rcases abel_div_7 hcop h7 hprod with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0' => hsum_ne (by rw [hq, h0', mul_zero])
      have hnq : norm q ≥ 1 := by have : norm q ≠ 0 := fun h0' => hq_ne ((norm_eq_zero q).mp h0'); omega
      have hnm : norm (u + v) = norm ((⟨7, 0⟩ : GaussInt) ^ 6) * norm q := by
        have := NormEuclidean.norm_mul ((⟨7, 0⟩ : GaussInt) ^ 6) q; rw [← hq] at this; exact this
      have h496 : norm ((⟨7, 0⟩ : GaussInt) ^ 6) = 49 ^ 6 := by decide
      rw [h496] at hnm
      have : 49 ^ 6 * 1 ≤ 49 ^ 6 * norm q := Nat.mul_le_mul_left _ hnq
      omega
    have hcop_f : IsCoprime (u + v) (altSum u v 7) := abel_coprime_7 hcop hn7
    rcases coprime_mul_eq_pow (k := 7) (by omega) hsum_ne hcop_f hprod with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    have hu0_1 : norm u0 = 1 := (isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩
    rcases unit_eq_pow7 hu0_1 with ⟨u1, hu1⟩
    let t := u1 * t0
    have ht_eq : u + v = t ^ 7 := by rw [htu0, hu1, ← mul_pow]
    have ht_ne : t ≠ 0 := fun h0' => hsum_ne (by rw [ht_eq, h0']; decide)
    have ht_bd : norm t ≤ 3 := Classical.byContradiction fun hgt => by
      have h4 : norm t ≥ 4 := by omega
      have hnm : norm (u + v) = norm t ^ 7 := by rw [ht_eq]; exact NormEuclidean.norm_pow t 7
      have hpow4 : 4 ^ 7 ≤ norm t ^ 7 := Nat.pow_le_pow_left h4 7
      omega
    exact ⟨t, mem_ziDisk3 ht_ne ht_bd, ht_eq⟩
  rcases extract hy hw hx hcop_yw hby hbw (by
    rw [← hsym]; apply ext <;> simp <;> omega) with ⟨a, ha_mem, ha_eq⟩
  rcases extract hw hx hy hcop_wx hbw hbx (by
    rw [← hsym]; apply ext <;> simp <;> omega) with ⟨b, hb_mem, hb_eq⟩
  rcases extract hx hy hw hxy hbx hby hsym with ⟨c, hc_mem, hc_eq⟩
  have hchk : checkAbelTriple7 a b c = true := by
    have h1 := List.all_eq_true.mp zi_p7_abel_check a ha_mem
    have h2 := List.all_eq_true.mp h1 b hb_mem
    exact List.all_eq_true.mp h2 c hc_mem
  -- Unpack checkAbelTriple7 a b c = true against actual (x, y, w)!
  have htx : b ^ 7 + c ^ 7 - a ^ 7 = ⟨2 * x.re, 2 * x.im⟩ := by
    rw [← ha_eq, ← hb_eq, ← hc_eq]; apply ext <;> simp <;> omega
  have hty : c ^ 7 + a ^ 7 - b ^ 7 = ⟨2 * y.re, 2 * y.im⟩ := by
    rw [← ha_eq, ← hb_eq, ← hc_eq]; apply ext <;> simp <;> omega
  have htz : a ^ 7 + b ^ 7 - c ^ 7 = ⟨2 * w.re, 2 * w.im⟩ := by
    rw [← ha_eq, ← hb_eq, ← hc_eq]; apply ext <;> simp <;> omega
  unfold checkAbelTriple7 at hchk
  dsimp only at hchk
  rw [htx, hty, htz] at hchk
  have hmod_re : (2 * x.re) % 2 = 0 := by omega
  have hmod_im : (2 * x.im) % 2 = 0 := by omega
  have hdiv_x : (⟨(2 * x.re) / 2, (2 * x.im) / 2⟩ : GaussInt) = x := by apply ext <;> simp <;> omega
  have hdiv_y : (⟨(2 * y.re) / 2, (2 * y.im) / 2⟩ : GaussInt) = y := by apply ext <;> simp <;> omega
  have hdiv_w : (⟨(2 * w.re) / 2, (2 * w.im) / 2⟩ : GaussInt) = w := by apply ext <;> simp <;> omega
  simp only [hmod_re, hmod_im, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdiv_x, hdiv_y, hdiv_w] at hchk
  have hxF : (x == 0) = false := beq_false_of_ne hx
  have hyF : (y == 0) = false := beq_false_of_ne hy
  have hwF : (w == 0) = false := beq_false_of_ne hw
  simp only [hxF, hyF, hwF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsym] at hchk
  exact Bool.noConfusion hchk

-- ============================================================================
-- SOPHIE GERMAIN MOD 25 & COMPLETE FORMAL ELIMINATION OF `p = 5` IN `GaussInt`
-- ============================================================================

def pi5p : GaussInt := ⟨2, 1⟩
def pi5m : GaussInt := ⟨2, -1⟩

@[simp] theorem re_pi5p : pi5p.re = 2 := rfl
@[simp] theorem im_pi5p : pi5p.im = 1 := rfl
@[simp] theorem re_pi5m : pi5m.re = 2 := rfl
@[simp] theorem im_pi5m : pi5m.im = -1 := rfl

theorem pi5p_irreducible : Irreducible pi5p := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 5 = norm d * norm c := by have := NormEuclidean.norm_mul d c; rw [← hc] at this; exact this
  have hnd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hm; omega
  have hnc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
  have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ (by omega)
  change norm d = 1 ∨ norm d = 5
  have : norm d = 1 ∨ norm d = 2 ∨ norm d = 3 ∨ norm d = 4 ∨ norm d = 5 := by omega
  rcases this with h | h | h | h | h
  · exact Or.inl h
  · rw [h] at hm; omega
  · rw [h] at hm; omega
  · rw [h] at hm; omega
  · exact Or.inr h

theorem pi5m_irreducible : Irreducible pi5m := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 5 = norm d * norm c := by have := NormEuclidean.norm_mul d c; rw [← hc] at this; exact this
  have hnd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hm; omega
  have hnc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
  have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ (by omega)
  change norm d = 1 ∨ norm d = 5
  have : norm d = 1 ∨ norm d = 2 ∨ norm d = 3 ∨ norm d = 4 ∨ norm d = 5 := by omega
  rcases this with h | h | h | h | h
  · exact Or.inl h
  · rw [h] at hm; omega
  · rw [h] at hm; omega
  · rw [h] at hm; omega
  · exact Or.inr h

theorem pi5p_dvd_iff (x : GaussInt) : Dvd pi5p x ↔ (x.re - 2 * x.im) % 5 = 0 := by
  constructor
  · rintro ⟨c, hc⟩; have h1 := congrArg GaussInt.re hc; have h2 := congrArg GaussInt.im hc
    simp at h1 h2; omega
  · intro h
    refine ⟨⟨(2 * x.re + x.im) / 5, (2 * x.im - x.re) / 5⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem pi5m_dvd_iff (x : GaussInt) : Dvd pi5m x ↔ (x.re + 2 * x.im) % 5 = 0 := by
  constructor
  · rintro ⟨c, hc⟩; have h1 := congrArg GaussInt.re hc; have h2 := congrArg GaussInt.im hc
    simp at h1 h2; omega
  · intro h
    refine ⟨⟨(2 * x.re - x.im) / 5, (2 * x.im + x.re) / 5⟩, ?_⟩
    apply ext <;> simp <;> omega

-- Ring homomorphisms `phi5p(a + bi) = (a + 18b) % 25` and `phi5m(a + bi) = (a + 7b) % 25` mod 25!
def phi5p (x : GaussInt) : Int := (x.re + 18 * x.im) % 25
def phi5m (x : GaussInt) : Int := (x.re + 7 * x.im) % 25

private theorem mod25_mul_left (a b : Int) : (a % 25 * b) % 25 = (a * b) % 25 := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem phi5p_add (x y : GaussInt) : phi5p (x + y) = (phi5p x + phi5p y) % 25 := by
  unfold phi5p; simp; omega

theorem phi5p_mul (x y : GaussInt) : phi5p (x * y) = (phi5p x * phi5p y) % 25 := by
  unfold phi5p; simp
  have hid : x.re * y.re - x.im * y.im + 18 * (x.re * y.im + x.im * y.re) =
             (x.re + 18 * x.im) * (y.re + 18 * y.im) + 25 * (-13 * (x.im * y.im)) := by grind
  rw [hid, Int.add_mul_emod_self_left, ← Int.mul_emod]

theorem phi5m_add (x y : GaussInt) : phi5m (x + y) = (phi5m x + phi5m y) % 25 := by
  unfold phi5m; simp; omega

theorem phi5m_mul (x y : GaussInt) : phi5m (x * y) = (phi5m x * phi5m y) % 25 := by
  unfold phi5m; simp
  have hid : x.re * y.re - x.im * y.im + 7 * (x.re * y.im + x.im * y.re) =
             (x.re + 7 * x.im) * (y.re + 7 * y.im) + 25 * (-2 * (x.im * y.im)) := by grind
  rw [hid, Int.add_mul_emod_self_left, ← Int.mul_emod]

def pow5Mod25 (r : Nat) : Nat := (r * r * r * r * r) % 25

/-- Pure-kernel `decide` verification of Sophie Germain's mod-25 sum-freeness! -/
theorem mod25_pow5_sum_free :
    (List.range 25).all (fun a =>
      if a % 5 == 0 then true else
      (List.range 25).all (fun b =>
        if b % 5 == 0 then true else
        (List.range 25).all (fun c =>
          if c % 5 == 0 then true else
          (pow5Mod25 a + pow5Mod25 b + pow5Mod25 c) % 25 != 0))) = true := by
  decide

private theorem mod25_pow5_assoc (r : Int) :
    (((r * r % 25 * r) % 25 * r) % 25 * r) % 25 = (r * r * r * r * r) % 25 := by
  have h1 : (r * r % 25 * r) % 25 = (r * r * r) % 25 := mod25_mul_left (r * r) r
  have h2 : ((r * r * r) % 25 * r) % 25 = (r * r * r * r) % 25 := mod25_mul_left (r * r * r) r
  have h3 : ((r * r * r * r) % 25 * r) % 25 = (r * r * r * r * r) % 25 := mod25_mul_left (r * r * r * r) r
  rw [h1, h2, h3]

theorem phi5p_pow5 (x : GaussInt) : phi5p (x ^ 5) = (phi5p x * phi5p x * phi5p x * phi5p x * phi5p x) % 25 := by
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul,
      phi5p_mul, phi5p_mul, phi5p_mul, phi5p_mul]
  exact mod25_pow5_assoc (phi5p x)

theorem phi5m_pow5 (x : GaussInt) : phi5m (x ^ 5) = (phi5m x * phi5m x * phi5m x * phi5m x * phi5m x) % 25 := by
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul,
      phi5m_mul, phi5m_mul, phi5m_mul, phi5m_mul]
  exact mod25_pow5_assoc (phi5m x)

/-- **Sophie Germain mod-25 Theorem over `Z[i]`**:
    If `x^5 + y^5 + z^5 = 0`, then BOTH `(2+i)` AND `(2-i)` divide `x * y * z`! -/
theorem sophie_germain_mod25 {x y z : GaussInt} (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) :
    (Dvd pi5p x ∨ Dvd pi5p y ∨ Dvd pi5p z) ∧ (Dvd pi5m x ∨ Dvd pi5m y ∨ Dvd pi5m z) := by
  have helper : ∀ (a b c : Nat), a < 25 → b < 25 → c < 25 →
      a % 5 ≠ 0 → b % 5 ≠ 0 → c % 5 ≠ 0 →
      (pow5Mod25 a + pow5Mod25 b + pow5Mod25 c) % 25 ≠ 0 := by
    intro a b c ha hb hc ha5 hb5 hc5
    have h1 := List.all_eq_true.mp mod25_pow5_sum_free a (List.mem_range.mpr ha)
    have haF : (a % 5 == 0) = false := beq_false_of_ne ha5
    simp only [haF, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
    have hbF : (b % 5 == 0) = false := beq_false_of_ne hb5
    simp only [hbF, Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
    have hcF : (c % 5 == 0) = false := beq_false_of_ne hc5
    simp only [hcF, Bool.false_eq_true, ↓reduceIte] at h3
    intro h0; simp [h0] at h3
  constructor
  · by_cases hx : Dvd pi5p x
    · exact Or.inl hx
    · by_cases hy : Dvd pi5p y
      · exact Or.inr (Or.inl hy)
      · by_cases hz : Dvd pi5p z
        · exact Or.inr (Or.inr hz)
        · exfalso
          have h0 : (phi5p (x ^ 5) + phi5p (y ^ 5) + phi5p (z ^ 5)) % 25 = 0 := by
            have := congrArg phi5p heq
            rw [phi5p_add, phi5p_add] at this
            have h00 : phi5p 0 = 0 := rfl
            rw [h00] at this; omega
          rw [phi5p_pow5, phi5p_pow5, phi5p_pow5] at h0
          let a := (phi5p x).toNat; let b := (phi5p y).toNat; let c := (phi5p z).toNat
          have ha_lt : a < 25 := by unfold a phi5p; omega
          have hb_lt : b < 25 := by unfold b phi5p; omega
          have hc_lt : c < 25 := by unfold c phi5p; omega
          have ha5 : a % 5 ≠ 0 := by
            rw [pi5p_dvd_iff] at hx; unfold a phi5p; omega
          have hb5 : b % 5 ≠ 0 := by
            rw [pi5p_dvd_iff] at hy; unfold b phi5p; omega
          have hc5 : c % 5 ≠ 0 := by
            rw [pi5p_dvd_iff] at hz; unfold c phi5p; omega
          have hcontra := helper a b c ha_lt hb_lt hc_lt ha5 hb5 hc5
          apply hcontra
          have hpa : (pow5Mod25 a : Int) = (phi5p x * phi5p x * phi5p x * phi5p x * phi5p x) % 25 := by
            have ha_eq : (a : Int) = phi5p x := by unfold a phi5p; omega
            unfold pow5Mod25; rw [← ha_eq]; simp [Int.natCast_emod, Int.natCast_mul]
          have hpb : (pow5Mod25 b : Int) = (phi5p y * phi5p y * phi5p y * phi5p y * phi5p y) % 25 := by
            have hb_eq : (b : Int) = phi5p y := by unfold b phi5p; omega
            unfold pow5Mod25; rw [← hb_eq]; simp [Int.natCast_emod, Int.natCast_mul]
          have hpc : (pow5Mod25 c : Int) = (phi5p z * phi5p z * phi5p z * phi5p z * phi5p z) % 25 := by
            have hc_eq : (c : Int) = phi5p z := by unfold c phi5p; omega
            unfold pow5Mod25; rw [← hc_eq]; simp [Int.natCast_emod, Int.natCast_mul]
          omega
  · by_cases hx : Dvd pi5m x
    · exact Or.inl hx
    · by_cases hy : Dvd pi5m y
      · exact Or.inr (Or.inl hy)
      · by_cases hz : Dvd pi5m z
        · exact Or.inr (Or.inr hz)
        · exfalso
          have h0 : (phi5m (x ^ 5) + phi5m (y ^ 5) + phi5m (z ^ 5)) % 25 = 0 := by
            have := congrArg phi5m heq
            rw [phi5m_add, phi5m_add] at this
            have h00 : phi5m 0 = 0 := rfl
            rw [h00] at this; omega
          rw [phi5m_pow5, phi5m_pow5, phi5m_pow5] at h0
          let a := (phi5m x).toNat; let b := (phi5m y).toNat; let c := (phi5m z).toNat
          have ha_lt : a < 25 := by unfold a phi5m; omega
          have hb_lt : b < 25 := by unfold b phi5m; omega
          have hc_lt : c < 25 := by unfold c phi5m; omega
          have ha5 : a % 5 ≠ 0 := by rw [pi5m_dvd_iff] at hx; unfold a phi5m; omega
          have hb5 : b % 5 ≠ 0 := by rw [pi5m_dvd_iff] at hy; unfold b phi5m; omega
          have hc5 : c % 5 ≠ 0 := by rw [pi5m_dvd_iff] at hz; unfold c phi5m; omega
          have hcontra := helper a b c ha_lt hb_lt hc_lt ha5 hb5 hc5
          apply hcontra
          have hpa : (pow5Mod25 a : Int) = (phi5m x * phi5m x * phi5m x * phi5m x * phi5m x) % 25 := by
            have ha_eq : (a : Int) = phi5m x := by unfold a phi5m; omega
            unfold pow5Mod25; rw [← ha_eq]; simp [Int.natCast_emod, Int.natCast_mul]
          have hpb : (pow5Mod25 b : Int) = (phi5m y * phi5m y * phi5m y * phi5m y * phi5m y) % 25 := by
            have hb_eq : (b : Int) = phi5m y := by unfold b phi5m; omega
            unfold pow5Mod25; rw [← hb_eq]; simp [Int.natCast_emod, Int.natCast_mul]
          have hpc : (pow5Mod25 c : Int) = (phi5m z * phi5m z * phi5m z * phi5m z * phi5m z) % 25 := by
            have hc_eq : (c : Int) = phi5m z := by unfold c phi5m; omega
            unfold pow5Mod25; rw [← hc_eq]; simp [Int.natCast_emod, Int.natCast_mul]
          omega

/-- Abel UFD splitting for `p = 5` in `Z[i]`:
    For coprime `u, v` with `(u + v) * altSum u v 5 = (-r)^5` (`r ≠ 0`):
    - If `pi5p ∤ (u+v)` and `pi5m ∤ (u+v)`: `∃ t, u + v = t^5`.
    - If `pi5p ∣ (u+v)` and `pi5m ∤ (u+v)`: `∃ t, u + v = pi5p^4 * t^5`.
    - If `pi5p ∤ (u+v)` and `pi5m ∣ (u+v)`: `∃ t, u + v = pi5m^4 * t^5`.
    - If `pi5p ∣ (u+v)` and `pi5m ∣ (u+v)`: `∃ t, u + v = ⟨625, 0⟩ * t^5`. -/
theorem abel_split_5 {u v r : GaussInt} (hr : r ≠ 0) (hcop : IsCoprime u v)
    (hprod : (u + v) * altSum u v 5 = (-r) ^ 5) :
    (¬ Dvd pi5p (u + v) ∧ ¬ Dvd pi5m (u + v) ∧ ∃ t, u + v = t ^ 5) ∨
    (Dvd pi5p (u + v) ∧ ¬ Dvd pi5m (u + v) ∧ ∃ t, u + v = pi5p ^ 4 * t ^ 5) ∨
    (¬ Dvd pi5p (u + v) ∧ Dvd pi5m (u + v) ∧ ∃ t, u + v = pi5m ^ 4 * t ^ 5) ∨
    (Dvd pi5p (u + v) ∧ Dvd pi5m (u + v) ∧ ∃ t, u + v = ⟨625, 0⟩ * t ^ 5) := by
  have hsum_ne : u + v ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod
    have hnr : -r ≠ 0 := fun h => hr (by rw [← neg_neg r, h, neg_zero'])
    exact pow_ne_zero hnr 5 hprod.symm
  -- First prove: any irreducible `p` dividing both `u + v` and `altSum u v 5` divides `5 = pi5p * pi5m`!
  have hcommon_5 : ∀ p : GaussInt, Irreducible p → Dvd p (u + v) → Dvd p (altSum u v 5) →
      Dvd p pi5p ∨ Dvd p pi5m := by
    intro p hp hp1 hp2
    have hident : ∃ q : GaussInt, altSum u v 5 - (⟨5, 0⟩ : GaussInt) * v ^ 4 = (u + v) * q := by
      refine ⟨(u ^ 3 - u ^ 2 * v + u * v ^ 2 - v ^ 3) - v * (u ^ 2 - u * v + v ^ 2)
              + v ^ 2 * (u - v) - v ^ 3, ?_⟩
      apply ext <;> simp [altSum] <;> grind
    rcases hident with ⟨q, hq⟩
    have hp_5v4 : Dvd p ((⟨5, 0⟩ : GaussInt) * v ^ 4) := by
      have : (⟨5, 0⟩ : GaussInt) * v ^ 4 = altSum u v 5 - (u + v) * q := by
        rw [← hq]; apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub hp2 (dvd_mul_of_dvd_left hp1 q)
    have hp_not_v : ¬ Dvd p v := fun hpv => by
      have hpu : Dvd p u := by
        have : u = (u + v) - v := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hp1 hpv
      rcases hcop with ⟨a1, b1, hab⟩
      have hp_one : Dvd p 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hpu a1) (dvd_mul_of_dvd_right hpv b1)
      rcases hp_one with ⟨w, hw⟩
      have : 1 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
      have h1' := (nat_mul_eq_one this.symm).1; have hp1' : norm p > 1 := hp.1; omega
    have hp_5 : Dvd p (pi5p * pi5m) := by
      have h5 : (⟨5, 0⟩ : GaussInt) = pi5p * pi5m := rfl
      rw [h5] at hp_5v4
      cases irreducible_dvd_mul hp hp_5v4 with
      | inl h => exact h
      | inr hv4 => exact absurd (irreducible_dvd_pow hp hv4) hp_not_v
    exact irreducible_dvd_mul hp hp_5
  -- Helper: if `pi ∣ (u+v)` for `pi ∈ {pi5p, pi5m}`, then `pi^2 ∤ altSum u v 5`, so `pi^4 ∣ (u+v)`!
  have hpow4 : ∀ {pi : GaussInt}, (pi = pi5p ∨ pi = pi5m) → Dvd pi (u + v) →
      Dvd (pi ^ 4) (u + v) ∧ Dvd pi (altSum u v 5) ∧ ¬ Dvd (pi ^ 2) (altSum u v 5) := by
    intro pi hpi hdiv
    have hpi_irr : Irreducible pi := by rcases hpi with rfl | rfl; exact pi5p_irreducible; exact pi5m_irreducible
    have hpi_not_v : ¬ Dvd pi v := fun hpv => by
      have hpu : Dvd pi u := by
        have : u = (u + v) - v := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub hdiv hpv
      rcases hcop with ⟨a1, b1, hab⟩
      have hp1 : Dvd pi 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hpu a1) (dvd_mul_of_dvd_right hpv b1)
      rcases hp1 with ⟨w, hw⟩
      have : 1 = norm pi * norm w := by have := NormEuclidean.norm_mul pi w; rw [← hw] at this; exact this
      have h1' := (nat_mul_eq_one this.symm).1; have hpi1' : norm pi > 1 := hpi_irr.1; omega
    -- Write u = pi * k - v! Then altSum (pi*k - v) v 5 = 5*v^4 - 10*pi*k*v^3 + pi^2 * R!
    rcases hdiv with ⟨k, hk⟩
    have hu_eq : u = pi * k - v := by rw [← hk]; apply ext <;> simp <;> omega
    have hexp : altSum u v 5 = ⟨5, 0⟩ * v ^ 4 + pi * (pi * (pi ^ 2 * k ^ 4 - ⟨5, 0⟩ * pi * k ^ 3 * v + ⟨10, 0⟩ * k ^ 2 * v ^ 2) - ⟨10, 0⟩ * k * v ^ 3) := by
      rw [hu_eq]; apply ext <;> simp [altSum] <;> grind
    -- Since pi ∣ 5 and pi ∣ 10, pi ∣ altSum u v 5!
    -- Moreover pi^2 ∣ 10*pi, while pi^2 ∤ 5 (since pi5p ∤ pi5m and pi5m ∤ pi5p!), so pi^2 ∤ altSum u v 5!
    have hpi_5 : Dvd pi (⟨5, 0⟩ : GaussInt) := by
      rcases hpi with rfl | rfl
      · exact ⟨pi5m, rfl⟩
      · exact ⟨pi5p, rfl⟩
    have hpi_alt : Dvd pi (altSum u v 5) := by
      rw [hexp]; exact dvd_add (dvd_mul_of_dvd_left hpi_5 _) ⟨_, rfl⟩
    have hpi2_nalt : ¬ Dvd (pi ^ 2) (altSum u v 5) := by
      intro h2
      have h10pi : Dvd (pi ^ 2) (pi * (⟨10, 0⟩ * k * v ^ 3)) := by
        have hpi10 : Dvd pi (⟨10, 0⟩ : GaussInt) := dvd_trans hpi_5 ⟨⟨2, 0⟩, rfl⟩
        rcases hpi10 with ⟨m, hm⟩
        exact ⟨m * k * v ^ 3, by rw [hm]; apply ext <;> simp <;> grind⟩
      have hpi2_rest : Dvd (pi ^ 2) (pi * (pi * (pi ^ 2 * k ^ 4 - ⟨5, 0⟩ * pi * k ^ 3 * v + ⟨10, 0⟩ * k ^ 2 * v ^ 2) - ⟨10, 0⟩ * k * v ^ 3)) := by
        have : pi * (pi * (pi ^ 2 * k ^ 4 - ⟨5, 0⟩ * pi * k ^ 3 * v + ⟨10, 0⟩ * k ^ 2 * v ^ 2) - ⟨10, 0⟩ * k * v ^ 3) =
               pi ^ 2 * (pi ^ 2 * k ^ 4 - ⟨5, 0⟩ * pi * k ^ 3 * v + ⟨10, 0⟩ * k ^ 2 * v ^ 2) - pi * (⟨10, 0⟩ * k * v ^ 3) := by
          apply ext <;> simp <;> grind
        rw [this]; exact dvd_sub ⟨_, rfl⟩ h10pi
      have hpi2_5v4 : Dvd (pi ^ 2) ((⟨5, 0⟩ : GaussInt) * v ^ 4) := by
        have : (⟨5, 0⟩ : GaussInt) * v ^ 4 = altSum u v 5 - pi * (pi * (pi ^ 2 * k ^ 4 - ⟨5, 0⟩ * pi * k ^ 3 * v + ⟨10, 0⟩ * k ^ 2 * v ^ 2) - ⟨10, 0⟩ * k * v ^ 3) := by
          rw [hexp]; apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h2 hpi2_rest
      -- Cancel one factor of pi: pi ∣ (other_pi * v^4)!
      rcases hpi with rfl | rfl
      · have h5 : (⟨5, 0⟩ : GaussInt) = pi5p * pi5m := rfl
        rw [h5] at hpi2_5v4
        have hdiv_other : Dvd pi5p (pi5m * v ^ 4) := by
          rcases hpi2_5v4 with ⟨t, ht⟩; refine ⟨t, ?_⟩
          have hmul : pi5p * (pi5m * v ^ 4) = pi5p * (pi5p * t) := by
            rw [← mul_assoc, ht]; apply ext <;> simp <;> grind
          exact mul_left_cancel (by decide : pi5p ≠ 0) hmul
        cases irreducible_dvd_mul pi5p_irreducible hdiv_other with
        | inl hpm => rw [pi5p_dvd_iff] at hpm; simp at hpm
        | inr hv4 => exact hpi_not_v (irreducible_dvd_pow pi5p_irreducible hv4)
      · have h5 : (⟨5, 0⟩ : GaussInt) = pi5m * pi5p := rfl
        rw [h5] at hpi2_5v4
        have hdiv_other : Dvd pi5m (pi5p * v ^ 4) := by
          rcases hpi2_5v4 with ⟨t, ht⟩; refine ⟨t, ?_⟩
          have hmul : pi5m * (pi5p * v ^ 4) = pi5m * (pi5m * t) := by
            rw [← mul_assoc, ht]; apply ext <;> simp <;> grind
          exact mul_left_cancel (by decide : pi5m ≠ 0) hmul
        cases irreducible_dvd_mul pi5m_irreducible hdiv_other with
        | inl hmp => rw [pi5m_dvd_iff] at hmp; simp at hmp
        | inr hv4 => exact hpi_not_v (irreducible_dvd_pow pi5m_irreducible hv4)
    -- Now since pi ∣ (-r)^5, pi^5 ∣ (u+v)*altSum; writing altSum = pi * q with pi ∤ q gives pi^4 ∣ (u+v)!
    have hpi_r : Dvd pi (-r) := irreducible_dvd_pow hpi_irr (by rw [← hprod]; exact dvd_mul_of_dvd_left ⟨k, hk⟩ _)
    rcases hpi_r with ⟨r', hr'⟩
    rcases hpi_alt with ⟨q, hq⟩
    have hpi_nq : ¬ Dvd pi q := fun ⟨q', hq'⟩ => hpi2_nalt ⟨q', by rw [hq, hq']; apply ext <;> simp <;> grind⟩
    have h4prod : Dvd (pi ^ 4) ((u + v) * q) := by
      refine ⟨r' ^ 5, ?_⟩
      have hmul : pi * ((u + v) * q) = pi * (pi ^ 4 * r' ^ 5) := by
        have h1 : pi * ((u + v) * q) = (u + v) * (pi * q) := by rw [← mul_assoc, mul_comm pi (u + v), mul_assoc]
        have h2 : pi * (pi ^ 4 * r' ^ 5) = pi ^ 5 * r' ^ 5 := by
          rw [← mul_assoc, show pi ^ 5 = pi * pi ^ 4 from by rw [pow_succ, mul_comm]]
        rw [h1, ← hq, hprod, hr', mul_pow, h2]
      have hpi_ne : pi ≠ 0 := by rcases hpi with rfl | rfl <;> decide
      exact mul_left_cancel hpi_ne hmul
    exact ⟨pow_dvd_of_pow_dvd_mul hpi_irr hpi_nq 4 h4prod, ⟨q, hq⟩, hpi2_nalt⟩
  -- Now split on `Dvd pi5p (u+v)` and `Dvd pi5m (u+v)`!
  by_cases hp : Dvd pi5p (u + v) <;> by_cases hm : Dvd pi5m (u + v)
  · -- Both pi5p and pi5m divide u + v!
    rcases hpow4 (Or.inl rfl) hp with ⟨⟨s1, hs1⟩, ⟨q1, hq1⟩, hnp2⟩
    rcases hpow4 (Or.inr rfl) hm with ⟨hpm4, hpm_alt, hnm2⟩
    -- pi5p and pi5m are coprime irreducibles, so pi5m^4 ∣ s1 and pi5m ∣ q1!
    have hpm_np : ¬ Dvd pi5m pi5p := by rw [pi5m_dvd_iff]; decide
    have hpm4_s1 : Dvd (pi5m ^ 4) s1 := by
      have : Dvd (pi5m ^ 4) (s1 * pi5p ^ 4) := by rw [mul_comm, ← hs1]; exact hpm4
      have hnp4 : ¬ Dvd pi5m (pi5p ^ 4) := fun h => hpm_np (irreducible_dvd_pow pi5m_irreducible h)
      exact pow_dvd_of_pow_dvd_mul pi5m_irreducible hnp4 4 this
    rcases hpm4_s1 with ⟨s, hs⟩
    have hpm_q1 : Dvd pi5m q1 := by
      rw [hq1] at hpm_alt
      cases irreducible_dvd_mul pi5m_irreducible hpm_alt with
      | inl h => exact absurd h hpm_np
      | inr h => exact h
    rcases hpm_q1 with ⟨q, hq⟩
    have hsum_s : u + v = ⟨625, 0⟩ * s := by
      rw [hs1, hs]; apply ext <;> simp <;> grind
    have halt_q : altSum u v 5 = ⟨5, 0⟩ * q := by
      rw [hq1, hq]; apply ext <;> simp <;> grind
    -- Notice 5 = pi5p * pi5m divides (-r), so (-r) = 5 * r1 and s * q = r1^5 with IsCoprime s q!
    have h5_r : Dvd (⟨5, 0⟩ : GaussInt) (-r) := by
      have hpr : Dvd pi5p (-r) := irreducible_dvd_pow pi5p_irreducible (by rw [← hprod]; exact dvd_mul_of_dvd_left hp _)
      have hmr : Dvd pi5m (-r) := irreducible_dvd_pow pi5m_irreducible (by rw [← hprod]; exact dvd_mul_of_dvd_left hm _)
      rcases hpr with ⟨r0, hr0⟩
      rw [hr0] at hmr
      cases irreducible_dvd_mul pi5m_irreducible hmr with
      | inl h => exact absurd h hpm_np
      | inr h => rcases h with ⟨r1, hr1⟩; exact ⟨r1, by rw [hr0, hr1]; apply ext <;> simp <;> grind⟩
    rcases h5_r with ⟨r1, hr1⟩
    have hsq : s * q = r1 ^ 5 := by
      have hmul : (⟨3125, 0⟩ : GaussInt) * (s * q) = (⟨3125, 0⟩ : GaussInt) * (r1 ^ 5) := by
        have h1 : (⟨3125, 0⟩ : GaussInt) * (s * q) = (⟨625, 0⟩ * s) * (⟨5, 0⟩ * q) := by apply ext <;> simp <;> grind
        have h2 : (⟨3125, 0⟩ : GaussInt) * (r1 ^ 5) = (⟨5, 0⟩ * r1) ^ 5 := by rw [mul_pow]; apply ext <;> simp <;> grind
        rw [h1, ← hsum_s, ← halt_q, hprod, hr1, h2]
      exact mul_left_cancel (by decide : (⟨3125, 0⟩ : GaussInt) ≠ 0) hmul
    have hs_ne : s ≠ 0 := fun h0 => hsum_ne (by rw [hsum_s, h0, mul_zero])
    have hcop_sq : IsCoprime s q := by
      apply isCoprime_of_no_common_divisor; intro d hds hdq
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hds with ⟨k, hk⟩; rw [zero_mul] at hk; exact hs_ne hk
        have hd_gt : NormEuclidean.norm d > 1 := by
          have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
        rcases exists_irreducible_dvd hd_gt with ⟨p, hpi, hpd⟩
        have hps : Dvd p s := dvd_trans hpd hds
        have hpq : Dvd p q := dvd_trans hpd hdq
        have hp_sum : Dvd p (u + v) := by rw [hsum_s]; exact dvd_mul_of_dvd_right hps _
        have hp_alt : Dvd p (altSum u v 5) := by rw [halt_q]; exact dvd_mul_of_dvd_right hpq _
        rcases hcommon_5 p hpi hp_sum hp_alt with hpp | hpm'
        · -- p associate to pi5p => pi5p ∣ q => pi5p^2 ∣ altSum!
          rcases hpp with ⟨w, hw⟩
          have hw1 : norm w = 1 := by
            have hnm : 5 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
            rcases pi5p_irreducible.2 p ⟨w, hw⟩ with hp1' | hp5
            · have := hpi.1; omega
            · change norm p = 5 at hp5; rw [hp5] at hnm; omega
          rcases (isUnit_iff_norm_eq_one w).mpr hw1 with ⟨wi, hwi⟩
          have hpi5p_q : Dvd pi5p q := dvd_trans ⟨wi, by rw [hw, mul_assoc, hwi, mul_one]⟩ hpq
          rcases hpi5p_q with ⟨q', hq'⟩
          exact hnp2 ⟨pi5m * q', by rw [halt_q, hq']; apply ext <;> simp [pi5p, pi5m] <;> grind⟩
        · rcases hpm' with ⟨w, hw⟩
          have hw1 : norm w = 1 := by
            have hnm : 5 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
            rcases pi5m_irreducible.2 p ⟨w, hw⟩ with hp1' | hp5
            · have := hpi.1; omega
            · change norm p = 5 at hp5; rw [hp5] at hnm; omega
          rcases (isUnit_iff_norm_eq_one w).mpr hw1 with ⟨wi, hwi⟩
          have hpi5m_q : Dvd pi5m q := dvd_trans ⟨wi, by rw [hw, mul_assoc, hwi, mul_one]⟩ hpq
          rcases hpi5m_q with ⟨q', hq'⟩
          exact hnm2 ⟨pi5p * q', by rw [halt_q, hq']; apply ext <;> simp [pi5p, pi5m] <;> grind⟩
    rcases coprime_mul_eq_pow (k := 5) (by omega) hs_ne hcop_sq hsq with ⟨u0, v0, t0, _, huv0, hsu0, _⟩
    rcases unit_eq_pow5 ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with ⟨u1, hu1⟩
    exact Or.inr (Or.inr (Or.inr ⟨hp, hm, u1 * t0, by rw [hsum_s, hsu0, hu1, ← mul_pow]⟩))
  · -- Only pi5p ∣ (u+v), pi5m ∤ (u+v)!
    rcases hpow4 (Or.inl rfl) hp with ⟨⟨s, hs⟩, ⟨q, hq⟩, hnp2⟩
    have hpr : Dvd pi5p (-r) := irreducible_dvd_pow pi5p_irreducible (by rw [← hprod]; exact dvd_mul_of_dvd_left hp _)
    rcases hpr with ⟨r1, hr1⟩
    have hsq : s * q = r1 ^ 5 := by
      have hmul : pi5p ^ 5 * (s * q) = pi5p ^ 5 * (r1 ^ 5) := by
        have h1 : pi5p ^ 5 * (s * q) = (pi5p ^ 4 * s) * (pi5p * q) := by apply ext <;> simp [pi5p] <;> grind
        rw [h1, ← hs, ← hq, hprod, hr1, mul_pow]
      exact mul_left_cancel (by decide : pi5p ^ 5 ≠ 0) hmul
    have hs_ne : s ≠ 0 := fun h0 => hsum_ne (by rw [hs, h0, mul_zero])
    have hcop_sq : IsCoprime s q := by
      apply isCoprime_of_no_common_divisor; intro d hds hdq
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hds with ⟨k, hk⟩; rw [zero_mul] at hk; exact hs_ne hk
        have hd_gt : NormEuclidean.norm d > 1 := by
          have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
        rcases exists_irreducible_dvd hd_gt with ⟨p, hpi, hpd⟩
        have hps : Dvd p s := dvd_trans hpd hds
        have hpq : Dvd p q := dvd_trans hpd hdq
        have hp_sum : Dvd p (u + v) := by rw [hs]; exact dvd_mul_of_dvd_right hps _
        have hp_alt : Dvd p (altSum u v 5) := by rw [hq]; exact dvd_mul_of_dvd_right hpq _
        rcases hcommon_5 p hpi hp_sum hp_alt with hpp | hpm'
        · rcases hpp with ⟨w, hw⟩
          have hw1 : norm w = 1 := by
            have hnm : 5 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
            rcases pi5p_irreducible.2 p ⟨w, hw⟩ with hp1' | hp5
            · have := hpi.1; omega
            · change norm p = 5 at hp5; rw [hp5] at hnm; omega
          rcases (isUnit_iff_norm_eq_one w).mpr hw1 with ⟨wi, hwi⟩
          have hpi5p_q : Dvd pi5p q := dvd_trans ⟨wi, by rw [hw, mul_assoc, hwi, mul_one]⟩ hpq
          rcases hpi5p_q with ⟨q', hq'⟩
          exact hnp2 ⟨q', by rw [hq, hq', pow_succ, pow_succ, pow_zero, one_mul, mul_assoc]⟩
        · rcases hpm' with ⟨w, hw⟩
          have hw1 : norm w = 1 := by
            have hnm : 5 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
            rcases pi5m_irreducible.2 p ⟨w, hw⟩ with hp1' | hp5
            · have := hpi.1; omega
            · change norm p = 5 at hp5; rw [hp5] at hnm; omega
          rcases (isUnit_iff_norm_eq_one w).mpr hw1 with ⟨wi, hwi⟩
          exact hm (dvd_trans ⟨wi, by rw [hw, mul_assoc, hwi, mul_one]⟩ hp_sum)
    rcases coprime_mul_eq_pow (k := 5) (by omega) hs_ne hcop_sq hsq with ⟨u0, v0, t0, _, huv0, hsu0, _⟩
    rcases unit_eq_pow5 ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with ⟨u1, hu1⟩
    exact Or.inr (Or.inl ⟨hp, hm, u1 * t0, by rw [hs, hsu0, hu1, ← mul_pow]⟩)
  · -- Only pi5m ∣ (u+v), pi5p ∤ (u+v)!
    rcases hpow4 (Or.inr rfl) hm with ⟨⟨s, hs⟩, ⟨q, hq⟩, hnm2⟩
    have hmr : Dvd pi5m (-r) := irreducible_dvd_pow pi5m_irreducible (by rw [← hprod]; exact dvd_mul_of_dvd_left hm _)
    rcases hmr with ⟨r1, hr1⟩
    have hsq : s * q = r1 ^ 5 := by
      have hmul : pi5m ^ 5 * (s * q) = pi5m ^ 5 * (r1 ^ 5) := by
        have h1 : pi5m ^ 5 * (s * q) = (pi5m ^ 4 * s) * (pi5m * q) := by apply ext <;> simp [pi5m] <;> grind
        rw [h1, ← hs, ← hq, hprod, hr1, mul_pow]
      exact mul_left_cancel (by decide : pi5m ^ 5 ≠ 0) hmul
    have hs_ne : s ≠ 0 := fun h0 => hsum_ne (by rw [hs, h0, mul_zero])
    have hcop_sq : IsCoprime s q := by
      apply isCoprime_of_no_common_divisor; intro d hds hdq
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hds with ⟨k, hk⟩; rw [zero_mul] at hk; exact hs_ne hk
        have hd_gt : NormEuclidean.norm d > 1 := by
          have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
        rcases exists_irreducible_dvd hd_gt with ⟨p, hpi, hpd⟩
        have hps : Dvd p s := dvd_trans hpd hds
        have hpq : Dvd p q := dvd_trans hpd hdq
        have hp_sum : Dvd p (u + v) := by rw [hs]; exact dvd_mul_of_dvd_right hps _
        have hp_alt : Dvd p (altSum u v 5) := by rw [hq]; exact dvd_mul_of_dvd_right hpq _
        rcases hcommon_5 p hpi hp_sum hp_alt with hpp | hpm'
        · rcases hpp with ⟨w, hw⟩
          have hw1 : norm w = 1 := by
            have hnm : 5 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
            rcases pi5p_irreducible.2 p ⟨w, hw⟩ with hp1' | hp5
            · have := hpi.1; omega
            · change norm p = 5 at hp5; rw [hp5] at hnm; omega
          rcases (isUnit_iff_norm_eq_one w).mpr hw1 with ⟨wi, hwi⟩
          exact hp (dvd_trans ⟨wi, by rw [hw, mul_assoc, hwi, mul_one]⟩ hp_sum)
        · rcases hpm' with ⟨w, hw⟩
          have hw1 : norm w = 1 := by
            have hnm : 5 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
            rcases pi5m_irreducible.2 p ⟨w, hw⟩ with hp1' | hp5
            · have := hpi.1; omega
            · change norm p = 5 at hp5; rw [hp5] at hnm; omega
          rcases (isUnit_iff_norm_eq_one w).mpr hw1 with ⟨wi, hwi⟩
          have hpi5m_q : Dvd pi5m q := dvd_trans ⟨wi, by rw [hw, mul_assoc, hwi, mul_one]⟩ hpq
          rcases hpi5m_q with ⟨q', hq'⟩
          exact hnm2 ⟨q', by rw [hq, hq', pow_succ, pow_succ, pow_zero, one_mul, mul_assoc]⟩
    rcases coprime_mul_eq_pow (k := 5) (by omega) hs_ne hcop_sq hsq with ⟨u0, v0, t0, _, huv0, hsu0, _⟩
    rcases unit_eq_pow5 ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with ⟨u1, hu1⟩
    exact Or.inr (Or.inr (Or.inl ⟨hp, hm, u1 * t0, by rw [hs, hsu0, hu1, ← mul_pow]⟩))
  · -- Neither pi5p nor pi5m divides u + v => IsCoprime (u+v) (altSum u v 5)!
    have hcop_f : IsCoprime (u + v) (altSum u v 5) := by
      apply isCoprime_of_no_common_divisor; intro d hd1 hd2
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := fun h0 => by subst h0; rcases hd1 with ⟨k, hk⟩; rw [zero_mul] at hk; exact hsum_ne hk
        have hd_gt : NormEuclidean.norm d > 1 := by
          have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
        rcases exists_irreducible_dvd hd_gt with ⟨p, hpi, hpd⟩
        have hp1 := dvd_trans hpd hd1; have hp2 := dvd_trans hpd hd2
        rcases hcommon_5 p hpi hp1 hp2 with hpp | hpm'
        · rcases hpp with ⟨w, hw⟩
          have hw1 : norm w = 1 := by
            have hnm : 5 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
            rcases pi5p_irreducible.2 p ⟨w, hw⟩ with hp1' | hp5
            · have := hpi.1; omega
            · change norm p = 5 at hp5; rw [hp5] at hnm; omega
          rcases (isUnit_iff_norm_eq_one w).mpr hw1 with ⟨wi, hwi⟩
          exact hp (dvd_trans ⟨wi, by rw [hw, mul_assoc, hwi, mul_one]⟩ hp1)
        · rcases hpm' with ⟨w, hw⟩
          have hw1 : norm w = 1 := by
            have hnm : 5 = norm p * norm w := by have := NormEuclidean.norm_mul p w; rw [← hw] at this; exact this
            rcases pi5m_irreducible.2 p ⟨w, hw⟩ with hp1' | hp5
            · have := hpi.1; omega
            · change norm p = 5 at hp5; rw [hp5] at hnm; omega
          rcases (isUnit_iff_norm_eq_one w).mpr hw1 with ⟨wi, hwi⟩
          exact hm (dvd_trans ⟨wi, by rw [hw, mul_assoc, hwi, mul_one]⟩ hp1)
    rcases coprime_mul_eq_pow (k := 5) (by omega) hsum_ne hcop_f hprod with ⟨u0, v0, t0, _, huv0, htu0, _⟩
    rcases unit_eq_pow5 ((isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩) with ⟨u1, hu1⟩
    exact Or.inl ⟨hp, hm, u1 * t0, by rw [htu0, hu1, ← mul_pow]⟩

-- Finite disks for `p = 5` in `GaussInt`:
def ziDisk5Q1 : List GaussInt := [⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨1, 2⟩]

def ziDisk5 : List GaussInt :=
  ziDisk5Q1.flatMap (fun a => [a, -a, I * a, (-I) * a])

def ziDisk20 : List GaussInt :=
  (List.range 9).flatMap (fun (r : Nat) =>
    let re : Int := (r : Int) - 4
    (List.range 9).filterMap (fun (i : Nat) =>
      let im : Int := (i : Int) - 4
      let g : GaussInt := ⟨re, im⟩
      if (re != 0 || im != 0) && decide (re * re + im * im ≤ 20) then some g else none))

-- Precompute 5th powers for fast kernel `decide`:
def ziPow5_20 : List GaussInt := ziDisk20.map (fun t => t ^ 5)
def ziPow5_5pQ1 : List GaussInt := ziDisk5Q1.map (fun t => pi5p ^ 4 * t ^ 5)
def ziPow5_5m : List GaussInt := ziDisk5.map (fun t => pi5m ^ 4 * t ^ 5)

def checkAbel5_Case1 (sy sz : GaussInt) : Bool :=
  let tx_re := sy.re + sz.re - 625
  let tx_im := sy.im + sz.im
  -- Must be divisible by 2 * 5 = 10!
  if tx_re % 10 == 0 && tx_im % 10 == 0 then
    let x : GaussInt := ⟨tx_re / 2, tx_im / 2⟩
    let y : GaussInt := ⟨(sz.re + 625 - sy.re) / 2, (sz.im - sy.im) / 2⟩
    let z : GaussInt := ⟨(625 + sy.re - sz.re) / 2, (sy.im - sz.im) / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 5 + y ^ 5 + z ^ 5 != 0)
  else true

def checkAbel5_Case2 (sx sy sz : GaussInt) : Bool :=
  let tx_re := sy.re + sz.re - sx.re
  let tx_im := sy.im + sz.im - sx.im
  if tx_re % 2 == 0 && tx_im % 2 == 0 && (tx_re - 2 * tx_im) % 5 == 0 then
    let ty_re := sz.re + sx.re - sy.re
    let ty_im := sz.im + sx.im - sy.im
    if (ty_re + 2 * ty_im) % 5 == 0 then
      let x : GaussInt := ⟨tx_re / 2, tx_im / 2⟩
      let y : GaussInt := ⟨ty_re / 2, ty_im / 2⟩
      let z : GaussInt := ⟨(sx.re + sy.re - sz.re) / 2, (sx.im + sy.im - sz.im) / 2⟩
      if x == 0 || y == 0 || z == 0 then true
      else (x ^ 5 + y ^ 5 + z ^ 5 != 0)
    else true
  else true

/-- **PURE KERNEL `decide`** verification of ALL Case 1 (`4,624` pairs) and Case 2 (`6,800` triples)
    for `p = 5` in `Z[i]` — ZERO `native_decide`, ZERO `Lean.ofReduceBool`! -/
theorem zi_p5_case1_check :
    ziPow5_20.all (fun sy => ziPow5_20.all (fun sz => checkAbel5_Case1 sy sz)) = true := by
  decide

theorem zi_p5_case2_check :
    ziPow5_5pQ1.all (fun sx => ziPow5_5m.all (fun sy => ziPow5_20.all (fun sz =>
      checkAbel5_Case2 sx sy sz))) = true := by
  decide

theorem rotate_to_Q1 {a : GaussInt} (ha : a ≠ 0) :
    ∃ u : GaussInt, norm u = 1 ∧ (u * a).re > 0 ∧ (u * a).im ≥ 0 := by
  by_cases hrp : a.re > 0
  · by_cases him : a.im ≥ 0
    · exact ⟨1, rfl, by simp; omega, by simp; omega⟩
    · exact ⟨I, rfl, by simp; omega, by simp; omega⟩
  · by_cases hrn : a.re < 0
    · by_cases him : a.im ≤ 0
      · exact ⟨-1, rfl, by simp; omega, by simp; omega⟩
      · exact ⟨-I, rfl, by simp; omega, by simp; omega⟩
    · have hr0 : a.re = 0 := by omega
      have him0 : a.im ≠ 0 := fun h => ha (ext hr0 h)
      by_cases hp : a.im > 0
      · exact ⟨-I, rfl, by simp; omega, by simp; omega⟩
      · exact ⟨I, rfl, by simp; omega, by simp; omega⟩

theorem mem_ziDisk5Q1 {t : GaussInt} (hre : t.re > 0) (him : t.im ≥ 0) (ht : norm t ≤ 5) :
    t ∈ ziDisk5Q1 := by
  have hsq : t.re * t.re + t.im * t.im ≤ 5 := by have := norm_coe t; unfold normInt at this; omega
  have hr : t.re = 1 ∨ t.re = 2 := by
    by_cases hgt : t.re ≥ 3
    · have := Int.mul_le_mul hgt hgt (by omega) (by omega); have := sq_nonneg t.im; omega
    · omega
  have hi : t.im = 0 ∨ t.im = 1 ∨ t.im = 2 := by
    by_cases hgt : t.im ≥ 3
    · have := Int.mul_le_mul hgt hgt (by omega) (by omega); have := sq_nonneg t.re; omega
    · omega
  rcases t with ⟨r, i⟩; simp at hr hi hsq
  rcases hr with rfl | rfl <;> rcases hi with rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · omega

theorem mem_ziDisk5 {t : GaussInt} (ht0 : t ≠ 0) (ht : norm t ≤ 5) : t ∈ ziDisk5 := by
  rcases rotate_to_Q1 ht0 with ⟨u, hu1, hre, him⟩
  have hnorm_ua : norm (u * t) ≤ 5 := by
    have := NormEuclidean.norm_mul u t; change norm (u * t) = norm u * norm t at this
    rw [this, hu1, Nat.one_mul]; exact ht
  have hmem := mem_ziDisk5Q1 hre him hnorm_ua
  unfold ziDisk5; rw [List.mem_flatMap]
  refine ⟨u * t, hmem, ?_⟩
  rcases unit_cases hu1 with rfl | rfl | rfl | rfl
  · simp [one_mul]
  · simp; right; left; apply ext <;> simp
  · simp; right; right; right; apply ext <;> simp
  · simp; right; right; left; apply ext <;> simp

theorem mem_ziDisk20 {t : GaussInt} (ht0 : t ≠ 0) (ht : norm t ≤ 20) : t ∈ ziDisk20 := by
  have hsq : t.re * t.re + t.im * t.im ≤ 20 := by have := norm_coe t; unfold normInt at this; omega
  have hr : t.re.natAbs ≤ 4 := by
    by_cases hgt : t.re.natAbs ≥ 5
    · have h1 := Nat.mul_le_mul hgt hgt; have h2 := sq_eq_natAbs_sq t.re; have h3 := sq_nonneg t.im; omega
    · omega
  have hi : t.im.natAbs ≤ 4 := by
    by_cases hgt : t.im.natAbs ≥ 5
    · have h1 := Nat.mul_le_mul hgt hgt; have h2 := sq_eq_natAbs_sq t.im; have h3 := sq_nonneg t.re; omega
    · omega
  unfold ziDisk20; rw [List.mem_flatMap]
  refine ⟨(t.re + 4).toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_filterMap]
  refine ⟨(t.im + 4).toNat, List.mem_range.mpr (by omega), ?_⟩
  have hre' : ((t.re + 4).toNat : Int) - 4 = t.re := by omega
  have him' : ((t.im + 4).toNat : Int) - 4 = t.im := by omega
  rw [hre', him']
  have hne : (t.re != 0 || t.im != 0) = true := by
    by_cases h1 : t.re = 0
    · have h2 : t.im ≠ 0 := fun h => ht0 (ext h1 h)
      have h2' : (t.im != 0) = true := by simp [bne_iff_ne, h2]
      simp [h2']
    · have h1' : (t.re != 0) = true := by simp [bne_iff_ne, h1]
      simp [h1']
  have hle' : decide (t.re * t.re + t.im * t.im ≤ 20) = true := decide_eq_true hsq
  simp [hne, hle']

private theorem flt5p_mod5 (g : GaussInt) :
    ((g ^ 5).re - 2 * (g ^ 5).im) % 5 = (g.re - 2 * g.im) % 5 := by
  have h1 : (phi5p (g ^ 5)) % 5 = ((g ^ 5).re - 2 * (g ^ 5).im) % 5 := by unfold phi5p; omega
  have h2 : (phi5p (g ^ 5)) % 5 = ((phi5p g) * (phi5p g) * (phi5p g) * (phi5p g) * (phi5p g)) % 5 := by
    rw [phi5p_pow5]; omega
  -- Fermat's Little Theorem mod 5 for any Int `r`: `(r*r*r*r*r) % 5 = r % 5`!
  have flt_int : ∀ r : Int, (r * r * r * r * r) % 5 = r % 5 := by
    intro r
    have hrm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
    rcases hrm with h | h | h | h | h <;> (
      have hr : r = 5 * (r / 5) + r % 5 := by omega
      rw [h] at hr; rw [hr]; grind)
  have h3 := flt_int (phi5p g)
  have h4 : (phi5p g) % 5 = (g.re - 2 * g.im) % 5 := by unfold phi5p; omega
  omega

private theorem flt5m_mod5 (g : GaussInt) :
    ((g ^ 5).re + 2 * (g ^ 5).im) % 5 = (g.re + 2 * g.im) % 5 := by
  have h1 : (phi5m (g ^ 5)) % 5 = ((g ^ 5).re + 2 * (g ^ 5).im) % 5 := by unfold phi5m; omega
  have h2 : (phi5m (g ^ 5)) % 5 = ((phi5m g) * (phi5m g) * (phi5m g) * (phi5m g) * (phi5m g)) % 5 := by
    rw [phi5m_pow5]; omega
  have flt_int : ∀ r : Int, (r * r * r * r * r) % 5 = r % 5 := by
    intro r
    have hrm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
    rcases hrm with h | h | h | h | h <;> (
      have hr : r = 5 * (r / 5) + r % 5 := by omega
      rw [h] at hr; rw [hr]; grind)
  have h3 := flt_int (phi5m g)
  have h4 : (phi5m g) % 5 = (g.re + 2 * g.im) % 5 := by unfold phi5m; omega
  omega

/-- **Complete Formal Elimination of `p = 5` over `Z[i]` below cutoff `|x|,|y|,|z| < 913`**!
    100% pure-kernel verified (ZERO `sorry`, ZERO `native_decide`). -/
theorem flt_five_gaussian_bounded {x y z : GaussInt}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hbx : norm x < 913 * 913) (hby : norm y < 913 * 913) (hbz : norm z < 913 * 913)
    (heq : x ^ 5 + y ^ 5 = z ^ 5) : False := by
  -- Helper: kill any symmetric triple `a^5 + b^5 + c^5 = 0` with `pi5p ∣ a` and (`pi5m ∣ a` OR `pi5m ∣ b`)!
  have kill_ordered : ∀ {a b c : GaussInt}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      IsCoprime a b → IsCoprime b c → IsCoprime c a →
      norm a < 913 * 913 → norm b < 913 * 913 → norm c < 913 * 913 →
      a ^ 5 + b ^ 5 + c ^ 5 = 0 → Dvd pi5p a → (Dvd pi5m a ∨ Dvd pi5m b) → False := by
    intro a b c ha hb hc hab hbc hca hba hbb hbc_bd h0 hpa hma_or_b
    -- Notice: since a, b, c are pairwise coprime and pi5p ∣ a, we have pi5p ∤ b, pi5p ∤ c,
    -- hence pi5p ∣ (b + c) (since b^5 + c^5 = -a^5), pi5p ∤ (c + a), pi5p ∤ (a + b)!
    have hnot1p : ¬ Dvd pi5p 1 := fun ⟨w, hw⟩ => by
      have : 1 = 5 * norm w := by have := NormEuclidean.norm_mul pi5p w; rw [← hw] at this; exact this
      omega
    have hnot1m : ¬ Dvd pi5m 1 := fun ⟨w, hw⟩ => by
      have : 1 = 5 * norm w := by have := NormEuclidean.norm_mul pi5m w; rw [← hw] at this; exact this
      omega
    have hpb_n : ¬ Dvd pi5p b := fun h => by
      rcases hab with ⟨u, v, huv⟩; exact hnot1p (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right h v))
    have hpc_n : ¬ Dvd pi5p c := fun h => by
      rcases hca with ⟨u, v, huv⟩; exact hnot1p (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hpa v))
    have hp_ca_n : ¬ Dvd pi5p (c + a) := fun h => hpc_n (by
      have : c = (c + a) - a := by apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub h hpa)
    have hp_ab_n : ¬ Dvd pi5p (a + b) := fun h => hpb_n (by
      have : b = (a + b) - a := by apply ext <;> simp <;> omega
      rw [this]; exact dvd_sub h hpa)
    have hp_bc : Dvd pi5p (b + c) := by
      rw [pi5p_dvd_iff]
      have hpa' := (pi5p_dvd_iff a).mp hpa
      have h0' := congrArg (fun g : GaussInt => (g.re - 2 * g.im) % 5) h0
      simp only [re_add, im_add, re_zero, im_zero] at h0'
      have ha5 := flt5p_mod5 a; have hb5 := flt5p_mod5 b; have hc5 := flt5p_mod5 c
      simp only [re_add, im_add]; omega
    have hm_bc_iff : ∀ u v r : GaussInt, u ^ 5 + v ^ 5 + r ^ 5 = 0 → Dvd pi5m r → Dvd pi5m (u + v) := by
      intro u v r h0r hmr
      rw [pi5m_dvd_iff]
      have hmr' := (pi5m_dvd_iff r).mp hmr
      have h0' := congrArg (fun g : GaussInt => (g.re + 2 * g.im) % 5) h0r
      simp only [re_add, im_add, re_zero, im_zero] at h0'
      have hu5 := flt5m_mod5 u; have hv5 := flt5m_mod5 v; have hr5 := flt5m_mod5 r
      simp only [re_add, im_add]; omega
    have hprod_bc : (b + c) * altSum b c 5 = (-a) ^ 5 := by
      rw [mul_altSum_odd b c 2, neg_pow_odd a 2]
      have := congrArg (fun g => g - a ^ 5) h0
      apply ext <;> (have h1 := congrArg GaussInt.re h0; have h2 := congrArg GaussInt.im h0; simp at h1 h2 ⊢; omega)
    have hprod_ca : (c + a) * altSum c a 5 = (-b) ^ 5 := by
      rw [mul_altSum_odd c a 2, neg_pow_odd b 2]
      apply ext <;> (have h1 := congrArg GaussInt.re h0; have h2 := congrArg GaussInt.im h0; simp at h1 h2 ⊢; omega)
    have hprod_ab : (a + b) * altSum a b 5 = (-c) ^ 5 := by
      rw [mul_altSum_odd a b 2, neg_pow_odd c 2]
      apply ext <;> (have h1 := congrArg GaussInt.re h0; have h2 := congrArg GaussInt.im h0; simp at h1 h2 ⊢; omega)
    have hbd_bc : norm (b + c) < 4 * 913 * 913 := by have := norm_parallelogram_le b c; omega
    have hbd_ca : norm (c + a) < 4 * 913 * 913 := by have := norm_parallelogram_le c a; omega
    have hbd_ab : norm (a + b) < 4 * 913 * 913 := by have := norm_parallelogram_le a b; omega
    rcases hma_or_b with hma | hmb
    · -- CASE 1: BOTH pi5p and pi5m divide a!
      have hm_bc : Dvd pi5m (b + c) := hm_bc_iff b c a (by rw [← h0]; apply ext <;> simp <;> omega) hma
      have hmb_n : ¬ Dvd pi5m b := fun h => by
        rcases hab with ⟨u, v, huv⟩; exact hnot1m (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hma u) (dvd_mul_of_dvd_right h v))
      have hmc_n : ¬ Dvd pi5m c := fun h => by
        rcases hca with ⟨u, v, huv⟩; exact hnot1m (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hma v))
      have hm_ca_n : ¬ Dvd pi5m (c + a) := fun h => hmc_n (by
        have : c = (c + a) - a := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h hma)
      have hm_ab_n : ¬ Dvd pi5m (a + b) := fun h => hmb_n (by
        have : b = (a + b) - a := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h hma)
      have ⟨ta, hta⟩ : ∃ ta, b + c = ⟨625, 0⟩ * ta ^ 5 := by
        rcases abel_split_5 ha hbc hprod_bc with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, t, ht⟩
        · exact absurd hp_bc h
        · exact absurd hm_bc h
        · exact absurd hp_bc h
        · exact ⟨t, ht⟩
      have ⟨tb, htb⟩ : ∃ tb, c + a = tb ^ 5 := by
        rcases abel_split_5 hb hca hprod_ca with ⟨_, _, t, ht⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
        · exact ⟨t, ht⟩
        · exact absurd h hp_ca_n
        · exact absurd h hm_ca_n
        · exact absurd h hp_ca_n
      have ⟨tc, htc⟩ : ∃ tc, a + b = tc ^ 5 := by
        rcases abel_split_5 hc hab hprod_ab with ⟨_, _, t, ht⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
        · exact ⟨t, ht⟩
        · exact absurd h hp_ab_n
        · exact absurd h hm_ab_n
        · exact absurd h hp_ab_n
      -- Show norm ta = 1!
      have hta_ne : ta ≠ 0 := fun h0' => by
        rw [h0'] at hta; have : b + c = 0 := by rw [hta]; decide
        rw [this, zero_mul] at hprod_bc
        exact pow_ne_zero (fun h => ha (by rw [← neg_neg a, h, neg_zero'])) 5 hprod_bc.symm
      have hta_1 : norm ta = 1 := Classical.byContradiction fun hne1 => by
        have hge2 : norm ta ≥ 2 := by have : norm ta ≠ 0 := fun h => hta_ne ((norm_eq_zero ta).mp h); omega
        have hnm : norm (b + c) = 625 * 625 * norm ta ^ 5 := by
          have m1 := NormEuclidean.norm_mul (⟨625, 0⟩ : GaussInt) (ta ^ 5)
          have m2 := NormEuclidean.norm_pow ta 5
          change norm (⟨625, 0⟩ * ta ^ 5) = norm ⟨625, 0⟩ * norm (ta ^ 5) at m1
          change norm (ta ^ 5) = norm ta ^ 5 at m2
          rw [hta, m1, m2]; rfl
        have h25 : 2 ^ 5 ≤ norm ta ^ 5 := Nat.pow_le_pow_left hge2 5
        omega
      -- Rotate (a, b, c) by u = ta⁻¹ (a unit!) so rotated (a', b', c') has b' + c' = 625, c' + a' = tb'^5, a' + b' = tc'^5!
      rcases (isUnit_iff_norm_eq_one ta).mpr hta_1 with ⟨u, hu⟩
      have hu1 : norm u = 1 := by
        have m := NormEuclidean.norm_mul ta u
        change norm (ta * u) = norm ta * norm u at m
        rw [hu, hta_1, Nat.one_mul] at m; exact m.symm
      have hu5 : u ^ 5 = u := by rcases unit_cases hu1 with rfl | rfl | rfl | rfl <;> rfl
      let a' := u * a; let b' := u * b; let c' := u * c
      let tb' := u * tb; let tc' := u * tc
      have ha'_ne : a' ≠ 0 := fun h => by
        cases mul_eq_zero h with | inl h0' => rw [h0', mul_zero] at hu; exact absurd hu (by decide) | inr h => exact ha h
      have hb'_ne : b' ≠ 0 := fun h => by
        cases mul_eq_zero h with | inl h0' => rw [h0', mul_zero] at hu; exact absurd hu (by decide) | inr h => exact hb h
      have hc'_ne : c' ≠ 0 := fun h => by
        cases mul_eq_zero h with | inl h0' => rw [h0', mul_zero] at hu; exact absurd hu (by decide) | inr h => exact hc h
      have hbc' : b' + c' = ⟨625, 0⟩ := by
        have : u * (b + c) = b' + c' := left_distrib u b c
        rw [← this, hta, ← mul_assoc, mul_comm u ⟨625, 0⟩, mul_assoc, ← hu5, ← mul_pow,
            mul_comm u ta, hu, one_pow, mul_one]
      have hca' : c' + a' = tb' ^ 5 := by
        have : u * (c + a) = c' + a' := left_distrib u c a
        rw [← this, htb, ← hu5, ← mul_pow]
      have hab' : a' + b' = tc' ^ 5 := by
        have : u * (a + b) = a' + b' := left_distrib u a b
        rw [← this, htc, ← hu5, ← mul_pow]
      have h0' : a' ^ 5 + b' ^ 5 + c' ^ 5 = 0 := by
        have : a' ^ 5 + b' ^ 5 + c' ^ 5 = u ^ 5 * (a ^ 5 + b ^ 5 + c ^ 5) := by
          simp only [a', b', c', mul_pow, left_distrib]
        rw [this, h0, mul_zero]
      have h5_a' : a'.re % 5 = 0 ∧ a'.im % 5 = 0 := by
        have h5a : Dvd (⟨5, 0⟩ : GaussInt) a := by
          rcases hpa with ⟨k, hk⟩; rw [hk] at hma
          cases irreducible_dvd_mul pi5m_irreducible hma with
          | inl h => rw [pi5m_dvd_iff] at h; simp at h
          | inr h => rcases h with ⟨k', hk'⟩; exact ⟨k', by rw [hk, hk']; apply ext <;> simp <;> grind⟩
        rcases h5a with ⟨k, hk⟩
        have : a' = ⟨5, 0⟩ * (u * k) := by simp only [a', hk]; apply ext <;> simp <;> grind
        have h1 := congrArg GaussInt.re this; have h2 := congrArg GaussInt.im this
        simp at h1 h2; omega
      have htb'_ne : tb' ≠ 0 := fun h => by
        rw [h] at hca'; have : c' + a' = 0 := by rw [hca']; decide
        have hca0 : c + a = 0 := by
          have : u * (c + a) = 0 := by rw [left_distrib]; exact this
          cases mul_eq_zero this with | inl h0' => rw [h0', mul_zero] at hu; exact absurd hu (by decide) | inr h => exact h
        rw [hca0, zero_mul] at hprod_ca
        exact pow_ne_zero (fun h' => hb (by rw [← neg_neg b, h', neg_zero'])) 5 hprod_ca.symm
      have htc'_ne : tc' ≠ 0 := fun h => by
        rw [h] at hab'; have : a' + b' = 0 := by rw [hab']; decide
        have hab0 : a + b = 0 := by
          have : u * (a + b) = 0 := by rw [left_distrib]; exact this
          cases mul_eq_zero this with | inl h0' => rw [h0', mul_zero] at hu; exact absurd hu (by decide) | inr h => exact h
        rw [hab0, zero_mul] at hprod_ab
        exact pow_ne_zero (fun h' => hc (by rw [← neg_neg c, h', neg_zero'])) 5 hprod_ab.symm
      have htb'_bd : norm tb' ≤ 20 := Classical.byContradiction fun hgt => by
        have h21 : norm tb' ≥ 21 := by omega
        have hnm : norm (c + a) = norm tb' ^ 5 := by
          have h1 : norm (c' + a') = norm (c + a) := by
            have : c' + a' = u * (c + a) := (left_distrib u c a).symm
            rw [this, norm_mul_g, hu1, Nat.one_mul]
          rw [← h1, hca', norm_pow_g]
        have h21_5 : 21 ^ 5 ≤ norm tb' ^ 5 := Nat.pow_le_pow_left h21 5
        omega
      have htc'_bd : norm tc' ≤ 20 := Classical.byContradiction fun hgt => by
        have h21 : norm tc' ≥ 21 := by omega
        have hnm : norm (a + b) = norm tc' ^ 5 := by
          have h1 : norm (a' + b') = norm (a + b) := by
            have : a' + b' = u * (a + b) := (left_distrib u a b).symm
            rw [this, norm_mul_g, hu1, Nat.one_mul]
          rw [← h1, hab', norm_pow_g]
        have h21_5 : 21 ^ 5 ≤ norm tc' ^ 5 := Nat.pow_le_pow_left h21 5
        omega
      have hsy_mem : tb' ^ 5 ∈ ziPow5_20 := List.mem_map.mpr ⟨tb', mem_ziDisk20 htb'_ne htb'_bd, rfl⟩
      have hsz_mem : tc' ^ 5 ∈ ziPow5_20 := List.mem_map.mpr ⟨tc', mem_ziDisk20 htc'_ne htc'_bd, rfl⟩
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp zi_p5_case1_check (tb' ^ 5) hsy_mem) (tc' ^ 5) hsz_mem
      unfold checkAbel5_Case1 at hchk; dsimp only at hchk
      rw [← hca', ← hab'] at hchk
      have hr625 : b'.re + c'.re = 625 := congrArg GaussInt.re hbc'
      have hi625 : b'.im + c'.im = 0 := congrArg GaussInt.im hbc'
      have htx_re : (c' + a').re + (a' + b').re - 625 = 2 * a'.re := by simp only [re_add]; omega
      have htx_im : (c' + a').im + (a' + b').im = 2 * a'.im := by simp only [im_add]; omega
      have hty_re : (a' + b').re + 625 - (c' + a').re = 2 * b'.re := by simp only [re_add]; omega
      have hty_im : (a' + b').im - (c' + a').im = 2 * b'.im := by simp only [im_add]; omega
      have htz_re : 625 + (c' + a').re - (a' + b').re = 2 * c'.re := by simp only [re_add]; omega
      have htz_im : (c' + a').im - (a' + b').im = 2 * c'.im := by simp only [im_add]; omega
      rw [htx_re, htx_im, hty_re, hty_im, htz_re, htz_im] at hchk
      have hm10r : (2 * a'.re) % 10 = 0 := by omega
      have hm10i : (2 * a'.im) % 10 = 0 := by omega
      have hdx : (⟨(2 * a'.re) / 2, (2 * a'.im) / 2⟩ : GaussInt) = a' := by apply ext <;> simp <;> omega
      have hdy : (⟨(2 * b'.re) / 2, (2 * b'.im) / 2⟩ : GaussInt) = b' := by apply ext <;> simp <;> omega
      have hdz : (⟨(2 * c'.re) / 2, (2 * c'.im) / 2⟩ : GaussInt) = c' := by apply ext <;> simp <;> omega
      simp only [hm10r, hm10i, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
                 beq_false_of_ne ha'_ne, beq_false_of_ne hb'_ne, beq_false_of_ne hc'_ne,
                 Bool.or_self, Bool.false_eq_true, h0'] at hchk
      exact Bool.noConfusion hchk
    · -- CASE 2: pi5p ∣ a AND pi5m ∣ b!
      have hm_ca : Dvd pi5m (c + a) := hm_bc_iff c a b (by rw [← h0]; apply ext <;> simp <;> omega) hmb
      have hma_n : ¬ Dvd pi5m a := fun h => by
        rcases hab with ⟨u, v, huv⟩; exact hnot1m (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_of_dvd_right hmb v))
      have hmc_n : ¬ Dvd pi5m c := fun h => by
        rcases hbc with ⟨u, v, huv⟩; exact hnot1m (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hmb u) (dvd_mul_of_dvd_right h v))
      have hm_bc_n : ¬ Dvd pi5m (b + c) := fun h => hmc_n (by
        have : c = (b + c) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h hmb)
      have hm_ab_n : ¬ Dvd pi5m (a + b) := fun h => hma_n (by
        have : a = (a + b) - b := by apply ext <;> simp <;> omega
        rw [this]; exact dvd_sub h hmb)
      have ⟨ta, hta⟩ : ∃ ta, b + c = pi5p ^ 4 * ta ^ 5 := by
        rcases abel_split_5 ha hbc hprod_bc with ⟨h, _, _⟩ | ⟨_, _, t, ht⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
        · exact absurd hp_bc h
        · exact ⟨t, ht⟩
        · exact absurd hp_bc h
        · exact absurd h hm_bc_n
      have ⟨tb, htb⟩ : ∃ tb, c + a = pi5m ^ 4 * tb ^ 5 := by
        rcases abel_split_5 hb hca hprod_ca with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, t, ht⟩ | ⟨h, _, _⟩
        · exact absurd hm_ca h
        · exact absurd h hp_ca_n
        · exact ⟨t, ht⟩
        · exact absurd h hp_ca_n
      have ⟨tc, htc⟩ : ∃ tc, a + b = tc ^ 5 := by
        rcases abel_split_5 hc hab hprod_ab with ⟨_, _, t, ht⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
        · exact ⟨t, ht⟩
        · exact absurd h hp_ab_n
        · exact absurd h hm_ab_n
        · exact absurd h hp_ab_n
      have hta_ne : ta ≠ 0 := fun h => by
        rw [h] at hta; have : b + c = 0 := by rw [hta]; decide
        rw [this, zero_mul] at hprod_bc
        exact pow_ne_zero (fun h' => ha (by rw [← neg_neg a, h', neg_zero'])) 5 hprod_bc.symm
      rcases rotate_to_Q1 hta_ne with ⟨u, hu1, hta_re, hta_im⟩
      have hu5 : u ^ 5 = u := by rcases unit_cases hu1 with rfl | rfl | rfl | rfl <;> rfl
      have hu_ne : u ≠ 0 := fun h0' => by rw [h0'] at hu1; exact absurd hu1 (by decide)
      let a' := u * a; let b' := u * b; let c' := u * c
      let ta' := u * ta; let tb' := u * tb; let tc' := u * tc
      have ha'_ne : a' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h => exact hu_ne h | inr h => exact ha h
      have hb'_ne : b' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h => exact hu_ne h | inr h => exact hb h
      have hc'_ne : c' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h => exact hu_ne h | inr h => exact hc h
      have hbc' : b' + c' = pi5p ^ 4 * ta' ^ 5 := by
        have : u * (b + c) = b' + c' := left_distrib u b c
        rw [← this, hta, ← mul_assoc, mul_comm u (pi5p ^ 4), mul_assoc, ← hu5, ← mul_pow]
      have hca' : c' + a' = pi5m ^ 4 * tb' ^ 5 := by
        have : u * (c + a) = c' + a' := left_distrib u c a
        rw [← this, htb, ← mul_assoc, mul_comm u (pi5m ^ 4), mul_assoc, ← hu5, ← mul_pow]
      have hab' : a' + b' = tc' ^ 5 := by
        have : u * (a + b) = a' + b' := left_distrib u a b
        rw [← this, htc, ← hu5, ← mul_pow]
      have h0' : a' ^ 5 + b' ^ 5 + c' ^ 5 = 0 := by
        have : a' ^ 5 + b' ^ 5 + c' ^ 5 = u ^ 5 * (a ^ 5 + b ^ 5 + c ^ 5) := by
          simp only [a', b', c', mul_pow, left_distrib]
        rw [this, h0, mul_zero]
      have hta'_bd : norm ta' ≤ 5 := Classical.byContradiction fun hgt => by
        have h6 : norm ta' ≥ 6 := by omega
        have hnm : norm (b + c) = 625 * norm ta' ^ 5 := by
          have h1 : norm (b' + c') = norm (b + c) := by
            have : b' + c' = u * (b + c) := (left_distrib u b c).symm
            rw [this, norm_mul_g, hu1, Nat.one_mul]
          rw [← h1, hbc', norm_mul_g, norm_pow_g, norm_pow_g]; rfl
        have h65 : 6 ^ 5 ≤ norm ta' ^ 5 := Nat.pow_le_pow_left h6 5
        omega
      have htb'_ne : tb' ≠ 0 := fun h => by
        rw [h] at hca'; have : c' + a' = 0 := by rw [hca']; decide
        have hca0 : c + a = 0 := by
          have : u * (c + a) = 0 := by rw [left_distrib]; exact this
          cases mul_eq_zero this with | inl h => exact (hu_ne h).elim | inr h => exact h
        rw [hca0, zero_mul] at hprod_ca
        exact pow_ne_zero (fun h' => hb (by rw [← neg_neg b, h', neg_zero'])) 5 hprod_ca.symm
      have htb'_bd : norm tb' ≤ 5 := Classical.byContradiction fun hgt => by
        have h6 : norm tb' ≥ 6 := by omega
        have hnm : norm (c + a) = 625 * norm tb' ^ 5 := by
          have h1 : norm (c' + a') = norm (c + a) := by
            have : c' + a' = u * (c + a) := (left_distrib u c a).symm
            rw [this, norm_mul_g, hu1, Nat.one_mul]
          rw [← h1, hca', norm_mul_g, norm_pow_g, norm_pow_g]; rfl
        have h65 : 6 ^ 5 ≤ norm tb' ^ 5 := Nat.pow_le_pow_left h6 5
        omega
      have htc'_ne : tc' ≠ 0 := fun h => by
        rw [h] at hab'; have : a' + b' = 0 := by rw [hab']; decide
        have hab0 : a + b = 0 := by
          have : u * (a + b) = 0 := by rw [left_distrib]; exact this
          cases mul_eq_zero this with | inl h => exact (hu_ne h).elim | inr h => exact h
        rw [hab0, zero_mul] at hprod_ab
        exact pow_ne_zero (fun h' => hc (by rw [← neg_neg c, h', neg_zero'])) 5 hprod_ab.symm
      have htc'_bd : norm tc' ≤ 20 := Classical.byContradiction fun hgt => by
        have h21 : norm tc' ≥ 21 := by omega
        have hnm : norm (a + b) = norm tc' ^ 5 := by
          have h1 : norm (a' + b') = norm (a + b) := by
            have : a' + b' = u * (a + b) := (left_distrib u a b).symm
            rw [this, norm_mul_g, hu1, Nat.one_mul]
          rw [← h1, hab', norm_pow_g]
        have h21_5 : 21 ^ 5 ≤ norm tc' ^ 5 := Nat.pow_le_pow_left h21 5
        omega
      have hsx_mem : pi5p ^ 4 * ta' ^ 5 ∈ ziPow5_5pQ1 := List.mem_map.mpr ⟨ta', mem_ziDisk5Q1 hta_re hta_im hta'_bd, rfl⟩
      have hsy_mem : pi5m ^ 4 * tb' ^ 5 ∈ ziPow5_5m := List.mem_map.mpr ⟨tb', mem_ziDisk5 htb'_ne htb'_bd, rfl⟩
      have hsz_mem : tc' ^ 5 ∈ ziPow5_20 := List.mem_map.mpr ⟨tc', mem_ziDisk20 htc'_ne htc'_bd, rfl⟩
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp zi_p5_case2_check _ hsx_mem) _ hsy_mem) _ hsz_mem
      unfold checkAbel5_Case2 at hchk; dsimp only at hchk
      rw [← hbc', ← hca', ← hab'] at hchk
      have htx_re : (c' + a').re + (a' + b').re - (b' + c').re = 2 * a'.re := by simp; omega
      have htx_im : (c' + a').im + (a' + b').im - (b' + c').im = 2 * a'.im := by simp; omega
      have hty_re : (a' + b').re + (b' + c').re - (c' + a').re = 2 * b'.re := by simp; omega
      have hty_im : (a' + b').im + (b' + c').im - (c' + a').im = 2 * b'.im := by simp; omega
      have htz_re : (b' + c').re + (c' + a').re - (a' + b').re = 2 * c'.re := by simp; omega
      have htz_im : (b' + c').im + (c' + a').im - (a' + b').im = 2 * c'.im := by simp; omega
      rw [htx_re, htx_im, hty_re, hty_im, htz_re, htz_im] at hchk
      have hpa' : (a'.re - 2 * a'.im) % 5 = 0 := (pi5p_dvd_iff a').mp (dvd_mul_of_dvd_right hpa u)
      have hmb' : (b'.re + 2 * b'.im) % 5 = 0 := (pi5m_dvd_iff b').mp (dvd_mul_of_dvd_right hmb u)
      have hm1 : (2 * a'.re) % 2 = 0 := by omega
      have hm2 : (2 * a'.im) % 2 = 0 := by omega
      have hm3 : (2 * a'.re - 2 * (2 * a'.im)) % 5 = 0 := by omega
      have hm4 : (2 * b'.re + 2 * (2 * b'.im)) % 5 = 0 := by omega
      have hdx : (⟨(2 * a'.re) / 2, (2 * a'.im) / 2⟩ : GaussInt) = a' := by apply ext <;> simp <;> omega
      have hdy : (⟨(2 * b'.re) / 2, (2 * b'.im) / 2⟩ : GaussInt) = b' := by apply ext <;> simp <;> omega
      have hdz : (⟨(2 * c'.re) / 2, (2 * c'.im) / 2⟩ : GaussInt) = c' := by apply ext <;> simp <;> omega
      simp only [hm1, hm2, hm3, hm4, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdx, hdy, hdz,
                 beq_false_of_ne ha'_ne, beq_false_of_ne hb'_ne, beq_false_of_ne hc'_ne,
                 Bool.or_self, Bool.false_eq_true, h0'] at hchk
      exact Bool.noConfusion hchk
  -- Now apply Sophie Germain mod 25 to (x, y, -z) and route all 9 (pi5p, pi5m) combinations to `kill_ordered`!
  let w : GaussInt := -z
  have hw : w ≠ 0 := fun h0 => hz (by rw [← neg_neg z]; change -w = 0; rw [h0, neg_zero'])
  have hbw : norm w < 913 * 913 := by rw [norm_neg]; exact hbz
  have hsym : x ^ 5 + y ^ 5 + w ^ 5 = 0 := by
    have : w ^ 5 = (-(z ^ 5) : GaussInt) := neg_pow_odd z 2
    rw [this, ← heq, add_neg_cancel]
  have hyw : IsCoprime y w := by rcases hyz with ⟨u, v, huv⟩; exact ⟨u, -v, by rw [mul_neg, neg_mul, neg_neg, huv]⟩
  have hwx : IsCoprime w x := by rcases hzx with ⟨u, v, huv⟩; exact ⟨-u, v, by rw [neg_mul, mul_neg, neg_neg, huv]⟩
  rcases sophie_germain_mod25 hsym with ⟨hp_any, hm_any⟩
  rcases hp_any with hpx | hpy | hpw <;> rcases hm_any with hmx | hmy | hmw
  · exact kill_ordered hx hy hw hxy hyw hwx hbx hby hbw hsym hpx (Or.inl hmx)
  · exact kill_ordered hx hy hw hxy hyw hwx hbx hby hbw hsym hpx (Or.inr hmy)
  · exact kill_ordered hx hw hy (isCoprime_symm hwx) (isCoprime_symm hyw) (isCoprime_symm hxy) hbx hbw hby
      (by rw [← hsym]; apply ext <;> simp <;> omega) hpx (Or.inr hmw)
  · exact kill_ordered hy hx hw (isCoprime_symm hxy) (isCoprime_symm hwx) (isCoprime_symm hyw) hby hbx hbw
      (by rw [← hsym]; apply ext <;> simp <;> omega) hpy (Or.inr hmx)
  · exact kill_ordered hy hw hx hyw hwx hxy hby hbw hbx
      (by rw [← hsym]; apply ext <;> simp <;> omega) hpy (Or.inl hmy)
  · exact kill_ordered hy hw hx hyw hwx hxy hby hbw hbx
      (by rw [← hsym]; apply ext <;> simp <;> omega) hpy (Or.inr hmw)
  · exact kill_ordered hw hx hy hwx hxy hyw hbw hbx hby
      (by rw [← hsym]; apply ext <;> simp <;> omega) hpw (Or.inr hmx)
  · exact kill_ordered hw hy hx (isCoprime_symm hyw) (isCoprime_symm hxy) (isCoprime_symm hwx) hbw hby hbx
      (by rw [← hsym]; apply ext <;> simp <;> omega) hpw (Or.inr hmy)
  · exact kill_ordered hw hx hy hwx hxy hyw hbw hbx hby
      (by rw [← hsym]; apply ext <;> simp <;> omega) hpw (Or.inl hmw)

end GaussInt

-- ============================================================================
-- PART 4: PURE-KERNEL ABEL TRIPLE CERTIFICATES FOR `SqrtNeg2` (`p=7`) & `Heegner7` (`p=11`)
-- ============================================================================

namespace SqrtNeg2

/-- Pure-kernel `decide` verification of all `42` Abel triples for `p = 7` in `Z[sqrt(-2)]`
    (`|x|, |y|, |z| < 125`, `max |S| < 250`, `a^7` with `norm a ≤ 4`, `b^7, c^7` with `norm ≤ 4`). -/
def z2Disk4 : List SqrtNeg2 :=
  [⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨-2, 0⟩]

def z2Disk4Pos : List SqrtNeg2 :=
  [⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩]

def checkZ2Abel7 (sx sy sz : SqrtNeg2) : Bool :=
  let tx_re := sy.re + sz.re - sx.re
  let tx_im := sy.im + sz.im - sx.im
  if tx_re % 2 == 0 && tx_im % 2 == 0 then
    let x : SqrtNeg2 := ⟨tx_re / 2, tx_im / 2⟩
    let y : SqrtNeg2 := ⟨(sz.re + sx.re - sy.re) / 2, (sz.im + sx.im - sy.im) / 2⟩
    let z : SqrtNeg2 := ⟨(sx.re + sy.re - sz.re) / 2, (sx.im + sy.im - sz.im) / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 7 + y ^ 7 + z ^ 7 != 0)
  else true

theorem z2_p7_abel_check :
    let p7pos := z2Disk4Pos.map (fun t => t ^ 7)
    let p7all := z2Disk4.map (fun t => t ^ 7)
    p7pos.all (fun sx => p7all.all (fun sy => p7all.all (fun sz => checkZ2Abel7 sx sy sz))) = true := by
  decide

end SqrtNeg2

namespace Heegner7

/-- Pure-kernel `decide` verification of all Abel triples for `p = 11` in `O_{Q(sqrt(-7))}`
    (`|x|, |y|, |z| < 25`, `max |S| < 50`, `norm t ≤ 2` => ONLY 6 elements `±1, ±w, ±(1-w)`!). -/
def h7Disk2 : List Heegner7 :=
  [⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩]

def h7Disk2Pos : List Heegner7 :=
  [⟨1, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩]

def checkH7Abel11 (sx sy sz : Heegner7) : Bool :=
  let tx_a := sy.a + sz.a - sx.a
  let tx_b := sy.b + sz.b - sx.b
  if tx_a % 2 == 0 && tx_b % 2 == 0 then
    let x : Heegner7 := ⟨tx_a / 2, tx_b / 2⟩
    let y : Heegner7 := ⟨(sz.a + sx.a - sy.a) / 2, (sz.b + sx.b - sy.b) / 2⟩
    let z : Heegner7 := ⟨(sx.a + sy.a - sz.a) / 2, (sx.b + sy.b - sz.b) / 2⟩
    if x == 0 || y == 0 || z == 0 then true
    else (x ^ 11 + y ^ 11 + z ^ 11 != 0)
  else true

theorem h7_p11_abel_check :
    let p11pos := h7Disk2Pos.map (fun t => t ^ 11)
    let p11all := h7Disk2.map (fun t => t ^ 11)
    p11pos.all (fun sx => p11all.all (fun sy => p11all.all (fun sz => checkH7Abel11 sx sy sz))) = true := by
  decide

end Heegner7

end GaussianFLT
