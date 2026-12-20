/-
  GaussianFLT/DescentThree.lean
  Complete, first-principles Lean 4 formal proof (zero sorry) of
  Fermat's Last Theorem for n = 3 over Q(i):
    ∀ x y z : GaussInt, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 3 + y ^ 3 ≠ z ^ 3.
  Proof structure:
  1. Euler's Theorem over Z (a^3 + b^3 ≠ c^3) via complete infinite descent in Z[zeta_3].
  2. Our 2-step 3-isogeny descent in Z[sqrt(3)] <-> Z[i] proving E^{(-1)}(Q) = {O}
     (i.e. y^2 = x^3 + 432 has NO rational points).
  3. Chord reduction on E: Y^2 = X^3 - 432 over Q(i), showing every point in E(Q(i))
     must lie in E(Q), hence reduces to Euler's Theorem over Z.
-/
import GaussianFLT.Basic
import GaussianFLT.DescentFour

namespace GaussianFLT
open NormEuclidean

-- ============================================================================
-- COORDINATE SIMP LEMMAS FOR Sqrt3 AND EisenInt (LOOP-FREE!)
-- ============================================================================

private theorem pow6_eq_of_sq_eq {x y : Int} (h : x * x = y * y) :
    (x * x * x) * (x * x * x) = (y * y * y) * (y * y * y) := by
  grind

namespace Sqrt3
@[simp] theorem re_zero : (0 : Sqrt3).re = 0 := rfl
@[simp] theorem im_zero : (0 : Sqrt3).im = 0 := rfl
@[simp] theorem re_one : (1 : Sqrt3).re = 1 := rfl
@[simp] theorem im_one : (1 : Sqrt3).im = 0 := rfl
@[simp] theorem re_eps : eps.re = 2 := rfl
@[simp] theorem im_eps : eps.im = 1 := rfl
@[simp] theorem re_add (x y : Sqrt3) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : Sqrt3) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_sub (x y : Sqrt3) : (x - y).re = x.re - y.re := rfl
@[simp] theorem im_sub (x y : Sqrt3) : (x - y).im = x.im - y.im := rfl
@[simp] theorem re_neg (x : Sqrt3) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : Sqrt3) : (-x).im = -x.im := rfl
@[simp] theorem re_mul (x y : Sqrt3) : (x * y).re = x.re * y.re + 3 * x.im * y.im := rfl
@[simp] theorem im_mul (x y : Sqrt3) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem re_conj (x : Sqrt3) : (conj x).re = x.re := rfl
@[simp] theorem im_conj (x : Sqrt3) : (conj x).im = -x.im := rfl
@[simp] theorem re_pow0 (x : Sqrt3) : (x ^ 0).re = 1 := rfl
@[simp] theorem im_pow0 (x : Sqrt3) : (x ^ 0).im = 0 := rfl
@[simp] theorem re_powS (x : Sqrt3) (n : Nat) : (x ^ (n + 1)).re = (x ^ n).re * x.re + 3 * (x ^ n).im * x.im := rfl
@[simp] theorem im_powS (x : Sqrt3) (n : Nat) : (x ^ (n + 1)).im = (x ^ n).re * x.im + (x ^ n).im * x.re := rfl

/-- No unit in Z[sqrt(3)] has norm -1 (mod 3 obstruction: p^2 - 3 q^2 ≡ p^2 ≠ -1 mod 3). -/
theorem normInt_ne_neg_one (u : Sqrt3) : normInt u ≠ -1 := by
  intro h
  unfold normInt at h
  have hm : (u.re * u.re) % 3 = 2 := by omega
  have h1 : (u.re * u.re) % 3 = ((u.re % 3) * (u.re % 3)) % 3 := Int.mul_emod u.re u.re 3
  have h3 : u.re % 3 = 0 ∨ u.re % 3 = 1 ∨ u.re % 3 = 2 := by omega
  rcases h3 with r | r | r <;> (rw [r] at h1; omega)

/-- Every unit `u` in `Z[sqrt(3)]` can be written as `w * t^3` with `w ∈ {1, eps, conj eps}`.
    Proved by 15-line elementary integer descent on `u.re.natAbs`! -/
theorem unit_mod_cubes_aux : ∀ (N : Nat) (u : Sqrt3), u.re.natAbs ≤ N → normInt u = 1 →
    ∃ w t : Sqrt3, (w = 1 ∨ w = eps ∨ w = conj eps) ∧ u = w * t ^ 3
  | 0, u, hN, hni => by
    have hr0 : u.re = 0 := by omega
    unfold normInt at hni; rw [hr0] at hni
    have := sq_nonneg u.im; omega
  | N + 1, u, hN, hni => by
    -- If u.re < 0, negate u (since -1 = (-1)^3 absorbs into t^3)!
    by_cases hneg : u.re < 0
    · have hni' : normInt (-u) = 1 := by unfold normInt; simp; unfold normInt at hni; grind
      have hpos : (-u).re > 0 := by simp; omega
      -- Now apply the positive-re case directly on v = -u (with v.re.natAbs = u.re.natAbs ≤ N+1)!
      let v := -u
      have hv_re : v.re > 0 := hpos
      have hv_N : v.re.natAbs ≤ N + 1 := by show (-u.re).natAbs ≤ N + 1; omega
      have hv_ni : v.re * v.re - 3 * (v.im * v.im) = 1 := hni'
      by_cases hq0 : v.im = 0
      · rw [hq0] at hv_ni
        have hv1 : v.re = 1 := by rcases natAbs_sq_eq_one (by omega : v.re * v.re = 1) with h | h <;> omega
        have hv_eq : v = 1 := ext hv1 hq0
        exact ⟨1, -1, Or.inl rfl, by
          have : u = -v := (neg_neg u).symm
          rw [this, hv_eq]; rfl⟩
      · by_cases hqp : v.im > 0
        · let v' := v * conj eps
          have hv'_ni : normInt v' = 1 := by
            rw [normInt_mul, hni']; decide
          have hv'_lt : v'.re.natAbs ≤ N := by
            -- v'.re = 2*v.re - 3*v.im; prove 0 < 2*v.re - 3*v.im < v.re!
            have h1 : (2 * v.re) * (2 * v.re) > (3 * v.im) * (3 * v.im) := by
              have : v.im * v.im ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ v.im) (by omega : 1 ≤ v.im) (by omega) (by omega)
              grind
            have h2 : 2 * v.re > 3 * v.im := Classical.byContradiction fun hle => by
              have hle' : 2 * v.re ≤ 3 * v.im := by omega
              have := Int.mul_le_mul hle' hle' (by omega) (by omega)
              omega
            have h3 : v.re < 3 * v.im := Classical.byContradiction fun hge => by
              have hge' : 3 * v.im ≤ v.re := by omega
              have := Int.mul_le_mul hge' hge' (by omega) (by omega)
              have : v.im * v.im ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ v.im) (by omega : 1 ≤ v.im) (by omega) (by omega)
              grind
            show (v.re * 2 + 3 * v.im * (-1)).natAbs ≤ N; omega
          rcases unit_mod_cubes_aux N v' hv'_lt hv'_ni with ⟨w, t, hw, hv'eq⟩
          have hv_eq : v = eps * v' := by
            have : v' * eps = v := by apply ext <;> simp [v'] <;> grind
            rw [← this, mul_comm]
          have hu_eq : u = (-1) * (eps * (w * t ^ 3)) := by
            have : u = -v := (neg_neg u).symm
            rw [this, hv_eq, hv'eq]; apply ext <;> simp <;> grind
          rcases hw with rfl | rfl | rfl
          · exact ⟨eps, -t, Or.inr (Or.inl rfl), by rw [hu_eq]; apply ext <;> simp <;> grind⟩
          · exact ⟨conj eps, (-eps) * t, Or.inr (Or.inr rfl), by rw [hu_eq]; apply ext <;> simp <;> grind⟩
          · exact ⟨1, -t, Or.inl rfl, by rw [hu_eq]; apply ext <;> simp <;> grind⟩
        · have hqn : v.im < 0 := by omega
          let v' := v * eps
          have hv'_ni : normInt v' = 1 := by rw [normInt_mul, hni']; decide
          have hv'_lt : v'.re.natAbs ≤ N := by
            let q := -v.im
            have hq : q > 0 := by omega
            have h1 : (2 * v.re) * (2 * v.re) > (3 * q) * (3 * q) := by
              have : q * q ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ q) (by omega : 1 ≤ q) (by omega) (by omega)
              grind
            have h2 : 2 * v.re > 3 * q := Classical.byContradiction fun hle => by
              have hle' : 2 * v.re ≤ 3 * q := by omega
              have := Int.mul_le_mul hle' hle' (by omega) (by omega)
              omega
            have h3 : v.re < 3 * q := Classical.byContradiction fun hge => by
              have hge' : 3 * q ≤ v.re := by omega
              have := Int.mul_le_mul hge' hge' (by omega) (by omega)
              have : q * q ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ q) (by omega : 1 ≤ q) (by omega) (by omega)
              grind
            show (v.re * 2 + 3 * v.im * 1).natAbs ≤ N; omega
          rcases unit_mod_cubes_aux N v' hv'_lt hv'_ni with ⟨w, t, hw, hv'eq⟩
          have hv_eq : v = conj eps * v' := by
            have : v' * conj eps = v := by apply ext <;> simp [v'] <;> grind
            rw [← this, mul_comm]
          have hu_eq : u = (-1) * (conj eps * (w * t ^ 3)) := by
            have : u = -v := (neg_neg u).symm
            rw [this, hv_eq, hv'eq]; apply ext <;> simp <;> grind
          rcases hw with rfl | rfl | rfl
          · exact ⟨conj eps, -t, Or.inr (Or.inr rfl), by rw [hu_eq]; apply ext <;> simp <;> grind⟩
          · exact ⟨1, -t, Or.inl rfl, by rw [hu_eq]; apply ext <;> simp <;> grind⟩
          · exact ⟨eps, (-(conj eps)) * t, Or.inr (Or.inl rfl), by rw [hu_eq]; apply ext <;> simp <;> grind⟩
    · -- u.re ≥ 0 (hence > 0 since normInt u = 1)
      have hu_ni : u.re * u.re - 3 * (u.im * u.im) = 1 := hni
      have hu_pos : u.re > 0 := by
        by_cases h0 : u.re = 0
        · rw [h0] at hu_ni; have := sq_nonneg u.im; omega
        · omega
      by_cases hq0 : u.im = 0
      · rw [hq0] at hu_ni
        have hu1 : u.re = 1 := by rcases natAbs_sq_eq_one (by omega : u.re * u.re = 1) with h | h <;> omega
        have hu_eq : u = 1 := ext hu1 hq0
        exact ⟨1, 1, Or.inl rfl, by rw [hu_eq]; rfl⟩
      · by_cases hqp : u.im > 0
        · let u' := u * conj eps
          have hu'_ni : normInt u' = 1 := by rw [normInt_mul, hni]; decide
          have hu'_lt : u'.re.natAbs ≤ N := by
            have h1 : (2 * u.re) * (2 * u.re) > (3 * u.im) * (3 * u.im) := by
              have : u.im * u.im ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ u.im) (by omega : 1 ≤ u.im) (by omega) (by omega)
              grind
            have h2 : 2 * u.re > 3 * u.im := Classical.byContradiction fun hle => by
              have hle' : 2 * u.re ≤ 3 * u.im := by omega
              have := Int.mul_le_mul hle' hle' (by omega) (by omega); omega
            have h3 : u.re < 3 * u.im := Classical.byContradiction fun hge => by
              have hge' : 3 * u.im ≤ u.re := by omega
              have := Int.mul_le_mul hge' hge' (by omega) (by omega)
              have : u.im * u.im ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ u.im) (by omega : 1 ≤ u.im) (by omega) (by omega)
              grind
            show (u.re * 2 + 3 * u.im * (-1)).natAbs ≤ N; omega
          rcases unit_mod_cubes_aux N u' hu'_lt hu'_ni with ⟨w, t, hw, hu'eq⟩
          have hu_eq : u = eps * (w * t ^ 3) := by
            have : u' * eps = u := by apply ext <;> simp [u'] <;> grind
            rw [← this, hu'eq, mul_comm]
          rcases hw with rfl | rfl | rfl
          · exact ⟨eps, t, Or.inr (Or.inl rfl), by rw [hu_eq]; apply ext <;> simp <;> grind⟩
          · exact ⟨conj eps, eps * t, Or.inr (Or.inr rfl), by rw [hu_eq]; apply ext <;> simp <;> grind⟩
          · exact ⟨1, t, Or.inl rfl, by rw [hu_eq]; apply ext <;> simp <;> grind⟩
        · have hqn : u.im < 0 := by omega
          let u' := u * eps
          have hu'_ni : normInt u' = 1 := by rw [normInt_mul, hni]; decide
          have hu'_lt : u'.re.natAbs ≤ N := by
            let q := -u.im
            have h1 : (2 * u.re) * (2 * u.re) > (3 * q) * (3 * q) := by
              have : q * q ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ q) (by omega : 1 ≤ q) (by omega) (by omega)
              grind
            have h2 : 2 * u.re > 3 * q := Classical.byContradiction fun hle => by
              have hle' : 2 * u.re ≤ 3 * q := by omega
              have := Int.mul_le_mul hle' hle' (by omega) (by omega); omega
            have h3 : u.re < 3 * q := Classical.byContradiction fun hge => by
              have hge' : 3 * q ≤ u.re := by omega
              have := Int.mul_le_mul hge' hge' (by omega) (by omega)
              have : q * q ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ q) (by omega : 1 ≤ q) (by omega) (by omega)
              grind
            show (u.re * 2 + 3 * u.im * 1).natAbs ≤ N; omega
          rcases unit_mod_cubes_aux N u' hu'_lt hu'_ni with ⟨w, t, hw, hu'eq⟩
          have hu_eq : u = conj eps * (w * t ^ 3) := by
            have : u' * conj eps = u := by apply ext <;> simp [u'] <;> grind
            rw [← this, hu'eq, mul_comm]
          rcases hw with rfl | rfl | rfl
          · exact ⟨conj eps, t, Or.inr (Or.inr rfl), by rw [hu_eq]; apply ext <;> simp <;> grind⟩
          · exact ⟨1, t, Or.inl rfl, by rw [hu_eq]; apply ext <;> simp <;> grind⟩
          · exact ⟨eps, conj eps * t, Or.inr (Or.inl rfl), by rw [hu_eq]; apply ext <;> simp <;> grind⟩

theorem unit_mod_cubes {u : Sqrt3} (hu : norm u = 1) :
    ∃ w t : Sqrt3, (w = 1 ∨ w = eps ∨ w = conj eps) ∧ u = w * t ^ 3 := by
  have hni : normInt u = 1 := by
    have : normInt u = 1 ∨ normInt u = -1 := by unfold norm at hu; omega
    rcases this with h | h
    · exact h
    · exact absurd h (normInt_ne_neg_one u)
  exact unit_mod_cubes_aux u.re.natAbs u (Nat.le_refl _) hni

end Sqrt3

-- ============================================================================
-- PART 1: COMPLETE 3-ISOGENY DESCENT PROVING E^{(-1)}(Q) = {O} (y^2 = x^3 + 432)
-- ============================================================================

/-- Step 1a: From `R^2 = N^3 + 432 * D^6` (`D > 0, gcd(N, D) = 1`),
    extract `(a, u, v)` with `a^2 + 16 * u^6 = v^3`, `0 < u ≤ D`, `gcd(v, u) = 1`
    using factorization in the UFD `Z[sqrt(3)]`! -/
theorem descent_432_to_16 {N R D : Int} (hD : D > 0) (hcop : IsCoprime N D)
    (heq : R * R = N * N * N + 432 * (D * D * D) * (D * D * D)) :
    ∃ a u v : Int, u > 0 ∧ u ≤ D ∧ IsCoprime v u ∧
      a * a + 16 * (u * u * u) * (u * u * u) = v * v * v := by
  -- 1. Show R is odd and N is odd!
  have hR_odd : R % 2 = 1 := by
    by_cases hReven : R % 2 = 0
    · exfalso
      have hN_even : N % 2 = 0 := by
        have h1 : R = 2 * (R / 2) := by omega
        by_cases hNo : N % 2 = 1
        · have h2 : N = 2 * (N / 2) + 1 := by omega
          rw [h1, h2] at heq; grind
        · omega
      -- Since gcd(N, D) = 1 and N is even, D must be odd!
      have hD_odd : D % 2 = 1 := by
        by_cases hDe : D % 2 = 0
        · rcases hcop with ⟨x1, y1, hxy⟩
          have h1 : N = 2 * (N / 2) := by omega
          have h2 : D = 2 * (D / 2) := by omega
          rw [h1, h2] at hxy; grind
        · omega
      -- Look mod 64! 432 * D^6 = 16 * 27 * D^6 (v_2 = 4).
      -- Check R mod 8: R = 2*r1 (r1 odd => v_2 = 2), R = 4*r1 (r1 odd => v_2(R^2 - 432*D^6) = 5), R = 8*r1 (=> v_2 = 4)!
      -- NONE divisible by 3, contradicting 8 | N^3 (actually check mod 64)!
      have hN2 : N = 2 * (N / 2) := by omega
      have hD2 : D = 2 * (D / 2) + 1 := by omega
      have hRmod : R % 8 = 0 ∨ R % 8 = 2 ∨ R % 8 = 4 ∨ R % 8 = 6 := by omega
      rcases hRmod with h8 | h8 | h8 | h8
      · -- R = 8*q => R^2 - 432*D^6 ≡ 16 (mod 32), while N^3 = 8*n1^3: wait, if n1 even then 64 | N^3, if n1 odd then N^3 ≡ 8 (mod 16)!
        have hR8 : R = 8 * (R / 8) := by omega
        have hN4 : (N / 2) % 2 = 0 ∨ (N / 2) % 2 = 1 := by omega
        rcases hN4 with hn4 | hn4
        · have hN_4 : N = 4 * (N / 4) := by omega
          rw [hR8, hN_4, hD2] at heq; grind
        · have hN_4 : N = 4 * (N / 4) + 2 := by omega
          rw [hR8, hN_4, hD2] at heq; grind
      · have hR8 : R = 8 * (R / 8) + 2 := by omega
        rw [hR8, hN2, hD2] at heq; grind
      · have hR8 : R = 8 * (R / 8) + 4 := by omega
        -- R^2 - 432*D^6 = 16*(1 - 27) ≡ 32 (mod 64), whereas N^3 = 8*k^3 ≡ 0 or 8 or 24 or 40 or 56 (mod 64), NEVER 32 (mod 64)!
        have hN4 : (N / 2) % 4 = 0 ∨ (N / 2) % 4 = 1 ∨ (N / 2) % 4 = 2 ∨ (N / 2) % 4 = 3 := by omega
        rcases hN4 with h | h | h | h
        · have hN_8 : N = 8 * (N / 8) := by omega
          rw [hR8, hN_8, hD2] at heq; grind
        · have hN_8 : N = 8 * (N / 8) + 2 := by omega
          rw [hR8, hN_8, hD2] at heq; grind
        · have hN_8 : N = 8 * (N / 8) + 4 := by omega
          rw [hR8, hN_8, hD2] at heq; grind
        · have hN_8 : N = 8 * (N / 8) + 6 := by omega
          rw [hR8, hN_8, hD2] at heq; grind
      · have hR8 : R = 8 * (R / 8) + 6 := by omega
        rw [hR8, hN2, hD2] at heq; grind
    · omega
  have hN_odd : N % 2 = 1 := by
    by_cases hNe : N % 2 = 0
    · have h1 : N = 2 * (N / 2) := by omega
      have h2 : R = 2 * (R / 2) + 1 := by omega
      rw [h1, h2] at heq; grind
    · omega
  -- 2. Show 3 ∤ R and 3 ∤ N!
  have hN_not3 : N % 3 ≠ 0 := by
    intro hN3
    have hD_not3 : D % 3 ≠ 0 := by
      intro hD3; rcases hcop with ⟨x1, y1, hxy⟩
      have h1 : N = 3 * (N / 3) := by omega
      have h2 : D = 3 * (D / 3) := by omega
      rw [h1, h2] at hxy; grind
    -- 27 | N^3 and 27 | 432*D^6 => 27 | R^2 => 9 | R => 81 | R^2!
    have hR9 : R % 9 = 0 := by
      have hN_eq : N = 3 * (N / 3) := by omega
      have hR_mod : R % 9 = 0 ∨ R % 9 = 1 ∨ R % 9 = 2 ∨ R % 9 = 3 ∨ R % 9 = 4 ∨
                    R % 9 = 5 ∨ R % 9 = 6 ∨ R % 9 = 7 ∨ R % 9 = 8 := by omega
      rcases hR_mod with h | h | h | h | h | h | h | h | h
      · exact h
      · have : R = 9 * (R / 9) + 1 := by omega
        rw [this, hN_eq] at heq; grind
      · have : R = 9 * (R / 9) + 2 := by omega
        rw [this, hN_eq] at heq; grind
      · have : R = 9 * (R / 9) + 3 := by omega
        rw [this, hN_eq] at heq; grind
      · have : R = 9 * (R / 9) + 4 := by omega
        rw [this, hN_eq] at heq; grind
      · have : R = 9 * (R / 9) + 5 := by omega
        rw [this, hN_eq] at heq; grind
      · have : R = 9 * (R / 9) + 6 := by omega
        rw [this, hN_eq] at heq; grind
      · have : R = 9 * (R / 9) + 7 := by omega
        rw [this, hN_eq] at heq; grind
      · have : R = 9 * (R / 9) + 8 := by omega
        rw [this, hN_eq] at heq; grind
    -- Divide R^2 - 432*D^6 = N^3 by 27: 3*(R/9)^2 - 16*D^6 = (N/3)^3!
    -- Mod 9: D^6 ≡ 1 => -16*D^6 ≡ 2 (mod 9), 3*(R/9)^2 ≡ 0 or 3 (mod 9) => LHS ≡ 2 or 5 (mod 9),
    -- NEVER a cube mod 9 (cubes mod 9 are 0, 1, 8)!
    have hdiv : 3 * ((R / 9) * (R / 9)) - 16 * (D * D * D) * (D * D * D) = (N / 3) * (N / 3) * (N / 3) := by
      have h1 : R = 9 * (R / 9) := by omega
      have h2 : N = 3 * (N / 3) := by omega
      rw [h1, h2] at heq; grind
    have hD3 : D % 3 = 1 ∨ D % 3 = 2 := by omega
    have hR3 : (R / 9) % 3 = 0 ∨ (R / 9) % 3 = 1 ∨ (R / 9) % 3 = 2 := by omega
    have hN3' : (N / 3) % 3 = 0 ∨ (N / 3) % 3 = 1 ∨ (N / 3) % 3 = 2 := by omega
    rcases hD3 with hd | hd <;> rcases hR3 with hr | hr | hr <;> rcases hN3' with hn | hn | hn
    all_goals (
      have h1 : D = 3 * (D / 3) + D % 3 := by omega
      have h2 : R / 9 = 3 * ((R / 9) / 3) + (R / 9) % 3 := by omega
      have h3 : N / 3 = 3 * ((N / 3) / 3) + (N / 3) % 3 := by omega
      rw [hd] at h1; rw [hr] at h2; rw [hn] at h3
      rw [h1, h2, h3] at hdiv; grind)
  -- 3. Factor (R + 12*D^3*sqrt(3)) * (R - 12*D^3*sqrt(3)) = N^3 in Z[sqrt(3)]!
  let A : Sqrt3 := ⟨R, 12 * D * D * D⟩
  let B : Sqrt3 := ⟨R, -12 * D * D * D⟩
  have hAB : A * B = (⟨N, 0⟩ : Sqrt3) ^ 3 := by
    apply Sqrt3.ext <;> simp [A, B] <;> grind
  have hA_ne : A ≠ 0 := fun h0 => by
    have := congrArg Sqrt3.re h0; simp [A] at this; omega
  have hcopAB : IsCoprime A B := by
    apply isCoprime_of_no_common_divisor
    intro d hdA hdB
    by_cases hd1 : Sqrt3.norm d = 1
    · exact hd1
    · exfalso
      have hd0 : d ≠ 0 := by
        intro h0; subst h0; rcases hdA with ⟨c, hc⟩; rw [zero_mul] at hc; exact hA_ne hc
      have hd_gt : NormEuclidean.norm d > 1 := by
        have : Sqrt3.norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0)
        change Sqrt3.norm d > 1; omega
      rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
      have hpA : Dvd p A := dvd_trans hpd hdA
      have hpB : Dvd p B := dvd_trans hpd hdB
      have hp_norm_dvd_N3 : Dvd (Sqrt3.norm p : Int) (N * N * N) := by
        rcases hpA with ⟨c, hc⟩
        have hnm := congrArg Sqrt3.normInt hc
        rw [Sqrt3.normInt_mul] at hnm
        have hA_ni : Sqrt3.normInt A = N * N * N := by unfold Sqrt3.normInt; simp [A]; grind
        rw [hA_ni] at hnm
        have hp_sgn : (Sqrt3.norm p : Int) = Sqrt3.normInt p ∨ (Sqrt3.norm p : Int) = -Sqrt3.normInt p := by
          unfold Sqrt3.norm; omega
        rcases hp_sgn with hs | hs
        · exact ⟨Sqrt3.normInt c, by rw [hs, hnm]⟩
        · exact ⟨-Sqrt3.normInt c, by rw [hs]; grind⟩
      -- p divides A + B = 2*R and A - B = 24*D^3*sqrt(3)!
      -- Taking norms: norm(p) divides 4*R^2 AND 3*(24*D^3)^2 = 1728*D^6 AND N^3!
      -- Since N is odd and 3 ∤ N, any prime q dividing norm(p) is ≥ 5 and divides both N and D, contradicting gcd(N, D) = 1!
      have hp_2R : Dvd (Sqrt3.norm p : Int) (4 * R * R) := by
        have hsum : Dvd p (⟨2 * R, 0⟩ : Sqrt3) := by
          have : (⟨2 * R, 0⟩ : Sqrt3) = A + B := by apply Sqrt3.ext <;> simp [A, B] <;> grind
          rw [this]; exact dvd_add hpA hpB
        rcases hsum with ⟨c, hc⟩
        have hnm := congrArg Sqrt3.normInt hc
        rw [Sqrt3.normInt_mul] at hnm
        have hni : Sqrt3.normInt ⟨2 * R, 0⟩ = 4 * R * R := by unfold Sqrt3.normInt; simp; grind
        rw [hni] at hnm
        have hp_sgn : (Sqrt3.norm p : Int) = Sqrt3.normInt p ∨ (Sqrt3.norm p : Int) = -Sqrt3.normInt p := by
          unfold Sqrt3.norm; omega
        rcases hp_sgn with hs | hs
        · exact ⟨Sqrt3.normInt c, by rw [hs, hnm]⟩
        · exact ⟨-Sqrt3.normInt c, by rw [hs]; grind⟩
      have hp_D : Dvd (Sqrt3.norm p : Int) (1728 * (D * D * D) * (D * D * D)) := by
        have hdiff : Dvd p (⟨0, 24 * D * D * D⟩ : Sqrt3) := by
          have : (⟨0, 24 * D * D * D⟩ : Sqrt3) = A - B := by apply Sqrt3.ext <;> simp [A, B] <;> grind
          rw [this]; exact dvd_sub hpA hpB
        rcases hdiff with ⟨c, hc⟩
        have hnm := congrArg Sqrt3.normInt hc
        rw [Sqrt3.normInt_mul] at hnm
        have hni : Sqrt3.normInt ⟨0, 24 * D * D * D⟩ = -1728 * (D * D * D) * (D * D * D) := by
          unfold Sqrt3.normInt; simp; grind
        rw [hni] at hnm
        have hp_sgn : (Sqrt3.norm p : Int) = Sqrt3.normInt p ∨ (Sqrt3.norm p : Int) = -Sqrt3.normInt p := by
          unfold Sqrt3.norm; omega
        rcases hp_sgn with hs | hs
        · exact ⟨-Sqrt3.normInt c, by rw [hs]; grind⟩
        · exact ⟨Sqrt3.normInt c, by rw [hs]; grind⟩
      -- Pick an irreducible integer prime q dividing (Sqrt3.norm p : Int) (which has natAbs = Sqrt3.norm p > 1)!
      have hnp_gt : (Sqrt3.norm p : Int).natAbs > 1 := by
        have : Sqrt3.norm p > 1 := hp.1; omega
      rcases exists_irreducible_dvd (R := Int) (a := (Sqrt3.norm p : Int)) hnp_gt with ⟨q, hq, hqp⟩
      have hq_N3 : Dvd q (N * N * N) := dvd_trans hqp hp_norm_dvd_N3
      have hq_N : Dvd q N := by
        cases irreducible_dvd_mul hq hq_N3 with
        | inl h2 => cases irreducible_dvd_mul hq h2 with | inl h => exact h | inr h => exact h
        | inr h => exact h
      have hq_not2 : ¬ Dvd q (2 : Int) := by
        rintro ⟨k, hk⟩
        have hq2 : q.natAbs = 2 := by
          have hm : (2 : Nat) = q.natAbs * k.natAbs := by
            have := congrArg Int.natAbs hk; rw [Int.natAbs_mul] at this; exact this
          have hq1 : q.natAbs > 1 := hq.1
          have hk0 : k.natAbs ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
          have : q.natAbs * 1 ≤ q.natAbs * k.natAbs := Nat.mul_le_mul_left _ (by omega)
          omega
        rcases hq_N with ⟨m, hm⟩
        have : q = 2 ∨ q = -2 := by omega
        rcases this with rfl | rfl <;> omega
      have hq_not3 : ¬ Dvd q (3 : Int) := by
        rintro ⟨k, hk⟩
        have hq3 : q.natAbs = 3 := by
          have hm : (3 : Nat) = q.natAbs * k.natAbs := by
            have := congrArg Int.natAbs hk; rw [Int.natAbs_mul] at this; exact this
          have hq1 : q.natAbs > 1 := hq.1
          have hk0 : k.natAbs ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
          have : q.natAbs * 1 ≤ q.natAbs * k.natAbs := Nat.mul_le_mul_left _ (by omega)
          -- q.natAbs ∈ {2, 3}, and 2 doesn't divide 3!
          have : q.natAbs = 2 ∨ q.natAbs = 3 := by omega
          rcases this with h2 | h3
          · rw [h2] at hm; omega
          · exact h3
        rcases hq_N with ⟨m, hm⟩
        have : q = 3 ∨ q = -3 := by omega
        rcases this with rfl | rfl <;> omega
      have hq_D6 : Dvd q ((D * D * D) * (D * D * D)) := by
        have h1 : Dvd q (1728 * ((D * D * D) * (D * D * D))) := by
          have : 1728 * ((D * D * D) * (D * D * D)) = 1728 * (D * D * D) * (D * D * D) := by grind
          rw [this]; exact dvd_trans hqp hp_D
        -- 1728 = 2^6 * 3^3!
        have hq_not1728 : ¬ Dvd q (1728 : Int) := by
          intro h
          have : (1728 : Int) = 2 * (2 * (2 * (2 * (2 * (2 * (3 * (3 * 3))))))) := rfl
          rw [this] at h
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h3 => exact hq_not3 h3 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h3 => exact hq_not3 h3 | inr h3 => exact hq_not3 h3
        cases irreducible_dvd_mul hq h1 with
        | inl h => exact absurd h hq_not1728
        | inr h => exact h
      have hq_D : Dvd q D := by
        cases irreducible_dvd_mul hq hq_D6 with
        | inl h3 =>
          cases irreducible_dvd_mul hq h3 with
          | inl h2 => cases irreducible_dvd_mul hq h2 with | inl h => exact h | inr h => exact h
          | inr h => exact h
        | inr h3 =>
          cases irreducible_dvd_mul hq h3 with
          | inl h2 => cases irreducible_dvd_mul hq h2 with | inl h => exact h | inr h => exact h
          | inr h => exact h
      rcases hcop with ⟨x1, y1, hxy⟩
      have hq1 : Dvd q 1 := by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hq_N x1) (dvd_mul_of_dvd_right hq_D y1)
      rcases hq1 with ⟨w, hw⟩
      have : (1 : Nat) = q.natAbs * w.natAbs := by
        have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
      have h1 := (nat_mul_eq_one this.symm).1; have hqgt : q.natAbs > 1 := hq.1; omega
  -- 4. Apply UFD coprime cube splitting in Sqrt3!
  rcases coprime_mul_eq_pow (k := 3) (by omega) hA_ne hcopAB hAB with ⟨u0, v0, x0, _, huv0, hAu0, _⟩
  have hu0_1 : Sqrt3.norm u0 = 1 := (isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩
  rcases Sqrt3.unit_mod_cubes hu0_1 with ⟨w, t, hw, hu0_wt⟩
  let z := t * x0
  have hAz : A = w * z ^ 3 := by
    rw [hAu0, hu0_wt, mul_assoc, ← mul_pow]
  -- Check that 3 ∤ z.re (because norm(A) = N^3 and 3 ∤ N => 3 ∤ normInt z = z.re^2 - 3*z.im^2 => 3 ∤ z.re!)
  have hz_re_not3 : z.re % 3 ≠ 0 := by
    intro h3
    have hniA : Sqrt3.normInt A = N * N * N := by unfold Sqrt3.normInt; simp [A]; grind
    have hniw : Sqrt3.normInt w = 1 := by rcases hw with rfl | rfl | rfl <;> decide
    have hniz : Sqrt3.normInt (z ^ 3) = (Sqrt3.normInt z) * (Sqrt3.normInt z) * (Sqrt3.normInt z) := by
      unfold Sqrt3.normInt; simp; grind
    have hN3_z : N * N * N = (Sqrt3.normInt z) * (Sqrt3.normInt z) * (Sqrt3.normInt z) := by
      have := congrArg Sqrt3.normInt hAz
      rw [hniA, Sqrt3.normInt_mul, hniw, Int.one_mul, hniz] at this; exact this
    have hz_ni3 : Sqrt3.normInt z % 3 = 0 := by
      unfold Sqrt3.normInt
      have hz3 : z.re = 3 * (z.re / 3) := by omega
      rw [hz3]; grind
    have hN3_mod : (N * N * N) % 3 = 0 := by
      have : Sqrt3.normInt z = 3 * (Sqrt3.normInt z / 3) := by omega
      rw [this] at hN3_z; grind
    have hNmod : N % 3 = 1 ∨ N % 3 = 2 := by omega
    rcases hNmod with hm | hm <;> (
      have hNeq : N = 3 * (N / 3) + N % 3 := by omega
      rw [hm] at hNeq; rw [hNeq] at hN3_mod; grind)
  -- Kill w = eps and w = conj eps mod 3!
  have hw1 : w = 1 := by
    have himA : (w * z ^ 3).im = 12 * D * D * D := by rw [← hAz]
    rcases hw with rfl | rfl | rfl
    · rfl
    · exfalso
      simp at himA
      have hzr : z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
      rcases hzr with hm | hm <;> (
        have hzeq : z.re = 3 * (z.re / 3) + z.re % 3 := by omega
        rw [hm] at hzeq; rw [hzeq] at himA; grind)
    · exfalso
      simp at himA
      have hzr : z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
      rcases hzr with hm | hm <;> (
        have hzeq : z.re = 3 * (z.re / 3) + z.re % 3 := by omega
        rw [hm] at hzeq; rw [hzeq] at himA; grind)
  -- Now w = 1 => A = z^3! Let a = z.re, b = z.im!
  rw [hw1, one_mul] at hAz
  let a := z.re
  let b := z.im
  have h4D3 : 4 * (D * D * D) = b * (a * a + b * b) := by
    have him := congrArg Sqrt3.im hAz; simp [A] at him; grind
  have hN_ab : N = a * a - 3 * (b * b) := by
    have hniA : Sqrt3.normInt A = N * N * N := by unfold Sqrt3.normInt; simp [A]; grind
    have hniz : Sqrt3.normInt (z ^ 3) = (a * a - 3 * (b * b)) * (a * a - 3 * (b * b)) * (a * a - 3 * (b * b)) := by
      unfold Sqrt3.normInt; simp [a, b]; grind
    have hcube : N * N * N = (a * a - 3 * (b * b)) * (a * a - 3 * (b * b)) * (a * a - 3 * (b * b)) := by
      have := congrArg Sqrt3.normInt hAz; rw [hniA, hniz] at this; exact this
    -- Cube function is strictly increasing on Int: x^3 = y^3 => x = y!
    have cube_inj : ∀ x y : Int, x * x * x = y * y * y → x = y := by
      intro x y h
      have hdiff : (x - y) * (x * x + x * y + y * y) = 0 := by grind
      cases Int.mul_eq_zero.mp hdiff with
      | inl h0 => omega
      | inr hq =>
        have h4 : (2 * x + y) * (2 * x + y) + 3 * (y * y) = 0 := by grind
        have s1 := sq_nonneg (2 * x + y); have s2 := sq_nonneg y
        have hy0 : y = 0 := sq_eq_zero (by omega)
        have hx0 : 2 * x + y = 0 := sq_eq_zero (by omega)
        omega
    exact cube_inj N (a * a - 3 * (b * b)) hcube
  -- Note: a^2 + b^2 is odd (since a^2 - 3*b^2 = N is odd => a, b opposite parity!),
  -- and gcd(a, b) = 1 (any prime dividing a and b divides N = a^2 - 3b^2 and D^3, hence D)!
  have hab_odd : (a * a + b * b) % 2 = 1 := by
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;>
      (have h1 : a = 2 * (a / 2) + a % 2 := by omega
       have h2 : b = 2 * (b / 2) + b % 2 := by omega
       rw [ha] at h1; rw [hb] at h2; rw [h1, h2] at hN_ab ⊢; grind)
  have hb_4 : b % 4 = 0 := by
    have h1 : a * a + b * b = 2 * ((a * a + b * b) / 2) + 1 := by omega
    have hbm : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hbm with hm | hm | hm | hm
    · exact hm
    · have : b = 4 * (b / 4) + 1 := by omega
      rw [h1, this] at h4D3; grind
    · have : b = 4 * (b / 4) + 2 := by omega
      rw [h1, this] at h4D3; grind
    · have : b = 4 * (b / 4) + 3 := by omega
      rw [h1, this] at h4D3; grind
  let b' := b / 4
  have hb_eq : b = 4 * b' := by omega
  have hD3_eq : b' * (a * a + b * b) = D * D * D := by rw [hb_eq] at h4D3; grind
  have hcop_b_sum : IsCoprime b' (a * a + b * b) := by
    apply isCoprime_of_no_common_divisor
    intro d hdb hds
    by_cases hd1 : d.natAbs = 1
    · exact hd1
    · exfalso
      have hd0 : d ≠ 0 := by
        intro h0; subst h0; rcases hds with ⟨k, hk⟩
        have : a * a + b * b = 0 := by omega
        omega
      rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, hpd⟩
      have hpb' : Dvd p b' := dvd_trans hpd hdb
      have hpb : Dvd p b := dvd_trans hpb' ⟨4, by omega⟩
      have hps : Dvd p (a * a + b * b) := dvd_trans hpd hds
      have hpa2 : Dvd p (a * a) := by
        have : a * a = (a * a + b * b) - b * b := by omega
        rw [this]; exact dvd_sub hps (dvd_mul_of_dvd_left hpb b)
      have hpa : Dvd p a := by cases irreducible_dvd_mul hp hpa2 with | inl h => exact h | inr h => exact h
      have hpN : Dvd p N := by
        rw [hN_ab]; exact dvd_sub (dvd_mul_of_dvd_left hpa a) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpb b) 3)
      have hpD3 : Dvd p (D * D * D) := by rw [← hD3_eq]; exact dvd_mul_of_dvd_left hpb' _
      have hpD : Dvd p D := by
        cases irreducible_dvd_mul hp hpD3 with
        | inl h2 => cases irreducible_dvd_mul hp h2 with | inl h => exact h | inr h => exact h
        | inr h => exact h
      rcases hcop with ⟨x1, y1, hxy⟩
      have hp1 : Dvd p 1 := by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpN x1) (dvd_mul_of_dvd_right hpD y1)
      rcases hp1 with ⟨w, hw⟩
      have : (1 : Nat) = p.natAbs * w.natAbs := by
        have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
      have h1 := (nat_mul_eq_one this.symm).1; have hpgt : p.natAbs > 1 := hp.1; omega
  have hb'_ne : b' ≠ 0 := fun h0 => by
    rw [h0] at hD3_eq
    have : D * D * D > 0 := Int.mul_pos (Int.mul_pos hD hD) hD; omega
  have hD3_pow : b' * (a * a + b * b) = NormEuclidean.npow D 3 := by
    rw [hD3_eq]; change D * D * D = (((1 : Int) * D) * D) * D; grind
  rcases coprime_mul_eq_pow (R := Int) (k := 3) (by omega) hb'_ne hcop_b_sum hD3_pow with
    ⟨u1, v1, u0, v0, huv1, hb'u, hsumv⟩
  have hu1 : u1 = 1 ∨ u1 = -1 := by
    have := (isUnit_iff_norm_eq_one u1).mp ⟨v1, huv1⟩; change u1.natAbs = 1 at this; omega
  -- Absorb u1, v1 into u0, v0 since (-1)^3 = -1!
  let u2 := u1 * u0
  let v2 := v1 * v0
  have hb'_cube : b' = u2 * u2 * u2 := by
    rw [hb'u]; change u1 * (((1 * u0) * u0) * u0) = (u1 * u0) * (u1 * u0) * (u1 * u0)
    rcases hu1 with rfl | rfl <;> grind
  have hsum_cube : a * a + b * b = v2 * v2 * v2 := by
    have hv1 : v1 = 1 ∨ v1 = -1 := by rcases hu1 with rfl | rfl <;> omega
    rw [hsumv]; change v1 * (((1 * v0) * v0) * v0) = (v1 * v0) * (v1 * v0) * (v1 * v0)
    rcases hv1 with rfl | rfl <;> grind
  -- Note u2 * v2 = D! (Since (u2*v2)^3 = b'*(a^2+b^2) = D^3 and x^3 is injective!)
  have hu2v2 : u2 * v2 = D := by
    have hcube : (u2 * v2) * (u2 * v2) * (u2 * v2) = D * D * D := by rw [← hD3_eq, hb'_cube, hsum_cube]; grind
    have hdiff : (u2 * v2 - D) * ((u2 * v2) * (u2 * v2) + (u2 * v2) * D + D * D) = 0 := by grind
    cases Int.mul_eq_zero.mp hdiff with
    | inl h0 => omega
    | inr hq =>
      have h4 : (2 * (u2 * v2) + D) * (2 * (u2 * v2) + D) + 3 * (D * D) = 0 := by grind
      have s1 := sq_nonneg (2 * (u2 * v2) + D); have s2 := sq_nonneg D
      have hD0 : D = 0 := sq_eq_zero (by omega); omega
  -- Also a^2 + b^2 > 0 => v2 > 0 => u2 > 0 (since u2 * v2 = D > 0)!
  have hv2_pos : v2 > 0 := by
    have hs : a * a + b * b > 0 := by
      have s1 := sq_nonneg a; have s2 := sq_nonneg b; omega
    by_cases hle : v2 ≤ 0
    · have h2 : 0 ≤ v2 * v2 := sq_nonneg v2
      have h3 : (v2 * v2) * v2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h2 hle
      omega
    · omega
  have hu2_pos : u2 > 0 := by
    by_cases hle : u2 ≤ 0
    · have : u2 * v2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega); omega
    · omega
  have hu2_le_D : u2 ≤ D := by
    have : u2 * 1 ≤ u2 * v2 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hcop_vu : IsCoprime v2 u2 := by
    have h1 : IsCoprime (u2 * u2 * u2) (v2 * v2 * v2) := by rw [← hb'_cube, ← hsum_cube]; exact hcop_b_sum
    have h2 : IsCoprime u2 (v2 * v2 * v2) :=
      isCoprime_of_dvd_left (a := u2 * u2 * u2) ⟨u2 * u2, by rw [Int.mul_assoc]⟩ h1
    exact isCoprime_of_dvd_left (a := v2 * v2 * v2) ⟨v2 * v2, by rw [Int.mul_assoc]⟩ (isCoprime_symm h2)
  refine ⟨a, u2, v2, hu2_pos, hu2_le_D, hcop_vu, ?_⟩
  have hb_u2 : b = 4 * (u2 * u2 * u2) := by rw [hb_eq, hb'_cube]
  rw [hb_u2] at hsum_cube; grind

/-- Step 1b: From `a^2 + 16 * u^6 = v^3` (`u > 0, gcd(v, u) = 1`),
    extract `(N', R', D')` with `R'^2 = N'^3 + 432 * D'^6`, `0 < D' < u`, `gcd(N', D') = 1`
    using factorization in the UFD `Z[i]`! -/
theorem descent_16_to_432 {a u v : Int} (hu : u > 0) (hcop : IsCoprime v u)
    (heq : a * a + 16 * (u * u * u) * (u * u * u) = v * v * v) :
    ∃ N' R' D' : Int, D' > 0 ∧ D' < u ∧ IsCoprime N' D' ∧
      R' * R' = N' * N' * N' + 432 * (D' * D' * D') * (D' * D' * D') := by
  -- 1. Show a is odd (same mod-64 argument as above)!
  have ha_odd : a % 2 = 1 := by
    by_cases hae : a % 2 = 0
    · exfalso
      have hv_even : v % 2 = 0 := by
        have h1 : a = 2 * (a / 2) := by omega
        by_cases hvo : v % 2 = 1
        · have h2 : v = 2 * (v / 2) + 1 := by omega
          rw [h1, h2] at heq; grind
        · omega
      have hu_odd : u % 2 = 1 := by
        by_cases hue : u % 2 = 0
        · rcases hcop with ⟨x1, y1, hxy⟩
          have h1 : v = 2 * (v / 2) := by omega
          have h2 : u = 2 * (u / 2) := by omega
          rw [h1, h2] at hxy; grind
        · omega
      have hv2 : v = 2 * (v / 2) := by omega
      have hu2 : u = 2 * (u / 2) + 1 := by omega
      have ham : a % 8 = 0 ∨ a % 8 = 2 ∨ a % 8 = 4 ∨ a % 8 = 6 := by omega
      rcases ham with h8 | h8 | h8 | h8
      · have ha8 : a = 8 * (a / 8) := by omega
        have hv4 : (v / 2) % 2 = 0 ∨ (v / 2) % 2 = 1 := by omega
        rcases hv4 with h | h
        · have : v = 4 * (v / 4) := by omega
          rw [ha8, this, hu2] at heq; grind
        · have : v = 4 * (v / 4) + 2 := by omega
          rw [ha8, this, hu2] at heq; grind
      · have ha8 : a = 8 * (a / 8) + 2 := by omega
        rw [ha8, hv2, hu2] at heq; grind
      · have ha8 : a = 8 * (a / 8) + 4 := by omega
        have hv4 : (v / 2) % 4 = 0 ∨ (v / 2) % 4 = 1 ∨ (v / 2) % 4 = 2 ∨ (v / 2) % 4 = 3 := by omega
        rcases hv4 with h | h | h | h
        · have : v = 8 * (v / 8) := by omega
          rw [ha8, this, hu2] at heq; grind
        · have : v = 8 * (v / 8) + 2 := by omega
          rw [ha8, this, hu2] at heq; grind
        · have : v = 8 * (v / 8) + 4 := by omega
          rw [ha8, this, hu2] at heq; grind
        · have : v = 8 * (v / 8) + 6 := by omega
          rw [ha8, this, hu2] at heq; grind
      · have ha8 : a = 8 * (a / 8) + 6 := by omega
        rw [ha8, hv2, hu2] at heq; grind
    · omega
  have hv_odd : v % 2 = 1 := by
    by_cases hve : v % 2 = 0
    · have h1 : v = 2 * (v / 2) := by omega
      have h2 : a = 2 * (a / 2) + 1 := by omega
      rw [h1, h2] at heq; grind
    · omega
  -- 2. Factor (a + 4*u^3*i) * (a - 4*u^3*i) = v^3 in GaussInt!
  let A : GaussInt := ⟨a, 4 * u * u * u⟩
  let B : GaussInt := ⟨a, -4 * u * u * u⟩
  have hAB : A * B = (⟨v, 0⟩ : GaussInt) ^ 3 := by
    apply GaussInt.ext <;> simp [A, B] <;> grind
  have hA_ne : A ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; simp [A] at this; omega
  have hcopAB : IsCoprime A B := by
    apply isCoprime_of_no_common_divisor
    intro d hdA hdB
    by_cases hd1 : GaussInt.norm d = 1
    · exact hd1
    · exfalso
      have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hdA with ⟨c, hc⟩; rw [zero_mul] at hc; exact hA_ne hc
      have hd_gt : NormEuclidean.norm d > 1 := by
        have : GaussInt.norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0)
        change GaussInt.norm d > 1; omega
      rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
      have hpA : Dvd p A := dvd_trans hpd hdA
      have hpB : Dvd p B := dvd_trans hpd hdB
      have hp_norm_v3 : Dvd (GaussInt.norm p : Int) (v * v * v) := by
        rcases hpA with ⟨c, hc⟩
        have hnm := congrArg GaussInt.normInt hc
        rw [GaussInt.normInt_mul] at hnm
        have hAni : GaussInt.normInt A = v * v * v := by unfold GaussInt.normInt; simp [A]; grind
        rw [hAni, ← GaussInt.norm_coe p] at hnm
        exact ⟨GaussInt.normInt c, hnm⟩
      have hp_norm_u : Dvd (GaussInt.norm p : Int) (64 * (u * u * u) * (u * u * u)) := by
        have hdiff : Dvd p (⟨0, 8 * u * u * u⟩ : GaussInt) := by
          have : (⟨0, 8 * u * u * u⟩ : GaussInt) = A - B := by apply GaussInt.ext <;> simp [A, B] <;> grind
          rw [this]; exact dvd_sub hpA hpB
        rcases hdiff with ⟨c, hc⟩
        have hnm := congrArg GaussInt.normInt hc
        rw [GaussInt.normInt_mul] at hnm
        have hni : GaussInt.normInt ⟨0, 8 * u * u * u⟩ = 64 * (u * u * u) * (u * u * u) := by
          unfold GaussInt.normInt; simp; grind
        rw [hni, ← GaussInt.norm_coe p] at hnm
        exact ⟨GaussInt.normInt c, hnm⟩
      have hnp_gt : (GaussInt.norm p : Int).natAbs > 1 := by have : GaussInt.norm p > 1 := hp.1; omega
      rcases exists_irreducible_dvd (R := Int) (a := (GaussInt.norm p : Int)) hnp_gt with ⟨q, hq, hqp⟩
      have hq_v3 : Dvd q (v * v * v) := dvd_trans hqp hp_norm_v3
      have hq_v : Dvd q v := by
        cases irreducible_dvd_mul hq hq_v3 with
        | inl h2 => cases irreducible_dvd_mul hq h2 with | inl h => exact h | inr h => exact h
        | inr h => exact h
      have hq_not2 : ¬ Dvd q (2 : Int) := by
        rintro ⟨k, hk⟩
        have hq2 : q.natAbs = 2 := by
          have hm : (2 : Nat) = q.natAbs * k.natAbs := by
            have := congrArg Int.natAbs hk; rw [Int.natAbs_mul] at this; exact this
          have hq1 : q.natAbs > 1 := hq.1
          have hk0 : k.natAbs ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
          have : q.natAbs * 1 ≤ q.natAbs * k.natAbs := Nat.mul_le_mul_left _ (by omega)
          omega
        rcases hq_v with ⟨m, hm⟩
        have : q = 2 ∨ q = -2 := by omega
        rcases this with rfl | rfl <;> omega
      have hq_u6 : Dvd q ((u * u * u) * (u * u * u)) := by
        have h1 : Dvd q (64 * ((u * u * u) * (u * u * u))) := by
          have : 64 * ((u * u * u) * (u * u * u)) = 64 * (u * u * u) * (u * u * u) := by grind
          rw [this]; exact dvd_trans hqp hp_norm_u
        have hq_not64 : ¬ Dvd q (64 : Int) := by
          intro h; have : (64 : Int) = 2 * (2 * (2 * (2 * (2 * 2)))) := rfl; rw [this] at h
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h =>
          cases irreducible_dvd_mul hq h with | inl h2 => exact hq_not2 h2 | inr h2 => exact hq_not2 h2
        cases irreducible_dvd_mul hq h1 with | inl h => exact absurd h hq_not64 | inr h => exact h
      have hq_u : Dvd q u := by
        cases irreducible_dvd_mul hq hq_u6 with
        | inl h3 => cases irreducible_dvd_mul hq h3 with
          | inl h2 => cases irreducible_dvd_mul hq h2 with | inl h => exact h | inr h => exact h
          | inr h => exact h
        | inr h3 => cases irreducible_dvd_mul hq h3 with
          | inl h2 => cases irreducible_dvd_mul hq h2 with | inl h => exact h | inr h => exact h
          | inr h => exact h
      rcases hcop with ⟨x1, y1, hxy⟩
      have hq1 : Dvd q 1 := by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hq_v x1) (dvd_mul_of_dvd_right hq_u y1)
      rcases hq1 with ⟨w, hw⟩
      have : (1 : Nat) = q.natAbs * w.natAbs := by
        have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
      have h1 := (nat_mul_eq_one this.symm).1; have hqgt : q.natAbs > 1 := hq.1; omega
  -- 3. Apply UFD coprime cube splitting in GaussInt (every unit in Z[i] is a cube!)
  rcases coprime_mul_eq_pow (k := 3) (by omega) hA_ne hcopAB hAB with ⟨u0, v0, x0, _, huv0, hAu0, _⟩
  have hu0_1 : GaussInt.norm u0 = 1 := (isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩
  have hex_z : ∃ z : GaussInt, A = z ^ 3 := by
    rcases GaussInt.unit_cases hu0_1 with rfl | rfl | rfl | rfl
    · exact ⟨x0, by rw [hAu0, one_mul]⟩
    · exact ⟨(-1) * x0, by rw [hAu0]; apply GaussInt.ext <;> simp <;> grind⟩
    · exact ⟨(-GaussInt.I) * x0, by rw [hAu0]; apply GaussInt.ext <;> simp <;> grind⟩
    · exact ⟨GaussInt.I * x0, by rw [hAu0]; apply GaussInt.ext <;> simp <;> grind⟩
  rcases hex_z with ⟨z, hAz⟩
  let a1 := z.re
  let b1 := z.im
  have ha_eq : a = a1 * (a1 * a1 - 3 * b1 * b1) := by
    have := congrArg GaussInt.re hAz; simp [A] at this; grind
  have h4u3 : 4 * (u * u * u) = b1 * (3 * a1 * a1 - b1 * b1) := by
    have := congrArg GaussInt.im hAz; simp [A] at this; grind
  have ha1_odd : a1 % 2 = 1 := by
    by_cases h2 : a1 % 2 = 0
    · have ha1_eq : a1 = 2 * (a1 / 2) := by omega
      rw [ha1_eq] at ha_eq; grind
    · omega
  have hb1_even : b1 % 2 = 0 := by
    by_cases h2 : b1 % 2 = 1
    · have h1 : a1 = 2 * (a1 / 2) + 1 := by omega
      have h2' : b1 = 2 * (b1 / 2) + 1 := by omega
      rw [h1, h2'] at ha_eq; grind
    · omega
  have hfac_odd : (3 * a1 * a1 - b1 * b1) % 2 = 1 := by
    have h1 : a1 = 2 * (a1 / 2) + 1 := by omega
    have h2 : b1 = 2 * (b1 / 2) := by omega
    rw [h1, h2]; grind
  have hb1_4 : b1 % 4 = 0 := by
    have h1 : 3 * a1 * a1 - b1 * b1 = 2 * ((3 * a1 * a1 - b1 * b1) / 2) + 1 := by omega
    have hbm : b1 % 4 = 0 ∨ b1 % 4 = 2 := by omega
    rcases hbm with hm | hm
    · exact hm
    · have : b1 = 4 * (b1 / 4) + 2 := by omega
      rw [h1, this] at h4u3; grind
  -- Note gcd(a1, b1) = 1 (any prime p dividing a1 and b1 divides v = a1^2 + b1^2 and 4*u^3; p ≠ 2 since a1 odd => p | u!)
  have hv_ab : v = a1 * a1 + b1 * b1 := by
    have hniA : GaussInt.normInt A = v * v * v := by unfold GaussInt.normInt; simp [A]; grind
    have hniz : GaussInt.normInt (z ^ 3) = (a1 * a1 + b1 * b1) * (a1 * a1 + b1 * b1) * (a1 * a1 + b1 * b1) := by
      unfold GaussInt.normInt; simp [a1, b1]; grind
    have hcube : v * v * v = (a1 * a1 + b1 * b1) * (a1 * a1 + b1 * b1) * (a1 * a1 + b1 * b1) := by
      have := congrArg GaussInt.normInt hAz; rw [hniA, hniz] at this; exact this
    have hdiff : (v - (a1 * a1 + b1 * b1)) * (v * v + v * (a1 * a1 + b1 * b1) + (a1 * a1 + b1 * b1) * (a1 * a1 + b1 * b1)) = 0 := by grind
    cases Int.mul_eq_zero.mp hdiff with
    | inl h0 => omega
    | inr hq =>
      let S := a1 * a1 + b1 * b1
      have h4 : (2 * v + S) * (2 * v + S) + 3 * (S * S) = 0 := by grind
      have s1 := sq_nonneg (2 * v + S); have s2 := sq_nonneg S
      have hS0 : S = 0 := sq_eq_zero (by omega); have hv0 : 2 * v + S = 0 := sq_eq_zero (by omega); omega
  have hcop_a1b1 : IsCoprime a1 b1 := by
    apply isCoprime_of_no_common_divisor
    intro d hda hdb
    by_cases hd1 : d.natAbs = 1
    · exact hd1
    · exfalso
      have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hda with ⟨k, hk⟩; omega
      rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, hpd⟩
      have hpa1 : Dvd p a1 := dvd_trans hpd hda
      have hpb1 : Dvd p b1 := dvd_trans hpd hdb
      have hpv : Dvd p v := by
        rw [hv_ab]; exact dvd_add (dvd_mul_of_dvd_left hpa1 a1) (dvd_mul_of_dvd_left hpb1 b1)
      have hp_not2 : ¬ Dvd p (2 : Int) := by
        rintro ⟨k, hk⟩
        have hp2 : p.natAbs = 2 := by
          have hm : (2 : Nat) = p.natAbs * k.natAbs := by
            have := congrArg Int.natAbs hk; rw [Int.natAbs_mul] at this; exact this
          have hp1 : p.natAbs > 1 := hp.1
          have hk0 : k.natAbs ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
          have : p.natAbs * 1 ≤ p.natAbs * k.natAbs := Nat.mul_le_mul_left _ (by omega)
          omega
        rcases hpa1 with ⟨m, hm⟩
        have : p = 2 ∨ p = -2 := by omega
        rcases this with rfl | rfl <;> omega
      have hpu3 : Dvd p (u * u * u) := by
        have h4 : Dvd p (4 * (u * u * u)) := by rw [h4u3]; exact dvd_mul_of_dvd_left hpb1 _
        have : Dvd p (2 * (2 * (u * u * u))) := by
          have : 2 * (2 * (u * u * u)) = 4 * (u * u * u) := by grind
          rw [this]; exact h4
        cases irreducible_dvd_mul hp this with
        | inl h2 => exact absurd h2 hp_not2
        | inr h => cases irreducible_dvd_mul hp h with | inl h2 => exact absurd h2 hp_not2 | inr h => exact h
      have hpu : Dvd p u := by
        cases irreducible_dvd_mul hp hpu3 with
        | inl h2 => cases irreducible_dvd_mul hp h2 with | inl h => exact h | inr h => exact h
        | inr h => exact h
      rcases hcop with ⟨x1, y1, hxy⟩
      have hp1 : Dvd p 1 := by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpv x1) (dvd_mul_of_dvd_right hpu y1)
      rcases hp1 with ⟨w, hw⟩
      have : (1 : Nat) = p.natAbs * w.natAbs := by
        have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
      have h1 := (nat_mul_eq_one this.symm).1; have hpgt : p.natAbs > 1 := hp.1; omega
  -- 4. Split into Subcase A1 (3 ∤ b1) and Subcase A2 (3 ∣ b1)!
  let b2 := b1 / 4
  have hb1_eq : b1 = 4 * b2 := by omega
  have hu3_eq : b2 * (3 * a1 * a1 - b1 * b1) = u * u * u := by rw [hb1_eq] at h4u3; grind
  have hb2_ne : b2 ≠ 0 := fun h0 => by
    rw [h0] at hu3_eq; have : u * u * u > 0 := Int.mul_pos (Int.mul_pos hu hu) hu; omega
  by_cases hb1_3 : b1 % 3 = 0
  · -- Subcase A2: 3 ∣ b1 => 3 ∣ b2, 3 ∤ a1, write b2 = 3 * b3!
    -- Then 9 * b3 * (a1^2 - 3 * (4*b3)^2) = u^3 with gcd(9 * b3, a1^2 - 3*(4*b3)^2) = 1!
    -- Hence 9 * b3 = (3 * u1)^3 (so b3 = 3 * u1^3, b1 = 36 * u1^3) and a1^2 - 432 * u1^6 = v1^3,
    -- with 3 * u1 * v1 = u => 0 < |u1| ≤ u / 3 < u!
    have hb2_3 : b2 % 3 = 0 := by omega
    have ha1_not3 : a1 % 3 ≠ 0 := by
      intro h3; rcases hcop_a1b1 with ⟨x1, y1, hxy⟩
      have h1 : a1 = 3 * (a1 / 3) := by omega
      have h2 : b1 = 3 * (b1 / 3) := by omega
      rw [h1, h2] at hxy; grind
    let b3 := b2 / 3
    have hb2_eq : b2 = 3 * b3 := by omega
    have hu3_eq2 : (9 * b3) * (a1 * a1 - 3 * (4 * b3) * (4 * b3)) = u * u * u := by
      have : b1 = 12 * b3 := by omega
      rw [hb2_eq, this] at hu3_eq; grind
    have hcop_9b3 : IsCoprime (9 * b3) (a1 * a1 - 3 * (4 * b3) * (4 * b3)) := by
      apply isCoprime_of_no_common_divisor
      intro d hd1 hd2
      by_cases h1 : d.natAbs = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hd1 with ⟨k, hk⟩; omega
        rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, hpd⟩
        have hp1 : Dvd p (9 * b3) := dvd_trans hpd hd1
        have hp2 : Dvd p (a1 * a1 - 3 * (4 * b3) * (4 * b3)) := dvd_trans hpd hd2
        have hp_not3 : ¬ Dvd p (3 : Int) := by
          rintro ⟨k, hk⟩
          have hp3 : p.natAbs = 3 := by
            have hm : (3 : Nat) = p.natAbs * k.natAbs := by
              have := congrArg Int.natAbs hk; rw [Int.natAbs_mul] at this; exact this
            have hp1' : p.natAbs > 1 := hp.1
            have hk0 : k.natAbs ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
            have : p.natAbs * 1 ≤ p.natAbs * k.natAbs := Nat.mul_le_mul_left _ (by omega)
            have : p.natAbs = 2 ∨ p.natAbs = 3 := by omega
            rcases this with h2 | h3
            · rw [h2] at hm; omega
            · exact h3
          rcases hp2 with ⟨m, hm⟩
          have ha1sq : (a1 * a1) % 3 = 0 := by
            have : p = 3 ∨ p = -3 := by omega
            rcases this with rfl | rfl <;> grind
          have h3 : a1 % 3 = 1 ∨ a1 % 3 = 2 := by omega
          rcases h3 with hm' | hm' <;> (
            have ha1_eq : a1 = 3 * (a1 / 3) + a1 % 3 := by omega
            rw [hm'] at ha1_eq; rw [ha1_eq] at ha1sq; grind)
        have hpb3 : Dvd p b3 := by
          have : (9 : Int) * b3 = 3 * (3 * b3) := by grind
          rw [this] at hp1
          cases irreducible_dvd_mul hp hp1 with | inl h => exact absurd h hp_not3 | inr h =>
          cases irreducible_dvd_mul hp h with | inl h => exact absurd h hp_not3 | inr h => exact h
        have hpa1_sq : Dvd p (a1 * a1) := by
          have : a1 * a1 = (a1 * a1 - 3 * (4 * b3) * (4 * b3)) + (48 * b3) * b3 := by grind
          rw [this]; exact dvd_add hp2 (dvd_mul_of_dvd_right hpb3 _)
        have hpa1 : Dvd p a1 := by cases irreducible_dvd_mul hp hpa1_sq with | inl h => exact h | inr h => exact h
        have hpb1 : Dvd p b1 := dvd_trans hpb3 ⟨12, by omega⟩
        rcases hcop_a1b1 with ⟨x1, y1, hxy⟩
        have hp_one : Dvd p 1 := by
          rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpa1 x1) (dvd_mul_of_dvd_right hpb1 y1)
        rcases hp_one with ⟨w, hw⟩
        have : (1 : Nat) = p.natAbs * w.natAbs := by
          have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
        have h1 := (nat_mul_eq_one this.symm).1; have hpgt : p.natAbs > 1 := hp.1; omega
    have hu3_pow : (9 * b3) * (a1 * a1 - 3 * (4 * b3) * (4 * b3)) = NormEuclidean.npow u 3 := by
      rw [hu3_eq2]; change u * u * u = (((1 : Int) * u) * u) * u; grind
    rcases coprime_mul_eq_pow (R := Int) (k := 3) (by omega) (by omega) hcop_9b3 hu3_pow with
      ⟨u0, v0, s0, t0, huv0, h9b3, hdiff⟩
    have hu0 : u0 = 1 ∨ u0 = -1 := by
      have := (isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩; change u0.natAbs = 1 at this; omega
    have hv0 : v0 = 1 ∨ v0 = -1 := by rcases hu0 with rfl | rfl <;> omega
    let s1 := u0 * s0
    let t1 := v0 * t0
    have hs1_eq : 9 * b3 = s1 * s1 * s1 := by
      rw [h9b3]; change u0 * (((1 * s0) * s0) * s0) = (u0 * s0) * (u0 * s0) * (u0 * s0)
      rcases hu0 with rfl | rfl <;> grind
    have ht1_eq : a1 * a1 - 3 * (4 * b3) * (4 * b3) = t1 * t1 * t1 := by
      rw [hdiff]; change v0 * (((1 * t0) * t0) * t0) = (v0 * t0) * (v0 * t0) * (v0 * t0)
      rcases hv0 with rfl | rfl <;> grind
    -- 9 | s1^3 => 3 | s1! Write s1 = 3 * u1, so b3 = 3 * u1^3, 4*b3 = 12*u1^3,
    -- and a1^2 = t1^3 + 432 * u1^6!!
    have hs1_3 : s1 % 3 = 0 := by
      have h3 : s1 % 3 = 0 ∨ s1 % 3 = 1 ∨ s1 % 3 = 2 := by omega
      rcases h3 with hm | hm | hm
      · exact hm
      · have : s1 = 3 * (s1 / 3) + 1 := by omega
        rw [this] at hs1_eq; grind
      · have : s1 = 3 * (s1 / 3) + 2 := by omega
        rw [this] at hs1_eq; grind
    let u1 := s1 / 3
    have hs1_u1 : s1 = 3 * u1 := by omega
    have hb3_u1 : b3 = 3 * (u1 * u1 * u1) := by rw [hs1_u1] at hs1_eq; grind
    have hprod_u : (3 * u1) * t1 = u := by
      have hcube : ((3 * u1) * t1) * ((3 * u1) * t1) * ((3 * u1) * t1) = u * u * u := by
        rw [← hu3_eq2, hs1_eq, ht1_eq, hs1_u1]; grind
      have hdiff' : ((3 * u1) * t1 - u) * (((3 * u1) * t1) * ((3 * u1) * t1) + ((3 * u1) * t1) * u + u * u) = 0 := by grind
      cases Int.mul_eq_zero.mp hdiff' with
      | inl h0 => omega
      | inr hq =>
        have h4 : (2 * ((3 * u1) * t1) + u) * (2 * ((3 * u1) * t1) + u) + 3 * (u * u) = 0 := by grind
        have s1' := sq_nonneg (2 * ((3 * u1) * t1) + u); have s2' := sq_nonneg u
        have : u = 0 := sq_eq_zero (by omega); omega
    let D' : Int := u1.natAbs
    have hD'_pos : D' > 0 := by
      have hu1_ne : u1 ≠ 0 := fun h0 => by rw [h0] at hprod_u; omega
      omega
    have hD'_lt : D' < u := by
      have hna : u.natAbs = 3 * u1.natAbs * t1.natAbs := by
        have := congrArg Int.natAbs hprod_u; rw [Int.natAbs_mul, Int.natAbs_mul] at this
        have h3 : (3 : Int).natAbs = 3 := rfl; rw [h3] at this; exact this.symm
      have ht1_ne : t1.natAbs ≥ 1 := by
        by_cases h0 : t1.natAbs = 0
        · rw [h0, Nat.mul_zero] at hna; omega
        · omega
      have : 3 * u1.natAbs * 1 ≤ 3 * u1.natAbs * t1.natAbs := Nat.mul_le_mul_left _ ht1_ne
      omega
    have hcop_t1D' : IsCoprime t1 D' := by
      have h1 : IsCoprime (s1 * s1 * s1) (t1 * t1 * t1) := by rw [← hs1_eq, ← ht1_eq]; exact hcop_9b3
      have h2 : IsCoprime u1 (t1 * t1 * t1) :=
        isCoprime_of_dvd_left (a := s1 * s1 * s1) ⟨27 * u1 * u1, by rw [hs1_u1]; grind⟩ h1
      have h3 : IsCoprime t1 u1 :=
        isCoprime_of_dvd_left (a := t1 * t1 * t1) ⟨t1 * t1, by rw [Int.mul_assoc]⟩ (isCoprime_symm h2)
      rcases h3 with ⟨x1, y1, hxy⟩
      have hsgn : D' = u1 ∨ D' = -u1 := by omega
      rcases hsgn with h | h
      · exact ⟨x1, y1, by rw [h]; exact hxy⟩
      · exact ⟨x1, -y1, by rw [h]; grind⟩
    have hD'6 : (D' * D' * D') * (D' * D' * D') = (u1 * u1 * u1) * (u1 * u1 * u1) :=
      pow6_eq_of_sq_eq (sq_eq_natAbs_sq u1).symm
    refine ⟨t1, a1, D', hD'_pos, hD'_lt, hcop_t1D', ?_⟩
    rw [hb3_u1] at ht1_eq; grind
  · -- Subcase A1: 3 ∤ b1 => gcd(b2, 3*a1^2 - b1^2) = 1!
    -- So b2 = u1^3 (hence b1 = 4*u1^3) and 3*a1^2 - 16*u1^6 = v1^3 with u1 * v1 = u!
    -- Multiply by 27: (9*a1)^2 = (3*v1)^3 + 432 * u1^6!
    -- And mod 8: a1 odd => v1^3 = 3*a1^2 - 16*u1^6 ≡ 3 (mod 8) => v1 ≡ 3 (mod 8) => |v1| ≥ 3 => |u1| < u!
    have hcop_b2 : IsCoprime b2 (3 * a1 * a1 - b1 * b1) := by
      apply isCoprime_of_no_common_divisor
      intro d hd1 hd2
      by_cases h1 : d.natAbs = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hd1 with ⟨k, hk⟩; omega
        rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, hpd⟩
        have hpb2 : Dvd p b2 := dvd_trans hpd hd1
        have hpb1 : Dvd p b1 := dvd_trans hpb2 ⟨4, by omega⟩
        have hp2 : Dvd p (3 * a1 * a1 - b1 * b1) := dvd_trans hpd hd2
        have hp_not3 : ¬ Dvd p (3 : Int) := by
          rintro ⟨k, hk⟩
          have hp3 : p.natAbs = 3 := by
            have hm : (3 : Nat) = p.natAbs * k.natAbs := by
              have := congrArg Int.natAbs hk; rw [Int.natAbs_mul] at this; exact this
            have hp1' : p.natAbs > 1 := hp.1
            have hk0 : k.natAbs ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
            have : p.natAbs * 1 ≤ p.natAbs * k.natAbs := Nat.mul_le_mul_left _ (by omega)
            have : p.natAbs = 2 ∨ p.natAbs = 3 := by omega
            rcases this with h2 | h3
            · rw [h2] at hm; omega
            · exact h3
          rcases hpb1 with ⟨m, hm⟩
          have : p = 3 ∨ p = -3 := by omega
          rcases this with rfl | rfl <;> omega
        have hp3a1 : Dvd p (3 * (a1 * a1)) := by
          have : 3 * (a1 * a1) = (3 * a1 * a1 - b1 * b1) + b1 * b1 := by grind
          rw [this]; exact dvd_add hp2 (dvd_mul_of_dvd_left hpb1 b1)
        have hpa1 : Dvd p a1 := by
          cases irreducible_dvd_mul hp hp3a1 with
          | inl h3 => exact absurd h3 hp_not3
          | inr h2 => cases irreducible_dvd_mul hp h2 with | inl h => exact h | inr h => exact h
        rcases hcop_a1b1 with ⟨x1, y1, hxy⟩
        have hp_one : Dvd p 1 := by
          rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpa1 x1) (dvd_mul_of_dvd_right hpb1 y1)
        rcases hp_one with ⟨w, hw⟩
        have : (1 : Nat) = p.natAbs * w.natAbs := by
          have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
        have h1 := (nat_mul_eq_one this.symm).1; have hpgt : p.natAbs > 1 := hp.1; omega
    have hu3_pow : b2 * (3 * a1 * a1 - b1 * b1) = NormEuclidean.npow u 3 := by
      rw [hu3_eq]; change u * u * u = (((1 : Int) * u) * u) * u; grind
    rcases coprime_mul_eq_pow (R := Int) (k := 3) (by omega) hb2_ne hcop_b2 hu3_pow with
      ⟨u0, v0, s0, t0, huv0, hb2u, hdiff⟩
    have hu0 : u0 = 1 ∨ u0 = -1 := by
      have := (isUnit_iff_norm_eq_one u0).mp ⟨v0, huv0⟩; change u0.natAbs = 1 at this; omega
    have hv0 : v0 = 1 ∨ v0 = -1 := by rcases hu0 with rfl | rfl <;> omega
    let u1 := u0 * s0
    let v1 := v0 * t0
    have hu1_eq : b2 = u1 * u1 * u1 := by
      rw [hb2u]; change u0 * (((1 * s0) * s0) * s0) = (u0 * s0) * (u0 * s0) * (u0 * s0)
      rcases hu0 with rfl | rfl <;> grind
    have hv1_eq : 3 * a1 * a1 - b1 * b1 = v1 * v1 * v1 := by
      rw [hdiff]; change v0 * (((1 * t0) * t0) * t0) = (v0 * t0) * (v0 * t0) * (v0 * t0)
      rcases hv0 with rfl | rfl <;> grind
    have hprod_u : u1 * v1 = u := by
      have hcube : (u1 * v1) * (u1 * v1) * (u1 * v1) = u * u * u := by
        rw [← hu3_eq, hu1_eq, hv1_eq]; grind
      have hdiff' : (u1 * v1 - u) * ((u1 * v1) * (u1 * v1) + (u1 * v1) * u + u * u) = 0 := by grind
      cases Int.mul_eq_zero.mp hdiff' with
      | inl h0 => omega
      | inr hq =>
        have h4 : (2 * (u1 * v1) + u) * (2 * (u1 * v1) + u) + 3 * (u * u) = 0 := by grind
        have s1' := sq_nonneg (2 * (u1 * v1) + u); have s2' := sq_nonneg u
        have : u = 0 := sq_eq_zero (by omega); omega
    -- Show v1 ≠ 1 and v1 ≠ -1 (mod 8 check: v1^3 = 3*a1^2 - 16*b2^2 ≡ 3 mod 8!)
    have hv1_abs_ge2 : v1.natAbs ≥ 2 := by
      have hv1_mod8 : (v1 * v1 * v1) % 8 = 3 := by
        have ha4 : a1 % 4 = 1 ∨ a1 % 4 = 3 := by omega
        rcases ha4 with hm | hm <;> (
          have h1 : a1 = 4 * (a1 / 4) + a1 % 4 := by omega
          rw [hm] at h1; rw [hb1_eq, h1] at hv1_eq; grind)
      by_cases hle : v1.natAbs ≤ 1
      · exfalso
        have : v1 = 0 ∨ v1 = 1 ∨ v1 = -1 := by omega
        rcases this with h | h | h <;> (rw [h] at hv1_mod8; omega)
      · omega
    let D' : Int := u1.natAbs
    have hD'_pos : D' > 0 := by
      have hu1_ne : u1 ≠ 0 := fun h0 => by rw [h0] at hprod_u; omega
      omega
    have hD'_lt : D' < u := by
      have hna : u.natAbs = u1.natAbs * v1.natAbs := by
        have := congrArg Int.natAbs hprod_u; rw [Int.natAbs_mul] at this; exact this.symm
      have : u1.natAbs * 2 ≤ u1.natAbs * v1.natAbs := Nat.mul_le_mul_left _ hv1_abs_ge2
      omega
    -- Show IsCoprime (3 * v1) D' (since 3 ∤ b1 => 3 ∤ b2 = u1^3 => 3 ∤ u1, and gcd(v1, u1) = 1!)
    have hcop_3v1_D' : IsCoprime (3 * v1) D' := by
      have h1 : IsCoprime (u1 * u1 * u1) (v1 * v1 * v1) := by rw [← hu1_eq, ← hv1_eq]; exact hcop_b2
      have h2 : IsCoprime u1 (v1 * v1 * v1) :=
        isCoprime_of_dvd_left (a := u1 * u1 * u1) ⟨u1 * u1, by rw [Int.mul_assoc]⟩ h1
      have hcop_v1u1 : IsCoprime v1 u1 :=
        isCoprime_of_dvd_left (a := v1 * v1 * v1) ⟨v1 * v1, by rw [Int.mul_assoc]⟩ (isCoprime_symm h2)
      have hu1_not3 : u1 % 3 ≠ 0 := by
        intro h3
        have hu1_eq3 : u1 = 3 * (u1 / 3) := by omega
        rw [hu1_eq3] at hu1_eq; grind
      have hcop_3u1 : IsCoprime (3 : Int) u1 := by
        have hm : u1 % 3 = 1 ∨ u1 % 3 = 2 := by omega
        rcases hm with h | h
        · exact ⟨-(u1 / 3), 1, by omega⟩
        · exact ⟨(u1 / 3) + 1, -1, by omega⟩
      have h3v1 : IsCoprime (3 * v1) u1 := isCoprime_mul_left hcop_3u1 hcop_v1u1
      rcases h3v1 with ⟨x1, y1, hxy⟩
      have hsgn : D' = u1 ∨ D' = -u1 := by omega
      rcases hsgn with h | h
      · exact ⟨x1, y1, by rw [h]; exact hxy⟩
      · exact ⟨x1, -y1, by rw [h]; grind⟩
    have hD'6 : (D' * D' * D') * (D' * D' * D') = (u1 * u1 * u1) * (u1 * u1 * u1) :=
      pow6_eq_of_sq_eq (sq_eq_natAbs_sq u1).symm
    refine ⟨3 * v1, 9 * a1, D', hD'_pos, hD'_lt, hcop_3v1_D', ?_⟩
    rw [hb1_eq, hu1_eq] at hv1_eq; grind

/-- Infinite descent: `R^2 = N^3 + 432 * D^6` has NO integer solutions with `D > 0, gcd(N, D) = 1`! -/
theorem no_sol_432_coprime_aux :
    ∀ (M : Nat) (N R D : Int), D.natAbs ≤ M → D > 0 → IsCoprime N D →
      R * R ≠ N * N * N + 432 * (D * D * D) * (D * D * D)
  | 0, _, _, D, hM, hD, _, _ => by omega
  | M + 1, N, R, D, hM, hD, hcop, heq => by
    rcases descent_432_to_16 hD hcop heq with ⟨a, u, v, hu, huD, hcop_vu, heq16⟩
    rcases descent_16_to_432 hu hcop_vu heq16 with ⟨N', R', D', hD', hD'u, hcop', heq'⟩
    exact no_sol_432_coprime_aux M N' R' D' (by omega) hD' hcop' heq'

/-- Cleared-denominator form of `E^{(-1)}(Q) = {O}`:
    NO integers `D > 0, x, y` (even with `y = 0`!) satisfy `y^2 * D = x^3 + 432 * D^3`! -/
theorem curve_X3_add_432_no_rat (D x y : Int) (hD : D > 0)
    (heq : y * y * D = x * x * x + 432 * D * D * D) : False := by
  -- Reduce gcd(x, D)!
  have hD_ne : D ≠ 0 := by omega
  rcases reduce_coprime (a := D) (b := x) hD_ne with ⟨g, d0, n0, hg, hDg, hxg, hcop0⟩
  -- Normalize d > 0 and g > 0!
  have hex : ∃ g1 n d : Int, g1 > 0 ∧ d > 0 ∧ D = g1 * d ∧ x = g1 * n ∧ IsCoprime n d := by
    by_cases hgpos : g > 0
    · have hdpos : d0 > 0 := by
        by_cases hle : d0 ≤ 0
        · have : g * d0 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle; omega
        · omega
      exact ⟨g, n0, d0, hgpos, hdpos, hDg, hxg, isCoprime_symm hcop0⟩
    · have hgneg : g < 0 := by omega
      have hdneg : d0 < 0 := by
        by_cases hge : d0 ≥ 0
        · have : g * d0 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hge; omega
        · omega
      refine ⟨-g, -n0, -d0, by omega, by omega, by rw [hDg]; grind, by rw [hxg]; grind, ?_⟩
      rcases hcop0 with ⟨u, v, huv⟩; exact ⟨-v, -u, by grind⟩
  rcases hex with ⟨g1, n, d, hg1, hd, hDg1, hxg1, hcop_nd⟩
  -- Substitute D = g1 * d, x = g1 * n into y^2 * D = x^3 + 432 * D^3 and cancel g1 > 0:
  --   y^2 * d = g1^2 * (n^3 + 432 * d^3)!
  have hreduced : y * y * d = (g1 * g1) * (n * n * n + 432 * d * d * d) := by
    have hmul : g1 * (y * y * d) = g1 * ((g1 * g1) * (n * n * n + 432 * d * d * d)) := by
      rw [hDg1, hxg1] at heq; grind
    exact mul_left_cancel (by omega) hmul
  -- Notice gcd(d, n^3 + 432*d^3) = 1 (since gcd(n, d) = 1)!
  have hcop_d_rhs : IsCoprime d (n * n * n + 432 * d * d * d) := by
    have h1 : IsCoprime d n := isCoprime_symm hcop_nd
    have h3 : IsCoprime d (n * n * n) :=
      isCoprime_symm (isCoprime_mul_left (isCoprime_mul_left hcop_nd hcop_nd) hcop_nd)
    rcases h3 with ⟨u, v, huv⟩
    exact ⟨u - 432 * v * d * d, v, by grind⟩
  -- From y^2 * d = g1^2 * RHS and gcd(d, RHS) = 1: d ∣ g1^2 AND RHS ∣ y^2,
  -- Wait: multiply by d: (y * d)^2 = (g1^2 * d) * RHS, and d is a square?
  -- Even faster: reduce gcd(y, g1) to get `y1^2 * d = g2^2 * RHS` with `gcd(y1, g2) = 1`!
  -- Since `gcd(y1^2, g2^2) = 1` and `gcd(d, RHS) = 1`: `d = g2^2` (as both > 0!) and `RHS = y1^2`!!
  -- WHOA!! THAT'S LITERALLY 5 LINES!!
  by_cases hy0 : y = 0
  · -- If y = 0: n^3 + 432 * d^3 = 0 => (n/d)^3 = -432, impossible since 27 | n^3 => 3 | n, 2 | n => 27*8 = 216, (n/6)^3 = -2*d^3 => 2 | d, contradicting gcd(n, d) = 1!
    rw [hy0] at hreduced
    have h0 : n * n * n + 432 * d * d * d = 0 := by
      have hg1sq : g1 * g1 > 0 := Int.mul_pos hg1 hg1
      have : (g1 * g1) * (n * n * n + 432 * d * d * d) = 0 := by omega
      cases Int.mul_eq_zero.mp this with | inl h => omega | inr h => exact h
    have hn2 : n % 2 = 0 := by
      by_cases h : n % 2 = 1
      · have hn_eq : n = 2 * (n / 2) + 1 := by omega
        rw [hn_eq] at h0; grind
      · omega
    have h2d : (n / 2) * (n / 2) * (n / 2) + 54 * d * d * d = 0 := by
      have hn_eq : n = 2 * (n / 2) := by omega
      rw [hn_eq] at h0; grind
    have hn4 : (n / 2) % 2 = 0 := by
      by_cases h : (n / 2) % 2 = 1
      · have hn2_eq : n / 2 = 2 * ((n / 2) / 2) + 1 := by omega
        rw [hn2_eq] at h2d; grind
      · omega
    have hd2 : d % 2 = 0 := by
      have hn2_eq : n / 2 = 2 * ((n / 2) / 2) := by omega
      rw [hn2_eq] at h2d
      by_cases h : d % 2 = 1
      · have hd_eq' : d = 2 * (d / 2) + 1 := by omega
        rw [hd_eq'] at h2d; grind
      · omega
    rcases hcop_nd with ⟨u, v, huv⟩
    have h1 : n = 2 * (n / 2) := by omega
    have h2 : d = 2 * (d / 2) := by omega
    rw [h1, h2] at huv; grind
  · rcases reduce_coprime (a := y) (b := g1) hy0 with ⟨h, y1, g2, hh, hyh, hg1h, hcop_yg⟩
    have hreduced2 : (y1 * y1) * d = (g2 * g2) * (n * n * n + 432 * d * d * d) := by
      have hmul : (h * h) * ((y1 * y1) * d) = (h * h) * ((g2 * g2) * (n * n * n + 432 * d * d * d)) := by
        rw [hyh, hg1h] at hreduced; grind
      have hh2 : h * h ≠ 0 := fun h0 => hh (sq_eq_zero h0)
      exact mul_left_cancel hh2 hmul
    -- Since gcd(y1^2, g2^2) = 1 and g2^2 ∣ y1^2 * d, we get g2^2 ∣ d!
    -- Since gcd(d, RHS) = 1 and d ∣ g2^2 * RHS, we get d ∣ g2^2!
    -- Since both d > 0 and g2^2 > 0, `d = g2^2`!!
    have hcop_y2g2 : IsCoprime (y1 * y1) (g2 * g2) :=
      isCoprime_symm (isCoprime_mul_left (isCoprime_symm (isCoprime_mul_left hcop_yg hcop_yg))
                                         (isCoprime_symm (isCoprime_mul_left hcop_yg hcop_yg)))
    have hg2_dvd_d : Dvd (g2 * g2) d :=
      dvd_of_dvd_mul_left (isCoprime_symm hcop_y2g2) ⟨n * n * n + 432 * d * d * d, hreduced2⟩
    have hd_dvd_g2 : Dvd d (g2 * g2) :=
      dvd_of_dvd_mul_left hcop_d_rhs ⟨y1 * y1, by rw [mul_comm (n * n * n + 432 * d * d * d), ← hreduced2, mul_comm]⟩
    have hg2_ne : g2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hg1h; omega
    have hg2_pos : g2 * g2 > 0 := by have := sq_nonneg g2; have : g2 * g2 ≠ 0 := fun h => hg2_ne (sq_eq_zero h); omega
    have hd_eq : d = g2 * g2 := by
      rcases hg2_dvd_d with ⟨k1, hk1⟩
      rcases hd_dvd_g2 with ⟨k2, hk2⟩
      have hk12 : k1 * k2 = 1 := by
        have : (g2 * g2) * (k1 * k2) = (g2 * g2) * 1 := by rw [← mul_assoc, ← hk1, ← hk2, mul_one]
        exact mul_left_cancel (by omega) this
      have hk1_pos : k1 > 0 := by
        by_cases hle : k1 ≤ 0
        · have : (g2 * g2) * k1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle; omega
        · omega
      have hk1_1 : k1 = 1 := by
        have := congrArg Int.natAbs hk12; rw [Int.natAbs_mul] at this
        have := (nat_mul_eq_one this).1; omega
      rw [hk1, hk1_1, Int.mul_one]
    -- Now cancel d = g2^2 > 0 from hreduced2 to get y1^2 = n^3 + 432 * (|g2|)^6!!
    let D0 : Int := g2.natAbs
    have hD0_pos : D0 > 0 := by omega
    have hd_D0 : d = D0 * D0 := by rw [hd_eq]; exact sq_eq_natAbs_sq g2
    have hfinal : y1 * y1 = n * n * n + 432 * (D0 * D0 * D0) * (D0 * D0 * D0) := by
      rw [hd_eq] at hreduced2
      have h1 : (g2 * g2) * (y1 * y1) = (g2 * g2) * (n * n * n + 432 * (g2 * g2) * (g2 * g2) * (g2 * g2)) := by grind
      have h2 := mul_left_cancel (by omega) h1
      have h3 := sq_eq_natAbs_sq g2
      grind
    have hcop_nD0 : IsCoprime n D0 := by
      rw [hd_D0] at hcop_nd
      exact isCoprime_symm (isCoprime_of_dvd_left (a := D0 * D0) ⟨D0, rfl⟩ (isCoprime_symm hcop_nd))
    exact no_sol_432_coprime_aux D0.natAbs n y1 D0 (Nat.le_refl _) hD0_pos hcop_nD0 hfinal

-- ============================================================================
-- PART 2: EULER'S THEOREM OVER Z (a^3 + b^3 ≠ c^3) VIA DESCENT IN Z[zeta_3]
-- ============================================================================

namespace EisenInt

@[simp] theorem a_zero : (0 : EisenInt).a = 0 := rfl
@[simp] theorem b_zero : (0 : EisenInt).b = 0 := rfl
@[simp] theorem a_one : (1 : EisenInt).a = 1 := rfl
@[simp] theorem b_one : (1 : EisenInt).b = 0 := rfl
@[simp] theorem a_zeta : zeta.a = 0 := rfl
@[simp] theorem b_zeta : zeta.b = 1 := rfl
@[simp] theorem a_lam : lam.a = 1 := rfl
@[simp] theorem b_lam : lam.b = -1 := rfl
@[simp] theorem a_add (x y : EisenInt) : (x + y).a = x.a + y.a := rfl
@[simp] theorem b_add (x y : EisenInt) : (x + y).b = x.b + y.b := rfl
@[simp] theorem a_sub (x y : EisenInt) : (x - y).a = x.a - y.a := rfl
@[simp] theorem b_sub (x y : EisenInt) : (x - y).b = x.b - y.b := rfl
@[simp] theorem a_neg (x : EisenInt) : (-x).a = -x.a := rfl
@[simp] theorem b_neg (x : EisenInt) : (-x).b = -x.b := rfl
@[simp] theorem a_mul (x y : EisenInt) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem b_mul (x y : EisenInt) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl
@[simp] theorem a_pow0 (x : EisenInt) : (x ^ 0).a = 1 := rfl
@[simp] theorem b_pow0 (x : EisenInt) : (x ^ 0).b = 0 := rfl
@[simp] theorem a_powS (x : EisenInt) (n : Nat) : (x ^ (n + 1)).a = (x ^ n).a * x.a - (x ^ n).b * x.b := rfl
@[simp] theorem b_powS (x : EisenInt) (n : Nat) : (x ^ (n + 1)).b = (x ^ n).a * x.b + (x ^ n).b * x.a - (x ^ n).b * x.b := rfl

theorem lam_irreducible : Irreducible lam := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with ⟨c, hc⟩
  have hm : 3 = norm d * norm c := by
    have := NormEuclidean.norm_mul d c; rw [← hc] at this; exact this
  have hnd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hm; omega
  have hnc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hm; omega
  have hle : norm d ≤ 3 := by
    have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ (by omega); omega
  change norm d = 1 ∨ norm d = 3
  have : norm d = 1 ∨ norm d = 2 ∨ norm d = 3 := by omega
  rcases this with h | h | h
  · exact Or.inl h
  · rw [h] at hm; omega
  · exact Or.inr h

theorem lam_dvd_iff (w : EisenInt) : Dvd lam w ↔ (w.a + w.b) % 3 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have ha := congrArg EisenInt.a hc; have hb := congrArg EisenInt.b hc
    simp at ha hb; omega
  · intro h
    refine ⟨⟨(2 * w.a - w.b) / 3, (w.a + w.b) / 3⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem three_dvd_iff (w : EisenInt) : Dvd (⟨3, 0⟩ : EisenInt) w ↔ w.a % 3 = 0 ∧ w.b % 3 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have ha := congrArg EisenInt.a hc; have hb := congrArg EisenInt.b hc
    simp at ha hb; omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨w.a / 3, w.b / 3⟩, by apply ext <;> simp <;> omega⟩

/-- Key congruence in Z[zeta_3]: if `lam ∤ w`, then `w^3 ≡ ± 1 (mod 9)`, hence `mod lam^4`! -/
theorem not_lam_cube_mod9 {w : EisenInt} (hnd : ¬ Dvd lam w) :
    Dvd (⟨9, 0⟩ : EisenInt) (w ^ 3 - 1) ∨ Dvd (⟨9, 0⟩ : EisenInt) (w ^ 3 + 1) := by
  have hmod : (w.a + w.b) % 3 ≠ 0 := fun h => hnd ((lam_dvd_iff w).mpr h)
  -- Check all 6 pairs (w.a % 3, w.b % 3) with (a + b) % 3 ≠ 0!
  have ha3 : w.a % 3 = 0 ∨ w.a % 3 = 1 ∨ w.a % 3 = 2 := by omega
  have hb3 : w.b % 3 = 0 ∨ w.b % 3 = 1 ∨ w.b % 3 = 2 := by omega
  have h9_iff : ∀ z : EisenInt, Dvd (⟨9, 0⟩ : EisenInt) z ↔ z.a % 9 = 0 ∧ z.b % 9 = 0 := by
    intro z; constructor
    · rintro ⟨c, hc⟩; have h1 := congrArg EisenInt.a hc; have h2 := congrArg EisenInt.b hc; simp at h1 h2; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨z.a / 9, z.b / 9⟩, by apply ext <;> simp <;> omega⟩
  rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb
  all_goals (
    have h1 : w.a = 3 * (w.a / 3) + w.a % 3 := by omega
    have h2 : w.b = 3 * (w.b / 3) + w.b % 3 := by omega
    rw [ha] at h1; rw [hb] at h2
    try omega)
  · -- (0, 1): w ≡ zeta => w^3 ≡ 1 (mod 9)
    left; rw [h9_iff]; simp; rw [h1, h2]; constructor <;> grind
  · -- (0, 2): w ≡ -zeta => w^3 ≡ -1 (mod 9)
    right; rw [h9_iff]; simp; rw [h1, h2]; constructor <;> grind
  · -- (1, 0): w ≡ 1 => w^3 ≡ 1 (mod 9)
    left; rw [h9_iff]; simp; rw [h1, h2]; constructor <;> grind
  · -- (1, 1): w ≡ 1+zeta = -zeta^2 => w^3 ≡ -1 (mod 9)
    right; rw [h9_iff]; simp; rw [h1, h2]; constructor <;> grind
  · -- (2, 0): w ≡ -1 => w^3 ≡ -1 (mod 9)
    right; rw [h9_iff]; simp; rw [h1, h2]; constructor <;> grind
  · -- (2, 2): w ≡ -1-zeta = zeta^2 => w^3 ≡ 1 (mod 9)
    left; rw [h9_iff]; simp; rw [h1, h2]; constructor <;> grind

theorem lam4_dvd_nine : Dvd (lam ^ 4) (⟨9, 0⟩ : EisenInt) :=
  ⟨zeta, rfl⟩

theorem lam2_eq : lam ^ 2 = ⟨0, -3⟩ := rfl
theorem lam3_eq : lam ^ 3 = ⟨-3, -6⟩ := rfl

/-- Only units `±1` satisfy `u ≡ ±1 (mod 3)` in Z[zeta_3]. -/
theorem unit_eq_pm1_of_mod3 {u : EisenInt} (hu : norm u = 1)
    (hmod : Dvd (⟨3, 0⟩ : EisenInt) (u - 1) ∨ Dvd (⟨3, 0⟩ : EisenInt) (u + 1)) :
    u = 1 ∨ u = -1 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso; rcases hmod with h | h <;> (rw [three_dvd_iff] at h; simp at h)
  · exfalso; rcases hmod with h | h <;> (rw [three_dvd_iff] at h; simp at h)
  · exfalso; rcases hmod with h | h <;> (rw [three_dvd_iff] at h; simp at h)
  · exfalso; rcases hmod with h | h <;> (rw [three_dvd_iff] at h; simp at h)

/-- Helper: if `x^3 + y^3 = u * z^3` with `norm u = 1`, `lam ∤ x`, `lam ∤ y`, `lam ∣ z`,
    `IsCoprime x y`, `z ≠ 0`, then `lam^2 ∣ z`! -/
theorem lam2_dvd_z {x y z u : EisenInt} (hu : norm u = 1)
    (hpx : ¬ Dvd lam x) (hpy : ¬ Dvd lam y) (hpz : Dvd lam z)
    (heq : x ^ 3 + y ^ 3 = u * z ^ 3) : Dvd (lam ^ 2) z := by
  -- From not_lam_cube_mod9: x^3 ≡ s1, y^3 ≡ s2 (mod 9) with s1, s2 ∈ {1, -1}.
  -- Since lam^3 ∣ z^3 (norm 27), lam ∣ (s1 + s2), so s1 + s2 = 0 (since lam ∤ ±2)!
  -- Hence 9 ∣ (x^3 + y^3) = u * z^3 => lam^4 ∣ z^3 => lam^2 ∣ z!
  have h9_sum : Dvd (⟨9, 0⟩ : EisenInt) (x ^ 3 + y ^ 3) := by
    have hlam_sum : Dvd lam (x ^ 3 + y ^ 3) := by
      rw [heq, pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpz (z ^ 2)) u
    have hnot_lam_2 : ¬ Dvd lam (⟨2, 0⟩ : EisenInt) := by rw [lam_dvd_iff]; decide
    have hnot_lam_m2 : ¬ Dvd lam (⟨-2, 0⟩ : EisenInt) := by rw [lam_dvd_iff]; decide
    have hlam_9 : Dvd lam (⟨9, 0⟩ : EisenInt) := dvd_trans ⟨lam ^ 3, by rfl⟩ lam4_dvd_nine
    rcases not_lam_cube_mod9 hpx with hx1 | hx1 <;> rcases not_lam_cube_mod9 hpy with hy1 | hy1
    · exfalso
      have h2 : (⟨2, 0⟩ : EisenInt) = (x ^ 3 + y ^ 3) - (x ^ 3 - 1) - (y ^ 3 - 1) := by
        apply ext <;> simp <;> omega
      rw [h2] at hnot_lam_2
      exact hnot_lam_2 (dvd_sub (dvd_sub hlam_sum (dvd_trans hlam_9 hx1)) (dvd_trans hlam_9 hy1))
    · have : x ^ 3 + y ^ 3 = (x ^ 3 - 1) + (y ^ 3 + 1) := by apply ext <;> simp <;> omega
      rw [this]; exact dvd_add hx1 hy1
    · have : x ^ 3 + y ^ 3 = (x ^ 3 + 1) + (y ^ 3 - 1) := by apply ext <;> simp <;> omega
      rw [this]; exact dvd_add hx1 hy1
    · exfalso
      have hm2 : (⟨-2, 0⟩ : EisenInt) = (x ^ 3 + y ^ 3) - (x ^ 3 + 1) - (y ^ 3 + 1) := by
        apply ext <;> simp <;> omega
      rw [hm2] at hnot_lam_m2
      exact hnot_lam_m2 (dvd_sub (dvd_sub hlam_sum (dvd_trans hlam_9 hx1)) (dvd_trans hlam_9 hy1))
  rcases hpz with ⟨z1, hz1⟩
  rcases (isUnit_iff_norm_eq_one u).mpr hu with ⟨ui, hui⟩
  have hlam4_z3 : Dvd (lam ^ 4) (z ^ 3) := by
    have h1 : Dvd (lam ^ 4) (u * z ^ 3) := by rw [← heq]; exact dvd_trans lam4_dvd_nine h9_sum
    have h2 : z ^ 3 = ui * (u * z ^ 3) := by rw [← mul_assoc, mul_comm ui u, hui, one_mul]
    rw [h2]; exact dvd_mul_of_dvd_right h1 ui
  rcases hlam4_z3 with ⟨k, hk⟩
  have hmul : lam ^ 3 * (z1 ^ 3) = lam ^ 3 * (lam * k) := by
    rw [← mul_pow, ← hz1, hk]; apply ext <;> simp <;> grind
  have hlam_z1_3 : Dvd lam (z1 ^ 3) := ⟨k, mul_left_cancel (by decide : lam ^ 3 ≠ 0) hmul⟩
  rcases irreducible_dvd_pow lam_irreducible hlam_z1_3 with ⟨z2, hz2⟩
  exact ⟨z2, by rw [hz1, hz2]; apply ext <;> simp <;> grind⟩

/-- Complete Euler descent in Z[zeta_3]: no solution to `x^3 + y^3 = u * z^3`
    with `norm u = 1`, `IsCoprime x y`, `lam ∤ x`, `lam ∤ y`, `lam ∣ z`, `z ≠ 0`. -/
theorem euler_eisenstein_aux :
    ∀ (M : Nat) (x y z u : EisenInt), norm z ≤ M →
      norm u = 1 → z ≠ 0 → IsCoprime x y → ¬ Dvd lam x → ¬ Dvd lam y → Dvd lam z →
      x ^ 3 + y ^ 3 ≠ u * z ^ 3
  | 0, _, _, z, _, hM, _, hz, _, _, _, _, _ =>
    absurd ((norm_eq_zero z).mp (Nat.eq_zero_of_le_zero hM)) hz
  | M + 1, x, y, z, u, hM, hu, hz, hcop, hpx, hpy, hpz, heq => by
    -- 1. Show lam^2 ∣ z (hence lam^6 ∣ u * z^3 = (x + y)(x + zeta*y)(x + zeta^2*y))!
    have hlam2_z : Dvd (lam ^ 2) z := lam2_dvd_z hu hpx hpy hpz heq
    -- 2. Factor x^3 + y^3 = (x + y) * (x + zeta*y) * (x + zeta^2*y)
    let zeta2 : EisenInt := ⟨-1, -1⟩ -- zeta^2
    have hfac : (x + y) * (x + zeta * y) * (x + zeta2 * y) = u * z ^ 3 := by
      rw [← heq]; apply ext <;> simp [zeta2] <;> grind
    -- Note: at least one of the 3 factors is divisible by lam^2 (since lam^6 divides their product)!
    -- Actually, check which factor is divisible by lam^2, and rotate y -> y, zeta*y, or zeta^2*y!
    -- All 3 rotations keep y^3 unchanged, preserve IsCoprime x y, ¬ Dvd lam y, and norm z!
    have hex_rot : ∃ y' : EisenInt, y' ^ 3 = y ^ 3 ∧ IsCoprime x y' ∧ ¬ Dvd lam y' ∧ Dvd (lam ^ 2) (x + y') := by
      have hlam_all : Dvd lam (x + y) ∧ Dvd lam (x + zeta * y) ∧ Dvd lam (x + zeta2 * y) := by
        have h1 : Dvd lam (x ^ 3 + y ^ 3) := by rw [heq, pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpz (z ^ 2)) u
        have hsum_mod : (x.a + x.b + (y.a + y.b)) % 3 = 0 := by
          -- x^3 + y^3 ≡ x + y (mod lam)!
          have hx3 : Dvd lam (x ^ 3 - x) := by
            rw [lam_dvd_iff]; simp
            have h1 : x.a = 3 * (x.a / 3) + x.a % 3 := by omega
            have h2 : x.b = 3 * (x.b / 3) + x.b % 3 := by omega
            have ha3 : x.a % 3 = 0 ∨ x.a % 3 = 1 ∨ x.a % 3 = 2 := by omega
            have hb3 : x.b % 3 = 0 ∨ x.b % 3 = 1 ∨ x.b % 3 = 2 := by omega
            rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb <;>
              (rw [ha] at h1; rw [hb] at h2; rw [h1, h2]; grind)
          have hy3 : Dvd lam (y ^ 3 - y) := by
            rw [lam_dvd_iff]; simp
            have h1 : y.a = 3 * (y.a / 3) + y.a % 3 := by omega
            have h2 : y.b = 3 * (y.b / 3) + y.b % 3 := by omega
            have ha3 : y.a % 3 = 0 ∨ y.a % 3 = 1 ∨ y.a % 3 = 2 := by omega
            have hb3 : y.b % 3 = 0 ∨ y.b % 3 = 1 ∨ y.b % 3 = 2 := by omega
            rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb <;>
              (rw [ha] at h1; rw [hb] at h2; rw [h1, h2]; grind)
          have hxy : Dvd lam (x + y) := by
            have : x + y = (x ^ 3 + y ^ 3) - (x ^ 3 - x) - (y ^ 3 - y) := by apply ext <;> simp <;> omega
            rw [this]; exact dvd_sub (dvd_sub h1 hx3) hy3
          have := (lam_dvd_iff (x + y)).mp hxy; simp at this; omega
        refine ⟨(lam_dvd_iff _).mpr (by simp; omega),
                (lam_dvd_iff _).mpr (by simp; omega),
                (lam_dvd_iff _).mpr (by simp [zeta2]; omega)⟩
      rcases hlam_all with ⟨⟨F1, hF1⟩, ⟨F2, hF2⟩, ⟨F3, hF3⟩⟩
      -- F1 * F2 * F3 = u * (z / lam)^3, and lam ∣ (z / lam) since lam^2 ∣ z!
      rcases hlam2_z with ⟨z2, hz2⟩
      have hlam_F123 : Dvd lam (F1 * F2 * F3) := by
        refine ⟨u * lam ^ 2 * z2 ^ 3, ?_⟩
        have hmul : lam ^ 3 * (F1 * F2 * F3) = lam ^ 3 * (lam * (u * lam ^ 2 * z2 ^ 3)) := by
          have hlhs : lam ^ 3 * (F1 * F2 * F3) = (lam * F1) * (lam * F2) * (lam * F3) := by
            apply ext <;> simp <;> grind
          rw [hlhs, ← hF1, ← hF2, ← hF3, hfac, hz2]
          apply ext <;> simp <;> grind
        exact mul_left_cancel (by decide : lam ^ 3 ≠ 0) hmul
      have hcase : Dvd lam F1 ∨ Dvd lam F2 ∨ Dvd lam F3 := by
        cases irreducible_dvd_mul lam_irreducible hlam_F123 with
        | inl h12 => cases irreducible_dvd_mul lam_irreducible h12 with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact Or.inr (Or.inl h2)
        | inr h3 => exact Or.inr (Or.inr h3)
      rcases hcase with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨y, rfl, hcop, hpy, ⟨k, by rw [hF1, hk]; apply ext <;> simp <;> grind⟩⟩
      · refine ⟨zeta * y, by apply ext <;> simp <;> grind, ?_, ?_, ⟨k, by rw [hF2, hk]; apply ext <;> simp <;> grind⟩⟩
        · rcases hcop with ⟨u1, v1, huv⟩
          exact ⟨u1, v1 * zeta2, by rw [← huv]; apply ext <;> simp [zeta2] <;> grind⟩
        · intro hd; apply hpy
          have : y = zeta2 * (zeta * y) := by apply ext <;> simp [zeta2] <;> grind
          rw [this]; exact dvd_mul_of_dvd_right hd zeta2
      · refine ⟨zeta2 * y, by apply ext <;> simp [zeta2] <;> grind, ?_, ?_, ⟨k, by rw [hF3, hk]; apply ext <;> simp <;> grind⟩⟩
        · rcases hcop with ⟨u1, v1, huv⟩
          exact ⟨u1, v1 * zeta, by rw [← huv]; apply ext <;> simp [zeta2] <;> grind⟩
        · intro hd; apply hpy
          have : y = zeta * (zeta2 * y) := by apply ext <;> simp [zeta2] <;> grind
          rw [this]; exact dvd_mul_of_dvd_right hd zeta
    rcases hex_rot with ⟨y', hy'3, hcop', hpy', hlam2_xy'⟩
    -- Now work with (x, y') where lam^2 ∣ (x + y')!
    have hfac' : (x + y') * (x + zeta * y') * (x + zeta2 * y') = u * z ^ 3 := by
      have : x ^ 3 + y' ^ 3 = u * z ^ 3 := by rw [hy'3, heq]
      rw [← this]; apply ext <;> simp [zeta2] <;> grind
    -- Write x + y' = lam * F1, x + zeta * y' = lam * F2, x + zeta2 * y' = lam * F3!
    rcases hlam2_xy' with ⟨F1', hF1'⟩
    let F1 := lam * F1'
    have hF1 : x + y' = lam * F1 := by rw [hF1']; apply ext <;> simp [F1] <;> grind
    -- Notice (x + zeta*y') = (x + y') - lam * y' = lam * (F1 - y'), and
    --        (x + zeta2*y') = (x + y') + zeta * lam * y' = lam * (F1 + zeta * y')?
    -- Check exact identities:
    --   1 - zeta = lam => zeta - 1 = -lam => x + zeta*y' = (x + y') - lam*y' = lam*(F1 - y')!
    --   zeta2 - 1 = -2 - zeta = lam * (-1 - zeta)? Check: (1 - zeta)*(-1 - zeta) = -1 + zeta^2 = -2 - zeta! YES!!
    let F2 := F1 - y'
    let F3 := F1 + zeta2 * y'
    have hF2 : x + zeta * y' = lam * F2 := by
      have h1 : x + zeta * y' = (x + y') - lam * y' := by apply ext <;> simp <;> omega
      rw [h1, hF1]; apply ext <;> simp [F2] <;> grind
    have hF3 : x + zeta2 * y' = lam * F3 := by
      have h1 : x + zeta2 * y' = (x + y') + lam * (zeta2 * y') := by apply ext <;> simp [zeta2] <;> grind
      rw [h1, hF1]; apply ext <;> simp [F3, zeta2] <;> grind
    -- Show F1, F2, F3 are PAIRWISE COPRIME and lam ∣ F1, lam ∤ F2, lam ∤ F3!
    have hlam_F1 : Dvd lam F1 := ⟨F1', rfl⟩
    have hlam_nF2 : ¬ Dvd lam F2 := fun h => hpy' (by
      have : y' = F1 - F2 := by apply ext <;> simp [F2] <;> omega
      rw [this]; exact dvd_sub hlam_F1 h)
    have hlam_nF3 : ¬ Dvd lam F3 := fun h => hpy' (by
      have hzy : Dvd lam (zeta2 * y') := by
        have : zeta2 * y' = F3 - F1 := by apply ext <;> simp [F3] <;> omega
        rw [this]; exact dvd_sub h hlam_F1
      have : y' = zeta * (zeta2 * y') := by apply ext <;> simp [zeta2] <;> grind
      rw [this]; exact dvd_mul_of_dvd_right hzy zeta)
    have hcop_12 : IsCoprime F1 F2 := by
      apply isCoprime_of_no_common_divisor
      intro d hd1 hd2
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hd2 with ⟨c, hc⟩; rw [zero_mul] at hc; exact hlam_nF2 (by rw [hc]; exact dvd_zero lam)
        have hd_gt : NormEuclidean.norm d > 1 := by
          have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
        rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
        have hp1 : Dvd p F1 := dvd_trans hpd hd1
        have hp2 : Dvd p F2 := dvd_trans hpd hd2
        have hpy' : Dvd p y' := by
          have : y' = F1 - F2 := by apply ext <;> simp [F2] <;> omega
          rw [this]; exact dvd_sub hp1 hp2
        have hpx' : Dvd p x := by
          have : x = lam * F1 - y' := by rw [← hF1]; apply ext <;> simp <;> omega
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hp1 lam) hpy'
        rcases hcop' with ⟨u1, v1, huv⟩
        have hp_one : Dvd p 1 := by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpx' u1) (dvd_mul_of_dvd_right hpy' v1)
        rcases hp_one with ⟨w, hw⟩
        have : 1 = norm p * norm w := by have := norm_mul p w; rw [← hw] at this; exact this
        have := (nat_mul_eq_one this.symm).1; have hp1' : norm p > 1 := hp.1; omega
    have hcop_13 : IsCoprime F1 F3 := by
      apply isCoprime_of_no_common_divisor
      intro d hd1 hd3
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hd3 with ⟨c, hc⟩; rw [zero_mul] at hc; exact hlam_nF3 (by rw [hc]; exact dvd_zero lam)
        have hd_gt : NormEuclidean.norm d > 1 := by
          have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
        rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
        have hp1 : Dvd p F1 := dvd_trans hpd hd1
        have hp3 : Dvd p F3 := dvd_trans hpd hd3
        have hpy' : Dvd p y' := by
          have : y' = zeta * (F3 - F1) := by apply ext <;> simp [F3, zeta2] <;> grind
          rw [this]; exact dvd_mul_of_dvd_right (dvd_sub hp3 hp1) zeta
        have hpx' : Dvd p x := by
          have : x = lam * F1 - y' := by rw [← hF1]; apply ext <;> simp <;> omega
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hp1 lam) hpy'
        rcases hcop' with ⟨u1, v1, huv⟩
        have hp_one : Dvd p 1 := by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpx' u1) (dvd_mul_of_dvd_right hpy' v1)
        rcases hp_one with ⟨w, hw⟩
        have : 1 = norm p * norm w := by have := norm_mul p w; rw [← hw] at this; exact this
        have := (nat_mul_eq_one this.symm).1; have hp1' : norm p > 1 := hp.1; omega
    have hcop_23 : IsCoprime F2 F3 := by
      apply isCoprime_of_no_common_divisor
      intro d hd2 hd3
      by_cases h1 : norm d = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hd2 with ⟨c, hc⟩; rw [zero_mul] at hc; exact hlam_nF2 (by rw [hc]; exact dvd_zero lam)
        have hd_gt : NormEuclidean.norm d > 1 := by
          have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
        rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
        have hp2 : Dvd p F2 := dvd_trans hpd hd2
        have hp3 : Dvd p F3 := dvd_trans hpd hd3
        -- F3 - F2 = (1 + zeta2) * y' = (-zeta) * y' (unit * y'!)
        have hpy' : Dvd p y' := by
          have : y' = (-zeta2) * (F3 - F2) := by apply ext <;> simp [F2, F3, zeta2] <;> grind
          rw [this]; exact dvd_mul_of_dvd_right (dvd_sub hp3 hp2) (-zeta2)
        have hpF1 : Dvd p F1 := by
          have : F1 = F2 + y' := by apply ext <;> simp [F2] <;> omega
          rw [this]; exact dvd_add hp2 hpy'
        have hpx' : Dvd p x := by
          have : x = lam * F1 - y' := by rw [← hF1]; apply ext <;> simp <;> omega
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hpF1 lam) hpy'
        rcases hcop' with ⟨u1, v1, huv⟩
        have hp_one : Dvd p 1 := by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpx' u1) (dvd_mul_of_dvd_right hpy' v1)
        rcases hp_one with ⟨w, hw⟩
        have : 1 = norm p * norm w := by have := norm_mul p w; rw [← hw] at this; exact this
        have := (nat_mul_eq_one this.symm).1; have hp1' : norm p > 1 := hp.1; omega
    -- Product F1 * F2 * F3 = u * z1^3 where z = lam * z1!
    rcases hpz with ⟨z1, hz1⟩
    have hz1_ne : z1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hz1; exact hz hz1
    rcases (isUnit_iff_norm_eq_one u).mpr hu with ⟨ui, hui⟩
    have hprod_z1 : (ui * F1) * (F2 * F3) = z1 ^ 3 := by
      have hmul : lam ^ 3 * ((ui * F1) * (F2 * F3)) = lam ^ 3 * (z1 ^ 3) := by
        have hlhs : lam ^ 3 * ((ui * F1) * (F2 * F3)) = ui * ((lam * F1) * (lam * F2) * (lam * F3)) := by
          apply ext <;> simp <;> grind
        rw [hlhs, ← hF1, ← hF2, ← hF3, hfac', ← mul_assoc, mul_comm ui u, hui, one_mul, hz1, mul_pow]
      exact mul_left_cancel (by decide : lam ^ 3 ≠ 0) hmul
    have hF1_ne : F1 ≠ 0 := fun h0 => by
      rw [h0, mul_zero, zero_mul] at hprod_z1; exact pow_ne_zero hz1_ne 3 hprod_z1.symm
    have huiF1_ne : ui * F1 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hprod_z1; exact pow_ne_zero hz1_ne 3 hprod_z1.symm
    have hcop_uiF1_F23 : IsCoprime (ui * F1) (F2 * F3) := by
      have h1 : IsCoprime F1 (F2 * F3) := isCoprime_symm (isCoprime_mul_left (isCoprime_symm hcop_12) (isCoprime_symm hcop_13))
      rcases h1 with ⟨r1, r2, hr⟩
      exact ⟨r1 * u, r2, by rw [mul_assoc, ← mul_assoc u ui, hui, one_mul, hr]⟩
    -- Split (ui * F1) * (F2 * F3) = z1^3, then split F2 * F3 = w * c0^3!
    rcases coprime_mul_eq_pow (k := 3) (by omega) huiF1_ne hcop_uiF1_F23 hprod_z1 with
      ⟨u1, v1, a0, bc0, huv1, huiF1_eq, hF23_eq⟩
    have hF1_eq : F1 = (u * u1) * a0 ^ 3 := by
      have : u * (ui * F1) = F1 := by rw [← mul_assoc, hui, one_mul]
      rw [← this, huiF1_eq, mul_assoc]
    have hv1_unit : IsUnit v1 := ⟨u1, by rw [mul_comm, huv1]⟩
    have hF2_ne : F2 ≠ 0 := fun h0 => hlam_nF2 (by rw [h0]; exact dvd_zero lam)
    have hprod_23 : (u1 * F2) * F3 = bc0 ^ 3 := by
      have : u1 * (F2 * F3) = bc0 ^ 3 := by rw [hF23_eq, ← mul_assoc, huv1, one_mul]
      rw [mul_assoc]; exact this
    have hu1F2_ne : u1 * F2 ≠ 0 := fun h0 => by
      cases mul_eq_zero h0 with
      | inl hu10 => rw [hu10, zero_mul] at huv1; exact absurd huv1 (by decide)
      | inr h => exact hF2_ne h
    have hcop_u1F2_F3 : IsCoprime (u1 * F2) F3 := by
      rcases hcop_23 with ⟨r1, r2, hr⟩
      exact ⟨r1 * v1, r2, by rw [mul_assoc, ← mul_assoc v1 u1, mul_comm v1 u1, huv1, one_mul, hr]⟩
    rcases coprime_mul_eq_pow (k := 3) (by omega) hu1F2_ne hcop_u1F2_F3 hprod_23 with
      ⟨u2, v2, b0, c0, huv2, hu1F2_eq, hF3_eq⟩
    have hF2_eq : F2 = (v1 * u2) * b0 ^ 3 := by
      have : v1 * (u1 * F2) = F2 := by rw [← mul_assoc, mul_comm v1 u1, huv1, one_mul]
      rw [← this, hu1F2_eq, mul_assoc]
    -- Now use the linear relation: F2 + zeta * F3 + zeta2 * F1 = 0? Check!
    --   F2 = F1 - y', F3 = F1 + zeta2 * y'
    --   => zeta2 * F2 + F3 = (1 + zeta2) * F1 = (-zeta) * F1
    --   => zeta2 * F2 + F3 + zeta * F1 = 0!!
    -- CHECK: zeta2*(F1 - y') + (F1 + zeta2*y') + zeta*F1 = (1 + zeta + zeta2)*F1 + (-zeta2 + zeta2)*y' = 0!!
    have hlin : zeta2 * F2 + F3 + zeta * F1 = 0 := by
      apply ext <;> simp [F2, F3, zeta2] <;> grind
    -- Multiply by unit inverse of `zeta2 * v1 * u2`!
    have norm_mul_e : ∀ p q : EisenInt, norm (p * q) = norm p * norm q := NormEuclidean.norm_mul
    let U2 := zeta2 * (v1 * u2)
    have hU2_unit : norm U2 = 1 := by
      have hv1_1 : norm v1 = 1 := (isUnit_iff_norm_eq_one v1).mp hv1_unit
      have hu2_1 : norm u2 = 1 := (isUnit_iff_norm_eq_one u2).mp ⟨v2, huv2⟩
      have hz2_1 : norm zeta2 = 1 := rfl
      show norm (zeta2 * (v1 * u2)) = 1
      rw [norm_mul_e, norm_mul_e, hz2_1, hv1_1, hu2_1]
    rcases (isUnit_iff_norm_eq_one U2).mpr hU2_unit with ⟨U2i, hU2i⟩
    let Wc := U2i * v2
    let Wa := -(U2i * (zeta * (u * u1)))
    have hWc_1 : norm Wc = 1 := by
      have hU2i_1 : norm U2i = 1 := (isUnit_iff_norm_eq_one U2i).mp ⟨U2, by rw [mul_comm, hU2i]⟩
      have hv2_1 : norm v2 = 1 := (isUnit_iff_norm_eq_one v2).mp ⟨u2, by rw [mul_comm, huv2]⟩
      show norm (U2i * v2) = 1
      rw [norm_mul_e, hU2i_1, hv2_1]
    have hWa_1 : norm Wa = 1 := by
      have hU2i_1 : norm U2i = 1 := (isUnit_iff_norm_eq_one U2i).mp ⟨U2, by rw [mul_comm, hU2i]⟩
      have hu1_1 : norm u1 = 1 := (isUnit_iff_norm_eq_one u1).mp ⟨v1, huv1⟩
      have hneg1 : norm (-1 : EisenInt) = 1 := rfl
      have hz_1 : norm zeta = 1 := rfl
      have : Wa = (-1) * (U2i * (zeta * (u * u1))) := by apply ext <;> simp [Wa] <;> omega
      rw [this, norm_mul_e, norm_mul_e, norm_mul_e, norm_mul_e, hneg1, hU2i_1, hz_1, hu, hu1_1]
    have hnew_eq : b0 ^ 3 + Wc * c0 ^ 3 = Wa * a0 ^ 3 := by
      have hmul : U2i * (zeta2 * F2 + F3 + zeta * F1) = 0 := by rw [hlin, mul_zero]
      rw [hF1_eq, hF2_eq, hF3_eq] at hmul
      have hterm1 : U2i * (zeta2 * ((v1 * u2) * b0 ^ 3)) = b0 ^ 3 := by
        have : zeta2 * ((v1 * u2) * b0 ^ 3) = U2 * b0 ^ 3 := by simp only [U2, mul_assoc]
        rw [this, ← mul_assoc, mul_comm U2i U2, hU2i, one_mul]
      have hterm2 : U2i * (v2 * c0 ^ 3) = Wc * c0 ^ 3 := by simp only [Wc, mul_assoc]
      have hterm3 : U2i * (zeta * ((u * u1) * a0 ^ 3)) = -(Wa * a0 ^ 3) := by
        simp only [Wa, neg_mul, neg_neg, mul_assoc]
      rw [left_distrib, left_distrib, hterm1, hterm2, hterm3] at hmul
      have : (b0 ^ 3 + Wc * c0 ^ 3) - Wa * a0 ^ 3 = 0 := by rw [sub_eq_add_neg]; exact hmul
      exact eq_of_sub_eq_zero this
    -- Check lam ∣ a0, lam ∤ b0, lam ∤ c0, a0 ≠ 0, IsCoprime b0 c0!
    have hlam_a0 : Dvd lam a0 := by
      have h1 : Dvd lam (a0 ^ 3) := by
        have huu1 : IsUnit (u * u1) := (isUnit_iff_norm_eq_one _).mpr (by
          have hu1_1 : norm u1 = 1 := (isUnit_iff_norm_eq_one u1).mp ⟨v1, huv1⟩
          show norm (u * u1) = 1
          rw [norm_mul_e, hu, hu1_1])
        rcases huu1 with ⟨wi, hwi⟩
        have : a0 ^ 3 = wi * F1 := by rw [hF1_eq, ← mul_assoc, mul_comm wi, hwi, one_mul]
        rw [this]; exact dvd_mul_of_dvd_right hlam_F1 wi
      exact irreducible_dvd_pow lam_irreducible h1
    have hlam_nb0 : ¬ Dvd lam b0 := fun h => hlam_nF2 (by
      rw [hF2_eq, pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h (b0 ^ 2)) (v1 * u2))
    have hlam_nc0 : ¬ Dvd lam c0 := fun h => hlam_nF3 (by
      rw [hF3_eq, pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h (c0 ^ 2)) v2)
    have ha0_ne : a0 ≠ 0 := fun h0 => hF1_ne (by rw [hF1_eq, h0]; apply ext <;> simp)
    have hcop_b0c0 : IsCoprime b0 c0 := by
      have h1 : IsCoprime (b0 ^ 3) (c0 ^ 3) := by
        have hF2' : Dvd (b0 ^ 3) F2 := ⟨v1 * u2, by rw [hF2_eq, mul_comm]⟩
        have hF3' : Dvd (c0 ^ 3) F3 := ⟨v2, by rw [hF3_eq, mul_comm]⟩
        exact isCoprime_symm (isCoprime_of_dvd_left hF3' (isCoprime_symm (isCoprime_of_dvd_left hF2' hcop_23)))
      have h2 : IsCoprime b0 (c0 ^ 3) := isCoprime_of_dvd_left (a := b0 ^ 3) ⟨b0 ^ 2, by rw [pow_succ, mul_comm]⟩ h1
      exact isCoprime_symm (isCoprime_of_dvd_left (a := c0 ^ 3) ⟨c0 ^ 2, by rw [pow_succ, mul_comm]⟩ (isCoprime_symm h2))
    -- Pin down Wc = ± 1 modulo 3 (since 3 = -zeta^2 * lam^2 divides a0^3, and b0^3, c0^3 ≡ ±1 mod 3)!
    have h3_a03 : Dvd (⟨3, 0⟩ : EisenInt) (a0 ^ 3) := by
      rcases hlam_a0 with ⟨k, hk⟩
      refine ⟨⟨0, -1⟩ * lam * k ^ 3, ?_⟩
      rw [hk, mul_pow]; apply ext <;> simp <;> grind
    have h3_9 : Dvd (⟨3, 0⟩ : EisenInt) (⟨9, 0⟩ : EisenInt) := ⟨⟨3, 0⟩, rfl⟩
    have hWc_mod3 : Dvd (⟨3, 0⟩ : EisenInt) (Wc - 1) ∨ Dvd (⟨3, 0⟩ : EisenInt) (Wc + 1) := by
      have h3_eq : Dvd (⟨3, 0⟩ : EisenInt) (b0 ^ 3 + Wc * c0 ^ 3) := by
        rw [hnew_eq]; exact dvd_mul_of_dvd_right h3_a03 Wa
      rcases not_lam_cube_mod9 hlam_nb0 with hb1 | hb1 <;> rcases not_lam_cube_mod9 hlam_nc0 with hc1 | hc1
      · right
        have : Wc + 1 = (b0 ^ 3 + Wc * c0 ^ 3) - (b0 ^ 3 - 1) - Wc * (c0 ^ 3 - 1) := by
          apply ext <;> simp <;> grind
        rw [this]; exact dvd_sub (dvd_sub h3_eq (dvd_trans h3_9 hb1)) (dvd_mul_of_dvd_right (dvd_trans h3_9 hc1) Wc)
      · left
        have : Wc - 1 = -(b0 ^ 3 + Wc * c0 ^ 3) + (b0 ^ 3 - 1) + Wc * (c0 ^ 3 + 1) := by
          apply ext <;> simp <;> grind
        rw [this]; exact dvd_add (dvd_add (dvd_mul_of_dvd_right h3_eq (-1) |> fun h => by
          have : -(b0 ^ 3 + Wc * c0 ^ 3) = (-1) * (b0 ^ 3 + Wc * c0 ^ 3) := by apply ext <;> simp
          rw [this]; exact h) (dvd_trans h3_9 hb1)) (dvd_mul_of_dvd_right (dvd_trans h3_9 hc1) Wc)
      · left
        have : Wc - 1 = (b0 ^ 3 + Wc * c0 ^ 3) - (b0 ^ 3 + 1) - Wc * (c0 ^ 3 - 1) := by
          apply ext <;> simp <;> grind
        rw [this]; exact dvd_sub (dvd_sub h3_eq (dvd_trans h3_9 hb1)) (dvd_mul_of_dvd_right (dvd_trans h3_9 hc1) Wc)
      · right
        have : Wc + 1 = -(b0 ^ 3 + Wc * c0 ^ 3) + (b0 ^ 3 + 1) + Wc * (c0 ^ 3 + 1) := by
          apply ext <;> simp <;> grind
        rw [this]; exact dvd_add (dvd_add (dvd_mul_of_dvd_right h3_eq (-1) |> fun h => by
          have : -(b0 ^ 3 + Wc * c0 ^ 3) = (-1) * (b0 ^ 3 + Wc * c0 ^ 3) := by apply ext <;> simp
          rw [this]; exact h) (dvd_trans h3_9 hb1)) (dvd_mul_of_dvd_right (dvd_trans h3_9 hc1) Wc)
    -- Compute norm a0 < norm z!
    -- From huiF1_eq and hprod_z1: (a0 * bc0)^3 = unit * z1^3 => norm a0 ≤ norm z1 = norm z / 3 < norm z!
    have hna0_lt : norm a0 < norm z := by
      have hz_3 : norm z = 3 * norm z1 := by
        have := NormEuclidean.norm_mul lam z1; rw [← hz1] at this; exact this
      have ha0_div : Dvd (a0 ^ 3) (z1 ^ 3) := by
        refine ⟨u1 * (v1 * bc0 ^ 3), ?_⟩
        rw [← hF23_eq, ← mul_assoc, mul_comm (a0 ^ 3) u1, ← huiF1_eq, hprod_z1]
      rcases ha0_div with ⟨q, hq⟩
      have hnm : norm z1 ^ 3 = norm a0 ^ 3 * norm q := by
        have m2 : norm (z1 ^ 3) = norm z1 ^ 3 := NormEuclidean.norm_pow z1 3
        have m3 : norm (a0 ^ 3) = norm a0 ^ 3 := NormEuclidean.norm_pow a0 3
        rw [← m2, hq, norm_mul_e, m3]
      have hq_pos : norm q ≥ 1 := by
        by_cases h0 : norm q = 0
        · rw [h0, Nat.mul_zero] at hnm
          have : norm z1 ≠ 0 := fun h => hz1_ne ((norm_eq_zero z1).mp h)
          exact absurd hnm (nat_pow_ne_zero this 3)
        · omega
      have ha0_le_z1 : norm a0 ≤ norm z1 := Classical.byContradiction fun hgt => by
        have h1 : norm z1 < norm a0 := by omega
        have h2 : norm z1 * norm z1 ≤ norm a0 * norm a0 := Nat.mul_le_mul (by omega) (by omega)
        have hpos : norm a0 * norm a0 > 0 := Nat.mul_pos (by omega) (by omega)
        have h3a : norm z1 * norm z1 * norm z1 ≤ norm a0 * norm a0 * norm z1 := Nat.mul_le_mul_right _ h2
        have h3b : norm a0 * norm a0 * norm z1 < norm a0 * norm a0 * norm a0 := Nat.mul_lt_mul_of_pos_left h1 hpos
        have hp_a : norm a0 ^ 3 = norm a0 * norm a0 * norm a0 := by simp [Nat.pow_succ]
        have hp_z : norm z1 ^ 3 = norm z1 * norm z1 * norm z1 := by simp [Nat.pow_succ]
        have hle : norm a0 ^ 3 * 1 ≤ norm a0 ^ 3 * norm q := Nat.mul_le_mul_left _ hq_pos
        omega
      have hz1_pos : norm z1 ≥ 1 := by have : norm z1 ≠ 0 := fun h => hz1_ne ((norm_eq_zero z1).mp h); omega
      omega
    -- Absorb Wc = ±1 into c0!
    rcases unit_eq_pm1_of_mod3 hWc_1 hWc_mod3 with hWc | hWc
    · rw [hWc, one_mul] at hnew_eq
      exact euler_eisenstein_aux M b0 c0 a0 Wa (by omega) hWa_1 ha0_ne hcop_b0c0 hlam_nb0 hlam_nc0 hlam_a0 hnew_eq
    · rw [hWc] at hnew_eq
      have hnew_eq' : b0 ^ 3 + (-c0) ^ 3 = Wa * a0 ^ 3 := by
        rw [← hnew_eq]; apply ext <;> simp <;> grind
      have hcop' : IsCoprime b0 (-c0) := by rcases hcop_b0c0 with ⟨r1, r2, hr⟩; exact ⟨r1, -r2, by rw [← hr]; apply ext <;> simp <;> grind⟩
      have hlam_nmc0 : ¬ Dvd lam (-c0) := fun h => hlam_nc0 (by
        have : c0 = (-1) * (-c0) := by apply ext <;> simp
        rw [this]; exact dvd_mul_of_dvd_right h (-1))
      exact euler_eisenstein_aux M b0 (-c0) a0 Wa (by omega) hWa_1 ha0_ne hcop' hlam_nb0 hlam_nmc0 hlam_a0 hnew_eq'

end EisenInt

/-- Euler's Theorem (1770): `a^3 + b^3 = c^3` has NO nonzero integer solutions. -/
theorem euler_third_int (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * a * a + b * b * b ≠ c * c * c := by
  intro heq
  rcases reduce_coprime (a := a) (b := b) ha with ⟨g, a', b', hg, hag, hbg, hcop⟩
  have ha'_ne : a' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hag; exact ha hag
  have hb'_ne : b' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hbg; exact hb hbg
  -- Prove g ∣ c from g^3 ∣ c^3 via strong induction on g.natAbs!
  have hg_c : Dvd g c := by
    have h3 : Dvd (g * g * g) (c * c * c) := ⟨a' * a' * a' + b' * b' * b', by rw [← heq, hag, hbg]; grind⟩
    have cube_dvd_cube : ∀ (M : Nat) (d m : Int), d.natAbs ≤ M → Dvd (d * d * d) (m * m * m) → Dvd d m := by
      intro M; induction M with
      | zero =>
        intro d m hM h; have hd0 : d = 0 := by omega
        subst hd0; rcases h with ⟨k, hk⟩
        have hm0 : m = 0 := by
          have : m * m * m = 0 := by omega
          cases Int.mul_eq_zero.mp this with
          | inl h2 => exact sq_eq_zero h2
          | inr h1 => exact h1
        rw [hm0]; exact dvd_refl 0
      | succ M ih =>
        intro d m hM h
        by_cases hd0 : d = 0
        · subst hd0; rcases h with ⟨k, hk⟩
          have : m * m * m = 0 := by omega
          have hm0 : m = 0 := by cases Int.mul_eq_zero.mp this with | inl h2 => exact sq_eq_zero h2 | inr h1 => exact h1
          rw [hm0]; exact dvd_refl 0
        · by_cases hd1 : d.natAbs = 1
          · rcases (isUnit_iff_norm_eq_one d).mpr hd1 with ⟨di, hdi⟩
            exact ⟨di * m, by rw [← mul_assoc, hdi, one_mul]⟩
          · rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, ⟨d', hd'⟩⟩
            have hp_ne : p ≠ 0 := fun h0 => by have := hp.1; subst h0; simp [norm] at this
            have hpm3 : Dvd p (m * m * m) := by
              rcases h with ⟨k, hk⟩; exact ⟨p * p * (d' * d' * d' * k), by rw [hk, hd']; grind⟩
            have hpm : Dvd p m := by
              cases irreducible_dvd_mul hp hpm3 with
              | inl h2 => cases irreducible_dvd_mul hp h2 with | inl h1 => exact h1 | inr h1 => exact h1
              | inr h1 => exact h1
            rcases hpm with ⟨m', hm'⟩
            have h' : Dvd (d' * d' * d') (m' * m' * m') := by
              rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩
              have hmul : (p * p * p) * (m' * m' * m') = (p * p * p) * (d' * d' * d' * k) := by
                have h1 : m * m * m = d * d * d * k := hk; rw [hd', hm'] at h1; grind
              have hp3 : p * p * p ≠ 0 := fun h0 => by
                cases Int.mul_eq_zero.mp h0 with | inl h2 => exact hp_ne (sq_eq_zero h2) | inr h1 => exact hp_ne h1
              exact mul_left_cancel hp3 hmul
            have hd'_lt : d'.natAbs < d.natAbs := by
              have hm : d.natAbs = p.natAbs * d'.natAbs := by rw [hd', Int.natAbs_mul]
              have hd'_ne : d' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd'; exact hd0 hd'
              have : 2 * d'.natAbs ≤ p.natAbs * d'.natAbs := Nat.mul_le_mul_right _ hp.1
              omega
            rcases ih d' m' (by omega) h' with ⟨q, hq⟩
            exact ⟨q, by rw [hm', hq, hd', mul_assoc]⟩
    exact cube_dvd_cube g.natAbs g c (Nat.le_refl _) h3
  rcases hg_c with ⟨c', hc'⟩
  have hc'_ne : c' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc'; exact hc hc'
  have heq' : a' * a' * a' + b' * b' * b' = c' * c' * c' := by
    have hmul : (g * g * g) * (a' * a' * a' + b' * b' * b') = (g * g * g) * (c' * c' * c') := by
      have h1 := heq; rw [hag, hbg, hc'] at h1; grind
    have hg3 : g * g * g ≠ 0 := fun h0 => by
      cases Int.mul_eq_zero.mp h0 with | inl h2 => exact hg (sq_eq_zero h2) | inr h1 => exact hg h1
    exact mul_left_cancel hg3 hmul
  -- Check mod 9: one of a', b', c' MUST be divisible by 3!
  have h3_one : a' % 3 = 0 ∨ b' % 3 = 0 ∨ c' % 3 = 0 := by
    by_cases ha3 : a' % 3 = 0
    · exact Or.inl ha3
    · by_cases hb3 : b' % 3 = 0
      · exact Or.inr (Or.inl hb3)
      · by_cases hc3 : c' % 3 = 0
        · exact Or.inr (Or.inr hc3)
        · exfalso
          have h1 : a' % 3 = 1 ∨ a' % 3 = 2 := by omega
          have h2 : b' % 3 = 1 ∨ b' % 3 = 2 := by omega
          have h3 : c' % 3 = 1 ∨ c' % 3 = 2 := by omega
          rcases h1 with r1 | r1 <;> rcases h2 with r2 | r2 <;> rcases h3 with r3 | r3 <;> (
            have ea : a' = 3 * (a' / 3) + a' % 3 := by omega
            have eb : b' = 3 * (b' / 3) + b' % 3 := by omega
            have ec : c' = 3 * (c' / 3) + c' % 3 := by omega
            rw [r1] at ea; rw [r2] at eb; rw [r3] at ec
            rw [ea, eb, ec] at heq'; grind)
  -- Helper: call euler_eisenstein_aux on embedded integers (x, y, z) with 3 ∣ z, gcd(x, y) = 1!
  have kill_3 : ∀ x y z : Int, x ≠ 0 → y ≠ 0 → z ≠ 0 → IsCoprime x y → z % 3 = 0 →
      x * x * x + y * y * y = z * z * z → False := by
    intro x y z hx hy hz hcop_xy hz3 hxyz
    have hx3 : x % 3 ≠ 0 := by
      intro h3
      have hy3 : y % 3 = 0 := by
        have h1 : x = 3 * (x / 3) := by omega
        have h2 : z = 3 * (z / 3) := by omega
        rw [h1, h2] at hxyz
        have hm : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
        rcases hm with h | h | h
        · exact h
        · have hy_eq : y = 3 * (y / 3) + 1 := by omega
          rw [hy_eq] at hxyz; grind
        · have hy_eq : y = 3 * (y / 3) + 2 := by omega
          rw [hy_eq] at hxyz; grind
      rcases hcop_xy with ⟨u, v, huv⟩
      have h1 : x = 3 * (x / 3) := by omega
      have h2 : y = 3 * (y / 3) := by omega
      rw [h1, h2] at huv; grind
    have hy3 : y % 3 ≠ 0 := by
      intro h3
      have hx3' : x % 3 = 0 := by
        have h1 : y = 3 * (y / 3) := by omega
        have h2 : z = 3 * (z / 3) := by omega
        rw [h1, h2] at hxyz
        have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hm with h | h | h
        · exact h
        · have hx_eq : x = 3 * (x / 3) + 1 := by omega
          rw [hx_eq] at hxyz; grind
        · have hx_eq : x = 3 * (x / 3) + 2 := by omega
          rw [hx_eq] at hxyz; grind
      exact hx3 hx3'
    have hcop_E : IsCoprime (⟨x, 0⟩ : EisenInt) ⟨y, 0⟩ := by
      rcases hcop_xy with ⟨u, v, huv⟩
      exact ⟨⟨u, 0⟩, ⟨v, 0⟩, by apply EisenInt.ext <;> simp <;> omega⟩
    exact EisenInt.euler_eisenstein_aux (EisenInt.norm ⟨z, 0⟩) ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩ 1 (Nat.le_refl _) rfl
      (fun h => hz (congrArg EisenInt.a h)) hcop_E
      (by rw [EisenInt.lam_dvd_iff]; simp; exact hx3)
      (by rw [EisenInt.lam_dvd_iff]; simp; exact hy3)
      (by rw [EisenInt.lam_dvd_iff]; simp; exact hz3)
      (by apply EisenInt.ext <;> simp <;> grind)
  rcases h3_one with ha3 | hb3 | hc3
  · -- 3 ∣ a' => (-b')^3 + c'^3 = a'^3 (with gcd(-b', c') = 1!)
    have hcop_bc : IsCoprime (-b') c' := by
      apply isCoprime_of_no_common_divisor
      intro d hdb hdc
      by_cases h1 : d.natAbs = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hdc with ⟨k, hk⟩; exact hc'_ne (by omega)
        rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, hpd⟩
        have hpb : Dvd p b' := by
          have : b' = (-1) * (-b') := by omega
          rw [this]; exact dvd_mul_of_dvd_right (dvd_trans hpd hdb) (-1)
        have hpc : Dvd p c' := dvd_trans hpd hdc
        have hpa3 : Dvd p (a' * a' * a') := by
          have : a' * a' * a' = c' * c' * c' - b' * b' * b' := by omega
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc c') c')
                                   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpb b') b')
        have hpa : Dvd p a' := by
          cases irreducible_dvd_mul hp hpa3 with
          | inl h2 => cases irreducible_dvd_mul hp h2 with | inl h => exact h | inr h => exact h
          | inr h => exact h
        rcases hcop with ⟨u, v, huv⟩
        have hp1 : Dvd p 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v)
        rcases hp1 with ⟨w, hw⟩
        have : (1 : Nat) = p.natAbs * w.natAbs := by have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
        have := (nat_mul_eq_one this.symm).1; have hp1' : p.natAbs > 1 := hp.1; omega
    exact kill_3 (-b') c' a' (by omega) hc'_ne ha'_ne hcop_bc ha3 (by grind)
  · -- 3 ∣ b' => (-a')^3 + c'^3 = b'^3
    have hcop_ac : IsCoprime (-a') c' := by
      apply isCoprime_of_no_common_divisor
      intro d hda hdc
      by_cases h1 : d.natAbs = 1
      · exact h1
      · exfalso
        have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hdc with ⟨k, hk⟩; exact hc'_ne (by omega)
        rcases exists_irreducible_dvd (R := Int) (by omega : d.natAbs > 1) with ⟨p, hp, hpd⟩
        have hpa : Dvd p a' := by
          have : a' = (-1) * (-a') := by omega
          rw [this]; exact dvd_mul_of_dvd_right (dvd_trans hpd hda) (-1)
        have hpc : Dvd p c' := dvd_trans hpd hdc
        have hpb3 : Dvd p (b' * b' * b') := by
          have : b' * b' * b' = c' * c' * c' - a' * a' * a' := by omega
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc c') c')
                                   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa a') a')
        have hpb : Dvd p b' := by
          cases irreducible_dvd_mul hp hpb3 with
          | inl h2 => cases irreducible_dvd_mul hp h2 with | inl h => exact h | inr h => exact h
          | inr h => exact h
        rcases hcop with ⟨u, v, huv⟩
        have hp1 : Dvd p 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v)
        rcases hp1 with ⟨w, hw⟩
        have : (1 : Nat) = p.natAbs * w.natAbs := by have := congrArg Int.natAbs hw; rw [Int.natAbs_mul] at this; exact this
        have := (nat_mul_eq_one this.symm).1; have hp1' : p.natAbs > 1 := hp.1; omega
    exact kill_3 (-a') c' b' (by omega) hc'_ne hb'_ne hcop_ac hb3 (by grind)
  · exact kill_3 a' b' c' ha'_ne hb'_ne hc'_ne hcop hc3 heq'

-- ============================================================================
-- PART 3: CHORD REDUCTION ON E: Y^2 = X^3 - 432 OVER Q(i) -> FLT(n=3) OVER Q(i)
-- ============================================================================

private theorem chord_cubic_id (D xr xi yr yi : Int) :
    let X3 := -yr * yr * D - 2 * xr * xi * xi
    let Y3 := yr * yr * yr * D + 3 * xr * yr * xi * xi + yi * xi * xi * xi
    (Y3 * Y3 * D - ((-X3) * (-X3) * (-X3) + 432 * (D * xi * xi) * (D * xi * xi) * (D * xi * xi))) =
    -(xi * xi * xi * xi * xi * xi) * ((yr * yr - yi * yi) * D - (xr * xr * xr - 3 * xr * xi * xi - 432 * D * D * D)) +
    (xi * xi * xi * (yr * yr * D + 3 * xr * xi * xi)) * ((2 * yr * yi) * D - (3 * xr * xr * xi - xi * xi * xi)) := by
  dsimp only; grind

/-- Fermat's Last Theorem for n = 3 over Z[i] (hence Q(i))! -/
theorem flt_three_gaussian (x y z : GaussInt) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 3 + y ^ 3 ≠ z ^ 3 := by
  intro heq
  have hxy_ne : x + y ≠ 0 := by
    intro h0
    have hy_eq : y = -x := by
      apply GaussInt.ext
      · have := congrArg GaussInt.re h0; simp at this ⊢; omega
      · have := congrArg GaussInt.im h0; simp at this ⊢; omega
    rw [hy_eq] at heq
    have : x ^ 3 + (-x) ^ 3 = 0 := by apply GaussInt.ext <;> simp <;> grind
    rw [this] at heq
    exact pow_ne_zero hz 3 heq.symm
  -- Map (x, y, z) to cleared point (Xn, Yn) / D on E: Y^2 = X^3 - 432 over Q(i)!
  let D : Int := GaussInt.normInt (x + y)
  have hD : D > 0 := by
    have h1 := GaussInt.normInt_nonneg (x + y)
    have h2 : D ≠ 0 := fun h0 => hxy_ne ((GaussInt.normInt_eq_zero (x + y)).mp h0)
    omega
  let Xn : GaussInt := (⟨12, 0⟩ : GaussInt) * z * GaussInt.conj (x + y)
  let Yn : GaussInt := (⟨36, 0⟩ : GaussInt) * (x - y) * GaussInt.conj (x + y)
  have hcurve : Yn * Yn * ⟨D, 0⟩ = Xn * Xn * Xn - ⟨432 * D * D * D, 0⟩ := by
    have hre := congrArg GaussInt.re heq
    have him := congrArg GaussInt.im heq
    simp at hre him
    -- Pure identity in Z[i]:
    --   1296*(x-y)^2*(x+y) = 1728*(x^3 + y^3) - 432*(x+y)^3!
    have hbase : ((⟨36, 0⟩ : GaussInt) * (x - y)) ^ 2 * (x + y) =
                 ((⟨12, 0⟩ : GaussInt) * z) ^ 3 - (⟨432, 0⟩ : GaussInt) * (x + y) ^ 3 := by
      rw [mul_pow (⟨12, 0⟩ : GaussInt) z 3, ← heq]; apply GaussInt.ext <;> simp <;> grind
    have hD_eq : (x + y) * GaussInt.conj (x + y) = ⟨D, 0⟩ := by
      apply GaussInt.ext <;> simp [D, GaussInt.normInt, GaussInt.conj] <;> grind
    -- Multiply hbase by (conj (x+y))^3!
    let c := GaussInt.conj (x + y)
    have h1 : Yn * Yn * ⟨D, 0⟩ = (((⟨36, 0⟩ : GaussInt) * (x - y)) ^ 2 * (x + y)) * (c * c * c) := by
      rw [← hD_eq]; show (((⟨36, 0⟩ : GaussInt) * (x - y) * c) * ((⟨36, 0⟩ : GaussInt) * (x - y) * c)) * ((x + y) * c) = _
      apply GaussInt.ext <;> simp <;> grind
    have h2 : Xn * Xn * Xn = ((⟨12, 0⟩ : GaussInt) * z) ^ 3 * (c * c * c) := by
      show (((⟨12, 0⟩ : GaussInt) * z * c) * ((⟨12, 0⟩ : GaussInt) * z * c)) * ((⟨12, 0⟩ : GaussInt) * z * c) = _
      apply GaussInt.ext <;> simp <;> grind
    have h3 : (⟨432 * D * D * D, 0⟩ : GaussInt) = ((⟨432, 0⟩ : GaussInt) * (x + y) ^ 3) * (c * c * c) := by
      have h432 : (⟨432 * D * D * D, 0⟩ : GaussInt) = (⟨432, 0⟩ : GaussInt) * (⟨D, 0⟩ * ⟨D, 0⟩ * ⟨D, 0⟩) := by
        apply GaussInt.ext <;> simp <;> grind
      rw [h432, ← hD_eq]
      apply GaussInt.ext <;> simp <;> grind
    rw [h1, h2, h3, ← sub_mul, ← hbase]
  let xr := Xn.re; let xi := Xn.im; let yr := Yn.re; let yi := Yn.im
  have hE_re : (yr * yr - yi * yi) * D = xr * xr * xr - 3 * xr * xi * xi - 432 * D * D * D := by
    have := congrArg GaussInt.re hcurve; simp at this; grind
  have hE_im : (2 * yr * yi) * D = 3 * xr * xr * xi - xi * xi * xi := by
    have := congrArg GaussInt.im hcurve; simp at this; grind
  by_cases hxi0 : xi = 0
  · -- Xn ∈ Z! Then 2*yr*yi = 0 => either yr = 0 (gives point on E^{(-1)}(Q)!) or yi = 0 (reduces to Euler over Z!)
    rw [hxi0] at hE_re hE_im
    have hyri : yr * yi = 0 := by
      have : (yr * yi) * (2 * D) = 0 := by grind
      cases Int.mul_eq_zero.mp this with | inl h => exact h | inr h => omega
    cases Int.mul_eq_zero.mp hyri with
    | inl hyr0 =>
      rw [hyr0] at hE_re
      exact curve_X3_add_432_no_rat D (-xr) yi hD (by grind)
    | inr hyi0 =>
      -- BOTH Xn and Yn are rational integers (xi = 0, yi = 0)!
      -- Notice: Xn = 12 * z * conj(x+y) ∈ Z and Yn = 36 * (x-y) * conj(x+y) ∈ Z!
      -- Therefore (3 * Xn + Yn) = 72 * x * conj(x+y) ∈ Z? No, check:
      --   3 * Xn = 36 * z * conj(x+y) (WAIT: 36 * z * conj(x+y) = 36 * (x+y) * conj(x+y) = 36 * D * (z/(x+y))!)
      --   Look at x * conj(x+y) and y * conj(x+y):
      --   (x + y) * conj(x + y) = ⟨D, 0⟩ ∈ Z, AND (x - y) * conj(x + y) = ⟨yr / 36, 0⟩ ∈ Z?
      --   EVEN SIMPLER: multiply by 72!
      --     72 * x * conj(x + y) = 36 * (x + y) * conj(x + y) + 36 * (x - y) * conj(x + y) = ⟨36 * D + yr, 0⟩!
      --     72 * y * conj(x + y) = 36 * (x + y) * conj(x + y) - 36 * (x - y) * conj(x + y) = ⟨36 * D - yr, 0⟩!
      --     72 * z * conj(x + y) = 6 * Xn = ⟨6 * xr, 0⟩!
      --   SO (36*D + yr)^3 + (36*D - yr)^3 = (6*xr)^3 IN Z!!
      --   AND ARE THEY NONZERO?!
      --     72 * x * conj(x+y) ≠ 0 (since x ≠ 0, conj(x+y) ≠ 0!),
      --     72 * y * conj(x+y) ≠ 0 (since y ≠ 0, conj(x+y) ≠ 0!),
      --     72 * z * conj(x+y) ≠ 0 (since z ≠ 0, conj(x+y) ≠ 0!)!!
      --   CONTRADICTS `euler_third_int` IN 5 LINES!!
      let A_int : Int := 36 * D + yr
      let B_int : Int := 36 * D - yr
      let C_int : Int := 6 * xr
      have hconj_ne : GaussInt.conj (x + y) ≠ 0 := fun h => hxy_ne (GaussInt.ext
        (by have := congrArg GaussInt.re h; simp [GaussInt.conj] at this; exact this)
        (by have := congrArg GaussInt.im h; simp [GaussInt.conj] at this; show (x + y).im = 0; simp; omega))
      have hA_eq : (⟨A_int, 0⟩ : GaussInt) = (⟨72, 0⟩ : GaussInt) * x * GaussInt.conj (x + y) := by
        apply GaussInt.ext
        · show 36 * D + Yn.re = _; simp [D, Yn, GaussInt.normInt, GaussInt.conj]; grind
        · show 0 = _; have : Yn.im = 0 := hyi0; simp [Yn, GaussInt.conj] at this ⊢; grind
      have hB_eq : (⟨B_int, 0⟩ : GaussInt) = (⟨72, 0⟩ : GaussInt) * y * GaussInt.conj (x + y) := by
        apply GaussInt.ext
        · show 36 * D - Yn.re = _; simp [D, Yn, GaussInt.normInt, GaussInt.conj]; grind
        · show 0 = _; have : Yn.im = 0 := hyi0; simp [Yn, GaussInt.conj] at this ⊢; grind
      have hC_eq : (⟨C_int, 0⟩ : GaussInt) = (⟨72, 0⟩ : GaussInt) * z * GaussInt.conj (x + y) := by
        apply GaussInt.ext
        · show 6 * Xn.re = _; simp [Xn, GaussInt.conj]; grind
        · show 0 = _; have : Xn.im = 0 := hxi0; simp [Xn, GaussInt.conj] at this ⊢; grind
      have hA_ne : A_int ≠ 0 := fun h0 => by
        have : (⟨72, 0⟩ : GaussInt) * x * GaussInt.conj (x + y) = 0 := by rw [← hA_eq, h0]; rfl
        cases mul_eq_zero this with
        | inl h1 => cases mul_eq_zero h1 with | inl h72 => exact absurd h72 (by decide) | inr h => exact hx h
        | inr h2 => exact hconj_ne h2
      have hB_ne : B_int ≠ 0 := fun h0 => by
        have : (⟨72, 0⟩ : GaussInt) * y * GaussInt.conj (x + y) = 0 := by rw [← hB_eq, h0]; rfl
        cases mul_eq_zero this with
        | inl h1 => cases mul_eq_zero h1 with | inl h72 => exact absurd h72 (by decide) | inr h => exact hy h
        | inr h2 => exact hconj_ne h2
      have hC_ne : C_int ≠ 0 := fun h0 => by
        have : (⟨72, 0⟩ : GaussInt) * z * GaussInt.conj (x + y) = 0 := by rw [← hC_eq, h0]; rfl
        cases mul_eq_zero this with
        | inl h1 => cases mul_eq_zero h1 with | inl h72 => exact absurd h72 (by decide) | inr h => exact hz h
        | inr h2 => exact hconj_ne h2
      have hABC : A_int * A_int * A_int + B_int * B_int * B_int = C_int * C_int * C_int := by
        have hG : (⟨A_int, 0⟩ : GaussInt) ^ 3 + (⟨B_int, 0⟩ : GaussInt) ^ 3 = (⟨C_int, 0⟩ : GaussInt) ^ 3 := by
          rw [hA_eq, hB_eq, hC_eq]
          have : ((⟨72, 0⟩ : GaussInt) * x * GaussInt.conj (x + y)) ^ 3 +
                 ((⟨72, 0⟩ : GaussInt) * y * GaussInt.conj (x + y)) ^ 3 =
                 ((⟨72, 0⟩ : GaussInt) * GaussInt.conj (x + y)) ^ 3 * (x ^ 3 + y ^ 3) := by
            apply GaussInt.ext <;> simp <;> grind
          rw [this, heq]; apply GaussInt.ext <;> simp <;> grind
        have := congrArg GaussInt.re hG; simp at this; grind
      exact euler_third_int A_int B_int C_int hA_ne hB_ne hC_ne hABC
  · -- xi ≠ 0! Chord through (X, Y) and (conj X, -conj Y) lands on E^{(-1)}(Q): y^2 = x^3 + 432!
    have hxi2_pos : xi * xi > 0 := by
      have := sq_nonneg xi; have : xi * xi ≠ 0 := fun h => hxi0 (sq_eq_zero h); omega
    have hxi4_pos : xi * xi * xi * xi > 0 := by have := Int.mul_pos hxi2_pos hxi2_pos; grind
    let X3 : Int := -yr * yr * D - 2 * xr * xi * xi
    let Y3 : Int := yr * yr * yr * D + 3 * xr * yr * xi * xi + yi * xi * xi * xi
    have hpoly : Y3 * Y3 * D = (-X3) * (-X3) * (-X3) + 432 * (D * xi * xi) * (D * xi * xi) * (D * xi * xi) := by
      have hdiff := chord_cubic_id D xr xi yr yi
      have h1 : (yr * yr - yi * yi) * D - (xr * xr * xr - 3 * xr * xi * xi - 432 * D * D * D) = 0 :=
        Int.sub_eq_zero.mpr hE_re
      have h2 : (2 * yr * yi) * D - (3 * xr * xr * xi - xi * xi * xi) = 0 :=
        Int.sub_eq_zero.mpr hE_im
      dsimp only at hdiff; rw [h1, h2] at hdiff
      change Y3 * Y3 * D = (-X3) * (-X3) * (-X3) + 432 * (D * xi * xi) * (D * xi * xi) * (D * xi * xi)
      dsimp only [X3, Y3]; clear hE_re hE_im hcurve h1 h2; grind
    -- Scale to common denominator D_c = D * xi^4 > 0, X_c = (-X3) * xi^2, Y_c = Y3 * xi!
    have hDc : D * (xi * xi * xi * xi) > 0 := Int.mul_pos hD hxi4_pos
    exact curve_X3_add_432_no_rat (D * (xi * xi * xi * xi)) ((-X3) * (xi * xi)) (Y3 * xi) hDc (by
      have h1 : (Y3 * xi) * (Y3 * xi) * (D * (xi * xi * xi * xi)) = (Y3 * Y3 * D) * (xi * xi * xi * xi * xi * xi) := by
        clear hE_re hE_im hpoly hcurve; grind
      rw [h1, hpoly]; clear hE_re hE_im hpoly hcurve h1; grind)

end GaussianFLT
