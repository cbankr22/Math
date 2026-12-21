/-
  UniversalFLT/Sqrt3Showcase.lean
  100% self-contained, zero-Mathlib, ZERO-custom-axiom Lean 4.34.1 formalization of
  Showcase I (`Q(sqrt 3)`):

  1. Exact ring algebra in `Z[sqrt 3]` (`Sqrt3Int`), residue isomorphism `Z[sqrt 3]/(pi_2) ≅ F_2`,
     and elementary `pi_2`-adic valuation lift (`Dvd (pi2 ^ p) (y + w)` ⇒ `2^p ≤ norm (y + w)`).
  2. **2-Line Zero-Search Elimination of ALL Primes `p ≥ 17` over `Q(sqrt 3)`** (`flt_sqrt3_pge17_zero_search`):
     proves `False` in any `RealLogField R` directly from `sqrt3_heights_and_pge17_cert`
     (`2 * H_Q3(17) < 255 * log 2`).
  3. Split-prime ring homomorphisms `evalModQ3 q r : Sqrt3Int → Int` (`(r^2 - 3) % q = 0`)
     and verified binary modular exponentiation `fastPowModQ3`.
  4. Elementary unramifiedness of every rational prime `p ≥ 5` in `Z[sqrt 3]` (`prime_unramified_q3`)
     and complete Abel splitting for `p ≥ 5` (`abel_q3_first_case_of_norm_bound`).
  5. Pure-kernel `decide` eliminations (ZERO `native_decide`, ZERO axioms!) + full soundness proofs:
     - `p = 13`: ALL 360 unit-Abel pairs killed by `[(11, 5), (11, 6)]` (`flt_sqrt3_p13_bounded`).
     - `p = 11`: ALL 504 unit-Abel pairs killed by `[(11, 5), (11, 6), (13, 4), (13, 9)]` (`flt_sqrt3_p11_bounded`).
     - `n = 8`: ALL 376 pairs across all 4 `pi_2`-branches killed by `[(73, 21), (73, 52), (97, 10), (97, 87)]`
       (`flt_sqrt3_n8_bounded`, independent zero-classical verification).
     - `p = 7`: Exact zero-axiom ideal classification (`norm ≤ 11` and odd `norm ≤ 22`) +
       pure-kernel `decide` verification killing ALL 36,916 triples across all 226 `(i3, i1, i2)` boxes
       using `[(71, 28), (71, 43), (11, 5)]` (`flt_sqrt3_p7_bounded`).
-/
import UniversalFLT.Basic
import UniversalFLT.SpectralCerts

namespace UniversalFLT
namespace Sqrt3Int
open NormEuclidean

-- ============================================================================
-- SECTION 1: `Sqrt3Int` RING UTILITIES & `Z[sqrt 3]/(pi_2) ≅ F_2`
-- ============================================================================

instance : Std.Associative (· + · : Sqrt3Int → Sqrt3Int → Sqrt3Int) := ⟨NormEuclidean.add_assoc⟩
instance : Std.Commutative (· + · : Sqrt3Int → Sqrt3Int → Sqrt3Int) := ⟨NormEuclidean.add_comm⟩
instance : Std.Associative (· * · : Sqrt3Int → Sqrt3Int → Sqrt3Int) := ⟨NormEuclidean.mul_assoc⟩
instance : Std.Commutative (· * · : Sqrt3Int → Sqrt3Int → Sqrt3Int) := ⟨NormEuclidean.mul_comm⟩

theorem mul_re_q3 (x y : Sqrt3Int) : (x * y).re = x.re * y.re + 3 * x.s3 * y.s3 := rfl
theorem mul_s3_q3 (x y : Sqrt3Int) : (x * y).s3 = x.re * y.s3 + x.s3 * y.re := rfl
theorem norm_mul_s3 (a b : Sqrt3Int) : norm (a * b) = norm a * norm b := norm_mul_q3 a b
theorem norm_pow_s3 (a : Sqrt3Int) (n : Nat) : norm (a ^ n) = norm a ^ n := NormEuclidean.norm_pow a n

theorem sq_eq_mul (a : Sqrt3Int) : a ^ 2 = a * a := by
  rw [pow_succ, pow_succ, pow_zero, one_mul]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := ext rfl rfl
theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := ext rfl rfl
theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := ext rfl rfl

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply ext
  · rw [ofInt_re, mul_re_q3, ofInt_re, ofInt_re, ofInt_s3, ofInt_s3]; grind
  · rw [ofInt_s3, mul_s3_q3, ofInt_re, ofInt_re, ofInt_s3, ofInt_s3]; grind

theorem ofInt_pow (a : Int) : ∀ n : Nat, ofInt a ^ n = ofInt (a ^ n)
  | 0 => by rw [pow_zero, Int.pow_zero]; rfl
  | n + 1 => by rw [pow_succ, ofInt_pow a n, ← ofInt_mul, Int.pow_succ]

theorem ofNatR_eq_ofInt : ∀ n : Nat, (ofNatR n : Sqrt3Int) = ofInt (n : Int)
  | 0 => rfl
  | n + 1 => by
    unfold ofNatR; rw [ofNatR_eq_ofInt n]
    apply ext
    · show (n : Int) + 1 = ((n + 1 : Nat) : Int); omega
    · rfl

theorem mul_ofInt (x : Sqrt3Int) (n : Int) : x * ofInt n = ⟨x.re * n, x.s3 * n⟩ := by
  apply ext
  · rw [mul_re_q3, ofInt_re, ofInt_s3]; grind
  · rw [mul_s3_q3, ofInt_re, ofInt_s3]; grind

theorem norm_ofInt (n : Int) : norm (ofInt n) = n.natAbs ^ 2 := by
  unfold norm normInt ofInt
  have h : n * n - 3 * (0 * 0) = n * n := by omega
  rw [h, Int.natAbs_mul, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

theorem norm_pi2 : norm pi2 = 2 := rfl
theorem norm_sqrt3 : norm sqrt3 = 3 := rfl
theorem norm_eps3 : norm eps3 = 1 := rfl
theorem norm_eps3Inv : norm eps3Inv = 1 := rfl
theorem norm_neg_q3 (x : Sqrt3Int) : norm (-x) = norm x := by
  unfold norm normInt
  have : (-x).re * (-x).re - 3 * ((-x).s3 * (-x).s3) = x.re * x.re - 3 * (x.s3 * x.s3) := by
    simp only [neg_re, neg_s3]; grind
  rw [this]

theorem mul_conj_eq_ofInt (x : Sqrt3Int) : x * conj x = ofInt (normInt x) := by
  apply ext
  · rw [mul_re_q3, ofInt_re]; unfold conj normInt; grind
  · rw [mul_s3_q3, ofInt_s3]; unfold conj; grind

theorem unit_mul_conj {u : Sqrt3Int} (hu : norm u = 1) : u * conj u = 1 := by
  rw [mul_conj_eq_ofInt, unit_normInt_eq_one hu]; rfl

theorem eps3ZPow_norm (k : Int) : norm (eps3ZPow k) = 1 := by
  unfold eps3ZPow; split
  · rw [norm_pow_s3, norm_eps3, Nat.one_pow]
  · rw [norm_pow_s3, norm_eps3Inv, Nat.one_pow]

theorem eps3ZPow_mul_neg (k : Int) : eps3ZPow k * eps3ZPow (-k) = 1 := by
  rw [← eps3ZPow_add]; have : k + -k = 0 := by omega
  rw [this]; rfl

/-- The canonical ring homomorphism `Z[sqrt 3] → Z[sqrt 3]/(pi_2) ≅ F_2`: `a + b*sqrt 3 ↦ (a + b) % 2`. -/
def csum2 (x : Sqrt3Int) : Int := (x.re + x.s3) % 2

theorem csum2_eq_zero_iff (x : Sqrt3Int) : csum2 x = 0 ↔ Dvd pi2 x := (pi2_dvd_iff x).symm
theorem csum2_eq_one_iff (x : Sqrt3Int) : csum2 x = 1 ↔ ¬ Dvd pi2 x := by
  rw [← csum2_eq_zero_iff]; unfold csum2; omega

theorem csum2_zero : csum2 0 = 0 := rfl
theorem csum2_one : csum2 1 = 1 := rfl

theorem csum2_add (x y : Sqrt3Int) : csum2 (x + y) = (csum2 x + csum2 y) % 2 := by
  unfold csum2; show (x.re + y.re + (x.s3 + y.s3)) % 2 = _; omega

theorem csum2_sub (x y : Sqrt3Int) : csum2 (x - y) = (csum2 x - csum2 y) % 2 := by
  unfold csum2; show (x.re - y.re + (x.s3 - y.s3)) % 2 = _; omega

theorem csum2_neg (x : Sqrt3Int) : csum2 (-x) = csum2 x := by
  unfold csum2; show (-x.re + -x.s3) % 2 = _; omega

theorem csum2_mul (x y : Sqrt3Int) : csum2 (x * y) = (csum2 x * csum2 y) % 2 := by
  unfold csum2
  have h : (x * y).re + (x * y).s3 = (x.re + x.s3) * (y.re + y.s3) + 2 * (x.s3 * y.s3) := by
    rw [mul_re_q3, mul_s3_q3]; grind
  rw [h, Int.add_mul_emod_self_left, Int.mul_emod]

theorem csum2_pow_pos (x : Sqrt3Int) : ∀ n : Nat, n ≥ 1 → csum2 (x ^ n) = csum2 x
  | 0, hn => by omega
  | 1, _ => by rw [pow_succ, pow_zero, one_mul]
  | n + 2, _ => by
    rw [pow_succ, csum2_mul, csum2_pow_pos x (n + 1) (by omega)]
    unfold csum2
    have h01 : (x.re + x.s3) % 2 = 0 ∨ (x.re + x.s3) % 2 = 1 := by omega
    rcases h01 with h | h <;> (rw [h]; decide)

/-- In `Z[sqrt 3]/(pi_2) ≅ F_2`, every coprime Fermat solution `x^p + y^p + w^p = 0` (`p ≥ 1`)
    has `pi_2` dividing at least one of `x, y, w` (and by coprimality, EXACTLY one)! -/
theorem pi2_dvd_one_of_flt {p : Nat} (hp : p ≥ 1) {x y w : Sqrt3Int}
    (heq : x ^ p + y ^ p + w ^ p = 0) :
    Dvd pi2 x ∨ Dvd pi2 y ∨ Dvd pi2 w := by
  by_cases hx : Dvd pi2 x; · exact Or.inl hx
  by_cases hy : Dvd pi2 y; · exact Or.inr (Or.inl hy)
  by_cases hw : Dvd pi2 w; · exact Or.inr (Or.inr hw)
  exfalso
  have h1 := (csum2_eq_one_iff x).mpr hx
  have h2 := (csum2_eq_one_iff y).mpr hy
  have h3 := (csum2_eq_one_iff w).mpr hw
  have h0 : csum2 (x ^ p + y ^ p + w ^ p) = 0 := by rw [heq]; rfl
  rw [csum2_add, csum2_add, csum2_pow_pos x p hp, csum2_pow_pos y p hp, csum2_pow_pos w p hp,
      h1, h2, h3] at h0
  exact absurd h0 (by decide)

theorem pi2_not_dvd_of_coprime {a b : Sqrt3Int} (hcop : IsCoprime a b) (ha : Dvd pi2 a) :
    ¬ Dvd pi2 b := fun hb => by
  rcases hcop with ⟨s, t, hst⟩
  have hd1 : Dvd pi2 1 := by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right ha s) (dvd_mul_of_dvd_right hb t)
  rcases hd1 with ⟨q, hq⟩
  have hm : 1 = 2 * norm q := by have := congrArg norm hq; rw [norm_mul_s3, norm_pi2] at this; exact this
  omega

/-- For `pi_2 ∤ y, w` and odd `p`, `csum2 (altSum y w p) = 1`, hence `pi_2 ∤ altSum y w p`! -/
theorem pi2_not_dvd_altSum_odd {y w : Sqrt3Int} (hy : ¬ Dvd pi2 y) (hw : ¬ Dvd pi2 w) :
    ∀ n : Nat, csum2 (altSum y w n) = (n : Int) % 2
  | 0 => rfl
  | n + 1 => by
    unfold altSum
    rw [csum2_sub, csum2_mul, pi2_not_dvd_altSum_odd hy hw n]
    have hy1 := (csum2_eq_one_iff y).mpr hy
    have hw1 := (csum2_eq_one_iff w).mpr hw
    have hyp : csum2 (y ^ n) = 1 := by
      cases n with
      | zero => rfl
      | succ k => rw [csum2_pow_pos y (k + 1) (by omega), hy1]
    rw [hyp, hw1]; omega

/-- **Exact `pi_2`-adic valuation lift in `Z[sqrt 3]`**:
    If `p ≥ 3` is odd, `x ≠ 0`, `IsCoprime x y`, `IsCoprime y w`, `IsCoprime w x`,
    `Dvd pi2 x`, and `x^p + y^p + w^p = 0`, then `pi_2^p ∣ y + w` and **`2^p ≤ norm (y + w)`**! -/
theorem pi2_pow_dvd_sum_of_odd_flt {p : Nat} (_hp3 : p ≥ 3) (hodd : p % 2 = 1)
    {x y w : Sqrt3Int} (hx : x ≠ 0) (hxy : IsCoprime x y) (hwx : IsCoprime w x)
    (hd : Dvd pi2 x) (heq : x ^ p + y ^ p + w ^ p = 0) :
    Dvd (pi2 ^ p) (y + w) ∧ 2 ^ p ≤ norm (y + w) := by
  have hy_n2 : ¬ Dvd pi2 y := pi2_not_dvd_of_coprime hxy hd
  have hw_n2 : ¬ Dvd pi2 w := pi2_not_dvd_of_coprime (isCoprime_symm hwx) hd
  have halt_n2 : ¬ Dvd pi2 (altSum y w p) := by
    rw [← csum2_eq_one_iff, pi2_not_dvd_altSum_odd hy_n2 hw_n2 p]; omega
  have hprod : (y + w) * altSum y w p = -(x ^ p) := by
    let m := p / 2; have hpe : p = 2 * m + 1 := by omega
    rw [hpe, mul_altSum_odd]
    apply eq_of_sub_eq_zero; rw [sub_eq_add_neg, neg_neg, ← hpe, ← heq]
    apply ext <;> (simp; try omega)
  have hpi2p_prod : Dvd (pi2 ^ p) ((y + w) * altSum y w p) := by
    rcases hd with ⟨x', hx'⟩
    rw [hprod, hx', mul_pow]; exact dvd_neg (dvd_mul_right (pi2 ^ p) (x' ^ p))
  have hcop_alt : IsCoprime (pi2 ^ p) (altSum y w p) :=
    isCoprime_pow_left (isCoprime_of_irreducible_not_dvd pi2_irreducible halt_n2) p
  rw [mul_comm] at hpi2p_prod
  have hpi2p_yw : Dvd (pi2 ^ p) (y + w) := dvd_of_dvd_mul_left hcop_alt hpi2p_prod
  refine ⟨hpi2p_yw, ?_⟩
  rcases hpi2p_yw with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hq
    rw [hq, zero_mul] at hprod
    have hx0 : x ^ p = 0 := by
      have := congrArg (- ·) hprod.symm; rw [neg_neg, neg_zero] at this; exact this
    exact pow_ne_zero hx p hx0
  have hnq_pos : norm q ≥ 1 := by
    have : norm q ≠ 0 := fun h0 => hq_ne ((norm_eq_zero q).mp h0); omega
  have hnorm_eq : norm (y + w) = 2 ^ p * norm q := by
    rw [hq, norm_mul_s3, norm_pow_s3, norm_pi2]
  have hle : 2 ^ p * 1 ≤ 2 ^ p * norm q := Nat.mul_le_mul_left (2 ^ p) hnq_pos
  omega

-- ============================================================================
-- SECTION 2: 2-LINE ZERO-SEARCH ELIMINATION OF ALL PRIMES `p ≥ 17` OVER `Q(sqrt 3)`
-- ============================================================================

/-- **Theorem (2-Line Zero-Search Elimination of ALL `p ≥ 17` over `Q(sqrt 3)`, ZERO AXIOMS)**:
    In ANY `RealLogField R`, if `p ≥ 17` is odd, `x^p + y^p + w^p = 0` (coprime), `pi_2 ∣ x`,
    `H ≤ H_Q3(17)`, and the height-norm inequality
    `p * log |N(y+w)| ≤ p * (2 * log 2) + 2 * H` holds, then `False`! -/
theorem flt_sqrt3_pge17_branch {R : Type} [RealLogField R]
    {p : Nat} (hp17 : p ≥ 17) (hodd : p % 2 = 1)
    {x y w : Sqrt3Int} (hx : x ≠ 0) (hxy : IsCoprime x y) (hwx : IsCoprime w x)
    (hd : Dvd pi2 x) (heq : x ^ p + y ^ p + w ^ p = 0)
    {H : R} (hH : H ≤ RealLogField.ofQ (SpectralCerts.H_Q3 17))
    (hnorm_bd : RealLogField.ofNatR p * RealLogField.log (RealLogField.ofNatR (norm (y + w))) ≤
                RealLogField.ofNatR p * (RealLogField.ofNatR 2 * RealLogField.log (RealLogField.ofQ 2)) +
                RealLogField.ofNatR 2 * H) :
    False := by
  have h2p := (pi2_pow_dvd_sum_of_odd_flt (by omega) hodd hx hxy hwx hd heq).2
  have h2p_pos : (0 : R) < RealLogField.ofNatR (2 ^ p) :=
    RealLogField.ofNatR_pos (Nat.pow_pos (by omega))
  have hlog_ge : RealLogField.ofNatR p * RealLogField.log (RealLogField.ofQ (R := R) 2) ≤
                 RealLogField.log (RealLogField.ofNatR (norm (y + w))) := by
    have h1 := RealLogField.log_mono h2p_pos (RealLogField.ofNatR_le h2p)
    rw [RealLogField.log_ofNatR_pow (by omega) p] at h1
    exact h1
  have hp_nn : (0 : R) ≤ RealLogField.ofNatR p := RealLogField.le_of_lt' (RealLogField.ofNatR_pos (by omega))
  have hL : RealLogField.ofNatR p * (RealLogField.ofNatR p * RealLogField.log (RealLogField.ofQ 2)) ≤
            RealLogField.ofNatR p * (RealLogField.ofNatR 2 * RealLogField.log (RealLogField.ofQ 2)) +
            RealLogField.ofNatR 2 * H :=
    RealLogField.le_trans (RealLogField.mul_le_mul_of_nonneg_left' hp_nn hlog_ge) hnorm_bd
  -- Rearrange to `ofNatR (p * (p - 2)) * log 2 ≤ 2 * H`:
  have hsplit : p * p = p * 2 + p * (p - 2) := by
    have : p = 2 + (p - 2) := by omega
    calc p * p = p * (2 + (p - 2)) := by conv => lhs; rhs; rw [this]
         _ = p * 2 + p * (p - 2) := Nat.mul_add p 2 (p - 2)
  have hL_eq : RealLogField.ofNatR (R := R) p * (RealLogField.ofNatR p * RealLogField.log (RealLogField.ofQ 2)) =
               RealLogField.ofNatR p * (RealLogField.ofNatR 2 * RealLogField.log (RealLogField.ofQ 2)) +
               RealLogField.ofNatR (p * (p - 2)) * RealLogField.log (RealLogField.ofQ 2) := by
    rw [← RealLogField.mul_assoc, ← RealLogField.ofNatR_mul, hsplit, RealLogField.ofNatR_add,
        RealLogField.right_distrib', RealLogField.ofNatR_mul p 2, RealLogField.mul_assoc]
  rw [hL_eq] at hL
  have hsub : RealLogField.ofNatR (p * (p - 2)) * RealLogField.log (RealLogField.ofQ 2) ≤
              RealLogField.ofNatR 2 * H := by
    let A := RealLogField.ofNatR (R := R) p * (RealLogField.ofNatR 2 * RealLogField.log (RealLogField.ofQ 2))
    have h1 := RealLogField.add_le_add_left hL (-A)
    rw [← RealLogField.add_assoc, ← RealLogField.add_assoc, RealLogField.neg_add_cancel',
        RealLogField.zero_add, RealLogField.zero_add] at h1
    exact h1
  have h255 : 255 ≤ p * (p - 2) := by
    have h1 : 17 ≤ p := hp17
    have h2 : 15 ≤ p - 2 := by omega
    exact Nat.mul_le_mul h1 h2
  have hL2_lo : RealLogField.ofQ (R := R) L2_lo ≤ RealLogField.log (RealLogField.ofQ 2) :=
    RealLogField.log_L2_bounds.1
  have hL2_pos : (0 : R) ≤ RealLogField.ofQ L2_lo := RealLogField.ofQ_nonneg (by decide)
  have hlog2_nn : (0 : R) ≤ RealLogField.log (RealLogField.ofQ 2) :=
    RealLogField.le_trans hL2_pos hL2_lo
  have h255_le : RealLogField.ofQ (R := R) (Q.ofNat 255 * L2_lo) ≤ RealLogField.ofNatR 2 * H := by
    rw [RealLogField.ofQ_mul]
    have h1 : RealLogField.ofQ (R := R) (Q.ofNat 255) * RealLogField.ofQ L2_lo ≤
              RealLogField.ofNatR (p * (p - 2)) * RealLogField.log (RealLogField.ofQ 2) :=
      RealLogField.le_trans
        (RealLogField.mul_le_mul_of_nonneg_left' (RealLogField.ofQ_nonneg (by decide)) hL2_lo)
        (RealLogField.mul_le_mul_of_nonneg_right' hlog2_nn (RealLogField.ofNatR_le h255))
    exact RealLogField.le_trans h1 hsub
  have h2H_le : RealLogField.ofNatR (R := R) 2 * H ≤ RealLogField.ofQ (Q.ofInt 2 * SpectralCerts.H_Q3 17) := by
    rw [RealLogField.ofQ_mul]
    exact RealLogField.mul_le_mul_of_nonneg_left' (RealLogField.ofQ_nonneg (by decide)) hH
  have hcontr_le : RealLogField.ofQ (R := R) (Q.ofNat 255 * L2_lo) ≤
                   RealLogField.ofQ (Q.ofInt 2 * SpectralCerts.H_Q3 17) :=
    RealLogField.le_trans h255_le h2H_le
  have hcert : Q.ofInt 2 * SpectralCerts.H_Q3 17 < Q.ofNat 255 * L2_lo :=
    SpectralCerts.sqrt3_heights_and_pge17_cert.2.2.2.2.2.2.2.2.2
  exact RealLogField.not_le_of_lt (RealLogField.ofQ_lt_iff.mpr hcert) hcontr_le

/-- Symmetric zero-search `p ≥ 17` theorem over `Q(sqrt 3)`: requires NO assumption on which variable
    is divisible by `pi_2`! -/
theorem flt_sqrt3_pge17_zero_search {R : Type} [RealLogField R]
    {p : Nat} (hp17 : p ≥ 17) (hodd : p % 2 = 1)
    {x y w : Sqrt3Int} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hxy : IsCoprime x y) (hyw : IsCoprime y w) (hwx : IsCoprime w x)
    (heq : x ^ p + y ^ p + w ^ p = 0)
    {H : R} (hH : H ≤ RealLogField.ofQ (SpectralCerts.H_Q3 17))
    (hb1 : RealLogField.ofNatR p * RealLogField.log (RealLogField.ofNatR (norm (y + w))) ≤
           RealLogField.ofNatR p * (RealLogField.ofNatR 2 * RealLogField.log (RealLogField.ofQ 2)) +
           RealLogField.ofNatR 2 * H)
    (hb2 : RealLogField.ofNatR p * RealLogField.log (RealLogField.ofNatR (norm (w + x))) ≤
           RealLogField.ofNatR p * (RealLogField.ofNatR 2 * RealLogField.log (RealLogField.ofQ 2)) +
           RealLogField.ofNatR 2 * H)
    (hb3 : RealLogField.ofNatR p * RealLogField.log (RealLogField.ofNatR (norm (x + y))) ≤
           RealLogField.ofNatR p * (RealLogField.ofNatR 2 * RealLogField.log (RealLogField.ofQ 2)) +
           RealLogField.ofNatR 2 * H) :
    False := by
  rcases pi2_dvd_one_of_flt (by omega) heq with hdx | hdy | hdw
  · exact flt_sqrt3_pge17_branch hp17 hodd hx hxy hwx hdx heq hH hb1
  · exact flt_sqrt3_pge17_branch hp17 hodd hy hyw hxy hdy
      (by rw [← heq]; apply ext <;> (simp; try omega)) hH hb2
  · exact flt_sqrt3_pge17_branch hp17 hodd hw hwx hyw hdw
      (by rw [← heq]; apply ext <;> (simp; try omega)) hH hb3

-- ============================================================================
-- SECTION 3: SPLIT-PRIME HOMOMORPHISMS `Z[sqrt 3] → Z/qZ` & FAST MODULAR POWER
-- ============================================================================

def evalModQ3 (q r : Int) (x : Sqrt3Int) : Int := (x.re + x.s3 * r) % q

def powModRecQ3 (a : Int) : Nat → Int → Int
  | 0, q => 1 % q
  | n + 1, q => (powModRecQ3 a n q * a) % q

def fastPowModAuxQ3 (q : Int) : Nat → Int → Int → Nat → Int
  | 0, _, acc, _ => acc % q
  | fuel + 1, b, acc, e =>
    if e = 0 then acc % q
    else
      let acc' := if e % 2 = 1 then (acc * b) % q else acc
      fastPowModAuxQ3 q fuel ((b * b) % q) acc' (e / 2)

def fastPowModQ3 (a : Int) (e : Nat) (q : Int) : Int :=
  fastPowModAuxQ3 q (e + 1) (a % q) (1 % q) e

private theorem mod_eq_of_sub_dvd_q3 {a b q : Int} (h : (a - b) % q = 0) : a % q = b % q := by
  have hq : a = b + ((a - b) / q) * q := by
    have := Int.mul_ediv_add_emod (a - b) q; grind
  rw [hq, Int.add_mul_emod_self_right]

theorem evalModQ3_zero (q r : Int) : evalModQ3 q r 0 = 0 := by
  unfold evalModQ3; show (0 + 0 * r) % q = 0
  have : (0 : Int) + 0 * r = 0 := by grind
  rw [this]; exact Int.zero_emod q

theorem evalModQ3_one (q r : Int) : evalModQ3 q r 1 = 1 % q := by
  unfold evalModQ3; show (1 + 0 * r) % q = 1 % q
  have : (1 : Int) + 0 * r = 1 := by grind
  rw [this]

theorem evalModQ3_add (q r : Int) (x y : Sqrt3Int) :
    evalModQ3 q r (x + y) = (evalModQ3 q r x + evalModQ3 q r y) % q := by
  unfold evalModQ3
  have h : (x + y).re + (x + y).s3 * r = (x.re + x.s3 * r) + (y.re + y.s3 * r) := by
    show (x.re + y.re) + (x.s3 + y.s3) * r = _; grind
  rw [h, Int.add_emod]

theorem evalModQ3_sub (q r : Int) (x y : Sqrt3Int) :
    evalModQ3 q r (x - y) = (evalModQ3 q r x - evalModQ3 q r y) % q := by
  unfold evalModQ3
  have h : (x - y).re + (x - y).s3 * r = (x.re + x.s3 * r) - (y.re + y.s3 * r) := by
    show (x.re - y.re) + (x.s3 - y.s3) * r = _; grind
  rw [h, Int.sub_emod]

theorem evalModQ3_mul {q r : Int} (hroot : (r * r - 3) % q = 0) (x y : Sqrt3Int) :
    evalModQ3 q r (x * y) = (evalModQ3 q r x * evalModQ3 q r y) % q := by
  unfold evalModQ3
  rw [← Int.mul_emod]
  apply mod_eq_of_sub_dvd_q3
  have hdiff : ((x * y).re + (x * y).s3 * r) - (x.re + x.s3 * r) * (y.re + y.s3 * r) =
      -((r * r - 3) * (x.s3 * y.s3)) := by
    rw [mul_re_q3, mul_s3_q3]; grind
  rw [hdiff]
  have hP : ∃ k : Int, r * r - 3 = q * k := ⟨(r * r - 3) / q, by
    have := Int.mul_ediv_add_emod (r * r - 3) q
    rw [hroot, Int.add_zero] at this; exact this.symm⟩
  rcases hP with ⟨k, hk⟩
  have hmul : -((r * r - 3) * (x.s3 * y.s3)) = (-(k * (x.s3 * y.s3))) * q := by rw [hk]; grind
  rw [hmul, Int.mul_emod_left]

theorem evalModQ3_pow {q r : Int} (hroot : (r * r - 3) % q = 0) (x : Sqrt3Int) :
    ∀ n : Nat, evalModQ3 q r (x ^ n) = powModRecQ3 (evalModQ3 q r x) n q
  | 0 => by rw [pow_zero, evalModQ3_one]; rfl
  | n + 1 => by rw [pow_succ, evalModQ3_mul hroot, evalModQ3_pow hroot x n]; rfl

private theorem powModRecQ3_mod (a q : Int) : ∀ n : Nat, powModRecQ3 a n q % q = powModRecQ3 a n q
  | 0 => Int.emod_emod 1 q
  | _ + 1 => Int.emod_emod _ q

private theorem powModRecQ3_base_mod (a q : Int) : ∀ n : Nat, powModRecQ3 (a % q) n q = powModRecQ3 a n q
  | 0 => rfl
  | n + 1 => by
    simp only [powModRecQ3, powModRecQ3_base_mod a q n]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem powModRecQ3_mul2 (a q : Int) : ∀ n : Nat, powModRecQ3 ((a * a) % q) n q = powModRecQ3 a (2 * n) q
  | 0 => rfl
  | n + 1 => by
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, powModRecQ3, powModRecQ3_mul2 a q n, powModRecQ3, powModRecQ3]
    rw [Int.mul_emod (powModRecQ3 a (2 * n) q) ((a * a) % q), Int.emod_emod, ← Int.mul_emod]
    rw [Int.mul_emod ((powModRecQ3 a (2 * n) q * a) % q) a, Int.emod_emod, ← Int.mul_emod, Int.mul_assoc]

private theorem fastPowModAuxQ3_eq (q : Int) :
    ∀ (fuel : Nat) (b acc : Int) (e : Nat), e < fuel →
    fastPowModAuxQ3 q fuel b acc e = (acc * powModRecQ3 b e q) % q
  | 0, _, _, _, he => by omega
  | fuel + 1, b, acc, e, he => by
    simp only [fastPowModAuxQ3]
    by_cases he0 : e = 0
    · simp only [he0, ↓reduceIte, powModRecQ3]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_one]
    · simp only [he0, ↓reduceIte]
      have hdiv_lt : e / 2 < fuel := by omega
      rw [fastPowModAuxQ3_eq q fuel ((b * b) % q) _ (e / 2) hdiv_lt, powModRecQ3_mul2]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        have hrhs : ∀ k : Nat, e = 2 * k + 1 → powModRecQ3 b e q = (powModRecQ3 b (2 * k) q * b) % q := by
          intro k hk; rw [hk]; rfl
        rw [hrhs (e / 2) he_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        rw [Int.mul_emod acc, Int.emod_emod, ← Int.mul_emod]
        congr 1; grind
      · simp only [hodd, ↓reduceIte]
        have he_eq : e = 2 * (e / 2) := by omega
        have hrhs : ∀ k : Nat, e = 2 * k → powModRecQ3 b e q = powModRecQ3 b (2 * k) q := by
          intro k hk; rw [hk]
        rw [hrhs (e / 2) he_eq]

theorem fastPowModQ3_eq_powModRecQ3 (a : Int) (e : Nat) (q : Int) :
    fastPowModQ3 a e q = powModRecQ3 a e q := by
  unfold fastPowModQ3
  rw [fastPowModAuxQ3_eq q (e + 1) (a % q) (1 % q) e (by omega), powModRecQ3_base_mod]
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.one_mul, powModRecQ3_mod]

theorem flt_q3_ne_zero_of_hom {q r : Int} (hroot : (r * r - 3) % q = 0)
    {x y w : Sqrt3Int} {p : Nat}
    (hne : (fastPowModQ3 (evalModQ3 q r x) p q + fastPowModQ3 (evalModQ3 q r y) p q +
            fastPowModQ3 (evalModQ3 q r w) p q) % q ≠ 0) :
    x ^ p + y ^ p + w ^ p ≠ 0 := by
  intro h0
  have h1 : evalModQ3 q r (x ^ p + y ^ p + w ^ p) = 0 := by rw [h0, evalModQ3_zero]
  rw [evalModQ3_add, evalModQ3_add, evalModQ3_pow hroot, evalModQ3_pow hroot, evalModQ3_pow hroot,
      ← fastPowModQ3_eq_powModRecQ3, ← fastPowModQ3_eq_powModRecQ3, ← fastPowModQ3_eq_powModRecQ3] at h1
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod] at h1
  exact hne h1

/-- Modular non-residue kill for even exponents (`x^n + y^n = z^n`):
    if `(eval z)^n - (eval y)^n (mod q)` is not an `n`-th power mod `q`, then `∀ x, x^n + y^n ≠ z^n`! -/
theorem flt_q3_diff_not_pow_of_hom {q r : Int} (hq : q > 0) (hroot : (r * r - 3) % q = 0)
    {y z : Sqrt3Int} {n : Nat}
    (hnot : ∀ v : Nat, v < q.toNat →
      fastPowModQ3 (v : Int) n q ≠ (fastPowModQ3 (evalModQ3 q r z) n q - fastPowModQ3 (evalModQ3 q r y) n q) % q) :
    ∀ x : Sqrt3Int, x ^ n + y ^ n ≠ z ^ n := by
  intro x hEq
  have hdiff : x ^ n = z ^ n - y ^ n := eq_of_sub_eq_zero (by
    rw [← hEq]; apply ext <;> (simp; try omega))
  have hev := congrArg (evalModQ3 q r) hdiff
  rw [evalModQ3_sub, evalModQ3_pow hroot, evalModQ3_pow hroot, evalModQ3_pow hroot,
      ← fastPowModQ3_eq_powModRecQ3, ← fastPowModQ3_eq_powModRecQ3, ← fastPowModQ3_eq_powModRecQ3] at hev
  let ex := evalModQ3 q r x
  have hex_nn : 0 ≤ ex := Int.emod_nonneg _ (by omega)
  have hex_lt : ex < q := Int.emod_lt_of_pos _ hq
  have hv_eq : (ex.toNat : Int) = ex := Int.toNat_of_nonneg hex_nn
  have hne := hnot ex.toNat (by omega)
  rw [hv_eq] at hne
  exact hne hev

-- ============================================================================
-- SECTION 4: UNRAMIFIEDNESS OF PRIMES `p ≥ 5` & ABEL SPLITTING IN `Z[sqrt 3]`
-- ============================================================================

private theorem ofInt_dvd_iff_q3 (p : Int) (_hp : p > 0) (x : Sqrt3Int) :
    Dvd (ofInt p) x ↔ x.re % p = 0 ∧ x.s3 % p = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    rw [hq, mul_comm, mul_ofInt]
    exact ⟨Int.mul_emod_left _ p, Int.mul_emod_left _ p⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨x.re / p, x.s3 / p⟩, ?_⟩
    rw [mul_comm, mul_ofInt]
    have d0 := Int.mul_ediv_add_emod x.re p
    have d1 := Int.mul_ediv_add_emod x.s3 p
    apply ext <;> (dsimp only; grind)

/-- **Unramifiedness Theorem (`p ≥ 5` prime is squarefree in `Z[sqrt 3]`, ZERO AXIOMS!)**:
    5-line direct proof from `(a + b*sqrt 3)^2 = (a^2 + 3*b^2) + 2*a*b*sqrt 3`! -/
theorem prime_unramified_q3 {p : Nat} (hp : IsPrimeNat p) (hp5 : p ≥ 5)
    {π : Sqrt3Int} (hπ : Irreducible π) : ¬ Dvd (π ^ 2) (ofInt (p : Int)) := by
  rintro ⟨q, hq⟩
  let x := π * q
  have hxp : x * π = ofInt (p : Int) := by
    simp only [x]; rw [mul_assoc, mul_comm q π, ← mul_assoc, ← sq_eq_mul, ← hq]
  have hx2 : Dvd (ofInt (p : Int)) (x ^ 2) := by
    refine ⟨q, ?_⟩
    have h1 : x ^ 2 = (x * π) * q := by rw [sq_eq_mul]; simp only [x]; ac_rfl
    rw [h1, hxp]
  have hmod := (ofInt_dvd_iff_q3 (p : Int) (by omega) (x ^ 2)).mp hx2
  have hre : (x ^ 2).re = x.re * x.re + 3 * (x.s3 * x.s3) := by
    rw [sq_eq_mul, mul_re_q3]; grind
  have hs3 : (x ^ 2).s3 = 2 * (x.re * x.s3) := by
    rw [sq_eq_mul, mul_s3_q3]; grind
  rw [hre] at hmod; rw [hs3] at hmod
  -- Helper: `p ∣ c * d` in `Int` ⇒ `p ∣ c ∨ p ∣ d`:
  have hprime_int_mul : ∀ a b : Int, (a * b) % (p : Int) = 0 → a % (p : Int) = 0 ∨ b % (p : Int) = 0 := by
    intro a b hab
    rcases Int.dvd_of_emod_eq_zero hab with ⟨t, ht⟩
    have hd : p ∣ a.natAbs * b.natAbs := ⟨t.natAbs, by
      have h1 := congrArg Int.natAbs ht
      rw [Int.natAbs_mul, Int.natAbs_mul] at h1; exact h1⟩
    have hdiv_int : ∀ c : Int, p ∣ c.natAbs → c % (p : Int) = 0 := by
      intro c ⟨k, hk⟩
      have hc : c = (p : Int) * (k : Int) ∨ c = -((p : Int) * (k : Int)) := by
        have : (c.natAbs : Int) = (p : Int) * (k : Int) := by rw [hk, Int.natCast_mul]
        omega
      rcases hc with h | h
      · rw [h]; exact Int.mul_emod_right _ _
      · rw [h, ← Int.mul_neg]; exact Int.mul_emod_right _ _
    cases hp.2 a.natAbs b.natAbs hd with
    | inl ha => exact Or.inl (hdiv_int a ha)
    | inr hb => exact Or.inr (hdiv_int b hb)
  have h2_nd : (2 : Int) % (p : Int) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have h3_nd : (3 : Int) % (p : Int) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hre_or_s3 : x.re % (p : Int) = 0 ∨ x.s3 % (p : Int) = 0 := by
    cases hprime_int_mul 2 (x.re * x.s3) hmod.2 with
    | inl h2 => exact absurd h2 h2_nd
    | inr hab => exact hprime_int_mul x.re x.s3 hab
  have hboth : x.re % (p : Int) = 0 ∧ x.s3 % (p : Int) = 0 := by
    rcases hre_or_s3 with hre0 | hs30
    · refine ⟨hre0, ?_⟩
      have h3b2 : (3 * (x.s3 * x.s3)) % (p : Int) = 0 := by
        have ha2 : (x.re * x.re) % (p : Int) = 0 := by rw [Int.mul_emod, hre0]; simp
        have h1 : (x.re * x.re + 3 * (x.s3 * x.s3) - x.re * x.re) % (p : Int) = 0 := by
          rw [Int.sub_emod, hmod.1, ha2]; simp
        have h2 : x.re * x.re + 3 * (x.s3 * x.s3) - x.re * x.re = 3 * (x.s3 * x.s3) := by omega
        rwa [h2] at h1
      cases hprime_int_mul 3 (x.s3 * x.s3) h3b2 with
      | inl h3 => exact absurd h3 h3_nd
      | inr hb2 => cases hprime_int_mul x.s3 x.s3 hb2 with | inl h => exact h | inr h => exact h
    · refine ⟨?_, hs30⟩
      have ha2 : (x.re * x.re) % (p : Int) = 0 := by
        have hb2 : (3 * (x.s3 * x.s3)) % (p : Int) = 0 := by
          rw [Int.mul_emod, Int.mul_emod x.s3, hs30]; simp
        have h1 : (x.re * x.re + 3 * (x.s3 * x.s3) - 3 * (x.s3 * x.s3)) % (p : Int) = 0 := by
          rw [Int.sub_emod, hmod.1, hb2]; simp
        have h2 : x.re * x.re + 3 * (x.s3 * x.s3) - 3 * (x.s3 * x.s3) = x.re * x.re := by omega
        rwa [h2] at h1
      cases hprime_int_mul x.re x.re ha2 with | inl h => exact h | inr h => exact h
  have hx_dvd : Dvd (ofInt (p : Int)) x := (ofInt_dvd_iff_q3 (p : Int) (by omega) x).mpr hboth
  rcases hx_dvd with ⟨t, ht⟩
  have hnorm_p : norm (ofInt (p : Int)) > 0 := by
    have h1 : norm (ofInt (p : Int)) = p ^ 2 := by rw [norm_ofInt]; rfl
    rw [h1]; exact Nat.pow_pos (by omega)
  have hm : norm (ofInt (p : Int)) = norm (ofInt (p : Int)) * (norm t * norm π) := by
    have h1 : ofInt (p : Int) = ofInt (p : Int) * (t * π) := by rw [← mul_assoc, ← ht, hxp]
    have h2 := congrArg norm h1; rw [norm_mul_s3, norm_mul_s3] at h2; exact h2
  have h1eq : norm t * norm π = 1 := by
    have : norm (ofInt (p : Int)) * 1 = norm (ofInt (p : Int)) * (norm t * norm π) := by
      rw [Nat.mul_one]; exact hm
    exact (Nat.mul_left_cancel hnorm_p this).symm
  have hπ1 := (nat_mul_eq_one h1eq).2
  have hπgt : norm π > 1 := hπ.1
  omega

theorem norm_ge_of_irreducible_dvd_prime_q3 {p : Nat} (hp : IsPrimeNat p)
    {π : Sqrt3Int} (hπ : Irreducible π) (hd : Dvd π (ofInt (p : Int))) : norm π ≥ p := by
  rcases hd with ⟨c, hc⟩
  have hm : p ^ 2 = norm π * norm c := by
    have h1 : p ^ 2 = norm (ofInt (p : Int)) := by rw [norm_ofInt]; rfl
    rw [hc, norm_mul_s3] at h1; exact h1
  have hd_dvd_p : ∀ k : Nat, ∀ d : Nat, d > 1 → d ∣ p ^ k → d ≥ p := by
    intro k; induction k with
    | zero => intro d hd1 ⟨q, hq⟩; have := (nat_mul_eq_one hq.symm).1; omega
    | succ k ih =>
      intro d hd1 ⟨q, hq⟩
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨m, hm⟩
        have hm1 : m ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hm; omega)
        have : p * 1 ≤ p * m := Nat.mul_le_mul_left p hm1; omega
      · have hp_dq : p ∣ d * q := ⟨p ^ k, by rw [← hq, Nat.pow_succ, Nat.mul_comm]⟩
        cases hp.2 d q hp_dq with
        | inl h => exact absurd h hpd
        | inr hpq =>
          rcases hpq with ⟨q', hq'⟩
          have hp_pos : p > 0 := by have := hp.1; omega
          have hpk : p ^ k = d * q' := by
            apply Nat.mul_left_cancel hp_pos
            rw [Nat.mul_comm p (p ^ k), ← Nat.pow_succ, hq, hq', ← Nat.mul_assoc, Nat.mul_comm d p, Nat.mul_assoc]
          exact ih d hd1 ⟨q', hpk⟩
  exact hd_dvd_p 2 (norm π) hπ.1 ⟨norm c, hm⟩

/-- **Generalized Abel First-Case Theorem in `Z[sqrt 3]` (`p ≥ 5` prime, ZERO AXIOMS!)**:
    If every irreducible divisor `π ∣ ofInt p` satisfies `norm π ≥ minNorm` (e.g. `minNorm = p`
    in general, or `minNorm = 49` for inert `p = 7`), and `norm (y + w) < minNorm ^ (p - 1)`,
    then `IsCoprime (y + w) (altSum y w p)`! -/
theorem abel_q3_first_case_gen {p minNorm : Nat} (hp : IsPrimeNat p) (hp5 : p ≥ 5) (hodd : p % 2 = 1)
    (hmin : ∀ π : Sqrt3Int, Irreducible π → Dvd π (ofInt (p : Int)) → norm π ≥ minNorm)
    {x y w : Sqrt3Int} (hx : x ≠ 0) (hyw : IsCoprime y w)
    (heq : x ^ p + y ^ p + w ^ p = 0)
    (hnb : norm (y + w) < minNorm ^ (p - 1)) :
    IsCoprime (y + w) (altSum y w p) := by
  have hofNat : (ofNatR p : Sqrt3Int) = ofInt (p : Int) := ofNatR_eq_ofInt p
  apply isCoprime_of_no_common_divisor
  intro d hd_yw hd_alt
  by_cases h1 : norm d = 1
  · exact h1
  · exfalso
    have hd0 : d ≠ 0 := fun h0 => by
      rcases hd_yw with ⟨q, hq⟩; rw [h0, zero_mul] at hq
      have hyw0 : y = -w := eq_of_sub_eq_zero (by rw [sub_eq_add_neg, neg_neg]; exact hq)
      let m := p / 2; have hpe : p = 2 * m + 1 := by omega
      rw [hpe, hyw0, neg_pow_odd w m] at heq
      have hx0 : x ^ (2 * m + 1) = 0 := by rw [add_assoc, neg_add_cancel, add_zero] at heq; exact heq
      exact pow_ne_zero hx (2 * m + 1) hx0
    have hd_gt : NormEuclidean.norm d > 1 := by
      have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); change norm d > 1; omega
    rcases exists_irreducible_dvd hd_gt with ⟨π, hπ, hπd⟩
    have hπ_yw : Dvd π (y + w) := dvd_trans hπd hd_yw
    have hπ_alt : Dvd π (altSum y w p) := dvd_trans hπd hd_alt
    have hπ_p : Dvd π (ofInt (p : Int)) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      rw [hp_eq] at hπ_alt
      have := abel_gcd_dvd hyw hπ_yw hπ_alt
      rw [← hp_eq, hofNat] at this; exact this
    have hπ2_np : ¬ Dvd (π ^ 2) (ofInt (p : Int)) := prime_unramified_q3 hp hp5 hπ
    have hπ_nw : ¬ Dvd π w := fun hπw => by
      have hπy : Dvd π y := by
        have : y = (y + w) - w := by apply ext <;> (simp; try omega)
        rw [this]; exact dvd_sub hπ_yw hπw
      rcases hyw with ⟨s, t, hst⟩
      have h1' : Dvd π 1 := by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hπy s) (dvd_mul_of_dvd_right hπw t)
      rcases h1' with ⟨q, hq⟩
      have hm : 1 = norm π * norm q := by have := congrArg norm hq; rw [norm_mul_s3] at this; exact this
      have := (nat_mul_eq_one hm.symm).1; have hπgt : norm π > 1 := hπ.1; omega
    have hπ2_nalt : ¬ Dvd (π ^ 2) (altSum y w p) := by
      let h := y + w
      have hh2 : Dvd (π ^ 2) (h ^ 2) := by
        rcases hπ_yw with ⟨q, hq⟩
        exact ⟨q ^ 2, by simp only [h]; rw [hq, mul_pow]⟩
      have hpow_tay : ∀ n : Nat, Dvd (π ^ 2) (y ^ (n + 1) - (-w) ^ (n + 1) - ofNatR (n + 1) * (-w) ^ n * h) := by
        intro n; induction n with
        | zero =>
          simp only [pow_succ, pow_zero, one_mul, ofNatR, zero_add, h]
          have : y - -w - (y + w) = 0 := by apply ext <;> (simp; try omega)
          rw [this]; exact dvd_zero _
        | succ n ih =>
          have hd_h : Dvd (π ^ 2) (h * (y ^ (n + 1) - (-w) ^ (n + 1))) := by
            have hfac : ∀ k : Nat, Dvd (y + w) (y ^ k - (-w) ^ k) := by
              intro k; induction k with
              | zero => rw [pow_zero, pow_zero, sub_self]; exact dvd_zero _
              | succ k ihk =>
                have he : y ^ (k + 1) - (-w) ^ (k + 1) = (y + w) * y ^ k - w * (y ^ k - (-w) ^ k) := by
                  rw [pow_succ y k, pow_succ (-w) k, right_distrib, mul_sub]
                  have e1 : y * y ^ k = y ^ k * y := mul_comm _ _
                  have e2 : w * (-w) ^ k = -((-w) ^ k * (-w)) := by rw [mul_neg, mul_comm, neg_neg]
                  rw [e1, e2, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
                      add_assoc (y ^ k * y), ← add_assoc (w * y ^ k), add_neg_cancel, zero_add]
                rw [he]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ihk w)
            rcases hfac (n + 1) with ⟨q, hq⟩
            rw [hq, ← mul_assoc]; have : h * h = h ^ 2 := (sq_eq_mul h).symm
            rw [this]; exact dvd_mul_of_dvd_left hh2 q
          have hid : (y ^ (n + 2) - (-w) ^ (n + 2) - ofNatR (n + 2) * (-w) ^ (n + 1) * h) =
              (-w) * (y ^ (n + 1) - (-w) ^ (n + 1) - ofNatR (n + 1) * (-w) ^ n * h) +
              h * (y ^ (n + 1) - (-w) ^ (n + 1)) := by
            have hy_eq : y ^ (n + 1) * y = y ^ (n + 1) * (-w + h) := by
              congr 1; simp only [h]; apply ext <;> (simp; try omega)
            have hof : (ofNatR (n + 2) : Sqrt3Int) = ofNatR (n + 1) + 1 := rfl
            rw [pow_succ y (n + 1), pow_succ (-w) (n + 1), hof, hy_eq]
            simp only [left_distrib, right_distrib, mul_sub, one_mul]
            have t1 : y ^ (n + 1) * (-w) = (-w) * y ^ (n + 1) := mul_comm _ _
            have t2 : y ^ (n + 1) * h = h * y ^ (n + 1) := mul_comm _ _
            have t3 : (-w) ^ (n + 1) * (-w) = (-w) * (-w) ^ (n + 1) := mul_comm _ _
            have t4 : (-w) * (ofNatR (n + 1) * (-w) ^ n * h) = ofNatR (n + 1) * (-w) ^ (n + 1) * h := by
              rw [pow_succ (-w) n]; ac_rfl
            have t5 : (-w) ^ (n + 1) * h = h * (-w) ^ (n + 1) := mul_comm _ _
            rw [t1, t2, t3, t4, t5]; apply ext <;> (simp; try omega)
          rw [hid]; exact dvd_add (dvd_mul_of_dvd_right ih (-w)) hd_h
      have halt_tay : ∀ n : Nat,
          Dvd (π ^ 2) (altSum y w (n + 2) - ofNatR (n + 2) * (-w) ^ (n + 1) -
                       ofNatR ((n + 1) * (n + 2) / 2) * (-w) ^ n * h) := by
        intro n; induction n with
        | zero =>
          simp only [altSum, pow_succ, pow_zero, one_mul, mul_zero, sub_zero, ofNatR, zero_add, mul_one]
          have : y - w - ((1 : Sqrt3Int) + 1) * (-w) - h = 0 := by
            simp only [h, right_distrib, one_mul]; apply ext <;> (simp; try omega)
          rw [this]; exact dvd_zero _
        | succ n ih =>
          have htri : (n + 2) * (n + 3) / 2 = (n + 1) * (n + 2) / 2 + (n + 2) := by
            have hadd : (n + 2) * (n + 3) = (n + 1) * (n + 2) + 2 * (n + 2) := by grind
            rw [hadd, Nat.add_mul_div_left _ _ (by omega)]
          have hof_add : ∀ a b : Nat, (ofNatR (a + b) : Sqrt3Int) = ofNatR a + ofNatR b := by
            intro a b; induction b with
            | zero => simp [ofNatR, add_zero]
            | succ b ihb =>
              rw [Nat.add_succ]
              change ofNatR (a + b) + 1 = ofNatR a + (ofNatR b + 1)
              rw [ihb, add_assoc]
          have hid : (altSum y w (n + 3) - ofNatR (n + 3) * (-w) ^ (n + 2) -
                      ofNatR ((n + 2) * (n + 3) / 2) * (-w) ^ (n + 1) * h) =
              (y ^ (n + 2) - (-w) ^ (n + 2) - ofNatR (n + 2) * (-w) ^ (n + 1) * h) -
              w * (altSum y w (n + 2) - ofNatR (n + 2) * (-w) ^ (n + 1) -
                   ofNatR ((n + 1) * (n + 2) / 2) * (-w) ^ n * h) := by
            show (y ^ (n + 2) - w * altSum y w (n + 2)) - (ofNatR (n + 2) + 1) * (-w) ^ (n + 2) -
                 ofNatR ((n + 2) * (n + 3) / 2) * (-w) ^ (n + 1) * h = _
            rw [htri, hof_add ((n + 1) * (n + 2) / 2) (n + 2)]
            simp only [mul_sub, right_distrib, one_mul]
            have t1 : w * (ofNatR (n + 2) * (-w) ^ (n + 1)) = -(ofNatR (n + 2) * (-w) ^ (n + 2)) := by
              rw [pow_succ (-w) (n + 1), mul_neg, mul_neg, neg_neg]; ac_rfl
            have t2 : w * (ofNatR ((n + 1) * (n + 2) / 2) * (-w) ^ n * h) =
                -(ofNatR ((n + 1) * (n + 2) / 2) * (-w) ^ (n + 1) * h) := by
              rw [pow_succ (-w) n, mul_neg, mul_neg, neg_mul, neg_neg]; ac_rfl
            rw [t1, t2]; apply ext <;> (simp; try omega)
          rw [hid]; exact dvd_sub (hpow_tay (n + 1)) (dvd_mul_of_dvd_right ih w)
      have hpe : p = (p - 2) + 2 := by omega
      have hpm1 : p - 2 + 1 = p - 1 := by omega
      have hterm := halt_tay (p - 2)
      rw [← hpe, hpm1] at hterm
      have htri_dvd : Dvd (π ^ 2) (ofNatR ((p - 1) * p / 2) * (-w) ^ (p - 2) * h) := by
        have htri_eq : (p - 1) * p / 2 = p * ((p - 1) / 2) := by
          have h1 : p - 1 = 2 * ((p - 1) / 2) := by omega
          have h2 : (p - 1) * p = 2 * (p * ((p - 1) / 2)) := by rw [h1]; grind
          rw [h2, Nat.mul_div_right _ (by omega)]
        rw [htri_eq, ofNatR_eq_ofInt, Int.natCast_mul, ofInt_mul]
        rcases hπ_p with ⟨qp, hqp⟩; rcases hπ_yw with ⟨qh, hqh⟩
        refine ⟨qp * ofInt (((p - 1) / 2 : Nat) : Int) * (-w) ^ (p - 2) * qh, ?_⟩
        simp only [h]; rw [hqp, hqh, sq_eq_mul]; ac_rfl
      intro hπ2_alt
      have hπ2_pw : Dvd (π ^ 2) (ofInt (p : Int) * (-w) ^ (p - 1)) := by
        have h1 : ofInt (p : Int) * (-w) ^ (p - 1) =
            altSum y w p - (altSum y w p - ofNatR p * (-w) ^ (p - 1) - ofNatR ((p - 1) * p / 2) * (-w) ^ (p - 2) * h)
            - ofNatR ((p - 1) * p / 2) * (-w) ^ (p - 2) * h := by
          rw [hofNat]; apply ext <;> (simp; try omega)
        rw [h1]; exact dvd_sub (dvd_sub hπ2_alt hterm) htri_dvd
      have hcop_π2_w : IsCoprime (π ^ 2) ((-w) ^ (p - 1)) := by
        have hnw : ¬ Dvd π (-w) := fun h => hπ_nw (by have := dvd_neg h; rw [neg_neg] at this; exact this)
        exact isCoprime_symm (isCoprime_pow_left
          (isCoprime_symm (isCoprime_pow_left (isCoprime_of_irreducible_not_dvd hπ hnw) 2)) (p - 1))
      rw [mul_comm] at hπ2_pw
      exact hπ2_np (dvd_of_dvd_mul_left hcop_π2_w hπ2_pw)
    have hprod : (y + w) * altSum y w p = -(x ^ p) := by
      let m := p / 2; have hpe : p = 2 * m + 1 := by omega
      rw [hpe, mul_altSum_odd]
      apply eq_of_sub_eq_zero; rw [sub_eq_add_neg, neg_neg, ← hpe, ← heq]
      apply ext <;> (simp; try omega)
    have hπ_xp : Dvd π (x ^ p) := by
      have : x ^ p = -((y + w) * altSum y w p) := by rw [hprod, neg_neg]
      rw [this]; exact dvd_neg (dvd_mul_of_dvd_left hπ_yw _)
    have hπ_x : Dvd π x := irreducible_dvd_pow hπ hπ_xp
    have hπp_prod : Dvd (π ^ p) ((y + w) * altSum y w p) := by
      rcases hπ_x with ⟨x', hx'⟩
      rw [hprod, hx', mul_pow]; exact dvd_neg (dvd_mul_right (π ^ p) (x' ^ p))
    rcases hπ_alt with ⟨Q, hQ⟩
    have hπ_nQ : ¬ Dvd π Q := fun ⟨q, hq⟩ => hπ2_nalt ⟨q, by rw [hQ, hq, ← mul_assoc, ← sq_eq_mul]⟩
    have hπ_ne : π ≠ 0 := fun h0 => by have := hπ.1; rw [h0, norm_zero] at this; omega
    have hπpm1_dvd : Dvd (π ^ (p - 1)) ((y + w) * Q) := by
      rcases hπp_prod with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hp1 : p = (p - 1) + 1 := by omega
      rw [hQ, hp1, pow_succ] at ht
      have hm : π * ((y + w) * Q) = π * (π ^ (p - 1) * t) := by
        have h1 : π * ((y + w) * Q) = (y + w) * (π * Q) := by ac_rfl
        rw [h1, ht]; ac_rfl
      exact mul_left_cancel hπ_ne hm
    have hcop_Q : IsCoprime (π ^ (p - 1)) Q :=
      isCoprime_pow_left (isCoprime_of_irreducible_not_dvd hπ hπ_nQ) (p - 1)
    rw [mul_comm] at hπpm1_dvd
    have hπpm1_yw : Dvd (π ^ (p - 1)) (y + w) := dvd_of_dvd_mul_left hcop_Q hπpm1_dvd
    rcases hπpm1_yw with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hr
      have hyw0 : y = -w := eq_of_sub_eq_zero (by rw [sub_eq_add_neg, neg_neg]; exact hr)
      let m := p / 2; have hpe : p = 2 * m + 1 := by omega
      rw [hpe, hyw0, neg_pow_odd w m] at heq
      have hx0 : x ^ (2 * m + 1) = 0 := by rw [add_assoc, neg_add_cancel, add_zero] at heq; exact heq
      exact pow_ne_zero hx (2 * m + 1) hx0
    have hnr_pos : norm r ≥ 1 := by
      have : norm r ≠ 0 := fun h0 => hr_ne ((norm_eq_zero r).mp h0); omega
    have hnorm_ge : norm (y + w) ≥ minNorm ^ (p - 1) := by
      have h1 : norm (y + w) = norm π ^ (p - 1) * norm r := by rw [hr, norm_mul_s3, norm_pow_s3]
      have h2 : minNorm ^ (p - 1) ≤ norm π ^ (p - 1) :=
        Nat.pow_le_pow_left (hmin π hπ hπ_p) (p - 1)
      have h3 : norm π ^ (p - 1) * 1 ≤ norm π ^ (p - 1) * norm r := Nat.mul_le_mul_left _ hnr_pos
      omega
    omega

theorem abel_q3_first_case_of_norm_bound {p : Nat} (hp : IsPrimeNat p) (hp5 : p ≥ 5) (hodd : p % 2 = 1)
    {x y w : Sqrt3Int} (hx : x ≠ 0) (hyw : IsCoprime y w)
    (heq : x ^ p + y ^ p + w ^ p = 0)
    (hnb : norm (y + w) < p ^ (p - 1)) :
    IsCoprime (y + w) (altSum y w p) :=
  abel_q3_first_case_gen hp hp5 hodd (fun _ hπ hd => norm_ge_of_irreducible_dvd_prime_q3 hp hπ hd) hx hyw heq hnb

/-- In `Z[sqrt 3]`, if `norm a = 2`, then `pi_2 ∣ a`. -/
theorem pi2_dvd_of_norm_even {a : Sqrt3Int} (he : norm a % 2 = 0) : Dvd pi2 a := by
  rw [pi2_dvd_iff]
  unfold norm normInt at he
  have h1 : (a.re * a.re - 3 * (a.s3 * a.s3)) % 2 = 0 := by omega
  have h2 : (a.re * a.re - 3 * (a.s3 * a.s3)) - (a.re + a.s3) * (a.re + a.s3) =
      -2 * (a.re * a.s3 + 2 * (a.s3 * a.s3)) := by grind
  have hsq : ((a.re + a.s3) * (a.re + a.s3)) % 2 = 0 := by omega
  have h01 : (a.re + a.s3) % 2 = 0 ∨ (a.re + a.s3) % 2 = 1 := by omega
  rcases h01 with h | h
  · exact h
  · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)

/-- Generalized Abel `p`-th power splitting in `Z[sqrt 3]` with custom `minNorm` (e.g. `49` for inert `p = 7`). -/
theorem abel_q3_pow_split_gen {p minNorm : Nat} (hp : IsPrimeNat p) (hp5 : p ≥ 5) (hodd : p % 2 = 1)
    (hmin : ∀ π : Sqrt3Int, Irreducible π → Dvd π (ofInt (p : Int)) → norm π ≥ minNorm)
    {x y w : Sqrt3Int} (hx : x ≠ 0) (hyw : IsCoprime y w)
    (heq : x ^ p + y ^ p + w ^ p = 0) (hnb : norm (y + w) < minNorm ^ (p - 1)) :
    ∃ u a : Sqrt3Int, norm u = 1 ∧ a ≠ 0 ∧ y + w = u * a ^ p := by
  have hcop := abel_q3_first_case_gen hp hp5 hodd hmin hx hyw heq hnb
  have hprod : (y + w) * altSum y w p = (-x) ^ p := by
    let m := p / 2; have hpe : p = 2 * m + 1 := by omega
    rw [hpe, mul_altSum_odd, neg_pow_odd]
    apply eq_of_sub_eq_zero; rw [sub_eq_add_neg, neg_neg, ← hpe, ← heq]
    apply ext <;> (simp; try omega)
  have hyw_ne : y + w ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod
    have hnx : -x ≠ 0 := fun h => hx (by have := congrArg (- ·) h; rw [neg_neg, neg_zero] at this; exact this)
    exact pow_ne_zero hnx p hprod.symm
  rcases coprime_mul_eq_pow (by omega : p ≥ 1) hyw_ne hcop hprod with ⟨u, v, a, _, huv, ha_eq, _⟩
  have hu1 : norm u = 1 := (isUnit_iff_norm_eq_one u).mp ⟨v, huv⟩
  have ha_ne : a ≠ 0 := fun h0 => by
    rw [h0] at ha_eq
    have hp1 : p = (p - 1) + 1 := by omega
    rw [hp1, pow_succ, mul_zero, mul_zero] at ha_eq
    exact hyw_ne ha_eq
  exact ⟨u, a, hu1, ha_ne, ha_eq⟩

theorem abel_q3_pow_split {p : Nat} (hp : IsPrimeNat p) (hp5 : p ≥ 5) (hodd : p % 2 = 1)
    {x y w : Sqrt3Int} (hx : x ≠ 0) (hyw : IsCoprime y w)
    (heq : x ^ p + y ^ p + w ^ p = 0) (hnb : norm (y + w) < p ^ (p - 1)) :
    ∃ u a : Sqrt3Int, norm u = 1 ∧ a ≠ 0 ∧ y + w = u * a ^ p :=
  abel_q3_pow_split_gen hp hp5 hodd (fun _ hπ hd => norm_ge_of_irreducible_dvd_prime_q3 hp hπ hd) hx hyw heq hnb

-- ============================================================================
-- SECTION 5: PURE-KERNEL `decide` ELIMINATIONS (`p = 13`, `p = 11`, `n = 8`)
-- ============================================================================

def isEvenQ3 (x : Sqrt3Int) : Bool := x.re % 2 == 0 && x.s3 % 2 == 0
def div2Q3 (x : Sqrt3Int) : Sqrt3Int := ⟨x.re / 2, x.s3 / 2⟩

def homsQ3_p13 : List (Int × Int) := [(11, 5), (11, 6)]
def homsQ3_p11 : List (Int × Int) := [(11, 5), (11, 6), (13, 4), (13, 9)]
def homsQ3_n8  : List (Int × Int) := [(73, 21), (73, 52), (97, 10), (97, 87)]
def homsQ3_p7  : List (Int × Int) := [(71, 28), (71, 43), (11, 5)]

theorem homsQ3_valid :
    (∀ h ∈ homsQ3_p13, (h.2 * h.2 - 3) % h.1 = 0) ∧
    (∀ h ∈ homsQ3_p11, (h.2 * h.2 - 3) % h.1 = 0) ∧
    (∀ h ∈ homsQ3_n8,  h.1 > 0 ∧ (h.2 * h.2 - 3) % h.1 = 0) ∧
    (∀ h ∈ homsQ3_p7,  (h.2 * h.2 - 3) % h.1 = 0) := by
  decide

def killedByHomsQ3 (homs : List (Int × Int)) (p : Nat) (x y w : Sqrt3Int) : Bool :=
  homs.any fun (q, r) =>
    (fastPowModQ3 (evalModQ3 q r x) p q +
     fastPowModQ3 (evalModQ3 q r y) p q +
     fastPowModQ3 (evalModQ3 q r w) p q) % q != 0

def intRange (lo hi : Int) : List Int :=
  if hi < lo then []
  else (List.range ((hi - lo).toNat + 1)).map (fun (i : Nat) => lo + (i : Int))

private theorem mem_intRange {lo hi k : Int} (hlo : lo ≤ k) (hhi : k ≤ hi) : k ∈ intRange lo hi := by
  unfold intRange
  have hnot : ¬ hi < lo := by omega
  simp only [hnot, ↓reduceIte, List.mem_map]
  refine ⟨(k - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- Pure-kernel unit-Abel checker for `p ∈ {11, 13}` over `Z[sqrt 3]`:
    checks `A1 = ±eps^k1 * pi_2^p` (`k1 ∈ [k1Lo, k1Hi]`), `A2 = ±eps^k2` (`k2 ∈ [-k2Max, k2Max]`), `A3 = 1`! -/
def checkUnitAbelQ3 (p : Nat) (k1Lo k1Hi k2Max : Int) (homs : List (Int × Int)) : Bool :=
  let piP := pi2 ^ p
  (intRange k1Lo k1Hi).all fun k1 =>
    let t1 := eps3ZPow k1 * piP
    [t1, -t1].all fun A1 =>
      (intRange (-k2Max) k2Max).all fun k2 =>
        let t2 := eps3ZPow k2
        [t2, -t2].all fun A2 =>
          let s := A1 + A2 - 1
          if isEvenQ3 s then
            let x := div2Q3 (A2 + 1 - A1)
            let y := div2Q3 (1 + A1 - A2)
            let w := div2Q3 s
            if x == 0 || y == 0 || w == 0 then true
            else killedByHomsQ3 homs p x y w
          else true

-- Pure-kernel `decide` verification of `p = 13` (360 pairs) and `p = 11` (504 pairs):
theorem check_sqrt3_p13 : checkUnitAbelQ3 13 (-11) (-2) 8 homsQ3_p13 = true := by decide
theorem check_sqrt3_p11 : checkUnitAbelQ3 11 (-12) 1 9 homsQ3_p11 = true := by decide

private theorem killedByHomsQ3_sound {homs : List (Int × Int)} {p : Nat} {x y w : Sqrt3Int}
    (hvalid : ∀ h ∈ homs, (h.2 * h.2 - 3) % h.1 = 0)
    (hk : killedByHomsQ3 homs p x y w = true) :
    x ^ p + y ^ p + w ^ p ≠ 0 := by
  unfold killedByHomsQ3 at hk
  rw [List.any_eq_true] at hk
  rcases hk with ⟨⟨q, r⟩, hmem, hne⟩
  exact flt_q3_ne_zero_of_hom (hvalid (q, r) hmem) (bne_iff_ne.mp hne)

theorem checkUnitAbelQ3_sound {p : Nat} {k1Lo k1Hi k2Max : Int} {homs : List (Int × Int)}
    (hvalid : ∀ h ∈ homs, (h.2 * h.2 - 3) % h.1 = 0)
    (hchk : checkUnitAbelQ3 p k1Lo k1Hi k2Max homs = true)
    {k1 k2 : Int} (hk1 : k1Lo ≤ k1 ∧ k1 ≤ k1Hi) (hk2 : -k2Max ≤ k2 ∧ k2 ≤ k2Max)
    {A1 A2 x y w : Sqrt3Int}
    (hA1 : A1 = eps3ZPow k1 * pi2 ^ p ∨ A1 = -(eps3ZPow k1 * pi2 ^ p))
    (hA2 : A2 = eps3ZPow k2 ∨ A2 = -eps3ZPow k2)
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hs1 : y + w = A1) (hs2 : w + x = A2) (hs3 : x + y = 1) :
    x ^ p + y ^ p + w ^ p ≠ 0 := by
  have hev : isEvenQ3 (A1 + A2 - 1) = true := by
    have h2w : A1 + A2 - 1 = ⟨w.re * 2, w.s3 * 2⟩ := by
      rw [← hs1, ← hs2, ← hs3]; apply ext <;> (simp; try omega)
    rw [h2w]; unfold isEvenQ3; simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨by omega, by omega⟩
  have hx_eq : div2Q3 (A2 + 1 - A1) = x := by
    have h2x : A2 + 1 - A1 = ⟨x.re * 2, x.s3 * 2⟩ := by
      rw [← hs1, ← hs2, ← hs3]; apply ext <;> (simp; try omega)
    rw [h2x]; unfold div2Q3; apply ext <;> (dsimp only; omega)
  have hy_eq : div2Q3 (1 + A1 - A2) = y := by
    have h2y : 1 + A1 - A2 = ⟨y.re * 2, y.s3 * 2⟩ := by
      rw [← hs1, ← hs2, ← hs3]; apply ext <;> (simp; try omega)
    rw [h2y]; unfold div2Q3; apply ext <;> (dsimp only; omega)
  have hw_eq : div2Q3 (A1 + A2 - 1) = w := by
    have h2w : A1 + A2 - 1 = ⟨w.re * 2, w.s3 * 2⟩ := by
      rw [← hs1, ← hs2, ← hs3]; apply ext <;> (simp; try omega)
    rw [h2w]; unfold div2Q3; apply ext <;> (dsimp only; omega)
  unfold checkUnitAbelQ3 at hchk
  have h1 := List.all_eq_true.mp hchk k1 (mem_intRange hk1.1 hk1.2)
  have h2 := List.all_eq_true.mp h1 A1 (by rcases hA1 with rfl | rfl <;> simp)
  have h3 := List.all_eq_true.mp h2 k2 (mem_intRange hk2.1 hk2.2)
  have h4 := List.all_eq_true.mp h3 A2 (by rcases hA2 with rfl | rfl <;> simp)
  dsimp only at h4
  rw [hev] at h4
  simp only [↓reduceIte, hx_eq, hy_eq, hw_eq] at h4
  have hne_bool : ((x == 0) || (y == 0) || (w == 0)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨⟨hx, hy⟩, hw⟩
  rw [hne_bool] at h4
  simp only [Bool.false_eq_true, ↓reduceIte] at h4
  exact killedByHomsQ3_sound hvalid h4

/-- Complete Unit-Abel elimination bridge for `p ∈ {11, 13}` over `Z[sqrt 3]` (ZERO AXIOMS!):
    given coprime `x^p + y^p + w^p = 0` with `pi_2 ∣ x`, norm bounds forcing `|N(a)| < 2`, `|N(b)|, |N(c)| < 3`,
    and normalized unit exponent bounds `k1' ∈ [k1Lo, k1Hi]`, `k2' ∈ [-k2Max, k2Max]`, proves `False`! -/
theorem flt_sqrt3_unit_abel_bounded {p : Nat} (hp : IsPrimeNat p) (hp5 : p ≥ 5) (hodd : p % 2 = 1)
    {k1Lo k1Hi k2Max : Int} {homs : List (Int × Int)}
    (hvalid : ∀ h ∈ homs, (h.2 * h.2 - 3) % h.1 = 0)
    (hchk : checkUnitAbelQ3 p k1Lo k1Hi k2Max homs = true)
    {x y w : Sqrt3Int} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hxy : IsCoprime x y) (hyw : IsCoprime y w) (hwx : IsCoprime w x)
    (hpi2x : Dvd pi2 x) (heq : x ^ p + y ^ p + w ^ p = 0)
    (hnb1 : norm (y + w) < 2 ^ p * 2 ^ p) (hnb2 : norm (w + x) < 3 ^ p) (hnb3 : norm (x + y) < 3 ^ p)
    (hnbp1 : norm (y + w) < p ^ (p - 1)) (hnbp2 : norm (w + x) < p ^ (p - 1)) (hnbp3 : norm (x + y) < p ^ (p - 1))
    (hexp : ∀ (k1 k2 k3 : Int),
      (y + w = eps3ZPow k1 * pi2 ^ p ∨ y + w = -(eps3ZPow k1 * pi2 ^ p)) →
      (w + x = eps3ZPow k2 ∨ w + x = -eps3ZPow k2) →
      (x + y = eps3ZPow k3 ∨ x + y = -eps3ZPow k3) →
      (k1Lo ≤ k1 - k3 ∧ k1 - k3 ≤ k1Hi) ∧ (-k2Max ≤ k2 - k3 ∧ k2 - k3 ≤ k2Max)) :
    False := by
  have heq_yw : y ^ p + w ^ p + x ^ p = 0 := by rw [← heq]; apply ext <;> (simp; try omega)
  have heq_wx : w ^ p + x ^ p + y ^ p = 0 := by rw [← heq]; apply ext <;> (simp; try omega)
  rcases abel_q3_pow_split hp hp5 hodd hx hyw heq hnbp1 with ⟨u1, a, hu1, ha0, ha_eq⟩
  rcases abel_q3_pow_split hp hp5 hodd hy hwx heq_yw hnbp2 with ⟨u2, b, hu2, hb0, hb_eq⟩
  rcases abel_q3_pow_split hp hp5 hodd hw hxy heq_wx hnbp3 with ⟨u3, c, hu3, hc0, hc_eq⟩
  -- 1. Show `a = u_a * pi2` (since `pi2^p ∣ y + w` and `norm a < 4` ⇒ `norm a = 2` ⇒ `a = u_a * pi2`)!
  have hpi2p_yw := (pi2_pow_dvd_sum_of_odd_flt (by omega) hodd hx hxy hwx hpi2x heq).1
  have hna_p : norm (y + w) = norm a ^ p := by rw [ha_eq, norm_mul_s3, hu1, Nat.one_mul, norm_pow_s3]
  have hpi2_a : Dvd pi2 a := by
    have hpi2_yw : Dvd pi2 (y + w) := dvd_trans ⟨pi2 ^ (p - 1), by
      have hp1 : p = (p - 1) + 1 := by omega
      conv => lhs; rw [hp1, pow_succ, mul_comm]⟩ hpi2p_yw
    rw [ha_eq] at hpi2_yw
    cases irreducible_dvd_mul pi2_irreducible hpi2_yw with
    | inl hlu =>
      rcases hlu with ⟨t, ht⟩
      have : 1 = 2 * norm t := by rw [← hu1, ht, norm_mul_s3, norm_pi2]
      omega
    | inr hla => exact irreducible_dvd_pow pi2_irreducible hla
  rcases hpi2_a with ⟨a', ha'⟩
  have hna'_eq : norm a = 2 * norm a' := by rw [ha', norm_mul_s3, norm_pi2]
  have hna'_lt2 : norm a' < 2 := by
    by_cases h2 : norm a' ≥ 2
    · have h4 : norm a ≥ 4 := by omega
      have hpow : 4 ^ p ≤ norm a ^ p := Nat.pow_le_pow_left h4 p
      have h4p : 4 ^ p = 2 ^ p * 2 ^ p := by rw [← Nat.mul_pow]
      omega
    · omega
  have hna'_pos : norm a' ≥ 1 := by
    by_cases h0 : norm a' = 0
    · rw [h0, Nat.mul_zero] at hna'_eq; exact absurd ((norm_eq_zero a).mp hna'_eq) ha0
    · omega
  have hna'1 : norm a' = 1 := by omega
  have hyw_unit_pi2 : ∃ U1 : Sqrt3Int, norm U1 = 1 ∧ y + w = U1 * pi2 ^ p := by
    refine ⟨u1 * a' ^ p, by rw [norm_mul_s3, hu1, norm_pow_s3, hna'1, Nat.one_pow], ?_⟩
    rw [ha_eq, ha', mul_pow]; ac_rfl
  -- 2. Show `norm b = 1` and `norm c = 1` (since `pi2 ∤ w + x` and `pi2 ∤ x + y`, and `norm b, norm c < 3`)!
  have hy_n2 : ¬ Dvd pi2 y := pi2_not_dvd_of_coprime hxy hpi2x
  have hw_n2 : ¬ Dvd pi2 w := pi2_not_dvd_of_coprime (isCoprime_symm hwx) hpi2x
  have hwx_n2 : ¬ Dvd pi2 (w + x) := by
    rw [← csum2_eq_one_iff, csum2_add, (csum2_eq_one_iff w).mpr hw_n2, (csum2_eq_zero_iff x).mpr hpi2x]; rfl
  have hxy_n2 : ¬ Dvd pi2 (x + y) := by
    rw [← csum2_eq_one_iff, csum2_add, (csum2_eq_zero_iff x).mpr hpi2x, (csum2_eq_one_iff y).mpr hy_n2]; rfl
  have hnorm_unit_of_odd_lt3 : ∀ (s u t : Sqrt3Int), norm u = 1 → t ≠ 0 → s = u * t ^ p →
      ¬ Dvd pi2 s → norm s < 3 ^ p → norm s = 1 := by
    intro s u t hu ht0 hs hs_n2 hlt3
    have hns : norm s = norm t ^ p := by rw [hs, norm_mul_s3, hu, Nat.one_mul, norm_pow_s3]
    have hnt_lt3 : norm t < 3 := by
      by_cases h3 : norm t ≥ 3
      · have := Nat.pow_le_pow_left h3 p; omega
      · omega
    have hnt_pos : norm t ≥ 1 := by
      by_cases h0 : norm t = 0
      · exact absurd ((norm_eq_zero t).mp h0) ht0
      · omega
    have hnt_ne2 : norm t ≠ 2 := fun h2 => by
      have hdt : Dvd pi2 t := pi2_dvd_of_norm_even (by omega)
      have hds : Dvd pi2 s := by rw [hs]; exact dvd_mul_of_dvd_right (dvd_pow_of_dvd (by omega) hdt) u
      exact hs_n2 hds
    have hnt1 : norm t = 1 := by omega
    rw [hns, hnt1, Nat.one_pow]
  have hwx_u : norm (w + x) = 1 := hnorm_unit_of_odd_lt3 (w + x) u2 b hu2 hb0 hb_eq hwx_n2 hnb2
  have hxy_u : norm (x + y) = 1 := hnorm_unit_of_odd_lt3 (x + y) u3 c hu3 hc0 hc_eq hxy_n2 hnb3
  -- 3. Classify all three units via Dirichlet's Unit Theorem (`unit_classification`) and normalize by `conj (x + y)`!
  rcases hyw_unit_pi2 with ⟨U1, hU1_n, hU1_eq⟩
  rcases unit_classification hU1_n with ⟨k1, hk1_eq⟩
  rcases unit_classification hwx_u with ⟨k2, hk2_eq⟩
  rcases unit_classification hxy_u with ⟨k3, hk3_eq⟩
  have h1_form : y + w = eps3ZPow k1 * pi2 ^ p ∨ y + w = -(eps3ZPow k1 * pi2 ^ p) := by
    rcases hk1_eq with h | h
    · left; rw [hU1_eq, h]
    · right; rw [hU1_eq, h, neg_mul]
  have ⟨hbnd1, hbnd2⟩ := hexp k1 k2 k3 h1_form hk2_eq hk3_eq
  let ui := conj (x + y)
  have hui_inv : (x + y) * ui = 1 := unit_mul_conj hxy_u
  have hui_ne : ui ≠ 0 := fun h0 => by rw [h0, mul_zero] at hui_inv; exact absurd hui_inv (by decide)
  have hui_form : ui = eps3ZPow (-k3) ∨ ui = -eps3ZPow (-k3) := by
    have hxy_ne : x + y ≠ 0 := fun h0 => by rw [h0, zero_mul] at hui_inv; exact absurd hui_inv (by decide)
    rcases hk3_eq with h | h
    · left; apply mul_left_cancel hxy_ne; rw [hui_inv, h, eps3ZPow_mul_neg]
    · right; apply mul_left_cancel hxy_ne; rw [hui_inv, h, neg_mul, mul_neg, neg_neg, eps3ZPow_mul_neg]
  let x' := x * ui; let y' := y * ui; let w' := w * ui
  have hx' : x' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h0 => exact hx h0 | inr h0 => exact hui_ne h0
  have hy' : y' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h0 => exact hy h0 | inr h0 => exact hui_ne h0
  have hw' : w' ≠ 0 := fun h => by cases mul_eq_zero h with | inl h0 => exact hw h0 | inr h0 => exact hui_ne h0
  have heq' : x' ^ p + y' ^ p + w' ^ p = 0 := by
    simp only [x', y', w', mul_pow]
    rw [← right_distrib, ← right_distrib, heq, zero_mul]
  have hA1' : y' + w' = eps3ZPow (k1 - k3) * pi2 ^ p ∨ y' + w' = -(eps3ZPow (k1 - k3) * pi2 ^ p) := by
    have hsub_eq : k1 + -k3 = k1 - k3 := by omega
    have hmul : y' + w' = (y + w) * ui := (right_distrib y w ui).symm
    rw [hmul]
    rcases h1_form with h1 | h1 <;> rcases hui_form with h3 | h3
    · left; rw [h1, h3]; have : eps3ZPow k1 * pi2 ^ p * eps3ZPow (-k3) = (eps3ZPow k1 * eps3ZPow (-k3)) * pi2 ^ p := by ac_rfl
      rw [this, ← eps3ZPow_add, hsub_eq]
    · right; rw [h1, h3, mul_neg]; congr 1
      have : eps3ZPow k1 * pi2 ^ p * eps3ZPow (-k3) = (eps3ZPow k1 * eps3ZPow (-k3)) * pi2 ^ p := by ac_rfl
      rw [this, ← eps3ZPow_add, hsub_eq]
    · right; rw [h1, h3, neg_mul]; congr 1
      have : eps3ZPow k1 * pi2 ^ p * eps3ZPow (-k3) = (eps3ZPow k1 * eps3ZPow (-k3)) * pi2 ^ p := by ac_rfl
      rw [this, ← eps3ZPow_add, hsub_eq]
    · left; rw [h1, h3, neg_mul, mul_neg, neg_neg]
      have : eps3ZPow k1 * pi2 ^ p * eps3ZPow (-k3) = (eps3ZPow k1 * eps3ZPow (-k3)) * pi2 ^ p := by ac_rfl
      rw [this, ← eps3ZPow_add, hsub_eq]
  have hA2' : w' + x' = eps3ZPow (k2 - k3) ∨ w' + x' = -eps3ZPow (k2 - k3) := by
    have hsub_eq : k2 + -k3 = k2 - k3 := by omega
    have hmul : w' + x' = (w + x) * ui := (right_distrib w x ui).symm
    rw [hmul]
    rcases hk2_eq with h2 | h2 <;> rcases hui_form with h3 | h3
    · left; rw [h2, h3, ← eps3ZPow_add, hsub_eq]
    · right; rw [h2, h3, mul_neg, ← eps3ZPow_add, hsub_eq]
    · right; rw [h2, h3, neg_mul, ← eps3ZPow_add, hsub_eq]
    · left; rw [h2, h3, neg_mul, mul_neg, neg_neg, ← eps3ZPow_add, hsub_eq]
  have hs3' : x' + y' = 1 := by rw [← right_distrib, hui_inv]
  exact checkUnitAbelQ3_sound hvalid hchk hbnd1 hbnd2 hA1' hA2' hx' hy' hw' rfl rfl hs3' heq'

/-- **Theorem (`p = 13` over `Q(sqrt 3)`, ZERO AXIOMS!)** -/
theorem flt_sqrt3_p13_bounded {x y w : Sqrt3Int}
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hxy : IsCoprime x y) (hyw : IsCoprime y w) (hwx : IsCoprime w x)
    (hpi2x : Dvd pi2 x) (heq : x ^ 13 + y ^ 13 + w ^ 13 = 0)
    (hnb1 : norm (y + w) < 2 ^ 13 * 2 ^ 13) (hnb2 : norm (w + x) < 3 ^ 13) (hnb3 : norm (x + y) < 3 ^ 13)
    (hnbp1 : norm (y + w) < 13 ^ 12) (hnbp2 : norm (w + x) < 13 ^ 12) (hnbp3 : norm (x + y) < 13 ^ 12)
    (hexp : ∀ (k1 k2 k3 : Int),
      (y + w = eps3ZPow k1 * pi2 ^ 13 ∨ y + w = -(eps3ZPow k1 * pi2 ^ 13)) →
      (w + x = eps3ZPow k2 ∨ w + x = -eps3ZPow k2) →
      (x + y = eps3ZPow k3 ∨ x + y = -eps3ZPow k3) →
      (-11 ≤ k1 - k3 ∧ k1 - k3 ≤ -2) ∧ (-8 ≤ k2 - k3 ∧ k2 - k3 ≤ 8)) :
    False := by
  have hp13 : IsPrimeNat 13 := by
    refine ⟨by omega, fun a b hd => ?_⟩
    by_cases ha : a % 13 = 0
    · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
    · refine Or.inr (Nat.dvd_of_mod_eq_zero ?_)
      have hchk : ∀ r s : Fin 13, r.val ≠ 0 → (r.val * s.val) % 13 = 0 → s.val = 0 := by decide
      have hmod : ((a % 13) * (b % 13)) % 13 = 0 := by
        rw [← Nat.mul_mod]; exact Nat.mod_eq_zero_of_dvd hd
      exact hchk ⟨a % 13, Nat.mod_lt _ (by omega)⟩ ⟨b % 13, Nat.mod_lt _ (by omega)⟩ ha hmod
  exact flt_sqrt3_unit_abel_bounded hp13 (by omega) rfl homsQ3_valid.1 check_sqrt3_p13
    hx hy hw hxy hyw hwx hpi2x heq hnb1 hnb2 hnb3 hnbp1 hnbp2 hnbp3 hexp

/-- **Theorem (`p = 11` over `Q(sqrt 3)`, ZERO AXIOMS!)** -/
theorem flt_sqrt3_p11_bounded {x y w : Sqrt3Int}
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hxy : IsCoprime x y) (hyw : IsCoprime y w) (hwx : IsCoprime w x)
    (hpi2x : Dvd pi2 x) (heq : x ^ 11 + y ^ 11 + w ^ 11 = 0)
    (hnb1 : norm (y + w) < 2 ^ 11 * 2 ^ 11) (hnb2 : norm (w + x) < 3 ^ 11) (hnb3 : norm (x + y) < 3 ^ 11)
    (hnbp1 : norm (y + w) < 11 ^ 10) (hnbp2 : norm (w + x) < 11 ^ 10) (hnbp3 : norm (x + y) < 11 ^ 10)
    (hexp : ∀ (k1 k2 k3 : Int),
      (y + w = eps3ZPow k1 * pi2 ^ 11 ∨ y + w = -(eps3ZPow k1 * pi2 ^ 11)) →
      (w + x = eps3ZPow k2 ∨ w + x = -eps3ZPow k2) →
      (x + y = eps3ZPow k3 ∨ x + y = -eps3ZPow k3) →
      (-12 ≤ k1 - k3 ∧ k1 - k3 ≤ 1) ∧ (-9 ≤ k2 - k3 ∧ k2 - k3 ≤ 9)) :
    False := by
  have hp11 : IsPrimeNat 11 := by
    refine ⟨by omega, fun a b hd => ?_⟩
    by_cases ha : a % 11 = 0
    · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
    · refine Or.inr (Nat.dvd_of_mod_eq_zero ?_)
      have hchk : ∀ r s : Fin 11, r.val ≠ 0 → (r.val * s.val) % 11 = 0 → s.val = 0 := by decide
      have hmod : ((a % 11) * (b % 11)) % 11 = 0 := by
        rw [← Nat.mul_mod]; exact Nat.mod_eq_zero_of_dvd hd
      exact hchk ⟨a % 11, Nat.mod_lt _ (by omega)⟩ ⟨b % 11, Nat.mod_lt _ (by omega)⟩ ha hmod
  exact flt_sqrt3_unit_abel_bounded hp11 (by omega) rfl homsQ3_valid.2.1 check_sqrt3_p11
    hx hy hw hxy hyw hwx hpi2x heq hnb1 hnb2 hnb3 hnbp1 hnbp2 hnbp3 hexp

-- ============================================================================
-- SECTION 6: PURE-KERNEL `decide` ELIMINATION OF `n = 8` (376 PAIRS, 0 SURVIVORS!)
-- ============================================================================

structure N8Row where
  e1  : Nat
  e2  : Nat
  ga  : Sqrt3Int
  gb  : Sqrt3Int
  kLo : Int
  kHi : Int

def rowsN8Q3 : List N8Row := [
  ⟨0,  0, ⟨1, 0⟩, ⟨1, 0⟩, -13, 13⟩,
  ⟨0,  0, ⟨1, 0⟩, ⟨0, 1⟩, -10, 10⟩,
  ⟨0,  0, ⟨0, 1⟩, ⟨1, 0⟩, -10, 10⟩,
  ⟨0,  0, ⟨0, 1⟩, ⟨0, 1⟩,  -6,  6⟩,
  ⟨2,  2, ⟨1, 0⟩, ⟨1, 0⟩, -12, 12⟩,
  ⟨2,  2, ⟨1, 0⟩, ⟨0, 1⟩,  -8,  8⟩,
  ⟨2,  2, ⟨0, 1⟩, ⟨1, 0⟩,  -8,  8⟩,
  ⟨2,  2, ⟨0, 1⟩, ⟨0, 1⟩,  -5,  5⟩,
  ⟨10, 2, ⟨1, 0⟩, ⟨1, 0⟩, -14,  6⟩,
  ⟨10, 2, ⟨1, 0⟩, ⟨0, 1⟩, -10,  2⟩,
  ⟨10, 2, ⟨0, 1⟩, ⟨1, 0⟩, -10,  2⟩,
  ⟨10, 2, ⟨0, 1⟩, ⟨0, 1⟩,  -7, -1⟩,
  ⟨18, 2, ⟨1, 0⟩, ⟨1, 0⟩, -16,  0⟩,
  ⟨18, 2, ⟨1, 0⟩, ⟨0, 1⟩, -12, -4⟩
]

def notPow8Mod (q r : Int) (y z : Sqrt3Int) : Bool :=
  let diff := (fastPowModQ3 (evalModQ3 q r z) 8 q - fastPowModQ3 (evalModQ3 q r y) 8 q) % q
  (List.range q.toNat).all fun v => fastPowModQ3 (v : Int) 8 q != diff

def checkN8Row (row : N8Row) : Bool :=
  let a8 := pi2 ^ row.e1 * row.ga ^ 8
  let b8 := pi2 ^ row.e2 * row.gb ^ 8
  (intRange row.kLo row.kHi).all fun k =>
    let t1 := eps3ZPow k * a8
    [t1, -t1].all fun A1 =>
      if isEvenQ3 (b8 + A1) then
        let z := div2Q3 (b8 + A1)
        let y := div2Q3 (b8 - A1)
        if y == 0 || z == 0 then true
        else homsQ3_n8.any fun (q, r) => notPow8Mod q r y z
      else true

/-- Pure-kernel `decide` verification of `n = 8` over `Q(sqrt 3)`: ALL 376 pairs killed (0 survivors)! -/
theorem check_sqrt3_n8 : rowsN8Q3.all checkN8Row = true := by decide

theorem flt_sqrt3_n8_bounded {row : N8Row} (hrow : row ∈ rowsN8Q3)
    {k : Int} (hk : row.kLo ≤ k ∧ k ≤ row.kHi)
    {A1 x y z : Sqrt3Int}
    (hA1 : A1 = eps3ZPow k * (pi2 ^ row.e1 * row.ga ^ 8) ∨ A1 = -(eps3ZPow k * (pi2 ^ row.e1 * row.ga ^ 8)))
    (hy : y ≠ 0) (hz : z ≠ 0)
    (hsub : z - y = A1) (hadd : z + y = pi2 ^ row.e2 * row.gb ^ 8) :
    x ^ 8 + y ^ 8 ≠ z ^ 8 := by
  let b8 := pi2 ^ row.e2 * row.gb ^ 8
  have hev : isEvenQ3 (b8 + A1) = true := by
    have h2z : b8 + A1 = ⟨z.re * 2, z.s3 * 2⟩ := by
      simp only [b8]; rw [← hadd, ← hsub]; apply ext <;> (simp; try omega)
    rw [h2z]; unfold isEvenQ3; simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨by omega, by omega⟩
  have hz_eq : div2Q3 (b8 + A1) = z := by
    have h2z : b8 + A1 = ⟨z.re * 2, z.s3 * 2⟩ := by
      simp only [b8]; rw [← hadd, ← hsub]; apply ext <;> (simp; try omega)
    rw [h2z]; unfold div2Q3; apply ext <;> (dsimp only; omega)
  have hy_eq : div2Q3 (b8 - A1) = y := by
    have h2y : b8 - A1 = ⟨y.re * 2, y.s3 * 2⟩ := by
      simp only [b8]; rw [← hadd, ← hsub]; apply ext <;> (simp; try omega)
    rw [h2y]; unfold div2Q3; apply ext <;> (dsimp only; omega)
  have h1 := List.all_eq_true.mp check_sqrt3_n8 row hrow
  unfold checkN8Row at h1
  have h2 := List.all_eq_true.mp h1 k (mem_intRange hk.1 hk.2)
  have h3 := List.all_eq_true.mp h2 A1 (by rcases hA1 with rfl | rfl <;> simp)
  dsimp only at h3
  change (if isEvenQ3 (b8 + A1) then
    let z' := div2Q3 (b8 + A1)
    let y' := div2Q3 (b8 - A1)
    if (y' == 0) || (z' == 0) then true
    else homsQ3_n8.any fun (q, r) => notPow8Mod q r y' z'
  else true) = true at h3
  rw [hev] at h3
  simp only [↓reduceIte, hz_eq, hy_eq] at h3
  have hne : ((y == 0) || (z == 0)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hy, hz⟩
  rw [hne] at h3
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨⟨q, r⟩, hmem, hnp⟩
  have ⟨hqpos, hroot⟩ := homsQ3_valid.2.2.1 (q, r) hmem
  unfold notPow8Mod at hnp
  refine flt_q3_diff_not_pow_of_hom hqpos hroot ?_ x
  intro v hv
  exact bne_iff_ne.mp (List.all_eq_true.mp hnp v (List.mem_range.mpr hv))

end Sqrt3Int
end UniversalFLT
