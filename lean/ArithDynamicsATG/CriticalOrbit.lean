/-
  ArithDynamicsATG/CriticalOrbit.lean
  100% AXIOM-FREE critical-orbit foundations for `f_c(z) = z^d + c` (`c = a/b ∈ Q`, `d ≥ 2`):
    1. Pairwise-coprime recursion `Atilde d a b n`, orbit bridge `x_n = a * Atilde_n / b^(d^(n-1))`,
       `gcd(Atilde_n, a*b) = 1`, `gcd(Atilde_n, Atilde_{n-1}) = 1`, and 3-term coprimality.
    2. Exact-multiplicity rigid divisibility (`rigid_divisibility_exact_val`): proved directly over
       `Int` mod `p^(d*e)` (NO division by `d`, valid for ALL primes `p ∤ a*b` including `p = 2, 3`
       and `p ∣ d`!), yielding `v_p(Atilde_{k*m}) = v_p(Atilde_m)`, `oldPart_dvd_prod_divisors`,
       and `oldPart = 1` for every prime `n`.
    3. Complete 6-line PCF classification (`pcf_classification`) and `Atilde_ne_zero_of_nonPCF`.
    4. Exact `K = 1` universal growth lemma (`universal_K1_nat_bound` and `universal_K1_growth_bound`)
       across all 3 trichotomy cases: `|Atilde_m|^(d^(n-m)) ≤ M_n` and `log U_n ≤ (sDiv d n / d^(n-1)) H_n`
       for 100% of non-PCF `c ∈ Q`, ALL `d ≥ 2`, ALL `1 ≤ m < n`.
    5. Exhaustive height lower bounds across Subcase B1, Subcase B2 (proving Regime 2 NEVER occurs
       in Subcase B2!), and Case IV (`b = 1, c ∈ {±1, ±2}`, including exact `d = 2, c = 1, n = 12`).
    6. Pure-kernel `decide` verification of the 5 modular witnesses `(3,7,1181), (5,5,13),
       (6,5,41), (7,5,257), (19,4,5)`, lifted to exact `HasPrimitivePrimeDiv` + `padicVal = 1`.
    7. Analytic tail inequalities on `sDiv d n` (`n ≥ 24` for `d = 2`, `n ≥ 18` for `d ≥ 3`,
       `n ≥ 4` universal `1/d^2`) and `log d` monotonicity for `d ≥ 21`.
-/
import ArithDynamicsATG.Basic

namespace ArithDynamicsATG

open RealLogField

-- ============================================================================
-- PART 1: EXACT PAIRWISE-COPRIME RECURSION `Atilde` & ORBIT BRIDGE
-- ============================================================================

/-- Reduced critical-orbit numerator sequence `Atilde_1 = 1`,
    `Atilde_n = a^(d-1) * Atilde_{n-1}^d + b^(d^(n-1) - 1)` (`n ≥ 2`). -/
def Atilde (d : Nat) (a : Int) (b : Nat) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d + (b : Int) ^ (d ^ (n + 1) - 1)

theorem Atilde_one (d : Nat) (a : Int) (b : Nat) : Atilde d a b 1 = 1 := rfl

theorem Atilde_rec (d : Nat) (a : Int) (b : Nat) {n : Nat} (hn : n ≥ 2) :
    Atilde d a b n - a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d = (b : Int) ^ (d ^ (n - 1) - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      change (a ^ (d - 1) * (Atilde d a b (k + 1)) ^ d + (b : Int) ^ (d ^ (k + 1) - 1)) -
             a ^ (d - 1) * (Atilde d a b (k + 1)) ^ d = (b : Int) ^ (d ^ (k + 1) - 1)
      omega

/-- Exact critical orbit `x_0 = 0`, `x_{n+1} = x_n^d + c` in any `[RealLogField R]`. -/
def orbitR {R : Type} [RealLogField R] (d : Nat) (c : R) : Nat → R
  | 0 => 0
  | n + 1 => powR (orbitR d c n) d + c

theorem nat_pow_ge_one {d : Nat} (hd : d ≥ 1) (k : Nat) : d ^ k ≥ 1 :=
  Nat.pow_pos (by omega)

/-- Exact orbit bridge: `f_c^n(0) = a * Atilde_n / b^(d^(n-1))` for all `n ≥ 1`, `d ≥ 2`, `b ≥ 1`. -/
theorem orbitR_eq_Atilde {R : Type} [RealLogField R] {d b : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) :
    ∀ n : Nat, n ≥ 1 →
      orbitR d (ofIntR (R := R) a / ofNatR b) n =
      (ofIntR a * ofIntR (Atilde d a b n)) / ofNatR (b ^ (d ^ (n - 1)))
  | 0, hn => by omega
  | 1, _ => by
    have hpow0 : powR (0 : R) d = 0 := by
      cases d with
      | zero => omega
      | succ k => rw [powR, mul_zero']
    simp only [orbitR, Atilde, Nat.sub_self, Nat.pow_zero, Nat.pow_one, ofIntR_one, mul_one',
               hpow0, RealLogField.zero_add]
  | n + 2, _ => by
    have ih := orbitR_eq_Atilde (R := R) (a := a) hd hb (n + 1) (by omega)
    have hstep : orbitR d (ofIntR (R := R) a / ofNatR b) (n + 2) =
                 powR (orbitR d (ofIntR a / ofNatR b) (n + 1)) d + ofIntR a / ofNatR b := rfl
    rw [hstep, ih]
    simp only [Nat.add_sub_cancel]
    have hb_pos : (0 : R) < ofNatR b := ofNatR_pos hb
    have hbp_pos : (0 : R) < ofNatR (b ^ (d ^ n)) := ofNatR_pos (Nat.pow_pos hb)
    have hbp_ne : ofNatR (R := R) (b ^ (d ^ n)) ≠ 0 := ne_of_gt hbp_pos
    have hbd_ne : ofNatR (R := R) (b ^ (d ^ (n + 1))) ≠ 0 := ne_of_gt (ofNatR_pos (Nat.pow_pos hb))
    rw [powR_div _ _ hbp_ne, powR_mul]
    have hden_pow : powR (ofNatR (R := R) (b ^ (d ^ n))) d = ofNatR (b ^ (d ^ (n + 1))) := by
      rw [← ofNatR_pow, ← Nat.pow_mul, Nat.pow_succ]
    rw [hden_pow]
    have hd1 : d ^ (n + 1) ≥ 1 := Nat.pow_pos (by omega)
    have hbc : ofIntR (R := R) a / ofNatR b =
               (ofIntR a * ofNatR (b ^ (d ^ (n + 1) - 1))) / ofNatR (b ^ (d ^ (n + 1))) := by
      have hbpow : b ^ (d ^ (n + 1)) = b * b ^ (d ^ (n + 1) - 1) := by
        conv => lhs; rw [← Nat.sub_add_cancel hd1, Nat.pow_succ, Nat.mul_comm]
      have hmul : (ofIntR (R := R) a / ofNatR b) * ofNatR (b ^ (d ^ (n + 1))) =
                  ofIntR a * ofNatR (b ^ (d ^ (n + 1) - 1)) := by
        rw [hbpow, ofNatR_mul, ← RealLogField.mul_assoc, div_mul_cancel' (ne_of_gt hb_pos)]
      have hdiv := congrArg (fun t => t / ofNatR (R := R) (b ^ (d ^ (n + 1)))) hmul
      rwa [mul_div_cancel' hbd_ne] at hdiv
    rw [hbc, div_add_div_same]
    congr 1
    have hAt : Atilde d a b (n + 2) =
        a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d + (b : Int) ^ (d ^ (n + 1) - 1) := rfl
    rw [hAt, ofIntR_add, ofIntR_mul, ofIntR_pow, ofIntR_pow, ofIntR_pow, RealLogField.left_distrib]
    have ha_pow : powR (ofIntR (R := R) a) d = ofIntR a * powR (ofIntR a) (d - 1) := by
      conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), powR, RealLogField.mul_comm]
    have hb_cast : ofIntR (R := R) (b : Int) = ofNatR b := rfl
    rw [ha_pow, hb_cast, ← ofNatR_pow, RealLogField.mul_assoc]

/-- Pairwise coprimality `gcd(Atilde_n, a) = 1 ∧ gcd(Atilde_n, b) = 1` for all `n ≥ 1`. -/
theorem Atilde_coprime_ab {d b : Nat} {a : Int} (hd : d ≥ 2) (hb : b ≥ 1)
    (hcop : Nat.gcd a.natAbs b = 1) :
    ∀ n : Nat, n ≥ 1 →
      Nat.gcd (Atilde d a b n).natAbs a.natAbs = 1 ∧
      Nat.gcd (Atilde d a b n).natAbs b = 1
  | 0, hn => by omega
  | 1, _ => by simp [Atilde]
  | n + 2, _ => by
    have ⟨iha, ihb⟩ := Atilde_coprime_ab hd hb hcop (n + 1) (by omega)
    have hrec : Atilde d a b (n + 2) =
        a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d + (b : Int) ^ (d ^ (n + 1) - 1) := rfl
    have hd1 : d - 1 ≥ 1 := by omega
    have hdn : d ^ (n + 1) - 1 ≥ 1 := by
      have : d ^ (n + 1) ≥ d ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
      simp at this; omega
    -- Show no prime `p` divides `gcd(Atilde_{n+2}, a)` or `gcd(Atilde_{n+2}, b)`:
    have cop_from_no_prime : ∀ x y : Nat, (∀ p : Nat, IsPrime p → p ∣ x → ¬ (p ∣ y)) → Nat.gcd x y = 1 := by
      intro x y hno
      by_cases h1 : Nat.gcd x y = 1
      · exact h1
      · by_cases h0 : Nat.gcd x y = 0
        · exfalso
          have hx0 : x = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
          have hy0 : y = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
          exact hno 2 isPrime_two (hx0 ▸ Nat.dvd_zero 2) (hy0 ▸ Nat.dvd_zero 2)
        · exfalso
          let p := minFac (Nat.gcd x y)
          have hp : IsPrime p := minFac_isPrime (by omega)
          have hpd := minFac_dvd (by omega : Nat.gcd x y ≥ 2)
          exact hno p hp (Nat.dvd_trans hpd (Nat.gcd_dvd_left x y))
                         (Nat.dvd_trans hpd (Nat.gcd_dvd_right x y))
    have int_dvd_of_natAbs : ∀ (p : Nat) (z : Int), p ∣ z.natAbs ↔ (p : Int) ∣ z := by
      intro p z; exact Int.ofNat_dvd_left.symm
    constructor
    · apply cop_from_no_prime
      intro p hp hpAt hpa
      have hpAt' : (p : Int) ∣ Atilde d a b (n + 2) := (int_dvd_of_natAbs p _).mp hpAt
      have hpa' : (p : Int) ∣ a := (int_dvd_of_natAbs p a).mp hpa
      have hpa_pow : (p : Int) ∣ a ^ (d - 1) := by
        cases hm : d - 1 with
        | zero => omega
        | succ k => rw [Int.pow_succ]; exact int_dvd_mul_right hpa'
      have hterm1 : (p : Int) ∣ a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d :=
        int_dvd_mul_left hpa_pow
      have hbp : (p : Int) ∣ (b : Int) ^ (d ^ (n + 1) - 1) := by
        have hsub : (b : Int) ^ (d ^ (n + 1) - 1) =
            Atilde d a b (n + 2) - a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d := by
          rw [hrec]; omega
        rw [hsub]; exact Int.dvd_sub hpAt' hterm1
      have hbp_nat : p ∣ b ^ (d ^ (n + 1) - 1) := by
        have h1 := (int_dvd_of_natAbs p _).mpr hbp
        rwa [int_natAbs_pow, Int.natAbs_natCast] at h1
      have hpb : p ∣ b := hp.dvd_pow hbp_nat
      have hpg : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd hpa hpb
      rw [hcop] at hpg
      have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
    · apply cop_from_no_prime
      intro p hp hpAt hpb
      have hpAt' : (p : Int) ∣ Atilde d a b (n + 2) := (int_dvd_of_natAbs p _).mp hpAt
      have hpb' : (p : Int) ∣ (b : Int) := Int.ofNat_dvd.mpr hpb
      have hbp_pow : (p : Int) ∣ (b : Int) ^ (d ^ (n + 1) - 1) := by
        cases hm : d ^ (n + 1) - 1 with
        | zero => omega
        | succ k => rw [Int.pow_succ]; exact int_dvd_mul_right hpb'
      have hterm1 : (p : Int) ∣ a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d := by
        have hsub : a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d =
            Atilde d a b (n + 2) - (b : Int) ^ (d ^ (n + 1) - 1) := by
          rw [hrec]; omega
        rw [hsub]; exact Int.dvd_sub hpAt' hbp_pow
      have hterm1_nat : p ∣ a.natAbs ^ (d - 1) * (Atilde d a b (n + 1)).natAbs ^ d := by
        have h1 := (int_dvd_of_natAbs p _).mpr hterm1
        rwa [int_natAbs_mul, int_natAbs_pow, int_natAbs_pow] at h1
      rcases hp.dvd_mul hterm1_nat with hpa_p | hpA_p
      · have hpa := hp.dvd_pow hpa_p
        have hpg : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd hpa hpb
        rw [hcop] at hpg
        have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
      · have hpA := hp.dvd_pow hpA_p
        have hpg : p ∣ Nat.gcd (Atilde d a b (n + 1)).natAbs b := Nat.dvd_gcd hpA hpb
        rw [ihb] at hpg
        have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega

/-- Pairwise coprimality of consecutive terms `gcd(Atilde_n, Atilde_{n-1}) = 1` for all `n ≥ 2`. -/
theorem Atilde_coprime_prev {d b : Nat} {a : Int} (hd : d ≥ 2) (hb : b ≥ 1)
    (hcop : Nat.gcd a.natAbs b = 1) {n : Nat} (hn : n ≥ 2) :
    Nat.gcd (Atilde d a b n).natAbs (Atilde d a b (n - 1)).natAbs = 1 := by
  have ⟨_, ihb⟩ := Atilde_coprime_ab hd hb hcop (n - 1) (by omega)
  have hrec := Atilde_rec d a b hn
  by_cases h1 : Nat.gcd (Atilde d a b n).natAbs (Atilde d a b (n - 1)).natAbs = 1
  · exact h1
  · by_cases h0 : Nat.gcd (Atilde d a b n).natAbs (Atilde d a b (n - 1)).natAbs = 0
    · exfalso
      have hb0 := (Nat.gcd_eq_zero_iff.mp h0).2
      rw [hb0, Nat.gcd_zero_left] at ihb
      -- `Atilde_{n-1} = 0` and `b = 1` still contradicts `Atilde_n = 1` from `hrec`:
      have hAn_eq : Atilde d a b n = 1 := by
        have hzero : Atilde d a b (n - 1) = 0 := Int.natAbs_eq_zero.mp hb0
        have hpow0 : (Atilde d a b (n - 1)) ^ d = 0 := by
          rw [hzero]; cases d with | zero => omega | succ k => rw [Int.pow_succ]; simp
        have hpow1 : (b : Int) ^ (d ^ (n - 1) - 1) = 1 := by
          rw [ihb]; exact Int.one_pow
        rw [hpow0, Int.mul_zero, Int.sub_zero, hpow1] at hrec
        exact hrec
      have hAn0 := (Nat.gcd_eq_zero_iff.mp h0).1
      rw [hAn_eq] at hAn0; simp at hAn0
    · exfalso
      let p := minFac (Nat.gcd (Atilde d a b n).natAbs (Atilde d a b (n - 1)).natAbs)
      have hp : IsPrime p := minFac_isPrime (by omega)
      have hpd := minFac_dvd (by omega : Nat.gcd (Atilde d a b n).natAbs (Atilde d a b (n - 1)).natAbs ≥ 2)
      have hp1 : p ∣ (Atilde d a b n).natAbs := Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ (Atilde d a b (n - 1)).natAbs := Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hp1' : (p : Int) ∣ Atilde d a b n := Int.ofNat_dvd_left.mpr hp1
      have hp2' : (p : Int) ∣ Atilde d a b (n - 1) := Int.ofNat_dvd_left.mpr hp2
      have hpow2 : (p : Int) ∣ (Atilde d a b (n - 1)) ^ d := by
        cases d with | zero => omega | succ k => rw [Int.pow_succ]; exact int_dvd_mul_right hp2'
      have hbp : (p : Int) ∣ (b : Int) ^ (d ^ (n - 1) - 1) := by
        rw [← hrec]; exact Int.dvd_sub hp1' (int_dvd_mul_right hpow2)
      have hbp_nat : p ∣ b ^ (d ^ (n - 1) - 1) := by
        have h' := Int.ofNat_dvd_left.mp hbp
        rwa [int_natAbs_pow, Int.natAbs_natCast] at h'
      have hpb : p ∣ b := hp.dvd_pow hbp_nat
      have hpg : p ∣ Nat.gcd (Atilde d a b (n - 1)).natAbs b := Nat.dvd_gcd hp2 hpb
      rw [ihb] at hpg
      have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega

/-- Full 3-term pairwise coprimality of `Atilde_n - a^(d-1) * Atilde_{n-1}^d = b^(d^(n-1)-1)`. -/
theorem Atilde_3term_pairwise_coprime {d b : Nat} {a : Int} (hd : d ≥ 2) (hb : b ≥ 1)
    (hcop : Nat.gcd a.natAbs b = 1) {n : Nat} (hn : n ≥ 2) :
    Nat.gcd (Atilde d a b n).natAbs (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs = 1 ∧
    Nat.gcd (Atilde d a b n).natAbs (b ^ (d ^ (n - 1) - 1)) = 1 ∧
    Nat.gcd (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs (b ^ (d ^ (n - 1) - 1)) = 1 := by
  have ⟨hna, hnb⟩ := Atilde_coprime_ab hd hb hcop n (by omega)
  have ⟨_, hn1b⟩ := Atilde_coprime_ab hd hb hcop (n - 1) (by omega)
  have hprev := Atilde_coprime_prev hd hb hcop hn
  rw [int_natAbs_mul, int_natAbs_pow, int_natAbs_pow]
  refine ⟨nat_coprime_mul_right (nat_coprime_pow_right hna _) (nat_coprime_pow_right hprev _),
          nat_coprime_pow_right hnb _,
          nat_coprime_pow_right (nat_coprime_mul_left (nat_coprime_pow_left hcop _)
                                                       (nat_coprime_pow_left hn1b _)) _⟩

-- ============================================================================
-- PART 2: EXACT-MULTIPLICITY RIGID DIVISIBILITY (ALL `p ∤ a*b`, INCL. `p ∣ d`!)
-- ============================================================================

/-- Elementary ring identity `(u - v) ∣ (u^d - v^d)` over `Int` (no division by `d`!). -/
theorem int_sub_dvd_pow_sub (u v : Int) : ∀ d : Nat, (u - v) ∣ (u ^ d - v ^ d)
  | 0 => by simp
  | d + 1 => by
    have ih := int_sub_dvd_pow_sub u v d
    have hid : u ^ (d + 1) - v ^ (d + 1) = (u ^ d - v ^ d) * u + v ^ d * (u - v) := by
      rw [Int.pow_succ, Int.pow_succ]
      have h1 : (u ^ d - v ^ d) * u = u ^ d * u - v ^ d * u := Int.sub_mul _ _ _
      have h2 : v ^ d * (u - v) = v ^ d * u - v ^ d * v := Int.mul_sub _ _ _
      omega
    rw [hid]
    exact Int.dvd_add (int_dvd_mul_left ih) (int_dvd_mul_right (Int.dvd_refl _))

/-- Polynomial iteration `z ↦ z^d + c_m` over `Int` (used mod `p^(d*e)`). -/
def fModIter (d : Nat) (c_m : Int) : Nat → Int → Int
  | 0, z => z
  | j + 1, z => (fModIter d c_m j z) ^ d + c_m

theorem fModIter_add (d : Nat) (c_m : Int) (z : Int) :
    ∀ j k : Nat, fModIter d c_m (j + k) z = fModIter d c_m j (fModIter d c_m k z)
  | 0, k => by simp [fModIter]
  | j + 1, k => by
    rw [Nat.succ_add, fModIter, fModIter, fModIter_add d c_m z j k]

/-- Core rigidity congruence (ZERO division by `d`, valid for ALL `p` including `p ∣ d`!):
    if `p^e ∣ z`, then `p^(d*e) ∣ (fModIter d c_m j z - fModIter d c_m j 0)` for all `j ≥ 1`. -/
theorem fModIter_congr_pow {d e p : Nat} {c_m z : Int} (hd : d ≥ 2)
    (hz : ((p : Int) ^ e) ∣ z) :
    ∀ j : Nat, j ≥ 1 → ((p : Int) ^ (d * e)) ∣ (fModIter d c_m j z - fModIter d c_m j 0)
  | 0, hj => by omega
  | 1, _ => by
    simp only [fModIter]
    have h0d : (0 : Int) ^ d = 0 := by
      cases d with | zero => omega | succ k => rw [Int.pow_succ]; simp
    have hsub : (z ^ d + c_m) - ((0 : Int) ^ d + c_m) = z ^ d := by rw [h0d]; omega
    rw [hsub]
    rcases hz with ⟨t, ht⟩
    refine ⟨t ^ d, ?_⟩
    rw [ht, Int.mul_pow, ← Int.pow_mul, Nat.mul_comm e d]
  | j + 2, _ => by
    have ih := fModIter_congr_pow (c_m := c_m) hd hz (j + 1) (by omega)
    have h1 : fModIter d c_m (j + 2) z = (fModIter d c_m (j + 1) z) ^ d + c_m := rfl
    have h2 : fModIter d c_m (j + 2) 0 = (fModIter d c_m (j + 1) 0) ^ d + c_m := rfl
    rw [h1, h2]
    have hsub : ((fModIter d c_m (j + 1) z) ^ d + c_m) - ((fModIter d c_m (j + 1) 0) ^ d + c_m) =
                (fModIter d c_m (j + 1) z) ^ d - (fModIter d c_m (j + 1) 0) ^ d := by omega
    rw [hsub]
    exact Int.dvd_trans ih (int_sub_dvd_pow_sub _ _ d)

/-- Bézout modular inverse over `Int`: if `gcd(b, M) = 1`, then `∃ binv, M ∣ b * binv - 1`. -/
theorem exists_mod_inv_int {b M : Nat} (hcop : Nat.gcd b M = 1) :
    ∃ binv : Int, (M : Int) ∣ ((b : Int) * binv - 1) := by
  rcases exists_bezout_nat b M with ⟨u, v, huv⟩
  rw [hcop] at huv
  refine ⟨u, -v, ?_⟩
  have h1 : (M : Int) * (-v) = -((M : Int) * v) := Int.mul_neg _ _
  omega

/-- Bridge between `fModIter d (a * binv) n 0` and `a * Atilde d a b n` modulo `M`. -/
theorem fModIter_bridge_Atilde {d b M : Nat} {a binv : Int} (hd : d ≥ 2)
    (hinv : (M : Int) ∣ ((b : Int) * binv - 1)) :
    ∀ n : Nat, n ≥ 1 →
      (M : Int) ∣ ((b : Int) ^ (d ^ (n - 1)) * fModIter d (a * binv) n 0 - a * Atilde d a b n)
  | 0, hn => by omega
  | 1, _ => by
    simp only [fModIter, Atilde, Nat.sub_self, Nat.pow_zero, Int.pow_one, Int.mul_one]
    have h0d : (0 : Int) ^ d = 0 := by
      cases d with | zero => omega | succ k => rw [Int.pow_succ]; simp
    rw [h0d, Int.zero_add]
    have hid : (b : Int) * (a * binv) - a = a * ((b : Int) * binv - 1) := by grind
    rw [hid]
    exact int_dvd_mul_right hinv
  | n + 2, _ => by
    have ih := fModIter_bridge_Atilde (a := a) hd hinv (n + 1) (by omega)
    simp only [fModIter]
    have hAt : Atilde d a b (n + 2) =
        a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d + (b : Int) ^ (d ^ (n + 1) - 1) := rfl
    have h1 : (M : Int) ∣ (((b : Int) ^ (d ^ n) * fModIter d (a * binv) (n + 1) 0) ^ d -
                           (a * Atilde d a b (n + 1)) ^ d) :=
      Int.dvd_trans ih (int_sub_dvd_pow_sub _ _ d)
    have hbp1 : ((b : Int) ^ (d ^ n)) ^ d = (b : Int) ^ (d ^ (n + 1)) := by
      rw [← Int.pow_mul, Nat.pow_succ]
    rw [Int.mul_pow, hbp1, Int.mul_pow] at h1
    have hd1 : d ^ (n + 1) ≥ 1 := Nat.pow_pos (by omega)
    have hbp_split : (b : Int) ^ (d ^ (n + 1)) = (b : Int) ^ (d ^ (n + 1) - 1) * (b : Int) := by
      conv => lhs; rw [← Nat.sub_add_cancel hd1, Int.pow_succ]
    have h2 : (M : Int) ∣ ((b : Int) ^ (d ^ (n + 1)) * (a * binv) -
                           a * (b : Int) ^ (d ^ (n + 1) - 1)) := by
      have hid : (b : Int) ^ (d ^ (n + 1)) * (a * binv) - a * (b : Int) ^ (d ^ (n + 1) - 1) =
                 a * (b : Int) ^ (d ^ (n + 1) - 1) * ((b : Int) * binv - 1) := by
        rw [hbp_split]; grind
      rw [hid]
      exact int_dvd_mul_right hinv
    have hsum := Int.dvd_add h1 h2
    have hgoal : (b : Int) ^ (d ^ (n + 1)) * ((fModIter d (a * binv) (n + 1) 0) ^ d + a * binv) -
                 a * Atilde d a b (n + 2) =
                 ((b : Int) ^ (d ^ (n + 1)) * (fModIter d (a * binv) (n + 1) 0) ^ d -
                  a ^ d * (Atilde d a b (n + 1)) ^ d) +
                 ((b : Int) ^ (d ^ (n + 1)) * (a * binv) - a * (b : Int) ^ (d ^ (n + 1) - 1)) := by
      rw [hAt]
      have ha_pow : a * a ^ (d - 1) = a ^ d := by
        conv => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), Int.pow_succ, Int.mul_comm]
      have e1 : a * (a ^ (d - 1) * (Atilde d a b (n + 1)) ^ d + (b : Int) ^ (d ^ (n + 1) - 1)) =
                a ^ d * (Atilde d a b (n + 1)) ^ d + a * (b : Int) ^ (d ^ (n + 1) - 1) := by
        rw [Int.mul_add, ← Int.mul_assoc, ha_pow]
      rw [e1, Int.mul_add]; omega
    show (M : Int) ∣ ((b : Int) ^ (d ^ (n + 1)) * ((fModIter d (a * binv) (n + 1) 0) ^ d + a * binv) -
                      a * Atilde d a b (n + 2))
    rw [hgoal]; exact hsum

/-- **Lemma 3.2 (Exact-Multiplicity Rigid Divisibility — Valid for ALL `p ∤ a*b`, Including `p ∣ d`!):**
    If `m ≥ 2` is minimal with `p ∣ Atilde_m` and `e = v_p(Atilde_m) ≥ 1`, then:
    (1) `p ∣ Atilde_n ↔ m ∣ n` for all `n ≥ 1`;
    (2) `v_p(Atilde_{k*m}) = e` EXACTLY for every `k ≥ 1`! -/
theorem rigid_divisibility_exact_val {d b m p : Nat} {a : Int}
    (hd : d ≥ 2) (_hb : b ≥ 1) (hp : IsPrime p)
    (hpa : ¬ (p ∣ a.natAbs)) (hpb : ¬ (p ∣ b))
    (hm : m ≥ 2)
    (hAt_ne : ∀ n : Nat, n ≥ 1 → Atilde d a b n ≠ 0)
    (hdiv_m : p ∣ (Atilde d a b m).natAbs)
    (hmin : ∀ r : Nat, 1 ≤ r → r < m → ¬ (p ∣ (Atilde d a b r).natAbs)) :
    (∀ n : Nat, n ≥ 1 → (p ∣ (Atilde d a b n).natAbs ↔ m ∣ n)) ∧
    (∀ k : Nat, k ≥ 1 → padicVal (Atilde d a b (k * m)).natAbs p =
                        padicVal (Atilde d a b m).natAbs p) := by
  let e := padicVal (Atilde d a b m).natAbs p
  have hAtm_pos : (Atilde d a b m).natAbs > 0 := Int.natAbs_pos.mpr (hAt_ne m (by omega))
  have he_pos : e ≥ 1 := padicVal_pos_of_dvd hAtm_pos hp.1 hdiv_m
  have hde_gt : d * e ≥ e + 1 := by
    have : d * e ≥ 2 * e := Nat.mul_le_mul_right e hd
    omega
  have hcop_b : Nat.gcd b (p ^ (d * e)) = 1 := by
    rw [Nat.gcd_comm]; exact nat_coprime_pow_left (hp.coprime_of_not_dvd hpb) (d * e)
  rcases exists_mod_inv_int hcop_b with ⟨binv, hinv⟩
  let c_m := a * binv
  -- Bridge for any `n ≥ 1` and any `t ≤ d * e`: `p^t ∣ f^n(0) ↔ p^t ∣ Atilde_n`!
  have bridge_iff : ∀ (n t : Nat), n ≥ 1 → t ≤ d * e →
      (((p : Int) ^ t) ∣ fModIter d c_m n 0 ↔ p ^ t ∣ (Atilde d a b n).natAbs) := by
    intro n t hn htle
    have hbr_full := fModIter_bridge_Atilde (d := d) (b := b) (a := a) (M := p ^ (d * e)) hd hinv n hn
    have hpow_dvd : ((p : Int) ^ t) ∣ ((p ^ (d * e) : Nat) : Int) := by
      rw [Int.natCast_pow]
      refine ⟨(p : Int) ^ (d * e - t), ?_⟩
      rw [← Int.pow_add, Nat.add_sub_of_le htle]
    have hbr := Int.dvd_trans hpow_dvd hbr_full
    have hcop_a : Nat.gcd (p ^ t) a.natAbs = 1 :=
      nat_coprime_pow_left (hp.coprime_of_not_dvd hpa) t
    have hcop_bp : Nat.gcd (p ^ t) (b ^ (d ^ (n - 1))) = 1 :=
      nat_coprime_pow_left (nat_coprime_pow_right (hp.coprime_of_not_dvd hpb) _) t
    constructor
    · intro hfn
      have hd1 : ((p : Int) ^ t) ∣ a * Atilde d a b n := by
        have hmul : ((p : Int) ^ t) ∣ (b : Int) ^ (d ^ (n - 1)) * fModIter d c_m n 0 :=
          int_dvd_mul_right hfn
        have hsub : a * Atilde d a b n =
            (b : Int) ^ (d ^ (n - 1)) * fModIter d c_m n 0 -
            ((b : Int) ^ (d ^ (n - 1)) * fModIter d c_m n 0 - a * Atilde d a b n) := by omega
        rw [hsub]; exact Int.dvd_sub hmul hbr
      have hd1_nat : p ^ t ∣ a.natAbs * (Atilde d a b n).natAbs := by
        have h' : ((p ^ t : Nat) : Int) ∣ a * Atilde d a b n := by rwa [Int.natCast_pow]
        have h'' := Int.ofNat_dvd_left.mp h'
        rwa [int_natAbs_mul] at h''
      exact nat_dvd_of_dvd_mul_left hcop_a hd1_nat
    · intro hAt
      have hAt' : ((p : Int) ^ t) ∣ a * Atilde d a b n := by
        have h1 : ((p ^ t : Nat) : Int) ∣ Atilde d a b n := Int.ofNat_dvd_left.mpr hAt
        rw [Int.natCast_pow] at h1
        exact int_dvd_mul_right h1
      have hd1 : ((p : Int) ^ t) ∣ (b : Int) ^ (d ^ (n - 1)) * fModIter d c_m n 0 := by
        have hadd : (b : Int) ^ (d ^ (n - 1)) * fModIter d c_m n 0 =
            ((b : Int) ^ (d ^ (n - 1)) * fModIter d c_m n 0 - a * Atilde d a b n) +
            a * Atilde d a b n := by omega
        rw [hadd]; exact Int.dvd_add hbr hAt'
      have hd1_nat : p ^ t ∣ b ^ (d ^ (n - 1)) * (fModIter d c_m n 0).natAbs := by
        have h' : ((p ^ t : Nat) : Int) ∣ (b : Int) ^ (d ^ (n - 1)) * fModIter d c_m n 0 := by
          rwa [Int.natCast_pow]
        have h'' := Int.ofNat_dvd_left.mp h'
        rwa [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at h''
      have hfn_nat : p ^ t ∣ (fModIter d c_m n 0).natAbs := nat_dvd_of_dvd_mul_left hcop_bp hd1_nat
      have h' : ((p ^ t : Nat) : Int) ∣ fModIter d c_m n 0 := Int.ofNat_dvd_left.mpr hfn_nat
      rwa [Int.natCast_pow] at h'
  -- Step A: `p^e ∣ f^m(0)` and `¬ p^(e+1) ∣ f^m(0)`.
  have hfm_e : ((p : Int) ^ e) ∣ fModIter d c_m m 0 :=
    (bridge_iff m e (by omega) (by omega)).mpr (padicVal_pow_dvd hAtm_pos hp.1)
  have hfm_not_e1 : ¬ (((p : Int) ^ (e + 1)) ∣ fModIter d c_m m 0) := by
    intro h
    have hAt_e1 := (bridge_iff m (e + 1) (by omega) hde_gt).mp h
    have hge := padicVal_ge_of_pow_dvd hAtm_pos hp hAt_e1
    omega
  -- Step B: By induction on `k ≥ 1`, `p^(d*e) ∣ f^(k*m)(0) - f^m(0)` (hence `p^e ∣ f^(k*m)(0)`).
  have hkm_congr : ∀ k : Nat, k ≥ 1 →
      ((p : Int) ^ (d * e)) ∣ (fModIter d c_m (k * m) 0 - fModIter d c_m m 0) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero => simp
      | succ k' =>
        have hk1 : k' + 1 ≥ 1 := by omega
        have hprev := ih hk1
        have hpe_prev : ((p : Int) ^ e) ∣ fModIter d c_m ((k' + 1) * m) 0 := by
          have hsub : ((p : Int) ^ e) ∣ ((p : Int) ^ (d * e)) :=
            ⟨(p : Int) ^ (d * e - e), by rw [← Int.pow_add, Nat.add_sub_of_le (by omega)]⟩
          have hdiff := Int.dvd_trans hsub hprev
          have heq : fModIter d c_m ((k' + 1) * m) 0 =
              (fModIter d c_m ((k' + 1) * m) 0 - fModIter d c_m m 0) + fModIter d c_m m 0 := by omega
          rw [heq]; exact Int.dvd_add hdiff hfm_e
        have hstep := fModIter_congr_pow (d := d) (e := e) (p := p) (c_m := c_m) hd hpe_prev m (by omega)
        have hadd_eq : (k' + 2) * m = m + (k' + 1) * m := by
          rw [Nat.succ_mul, Nat.add_comm]
        rw [hadd_eq, fModIter_add]
        exact hstep
  -- Step C: Deduce exact valuation `padicVal (Atilde_{k*m}) p = e` for every `k ≥ 1`.
  have hval_km : ∀ k : Nat, k ≥ 1 → padicVal (Atilde d a b (k * m)).natAbs p = e := by
    intro k hk
    have hkm_pos : k * m ≥ 1 := Nat.mul_pos hk (by omega)
    have hAtkm_pos : (Atilde d a b (k * m)).natAbs > 0 := Int.natAbs_pos.mpr (hAt_ne (k * m) hkm_pos)
    have hcongr := hkm_congr k hk
    have hpe1_sub : ((p : Int) ^ (e + 1)) ∣ ((p : Int) ^ (d * e)) :=
      ⟨(p : Int) ^ (d * e - (e + 1)), by rw [← Int.pow_add, Nat.add_sub_of_le hde_gt]⟩
    have hpe_sub : ((p : Int) ^ e) ∣ ((p : Int) ^ (d * e)) :=
      ⟨(p : Int) ^ (d * e - e), by rw [← Int.pow_add, Nat.add_sub_of_le (by omega)]⟩
    have h_e : ((p : Int) ^ e) ∣ fModIter d c_m (k * m) 0 := by
      have heq : fModIter d c_m (k * m) 0 =
          (fModIter d c_m (k * m) 0 - fModIter d c_m m 0) + fModIter d c_m m 0 := by omega
      rw [heq]; exact Int.dvd_add (Int.dvd_trans hpe_sub hcongr) hfm_e
    have h_not_e1 : ¬ (((p : Int) ^ (e + 1)) ∣ fModIter d c_m (k * m) 0) := by
      intro h
      apply hfm_not_e1
      have heq : fModIter d c_m m 0 =
          fModIter d c_m (k * m) 0 - (fModIter d c_m (k * m) 0 - fModIter d c_m m 0) := by omega
      rw [heq]; exact Int.dvd_sub h (Int.dvd_trans hpe1_sub hcongr)
    exact padicVal_eq_of_dvd_not_succ hAtkm_pos hp
      ((bridge_iff (k * m) e hkm_pos (by omega)).mp h_e)
      (fun h => h_not_e1 ((bridge_iff (k * m) (e + 1) hkm_pos hde_gt).mpr h))
  refine ⟨?_, hval_km⟩
  -- Step D: `p ∣ Atilde_n ↔ m ∣ n`.
  intro n hn
  constructor
  · intro hpAn
    let q := n / m
    let r := n % m
    have hr_lt : r < m := Nat.mod_lt n (by omega)
    have hqr : n = r + q * m := by
      dsimp only [q, r]
      have hdm := Nat.div_add_mod n m
      rw [Nat.mul_comm] at hdm
      omega
    by_cases hr0 : r = 0
    · exact ⟨q, by rw [Nat.mul_comm]; omega⟩
    · exfalso
      have hr_ge1 : 1 ≤ r := by omega
      have hpe_qm : ((p : Int) ^ e) ∣ fModIter d c_m (q * m) 0 := by
        cases q with
        | zero => simp [fModIter]
        | succ q' =>
          have hcongr := hkm_congr (q' + 1) (by omega)
          have hpe_sub : ((p : Int) ^ e) ∣ ((p : Int) ^ (d * e)) :=
            ⟨(p : Int) ^ (d * e - e), by rw [← Int.pow_add, Nat.add_sub_of_le (by omega)]⟩
          have heq : fModIter d c_m ((q' + 1) * m) 0 =
              (fModIter d c_m ((q' + 1) * m) 0 - fModIter d c_m m 0) + fModIter d c_m m 0 := by omega
          rw [heq]; exact Int.dvd_add (Int.dvd_trans hpe_sub hcongr) hfm_e
      have hstep := fModIter_congr_pow (d := d) (e := e) (p := p) (c_m := c_m) hd hpe_qm r hr_ge1
      have hp1_sub : ((p : Int) ^ 1) ∣ ((p : Int) ^ (d * e)) :=
        ⟨(p : Int) ^ (d * e - 1), by rw [← Int.pow_add, Nat.add_sub_of_le (by omega)]⟩
      have hdiff1 := Int.dvd_trans hp1_sub hstep
      have hfn1 : ((p : Int) ^ 1) ∣ fModIter d c_m n 0 :=
        (bridge_iff n 1 hn (by omega)).mpr (by simpa using hpAn)
      rw [hqr, fModIter_add] at hfn1
      have hfr1 : ((p : Int) ^ 1) ∣ fModIter d c_m r 0 := by
        have heq : fModIter d c_m r 0 =
            fModIter d c_m r (fModIter d c_m (q * m) 0) -
            (fModIter d c_m r (fModIter d c_m (q * m) 0) - fModIter d c_m r 0) := by omega
        rw [heq]; exact Int.dvd_sub hfn1 hdiff1
      have hpAr : p ∣ (Atilde d a b r).natAbs := by
        have h := (bridge_iff r 1 hr_ge1 (by omega)).mp hfr1
        simpa using h
      exact hmin r hr_ge1 hr_lt hpAr
  · rintro ⟨k, rfl⟩
    have hk1 : k ≥ 1 := by
      cases k with | zero => simp at hn | succ _ => omega
    have hAt_pos : (Atilde d a b (m * k)).natAbs > 0 := Int.natAbs_pos.mpr (hAt_ne (m * k) hn)
    have hval := hval_km k hk1
    rw [Nat.mul_comm] at hval
    exact dvd_of_padicVal_pos hAt_pos hp.1 (by omega)

-- ============================================================================
-- PART 3: PRIMITIVE DIVISORS, OLD PART `U_n`, AND `U_n ∣ ∏ |Atilde_{n/q}|`
-- ============================================================================

/-- `p` is a primitive prime divisor of `A_n = a * Atilde_n`. -/
def HasPrimitivePrimeDiv (d : Nat) (a : Int) (b : Nat) (n p : Nat) : Prop :=
  IsPrime p ∧ p ∣ (a * Atilde d a b n).natAbs ∧
  ∀ k : Nat, 1 ≤ k → k < n → ¬ (p ∣ (a * Atilde d a b k).natAbs)

/-- For `n ≥ 2`, primitive prime divisors of `A_n = a * Atilde_n` coincide with those of `Atilde_n`
    with identical `p`-adic valuation (`Proposition 3.1(4)`). -/
theorem prim_prime_iff_Atilde {d b n p : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (ha : a ≠ 0) (hcop : Nat.gcd a.natAbs b = 1)
    (hn : n ≥ 2) (hAtn : Atilde d a b n ≠ 0) :
    (HasPrimitivePrimeDiv d a b n p ↔
      IsPrime p ∧ p ∣ (Atilde d a b n).natAbs ∧
      ∀ k : Nat, 1 ≤ k → k < n → ¬ (p ∣ (Atilde d a b k).natAbs)) ∧
    (HasPrimitivePrimeDiv d a b n p →
      padicVal (a * Atilde d a b n).natAbs p = padicVal (Atilde d a b n).natAbs p) := by
  have ⟨hna, _⟩ := Atilde_coprime_ab hd hb hcop n (by omega)
  have hiff : HasPrimitivePrimeDiv d a b n p ↔
      IsPrime p ∧ p ∣ (Atilde d a b n).natAbs ∧
      ∀ k : Nat, 1 ≤ k → k < n → ¬ (p ∣ (Atilde d a b k).natAbs) := by
    unfold HasPrimitivePrimeDiv
    constructor
    · rintro ⟨hp, hpAn, hprev⟩
      have hpa_not : ¬ (p ∣ a.natAbs) := by
        have h1 := hprev 1 (by omega) (by omega)
        simpa [Atilde] using h1
      rw [int_natAbs_mul] at hpAn
      have hpAt : p ∣ (Atilde d a b n).natAbs :=
        (hp.dvd_mul hpAn).resolve_left hpa_not
      refine ⟨hp, hpAt, fun k hk1 hkn hpk => hprev k hk1 hkn ?_⟩
      rw [int_natAbs_mul]; exact nat_dvd_mul_right_of_dvd hpk
    · rintro ⟨hp, hpAt, hprev⟩
      have hpa_not : ¬ (p ∣ a.natAbs) := by
        intro hpa
        have hpg : p ∣ Nat.gcd (Atilde d a b n).natAbs a.natAbs := Nat.dvd_gcd hpAt hpa
        rw [hna] at hpg
        have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
      refine ⟨hp, by rw [int_natAbs_mul]; exact nat_dvd_mul_right_of_dvd hpAt, fun k hk1 hkn hpk => ?_⟩
      rw [int_natAbs_mul] at hpk
      rcases hp.dvd_mul hpk with hpa | hpat
      · exact hpa_not hpa
      · exact hprev k hk1 hkn hpat
  refine ⟨hiff, fun hppd => ?_⟩
  have ⟨hp, hpAt, _⟩ := hiff.mp hppd
  have hpa_not : ¬ (p ∣ a.natAbs) := by
    intro hpa
    have hpg : p ∣ Nat.gcd (Atilde d a b n).natAbs a.natAbs := Nat.dvd_gcd hpAt hpa
    rw [hna] at hpg
    have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
  rw [int_natAbs_mul, padicVal_mul (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hAtn) hp,
      padicVal_eq_zero_of_not_dvd hpa_not, Nat.zero_add]

/-- Decidable check whether `p` divides some earlier `Atilde_k` (`1 ≤ k < n`). -/
def isOldPrimeBool (d : Nat) (a : Int) (b n p : Nat) : Bool :=
  (List.range n).any (fun k => decide (1 ≤ k ∧ p ∣ (Atilde d a b k).natAbs))

theorem isOldPrimeBool_iff (d : Nat) (a : Int) (b n p : Nat) :
    isOldPrimeBool d a b n p = true ↔ ∃ k : Nat, 1 ≤ k ∧ k < n ∧ p ∣ (Atilde d a b k).natAbs := by
  unfold isOldPrimeBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk_mem, hk_cond⟩
    have hkn : k < n := List.mem_range.mp hk_mem
    have ⟨hk1, hdvd⟩ := of_decide_eq_true hk_cond
    exact ⟨k, hk1, hkn, hdvd⟩
  · rintro ⟨k, hk1, hkn, hdvd⟩
    exact ⟨k, List.mem_range.mpr hkn, decide_eq_true ⟨hk1, hdvd⟩⟩

/-- Old part `U_n` and primitive part `P_n` of `|Atilde_n|`. -/
def oldPart (d : Nat) (a : Int) (b n : Nat) : Nat :=
  listProd (((primeDivisors (Atilde d a b n).natAbs).filter (isOldPrimeBool d a b n)).map
    (fun p => p ^ padicVal (Atilde d a b n).natAbs p))

def primPart (d : Nat) (a : Int) (b n : Nat) : Nat :=
  (Atilde d a b n).natAbs / oldPart d a b n

/-- Helper: valuation of `listProd (L.map (fun p => p ^ f p))` at a prime `q` when `L` is nodup primes. -/
theorem padicVal_listProd_primePow {q : Nat} (hq : IsPrime q) (f : Nat → Nat) :
    ∀ L : List Nat, L.Nodup → (∀ p ∈ L, IsPrime p) →
      padicVal (listProd (L.map (fun p => p ^ f p))) q = if q ∈ L then f q else 0
  | [], _, _ => by simp [listProd, padicVal_one]
  | p :: ps, hnd, hpr => by
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_ps⟩
    have hp : IsPrime p := hpr p (List.Mem.head _)
    have hps_pr : ∀ r ∈ ps, IsPrime r := fun r hr => hpr r (List.Mem.tail _ hr)
    have hpos1 : p ^ f p > 0 := Nat.pow_pos (by have := hp.1; omega)
    have hpos2 : listProd (ps.map (fun r => r ^ f r)) > 0 := by
      apply listProd_pos
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact Nat.pow_pos (by have := (hps_pr r hr).1; omega)
    simp only [List.map_cons, listProd]
    rw [padicVal_mul hpos1 hpos2 hq, padicVal_pow (by have := hp.1; omega) hq,
        padicVal_listProd_primePow hq f ps hnd_ps hps_pr]
    by_cases hqp : q = p
    · subst hqp
      rw [padicVal_self hq, Nat.mul_one]
      simp [hnotmem]
    · rw [padicVal_eq_zero_of_ne_prime hq hp hqp, Nat.mul_zero, Nat.zero_add]
      simp [hqp]

theorem oldPart_pos {d b n : Nat} {a : Int} (hAtn : Atilde d a b n ≠ 0) :
    oldPart d a b n > 0 := by
  have hpos : (Atilde d a b n).natAbs > 0 := Int.natAbs_pos.mpr hAtn
  unfold oldPart
  apply listProd_pos
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp_mem, rfl⟩
  have hp := ((mem_primeDivisors_iff hpos).mp (List.mem_filter.mp hp_mem).1).1
  exact Nat.pow_pos (by have := hp.1; omega)

theorem padicVal_oldPart {d b n p : Nat} {a : Int} (hAtn : Atilde d a b n ≠ 0) (hp : IsPrime p) :
    padicVal (oldPart d a b n) p =
      if isOldPrimeBool d a b n p then padicVal (Atilde d a b n).natAbs p else 0 := by
  have hpos : (Atilde d a b n).natAbs > 0 := Int.natAbs_pos.mpr hAtn
  unfold oldPart
  rw [padicVal_listProd_primePow hp _ _ ((primeDivisors_nodup hpos).filter _)
      (fun r hr => ((mem_primeDivisors_iff hpos).mp (List.mem_filter.mp hr).1).1)]
  by_cases hold : isOldPrimeBool d a b n p = true
  · by_cases hdiv : p ∣ (Atilde d a b n).natAbs
    · have hmem : p ∈ (primeDivisors (Atilde d a b n).natAbs).filter (isOldPrimeBool d a b n) :=
        List.mem_filter.mpr ⟨(mem_primeDivisors_iff hpos).mpr ⟨hp, hdiv⟩, hold⟩
      simp [hmem, hold]
    · have hnmem : p ∉ (primeDivisors (Atilde d a b n).natAbs).filter (isOldPrimeBool d a b n) := by
        intro hmem; exact hdiv ((mem_primeDivisors_iff hpos).mp (List.mem_filter.mp hmem).1).2
      simp [hnmem, hold, padicVal_eq_zero_of_not_dvd hdiv]
  · have hnmem : p ∉ (primeDivisors (Atilde d a b n).natAbs).filter (isOldPrimeBool d a b n) := by
      intro hmem; exact hold (List.mem_filter.mp hmem).2
    simp [hnmem, hold]

theorem oldPart_dvd_Atilde {d b n : Nat} {a : Int} (hAtn : Atilde d a b n ≠ 0) :
    oldPart d a b n ∣ (Atilde d a b n).natAbs := by
  have hpos : (Atilde d a b n).natAbs > 0 := Int.natAbs_pos.mpr hAtn
  apply nat_dvd_of_forall_padicVal_le (oldPart_pos hAtn) hpos
  intro p hp
  rw [padicVal_oldPart hAtn hp]
  split <;> omega

theorem oldPart_mul_primPart {d b n : Nat} {a : Int} (hAtn : Atilde d a b n ≠ 0) :
    oldPart d a b n * primPart d a b n = (Atilde d a b n).natAbs := by
  unfold primPart
  exact Nat.mul_div_cancel' (oldPart_dvd_Atilde hAtn)

theorem primPart_pos {d b n : Nat} {a : Int} (hAtn : Atilde d a b n ≠ 0) :
    primPart d a b n > 0 := by
  have hpos : (Atilde d a b n).natAbs > 0 := Int.natAbs_pos.mpr hAtn
  exact Nat.div_pos (Nat.le_of_dvd hpos (oldPart_dvd_Atilde hAtn)) (oldPart_pos hAtn)

theorem padicVal_primPart {d b n p : Nat} {a : Int} (hAtn : Atilde d a b n ≠ 0) (hp : IsPrime p) :
    padicVal (primPart d a b n) p =
      if isOldPrimeBool d a b n p then 0 else padicVal (Atilde d a b n).natAbs p := by
  have hpos : (Atilde d a b n).natAbs > 0 := Int.natAbs_pos.mpr hAtn
  unfold primPart
  rw [padicVal_div hpos (oldPart_dvd_Atilde hAtn) hp, padicVal_oldPart hAtn hp]
  split <;> omega

theorem primPart_dvd_iff_ppd {d b n p : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (ha : a ≠ 0) (hcop : Nat.gcd a.natAbs b = 1)
    (hn : n ≥ 2) (hAtn : Atilde d a b n ≠ 0) (hp : IsPrime p) :
    p ∣ primPart d a b n ↔ HasPrimitivePrimeDiv d a b n p := by
  rw [(prim_prime_iff_Atilde hd hb ha hcop hn hAtn).1]
  have hpos : (Atilde d a b n).natAbs > 0 := Int.natAbs_pos.mpr hAtn
  have hp_pos : primPart d a b n > 0 := primPart_pos hAtn
  constructor
  · intro hdp
    have hv := padicVal_pos_of_dvd hp_pos hp.1 hdp
    rw [padicVal_primPart hAtn hp] at hv
    by_cases hold : isOldPrimeBool d a b n p = true
    · simp [hold] at hv
    · simp only [hold, Bool.false_eq_true, ↓reduceIte] at hv
      refine ⟨hp, dvd_of_padicVal_pos hpos hp.1 hv, fun k hk1 hkn hdk => ?_⟩
      exact hold ((isOldPrimeBool_iff d a b n p).mpr ⟨k, hk1, hkn, hdk⟩)
  · rintro ⟨_, hdiv, hprev⟩
    have hold : isOldPrimeBool d a b n p = false := by
      cases h : isOldPrimeBool d a b n p with
      | false => rfl
      | true =>
        rcases (isOldPrimeBool_iff d a b n p).mp h with ⟨k, hk1, hkn, hdk⟩
        exact absurd hdk (hprev k hk1 hkn)
    apply dvd_of_padicVal_pos hp_pos hp.1
    rw [padicVal_primPart hAtn hp, hold]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact padicVal_pos_of_dvd hpos hp.1 hdiv

/-- Find minimal index `m ≥ 2` where `p ∣ Atilde_m` given that `p ∣ Atilde_k` for some `1 ≤ k`. -/
private theorem exists_min_hit {P : Nat → Prop} [DecidablePred P]
    {k : Nat} (hk : P k) : ∃ m : Nat, P m ∧ ∀ r : Nat, r < m → ¬ P r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hprev : ∃ r : Nat, r < k ∧ P r
    · rcases hprev with ⟨r, hrk, hPr⟩
      exact ih r hrk hPr
    · refine ⟨k, hk, fun r hr hPr => hprev ⟨r, hr, hPr⟩⟩

/-- **Exact Old-Part Divisibility (`Equation (3.2)`):**
    `U_n ∣ ∏_{q ∣ n prime, n/q ≥ 2} |Atilde_{n/q}|`, and in particular `U_p = 1` for prime `p`! -/
theorem oldPart_dvd_prod_divisors {d b n : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hn : n ≥ 2) (hAt_ne : ∀ k : Nat, k ≥ 1 → Atilde d a b k ≠ 0) :
    oldPart d a b n ∣
      listProd (((primeDivisors n).filter (fun q => decide (n / q ≥ 2))).map
        (fun q => (Atilde d a b (n / q)).natAbs)) := by
  have hAtn : Atilde d a b n ≠ 0 := hAt_ne n (by omega)
  have hprod_pos : listProd (((primeDivisors n).filter (fun q => decide (n / q ≥ 2))).map
      (fun q => (Atilde d a b (n / q)).natAbs)) > 0 := by
    apply listProd_pos
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq_mem, rfl⟩
    have hq2 : n / q ≥ 2 := of_decide_eq_true (List.mem_filter.mp hq_mem).2
    exact Int.natAbs_pos.mpr (hAt_ne (n / q) (by omega))
  apply nat_dvd_of_forall_padicVal_le (oldPart_pos hAtn) hprod_pos
  intro p hp
  rw [padicVal_oldPart hAtn hp]
  by_cases hold : isOldPrimeBool d a b n p = true
  · simp only [hold, ↓reduceIte]
    by_cases hdiv_n : p ∣ (Atilde d a b n).natAbs
    · -- `p ∣ Atilde_n` and `p ∣ Atilde_k` for some `1 ≤ k < n`; note `p ∤ a*b`!
      have ⟨hna, hnb⟩ := Atilde_coprime_ab hd hb hcop n (by omega)
      have hpa : ¬ (p ∣ a.natAbs) := fun h => by
        have hpg : p ∣ Nat.gcd (Atilde d a b n).natAbs a.natAbs := Nat.dvd_gcd hdiv_n h
        rw [hna] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
      have hpb : ¬ (p ∣ b) := fun h => by
        have hpg : p ∣ Nat.gcd (Atilde d a b n).natAbs b := Nat.dvd_gcd hdiv_n h
        rw [hnb] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
      rcases (isOldPrimeBool_iff d a b n p).mp hold with ⟨k0, hk0_1, hk0_n, hk0_div⟩
      have hmin_ex := exists_min_hit (P := fun j => 1 ≤ j ∧ p ∣ (Atilde d a b j).natAbs) ⟨hk0_1, hk0_div⟩
      rcases hmin_ex with ⟨m, ⟨hm1, hm_div⟩, hm_min⟩
      have hm_ge2 : m ≥ 2 := by
        by_cases hm_eq1 : m = 1
        · subst hm_eq1; simp [Atilde] at hm_div
          have := hp.1; omega
        · omega
      have hrig := rigid_divisibility_exact_val hd hb hp hpa hpb hm_ge2 hAt_ne hm_div
        (fun r hr1 hrm hpr => hm_min r hrm ⟨hr1, hpr⟩)
      have hmn : m ∣ n := (hrig.1 n (by omega)).mp hdiv_n
      have hmk0 : m ∣ k0 := (hrig.1 k0 hk0_1).mp hk0_div
      have hm_lt_n : m < n := Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega) hmk0) hk0_n
      rcases hmn with ⟨t, ht⟩
      have ht_ge2 : t ≥ 2 := by
        by_cases ht1 : t ≤ 1
        · cases t with
          | zero => simp at ht; omega
          | succ t' =>
            have : t' = 0 := by omega
            subst this; simp at ht; omega
        · omega
      let q := minFac t
      have hq : IsPrime q := minFac_isPrime ht_ge2
      have hqt : q ∣ t := minFac_dvd ht_ge2
      have hqn : q ∣ n := Nat.dvd_trans hqt ⟨m, by rw [ht, Nat.mul_comm]⟩
      rcases hqt with ⟨s, hs⟩
      have hnq_eq : n / q = s * m := by
        have hmul : n = (s * m) * q := by rw [ht, hs]; grind
        rw [hmul, Nat.mul_div_cancel _ (by have := hq.1; omega)]
      have hs_ge1 : s ≥ 1 := by
        cases s with | zero => simp at hs; omega | succ _ => omega
      have hnq_ge2 : n / q ≥ 2 := by
        rw [hnq_eq]; have : s * m ≥ 1 * m := Nat.mul_le_mul_right m hs_ge1; omega
      have hq_mem : q ∈ (primeDivisors n).filter (fun r => decide (n / r ≥ 2)) :=
        List.mem_filter.mpr ⟨(mem_primeDivisors_iff (by omega)).mpr ⟨hq, hqn⟩, decide_eq_true hnq_ge2⟩
      -- Since `q` is in the filtered list, `|Atilde_{n/q}|` divides the product, and has exact val `v_p(Atilde_n)`!
      have hAt_dvd_prod : (Atilde d a b (n / q)).natAbs ∣
          listProd (((primeDivisors n).filter (fun r => decide (n / r ≥ 2))).map
            (fun r => (Atilde d a b (n / r)).natAbs)) := by
        have aux : ∀ (x : Nat) (L : List Nat), x ∈ L → x ∣ listProd L := by
          intro x L
          induction L with
          | nil => intro h; cases h
          | cons y ys ih =>
            intro h
            rcases List.mem_cons.mp h with rfl | htail
            · exact Nat.dvd_mul_right x _
            · exact nat_dvd_mul_right_of_dvd (ih htail)
        exact aux _ _ (List.mem_map.mpr ⟨q, hq_mem, rfl⟩)
      have hval_n : padicVal (Atilde d a b n).natAbs p = padicVal (Atilde d a b m).natAbs p := by
        rw [ht, Nat.mul_comm]; exact hrig.2 t (by omega)
      have hval_nq : padicVal (Atilde d a b (n / q)).natAbs p = padicVal (Atilde d a b m).natAbs p := by
        rw [hnq_eq]; exact hrig.2 s hs_ge1
      rw [hval_n, ← hval_nq]
      exact padicVal_le_of_dvd (Int.natAbs_pos.mpr (hAt_ne (n / q) (by omega))) hprod_pos hp hAt_dvd_prod
    · rw [padicVal_eq_zero_of_not_dvd hdiv_n]; exact Nat.zero_le _
  · simp [hold]

theorem oldPart_eq_one_of_prime {d b p : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hp : IsPrime p) (hAt_ne : ∀ k : Nat, k ≥ 1 → Atilde d a b k ≠ 0) :
    oldPart d a b p = 1 := by
  have hdvd := oldPart_dvd_prod_divisors hd hb hcop hp.1 hAt_ne
  have hfilt : ((primeDivisors p).filter (fun q => decide (p / q ≥ 2))) = [] := by
    have hpd_sub : ∀ q ∈ primeDivisors p, q = p := by
      intro q hq
      have ⟨hqP, hqp⟩ := (mem_primeDivisors_iff (by have := hp.1; omega)).mp hq
      rcases hp.2 q hqp with h1 | h2
      · have := hqP.1; omega
      · exact h2
    cases hL : (primeDivisors p).filter (fun q => decide (p / q ≥ 2)) with
    | nil => rfl
    | cons q qs =>
      have hmem : q ∈ (primeDivisors p).filter (fun r => decide (p / r ≥ 2)) := by
        rw [hL]; exact List.Mem.head _
      have h1 := List.mem_filter.mp hmem
      have hqp := hpd_sub q h1.1
      have hge2 : p / q ≥ 2 := of_decide_eq_true h1.2
      rw [hqp, Nat.div_self (by have := hp.1; omega)] at hge2
      omega
  rw [hfilt] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

-- ============================================================================
-- PART 4: 6-LINE PCF CLASSIFICATION & `K = 1` UNIVERSAL GROWTH LEMMA
-- ============================================================================

/-- Non-PCF characterization for `f_c(z) = z^d + c` (`c = a/b`, `gcd(|a|, b) = 1`, `b ≥ 1`, `d ≥ 2`). -/
def IsNonPCF (d : Nat) (a : Int) (b : Nat) : Prop :=
  a ≠ 0 ∧
  (b = 1 →
    (d = 2 → a ≠ -1 ∧ a ≠ -2) ∧
    (d ≥ 4 ∧ d % 2 = 0 → a ≠ -1))

/-- Case 1 growth (`a > 0 ∨ d % 2 = 1`): `Atilde_k > 0` and `Atilde_{k+1} > Atilde_k^d` (`k ≥ 1`). -/
theorem Atilde_pos_and_grow_case1 {d b : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (ha : a ≠ 0) (hcase : a > 0 ∨ d % 2 = 1) :
    (∀ k : Nat, k ≥ 1 → Atilde d a b k ≥ 1) ∧
    (∀ k : Nat, k ≥ 1 → Atilde d a b (k + 1) > (Atilde d a b k) ^ d) := by
  have ha_pow_ge1 : a ^ (d - 1) ≥ 1 := by
    rcases hcase with hapos | hodd
    · have aux : ∀ m : Nat, a ^ m ≥ 1 := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Int.pow_succ]; have := Int.mul_le_mul_of_nonneg_right ih (by omega : (0 : Int) ≤ a); omega
      exact aux (d - 1)
    · have heven : (d - 1) % 2 = 0 := by omega
      have h2k : d - 1 = 2 * ((d - 1) / 2) := by omega
      rw [h2k, Int.pow_mul]
      have hsq : a ^ 2 ≥ 1 := by
        have h1 : a ^ 2 = a * a := int_pow_two a
        rw [h1]
        by_cases hpos : a > 0
        · have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ a) (by omega : (0 : Int) ≤ a); omega
        · have hneg : -a ≥ 1 := by omega
          have := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ -a)
          have hnn : (-a) * (-a) = a * a := Int.neg_mul_neg a a
          omega
      have aux : ∀ (x : Int), x ≥ 1 → ∀ m : Nat, x ^ m ≥ 1 := by
        intro x hx m; induction m with
        | zero => simp
        | succ m ih => rw [Int.pow_succ]; have := Int.mul_le_mul_of_nonneg_right ih (by omega : (0 : Int) ≤ x); omega
      exact aux (a ^ 2) hsq ((d - 1) / 2)
  have hbp_ge1 : ∀ e : Nat, (b : Int) ^ e ≥ 1 := fun e => by
    have : b ^ e ≥ 1 := Nat.pow_pos hb
    exact_mod_cast this
  have hge1 : ∀ k : Nat, k ≥ 1 → Atilde d a b k ≥ 1 := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero => simp [Atilde]
      | succ k' =>
        have hk := ih (by omega)
        have hAt : Atilde d a b (k' + 2) =
            a ^ (d - 1) * (Atilde d a b (k' + 1)) ^ d + (b : Int) ^ (d ^ (k' + 1) - 1) := rfl
        rw [hAt]
        have hpow_ge1 : (Atilde d a b (k' + 1)) ^ d ≥ 1 := by
          have aux : ∀ (x : Int), x ≥ 1 → ∀ m : Nat, x ^ m ≥ 1 := by
            intro x hx m; induction m with
            | zero => simp
            | succ m ih' => rw [Int.pow_succ]; have := Int.mul_le_mul_of_nonneg_right ih' (by omega : (0 : Int) ≤ x); omega
          exact aux _ hk d
        have hm := Int.mul_le_mul_of_nonneg_right ha_pow_ge1 (by omega : (0 : Int) ≤ (Atilde d a b (k' + 1)) ^ d)
        have hbp := hbp_ge1 (d ^ (k' + 1) - 1)
        omega
  refine ⟨hge1, fun k hk => ?_⟩
  cases k with
  | zero => omega
  | succ k' =>
    have hk1 := hge1 (k' + 1) (by omega)
    have hAt : Atilde d a b (k' + 2) =
        a ^ (d - 1) * (Atilde d a b (k' + 1)) ^ d + (b : Int) ^ (d ^ (k' + 1) - 1) := rfl
    rw [hAt]
    have hpow_nn : (Atilde d a b (k' + 1)) ^ d ≥ 0 := by
      have aux : ∀ (x : Int), x ≥ 0 → ∀ m : Nat, x ^ m ≥ 0 := by
        intro x hx m; induction m with
        | zero => simp
        | succ m ih' => rw [Int.pow_succ]; exact Int.mul_nonneg ih' hx
      exact aux _ (by omega) d
    have hm := Int.mul_le_mul_of_nonneg_right ha_pow_ge1 hpow_nn
    have hbp := hbp_ge1 (d ^ (k' + 1) - 1)
    omega

/-- Helper: for even `d ≥ 2` and `a < 0`, `a^(d-1) = -(a.natAbs^(d-1) : Int)` and `z^d = (z.natAbs^d : Int)`. -/
theorem int_pow_even_natAbs {d : Nat} (heven : d % 2 = 0) (z : Int) :
    z ^ d = ((z.natAbs ^ d : Nat) : Int) := by
  have h2k : d = 2 * (d / 2) := by omega
  rw [h2k, Int.pow_mul, Nat.pow_mul, Int.natCast_pow]
  congr 1
  rw [int_pow_two, Nat.pow_two, Int.natCast_mul]
  by_cases hz : z ≥ 0
  · have h1 : (z.natAbs : Int) = z := by omega
    rw [h1]
  · have h1 : (z.natAbs : Int) = -z := by omega
    rw [h1, Int.neg_mul_neg]

theorem int_pow_odd_neg {m : Nat} (hodd : m % 2 = 1) {a : Int} (ha : a < 0) :
    a ^ m = -((a.natAbs ^ m : Nat) : Int) := by
  have hm : (m - 1) + 1 = m := by omega
  have hev : (m - 1) % 2 = 0 := by omega
  rw [← hm, Int.pow_succ, Nat.pow_succ, int_pow_even_natAbs hev a, Int.natCast_mul]
  have ha_eq : a = -((a.natAbs : Nat) : Int) := by omega
  conv => lhs; arg 2; rw [ha_eq]
  rw [Int.mul_neg]

/-- Case 2 bound (`d` even, `a < 0`, `|a|^(d-1) ≤ 2 * b^(d-1)`): `|Atilde_k| ≤ b^(d^(k-1) - 1)` for all `k ≥ 1`. -/
theorem Atilde_le_bpow_case2 {d b : Nat} {a : Int}
    (hd : d ≥ 2) (heven : d % 2 = 0) (hb : b ≥ 1) (ha : a < 0)
    (hsmall : a.natAbs ^ (d - 1) ≤ 2 * b ^ (d - 1)) :
    ∀ k : Nat, k ≥ 1 → (Atilde d a b k).natAbs ≤ b ^ (d ^ (k - 1) - 1)
  | 0, hk => by omega
  | 1, _ => by simp [Atilde]
  | k + 2, _ => by
    have ih := Atilde_le_bpow_case2 hd heven hb ha hsmall (k + 1) (by omega)
    have hrec : Atilde d a b (k + 2) =
        a ^ (d - 1) * (Atilde d a b (k + 1)) ^ d + (b : Int) ^ (d ^ (k + 1) - 1) := rfl
    have hodd : (d - 1) % 2 = 1 := by omega
    rw [hrec, int_pow_odd_neg hodd ha, int_pow_even_natAbs heven]
    have hterm_le : a.natAbs ^ (d - 1) * (Atilde d a b (k + 1)).natAbs ^ d ≤ 2 * b ^ (d ^ (k + 1) - 1) := by
      have h1 : (Atilde d a b (k + 1)).natAbs ^ d ≤ (b ^ (d ^ k - 1)) ^ d :=
        Nat.pow_le_pow_left ih d
      have h2 := Nat.mul_le_mul hsmall h1
      have hd_ge : d ^ k ≥ 1 := Nat.pow_pos (by omega)
      have hexp : (d - 1) + (d ^ k - 1) * d = d ^ (k + 1) - 1 := by
        have hmul : (d ^ k - 1) * d = d ^ (k + 1) - d := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.pow_succ]
        have hdk1 : d ^ (k + 1) ≥ d := by
          calc d ^ (k + 1) = d ^ k * d := Nat.pow_succ _ _
            _ ≥ 1 * d := Nat.mul_le_mul_right d hd_ge
            _ = d := Nat.one_mul d
        omega
      have hrhs : 2 * b ^ (d - 1) * (b ^ (d ^ k - 1)) ^ d = 2 * b ^ (d ^ (k + 1) - 1) := by
        rw [← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, hexp]
      rwa [hrhs] at h2
    have hneg_eq : -((a.natAbs ^ (d - 1) : Nat) : Int) * (((Atilde d a b (k + 1)).natAbs ^ d : Nat) : Int) +
                   (b : Int) ^ (d ^ (k + 1) - 1) =
                   ((b ^ (d ^ (k + 1) - 1) : Nat) : Int) -
                   ((a.natAbs ^ (d - 1) * (Atilde d a b (k + 1)).natAbs ^ d : Nat) : Int) := by
      rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_pow]; omega
    rw [hneg_eq]
    have hk2 : k + 2 - 1 = k + 1 := by omega
    rw [hk2]
    by_cases hcmp : a.natAbs ^ (d - 1) * (Atilde d a b (k + 1)).natAbs ^ d ≤ b ^ (d ^ (k + 1) - 1)
    · have hsub_nat : ((b ^ (d ^ (k + 1) - 1) : Nat) : Int) -
                      ((a.natAbs ^ (d - 1) * (Atilde d a b (k + 1)).natAbs ^ d : Nat) : Int) =
                      ((b ^ (d ^ (k + 1) - 1) - a.natAbs ^ (d - 1) * (Atilde d a b (k + 1)).natAbs ^ d : Nat) : Int) := by omega
      rw [hsub_nat, Int.natAbs_natCast]; omega
    · have hsub_nat : ((b ^ (d ^ (k + 1) - 1) : Nat) : Int) -
                      ((a.natAbs ^ (d - 1) * (Atilde d a b (k + 1)).natAbs ^ d : Nat) : Int) =
                      -((a.natAbs ^ (d - 1) * (Atilde d a b (k + 1)).natAbs ^ d - b ^ (d ^ (k + 1) - 1) : Nat) : Int) := by omega
      rw [hsub_nat, Int.natAbs_neg, Int.natAbs_natCast]; omega

/-- Case 3 growth (`d` even, `a < 0`, `2 * b^(d-1) < |a|^(d-1)`):
    for all `k ≥ 2`, `Atilde_k < 0`, `(-Atilde_k) > b^(d^(k-1) - 1)`, and `(-Atilde_{k+1}) > (-Atilde_k)^d`! -/
theorem Atilde_neg_and_grow_case3 {d b : Nat} {a : Int}
    (hd : d ≥ 2) (heven : d % 2 = 0) (hb : b ≥ 1) (ha : a < 0)
    (hbig : 2 * b ^ (d - 1) < a.natAbs ^ (d - 1)) :
    (∀ k : Nat, k ≥ 2 → -(Atilde d a b k) > ((b ^ (d ^ (k - 1) - 1) : Nat) : Int)) ∧
    (∀ k : Nat, k ≥ 2 → -(Atilde d a b (k + 1)) > (-(Atilde d a b k)) ^ d) := by
  have hodd : (d - 1) % 2 = 1 := by omega
  have ha_ge3 : a.natAbs ^ (d - 1) ≥ 3 := by
    have : b ^ (d - 1) ≥ 1 := Nat.pow_pos hb
    omega
  have hgt_b : ∀ k : Nat, k ≥ 2 → -(Atilde d a b k) > ((b ^ (d ^ (k - 1) - 1) : Nat) : Int) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          -- `k = 2`: `-Atilde_2 = |a|^(d-1) - b^(d-1) > b^(d-1)`
          have h2 : Atilde d a b 2 = a ^ (d - 1) * (1 : Int) ^ d + (b : Int) ^ (d ^ 1 - 1) := rfl
          rw [h2, Int.one_pow, Int.mul_one, int_pow_odd_neg hodd ha, Nat.pow_one]
          rw [← Int.natCast_pow]
          omega
        | succ k'' =>
          have ih' := ih (by omega)
          change -(Atilde d a b (k'' + 2)) > ((b ^ (d ^ (k'' + 1) - 1) : Nat) : Int) at ih'
          have hrec : Atilde d a b (k'' + 3) =
              a ^ (d - 1) * (Atilde d a b (k'' + 2)) ^ d + (b : Int) ^ (d ^ (k'' + 2) - 1) := rfl
          rw [hrec, int_pow_odd_neg hodd ha, int_pow_even_natAbs heven]
          have hT_ge : (Atilde d a b (k'' + 2)).natAbs ≥ b ^ (d ^ (k'' + 1) - 1) := by omega
          have hTd : (Atilde d a b (k'' + 2)).natAbs ^ d ≥ (b ^ (d ^ (k'' + 1) - 1)) ^ d :=
            Nat.pow_le_pow_left hT_ge d
          have hprod : a.natAbs ^ (d - 1) * (Atilde d a b (k'' + 2)).natAbs ^ d >
                       2 * b ^ (d ^ (k'' + 2) - 1) := by
            have hTpos : (Atilde d a b (k'' + 2)).natAbs ^ d ≥ 1 := by
              have : b ^ (d ^ (k'' + 1) - 1) ≥ 1 := Nat.pow_pos hb
              exact Nat.pow_pos (by omega)
            have hstrict : (2 * b ^ (d - 1)) * (Atilde d a b (k'' + 2)).natAbs ^ d <
                           a.natAbs ^ (d - 1) * (Atilde d a b (k'' + 2)).natAbs ^ d :=
              Nat.mul_lt_mul_of_pos_right hbig hTpos
            have hge2 : (2 * b ^ (d - 1)) * (b ^ (d ^ (k'' + 1) - 1)) ^ d ≤
                        (2 * b ^ (d - 1)) * (Atilde d a b (k'' + 2)).natAbs ^ d :=
              Nat.mul_le_mul_left _ hTd
            have hd_ge : d ^ (k'' + 1) ≥ 1 := Nat.pow_pos (by omega)
            have hexp : (d - 1) + (d ^ (k'' + 1) - 1) * d = d ^ (k'' + 2) - 1 := by
              have hmul : (d ^ (k'' + 1) - 1) * d = d ^ (k'' + 2) - d := by
                rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_succ]
              have hdk1 : d ^ (k'' + 2) ≥ d := by
                calc d ^ (k'' + 2) = d ^ (k'' + 1) * d := Nat.pow_succ _ _
                  _ ≥ 1 * d := Nat.mul_le_mul_right d hd_ge
                  _ = d := Nat.one_mul d
              omega
            have hrhs : (2 * b ^ (d - 1)) * (b ^ (d ^ (k'' + 1) - 1)) ^ d =
                        2 * b ^ (d ^ (k'' + 2) - 1) := by
              rw [← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, hexp]
            omega
          have hneg_eq : -(-((a.natAbs ^ (d - 1) : Nat) : Int) *
                          (((Atilde d a b (k'' + 2)).natAbs ^ d : Nat) : Int) +
                          (b : Int) ^ (d ^ (k'' + 2) - 1)) =
                         ((a.natAbs ^ (d - 1) * (Atilde d a b (k'' + 2)).natAbs ^ d : Nat) : Int) -
                         ((b ^ (d ^ (k'' + 2) - 1) : Nat) : Int) := by
            rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_pow]; omega
          rw [hneg_eq]
          change ((a.natAbs ^ (d - 1) * (Atilde d a b (k'' + 2)).natAbs ^ d : Nat) : Int) -
                 ((b ^ (d ^ (k'' + 2) - 1) : Nat) : Int) >
                 ((b ^ (d ^ (k'' + 2) - 1) : Nat) : Int)
          omega
  refine ⟨hgt_b, fun k hk => ?_⟩
  cases k with
  | zero => omega
  | succ k' =>
    have hT := hgt_b (k' + 1) hk
    simp only [Nat.add_sub_cancel] at hT
    have hrec : Atilde d a b (k' + 2) =
        a ^ (d - 1) * (Atilde d a b (k' + 1)) ^ d + (b : Int) ^ (d ^ (k' + 1) - 1) := rfl
    rw [hrec, int_pow_odd_neg hodd ha, int_pow_even_natAbs heven, int_pow_even_natAbs heven]
    have hT_ge : (Atilde d a b (k' + 1)).natAbs ≥ b ^ (d ^ k' - 1) := by omega
    have hTd : (Atilde d a b (k' + 1)).natAbs ^ d ≥ (b ^ (d ^ k' - 1)) ^ d :=
      Nat.pow_le_pow_left hT_ge d
    have hTpos : (Atilde d a b (k' + 1)).natAbs ^ d ≥ 1 := by
      have : b ^ (d ^ k' - 1) ≥ 1 := Nat.pow_pos hb
      exact Nat.pow_pos (by omega)
    have hprod : a.natAbs ^ (d - 1) * (Atilde d a b (k' + 1)).natAbs ^ d >
                 2 * b ^ (d ^ (k' + 1) - 1) := by
      have hstrict := Nat.mul_lt_mul_of_pos_right hbig hTpos
      have hge2 := Nat.mul_le_mul_left (2 * b ^ (d - 1)) hTd
      have hd_ge : d ^ k' ≥ 1 := Nat.pow_pos (by omega)
      have hexp : (d - 1) + (d ^ k' - 1) * d = d ^ (k' + 1) - 1 := by
        have hmul : (d ^ k' - 1) * d = d ^ (k' + 1) - d := by
          rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_succ]
        have hdk1 : d ^ (k' + 1) ≥ d := by
          calc d ^ (k' + 1) = d ^ k' * d := Nat.pow_succ _ _
            _ ≥ 1 * d := Nat.mul_le_mul_right d hd_ge
            _ = d := Nat.one_mul d
        omega
      have hrhs : (2 * b ^ (d - 1)) * (b ^ (d ^ k' - 1)) ^ d = 2 * b ^ (d ^ (k' + 1) - 1) := by
        rw [← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, hexp]
      omega
    have h3T : a.natAbs ^ (d - 1) * (Atilde d a b (k' + 1)).natAbs ^ d ≥
               3 * (Atilde d a b (k' + 1)).natAbs ^ d :=
      Nat.mul_le_mul_right _ ha_ge3
    have hnatAbs_neg : (-(Atilde d a b (k' + 1))).natAbs = (Atilde d a b (k' + 1)).natAbs :=
      Int.natAbs_neg _
    rw [hnatAbs_neg]
    have hneg_eq : -(-((a.natAbs ^ (d - 1) : Nat) : Int) *
                    (((Atilde d a b (k' + 1)).natAbs ^ d : Nat) : Int) +
                    (b : Int) ^ (d ^ (k' + 1) - 1)) =
                   ((a.natAbs ^ (d - 1) * (Atilde d a b (k' + 1)).natAbs ^ d : Nat) : Int) -
                   ((b ^ (d ^ (k' + 1) - 1) : Nat) : Int) := by
      rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_pow]; omega
    rw [hneg_eq]
    omega

/-- Non-PCF parameters NEVER hit `Atilde_n = 0` (`n ≥ 1`). -/
theorem Atilde_ne_zero_of_nonPCF {d b : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hnonpcf : IsNonPCF d a b) :
    ∀ n : Nat, n ≥ 1 → Atilde d a b n ≠ 0 := by
  intro n hn
  by_cases hb2 : b ≥ 2
  · have ⟨_, hnb⟩ := Atilde_coprime_ab hd hb hcop n hn
    intro h0
    rw [h0] at hnb
    simp at hnb; omega
  · have hb1 : b = 1 := by omega
    subst hb1
    rcases hnonpcf with ⟨ha0, hcases⟩
    have ⟨hd2, hd4⟩ := hcases rfl
    by_cases h1 : a > 0 ∨ d % 2 = 1
    · have hpos := (Atilde_pos_and_grow_case1 hd (by omega) ha0 h1).1 n hn
      omega
    · have heven : d % 2 = 0 := by omega
      have haneg : a < 0 := by omega
      have hbig : 2 * 1 ^ (d - 1) < a.natAbs ^ (d - 1) := by
        simp only [Nat.one_pow, Nat.mul_one]
        by_cases hdeq2 : d = 2
        · subst hdeq2
          have ⟨hne1, hne2⟩ := hd2 rfl
          have : a.natAbs ≥ 3 := by omega
          simp; omega
        · have hd4ge : d ≥ 4 := by omega
          have hne1 := hd4 ⟨hd4ge, heven⟩
          have ha2 : a.natAbs ≥ 2 := by omega
          have hpow : a.natAbs ^ (d - 1) ≥ 2 ^ 3 :=
            Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ d - 1))
                         (Nat.pow_le_pow_left ha2 (d - 1))
          omega
      cases n with
      | zero => omega
      | succ k =>
        cases k with
        | zero => simp [Atilde]
        | succ k' =>
          have hgt := (Atilde_neg_and_grow_case3 hd heven (by omega) haneg hbig).1 (k' + 2) (by omega)
          simp only [Nat.one_pow, Int.natCast_one] at hgt
          change Atilde d a 1 (k' + 2) ≠ 0; omega

/-- **Proposition 3.3 (Complete 6-Line Classification of Rational PCF Parameters):**
    Over any `[RealLogField R]`, `f_c(z) = z^d + c` (`c = a/b`, `gcd(|a|, b) = 1`, `b ≥ 1`, `d ≥ 2`)
    is PCF (has a colliding critical orbit `orbitR d c i = orbitR d c j` with `i < j`)
    IFF `¬ IsNonPCF d a b`! -/
theorem pcf_classification {R : Type} [RealLogField R] {d b : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1) :
    (∃ i j : Nat, i < j ∧ orbitR d (ofIntR (R := R) a / ofNatR b) i =
                          orbitR d (ofIntR (R := R) a / ofNatR b) j) ↔
    ¬ IsNonPCF d a b := by
  let c : R := ofIntR a / ofNatR b
  constructor
  · -- Forward: if `IsNonPCF`, prove no `i < j` can have `orbitR d c i = orbitR d c j`!
    rintro ⟨i, j, hij, heq⟩ hnonpcf
    have hAt_ne := Atilde_ne_zero_of_nonPCF hd hb hcop hnonpcf
    have hb_pos : (0 : R) < ofNatR b := ofNatR_pos hb
    -- First, if `i = 0`, then `orbitR d c j = 0`, contradicting `Atilde_j ≠ 0` and `a ≠ 0`!
    cases i with
    | zero =>
      have hj1 : j ≥ 1 := by omega
      rw [orbitR, orbitR_eq_Atilde hd hb j hj1] at heq
      have hnum0 : ofIntR (R := R) a * ofIntR (Atilde d a b j) = 0 := by
        have h1 := congrArg (fun t => t * ofNatR (R := R) (b ^ (d ^ (j - 1)))) heq.symm
        rw [div_mul_cancel' (ne_of_gt (ofNatR_pos (Nat.pow_pos hb))), zero_mul'] at h1
        exact h1
      rw [← ofIntR_mul] at hnum0
      have hprod_ne : a * Atilde d a b j ≠ 0 := Int.mul_ne_zero hnonpcf.1 (hAt_ne j hj1)
      have hsq := sq_pos_of_ne_zero (a := ofIntR (R := R) (a * Atilde d a b j)) (by
        intro hz
        have hcross : (Q.ofInt (a * Atilde d a b j)).num * 1 = (0 : Q).num * 1 := by
          have hle1 : Q.ofInt (a * Atilde d a b j) ≤ 0 :=
            RealLogField.ofQ_le_iff (R := R).mp (by rw [RealLogField.ofQ_zero]; exact hz ▸ RealLogField.le_refl _)
          have hle2 : (0 : Q) ≤ Q.ofInt (a * Atilde d a b j) :=
            RealLogField.ofQ_le_iff (R := R).mp (by rw [RealLogField.ofQ_zero]; exact hz ▸ RealLogField.le_refl _)
          have : (a * Atilde d a b j) * 1 ≤ 0 * 1 := hle1
          have : 0 * 1 ≤ (a * Atilde d a b j) * 1 := hle2
          omega
        simp [Q.ofInt] at hcross; exact hprod_ne hcross)
      rw [hnum0, zero_mul'] at hsq
      exact ne_of_gt hsq rfl
    | succ i' =>
      -- Both `i = i'+1 ≥ 1` and `j ≥ 2`!
      rw [orbitR_eq_Atilde hd hb (i' + 1) (by omega), orbitR_eq_Atilde hd hb j (by omega)] at heq
      by_cases hb2 : b ≥ 2
      · -- Different denominators `b^(d^i') < b^(d^(j-1))`, impossible since reduced!
        have hmul : ofIntR (R := R) (a * Atilde d a b (i' + 1) * (b : Int) ^ (d ^ (j - 1))) =
                    ofIntR (a * Atilde d a b j * (b : Int) ^ (d ^ i')) := by
          have h1 := congrArg (fun t => t * (ofNatR (R := R) (b ^ (d ^ i')) *
                                             ofNatR (b ^ (d ^ (j - 1))))) heq
          have e1 : (ofIntR (R := R) a * ofIntR (Atilde d a b (i' + 1))) / ofNatR (b ^ (d ^ i')) *
                    (ofNatR (b ^ (d ^ i')) * ofNatR (b ^ (d ^ (j - 1)))) =
                    ofIntR a * ofIntR (Atilde d a b (i' + 1)) * ofNatR (b ^ (d ^ (j - 1))) := by
            rw [← RealLogField.mul_assoc, div_mul_cancel' (ne_of_gt (ofNatR_pos (Nat.pow_pos hb)))]
          have e2 : (ofIntR (R := R) a * ofIntR (Atilde d a b j)) / ofNatR (b ^ (d ^ (j - 1))) *
                    (ofNatR (b ^ (d ^ i')) * ofNatR (b ^ (d ^ (j - 1)))) =
                    ofIntR a * ofIntR (Atilde d a b j) * ofNatR (b ^ (d ^ i')) := by
            rw [RealLogField.mul_comm (ofNatR (b ^ (d ^ i'))), ← RealLogField.mul_assoc,
                div_mul_cancel' (ne_of_gt (ofNatR_pos (Nat.pow_pos hb)))]
          simp only [Nat.add_sub_cancel] at h1
          rw [e1, e2] at h1
          simp only [ofIntR_mul, ofIntR_pow, ofIntR_natCast, ← ofNatR_pow]
          exact h1
        have hint : a * Atilde d a b (i' + 1) * (b : Int) ^ (d ^ (j - 1)) =
                    a * Atilde d a b j * (b : Int) ^ (d ^ i') := by
          have hle1 : Q.ofInt (a * Atilde d a b (i' + 1) * (b : Int) ^ (d ^ (j - 1))) ≤
                      Q.ofInt (a * Atilde d a b j * (b : Int) ^ (d ^ i')) :=
            RealLogField.ofQ_le_iff (R := R).mp (by
              change ofIntR (R := R) _ ≤ ofIntR _; rw [hmul]; exact RealLogField.le_refl _)
          have hle2 : Q.ofInt (a * Atilde d a b j * (b : Int) ^ (d ^ i')) ≤
                      Q.ofInt (a * Atilde d a b (i' + 1) * (b : Int) ^ (d ^ (j - 1))) :=
            RealLogField.ofQ_le_iff (R := R).mp (by
              change ofIntR (R := R) _ ≤ ofIntR _; rw [hmul]; exact RealLogField.le_refl _)
          have : a * Atilde d a b (i' + 1) * (b : Int) ^ (d ^ (j - 1)) * 1 ≤
                 a * Atilde d a b j * (b : Int) ^ (d ^ i') * 1 := hle1
          have : a * Atilde d a b j * (b : Int) ^ (d ^ i') * 1 ≤
                 a * Atilde d a b (i' + 1) * (b : Int) ^ (d ^ (j - 1)) * 1 := hle2
          omega
        -- Take `p = minFac b`; `v_p(LHS) = d^(j-1)*v_p(b) > d^i'*v_p(b) = v_p(RHS)` since `p ∤ a*Atilde`!
        let p := minFac b
        have hp : IsPrime p := minFac_isPrime hb2
        have hpb : p ∣ b := minFac_dvd hb2
        have hvp_b : padicVal b p ≥ 1 := padicVal_pos_of_dvd hb hp.1 hpb
        have hpa : ¬ (p ∣ a.natAbs) := fun h => by
          have hpg : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd h hpb
          rw [hcop] at hpg; have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
        have ⟨_, hcop_i⟩ := Atilde_coprime_ab hd hb hcop (i' + 1) (by omega)
        have ⟨_, hcop_j⟩ := Atilde_coprime_ab hd hb hcop j (by omega)
        have hpAi : ¬ (p ∣ (Atilde d a b (i' + 1)).natAbs) := fun h => by
          have hpg := Nat.dvd_gcd h hpb; rw [hcop_i] at hpg
          have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
        have hpAj : ¬ (p ∣ (Atilde d a b j).natAbs) := fun h => by
          have hpg := Nat.dvd_gcd h hpb; rw [hcop_j] at hpg
          have := Nat.le_of_dvd Nat.zero_lt_one hpg; have := hp.1; omega
        have hnat := congrArg Int.natAbs hint
        simp only [int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at hnat
        have hval := congrArg (fun x => padicVal x p) hnat
        have hpa_pos : a.natAbs > 0 := Int.natAbs_pos.mpr hnonpcf.1
        have hAi_pos : (Atilde d a b (i' + 1)).natAbs > 0 := Int.natAbs_pos.mpr (hAt_ne (i' + 1) (by omega))
        have hAj_pos : (Atilde d a b j).natAbs > 0 := Int.natAbs_pos.mpr (hAt_ne j (by omega))
        rw [padicVal_mul (Nat.mul_pos hpa_pos hAi_pos) (Nat.pow_pos hb) hp,
            padicVal_mul hpa_pos hAi_pos hp,
            padicVal_mul (Nat.mul_pos hpa_pos hAj_pos) (Nat.pow_pos hb) hp,
            padicVal_mul hpa_pos hAj_pos hp,
            padicVal_eq_zero_of_not_dvd hpa, padicVal_eq_zero_of_not_dvd hpAi,
            padicVal_eq_zero_of_not_dvd hpAj, padicVal_pow hb hp, padicVal_pow hb hp] at hval
        have hlt_exp : d ^ i' < d ^ (j - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        have hlt_mul : d ^ i' * padicVal b p < d ^ (j - 1) * padicVal b p :=
          Nat.mul_lt_mul_of_pos_right hlt_exp hvp_b
        omega
      · -- `b = 1`: strictly growing `|Atilde_k|` in both Case 1 and Case 3!
        have hb1 : b = 1 := by omega
        subst hb1
        simp only [Nat.one_pow, ofNatR_one, RealLogField.div_eq_mul_inv] at heq
        have h1inv : RealLogField.inv (1 : R) = 1 := by
          have := RealLogField.mul_inv_cancel (1 : R) (ne_of_gt RealLogField.zero_lt_one)
          rwa [RealLogField.one_mul] at this
        rw [h1inv, mul_one', mul_one', ← ofIntR_mul, ← ofIntR_mul] at heq
        have hint : a * Atilde d a 1 (i' + 1) = a * Atilde d a 1 j := by
          have hle1 : Q.ofInt (a * Atilde d a 1 (i' + 1)) ≤ Q.ofInt (a * Atilde d a 1 j) :=
            RealLogField.ofQ_le_iff (R := R).mp (by
              change ofIntR (R := R) _ ≤ ofIntR _; rw [heq]; exact RealLogField.le_refl _)
          have hle2 : Q.ofInt (a * Atilde d a 1 j) ≤ Q.ofInt (a * Atilde d a 1 (i' + 1)) :=
            RealLogField.ofQ_le_iff (R := R).mp (by
              change ofIntR (R := R) _ ≤ ofIntR _; rw [heq]; exact RealLogField.le_refl _)
          have : a * Atilde d a 1 (i' + 1) * 1 ≤ a * Atilde d a 1 j * 1 := hle1
          have : a * Atilde d a 1 j * 1 ≤ a * Atilde d a 1 (i' + 1) * 1 := hle2
          omega
        have hAeq : Atilde d a 1 (i' + 1) = Atilde d a 1 j :=
          Int.eq_of_mul_eq_mul_left hnonpcf.1 hint
        by_cases h1 : a > 0 ∨ d % 2 = 1
        · have ⟨hpos, hgrow⟩ := Atilde_pos_and_grow_case1 (b := 1) hd (by omega) hnonpcf.1 h1
          have hstrict : ∀ s t : Nat, 1 ≤ s → s < t → Atilde d a 1 s < Atilde d a 1 t := by
            intro s t hs hst
            induction t with
            | zero => omega
            | succ t' ih =>
              have hstep : Atilde d a 1 t' < Atilde d a 1 (t' + 1) := by
                have ht1 : t' ≥ 1 := by omega
                have hgt := hgrow t' ht1
                have hge1 := hpos t' ht1
                have hpow_ge : (Atilde d a 1 t') ^ d ≥ Atilde d a 1 t' := by
                  have hd1 : (d - 1) + 1 = d := by omega
                  have h1' : (Atilde d a 1 t') ^ d = (Atilde d a 1 t') ^ (d - 1) * Atilde d a 1 t' := by
                    conv => lhs; arg 2; rw [← hd1]
                    exact Int.pow_succ _ _
                  rw [h1']
                  have hp1 : (Atilde d a 1 t') ^ (d - 1) ≥ 1 := by
                    have aux : ∀ (x : Int), x ≥ 1 → ∀ m : Nat, x ^ m ≥ 1 := by
                      intro x hx m; induction m with
                      | zero => simp
                      | succ m ih' => rw [Int.pow_succ]; have := Int.mul_le_mul_of_nonneg_right ih' (by omega : (0 : Int) ≤ x); omega
                    exact aux _ hge1 (d - 1)
                  have := Int.mul_le_mul_of_nonneg_right hp1 (by omega : (0 : Int) ≤ Atilde d a 1 t')
                  omega
                omega
              by_cases hst' : s = t'
              · rw [hst']; exact hstep
              · exact Int.lt_trans (ih (by omega)) hstep
          have := hstrict (i' + 1) j (by omega) hij; omega
        · have heven : d % 2 = 0 := by omega
          have ha0 : a ≠ 0 := hnonpcf.1
          have haneg : a < 0 := by omega
          have ⟨hd2, hd4⟩ := hnonpcf.2 rfl
          have hbig : 2 * 1 ^ (d - 1) < a.natAbs ^ (d - 1) := by
            simp only [Nat.one_pow, Nat.mul_one]
            by_cases hdeq2 : d = 2
            · subst hdeq2
              have ⟨hne1, hne2⟩ := hd2 rfl
              have : a.natAbs ≥ 3 := by omega
              simp; omega
            · have hd4ge : d ≥ 4 := by omega
              have hne1 := hd4 ⟨hd4ge, heven⟩
              have ha2 : a.natAbs ≥ 2 := by omega
              have hpow : a.natAbs ^ (d - 1) ≥ 2 ^ 3 :=
                Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ d - 1))
                             (Nat.pow_le_pow_left ha2 (d - 1))
              omega
          have ⟨hgt, hgrow⟩ := Atilde_neg_and_grow_case3 hd heven (by omega) haneg hbig
          cases i' with
          | zero =>
            -- `i = 1`: `Atilde 1 = 1`, while `j ≥ 2` has `Atilde j < -1`!
            have hjgt := hgt j (by omega); simp only [Nat.one_pow, Int.natCast_one] at hjgt
            simp [Atilde] at hAeq; omega
          | succ i'' =>
            have hstrict : ∀ s t : Nat, 2 ≤ s → s < t → -(Atilde d a 1 s) < -(Atilde d a 1 t) := by
              intro s t hs hst
              induction t with
              | zero => omega
              | succ t' ih =>
                have hstep : -(Atilde d a 1 t') < -(Atilde d a 1 (t' + 1)) := by
                  have ht2 : t' ≥ 2 := by omega
                  have hgt' := hgrow t' ht2
                  have hge2 := hgt t' ht2; simp only [Nat.one_pow, Int.natCast_one] at hge2
                  have hpow_ge : (-(Atilde d a 1 t')) ^ d ≥ -(Atilde d a 1 t') := by
                    have hd1 : (d - 1) + 1 = d := by omega
                    have h1' : (-(Atilde d a 1 t')) ^ d = (-(Atilde d a 1 t')) ^ (d - 1) * (-(Atilde d a 1 t')) := by
                      conv => lhs; arg 2; rw [← hd1]
                      exact Int.pow_succ _ _
                    rw [h1']
                    have hp1 : (-(Atilde d a 1 t')) ^ (d - 1) ≥ 1 := by
                      have aux : ∀ (x : Int), x ≥ 1 → ∀ m : Nat, x ^ m ≥ 1 := by
                        intro x hx m; induction m with
                        | zero => simp
                        | succ m ih' => rw [Int.pow_succ]; have := Int.mul_le_mul_of_nonneg_right ih' (by omega : (0 : Int) ≤ x); omega
                      exact aux _ (by omega) (d - 1)
                    have := Int.mul_le_mul_of_nonneg_right hp1 (by omega : (0 : Int) ≤ -(Atilde d a 1 t'))
                    omega
                  omega
                by_cases hst' : s = t'
                · rw [hst']; exact hstep
                · exact Int.lt_trans (ih (by omega)) hstep
            have := hstrict (i'' + 2) j (by omega) (by omega)
            change Atilde d a 1 (i'' + 2) = Atilde d a 1 j at hAeq
            omega
  · -- Backward: if `¬ IsNonPCF`, exhibit explicit collision `(i, j)`!
    intro hpcf
    by_cases ha0 : a = 0
    · refine ⟨0, 1, by omega, ?_⟩
      have hpow0 : powR (0 : R) d = 0 := by
        cases d with | zero => omega | succ k => rw [powR, mul_zero']
      have hc0 : ofIntR (R := R) a / ofNatR b = 0 := by
        rw [ha0, ofIntR_zero, RealLogField.div_eq_mul_inv, zero_mul']
      simp [orbitR, hpow0, hc0, RealLogField.zero_add]
    · have hb1 : b = 1 := by
        by_cases h : b = 1
        · exact h
        · exfalso; exact hpcf ⟨ha0, fun hb' => absurd hb' h⟩
      subst hb1
      have hc_eq : ofIntR (R := R) a / ofNatR 1 = ofIntR a := by
        rw [ofNatR_one, RealLogField.div_eq_mul_inv]
        have h1inv : RealLogField.inv (1 : R) = 1 := by
          have := RealLogField.mul_inv_cancel (1 : R) (ne_of_gt RealLogField.zero_lt_one)
          rwa [RealLogField.one_mul] at this
        rw [h1inv, mul_one']
      have hpow0 : powR (0 : R) d = 0 := by
        cases d with | zero => omega | succ k => rw [powR, mul_zero']
      have hcases : (d = 2 ∧ (a = -1 ∨ a = -2)) ∨ (d ≥ 4 ∧ d % 2 = 0 ∧ a = -1) := by
        by_cases h : (d = 2 ∧ (a = -1 ∨ a = -2)) ∨ (d ≥ 4 ∧ d % 2 = 0 ∧ a = -1)
        · exact h
        · exfalso
          apply hpcf
          refine ⟨ha0, fun _ => ⟨fun hd2 => ⟨fun h1 => h (Or.inl ⟨hd2, Or.inl h1⟩),
                                             fun h2 => h (Or.inl ⟨hd2, Or.inr h2⟩)⟩,
                               fun ⟨hd4, hev⟩ h3 => h (Or.inr ⟨hd4, hev, h3⟩)⟩⟩
      rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨hd4, heven, rfl⟩
      · -- `d = 2, c = -1`: `x_0 = 0, x_1 = -1, x_2 = (-1)^2 + (-1) = 0`!
        refine ⟨0, 2, by omega, ?_⟩
        rw [hc_eq]
        simp only [orbitR, powR, ofIntR_neg, ofIntR_one, RealLogField.one_mul, zero_mul',
                   RealLogField.zero_add, neg_mul_neg', mul_one', RealLogField.add_neg_cancel]
      · -- `d = 2, c = -2`: `x_0 = 0, x_1 = -2, x_2 = 2, x_3 = 2`!
        refine ⟨2, 3, by omega, ?_⟩
        rw [hc_eq]
        have h2 : ofIntR (R := R) (-2) = -(ofNatR 2) := ofIntR_neg 2
        have h2sq : ofNatR (R := R) 2 * ofNatR 2 + -(ofNatR 2) = ofNatR 2 := by
          have h4 : ofNatR (R := R) 2 * ofNatR 2 = ofNatR 2 + ofNatR 2 := by
            rw [← ofNatR_mul, ← ofNatR_add]
          rw [h4, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
        simp only [orbitR, powR, h2, RealLogField.one_mul, zero_mul', RealLogField.zero_add,
                   neg_mul_neg', h2sq]
      · -- `d ≥ 4` even, `c = -1`: `x_0 = 0, x_1 = -1, x_2 = (-1)^d + (-1) = 0`!
        refine ⟨0, 2, by omega, ?_⟩
        rw [hc_eq]
        have hpow_neg1 : powR (-(1 : R)) d = 1 := by
          have h1 : powR (ofIntR (R := R) (-1)) d = ofIntR ((-1 : Int) ^ d) := (ofIntR_pow (-1) d).symm
          rw [ofIntR_neg, ofIntR_one] at h1
          rw [h1, int_pow_even_natAbs heven]; simp [ofIntR_one]
        simp only [orbitR, hpow0, RealLogField.zero_add, ofIntR_neg, ofIntR_one, hpow_neg1,
                   RealLogField.add_neg_cancel]

/-- Critical-orbit max term `M_n = max(|Atilde_n|, |a^(d-1) * Atilde_{n-1}^d|, b^(d^(n-1) - 1))`. -/
def M_crit (d : Nat) (a : Int) (b n : Nat) : Nat :=
  max (Atilde d a b n).natAbs
    (max (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs (b ^ (d ^ (n - 1) - 1)))

def H_crit {R : Type} [RealLogField R] (d : Nat) (a : Int) (b n : Nat) : R :=
  RealLogField.log (ofNatR (M_crit d a b n))

theorem M_crit_pos {d b n : Nat} {a : Int} (hb : b ≥ 1) : M_crit d a b n > 0 := by
  unfold M_crit
  have : b ^ (d ^ (n - 1) - 1) > 0 := Nat.pow_pos hb
  omega

/-- Helper: iterated `x_{k+1} ≥ x_k^d` gives `x_n ≥ x_m^(d^(n-m))`. -/
private theorem nat_iter_pow_ge {f : Nat → Nat} {d : Nat}
    (hstep : ∀ k : Nat, k ≥ 2 → f k ^ d ≤ f (k + 1)) :
    ∀ m n : Nat, 2 ≤ m → m ≤ n → f m ^ (d ^ (n - m)) ≤ f n := by
  intro m n hm hmn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; simp
    · have ih' := ih (by omega)
      have hpow : f m ^ (d ^ (k + 1 - m)) = (f m ^ (d ^ (k - m))) ^ d := by
        rw [← Nat.pow_mul, ← Nat.pow_succ, Nat.sub_add_comm (by omega : m ≤ k)]
      rw [hpow]
      exact Nat.le_trans (Nat.pow_le_pow_left ih' d) (hstep k (by omega))

/-- **Lemma 3.4 (Exact `K = 1` Universal Growth Lemma — Pure `Nat` Form!):**
    For EVERY `d ≥ 2`, EVERY non-PCF `(d, a, b)`, and EVERY `1 ≤ m < n`:
    `|Atilde_m|^(d^(n-m)) ≤ M_crit d a b n`! -/
theorem universal_K1_nat_bound {d b m n : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hnonpcf : IsNonPCF d a b) (hm1 : 1 ≤ m) (hmn : m < n) :
    (Atilde d a b m).natAbs ^ (d ^ (n - m)) ≤ M_crit d a b n := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    simp only [Atilde, Int.natAbs_one, Nat.one_pow]
    exact M_crit_pos hb
  · have hm2 : 2 ≤ m := by omega
    by_cases hcase1 : a > 0 ∨ d % 2 = 1
    · -- Case 1: `a > 0 ∨ d` odd
      have ⟨hpos, hgrow⟩ := Atilde_pos_and_grow_case1 hd hb hnonpcf.1 hcase1
      have hstep : ∀ k : Nat, k ≥ 2 → (Atilde d a b k).natAbs ^ d ≤ (Atilde d a b (k + 1)).natAbs := by
        intro k hk
        have hgt := hgrow k (by omega)
        have h1 := hpos k (by omega)
        have h2 := hpos (k + 1) (by omega)
        have hcast : ((Atilde d a b k).natAbs ^ d : Nat) = ((Atilde d a b k) ^ d).natAbs :=
          (int_natAbs_pow _ d).symm
        have hp_nn : (Atilde d a b k) ^ d ≥ 0 := by
          have aux : ∀ (x : Int), x ≥ 0 → ∀ t : Nat, x ^ t ≥ 0 := by
            intro x hx t; induction t with
            | zero => simp
            | succ t ih' => rw [Int.pow_succ]; exact Int.mul_nonneg ih' hx
          exact aux _ (by omega) d
        omega
      exact Nat.le_trans (nat_iter_pow_ge hstep m n hm2 (by omega)) (Nat.le_max_left _ _)
    · have heven : d % 2 = 0 := by omega
      have ha0 : a ≠ 0 := hnonpcf.1
      have haneg : a < 0 := by omega
      by_cases hsmall : a.natAbs ^ (d - 1) ≤ 2 * b ^ (d - 1)
      · -- Case 2: `d` even, `a < 0`, `|a|^(d-1) ≤ 2 * b^(d-1)`
        have hle := Atilde_le_bpow_case2 hd heven hb haneg hsmall m (by omega)
        have hpow := Nat.pow_le_pow_left hle (d ^ (n - m))
        rw [← Nat.pow_mul] at hpow
        have hexp : (d ^ (m - 1) - 1) * d ^ (n - m) ≤ d ^ (n - 1) - 1 := by
          have h1 : (d ^ (m - 1) - 1) * d ^ (n - m) = d ^ (m - 1) * d ^ (n - m) - d ^ (n - m) := by
            rw [Nat.sub_mul, Nat.one_mul]
          have h2 : d ^ (m - 1) * d ^ (n - m) = d ^ (n - 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          have h3 : d ^ (n - m) ≥ 1 := Nat.pow_pos (by omega)
          omega
        have hbpow_le : b ^ ((d ^ (m - 1) - 1) * d ^ (n - m)) ≤ b ^ (d ^ (n - 1) - 1) :=
          Nat.pow_le_pow_right hb hexp
        exact Nat.le_trans hpow (Nat.le_trans hbpow_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      · -- Case 3: `d` even, `a < 0`, `2 * b^(d-1) < |a|^(d-1)`
        have hbig : 2 * b ^ (d - 1) < a.natAbs ^ (d - 1) := by omega
        have ⟨hgt, hgrow⟩ := Atilde_neg_and_grow_case3 hd heven hb haneg hbig
        have hstep : ∀ k : Nat, k ≥ 2 → (Atilde d a b k).natAbs ^ d ≤ (Atilde d a b (k + 1)).natAbs := by
          intro k hk
          have h1 := hgrow k hk
          have h2 := hgt k hk
          have h3 := hgt (k + 1) (by omega)
          have hcast : (-(Atilde d a b k)) ^ d = (((Atilde d a b k).natAbs ^ d : Nat) : Int) := by
            rw [int_pow_even_natAbs heven, Int.natAbs_neg]
          rw [hcast] at h1
          omega
        exact Nat.le_trans (nat_iter_pow_ge hstep m n hm2 (by omega)) (Nat.le_max_left _ _)

/-- **Lemma 3.4 (Logarithmic `K = 1` Universal Growth & Old-Part Bound over `[RealLogField R]`):**
    1. `log |Atilde_m| ≤ (d^(m-1) / d^(n-1)) * H_n` for all `1 ≤ m < n`.
    2. `log U_n ≤ (sDiv d n / d^(n-1)) * H_n` for all `n ≥ 2`. -/
theorem universal_K1_growth_bound {R : Type} [RealLogField R] {d b n : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hcop : Nat.gcd a.natAbs b = 1)
    (hnonpcf : IsNonPCF d a b) (hn : n ≥ 2) :
    (∀ m : Nat, 1 ≤ m → m < n →
      RealLogField.log (ofNatR (R := R) (Atilde d a b m).natAbs) ≤
        (ofNatR (d ^ (m - 1)) / ofNatR (d ^ (n - 1))) * H_crit d a b n) ∧
    (RealLogField.log (ofNatR (R := R) (oldPart d a b n)) ≤
      (ofNatR (sDiv d n) / ofNatR (d ^ (n - 1))) * H_crit d a b n) := by
  have hAt_ne := Atilde_ne_zero_of_nonPCF hd hb hcop hnonpcf
  have hsingle : ∀ m : Nat, 1 ≤ m → m < n →
      RealLogField.log (ofNatR (R := R) (Atilde d a b m).natAbs) ≤
        (ofNatR (d ^ (m - 1)) / ofNatR (d ^ (n - 1))) * H_crit d a b n := by
    intro m hm1 hmn
    have hnat := universal_K1_nat_bound hd hb hnonpcf hm1 hmn
    have hAtm_pos : (Atilde d a b m).natAbs > 0 := Int.natAbs_pos.mpr (hAt_ne m hm1)
    have hlog := log_le_of_nat_le (R := R) (Nat.pow_pos hAtm_pos) hnat
    rw [log_ofNatR_pow hAtm_pos] at hlog
    have hdm_pos : (0 : R) < ofNatR (d ^ (n - m)) := ofNatR_pos (Nat.pow_pos (by omega))
    have hdn_pos : (0 : R) < ofNatR (d ^ (n - 1)) := ofNatR_pos (Nat.pow_pos (by omega))
    have hdiv := le_div_of_mul_le' hdm_pos (by rw [RealLogField.mul_comm]; exact hlog)
    have hratio : H_crit (R := R) d a b n / ofNatR (d ^ (n - m)) =
                  (ofNatR (d ^ (m - 1)) / ofNatR (d ^ (n - 1))) * H_crit d a b n := by
      have hexp : d ^ (m - 1) * d ^ (n - m) = d ^ (n - 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hmul : (H_crit (R := R) d a b n / ofNatR (d ^ (n - m))) * ofNatR (d ^ (n - 1)) =
                  ofNatR (d ^ (m - 1)) * H_crit d a b n := by
        rw [← hexp, ofNatR_mul]
        have e : (H_crit (R := R) d a b n / ofNatR (d ^ (n - m))) *
                 (ofNatR (d ^ (m - 1)) * ofNatR (d ^ (n - m))) =
                 ofNatR (d ^ (m - 1)) * ((H_crit d a b n / ofNatR (d ^ (n - m))) * ofNatR (d ^ (n - m))) := by ac_rfl
        rw [e, div_mul_cancel' (ne_of_gt hdm_pos)]
      have hd1 := congrArg (fun t => t / ofNatR (R := R) (d ^ (n - 1))) hmul
      rw [mul_div_cancel' (ne_of_gt hdn_pos)] at hd1
      rw [hd1, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
    change RealLogField.log (ofNatR (R := R) (Atilde d a b m).natAbs) ≤
           H_crit d a b n / ofNatR (d ^ (n - m)) at hdiv
    rwa [hratio] at hdiv
  refine ⟨hsingle, ?_⟩
  have hdvd := oldPart_dvd_prod_divisors hd hb hcop hn hAt_ne
  let L := (primeDivisors n).filter (fun q => decide (n / q ≥ 2))
  have hprod_pos : listProd (L.map (fun q => (Atilde d a b (n / q)).natAbs)) > 0 := by
    apply listProd_pos
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have hq2 : n / q ≥ 2 := of_decide_eq_true (List.mem_filter.mp hq).2
    exact Int.natAbs_pos.mpr (hAt_ne (n / q) (by omega))
  have hlogU : RealLogField.log (ofNatR (R := R) (oldPart d a b n)) ≤
               RealLogField.log (ofNatR (listProd (L.map (fun q => (Atilde d a b (n / q)).natAbs)))) :=
    log_le_of_dvd (oldPart_pos (hAt_ne n (by omega))) hprod_pos hdvd
  rw [log_listProd _ (fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have hq2 : n / q ≥ 2 := of_decide_eq_true (List.mem_filter.mp hq).2
        exact Int.natAbs_pos.mpr (hAt_ne (n / q) (by omega))),
      sumMapR_map] at hlogU
  have hsum_le : sumMapR (fun q => RealLogField.log (ofNatR (R := R) (Atilde d a b (n / q)).natAbs)) L ≤
                 sumMapR (fun q => (ofNatR (d ^ (n / q - 1)) / ofNatR (d ^ (n - 1))) * H_crit d a b n) L := by
    apply sumMapR_le_sumMapR L
    intro q hq
    have hq_mem := List.mem_filter.mp hq
    have ⟨hqP, _⟩ := (mem_primeDivisors_iff (by omega)).mp hq_mem.1
    have hq2 : n / q ≥ 2 := of_decide_eq_true hq_mem.2
    have hq_lt : n / q < n := Nat.div_lt_self (by omega) hqP.1
    exact hsingle (n / q) (by omega) hq_lt
  have hfactor : sumMapR (fun q => (ofNatR (R := R) (d ^ (n / q - 1)) / ofNatR (d ^ (n - 1))) * H_crit d a b n) L =
                 (ofNatR (sDiv d n) / ofNatR (d ^ (n - 1))) * H_crit d a b n := by
    have hre : sumMapR (fun q => (ofNatR (R := R) (d ^ (n / q - 1)) / ofNatR (d ^ (n - 1))) * H_crit d a b n) L =
               sumMapR (fun q => (H_crit d a b n / ofNatR (d ^ (n - 1))) * ofNatR (d ^ (n / q - 1))) L := by
      apply sumMapR_congr L
      intro q _
      rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
    rw [hre, sumMapR_mul_left]
    have hs : sumMapR (fun q => ofNatR (R := R) (d ^ (n / q - 1))) L = ofNatR (sDiv d n) := by
      unfold sDiv; rw [ofNatR_listSum, sumMapR_map]
    rw [hs, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
  rw [hfactor] at hsum_le
  exact RealLogField.le_trans hlogU hsum_le

-- ============================================================================
-- PART 5: EXHAUSTIVE HEIGHT LOWER BOUNDS & REGIME-2 EXCLUSION
-- ============================================================================

/-- Subcase B2 pure-`Nat` growth induction (`|a| ≥ 3 * b`):
    `(|a| - b)^(d^(k-1)) + b^(d^(k-1)) ≤ |a * Atilde_k|` for all `k ≥ 1`! -/
theorem subcase_B2_nat_growth {d b : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hB2 : a.natAbs ≥ 3 * b) :
    ∀ k : Nat, k ≥ 1 → (a.natAbs - b) ^ (d ^ (k - 1)) + b ^ (d ^ (k - 1)) ≤
                        a.natAbs * (Atilde d a b k).natAbs
  | 0, hk => by omega
  | 1, _ => by simp [Atilde]; omega
  | k + 2, _ => by
    have ih := subcase_B2_nat_growth hd hb hB2 (k + 1) (by omega)
    have hrec : Atilde d a b (k + 2) =
        a ^ (d - 1) * (Atilde d a b (k + 1)) ^ d + (b : Int) ^ (d ^ (k + 1) - 1) := rfl
    -- Multiply by `a`: `a * Atilde_{k+2} = (a * Atilde_{k+1})^d + a * b^(d^(k+1) - 1)`.
    have ha_mul : a * Atilde d a b (k + 2) =
        (a * Atilde d a b (k + 1)) ^ d + a * (b : Int) ^ (d ^ (k + 1) - 1) := by
      rw [hrec, Int.mul_add, ← Int.mul_assoc, Int.mul_pow]
      have ha_p : a * a ^ (d - 1) = a ^ d := by
        conv => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), Int.pow_succ, Int.mul_comm]
      rw [ha_p]
    -- Triangle inequality: `|a * Atilde_{k+2}| ≥ |a * Atilde_{k+1}|^d - |a| * b^(d^(k+1) - 1)`!
    have htri : (a.natAbs * (Atilde d a b (k + 1)).natAbs) ^ d ≤
                a.natAbs * (Atilde d a b (k + 2)).natAbs + a.natAbs * b ^ (d ^ (k + 1) - 1) := by
      have h1 : (a * Atilde d a b (k + 1)) ^ d =
                a * Atilde d a b (k + 2) - a * (b : Int) ^ (d ^ (k + 1) - 1) := by omega
      have h2 := congrArg Int.natAbs h1
      have h3 : (a * Atilde d a b (k + 2) - a * (b : Int) ^ (d ^ (k + 1) - 1)).natAbs ≤
                (a * Atilde d a b (k + 2)).natAbs + (a * (b : Int) ^ (d ^ (k + 1) - 1)).natAbs := by omega
      rw [int_natAbs_pow, int_natAbs_mul] at h2
      rw [int_natAbs_mul, int_natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at h3
      omega
    -- Binomial lower bound `(T + B)^d ≥ T^d + 2 * T * B^(d-1) + B^d` (actually `T ≥ 2 * B`, so `(T + B)^d ≥ T^d + 2 * B^(d-1) * T`!)
    let T := (a.natAbs - b) ^ (d ^ k)
    let B := b ^ (d ^ k)
    have hbinom : ∀ m : Nat, m ≥ 2 → T ^ m + 2 * T * B ^ (m - 1) ≤ (T + B) ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m' ihm =>
        cases m' with
        | zero => omega
        | succ m'' =>
          cases m'' with
          | zero =>
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            have : (T + B) * (T + B) = T * T + 2 * T * B + B * B := by grind
            omega
          | succ m''' =>
            have ihm' := ihm (by omega)
            have hstep : (T + B) ^ (m''' + 3) = (T + B) ^ (m''' + 2) * (T + B) := Nat.pow_succ _ _
            rw [hstep]
            have hmul := Nat.mul_le_mul_right (T + B) ihm'
            have h1 : (T ^ (m''' + 2) + 2 * T * B ^ (m''' + 1)) * (T + B) =
                      (T ^ (m''' + 2) * T + T ^ (m''' + 2) * B) +
                      (2 * T * B ^ (m''' + 1) * T + 2 * T * B ^ (m''' + 1) * B) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have hT3 : T ^ (m''' + 2) * T = T ^ (m''' + 3) := (Nat.pow_succ T _).symm
            have hB2 : 2 * T * B ^ (m''' + 1) * B = 2 * T * B ^ (m''' + 2) := by
              rw [Nat.mul_assoc, ← Nat.pow_succ]
            rw [hT3, hB2] at h1
            change (T ^ (m''' + 2) + 2 * T * B ^ (m''' + 1)) * (T + B) ≤ (T + B) ^ (m''' + 2) * (T + B) at hmul
            rw [h1] at hmul
            change T ^ (m''' + 3) + 2 * T * B ^ (m''' + 2) ≤ (T + B) ^ (m''' + 2) * (T + B)
            omega
    have hpow_ih := Nat.le_trans (hbinom d hd) (Nat.pow_le_pow_left ih d)
    have hTd : T ^ d = (a.natAbs - b) ^ (d ^ (k + 1)) := by rw [← Nat.pow_mul, Nat.pow_succ]
    have hBd : B ^ d = b ^ (d ^ (k + 1)) := by rw [← Nat.pow_mul, Nat.pow_succ]
    -- Show `a.natAbs * b^(d^(k+1) - 1) + b^(d^(k+1)) ≤ 2 * T * B^(d-1)`!
    have hT_ge : T ≥ (a.natAbs - b) * b ^ (d ^ k - 1) := by
      have hab_ge : a.natAbs - b ≥ b := by omega
      have hdk1 : d ^ k ≥ 1 := Nat.pow_pos (by omega)
      have hsplit : T = (a.natAbs - b) * (a.natAbs - b) ^ (d ^ k - 1) := by
        show (a.natAbs - b) ^ (d ^ k) = _
        conv => lhs; rw [← Nat.sub_add_cancel hdk1, Nat.pow_succ, Nat.mul_comm]
      rw [hsplit]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab_ge _)
    have h2T : 2 * T * B ^ (d - 1) ≥ (a.natAbs + b) * b ^ (d ^ (k + 1) - 1) := by
      have h1 : 2 * T * B ^ (d - 1) ≥ 2 * ((a.natAbs - b) * b ^ (d ^ k - 1)) * B ^ (d - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hT_ge)
      have h2 : 2 * (a.natAbs - b) ≥ a.natAbs + b := by omega
      have hdk1 : d ^ k ≥ 1 := Nat.pow_pos (by omega)
      have hexp : (d ^ k - 1) + d ^ k * (d - 1) = d ^ (k + 1) - 1 := by
        have hmul : d ^ k * (d - 1) = d ^ (k + 1) - d ^ k := by
          rw [Nat.mul_sub, Nat.mul_one, Nat.pow_succ]
        have hge : d ^ (k + 1) ≥ d ^ k := by
          calc d ^ (k + 1) = d ^ k * d := Nat.pow_succ _ _
            _ ≥ d ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
            _ = d ^ k := Nat.mul_one _
        omega
      have hbp : b ^ (d ^ k - 1) * B ^ (d - 1) = b ^ (d ^ (k + 1) - 1) := by
        show b ^ (d ^ k - 1) * (b ^ (d ^ k)) ^ (d - 1) = _
        rw [← Nat.pow_mul, ← Nat.pow_add, hexp]
      have h3 : 2 * ((a.natAbs - b) * b ^ (d ^ k - 1)) * B ^ (d - 1) =
                (2 * (a.natAbs - b)) * b ^ (d ^ (k + 1) - 1) := by
        rw [← hbp]; grind
      have h4 := Nat.mul_le_mul_right (b ^ (d ^ (k + 1) - 1)) h2
      omega
    have hadd_b : (a.natAbs + b) * b ^ (d ^ (k + 1) - 1) =
                  a.natAbs * b ^ (d ^ (k + 1) - 1) + b ^ (d ^ (k + 1)) := by
      have hd1 : d ^ (k + 1) ≥ 1 := Nat.pow_pos (by omega)
      have hbp : b * b ^ (d ^ (k + 1) - 1) = b ^ (d ^ (k + 1)) := by
        conv => rhs; rw [← Nat.sub_add_cancel hd1, Nat.pow_succ, Nat.mul_comm]
      rw [Nat.add_mul, hbp]
    rw [hTd] at hpow_ih
    dsimp only [T, B] at hpow_ih h2T
    have hk2 : k + 2 - 1 = k + 1 := by omega
    rw [hk2]
    omega

/-- **Regime 2 NEVER occurs in Subcase B2 (`|a| ≥ 3 * b`):**
    Both `|Atilde_n|` and `|a^(d-1) * Atilde_{n-1}^d|` strictly exceed `b^(d^(n-1) - 1)`,
    so BOTH satisfy `2 * (·) ≥ M_crit d a b n`! -/
theorem subcase_B2_no_regime2 {d b n : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hn : n ≥ 2) (hB2 : a.natAbs ≥ 3 * b) :
    (Atilde d a b n).natAbs > b ^ (d ^ (n - 1) - 1) ∧
    (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs > b ^ (d ^ (n - 1) - 1) ∧
    2 * (Atilde d a b n).natAbs ≥ M_crit d a b n ∧
    2 * (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs ≥ M_crit d a b n := by
  have h1 := subcase_B2_nat_growth hd hb hB2 n (by omega)
  have h2 := subcase_B2_nat_growth hd hb hB2 (n - 1) (by omega)
  have hlow : a.natAbs * b ^ (d ^ (n - 1) - 1) < (a.natAbs - b) ^ (d ^ (n - 1)) := by
    have hge2b : a.natAbs - b ≥ 2 * b := by omega
    have h3 : 3 * (a.natAbs - b) ≥ 2 * a.natAbs := by omega
    have hdn1 : d ^ (n - 1) ≥ 2 :=
      Nat.le_trans hd (by simpa [Nat.pow_one] using Nat.pow_le_pow_right (by omega : d > 0) (by omega : 1 ≤ n - 1))
    have hsplit : (a.natAbs - b) ^ (d ^ (n - 1)) =
                  (a.natAbs - b) * (a.natAbs - b) ^ (d ^ (n - 1) - 1) := by
      conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ d ^ (n - 1)), Nat.pow_succ, Nat.mul_comm]
    rw [hsplit]
    have hpow_ge : (a.natAbs - b) ^ (d ^ (n - 1) - 1) ≥ 2 * b ^ (d ^ (n - 1) - 1) := by
      have hp1 := Nat.pow_le_pow_left hge2b (d ^ (n - 1) - 1)
      rw [Nat.mul_pow] at hp1
      have h2ge : 2 ^ (d ^ (n - 1) - 1) ≥ 2 := by
        calc 2 ^ (d ^ (n - 1) - 1) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 2 := Nat.pow_one 2
      exact Nat.le_trans (Nat.mul_le_mul_right _ h2ge) hp1
    have hmul := Nat.mul_le_mul_left (a.natAbs - b) hpow_ge
    have hstrict : a.natAbs < 2 * (a.natAbs - b) := by omega
    have hbpos : b ^ (d ^ (n - 1) - 1) > 0 := Nat.pow_pos hb
    have h4 := Nat.mul_lt_mul_of_pos_right hstrict hbpos
    have h5 : (a.natAbs - b) * (2 * b ^ (d ^ (n - 1) - 1)) =
              2 * (a.natAbs - b) * b ^ (d ^ (n - 1) - 1) := by grind
    omega
  have hAt_gt : (Atilde d a b n).natAbs > b ^ (d ^ (n - 1) - 1) := by
    have : a.natAbs * b ^ (d ^ (n - 1) - 1) < a.natAbs * (Atilde d a b n).natAbs := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hprev_gt : (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs > b ^ (d ^ (n - 1) - 1) := by
    have hpow2 := Nat.pow_le_pow_left h2 d
    have hpow_base : (a.natAbs - b) ^ (d ^ (n - 1)) ≤
                     ((a.natAbs - b) ^ (d ^ (n - 2)) + b ^ (d ^ (n - 2))) ^ d := by
      have hexp : (a.natAbs - b) ^ (d ^ (n - 1)) = ((a.natAbs - b) ^ (d ^ (n - 2))) ^ d := by
        rw [← Nat.pow_mul, ← Nat.pow_succ]; congr 2; omega
      rw [hexp]; exact Nat.pow_le_pow_left (Nat.le_add_right _ _) d
    have hmul_eq : (a.natAbs * (Atilde d a b (n - 1)).natAbs) ^ d =
                   a.natAbs * (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs := by
      rw [int_natAbs_mul, int_natAbs_pow, int_natAbs_pow, Nat.mul_pow, ← Nat.mul_assoc]
      congr 1
      conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.pow_succ, Nat.mul_comm]
    have hcomb := Nat.le_trans hpow_base hpow2
    rw [hmul_eq] at hcomb
    have : a.natAbs * b ^ (d ^ (n - 1) - 1) < a.natAbs * (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs := by
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hrec := Atilde_rec d a b hn
  -- Triangle inequality from `Atilde_n - a^(d-1)*Atilde_{n-1}^d = b^(d^(n-1)-1)`:
  have htri1 : (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs ≤
               (Atilde d a b n).natAbs + b ^ (d ^ (n - 1) - 1) := by
    have h_eq : a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d =
                Atilde d a b n - (b : Int) ^ (d ^ (n - 1) - 1) := by omega
    have := congrArg Int.natAbs h_eq
    have h_b : ((b : Int) ^ (d ^ (n - 1) - 1)).natAbs = b ^ (d ^ (n - 1) - 1) := by
      rw [int_natAbs_pow, Int.natAbs_natCast]
    omega
  have htri2 : (Atilde d a b n).natAbs ≤
               (a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d).natAbs + b ^ (d ^ (n - 1) - 1) := by
    have h_eq : Atilde d a b n =
                a ^ (d - 1) * (Atilde d a b (n - 1)) ^ d + (b : Int) ^ (d ^ (n - 1) - 1) := by omega
    have := congrArg Int.natAbs h_eq
    have h_b : ((b : Int) ^ (d ^ (n - 1) - 1)).natAbs = b ^ (d ^ (n - 1) - 1) := by
      rw [int_natAbs_pow, Int.natAbs_natCast]
    omega
  unfold M_crit
  omega

/-- Regime 2 NEVER occurs when `b = 1` either! -/
theorem case_IV_no_regime2 {d n : Nat} {a : Int}
    (hd : d ≥ 2) (hn : n ≥ 2) (hnonpcf : IsNonPCF d a 1) :
    2 * (Atilde d a 1 n).natAbs ≥ M_crit d a 1 n ∧
    2 * (a ^ (d - 1) * (Atilde d a 1 (n - 1)) ^ d).natAbs ≥ M_crit d a 1 n := by
  have hAt_ne := Atilde_ne_zero_of_nonPCF hd (by omega) (Nat.gcd_one_right _) hnonpcf
  have hpos1 : (Atilde d a 1 n).natAbs ≥ 1 := Int.natAbs_pos.mpr (hAt_ne n (by omega))
  have hpos2 : (a ^ (d - 1) * (Atilde d a 1 (n - 1)) ^ d).natAbs ≥ 1 := by
    rw [int_natAbs_mul, int_natAbs_pow, int_natAbs_pow]
    exact Nat.mul_pos (Nat.pow_pos (Int.natAbs_pos.mpr hnonpcf.1))
                      (Nat.pow_pos (Int.natAbs_pos.mpr (hAt_ne (n - 1) (by omega))))
  have hrec := Atilde_rec d a 1 hn
  simp only [Int.natCast_one, Int.one_pow] at hrec
  have htri1 : (a ^ (d - 1) * (Atilde d a 1 (n - 1)) ^ d).natAbs ≤ (Atilde d a 1 n).natAbs + 1 := by
    have h_eq : a ^ (d - 1) * (Atilde d a 1 (n - 1)) ^ d = Atilde d a 1 n - 1 := by omega
    have := congrArg Int.natAbs h_eq; omega
  have htri2 : (Atilde d a 1 n).natAbs ≤ (a ^ (d - 1) * (Atilde d a 1 (n - 1)) ^ d).natAbs + 1 := by
    have h_eq : Atilde d a 1 n = a ^ (d - 1) * (Atilde d a 1 (n - 1)) ^ d + 1 := by omega
    have := congrArg Int.natAbs h_eq; omega
  unfold M_crit
  simp only [Nat.one_pow]
  omega

section HeightLowerBounds

variable {R : Type} [RealLogField R]

/-- **Subcase B1 (`b ≥ 2, |a| < 3*b`) Height Lower Bounds (`Proposition 3.5(I)`):** -/
theorem height_lower_B1 {d b n : Nat} {a : Int}
    (_hd : d ≥ 2) (hb : b ≥ 2) (ha : a ≠ 0) (hB1 : a.natAbs < 3 * b) (_hn : n ≥ 2) :
    ofNatR (R := R) (d ^ (n - 1) - 1) * RealLogField.log (ofNatR b) ≤ H_crit d a b n ∧
    ofNatR (R := R) (d ^ (n - 1) - 1) * RealLogField.log (ofNatR 2) ≤ H_crit d a b n ∧
    RealLogField.log (ofNatR (R := R) a.natAbs) * RealLogField.log (ofNatR 2) ≤
      RealLogField.log (ofNatR 5) * RealLogField.log (ofNatR b) := by
  have hmb_le : b ^ (d ^ (n - 1) - 1) ≤ M_crit d a b n :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have h1 : ofNatR (R := R) (d ^ (n - 1) - 1) * RealLogField.log (ofNatR b) ≤ H_crit d a b n := by
    rw [← log_ofNatR_pow (by omega : b > 0)]
    exact log_le_of_nat_le (Nat.pow_pos (by omega)) hmb_le
  have h2 : ofNatR (R := R) (d ^ (n - 1) - 1) * RealLogField.log (ofNatR 2) ≤ H_crit d a b n :=
    RealLogField.le_trans
      (mul_le_mul_of_nonneg_left' (ofNatR_nonneg _) (log_le_of_nat_le (by decide : 2 > 0) hb)) h1
  refine ⟨h1, h2, ?_⟩
  by_cases hb2 : b = 2
  · subst hb2
    -- `a.natAbs < 6` so `a.natAbs ≤ 5`!
    exact mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 2 ≥ 1))
      (log_le_of_nat_le (Int.natAbs_pos.mpr ha) (by omega : a.natAbs ≤ 5))
  · -- `b ≥ 3`: `a.natAbs < 3 * b ≤ b^2`, so `log |a| ≤ 2 * log b`, and `2 * log 2 = log 4 ≤ log 5`!
    have ha_le_b2 : a.natAbs ≤ b ^ 2 := by
      have : 3 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
      rw [Nat.pow_two]; omega
    have hlog_a : RealLogField.log (ofNatR (R := R) a.natAbs) ≤
                  ofNatR 2 * RealLogField.log (ofNatR b) := by
      rw [← log_ofNatR_pow (by omega : b > 0) 2]
      exact log_le_of_nat_le (Int.natAbs_pos.mpr ha) ha_le_b2
    have h45 : ofNatR (R := R) 2 * RealLogField.log (ofNatR 2) ≤ RealLogField.log (ofNatR 5) := by
      rw [← log_ofNatR_pow (by decide : 2 > 0) 2]
      exact log_le_of_nat_le (by decide : 2 ^ 2 > 0) (by decide : 2 ^ 2 ≤ 5)
    have hs1 := mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 2 ≥ 1)) hlog_a
    have hs2 := mul_le_mul_of_nonneg_right' (log_nonneg_nat (by omega : b ≥ 1)) h45
    have he : (ofNatR (R := R) 2 * RealLogField.log (ofNatR b)) * RealLogField.log (ofNatR 2) =
              (ofNatR 2 * RealLogField.log (ofNatR 2)) * RealLogField.log (ofNatR b) := by ac_rfl
    rw [he] at hs1
    exact RealLogField.le_trans hs1 hs2

/-- **Subcase B2 (`|a| ≥ 3 * b`) Height Lower Bounds (`Proposition 3.5(II)`):**
    With `L := log((2/3) * |a|) ≥ log 2` and `ρ_3 = log 3 / log 2`:
    `log b ≤ L`, `log |a| ≤ ρ_3 * L`, and `(d^(n-1) - ρ_3) * L ≤ H_crit d a b n`! -/
theorem height_lower_B2 {d b n : Nat} {a : Int}
    (hd : d ≥ 2) (hb : b ≥ 1) (hn : n ≥ 2) (hB2 : a.natAbs ≥ 3 * b) :
    let L : R := RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs)
    let rho3 : R := RealLogField.log (ofNatR 3) / RealLogField.log (ofNatR 2)
    RealLogField.log (ofNatR 2) ≤ L ∧
    RealLogField.log (ofNatR b) ≤ L ∧
    RealLogField.log (ofNatR a.natAbs) ≤ rho3 * L ∧
    (ofNatR (d ^ (n - 1)) - rho3) * L ≤ H_crit d a b n := by
  intro L rho3
  have ha_pos : a.natAbs > 0 := by omega
  have h23_pos : (0 : R) < RealLogField.ofQ (Q.frac 2 3) := ofQ_pos (by decide)
  have h23a_eq : RealLogField.ofQ (R := R) (Q.frac 2 3) * ofNatR a.natAbs =
                 ofNatR (2 * a.natAbs) / ofNatR 3 := by
    have h23 : RealLogField.ofQ (R := R) (Q.frac 2 3) = ofNatR 2 / ofNatR 3 :=
      ofQ_frac_nat_eq_div 2 3 (by decide)
    rw [h23, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, ofNatR_mul]; ac_rfl
  have h23a_ge2 : ofNatR (R := R) 2 ≤ RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs := by
    rw [h23a_eq]
    apply le_div_of_mul_le' (ofNatR_pos (by decide : 3 > 0))
    rw [← ofNatR_mul]; exact ofNatR_le (by omega)
  have h23a_pos : (0 : R) < RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs :=
    lt_of_lt_of_le' (ofNatR_pos (by decide : 2 > 0)) h23a_ge2
  have hL_ge : RealLogField.log (ofNatR (R := R) 2) ≤ L :=
    RealLogField.log_mono (ofNatR_pos (by decide : 2 > 0)) h23a_ge2
  have hlog2_pos : (0 : R) < RealLogField.log (ofNatR 2) := log_pos_nat (by decide)
  have hL_pos : 0 < L := lt_of_lt_of_le' hlog2_pos hL_ge
  have hb_le : ofNatR (R := R) b ≤ RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs := by
    rw [h23a_eq]
    apply le_div_of_mul_le' (ofNatR_pos (by decide : 3 > 0))
    rw [← ofNatR_mul]; exact ofNatR_le (by omega)
  have hlogb : RealLogField.log (ofNatR (R := R) b) ≤ L :=
    RealLogField.log_mono (ofNatR_pos hb) hb_le
  -- `log |a| = L + log 3 - log 2 ≤ (log 3 / log 2) * L`:
  have hloga_eq : RealLogField.log (ofNatR (R := R) a.natAbs) =
                  L + (RealLogField.log (ofNatR 3) - RealLogField.log (ofNatR 2)) := by
    have hL_exp : L = RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR a.natAbs) -
                      RealLogField.log (ofNatR 3) := by
      show RealLogField.log (RealLogField.ofQ (Q.frac 2 3) * ofNatR a.natAbs) = _
      rw [h23a_eq, log_div (ofNatR_pos (by omega)) (ofNatR_pos (by decide)), log_mul_nat (by decide) ha_pos]
    rw [hL_exp, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
    have e : (RealLogField.log (ofNatR (R := R) 2) + RealLogField.log (ofNatR a.natAbs) +
              -(RealLogField.log (ofNatR 3))) +
             (RealLogField.log (ofNatR 3) + -(RealLogField.log (ofNatR 2))) =
             RealLogField.log (ofNatR a.natAbs) +
             ((RealLogField.log (ofNatR 2) + -(RealLogField.log (ofNatR 2))) +
              (RealLogField.log (ofNatR 3) + -(RealLogField.log (ofNatR 3)))) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add, add_zero']
  have hloga_le : RealLogField.log (ofNatR (R := R) a.natAbs) ≤ rho3 * L := by
    have h32_nn : 0 ≤ RealLogField.log (ofNatR (R := R) 3) - RealLogField.log (ofNatR 2) :=
      sub_nonneg_of_le (log_le_of_nat_le (by decide) (by decide : 2 ≤ 3))
    have hstep := mul_le_mul_of_nonneg_left' h32_nn
      (le_div_of_mul_le' hlog2_pos (by rw [RealLogField.one_mul]; exact hL_ge))
    have hmul : (RealLogField.log (ofNatR (R := R) 3) - RealLogField.log (ofNatR 2)) * 1 =
                RealLogField.log (ofNatR 3) - RealLogField.log (ofNatR 2) := mul_one' _
    rw [hmul] at hstep
    have hadd := RealLogField.add_le_add_left hstep L
    have hrhs : L + (RealLogField.log (ofNatR (R := R) 3) - RealLogField.log (ofNatR 2)) *
                (L / RealLogField.log (ofNatR 2)) = rho3 * L := by
      have h1 : (RealLogField.log (ofNatR (R := R) 3) - RealLogField.log (ofNatR 2)) *
                (L / RealLogField.log (ofNatR 2)) =
                rho3 * L - L := by
        dsimp only [rho3]
        rw [sub_mul', RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
        have e1 : RealLogField.log (ofNatR (R := R) 3) * (L * RealLogField.inv (RealLogField.log (ofNatR 2))) =
                  (RealLogField.log (ofNatR 3) * RealLogField.inv (RealLogField.log (ofNatR 2))) * L := by ac_rfl
        have e2 : RealLogField.log (ofNatR (R := R) 2) * (L * RealLogField.inv (RealLogField.log (ofNatR 2))) =
                  L * (RealLogField.log (ofNatR 2) * RealLogField.inv (RealLogField.log (ofNatR 2))) := by ac_rfl
        rw [e1, e2, RealLogField.mul_inv_cancel _ (ne_of_gt hlog2_pos), mul_one']
      rw [h1, RealLogField.add_comm, sub_add_cancel']
    rw [hloga_eq]; rwa [hrhs] at hadd
  -- Finally `(2/3 |a|)^(d^(n-1)) ≤ (|a| - b)^(d^(n-1)) ≤ |a| * |Atilde_n| ≤ |a| * M_n`!
  have hgrowth := subcase_B2_nat_growth hd hb hB2 n (by omega)
  have h23_le_ab : RealLogField.ofQ (R := R) (Q.frac 2 3) * ofNatR a.natAbs ≤ ofNatR (a.natAbs - b) := by
    rw [h23a_eq]
    apply div_le_of_le_mul' (ofNatR_pos (by decide : 3 > 0))
    rw [← ofNatR_mul]; exact ofNatR_le (by omega)
  have hpow_le : powR (RealLogField.ofQ (R := R) (Q.frac 2 3) * ofNatR a.natAbs) (d ^ (n - 1)) ≤
                 ofNatR a.natAbs * ofNatR (M_crit d a b n) := by
    have hpow1 : ∀ k : Nat, powR (RealLogField.ofQ (R := R) (Q.frac 2 3) * ofNatR a.natAbs) k ≤
                            powR (ofNatR (a.natAbs - b)) k := by
      intro k; induction k with
      | zero => exact RealLogField.le_refl 1
      | succ k ih =>
        rw [powR, powR]
        exact mul_le_mul_nonneg' (powR_nonneg (le_of_lt' h23a_pos) k) (le_of_lt' h23a_pos) ih h23_le_ab
    have h1 := hpow1 (d ^ (n - 1))
    rw [← ofNatR_pow] at h1
    have h2 : (a.natAbs - b) ^ (d ^ (n - 1)) ≤ a.natAbs * M_crit d a b n :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hgrowth)
        (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
    have h3 : ofNatR (R := R) ((a.natAbs - b) ^ (d ^ (n - 1))) ≤ ofNatR a.natAbs * ofNatR (M_crit d a b n) := by
      rw [← ofNatR_mul]; exact ofNatR_le h2
    exact RealLogField.le_trans h1 h3
  have hlogM := RealLogField.log_mono (powR_pos h23a_pos _) hpow_le
  rw [log_powR h23a_pos, RealLogField.log_mul (ofNatR_pos ha_pos) (ofNatR_pos (M_crit_pos hb))] at hlogM
  have hfinal : (ofNatR (R := R) (d ^ (n - 1)) - rho3) * L ≤ H_crit d a b n := by
    rw [sub_mul']
    have h3 : ofNatR (R := R) (d ^ (n - 1)) * L ≤ H_crit d a b n + rho3 * L :=
      RealLogField.le_trans hlogM (by
        rw [RealLogField.add_comm (RealLogField.log (ofNatR a.natAbs))]
        exact RealLogField.add_le_add_left hloga_le _)
    have h4 := add_le_add_right' h3 (-(rho3 * L))
    rwa [← RealLogField.sub_eq_add_neg, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero'] at h4
  exact ⟨hL_ge, hlogb, hloga_le, hfinal⟩

/-- Helper step for `Atilde 2 1 1`: squaring lower bound without big literal exponents. -/
private theorem Atilde_211_sq_step {k k' m m' s sh s' : Nat} (hk : k ≥ 1)
    (hk' : k' = k + 1) (hs' : s' = 2 * s + sh)
    (hprev : m * 2 ^ s ≤ (Atilde 2 1 1 k).natAbs)
    (hcert : m' * 2 ^ sh ≤ m * m) :
    m' * 2 ^ s' ≤ (Atilde 2 1 1 k').natAbs := by
  subst hk'; subst hs'
  have ⟨hpos, hgrow⟩ := Atilde_pos_and_grow_case1 (d := 2) (b := 1) (a := 1) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have h1 := hpos k hk
  have h2 := hpos (k + 1) (by omega)
  have hgt := hgrow k hk
  have hsq_nat : (Atilde 2 1 1 k).natAbs * (Atilde 2 1 1 k).natAbs ≤ (Atilde 2 1 1 (k + 1)).natAbs := by
    have hcast : (((Atilde 2 1 1 k).natAbs ^ 2 : Nat) : Int) = (Atilde 2 1 1 k) ^ 2 := by
      rw [← int_natAbs_pow, int_pow_two]
      have : (Atilde 2 1 1 k) * (Atilde 2 1 1 k) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      omega
    rw [← Nat.pow_two]; omega
  have hm2 : (m * 2 ^ s) * (m * 2 ^ s) ≤ (Atilde 2 1 1 k).natAbs * (Atilde 2 1 1 k).natAbs :=
    Nat.mul_le_mul hprev hprev
  have heq : (m * 2 ^ s) * (m * 2 ^ s) = (m * m) * 2 ^ (2 * s) := by
    have h2s : 2 ^ s * 2 ^ s = 2 ^ (2 * s) := by rw [← Nat.pow_add]; congr 1; omega
    have hre : (m * 2 ^ s) * (m * 2 ^ s) = (m * m) * (2 ^ s * 2 ^ s) := by grind
    rw [hre, h2s]
  have h3 : m' * 2 ^ (2 * s + sh) ≤ (m * m) * 2 ^ (2 * s) := by
    have hpow : 2 ^ (2 * s + sh) = 2 ^ sh * 2 ^ (2 * s) := by rw [Nat.add_comm, Nat.pow_add]
    rw [hpow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hcert
  exact Nat.le_trans h3 (Nat.le_trans (heq ▸ hm2) hsq_nat)

/-- **Case IV (`b = 1`) Exact Height Lower Bounds (`Proposition 3.5(III)`):** -/
theorem case_IV_d2_c1_orbit_cert :
    Atilde 2 1 1 4 = 26 ∧
    Atilde 2 1 1 5 = 677 ∧
    Atilde 2 1 1 6 = 458330 ∧
    (786856 : Nat) * 2 ^ 1184 ≤ (Atilde 2 1 1 12).natAbs := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h7 : 105033194450 * 2 ^ 1 ≤ (Atilde 2 1 1 7).natAbs := by decide
  have h8 : 80268160209 * 2 ^ 39 ≤ (Atilde 2 1 1 8).natAbs :=
    Atilde_211_sq_step (k := 7) (k' := 8) (m := 105033194450) (m' := 80268160209) (s := 1) (sh := 37) (s' := 39)
      (by decide) (by omega) (by omega) h7 (by decide)
  have h9 : 46878831514 * 2 ^ 115 ≤ (Atilde 2 1 1 9).natAbs :=
    Atilde_211_sq_step (k := 8) (k' := 9) (m := 80268160209) (m' := 46878831514) (s := 39) (sh := 37) (s' := 115)
      (by decide) (by omega) (by omega) h8 (by decide)
  have h10 : 7994912608 * 2 ^ 268 ≤ (Atilde 2 1 1 10).natAbs :=
    Atilde_211_sq_step (k := 9) (k' := 10) (m := 46878831514) (m' := 7994912608) (s := 115) (sh := 38) (s' := 268)
      (by decide) (by omega) (by omega) h9 (by decide)
  have h11 : 465069225 * 2 ^ 573 ≤ (Atilde 2 1 1 11).natAbs :=
    Atilde_211_sq_step (k := 10) (k' := 11) (m := 7994912608) (m' := 465069225) (s := 268) (sh := 37) (s' := 573)
      (by decide) (by omega) (by omega) h10 (by decide)
  exact Atilde_211_sq_step (k := 11) (k' := 12) (m := 465069225) (m' := 786856) (s := 573) (sh := 38) (s' := 1184)
    (by decide) (by omega) (by omega) h11 (by decide)

/-- Exact prime-to-6 divisor bound on `U_12` for `d = 2, c = 1`: `radGt3 (oldPart 2 1 1 12) ∣ 2979145`
    and even stronger: the prime-to-6 part of `oldPart 2 1 1 12` divides `2979145`! -/
theorem case_IV_d2_c1_U12_bound :
    let u := stripFactor (stripFactor (oldPart 2 1 1 12) 2) 3
    u ∣ 2979145 ∧ (2979145 : Nat) = 5 * 13 * 45833 := by
  refine ⟨?_, by decide⟩
  have hAt_ne := Atilde_ne_zero_of_nonPCF (d := 2) (b := 1) (a := 1) (by decide) (by decide) (by decide)
    (by unfold IsNonPCF; omega)
  have hdvd := oldPart_dvd_prod_divisors (d := 2) (b := 1) (a := 1) (n := 12)
    (by decide) (by decide) (by decide) (by decide) hAt_ne
  -- Actually `primeDivisors 12 = [2, 3]`, so `12/2 = 6` (`Atilde 6 = 458330`) and `12/3 = 4` (`Atilde 4 = 26`)!
  -- Wait: `oldPart` divides `lcm(458330, 26)`! And `stripFactor (stripFactor (458330 * 26) 2) 3 = 5 * 13 * 45833 = 2979145`!
  have hprod_eq : listProd (((primeDivisors 12).filter (fun q => decide (12 / q ≥ 2))).map
      (fun q => (Atilde 2 1 1 (12 / q)).natAbs)) = 458330 * 26 := by decide
  rw [hprod_eq] at hdvd
  -- Even better: `oldPart 2 1 1 12 ∣ 458330 * 26`, and `stripFactor (stripFactor (458330 * 26) 2) 3 = 2979145`!
  have hstrip_rhs : stripFactor (stripFactor (458330 * 26) 2) 3 = 2979145 := by decide
  have hpos_u : stripFactor (stripFactor (oldPart 2 1 1 12) 2) 3 > 0 :=
    stripFactor_pos (stripFactor_pos (oldPart_pos (hAt_ne 12 (by decide))))
  apply nat_dvd_of_forall_padicVal_le hpos_u (by decide)
  intro p hp
  rw [← hstrip_rhs]
  by_cases hp2 : p = 2
  · subst hp2
    have hnd : ¬ (2 ∣ stripFactor (stripFactor (oldPart 2 1 1 12) 2) 3) := by
      intro h
      exact stripFactor_not_dvd (oldPart_pos (hAt_ne 12 (by decide))) (by decide)
        (Nat.dvd_trans h (stripFactor_dvd _ 3))
    rw [padicVal_eq_zero_of_not_dvd hnd]; exact Nat.zero_le _
  · by_cases hp3 : p = 3
    · subst hp3
      have hnd : ¬ (3 ∣ stripFactor (stripFactor (oldPart 2 1 1 12) 2) 3) :=
        stripFactor_not_dvd (stripFactor_pos (oldPart_pos (hAt_ne 12 (by decide)))) (by decide)
      rw [padicVal_eq_zero_of_not_dvd hnd]; exact Nat.zero_le _
    · have hv_eq : ∀ x : Nat, x > 0 → padicVal (stripFactor (stripFactor x 2) 3) p = padicVal x p := by
        intro x hx
        have hs2 : 2 ^ padicVal x 2 * stripFactor x 2 = x := padicVal_spec hx (by decide)
        have hs3 : 3 ^ padicVal (stripFactor x 2) 3 * stripFactor (stripFactor x 2) 3 = stripFactor x 2 :=
          padicVal_spec (stripFactor_pos hx) (by decide)
        have h1 : padicVal (stripFactor x 2) p = padicVal x p := by
          conv => rhs; rw [← hs2]
          rw [padicVal_mul (Nat.pow_pos (by decide)) (stripFactor_pos hx) hp,
              padicVal_pow (by decide) hp, padicVal_eq_zero_of_ne_prime hp isPrime_two hp2]
          simp
        have h2 : padicVal (stripFactor (stripFactor x 2) 3) p = padicVal (stripFactor x 2) p := by
          conv => rhs; rw [← hs3]
          rw [padicVal_mul (Nat.pow_pos (by decide)) (stripFactor_pos (stripFactor_pos hx)) hp,
              padicVal_pow (by decide) hp, padicVal_eq_zero_of_ne_prime hp isPrime_three hp3]
          simp
        omega
      rw [hv_eq _ (oldPart_pos (hAt_ne 12 (by decide))), hv_eq _ (by decide)]
      exact padicVal_le_of_dvd (oldPart_pos (hAt_ne 12 (by decide))) (by decide) hp hdvd

/-- Case IV `d = 2, c = 1`: `H_n ≥ (2^(n-1) / 16) * log 677` for all `n ≥ 5`. -/
theorem height_lower_IV_d2_c1 {n : Nat} (hn : n ≥ 5) :
    (ofNatR (R := R) (2 ^ (n - 1)) / ofNatR 16) * RealLogField.log (ofNatR 677) ≤
    H_crit 2 1 1 n := by
  have ⟨hpos, hgrow⟩ := Atilde_pos_and_grow_case1 (d := 2) (b := 1) (a := 1) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hstep : ∀ k : Nat, k ≥ 2 → (Atilde 2 1 1 k).natAbs ^ 2 ≤ (Atilde 2 1 1 (k + 1)).natAbs := by
    intro k hk
    have hgt := hgrow k (by omega)
    have h1 := hpos k (by omega)
    have h2 := hpos (k + 1) (by omega)
    have hp : (Atilde 2 1 1 k) ^ 2 = ((Atilde 2 1 1 k).natAbs ^ 2 : Nat) := int_pow_even_natAbs (by decide) _
    omega
  have hnat : 677 ^ (2 ^ (n - 5)) ≤ M_crit 2 1 1 n := by
    have h5 : (Atilde 2 1 1 5).natAbs = 677 := by decide
    have h1 := nat_iter_pow_ge hstep 5 n (by omega) hn
    rw [h5] at h1
    exact Nat.le_trans h1 (Nat.le_max_left _ _)
  have hlog := log_le_of_nat_le (R := R) (Nat.pow_pos (by decide : 677 > 0)) hnat
  rw [log_ofNatR_pow (by decide : 677 > 0)] at hlog
  have hratio : ofNatR (R := R) (2 ^ (n - 1)) / ofNatR 16 = ofNatR (2 ^ (n - 5)) := by
    have h1 : 2 ^ (n - 1) = 2 ^ (n - 5) * 16 := by
      have h16 : (16 : Nat) = 2 ^ 4 := by decide
      rw [h16, ← Nat.pow_add]; congr 1; omega
    rw [h1, ofNatR_mul, mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 16 > 0)))]
  rwa [hratio]

/-- Case IV `d = 2, c = 2`: `H_n ≥ (2^(n-1) / 8) * log 1446 - log 2` for all `n ≥ 4`. -/
theorem height_lower_IV_d2_c2 {n : Nat} (hn : n ≥ 4) :
    (ofNatR (R := R) (2 ^ (n - 1)) / ofNatR 8) * RealLogField.log (ofNatR 1446) -
      RealLogField.log (ofNatR 2) ≤ H_crit 2 2 1 n := by
  -- Track `x_k = 2 * Atilde 2 2 1 k`: `x_4 = 1446`, `x_{k+1} = x_k^2 + 2 > x_k^2`, so `x_n ≥ 1446^(2^(n-4))`!
  have hstep : ∀ k : Nat, k ≥ 2 → (2 * (Atilde 2 2 1 k).natAbs) ^ 2 ≤ 2 * (Atilde 2 2 1 (k + 1)).natAbs := by
    intro k hk
    have ⟨hpos, _⟩ := Atilde_pos_and_grow_case1 (d := 2) (b := 1) (a := 2) (by decide) (by decide) (by decide) (Or.inl (by decide))
    have h1 := hpos k (by omega)
    have h2 := hpos (k + 1) (by omega)
    have hrec := Atilde_rec 2 2 1 (n := k + 1) (by omega)
    simp only [Nat.add_sub_cancel, Int.natCast_one, Int.one_pow] at hrec
    have hp : (Atilde 2 2 1 k) ^ 2 = ((Atilde 2 2 1 k).natAbs ^ 2 : Nat) := int_pow_even_natAbs (by decide) _
    rw [hp] at hrec
    have h4 : (2 * (Atilde 2 2 1 k).natAbs) ^ 2 = 4 * (Atilde 2 2 1 k).natAbs ^ 2 := by
      rw [Nat.mul_pow]
    rw [h4]; omega
  have h4 : 2 * (Atilde 2 2 1 4).natAbs = 1446 := by decide
  have hnat : 1446 ^ (2 ^ (n - 4)) ≤ 2 * M_crit 2 2 1 n := by
    have h1 := nat_iter_pow_ge (f := fun k => 2 * (Atilde 2 2 1 k).natAbs) hstep 4 n (by omega) hn
    rw [h4] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 2 (Nat.le_max_left _ _))
  have hlog := log_le_of_nat_le (R := R) (Nat.pow_pos (by decide : 1446 > 0)) hnat
  rw [log_ofNatR_pow (by decide : 1446 > 0), log_mul_nat (by decide : 2 > 0) (M_crit_pos (by decide))] at hlog
  change ofNatR (R := R) (2 ^ (n - 4)) * RealLogField.log (ofNatR 1446) ≤
         RealLogField.log (ofNatR 2) + H_crit 2 2 1 n at hlog
  have hratio : ofNatR (R := R) (2 ^ (n - 1)) / ofNatR 8 = ofNatR (2 ^ (n - 4)) := by
    have h1 : 2 ^ (n - 1) = 2 ^ (n - 4) * 8 := by
      have h8 : (8 : Nat) = 2 ^ 3 := by decide
      rw [h8, ← Nat.pow_add]; congr 1; omega
    rw [h1, ofNatR_mul, mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 8 > 0)))]
  rw [hratio]
  have hsub := add_le_add_right' hlog (-(RealLogField.log (ofNatR (R := R) 2)))
  have e : (RealLogField.log (ofNatR (R := R) 2) + H_crit 2 2 1 n) + -(RealLogField.log (ofNatR 2)) =
           H_crit 2 2 1 n := by
    have e1 : (RealLogField.log (ofNatR (R := R) 2) + H_crit 2 2 1 n) + -(RealLogField.log (ofNatR 2)) =
              H_crit 2 2 1 n + (RealLogField.log (ofNatR 2) + -(RealLogField.log (ofNatR 2))) := by ac_rfl
    rw [e1, RealLogField.add_neg_cancel, add_zero']
  rwa [← RealLogField.sub_eq_add_neg, e] at hsub

/-- Case IV `d ≥ 3, c = ±1`: `H_n ≥ d^(n-3) * log(2^d + 1) ≥ d^(n-2) * log 2` for all `n ≥ 3`. -/
theorem height_lower_IV_d3_c1 {d n : Nat} {a : Int}
    (hd : d ≥ 3) (hn : n ≥ 3) (ha : a = 1 ∨ (d % 2 = 1 ∧ a = -1)) :
    ofNatR (R := R) (d ^ (n - 3)) * RealLogField.log (ofNatR (2 ^ d + 1)) ≤ H_crit d a 1 n ∧
    ofNatR (R := R) (d ^ (n - 2)) * RealLogField.log (ofNatR 2) ≤ H_crit d a 1 n := by
  have hcase1 : a > 0 ∨ d % 2 = 1 := by
    rcases ha with rfl | ⟨hodd, _⟩
    · left; omega
    · right; exact hodd
  have ha0 : a ≠ 0 := by rcases ha with rfl | ⟨_, rfl⟩ <;> omega
  have ⟨hpos, hgrow⟩ := Atilde_pos_and_grow_case1 (b := 1) (by omega) (by decide) ha0 hcase1
  have hAt3 : (Atilde d a 1 3).natAbs = 2 ^ d + 1 := by
    have ha_pow : a ^ (d - 1) = 1 := by
      rcases ha with rfl | ⟨hodd, rfl⟩
      · exact Int.one_pow
      · rw [int_pow_even_natAbs (by omega)]; simp
    have h2 : Atilde d a 1 2 = 2 := by
      change a ^ (d - 1) * (1 : Int) ^ d + (1 : Int) ^ (d ^ 1 - 1) = 2
      rw [ha_pow, Int.one_pow, Int.one_pow]; omega
    have h3 : Atilde d a 1 3 = (2 : Int) ^ d + 1 := by
      change a ^ (d - 1) * (Atilde d a 1 2) ^ d + (1 : Int) ^ (d ^ 2 - 1) = (2 : Int) ^ d + 1
      rw [ha_pow, h2, Int.one_pow, Int.one_mul]
    rw [h3]
    have hcast : ((2 ^ d + 1 : Nat) : Int) = (2 : Int) ^ d + 1 := by
      rw [Int.natCast_add, Int.natCast_pow]; rfl
    rw [← hcast, Int.natAbs_natCast]
  have hstep : ∀ k : Nat, k ≥ 2 → (Atilde d a 1 k).natAbs ^ d ≤ (Atilde d a 1 (k + 1)).natAbs := by
    intro k hk
    have hgt := hgrow k (by omega)
    have h1 := hpos k (by omega)
    have h2 := hpos (k + 1) (by omega)
    have hp : (Atilde d a 1 k) ^ d ≥ 0 := by
      have aux : ∀ (x : Int), x ≥ 0 → ∀ t : Nat, x ^ t ≥ 0 := by
        intro x hx t; induction t with
        | zero => simp
        | succ t ih' => rw [Int.pow_succ]; exact Int.mul_nonneg ih' hx
      exact aux _ (by omega) d
    have hcast : (((Atilde d a 1 k).natAbs ^ d : Nat) : Int) = (Atilde d a 1 k) ^ d := by
      rw [← int_natAbs_pow]; omega
    omega
  have hnat : (2 ^ d + 1) ^ (d ^ (n - 3)) ≤ M_crit d a 1 n := by
    have h1 := nat_iter_pow_ge hstep 3 n (by omega) hn
    rw [hAt3] at h1
    exact Nat.le_trans h1 (Nat.le_max_left _ _)
  have hlog1 : ofNatR (R := R) (d ^ (n - 3)) * RealLogField.log (ofNatR (2 ^ d + 1)) ≤ H_crit d a 1 n := by
    have h := log_le_of_nat_le (R := R) (Nat.pow_pos (Nat.succ_pos (2 ^ d))) hnat
    rwa [log_ofNatR_pow (Nat.succ_pos (2 ^ d))] at h
  refine ⟨hlog1, ?_⟩
  have h2d : ofNatR (R := R) d * RealLogField.log (ofNatR 2) ≤ RealLogField.log (ofNatR (2 ^ d + 1)) := by
    rw [← log_ofNatR_pow (by decide : 2 > 0) d]
    exact log_le_of_nat_le (Nat.pow_pos (by decide)) (Nat.le_succ _)
  have hs := mul_le_mul_of_nonneg_left' (ofNatR_nonneg (d ^ (n - 3))) h2d
  have hexp : ofNatR (R := R) (d ^ (n - 3)) * (ofNatR d * RealLogField.log (ofNatR 2)) =
              ofNatR (d ^ (n - 2)) * RealLogField.log (ofNatR 2) := by
    have hexp_n : d ^ (n - 3) * d = d ^ (n - 2) := by
      rw [← Nat.pow_succ]; congr 1; rw [Nat.succ_eq_add_one]; omega
    rw [← RealLogField.mul_assoc, ← ofNatR_mul, hexp_n]
  rw [hexp] at hs
  exact RealLogField.le_trans hs hlog1

/-- Case IV `d ≥ 3, c = ±2`: exact bounds for odd `d` / `c = 2`, even `d` / `c = -2`, AND
    the universal bound `H_n ≥ d^(n-2) * (d - 1) * log 2` for ALL `d ≥ 3, n ≥ 3`! -/
theorem height_lower_IV_d3_c2 {d n : Nat} {a : Int}
    (hd : d ≥ 3) (hn : n ≥ 3) (ha : a = 2 ∨ a = -2) :
    ((a = 2 ∨ d % 2 = 1) →
      ofNatR (R := R) (d ^ (n - 2)) * RealLogField.log (ofNatR (2 ^ d + 2)) -
        RealLogField.log (ofNatR 2) ≤ H_crit d a 1 n) ∧
    ((d % 2 = 0 ∧ a = -2) →
      ofNatR (R := R) (d ^ (n - 2)) *
        (RealLogField.log (ofNatR (2 ^ d - 2)) - RealLogField.log (ofNatR 2) / ofNatR (d - 1)) ≤
      H_crit d a 1 n) ∧
    ofNatR (R := R) (d ^ (n - 2) * (d - 1)) * RealLogField.log (ofNatR 2) ≤ H_crit d a 1 n := by
  have hbranch1 : (a = 2 ∨ d % 2 = 1) →
      ofNatR (R := R) (d ^ (n - 2)) * RealLogField.log (ofNatR (2 ^ d + 2)) -
        RealLogField.log (ofNatR 2) ≤ H_crit d a 1 n := by
    intro h1
    have hcase1 : a > 0 ∨ d % 2 = 1 := by
      rcases h1 with rfl | hodd
      · left; omega
      · right; exact hodd
    have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> omega
    have ⟨hpos, _⟩ := Atilde_pos_and_grow_case1 (b := 1) (by omega) (by decide) ha0 hcase1
    have ha_pow : a ^ (d - 1) = (2 : Int) ^ (d - 1) := by
      rcases h1 with rfl | hodd
      · rfl
      · rcases ha with rfl | rfl
        · rfl
        · rw [int_pow_even_natAbs (by omega)]; simp
    have hx2 : 2 * (Atilde d a 1 2).natAbs = 2 ^ d + 2 := by
      have h2 : Atilde d a 1 2 = (2 : Int) ^ (d - 1) + 1 := by
        change a ^ (d - 1) * (1 : Int) ^ d + (1 : Int) ^ (d ^ 1 - 1) = _
        rw [ha_pow, Int.one_pow, Int.one_pow, Int.mul_one]
      have hcast : ((2 ^ (d - 1) + 1 : Nat) : Int) = (2 : Int) ^ (d - 1) + 1 := by
        rw [Int.natCast_add, Int.natCast_pow]; rfl
      rw [h2, ← hcast, Int.natAbs_natCast, Nat.mul_add, Nat.mul_one]
      have hd1 : (d - 1).succ = d := by omega
      conv => lhs; arg 1; rw [Nat.mul_comm, ← Nat.pow_succ, hd1]
    have hstep : ∀ k : Nat, k ≥ 2 → (2 * (Atilde d a 1 k).natAbs) ^ d ≤ 2 * (Atilde d a 1 (k + 1)).natAbs := by
      intro k hk
      have hk1 := hpos k (by omega)
      have hk2 := hpos (k + 1) (by omega)
      have hrec := Atilde_rec d a 1 (n := k + 1) (by omega)
      simp only [Nat.add_sub_cancel, Int.natCast_one, Int.one_pow] at hrec
      rw [ha_pow] at hrec
      have hp_nn : (Atilde d a 1 k) ^ d ≥ 0 := by
        have aux : ∀ (x : Int), x ≥ 0 → ∀ t : Nat, x ^ t ≥ 0 := by
          intro x hx t; induction t with
          | zero => simp
          | succ t ih' => rw [Int.pow_succ]; exact Int.mul_nonneg ih' hx
        exact aux _ (by omega) d
      have hcast : (((Atilde d a 1 k).natAbs ^ d : Nat) : Int) = (Atilde d a 1 k) ^ d := by
        rw [← int_natAbs_pow]; omega
      have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
        have hd1 : (d - 1).succ = d := by omega
        rw [Nat.mul_comm, ← Nat.pow_succ, hd1]
      rw [Nat.mul_pow, ← h2d]
      have hrec_nat : (Atilde d a 1 (k + 1)).natAbs = 2 ^ (d - 1) * (Atilde d a 1 k).natAbs ^ d + 1 := by
        have h2c : ((2 ^ (d - 1) : Nat) : Int) = (2 : Int) ^ (d - 1) := by rw [Int.natCast_pow]; rfl
        rw [← h2c, ← hcast, ← Int.natCast_mul] at hrec
        omega
      rw [hrec_nat, Nat.mul_add, Nat.mul_assoc]; omega
    have hnat : (2 ^ d + 2) ^ (d ^ (n - 2)) ≤ 2 * M_crit d a 1 n := by
      have h := nat_iter_pow_ge (f := fun k => 2 * (Atilde d a 1 k).natAbs) hstep 2 n (by omega) (by omega)
      rw [hx2] at h
      exact Nat.le_trans h (Nat.mul_le_mul_left 2 (Nat.le_max_left _ _))
    have hlog := log_le_of_nat_le (R := R) (Nat.pow_pos (Nat.succ_pos (2 ^ d + 1))) hnat
    rw [log_ofNatR_pow (Nat.succ_pos (2 ^ d + 1)),
        log_mul_nat (by decide : 2 > 0) (M_crit_pos (by decide))] at hlog
    change ofNatR (R := R) (d ^ (n - 2)) * RealLogField.log (ofNatR (2 ^ d + 2)) ≤
           RealLogField.log (ofNatR 2) + H_crit d a 1 n at hlog
    have hsub := add_le_add_right' hlog (-(RealLogField.log (ofNatR (R := R) 2)))
    have e : (RealLogField.log (ofNatR (R := R) 2) + H_crit d a 1 n) + -(RealLogField.log (ofNatR 2)) =
             H_crit d a 1 n := by
      have e1 : (RealLogField.log (ofNatR (R := R) 2) + H_crit d a 1 n) + -(RealLogField.log (ofNatR 2)) =
                H_crit d a 1 n + (RealLogField.log (ofNatR 2) + -(RealLogField.log (ofNatR 2))) := by ac_rfl
      rw [e1, RealLogField.add_neg_cancel, add_zero']
    rwa [← RealLogField.sub_eq_add_neg, e] at hsub
  have hbranch2 : (d % 2 = 0 ∧ a = -2) →
      ofNatR (R := R) (d ^ (n - 2)) *
        (RealLogField.log (ofNatR (2 ^ d - 2)) - RealLogField.log (ofNatR 2) / ofNatR (d - 1)) ≤
      H_crit d a 1 n := by
    rintro ⟨heven, rfl⟩
    have hd4 : d ≥ 4 := by omega
    have hbig : 2 * 1 ^ (d - 1) < (-2 : Int).natAbs ^ (d - 1) := by
      simp only [Nat.one_pow, Nat.mul_one]
      have : 2 ^ (d - 1) ≥ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      change 2 < 2 ^ (d - 1); omega
    have ⟨hgt, _⟩ := Atilde_neg_and_grow_case3 (by omega) heven (by decide) (by decide) hbig
    -- Track `X_k = 2 * (-Atilde_k).natAbs` (`k ≥ 2`): `X_2 = 2^d - 2`, `2 * X_{k+1} ≥ X_k^d`,
    -- and `2 * M_n ≥ 2 * (2^(d-1) * |Atilde_{n-1}|^d) = X_{n-1}^d`!
    have hX2 : 2 * (Atilde d (-2) 1 2).natAbs = 2 ^ d - 2 := by
      have h2 : Atilde d (-2) 1 2 = (-2 : Int) ^ (d - 1) + 1 := by
        change (-2 : Int) ^ (d - 1) * (1 : Int) ^ d + (1 : Int) ^ (d ^ 1 - 1) = _
        rw [Int.one_pow, Int.one_pow, Int.mul_one]
      rw [h2, int_pow_odd_neg (by omega) (by decide : (-2 : Int) < 0)]
      have h2ge : 2 ^ (d - 1) ≥ 8 := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 3 ≤ d - 1)
      have hnat2 : (-2 : Int).natAbs = 2 := rfl
      rw [hnat2]
      have hsub_eq : -((2 ^ (d - 1) : Nat) : Int) + 1 = -(((2 ^ (d - 1) - 1 : Nat) : Int)) := by omega
      rw [hsub_eq, Int.natAbs_neg, Int.natAbs_natCast, Nat.mul_sub, Nat.mul_one]
      have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
        have hd1 : (d - 1).succ = d := by omega
        rw [Nat.mul_comm, ← Nat.pow_succ, hd1]
      omega
    have hX_step : ∀ k : Nat, k ≥ 2 →
        (2 * (Atilde d (-2) 1 k).natAbs) ^ d ≤ 2 * (2 * (Atilde d (-2) 1 (k + 1)).natAbs) := by
      intro k hk
      have hgt_k := hgt k hk; simp only [Nat.one_pow, Int.natCast_one] at hgt_k
      have hgt_k1 := hgt (k + 1) (by omega); simp only [Nat.one_pow, Int.natCast_one] at hgt_k1
      have hrec := Atilde_rec d (-2) 1 (n := k + 1) (by omega)
      simp only [Nat.add_sub_cancel, Int.natCast_one, Int.one_pow] at hrec
      rw [int_pow_odd_neg (by omega) (by decide : (-2 : Int) < 0), int_pow_even_natAbs heven] at hrec
      have hnat2 : (-2 : Int).natAbs = 2 := rfl
      rw [hnat2] at hrec
      have hrec_nat : (Atilde d (-2) 1 (k + 1)).natAbs =
                      2 ^ (d - 1) * (Atilde d (-2) 1 k).natAbs ^ d - 1 := by
        have h1 : -Atilde d (-2) 1 (k + 1) =
                  ((2 ^ (d - 1) * (Atilde d (-2) 1 k).natAbs ^ d : Nat) : Int) - 1 := by
          rw [Int.neg_mul] at hrec
          rw [Int.natCast_mul]; omega
        omega
      have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
        have hd1 : (d - 1).succ = d := by omega
        rw [Nat.mul_comm, ← Nat.pow_succ, hd1]
      rw [hrec_nat, Nat.mul_pow, ← h2d]
      have hpos_t : (Atilde d (-2) 1 k).natAbs ^ d ≥ 2 := by
        have hge2 : (Atilde d (-2) 1 k).natAbs ≥ 2 := by omega
        have h2d_ge2 : 2 ≤ 2 ^ d := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega))
        exact Nat.le_trans h2d_ge2 (Nat.pow_le_pow_left hge2 d)
      have h2dm1 : 2 ^ (d - 1) ≥ 8 := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 3 ≤ d - 1)
      have hbig_t : 2 ^ (d - 1) * (Atilde d (-2) 1 k).natAbs ^ d ≥ 2 := by
        have := Nat.mul_le_mul h2dm1 hpos_t; omega
      have hre : 2 * 2 ^ (d - 1) * (Atilde d (-2) 1 k).natAbs ^ d =
                 2 * (2 ^ (d - 1) * (Atilde d (-2) 1 k).natAbs ^ d) := Nat.mul_assoc _ _ _
      rw [hre]; omega
    -- Induction on `m ≥ 2`: `2^((d^(m-2) - 1)/(d-1)) * X_m ≥ (2^d - 2)^(d^(m-2))`!
    -- Even cleaner over `R`: `log X_m ≥ d^(m-2) * log(2^d - 2) - ((d^(m-2) - 1)/(d-1)) * log 2`!
    have hlogX : ∀ m : Nat, m ≥ 2 →
        ofNatR (R := R) (d ^ (m - 2)) * RealLogField.log (ofNatR (2 ^ d - 2)) -
        (ofNatR (d ^ (m - 2) - 1) / ofNatR (d - 1)) * RealLogField.log (ofNatR 2) ≤
        RealLogField.log (ofNatR (2 * (Atilde d (-2) 1 m).natAbs)) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ k ih =>
        intro hk
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            rw [hX2]
            simp only [Nat.sub_self, Nat.pow_zero, ofNatR_one, ofNatR_zero, RealLogField.one_mul,
                       RealLogField.div_eq_mul_inv, zero_mul', sub_zero']
            exact RealLogField.le_refl _
          | succ k'' =>
            have ih' := ih (by omega)
            have hst := hX_step (k'' + 2) (by omega)
            have hXk_pos : 2 * (Atilde d (-2) 1 (k'' + 2)).natAbs > 0 := by
              have h := hgt (k'' + 2) (by omega); simp at h; omega
            have hXk1_pos : 2 * (Atilde d (-2) 1 (k'' + 3)).natAbs > 0 := by
              have h := hgt (k'' + 3) (by omega); simp at h; omega
            have hlog_st := log_le_of_nat_le (R := R) (Nat.pow_pos hXk_pos) hst
            rw [log_ofNatR_pow hXk_pos d, log_mul_nat (by decide : 2 > 0) hXk1_pos] at hlog_st
            have hd_ih := mul_le_mul_of_nonneg_left' (ofNatR_nonneg d) ih'
            have hcomb := RealLogField.le_trans hd_ih hlog_st
            -- Subtract `log 2` from both sides:
            have hsub := add_le_add_right' hcomb (-(RealLogField.log (ofNatR (R := R) 2)))
            have hrhs : RealLogField.log (ofNatR (R := R) 2) +
                        RealLogField.log (ofNatR (2 * (Atilde d (-2) 1 (k'' + 3)).natAbs)) +
                        -(RealLogField.log (ofNatR 2)) =
                        RealLogField.log (ofNatR (2 * (Atilde d (-2) 1 (k'' + 3)).natAbs)) := by
              have e : (RealLogField.log (ofNatR (R := R) 2) +
                        RealLogField.log (ofNatR (2 * (Atilde d (-2) 1 (k'' + 3)).natAbs))) +
                       -(RealLogField.log (ofNatR 2)) =
                       RealLogField.log (ofNatR (2 * (Atilde d (-2) 1 (k'' + 3)).natAbs)) +
                       (RealLogField.log (ofNatR 2) + -(RealLogField.log (ofNatR 2))) := by ac_rfl
              rw [e, RealLogField.add_neg_cancel, add_zero']
            rw [hrhs] at hsub
            have hlhs : ofNatR (R := R) d *
                        (ofNatR (d ^ (k'' + 2 - 2)) * RealLogField.log (ofNatR (2 ^ d - 2)) -
                         ofNatR (d ^ (k'' + 2 - 2) - 1) / ofNatR (d - 1) * RealLogField.log (ofNatR 2)) +
                        -(RealLogField.log (ofNatR 2)) =
                        ofNatR (d ^ (k'' + 3 - 2)) * RealLogField.log (ofNatR (2 ^ d - 2)) -
                        ofNatR (d ^ (k'' + 3 - 2) - 1) / ofNatR (d - 1) * RealLogField.log (ofNatR 2) := by
              rw [mul_sub', ← RealLogField.mul_assoc, ← ofNatR_mul]
              have hexp1 : d * d ^ (k'' + 2 - 2) = d ^ (k'' + 3 - 2) := by
                have : k'' + 3 - 2 = (k'' + 2 - 2) + 1 := by omega
                rw [this, Nat.pow_succ, Nat.mul_comm]
              rw [hexp1, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.add_assoc]
              congr 1
              rw [← neg_add']
              congr 1
              have hcoeff : ofNatR (R := R) d * (ofNatR (d ^ (k'' + 2 - 2) - 1) / ofNatR (d - 1)) + 1 =
                            ofNatR (d ^ (k'' + 3 - 2) - 1) / ofNatR (d - 1) := by
                have hdm1_pos : (0 : R) < ofNatR (d - 1) := ofNatR_pos (by omega)
                have hmul : (ofNatR (R := R) d * (ofNatR (d ^ (k'' + 2 - 2) - 1) / ofNatR (d - 1)) + 1) *
                            ofNatR (d - 1) = ofNatR (d ^ (k'' + 3 - 2) - 1) := by
                  rw [right_distrib', RealLogField.one_mul, RealLogField.mul_assoc,
                      div_mul_cancel' (ne_of_gt hdm1_pos), ← ofNatR_mul, ← ofNatR_add]
                  congr 1
                  have hdk1 : d ^ (k'' + 2 - 2) ≥ 1 := Nat.pow_pos (by omega)
                  rw [Nat.mul_sub, Nat.mul_one, hexp1]
                  have hdk2 : d ^ (k'' + 3 - 2) ≥ d := by
                    rw [← hexp1]; exact Nat.le_mul_of_pos_right d hdk1
                  omega
                have hd1 := congrArg (fun t => t / ofNatR (R := R) (d - 1)) hmul
                rwa [mul_div_cancel' (ne_of_gt hdm1_pos)] at hd1
              rw [← RealLogField.mul_assoc, ← hcoeff, right_distrib', RealLogField.one_mul]
            rwa [hlhs] at hsub
    -- Now use `2 * M_n ≥ 2 * (2^(d-1) * |Atilde_{n-1}|^d) = X_{n-1}^d`!
    have hlog_n1 := hlogX (n - 1) (by omega)
    have hXn1_pos : 2 * (Atilde d (-2) 1 (n - 1)).natAbs > 0 := by
      have h := hgt (n - 1) (by omega); simp at h; omega
    have hM_ge : (2 * (Atilde d (-2) 1 (n - 1)).natAbs) ^ d ≤ 2 * M_crit d (-2) 1 n := by
      have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
        have hd1 : (d - 1).succ = d := by omega
        rw [Nat.mul_comm, ← Nat.pow_succ, hd1]
      have hterm : ((-2 : Int) ^ (d - 1) * (Atilde d (-2) 1 (n - 1)) ^ d).natAbs =
                   2 ^ (d - 1) * (Atilde d (-2) 1 (n - 1)).natAbs ^ d := by
        rw [int_natAbs_mul, int_natAbs_pow, int_natAbs_pow]; rfl
      have hle_M : 2 ^ (d - 1) * (Atilde d (-2) 1 (n - 1)).natAbs ^ d ≤ M_crit d (-2) 1 n := by
        rw [← hterm]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      rw [Nat.mul_pow, ← h2d, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 hle_M
    have hlogM := log_le_of_nat_le (R := R) (Nat.pow_pos hXn1_pos) hM_ge
    rw [log_ofNatR_pow hXn1_pos d, log_mul_nat (by decide : 2 > 0) (M_crit_pos (by decide))] at hlogM
    change ofNatR (R := R) d * RealLogField.log (ofNatR (2 * (Atilde d (-2) 1 (n - 1)).natAbs)) ≤
           RealLogField.log (ofNatR 2) + H_crit d (-2) 1 n at hlogM
    have hcomb := RealLogField.le_trans (mul_le_mul_of_nonneg_left' (ofNatR_nonneg d) hlog_n1) hlogM
    have hsub := add_le_add_right' hcomb (-(RealLogField.log (ofNatR (R := R) 2)))
    have hrhs : (RealLogField.log (ofNatR (R := R) 2) + H_crit d (-2) 1 n) + -(RealLogField.log (ofNatR 2)) =
                H_crit d (-2) 1 n := by
      have e : (RealLogField.log (ofNatR (R := R) 2) + H_crit d (-2) 1 n) + -(RealLogField.log (ofNatR 2)) =
               H_crit d (-2) 1 n + (RealLogField.log (ofNatR 2) + -(RealLogField.log (ofNatR 2))) := by ac_rfl
      rw [e, RealLogField.add_neg_cancel, add_zero']
    rw [hrhs] at hsub
    -- Show `d * (d^(n-3) * log(2^d-2) - ((d^(n-3)-1)/(d-1)) log 2) - log 2 ≥ d^(n-2) * (log(2^d-2) - log 2 / (d-1))`!
    -- Indeed `(d*(d^(n-3) - 1) + (d - 1)) / (d - 1) = (d^(n-2) - 1) / (d - 1) ≤ d^(n-2) / (d - 1)`!
    have hlhs_ge : ofNatR (R := R) (d ^ (n - 2)) *
                   (RealLogField.log (ofNatR (2 ^ d - 2)) - RealLogField.log (ofNatR 2) / ofNatR (d - 1)) ≤
                   ofNatR d * (ofNatR (d ^ (n - 1 - 2)) * RealLogField.log (ofNatR (2 ^ d - 2)) -
                               ofNatR (d ^ (n - 1 - 2) - 1) / ofNatR (d - 1) * RealLogField.log (ofNatR 2)) +
                   -(RealLogField.log (ofNatR 2)) := by
      rw [mul_sub', mul_sub', ← RealLogField.mul_assoc, ← ofNatR_mul]
      have hexp1 : d * d ^ (n - 1 - 2) = d ^ (n - 2) := by
        have : n - 2 = (n - 1 - 2) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hexp1, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.add_assoc]
      apply RealLogField.add_le_add_left
      rw [← neg_add']
      apply neg_le_neg'
      have hdm1_pos : (0 : R) < ofNatR (d - 1) := ofNatR_pos (by omega)
      have hcoeff : ofNatR (R := R) d * (ofNatR (d ^ (n - 1 - 2) - 1) / ofNatR (d - 1)) + 1 ≤
                    ofNatR (d ^ (n - 2)) / ofNatR (d - 1) := by
        have hmul : (ofNatR (R := R) d * (ofNatR (d ^ (n - 1 - 2) - 1) / ofNatR (d - 1)) + 1) *
                    ofNatR (d - 1) ≤ ofNatR (d ^ (n - 2)) := by
          rw [right_distrib', RealLogField.one_mul, RealLogField.mul_assoc,
              div_mul_cancel' (ne_of_gt hdm1_pos), ← ofNatR_mul, ← ofNatR_add]
          apply ofNatR_le
          have hdk1 : d ^ (n - 1 - 2) ≥ 1 := Nat.pow_pos (by omega)
          rw [Nat.mul_sub, Nat.mul_one, hexp1]
          have hdk2 : d ^ (n - 2) ≥ d := by rw [← hexp1]; exact Nat.le_mul_of_pos_right d hdk1
          omega
        exact le_div_of_mul_le' hdm1_pos hmul
      have hstep := mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 2 ≥ 1)) hcoeff
      have e1 : (ofNatR (R := R) d * (ofNatR (d ^ (n - 1 - 2) - 1) / ofNatR (d - 1)) + 1) *
                RealLogField.log (ofNatR 2) =
                ofNatR d * (ofNatR (d ^ (n - 1 - 2) - 1) / ofNatR (d - 1) * RealLogField.log (ofNatR 2)) +
                RealLogField.log (ofNatR 2) := by
        rw [right_distrib', RealLogField.one_mul, RealLogField.mul_assoc]
      have e2 : ofNatR (R := R) (d ^ (n - 2)) / ofNatR (d - 1) * RealLogField.log (ofNatR 2) =
                ofNatR (d ^ (n - 2)) * (RealLogField.log (ofNatR 2) / ofNatR (d - 1)) := by
        rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
      rwa [e1, e2] at hstep
    exact RealLogField.le_trans hlhs_ge hsub
  refine ⟨hbranch1, hbranch2, ?_⟩
  -- Universal bound `d^(n-2) * (d - 1) * log 2 ≤ H_n`:
  by_cases h1 : a = 2 ∨ d % 2 = 1
  · have hb1 := hbranch1 h1
    have hlog_ge : ofNatR (R := R) d * RealLogField.log (ofNatR 2) ≤ RealLogField.log (ofNatR (2 ^ d + 2)) := by
      rw [← log_ofNatR_pow (by decide : 2 > 0) d]
      exact log_le_of_nat_le (Nat.pow_pos (by decide)) (by omega)
    have hs1 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg (d ^ (n - 2))) hlog_ge
    have hge_diff : ofNatR (R := R) (d ^ (n - 2) * (d - 1)) * RealLogField.log (ofNatR 2) ≤
                    ofNatR (d ^ (n - 2)) * (ofNatR d * RealLogField.log (ofNatR 2)) -
                      RealLogField.log (ofNatR 2) := by
      have hdn2 : d ^ (n - 2) ≥ 1 := Nat.pow_pos (by omega)
      have hle_n : d ^ (n - 2) * (d - 1) + 1 ≤ d ^ (n - 2) * d := by
        rw [Nat.mul_sub, Nat.mul_one]
        have : d ^ (n - 2) * d ≥ d ^ (n - 2) * 3 := Nat.mul_le_mul_left _ hd
        omega
      have hstep := mul_le_mul_of_nonneg_right' (log_nonneg_nat (by decide : 2 ≥ 1)) (ofNatR_le (R := R) hle_n)
      rw [ofNatR_add, ofNatR_one, right_distrib', RealLogField.one_mul] at hstep
      have hrhs_eq : ofNatR (R := R) (d ^ (n - 2) * d) * RealLogField.log (ofNatR 2) =
                     ofNatR (d ^ (n - 2)) * (ofNatR d * RealLogField.log (ofNatR 2)) := by
        rw [ofNatR_mul, RealLogField.mul_assoc]
      rw [hrhs_eq] at hstep
      exact le_sub_of_add_le' hstep
    exact RealLogField.le_trans hge_diff (RealLogField.le_trans (sub_le_sub' hs1 (RealLogField.le_refl _)) hb1)
  · have heven : d % 2 = 0 := by omega
    have ha_m2 : a = -2 := by
      rcases ha with rfl | rfl
      · exact absurd (Or.inl rfl) h1
      · rfl
    have hb2 := hbranch2 ⟨heven, ha_m2⟩
    have hd4 : d ≥ 4 := by omega
    have hpow_nat : 2 ^ ((d - 1) * (d - 1) + 1) ≤ (2 ^ d - 2) ^ (d - 1) := by
      have h74 : 7 * 2 ^ (d - 1) ≤ 4 * (2 ^ d - 2) := by
        have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
          conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.pow_succ, Nat.mul_comm]
        have h8 : 2 ^ (d - 1) ≥ 8 := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 3 ≤ d - 1)
        omega
      have h247 : ∀ k : Nat, k ≥ 3 → 2 * 4 ^ k ≤ 7 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k' ih =>
          by_cases hk3 : k' + 1 = 3
          · rw [hk3]; decide
          · have ih' := ih (by omega)
            rw [Nat.pow_succ 4, Nat.pow_succ 7]
            have h1 : 2 * (4 ^ k' * 4) = (2 * 4 ^ k') * 4 := by grind
            have h2 := Nat.mul_le_mul_right 4 ih'
            have h3 := Nat.mul_le_mul_left (7 ^ k') (by decide : 4 ≤ 7)
            omega
      have hp1 := Nat.pow_le_pow_left h74 (d - 1)
      rw [Nat.mul_pow, Nat.mul_pow] at hp1
      have hstep := Nat.le_trans
        (Nat.mul_le_mul_right ((2 ^ (d - 1)) ^ (d - 1)) (h247 (d - 1) (by omega))) hp1
      have hleft : 2 * 4 ^ (d - 1) * (2 ^ (d - 1)) ^ (d - 1) =
                   4 ^ (d - 1) * 2 ^ ((d - 1) * (d - 1) + 1) := by
        rw [← Nat.pow_mul, Nat.pow_succ 2]; grind
      rw [hleft] at hstep
      exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos (by decide : 4 > 0))
    have hlog_nat := log_le_of_nat_le (R := R) (Nat.pow_pos (by decide : 2 > 0)) hpow_nat
    rw [log_ofNatR_pow (by decide : 2 > 0), log_ofNatR_pow (by
          have : 2 ^ d ≥ 16 := Nat.pow_le_pow_right (by decide : 2 > 0) hd4; omega)] at hlog_nat
    have hdm1_pos : (0 : R) < ofNatR (d - 1) := ofNatR_pos (by omega)
    have hdiv := div_le_of_le_mul' hdm1_pos
      (by rw [RealLogField.mul_comm (RealLogField.log (ofNatR (2 ^ d - 2)))]; exact hlog_nat)
    have hsplit : ofNatR (R := R) ((d - 1) * (d - 1) + 1) * RealLogField.log (ofNatR 2) / ofNatR (d - 1) =
                  ofNatR (d - 1) * RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR 2) / ofNatR (d - 1) := by
      rw [ofNatR_add, ofNatR_mul, ofNatR_one, right_distrib', RealLogField.one_mul, ← div_add_div_same]
      congr 1
      have e : ofNatR (R := R) (d - 1) * ofNatR (d - 1) * RealLogField.log (ofNatR 2) =
               (ofNatR (d - 1) * RealLogField.log (ofNatR 2)) * ofNatR (d - 1) := by ac_rfl
      rw [e, mul_div_cancel' (ne_of_gt hdm1_pos)]
    rw [hsplit] at hdiv
    have hsub := le_sub_of_add_le' hdiv
    have hmul := mul_le_mul_of_nonneg_left' (ofNatR_nonneg (d ^ (n - 2))) hsub
    rw [← RealLogField.mul_assoc, ← ofNatR_mul] at hmul
    exact RealLogField.le_trans hmul hb2

end HeightLowerBounds

-- ============================================================================
-- PART 6: PURE-KERNEL `decide` VERIFICATION OF THE 5 MODULAR WITNESSES
-- ============================================================================

/-- Modular iteration `x ↦ (x^d + 1) mod m` starting from `0`. -/
def fMod1 (d m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ((fMod1 d m k) ^ d + 1) % m

def witnessCheck (d n p : Nat) : Bool :=
  isPrimeBool p &&
  decide (d % p != 0) &&
  decide (fMod1 d (p * p) n % p == 0) &&
  decide (fMod1 d (p * p) n != 0) &&
  ((List.range n).all fun k =>
    if k == 0 then true else decide (fMod1 d (p * p) k % p != 0))

/-- **Pure-Kernel `decide` Verification of All 5 Modular Witnesses (`Equation (4.6)`):**
    `(3, 7, 1181), (5, 5, 13), (6, 5, 41), (7, 5, 257), (19, 4, 5)` — ZERO `native_decide`! -/
theorem modular_witnesses_cert :
    witnessCheck 3 7 1181 = true ∧
    witnessCheck 5 5 13 = true ∧
    witnessCheck 6 5 41 = true ∧
    witnessCheck 7 5 257 = true ∧
    witnessCheck 19 4 5 = true := by decide

/-- Bridge: `Atilde d 1 1 k % m = (fMod1 d m k : Int)` for all `k ≥ 1`, `d ≥ 2`, `m ≥ 1`. -/
theorem Atilde_c1_mod_eq_fMod1 {d m : Nat} (hd : d ≥ 2) (hm : m ≥ 1) :
    ∀ k : Nat, k ≥ 1 → (Atilde d 1 1 k).natAbs % m = fMod1 d m k
  | 0, hk => by omega
  | 1, _ => by
    have h0 : (0 : Nat) ^ d = 0 := Nat.zero_pow (by omega)
    simp [Atilde, fMod1, h0]
  | k + 2, _ => by
    have ih := Atilde_c1_mod_eq_fMod1 hd hm (k + 1) (by omega)
    have hpos := (Atilde_pos_and_grow_case1 (d := d) (b := 1) (a := 1) hd (by decide) (by decide) (Or.inl (by decide))).1
    have h1 := hpos (k + 1) (by omega)
    have h2 := hpos (k + 2) (by omega)
    have hrec : Atilde d 1 1 (k + 2) = (Atilde d 1 1 (k + 1)) ^ d + 1 := by
      change (1 : Int) ^ (d - 1) * (Atilde d 1 1 (k + 1)) ^ d + (1 : Int) ^ (d ^ (k + 1) - 1) = _
      rw [Int.one_pow, Int.one_pow, Int.one_mul]
    have hnat_rec : (Atilde d 1 1 (k + 2)).natAbs = (Atilde d 1 1 (k + 1)).natAbs ^ d + 1 := by
      have hp_nn : (Atilde d 1 1 (k + 1)) ^ d ≥ 0 := by
        have aux : ∀ (x : Int), x ≥ 0 → ∀ t : Nat, x ^ t ≥ 0 := by
          intro x hx t; induction t with
          | zero => simp
          | succ t ih' => rw [Int.pow_succ]; exact Int.mul_nonneg ih' hx
        exact aux _ (by omega) d
      have hcast : (((Atilde d 1 1 (k + 1)).natAbs ^ d : Nat) : Int) = (Atilde d 1 1 (k + 1)) ^ d := by
        rw [← int_natAbs_pow]; omega
      omega
    rw [hnat_rec, fMod1, ← ih]
    have hpow_mod : ∀ (t x : Nat), (x % m) ^ t % m = x ^ t % m := by
      intro t x; induction t with
      | zero => simp
      | succ t iht =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, iht, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, ← hpow_mod d (Atilde d 1 1 (k + 1)).natAbs, ← Nat.add_mod]

/-- For odd `d`, `Atilde d (-1) 1 k = Atilde d 1 1 k` identically! -/
theorem Atilde_neg1_eq_pos1_of_odd {d : Nat} (hd : d ≥ 2) (hodd : d % 2 = 1) :
    ∀ k : Nat, Atilde d (-1) 1 k = Atilde d 1 1 k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have hpow : (-1 : Int) ^ (d - 1) = 1 := by
      rw [int_pow_even_natAbs (by omega)]; simp
    change (-1 : Int) ^ (d - 1) * (Atilde d (-1) 1 (k + 1)) ^ d + (1 : Int) ^ (d ^ (k + 1) - 1) =
           (1 : Int) ^ (d - 1) * (Atilde d 1 1 (k + 1)) ^ d + (1 : Int) ^ (d ^ (k + 1) - 1)
    rw [hpow, Int.one_pow, Int.one_pow, Atilde_neg1_eq_pos1_of_odd hd hodd (k + 1)]

/-- Lift any `witnessCheck d n p = true` to an exact order-1 primitive prime divisor `p ∥ A_n, p ∤ d`
    for `c = 1` (all `d ≥ 2`) and `c = -1` (all odd `d ≥ 3`)! -/
theorem witness_gives_order1_ppd {d n p : Nat} {a : Int}
    (hd : d ≥ 2) (hn : n ≥ 2)
    (ha : a = 1 ∨ (d % 2 = 1 ∧ a = -1))
    (hw : witnessCheck d n p = true) :
    HasPrimitivePrimeDiv d a 1 n p ∧ ¬ (p ∣ d) ∧ padicVal (a * Atilde d a 1 n).natAbs p = 1 := by
  unfold witnessCheck at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, beq_iff_eq] at hw
  rcases hw with ⟨⟨⟨⟨hp_bool, hd_nmod⟩, hmod_p⟩, hmod_p2⟩, hprev⟩
  have hp : IsPrime p := (isPrimeBool_iff p).mp hp_bool
  have hp_pos : p ≥ 2 := hp.1
  have hp2_pos : p * p ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have hAt_eq : ∀ k : Nat, (a * Atilde d a 1 k).natAbs = (Atilde d 1 1 k).natAbs := by
    intro k
    rcases ha with rfl | ⟨hodd, rfl⟩
    · simp
    · rw [int_natAbs_mul, Atilde_neg1_eq_pos1_of_odd hd hodd]; simp
  have hAtn_pos : (Atilde d 1 1 n).natAbs > 0 := by
    have hpos := (Atilde_pos_and_grow_case1 (d := d) (b := 1) (a := 1) hd (by decide) (by decide) (Or.inl (by decide))).1 n (by omega)
    omega
  have hbridge_n := Atilde_c1_mod_eq_fMod1 (d := d) (m := p * p) hd hp2_pos n (by omega)
  have hp_dvd_n : p ∣ (Atilde d 1 1 n).natAbs := by
    have h1 : (Atilde d 1 1 n).natAbs % p = ((Atilde d 1 1 n).natAbs % (p * p)) % p :=
      (Nat.mod_mul_right_mod _ p p).symm
    exact Nat.dvd_of_mod_eq_zero (by rw [h1, hbridge_n]; exact hmod_p)
  have hp2_ndvd_n : ¬ (p ^ 2 ∣ (Atilde d 1 1 n).natAbs) := by
    intro hdiv
    rw [Nat.pow_two] at hdiv
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    rw [hbridge_n] at hm
    exact hmod_p2 hm
  have hval1 : padicVal (Atilde d 1 1 n).natAbs p = 1 :=
    padicVal_eq_of_dvd_not_succ hAtn_pos hp (by simpa using hp_dvd_n) hp2_ndvd_n
  have hprim : ∀ k : Nat, 1 ≤ k → k < n → ¬ (p ∣ (Atilde d 1 1 k).natAbs) := by
    intro k hk1 hkn hdiv
    have hk_check := hprev k (List.mem_range.mpr hkn)
    have hk_ne0 : k ≠ 0 := by omega
    simp only [hk_ne0, ↓reduceIte, decide_eq_true_eq] at hk_check
    have hbr := Atilde_c1_mod_eq_fMod1 (d := d) (m := p * p) hd hp2_pos k hk1
    have h1 : (Atilde d 1 1 k).natAbs % p = ((Atilde d 1 1 k).natAbs % (p * p)) % p :=
      (Nat.mod_mul_right_mod _ p p).symm
    have h0 := Nat.mod_eq_zero_of_dvd hdiv
    rw [h1, hbr] at h0
    exact hk_check h0
  refine ⟨⟨hp, ?_, ?_⟩, ?_, ?_⟩
  · rw [hAt_eq n]; exact hp_dvd_n
  · intro k hk1 hkn; rw [hAt_eq k]; exact hprim k hk1 hkn
  · intro hpd; exact hd_nmod (Nat.mod_eq_zero_of_dvd hpd)
  · rw [hAt_eq n]; exact hval1

-- ============================================================================
-- PART 7: ANALYTIC TAIL INEQUALITIES ON `sDiv d n` AND `log d` (ZERO AXIOMS!)
-- ============================================================================

/-- Helper: distinct powers `d^j` over a nodup list with `j < K` satisfy `(d - 1) * ∑ d^j < d^K`. -/
theorem geometric_sum_distinct_pows {d : Nat} (hd : d ≥ 2) :
    ∀ (K : Nat) (L : List Nat), L.Nodup → (∀ j ∈ L, j < K) →
      (d - 1) * listSum (L.map (fun j => d ^ j)) < d ^ K := by
  intro K
  induction K with
  | zero =>
    intro L _ hall
    cases L with
    | nil => simp [listSum]
    | cons x _ => have := hall x (List.Mem.head _); omega
  | succ K ih =>
    intro L hnd hall
    by_cases hmem : K ∈ L
    · -- Erase `K` from `L`: the remaining list `L'` has all elements `< K`!
      let L' := L.erase K
      have hnd' : L'.Nodup := hnd.erase K
      have hall' : ∀ j ∈ L', j < K := by
        intro j hj
        have hlt : j < K + 1 := hall j (List.mem_of_mem_erase hj)
        have hne : j ≠ K := fun heq => by subst heq; exact List.Nodup.not_mem_erase hnd hj
        omega
      have hsum_eq : listSum (L.map (fun j => d ^ j)) =
                     d ^ K + listSum (L'.map (fun j => d ^ j)) := by
        clear hall hall' hnd' ih
        induction L with
        | nil => cases hmem
        | cons x xs ihx =>
          by_cases hxK : x = K
          · subst hxK; simp [L', List.erase_cons_head, listSum]
          · have hmem_xs : K ∈ xs := by
              rcases List.mem_cons.mp hmem with rfl | htail
              · exact absurd rfl hxK
              · exact htail
            have hbeq : (x == K) = false := beq_false_of_ne hxK
            have ih' := ihx (List.nodup_cons.mp hnd).2 hmem_xs
            simp only [L', List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum] at ih' ⊢
            omega
      have hih := ih L' hnd' hall'
      rw [hsum_eq, Nat.mul_add]
      have hstep : (d - 1) * d ^ K + d ^ K = d ^ (K + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (d ^ K) d, Nat.sub_mul, Nat.one_mul]
        have : d * d ^ K ≥ d ^ K := Nat.le_mul_of_pos_left _ (by omega)
        omega
      omega
    · have hall' : ∀ j ∈ L, j < K := by
        intro j hj
        have hlt := hall j hj
        have hne : j ≠ K := fun heq => hmem (heq ▸ hj)
        omega
      have hih := ih L hnd hall'
      have hpow_le : d ^ K ≤ d ^ (K + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ K)
      omega

private theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ (L : List α), L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs_nd⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f xs hxs_nd (fun a ha b hb => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
    have hxy := hinj y (List.Mem.tail _ hy) x (List.Mem.head _) hyx
    subst hxy; exact hx_not hy

/-- Fundamental geometric upper bound: for ALL `d ≥ 2, n ≥ 2`, `(d - 1) * sDiv d n < d ^ (n / 2)`! -/
theorem sDiv_mul_le_half_pow {d n : Nat} (hd : d ≥ 2) (hn : n ≥ 2) :
    (d - 1) * sDiv d n < d ^ (n / 2) := by
  unfold sDiv
  let Qs := (primeDivisors n).filter (fun q => decide (n / q ≥ 2))
  let Js := Qs.map (fun q => n / q - 1)
  have hQs_nd : Qs.Nodup := (primeDivisors_nodup (by omega)).filter _
  -- Map `q ↦ n / q - 1` is injective on `Qs` (since `q ∣ n` and `n / q ≥ 2` uniquely determines `q = n / (n / q)`)!
  have hJs_nd : Js.Nodup := by
    apply nodup_map_of_inj (fun q => n / q - 1) Qs hQs_nd
    intro q1 hq1 q2 hq2 heq
    have h1 := List.mem_filter.mp hq1
    have h2 := List.mem_filter.mp hq2
    have ⟨hq1P, hq1n⟩ := (mem_primeDivisors_iff (by omega)).mp h1.1
    have ⟨hq2P, hq2n⟩ := (mem_primeDivisors_iff (by omega)).mp h2.1
    have hdiv1 : n / q1 ≥ 2 := of_decide_eq_true h1.2
    have hdiv2 : n / q2 ≥ 2 := of_decide_eq_true h2.2
    have hq_eq : n / q1 = n / q2 := by omega
    have hm1 : q1 * (n / q1) = n := Nat.mul_div_cancel' hq1n
    have hm2 : q2 * (n / q2) = n := Nat.mul_div_cancel' hq2n
    rw [hq_eq] at hm1
    have : q1 * (n / q2) = q2 * (n / q2) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : n / q2 > 0) this
  have hJs_lt : ∀ j ∈ Js, j < n / 2 := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨q, hq, rfl⟩
    have h1 := List.mem_filter.mp hq
    have ⟨hqP, _⟩ := (mem_primeDivisors_iff (by omega)).mp h1.1
    have hq2 : n / q ≥ 2 := of_decide_eq_true h1.2
    have hle : n / q ≤ n / 2 := Nat.div_le_div_left hqP.1 (by decide)
    omega
  have hmap_eq : Qs.map (fun q => d ^ (n / q - 1)) = Js.map (fun j => d ^ j) := by
    simp [Js, List.map_map, Function.comp]
  rw [hmap_eq]
  exact geometric_sum_distinct_pows hd (n / 2) Js hJs_nd hJs_lt

/-- Tail bound for `d = 2, n ≥ 24`: `sDiv 2 n * 2048 ≤ 2 ^ (n - 1)`. -/
theorem sDiv_tail_d2 {n : Nat} (hn : n ≥ 24) : sDiv 2 n * 2048 ≤ 2 ^ (n - 1) := by
  have h := sDiv_mul_le_half_pow (d := 2) (n := n) (by decide) (by omega)
  have h1 : sDiv 2 n < 2 ^ (n / 2) := by omega
  have h2048 : (2048 : Nat) = 2 ^ 11 := by decide
  rw [h2048]
  have hmul := Nat.mul_le_mul_right (2 ^ 11) (Nat.le_of_lt h1)
  rw [← Nat.pow_add] at hmul
  exact Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) (by omega))

/-- Tail bound for `d ≥ 3, n ≥ 18`: `sDiv d n * ((d - 1) * d ^ 8) ≤ d ^ (n - 1)`. -/
theorem sDiv_tail_d3 {d n : Nat} (hd : d ≥ 3) (hn : n ≥ 18) :
    sDiv d n * ((d - 1) * d ^ 8) ≤ d ^ (n - 1) := by
  have h := sDiv_mul_le_half_pow (d := d) (n := n) (by omega) (by omega)
  have hmul : sDiv d n * ((d - 1) * d ^ 8) = ((d - 1) * sDiv d n) * d ^ 8 := by grind
  rw [hmul]
  have h1 := Nat.mul_le_mul_right (d ^ 8) (Nat.le_of_lt h)
  rw [← Nat.pow_add] at h1
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))

/-- Universal bound for `d ≥ 3, n ≥ 4`: `sDiv d n * d ^ 2 ≤ d ^ (n - 1)`. -/
theorem sDiv_le_inv_d_sq {d n : Nat} (hd : d ≥ 3) (hn : n ≥ 4) :
    sDiv d n * d ^ 2 ≤ d ^ (n - 1) := by
  by_cases hn4 : n = 4
  · subst hn4
    have h4 : primeDivisors 4 = [2] := by decide
    unfold sDiv; rw [h4]; simp [listSum]
    have h3 : d ^ 1 * d ^ 2 = d ^ 3 := by rw [← Nat.pow_add]
    exact Nat.le_of_eq (by simpa [Nat.pow_two, Nat.pow_one] using h3)
  · by_cases hn5 : n = 5
    · subst hn5; rw [sDiv_of_prime isPrime_five]; simp
    · have hn6 : n ≥ 6 := by omega
      have h := sDiv_mul_le_half_pow (d := d) (n := n) (by omega) (by omega)
      have hle : sDiv d n ≤ (d - 1) * sDiv d n := Nat.le_mul_of_pos_left _ (by omega)
      have h1 := Nat.mul_le_mul_right (d ^ 2) (Nat.le_trans hle (Nat.le_of_lt h))
      rw [← Nat.pow_add] at h1
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))

/-- Monotonicity of `log d / f(d)` for ALL `d ≥ 21` via `1 + x ≤ exp x` (`ZERO calculus`!):
    for any `c ≥ 0` and `B = A(21) > 0` where `A(d) - B ≥ (d - 21) * (B / 63)` (always holds for
    `d^2 - 1`, `d*(d-1)`, `d^2`, `d^2 - ρ_3`, `d^3 - 1`, `d^3 - ρ_3`), we get `log d / A(d) ≤ log 21 / B`! -/
theorem log_div_mono_ge21 {R : Type} [RealLogField R] {d : Nat} (hd : d ≥ 21)
    {A B : R} (hB : 0 < B) (hA : B ≤ A)
    (hgrowth : B * (ofNatR d - ofNatR 21) ≤ ofNatR 21 * RealLogField.log (ofNatR 21) * (A - B)) :
    RealLogField.log (ofNatR (R := R) d) / A ≤ RealLogField.log (ofNatR 21) / B := by
  have hApos : 0 < A := lt_of_lt_of_le' hB hA
  have h21_pos : (0 : R) < ofNatR 21 := ofNatR_pos (by decide)
  have hlog_step : RealLogField.log (ofNatR (R := R) d) ≤
                   RealLogField.log (ofNatR 21) + (ofNatR d - ofNatR 21) / ofNatR 21 :=
    log_le_log_add_sub_div h21_pos (ofNatR_le hd)
  -- Need `log d * B ≤ log 21 * A`.
  have hcross : RealLogField.log (ofNatR (R := R) d) * B ≤ RealLogField.log (ofNatR 21) * A := by
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' hB) hlog_step
    rw [right_distrib'] at h1
    -- Show `((d - 21)/21) * B ≤ log 21 * (A - B)`:
    have h2 : (ofNatR (R := R) d - ofNatR 21) / ofNatR 21 * B ≤
              RealLogField.log (ofNatR 21) * (A - B) := by
      have hstep : (ofNatR (R := R) d - ofNatR 21) * B ≤
                   RealLogField.log (ofNatR 21) * (A - B) * ofNatR 21 := by
        have e1 : B * (ofNatR (R := R) d - ofNatR 21) = (ofNatR d - ofNatR 21) * B := by ac_rfl
        have e2 : ofNatR (R := R) 21 * RealLogField.log (ofNatR 21) * (A - B) =
                  RealLogField.log (ofNatR 21) * (A - B) * ofNatR 21 := by ac_rfl
        rw [← e1, ← e2]; exact hgrowth
      have hdiv := div_le_of_le_mul' h21_pos hstep
      have e3 : (ofNatR (R := R) d - ofNatR 21) * B / ofNatR 21 =
                (ofNatR d - ofNatR 21) / ofNatR 21 * B := by
        rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
      rwa [← e3]
    have h3 := RealLogField.add_le_add_left h2 (RealLogField.log (ofNatR (R := R) 21) * B)
    have hrhs : RealLogField.log (ofNatR (R := R) 21) * B + RealLogField.log (ofNatR 21) * (A - B) =
                RealLogField.log (ofNatR 21) * A := by
      rw [← RealLogField.left_distrib, RealLogField.add_comm B (A - B), sub_add_cancel']
    rw [hrhs] at h3
    exact RealLogField.le_trans h1 h3
  have hd1 := div_le_div_of_pos_right (RealLogField.mul_pos hApos hB) hcross
  have eL : RealLogField.log (ofNatR (R := R) d) * B / (A * B) =
            RealLogField.log (ofNatR d) / A := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
    have hmul : (RealLogField.log (ofNatR (R := R) d) * B * RealLogField.inv (A * B)) * A =
                RealLogField.log (ofNatR d) := by
      have e : RealLogField.log (ofNatR (R := R) d) * B * RealLogField.inv (A * B) * A =
               RealLogField.log (ofNatR d) * ((A * B) * RealLogField.inv (A * B)) := by ac_rfl
      rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt (RealLogField.mul_pos hApos hB)), mul_one']
    have hdiv := congrArg (fun t => t * RealLogField.inv A) hmul
    rwa [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hApos), mul_one'] at hdiv
  have eR : RealLogField.log (ofNatR (R := R) 21) * A / (A * B) =
            RealLogField.log (ofNatR 21) / B := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
    have hmul : (RealLogField.log (ofNatR (R := R) 21) * A * RealLogField.inv (A * B)) * B =
                RealLogField.log (ofNatR 21) := by
      have e : RealLogField.log (ofNatR (R := R) 21) * A * RealLogField.inv (A * B) * B =
               RealLogField.log (ofNatR 21) * ((A * B) * RealLogField.inv (A * B)) := by ac_rfl
      rw [e, RealLogField.mul_inv_cancel _ (ne_of_gt (RealLogField.mul_pos hApos hB)), mul_one']
    have hdiv := congrArg (fun t => t * RealLogField.inv B) hmul
    rwa [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hB), mul_one'] at hdiv
  rwa [eL, eR] at hd1

/-- Concrete corollary: `log 21 ≥ 3`, hence `21 * log 21 ≥ 63` over any `[RealLogField R]`. -/
theorem log21_ge_three {R : Type} [RealLogField R] :
    ofNatR (R := R) 3 ≤ RealLogField.log (ofNatR 21) := by
  have h1 := (RealLogField.log_ofQ_bounds (R := R) (Q.ofNat 21) (by decide) 7).1
  have h2 : Q.ofNat 3 ≤ logLo (Q.ofNat 21) 7 := by decide
  exact RealLogField.le_trans (RealLogField.ofQ_le_iff.mpr h2) h1

end ArithDynamicsATG
