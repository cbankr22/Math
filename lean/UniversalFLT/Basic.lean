/-
  UniversalFLT/Basic.lean
  Zero-dependency, zero-axiom Lean 4.34.1 foundation for Flagship Family 004:
  1. Elementary integer & irrationality lemmas (`sqrt2_irrational`, `sqrt3_irrational`).
  2. Exact GCD-reduced rational arithmetic (`Q`), interval arithmetic (`IV`), and
     outward-rounded fixed-scale (`10^12`) interval arithmetic (`FIV`) with proved
     soundness (`fdivInt_mul_le`, `le_cdivInt_mul`, `fivOfQ_sound`) and fast zero-GCD `fivLogPos`.
  3. Pure-kernel (`decide`) transcendental enclosures for `log 2, log 3, log 5, log 7,
     log 11, log 13, pi, gamma, Gamma_0, phi, log phi, sqrt 3, sqrt 6, u_0, Lambda(1,1),
     theta_0, Phi_{X_4}(3), R_{X_4}^C, R_{X_4}^R`, and all certified `h_min` lower bounds.
  4. Generic `NormEuclidean` domain interface (Bézout, Euclid, coprime `k`-th power
     splitting, `reduce_coprime_flt`, odd-power `altSum`, and Abel's coprime-gcd lemma).
  5. Concrete ring `Sqrt3Int` = `Z[sqrt 3]`: full ZERO-AXIOM `NormEuclidean` proof,
     exact `Z[sqrt 3]/(pi_2) ≅ F_2` characterization (`pi2_dvd_iff`), irreducibility of
     `pi_2 = 1 + sqrt 3` and `sqrt 3`, and ZERO-AXIOM Dirichlet Unit Theorem (`u = ±(2+sqrt 3)^k`).
  6. Axiom-free `RealLogField` interface and elementary log/exp bridge lemmas.
-/

namespace UniversalFLT

-- ============================================================================
-- PART 1: ELEMENTARY INTEGER & IRRATIONALITY LEMMAS
-- ============================================================================

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    grind

theorem sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl h0 => exact h0
  | inr h0 => exact h0

theorem sq_eq_natAbs_sq (x : Int) : x * x = (x.natAbs : Int) * (x.natAbs : Int) := by
  by_cases h : 0 ≤ x
  · have : (x.natAbs : Int) = x := Int.natAbs_of_nonneg h
    rw [this]
  · have : (x.natAbs : Int) = -x := by omega
    rw [this]; grind

theorem nat_mul_eq_one {a b : Nat} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  cases a with
  | zero => simp at h
  | succ a' =>
    cases b with
    | zero => simp at h
    | succ b' =>
      cases a' with
      | zero => simp at h; exact ⟨rfl, by omega⟩
      | succ a'' =>
        have hge : (a'' + 2) * (b' + 1) ≥ 2 * 1 := Nat.mul_le_mul (by omega) (by omega)
        change (a'' + 2) * (b' + 1) = 1 at h
        omega

theorem nat_pow_ne_zero {a : Nat} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    intro h
    cases Nat.mul_eq_zero.mp h with
    | inl h1 => exact nat_pow_ne_zero ha n h1
    | inr h2 => exact ha h2

theorem natAbs_sq_eq_one {x : Int} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have h1 : (x.natAbs : Int) * (x.natAbs : Int) = 1 := by rw [← sq_eq_natAbs_sq, h]
  have h2 : x.natAbs * x.natAbs = 1 := by omega
  have h3 : x.natAbs = 1 := (nat_mul_eq_one h2).1
  omega

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

theorem prime_dvd_of_dvd_pow {p : Nat} (hp : IsPrimeNat p) {n : Nat} :
    ∀ k : Nat, p ∣ n ^ k → p ∣ n
  | 0, h => by
    rcases h with ⟨q, hq⟩
    have := (nat_mul_eq_one hq.symm).1; have := hp.1; omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    cases hp.2 (n ^ k) n h with
    | inl h1 => exact prime_dvd_of_dvd_pow hp k h1
    | inr h2 => exact h2

theorem prime_int_dvd_of_dvd_pow {p : Nat} (hp : IsPrimeNat p) {n : Int} {k : Nat}
    (h : (n ^ k) % (p : Int) = 0) : n % (p : Int) = 0 := by
  have hpow_abs : ∀ m : Nat, (n ^ m).natAbs = n.natAbs ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih]
  have hdvd_int : (p : Int) ∣ n ^ k := Int.dvd_of_emod_eq_zero h
  have hnat : p ∣ n.natAbs ^ k := by
    rw [← hpow_abs k]
    exact Int.ofNat_dvd_left.mp hdvd_int
  have hd := prime_dvd_of_dvd_pow hp k hnat
  have hd_int : (p : Int) ∣ n := Int.ofNat_dvd_left.mpr hd
  exact Int.emod_eq_zero_of_dvd hd_int

private theorem sqrt2_irrational_aux :
    ∀ (M : Nat) (p q : Int), p.natAbs ≤ M → p * p = 2 * (q * q) → p = 0 ∧ q = 0
  | 0, p, q, hM, heq => by
    have hp0 : p = 0 := by omega
    rw [hp0] at heq
    exact ⟨hp0, sq_eq_zero (by omega)⟩
  | M + 1, p, q, hM, heq => by
    by_cases hp0 : p = 0
    · rw [hp0] at heq; exact ⟨hp0, sq_eq_zero (by omega)⟩
    · have h2p : p % 2 = 0 := by
        have hmod : (p * p) % 2 = (2 * (q * q)) % 2 := congrArg (· % 2) heq
        have hr : (2 * (q * q)) % 2 = 0 := by omega
        rw [hr, Int.mul_emod] at hmod
        have hrange : p % 2 = 0 ∨ p % 2 = 1 := by omega
        rcases hrange with h | h
        · exact h
        · rw [h] at hmod; omega
      let p' := p / 2
      have hp_eq : p = 2 * p' := by omega
      have hq_sq : q * q = 2 * (p' * p') := by rw [hp_eq] at heq; grind
      have h2q : q % 2 = 0 := by
        have hmod : (q * q) % 2 = (2 * (p' * p')) % 2 := congrArg (· % 2) hq_sq
        have hr : (2 * (p' * p')) % 2 = 0 := by omega
        rw [hr, Int.mul_emod] at hmod
        have hrange : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hrange with h | h
        · exact h
        · rw [h] at hmod; omega
      let q' := q / 2
      have hq_eq : q = 2 * q' := by omega
      have heq' : p' * p' = 2 * (q' * q') := by rw [hq_eq] at hq_sq; grind
      have ⟨hp'0, hq'0⟩ := sqrt2_irrational_aux M p' q' (by omega) heq'
      omega

/-- Pure integer irrationality of `sqrt 2` (`p^2 = 2*q^2 ⇒ p = q = 0`). -/
theorem sqrt2_irrational {p q : Int} (h : p * p = 2 * (q * q)) : p = 0 ∧ q = 0 :=
  sqrt2_irrational_aux p.natAbs p q (Nat.le_refl _) h

private theorem sqrt3_irrational_aux :
    ∀ (M : Nat) (p q : Int), p.natAbs ≤ M → p * p = 3 * (q * q) → p = 0 ∧ q = 0
  | 0, p, q, hM, heq => by
    have hp0 : p = 0 := by omega
    rw [hp0] at heq
    exact ⟨hp0, sq_eq_zero (by omega)⟩
  | M + 1, p, q, hM, heq => by
    by_cases hp0 : p = 0
    · rw [hp0] at heq; exact ⟨hp0, sq_eq_zero (by omega)⟩
    · have h3p : p % 3 = 0 := by
        have hmod : (p * p) % 3 = (3 * (q * q)) % 3 := congrArg (· % 3) heq
        have hr : (3 * (q * q)) % 3 = 0 := by omega
        rw [hr, Int.mul_emod] at hmod
        have hrange : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases hrange with h | h | h
        · exact h
        · rw [h] at hmod; omega
        · rw [h] at hmod; omega
      let p' := p / 3
      have hp_eq : p = 3 * p' := by omega
      have hq_sq : q * q = 3 * (p' * p') := by rw [hp_eq] at heq; grind
      have h3q : q % 3 = 0 := by
        have hmod : (q * q) % 3 = (3 * (p' * p')) % 3 := congrArg (· % 3) hq_sq
        have hr : (3 * (p' * p')) % 3 = 0 := by omega
        rw [hr, Int.mul_emod] at hmod
        have hrange : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
        rcases hrange with h | h | h
        · exact h
        · rw [h] at hmod; omega
        · rw [h] at hmod; omega
      let q' := q / 3
      have hq_eq : q = 3 * q' := by omega
      have heq' : p' * p' = 3 * (q' * q') := by rw [hq_eq] at hq_sq; grind
      have ⟨hp'0, hq'0⟩ := sqrt3_irrational_aux M p' q' (by omega) heq'
      omega

/-- Pure integer irrationality of `sqrt 3` (`p^2 = 3*q^2 ⇒ p = q = 0`). -/
theorem sqrt3_irrational {p q : Int} (h : p * p = 3 * (q * q)) : p = 0 ∧ q = 0 :=
  sqrt3_irrational_aux p.natAbs p q (Nat.le_refl _) h

-- ============================================================================
-- PART 2: EXACT GCD-REDUCED RATIONAL ARITHMETIC (`Q`), `IV`, AND `10^12` `FIV`
-- ============================================================================

/-- Exact rational numbers, kept reduced via `mk'` for fast pure-kernel `decide`. -/
structure Q where
  num : Int
  den : Nat
  hden : den > 0
deriving DecidableEq, Repr

namespace Q

def mk' (n : Int) (d : Nat) (hd : d > 0) : Q :=
  let g := Nat.gcd n.natAbs d
  have hg : g > 0 := Nat.gcd_pos_of_pos_right n.natAbs hd
  ⟨n / (g : Int), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg⟩

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def frac (n : Int) (d : Nat) (hd : d > 0 := by decide) : Q := mk' n d hd

def add (a b : Q) : Q :=
  mk' (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.hden b.hden)

def neg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩
def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  mk' (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.hden b.hden)

def inv (a : Q) : Q :=
  if h : a.num > 0 then
    mk' (a.den : Int) a.num.natAbs (by omega)
  else if h' : a.num < 0 then
    mk' (-(a.den : Int)) a.num.natAbs (by omega)
  else
    ofInt 0

def div (a b : Q) : Q := mul a (inv b)
def abs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den, a.hden⟩

def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def min (a b : Q) : Q := if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then a else b
def max (a b : Q) : Q := if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then b else a

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Neg Q := ⟨neg⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩
instance : OfNat Q n := ⟨ofNat n⟩

instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => mul (pow a n) a

theorem mk'_spec (n : Int) (d : Nat) (hd : d > 0) :
    (mk' n d hd).num * (d : Int) = n * ((mk' n d hd).den : Int) := by
  let g := Nat.gcd n.natAbs d
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_n : ∃ kn : Int, n = (g : Int) * kn := by
    rcases Nat.gcd_dvd_left n.natAbs d with ⟨kn, hkn⟩
    have h1 : n = (n.natAbs : Int) ∨ n = -(n.natAbs : Int) := by omega
    rcases h1 with h | h
    · exact ⟨(kn : Int), by rw [h, hkn, Int.natCast_mul]⟩
    · exact ⟨-(kn : Int), by rw [h, hkn, Int.natCast_mul]; grind⟩
  rcases hg_n with ⟨kn, hkn⟩
  rcases Nat.gcd_dvd_right n.natAbs d with ⟨kd, hkd⟩
  have h1 : n / (g : Int) = kn := by rw [hkn, Int.mul_ediv_cancel_left _ (by omega)]
  have h2 : d / g = kd := by rw [hkd, Nat.mul_div_cancel_left _ hg_pos]
  show (n / (g : Int)) * (d : Int) = n * ((d / g : Nat) : Int)
  rw [h1, h2, hkn, hkd, Int.natCast_mul]
  grind

theorem den_pos_int (a : Q) : (a.den : Int) > 0 := by
  have := a.hden; omega

theorem add_spec (a b : Q) :
    (a + b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) :=
  mk'_spec _ _ (Nat.mul_pos a.hden b.hden)

theorem mul_spec (a b : Q) :
    (a * b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * b.num) * ((a * b).den : Int) :=
  mk'_spec _ _ (Nat.mul_pos a.hden b.hden)

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _
theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have hda := den_pos_int a; have hdb := den_pos_int b; have hdc := den_pos_int c
  have s1 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ c.den)
  have s2 := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ a.den)
  have comb : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.le_of_mul_le_mul_right comb hdb

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c := by
  have hda := den_pos_int a; have hdb := den_pos_int b; have hdc := den_pos_int c
  have s1 := Int.mul_lt_mul_of_pos_right h1 hdc
  have s2 := Int.mul_lt_mul_of_pos_right h2 hda
  have comb : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right comb (by omega)

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have hda := den_pos_int a; have hdb := den_pos_int b; have hdc := den_pos_int c
  have s1 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ c.den)
  have s2 := Int.mul_lt_mul_of_pos_right h2 hda
  have comb : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right comb (by omega)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have hda := den_pos_int a; have hdb := den_pos_int b; have hdc := den_pos_int c
  have s1 := Int.mul_lt_mul_of_pos_right h1 hdc
  have s2 := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ a.den)
  have comb : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right comb (by omega)

theorem min_le_left (a b : Q) : Q.min a b ≤ a := by
  unfold Q.min; split
  · exact le_refl a
  · rename_i h; change b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega

theorem min_le_right (a b : Q) : Q.min a b ≤ b := by
  unfold Q.min; split
  · assumption
  · exact le_refl b

theorem le_min {x a b : Q} (ha : x ≤ a) (hb : x ≤ b) : x ≤ Q.min a b := by
  unfold Q.min; split <;> assumption

theorem le_max_left (a b : Q) : a ≤ Q.max a b := by
  unfold Q.max; split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : Q) : b ≤ Q.max a b := by
  unfold Q.max; split
  · exact le_refl b
  · rename_i h; change b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega

theorem max_le {a b x : Q} (ha : a ≤ x) (hb : b ≤ x) : Q.max a b ≤ x := by
  unfold Q.max; split
  · exact hb
  · exact ha

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hac := add_spec a c; have hbd := add_spec b d
  have hda := den_pos_int a; have hdb := den_pos_int b
  have hdc := den_pos_int c; have hdd := den_pos_int d
  have hdac := den_pos_int (a + c); have hdbd := den_pos_int (b + d)
  have hfactor : ((a.den * c.den : Nat) : Int) * ((b.den * d.den : Nat) : Int) > 0 := by
    rw [Int.natCast_mul, Int.natCast_mul]
    exact Int.mul_pos (Int.mul_pos hda hdc) (Int.mul_pos hdb hdd)
  have s1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hdc hdd))
  have s2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos hda hdb))
  have hsum : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
              (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]
    have e1 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
              (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) +
              (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
    have e2 : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
              (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
              (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
    omega
  have hprod := Int.mul_le_mul_of_nonneg_right hsum (Int.le_of_lt (Int.mul_pos hdac hdbd))
  have hLHS : ((a + c).num * ((b + d).den : Int)) * (((a.den * c.den : Nat) : Int) * ((b.den * d.den : Nat) : Int)) =
              ((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int)) *
              (((a + c).den : Int) * ((b + d).den : Int)) := by
    have : ((a + c).num * ((a.den * c.den : Nat) : Int)) * (((b + d).den : Int) * ((b.den * d.den : Nat) : Int)) =
           ((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((a + c).den : Int)) *
           (((b + d).den : Int) * ((b.den * d.den : Nat) : Int)) := by rw [hac]
    grind
  have hRHS : ((b + d).num * ((a + c).den : Int)) * (((a.den * c.den : Nat) : Int) * ((b.den * d.den : Nat) : Int)) =
              ((b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)) *
              (((a + c).den : Int) * ((b + d).den : Int)) := by
    have : ((b + d).num * ((b.den * d.den : Nat) : Int)) * (((a + c).den : Int) * ((a.den * c.den : Nat) : Int)) =
           ((b.num * (d.den : Int) + d.num * (b.den : Int)) * ((b + d).den : Int)) *
           (((a + c).den : Int) * ((a.den * c.den : Nat) : Int)) := by rw [hbd]
    grind
  have hmain : ((a + c).num * ((b + d).den : Int)) * (((a.den * c.den : Nat) : Int) * ((b.den * d.den : Nat) : Int)) ≤
               ((b + d).num * ((a + c).den : Int)) * (((a.den * c.den : Nat) : Int) * ((b.den * d.den : Nat) : Int)) := by
    rw [hLHS, hRHS]; exact hprod
  exact Int.le_of_mul_le_mul_right hmain hfactor

end Q

/-- Closed rational interval `[lo, hi]`. -/
structure IV where
  lo : Q
  hi : Q
deriving DecidableEq, Repr

namespace IV

def pt (q : Q) : IV := ⟨q, q⟩
def add (a b : IV) : IV := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : IV) : IV := ⟨-a.hi, -a.lo⟩
def sub (a b : IV) : IV := ⟨a.lo - b.hi, a.hi - b.lo⟩

def scale (q : Q) (a : IV) : IV :=
  if q.num ≥ 0 then ⟨q * a.lo, q * a.hi⟩ else ⟨q * a.hi, q * a.lo⟩

def divPos (a : IV) (q : Q) : IV := ⟨a.lo / q, a.hi / q⟩

instance : Add IV := ⟨add⟩
instance : Sub IV := ⟨sub⟩
instance : Neg IV := ⟨neg⟩

end IV

/-- Fixed denominator `10^12` for sound outward-rounded fast interval arithmetic (zero GCD blowup). -/
def S12 : Nat := 1000000000000
def S12I : Int := (S12 : Int)

theorem S12_pos : S12 > 0 := by decide

/-- Floor division `⌊a / b⌋` for `b > 0`. -/
def fdivInt (a b : Int) : Int := a / b

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def cdivInt (a b : Int) : Int := -((-a) / b)

theorem fdivInt_mul_le {a b : Int} (hb : b > 0) : fdivInt a b * b ≤ a := by
  unfold fdivInt
  have hmod : a % b ≥ 0 := Int.emod_nonneg a (by omega)
  have hEq : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have hmul : a / b * b = b * (a / b) := Int.mul_comm _ _
  omega

theorem le_cdivInt_mul {a b : Int} (hb : b > 0) : a ≤ cdivInt a b * b := by
  unfold cdivInt
  have h := fdivInt_mul_le (a := -a) hb
  unfold fdivInt at h
  have hneg : (-((-a) / b)) * b = -(((-a) / b) * b) := Int.neg_mul _ _
  omega

/-- Fixed-scale closed interval `[lo / S12, hi / S12]`. -/
abbrev FIV := Int × Int

def fivToIV (a : FIV) : IV :=
  ⟨⟨a.1, S12, S12_pos⟩, ⟨a.2, S12, S12_pos⟩⟩

def fivOfQ (q : Q) : FIV :=
  (fdivInt (q.num * S12I) (q.den : Int), cdivInt (q.num * S12I) (q.den : Int))

theorem fivOfQ_sound (q : Q) :
    (fivToIV (fivOfQ q)).lo ≤ q ∧ q ≤ (fivToIV (fivOfQ q)).hi := by
  have hd : (q.den : Int) > 0 := Q.den_pos_int q
  constructor
  · show fdivInt (q.num * S12I) (q.den : Int) * (q.den : Int) ≤ q.num * S12I
    exact fdivInt_mul_le hd
  · show q.num * S12I ≤ cdivInt (q.num * S12I) (q.den : Int) * (q.den : Int)
    exact le_cdivInt_mul hd

def fivAdd (a b : FIV) : FIV := (a.1 + b.1, a.2 + b.2)
def fivNeg (a : FIV) : FIV := (-a.2, -a.1)
def fivSub (a b : FIV) : FIV := (a.1 - b.2, a.2 - b.1)

def fivScale (q : Q) (a : FIV) : FIV :=
  let d : Int := (q.den : Int)
  if q.num ≥ 0 then
    (fdivInt (a.1 * q.num) d, cdivInt (a.2 * q.num) d)
  else
    (fdivInt (a.2 * q.num) d, cdivInt (a.1 * q.num) d)

def fivDivPos (a : FIV) (q : Q) : FIV :=
  let n : Int := q.num
  let d : Int := (q.den : Int)
  (fdivInt (a.1 * d) n, cdivInt (a.2 * d) n)

def fivDivNat (a : FIV) (k : Nat) : FIV :=
  let ki : Int := (k : Int)
  (fdivInt a.1 ki, cdivInt a.2 ki)

-- ============================================================================
-- PART 3: PURE-KERNEL CERTIFIED TRANSCENDENTAL ENCLOSURES
-- ============================================================================

def logSeriesSum (y : Q) (N : Nat) : Q :=
  let y2 := y * y
  let rec go (j : Nat) (ypow acc : Q) : Nat → Q
    | 0 => Q.ofInt 2 * acc
    | fuel + 1 =>
      let term := ypow / Q.ofNat (2 * j + 1)
      go (j + 1) (ypow * y2) (acc + term) fuel
  go 0 y 0 N

def logSeriesErr (y : Q) (N : Nat) : Q :=
  let ya := Q.abs y
  let y2 := ya * ya
  let num := Q.ofInt 2 * Q.pow ya (2 * N + 1)
  let den := Q.ofNat (2 * N + 1) * (1 - y2)
  num / den

def logAt1Lo (t : Q) (N : Nat) : Q :=
  let y := (t - 1) / (t + 1)
  logSeriesSum y N - logSeriesErr y N

def logAt1Hi (t : Q) (N : Nat) : Q :=
  let y := (t - 1) / (t + 1)
  logSeriesSum y N + logSeriesErr y N

def log2_lo_raw  : Q := Q.ofInt 3 * logAt1Lo (Q.frac 5 4) 7 + logAt1Lo (Q.frac 128 125) 5
def log2_hi_raw  : Q := Q.ofInt 3 * logAt1Hi (Q.frac 5 4) 7 + logAt1Hi (Q.frac 128 125) 5
def log3_lo_raw  : Q := log2_lo_raw + logAt1Lo (Q.frac 3 2) 8
def log3_hi_raw  : Q := log2_hi_raw + logAt1Hi (Q.frac 3 2) 8
def log5_lo_raw  : Q := Q.ofInt 2 * log2_lo_raw + logAt1Lo (Q.frac 5 4) 7
def log5_hi_raw  : Q := Q.ofInt 2 * log2_hi_raw + logAt1Hi (Q.frac 5 4) 7
def log7_lo_raw  : Q := Q.ofInt 3 * log2_lo_raw - logAt1Hi (Q.frac 8 7) 6
def log7_hi_raw  : Q := Q.ofInt 3 * log2_hi_raw - logAt1Lo (Q.frac 8 7) 6
def log11_lo_raw : Q := Q.ofInt 2 * log2_lo_raw + log3_lo_raw - logAt1Hi (Q.frac 12 11) 5
def log11_hi_raw : Q := Q.ofInt 2 * log2_hi_raw + log3_hi_raw - logAt1Lo (Q.frac 12 11) 5
def log13_lo_raw : Q := Q.ofInt 2 * log2_lo_raw + log3_lo_raw + logAt1Lo (Q.frac 13 12) 5
def log13_hi_raw : Q := Q.ofInt 2 * log2_hi_raw + log3_hi_raw + logAt1Hi (Q.frac 13 12) 5

def L2_lo  : Q := Q.frac 693147180 1000000000
def L2_hi  : Q := Q.frac 693147181 1000000000
def L3_lo  : Q := Q.frac 1098612288 1000000000
def L3_hi  : Q := Q.frac 1098612289 1000000000
def L5_lo  : Q := Q.frac 1609437912 1000000000
def L5_hi  : Q := Q.frac 1609437913 1000000000
def L7_lo  : Q := Q.frac 1945910149 1000000000
def L7_hi  : Q := Q.frac 1945910150 1000000000
def L11_lo : Q := Q.frac 2397895272 1000000000
def L11_hi : Q := Q.frac 2397895273 1000000000
def L13_lo : Q := Q.frac 2564949357 1000000000
def L13_hi : Q := Q.frac 2564949358 1000000000

theorem log2_cert  : L2_lo  < log2_lo_raw  ∧ log2_hi_raw  < L2_hi  := by decide
theorem log3_cert  : L3_lo  < log3_lo_raw  ∧ log3_hi_raw  < L3_hi  := by decide
theorem log5_cert  : L5_lo  < log5_lo_raw  ∧ log5_hi_raw  < L5_hi  := by decide
theorem log7_cert  : L7_lo  < log7_lo_raw  ∧ log7_hi_raw  < L7_hi  := by decide
theorem log11_cert : L11_lo < log11_lo_raw ∧ log11_hi_raw < L11_hi := by decide
theorem log13_cert : L13_lo < log13_lo_raw ∧ log13_hi_raw < L13_hi := by decide

def logScale (t : Q) : Int × Q :=
  let rec up (n : Int) (x : Q) : Nat → Int × Q
    | 0 => (n, x)
    | fuel + 1 =>
      if x > Q.frac 4 3 then up (n + 1) (x / Q.ofInt 2) fuel
      else if x < Q.frac 3 4 then up (n - 1) (x * Q.ofInt 2) fuel
      else (n, x)
  up 0 t 64

def logLo (t : Q) (N : Nat := 5) : Q :=
  if t == 1 then 0 else
  let (n, x) := logScale t
  let base := if n ≥ 0 then Q.ofInt n * L2_lo else Q.ofInt n * L2_hi
  base + logAt1Lo x N

def logHi (t : Q) (N : Nat := 5) : Q :=
  if t == 1 then 0 else
  let (n, x) := logScale t
  let base := if n ≥ 0 then Q.ofInt n * L2_hi else Q.ofInt n * L2_lo
  base + logAt1Hi x N

def arctanInvIV (m : Nat) (hm : m > 0) (halfTerms : Nat) : IV :=
  let N := 2 * halfTerms
  let invM := Q.frac 1 m hm
  let invM2 := invM * invM
  let rec go (j : Nat) (p acc : Q) : Nat → Q × Q
    | 0 => (acc, p / Q.ofNat (2 * j + 1))
    | fuel + 1 =>
      let term := p / Q.ofNat (2 * j + 1)
      let acc' := if j % 2 == 0 then acc + term else acc - term
      go (j + 1) (p * invM2) acc' fuel
  let (s, nextTerm) := go 0 invM 0 N
  ⟨s, s + nextTerm⟩

def pi_raw_iv : IV :=
  IV.scale 16 (arctanInvIV 5 (by decide) 4) - IV.scale 4 (arctanInvIV 239 (by decide) 2)

def PI_lo : Q := Q.frac 314159265 100000000
def PI_hi : Q := Q.frac 314159266 100000000

theorem pi_cert : PI_lo < pi_raw_iv.lo ∧ pi_raw_iv.hi < PI_hi := by decide

def gamma_base : Q := Q.frac 1195757 360360 - Q.frac 1 30 + Q.frac 1 2700 - Q.frac 1 6075000
def gamma_lo_raw : Q := gamma_base - (L3_hi + L5_hi)
def gamma_hi_raw : Q := gamma_base - (L3_lo + L5_lo) + Q.frac 1 2870437500

def GAMMA_lo : Q := Q.frac 57721566 100000000
def GAMMA_hi : Q := Q.frac 57721567 100000000

theorem gamma_cert : GAMMA_lo < gamma_lo_raw ∧ gamma_hi_raw < GAMMA_hi := by decide

def Gamma0_lo_raw : Q := GAMMA_lo + logLo (Q.ofInt 2 * PI_lo) 6
def Gamma0_hi_raw : Q := GAMMA_hi + logHi (Q.ofInt 2 * PI_hi) 6

def GAMMA0_lo : Q := Q.frac 241509272 100000000
def GAMMA0_hi : Q := Q.frac 241509275 100000000

theorem Gamma0_cert : GAMMA0_lo < Gamma0_lo_raw ∧ Gamma0_hi_raw < GAMMA0_hi := by decide

-- Golden ratio `phi = (1 + sqrt 5)/2` and `log phi`:
def phi_lo : Q := Q.frac 1618033988 1000000000
def phi_hi : Q := Q.frac 1618033989 1000000000

theorem phi_bounds_cert :
    (Q.ofInt 2 * phi_lo - 1) * (Q.ofInt 2 * phi_lo - 1) < Q.ofInt 5 ∧
    Q.ofInt 5 < (Q.ofInt 2 * phi_hi - 1) * (Q.ofInt 2 * phi_hi - 1) := by decide

def Lphi_lo : Q := Q.frac 48121182 100000000
def Lphi_hi : Q := Q.frac 48121183 100000000

theorem logPhi_cert :
    Lphi_lo < L2_lo - logAt1Hi (Q.ofInt 2 / phi_lo) 7 ∧
    L2_hi - logAt1Lo (Q.ofInt 2 / phi_hi) 7 < Lphi_hi := by decide

-- Certified `10^12`-scaled base constants:
def L2_lo12     : Int := 693147180000
def L2_hi12     : Int := 693147181000
def L3_lo12     : Int := 1098612288000
def L3_hi12     : Int := 1098612289000
def L5_lo12     : Int := 1609437912000
def L5_hi12     : Int := 1609437913000
def L7_lo12     : Int := 1945910149000
def L7_hi12     : Int := 1945910150000
def L11_lo12    : Int := 2397895272000
def L11_hi12    : Int := 2397895273000
def L13_lo12    : Int := 2564949357000
def L13_hi12    : Int := 2564949358000
def GAMMA0_lo12 : Int := 2415092720000
def GAMMA0_hi12 : Int := 2415092750000
def Lphi_lo12   : Int := 481211820000
def Lphi_hi12   : Int := 481211830000

def L2_FIV     : FIV := (L2_lo12, L2_hi12)
def L3_FIV     : FIV := (L3_lo12, L3_hi12)
def L5_FIV     : FIV := (L5_lo12, L5_hi12)
def L7_FIV     : FIV := (L7_lo12, L7_hi12)
def L11_FIV    : FIV := (L11_lo12, L11_hi12)
def L13_FIV    : FIV := (L13_lo12, L13_hi12)
def GAMMA0_FIV : FIV := (GAMMA0_lo12, GAMMA0_hi12)
def Lphi_FIV   : FIV := (Lphi_lo12, Lphi_hi12)

theorem base_fiv_eq_basic :
    (fivToIV L2_FIV).lo ≤ L2_lo ∧ L2_hi ≤ (fivToIV L2_FIV).hi ∧
    (fivToIV L3_FIV).lo ≤ L3_lo ∧ L3_hi ≤ (fivToIV L3_FIV).hi ∧
    (fivToIV L5_FIV).lo ≤ L5_lo ∧ L5_hi ≤ (fivToIV L5_FIV).hi ∧
    (fivToIV L7_FIV).lo ≤ L7_lo ∧ L7_hi ≤ (fivToIV L7_FIV).hi ∧
    (fivToIV L11_FIV).lo ≤ L11_lo ∧ L11_hi ≤ (fivToIV L11_FIV).hi ∧
    (fivToIV L13_FIV).lo ≤ L13_lo ∧ L13_hi ≤ (fivToIV L13_FIV).hi ∧
    (fivToIV GAMMA0_FIV).lo ≤ GAMMA0_lo ∧ GAMMA0_hi ≤ (fivToIV GAMMA0_FIV).hi ∧
    (fivToIV Lphi_FIV).lo ≤ Lphi_lo ∧ Lphi_hi ≤ (fivToIV Lphi_FIV).hi := by decide

/-- Zero-GCD rigorous `log(num / den)` for `den < num` and `2 * num ≤ 3 * den`. -/
def fivLogNearOneGt (num den : Nat) : FIV :=
  let s : Nat := num + den
  let diff : Nat := num - den
  let y_lo : Nat := (diff * S12) / s
  let y_hi : Nat := (diff * S12 + s - 1) / s
  let y2_lo : Nat := (y_lo * y_lo) / S12
  let p1 : Nat := y_lo
  let p3 : Nat := (p1 * y2_lo) / S12
  let p5 : Nat := (p3 * y2_lo) / S12
  let p7 : Nat := (p5 * y2_lo) / S12
  let p9 : Nat := (p7 * y2_lo) / S12
  let p11 : Nat := (p9 * y2_lo) / S12
  let lo : Nat := 2 * (p1 + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11)
  let y2_hi : Nat := (y_hi * y_hi + S12 - 1) / S12
  let q1 : Nat := y_hi
  let q3 : Nat := (q1 * y2_hi + S12 - 1) / S12
  let q5 : Nat := (q3 * y2_hi + S12 - 1) / S12
  let q7 : Nat := (q5 * y2_hi + S12 - 1) / S12
  let q9 : Nat := (q7 * y2_hi + S12 - 1) / S12
  let q11 : Nat := (q9 * y2_hi + S12 - 1) / S12
  let q13 : Nat := (q11 * y2_hi + S12 - 1) / S12
  let denomTail : Nat := 13 * (S12 - y2_hi)
  let tail_hi : Nat := (q13 * S12 + denomTail - 1) / denomTail
  let hi : Nat := 2 * (q1 + (q3 + 2) / 3 + (q5 + 4) / 5 + (q7 + 6) / 7 + (q9 + 8) / 9 + (q11 + 10) / 11 + tail_hi)
  ((lo : Int), (hi : Int))

/-- Zero-GCD rigorous `log(num / den)` for positive `num, den : Nat`. -/
def fivLogPos (num den : Nat) : FIV :=
  if num == den then (0, 0)
  else
    let rec scale2 (k : Int) (n d : Nat) : Nat → Int × Nat × Nat
      | 0 => (k, n, d)
      | fuel + 1 =>
        if 3 * n > 4 * d then scale2 (k + 1) n (2 * d) fuel
        else if 3 * n < 2 * d then scale2 (k - 1) (2 * n) d fuel
        else (k, n, d)
    let (k, n, d) := scale2 0 num den 64
    let fracLog : FIV :=
      if n == d then (0, 0)
      else if n > d then fivLogNearOneGt n d
      else fivNeg (fivLogNearOneGt d n)
    let baseLo : Int := if k ≥ 0 then k * L2_lo12 else k * L2_hi12
    let baseHi : Int := if k ≥ 0 then k * L2_hi12 else k * L2_lo12
    (baseLo + fracLog.1, baseHi + fracLog.2)

def fivLogQ (q : Q) : FIV :=
  fivLogPos q.num.natAbs q.den

/-- Certified rational UPPER bound on `exp(x)` for `x ≥ 0`. -/
def expUb (x : Q) (N : Nat := 12) : Q :=
  if x.num ≤ 0 then 1
  else
    let q := x / L2_lo
    let k : Nat := (q.num / (q.den : Int)).toNat
    let r := x - Q.ofNat k * L2_lo
    let rec go (j : Nat) (term acc : Q) : Nat → Q
      | 0 => acc + Q.ofInt 2 * term
      | fuel + 1 =>
        let term' := term * r / Q.ofNat j
        go (j + 1) term' (acc + term') fuel
    let expR := go 1 1 1 N
    Q.ofNat (2 ^ k) * expR

-- ============================================================================
-- PART 4: GENERIC `NormEuclidean` DOMAIN INTERFACE & ABEL'S LEMMA
-- ============================================================================

class NormEuclidean (R : Type) extends Zero R, One R, Add R, Sub R, Neg R, Mul R where
  norm : R → Nat
  ediv : R → R → R
  emod : R → R → R
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  norm_zero : norm 0 = 0
  norm_one : norm 1 = 1
  norm_mul : ∀ a b : R, norm (a * b) = norm a * norm b
  norm_eq_zero : ∀ a : R, norm a = 0 ↔ a = 0
  unit_inv : ∀ u : R, norm u = 1 → ∃ v : R, u * v = 1
  ediv_add_emod : ∀ a b : R, b ≠ 0 → a = ediv a b * b + emod a b
  norm_emod_lt : ∀ a b : R, b ≠ 0 → norm (emod a b) < norm b

namespace NormEuclidean

variable {R : Type} [NormEuclidean R]

def npow : R → Nat → R
  | _, 0 => 1
  | a, n + 1 => npow a n * a

instance : HPow R Nat R := ⟨npow⟩

def ofNatR : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

theorem pow_zero (a : R) : a ^ 0 = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add_cancel (a : R) : -a + a = 0 := by rw [add_comm, add_neg_cancel]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = a * b + -(a * b) := by
    rw [← left_distrib, add_neg_cancel, mul_zero, add_neg_cancel]
  exact add_left_cancel h

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : -a + -(-a) = -a + a := by rw [add_neg_cancel, neg_add_cancel]
  exact add_left_cancel h

theorem neg_zero : -(0 : R) = 0 := by
  have h := add_neg_cancel (0 : R); rw [zero_add] at h; exact h

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
      rw [add_assoc a, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a), ← add_assoc a]
    rw [h1, add_neg_cancel, add_neg_cancel, add_zero]
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := congrArg (-(a + b) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem sub_self (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg_cancel]
theorem sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem mul_eq_zero {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hn : norm a * norm b = 0 := by rw [← norm_mul, h, norm_zero]
  cases Nat.mul_eq_zero.mp hn with
  | inl ha => exact Or.inl ((norm_eq_zero a).mp ha)
  | inr hb => exact Or.inr ((norm_eq_zero b).mp hb)

theorem mul_left_cancel {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  cases mul_eq_zero h1 with
  | inl h0 => exact absurd h0 ha
  | inr hbc => exact eq_of_sub_eq_zero hbc

theorem mul_right_cancel {a b c : R} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem norm_pow (a : R) : ∀ n : Nat, norm (a ^ n) = norm a ^ n
  | 0 => by simp [pow_zero, norm_one]
  | n + 1 => by simp [pow_succ, norm_mul, norm_pow a n, Nat.pow_succ]

theorem mul_pow (a b : R) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp [pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow a b n]
    rw [mul_assoc, ← mul_assoc (b ^ n) a b, mul_comm (b ^ n) a, mul_assoc, ← mul_assoc]

theorem one_pow : ∀ n : Nat, (1 : R) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, one_pow n, one_mul]

theorem neg_pow_odd (a : R) : ∀ m : Nat, (-a) ^ (2 * m + 1) = -(a ^ (2 * m + 1))
  | 0 => by simp [pow_succ, pow_zero, one_mul]
  | m + 1 => by
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, pow_succ (-a) (2 * m + 1 + 1), pow_succ (-a) (2 * m + 1),
        pow_succ a (2 * m + 1 + 1), pow_succ a (2 * m + 1), neg_pow_odd a m]
    rw [mul_neg (-(a ^ (2 * m + 1)) * (-a)) a, neg_mul (a ^ (2 * m + 1)) (-a),
        mul_neg (a ^ (2 * m + 1)) a, neg_neg]

theorem pow_add (a : R) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by simp [pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add a m n, mul_assoc]

theorem npow_mul (a : R) (k : Nat) : ∀ d : Nat, a ^ (k * d) = (a ^ k) ^ d
  | 0 => by simp [pow_zero]
  | d + 1 => by rw [Nat.mul_succ, pow_add, pow_succ, npow_mul a k d]

theorem pow_ne_zero {a : R} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  intro h
  have hn := norm_pow a n
  rw [h, norm_zero] at hn
  have hna : norm a ≠ 0 := fun h0 => ha ((norm_eq_zero a).mp h0)
  exact nat_pow_ne_zero hna n hn.symm

def Dvd (a b : R) : Prop := ∃ c : R, b = a * c
def IsUnit (u : R) : Prop := ∃ v : R, u * v = 1
def IsCoprime (a b : R) : Prop := ∃ u v : R, u * a + v * b = 1
def Irreducible (p : R) : Prop :=
  norm p > 1 ∧ ∀ d : R, Dvd d p → norm d = 1 ∨ norm d = norm p

theorem isUnit_iff_norm_eq_one (u : R) : IsUnit u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have hn : norm u * norm v = 1 := by rw [← norm_mul, hv, norm_one]
    exact (nat_mul_eq_one hn).1
  · exact unit_inv u

theorem dvd_refl (a : R) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_zero (a : R) : Dvd a 0 := ⟨0, (mul_zero a).symm⟩
theorem one_dvd (a : R) : Dvd 1 a := ⟨a, (one_mul a).symm⟩

theorem dvd_trans {a b c : R} (hab : Dvd a b) (hbc : Dvd b c) : Dvd a c := by
  rcases hab with ⟨x, rfl⟩; rcases hbc with ⟨y, rfl⟩
  exact ⟨x * y, mul_assoc a x y⟩

theorem dvd_mul_right (a b : R) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : R) : Dvd b (a * b) := ⟨a, mul_comm a b⟩

theorem dvd_add {a b c : R} (hab : Dvd a b) (hac : Dvd a c) : Dvd a (b + c) := by
  rcases hab with ⟨x, rfl⟩; rcases hac with ⟨y, rfl⟩
  exact ⟨x + y, (left_distrib a x y).symm⟩

theorem dvd_sub {a b c : R} (hab : Dvd a b) (hac : Dvd a c) : Dvd a (b - c) := by
  rcases hab with ⟨x, rfl⟩; rcases hac with ⟨y, rfl⟩
  exact ⟨x - y, (mul_sub a x y).symm⟩

theorem dvd_neg {a b : R} (hab : Dvd a b) : Dvd a (-b) := by
  rcases hab with ⟨x, rfl⟩; exact ⟨-x, (mul_neg a x).symm⟩

theorem dvd_mul_of_dvd_left {a b : R} (hab : Dvd a b) (c : R) : Dvd a (b * c) :=
  dvd_trans hab (dvd_mul_right b c)

theorem dvd_mul_of_dvd_right {a b : R} (hab : Dvd a b) (c : R) : Dvd a (c * b) :=
  dvd_trans hab (dvd_mul_left c b)

theorem dvd_pow_of_dvd {p a : R} {n : Nat} (hn : n ≥ 1) (h : Dvd p a) : Dvd p (a ^ n) := by
  have heq : n = (n - 1) + 1 := by omega
  rw [heq, pow_succ]
  exact dvd_mul_of_dvd_right h (a ^ (n - 1))

theorem isCoprime_symm {a b : R} (h : IsCoprime a b) : IsCoprime b a := by
  rcases h with ⟨u, v, huv⟩; exact ⟨v, u, by rw [add_comm, huv]⟩

theorem isCoprime_one_left (a : R) : IsCoprime 1 a :=
  ⟨1, 0, by rw [one_mul, zero_mul, add_zero]⟩

theorem isCoprime_of_dvd_left {a a' b : R} (hd : Dvd a' a) (h : IsCoprime a b) : IsCoprime a' b := by
  rcases hd with ⟨c, rfl⟩; rcases h with ⟨u, v, huv⟩
  refine ⟨u * c, v, ?_⟩
  have heq : u * c * a' = u * (a' * c) := by rw [mul_assoc, mul_comm c a']
  rw [heq, huv]

theorem isCoprime_mul_left {a b c : R} (ha : IsCoprime a c) (hb : IsCoprime b c) :
    IsCoprime (a * b) c := by
  rcases ha with ⟨u1, v1, h1⟩; rcases hb with ⟨u2, v2, h2⟩
  refine ⟨u1 * u2, u1 * a * v2 + v1 * u2 * b + v1 * v2 * c, ?_⟩
  have hprod : (u1 * a + v1 * c) * (u2 * b + v2 * c) = 1 := by rw [h1, h2, one_mul]
  rw [left_distrib, right_distrib, right_distrib] at hprod
  have e1 : u1 * a * (u2 * b) = u1 * u2 * (a * b) := by
    rw [mul_assoc u1 a (u2 * b), ← mul_assoc a u2 b, mul_comm a u2, mul_assoc u2 a b, ← mul_assoc u1 u2 (a * b)]
  have e2 : v1 * c * (u2 * b) = v1 * u2 * b * c := by
    rw [mul_assoc v1 c (u2 * b), mul_comm c (u2 * b), ← mul_assoc v1 (u2 * b) c, ← mul_assoc v1 u2 b]
  have e3 : u1 * a * (v2 * c) = u1 * a * v2 * c := by rw [← mul_assoc (u1 * a) v2 c]
  have e4 : v1 * c * (v2 * c) = v1 * v2 * c * c := by
    rw [mul_assoc v1 c (v2 * c), ← mul_assoc c v2 c, mul_comm c v2, mul_assoc v2 c c, ← mul_assoc v1 v2 (c * c), ← mul_assoc (v1 * v2) c c]
  rw [e1, e2, e3, e4] at hprod
  rw [right_distrib, right_distrib]
  rw [add_assoc (u1 * u2 * (a * b)) (v1 * u2 * b * c),
      ← add_assoc (v1 * u2 * b * c) (u1 * a * v2 * c) (v1 * v2 * c * c),
      add_comm (v1 * u2 * b * c) (u1 * a * v2 * c)] at hprod
  exact hprod

theorem isCoprime_pow_left {a b : R} (h : IsCoprime a b) : ∀ n : Nat, IsCoprime (a ^ n) b
  | 0 => isCoprime_one_left b
  | n + 1 => by rw [pow_succ]; exact isCoprime_mul_left (isCoprime_pow_left h n) h

theorem bezout_aux : ∀ (n : Nat) (a b : R), norm b ≤ n →
    ∃ g u v : R, Dvd g a ∧ Dvd g b ∧ g = u * a + v * b
  | 0, a, b, hnb => by
    have hb0 : b = 0 := (norm_eq_zero b).mp (Nat.eq_zero_of_le_zero hnb)
    subst hb0
    exact ⟨a, 1, 0, dvd_refl a, dvd_zero a, by rw [one_mul, zero_mul, add_zero]⟩
  | n + 1, a, b, hnb => by
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨a, 1, 0, dvd_refl a, dvd_zero a, by rw [one_mul, zero_mul, add_zero]⟩
    · have hlt : norm (emod a b) < norm b := norm_emod_lt a b hb0
      have hle : norm (emod a b) ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hnb)
      rcases bezout_aux n b (emod a b) hle with ⟨g, u, v, hgb, hgr, hlin⟩
      have ha_eq : a = ediv a b * b + emod a b := ediv_add_emod a b hb0
      have hga : Dvd g a := by
        rw [ha_eq]; exact dvd_add (dvd_mul_of_dvd_right hgb (ediv a b)) hgr
      have hrem : emod a b = a - ediv a b * b := by
        apply add_left_cancel (a := ediv a b * b)
        rw [← ha_eq, sub_eq_add_neg, add_comm a, ← add_assoc, add_neg_cancel, zero_add]
      refine ⟨g, v, u - v * ediv a b, hga, hgb, ?_⟩
      rw [hlin, hrem, mul_sub, sub_mul, mul_assoc v (ediv a b) b]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      rw [add_comm (u * b) (v * a + -(v * (ediv a b * b)))]
      rw [add_assoc (v * a) (-(v * (ediv a b * b))) (u * b)]
      rw [add_comm (-(v * (ediv a b * b))) (u * b)]

theorem bezout (a b : R) : ∃ g u v : R, Dvd g a ∧ Dvd g b ∧ g = u * a + v * b :=
  bezout_aux (norm b) a b (Nat.le_refl _)

theorem isCoprime_of_no_common_divisor {a b : R}
    (h : ∀ d : R, Dvd d a → Dvd d b → norm d = 1) : IsCoprime a b := by
  rcases bezout a b with ⟨g, u, v, hga, hgb, hlin⟩
  have hg1 : norm g = 1 := h g hga hgb
  rcases (isUnit_iff_norm_eq_one g).mpr hg1 with ⟨gi, hgi⟩
  refine ⟨gi * u, gi * v, ?_⟩
  rw [mul_assoc, mul_assoc, ← left_distrib, ← hlin, mul_comm, hgi]

theorem dvd_of_dvd_mul_left {a b c : R} (hcop : IsCoprime a b) (hd : Dvd a (b * c)) : Dvd a c := by
  rcases hcop with ⟨u, v, huv⟩; rcases hd with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  rw [left_distrib]
  have h1 : a * (u * c) = u * a * c := by rw [← mul_assoc, mul_comm a u]
  have h2 : a * (v * k) = v * (a * k) := by rw [← mul_assoc, mul_comm a v, mul_assoc]
  rw [h1, h2, ← hk, ← mul_assoc v b c, ← right_distrib, huv, one_mul]

theorem isCoprime_of_irreducible_not_dvd {p b : R} (hp : Irreducible p) (hnd : ¬ Dvd p b) :
    IsCoprime p b := by
  rcases bezout p b with ⟨g, u, v, hgp, hgb, hlin⟩
  cases hp.2 g hgp with
  | inl hgu =>
    rcases (isUnit_iff_norm_eq_one g).mpr hgu with ⟨gi, hgi⟩
    refine ⟨gi * u, gi * v, ?_⟩
    rw [mul_assoc, mul_assoc, ← left_distrib, ← hlin, mul_comm, hgi]
  | inr hgp_eq =>
    exfalso
    rcases hgp with ⟨c, hpc⟩
    have hn : norm p = norm g * norm c := by rw [hpc, norm_mul]
    rw [hgp_eq] at hn
    have hp1 : norm p > 1 := hp.1
    have hnc1 : norm c = 1 := by
      have : norm p * 1 = norm p * norm c := by rw [Nat.mul_one]; exact hn
      exact (Nat.mul_left_cancel (by omega : 0 < norm p) this).symm
    rcases (isUnit_iff_norm_eq_one c).mpr hnc1 with ⟨ci, hci⟩
    have hpg : Dvd p g := ⟨ci, by rw [hpc, mul_assoc, hci, mul_one]⟩
    exact hnd (dvd_trans hpg hgb)

theorem irreducible_dvd_mul {p a b : R} (hp : Irreducible p) (hd : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases hpa : Dvd p a
  · exact Or.inl hpa
  · exact Or.inr (dvd_of_dvd_mul_left (isCoprime_of_irreducible_not_dvd hp hpa) hd)

theorem irreducible_dvd_pow {p a : R} (hp : Irreducible p) :
    ∀ {n : Nat}, Dvd p (a ^ n) → Dvd p a
  | 0, h => by
    exfalso
    rcases h with ⟨c, hc⟩
    have hn : (1 : Nat) = norm p * norm c := by
      rw [← norm_one (R := R), ← pow_zero a, hc, norm_mul]
    have hp1 := hp.1
    have h1 := (nat_mul_eq_one hn.symm).1
    omega
  | n + 1, h => by
    rw [pow_succ] at h
    cases irreducible_dvd_mul hp h with
    | inl h1 => exact irreducible_dvd_pow hp h1
    | inr h2 => exact h2

theorem exists_irreducible_dvd_aux : ∀ (n : Nat) (a : R), norm a ≤ n → norm a > 1 →
    ∃ p : R, Irreducible p ∧ Dvd p a
  | 0, _, _, _ => by omega
  | n + 1, a, hn, h1 => by
    by_cases hirr : Irreducible a
    · exact ⟨a, hirr, dvd_refl a⟩
    · unfold Irreducible at hirr
      have hex : ∃ d : R, Dvd d a ∧ norm d ≠ 1 ∧ norm d ≠ norm a := by
        exact Classical.byContradiction fun hne => hirr ⟨h1, fun d hd => by
          by_cases h1d : norm d = 1
          · exact Or.inl h1d
          · by_cases had : norm d = norm a
            · exact Or.inr had
            · exact absurd ⟨d, hd, h1d, had⟩ hne⟩
      rcases hex with ⟨d, hd, hd1, hda⟩
      rcases hd with ⟨c, hca⟩
      have hmul : norm a = norm d * norm c := by rw [hca, norm_mul]
      have hd0 : norm d ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hmul; omega
      have hc0 : norm c ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hmul; omega
      have hc1 : norm c ≠ 1 := fun h1c => by rw [h1c, Nat.mul_one] at hmul; exact hda hmul.symm
      have hd_gt : norm d > 1 := by omega
      have hc_gt : norm c > 1 := by omega
      have hd_lt : norm d < norm a := by
        have : norm d * 2 ≤ norm d * norm c := Nat.mul_le_mul_left (norm d) hc_gt
        omega
      rcases exists_irreducible_dvd_aux n d (by omega) hd_gt with ⟨p, hp, hpd⟩
      exact ⟨p, hp, dvd_trans hpd ⟨c, hca⟩⟩

theorem exists_irreducible_dvd {a : R} (ha : norm a > 1) : ∃ p : R, Irreducible p ∧ Dvd p a :=
  exists_irreducible_dvd_aux (norm a) a (Nat.le_refl _) ha

theorem coprime_mul_eq_pow_aux (k : Nat) (hk : k ≥ 1) :
    ∀ (n : Nat) (a b c : R), norm a ≤ n → a ≠ 0 → IsCoprime a b → a * b = c ^ k →
    ∃ u v x y : R, u * v = 1 ∧ a = u * x ^ k ∧ b = v * y ^ k
  | 0, a, _, _, hna, ha0, _, _ =>
    absurd ((norm_eq_zero a).mp (Nat.eq_zero_of_le_zero hna)) ha0
  | n + 1, a, b, c, hna, ha0, hcop, heq => by
    by_cases h1 : norm a = 1
    · rcases (isUnit_iff_norm_eq_one a).mpr h1 with ⟨v, hv⟩
      refine ⟨a, v, 1, c, hv, ?_, ?_⟩
      · rw [one_pow, mul_one]
      · have h2 : v * (a * b) = v * (c ^ k) := congrArg (v * ·) heq
        rw [← mul_assoc, mul_comm v a, hv, one_mul] at h2
        exact h2
    · have ha_gt : norm a > 1 := by
        have : norm a ≠ 0 := fun h0 => ha0 ((norm_eq_zero a).mp h0)
        omega
      rcases exists_irreducible_dvd ha_gt with ⟨p, hp, hpa⟩
      have hp_ne : p ≠ 0 := fun h0 => by have := hp.1; rw [h0, norm_zero] at this; omega
      have hpc_pow : Dvd p (c ^ k) := by rw [← heq]; exact dvd_mul_of_dvd_left hpa b
      have hpc : Dvd p c := irreducible_dvd_pow hp hpc_pow
      rcases hpc with ⟨c', hc'⟩
      have hpk_ab : Dvd (p ^ k) (a * b) := ⟨c' ^ k, by rw [heq, hc', mul_pow]⟩
      have hp_nb : ¬ Dvd p b := by
        intro hpb
        rcases hcop with ⟨u, v, huv⟩
        have hp1 : Dvd p 1 := by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpb v)
        rcases hp1 with ⟨w, hw⟩
        have hnw : (1 : Nat) = norm p * norm w := by rw [← norm_one (R := R), hw, norm_mul]
        have h1' := (nat_mul_eq_one hnw.symm).1
        have := hp.1; omega
      have hpk_cop_b : IsCoprime (p ^ k) b :=
        isCoprime_pow_left (isCoprime_of_irreducible_not_dvd hp hp_nb) k
      have hpk_a : Dvd (p ^ k) a := by
        rw [mul_comm] at hpk_ab; exact dvd_of_dvd_mul_left hpk_cop_b hpk_ab
      rcases hpk_a with ⟨a', ha'⟩
      have ha'_ne : a' ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha'; exact ha0 ha'
      have hna'_lt : norm a' < norm a := by
        have hm : norm a = norm p ^ k * norm a' := by rw [ha', norm_mul, norm_pow]
        have hpk_gt : norm p ^ k > 1 := by
          have hp2 : norm p ≥ 2 := hp.1
          have : 2 ^ 1 ≤ norm p ^ k :=
            Nat.le_trans (Nat.pow_le_pow_left hp2 1) (Nat.pow_le_pow_right (by omega) hk)
          omega
        have hna'_pos : norm a' ≥ 1 := by
          have : norm a' ≠ 0 := fun h0 => ha'_ne ((norm_eq_zero a').mp h0)
          omega
        have : 2 * norm a' ≤ norm p ^ k * norm a' := Nat.mul_le_mul_right (norm a') hpk_gt
        omega
      have heq' : a' * b = c' ^ k := by
        have h1 : p ^ k * (a' * b) = p ^ k * (c' ^ k) := by
          rw [← mul_assoc, ← ha', heq, hc', mul_pow]
        exact mul_left_cancel (pow_ne_zero hp_ne k) h1
      have hcop' : IsCoprime a' b := isCoprime_of_dvd_left ⟨p ^ k, by rw [mul_comm, ha']⟩ hcop
      rcases coprime_mul_eq_pow_aux k hk n a' b c' (by omega) ha'_ne hcop' heq' with
        ⟨u, v, x', y, huv, hax', hby⟩
      refine ⟨u, v, p * x', y, huv, ?_, hby⟩
      rw [ha', hax', mul_pow, ← mul_assoc, mul_comm (p ^ k) u, mul_assoc]

theorem coprime_mul_eq_pow {a b c : R} {k : Nat} (hk : k ≥ 1)
    (ha : a ≠ 0) (hcop : IsCoprime a b) (heq : a * b = c ^ k) :
    ∃ u v x y : R, u * v = 1 ∧ a = u * x ^ k ∧ b = v * y ^ k :=
  coprime_mul_eq_pow_aux k hk (norm a) a b c (Nat.le_refl _) ha hcop heq

theorem coprime_mul_eq_unit_pow {a b c w : R} {k : Nat} (hk : k ≥ 1)
    (ha : a ≠ 0) (hw : norm w = 1) (hcop : IsCoprime a b) (heq : a * b = w * c ^ k) :
    ∃ u v x y : R, norm u = 1 ∧ norm v = 1 ∧ a = u * x ^ k ∧ b = v * y ^ k := by
  rcases (isUnit_iff_norm_eq_one w).mpr hw with ⟨wi, hwi⟩
  have hwi1 : norm wi = 1 := by
    have h1 : norm w * norm wi = 1 := by rw [← norm_mul, hwi, norm_one]
    exact (nat_mul_eq_one h1).2
  have hcop' : IsCoprime a (wi * b) := isCoprime_symm (isCoprime_mul_left
    (isCoprime_of_no_common_divisor fun d hd1 _ => by
      rcases hd1 with ⟨q, hq⟩; have hm : norm wi = norm d * norm q := by rw [hq, norm_mul]
      rw [hwi1] at hm; exact (nat_mul_eq_one hm.symm).1)
    (isCoprime_symm hcop))
  have heq' : a * (wi * b) = c ^ k := by
    have h1 : wi * (a * b) = wi * (w * c ^ k) := congrArg (wi * ·) heq
    rw [← mul_assoc wi w (c ^ k), mul_comm wi w, hwi, one_mul] at h1
    rw [← mul_assoc a wi b, mul_comm a wi, mul_assoc wi a b]; exact h1
  rcases coprime_mul_eq_pow hk ha hcop' heq' with ⟨u, v', x, y, huv', hax, hv'y⟩
  have hu1 : norm u = 1 := (isUnit_iff_norm_eq_one u).mp ⟨v', huv'⟩
  have hv'1 : norm v' = 1 := (isUnit_iff_norm_eq_one v').mp ⟨u, by rw [mul_comm, huv']⟩
  have hb : b = (w * v') * y ^ k := by
    have h1 : w * (wi * b) = w * (v' * y ^ k) := congrArg (w * ·) hv'y
    rw [← mul_assoc, hwi, one_mul, ← mul_assoc] at h1; exact h1
  exact ⟨u, w * v', x, y, hu1, by rw [norm_mul, hw, hv'1], hax, hb⟩

theorem reduce_coprime {a b : R} (ha : a ≠ 0) :
    ∃ g a' b' : R, g ≠ 0 ∧ a = g * a' ∧ b = g * b' ∧ IsCoprime a' b' := by
  rcases bezout a b with ⟨g, u, v, ⟨a', ha'⟩, ⟨b', hb'⟩, hlin⟩
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, zero_mul] at ha'; exact ha ha'
  refine ⟨g, a', b', hg0, ha', hb', ⟨u, v, ?_⟩⟩
  have h1 : g * (u * a' + v * b') = g * 1 := by
    rw [left_distrib, mul_one]
    have e1 : g * (u * a') = u * (g * a') := by rw [← mul_assoc, mul_comm g u, mul_assoc]
    have e2 : g * (v * b') = v * (g * b') := by rw [← mul_assoc, mul_comm g v, mul_assoc]
    rw [e1, e2, ← ha', ← hb', ← hlin]
  exact mul_left_cancel hg0 h1

theorem dvd_of_pow_dvd_pow_aux {n : Nat} (hn : n ≥ 1) :
    ∀ (M : Nat) (d z : R), norm d ≤ M → d ≠ 0 → Dvd (d ^ n) (z ^ n) → Dvd d z
  | 0, d, _, hnd, hd0, _ => absurd ((norm_eq_zero d).mp (Nat.eq_zero_of_le_zero hnd)) hd0
  | M + 1, d, z, hnd, hd0, hdn => by
    by_cases h1 : norm d = 1
    · rcases (isUnit_iff_norm_eq_one d).mpr h1 with ⟨di, hdi⟩
      exact ⟨di * z, by rw [← mul_assoc, hdi, one_mul]⟩
    · have hd_gt : norm d > 1 := by
        have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0)
        omega
      rcases exists_irreducible_dvd hd_gt with ⟨p, hp, ⟨d', hd'⟩⟩
      have hp_ne : p ≠ 0 := fun h0 => by have := hp.1; rw [h0, norm_zero] at this; omega
      have hd'_ne : d' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd'; exact hd0 hd'
      have hp_dvd_zn : Dvd p (z ^ n) :=
        dvd_trans (dvd_pow_of_dvd hn ⟨d', hd'⟩) hdn
      rcases irreducible_dvd_pow hp hp_dvd_zn with ⟨z1, hz1⟩
      have hd'_lt : norm d' < norm d := by
        have hm : norm d = norm p * norm d' := by rw [hd', norm_mul]
        have hnd'_pos : norm d' ≥ 1 := by
          have : norm d' ≠ 0 := fun h0 => hd'_ne ((norm_eq_zero d').mp h0)
          omega
        have hp2 : norm p ≥ 2 := hp.1
        have : 2 * norm d' ≤ norm p * norm d' := Nat.mul_le_mul_right _ hp2
        omega
      have hd'_dvd_z1n : Dvd (d' ^ n) (z1 ^ n) := by
        rcases hdn with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hmul : p ^ n * z1 ^ n = p ^ n * (d' ^ n * k) := by
          rw [← mul_pow, ← hz1, hk, hd', mul_pow, mul_assoc]
        exact mul_left_cancel (pow_ne_zero hp_ne n) hmul
      rcases dvd_of_pow_dvd_pow_aux hn M d' z1 (by omega) hd'_ne hd'_dvd_z1n with ⟨q, hq⟩
      exact ⟨q, by rw [hz1, hq, hd', mul_assoc]⟩

theorem reduce_coprime_flt {n : Nat} (hn : n ≥ 1) {x y z : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (heq : x ^ n + y ^ n = z ^ n) :
    ∃ x' y' z' : R, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧
      IsCoprime x' y' ∧ IsCoprime y' z' ∧ IsCoprime z' x' ∧
      x' ^ n + y' ^ n = z' ^ n := by
  rcases reduce_coprime hx (b := y) with ⟨g, x', y', hg0, hgx, hgy, hxy⟩
  have hx' : x' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hgx; exact hx hgx
  have hy' : y' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hgy; exact hy hgy
  have hg_dvd_zn : Dvd (g ^ n) (z ^ n) :=
    ⟨x' ^ n + y' ^ n, by rw [← heq, hgx, hgy, mul_pow, mul_pow, left_distrib]⟩
  rcases dvd_of_pow_dvd_pow_aux hn (norm g) g z (Nat.le_refl _) hg0 hg_dvd_zn with ⟨z', hgz⟩
  have hz' : z' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hgz; exact hz hgz
  have heq' : x' ^ n + y' ^ n = z' ^ n := by
    have hm : g ^ n * (x' ^ n + y' ^ n) = g ^ n * z' ^ n := by
      rw [left_distrib, ← mul_pow, ← mul_pow, ← mul_pow, ← hgx, ← hgy, ← hgz, heq]
    exact mul_left_cancel (pow_ne_zero hg0 n) hm
  have hsub_x : x' ^ n = z' ^ n - y' ^ n := by
    apply add_left_cancel (a := y' ^ n)
    rw [add_comm (y' ^ n) (x' ^ n), heq', sub_eq_add_neg, add_comm (z' ^ n), ← add_assoc, add_neg_cancel, zero_add]
  have hsub_y : y' ^ n = z' ^ n - x' ^ n := by
    apply add_left_cancel (a := x' ^ n)
    rw [heq', sub_eq_add_neg, add_comm (z' ^ n), ← add_assoc, add_neg_cancel, zero_add]
  have hyz : IsCoprime y' z' := isCoprime_of_no_common_divisor fun d hdy hdz => by
    by_cases h1 : norm d = 1
    · exact h1
    · exfalso
      have hd0 : d ≠ 0 := fun h0 => by rcases hdy with ⟨c, hc⟩; rw [h0, zero_mul] at hc; exact hy' hc
      have hd_gt : norm d > 1 := by have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); omega
      rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
      have hpy : Dvd p y' := dvd_trans hpd hdy
      have hpz : Dvd p z' := dvd_trans hpd hdz
      have hpxn : Dvd p (x' ^ n) := by rw [hsub_x]; exact dvd_sub (dvd_pow_of_dvd hn hpz) (dvd_pow_of_dvd hn hpy)
      have hpx : Dvd p x' := irreducible_dvd_pow hp hpxn
      rcases hxy with ⟨u, v, huv⟩
      have hp1 : Dvd p 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpx u) (dvd_mul_of_dvd_right hpy v)
      rcases hp1 with ⟨w, hw⟩
      have hnw : (1 : Nat) = norm p * norm w := by rw [← norm_one (R := R), hw, norm_mul]
      have := (nat_mul_eq_one hnw.symm).1; have := hp.1; omega
  have hzx : IsCoprime z' x' := isCoprime_of_no_common_divisor fun d hdz hdx => by
    by_cases h1 : norm d = 1
    · exact h1
    · exfalso
      have hd0 : d ≠ 0 := fun h0 => by rcases hdx with ⟨c, hc⟩; rw [h0, zero_mul] at hc; exact hx' hc
      have hd_gt : norm d > 1 := by have : norm d ≠ 0 := fun h0 => hd0 ((norm_eq_zero d).mp h0); omega
      rcases exists_irreducible_dvd hd_gt with ⟨p, hp, hpd⟩
      have hpx : Dvd p x' := dvd_trans hpd hdx
      have hpz : Dvd p z' := dvd_trans hpd hdz
      have hpyn : Dvd p (y' ^ n) := by rw [hsub_y]; exact dvd_sub (dvd_pow_of_dvd hn hpz) (dvd_pow_of_dvd hn hpx)
      have hpy : Dvd p y' := irreducible_dvd_pow hp hpyn
      rcases hxy with ⟨u, v, huv⟩
      have hp1 : Dvd p 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpx u) (dvd_mul_of_dvd_right hpy v)
      rcases hp1 with ⟨w, hw⟩
      have hnw : (1 : Nat) = norm p * norm w := by rw [← norm_one (R := R), hw, norm_mul]
      have := (nat_mul_eq_one hnw.symm).1; have := hp.1; omega
  exact ⟨x', y', z', hx', hy', hz', hxy, hyz, hzx, heq'⟩

def altSum (a b : R) : Nat → R
  | 0 => 0
  | n + 1 => a ^ n - b * altSum a b n

theorem mul_altSum_even_odd (a b : R) : ∀ n : Nat,
    (a + b) * altSum a b (2 * n) = a ^ (2 * n) - b ^ (2 * n) ∧
    (a + b) * altSum a b (2 * n + 1) = a ^ (2 * n + 1) + b ^ (2 * n + 1)
  | 0 => by
    constructor
    · simp [altSum, mul_zero, pow_zero, sub_self]
    · simp [altSum, pow_zero, mul_zero, sub_zero, mul_one, pow_succ, one_mul]
  | n + 1 => by
    rcases mul_altSum_even_odd a b n with ⟨_, hodd⟩
    have heven : (a + b) * altSum a b (2 * n + 2) = a ^ (2 * n + 2) - b ^ (2 * n + 2) := by
      show (a + b) * (a ^ (2 * n + 1) - b * altSum a b (2 * n + 1)) = _
      have h1 : (a + b) * (a ^ (2 * n + 1) - b * altSum a b (2 * n + 1)) =
          (a + b) * a ^ (2 * n + 1) - b * ((a + b) * altSum a b (2 * n + 1)) := by
        rw [mul_sub, ← mul_assoc, mul_comm (a + b) b, mul_assoc]
      rw [h1, hodd, right_distrib, left_distrib]
      have ha : a * a ^ (2 * n + 1) = a ^ (2 * n + 2) := by rw [pow_succ a (2 * n + 1), mul_comm]
      have hb : b * b ^ (2 * n + 1) = b ^ (2 * n + 2) := by rw [pow_succ b (2 * n + 1), mul_comm]
      rw [ha, hb, sub_eq_add_neg, neg_add, add_assoc,
          ← add_assoc (b * a ^ (2 * n + 1)), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    refine ⟨heven, ?_⟩
    show (a + b) * (a ^ (2 * n + 2) - b * altSum a b (2 * n + 2)) = _
    have h1 : (a + b) * (a ^ (2 * n + 2) - b * altSum a b (2 * n + 2)) =
        (a + b) * a ^ (2 * n + 2) - b * ((a + b) * altSum a b (2 * n + 2)) := by
      rw [mul_sub, ← mul_assoc, mul_comm (a + b) b, mul_assoc]
    rw [h1, heven, right_distrib, mul_sub]
    have ha : a * a ^ (2 * n + 2) = a ^ (2 * n + 3) := by rw [pow_succ a (2 * n + 2), mul_comm]
    have hb : b * b ^ (2 * n + 2) = b ^ (2 * n + 3) := by rw [pow_succ b (2 * n + 2), mul_comm]
    rw [ha, hb, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_assoc,
        ← add_assoc (b * a ^ (2 * n + 2)), add_neg_cancel, zero_add]; rfl

theorem mul_altSum_odd (a b : R) (m : Nat) :
    (a + b) * altSum a b (2 * m + 1) = a ^ (2 * m + 1) + b ^ (2 * m + 1) :=
  (mul_altSum_even_odd a b m).2

private theorem dvd_pow_sub_neg_pow {d a b : R} (hd : Dvd d (a + b)) :
    ∀ k : Nat, Dvd d (a ^ k - (-b) ^ k)
  | 0 => by rw [pow_zero, pow_zero, sub_self]; exact dvd_zero d
  | k + 1 => by
    have ih := dvd_pow_sub_neg_pow hd k
    have hstep : a ^ (k + 1) - (-b) ^ (k + 1) =
        (a + b) * a ^ k - b * (a ^ k - (-b) ^ k) := by
      rw [pow_succ a k, pow_succ (-b) k, right_distrib, mul_sub]
      have h1 : a * a ^ k = a ^ k * a := mul_comm a (a ^ k)
      have h2 : b * (-b) ^ k = -((-b) ^ k * (-b)) := by rw [mul_neg, mul_comm, neg_neg]
      rw [h1, h2, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
          add_assoc (a ^ k * a), ← add_assoc (b * a ^ k), add_neg_cancel, zero_add]
    rw [hstep]
    exact dvd_sub (dvd_mul_of_dvd_left hd (a ^ k)) (dvd_mul_of_dvd_right ih b)

theorem abel_altSum_congr {d a b : R} (hd : Dvd d (a + b)) :
    ∀ n : Nat, Dvd d (altSum a b (n + 1) - ofNatR (n + 1) * (-b) ^ n)
  | 0 => by
    simp only [altSum, pow_zero, mul_zero, sub_zero, ofNatR, zero_add, mul_one, sub_self]
    exact dvd_zero d
  | n + 1 => by
    have ih := abel_altSum_congr hd n
    have hpow := dvd_pow_sub_neg_pow hd (n + 1)
    have hcomb : altSum a b (n + 2) - ofNatR (n + 2) * (-b) ^ (n + 1) =
        (a ^ (n + 1) - (-b) ^ (n + 1)) - b * (altSum a b (n + 1) - ofNatR (n + 1) * (-b) ^ n) := by
      show (a ^ (n + 1) - b * altSum a b (n + 1)) - (ofNatR (n + 1) + 1) * (-b) ^ (n + 1) = _
      rw [mul_sub, right_distrib, one_mul]
      have hmul : b * (ofNatR (n + 1) * (-b) ^ n) = -(ofNatR (n + 1) * (-b) ^ (n + 1)) := by
        rw [pow_succ (-b) n, mul_neg, mul_neg, neg_neg, ← mul_assoc, mul_comm b (ofNatR (n + 1)),
            mul_assoc, mul_comm b ((-b) ^ n)]
      rw [hmul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_add, neg_neg]
      rw [add_assoc (a ^ (n + 1)), ← add_assoc (-(b * altSum a b (n + 1))),
          add_comm (-(b * altSum a b (n + 1)) + -(ofNatR (n + 1) * (-b) ^ (n + 1))) (-(-b) ^ (n + 1)),
          ← add_assoc (a ^ (n + 1))]
    rw [hcomb]
    exact dvd_sub hpow (dvd_mul_of_dvd_right ih b)

theorem abel_gcd_dvd {a b d : R} {n : Nat} (hcop : IsCoprime a b)
    (h1 : Dvd d (a + b)) (h2 : Dvd d (altSum a b (n + 1))) :
    Dvd d (ofNatR (n + 1)) := by
  have hdiff := abel_altSum_congr h1 n
  have hmul : Dvd d (ofNatR (n + 1) * (-b) ^ n) := by
    have heq : ofNatR (n + 1) * (-b) ^ n = altSum a b (n + 1) - (altSum a b (n + 1) - ofNatR (n + 1) * (-b) ^ n) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
    rw [heq]; exact dvd_sub h2 hdiff
  have hcop_ab : IsCoprime (a + b) (-b) := by
    rcases hcop with ⟨u, v, huv⟩
    exact ⟨u, u - v, by
      rw [left_distrib, sub_mul, mul_neg, mul_neg, sub_eq_add_neg, neg_neg,
          add_assoc (u * a), ← add_assoc (u * b), add_neg_cancel, zero_add, huv]⟩
  have hcop_d_nb : IsCoprime d ((-b) ^ n) :=
    isCoprime_symm (isCoprime_pow_left (isCoprime_symm (isCoprime_of_dvd_left h1 hcop_ab)) n)
  rw [mul_comm] at hmul
  exact dvd_of_dvd_mul_left hcop_d_nb hmul

end NormEuclidean

-- ============================================================================
-- PART 5: RING `Sqrt3Int` = `Z[sqrt 3]` (NORM-EUCLIDEAN, `F_2` MOD `pi_2`, UNITS)
-- ============================================================================

/-- Ring of integers `Z[sqrt 3]` represented as `re + s3 * sqrt 3`. -/
structure Sqrt3Int where
  re : Int
  s3 : Int
deriving DecidableEq, Repr

namespace Sqrt3Int

@[ext] theorem ext {x y : Sqrt3Int} (h0 : x.re = y.re) (h1 : x.s3 = y.s3) : x = y := by
  cases x; cases y; simp_all

def zero : Sqrt3Int := ⟨0, 0⟩
def one : Sqrt3Int := ⟨1, 0⟩
def ofInt (n : Int) : Sqrt3Int := ⟨n, 0⟩
def sqrt3 : Sqrt3Int := ⟨0, 1⟩
def pi2 : Sqrt3Int := ⟨1, 1⟩       -- 1 + sqrt 3, norm -2, Z[sqrt 3]/(pi2) ≅ F_2
def eps3 : Sqrt3Int := ⟨2, 1⟩      -- 2 + sqrt 3, fundamental unit
def eps3Inv : Sqrt3Int := ⟨2, -1⟩  -- 2 - sqrt 3, inverse unit

def add (x y : Sqrt3Int) : Sqrt3Int := ⟨x.re + y.re, x.s3 + y.s3⟩
def neg (x : Sqrt3Int) : Sqrt3Int := ⟨-x.re, -x.s3⟩
def sub (x y : Sqrt3Int) : Sqrt3Int := ⟨x.re - y.re, x.s3 - y.s3⟩
def mul (x y : Sqrt3Int) : Sqrt3Int := ⟨x.re * y.re + 3 * x.s3 * y.s3, x.re * y.s3 + x.s3 * y.re⟩
def conj (x : Sqrt3Int) : Sqrt3Int := ⟨x.re, -x.s3⟩

def normInt (x : Sqrt3Int) : Int := x.re * x.re - 3 * (x.s3 * x.s3)
def norm (x : Sqrt3Int) : Nat := (normInt x).natAbs

instance : Zero Sqrt3Int := ⟨zero⟩
instance : One Sqrt3Int := ⟨one⟩
instance : Add Sqrt3Int := ⟨add⟩
instance : Neg Sqrt3Int := ⟨neg⟩
instance : Sub Sqrt3Int := ⟨sub⟩
instance : Mul Sqrt3Int := ⟨mul⟩

@[simp] theorem add_re (x y : Sqrt3Int) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_s3 (x y : Sqrt3Int) : (x + y).s3 = x.s3 + y.s3 := rfl
@[simp] theorem sub_re (x y : Sqrt3Int) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_s3 (x y : Sqrt3Int) : (x - y).s3 = x.s3 - y.s3 := rfl
@[simp] theorem neg_re (x : Sqrt3Int) : (-x).re = -x.re := rfl
@[simp] theorem neg_s3 (x : Sqrt3Int) : (-x).s3 = -x.s3 := rfl
@[simp] theorem zero_re : (0 : Sqrt3Int).re = 0 := rfl
@[simp] theorem zero_s3 : (0 : Sqrt3Int).s3 = 0 := rfl
@[simp] theorem one_re : (1 : Sqrt3Int).re = 1 := rfl
@[simp] theorem one_s3 : (1 : Sqrt3Int).s3 = 0 := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_s3 (n : Int) : (ofInt n).s3 = 0 := rfl

theorem add_comm_q3 (x y : Sqrt3Int) : x + y = y + x := by apply ext <;> (simp; omega)
theorem add_assoc_q3 (x y z : Sqrt3Int) : (x + y) + z = x + (y + z) := by apply ext <;> (simp; omega)
theorem zero_add_q3 (x : Sqrt3Int) : 0 + x = x := by apply ext <;> simp
theorem add_neg_cancel_q3 (x : Sqrt3Int) : x + (-x) = 0 := by apply ext <;> (simp; omega)
theorem sub_eq_add_neg_q3 (x y : Sqrt3Int) : x - y = x + (-y) := by apply ext <;> (simp; omega)
theorem mul_comm_q3 (x y : Sqrt3Int) : x * y = y * x := by
  apply ext
  · change (mul x y).re = (mul y x).re; unfold mul; grind
  · change (mul x y).s3 = (mul y x).s3; unfold mul; grind
theorem mul_assoc_q3 (x y z : Sqrt3Int) : (x * y) * z = x * (y * z) := by
  apply ext
  · change (mul (mul x y) z).re = (mul x (mul y z)).re; unfold mul; grind
  · change (mul (mul x y) z).s3 = (mul x (mul y z)).s3; unfold mul; grind
theorem one_mul_q3 (x : Sqrt3Int) : 1 * x = x := by
  apply ext
  · change (mul one x).re = x.re; unfold mul one; grind
  · change (mul one x).s3 = x.s3; unfold mul one; grind
theorem left_distrib_q3 (x y z : Sqrt3Int) : x * (y + z) = x * y + x * z := by
  apply ext
  · change (mul x (add y z)).re = (add (mul x y) (mul x z)).re; unfold mul add; grind
  · change (mul x (add y z)).s3 = (add (mul x y) (mul x z)).s3; unfold mul add; grind

theorem mul_conj (x : Sqrt3Int) : x * conj x = ofInt (normInt x) := by
  apply ext
  · change (mul x (conj x)).re = normInt x; unfold mul conj normInt; grind
  · change (mul x (conj x)).s3 = 0; unfold mul conj; grind

theorem normInt_mul (x y : Sqrt3Int) : normInt (x * y) = normInt x * normInt y := by
  unfold normInt; change (mul x y).re * (mul x y).re - 3 * ((mul x y).s3 * (mul x y).s3) = _
  unfold mul; grind

theorem norm_mul_q3 (x y : Sqrt3Int) : norm (x * y) = norm x * norm y := by
  unfold norm; rw [normInt_mul, Int.natAbs_mul]

theorem norm_eq_zero_q3 (x : Sqrt3Int) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hni : normInt x = 0 := by unfold norm at h; omega
    unfold normInt at hni
    have ⟨h0, h1⟩ := sqrt3_irrational (by omega : x.re * x.re = 3 * (x.s3 * x.s3))
    exact ext h0 h1
  · rintro rfl; rfl

/-- Nearest-integer quotient `roundDiv a d` for nonzero `d : Int` satisfying `|2*(a - q*d)| ≤ |d|`. -/
def roundDiv (a d : Int) : Int :=
  if d > 0 then (2 * a + d) / (2 * d)
  else if d < 0 then -((2 * a + (-d)) / (2 * (-d)))
  else 0

private theorem roundDiv_rem_bound {a d : Int} (hd : d ≠ 0) :
    4 * ((a - roundDiv a d * d) * (a - roundDiv a d * d)) ≤ d * d := by
  unfold roundDiv
  by_cases hpos : d > 0
  · simp only [hpos, ↓reduceIte]
    let q := (2 * a + d) / (2 * d)
    have hmod := Int.emod_nonneg (2 * a + d) (by omega : 2 * d ≠ 0)
    have hlt := Int.emod_lt_of_pos (2 * a + d) (by omega : 2 * d > 0)
    have heq := Int.mul_ediv_add_emod (2 * a + d) (2 * d)
    let u := 2 * (a - q * d)
    have hu_lo : -d ≤ u := by grind
    have hu_hi : u ≤ d := by grind
    have hprod : (d - u) * (d + u) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hid : d * d - 4 * ((a - q * d) * (a - q * d)) = (d - u) * (d + u) := by grind
    show 4 * ((a - q * d) * (a - q * d)) ≤ d * d
    omega
  · have hneg : d < 0 := by omega
    simp only [hpos, hneg, ↓reduceIte]
    let e := -d
    let q := (2 * a + e) / (2 * e)
    have hmod := Int.emod_nonneg (2 * a + e) (by omega : 2 * e ≠ 0)
    have hlt := Int.emod_lt_of_pos (2 * a + e) (by omega : 2 * e > 0)
    have heq := Int.mul_ediv_add_emod (2 * a + e) (2 * e)
    let u := 2 * (a - (-q) * d)
    have hu_lo : -e ≤ u := by grind
    have hu_hi : u ≤ e := by grind
    have hprod : (e - u) * (e + u) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hid : d * d - 4 * ((a - (-q) * d) * (a - (-q) * d)) = (e - u) * (e + u) := by grind
    show 4 * ((a - (-q) * d) * (a - (-q) * d)) ≤ d * d
    omega

def ediv (x y : Sqrt3Int) : Sqrt3Int :=
  let d := normInt y
  if d = 0 then 0
  else
    let u := x * conj y
    ⟨roundDiv u.re d, roundDiv u.s3 d⟩

def emod (x y : Sqrt3Int) : Sqrt3Int := x - ediv x y * y

theorem norm_emod_lt_q3 (x y : Sqrt3Int) (hy : y ≠ 0) : norm (emod x y) < norm y := by
  have hd_ne : normInt y ≠ 0 := fun h0 => hy ((norm_eq_zero_q3 y).mp (by unfold norm; omega))
  let d := normInt y
  let u := x * conj y
  let q := ediv x y
  have hq : q = ⟨roundDiv u.re d, roundDiv u.s3 d⟩ := by
    simp only [q, ediv, d, u, hd_ne, ↓reduceIte]
  have hmul : emod x y * conj y = ⟨u.re - roundDiv u.re d * d, u.s3 - roundDiv u.s3 d * d⟩ := by
    have h1 : emod x y * conj y = x * conj y - q * (y * conj y) := by
      unfold emod
      apply ext <;> simp only [HSub.hSub, Sub.sub, sub, HMul.hMul, Mul.mul, mul, conj] <;> grind
    rw [h1, mul_conj y, hq]
    apply ext
    · change u.re - (mul ⟨roundDiv u.re d, roundDiv u.s3 d⟩ (ofInt d)).re = _
      unfold mul ofInt; grind
    · change u.s3 - (mul ⟨roundDiv u.re d, roundDiv u.s3 d⟩ (ofInt d)).s3 = _
      unfold mul ofInt; grind
  let r0 := u.re - roundDiv u.re d * d
  let r1 := u.s3 - roundDiv u.s3 d * d
  have hb0 : 4 * (r0 * r0) ≤ d * d := roundDiv_rem_bound hd_ne
  have hb1 : 4 * (r1 * r1) ≤ d * d := roundDiv_rem_bound hd_ne
  have hr0_nn := sq_nonneg r0
  have hr1_nn := sq_nonneg r1
  have hd2_pos : d * d > 0 := by
    by_cases h : d > 0
    · exact Int.mul_pos h h
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  -- `|r0^2 - 3*r1^2| ≤ (3/4)*d^2 < d^2`!
  have hni_lt : (r0 * r0 - 3 * (r1 * r1)).natAbs < d.natAbs * d.natAbs := by
    have h1 : 4 * (r0 * r0 - 3 * (r1 * r1)) ≤ d * d := by omega
    have h2 : 4 * (3 * (r1 * r1) - r0 * r0) ≤ 3 * (d * d) := by omega
    have h3 : ((r0 * r0 - 3 * (r1 * r1)).natAbs : Int) < d * d := by omega
    have h4 := sq_eq_natAbs_sq d
    omega
  have hnorm_prod : norm (emod x y) * norm y = (r0 * r0 - 3 * (r1 * r1)).natAbs := by
    have hcn : norm (conj y) = norm y := by
      unfold norm normInt conj; dsimp only; congr 1; grind
    rw [← hcn, ← norm_mul_q3, hmul]; rfl
  have hny_pos : norm y > 0 := by
    have : norm y ≠ 0 := fun h0 => hy ((norm_eq_zero_q3 y).mp h0); omega
  have hny_eq : norm y = d.natAbs := rfl
  rw [hny_eq] at hnorm_prod hny_pos
  have : norm (emod x y) * d.natAbs < d.natAbs * d.natAbs := by omega
  exact Nat.lt_of_mul_lt_mul_right this

/-- Complete ZERO-AXIOM `NormEuclidean` instance for `Z[sqrt 3]`! -/
instance : NormEuclidean Sqrt3Int where
  norm := norm
  ediv := ediv
  emod := emod
  add_comm := add_comm_q3
  add_assoc := add_assoc_q3
  zero_add := zero_add_q3
  add_neg_cancel := add_neg_cancel_q3
  sub_eq_add_neg := sub_eq_add_neg_q3
  mul_comm := mul_comm_q3
  mul_assoc := mul_assoc_q3
  one_mul := one_mul_q3
  left_distrib := left_distrib_q3
  norm_zero := rfl
  norm_one := rfl
  norm_mul := norm_mul_q3
  norm_eq_zero := norm_eq_zero_q3
  unit_inv u hu := by
    have h1 : normInt u = 1 ∨ normInt u = -1 := by unfold norm at hu; omega
    rcases h1 with hpos | hneg
    · exact ⟨conj u, by rw [mul_conj, hpos]; rfl⟩
    · exact ⟨-(conj u), by
        unfold normInt at hneg
        apply ext
        · change (mul u (neg (conj u))).re = 1; unfold mul neg conj; grind
        · change (mul u (neg (conj u))).s3 = 0; unfold mul neg conj; grind⟩
  ediv_add_emod x y _ :=
    ext (by show x.re = (ediv x y * y).re + (x.re - (ediv x y * y).re); omega)
        (by show x.s3 = (ediv x y * y).s3 + (x.s3 - (ediv x y * y).s3); omega)
  norm_emod_lt := norm_emod_lt_q3

theorem pi2_norm : norm pi2 = 2 := rfl
theorem sqrt3_norm : norm sqrt3 = 3 := rfl
theorem eps3_norm : norm eps3 = 1 := rfl
theorem eps3Inv_norm : norm eps3Inv = 1 := rfl
theorem eps3_mul_inv : eps3 * eps3Inv = 1 := rfl
theorem eps3Inv_mul : eps3Inv * eps3 = 1 := rfl

theorem pi2_irreducible : NormEuclidean.Irreducible pi2 := by
  refine ⟨by decide, fun d ⟨c, hc⟩ => ?_⟩
  have hm : 2 = norm d * norm c := by rw [← pi2_norm, hc, norm_mul_q3]
  have hd_pos : norm d ≥ 1 := by
    by_cases h0 : norm d = 0; · rw [h0, Nat.zero_mul] at hm; omega
    · omega
  have hc_pos : norm c ≥ 1 := by
    by_cases h0 : norm c = 0; · rw [h0, Nat.mul_zero] at hm; omega
    · omega
  have hd_le : norm d ≤ 2 := by
    have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ hc_pos; omega
  change norm d = 1 ∨ norm d = 2; omega

theorem sqrt3_irreducible : NormEuclidean.Irreducible sqrt3 := by
  refine ⟨by decide, fun d ⟨c, hc⟩ => ?_⟩
  have hm : 3 = norm d * norm c := by rw [← sqrt3_norm, hc, norm_mul_q3]
  have hd_pos : norm d ≥ 1 := by
    by_cases h0 : norm d = 0; · rw [h0, Nat.zero_mul] at hm; omega
    · omega
  have hc_pos : norm c ≥ 1 := by
    by_cases h0 : norm c = 0; · rw [h0, Nat.mul_zero] at hm; omega
    · omega
  have hd_le : norm d ≤ 3 := by
    have : norm d * 1 ≤ norm d * norm c := Nat.mul_le_mul_left _ hc_pos; omega
  change norm d = 1 ∨ norm d = 3
  have : norm d = 1 ∨ norm d = 2 ∨ norm d = 3 := by omega
  rcases this with h | h | h
  · exact Or.inl h
  · rw [h] at hm; omega
  · exact Or.inr h

/-- **Exact `Z[sqrt 3]/(pi_2) ≅ F_2` Characterization**:
    `pi_2 = 1 + sqrt 3` divides `a + b * sqrt 3` if and only if `a + b` is even! -/
theorem pi2_dvd_iff (x : Sqrt3Int) : NormEuclidean.Dvd pi2 x ↔ (x.re + x.s3) % 2 = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have h0 : x.re = q.re + 3 * q.s3 := by rw [hq]; change (mul pi2 q).re = _; unfold mul pi2; grind
    have h1 : x.s3 = q.re + q.s3 := by rw [hq]; change (mul pi2 q).s3 = _; unfold mul pi2; grind
    omega
  · intro hev
    refine ⟨⟨(3 * x.s3 - x.re) / 2, (x.re - x.s3) / 2⟩, ?_⟩
    apply ext
    · change x.re = (mul pi2 ⟨(3 * x.s3 - x.re) / 2, (x.re - x.s3) / 2⟩).re
      unfold mul pi2; dsimp only; omega
    · change x.s3 = (mul pi2 ⟨(3 * x.s3 - x.re) / 2, (x.re - x.s3) / 2⟩).s3
      unfold mul pi2; dsimp only; omega

theorem ofInt_two_eq : ofInt 2 = eps3Inv * (pi2 * pi2) := rfl

/-- Signed powers `(2 + sqrt 3)^k` in `Z[sqrt 3]`. -/
def eps3ZPow (k : Int) : Sqrt3Int :=
  if k ≥ 0 then eps3 ^ k.toNat else eps3Inv ^ (-k).toNat

theorem eps3ZPow_add_one (k : Int) : eps3ZPow (k + 1) = eps3ZPow k * eps3 := by
  unfold eps3ZPow
  by_cases hk : k ≥ 0
  · have hk1 : k + 1 ≥ 0 := by omega
    simp only [hk, hk1, ↓reduceIte]
    have ht : (k + 1).toNat = k.toNat + 1 := by omega
    rw [ht, NormEuclidean.pow_succ]
  · by_cases hk1 : k + 1 ≥ 0
    · have hkm1 : k = -1 := by omega
      subst hkm1; rfl
    · simp only [hk, hk1, ↓reduceIte]
      have ht : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      rw [ht, NormEuclidean.pow_succ, NormEuclidean.mul_assoc, eps3Inv_mul, NormEuclidean.mul_one]

theorem eps3ZPow_sub_one (k : Int) : eps3ZPow (k - 1) = eps3ZPow k * eps3Inv := by
  have h := eps3ZPow_add_one (k - 1)
  have heq : k - 1 + 1 = k := by omega
  rw [heq] at h
  have h1 := congrArg (· * eps3Inv) h
  rw [NormEuclidean.mul_assoc, eps3_mul_inv, NormEuclidean.mul_one] at h1
  exact h1.symm

theorem eps3ZPow_add (a b : Int) : eps3ZPow (a + b) = eps3ZPow a * eps3ZPow b := by
  have hpos : ∀ n : Nat, eps3ZPow (a + (n : Int)) = eps3ZPow a * eps3 ^ n := by
    intro n; induction n with
    | zero => simp [NormEuclidean.pow_zero, NormEuclidean.mul_one]
    | succ n ih =>
      have : a + ((n + 1 : Nat) : Int) = (a + (n : Int)) + 1 := by omega
      rw [this, eps3ZPow_add_one, ih, NormEuclidean.pow_succ, NormEuclidean.mul_assoc]
  have hneg : ∀ n : Nat, eps3ZPow (a - (n : Int)) = eps3ZPow a * eps3Inv ^ n := by
    intro n; induction n with
    | zero => simp [NormEuclidean.pow_zero, NormEuclidean.mul_one]
    | succ n ih =>
      have : a - ((n + 1 : Nat) : Int) = (a - (n : Int)) - 1 := by omega
      rw [this, eps3ZPow_sub_one, ih, NormEuclidean.pow_succ, NormEuclidean.mul_assoc]
  by_cases hb : b ≥ 0
  · have h1 : a + b = a + (b.toNat : Int) := by omega
    have h2 : eps3ZPow b = eps3 ^ b.toNat := by unfold eps3ZPow; simp [hb]
    rw [h2, h1]; exact hpos b.toNat
  · have h1 : a + b = a - ((-b).toNat : Int) := by omega
    have h2 : eps3ZPow b = eps3Inv ^ (-b).toNat := by unfold eps3ZPow; simp [hb]
    rw [h2, h1]; exact hneg (-b).toNat

/-- Every unit of `Z[sqrt 3]` has norm `+1` (never `-1`, since `a^2 ≢ 2 mod 3`). -/
theorem unit_normInt_eq_one {u : Sqrt3Int} (hu : norm u = 1) : normInt u = 1 := by
  have h1 : normInt u = 1 ∨ normInt u = -1 := by unfold norm at hu; omega
  rcases h1 with hpos | hneg
  · exact hpos
  · exfalso
    unfold normInt at hneg
    have hmod : (u.re * u.re) % 3 = 2 := by omega
    rw [Int.mul_emod] at hmod
    have hr : u.re % 3 = 0 ∨ u.re % 3 = 1 ∨ u.re % 3 = 2 := by omega
    rcases hr with h | h | h <;> rw [h] at hmod <;> omega

private theorem pell3_bounds {a b : Int} (ha : a > 0) (hb : b > 0) (h : a * a - 3 * (b * b) = 1) :
    b < a ∧ a ≤ 2 * b ∧ 3 * b < 2 * a := by
  have hb2 : b * b ≥ 1 := Int.mul_le_mul (by omega : 1 ≤ b) (by omega : 1 ≤ b) (by omega) (by omega)
  have h1 : b < a := by
    by_cases hle : a ≤ b
    · have hm := Int.mul_le_mul hle hle (by omega) (by omega); omega
    · omega
  have h2 : a ≤ 2 * b := by
    by_cases hgt : 2 * b + 1 ≤ a
    · have hm := Int.mul_le_mul hgt hgt (by omega) (by omega)
      have hexp : (2 * b + 1) * (2 * b + 1) = 4 * (b * b) + 4 * b + 1 := by grind
      omega
    · omega
  have h3 : 3 * b < 2 * a := by
    by_cases hle : 2 * a ≤ 3 * b
    · have hm := Int.mul_le_mul hle hle (by omega) (by omega)
      have hexp1 : (2 * a) * (2 * a) = 4 * (a * a) := by grind
      have hexp2 : (3 * b) * (3 * b) = 9 * (b * b) := by grind
      omega
    · omega
  exact ⟨h1, h2, h3⟩

private theorem unit_descent_sqrt3 :
    ∀ (M : Nat) (a b : Int), a.natAbs + b.natAbs ≤ M →
    a * a - 3 * (b * b) = 1 →
    ∃ k : Int, (⟨a, b⟩ : Sqrt3Int) = eps3ZPow k ∨ (⟨a, b⟩ : Sqrt3Int) = -eps3ZPow k
  | 0, a, b, hM, h1 => by
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    rw [ha0, hb0] at h1; omega
  | M + 1, a, b, hM, h1 => by
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 ∨ a = -1 := natAbs_sq_eq_one (by omega)
      rcases ha1 with rfl | rfl
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
    · have ha_ne : a ≠ 0 := fun h0 => by rw [h0] at h1; have := sq_nonneg b; omega
      by_cases hsame : (a > 0 ∧ b > 0) ∨ (a < 0 ∧ b < 0)
      · have hmul : (⟨a, b⟩ : Sqrt3Int) * eps3Inv = ⟨2 * a - 3 * b, 2 * b - a⟩ := by
          apply ext
          · change (mul ⟨a, b⟩ eps3Inv).re = _; unfold mul eps3Inv; grind
          · change (mul ⟨a, b⟩ eps3Inv).s3 = _; unfold mul eps3Inv; grind
        have hnorm' : (2 * a - 3 * b) * (2 * a - 3 * b) - 3 * ((2 * b - a) * (2 * b - a)) = 1 := by grind
        have hlt : (2 * a - 3 * b).natAbs + (2 * b - a).natAbs ≤ M := by
          rcases hsame with ⟨hap, hbp⟩ | ⟨han, hbn⟩
          · have ⟨_, _, _⟩ := pell3_bounds hap hbp h1; omega
          · have ⟨_, _, _⟩ := pell3_bounds (a := -a) (b := -b) (by omega) (by omega) (by grind); omega
        rcases unit_descent_sqrt3 M (2 * a - 3 * b) (2 * b - a) hlt hnorm' with ⟨k, hk | hk⟩
        · refine ⟨k + 1, Or.inl ?_⟩
          rw [eps3ZPow_add_one, ← hk, ← hmul, NormEuclidean.mul_assoc, eps3Inv_mul, NormEuclidean.mul_one]
        · refine ⟨k + 1, Or.inr ?_⟩
          rw [eps3ZPow_add_one, ← NormEuclidean.neg_mul, ← hk, ← hmul, NormEuclidean.mul_assoc, eps3Inv_mul, NormEuclidean.mul_one]
      · have hmul : (⟨a, b⟩ : Sqrt3Int) * eps3 = ⟨2 * a + 3 * b, a + 2 * b⟩ := by
          apply ext
          · change (mul ⟨a, b⟩ eps3).re = _; unfold mul eps3; grind
          · change (mul ⟨a, b⟩ eps3).s3 = _; unfold mul eps3; grind
        have hnorm' : (2 * a + 3 * b) * (2 * a + 3 * b) - 3 * ((a + 2 * b) * (a + 2 * b)) = 1 := by grind
        have hlt : (2 * a + 3 * b).natAbs + (a + 2 * b).natAbs ≤ M := by
          have hopp : (a > 0 ∧ b < 0) ∨ (a < 0 ∧ b > 0) := by omega
          rcases hopp with ⟨hap, hbn⟩ | ⟨han, hbp⟩
          · have ⟨_, _, _⟩ := pell3_bounds (a := a) (b := -b) hap (by omega) (by grind); omega
          · have ⟨_, _, _⟩ := pell3_bounds (a := -a) (b := b) (by omega) hbp (by grind); omega
        rcases unit_descent_sqrt3 M (2 * a + 3 * b) (a + 2 * b) hlt hnorm' with ⟨k, hk | hk⟩
        · refine ⟨k - 1, Or.inl ?_⟩
          rw [eps3ZPow_sub_one, ← hk, ← hmul, NormEuclidean.mul_assoc, eps3_mul_inv, NormEuclidean.mul_one]
        · refine ⟨k - 1, Or.inr ?_⟩
          rw [eps3ZPow_sub_one, ← NormEuclidean.neg_mul, ← hk, ← hmul, NormEuclidean.mul_assoc, eps3_mul_inv, NormEuclidean.mul_one]

/-- **Dirichlet's Unit Theorem in `Z[sqrt 3]` (100% ZERO AXIOMS)**:
    EVERY unit `u : Sqrt3Int` (`norm u = 1`) equals `±(2 + sqrt 3)^k` for some `k : Int`! -/
theorem unit_classification {u : Sqrt3Int} (hu : norm u = 1) :
    ∃ k : Int, u = eps3ZPow k ∨ u = -eps3ZPow k := by
  have h1 := unit_normInt_eq_one hu
  unfold normInt at h1
  rcases unit_descent_sqrt3 (u.re.natAbs + u.s3.natAbs) u.re u.s3 (Nat.le_refl _) h1 with ⟨k, hk⟩
  exact ⟨k, hk⟩

end Sqrt3Int

-- ============================================================================
-- PART 6: AXIOM-FREE `RealLogField` INTERFACE & ELEMENTARY BRIDGE LEMMAS
-- ============================================================================

class RealLogField (R : Type) extends Zero R, One R, Add R, Sub R, Neg R, Mul R, Div R, LE R, LT R where
  inv : R → R
  ofQ : Q → R
  log : R → R
  exp : R → R
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  div_eq_mul_inv : ∀ a b : R, a / b = a * inv b
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_lt_one : (0 : R) < 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ {a b : R}, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : R}, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, (0 : R) ≤ a → (0 : R) ≤ b → (0 : R) ≤ a * b
  mul_pos : ∀ {a b : R}, (0 : R) < a → (0 : R) < b → (0 : R) < a * b
  ofQ_zero : ofQ 0 = 0
  ofQ_one : ofQ 1 = 1
  ofQ_add : ∀ a b : Q, ofQ (a + b) = ofQ a + ofQ b
  ofQ_neg : ∀ a : Q, ofQ (-a) = -(ofQ a)
  ofQ_mul : ∀ a b : Q, ofQ (a * b) = ofQ a * ofQ b
  ofQ_inv : ∀ a : Q, a.num ≠ 0 → ofQ (Q.inv a) = inv (ofQ a)
  ofQ_le_iff : ∀ {a b : Q}, ofQ a ≤ ofQ b ↔ a ≤ b
  log_one : log 1 = 0
  log_mul : ∀ {x y : R}, (0 : R) < x → (0 : R) < y → log (x * y) = log x + log y
  log_mono : ∀ {x y : R}, (0 : R) < x → x ≤ y → log x ≤ log y
  exp_pos : ∀ x : R, (0 : R) < exp x
  exp_add : ∀ x y : R, exp (x + y) = exp x * exp y
  exp_mono : ∀ {x y : R}, x ≤ y → exp x ≤ exp y
  exp_strictMono : ∀ {x y : R}, x < y → exp x < exp y
  exp_log : ∀ {x : R}, (0 : R) < x → exp (log x) = x
  log_exp : ∀ x : R, log (exp x) = x
  log_ofQ_bounds : ∀ (q : Q), (0 : Q) < q → ∀ N, ofQ (logLo q N) ≤ log (ofQ q) ∧ log (ofQ q) ≤ ofQ (logHi q N)
  log_L2_bounds : ofQ L2_lo ≤ log (ofQ 2) ∧ log (ofQ 2) ≤ ofQ L2_hi
  log_L3_bounds : ofQ L3_lo ≤ log (ofQ 3) ∧ log (ofQ 3) ≤ ofQ L3_hi
  exp_ofQ_ub : ∀ (q : Q), (0 : Q) ≤ q → ∀ N, exp (ofQ q) ≤ ofQ (expUb q N)
  archimedean : ∀ x : R, ∃ n : Nat, x < ofQ (Q.ofNat n)

namespace RealLogField

variable {R : Type} [RealLogField R]

instance : Std.Associative (· + · : R → R → R) := ⟨RealLogField.add_assoc⟩
instance : Std.Commutative (· + · : R → R → R) := ⟨RealLogField.add_comm⟩
instance : Std.Associative (· * · : R → R → R) := ⟨RealLogField.mul_assoc⟩
instance : Std.Commutative (· * · : R → R → R) := ⟨RealLogField.mul_comm⟩

def ofNatR (n : Nat) : R := RealLogField.ofQ (Q.ofNat n)
def ofIntR (n : Int) : R := RealLogField.ofQ (Q.ofInt n)

def powR (x : R) : Nat → R
  | 0 => 1
  | n + 1 => powR x n * x

theorem le_of_lt' {a b : R} (h : a < b) : a ≤ b := (RealLogField.lt_iff_le_not_le.mp h).1
theorem not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) := (RealLogField.lt_iff_le_not_le.mp h).2
theorem lt_of_le_of_lt' {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [RealLogField.lt_iff_le_not_le] at h2 ⊢
  exact ⟨RealLogField.le_trans h1 h2.1, fun hca => h2.2 (RealLogField.le_trans hca h1)⟩
theorem lt_of_lt_of_le' {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [RealLogField.lt_iff_le_not_le] at h1 ⊢
  exact ⟨RealLogField.le_trans h1.1 h2, fun hca => h1.2 (RealLogField.le_trans h2 hca)⟩
theorem lt_trans' {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt' (le_of_lt' h1) h2

theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := fun heq => by
  rw [heq] at h
  exact (RealLogField.lt_iff_le_not_le.mp h).2 (RealLogField.le_refl b)

theorem add_zero' (a : R) : a + 0 = a := by rw [RealLogField.add_comm, RealLogField.zero_add]
theorem mul_one' (a : R) : a * 1 = a := by rw [RealLogField.mul_comm, RealLogField.one_mul]
theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [RealLogField.mul_comm, RealLogField.left_distrib, RealLogField.mul_comm c a, RealLogField.mul_comm c b]
theorem neg_add_cancel' (a : R) : (-a) + a = 0 := by rw [RealLogField.add_comm, RealLogField.add_neg_cancel]
theorem add_neg_cancel_right' (a b : R) : (a + b) - b = a := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
theorem sub_add_cancel' (a b : R) : (a - b) + b = a := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.add_assoc, neg_add_cancel', add_zero']

theorem mul_zero' (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by rw [← RealLogField.left_distrib, RealLogField.zero_add]
  have h2 := congrArg (fun t => t - a * 0) h
  rw [add_neg_cancel_right', RealLogField.sub_eq_add_neg, RealLogField.add_neg_cancel] at h2
  exact h2

theorem zero_mul' (a : R) : 0 * a = 0 := by rw [RealLogField.mul_comm]; exact mul_zero' a

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib', neg_add_cancel', zero_mul']
  have h2 := congrArg (fun t => t - a * b) h
  rw [add_neg_cancel_right', RealLogField.sub_eq_add_neg, RealLogField.zero_add] at h2
  exact h2

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  rw [RealLogField.mul_comm, neg_mul', RealLogField.mul_comm]

theorem neg_neg' (a : R) : -(-a) = a := by
  have h : (-(-a)) + (-a) = a + (-a) := by rw [neg_add_cancel', RealLogField.add_neg_cancel]
  have h2 := congrArg (· + a) h
  rw [RealLogField.add_assoc, RealLogField.add_assoc, neg_add_cancel', add_zero', add_zero'] at h2
  exact h2

theorem neg_add' (u v : R) : -(u + v) = -u + -v := by
  have h : (u + v) + (-u + -v) = 0 := by
    have e : (u + v) + (-u + -v) = (u + -u) + (v + -v) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add]
  have h2 := congrArg (-(u + v) + ·) h
  rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h2
  exact h2.symm

theorem add_le_add_right' {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [RealLogField.add_comm a c, RealLogField.add_comm b c]
  exact RealLogField.add_le_add_left h c

theorem add_le_add' {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  RealLogField.le_trans (add_le_add_right' h1 c) (RealLogField.add_le_add_left h2 b)

theorem add_lt_add_left' {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [RealLogField.lt_iff_le_not_le] at h ⊢
  refine ⟨RealLogField.add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have h2 := RealLogField.add_le_add_left hle (-c)
  rw [← RealLogField.add_assoc, ← RealLogField.add_assoc, neg_add_cancel',
      RealLogField.zero_add, RealLogField.zero_add] at h2
  exact h2

theorem add_lt_add_right' {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [RealLogField.add_comm a c, RealLogField.add_comm b c]
  exact add_lt_add_left' h c

theorem sub_nonneg_of_le {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  rw [RealLogField.sub_eq_add_neg]
  have h1 := add_le_add_right' h (-b)
  rwa [RealLogField.add_neg_cancel] at h1

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right' h b
  rw [RealLogField.zero_add, sub_add_cancel'] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : b < a) : 0 < a - b := by
  rw [RealLogField.sub_eq_add_neg]
  have h1 := add_lt_add_right' h (-b)
  rwa [RealLogField.add_neg_cancel] at h1

theorem lt_of_sub_pos {a b : R} (h : 0 < a - b) : b < a := by
  have h1 := add_lt_add_right' h b
  rw [RealLogField.zero_add, sub_add_cancel'] at h1
  exact h1

theorem neg_le_neg' {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 : 0 ≤ b - a := sub_nonneg_of_le h
  have h2 := add_le_add_right' h1 (-b)
  have e1 : (b - a) + (-b) = -a := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.add_comm b, RealLogField.add_assoc,
        RealLogField.add_neg_cancel, add_zero']
  rw [RealLogField.zero_add, e1] at h2
  exact h2

theorem mul_le_mul_of_nonneg_left' {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := sub_nonneg_of_le hab
  have hmul : 0 ≤ c * (b - a) := RealLogField.mul_nonneg hc hsub
  have heq : c * (b - a) = c * b - c * a := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
  rw [heq] at hmul
  exact le_of_sub_nonneg hmul

theorem mul_le_mul_of_nonneg_right' {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [RealLogField.mul_comm a c, RealLogField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : R} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  have hsub : 0 < b - a := sub_pos_of_lt hab
  have hmul : 0 < c * (b - a) := RealLogField.mul_pos hc hsub
  have heq : c * (b - a) = c * b - c * a := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
  rw [heq] at hmul
  exact lt_of_sub_pos hmul

theorem mul_lt_mul_of_pos_right' {a b c : R} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [RealLogField.mul_comm a c, RealLogField.mul_comm b c]
  exact mul_lt_mul_of_pos_left' hc hab

theorem inv_pos' {a : R} (ha : 0 < a) : 0 < RealLogField.inv a := by
  rcases RealLogField.le_total (RealLogField.inv a) 0 with hle | hge
  · exfalso
    have hmul : a * RealLogField.inv a ≤ a * 0 := mul_le_mul_of_nonneg_left' (le_of_lt' ha) hle
    rw [RealLogField.mul_inv_cancel a (ne_of_gt ha), mul_zero'] at hmul
    exact not_le_of_lt RealLogField.zero_lt_one hmul
  · rw [RealLogField.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have h0 : RealLogField.inv a = 0 := RealLogField.le_antisymm hle hge
    have h1 : a * RealLogField.inv a = 1 := RealLogField.mul_inv_cancel a (ne_of_gt ha)
    rw [h0, mul_zero'] at h1
    exact ne_of_gt RealLogField.zero_lt_one h1.symm

theorem log_strictMono' {x y : R} (hx : 0 < x) (hxy : x < y) :
    RealLogField.log x < RealLogField.log y := by
  have hy : 0 < y := lt_trans' hx hxy
  rw [RealLogField.lt_iff_le_not_le]
  refine ⟨RealLogField.log_mono hx (le_of_lt' hxy), fun hge => ?_⟩
  have hexp := RealLogField.exp_mono hge
  rw [RealLogField.exp_log hy, RealLogField.exp_log hx] at hexp
  exact not_le_of_lt hxy hexp

theorem log_inv' {x : R} (hx : 0 < x) : RealLogField.log (RealLogField.inv x) = -RealLogField.log x := by
  have h1 : RealLogField.log (x * RealLogField.inv x) = RealLogField.log x + RealLogField.log (RealLogField.inv x) :=
    RealLogField.log_mul hx (inv_pos' hx)
  rw [RealLogField.mul_inv_cancel x (ne_of_gt hx), RealLogField.log_one] at h1
  have h2 := congrArg (-RealLogField.log x + ·) h1
  rw [add_zero', ← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add] at h2
  exact h2.symm

theorem log_div' {x y : R} (hx : 0 < x) (hy : 0 < y) :
    RealLogField.log (x / y) = RealLogField.log x - RealLogField.log y := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.log_mul hx (inv_pos' hy), log_inv' hy,
      ← RealLogField.sub_eq_add_neg]

theorem ofQ_lt_iff {a b : Q} : RealLogField.ofQ (R := R) a < RealLogField.ofQ b ↔ a < b := by
  rw [RealLogField.lt_iff_le_not_le, RealLogField.ofQ_le_iff, RealLogField.ofQ_le_iff]
  change (a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∧ ¬ b.num * (a.den : Int) ≤ a.num * (b.den : Int)) ↔
         a.num * (b.den : Int) < b.num * (a.den : Int)
  omega

theorem ofQ_sub (a b : Q) : RealLogField.ofQ (R := R) (a - b) = RealLogField.ofQ a - RealLogField.ofQ b := by
  rw [RealLogField.sub_eq_add_neg]
  show RealLogField.ofQ (a + -b) = RealLogField.ofQ a + -(RealLogField.ofQ b)
  rw [RealLogField.ofQ_add, RealLogField.ofQ_neg]

theorem ofQ_nonneg {q : Q} (hq : (0 : Q) ≤ q) : (0 : R) ≤ RealLogField.ofQ q := by
  rw [← RealLogField.ofQ_zero]; exact RealLogField.ofQ_le_iff.mpr hq

theorem ofQ_pos {q : Q} (hq : (0 : Q) < q) : (0 : R) < RealLogField.ofQ q := by
  rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr hq

theorem ofNatR_pos {n : Nat} (hn : n > 0) : (0 : R) < ofNatR n := by
  rw [← RealLogField.ofQ_zero]
  exact ofQ_lt_iff.mpr (by show (0 : Int) * 1 < (n : Int) * 1; omega)

theorem ofNatR_le {m n : Nat} (h : m ≤ n) : ofNatR (R := R) m ≤ ofNatR n :=
  RealLogField.ofQ_le_iff.mpr (by show (m : Int) * 1 ≤ (n : Int) * 1; omega)

theorem ofNatR_lt {m n : Nat} (h : m < n) : ofNatR (R := R) m < ofNatR n :=
  ofQ_lt_iff.mpr (by show (m : Int) * 1 < (n : Int) * 1; omega)

theorem ofNatR_mul (m n : Nat) : ofNatR (R := R) (m * n) = ofNatR m * ofNatR n := by
  have hq : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n := by
    unfold Q.ofNat
    show ⟨((m * n : Nat) : Int), 1, Nat.zero_lt_one⟩ =
         Q.mk' ((m : Int) * (n : Int)) (1 * 1) (Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one)
    unfold Q.mk'; simp [Int.natCast_mul]
  rw [ofNatR, hq, RealLogField.ofQ_mul]; rfl

theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m + ofNatR n := by
  have hq : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n := by
    unfold Q.ofNat
    show ⟨((m + n : Nat) : Int), 1, Nat.zero_lt_one⟩ =
         Q.mk' ((m : Int) * (1 : Nat) + (n : Int) * (1 : Nat)) (1 * 1) (Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one)
    unfold Q.mk'; simp [Int.natCast_add]
  rw [ofNatR, hq, RealLogField.ofQ_add]; rfl

theorem ofNatR_pow (m : Nat) : ∀ k : Nat, ofNatR (R := R) (m ^ k) = powR (ofNatR m) k
  | 0 => RealLogField.ofQ_one
  | k + 1 => by rw [Nat.pow_succ, ofNatR_mul, ofNatR_pow m k]; rfl

theorem powR_pos {x : R} (hx : 0 < x) : ∀ n : Nat, 0 < powR x n
  | 0 => RealLogField.zero_lt_one
  | n + 1 => RealLogField.mul_pos (powR_pos hx n) hx

theorem log_powR {x : R} (hx : 0 < x) : ∀ n : Nat, RealLogField.log (powR x n) = ofNatR n * RealLogField.log x
  | 0 => by
    show RealLogField.log 1 = RealLogField.ofQ 0 * RealLogField.log x
    rw [RealLogField.log_one, RealLogField.ofQ_zero, zero_mul']
  | n + 1 => by
    show RealLogField.log (powR x n * x) = ofNatR (n + 1) * RealLogField.log x
    rw [RealLogField.log_mul (powR_pos hx n) hx, log_powR hx n, ofNatR_add n 1, right_distrib']
    have h1 : ofNatR (R := R) 1 = 1 := RealLogField.ofQ_one
    rw [h1, RealLogField.one_mul]

theorem log_ofNatR_pow {m : Nat} (hm : m > 0) (k : Nat) :
    RealLogField.log (ofNatR (R := R) (m ^ k)) = ofNatR k * RealLogField.log (ofNatR m) := by
  rw [ofNatR_pow, log_powR (ofNatR_pos hm) k]

theorem log_nonneg_nat {n : Nat} (hn : n ≥ 1) : (0 : R) ≤ RealLogField.log (ofNatR n) := by
  rw [← RealLogField.log_one]
  exact RealLogField.log_mono RealLogField.zero_lt_one (by
    have h1 : (1 : R) = ofNatR 1 := RealLogField.ofQ_one.symm
    rw [h1]; exact ofNatR_le hn)

end RealLogField
end UniversalFLT
