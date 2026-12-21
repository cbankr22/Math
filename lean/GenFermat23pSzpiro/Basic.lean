/-
  GenFermat23pSzpiro/Basic.lean
  Zero-dependency Lean 4.34.1 foundation for Flagship Family 002:
  1. Exact GCD-reduced rational arithmetic (`Q`) with verified algebraic & order laws.
  2. Exact rational interval arithmetic (`IV`) and outward-rounded fixed-scale (`10^12`)
     interval arithmetic (`FIV`) with proved soundness lemmas (`fdivInt_mul_le`, `le_cdivInt_mul`,
     `fivOfQ_sound`) and zero-GCD fast `log`/`ent` enclosures.
  3. Pure-kernel (`decide`) transcendental enclosures for `log 2, log 3, log 5, log 7, log 11,
     pi, gamma, Gamma_0` and certified upper bound `expUb`.
  4. Pointwise superadditivity of piecewise-linear isolated spectral gain integrands (`lem:F4inc`).
  5. Elementary integer divisibility, primality (`IsPrime`), radical theory (`rad`, `radGe5`),
     bounded prime-power divisibility (`nat_dvd_rad_pow_of_not_prime_pow`), and exact pure-Lean
     proofs of ALL sign-case dichotomies and reductions:
       - `fermat23p_positive_regime` (`x, y, z > 0 => z^p = max` and `0 < y^3 < z^p`)
       - `fermat23p_coprime_nonzero` (`|z| >= 2` coprime => `x, y, z ≠ 0`, pairwise coprime)
       - `fermat23p_all_signs_dichotomy` (all signs split between `S_4` and `f_24 / f_48`)
       - `hall_noncoprime_reduction` (maximal `d^2 | x, d^3 | y` extraction, `g_1 | rad(k_1)^4`)
       - `szpiro_primitive_reduction` (`|c_4|^3 >= |c_6|^2` vs `|c_6|^2 > |c_4|^3`)
       - `szpiro_kodaira_g0_bound` & `szpiro_conductor_dvd` (Kodaira-Neron minimality + conductor invariance)
  6. Axiom-free `RealLogField` interface and elementary log/exp/rpow bridge lemmas.
-/

namespace GenFermat23pSzpiro

-- ============================================================================
-- PART 1: EXACT GCD-REDUCED RATIONAL ARITHMETIC (`Q`)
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

/-- Fundamental cross-multiplication identity for `mk'`. -/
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
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hdb : (b.den : Int) > 0 := den_pos_int b
  have hdc : (c.den : Int) > 0 := den_pos_int c
  have s1 : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have s2 : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have comb : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.le_of_mul_le_mul_right comb hdb

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c := by
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hdb : (b.den : Int) > 0 := den_pos_int b
  have hdc : (c.den : Int) > 0 := den_pos_int c
  have s1 : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hdc
  have s2 : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 hda
  have comb : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right comb (by omega)

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hdb : (b.den : Int) > 0 := den_pos_int b
  have hdc : (c.den : Int) > 0 := den_pos_int c
  have s1 : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have s2 : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 hda
  have comb : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right comb (by omega)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hdb : (b.den : Int) > 0 := den_pos_int b
  have hdc : (c.den : Int) > 0 := den_pos_int c
  have s1 : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hdc
  have s2 : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have comb : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right comb (by omega)

theorem min_le_left (a b : Q) : Q.min a b ≤ a := by
  unfold Q.min
  split
  · exact le_refl a
  · rename_i h
    change b.num * (a.den : Int) ≤ a.num * (b.den : Int)
    omega

theorem min_le_right (a b : Q) : Q.min a b ≤ b := by
  unfold Q.min
  split
  · assumption
  · exact le_refl b

theorem le_min {x a b : Q} (ha : x ≤ a) (hb : x ≤ b) : x ≤ Q.min a b := by
  unfold Q.min
  split
  · exact ha
  · exact hb

theorem le_max_left (a b : Q) : a ≤ Q.max a b := by
  unfold Q.max
  split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : Q) : b ≤ Q.max a b := by
  unfold Q.max
  split
  · exact le_refl b
  · rename_i h
    change b.num * (a.den : Int) ≤ a.num * (b.den : Int)
    omega

theorem max_le {a b x : Q} (ha : a ≤ x) (hb : b ≤ x) : Q.max a b ≤ x := by
  unfold Q.max
  split
  · exact hb
  · exact ha

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hac := add_spec a c
  have hbd := add_spec b d
  have hda := den_pos_int a
  have hdb := den_pos_int b
  have hdc := den_pos_int c
  have hdd := den_pos_int d
  have hdac := den_pos_int (a + c)
  have hdbd := den_pos_int (b + d)
  have hfactor : ((a.den * c.den : Nat) : Int) * ((b.den * d.den : Nat) : Int) > 0 := by
    rw [Int.natCast_mul, Int.natCast_mul]
    exact Int.mul_pos (Int.mul_pos hda hdc) (Int.mul_pos hdb hdd)
  have s1 : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) ≤
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hdc hdd))
  have s2 : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos hda hdb))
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

-- ============================================================================
-- PART 2: EXACT RATIONAL INTERVALS (`IV`) & FIXED-SCALE `10^12` INTERVALS (`FIV`)
-- ============================================================================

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

def mul (a b : IV) : IV :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨Q.min (Q.min p1 p2) (Q.min p3 p4), Q.max (Q.max p1 p2) (Q.max p3 p4)⟩

def divPos (a : IV) (q : Q) : IV := ⟨a.lo / q, a.hi / q⟩

instance : Add IV := ⟨add⟩
instance : Sub IV := ⟨sub⟩
instance : Neg IV := ⟨neg⟩
instance : Mul IV := ⟨mul⟩

end IV

/-- Fixed denominator `10^12` for sound outward-rounded fast interval arithmetic (zero GCD blowup). -/
def S12 : Nat := 1000000000000
def S12I : Int := (S12 : Int)

theorem S12_pos : S12 > 0 := by decide

/-- Floor division `⌊a / b⌋` for `b > 0` (`Int.ediv` always rounds toward `-∞` when `b > 0`). -/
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
-- PART 3: PURE-KERNEL CERTIFIED TRANSCENDENTAL ENCLOSURES (`OAI-Beal` eq:logs)
-- ============================================================================

/-- Partial sum `2 * sum_{j=0}^{N-1} y^{2j+1} / (2j+1)` for `log((1+y)/(1-y))`. -/
def logSeriesSum (y : Q) (N : Nat) : Q :=
  let y2 := y * y
  let rec go (j : Nat) (ypow acc : Q) : Nat → Q
    | 0 => Q.ofInt 2 * acc
    | fuel + 1 =>
      let term := ypow / Q.ofNat (2 * j + 1)
      go (j + 1) (ypow * y2) (acc + term) fuel
  go 0 y 0 N

/-- Exact geometric tail bound `2 * |y|^{2N+1} / ((2N+1) * (1 - y^2))` for `|y| < 1`. -/
def logSeriesErr (y : Q) (N : Nat) : Q :=
  let ya := Q.abs y
  let y2 := ya * ya
  let num := Q.ofInt 2 * Q.pow ya (2 * N + 1)
  let den := Q.ofNat (2 * N + 1) * (1 - y2)
  num / den

/-- Rigorous lower and upper bounds for `log t` when `t > 0` is near `1`. -/
def logAt1Lo (t : Q) (N : Nat) : Q :=
  let y := (t - 1) / (t + 1)
  logSeriesSum y N - logSeriesErr y N

def logAt1Hi (t : Q) (N : Nat) : Q :=
  let y := (t - 1) / (t + 1)
  logSeriesSum y N + logSeriesErr y N

-- Base logarithms via fast small-|y| identities:
--   log 2  = 3*log(5/4) + log(128/125)    (|y| ≤ 1/9)
--   log 3  = log 2 + log(3/2)             (|y| = 1/5)
--   log 5  = 2*log 2 + log(5/4)           (|y| = 1/9)
--   log 7  = 3*log 2 - log(8/7)           (|y| = 1/15)
--   log 11 = 2*log 2 + log 3 - log(12/11) (|y| = 1/23)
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

-- Clean 9-digit certified rational endpoints (tiny denominators for ultra-fast `decide`!):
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

def LOG2_IV  : IV := ⟨L2_lo, L2_hi⟩
def LOG3_IV  : IV := ⟨L3_lo, L3_hi⟩
def LOG5_IV  : IV := ⟨L5_lo, L5_hi⟩
def LOG7_IV  : IV := ⟨L7_lo, L7_hi⟩
def LOG11_IV : IV := ⟨L11_lo, L11_hi⟩

theorem log2_cert  : L2_lo < log2_lo_raw ∧ log2_hi_raw < L2_hi := by decide
theorem log3_cert  : L3_lo < log3_lo_raw ∧ log3_hi_raw < L3_hi := by decide
theorem log5_cert  : L5_lo < log5_lo_raw ∧ log5_hi_raw < L5_hi := by decide
theorem log7_cert  : L7_lo < log7_lo_raw ∧ log7_hi_raw < L7_hi := by decide
theorem log11_cert : L11_lo < log11_lo_raw ∧ log11_hi_raw < L11_hi := by decide

/-- Scale positive `t : Q` by `2^n` into `[3/4, 4/3]` so `|y| ≤ 1/7`. -/
def logScale (t : Q) : Int × Q :=
  let rec up (n : Int) (x : Q) : Nat → Int × Q
    | 0 => (n, x)
    | fuel + 1 =>
      if x > Q.frac 4 3 then up (n + 1) (x / Q.ofInt 2) fuel
      else if x < Q.frac 3 4 then up (n - 1) (x * Q.ofInt 2) fuel
      else (n, x)
  up 0 t 64

/-- Certified lower bound on `log t` for `t > 0`. -/
def logLo (t : Q) (N : Nat := 5) : Q :=
  if t == 1 then 0 else
  let (n, x) := logScale t
  let base := if n ≥ 0 then Q.ofInt n * L2_lo else Q.ofInt n * L2_hi
  base + logAt1Lo x N

/-- Certified upper bound on `log t` for `t > 0`. -/
def logHi (t : Q) (N : Nat := 5) : Q :=
  if t == 1 then 0 else
  let (n, x) := logScale t
  let base := if n ≥ 0 then Q.ofInt n * L2_hi else Q.ofInt n * L2_lo
  base + logAt1Hi x N

/-- Exact certified interval enclosure for `log t` (`t > 0`). -/
def logIV (t : Q) (N : Nat := 5) : IV := ⟨logLo t N, logHi t N⟩

/-- Exact alternating-series interval enclosure of `arctan(1/m)` for integer `m ≥ 2`
    with EVEN number of terms `2 * k` (`s < arctan(1/m) < s + next_term`). -/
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

-- Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239) (OAI-Beal L1393)
def pi_raw_iv : IV :=
  IV.scale 16 (arctanInvIV 5 (by decide) 4) - IV.scale 4 (arctanInvIV 239 (by decide) 2)

def PI_lo : Q := Q.frac 314159265 100000000
def PI_hi : Q := Q.frac 314159266 100000000

theorem pi_cert : PI_lo < pi_raw_iv.lo ∧ pi_raw_iv.hi < PI_hi := by decide

-- Euler's constant gamma via Euler-Maclaurin at n = 15 (OAI-Beal L1377-1391):
--   H_15 = 1195757 / 360360, log 15 = log 3 + log 5
--   g(15) = H_15 - log 15 - 1/30 + 1/2700 - 1/6075000 < gamma < g(15) + 1/2870437500
def gamma_base : Q := Q.frac 1195757 360360 - Q.frac 1 30 + Q.frac 1 2700 - Q.frac 1 6075000
def gamma_lo_raw : Q := gamma_base - (L3_hi + L5_hi)
def gamma_hi_raw : Q := gamma_base - (L3_lo + L5_lo) + Q.frac 1 2870437500

def GAMMA_lo : Q := Q.frac 57721566 100000000
def GAMMA_hi : Q := Q.frac 57721567 100000000

theorem gamma_cert : GAMMA_lo < gamma_lo_raw ∧ gamma_hi_raw < GAMMA_hi := by decide

-- Gamma_0 = gamma + log(2*pi)
def Gamma0_lo_raw : Q := GAMMA_lo + logLo (Q.ofInt 2 * PI_lo) 6
def Gamma0_hi_raw : Q := GAMMA_hi + logHi (Q.ofInt 2 * PI_hi) 6

def GAMMA0_lo : Q := Q.frac 241509272 100000000
def GAMMA0_hi : Q := Q.frac 241509275 100000000
def GAMMA0_IV : IV := ⟨GAMMA0_lo, GAMMA0_hi⟩

theorem Gamma0_cert : GAMMA0_lo < Gamma0_lo_raw ∧ Gamma0_hi_raw < GAMMA0_hi := by decide

-- Certified `10^12`-scaled base transcendental constants matching `log2_cert`..`Gamma0_cert`:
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
def GAMMA0_lo12 : Int := 2415092720000
def GAMMA0_hi12 : Int := 2415092750000

def L2_FIV     : FIV := (L2_lo12, L2_hi12)
def L3_FIV     : FIV := (L3_lo12, L3_hi12)
def L5_FIV     : FIV := (L5_lo12, L5_hi12)
def L7_FIV     : FIV := (L7_lo12, L7_hi12)
def L11_FIV    : FIV := (L11_lo12, L11_hi12)
def GAMMA0_FIV : FIV := (GAMMA0_lo12, GAMMA0_hi12)

/-- Verify `FIV` base constants enclose our certified `Q` constants exactly. -/
theorem base_fiv_eq_basic :
    (fivToIV L2_FIV).lo ≤ L2_lo ∧ L2_hi ≤ (fivToIV L2_FIV).hi ∧
    (fivToIV L3_FIV).lo ≤ L3_lo ∧ L3_hi ≤ (fivToIV L3_FIV).hi ∧
    (fivToIV L5_FIV).lo ≤ L5_lo ∧ L5_hi ≤ (fivToIV L5_FIV).hi ∧
    (fivToIV L7_FIV).lo ≤ L7_lo ∧ L7_hi ≤ (fivToIV L7_FIV).hi ∧
    (fivToIV L11_FIV).lo ≤ L11_lo ∧ L11_hi ≤ (fivToIV L11_FIV).hi ∧
    (fivToIV GAMMA0_FIV).lo ≤ GAMMA0_lo ∧ GAMMA0_hi ≤ (fivToIV GAMMA0_FIV).hi := by decide

/-- Zero-GCD rigorous `log(num / den)` for `den < num` and `2 * num ≤ 3 * den` (`0 < y ≤ 1/5`),
    using 6 terms of `2 * ∑ y^{2j+1}/(2j+1)` with outward rounding to `10^12` and exact geometric tail. -/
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

/-- Zero-GCD rigorous `log(num / den)` for positive `num, den : Nat`,
    scaling by powers of `2` into `[2/3, 4/3]` (width ratio `2`, zero oscillation). -/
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

def fivEntQ (q : Q) : FIV :=
  if q.num ≤ 0 then (0, 0) else fivScale q (fivLogQ q)

/-- Certified rational UPPER bound on `exp(x)` for `x ≥ 0`:
    writes `x = k * L2_lo + r` with `0 ≤ r < L2_lo < 3/4` so `exp(x) ≤ 2^k * exp(r)`
    and bounds `exp(r) ≤ sum_{j=0}^{N-1} r^j/j! + 2 * r^N/N!`. -/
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
-- PART 4: SUPERADDITIVITY OF ISOLATED SPECTRAL GAIN INTEGRANDS (`lem:F4inc`)
-- ============================================================================

theorem q_min_superadd (u1 u2 v1 v2 : Q) :
    Q.min u1 v1 + Q.min u2 v2 ≤ Q.min (u1 + u2) (v1 + v2) :=
  Q.le_min
    (Q.add_le_add (Q.min_le_left _ _) (Q.min_le_left _ _))
    (Q.add_le_add (Q.min_le_right _ _) (Q.min_le_right _ _))

theorem q_min3_superadd (a1 a2 b1 b2 c1 c2 : Q) :
    Q.min a1 (Q.min b1 c1) + Q.min a2 (Q.min b2 c2) ≤
    Q.min (a1 + a2) (Q.min (b1 + b2) (c1 + c2)) :=
  Q.le_min
    (Q.add_le_add (Q.min_le_left _ _) (Q.min_le_left _ _))
    (Q.le_min
      (Q.add_le_add (Q.le_trans (Q.min_le_right _ _) (Q.min_le_left _ _))
                    (Q.le_trans (Q.min_le_right _ _) (Q.min_le_left _ _)))
      (Q.add_le_add (Q.le_trans (Q.min_le_right _ _) (Q.min_le_right _ _))
                    (Q.le_trans (Q.min_le_right _ _) (Q.min_le_right _ _))))

def integrandI2 (c d w z : Q) : Q :=
  Q.min (w * z) (Q.min d (Q.ofInt 2 * c - w * z))

def integrandI1 (c w z : Q) : Q :=
  Q.min (w * z / Q.ofInt 2) (c - w * z / Q.ofInt 2)

-- ============================================================================
-- PART 5: ELEMENTARY NUMBER THEORY, RADICALS, AND EXACT ARITHMETIC DICHOTOMIES
-- ============================================================================

theorem nat_dvd_of_dvd_mul_left {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hcop, Nat.one_mul]
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right a c) hdvd

theorem nat_dvd_of_dvd_mul_right {a b c : Nat} (hcop : Nat.gcd a c = 1) (hdvd : a ∣ b * c) :
    a ∣ b := by
  rw [Nat.mul_comm] at hdvd
  exact nat_dvd_of_dvd_mul_left hcop hdvd

theorem nat_coprime_mul_right {a b c : Nat} (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  have hd : Nat.gcd a (b * c) ∣ 1 := by
    have h1 : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right _ _
    have hgb : Nat.gcd (Nat.gcd a (b * c)) b = 1 := by
      have hd1 : Nat.gcd (Nat.gcd a (b * c)) b ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) h1
      have hd2 : Nat.gcd (Nat.gcd a (b * c)) b ∣ b := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
      rw [hab] at hd3
      exact Nat.eq_one_of_dvd_one hd3
    have hgc : Nat.gcd a (b * c) ∣ c := nat_dvd_of_dvd_mul_left hgb h2
    have hga : Nat.gcd a (b * c) ∣ Nat.gcd a c := Nat.dvd_gcd h1 hgc
    rw [hac] at hga
    exact hga
  exact Nat.eq_one_of_dvd_one hd

theorem nat_coprime_pow_right {a b : Nat} (h : Nat.gcd a b = 1) :
    ∀ d : Nat, Nat.gcd a (b ^ d) = 1
  | 0 => by simp
  | d + 1 => by
    rw [Nat.pow_succ]
    exact nat_coprime_mul_right (nat_coprime_pow_right h d) h

theorem nat_coprime_pow_both {x y : Nat} (h : Nat.gcd x y = 1) (a b : Nat) :
    Nat.gcd (x ^ a) (y ^ b) = 1 := by
  have h1 : Nat.gcd x (y ^ b) = 1 := nat_coprime_pow_right h b
  rw [Nat.gcd_comm] at h1 ⊢
  exact nat_coprime_pow_right h1 a

theorem nat_gcd_div_eq_one {a b : Nat} (hpos : Nat.gcd a b > 0) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hmul : g * Nat.gcd (a / g) (b / g) = g := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
  have : g * Nat.gcd (a / g) (b / g) = g * 1 := by simpa using hmul
  exact Nat.eq_of_mul_eq_mul_left hpos this

theorem int_natAbs_pow (x : Int) : ∀ d : Nat, (x ^ d).natAbs = x.natAbs ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, int_natAbs_pow x d]

theorem int_gcd_sum_coprime {A B C : Int} (hsum : B + C = A) (hBC : Nat.gcd B.natAbs C.natAbs = 1) :
    Nat.gcd A.natAbs B.natAbs = 1 ∧ Nat.gcd A.natAbs C.natAbs = 1 := by
  have helper : ∀ {u v w : Int}, u + v = w → Nat.gcd u.natAbs v.natAbs = 1 → Nat.gcd w.natAbs u.natAbs = 1 := by
    intro u v w h hcop
    let d := Nat.gcd w.natAbs u.natAbs
    have hdw : d ∣ w.natAbs := Nat.gcd_dvd_left _ _
    have hdu : d ∣ u.natAbs := Nat.gcd_dvd_right _ _
    have hdw' : (d : Int) ∣ w := Int.ofNat_dvd_left.mpr hdw
    have hdu' : (d : Int) ∣ u := Int.ofNat_dvd_left.mpr hdu
    have hdv' : (d : Int) ∣ v := by
      have hv : v = w - u := by omega
      rw [hv]; exact Int.dvd_sub hdw' hdu'
    have hdv : d ∣ v.natAbs := Int.ofNat_dvd_left.mp hdv'
    have hd1 : d ∣ Nat.gcd u.natAbs v.natAbs := Nat.dvd_gcd hdu hdv
    rw [hcop] at hd1
    exact Nat.eq_one_of_dvd_one hd1
  constructor
  · exact helper hsum hBC
  · exact helper (by omega : C + B = A) (by rw [Nat.gcd_comm]; exact hBC)

theorem int_mul_ediv_of_natAbs_dvd {z : Int} {g : Nat} (hg : g > 0) (hdvd : g ∣ z.natAbs) :
    (g : Int) * (z / (g : Int)) = z := by
  have h1 : (g : Int) ∣ z := Int.ofNat_dvd_left.mpr hdvd
  rcases h1 with ⟨k, hk⟩
  rw [hk, Int.mul_ediv_cancel_left k (by omega)]

theorem int_pow_pos_of_pos {x : Int} (hx : x > 0) : ∀ n : Nat, x ^ n > 0
  | 0 => by simp
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos_of_pos hx n) hx

theorem int_pow_odd_neg_of_neg {x : Int} (hx : x < 0) : ∀ {n : Nat}, n % 2 = 1 → x ^ n < 0
  | 0, h => by omega
  | 1, _ => by rw [Int.pow_one]; exact hx
  | n + 2, h => by
    have ih : x ^ n < 0 := int_pow_odd_neg_of_neg hx (by omega)
    have hx2 : x * x > 0 := Int.mul_pos_of_neg_of_neg hx hx
    have heq : x ^ (n + 2) = x ^ n * (x * x) := by
      rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc]
    rw [heq]
    exact Int.mul_neg_of_neg_of_pos ih hx2

theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : x ^ 2 > 0 := by
  have h2 : x ^ 2 = x * x := by grind
  rw [h2]
  by_cases h : x > 0
  · exact Int.mul_pos h h
  · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)

theorem int_cube_pos_iff (y : Int) : y ^ 3 > 0 ↔ y > 0 := by
  have h3 : y ^ 3 = y * (y * y) := by grind
  rw [h3]
  constructor
  · intro h
    by_cases hgt : y > 0
    · exact hgt
    · exfalso
      have hyn : y ≤ 0 := by omega
      have hy2 : y * y ≥ 0 := by
        by_cases hz : y = 0
        · rw [hz]; simp
        · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
      have hprod : y * (y * y) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hyn hy2
      omega
  · intro h
    exact Int.mul_pos h (Int.mul_pos h h)

theorem int_cube_neg_iff (y : Int) : y ^ 3 < 0 ↔ y < 0 := by
  have h3 : y ^ 3 = y * (y * y) := by grind
  rw [h3]
  constructor
  · intro h
    by_cases hlt : y < 0
    · exact hlt
    · exfalso
      have hyp : y ≥ 0 := by omega
      have hprod : y * (y * y) ≥ 0 := Int.mul_nonneg hyp (Int.mul_nonneg hyp hyp)
      omega
  · intro h
    exact Int.mul_neg_of_neg_of_pos h (Int.mul_pos_of_neg_of_neg h h)

-- ----------------------------------------------------------------------------
-- PRIMALITY, PRIME VALUATION, RADICAL `rad(n)`, AND `radGe5(n)`
-- ----------------------------------------------------------------------------

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · right; exact nat_dvd_of_dvd_mul_left h1 h
  · left; rw [← h2]; exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ {k : Nat}, p ∣ a ^ k → p ∣ a
  | 0, h => by
    simp at h
    have := hp.1
    omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact hp.dvd_pow h1
    · exact h2

theorem IsPrime.coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with h1 | h2
  · exact h1
  · exfalso
    have hd : p ∣ q := h2 ▸ Nat.gcd_dvd_right p q
    rcases hq.2 p hd with h3 | h4
    · have := hp.1; omega
    · exact hne h4

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : d > 0 := by
    by_cases h0 : d = 0
    · rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk
    · omega
  omega

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hpos : d > 0 := by
    by_cases h0 : d = 0
    · rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk
    · omega
  have hne2 : d ≠ 2 := by
    intro h2; rw [h2] at hd; rcases hd with ⟨k, hk⟩; omega
  omega

theorem IsPrime.odd_of_ge3 {p : Nat} (hp : IsPrime p) (h3 : p ≥ 3) : p % 2 = 1 := by
  by_cases h : p % 2 = 1
  · exact h
  · exfalso
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.2 2 h2 with h1 | h2eq <;> omega

theorem IsPrime.ge5_of_ne23 {p : Nat} (hp : IsPrime p) (h2 : p ≠ 2) (h3 : p ≠ 3) : p ≥ 5 := by
  have hp2 := hp.1
  have hne4 : p ≠ 4 := by
    intro h4; rw [h4] at hp
    rcases hp.2 2 (by decide) with h | h <;> omega
  omega

/-- Smallest divisor `≥ d` of `n`. -/
def minFacAux (n d : Nat) : Nat :=
  if h : d ≥ 2 ∧ d ≤ n then
    if d ∣ n then d else minFacAux n (d + 1)
  else n
termination_by n + 1 - d

def minFac (n : Nat) : Nat := minFacAux n 2

theorem minFacAux_dvd (n d : Nat) (hd : d ≥ 2) (hle : d ≤ n) : minFacAux n d ∣ n := by
  unfold minFacAux
  have hc : d ≥ 2 ∧ d ≤ n := ⟨hd, hle⟩
  simp only [hc, and_self, ↓reduceDIte]
  split
  · assumption
  · rename_i hnd
    have hlt : d < n := by
      have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
      omega
    exact minFacAux_dvd n (d + 1) (by omega) (by omega)
termination_by n + 1 - d

theorem minFacAux_ge (n d : Nat) (hd : d ≥ 2) (hle : d ≤ n) : minFacAux n d ≥ d := by
  unfold minFacAux
  have hc : d ≥ 2 ∧ d ≤ n := ⟨hd, hle⟩
  simp only [hc, and_self, ↓reduceDIte]
  split
  · exact Nat.le_refl d
  · rename_i hnd
    have hlt : d < n := by
      have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
      omega
    have := minFacAux_ge n (d + 1) (by omega) (by omega)
    omega
termination_by n + 1 - d

theorem minFacAux_minimal (n d k : Nat) (hd : d ≥ 2) (hle : d ≤ n)
    (hk1 : d ≤ k) (hk2 : k ∣ n) : minFacAux n d ≤ k := by
  unfold minFacAux
  have hc : d ≥ 2 ∧ d ≤ n := ⟨hd, hle⟩
  simp only [hc, and_self, ↓reduceDIte]
  split
  · exact hk1
  · rename_i hnd
    have hne : d ≠ k := fun heq => hnd (heq ▸ hk2)
    have hlt : d < n := by
      have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
      omega
    exact minFacAux_minimal n (d + 1) k (by omega) (by omega) (by omega) hk2
termination_by n + 1 - d

theorem minFac_dvd {n : Nat} (hn : n ≥ 2) : minFac n ∣ n :=
  minFacAux_dvd n 2 (by omega) hn

theorem minFac_isPrime {n : Nat} (hn : n ≥ 2) : IsPrime (minFac n) := by
  refine ⟨minFacAux_ge n 2 (by omega) hn, ?_⟩
  intro k hk
  by_cases hk1 : k ≤ 1
  · have hpos : k > 0 := by
      by_cases h0 : k = 0
      · rw [h0] at hk
        rcases hk with ⟨m, hm⟩
        have hge : minFac n ≥ 2 := minFacAux_ge n 2 (by omega) hn
        simp at hm; omega
      · omega
    left; omega
  · right
    have hk_n : k ∣ n := Nat.dvd_trans hk (minFac_dvd hn)
    have hle1 : minFac n ≤ k := minFacAux_minimal n 2 k (by omega) hn (by omega) hk_n
    have hmf_pos : minFac n > 0 := by have hge : minFac n ≥ 2 := minFacAux_ge n 2 (by omega) hn; omega
    have hle2 : k ≤ minFac n := Nat.le_of_dvd hmf_pos hk
    omega

/-- Repeatedly divide `n` by `p` (for `p ≥ 2`) until `p ∤ result`. -/
def stripFactor (n p : Nat) : Nat :=
  if h : n > 0 ∧ p ≥ 2 ∧ p ∣ n then
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    stripFactor (n / p) p
  else n
termination_by n

/-- Exact `p`-adic exponent `v_p(n)` of `p ≥ 2` in `n > 0`. -/
def padicExp (n p : Nat) : Nat :=
  if h : n > 0 ∧ p ≥ 2 ∧ p ∣ n then
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    1 + padicExp (n / p) p
  else 0
termination_by n

theorem stripFactor_pos {n p : Nat} (hn : n > 0) : stripFactor n p > 0 := by
  unfold stripFactor
  split
  · rename_i h
    have hdiv_pos : n / p > 0 := Nat.div_pos (Nat.le_of_dvd h.1 h.2.2) (by omega)
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    exact stripFactor_pos hdiv_pos
  · exact hn
termination_by n

theorem stripFactor_le (n p : Nat) : stripFactor n p ≤ n := by
  unfold stripFactor
  split
  · rename_i h
    have hlt : n / p < n := Nat.div_lt_self h.1 (by omega)
    exact Nat.le_trans (stripFactor_le (n / p) p) (Nat.le_of_lt hlt)
  · exact Nat.le_refl n
termination_by n

theorem stripFactor_lt {n p : Nat} (hn : n > 0) (hp : p ≥ 2) (hdvd : p ∣ n) :
    stripFactor n p < n := by
  unfold stripFactor
  have hc : n > 0 ∧ p ≥ 2 ∧ p ∣ n := ⟨hn, hp, hdvd⟩
  simp only [hc, and_self, ↓reduceDIte]
  exact Nat.lt_of_le_of_lt (stripFactor_le (n / p) p) (Nat.div_lt_self hn (by omega))

theorem stripFactor_not_dvd {n p : Nat} (hn : n > 0) (hp : p ≥ 2) :
    ¬ (p ∣ stripFactor n p) := by
  unfold stripFactor
  split
  · rename_i h
    have hdiv_pos : n / p > 0 := Nat.div_pos (Nat.le_of_dvd h.1 h.2.2) (by omega)
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    exact stripFactor_not_dvd hdiv_pos hp
  · rename_i h
    intro hdvd
    exact h ⟨hn, hp, hdvd⟩
termination_by n

theorem stripFactor_dvd (n p : Nat) : stripFactor n p ∣ n := by
  unfold stripFactor
  split
  · rename_i h
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    have ih := stripFactor_dvd (n / p) p
    have hdiv : n / p ∣ n := ⟨p, (Nat.div_mul_cancel h.2.2).symm⟩
    exact Nat.dvd_trans ih hdiv
  · exact Nat.dvd_refl n
termination_by n

theorem stripFactor_mul_dvd {n p : Nat} (hn : n > 0) (hp : p ≥ 2) (hdvd : p ∣ n) :
    p * stripFactor n p ∣ n := by
  unfold stripFactor
  have hc : n > 0 ∧ p ≥ 2 ∧ p ∣ n := ⟨hn, hp, hdvd⟩
  simp only [hc, and_self, ↓reduceDIte]
  have ih := stripFactor_dvd (n / p) p
  have hmul : p * stripFactor (n / p) p ∣ p * (n / p) := Nat.mul_dvd_mul_left p ih
  rwa [Nat.mul_div_cancel' hdvd] at hmul

theorem padicExp_spec {n p : Nat} (_hn : n > 0) (hp : p ≥ 2) :
    p ^ padicExp n p * stripFactor n p = n := by
  unfold padicExp stripFactor
  split
  · rename_i h
    have hdiv_pos : n / p > 0 := Nat.div_pos (Nat.le_of_dvd h.1 h.2.2) (by omega)
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    have ih := padicExp_spec hdiv_pos hp
    have hpow : p ^ (1 + padicExp (n / p) p) = p * p ^ padicExp (n / p) p := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc, ih, Nat.mul_div_cancel' h.2.2]
  · simp
termination_by n

theorem padicExp_le_of_not_dvd {n p k : Nat} (hn : n > 0) (hp : p ≥ 2)
    (hnd : ¬ (p ^ (k + 1) ∣ n)) : padicExp n p ≤ k := by
  by_cases hle : padicExp n p ≤ k
  · exact hle
  · exfalso
    have hge : k + 1 ≤ padicExp n p := by omega
    have hd1 : p ^ (k + 1) ∣ p ^ padicExp n p := by
      refine ⟨p ^ (padicExp n p - (k + 1)), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    have hd2 : p ^ padicExp n p ∣ n := ⟨stripFactor n p, (padicExp_spec hn hp).symm⟩
    exact hnd (Nat.dvd_trans hd1 hd2)

theorem stripFactor_prime_dvd_iff {n p q : Nat} (_hn : n > 0) (hp : IsPrime p) (hq : IsPrime q) (hne : q ≠ p) :
    q ∣ stripFactor n p ↔ q ∣ n := by
  unfold stripFactor
  split
  · rename_i h
    have hdiv_pos : n / p > 0 := Nat.div_pos (Nat.le_of_dvd h.1 h.2.2) (by omega)
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    rw [stripFactor_prime_dvd_iff hdiv_pos hp hq hne]
    constructor
    · intro hqn
      exact Nat.dvd_trans hqn ⟨p, (Nat.div_mul_cancel h.2.2).symm⟩
    · intro hqn
      have hmul : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' h.2.2]
      rcases hq.dvd_mul hmul with hqp | hqdiv
      · rcases hp.2 q hqp with h1 | h2
        · have := hq.1; omega
        · exact absurd h2 hne
      · exact hqdiv
  · exact Iff.rfl
termination_by n

/-- **Radical `rad(n) = ∏_{p ∣ n} p`** (with `rad 0 = 0`, `rad 1 = 1`). -/
def rad (n : Nat) : Nat :=
  if h : n ≥ 2 then
    let p := minFac n
    have hlt : stripFactor n p < n := stripFactor_lt (by omega) (minFac_isPrime h).1 (minFac_dvd h)
    p * rad (stripFactor n p)
  else n
termination_by n

theorem rad_zero : rad 0 = 0 := by unfold rad; simp
theorem rad_one : rad 1 = 1 := by unfold rad; simp

theorem rad_pos {n : Nat} (hn : n > 0) : rad n > 0 := by
  unfold rad
  split
  · rename_i h
    let p := minFac n
    have hp := minFac_isPrime h
    have hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h)
    have ih := rad_pos (stripFactor_pos (p := p) (by omega))
    exact Nat.mul_pos (by have := hp.1; omega) ih
  · exact hn
termination_by n

theorem rad_dvd {n : Nat} (hn : n > 0) : rad n ∣ n := by
  unfold rad
  split
  · rename_i h
    let p := minFac n
    have hp := minFac_isPrime h
    have hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h)
    have ih := rad_dvd (stripFactor_pos (p := p) (by omega))
    have h1 : p * rad (stripFactor n p) ∣ p * stripFactor n p := Nat.mul_dvd_mul_left p ih
    exact Nat.dvd_trans h1 (stripFactor_mul_dvd (by omega) hp.1 (minFac_dvd h))
  · exact Nat.dvd_refl n
termination_by n

theorem rad_le_self {n : Nat} (hn : n > 0) : rad n ≤ n :=
  Nat.le_of_dvd hn (rad_dvd hn)

theorem prime_dvd_rad_iff {n q : Nat} (hn : n > 0) (hq : IsPrime q) :
    q ∣ rad n ↔ q ∣ n := by
  constructor
  · intro h; exact Nat.dvd_trans h (rad_dvd hn)
  · intro hqn
    unfold rad
    split
    · rename_i h2
      let p := minFac n
      have hp := minFac_isPrime h2
      have hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h2)
      by_cases heq : q = p
      · rw [heq]; exact Nat.dvd_mul_right p _
      · have hq_strip : q ∣ stripFactor n p :=
          (stripFactor_prime_dvd_iff (by omega) hp hq heq).mpr hqn
        have hq_rad : q ∣ rad (stripFactor n p) :=
          (prime_dvd_rad_iff (stripFactor_pos (by omega)) hq).mpr hq_strip
        exact Nat.dvd_mul_left_of_dvd hq_rad p
    · have hn1 : n = 1 := by omega
      rw [hn1] at hqn
      have := hq.1
      have := Nat.le_of_dvd (by omega) hqn
      omega
termination_by n

theorem rad_dvd_rad_of_prime_dvd {m n : Nat} (hm : m > 0) (hn : n > 0)
    (hprimes : ∀ p : Nat, IsPrime p → p ∣ m → p ∣ n) :
    rad m ∣ rad n := by
  by_cases hm2 : m ≥ 2
  · have hrad_m : rad m = minFac m * rad (stripFactor m (minFac m)) := by
      conv => lhs; unfold rad
      simp [hm2]
    rw [hrad_m]
    let p := minFac m
    have hp : IsPrime p := minFac_isPrime hm2
    have hpdvd : p ∣ m := minFac_dvd hm2
    have hlt : stripFactor m p < m := stripFactor_lt (by omega) hp.1 hpdvd
    have hsm_pos : stripFactor m p > 0 := stripFactor_pos (by omega)
    have ih : rad (stripFactor m p) ∣ rad n := by
      apply rad_dvd_rad_of_prime_dvd hsm_pos hn
      intro q hq hqs
      exact hprimes q hq (Nat.dvd_trans hqs (stripFactor_dvd m p))
    have hp_radn : p ∣ rad n := (prime_dvd_rad_iff hn hp).mpr (hprimes p hp hpdvd)
    have hp_not_rad : ¬ (p ∣ rad (stripFactor m p)) := by
      intro hd
      have : p ∣ stripFactor m p := (prime_dvd_rad_iff hsm_pos hp).mp hd
      exact stripFactor_not_dvd (by omega) hp.1 this
    have hcop : Nat.gcd p (rad (stripFactor m p)) = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p (rad (stripFactor m p))) with h1 | h2
      · exact h1
      · exfalso; apply hp_not_rad
        have hr : Nat.gcd p (rad (stripFactor m p)) ∣ rad (stripFactor m p) := Nat.gcd_dvd_right _ _
        rwa [h2] at hr
    rcases hp_radn with ⟨k, hk⟩
    have hdivk : rad (stripFactor m p) ∣ k := by
      rw [hk] at ih
      exact nat_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop) ih
    rcases hdivk with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [hk, hj, Nat.mul_assoc]
  · have hm1 : m = 1 := by omega
    rw [hm1, rad_one]; exact Nat.one_dvd _
termination_by m

theorem rad_dvd_of_dvd {m n : Nat} (hm : m > 0) (hn : n > 0) (hdvd : m ∣ n) :
    rad m ∣ rad n :=
  rad_dvd_rad_of_prime_dvd hm hn (fun _ _ hpm => Nat.dvd_trans hpm hdvd)

theorem rad_le_of_dvd {m n : Nat} (hm : m > 0) (hn : n > 0) (hdvd : m ∣ n) :
    rad m ≤ rad n :=
  Nat.le_of_dvd (rad_pos hn) (rad_dvd_of_dvd hm hn hdvd)

theorem rad_eq_of_same_primes {m n : Nat} (hm : m > 0) (hn : n > 0)
    (hiff : ∀ p : Nat, IsPrime p → (p ∣ m ↔ p ∣ n)) : rad m = rad n :=
  Nat.dvd_antisymm
    (rad_dvd_rad_of_prime_dvd hm hn (fun p hp h => (hiff p hp).mp h))
    (rad_dvd_rad_of_prime_dvd hn hm (fun p hp h => (hiff p hp).mpr h))

theorem rad_mul_dvd {a b : Nat} (ha : a > 0) (hb : b > 0) :
    rad (a * b) ∣ rad a * rad b := by
  have hrab_dvd := rad_dvd_rad_of_prime_dvd (Nat.mul_pos ha hb) (Nat.mul_pos (rad_pos ha) (rad_pos hb))
    (fun p hp hpab => by
      rcases hp.dvd_mul hpab with hpa | hpb
      · exact Nat.dvd_mul_right_of_dvd ((prime_dvd_rad_iff ha hp).mpr hpa) _
      · exact Nat.dvd_mul_left_of_dvd ((prime_dvd_rad_iff hb hp).mpr hpb) _)
  exact Nat.dvd_trans hrab_dvd (rad_dvd (Nat.mul_pos (rad_pos ha) (rad_pos hb)))

theorem rad_pow_eq {a k : Nat} (ha : a > 0) (hk : k ≥ 1) : rad (a ^ k) = rad a := by
  apply rad_eq_of_same_primes (Nat.pow_pos ha) ha
  intro p hp
  constructor
  · exact hp.dvd_pow
  · intro hpa
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hpa _

/-- **Universal Bounded-Exponent Divisibility Lemma:**
    If `u > 0` and no prime `p` satisfies `p^{k+1} ∣ u`, then `u ∣ rad(u)^k`.
    Used simultaneously for Hall (`k = 4`, `g_1 ∣ rad(k_1)^4`) and Szpiro (`k = 10`, `g_{≥5} ∣ radGe5(g_0)^10`). -/
theorem nat_dvd_rad_pow_of_not_prime_pow : ∀ {u k : Nat}, u > 0 →
    (∀ p : Nat, IsPrime p → ¬ (p ^ (k + 1) ∣ u)) → u ∣ rad u ^ k := by
  intro u k hu hbound
  by_cases hu2 : u ≥ 2
  · let p := minFac u
    have hp : IsPrime p := minFac_isPrime hu2
    have hpdvd : p ∣ u := minFac_dvd hu2
    have hlt : stripFactor u p < u := stripFactor_lt hu hp.1 hpdvd
    have hv_pos : stripFactor u p > 0 := stripFactor_pos hu
    have hspec : p ^ padicExp u p * stripFactor u p = u := padicExp_spec hu hp.1
    have ha_le : padicExp u p ≤ k := padicExp_le_of_not_dvd hu hp.1 (hbound p hp)
    have hpa_dvd : p ^ padicExp u p ∣ p ^ k := by
      refine ⟨p ^ (k - padicExp u p), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le ha_le]
    have hv_bound : ∀ q : Nat, IsPrime q → ¬ (q ^ (k + 1) ∣ stripFactor u p) := by
      intro q hq hqd
      exact hbound q hq (Nat.dvd_trans hqd (stripFactor_dvd u p))
    have ih : stripFactor u p ∣ rad (stripFactor u p) ^ k :=
      nat_dvd_rad_pow_of_not_prime_pow hv_pos hv_bound
    have hrad_eq : rad u = p * rad (stripFactor u p) := by
      conv => lhs; unfold rad
      simp [hu2]; rfl
    have htarget : p ^ padicExp u p * stripFactor u p ∣ p ^ k * rad (stripFactor u p) ^ k :=
      Nat.mul_dvd_mul hpa_dvd ih
    rw [hspec] at htarget
    rw [hrad_eq, Nat.mul_pow]
    exact htarget
  · have hu1 : u = 1 := by omega
    rw [hu1, rad_one, Nat.one_pow]
    exact Nat.dvd_refl 1
termination_by u => u

/-- Squarefree part of `n` supported ONLY on primes `p ≥ 5`. -/
def radGe5 (n : Nat) : Nat :=
  rad (stripFactor (stripFactor n 2) 3)

theorem radGe5_pos {n : Nat} (hn : n > 0) : radGe5 n > 0 :=
  rad_pos (stripFactor_pos (stripFactor_pos hn))

theorem radGe5_dvd {n : Nat} (hn : n > 0) : radGe5 n ∣ n :=
  Nat.dvd_trans (rad_dvd (stripFactor_pos (stripFactor_pos hn)))
    (Nat.dvd_trans (stripFactor_dvd _ 3) (stripFactor_dvd n 2))

theorem radGe5_dvd_rad {n : Nat} (hn : n > 0) : radGe5 n ∣ rad n := by
  have h1 : radGe5 n = rad (stripFactor (stripFactor n 2) 3) := rfl
  rw [h1]
  exact rad_dvd_of_dvd (stripFactor_pos (stripFactor_pos hn)) hn
    (Nat.dvd_trans (stripFactor_dvd _ 3) (stripFactor_dvd n 2))

theorem prime_dvd_radGe5_iff {n p : Nat} (hn : n > 0) (hp : IsPrime p) :
    p ∣ radGe5 n ↔ p ≥ 5 ∧ p ∣ n := by
  unfold radGe5
  have hpos1 : stripFactor n 2 > 0 := stripFactor_pos hn
  have hpos2 : stripFactor (stripFactor n 2) 3 > 0 := stripFactor_pos hpos1
  rw [prime_dvd_rad_iff hpos2 hp]
  constructor
  · intro h
    have hne3 : p ≠ 3 := fun heq => stripFactor_not_dvd hpos1 (by decide) (heq ▸ h)
    have hd1 : p ∣ stripFactor n 2 := Nat.dvd_trans h (stripFactor_dvd _ 3)
    have hne2 : p ≠ 2 := fun heq => stripFactor_not_dvd hn (by decide) (heq ▸ hd1)
    exact ⟨hp.ge5_of_ne23 hne2 hne3, Nat.dvd_trans hd1 (stripFactor_dvd n 2)⟩
  · intro ⟨hge5, hpn⟩
    have hne2 : p ≠ 2 := by omega
    have hne3 : p ≠ 3 := by omega
    have hd1 : p ∣ stripFactor n 2 := (stripFactor_prime_dvd_iff hn isPrime_two hp hne2).mpr hpn
    exact (stripFactor_prime_dvd_iff hpos1 isPrime_three hp hne3).mpr hd1

theorem radGe5_dvd_of_dvd {m n : Nat} (hm : m > 0) (hn : n > 0) (hdvd : m ∣ n) :
    radGe5 m ∣ radGe5 n := by
  unfold radGe5
  apply rad_dvd_rad_of_prime_dvd (stripFactor_pos (stripFactor_pos hm)) (stripFactor_pos (stripFactor_pos hn))
  intro p hp hpm
  have ⟨hge5, hpm'⟩ := (prime_dvd_radGe5_iff hm hp).mp ((prime_dvd_rad_iff (stripFactor_pos (stripFactor_pos hm)) hp).mpr hpm)
  have hpn : p ∣ radGe5 n := (prime_dvd_radGe5_iff hn hp).mpr ⟨hge5, Nat.dvd_trans hpm' hdvd⟩
  exact (prime_dvd_rad_iff (stripFactor_pos (stripFactor_pos hn)) hp).mp hpn

theorem radGe5_mul_1728 {Δ : Nat} (hΔ : Δ > 0) : radGe5 (1728 * Δ) = radGe5 Δ := by
  unfold radGe5
  apply rad_eq_of_same_primes
    (stripFactor_pos (stripFactor_pos (Nat.mul_pos (by decide : 1728 > 0) hΔ)))
    (stripFactor_pos (stripFactor_pos hΔ))
  intro p hp
  have h1 : p ∣ stripFactor (stripFactor (1728 * Δ) 2) 3 ↔ p ∣ radGe5 (1728 * Δ) :=
    (prime_dvd_rad_iff (stripFactor_pos (stripFactor_pos (Nat.mul_pos (by decide : 1728 > 0) hΔ))) hp).symm
  have h2 : p ∣ stripFactor (stripFactor Δ 2) 3 ↔ p ∣ radGe5 Δ :=
    (prime_dvd_rad_iff (stripFactor_pos (stripFactor_pos hΔ)) hp).symm
  rw [h1, h2, prime_dvd_radGe5_iff (Nat.mul_pos (by decide : 1728 > 0) hΔ) hp, prime_dvd_radGe5_iff hΔ hp]
  constructor
  · intro ⟨hge5, hd⟩
    refine ⟨hge5, ?_⟩
    rcases hp.dvd_mul hd with h1728 | hΔd
    · exfalso
      have hfac : (1728 : Nat) = 2 ^ 6 * 3 ^ 3 := by decide
      rw [hfac] at h1728
      rcases hp.dvd_mul h1728 with h2p | h3p
      · have h2d := hp.dvd_pow h2p
        rcases isPrime_two.2 p h2d with h | h <;> omega
      · have h3d := hp.dvd_pow h3p
        rcases isPrime_three.2 p h3d with h | h <;> omega
    · exact hΔd
  · intro ⟨hge5, hΔd⟩
    exact ⟨hge5, Nat.dvd_mul_left_of_dvd hΔd 1728⟩

theorem radGe5_eq_one_of_no_prime_ge5 {n : Nat} (hn : n > 0)
    (hno : ∀ p : Nat, IsPrime p → p ≥ 5 → ¬ (p ∣ n)) : radGe5 n = 1 := by
  by_cases heq : radGe5 n = 1
  · exact heq
  · exfalso
    have hpos := radGe5_pos hn
    have hge2 : radGe5 n ≥ 2 := by omega
    let p := minFac (radGe5 n)
    have hp := minFac_isPrime hge2
    have hpd := minFac_dvd hge2
    have ⟨hge5, hpn⟩ := (prime_dvd_radGe5_iff hn hp).mp hpd
    exact hno p hp hge5 hpn

-- ----------------------------------------------------------------------------
-- SIGN-CASE DICHOTOMY 1 & 2: GENERALIZED FERMAT `x^2 + y^3 = z^p`
-- ----------------------------------------------------------------------------

/-- **Positive-Regime Identity for `x^2 + y^3 = z^p`:**
    For positive integers `x, y, z > 0` with `x^2 + y^3 = z^p` (`p ≥ 1`),
    `z^p` is strictly the maximum (`z^p = max(x^2, y^3, z^p)`), `0 < y^3 < z^p`, and `z ≥ 2`. -/
theorem fermat23p_positive_regime {x y z : Int} {p : Nat}
    (hx : x > 0) (hy : y > 0) (hz : z > 0) (_hp : p ≥ 1)
    (heq : x ^ 2 + y ^ 3 = z ^ p) :
    (z ^ p).natAbs = max (x ^ 2).natAbs (max (y ^ 3).natAbs (z ^ p).natAbs) ∧
    0 < y ^ 3 ∧ y ^ 3 < z ^ p ∧ z ≥ 2 := by
  have hx2 : x ^ 2 ≥ 1 := by
    have : x ^ 2 = x * x := by grind
    have := Int.mul_pos hx hx; omega
  have hy3 : y ^ 3 ≥ 1 := by
    have : y ^ 3 = y * (y * y) := by grind
    have := Int.mul_pos hy (Int.mul_pos hy hy); omega
  have hzp : z ^ p ≥ 2 := by omega
  have hz2 : z ≥ 2 := by
    by_cases hge : z ≥ 2
    · exact hge
    · exfalso
      have hz1 : z = 1 := by omega
      rw [hz1, Int.one_pow] at hzp
      omega
  refine ⟨?_, by omega, by omega, hz2⟩
  omega

/-- **Coprime Nonzero Lemma for `x^2 + y^3 = z^p` (`|z| ≥ 2`):**
    If `x^2 + y^3 = z^p`, `gcd(|x|, |y|) = 1`, and `|z| ≥ 2` (`p ≥ 1`),
    then `x ≠ 0`, `y ≠ 0`, `z ≠ 0`, and `(x, y, z)` are pairwise coprime. -/
theorem fermat23p_coprime_nonzero {x y z : Int} {p : Nat}
    (hp : p ≥ 1) (hcop : Nat.gcd x.natAbs y.natAbs = 1) (hz : z.natAbs ≥ 2)
    (heq : x ^ 2 + y ^ 3 = z ^ p) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    Nat.gcd x.natAbs z.natAbs = 1 ∧ Nat.gcd y.natAbs z.natAbs = 1 := by
  have hz_ne : z ≠ 0 := by omega
  have hzp_ge2 : (z ^ p).natAbs ≥ 2 := by
    rw [int_natAbs_pow]
    have h1 : 2 ^ p ≤ z.natAbs ^ p := Nat.pow_le_pow_left hz p
    have h2 : 2 ≤ 2 ^ p := by
      cases p with
      | zero => omega
      | succ p' =>
        rw [Nat.pow_succ]
        have hpos : 2 ^ p' ≥ 1 := Nat.pow_pos (by decide : 2 > 0)
        omega
    omega
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0] at heq hcop
    simp at hcop
    have hy1 : y.natAbs = 1 := hcop
    have hy3 : (y ^ 3).natAbs = 1 := by rw [int_natAbs_pow, hy1]
    have heq' : y ^ 3 = z ^ p := by simpa using heq
    rw [← heq'] at hzp_ge2
    omega
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0] at heq hcop
    simp at hcop
    have hx1 : x.natAbs = 1 := hcop
    have hx2 : (x ^ 2).natAbs = 1 := by rw [int_natAbs_pow, hx1]
    have heq' : x ^ 2 = z ^ p := by simpa using heq
    rw [← heq'] at hzp_ge2
    omega
  have hxy_pow : Nat.gcd (x ^ 2).natAbs (y ^ 3).natAbs = 1 := by
    rw [int_natAbs_pow, int_natAbs_pow]
    exact nat_coprime_pow_both hcop 2 3
  have ⟨hxz_pow, hyz_pow⟩ := int_gcd_sum_coprime heq hxy_pow
  have hxz : Nat.gcd x.natAbs z.natAbs = 1 := by
    have hd : Nat.gcd x.natAbs z.natAbs ∣ Nat.gcd (z ^ p).natAbs (x ^ 2).natAbs := by
      rw [int_natAbs_pow, int_natAbs_pow]
      have hdx : Nat.gcd x.natAbs z.natAbs ∣ x.natAbs ^ 2 := by
        rw [Nat.pow_two]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
      have hdz : Nat.gcd x.natAbs z.natAbs ∣ z.natAbs ^ p := by
        cases p with
        | zero => omega
        | succ p' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _
      exact Nat.dvd_gcd hdz hdx
    rw [hxz_pow] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hyz : Nat.gcd y.natAbs z.natAbs = 1 := by
    have hd : Nat.gcd y.natAbs z.natAbs ∣ Nat.gcd (z ^ p).natAbs (y ^ 3).natAbs := by
      rw [int_natAbs_pow, int_natAbs_pow]
      have hdy : Nat.gcd y.natAbs z.natAbs ∣ y.natAbs ^ 3 := by
        have h3 : y.natAbs ^ 3 = y.natAbs * y.natAbs ^ 2 := by grind
        rw [h3]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
      have hdz : Nat.gcd y.natAbs z.natAbs ∣ z.natAbs ^ p := by
        cases p with
        | zero => omega
        | succ p' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _
      exact Nat.dvd_gcd hdz hdy
    rw [hyz_pow] at hd
    exact Nat.eq_one_of_dvd_one hd
  exact ⟨hx_ne, hy_ne, hz_ne, hxz, hyz⟩

/-- **Exact All-Signs Dichotomy for `x^2 + y^3 = z^p` (`p` odd):**
    For ANY coprime nonzero integers `(x, y, z)` with `x^2 + y^3 = z^p`, EITHER:
    - **Branch 1 (`S_4`):** `z > 0`, `M ≤ 2 z^p`, and `-z^p ≤ y^3 < z^p` (so `t = y^3/z^p ∈ [-1, 1)`), OR
    - **Branch 2 (`f_24 / f_48`):** Setting `xH = -y > 0`, `yH = x`, `k = -z^p`, we have
      `xH^3 - yH^2 = k`, `gcd(|xH|, |yH|) = 1`, `|z|^p < |y|^3`, and `M ≤ 2 |y|^3`! -/
theorem fermat23p_all_signs_dichotomy {x y z : Int} {p : Nat}
    (hp_odd : p % 2 = 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1)
    (heq : x ^ 2 + y ^ 3 = z ^ p) :
    let M := max (x ^ 2).natAbs (max (y ^ 3).natAbs (z ^ p).natAbs)
    (z > 0 ∧ M ≤ 2 * (z ^ p).natAbs ∧ -(z ^ p) ≤ y ^ 3 ∧ y ^ 3 < z ^ p) ∨
    ((-y) > 0 ∧ (-y) ^ 3 - x ^ 2 = -(z ^ p) ∧ Nat.gcd (-y).natAbs x.natAbs = 1 ∧
      (z ^ p).natAbs < (y ^ 3).natAbs ∧ M ≤ 2 * (y ^ 3).natAbs) := by
  intro M
  have hx2_pos : x ^ 2 > 0 := int_sq_pos_of_ne_zero hx
  have hneg_y_cube : (-y) ^ 3 = -(y ^ 3) := by grind
  have hcop_swap : Nat.gcd (-y).natAbs x.natAbs = 1 := by
    rw [Int.natAbs_neg, Nat.gcd_comm]; exact hcop
  by_cases hbranch : z > 0 ∧ M ≤ 2 * (z ^ p).natAbs
  · left
    have hzp_pos : z ^ p > 0 := int_pow_pos_of_pos hbranch.1 p
    have hy3_lt : y ^ 3 < z ^ p := by omega
    have hy3_ge : -(z ^ p) ≤ y ^ 3 := by
      have hx2_le_M : (x ^ 2).natAbs ≤ M := Nat.le_max_left _ _
      have hx2_le_2zp : x ^ 2 ≤ 2 * z ^ p := by omega
      omega
    exact ⟨hbranch.1, hbranch.2, hy3_ge, hy3_lt⟩
  · right
    by_cases hz_pos : z > 0
    · have hzp_pos : z ^ p > 0 := int_pow_pos_of_pos hz_pos p
      have hM_gt : M > 2 * (z ^ p).natAbs := by omega
      have hy_neg : y < 0 := by
        by_cases hlt : y < 0
        · exact hlt
        · exfalso
          have hy_pos : y > 0 := by omega
          have hy3_pos : y ^ 3 > 0 := (int_cube_pos_iff y).mpr hy_pos
          have hM_eq : M = (z ^ p).natAbs := by omega
          omega
      have hy3_neg : y ^ 3 < 0 := (int_cube_neg_iff y).mpr hy_neg
      have hM_eq : M = (x ^ 2).natAbs := by omega
      have hzp_lt_y3 : (z ^ p).natAbs < (y ^ 3).natAbs := by omega
      have hM_le : M ≤ 2 * (y ^ 3).natAbs := by omega
      exact ⟨by omega, by rw [hneg_y_cube]; omega, hcop_swap, hzp_lt_y3, hM_le⟩
    · have hz_neg : z < 0 := by omega
      have hzp_neg : z ^ p < 0 := int_pow_odd_neg_of_neg hz_neg hp_odd
      have hy3_neg : y ^ 3 < 0 := by omega
      have hy_neg : y < 0 := (int_cube_neg_iff y).mp hy3_neg
      have hM_eq : M = (y ^ 3).natAbs := by omega
      have hzp_lt_y3 : (z ^ p).natAbs < (y ^ 3).natAbs := by omega
      have hM_le : M ≤ 2 * (y ^ 3).natAbs := by omega
      exact ⟨by omega, by rw [hneg_y_cube]; omega, hcop_swap, hzp_lt_y3, hM_le⟩

-- ----------------------------------------------------------------------------
-- SIGN-CASE DICHOTOMY 3: ARBITRARY-INTEGER HALL REDUCTION (`x^3 - y^2 = k`)
-- ----------------------------------------------------------------------------

/-- Constructive search for a factor `p ≥ 2` with `p^2 ∣ a` and `p^3 ∣ b`. -/
def findSqCubeDivAux (a b d : Nat) : Nat :=
  if h : d ≥ 2 ∧ d ≤ a then
    if d ^ 2 ∣ a ∧ d ^ 3 ∣ b then d else findSqCubeDivAux a b (d + 1)
  else 0
termination_by a + 1 - d

theorem findSqCubeDivAux_spec (a b d : Nat) (hd : d ≥ 2) :
    (findSqCubeDivAux a b d ≥ 2 ∧ findSqCubeDivAux a b d ^ 2 ∣ a ∧ findSqCubeDivAux a b d ^ 3 ∣ b) ∨
    (findSqCubeDivAux a b d = 0 ∧ ∀ p : Nat, d ≤ p → p ≤ a → ¬ (p ^ 2 ∣ a ∧ p ^ 3 ∣ b)) := by
  unfold findSqCubeDivAux
  by_cases hle : d ≤ a
  · have hc : d ≥ 2 ∧ d ≤ a := ⟨hd, hle⟩
    simp only [hc, and_self, ↓reduceDIte]
    split
    · rename_i hdiv
      left; exact ⟨hd, hdiv.1, hdiv.2⟩
    · rename_i hndiv
      rcases findSqCubeDivAux_spec a b (d + 1) (by omega) with hfound | ⟨h0, hnone⟩
      · left; exact hfound
      · right
        refine ⟨h0, fun p hdp hpa hdiv => ?_⟩
        by_cases hpeq : p = d
        · rw [hpeq] at hdiv; exact hndiv hdiv
        · exact hnone p (by omega) hpa hdiv
  · have hnc : ¬ (d ≥ 2 ∧ d ≤ a) := by omega
    simp only [hnc, ↓reduceDIte]
    right
    exact ⟨trivial, fun p hdp hpa _ => by omega⟩
termination_by a + 1 - d

/-- Constructive extraction of maximal `d ≥ 1` with `d^2 ∣ a` and `d^3 ∣ b`. -/
theorem extract_max_sq_cube : ∀ (a b : Nat), a > 0 →
    ∃ d : Nat, d ≥ 1 ∧ d ^ 2 ∣ a ∧ d ^ 3 ∣ b ∧
      ∀ p : Nat, IsPrime p → ¬ (p ^ 2 ∣ a / d ^ 2 ∧ p ^ 3 ∣ b / d ^ 3) := by
  intro a b ha
  rcases findSqCubeDivAux_spec a b 2 (by decide) with ⟨hp2, hp2a, hp3b⟩ | ⟨_, hnone⟩
  · let p := findSqCubeDivAux a b 2
    have hp2' : p ≥ 2 := hp2
    have hp2_gt1 : p ^ 2 > 1 := by
      have : p ^ 2 = p * p := by rw [Nat.pow_two]
      have : p * p ≥ 4 := Nat.mul_le_mul hp2' hp2'
      omega
    have ha'lt : a / p ^ 2 < a := Nat.div_lt_self ha hp2_gt1
    have ha'pos : a / p ^ 2 > 0 := Nat.div_pos (Nat.le_of_dvd ha hp2a) (by omega)
    rcases extract_max_sq_cube (a / p ^ 2) (b / p ^ 3) ha'pos with ⟨d', hd'1, hd'a, hd'b, hmax'⟩
    have hpd1 : p * d' ≥ 1 := by
      have := Nat.mul_le_mul hp2' hd'1
      omega
    refine ⟨p * d', hpd1, ?_, ?_, ?_⟩
    · rw [Nat.mul_pow]
      rcases hd'a with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hdiv : p ^ 2 * (a / p ^ 2) = a := Nat.mul_div_cancel' hp2a
      rw [← hdiv, hk, Nat.mul_assoc]
    · rw [Nat.mul_pow]
      rcases hd'b with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hdiv : p ^ 3 * (b / p ^ 3) = b := Nat.mul_div_cancel' hp3b
      rw [← hdiv, hk, Nat.mul_assoc]
    · intro q hq
      have hdiv2 : a / (p * d') ^ 2 = (a / p ^ 2) / d' ^ 2 := by
        rw [Nat.mul_pow, Nat.div_div_eq_div_mul]
      have hdiv3 : b / (p * d') ^ 3 = (b / p ^ 3) / d' ^ 3 := by
        rw [Nat.mul_pow, Nat.div_div_eq_div_mul]
      rw [hdiv2, hdiv3]
      exact hmax' q hq
  · refine ⟨1, by decide, by simp, by simp, fun p hp hdiv => ?_⟩
    simp only [Nat.one_pow, Nat.div_one] at hdiv
    have hple : p ≤ a := by
      have hp2le : p ^ 2 ≤ a := Nat.le_of_dvd ha hdiv.1
      have hpp : p ≤ p ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right p (by have := hp.1; omega)
      omega
    exact hnone p hp.1 hple hdiv
termination_by a => a

/-- **Complete Arbitrary-Integer Hall Reduction (Zero Coprimality Hypothesis!):**
    For ANY `x, y : Int` with `x ≠ 0` and `x^3 - y^2 ≠ 0`, factoring out the maximal `d ≥ 1`
    with `d^2 ∣ x, d^3 ∣ y` gives `(x1, y1, k1)` and primitive `(g1, X0, Y0, K0)` with:
    `g1 ∣ rad(|k1|)^4`, pairwise coprime `(X0, Y0, K0)`, `X0 - Y0 = K0`, and EITHER
    `2 |k1| ≥ |x1|^3` (trivial Hall bound) OR `Y0 ≠ 0 ∧ 2 * max(|X0|, |Y0|, |K0|) ≤ 3 * |X0|`. -/
theorem hall_noncoprime_reduction {x y : Int} (hx : x ≠ 0) (hne : x ^ 3 - y ^ 2 ≠ 0) :
    ∃ (d : Nat) (x1 y1 k1 : Int) (g1 : Nat) (X0 Y0 K0 : Int),
      d ≥ 1 ∧
      x = (d : Int) ^ 2 * x1 ∧
      y = (d : Int) ^ 3 * y1 ∧
      x ^ 3 - y ^ 2 = (d : Int) ^ 6 * k1 ∧
      x1 ^ 3 - y1 ^ 2 = k1 ∧
      x1 ≠ 0 ∧ k1 ≠ 0 ∧
      g1 > 0 ∧
      g1 ∣ k1.natAbs ∧
      g1 ∣ rad k1.natAbs ^ 4 ∧
      (g1 : Int) * X0 = x1 ^ 3 ∧
      (g1 : Int) * Y0 = y1 ^ 2 ∧
      (g1 : Int) * K0 = k1 ∧
      X0 - Y0 = K0 ∧
      X0 ≠ 0 ∧ K0 ≠ 0 ∧
      Nat.gcd X0.natAbs Y0.natAbs = 1 ∧
      Nat.gcd X0.natAbs K0.natAbs = 1 ∧
      Nat.gcd Y0.natAbs K0.natAbs = 1 ∧
      (2 * k1.natAbs ≥ (x1 ^ 3).natAbs ∨
        (y1 ≠ 0 ∧ Y0 ≠ 0 ∧ 2 * max X0.natAbs (max Y0.natAbs K0.natAbs) ≤ 3 * X0.natAbs)) := by
  have hx_pos : x.natAbs > 0 := by omega
  rcases extract_max_sq_cube x.natAbs y.natAbs hx_pos with ⟨d, hd1, hd2x, hd3y, hmax⟩
  have hd2_pos : d ^ 2 > 0 := Nat.pow_pos (by omega)
  have hd3_pos : d ^ 3 > 0 := Nat.pow_pos (by omega)
  let x1 : Int := x / ((d ^ 2 : Nat) : Int)
  let y1 : Int := y / ((d ^ 3 : Nat) : Int)
  have hx1_eq : (d : Int) ^ 2 * x1 = x := by
    show (d : Int) ^ 2 * (x / ((d ^ 2 : Nat) : Int)) = x
    rw [← Int.natCast_pow]
    exact int_mul_ediv_of_natAbs_dvd hd2_pos hd2x
  have hy1_eq : (d : Int) ^ 3 * y1 = y := by
    show (d : Int) ^ 3 * (y / ((d ^ 3 : Nat) : Int)) = y
    rw [← Int.natCast_pow]
    exact int_mul_ediv_of_natAbs_dvd hd3_pos hd3y
  let k1 : Int := x1 ^ 3 - y1 ^ 2
  have hk_eq : x ^ 3 - y ^ 2 = (d : Int) ^ 6 * k1 := by
    rw [← hx1_eq, ← hy1_eq]; grind
  have hx1_ne : x1 ≠ 0 := fun h => hx (by rw [← hx1_eq, h]; simp)
  have hk1_ne : k1 ≠ 0 := fun h => hne (by rw [hk_eq, h]; simp)
  have hx1_abs : x1.natAbs = x.natAbs / d ^ 2 := by
    have h1 : d ^ 2 * x1.natAbs = x.natAbs := by
      have := congrArg Int.natAbs hx1_eq
      rw [Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at this
      exact this
    rw [← h1, Nat.mul_div_cancel_left _ hd2_pos]
  have hy1_abs : y1.natAbs = y.natAbs / d ^ 3 := by
    have h1 : d ^ 3 * y1.natAbs = y.natAbs := by
      have := congrArg Int.natAbs hy1_eq
      rw [Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at this
      exact this
    rw [← h1, Nat.mul_div_cancel_left _ hd3_pos]
  let g1 : Nat := Nat.gcd (x1 ^ 3).natAbs (y1 ^ 2).natAbs
  have hx13_pos : (x1 ^ 3).natAbs > 0 := by
    rw [int_natAbs_pow]; exact Nat.pow_pos (by omega)
  have hg1_pos : g1 > 0 := Nat.gcd_pos_of_pos_left _ hx13_pos
  have hg1_dvd_x13 : g1 ∣ (x1 ^ 3).natAbs := Nat.gcd_dvd_left _ _
  have hg1_dvd_y12 : g1 ∣ (y1 ^ 2).natAbs := Nat.gcd_dvd_right _ _
  have hg1_dvd_k1 : g1 ∣ k1.natAbs := by
    have h1 : (g1 : Int) ∣ x1 ^ 3 := Int.ofNat_dvd_left.mpr hg1_dvd_x13
    have h2 : (g1 : Int) ∣ y1 ^ 2 := Int.ofNat_dvd_left.mpr hg1_dvd_y12
    have h3 : (g1 : Int) ∣ k1 := Int.dvd_sub h1 h2
    exact Int.ofNat_dvd_left.mp h3
  have hg1_not5 : ∀ p : Nat, IsPrime p → ¬ (p ^ 5 ∣ g1) := by
    intro p hp hp5
    have hp5x : p ^ 5 ∣ x1.natAbs ^ 3 := by
      rw [← int_natAbs_pow]; exact Nat.dvd_trans hp5 hg1_dvd_x13
    have hp5y : p ^ 5 ∣ y1.natAbs ^ 2 := by
      rw [← int_natAbs_pow]; exact Nat.dvd_trans hp5 hg1_dvd_y12
    have hp2x : p ^ 2 ∣ x1.natAbs := by
      have hx1a_pos : x1.natAbs > 0 := by omega
      have hp1 : p ∣ x1.natAbs := hp.dvd_pow (Nat.dvd_trans (⟨p ^ 4, by grind⟩ : p ∣ p ^ 5) hp5x)
      rcases hp1 with ⟨u, hu⟩
      rw [hu, Nat.mul_pow] at hp5x
      have hp3_pos : p ^ 3 > 0 := Nat.pow_pos (by have := hp.1; omega)
      have hp2u : p ^ 2 ∣ u ^ 3 := by
        have hmul : p ^ 3 * p ^ 2 ∣ p ^ 3 * u ^ 3 := by
          have : p ^ 3 * p ^ 2 = p ^ 5 := by grind
          rw [this]; exact hp5x
        exact (Nat.mul_dvd_mul_iff_left hp3_pos).mp hmul
      have hpu : p ∣ u := hp.dvd_pow (Nat.dvd_trans (⟨p, by grind⟩ : p ∣ p ^ 2) hp2u)
      rcases hpu with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [hu, hv]; grind
    have hp3y : p ^ 3 ∣ y1.natAbs := by
      by_cases hy0 : y1.natAbs = 0
      · rw [hy0]; exact Nat.dvd_zero _
      · have hp1 : p ∣ y1.natAbs := hp.dvd_pow (Nat.dvd_trans (⟨p ^ 4, by grind⟩ : p ∣ p ^ 5) hp5y)
        rcases hp1 with ⟨u, hu⟩
        rw [hu, Nat.mul_pow] at hp5y
        have hp2_pos : p ^ 2 > 0 := Nat.pow_pos (by have := hp.1; omega)
        have hp3u : p ^ 3 ∣ u ^ 2 := by
          have hmul : p ^ 2 * p ^ 3 ∣ p ^ 2 * u ^ 2 := by
            have : p ^ 2 * p ^ 3 = p ^ 5 := by grind
            rw [this]; exact hp5y
          exact (Nat.mul_dvd_mul_iff_left hp2_pos).mp hmul
        have hpu : p ∣ u := hp.dvd_pow (Nat.dvd_trans (⟨p ^ 2, by grind⟩ : p ∣ p ^ 3) hp3u)
        rcases hpu with ⟨v, hv⟩
        rw [hv, Nat.mul_pow] at hp3u
        have hpv : p ∣ v ^ 2 := by
          have hmul : p ^ 2 * p ∣ p ^ 2 * v ^ 2 := by
            have : p ^ 2 * p = p ^ 3 := by grind
            rw [this]; exact hp3u
          exact (Nat.mul_dvd_mul_iff_left hp2_pos).mp hmul
        have hpv1 : p ∣ v := hp.dvd_pow hpv
        rcases hpv1 with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [hu, hv, hw]; grind
    rw [hx1_abs] at hp2x
    rw [hy1_abs] at hp3y
    exact hmax p hp ⟨hp2x, hp3y⟩
  have hg1_rad4 : g1 ∣ rad k1.natAbs ^ 4 := by
    have h1 : g1 ∣ rad g1 ^ 4 := nat_dvd_rad_pow_of_not_prime_pow hg1_pos hg1_not5
    have h2 : rad g1 ∣ rad k1.natAbs := rad_dvd_of_dvd hg1_pos (by omega) hg1_dvd_k1
    rcases h2 with ⟨c, hc⟩
    have h3 : rad g1 ^ 4 ∣ rad k1.natAbs ^ 4 := ⟨c ^ 4, by rw [hc, Nat.mul_pow]⟩
    exact Nat.dvd_trans h1 h3
  let X0 : Int := (x1 ^ 3) / (g1 : Int)
  let Y0 : Int := (y1 ^ 2) / (g1 : Int)
  let K0 : Int := k1 / (g1 : Int)
  have hX0 : (g1 : Int) * X0 = x1 ^ 3 := int_mul_ediv_of_natAbs_dvd hg1_pos hg1_dvd_x13
  have hY0 : (g1 : Int) * Y0 = y1 ^ 2 := int_mul_ediv_of_natAbs_dvd hg1_pos hg1_dvd_y12
  have hK0 : (g1 : Int) * K0 = k1 := int_mul_ediv_of_natAbs_dvd hg1_pos hg1_dvd_k1
  have hsub : X0 - Y0 = K0 := by
    have hmul : (g1 : Int) * (X0 - Y0) = (g1 : Int) * K0 := by
      rw [Int.mul_sub, hX0, hY0, hK0]
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul
  have hX0_ne : X0 ≠ 0 := fun h => by
    have : x1 ^ 3 = 0 := by rw [← hX0, h]; simp
    have : (x1 ^ 3).natAbs = 0 := by rw [this]; rfl
    omega
  have hK0_ne : K0 ≠ 0 := fun h => hk1_ne (by rw [← hK0, h]; simp)
  have hX0_abs : X0.natAbs = (x1 ^ 3).natAbs / g1 := by
    have h1 : g1 * X0.natAbs = (x1 ^ 3).natAbs := by
      have := congrArg Int.natAbs hX0
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact this
    rw [← h1, Nat.mul_div_cancel_left _ hg1_pos]
  have hY0_abs : Y0.natAbs = (y1 ^ 2).natAbs / g1 := by
    have h1 : g1 * Y0.natAbs = (y1 ^ 2).natAbs := by
      have := congrArg Int.natAbs hY0
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact this
    rw [← h1, Nat.mul_div_cancel_left _ hg1_pos]
  have hXY_cop : Nat.gcd X0.natAbs Y0.natAbs = 1 := by
    rw [hX0_abs, hY0_abs]; exact nat_gcd_div_eq_one hg1_pos
  have hsum' : X0 + (-Y0) = K0 := by omega
  have hcop' : Nat.gcd X0.natAbs (-Y0).natAbs = 1 := by rw [Int.natAbs_neg]; exact hXY_cop
  have ⟨hKX_cop, hKY_cop⟩ := int_gcd_sum_coprime hsum' hcop'
  rw [Nat.gcd_comm] at hKX_cop
  rw [Int.natAbs_neg, Nat.gcd_comm] at hKY_cop
  have hdich : 2 * k1.natAbs ≥ (x1 ^ 3).natAbs ∨
      (y1 ≠ 0 ∧ Y0 ≠ 0 ∧ 2 * max X0.natAbs (max Y0.natAbs K0.natAbs) ≤ 3 * X0.natAbs) := by
    by_cases htriv : 2 * k1.natAbs ≥ (x1 ^ 3).natAbs
    · left; exact htriv
    · right
      have hy1_ne : y1 ≠ 0 := by
        intro h0
        have hk_eq' : k1 = x1 ^ 3 := by simp [k1, h0]
        rw [hk_eq'] at htriv
        omega
      have hY0_ne : Y0 ≠ 0 := fun h => by
        have : y1 ^ 2 = 0 := by rw [← hY0, h]; simp
        have := int_sq_pos_of_ne_zero hy1_ne
        omega
      have hK0_abs : g1 * K0.natAbs = k1.natAbs := by
        have := congrArg Int.natAbs hK0
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact this
      have hX0_mul : g1 * X0.natAbs = (x1 ^ 3).natAbs := by
        have := congrArg Int.natAbs hX0
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact this
      have h2K0_lt : 2 * K0.natAbs < X0.natAbs := by
        have h1 : g1 * (2 * K0.natAbs) < g1 * X0.natAbs := by
          have : g1 * (2 * K0.natAbs) = 2 * (g1 * K0.natAbs) := by grind
          rw [this, hK0_abs, hX0_mul]; omega
        exact Nat.lt_of_mul_lt_mul_left h1
      have hY0_le : Y0.natAbs ≤ X0.natAbs + K0.natAbs := by omega
      refine ⟨hy1_ne, hY0_ne, ?_⟩
      omega
  exact ⟨d, x1, y1, k1, g1, X0, Y0, K0, hd1, hx1_eq.symm, hy1_eq.symm, hk_eq, rfl,
         hx1_ne, hk1_ne, hg1_pos, hg1_dvd_k1, hg1_rad4, hX0, hY0, hK0, hsub,
         hX0_ne, hK0_ne, hXY_cop, hKX_cop, hKY_cop, hdich⟩

-- ----------------------------------------------------------------------------
-- SIGN-CASE DICHOTOMY 4: SZPIRO REGIME SPLIT & KODAIRA-NERON MINIMALITY
-- ----------------------------------------------------------------------------

/-- **Szpiro Regime Dichotomy (`c_4^3 - c_6^2 = 1728 * Δ_E`):**
    For nondegenerate `c4, c6, Δ ≠ 0`, dividing by `g0 = gcd(|c4|^3, |c6|^2)` produces pairwise
    coprime nonzero `(X0, Y0, K0)` with `X0 - Y0 = K0`, AND EITHER
    - `|c4|^3 ≥ |c6|^2` (with `M0 ≤ 2 * |X0|`, feeding `f_24`), OR
    - `|c6|^2 > |c4|^3` (with `M0 ≤ 2 * |Y0|`, feeding `f_18`)! -/
theorem szpiro_primitive_reduction {c4 c6 Δ : Int}
    (hc4 : c4 ≠ 0) (hc6 : c6 ≠ 0) (hΔ : Δ ≠ 0)
    (heq : c4 ^ 3 - c6 ^ 2 = 1728 * Δ) :
    ∃ (g0 : Nat) (X0 Y0 K0 : Int),
      g0 > 0 ∧
      g0 = Nat.gcd (c4 ^ 3).natAbs (c6 ^ 2).natAbs ∧
      g0 ∣ (1728 * Δ).natAbs ∧
      (g0 : Int) * X0 = c4 ^ 3 ∧
      (g0 : Int) * Y0 = c6 ^ 2 ∧
      (g0 : Int) * K0 = 1728 * Δ ∧
      X0 - Y0 = K0 ∧
      X0 ≠ 0 ∧ Y0 ≠ 0 ∧ K0 ≠ 0 ∧
      Nat.gcd X0.natAbs Y0.natAbs = 1 ∧
      Nat.gcd X0.natAbs K0.natAbs = 1 ∧
      Nat.gcd Y0.natAbs K0.natAbs = 1 ∧
      (((c4 ^ 3).natAbs ≥ (c6 ^ 2).natAbs ∧ max X0.natAbs (max Y0.natAbs K0.natAbs) ≤ 2 * X0.natAbs) ∨
       ((c6 ^ 2).natAbs > (c4 ^ 3).natAbs ∧ max X0.natAbs (max Y0.natAbs K0.natAbs) ≤ 2 * Y0.natAbs)) := by
  let g0 : Nat := Nat.gcd (c4 ^ 3).natAbs (c6 ^ 2).natAbs
  have hc43_pos : (c4 ^ 3).natAbs > 0 := by rw [int_natAbs_pow]; exact Nat.pow_pos (by omega)
  have hc62_pos : (c6 ^ 2).natAbs > 0 := by rw [int_natAbs_pow]; exact Nat.pow_pos (by omega)
  have hg0_pos : g0 > 0 := Nat.gcd_pos_of_pos_left _ hc43_pos
  have hg0_c4 : g0 ∣ (c4 ^ 3).natAbs := Nat.gcd_dvd_left _ _
  have hg0_c6 : g0 ∣ (c6 ^ 2).natAbs := Nat.gcd_dvd_right _ _
  have hg0_1728Δ : g0 ∣ (1728 * Δ).natAbs := by
    have h1 : (g0 : Int) ∣ c4 ^ 3 := Int.ofNat_dvd_left.mpr hg0_c4
    have h2 : (g0 : Int) ∣ c6 ^ 2 := Int.ofNat_dvd_left.mpr hg0_c6
    have h3 : (g0 : Int) ∣ 1728 * Δ := by rw [← heq]; exact Int.dvd_sub h1 h2
    exact Int.ofNat_dvd_left.mp h3
  let X0 : Int := (c4 ^ 3) / (g0 : Int)
  let Y0 : Int := (c6 ^ 2) / (g0 : Int)
  let K0 : Int := (1728 * Δ) / (g0 : Int)
  have hX0 : (g0 : Int) * X0 = c4 ^ 3 := int_mul_ediv_of_natAbs_dvd hg0_pos hg0_c4
  have hY0 : (g0 : Int) * Y0 = c6 ^ 2 := int_mul_ediv_of_natAbs_dvd hg0_pos hg0_c6
  have hK0 : (g0 : Int) * K0 = 1728 * Δ := int_mul_ediv_of_natAbs_dvd hg0_pos hg0_1728Δ
  have hsub : X0 - Y0 = K0 := by
    have hmul : (g0 : Int) * (X0 - Y0) = (g0 : Int) * K0 := by
      rw [Int.mul_sub, hX0, hY0, hK0, heq]
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul
  have hX0_ne : X0 ≠ 0 := fun h => by
    have : c4 ^ 3 = 0 := by rw [← hX0, h]; simp
    have : (c4 ^ 3).natAbs = 0 := by rw [this]; rfl
    omega
  have hY0_ne : Y0 ≠ 0 := fun h => by
    have : c6 ^ 2 = 0 := by rw [← hY0, h]; simp
    have : (c6 ^ 2).natAbs = 0 := by rw [this]; rfl
    omega
  have hK0_ne : K0 ≠ 0 := fun h => by
    have : 1728 * Δ = 0 := by rw [← hK0, h]; simp
    omega
  have hX0_abs : X0.natAbs = (c4 ^ 3).natAbs / g0 := by
    have h1 : g0 * X0.natAbs = (c4 ^ 3).natAbs := by
      have := congrArg Int.natAbs hX0
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact this
    rw [← h1, Nat.mul_div_cancel_left _ hg0_pos]
  have hY0_abs : Y0.natAbs = (c6 ^ 2).natAbs / g0 := by
    have h1 : g0 * Y0.natAbs = (c6 ^ 2).natAbs := by
      have := congrArg Int.natAbs hY0
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact this
    rw [← h1, Nat.mul_div_cancel_left _ hg0_pos]
  have hXY_cop : Nat.gcd X0.natAbs Y0.natAbs = 1 := by
    rw [hX0_abs, hY0_abs]; exact nat_gcd_div_eq_one hg0_pos
  have hsum' : X0 + (-Y0) = K0 := by omega
  have hcop' : Nat.gcd X0.natAbs (-Y0).natAbs = 1 := by rw [Int.natAbs_neg]; exact hXY_cop
  have ⟨hKX_cop, hKY_cop⟩ := int_gcd_sum_coprime hsum' hcop'
  rw [Nat.gcd_comm] at hKX_cop
  rw [Int.natAbs_neg, Nat.gcd_comm] at hKY_cop
  have hK0_le : K0.natAbs ≤ X0.natAbs + Y0.natAbs := by omega
  have hX0_mul : g0 * X0.natAbs = (c4 ^ 3).natAbs := by
    have := congrArg Int.natAbs hX0
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  have hY0_mul : g0 * Y0.natAbs = (c6 ^ 2).natAbs := by
    have := congrArg Int.natAbs hY0
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  have hdich : ((c4 ^ 3).natAbs ≥ (c6 ^ 2).natAbs ∧ max X0.natAbs (max Y0.natAbs K0.natAbs) ≤ 2 * X0.natAbs) ∨
      ((c6 ^ 2).natAbs > (c4 ^ 3).natAbs ∧ max X0.natAbs (max Y0.natAbs K0.natAbs) ≤ 2 * Y0.natAbs) := by
    by_cases hge : (c4 ^ 3).natAbs ≥ (c6 ^ 2).natAbs
    · left
      have hYX : Y0.natAbs ≤ X0.natAbs := Nat.le_of_mul_le_mul_left (by rw [hX0_mul, hY0_mul]; exact hge) hg0_pos
      exact ⟨hge, by omega⟩
    · right
      have hgt : (c6 ^ 2).natAbs > (c4 ^ 3).natAbs := by omega
      have hXY : X0.natAbs ≤ Y0.natAbs := Nat.le_of_mul_le_mul_left (by rw [hX0_mul, hY0_mul]; omega) hg0_pos
      exact ⟨hgt, by omega⟩
  exact ⟨g0, X0, Y0, K0, hg0_pos, rfl, hg0_1728Δ, hX0, hY0, hK0, hsub,
         hX0_ne, hY0_ne, hK0_ne, hXY_cop, hKX_cop, hKY_cop, hdich⟩

/-- **Kodaira–Néron Minimality Divisibility Bound for `g0 = gcd(|c4|^3, |c6|^2)`:**
    If `v_2(g0) ≤ e2` (`e2 = 6` semistable, `21` minimal), `v_3(g0) ≤ e3` (`3` semistable, `16` minimal),
    and `v_p(g0) ≤ 10` for every prime `p ≥ 5`, then `g0 ∣ 2^e2 * 3^e3 * (radGe5 g0)^10`. -/
theorem szpiro_kodaira_g0_bound {g0 e2 e3 : Nat} (hg0 : g0 > 0)
    (h2 : ¬ (2 ^ (e2 + 1) ∣ g0))
    (h3 : ¬ (3 ^ (e3 + 1) ∣ g0))
    (hp : ∀ p : Nat, IsPrime p → p ≥ 5 → ¬ (p ^ 11 ∣ g0)) :
    g0 ∣ 2 ^ e2 * 3 ^ e3 * radGe5 g0 ^ 10 := by
  let m := stripFactor g0 2
  have hm_pos : m > 0 := stripFactor_pos hg0
  have hspec2 : 2 ^ padicExp g0 2 * m = g0 := padicExp_spec hg0 (by decide)
  have ha2 : padicExp g0 2 ≤ e2 := padicExp_le_of_not_dvd hg0 (by decide) h2
  have hd2 : 2 ^ padicExp g0 2 ∣ 2 ^ e2 := ⟨2 ^ (e2 - padicExp g0 2), by rw [← Nat.pow_add, Nat.add_sub_of_le ha2]⟩
  let u := stripFactor m 3
  have hu_pos : u > 0 := stripFactor_pos hm_pos
  have hspec3 : 3 ^ padicExp m 3 * u = m := padicExp_spec hm_pos (by decide)
  have hm_dvd : m ∣ g0 := stripFactor_dvd g0 2
  have h3m : ¬ (3 ^ (e3 + 1) ∣ m) := fun hd => h3 (Nat.dvd_trans hd hm_dvd)
  have ha3 : padicExp m 3 ≤ e3 := padicExp_le_of_not_dvd hm_pos (by decide) h3m
  have hd3 : 3 ^ padicExp m 3 ∣ 3 ^ e3 := ⟨3 ^ (e3 - padicExp m 3), by rw [← Nat.pow_add, Nat.add_sub_of_le ha3]⟩
  have hu_not11 : ∀ q : Nat, IsPrime q → ¬ (q ^ 11 ∣ u) := by
    intro q hq hqu
    have hq_u : q ∣ u := Nat.dvd_trans (⟨q ^ 10, by grind⟩ : q ∣ q ^ 11) hqu
    have hne3 : q ≠ 3 := fun heq => stripFactor_not_dvd hm_pos (by decide) (heq ▸ hq_u)
    have hq_m : q ∣ m := Nat.dvd_trans hq_u (stripFactor_dvd m 3)
    have hne2 : q ≠ 2 := fun heq => stripFactor_not_dvd hg0 (by decide) (heq ▸ hq_m)
    have hq_ge5 : q ≥ 5 := hq.ge5_of_ne23 hne2 hne3
    exact hp q hq hq_ge5 (Nat.dvd_trans hqu (Nat.dvd_trans (stripFactor_dvd m 3) hm_dvd))
  have hdu : u ∣ radGe5 g0 ^ 10 := nat_dvd_rad_pow_of_not_prime_pow hu_pos hu_not11
  have hg0_eq : 2 ^ padicExp g0 2 * 3 ^ padicExp m 3 * u = g0 := by
    rw [Nat.mul_assoc, hspec3, hspec2]
  have htarget := Nat.mul_dvd_mul (Nat.mul_dvd_mul hd2 hd3) hdu
  rwa [hg0_eq] at htarget

/-- **Conductor Divisibility Preservation for Additive Elliptic Curves:**
    If every prime `p ≥ 5` with `p ∣ Δ` satisfies `p ∣ N_E` and every additive prime `p ≥ 5`
    with `p ∣ g0` satisfies `p^2 ∣ N_E` (where `g0 ∣ 1728 * Δ`), then
    `radGe5 Δ * radGe5 g0 ∣ N_E`!
    Together with `β + 10 ≤ 2 * β` (`β ≥ 10`), this proves that additive reduction primes `p ≥ 5`
    do NOT increase the conductor exponent `β` in Szpiro's conjecture! -/
theorem szpiro_conductor_dvd {Δ g0 N_E : Nat}
    (hΔ : Δ > 0) (hg0 : g0 > 0) (_hNE : N_E > 0)
    (hg0_dvd : g0 ∣ 1728 * Δ)
    (hbad : ∀ p : Nat, IsPrime p → p ≥ 5 → p ∣ Δ → p ∣ N_E)
    (hadd : ∀ p : Nat, IsPrime p → p ≥ 5 → p ∣ g0 → p ^ 2 ∣ N_E) :
    radGe5 Δ * radGe5 g0 ∣ N_E := by
  have hg0_rad_dvd : radGe5 g0 ∣ radGe5 Δ := by
    rw [← radGe5_mul_1728 hΔ]
    exact radGe5_dvd_of_dvd hg0 (Nat.mul_pos (by decide : 1728 > 0) hΔ) hg0_dvd
  -- Prove by strong induction on `A` that if `A` is squarefree, `B ∣ A`, every prime `p ∣ A` divides `N_E`,
  -- and every prime `p ∣ B` satisfies `p^2 ∣ N_E`, then `A * B ∣ N_E`.
  have helper : ∀ (A B : Nat), A > 0 → B > 0 → B ∣ A →
      (∀ p : Nat, IsPrime p → ¬ (p ^ 2 ∣ A)) →
      (∀ p : Nat, IsPrime p → p ∣ A → p ∣ N_E) →
      (∀ p : Nat, IsPrime p → p ∣ B → p ^ 2 ∣ N_E) →
      A * B ∣ N_E := by
    intro A
    induction A using Nat.strongRecOn with
    | ind A ih =>
      intro B hA hB hBA hsqf hA_N hB_N
      by_cases hA2 : A ≥ 2
      · let p := minFac A
        have hp : IsPrime p := minFac_isPrime hA2
        have hpA : p ∣ A := minFac_dvd hA2
        have hA' : A / p < A := Nat.div_lt_self hA (by have := hp.1; omega)
        have hA'pos : A / p > 0 := Nat.div_pos (Nat.le_of_dvd hA hpA) (by have := hp.1; omega)
        have hp_not_A' : ¬ (p ∣ A / p) := by
          intro hd
          have : p ^ 2 ∣ A := by
            rw [Nat.pow_two]
            have := Nat.mul_dvd_mul_left p hd
            rwa [Nat.mul_div_cancel' hpA] at this
          exact hsqf p hp this
        have hcop_pA' : Nat.gcd p (A / p) = 1 := by
          rcases hp.2 _ (Nat.gcd_dvd_left p (A / p)) with h1 | h2
          · exact h1
          · exfalso
            have hr : Nat.gcd p (A / p) ∣ A / p := Nat.gcd_dvd_right p (A / p)
            rw [h2] at hr
            exact hp_not_A' hr
        by_cases hpB : p ∣ B
        · have hB'pos : B / p > 0 := Nat.div_pos (Nat.le_of_dvd hB hpB) (by have := hp.1; omega)
          have hB'A' : B / p ∣ A / p := by
            have h1 : p * (B / p) ∣ p * (A / p) := by
              rw [Nat.mul_div_cancel' hpB, Nat.mul_div_cancel' hpA]; exact hBA
            exact (Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)).mp h1
          have hrec := ih (A / p) hA' (B / p) hA'pos hB'pos hB'A'
            (fun q hq hq2 => hsqf q hq (Nat.dvd_trans hq2 ⟨p, (Nat.div_mul_cancel hpA).symm⟩))
            (fun q hq hqA' => hA_N q hq (Nat.dvd_trans hqA' ⟨p, (Nat.div_mul_cancel hpA).symm⟩))
            (fun q hq hqB' => hB_N q hq (Nat.dvd_trans hqB' ⟨p, (Nat.div_mul_cancel hpB).symm⟩))
          have hp2N : p ^ 2 ∣ N_E := hB_N p hp hpB
          have hcop_pB' : Nat.gcd p (B / p) = 1 := by
            have hd : Nat.gcd p (B / p) ∣ Nat.gcd p (A / p) :=
              Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hB'A')
            rw [hcop_pA'] at hd; exact Nat.eq_one_of_dvd_one hd
          have hcop_prod : Nat.gcd (p ^ 2) ((A / p) * (B / p)) = 1 := by
            have h1 : Nat.gcd p ((A / p) * (B / p)) = 1 := nat_coprime_mul_right hcop_pA' hcop_pB'
            rw [Nat.gcd_comm] at h1 ⊢
            exact nat_coprime_pow_right h1 2
          rcases hp2N with ⟨k, hk⟩
          have hdivk : (A / p) * (B / p) ∣ k := by
            rw [hk] at hrec
            exact nat_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop_prod) hrec
          rcases hdivk with ⟨j, hj⟩
          refine ⟨j, ?_⟩
          have hAB : A * B = p ^ 2 * ((A / p) * (B / p)) := by
            have eA : p * (A / p) = A := Nat.mul_div_cancel' hpA
            have eB : p * (B / p) = B := Nat.mul_div_cancel' hpB
            rw [← eA, ← eB]; grind
          rw [hk, hj, hAB]; grind
        · have hBA' : B ∣ A / p := by
            have hcop_pB : Nat.gcd B p = 1 := by
              rw [Nat.gcd_comm]
              rcases hp.2 _ (Nat.gcd_dvd_left p B) with h1 | h2
              · exact h1
              · exfalso; exact hpB (h2 ▸ Nat.gcd_dvd_right p B)
            have hBA'' : B ∣ p * (A / p) := by rw [Nat.mul_div_cancel' hpA]; exact hBA
            exact nat_dvd_of_dvd_mul_left hcop_pB hBA''
          have hrec := ih (A / p) hA' B hA'pos hB hBA'
            (fun q hq hq2 => hsqf q hq (Nat.dvd_trans hq2 ⟨p, (Nat.div_mul_cancel hpA).symm⟩))
            (fun q hq hqA' => hA_N q hq (Nat.dvd_trans hqA' ⟨p, (Nat.div_mul_cancel hpA).symm⟩))
            hB_N
          have hpN : p ∣ N_E := hA_N p hp hpA
          have hcop_pB : Nat.gcd p B = 1 := by
            rcases hp.2 _ (Nat.gcd_dvd_left p B) with h1 | h2
            · exact h1
            · exfalso; exact hpB (h2 ▸ Nat.gcd_dvd_right p B)
          have hcop_prod : Nat.gcd p ((A / p) * B) = 1 := nat_coprime_mul_right hcop_pA' hcop_pB
          rcases hpN with ⟨k, hk⟩
          have hdivk : (A / p) * B ∣ k := by
            rw [hk] at hrec
            exact nat_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop_prod) hrec
          rcases hdivk with ⟨j, hj⟩
          refine ⟨j, ?_⟩
          have hAB : A * B = p * ((A / p) * B) := by
            have eA : p * (A / p) = A := Nat.mul_div_cancel' hpA
            calc A * B = (p * (A / p)) * B := by rw [eA]
              _ = p * ((A / p) * B) := Nat.mul_assoc p (A / p) B
          rw [hk, hj, hAB]; grind
      · have hA1 : A = 1 := by omega
        have hB1 : B = 1 := Nat.eq_one_of_dvd_one (hA1 ▸ hBA)
        rw [hA1, hB1]; exact Nat.one_dvd _
  have hsqf_rad : ∀ n : Nat, n > 0 → ∀ p : Nat, IsPrime p → ¬ (p ^ 2 ∣ rad n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn p hp hp2
      by_cases hn2 : n ≥ 2
      · have hrad_eq : rad n = minFac n * rad (stripFactor n (minFac n)) := by
          conv => lhs; unfold rad
          simp [hn2]
        rw [hrad_eq] at hp2
        let q := minFac n
        have hq : IsPrime q := minFac_isPrime hn2
        have hlt : stripFactor n q < n := stripFactor_lt hn hq.1 (minFac_dvd hn2)
        have hspos : stripFactor n q > 0 := stripFactor_pos hn
        by_cases hpq : p = q
        · rw [hpq, Nat.pow_two] at hp2
          have hd : q ∣ rad (stripFactor n q) :=
            (Nat.mul_dvd_mul_iff_left (by have := hq.1; omega)).mp hp2
          exact stripFactor_not_dvd hn hq.1 ((prime_dvd_rad_iff hspos hq).mp hd)
        · have hcop : Nat.gcd (p ^ 2) q = 1 := by
            rw [Nat.gcd_comm]
            exact nat_coprime_pow_right (hq.coprime_of_ne hp (fun h => hpq h.symm)) 2
          have hd : p ^ 2 ∣ rad (stripFactor n q) := nat_dvd_of_dvd_mul_left hcop hp2
          exact ih (stripFactor n q) hlt hspos p hp hd
      · have hn1 : n = 1 := by omega
        rw [hn1, rad_one] at hp2
        have hle := Nat.le_of_dvd (by decide) hp2
        have hp_ge2 := hp.1
        have : p ^ 2 ≥ 4 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hp_ge2 hp_ge2
        omega
  exact helper (radGe5 Δ) (radGe5 g0) (radGe5_pos hΔ) (radGe5_pos hg0) hg0_rad_dvd
    (hsqf_rad (stripFactor (stripFactor Δ 2) 3) (stripFactor_pos (stripFactor_pos hΔ)))
    (fun p hp hpd => let ⟨hge5, hd⟩ := (prime_dvd_radGe5_iff hΔ hp).mp hpd; hbad p hp hge5 hd)
    (fun p hp hpg => let ⟨hge5, hg⟩ := (prime_dvd_radGe5_iff hg0 hp).mp hpg; hadd p hp hge5 hg)

-- ============================================================================
-- PART 6: AXIOM-FREE `RealLogField` INTERFACE & ELEMENTARY BRIDGE LEMMAS
-- ============================================================================

/-- Axiom-free typeclass capturing the standard ordered-field + `log`/`exp` properties of `ℝ`
    compatible with our kernel-certified `Q` enclosures. -/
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

def rpow (x y : R) : R := RealLogField.exp (y * RealLogField.log x)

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

theorem add_zero' (a : R) : a + 0 = a := by
  rw [RealLogField.add_comm, RealLogField.zero_add]

theorem mul_one' (a : R) : a * 1 = a := by
  rw [RealLogField.mul_comm, RealLogField.one_mul]

theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [RealLogField.mul_comm, RealLogField.left_distrib, RealLogField.mul_comm c a, RealLogField.mul_comm c b]

theorem neg_add_cancel' (a : R) : (-a) + a = 0 := by
  rw [RealLogField.add_comm, RealLogField.add_neg_cancel]

theorem add_neg_cancel_right' (a b : R) : (a + b) - b = a := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']

theorem sub_add_cancel' (a b : R) : (a - b) + b = a := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.add_assoc, neg_add_cancel', add_zero']

theorem mul_zero' (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by
    rw [← RealLogField.left_distrib, RealLogField.zero_add]
  have h2 := congrArg (fun t => t - a * 0) h
  rw [add_neg_cancel_right', RealLogField.sub_eq_add_neg, RealLogField.add_neg_cancel] at h2
  exact h2

theorem zero_mul' (a : R) : 0 * a = 0 := by
  rw [RealLogField.mul_comm]; exact mul_zero' a

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← right_distrib', neg_add_cancel', zero_mul']
  have h2 := congrArg (fun t => t - a * b) h
  rw [add_neg_cancel_right', RealLogField.sub_eq_add_neg, RealLogField.zero_add] at h2
  exact h2

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  rw [RealLogField.mul_comm, neg_mul', RealLogField.mul_comm]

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
    unfold Q.mk'
    simp [Int.natCast_mul]
  rw [ofNatR, hq, RealLogField.ofQ_mul]; rfl

theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m + ofNatR n := by
  have hq : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n := by
    unfold Q.ofNat
    show ⟨((m + n : Nat) : Int), 1, Nat.zero_lt_one⟩ =
         Q.mk' ((m : Int) * (1 : Nat) + (n : Int) * (1 : Nat)) (1 * 1) (Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one)
    unfold Q.mk'
    simp [Int.natCast_add]
  rw [ofNatR, hq, RealLogField.ofQ_add]; rfl

theorem ofNatR_pow (m : Nat) : ∀ k : Nat, ofNatR (R := R) (m ^ k) = powR (ofNatR m) k
  | 0 => RealLogField.ofQ_one
  | k + 1 => by
    rw [Nat.pow_succ, ofNatR_mul, ofNatR_pow m k]; rfl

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

theorem exp_neg_mul_pos {x : R} : RealLogField.exp (-x) * RealLogField.exp x = 1 := by
  rw [← RealLogField.exp_add, neg_add_cancel', ← RealLogField.log_one, RealLogField.exp_log RealLogField.zero_lt_one]

theorem inv_exp_eq_exp_neg (x : R) : RealLogField.inv (RealLogField.exp x) = RealLogField.exp (-x) := by
  have hpos := RealLogField.exp_pos x
  have h1 : RealLogField.exp (-x) * RealLogField.exp x * RealLogField.inv (RealLogField.exp x) =
            1 * RealLogField.inv (RealLogField.exp x) := congrArg (· * RealLogField.inv (RealLogField.exp x)) exp_neg_mul_pos
  rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hpos), mul_one', RealLogField.one_mul] at h1
  exact h1.symm

theorem ofQ_inv_lt_exp_neg {q : Q} {c : Nat} (hq : (0 : Q) ≤ q) (hc : c > 0)
    (hub : expUb q 12 < Q.ofNat c) :
    RealLogField.ofQ (R := R) (Q.frac 1 c hc) < RealLogField.exp (-(RealLogField.ofQ q)) := by
  have hexp_le : RealLogField.exp (RealLogField.ofQ (R := R) q) ≤ RealLogField.ofQ (expUb q 12) :=
    RealLogField.exp_ofQ_ub q hq 12
  have hlt : RealLogField.exp (RealLogField.ofQ (R := R) q) < ofNatR c :=
    lt_of_le_of_lt' hexp_le (ofQ_lt_iff.mpr hub)
  have hpos_e := RealLogField.exp_pos (RealLogField.ofQ (R := R) q)
  have hpos_c : (0 : R) < ofNatR c := ofNatR_pos hc
  have h1 := mul_lt_mul_of_pos_left' (inv_pos' hpos_e) hlt
  rw [RealLogField.mul_comm (RealLogField.inv _) (RealLogField.exp _),
      RealLogField.mul_inv_cancel _ (ne_of_gt hpos_e), inv_exp_eq_exp_neg] at h1
  have h2 := mul_lt_mul_of_pos_right' (inv_pos' hpos_c) h1
  rw [RealLogField.one_mul, RealLogField.mul_assoc,
      RealLogField.mul_inv_cancel _ (ne_of_gt hpos_c), mul_one'] at h2
  have hfrac : RealLogField.ofQ (R := R) (Q.frac 1 c hc) = RealLogField.inv (ofNatR c) := by
    have hq_eq : Q.frac 1 c hc = Q.inv (Q.ofNat c) := by
      unfold Q.frac Q.inv Q.ofNat
      have hcI : ((c : Int) > 0) := by omega
      simp only [hcI, dite_true, Int.natAbs_natCast]
      rfl
    rw [hq_eq, RealLogField.ofQ_inv (Q.ofNat c) (by show (c : Int) ≠ 0; omega)]
    rfl
  rwa [hfrac]

/-- Key resolution contradiction lemma: if `p * log(|z|) < p_0 * L2_lo` with `p ≥ p_0` and `|z| ≥ 2`,
    derive `False`! -/
theorem contradiction_of_plogz_lt {p p0 zabs : Nat} (hp : p ≥ p0) (hz : zabs ≥ 2)
    (hlt : ofNatR (R := R) p * RealLogField.log (ofNatR zabs) <
           ofNatR p0 * RealLogField.ofQ L2_lo) : False := by
  have hl2 : RealLogField.ofQ (R := R) L2_lo ≤ RealLogField.log (ofNatR 2) :=
    RealLogField.log_L2_bounds.1
  have hlz : RealLogField.log (ofNatR (R := R) 2) ≤ RealLogField.log (ofNatR zabs) :=
    RealLogField.log_mono (ofNatR_pos (by decide : 2 > 0)) (ofNatR_le hz)
  have hl2_le_z : RealLogField.ofQ (R := R) L2_lo ≤ RealLogField.log (ofNatR zabs) :=
    RealLogField.le_trans hl2 hlz
  have hp_le : ofNatR (R := R) p0 ≤ ofNatR p := ofNatR_le hp
  have hL2_nn : (0 : R) ≤ RealLogField.ofQ L2_lo := ofQ_nonneg (by decide)
  have h1 : ofNatR (R := R) p0 * RealLogField.ofQ L2_lo ≤ ofNatR p * RealLogField.ofQ L2_lo :=
    mul_le_mul_of_nonneg_right' hL2_nn hp_le
  have h2 : ofNatR (R := R) p * RealLogField.ofQ L2_lo ≤ ofNatR p * RealLogField.log (ofNatR zabs) :=
    mul_le_mul_of_nonneg_left' (ofQ_nonneg (by show (0 : Int) * 1 ≤ (p : Int) * 1; omega)) hl2_le_z
  exact not_le_of_lt hlt (RealLogField.le_trans h1 h2)

end RealLogField
end GenFermat23pSzpiro
