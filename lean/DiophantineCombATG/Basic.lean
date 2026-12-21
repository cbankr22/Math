/-
  DiophantineCombATG/Basic.lean
  Zero-dependency Lean 4.34.1 foundation for Flagship Family 007 (`DiophantineCombATG`):
  1. Exact GCD-reduced rational arithmetic (`Q`) with verified algebraic & order laws.
  2. Exact rational interval arithmetic (`IV`) and outward-rounded fixed-scale (`10^12`)
     interval arithmetic (`FIV`) with proved soundness lemmas (`fdivInt_mul_le`, `le_cdivInt_mul`,
     `fivOfQ_sound`, `fivAdd`, `fivSub`, `fivScale`, `fivMul`, `fivDivPosFIV`, `fivLogPos`,
     `fivFEnt`).
  3. Pure-kernel (`decide`) 12-digit certified transcendental enclosures (`log 2`, `log 3`,
     `log 5`, `log 7`, `pi`, `eulerGamma`, `gamma0`, `S0`, `S1`) and general `logLo`/`logHi`.
  4. Computable elementary number theory (`IsPrime`, `Decidable (IsPrime p)`, `minFac`,
     `stripFactor`, `padicVal`, `primeDivisors`, `primeSupport`) with complete pure-Lean proofs.
  5. Family 007 combinatorial predicates (`IsKFull`, `IsKthPower`, `IsBipartiteKthQuad`,
     `IsKthPowerDiophQuad`, `IsBipartiteKthQuint`, `IsKthPowerDiophQuint`, `HilbertCube`,
     `InfHilbertCube`) with elementary lemmas.
  6. Axiom-free `RealLogField` interface (`ℝ` ordered field + `log`/`exp`/`natFloor`/`rpow`)
     and derived algebra, `powR`, `rpow`, `sumMapR`, and `log_eq_sum_padicVal` bridge lemmas.
-/

namespace DiophantineCombATG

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
  if _h : a.num > 0 then
    mk' (a.den : Int) a.num.natAbs (by omega)
  else if _h' : a.num < 0 then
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

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _
theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨ b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hdb : (b.den : Int) > 0 := den_pos_int b
  have hdc : (c.den : Int) > 0 := den_pos_int c
  have s1 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ c.den)
  have s2 := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ a.den)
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
  have s1 := Int.mul_lt_mul_of_pos_right h1 hdc
  have s2 := Int.mul_lt_mul_of_pos_right h2 hda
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
  have s1 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ c.den)
  have s2 := Int.mul_lt_mul_of_pos_right h2 hda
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
  have s1 := Int.mul_lt_mul_of_pos_right h1 hdc
  have s2 := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ a.den)
  have comb : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have p1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    have p2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    have p3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right comb (by omega)

theorem le_max_left (a b : Q) : a ≤ Q.max a b := by
  unfold Q.max
  split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : Q) : b ≤ Q.max a b := by
  unfold Q.max
  split
  · exact le_refl b
  · rename_i h; show b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega

theorem max_le {a b c : Q} (ha : a ≤ c) (hb : b ≤ c) : Q.max a b ≤ c := by
  unfold Q.max
  split
  · exact hb
  · exact ha

theorem min_le_left (a b : Q) : Q.min a b ≤ a := by
  unfold Q.min
  split
  · exact le_refl a
  · rename_i h; show b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega

theorem min_le_right (a b : Q) : Q.min a b ≤ b := by
  unfold Q.min
  split
  · assumption
  · exact le_refl b

theorem le_min {a b c : Q} (ha : c ≤ a) (hb : c ≤ b) : c ≤ Q.min a b := by
  unfold Q.min
  split
  · exact ha
  · exact hb

end Q

-- ============================================================================
-- PART 2: EXACT RATIONAL INTERVALS (`IV`) & FIXED-SCALE `10^12` INTERVALS (`FIV`)
-- ============================================================================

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

/-- Floor division `⌊a / b⌋` for `b > 0` (`Int.ediv` rounds toward `-∞` when `b > 0`). -/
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

def fivLoQ (a : FIV) : Q := ⟨a.1, S12, S12_pos⟩
def fivHiQ (a : FIV) : Q := ⟨a.2, S12, S12_pos⟩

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

def fivMul (a b : FIV) : FIV :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (fdivInt lo S12I, cdivInt hi S12I)

/-- Divide any `FIV` `a` by a strictly positive `FIV` `b` (`b.1 > 0`). -/
def fivDivPosFIV (a b : FIV) : FIV :=
  let lo :=
    if a.1 ≥ 0 then fdivInt (a.1 * S12I) b.2
    else fdivInt (a.1 * S12I) b.1
  let hi :=
    if a.2 ≥ 0 then cdivInt (a.2 * S12I) b.1
    else cdivInt (a.2 * S12I) b.2
  (lo, hi)

def fivInvPos (b : FIV) : FIV :=
  (fdivInt (S12I * S12I) b.2, cdivInt (S12I * S12I) b.1)

def fivDivNat (a : FIV) (k : Nat) : FIV :=
  let ki : Int := (k : Int)
  (fdivInt a.1 ki, cdivInt a.2 ki)

def fivMax (a b : FIV) : FIV := (max a.1 b.1, max a.2 b.2)
def fivMin (a b : FIV) : FIV := (min a.1 b.1, min a.2 b.2)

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

-- Fast-converging rational identities:
--   2 = (5/4)^3 * (128/125)            (y = 1/9, 3/253)
--   3 = 2 * (5/4) * (6/5)              (y = 1/9, 1/11)
--   5 = 4 * (5/4)                      (y = 1/9)
--   7 = 8 * (8/7)^(-1)                 (y = 1/15)
def log2_lo_raw : Q := Q.ofInt 3 * logAt1Lo (Q.frac 5 4) 8 + logAt1Lo (Q.frac 128 125) 5
def log2_hi_raw : Q := Q.ofInt 3 * logAt1Hi (Q.frac 5 4) 8 + logAt1Hi (Q.frac 128 125) 5
def log3_lo_raw : Q := log2_lo_raw + logAt1Lo (Q.frac 5 4) 8 + logAt1Lo (Q.frac 6 5) 8
def log3_hi_raw : Q := log2_hi_raw + logAt1Hi (Q.frac 5 4) 8 + logAt1Hi (Q.frac 6 5) 8
def log5_lo_raw : Q := Q.ofInt 2 * log2_lo_raw + logAt1Lo (Q.frac 5 4) 8
def log5_hi_raw : Q := Q.ofInt 2 * log2_hi_raw + logAt1Hi (Q.frac 5 4) 8
def log7_lo_raw : Q := Q.ofInt 3 * log2_lo_raw - logAt1Hi (Q.frac 8 7) 7
def log7_hi_raw : Q := Q.ofInt 3 * log2_hi_raw - logAt1Lo (Q.frac 8 7) 7

-- Certified 12-digit `S12`-scaled integer endpoints for `log 2`, `log 3`, `log 5`, `log 7`:
def L2_lo12 : Int := 693147180559
def L2_hi12 : Int := 693147180560
def L3_lo12 : Int := 1098612288668
def L3_hi12 : Int := 1098612288669
def L5_lo12 : Int := 1609437912434
def L5_hi12 : Int := 1609437912435
def L7_lo12 : Int := 1945910149055
def L7_hi12 : Int := 1945910149056

def L2_lo : Q := ⟨L2_lo12, S12, S12_pos⟩
def L2_hi : Q := ⟨L2_hi12, S12, S12_pos⟩
def L3_lo : Q := ⟨L3_lo12, S12, S12_pos⟩
def L3_hi : Q := ⟨L3_hi12, S12, S12_pos⟩
def L5_lo : Q := ⟨L5_lo12, S12, S12_pos⟩
def L5_hi : Q := ⟨L5_hi12, S12, S12_pos⟩
def L7_lo : Q := ⟨L7_lo12, S12, S12_pos⟩
def L7_hi : Q := ⟨L7_hi12, S12, S12_pos⟩

theorem log2_cert : L2_lo < log2_lo_raw ∧ log2_hi_raw < L2_hi := by decide
theorem log3_cert : L3_lo < log3_lo_raw ∧ log3_hi_raw < L3_hi := by decide
theorem log5_cert : L5_lo < log5_lo_raw ∧ log5_hi_raw < L5_hi := by decide
theorem log7_cert : L7_lo < log7_lo_raw ∧ log7_hi_raw < L7_hi := by decide

def L2_FIV : FIV := (L2_lo12, L2_hi12)
def L3_FIV : FIV := (L3_lo12, L3_hi12)
def L5_FIV : FIV := (L5_lo12, L5_hi12)
def L7_FIV : FIV := (L7_lo12, L7_hi12)
def L6_FIV : FIV := fivAdd L2_FIV L3_FIV
def L12_FIV : FIV := fivAdd (fivScale 2 L2_FIV) L3_FIV

-- Exact alternating series for `arctan(1/m)` (`m ≥ 2`) and Machin's formula for `π`:
def arctanInvPair (m : Nat) (hm : m > 0) (N : Nat) : Q × Q :=
  let invM := Q.frac 1 m hm
  let invM2 := invM * invM
  let rec go (j : Nat) (p acc : Q) : Nat → Q × Q
    | 0 =>
      let nxt := p / Q.ofNat (2 * j + 1)
      if j % 2 == 0 then (acc, acc + nxt) else (acc - nxt, acc)
    | fuel + 1 =>
      let term := p / Q.ofNat (2 * j + 1)
      let acc' := if j % 2 == 0 then acc + term else acc - term
      go (j + 1) (p * invM2) acc' fuel
  go 0 invM 0 N

def pi_lo_raw : Q :=
  let a5 := arctanInvPair 5 (by decide) 10
  let a239 := arctanInvPair 239 (by decide) 4
  Q.ofInt 16 * a5.1 - Q.ofInt 4 * a239.2

def pi_hi_raw : Q :=
  let a5 := arctanInvPair 5 (by decide) 10
  let a239 := arctanInvPair 239 (by decide) 4
  Q.ofInt 16 * a5.2 - Q.ofInt 4 * a239.1

def PI_lo12 : Int := 3141592653589
def PI_hi12 : Int := 3141592653590
def PI_lo : Q := ⟨PI_lo12, S12, S12_pos⟩
def PI_hi : Q := ⟨PI_hi12, S12, S12_pos⟩
def PI_FIV : FIV := (PI_lo12, PI_hi12)

theorem pi_cert : PI_lo < pi_lo_raw ∧ pi_hi_raw < PI_hi := by decide

-- Euler-Mascheroni `γ` via `OAI-Beal` Section 4.2 (`n = 20`) and `Γ_0 = γ + log(2π)`:
def harmonicSum : Nat → Q
  | 0 => 0
  | n + 1 => harmonicSum n + Q.frac 1 (n + 1) (Nat.succ_pos n)

def gamma_em_base : Q :=
  harmonicSum 20 - Q.frac 1 40 + Q.frac 1 4800 - Q.frac 1 19200000

def log20_lo : Q := Q.ofInt 2 * L2_lo + L5_lo
def log20_hi : Q := Q.ofInt 2 * L2_hi + L5_hi

def gamma_lo_raw : Q := gamma_em_base - log20_hi
def gamma_hi_raw : Q := gamma_em_base + Q.frac 1 16128000000 - log20_lo

def GAMMA_lo12 : Int := 577215664835
def GAMMA_hi12 : Int := 577215664906
def GAMMA_lo : Q := ⟨GAMMA_lo12, S12, S12_pos⟩
def GAMMA_hi : Q := ⟨GAMMA_hi12, S12, S12_pos⟩
def GAMMA_FIV : FIV := (GAMMA_lo12, GAMMA_hi12)

theorem gamma_cert : GAMMA_lo < gamma_lo_raw ∧ gamma_hi_raw < GAMMA_hi := by decide

def logScale (t : Q) : Int × Q :=
  let rec up (n : Int) (x : Q) : Nat → Int × Q
    | 0 => (n, x)
    | fuel + 1 =>
      if x > Q.frac 4 3 then up (n + 1) (x / Q.ofInt 2) fuel
      else if x < Q.frac 2 3 then up (n - 1) (x * Q.ofInt 2) fuel
      else (n, x)
  up 0 t 128

def logLo (t : Q) (N : Nat := 7) : Q :=
  if t == 1 then 0 else
  let (n, x) := logScale t
  let base := if n ≥ 0 then Q.ofInt n * L2_lo else Q.ofInt n * L2_hi
  base + logAt1Lo x N

def logHi (t : Q) (N : Nat := 7) : Q :=
  if t == 1 then 0 else
  let (n, x) := logScale t
  let base := if n ≥ 0 then Q.ofInt n * L2_hi else Q.ofInt n * L2_lo
  base + logAt1Hi x N

/-- Zero-GCD rigorous `log(num / den)` in `FIV` for `den < num` and `2 * num ≤ 3 * den`.
    Uses 8 odd powers (`y^1 .. y^15`) + exact geometric tail at `17` for full `10^12` precision. -/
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
  let p13 : Nat := (p11 * y2_lo) / S12
  let p15 : Nat := (p13 * y2_lo) / S12
  let lo : Nat := 2 * (p1 + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11 + p13 / 13 + p15 / 15)
  let y2_hi : Nat := (y_hi * y_hi + S12 - 1) / S12
  let q1 : Nat := y_hi
  let q3 : Nat := (q1 * y2_hi + S12 - 1) / S12
  let q5 : Nat := (q3 * y2_hi + S12 - 1) / S12
  let q7 : Nat := (q5 * y2_hi + S12 - 1) / S12
  let q9 : Nat := (q7 * y2_hi + S12 - 1) / S12
  let q11 : Nat := (q9 * y2_hi + S12 - 1) / S12
  let q13 : Nat := (q11 * y2_hi + S12 - 1) / S12
  let q15 : Nat := (q13 * y2_hi + S12 - 1) / S12
  let q17 : Nat := (q15 * y2_hi + S12 - 1) / S12
  let denomTail : Nat := 17 * (S12 - y2_hi)
  let tail_hi : Nat := (q17 * S12 + denomTail - 1) / denomTail
  let hi : Nat :=
    2 * (q1 + (q3 + 2) / 3 + (q5 + 4) / 5 + (q7 + 6) / 7 + (q9 + 8) / 9 +
         (q11 + 10) / 11 + (q13 + 12) / 13 + (q15 + 14) / 15 + tail_hi)
  ((lo : Int), (hi : Int))

def fivLogPos (num den : Nat) : FIV :=
  if num == den then (0, 0)
  else
    let rec scale2 (k : Int) (n d : Nat) : Nat → Int × Nat × Nat
      | 0 => (k, n, d)
      | fuel + 1 =>
        if 3 * n > 4 * d then scale2 (k + 1) n (2 * d) fuel
        else if 3 * n < 2 * d then scale2 (k - 1) (2 * n) d fuel
        else (k, n, d)
    let (k, n, d) := scale2 0 num den 128
    let fracLog : FIV :=
      if n == d then (0, 0)
      else if n > d then fivLogNearOneGt n d
      else fivNeg (fivLogNearOneGt d n)
    let baseLo : Int := if k ≥ 0 then k * L2_lo12 else k * L2_hi12
    let baseHi : Int := if k ≥ 0 then k * L2_hi12 else k * L2_lo12
    (baseLo + fracLog.1, baseHi + fracLog.2)

def fivLogQ (q : Q) : FIV := fivLogPos q.num.natAbs q.den

/-- Entropy function `F(q) = q * log q` (`F(0) = 0`) in `FIV`. -/
def fivFEnt (q : Q) : FIV :=
  if q.num == 0 then (0, 0)
  else fivScale q (fivLogQ q)

-- `log(2π)` and `Γ_0 = γ + log(2π)` certified in `FIV`:
def LOG2PI_FIV : FIV :=
  ((fivLogPos (2 * PI_lo12.toNat) S12).1, (fivLogPos (2 * PI_hi12.toNat) S12).2)

def GAMMA0_FIV : FIV := fivAdd GAMMA_FIV LOG2PI_FIV

/-- Hexagon flag heights `S_0 = (1/2) log 2 - (1/4) log 3`, `S_1 = (1/2) log 2 + (1/4) log 3`. -/
def S0_FIV : FIV := fivSub (fivScale (Q.frac 1 2) L2_FIV) (fivScale (Q.frac 1 4) L3_FIV)
def S1_FIV : FIV := fivAdd (fivScale (Q.frac 1 2) L2_FIV) (fivScale (Q.frac 1 4) L3_FIV)

theorem gamma0_cert : 2415092720000 < GAMMA0_FIV.1 ∧ GAMMA0_FIV.2 < 2415092750000 := by decide

-- ============================================================================
-- PART 4: ELEMENTARY NUMBER THEORY (`IsPrime`, `padicVal`, `primeDivisors`)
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

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Computable primality test (verified equivalent to `IsPrime`). -/
def noProperDivFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if d ≥ n then true
    else if n % d == 0 then false
    else noProperDivFrom n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  decide (n ≥ 2) && noProperDivFrom n 2 n

theorem noProperDivFrom_iff : ∀ (fuel n d : Nat), d ≥ 2 → n ≤ d + fuel →
    (noProperDivFrom n d fuel = true ↔ ∀ k : Nat, d ≤ k → k < n → ¬ (k ∣ n))
  | 0, n, d, _, hle => by
    simp only [noProperDivFrom, true_iff]
    intro k hk1 hk2; omega
  | fuel + 1, n, d, hd, hle => by
    unfold noProperDivFrom
    by_cases hge : d ≥ n
    · simp only [hge, ↓reduceIte, true_iff]
      intro k hk1 hk2; omega
    · simp only [hge, ↓reduceIte]
      by_cases hmod : n % d = 0
      · have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hmod
        simp only [hbeq, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d (Nat.le_refl d) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [noProperDivFrom_iff fuel n (d + 1) (by omega) (by omega)]
        constructor
        · intro h k hk1 hk2 hk_dvd
          by_cases hkd : k = d
          · rw [hkd] at hk_dvd; exact hmod (Nat.mod_eq_zero_of_dvd hk_dvd)
          · exact h k (by omega) hk2 hk_dvd
        · intro h k hk1 hk2
          exact h k (by omega) hk2

theorem isPrimeBool_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  unfold isPrimeBool IsPrime
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hp2, hnd⟩
    have hfor := (noProperDivFrom_iff p p 2 (by decide) (by omega)).mp hnd
    refine ⟨hp2, fun d hd => ?_⟩
    have hd_pos : d > 0 := by
      by_cases h0 : d = 0
      · rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk; omega
      · omega
    have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
    by_cases h1 : d = 1
    · left; exact h1
    · by_cases h2 : d = p
      · right; exact h2
      · exfalso; exact hfor d (by omega) (by omega) hd
  · intro ⟨hp2, hall⟩
    refine ⟨hp2, (noProperDivFrom_iff p p 2 (by decide) (by omega)).mpr ?_⟩
    intro k hk1 hk2 hkdvd
    rcases hall k hkdvd with h1 | h2 <;> omega

instance (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff (isPrimeBool p = true) (isPrimeBool_iff p)

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · right; exact nat_dvd_of_dvd_mul_left h1 h
  · left; rw [← h2]; exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ {k : Nat}, p ∣ a ^ k → p ∣ a
  | 0, h => by simp at h; have := hp.1; omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact hp.dvd_pow h1
    · exact h2

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h2
  · exact h1
  · exfalso; exact hnd (h2 ▸ Nat.gcd_dvd_right p a)

theorem IsPrime.coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  apply hp.coprime_of_not_dvd
  intro hd
  rcases hq.2 p hd with h1 | h2
  · have := hp.1; omega
  · exact hne h2

theorem IsPrime.ge_five_of_ne_two_three {p : Nat} (hp : IsPrime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p ≥ 5 := by
  have hp2 := hp.1
  by_cases h4 : p = 4
  · exfalso
    rw [h4] at hp
    have hd : 2 ∣ 4 := by decide
    rcases hp.2 2 hd with h | h <;> omega
  · omega

theorem isPrime_two : IsPrime 2 := by decide
theorem isPrime_three : IsPrime 3 := by decide
theorem isPrime_five : IsPrime 5 := by decide

/-- Smallest divisor `≥ d` of `n`. -/
def minFacAux (n d : Nat) : Nat :=
  if _h : d ≥ 2 ∧ d ≤ n then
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
    have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
    exact minFacAux_dvd n (d + 1) (by omega) (by omega)
termination_by n + 1 - d

theorem minFacAux_ge (n d : Nat) (hd : d ≥ 2) (hle : d ≤ n) : minFacAux n d ≥ d := by
  unfold minFacAux
  have hc : d ≥ 2 ∧ d ≤ n := ⟨hd, hle⟩
  simp only [hc, and_self, ↓reduceDIte]
  split
  · exact Nat.le_refl d
  · rename_i hnd
    have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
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
    have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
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

/-- Exact `p`-adic valuation `v_p(n)` of `p ≥ 2` in `n > 0`. -/
def padicVal (n p : Nat) : Nat :=
  if h : n > 0 ∧ p ≥ 2 ∧ p ∣ n then
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    1 + padicVal (n / p) p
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

theorem padicVal_spec {n p : Nat} (_hn : n > 0) (hp : p ≥ 2) :
    p ^ padicVal n p * stripFactor n p = n := by
  unfold padicVal stripFactor
  split
  · rename_i h
    have hdiv_pos : n / p > 0 := Nat.div_pos (Nat.le_of_dvd h.1 h.2.2) (by omega)
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    have ih := padicVal_spec hdiv_pos hp
    have hpow : p ^ (1 + padicVal (n / p) p) = p * p ^ padicVal (n / p) p := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc, ih, Nat.mul_div_cancel' h.2.2]
  · simp
termination_by n

theorem padicVal_eq_zero_of_not_dvd {n p : Nat} (hnd : ¬ (p ∣ n)) : padicVal n p = 0 := by
  unfold padicVal
  split
  · rename_i h; exact absurd h.2.2 hnd
  · rfl

theorem padicVal_pos_of_dvd {n p : Nat} (hn : n > 0) (hp : p ≥ 2) (hd : p ∣ n) :
    padicVal n p ≥ 1 := by
  unfold padicVal
  have hc : n > 0 ∧ p ≥ 2 ∧ p ∣ n := ⟨hn, hp, hd⟩
  simp only [hc, and_self, ↓reduceDIte]
  omega

theorem padicVal_pow_dvd {n p : Nat} (hn : n > 0) (hp : p ≥ 2) : p ^ padicVal n p ∣ n :=
  ⟨stripFactor n p, (padicVal_spec hn hp).symm⟩

theorem dvd_of_padicVal_pos {n p : Nat} (hn : n > 0) (hp : p ≥ 2) (hpos : padicVal n p ≥ 1) :
    p ∣ n := by
  have hd : p ^ padicVal n p ∣ n := padicVal_pow_dvd hn hp
  have hd1 : p ∣ p ^ padicVal n p := by
    cases h : padicVal n p with
    | zero => omega
    | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
  exact Nat.dvd_trans hd1 hd

theorem padicVal_ge_of_pow_dvd {n p k : Nat} (hn : n > 0) (hp : IsPrime p) (hd : p ^ k ∣ n) :
    k ≤ padicVal n p := by
  by_cases hle : k ≤ padicVal n p
  · exact hle
  · exfalso
    have hspec := padicVal_spec hn hp.1
    have hnd := stripFactor_not_dvd hn hp.1
    have hsplit : p ^ k = p ^ padicVal n p * p ^ (k - padicVal n p) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have h1 : p ^ (k - padicVal n p) ∣ stripFactor n p := by
      have hd' : p ^ padicVal n p * p ^ (k - padicVal n p) ∣ p ^ padicVal n p * stripFactor n p := by
        rw [← hsplit, hspec]; exact hd
      exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by have := hp.1; omega))).mp hd'
    have h2 : p ∣ p ^ (k - padicVal n p) := by
      cases hsub : k - padicVal n p with
      | zero => omega
      | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
    exact hnd (Nat.dvd_trans h2 h1)

theorem padicVal_le_of_dvd {a b p : Nat} (ha : a > 0) (hb : b > 0) (hp : IsPrime p) (hd : a ∣ b) :
    padicVal a p ≤ padicVal b p :=
  padicVal_ge_of_pow_dvd hb hp (Nat.dvd_trans (padicVal_pow_dvd ha hp.1) hd)

theorem padicVal_mul {a b p : Nat} (ha : a > 0) (hb : b > 0) (hp : IsPrime p) :
    padicVal (a * b) p = padicVal a p + padicVal b p := by
  have ha_s := padicVal_spec ha hp.1
  have hb_s := padicVal_spec hb hp.1
  have h1 : p ^ (padicVal a p + padicVal b p) * (stripFactor a p * stripFactor b p) = a * b := by
    rw [Nat.pow_add]
    calc p ^ padicVal a p * p ^ padicVal b p * (stripFactor a p * stripFactor b p)
        = (p ^ padicVal a p * stripFactor a p) * (p ^ padicVal b p * stripFactor b p) := by grind
      _ = a * b := by rw [ha_s, hb_s]
  have hge : padicVal a p + padicVal b p ≤ padicVal (a * b) p :=
    padicVal_ge_of_pow_dvd (Nat.mul_pos ha hb) hp ⟨stripFactor a p * stripFactor b p, h1.symm⟩
  have hle : padicVal (a * b) p ≤ padicVal a p + padicVal b p := by
    by_cases hgt : padicVal (a * b) p > padicVal a p + padicVal b p
    · exfalso
      have hd : p ^ (padicVal a p + padicVal b p + 1) ∣ a * b := by
        have h1' : p ^ (padicVal a p + padicVal b p + 1) ∣ p ^ padicVal (a * b) p := by
          refine ⟨p ^ (padicVal (a * b) p - (padicVal a p + padicVal b p + 1)), ?_⟩
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        exact Nat.dvd_trans h1' (padicVal_pow_dvd (Nat.mul_pos ha hb) hp.1)
      rw [← h1, Nat.pow_succ] at hd
      have h2 : p ∣ stripFactor a p * stripFactor b p :=
        (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by have := hp.1; omega))).mp hd
      rcases hp.dvd_mul h2 with hpa | hpb
      · exact stripFactor_not_dvd ha hp.1 hpa
      · exact stripFactor_not_dvd hb hp.1 hpb
    · omega
  omega

theorem padicVal_div {n d p : Nat} (hn : n > 0) (hd : d ∣ n) (hp : IsPrime p) :
    padicVal (n / d) p = padicVal n p - padicVal d p := by
  have hd_pos : d > 0 := by
    by_cases h0 : d = 0
    · rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk; omega
    · omega
  have hq_pos : n / d > 0 := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
  have heq : (n / d) * d = n := Nat.div_mul_cancel hd
  have hm := padicVal_mul hq_pos hd_pos hp
  rw [heq] at hm
  omega

theorem padicVal_gcd {a b p : Nat} (ha : a > 0) (hb : b > 0) (hp : IsPrime p) :
    padicVal (Nat.gcd a b) p = min (padicVal a p) (padicVal b p) := by
  have hg_pos : Nat.gcd a b > 0 := Nat.gcd_pos_of_pos_left b ha
  have h1 : padicVal (Nat.gcd a b) p ≤ padicVal a p :=
    padicVal_le_of_dvd hg_pos ha hp (Nat.gcd_dvd_left a b)
  have h2 : padicVal (Nat.gcd a b) p ≤ padicVal b p :=
    padicVal_le_of_dvd hg_pos hb hp (Nat.gcd_dvd_right a b)
  have hle : padicVal (Nat.gcd a b) p ≤ min (padicVal a p) (padicVal b p) := by omega
  let m := min (padicVal a p) (padicVal b p)
  have hma : p ^ m ∣ a := by
    have hsub : p ^ m ∣ p ^ padicVal a p := by
      refine ⟨p ^ (padicVal a p - m), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    exact Nat.dvd_trans hsub (padicVal_pow_dvd ha hp.1)
  have hmb : p ^ m ∣ b := by
    have hsub : p ^ m ∣ p ^ padicVal b p := by
      refine ⟨p ^ (padicVal b p - m), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    exact Nat.dvd_trans hsub (padicVal_pow_dvd hb hp.1)
  have hmg : m ≤ padicVal (Nat.gcd a b) p :=
    padicVal_ge_of_pow_dvd hg_pos hp (Nat.dvd_gcd hma hmb)
  omega

theorem padicVal_one (p : Nat) : padicVal 1 p = 0 := by
  unfold padicVal
  split
  · rename_i h
    have := Nat.le_of_dvd Nat.zero_lt_one h.2.2
    omega
  · rfl

theorem padicVal_self {p : Nat} (hp : IsPrime p) : padicVal p p = 1 := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have h1 : padicVal p p ≥ 1 := padicVal_pos_of_dvd hp_pos hp.1 (Nat.dvd_refl p)
  have h2 : padicVal p p ≤ 1 := by
    by_cases hgt : padicVal p p ≥ 2
    · exfalso
      have hd : p ^ 2 ∣ p := by
        have hsub : p ^ 2 ∣ p ^ padicVal p p := by
          refine ⟨p ^ (padicVal p p - 2), ?_⟩
          rw [← Nat.pow_add, Nat.add_sub_of_le hgt]
        exact Nat.dvd_trans hsub (padicVal_pow_dvd hp_pos hp.1)
      have hle := Nat.le_of_dvd hp_pos hd
      have hsq : p ^ 2 = p * p := Nat.pow_two p
      have hm : p * p ≥ 2 * p := Nat.mul_le_mul_right p hp.1
      omega
    · omega
  omega

theorem padicVal_eq_zero_of_ne_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    padicVal q p = 0 := by
  apply padicVal_eq_zero_of_not_dvd
  intro hd
  rcases hq.2 p hd with h1 | h2
  · have := hp.1; omega
  · exact hne h2

theorem padicVal_pow {a p : Nat} (ha : a > 0) (hp : IsPrime p) :
    ∀ k : Nat, padicVal (a ^ k) p = k * padicVal a p
  | 0 => by simp [padicVal_one]
  | k + 1 => by
    rw [Nat.pow_succ, padicVal_mul (Nat.pow_pos ha) ha hp, padicVal_pow ha hp k,
        Nat.succ_mul]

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

/-- Duplicate-free list of distinct prime divisors of `n`. -/
def primeDivisors (n : Nat) : List Nat :=
  if h : n ≥ 2 then
    let p := minFac n
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) (minFac_isPrime h).1 (minFac_dvd h)
    p :: primeDivisors (stripFactor n p)
  else []
termination_by n

theorem primeDivisors_one : primeDivisors 1 = [] := by unfold primeDivisors; simp

theorem mem_primeDivisors_iff {n q : Nat} (hn : n > 0) :
    q ∈ primeDivisors n ↔ IsPrime q ∧ q ∣ n := by
  unfold primeDivisors
  split
  · rename_i h2
    let p := minFac n
    have hp : IsPrime p := minFac_isPrime h2
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h2)
    have hs_pos : stripFactor n p > 0 := stripFactor_pos (by omega)
    rw [List.mem_cons, mem_primeDivisors_iff hs_pos]
    constructor
    · intro h
      rcases h with heq | ⟨hq, hqs⟩
      · rw [heq]; exact ⟨hp, minFac_dvd h2⟩
      · exact ⟨hq, Nat.dvd_trans hqs (stripFactor_dvd n p)⟩
    · intro ⟨hq, hqn⟩
      by_cases hqp : q = p
      · left; exact hqp
      · right; exact ⟨hq, (stripFactor_prime_dvd_iff (by omega) hp hq hqp).mpr hqn⟩
  · have hn1 : n = 1 := by omega
    rw [hn1]; simp only [List.not_mem_nil, false_iff]
    intro ⟨hq, hq1⟩
    have := Nat.le_of_dvd Nat.zero_lt_one hq1
    have := hq.1; omega
termination_by n

theorem primeDivisors_nodup {n : Nat} (hn : n > 0) : (primeDivisors n).Nodup := by
  unfold primeDivisors
  split
  · rename_i h2
    let p := minFac n
    have hp : IsPrime p := minFac_isPrime h2
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h2)
    have hs_pos : stripFactor n p > 0 := stripFactor_pos (by omega)
    rw [List.nodup_cons]
    refine ⟨?_, primeDivisors_nodup hs_pos⟩
    intro hmem
    have ⟨_, hpd⟩ := (mem_primeDivisors_iff hs_pos).mp hmem
    exact stripFactor_not_dvd (by omega) hp.1 hpd
  · exact List.nodup_nil
termination_by n

/-- Prime support of `n` always containing `2` and `3`: `primeDivisors (6 * n)`. -/
def primeSupport (n : Nat) : List Nat := primeDivisors (6 * n)

theorem primeSupport_nodup {n : Nat} (hn : n > 0) : (primeSupport n).Nodup :=
  primeDivisors_nodup (by omega)

theorem mem_primeSupport_isPrime {n p : Nat} (hn : n > 0) (hp : p ∈ primeSupport n) : IsPrime p :=
  ((mem_primeDivisors_iff (by omega)).mp hp).1

theorem two_mem_primeSupport {n : Nat} (hn : n > 0) : 2 ∈ primeSupport n :=
  (mem_primeDivisors_iff (by omega)).mpr ⟨isPrime_two, ⟨3 * n, by omega⟩⟩

theorem three_mem_primeSupport {n : Nat} (hn : n > 0) : 3 ∈ primeSupport n :=
  (mem_primeDivisors_iff (by omega)).mpr ⟨isPrime_three, ⟨2 * n, by omega⟩⟩

theorem dvd_mem_primeSupport {n m p : Nat} (hn : n > 0) (hm : m ∣ n) (hp : IsPrime p) (hpm : p ∣ m) :
    p ∈ primeSupport n :=
  (mem_primeDivisors_iff (by omega)).mpr ⟨hp, Nat.dvd_trans hpm (Nat.dvd_trans hm ⟨6, by omega⟩)⟩

/-- Sum of a `List Nat`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

-- ============================================================================
-- PART 5: FAMILY 007 COMBINATORIAL & DIOPHANTINE PREDICATES
-- ============================================================================

/-- A positive integer `n ≥ 1` is `k`-full (`n ∈ P_k`) iff `p ∣ n → p^k ∣ n` for every prime `p`. -/
def IsKFull (k n : Nat) : Prop :=
  n ≥ 1 ∧ ∀ p : Nat, IsPrime p → p ∣ n → p ^ k ∣ n

/-- `n` is a positive perfect `k`-th power. -/
def IsKthPower (k n : Nat) : Prop :=
  ∃ z : Nat, z ≥ 1 ∧ z ^ k = n

theorem IsKFull.of_pow {k n : Nat} (h : IsKthPower k n) : IsKFull k n := by
  rcases h with ⟨z, hz, rfl⟩
  refine ⟨Nat.pow_pos (by omega), fun p hp hpd => ?_⟩
  have hpz : p ∣ z := hp.dvd_pow hpd
  rcases hpz with ⟨q, rfl⟩
  exact ⟨q ^ k, Nat.mul_pow p q k⟩

theorem IsKFull.mono {k k' n : Nat} (hkk : k ≤ k') (h : IsKFull k' n) : IsKFull k n := by
  refine ⟨h.1, fun p hp hpn => ?_⟩
  have hpk' := h.2 p hp hpn
  have hd : p ^ k ∣ p ^ k' := by
    refine ⟨p ^ (k' - k), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_of_le hkk]
  exact Nat.dvd_trans hd hpk'

theorem IsKFull.ge_two_pow_of_gt_one {k n : Nat} (h : IsKFull k n) (hn : n > 1) : n ≥ 2 ^ k := by
  let p := minFac n
  have hp : IsPrime p := minFac_isPrime (by omega)
  have hpn : p ∣ n := minFac_dvd (by omega)
  have hpk : p ^ k ∣ n := h.2 p hp hpn
  have hle1 : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk
  have hle2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.1 k
  omega

theorem IsKFull.padicVal_eq_zero_or_ge {k n p : Nat} (h : IsKFull k n) (hp : IsPrime p) :
    padicVal n p = 0 ∨ padicVal n p ≥ k := by
  by_cases hpd : p ∣ n
  · right; exact padicVal_ge_of_pow_dvd (by have := h.1; omega) hp (h.2 p hp hpd)
  · left; exact padicVal_eq_zero_of_not_dvd hpd

/-- Bipartite `{a, b} × {c, d}` shifted `k`-th power configuration (`Bugeaud-Dujella Thm. 1`). -/
def IsBipartiteKthQuad (k a b c d : Nat) : Prop :=
  1 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
  IsKthPower k (a * c + 1) ∧ IsKthPower k (b * c + 1) ∧
  IsKthPower k (a * d + 1) ∧ IsKthPower k (b * d + 1)

/-- Full `k`-th power Diophantine quadruple `{a < b < c < d}`. -/
def IsKthPowerDiophQuad (k a b c d : Nat) : Prop :=
  IsBipartiteKthQuad k a b c d ∧
  IsKthPower k (a * b + 1) ∧ IsKthPower k (c * d + 1)

/-- Bipartite `{a, b} × {c, d, e}` shifted `k`-th power configuration (`quintuple` weakening). -/
def IsBipartiteKthQuint (k a b c d e : Nat) : Prop :=
  IsBipartiteKthQuad k a b c d ∧ d < e ∧
  IsKthPower k (a * e + 1) ∧ IsKthPower k (b * e + 1)

/-- Full `k`-th power Diophantine quintuple `{a < b < c < d < e}`. -/
def IsKthPowerDiophQuint (k a b c d e : Nat) : Prop :=
  IsKthPowerDiophQuad k a b c d ∧ d < e ∧
  IsKthPower k (a * e + 1) ∧ IsKthPower k (b * e + 1) ∧
  IsKthPower k (c * e + 1) ∧ IsKthPower k (d * e + 1)

/-- Finite Hilbert cube `H(a_0; steps) = a_0 + ∑_{i ∈ S} steps_i`. -/
def HilbertCube (a0 : Nat) : List Nat → Nat → Prop
  | [], n => n = a0
  | a :: as, n => HilbertCube a0 as n ∨ ∃ t : Nat, HilbertCube a0 as t ∧ n = t + a

/-- Infinite Hilbert cube `H(a_0; f) = ⋃_m H(a_0; [f 0, ..., f (m-1)])`. -/
def InfHilbertCube (a0 : Nat) (f : Nat → Nat) (n : Nat) : Prop :=
  ∃ m : Nat, HilbertCube a0 ((List.range m).map f) n

theorem HilbertCube.top_mem (a0 : Nat) : ∀ steps : List Nat,
    HilbertCube a0 steps (a0 + listSum steps)
  | [] => rfl
  | a :: as => by
    right
    refine ⟨a0 + listSum as, HilbertCube.top_mem a0 as, ?_⟩
    change a0 + (a + listSum as) = a0 + listSum as + a
    omega

theorem HilbertCube.top_sub_head_mem (a0 a1 : Nat) (rest : List Nat) :
    HilbertCube a0 (a1 :: rest) (a0 + listSum rest) :=
  Or.inl (HilbertCube.top_mem a0 rest)

theorem listSum_ge_mul_min (a1 : Nat) : ∀ (steps : List Nat),
    (∀ x ∈ steps, a1 ≤ x) → steps.length * a1 ≤ listSum steps
  | [], _ => by simp [listSum]
  | x :: xs, hall => by
    have hx : a1 ≤ x := hall x (List.Mem.head _)
    have ih := listSum_ge_mul_min a1 xs (fun y hy => hall y (List.Mem.tail _ hy))
    simp only [List.length_cons, listSum, Nat.add_mul, Nat.one_mul]
    omega

-- ============================================================================
-- PART 6: AXIOM-FREE `RealLogField` INTERFACE & BRIDGE LEMMAS
-- ============================================================================

/-- Axiom-free typeclass capturing the standard ordered-field + `log`/`exp`/`natFloor`
    properties of `ℝ` compatible with our kernel-certified `Q` enclosures. -/
class RealLogField (R : Type) extends Zero R, One R, Add R, Sub R, Neg R, Mul R, Div R, LE R, LT R where
  inv : R → R
  ofQ : Q → R
  log : R → R
  exp : R → R
  natFloor : R → Nat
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
  one_add_le_exp : ∀ x : R, 1 + x ≤ exp x
  log_ofQ_bounds : ∀ (q : Q), (0 : Q) < q → ∀ N,
    ofQ (logLo q N) ≤ log (ofQ q) ∧ log (ofQ q) ≤ ofQ (logHi q N)
  log_L2_bounds : ofQ L2_lo ≤ log (ofQ 2) ∧ log (ofQ 2) ≤ ofQ L2_hi
  log_L3_bounds : ofQ L3_lo ≤ log (ofQ 3) ∧ log (ofQ 3) ≤ ofQ L3_hi
  log_L5_bounds : ofQ L5_lo ≤ log (ofQ 5) ∧ log (ofQ 5) ≤ ofQ L5_hi
  log_L7_bounds : ofQ L7_lo ≤ log (ofQ 7) ∧ log (ofQ 7) ≤ ofQ L7_hi
  natFloor_le : ∀ x : R, (0 : R) ≤ x → ofQ (Q.ofNat (natFloor x)) ≤ x
  lt_natFloor_succ : ∀ x : R, (0 : R) ≤ x → x < ofQ (Q.ofNat (natFloor x + 1))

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

/-- Real power `x^y := exp(y * log x)` (standard for `x > 0`). -/
def rpow (x y : R) : R := RealLogField.exp (y * RealLogField.log x)

/-- Finite sum `∑_{x ∈ L} f x` in `R`. -/
def sumMapR {α : Type} (f : α → R) : List α → R
  | [] => 0
  | x :: xs => f x + sumMapR f xs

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
  rw [heq] at h; exact (RealLogField.lt_iff_le_not_le.mp h).2 (RealLogField.le_refl b)

theorem add_zero' (a : R) : a + 0 = a := by rw [RealLogField.add_comm, RealLogField.zero_add]
theorem mul_one' (a : R) : a * 1 = a := by rw [RealLogField.mul_comm, RealLogField.one_mul]

theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [RealLogField.mul_comm, RealLogField.left_distrib, RealLogField.mul_comm c a, RealLogField.mul_comm c b]

theorem neg_add_cancel' (a : R) : (-a) + a = 0 := by
  rw [RealLogField.add_comm, RealLogField.add_neg_cancel]

theorem neg_zero' : -(0 : R) = 0 := by
  have h := RealLogField.add_neg_cancel (0 : R)
  rwa [RealLogField.zero_add] at h

theorem sub_zero' (a : R) : a - 0 = a := by
  rw [RealLogField.sub_eq_add_neg, neg_zero', add_zero']

theorem add_neg_cancel_right' (a b : R) : (a + b) - b = a := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']

theorem sub_add_cancel' (a b : R) : (a - b) + b = a := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.add_assoc, neg_add_cancel', add_zero']

theorem sub_self' (a : R) : a - a = 0 := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.add_neg_cancel]

theorem mul_zero' (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by rw [← RealLogField.left_distrib, RealLogField.zero_add]
  have h2 := congrArg (fun t => t - a * 0) h
  rw [add_neg_cancel_right', sub_self'] at h2; exact h2

theorem zero_mul' (a : R) : 0 * a = 0 := by rw [RealLogField.mul_comm]; exact mul_zero' a

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib', neg_add_cancel', zero_mul']
  have h2 := congrArg (fun t => t - a * b) h
  rw [add_neg_cancel_right', RealLogField.sub_eq_add_neg, RealLogField.zero_add] at h2; exact h2

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  rw [RealLogField.mul_comm, neg_mul', RealLogField.mul_comm]

theorem neg_neg' (a : R) : -(-a) = a := by
  have h : (-a) + a = 0 := neg_add_cancel' a
  have h2 := congrArg (-(-a) + ·) h
  rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h2
  exact h2.symm

theorem neg_add' (u v : R) : -(u + v) = -u + -v := by
  have h : (u + v) + (-u + -v) = 0 := by
    have e : (u + v) + (-u + -v) = (u + -u) + (v + -v) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add]
  have h2 := congrArg (-(u + v) + ·) h
  rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h2
  exact h2.symm

theorem mul_sub' (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']

theorem sub_mul' (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, right_distrib', neg_mul']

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

theorem add_lt_add' {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans' (add_lt_add_right' h1 c) (add_lt_add_left' h2 b)

theorem sub_nonneg_of_le {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  rw [RealLogField.sub_eq_add_neg]
  have h1 := add_le_add_right' h (-b)
  rwa [RealLogField.add_neg_cancel] at h1

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right' h b
  rw [RealLogField.zero_add, sub_add_cancel'] at h1; exact h1

theorem sub_pos_of_lt {a b : R} (h : b < a) : 0 < a - b := by
  rw [RealLogField.sub_eq_add_neg]
  have h1 := add_lt_add_right' h (-b)
  rwa [RealLogField.add_neg_cancel] at h1

theorem lt_of_sub_pos {a b : R} (h : 0 < a - b) : b < a := by
  have h1 := add_lt_add_right' h b
  rw [RealLogField.zero_add, sub_add_cancel'] at h1; exact h1

theorem neg_le_neg' {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 : 0 ≤ b - a := sub_nonneg_of_le h
  have h2 := add_le_add_right' h1 (-b)
  have e1 : (b - a) + (-b) = -a := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.add_comm b, RealLogField.add_assoc,
        RealLogField.add_neg_cancel, add_zero']
  rw [RealLogField.zero_add, e1] at h2; exact h2

theorem sub_le_sub' {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
  exact add_le_add' h1 (neg_le_neg' h2)

theorem le_sub_of_add_le' {a b c : R} (h : a + c ≤ b) : a ≤ b - c := by
  have h1 := add_le_add_right' h (-c)
  rwa [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg] at h1

theorem add_le_of_le_sub' {a b c : R} (h : a ≤ b - c) : a + c ≤ b := by
  have h1 := add_le_add_right' h c
  rwa [sub_add_cancel'] at h1

theorem mul_le_mul_of_nonneg_left' {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := sub_nonneg_of_le hab
  have hmul : 0 ≤ c * (b - a) := RealLogField.mul_nonneg hc hsub
  rw [mul_sub'] at hmul; exact le_of_sub_nonneg hmul

theorem mul_le_mul_of_nonneg_right' {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [RealLogField.mul_comm a c, RealLogField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : R} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  have hsub : 0 < b - a := sub_pos_of_lt hab
  have hmul : 0 < c * (b - a) := RealLogField.mul_pos hc hsub
  rw [mul_sub'] at hmul; exact lt_of_sub_pos hmul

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

theorem inv_mul_cancel' {a : R} (ha : a ≠ 0) : RealLogField.inv a * a = 1 := by
  rw [RealLogField.mul_comm]; exact RealLogField.mul_inv_cancel a ha

theorem div_pos' {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos ha (inv_pos' hb)

theorem div_le_div_of_pos_right {a b c : R} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc)) hab

theorem div_mul_cancel' {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, inv_mul_cancel' hb, mul_one']

theorem mul_div_cancel' {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, RealLogField.mul_inv_cancel b hb, mul_one']

theorem div_add_div_same (a b c : R) : a / c + b / c = (a + b) / c := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
      ← right_distrib']

theorem le_div_of_mul_le' {a b c : R} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 := div_le_div_of_pos_right hc h
  rwa [mul_div_cancel' (ne_of_gt hc)] at h1

theorem div_le_of_le_mul' {a b c : R} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 := div_le_div_of_pos_right hc h
  rwa [mul_div_cancel' (ne_of_gt hc)] at h1

theorem cancel_pos_left {c a b : R} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hc)) h
  rwa [← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
       inv_mul_cancel' (ne_of_gt hc), RealLogField.one_mul, RealLogField.one_mul] at h1

theorem ofQ_lt_iff {a b : Q} : RealLogField.ofQ (R := R) a < RealLogField.ofQ b ↔ a < b := by
  rw [RealLogField.lt_iff_le_not_le, RealLogField.ofQ_le_iff, RealLogField.ofQ_le_iff]
  change (a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∧ ¬ b.num * (a.den : Int) ≤ a.num * (b.den : Int)) ↔
         a.num * (b.den : Int) < b.num * (a.den : Int)
  omega

theorem ofQ_sub (a b : Q) : RealLogField.ofQ (R := R) (a - b) = RealLogField.ofQ a - RealLogField.ofQ b := by
  rw [RealLogField.sub_eq_add_neg]
  show RealLogField.ofQ (a + -b) = RealLogField.ofQ a + -(RealLogField.ofQ b)
  rw [RealLogField.ofQ_add, RealLogField.ofQ_neg]

theorem ofQ_div (a b : Q) (hb : b.num ≠ 0) :
    RealLogField.ofQ (R := R) (a / b) = RealLogField.ofQ a / RealLogField.ofQ b := by
  rw [RealLogField.div_eq_mul_inv]
  show RealLogField.ofQ (a * Q.inv b) = RealLogField.ofQ a * RealLogField.inv (RealLogField.ofQ b)
  rw [RealLogField.ofQ_mul, RealLogField.ofQ_inv b hb]

theorem ofQ_nonneg {q : Q} (hq : (0 : Q) ≤ q) : (0 : R) ≤ RealLogField.ofQ q := by
  rw [← RealLogField.ofQ_zero]; exact RealLogField.ofQ_le_iff.mpr hq

theorem ofQ_pos {q : Q} (hq : (0 : Q) < q) : (0 : R) < RealLogField.ofQ q := by
  rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr hq

theorem ofNatR_zero : ofNatR (R := R) 0 = 0 := RealLogField.ofQ_zero
theorem ofNatR_one : ofNatR (R := R) 1 = 1 := RealLogField.ofQ_one

theorem ofNatR_pos {n : Nat} (hn : n > 0) : (0 : R) < ofNatR n := by
  rw [← RealLogField.ofQ_zero]
  exact ofQ_lt_iff.mpr (by show (0 : Int) * 1 < (n : Int) * 1; omega)

theorem ofNatR_nonneg (n : Nat) : (0 : R) ≤ ofNatR n := by
  rw [← RealLogField.ofQ_zero]
  exact RealLogField.ofQ_le_iff.mpr (by show (0 : Int) * 1 ≤ (n : Int) * 1; omega)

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

theorem ofNatR_sub {m n : Nat} (h : n ≤ m) :
    ofNatR (R := R) (m - n) = ofNatR m - ofNatR n := by
  have hadd : (m - n) + n = m := Nat.sub_add_cancel h
  have hr : ofNatR (R := R) (m - n) + ofNatR n = ofNatR m := by
    rw [← ofNatR_add, hadd]
  have h2 := congrArg (fun t => t - ofNatR (R := R) n) hr
  rwa [add_neg_cancel_right'] at h2

theorem ofNatR_pow (m : Nat) : ∀ k : Nat, ofNatR (R := R) (m ^ k) = powR (ofNatR m) k
  | 0 => RealLogField.ofQ_one
  | k + 1 => by rw [Nat.pow_succ, ofNatR_mul, ofNatR_pow m k]; rfl

theorem powR_pos {x : R} (hx : 0 < x) : ∀ n : Nat, 0 < powR x n
  | 0 => RealLogField.zero_lt_one
  | n + 1 => RealLogField.mul_pos (powR_pos hx n) hx

theorem log_strictMono {x y : R} (hx : 0 < x) (hxy : x < y) :
    RealLogField.log x < RealLogField.log y := by
  have hy : 0 < y := lt_trans' hx hxy
  rcases RealLogField.le_total (RealLogField.log y) (RealLogField.log x) with hle | hge
  · exfalso
    have he := RealLogField.exp_mono hle
    rw [RealLogField.exp_log hx, RealLogField.exp_log hy] at he
    exact not_le_of_lt hxy he
  · rw [RealLogField.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have he := RealLogField.exp_mono hle
    rw [RealLogField.exp_log hx, RealLogField.exp_log hy] at he
    exact not_le_of_lt hxy he

theorem log_powR {x : R} (hx : 0 < x) : ∀ n : Nat,
    RealLogField.log (powR x n) = ofNatR n * RealLogField.log x
  | 0 => by
    show RealLogField.log 1 = RealLogField.ofQ 0 * RealLogField.log x
    rw [RealLogField.log_one, RealLogField.ofQ_zero, zero_mul']
  | n + 1 => by
    show RealLogField.log (powR x n * x) = ofNatR (n + 1) * RealLogField.log x
    rw [RealLogField.log_mul (powR_pos hx n) hx, log_powR hx n, ofNatR_add n 1, right_distrib']
    rw [ofNatR_one, RealLogField.one_mul]

theorem log_ofNatR_pow {m : Nat} (hm : m > 0) (k : Nat) :
    RealLogField.log (ofNatR (R := R) (m ^ k)) = ofNatR k * RealLogField.log (ofNatR m) := by
  rw [ofNatR_pow, log_powR (ofNatR_pos hm) k]

theorem log_nonneg_of_ge_one {x : R} (hx : 1 ≤ x) : 0 ≤ RealLogField.log x := by
  rw [← RealLogField.log_one]
  exact RealLogField.log_mono RealLogField.zero_lt_one hx

theorem log_pos_of_gt_one {x : R} (hx : 1 < x) : 0 < RealLogField.log x := by
  rw [← RealLogField.log_one]
  exact log_strictMono RealLogField.zero_lt_one hx

theorem log_nonneg_nat {n : Nat} (hn : n ≥ 1) : (0 : R) ≤ RealLogField.log (ofNatR n) :=
  log_nonneg_of_ge_one (by rw [← ofNatR_one]; exact ofNatR_le hn)

theorem log_pos_nat {n : Nat} (hn : n ≥ 2) : (0 : R) < RealLogField.log (ofNatR n) :=
  log_pos_of_gt_one (by rw [← ofNatR_one]; exact ofNatR_lt (by omega))

theorem log_inv {x : R} (hx : 0 < x) : RealLogField.log (RealLogField.inv x) = -(RealLogField.log x) := by
  have h := RealLogField.log_mul hx (inv_pos' hx)
  rw [RealLogField.mul_inv_cancel x (ne_of_gt hx), RealLogField.log_one] at h
  have h2 := congrArg (-(RealLogField.log x) + ·) h.symm
  rw [add_zero', ← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add] at h2
  exact h2

theorem log_div {x y : R} (hx : 0 < x) (hy : 0 < y) :
    RealLogField.log (x / y) = RealLogField.log x - RealLogField.log y := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.log_mul hx (inv_pos' hy), log_inv hy,
      RealLogField.sub_eq_add_neg]

theorem rpow_pos (x y : R) : (0 : R) < rpow x y := RealLogField.exp_pos _

theorem log_rpow (x y : R) : RealLogField.log (rpow x y) = y * RealLogField.log x :=
  RealLogField.log_exp _

theorem rpow_add (x y z : R) : rpow x (y + z) = rpow x y * rpow x z := by
  unfold rpow
  rw [right_distrib', RealLogField.exp_add]

theorem rpow_one {x : R} (hx : 0 < x) : rpow x 1 = x := by
  unfold rpow
  rw [RealLogField.one_mul, RealLogField.exp_log hx]

theorem rpow_mono_exp {x y z : R} (hx : 1 ≤ x) (hyz : y ≤ z) : rpow x y ≤ rpow x z := by
  unfold rpow
  exact RealLogField.exp_mono (mul_le_mul_of_nonneg_right' (log_nonneg_of_ge_one hx) hyz)

theorem exp_le_of_le_log {x y : R} (hy : 0 < y) (h : x ≤ RealLogField.log y) :
    RealLogField.exp x ≤ y := by
  have h1 := RealLogField.exp_mono h
  rwa [RealLogField.exp_log hy] at h1

theorem exp_lt_of_lt_log {x y : R} (hy : 0 < y) (h : x < RealLogField.log y) :
    RealLogField.exp x < y := by
  have h1 := RealLogField.exp_strictMono h
  rwa [RealLogField.exp_log hy] at h1

theorem le_exp_of_log_le {x y : R} (hx : 0 < x) (h : RealLogField.log x ≤ y) :
    x ≤ RealLogField.exp y := by
  have h1 := RealLogField.exp_mono h
  rwa [RealLogField.exp_log hx] at h1

-- ============================================================================
-- PART 7: FINITE SUMS OVER PRIMES & `log n = ∑_p v_p(n) log p`
-- ============================================================================

theorem sumMapR_add {α : Type} (f g : α → R) : ∀ L : List α,
    sumMapR (fun x => f x + g x) L = sumMapR f L + sumMapR g L
  | [] => by simp [sumMapR, add_zero']
  | x :: xs => by
    simp only [sumMapR, sumMapR_add f g xs]
    ac_rfl

theorem sumMapR_sub {α : Type} (f g : α → R) : ∀ L : List α,
    sumMapR (fun x => f x - g x) L = sumMapR f L - sumMapR g L
  | [] => by simp [sumMapR, sub_self']
  | x :: xs => by
    simp only [sumMapR]
    rw [sumMapR_sub f g xs, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
        RealLogField.sub_eq_add_neg, neg_add']
    ac_rfl

theorem sumMapR_mul_left {α : Type} (c : R) (f : α → R) : ∀ L : List α,
    sumMapR (fun x => c * f x) L = c * sumMapR f L
  | [] => by simp [sumMapR, mul_zero']
  | x :: xs => by
    simp only [sumMapR, sumMapR_mul_left c f xs, RealLogField.left_distrib]

theorem sumMapR_le_sumMapR {α : Type} {f g : α → R} : ∀ L : List α,
    (∀ x ∈ L, f x ≤ g x) → sumMapR f L ≤ sumMapR g L
  | [], _ => RealLogField.le_refl 0
  | x :: xs, hall => by
    simp only [sumMapR]
    exact add_le_add' (hall x (List.Mem.head _))
      (sumMapR_le_sumMapR xs (fun y hy => hall y (List.Mem.tail _ hy)))

theorem sumMapR_congr {α : Type} {f g : α → R} : ∀ L : List α,
    (∀ x ∈ L, f x = g x) → sumMapR f L = sumMapR g L
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [sumMapR]
    rw [hall x (List.Mem.head _), sumMapR_congr xs (fun y hy => hall y (List.Mem.tail _ hy))]

theorem sumMapR_zero {α : Type} (f : α → R) : ∀ L : List α,
    (∀ x ∈ L, f x = 0) → sumMapR f L = 0
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [sumMapR]
    rw [hall x (List.Mem.head _), RealLogField.zero_add]
    exact sumMapR_zero f xs (fun y hy => hall y (List.Mem.tail _ hy))

theorem sumMapR_single_ite {α : Type} [DecidableEq α] (a : α) (v : R) :
    ∀ L : List α, L.Nodup → a ∈ L →
      sumMapR (fun x => if x = a then v else (0 : R)) L = v
  | [], _, hmem => by cases hmem
  | x :: xs, hnd, hmem => by
    simp only [sumMapR]
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_xs⟩
    rcases List.mem_cons.mp hmem with heq | htail
    · rw [heq]
      simp only [↓reduceIte]
      have h0 : sumMapR (fun y => if y = x then v else (0 : R)) xs = 0 := by
        apply sumMapR_zero
        intro y hy
        have hne : y ≠ x := fun h => hnotmem (h ▸ hy)
        simp [hne]
      rw [h0, add_zero']
    · have hne : x ≠ a := fun h => hnotmem (h ▸ htail)
      simp only [hne, ↓reduceIte, RealLogField.zero_add]
      exact sumMapR_single_ite a v xs hnd_xs htail

/-- Fundamental prime-factorization logarithm identity:
    if `S` is a duplicate-free list of primes containing every prime divisor of `n > 0`, then
    `log n = ∑_{p ∈ S} v_p(n) * log p`. -/
theorem log_eq_sum_padicVal {n : Nat} (hn : n > 0) :
    ∀ S : List Nat, S.Nodup → (∀ p ∈ S, IsPrime p) →
      (∀ p : Nat, IsPrime p → p ∣ n → p ∈ S) →
      RealLogField.log (ofNatR (R := R) n) =
        sumMapR (fun p => ofNatR (padicVal n p) * RealLogField.log (ofNatR p)) S := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hnd hpr hcov
    by_cases hn2 : n ≥ 2
    · let q := minFac n
      have hq : IsPrime q := minFac_isPrime hn2
      have hqn : q ∣ n := minFac_dvd hn2
      have hq_mem : q ∈ S := hcov q hq hqn
      have hlt : stripFactor n q < n := stripFactor_lt (by omega) hq.1 hqn
      have hs_pos : stripFactor n q > 0 := stripFactor_pos (by omega)
      have hspec : q ^ padicVal n q * stripFactor n q = n := padicVal_spec (by omega) hq.1
      have hih := ih (stripFactor n q) hlt hs_pos S hnd hpr (fun p hp hps =>
        hcov p hp (Nat.dvd_trans hps (stripFactor_dvd n q)))
      have hlog_split : RealLogField.log (ofNatR (R := R) n) =
          ofNatR (padicVal n q) * RealLogField.log (ofNatR q) +
          RealLogField.log (ofNatR (stripFactor n q)) := by
        conv => lhs; rw [← hspec]
        rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos (Nat.pow_pos (by have := hq.1; omega))) (ofNatR_pos hs_pos),
            log_ofNatR_pow (by have := hq.1; omega)]
      rw [hlog_split, hih]
      have hsingle : ofNatR (R := R) (padicVal n q) * RealLogField.log (ofNatR q) =
          sumMapR (fun p => if p = q then ofNatR (padicVal n q) * RealLogField.log (ofNatR q) else (0 : R)) S :=
        (sumMapR_single_ite q (ofNatR (padicVal n q) * RealLogField.log (ofNatR q)) S hnd hq_mem).symm
      rw [hsingle, ← sumMapR_add]
      apply sumMapR_congr S
      intro p hp_mem
      have hp : IsPrime p := hpr p hp_mem
      by_cases hpq : p = q
      · rw [hpq]
        simp only [↓reduceIte]
        have hzero : padicVal (stripFactor n q) q = 0 :=
          padicVal_eq_zero_of_not_dvd (stripFactor_not_dvd (by omega) hq.1)
        rw [hzero, ofNatR_zero, zero_mul', add_zero']
      · simp only [hpq, ↓reduceIte, RealLogField.zero_add]
        have hval : padicVal n p = padicVal (stripFactor n q) p := by
          conv => lhs; rw [← hspec]
          rw [padicVal_mul (Nat.pow_pos (by have := hq.1; omega)) hs_pos hp,
              padicVal_pow (by have := hq.1; omega) hp,
              padicVal_eq_zero_of_ne_prime hp hq hpq]
          simp
        rw [hval]
    · have hn1 : n = 1 := by omega
      rw [hn1, ofNatR_one, RealLogField.log_one]
      symm
      apply sumMapR_zero
      intro p _
      rw [padicVal_one, ofNatR_zero, zero_mul']

end RealLogField

end DiophantineCombATG
