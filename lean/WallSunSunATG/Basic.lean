/-
  WallSunSunATG/Basic.lean
  Zero-dependency Lean 4.34.1 foundation for Flagship Family 008 (`WallSunSunATG`):
  1. Exact GCD-reduced rational arithmetic (`Q`) with verified algebraic & order laws.
  2. Exact rational interval arithmetic (`IV`) and outward-rounded fixed-scale (`10^12`)
     interval arithmetic (`FIV`) with proved soundness lemmas (`fdivInt_mul_le`, `le_cdivInt_mul`,
     `fivOfQ_sound`, `fivAdd`, `fivSub`, `fivMul`, `fivDivPosFIV`) and zero-GCD fast `log`
     enclosures.
  3. Pure-kernel (`decide`) certified logarithm enclosures (`log 2, log 3, log 5`) and general
     rational `logLo`/`logHi`.
  4. Elementary number theory (`IsPrime`, `Decidable (IsPrime p)`, `minFac`, `stripFactor`,
     `padicExp`, `rad`, `radOdd`, `unitaryPart`, `primeDivisors`, `sigmaK`) with complete
     pure-Lean proofs.
  5. Axiom-free `RealLogField` interface (`ℝ` ordered field + `log`/`exp`/`sqrt`/`natFloor`)
     and derived algebra, `sqrt`, `log`, `natFloor`, and `powR` bridge lemmas.
-/

namespace WallSunSunATG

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

-- ============================================================================
-- PART 3: PURE-KERNEL CERTIFIED LOGARITHM ENCLOSURES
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

def log2_lo_raw : Q := Q.ofInt 3 * logAt1Lo (Q.frac 5 4) 8 + logAt1Lo (Q.frac 128 125) 6
def log2_hi_raw : Q := Q.ofInt 3 * logAt1Hi (Q.frac 5 4) 8 + logAt1Hi (Q.frac 128 125) 6
def log3_lo_raw : Q := log2_lo_raw + logAt1Lo (Q.frac 3 2) 9
def log3_hi_raw : Q := log2_hi_raw + logAt1Hi (Q.frac 3 2) 9
def log5_lo_raw : Q := Q.ofInt 2 * log2_lo_raw + logAt1Lo (Q.frac 5 4) 8
def log5_hi_raw : Q := Q.ofInt 2 * log2_hi_raw + logAt1Hi (Q.frac 5 4) 8

-- Certified 10-digit rational endpoints:
def L2_lo : Q := Q.frac 6931471805 10000000000
def L2_hi : Q := Q.frac 6931471806 10000000000
def L3_lo : Q := Q.frac 10986122886 10000000000
def L3_hi : Q := Q.frac 10986122887 10000000000
def L5_lo : Q := Q.frac 16094379124 10000000000
def L5_hi : Q := Q.frac 16094379125 10000000000

theorem log2_cert : L2_lo < log2_lo_raw ∧ log2_hi_raw < L2_hi := by decide
theorem log3_cert : L3_lo < log3_lo_raw ∧ log3_hi_raw < L3_hi := by decide
theorem log5_cert : L5_lo < log5_lo_raw ∧ log5_hi_raw < L5_hi := by decide

def logScale (t : Q) : Int × Q :=
  let rec up (n : Int) (x : Q) : Nat → Int × Q
    | 0 => (n, x)
    | fuel + 1 =>
      if x > Q.frac 4 3 then up (n + 1) (x / Q.ofInt 2) fuel
      else if x < Q.frac 3 4 then up (n - 1) (x * Q.ofInt 2) fuel
      else (n, x)
  up 0 t 64

def logLo (t : Q) (N : Nat := 6) : Q :=
  if t == 1 then 0 else
  let (n, x) := logScale t
  let base := if n ≥ 0 then Q.ofInt n * L2_lo else Q.ofInt n * L2_hi
  base + logAt1Lo x N

def logHi (t : Q) (N : Nat := 6) : Q :=
  if t == 1 then 0 else
  let (n, x) := logScale t
  let base := if n ≥ 0 then Q.ofInt n * L2_hi else Q.ofInt n * L2_lo
  base + logAt1Hi x N

def L2_lo12 : Int := 693147180500
def L2_hi12 : Int := 693147180600
def L3_lo12 : Int := 1098612288600
def L3_hi12 : Int := 1098612288700
def L5_lo12 : Int := 1609437912400
def L5_hi12 : Int := 1609437912500

def L2_FIV : FIV := (L2_lo12, L2_hi12)
def L3_FIV : FIV := (L3_lo12, L3_hi12)
def L5_FIV : FIV := (L5_lo12, L5_hi12)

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

def fivLogQ (q : Q) : FIV := fivLogPos q.num.natAbs q.den

-- ============================================================================
-- PART 4: ELEMENTARY NUMBER THEORY (`IsPrime`, `padicExp`, `radOdd`, `unitaryPart`)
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

theorem int_natAbs_pow (x : Int) : ∀ d : Nat, (x ^ d).natAbs = x.natAbs ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, int_natAbs_pow x d]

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

theorem IsPrime.dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrime p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases hp.dvd_mul hnat with ha | hb
  · left; exact Int.ofNat_dvd_left.mpr ha
  · right; exact Int.ofNat_dvd_left.mpr hb

theorem IsPrime.dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ {k : Nat}, p ∣ a ^ k → p ∣ a
  | 0, h => by simp at h; have := hp.1; omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact hp.dvd_pow h1
    · exact h2

theorem IsPrime.dvd_pow_int {p : Nat} {a : Int} (hp : IsPrime p) : ∀ {k : Nat}, (p : Int) ∣ a ^ k → (p : Int) ∣ a
  | 0, h => by
    have h1 : (p : Int) ∣ (1 : Int) := by simpa using h
    have : p ∣ 1 := Int.ofNat_dvd_left.mp h1
    have := Nat.le_of_dvd Nat.zero_lt_one this
    have := hp.1; omega
  | k + 1, h => by
    rw [Int.pow_succ] at h
    rcases hp.dvd_mul_int h with h1 | h2
    · exact hp.dvd_pow_int h1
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

theorem isPrime_two : IsPrime 2 := by decide
theorem isPrime_three : IsPrime 3 := by decide
theorem isPrime_five : IsPrime 5 := by decide

theorem IsPrime.odd_of_ne_two {p : Nat} (hp : IsPrime p) (hne : p ≠ 2) : p % 2 = 1 := by
  by_cases h : p % 2 = 1
  · exact h
  · exfalso
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.2 2 h2 with h1 | h2eq <;> omega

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

theorem padicExp_eq_one_iff {n p : Nat} (hn : n > 0) (hp : p ≥ 2) :
    padicExp n p = 1 ↔ p ∣ n ∧ ¬ (p ^ 2 ∣ n) := by
  have hspec := padicExp_spec hn hp
  have hnd := stripFactor_not_dvd hn hp
  constructor
  · intro heq
    rw [heq, Nat.pow_one] at hspec
    constructor
    · exact ⟨stripFactor n p, hspec.symm⟩
    · intro hp2
      rw [← hspec, Nat.pow_two] at hp2
      have hd : p ∣ stripFactor n p := (Nat.mul_dvd_mul_iff_left (by omega : 0 < p)).mp hp2
      exact hnd hd
  · intro ⟨h1, h2⟩
    have hge1 : padicExp n p ≥ 1 := by
      unfold padicExp
      have hc : n > 0 ∧ p ≥ 2 ∧ p ∣ n := ⟨hn, hp, h1⟩
      simp only [hc, and_self, ↓reduceDIte]
      omega
    have hle1 : padicExp n p ≤ 1 := by
      by_cases hgt : padicExp n p ≥ 2
      · exfalso
        have hd1 : p ^ 2 ∣ p ^ padicExp n p := by
          refine ⟨p ^ (padicExp n p - 2), ?_⟩
          rw [← Nat.pow_add, Nat.add_sub_of_le hgt]
        have hd2 : p ^ padicExp n p ∣ n := ⟨stripFactor n p, hspec.symm⟩
        exact h2 (Nat.dvd_trans hd1 hd2)
      · omega
    omega

theorem padicExp_eq_zero_of_not_dvd {n p : Nat} (hnd : ¬ (p ∣ n)) : padicExp n p = 0 := by
  unfold padicExp
  split
  · rename_i h; exact absurd h.2.2 hnd
  · rfl

theorem padicExp_pos_of_dvd {n p : Nat} (hn : n > 0) (hp : p ≥ 2) (hd : p ∣ n) :
    padicExp n p ≥ 1 := by
  unfold padicExp
  have hc : n > 0 ∧ p ≥ 2 ∧ p ∣ n := ⟨hn, hp, hd⟩
  simp only [hc, and_self, ↓reduceDIte]
  omega

theorem padicExp_pow_dvd {n p : Nat} (hn : n > 0) (hp : p ≥ 2) : p ^ padicExp n p ∣ n :=
  ⟨stripFactor n p, (padicExp_spec hn hp).symm⟩

theorem padicExp_ge_of_pow_dvd {n p k : Nat} (hn : n > 0) (hp : IsPrime p) (hd : p ^ k ∣ n) :
    k ≤ padicExp n p := by
  by_cases hle : k ≤ padicExp n p
  · exact hle
  · exfalso
    have hspec := padicExp_spec hn hp.1
    have hnd := stripFactor_not_dvd hn hp.1
    have hsplit : p ^ k = p ^ padicExp n p * p ^ (k - padicExp n p) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have h1 : p ^ (k - padicExp n p) ∣ stripFactor n p := by
      have hd' : p ^ padicExp n p * p ^ (k - padicExp n p) ∣ p ^ padicExp n p * stripFactor n p := by
        rw [← hsplit, hspec]; exact hd
      exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by have := hp.1; omega))).mp hd'
    have h2 : p ∣ p ^ (k - padicExp n p) := by
      cases hsub : k - padicExp n p with
      | zero => omega
      | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
    exact hnd (Nat.dvd_trans h2 h1)

theorem padicExp_le_of_dvd {a b p : Nat} (ha : a > 0) (hb : b > 0) (hp : IsPrime p) (hd : a ∣ b) :
    padicExp a p ≤ padicExp b p :=
  padicExp_ge_of_pow_dvd hb hp (Nat.dvd_trans (padicExp_pow_dvd ha hp.1) hd)

theorem padicExp_mul {a b p : Nat} (ha : a > 0) (hb : b > 0) (hp : IsPrime p) :
    padicExp (a * b) p = padicExp a p + padicExp b p := by
  have ha_s := padicExp_spec ha hp.1
  have hb_s := padicExp_spec hb hp.1
  have h1 : p ^ (padicExp a p + padicExp b p) * (stripFactor a p * stripFactor b p) = a * b := by
    rw [Nat.pow_add]
    calc p ^ padicExp a p * p ^ padicExp b p * (stripFactor a p * stripFactor b p)
        = (p ^ padicExp a p * stripFactor a p) * (p ^ padicExp b p * stripFactor b p) := by grind
      _ = a * b := by rw [ha_s, hb_s]
  have hge : padicExp a p + padicExp b p ≤ padicExp (a * b) p :=
    padicExp_ge_of_pow_dvd (Nat.mul_pos ha hb) hp ⟨stripFactor a p * stripFactor b p, h1.symm⟩
  have hle : padicExp (a * b) p ≤ padicExp a p + padicExp b p := by
    by_cases hgt : padicExp (a * b) p > padicExp a p + padicExp b p
    · exfalso
      have hd : p ^ (padicExp a p + padicExp b p + 1) ∣ a * b := by
        have h1' : p ^ (padicExp a p + padicExp b p + 1) ∣ p ^ padicExp (a * b) p := by
          refine ⟨p ^ (padicExp (a * b) p - (padicExp a p + padicExp b p + 1)), ?_⟩
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        exact Nat.dvd_trans h1' (padicExp_pow_dvd (Nat.mul_pos ha hb) hp.1)
      rw [← h1, Nat.pow_succ] at hd
      have h2 : p ∣ stripFactor a p * stripFactor b p :=
        (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by have := hp.1; omega))).mp hd
      rcases hp.dvd_mul h2 with hpa | hpb
      · exact stripFactor_not_dvd ha hp.1 hpa
      · exact stripFactor_not_dvd hb hp.1 hpb
    · omega
  omega

theorem padicExp_self {p : Nat} (hp : p ≥ 2) : padicExp p p = 1 := by
  rw [padicExp_eq_one_iff (by omega) hp]
  refine ⟨Nat.dvd_refl p, fun h => ?_⟩
  have hle := Nat.le_of_dvd (by omega) h
  have : p ^ 2 = p * p := Nat.pow_two p
  have : p * p ≥ 2 * p := Nat.mul_le_mul_right p hp
  omega

theorem padicExp_div_prime {k q : Nat} (hk : k > 0) (hq : IsPrime q) (hd : q ∣ k) :
    padicExp (k / q) q + 1 = padicExp k q := by
  have hkdiv_pos : k / q > 0 := Nat.div_pos (Nat.le_of_dvd hk hd) (by have := hq.1; omega)
  have heq : (k / q) * q = k := Nat.div_mul_cancel hd
  have hm := padicExp_mul (a := k / q) (b := q) hkdiv_pos (by have := hq.1; omega) hq
  rw [heq, padicExp_self hq.1] at hm
  exact hm.symm

theorem padicExp_div_ne_prime {k q r : Nat} (hk : k > 0) (hq : IsPrime q) (hr : IsPrime r)
    (hne : r ≠ q) (hd : q ∣ k) :
    padicExp (k / q) r = padicExp k r := by
  have hkdiv_pos : k / q > 0 := Nat.div_pos (Nat.le_of_dvd hk hd) (by have := hq.1; omega)
  have heq : (k / q) * q = k := Nat.div_mul_cancel hd
  have hm := padicExp_mul (a := k / q) (b := q) hkdiv_pos (by have := hq.1; omega) hr
  have hrq : ¬ (r ∣ q) := fun hrd => by
    rcases hq.2 r hrd with h1 | h2
    · have := hr.1; omega
    · exact hne h2
  rw [heq, padicExp_eq_zero_of_not_dvd hrq, Nat.add_zero] at hm
  exact hm.symm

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

/-- Divisibility criterion via prime valuations: if `v_p(a) ≤ v_p(b)` for all primes `p ∣ a`,
    then `a ∣ b`. -/
theorem dvd_of_padicExp_le {a b : Nat} (ha : a > 0) (hb : b > 0)
    (hval : ∀ p : Nat, IsPrime p → p ∣ a → padicExp a p ≤ padicExp b p) : a ∣ b := by
  by_cases ha2 : a ≥ 2
  · let p := minFac a
    have hp : IsPrime p := minFac_isPrime ha2
    have hpa : p ∣ a := minFac_dvd ha2
    have hlt : stripFactor a p < a := stripFactor_lt ha hp.1 hpa
    have hs_pos : stripFactor a p > 0 := stripFactor_pos ha
    have hspec_a := padicExp_spec ha hp.1
    have hpa_le : padicExp a p ≤ padicExp b p := hval p hp hpa
    have hpow_dvd : p ^ padicExp a p ∣ b := by
      have hd1 : p ^ padicExp a p ∣ p ^ padicExp b p := by
        refine ⟨p ^ (padicExp b p - padicExp a p), ?_⟩
        rw [← Nat.pow_add, Nat.add_sub_of_le hpa_le]
      exact Nat.dvd_trans hd1 (padicExp_pow_dvd hb hp.1)
    have hstrip_dvd : stripFactor a p ∣ b := by
      apply dvd_of_padicExp_le hs_pos hb
      intro q hq hqs
      have hqa : q ∣ a := Nat.dvd_trans hqs (stripFactor_dvd a p)
      exact Nat.le_trans (padicExp_le_of_dvd hs_pos ha hq (stripFactor_dvd a p)) (hval q hq hqa)
    have hcop : Nat.gcd (p ^ padicExp a p) (stripFactor a p) = 1 := by
      have h1 : Nat.gcd p (stripFactor a p) = 1 := hp.coprime_of_not_dvd (stripFactor_not_dvd ha hp.1)
      rw [Nat.gcd_comm] at h1 ⊢
      exact nat_coprime_pow_right h1 (padicExp a p)
    rcases hpow_dvd with ⟨k, hk⟩
    have hsk : stripFactor a p ∣ k := by
      rw [hk] at hstrip_dvd
      exact nat_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop) hstrip_dvd
    rcases hsk with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [hk, hj, ← Nat.mul_assoc, hspec_a]
  · have ha1 : a = 1 := by omega
    rw [ha1]; exact Nat.one_dvd b
termination_by a

/-- If `d ∣ c * k * n` and `¬ (k ∣ d)`, then some prime `q ∣ k` satisfies `d ∣ c * (k / q) * n`. -/
theorem exists_prime_dvd_div_of_not_dvd {d c k n : Nat} (hd : d > 0) (hc : c > 0) (hk : k > 0) (hn : n > 0)
    (hdvd : d ∣ c * k * n) (hnot : ¬ (k ∣ d)) :
    ∃ q : Nat, IsPrime q ∧ q ∣ k ∧ d ∣ c * (k / q) * n := by
  have hnotall : ¬ (∀ q : Nat, IsPrime q → q ∣ k → padicExp k q ≤ padicExp d q) := by
    intro hall
    exact hnot (dvd_of_padicExp_le hk hd hall)
  -- Find a prime divisor `q ∣ k` with `padicExp d q < padicExp k q` constructively via `minFac` recursion:
  have find_q : ∀ m : Nat, m > 0 → m ∣ k → (¬ ∀ q : Nat, IsPrime q → q ∣ m → padicExp k q ≤ padicExp d q) →
      ∃ q : Nat, IsPrime q ∧ q ∣ k ∧ padicExp d q < padicExp k q := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm hmk hna
      by_cases hm2 : m ≥ 2
      · let q := minFac m
        have hq : IsPrime q := minFac_isPrime hm2
        have hqm : q ∣ m := minFac_dvd hm2
        have hqk : q ∣ k := Nat.dvd_trans hqm hmk
        by_cases hlt_val : padicExp d q < padicExp k q
        · exact ⟨q, hq, hqk, hlt_val⟩
        · have hlt_m : stripFactor m q < m := stripFactor_lt hm hq.1 hqm
          have hs_pos : stripFactor m q > 0 := stripFactor_pos hm
          have hs_dvd : stripFactor m q ∣ k := Nat.dvd_trans (stripFactor_dvd m q) hmk
          apply ih (stripFactor m q) hlt_m hs_pos hs_dvd
          intro hall_s
          apply hna
          intro r hr hrm
          by_cases hrq : r = q
          · rw [hrq]; omega
          · exact hall_s r hr ((stripFactor_prime_dvd_iff hm hq hr hrq).mpr hrm)
      · exfalso; apply hna
        intro q hq hqm
        have hm1 : m = 1 := by omega
        rw [hm1] at hqm
        have := Nat.le_of_dvd Nat.zero_lt_one hqm
        have := hq.1; omega
  rcases find_q k hk (Nat.dvd_refl k) hnotall with ⟨q, hq, hqk, hvlt⟩
  refine ⟨q, hq, hqk, ?_⟩
  have hkq_pos : k / q > 0 := Nat.div_pos (Nat.le_of_dvd hk hqk) (by have := hq.1; omega)
  have hprod_pos : c * (k / q) * n > 0 := Nat.mul_pos (Nat.mul_pos hc hkq_pos) hn
  have hckn_pos : c * k * n > 0 := Nat.mul_pos (Nat.mul_pos hc hk) hn
  apply dvd_of_padicExp_le hd hprod_pos
  intro r hr hrd
  have hv_le : padicExp d r ≤ padicExp (c * k * n) r := padicExp_le_of_dvd hd hckn_pos hr hdvd
  rw [padicExp_mul (Nat.mul_pos hc hk) hn hr, padicExp_mul hc hk hr] at hv_le
  rw [padicExp_mul (Nat.mul_pos hc hkq_pos) hn hr, padicExp_mul hc hkq_pos hr]
  by_cases hrq : r = q
  · rw [hrq] at hv_le ⊢
    have hdiv := padicExp_div_prime hk hq hqk
    omega
  · rw [padicExp_div_ne_prime hk hq hr hrq hqk]
    exact hv_le

/-- Radical `rad(n) = ∏_{p ∣ n} p` (with `rad 0 = 0, rad 1 = 1`). -/
def rad (n : Nat) : Nat :=
  if h : n ≥ 2 then
    let p := minFac n
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) (minFac_isPrime h).1 (minFac_dvd h)
    p * rad (stripFactor n p)
  else n
termination_by n

theorem rad_one : rad 1 = 1 := by unfold rad; simp

theorem rad_pos {n : Nat} (hn : n > 0) : rad n > 0 := by
  unfold rad
  split
  · rename_i h
    let p := minFac n
    have hp := minFac_isPrime h
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h)
    exact Nat.mul_pos (by have := hp.1; omega) (rad_pos (stripFactor_pos (p := p) (by omega)))
  · exact hn
termination_by n

theorem rad_dvd {n : Nat} (hn : n > 0) : rad n ∣ n := by
  unfold rad
  split
  · rename_i h
    let p := minFac n
    have hp := minFac_isPrime h
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h)
    have ih := rad_dvd (stripFactor_pos (p := p) (by omega))
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left p ih) (stripFactor_mul_dvd (by omega) hp.1 (minFac_dvd h))
  · exact Nat.dvd_refl n
termination_by n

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
      have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h2)
      by_cases heq : q = p
      · rw [heq]; exact Nat.dvd_mul_right p _
      · have hq_strip : q ∣ stripFactor n p :=
          (stripFactor_prime_dvd_iff (by omega) hp hq heq).mpr hqn
        have hq_rad : q ∣ rad (stripFactor n p) :=
          (prime_dvd_rad_iff (stripFactor_pos (by omega)) hq).mpr hq_strip
        exact Nat.dvd_mul_left_of_dvd hq_rad p
    · have hn1 : n = 1 := by omega
      rw [hn1] at hqn
      have := hq.1; have := Nat.le_of_dvd (by omega) hqn; omega
termination_by n

/-- Odd radical `radOdd(n) = ∏_{p ∣ n, p odd} p`. -/
def radOdd (n : Nat) : Nat := rad (stripFactor n 2)

theorem radOdd_pos {n : Nat} (hn : n > 0) : radOdd n > 0 :=
  rad_pos (stripFactor_pos hn)

theorem prime_dvd_radOdd_iff {n p : Nat} (hn : n > 0) (hp : IsPrime p) :
    p ∣ radOdd n ↔ p ≠ 2 ∧ p ∣ n := by
  unfold radOdd
  have hs : stripFactor n 2 > 0 := stripFactor_pos hn
  rw [prime_dvd_rad_iff hs hp]
  constructor
  · intro h
    have hne2 : p ≠ 2 := fun heq => stripFactor_not_dvd hn (by decide) (heq ▸ h)
    exact ⟨hne2, Nat.dvd_trans h (stripFactor_dvd n 2)⟩
  · intro ⟨hne2, hpn⟩
    exact (stripFactor_prime_dvd_iff hn isPrime_two hp hne2).mpr hpn

theorem radOdd_five : radOdd 5 = 5 := by
  have hr_pos : radOdd 5 > 0 := radOdd_pos (by decide)
  have hd1 : 5 ∣ radOdd 5 := (prime_dvd_radOdd_iff (by decide) isPrime_five).mpr ⟨by decide, Nat.dvd_refl 5⟩
  have hd2 : radOdd 5 ∣ 5 := Nat.dvd_trans (rad_dvd (stripFactor_pos (by decide))) (stripFactor_dvd 5 2)
  exact Nat.dvd_antisymm hd2 hd1

/-- Unitary squarefree part `P(n) = ∏_{p ∥ n} p` (with `P(0) = 0, P(1) = 1`). -/
def unitaryPart (n : Nat) : Nat :=
  if h : n ≥ 2 then
    let p := minFac n
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) (minFac_isPrime h).1 (minFac_dvd h)
    if padicExp n p == 1 then p * unitaryPart (stripFactor n p)
    else unitaryPart (stripFactor n p)
  else n
termination_by n

theorem unitaryPart_one : unitaryPart 1 = 1 := by unfold unitaryPart; simp

theorem unitaryPart_pos {n : Nat} (hn : n > 0) : unitaryPart n > 0 := by
  unfold unitaryPart
  split
  · rename_i h
    dsimp only
    let p := minFac n
    have hp := minFac_isPrime h
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h)
    have ih := unitaryPart_pos (stripFactor_pos (p := p) (by omega))
    split
    · exact Nat.mul_pos (by have := hp.1; omega) ih
    · exact ih
  · exact hn
termination_by n

theorem unitaryPart_dvd {n : Nat} (hn : n > 0) : unitaryPart n ∣ n := by
  unfold unitaryPart
  split
  · rename_i h
    dsimp only
    let p := minFac n
    have hp := minFac_isPrime h
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h)
    have ih := unitaryPart_dvd (stripFactor_pos (p := p) (by omega))
    split
    · exact Nat.dvd_trans (Nat.mul_dvd_mul_left p ih) (stripFactor_mul_dvd (by omega) hp.1 (minFac_dvd h))
    · exact Nat.dvd_trans ih (stripFactor_dvd n p)
  · exact Nat.dvd_refl n
termination_by n

theorem prime_dvd_unitaryPart_iff {n q : Nat} (hn : n > 0) (hq : IsPrime q) :
    q ∣ unitaryPart n ↔ q ∣ n ∧ ¬ (q ^ 2 ∣ n) := by
  unfold unitaryPart
  split
  · rename_i h2
    dsimp only
    let p := minFac n
    have hp : IsPrime p := minFac_isPrime h2
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h2)
    have hs_pos : stripFactor n p > 0 := stripFactor_pos (by omega)
    have ih := prime_dvd_unitaryPart_iff (n := stripFactor n p) (q := q) hs_pos hq
    by_cases hqp : q = p
    · rw [hqp]
      have hnd_s : ¬ (p ∣ unitaryPart (stripFactor n p)) := fun hd =>
        stripFactor_not_dvd (by omega) hp.1 (Nat.dvd_trans hd (unitaryPart_dvd hs_pos))
      by_cases hexp : padicExp n p = 1
      · have hbeq : (padicExp n (minFac n) == 1) = true := beq_iff_eq.mpr hexp
        simp only [hbeq, ↓reduceIte]
        have hspec := (padicExp_eq_one_iff (by omega) hp.1).mp hexp
        exact ⟨fun _ => hspec, fun _ => Nat.dvd_mul_right p _⟩
      · have hbeq : (padicExp n (minFac n) == 1) = false := beq_false_of_ne hexp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hnot : ¬ (p ∣ n ∧ ¬ (p ^ 2 ∣ n)) := fun h => hexp ((padicExp_eq_one_iff (by omega) hp.1).mpr h)
        exact ⟨fun h => absurd h hnd_s, fun h => absurd h hnot⟩
    · have hq_n_iff : q ∣ stripFactor n p ↔ q ∣ n := stripFactor_prime_dvd_iff (by omega) hp hq hqp
      have hq2_n_iff : q ^ 2 ∣ stripFactor n p ↔ q ^ 2 ∣ n := by
        constructor
        · intro h; exact Nat.dvd_trans h (stripFactor_dvd n p)
        · intro h
          have hspec := padicExp_spec (n := n) (p := p) (by omega) hp.1
          rw [← hspec] at h
          have hcop : Nat.gcd (q ^ 2) (p ^ padicExp n p) = 1 :=
            nat_coprime_pow_both (hq.coprime_of_ne hp hqp) 2 (padicExp n p)
          exact nat_dvd_of_dvd_mul_left hcop h
      split
      · constructor
        · intro h
          rcases hq.dvd_mul h with hqp' | hqu
          · rcases hp.2 q hqp' with h1 | h2
            · have := hq.1; omega
            · exact absurd h2 hqp
          · have ⟨h1, h2⟩ := ih.mp hqu
            exact ⟨hq_n_iff.mp h1, fun h => h2 (hq2_n_iff.mpr h)⟩
        · intro ⟨h1, h2⟩
          exact Nat.dvd_mul_left_of_dvd (ih.mpr ⟨hq_n_iff.mpr h1, fun h => h2 (hq2_n_iff.mp h)⟩) p
      · rw [ih, hq_n_iff, hq2_n_iff]
  · have hn1 : n = 1 := by omega
    rw [hn1]
    constructor
    · intro h; exact ⟨h, fun h2 => by
        have := Nat.le_of_dvd (by decide) h2
        have hp2 := hq.1
        have : q ^ 2 = q * q := Nat.pow_two q
        have : q * q ≥ 2 * q := Nat.mul_le_mul_right q hp2
        omega⟩
    · intro ⟨h, _⟩; exact h
termination_by n

theorem unitaryPart_squarefree {n p : Nat} (hn : n > 0) (hp : IsPrime p) :
    ¬ (p ^ 2 ∣ unitaryPart n) := by
  intro hp2
  have h1 : p ∣ unitaryPart n := Nat.dvd_trans ⟨p, Nat.pow_two p⟩ hp2
  have h2 := ((prime_dvd_unitaryPart_iff hn hp).mp h1).2
  exact h2 (Nat.dvd_trans hp2 (unitaryPart_dvd hn))

theorem unitaryPart_eq_one_of_no_prime {n : Nat} (hn : n > 0)
    (hno : ∀ p : Nat, IsPrime p → ¬ (p ∣ unitaryPart n)) : unitaryPart n = 1 := by
  have hpos := unitaryPart_pos hn
  by_cases h2 : unitaryPart n ≥ 2
  · exact absurd (minFac_dvd h2) (hno (minFac (unitaryPart n)) (minFac_isPrime h2))
  · omega

theorem squarefree_dvd_of_prime_imp {a b : Nat} (ha : a > 0) (hb : b > 0)
    (hsqf : ∀ p : Nat, IsPrime p → ¬ (p ^ 2 ∣ a))
    (himp : ∀ p : Nat, IsPrime p → p ∣ a → p ∣ b) : a ∣ b := by
  apply dvd_of_padicExp_le ha hb
  intro p hp hpa
  have h1 : padicExp a p = 1 := (padicExp_eq_one_iff ha hp.1).mpr ⟨hpa, hsqf p hp⟩
  have h2 : padicExp b p ≥ 1 := padicExp_pos_of_dvd hb hp.1 (himp p hp hpa)
  omega

/-- Sorted, duplicate-free list of distinct prime divisors of `n`. -/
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

/-- Product of all elements in a `List Nat`. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_pos {L : List Nat} (h : ∀ x ∈ L, x > 0) : listProd L > 0 := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    unfold listProd
    exact Nat.mul_pos (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem dvd_listProd_of_mem {x : Nat} {L : List Nat} (h : x ∈ L) : x ∣ listProd L := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    unfold listProd
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.dvd_mul_right x _
    · exact Nat.dvd_mul_left_of_dvd (ih hmem) y

theorem listProd_primeDivisors_eq_rad {n : Nat} (hn : n > 0) :
    listProd (primeDivisors n) = rad n := by
  unfold primeDivisors rad
  split
  · rename_i h2
    let p := minFac n
    have hp := minFac_isPrime h2
    have _hlt : stripFactor n p < n := stripFactor_lt (by omega) hp.1 (minFac_dvd h2)
    unfold listProd
    rw [listProd_primeDivisors_eq_rad (stripFactor_pos (p := p) (by omega))]
  · have hn1 : n = 1 := by omega
    rw [hn1]; rfl
termination_by n

theorem listProd_primeDivisors_unitaryPart {n : Nat} (hn : n > 0) :
    listProd (primeDivisors (unitaryPart n)) = unitaryPart n := by
  have hu_pos : unitaryPart n > 0 := unitaryPart_pos hn
  rw [listProd_primeDivisors_eq_rad hu_pos]
  apply Nat.dvd_antisymm
  · exact rad_dvd hu_pos
  · apply squarefree_dvd_of_prime_imp hu_pos (rad_pos hu_pos)
    · exact fun p hp => unitaryPart_squarefree hn hp
    · intro p hp hpu
      exact (prime_dvd_rad_iff hu_pos hp).mpr hpu

/-- Exact rational sum `σ(k) = ∑_{q ∣ k, q prime} 1/q`. -/
def sigmaK (k : Nat) : Q :=
  (primeDivisors k).foldl (fun acc q => acc + if h : q > 0 then Q.frac 1 q h else 0) 0

theorem primeDivisors_pow {p : Nat} (hp : IsPrime p) :
    ∀ {m : Nat}, m ≥ 1 → primeDivisors (p ^ m) = [p]
  | 0, hm => by omega
  | m + 1, _ => by
    have hge2 : p ^ (m + 1) ≥ 2 := by
      have hp2 := hp.1
      have h1 : p ^ m ≥ 1 := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]
      have : p ^ m * p ≥ 1 * 2 := Nat.mul_le_mul h1 hp2
      omega
    have hmf : minFac (p ^ (m + 1)) = p := by
      have hq := minFac_isPrime hge2
      have hqd := minFac_dvd hge2
      have hqp : minFac (p ^ (m + 1)) ∣ p := hq.dvd_pow hqd
      rcases hp.2 _ hqp with h1 | h2
      · have := hq.1; omega
      · exact h2
    have hstrip : stripFactor (p ^ (m + 1)) p = 1 := by
      have hs_pos : stripFactor (p ^ (m + 1)) p > 0 := stripFactor_pos (by omega)
      have hs_dvd : stripFactor (p ^ (m + 1)) p ∣ p ^ (m + 1) := stripFactor_dvd _ _
      by_cases h2 : stripFactor (p ^ (m + 1)) p ≥ 2
      · exfalso
        let q := minFac (stripFactor (p ^ (m + 1)) p)
        have hq := minFac_isPrime h2
        have hqs := minFac_dvd h2
        have hqp : q ∣ p := hq.dvd_pow (Nat.dvd_trans hqs hs_dvd)
        rcases hp.2 q hqp with h1 | h2'
        · have := hq.1; omega
        · have hpd : p ∣ stripFactor (p ^ (m + 1)) p := by
            have hq_eq : minFac (stripFactor (p ^ (m + 1)) p) = p := h2'
            rwa [hq_eq] at hqs
          exact stripFactor_not_dvd (by omega) hp.1 hpd
      · omega
    unfold primeDivisors
    simp only [hge2, ↓reduceDIte, hmf, hstrip, primeDivisors_one]

theorem sigmaK_prime_pow {p m : Nat} (hp : IsPrime p) (hm : m ≥ 1) :
    sigmaK (p ^ m) = Q.frac 1 p (by have := hp.1; omega) := by
  unfold sigmaK
  rw [primeDivisors_pow hp hm]
  have hp_pos : p > 0 := by have := hp.1; omega
  simp only [List.foldl_cons, List.foldl_nil, hp_pos, ↓reduceDIte]
  show Q.add (Q.ofNat 0) (Q.frac 1 p hp_pos) = Q.frac 1 p hp_pos
  have hmk : Q.frac 1 p hp_pos = ⟨1, p, hp_pos⟩ := by
    unfold Q.frac Q.mk'
    have hg : Nat.gcd (1 : Int).natAbs p = 1 := Nat.gcd_one_left p
    simp only [hg]; show (⟨(1 : Int) / (1 : Int), p / 1, _⟩ : Q) = ⟨1, p, hp_pos⟩; simp
  rw [hmk]
  unfold Q.add Q.ofNat Q.mk'
  have hnum : ((0 : Nat) : Int) * (p : Int) + (1 : Int) * ((1 : Nat) : Int) = 1 := by omega
  have hden : 1 * p = p := Nat.one_mul p
  have hg : Nat.gcd (1 : Int).natAbs p = 1 := Nat.gcd_one_left p
  simp only [hnum, hden, hg]
  show (⟨(1 : Int) / (1 : Int), p / 1, _⟩ : Q) = ⟨1, p, hp_pos⟩
  simp

-- ============================================================================
-- PART 5: AXIOM-FREE `RealLogField` INTERFACE & BRIDGE LEMMAS
-- ============================================================================

/-- Axiom-free typeclass capturing the standard ordered-field + `log`/`exp`/`sqrt`/`natFloor`
    properties of `ℝ` compatible with our kernel-certified `Q` enclosures. -/
class RealLogField (R : Type) extends Zero R, One R, Add R, Sub R, Neg R, Mul R, Div R, LE R, LT R where
  inv : R → R
  ofQ : Q → R
  log : R → R
  exp : R → R
  sqrt : R → R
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
  log_ofQ_bounds : ∀ (q : Q), (0 : Q) < q → ∀ N, ofQ (logLo q N) ≤ log (ofQ q) ∧ log (ofQ q) ≤ ofQ (logHi q N)
  log_L2_bounds : ofQ L2_lo ≤ log (ofQ 2) ∧ log (ofQ 2) ≤ ofQ L2_hi
  log_L3_bounds : ofQ L3_lo ≤ log (ofQ 3) ∧ log (ofQ 3) ≤ ofQ L3_hi
  log_L5_bounds : ofQ L5_lo ≤ log (ofQ 5) ∧ log (ofQ 5) ≤ ofQ L5_hi
  sqrt_nonneg : ∀ x : R, (0 : R) ≤ x → (0 : R) ≤ sqrt x
  sqrt_sq : ∀ x : R, (0 : R) ≤ x → sqrt x * sqrt x = x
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

theorem sub_lt_sub_right' {a b : R} (h : a < b) (c : R) : a - c < b - c := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
  exact add_lt_add_right' h (-c)

theorem mul_le_mul_of_nonneg_left' {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := sub_nonneg_of_le hab
  have hmul : 0 ≤ c * (b - a) := RealLogField.mul_nonneg hc hsub
  have heq : c * (b - a) = c * b - c * a := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
  rw [heq] at hmul; exact le_of_sub_nonneg hmul

theorem mul_le_mul_of_nonneg_right' {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [RealLogField.mul_comm a c, RealLogField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : R} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  have hsub : 0 < b - a := sub_pos_of_lt hab
  have hmul : 0 < c * (b - a) := RealLogField.mul_pos hc hsub
  have heq : c * (b - a) = c * b - c * a := by
    rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
  rw [heq] at hmul; exact lt_of_sub_pos hmul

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

theorem inv_anti_pos {a b : R} (ha : 0 < a) (hle : a ≤ b) :
    RealLogField.inv b ≤ RealLogField.inv a := by
  have hb : 0 < b := lt_of_lt_of_le' ha hle
  have h1 := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' ha)) hle
  rw [inv_mul_cancel' (ne_of_gt ha)] at h1
  have h2 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hb)) h1
  rw [RealLogField.one_mul, RealLogField.mul_assoc, RealLogField.mul_inv_cancel b (ne_of_gt hb),
      mul_one'] at h2
  exact h2

theorem inv_mul' {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    RealLogField.inv (a * b) = RealLogField.inv a * RealLogField.inv b := by
  have hab : a * b ≠ 0 := by
    intro h0
    have h1 := congrArg (RealLogField.inv a * ·) h0
    rw [← RealLogField.mul_assoc, inv_mul_cancel' ha, RealLogField.one_mul, mul_zero'] at h1
    exact hb h1
  have h1 : (a * b) * (RealLogField.inv a * RealLogField.inv b) = 1 := by
    have e : (a * b) * (RealLogField.inv a * RealLogField.inv b) =
             (a * RealLogField.inv a) * (b * RealLogField.inv b) := by ac_rfl
    rw [e, RealLogField.mul_inv_cancel a ha, RealLogField.mul_inv_cancel b hb, RealLogField.one_mul]
  have h2 := congrArg (RealLogField.inv (a * b) * ·) h1
  rw [← RealLogField.mul_assoc, inv_mul_cancel' hab, RealLogField.one_mul, mul_one'] at h2
  exact h2.symm

theorem div_pos' {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_pos ha (inv_pos' hb)

theorem div_nonneg' {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_nonneg ha (le_of_lt' (inv_pos' hb))

theorem div_le_div_of_pos_right {a b c : R} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc)) hab

theorem div_lt_div_of_pos_right {a b c : R} (hc : 0 < c) (hab : a < b) : a / c < b / c := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right' (inv_pos' hc) hab

theorem div_le_div_of_nonneg_left {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left' ha (inv_anti_pos hb hbc)

theorem div_mul_cancel' {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, inv_mul_cancel' hb, mul_one']

theorem mul_div_cancel' {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, RealLogField.mul_inv_cancel b hb, mul_one']

theorem div_add_div_same (a b c : R) : a / c + b / c = (a + b) / c := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
      ← right_distrib']

theorem div_sub_div_same (a b c : R) : a / c - b / c = (a - b) / c := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
      RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
      ← neg_mul', ← right_distrib']

theorem cancel_pos_left {c a b : R} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hc)) h
  rwa [← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
       inv_mul_cancel' (ne_of_gt hc), RealLogField.one_mul, RealLogField.one_mul] at h1

theorem cancel_pos_left_lt {c a b : R} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  have h1 := mul_lt_mul_of_pos_left' (inv_pos' hc) h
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

theorem ofNatR_le_iff {m n : Nat} : ofNatR (R := R) m ≤ ofNatR n ↔ m ≤ n := by
  rw [ofNatR, ofNatR, RealLogField.ofQ_le_iff]
  show (m : Int) * 1 ≤ (n : Int) * 1 ↔ m ≤ n; omega

theorem ofNatR_lt_iff {m n : Nat} : ofNatR (R := R) m < ofNatR n ↔ m < n := by
  rw [ofNatR, ofNatR, ofQ_lt_iff]
  show (m : Int) * 1 < (n : Int) * 1 ↔ m < n; omega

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

theorem ofIntR_ofNat (n : Nat) : ofIntR (R := R) (n : Int) = ofNatR n := rfl

theorem ofIntR_add (a b : Int) : ofIntR (R := R) (a + b) = ofIntR a + ofIntR b := by
  have hq : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b := by
    unfold Q.ofInt
    show ⟨a + b, 1, Nat.zero_lt_one⟩ =
         Q.mk' (a * (1 : Nat) + b * (1 : Nat)) (1 * 1) (Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one)
    unfold Q.mk'; simp
  rw [ofIntR, hq, RealLogField.ofQ_add]; rfl

theorem ofIntR_sub (a b : Int) : ofIntR (R := R) (a - b) = ofIntR a - ofIntR b := by
  have hq : Q.ofInt (a - b) = Q.ofInt a - Q.ofInt b := by
    unfold Q.ofInt
    show ⟨a - b, 1, Nat.zero_lt_one⟩ =
         Q.mk' (a * (1 : Nat) + (-b) * (1 : Nat)) (1 * 1) (Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one)
    unfold Q.mk'; simp [Int.sub_eq_add_neg]
  rw [ofIntR, hq, ofQ_sub]; rfl

theorem ofIntR_mul (a b : Int) : ofIntR (R := R) (a * b) = ofIntR a * ofIntR b := by
  have hq : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
    unfold Q.ofInt
    show ⟨a * b, 1, Nat.zero_lt_one⟩ =
         Q.mk' (a * b) (1 * 1) (Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one)
    unfold Q.mk'; simp
  rw [ofIntR, hq, RealLogField.ofQ_mul]; rfl

theorem ofIntR_neg (a : Int) : ofIntR (R := R) (-a) = -(ofIntR a) := by
  rw [ofIntR, ofIntR, ← RealLogField.ofQ_neg]; rfl

theorem ofIntR_le {a b : Int} (h : a ≤ b) : ofIntR (R := R) a ≤ ofIntR b :=
  RealLogField.ofQ_le_iff.mpr (by show a * 1 ≤ b * 1; omega)

theorem ofIntR_lt {a b : Int} (h : a < b) : ofIntR (R := R) a < ofIntR b :=
  ofQ_lt_iff.mpr (by show a * 1 < b * 1; omega)

theorem ofIntR_natAbs_of_nonneg {a : Int} (ha : a ≥ 0) :
    ofNatR (R := R) a.natAbs = ofIntR a := by
  rw [← ofIntR_ofNat, Int.natAbs_of_nonneg ha]

theorem ofNatR_pow (m : Nat) : ∀ k : Nat, ofNatR (R := R) (m ^ k) = powR (ofNatR m) k
  | 0 => RealLogField.ofQ_one
  | k + 1 => by rw [Nat.pow_succ, ofNatR_mul, ofNatR_pow m k]; rfl

theorem powR_pos {x : R} (hx : 0 < x) : ∀ n : Nat, 0 < powR x n
  | 0 => RealLogField.zero_lt_one
  | n + 1 => RealLogField.mul_pos (powR_pos hx n) hx

theorem powR_add (x : R) (m : Nat) : ∀ n : Nat, powR x (m + n) = powR x m * powR x n
  | 0 => by simp [powR, mul_one']
  | n + 1 => by
    rw [Nat.add_succ]
    show powR x (m + n) * x = powR x m * (powR x n * x)
    rw [powR_add x m n, RealLogField.mul_assoc]

theorem powR_mul (x : R) (m : Nat) : ∀ n : Nat, powR x (m * n) = powR (powR x m) n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, powR_add, powR_mul x m n]; rfl

theorem powR_mul_distrib (x y : R) : ∀ n : Nat, powR (x * y) n = powR x n * powR y n
  | 0 => by show (1 : R) = 1 * 1; rw [RealLogField.one_mul]
  | n + 1 => by
    show powR (x * y) n * (x * y) = (powR x n * x) * (powR y n * y)
    rw [powR_mul_distrib x y n]; ac_rfl

theorem powR_one : ∀ n : Nat, powR (1 : R) n = 1
  | 0 => rfl
  | n + 1 => by show powR (1 : R) n * 1 = 1; rw [powR_one n, RealLogField.one_mul]

theorem powR_ne_zero {x : R} (hx : x ≠ 0) : ∀ n : Nat, powR x n ≠ 0
  | 0 => ne_of_gt RealLogField.zero_lt_one
  | n + 1 => fun h0 => by
    have h1 : powR x n * x * RealLogField.inv x = 0 * RealLogField.inv x := congrArg (· * RealLogField.inv x) h0
    rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel x hx, mul_one', zero_mul'] at h1
    exact powR_ne_zero hx n h1

theorem powR_inv {x : R} (hx : x ≠ 0) : ∀ n : Nat, powR (RealLogField.inv x) n = RealLogField.inv (powR x n)
  | 0 => by
    show (1 : R) = RealLogField.inv 1
    have h := RealLogField.mul_inv_cancel (1 : R) (ne_of_gt RealLogField.zero_lt_one)
    rw [RealLogField.one_mul] at h; exact h.symm
  | n + 1 => by
    show powR (RealLogField.inv x) n * RealLogField.inv x = RealLogField.inv (powR x n * x)
    rw [powR_inv hx n, inv_mul' (powR_ne_zero hx n) hx]

theorem powR_mono_base {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, powR x n ≤ powR y n
  | 0 => RealLogField.le_refl 1
  | n + 1 => by
    show powR x n * x ≤ powR y n * y
    have hy : 0 ≤ y := RealLogField.le_trans hx hxy
    have hxn : 0 ≤ powR x n := by
      clear hxy hy
      induction n with
      | zero => exact le_of_lt' RealLogField.zero_lt_one
      | succ k ih => exact RealLogField.mul_nonneg ih hx
    exact RealLogField.le_trans
      (mul_le_mul_of_nonneg_left' hxn hxy)
      (mul_le_mul_of_nonneg_right' hy (powR_mono_base hx hxy n))

theorem powR_ge_one {x : R} (hx : 1 ≤ x) : ∀ n : Nat, 1 ≤ powR x n
  | 0 => RealLogField.le_refl 1
  | n + 1 => by
    have h := powR_mono_base (le_of_lt' RealLogField.zero_lt_one) hx (n + 1)
    rwa [powR_one] at h

theorem powR_mono_exp {x : R} (hx : 1 ≤ x) {m n : Nat} (hmn : m ≤ n) :
    powR x m ≤ powR x n := by
  have hxpos : 0 < x := lt_of_lt_of_le' RealLogField.zero_lt_one hx
  have heq : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [heq, powR_add]
  have h1 : 1 ≤ powR x (n - m) := powR_ge_one hx (n - m)
  have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' (powR_pos hxpos m)) h1
  rwa [mul_one'] at h2

theorem powR_lt_powR_of_gt_one {x : R} (hx : 1 < x) {m n : Nat} (hmn : m < n) :
    powR x m < powR x n := by
  have hxpos : 0 < x := lt_trans' RealLogField.zero_lt_one hx
  have h1 : 1 < powR x (n - m) := by
    have hk : n - m = (n - m - 1) + 1 := by omega
    rw [hk]
    show 1 < powR x (n - m - 1) * x
    have hge : 1 ≤ powR x (n - m - 1) := powR_ge_one (le_of_lt' hx) _
    have hm := mul_le_mul_of_nonneg_right' (le_of_lt' hxpos) hge
    rw [RealLogField.one_mul] at hm
    exact lt_of_lt_of_le' hx hm
  have heq : n = m + (n - m) := (Nat.add_sub_of_le (Nat.le_of_lt hmn)).symm
  rw [heq, powR_add]
  have h2 := mul_lt_mul_of_pos_left' (powR_pos hxpos m) h1
  rwa [mul_one'] at h2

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

theorem log_one_add_le {x : R} (hx : 0 ≤ x) : RealLogField.log (1 + x) ≤ x := by
  have hpos : (0 : R) < 1 + x := lt_of_lt_of_le' RealLogField.zero_lt_one (by
    have h := RealLogField.add_le_add_left hx (1 : R)
    rwa [add_zero'] at h)
  have h := RealLogField.log_mono hpos (RealLogField.one_add_le_exp x)
  rwa [RealLogField.log_exp] at h

theorem sqrt_pos {x : R} (hx : 0 < x) : 0 < RealLogField.sqrt x := by
  have hnn := RealLogField.sqrt_nonneg x (le_of_lt' hx)
  rw [RealLogField.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : RealLogField.sqrt x = 0 := RealLogField.le_antisymm hle hnn
  have hsq := RealLogField.sqrt_sq x (le_of_lt' hx)
  rw [h0, mul_zero'] at hsq
  exact ne_of_gt hx hsq.symm

theorem sq_lt_sq_of_nonneg_lt {a b : R} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have hb : 0 < b := lt_of_le_of_lt' ha hab
  have h1 : a * a ≤ a * b := mul_le_mul_of_nonneg_left' ha (le_of_lt' hab)
  have h2 : a * b < b * b := mul_lt_mul_of_pos_right' hb hab
  exact lt_of_le_of_lt' h1 h2

theorem le_of_sq_le_sq {a b : R} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  rcases RealLogField.le_total a b with hle | hge
  · exact hle
  · by_cases heq : b = a
    · rw [heq]; exact RealLogField.le_refl a
    · exfalso
      have hlt : b < a := RealLogField.lt_iff_le_not_le.mpr ⟨hge, fun hab => heq (RealLogField.le_antisymm hge hab)⟩
      exact not_le_of_lt (sq_lt_sq_of_nonneg_lt hb hlt) hsq

theorem sqrt_mono {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) :
    RealLogField.sqrt x ≤ RealLogField.sqrt y := by
  have hy : 0 ≤ y := RealLogField.le_trans hx hxy
  apply le_of_sq_le_sq (RealLogField.sqrt_nonneg x hx) (RealLogField.sqrt_nonneg y hy)
  rw [RealLogField.sqrt_sq x hx, RealLogField.sqrt_sq y hy]
  exact hxy

theorem sqrt_unique {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsq : y * y = x) :
    RealLogField.sqrt x = y := by
  apply RealLogField.le_antisymm
  · apply le_of_sq_le_sq (RealLogField.sqrt_nonneg x hx) hy
    rw [RealLogField.sqrt_sq x hx, hsq]; exact RealLogField.le_refl x
  · apply le_of_sq_le_sq hy (RealLogField.sqrt_nonneg x hx)
    rw [RealLogField.sqrt_sq x hx, hsq]; exact RealLogField.le_refl x

theorem sqrt_ofQ_bounds {lo hi q : Q} (hlo : (0 : Q) ≤ lo) (hhi : (0 : Q) ≤ hi) (hq : (0 : Q) ≤ q)
    (h1 : lo * lo ≤ q) (h2 : q ≤ hi * hi) :
    RealLogField.ofQ (R := R) lo ≤ RealLogField.sqrt (RealLogField.ofQ (R := R) q) ∧
    RealLogField.sqrt (RealLogField.ofQ (R := R) q) ≤ RealLogField.ofQ (R := R) hi := by
  have hqR : (0 : R) ≤ RealLogField.ofQ q := ofQ_nonneg hq
  constructor
  · apply le_of_sq_le_sq (ofQ_nonneg hlo) (RealLogField.sqrt_nonneg _ hqR)
    rw [RealLogField.sqrt_sq _ hqR, ← RealLogField.ofQ_mul]
    exact RealLogField.ofQ_le_iff.mpr h1
  · apply le_of_sq_le_sq (RealLogField.sqrt_nonneg _ hqR) (ofQ_nonneg hhi)
    rw [RealLogField.sqrt_sq _ hqR, ← RealLogField.ofQ_mul]
    exact RealLogField.ofQ_le_iff.mpr h2

theorem natFloor_le_of_le {x : R} (hx : 0 ≤ x) {n : Nat} (hn : ofNatR n ≤ x) :
    n ≤ RealLogField.natFloor x := by
  have hlt : ofNatR (R := R) n < ofNatR (RealLogField.natFloor x + 1) :=
    lt_of_le_of_lt' hn (RealLogField.lt_natFloor_succ x hx)
  have hnat : n < RealLogField.natFloor x + 1 := ofNatR_lt_iff.mp hlt
  omega

theorem le_of_le_natFloor {x : R} (hx : 0 ≤ x) {n : Nat} (hn : n ≤ RealLogField.natFloor x) :
    ofNatR (R := R) n ≤ x :=
  RealLogField.le_trans (ofNatR_le hn) (RealLogField.natFloor_le x hx)

theorem le_natFloor_iff {x : R} (hx : 0 ≤ x) (n : Nat) :
    n ≤ RealLogField.natFloor x ↔ ofNatR (R := R) n ≤ x :=
  ⟨le_of_le_natFloor hx, natFloor_le_of_le hx⟩

theorem lt_of_natFloor_eq_zero {x : R} (hx : 0 ≤ x) (h0 : RealLogField.natFloor x = 0) :
    x < 1 := by
  have h := RealLogField.lt_natFloor_succ x hx
  rw [h0] at h
  show x < 1
  rwa [show RealLogField.ofQ (R := R) (Q.ofNat (0 + 1)) = 1 from RealLogField.ofQ_one] at h

end RealLogField
end WallSunSunATG
