/-
  ArithDynamicsATG/Basic.lean
  Zero-dependency Lean 4.34.1 foundation for Flagship Family 006 (`ArithDynamicsATG` —
  Arithmetic Dynamics, Arboreal Galois Theory & Silverman S-Integral Orbits):
  1. Exact GCD-reduced rational arithmetic (`Q`) with verified algebraic & order laws.
  2. Exact rational interval arithmetic (`IV`) and outward-rounded fixed-scale (`10^12`)
     interval arithmetic (`FIV`, including `fivSqrtPos`) with proved soundness lemmas.
  3. Pure-kernel (`decide`) 12-digit certified transcendental enclosures (`log 2`, `log 3`,
     `log 5`, `log 7`, `pi`, `eulerGamma`, `gamma0`, Beal hexagon flag heights
     `S0_HEX = (1/2) log 2 - (1/4) log 3`, `S1_HEX = (1/2) log 2 + (1/4) log 3`,
     and Euclidean cuspidal flag height `S_HALF_LOG2 = (1/2) log 2`) and general `logLo`/`logHi`.
  4. Computable elementary number theory (`IsPrime`, `Decidable (IsPrime p)`, `minFac`,
     `stripFactor`, `padicVal`, `primeDivisors`, `primeSupport`, `rad`, `radGt3`, `sDiv`)
     with complete pure-Lean proofs.
  5. Axiom-free `RealLogField` interface (`ℝ` ordered field + `sqrt`/`log`/`exp`/`natFloor`/
     `rpow`) and derived algebra, `powR`, `rpow`, `sumMapR`, `prodMapR`,
     `log_eq_sum_padicVal`, `log_radGt3`, and rational-height helpers.
-/

namespace ArithDynamicsATG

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
  unfold Q.max; split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : Q) : b ≤ Q.max a b := by
  unfold Q.max; split
  · exact le_refl b
  · rename_i h; show b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega

theorem max_le {a b c : Q} (ha : a ≤ c) (hb : b ≤ c) : Q.max a b ≤ c := by
  unfold Q.max; split
  · exact hb
  · exact ha

theorem min_le_left (a b : Q) : Q.min a b ≤ a := by
  unfold Q.min; split
  · exact le_refl a
  · rename_i h; show b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega

theorem min_le_right (a b : Q) : Q.min a b ≤ b := by
  unfold Q.min; split
  · assumption
  · exact le_refl b

theorem le_min {a b c : Q} (ha : c ≤ a) (hb : c ≤ b) : c ≤ Q.min a b := by
  unfold Q.min; split
  · exact ha
  · exact hb

theorem pos_num_pos {q : Q} (hq : (0 : Q) < q) : q.num > 0 := by
  have h1 : (0 : Int) * (q.den : Int) < q.num * 1 := hq
  omega

theorem inv_pos {q : Q} (hq : (0 : Q) < q) : (0 : Q) < Q.inv q := by
  have hn : q.num > 0 := pos_num_pos hq
  unfold Q.inv
  simp only [hn, ↓reduceDIte]
  have hna : q.num.natAbs > 0 := by omega
  have hspec := mk'_spec (q.den : Int) q.num.natAbs hna
  have hden_pos : ((mk' (q.den : Int) q.num.natAbs hna).den : Int) > 0 := den_pos_int _
  have hqd : (q.den : Int) > 0 := den_pos_int q
  have hprod : (q.den : Int) * ((mk' (q.den : Int) q.num.natAbs hna).den : Int) > 0 :=
    Int.mul_pos hqd hden_pos
  show (0 : Int) * ((mk' (q.den : Int) q.num.natAbs hna).den : Int) <
       (mk' (q.den : Int) q.num.natAbs hna).num * 1
  by_cases hle : (mk' (q.den : Int) q.num.natAbs hna).num ≤ 0
  · exfalso
    have hm := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ q.num.natAbs)
    omega
  · omega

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

/-- Outward-rounded square root of a positive rational `num / den` (`num > 0, den > 0`) in `FIV`.
    `lo = floor(sqrt(num * S12^2 / den))` satisfies `lo^2 * den ≤ num * S12^2`,
    and `hi = lo + 1` (or `lo + 2` if `num * S12^2 % den != 0`, always checking `hi^2 * den ≥ num * S12^2`). -/
def fivSqrtFrac (num den : Nat) : FIV :=
  let scaled := (num * S12 * S12) / den
  let r := Nat.sqrt scaled
  let hi := if r * r * den ≥ num * S12 * S12 then r
            else if (r + 1) * (r + 1) * den ≥ num * S12 * S12 then r + 1
            else r + 2
  ((r : Int), (hi : Int))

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

def log2_lo_raw : Q := Q.ofInt 3 * logAt1Lo (Q.frac 5 4) 8 + logAt1Lo (Q.frac 128 125) 5
def log2_hi_raw : Q := Q.ofInt 3 * logAt1Hi (Q.frac 5 4) 8 + logAt1Hi (Q.frac 128 125) 5
def log3_lo_raw : Q := log2_lo_raw + logAt1Lo (Q.frac 5 4) 8 + logAt1Lo (Q.frac 6 5) 8
def log3_hi_raw : Q := log2_hi_raw + logAt1Hi (Q.frac 5 4) 8 + logAt1Hi (Q.frac 6 5) 8
def log5_lo_raw : Q := Q.ofInt 2 * log2_lo_raw + logAt1Lo (Q.frac 5 4) 8
def log5_hi_raw : Q := Q.ofInt 2 * log2_hi_raw + logAt1Hi (Q.frac 5 4) 8
def log7_lo_raw : Q := Q.ofInt 3 * log2_lo_raw - logAt1Hi (Q.frac 8 7) 7
def log7_hi_raw : Q := Q.ofInt 3 * log2_hi_raw - logAt1Lo (Q.frac 8 7) 7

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

/-- Zero-GCD rigorous `log(num / den)` in `FIV` for `den < num` and `2 * num ≤ 3 * den`. -/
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
def fivLogNat (n : Nat) : FIV := fivLogPos n 1

/-- Entropy function `F(q) = q * log q` (`F(0) = 0`) in `FIV`. -/
def fivFEnt (q : Q) : FIV :=
  if q.num == 0 then (0, 0)
  else fivScale q (fivLogQ q)

def LOG2PI_FIV : FIV :=
  ((fivLogPos (2 * PI_lo12.toNat) S12).1, (fivLogPos (2 * PI_hi12.toNat) S12).2)

def GAMMA0_FIV : FIV := fivAdd GAMMA_FIV LOG2PI_FIV

/-- Beal hexagon flag heights (`L_∞` metric on `f_24` and `f_18`):
    `S_0 = (1/2) log 2 - (1/4) log 3`, `S_1 = (1/2) log 2 + (1/4) log 3`. -/
def S0_HEX_FIV : FIV := fivSub (fivScale (Q.frac 1 2) L2_FIV) (fivScale (Q.frac 1 4) L3_FIV)
def S1_HEX_FIV : FIV := fivAdd (fivScale (Q.frac 1 2) L2_FIV) (fivScale (Q.frac 1 4) L3_FIV)

/-- Euclidean (`I_2` metric on `f_{X_0(8)}`) cuspidal flag heights: `S_0 = 0`, `S_1 = (1/2) log 2`. -/
def S0_EUC_FIV : FIV := (0, 0)
def S1_EUC_FIV : FIV := fivScale (Q.frac 1 2) L2_FIV

theorem gamma0_cert : 2415092720000 < GAMMA0_FIV.1 ∧ GAMMA0_FIV.2 < 2415092750000 := by decide

-- ============================================================================
-- PART 4: ELEMENTARY NUMBER THEORY (`IsPrime`, `padicVal`, `rad`, `radGt3`, `sDiv`)
-- ============================================================================

theorem int_natAbs_mul (a b : Int) : (a * b).natAbs = a.natAbs * b.natAbs :=
  Int.natAbs_mul a b

theorem int_natAbs_pow (a : Int) : ∀ k : Nat, (a ^ k).natAbs = a.natAbs ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.natAbs_mul, int_natAbs_pow a k, Nat.pow_succ]

theorem int_pow_two (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem int_dvd_mul_left {a b c : Int} (h : a ∣ b) : a ∣ b * c :=
  Int.dvd_trans h (Int.dvd_mul_right b c)

theorem int_dvd_mul_right {a b c : Int} (h : a ∣ c) : a ∣ b * c :=
  Int.dvd_trans h (Int.dvd_mul_left b c)

/-- Bézout's identity for natural numbers proved by strong induction on `b` (zero Mathlib). -/
theorem exists_bezout_nat : ∀ (a b : Nat), ∃ u v : Int, (a : Int) * u + (b : Int) * v = (Nat.gcd a b : Int) := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact ⟨1, 0, by simp⟩
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      rcases ih (a % b) hlt b with ⟨u, v, huv⟩
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have h := Nat.div_add_mod a b
        have h' : (a : Int) = ((b * (a / b) + a % b : Nat) : Int) := congrArg Nat.cast h.symm
        simpa [Int.natCast_add, Int.natCast_mul] using h'
      refine ⟨v, u - ((a / b : Nat) : Int) * v, ?_⟩
      rw [hgcd, ← huv]
      have hsub : (b : Int) * (u - ((a / b : Nat) : Int) * v) =
                  (b : Int) * u - (b : Int) * ((a / b : Nat) : Int) * v := by
        rw [Int.mul_sub, Int.mul_assoc]
      have hmul : (a : Int) * v = (b : Int) * ((a / b : Nat) : Int) * v + ((a % b : Nat) : Int) * v := by
        rw [hdiv, Int.add_mul]
      omega

theorem nat_dvd_mul_left_of_dvd {a b c : Nat} (h : a ∣ b) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_right b c)

theorem nat_dvd_mul_right_of_dvd {a b c : Nat} (h : a ∣ c) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_left c b)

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

theorem nat_coprime_mul_left {a b c : Nat} (hac : Nat.gcd a c = 1) (hbc : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  rw [Nat.gcd_comm]
  exact nat_coprime_mul_right (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm])

theorem nat_coprime_pow_right {a b : Nat} (h : Nat.gcd a b = 1) :
    ∀ d : Nat, Nat.gcd a (b ^ d) = 1
  | 0 => by simp
  | d + 1 => by
    rw [Nat.pow_succ]
    exact nat_coprime_mul_right (nat_coprime_pow_right h d) h

theorem nat_coprime_pow_left {a b : Nat} (h : Nat.gcd a b = 1) (d : Nat) :
    Nat.gcd (a ^ d) b = 1 := by
  rw [Nat.gcd_comm]
  exact nat_coprime_pow_right (by rwa [Nat.gcd_comm]) d

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def noProperDivFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noProperDivFrom n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  decide (n ≥ 2) && noProperDivFrom n 2 n

theorem noProperDivFrom_iff : ∀ (fuel n d : Nat), d ≥ 2 → n ≤ d + fuel →
    (noProperDivFrom n d fuel = true ↔ ∀ k : Nat, d ≤ k → k * k ≤ n → ¬ (k ∣ n))
  | 0, n, d, hd, hle => by
    simp only [noProperDivFrom, true_iff]
    intro k hk1 hk2
    have : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    omega
  | fuel + 1, n, d, hd, hle => by
    unfold noProperDivFrom
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hk1 hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp only [hgt, ↓reduceIte]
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
      · exfalso
        rcases hd with ⟨k, hk⟩
        have hk_ge2 : k ≥ 2 := by
          cases k with
          | zero => simp at hk; omega
          | succ k' =>
            cases k' with
            | zero => simp at hk; omega
            | succ _ => omega
        by_cases hdk : d ≤ k
        · have hdsq : d * d ≤ p := by rw [hk]; exact Nat.mul_le_mul_left d hdk
          exact hfor d (by omega) hdsq ⟨k, hk⟩
        · have hksq : k * k ≤ p := by rw [hk]; exact Nat.mul_le_mul_right k (by omega)
          exact hfor k hk_ge2 hksq ⟨d, by rw [Nat.mul_comm]; exact hk⟩
  · intro ⟨hp2, hall⟩
    refine ⟨hp2, (noProperDivFrom_iff p p 2 (by decide) (by omega)).mpr ?_⟩
    intro k hk1 hk2 hkdvd
    rcases hall k hkdvd with h1 | h2
    · omega
    · subst h2
      have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk1
      omega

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

/-- Smallest divisor `≥ d` of `n` (fuel-structural so `minFac` reduces in `decide`). -/
def minFacFuel (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if d ≥ 2 ∧ d ≤ n then
      if d ∣ n then d else minFacFuel n (d + 1) fuel
    else n

def minFac (n : Nat) : Nat := minFacFuel n 2 n

theorem minFacFuel_dvd : ∀ (fuel n d : Nat), d ≥ 2 → d ≤ n → n ≤ d + fuel → minFacFuel n d fuel ∣ n
  | 0, n, d, _, _, _ => Nat.dvd_refl n
  | fuel + 1, n, d, hd, hle, hfuel => by
    unfold minFacFuel
    have hc : d ≥ 2 ∧ d ≤ n := ⟨hd, hle⟩
    simp only [hc, and_self, ↓reduceIte]
    split
    · assumption
    · rename_i hnd
      have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
      exact minFacFuel_dvd fuel n (d + 1) (by omega) (by omega) (by omega)

theorem minFacFuel_ge : ∀ (fuel n d : Nat), d ≥ 2 → d ≤ n → n ≤ d + fuel → minFacFuel n d fuel ≥ d
  | 0, n, d, _, hle, _ => hle
  | fuel + 1, n, d, hd, hle, hfuel => by
    unfold minFacFuel
    have hc : d ≥ 2 ∧ d ≤ n := ⟨hd, hle⟩
    simp only [hc, and_self, ↓reduceIte]
    split
    · exact Nat.le_refl d
    · rename_i hnd
      have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
      have := minFacFuel_ge fuel n (d + 1) (by omega) (by omega) (by omega)
      omega

theorem minFacFuel_minimal : ∀ (fuel n d k : Nat), d ≥ 2 → d ≤ n → n ≤ d + fuel →
    d ≤ k → k ∣ n → minFacFuel n d fuel ≤ k
  | 0, n, d, k, _, hle, hfuel, hk1, hk2 => by
    have hdn : d = n := by omega
    have hk_le : k ≤ n := Nat.le_of_dvd (by omega) hk2
    unfold minFacFuel; omega
  | fuel + 1, n, d, k, hd, hle, hfuel, hk1, hk2 => by
    unfold minFacFuel
    have hc : d ≥ 2 ∧ d ≤ n := ⟨hd, hle⟩
    simp only [hc, and_self, ↓reduceIte]
    split
    · exact hk1
    · rename_i hnd
      have hne : d ≠ k := fun heq => hnd (heq ▸ hk2)
      have : d ≠ n := fun heq => hnd (heq ▸ Nat.dvd_refl n)
      exact minFacFuel_minimal fuel n (d + 1) k (by omega) (by omega) (by omega) (by omega) hk2

theorem minFac_dvd {n : Nat} (hn : n ≥ 2) : minFac n ∣ n :=
  minFacFuel_dvd n n 2 (by omega) hn (by omega)

theorem minFac_isPrime {n : Nat} (hn : n ≥ 2) : IsPrime (minFac n) := by
  refine ⟨minFacFuel_ge n n 2 (by omega) hn (by omega), ?_⟩
  intro k hk
  by_cases hk1 : k ≤ 1
  · have hpos : k > 0 := by
      by_cases h0 : k = 0
      · rw [h0] at hk
        rcases hk with ⟨m, hm⟩
        have hge : minFac n ≥ 2 := minFacFuel_ge n n 2 (by omega) hn (by omega)
        simp at hm; omega
      · omega
    left; omega
  · right
    have hk_n : k ∣ n := Nat.dvd_trans hk (minFac_dvd hn)
    have hle1 : minFac n ≤ k := minFacFuel_minimal n n 2 k (by omega) hn (by omega) (by omega) hk_n
    have hmf_pos : minFac n > 0 := by have hge : minFac n ≥ 2 := minFacFuel_ge n n 2 (by omega) hn (by omega); omega
    have hle2 : k ≤ minFac n := Nat.le_of_dvd hmf_pos hk
    omega

/-- Repeatedly divide `n` by `p` (for `p ≥ 2`) until `p ∤ result` (fuel-structural). -/
def stripFactorFuel (p : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    if n > 0 ∧ p ≥ 2 ∧ p ∣ n then stripFactorFuel p fuel (n / p) else n

def stripFactor (n p : Nat) : Nat := stripFactorFuel p n n

/-- Exact `p`-adic valuation `v_p(n)` of `p ≥ 2` in `n > 0` (fuel-structural). -/
def padicValFuel (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n > 0 ∧ p ≥ 2 ∧ p ∣ n then 1 + padicValFuel p fuel (n / p) else 0

def padicVal (n p : Nat) : Nat := padicValFuel p n n

theorem stripFactorFuel_eq_of_ge (p : Nat) :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → stripFactorFuel p f1 n = stripFactorFuel p f2 n
  | 0, f2, n, h1, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; cases f2 <;> simp [stripFactorFuel]
  | f1 + 1, 0, n, _, h2 => by
    have hn0 : n = 0 := by omega
    subst hn0; simp [stripFactorFuel]
  | f1 + 1, f2 + 1, n, h1, h2 => by
    unfold stripFactorFuel
    split
    · rename_i h
      have hlt : n / p < n := Nat.div_lt_self h.1 (by omega)
      exact stripFactorFuel_eq_of_ge p f1 f2 (n / p) (by omega) (by omega)
    · rfl

theorem padicValFuel_eq_of_ge (p : Nat) :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → padicValFuel p f1 n = padicValFuel p f2 n
  | 0, f2, n, h1, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; cases f2 <;> simp [padicValFuel]
  | f1 + 1, 0, n, _, h2 => by
    have hn0 : n = 0 := by omega
    subst hn0; simp [padicValFuel]
  | f1 + 1, f2 + 1, n, h1, h2 => by
    unfold padicValFuel
    split
    · rename_i h
      have hlt : n / p < n := Nat.div_lt_self h.1 (by omega)
      rw [padicValFuel_eq_of_ge p f1 f2 (n / p) (by omega) (by omega)]
    · rfl

theorem stripFactor_unfold (n p : Nat) :
    stripFactor n p = if n > 0 ∧ p ≥ 2 ∧ p ∣ n then stripFactor (n / p) p else n := by
  cases n with
  | zero => simp [stripFactor, stripFactorFuel]
  | succ m =>
    conv => lhs; unfold stripFactor stripFactorFuel
    split
    · rename_i h
      have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (by omega) (by omega)
      exact stripFactorFuel_eq_of_ge p m ((m + 1) / p) ((m + 1) / p) (by omega) (Nat.le_refl _)
    · rfl

theorem padicVal_unfold (n p : Nat) :
    padicVal n p = if n > 0 ∧ p ≥ 2 ∧ p ∣ n then 1 + padicVal (n / p) p else 0 := by
  cases n with
  | zero => simp [padicVal, padicValFuel]
  | succ m =>
    conv => lhs; unfold padicVal padicValFuel
    split
    · rename_i h
      have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (by omega) (by omega)
      show 1 + padicValFuel p m ((m + 1) / p) = 1 + padicValFuel p ((m + 1) / p) ((m + 1) / p)
      rw [padicValFuel_eq_of_ge p m ((m + 1) / p) ((m + 1) / p) (by omega) (Nat.le_refl _)]
    · rfl

theorem stripFactor_pos {n p : Nat} (hn : n > 0) : stripFactor n p > 0 := by
  rw [stripFactor_unfold]
  split
  · rename_i h
    have hdiv_pos : n / p > 0 := Nat.div_pos (Nat.le_of_dvd h.1 h.2.2) (by omega)
    have : n / p < n := Nat.div_lt_self h.1 (by omega)
    exact stripFactor_pos hdiv_pos
  · exact hn
termination_by n

theorem stripFactor_le (n p : Nat) : stripFactor n p ≤ n := by
  rw [stripFactor_unfold]
  split
  · rename_i h
    have hlt : n / p < n := Nat.div_lt_self h.1 (by omega)
    exact Nat.le_trans (stripFactor_le (n / p) p) (Nat.le_of_lt hlt)
  · exact Nat.le_refl n
termination_by n

theorem stripFactor_lt {n p : Nat} (hn : n > 0) (hp : p ≥ 2) (hdvd : p ∣ n) :
    stripFactor n p < n := by
  rw [stripFactor_unfold]
  have hc : n > 0 ∧ p ≥ 2 ∧ p ∣ n := ⟨hn, hp, hdvd⟩
  simp only [hc, and_self, ↓reduceIte]
  exact Nat.lt_of_le_of_lt (stripFactor_le (n / p) p) (Nat.div_lt_self hn (by omega))

theorem stripFactor_not_dvd {n p : Nat} (hn : n > 0) (hp : p ≥ 2) :
    ¬ (p ∣ stripFactor n p) := by
  rw [stripFactor_unfold]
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
  rw [stripFactor_unfold]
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
  rw [padicVal_unfold, stripFactor_unfold]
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
  rw [padicVal_unfold]
  split
  · rename_i h; exact absurd h.2.2 hnd
  · rfl

theorem padicVal_pos_of_dvd {n p : Nat} (hn : n > 0) (hp : p ≥ 2) (hd : p ∣ n) :
    padicVal n p ≥ 1 := by
  rw [padicVal_unfold]
  have hc : n > 0 ∧ p ≥ 2 ∧ p ∣ n := ⟨hn, hp, hd⟩
  simp only [hc, and_self, ↓reduceIte]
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

theorem padicVal_eq_of_dvd_not_succ {n p k : Nat} (hn : n > 0) (hp : IsPrime p)
    (h1 : p ^ k ∣ n) (h2 : ¬ (p ^ (k + 1) ∣ n)) : padicVal n p = k := by
  have hge := padicVal_ge_of_pow_dvd hn hp h1
  by_cases hgt : padicVal n p ≥ k + 1
  · exfalso
    have hsub : p ^ (k + 1) ∣ p ^ padicVal n p :=
      ⟨p ^ (padicVal n p - (k + 1)), by rw [← Nat.pow_add, Nat.add_sub_of_le hgt]⟩
    exact h2 (Nat.dvd_trans hsub (padicVal_pow_dvd hn hp.1))
  · omega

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
  rw [padicVal_unfold]
  split
  · rename_i h; have := Nat.le_of_dvd Nat.zero_lt_one h.2.2; omega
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
    rw [Nat.pow_succ, padicVal_mul (Nat.pow_pos ha) ha hp, padicVal_pow ha hp k, Nat.succ_mul]

/-- If `a, b > 0` satisfy `v_p(a) ≤ v_p(b)` for all primes `p`, then `a ∣ b`. -/
theorem nat_dvd_of_forall_padicVal_le : ∀ {a b : Nat}, a > 0 → b > 0 →
    (∀ p : Nat, IsPrime p → padicVal a p ≤ padicVal b p) → a ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hval
    by_cases ha2 : a ≥ 2
    · let p := minFac a
      have hp : IsPrime p := minFac_isPrime ha2
      have hpa : p ∣ a := minFac_dvd ha2
      have hvp_a : padicVal a p ≥ 1 := padicVal_pos_of_dvd ha hp.1 hpa
      have hvp_b : padicVal b p ≥ 1 := Nat.le_trans hvp_a (hval p hp)
      have hpb : p ∣ b := dvd_of_padicVal_pos hb hp.1 hvp_b
      have ha'_pos : a / p > 0 := Nat.div_pos (Nat.le_of_dvd ha hpa) (by have := hp.1; omega)
      have hb'_pos : b / p > 0 := Nat.div_pos (Nat.le_of_dvd hb hpb) (by have := hp.1; omega)
      have hlt : a / p < a := Nat.div_lt_self ha hp.1
      have hdiv : a / p ∣ b / p := by
        apply ih (a / p) hlt ha'_pos hb'_pos
        intro q hq
        rw [padicVal_div ha hpa hq, padicVal_div hb hpb hq]
        have hle := hval q hq
        omega
      rcases hdiv with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have haeq := Nat.mul_div_cancel' hpa
      have hbeq := Nat.mul_div_cancel' hpb
      calc b = p * (b / p) := hbeq.symm
        _ = p * ((a / p) * k) := by rw [hk]
        _ = (p * (a / p)) * k := (Nat.mul_assoc _ _ _).symm
        _ = a * k := by rw [haeq]
    · have ha1 : a = 1 := by omega
      rw [ha1]; exact Nat.one_dvd b

theorem stripFactor_prime_dvd_iff {n p q : Nat} (_hn : n > 0) (hp : IsPrime p) (hq : IsPrime q) (hne : q ≠ p) :
    q ∣ stripFactor n p ↔ q ∣ n := by
  rw [stripFactor_unfold]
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

/-- Duplicate-free list of distinct prime divisors of `n` (fuel-structural so `radGt3`, `sDiv`
    reduce directly in pure-kernel `decide`). -/
def primeDivisorsFuel : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n ≥ 2 then
      let p := minFac n
      p :: primeDivisorsFuel fuel (stripFactor n p)
    else []

def primeDivisors (n : Nat) : List Nat := primeDivisorsFuel n n

theorem primeDivisorsFuel_eq_of_ge :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → primeDivisorsFuel f1 n = primeDivisorsFuel f2 n
  | 0, f2, n, h1, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; cases f2 <;> simp [primeDivisorsFuel]
  | f1 + 1, 0, n, _, h2 => by
    have hn0 : n = 0 := by omega
    subst hn0; simp [primeDivisorsFuel]
  | f1 + 1, f2 + 1, n, h1, h2 => by
    unfold primeDivisorsFuel
    split
    · rename_i h2n
      dsimp only
      let p := minFac n
      have hlt : stripFactor n p < n := stripFactor_lt (by omega) (minFac_isPrime h2n).1 (minFac_dvd h2n)
      congr 1
      exact primeDivisorsFuel_eq_of_ge f1 f2 (stripFactor n p) (by omega) (by omega)
    · rfl

theorem primeDivisors_unfold (n : Nat) :
    primeDivisors n = if n ≥ 2 then minFac n :: primeDivisors (stripFactor n (minFac n)) else [] := by
  cases n with
  | zero => simp [primeDivisors, primeDivisorsFuel]
  | succ m =>
    conv => lhs; unfold primeDivisors primeDivisorsFuel
    split
    · rename_i h2
      dsimp only
      have hlt : stripFactor (m + 1) (minFac (m + 1)) < m + 1 :=
        stripFactor_lt (by omega) (minFac_isPrime h2).1 (minFac_dvd h2)
      congr 1
      exact primeDivisorsFuel_eq_of_ge m (stripFactor (m + 1) (minFac (m + 1)))
          (stripFactor (m + 1) (minFac (m + 1))) (by omega) (Nat.le_refl _)
    · rfl

theorem primeDivisors_one : primeDivisors 1 = [] := by decide

theorem mem_primeDivisors_iff {n q : Nat} (hn : n > 0) :
    q ∈ primeDivisors n ↔ IsPrime q ∧ q ∣ n := by
  rw [primeDivisors_unfold]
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
  rw [primeDivisors_unfold]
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

theorem dvd_mem_primeSupport {n m p : Nat} (hn : n > 0) (hm : m ∣ n) (hp : IsPrime p) (hpm : p ∣ m) :
    p ∈ primeSupport n :=
  (mem_primeDivisors_iff (by omega)).mpr ⟨hp, Nat.dvd_trans hpm (Nat.dvd_trans hm ⟨6, by omega⟩)⟩

/-- Product of a `List Nat`. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Sum of a `List Nat`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listProd_pos : ∀ L : List Nat, (∀ x ∈ L, x > 0) → listProd L > 0
  | [], _ => Nat.zero_lt_one
  | x :: xs, hall =>
    Nat.mul_pos (hall x (List.Mem.head _))
      (listProd_pos xs (fun y hy => hall y (List.Mem.tail _ hy)))

theorem listProd_dvd_of_nodup_primes {n : Nat} : ∀ L : List Nat,
    L.Nodup → (∀ q ∈ L, IsPrime q ∧ q ∣ n) → listProd L ∣ n
  | [], _, _ => Nat.one_dvd n
  | q :: qs, hnd, hall => by
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_qs⟩
    have ⟨hq, hqn⟩ := hall q (List.Mem.head _)
    have hqs_dvd : listProd qs ∣ n :=
      listProd_dvd_of_nodup_primes qs hnd_qs (fun r hr => hall r (List.Mem.tail _ hr))
    have hcop : Nat.gcd q (listProd qs) = 1 := by
      have aux : ∀ M : List Nat, (∀ r ∈ M, IsPrime r ∧ r ≠ q) → Nat.gcd q (listProd M) = 1 := by
        intro M
        induction M with
        | nil => intro _; simp [listProd]
        | cons r rs ih =>
          intro hM
          have ⟨hr, hne⟩ := hM r (List.Mem.head _)
          exact nat_coprime_mul_right (hq.coprime_of_ne hr hne.symm)
            (ih (fun y hy => hM y (List.Mem.tail _ hy)))
      exact aux qs (fun r hr => ⟨(hall r (List.Mem.tail _ hr)).1, fun heq => hnotmem (heq ▸ hr)⟩)
    rcases hqn with ⟨k, hk⟩
    have hqs_k : listProd qs ∣ k := by
      have h1 : listProd qs ∣ q * k := by rw [← hk]; exact hqs_dvd
      rw [Nat.gcd_comm] at hcop
      exact nat_dvd_of_dvd_mul_left hcop h1
    rcases hqs_k with ⟨m, hm⟩
    exact ⟨m, by show n = q * listProd qs * m; rw [hk, hm, Nat.mul_assoc]⟩

theorem prime_dvd_listProd_iff {p : Nat} (hp : IsPrime p) :
    ∀ L : List Nat, (∀ q ∈ L, IsPrime q) → (p ∣ listProd L ↔ p ∈ L)
  | [], _ => by
    simp only [listProd, List.not_mem_nil, iff_false]
    intro h; have := Nat.le_of_dvd Nat.zero_lt_one h; have := hp.1; omega
  | q :: qs, hall => by
    have hq := hall q (List.Mem.head _)
    simp only [listProd, List.mem_cons]
    constructor
    · intro hd
      rcases hp.dvd_mul hd with h1 | h2
      · rcases hq.2 p h1 with h | h
        · have := hp.1; omega
        · left; exact h
      · right; exact (prime_dvd_listProd_iff hp qs (fun r hr => hall r (List.Mem.tail _ hr))).mp h2
    · intro h
      rcases h with rfl | hmem
      · exact Nat.dvd_mul_right p _
      · exact nat_dvd_mul_right_of_dvd
          ((prime_dvd_listProd_iff hp qs (fun r hr => hall r (List.Mem.tail _ hr))).mpr hmem)

/-- Full radical `rad(n) := ∏_{q ∣ n} q`. -/
def rad (n : Nat) : Nat := listProd (primeDivisors n)

/-- Good radical `rad_{>3}(n) := ∏_{q ≥ 5, q ∣ n} q`. -/
def radGt3 (n : Nat) : Nat :=
  listProd ((primeDivisors n).filter (fun q => decide (q ≥ 5)))

/-- Exact dynamical old-part divisor sum `s_div(d, n) := ∑_{q ∣ n prime, n/q ≥ 2} d^(n/q - 1)`. -/
def sDiv (d n : Nat) : Nat :=
  listSum (((primeDivisors n).filter (fun q => decide (n / q ≥ 2))).map (fun q => d ^ (n / q - 1)))

theorem rad_pos {n : Nat} (hn : n > 0) : rad n > 0 := by
  apply listProd_pos
  intro q hq
  have hp := ((mem_primeDivisors_iff hn).mp hq).1
  have := hp.1; omega

theorem radGt3_pos {n : Nat} (hn : n > 0) : radGt3 n > 0 := by
  apply listProd_pos
  intro q hq
  have hp := ((mem_primeDivisors_iff hn).mp (List.mem_filter.mp hq).1).1
  have := hp.1; omega

theorem radGt3_dvd {n : Nat} (hn : n > 0) : radGt3 n ∣ n := by
  apply listProd_dvd_of_nodup_primes
  · exact (primeDivisors_nodup hn).filter _
  · intro q hq
    exact (mem_primeDivisors_iff hn).mp (List.mem_filter.mp hq).1

theorem radGt3_le {n : Nat} (hn : n > 0) : radGt3 n ≤ n :=
  Nat.le_of_dvd hn (radGt3_dvd hn)

theorem prime_dvd_radGt3_iff {n p : Nat} (hn : n > 0) (hp : IsPrime p) :
    p ∣ radGt3 n ↔ p ≥ 5 ∧ p ∣ n := by
  unfold radGt3
  rw [prime_dvd_listProd_iff hp]
  · simp only [List.mem_filter, decide_eq_true_eq, mem_primeDivisors_iff hn]
    exact ⟨fun ⟨⟨_, hdn⟩, h5⟩ => ⟨h5, hdn⟩, fun ⟨h5, hdn⟩ => ⟨⟨hp, hdn⟩, h5⟩⟩
  · intro q hq
    exact ((mem_primeDivisors_iff hn).mp (List.mem_filter.mp hq).1).1

theorem radGt3_dvd_radGt3_of_prime_imp {a b : Nat} (ha : a > 0) (hb : b > 0)
    (himp : ∀ p : Nat, IsPrime p → p ≥ 5 → p ∣ a → p ∣ b) :
    radGt3 a ∣ radGt3 b := by
  apply listProd_dvd_of_nodup_primes
  · exact (primeDivisors_nodup ha).filter _
  · intro q hq
    have h1 := List.mem_filter.mp hq
    have ⟨hqP, hqa⟩ := (mem_primeDivisors_iff ha).mp h1.1
    have hq5 : q ≥ 5 := of_decide_eq_true h1.2
    exact ⟨hqP, (prime_dvd_radGt3_iff hb hqP).mpr ⟨hq5, himp q hqP hq5 hqa⟩⟩

theorem radGt3_dvd_mul_left {a b : Nat} (ha : a > 0) (hb : b > 0) :
    radGt3 a ∣ radGt3 (a * b) :=
  radGt3_dvd_radGt3_of_prime_imp ha (Nat.mul_pos ha hb) (fun _ _ _ h => nat_dvd_mul_left_of_dvd h)

theorem radGt3_dvd_mul_right {a b : Nat} (ha : a > 0) (hb : b > 0) :
    radGt3 b ∣ radGt3 (a * b) :=
  radGt3_dvd_radGt3_of_prime_imp hb (Nat.mul_pos ha hb) (fun _ _ _ h => nat_dvd_mul_right_of_dvd h)

theorem radGt3_mul_le {a b : Nat} (ha : a > 0) (hb : b > 0) :
    radGt3 (a * b) ≤ radGt3 a * radGt3 b := by
  have hd : radGt3 (a * b) ∣ radGt3 a * radGt3 b := by
    apply listProd_dvd_of_nodup_primes
    · exact (primeDivisors_nodup (Nat.mul_pos ha hb)).filter _
    · intro q hq
      have h1 := List.mem_filter.mp hq
      have ⟨hqP, hqab⟩ := (mem_primeDivisors_iff (Nat.mul_pos ha hb)).mp h1.1
      have hq5 : q ≥ 5 := of_decide_eq_true h1.2
      refine ⟨hqP, ?_⟩
      rcases hqP.dvd_mul hqab with hqa | hqb
      · exact nat_dvd_mul_left_of_dvd ((prime_dvd_radGt3_iff ha hqP).mpr ⟨hq5, hqa⟩)
      · exact nat_dvd_mul_right_of_dvd ((prime_dvd_radGt3_iff hb hqP).mpr ⟨hq5, hqb⟩)
  exact Nat.le_of_dvd (Nat.mul_pos (radGt3_pos ha) (radGt3_pos hb)) hd

theorem radGt3_one : radGt3 1 = 1 := by decide
theorem radGt3_two : radGt3 2 = 1 := by decide
theorem radGt3_three : radGt3 3 = 1 := by decide

theorem sDiv_of_prime {d p : Nat} (hp : IsPrime p) : sDiv d p = 0 := by
  unfold sDiv
  have hpd : primeDivisors p = [p] := by
    have hnd := primeDivisors_nodup (by have := hp.1; omega : p > 0)
    have hmem : ∀ q, q ∈ primeDivisors p ↔ q = p := by
      intro q
      rw [mem_primeDivisors_iff (by have := hp.1; omega)]
      constructor
      · intro ⟨hq, hqp⟩
        rcases hp.2 q hqp with h1 | h2
        · have := hq.1; omega
        · exact h2
      · rintro rfl; exact ⟨hp, Nat.dvd_refl q⟩
    cases hL : primeDivisors p with
    | nil =>
      have := (hmem p).mpr rfl
      rw [hL] at this; cases this
    | cons x xs =>
      have hx : x = p := (hmem x).mp (by rw [hL]; exact List.Mem.head _)
      cases xs with
      | nil => simp [hx]
      | cons y ys =>
        have hy : y = p := (hmem y).mp (by rw [hL]; exact List.Mem.tail _ (List.Mem.head _))
        rw [hx, hy] at hL
        rw [hL] at hnd
        exact absurd (List.Mem.head _) (List.nodup_cons.mp hnd).1
  rw [hpd]
  have hdiv1 : p / p = 1 := Nat.div_self (by have := hp.1; omega)
  simp [hdiv1, listSum]

-- ============================================================================
-- PART 5: AXIOM-FREE `RealLogField` INTERFACE & BRIDGE LEMMAS
-- ============================================================================

/-- Axiom-free typeclass capturing the standard ordered-field + `sqrt`/`log`/`exp`/`natFloor`
    properties of `ℝ` compatible with our kernel-certified `Q` enclosures. -/
class RealLogField (R : Type) extends Zero R, One R, Add R, Sub R, Neg R, Mul R, Div R, LE R, LT R where
  inv : R → R
  ofQ : Q → R
  sqrt : R → R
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
  sqrt_nonneg : ∀ {x : R}, (0 : R) ≤ x → (0 : R) ≤ sqrt x
  sqrt_sq : ∀ {x : R}, (0 : R) ≤ x → sqrt x * sqrt x = x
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

/-- Finite product `∏_{x ∈ L} f x` in `R`. -/
def prodMapR {α : Type} (f : α → R) : List α → R
  | [] => 1
  | x :: xs => f x * prodMapR f xs

/-- Standard logarithmic Weil height `h(a/b) = log max(|a|, b)` of a reduced rational `a/b`. -/
def weilHeight (a : Int) (b : Nat) : R :=
  RealLogField.log (ofNatR (max a.natAbs b))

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

theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := fun heq => by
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

theorem neg_mul_neg' (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem neg_add' (u v : R) : -(u + v) = -u + -v := by
  have h : (u + v) + (-u + -v) = 0 := by
    have e : (u + v) + (-u + -v) = (u + -u) + (v + -v) := by ac_rfl
    rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add]
  have h2 := congrArg (-(u + v) + ·) h
  rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h2
  exact h2.symm

theorem neg_sub' (a b : R) : -(a - b) = b - a := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg', RealLogField.add_comm]

theorem mul_sub' (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']

theorem sub_mul' (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, right_distrib', neg_mul']

theorem sq_nonneg' (a : R) : (0 : R) ≤ a * a := by
  rcases RealLogField.le_total 0 a with ha | ha
  · exact RealLogField.mul_nonneg ha ha
  · have hneg : (0 : R) ≤ -a := by
      have h1 := RealLogField.add_le_add_left ha (-a)
      rwa [neg_add_cancel', add_zero'] at h1
    rw [← neg_mul_neg' a a]
    exact RealLogField.mul_nonneg hneg hneg

theorem sq_pos_of_ne_zero {a : R} (ha : a ≠ 0) : (0 : R) < a * a := by
  rcases RealLogField.le_total 0 a with hge | hle
  · have hpos : (0 : R) < a := by
      rw [RealLogField.lt_iff_le_not_le]
      exact ⟨hge, fun hle0 => ha (RealLogField.le_antisymm hle0 hge)⟩
    exact RealLogField.mul_pos hpos hpos
  · have hlt : a < 0 := by
      rw [RealLogField.lt_iff_le_not_le]
      exact ⟨hle, fun hge0 => ha (RealLogField.le_antisymm hle hge0)⟩
    have hneg : (0 : R) < -a := by
      rw [RealLogField.lt_iff_le_not_le] at hlt ⊢
      constructor
      · have h1 := RealLogField.add_le_add_left hlt.1 (-a)
        rwa [neg_add_cancel', add_zero'] at h1
      · intro hle0
        have h1 := RealLogField.add_le_add_left hle0 a
        rw [RealLogField.add_neg_cancel, add_zero'] at h1
        exact hlt.2 h1
    rw [← neg_mul_neg' a a]
    exact RealLogField.mul_pos hneg hneg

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

theorem mul_le_mul_nonneg' {a b c d : R} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  RealLogField.le_trans (mul_le_mul_of_nonneg_right' hc hab)
    (mul_le_mul_of_nonneg_left' (RealLogField.le_trans ha hab) hcd)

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

theorem div_nonneg' {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [RealLogField.div_eq_mul_inv]; exact RealLogField.mul_nonneg ha (le_of_lt' (inv_pos' hb))

theorem div_le_div_of_pos_right {a b c : R} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc)) hab

theorem div_lt_div_of_pos_right {a b c : R} (hc : 0 < c) (hab : a < b) : a / c < b / c := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right' (inv_pos' hc) hab

theorem div_mul_cancel' {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, inv_mul_cancel' hb, mul_one']

theorem mul_div_cancel' {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, RealLogField.mul_inv_cancel b hb, mul_one']

theorem div_self' {a : R} (ha : a ≠ 0) : a / a = 1 := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel a ha]

theorem div_add_div_same (a b c : R) : a / c + b / c = (a + b) / c := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
      ← right_distrib']

theorem le_div_of_mul_le' {a b c : R} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 := div_le_div_of_pos_right hc h
  rwa [mul_div_cancel' (ne_of_gt hc)] at h1

theorem div_le_of_le_mul' {a b c : R} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 := div_le_div_of_pos_right hc h
  rwa [mul_div_cancel' (ne_of_gt hc)] at h1

theorem lt_div_of_mul_lt' {a b c : R} (hc : 0 < c) (h : a * c < b) : a < b / c := by
  have h1 := div_lt_div_of_pos_right hc h
  rwa [mul_div_cancel' (ne_of_gt hc)] at h1

theorem div_lt_of_lt_mul' {a b c : R} (hc : 0 < c) (h : a < b * c) : a / c < b := by
  have h1 := div_lt_div_of_pos_right hc h
  rwa [mul_div_cancel' (ne_of_gt hc)] at h1

theorem cancel_pos_left {c a b : R} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' hc)) h
  rwa [← RealLogField.mul_assoc, ← RealLogField.mul_assoc,
       inv_mul_cancel' (ne_of_gt hc), RealLogField.one_mul, RealLogField.one_mul] at h1

theorem inv_le_inv_of_pos {a b : R} (ha : 0 < a) (hab : a ≤ b) :
    RealLogField.inv b ≤ RealLogField.inv a := by
  have hb : 0 < b := lt_of_lt_of_le' ha hab
  have h1 : b * RealLogField.inv b = 1 := RealLogField.mul_inv_cancel b (ne_of_gt hb)
  have h2 : a * RealLogField.inv b ≤ b * RealLogField.inv b :=
    mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hb)) hab
  rw [h1] at h2
  have h3 := mul_le_mul_of_nonneg_left' (le_of_lt' (inv_pos' ha)) h2
  rwa [← RealLogField.mul_assoc, inv_mul_cancel' (ne_of_gt ha), RealLogField.one_mul, mul_one'] at h3

theorem inv_lt_inv_of_pos {a b : R} (ha : 0 < a) (hab : a < b) :
    RealLogField.inv b < RealLogField.inv a := by
  have hb : 0 < b := lt_trans' ha hab
  have h1 : b * RealLogField.inv b = 1 := RealLogField.mul_inv_cancel b (ne_of_gt hb)
  have h2 : a * RealLogField.inv b < b * RealLogField.inv b :=
    mul_lt_mul_of_pos_right' (inv_pos' hb) hab
  rw [h1] at h2
  have h3 := mul_lt_mul_of_pos_left' (inv_pos' ha) h2
  rwa [← RealLogField.mul_assoc, inv_mul_cancel' (ne_of_gt ha), RealLogField.one_mul, mul_one'] at h3

theorem div_le_div_of_nonneg_left {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left' ha (inv_le_inv_of_pos hb hbc)

theorem ofQ_lt_iff {a b : Q} : RealLogField.ofQ (R := R) a < RealLogField.ofQ b ↔ a < b := by
  rw [RealLogField.lt_iff_le_not_le, RealLogField.ofQ_le_iff, RealLogField.ofQ_le_iff]
  change (a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∧ ¬ b.num * (a.den : Int) ≤ a.num * (b.den : Int)) ↔
         a.num * (b.den : Int) < b.num * (a.den : Int)
  omega

theorem ofQ_eq_of_cross {a b : Q} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) :
    RealLogField.ofQ (R := R) a = RealLogField.ofQ b :=
  RealLogField.le_antisymm
    (RealLogField.ofQ_le_iff.mpr (by show a.num * (b.den : Int) ≤ b.num * (a.den : Int); omega))
    (RealLogField.ofQ_le_iff.mpr (by show b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega))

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

theorem ofIntR_zero : ofIntR (R := R) 0 = 0 := RealLogField.ofQ_zero
theorem ofIntR_one : ofIntR (R := R) 1 = 1 := RealLogField.ofQ_one

theorem ofIntR_add (a b : Int) : ofIntR (R := R) (a + b) = ofIntR a + ofIntR b := by
  have hq : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b := by
    show ⟨a + b, 1, Nat.zero_lt_one⟩ = Q.mk' (a * (1 : Nat) + b * (1 : Nat)) (1 * 1) (Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one)
    unfold Q.mk'; simp
  rw [ofIntR, hq, RealLogField.ofQ_add]; rfl

theorem ofIntR_mul (a b : Int) : ofIntR (R := R) (a * b) = ofIntR a * ofIntR b := by
  have hq : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
    show ⟨a * b, 1, Nat.zero_lt_one⟩ = Q.mk' (a * b) (1 * 1) (Nat.mul_pos Nat.zero_lt_one Nat.zero_lt_one)
    unfold Q.mk'; simp
  rw [ofIntR, hq, RealLogField.ofQ_mul]; rfl

theorem ofIntR_neg (a : Int) : ofIntR (R := R) (-a) = -(ofIntR a) := by
  have hq : Q.ofInt (-a) = -(Q.ofInt a) := rfl
  rw [ofIntR, hq, RealLogField.ofQ_neg]; rfl

theorem ofIntR_sub (a b : Int) : ofIntR (R := R) (a - b) = ofIntR a - ofIntR b := by
  rw [Int.sub_eq_add_neg, ofIntR_add, ofIntR_neg, RealLogField.sub_eq_add_neg]

theorem ofIntR_natCast (n : Nat) : ofIntR (R := R) (n : Int) = ofNatR n := rfl

theorem ofIntR_pow (a : Int) : ∀ k : Nat, ofIntR (R := R) (a ^ k) = powR (ofIntR a) k
  | 0 => by simp [powR, ofIntR_one]
  | k + 1 => by rw [Int.pow_succ, ofIntR_mul, ofIntR_pow a k]; rfl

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

theorem ofQ_frac_nat_eq_div (n d : Nat) (hd : d > 0) :
    RealLogField.ofQ (R := R) (Q.frac (n : Int) d hd) = ofNatR n / ofNatR d := by
  have hd_pos : (0 : R) < ofNatR d := ofNatR_pos hd
  have hmul : RealLogField.ofQ (R := R) (Q.frac (n : Int) d hd) * ofNatR d = ofNatR n := by
    show RealLogField.ofQ (Q.frac (n : Int) d hd) * RealLogField.ofQ (Q.ofNat d) = RealLogField.ofQ (Q.ofNat n)
    rw [← RealLogField.ofQ_mul]
    apply ofQ_eq_of_cross
    let q := Q.frac (n : Int) d hd
    have hq_spec : q.num * (d : Int) = (n : Int) * (q.den : Int) := Q.mk'_spec (n : Int) d hd
    have hden1_pos : q.den * 1 > 0 := Nat.mul_pos q.hden Nat.zero_lt_one
    have hmul_spec := Q.mk'_spec (q.num * (d : Int)) (q.den * 1) hden1_pos
    have hq_den : (q.den : Int) > 0 := Q.den_pos_int q
    show (Q.mk' (q.num * (d : Int)) (q.den * 1) hden1_pos).num * (1 : Int) =
         (n : Int) * ((Q.mk' (q.num * (d : Int)) (q.den * 1) hden1_pos).den : Int)
    have h1 : (Q.mk' (q.num * (d : Int)) (q.den * 1) hden1_pos).num * (q.den : Int) =
              ((n : Int) * ((Q.mk' (q.num * (d : Int)) (q.den * 1) hden1_pos).den : Int)) * (q.den : Int) := by
      have hden1 : ((q.den * 1 : Nat) : Int) = (q.den : Int) := by simp
      rw [hden1, hq_spec] at hmul_spec
      grind
    have h2 := Int.eq_of_mul_eq_mul_right (by omega : (q.den : Int) ≠ 0) h1
    omega
  have hdiv := congrArg (fun t => t / ofNatR (R := R) d) hmul
  rwa [mul_div_cancel' (ne_of_gt hd_pos)] at hdiv

theorem powR_pos {x : R} (hx : 0 < x) : ∀ n : Nat, 0 < powR x n
  | 0 => RealLogField.zero_lt_one
  | n + 1 => RealLogField.mul_pos (powR_pos hx n) hx

theorem powR_nonneg {x : R} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ powR x n
  | 0 => le_of_lt' RealLogField.zero_lt_one
  | n + 1 => RealLogField.mul_nonneg (powR_nonneg hx n) hx

theorem powR_mul (x y : R) : ∀ n : Nat, powR (x * y) n = powR x n * powR y n
  | 0 => by simp [powR, mul_one']
  | n + 1 => by simp only [powR, powR_mul x y n]; ac_rfl

theorem powR_add (x : R) (m : Nat) : ∀ n : Nat, powR x (m + n) = powR x m * powR x n
  | 0 => by simp [powR, mul_one']
  | n + 1 => by
    rw [Nat.add_succ, powR, powR_add x m n, powR, RealLogField.mul_assoc]

theorem powR_ne_zero {y : R} (hy : y ≠ 0) : ∀ n : Nat, powR y n ≠ 0
  | 0 => ne_of_gt RealLogField.zero_lt_one
  | k + 1 => fun h0 => by
      have h1 := congrArg (fun t => t * RealLogField.inv y) h0
      rw [powR, RealLogField.mul_assoc, RealLogField.mul_inv_cancel y hy, mul_one', zero_mul'] at h1
      exact powR_ne_zero hy k h1

theorem powR_div (x y : R) (hy : y ≠ 0) : ∀ n : Nat, powR (x / y) n = powR x n / powR y n
  | 0 => by simp [powR, div_self' (ne_of_gt (RealLogField.zero_lt_one (R := R)))]
  | n + 1 => by
    have hyn : powR y n ≠ 0 := powR_ne_zero hy n
    have hyn1 : powR y (n + 1) ≠ 0 := powR_ne_zero hy (n + 1)
    rw [powR, powR_div x y hy n]
    have hmul : (powR x n / powR y n * (x / y)) * powR y (n + 1) = powR x (n + 1) := by
      rw [powR, powR]
      have e : (powR x n / powR y n * (x / y)) * (powR y n * y) =
               ((powR x n / powR y n) * powR y n) * ((x / y) * y) := by ac_rfl
      rw [e, div_mul_cancel' hyn, div_mul_cancel' hy]
    have hd := congrArg (fun t => t / powR y (n + 1)) hmul
    rwa [mul_div_cancel' hyn1] at hd

-- ============================================================================
-- PART 6: DERIVED `sqrt`, `log`, `exp`, AND `rpow` LEMMAS
-- ============================================================================

theorem sq_le_sq_iff {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * a ≤ b * b ↔ a ≤ b := by
  constructor
  · intro h
    rcases RealLogField.le_total a b with hle | hge
    · exact hle
    · by_cases heq : a = b
      · rw [heq]; exact RealLogField.le_refl b
      · exfalso
        have hba : b < a := by
          rw [RealLogField.lt_iff_le_not_le]
          exact ⟨hge, fun hab => heq (RealLogField.le_antisymm hab hge)⟩
        have hsum_pos : 0 < a + b := lt_of_le_of_lt' hb (by
          have h1 := add_lt_add_right' hba b
          have h2 : 0 + b ≤ b + b := add_le_add_right' hb b
          rw [RealLogField.zero_add] at h2
          exact lt_of_le_of_lt' h2 h1)
        have hdiff_pos : 0 < a - b := sub_pos_of_lt hba
        have hprod : 0 < (a - b) * (a + b) := RealLogField.mul_pos hdiff_pos hsum_pos
        have hid : (a - b) * (a + b) = a * a - b * b := by
          rw [sub_mul', RealLogField.left_distrib, RealLogField.left_distrib, RealLogField.mul_comm b a,
              RealLogField.sub_eq_add_neg, neg_add']
          have e : (a * a + a * b) + (-(a * b) + -(b * b)) = (a * a + -(b * b)) + (a * b + -(a * b)) := by ac_rfl
          rw [e, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg]
        rw [hid] at hprod
        exact not_le_of_lt (lt_of_sub_pos hprod) h
  · intro hab
    exact mul_le_mul_nonneg' ha ha hab hab

theorem sqrt_mono {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) :
    RealLogField.sqrt x ≤ RealLogField.sqrt y := by
  have hy : 0 ≤ y := RealLogField.le_trans hx hxy
  rw [← sq_le_sq_iff (RealLogField.sqrt_nonneg hx) (RealLogField.sqrt_nonneg hy),
      RealLogField.sqrt_sq hx, RealLogField.sqrt_sq hy]
  exact hxy

theorem le_sqrt_of_sq_le {a x : R} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : a * a ≤ x) :
    a ≤ RealLogField.sqrt x := by
  rw [← sq_le_sq_iff ha (RealLogField.sqrt_nonneg hx), RealLogField.sqrt_sq hx]
  exact h

theorem sqrt_le_of_le_sq {x b : R} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ≤ b * b) :
    RealLogField.sqrt x ≤ b := by
  rw [← sq_le_sq_iff (RealLogField.sqrt_nonneg hx) hb, RealLogField.sqrt_sq hx]
  exact h

theorem sqrt_pos {x : R} (hx : 0 < x) : 0 < RealLogField.sqrt x := by
  have hnn := RealLogField.sqrt_nonneg (le_of_lt' hx)
  rw [RealLogField.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have h0 : RealLogField.sqrt x = 0 := RealLogField.le_antisymm hle hnn
  have hsq := RealLogField.sqrt_sq (le_of_lt' hx)
  rw [h0, mul_zero'] at hsq
  exact ne_of_gt hx hsq.symm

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

theorem log_mul_nat {a b : Nat} (ha : a > 0) (hb : b > 0) :
    RealLogField.log (ofNatR (R := R) (a * b)) =
    RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b) := by
  rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos ha) (ofNatR_pos hb)]

theorem log_le_of_nat_le {a b : Nat} (ha : a > 0) (hle : a ≤ b) :
    RealLogField.log (ofNatR (R := R) a) ≤ RealLogField.log (ofNatR b) :=
  RealLogField.log_mono (ofNatR_pos ha) (ofNatR_le hle)

theorem log_le_of_dvd {a b : Nat} (ha : a > 0) (hb : b > 0) (hdvd : a ∣ b) :
    RealLogField.log (ofNatR (R := R) a) ≤ RealLogField.log (ofNatR b) :=
  log_le_of_nat_le ha (Nat.le_of_dvd hb hdvd)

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

theorem log_one_add_le {u : R} (hu : 0 < u) : RealLogField.log (1 + u) ≤ u := by
  have h1u : 0 < 1 + u := by
    have h := add_lt_add_left' hu (1 : R)
    rw [add_zero'] at h
    exact lt_trans' RealLogField.zero_lt_one h
  have h := RealLogField.one_add_le_exp (RealLogField.log (1 + u))
  rw [RealLogField.exp_log h1u] at h
  have h2 := RealLogField.add_le_add_left h (-1 : R)
  rw [← RealLogField.add_assoc, ← RealLogField.add_assoc, neg_add_cancel',
      RealLogField.zero_add, RealLogField.zero_add] at h2
  exact h2

/-- Elementary `1 + x ≤ exp x` bound: for `0 < a ≤ b`, `log b ≤ log a + (b - a) / a`. -/
theorem log_le_log_add_sub_div {a b : R} (ha : 0 < a) (hab : a ≤ b) :
    RealLogField.log b ≤ RealLogField.log a + (b - a) / a := by
  have hb : 0 < b := lt_of_lt_of_le' ha hab
  have heq : b / a = 1 + (b - a) / a := by
    have h1 : (1 + (b - a) / a) * a = b := by
      rw [right_distrib', RealLogField.one_mul, div_mul_cancel' (ne_of_gt ha),
          RealLogField.add_comm, sub_add_cancel']
    have h2 := congrArg (fun t => t / a) h1
    rw [mul_div_cancel' (ne_of_gt ha)] at h2
    exact h2.symm
  have hle : b / a ≤ RealLogField.exp ((b - a) / a) := by
    rw [heq]; exact RealLogField.one_add_le_exp _
  have hlog := RealLogField.log_mono (div_pos' hb ha) hle
  rw [log_div hb ha, RealLogField.log_exp] at hlog
  have h3 := add_le_add_right' hlog (RealLogField.log a)
  rw [sub_add_cancel', RealLogField.add_comm] at h3
  exact h3

-- ============================================================================
-- PART 7: FINITE SUMS, FINITE PRODUCTS, & `log n = ∑_p v_p(n) log p`
-- ============================================================================

theorem sumMapR_add {α : Type} (f g : α → R) : ∀ L : List α,
    sumMapR (fun x => f x + g x) L = sumMapR f L + sumMapR g L
  | [] => by simp [sumMapR, add_zero']
  | x :: xs => by simp only [sumMapR, sumMapR_add f g xs]; ac_rfl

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
  | x :: xs => by simp only [sumMapR, sumMapR_mul_left c f xs, RealLogField.left_distrib]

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

theorem sumMapR_nonneg {α : Type} (f : α → R) (L : List α) (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ sumMapR f L := by
  have h0 : sumMapR (fun _ => (0 : R)) L = 0 := sumMapR_zero _ L (fun _ _ => rfl)
  rw [← h0]
  exact sumMapR_le_sumMapR L h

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

theorem sumMapR_filter {α : Type} (p : α → Bool) (f : α → R) : ∀ L : List α,
    sumMapR f (L.filter p) = sumMapR (fun x => if p x then f x else 0) L
  | [] => rfl
  | x :: xs => by
    simp only [List.filter, sumMapR]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, RealLogField.zero_add]
      exact sumMapR_filter p f xs
    · simp only [↓reduceIte, sumMapR]
      rw [sumMapR_filter p f xs]

theorem sumMapR_erase_add {α : Type} [DecidableEq α] (f : α → R) (a : α) :
    ∀ L : List α, a ∈ L → sumMapR f L = f a + sumMapR f (L.erase a)
  | [], h => by cases h
  | x :: xs, h => by
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, sumMapR]
    · have ha_xs : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | htail
        · exact absurd rfl hxa
        · exact htail
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, sumMapR]
      rw [sumMapR_erase_add f a xs ha_xs]
      ac_rfl

theorem sumMapR_eq_of_nodup_equiv {α : Type} [DecidableEq α] (f : α → R) :
    ∀ (L1 L2 : List α), L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      sumMapR f L1 = sumMapR f L2
  | [], L2, _, _, heq => by
    cases L2 with
    | nil => rfl
    | cons y ys => have := (heq y).mpr (List.Mem.head _); cases this
  | x :: xs, L2, hnd1, hnd2, heq => by
    rcases List.nodup_cons.mp hnd1 with ⟨hnotmem, hnd_xs⟩
    have hx2 : x ∈ L2 := (heq x).mp (List.Mem.head _)
    rw [sumMapR_erase_add f x L2 hx2]
    simp only [sumMapR]
    congr 1
    apply sumMapR_eq_of_nodup_equiv f xs (L2.erase x) hnd_xs (hnd2.erase x)
    intro y
    constructor
    · intro hy
      have hyx : y ≠ x := fun h => hnotmem (h ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr ((heq y).mp (List.Mem.tail _ hy))
    · intro hy
      have hyx : y ≠ x := fun h => by rw [h] at hy; exact List.Nodup.not_mem_erase hnd2 hy
      have hy2 : y ∈ L2 := List.mem_of_mem_erase hy
      rcases List.mem_cons.mp ((heq y).mpr hy2) with rfl | htail
      · exact absurd rfl hyx
      · exact htail

theorem log_listProd : ∀ L : List Nat, (∀ x ∈ L, x > 0) →
    RealLogField.log (ofNatR (R := R) (listProd L)) =
    sumMapR (fun x => RealLogField.log (ofNatR x)) L
  | [], _ => by simp [listProd, sumMapR, ofNatR_one, RealLogField.log_one]
  | x :: xs, hall => by
    simp only [listProd, sumMapR]
    have hx : x > 0 := hall x (List.Mem.head _)
    have hxs : listProd xs > 0 := listProd_pos xs (fun y hy => hall y (List.Mem.tail _ hy))
    rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos hx) (ofNatR_pos hxs),
        log_listProd xs (fun y hy => hall y (List.Mem.tail _ hy))]

theorem ofNatR_listSum : ∀ L : List Nat,
    ofNatR (R := R) (listSum L) = sumMapR (fun x => ofNatR x) L
  | [] => ofNatR_zero
  | x :: xs => by simp only [listSum, sumMapR, ofNatR_add, ofNatR_listSum xs]

theorem sumMapR_map {α β : Type} (g : α → β) (f : β → R) : ∀ L : List α,
    sumMapR f (L.map g) = sumMapR (fun x => f (g x)) L
  | [] => rfl
  | x :: xs => by simp only [List.map, sumMapR, sumMapR_map g f xs]

/-- Fundamental prime-factorization logarithm identity: `log n = ∑_{p ∈ S} v_p(n) * log p`. -/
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

/-- Exact logarithmic expansion of `rad_{>3}(n)` over any prime support `S` covering `n > 0`. -/
theorem log_radGt3 {n : Nat} (hn : n > 0) (S : List Nat) (hnd : S.Nodup)
    (hpr : ∀ p ∈ S, IsPrime p) (hcov : ∀ p : Nat, IsPrime p → p ∣ n → p ∈ S) :
    RealLogField.log (ofNatR (R := R) (radGt3 n)) =
      sumMapR (fun p => if p ≥ 5 ∧ p ∣ n then RealLogField.log (ofNatR p) else 0) S := by
  unfold radGt3
  rw [log_listProd]
  · have hnd1 : ((primeDivisors n).filter (fun q => decide (q ≥ 5))).Nodup :=
      (primeDivisors_nodup hn).filter _
    have hnd2 : (S.filter (fun q => decide (q ≥ 5 ∧ q ∣ n))).Nodup := hnd.filter _
    have heq := sumMapR_eq_of_nodup_equiv (fun p => RealLogField.log (ofNatR (R := R) p)) _ _ hnd1 hnd2 (by
      intro q
      simp only [List.mem_filter, decide_eq_true_eq, mem_primeDivisors_iff hn]
      constructor
      · intro ⟨⟨hq, hqn⟩, hq5⟩
        exact ⟨hcov q hq hqn, hq5, hqn⟩
      · intro ⟨hqS, hq5, hqn⟩
        exact ⟨⟨hpr q hqS, hqn⟩, hq5⟩)
    rw [heq, sumMapR_filter]
    apply sumMapR_congr S
    intro p _
    by_cases h : p ≥ 5 ∧ p ∣ n <;> simp [h]
  · intro q hq
    have hp := ((mem_primeDivisors_iff hn).mp (List.mem_filter.mp hq).1).1
    have := hp.1; omega

theorem log_radGt3_le_log {n : Nat} (hn : n > 0) :
    RealLogField.log (ofNatR (R := R) (radGt3 n)) ≤ RealLogField.log (ofNatR n) :=
  log_le_of_nat_le (radGt3_pos hn) (radGt3_le hn)

theorem log_radGt3_mul_le {a b : Nat} (ha : a > 0) (hb : b > 0) :
    RealLogField.log (ofNatR (R := R) (radGt3 (a * b))) ≤
      RealLogField.log (ofNatR (radGt3 a)) + RealLogField.log (ofNatR (radGt3 b)) := by
  rw [← log_mul_nat (radGt3_pos ha) (radGt3_pos hb)]
  exact log_le_of_nat_le (radGt3_pos (Nat.mul_pos ha hb)) (radGt3_mul_le ha hb)

theorem log_radGt3_le_of_prime_imp {a b : Nat} (ha : a > 0) (hb : b > 0)
    (himp : ∀ p : Nat, IsPrime p → p ≥ 5 → p ∣ a → p ∣ b) :
    RealLogField.log (ofNatR (R := R) (radGt3 a)) ≤
      RealLogField.log (ofNatR (radGt3 b)) :=
  log_le_of_dvd (radGt3_pos ha) (radGt3_pos hb) (radGt3_dvd_radGt3_of_prime_imp ha hb himp)

end RealLogField

end ArithDynamicsATG
