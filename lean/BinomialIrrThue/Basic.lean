/-
  BinomialIrrThue/Basic.lean
  Zero-dependency Lean 4.34.1 foundation for Flagship Family 003:
  1. Exact GCD-reduced rational arithmetic (`Q`) with verified algebraic & order laws.
  2. Exact rational interval arithmetic (`IV`) and pure-kernel (`decide`) transcendental
     enclosures for `log 2, log 3, log 5, log 7, pi, gamma, Gamma_0`, general `logLo/logHi`,
     entropy `q * log q`, and certified upper bound `expUb`.
  3. Pointwise superadditivity of piecewise-linear isolated spectral gain integrands
     (`OAI-Beal` Lemma `lem:F4inc`).
  4. Elementary integer divisibility, coprime primitive triple reduction (`g = gcd(a x^d, b y^d) | ab`,
     pairwise coprimality, all-signs max-dominance), and radical theory (`rad`), including
     S-unit radical independence (`rad(A_0) | rad(|m| * P_S)` independent of exponents `k_p`).
  5. Axiom-free `RealLogField` interface, pure algebraic proof of `(1 + L2_lo / d)^d < 2`,
     telescoping sum bound, exact dichotomy, and the full irrationality-measure bridge
     (handling arbitrary signs `x : Int` and non-coprime `x, y`).
-/

namespace BinomialIrrThue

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

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨ b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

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
    Int.mul_le_mul_of_nonneg_right h1 (by exact Int.le_of_lt (Int.mul_pos hdc hdd))
  have s2 : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (by exact Int.le_of_lt (Int.mul_pos hda hdb))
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
  have hprod := Int.mul_le_mul_of_nonneg_right hsum (by exact Int.le_of_lt (Int.mul_pos hdac hdbd))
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
-- PART 2: EXACT RATIONAL INTERVAL ARITHMETIC (`IV`)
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

def divPos (a : IV) (q : Q) : IV :=
  ⟨a.lo / q, a.hi / q⟩

def max (a b : IV) : IV := ⟨Q.max a.lo b.lo, Q.max a.hi b.hi⟩
def min (a b : IV) : IV := ⟨Q.min a.lo b.lo, Q.min a.hi b.hi⟩

instance : Add IV := ⟨add⟩
instance : Sub IV := ⟨sub⟩
instance : Neg IV := ⟨neg⟩
instance : Mul IV := ⟨mul⟩

end IV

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
--   log 2 = 3*log(5/4) + log(128/125)   (|y| ≤ 1/9)
--   log 3 = log 2 + log(3/2)            (|y| = 1/5)
--   log 5 = 2*log 2 + log(5/4)          (|y| = 1/9)
--   log 7 = 3*log 2 - log(8/7)          (|y| = 1/15)
def log2_lo_raw : Q := Q.ofInt 3 * logAt1Lo (Q.frac 5 4) 7 + logAt1Lo (Q.frac 128 125) 5
def log2_hi_raw : Q := Q.ofInt 3 * logAt1Hi (Q.frac 5 4) 7 + logAt1Hi (Q.frac 128 125) 5
def log3_lo_raw : Q := log2_lo_raw + logAt1Lo (Q.frac 3 2) 8
def log3_hi_raw : Q := log2_hi_raw + logAt1Hi (Q.frac 3 2) 8
def log5_lo_raw : Q := Q.ofInt 2 * log2_lo_raw + logAt1Lo (Q.frac 5 4) 7
def log5_hi_raw : Q := Q.ofInt 2 * log2_hi_raw + logAt1Hi (Q.frac 5 4) 7
def log7_lo_raw : Q := Q.ofInt 3 * log2_lo_raw - logAt1Hi (Q.frac 8 7) 6
def log7_hi_raw : Q := Q.ofInt 3 * log2_hi_raw - logAt1Lo (Q.frac 8 7) 6

-- Clean 9-digit certified rational endpoints (tiny denominators for ultra-fast `decide`!):
def L2_lo : Q := Q.frac 693147180 1000000000
def L2_hi : Q := Q.frac 693147181 1000000000
def L3_lo : Q := Q.frac 1098612288 1000000000
def L3_hi : Q := Q.frac 1098612289 1000000000
def L5_lo : Q := Q.frac 1609437912 1000000000
def L5_hi : Q := Q.frac 1609437913 1000000000
def L7_lo : Q := Q.frac 1945910149 1000000000
def L7_hi : Q := Q.frac 1945910150 1000000000

def LOG2_IV : IV := ⟨L2_lo, L2_hi⟩
def LOG3_IV : IV := ⟨L3_lo, L3_hi⟩
def LOG5_IV : IV := ⟨L5_lo, L5_hi⟩
def LOG7_IV : IV := ⟨L7_lo, L7_hi⟩

theorem log2_cert : L2_lo < log2_lo_raw ∧ log2_hi_raw < L2_hi := by decide
theorem log3_cert : L3_lo < log3_lo_raw ∧ log3_hi_raw < L3_hi := by decide
theorem log5_cert : L5_lo < log5_lo_raw ∧ log5_hi_raw < L5_hi := by decide
theorem log7_cert : L7_lo < log7_lo_raw ∧ log7_hi_raw < L7_hi := by decide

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

/-- Exact certified interval for entropy `F(q) = q * log q` (`q ≥ 0`). -/
def entIV (q : Q) (N : Nat := 5) : IV :=
  if q.num == 0 then ⟨0, 0⟩ else IV.scale q (logIV q N)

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

/-- Elementary superadditivity of `min` on `Q`. -/
theorem q_min_superadd (u1 u2 v1 v2 : Q) :
    Q.min u1 v1 + Q.min u2 v2 ≤ Q.min (u1 + u2) (v1 + v2) :=
  Q.le_min
    (Q.add_le_add (Q.min_le_left _ _) (Q.min_le_left _ _))
    (Q.add_le_add (Q.min_le_right _ _) (Q.min_le_right _ _))

/-- Three-way `min` superadditivity on `Q`. -/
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

/-- Order-2 isolated gain integrand `I_2(c, d, w, z) = min(w*z, d, 2*c - w*z)`. -/
def integrandI2 (c d w z : Q) : Q :=
  Q.min (w * z) (Q.min d (Q.ofInt 2 * c - w * z))

/-- Order-1 isolated gain integrand `I_1(c, w, z) = min(w*z/2, c - w*z/2)`. -/
def integrandI1 (c w z : Q) : Q :=
  Q.min (w * z / Q.ofInt 2) (c - w * z / Q.ofInt 2)

-- ============================================================================
-- PART 5: INTEGER DIVISIBILITY, PRIMITIVE REDUCTION & RADICAL THEORY (`rad`)
-- ============================================================================

/-- Elementary Euclid's lemma on `Nat` via `Nat.gcd_mul_left`. -/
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

theorem nat_coprime_pow {x y : Nat} (h : Nat.gcd x y = 1) (d : Nat) :
    Nat.gcd (x ^ d) (y ^ d) = 1 := by
  have h1 : Nat.gcd x (y ^ d) = 1 := nat_coprime_pow_right h d
  rw [Nat.gcd_comm] at h1 ⊢
  exact nat_coprime_pow_right h1 d

theorem nat_gcd_div_eq_one {a b : Nat} (hpos : Nat.gcd a b > 0) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hmul : g * Nat.gcd (a / g) (b / g) = g := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
  have : g * Nat.gcd (a / g) (b / g) = g * 1 := by simpa using hmul
  exact Nat.eq_of_mul_eq_mul_left hpos this

/-- **Key Divisibility Lemma (`BLUEPRINT_003.md` Section 2.1):**
    If `gcd(x, y) = 1` and `x > 0`, then `gcd(a * x^d, b * y^d) ∣ a * b`. -/
theorem gcd_divides_ab {a b x y d : Nat} (hx : x > 0) (hxy : Nat.gcd x y = 1) :
    Nat.gcd (a * x ^ d) (b * y ^ d) ∣ a * b := by
  let g := Nat.gcd (a * x ^ d) (b * y ^ d)
  let u := Nat.gcd g (x ^ d)
  have hxd_pos : x ^ d > 0 := Nat.pow_pos hx
  have hu_pos : u > 0 := Nat.gcd_pos_of_pos_right g hxd_pos
  have hu_dvd_g : u ∣ g := Nat.gcd_dvd_left g (x ^ d)
  have hu_dvd_xd : u ∣ x ^ d := Nat.gcd_dvd_right g (x ^ d)
  have hu_dvd_byd : u ∣ b * y ^ d := Nat.dvd_trans hu_dvd_g (Nat.gcd_dvd_right _ _)
  have hcop_xy : Nat.gcd (x ^ d) (y ^ d) = 1 := nat_coprime_pow hxy d
  have hcop_uy : Nat.gcd u (y ^ d) = 1 := by
    have hd : Nat.gcd u (y ^ d) ∣ Nat.gcd (x ^ d) (y ^ d) :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hu_dvd_xd) (Nat.gcd_dvd_right _ _)
    rw [hcop_xy] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hu_dvd_b : u ∣ b := nat_dvd_of_dvd_mul_right hcop_uy hu_dvd_byd
  let v := g / u
  have hg_eq : g = u * v := (Nat.mul_div_cancel' hu_dvd_g).symm
  have hv_cop : Nat.gcd v (x ^ d / u) = 1 := nat_gcd_div_eq_one hu_pos
  have hv_dvd_mul : v ∣ a * (x ^ d / u) := by
    have h1 : u * v ∣ a * (u * (x ^ d / u)) := by
      rw [← hg_eq, Nat.mul_div_cancel' hu_dvd_xd]
      exact Nat.gcd_dvd_left _ _
    have h2 : u * v ∣ u * (a * (x ^ d / u)) := by
      have : a * (u * (x ^ d / u)) = u * (a * (x ^ d / u)) := by grind
      rw [← this]; exact h1
    exact (Nat.mul_dvd_mul_iff_left hu_pos).mp h2
  have hv_dvd_a : v ∣ a := nat_dvd_of_dvd_mul_right hv_cop hv_dvd_mul
  show g ∣ a * b
  rw [hg_eq]
  have : u * v ∣ b * a := Nat.mul_dvd_mul hu_dvd_b hv_dvd_a
  rw [Nat.mul_comm b a] at this
  exact this

theorem nat_pow_pos_of_ne_zero {x : Nat} (hx : x ≠ 0) (d : Nat) : x ^ d > 0 :=
  Nat.pow_pos (by omega)

theorem int_natAbs_pow (x : Int) : ∀ d : Nat, (x ^ d).natAbs = x.natAbs ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, int_natAbs_pow x d]

theorem nat_gcd_add_right {a b c : Nat} (h : a + b = c) (hcop : Nat.gcd a b = 1) :
    Nat.gcd c a = 1 ∧ Nat.gcd c b = 1 := by
  constructor
  · have hd : Nat.gcd c a ∣ Nat.gcd a b := by
      have h1 : Nat.gcd c a ∣ a := Nat.gcd_dvd_right c a
      have h2 : Nat.gcd c a ∣ c := Nat.gcd_dvd_left c a
      have h3 : Nat.gcd c a ∣ b := by
        have hb : b = c - a := by omega
        rw [hb]; exact Nat.dvd_sub h2 h1
      exact Nat.dvd_gcd h1 h3
    rw [hcop] at hd; exact Nat.eq_one_of_dvd_one hd
  · have hd : Nat.gcd c b ∣ Nat.gcd a b := by
      have h1 : Nat.gcd c b ∣ b := Nat.gcd_dvd_right c b
      have h2 : Nat.gcd c b ∣ c := Nat.gcd_dvd_left c b
      have h3 : Nat.gcd c b ∣ a := by
        have ha : a = c - b := by omega
        rw [ha]; exact Nat.dvd_sub h2 h1
      exact Nat.dvd_gcd h3 h1
    rw [hcop] at hd; exact Nat.eq_one_of_dvd_one hd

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

/-- Exact signed division by a positive `Nat` divisor of `natAbs`. -/
theorem int_mul_ediv_of_natAbs_dvd {z : Int} {g : Nat} (hg : g > 0) (hdvd : g ∣ z.natAbs) :
    (g : Int) * (z / (g : Int)) = z := by
  have h1 : (g : Int) ∣ z := Int.ofNat_dvd_left.mpr hdvd
  rcases h1 with ⟨k, hk⟩
  rw [hk, Int.mul_ediv_cancel_left k (by omega)]

/-- **Coprime Primitive Triple Reduction (All Signs — Theorems 2 & 3):**
    Given nonzero integers `a, b, x, y` with `gcd(|x|, |y|) = 1` and `m = a x^d - b y^d ≠ 0`,
    dividing by `g = gcd(|a x^d|, |b y^d|)` produces pairwise coprime nonzero integers
    `A0, B0, C0` with `B0 + C0 = A0`, `g ∣ |ab|`, `g * B0 = a x^d`, `g * C0 = -b y^d`, `g * A0 = m`,
    and the universal all-signs max-dominance bound `max(|A0|, |B0|, |C0|) ≤ 2 * max(|B0|, |C0|)`. -/
theorem primitive_triple_reduction {d : Nat} {a b x y m : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : Nat.gcd x.natAbs y.natAbs = 1)
    (heq : a * x ^ d - b * y ^ d = m) (hm : m ≠ 0) :
    ∃ (g : Nat) (A0 B0 C0 : Int),
      g > 0 ∧
      g ∣ (a * b).natAbs ∧
      (g : Int) * B0 = a * x ^ d ∧
      (g : Int) * C0 = -(b * y ^ d) ∧
      (g : Int) * A0 = m ∧
      B0 + C0 = A0 ∧
      A0 ≠ 0 ∧ B0 ≠ 0 ∧ C0 ≠ 0 ∧
      Nat.gcd B0.natAbs C0.natAbs = 1 ∧
      Nat.gcd A0.natAbs B0.natAbs = 1 ∧
      Nat.gcd A0.natAbs C0.natAbs = 1 ∧
      max A0.natAbs (max B0.natAbs C0.natAbs) ≤ 2 * max B0.natAbs C0.natAbs := by
  let X := a * x ^ d
  let Y := b * y ^ d
  have hXne : X ≠ 0 := Int.mul_ne_zero ha (by
    have : (x ^ d).natAbs = x.natAbs ^ d := int_natAbs_pow x d
    have hp : x.natAbs ^ d > 0 := Nat.pow_pos (by omega)
    omega)
  have hYne : Y ≠ 0 := Int.mul_ne_zero hb (by
    have : (y ^ d).natAbs = y.natAbs ^ d := int_natAbs_pow y d
    have hp : y.natAbs ^ d > 0 := Nat.pow_pos (by omega)
    omega)
  let g := Nat.gcd X.natAbs Y.natAbs
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left Y.natAbs (by omega)
  have hg_dvd_ab : g ∣ (a * b).natAbs := by
    have hXa : X.natAbs = a.natAbs * x.natAbs ^ d := by rw [Int.natAbs_mul, int_natAbs_pow]
    have hYa : Y.natAbs = b.natAbs * y.natAbs ^ d := by rw [Int.natAbs_mul, int_natAbs_pow]
    have hab : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
    rw [hab]
    change Nat.gcd X.natAbs Y.natAbs ∣ a.natAbs * b.natAbs
    rw [hXa, hYa]
    exact gcd_divides_ab (by omega) hcop
  let B0 : Int := X / (g : Int)
  let C0 : Int := (-Y) / (g : Int)
  let A0 : Int := m / (g : Int)
  have hB0 : (g : Int) * B0 = X := int_mul_ediv_of_natAbs_dvd hg_pos (Nat.gcd_dvd_left _ _)
  have hC0 : (g : Int) * C0 = -Y := by
    apply int_mul_ediv_of_natAbs_dvd hg_pos
    rw [Int.natAbs_neg]
    exact Nat.gcd_dvd_right _ _
  have hA0 : (g : Int) * A0 = m := by
    apply int_mul_ediv_of_natAbs_dvd hg_pos
    have h1 : (g : Int) ∣ X := ⟨B0, hB0.symm⟩
    have h2 : (g : Int) ∣ Y := ⟨-C0, by rw [Int.mul_neg, hC0, Int.neg_neg]⟩
    have h3 : (g : Int) ∣ m := by rw [← heq]; exact Int.dvd_sub h1 h2
    exact Int.ofNat_dvd_left.mp h3
  have hsum : B0 + C0 = A0 := by
    have hmul : (g : Int) * (B0 + C0) = (g : Int) * A0 := by
      rw [Int.mul_add, hB0, hC0, hA0]; omega
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul
  have hA0_ne : A0 ≠ 0 := fun h => hm (by rw [← hA0, h]; simp)
  have hB0_ne : B0 ≠ 0 := fun h => hXne (by rw [← hB0, h]; simp)
  have hC0_ne : C0 ≠ 0 := fun h => hYne (by
    have : -Y = 0 := by rw [← hC0, h]; simp
    omega)
  have hB0_abs : B0.natAbs = X.natAbs / g := by
    have h1 : g * B0.natAbs = X.natAbs := by
      have := congrArg Int.natAbs hB0
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact this
    rw [← h1, Nat.mul_div_cancel_left _ hg_pos]
  have hC0_abs : C0.natAbs = Y.natAbs / g := by
    have h1 : g * C0.natAbs = Y.natAbs := by
      have := congrArg Int.natAbs hC0
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at this
      exact this
    rw [← h1, Nat.mul_div_cancel_left _ hg_pos]
  have hBC_cop : Nat.gcd B0.natAbs C0.natAbs = 1 := by
    rw [hB0_abs, hC0_abs]
    exact nat_gcd_div_eq_one hg_pos
  have ⟨hAB_cop, hAC_cop⟩ := int_gcd_sum_coprime hsum hBC_cop
  have hdom : max A0.natAbs (max B0.natAbs C0.natAbs) ≤ 2 * max B0.natAbs C0.natAbs := by
    have htri : A0.natAbs ≤ B0.natAbs + C0.natAbs := by
      rw [← hsum]; omega
    omega
  exact ⟨g, A0, B0, C0, hg_pos, hg_dvd_ab, hB0, hC0, hA0, hsum,
         hA0_ne, hB0_ne, hC0_ne, hBC_cop, hAB_cop, hAC_cop, hdom⟩

/-- Positive-integer primitive reduction for Theorem 1 (`a x^d - b y^d ≠ 0`). -/
theorem primitive_pos_reduction {d a b x y : Nat}
    (ha : a > 0) (hb : b > 0) (hx : x > 0) (hy : y > 0)
    (hcop : Nat.gcd x y = 1) (hne : a * x ^ d ≠ b * y ^ d) :
    ∃ (g Ap Bp Cp : Nat),
      g > 0 ∧ g ∣ a * b ∧
      Ap > 0 ∧ Bp > 0 ∧ Cp > 0 ∧
      g * Bp = a * x ^ d ∧
      g * Cp = b * y ^ d ∧
      g * Ap = ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs ∧
      Ap = ((Bp : Int) - (Cp : Int)).natAbs ∧
      Nat.gcd Bp Cp = 1 ∧ Nat.gcd Ap Bp = 1 ∧ Nat.gcd Ap Cp = 1 := by
  let X := a * x ^ d
  let Y := b * y ^ d
  have hXpos : X > 0 := Nat.mul_pos ha (Nat.pow_pos hx)
  have hYpos : Y > 0 := Nat.mul_pos hb (Nat.pow_pos hy)
  let g := Nat.gcd X Y
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left Y hXpos
  have hg_ab : g ∣ a * b := gcd_divides_ab hx hcop
  let Bp := X / g
  let Cp := Y / g
  have hBp : g * Bp = X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have hCp : g * Cp = Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  have hBp_pos : Bp > 0 := by
    by_cases h0 : Bp = 0
    · rw [h0, Nat.mul_zero] at hBp; omega
    · exact Nat.pos_of_ne_zero h0
  have hCp_pos : Cp > 0 := by
    by_cases h0 : Cp = 0
    · rw [h0, Nat.mul_zero] at hCp; omega
    · exact Nat.pos_of_ne_zero h0
  let Ap := ((Bp : Int) - (Cp : Int)).natAbs
  have hAp_pos : Ap > 0 := by
    have : Bp ≠ Cp := fun h => hne (show X = Y by rw [← hBp, ← hCp, h])
    omega
  have hAp_mul : g * Ap = ((X : Int) - (Y : Int)).natAbs := by
    have h1 : (g : Int) * ((Bp : Int) - (Cp : Int)) = (X : Int) - (Y : Int) := by
      have hB' : (g : Int) * (Bp : Int) = (X : Int) := by exact_mod_cast hBp
      have hC' : (g : Int) * (Cp : Int) = (Y : Int) := by exact_mod_cast hCp
      rw [Int.mul_sub, hB', hC']
    have h2 := congrArg Int.natAbs h1
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
    exact h2
  have hBC : Nat.gcd Bp Cp = 1 := nat_gcd_div_eq_one hg_pos
  have hAB_AC : Nat.gcd Ap Bp = 1 ∧ Nat.gcd Ap Cp = 1 := by
    have hsum : ((Bp : Int) + (-(Cp : Int))) = ((Bp : Int) - (Cp : Int)) := by omega
    have hcop' : Nat.gcd (Bp : Int).natAbs (-(Cp : Int)).natAbs = 1 := by
      rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]; exact hBC
    have ⟨h1, h2⟩ := int_gcd_sum_coprime hsum hcop'
    rw [Int.natAbs_natCast] at h1
    rw [Int.natAbs_neg, Int.natAbs_natCast] at h2
    exact ⟨h1, h2⟩
  exact ⟨g, Ap, Bp, Cp, hg_pos, hg_ab, hAp_pos, hBp_pos, hCp_pos, hBp, hCp, hAp_mul, rfl, hBC, hAB_AC.1, hAB_AC.2⟩

-- ----------------------------------------------------------------------------
-- RADICAL FUNCTION `rad(n)` AND S-UNIT RADICAL INDEPENDENCE (ZERO MATHLIB)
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

/-- Smallest divisor `≥ d` of `n` (searches up to `n`). -/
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

/-- **Fundamental Radical Divisibility Theorem:**
    If every prime dividing `m` divides `n`, then `rad m ∣ rad n` (and `rad m ≤ rad n`). -/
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

theorem rad_le_of_prime_dvd {m n : Nat} (hm : m > 0) (hn : n > 0)
    (hprimes : ∀ p : Nat, IsPrime p → p ∣ m → p ∣ n) :
    rad m ≤ rad n :=
  Nat.le_of_dvd (rad_pos hn) (rad_dvd_rad_of_prime_dvd hm hn hprimes)

/-- `rad(a * b) ∣ rad(a) * rad(b)` for positive `a, b`. -/
theorem rad_mul_dvd {a b : Nat} (ha : a > 0) (hb : b > 0) :
    rad (a * b) ∣ rad a * rad b := by
  have hrab_dvd := rad_dvd_rad_of_prime_dvd (Nat.mul_pos ha hb) (Nat.mul_pos (rad_pos ha) (rad_pos hb))
    (fun p hp hpab => by
      rcases hp.dvd_mul hpab with hpa | hpb
      · exact Nat.dvd_mul_right_of_dvd ((prime_dvd_rad_iff ha hp).mpr hpa) _
      · exact Nat.dvd_mul_left_of_dvd ((prime_dvd_rad_iff hb hp).mpr hpb) _)
  exact Nat.dvd_trans hrab_dvd (rad_dvd (Nat.mul_pos (rad_pos ha) (rad_pos hb)))

/-- `rad(a^k) = rad(a)` for `a > 0, k ≥ 1`. -/
theorem rad_pow_eq {a k : Nat} (ha : a > 0) (hk : k ≥ 1) : rad (a ^ k) = rad a := by
  have h1 : rad (a ^ k) ∣ rad a :=
    rad_dvd_rad_of_prime_dvd (Nat.pow_pos ha) ha (fun _ hp h => hp.dvd_pow h)
  have h2 : rad a ∣ rad (a ^ k) :=
    rad_dvd_rad_of_prime_dvd ha (Nat.pow_pos ha) (fun _ _ h => by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd h _)
  exact Nat.dvd_antisymm h1 h2

/-- S-unit product `∏_{(p, k) ∈ S} p^k` and squarefree/base product `P_S = ∏_{(p, _) ∈ S} p`. -/
def sUnitProd : List (Nat × Nat) → Nat
  | [] => 1
  | (p, k) :: rest => p ^ k * sUnitProd rest

def sBaseProd : List (Nat × Nat) → Nat
  | [] => 1
  | (p, _) :: rest => p * sBaseProd rest

theorem sBaseProd_pos : ∀ (S : List (Nat × Nat)), (∀ pk ∈ S, pk.1 > 0) → sBaseProd S > 0
  | [], _ => Nat.zero_lt_one
  | (p, k) :: rest, hall => by
    have hp : p > 0 := hall (p, k) (List.Mem.head _)
    have hr : sBaseProd rest > 0 := sBaseProd_pos rest (fun x hx => hall x (List.Mem.tail _ hx))
    exact Nat.mul_pos hp hr

theorem prime_dvd_sBaseProd_of_dvd_sUnitProd {q : Nat} (hq : IsPrime q) :
    ∀ (S : List (Nat × Nat)), q ∣ sUnitProd S → q ∣ sBaseProd S
  | [], h => by
    simp [sUnitProd] at h
    have := hq.1
    omega
  | (p, k) :: rest, h => by
    simp only [sUnitProd] at h
    simp only [sBaseProd]
    rcases hq.dvd_mul h with hpk | hrest
    · exact Nat.dvd_mul_right_of_dvd (hq.dvd_pow hpk) _
    · exact Nat.dvd_mul_left_of_dvd (prime_dvd_sBaseProd_of_dvd_sUnitProd hq rest hrest) _

/-- **S-Unit Radical Independence Theorem (Theorems 2 & 3):**
    If `g * A0 = m * ∏_{p ∈ S} p^{k_p}`, then `rad A0 ∣ rad (m * P_S)` and `rad A0 ≤ rad (m * P_S)`,
    **completely independent of all prime exponents `k_p ≥ 0`!** -/
theorem rad_A0_dvd_rad_m_PS {g A0 m : Nat} {S : List (Nat × Nat)}
    (hA0 : A0 > 0) (hm : m > 0) (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : g * A0 = m * sUnitProd S) :
    rad A0 ∣ rad (m * sBaseProd S) := by
  have hmPS : m * sBaseProd S > 0 := Nat.mul_pos hm (sBaseProd_pos S hS)
  apply rad_dvd_rad_of_prime_dvd hA0 hmPS
  intro q hq hqA0
  have hqgA0 : q ∣ m * sUnitProd S := by
    rw [← heq]; exact Nat.dvd_mul_left_of_dvd hqA0 g
  rcases hq.dvd_mul hqgA0 with hqm | hqu
  · exact Nat.dvd_mul_right_of_dvd hqm _
  · exact Nat.dvd_mul_left_of_dvd (prime_dvd_sBaseProd_of_dvd_sUnitProd hq S hqu) _

theorem rad_A0_le_rad_m_PS {g A0 m : Nat} {S : List (Nat × Nat)}
    (hA0 : A0 > 0) (hm : m > 0) (hS : ∀ pk ∈ S, pk.1 > 0)
    (heq : g * A0 = m * sUnitProd S) :
    rad A0 ≤ rad (m * sBaseProd S) :=
  Nat.le_of_dvd (rad_pos (Nat.mul_pos hm (sBaseProd_pos S hS))) (rad_A0_dvd_rad_m_PS hA0 hm hS heq)

-- ============================================================================
-- PART 6: AXIOM-FREE `RealLogField` INTERFACE & IRRATIONALITY-MEASURE BRIDGE
-- ============================================================================

/-- Axiom-free typeclass capturing the standard ordered-field + `log`/`exp` properties of `ℝ`
    compatible with our kernel-certified `Q` enclosures. Using a typeclass parameter rather than
    axiomatizing `ℝ` introduces ZERO custom axioms. -/
class RealLogField (R : Type) extends Zero R, One R, Add R, Sub R, Neg R, Mul R, Div R, LE R, LT R where
  inv : R → R
  ofQ : Q → R
  log : R → R
  exp : R → R
  -- Ordered commutative field axioms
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
  -- Compatibility of `ofQ : Q → R`
  ofQ_zero : ofQ 0 = 0
  ofQ_one : ofQ 1 = 1
  ofQ_add : ∀ a b : Q, ofQ (a + b) = ofQ a + ofQ b
  ofQ_neg : ∀ a : Q, ofQ (-a) = -(ofQ a)
  ofQ_mul : ∀ a b : Q, ofQ (a * b) = ofQ a * ofQ b
  ofQ_inv : ∀ a : Q, a.num ≠ 0 → ofQ (Q.inv a) = inv (ofQ a)
  ofQ_le_iff : ∀ {a b : Q}, ofQ a ≤ ofQ b ↔ a ≤ b
  -- Standard `log` and `exp` laws
  log_one : log 1 = 0
  log_mul : ∀ {x y : R}, (0 : R) < x → (0 : R) < y → log (x * y) = log x + log y
  log_mono : ∀ {x y : R}, (0 : R) < x → x ≤ y → log x ≤ log y
  exp_pos : ∀ x : R, (0 : R) < exp x
  exp_add : ∀ x y : R, exp (x + y) = exp x * exp y
  exp_mono : ∀ {x y : R}, x ≤ y → exp x ≤ exp y
  exp_strictMono : ∀ {x y : R}, x < y → exp x < exp y
  exp_log : ∀ {x : R}, (0 : R) < x → exp (log x) = x
  log_exp : ∀ x : R, log (exp x) = x
  -- Compatibility with our verified rational series enclosures
  log_ofQ_bounds : ∀ (q : Q), (0 : Q) < q → ∀ N, ofQ (logLo q N) ≤ log (ofQ q) ∧ log (ofQ q) ≤ ofQ (logHi q N)
  log_L2_bounds : ofQ L2_lo ≤ log (ofQ 2) ∧ log (ofQ 2) ≤ ofQ L2_hi
  log_L3_bounds : ofQ L3_lo ≤ log (ofQ 3) ∧ log (ofQ 3) ≤ ofQ L3_hi
  exp_ofQ_ub : ∀ (q : Q), (0 : Q) ≤ q → ∀ N, exp (ofQ q) ≤ ofQ (expUb q N)

namespace RealLogField

variable {R : Type} [RealLogField R]

def ofNatR (n : Nat) : R := RealLogField.ofQ (Q.ofNat n)
def ofIntR (n : Int) : R := RealLogField.ofQ (Q.ofInt n)

def powR (x : R) : Nat → R
  | 0 => 1
  | n + 1 => powR x n * x

def rpow (x y : R) : R := RealLogField.exp (y * RealLogField.log x)

noncomputable def absVal (x : R) : R :=
  @ite R (0 ≤ x) (Classical.propDecidable _) x (-x)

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

theorem neg_neg' (a : R) : -(-a) = a := by
  have h : (-(-a)) + (-a) = 0 := neg_add_cancel' (-a)
  have h2 := congrArg (fun t => t + a) h
  rw [RealLogField.add_assoc, neg_add_cancel', add_zero', RealLogField.zero_add] at h2
  exact h2

theorem sub_self' (a : R) : a - a = 0 := by
  rw [RealLogField.sub_eq_add_neg]; exact RealLogField.add_neg_cancel a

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

theorem div_pos' {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [RealLogField.div_eq_mul_inv]
  exact RealLogField.mul_pos ha (inv_pos' hb)

theorem mul_div_cancel' {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv b) b,
      RealLogField.mul_inv_cancel b hb, mul_one']

theorem div_mul_cancel' {a b : R} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [RealLogField.mul_comm b, mul_div_cancel' hb]

theorem le_div_iff' {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' hc) h
    rwa [mul_div_cancel' (ne_of_gt hc)] at h1
  · intro h
    rw [RealLogField.div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc)) h
    rwa [RealLogField.mul_assoc, RealLogField.mul_inv_cancel c (ne_of_gt hc), mul_one'] at h1

theorem div_le_iff' {a b c : R} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' hc) h
    rwa [mul_div_cancel' (ne_of_gt hc)] at h1
  · intro h
    rw [RealLogField.div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc)) h
    rwa [RealLogField.mul_assoc, RealLogField.mul_inv_cancel c (ne_of_gt hc), mul_one'] at h1

theorem div_lt_iff' {a b c : R} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' hc h
    rwa [mul_div_cancel' (ne_of_gt hc)] at h1
  · intro h
    rw [RealLogField.div_eq_mul_inv]
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' hc) h
    rwa [RealLogField.mul_assoc, RealLogField.mul_inv_cancel c (ne_of_gt hc), mul_one'] at h1

theorem lt_div_iff' {a b c : R} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' hc h
    rwa [mul_div_cancel' (ne_of_gt hc)] at h1
  · intro h
    rw [RealLogField.div_eq_mul_inv]
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' hc) h
    rwa [RealLogField.mul_assoc, RealLogField.mul_inv_cancel c (ne_of_gt hc), mul_one'] at h1

theorem ofQ_lt_iff {a b : Q} : RealLogField.ofQ (R := R) a < RealLogField.ofQ b ↔ a < b := by
  rw [RealLogField.lt_iff_le_not_le, RealLogField.ofQ_le_iff, RealLogField.ofQ_le_iff]
  change (a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∧ ¬ b.num * (a.den : Int) ≤ a.num * (b.den : Int)) ↔
         a.num * (b.den : Int) < b.num * (a.den : Int)
  omega

theorem ofQ_sub (a b : Q) : RealLogField.ofQ (R := R) (a - b) = RealLogField.ofQ a - RealLogField.ofQ b := by
  rw [RealLogField.sub_eq_add_neg]
  show RealLogField.ofQ (a + -b) = RealLogField.ofQ a + -(RealLogField.ofQ b)
  rw [RealLogField.ofQ_add, RealLogField.ofQ_neg]

theorem ofQ_div {a b : Q} (hb : b.num ≠ 0) :
    RealLogField.ofQ (R := R) (a / b) = RealLogField.ofQ a / RealLogField.ofQ b := by
  rw [RealLogField.div_eq_mul_inv]
  show RealLogField.ofQ (a * Q.inv b) = RealLogField.ofQ a * RealLogField.inv (RealLogField.ofQ b)
  rw [RealLogField.ofQ_mul, RealLogField.ofQ_inv b hb]

theorem ofQ_pow (a : Q) : ∀ n : Nat, RealLogField.ofQ (R := R) (Q.pow a n) = powR (RealLogField.ofQ a) n
  | 0 => RealLogField.ofQ_one
  | n + 1 => by
    show RealLogField.ofQ (Q.pow a n * a) = powR (RealLogField.ofQ a) n * RealLogField.ofQ a
    rw [RealLogField.ofQ_mul, ofQ_pow a n]

theorem ofNatR_pos {n : Nat} (hn : n > 0) : (0 : R) < ofNatR n := by
  rw [← RealLogField.ofQ_zero]
  exact ofQ_lt_iff.mpr (by show (0 : Int) * 1 < (n : Int) * 1; omega)

theorem ofNatR_le {m n : Nat} (h : m ≤ n) : ofNatR (R := R) m ≤ ofNatR n :=
  RealLogField.ofQ_le_iff.mpr (by show (m : Int) * 1 ≤ (n : Int) * 1; omega)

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

theorem powR_nonneg {x : R} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ powR x n
  | 0 => le_of_lt' RealLogField.zero_lt_one
  | n + 1 => RealLogField.mul_nonneg (powR_nonneg hx n) hx

theorem powR_le_powR {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, powR x n ≤ powR y n
  | 0 => RealLogField.le_refl 1
  | n + 1 => by
    have hy : 0 ≤ y := RealLogField.le_trans hx hxy
    have ih := powR_le_powR hx hxy n
    have s1 : powR x n * x ≤ powR y n * x := mul_le_mul_of_nonneg_right' hx ih
    have s2 : powR y n * x ≤ powR y n * y := mul_le_mul_of_nonneg_left' (powR_nonneg hy n) hxy
    exact RealLogField.le_trans s1 s2

theorem powR_lt_powR {x y : R} (hx : 0 ≤ x) (hxy : x < y) : ∀ {n : Nat}, n ≥ 1 → powR x n < powR y n
  | 0, hn => by omega
  | 1, _ => by show 1 * x < 1 * y; rw [RealLogField.one_mul, RealLogField.one_mul]; exact hxy
  | n + 2, _ => by
    have hy : 0 < y := lt_of_le_of_lt' hx hxy
    have ih : powR x (n + 1) < powR y (n + 1) := powR_lt_powR hx hxy (by omega)
    have s1 : powR x (n + 1) * x ≤ powR x (n + 1) * y :=
      mul_le_mul_of_nonneg_left' (powR_nonneg hx (n + 1)) (le_of_lt' hxy)
    have s2 : powR x (n + 1) * y < powR y (n + 1) * y :=
      mul_lt_mul_of_pos_right' hy ih
    exact lt_of_le_of_lt' s1 s2

theorem powR_mul (x y : R) : ∀ n : Nat, powR (x * y) n = powR x n * powR y n
  | 0 => by show 1 = 1 * 1; rw [RealLogField.one_mul]
  | n + 1 => by
    show powR (x * y) n * (x * y) = (powR x n * x) * (powR y n * y)
    rw [powR_mul x y n]
    have h1 : (powR x n * powR y n) * (x * y) = powR x n * (powR y n * (x * y)) := RealLogField.mul_assoc _ _ _
    have h2 : powR y n * (x * y) = x * (powR y n * y) := by
      rw [← RealLogField.mul_assoc, RealLogField.mul_comm (powR y n) x, RealLogField.mul_assoc]
    rw [h1, h2, ← RealLogField.mul_assoc]

theorem powR_div {x y : R} (hy : y ≠ 0) : ∀ n : Nat, powR (x / y) n = powR x n / powR y n
  | 0 => by
    show (1 : R) = (1 : R) / (1 : R)
    rw [RealLogField.div_eq_mul_inv, RealLogField.mul_inv_cancel 1 (ne_of_gt RealLogField.zero_lt_one)]
  | n + 1 => by
    have hyn : powR y n ≠ 0 := by
      induction n with
      | zero => exact ne_of_gt RealLogField.zero_lt_one
      | succ k ih =>
        intro h0
        have h1 : powR y k * y * RealLogField.inv y = 0 * RealLogField.inv y := congrArg (· * RealLogField.inv y) h0
        rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel y hy, mul_one', zero_mul'] at h1
        exact ih h1
    have hy1 : powR y (n + 1) ≠ 0 := fun h0 => by
      have h1 : powR y n * y * RealLogField.inv y = 0 * RealLogField.inv y := congrArg (· * RealLogField.inv y) h0
      rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel y hy, mul_one', zero_mul'] at h1
      exact hyn h1
    have hchk : powR (x / y) (n + 1) * powR y (n + 1) = powR x (n + 1) := by
      show (powR (x / y) n * (x / y)) * (powR y n * y) = powR x n * x
      rw [powR_div hy n]
      have a1 : ∀ A B C D : R, (A * B) * (C * D) = (A * C) * (B * D) := by
        intro A B C D
        rw [RealLogField.mul_assoc A B, ← RealLogField.mul_assoc B C D,
            RealLogField.mul_comm B C, RealLogField.mul_assoc C B D, ← RealLogField.mul_assoc A C]
      rw [a1, mul_div_cancel' hyn, mul_div_cancel' hy]
    have hmul := congrArg (· * RealLogField.inv (powR y (n + 1))) hchk
    rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel (powR y (n + 1)) hy1, mul_one',
        ← RealLogField.div_eq_mul_inv] at hmul
    exact hmul

theorem log_powR {x : R} (hx : 0 < x) : ∀ n : Nat, RealLogField.log (powR x n) = ofNatR n * RealLogField.log x
  | 0 => by
    show RealLogField.log 1 = RealLogField.ofQ 0 * RealLogField.log x
    rw [RealLogField.log_one, RealLogField.ofQ_zero, zero_mul']
  | n + 1 => by
    show RealLogField.log (powR x n * x) = ofNatR (n + 1) * RealLogField.log x
    rw [RealLogField.log_mul (powR_pos hx n) hx, log_powR hx n, ofNatR_add n 1, right_distrib']
    have h1 : ofNatR (R := R) 1 = 1 := RealLogField.ofQ_one
    rw [h1, RealLogField.one_mul]

theorem log_div {x y : R} (hx : 0 < x) (hy : 0 < y) :
    RealLogField.log (x / y) = RealLogField.log x - RealLogField.log y := by
  have h1 : RealLogField.log ((x / y) * y) = RealLogField.log (x / y) + RealLogField.log y :=
    RealLogField.log_mul (div_pos' hx hy) hy
  rw [mul_div_cancel' (ne_of_gt hy)] at h1
  have h2 := congrArg (· - RealLogField.log y) h1
  rw [add_neg_cancel_right'] at h2
  exact h2.symm

theorem rpow_pos (x y : R) : 0 < rpow x y := RealLogField.exp_pos _

theorem log_rpow (x y : R) : RealLogField.log (rpow x y) = y * RealLogField.log x :=
  RealLogField.log_exp _

theorem rpow_add (x a b : R) : rpow x (a + b) = rpow x a * rpow x b := by
  unfold rpow
  rw [right_distrib', RealLogField.exp_add]

theorem rpow_mul_exp (x a b : R) : rpow (rpow x a) b = rpow x (a * b) := by
  unfold rpow
  rw [RealLogField.log_exp, RealLogField.mul_comm a b, RealLogField.mul_assoc]

theorem rpow_mul_base {x y : R} (hx : 0 < x) (hy : 0 < y) (e : R) :
    rpow (x * y) e = rpow x e * rpow y e := by
  unfold rpow
  rw [RealLogField.log_mul hx hy, RealLogField.left_distrib, RealLogField.exp_add]

theorem rpow_ofNat {x : R} (hx : 0 < x) (n : Nat) : rpow x (ofNatR n) = powR x n := by
  unfold rpow
  rw [← log_powR hx n, RealLogField.exp_log (powR_pos hx n)]

theorem rpow_one {x : R} (hx : 0 < x) : rpow x 1 = x := by
  unfold rpow
  rw [RealLogField.one_mul, RealLogField.exp_log hx]

theorem rpow_neg (x a : R) : rpow x (-a) = RealLogField.inv (rpow x a) := by
  have h : rpow x a * rpow x (-a) = 1 := by
    rw [← rpow_add, RealLogField.add_neg_cancel]
    unfold rpow
    rw [zero_mul']
    have : RealLogField.exp (R := R) 0 = 1 := by
      rw [← RealLogField.log_one, RealLogField.exp_log RealLogField.zero_lt_one]
    exact this
  have h2 := congrArg (RealLogField.inv (rpow x a) * ·) h
  rw [← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _) (rpow x a),
      RealLogField.mul_inv_cancel _ (ne_of_gt (rpow_pos x a)), RealLogField.one_mul, mul_one'] at h2
  exact h2

theorem rpow_mono_base {x y e : R} (hx : 0 < x) (hxy : x ≤ y) (he : 0 ≤ e) :
    rpow x e ≤ rpow y e := by
  unfold rpow
  exact RealLogField.exp_mono (mul_le_mul_of_nonneg_left' he (RealLogField.log_mono hx hxy))

theorem rpow_mono_exp {x a b : R} (hx : 1 ≤ x) (hab : a ≤ b) :
    rpow x a ≤ rpow x b := by
  unfold rpow
  have hlog : 0 ≤ RealLogField.log x := by
    rw [← RealLogField.log_one]
    exact RealLogField.log_mono RealLogField.zero_lt_one hx
  exact RealLogField.exp_mono (mul_le_mul_of_nonneg_right' hlog hab)

theorem exp_neg (x : R) : RealLogField.exp (-x) = RealLogField.inv (RealLogField.exp x) := by
  have h : RealLogField.exp x * RealLogField.exp (-x) = 1 := by
    rw [← RealLogField.exp_add, RealLogField.add_neg_cancel, ← RealLogField.log_one,
        RealLogField.exp_log RealLogField.zero_lt_one]
  have h2 := congrArg (RealLogField.inv (RealLogField.exp x) * ·) h
  rw [← RealLogField.mul_assoc, RealLogField.mul_comm (RealLogField.inv _) (RealLogField.exp x),
      RealLogField.mul_inv_cancel _ (ne_of_gt (RealLogField.exp_pos x)), RealLogField.one_mul, mul_one'] at h2
  exact h2

theorem absVal_of_nonneg {x : R} (h : 0 ≤ x) : absVal x = x := by
  unfold absVal; simp [h]

theorem absVal_of_neg {x : R} (h : x < 0) : absVal x = -x := by
  unfold absVal
  have hnot : ¬ (0 ≤ x) := not_le_of_lt h
  simp [hnot]

theorem absVal_neg (x : R) : absVal (-x) = absVal x := by
  rcases RealLogField.le_total 0 x with h | h
  · rw [absVal_of_nonneg h]
    by_cases h0 : x = 0
    · rw [h0]
      have hn0 : -(0 : R) = 0 := by
        have := RealLogField.add_neg_cancel (0 : R)
        rwa [RealLogField.zero_add] at this
      rw [hn0, absVal_of_nonneg (RealLogField.le_refl 0)]
    · have hlt : 0 < x := by
        rw [RealLogField.lt_iff_le_not_le]
        exact ⟨h, fun hle => h0 (RealLogField.le_antisymm hle h)⟩
      have hnlt : -x < 0 := by
        have := add_lt_add_right' hlt (-x)
        rwa [RealLogField.zero_add, RealLogField.add_neg_cancel] at this
      rw [absVal_of_neg hnlt, neg_neg']
  · by_cases h0 : x = 0
    · rw [h0]
      have hn0 : -(0 : R) = 0 := by
        have := RealLogField.add_neg_cancel (0 : R)
        rwa [RealLogField.zero_add] at this
      rw [hn0]
    · have hlt : x < 0 := by
        rw [RealLogField.lt_iff_le_not_le]
        exact ⟨h, fun hle => h0 (RealLogField.le_antisymm h hle)⟩
      have hpos : 0 ≤ -x := by
        have := add_le_add_right' h (-x)
        rwa [RealLogField.add_neg_cancel, RealLogField.zero_add] at this
      rw [absVal_of_neg hlt, absVal_of_nonneg hpos]

theorem absVal_nonneg (x : R) : 0 ≤ absVal x := by
  rcases RealLogField.le_total 0 x with h | h
  · rw [absVal_of_nonneg h]; exact h
  · by_cases h0 : 0 ≤ x
    · rw [absVal_of_nonneg h0]; exact h0
    · have hlt : x < 0 := RealLogField.lt_iff_le_not_le.mpr ⟨h, h0⟩
      rw [absVal_of_neg hlt]
      have := add_le_add_right' h (-x)
      rwa [RealLogField.add_neg_cancel, RealLogField.zero_add] at this

theorem absVal_mul (x y : R) : absVal (x * y) = absVal x * absVal y := by
  rcases RealLogField.le_total 0 x with hx | hx <;> rcases RealLogField.le_total 0 y with hy | hy
  · rw [absVal_of_nonneg hx, absVal_of_nonneg hy, absVal_of_nonneg (RealLogField.mul_nonneg hx hy)]
  · have hny : 0 ≤ -y := by
      have := add_le_add_right' hy (-y); rwa [RealLogField.add_neg_cancel, RealLogField.zero_add] at this
    rw [absVal_of_nonneg hx, ← absVal_neg y, absVal_of_nonneg hny, ← absVal_neg (x * y), ← mul_neg',
        absVal_of_nonneg (RealLogField.mul_nonneg hx hny)]
  · have hnx : 0 ≤ -x := by
      have := add_le_add_right' hx (-x); rwa [RealLogField.add_neg_cancel, RealLogField.zero_add] at this
    rw [absVal_of_nonneg hy, ← absVal_neg x, absVal_of_nonneg hnx, ← absVal_neg (x * y), ← neg_mul',
        absVal_of_nonneg (RealLogField.mul_nonneg hnx hy)]
  · have hnx : 0 ≤ -x := by
      have := add_le_add_right' hx (-x); rwa [RealLogField.add_neg_cancel, RealLogField.zero_add] at this
    have hny : 0 ≤ -y := by
      have := add_le_add_right' hy (-y); rwa [RealLogField.add_neg_cancel, RealLogField.zero_add] at this
    have hprod : x * y = (-x) * (-y) := by rw [neg_mul', mul_neg', neg_neg']
    rw [← absVal_neg x, absVal_of_nonneg hnx, ← absVal_neg y, absVal_of_nonneg hny, hprod,
        absVal_of_nonneg (RealLogField.mul_nonneg hnx hny)]

-- ----------------------------------------------------------------------------
-- PURE ALGEBRAIC BINOMIAL BOUND `(1 + L2_lo / d)^d < 2` & TELESCOPING BRIDGE
-- ----------------------------------------------------------------------------

/-- Finite sum `∑_{j=0}^{n-1} f j` in `[RealLogField R]`. -/
def finSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_le {f g : Nat → R} (h : ∀ j, f j ≤ g j) : ∀ n, finSum f n ≤ finSum g n
  | 0 => RealLogField.le_refl 0
  | n + 1 => add_le_add' (finSum_le h n) (h n)

theorem finSum_mul_left (c : R) (f : Nat → R) : ∀ n, c * finSum f n = finSum (fun j => c * f j) n
  | 0 => mul_zero' c
  | n + 1 => by
    show c * (finSum f n + f n) = finSum (fun j => c * f j) n + c * f n
    rw [RealLogField.left_distrib, finSum_mul_left c f n]

theorem finSum_const (c : R) : ∀ n, finSum (fun _ => c) n = ofNatR n * c
  | 0 => by
    show (0 : R) = RealLogField.ofQ 0 * c
    rw [RealLogField.ofQ_zero, zero_mul']
  | n + 1 => by
    show finSum (fun _ => c) n + c = ofNatR (n + 1) * c
    rw [finSum_const c n, ofNatR_add n 1, right_distrib']
    have h1 : ofNatR (R := R) 1 = 1 := RealLogField.ofQ_one
    rw [h1, RealLogField.one_mul]

/-- Exact algebraic geometric-sum factorization:
    `(u - v) * ∑_{j=0}^{d-1} u^j v^{d-1-j} = u^d - v^d`. -/
theorem geom_sum_identity (u v : R) :
    ∀ d : Nat, (u - v) * finSum (fun j => powR u j * powR v (d - 1 - j)) d = powR u d - powR v d
  | 0 => by
    show (u - v) * 0 = 1 - 1
    rw [mul_zero', sub_self']
  | 1 => by
    show (u - v) * (0 + 1 * 1) = (1 * u) - (1 * v)
    rw [RealLogField.zero_add, RealLogField.one_mul, RealLogField.one_mul, RealLogField.one_mul, mul_one']
  | d + 2 => by
    have hsplit : finSum (fun j => powR u j * powR v (d + 2 - 1 - j)) (d + 2) =
                  finSum (fun j => powR u j * powR v (d + 1 - 1 - j)) (d + 1) * v + powR u (d + 1) := by
      have hsub1 : ∀ j, d + 2 - 1 - j = d + 1 - j := fun _ => rfl
      have hsub2 : ∀ j, d + 1 - 1 - j = d - j := fun _ => rfl
      show finSum (fun j => powR u j * powR v (d + 1 - j)) (d + 1) + powR u (d + 1) * powR v (d + 1 - (d + 1)) =
           finSum (fun j => powR u j * powR v (d - j)) (d + 1) * v + powR u (d + 1)
      have hzero : d + 1 - (d + 1) = 0 := Nat.sub_self (d + 1)
      rw [hzero]
      have hlast : powR u (d + 1) * powR v 0 = powR u (d + 1) := mul_one' _
      rw [hlast]
      congr 1
      have hterm : ∀ k ≤ d + 1,
          finSum (fun j => powR u j * powR v (d + 1 - j)) k =
          finSum (fun j => powR u j * powR v (d - j)) k * v := by
        intro k hk
        induction k with
        | zero => exact (zero_mul' v).symm
        | succ m ih =>
          show finSum (fun j => powR u j * powR v (d + 1 - j)) m + powR u m * powR v (d + 1 - m) =
               (finSum (fun j => powR u j * powR v (d - j)) m + powR u m * powR v (d - m)) * v
          rw [right_distrib', ih (by omega)]
          have heq : d + 1 - m = (d - m) + 1 := by omega
          rw [heq]
          show _ + powR u m * (powR v (d - m) * v) = _ + (powR u m * powR v (d - m)) * v
          rw [RealLogField.mul_assoc]
      exact hterm (d + 1) (Nat.le_refl _)
    rw [hsplit, RealLogField.left_distrib, ← RealLogField.mul_assoc, geom_sum_identity u v (d + 1)]
    have e1 : (powR u (d + 1) - powR v (d + 1)) * v = powR u (d + 1) * v - powR v (d + 2) := by
      rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, right_distrib', neg_mul']; rfl
    have e2 : (u - v) * powR u (d + 1) = powR u (d + 2) - powR u (d + 1) * v := by
      rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, right_distrib', neg_mul',
          RealLogField.mul_comm u, RealLogField.mul_comm v]; rfl
    rw [e1, e2, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
    have hcancel : ∀ A B C : R, (A + -B) + (C + -A) = C + -B := by
      intro A B C
      rw [RealLogField.add_comm A (-B), RealLogField.add_comm C (-A),
          RealLogField.add_assoc (-B) A, ← RealLogField.add_assoc A (-A) C,
          RealLogField.add_neg_cancel, RealLogField.zero_add, RealLogField.add_comm]
    exact hcancel _ _ _

theorem geom_sum_one (u : R) (d : Nat) :
    (u - 1) * finSum (fun j => powR u j) d = powR u d - 1 := by
  have h := geom_sum_identity u 1 d
  have h1 : ∀ k, powR (1 : R) k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => show powR 1 m * 1 = 1; rw [ih, RealLogField.one_mul]
  have hsum : finSum (fun j => powR u j * powR (1 : R) (d - 1 - j)) d = finSum (fun j => powR u j) d := by
    have gen : ∀ k, finSum (fun j => powR u j * powR (1 : R) (d - 1 - j)) k = finSum (fun j => powR u j) k := by
      intro k; induction k with
      | zero => rfl
      | succ m ih =>
        show finSum _ m + powR u m * powR 1 (d - 1 - m) = finSum _ m + powR u m
        rw [ih, h1, mul_one']
    exact gen d
  rw [hsum, h1] at h
  exact h

/-- Elementary binomial coefficient and factorial on `Nat`. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_pos : ∀ n : Nat, factNat n > 0
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (by omega) (factNat_pos n)

/-- Key elementary inequality: `C(n, k) * k! ≤ n^k` for all `n, k : Nat`. -/
theorem chooseNat_mul_fact_le_pow : ∀ n k : Nat, chooseNat n k * factNat k ≤ n ^ k
  | _, 0 => by simp [chooseNat, factNat]
  | 0, k + 1 => by simp [chooseNat]
  | n + 1, k + 1 => by
    have ih1 := chooseNat_mul_fact_le_pow n k
    have ih2 := chooseNat_mul_fact_le_pow n (k + 1)
    show (chooseNat n k + chooseNat n (k + 1)) * ((k + 1) * factNat k) ≤ (n + 1) ^ (k + 1)
    have hsplit : (chooseNat n k + chooseNat n (k + 1)) * ((k + 1) * factNat k) =
                  (k + 1) * (chooseNat n k * factNat k) + chooseNat n (k + 1) * factNat (k + 1) := by
      show (chooseNat n k + chooseNat n (k + 1)) * ((k + 1) * factNat k) =
           (k + 1) * (chooseNat n k * factNat k) + chooseNat n (k + 1) * ((k + 1) * factNat k)
      grind
    rw [hsplit]
    have h1 : (k + 1) * (chooseNat n k * factNat k) + chooseNat n (k + 1) * factNat (k + 1) ≤
              (k + 1) * n ^ k + n ^ (k + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left (k + 1) ih1) ih2
    -- Prove `(k + 1) * n^k + n^(k+1) ≤ (n + 1)^(k+1)` by induction on k!
    have hbin : ∀ m : Nat, (m + 1) * n ^ m + n ^ (m + 1) ≤ (n + 1) ^ (m + 1) := by
      intro m; induction m with
      | zero => simp; omega
      | succ j ihj =>
        have hstep : (n + 1) ^ (j + 2) = (n + 1) ^ (j + 1) * (n + 1) := Nat.pow_succ _ _
        rw [hstep]
        have hmul := Nat.mul_le_mul_right (n + 1) ihj
        have hexp : ((j + 1) * n ^ j + n ^ (j + 1)) * (n + 1) =
                    (j + 2) * n ^ (j + 1) + n ^ (j + 2) + (j + 1) * n ^ j := by
          rw [Nat.pow_succ n j, Nat.pow_succ n (j + 1)]; grind
        have hgoal : (j + 2) * n ^ (j + 1) + n ^ (j + 2) ≤
                     ((j + 1) * n ^ j + n ^ (j + 1)) * (n + 1) := by
          rw [hexp]; exact Nat.le_add_right _ _
        exact Nat.le_trans hgoal hmul
    exact Nat.le_trans h1 (hbin k)

/-- Binomial theorem in `[RealLogField R]`: `(1 + t)^n = ∑_{k=0}^{n} C(n, k) * t^k`. -/
theorem binomial_one_add (t : R) :
    ∀ n : Nat, powR (1 + t) n = finSum (fun k => ofNatR (chooseNat n k) * powR t k) (n + 1)
  | 0 => by
    show (1 : R) = 0 + ofNatR 1 * 1
    have h1 : ofNatR (R := R) 1 = 1 := RealLogField.ofQ_one
    rw [RealLogField.zero_add, h1, RealLogField.one_mul]
  | n + 1 => by
    show powR (1 + t) n * (1 + t) = finSum (fun k => ofNatR (chooseNat (n + 1) k) * powR t k) (n + 2)
    rw [binomial_one_add t n, RealLogField.left_distrib, mul_one']
    -- Shift sum `finSum f (n+1) * t`
    have hshift : finSum (fun k => ofNatR (chooseNat n k) * powR t k) (n + 1) * t =
                  finSum (fun k => ofNatR (chooseNat n k) * powR t (k + 1)) (n + 1) := by
      have gen : ∀ m, finSum (fun k => ofNatR (chooseNat n k) * powR t k) m * t =
                      finSum (fun k => ofNatR (chooseNat n k) * powR t (k + 1)) m := by
        intro m; induction m with
        | zero => exact zero_mul' t
        | succ j ih =>
          show (finSum _ j + ofNatR (chooseNat n j) * powR t j) * t =
               finSum _ j + ofNatR (chooseNat n j) * (powR t j * t)
          rw [right_distrib', ih, RealLogField.mul_assoc]
      exact gen (n + 1)
    rw [hshift]
    -- Combine term-by-term via Pascal's rule `chooseNat (n+1) (k+1) = chooseNat n k + chooseNat n (k+1)`
    have hcomb : ∀ m,
        finSum (fun k => ofNatR (chooseNat n k) * powR t k) (m + 1) +
        finSum (fun k => ofNatR (chooseNat n k) * powR t (k + 1)) m =
        finSum (fun k => ofNatR (chooseNat (n + 1) k) * powR t k) (m + 1) := by
      intro m; induction m with
      | zero =>
        change (0 + ofNatR (R := R) (chooseNat n 0) * 1) + 0 = 0 + ofNatR (R := R) (chooseNat (n + 1) 0) * 1
        simp only [chooseNat]
        rw [add_zero']
      | succ j ih =>
        show (finSum (fun k => ofNatR (chooseNat n k) * powR t k) (j + 1) +
              ofNatR (chooseNat n (j + 1)) * powR t (j + 1)) +
             (finSum (fun k => ofNatR (chooseNat n k) * powR t (k + 1)) j +
              ofNatR (chooseNat n j) * powR t (j + 1)) =
             finSum (fun k => ofNatR (chooseNat (n + 1) k) * powR t k) (j + 1) +
             ofNatR (chooseNat n j + chooseNat n (j + 1)) * powR t (j + 1)
        rw [ofNatR_add, right_distrib']
        rw [← ih]
        -- Reassociate `(A + B) + (C + D) = (A + C) + (D + B)`
        have reassoc : ∀ A B C D : R, (A + B) + (C + D) = (A + C) + (D + B) := by
          intro A B C D
          rw [RealLogField.add_assoc A B, ← RealLogField.add_assoc B C D,
              RealLogField.add_comm B C, RealLogField.add_assoc C B D,
              RealLogField.add_comm B D, ← RealLogField.add_assoc A C]
        exact reassoc _ _ _ _
    -- Finish the last term `k = n + 1`: `chooseNat n (n + 1) = 0`, `chooseNat (n+1) (n+1) = chooseNat n n`
    have hchoose_gt : ∀ a b : Nat, a < b → chooseNat a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          show chooseNat a b' + chooseNat a (b' + 1) = 0
          rw [ih b' (by omega), ih (b' + 1) (by omega)]
    have hstep := hcomb n
    show finSum (fun k => ofNatR (chooseNat n k) * powR t k) (n + 1) +
         (finSum (fun k => ofNatR (chooseNat n k) * powR t (k + 1)) n +
          ofNatR (chooseNat n n) * powR t (n + 1)) =
         finSum (fun k => ofNatR (chooseNat (n + 1) k) * powR t k) (n + 1) +
         ofNatR (chooseNat (n + 1) (n + 1)) * powR t (n + 1)
    rw [← RealLogField.add_assoc, hstep]
    have hcn : chooseNat (n + 1) (n + 1) = chooseNat n n := by
      show chooseNat n n + chooseNat n (n + 1) = chooseNat n n
      rw [hchoose_gt n (n + 1) (by omega), Nat.add_zero]
    rw [hcn]

/-- Rational exponential partial sum `∑_{k=0}^{N-1} x^k / k! + 2 * x^N / N!`. -/
def expSeriesBoundQ (x : Q) (N : Nat) : Q :=
  let rec go (k : Nat) (acc : Q) : Nat → Q
    | 0 => acc + Q.ofInt 2 * Q.pow x k / Q.ofNat (factNat k)
    | fuel + 1 => go (k + 1) (acc + Q.pow x k / Q.ofNat (factNat k)) fuel
  go 0 0 N

theorem expSeries_L2_lt_two : expSeriesBoundQ L2_lo 12 < Q.ofInt 2 := by decide

theorem powR_L2_fact_tail {k : Nat} (hk : k ≥ 12) :
    powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k) ≤
    (powR (RealLogField.ofQ (R := R) L2_lo) 12 / ofNatR (factNat 12)) *
    powR (RealLogField.ofQ (R := R) (Q.frac 1 2)) (k - 12) := by
  have hL2_pos : (0 : R) < RealLogField.ofQ L2_lo := by
    rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr (by decide)
  have hL2_le_half13 : RealLogField.ofQ (R := R) L2_lo ≤ RealLogField.ofQ (Q.frac 1 2) * ofNatR 13 := by
    rw [ofNatR, ← RealLogField.ofQ_mul]
    exact RealLogField.ofQ_le_iff.mpr (by decide)
  have hrec : ∀ m : Nat,
      powR (RealLogField.ofQ (R := R) L2_lo) (12 + m) / ofNatR (factNat (12 + m)) ≤
      (powR (RealLogField.ofQ (R := R) L2_lo) 12 / ofNatR (factNat 12)) *
      powR (RealLogField.ofQ (R := R) (Q.frac 1 2)) m := by
    intro m; induction m with
    | zero =>
      show _ ≤ _ * 1
      rw [mul_one']; exact RealLogField.le_refl _
    | succ j ih =>
      have h12j : 12 + (j + 1) = (12 + j) + 1 := by omega
      rw [h12j]
      have hfpos : (0 : R) < ofNatR (factNat (12 + j)) := ofNatR_pos (factNat_pos _)
      have hnpos : (0 : R) < ofNatR (12 + j + 1) := ofNatR_pos (by omega)
      have hsplit : powR (RealLogField.ofQ (R := R) L2_lo) (12 + j + 1) / ofNatR (factNat (12 + j + 1)) =
                    (powR (RealLogField.ofQ (R := R) L2_lo) (12 + j) / ofNatR (factNat (12 + j))) *
                    (RealLogField.ofQ L2_lo / ofNatR (12 + j + 1)) := by
        show (powR _ (12 + j) * RealLogField.ofQ L2_lo) / ofNatR ((12 + j + 1) * factNat (12 + j)) = _
        rw [ofNatR_mul]
        have hne1 : ofNatR (R := R) (12 + j + 1) ≠ 0 := ne_of_gt hnpos
        have hne2 : ofNatR (R := R) (factNat (12 + j)) ≠ 0 := ne_of_gt hfpos
        have hne12 : ofNatR (R := R) (12 + j + 1) * ofNatR (factNat (12 + j)) ≠ 0 :=
          ne_of_gt (RealLogField.mul_pos hnpos hfpos)
        have hchk : ((powR (RealLogField.ofQ (R := R) L2_lo) (12 + j) / ofNatR (factNat (12 + j))) *
                     (RealLogField.ofQ L2_lo / ofNatR (12 + j + 1))) *
                    (ofNatR (12 + j + 1) * ofNatR (factNat (12 + j))) =
                    powR (RealLogField.ofQ L2_lo) (12 + j) * RealLogField.ofQ L2_lo := by
          have a1 : ∀ A B C D : R, (A * B) * (C * D) = (A * D) * (B * C) := by
            intro A B C D
            rw [RealLogField.mul_assoc, ← RealLogField.mul_assoc B C D,
                RealLogField.mul_comm (B * C) D, ← RealLogField.mul_assoc A D]
          rw [a1, mul_div_cancel' hne2, mul_div_cancel' hne1]
        have := congrArg (· * RealLogField.inv (ofNatR (12 + j + 1) * ofNatR (factNat (12 + j)))) hchk
        rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ hne12, mul_one', ← RealLogField.div_eq_mul_inv] at this
        exact this.symm
      rw [hsplit]
      have hrat : RealLogField.ofQ (R := R) L2_lo / ofNatR (12 + j + 1) ≤ RealLogField.ofQ (Q.frac 1 2) := by
        rw [div_le_iff' hnpos]
        have h13 : ofNatR (R := R) 13 ≤ ofNatR (12 + j + 1) := ofNatR_le (by omega)
        have hhalf_pos : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 2) :=
          le_of_lt' (by rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr (by decide))
        exact RealLogField.le_trans hL2_le_half13 (mul_le_mul_of_nonneg_left' hhalf_pos h13)
      have hnonneg1 : (0 : R) ≤ powR (RealLogField.ofQ (R := R) L2_lo) (12 + j) / ofNatR (factNat (12 + j)) :=
        le_of_lt' (div_pos' (powR_pos hL2_pos _) hfpos)
      have hhalf_pos : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 2) :=
        le_of_lt' (by rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr (by decide))
      have s1 := mul_le_mul_of_nonneg_left' hnonneg1 hrat
      have s2 := mul_le_mul_of_nonneg_right' hhalf_pos ih
      have s3 := RealLogField.le_trans s1 s2
      show _ ≤ (powR (RealLogField.ofQ L2_lo) 12 / ofNatR (factNat 12)) * (powR (RealLogField.ofQ (Q.frac 1 2)) j * RealLogField.ofQ (Q.frac 1 2))
      rwa [RealLogField.mul_assoc] at s3
  have hk_eq : 12 + (k - 12) = k := by omega
  have h0 := hrec (k - 12)
  rwa [hk_eq] at h0

/-- **Pure Algebraic Exponential Inequality (ZERO Axioms, ALL `d ≥ 1`):**
    `(1 + L2_lo / d)^d < 2` in ANY `[RealLogField R]`. -/
theorem one_add_L2_div_pow_lt_two {d : Nat} (hd : d ≥ 1) :
    powR (1 + RealLogField.ofQ (R := R) L2_lo / ofNatR d) d < ofNatR 2 := by
  have hd_pos : (0 : R) < ofNatR d := ofNatR_pos (by omega)
  have hd_ne : ofNatR (R := R) d ≠ 0 := ne_of_gt hd_pos
  have hL2_pos : (0 : R) < RealLogField.ofQ L2_lo := by
    rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr (by decide)
  -- Step 1: By binomial theorem and `C(d, k) * k! ≤ d^k`,
  -- `(1 + L2_lo / d)^d ≤ ∑_{k=0}^d L2_lo^k / k!`
  rw [binomial_one_add]
  have hterm_le : ∀ k, ofNatR (chooseNat d k) * powR (RealLogField.ofQ (R := R) L2_lo / ofNatR d) k ≤
                       powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k) := by
    intro k
    rw [powR_div hd_ne k]
    have hdk_pos : (0 : R) < powR (ofNatR d) k := powR_pos hd_pos k
    have hfk_pos : (0 : R) < ofNatR (factNat k) := ofNatR_pos (factNat_pos k)
    have hcf : ofNatR (R := R) (chooseNat d k) * ofNatR (factNat k) ≤ powR (ofNatR d) k := by
      rw [← ofNatR_mul, ← ofNatR_pow]
      exact ofNatR_le (chooseNat_mul_fact_le_pow d k)
    -- Multiply both sides by `L2_lo^k / (d^k * k!)`
    have hgoal : ofNatR (R := R) (chooseNat d k) / powR (ofNatR d) k ≤ 1 / ofNatR (factNat k) := by
      rw [div_le_iff' hdk_pos]
      have h1 : (1 / ofNatR (R := R) (factNat k)) * powR (ofNatR d) k =
                powR (ofNatR d) k / ofNatR (factNat k) := by
        rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul, RealLogField.mul_comm]
      rw [h1, le_div_iff' hfk_pos]
      exact hcf
    have hrearr : ofNatR (R := R) (chooseNat d k) * (powR (RealLogField.ofQ L2_lo) k / powR (ofNatR d) k) =
                  (ofNatR (chooseNat d k) / powR (ofNatR d) k) * powR (RealLogField.ofQ L2_lo) k := by
      rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
          ← RealLogField.mul_assoc, RealLogField.mul_comm (ofNatR _) (powR (RealLogField.ofQ L2_lo) k),
          RealLogField.mul_assoc, RealLogField.mul_comm (powR (RealLogField.ofQ L2_lo) k)]
    have hrearr2 : (1 / ofNatR (R := R) (factNat k)) * powR (RealLogField.ofQ L2_lo) k =
                   powR (RealLogField.ofQ L2_lo) k / ofNatR (factNat k) := by
      rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.one_mul, RealLogField.mul_comm]
    rw [hrearr, ← hrearr2]
    exact mul_le_mul_of_nonneg_right' (le_of_lt' (powR_pos hL2_pos k)) hgoal
  have hsum_le := finSum_le hterm_le (d + 1)
  -- Step 2: Bound `∑_{k=0}^{d} L2_lo^k / k! ≤ ofQ (expSeriesBoundQ L2_lo 12)`
  have hsum_nonneg : ∀ k, (0 : R) ≤ powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k) := fun k =>
    le_of_lt' (div_pos' (powR_pos hL2_pos k) (ofNatR_pos (factNat_pos k)))
  have hprefix_eq : ∀ N : Nat,
      finSum (fun k => powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k)) N +
      ofNatR 2 * (powR (RealLogField.ofQ L2_lo) N / ofNatR (factNat N)) =
      RealLogField.ofQ (expSeriesBoundQ L2_lo N) := by
    intro N
    unfold expSeriesBoundQ
    have hgo : ∀ (fuel k : Nat) (acc : Q),
        RealLogField.ofQ (R := R) (expSeriesBoundQ.go L2_lo k acc fuel) =
        RealLogField.ofQ acc +
        (finSum (fun j => powR (RealLogField.ofQ (R := R) L2_lo) j / ofNatR (factNat j)) (k + fuel) -
         finSum (fun j => powR (RealLogField.ofQ (R := R) L2_lo) j / ofNatR (factNat j)) k) +
        ofNatR 2 * (powR (RealLogField.ofQ L2_lo) (k + fuel) / ofNatR (factNat (k + fuel))) := by
      intro fuel; induction fuel with
      | zero =>
        intro k acc
        show RealLogField.ofQ (acc + Q.ofInt 2 * Q.pow L2_lo k / Q.ofNat (factNat k)) = _
        have hfnz : (Q.ofNat (factNat k)).num ≠ 0 := by
          have := factNat_pos k; show (factNat k : Int) ≠ 0; omega
        rw [Nat.add_zero, sub_self', add_zero', RealLogField.ofQ_add, ofQ_div hfnz,
            RealLogField.ofQ_mul, ofQ_pow]
        have h2 : RealLogField.ofQ (R := R) (Q.ofInt 2) = ofNatR 2 := rfl
        have hfk : RealLogField.ofQ (R := R) (Q.ofNat (factNat k)) = ofNatR (factNat k) := rfl
        have hmuldiv : (ofNatR (R := R) 2 * powR (RealLogField.ofQ L2_lo) k) / ofNatR (factNat k) =
                       ofNatR 2 * (powR (RealLogField.ofQ L2_lo) k / ofNatR (factNat k)) := by
          rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv, RealLogField.mul_assoc]
        rw [h2, hfk, hmuldiv]
      | succ m ih =>
        intro k acc
        show RealLogField.ofQ (expSeriesBoundQ.go L2_lo (k + 1) (acc + Q.pow L2_lo k / Q.ofNat (factNat k)) m) = _
        rw [ih (k + 1) _]
        have hfnz : (Q.ofNat (factNat k)).num ≠ 0 := by
          have := factNat_pos k; show (factNat k : Int) ≠ 0; omega
        have heqk : k + 1 + m = k + (m + 1) := by omega
        rw [heqk, RealLogField.ofQ_add, ofQ_div hfnz, ofQ_pow]
        have hcancel : ∀ A F S1 S0 : R, (A + F) + (S1 - (S0 + F)) = A + (S1 - S0) := by
          intro A F S1 S0
          have hneg : -(S0 + F) = -S0 + -F := by
            have h2 : (S0 + F) + (-S0 + -F) = 0 := by
              rw [RealLogField.add_assoc, ← RealLogField.add_assoc F (-S0),
                  RealLogField.add_comm F (-S0), RealLogField.add_assoc (-S0),
                  RealLogField.add_neg_cancel, add_zero', RealLogField.add_neg_cancel]
            have h3 := congrArg (-(S0 + F) + ·) h2
            rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h3
            exact h3.symm
          rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, hneg,
              RealLogField.add_assoc A F, ← RealLogField.add_assoc F S1,
              RealLogField.add_comm F S1, RealLogField.add_assoc S1 F,
              RealLogField.add_comm (-S0) (-F), ← RealLogField.add_assoc F (-F),
              RealLogField.add_neg_cancel, RealLogField.zero_add]
        show (RealLogField.ofQ acc + powR (RealLogField.ofQ L2_lo) k / ofNatR (factNat k)) +
             (finSum (fun j => powR (RealLogField.ofQ L2_lo) j / ofNatR (factNat j)) (k + (m + 1)) -
              (finSum (fun j => powR (RealLogField.ofQ L2_lo) j / ofNatR (factNat j)) k +
               powR (RealLogField.ofQ L2_lo) k / ofNatR (factNat k))) + _ = _
        rw [hcancel]
    have h0 := hgo N 0 0
    have hsub0 : finSum (fun j => powR (RealLogField.ofQ (R := R) L2_lo) j / ofNatR (factNat j)) 0 = 0 := rfl
    have hneg0 : -(0 : R) = 0 := by
      have := RealLogField.add_neg_cancel (0 : R); rwa [RealLogField.zero_add] at this
    rw [Nat.zero_add, RealLogField.ofQ_zero, RealLogField.zero_add, hsub0] at h0
    have hsub' : finSum (fun j => powR (RealLogField.ofQ (R := R) L2_lo) j / ofNatR (factNat j)) N - 0 =
                 finSum (fun j => powR (RealLogField.ofQ (R := R) L2_lo) j / ofNatR (factNat j)) N := by
      rw [RealLogField.sub_eq_add_neg, hneg0, add_zero']
    rw [hsub'] at h0
    exact h0.symm
  -- Geometric sum bound `∑_{m=0}^{M-1} (1/2)^m ≤ 2`
  have hgeom_half : ∀ M : Nat, finSum (fun m => powR (RealLogField.ofQ (R := R) (Q.frac 1 2)) m) M ≤ ofNatR 2 := by
    intro M
    have hhalf_pos : (0 : R) < RealLogField.ofQ (Q.frac 1 2) := by
      rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr (by decide)
    have hgs := geom_sum_one (RealLogField.ofQ (R := R) (Q.frac 1 2)) M
    have hneg_sub : ∀ u v : R, -(u - v) = v - u := by
      intro u v
      have h2 : (u - v) + (v - u) = 0 := by
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.add_assoc, ← RealLogField.add_assoc (-v) v, neg_add_cancel',
            RealLogField.zero_add, RealLogField.add_neg_cancel]
      have h3 := congrArg (-(u - v) + ·) h2
      rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h3
      exact h3.symm
    have hneg_gs : (1 - RealLogField.ofQ (R := R) (Q.frac 1 2)) *
                   finSum (fun m => powR (RealLogField.ofQ (R := R) (Q.frac 1 2)) m) M =
                   1 - powR (RealLogField.ofQ (R := R) (Q.frac 1 2)) M := by
      rw [← hneg_sub (RealLogField.ofQ (Q.frac 1 2)) 1, neg_mul', hgs, hneg_sub]
    have hhalf_eq : 1 - RealLogField.ofQ (R := R) (Q.frac 1 2) = RealLogField.ofQ (Q.frac 1 2) := by
      rw [← RealLogField.ofQ_one, ← ofQ_sub]; rfl
    rw [hhalf_eq] at hneg_gs
    have hle1 : RealLogField.ofQ (R := R) (Q.frac 1 2) *
                finSum (fun m => powR (RealLogField.ofQ (R := R) (Q.frac 1 2)) m) M ≤ 1 := by
      rw [hneg_gs, RealLogField.sub_eq_add_neg]
      have hp := le_of_lt' (powR_pos hhalf_pos M)
      have hn := neg_le_neg' hp
      have hneg0 : -(0 : R) = 0 := by
        have := RealLogField.add_neg_cancel (0 : R); rwa [RealLogField.zero_add] at this
      rw [hneg0] at hn
      have hadd := RealLogField.add_le_add_left hn 1
      rwa [add_zero'] at hadd
    have hmul2 := mul_le_mul_of_nonneg_left' (le_of_lt' (ofNatR_pos (by decide : 2 > 0))) hle1
    have h2half : ofNatR (R := R) 2 * RealLogField.ofQ (Q.frac 1 2) = 1 := by
      rw [ofNatR, ← RealLogField.ofQ_mul]
      exact RealLogField.ofQ_one
    rw [← RealLogField.mul_assoc, h2half, RealLogField.one_mul, mul_one'] at hmul2
    exact hmul2
  -- Combine `d + 1 ≤ 12` and `d + 1 > 12`
  have hsum_le_exp : finSum (fun k => powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k)) (d + 1) ≤
                     RealLogField.ofQ (expSeriesBoundQ L2_lo 12) := by
    rw [← hprefix_eq 12]
    by_cases hd12 : d + 1 ≤ 12
    · have hmono : ∀ a b, a ≤ b →
          finSum (fun k => powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k)) a ≤
          finSum (fun k => powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k)) b := by
        intro a b hab
        induction hab with
        | refl => exact RealLogField.le_refl _
        | @step m _ ih =>
          show finSum _ a ≤ finSum _ m + _
          have h1 := add_le_add' ih (hsum_nonneg m)
          rwa [add_zero'] at h1
      have h1 := hmono (d + 1) 12 hd12
      have h2 : (0 : R) ≤ ofNatR 2 * (powR (RealLogField.ofQ L2_lo) 12 / ofNatR (factNat 12)) :=
        RealLogField.mul_nonneg (le_of_lt' (ofNatR_pos (by decide : 2 > 0))) (hsum_nonneg 12)
      have h3 := add_le_add' h1 h2
      rwa [add_zero'] at h3
    · have hge12 : 12 ≤ d + 1 := by omega
      let M := (d + 1) - 12
      have hsplit : finSum (fun k => powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k)) (12 + M) ≤
                    finSum (fun k => powR (RealLogField.ofQ (R := R) L2_lo) k / ofNatR (factNat k)) 12 +
                    (powR (RealLogField.ofQ L2_lo) 12 / ofNatR (factNat 12)) *
                    finSum (fun m => powR (RealLogField.ofQ (R := R) (Q.frac 1 2)) m) M := by
        induction M with
        | zero =>
          show finSum _ 12 ≤ finSum _ 12 + _ * 0
          rw [mul_zero', add_zero']; exact RealLogField.le_refl _
        | succ m ih =>
          have heq : 12 + (m + 1) = (12 + m) + 1 := by omega
          rw [heq]
          show finSum _ (12 + m) + (powR _ (12 + m) / ofNatR (factNat (12 + m))) ≤
               finSum _ 12 + _ * (finSum _ m + powR _ m)
          rw [RealLogField.left_distrib, ← RealLogField.add_assoc]
          have htail := powR_L2_fact_tail (R := R) (k := 12 + m) (by omega)
          have hsub : 12 + m - 12 = m := by omega
          rw [hsub] at htail
          exact add_le_add' ih htail
      have hdm : d + 1 = 12 + M := by omega
      rw [hdm]
      have hmul := mul_le_mul_of_nonneg_left' (hsum_nonneg 12) (hgeom_half M)
      rw [RealLogField.mul_comm _ (ofNatR 2)] at hmul
      exact RealLogField.le_trans hsplit (RealLogField.add_le_add_left hmul _)
  -- Step 3: `expSeriesBoundQ L2_lo 12 < 2` by `decide`!
  have hstrict : RealLogField.ofQ (R := R) (expSeriesBoundQ L2_lo 12) < ofNatR 2 :=
    ofQ_lt_iff.mpr expSeries_L2_lt_two
  exact lt_of_le_of_lt' (RealLogField.le_trans hsum_le hsum_le_exp) hstrict

/-- **Sharp Telescoping Upper Bound (ZERO Axioms):**
    For ALL `d ≥ 1` and ALL `u > 0` with `u^d < 2`,
    `∑_{j=0}^{d-1} u^j < d / L2_lo`. -/
theorem telescoping_sum_bound {d : Nat} (hd : d ≥ 1) {u : R} (hu : 0 < u) (hud : powR u d < ofNatR 2) :
    finSum (fun j => powR u j) d < ofNatR d / RealLogField.ofQ L2_lo := by
  have hL2_pos : (0 : R) < RealLogField.ofQ L2_lo := by
    rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr (by decide)
  have hL2_lt1 : RealLogField.ofQ (R := R) L2_lo < 1 := by
    rw [← RealLogField.ofQ_one]; exact ofQ_lt_iff.mpr (by decide)
  have hd_pos : (0 : R) < ofNatR d := ofNatR_pos (by omega)
  let r : R := 1 + RealLogField.ofQ L2_lo / ofNatR d
  have hr_sub : r - 1 = RealLogField.ofQ L2_lo / ofNatR d := by
    change (1 + RealLogField.ofQ L2_lo / ofNatR d) - 1 = _
    rw [RealLogField.sub_eq_add_neg, RealLogField.add_comm 1, RealLogField.add_assoc,
        RealLogField.add_neg_cancel, add_zero']
  have hr_gt1 : (1 : R) < r := by
    apply lt_of_sub_pos; rw [hr_sub]; exact div_pos' hL2_pos hd_pos
  have h2sub1 : ofNatR (R := R) 2 - 1 = 1 := by
    rw [ofNatR, ← RealLogField.ofQ_one, ← ofQ_sub]; rfl
  have hinv_eq : 1 / (r - 1) = ofNatR d / RealLogField.ofQ L2_lo := by
    rw [hr_sub]
    have hne : RealLogField.ofQ (R := R) L2_lo / ofNatR d ≠ 0 := ne_of_gt (div_pos' hL2_pos hd_pos)
    have hchk : (ofNatR (R := R) d / RealLogField.ofQ L2_lo) * (RealLogField.ofQ L2_lo / ofNatR d) = 1 := by
      rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]
      have a1 : ∀ A B C D : R, (A * B) * (C * D) = (A * D) * (C * B) := by
        intro A B C D
        rw [RealLogField.mul_assoc A B, ← RealLogField.mul_assoc B C D,
            RealLogField.mul_comm B C, RealLogField.mul_assoc C B D,
            RealLogField.mul_comm B D, ← RealLogField.mul_assoc C D B,
            RealLogField.mul_comm C D, RealLogField.mul_assoc D C B, ← RealLogField.mul_assoc A D]
      rw [a1, RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos),
          RealLogField.mul_inv_cancel _ (ne_of_gt hL2_pos), RealLogField.one_mul]
    have := congrArg (· * RealLogField.inv (RealLogField.ofQ L2_lo / ofNatR d)) hchk
    rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ hne, mul_one',
        ← RealLogField.div_eq_mul_inv] at this
    exact this.symm
  rcases RealLogField.le_total u r with hur | hru
  · -- Case 1: `u ≤ r = 1 + L2_lo / d`
    have hsum_le : finSum (fun j => powR u j) d ≤ finSum (fun j => powR r j) d :=
      finSum_le (fun j => powR_le_powR (le_of_lt' hu) hur j) d
    have hgs := geom_sum_one r d
    have hrd_lt : powR r d < ofNatR 2 := one_add_L2_div_pow_lt_two hd
    have hrd_sub : powR r d - 1 < 1 := by
      have h1 := add_lt_add_right' hrd_lt (-1)
      rw [← RealLogField.sub_eq_add_neg, ← RealLogField.sub_eq_add_neg, h2sub1] at h1
      exact h1
    have hmul_lt : (r - 1) * finSum (fun j => powR r j) d < 1 := by
      rw [hgs]; exact hrd_sub
    have hr_sub_pos : (0 : R) < r - 1 := sub_pos_of_lt hr_gt1
    have hsum_r_lt : finSum (fun j => powR r j) d < 1 / (r - 1) := by
      rw [lt_div_iff' hr_sub_pos, RealLogField.mul_comm]
      exact hmul_lt
    rw [hinv_eq] at hsum_r_lt
    exact lt_of_le_of_lt' hsum_le hsum_r_lt
  · -- Case 2: `u ≥ r > 1` (with `u^d < 2`)
    have hu_gt1 : (1 : R) < u := lt_of_lt_of_le' hr_gt1 hru
    have hu_sub_ge : r - 1 ≤ u - 1 := by
      rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
      exact add_le_add_right' hru (-1)
    have hr_sub_pos : (0 : R) < r - 1 := sub_pos_of_lt hr_gt1
    have hgs := geom_sum_one u d
    have hud_sub : powR u d - 1 < 1 := by
      have h1 := add_lt_add_right' hud (-1)
      rw [← RealLogField.sub_eq_add_neg, ← RealLogField.sub_eq_add_neg, h2sub1] at h1
      exact h1
    have hsum_nonneg : (0 : R) ≤ finSum (fun j => powR u j) d := by
      have : ∀ k, (0 : R) ≤ finSum (fun j => powR u j) k := by
        intro k; induction k with
        | zero => exact RealLogField.le_refl 0
        | succ m ih =>
          have h1 := add_le_add' ih (le_of_lt' (powR_pos hu m))
          rwa [add_zero'] at h1
      exact this d
    have h1 : (r - 1) * finSum (fun j => powR u j) d ≤ (u - 1) * finSum (fun j => powR u j) d :=
      mul_le_mul_of_nonneg_right' hsum_nonneg hu_sub_ge
    have h2 : (r - 1) * finSum (fun j => powR u j) d < 1 := by
      rw [hgs] at h1; exact lt_of_le_of_lt' h1 hud_sub
    have h3 : finSum (fun j => powR u j) d < 1 / (r - 1) := by
      rw [lt_div_iff' hr_sub_pos, RealLogField.mul_comm]; exact h2
    rwa [hinv_eq] at h3

/-- **Complete Algebraic Dichotomy & Irrationality-Measure Bridge (`BLUEPRINT_003.md` Section 2.1):**
    From a primitive balanced power-form lower bound (`log A_+ ≥ δ log M - κ log rad(ab) - C_exp`
    whenever `2 A_+ < M`), derives BOTH:
    1. The full power-form lower bound for ALL coprime `x, y ≥ 1` with `a x^d ≠ b y^d`:
       `|a x^d - b y^d| ≥ c_d * rad(ab)^{-κ} * max(a x^d, b y^d)^δ`
    2. The full effective irrationality measure for ALL `x : Int`, `y ≥ 1` (arbitrary sign,
       NOT necessarily coprime!) whenever `(b/a)^{1/d} ∉ ℚ`:
       `|(b/a)^{1/d} - x/y| > C_d * (ab)^{-K_d} * y^{-μ_d}`,
       where `c_d = exp(-C_exp) ≤ 1/2`, `C_d = (L2_lo / d) * c_d`,
       `K_d = κ + max(1/d, 1 - 1/d - δ)`, `μ_d = d * (1 - δ)`. -/
theorem power_form_from_primitive_log {d a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    {δ κ C_exp : Q}
    (_hδ0 : (0 : Q) < δ) (hδ1 : δ < 1) (hκ0 : (0 : Q) ≤ κ) (hC2 : L2_hi ≤ C_exp)
    (hprim : ∀ (Ap Bp Cp : Nat),
      Ap > 0 → Bp > 0 → Cp > 0 →
      (∃ g x y : Nat, g > 0 ∧ g ∣ a * b ∧ x > 0 ∧ y > 0 ∧ Nat.gcd x y = 1 ∧
        g * Bp = a * x ^ d ∧ g * Cp = b * y ^ d ∧
        Ap = ((Bp : Int) - (Cp : Int)).natAbs) →
      Nat.gcd Bp Cp = 1 → Nat.gcd Ap Bp = 1 → Nat.gcd Ap Cp = 1 →
      2 * Ap < max Bp Cp →
      RealLogField.ofQ (R := R) δ * RealLogField.log (ofNatR (max Bp Cp)) -
        RealLogField.ofQ κ * RealLogField.log (ofNatR (rad (a * b))) -
        RealLogField.ofQ C_exp ≤ RealLogField.log (ofNatR Ap))
    {x y : Nat} (hx : x ≥ 1) (hy : y ≥ 1) (hcop : Nat.gcd x y = 1) (hne : a * x ^ d ≠ b * y ^ d) :
    RealLogField.exp (-(RealLogField.ofQ (R := R) C_exp)) *
      rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ κ)) *
      rpow (ofNatR (max (a * x ^ d) (b * y ^ d))) (RealLogField.ofQ δ) ≤
    ofNatR ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs := by
  have hab_pos : a * b > 0 := Nat.mul_pos (by omega) (by omega)
  have hrad_pos : rad (a * b) > 0 := rad_pos hab_pos
  have hXpos : a * x ^ d > 0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hYpos : b * y ^ d > 0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hMpos : max (a * x ^ d) (b * y ^ d) > 0 := by omega
  have hDiff_pos : ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs > 0 := by
    have hne_int : ((a * x ^ d : Nat) : Int) ≠ ((b * y ^ d : Nat) : Int) := fun h => hne (Int.ofNat.inj h)
    have hc1 : ((a * x ^ d : Nat) : Int) = (a : Int) * (x : Int) ^ d := by
      rw [Int.natCast_mul, Int.natCast_pow]
    have hc2 : ((b * y ^ d : Nat) : Int) = (b : Int) * (y : Int) ^ d := by
      rw [Int.natCast_mul, Int.natCast_pow]
    omega
  rcases primitive_pos_reduction (by omega : a > 0) (by omega : b > 0) (by omega : x > 0) (by omega : y > 0) hcop hne with
    ⟨g, Ap, Bp, Cp, hg_pos, hg_ab, hAp_pos, hBp_pos, hCp_pos, hBp, hCp, hAp, hAp_def, hBC, hAB, hAC⟩
  have hM_eq : max (a * x ^ d) (b * y ^ d) = g * max Bp Cp := by
    rw [← hBp, ← hCp]
    by_cases hle : Bp ≤ Cp
    · have : g * Bp ≤ g * Cp := Nat.mul_le_mul_left g hle
      simp [Nat.max_eq_right hle, Nat.max_eq_right this]
    · have hle' : Cp ≤ Bp := by omega
      have : g * Cp ≤ g * Bp := Nat.mul_le_mul_left g hle'
      simp [Nat.max_eq_left hle', Nat.max_eq_left this]
  have hM0_pos : max Bp Cp > 0 := by omega
  have hlog_nonneg_of_ge1 : ∀ n : Nat, n ≥ 1 → (0 : R) ≤ RealLogField.log (ofNatR n) := by
    intro n hn
    rw [← RealLogField.log_one]
    exact RealLogField.log_mono RealLogField.zero_lt_one (by
      have : (1 : R) = ofNatR 1 := RealLogField.ofQ_one.symm
      rw [this]; exact ofNatR_le hn)
  -- Step 1: Primitive log inequality (combining balanced & trivial regimes)
  have hlog_prim :
      RealLogField.ofQ (R := R) δ * RealLogField.log (ofNatR (max Bp Cp)) -
        RealLogField.ofQ κ * RealLogField.log (ofNatR (rad (a * b))) -
        RealLogField.ofQ C_exp ≤ RealLogField.log (ofNatR Ap) := by
    by_cases hbal : 2 * Ap < max Bp Cp
    · exact hprim Ap Bp Cp hAp_pos hBp_pos hCp_pos
        ⟨g, x, y, hg_pos, hg_ab, by omega, by omega, hcop, hBp, hCp, hAp_def⟩ hBC hAB hAC hbal
    · have h2Ap : max Bp Cp ≤ 2 * Ap := by omega
      have hlog_le : RealLogField.log (ofNatR (R := R) (max Bp Cp)) ≤
                     RealLogField.log (ofNatR 2) + RealLogField.log (ofNatR Ap) := by
        rw [← RealLogField.log_mul (ofNatR_pos (by decide : 2 > 0)) (ofNatR_pos hAp_pos), ← ofNatR_mul]
        exact RealLogField.log_mono (ofNatR_pos hM0_pos) (ofNatR_le h2Ap)
      have hlogM_nonneg : (0 : R) ≤ RealLogField.log (ofNatR (max Bp Cp)) := hlog_nonneg_of_ge1 _ (by omega)
      have hδM : RealLogField.ofQ (R := R) δ * RealLogField.log (ofNatR (max Bp Cp)) ≤
                 RealLogField.log (ofNatR (max Bp Cp)) := by
        have h1 : RealLogField.ofQ (R := R) δ ≤ 1 := by
          rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (Q.le_of_lt hδ1)
        have h2 := mul_le_mul_of_nonneg_right' hlogM_nonneg h1
        rwa [RealLogField.one_mul] at h2
      have hlog2_le : RealLogField.log (ofNatR (R := R) 2) ≤ RealLogField.ofQ C_exp :=
        RealLogField.le_trans RealLogField.log_L2_bounds.2 (RealLogField.ofQ_le_iff.mpr hC2)
      have hκ_nonneg : (0 : R) ≤ RealLogField.ofQ κ * RealLogField.log (ofNatR (rad (a * b))) :=
        RealLogField.mul_nonneg (by rw [← RealLogField.ofQ_zero]; exact RealLogField.ofQ_le_iff.mpr hκ0)
          (hlog_nonneg_of_ge1 _ (by omega))
      have hstep1 : RealLogField.ofQ (R := R) δ * RealLogField.log (ofNatR (max Bp Cp)) -
                    RealLogField.ofQ C_exp ≤ RealLogField.log (ofNatR Ap) := by
        rw [RealLogField.sub_eq_add_neg]
        have h1 := RealLogField.le_trans hδM hlog_le
        have h2 := RealLogField.le_trans h1 (add_le_add_right' hlog2_le _)
        have h3 := add_le_add_right' h2 (-(RealLogField.ofQ C_exp))
        have e1 : (RealLogField.ofQ (R := R) C_exp + RealLogField.log (ofNatR Ap)) + -(RealLogField.ofQ C_exp) =
                  RealLogField.log (ofNatR Ap) := by
          rw [RealLogField.add_comm (RealLogField.ofQ C_exp), RealLogField.add_assoc,
              RealLogField.add_neg_cancel, add_zero']
        rwa [e1] at h3
      have hstep2 : RealLogField.ofQ (R := R) δ * RealLogField.log (ofNatR (max Bp Cp)) -
                    RealLogField.ofQ κ * RealLogField.log (ofNatR (rad (a * b))) -
                    RealLogField.ofQ C_exp ≤
                    RealLogField.ofQ (R := R) δ * RealLogField.log (ofNatR (max Bp Cp)) -
                    RealLogField.ofQ C_exp := by
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
        have hn : -(RealLogField.ofQ (R := R) κ * RealLogField.log (ofNatR (rad (a * b)))) ≤ 0 := by
          have := neg_le_neg' hκ_nonneg
          have hneg0 : -(0 : R) = 0 := by
            have := RealLogField.add_neg_cancel (0 : R); rwa [RealLogField.zero_add] at this
          rwa [hneg0] at this
        have h1 := RealLogField.add_le_add_left hn (RealLogField.ofQ (R := R) δ * RealLogField.log (ofNatR (max Bp Cp)))
        rw [add_zero'] at h1
        exact add_le_add_right' h1 (-(RealLogField.ofQ C_exp))
      exact RealLogField.le_trans hstep2 hstep1
  -- Step 2: Lift from `(Ap, max Bp Cp)` to `(g * Ap, g * max Bp Cp)` using `g ≥ 1` and `δ < 1`
  have hlog_g_nonneg : (0 : R) ≤ RealLogField.log (ofNatR g) := hlog_nonneg_of_ge1 g (by omega)
  have hδg : RealLogField.ofQ (R := R) δ * RealLogField.log (ofNatR g) ≤ RealLogField.log (ofNatR g) := by
    have h1 : RealLogField.ofQ (R := R) δ ≤ 1 := by
      rw [← RealLogField.ofQ_one]; exact RealLogField.ofQ_le_iff.mpr (Q.le_of_lt hδ1)
    have h2 := mul_le_mul_of_nonneg_right' hlog_g_nonneg h1
    rwa [RealLogField.one_mul] at h2
  have hlog_full :
      -(RealLogField.ofQ (R := R) C_exp) +
      (-(RealLogField.ofQ κ) * RealLogField.log (ofNatR (rad (a * b)))) +
      RealLogField.ofQ δ * RealLogField.log (ofNatR (max (a * x ^ d) (b * y ^ d))) ≤
      RealLogField.log (ofNatR ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs) := by
    rw [hM_eq, ← hAp, ofNatR_mul, ofNatR_mul,
        RealLogField.log_mul (ofNatR_pos hg_pos) (ofNatR_pos hM0_pos),
        RealLogField.log_mul (ofNatR_pos hg_pos) (ofNatR_pos hAp_pos),
        RealLogField.left_distrib]
    have hcomb := add_le_add' hδg hlog_prim
    have hrearr :
        -(RealLogField.ofQ (R := R) C_exp) +
        (-(RealLogField.ofQ κ) * RealLogField.log (ofNatR (rad (a * b)))) +
        (RealLogField.ofQ δ * RealLogField.log (ofNatR g) +
         RealLogField.ofQ δ * RealLogField.log (ofNatR (max Bp Cp))) =
        RealLogField.ofQ δ * RealLogField.log (ofNatR g) +
        (RealLogField.ofQ δ * RealLogField.log (ofNatR (max Bp Cp)) -
         RealLogField.ofQ κ * RealLogField.log (ofNatR (rad (a * b))) -
         RealLogField.ofQ C_exp) := by
      rw [neg_mul', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
      have perm : ∀ A B C D : R, (A + B) + (C + D) = C + ((D + B) + A) := by
        intro A B C D
        rw [RealLogField.add_comm A B, RealLogField.add_comm (B + A),
            RealLogField.add_assoc C D, ← RealLogField.add_assoc D B A]
      exact perm _ _ _ _
    rw [hrearr]
    exact hcomb
  -- Step 3: Exponentiate!
  have hexp := RealLogField.exp_mono hlog_full
  rw [RealLogField.exp_add, RealLogField.exp_add, RealLogField.exp_log (ofNatR_pos hDiff_pos)] at hexp
  exact hexp

/-- **Uniform Effective Irrationality Measure Bridge (`BLUEPRINT_003.md` Section 2.1):**
    From the power-form lower bound for coprime positive `(x', y')`, proves the sharp
    effective irrationality measure for EVERY `x : Int`, `y : Nat` (`y ≥ 1`, arbitrary sign,
    NOT necessarily coprime!) whenever `(b/a)^{1/d} ∉ ℚ`:
      `C_d * (ab)^{-K_d} * y^{-μ_d} < |α - x/y|`. -/
theorem irrationality_measure_from_power_form {d a b : Nat} (hd : d ≥ 1) (ha : a ≥ 1) (hb : b ≥ 1)
    {α : R} (hα_pos : 0 < α) (hα_root : ofNatR a * powR α d = ofNatR b)
    (hirr : ∀ p q : Nat, q ≥ 1 → a * p ^ d ≠ b * q ^ d)
    {δ κ C_exp : Q}
    (hδ0 : (0 : Q) < δ) (hδ1 : δ < 1) (hκ0 : (0 : Q) ≤ κ) (hC2 : L2_hi ≤ C_exp)
    (hpow : ∀ {x y : Nat}, x ≥ 1 → y ≥ 1 → Nat.gcd x y = 1 → a * x ^ d ≠ b * y ^ d →
      RealLogField.exp (-(RealLogField.ofQ (R := R) C_exp)) *
        rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ κ)) *
        rpow (ofNatR (max (a * x ^ d) (b * y ^ d))) (RealLogField.ofQ δ) ≤
      ofNatR ((a * x ^ d : Int) - (b * y ^ d : Int)).natAbs)
    (x : Int) (y : Nat) (hy : y ≥ 1) :
    let K_d : Q := κ + Q.max (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ)
    let μ_d : Q := Q.ofNat d * (1 - δ)
    ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp))) *
      rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_d)) *
      rpow (ofNatR y) (-(RealLogField.ofQ μ_d)) <
    absVal (α - ofIntR x / ofNatR y) := by
  intro K_d μ_d
  have hd_pos : (0 : R) < ofNatR d := ofNatR_pos (by omega)
  have ha_pos : (0 : R) < ofNatR a := ofNatR_pos (by omega)
  have hb_pos : (0 : R) < ofNatR b := ofNatR_pos (by omega)
  have hab_pos : (0 : R) < ofNatR (a * b) := ofNatR_pos (Nat.mul_pos (by omega) (by omega))
  have hy_pos : (0 : R) < ofNatR y := ofNatR_pos (by omega)
  have hL2_pos : (0 : R) < RealLogField.ofQ L2_lo := by
    rw [← RealLogField.ofQ_zero]; exact ofQ_lt_iff.mpr (by decide)
  have hL2_lt1 : RealLogField.ofQ (R := R) L2_lo < 1 := by
    rw [← RealLogField.ofQ_one]; exact ofQ_lt_iff.mpr (by decide)
  have hlog_nonneg_of_ge1 : ∀ n : Nat, n ≥ 1 → (0 : R) ≤ RealLogField.log (ofNatR n) := by
    intro n hn
    rw [← RealLogField.log_one]
    exact RealLogField.log_mono RealLogField.zero_lt_one (by
      have : (1 : R) = ofNatR 1 := RealLogField.ofQ_one.symm
      rw [this]; exact ofNatR_le hn)
  -- Helper 1: `exp(-C_exp) ≤ 1/2`
  have hexp_le_half : RealLogField.exp (-(RealLogField.ofQ (R := R) C_exp)) ≤ 1 / ofNatR 2 := by
    have hlog2_le : RealLogField.log (ofNatR (R := R) 2) ≤ RealLogField.ofQ C_exp :=
      RealLogField.le_trans RealLogField.log_L2_bounds.2 (RealLogField.ofQ_le_iff.mpr hC2)
    have h1 := RealLogField.exp_mono (neg_le_neg' hlog2_le)
    rw [exp_neg (RealLogField.log (ofNatR (R := R) 2)),
        RealLogField.exp_log (ofNatR_pos (by decide : 2 > 0))] at h1
    rw [RealLogField.div_eq_mul_inv, RealLogField.one_mul]
    exact h1
  -- Helper 1b: `ofQ_eq_of_cross`
  have ofQ_eq_of_cross : ∀ {p q : Q}, p.num * (q.den : Int) = q.num * (p.den : Int) →
      RealLogField.ofQ (R := R) p = RealLogField.ofQ q := fun h =>
    RealLogField.le_antisymm (RealLogField.ofQ_le_iff.mpr (Int.le_of_eq h))
                             (RealLogField.ofQ_le_iff.mpr (Int.le_of_eq h.symm))
  have hinv_d : RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) * ofNatR d = 1 := by
    rw [ofNatR, ← RealLogField.ofQ_mul, ← RealLogField.ofQ_one]
    apply ofQ_eq_of_cross
    have hm := Q.mul_spec (Q.frac 1 d (by omega)) (Q.ofNat d)
    have hf := Q.mk'_spec 1 d (by omega)
    have hfd : ((Q.frac 1 d (by omega)).den : Int) > 0 := Q.den_pos_int _
    have hmul : (Q.frac 1 d (by omega) * Q.ofNat d).num * ((Q.frac 1 d (by omega)).den : Int) =
                ((Q.frac 1 d (by omega) * Q.ofNat d).den : Int) * ((Q.frac 1 d (by omega)).den : Int) := by
      have hden1 : (Q.ofNat d).den = 1 := rfl
      have hnum1 : (Q.ofNat d).num = (d : Int) := rfl
      rw [hden1, hnum1, Nat.mul_one] at hm
      have h2 : (Q.frac 1 d (by omega)).num * (d : Int) = 1 * ((Q.frac 1 d (by omega)).den : Int) := hf
      rw [h2] at hm
      grind
    have hcancel := Int.eq_of_mul_eq_mul_right (by omega : ((Q.frac 1 d (by omega)).den : Int) ≠ 0) hmul
    show (Q.frac 1 d (by omega) * Q.ofNat d).num * (1 : Nat) =
         (1 : Int) * ((Q.frac 1 d (by omega) * Q.ofNat d).den : Int)
    omega
  -- Helper 2: `log α = (1/d) * (log b - log a)`
  have hlog_α : RealLogField.log α = RealLogField.ofQ (Q.frac 1 d (by omega)) *
      (RealLogField.log (ofNatR b) - RealLogField.log (ofNatR a)) := by
    have h1 := congrArg RealLogField.log hα_root
    rw [RealLogField.log_mul ha_pos (powR_pos hα_pos d), log_powR hα_pos d] at h1
    have h2 : ofNatR (R := R) d * RealLogField.log α = RealLogField.log (ofNatR b) - RealLogField.log (ofNatR a) := by
      have := congrArg (· - RealLogField.log (ofNatR a)) h1
      rw [RealLogField.add_comm (RealLogField.log (ofNatR a)), add_neg_cancel_right'] at this
      exact this
    have h3 := congrArg (RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) * ·) h2
    rw [← RealLogField.mul_assoc, hinv_d, RealLogField.one_mul] at h3
    exact h3
  -- Helper 3: `0 < 1/d ≤ K_d`, `0 < μ_d`, `(ab)^{-K_d} ≤ α`, `y^{-μ_d} ≤ 1`
  have h1d_pos : (0 : R) < RealLogField.ofQ (Q.frac 1 d (by omega)) := by
    have h1 : RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) = 1 / ofNatR d := by
      have := congrArg (· * RealLogField.inv (ofNatR d)) hinv_d
      rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos),
          mul_one', ← RealLogField.div_eq_mul_inv] at this
      exact this
    rw [h1]
    exact div_pos' RealLogField.zero_lt_one hd_pos
  have h1d_le_Kd : RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) ≤ RealLogField.ofQ K_d := by
    show RealLogField.ofQ (Q.frac 1 d (by omega)) ≤ RealLogField.ofQ (κ + Q.max (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ))
    rw [RealLogField.ofQ_add]
    have hκR : (0 : R) ≤ RealLogField.ofQ κ := by
      rw [← RealLogField.ofQ_zero]; exact RealLogField.ofQ_le_iff.mpr hκ0
    have hmaxR : RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) ≤
                 RealLogField.ofQ (Q.max (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ)) :=
      RealLogField.ofQ_le_iff.mpr (Q.le_max_left _ _)
    have hadd := add_le_add' hκR hmaxR
    rwa [RealLogField.zero_add] at hadd
  have hμ_pos : (0 : R) < RealLogField.ofQ μ_d := by
    show (0 : R) < RealLogField.ofQ (Q.ofNat d * (1 - δ))
    rw [RealLogField.ofQ_mul, ofQ_sub, RealLogField.ofQ_one]
    have h1δ : (0 : R) < 1 - RealLogField.ofQ δ :=
      sub_pos_of_lt (by rw [← RealLogField.ofQ_one]; exact ofQ_lt_iff.mpr hδ1)
    exact RealLogField.mul_pos hd_pos h1δ
  have hab_Kd_le_α : rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_d)) ≤ α := by
    rw [← RealLogField.exp_log hα_pos]
    unfold rpow
    apply RealLogField.exp_mono
    rw [hlog_α, ofNatR_mul, RealLogField.log_mul ha_pos hb_pos]
    have hloga : (0 : R) ≤ RealLogField.log (ofNatR a) := hlog_nonneg_of_ge1 a ha
    have hlogb : (0 : R) ≤ RealLogField.log (ofNatR b) := hlog_nonneg_of_ge1 b hb
    have hlogab : (0 : R) ≤ RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b) := by
      have := add_le_add' hloga hlogb; rwa [add_zero'] at this
    have hstep1 : -(RealLogField.ofQ (R := R) K_d) * (RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b)) ≤
                  -(RealLogField.ofQ (Q.frac 1 d (by omega))) * (RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b)) :=
      mul_le_mul_of_nonneg_right' hlogab (neg_le_neg' h1d_le_Kd)
    have hstep2 : -(RealLogField.ofQ (R := R) (Q.frac 1 d (by omega))) * (RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b)) ≤
                  RealLogField.ofQ (Q.frac 1 d (by omega)) * (RealLogField.log (ofNatR b) - RealLogField.log (ofNatR a)) := by
      rw [neg_mul', RealLogField.left_distrib, RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg']
      have hneg_add : ∀ u v : R, -(u + v) = -u + -v := by
        intro u v
        have h : (u + v) + (-u + -v) = 0 := by
          rw [RealLogField.add_assoc, ← RealLogField.add_assoc v (-u),
              RealLogField.add_comm v (-u), RealLogField.add_assoc (-u),
              RealLogField.add_neg_cancel, add_zero', RealLogField.add_neg_cancel]
        have h2 := congrArg (-(u + v) + ·) h
        rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h2
        exact h2.symm
      rw [hneg_add, RealLogField.add_comm (-(RealLogField.ofQ (Q.frac 1 d (by omega)) * RealLogField.log (ofNatR a)))]
      have hnb : -(RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) * RealLogField.log (ofNatR b)) ≤
                 RealLogField.ofQ (Q.frac 1 d (by omega)) * RealLogField.log (ofNatR b) := by
        have hp : (0 : R) ≤ RealLogField.ofQ (Q.frac 1 d (by omega)) * RealLogField.log (ofNatR b) :=
          RealLogField.mul_nonneg (le_of_lt' h1d_pos) hlogb
        have hn := neg_le_neg' hp
        have hneg0 : -(0 : R) = 0 := by
          have := RealLogField.add_neg_cancel (0 : R); rwa [RealLogField.zero_add] at this
        rw [hneg0] at hn
        exact RealLogField.le_trans hn hp
      exact add_le_add_right' hnb _
    exact RealLogField.le_trans hstep1 hstep2
  have hy_μ_le_one : ∀ y' : Nat, y' ≥ 1 → rpow (ofNatR (R := R) y') (-(RealLogField.ofQ μ_d)) ≤ 1 := by
    intro y' hy'
    unfold rpow
    have hlog_y : (0 : R) ≤ RealLogField.log (ofNatR y') := hlog_nonneg_of_ge1 y' hy'
    have hnμ : -(RealLogField.ofQ (R := R) μ_d) ≤ 0 := by
      have := neg_le_neg' (le_of_lt' hμ_pos)
      have hneg0 : -(0 : R) = 0 := by
        have := RealLogField.add_neg_cancel (0 : R); rwa [RealLogField.zero_add] at this
      rwa [hneg0] at this
    have hprod : -(RealLogField.ofQ (R := R) μ_d) * RealLogField.log (ofNatR y') ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_right' hlog_y hnμ
      rwa [zero_mul'] at h1
    have h1 := RealLogField.exp_mono hprod
    have hexp0 : RealLogField.exp (R := R) 0 = 1 := by
      rw [← RealLogField.log_one, RealLogField.exp_log RealLogField.zero_lt_one]
    rwa [hexp0] at h1
  -- Helper 4: Trivial bound `LHS ≤ (L2_lo / (2 * d)) * α`
  have hLHS_le_triv : ∀ y' : Nat, y' ≥ 1 →
      ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp))) *
        rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_d)) *
        rpow (ofNatR y') (-(RealLogField.ofQ μ_d)) ≤
      (RealLogField.ofQ L2_lo / (ofNatR 2 * ofNatR d)) * α := by
    intro y' hy'
    have hC_pos : (0 : R) < (RealLogField.ofQ L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp)) :=
      RealLogField.mul_pos (div_pos' hL2_pos hd_pos) (RealLogField.exp_pos _)
    have hC_le : (RealLogField.ofQ (R := R) L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp)) ≤
                 RealLogField.ofQ L2_lo / (ofNatR 2 * ofNatR d) := by
      have h1 := mul_le_mul_of_nonneg_left' (le_of_lt' (div_pos' hL2_pos hd_pos)) hexp_le_half
      have heq : (RealLogField.ofQ (R := R) L2_lo / ofNatR d) * (1 / ofNatR 2) =
                 RealLogField.ofQ L2_lo / (ofNatR 2 * ofNatR d) := by
        have h2d_pos : (0 : R) < ofNatR 2 * ofNatR d :=
          RealLogField.mul_pos (ofNatR_pos (by decide : 2 > 0)) hd_pos
        have hchk : ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) * (1 / ofNatR 2)) * (ofNatR 2 * ofNatR d) =
                    RealLogField.ofQ L2_lo := by
          have a1 : ∀ A B C D : R, (A * B) * (C * D) = (A * D) * (B * C) := by
            intro A B C D
            rw [RealLogField.mul_assoc, ← RealLogField.mul_assoc B C D,
                RealLogField.mul_comm (B * C) D, ← RealLogField.mul_assoc A D]
          rw [a1, mul_div_cancel' (ne_of_gt hd_pos),
              mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 2 > 0))), mul_one']
        have := congrArg (· * RealLogField.inv (ofNatR 2 * ofNatR d)) hchk
        rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt h2d_pos),
            mul_one', ← RealLogField.div_eq_mul_inv] at this
        exact this
      rwa [heq] at h1
    have hstep1 := mul_le_mul_of_nonneg_left'
      (le_of_lt' (RealLogField.mul_pos hC_pos (rpow_pos (ofNatR (a * b)) (-(RealLogField.ofQ K_d))))) (hy_μ_le_one y' hy')
    rw [mul_one'] at hstep1
    have hstep2 := mul_le_mul_of_nonneg_right' (le_of_lt' (rpow_pos (ofNatR (a * b)) (-(RealLogField.ofQ K_d)))) hC_le
    have hstep3 := mul_le_mul_of_nonneg_left'
      (le_of_lt' (div_pos' hL2_pos (RealLogField.mul_pos (ofNatR_pos (by decide : 2 > 0)) hd_pos))) hab_Kd_le_α
    exact RealLogField.le_trans hstep1 (RealLogField.le_trans hstep2 hstep3)
  -- Case split on sign of `x`!
  by_cases hx_pos : x > 0
  · -- Positive case `x ≥ 1`: reduce `(x.natAbs, y)` to coprime `(x', y')`
    let xn := x.natAbs
    have hxn_pos : xn ≥ 1 := by omega
    have hx_eq : ofIntR (R := R) x = ofNatR xn := by
      unfold ofIntR ofNatR
      apply ofQ_eq_of_cross
      show x * 1 = (xn : Int) * 1
      omega
    let h := Nat.gcd xn y
    have hh_pos : h > 0 := Nat.gcd_pos_of_pos_left y (by omega)
    let x' := xn / h
    let y' := y / h
    have hx'h : h * x' = xn := Nat.mul_div_cancel' (Nat.gcd_dvd_left xn y)
    have hy'h : h * y' = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right xn y)
    have hx'_pos : x' ≥ 1 := by
      by_cases h0 : x' = 0
      · rw [h0, Nat.mul_zero] at hx'h; omega
      · exact Nat.pos_of_ne_zero h0
    have hy'_pos : y' ≥ 1 := by
      by_cases h0 : y' = 0
      · rw [h0, Nat.mul_zero] at hy'h; omega
      · exact Nat.pos_of_ne_zero h0
    have hcop' : Nat.gcd x' y' = 1 := nat_gcd_div_eq_one hh_pos
    have hy'_le_y : y' ≤ y := Nat.div_le_self y h
    have hfrac_eq : ofIntR (R := R) x / ofNatR y = ofNatR x' / ofNatR y' := by
      rw [hx_eq, ← hx'h, ← hy'h, ofNatR_mul, ofNatR_mul]
      have hy'R : ofNatR (R := R) y' ≠ 0 := ne_of_gt (ofNatR_pos (by omega))
      have hhy'R : ofNatR (R := R) h * ofNatR y' ≠ 0 :=
        ne_of_gt (RealLogField.mul_pos (ofNatR_pos hh_pos) (ofNatR_pos (by omega)))
      have hchk : (ofNatR (R := R) x' / ofNatR y') * (ofNatR h * ofNatR y') = ofNatR h * ofNatR x' := by
        rw [RealLogField.mul_comm (ofNatR h), ← RealLogField.mul_assoc,
            mul_div_cancel' hy'R, RealLogField.mul_comm]
      have := congrArg (· * RealLogField.inv (ofNatR h * ofNatR y')) hchk
      rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ hhy'R, mul_one',
          ← RealLogField.div_eq_mul_inv] at this
      exact this.symm
    -- Monotonicity in `y' ≤ y`: `y^{-μ_d} ≤ (y')^{-μ_d}`
    have hy_mono : rpow (ofNatR (R := R) y) (-(RealLogField.ofQ μ_d)) ≤
                   rpow (ofNatR y') (-(RealLogField.ofQ μ_d)) := by
      unfold rpow
      apply RealLogField.exp_mono
      have hlog_le : RealLogField.log (ofNatR (R := R) y') ≤ RealLogField.log (ofNatR y) :=
        RealLogField.log_mono (ofNatR_pos (by omega)) (ofNatR_le hy'_le_y)
      have hmul := mul_le_mul_of_nonneg_left' (le_of_lt' hμ_pos) hlog_le
      have hneg := neg_le_neg' hmul
      rwa [← neg_mul', ← neg_mul'] at hneg
    suffices hsuff :
        ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp))) *
          rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_d)) *
          rpow (ofNatR y') (-(RealLogField.ofQ μ_d)) <
        absVal (α - ofNatR x' / ofNatR y') by
      rw [hfrac_eq]
      have hpos_pre : (0 : R) ≤ ((RealLogField.ofQ L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp))) *
          rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_d)) :=
        le_of_lt' (RealLogField.mul_pos (RealLogField.mul_pos (div_pos' hL2_pos hd_pos) (RealLogField.exp_pos _)) (rpow_pos _ _))
      exact lt_of_le_of_lt' (mul_le_mul_of_nonneg_left' hpos_pre hy_mono) hsuff
    -- Now work with coprime positive `(x', y')`!
    have hne' : a * x' ^ d ≠ b * y' ^ d := hirr x' y' hy'_pos
    have hx'R_pos : (0 : R) < ofNatR x' := ofNatR_pos (by omega)
    have hy'R_pos : (0 : R) < ofNatR y' := ofNatR_pos (by omega)
    let u : R := (ofNatR x' / ofNatR y') / α
    have hu_pos : 0 < u := div_pos' (div_pos' hx'R_pos hy'R_pos) hα_pos
    have hud_eq : powR u d = ofNatR (a * x' ^ d) / ofNatR (b * y' ^ d) := by
      show powR ((ofNatR x' / ofNatR y') / α) d = _
      rw [powR_div (ne_of_gt hα_pos), powR_div (ne_of_gt hy'R_pos), ← ofNatR_pow, ← ofNatR_pow]
      have hby_pos : (0 : R) < ofNatR (b * y' ^ d) := ofNatR_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have hy'd_ne : ofNatR (R := R) (y' ^ d) ≠ 0 := ne_of_gt (ofNatR_pos (Nat.pow_pos (by omega)))
      have hαd_ne : powR α d ≠ 0 := ne_of_gt (powR_pos hα_pos d)
      have hchk : ((ofNatR (R := R) (x' ^ d) / ofNatR (y' ^ d)) / powR α d) * ofNatR (b * y' ^ d) =
                  ofNatR (a * x' ^ d) := by
        rw [ofNatR_mul, ofNatR_mul, ← hα_root]
        have s1 : (ofNatR (R := R) a * powR α d) * ofNatR (y' ^ d) =
                  powR α d * (ofNatR (y' ^ d) * ofNatR a) := by
          rw [RealLogField.mul_comm (ofNatR a), RealLogField.mul_assoc, RealLogField.mul_comm (ofNatR a)]
        rw [s1, ← RealLogField.mul_assoc, mul_div_cancel' hαd_ne,
            ← RealLogField.mul_assoc, mul_div_cancel' hy'd_ne, RealLogField.mul_comm]
      have := congrArg (· * RealLogField.inv (ofNatR (b * y' ^ d))) hchk
      rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hby_pos),
          mul_one', ← RealLogField.div_eq_mul_inv] at this
      exact this
    have habs_u : absVal (α - ofNatR x' / ofNatR y') = absVal (u - 1) * α := by
      have h1 : ofNatR x' / ofNatR y' - α = (u - 1) * α := by
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, right_distrib', neg_mul', RealLogField.one_mul]
        have huα : u * α = ofNatR x' / ofNatR y' := mul_div_cancel' (ne_of_gt hα_pos)
        rw [huα]
      have h2 : α - ofNatR x' / ofNatR y' = -(ofNatR x' / ofNatR y' - α) := by
        have hs : (ofNatR x' / ofNatR y' - α) + (α - ofNatR x' / ofNatR y') = 0 := by
          rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
              RealLogField.add_assoc, ← RealLogField.add_assoc (-α) α, neg_add_cancel',
              RealLogField.zero_add, RealLogField.add_neg_cancel]
        have h3 := congrArg (-(ofNatR x' / ofNatR y' - α) + ·) hs
        rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h3
        exact h3
      rw [h2, absVal_neg, h1, absVal_mul, absVal_of_nonneg (le_of_lt' hα_pos)]
    -- Dichotomy on `2 * |a x'^d - b y'^d| < max(a x'^d, b y'^d)`
    by_cases hbal : 2 * ((a * x' ^ d : Int) - (b * y' ^ d : Int)).natAbs < max (a * x' ^ d) (b * y' ^ d)
    · -- Balanced regime (`2 |a x'^d - b y'^d| < max`): use telescoping bound + `hpow`!
      have hax_lt_2by : a * x' ^ d < 2 * (b * y' ^ d) := by
        have hc1 : ((a * x' ^ d : Nat) : Int) = (a : Int) * (x' : Int) ^ d := by
          rw [Int.natCast_mul, Int.natCast_pow]
        have hc2 : ((b * y' ^ d : Nat) : Int) = (b : Int) * (y' : Int) ^ d := by
          rw [Int.natCast_mul, Int.natCast_pow]
        omega
      have hud_lt2 : powR u d < ofNatR 2 := by
        rw [hud_eq]
        have hby_pos : (0 : R) < ofNatR (b * y' ^ d) :=
          ofNatR_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        rw [div_lt_iff' hby_pos, ← ofNatR_mul]
        exact ofQ_lt_iff.mpr (by show ((a * x' ^ d : Nat) : Int) * 1 < ((2 * (b * y' ^ d) : Nat) : Int) * 1; omega)
      have hS_lt : finSum (fun j => powR u j) d < ofNatR d / RealLogField.ofQ L2_lo :=
        telescoping_sum_bound hd hu_pos hud_lt2
      -- Exact identity: `|a x'^d - b y'^d| = (b y'^d) * |u - 1| * S`
      let S := finSum (fun j => powR u j) d
      have hS_pos : 0 < S := by
        have h1 : ∀ k, k ≥ 1 → (0 : R) < finSum (fun j => powR u j) k := by
          intro k hk; induction k with
          | zero => omega
          | succ m ih =>
            cases m with
            | zero =>
              show (0 : R) < 0 + 1
              rw [RealLogField.zero_add]; exact RealLogField.zero_lt_one
            | succ m' =>
              have h1 := ih (by omega)
              have h2 := powR_pos hu_pos (m' + 1)
              have h3 := add_lt_add_left' h2 (finSum (fun j => powR u j) (m' + 1))
              rw [add_zero'] at h3
              exact lt_trans' h1 h3
        exact h1 d hd
      have hby_pos : (0 : R) < ofNatR (b * y' ^ d) :=
        ofNatR_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have hdiff_id : ofNatR (R := R) ((a * x' ^ d : Int) - (b * y' ^ d : Int)).natAbs =
                      ofNatR (b * y' ^ d) * (absVal (u - 1) * S) := by
        have hgs : powR u d - 1 = (u - 1) * S := (geom_sum_one u d).symm
        have hmul : ofNatR (R := R) (a * x' ^ d) - ofNatR (b * y' ^ d) =
                    ofNatR (b * y' ^ d) * ((u - 1) * S) := by
          rw [← hgs, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
              RealLogField.left_distrib, mul_neg', mul_one', hud_eq,
              div_mul_cancel' (ne_of_gt hby_pos)]
        have habs_diff : absVal (ofNatR (R := R) (a * x' ^ d) - ofNatR (b * y' ^ d)) =
                         ofNatR ((a * x' ^ d : Int) - (b * y' ^ d : Int)).natAbs := by
          have hc1 : ((a * x' ^ d : Nat) : Int) = (a : Int) * (x' : Int) ^ d := by
            rw [Int.natCast_mul, Int.natCast_pow]
          have hc2 : ((b * y' ^ d : Nat) : Int) = (b : Int) * (y' : Int) ^ d := by
            rw [Int.natCast_mul, Int.natCast_pow]
          have hsub_nat : ∀ m n : Nat, n ≤ m → ofNatR (R := R) m - ofNatR n = ofNatR (m - n) := by
            intro m n hnm
            have hsum : ofNatR (R := R) (m - n) + ofNatR n = ofNatR m := by
              rw [← ofNatR_add, Nat.sub_add_cancel hnm]
            have h2 := congrArg (· - ofNatR (R := R) n) hsum
            rw [add_neg_cancel_right'] at h2
            exact h2.symm
          by_cases hle : b * y' ^ d ≤ a * x' ^ d
          · have hnonneg : (0 : R) ≤ ofNatR (a * x' ^ d) - ofNatR (b * y' ^ d) :=
              sub_nonneg_of_le (ofNatR_le hle)
            rw [absVal_of_nonneg hnonneg, hsub_nat _ _ hle]
            congr 1; omega
          · have hlt : a * x' ^ d < b * y' ^ d := by omega
            have hneg : ofNatR (R := R) (a * x' ^ d) - ofNatR (b * y' ^ d) < 0 := by
              rw [RealLogField.sub_eq_add_neg]
              have hltR : ofNatR (R := R) (a * x' ^ d) < ofNatR (b * y' ^ d) :=
                ofQ_lt_iff (R := R) (a := Q.ofNat (a * x' ^ d)) (b := Q.ofNat (b * y' ^ d)).mpr
                  (by show ((a * x' ^ d : Nat) : Int) * 1 < ((b * y' ^ d : Nat) : Int) * 1; omega)
              have h2 := add_lt_add_right' hltR (-(ofNatR (b * y' ^ d)))
              rwa [RealLogField.add_neg_cancel] at h2
            rw [absVal_of_neg hneg]
            have hflip : -(ofNatR (R := R) (a * x' ^ d) - ofNatR (b * y' ^ d)) =
                         ofNatR (b * y' ^ d) - ofNatR (a * x' ^ d) := by
              have hs : (ofNatR (R := R) (a * x' ^ d) - ofNatR (b * y' ^ d)) +
                        (ofNatR (b * y' ^ d) - ofNatR (a * x' ^ d)) = 0 := by
                rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                    RealLogField.add_assoc, ← RealLogField.add_assoc (-(ofNatR (b * y' ^ d))),
                    neg_add_cancel', RealLogField.zero_add, RealLogField.add_neg_cancel]
              have h3 := congrArg (-(ofNatR (R := R) (a * x' ^ d) - ofNatR (b * y' ^ d)) + ·) hs
              rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h3
              exact h3.symm
            rw [hflip, hsub_nat _ _ (by omega)]
            congr 1; omega
        rw [← habs_diff, hmul, absVal_mul, absVal_mul,
            absVal_of_nonneg (le_of_lt' hby_pos), absVal_of_nonneg (le_of_lt' hS_pos)]
      -- Also `|u - 1| > 0` because `a x'^d ≠ b y'^d`
      have hu1_pos : 0 < absVal (u - 1) := by
        have hdiff_pos : (0 : R) < ofNatR ((a * x' ^ d : Int) - (b * y' ^ d : Int)).natAbs := by
          apply ofNatR_pos
          have hne_int : ((a * x' ^ d : Nat) : Int) ≠ ((b * y' ^ d : Nat) : Int) := fun h => hne' (Int.ofNat.inj h)
          have hc1 : ((a * x' ^ d : Nat) : Int) = (a : Int) * (x' : Int) ^ d := by rw [Int.natCast_mul, Int.natCast_pow]
          have hc2 : ((b * y' ^ d : Nat) : Int) = (b : Int) * (y' : Int) ^ d := by rw [Int.natCast_mul, Int.natCast_pow]
          omega
        rw [hdiff_id] at hdiff_pos
        rcases RealLogField.le_total (absVal (u - 1)) 0 with hle | hge
        · exfalso
          have h0 : absVal (u - 1) = 0 := RealLogField.le_antisymm hle (absVal_nonneg _)
          rw [h0, zero_mul', mul_zero'] at hdiff_pos
          exact not_le_of_lt hdiff_pos (RealLogField.le_refl 0)
        · rw [RealLogField.lt_iff_le_not_le]
          refine ⟨hge, fun hle => ?_⟩
          have h0 : absVal (u - 1) = 0 := RealLogField.le_antisymm hle hge
          rw [h0, zero_mul', mul_zero'] at hdiff_pos
          exact not_le_of_lt hdiff_pos (RealLogField.le_refl 0)
      -- Upper bound on `|a x'^d - b y'^d|` using `S < d / L2_lo`
      have hupper : ofNatR (R := R) ((a * x' ^ d : Int) - (b * y' ^ d : Int)).natAbs <
                    ofNatR (b * y' ^ d) * (absVal (u - 1) * (ofNatR d / RealLogField.ofQ L2_lo)) := by
        rw [hdiff_id]
        exact mul_lt_mul_of_pos_left' hby_pos (mul_lt_mul_of_pos_left' hu1_pos hS_lt)
      -- Combine with `hpow`:
      have hlb := hpow hx'_pos hy'_pos hcop' hne'
      have hcomb : RealLogField.exp (-(RealLogField.ofQ (R := R) C_exp)) *
                   rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ κ)) *
                   rpow (ofNatR (max (a * x' ^ d) (b * y' ^ d))) (RealLogField.ofQ δ) <
                   ofNatR (b * y' ^ d) * (absVal (u - 1) * (ofNatR d / RealLogField.ofQ L2_lo)) :=
        lt_of_le_of_lt' hlb hupper
      -- Monotonicity: `rad(ab) ≤ ab` and `b * y'^d ≤ max(a x'^d, b y'^d)`
      have hrad_mono : rpow (ofNatR (R := R) (a * b)) (-(RealLogField.ofQ κ)) ≤
                       rpow (ofNatR (rad (a * b))) (-(RealLogField.ofQ κ)) := by
        unfold rpow
        apply RealLogField.exp_mono
        have hrad_le : rad (a * b) ≤ a * b := rad_le_self (Nat.mul_pos (by omega) (by omega))
        have hlog_le := RealLogField.log_mono (ofNatR_pos (R := R) (rad_pos (Nat.mul_pos (by omega) (by omega)))) (ofNatR_le (R := R) hrad_le)
        have hκR : (0 : R) ≤ RealLogField.ofQ κ := by
          rw [← RealLogField.ofQ_zero]; exact RealLogField.ofQ_le_iff.mpr hκ0
        have hmul := mul_le_mul_of_nonneg_left' hκR hlog_le
        have hneg := neg_le_neg' hmul
        rwa [← neg_mul', ← neg_mul'] at hneg
      have hmax_mono : rpow (ofNatR (R := R) (b * y' ^ d)) (RealLogField.ofQ δ) ≤
                       rpow (ofNatR (max (a * x' ^ d) (b * y' ^ d))) (RealLogField.ofQ δ) :=
        rpow_mono_base hby_pos (ofNatR_le (Nat.le_max_right _ _))
          (le_of_lt' (by rw [← RealLogField.ofQ_zero (R := R)]; exact ofQ_lt_iff.mpr hδ0))
      have hlb2 : RealLogField.exp (-(RealLogField.ofQ (R := R) C_exp)) *
                  rpow (ofNatR (a * b)) (-(RealLogField.ofQ κ)) *
                  rpow (ofNatR (b * y' ^ d)) (RealLogField.ofQ δ) <
                  ofNatR (b * y' ^ d) * (absVal (u - 1) * (ofNatR d / RealLogField.ofQ L2_lo)) := by
        have s1 := mul_le_mul_of_nonneg_left' (le_of_lt' (RealLogField.exp_pos (-(RealLogField.ofQ C_exp)))) hrad_mono
        have s2 := mul_le_mul_of_nonneg_right'
          (le_of_lt' (rpow_pos (ofNatR (b * y' ^ d)) (RealLogField.ofQ δ))) s1
        have s3 := mul_le_mul_of_nonneg_left'
          (le_of_lt' (RealLogField.mul_pos (RealLogField.exp_pos (-(RealLogField.ofQ C_exp)))
            (rpow_pos (ofNatR (rad (a * b))) (-(RealLogField.ofQ κ))))) hmax_mono
        exact lt_of_le_of_lt' (RealLogField.le_trans s2 s3) hcomb
      -- Multiply both sides by `α * (L2_lo / d) / (b * y'^d) > 0`!
      have hscale_pos : (0 : R) < (RealLogField.ofQ L2_lo / ofNatR d) * (α / ofNatR (b * y' ^ d)) :=
        RealLogField.mul_pos (div_pos' hL2_pos hd_pos) (div_pos' hα_pos hby_pos)
      have hscaled := mul_lt_mul_of_pos_left' hscale_pos hlb2
      -- Simplify RHS of `hscaled` to `absVal (u - 1) * α` (= `absVal (α - x'/y')`)
      have hRHS_eq : ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) * (α / ofNatR (b * y' ^ d))) *
                     (ofNatR (b * y' ^ d) * (absVal (u - 1) * (ofNatR d / RealLogField.ofQ L2_lo))) =
                     absVal (u - 1) * α := by
        have hL2d_cancel : (RealLogField.ofQ (R := R) L2_lo / ofNatR d) * (ofNatR d / RealLogField.ofQ L2_lo) = 1 := by
          rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
              RealLogField.mul_assoc, ← RealLogField.mul_assoc (RealLogField.inv (ofNatR d)),
              RealLogField.mul_comm (RealLogField.inv (ofNatR d)) (ofNatR d),
              RealLogField.mul_inv_cancel _ (ne_of_gt hd_pos), RealLogField.one_mul,
              RealLogField.mul_inv_cancel _ (ne_of_gt hL2_pos)]
        have hby_cancel : (α / ofNatR (b * y' ^ d)) * ofNatR (b * y' ^ d) = α :=
          mul_div_cancel' (ne_of_gt hby_pos)
        have r1 : ∀ A B C D E : R, (A * B) * (C * (D * E)) = (A * E) * ((B * C) * D) := by
          intro A B C D E
          rw [RealLogField.mul_assoc A B, ← RealLogField.mul_assoc B C (D * E),
              RealLogField.mul_comm D E, ← RealLogField.mul_assoc (B * C) E D,
              RealLogField.mul_comm (B * C) E, RealLogField.mul_assoc E (B * C) D,
              ← RealLogField.mul_assoc A E]
        rw [r1, hL2d_cancel, RealLogField.one_mul, hby_cancel, RealLogField.mul_comm]
      rw [hRHS_eq, ← habs_u] at hscaled
      -- Now show `target_LHS ≤ LHS of hscaled` via log-comparison!
      suffices hLHS_comp :
          ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp))) *
            rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_d)) *
            rpow (ofNatR y') (-(RealLogField.ofQ μ_d)) ≤
          ((RealLogField.ofQ L2_lo / ofNatR d) * (α / ofNatR (b * y' ^ d))) *
            (RealLogField.exp (-(RealLogField.ofQ C_exp)) *
             rpow (ofNatR (a * b)) (-(RealLogField.ofQ κ)) *
             rpow (ofNatR (b * y' ^ d)) (RealLogField.ofQ δ)) by
        exact lt_of_le_of_lt' hLHS_comp hscaled
      have hrearr_R : ((RealLogField.ofQ (R := R) L2_lo / ofNatR d) * (α / ofNatR (b * y' ^ d))) *
                      (RealLogField.exp (-(RealLogField.ofQ C_exp)) *
                       rpow (ofNatR (a * b)) (-(RealLogField.ofQ κ)) *
                       rpow (ofNatR (b * y' ^ d)) (RealLogField.ofQ δ)) =
                      ((RealLogField.ofQ L2_lo / ofNatR d) * RealLogField.exp (-(RealLogField.ofQ C_exp))) *
                      ((α / ofNatR (b * y' ^ d)) *
                       (rpow (ofNatR (a * b)) (-(RealLogField.ofQ κ)) *
                        rpow (ofNatR (b * y' ^ d)) (RealLogField.ofQ δ))) := by
        have p : ∀ A B C D E : R, (A * B) * (C * D * E) = (A * C) * (B * (D * E)) := by
          intro A B C D E
          rw [RealLogField.mul_assoc C D E, RealLogField.mul_assoc A B,
              ← RealLogField.mul_assoc B C, RealLogField.mul_comm B C,
              RealLogField.mul_assoc C B, ← RealLogField.mul_assoc A C]
        exact p _ _ _ _ _
      rw [hrearr_R, RealLogField.mul_assoc ((RealLogField.ofQ L2_lo / ofNatR d) * RealLogField.exp _)]
      apply mul_le_mul_of_nonneg_left' (le_of_lt' (RealLogField.mul_pos (div_pos' hL2_pos hd_pos) (RealLogField.exp_pos _)))
      have hposL : (0 : R) < rpow (ofNatR (a * b)) (-(RealLogField.ofQ K_d)) * rpow (ofNatR y') (-(RealLogField.ofQ μ_d)) :=
        RealLogField.mul_pos (rpow_pos _ _) (rpow_pos _ _)
      have hposR : (0 : R) < (α / ofNatR (b * y' ^ d)) *
          (rpow (ofNatR (a * b)) (-(RealLogField.ofQ κ)) * rpow (ofNatR (b * y' ^ d)) (RealLogField.ofQ δ)) :=
        RealLogField.mul_pos (div_pos' hα_pos hby_pos) (RealLogField.mul_pos (rpow_pos _ _) (rpow_pos _ _))
      rw [← RealLogField.exp_log hposL, ← RealLogField.exp_log hposR]
      apply RealLogField.exp_mono
      rw [RealLogField.log_mul (rpow_pos _ _) (rpow_pos _ _),
          RealLogField.log_mul (div_pos' hα_pos hby_pos) (RealLogField.mul_pos (rpow_pos _ _) (rpow_pos _ _)),
          RealLogField.log_mul (rpow_pos _ _) (rpow_pos _ _),
          log_rpow, log_rpow, log_rpow, log_rpow,
          log_div hα_pos hby_pos, hlog_α,
          ofNatR_mul, ofNatR_mul, ofNatR_pow,
          RealLogField.log_mul ha_pos hb_pos,
          RealLogField.log_mul hb_pos (powR_pos hy'R_pos d),
          log_powR hy'R_pos d]
      let Mq : Q := Q.max (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ)
      have hKd_eq : RealLogField.ofQ (R := R) K_d = RealLogField.ofQ κ + RealLogField.ofQ Mq :=
        RealLogField.ofQ_add κ Mq
      have hMq1 : RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) ≤ RealLogField.ofQ Mq :=
        RealLogField.ofQ_le_iff.mpr (Q.le_max_left _ _)
      have hMq2 : 1 - RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) - RealLogField.ofQ δ ≤ RealLogField.ofQ Mq := by
        have hle := RealLogField.ofQ_le_iff (R := R).mpr (Q.le_max_right (Q.frac 1 d (by omega)) (1 - Q.frac 1 d (by omega) - δ))
        rwa [ofQ_sub, ofQ_sub, RealLogField.ofQ_one] at hle
      have hμ_eq : RealLogField.ofQ (R := R) μ_d = ofNatR d * (1 - RealLogField.ofQ δ) := by
        show RealLogField.ofQ (Q.ofNat d * (1 - δ)) = _
        rw [RealLogField.ofQ_mul, ofQ_sub, RealLogField.ofQ_one]; rfl
      have hloga : (0 : R) ≤ RealLogField.log (ofNatR a) := hlog_nonneg_of_ge1 a ha
      have hlogb : (0 : R) ≤ RealLogField.log (ofNatR b) := hlog_nonneg_of_ge1 b hb
      have hdiff_nonneg :
          (0 : R) ≤ (RealLogField.ofQ Mq - RealLogField.ofQ (Q.frac 1 d (by omega))) * RealLogField.log (ofNatR a) +
                    (RealLogField.ofQ Mq - (1 - RealLogField.ofQ (Q.frac 1 d (by omega)) - RealLogField.ofQ δ)) * RealLogField.log (ofNatR b) := by
        have t1 := RealLogField.mul_nonneg (sub_nonneg_of_le hMq1) hloga
        have t2 := RealLogField.mul_nonneg (sub_nonneg_of_le hMq2) hlogb
        have t3 := add_le_add' t1 t2
        rwa [add_zero'] at t3
      apply le_of_sub_nonneg
      suffices hid :
          ((RealLogField.ofQ (R := R) (Q.frac 1 d (by omega)) * (RealLogField.log (ofNatR b) - RealLogField.log (ofNatR a)) -
            (RealLogField.log (ofNatR b) + ofNatR d * RealLogField.log (ofNatR y'))) +
           (-(RealLogField.ofQ κ) * (RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b)) +
            RealLogField.ofQ δ * (RealLogField.log (ofNatR b) + ofNatR d * RealLogField.log (ofNatR y')))) -
          (-(RealLogField.ofQ K_d) * (RealLogField.log (ofNatR a) + RealLogField.log (ofNatR b)) +
           -(RealLogField.ofQ μ_d) * RealLogField.log (ofNatR y')) =
          (RealLogField.ofQ Mq - RealLogField.ofQ (Q.frac 1 d (by omega))) * RealLogField.log (ofNatR a) +
          (RealLogField.ofQ Mq - (1 - RealLogField.ofQ (Q.frac 1 d (by omega)) - RealLogField.ofQ δ)) * RealLogField.log (ofNatR b) by
        rw [hid]; exact hdiff_nonneg
      let la := RealLogField.log (ofNatR (R := R) a)
      let lb := RealLogField.log (ofNatR (R := R) b)
      let ly := RealLogField.log (ofNatR (R := R) y')
      let idR := RealLogField.ofQ (R := R) (Q.frac 1 d (by omega))
      let kR := RealLogField.ofQ (R := R) κ
      let dR := RealLogField.ofQ (R := R) δ
      let MR := RealLogField.ofQ (R := R) Mq
      let nR := ofNatR (R := R) d
      have hneg_add : ∀ u v : R, -(u + v) = -u + -v := by
        intro u v
        have h2 : (u + v) + (-u + -v) = 0 := by
          rw [RealLogField.add_assoc, ← RealLogField.add_assoc v (-u),
              RealLogField.add_comm v (-u), RealLogField.add_assoc (-u),
              RealLogField.add_neg_cancel, add_zero', RealLogField.add_neg_cancel]
        have h3 := congrArg (-(u + v) + ·) h2
        rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h3
        exact h3.symm
      have hlin : ∀ (c1 c2 c3 e1 e2 e3 : R),
          (c1 * la + c2 * lb + c3 * ly) - (e1 * la + e2 * lb + e3 * ly) =
          (c1 - e1) * la + (c2 - e2) * lb + (c3 - e3) * ly := by
        intro c1 c2 c3 e1 e2 e3
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            hneg_add, hneg_add, right_distrib', right_distrib', right_distrib', neg_mul', neg_mul', neg_mul']
        have p6 : ∀ A B C D E F : R, ((A + B) + C) + ((D + E) + F) = ((A + D) + (B + E)) + (C + F) := by
          intro A B C D E F
          rw [RealLogField.add_assoc (A + B) C, ← RealLogField.add_assoc C (D + E) F,
              RealLogField.add_comm C (D + E), RealLogField.add_assoc (D + E) C F,
              ← RealLogField.add_assoc (A + B) (D + E) (C + F)]
          congr 1
          rw [RealLogField.add_assoc A B, ← RealLogField.add_assoc B D E,
              RealLogField.add_comm B D, RealLogField.add_assoc D B E,
              ← RealLogField.add_assoc A D]
        exact p6 _ _ _ _ _ _
      have hE1 : ((idR * (lb - la) - (lb + nR * ly)) + (-kR * (la + lb) + dR * (lb + nR * ly))) =
                 (-idR + -kR) * la + (idR + -1 + -kR + dR) * lb + (-nR + dR * nR) * ly := by
        rw [RealLogField.sub_eq_add_neg lb la, RealLogField.sub_eq_add_neg (idR * _),
            RealLogField.left_distrib idR, mul_neg', hneg_add lb,
            RealLogField.left_distrib (-kR), RealLogField.left_distrib dR,
            right_distrib', right_distrib', right_distrib', right_distrib', right_distrib',
            neg_mul', neg_mul', neg_mul', neg_mul', neg_mul', RealLogField.one_mul, RealLogField.mul_assoc dR nR ly]
        have ac : ∀ u1 u2 u3 u4 u5 u6 u7 u8 : R,
            ((u1 + u2) + (u3 + u4)) + ((u5 + u6) + (u7 + u8)) =
            ((u2 + u5) + (((u1 + u3) + u6) + u7)) + (u4 + u8) := by
          intro u1 u2 u3 u4 u5 u6 u7 u8
          have s4 : ∀ A B C D : R, (A + B) + (C + D) = (A + C) + (B + D) := by
            intro A B C D
            rw [RealLogField.add_assoc A B, ← RealLogField.add_assoc B C D,
                RealLogField.add_comm B C, RealLogField.add_assoc C B D, ← RealLogField.add_assoc A C]
          rw [RealLogField.add_comm u1 u2, s4 u2 u1 u3 u4, s4 (u2 + u3) (u1 + u4) (u5 + u6) (u7 + u8)]
          have t1 : (u2 + u3) + (u5 + u6) = (u2 + u5) + (u3 + u6) := s4 u2 u3 u5 u6
          have t2 : (u1 + u4) + (u7 + u8) = (u1 + u7) + (u4 + u8) := s4 u1 u4 u7 u8
          rw [t1, t2, RealLogField.add_assoc (u2 + u5), ← RealLogField.add_assoc (u3 + u6) (u1 + u7) (u4 + u8),
              ← RealLogField.add_assoc (u2 + u5)]
          congr 1; congr 1
          rw [RealLogField.add_comm (u3 + u6) (u1 + u7), RealLogField.add_assoc u1 u7 (u3 + u6),
              RealLogField.add_comm u7 (u3 + u6), ← RealLogField.add_assoc u1 (u3 + u6) u7,
              ← RealLogField.add_assoc u1 u3 u6]
        exact ac _ _ _ _ _ _ _ _
      have hE2 : (-(RealLogField.ofQ (R := R) K_d) * (la + lb) + -(RealLogField.ofQ μ_d) * ly) =
                 (-kR + -MR) * la + (-kR + -MR) * lb + (-nR + dR * nR) * ly := by
        rw [hKd_eq, hμ_eq, hneg_add kR MR, RealLogField.left_distrib (-kR + -MR)]
        congr 1
        have hly : -(nR * (1 - dR)) = -nR + dR * nR := by
          rw [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_one', mul_neg',
              hneg_add, neg_neg', RealLogField.mul_comm nR dR]
        rw [hly]
      change ((idR * (lb - la) - (lb + nR * ly)) + (-kR * (la + lb) + dR * (lb + nR * ly))) -
             (-(RealLogField.ofQ (R := R) K_d) * (la + lb) + -(RealLogField.ofQ μ_d) * ly) =
             (MR - idR) * la + (MR - (1 - idR - dR)) * lb
      rw [hE1, hE2, hlin, sub_self', zero_mul', add_zero']
      congr 1
      · congr 1
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            hneg_add, neg_neg', neg_neg', RealLogField.add_assoc (-idR),
            ← RealLogField.add_assoc (-kR) kR MR, neg_add_cancel', RealLogField.zero_add,
            RealLogField.add_comm]
      · congr 1
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
            hneg_add, neg_neg', neg_neg', hneg_add (1 + -idR), hneg_add 1 (-idR), neg_neg', neg_neg']
        rw [RealLogField.add_comm (idR + -1 + -kR + dR), RealLogField.add_comm kR MR,
            RealLogField.add_assoc MR kR, ← RealLogField.add_assoc kR (idR + -1 + -kR) dR,
            RealLogField.add_comm kR (idR + -1 + -kR), RealLogField.add_assoc (idR + -1) (-kR) kR,
            neg_add_cancel', add_zero', RealLogField.add_comm idR (-1)]
    · -- Non-balanced regime (`2 |a x'^d - b y'^d| ≥ max`): pure algebraic bound `|α - x'/y'| > (L2_lo / (2d)) * α`!
      have hc1 : ((a * x' ^ d : Nat) : Int) = (a : Int) * (x' : Int) ^ d := by rw [Int.natCast_mul, Int.natCast_pow]
      have hc2 : ((b * y' ^ d : Nat) : Int) = (b : Int) * (y' : Int) ^ d := by rw [Int.natCast_mul, Int.natCast_pow]
      have hge_max : max (a * x' ^ d) (b * y' ^ d) ≤ 2 * ((a * x' ^ d : Int) - (b * y' ^ d : Int)).natAbs := by omega
      have htriv := hLHS_le_triv y' hy'_pos
      apply lt_of_le_of_lt' htriv
      rw [habs_u]
      suffices hu_sep : RealLogField.ofQ (R := R) L2_lo / (ofNatR 2 * ofNatR d) < absVal (u - 1) by
        exact mul_lt_mul_of_pos_right' hα_pos hu_sep
      let r : R := 1 + RealLogField.ofQ L2_lo / ofNatR d
      have hr_pos : (0 : R) < r := by
        have h1 := add_lt_add_left' (div_pos' hL2_pos hd_pos) (1 : R)
        rw [add_zero'] at h1
        exact lt_trans' RealLogField.zero_lt_one h1
      have hrd_lt2 : powR r d < ofNatR 2 := one_add_L2_div_pow_lt_two hd
      by_cases hax_ge : b * y' ^ d ≤ a * x' ^ d
      · have h2by : 2 * (b * y' ^ d) ≤ a * x' ^ d := by omega
        have hud_ge2 : ofNatR (R := R) 2 ≤ powR u d := by
          rw [hud_eq]
          have hby_pos : (0 : R) < ofNatR (b * y' ^ d) :=
            ofNatR_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
          rw [le_div_iff' hby_pos, ← ofNatR_mul]
          exact ofNatR_le h2by
        have hu_gt_r : r < u := by
          rcases RealLogField.le_total u r with hur | hru
          · exfalso
            have hpd := powR_le_powR (le_of_lt' hu_pos) hur d
            have hlt2 := lt_of_le_of_lt' hpd hrd_lt2
            exact not_le_of_lt hlt2 hud_ge2
          · rw [RealLogField.lt_iff_le_not_le]
            refine ⟨hru, fun hur => ?_⟩
            have heq : u = r := RealLogField.le_antisymm hur hru
            rw [heq] at hud_ge2
            exact not_le_of_lt hrd_lt2 hud_ge2
        have hu1_gt : RealLogField.ofQ (R := R) L2_lo / ofNatR d < u - 1 := by
          have h1 := add_lt_add_right' hu_gt_r (-1)
          rw [← RealLogField.sub_eq_add_neg, ← RealLogField.sub_eq_add_neg] at h1
          have hr1 : r - 1 = RealLogField.ofQ L2_lo / ofNatR d := by
            change (1 + RealLogField.ofQ L2_lo / ofNatR d) - 1 = _
            rw [RealLogField.sub_eq_add_neg, RealLogField.add_comm 1, RealLogField.add_assoc,
                RealLogField.add_neg_cancel, add_zero']
          rwa [hr1] at h1
        have hu1_pos : (0 : R) < u - 1 := lt_trans' (div_pos' hL2_pos hd_pos) hu1_gt
        rw [absVal_of_nonneg (le_of_lt' hu1_pos)]
        have hhalf : RealLogField.ofQ (R := R) L2_lo / (ofNatR 2 * ofNatR d) <
                     RealLogField.ofQ L2_lo / ofNatR d := by
          have h2d_pos : (0 : R) < ofNatR 2 * ofNatR d := RealLogField.mul_pos (ofNatR_pos (by decide : 2 > 0)) hd_pos
          rw [div_lt_iff' h2d_pos]
          have hmul : (RealLogField.ofQ (R := R) L2_lo / ofNatR d) * (ofNatR 2 * ofNatR d) =
                      ofNatR 2 * RealLogField.ofQ L2_lo := by
            rw [RealLogField.mul_comm (ofNatR 2), ← RealLogField.mul_assoc,
                mul_div_cancel' (ne_of_gt hd_pos), RealLogField.mul_comm]
          rw [hmul]
          have h12 : (1 : R) < ofNatR 2 := by
            rw [← RealLogField.ofQ_one]; exact ofQ_lt_iff.mpr (by decide)
          have := mul_lt_mul_of_pos_right' hL2_pos h12
          rwa [RealLogField.one_mul] at this
        exact lt_trans' hhalf hu1_gt
      · have h2ax : 2 * (a * x' ^ d) ≤ b * y' ^ d := by omega
        have hinv_ud_ge2 : ofNatR (R := R) 2 ≤ powR (1 / u) d := by
          rw [powR_div (ne_of_gt hu_pos)]
          have h1pow : ∀ k : Nat, powR (1 : R) k = 1 := by
            intro k; induction k with
            | zero => rfl
            | succ m ih => show powR 1 m * 1 = 1; rw [ih, RealLogField.one_mul]
          rw [h1pow d, hud_eq]
          have hax_pos : (0 : R) < ofNatR (a * x' ^ d) :=
            ofNatR_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
          have hby_pos : (0 : R) < ofNatR (b * y' ^ d) :=
            ofNatR_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
          have hinv_frac : 1 / (ofNatR (R := R) (a * x' ^ d) / ofNatR (b * y' ^ d)) =
                           ofNatR (b * y' ^ d) / ofNatR (a * x' ^ d) := by
            have hne : ofNatR (R := R) (a * x' ^ d) / ofNatR (b * y' ^ d) ≠ 0 := ne_of_gt (div_pos' hax_pos hby_pos)
            have hchk : (ofNatR (R := R) (b * y' ^ d) / ofNatR (a * x' ^ d)) *
                        (ofNatR (a * x' ^ d) / ofNatR (b * y' ^ d)) = 1 := by
              rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv,
                  RealLogField.mul_assoc, ← RealLogField.mul_assoc (RealLogField.inv _),
                  RealLogField.mul_comm (RealLogField.inv _) (ofNatR (a * x' ^ d)),
                  RealLogField.mul_inv_cancel _ (ne_of_gt hax_pos), RealLogField.one_mul,
                  RealLogField.mul_inv_cancel _ (ne_of_gt hby_pos)]
            have := congrArg (· * RealLogField.inv (ofNatR (a * x' ^ d) / ofNatR (b * y' ^ d))) hchk
            rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ hne,
                mul_one', ← RealLogField.div_eq_mul_inv] at this
            exact this.symm
          rw [hinv_frac, le_div_iff' hax_pos, ← ofNatR_mul]
          exact ofNatR_le h2ax
        have hinv_u_gt_r : r < 1 / u := by
          rcases RealLogField.le_total (1 / u) r with hur | hru
          · exfalso
            have hpd := powR_le_powR (le_of_lt' (div_pos' RealLogField.zero_lt_one hu_pos)) hur d
            have hlt2 := lt_of_le_of_lt' hpd hrd_lt2
            exact not_le_of_lt hlt2 hinv_ud_ge2
          · rw [RealLogField.lt_iff_le_not_le]
            refine ⟨hru, fun hur => ?_⟩
            have heq : 1 / u = r := RealLogField.le_antisymm hur hru
            rw [heq] at hinv_ud_ge2
            exact not_le_of_lt hrd_lt2 hinv_ud_ge2
        have hur_lt1 : u * r < 1 := by
          rw [lt_div_iff' hu_pos, RealLogField.mul_comm] at hinv_u_gt_r
          exact hinv_u_gt_r
        have hu_lt_invr : u < 1 / r := by
          rw [lt_div_iff' hr_pos]; exact hur_lt1
        have hr_lt2 : r < ofNatR 2 := by
          have hld_lt1 : RealLogField.ofQ (R := R) L2_lo / ofNatR d < 1 := by
            rw [div_lt_iff' hd_pos, RealLogField.one_mul]
            exact lt_of_lt_of_le' hL2_lt1 (by
              have : (1 : R) = ofNatR 1 := RealLogField.ofQ_one.symm
              rw [this]; exact ofNatR_le hd)
          have h1 := add_lt_add_left' hld_lt1 (1 : R)
          have h11 : (1 : R) + 1 = ofNatR 2 := by
            have h1R : (1 : R) = ofNatR 1 := RealLogField.ofQ_one.symm
            rw [h1R, ← ofNatR_add]
          rwa [h11] at h1
        have h1u_gt : RealLogField.ofQ (R := R) L2_lo / (ofNatR 2 * ofNatR d) < 1 - u := by
          have hstep1 : 1 - 1 / r < 1 - u := by
            have hneg := sub_pos_of_lt hu_lt_invr
            apply lt_of_sub_pos
            have heq : (1 - u) - (1 - 1 / r) = 1 / r - u := by
              rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                  RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
              have hna : -(1 + -(1 / r)) = -1 + 1 / r := by
                have hs : (1 + -(1 / r)) + (-1 + 1 / r) = 0 := by
                  rw [RealLogField.add_assoc, ← RealLogField.add_assoc (-(1 / r)),
                      RealLogField.add_comm (-(1 / r)) (-1), RealLogField.add_assoc (-1),
                      neg_add_cancel', add_zero', RealLogField.add_neg_cancel]
                have h2 := congrArg (-(1 + -(1 / r)) + ·) hs
                rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h2
                exact h2.symm
              rw [hna, RealLogField.add_assoc 1 (-u), ← RealLogField.add_assoc (-u) (-1),
                  RealLogField.add_comm (-u) (-1), RealLogField.add_assoc (-1) (-u),
                  ← RealLogField.add_assoc 1 (-1), RealLogField.add_neg_cancel, RealLogField.zero_add,
                  RealLogField.add_comm]
            rw [heq]; exact hneg
          have hstep2 : RealLogField.ofQ (R := R) L2_lo / (ofNatR 2 * ofNatR d) < 1 - 1 / r := by
            have heq : 1 - 1 / r = (RealLogField.ofQ L2_lo / ofNatR d) / r := by
              have hchk : (1 - 1 / r) * r = RealLogField.ofQ L2_lo / ofNatR d := by
                rw [RealLogField.sub_eq_add_neg, right_distrib', RealLogField.one_mul, neg_mul',
                    mul_div_cancel' (ne_of_gt hr_pos)]
                change (1 + RealLogField.ofQ L2_lo / ofNatR d) + -1 = _
                rw [RealLogField.add_comm 1, RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
              have := congrArg (· * RealLogField.inv r) hchk
              rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt hr_pos),
                  mul_one', ← RealLogField.div_eq_mul_inv] at this
              exact this
            rw [heq, lt_div_iff' hr_pos]
            have h2d_pos : (0 : R) < ofNatR 2 * ofNatR d := RealLogField.mul_pos (ofNatR_pos (by decide : 2 > 0)) hd_pos
            rw [lt_div_iff' hd_pos]
            have hL : (RealLogField.ofQ (R := R) L2_lo / (ofNatR 2 * ofNatR d)) * r * ofNatR d =
                      (RealLogField.ofQ L2_lo / ofNatR 2) * r := by
              have hchk : ((RealLogField.ofQ (R := R) L2_lo / (ofNatR 2 * ofNatR d)) * r * ofNatR d) * ofNatR 2 =
                          RealLogField.ofQ L2_lo * r := by
                rw [RealLogField.mul_assoc _ (ofNatR d) (ofNatR 2),
                    RealLogField.mul_comm (ofNatR d) (ofNatR 2),
                    RealLogField.mul_assoc _ r (ofNatR 2 * ofNatR d),
                    RealLogField.mul_comm r (ofNatR 2 * ofNatR d),
                    ← RealLogField.mul_assoc _ (ofNatR 2 * ofNatR d) r,
                    mul_div_cancel' (ne_of_gt h2d_pos)]
              have := congrArg (· * RealLogField.inv (ofNatR 2)) hchk
              rw [RealLogField.mul_assoc, RealLogField.mul_inv_cancel _ (ne_of_gt (ofNatR_pos (by decide : 2 > 0))),
                  mul_one'] at this
              rw [this, RealLogField.div_eq_mul_inv, RealLogField.mul_assoc, RealLogField.mul_comm r,
                  ← RealLogField.mul_assoc]
            rw [hL]
            have hmul := mul_lt_mul_of_pos_left' (div_pos' hL2_pos (ofNatR_pos (by decide : 2 > 0))) hr_lt2
            rwa [mul_div_cancel' (ne_of_gt (ofNatR_pos (by decide : 2 > 0)))] at hmul
          exact lt_trans' hstep2 hstep1
        have hu_lt1 : u - 1 < 0 := by
          have h1 := lt_trans' (div_pos' hL2_pos (RealLogField.mul_pos (ofNatR_pos (by decide : 2 > 0)) hd_pos)) h1u_gt
          have h2 := add_lt_add_right' h1 (u - 1)
          rw [RealLogField.zero_add] at h2
          have e1 : (1 - u) + (u - 1) = 0 := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                RealLogField.add_assoc, ← RealLogField.add_assoc (-u) u, neg_add_cancel',
                RealLogField.zero_add, RealLogField.add_neg_cancel]
          rwa [e1] at h2
        rw [absVal_of_neg hu_lt1]
        have hflip : -(u - 1) = 1 - u := by
          have hs : (u - 1) + (1 - u) = 0 := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
                RealLogField.add_assoc, ← RealLogField.add_assoc (-1) 1, neg_add_cancel',
                RealLogField.zero_add, RealLogField.add_neg_cancel]
          have h2 := congrArg (-(u - 1) + ·) hs
          rw [← RealLogField.add_assoc, neg_add_cancel', RealLogField.zero_add, add_zero'] at h2
          exact h2.symm
        rwa [hflip]
  · -- Non-positive case `x ≤ 0`: `|α - x/y| ≥ α > (L2_lo / (2 d)) * α ≥ LHS`!
    have htriv := hLHS_le_triv y hy
    have hcoeff_lt1 : RealLogField.ofQ (R := R) L2_lo / (ofNatR 2 * ofNatR d) < 1 := by
      have h2d_pos : (0 : R) < ofNatR 2 * ofNatR d := RealLogField.mul_pos (ofNatR_pos (by decide : 2 > 0)) hd_pos
      rw [div_lt_iff' h2d_pos, RealLogField.one_mul]
      have h1le2d : (1 : R) ≤ ofNatR 2 * ofNatR d := by
        rw [← ofNatR_mul]
        have h1 : (1 : R) = ofNatR 1 := RealLogField.ofQ_one.symm
        rw [h1]; exact ofNatR_le (by omega)
      exact lt_of_lt_of_le' hL2_lt1 h1le2d
    have hlt_α : (RealLogField.ofQ (R := R) L2_lo / (ofNatR 2 * ofNatR d)) * α < α := by
      have := mul_lt_mul_of_pos_right' hα_pos hcoeff_lt1
      rwa [RealLogField.one_mul] at this
    have hx_le0 : ofIntR (R := R) x ≤ 0 := by
      rw [← RealLogField.ofQ_zero]
      exact RealLogField.ofQ_le_iff.mpr (by show x * 1 ≤ 0 * 1; omega)
    have hdiv_le0 : ofIntR (R := R) x / ofNatR y ≤ 0 := by
      rw [RealLogField.div_eq_mul_inv]
      have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hy_pos)) hx_le0
      rwa [zero_mul'] at h1
    have hneg_ge0 : (0 : R) ≤ -(ofIntR x / ofNatR y) := by
      have := neg_le_neg' hdiv_le0
      have hneg0 : -(0 : R) = 0 := by
        have := RealLogField.add_neg_cancel (0 : R); rwa [RealLogField.zero_add] at this
      rwa [hneg0] at this
    have hge_α : α ≤ α - ofIntR x / ofNatR y := by
      rw [RealLogField.sub_eq_add_neg]
      have h1 := RealLogField.add_le_add_left hneg_ge0 α
      rwa [add_zero'] at h1
    have hnonneg : (0 : R) ≤ α - ofIntR x / ofNatR y := RealLogField.le_trans (le_of_lt' hα_pos) hge_α
    rw [absVal_of_nonneg hnonneg]
    exact lt_of_le_of_lt' htriv (lt_of_lt_of_le' hlt_α hge_α)

end RealLogField
end BinomialIrrThue

