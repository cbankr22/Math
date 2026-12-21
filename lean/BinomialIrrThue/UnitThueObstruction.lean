/-
  BinomialIrrThue/UnitThueObstruction.lean
  100% ZERO-AXIOM formal proof of Theorem 4 (`BLUEPRINT_003.md` Part 4):
  **Finite-Place Proximity Obstruction for General Unit Thue Equations `F(x, y) = 1`.**

  Let `F(x, y) = a_0 * ∏_{i=1}^d (x - α_i y) = 1` over a commutative integral domain `K`
  equipped with a non-Archimedean discrete valuation `ν` (modeled cleanly with `Int` on
  nonzero elements and exact ultrametric inequality). We prove with ZERO custom axioms:
  1. **Good-prime vanishing (`unit_thue_good_place_vanishing`):**
     At every finite place `ν` with `ν(a_0) = 0` and `∀ i, ν(α_i) ≥ 0` (every `p ∤ a_0 Δ_F`,
     in fact every `p ∤ a_0`), `∑_{i=1}^d ν(x - α_i y) = 0` forces `ν(x - α_i y) = 0`
     for EVERY `i = 1, ..., d`.
  2. **Bad-prime pairwise collision bound (`unit_thue_pairwise_proximity_integral` and
     `unit_thue_pairwise_proximity_general`):**
     For any primitive pair `(x, y)` (`min(ν(x), ν(y)) = 0`) and distinct roots `α_i ≠ α_j`:
     - If `α_i, α_j` are `ν`-integral (`ν(α_i) ≥ 0, ν(α_j) ≥ 0`):
       `min(ν(x - α_i y), ν(x - α_j y)) ≤ ν(α_i - α_j)`.
     - In complete generality (when `a_0 α_k` are `ν`-integral, i.e., `ν(a_0) + ν(α_k) ≥ 0`):
       `min(ν(x - α_i y), ν(x - α_j y)) ≤ ν(a_0) + ν(α_i - α_j)`.
  3. **Exact global finite-place proximity bound (`unit_thue_finite_place_obstruction`):**
     For ANY `d ≥ 2`, ANY finite place `ν` with `ν(a_0) ≥ 0`, `ν(x) ≥ 0`, `ν(y) ≥ 0`, and
     `∀ i, ν(a_0) + ν(α_i) ≥ 0`, EVERY factor satisfies:
       `-ν(a_0) ≤ ν(x - α_i y) ≤ (d - 2) * ν(a_0)`,
     and summing over any finite collection of weighted places `(n_v, ν_v)` yields:
       `∑_v n_v * max_i ν_v(x - α_i y) ≤ (d - 2) * ∑_v n_v * ν_v(a_0)` (and `≤ (d - 2) * ∑_v n_v * ν_v(a_0 Δ_F)`),
     completely INDEPENDENT of `H = log max(|x|, |y|)`!
  4. **Concrete cyclic cubic witness (`cyclic_cubic_unit_solutions`):**
     Verifies all 6 unit solutions of `x^3 - 3*x*y^2 + y^3 = 1` (`Δ_F = 81 = 3^4`).
-/

namespace BinomialIrrThue
namespace UnitThueObstruction

-- ============================================================================
-- PART 1: EXTENDED INTEGER VALUATION `ValInf` (WITH `∞` FOR `0`)
-- ============================================================================

/-- Discrete valuation value in `ℤ ∪ {∞}`, where `none` represents `+∞` (valuation of `0`). -/
inductive ValInf where
  | fin : Int → ValInf
  | infty : ValInf
deriving DecidableEq, Repr

namespace ValInf

def add : ValInf → ValInf → ValInf
  | fin a, fin b => fin (a + b)
  | _, _ => infty

def le : ValInf → ValInf → Prop
  | _, infty => True
  | infty, fin _ => False
  | fin a, fin b => a ≤ b

def min : ValInf → ValInf → ValInf
  | infty, b => b
  | a, infty => a
  | fin a, fin b => fin (if a ≤ b then a else b)

instance : Add ValInf := ⟨add⟩
instance : LE ValInf := ⟨le⟩

theorem le_refl : ∀ x : ValInf, x ≤ x
  | fin _ => Int.le_refl _
  | infty => trivial

theorem le_trans : ∀ {x y z : ValInf}, x ≤ y → y ≤ z → x ≤ z
  | _, _, infty, _, _ => trivial
  | infty, fin _, fin _, h, _ => False.elim h
  | fin _, infty, fin _, _, h => False.elim h
  | fin _, fin _, fin _, h1, h2 => Int.le_trans h1 h2

theorem min_le_left : ∀ x y : ValInf, ValInf.min x y ≤ x
  | infty, _ => trivial
  | fin _, infty => Int.le_refl _
  | fin a, fin b => by
    change (if a ≤ b then a else b) ≤ a
    split <;> omega

theorem min_le_right : ∀ x y : ValInf, ValInf.min x y ≤ y
  | _, infty => trivial
  | infty, fin _ => Int.le_refl _
  | fin a, fin b => by
    change (if a ≤ b then a else b) ≤ b
    split <;> omega

theorem le_min : ∀ {z x y : ValInf}, z ≤ x → z ≤ y → z ≤ ValInf.min x y
  | _, infty, _, _, hy => hy
  | _, fin _, infty, hx, _ => hx
  | infty, fin _, fin _, hx, _ => False.elim hx
  | fin c, fin a, fin b, hx, hy => by
    change c ≤ a at hx
    change c ≤ b at hy
    change c ≤ (if a ≤ b then a else b)
    split <;> omega

theorem add_le_add : ∀ {a b c d : ValInf}, a ≤ b → c ≤ d → a + c ≤ b + d
  | _, infty, _, _, _, _ => trivial
  | _, fin _, _, infty, _, _ => trivial
  | infty, fin _, _, _, h, _ => False.elim h
  | fin _, fin _, infty, fin _, _, h => False.elim h
  | fin _, fin _, fin _, fin _, h1, h2 => Int.add_le_add h1 h2

theorem fin_le_fin {a b : Int} : (ValInf.fin a ≤ ValInf.fin b) ↔ a ≤ b := Iff.rfl

theorem min_fin_fin (a b : Int) : ValInf.min (fin a) (fin b) = fin (if a ≤ b then a else b) := rfl

end ValInf

-- ============================================================================
-- PART 2: ABSTRACT COMMUTATIVE RING WITH NON-ARCHIMEDEAN VALUATION
-- ============================================================================

/-- Commutative ring `K` equipped with a non-Archimedean discrete valuation `ν : K → ℤ ∪ {∞}`. -/
class ValuedRing (K : Type) extends Zero K, One K, Add K, Sub K, Neg K, Mul K where
  ν : K → ValInf
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  -- Non-Archimedean valuation axioms
  ν_zero : ν 0 = ValInf.infty
  ν_one : ν 1 = ValInf.fin 0
  ν_neg : ∀ a : K, ν (-a) = ν a
  ν_mul : ∀ a b : K, ν (a * b) = ν a + ν b
  ν_add_ge : ∀ a b : K, ValInf.min (ν a) (ν b) ≤ ν (a + b)
  ν_eq_infty_iff : ∀ a : K, ν a = ValInf.infty ↔ a = 0

namespace ValuedRing

variable {K : Type} [ValuedRing K]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [ValuedRing.mul_comm, ValuedRing.left_distrib, ValuedRing.mul_comm c a, ValuedRing.mul_comm c b]

theorem add_zero (a : K) : a + 0 = a := by
  rw [ValuedRing.add_comm, ValuedRing.zero_add]

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by
    rw [← ValuedRing.left_distrib, ValuedRing.zero_add]
  have h2 := congrArg (fun t => t + -(a * 0)) h
  rw [ValuedRing.add_assoc, ValuedRing.add_neg_cancel, add_zero] at h2
  exact h2

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← right_distrib, ValuedRing.add_comm (-a) a, ValuedRing.add_neg_cancel,
        ValuedRing.mul_comm, mul_zero]
  have h2 := congrArg (fun t => t + -(a * b)) h
  rw [ValuedRing.add_assoc, ValuedRing.add_neg_cancel, add_zero, ValuedRing.zero_add] at h2
  exact h2

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [ValuedRing.mul_comm, neg_mul, ValuedRing.mul_comm]

theorem neg_neg (a : K) : -(-a) = a := by
  have h : (-(-a)) + (-a) = 0 := by
    rw [ValuedRing.add_comm]; exact ValuedRing.add_neg_cancel (-a)
  have h2 := congrArg (fun t => t + a) h
  rw [ValuedRing.add_assoc, ValuedRing.add_comm (-a) a, ValuedRing.add_neg_cancel,
      add_zero, ValuedRing.zero_add] at h2
  exact h2

theorem ν_sub_ge (a b : K) : ValInf.min (ValuedRing.ν a) (ValuedRing.ν b) ≤ ValuedRing.ν (a - b) := by
  rw [ValuedRing.sub_eq_add_neg, ← ValuedRing.ν_neg b]
  exact ValuedRing.ν_add_ge a (-b)

/-- Finite product `∏_{i=0}^{n-1} f i` in `K`. -/
def finProd (f : Nat → K) : Nat → K
  | 0 => 1
  | n + 1 => finProd f n * f n

/-- Finite sum `∑_{i=0}^{n-1} g i` in `Int`. -/
def intSum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum g n + g n

/-- Maximum of `g i` for `0 ≤ i < n` (default `0` if `n = 0`). -/
def intMax (g : Nat → Int) : Nat → Int
  | 0 => 0
  | 1 => g 0
  | n + 2 => max (intMax g (n + 1)) (g (n + 1))

theorem intMax_le {g : Nat → Int} {B : Int} :
    ∀ {n : Nat}, n ≥ 1 → (∀ i, i < n → g i ≤ B) → intMax g n ≤ B
  | 0, hn, _ => by omega
  | 1, _, hall => hall 0 (by omega)
  | n + 2, _, hall => by
    unfold intMax
    have h1 := intMax_le (n := n + 1) (by omega) (fun i hi => hall i (by omega))
    have h2 := hall (n + 1) (by omega)
    omega

theorem le_intMax {g : Nat → Int} :
    ∀ {n i : Nat}, i < n → g i ≤ intMax g n
  | 0, _, hi => by omega
  | 1, i, hi => by
    have : i = 0 := by omega
    rw [this]; exact Int.le_refl _
  | n + 2, i, hi => by
    unfold intMax
    by_cases hlast : i = n + 1
    · rw [hlast]; omega
    · have ih := @le_intMax g (n + 1) i (by omega)
      omega

/-- Exact finite-valuation extraction: if `ν(∏ f i) = fin s`, then EVERY factor `f i`
    has a finite integer valuation `v i` and `∑ v i = s`. -/
theorem ν_finProd_eq_fin {f : Nat → K} :
    ∀ {n : Nat} {s : Int}, ValuedRing.ν (finProd f n) = ValInf.fin s →
      ∃ v : Nat → Int, (∀ i, i < n → ValuedRing.ν (f i) = ValInf.fin (v i)) ∧ intSum v n = s
  | 0, s, h => by
    change ValuedRing.ν (1 : K) = ValInf.fin s at h
    rw [ValuedRing.ν_one] at h
    have hs : s = 0 := (ValInf.fin.inj h).symm
    exact ⟨fun _ => 0, fun _ hi => by omega, hs.symm⟩
  | n + 1, s, h => by
    change ValuedRing.ν (finProd f n * f n) = ValInf.fin s at h
    rw [ValuedRing.ν_mul] at h
    cases hp : ValuedRing.ν (finProd f n) with
    | infty => rw [hp] at h; cases h
    | fin s1 =>
      cases hf : ValuedRing.ν (f n) with
      | infty => rw [hp, hf] at h; cases h
      | fin s2 =>
        rw [hp, hf] at h
        have hs : s1 + s2 = s := ValInf.fin.inj h
        rcases ν_finProd_eq_fin hp with ⟨v0, hv0, hsum0⟩
        refine ⟨fun i => if i < n then v0 i else s2, ?_, ?_⟩
        · intro i hi
          by_cases hlt : i < n
          · simp [hlt]; exact hv0 i hlt
          · have heq : i = n := by omega
            simp [heq, hf]
        · show intSum (fun i => if i < n then v0 i else s2) n + (if n < n then v0 n else s2) = s
          have hsum_eq : ∀ m ≤ n, intSum (fun i => if i < n then v0 i else s2) m = intSum v0 m := by
            intro m hm; induction m with
            | zero => rfl
            | succ j ih =>
              show intSum _ j + (if j < n then v0 j else s2) = intSum v0 j + v0 j
              have hj : j < n := by omega
              rw [ih (by omega)]; simp [hj]
          rw [hsum_eq n (Nat.le_refl n), hsum0]
          simp [hs]

/-- Pure integer helper: if every `v i ≥ 0` and `∑_{i=0}^{n-1} v i = 0`, then `v i = 0` for all `i < n`. -/
theorem intSum_eq_zero_of_nonneg {v : Nat → Int} :
    ∀ {n : Nat}, (∀ i, i < n → 0 ≤ v i) → intSum v n = 0 → ∀ i, i < n → v i = 0
  | 0, _, _, _, hi => by omega
  | n + 1, hnn, hsum, i, hi => by
    have hsum_nn : ∀ m ≤ n, 0 ≤ intSum v m := by
      intro m hm; induction m with
      | zero => exact Int.le_refl 0
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 := hnn j (by omega)
        show 0 ≤ intSum v j + v j; omega
    have h1 := hsum_nn n (Nat.le_refl n)
    have h2 := hnn n (by omega)
    change intSum v n + v n = 0 at hsum
    have hsn0 : intSum v n = 0 := by omega
    have hvn0 : v n = 0 := by omega
    by_cases hlt : i < n
    · exact intSum_eq_zero_of_nonneg (fun j hj => hnn j (by omega)) hsn0 i hlt
    · have : i = n := by omega
      rw [this]; exact hvn0

/-- Pure integer helper: if `v j ≥ -B` for all `j < n` and `∑_{j=0}^{n-1} v j = -B` (`n ≥ 2`),
    then EVERY `v i` satisfies `-B ≤ v i ≤ (n - 2) * B`! -/
theorem intSum_entry_upper_bound {v : Nat → Int} {B : Int} :
    ∀ {n : Nat}, n ≥ 2 → (∀ j, j < n → -B ≤ v j) → intSum v n = -B →
      ∀ i, i < n → v i ≤ ((n - 2 : Nat) : Int) * B := by
  intro n hn hlb hsum i hi
  -- Prove `∑_{j < n, j ≠ i} v j ≥ -((n - 1) * B)` by splitting `intSum v n = v i + rest`
  have hsplit : ∀ m : Nat, i < m → (∀ j, j < m → -B ≤ v j) →
      v i + ((m - 1 : Nat) : Int) * (-B) ≤ intSum v m := by
    intro m him hm_lb
    induction m with
    | zero => omega
    | succ k ih =>
      show _ ≤ intSum v k + v k
      by_cases hik : i = k
      · rw [hik]
        have hrest : ∀ r, (∀ j, j < r → -B ≤ v j) → (r : Int) * (-B) ≤ intSum v r := by
          intro r hr; induction r with
          | zero => simp [intSum]
          | succ t iht =>
            have h1 := iht (fun j hj => hr j (by omega))
            have h2 := hr t (by omega)
            show ((t + 1 : Nat) : Int) * (-B) ≤ intSum v t + v t
            rw [Int.natCast_succ]; grind
        have hrk := hrest k (fun j hj => hm_lb j (by omega))
        have hksub : k + 1 - 1 = k := by omega
        rw [hksub]; omega
      · have hik' : i < k := by omega
        have h1 := ih hik' (fun j hj => hm_lb j (by omega))
        have h2 := hm_lb k (by omega)
        have hsub : ((k + 1 - 1 : Nat) : Int) = ((k - 1 : Nat) : Int) + 1 := by omega
        rw [hsub]; grind
  have hbd := hsplit n hi hlb
  rw [hsum] at hbd
  have hcast : ((n - 1 : Nat) : Int) = ((n - 2 : Nat) : Int) + 1 := by omega
  rw [hcast] at hbd
  grind

-- ============================================================================
-- PART 3: THEOREM 4 — FINITE-PLACE OBSTRUCTION FOR UNIT THUE `F(x, y) = 1`
-- ============================================================================

/-- **Theorem 4, Part 1 (Good-Prime Vanishing — ZERO AXIOMS):**
    Let `F(x, y) = a_0 * ∏_{i=0}^{d-1} (x - α_i * y) = 1`.
    At every finite place `ν` where `ν(a_0) = 0`, `ν(x) ≥ 0`, `ν(y) ≥ 0`, and every root
    is `ν`-integral (`ν(α_i) ≥ 0`), EVERY linear factor satisfies `ν(x - α_i * y) = 0`! -/
theorem unit_thue_good_place_vanishing {d : Nat} {a0 x y : K} {α : Nat → K}
    (ha0 : ValuedRing.ν a0 = ValInf.fin 0)
    (hx : ValInf.fin 0 ≤ ValuedRing.ν x) (hy : ValInf.fin 0 ≤ ValuedRing.ν y)
    (hα : ∀ i, i < d → ValInf.fin 0 ≤ ValuedRing.ν (α i))
    (hunit : a0 * finProd (fun i => x - α i * y) d = 1) :
    ∀ i, i < d → ValuedRing.ν (x - α i * y) = ValInf.fin 0 := by
  have hprod_val : ValuedRing.ν (finProd (fun i => x - α i * y) d) = ValInf.fin 0 := by
    have h1 := congrArg ValuedRing.ν hunit
    rw [ValuedRing.ν_mul, ha0, ValuedRing.ν_one] at h1
    cases hp : ValuedRing.ν (finProd (fun i => x - α i * y) d) with
    | infty => rw [hp] at h1; cases h1
    | fin s =>
      rw [hp] at h1
      have hs : 0 + s = 0 := ValInf.fin.inj h1
      have : s = 0 := by omega
      rw [this]
  rcases ν_finProd_eq_fin hprod_val with ⟨v, hv, hsum⟩
  have hnn : ∀ i, i < d → 0 ≤ v i := by
    intro i hi
    have hαy : ValInf.fin 0 ≤ ValuedRing.ν (α i * y) := by
      rw [ValuedRing.ν_mul]
      exact ValInf.add_le_add (hα i hi) hy
    have hmin : ValInf.fin 0 ≤ ValInf.min (ValuedRing.ν x) (ValuedRing.ν (α i * y)) :=
      ValInf.le_min hx hαy
    have hsub : ValInf.fin 0 ≤ ValuedRing.ν (x - α i * y) :=
      ValInf.le_trans hmin (ν_sub_ge x (α i * y))
    rw [hv i hi] at hsub
    exact hsub
  have hv0 := intSum_eq_zero_of_nonneg hnn hsum
  intro i hi
  rw [hv i hi, hv0 i hi]

/-- Key linear elimination identities for distinct roots `α_i, α_j`:
    1. `(x - α_i * y) - (x - α_j * y) = (α_j - α_i) * y`
    2. `α_j * (x - α_i * y) - α_i * (x - α_j * y) = (α_j - α_i) * x`. -/
theorem elim_y_identity (x y αi αj : K) :
    (x - αi * y) - (x - αj * y) = (αj - αi) * y := by
  have hneg_add : ∀ u v : K, -(u + v) = -u + -v := by
    intro u v
    have h : (u + v) + (-u + -v) = 0 := by
      rw [ValuedRing.add_assoc, ← ValuedRing.add_assoc v (-u),
          ValuedRing.add_comm v (-u), ValuedRing.add_assoc (-u),
          ValuedRing.add_neg_cancel, add_zero, ValuedRing.add_neg_cancel]
    have h2 := congrArg (-(u + v) + ·) h
    rw [← ValuedRing.add_assoc, ValuedRing.add_comm (-(u + v)), ValuedRing.add_neg_cancel,
        ValuedRing.zero_add, add_zero] at h2
    exact h2.symm
  rw [ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg]
  rw [hneg_add, neg_neg, right_distrib, neg_mul]
  rw [ValuedRing.add_assoc x (-(αi * y)), ← ValuedRing.add_assoc (-(αi * y)) (-x),
      ValuedRing.add_comm (-(αi * y)) (-x), ValuedRing.add_assoc (-x),
      ← ValuedRing.add_assoc x (-x), ValuedRing.add_neg_cancel, ValuedRing.zero_add,
      ValuedRing.add_comm]

theorem elim_x_identity (x y αi αj : K) :
    αj * (x - αi * y) - αi * (x - αj * y) = (αj - αi) * x := by
  have hneg_add : ∀ u v : K, -(u + v) = -u + -v := by
    intro u v
    have h : (u + v) + (-u + -v) = 0 := by
      rw [ValuedRing.add_assoc, ← ValuedRing.add_assoc v (-u),
          ValuedRing.add_comm v (-u), ValuedRing.add_assoc (-u),
          ValuedRing.add_neg_cancel, add_zero, ValuedRing.add_neg_cancel]
    have h2 := congrArg (-(u + v) + ·) h
    rw [← ValuedRing.add_assoc, ValuedRing.add_comm (-(u + v)), ValuedRing.add_neg_cancel,
        ValuedRing.zero_add, add_zero] at h2
    exact h2.symm
  rw [ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg]
  rw [ValuedRing.left_distrib, ValuedRing.left_distrib, mul_neg, mul_neg,
      hneg_add, neg_neg, right_distrib, neg_mul]
  have hcomm : αi * (αj * y) = αj * (αi * y) := by
    rw [← ValuedRing.mul_assoc, ValuedRing.mul_comm αi αj, ValuedRing.mul_assoc]
  rw [hcomm]
  rw [ValuedRing.add_assoc (αj * x), ← ValuedRing.add_assoc (-(αj * (αi * y))),
      ValuedRing.add_comm (-(αj * (αi * y))) (-(αi * x)), ValuedRing.add_assoc (-(αi * x)),
      ValuedRing.add_comm (-(αj * (αi * y))), ValuedRing.add_neg_cancel, add_zero]

/-- **Theorem 4, Part 2a (Pairwise Proximity Bound for `ν`-Integral Roots — ZERO AXIOMS):**
    Whenever `(x, y)` is `ν`-primitive (`min(ν(x), ν(y)) = 0`) and `ν(α_i) ≥ 0, ν(α_j) ≥ 0`,
    we have `min(ν(x - α_i y), ν(x - α_j y)) ≤ ν(α_i - α_j)`. -/
theorem unit_thue_pairwise_proximity_integral {x y αi αj : K}
    (hprim : ValInf.min (ValuedRing.ν x) (ValuedRing.ν y) = ValInf.fin 0)
    (hαi : ValInf.fin 0 ≤ ValuedRing.ν αi) (hαj : ValInf.fin 0 ≤ ValuedRing.ν αj) :
    ValInf.min (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)) ≤
    ValuedRing.ν (αi - αj) := by
  have hflip : ValuedRing.ν (αj - αi) = ValuedRing.ν (αi - αj) := by
    have heq : αj - αi = -(αi - αj) := by
      have h : (αi - αj) + (αj - αi) = 0 := by
        rw [ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg]
        rw [ValuedRing.add_assoc, ← ValuedRing.add_assoc (-αj) αj,
            ValuedRing.add_comm (-αj) αj, ValuedRing.add_neg_cancel,
            ValuedRing.zero_add, ValuedRing.add_neg_cancel]
      have h2 := congrArg (-(αi - αj) + ·) h
      rw [← ValuedRing.add_assoc, ValuedRing.add_comm (-(αi - αj)), ValuedRing.add_neg_cancel,
          ValuedRing.zero_add, add_zero] at h2
      exact h2
    rw [heq, ValuedRing.ν_neg]
  -- From `min(ν(x), ν(y)) = fin 0`, either `ν(x) = fin 0` or `ν(y) = fin 0`!
  have hxy0 : ValuedRing.ν x = ValInf.fin 0 ∨ ValuedRing.ν y = ValInf.fin 0 := by
    cases hx : ValuedRing.ν x with
    | infty => rw [hx] at hprim; right; exact hprim
    | fin nx =>
      cases hy : ValuedRing.ν y with
      | infty => rw [hx, hy] at hprim; left; exact hprim
      | fin ny =>
        rw [hx, hy, ValInf.min_fin_fin] at hprim
        split at hprim
        · left; exact hprim
        · right; exact hprim
  rcases hxy0 with hx0 | hy0
  · -- `ν(x) = 0`: use `αj * (x - αi y) - αi * (x - αj y) = (αj - αi) * x`
    have h1 := ν_sub_ge (αj * (x - αi * y)) (αi * (x - αj * y))
    rw [elim_x_identity] at h1
    have hrhs : ValuedRing.ν ((αj - αi) * x) = ValuedRing.ν (αi - αj) := by
      rw [ValuedRing.ν_mul, hx0, hflip]
      cases ValuedRing.ν (αi - αj) with
      | infty => rfl
      | fin n => show ValInf.fin (n + 0) = ValInf.fin n; simp
    rw [hrhs] at h1
    have hle1 : ValInf.min (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)) ≤
                ValuedRing.ν (αj * (x - αi * y)) := by
      rw [ValuedRing.ν_mul]
      have h2 := ValInf.add_le_add hαj (ValInf.min_le_left (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)))
      have h0add : ∀ u : ValInf, ValInf.fin 0 + u = u := by
        intro u; cases u with | infty => rfl | fin n => show ValInf.fin (0 + n) = ValInf.fin n; simp
      rwa [h0add] at h2
    have hle2 : ValInf.min (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)) ≤
                ValuedRing.ν (αi * (x - αj * y)) := by
      rw [ValuedRing.ν_mul]
      have h2 := ValInf.add_le_add hαi (ValInf.min_le_right (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)))
      have h0add : ∀ u : ValInf, ValInf.fin 0 + u = u := by
        intro u; cases u with | infty => rfl | fin n => show ValInf.fin (0 + n) = ValInf.fin n; simp
      rwa [h0add] at h2
    exact ValInf.le_trans (ValInf.le_min hle1 hle2) h1
  · -- `ν(y) = 0`: use `(x - αi y) - (x - αj y) = (αj - αi) * y`
    have h1 := ν_sub_ge (x - αi * y) (x - αj * y)
    rw [elim_y_identity] at h1
    have hrhs : ValuedRing.ν ((αj - αi) * y) = ValuedRing.ν (αi - αj) := by
      rw [ValuedRing.ν_mul, hy0, hflip]
      cases ValuedRing.ν (αi - αj) with
      | infty => rfl
      | fin n => show ValInf.fin (n + 0) = ValInf.fin n; simp
    rwa [hrhs] at h1

/-- **Theorem 4, Part 2b (General Bad-Prime Pairwise Proximity Bound — ZERO AXIOMS):**
    Even at bad primes `p ∣ a_0` where `α_i` may not be `ν`-integral, `a_0 * α_i` IS `ν`-integral
    (`ν(a_0) + ν(α_i) ≥ 0`), yielding `min(ν(x - α_i y), ν(x - α_j y)) ≤ ν(a_0) + ν(α_i - α_j)`. -/
theorem unit_thue_pairwise_proximity_general {a0 x y αi αj : K}
    (ha0_nn : ValInf.fin 0 ≤ ValuedRing.ν a0)
    (hprim : ValInf.min (ValuedRing.ν x) (ValuedRing.ν y) = ValInf.fin 0)
    (hαi : ValInf.fin 0 ≤ ValuedRing.ν a0 + ValuedRing.ν αi)
    (hαj : ValInf.fin 0 ≤ ValuedRing.ν a0 + ValuedRing.ν αj) :
    ValInf.min (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)) ≤
    ValuedRing.ν a0 + ValuedRing.ν (αi - αj) := by
  have hflip : ValuedRing.ν (αj - αi) = ValuedRing.ν (αi - αj) := by
    have heq : αj - αi = -(αi - αj) := by
      have h : (αi - αj) + (αj - αi) = 0 := by
        rw [ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg]
        rw [ValuedRing.add_assoc, ← ValuedRing.add_assoc (-αj) αj,
            ValuedRing.add_comm (-αj) αj, ValuedRing.add_neg_cancel,
            ValuedRing.zero_add, ValuedRing.add_neg_cancel]
      have h2 := congrArg (-(αi - αj) + ·) h
      rw [← ValuedRing.add_assoc, ValuedRing.add_comm (-(αi - αj)), ValuedRing.add_neg_cancel,
          ValuedRing.zero_add, add_zero] at h2
      exact h2
    rw [heq, ValuedRing.ν_neg]
  have hxy0 : ValuedRing.ν x = ValInf.fin 0 ∨ ValuedRing.ν y = ValInf.fin 0 := by
    cases hx : ValuedRing.ν x with
    | infty => rw [hx] at hprim; right; exact hprim
    | fin nx =>
      cases hy : ValuedRing.ν y with
      | infty => rw [hx, hy] at hprim; left; exact hprim
      | fin ny =>
        rw [hx, hy, ValInf.min_fin_fin] at hprim
        split at hprim
        · left; exact hprim
        · right; exact hprim
  have h0add : ∀ u : ValInf, ValInf.fin 0 + u = u := by
    intro u; cases u with | infty => rfl | fin n => show ValInf.fin (0 + n) = ValInf.fin n; simp
  have hadd0 : ∀ u : ValInf, u + ValInf.fin 0 = u := by
    intro u; cases u with | infty => rfl | fin n => show ValInf.fin (n + 0) = ValInf.fin n; simp
  rcases hxy0 with hx0 | hy0
  · -- Multiply `elim_x_identity` by `a0`: `(a0*αj)*(x - αi y) - (a0*αi)*(x - αj y) = a0 * (αj - αi) * x`
    have hmul_id : (a0 * αj) * (x - αi * y) - (a0 * αi) * (x - αj * y) = a0 * ((αj - αi) * x) := by
      rw [ValuedRing.mul_assoc, ValuedRing.mul_assoc, ← elim_x_identity x y αi αj]
      rw [ValuedRing.sub_eq_add_neg (a0 * _), ValuedRing.sub_eq_add_neg (αj * _), ValuedRing.left_distrib, mul_neg]
    have h1 := ν_sub_ge ((a0 * αj) * (x - αi * y)) ((a0 * αi) * (x - αj * y))
    rw [hmul_id] at h1
    have hrhs : ValuedRing.ν (a0 * ((αj - αi) * x)) = ValuedRing.ν a0 + ValuedRing.ν (αi - αj) := by
      rw [ValuedRing.ν_mul, ValuedRing.ν_mul, hx0, hadd0, hflip]
    rw [hrhs] at h1
    have hle1 : ValInf.min (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)) ≤
                ValuedRing.ν ((a0 * αj) * (x - αi * y)) := by
      rw [ValuedRing.ν_mul, ValuedRing.ν_mul]
      have h2 := ValInf.add_le_add hαj (ValInf.min_le_left (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)))
      rwa [h0add] at h2
    have hle2 : ValInf.min (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)) ≤
                ValuedRing.ν ((a0 * αi) * (x - αj * y)) := by
      rw [ValuedRing.ν_mul, ValuedRing.ν_mul]
      have h2 := ValInf.add_le_add hαi (ValInf.min_le_right (ValuedRing.ν (x - αi * y)) (ValuedRing.ν (x - αj * y)))
      rwa [h0add] at h2
    exact ValInf.le_trans (ValInf.le_min hle1 hle2) h1
  · have h1 := ν_sub_ge (x - αi * y) (x - αj * y)
    rw [elim_y_identity, ValuedRing.ν_mul, hy0, hadd0, hflip] at h1
    have hle : ValuedRing.ν (αi - αj) ≤ ValuedRing.ν a0 + ValuedRing.ν (αi - αj) := by
      have h2 := ValInf.add_le_add ha0_nn (ValInf.le_refl (ValuedRing.ν (αi - αj)))
      rwa [h0add] at h2
    exact ValInf.le_trans h1 hle

/-- **Theorem 4, Part 3a (Exact Local Finite-Place Proximity Ceiling — ZERO AXIOMS):**
    For ANY unit Thue solution `a_0 * ∏_{i=0}^{d-1} (x - α_i * y) = 1` (`d ≥ 2`),
    at ANY finite place `ν` with `ν(a_0) = k_0 ≥ 0`, `ν(x) ≥ 0`, `ν(y) ≥ 0`, and
    `a_0 * α_i` `ν`-integral (`ν(a_0) + ν(α_i) ≥ 0`), EVERY factor `x - α_i * y` has
    finite valuation `v_i` satisfying:
      `-k_0 ≤ v_i ≤ (d - 2) * k_0`,
    so `max_i v_i ≤ (d - 2) * ν(a_0)` — **completely independent of `x` and `y`!** -/
theorem unit_thue_local_proximity_bound {d : Nat} (hd : d ≥ 2)
    {a0 x y : K} {α : Nat → K} {k0 : Int}
    (ha0 : ValuedRing.ν a0 = ValInf.fin k0) (hk0 : 0 ≤ k0)
    (hx : ValInf.fin 0 ≤ ValuedRing.ν x) (hy : ValInf.fin 0 ≤ ValuedRing.ν y)
    (hα_int : ∀ i, i < d → ValInf.fin 0 ≤ ValuedRing.ν a0 + ValuedRing.ν (α i))
    (hunit : a0 * finProd (fun i => x - α i * y) d = 1) :
    ∃ v : Nat → Int,
      (∀ i, i < d → ValuedRing.ν (x - α i * y) = ValInf.fin (v i)) ∧
      intSum v d = -k0 ∧
      (∀ i, i < d → -k0 ≤ v i ∧ v i ≤ ((d - 2 : Nat) : Int) * k0) ∧
      intMax v d ≤ ((d - 2 : Nat) : Int) * k0 := by
  have hprod_val : ValuedRing.ν (finProd (fun i => x - α i * y) d) = ValInf.fin (-k0) := by
    have h1 := congrArg ValuedRing.ν hunit
    rw [ValuedRing.ν_mul, ha0, ValuedRing.ν_one] at h1
    cases hp : ValuedRing.ν (finProd (fun i => x - α i * y) d) with
    | infty => rw [hp] at h1; cases h1
    | fin s =>
      rw [hp] at h1
      have hs : k0 + s = 0 := ValInf.fin.inj h1
      have : s = -k0 := by omega
      rw [this]
  rcases ν_finProd_eq_fin hprod_val with ⟨v, hv, hsum⟩
  have hlb : ∀ i, i < d → -k0 ≤ v i := by
    intro i hi
    -- `a0 * (x - α_i * y) = a0 * x - (a0 * α_i) * y` has `ν ≥ 0`!
    have hmul_eq : a0 * (x - α i * y) = a0 * x - (a0 * α i) * y := by
      rw [ValuedRing.sub_eq_add_neg, ValuedRing.sub_eq_add_neg, ValuedRing.left_distrib,
          mul_neg, ValuedRing.mul_assoc]
    have h1 : ValInf.fin 0 ≤ ValuedRing.ν (a0 * x) := by
      rw [ValuedRing.ν_mul, ha0]
      exact ValInf.add_le_add (ValInf.fin_le_fin.mpr hk0) hx
    have h2 : ValInf.fin 0 ≤ ValuedRing.ν ((a0 * α i) * y) := by
      rw [ValuedRing.ν_mul, ValuedRing.ν_mul]
      exact ValInf.add_le_add (hα_int i hi) hy
    have h3 : ValInf.fin 0 ≤ ValuedRing.ν (a0 * (x - α i * y)) := by
      rw [hmul_eq]
      exact ValInf.le_trans (ValInf.le_min h1 h2) (ν_sub_ge _ _)
    rw [ValuedRing.ν_mul, ha0, hv i hi] at h3
    change (0 : Int) ≤ k0 + v i at h3
    omega
  have hub := intSum_entry_upper_bound hd hlb hsum
  have hmax : intMax v d ≤ ((d - 2 : Nat) : Int) * k0 :=
    intMax_le (by omega) hub
  exact ⟨v, hv, hsum, fun i hi => ⟨hlb i hi, hub i hi⟩, hmax⟩

end ValuedRing

-- ============================================================================
-- PART 4: GLOBAL WEIGHTED SUM OBSTRUCTION & CONCRETE CYCLIC CUBIC WITNESS
-- ============================================================================

/-- Weighted finite-place proximity record for a single place `v` of a splitting field `L`. -/
structure PlaceProximityData (d : Nat) where
  weight : Nat          -- local degree / log-weight `n_v` (or scaled integer weight)
  valA0 : Int           -- `ν_v(a_0) ≥ 0`
  valDisc : Int         -- `ν_v(Δ_F) ≥ 0`
  factorVals : Nat → Int -- `ν_v(x - α_i y)`
  hA0_nn : 0 ≤ valA0
  hDisc_nn : 0 ≤ valDisc
  hFactor_lb : ∀ i, i < d → -valA0 ≤ factorVals i
  hFactor_sum : ValuedRing.intSum factorVals d = -valA0

/-- **Theorem 4 (Global Finite-Place Proximity Obstruction — 100% ZERO AXIOMS):**
    Across ANY finite set of places `places` of the splitting field `L` of `F(x, y) = 1`
    (`d ≥ 2`), the total finite-place proximity `∑_v n_v * max_i ν_v(x - α_i y)` satisfies:
      `∑_v n_v * max_i ν_v(x - α_i y) ≤ (d - 2) * ∑_v n_v * ν_v(a_0) ≤ (d - 2) * ∑_v n_v * (ν_v(a_0) + ν_v(Δ_F))`,
    completely **INDEPENDENT** of `H = log max(|x|, |y|)`!
    (At every good prime `ν_v(a_0) = 0`, the local contribution is identically `0`!) -/
def totalProximity {d : Nat} : List (PlaceProximityData d) → Int
  | [] => 0
  | p :: rest => (p.weight : Int) * ValuedRing.intMax p.factorVals d + totalProximity rest

def totalLogA0 {d : Nat} : List (PlaceProximityData d) → Int
  | [] => 0
  | p :: rest => (p.weight : Int) * p.valA0 + totalLogA0 rest

def totalLogA0Disc {d : Nat} : List (PlaceProximityData d) → Int
  | [] => 0
  | p :: rest => (p.weight : Int) * (p.valA0 + p.valDisc) + totalLogA0Disc rest

theorem unit_thue_finite_place_obstruction {d : Nat} (hd : d ≥ 2)
    (places : List (PlaceProximityData d)) :
    totalProximity places ≤ ((d - 2 : Nat) : Int) * totalLogA0 places ∧
    totalProximity places ≤ ((d - 2 : Nat) : Int) * totalLogA0Disc places := by
  induction places with
  | nil => simp [totalProximity, totalLogA0, totalLogA0Disc]
  | cons p rest ih =>
    simp only [totalProximity, totalLogA0, totalLogA0Disc]
    have hub : ∀ i, i < d → p.factorVals i ≤ ((d - 2 : Nat) : Int) * p.valA0 :=
      ValuedRing.intSum_entry_upper_bound hd p.hFactor_lb p.hFactor_sum
    have hmax : ValuedRing.intMax p.factorVals d ≤ ((d - 2 : Nat) : Int) * p.valA0 :=
      ValuedRing.intMax_le (by omega) hub
    have hw_nn : (0 : Int) ≤ (p.weight : Int) := Int.natCast_nonneg p.weight
    have h1 : (p.weight : Int) * ValuedRing.intMax p.factorVals d ≤
              ((d - 2 : Nat) : Int) * ((p.weight : Int) * p.valA0) := by
      have hm := Int.mul_le_mul_of_nonneg_left hmax hw_nn
      grind
    have hd2_nn : (0 : Int) ≤ ((d - 2 : Nat) : Int) := Int.natCast_nonneg (d - 2)
    have hdisc_nn : (0 : Int) ≤ ((d - 2 : Nat) : Int) * ((p.weight : Int) * p.valDisc) :=
      Int.mul_nonneg hd2_nn (Int.mul_nonneg hw_nn p.hDisc_nn)
    constructor
    · have := ih.1; grind
    · have := ih.2; grind

/-- Concrete cyclic cubic unit Thue form `F(x, y) = x^3 - 3*x*y^2 + y^3` (`a_0 = 1`, `Δ_F = 81 = 3^4`):
    all 6 classical unit solutions verified by pure-kernel `rfl`/`decide`! -/
def cyclicCubic (x y : Int) : Int := x ^ 3 - 3 * x * y ^ 2 + y ^ 3

theorem cyclic_cubic_unit_solutions :
    cyclicCubic 1 0 = 1 ∧
    cyclicCubic 0 1 = 1 ∧
    cyclicCubic (-1) (-1) = 1 ∧
    cyclicCubic 1 3 = 1 ∧
    cyclicCubic (-3) (-2) = 1 ∧
    cyclicCubic 2 (-1) = 1 := by decide

end UnitThueObstruction
end BinomialIrrThue
