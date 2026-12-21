/-
  WallSunSunATG/RankAndLTE.lean
  100% pure-Lean, ZERO-axiom formalization of:
  1. Exact ring arithmetic in `QuadRing P Q = (ℤ[X]/(X^2 - P X + Q))` represented explicitly
     as pairs `(a, b) : Int × Int`, with correspondence `α^n = (-Q U_{n-1}, U_n)`, `trace = V_n`,
     `norm = Q^n`.
  2. Pure-Lean Binomial Theorem in `QuadRing P Q`, Fermat's Little Theorem, Euler's Criterion
     (`legendre Δ p ∈ {+1, -1}`), and the Frobenius Theorem `p ∣ U_{p - (Δ/p)}`.
  3. Pure-Lean geometric-sum / binomial lifting in `ℤ[α]`: `U(m) ∣ U(s*m)` and
     `p ∥ U(m) ∧ p ∤ s → p ∥ U(s*m)`.
  4. Rank of apparition `rankApp P Q p` (`p ∣ U_m ↔ α(p) ∣ m`), odd-multiple characterization
     `p ∣ V_{2k} ↔ 4 ∣ α(p) ∧ (α(p)/4) ∣ k ∧ (k / (α(p)/4)) odd`, and the complete
     **Non-Lucas–Wieferich Criterion** (`non_lucas_wieferich_of_exact_dvd_V2k`).
  5. Multiplicative order `multOrd a p` and the **Non-Wieferich Criterion** for Theorem 3A.
-/
import WallSunSunATG.LucasArithmetic

namespace WallSunSunATG

-- ============================================================================
-- PART 1: BINOMIAL COEFFICIENTS & `p ∣ choose p k` FOR PRIME `p`
-- ============================================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold choose
    have hgt : ∀ a b : Nat, a < b → choose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a' ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' => unfold choose; rw [ih b' (by omega), ih (b' + 1) (by omega)]
    rw [choose_self n, hgt n (n + 1) (by omega)]

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold choose
    rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem choose_mul_eq : ∀ (n k : Nat),
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have h1 : ∀ m : Nat, choose m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => unfold choose; rw [choose_zero_right, ih]; omega
    rw [h1 (n + 2), choose_zero_right]; omega
  | n + 1, k + 1 => by
    have hrec : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    rw [hrec, Nat.mul_add]
    have ih1 := choose_mul_eq n k
    have ih2 := choose_mul_eq n (k + 1)
    have hsplit : (k + 2) * choose (n + 1) (k + 1) =
                  (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by grind
    rw [hsplit, ih1, ih2]
    have hrec2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [hrec2]; grind

/-- For prime `p` and `1 ≤ k ≤ p - 1`, `p ∣ choose p k`. -/
theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ choose p k := by
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hmul := choose_mul_eq (p - 1) (k - 1)
  rw [← hp_eq, ← hk_eq] at hmul
  have hdvd : p ∣ k * choose p k := ⟨choose (p - 1) (k - 1), hmul⟩
  have hcop : Nat.gcd p k = 1 := hp.coprime_of_not_dvd (fun h => by
    have := Nat.le_of_dvd (by omega) h; omega)
  exact nat_dvd_of_dvd_mul_left hcop hdvd

-- ============================================================================
-- PART 2: EXPLICIT QUADRATIC RING `ℤ[X]/(X^2 - P X + Q)` AS `Int × Int`
-- ============================================================================

/-- Ring operations on `ℤ[α] = ℤ[X]/(X^2 - P X + Q)` represented as `(a, b) ↦ a + b α`. -/
def qAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def qNeg (x : Int × Int) : Int × Int := (-x.1, -x.2)
def qScale (c : Int) (x : Int × Int) : Int × Int := (c * x.1, c * x.2)
def qMul (P Q : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - Q * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + P * x.2 * y.2)

def qPow (P Q : Int) (x : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => qMul P Q (qPow P Q x n) x

def qNorm (P Q : Int) (x : Int × Int) : Int :=
  x.1 * x.1 + P * x.1 * x.2 + Q * x.2 * x.2

def qTrace (P : Int) (x : Int × Int) : Int :=
  2 * x.1 + P * x.2

/-- Componentwise congruence modulo `m : Int` in `ℤ[α]`. -/
def qModEq (m : Int) (x y : Int × Int) : Prop :=
  m ∣ (x.1 - y.1) ∧ m ∣ (x.2 - y.2)

theorem qAdd_comm (x y : Int × Int) : qAdd x y = qAdd y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; unfold qAdd; congr 1 <;> omega

theorem qAdd_assoc (x y z : Int × Int) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩; unfold qAdd; congr 1 <;> omega

theorem qAdd_zero (x : Int × Int) : qAdd x (0, 0) = x := by
  rcases x with ⟨a, b⟩; unfold qAdd; simp

theorem qZero_add (x : Int × Int) : qAdd (0, 0) x = x := by
  rcases x with ⟨a, b⟩; unfold qAdd; simp

theorem qMul_comm (P Q : Int) (x y : Int × Int) : qMul P Q x y = qMul P Q y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; unfold qMul; congr 1 <;> grind

theorem qMul_assoc (P Q : Int) (x y z : Int × Int) :
    qMul P Q (qMul P Q x y) z = qMul P Q x (qMul P Q y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩; unfold qMul; congr 1 <;> grind

theorem qMul_one (P Q : Int) (x : Int × Int) : qMul P Q x (1, 0) = x := by
  rcases x with ⟨a, b⟩; unfold qMul; simp

theorem qOne_mul (P Q : Int) (x : Int × Int) : qMul P Q (1, 0) x = x := by
  rcases x with ⟨a, b⟩; unfold qMul; simp

theorem qMul_zero (P Q : Int) (x : Int × Int) : qMul P Q x (0, 0) = (0, 0) := by
  rcases x with ⟨a, b⟩; unfold qMul; simp

theorem qLeft_distrib (P Q : Int) (x y z : Int × Int) :
    qMul P Q x (qAdd y z) = qAdd (qMul P Q x y) (qMul P Q x z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  unfold qMul qAdd; congr 1 <;> grind

theorem qRight_distrib (P Q : Int) (x y z : Int × Int) :
    qMul P Q (qAdd x y) z = qAdd (qMul P Q x z) (qMul P Q y z) := by
  rw [qMul_comm, qLeft_distrib, qMul_comm P Q z x, qMul_comm P Q z y]

theorem qScale_mul_left (P Q c : Int) (x y : Int × Int) :
    qMul P Q (qScale c x) y = qScale c (qMul P Q x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨d, e⟩; unfold qMul qScale; congr 1 <;> grind

theorem qScale_mul_right (P Q c : Int) (x y : Int × Int) :
    qMul P Q x (qScale c y) = qScale c (qMul P Q x y) := by
  rw [qMul_comm, qScale_mul_left, qMul_comm]

theorem qScale_add (c : Int) (x y : Int × Int) :
    qScale c (qAdd x y) = qAdd (qScale c x) (qScale c y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨d, e⟩; unfold qScale qAdd; congr 1 <;> grind

theorem qAdd_scale (c d : Int) (x : Int × Int) :
    qScale (c + d) x = qAdd (qScale c x) (qScale d x) := by
  rcases x with ⟨a, b⟩; unfold qScale qAdd; congr 1 <;> grind

theorem qScale_one (x : Int × Int) : qScale 1 x = x := by
  rcases x with ⟨a, b⟩; unfold qScale; simp

theorem qScale_zero (x : Int × Int) : qScale 0 x = (0, 0) := by
  rcases x with ⟨a, b⟩; unfold qScale; simp

theorem qPow_add (P Q : Int) (x : Int × Int) (m : Nat) : ∀ n : Nat,
    qPow P Q x (m + n) = qMul P Q (qPow P Q x m) (qPow P Q x n)
  | 0 => by simp [qPow, qMul_one]
  | n + 1 => by
    rw [Nat.add_succ]
    show qMul P Q (qPow P Q x (m + n)) x = qMul P Q (qPow P Q x m) (qMul P Q (qPow P Q x n) x)
    rw [qPow_add P Q x m n, qMul_assoc]

theorem qPow_mul (P Q : Int) (x : Int × Int) (m : Nat) : ∀ n : Nat,
    qPow P Q x (m * n) = qPow P Q (qPow P Q x m) n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, qPow_add, qPow_mul P Q x m n]; rfl

theorem qPow_scalar (P Q c : Int) : ∀ n : Nat, qPow P Q (c, 0) n = (c ^ n, 0)
  | 0 => by simp [qPow]
  | n + 1 => by
    show qMul P Q (qPow P Q (c, 0) n) (c, 0) = (c ^ (n + 1), 0)
    rw [qPow_scalar P Q c n, Int.pow_succ]; unfold qMul; simp

theorem qPow_scale (P Q c : Int) (x : Int × Int) : ∀ n : Nat,
    qPow P Q (qScale c x) n = qScale (c ^ n) (qPow P Q x n)
  | 0 => by simp [qPow, qScale]
  | n + 1 => by
    show qMul P Q (qPow P Q (qScale c x) n) (qScale c x) = qScale (c ^ (n + 1)) (qMul P Q (qPow P Q x n) x)
    rw [qPow_scale P Q c x n, qScale_mul_left, qScale_mul_right, Int.pow_succ]
    rcases qMul P Q (qPow P Q x n) x with ⟨a, b⟩
    unfold qScale; congr 1 <;> grind

theorem qNorm_mul (P Q : Int) (x y : Int × Int) :
    qNorm P Q (qMul P Q x y) = qNorm P Q x * qNorm P Q y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; unfold qNorm qMul; grind

theorem qNorm_pow (P Q : Int) (x : Int × Int) : ∀ n : Nat,
    qNorm P Q (qPow P Q x n) = qNorm P Q x ^ n
  | 0 => by simp [qPow, qNorm]
  | n + 1 => by
    show qNorm P Q (qMul P Q (qPow P Q x n) x) = qNorm P Q x ^ (n + 1)
    rw [qNorm_mul, qNorm_pow P Q x n, Int.pow_succ]

/-- Exact correspondence: `α^n = (-Q * U_{n-1}, U_n)` for all `n ≥ 1`. -/
theorem qPow_alpha_eq (P Q : Int) : ∀ n : Nat,
    qPow P Q (0, 1) (n + 1) = (-Q * lucasU P Q n, lucasU P Q (n + 1))
  | 0 => by simp [qPow, qMul, lucasU]
  | n + 1 => by
    show qMul P Q (qPow P Q (0, 1) (n + 1)) (0, 1) = (-Q * lucasU P Q (n + 1), lucasU P Q (n + 2))
    rw [qPow_alpha_eq P Q n]
    unfold qMul
    have hrec : lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl
    rw [hrec]; congr 1 <;> grind

theorem qNorm_pow_alpha (P Q : Int) (n : Nat) :
    qNorm P Q (qPow P Q (0, 1) n) = Q ^ n := by
  rw [qNorm_pow]; unfold qNorm; simp

theorem qModEq_refl (m : Int) (x : Int × Int) : qModEq m x x := by
  unfold qModEq; simp

theorem qModEq_symm {m : Int} {x y : Int × Int} (h : qModEq m x y) : qModEq m y x := by
  refine ⟨?_, ?_⟩
  · have : y.1 - x.1 = -(x.1 - y.1) := by omega
    rw [this]; exact Int.dvd_neg.mpr h.1
  · have : y.2 - x.2 = -(x.2 - y.2) := by omega
    rw [this]; exact Int.dvd_neg.mpr h.2

theorem qModEq_trans {m : Int} {x y z : Int × Int} (h1 : qModEq m x y) (h2 : qModEq m y z) :
    qModEq m x z := by
  refine ⟨?_, ?_⟩
  · have : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by omega
    rw [this]; exact Int.dvd_add h1.1 h2.1
  · have : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := by omega
    rw [this]; exact Int.dvd_add h1.2 h2.2

theorem qModEq_add {m : Int} {x1 y1 x2 y2 : Int × Int}
    (h1 : qModEq m x1 y1) (h2 : qModEq m x2 y2) : qModEq m (qAdd x1 x2) (qAdd y1 y2) := by
  unfold qModEq qAdd at *
  refine ⟨?_, ?_⟩
  · have : x1.1 + x2.1 - (y1.1 + y2.1) = (x1.1 - y1.1) + (x2.1 - y2.1) := by omega
    rw [this]; exact Int.dvd_add h1.1 h2.1
  · have : x1.2 + x2.2 - (y1.2 + y2.2) = (x1.2 - y1.2) + (x2.2 - y2.2) := by omega
    rw [this]; exact Int.dvd_add h1.2 h2.2

theorem qModEq_mul_right (P Q : Int) {m : Int} {x y : Int × Int} (z : Int × Int)
    (h : qModEq m x y) : qModEq m (qMul P Q x z) (qMul P Q y z) := by
  rcases h.1 with ⟨k1, hk1⟩; rcases h.2 with ⟨k2, hk2⟩
  have hx1 : x.1 = y.1 + m * k1 := by omega
  have hx2 : x.2 = y.2 + m * k2 := by omega
  unfold qModEq qMul
  refine ⟨⟨k1 * z.1 - Q * k2 * z.2, ?_⟩, ⟨k1 * z.2 + k2 * z.1 + P * k2 * z.2, ?_⟩⟩
  · rw [hx1, hx2]; grind
  · rw [hx1, hx2]; grind

theorem qModEq_scale {m c1 c2 : Int} {x y : Int × Int} (hc : m ∣ (c1 - c2)) (h : qModEq m x y) :
    qModEq m (qScale c1 x) (qScale c2 y) := by
  rcases hc with ⟨kc, hkc⟩; rcases h.1 with ⟨k1, hk1⟩; rcases h.2 with ⟨k2, hk2⟩
  have hc1 : c1 = c2 + m * kc := by omega
  have hx1 : x.1 = y.1 + m * k1 := by omega
  have hx2 : x.2 = y.2 + m * k2 := by omega
  unfold qModEq qScale
  refine ⟨⟨kc * y.1 + c2 * k1 + m * kc * k1, ?_⟩, ⟨kc * y.2 + c2 * k2 + m * kc * k2, ?_⟩⟩
  · rw [hc1, hx1]; grind
  · rw [hc1, hx2]; grind

-- ============================================================================
-- PART 3: BINOMIAL THEOREM IN `ℤ[α]`, FLT, EULER'S CRITERION, AND FROBENIUS
-- ============================================================================

/-- Sum `∑_{j=0}^{k} choose n j * x^j * y^{n-j}` in `QuadRing P Q`. -/
def qBinomPrefix (P Q : Int) (x y : Int × Int) (n : Nat) : Nat → Int × Int
  | 0 => qScale (choose n 0 : Int) (qMul P Q (qPow P Q x 0) (qPow P Q y n))
  | k + 1 => qAdd (qBinomPrefix P Q x y n k)
                  (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1)))))

theorem qBinomPrefix_mul_add (P Q : Int) (x y : Int × Int) (n : Nat) : ∀ k : Nat, k ≤ n →
    qAdd (qMul P Q (qBinomPrefix P Q x y n k) y)
         (qMul P Q (qBinomPrefix P Q x y n k) x) =
    qAdd (qBinomPrefix P Q x y (n + 1) k)
         (qScale (choose n k : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - k))))
  | 0, _ => by
    unfold qBinomPrefix
    simp only [choose_zero_right, Int.natCast_one, qScale_one, Nat.sub_zero]
    have h0 : qPow P Q x 0 = (1, 0) := rfl
    have h1 : qPow P Q x 1 = x := by simp [qPow, qOne_mul]
    rw [h0, qOne_mul, qOne_mul, h1]
    have hy1 : qMul P Q (qPow P Q y n) y = qPow P Q y (n + 1) := rfl
    rw [hy1, qMul_comm P Q (qPow P Q y n) x]
  | k + 1, hk => by
    have ih := qBinomPrefix_mul_add P Q x y n k (by omega)
    show qAdd (qMul P Q (qAdd (qBinomPrefix P Q x y n k)
                  (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1)))))) y)
              (qMul P Q (qAdd (qBinomPrefix P Q x y n k)
                  (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1)))))) x) =
         qAdd (qAdd (qBinomPrefix P Q x y (n + 1) k)
                  (qScale (choose (n + 1) (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n + 1 - (k + 1))))))
              (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 2)) (qPow P Q y (n - (k + 1)))))
    rw [qRight_distrib, qRight_distrib]
    have hrearr :
        qAdd (qAdd (qMul P Q (qBinomPrefix P Q x y n k) y)
                   (qMul P Q (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1))))) y))
             (qAdd (qMul P Q (qBinomPrefix P Q x y n k) x)
                   (qMul P Q (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1))))) x)) =
        qAdd (qAdd (qMul P Q (qBinomPrefix P Q x y n k) y) (qMul P Q (qBinomPrefix P Q x y n k) x))
             (qAdd (qMul P Q (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1))))) y)
                   (qMul P Q (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1))))) x)) := by
      rw [qAdd_assoc, ← qAdd_assoc (qMul P Q (qScale _ _) y),
          qAdd_comm (qMul P Q (qScale _ _) y) (qMul P Q (qBinomPrefix P Q x y n k) x),
          qAdd_assoc (qMul P Q (qBinomPrefix P Q x y n k) x), ← qAdd_assoc]
    rw [hrearr, ih]
    have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
    have hsub0 : n - k = (n - (k + 1)) + 1 := by omega
    have htermY : qMul P Q (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1))))) y =
                  qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n + 1 - (k + 1)))) := by
      rw [qScale_mul_left, qMul_assoc, hsub]; rfl
    have htermX : qMul P Q (qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (n - (k + 1))))) x =
                  qScale (choose n (k + 1) : Int) (qMul P Q (qPow P Q x (k + 2)) (qPow P Q y (n - (k + 1)))) := by
      rw [qScale_mul_left, qMul_assoc, qMul_comm P Q (qPow P Q y (n - (k + 1))) x, ← qMul_assoc]; rfl
    rw [htermY, htermX, hsub0, ← hsub]
    have hpas : ((choose (n + 1) (k + 1) : Nat) : Int) = (choose n k : Int) + (choose n (k + 1) : Int) := by
      have hc : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      rw [hc, Int.natCast_add]
    rw [hpas, qAdd_scale]
    rw [qAdd_assoc, qAdd_assoc, qAdd_assoc]

/-- **Binomial Theorem in `QuadRing P Q`:** `(x + y)^n = ∑_{k=0}^n choose n k * x^k * y^{n-k}`. -/
theorem qPow_add_eq_binom (P Q : Int) (x y : Int × Int) : ∀ n : Nat,
    qPow P Q (qAdd x y) n = qBinomPrefix P Q x y n n
  | 0 => by simp [qPow, qBinomPrefix, choose, qScale, qMul]
  | n + 1 => by
    show qMul P Q (qPow P Q (qAdd x y) n) (qAdd x y) = qBinomPrefix P Q x y (n + 1) (n + 1)
    rw [qPow_add_eq_binom P Q x y n, qLeft_distrib, qAdd_comm]
    rw [qBinomPrefix_mul_add P Q x y n n (Nat.le_refl n)]
    show qAdd (qBinomPrefix P Q x y (n + 1) n)
              (qScale (choose n n : Int) (qMul P Q (qPow P Q x (n + 1)) (qPow P Q y (n - n)))) =
         qAdd (qBinomPrefix P Q x y (n + 1) n)
              (qScale (choose (n + 1) (n + 1) : Int) (qMul P Q (qPow P Q x (n + 1)) (qPow P Q y (n + 1 - (n + 1)))))
    rw [choose_self n, choose_self (n + 1), Nat.sub_self, Nat.sub_self]

/-- **Freshman's Dream in `QuadRing P Q`:** for any prime `p`, `(x + y)^p ≡ x^p + y^p (mod p)`. -/
theorem qPow_add_mod_prime (P Q : Int) {p : Nat} (hp : IsPrime p) (x y : Int × Int) :
    qModEq (p : Int) (qPow P Q (qAdd x y) p) (qAdd (qPow P Q x p) (qPow P Q y p)) := by
  rw [qPow_add_eq_binom]
  have hp_ge2 := hp.1
  have hp_eq : p = (p - 1) + 1 := by omega
  -- Helper: prefix up to `k < p` is congruent to `y^p` modulo `p`!
  have hpref : ∀ k : Nat, k < p →
      qModEq (p : Int) (qBinomPrefix P Q x y p k) (qPow P Q y p) := by
    intro k
    induction k with
    | zero =>
      intro _
      unfold qBinomPrefix
      simp only [choose_zero_right, Int.natCast_one, qScale_one]
      have h0 : qPow P Q x 0 = (1, 0) := rfl
      rw [h0, qOne_mul]; exact qModEq_refl _ _
    | succ k ih =>
      intro hk
      unfold qBinomPrefix
      have hdvd : (p : Int) ∣ (choose p (k + 1) : Int) := Int.ofNat_dvd.mpr (prime_dvd_choose hp (by omega) hk)
      have hterm0 : qModEq (p : Int)
          (qScale (choose p (k + 1) : Int) (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (p - (k + 1)))))
          (0, 0) := by
        rw [← qScale_zero (qMul P Q (qPow P Q x (k + 1)) (qPow P Q y (p - (k + 1))))]
        exact qModEq_scale (by simpa using hdvd) (qModEq_refl _ _)
      have hsum := qModEq_add (ih (by omega)) hterm0
      rwa [qAdd_zero] at hsum
  conv => lhs; rw [hp_eq]
  unfold qBinomPrefix
  rw [← hp_eq, choose_self p, Nat.sub_self]
  simp only [Int.natCast_one, qScale_one]
  have h0 : qPow P Q y 0 = (1, 0) := rfl
  rw [h0, qMul_one, qAdd_comm (qPow P Q x p)]
  exact qModEq_add (hpref (p - 1) (by omega)) (qModEq_refl _ _)

/-- **Fermat's Little Theorem (`Nat`):** `p ∣ (a^p - a)` for any prime `p`. -/
theorem nat_fermat_little {p : Nat} (hp : IsPrime p) : ∀ a : Nat,
    (p : Int) ∣ ((a : Int) ^ p - (a : Int))
  | 0 => by
    have hp_pos : p ≥ 1 := by have := hp.1; omega
    have h0 : ((0 : Nat) : Int) ^ p = 0 := by
      cases p with | zero => omega | succ m => rw [Int.pow_succ]; simp
    rw [h0]; simp
  | a + 1 => by
    have ih := nat_fermat_little hp a
    have hbin := (qPow_add_mod_prime 0 0 hp ((a : Int), 0) (1, 0)).1
    have hadd : qAdd ((a : Int), 0) (1, 0) = (((a + 1 : Nat) : Int), 0) := by
      unfold qAdd; simp [Int.natCast_add]
    rw [hadd, qPow_scalar, qPow_scalar, qPow_scalar] at hbin
    simp only [Int.one_pow, qAdd] at hbin
    have hsub : (((a + 1 : Nat) : Int) ^ p - ((a + 1 : Nat) : Int)) =
                ((((a + 1 : Nat) : Int) ^ p - ((a : Int) ^ p + 1)) + ((a : Int) ^ p - (a : Int))) := by
      rw [Int.natCast_add]; omega
    rw [hsub]
    exact Int.dvd_add hbin ih

/-- **Fermat's Little Theorem (`Int`):** `(p : Int) ∣ (a^p - a)` for any prime `p` and any `a : Int`. -/
theorem int_fermat_little {p : Nat} (hp : IsPrime p) (a : Int) :
    (p : Int) ∣ (a ^ p - a) := by
  by_cases ha : a ≥ 0
  · have heq : a = (a.natAbs : Int) := (Int.natAbs_of_nonneg ha).symm
    rw [heq]; exact nat_fermat_little hp a.natAbs
  · have heq : a = -(a.natAbs : Int) := by omega
    rw [heq]
    by_cases hp2 : p = 2
    · subst hp2
      have hcalc : (-(a.natAbs : Int)) ^ 2 - -(a.natAbs : Int) =
                   ((a.natAbs : Int) ^ 2 - (a.natAbs : Int)) + 2 * (a.natAbs : Int) := by grind
      rw [hcalc]
      exact Int.dvd_add (nat_fermat_little isPrime_two a.natAbs) ⟨(a.natAbs : Int), rfl⟩
    · have hodd := hp.odd_of_ne_two hp2
      have hneg_pow : ∀ (x : Int) (m : Nat), m % 2 = 1 → (-x) ^ m = -(x ^ m) := by
        intro x m hm
        induction m using Nat.strongRecOn with
        | ind m ih =>
          match m with
          | 0 => omega
          | 1 => rw [Int.pow_one, Int.pow_one]
          | m' + 2 =>
            rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih m' (by omega) (by omega)]
            grind
      rw [hneg_pow _ p hodd]
      have hcalc : -((a.natAbs : Int) ^ p) - -(a.natAbs : Int) = -((a.natAbs : Int) ^ p - (a.natAbs : Int)) := by omega
      rw [hcalc]
      exact Int.dvd_neg.mpr (nat_fermat_little hp a.natAbs)

/-- **Fermat's Little Theorem (`p ∤ a`):** `(p : Int) ∣ (a^(p - 1) - 1)`. -/
theorem int_fermat_little_pred {p : Nat} {a : Int} (hp : IsPrime p) (hnd : ¬ ((p : Int) ∣ a)) :
    (p : Int) ∣ (a ^ (p - 1) - 1) := by
  have hflt := int_fermat_little hp a
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  have hfac : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    have hpow : a ^ p = a ^ (p - 1) * a := by
      conv => lhs; rw [hp_eq]
      exact Int.pow_succ a (p - 1)
    rw [hpow]; grind
  rw [hfac] at hflt
  rcases hp.dvd_mul_int hflt with h1 | h2
  · exact absurd h1 hnd
  · exact h2

/-- Legendre symbol `(Δ / p) ∈ {-1, 0, +1}` defined directly via Euler's criterion. -/
def legendre (Δ : Int) (p : Nat) : Int :=
  if p ≤ 2 ∨ (p : Int) ∣ Δ then 0
  else if (Δ ^ ((p - 1) / 2)) % (p : Int) = 1 then 1
  else -1

/-- **Euler's Criterion:** for odd prime `p` with `p ∤ Δ`, `(Δ/p) ∈ {+1, -1}` and `Δ^((p-1)/2) ≡ (Δ/p) (mod p)`. -/
theorem euler_criterion {Δ : Int} {p : Nat} (hp : IsPrime p) (hp_ne2 : p ≠ 2)
    (hnd : ¬ ((p : Int) ∣ Δ)) :
    (legendre Δ p = 1 ∨ legendre Δ p = -1) ∧
    (p : Int) ∣ (Δ ^ ((p - 1) / 2) - legendre Δ p) := by
  have hp_odd := hp.odd_of_ne_two hp_ne2
  have hp_ge3 : p ≥ 3 := by have := hp.1; omega
  have hcond : ¬ (p ≤ 2 ∨ (p : Int) ∣ Δ) := fun h => h.elim (by omega) hnd
  have hflt := int_fermat_little_pred hp hnd
  let x : Int := Δ ^ ((p - 1) / 2)
  have hx2 : x * x = Δ ^ (p - 1) := by
    have h2 : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
    rw [← Int.pow_add, h2]
  have hprod : (p : Int) ∣ (x - 1) * (x + 1) := by
    have : (x - 1) * (x + 1) = Δ ^ (p - 1) - 1 := by rw [← hx2]; grind
    rw [this]; exact hflt
  unfold legendre
  simp only [hcond, ↓reduceIte]
  rcases hp.dvd_mul_int hprod with h1 | h2
  · have hmod1 : Δ ^ ((p - 1) / 2) % (p : Int) = 1 := by
      rcases h1 with ⟨k, hk⟩
      have hx_eq : Δ ^ ((p - 1) / 2) = (p : Int) * k + 1 := by omega
      rw [hx_eq, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [hmod1, ↓reduceIte]
    exact ⟨Or.inl trivial, h1⟩
  · by_cases hmod1 : Δ ^ ((p - 1) / 2) % (p : Int) = 1
    · simp only [hmod1, ↓reduceIte]
      have hsub1 : (p : Int) ∣ (Δ ^ ((p - 1) / 2) - 1) := by
        refine ⟨Δ ^ ((p - 1) / 2) / (p : Int), ?_⟩
        have := Int.mul_ediv_add_emod (Δ ^ ((p - 1) / 2)) (p : Int)
        omega
      exact ⟨Or.inl trivial, hsub1⟩
    · simp only [hmod1, ↓reduceIte]
      exact ⟨Or.inr trivial, by simpa [Int.sub_neg] using h2⟩

/-- **Frobenius Theorem in `ℤ[α]/pℤ[α]`:**
    For odd prime `p ∤ Δ` and `Q = ±1`, `p ∣ U_{p - (Δ/p)}(P, Q)`! -/
theorem lucasU_dvd_p_sub_legendre {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p : Nat}
    (hp : IsPrime p) (hp_ne2 : p ≠ 2) (hnd : ¬ ((p : Int) ∣ lucasDelta P Q)) :
    (p : Int) ∣ lucasU P Q ((p : Int) - legendre (lucasDelta P Q) p).toNat := by
  have hp_odd := hp.odd_of_ne_two hp_ne2
  have hp_ge3 : p ≥ 3 := by have := hp.1; omega
  have ⟨hleg_cases, heuler⟩ := euler_criterion hp hp_ne2 hnd
  let ε : Int := legendre (lucasDelta P Q) p
  let α : Int × Int := (0, 1)
  let β : Int × Int := (P, -1)
  let ω : Int × Int := (-P, 2)
  have hω2 : qPow P Q ω 2 = (lucasDelta P Q, 0) := by
    show qMul P Q (qMul P Q (1, 0) (-P, 2)) (-P, 2) = (lucasDelta P Q, 0)
    unfold qMul lucasDelta; congr 1 <;> grind
  have h2α : qAdd (P, 0) ω = qScale 2 α := by
    show (P + (-P), 0 + 2) = (2 * 0, 2 * 1)
    congr 1 <;> omega
  -- Step 1: `(2α)^p ≡ (P^p, 0) + ω^p (mod p)`
  have hbin := qPow_add_mod_prime P Q hp (P, 0) ω
  rw [h2α, qPow_scale, qPow_scalar] at hbin
  -- Step 2: `ω^p = ω * (Δ^{(p-1)/2}, 0) ≡ ε * ω (mod p)`
  have hωp : qPow P Q ω p = qScale (lucasDelta P Q ^ ((p - 1) / 2)) ω := by
    have hp_split : p = 2 * ((p - 1) / 2) + 1 := by omega
    conv => lhs; rw [hp_split]
    show qMul P Q (qPow P Q ω (2 * ((p - 1) / 2))) ω = _
    rw [qPow_mul, hω2, qPow_scalar]
    unfold qMul qScale; congr 1 <;> grind
  have hωp_mod : qModEq (p : Int) (qPow P Q ω p) (qScale ε ω) := by
    rw [hωp]; exact qModEq_scale heuler (qModEq_refl _ _)
  have hPp_mod : qModEq (p : Int) (P ^ p, 0) (P, 0) :=
    ⟨int_fermat_little hp P, ⟨0, by simp⟩⟩
  have h2p_mod : qModEq (p : Int) (qScale (2 ^ p) (qPow P Q α p)) (qScale 2 (qPow P Q α p)) :=
    qModEq_scale (int_fermat_little hp 2) (qModEq_refl _ _)
  have hmain : qModEq (p : Int) (qScale 2 (qPow P Q α p)) (qAdd (P, 0) (qScale ε ω)) :=
    qModEq_trans (qModEq_symm h2p_mod) (qModEq_trans hbin (qModEq_add hPp_mod hωp_mod))
  -- Helper: cancel factor `2` modulo odd prime `p`
  have cancel2 : ∀ {x y : Int × Int}, qModEq (p : Int) (qScale 2 x) (qScale 2 y) → qModEq (p : Int) x y := by
    intro x y h
    have h2nd : ¬ ((p : Int) ∣ 2) := fun h2 => by
      have h2n : p ∣ 2 := Int.ofNat_dvd.mp h2
      rcases isPrime_two.2 p h2n with h1 | h2'
      · have := hp.1; omega
      · exact hp_ne2 h2'
    refine ⟨?_, ?_⟩
    · have h1 : (p : Int) ∣ 2 * (x.1 - y.1) := by
        have : 2 * (x.1 - y.1) = 2 * x.1 - 2 * y.1 := by omega
        rw [this]; exact h.1
      rcases hp.dvd_mul_int h1 with h2 | hok; exact absurd h2 h2nd; exact hok
    · have h1 : (p : Int) ∣ 2 * (x.2 - y.2) := by
        have : 2 * (x.2 - y.2) = 2 * x.2 - 2 * y.2 := by omega
        rw [this]; exact h.2
      rcases hp.dvd_mul_int h1 with h2 | hok; exact absurd h2 h2nd; exact hok
  have hαβ : qMul P Q α β = (Q, 0) := by unfold qMul; congr 1 <;> grind
  rcases hleg_cases with hε | hε
  · -- Case `ε = +1`: `α^p ≡ α (mod p)` ⇒ `α^{p-1} ≡ 1 (mod p)` ⇒ `p ∣ U_{p-1}`
    have hε_eq : qAdd (P, 0) (qScale ε ω) = qScale 2 α := by
      show qAdd (P, 0) (qScale (legendre (lucasDelta P Q) p) (-P, 2)) = qScale 2 (0, 1)
      rw [hε]; unfold qAdd qScale; congr 1 <;> omega
    rw [hε_eq] at hmain
    have hαp : qModEq (p : Int) (qPow P Q α p) α := cancel2 hmain
    have hmulβ := qModEq_mul_right P Q β hαp
    have hp_eq : p = (p - 1) + 1 := by omega
    have hLHS : qMul P Q (qPow P Q α p) β = qScale Q (qPow P Q α (p - 1)) := by
      conv => lhs; rw [hp_eq]
      show qMul P Q (qMul P Q (qPow P Q α (p - 1)) α) β = _
      rw [qMul_assoc, hαβ]
      rcases qPow P Q α (p - 1) with ⟨a, b⟩; unfold qMul qScale; congr 1 <;> grind
    rw [hLHS, hαβ] at hmulβ
    have h2nd : (p : Int) ∣ Q * (qPow P Q α (p - 1)).2 := by
      have := hmulβ.2; simpa [qScale] using this
    have hp_u : (p : Int) ∣ (qPow P Q α (p - 1)).2 := by
      rcases hQ with rfl | rfl
      · simpa using h2nd
      · exact Int.dvd_neg.mp (by simpa using h2nd)
    have hidx : ((p : Int) - legendre (lucasDelta P Q) p).toNat = p - 1 := by
      rw [hε]; omega
    rw [hidx]
    have hpow_eq : qPow P Q α (p - 1) = (-Q * lucasU P Q (p - 2), lucasU P Q (p - 1)) := by
      have : p - 1 = (p - 2) + 1 := by omega
      conv => lhs; rw [this]
      rw [qPow_alpha_eq, ← this]
    rwa [hpow_eq] at hp_u
  · -- Case `ε = -1`: `α^p ≡ β (mod p)` ⇒ `α^{p+1} ≡ Q (mod p)` ⇒ `p ∣ U_{p+1}`
    have hε_eq : qAdd (P, 0) (qScale ε ω) = qScale 2 β := by
      show qAdd (P, 0) (qScale (legendre (lucasDelta P Q) p) (-P, 2)) = qScale 2 (P, -1)
      rw [hε]; unfold qAdd qScale; congr 1 <;> omega
    rw [hε_eq] at hmain
    have hαp : qModEq (p : Int) (qPow P Q α p) β := cancel2 hmain
    have hmulα := qModEq_mul_right P Q α hαp
    have hLHS : qMul P Q (qPow P Q α p) α = qPow P Q α (p + 1) := rfl
    have hRHS : qMul P Q β α = (Q, 0) := by rw [qMul_comm, hαβ]
    rw [hLHS, hRHS] at hmulα
    have hp_u : (p : Int) ∣ (qPow P Q α (p + 1)).2 := by
      have := hmulα.2; simpa using this
    have hidx : ((p : Int) - legendre (lucasDelta P Q) p).toNat = p + 1 := by
      rw [hε]; omega
    rw [hidx]
    rw [qPow_alpha_eq] at hp_u
    exact hp_u

-- ============================================================================
-- PART 4: GEOMETRIC-SUM / BINOMIAL LIFTING IN `ℤ[α]` (PURE POLYNOMIAL RECURRENCE)
-- ============================================================================

/-- **Exact Binomial-Lifting Expansion in `ℤ[α]`:**
    For every `(a, b) : ℤ[α]` and `s ≥ 1`,
    `(a + b α)^s = (a^s + b^2 r) + (s a^{s-1} b + b^2 t) α`! -/
theorem quad_pow_expansion (P Q a b : Int) : ∀ s : Nat, s ≥ 1 →
    ∃ r t : Int, qPow P Q (a, b) s = (a ^ s + b * b * r, (s : Int) * a ^ (s - 1) * b + b * b * t)
  | 0, h => by omega
  | 1, _ => ⟨0, 0, by simp [qPow, qOne_mul, Int.pow_one]⟩
  | s + 2, _ => by
    rcases quad_pow_expansion P Q a b (s + 1) (by omega) with ⟨r, t, ih⟩
    show ∃ r' t' : Int, qMul P Q (qPow P Q (a, b) (s + 1)) (a, b) = _
    rw [ih]
    unfold qMul
    refine ⟨r * a - Q * ((s + 1 : Int) * a ^ s + b * t),
            r * b + t * a + P * ((s + 1 : Int) * a ^ s + b * t), ?_⟩
    have hp1 : a ^ (s + 2) = a ^ (s + 1) * a := Int.pow_succ a (s + 1)
    have hp2 : a ^ (s + 1) = a ^ s * a := Int.pow_succ a s
    have hsub1 : s + 1 - 1 = s := by omega
    have hsub2 : s + 2 - 1 = s + 1 := by omega
    rw [hsub1, hsub2, hp1, hp2]
    congr 1 <;> grind

/-- **Exact Geometric-Sum Quotient Formula:**
    `U(s * m) = U(m) * (s * (-Q U(m - 1))^{s - 1} + U(m) * t)`. -/
theorem lucasU_mul_quot (P Q : Int) {m s : Nat} (hm : m ≥ 1) (hs : s ≥ 1) :
    ∃ t : Int, lucasU P Q (s * m) =
      lucasU P Q m * ((s : Int) * (-Q * lucasU P Q (m - 1)) ^ (s - 1) + lucasU P Q m * t) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsm_eq : s * m = (s * m - 1) + 1 := by
    have : s * m ≥ 1 := Nat.mul_pos (by omega) (by omega); omega
  have hαm : qPow P Q (0, 1) m = (-Q * lucasU P Q (m - 1), lucasU P Q m) := by
    conv => lhs; rw [hm_eq]
    rw [qPow_alpha_eq, ← hm_eq]
  have hαsm : qPow P Q (0, 1) (s * m) = (-Q * lucasU P Q (s * m - 1), lucasU P Q (s * m)) := by
    conv => lhs; rw [hsm_eq]
    rw [qPow_alpha_eq, ← hsm_eq]
  have hpow : qPow P Q (0, 1) (s * m) = qPow P Q (qPow P Q (0, 1) m) s := by
    rw [Nat.mul_comm, qPow_mul]
  rw [hαsm, hαm] at hpow
  rcases quad_pow_expansion P Q (-Q * lucasU P Q (m - 1)) (lucasU P Q m) s hs with ⟨r, t, hexp⟩
  rw [hexp] at hpow
  have h2 : lucasU P Q (s * m) =
      (s : Int) * (-Q * lucasU P Q (m - 1)) ^ (s - 1) * lucasU P Q m + lucasU P Q m * lucasU P Q m * t :=
    congrArg Prod.snd hpow
  refine ⟨t, ?_⟩
  rw [h2]; grind

theorem lucasU_mul_dvd (P Q : Int) {m : Nat} (hm : m ≥ 1) (s : Nat) :
    lucasU P Q m ∣ lucasU P Q (s * m) := by
  cases s with
  | zero => simp [lucasU]
  | succ s' =>
    rcases lucasU_mul_quot P Q hm (by omega : s' + 1 ≥ 1) with ⟨t, ht⟩
    exact ⟨_, ht⟩

theorem lucasU_dvd_of_dvd (P Q : Int) {m n : Nat} (hm : m ≥ 1) (hd : m ∣ n) :
    lucasU P Q m ∣ lucasU P Q n := by
  rcases hd with ⟨s, rfl⟩
  rw [Nat.mul_comm]
  exact lucasU_mul_dvd P Q hm s

/-- When `Q = ±1` and prime `p ∣ U(m)`, we have `p ∤ (-Q * U(m - 1))`. -/
theorem prime_not_dvd_prev_lucasU {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p m : Nat}
    (hp : IsPrime p) (hm : m ≥ 1) (hpm : (p : Int) ∣ lucasU P Q m) :
    ¬ ((p : Int) ∣ (-Q * lucasU P Q (m - 1))) := by
  intro hprev
  have hm_eq : m = (m - 1) + 1 := by omega
  have hαm : qPow P Q (0, 1) m = (-Q * lucasU P Q (m - 1), lucasU P Q m) := by
    conv => lhs; rw [hm_eq]
    rw [qPow_alpha_eq, ← hm_eq]
  have hnorm := qNorm_pow_alpha P Q m
  rw [hαm] at hnorm
  unfold qNorm at hnorm
  have hp_norm : (p : Int) ∣ Q ^ m := by
    rw [← hnorm]
    exact Int.dvd_add
      (Int.dvd_add (Int.dvd_trans hprev (Int.dvd_mul_right _ _))
                   (Int.dvd_trans hpm (Int.dvd_mul_left _ _)))
      (Int.dvd_trans hpm (Int.dvd_mul_left _ _))
  have hpQ : (p : Int) ∣ Q := hp.dvd_pow_int hp_norm
  have hp1 : p ∣ 1 := by
    rcases hQ with rfl | rfl
    · exact Int.ofNat_dvd.mp hpQ
    · exact Int.ofNat_dvd.mp (Int.dvd_neg.mp hpQ)
  have := Nat.le_of_dvd Nat.zero_lt_one hp1
  have := hp.1; omega

/-- **Lifting-The-Exponent (Non-Divisibility by `p^2`):**
    If `Q = ±1`, prime `p ∥ U(m)` (`p ∣ U(m)` and `p^2 ∤ U(m)`), and `p ∤ s`, then `p^2 ∤ U(s * m)`! -/
theorem lucasU_mul_not_dvd_sq {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p m s : Nat}
    (hp : IsPrime p) (hm : m ≥ 1) (hs : s ≥ 1)
    (hpm : (p : Int) ∣ lucasU P Q m) (hp2m : ¬ (((p : Int) ^ 2) ∣ lucasU P Q m))
    (hps : ¬ (p ∣ s)) :
    ¬ (((p : Int) ^ 2) ∣ lucasU P Q (s * m)) := by
  intro hp2sm
  rcases hpm with ⟨u, hu⟩
  have hpu : ¬ ((p : Int) ∣ u) := by
    intro hdu
    rcases hdu with ⟨v, hv⟩
    apply hp2m
    exact ⟨v, by rw [hu, hv]; grind⟩
  rcases lucasU_mul_quot P Q hm hs with ⟨t, ht⟩
  rw [hu] at ht
  have hp_fac : (p : Int) ^ 2 ∣ (p : Int) * (u * ((s : Int) * (-Q * lucasU P Q (m - 1)) ^ (s - 1))) +
                                (p : Int) ^ 2 * (u * u * t) := by
    have : (p : Int) * u * ((s : Int) * (-Q * lucasU P Q (m - 1)) ^ (s - 1) + (p : Int) * u * t) =
           (p : Int) * (u * ((s : Int) * (-Q * lucasU P Q (m - 1)) ^ (s - 1))) + (p : Int) ^ 2 * (u * u * t) := by
      grind
    rw [← this, ← ht]; exact hp2sm
  have hp2_first : (p : Int) ^ 2 ∣ (p : Int) * (u * ((s : Int) * (-Q * lucasU P Q (m - 1)) ^ (s - 1))) := by
    have := Int.dvd_sub hp_fac (Int.dvd_mul_right ((p : Int) ^ 2) (u * u * t))
    simpa using this
  have hp_prod : (p : Int) ∣ u * ((s : Int) * (-Q * lucasU P Q (m - 1)) ^ (s - 1)) := by
    rcases hp2_first with ⟨k, hk⟩
    have hsq : (p : Int) ^ 2 * k = (p : Int) * ((p : Int) * k) := by grind
    rw [hsq] at hk
    have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
    exact ⟨k, Int.eq_of_mul_eq_mul_left hp_ne hk⟩
  rcases hp.dvd_mul_int hp_prod with h1 | h2
  · exact hpu h1
  · rcases hp.dvd_mul_int h2 with h2a | h2b
    · exact hps (Int.ofNat_dvd.mp h2a)
    · exact prime_not_dvd_prev_lucasU hQ hp hm ⟨u, hu⟩ (hp.dvd_pow_int h2b)

-- ============================================================================
-- PART 5: RANK OF APPARITION `rankApp P Q p` & NON-LUCAS-WIEFERICH CRITERION
-- ============================================================================

/-- Bounded search for the smallest `m ≥ 1` with `p ∣ U_m(P, Q)`. -/
def findRankAux (P Q : Int) (p m : Nat) : Nat → Nat
  | 0 => m
  | fuel + 1 =>
    if lucasU P Q m % (p : Int) = 0 then m
    else findRankAux P Q p (m + 1) fuel

/-- Rank of apparition `α(p)` = least `m ≥ 1` with `p ∣ U_m(P, Q)` (for odd `p ∤ Δ`). -/
def rankApp (P Q : Int) (p : Nat) : Nat :=
  findRankAux P Q p 1 (p + 2)

theorem findRankAux_spec (P Q : Int) (p : Nat) : ∀ (fuel m k : Nat),
    m ≤ k → k < m + fuel → (p : Int) ∣ lucasU P Q k →
    m ≤ findRankAux P Q p m fuel ∧
    findRankAux P Q p m fuel ≤ k ∧
    (p : Int) ∣ lucasU P Q (findRankAux P Q p m fuel) ∧
    (∀ j : Nat, m ≤ j → j < findRankAux P Q p m fuel → ¬ ((p : Int) ∣ lucasU P Q j))
  | 0, m, k, h1, h2, _ => by omega
  | fuel + 1, m, k, h1, h2, hk => by
    unfold findRankAux
    by_cases hm0 : lucasU P Q m % (p : Int) = 0
    · simp only [hm0, ↓reduceIte]
      refine ⟨Nat.le_refl m, h1, Int.dvd_of_emod_eq_zero hm0, fun j hj1 hj2 => by omega⟩
    · simp only [hm0, ↓reduceIte]
      have hne : m ≠ k := fun heq => hm0 (Int.emod_eq_zero_of_dvd (heq ▸ hk))
      have ⟨r1, r2, r3, r4⟩ := findRankAux_spec P Q p fuel (m + 1) k (by omega) (by omega) hk
      refine ⟨by omega, r2, r3, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j = m
      · rw [hjm]; exact fun hd => hm0 (Int.emod_eq_zero_of_dvd hd)
      · exact r4 j (by omega) hj2

/-- Subtraction divisibility: if `Q = ±1`, prime `p ∣ U_m`, `p ∣ U_n`, and `n ≤ m`, then `p ∣ U_{m - n}`. -/
theorem lucasU_sub_dvd {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p m n : Nat}
    (hp : IsPrime p) (hn : n ≥ 1) (hle : n ≤ m)
    (hm_dvd : (p : Int) ∣ lucasU P Q m) (hn_dvd : (p : Int) ∣ lucasU P Q n) :
    (p : Int) ∣ lucasU P Q (m - n) := by
  by_cases heq : m = n
  · rw [heq, Nat.sub_self]; simp [lucasU]
  · have hmn : m - n ≥ 1 := by omega
    have hsum : (m - n) + n = m := Nat.sub_add_cancel hle
    have hpow : qPow P Q (0, 1) m = qMul P Q (qPow P Q (0, 1) (m - n)) (qPow P Q (0, 1) n) := by
      conv => lhs; rw [← hsum]
      exact qPow_add P Q (0, 1) (m - n) n
    have hαm : qPow P Q (0, 1) m = (-Q * lucasU P Q (m - 1), lucasU P Q m) := by
      have : m = (m - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [qPow_alpha_eq, ← this]
    have hαn : qPow P Q (0, 1) n = (-Q * lucasU P Q (n - 1), lucasU P Q n) := by
      have : n = (n - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [qPow_alpha_eq, ← this]
    have hαmn : qPow P Q (0, 1) (m - n) = (-Q * lucasU P Q (m - n - 1), lucasU P Q (m - n)) := by
      have : m - n = (m - n - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [qPow_alpha_eq, ← this]
    rw [hαm, hαn, hαmn] at hpow
    have h2 : lucasU P Q m =
        (-Q * lucasU P Q (m - n - 1)) * lucasU P Q n +
        lucasU P Q (m - n) * (-Q * lucasU P Q (n - 1)) +
        P * lucasU P Q (m - n) * lucasU P Q n :=
      congrArg Prod.snd hpow
    have hprod_dvd : (p : Int) ∣ lucasU P Q (m - n) * (-Q * lucasU P Q (n - 1)) := by
      have hre : lucasU P Q (m - n) * (-Q * lucasU P Q (n - 1)) =
                 lucasU P Q m - ((-Q * lucasU P Q (m - n - 1)) + P * lucasU P Q (m - n)) * lucasU P Q n := by
        rw [h2]; grind
      rw [hre]
      exact Int.dvd_sub hm_dvd (Int.dvd_trans hn_dvd (Int.dvd_mul_left _ _))
    rcases hp.dvd_mul_int hprod_dvd with h1 | h2'
    · exact h1
    · exact absurd h2' (prime_not_dvd_prev_lucasU hQ hp hn hn_dvd)

theorem rankApp_spec {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p : Nat}
    (hp : IsPrime p) (hp_ne2 : p ≠ 2) (hnd : ¬ ((p : Int) ∣ lucasDelta P Q)) :
    rankApp P Q p ≥ 1 ∧
    (p : Int) ∣ lucasU P Q (rankApp P Q p) ∧
    (∀ j : Nat, 1 ≤ j → j < rankApp P Q p → ¬ ((p : Int) ∣ lucasU P Q j)) := by
  have hp_ge3 : p ≥ 3 := by have := hp.1; have := hp.odd_of_ne_two hp_ne2; omega
  have ⟨hleg, _⟩ := euler_criterion hp hp_ne2 hnd
  let k := ((p : Int) - legendre (lucasDelta P Q) p).toNat
  have hk_dvd : (p : Int) ∣ lucasU P Q k := lucasU_dvd_p_sub_legendre hQ hp hp_ne2 hnd
  have hk_bounds : 1 ≤ k ∧ k < 1 + (p + 2) := by
    rcases hleg with h | h <;> (show 1 ≤ ((p : Int) - legendre (lucasDelta P Q) p).toNat ∧ _; rw [h]; omega)
  have ⟨r1, _, r3, r4⟩ := findRankAux_spec P Q p (p + 2) 1 k hk_bounds.1 hk_bounds.2 hk_dvd
  exact ⟨r1, r3, r4⟩

/-- **Fundamental Rank-of-Apparition Equivalence:** `p ∣ U_m(P, Q) ↔ rankApp P Q p ∣ m`! -/
theorem rankApp_dvd_iff {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p : Nat}
    (hp : IsPrime p) (hp_ne2 : p ≠ 2) (hnd : ¬ ((p : Int) ∣ lucasDelta P Q)) (m : Nat) :
    (p : Int) ∣ lucasU P Q m ↔ rankApp P Q p ∣ m := by
  have ⟨ha1, ha_dvd, ha_min⟩ := rankApp_spec hQ hp hp_ne2 hnd
  constructor
  · intro hm_dvd
    let a := rankApp P Q p
    have hr_lt : m % a < a := Nat.mod_lt m (by omega)
    have hq_dvd : (p : Int) ∣ lucasU P Q ((m / a) * a) :=
      Int.dvd_trans ha_dvd (lucasU_mul_dvd P Q ha1 (m / a))
    have hrem_dvd : (p : Int) ∣ lucasU P Q (m % a) := by
      by_cases hq0 : m / a = 0
      · have : m % a = m := by
          have := Nat.div_add_mod m a; rw [hq0] at this; omega
        rwa [this]
      · have hmul_eq : (m / a) * a + m % a = m := by
          have := Nat.div_add_mod m a; rw [Nat.mul_comm] at this; exact this
        have hle : (m / a) * a ≤ m := by omega
        have hsub : m - (m / a) * a = m % a := by omega
        rw [← hsub]
        exact lucasU_sub_dvd hQ hp (Nat.mul_pos (Nat.pos_of_ne_zero hq0) (by omega)) hle hm_dvd hq_dvd
    by_cases hr0 : m % a = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · exact absurd hrem_dvd (ha_min (m % a) (by omega) hr_lt)
  · intro hd
    exact Int.dvd_trans ha_dvd (lucasU_dvd_of_dvd P Q ha1 hd)

/-- `α(p) ∣ (p - (Δ / p))`. -/
theorem rankApp_dvd_p_sub_legendre {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p : Nat}
    (hp : IsPrime p) (hp_ne2 : p ≠ 2) (hnd : ¬ ((p : Int) ∣ lucasDelta P Q)) :
    rankApp P Q p ∣ ((p : Int) - legendre (lucasDelta P Q) p).toNat :=
  (rankApp_dvd_iff hQ hp hp_ne2 hnd _).mp (lucasU_dvd_p_sub_legendre hQ hp hp_ne2 hnd)

/-- For odd prime `p` and `Q = ±1`, `p ∣ V_{2k} → p ∤ U_{2k}`. -/
theorem prime_not_dvd_lucasU_of_dvd_lucasV {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p k : Nat}
    (hp : IsPrime p) (hp_ne2 : p ≠ 2) (hpV : (p : Int) ∣ lucasV P Q (2 * k)) :
    ¬ ((p : Int) ∣ lucasU P Q (2 * k)) := by
  intro hpU
  have hid := lucas_fundamental_id (P := P) hQ k
  have hp4 : (p : Int) ∣ 4 := by
    have : (4 : Int) = lucasV P Q (2 * k) ^ 2 - lucasDelta P Q * lucasU P Q (2 * k) ^ 2 := by omega
    rw [this]
    have hV2 : (p : Int) ∣ lucasV P Q (2 * k) ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_trans hpV (Int.dvd_mul_right _ _)
    have hU2 : (p : Int) ∣ lucasU P Q (2 * k) ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]; exact Int.dvd_trans hpU (Int.dvd_mul_right _ _)
    exact Int.dvd_sub hV2 (Int.dvd_trans hU2 (Int.dvd_mul_left _ _))
  have h4n : p ∣ 4 := Int.ofNat_dvd.mp hp4
  have h2p : p ∣ 2 := hp.dvd_pow (k := 2) h4n
  rcases isPrime_two.2 p h2p with h1 | h2
  · have := hp.1; omega
  · exact hp_ne2 h2

/-- **Odd-Multiple Law for `V_{2k}`:**
    For odd prime `p ∤ Δ`, `Q = ±1`, `k ≥ 1`:
    `p ∣ V_{2k} ↔ 4 ∣ α(p) ∧ (α(p) / 4) ∣ k ∧ (k / (α(p) / 4)) % 2 = 1`! -/
theorem prime_dvd_lucasV_even_iff {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p k : Nat}
    (hp : IsPrime p) (hp_ne2 : p ≠ 2) (hnd : ¬ ((p : Int) ∣ lucasDelta P Q)) :
    (p : Int) ∣ lucasV P Q (2 * k) ↔
      4 ∣ rankApp P Q p ∧ (rankApp P Q p / 4) ∣ k ∧ (k / (rankApp P Q p / 4)) % 2 = 1 := by
  have ⟨ha1, _, _⟩ := rankApp_spec hQ hp hp_ne2 hnd
  let a := rankApp P Q p
  have hchar : (p : Int) ∣ lucasV P Q (2 * k) ↔ a ∣ 4 * k ∧ ¬ (a ∣ 2 * k) := by
    rw [← rankApp_dvd_iff hQ hp hp_ne2 hnd (4 * k), ← rankApp_dvd_iff hQ hp hp_ne2 hnd (2 * k)]
    constructor
    · intro hpV
      refine ⟨?_, prime_not_dvd_lucasU_of_dvd_lucasV hQ hp hp_ne2 hpV⟩
      rw [lucasU_four_mul]; exact Int.dvd_trans hpV (Int.dvd_mul_left _ _)
    · intro ⟨h4, h2⟩
      rw [lucasU_four_mul] at h4
      rcases hp.dvd_mul_int h4 with hu | hv
      · exact absurd hu h2
      · exact hv
  rw [hchar]
  constructor
  · intro ⟨h4k, hn2k⟩
    rcases h4k with ⟨q, hq⟩
    have hq_odd : q % 2 = 1 := by
      by_cases h : q % 2 = 1
      · exact h
      · exfalso; apply hn2k
        refine ⟨q / 2, ?_⟩
        have hq2 : q = 2 * (q / 2) := by omega
        have h4 : 4 * k = 2 * (a * (q / 2)) := by
          have h1 : a * q = a * (2 * (q / 2)) := congrArg (a * ·) hq2
          rw [hq, h1, Nat.mul_left_comm]
        omega
    have hcop : Nat.gcd 4 q = 1 := by
      have h2q : Nat.gcd 2 q = 1 := isPrime_two.coprime_of_not_dvd (fun h => by omega)
      rw [Nat.gcd_comm] at h2q ⊢
      exact nat_coprime_pow_right h2q 2
    have h4a : 4 ∣ a := by
      have : 4 ∣ q * a := ⟨k, by rw [Nat.mul_comm, ← hq]⟩
      exact nat_dvd_of_dvd_mul_left hcop this
    have ha_eq : 4 * (a / 4) = a := Nat.mul_div_cancel' h4a
    have hkq : k = (a / 4) * q := by
      have : 4 * k = 4 * ((a / 4) * q) := by rw [← Nat.mul_assoc, ha_eq]; exact hq
      omega
    have ht_pos : a / 4 > 0 := Nat.div_pos (Nat.le_of_dvd (by omega) h4a) (by decide)
    have hdiv_eq : k / (a / 4) = q := by
      rw [hkq, Nat.mul_div_cancel_left q ht_pos]
    exact ⟨h4a, ⟨q, hkq⟩, by rwa [hdiv_eq]⟩
  · intro ⟨h4a, htk, hodd⟩
    have ha_eq : 4 * (a / 4) = a := Nat.mul_div_cancel' h4a
    have ht_pos : a / 4 > 0 := Nat.div_pos (Nat.le_of_dvd (by omega) h4a) (by decide)
    let q := k / (a / 4)
    have hkq : k = (a / 4) * q := (Nat.mul_div_cancel' htk).symm
    constructor
    · refine ⟨q, ?_⟩
      calc 4 * k = 4 * ((a / 4) * q) := by rw [hkq]
        _ = (4 * (a / 4)) * q := (Nat.mul_assoc _ _ _).symm
        _ = a * q := by rw [ha_eq]
    · intro h2k
      rcases h2k with ⟨r, hr⟩
      have h2k' : 2 * k = 2 * ((a / 4) * (2 * r)) := by
        have h1 : a * r = (4 * (a / 4)) * r := congrArg (· * r) ha_eq.symm
        rw [hr, h1]; grind
      have heq : (a / 4) * q = (a / 4) * (2 * r) := by
        have hk2 : k = (a / 4) * (2 * r) := by omega
        rw [← hkq, hk2]
      have hqr : q = 2 * r := Nat.eq_of_mul_eq_mul_left ht_pos heq
      have hq_odd : q % 2 = 1 := hodd
      omega

/-- **Complete Non-Lucas–Wieferich Criterion (`Lemma 3.1` Part 4):**
    If odd prime `p ∤ Δ` satisfies `p ∥ V_{2k}(P, Q)` (for `Q = ±1, k ≥ 1`), then:
    1. `p ∤ U_{2k}` and `p ∥ U_{4k}`,
    2. `4 ∣ α(p)`, `t_p := α(p)/4 ∣ k`, and `k / t_p` is odd,
    3. `p ∥ U_{p - (Δ/p)}(P, Q)` (**non-Lucas–Wieferich**!),
    4. If `k' ∣ t_p`, then `4 * k' ∣ (p - (Δ/p))` (i.e. `p ≡ (Δ/p) (mod 4k')`)! -/
theorem non_lucas_wieferich_of_exact_dvd_V2k {P Q : Int} (hQ : Q = 1 ∨ Q = -1) {p k : Nat}
    (hp : IsPrime p) (hp_ne2 : p ≠ 2) (hnd : ¬ ((p : Int) ∣ lucasDelta P Q))
    (hpV : (p : Int) ∣ lucasV P Q (2 * k))
    (hp2V : ¬ (((p : Int) ^ 2) ∣ lucasV P Q (2 * k))) :
    ¬ ((p : Int) ∣ lucasU P Q (2 * k)) ∧
    ((p : Int) ∣ lucasU P Q (4 * k) ∧ ¬ (((p : Int) ^ 2) ∣ lucasU P Q (4 * k))) ∧
    (4 ∣ rankApp P Q p ∧ (rankApp P Q p / 4) ∣ k ∧ (k / (rankApp P Q p / 4)) % 2 = 1) ∧
    ((p : Int) ∣ lucasU P Q ((p : Int) - legendre (lucasDelta P Q) p).toNat ∧
     ¬ (((p : Int) ^ 2) ∣ lucasU P Q ((p : Int) - legendre (lucasDelta P Q) p).toNat)) ∧
    (∀ k' : Nat, k' ∣ (rankApp P Q p / 4) →
      4 * k' ∣ ((p : Int) - legendre (lucasDelta P Q) p).toNat) := by
  have hpU_nd := prime_not_dvd_lucasU_of_dvd_lucasV hQ hp hp_ne2 hpV
  have hodd_law := (prime_dvd_lucasV_even_iff hQ hp hp_ne2 hnd).mp hpV
  have hpU4 : (p : Int) ∣ lucasU P Q (4 * k) := by
    rw [lucasU_four_mul]; exact Int.dvd_trans hpV (Int.dvd_mul_left _ _)
  have hp2U4_nd : ¬ (((p : Int) ^ 2) ∣ lucasU P Q (4 * k)) := by
    intro h2
    rw [lucasU_four_mul] at h2
    rcases hpV with ⟨v, hv⟩
    rw [hv] at h2
    have hp_prod : (p : Int) ∣ lucasU P Q (2 * k) * v := by
      rcases h2 with ⟨w, hw⟩
      have hre : (p : Int) * (lucasU P Q (2 * k) * v) = (p : Int) * ((p : Int) * w) := by grind
      have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
      exact ⟨w, Int.eq_of_mul_eq_mul_left hp_ne hre⟩
    rcases hp.dvd_mul_int hp_prod with hu | hv_dvd
    · exact hpU_nd hu
    · rcases hv_dvd with ⟨w, hw⟩
      exact hp2V ⟨w, by rw [hv, hw]; grind⟩
  have ⟨ha1, ha_dvd, _⟩ := rankApp_spec hQ hp hp_ne2 hnd
  have ha_dvd_4k : rankApp P Q p ∣ 4 * k := (rankApp_dvd_iff hQ hp hp_ne2 hnd (4 * k)).mp hpU4
  have hp2a_nd : ¬ (((p : Int) ^ 2) ∣ lucasU P Q (rankApp P Q p)) := fun h2 =>
    hp2U4_nd (Int.dvd_trans h2 (lucasU_dvd_of_dvd P Q ha1 ha_dvd_4k))
  let idx := ((p : Int) - legendre (lucasDelta P Q) p).toNat
  have hidx_dvd : rankApp P Q p ∣ idx := rankApp_dvd_p_sub_legendre hQ hp hp_ne2 hnd
  rcases hidx_dvd with ⟨s, hs⟩
  have hp_ge3 : p ≥ 3 := by have := hp.1; have := hp.odd_of_ne_two hp_ne2; omega
  have ⟨hleg, _⟩ := euler_criterion hp hp_ne2 hnd
  have hidx_pos : idx ≥ 1 := by
    rcases hleg with h | h <;> (show ((p : Int) - legendre (lucasDelta P Q) p).toNat ≥ 1; rw [h]; omega)
  have hs_pos : s ≥ 1 := by
    by_cases h : s ≥ 1
    · exact h
    · have : s = 0 := by omega
      rw [this] at hs; omega
  have hp_not_idx : ¬ (p ∣ idx) := by
    intro hd
    have hpm1 : idx = p - 1 ∨ idx = p + 1 := by
      rcases hleg with h | h
      · left; show ((p : Int) - legendre (lucasDelta P Q) p).toNat = p - 1; rw [h]; omega
      · right; show ((p : Int) - legendre (lucasDelta P Q) p).toNat = p + 1; rw [h]; omega
    rcases hpm1 with h | h
    · rw [h] at hd
      have := Nat.le_of_dvd (by omega) hd; omega
    · rw [h] at hd
      have h1 : p ∣ 1 := by
        rcases hd with ⟨q, hq⟩
        have : p * (q - 1) = 1 := by
          have hq1 : q ≥ 1 := by
            by_cases h1 : q ≥ 1
            · exact h1
            · exfalso; have hq0 : q = 0 := by omega
              rw [hq0, Nat.mul_zero] at hq; omega
          have : p * (q - 1) + p = p * q := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right p (by omega))]
          omega
        exact ⟨q - 1, this.symm⟩
      have := Nat.le_of_dvd Nat.zero_lt_one h1; omega
  have hps_nd : ¬ (p ∣ s) := fun h => hp_not_idx (by rw [hs]; exact Nat.dvd_mul_left_of_dvd h _)
  have hp2_idx_nd : ¬ (((p : Int) ^ 2) ∣ lucasU P Q idx) := by
    rw [hs, Nat.mul_comm]
    exact lucasU_mul_not_dvd_sq hQ hp ha1 hs_pos ha_dvd hp2a_nd hps_nd
  refine ⟨hpU_nd, ⟨hpU4, hp2U4_nd⟩, hodd_law, ⟨lucasU_dvd_p_sub_legendre hQ hp hp_ne2 hnd, hp2_idx_nd⟩, ?_⟩
  intro k' hk'
  have h4k'_dvd_a : 4 * k' ∣ rankApp P Q p := by
    have hmul := Nat.mul_dvd_mul_left 4 hk'
    rwa [Nat.mul_div_cancel' hodd_law.1] at hmul
  exact Nat.dvd_trans h4k'_dvd_a (rankApp_dvd_p_sub_legendre hQ hp hp_ne2 hnd)

-- ============================================================================
-- PART 6: MULTIPLICATIVE ORDER `multOrd a p` & NON-WIEFERICH CRITERION (THEOREM 3A)
-- ============================================================================

/-- Bounded search for the multiplicative order `ord_p(a)`. -/
def findOrdAux (a p d : Nat) : Nat → Nat
  | 0 => d
  | fuel + 1 =>
    if a ^ d % p = 1 then d
    else findOrdAux a p (d + 1) fuel

/-- Multiplicative order `ord_p(a)` (least `d ≥ 1` with `p ∣ (a^d - 1)` for prime `p ∤ a`). -/
def multOrd (a p : Nat) : Nat :=
  findOrdAux a p 1 p

theorem findOrdAux_spec (a p : Nat) : ∀ (fuel d k : Nat),
    d ≤ k → k < d + fuel → a ^ k % p = 1 →
    d ≤ findOrdAux a p d fuel ∧
    findOrdAux a p d fuel ≤ k ∧
    a ^ (findOrdAux a p d fuel) % p = 1 ∧
    (∀ j : Nat, d ≤ j → j < findOrdAux a p d fuel → a ^ j % p ≠ 1)
  | 0, d, k, h1, h2, _ => by omega
  | fuel + 1, d, k, h1, h2, hk => by
    unfold findOrdAux
    by_cases hd1 : a ^ d % p = 1
    · simp only [hd1, ↓reduceIte]
      exact ⟨Nat.le_refl d, h1, trivial, fun j hj1 hj2 => by omega⟩
    · simp only [hd1, ↓reduceIte]
      have hne : d ≠ k := fun heq => hd1 (heq ▸ hk)
      have ⟨r1, r2, r3, r4⟩ := findOrdAux_spec a p fuel (d + 1) k (by omega) (by omega) hk
      refine ⟨by omega, r2, r3, fun j hj1 hj2 => ?_⟩
      by_cases hjd : j = d
      · rw [hjd]; exact hd1
      · exact r4 j (by omega) hj2

theorem nat_pow_sub_one_dvd_iff {a p m : Nat} (ha : a ≥ 1) (hp : p ≥ 2) :
    p ∣ (a ^ m - 1) ↔ a ^ m % p = 1 := by
  have hge1 : a ^ m ≥ 1 := Nat.pow_pos (by omega)
  constructor
  · intro ⟨k, hk⟩
    have heq : a ^ m = p * k + 1 := by omega
    rw [heq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · intro hmod
    refine ⟨a ^ m / p, ?_⟩
    have hdiv := Nat.div_add_mod (a ^ m) p
    omega

theorem nat_pow_pred_mod_one {a p : Nat} (ha : a ≥ 1) (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hnd_int : ¬ ((p : Int) ∣ (a : Int)) := fun h => hnd (Int.ofNat_dvd.mp h)
  have hflt := int_fermat_little_pred hp hnd_int
  have hge1 : a ^ (p - 1) ≥ 1 := Nat.pow_pos (by omega)
  have hdvd : p ∣ (a ^ (p - 1) - 1) := by
    apply Int.ofNat_dvd.mp
    rw [Int.ofNat_sub hge1, Int.natCast_pow]
    exact hflt
  exact (nat_pow_sub_one_dvd_iff ha hp.1).mp hdvd

theorem multOrd_spec {a p : Nat} (ha : a ≥ 1) (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    multOrd a p ≥ 1 ∧
    p ∣ (a ^ multOrd a p - 1) ∧
    (∀ j : Nat, 1 ≤ j → j < multOrd a p → ¬ (p ∣ (a ^ j - 1))) := by
  have hp2 := hp.1
  have hmod := nat_pow_pred_mod_one ha hp hnd
  have ⟨r1, _, r3, r4⟩ := findOrdAux_spec a p p 1 (p - 1) (by omega) (by omega) hmod
  refine ⟨r1, (nat_pow_sub_one_dvd_iff ha hp2).mpr r3, fun j hj1 hj2 hd => ?_⟩
  exact r4 j hj1 hj2 ((nat_pow_sub_one_dvd_iff ha hp2).mp hd)

theorem nat_pow_mul_sub_one_dvd (a : Nat) (ha : a ≥ 1) (d : Nat) : ∀ s : Nat,
    (a ^ d - 1) ∣ (a ^ (d * s) - 1)
  | 0 => by simp
  | s + 1 => by
    have ih := nat_pow_mul_sub_one_dvd a ha d s
    have hge1 : a ^ (d * s) ≥ 1 := Nat.pow_pos (by omega)
    have hge2 : a ^ d ≥ 1 := Nat.pow_pos (by omega)
    have hcalc : a ^ (d * (s + 1)) - 1 = (a ^ (d * s) - 1) * a ^ d + (a ^ d - 1) := by
      rw [Nat.mul_succ, Nat.pow_add]
      have h1 : (a ^ (d * s) - 1) * a ^ d + a ^ d = a ^ (d * s) * a ^ d := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
      omega
    rw [hcalc]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih _) (Nat.dvd_refl _)

/-- **Multiplicative Order Divisibility Equivalence:** `p ∣ (a^m - 1) ↔ multOrd a p ∣ m`. -/
theorem multOrd_dvd_iff {a p : Nat} (ha : a ≥ 1) (hp : IsPrime p) (hnd : ¬ (p ∣ a)) (m : Nat) :
    p ∣ (a ^ m - 1) ↔ multOrd a p ∣ m := by
  have ⟨hd1, hd_dvd, hd_min⟩ := multOrd_spec ha hp hnd
  let d := multOrd a p
  constructor
  · intro hm_dvd
    have hr_lt : m % d < d := Nat.mod_lt m (by omega)
    have hqm : a ^ (d * (m / d)) % p = 1 :=
      (nat_pow_sub_one_dvd_iff ha hp.1).mp (Nat.dvd_trans hd_dvd (nat_pow_mul_sub_one_dvd a ha d (m / d)))
    have hm1 : a ^ m % p = 1 := (nat_pow_sub_one_dvd_iff ha hp.1).mp hm_dvd
    have hdecomp : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
    have hrem1 : a ^ (m % d) % p = 1 := by
      have h1 : (a ^ (d * (m / d)) * a ^ (m % d)) % p = 1 := by
        rw [← Nat.pow_add, ← hdecomp]; exact hm1
      rw [Nat.mul_mod, hqm, Nat.one_mul, Nat.mod_mod] at h1
      exact h1
    by_cases hr0 : m % d = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · exact absurd ((nat_pow_sub_one_dvd_iff ha hp.1).mpr hrem1) (hd_min (m % d) (by omega) hr_lt)
  · intro hd
    rcases hd with ⟨s, hs⟩
    rw [hs]
    exact Nat.dvd_trans hd_dvd (nat_pow_mul_sub_one_dvd a ha d s)

theorem multOrd_dvd_p_sub_one {a p : Nat} (ha : a ≥ 1) (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    multOrd a p ∣ (p - 1) :=
  (multOrd_dvd_iff ha hp hnd (p - 1)).mp ((nat_pow_sub_one_dvd_iff ha hp.1).mpr (nat_pow_pred_mod_one ha hp hnd))

/-- Binomial lifting for `(1 + p u)^s ≡ 1 + s p u (mod p^2)`. -/
theorem one_add_mul_pow_mod_sq (p u : Nat) : ∀ s : Nat,
    ∃ t : Nat, (1 + p * u) ^ s = 1 + s * p * u + p ^ 2 * t
  | 0 => ⟨0, by simp⟩
  | s + 1 => by
    rcases one_add_mul_pow_mod_sq p u s with ⟨t, ih⟩
    rw [Nat.pow_succ, ih]
    refine ⟨t * (1 + p * u) + s * u * u, ?_⟩
    rw [Nat.pow_two]; grind

/-- **Non-Wieferich Criterion for Base `a`:**
    If `a ≥ 2`, prime `p ∥ (a^m - 1)`, then `p ∤ a` and `p^2 ∤ (a^{p-1} - 1)`! -/
theorem non_wieferich_of_exact_dvd {a p m : Nat} (ha : a ≥ 2) (hp : IsPrime p) (hm : m ≥ 1)
    (hp_dvd : p ∣ (a ^ m - 1)) (hp2_nd : ¬ (p ^ 2 ∣ (a ^ m - 1))) :
    ¬ (p ∣ a) ∧ ¬ (p ^ 2 ∣ (a ^ (p - 1) - 1)) := by
  have hpa_nd : ¬ (p ∣ a) := by
    intro hpa
    have hpow : p ∣ a ^ m := by
      cases m with | zero => omega | succ m' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hpa _
    have hge1 : a ^ m ≥ 1 := Nat.pow_pos (by omega)
    have h1 : p ∣ 1 := by
      rcases hpow with ⟨x, hx⟩; rcases hp_dvd with ⟨y, hy⟩
      have : p * (x - y) = 1 := by
        rw [Nat.mul_sub_left_distrib]; omega
      exact ⟨x - y, this.symm⟩
    have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hp.1; omega
  refine ⟨hpa_nd, ?_⟩
  let d := multOrd a p
  have ⟨hd1, hd_dvd, _⟩ := multOrd_spec (by omega) hp hpa_nd
  have hd_m : d ∣ m := (multOrd_dvd_iff (by omega) hp hpa_nd m).mp hp_dvd
  have hp2d_nd : ¬ (p ^ 2 ∣ (a ^ d - 1)) := fun h2 => by
    rcases hd_m with ⟨r, rfl⟩
    exact hp2_nd (Nat.dvd_trans h2 (nat_pow_mul_sub_one_dvd a (by omega) d r))
  rcases hd_dvd with ⟨u, hu⟩
  have hpu_nd : ¬ (p ∣ u) := fun ⟨v, hv⟩ => hp2d_nd ⟨v, by rw [hu, hv, Nat.pow_two]; grind⟩
  have hd_pm1 : d ∣ (p - 1) := multOrd_dvd_p_sub_one (by omega) hp hpa_nd
  rcases hd_pm1 with ⟨s, hs⟩
  have hs_pos : s ≥ 1 := by
    have := hp.1
    by_cases h : s ≥ 1
    · exact h
    · exfalso; have hs0 : s = 0 := by omega
      rw [hs0, Nat.mul_zero] at hs; omega
  have hs_lt : s < p := by
    have : s ≤ d * s := Nat.le_mul_of_pos_left s (by omega)
    have := hp.1; omega
  have hps_nd : ¬ (p ∣ s) := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have had_eq : a ^ d = 1 + p * u := by
    have hge1 : a ^ d ≥ 1 := Nat.pow_pos (by omega)
    have hu' : a ^ d - 1 = p * u := hu
    omega
  rcases one_add_mul_pow_mod_sq p u s with ⟨t, ht⟩
  have hapm1 : a ^ (p - 1) - 1 = s * p * u + p ^ 2 * t := by
    rw [hs, Nat.pow_mul, had_eq, ht]; omega
  intro hp2_pm1
  rw [hapm1] at hp2_pm1
  have hp2_first : p ^ 2 ∣ s * p * u := by
    rcases hp2_pm1 with ⟨k, hk⟩
    have : p ^ 2 * (k - t) = s * p * u := by rw [Nat.mul_sub_left_distrib]; omega
    exact ⟨k - t, this.symm⟩
  have hp_su : p ∣ s * u := by
    rcases hp2_first with ⟨k, hk⟩
    have hp_pos : p > 0 := by have := hp.1; omega
    have : p * (s * u) = p * (p * k) := by rw [Nat.pow_two] at hk; grind
    exact ⟨k, Nat.eq_of_mul_eq_mul_left hp_pos this⟩
  rcases hp.dvd_mul hp_su with h1 | h2
  · exact hps_nd h1
  · exact hpu_nd h2

/-- For odd `k ≥ 1` and prime `p ∤ a`, `k ∣ ord_p(a) ↔ k ∣ ord_p(a^2)`. -/
theorem odd_dvd_multOrd_iff_sq {a p k : Nat} (ha : a ≥ 1) (hp : IsPrime p) (hnd : ¬ (p ∣ a))
    (hk_odd : k % 2 = 1) : k ∣ multOrd a p ↔ k ∣ multOrd (a * a) p := by
  have ha2_ge1 : a * a ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have hnd2 : ¬ (p ∣ a * a) := fun h => (hp.dvd_mul h).elim hnd hnd
  have hpow2 : ∀ m : Nat, (a * a) ^ m = a ^ (2 * m) := by
    intro m; rw [← Nat.pow_two, ← Nat.pow_mul]
  have hd2_dvd : multOrd (a * a) p ∣ multOrd a p := by
    rw [← multOrd_dvd_iff ha2_ge1 hp hnd2, hpow2]
    exact (multOrd_dvd_iff ha hp hnd _).mpr ⟨2, Nat.mul_comm _ _⟩
  have hd_dvd_2d2 : multOrd a p ∣ 2 * multOrd (a * a) p := by
    rw [← multOrd_dvd_iff ha hp hnd, ← hpow2]
    exact (multOrd_spec ha2_ge1 hp hnd2).2.1
  constructor
  · intro hk_d
    have hcop : Nat.gcd k 2 = 1 := by
      rw [Nat.gcd_comm]
      exact isPrime_two.coprime_of_not_dvd (fun h => by omega)
    exact nat_dvd_of_dvd_mul_left hcop (Nat.dvd_trans hk_d hd_dvd_2d2)
  · intro hk_d2
    exact Nat.dvd_trans hk_d2 hd2_dvd

end WallSunSunATG
