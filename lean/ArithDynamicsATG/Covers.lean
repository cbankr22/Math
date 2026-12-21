/-
  ArithDynamicsATG/Covers.lean
  100% AXIOM-FREE formalization of ALL THREE pure-Q modular Belyi covers used in Family 006:
    1. Cover 1: `f_24(U) = X_0(3)(U^6) = (U^6 - 1)(9 U^6 - 1)^3 / (-64 U^6)` (deg 24, metric `L_∞`)
       - Exact identity `(27 W^2 - 18 W - 1)^2 - (W - 1)(9 W - 1)^3 = 64 W`
       - Discriminants & resultants supported exclusively on `{2, 3}` (good reduction `q ≥ 5`)
       - Zero rational marks factorization `W^2 (9 W - 1)^3 + (9 - W)^3 = (W+1)(27 W^2 + 10 W + 27)(27 W^2 - 46 W + 27)`
       - Global height excess `||F_24||_2^2 ≤ 1550422 M^2`, `R_{f_24} ≤ 0.844713 < 0.8448`
    2. Cover 2: `f_{X_0(8)}(u) = 4 (u^4 - u^2 + 1)^3 / (27 u^4 (u^2 - 1)^2)` (deg 12, metric `I_2`)
       - Exact identity `4(w^2 - w + 1)^3 - 27 w^2 (w - 1)^2 = (2 w^3 - 3 w^2 - 3 w + 2)^2 = ((2w-1)(w+1)(w-2))^2`
       - Exact derivative identity `3 P' Q_den - 2 P Q_den' = 2 u R`
       - Exact discriminants & resultants supported exclusively on `{2, 3}` (`Res(P, Q) = 1`)
       - Zero real/rational marks on `t < 1` (`f_{X_0(8)}(u) ≥ 1` on `R \ {0, ±1}`)
       - Global height excess on `t ∈ [-1, 1]`: `||G_t||_2^2 / max(1, 1-t)^2 ≤ 6123/2`,
         simplex convexity `(1+a1)(1+a2)(1+a3) ≤ 4(1+a1 a2 a3)`, `R_{X_0(8)}^{[-1,1]} ≤ 0.577127 < 0.5772`
    3. Cover 3: `f_18(U) = X_0(2)(U^6) = (4 U^6 - 1)^3 / (27 U^6)` (deg 18, metric `L_∞`)
       - Exact identity `(4 W - 1)^3 - 27 W = (W - 1)(8 W + 1)^2`
       - Discriminants & resultants supported exclusively on `{2, 3}`
       - Zero rational marks factorization `W(4W-1)^3 - (4-W)^3 = (W-1)(W+1)(64 W^2 - 47 W + 64)`
       - Global convexity height excess `||F_18 / M||_2^2 ≤ 6626` (and `≤ 6545` for `|Y_0| ≥ |X_0|`),
         `R_{18,glob} ≤ 0.787303 < 0.787304` and `R_{18,Y≥X} ≤ 0.786961 < 0.7870`
-/
import ArithDynamicsATG.Basic

namespace ArithDynamicsATG

open RealLogField

-- ============================================================================
-- PART 1: EXACT `Int` POLYNOMIAL ARITHMETIC, BAREISS DETERMINANT & RESULTANTS
-- ============================================================================

def polyTrimRev : List Int → List Int
  | [] => [0]
  | [x] => [x]
  | x :: xs => if x == 0 then polyTrimRev xs else x :: xs

def polyTrim (p : List Int) : List Int :=
  (polyTrimRev p.reverse).reverse

def polyAddRaw : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddRaw xs ys

def polyAdd (p q : List Int) : List Int := polyTrim (polyAddRaw p q)
def polyScale (c : Int) (p : List Int) : List Int := polyTrim (p.map (fun a => c * a))
def polySub (p q : List Int) : List Int := polyAdd p (polyScale (-1) q)

def polyMulRaw : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, q => polyAddRaw (q.map (fun y => x * y)) (0 :: polyMulRaw xs q)

def polyMul (p q : List Int) : List Int := polyTrim (polyMulRaw p q)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul (polyPow p n) p

def polyDerivAux (i : Nat) : List Int → List Int
  | [] => []
  | x :: xs => ((i : Int) * x) :: polyDerivAux (i + 1) xs

def polyDeriv (p : List Int) : List Int :=
  match p with
  | [] => [0]
  | _ :: xs => polyTrim (polyDerivAux 1 xs)

def polyCompose (f g : List Int) : List Int :=
  let rec go (gp acc : List Int) : List Int → List Int
    | [] => acc
    | c :: cs =>
      let acc' := if c == 0 then acc else polyAdd acc (polyScale c gp)
      go (polyMul gp g) acc' cs
  go [1] [0] f

/-- Exact integer determinant via fraction-free Bareiss elimination on an `n × n` matrix. -/
def detBareissAux : Nat → Int → Int → List (List Int) → Int
  | 0, sign, prev, M =>
    match M with
    | [] => sign
    | [r] => sign * (r.getD 0 0)
    | _ => sign * prev
  | fuel + 1, sign, prev, M =>
    match M with
    | [] => sign
    | [r] => sign * (r.getD 0 0)
    | rows =>
      let rec findPivot (idx : Nat) : List (List Int) → Option Nat
        | [] => none
        | r :: rs => if r.getD 0 0 != 0 then some idx else findPivot (idx + 1) rs
      match findPivot 0 rows with
      | none => 0
      | some pIdx =>
        let (rows', sign') :=
          if pIdx == 0 then (rows, sign)
          else
            let r0 := rows.getD 0 []
            let rp := rows.getD pIdx []
            let swapped := rows.zipIdx.map fun (r, i) =>
              if i == 0 then rp else if i == pIdx then r0 else r
            (swapped, -sign)
        match rows' with
        | [] => 0
        | pivRow :: rest =>
          let piv := pivRow.getD 0 0
          let pivTail := pivRow.drop 1
          let nextMat := rest.map fun r =>
            let rk0 := r.getD 0 0
            let rTail := r.drop 1
            (rTail.zip pivTail).map fun (rij, p0j) =>
              (rij * piv - rk0 * p0j) / prev
          detBareissAux fuel sign' piv nextMat

def detBareiss (M : List (List Int)) : Int :=
  detBareissAux M.length 1 1 M

def zerosList (k : Nat) : List Int := List.replicate k 0

/-- Exact Sylvester resultant `Res(f, g)` over `Z`. -/
def polyResultant (f g : List Int) : Int :=
  let f' := polyTrim f
  let g' := polyTrim g
  let m := f'.length - 1
  let n := g'.length - 1
  if m == 0 && n == 0 then 1
  else if m == 0 then (f'.getD 0 0) ^ n
  else if n == 0 then (g'.getD 0 0) ^ m
  else
    let fRev := f'.reverse
    let gRev := g'.reverse
    let rowsF := (List.range n).map fun i =>
      zerosList i ++ fRev ++ zerosList (n - 1 - i)
    let rowsG := (List.range m).map fun i =>
      zerosList i ++ gRev ++ zerosList (m - 1 - i)
    detBareiss (rowsF ++ rowsG)

/-- Exact polynomial discriminant `disc(f)` over `Z`. -/
def polyDisc (f : List Int) : Int :=
  let f' := polyTrim f
  let n := f'.length - 1
  let res := polyResultant f' (polyDeriv f')
  let sign : Int := if ((n * (n - 1)) / 2) % 2 == 1 then -1 else 1
  let lead := f'.getD n 1
  sign * (res / lead)

/-- Helper: a prime `q ≥ 5` divides no `2^a * 3^b`. -/
theorem not_dvd_two_three_pow {q : Nat} (hq : IsPrime q) (hq5 : q ≥ 5) (a b : Nat) :
    ¬ (q ∣ 2 ^ a * 3 ^ b) := by
  have hnot2 : ¬ (q ∣ 2) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot3 : ¬ (q ∣ 3) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  intro hd
  rcases hq.dvd_mul hd with h2 | h3
  · exact hnot2 (hq.dvd_pow h2)
  · exact hnot3 (hq.dvd_pow h3)

-- ============================================================================
-- PART 2: RING HOMOMORPHISM `evalPolyR : Z[X] → (R → R)` FOR ANY `[RealLogField R]`
-- ============================================================================

section EvalPoly

variable {R : Type} [RealLogField R]

/-- Horner evaluation of an integer polynomial `List Int` in any `[RealLogField R]`. -/
def evalPolyR : List Int → R → R
  | [], _ => 0
  | c :: cs, x => ofIntR c + x * evalPolyR cs x

private theorem evalPolyR_append_zero (p : List Int) (x : R) :
    evalPolyR (p ++ [0]) x = evalPolyR p x := by
  induction p with
  | nil =>
    simp only [List.nil_append, evalPolyR, ofIntR_zero]
    rw [mul_zero', RealLogField.zero_add]
  | cons c cs ih =>
    simp only [List.cons_append, evalPolyR, ih]

private theorem evalPolyR_trimRev (p : List Int) (x : R) :
    evalPolyR (polyTrimRev p).reverse x = evalPolyR p.reverse x := by
  induction p with
  | nil =>
    simp only [polyTrimRev, List.reverse_cons, List.reverse_nil, List.nil_append, evalPolyR, ofIntR_zero]
    rw [mul_zero', RealLogField.zero_add]
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      unfold polyTrimRev
      by_cases hc : c = 0
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih]
        have hrev : (0 :: d :: ds).reverse = (d :: ds).reverse ++ [0] := List.reverse_cons
        rw [hrev, evalPolyR_append_zero]
      · have hbeq : (c == 0) = false := beq_false_of_ne hc
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

theorem evalPolyR_trim (p : List Int) (x : R) :
    evalPolyR (polyTrim p) x = evalPolyR p x := by
  unfold polyTrim
  rw [evalPolyR_trimRev, List.reverse_reverse]

theorem evalPolyR_addRaw (p q : List Int) (x : R) :
    evalPolyR (polyAddRaw p q) x = evalPolyR p x + evalPolyR q x := by
  induction p generalizing q with
  | nil => simp only [polyAddRaw, evalPolyR, RealLogField.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp only [polyAddRaw, evalPolyR, add_zero']
    | cons b bs =>
      simp only [polyAddRaw, evalPolyR, ih bs, ofIntR_add, RealLogField.left_distrib]
      ac_rfl

theorem evalPolyR_add (p q : List Int) (x : R) :
    evalPolyR (polyAdd p q) x = evalPolyR p x + evalPolyR q x := by
  unfold polyAdd; rw [evalPolyR_trim, evalPolyR_addRaw]

theorem evalPolyR_map_mul (c : Int) (p : List Int) (x : R) :
    evalPolyR (p.map (fun a => c * a)) x = ofIntR c * evalPolyR p x := by
  induction p with
  | nil => simp only [List.map_nil, evalPolyR, mul_zero']
  | cons a as ih =>
    simp only [List.map_cons, evalPolyR, ih, ofIntR_mul, RealLogField.left_distrib]
    congr 1; ac_rfl

theorem evalPolyR_scale (c : Int) (p : List Int) (x : R) :
    evalPolyR (polyScale c p) x = ofIntR c * evalPolyR p x := by
  unfold polyScale; rw [evalPolyR_trim, evalPolyR_map_mul]

theorem evalPolyR_sub (p q : List Int) (x : R) :
    evalPolyR (polySub p q) x = evalPolyR p x - evalPolyR q x := by
  unfold polySub
  rw [evalPolyR_add, evalPolyR_scale, ofIntR_neg, ofIntR_one, neg_mul',
      RealLogField.one_mul, RealLogField.sub_eq_add_neg]

theorem evalPolyR_mulRaw (p q : List Int) (x : R) :
    evalPolyR (polyMulRaw p q) x = evalPolyR p x * evalPolyR q x := by
  induction p with
  | nil => simp only [polyMulRaw, evalPolyR, zero_mul']
  | cons a as ih =>
    simp only [polyMulRaw]
    rw [evalPolyR_addRaw, evalPolyR_map_mul]
    simp only [evalPolyR, ofIntR_zero, RealLogField.zero_add, ih, right_distrib']
    congr 1; ac_rfl

theorem evalPolyR_mul (p q : List Int) (x : R) :
    evalPolyR (polyMul p q) x = evalPolyR p x * evalPolyR q x := by
  unfold polyMul; rw [evalPolyR_trim, evalPolyR_mulRaw]

theorem evalPolyR_pow (p : List Int) (x : R) :
    ∀ k : Nat, evalPolyR (polyPow p k) x = powR (evalPolyR p x) k
  | 0 => by simp only [polyPow, evalPolyR, powR, ofIntR_one, mul_zero', add_zero']
  | k + 1 => by simp only [polyPow, evalPolyR_mul, evalPolyR_pow p x k, powR]

theorem powR_two (x : R) : powR x 2 = x * x := by
  simp only [powR, RealLogField.one_mul]

end EvalPoly

-- ============================================================================
-- PART 3: COVER 1 — `f_24(U) = X_0(3)(U^6)` (DEGREE 24, BEAL METRIC `L_∞`)
-- ============================================================================

def p24_W_sq   : List Int := [-1, -18, 27]                   -- 27 W^2 - 18 W - 1
def p24_W_lin  : List Int := [-1, 1]                         -- W - 1
def p24_W_cub  : List Int := [-1, 9]                         -- 9 W - 1
def p24_U_a    : List Int := [-1, 0, 0, 0, 0, 0, 1]          -- U^6 - 1
def p24_U_b    : List Int := [-1, 0, 0, 0, 0, 0, 9]          -- 9 U^6 - 1

/-- **Cover 1 (`f_24`) Exact Integer Polynomial Identities, Bad Primes `{2, 3}`, and
    Non-Rationality Factorization (`Proposition 2.3`):** 100% pure-kernel `decide`, ZERO axioms! -/
theorem f24_exact_int_structure :
    polySub (polyPow p24_W_sq 2) (polyMul p24_W_lin (polyPow p24_W_cub 3)) = [0, 64] ∧
    polyDisc p24_W_sq = 432 ∧
    polyResultant p24_W_lin p24_W_cub = 8 ∧
    polyResultant p24_W_lin p24_W_sq = 8 ∧
    polyResultant p24_W_cub p24_W_sq = -216 ∧
    polyDisc p24_U_a = 46656 ∧
    polyDisc p24_U_b = 2754990144 ∧
    polyResultant p24_U_a p24_U_b = 262144 ∧
    polyAdd (polyMul [0, 0, 1] (polyPow [-1, 9] 3)) (polyPow [9, -1] 3) =
      polyMul (polyMul [1, 1] [27, 10, 27]) [27, -46, 27] ∧
    polyDisc [27, 10, 27] = -2816 ∧
    polyDisc [27, -46, 27] = -800 ∧
    (729 * 729 + 972 * 972 + 270 * 270 + 28 * 28 + 1 : Int) = 1549910 ∧
    (2 * 28 * 64 : Int) = 3584 ∧
    (64 * 64 : Int) = 4096 ∧
    (1549910 - 3584 + 4096 : Int) = 1550422 := by decide

/-- Good reduction of `f_24` at every prime `q ≥ 5`. -/
theorem f24_good_reduction_ge5 {q : Nat} (hq : IsPrime q) (hq5 : q ≥ 5) :
    ¬ (q ∣ 432) ∧ ¬ (q ∣ 8) ∧ ¬ (q ∣ 216) ∧ ¬ (q ∣ 46656) ∧ ¬ (q ∣ 2754990144) ∧ ¬ (q ∣ 262144) := by
  have h1 : (432 : Nat) = 2 ^ 4 * 3 ^ 3 := by decide
  have h2 : (8 : Nat) = 2 ^ 3 * 3 ^ 0 := by decide
  have h3 : (216 : Nat) = 2 ^ 3 * 3 ^ 3 := by decide
  have h4 : (46656 : Nat) = 2 ^ 6 * 3 ^ 6 := by decide
  have h5 : (2754990144 : Nat) = 2 ^ 6 * 3 ^ 16 := by decide
  have h6 : (262144 : Nat) = 2 ^ 18 * 3 ^ 0 := by decide
  exact ⟨h1 ▸ not_dvd_two_three_pow hq hq5 4 3,
         h2 ▸ not_dvd_two_three_pow hq hq5 3 0,
         h3 ▸ not_dvd_two_three_pow hq hq5 3 3,
         h4 ▸ not_dvd_two_three_pow hq hq5 6 6,
         h5 ▸ not_dvd_two_three_pow hq hq5 6 16,
         h6 ▸ not_dvd_two_three_pow hq hq5 18 0⟩

/-- Exact `f_24` Belyi identity `(27 W^2 - 18 W - 1)^2 - (W - 1)(9 W - 1)^3 = 64 W` over any `[RealLogField R]`. -/
theorem f24_belyi_identity {R : Type} [RealLogField R] (W : R) :
    powR (evalPolyR p24_W_sq W) 2 - evalPolyR p24_W_lin W * powR (evalPolyR p24_W_cub W) 3 =
    ofNatR 64 * W := by
  have h := congrArg (fun p => evalPolyR p W) f24_exact_int_structure.1
  rw [evalPolyR_sub, evalPolyR_pow, evalPolyR_mul, evalPolyR_pow] at h
  have hrhs : evalPolyR ([0, 64] : List Int) W = ofNatR 64 * W := by
    simp only [evalPolyR, ofIntR_zero, RealLogField.zero_add, mul_zero', add_zero']
    exact RealLogField.mul_comm _ _
  rwa [hrhs] at h

/-- **Global `L^2`-Norm Bound on `F_24` (`Proposition 2.4(a)`):**
    For ALL `X0, Y0, K0, M` in `[RealLogField R]` with `X0 - Y0 = K0`, `0 ≤ M`,
    `-M ≤ X0 ≤ M`, `-M ≤ Y0 ≤ M`, `-M ≤ K0 ≤ M`, we have
    `1549910 * K0^2 - 3584 * K0 * X0 + 4096 * X0^2 ≤ 1550422 * M^2`. -/
theorem f24_L2_sq_global_le {R : Type} [RealLogField R] {X0 Y0 K0 M : R}
    (hsub : X0 - Y0 = K0) (_hM : 0 ≤ M)
    (hX1 : -M ≤ X0) (hX2 : X0 ≤ M) (hY1 : -M ≤ Y0) (hY2 : Y0 ≤ M)
    (hK1 : -M ≤ K0) (hK2 : K0 ≤ M) :
    ofNatR 1549910 * (K0 * K0) - ofNatR 3584 * (K0 * X0) + ofNatR 4096 * (X0 * X0) ≤
    ofNatR 1550422 * (M * M) := by
  -- Helper: reduce to `K0 ≥ 0` by negating `(X0, Y0, K0)` if needed
  have aux : ∀ {x y k : R}, x - y = k → 0 ≤ k → k ≤ M → -M ≤ x → x ≤ M → -M ≤ y → y ≤ M →
      ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * x) + ofNatR 4096 * (x * x) ≤
      ofNatR 1550422 * (M * M) := by
    intro x y k hxy hk0 hkM hx1 hx2 hy1 _hy2
    rcases RealLogField.le_total 0 x with hx0 | hxneg
    · -- Same sign: `0 ≤ k ≤ M`, `0 ≤ x ≤ M`.
      have hterm : ofNatR 4096 * (x * x) - ofNatR 3584 * (k * x) ≤
                   ofNatR 4096 * (M * M) - ofNatR 3584 * (k * M) ∨
                   ofNatR 4096 * (x * x) - ofNatR 3584 * (k * x) ≤ 0 := by
        rcases RealLogField.le_total (ofNatR 3584 * k) (ofNatR 4096 * x) with hge | hle
        · left
          have h1 : ofNatR 4096 * x - ofNatR 3584 * k ≥ 0 := sub_nonneg_of_le hge
          have h2 : ofNatR 4096 * x - ofNatR 3584 * k ≤ ofNatR 4096 * M - ofNatR 3584 * k :=
            sub_le_sub' (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 4096) hx2) (RealLogField.le_refl _)
          have h3 : (ofNatR 4096 * x - ofNatR 3584 * k) * x ≤
                    (ofNatR 4096 * M - ofNatR 3584 * k) * M :=
            mul_le_mul_nonneg' h1 hx0 h2 hx2
          have e1 : (ofNatR 4096 * x - ofNatR 3584 * k) * x =
                    ofNatR 4096 * (x * x) - ofNatR 3584 * (k * x) := by
            rw [sub_mul', RealLogField.mul_assoc, RealLogField.mul_assoc]
          have e2 : (ofNatR 4096 * M - ofNatR 3584 * k) * M =
                    ofNatR 4096 * (M * M) - ofNatR 3584 * (k * M) := by
            rw [sub_mul', RealLogField.mul_assoc, RealLogField.mul_assoc]
          rwa [e1, e2] at h3
        · right
          have h1 : 0 ≤ (ofNatR 3584 * k - ofNatR 4096 * x) * x :=
            RealLogField.mul_nonneg (sub_nonneg_of_le hle) hx0
          have e1 : (ofNatR 3584 * k - ofNatR 4096 * x) * x =
                    -(ofNatR 4096 * (x * x) - ofNatR 3584 * (k * x)) := by
            rw [sub_mul', RealLogField.mul_assoc, RealLogField.mul_assoc, neg_sub']
          rw [e1] at h1
          have h2 := neg_le_neg' h1
          rwa [neg_neg', neg_zero'] at h2
      have hre : ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * x) + ofNatR 4096 * (x * x) =
                 ofNatR 1549910 * (k * k) + (ofNatR 4096 * (x * x) - ofNatR 3584 * (k * x)) := by
        rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]; ac_rfl
      rw [hre]
      rcases hterm with hpos | hnonpos
      · have hstep1 := RealLogField.add_le_add_left hpos (ofNatR 1549910 * (k * k))
        have hstep2 : ofNatR 1549910 * (k * k) + (ofNatR 4096 * (M * M) - ofNatR 3584 * (k * M)) ≤
                      ofNatR 1550422 * (M * M) := by
          have hkterm : ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * M) ≤
                        ofNatR 1546326 * (M * M) := by
            rcases RealLogField.le_total (ofNatR 3584 * M) (ofNatR 1549910 * k) with hge | hle
            · have h1 := sub_nonneg_of_le hge
              have h2 : ofNatR 1549910 * k - ofNatR 3584 * M ≤ ofNatR 1549910 * M - ofNatR 3584 * M :=
                sub_le_sub' (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 1549910) hkM) (RealLogField.le_refl _)
              have h3 := mul_le_mul_nonneg' h1 hk0 h2 hkM
              have e1 : (ofNatR 1549910 * k - ofNatR 3584 * M) * k =
                        ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * M) := by
                rw [sub_mul', RealLogField.mul_assoc, RealLogField.mul_assoc, RealLogField.mul_comm M k]
              have e2 : (ofNatR 1549910 * M - ofNatR 3584 * M) * M =
                        ofNatR 1546326 * (M * M) := by
                rw [← sub_mul', RealLogField.mul_assoc]
                have hdiff : ofNatR (R := R) 1549910 - ofNatR 3584 = ofNatR 1546326 := by
                  rw [← ofNatR_sub (by decide)]
                rw [hdiff]
              rwa [e1, e2] at h3
            · have hnonpos2 : ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * M) ≤ 0 := by
                have h1 : 0 ≤ (ofNatR 3584 * M - ofNatR 1549910 * k) * k :=
                  RealLogField.mul_nonneg (sub_nonneg_of_le hle) hk0
                have e1 : (ofNatR 3584 * M - ofNatR 1549910 * k) * k =
                          -(ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * M)) := by
                  rw [sub_mul', RealLogField.mul_assoc, RealLogField.mul_assoc,
                      RealLogField.mul_comm M k, neg_sub']
                rw [e1] at h1
                have h2 := neg_le_neg' h1
                rwa [neg_neg', neg_zero'] at h2
              exact RealLogField.le_trans hnonpos2
                (RealLogField.mul_nonneg (ofNatR_nonneg 1546326) (sq_nonneg' M))
          have e3 : ofNatR 1549910 * (k * k) + (ofNatR 4096 * (M * M) - ofNatR 3584 * (k * M)) =
                    (ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * M)) + ofNatR 4096 * (M * M) := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]; ac_rfl
          rw [e3]
          have hsum := add_le_add_right' hkterm (ofNatR 4096 * (M * M))
          have hcoeff : ofNatR (R := R) 1546326 * (M * M) + ofNatR 4096 * (M * M) =
                        ofNatR 1550422 * (M * M) := by
            rw [← right_distrib', ← ofNatR_add]
          rwa [hcoeff] at hsum
        exact RealLogField.le_trans hstep1 hstep2
      · have h1 := add_le_add'
          (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 1549910) (mul_le_mul_nonneg' hk0 hk0 hkM hkM)) hnonpos
        rw [add_zero'] at h1
        exact RealLogField.le_trans h1
          (mul_le_mul_of_nonneg_right' (sq_nonneg' M) (ofNatR_le (by decide : 1549910 ≤ 1550422)))
    · -- Opposite sign: `k ≥ 0`, `x ≤ 0`; set `v = -x ≥ 0`, then `k + v = -y ≤ M`.
      let v := -x
      have hv0 : 0 ≤ v := by
        have h := neg_le_neg' hxneg; rwa [neg_zero'] at h
      have hkv_eq : k + v = -y := by
        have h1 : -y = k + -x := by
          rw [← hxy, RealLogField.sub_eq_add_neg, RealLogField.add_comm x (-y),
              RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
        exact h1.symm
      have hkvM : k + v ≤ M := by
        rw [hkv_eq]; have h := neg_le_neg' hy1; rwa [neg_neg'] at h
      have hsq : (k + v) * (k + v) ≤ M * M :=
        mul_le_mul_nonneg' (add_le_add' hk0 hv0 |> fun h => by rwa [RealLogField.zero_add] at h)
          (add_le_add' hk0 hv0 |> fun h => by rwa [RealLogField.zero_add] at h) hkvM hkvM
      have hdom : ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * x) + ofNatR 4096 * (x * x) ≤
                  ofNatR 1549910 * ((k + v) * (k + v)) := by
        have hx_neg : x = -v := (neg_neg' x).symm
        have hdiff : ofNatR 1549910 * ((k + v) * (k + v)) -
                     (ofNatR 1549910 * (k * k) - ofNatR 3584 * (k * x) + ofNatR 4096 * (x * x)) =
                     ofNatR 3096236 * (k * v) + ofNatR 1545814 * (v * v) := by
          have hexp : (k + v) * (k + v) = k * k + (ofNatR 2 * (k * v) + v * v) := by
            rw [RealLogField.left_distrib, right_distrib', right_distrib', RealLogField.mul_comm v k]
            have h2kv : k * v + k * v = ofNatR 2 * (k * v) := by
              have h2 : ofNatR (R := R) 2 = 1 + 1 := by rw [← ofNatR_one, ← ofNatR_add]
              rw [h2, right_distrib', RealLogField.one_mul]
            have e : (k * k + k * v) + (k * v + v * v) = k * k + ((k * v + k * v) + v * v) := by ac_rfl
            rw [e, h2kv]
          have hkx : k * x = -(k * v) := by rw [hx_neg, mul_neg']
          have hxx : x * x = v * v := by rw [hx_neg, neg_mul_neg']
          have h1 : ofNatR (R := R) 1549910 * (ofNatR 2 * (k * v)) = ofNatR 3099820 * (k * v) := by
            rw [← RealLogField.mul_assoc, ← ofNatR_mul]
          rw [hexp, hkx, hxx, mul_neg' (ofNatR 3584) (k * v),
              RealLogField.left_distrib, RealLogField.left_distrib, h1,
              RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_neg']
          have hsub1 : ofNatR (R := R) 3099820 * (k * v) + -(ofNatR 3584 * (k * v)) =
                       ofNatR 3096236 * (k * v) := by
            rw [← RealLogField.sub_eq_add_neg, ← sub_mul', ← ofNatR_sub (by decide)]
          have hsub2 : ofNatR (R := R) 1549910 * (v * v) + -(ofNatR 4096 * (v * v)) =
                       ofNatR 1545814 * (v * v) := by
            rw [← RealLogField.sub_eq_add_neg, ← sub_mul', ← ofNatR_sub (by decide)]
          rw [neg_add', neg_add']
          have er : (ofNatR 1549910 * (k * k) + (ofNatR 3099820 * (k * v) + ofNatR 1549910 * (v * v))) +
                    (-(ofNatR 1549910 * (k * k)) + -(ofNatR 3584 * (k * v)) + -(ofNatR 4096 * (v * v))) =
                    (ofNatR 1549910 * (k * k) + -(ofNatR 1549910 * (k * k))) +
                    ((ofNatR 3099820 * (k * v) + -(ofNatR 3584 * (k * v))) +
                     (ofNatR 1549910 * (v * v) + -(ofNatR 4096 * (v * v)))) := by ac_rfl
          rw [er, RealLogField.add_neg_cancel, RealLogField.zero_add, hsub1, hsub2]
        apply le_of_sub_nonneg
        rw [hdiff]
        have t1 := RealLogField.mul_nonneg (ofNatR_nonneg 3096236) (RealLogField.mul_nonneg hk0 hv0)
        have t2 := RealLogField.mul_nonneg (ofNatR_nonneg 1545814) (sq_nonneg' v)
        have hsum := add_le_add' t1 t2
        rwa [RealLogField.zero_add] at hsum
      exact RealLogField.le_trans hdom
        (RealLogField.le_trans
          (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 1549910) hsq)
          (mul_le_mul_of_nonneg_right' (sq_nonneg' M) (ofNatR_le (by decide : 1549910 ≤ 1550422))))
  rcases RealLogField.le_total 0 K0 with hk0 | hkneg
  · exact aux hsub hk0 hK2 hX1 hX2 hY1 hY2
  · have hk0' : 0 ≤ -K0 := by have h := neg_le_neg' hkneg; rwa [neg_zero'] at h
    have hsub' : (-X0) - (-Y0) = -K0 := by
      rw [← hsub, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg']
    have h1 := aux hsub' hk0'
      (by have h := neg_le_neg' hK1; rwa [neg_neg'] at h)
      (neg_le_neg' hX2) (by have h := neg_le_neg' hX1; rwa [neg_neg'] at h)
      (neg_le_neg' hY2) (by have h := neg_le_neg' hY1; rwa [neg_neg'] at h)
    rwa [neg_mul_neg' K0 K0, neg_mul_neg' K0 X0, neg_mul_neg' X0 X0] at h1

/-- Certified `FIV` enclosure of `R_{f_24} = (3 log(80/9) + (1/2) log(1550422))/24 + (1/4) log 3`. -/
def R_f24_FIV : FIV :=
  let num := fivAdd (fivScale 3 (fivLogPos 80 9)) (fivScale (Q.frac 1 2) (fivLogNat 1550422))
  fivAdd (fivDivNat num 24) (fivScale (Q.frac 1 4) L3_FIV)

def R_f24_UB : Q := fivHiQ R_f24_FIV

theorem R_f24_cert :
    R_f24_FIV.2 < 844713000000 ∧ R_f24_UB < Q.frac 8448 10000 := by decide

-- ============================================================================
-- PART 4: COVER 2 — `f_{X_0(8)}(u)` (DEGREE 12, EUCLIDEAN METRIC `I_2`)
-- ============================================================================

def P_x8_int     : List Int := [1, 0, -1, 0, 1]              -- u^4 - u^2 + 1
def Q_x8_int     : List Int := [0, -1, 0, 1]                 -- u(u^2 - 1)
def Q_x8_den_int : List Int := [0, 0, -1, 0, 1]              -- u^4 - u^2
def Q_x8_sq_int  : List Int := [0, 0, 0, 0, 1, 0, -2, 0, 1]  -- u^4 (u^2 - 1)^2
def R_x8_int     : List Int := [2, 0, -3, 0, -3, 0, 2]       -- 2 u^6 - 3 u^4 - 3 u^2 + 2

def Pw_x8_int    : List Int := [1, -1, 1]                    -- w^2 - w + 1
def Qw_x8_int    : List Int := [0, 0, 1, -2, 1]              -- w^2 (w - 1)^2
def Rw_x8_int    : List Int := [2, -3, -3, 2]                -- 2 w^3 - 3 w^2 - 3 w + 2

/-- **Cover 2 (`f_{X_0(8)}`) Exact Integer Identities, Derivative, Discriminants, Resultants:**
    100% pure-kernel `decide`, ZERO axioms! -/
theorem fX08_exact_int_structure :
    polyMul [-1, 2] (polyMul [1, 1] [-2, 1]) = Rw_x8_int ∧
    polySub (polyScale 4 (polyPow Pw_x8_int 3)) (polyScale 27 Qw_x8_int) = polyPow Rw_x8_int 2 ∧
    polySub (polyScale 4 (polyPow P_x8_int 3)) (polyScale 27 Q_x8_sq_int) = polyPow R_x8_int 2 ∧
    polySub (polyScale 3 (polyMul (polyDeriv P_x8_int) Q_x8_den_int))
            (polyScale 2 (polyMul P_x8_int (polyDeriv Q_x8_den_int))) =
      polyMul [0, 2] R_x8_int ∧
    polyResultant P_x8_int Q_x8_int = 1 ∧
    polyDisc P_x8_int = 144 ∧
    polyDisc Q_x8_int = 4 ∧
    polyDisc R_x8_int = -136048896 ∧
    polyResultant P_x8_int R_x8_int = 729 ∧
    polyResultant Q_x8_int R_x8_int = 8 := by decide

/-- Good reduction of `f_{X_0(8)}` at every prime `q ≥ 5`. -/
theorem fX08_good_reduction_ge5 {q : Nat} (hq : IsPrime q) (hq5 : q ≥ 5) :
    ¬ (q ∣ 144) ∧ ¬ (q ∣ 4) ∧ ¬ (q ∣ 136048896) ∧ ¬ (q ∣ 729) ∧ ¬ (q ∣ 8) := by
  have h1 : (144 : Nat) = 2 ^ 4 * 3 ^ 2 := by decide
  have h2 : (4 : Nat) = 2 ^ 2 * 3 ^ 0 := by decide
  have h3 : (136048896 : Nat) = 2 ^ 8 * 3 ^ 12 := by decide
  have h4 : (729 : Nat) = 2 ^ 0 * 3 ^ 6 := by decide
  have h5 : (8 : Nat) = 2 ^ 3 * 3 ^ 0 := by decide
  exact ⟨h1 ▸ not_dvd_two_three_pow hq hq5 4 2,
         h2 ▸ not_dvd_two_three_pow hq hq5 2 0,
         h3 ▸ not_dvd_two_three_pow hq hq5 8 12,
         h4 ▸ not_dvd_two_three_pow hq hq5 0 6,
         h5 ▸ not_dvd_two_three_pow hq hq5 3 0⟩

section FX08Real

variable {R : Type} [RealLogField R]

/-- Exact `f_{X_0(8)}` Belyi identity `4 (w^2 - w + 1)^3 - 27 w^2 (w - 1)^2 = (2 w^3 - 3 w^2 - 3 w + 2)^2`. -/
theorem fX08_belyi_identity_w (w : R) :
    ofNatR 4 * powR (evalPolyR Pw_x8_int w) 3 - ofNatR 27 * evalPolyR Qw_x8_int w =
    powR (evalPolyR Rw_x8_int w) 2 := by
  have h := congrArg (fun p => evalPolyR p w) fX08_exact_int_structure.2.1
  rw [evalPolyR_sub, evalPolyR_scale, evalPolyR_pow, evalPolyR_scale, evalPolyR_pow] at h
  exact h

/-- Exact `f_{X_0(8)}` Belyi identity in `u`:
    `4 (u^4 - u^2 + 1)^3 - 27 u^4 (u^2 - 1)^2 = (2 u^6 - 3 u^4 - 3 u^2 + 2)^2`. -/
theorem fX08_belyi_identity_u (u : R) :
    ofNatR 4 * powR (evalPolyR P_x8_int u) 3 - ofNatR 27 * evalPolyR Q_x8_sq_int u =
    powR (evalPolyR R_x8_int u) 2 := by
  have h := congrArg (fun p => evalPolyR p u) fX08_exact_int_structure.2.2.1
  rw [evalPolyR_sub, evalPolyR_scale, evalPolyR_pow, evalPolyR_scale, evalPolyR_pow] at h
  exact h

/-- **Zero Real / Rational Marks on `t < 1` (`Proposition 2.3(b)`):**
    For every `u ∈ R` with `u ≠ 0, 1, -1`, we have `evalPolyR Q_x8_sq_int u > 0` and
    `4 (u^4 - u^2 + 1)^3 / (27 u^4 (u^2 - 1)^2) ≥ 1`, hence NO real root exists when `t < 1`! -/
theorem fX08_zero_real_marks_lt_one {u t : R}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : u ≠ -1) (ht : t < 1) :
    ofNatR 4 * powR (evalPolyR P_x8_int u) 3 ≠ t * (ofNatR 27 * evalPolyR Q_x8_sq_int u) := by
  have hden_eq : evalPolyR Q_x8_sq_int u = (u * u * (u * u - 1)) * (u * u * (u * u - 1)) := by
    have hp : Q_x8_sq_int = polyPow Q_x8_den_int 2 := by decide
    have h := congrArg (fun p => evalPolyR p u) hp
    rw [evalPolyR_pow] at h
    have hq : evalPolyR Q_x8_den_int u = u * u * (u * u - 1) := by
      simp only [Q_x8_den_int, evalPolyR, ofIntR_zero, ofIntR_neg, ofIntR_one,
                 RealLogField.zero_add, mul_zero', add_zero']
      rw [mul_sub', mul_one', RealLogField.sub_eq_add_neg, RealLogField.left_distrib,
          mul_neg', mul_one', RealLogField.left_distrib, mul_neg', mul_one', RealLogField.add_comm]
      have e : u * (u * (u * u)) = u * u * (u * u) := by ac_rfl
      rw [e]
    rw [h, powR_two, hq]
  have hu2_ne1 : u * u - 1 ≠ 0 := by
    intro h0
    have hfac : (u - 1) * (u + 1) = u * u - 1 := by
      rw [sub_mul', RealLogField.left_distrib, RealLogField.left_distrib, RealLogField.one_mul,
          mul_one', mul_one', RealLogField.sub_eq_add_neg, neg_add']
      have e : (u * u + u) + (-u + -1) = (u * u + -1) + (u + -u) := by ac_rfl
      rw [e, RealLogField.add_neg_cancel, add_zero', ← RealLogField.sub_eq_add_neg]
    rw [← hfac] at h0
    have h1 : u - 1 ≠ 0 := fun hz => hu1 (by
      have := congrArg (· + 1) hz; rwa [sub_add_cancel', RealLogField.zero_add] at this)
    have h2 : u + 1 ≠ 0 := fun hz => hum1 (by
      have := congrArg (· + (-1)) hz
      rwa [RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero', RealLogField.zero_add] at this)
    have h3 := congrArg (fun z => RealLogField.inv (u - 1) * z) h0
    rw [← RealLogField.mul_assoc, inv_mul_cancel' h1, RealLogField.one_mul, mul_zero'] at h3
    exact h2 h3
  have hu2_pos : 0 < u * u := sq_pos_of_ne_zero hu0
  have hqne : u * u * (u * u - 1) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun z => RealLogField.inv (u * u) * z) h0
    rw [← RealLogField.mul_assoc, inv_mul_cancel' (ne_of_gt hu2_pos),
        RealLogField.one_mul, mul_zero'] at h1
    exact hu2_ne1 h1
  have hden_pos : 0 < ofNatR 27 * evalPolyR Q_x8_sq_int u := by
    rw [hden_eq]
    exact RealLogField.mul_pos (ofNatR_pos (by decide)) (sq_pos_of_ne_zero hqne)
  have hge : ofNatR 27 * evalPolyR Q_x8_sq_int u ≤ ofNatR 4 * powR (evalPolyR P_x8_int u) 3 := by
    apply le_of_sub_nonneg
    rw [fX08_belyi_identity_u u, powR_two]
    exact sq_nonneg' _
  have hlt : t * (ofNatR 27 * evalPolyR Q_x8_sq_int u) < ofNatR 27 * evalPolyR Q_x8_sq_int u := by
    have h := mul_lt_mul_of_pos_right' hden_pos ht
    rwa [RealLogField.one_mul] at h
  exact ne_of_gt (lt_of_lt_of_le' hlt hge)

/-- Exact `||G_t||_2^2 = 2256 - 5616 t + 4374 t^2` polynomial check over `[RealLogField R]`. -/
def Gt_L2_sq_poly : List Int := [2256, -5616, 4374]

theorem Gt_L2_sq_coeffs_cert :
    let cb := polyScale 4 (polyPow Pw_x8_int 3)
    let cs := polyScale 27 Qw_x8_int ++ [0, 0]
    (cb.foldl (fun acc x => acc + x * x) 0 = 2256) ∧
    (-2 * (cb.zip cs).foldl (fun acc p => acc + p.1 * p.2) 0 = -5616) ∧
    (cs.foldl (fun acc x => acc + x * x) 0 = 4374) ∧
    -- Exact factorization `(6123/2)*(1+s)^2 - (2256 + 5616 s + 4374 s^2) = (1/2)*(1-s)*(1611 + 2625 s)`:
    polySub (polyScale 6123 (polyPow [1, 1] 2)) (polyScale 2 [2256, 5616, 4374]) =
      polyMul [1, -1] [1611, 2625] ∧
    -- Exact factorization on `t ∈ [0, 1]`: `2256 - (2256 - 5616 t + 4374 t^2) = t * (5616 - 4374 t)`:
    polySub [2256] Gt_L2_sq_poly = polyMul [0, 1] [5616, -4374] := by decide

/-- **Global `L^2`-Norm Bound on `G_t` for ALL `t ∈ [-1, 1]` (`Proposition 2.4(b)`):**
    - On `t ∈ [0, 1]`: `||G_t||_2^2 ≤ 2256 < 6123/2`.
    - On `t = -s ∈ [-1, 0]` (`0 ≤ s ≤ 1`): `||G_{-s}||_2^2 ≤ (6123/2) * (1 + s)^2`. -/
theorem fX08_Gt_L2_sq_le_pos {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    evalPolyR Gt_L2_sq_poly t ≤ ofNatR 2256 := by
  have h := congrArg (fun p => evalPolyR p t) Gt_L2_sq_coeffs_cert.2.2.2.2
  rw [evalPolyR_sub, evalPolyR_mul] at h
  apply le_of_sub_nonneg
  have h2256 : evalPolyR ([2256] : List Int) t = ofNatR 2256 := by
    simp only [evalPolyR, mul_zero', add_zero']; rfl
  rw [← h2256, h]
  have ht_eq : evalPolyR ([0, 1] : List Int) t = t := by
    simp only [evalPolyR, ofIntR_zero, ofIntR_one, RealLogField.zero_add, mul_zero', add_zero', mul_one']
  have hlin : evalPolyR ([5616, -4374] : List Int) t = ofNatR 5616 - ofNatR 4374 * t := by
    simp only [evalPolyR, mul_zero', add_zero']
    rw [ofIntR_neg, mul_neg', RealLogField.sub_eq_add_neg, RealLogField.mul_comm t]; rfl
  rw [ht_eq, hlin]
  have hpos2 : 0 ≤ ofNatR 5616 - ofNatR 4374 * t :=
    sub_nonneg_of_le (RealLogField.le_trans
      (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 4374) ht1)
      (by rw [mul_one']; exact ofNatR_le (by decide : 4374 ≤ 5616)))
  exact RealLogField.mul_nonneg ht0 hpos2

theorem fX08_Gt_L2_sq_le_neg {s : R} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    evalPolyR ([2256, 5616, 4374] : List Int) s ≤
    RealLogField.ofQ (Q.frac 6123 2) * ((1 + s) * (1 + s)) := by
  have h := congrArg (fun p => evalPolyR p s) Gt_L2_sq_coeffs_cert.2.2.2.1
  rw [evalPolyR_sub, evalPolyR_scale, evalPolyR_pow, evalPolyR_scale, evalPolyR_mul] at h
  have h1s : evalPolyR ([1, 1] : List Int) s = 1 + s := by
    simp only [evalPolyR, ofIntR_one, mul_zero', add_zero', mul_one']
  have h1ms : evalPolyR ([1, -1] : List Int) s = 1 - s := by
    simp only [evalPolyR, ofIntR_one, ofIntR_neg, mul_zero', add_zero', mul_neg', mul_one',
               RealLogField.sub_eq_add_neg]
  have hlin : evalPolyR ([1611, 2625] : List Int) s = ofNatR 1611 + ofNatR 2625 * s := by
    simp only [evalPolyR, mul_zero', add_zero']
    rw [RealLogField.mul_comm s]; rfl
  rw [h1s, h1ms, hlin, powR_two] at h
  have hnn : 0 ≤ (1 - s) * (ofNatR 1611 + ofNatR 2625 * s) :=
    RealLogField.mul_nonneg (sub_nonneg_of_le hs1)
      (add_le_add' (ofNatR_nonneg 1611) (RealLogField.mul_nonneg (ofNatR_nonneg 2625) hs0)
        |> fun h' => by rwa [RealLogField.zero_add] at h')
  have hle2 : ofNatR 2 * evalPolyR ([2256, 5616, 4374] : List Int) s ≤
              ofNatR 6123 * ((1 + s) * (1 + s)) := by
    apply le_of_sub_nonneg
    show 0 ≤ ofIntR 6123 * ((1 + s) * (1 + s)) - ofIntR 2 * evalPolyR ([2256, 5616, 4374] : List Int) s
    rw [h]; exact hnn
  have hfrac : RealLogField.ofQ (R := R) (Q.frac 6123 2) = ofNatR 6123 / ofNatR 2 :=
    ofQ_frac_nat_eq_div 6123 2 (by decide)
  rw [hfrac]
  have hdiv := le_div_of_mul_le' (ofNatR_pos (by decide : 2 > 0))
    (by rw [RealLogField.mul_comm] at hle2; exact hle2)
  have heq : ofNatR (R := R) 6123 * ((1 + s) * (1 + s)) / ofNatR 2 =
             ofNatR 6123 / ofNatR 2 * ((1 + s) * (1 + s)) := by
    rw [RealLogField.div_eq_mul_inv, RealLogField.div_eq_mul_inv]; ac_rfl
  rwa [← heq]

/-- Pure-algebraic boundary convexity on `[0, 1]^3`:
    `(1 + a1)(1 + a2)(1 + a3) ≤ 4 (1 + a1 * a2 * a3)` for all `a1, a2, a3 ∈ [0, 1]`. -/
theorem simplex_convexity_cube {a1 a2 a3 : R}
    (h10 : 0 ≤ a1) (h11 : a1 ≤ 1) (h20 : 0 ≤ a2) (h21 : a2 ≤ 1) (h30 : 0 ≤ a3) (h31 : a3 ≤ 1) :
    (1 + a1) * (1 + a2) * (1 + a3) ≤ ofNatR 4 * (1 + a1 * a2 * a3) := by
  have pair_step : ∀ {x y : R}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (1 + x) * (1 + y) ≤ ofNatR 2 * (1 + x * y) := by
    intro x y _ hx1 _ hy1
    have hnn : 0 ≤ (1 - x) * (1 - y) :=
      RealLogField.mul_nonneg (sub_nonneg_of_le hx1) (sub_nonneg_of_le hy1)
    have hdiff : ofNatR (R := R) 2 * (1 + x * y) - (1 + x) * (1 + y) = (1 - x) * (1 - y) := by
      have h2 : ofNatR (R := R) 2 = 1 + 1 := by rw [← ofNatR_one, ← ofNatR_add]
      rw [h2, right_distrib', RealLogField.one_mul, RealLogField.left_distrib, right_distrib',
          right_distrib', RealLogField.one_mul, mul_one', sub_mul', mul_sub', mul_sub',
          RealLogField.one_mul, mul_one', mul_one', RealLogField.sub_eq_add_neg,
          RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg,
          neg_add', neg_add', neg_add', neg_add', neg_neg']
      have e : ((1 + x * y) + (1 + x * y)) + ((-1 + -x) + (-y + -(x * y))) =
               (1 + -1) + (x * y + -(x * y)) + ((1 + -y) + (-x + x * y)) := by ac_rfl
      rw [e, RealLogField.add_neg_cancel, RealLogField.add_neg_cancel, RealLogField.zero_add,
          RealLogField.zero_add]
    apply le_of_sub_nonneg; rw [hdiff]; exact hnn
  have h12 := pair_step h10 h11 h20 h21
  have h12_prod_0 : 0 ≤ a1 * a2 := RealLogField.mul_nonneg h10 h20
  have h12_prod_1 : a1 * a2 ≤ 1 := by
    have := mul_le_mul_nonneg' h10 h20 h11 h21; rwa [mul_one'] at this
  have h3pos : 0 ≤ 1 + a3 := by
    have := add_le_add' (le_of_lt' (RealLogField.zero_lt_one (R := R))) h30
    rwa [RealLogField.zero_add] at this
  have hs1 := mul_le_mul_of_nonneg_right' h3pos h12
  have hs2 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg 2) (pair_step h12_prod_0 h12_prod_1 h30 h31)
  have h4 : ofNatR (R := R) 2 * (ofNatR 2 * (1 + a1 * a2 * a3)) = ofNatR 4 * (1 + a1 * a2 * a3) := by
    rw [← RealLogField.mul_assoc, ← ofNatR_mul]
  rw [RealLogField.mul_assoc (ofNatR 2) (1 + a1 * a2) (1 + a3)] at hs1
  rw [h4] at hs2
  exact RealLogField.le_trans hs1 hs2

end FX08Real

/-- Certified `FIV` enclosure of `R_{X_0(8)}^{[-1,1]} = (1/12) log(16 (R_1 + 8 + 16/R_1))`,
    where `R_1 = sqrt(6123/2)`. -/
def R1_x08_FIV : FIV := (55330823236239, 55330823236240)

theorem R1_x08_sq_cert :
    (R1_x08_FIV.1 * R1_x08_FIV.1) * 2 ≤ 6123 * S12I * S12I ∧
    6123 * S12I * S12I ≤ (R1_x08_FIV.2 * R1_x08_FIV.2) * 2 ∧
    0 < R1_x08_FIV.1 := by decide

def R_x08_FIV : FIV :=
  let arg := fivScale 16 (fivAdd (fivAdd R1_x08_FIV (8 * S12I, 8 * S12I))
                                 (fivScale 16 (fivInvPos R1_x08_FIV)))
  let logArg : FIV := ((fivLogPos arg.1.toNat S12).1, (fivLogPos arg.2.toNat S12).2)
  fivDivNat logArg 12

def R_x08_UB : Q := fivHiQ R_x08_FIV

theorem R_x08_cert :
    R_x08_FIV.2 < 577127000000 ∧ R_x08_UB < Q.frac 5772 10000 := by decide

-- ============================================================================
-- PART 5: COVER 3 — `f_18(U) = X_0(2)(U^6)` (DEGREE 18, BEAL METRIC `L_∞`)
-- ============================================================================

def p18_W_cub : List Int := [-1, 4]                          -- 4 W - 1
def p18_W_lin : List Int := [-1, 1]                          -- W - 1
def p18_W_sq  : List Int := [1, 8]                           -- 8 W + 1
def p18_U_a   : List Int := [-1, 0, 0, 0, 0, 0, 4]           -- 4 U^6 - 1
def p18_U_b   : List Int := [1, 0, 0, 0, 0, 0, 8]            -- 8 U^6 + 1

/-- **Cover 3 (`f_18`) Exact Integer Polynomial Identities, Bad Primes `{2, 3}`,
    Non-Rationality Factorization, and Convexity Factorizations:** 100% pure-kernel `decide`! -/
theorem f18_exact_int_structure :
    polySub (polyPow p18_W_cub 3) [0, 27] = polyMul p18_W_lin (polyPow p18_W_sq 2) ∧
    polyResultant p18_W_cub p18_W_lin = -3 ∧
    polyResultant p18_W_cub p18_W_sq = 12 ∧
    polyResultant p18_W_lin p18_W_sq = 9 ∧
    polyDisc p18_U_a = 47775744 ∧
    polyDisc p18_U_b = -1528823808 ∧
    polyResultant p24_U_a p18_U_b = 531441 ∧
    polySub (polyMul [0, 1] (polyPow [-1, 4] 3)) (polyPow [4, -1] 3) =
      polyMul (polyMul [-1, 1] [1, 1]) [64, -47, 64] ∧
    polyDisc [64, -47, 64] = -14175 ∧
    -- Convexity polynomial identities for global `max ||F_18/M||_2^2 = 6626` (and `6545` for `|Y| ≥ |X|`):
    polySub [6626] [729, -648, 6545] = polyMul [1, -1] [5897, 6545] ∧
    polySub [6545] [729, -810, 6626] = polyMul [1, -1] [5816, 6626] := by decide

/-- Good reduction of `f_18` at every prime `q ≥ 5`. -/
theorem f18_good_reduction_ge5 {q : Nat} (hq : IsPrime q) (hq5 : q ≥ 5) :
    ¬ (q ∣ 3) ∧ ¬ (q ∣ 12) ∧ ¬ (q ∣ 9) ∧ ¬ (q ∣ 47775744) ∧ ¬ (q ∣ 1528823808) ∧ ¬ (q ∣ 531441) := by
  have h1 : (3 : Nat) = 2 ^ 0 * 3 ^ 1 := by decide
  have h12 : (12 : Nat) = 2 ^ 2 * 3 ^ 1 := by decide
  have h2 : (9 : Nat) = 2 ^ 0 * 3 ^ 2 := by decide
  have h3 : (47775744 : Nat) = 2 ^ 16 * 3 ^ 6 := by decide
  have h4 : (1528823808 : Nat) = 2 ^ 21 * 3 ^ 6 := by decide
  have h5 : (531441 : Nat) = 2 ^ 0 * 3 ^ 12 := by decide
  exact ⟨h1 ▸ not_dvd_two_three_pow hq hq5 0 1,
         h12 ▸ not_dvd_two_three_pow hq hq5 2 1,
         h2 ▸ not_dvd_two_three_pow hq hq5 0 2,
         h3 ▸ not_dvd_two_three_pow hq hq5 16 6,
         h4 ▸ not_dvd_two_three_pow hq hq5 21 6,
         h5 ▸ not_dvd_two_three_pow hq hq5 0 12⟩

/-- Exact `f_18` Belyi identity `(4 W - 1)^3 - 27 W = (W - 1)(8 W + 1)^2` over any `[RealLogField R]`. -/
theorem f18_belyi_identity {R : Type} [RealLogField R] (W : R) :
    powR (evalPolyR p18_W_cub W) 3 - ofNatR 27 * W =
    evalPolyR p18_W_lin W * powR (evalPolyR p18_W_sq W) 2 := by
  have h := congrArg (fun p => evalPolyR p W) f18_exact_int_structure.1
  rw [evalPolyR_sub, evalPolyR_pow, evalPolyR_mul, evalPolyR_pow] at h
  have h27 : evalPolyR ([0, 27] : List Int) W = ofNatR 27 * W := by
    simp only [evalPolyR, ofIntR_zero, RealLogField.zero_add, mul_zero', add_zero']
    exact RealLogField.mul_comm _ _
  rwa [h27] at h

/-- **Global Convexity Height Excess for `f_18` (`Proposition 2.4(c)`):**
    For ALL normalized `(x, y, k)` in `[RealLogField R]` with `x - y = k` and
    `-1 ≤ x ≤ 1`, `-1 ≤ y ≤ 1`, `-1 ≤ k ≤ 1`, we have
    `6401 * k^2 + (12 * k - 27 * x)^2 ≤ 6626`! -/
theorem f18_L2_sq_global_le {R : Type} [RealLogField R] {x y k : R}
    (hsub : x - y = k)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy1 : -1 ≤ y) (hy2 : y ≤ 1)
    (hk1 : -1 ≤ k) (hk2 : k ≤ 1) :
    ofNatR 6401 * (k * k) + (ofNatR 12 * k - ofNatR 27 * x) * (ofNatR 12 * k - ofNatR 27 * x) ≤
    ofNatR 6626 := by
  have aux : ∀ {x y k : R}, x - y = k → 0 ≤ k → k ≤ 1 → -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      ofNatR 6401 * (k * k) + (ofNatR 12 * k - ofNatR 27 * x) * (ofNatR 12 * k - ofNatR 27 * x) ≤
      ofNatR 6626 := by
    intro x y k hxy hk0 hk1' _hx1 hx2 hy1 _hy2
    rcases RealLogField.le_total 0 x with hx0 | hxneg
    · -- Subcase `x ≥ 0`: `0 ≤ x ≤ 1`, `0 ≤ k ≤ 1`.
      rcases RealLogField.le_total (ofNatR 27 * x) (ofNatR 12 * k) with hge | hle
      · -- `0 ≤ 12 k - 27 x ≤ 12 k`
        have hd0 : 0 ≤ ofNatR 12 * k - ofNatR 27 * x := sub_nonneg_of_le hge
        have hd1 : ofNatR 12 * k - ofNatR 27 * x ≤ ofNatR 12 * k := by
          have h := RealLogField.add_le_add_left
            (neg_le_neg' (RealLogField.mul_nonneg (ofNatR_nonneg 27) hx0)) (ofNatR 12 * k)
          rwa [neg_zero', add_zero', ← RealLogField.sub_eq_add_neg] at h
        have hsq := mul_le_mul_nonneg' hd0 hd0 hd1 hd1
        have h144 : (ofNatR (R := R) 12 * k) * (ofNatR 12 * k) = ofNatR 144 * (k * k) := by
          have e : (ofNatR (R := R) 12 * k) * (ofNatR 12 * k) =
                   (ofNatR 12 * ofNatR 12) * (k * k) := by ac_rfl
          rw [e, ← ofNatR_mul]
        rw [h144] at hsq
        have hsum := RealLogField.add_le_add_left hsq (ofNatR 6401 * (k * k))
        have h6545 : ofNatR (R := R) 6401 * (k * k) + ofNatR 144 * (k * k) = ofNatR 6545 * (k * k) := by
          rw [← right_distrib', ← ofNatR_add]
        rw [h6545] at hsum
        have hk2le : k * k ≤ 1 := by
          have := mul_le_mul_nonneg' hk0 hk0 hk1' hk1'; rwa [mul_one'] at this
        exact RealLogField.le_trans hsum
          (RealLogField.le_trans
            (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 6545) hk2le)
            (by rw [mul_one']; exact ofNatR_le (by decide : 6545 ≤ 6626)))
      · -- `0 ≤ 27 x - 12 k ≤ 27 - 12 k`
        have hd0 : 0 ≤ ofNatR 27 * x - ofNatR 12 * k := sub_nonneg_of_le hle
        have hd1 : ofNatR 27 * x - ofNatR 12 * k ≤ ofNatR 27 - ofNatR 12 * k :=
          sub_le_sub' (by have := mul_le_mul_of_nonneg_left' (ofNatR_nonneg 27) hx2; rwa [mul_one'] at this)
            (RealLogField.le_refl _)
        have hsq := mul_le_mul_nonneg' hd0 hd0 hd1 hd1
        have hflip : (ofNatR 12 * k - ofNatR 27 * x) * (ofNatR 12 * k - ofNatR 27 * x) =
                     (ofNatR 27 * x - ofNatR 12 * k) * (ofNatR 27 * x - ofNatR 12 * k) := by
          rw [← neg_sub' (ofNatR 27 * x) (ofNatR 12 * k), neg_mul_neg']
        rw [hflip]
        have hstep := RealLogField.add_le_add_left hsq (ofNatR 6401 * (k * k))
        have hpoly : ofNatR 6401 * (k * k) + (ofNatR 27 - ofNatR 12 * k) * (ofNatR 27 - ofNatR 12 * k) =
                     evalPolyR ([729, -648, 6545] : List Int) k := by
          have hp : polyAdd [0, 0, 6401] (polyPow [27, -12] 2) = [729, -648, 6545] := by decide
          have he := congrArg (fun p => evalPolyR p k) hp
          rw [evalPolyR_add, evalPolyR_pow, powR_two] at he
          have e1 : evalPolyR ([0, 0, 6401] : List Int) k = ofNatR 6401 * (k * k) := by
            simp only [evalPolyR, ofIntR_zero, RealLogField.zero_add, mul_zero', add_zero']
            show k * (k * ofNatR 6401) = ofNatR 6401 * (k * k); ac_rfl
          have e2 : evalPolyR ([27, -12] : List Int) k = ofNatR 27 - ofNatR 12 * k := by
            simp only [evalPolyR, mul_zero', add_zero']
            rw [ofIntR_neg, mul_neg', RealLogField.sub_eq_add_neg, RealLogField.mul_comm k]; rfl
          rwa [e1, e2] at he
        rw [hpoly] at hstep
        have hbound : evalPolyR ([729, -648, 6545] : List Int) k ≤ ofNatR 6626 := by
          have hf := congrArg (fun p => evalPolyR p k) f18_exact_int_structure.2.2.2.2.2.2.2.2.2.1
          rw [evalPolyR_sub, evalPolyR_mul] at hf
          have h6626 : evalPolyR ([6626] : List Int) k = ofNatR 6626 := by
            simp only [evalPolyR, mul_zero', add_zero']; rfl
          have h1mk : evalPolyR ([1, -1] : List Int) k = 1 - k := by
            simp only [evalPolyR, ofIntR_one, ofIntR_neg, mul_zero', add_zero', mul_neg', mul_one',
                       RealLogField.sub_eq_add_neg]
          have hlin : evalPolyR ([5897, 6545] : List Int) k = ofNatR 5897 + ofNatR 6545 * k := by
            simp only [evalPolyR, mul_zero', add_zero']
            rw [RealLogField.mul_comm k]; rfl
          apply le_of_sub_nonneg
          rw [← h6626, hf, h1mk, hlin]
          exact RealLogField.mul_nonneg (sub_nonneg_of_le hk1')
            (add_le_add' (ofNatR_nonneg 5897) (RealLogField.mul_nonneg (ofNatR_nonneg 6545) hk0)
              |> fun h' => by rwa [RealLogField.zero_add] at h')
        exact RealLogField.le_trans hstep hbound
    · -- Subcase `x ≤ 0`: put `u = -x ≥ 0`, then `u + k = -y ≤ 1`, so `0 ≤ 12 k + 27 u ≤ 27 - 15 k`.
      let u := -x
      have hu0 : 0 ≤ u := by have h := neg_le_neg' hxneg; rwa [neg_zero'] at h
      have huk : u ≤ 1 - k := by
        have h1 : k + u = -y := by
          have e : -y = k + -x := by
            rw [← hxy, RealLogField.sub_eq_add_neg, RealLogField.add_comm x (-y),
                RealLogField.add_assoc, RealLogField.add_neg_cancel, add_zero']
          exact e.symm
        have hle1 : u + k ≤ 1 := by
          rw [RealLogField.add_comm, h1]
          have h := neg_le_neg' hy1; rwa [neg_neg'] at h
        exact le_sub_of_add_le' hle1
      have hlin_eq : ofNatR 12 * k - ofNatR 27 * x = ofNatR 12 * k + ofNatR 27 * u := by
        have hx_eq : x = -u := (neg_neg' x).symm
        rw [hx_eq, mul_neg', RealLogField.sub_eq_add_neg, neg_neg']
      have hlin0 : 0 ≤ ofNatR 12 * k + ofNatR 27 * u := by
        have h := add_le_add' (RealLogField.mul_nonneg (ofNatR_nonneg 12) hk0)
                              (RealLogField.mul_nonneg (ofNatR_nonneg 27) hu0)
        rwa [RealLogField.zero_add] at h
      have hlin1 : ofNatR 12 * k + ofNatR 27 * u ≤ ofNatR 27 - ofNatR 15 * k := by
        have h1 := RealLogField.add_le_add_left
          (mul_le_mul_of_nonneg_left' (ofNatR_nonneg 27) huk) (ofNatR 12 * k)
        have e : ofNatR (R := R) 12 * k + ofNatR 27 * (1 - k) = ofNatR 27 - ofNatR 15 * k := by
          rw [mul_sub', mul_one', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg]
          have h15 : ofNatR (R := R) 12 * k + -(ofNatR 27 * k) = -(ofNatR 15 * k) := by
            have h27 : ofNatR (R := R) 27 = ofNatR 12 + ofNatR 15 := by rw [← ofNatR_add]
            rw [h27, right_distrib', neg_add']
            have e2 : ofNatR 12 * k + (-(ofNatR 12 * k) + -(ofNatR 15 * k)) =
                      (ofNatR 12 * k + -(ofNatR 12 * k)) + -(ofNatR 15 * k) := by ac_rfl
            rw [e2, RealLogField.add_neg_cancel, RealLogField.zero_add]
          have e3 : ofNatR 12 * k + (ofNatR 27 + -(ofNatR 27 * k)) =
                    ofNatR 27 + (ofNatR 12 * k + -(ofNatR 27 * k)) := by ac_rfl
          rw [e3, h15]
        rwa [e] at h1
      rw [hlin_eq]
      have hstep := RealLogField.add_le_add_left
        (mul_le_mul_nonneg' hlin0 hlin0 hlin1 hlin1) (ofNatR 6401 * (k * k))
      have hpoly : ofNatR 6401 * (k * k) + (ofNatR 27 - ofNatR 15 * k) * (ofNatR 27 - ofNatR 15 * k) =
                   evalPolyR ([729, -810, 6626] : List Int) k := by
        have hp : polyAdd [0, 0, 6401] (polyPow [27, -15] 2) = [729, -810, 6626] := by decide
        have he := congrArg (fun p => evalPolyR p k) hp
        rw [evalPolyR_add, evalPolyR_pow, powR_two] at he
        have e1 : evalPolyR ([0, 0, 6401] : List Int) k = ofNatR 6401 * (k * k) := by
          simp only [evalPolyR, ofIntR_zero, RealLogField.zero_add, mul_zero', add_zero']
          show k * (k * ofNatR 6401) = ofNatR 6401 * (k * k); ac_rfl
        have e2 : evalPolyR ([27, -15] : List Int) k = ofNatR 27 - ofNatR 15 * k := by
          simp only [evalPolyR, mul_zero', add_zero']
          rw [ofIntR_neg, mul_neg', RealLogField.sub_eq_add_neg, RealLogField.mul_comm k]; rfl
        rwa [e1, e2] at he
      rw [hpoly] at hstep
      have hbound : evalPolyR ([729, -810, 6626] : List Int) k ≤ ofNatR 6545 := by
        have hf := congrArg (fun p => evalPolyR p k) f18_exact_int_structure.2.2.2.2.2.2.2.2.2.2
        rw [evalPolyR_sub, evalPolyR_mul] at hf
        have h6545 : evalPolyR ([6545] : List Int) k = ofNatR 6545 := by
          simp only [evalPolyR, mul_zero', add_zero']; rfl
        have h1mk : evalPolyR ([1, -1] : List Int) k = 1 - k := by
          simp only [evalPolyR, ofIntR_one, ofIntR_neg, mul_zero', add_zero', mul_neg', mul_one',
                     RealLogField.sub_eq_add_neg]
        have hlin : evalPolyR ([5816, 6626] : List Int) k = ofNatR 5816 + ofNatR 6626 * k := by
          simp only [evalPolyR, mul_zero', add_zero']
          rw [RealLogField.mul_comm k]; rfl
        apply le_of_sub_nonneg
        rw [← h6545, hf, h1mk, hlin]
        exact RealLogField.mul_nonneg (sub_nonneg_of_le hk1')
          (add_le_add' (ofNatR_nonneg 5816) (RealLogField.mul_nonneg (ofNatR_nonneg 6626) hk0)
            |> fun h' => by rwa [RealLogField.zero_add] at h')
      exact RealLogField.le_trans hstep
        (RealLogField.le_trans hbound (ofNatR_le (by decide : 6545 ≤ 6626)))
  rcases RealLogField.le_total 0 k with hk0 | hkneg
  · exact aux hsub hk0 hk2 hx1 hx2 hy1 hy2
  · have hk0' : 0 ≤ -k := by have h := neg_le_neg' hkneg; rwa [neg_zero'] at h
    have hsub' : (-x) - (-y) = -k := by
      rw [← hsub, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add', neg_neg']
    have h1 := aux hsub' hk0'
      (by have h := neg_le_neg' hk1; rwa [neg_neg'] at h)
      (neg_le_neg' hx2) (by have h := neg_le_neg' hx1; rwa [neg_neg'] at h)
      (neg_le_neg' hy2) (by have h := neg_le_neg' hy1; rwa [neg_neg'] at h)
    have hneg_sq : (ofNatR 12 * (-k) - ofNatR 27 * (-x)) * (ofNatR 12 * (-k) - ofNatR 27 * (-x)) =
                   (ofNatR 12 * k - ofNatR 27 * x) * (ofNatR 12 * k - ofNatR 27 * x) := by
      have e : ofNatR 12 * (-k) - ofNatR 27 * (-x) = -(ofNatR 12 * k - ofNatR 27 * x) := by
        rw [mul_neg', mul_neg', RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add']
      rw [e, neg_mul_neg']
    rwa [neg_mul_neg' k k, hneg_sq] at h1

/-- Certified `FIV` enclosure of `R_{f_18, glob}` (`6626`) and restricted `R_{f_18, |Y|≥|X|}` (`6545`). -/
def R_f18_glob_FIV : FIV :=
  let num := fivAdd (fivScale 3 L5_FIV) (fivScale (Q.frac 1 2) (fivLogNat 6626))
  fivAdd (fivDivNat num 18) (fivScale (Q.frac 1 4) L3_FIV)

def R_f18_YgeX_FIV : FIV :=
  let num := fivAdd (fivScale 3 L5_FIV) (fivScale (Q.frac 1 2) (fivLogNat 6545))
  fivAdd (fivDivNat num 18) (fivScale (Q.frac 1 4) L3_FIV)

def R_f18_glob_UB : Q := fivHiQ R_f18_glob_FIV
def R_f18_YgeX_UB : Q := fivHiQ R_f18_YgeX_FIV

theorem R_f18_cert :
    R_f18_glob_FIV.2 < 787303000000 ∧ R_f18_glob_UB < Q.frac 787304 1000000 ∧
    R_f18_YgeX_FIV.2 < 786961000000 ∧ R_f18_YgeX_UB < Q.frac 7870 10000 := by decide

end ArithDynamicsATG
