/-
  WallSunSunATG/Counting.lean
  100% pure-Lean, ZERO-axiom formalization of:
  1. Finite list sums/products, double-sum swapping, nodup cardinality bounds, arithmetic
     progression counts (`#{1 ≤ n ≤ N : d ∣ n} = N / d`, odd multiples `= (N/s + 1)/2`),
     and finite geometric sum `∑_{s=2}^N 2^{-s} ≤ 1/2`.
  2. Computable prime-counting functions `nonLucasWieferichCount` (`W_{P,Q}(X; m)`),
     `nonWallSunSunCount` (`W_Fib(X)`), and `nonWieferichAPCount` (`M_a(X; k, 1)`).
  3. Primitive-part sieves (`lucas_primitive_sieve_log`, `base_a_primitive_sieve_log`).
  4. Genuine formal proof of **Lemma 3.2** (`lucas_counting_upper_bound`, covering ALL 3 cases:
     `m_p ≥ 2` including `p = 3` via `φ^{-4} < log φ`, `m_p = 1 ∧ s ≤ N - 1`, and `m_p = 1 ∧ s = N`
     with at-most-one-prime excess `α^{-4kN}`) and the **Theorem 3A counting lemma**
     (`base_a_counting_upper_bound`, covering `p ≤ a^{ks}` and injective excess `p = a^{ks} + 1`).
-/
import WallSunSunATG.RankAndLTE
import WallSunSunATG.IntervalCerts

namespace WallSunSunATG

open RealLogField
open IntervalCerts

-- ============================================================================
-- PART 1: FINITE LIST SUMS, DEDUP, CARDINALITY, AND ARITHMETIC COUNTS
-- ============================================================================

/-- List `[1, 2, ..., N]`. -/
def range1 (N : Nat) : List Nat := (List.range N).map (· + 1)

theorem range1_zero : range1 0 = [] := rfl

theorem range1_succ (N : Nat) : range1 (N + 1) = range1 N ++ [N + 1] := by
  unfold range1
  rw [List.range_succ, List.map_append]; rfl

theorem mem_range1_iff {N n : Nat} : n ∈ range1 N ↔ 1 ≤ n ∧ n ≤ N := by
  unfold range1
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; omega
  · intro ⟨h1, h2⟩
    refine ⟨n - 1, ?_, by omega⟩
    rw [List.mem_range]; omega

theorem range1_length (N : Nat) : (range1 N).length = N := by
  unfold range1; simp

theorem range1_nodup : ∀ N : Nat, (range1 N).Nodup
  | 0 => List.nodup_nil
  | N + 1 => by
    rw [range1_succ, List.nodup_append]
    refine ⟨range1_nodup N, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb heq
    rw [List.mem_singleton] at hb
    rw [mem_range1_iff] at ha
    omega

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact nodup_filter p hxs
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hx (List.mem_filter.mp hm).1, nodup_filter p hxs⟩

/-- Constructive deduplication on `List Nat`. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedupNat xs else x :: dedupNat xs

theorem mem_dedupNat_iff {x : Nat} : ∀ {L : List Nat}, x ∈ dedupNat L ↔ x ∈ L
  | [] => Iff.rfl
  | y :: ys => by
    unfold dedupNat
    by_cases h : y ∈ ys
    · simp only [h, ↓reduceIte, mem_dedupNat_iff, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun heq => heq ▸ h) id⟩
    · simp only [h, ↓reduceIte, List.mem_cons, mem_dedupNat_iff]

theorem dedupNat_nodup : ∀ L : List Nat, (dedupNat L).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    unfold dedupNat
    by_cases h : y ∈ ys
    · simp only [h, ↓reduceIte]; exact dedupNat_nodup ys
    · simp only [h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨by rw [mem_dedupNat_iff]; exact h, dedupNat_nodup ys⟩

/-- Remove the first occurrence of `x` from `L : List Nat`. -/
def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseNat x ys

theorem mem_eraseNat_of_ne {x z : Nat} {L : List Nat} (hne : z ≠ x) (hmem : z ∈ L) :
    z ∈ eraseNat x L := by
  induction L with
  | nil => cases hmem
  | cons y ys ih =>
    unfold eraseNat
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [hne, ↓reduceIte]; exact List.Mem.head _
    · by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte]; exact htail
      · simp only [hyx, ↓reduceIte, List.mem_cons]; exact Or.inr (ih htail)

theorem length_eraseNat_of_mem {x : Nat} : ∀ {L : List Nat}, x ∈ L → (eraseNat x L).length + 1 = L.length
  | [], h => by cases h
  | y :: ys, h => by
    unfold eraseNat
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte, List.length_cons]
    · simp only [hyx, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with heq | htail
      · exact absurd heq.symm hyx
      · have ih := length_eraseNat_of_mem htail; omega

/-- **Pigeonhole Cardinality Lemma:** if `A` is `Nodup` and `A ⊆ B`, then `A.length ≤ B.length`. -/
theorem nodup_length_le_of_subset : ∀ {A B : List Nat}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, B, hnod, hsub => by
    have ⟨hx_not, hxs_nod⟩ := List.nodup_cons.mp hnod
    have hxB : x ∈ B := hsub x (List.Mem.head _)
    have hsub' : ∀ z ∈ xs, z ∈ eraseNat x B := fun z hz =>
      mem_eraseNat_of_ne (fun heq => hx_not (heq ▸ hz)) (hsub z (List.Mem.tail _ hz))
    have ih := nodup_length_le_of_subset hxs_nod hsub'
    have hlen := length_eraseNat_of_mem hxB
    simp only [List.length_cons]; omega

/-- Count of multiples of `d ≥ 1` in `[1, N]` equals `N / d`. -/
theorem count_dvd_range1 {d : Nat} (hd : d ≥ 1) : ∀ N : Nat,
    ((range1 N).filter (fun n => decide (d ∣ n))).length = N / d
  | 0 => by simp [range1]
  | N + 1 => by
    rw [range1_succ, List.filter_append, List.length_append, count_dvd_range1 hd N]
    simp only [List.filter_cons, List.filter_nil]
    by_cases hdiv : d ∣ (N + 1)
    · have hdec : decide (d ∣ N + 1) = true := decide_eq_true hdiv
      simp only [hdec, ↓reduceIte, List.length_singleton]
      rcases hdiv with ⟨q, hq⟩
      have hq_pos : q ≥ 1 := by
        by_cases h : q ≥ 1
        · exact h
        · exfalso
          have h0 : q = 0 := by omega
          rw [h0, Nat.mul_zero] at hq
          omega
      have h1 : (N + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      have h2 : N / d = q - 1 := by
        have hlt : N < d * q := by omega
        have hge : d * (q - 1) ≤ N := by
          have : d * (q - 1) + d = d * q := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d (by omega))]
          omega
        have hlo : q - 1 ≤ N / d := by
          have := Nat.div_le_div_right (c := d) hge
          rwa [Nat.mul_div_cancel_left (q - 1) (by omega)] at this
        have hhi : N / d < q := Nat.div_lt_of_lt_mul hlt
        omega
      rw [h1, h2]; omega
    · have hdec : decide (d ∣ N + 1) = false := decide_eq_false hdiv
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      have hmod_pos : (N + 1) % d > 0 := by
        by_cases h0 : (N + 1) % d = 0
        · exact absurd (Nat.dvd_of_mod_eq_zero h0) hdiv
        · omega
      have hdiv_eq : N / d = (N + 1) / d := by
        have h1 := Nat.div_add_mod (N + 1) d
        have hle1 : d * ((N + 1) / d) ≤ N := by omega
        have hlt1 : N < d * ((N + 1) / d + 1) := by
          have : d * ((N + 1) / d + 1) = d * ((N + 1) / d) + d := Nat.mul_succ _ _
          have : (N + 1) % d < d := Nat.mod_lt _ (by omega)
          omega
        have ha : (N + 1) / d ≤ N / d := by
          have := Nat.div_le_div_right (c := d) hle1
          rwa [Nat.mul_div_cancel_left _ (by omega)] at this
        have hb : N / d < (N + 1) / d + 1 := Nat.div_lt_of_lt_mul hlt1
        omega
      exact hdiv_eq

/-- Exact count of odd multiples of `s ≥ 1` in `[1, N]` equals `(N / s + 1) / 2`! -/
theorem count_odd_mult_range1 {s : Nat} (hs : s ≥ 1) : ∀ N : Nat,
    ((range1 N).filter (fun n => decide (s ∣ n ∧ (n / s) % 2 = 1))).length = (N / s + 1) / 2
  | 0 => by simp [range1]
  | N + 1 => by
    rw [range1_succ, List.filter_append, List.length_append, count_odd_mult_range1 hs N]
    simp only [List.filter_cons, List.filter_nil]
    by_cases hdiv : s ∣ (N + 1)
    · rcases hdiv with ⟨q, hq⟩
      have hq_pos : q ≥ 1 := by
        by_cases h : q ≥ 1
        · exact h
        · exfalso
          have h0 : q = 0 := by omega
          rw [h0, Nat.mul_zero] at hq
          omega
      have h1 : (N + 1) / s = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      have h2 : N / s = q - 1 := by
        have hlt : N < s * q := by omega
        have hge : s * (q - 1) ≤ N := by
          have : s * (q - 1) + s = s * q := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right s (by omega))]
          omega
        have hlo : q - 1 ≤ N / s := by
          have := Nat.div_le_div_right (c := s) hge
          rwa [Nat.mul_div_cancel_left (q - 1) (by omega)] at this
        have hhi : N / s < q := Nat.div_lt_of_lt_mul hlt
        omega
      by_cases hqodd : q % 2 = 1
      · have hdec : decide (s ∣ N + 1 ∧ (N + 1) / s % 2 = 1) = true :=
          decide_eq_true ⟨⟨q, hq⟩, by rw [h1]; exact hqodd⟩
        rw [hdec]; simp only [↓reduceIte, List.length_singleton, h1, h2]; omega
      · have hdec : decide (s ∣ N + 1 ∧ (N + 1) / s % 2 = 1) = false :=
          decide_eq_false (fun h => hqodd (by rw [← h1]; exact h.2))
        rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero, h1, h2]; omega
    · have hdec : decide (s ∣ N + 1 ∧ (N + 1) / s % 2 = 1) = false :=
        decide_eq_false (fun h => hdiv h.1)
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      have hmod_pos : (N + 1) % s > 0 := by
        by_cases h0 : (N + 1) % s = 0
        · exact absurd (Nat.dvd_of_mod_eq_zero h0) hdiv
        · omega
      have hdiv_eq : N / s = (N + 1) / s := by
        have h1 := Nat.div_add_mod (N + 1) s
        have hle1 : s * ((N + 1) / s) ≤ N := by omega
        have hlt1 : N < s * ((N + 1) / s + 1) := by
          have : s * ((N + 1) / s + 1) = s * ((N + 1) / s) + s := Nat.mul_succ _ _
          have : (N + 1) % s < s := Nat.mod_lt _ (by omega)
          omega
        have ha : (N + 1) / s ≤ N / s := by
          have := Nat.div_le_div_right (c := s) hle1
          rwa [Nat.mul_div_cancel_left _ (by omega)] at this
        have hb : N / s < (N + 1) / s + 1 := Nat.div_lt_of_lt_mul hlt1
        omega
      rw [hdiv_eq]

/-- Corollary: if `m` is the count of odd multiples of `s ≥ 1` in `[1, N]` and `m ≥ 1`,
    then `(2 * m - 1) * s ≤ N`! -/
theorem odd_mult_count_bound {s N : Nat} (hs : s ≥ 1)
    (hm : ((range1 N).filter (fun n => decide (s ∣ n ∧ (n / s) % 2 = 1))).length ≥ 1) :
    (2 * ((range1 N).filter (fun n => decide (s ∣ n ∧ (n / s) % 2 = 1))).length - 1) * s ≤ N := by
  rw [count_odd_mult_range1 hs N] at hm ⊢
  have h1 : 2 * ((N / s + 1) / 2) - 1 ≤ N / s := by omega
  have h2 : (2 * ((N / s + 1) / 2) - 1) * s ≤ (N / s) * s := Nat.mul_le_mul_right s h1
  have h3 : (N / s) * s ≤ N := by
    have := Nat.div_add_mod N s; rw [Nat.mul_comm] at this; omega
  exact Nat.le_trans h2 h3

-- ============================================================================
-- PART 2: REAL-VALUED LIST SUMS & DOUBLE-SUM SWAPPING OVER `[RealLogField R]`
-- ============================================================================

section ListSums

variable {R : Type} [RealLogField R]

def listSumR : List R → R
  | [] => 0
  | x :: xs => x + listSumR xs

def sumMapR {α : Type} (L : List α) (f : α → R) : R :=
  listSumR (L.map f)

theorem sumMapR_nil {α : Type} (f : α → R) : sumMapR [] f = 0 := rfl

theorem sumMapR_cons {α : Type} (x : α) (xs : List α) (f : α → R) :
    sumMapR (x :: xs) f = f x + sumMapR xs f := rfl

theorem sumMapR_append {α : Type} (A B : List α) (f : α → R) :
    sumMapR (A ++ B) f = sumMapR A f + sumMapR B f := by
  induction A with
  | nil => simp [sumMapR, listSumR, RealLogField.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, sumMapR_cons, ih, RealLogField.add_assoc]

theorem sumMapR_le {α : Type} {L : List α} {f g : α → R} (h : ∀ x ∈ L, f x ≤ g x) :
    sumMapR L f ≤ sumMapR L g := by
  induction L with
  | nil => exact RealLogField.le_refl 0
  | cons x xs ih =>
    rw [sumMapR_cons, sumMapR_cons]
    exact add_le_add' (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem sumMapR_lt {α : Type} {L : List α} {f g : α → R} (hne : L ≠ [])
    (h : ∀ x ∈ L, f x < g x) : sumMapR L f < sumMapR L g := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    rw [sumMapR_cons, sumMapR_cons]
    cases xs with
    | nil =>
      rw [sumMapR_nil, sumMapR_nil, add_zero', add_zero']
      exact h x (List.Mem.head _)
    | cons y ys =>
      exact add_lt_add' (h x (List.Mem.head _))
        (ih (by simp) (fun z hz => h z (List.Mem.tail _ hz)))

theorem sumMapR_add {α : Type} (L : List α) (f g : α → R) :
    sumMapR L (fun x => f x + g x) = sumMapR L f + sumMapR L g := by
  induction L with
  | nil => simp [sumMapR, listSumR, RealLogField.zero_add]
  | cons x xs ih =>
    rw [sumMapR_cons, sumMapR_cons, sumMapR_cons, ih]; ac_rfl

theorem sumMapR_sub {α : Type} (L : List α) (f g : α → R) :
    sumMapR L (fun x => f x - g x) = sumMapR L f - sumMapR L g := by
  induction L with
  | nil =>
    show (0 : R) = 0 - 0
    rw [sub_self']
  | cons x xs ih =>
    rw [sumMapR_cons, sumMapR_cons, sumMapR_cons, ih,
        RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, RealLogField.sub_eq_add_neg, neg_add']
    ac_rfl

theorem sumMapR_const {α : Type} (L : List α) (c : R) :
    sumMapR L (fun _ => c) = ofNatR L.length * c := by
  induction L with
  | nil => simp [sumMapR, listSumR, ofNatR_zero, zero_mul']
  | cons x xs ih =>
    rw [sumMapR_cons, ih, List.length_cons, ofNatR_add, ofNatR_one, right_distrib',
        RealLogField.one_mul, RealLogField.add_comm]

theorem sumMapR_mul_left {α : Type} (L : List α) (c : R) (f : α → R) :
    sumMapR L (fun x => c * f x) = c * sumMapR L f := by
  induction L with
  | nil => simp [sumMapR, listSumR, mul_zero']
  | cons x xs ih =>
    rw [sumMapR_cons, sumMapR_cons, ih, RealLogField.left_distrib]

theorem sumMapR_mul_right {α : Type} (L : List α) (f : α → R) (c : R) :
    sumMapR L (fun x => f x * c) = sumMapR L f * c := by
  induction L with
  | nil => simp [sumMapR, listSumR, zero_mul']
  | cons x xs ih =>
    rw [sumMapR_cons, sumMapR_cons, ih, right_distrib']

theorem sumMapR_nonneg {α : Type} {L : List α} {f : α → R} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ sumMapR L f := by
  have := sumMapR_le (f := fun _ => (0 : R)) (g := f) h
  rwa [sumMapR_const, mul_zero'] at this

theorem sumMapR_filter_le {α : Type} (L : List α) (p : α → Bool) {f : α → R}
    (hnn : ∀ x ∈ L, 0 ≤ f x) :
    sumMapR (L.filter p) f ≤ sumMapR L f := by
  induction L with
  | nil => exact RealLogField.le_refl 0
  | cons x xs ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun y hy => hnn y (List.Mem.tail _ hy))
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, sumMapR_cons]
      have h0 := add_le_add' (hnn x (List.Mem.head _)) ih'
      rwa [RealLogField.zero_add] at h0
    · simp only [↓reduceIte, sumMapR_cons]
      exact RealLogField.add_le_add_left ih' (f x)

theorem sumMapR_filter_const {α : Type} (L : List α) (p : α → Bool) (c : R) :
    sumMapR L (fun x => if p x then c else 0) = ofNatR (L.filter p).length * c := by
  induction L with
  | nil => simp [sumMapR, listSumR, ofNatR_zero, zero_mul']
  | cons x xs ih =>
    rw [sumMapR_cons, ih, List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, RealLogField.zero_add]
    · simp only [↓reduceIte, List.length_cons, ofNatR_add, ofNatR_one, right_distrib',
                 RealLogField.one_mul, RealLogField.add_comm]

theorem sumMapR_range1_id : ∀ N : Nat,
    ofNatR (R := R) 2 * sumMapR (range1 N) (fun n => ofNatR n) = ofNatR N * ofNatR (N + 1)
  | 0 => by simp [range1, sumMapR, listSumR, ofNatR_zero, mul_zero', zero_mul']
  | N + 1 => by
    rw [range1_succ, sumMapR_append, RealLogField.left_distrib, sumMapR_range1_id N]
    show ofNatR N * ofNatR (N + 1) + ofNatR 2 * (ofNatR (N + 1) + 0) = ofNatR (N + 1) * ofNatR (N + 1 + 1)
    rw [add_zero', RealLogField.mul_comm (ofNatR N), RealLogField.mul_comm (ofNatR 2),
        ← RealLogField.left_distrib, ← ofNatR_add]

theorem log_listProd : ∀ {L : List Nat}, (∀ x ∈ L, x > 0) →
    RealLogField.log (ofNatR (R := R) (listProd L)) = sumMapR L (fun x => RealLogField.log (ofNatR x))
  | [], _ => by
    show RealLogField.log (ofNatR 1) = 0
    rw [ofNatR_one, RealLogField.log_one]
  | x :: xs, h => by
    unfold listProd
    rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos (h x (List.Mem.head _)))
          (ofNatR_pos (listProd_pos (fun y hy => h y (List.Mem.tail _ hy)))),
        log_listProd (fun y hy => h y (List.Mem.tail _ hy)), sumMapR_cons]

theorem sumMapR_eq_of_nodup_perm : ∀ {A B : List Nat} (f : Nat → R),
    A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) → sumMapR A f = sumMapR B f
  | [], B, f, _, _, hiff => by
    cases B with
    | nil => rfl
    | cons y ys => exact absurd ((hiff y).mpr (List.Mem.head _)) (List.not_mem_nil)
  | x :: xs, B, f, hA, hB, hiff => by
    have ⟨hx_not, hxs_nod⟩ := List.nodup_cons.mp hA
    have hxB : x ∈ B := (hiff x).mp (List.Mem.head _)
    have herase_nod : ∀ {L : List Nat} (z : Nat), L.Nodup → (eraseNat z L).Nodup := by
      intro L z hL
      induction L with
      | nil => exact List.nodup_nil
      | cons y ys ih =>
        have ⟨hy_not, hys_nod⟩ := List.nodup_cons.mp hL
        unfold eraseNat
        by_cases hyz : y = z
        · simp only [hyz, ↓reduceIte]; exact hys_nod
        · simp only [hyz, ↓reduceIte, List.nodup_cons]
          refine ⟨fun hm => hy_not ?_, ih hys_nod⟩
          have hsub : ∀ {M : List Nat} {a b : Nat}, a ∈ eraseNat b M → a ∈ M := by
            intro M a b
            induction M with
            | nil => intro h; cases h
            | cons c cs ihc =>
              unfold eraseNat; by_cases hcb : c = b
              · simp only [hcb, ↓reduceIte]; exact List.Mem.tail _
              · simp only [hcb, ↓reduceIte, List.mem_cons]
                intro h; rcases h with rfl | ht; exact Or.inl rfl; exact Or.inr (ihc ht)
          exact hsub hm
    have herase_sum : ∀ {L : List Nat} (z : Nat), z ∈ L →
        sumMapR L f = f z + sumMapR (eraseNat z L) f := by
      intro L z hz
      induction L with
      | nil => cases hz
      | cons y ys ih =>
        unfold eraseNat
        by_cases hyz : y = z
        · simp only [hyz, ↓reduceIte, sumMapR_cons]
        · simp only [hyz, ↓reduceIte, sumMapR_cons]
          rcases List.mem_cons.mp hz with heq | ht
          · exact absurd heq.symm hyz
          · rw [ih ht]; ac_rfl
    have hiff' : ∀ z, z ∈ xs ↔ z ∈ eraseNat x B := by
      intro z
      constructor
      · intro hzs
        have hne : z ≠ x := fun heq => hx_not (heq ▸ hzs)
        exact mem_eraseNat_of_ne hne ((hiff z).mp (List.Mem.tail _ hzs))
      · intro hze
        have hsub : ∀ {M : List Nat} {a b : Nat}, M.Nodup → a ∈ eraseNat b M → a ∈ M ∧ a ≠ b := by
          intro M a b hM ha
          induction M with
          | nil => cases ha
          | cons c cs ihc =>
            have ⟨hc_not, hcs_nod⟩ := List.nodup_cons.mp hM
            unfold eraseNat at ha
            by_cases hcb : c = b
            · simp only [hcb, ↓reduceIte] at ha
              exact ⟨List.Mem.tail _ ha, fun heq => hc_not (hcb ▸ heq ▸ ha)⟩
            · simp only [hcb, ↓reduceIte, List.mem_cons] at ha
              rcases ha with rfl | ht
              · exact ⟨List.Mem.head _, hcb⟩
              · have ⟨hm, hne⟩ := ihc hcs_nod ht
                exact ⟨List.Mem.tail _ hm, hne⟩
        have ⟨hzB, hne⟩ := hsub hB hze
        rcases List.mem_cons.mp ((hiff z).mpr hzB) with rfl | ht
        · exact absurd rfl hne
        · exact ht
    rw [sumMapR_cons, herase_sum x hxB, sumMapR_eq_of_nodup_perm f hxs_nod (herase_nod x hB) hiff']

/-- **Double-Sum Swap:** swapping sums over `A` and `B` with a boolean incidence `pred : Nat → Nat → Bool`. -/
theorem sumMapR_double_swap (A B : List Nat) (pred : Nat → Nat → Bool) (w : Nat → R) :
    sumMapR A (fun n => sumMapR (B.filter (fun p => pred n p)) w) =
    sumMapR B (fun p => ofNatR ((A.filter (fun n => pred n p)).length) * w p) := by
  induction A with
  | nil =>
    simp only [sumMapR_nil, List.filter_nil, List.length_nil, ofNatR_zero, zero_mul', sumMapR_const, mul_zero']
  | cons n ns ih =>
    rw [sumMapR_cons, ih]
    have hstep : ∀ L : List Nat,
        sumMapR (L.filter (fun p => pred n p)) w +
        sumMapR L (fun p => ofNatR ((ns.filter (fun m => pred m p)).length) * w p) =
        sumMapR L (fun p => ofNatR (((n :: ns).filter (fun m => pred m p)).length) * w p) := by
      intro L
      induction L with
      | nil => simp [sumMapR, listSumR, RealLogField.zero_add]
      | cons p ps ihp =>
        rw [List.filter_cons, sumMapR_cons, sumMapR_cons, List.filter_cons]
        cases hnp : pred n p
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← ihp]; ac_rfl
        · simp only [↓reduceIte, sumMapR_cons, List.length_cons, ofNatR_add, ofNatR_one,
                     right_distrib', RealLogField.one_mul]
          rw [← ihp]; ac_rfl
    exact hstep B

/-- At-most-one-excess lemma: if every element `x ∈ L` (`L.Nodup`) has `f x ≤ M` EXCEPT possibly
    one element `x0` where `f x0 ≤ M + E` (`0 ≤ E`), then `sumMapR L f ≤ L.length * M + E`. -/
theorem sumMapR_le_at_most_one_exc : ∀ {L : List Nat} {f : Nat → R} {M E : R},
    L.Nodup → 0 ≤ E →
    (∀ x ∈ L, f x ≤ M ∨ (f x ≤ M + E ∧ ∀ y ∈ L, ¬ (f y ≤ M) → y = x)) →
    sumMapR L f ≤ ofNatR L.length * M + E
  | [], _, M, E, _, hE, _ => by
    simp only [sumMapR_nil, List.length_nil, ofNatR_zero, zero_mul', RealLogField.zero_add]
    exact hE
  | x :: xs, f, M, E, hnod, hE, hall => by
    have ⟨hx_not, hxs_nod⟩ := List.nodup_cons.mp hnod
    rw [sumMapR_cons, List.length_cons, ofNatR_add, ofNatR_one, right_distrib', RealLogField.one_mul]
    rcases hall x (List.Mem.head _) with hle | ⟨hexc, huniq⟩
    · have ih : sumMapR xs f ≤ ofNatR xs.length * M + E :=
        sumMapR_le_at_most_one_exc hxs_nod hE (fun y hy => by
          rcases hall y (List.Mem.tail _ hy) with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, fun z hz hnot => h2 z (List.Mem.tail _ hz) hnot⟩)
      have hcomb := add_le_add' hle ih
      have e : M + (ofNatR (R := R) xs.length * M + E) = (ofNatR xs.length * M + M) + E := by ac_rfl
      rwa [e] at hcomb
    · have hxs_le : ∀ y ∈ xs, f y ≤ M := by
        intro y hy
        rcases RealLogField.le_total (f y) M with h1 | h2
        · exact h1
        · by_cases hle' : f y ≤ M
          · exact hle'
          · exfalso; exact hx_not (huniq y (List.Mem.tail _ hy) hle' ▸ hy)
      have htail : sumMapR xs f ≤ ofNatR xs.length * M := by
        have h := sumMapR_le hxs_le
        rwa [sumMapR_const] at h
      have hcomb := add_le_add' hexc htail
      have e : (M + E) + ofNatR (R := R) xs.length * M = (ofNatR xs.length * M + M) + E := by ac_rfl
      rwa [e] at hcomb

/-- Injective-excess lemma (used for Theorem 3A Case B `p = a^{ks} + 1`):
    if `L.Nodup`, `K.Nodup`, `0 ≤ E s` for all `s ∈ K`, and every `x ∈ L` satisfies either
    `f x ≤ M` OR (`g x ∈ K ∧ f x ≤ M + E (g x)`) with `g` injective on `{x ∈ L : ¬ f x ≤ M}`,
    then `sumMapR L f ≤ L.length * M + sumMapR K E`. -/
theorem sumMapR_le_inj_exc : ∀ {L K : List Nat} {f : Nat → R} {g : Nat → Nat} {E : Nat → R} {M : R},
    L.Nodup → K.Nodup → (∀ s ∈ K, 0 ≤ E s) →
    (∀ x ∈ L, f x ≤ M ∨ (g x ∈ K ∧ f x ≤ M + E (g x))) →
    (∀ x ∈ L, ∀ y ∈ L, ¬ (f x ≤ M) → ¬ (f y ≤ M) → g x = g y → x = y) →
    sumMapR L f ≤ ofNatR L.length * M + sumMapR K E
  | [], K, _, _, E, _, _, _, hEnn, _, _ => by
    simp only [sumMapR_nil, List.length_nil, ofNatR_zero, zero_mul', RealLogField.zero_add]
    exact sumMapR_nonneg hEnn
  | x :: xs, K, f, g, E, M, hL, hK, hEnn, hall, hinj => by
    have ⟨hx_not, hxs_nod⟩ := List.nodup_cons.mp hL
    rw [sumMapR_cons, List.length_cons, ofNatR_add, ofNatR_one, right_distrib', RealLogField.one_mul]
    by_cases hxle : f x ≤ M
    · have ih := sumMapR_le_inj_exc hxs_nod hK hEnn
        (fun y hy => hall y (List.Mem.tail _ hy))
        (fun y hy z hz => hinj y (List.Mem.tail _ hy) z (List.Mem.tail _ hz))
      have hcomb := add_le_add' hxle ih
      have e : M + (ofNatR (R := R) xs.length * M + sumMapR K E) =
               (ofNatR xs.length * M + M) + sumMapR K E := by ac_rfl
      rwa [e] at hcomb
    · rcases hall x (List.Mem.head _) with h1 | ⟨hgxK, hfx⟩
      · exact absurd h1 hxle
      · let K' := eraseNat (g x) K
        have hK'_nod : K'.Nodup := by
          have go : ∀ {M : List Nat} (z : Nat), M.Nodup → (eraseNat z M).Nodup := by
            intro M z hM
            induction M with
            | nil => exact List.nodup_nil
            | cons c cs ihc =>
              have ⟨hc_not, hcs_nod⟩ := List.nodup_cons.mp hM
              unfold eraseNat
              by_cases hcz : c = z
              · simp only [hcz, ↓reduceIte]; exact hcs_nod
              · simp only [hcz, ↓reduceIte, List.nodup_cons]
                refine ⟨fun hm => hc_not ?_, ihc hcs_nod⟩
                have hs : ∀ {N : List Nat} {a b : Nat}, a ∈ eraseNat b N → a ∈ N := by
                  intro N a b
                  induction N with
                  | nil => intro h; cases h
                  | cons u us ihu =>
                    unfold eraseNat; by_cases hub : u = b
                    · simp only [hub, ↓reduceIte]; exact List.Mem.tail _
                    · simp only [hub, ↓reduceIte, List.mem_cons]
                      intro h; rcases h with rfl | ht; exact Or.inl rfl; exact Or.inr (ihu ht)
                exact hs hm
          exact go (g x) hK
        have hK'_sub : ∀ s ∈ K', s ∈ K := by
          have hs : ∀ {N : List Nat} {a b : Nat}, a ∈ eraseNat b N → a ∈ N := by
            intro N a b
            induction N with
            | nil => intro h; cases h
            | cons u us ihu =>
              unfold eraseNat; by_cases hub : u = b
              · simp only [hub, ↓reduceIte]; exact List.Mem.tail _
              · simp only [hub, ↓reduceIte, List.mem_cons]
                intro h; rcases h with rfl | ht; exact Or.inl rfl; exact Or.inr (ihu ht)
          intro s hs'; exact hs hs'
        have hsumK : sumMapR K E = E (g x) + sumMapR K' E := by
          have go : ∀ {N : List Nat} (z : Nat), z ∈ N → sumMapR N E = E z + sumMapR (eraseNat z N) E := by
            intro N z hz
            induction N with
            | nil => cases hz
            | cons u us ihu =>
              unfold eraseNat
              by_cases huz : u = z
              · simp only [huz, ↓reduceIte, sumMapR_cons]
              · simp only [huz, ↓reduceIte, sumMapR_cons]
                rcases List.mem_cons.mp hz with heq | ht
                · exact absurd heq.symm huz
                · rw [ihu ht]; ac_rfl
          exact go (g x) hgxK
        have ih := sumMapR_le_inj_exc hxs_nod hK'_nod (fun s hs => hEnn s (hK'_sub s hs))
          (fun y hy => by
            by_cases hyle : f y ≤ M
            · exact Or.inl hyle
            · rcases hall y (List.Mem.tail _ hy) with h1 | ⟨hgyK, hfy⟩
              · exact absurd h1 hyle
              · have hne : g y ≠ g x := fun heq =>
                  hx_not ((hinj y (List.Mem.tail _ hy) x (List.Mem.head _) hyle hxle heq) ▸ hy)
                exact Or.inr ⟨mem_eraseNat_of_ne hne hgyK, hfy⟩)
          (fun y hy z hz => hinj y (List.Mem.tail _ hy) z (List.Mem.tail _ hz))
        have hcomb := add_le_add' hfx ih
        rw [hsumK]
        have e : (M + E (g x)) + (ofNatR (R := R) xs.length * M + sumMapR K' E) =
                 (ofNatR xs.length * M + M) + (E (g x) + sumMapR K' E) := by ac_rfl
        rwa [e] at hcomb

/-- Finite geometric sum bound: `∑_{s ∈ [2..N]} 2^{-s} ≤ 1/2` (exact identity `1/2 - 2^{-N}`!). -/
theorem sum_inv_pow2_ge2 : ∀ N : Nat,
    sumMapR ((range1 N).filter (fun s => decide (s ≥ 2))) (fun s => RealLogField.inv (ofNatR (R := R) (2 ^ s))) ≤
    RealLogField.ofQ (Q.frac 1 2) := by
  -- Prove exact identity `sum = 1/2 - 2^{-N}` for `N ≥ 1`!
  have hexact : ∀ N : Nat, N ≥ 1 →
      sumMapR ((range1 N).filter (fun s => decide (s ≥ 2))) (fun s => RealLogField.inv (ofNatR (R := R) (2 ^ s))) +
      RealLogField.inv (ofNatR (2 ^ N)) = RealLogField.ofQ (Q.frac 1 2) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      cases N with
      | zero =>
        simp only [range1, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
                   List.map_nil, List.filter_cons, List.filter_nil]
        have hf : decide (0 + 1 ≥ 2) = false := by decide
        simp only [hf, Bool.false_eq_true, ↓reduceIte, sumMapR_nil, RealLogField.zero_add]
        have hq : Q.frac 1 2 = Q.inv (Q.ofNat 2) := by decide
        rw [hq, RealLogField.ofQ_inv _ (by decide)]; rfl
      | succ k =>
        rw [range1_succ, List.filter_append, sumMapR_append]
        simp only [List.filter_cons, List.filter_nil]
        have ht : decide (k + 1 + 1 ≥ 2) = true := decide_eq_true (by omega)
        simp only [ht, ↓reduceIte, sumMapR_cons, sumMapR_nil, add_zero']
        have hhalf : RealLogField.inv (ofNatR (R := R) (2 ^ (k + 2))) +
                     RealLogField.inv (ofNatR (2 ^ (k + 2))) =
                     RealLogField.inv (ofNatR (2 ^ (k + 1))) := by
          have hp1 : ofNatR (R := R) (2 ^ (k + 1)) > 0 := ofNatR_pos (Nat.pow_pos (by decide))
          have hp2 : ofNatR (R := R) (2 ^ (k + 2)) = ofNatR (2 ^ (k + 1)) * ofNatR 2 := by
            rw [Nat.pow_succ, ofNatR_mul]
          rw [hp2, inv_mul' (ne_of_gt hp1) (ne_of_gt (ofNatR_pos (by decide : 2 > 0))),
              ← RealLogField.left_distrib]
          have h2inv : RealLogField.inv (ofNatR (R := R) 2) + RealLogField.inv (ofNatR 2) = 1 := by
            have h12 : RealLogField.inv (ofNatR (R := R) 2) = RealLogField.ofQ (Q.frac 1 2) := by
              rw [show Q.frac 1 2 = Q.inv (Q.ofNat 2) by decide, RealLogField.ofQ_inv _ (by decide)]; rfl
            rw [h12, ← RealLogField.ofQ_add, show Q.frac 1 2 + Q.frac 1 2 = 1 by decide, RealLogField.ofQ_one]
          rw [h2inv, mul_one']
        rw [RealLogField.add_assoc, hhalf]
        exact ih (by omega)
  intro N
  cases N with
  | zero =>
    simp only [range1_zero, List.filter_nil, sumMapR_nil]
    exact ofQ_nonneg (by decide)
  | succ k =>
    have h := hexact (k + 1) (by omega)
    have hpos : (0 : R) ≤ RealLogField.inv (ofNatR (2 ^ (k + 1))) :=
      le_of_lt' (inv_pos' (ofNatR_pos (Nat.pow_pos (by decide))))
    have hle := RealLogField.add_le_add_left hpos
      (sumMapR ((range1 (k + 1)).filter (fun s => decide (s ≥ 2))) (fun s => RealLogField.inv (ofNatR (R := R) (2 ^ s))))
    rwa [add_zero', h] at hle

/-- `ofQ (sigmaK k)` equals `sumMapR (primeDivisors k) (fun q => inv (ofNatR q))`. -/
theorem ofQ_sigmaK_eq {k : Nat} (hk : k > 0) :
    RealLogField.ofQ (R := R) (sigmaK k) =
    sumMapR (primeDivisors k) (fun q => RealLogField.inv (ofNatR q)) := by
  unfold sigmaK
  have hfold : ∀ (L : List Nat) (acc : Q), (∀ q ∈ L, q > 0) →
      RealLogField.ofQ (R := R) (L.foldl (fun a q => a + if h : q > 0 then Q.frac 1 q h else 0) acc) =
      RealLogField.ofQ acc + sumMapR L (fun q => RealLogField.inv (ofNatR q)) := by
    intro L
    induction L with
    | nil =>
      intro acc _; simp [sumMapR_nil, add_zero']
    | cons q qs ih =>
      intro acc hpos
      have hq : q > 0 := hpos q (List.Mem.head _)
      simp only [List.foldl_cons, hq, ↓reduceDIte]
      rw [ih _ (fun r hr => hpos r (List.Mem.tail _ hr)), RealLogField.ofQ_add, sumMapR_cons]
      have hqinv : RealLogField.ofQ (R := R) (Q.frac 1 q hq) = RealLogField.inv (ofNatR q) := by
        have h1 : Q.frac 1 q hq = Q.inv (Q.ofNat q) := by
          unfold Q.frac Q.inv Q.ofNat
          have hqI : ((q : Int) > 0) := by omega
          simp only [hqI, dite_true, Int.natAbs_natCast]; rfl
        rw [h1, RealLogField.ofQ_inv (Q.ofNat q) (by show (q : Int) ≠ 0; omega)]; rfl
      rw [hqinv, RealLogField.add_assoc]
  rw [hfold (primeDivisors k) 0 (fun q hq => by
    have ⟨hp, _⟩ := (mem_primeDivisors_iff hk).mp hq
    have := hp.1; omega)]
  rw [RealLogField.ofQ_zero, RealLogField.zero_add]

end ListSums

-- ============================================================================
-- PART 3: COMPUTABLE PRIME-COUNTING FUNCTIONS (`W_{P,Q}(X; m)`, `W_Fib(X)`, `M_a(X; k, 1)`)
-- ============================================================================

/-- Boolean predicate for non-Lucas–Wieferich primes `p` with `p ∤ 2Δ` and `m ∣ (p - (Δ/p))`. -/
def isNonLucasWieferichAP (P Q : Int) (m p : Nat) : Bool :=
  isPrimeBool p &&
  decide (¬ (p ∣ 2 * (lucasDelta P Q).natAbs)) &&
  decide (¬ (((p : Int) ^ 2) ∣ lucasU P Q ((p : Int) - legendre (lucasDelta P Q) p).toNat)) &&
  decide (m ∣ ((p : Int) - legendre (lucasDelta P Q) p).toNat)

/-- `W_{P,Q}(X; m)`: count of non-Lucas–Wieferich primes `p ≤ X` with `p ∤ 2Δ` and `p ≡ (Δ/p) (mod m)`. -/
def nonLucasWieferichCount {R : Type} [RealLogField R] (P Q : Int) (X : R) (m : Nat) : Nat :=
  ((List.range (RealLogField.natFloor X + 1)).filter (isNonLucasWieferichAP P Q m)).length

/-- `W_Fib(X)`: count of non-Wall–Sun–Sun primes `p ≤ X` (`p ≠ 2, 5`, `p^2 ∤ F_{p - (p/5)}`). -/
def nonWallSunSunCount {R : Type} [RealLogField R] (X : R) : Nat :=
  nonLucasWieferichCount 1 (-1) X 1

/-- Boolean predicate for base-`a` non-Wieferich primes `p` with `p ∤ a`, `k ∣ (p - 1)`, `p^2 ∤ (a^{p-1} - 1)`. -/
def isNonWieferichAP (a k p : Nat) : Bool :=
  isPrimeBool p &&
  decide (¬ (p ∣ a)) &&
  decide (k ∣ (p - 1)) &&
  decide (¬ (p ^ 2 ∣ (a ^ (p - 1) - 1)))

/-- `M_a(X; k, 1)`: count of base-`a` non-Wieferich primes `p ≤ X` with `p ≡ 1 (mod k)`. -/
def nonWieferichAPCount {R : Type} [RealLogField R] (a : Nat) (X : R) (k : Nat) : Nat :=
  ((List.range (RealLogField.natFloor X + 1)).filter (isNonWieferichAP a k)).length

theorem nonLucasWieferichCount_mono_dvd {R : Type} [RealLogField R]
    (P Q : Int) (X : R) {m1 m2 : Nat} (hd : m1 ∣ m2) :
    nonLucasWieferichCount P Q X m2 ≤ nonLucasWieferichCount P Q X m1 := by
  unfold nonLucasWieferichCount
  apply nodup_length_le_of_subset
  · exact nodup_filter _ List.nodup_range
  · intro p hp
    rw [List.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    unfold isNonLucasWieferichAP at hp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    exact ⟨hp.2.1, Nat.dvd_trans hd hp.2.2⟩

-- ============================================================================
-- PART 4: PRIMITIVE PARTS & PRIMITIVE SIEVES (LUCAS & BASE-`a`)
-- ============================================================================

/-- Primitive simple prime divisors `p ∥ N_{kn}` with `k ∣ (α(p) / 4)`. -/
def lucasPrimPrimes (P Q : Int) (k n : Nat) : List Nat :=
  (primeDivisors (unitaryPart (lucasN P Q (k * n)))).filter (fun p => decide (k ∣ (rankApp P Q p / 4)))

/-- Primitive unitary part `P_k(N_{kn}) = ∏_{p ∥ N_{kn}, k ∣ t_p} p`. -/
def lucasPrimPart (P Q : Int) (k n : Nat) : Nat :=
  listProd (lucasPrimPrimes P Q k n)

theorem lucasPrimPrimes_nodup {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1)
    (hΔ : lucasDelta P Q > 0) {k n : Nat} (hk : k ≥ 1) (hn : n ≥ 1) :
    (lucasPrimPrimes P Q k n).Nodup := by
  have hN_pos : lucasN P Q (k * n) > 0 := by
    have := lucasN_ge_three hP hQ hΔ (Nat.mul_pos hk hn); omega
  exact nodup_filter _ (primeDivisors_nodup (unitaryPart_pos hN_pos))

theorem lucasPrimPart_pos {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1)
    (hΔ : lucasDelta P Q > 0) {k n : Nat} (hk : k ≥ 1) (hn : n ≥ 1) :
    lucasPrimPart P Q k n > 0 := by
  have hN_pos : lucasN P Q (k * n) > 0 := by
    have := lucasN_ge_three hP hQ hΔ (Nat.mul_pos hk hn); omega
  apply listProd_pos
  intro p hp
  unfold lucasPrimPrimes at hp
  rw [List.mem_filter, mem_primeDivisors_iff (unitaryPart_pos hN_pos)] at hp
  have := hp.1.1.1; omega

theorem lucasPrimPart_one_eq {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1)
    (hΔ : lucasDelta P Q > 0) {n : Nat} (hn : n ≥ 1) :
    lucasPrimPart P Q 1 n = unitaryPart (lucasN P Q n) := by
  unfold lucasPrimPart lucasPrimPrimes
  rw [Nat.one_mul]
  have hfilt : (primeDivisors (unitaryPart (lucasN P Q n))).filter
      (fun p => decide (1 ∣ rankApp P Q p / 4)) = primeDivisors (unitaryPart (lucasN P Q n)) := by
    simp
  rw [hfilt]
  have hN_pos : lucasN P Q n > 0 := by have := lucasN_ge_three hP hQ hΔ hn; omega
  exact listProd_primeDivisors_unitaryPart hN_pos

/-- Helper: every odd prime `p ∥ N_m` satisfies `p ∤ 2Δ` and `p ∥ V_{2m}`. -/
theorem exact_dvd_V2m_of_dvd_unitary_N {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1)
    (hΔ : lucasDelta P Q > 0) {m p : Nat} (hm : m ≥ 1) (hp : IsPrime p)
    (hpu : p ∣ unitaryPart (lucasN P Q m)) :
    p ≠ 2 ∧ ¬ ((p : Int) ∣ lucasDelta P Q) ∧
    (p : Int) ∣ lucasV P Q (2 * m) ∧ ¬ (((p : Int) ^ 2) ∣ lucasV P Q (2 * m)) := by
  have hN_pos : lucasN P Q m > 0 := by have := lucasN_ge_three hP hQ hΔ hm; omega
  have ⟨hpN, hp2N⟩ := (prime_dvd_unitaryPart_iff hN_pos hp).mp hpu
  have hcop := lucasN_coprime_two_delta hP hQ hΔ hm
  have hp_not_2Δ : ¬ (p ∣ 2 * (lucasDelta P Q).natAbs) := by
    intro h
    have hd : p ∣ Nat.gcd (lucasN P Q m) (2 * (lucasDelta P Q).natAbs) := Nat.dvd_gcd hpN h
    rw [hcop] at hd
    have := Nat.le_of_dvd Nat.zero_lt_one hd; have := hp.1; omega
  have hp_ne2 : p ≠ 2 := fun h2 => hp_not_2Δ (by rw [h2]; exact Nat.dvd_mul_right 2 _)
  have hp_not_Δ : ¬ ((p : Int) ∣ lucasDelta P Q) := fun h =>
    hp_not_2Δ (Nat.dvd_mul_left_of_dvd (Int.ofNat_dvd_left.mp h) 2)
  have hscale := lucasV_eq_scale_N hP hQ hΔ m
  have hpV : (p : Int) ∣ lucasV P Q (2 * m) := by
    rw [← hscale]
    split
    · exact Int.dvd_trans (Int.ofNat_dvd.mpr hpN) (Int.dvd_mul_left _ _)
    · exact Int.ofNat_dvd.mpr hpN
  have hp2V : ¬ (((p : Int) ^ 2) ∣ lucasV P Q (2 * m)) := by
    intro h2
    rw [← hscale] at h2
    split at h2
    · have h2n : p ^ 2 ∣ 2 * lucasN P Q m := by
        apply Int.ofNat_dvd.mp; simpa [Int.natCast_pow] using h2
      have hcop2 : Nat.gcd (p ^ 2) 2 = 1 := by
        have h1 : Nat.gcd p 2 = 1 := hp.coprime_of_not_dvd (fun h => by
          rcases isPrime_two.2 p h with h1' | h2'
          · have := hp.1; omega
          · exact hp_ne2 h2')
        rw [Nat.gcd_comm] at h1 ⊢; exact nat_coprime_pow_right h1 2
      exact hp2N (nat_dvd_of_dvd_mul_left hcop2 h2n)
    · exact hp2N (Int.ofNat_dvd.mp (by simpa [Int.natCast_pow] using h2))
  exact ⟨hp_ne2, hp_not_Δ, hpV, hp2V⟩

/-- **Lucas Primitive Sieve (`Lemma 3.2` Step 1):**
    For odd `k ≥ 1, n ≥ 1`:
    `log P(N_{kn}) ≤ log P_k(N_{kn}) + ∑_{q ∣ k} log V_{2(k/q)n}`! -/
theorem lucas_primitive_sieve_log {R : Type} [RealLogField R]
    {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    {k n : Nat} (hk : k ≥ 1) (hk_odd : k % 2 = 1) (hn : n ≥ 1) :
    RealLogField.log (ofNatR (R := R) (unitaryPart (lucasN P Q (k * n)))) ≤
    RealLogField.log (ofNatR (lucasPrimPart P Q k n)) +
      sumMapR (primeDivisors k) (fun q => RealLogField.log (ofIntR (lucasV P Q (2 * (k / q) * n)))) := by
  have hkn_pos : k * n ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have hN_pos : lucasN P Q (k * n) > 0 := by have := lucasN_ge_three hP hQ hΔ hkn_pos; omega
  have hu_pos : unitaryPart (lucasN P Q (k * n)) > 0 := unitaryPart_pos hN_pos
  let Vprod : Nat := listProd ((primeDivisors k).map (fun q => (lucasV P Q (2 * (k / q) * n)).natAbs))
  have hVprod_pos : Vprod > 0 := by
    apply listProd_pos
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨q, _, rfl⟩
    have := lucasV_even_pos hP hQ hΔ ((k / q) * n)
    have heq : 2 * (k / q) * n = 2 * ((k / q) * n) := Nat.mul_assoc 2 (k / q) n
    rw [heq]; omega
  have hdvd : unitaryPart (lucasN P Q (k * n)) ∣ lucasPrimPart P Q k n * Vprod := by
    apply squarefree_dvd_of_prime_imp hu_pos (Nat.mul_pos (lucasPrimPart_pos hP hQ hΔ hk hn) hVprod_pos)
    · exact fun p hp => unitaryPart_squarefree hN_pos hp
    · intro p hp hpu
      have ⟨hp_ne2, hp_not_Δ, hpV, hp2V⟩ := exact_dvd_V2m_of_dvd_unitary_N hP hQ hΔ hkn_pos hp hpu
      have hcrit := non_lucas_wieferich_of_exact_dvd_V2k hQ hp hp_ne2 hp_not_Δ hpV hp2V
      have ⟨h4a, htk, hodd⟩ := hcrit.2.2.1
      let t := rankApp P Q p / 4
      have ht_pos : t ≥ 1 := by
        have ha1 := (rankApp_spec hQ hp hp_ne2 hp_not_Δ).1
        exact Nat.div_pos (Nat.le_of_dvd (by omega) h4a) (by decide)
      by_cases hkt : k ∣ t
      · -- Primitive prime: divides `lucasPrimPart P Q k n`
        have hmem : p ∈ lucasPrimPrimes P Q k n := by
          unfold lucasPrimPrimes
          rw [List.mem_filter, mem_primeDivisors_iff hu_pos]
          exact ⟨⟨hp, hpu⟩, decide_eq_true hkt⟩
        exact Nat.dvd_mul_right_of_dvd (dvd_listProd_of_mem hmem) _
      · -- Non-primitive prime: `∃ q ∣ k` with `t ∣ (k / q) * n`, AND `((k / q) * n) / t` is STILL ODD!
        have ht_dvd_1kn : t ∣ 1 * k * n := by rwa [Nat.one_mul]
        rcases exists_prime_dvd_div_of_not_dvd ht_pos Nat.zero_lt_one (by omega) (by omega) ht_dvd_1kn hkt with
          ⟨q, hq, hqk, ht_kq⟩
        rw [Nat.one_mul] at ht_kq
        have hq_mem : q ∈ primeDivisors k := (mem_primeDivisors_iff (by omega)).mpr ⟨hq, hqk⟩
        have hq_odd : q % 2 = 1 := by
          by_cases h : q % 2 = 1
          · exact h
          · exfalso
            have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
            have h2k : 2 ∣ k := Nat.dvd_trans h2q hqk
            omega
        have hquot_odd : ((k / q) * n / t) % 2 = 1 := by
          have hmul : q * ((k / q) * n / t) = (k * n) / t := by
            have h1 : t * (q * ((k / q) * n / t)) = t * ((k * n) / t) := by
              rw [Nat.mul_div_cancel' htk]
              calc t * (q * ((k / q) * n / t)) = q * (t * ((k / q) * n / t)) := by rw [Nat.mul_left_comm]
                _ = q * ((k / q) * n) := by rw [Nat.mul_div_cancel' ht_kq]
                _ = (q * (k / q)) * n := (Nat.mul_assoc _ _ _).symm
                _ = k * n := by rw [Nat.mul_div_cancel' hqk]
            exact Nat.eq_of_mul_eq_mul_left (by omega) h1
          have hprod_odd : (q * ((k / q) * n / t)) % 2 = 1 := by rw [hmul]; exact hodd
          rw [Nat.mul_mod, hq_odd, Nat.one_mul, Nat.mod_mod] at hprod_odd
          exact hprod_odd
        have hp_Vkq : (p : Int) ∣ lucasV P Q (2 * ((k / q) * n)) :=
          (prime_dvd_lucasV_even_iff hQ hp hp_ne2 hp_not_Δ).mpr ⟨h4a, ht_kq, hquot_odd⟩
        have heq_idx : 2 * (k / q) * n = 2 * ((k / q) * n) := Nat.mul_assoc 2 (k / q) n
        have hp_Vkq_nat : p ∣ (lucasV P Q (2 * (k / q) * n)).natAbs := by
          rw [heq_idx]; exact Int.ofNat_dvd_left.mp hp_Vkq
        have hmem_v : (lucasV P Q (2 * (k / q) * n)).natAbs ∈
            (primeDivisors k).map (fun r => (lucasV P Q (2 * (k / r) * n)).natAbs) :=
          List.mem_map.mpr ⟨q, hq_mem, rfl⟩
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans hp_Vkq_nat (dvd_listProd_of_mem hmem_v)) _
  have hlog := RealLogField.log_mono (ofNatR_pos (R := R) hu_pos)
    (ofNatR_le (Nat.le_of_dvd (Nat.mul_pos (lucasPrimPart_pos hP hQ hΔ hk hn) hVprod_pos) hdvd))
  rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos (lucasPrimPart_pos hP hQ hΔ hk hn)) (ofNatR_pos hVprod_pos)] at hlog
  have hlogV : RealLogField.log (ofNatR (R := R) Vprod) =
      sumMapR (primeDivisors k) (fun q => RealLogField.log (ofIntR (lucasV P Q (2 * (k / q) * n)))) := by
    rw [log_listProd (fun v hv => by
      rw [List.mem_map] at hv; rcases hv with ⟨q, _, rfl⟩
      have := lucasV_even_pos hP hQ hΔ ((k / q) * n)
      have heq : 2 * (k / q) * n = 2 * ((k / q) * n) := Nat.mul_assoc 2 (k / q) n
      rw [heq]; omega)]
    unfold sumMapR
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    dsimp only [Function.comp_apply]
    have hpos := lucasV_even_pos hP hQ hΔ ((k / q) * n)
    have heq : 2 * (k / q) * n = 2 * ((k / q) * n) := Nat.mul_assoc 2 (k / q) n
    rw [heq, ofIntR_natAbs_of_nonneg (by omega)]
  rwa [hlogV] at hlog

/-- Primitive simple prime divisors `p ∥ (a^{2kn} - 1)` with `k ∣ ord_p(a)`. -/
def baseAPrimPrimes (a k n : Nat) : List Nat :=
  (primeDivisors (unitaryPart (a ^ (2 * k * n) - 1))).filter (fun p => decide (k ∣ multOrd a p))

/-- Primitive unitary part `P_k(a^{2kn} - 1)`. -/
def baseAPrimPart (a k n : Nat) : Nat :=
  listProd (baseAPrimPrimes a k n)

theorem baseAPrimPart_pos {a k n : Nat} (ha : a ≥ 2) (hk : k ≥ 1) (hn : n ≥ 1) :
    baseAPrimPart a k n > 0 := by
  have hpow_gt1 : a ^ (2 * k * n) ≥ 2 := by
    have h1 : 2 * k * n ≥ 1 := Nat.mul_pos (Nat.mul_pos (by decide : 2 > 0) hk) hn
    have h2 : a ^ (2 * k * n) ≥ a ^ 1 := Nat.pow_le_pow_right (by omega) h1
    rw [Nat.pow_one] at h2; omega
  apply listProd_pos
  intro p hp
  unfold baseAPrimPrimes at hp
  rw [List.mem_filter, mem_primeDivisors_iff (unitaryPart_pos (by omega))] at hp
  have := hp.1.1.1; omega

/-- **Base-`a` Primitive Sieve (for Theorem 3A):**
    `log P(a^{2kn} - 1) ≤ log P_k(a^{2kn} - 1) + ∑_{q ∣ k} log(a^{2(k/q)n} - 1)`. -/
theorem base_a_primitive_sieve_log {R : Type} [RealLogField R]
    {a k n : Nat} (ha : a ≥ 2) (hk : k ≥ 1) (hn : n ≥ 1) :
    RealLogField.log (ofNatR (R := R) (unitaryPart (a ^ (2 * k * n) - 1))) ≤
    RealLogField.log (ofNatR (baseAPrimPart a k n)) +
      sumMapR (primeDivisors k) (fun q => RealLogField.log (ofNatR (a ^ (2 * (k / q) * n) - 1))) := by
  have hpow_gt : ∀ m : Nat, m ≥ 1 → a ^ m ≥ 2 := fun m hm => by
    have h1 : a ^ 1 ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm
    rw [Nat.pow_one] at h1; omega
  have h2kn_pos : 2 * k * n ≥ 1 := Nat.mul_pos (Nat.mul_pos (by decide : 2 > 0) hk) hn
  have hm_pos : a ^ (2 * k * n) - 1 > 0 := by have := hpow_gt _ h2kn_pos; omega
  have hu_pos : unitaryPart (a ^ (2 * k * n) - 1) > 0 := unitaryPart_pos hm_pos
  let Aprod : Nat := listProd ((primeDivisors k).map (fun q => a ^ (2 * (k / q) * n) - 1))
  have hAprod_pos : Aprod > 0 := by
    apply listProd_pos
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨q, hq, rfl⟩
    have ⟨hqP, hqk⟩ := (mem_primeDivisors_iff (by omega)).mp hq
    have hkq_pos : k / q ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) (by have := hqP.1; omega)
    have h2_pos : 2 * (k / q) * n ≥ 1 := Nat.mul_pos (Nat.mul_pos (by decide : 2 > 0) hkq_pos) hn
    have := hpow_gt _ h2_pos; omega
  have hdvd : unitaryPart (a ^ (2 * k * n) - 1) ∣ baseAPrimPart a k n * Aprod := by
    apply squarefree_dvd_of_prime_imp hu_pos (Nat.mul_pos (baseAPrimPart_pos ha hk hn) hAprod_pos)
    · exact fun p hp => unitaryPart_squarefree hm_pos hp
    · intro p hp hpu
      have ⟨hp_dvd, hp2_nd⟩ := (prime_dvd_unitaryPart_iff hm_pos hp).mp hpu
      have ⟨hpa_nd, _⟩ := non_wieferich_of_exact_dvd ha hp h2kn_pos hp_dvd hp2_nd
      have hd1 := (multOrd_spec (by omega) hp hpa_nd).1
      have hd_dvd : multOrd a p ∣ 2 * k * n := (multOrd_dvd_iff (by omega) hp hpa_nd _).mp hp_dvd
      by_cases hkd : k ∣ multOrd a p
      · have hmem : p ∈ baseAPrimPrimes a k n := by
          unfold baseAPrimPrimes
          rw [List.mem_filter, mem_primeDivisors_iff hu_pos]
          exact ⟨⟨hp, hpu⟩, decide_eq_true hkd⟩
        exact Nat.dvd_mul_right_of_dvd (dvd_listProd_of_mem hmem) _
      · rcases exists_prime_dvd_div_of_not_dvd hd1 (by decide : 2 > 0) (by omega) (by omega) hd_dvd hkd with
          ⟨q, hq, hqk, hd_kq⟩
        have hq_mem : q ∈ primeDivisors k := (mem_primeDivisors_iff (by omega)).mpr ⟨hq, hqk⟩
        have hp_kq : p ∣ (a ^ (2 * (k / q) * n) - 1) :=
          (multOrd_dvd_iff (by omega) hp hpa_nd _).mpr hd_kq
        have hmem_a : a ^ (2 * (k / q) * n) - 1 ∈ (primeDivisors k).map (fun r => a ^ (2 * (k / r) * n) - 1) :=
          List.mem_map.mpr ⟨q, hq_mem, rfl⟩
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans hp_kq (dvd_listProd_of_mem hmem_a)) _
  have hlog := RealLogField.log_mono (ofNatR_pos (R := R) hu_pos)
    (ofNatR_le (Nat.le_of_dvd (Nat.mul_pos (baseAPrimPart_pos ha hk hn) hAprod_pos) hdvd))
  rw [ofNatR_mul, RealLogField.log_mul (ofNatR_pos (baseAPrimPart_pos ha hk hn)) (ofNatR_pos hAprod_pos)] at hlog
  have hlogA : RealLogField.log (ofNatR (R := R) Aprod) =
      sumMapR (primeDivisors k) (fun q => RealLogField.log (ofNatR (a ^ (2 * (k / q) * n) - 1))) := by
    rw [log_listProd (fun v hv => by
      rw [List.mem_map] at hv; rcases hv with ⟨q, hq, rfl⟩
      have ⟨hqP, hqk⟩ := (mem_primeDivisors_iff (by omega)).mp hq
      have hkq_pos : k / q ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) (by have := hqP.1; omega)
      have h2_pos : 2 * (k / q) * n ≥ 1 := Nat.mul_pos (Nat.mul_pos (by decide : 2 > 0) hkq_pos) hn
      have := hpow_gt _ h2_pos; omega)]
    unfold sumMapR
    rw [List.map_map]; rfl
  rwa [hlogA] at hlog

-- ============================================================================
-- PART 5: GENUINE FORMAL PROOF OF LEMMA 3.2 (REPETITION-BOUNDED COUNTING)
-- ============================================================================

/-- **Lemma 3.2 (Exact Repetition-Bounded Counting Argument — Valid for ALL odd `k ≥ 1`,
    ALL `α ≥ φ`, ALL primes including `p = 3` at `t_p = 1`):**
    If `N := natFloor (log(X - 1) / (2 * k * log α)) ≥ 1`, then
    `∑_{n=1}^N log P_k(N_{kn}) ≤ W_{P,Q}(X; 4k) * (2 k N log α) + α^{-4 k N}`! -/
theorem lucas_counting_upper_bound {R : Type} [RealLogField R]
    {P Q : Int} (hP : P ≥ 1) (hQ : Q = 1 ∨ Q = -1) (hΔ : lucasDelta P Q > 0)
    {k : Nat} (hk : k ≥ 1) {X : R} (hX2 : ofNatR 2 ≤ X)
    {N : Nat} (hN_pos : N ≥ 1)
    (hN_le : ofNatR (2 * k * N) * RealLogField.log (lucasAlpha (R := R) P Q) ≤ RealLogField.log (X - 1)) :
    sumMapR (range1 N) (fun n => RealLogField.log (ofNatR (R := R) (lucasPrimPart P Q k n))) ≤
    ofNatR (nonLucasWieferichCount P Q X (4 * k)) *
      (ofNatR (2 * k * N) * RealLogField.log (lucasAlpha (R := R) P Q)) +
    RealLogField.inv (powR (lucasAlpha (R := R) P Q) (4 * k * N)) := by
  let α : R := lucasAlpha P Q
  have hα_ge_φ : phiR (R := R) ≤ α := lucasAlpha_ge_phi hP hQ hΔ
  have hα_gt1 : (1 : R) < α := lucasAlpha_gt_one hP hQ hΔ
  have hα_pos : (0 : R) < α := lucasAlpha_pos hP hQ hΔ
  have hlogα_pos : (0 : R) < RealLogField.log α := log_pos_of_gt_one hα_gt1
  have hlogφ_le_logα : RealLogField.log (phiR (R := R)) ≤ RealLogField.log α :=
    RealLogField.log_mono (lt_trans' RealLogField.zero_lt_one phiR_gt_one) hα_ge_φ
  have hX1_pos : (0 : R) < X - 1 := by
    have h1lt : (1 : R) < X := lt_of_lt_of_le' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hX2
    exact sub_pos_of_lt h1lt
  have hX_nn : (0 : R) ≤ X := le_of_lt' (lt_of_lt_of_le' (ofNatR_pos (by decide : 2 > 0)) hX2)
  -- `α^{2kN} ≤ X - 1`, so `V_{2kN} < α^{2kN} + 1 ≤ X`!
  have hα2kN_le : powR α (2 * k * N) ≤ X - 1 := by
    have he := RealLogField.exp_mono hN_le
    rw [← log_powR hα_pos (2 * k * N), RealLogField.exp_log (powR_pos hα_pos _),
        RealLogField.exp_log hX1_pos] at he
    exact he
  have hV2kN_lt_X : ofIntR (R := R) (lucasV P Q (2 * k * N)) < X := by
    have h1 : ofIntR (R := R) (lucasV P Q (2 * (k * N))) < powR α (2 * (k * N)) + 1 :=
      (lucasV_even_bounds hP hQ hΔ (Nat.mul_pos hk hN_pos)).2
    have hidx : 2 * k * N = 2 * (k * N) := Nat.mul_assoc 2 k N
    rw [hidx]
    have h2 : powR α (2 * (k * N)) + 1 ≤ X := by
      have h := add_le_add_right' (by rwa [hidx] at hα2kN_le) (1 : R)
      rwa [sub_add_cancel'] at h
    exact lt_of_lt_of_le' h1 h2
  -- Build the nodup list `S` of all primitive primes appearing across `n = 1..N`:
  let S : List Nat := dedupNat ((range1 N).flatMap (fun n => lucasPrimPrimes P Q k n))
  have hS_nodup : S.Nodup := dedupNat_nodup _
  -- Step 1: Rewrite LHS as double sum over `S`
  have hLHS_eq :
      sumMapR (range1 N) (fun n => RealLogField.log (ofNatR (R := R) (lucasPrimPart P Q k n))) =
      sumMapR S (fun p =>
        ofNatR (((range1 N).filter (fun n => decide (p ∈ lucasPrimPrimes P Q k n))).length) *
        RealLogField.log (ofNatR p)) := by
    have hinner : ∀ n ∈ range1 N,
        RealLogField.log (ofNatR (R := R) (lucasPrimPart P Q k n)) =
        sumMapR (S.filter (fun p => decide (p ∈ lucasPrimPrimes P Q k n))) (fun p => RealLogField.log (ofNatR p)) := by
      intro n hn_mem
      have ⟨hn1, _⟩ := mem_range1_iff.mp hn_mem
      have hkn_pos : k * n ≥ 1 := Nat.mul_pos (by omega) (by omega)
      have hN_pos' : lucasN P Q (k * n) > 0 := by have := lucasN_ge_three hP hQ hΔ hkn_pos; omega
      unfold lucasPrimPart
      rw [log_listProd (fun p hp => by
        unfold lucasPrimPrimes at hp
        rw [List.mem_filter, mem_primeDivisors_iff (unitaryPart_pos hN_pos')] at hp
        have := hp.1.1.1; omega)]
      apply sumMapR_eq_of_nodup_perm _ (lucasPrimPrimes_nodup hP hQ hΔ hk hn1) (nodup_filter _ hS_nodup)
      intro p
      rw [List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hp_in
        refine ⟨?_, hp_in⟩
        rw [mem_dedupNat_iff, List.mem_flatMap]
        exact ⟨n, hn_mem, hp_in⟩
      · exact And.right
    have heq1 : sumMapR (range1 N) (fun n => RealLogField.log (ofNatR (R := R) (lucasPrimPart P Q k n))) =
                sumMapR (range1 N) (fun n => sumMapR (S.filter (fun p => decide (p ∈ lucasPrimPrimes P Q k n)))
                  (fun p => RealLogField.log (ofNatR p))) := by
      apply RealLogField.le_antisymm
      · exact sumMapR_le (fun n hn => by rw [hinner n hn]; exact RealLogField.le_refl _)
      · exact sumMapR_le (fun n hn => by rw [hinner n hn]; exact RealLogField.le_refl _)
    rw [heq1]
    exact sumMapR_double_swap (range1 N) S (fun n p => decide (p ∈ lucasPrimPrimes P Q k n))
      (fun p => RealLogField.log (ofNatR p))
  -- Step 2: Every `p ∈ S` is counted in `W_{P,Q}(X; 4k)`, so `S.length ≤ nonLucasWieferichCount P Q X (4 * k)`!
  have hS_props : ∀ p ∈ S,
      IsPrime p ∧ p ≠ 2 ∧ ¬ ((p : Int) ∣ lucasDelta P Q) ∧
      4 ∣ rankApp P Q p ∧ k ∣ (rankApp P Q p / 4) ∧
      isNonLucasWieferichAP P Q (4 * k) p = true ∧
      p ≤ RealLogField.natFloor X ∧
      ∃ n : Nat, 1 ≤ n ∧ n ≤ N ∧ (rankApp P Q p / 4 / k) ∣ n ∧ (n / (rankApp P Q p / 4 / k)) % 2 = 1 := by
    intro p hpS
    rw [mem_dedupNat_iff, List.mem_flatMap] at hpS
    rcases hpS with ⟨n, hn_mem, hp_in⟩
    have ⟨hn1, hnN⟩ := mem_range1_iff.mp hn_mem
    have hkn_pos : k * n ≥ 1 := Nat.mul_pos (by omega) (by omega)
    have hN_pos' : lucasN P Q (k * n) > 0 := by have := lucasN_ge_three hP hQ hΔ hkn_pos; omega
    unfold lucasPrimPrimes at hp_in
    rw [List.mem_filter, mem_primeDivisors_iff (unitaryPart_pos hN_pos'), decide_eq_true_eq] at hp_in
    rcases hp_in with ⟨⟨hp, hpu⟩, hkt⟩
    have ⟨hp_ne2, hp_not_Δ, hpV, hp2V⟩ := exact_dvd_V2m_of_dvd_unitary_N hP hQ hΔ hkn_pos hp hpu
    have hcrit := non_lucas_wieferich_of_exact_dvd_V2k hQ hp hp_ne2 hp_not_Δ hpV hp2V
    have h4k_dvd := hcrit.2.2.2.2 k hkt
    have hp_not_2Δ : ¬ (p ∣ 2 * (lucasDelta P Q).natAbs) := fun h => by
      rcases hp.dvd_mul h with h2 | hΔd
      · rcases isPrime_two.2 p h2 with h1' | h2'
        · have := hp.1; omega
        · exact hp_ne2 h2'
      · exact hp_not_Δ (Int.ofNat_dvd_left.mpr hΔd)
    have his : isNonLucasWieferichAP P Q (4 * k) p = true := by
      unfold isNonLucasWieferichAP
      simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_iff]
      exact ⟨⟨⟨hp, hp_not_2Δ⟩, hcrit.2.2.2.1.2⟩, h4k_dvd⟩
    -- `p ≤ V_{2kn} ≤ V_{2kN} < X`, so `p ≤ natFloor X`!
    have hp_le_V : (p : Int) ≤ lucasV P Q (2 * (k * n)) := by
      have hVpos := lucasV_even_pos hP hQ hΔ (k * n)
      exact Int.le_of_dvd hVpos hpV
    have hV_le_VN : lucasV P Q (2 * (k * n)) ≤ lucasV P Q (2 * k * N) := by
      have heq : 2 * k * N = 2 * (k * N) := Nat.mul_assoc 2 k N
      rw [heq]; exact lucasV_even_mono hP hQ hΔ (Nat.mul_le_mul_left k hnN)
    have hp_lt_X : ofNatR (R := R) p < X :=
      lt_of_le_of_lt' (ofIntR_le (Int.le_trans hp_le_V hV_le_VN)) hV2kN_lt_X
    have hp_le_fl : p ≤ RealLogField.natFloor X :=
      (le_natFloor_iff hX_nn p).mpr (le_of_lt' hp_lt_X)
    -- Express `t_p = k * s` where `s = t_p / k ≥ 1`!
    have ⟨h4a, htk_n, hodd_kn⟩ := hcrit.2.2.1
    let t := rankApp P Q p / 4
    let s := t / k
    have ht_eq : k * s = t := Nat.mul_div_cancel' hkt
    have hs_dvd_n : s ∣ n := by
      have h1 : k * s ∣ k * n := by rwa [ht_eq]
      exact (Nat.mul_dvd_mul_iff_left (by omega)).mp h1
    have hdiv_eq : n / s = (k * n) / t := by
      rw [← ht_eq, Nat.mul_div_mul_left n s (by omega)]
    exact ⟨hp, hp_ne2, hp_not_Δ, h4a, hkt, his, hp_le_fl, n, hn1, hnN, hs_dvd_n, by rwa [hdiv_eq]⟩
  have hS_len_le : S.length ≤ nonLucasWieferichCount P Q X (4 * k) := by
    unfold nonLucasWieferichCount
    apply nodup_length_le_of_subset hS_nodup
    intro p hpS
    have hpr := hS_props p hpS
    rw [List.mem_filter, List.mem_range]
    exact ⟨Nat.lt_succ_of_le hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.1⟩
  -- Step 3: Apply `sumMapR_le_at_most_one_exc` with `M = 2 k N log α` and `E = α^{-4kN}`!
  let M : R := ofNatR (2 * k * N) * RealLogField.log α
  let E : R := RealLogField.inv (powR α (4 * k * N))
  have hE_nn : (0 : R) ≤ E := le_of_lt' (inv_pos' (powR_pos hα_pos _))
  -- Helper: bound the occurrence count `c_p` of `p ∈ S` by the count of odd multiples of `s = t_p / k` in `[1, N]`:
  have hcount_le : ∀ p ∈ S,
      ((range1 N).filter (fun n => decide (p ∈ lucasPrimPrimes P Q k n))).length ≤
      ((range1 N).filter (fun n => decide ((rankApp P Q p / 4 / k) ∣ n ∧ (n / (rankApp P Q p / 4 / k)) % 2 = 1))).length := by
    intro p hpS
    have hpr := hS_props p hpS
    have ⟨hp, hp_ne2, hp_not_Δ, h4a, hkt, _, _, _⟩ := hpr
    apply nodup_length_le_of_subset (nodup_filter _ (range1_nodup N))
    intro n hn
    rw [List.mem_filter, decide_eq_true_eq] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have ⟨hn1, _⟩ := mem_range1_iff.mp hn.1
    have hkn_pos : k * n ≥ 1 := Nat.mul_pos hk hn1
    have hN_pos' : lucasN P Q (k * n) > 0 := by have := lucasN_ge_three hP hQ hΔ hkn_pos; omega
    have hmem := hn.2
    unfold lucasPrimPrimes at hmem
    rw [List.mem_filter, mem_primeDivisors_iff (unitaryPart_pos hN_pos'), decide_eq_true_eq] at hmem
    have ⟨_, _, hpV, _⟩ := exact_dvd_V2m_of_dvd_unitary_N hP hQ hΔ hkn_pos hp hmem.1.2
    have ⟨_, htk_n, hodd_kn⟩ := (prime_dvd_lucasV_even_iff hQ hp hp_ne2 hp_not_Δ).mp hpV
    let t := rankApp P Q p / 4
    let s := t / k
    have ht_eq : k * s = t := Nat.mul_div_cancel' hkt
    have hks : k * s ∣ k * n := by rwa [ht_eq]
    have hs_dvd : s ∣ n := (Nat.mul_dvd_mul_iff_left hk).mp hks
    have hdiv_eq : n / s = (k * n) / t := by rw [← ht_eq, Nat.mul_div_mul_left n s (by omega)]
    exact ⟨hs_dvd, by rwa [hdiv_eq]⟩
  -- Helper: `p ∣ V_{2ks}` for every `p ∈ S`!
  have hp_dvd_V2ks : ∀ p ∈ S,
      (p : Int) ∣ lucasV P Q (2 * (k * (rankApp P Q p / 4 / k))) := by
    intro p hpS
    have ⟨hp, hp_ne2, hp_not_Δ, h4a, hkt, _, _, _⟩ := hS_props p hpS
    have ht_eq : k * (rankApp P Q p / 4 / k) = rankApp P Q p / 4 := Nat.mul_div_cancel' hkt
    have ht_pos : rankApp P Q p / 4 ≥ 1 := by
      have ha1 := (rankApp_spec hQ hp hp_ne2 hp_not_Δ).1
      exact Nat.div_pos (Nat.le_of_dvd (by omega) h4a) (by decide)
    rw [ht_eq]
    exact (prime_dvd_lucasV_even_iff hQ hp hp_ne2 hp_not_Δ).mpr
      ⟨h4a, Nat.dvd_refl _, by rw [Nat.div_self ht_pos]⟩
  -- Now prove the 3-case bound for every `p ∈ S`!
  have hsum_S : sumMapR S (fun p =>
      ofNatR (((range1 N).filter (fun n => decide (p ∈ lucasPrimPrimes P Q k n))).length) *
      RealLogField.log (ofNatR p)) ≤ ofNatR S.length * M + E := by
    apply sumMapR_le_at_most_one_exc hS_nodup hE_nn
    intro p hpS
    have ⟨hp, hp_ne2, hp_not_Δ, h4a, hkt, _, _, n0, hn0_1, hn0_N, hs_dvd_n0, hodd_n0⟩ := hS_props p hpS
    let s := rankApp P Q p / 4 / k
    have ht_eq : k * s = rankApp P Q p / 4 := Nat.mul_div_cancel' hkt
    have ht_pos : rankApp P Q p / 4 ≥ 1 := by
      have ha1 := (rankApp_spec hQ hp hp_ne2 hp_not_Δ).1
      exact Nat.div_pos (Nat.le_of_dvd (by omega) h4a) (by decide)
    have hs_pos : s ≥ 1 := by
      by_cases h : s ≥ 1
      · exact h
      · exfalso
        have h0 : s = 0 := Nat.eq_zero_of_not_pos h
        rw [h0, Nat.mul_zero] at ht_eq
        omega
    have hs_le_N : s ≤ N := Nat.le_trans (Nat.le_of_dvd (by omega) hs_dvd_n0) hn0_N
    let cp := ((range1 N).filter (fun n => decide (p ∈ lucasPrimPrimes P Q k n))).length
    let mp := ((range1 N).filter (fun n => decide (s ∣ n ∧ (n / s) % 2 = 1))).length
    have hcp_le_mp : cp ≤ mp := hcount_le p hpS
    have hmp_pos : mp ≥ 1 := by
      have hmem : n0 ∈ (range1 N).filter (fun n => decide (s ∣ n ∧ (n / s) % 2 = 1)) := by
        rw [List.mem_filter, mem_range1_iff, decide_eq_true_eq]
        exact ⟨⟨hn0_1, hn0_N⟩, hs_dvd_n0, hodd_n0⟩
      show ((range1 N).filter (fun n => decide (s ∣ n ∧ (n / s) % 2 = 1))).length ≥ 1
      cases hf : (range1 N).filter (fun n => decide (s ∣ n ∧ (n / s) % 2 = 1)) with
      | nil => rw [hf] at hmem; cases hmem
      | cons _ _ => simp
    have hlogp_nn : (0 : R) ≤ RealLogField.log (ofNatR p) := log_nonneg_nat (by have := hp.1; omega)
    have hcp_mul_le : ofNatR (R := R) cp * RealLogField.log (ofNatR p) ≤
                      ofNatR mp * RealLogField.log (ofNatR p) :=
      mul_le_mul_of_nonneg_right' hlogp_nn (ofNatR_le hcp_le_mp)
    have hp_le_Vks : (p : Int) ≤ lucasV P Q (2 * (k * s)) :=
      Int.le_of_dvd (lucasV_even_pos hP hQ hΔ (k * s)) (hp_dvd_V2ks p hpS)
    have hlogp_le_Vks : RealLogField.log (ofNatR (R := R) p) ≤
                        ofNatR (2 * (k * s)) * RealLogField.log α + RealLogField.inv (powR α (4 * (k * s))) := by
      have h1 : RealLogField.log (ofNatR (R := R) p) ≤ RealLogField.log (ofIntR (lucasV P Q (2 * (k * s)))) :=
        RealLogField.log_mono (ofNatR_pos (by have := hp.1; omega)) (ofIntR_le hp_le_Vks)
      exact RealLogField.le_trans h1 (log_lucasV_even_bounds hP hQ hΔ (Nat.mul_pos (by omega) (by omega))).2
    -- Split into the THREE cases of Lemma 3.2!
    by_cases hmp2 : mp ≥ 2
    · -- **CASE 1: `m_p ≥ 2`** (holds EVEN at `s = 1`, including `p = 3`!)
      left
      have hodd_bd : (2 * mp - 1) * s ≤ N := odd_mult_count_bound hs_pos hmp_pos
      have h3m_le : 3 * mp ≤ 2 * (2 * mp - 1) := by omega
      have h3ms_le : 3 * (mp * s) ≤ 2 * N := by
        have h1 : 3 * (mp * s) = (3 * mp) * s := by rw [Nat.mul_assoc]
        have h2 : (3 * mp) * s ≤ (2 * (2 * mp - 1)) * s := Nat.mul_le_mul_right s h3m_le
        have h3 : (2 * (2 * mp - 1)) * s = 2 * ((2 * mp - 1) * s) := by rw [Nat.mul_assoc]
        have h4 : 2 * ((2 * mp - 1) * s) ≤ 2 * N := Nat.mul_le_mul_left 2 hodd_bd
        omega
      have h3m_le_2N : 3 * mp ≤ 2 * N := by
        have : mp ≤ mp * s := Nat.le_mul_of_pos_right mp (by omega)
        omega
      -- `α^{-4ks} ≤ φ^{-4} < log φ ≤ k log α`:
      have hinv_le_φ4 : RealLogField.inv (powR α (4 * (k * s))) ≤ RealLogField.inv (powR (phiR (R := R)) 4) := by
        have hpow_ge : powR (phiR (R := R)) 4 ≤ powR α (4 * (k * s)) := by
          have h4_le : 4 ≤ 4 * (k * s) := by have : k * s ≥ 1 := Nat.mul_pos (by omega) (by omega); omega
          exact RealLogField.le_trans (powR_mono_exp (le_of_lt' phiR_gt_one) h4_le)
            (powR_mono_base (le_of_lt' (lt_trans' RealLogField.zero_lt_one phiR_gt_one)) hα_ge_φ _)
        exact inv_anti_pos (powR_pos (lt_trans' RealLogField.zero_lt_one phiR_gt_one) 4) hpow_ge
      have hinv_le_klogα : RealLogField.inv (powR α (4 * (k * s))) ≤ ofNatR k * RealLogField.log α := by
        have h1 : RealLogField.inv (powR α (4 * (k * s))) ≤ RealLogField.log α :=
          RealLogField.le_trans hinv_le_φ4 (RealLogField.le_trans (le_of_lt' phiR_inv4_lt_log_phiR) hlogφ_le_logα)
        have h2 : RealLogField.log α ≤ ofNatR k * RealLogField.log α := by
          have h := mul_le_mul_of_nonneg_right' (le_of_lt' hlogα_pos) (ofNatR_le hk)
          rwa [ofNatR_one, RealLogField.one_mul] at h
        exact RealLogField.le_trans h1 h2
      -- Multiply `ofNatR 3` through `mp * log p ≤ mp * (2 k s log α + k log α)`:
      have hstep : ofNatR (R := R) 3 * (ofNatR mp * RealLogField.log (ofNatR p)) ≤ ofNatR 3 * M := by
        have h1 : ofNatR (R := R) mp * RealLogField.log (ofNatR p) ≤
                  ofNatR mp * (ofNatR (2 * (k * s)) * RealLogField.log α + ofNatR k * RealLogField.log α) :=
          mul_le_mul_of_nonneg_left' (ofNatR_nonneg mp)
            (RealLogField.le_trans hlogp_le_Vks (RealLogField.add_le_add_left hinv_le_klogα _))
        have h2 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg 3) h1
        have hRHS_expand :
            ofNatR (R := R) 3 * (ofNatR mp * (ofNatR (2 * (k * s)) * RealLogField.log α + ofNatR k * RealLogField.log α)) =
            ofNatR (2 * (3 * (mp * s)) * k + 3 * mp * k) * RealLogField.log α := by
          rw [RealLogField.left_distrib (ofNatR mp), RealLogField.left_distrib (ofNatR 3),
              ofNatR_add, right_distrib']
          congr 1
          · repeat rw [ofNatR_mul]
            ac_rfl
          · repeat rw [ofNatR_mul]
            ac_rfl
        rw [hRHS_expand] at h2
        have hcoeff_le : 2 * (3 * (mp * s)) * k + 3 * mp * k ≤ 3 * (2 * k * N) := by
          have hA : 2 * (3 * (mp * s)) * k ≤ 2 * (2 * N) * k :=
            Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 h3ms_le)
          have hB : 3 * mp * k ≤ 2 * N * k := Nat.mul_le_mul_right k h3m_le_2N
          have hC : 2 * (2 * N) * k + 2 * N * k = 3 * (2 * k * N) := by grind
          omega
        have h3M : ofNatR (R := R) 3 * M = ofNatR (3 * (2 * k * N)) * RealLogField.log α := by
          show ofNatR 3 * (ofNatR (2 * k * N) * RealLogField.log α) = _
          rw [← RealLogField.mul_assoc, ← ofNatR_mul]
        rw [h3M]
        exact RealLogField.le_trans h2 (mul_le_mul_of_nonneg_right' (le_of_lt' hlogα_pos) (ofNatR_le hcoeff_le))
      exact RealLogField.le_trans hcp_mul_le (cancel_pos_left (ofNatR_pos (by decide : 3 > 0)) hstep)
    · -- Here `mp = 1` (so `cp ≤ 1`)!
      have hmp1 : mp = 1 := by omega
      have hcp_le1 : ofNatR (R := R) cp * RealLogField.log (ofNatR p) ≤ RealLogField.log (ofNatR p) := by
        rw [hmp1, ofNatR_one, RealLogField.one_mul] at hcp_mul_le; exact hcp_mul_le
      by_cases hs_lt : s ≤ N - 1
      · -- **CASE 2: `m_p = 1` and `s ≤ N - 1`** (`p ≤ V_{2k(N-1)} < α^{2k(N-1)} + 1 < α^{2kN}`)
        left
        have hV_le : lucasV P Q (2 * (k * s)) ≤ lucasV P Q (2 * (k * (N - 1))) :=
          lucasV_even_mono hP hQ hΔ (Nat.mul_le_mul_left k hs_lt)
        have hV_lt : ofIntR (R := R) (lucasV P Q (2 * (k * (N - 1)))) < powR α (2 * (k * N)) := by
          have hα2k_sub : (1 : R) < powR α (2 * k) - 1 := by
            have hge : powR (phiR (R := R)) 2 ≤ powR α (2 * k) :=
              RealLogField.le_trans (powR_mono_exp (le_of_lt' phiR_gt_one) (by omega : 2 ≤ 2 * k))
                (powR_mono_base (le_of_lt' (lt_trans' RealLogField.zero_lt_one phiR_gt_one)) hα_ge_φ _)
            exact lt_of_lt_of_le' phiR_sq_sub_one_gt_one (sub_le_sub' hge (RealLogField.le_refl 1))
          have hprev_ge1 : (1 : R) ≤ powR α (2 * (k * (N - 1))) := powR_ge_one (le_of_lt' hα_gt1) _
          have hgap : (1 : R) < powR α (2 * (k * (N - 1))) * (powR α (2 * k) - 1) := by
            have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (lt_trans' RealLogField.zero_lt_one hα2k_sub)) hprev_ge1
            rw [RealLogField.one_mul] at h1
            exact lt_of_lt_of_le' hα2k_sub h1
          have hexp_eq : powR α (2 * (k * (N - 1))) + powR α (2 * (k * (N - 1))) * (powR α (2 * k) - 1) =
                         powR α (2 * (k * N)) := by
            rw [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg', mul_one',
                ← powR_add]
            have hidx : 2 * (k * (N - 1)) + 2 * k = 2 * (k * N) := by
              have : k * (N - 1) + k = k * N := by
                rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k (by omega))]
              omega
            rw [hidx]
            have e : powR α (2 * (k * (N - 1))) + (powR α (2 * (k * N)) + -powR α (2 * (k * (N - 1)))) =
                     powR α (2 * (k * N)) + (powR α (2 * (k * (N - 1))) + -powR α (2 * (k * (N - 1)))) := by ac_rfl
            rw [e, RealLogField.add_neg_cancel, add_zero']
          have hadd1 : powR α (2 * (k * (N - 1))) + 1 < powR α (2 * (k * N)) := by
            rw [← hexp_eq]; exact add_lt_add_left' hgap _
          by_cases hN1 : N - 1 = 0
          · -- If `N = 1`, `s ≤ 0` contradicts `s ≥ 1`!
            omega
          · exact lt_trans' (lucasV_even_bounds hP hQ hΔ (Nat.mul_pos (by omega) (by omega))).2 hadd1
        have hp_lt_pow : ofNatR (R := R) p < powR α (2 * k * N) := by
          have heq : 2 * k * N = 2 * (k * N) := Nat.mul_assoc 2 k N
          rw [heq]
          exact lt_of_le_of_lt' (ofIntR_le (Int.le_trans hp_le_Vks hV_le)) hV_lt
        have hlogp_lt_M : RealLogField.log (ofNatR (R := R) p) ≤ M := by
          have h := RealLogField.log_mono (ofNatR_pos (by have := hp.1; omega)) (le_of_lt' hp_lt_pow)
          rwa [log_powR hα_pos (2 * k * N)] at h
        exact RealLogField.le_trans hcp_le1 hlogp_lt_M
      · -- **CASE 3: `m_p = 1` and `s = N`** (at most ONE prime `p ∣ V_{2kN}` can exceed `α^{2kN}`!)
        have hs_eq_N : s = N := by omega
        by_cases hp_le_pow : ofNatR (R := R) p ≤ powR α (2 * k * N)
        · left
          have hlogp_le : RealLogField.log (ofNatR (R := R) p) ≤ M := by
            have h := RealLogField.log_mono (ofNatR_pos (by have := hp.1; omega)) hp_le_pow
            rwa [log_powR hα_pos (2 * k * N)] at h
          exact RealLogField.le_trans hcp_le1 hlogp_le
        · right
          have hle_ME : ofNatR (R := R) cp * RealLogField.log (ofNatR p) ≤ M + E := by
            have hidx2 : 2 * (k * s) = 2 * k * N := by rw [hs_eq_N, Nat.mul_assoc]
            have hidx4 : 4 * (k * s) = 4 * k * N := by rw [hs_eq_N, Nat.mul_assoc]
            rw [hidx2, hidx4] at hlogp_le_Vks
            exact RealLogField.le_trans hcp_le1 hlogp_le_Vks
          refine ⟨hle_ME, ?_⟩
          -- Prove uniqueness: NO other prime `q ∈ S` can have `c_q * log q > M`!
          intro q hqS hq_gt_M
          -- If `q` also has `c_q * log q > M`, then `q` must ALSO be in Case 3 (`s_q = N`, `q > α^{2kN}`)!
          -- Wait: since `p, q ∣ V_{2kN}` and `p > α^{2kN}, q > α^{2kN}`, if `q ≠ p` then `p * q ∣ V_{2kN}`
          -- gives `V_{2kN} ≥ p * q > α^{4kN} > α^{2kN} + 1 > V_{2kN}`, contradiction!!
          have hp_gt_pow : powR α (2 * k * N) < ofNatR (R := R) p := by
            rcases RealLogField.le_total (ofNatR p) (powR α (2 * k * N)) with h1 | h2
            · exact absurd h1 hp_le_pow
            · rw [RealLogField.lt_iff_le_not_le]; exact ⟨h2, hp_le_pow⟩
          have ⟨hq, hq_ne2, hq_not_Δ, h4aq, hktq, _, _, n1, hn1_1, hn1_N, hsq_dvd_n1, hodd_n1⟩ := hS_props q hqS
          let sq := rankApp P Q q / 4 / k
          have htq_eq : k * sq = rankApp P Q q / 4 := Nat.mul_div_cancel' hktq
          have htq_pos : rankApp P Q q / 4 ≥ 1 := by
            have ha1 := (rankApp_spec hQ hq hq_ne2 hq_not_Δ).1
            exact Nat.div_pos (Nat.le_of_dvd (by omega) h4aq) (by decide)
          have hsq_pos : sq ≥ 1 := by
            by_cases h : sq ≥ 1
            · exact h
            · exfalso
              have h0 : sq = 0 := Nat.eq_zero_of_not_pos h
              rw [h0, Nat.mul_zero] at htq_eq
              omega
          have hsq_le_N : sq ≤ N := Nat.le_trans (Nat.le_of_dvd (by omega) hsq_dvd_n1) hn1_N
          have hq_dvd_V : (q : Int) ∣ lucasV P Q (2 * (k * sq)) := hp_dvd_V2ks q hqS
          -- First show `q` MUST satisfy `sq = N` and `q > α^{2kN}` (otherwise `c_q * log q ≤ M`!):
          have hq_gt_pow : powR α (2 * k * N) < ofNatR (R := R) q ∧ sq = N := by
            let cq := ((range1 N).filter (fun n => decide (q ∈ lucasPrimPrimes P Q k n))).length
            let mq := ((range1 N).filter (fun n => decide (sq ∣ n ∧ (n / sq) % 2 = 1))).length
            have hcq_le_mq : cq ≤ mq := hcount_le q hqS
            have hmq_pos : mq ≥ 1 := by
              have hmem : n1 ∈ (range1 N).filter (fun n => decide (sq ∣ n ∧ (n / sq) % 2 = 1)) := by
                rw [List.mem_filter, mem_range1_iff, decide_eq_true_eq]
                exact ⟨⟨hn1_1, hn1_N⟩, hsq_dvd_n1, hodd_n1⟩
              show ((range1 N).filter (fun n => decide (sq ∣ n ∧ (n / sq) % 2 = 1))).length ≥ 1
              cases hf : (range1 N).filter (fun n => decide (sq ∣ n ∧ (n / sq) % 2 = 1)) with
              | nil => rw [hf] at hmem; cases hmem
              | cons _ _ => simp
            have hlogq_nn : (0 : R) ≤ RealLogField.log (ofNatR q) := log_nonneg_nat (by have := hq.1; omega)
            have hcq_mul_le : ofNatR (R := R) cq * RealLogField.log (ofNatR q) ≤
                              ofNatR mq * RealLogField.log (ofNatR q) :=
              mul_le_mul_of_nonneg_right' hlogq_nn (ofNatR_le hcq_le_mq)
            have hq_le_V : (q : Int) ≤ lucasV P Q (2 * (k * sq)) :=
              Int.le_of_dvd (lucasV_even_pos hP hQ hΔ (k * sq)) hq_dvd_V
            have hlogq_le_V : RealLogField.log (ofNatR (R := R) q) ≤
                              ofNatR (2 * (k * sq)) * RealLogField.log α + RealLogField.inv (powR α (4 * (k * sq))) :=
              RealLogField.le_trans
                (RealLogField.log_mono (ofNatR_pos (by have := hq.1; omega)) (ofIntR_le hq_le_V))
                (log_lucasV_even_bounds hP hQ hΔ (Nat.mul_pos (by omega) (by omega))).2
            have hmq1 : mq = 1 := by
              by_cases hmq2 : mq ≥ 2
              · exfalso; apply hq_gt_M
                have hodd_bd := odd_mult_count_bound hsq_pos hmq_pos
                have h3m_le : 3 * mq ≤ 2 * (2 * mq - 1) := by omega
                have h3ms_le : 3 * (mq * sq) ≤ 2 * N := by
                  have h1 : 3 * (mq * sq) = (3 * mq) * sq := by rw [Nat.mul_assoc]
                  have h2 : (3 * mq) * sq ≤ (2 * (2 * mq - 1)) * sq := Nat.mul_le_mul_right sq h3m_le
                  have h3 : (2 * (2 * mq - 1)) * sq = 2 * ((2 * mq - 1) * sq) := by rw [Nat.mul_assoc]
                  have h4 : 2 * ((2 * mq - 1) * sq) ≤ 2 * N := Nat.mul_le_mul_left 2 hodd_bd
                  omega
                have h3m_le_2N : 3 * mq ≤ 2 * N := by
                  have : mq ≤ mq * sq := Nat.le_mul_of_pos_right mq (by omega); omega
                have hinv_le_φ4 : RealLogField.inv (powR α (4 * (k * sq))) ≤ RealLogField.inv (powR (phiR (R := R)) 4) := by
                  have h4_le : 4 ≤ 4 * (k * sq) := by have : k * sq ≥ 1 := Nat.mul_pos (by omega) (by omega); omega
                  exact inv_anti_pos (powR_pos (lt_trans' RealLogField.zero_lt_one phiR_gt_one) 4)
                    (RealLogField.le_trans (powR_mono_exp (le_of_lt' phiR_gt_one) h4_le)
                      (powR_mono_base (le_of_lt' (lt_trans' RealLogField.zero_lt_one phiR_gt_one)) hα_ge_φ _))
                have hinv_le_klogα : RealLogField.inv (powR α (4 * (k * sq))) ≤ ofNatR k * RealLogField.log α :=
                  RealLogField.le_trans
                    (RealLogField.le_trans hinv_le_φ4 (RealLogField.le_trans (le_of_lt' phiR_inv4_lt_log_phiR) hlogφ_le_logα))
                    (by have h := mul_le_mul_of_nonneg_right' (le_of_lt' hlogα_pos) (ofNatR_le hk); rwa [ofNatR_one, RealLogField.one_mul] at h)
                have hstep : ofNatR (R := R) 3 * (ofNatR mq * RealLogField.log (ofNatR q)) ≤ ofNatR 3 * M := by
                  have h1 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg mq)
                    (RealLogField.le_trans hlogq_le_V (RealLogField.add_le_add_left hinv_le_klogα _))
                  have h2 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg 3) h1
                  have hRHS_expand :
                      ofNatR (R := R) 3 * (ofNatR mq * (ofNatR (2 * (k * sq)) * RealLogField.log α + ofNatR k * RealLogField.log α)) =
                      ofNatR (2 * (3 * (mq * sq)) * k + 3 * mq * k) * RealLogField.log α := by
                    rw [RealLogField.left_distrib (ofNatR mq), RealLogField.left_distrib (ofNatR 3),
                        ofNatR_add, right_distrib']
                    congr 1
                    · repeat rw [ofNatR_mul]
                      ac_rfl
                    · repeat rw [ofNatR_mul]
                      ac_rfl
                  rw [hRHS_expand] at h2
                  have hcoeff_le : 2 * (3 * (mq * sq)) * k + 3 * mq * k ≤ 3 * (2 * k * N) := by
                    have hA : 2 * (3 * (mq * sq)) * k ≤ 2 * (2 * N) * k :=
                      Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 h3ms_le)
                    have hB : 3 * mq * k ≤ 2 * N * k := Nat.mul_le_mul_right k h3m_le_2N
                    have hC : 2 * (2 * N) * k + 2 * N * k = 3 * (2 * k * N) := by grind
                    omega
                  have h3M : ofNatR (R := R) 3 * M = ofNatR (3 * (2 * k * N)) * RealLogField.log α := by
                    show ofNatR 3 * (ofNatR (2 * k * N) * RealLogField.log α) = _
                    rw [← RealLogField.mul_assoc, ← ofNatR_mul]
                  rw [h3M]
                  exact RealLogField.le_trans h2 (mul_le_mul_of_nonneg_right' (le_of_lt' hlogα_pos) (ofNatR_le hcoeff_le))
                exact RealLogField.le_trans hcq_mul_le (cancel_pos_left (ofNatR_pos (by decide : 3 > 0)) hstep)
              · omega
            have hcq_le1 : ofNatR (R := R) cq * RealLogField.log (ofNatR q) ≤ RealLogField.log (ofNatR q) := by
              rw [hmq1, ofNatR_one, RealLogField.one_mul] at hcq_mul_le; exact hcq_mul_le
            have hsq_eq_N : sq = N := by
              by_cases hlt : sq ≤ N - 1
              · exfalso; apply hq_gt_M
                have hV_le := lucasV_even_mono hP hQ hΔ (Nat.mul_le_mul_left k hlt)
                have hα2k_sub : (1 : R) < powR α (2 * k) - 1 := by
                  have hge : powR (phiR (R := R)) 2 ≤ powR α (2 * k) :=
                    RealLogField.le_trans (powR_mono_exp (le_of_lt' phiR_gt_one) (by omega : 2 ≤ 2 * k))
                      (powR_mono_base (le_of_lt' (lt_trans' RealLogField.zero_lt_one phiR_gt_one)) hα_ge_φ _)
                  exact lt_of_lt_of_le' phiR_sq_sub_one_gt_one (sub_le_sub' hge (RealLogField.le_refl 1))
                have hprev_ge1 : (1 : R) ≤ powR α (2 * (k * (N - 1))) := powR_ge_one (le_of_lt' hα_gt1) _
                have hgap : (1 : R) < powR α (2 * (k * (N - 1))) * (powR α (2 * k) - 1) := by
                  have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (lt_trans' RealLogField.zero_lt_one hα2k_sub)) hprev_ge1
                  rw [RealLogField.one_mul] at h1; exact lt_of_lt_of_le' hα2k_sub h1
                have hexp_eq : powR α (2 * (k * (N - 1))) + powR α (2 * (k * (N - 1))) * (powR α (2 * k) - 1) =
                               powR α (2 * (k * N)) := by
                  rw [RealLogField.sub_eq_add_neg, RealLogField.left_distrib, mul_neg', mul_one', ← powR_add]
                  have hidx : 2 * (k * (N - 1)) + 2 * k = 2 * (k * N) := by
                    have : k * (N - 1) + k = k * N := by
                      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k (by omega))]
                    omega
                  rw [hidx]
                  have e : powR α (2 * (k * (N - 1))) + (powR α (2 * (k * N)) + -powR α (2 * (k * (N - 1)))) =
                           powR α (2 * (k * N)) + (powR α (2 * (k * (N - 1))) + -powR α (2 * (k * (N - 1)))) := by ac_rfl
                  rw [e, RealLogField.add_neg_cancel, add_zero']
                have hadd1 : powR α (2 * (k * (N - 1))) + 1 < powR α (2 * (k * N)) := by
                  rw [← hexp_eq]; exact add_lt_add_left' hgap _
                have hV_lt : ofIntR (R := R) (lucasV P Q (2 * (k * (N - 1)))) < powR α (2 * k * N) := by
                  have heq : 2 * k * N = 2 * (k * N) := Nat.mul_assoc 2 k N
                  rw [heq]
                  exact lt_trans' (lucasV_even_bounds hP hQ hΔ (Nat.mul_pos hk (by omega))).2 hadd1
                have hq_le_pow : ofNatR (R := R) q ≤ powR α (2 * k * N) :=
                  le_of_lt' (lt_of_le_of_lt' (ofIntR_le (Int.le_trans hq_le_V hV_le)) hV_lt)
                have hlogq_le := RealLogField.log_mono (ofNatR_pos (by have := hq.1; omega)) hq_le_pow
                rw [log_powR hα_pos (2 * k * N)] at hlogq_le
                exact RealLogField.le_trans hcq_le1 hlogq_le
              · omega
            have hq_gt : powR α (2 * k * N) < ofNatR (R := R) q := by
              rcases RealLogField.le_total (ofNatR q) (powR α (2 * k * N)) with h1 | h2
              · exfalso; apply hq_gt_M
                have hlogq_le := RealLogField.log_mono (ofNatR_pos (by have := hq.1; omega)) h1
                rw [log_powR hα_pos (2 * k * N)] at hlogq_le
                exact RealLogField.le_trans hcq_le1 hlogq_le
              · rw [RealLogField.lt_iff_le_not_le]
                refine ⟨h2, fun hle => hq_gt_M ?_⟩
                have hlogq_le := RealLogField.log_mono (ofNatR_pos (by have := hq.1; omega)) hle
                rw [log_powR hα_pos (2 * k * N)] at hlogq_le
                exact RealLogField.le_trans hcq_le1 hlogq_le
            exact ⟨hq_gt, hsq_eq_N⟩
          -- Now deduce `q = p` from `p, q ∣ V_{2kN}` and `p, q > α^{2kN}`!
          by_cases hqp : q = p
          · exact hqp
          · exfalso
            have hp_V : p ∣ (lucasV P Q (2 * (k * N))).natAbs := by
              have h := hp_dvd_V2ks p hpS
              rw [show k * (rankApp P Q p / 4 / k) = k * N from by change k * s = k * N; rw [hs_eq_N]] at h
              exact Int.ofNat_dvd_left.mp h
            have hq_V : q ∣ (lucasV P Q (2 * (k * N))).natAbs := by
              have h := hq_dvd_V; rw [hq_gt_pow.2] at h
              exact Int.ofNat_dvd_left.mp h
            have hcop_pq : Nat.gcd p q = 1 := hp.coprime_of_ne hq (fun h => hqp h.symm)
            have hpq_V : p * q ∣ (lucasV P Q (2 * (k * N))).natAbs := by
              rcases hp_V with ⟨r, hr⟩
              have hqr : q ∣ r := by
                rw [hr] at hq_V
                exact nat_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop_pq) hq_V
              rcases hqr with ⟨u, hu⟩
              exact ⟨u, by rw [hr, hu, Nat.mul_assoc]⟩
            have hVpos : lucasV P Q (2 * (k * N)) > 0 := lucasV_even_pos hP hQ hΔ (k * N)
            have hpq_le_V : ofNatR (R := R) (p * q) ≤ ofIntR (lucasV P Q (2 * (k * N))) := by
              rw [← ofIntR_natAbs_of_nonneg (by omega)]
              exact ofNatR_le (Nat.le_of_dvd (by omega) hpq_V)
            have hV_lt_sq : ofIntR (R := R) (lucasV P Q (2 * (k * N))) < powR α (2 * k * N) * powR α (2 * k * N) := by
              have h1 := (lucasV_even_bounds (R := R) hP hQ hΔ (Nat.mul_pos hk hN_pos)).2
              have hidx : 2 * (k * N) = 2 * k * N := (Nat.mul_assoc 2 k N).symm
              rw [hidx] at h1
              have hpow_gt2 : ofNatR (R := R) 2 < powR α (2 * k * N) := by
                have hφ2_gt2 : ofNatR (R := R) 2 < powR (phiR (R := R)) 2 := by
                  have h := add_lt_add_right' (phiR_sq_sub_one_gt_one (R := R)) (1 : R)
                  rw [sub_add_cancel'] at h
                  have h2eq : (1 : R) + 1 = ofNatR 2 := by rw [← ofNatR_one, ← ofNatR_add]
                  rwa [h2eq] at h
                exact lt_of_lt_of_le' hφ2_gt2
                  (RealLogField.le_trans (powR_mono_exp (le_of_lt' phiR_gt_one) (by have hkn := Nat.mul_pos hk hN_pos; rw [Nat.mul_assoc]; omega))
                    (powR_mono_base (le_of_lt' (lt_trans' RealLogField.zero_lt_one phiR_gt_one)) hα_ge_φ _))
              have hpow_pos := powR_pos hα_pos (2 * k * N)
              have h1_lt : (1 : R) < powR α (2 * k * N) :=
                lt_trans' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hpow_gt2
              have hsum_lt : powR α (2 * k * N) + 1 < ofNatR 2 * powR α (2 * k * N) := by
                have h2eq : ofNatR (R := R) 2 * powR α (2 * k * N) = powR α (2 * k * N) + powR α (2 * k * N) := by
                  have e2 : ofNatR (R := R) 2 = 1 + 1 := by rw [← ofNatR_one, ← ofNatR_add]
                  rw [e2, right_distrib', RealLogField.one_mul]
                rw [h2eq]; exact add_lt_add_left' h1_lt _
              have h2_lt_sq : ofNatR (R := R) 2 * powR α (2 * k * N) < powR α (2 * k * N) * powR α (2 * k * N) :=
                mul_lt_mul_of_pos_right' hpow_pos hpow_gt2
              rw [hidx]; exact lt_trans' h1 (lt_trans' hsum_lt h2_lt_sq)
            have hsq_lt_pq : powR α (2 * k * N) * powR α (2 * k * N) < ofNatR (R := R) (p * q) := by
              rw [ofNatR_mul]
              have h1 := mul_lt_mul_of_pos_right' (powR_pos hα_pos (2 * k * N)) hp_gt_pow
              have h2 := mul_lt_mul_of_pos_left' (ofNatR_pos (n := p) (by have := hp.1; omega)) hq_gt_pow.1
              exact lt_trans' h1 h2
            exact not_le_of_lt (lt_trans' hV_lt_sq hsq_lt_pq) hpq_le_V
  -- Step 4: Replace `S.length` by `nonLucasWieferichCount P Q X (4 * k)`:
  rw [hLHS_eq]
  have hM_nn : (0 : R) ≤ M := RealLogField.mul_nonneg (ofNatR_nonneg _) (le_of_lt' hlogα_pos)
  exact RealLogField.le_trans hsum_S
    (add_le_add_right' (mul_le_mul_of_nonneg_right' hM_nn (ofNatR_le hS_len_le)) E)

-- ============================================================================
-- PART 6: GENUINE FORMAL PROOF OF BASE-`a` COUNTING LEMMA (FOR THEOREM 3A)
-- ============================================================================

/-- **Theorem 3A Counting Lemma (Exact Base-`a` Repetition-Bounded Counting):**
    For all `a ≥ 2`, odd `k ≥ 1`, `X ≥ 2`, and `N ≥ 1` with `k N log a ≤ log(X - 1)`:
    `∑_{n=1}^N log P_k(a^{2kn} - 1) ≤ (M_a(X; k, 1) + 1) * (k N log a)`! -/
theorem base_a_counting_upper_bound {R : Type} [RealLogField R]
    {a k : Nat} (ha : a ≥ 2) (hk : k ≥ 1) (hk_odd : k % 2 = 1)
    {X : R} (hX2 : ofNatR 2 ≤ X) {N : Nat} (hN_pos : N ≥ 1)
    (hN_le : ofNatR (k * N) * RealLogField.log (ofNatR (R := R) a) ≤ RealLogField.log (X - 1)) :
    sumMapR (range1 N) (fun n => RealLogField.log (ofNatR (R := R) (baseAPrimPart a k n))) ≤
    (ofNatR (nonWieferichAPCount a X k) + 1) * (ofNatR (k * N) * RealLogField.log (ofNatR a)) := by
  have ha_pos : (0 : R) < ofNatR a := ofNatR_pos (by omega)
  have hloga_pos : (0 : R) < RealLogField.log (ofNatR (R := R) a) :=
    log_pos_of_gt_one (by rw [← ofNatR_one]; exact ofNatR_lt (by omega))
  have hX1_pos : (0 : R) < X - 1 :=
    sub_pos_of_lt (lt_of_lt_of_le' (by rw [← ofNatR_one]; exact ofNatR_lt (by decide)) hX2)
  have hX_nn : (0 : R) ≤ X := le_of_lt' (lt_of_lt_of_le' (ofNatR_pos (by decide : 2 > 0)) hX2)
  -- `a^{kN} ≤ X - 1`, so `a^{kN} + 1 ≤ X`!
  have hakN_le : ofNatR (R := R) (a ^ (k * N)) ≤ X - 1 := by
    have he := RealLogField.exp_mono hN_le
    rw [← log_ofNatR_pow (by omega) (k * N),
        RealLogField.exp_log (ofNatR_pos (Nat.pow_pos (by omega))),
        RealLogField.exp_log hX1_pos] at he
    exact he
  have hakN1_le_X : ofNatR (R := R) (a ^ (k * N) + 1) ≤ X := by
    rw [ofNatR_add, ofNatR_one]
    have h := add_le_add_right' hakN_le (1 : R)
    rwa [sub_add_cancel'] at h
  -- Build nodup list `S` of all primitive primes appearing across `n = 1..N`:
  let S : List Nat := dedupNat ((range1 N).flatMap (fun n => baseAPrimPrimes a k n))
  have hS_nodup : S.Nodup := dedupNat_nodup _
  -- Step 1: Double-sum swap
  have hLHS_eq :
      sumMapR (range1 N) (fun n => RealLogField.log (ofNatR (R := R) (baseAPrimPart a k n))) =
      sumMapR S (fun p =>
        ofNatR (((range1 N).filter (fun n => decide (p ∈ baseAPrimPrimes a k n))).length) *
        RealLogField.log (ofNatR p)) := by
    have hinner : ∀ n ∈ range1 N,
        RealLogField.log (ofNatR (R := R) (baseAPrimPart a k n)) =
        sumMapR (S.filter (fun p => decide (p ∈ baseAPrimPrimes a k n))) (fun p => RealLogField.log (ofNatR p)) := by
      intro n hn_mem
      have ⟨hn1, _⟩ := mem_range1_iff.mp hn_mem
      have h2kn_pos : 2 * k * n ≥ 1 := Nat.mul_pos (Nat.mul_pos (by decide : 2 > 0) hk) hn1
      have hpow_ge2 : a ^ (2 * k * n) ≥ 2 := by
        have h1 : a ^ 1 ≤ a ^ (2 * k * n) := Nat.pow_le_pow_right (by omega) h2kn_pos
        rw [Nat.pow_one] at h1; omega
      unfold baseAPrimPart
      rw [log_listProd (fun p hp => by
        unfold baseAPrimPrimes at hp
        rw [List.mem_filter, mem_primeDivisors_iff (unitaryPart_pos (by omega))] at hp
        have := hp.1.1.1; omega)]
      have hnod_n : (baseAPrimPrimes a k n).Nodup :=
        nodup_filter _ (primeDivisors_nodup (unitaryPart_pos (by omega)))
      apply sumMapR_eq_of_nodup_perm _ hnod_n (nodup_filter _ hS_nodup)
      intro p
      rw [List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hp_in
        refine ⟨?_, hp_in⟩
        rw [mem_dedupNat_iff, List.mem_flatMap]
        exact ⟨n, hn_mem, hp_in⟩
      · exact And.right
    have heq1 : sumMapR (range1 N) (fun n => RealLogField.log (ofNatR (R := R) (baseAPrimPart a k n))) =
                sumMapR (range1 N) (fun n => sumMapR (S.filter (fun p => decide (p ∈ baseAPrimPrimes a k n)))
                  (fun p => RealLogField.log (ofNatR p))) := by
      apply RealLogField.le_antisymm
      · exact sumMapR_le (fun n hn => by rw [hinner n hn]; exact RealLogField.le_refl _)
      · exact sumMapR_le (fun n hn => by rw [hinner n hn]; exact RealLogField.le_refl _)
    rw [heq1]
    exact sumMapR_double_swap (range1 N) S (fun n p => decide (p ∈ baseAPrimPrimes a k n))
      (fun p => RealLogField.log (ofNatR p))
  -- Helper: `a^{2m} - 1 = (a^m - 1) * (a^m + 1)`
  have hdiff_sq : ∀ m : Nat, a ^ (2 * m) - 1 = (a ^ m - 1) * (a ^ m + 1) := by
    intro m
    have hge1 : a ^ m ≥ 1 := Nat.pow_pos (by omega)
    have h2 : a ^ (2 * m) = a ^ m * a ^ m := by
      rw [show 2 * m = m + m by omega, Nat.pow_add]
    rw [h2]
    have h1 : (a ^ m - 1) * (a ^ m + 1) + 1 = a ^ m * a ^ m := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      have hle : a ^ m + 1 ≤ a ^ m * a ^ m + a ^ m := by
        have : 1 ≤ a ^ m * a ^ m := Nat.mul_pos hge1 hge1; omega
      omega
    omega
  -- Step 2: Properties of every `p ∈ S` (`p ≤ X`, non-Wieferich, `p ≡ 1 (mod k)`, `k ∣ ord_p(a^2)`)
  have hS_props : ∀ p ∈ S,
      IsPrime p ∧ ¬ (p ∣ a) ∧ k ∣ multOrd (a * a) p ∧
      isNonWieferichAP a k p = true ∧ p ≤ RealLogField.natFloor X ∧
      (multOrd (a * a) p / k) ≥ 1 ∧ (multOrd (a * a) p / k) ≤ N := by
    intro p hpS
    rw [mem_dedupNat_iff, List.mem_flatMap] at hpS
    rcases hpS with ⟨n, hn_mem, hp_in⟩
    have ⟨hn1, hnN⟩ := mem_range1_iff.mp hn_mem
    have h2kn_pos : 2 * k * n ≥ 1 := Nat.mul_pos (Nat.mul_pos (by decide : 2 > 0) hk) hn1
    have hpow_ge2 : a ^ (2 * k * n) ≥ 2 := by
      have h1 : a ^ 1 ≤ a ^ (2 * k * n) := Nat.pow_le_pow_right (by omega) h2kn_pos
      rw [Nat.pow_one] at h1; omega
    unfold baseAPrimPrimes at hp_in
    rw [List.mem_filter, mem_primeDivisors_iff (unitaryPart_pos (by omega)), decide_eq_true_eq] at hp_in
    rcases hp_in with ⟨⟨hp, hpu⟩, hkd⟩
    have ⟨hp_dvd, hp2_nd⟩ := (prime_dvd_unitaryPart_iff (by omega) hp).mp hpu
    have ⟨hpa_nd, hnw⟩ := non_wieferich_of_exact_dvd ha hp h2kn_pos hp_dvd hp2_nd
    have hkd2 : k ∣ multOrd (a * a) p := (odd_dvd_multOrd_iff_sq (by omega) hp hpa_nd hk_odd).mp hkd
    have hk_pm1 : k ∣ (p - 1) := Nat.dvd_trans hkd (multOrd_dvd_p_sub_one (by omega) hp hpa_nd)
    have his : isNonWieferichAP a k p = true := by
      unfold isNonWieferichAP
      simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_iff]
      exact ⟨⟨⟨hp, hpa_nd⟩, hk_pm1⟩, hnw⟩
    -- `p ∣ a^{2kn} - 1 = (a^{kn} - 1)(a^{kn} + 1) ⇒ p ≤ a^{kn} + 1 ≤ a^{kN} + 1 ≤ X`!
    have hp_le_akn1 : p ≤ a ^ (k * n) + 1 := by
      rw [Nat.mul_assoc 2 k n, hdiff_sq] at hp_dvd
      rcases hp.dvd_mul hp_dvd with h1 | h2
      · have hkn_ge1 : k * n ≥ 1 := Nat.mul_pos hk hn1
        have hpos : a ^ (k * n) - 1 > 0 := by
          have h1' : a ^ 1 ≤ a ^ (k * n) := Nat.pow_le_pow_right (by omega) hkn_ge1
          rw [Nat.pow_one] at h1'; omega
        have := Nat.le_of_dvd hpos h1; omega
      · exact Nat.le_of_dvd (Nat.succ_pos _) h2
    have hp_le_akN1 : p ≤ a ^ (k * N) + 1 :=
      Nat.le_trans hp_le_akn1 (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k hnN)) 1)
    have hp_le_fl : p ≤ RealLogField.natFloor X :=
      (le_natFloor_iff hX_nn p).mpr (RealLogField.le_trans (ofNatR_le hp_le_akN1) hakN1_le_X)
    -- `s = ord_p(a^2) / k` satisfies `1 ≤ s ≤ N`!
    have ha2_ge1 : a * a ≥ 1 := Nat.mul_pos (by omega) (by omega)
    have hpa2_nd : ¬ (p ∣ a * a) := fun h => (hp.dvd_mul h).elim hpa_nd hpa_nd
    have hd2_ge1 := (multOrd_spec ha2_ge1 hp hpa2_nd).1
    have hd2_kn : multOrd (a * a) p ∣ k * n := by
      rw [← multOrd_dvd_iff ha2_ge1 hp hpa2_nd]
      have : (a * a) ^ (k * n) = a ^ (2 * k * n) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, (Nat.mul_assoc 2 k n).symm]
      rwa [this]
    have hs_eq : k * (multOrd (a * a) p / k) = multOrd (a * a) p := Nat.mul_div_cancel' hkd2
    have hs_pos : multOrd (a * a) p / k ≥ 1 := by
      by_cases h : multOrd (a * a) p / k ≥ 1
      · exact h
      · exfalso
        have h0 : multOrd (a * a) p / k = 0 := Nat.eq_zero_of_not_pos h
        rw [h0, Nat.mul_zero] at hs_eq
        omega
    have hks_dvd : k * (multOrd (a * a) p / k) ∣ k * n := by rwa [hs_eq]
    have hs_dvd_n : (multOrd (a * a) p / k) ∣ n := (Nat.mul_dvd_mul_iff_left hk).mp hks_dvd
    have hs_le_N : multOrd (a * a) p / k ≤ N := Nat.le_trans (Nat.le_of_dvd (by omega) hs_dvd_n) hnN
    exact ⟨hp, hpa_nd, hkd2, his, hp_le_fl, hs_pos, hs_le_N⟩
  have hS_len_le : S.length ≤ nonWieferichAPCount a X k := by
    unfold nonWieferichAPCount
    apply nodup_length_le_of_subset hS_nodup
    intro p hpS
    have hpr := hS_props p hpS
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, hpr.2.2.2.1⟩
  -- Step 3: Apply `sumMapR_le_inj_exc` over `K = range1 N` with `M = k N log a` and
  --   `E(s) = (if s = 1 then N * log(3/2) else (N / 2) * 2^{-s})`!
  let M : R := ofNatR (k * N) * RealLogField.log (ofNatR a)
  let E : Nat → R := fun s =>
    if s = 1 then ofNatR N * RealLogField.ofQ LOG32_Q_hi
    else ofNatR N * (RealLogField.ofQ (Q.frac 1 2) * RealLogField.inv (ofNatR (2 ^ s)))
  have hEnn : ∀ s ∈ range1 N, (0 : R) ≤ E s := by
    intro s _
    show 0 ≤ if s = 1 then _ else _
    split
    · exact RealLogField.mul_nonneg (ofNatR_nonneg N) (ofQ_nonneg (by decide))
    · exact RealLogField.mul_nonneg (ofNatR_nonneg N)
        (RealLogField.mul_nonneg (ofQ_nonneg (by decide))
          (le_of_lt' (inv_pos' (ofNatR_pos (Nat.pow_pos (by decide))))))
  -- Bound `∑_{s=1}^N E(s) ≤ k N log a = M`:
  have hsumE_le_M : sumMapR (range1 N) E ≤ M := by
    have h1' : sumMapR (range1 N) E ≤
        ofNatR N * RealLogField.ofQ LOG32_Q_hi +
        ofNatR N * (RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.frac 1 2)) := by
      have hsplit : ∀ m : Nat, m ≥ 1 →
          sumMapR (range1 m) E =
          ofNatR N * RealLogField.ofQ LOG32_Q_hi +
          ofNatR N * (RealLogField.ofQ (Q.frac 1 2) *
            sumMapR ((range1 m).filter (fun s => decide (s ≥ 2))) (fun s => RealLogField.inv (ofNatR (2 ^ s)))) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ih =>
          cases m' with
          | zero =>
            have hr1 : range1 1 = [1] := rfl
            rw [hr1, sumMapR_cons, sumMapR_nil, add_zero']
            have hf : ([1].filter (fun s => decide (s ≥ 2))) = [] := by decide
            rw [hf, sumMapR_nil, mul_zero', mul_zero', add_zero']
            rfl
          | succ k' =>
            rw [range1_succ, sumMapR_append, ih (by omega), List.filter_append, sumMapR_append]
            simp only [List.filter_cons, List.filter_nil]
            have ht : decide (k' + 1 + 1 ≥ 2) = true := decide_eq_true (by omega)
            have hne1 : k' + 1 + 1 ≠ 1 := by omega
            simp only [ht, ↓reduceIte, sumMapR_cons, sumMapR_nil, add_zero']
            show ofNatR N * RealLogField.ofQ LOG32_Q_hi +
                 ofNatR N * (RealLogField.ofQ (Q.frac 1 2) * _) +
                 (if k' + 1 + 1 = 1 then _ else _) = _
            simp only [hne1, ↓reduceIte]
            rw [RealLogField.left_distrib (RealLogField.ofQ (Q.frac 1 2)),
                RealLogField.left_distrib (ofNatR N), RealLogField.add_assoc]
      rw [hsplit N hN_pos]
      exact RealLogField.add_le_add_left
        (mul_le_mul_of_nonneg_left' (ofNatR_nonneg N)
          (mul_le_mul_of_nonneg_left' (ofQ_nonneg (by decide)) (sum_inv_pow2_ge2 N))) _
    have hcoeff : RealLogField.ofQ (R := R) LOG32_Q_hi +
                  RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.frac 1 2) ≤
                  ofNatR k * RealLogField.log (ofNatR a) := by
      rw [← RealLogField.ofQ_mul, show Q.frac 1 2 * Q.frac 1 2 = Q.frac 1 4 by decide,
          ← RealLogField.ofQ_add]
      have hlt_L2 : RealLogField.ofQ (R := R) (LOG32_Q_hi + Q.frac 1 4) ≤ RealLogField.ofQ L2_lo :=
        RealLogField.ofQ_le_iff.mpr (Q.le_of_lt cor_A_wieferich_fiv_cert.2.2.2.1)
      have hL2_le_a : RealLogField.ofQ (R := R) L2_lo ≤ RealLogField.log (ofNatR a) :=
        RealLogField.le_trans RealLogField.log_L2_bounds.1
          (RealLogField.log_mono (ofNatR_pos (by decide : 2 > 0)) (ofNatR_le ha))
      have ha_le_ka : RealLogField.log (ofNatR (R := R) a) ≤ ofNatR k * RealLogField.log (ofNatR a) := by
        have h := mul_le_mul_of_nonneg_right' (le_of_lt' hloga_pos) (ofNatR_le hk)
        rwa [ofNatR_one, RealLogField.one_mul] at h
      exact RealLogField.le_trans hlt_L2 (RealLogField.le_trans hL2_le_a ha_le_ka)
    have h2 : ofNatR (R := R) N * RealLogField.ofQ LOG32_Q_hi +
              ofNatR N * (RealLogField.ofQ (Q.frac 1 2) * RealLogField.ofQ (Q.frac 1 2)) ≤ M := by
      rw [← RealLogField.left_distrib]
      have h3 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg N) hcoeff
      have hM_eq : ofNatR (R := R) N * (ofNatR k * RealLogField.log (ofNatR a)) = M := by
        show ofNatR N * (ofNatR k * RealLogField.log (ofNatR a)) = ofNatR (k * N) * RealLogField.log (ofNatR a)
        rw [ofNatR_mul]; ac_rfl
      rwa [hM_eq] at h3
    exact RealLogField.le_trans h1' h2
  -- Helper: bound occurrence count `c_p` by `N / s` where `s = ord_p(a^2) / k`:
  have hcount_le : ∀ p ∈ S,
      ((range1 N).filter (fun n => decide (p ∈ baseAPrimPrimes a k n))).length ≤
      N / (multOrd (a * a) p / k) := by
    intro p hpS
    have ⟨hp, hpa_nd, hkd2, _, _, hs_pos, _⟩ := hS_props p hpS
    rw [← count_dvd_range1 hs_pos N]
    apply nodup_length_le_of_subset (nodup_filter _ (range1_nodup N))
    intro n hn
    rw [List.mem_filter, decide_eq_true_eq] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have ⟨hn1, _⟩ := mem_range1_iff.mp hn.1
    have h2kn_pos : 2 * k * n ≥ 1 := Nat.mul_pos (Nat.mul_pos (by decide : 2 > 0) hk) hn1
    have hpow_ge2 : a ^ (2 * k * n) ≥ 2 := by
      have h1 : a ^ 1 ≤ a ^ (2 * k * n) := Nat.pow_le_pow_right (by omega) h2kn_pos
      rw [Nat.pow_one] at h1; omega
    have hmem := hn.2
    unfold baseAPrimPrimes at hmem
    rw [List.mem_filter, mem_primeDivisors_iff (unitaryPart_pos (by omega)), decide_eq_true_eq] at hmem
    have hp_dvd := ((prime_dvd_unitaryPart_iff (by omega) hp).mp hmem.1.2).1
    have ha2_ge1 : a * a ≥ 1 := Nat.mul_pos (by omega) (by omega)
    have hpa2_nd : ¬ (p ∣ a * a) := fun h => (hp.dvd_mul h).elim hpa_nd hpa_nd
    have hd2_kn : multOrd (a * a) p ∣ k * n := by
      rw [← multOrd_dvd_iff ha2_ge1 hp hpa2_nd]
      have : (a * a) ^ (k * n) = a ^ (2 * k * n) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, (Nat.mul_assoc 2 k n).symm]
      rwa [this]
    have hs_eq : k * (multOrd (a * a) p / k) = multOrd (a * a) p := Nat.mul_div_cancel' hkd2
    have hks_dvd : k * (multOrd (a * a) p / k) ∣ k * n := by rwa [hs_eq]
    exact (Nat.mul_dvd_mul_iff_left hk).mp hks_dvd
  -- Helper: for any `p ∈ S`, if `p > a^{ks}` then `p = a^{ks} + 1`!
  have hp_case_split : ∀ p ∈ S,
      p ≤ a ^ (k * (multOrd (a * a) p / k)) ∨ p = a ^ (k * (multOrd (a * a) p / k)) + 1 := by
    intro p hpS
    have ⟨hp, hpa_nd, hkd2, _, _, hs_pos, _⟩ := hS_props p hpS
    let s := multOrd (a * a) p / k
    have hs_eq : k * s = multOrd (a * a) p := Nat.mul_div_cancel' hkd2
    have ha2_ge1 : a * a ≥ 1 := Nat.mul_pos (by omega) (by omega)
    have hpa2_nd : ¬ (p ∣ a * a) := fun h => (hp.dvd_mul h).elim hpa_nd hpa_nd
    have hp_dvd : p ∣ (a ^ (2 * (k * s)) - 1) := by
      have h := (multOrd_spec ha2_ge1 hp hpa2_nd).2.1
      have hpow : (a * a) ^ multOrd (a * a) p = a ^ (2 * (k * s)) := by
        rw [← hs_eq, ← Nat.pow_two, ← Nat.pow_mul]
      rwa [hpow] at h
    rw [hdiff_sq] at hp_dvd
    by_cases hle : p ≤ a ^ (k * s)
    · exact Or.inl hle
    · right
      rcases hp.dvd_mul hp_dvd with h1 | h2
      · exfalso
        have hks_pos : k * s ≥ 1 := Nat.mul_pos hk hs_pos
        have hpos : a ^ (k * s) - 1 > 0 := by
          have h1' : a ^ 1 ≤ a ^ (k * s) := Nat.pow_le_pow_right (by omega) hks_pos
          rw [Nat.pow_one] at h1'; omega
        have := Nat.le_of_dvd hpos h1; omega
      · have hle1 := Nat.le_of_dvd (Nat.succ_pos _) h2
        change p = a ^ (k * s) + 1; omega
  -- Apply `sumMapR_le_inj_exc`!
  have hsum_S : sumMapR S (fun p =>
      ofNatR (((range1 N).filter (fun n => decide (p ∈ baseAPrimPrimes a k n))).length) *
      RealLogField.log (ofNatR p)) ≤ ofNatR S.length * M + sumMapR (range1 N) E := by
    apply sumMapR_le_inj_exc hS_nodup (range1_nodup N) hEnn
    · intro p hpS
      have ⟨hp, _, _, _, _, hs_pos, hs_le_N⟩ := hS_props p hpS
      let s := multOrd (a * a) p / k
      let cp := ((range1 N).filter (fun n => decide (p ∈ baseAPrimPrimes a k n))).length
      have hcp_le : cp ≤ N / s := hcount_le p hpS
      have hcp_s_le : cp * s ≤ N := by
        have h1 : cp * s ≤ (N / s) * s := Nat.mul_le_mul_right s hcp_le
        have h2 : (N / s) * s ≤ N := by have := Nat.div_add_mod N s; rw [Nat.mul_comm] at this; omega
        exact Nat.le_trans h1 h2
      have hlogp_nn : (0 : R) ≤ RealLogField.log (ofNatR p) := log_nonneg_nat (by have := hp.1; omega)
      rcases hp_case_split p hpS with hle | heq
      · left
        have hlogp_le : RealLogField.log (ofNatR (R := R) p) ≤ ofNatR (k * s) * RealLogField.log (ofNatR a) := by
          rw [← log_ofNatR_pow (by omega) (k * s)]
          exact RealLogField.log_mono (ofNatR_pos (by have := hp.1; omega)) (ofNatR_le hle)
        have h1 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg cp) hlogp_le
        have h2 : ofNatR (R := R) cp * (ofNatR (k * s) * RealLogField.log (ofNatR a)) =
                  ofNatR (k * (cp * s)) * RealLogField.log (ofNatR a) := by
          repeat rw [ofNatR_mul]
          ac_rfl
        rw [h2] at h1
        exact RealLogField.le_trans h1
          (mul_le_mul_of_nonneg_right' (le_of_lt' hloga_pos) (ofNatR_le (Nat.mul_le_mul_left k hcp_s_le)))
      · right
        refine ⟨mem_range1_iff.mpr ⟨hs_pos, hs_le_N⟩, ?_⟩
        -- `p = a^{ks} + 1 ⇒ log p = ks log a + log(1 + a^{-ks})`!
        have hpow_pos : (0 : R) < ofNatR (a ^ (k * s)) := ofNatR_pos (Nat.pow_pos (by omega))
        have hfac : ofNatR (R := R) p = ofNatR (a ^ (k * s)) * (1 + RealLogField.inv (ofNatR (a ^ (k * s)))) := by
          rw [heq, ofNatR_add, ofNatR_one, RealLogField.left_distrib, mul_one',
              RealLogField.mul_inv_cancel _ (ne_of_gt hpow_pos)]
        have hinv_pos := inv_pos' hpow_pos
        have h1plus_pos : (0 : R) < 1 + RealLogField.inv (ofNatR (a ^ (k * s))) :=
          lt_trans' RealLogField.zero_lt_one (by have h := add_lt_add_left' hinv_pos (1 : R); rwa [add_zero'] at h)
        have hlogp_eq : RealLogField.log (ofNatR (R := R) p) =
            ofNatR (k * s) * RealLogField.log (ofNatR a) +
            RealLogField.log (1 + RealLogField.inv (ofNatR (a ^ (k * s)))) := by
          rw [hfac, RealLogField.log_mul hpow_pos h1plus_pos, log_ofNatR_pow (by omega)]
        rw [hlogp_eq, RealLogField.left_distrib]
        have hmain_le : ofNatR (R := R) cp * (ofNatR (k * s) * RealLogField.log (ofNatR a)) ≤ M := by
          have h2 : ofNatR (R := R) cp * (ofNatR (k * s) * RealLogField.log (ofNatR a)) =
                    ofNatR (k * (cp * s)) * RealLogField.log (ofNatR a) := by
            repeat rw [ofNatR_mul]
            ac_rfl
          rw [h2]
          exact mul_le_mul_of_nonneg_right' (le_of_lt' hloga_pos) (ofNatR_le (Nat.mul_le_mul_left k hcp_s_le))
        have hexc_le : ofNatR (R := R) cp * RealLogField.log (1 + RealLogField.inv (ofNatR (a ^ (k * s)))) ≤ E s := by
          show _ ≤ if s = 1 then _ else _
          by_cases hs1 : s = 1
          · have hcp_le_N : cp ≤ N := by rw [hs1, Nat.mul_one] at hcp_s_le; exact hcp_s_le
            have hak_ge2 : ofNatR (R := R) 2 ≤ ofNatR (a ^ (k * s)) := by
              have hks1 : k * s ≥ 1 := Nat.mul_pos hk hs_pos
              have h1' : a ^ 1 ≤ a ^ (k * s) := Nat.pow_le_pow_right (by omega) hks1
              rw [Nat.pow_one] at h1'
              exact ofNatR_le (by omega)
            have h1plus_le : 1 + RealLogField.inv (ofNatR (R := R) (a ^ (k * s))) ≤ RealLogField.ofQ (Q.frac 3 2) := by
              have hinv_le : RealLogField.inv (ofNatR (R := R) (a ^ (k * s))) ≤ RealLogField.ofQ (Q.frac 1 2) := by
                have h := inv_anti_pos (ofNatR_pos (by decide : 2 > 0)) hak_ge2
                have hq : RealLogField.inv (ofNatR (R := R) 2) = RealLogField.ofQ (Q.frac 1 2) := by
                  rw [show Q.frac 1 2 = Q.inv (Q.ofNat 2) by decide, RealLogField.ofQ_inv _ (by decide)]; rfl
                rwa [hq] at h
              have h := RealLogField.add_le_add_left hinv_le (1 : R)
              have h32 : (1 : R) + RealLogField.ofQ (Q.frac 1 2) = RealLogField.ofQ (Q.frac 3 2) := by
                rw [← RealLogField.ofQ_one, ← RealLogField.ofQ_add, show (1 : Q) + Q.frac 1 2 = Q.frac 3 2 by decide]
              rwa [h32] at h
            have hlog_le : RealLogField.log (1 + RealLogField.inv (ofNatR (R := R) (a ^ (k * s)))) ≤
                           RealLogField.ofQ LOG32_Q_hi :=
              RealLogField.le_trans (RealLogField.log_mono h1plus_pos h1plus_le) log_three_halves_leR
            have hstep := RealLogField.le_trans
              (mul_le_mul_of_nonneg_left' (ofNatR_nonneg cp) hlog_le)
              (mul_le_mul_of_nonneg_right' (ofQ_nonneg (by decide)) (ofNatR_le hcp_le_N))
            simpa only [hs1, ↓reduceIte] using hstep
          · simp only [hs1, ↓reduceIte]
            have hs_ge2 : s ≥ 2 := by omega
            have h2cp_le_N : 2 * cp ≤ N := by
              have : 2 * cp ≤ cp * s := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left cp hs_ge2
              omega
            have hcp_le_half : ofNatR (R := R) cp ≤ ofNatR N * RealLogField.ofQ (Q.frac 1 2) := by
              have h2pos := ofNatR_pos (R := R) (by decide : 2 > 0)
              apply cancel_pos_left h2pos
              rw [← ofNatR_mul]
              have hRHS : ofNatR (R := R) 2 * (ofNatR N * RealLogField.ofQ (Q.frac 1 2)) = ofNatR N := by
                have e : ofNatR (R := R) 2 * (ofNatR N * RealLogField.ofQ (Q.frac 1 2)) =
                         ofNatR N * (RealLogField.ofQ (Q.ofNat 2) * RealLogField.ofQ (Q.frac 1 2)) := by
                  show ofNatR 2 * (ofNatR N * RealLogField.ofQ (Q.frac 1 2)) =
                       ofNatR N * (ofNatR 2 * RealLogField.ofQ (Q.frac 1 2)); ac_rfl
                rw [e, ← RealLogField.ofQ_mul, show Q.ofNat 2 * Q.frac 1 2 = 1 by decide,
                    RealLogField.ofQ_one, mul_one']
              rw [hRHS]; exact ofNatR_le h2cp_le_N
            have h2s_le_aks : 2 ^ s ≤ a ^ (k * s) :=
              Nat.le_trans (Nat.pow_le_pow_left ha s) (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left s (by omega)))
            have hlog_le : RealLogField.log (1 + RealLogField.inv (ofNatR (R := R) (a ^ (k * s)))) ≤
                           RealLogField.inv (ofNatR (2 ^ s)) :=
              RealLogField.le_trans (log_one_add_le (le_of_lt' hinv_pos))
                (inv_anti_pos (ofNatR_pos (Nat.pow_pos (by decide))) (ofNatR_le h2s_le_aks))
            have h1 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg cp) hlog_le
            have h2 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (ofNatR_pos (n := 2 ^ s) (Nat.pow_pos (by decide))))) hcp_le_half
            rw [RealLogField.mul_assoc] at h2
            exact RealLogField.le_trans h1 h2
        exact add_le_add' hmain_le hexc_le
    · -- Injectivity of `p ↦ multOrd (a * a) p / k` on excess primes (`¬ f p ≤ M` ⇒ `p = a^{ks} + 1`):
      intro p hpS q hqS hp_gt hq_gt hs_eq
      have hpeq : p = a ^ (k * (multOrd (a * a) p / k)) + 1 := by
        rcases hp_case_split p hpS with hle | heq
        · exfalso; apply hp_gt
          have ⟨hp, _, _, _, _, hs_pos, _⟩ := hS_props p hpS
          let s := multOrd (a * a) p / k
          let cp := ((range1 N).filter (fun n => decide (p ∈ baseAPrimPrimes a k n))).length
          have hcp_s_le : cp * s ≤ N := by
            have h1 := Nat.mul_le_mul_right s (hcount_le p hpS)
            have h2 : (N / s) * s ≤ N := by have := Nat.div_add_mod N s; rw [Nat.mul_comm] at this; omega
            exact Nat.le_trans h1 h2
          have hlogp_le : RealLogField.log (ofNatR (R := R) p) ≤ ofNatR (k * s) * RealLogField.log (ofNatR a) := by
            rw [← log_ofNatR_pow (by omega) (k * s)]
            exact RealLogField.log_mono (ofNatR_pos (by have := hp.1; omega)) (ofNatR_le hle)
          have h1 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg cp) hlogp_le
          have h2 : ofNatR (R := R) cp * (ofNatR (k * s) * RealLogField.log (ofNatR a)) =
                    ofNatR (k * (cp * s)) * RealLogField.log (ofNatR a) := by
            repeat rw [ofNatR_mul]
            ac_rfl
          rw [h2] at h1
          exact RealLogField.le_trans h1
            (mul_le_mul_of_nonneg_right' (le_of_lt' hloga_pos) (ofNatR_le (Nat.mul_le_mul_left k hcp_s_le)))
        · exact heq
      have hqeq : q = a ^ (k * (multOrd (a * a) q / k)) + 1 := by
        rcases hp_case_split q hqS with hle | heq
        · exfalso; apply hq_gt
          have ⟨hq, _, _, _, _, hs_pos, _⟩ := hS_props q hqS
          let s := multOrd (a * a) q / k
          let cq := ((range1 N).filter (fun n => decide (q ∈ baseAPrimPrimes a k n))).length
          have hcq_s_le : cq * s ≤ N := by
            have h1 := Nat.mul_le_mul_right s (hcount_le q hqS)
            have h2 : (N / s) * s ≤ N := by have := Nat.div_add_mod N s; rw [Nat.mul_comm] at this; omega
            exact Nat.le_trans h1 h2
          have hlogq_le : RealLogField.log (ofNatR (R := R) q) ≤ ofNatR (k * s) * RealLogField.log (ofNatR a) := by
            rw [← log_ofNatR_pow (by omega) (k * s)]
            exact RealLogField.log_mono (ofNatR_pos (by have := hq.1; omega)) (ofNatR_le hle)
          have h1 := mul_le_mul_of_nonneg_left' (ofNatR_nonneg cq) hlogq_le
          have h2 : ofNatR (R := R) cq * (ofNatR (k * s) * RealLogField.log (ofNatR a)) =
                    ofNatR (k * (cq * s)) * RealLogField.log (ofNatR a) := by
            repeat rw [ofNatR_mul]
            ac_rfl
          rw [h2] at h1
          exact RealLogField.le_trans h1
            (mul_le_mul_of_nonneg_right' (le_of_lt' hloga_pos) (ofNatR_le (Nat.mul_le_mul_left k hcq_s_le)))
        · exact heq
      rw [hpeq, hqeq, hs_eq]
  -- Combine `hLHS_eq`, `hsum_S`, `hsumE_le_M`, and `hS_len_le`!
  rw [hLHS_eq, right_distrib', RealLogField.one_mul]
  have hM_nn : (0 : R) ≤ M := RealLogField.mul_nonneg (ofNatR_nonneg _) (le_of_lt' hloga_pos)
  exact RealLogField.le_trans hsum_S
    (add_le_add' (mul_le_mul_of_nonneg_right' hM_nn (ofNatR_le hS_len_le)) hsumE_le_M)

end WallSunSunATG
