/-
  DiophantineCombATG.lean
  Root module for Flagship Family 007 (`DiophantineCombATG`):
    - Zero-Mathlib Lean 4.34.1 formalization of:
      * Theorem 1: No `k`-th power Diophantine quadruples (`C_k ≤ 3`) for ALL `k ≥ 12` (zero search).
      * Theorem 2: No `k`-th power Diophantine quintuples (`C_k ≤ 4`) for ALL `k ≥ 6` (zero Baker, zero search).
      * Theorem 3: Tower-free polynomial bounds for `k`-full Diophantine extensions for ALL `k ≥ 4`.
      * Theorem 4: Tower-free polynomial `4`-full gaps, Ostmann additive indecomposability of `P_4`,
        and Dietmann–Elsholtz Hilbert-cube obstructions in `P_4`.
-/
import DiophantineCombATG.Basic
import DiophantineCombATG.AlgebraicGap
import DiophantineCombATG.IntervalCerts
import DiophantineCombATG.LocalAccounting
import DiophantineCombATG.MainTheorems
