# Lean 4 Formalizations

This directory contains the Lean 4 formalizations accompanying the manuscripts in [`../preprints/`](../preprints/). See [`formalization.yaml`](formalization.yaml) for the structured catalog mapping manuscripts to Lean declarations.

## Toolchain & Dependencies

- **Toolchain:** `leanprover/lean4:v4.34.1` (pinned in [`lean-toolchain`](lean-toolchain) — identical to OpenAI's `openai/math` repository).
- **External dependencies:** None (zero Mathlib). The library builds from scratch in ~3 minutes using only Lean 4 core.

## Building and Auditing

```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```

`AuditAxioms.lean` runs `#print axioms` on every top-level theorem, bounded small-exponent elimination, classical descent, Cover *X* certificate, and sharpness witness.

## Libraries

### `GaussianFLT` — Family 001 (`13,115` lines, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`GaussianFLT/Basic.lean`](GaussianFLT/Basic.lean) | 1,380 | Generic `NormEuclidean` UFD theory, Bézout, coprime $k$-th power splitting, 6 rings (`Int`, `GaussInt`, `SqrtNeg2`, `Sqrt3`, `Heegner7`, `EisenInt`), 4 sharpness witnesses (`rfl`) |
| [`GaussianFLT/DescentFour.lean`](GaussianFLT/DescentFour.lean) | 1,466 | Hilbert $x^4+y^4\neq z^2$ in $\mathbb{Z}[i]$, Fermat $a^4\pm b^4\neq c^2$ in $\mathbb{Z}$, double-chord descent for $x^4+y^4\neq z^2$ in $\mathbb{Z}[\sqrt{-2}]$ |
| [`GaussianFLT/DescentThree.lean`](GaussianFLT/DescentThree.lean) | 2,122 | Unit-mod-cubes in $\mathbb{Z}[\sqrt{3}]$, 2-step 3-isogeny descent for $E^{(-1)}(\mathbb{Q})=\{\mathcal{O}\}$, Euler $a^3+b^3\neq c^3$ in $\mathbb{Z}[\zeta_3]$, chord reduction for $x^3+y^3\neq z^3$ in $\mathbb{Z}[i]$ |
| [`GaussianFLT/CoverX.lean`](GaussianFLT/CoverX.lean) | 527 | Algebraic proof of `lem:irr` for all $K \cap \mathbb{R} = \mathbb{Q}$, exact rational `log` intervals, 32 pure-kernel `decide` Cover *X* certificates |
| [`GaussianFLT/AbelAndFinite.lean`](GaussianFLT/AbelAndFinite.lean) | 2,020 | Abel's $2$-adic lower bound in all 3 rings, Sophie Germain mod 25 in $\mathbb{Z}[i]$, pure-kernel `decide` for $p=5,7$ in $\mathbb{Z}[i]$ |
| [`GaussianFLT/Theorem2Finite.lean`](GaussianFLT/Theorem2Finite.lean) | 2,271 | Pure-kernel `decide` eliminations of $p=5,7$ and $n=6,9$ over $\mathbb{Z}[\sqrt{-2}]$ |
| [`GaussianFLT/Theorem3Finite.lean`](GaussianFLT/Theorem3Finite.lean) | 2,770 | Pure-kernel `decide` eliminations of $p=5,7,11$ and $n=6,8,9$ over $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$ |
| [`GaussianFLT/Main.lean`](GaussianFLT/Main.lean) | 551 | Single unified ATG axiom `atg_coverX_height_bound`; end-to-end Theorems 1, 2, and 3 + fraction-field corollaries |
| [`GaussianFLT.lean`](GaussianFLT.lean) | 8 | Root library export |

### Axiom Boundary Summary

- **Zero custom axioms (`[propext, Classical.choice, Quot.sound]`):** All descents ($n=3, 4$), `coverX_mark_nonrational_imag_quad`, all 32 Cover *X* rational certificates, all three $2$-adic Abel lower bounds, all 4 sharpness witnesses, and all 12 bounded small-exponent eliminations across $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{-2}]$, and $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$.
- **Single custom axiom (`GaussianFLT.atg_coverX_height_bound`):** Encapsulates OpenAI's Cover *X* spectral height inequality (`Height` Theorem 3.3 + `Beal` eq. (4.5) and paired-frequency Lemma 4.2, whose isolated single-band core is verified in `openai/math` as `OAI.NumberTheory.Beal.Spectral.inequality`) combined with our kernel-verified Cover *X* local-loss certificates for `flt_gaussian_all_ge3`, `flt_sqrt_neg2_all_ge4`, and `flt_heegner7_all_ge5`.
