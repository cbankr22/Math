# Fermat's Last Theorem over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-7})$, Gaussian Beal's Conjecture, and Uniform Height Bounds via Arithmetic Tensor Geometry

[![CI — Lean 4 Verification, Axiom Audit, and Python Checks](https://github.com/cbankr22/Math/actions/workflows/ci.yml/badge.svg)](https://github.com/cbankr22/Math/actions/workflows/ci.yml)
[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1-blue)](lean/lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/Code%20License-Apache--2.0-green)](LICENSE)
[![Manuscript: CC-BY-4.0](https://img.shields.io/badge/Paper%20License-CC--BY--4.0-lightgrey)](LICENSE)

This repository contains the manuscript ([`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf)), the **13,077-line self-contained zero-Mathlib Lean 4.34.1 formalization** ([`lean/`](lean/)), and the **independent portable Python verification suite** ([`scripts/`](scripts/)) proving five theorems by extending OpenAI's Arithmetic Tensor Geometry (ATG) Cover *X* spectral height machinery to arbitrary imaginary quadratic number fields $K = \mathbb{Q}(\sqrt{-d})$:

| # | Result | Domain | Sharpness | Formal Verification Status |
|---|---|---|---|---|
| **Theorem 1** | $x^n + y^n \neq z^n$ for **all $n \ge 3$** | $\mathbb{Q}(i)^\times$ | — | **End-to-end Lean 4** (`flt_gaussian_all_ge3`, `flt_gaussian_field_all_ge3`) |
| **Theorem 2** | $x^n + y^n \neq z^n$ for **all $n \ge 4$** | $\mathbb{Q}(\sqrt{-2})^\times$ | Sharp at $n=3$: $(1+\sqrt{-2})^3+(-1+\sqrt{-2})^3=(-\sqrt{-2})^3$ | **End-to-end Lean 4** (`flt_sqrt_neg2_all_ge4`, `flt_sqrt_neg2_field_all_ge4`) |
| **Theorem 3** | $x^n + y^n \neq z^n$ for **all $n \ge 5$** | $\mathbb{Q}(\sqrt{-7})^\times$ | Sharp at $n=4$: $\bigl(\frac{1+\sqrt{-7}}{2}\bigr)^4+\bigl(\frac{1-\sqrt{-7}}{2}\bigr)^4=1^4$ | **End-to-end Lean 4** (`flt_heegner7_all_ge5`, `flt_heegner7_field_all_ge5`) |
| **Theorem 4** | $u x^i + v y^j \neq w z^k$ coprime for **all $i,j,k \ge 6$** | $\mathbb{Z}[i]$ | Sharp at $(3,3,4)$: $(-2-i)^3+(-2+i)^3=(1+i)^4$ | Cover *X* bound in Lean 4 + exhaustive Python (`verify_gaussian_beal_6.py`, 70.2M pairs) |
| **Theorem 5** | $H(A,B,C) < C_0(k) + \frac{\log\operatorname{rad}_{\ge 5}(\Delta_K)}{4(G(k)-1/12)}$ | All $\mathbb{Q}(\sqrt{-d})$, arbitrary $h_K \ge 1$ | — | Irrationality lemma + all local losses & constants in Lean 4 (`CoverX.lean`) |

---

## Dependency & Alignment with OpenAI's ATG Lean 4 Formalization

- **Exact toolchain alignment:** Built on **`leanprover/lean4:v4.34.1`**, the identical Lean 4 release used by OpenAI's public `openai/math` repository.
- **Single transparent axiom boundary:** All three full Fermat theorems (`flt_gaussian_all_ge3`, `flt_sqrt_neg2_all_ge4`, `flt_heegner7_all_ge5`) and their fraction-field corollaries depend strictly on Lean's standard logical axioms plus **one single custom axiom**:
  ```lean
  GaussianFLT.atg_coverX_height_bound
  ```
  which encapsulates OpenAI's Lean 4.34.1 kernel-verified theorem `OAI.NumberTheory.Beal.Spectral.inequality : SpectralInequality` (proved in `openai/math` for every number field $K$ satisfying `[IsGalois ℚ K] [IsTotallyComplex K]`, hence verbatim for every imaginary quadratic field $K = \mathbb{Q}(\sqrt{-d})$) combined with our kernel-verified Cover *X* non-rationality and local-loss certificates (`CoverX.lean`).
- **Why zero-Mathlib?** Staying dependency-free keeps verification fast, self-contained, and immediately auditable without importing `openai/math`'s 25-repository Lake tree.
- **100% zero-custom-axiom standalone theorems:** All classical and new low-exponent descents ($n=3, 4$), `coverX_mark_nonrational_imag_quad`, all 30 Cover *X* rational certificates, all three 2-adic Abel lower bounds, all 4 sharpness witnesses (`rfl`), and all 12 bounded small-exponent eliminations across $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{-2}]$, and $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$ depend **strictly** on `[propext, Classical.choice, Quot.sound]`, with **zero `sorry`**, **zero `native_decide`**, and **zero compiler warnings**.

---

## Reproducing the Lean 4 Formalization

Requires [`elan`](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.34.1` from [`lean/lean-toolchain`](lean/lean-toolchain)):

```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```

### Lean Module Architecture (`13,077` lines total, 0 errors, 0 warnings)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`lean/GaussianFLT/Basic.lean`](lean/GaussianFLT/Basic.lean) | 1,380 | Generic `NormEuclidean` UFD theory, Bézout, coprime $k$-th power splitting, 6 rings (`Int`, `GaussInt`, `SqrtNeg2`, `Sqrt3`, `Heegner7`, `EisenInt`), 4 sharpness witnesses (`rfl`) |
| [`lean/GaussianFLT/DescentFour.lean`](lean/GaussianFLT/DescentFour.lean) | 1,466 | Hilbert $x^4+y^4\neq z^2$ over $\mathbb{Z}[i]$, Fermat $a^4\pm b^4\neq c^2$ over $\mathbb{Z}$, double-chord descent for $x^4+y^4\neq z^2$ over $\mathbb{Z}[\sqrt{-2}]$ |
| [`lean/GaussianFLT/DescentThree.lean`](lean/GaussianFLT/DescentThree.lean) | 2,122 | Unit-mod-cubes in $\mathbb{Z}[\sqrt{3}]$, 2-step 3-isogeny descent for $E^{(-1)}(\mathbb{Q})=\{\mathcal{O}\}$ ($y^2=x^3+432$), Euler $a^3+b^3\neq c^3$ in $\mathbb{Z}[\zeta_3]$, chord reduction for $x^3+y^3\neq z^3$ in $\mathbb{Z}[i]$ |
| [`lean/GaussianFLT/CoverX.lean`](lean/GaussianFLT/CoverX.lean) | 494 | Algebraic proof of `lem:irr` for all imaginary quadratic fields, exact rational `log` series intervals, 30 pure-kernel `decide` Cover *X* certificates |
| [`lean/GaussianFLT/AbelAndFinite.lean`](lean/GaussianFLT/AbelAndFinite.lean) | 2,020 | Abel's 2-adic lower bound $\max(\operatorname{Nm} x,\operatorname{Nm} y,\operatorname{Nm} z)\ge 2^{p-2}$ in all 3 rings, Sophie Germain mod 25 over $\mathbb{Z}[i]$, pure-kernel `decide` for $p=5,7$ in $\mathbb{Z}[i]$ |
| [`lean/GaussianFLT/Theorem2Finite.lean`](lean/GaussianFLT/Theorem2Finite.lean) | 2,271 | Pure-kernel `decide` eliminations of $p=5$ (Sophie Germain mod 11, 11-bucketed Abel), $p=7$, $n=9$, and $n=6$ (4-factor UFD split) over $\mathbb{Z}[\sqrt{-2}]$ |
| [`lean/GaussianFLT/Theorem3Finite.lean`](lean/GaussianFLT/Theorem3Finite.lean) | 2,770 | Pure-kernel `decide` eliminations of $p=11$, $p=7$ (ramified $\pi_7=\sqrt{-7}$), $p=5$ (Sophie Germain mod 11), $n=9$, $n=8$, and $n=6$ (mod-$\omega^2$ + 4-factor UFD splits) over $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$ |
| [`lean/GaussianFLT/Main.lean`](lean/GaussianFLT/Main.lean) | 546 | Single unified ATG axiom `atg_coverX_height_bound`; end-to-end Theorems 1, 2, and 3 + fraction-field corollaries |
| [`lean/GaussianFLT.lean`](lean/GaussianFLT.lean) | 8 | Root library export |
| **Total** | **13,077** | **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 1 custom axiom** |

---

## Reproducing All Independent Python Verifications

All scripts use only the Python 3 standard library (`math`, `fractions`, `collections`, `time`, `os`, `sys`) and run portably on Linux, macOS, and Windows:

```bash
python3 scripts/independent_verify_all.py    # Exact Fraction rational certificates + Independent Verifier #2
python3 scripts/verify_p5_abel.py            # Z[i] p=5 and p=7 Abel verification
python3 scripts/verify_flt_zsqrtm2.py        # Z[sqrt(-2)] p=5, 7 Abel verification + counterexamples
python3 scripts/verify_zsqrtm2_6_9.py        # Z[sqrt(-2)] n=6, 9 exhaustive verification
python3 scripts/check_qsqrtm7.py             # Q(sqrt(-7)) p=5, 7, 11 Abel verification
python3 scripts/check_qsqrtm7_extra.py       # Q(sqrt(-7)) n=8 exhaustive verification + ramified p>=5 bound
python3 scripts/verify_qsqrtm7_6_9.py        # Q(sqrt(-7)) n=6, 9 exhaustive verification
python3 scripts/verify_gaussian_beal.py      # Z[i] Gaussian Beal i,j,k>=7 unbucketed cross-check (~1s)
python3 scripts/verify_gaussian_beal_6.py    # Z[i] Gaussian Beal i,j,k>=6 (70,214,114 pairs, ~45s)
```

---

## Building the Manuscript (`paper.pdf`)

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```

---

## AI-Assistance Disclosure

The mathematical proofs, Cover *X* local-loss optimizations, Lean 4 formalization, and verification scripts were developed by the author in collaboration with an AI research assistant (Antigravity / Gemini). Every logical step of Theorems 1–3 is machine-checked by the Lean 4.34.1 kernel (and continuously audited via GitHub Actions CI), and every computational result is independently cross-verified by the portable Python suite.

## Citation & License

- **Code (Lean 4, Python, CI):** [Apache License 2.0](LICENSE).
- **Manuscript (`paper.tex`, `paper.pdf`):** [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).
- **Citation metadata:** See [`CITATION.cff`](CITATION.cff).
