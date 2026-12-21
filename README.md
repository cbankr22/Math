# Math

[![CI — Lean 4 Verification, Axiom Audit, and Python Checks](https://github.com/cbankr22/Math/actions/workflows/ci.yml/badge.svg)](https://github.com/cbankr22/Math/actions/workflows/ci.yml)
[![Hexagon: 2612.05237](https://img.shields.io/badge/Hexagon-2612.05237-teal)](https://hexagonmath.org/2612.05237)
[![DOI](https://zenodo.org/badge/github/1504711912.svg)](https://doi.org/10.5281/zenodo.25465758)
[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1-blue)](lean/lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/Code%20License-Apache--2.0-green)](LICENSE)
[![Manuscripts: CC-BY-4.0](https://img.shields.io/badge/Papers%20License-CC--BY--4.0-lightgrey)](LICENSE)

This repository is an open-source collection of mathematical manuscripts, Lean 4 formalizations, and independent computational verification suites developed using LLM-assisted research workflows (modeled after [`openai/math`](https://github.com/openai/math)).

Every result in this collection is documented transparently with its exact verification stage, axiom boundary, and external mathematical dependencies. We defer to the mathematics community on matters of peer review, credit, and precedence, and welcome issues or pull requests auditing any proof step or formalization boundary.

---

## Navigating the collection

The catalog currently contains **1 manuscript** covering **1 result family** (**5 distinct theorems** — 3 full Fermat's Last Theorems end-to-end formalized in Lean 4.34.1).

- Use the **[manuscript & result map (`CONTENTS.md`)](CONTENTS.md)** to browse every family, individual theorem, verification status, and direct PDF link.
- The **[`preprints/`](preprints/)** directory holds each manuscript's PDF, LaTeX source, BibTeX citation, and companion verification scripts.
- The **[Lean 4 library (`lean/README.md`)](lean/README.md)** and **[formalization catalog (`lean/formalization.yaml`)](lean/formalization.yaml)** index all machine-checked proofs and axiom audits.
- Updates and additions are logged in **[`history.md`](history.md)**.

---

## Current Catalogue Overview

### [Family 001 — Arithmetic Tensor Geometry over Imaginary Quadratic Fields](CONTENTS.md#family-001) *(Number Theory)*

Extends OpenAI's December 2026 Cover *X* Arithmetic Tensor Geometry (ATG) spectral height machinery to arbitrary imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-d})$ ([`paper.pdf`](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.pdf), [`lean/GaussianFLT/`](lean/GaussianFLT/)):

| ID | Result | Sharpness | Verification |
|---|---|---|---|
| **001.1** | **Fermat's Last Theorem over $\mathbb{Q}(i)$** for all $n \ge 3$ | — | **Lean 4 end-to-end** (`flt_gaussian_all_ge3`) |
| **001.2** | **Fermat's Last Theorem over $\mathbb{Q}(\sqrt{-2})$** for all $n \ge 4$ | Sharp at $n=3$: $(1+\sqrt{-2})^3+(-1+\sqrt{-2})^3=(-\sqrt{-2})^3$ | **Lean 4 end-to-end** (`flt_sqrt_neg2_all_ge4`) |
| **001.3** | **Fermat's Last Theorem over $\mathbb{Q}(\sqrt{-7})$** for all $n \ge 5$ | Sharp at $n=4$: $\bigl(\frac{1+\sqrt{-7}}{2}\bigr)^4+\bigl(\frac{1-\sqrt{-7}}{2}\bigr)^4=1^4$ | **Lean 4 end-to-end** (`flt_heegner7_all_ge5`) |
| **001.4** | **Gaussian Beal's Conjecture over $\mathbb{Z}[i]$** for all $i,j,k \ge 6$ | Sharp at $(3,3,4)$: $(-2-i)^3+(-2+i)^3=(1+i)^4$ | Lean 4 Cover *X* bound + Python (70.2M pairs) |
| **001.5** | **Uniform Tower-Free Height Bounds** for $k$-full sums over all $\mathbb{Q}(\sqrt{-d})$ ($h_K \ge 1$) | — | Paper proof + Lean 4 zero-axiom `lem:irr` & 32 certificates |

**Axiom transparency (Family 001):**
- **Toolchain:** `leanprover/lean4:v4.34.1` (zero Mathlib, `13,115` lines, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).
- **Single custom axiom:** `GaussianFLT.atg_coverX_height_bound`, encapsulating the Cover *X* spectral height bound from OpenAI's ATG preprints (`Height` Theorem 3.3 + `Beal` eq. (4.5) and paired-frequency Lemma 4.2, whose isolated single-band core is formalized in `openai/math` as `OAI.NumberTheory.Beal.Spectral.inequality`; see [paper Section 7.2](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.pdf) for full dependency discussion).
- **100% zero-axiom standalone Lean proofs:** All low-exponent descents ($n=3, 4$), Cover *X* mark non-rationality for all $K \cap \mathbb{R} = \mathbb{Q}$, all 32 Cover *X* rational certificates (covering every table entry in the paper), all three $2$-adic Abel lower bounds, all 4 sharpness witnesses (`rfl`), and all 12 bounded small-exponent eliminations depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## Quick Verification

### Lean 4 build & kernel axiom audit
```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```

### Companion Python verifiers (Family 001)
```bash
cd preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026
python3 scripts/independent_verify_all.py
python3 scripts/verify_p5_abel.py
python3 scripts/verify_flt_zsqrtm2.py
python3 scripts/verify_zsqrtm2_6_9.py
python3 scripts/check_qsqrtm7.py
python3 scripts/check_qsqrtm7_extra.py
python3 scripts/verify_qsqrtm7_6_9.py
python3 scripts/verify_gaussian_beal.py
python3 scripts/verify_gaussian_beal_6.py
```

All Lean builds, axiom audits, comment-stripped static checks (`sorry`/`native_decide`), and Python verifiers run automatically on every push via [GitHub Actions CI](.github/workflows/ci.yml).

---

## How the results are produced

Manuscripts, proofs, Lean 4 formalizations, and verification scripts in this repository are developed by Colin Acker ([ORCID `0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`) in collaboration with AI research assistants (e.g., Antigravity / Gemini). Every preprint includes an explicit AI-assistance, dependency, and reproducibility disclosure.

## Licensing & Citation

- **Code (Lean 4, Python, CI):** [Apache License 2.0](LICENSE).
- **Manuscripts (`preprints/*/*.tex`, `*.pdf`):** [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).
- **Citation metadata:** See [`CITATION.cff`](CITATION.cff) or individual preprint `README.md` files.
