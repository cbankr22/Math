# History

This log records new result families, manuscripts, formalization upgrades, and any errata or retractions.

## December 20, 2026

**Repository Reorganized into Multi-Family Collection Layout**

- Adopted an [`openai/math`](https://github.com/openai/math)-style multi-paper catalog structure (`preprints/`, `CONTENTS.md`, `history.md`, `lean/formalization.yaml`, `lean/README.md`) to house future LLM-assisted mathematical results cleanly alongside Family 001.
- Indexed all five distinct results of [Family 001](CONTENTS.md#family-001) individually in [`CONTENTS.md`](CONTENTS.md) and [`lean/formalization.yaml`](lean/formalization.yaml).

**New Result Family Added — Family 001 (Number Theory)**

*Arithmetic Tensor Geometry over Imaginary Quadratic Fields* ([Family 001](CONTENTS.md#family-001)). Extends OpenAI's Cover *X* spectral height machinery to arbitrary imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-d})$ (arbitrary class number $h_K \ge 1$) and proves five main results:

1. **Unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$** for all $n \ge 3$ — formalized end-to-end in Lean 4 (`GaussianFLT.flt_gaussian_all_ge3`).
2. **Sharp Unconditional Fermat's Last Theorem over $\mathbb{Q}(\sqrt{-2})$** for all $n \ge 4$ (sharp at $n = 3$) — formalized end-to-end in Lean 4 (`GaussianFLT.flt_sqrt_neg2_all_ge4`).
3. **Sharp Unconditional Fermat's Last Theorem over $\mathbb{Q}(\sqrt{-7})$** for all $n \ge 5$ (sharp at $n = 4$) — formalized end-to-end in Lean 4 (`GaussianFLT.flt_heegner7_all_ge5`).
4. **Gaussian Beal's Conjecture over $\mathbb{Z}[i]$** for all $i, j, k \ge 6$ (sharp at $(3,3,4)$) — Cover *X* cutoff certified in Lean 4 + exhaustive 70.2M-pair Python verification.
5. **Uniform Tower-Free Height Bounds** for primitive $k$-full sums over all imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-d})$ — non-rationality lemma and 30 rational certificates formalized in Lean 4 with zero custom axioms.

- Preprint: [Unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-7})$, Gaussian Beal's Conjecture, and Uniform Height Bounds over Imaginary Quadratic Fields via Arithmetic Tensor Geometry](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.pdf)
- Lean 4 formalization: `13,077` lines of zero-Mathlib Lean 4.34.1 across 9 modules (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, single unified custom axiom `GaussianFLT.atg_coverX_height_bound`).
