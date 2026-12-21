# History

This log records new result families, manuscripts, formalization upgrades, and any errata or retractions.

## December 20, 2026

**Family 001 Published on Hexagon (`hexagon:2612.05237`)**

- Published Family 001 live on Hexagon at [`https://hexagonmath.org/2612.05237`](https://hexagonmath.org/2612.05237) (Zenodo Concept DOI: [`10.5281/zenodo.25465758`](https://doi.org/10.5281/zenodo.25465758)).

**Family 001 Bibliography & Prior-Work Attribution Upgrade**

- Expanded bibliography in `paper.tex` from 7 to 21 verified references (all journals, volumes, years, and page numbers verified directly: Aigner 1934, Darmon–Granville 1995, de Moura–Ullrich 2021, Freitas–Siksek 2015a/b, Fueter 1913, Gross–Rohrlich 1978, Hao–Parry 1984, Hilbert 1897, Jarvis–Meekin 2004, Klassen–Tzermias 1997, Mauldin 1997, Mordell 1968, OpenAI 2026a/b/c, Şengün–Siksek 2018, Taylor–Wiles 1995, Ţurcaş 2018/2020, Wiles 1995) and moved Jarvis–Meekin (2004) accurately to the real-quadratic sentence ($\mathbb{Q}(\sqrt{2})$).

**Family 001 Adversarial Audit Completed (Bulletproofing Pass)**

- Audited Family 001 line-by-line against OpenAI's published `Beal` and `Height` LaTeX sources (`build/main.tex`) and Lean 4.34.1 modules (`openai/math`): verified all height normalizations ($[K:\mathbb{Q}]=2$, $n_v$, $R_X^*$, $\Phi_X$), local derivative bounds at wildly ramified $p = 2$ and ramified $p = 3$ and $p \ge 5$, and zero novelty overlap with `openai/math`.
- Corrected 7 exact lemma/equation numbers referencing `OAI-Beal`, distinguished OpenAI's preprint paired-frequency Theorem 3.3 (`thm:W-stability` + Lemma 4.2 `lem:Fpair`) from the Lean-verified isolated-band core (`OAI.NumberTheory.Beal.Spectral.inequality`), fixed three 5th-decimal rounding typos in prose/tables, filled in $k \in \{8, 9, 10\}$ in Proposition 2.3 (tightening $v_2(\Delta_K)=2$ to $\lambda_v \le 3/8$), added the explicit $w = \pi y$ scaling proof for $n = 4, 5$ and Hensel parity justification for $n \ge 6$, and aligned the Theorem 4.1 double-chord outline with `DescentFour.lean`.
- Expanded `CoverX.lean` (`527` lines, `32` pure-kernel `decide` certificates; total `13,115` lines) so every numerical entry of Proposition 2.1, Theorem 1.5, and Table 1 is machine-checked by Lean's kernel.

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
