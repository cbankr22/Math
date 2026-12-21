# [Unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-7})$, Gaussian Beal's Conjecture, and Uniform Height Bounds over Imaginary Quadratic Fields via Arithmetic Tensor Geometry](paper.pdf)

Colin Acker ([`0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`, AI-assisted with Antigravity / Gemini)  
December 20, 2026 · **Hexagon:** [`hexagon:2612.05237`](https://hexagonmath.org/2612.05237) · **DOI:** [`10.5281/zenodo.25465758`](https://doi.org/10.5281/zenodo.25465758)  
**Family:** [001 — Arithmetic Tensor Geometry over Imaginary Quadratic Fields](../../CONTENTS.md#family-001) (Number Theory)

## Summary of Results

This manuscript establishes five theorems extending OpenAI's December 2026 Cover *X* Arithmetic Tensor Geometry (ATG) spectral height machinery to arbitrary imaginary quadratic number fields $K = \mathbb{Q}(\sqrt{-d})$:

1. **Theorem 1.1 (Result 001.1):** Unconditional FLT over $\mathbb{Q}(i)$ for all $n \ge 3$ — formalized end-to-end in [`lean/GaussianFLT/Main.lean`](../../lean/GaussianFLT/Main.lean) (`flt_gaussian_all_ge3`).
2. **Theorem 1.2 (Result 001.2):** Sharp unconditional FLT over $\mathbb{Q}(\sqrt{-2})$ for all $n \ge 4$ (sharp at $n = 3$) — formalized end-to-end in [`lean/GaussianFLT/Main.lean`](../../lean/GaussianFLT/Main.lean) (`flt_sqrt_neg2_all_ge4`).
3. **Theorem 1.3 (Result 001.3):** Sharp unconditional FLT over $\mathbb{Q}(\sqrt{-7})$ for all $n \ge 5$ (sharp at $n = 4$) — formalized end-to-end in [`lean/GaussianFLT/Main.lean`](../../lean/GaussianFLT/Main.lean) (`flt_heegner7_all_ge5`).
4. **Theorem 1.4 (Result 001.4):** Gaussian Beal's Conjecture over $\mathbb{Z}[i]$ for all $i, j, k \ge 6$ (sharp at $(3,3,4)$) — Cover *X* bound certified in Lean 4 + exhaustive verification in [`scripts/verify_gaussian_beal_6.py`](scripts/verify_gaussian_beal_6.py).
5. **Theorem 1.5 (Result 001.5):** Uniform tower-free height bound $H(A,B,C) < C_0(k) + \frac{1}{4(G(k)-1/12)}\log\operatorname{rad}_{\ge 5}(\Delta_K)$ across all imaginary quadratic fields of arbitrary class number $h_K \ge 1$.

## Files

- [`paper.pdf`](paper.pdf) — Compiled 18-page manuscript (pdfLaTeX).
- [`paper.tex`](paper.tex) — LaTeX source.
- [`scripts/`](scripts/) — Portable Python 3 standard-library verification suite (exact rational interval arithmetic, independent Abel/UFD cross-checks, and exhaustive Gaussian Beal verifiers).

## Building the PDF & Running Verification Scripts

```bash
# Build paper.pdf
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

# Run all independent Python verifiers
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

For the Lean 4.34.1 formalization (`13,115` lines, zero Mathlib, zero `sorry`, zero `native_decide`), see [`lean/README.md`](../../lean/README.md) and [`lean/formalization.yaml`](../../lean/formalization.yaml).

## Citation

```bibtex
@misc{Acker2026:FLT-Imaginary-Quadratic-ATG,
  author       = {Acker, Colin},
  title        = {{Unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-7})$, Gaussian Beal's Conjecture, and Uniform Height Bounds over Imaginary Quadratic Fields via Arithmetic Tensor Geometry}},
  howpublished = {Hexagon preprint \texttt{hexagon:2612.05237} (\url{https://hexagonmath.org/2612.05237})},
  doi          = {10.5281/zenodo.25465758},
  url          = {https://doi.org/10.5281/zenodo.25465758},
  year         = {2026},
  month        = dec
}
```
