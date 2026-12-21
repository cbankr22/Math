# [Uniform Effective Irrationality Measures for All $d$-th Roots $(b/a)^{1/d}$ ($d \ge 3$) and Explicit Tower-Free Polynomial Binomial Thue–Mahler Bounds via Arithmetic Tensor Geometry](paper.pdf)

Colin Acker ([`0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`, AI-assisted with Antigravity / Gemini)  
December 21, 2026  
**Family:** [003 — Uniform Effective Irrationality Measures and Binomial Thue–Mahler Bounds](../../CONTENTS.md#family-003) (Number Theory)

## Summary of Results

This manuscript expands Arithmetic Tensor Geometry into classical Diophantine approximation and $S$-unit Thue–Mahler equations by combining Cover $D$, Cover $X$, and the Dihedral $(2,2,6)$ cover over $F = \mathbb{Q}(\sqrt{3})$ (equipped with a conjugation-compatible $F$-dependent split metric $G_\iota$ resolving the single-metric obstruction in `OAI-Height` Theorem `thm:V-relative` via `thm:V` + `lem:V-base`, together with an automatic wedge-stability proof):

1. **Theorem 1.1 & Corollary 1.2 (Result 003.1):** Uniform effective irrationality measures $\bigl|(b/a)^{1/d} - x/y\bigr| > C_d (ab)^{-K_d} y^{-\mu_d}$ with $\mu_d < d$ for **all** $d \ge 3$ and **all** $a, b \ge 1$ — in particular $\mu_3 \le 2.95829 < 3$ uniformly for every rational cube root $(b/a)^{1/3}$, $\mu_4 \le 3.73839$ (pure $\mathbb{Q}$-rational Cover $X$), uniform $\mu_d < 0.913 d + 0.10$ with $\kappa_d = 1$ for all $d \ge 4$, and $\mu_d < 0.790 d + 0.68$ for all $d \ge 6$.
2. **Theorem 1.3 (Result 003.2):** Unconditional, all-signs, tower-free polynomial binomial Thue–Mahler bound for **every** $d \ge 4$ using pure $\mathbb{Q}$-rational Cover $X$ alone: $\max(|a x^d|, |b y^d|) \le 2.01\times 10^{36} \cdot |ab| \cdot \operatorname{rad}(|ab|)^{15.6504} \cdot \operatorname{rad}(|m| P_S)^{15.6504}$ (zero dependence on $|S|$ or exponents $k_p \ge 0$).
3. **Theorem 1.4 (Result 003.3):** Two-regime tower-free polynomial cubic Thue–Mahler bounds ($d = 3$, balanced Regime A $\theta > 0.89248$ via Dihedral $(2,2,6)$ and lopsided Regime B $\theta < 0.40230$ via Cover $X$), delineating the exact open gap $\theta \in [0.4023, 0.8925]$.
4. **Theorem 1.5 (Result 003.4):** Exact finite-place proximity obstruction proving that general unit-value Thue equations $F(x, y) = 1$ have $O(\log|a_0 \Delta_F|)$ finite-place proximity independent of height, delineating binomial Thue–Mahler as the natural frontier of pure finite-place ATG (**100% zero-axiom Lean 4 proof**).

## Files

- [`paper.pdf`](paper.pdf) — Compiled 23-page manuscript (pdfLaTeX, 25 verified references).
- [`paper.tex`](paper.tex) — LaTeX source.
- [`scripts/verify_irr_thue.py`](scripts/verify_irr_thue.py) — Portable Python 3 standard-library exact `fractions.Fraction` interval verifier (certifies every constant, benchmark, stability ratio, and Thue–Mahler exponent in ~13s).

## Building the PDF & Running Verification Scripts

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

python3 scripts/verify_irr_thue.py
```

For the companion Lean 4.34.1 formalization (`BinomialIrrThue`, `8,508` lines, zero Mathlib, zero `sorry`, zero `native_decide`), see [`lean/README.md`](../../lean/README.md) and [`lean/formalization.yaml`](../../lean/formalization.yaml).

## Citation

```bibtex
@misc{Acker2026:Irrationality-Binomial-Thue-Mahler-ATG,
  author       = {Acker, Colin},
  title        = {{Uniform Effective Irrationality Measures for All $d$-th Roots $(b/a)^{1/d}$ ($d \ge 3$) and Explicit Tower-Free Polynomial Binomial Thue--Mahler Bounds via Arithmetic Tensor Geometry}},
  howpublished = {Preprint, \url{https://github.com/cbankr22/Math}},
  year         = {2026},
  month        = dec
}
```
