# [The Degree-8 $\mathbb{Q}(i)$-Square Cover $X_4(4, 2)$, the Sharp $r_1 + r_2 = 2$ Signature Wall, and Universal Explicit Tower-Free Fermat's Last Theorem Over All Number Fields with $r_1 + r_2 \le 2$](paper.pdf)

Colin Acker ([`0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`, AI-assisted with Antigravity / Gemini)  
December 21, 2026  
**Family:** [004 — Cover $X_4(4, 2)$, the Sharp $r_1 + r_2 = 2$ Signature Wall, and Universal FLT](../../CONTENTS.md#family-004) (Number Theory)

## Summary of Results

This manuscript removes the $\sqrt{3} \notin K$ barrier permanently from Arithmetic Tensor Geometry via a new pure-$\mathbb{Q}$ degree-8 Belyi cover $X_4(4, 2)$, proves the exact archimedean signature wall at $r_1 + r_2 = 2$ and the exact local different–discriminant law over degree $\le 4$ fields, and delivers two unconditional flagship FLT resolutions beyond imaginary quadratic fields:

1. **Theorem 1.1 (Result 004.1 — Pure-$\mathbb{Q}$ Cover $X_4(4, 2)$ & Disjoint Non-Rationality):** Introduces $F_{A,B,C}(X) = C(X^2+2X-1)^4 + B(X^2-2X-1)^4 = 0$ (Sylvester resultant $2^{64}$, 100% unramified at $p = 3$, closed-form fibre-average height $R_{X_4}$, beating $1/8$ already at $k = 3$ with $G_{X_4}(3) \ge 0.12576$), whose rational-mark locus $-B/C \in (\mathbb{Q}^\times)^4$ is disjoint from Cover $X$'s $\mathbb{Q}(\sqrt{3})\setminus\mathbb{Q}$ (**zero-axiom Lean 4 proof**).
2. **Theorem 1.2 (Result 004.2 — Sharp $r_1 + r_2 = 2$ Signature Wall & 1-Layer Impossibility):** Proves exact projective class-number-free minimax constants $\Lambda(0,1)=0$, $\Lambda(2,0)=\Lambda(0,2)=\log\phi$, $\Lambda(1,1) = -\frac{2}{3}\log u_0$, the explicit totally real cubic unit counterexample family $f_M(x) = x^3 - Mx^2 + (M-1)x + 1$ ($M \ge 5$) proving $\Lambda(r_1, r_2) = +\infty$ for $r_1 + r_2 \ge 3$, and the 1-line homogeneity proof that no pure 1-layer profile can yield discriminant-free bounds (**zero-axiom Lean 4 proof**).
3. **Theorem 1.3 (Result 004.3 — Universal Tower-Free, Class-Number-Free Bounds Across All $r_1 + r_2 \le 2$ Fields):** Proves explicit linear-in-$D_K$ bounds ($D_K = \frac{1}{d}\log|\operatorname{Disc}(K)|$, arbitrary class number $h_K \ge 1$, zero $\sqrt{3} \notin K$ restriction) for all $4$-full sums and effective asymptotic FLT across all imaginary quadratic ($p < 69.9 + 63.1 D_K$), real quadratic ($p < 108.8 + 90.9 D_K$), complex cubic ($p < 289.1 + 233.4 D_K$), and totally imaginary quartic ($p < 324.0 + 259.3 D_K$) fields.
4. **Theorem 1.4 (Result 004.4 — Zero-Modularity Unconditional FLT Over $\mathbb{Q}(\sqrt{3})$ and $\mathbb{Q}(\zeta_{12})$ Cutoff):** Resolves $x^n + y^n = z^n$ unconditionally for **all $n \ge 3$** over $\mathbb{Q}(\sqrt{3})$ with zero modularity (zero-search $p \ge 17$, pure-kernel Lean 4 eliminations of $p = 13, 11, 7$ [36,916 triples] and $n = 8$, plus classical $n = 3, 4, 5$), and eliminates all non-root-of-unity FLT primes $p \ge 167$ over $\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{3})$.
5. **Theorem 1.5 (Result 004.5 — Sharp Unconditional FLT Over Cyclotomic $\mathbb{Q}(\zeta_5)$):** Resolves $x^n + y^n = z^n$ unconditionally for **all $n \ge 5$** over the degree-4 CM cyclotomic field $\mathbb{Q}(\zeta_5)$ (sharp at $n = 3$ via $\bigl(\frac{9+\sqrt{5}}{2}\bigr)^3 + \bigl(\frac{9-\sqrt{5}}{2}\bigr)^3 = 6^3$; Kummer $n = 5$, all 34 primes $11 \le p \le 163$, and $p \ge 167$ pure-kernel proved in Lean 4; $n \in \{6, 7, 8, 9\}$ exhaustively certified in `scripts/verify_zeta5_low_exp.py`).

## Files

- [`paper.pdf`](paper.pdf) — Compiled 25-page manuscript (pdfLaTeX, 22 verified references).
- [`paper.tex`](paper.tex) — LaTeX source.
- [`scripts/verify_univ_flt.py`](scripts/verify_univ_flt.py) — Portable Python 3 exact `fractions.Fraction` interval verifier covering Parts 1–7 (~1.2s).
- [`scripts/verify_zeta5_low_exp.py`](scripts/verify_zeta5_low_exp.py) — Companion exact integer verifier covering $\mathbb{Q}(\zeta_5)$ low exponents $n \in \{6, 7, 8, 9\}$ (~2.3s).

## Building the PDF & Running Verification Scripts

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

python3 scripts/verify_univ_flt.py
python3 scripts/verify_zeta5_low_exp.py
```

For the companion Lean 4.34.1 formalization (`UniversalFLT`, `10,924` lines, zero Mathlib, zero `sorry`, zero `native_decide`), see [`lean/README.md`](../../lean/README.md) and [`lean/formalization.yaml`](../../lean/formalization.yaml).

## Citation

```bibtex
@misc{Acker2026:CoverX4-Universal-FLT-ATG,
  author       = {Acker, Colin},
  title        = {{The Degree-8 $\mathbb{Q}(i)$-Square Cover $X_4(4, 2)$, the Sharp $r_1 + r_2 = 2$ Signature Wall, and Universal Explicit Tower-Free Fermat's Last Theorem Over All Number Fields with $r_1 + r_2 \le 2$}},
  howpublished = {Preprint, \url{https://github.com/cbankr22/Math}},
  year         = {2026},
  month        = dec
}
```
