# [Unconditional Resolution of the Generalized Fermat Equation $x^2 + y^3 = z^p$ for Large Prime Exponents, Explicit Bounds for All $p \ge 11$, and Tower-Free Polynomial Szpiro's Conjecture via Octahedral and Modular Belyi Covers in Arithmetic Tensor Geometry](paper.pdf)

Colin Acker ([`0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`, AI-assisted with Antigravity / Gemini)  
December 21, 2026  
**Family:** [002 — Generalized Fermat $(2,3,p)$ and Explicit Tower-Free Polynomial Szpiro's Conjecture](../../CONTENTS.md#family-002) (Number Theory)

## Summary of Results

This manuscript introduces four pure-$\mathbb{Q}$-rational Belyi covers into Arithmetic Tensor Geometry — Klein's octahedral $S_4$ cover (deg 24), the modular pullback $f_{24} = X_0(3)\circ U^6$ (deg 24), the composite $f_{48} = X_0(3)\circ W_X$ (deg 48), and $f_{18} = X_0(2)\circ U^6$ (deg 18) — together with three-piece order-$\le 2$ spectral profiles, zero-rational-mark algebraic proofs on all four covers, and a six-line Wild Extension Lemma to establish four main theorems:

1. **Theorem A (Result 002.1):** For every prime $p \ge 223$, $x^2 + y^3 = z^p$ has **no** solutions in coprime positive integers ($p\log z < 149.833 < 223\log 2$).
2. **Theorem B (Result 002.2):** For every prime $p \ge 293$, the only coprime nonzero integer solutions to $x^2 + y^3 = z^p$ (arbitrary signs) are $(\pm 3)^2 + (-2)^3 = 1^p$ ($p\log|z| < 201.223 < 293\log 2$); moreover, every prime $11 \le p \le 293$ receives an explicit tower-free height bound, removing GRH at $p = 11$ ($\log|y|^3 < 2085.37$ on $f_{48}$, $11\log z < 19422.28$ on $S_4$).
3. **Theorem C (Result 002.3):** Explicit tower-free Hall's conjecture via $f_{24}$ alone: $|x^3 - y^2| > \frac{1}{830}|x|^{0.06722}$ (coprime $x, y$) and $|x^3 - y^2| > \frac{1}{2118}|x|^{0.06169}$ (arbitrary $x, y \in \mathbb{Z}$, zero coprimality hypothesis).
4. **Theorem D (Result 002.4):** Explicit tower-free polynomial Szpiro's conjecture for **100% of all minimal elliptic curves $E/\mathbb{Q}$**, pairing $f_{24}$ ($|c_4|^3 \ge |c_6|^2$: $|\Delta_E| \le e^{374.89} N_E^{44.6267}$ semistable, $\le e^{399.57} N_E^{44.6267}$ all minimal) with $f_{18}$ ($|c_6|^2 > |c_4|^3$: $|\Delta_E| \le e^{1149.45} N_E^{138.2898}$ semistable, $\le e^{1174.13} N_E^{138.2898}$ all minimal, $|\Delta_E| \le e^{1174.13}\operatorname{rad}(\Delta_E)^{148.2898}$ universally).

## Files

- [`paper.pdf`](paper.pdf) — Compiled 24-page manuscript (pdfLaTeX, 31 verified references).
- [`paper.tex`](paper.tex) — LaTeX source.
- [`scripts/verify_23p_szpiro.py`](scripts/verify_23p_szpiro.py) — Portable Python 3 standard-library exact rational interval verifier (zero floating-point trust; certifies all identities, height excesses, all 58 primes $11 \le p \le 293$, Hall, and Szpiro in ~1.6s).

## Building the PDF & Running Verification Scripts

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

python3 scripts/verify_23p_szpiro.py
```

For the companion Lean 4.34.1 formalization (`GenFermat23pSzpiro`, `6,060` lines, zero Mathlib, zero `sorry`, zero `native_decide`), see [`lean/README.md`](../../lean/README.md) and [`lean/formalization.yaml`](../../lean/formalization.yaml).

## Citation

```bibtex
@misc{Acker2026:GenFermat23p-Szpiro-ATG,
  author       = {Acker, Colin},
  title        = {{Unconditional Resolution of the Generalized Fermat Equation $x^2 + y^3 = z^p$ for Large Prime Exponents, Explicit Bounds for All $p \ge 11$, and Tower-Free Polynomial Szpiro's Conjecture via Octahedral and Modular Belyi Covers in Arithmetic Tensor Geometry}},
  howpublished = {Preprint, \url{https://github.com/cbankr22/Math}},
  year         = {2026},
  month        = dec
}
```
