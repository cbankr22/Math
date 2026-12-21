# [Unconditional Uniform Strong Dynamical Zsigmondy Theorems, Finite-Index Arboreal Galois Representations for $z^d + c$, and Tower-Free Polynomial $S$-Integral Orbit Bounds via Arithmetic Tensor Geometry](paper.pdf)

Colin Acker ([`0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`, AI-assisted with Antigravity / Gemini)  
December 21, 2026  
**Family:** [006 — Arithmetic Dynamics & Arboreal Galois Theory](../../CONTENTS.md#family-006) (Arithmetic Dynamics / Number Theory)

## Summary of Results

This manuscript expands Arithmetic Tensor Geometry into **arithmetic dynamics and arboreal Galois theory**, using strictly Part I of `OAI-Height` and `OAI-Beal` across the three pure-$\mathbb{Q}$ modular covers $f_{24}$, $f_{X_0(8)}$, and $f_{18}$ (zero Section 10 / `cor:V-CM` / $L \ge 3$ jets / six-level tower):

1. **Theorem 1A (Result 006.1 — Unconditional Uniform Strong Dynamical Zsigmondy for $z^d + c$, ALL $d \ge 2$):** Via an 8-line exact $K = 1$ universal growth trichotomy over 100% of non-PCF $c \in \mathbb{Q}$ and all $d \ge 2$ (plus exact-multiplicity rigid divisibility valid for all $p \nmid ab$ including $p \mid d$), proves: for the Mandelbrot family ($d = 2$), every $n \ge 11$ admits a primitive prime divisor $p \mid A_n$ of order $v_p(A_n) \in \{1, 2\}$ ($\max\mathcal{Z}^{(3)}(f_c, 0) \le 10$, 100% pure ATG); for every $d \ge 3$, every $n \ge N_0^{\mathrm{ATG}}(d)$ (all non-PCF $c \in \mathbb{Q}$) and $n \ge N_0^{\mathrm{gal}}(d)$ ($c \neq \pm 1$) admits a primitive prime divisor $p \parallel A_n$ ($p \nmid d$), with **$N_0^{\mathrm{gal}}(d) = 3$ and $N_0^{\mathrm{ATG}}(d) = 4$ for every $d \ge 20$ to infinity** ($N_0(d) = 4$ for all $d \ge 18$ via 5 `decide`-verified modular witnesses).
2. **Theorem 1B (Result 006.2 — Unconditional Stability, Uniform Finite-Index Arboreal Galois, & Exact Prime-Divisor Density Dichotomy):** For every odd prime $d \ge 3$ and every $c \in \mathbb{Q}$ with $-c \notin (\mathbb{Q}^\times)^d$: (i) every iterate $f_c^k(z)$ is irreducible over $\mathbb{Q}$ and $K = \mathbb{Q}(\zeta_d)$ (arbitrary denominator $b \ge 1$); (ii) $\operatorname{Gal}(K_n/K_{n-1}) \cong (\mathbb{Z}/d\mathbb{Z})^{d^{n-1}}$ for all $n \ge N_0^{\mathrm{gal}}(d)$, giving uniform arboreal index $\le d^{\frac{d^N-1}{d-1}-N}$ (**$\le d^{d-1}$ for every odd prime $d \ge 23$**); and (iii) resolves the exact prime-divisor density dichotomy: primes $p \equiv 1 \pmod d$ dividing $\{f_c^n(x_0)\}$ have natural density $0$ for every $x_0 \in \mathbb{Q}(\zeta_d)$, while 100% of primes $p \not\equiv 1 \pmod d$ ($p \nmid b$) divide $\{f_c^n(0)\}$, giving **exact natural density $\frac{d-2}{d-1}$** over $\mathbb{Q}$.
3. **Theorem 2 (Result 006.3 — Tower-Free, $|S|$-Independent Polynomial Silverman $S$-Integral Orbit Bounds):** For every quadratic $f(z) = Az^2 + Bz + C \in \mathbb{Q}[z]$ (conjugated to $w^2 + c$), every non-exceptional $\beta \in \mathbb{Q}$, and every finite set of primes $S$, proves $h(w_{n-1}) \le 575 + 69.15\log\operatorname{rad}_{>3}(a'b'b v_0) + \frac{1}{2} h(c') + 51.86\log\operatorname{rad}_{>3}(P_{S'})$, and $h(w_{n-1}) \le \frac{1}{d}(375 + 44.63\log\operatorname{rad}_{>3}(a'b'b v_0) + h(c') + 44.63\log\operatorname{rad}_{>3}(P_S))$ for $z^d + c$ ($d \ge 3$), isolating Silverman's unique polynomial exception $f \sim z^d, \beta' = 0$.
4. **Section 7 (Result 006.4 — Companion Elliptic Dynamics):** Universal tower-free Szpiro ratio $\sigma_E \le 627.95 < 628$ ($N_E \ge 11$) feeding into Hindry–Silverman and Ingram–Silverman EDS Zsigmondy, plus direct $P$-independent polynomial bounds on powerful ($2$-full) EDS terms on Mordell curves $y^2 = x^3 + B$ via $f_{48}$ and $f_{X_0(8)}$ at $m = 12$ ($C_H \le 732.67, \beta \le 75.43$).

## Files

- [`paper.pdf`](paper.pdf) — Compiled 31-page manuscript (pdfLaTeX, 30 verified references).
- [`paper.tex`](paper.tex) — LaTeX source.
- [`scripts/verify_arith_dynamics.py`](scripts/verify_arith_dynamics.py) — Standalone Python 3 exact `int` + `fractions.Fraction` verifier covering all covers, 60 critical orbits, 1,103 $K=1$ growth pairs, all cutoffs to infinity, and 26 $S$-integral points (~0.55s).

## Building the PDF & Running Verification Scripts

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

python3 scripts/verify_arith_dynamics.py
```

For the companion Lean 4.34.1 formalization (`ArithDynamicsATG`, `12,814` lines, zero Mathlib, zero `sorry`, zero `native_decide`, audited across 52 zero-axiom core theorems and 11 headline theorems), see [`lean/README.md`](../../lean/README.md) and [`lean/formalization.yaml`](../../lean/formalization.yaml).

## Citation

```bibtex
@misc{Acker2026:Arithmetic-Dynamics-Arboreal-Galois-ATG,
  author       = {Acker, Colin},
  title        = {{Unconditional Uniform Strong Dynamical Zsigmondy Theorems, Finite-Index Arboreal Galois Representations for $z^d + c$, and Tower-Free Polynomial $S$-Integral Orbit Bounds via Arithmetic Tensor Geometry}},
  howpublished = {Preprint, \url{https://github.com/cbankr22/Math}},
  year         = {2026},
  month        = dec
}
```
