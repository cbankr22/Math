# [Unconditional Tower-Free Logarithmic Lower Bounds for Non-Wall–Sun–Sun Primes, Universal Real-Quadratic Non-Lucas–Wieferich Primes, and Graves–Murty Primes in Arithmetic Progressions via Arithmetic Tensor Geometry](paper.pdf)

Colin Acker ([`0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`, AI-assisted with Antigravity / Gemini)  
December 21, 2026  
**Family:** [008 — Cryptographic Primality Testing & Lucas–Wieferich Primes](../../CONTENTS.md#family-008) (Computational Number Theory / Cryptography)

## Summary of Results

Using a **single published external ATG progression theorem** (`OAI-EMW` Theorem 15.3, eq. `A:primitive`, zero new Belyi covers, zero computer search, zero six-level tower) together with elementary Lucas periodicity, rank-of-apparition arithmetic in $(\mathbb{Z}/p\mathbb{Z})[X]/(X^2 - PX + Q)$, and an exact repetition-bounded counting lemma, this manuscript resolves three open problems in computational number theory and cryptographic primality testing (Baillie–PSW, Wall 1960, Sun–Sun 1992, Graves–Murty 2013, Ding 2019):

1. **Theorem 1.1 (Result 008.1 — First Unconditional Tower-Free $\gg \log X$ Lower Bound for Non-Wall–Sun–Sun Primes):** For every real $X \ge 2$, letting $\mathcal{W}_{\mathrm{Fib}}(X) := \#\{p \le X : p \neq 2, 5,\; p^2 \nmid F_{p - (p/5)}\}$, proves
   $$\mathcal{W}_{\mathrm{Fib}}(X) > \frac{5 - \sqrt{10}}{36\log\varphi}\log X - 22.15 > 0.106081\log X - 22.15.$$
2. **Theorem 1.2 & Corollary 1.3 (Result 008.2 — Universal Real-Quadratic Non-Lucas–Wieferich Primes for Every Fundamental Unit $\varepsilon_d$):** For every $(P \ge 1, Q = \pm 1, \Delta = P^2 - 4Q > 0 \text{ non-square})$ — covering the fundamental unit $\varepsilon_d$ of every real quadratic field $\mathbb{Q}(\sqrt{d})$ — and every real $X \ge 2$, proves
   $$\mathcal{W}_{P,Q}(X) > \frac{5 - \sqrt{10}}{36\log\alpha}\log X - \frac{18.668 + 2.3875\log\operatorname{rad}_{\mathrm{odd}}(\Delta)}{2\log\alpha} - 0.29.$$
3. **Theorem 1.4 (Result 008.3 — Quantitative Tower-Free Graves–Murty $\gg \log X$ Lower Bounds in Arithmetic Progressions):**
   - **Part A (Base-$a$ Non-Wieferich $p \equiv 1 \pmod k$):** For every $a \ge 2$, every odd $k \ge 1$ with $\sigma(k) = \sum_{q\mid k} \frac{1}{q} < 0.119$ (all prime powers $q^m$ with $q \ge 11$ plus composites such as $407, 377$), and every $X \ge 2$: $M_a(X; k, 1) > \frac{0.119 - \sigma(k)}{k\log a}\log X - (\frac{9.84}{k} + 1.119)$.
   - **Part B (Non-Wall–Sun–Sun / Non-Lucas–Wieferich $p \equiv (\Delta/p) \pmod{4k}$):** For every $(P, Q)$ as above, every odd $k \ge 1$ with $\sigma(k) < \frac{5-\sqrt{10}}{9} \approx 0.20419137$ (all prime powers $q^m$ with **$q \ge 5$** plus composites such as $119, 133$), and every $X \ge 2$, gives explicit $\gg \log X$ bounds, specializing for Fibonacci at $k = 5^m$ ($m \ge 1$) to $\mathcal{W}_{\mathrm{Fib}}(X; 4\cdot 5^m) > \frac{0.0021775}{5^m}\log X - (\frac{19.5476}{5^m} + 0.29)$.

## Files

- [`paper.pdf`](paper.pdf) — Compiled 21-page manuscript (pdfLaTeX, 23 verified references).
- [`paper.tex`](paper.tex) — LaTeX source.
- [`scripts/verify_wall_sun_sun.py`](scripts/verify_wall_sun_sun.py) — Standalone Python 3 exact `fractions.Fraction` verifier + direct arithmetic checks across Fibonacci, 10 real quadratic fundamental units, and AP witnesses (~0.03s).

## Building the PDF & Running Verification Scripts

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

python3 scripts/verify_wall_sun_sun.py
```

For the companion Lean 4.34.1 formalization (`WallSunSunATG`, `8,600` lines, zero Mathlib, zero `sorry`, zero `native_decide`, audited across all theorems to strictly 2 published `OAI-EMW` axioms), see [`lean/README.md`](../../lean/README.md) and [`lean/formalization.yaml`](../../lean/formalization.yaml).

## Citation

```bibtex
@misc{Acker2026:Non-Wall-Sun-Sun-Lucas-Wieferich-ATG,
  author       = {Acker, Colin},
  title        = {{Unconditional Tower-Free Logarithmic Lower Bounds for Non-Wall--Sun--Sun Primes, Universal Real-Quadratic Non-Lucas--Wieferich Primes, and Graves--Murty Primes in Arithmetic Progressions via Arithmetic Tensor Geometry}},
  howpublished = {Preprint, \url{https://github.com/cbankr22/Math}},
  year         = {2026},
  month        = dec
}
```
