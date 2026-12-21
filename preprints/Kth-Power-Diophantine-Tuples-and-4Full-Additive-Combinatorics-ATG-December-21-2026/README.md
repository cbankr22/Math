# [Unconditional Non-Existence of $k$-th Power Diophantine Quadruples for All $k \ge 12$ (Zero Computer Search), Quintuples for All $k \ge 6$, Tower-Free Polynomial $k$-Full Diophantine Bounds, and Additive Indecomposability of $4$-Full Integers via Arithmetic Tensor Geometry](paper.pdf)

Colin Acker ([`0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`, AI-assisted with Antigravity / Gemini)  
December 21, 2026  
**Family:** [007 — Diophantine & Additive Combinatorics](../../CONTENTS.md#family-007) (Combinatorics / Number Theory)

## Summary of Results

This manuscript resolves four open problems spanning **Diophantine combinatorics and additive combinatorics** using strictly the published 2-layer spectral height inequality of `OAI-Height` and Covers $D$ and $X$ of `OAI-Beal` (with zero computer search and zero Baker linear forms in logarithms):

1. **Theorem 1.1 (Result 007.1 — Bugeaud–Dujella $k$-th Power Diophantine Quadruples Crushed $k \ge 177 \to k \ge 12$, Zero Search):** Proves $\lambda_2^{\mathrm{extra}} = 0$ (all $m \ge 1$) and $\lambda_3^{\mathrm{extra}} \le \frac{7}{29}$ on Cover $D$ with $a_D = 2\mathbf{1}_{[1,3)} + \mathbf{1}_{[3,7/2)}$, yielding a uniform one-line contradiction with an elementary 6-line zero-calculus algebraic gap principle: **no $k$-th power Diophantine quadruple** (and no bipartite $2 \times 2$ shifted $k$-th power configuration $\{a,b\}\times\{c,d\}$) exists for **any $k \ge 12$** ($C_k \le 3$ for all $k \ge 12$).
2. **Theorem 1.2 (Result 007.2 — $k$-th Power Diophantine Quintuples Killed for All $k \ge 6$, Zero Baker & Zero Search):** Evaluating the exact same single Cover $D$ profile $a_D$ at $k = 6$ proves **no $k$-th power Diophantine quintuple** (nor bipartite $\{a,b\}\times\{c,d,e\}$) exists for **any $k \ge 6$** ($C_k \le 4$ for all $k \ge 6$).
3. **Theorem 1.3 (Result 007.3 — Explicit Tower-Free Polynomial $k$-Full Diophantine Extension Bounds, $k \ge 4$):** For every $k \ge 4$ and all $1 \le a < b < d$ with $ad + 1, bd + 1 \in \mathcal{P}_k$ (completely beyond Baker's method), proves explicit tower-free polynomial bounds $d \le e^{C_{\mathrm{div}}(k)} a^{c_a(k)} b^{c_b(k)}$ via Cover $X$ ($k = 4$, honoring true $(1^6,3^2)/(4^3)/(4^3)$ ramification) and Cover $D$ ($k \ge 5$).
4. **Theorem 1.4 (Result 007.4 — Additive Combinatorics of $4$-Full Integers $\mathcal{P}_4$):** Proves $\log Y \le 58.1173 + 15.3014\log(Y - X)$, equivalently $Y - X \ge 0.022411\,Y^{0.065353}$, for all $1 \le X < Y \in \mathcal{P}_4$, establishing unconditionally **Ostmann-type additive indecomposability** (no infinite sumset $A + B \subseteq \mathcal{P}_4$ with $|A| \ge 2$, $\max B \le 1.74\times 10^{25}(a_2-a_1)^{15.31} - a_2$) and **non-existence of infinite Dietmann–Elsholtz Hilbert cubes** in $\mathcal{P}_4$ (every finite cube $H(a_0; a_1, \dots, a_m) \subseteq \mathcal{P}_4$ with top vertex $Y$ satisfies $a_1 \ge 0.022411\,Y^{0.065353}$ and $m < 44.62\,Y^{0.934647}$).

## Files

- [`paper.pdf`](paper.pdf) — Compiled 27-page manuscript (pdfLaTeX, 28 verified references).
- [`paper.tex`](paper.tex) — LaTeX source.
- [`scripts/verify_dioph_comb.py`](scripts/verify_dioph_comb.py) — Standalone Python 3 exact `fractions.Fraction` interval verifier (~0.75s).

## Building the PDF & Running Verification Scripts

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

python3 scripts/verify_dioph_comb.py
```

For the companion Lean 4.34.1 formalization (`DiophantineCombATG`, `7,014` lines, zero Mathlib, zero `sorry`, zero `native_decide`, audited across 49 theorems to strictly 2 published ATG axioms), see [`lean/README.md`](../../lean/README.md) and [`lean/formalization.yaml`](../../lean/formalization.yaml).

## Citation

```bibtex
@misc{Acker2026:Diophantine-Tuples-4Full-Combinatorics-ATG,
  author       = {Acker, Colin},
  title        = {{Unconditional Non-Existence of $k$-th Power Diophantine Quadruples for All $k \ge 12$ (Zero Computer Search), Quintuples for All $k \ge 6$, Tower-Free Polynomial $k$-Full Diophantine Bounds, and Additive Indecomposability of $4$-Full Integers via Arithmetic Tensor Geometry}},
  howpublished = {Preprint, \url{https://github.com/cbankr22/Math}},
  year         = {2026},
  month        = dec
}
```
