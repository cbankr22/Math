# [Unconditional Tower-Free Sub-Liouville Non-Commutative Diophantine Separation, Bourgain–Gamburd Flattening Lifts, and Target-Gate Synthesis Lower Bounds for Arithmetic Quantum Gate Groups ($PU(2)$, $PU(3)$, $U(2^m)$, $U(3^m)$) via the Modular Belyi Cover $f_{X_0(8)}$ in Arithmetic Tensor Geometry](paper.pdf)

Colin Acker ([`0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`, AI-assisted with Antigravity / Gemini)  
December 21, 2026  
**Family:** [005 — Quantum Computation & Quantum Chaos via $f_{X_0(8)}$](../../CONTENTS.md#family-005) (Mathematical Physics / Quantum Computation)

## Summary of Results

This manuscript brings Arithmetic Tensor Geometry into **mathematical physics, quantum computation, and quantum chaos** using the pure-$\mathbb{Q}$ degree-$12$ modular Belyi cover $f_{X_0(8)}(u) = \frac{4(u^4 - u^2 + 1)^3}{27 u^4(u^2 - 1)^2}$ (Euclidean metric $L = I_2$, 4 $\mathbb{Q}$-rational cusps $\{0, \infty, \pm 1\}$, zero real marks on $t < 1$, bad primes $\{2, 3\}$ only) and **strictly Part I** of `OAI-Height` (zero Section 10 / `cor:V-CM` / $L \ge 3$ jets):

1. **Theorem 1.1 (Result 005.1 — Unitarity Annihilates the $r_1 + r_2 = 2$ Signature Wall):** Over *any* totally real number field $K$ of arbitrary degree $d \ge 1$ and arbitrary class number $h_K \ge 1$, quantum unitarity ($0 < \iota_j(X)^2 < \iota_j(A)$ at all $d$ real places) forces the archimedean deficit $\Delta_\infty \equiv 0$ to vanish identically and eliminates $\log d$ via the sharpened $q = 3$ relative different bound $\tau_3 = 23/12$ ($e_{\mathrm{rel}} \neq 9$), saving $\delta_A \ge 0.072968$ (Profile A) / $\delta_B \ge 0.047131$ (Profile B) of the Liouville exponent in every degree $d \ge 1$.
2. **Theorem 1.2 (Result 005.2 — LPS / Clifford+$V$ Separation, Multi-Prime $\Gamma_S$, & Bourgain–Gamburd Flattening Lift):** Proves sharp sub-Liouville separation $d_{\mathrm{proj}}(w, I) \ge 1.426\times 10^{-2} p^{-0.9475} p^{-0.463516 n}$ for all $p \ge 5, n \ge 1$ (Clifford+$V$ $p=5$: $\ge 3.104\times 10^{-3}\cdot 5^{-0.463516 n}$), zero-$p$-dependence uniform bounds for all $n \ge 10$, $|S|$-independent $S$-unit bounds, and lifts the Bourgain–Gamburd full-ball initial non-concentration dimension $\kappa_0$ strictly above $1$ from $1.0000 \to 1.07871$.
3. **Theorem 1.3 (Result 005.3 — Single-Qubit Clifford+$T$ in Exact $T$-Count & $m$-Qubit Clifford+$T$+CNOT in $U(2^m)$):** Working in the maximal order $\mathcal{O}_{2O} \subset (-1,-1)/\mathbb{Q}(\sqrt{2})$ proves $d_{\mathrm{proj}}(U, I) \ge 3.634\times 10^{-5}\cdot 2^{-0.463516 t}$ for **all $t \ge 1$** (beating the true quaternion Liouville barrier $2^{-0.50000 t}$ and lifting Clifford+$T$'s BG dimension from $1.0000 \to 1.07871$), plus $\|U - \zeta_8^r I\|_{\mathrm{op}} \ge 2.534\times 10^{-4}\cdot 2^{-0.927032(s+2m+1)}$ for arbitrary $m$-qubit Clifford+$T$+CNOT circuits.
4. **Theorem 1.4 (Result 005.4 — All 5 Parzanchevski–Sarnak Super-Golden Gates, Evra–Parzanchevski $PU(3)$, & Degree-$3$ Cubic $m$-Qutrit Clifford+$T$+CSUM):** Certifies sub-Liouville separation across all five Parzanchevski–Sarnak lattices ($A_4, D_3, S_4, D_6, I_2$), universal degree-$d$ totally definite quaternion gate groups, Evra–Parzanchevski $PU(3)$ ($d_{PU(3),\mathrm{op}} \ge 3.914\times 10^{-4} p^{-0.9475} p^{-0.463516 n}$ via the exact $\frac{2}{5}$ $SU(3)\to PU(3)$ projection lemma), and degree-$3$ totally real cubic $m$-qutrit Clifford+$T$+CSUM over $\mathbb{Q}(2\cos\frac{2\pi}{9})$ ($\|U - \zeta_9^r I\|_{\mathrm{op}} \ge 4.889\times 10^{-9}\cdot 3^{-2.78110(k+m)}$ — breaking the cubic Liouville barrier strictly past the $r_1 + r_2 = 2$ wall!).
5. **Theorem 1.5 (Result 005.5 — Target-Gate Cross-Compilation Depth Lower Bounds):** Strictly breaks the universal Liouville synthesis depth barrier $2\log(1/\varepsilon)$ for every individual rational/quaternion target gate $g$ compiled into $\Gamma_p$ ($n \ge 2.15742\log_p(1/\varepsilon) - \log_p q - 2.0442\log_p\operatorname{rad}_{>3}(qp) - \frac{17.04}{\log p}$) or single-qubit Clifford+$T$ ($t \ge 2.15742\log_2(1/\varepsilon) - 2\log_2 q - 4.0883\log_2\operatorname{rad}_{>3}(q) - 62.92$).

## Files

- [`paper.pdf`](paper.pdf) — Compiled 31-page manuscript (pdfLaTeX, 26 verified references).
- [`paper.tex`](paper.tex) — LaTeX source.
- [`scripts/verify_quantum_gates.py`](scripts/verify_quantum_gates.py) — Standalone Python 3 exact `int` + `fractions.Fraction` interval verifier + 7 concrete gate-group stress tests (~0.21s).

## Building the PDF & Running Verification Scripts

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

python3 scripts/verify_quantum_gates.py
```

For the companion Lean 4.34.1 formalization (`QuantumGateATG`, `12,653` lines, zero Mathlib, zero `sorry`, zero `native_decide`, audited to **strictly 1 published ATG axiom** `oai_fX08_master_spectral_bound`), see [`lean/README.md`](../../lean/README.md) and [`lean/formalization.yaml`](../../lean/formalization.yaml).

## Citation

```bibtex
@misc{Acker2026:Quantum-Gate-Separation-ATG,
  author       = {Acker, Colin},
  title        = {{Unconditional Tower-Free Sub-Liouville Non-Commutative Diophantine Separation, Bourgain--Gamburd Flattening Lifts, and Target-Gate Synthesis Lower Bounds for Arithmetic Quantum Gate Groups ($PU(2)$, $PU(3)$, $U(2^m)$, $U(3^m)$) via the Modular Belyi Cover $f_{X_0(8)}$ in Arithmetic Tensor Geometry}},
  howpublished = {Preprint, \url{https://github.com/cbankr22/Math}},
  year         = {2026},
  month        = dec
}
```
