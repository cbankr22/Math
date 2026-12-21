# Mathematics Manuscript & Formalization Collection

**1 manuscript covering 1 result family (5 distinct theorems — 3 Fermat's Last Theorems end-to-end formalized in Lean 4.34.1).**

---

## Result Map

Results are grouped into numbered **families** by topic (mirroring the [`openai/math`](https://github.com/openai/math) catalog convention). Within each family, individual theorems and standalone results are indexed alongside their verification status, Lean 4 declaration, and supporting artifacts.

---

### <a id="family-001"></a>Family 001 — Arithmetic Tensor Geometry over Imaginary Quadratic Fields *(Number Theory)*

Extends OpenAI's December 2026 Cover *X* spectral height machinery to arbitrary imaginary quadratic number fields $K = \mathbb{Q}(\sqrt{-d})$ (resolving the $i \in \mathbb{Q}(i)$ mark non-rationality obstruction and wildly ramified $p = 2$ / ramified $p \ge 5$ local derivative losses), and combines the resulting explicit height bounds with a $2$-adic Abel lower bound, classical and new low-exponent elliptic descents, and pure-kernel Lean 4 eliminations to establish **five distinct theorems**:

- **Manuscript:** [Unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-7})$, Gaussian Beal's Conjecture, and Uniform Height Bounds over Imaginary Quadratic Fields via Arithmetic Tensor Geometry](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.pdf) ([Hexagon `2612.05237`](https://hexagonmath.org/2612.05237) · [LaTeX](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.tex) · [Preprint README](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/README.md) · [Python Verifiers](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/scripts/))
- **Lean 4 Library:** [`lean/GaussianFLT/`](lean/GaussianFLT/) (`13,115` lines, Lean 4.34.1, zero Mathlib, zero `sorry`, zero `native_decide`, single custom axiom `GaussianFLT.atg_coverX_height_bound`)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **001.1** | **Unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$:** $x^n + y^n = z^n$ has no solutions in $\mathbb{Q}(i)^\times$ for any integer $n \ge 3$. *(Paper Theorem 1.1)* | **Lean 4 end-to-end** *(1 ATG axiom; $n=3,4$, $p=5,7$ bounded & Abel zero-axiom)* | [`GaussianFLT.flt_gaussian_all_ge3`](lean/GaussianFLT/Main.lean), [`flt_gaussian_field_all_ge3`](lean/GaussianFLT/Main.lean) |
| **001.2** | **Sharp Unconditional Fermat's Last Theorem over $\mathbb{Q}(\sqrt{-2})$:** $x^n + y^n = z^n$ has no solutions in $\mathbb{Q}(\sqrt{-2})^\times$ for any $n \ge 4$. Sharp at $n=3$: $(1+\sqrt{-2})^3 + (-1+\sqrt{-2})^3 = (-\sqrt{-2})^3$. *(Paper Theorem 1.2)* | **Lean 4 end-to-end** *(1 ATG axiom; new double-chord $n=4$ descent, $p=5,7$, $n=6,9$ bounded & sharpness zero-axiom)* | [`GaussianFLT.flt_sqrt_neg2_all_ge4`](lean/GaussianFLT/Main.lean), [`flt_sqrt_neg2_field_all_ge4`](lean/GaussianFLT/Main.lean), [`SqrtNeg2.sharpness_cube_solution`](lean/GaussianFLT/Basic.lean) |
| **001.3** | **Sharp Unconditional Fermat's Last Theorem over $\mathbb{Q}(\sqrt{-7})$:** $x^n + y^n = z^n$ has no solutions in $\mathbb{Q}(\sqrt{-7})^\times$ for any $n \ge 5$. Sharp at $n=4$: $\bigl(\frac{1+\sqrt{-7}}{2}\bigr)^4 + \bigl(\frac{1-\sqrt{-7}}{2}\bigr)^4 = 1^4$. *(Paper Theorem 1.3)* | **Lean 4 end-to-end** *(1 ATG axiom; $p=5,7,11$, $n=6,8,9$ bounded & sharpness zero-axiom)* | [`GaussianFLT.flt_heegner7_all_ge5`](lean/GaussianFLT/Main.lean), [`flt_heegner7_field_all_ge5`](lean/GaussianFLT/Main.lean), [`Heegner7.sharpness_fourth_solution`](lean/GaussianFLT/Basic.lean) |
| **001.4** | **Gaussian Beal's Conjecture for $i, j, k \ge 6$:** $u x^i + v y^j = w z^k$ has no coprime nonzero solutions in $\mathbb{Z}[i]$ for any $i, j, k \ge 6$ and $u, v, w \in \mathbb{Z}[i]^\times$. Sharp at $(3,3,4)$ via $(-2-i)^3+(-2+i)^3=(1+i)^4$. *(Paper Theorem 1.4)* | **Lean 4 height bound + exhaustive Python** *(70,214,114 pairs up to $M \le 1.7\times 10^{13}$, plus unbucketed $i,j,k \ge 7$ check)* | [`CoverX.H_zi_bounds_cert`](lean/GaussianFLT/CoverX.lean), [`GaussInt.sharpness_counterexample_334`](lean/GaussianFLT/Basic.lean), [`verify_gaussian_beal_6.py`](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/scripts/verify_gaussian_beal_6.py) |
| **001.5** | **Uniform Tower-Free Height Bounds over All Imaginary Quadratic Fields:** For every $K = \mathbb{Q}(\sqrt{-d})$ (arbitrary class number $h_K \ge 1$) and every primitive $k$-full sum $A = B + C$ in $\mathcal{O}_K$ ($k \ge 4$), $H(A,B,C) < C_0(k) + \frac{1}{4(G(k)-1/12)}\log\operatorname{rad}_{\ge 5}(\Delta_K)$ (e.g., $C_0(4) = 57.431$, $C_1(4) = 10.436$). *(Paper Theorem 1.5)* | **Paper proof + Lean 4 zero-axiom irrationality & 32 rational certificates** *(depends on OpenAI's ATG Theorem 3.3)* | [`CoverX.coverX_mark_nonrational_imag_quad`](lean/GaussianFLT/CoverX.lean), [`CoverX.H_unif_bounds_cert`](lean/GaussianFLT/CoverX.lean) |

#### Notable Standalone Zero-Axiom Sub-Results in Family 001
The following classical and new algebraic number theory theorems are formally verified in Lean 4 with **zero custom axioms** (strictly `[propext, Classical.choice, Quot.sound]`, independent of ATG):
- **Fermat's Last Theorem for $n = 3$ over $\mathbb{Q}(i)$** via $3$-isogeny descent proving $E^{(-1)}(\mathbb{Q}) = \{\mathcal{O}\}$ on $y^2 = x^3 + 432$ ([`GaussianFLT.flt_three_gaussian`](lean/GaussianFLT/DescentThree.lean), [`curve_X3_add_432_no_rat`](lean/GaussianFLT/DescentThree.lean)).
- **Fermat's Last Theorem for $n = 4$ over $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-2})$** via Hilbert descent and a new double-chord reduction to $a^4 \pm b^4 \neq c^2$ ([`GaussInt.flt_four_gaussian`](lean/GaussianFLT/DescentFour.lean), [`flt_sqrt_neg2_four`](lean/GaussianFLT/Main.lean)).
- **Cover *X* mark non-rationality for every field with $K \cap \mathbb{R} = \mathbb{Q}$**, resolving the $i \in \mathbb{Q}(i)$ obstruction ([`CoverX.coverX_mark_nonrational_imag_quad`](lean/GaussianFLT/CoverX.lean)).
- **$2$-Adic Abel lower bound** $\max(\operatorname{Nm} x, \operatorname{Nm} y, \operatorname{Nm} z) \ge 2^{p-2}$ for all odd $p \ge 3$ over $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{-2}]$, and $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$ ([`AbelAndFinite.lean`](lean/GaussianFLT/AbelAndFinite.lean)).
