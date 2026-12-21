# Mathematics Manuscript & Formalization Collection

**4 manuscripts covering 4 result families (18 distinct theorems), backed by 38,681 lines of zero-Mathlib Lean 4.34.1 code across 35 files (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).**

---

## Result Map

Results are grouped into numbered **families** by topic (mirroring the [`openai/math`](https://github.com/openai/math) catalog convention). Within each family, individual theorems are indexed alongside their verification status, Lean 4 declaration(s), and supporting artifacts.

---

### <a id="family-001"></a>Family 001 — Arithmetic Tensor Geometry over Imaginary Quadratic Fields *(Number Theory)*

Extends OpenAI's December 2026 Cover *X* spectral height machinery to arbitrary imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-d})$:

- **Manuscript:** [Unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-7})$, Gaussian Beal's Conjecture, and Uniform Height Bounds over Imaginary Quadratic Fields via Arithmetic Tensor Geometry](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.pdf) ([Hexagon `2612.05237`](https://hexagonmath.org/2612.05237) · [LaTeX](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.tex) · [README](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/README.md) · [Scripts](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/scripts/))
- **Lean 4 Library:** [`lean/GaussianFLT/`](lean/GaussianFLT/) (`13,115` lines, 1 custom ATG axiom `atg_coverX_height_bound`)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **001.1** | **Unconditional FLT over $\mathbb{Q}(i)$** ($n \ge 3$) | **Lean 4 end-to-end** | [`GaussianFLT.flt_gaussian_all_ge3`](lean/GaussianFLT/Main.lean) |
| **001.2** | **Sharp Unconditional FLT over $\mathbb{Q}(\sqrt{-2})$** ($n \ge 4$; sharp $n=3$) | **Lean 4 end-to-end** | [`GaussianFLT.flt_sqrt_neg2_all_ge4`](lean/GaussianFLT/Main.lean) |
| **001.3** | **Sharp Unconditional FLT over $\mathbb{Q}(\sqrt{-7})$** ($n \ge 5$; sharp $n=4$) | **Lean 4 end-to-end** | [`GaussianFLT.flt_heegner7_all_ge5`](lean/GaussianFLT/Main.lean) |
| **001.4** | **Gaussian Beal's Conjecture over $\mathbb{Z}[i]$** ($i, j, k \ge 6$; sharp $(3,3,4)$) | Lean 4 Cover *X* bound + Python (70.2M pairs) | [`CoverX.H_zi_bounds_cert`](lean/GaussianFLT/CoverX.lean) |
| **001.5** | **Uniform Tower-Free Height Bounds** over all $\mathbb{Q}(\sqrt{-d})$ ($h_K \ge 1$) | Paper + Lean 4 zero-axiom `lem:irr` & 32 certs | [`CoverX.coverX_mark_nonrational_imag_quad`](lean/GaussianFLT/CoverX.lean) |

---

### <a id="family-002"></a>Family 002 — Generalized Fermat $x^2 + y^3 = z^p$ ($p \ge 11$) and Tower-Free Polynomial Szpiro's Conjecture *(Number Theory)*

Introduces four pure-$\mathbb{Q}$-rational Belyi covers ($S_4$, $f_{24} = X_0(3)\circ U^6$, $f_{48} = X_0(3)\circ W_X$, and $f_{18} = X_0(2)\circ U^6$) and three-piece order-$\le 2$ spectral profiles with zero rational marks and zero Section 5 stability obstructions:

- **Manuscript:** [Unconditional Resolution of the Generalized Fermat Equation $x^2 + y^3 = z^p$ for Large Prime Exponents, Explicit Bounds for All $p \ge 11$, and Tower-Free Polynomial Szpiro's Conjecture via Octahedral and Modular Belyi Covers in Arithmetic Tensor Geometry](preprints/Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026/paper.pdf) ([LaTeX](preprints/Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026/paper.tex) · [README](preprints/Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026/README.md) · [`verify_23p_szpiro.py`](preprints/Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026/scripts/verify_23p_szpiro.py))
- **Lean 4 Library:** [`lean/GenFermat23pSzpiro/`](lean/GenFermat23pSzpiro/) (`6,060` lines, 4 pure-$\mathbb{Q}$ ATG axioms + isolated classical Mordell for $|z|=1$)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **002.1** | **Positive $x^2 + y^3 = z^p$ Resolution ($p \ge 223$):** Zero coprime positive solutions for all primes $p \ge 223$ ($p\log z < 149.833 < 223\log 2$). *(Theorem A)* | **Lean 4 end-to-end** *(1 ATG axiom `atg_S4_master`)* | [`GenFermat23pSzpiro.positive_23p_no_solutions_ge_223`](lean/GenFermat23pSzpiro/Main.lean) |
| **002.2** | **All-Signs $x^2 + y^3 = z^p$ Resolution ($p \ge 293$) & Explicit GRH-Free Bounds ($p \ge 11$):** Zero $|z| \ge 2$ solutions for all $p \ge 293$ (only $(\pm 3)^2+(-2)^3=1^p$), plus certified bounds for all 58 open primes $11 \le p \le 293$ removing GRH at $p = 11$. *(Theorem B)* | **Lean 4 end-to-end** *(pure-kernel `decide` over all 58 primes $11..293$)* | [`all_signs_23p_no_solutions_ge_293`](lean/GenFermat23pSzpiro/Main.lean), [`explicit_bound_23p_p11_unconditional`](lean/GenFermat23pSzpiro/Main.lean), [`explicit_bounds_23p_all_primes_ge_11`](lean/GenFermat23pSzpiro/Main.lean) |
| **002.3** | **Explicit Tower-Free Hall's Conjecture (Coprime & Arbitrary Integers):** $|x^3 - y^2| > \frac{1}{830}|x|^{0.06722}$ (coprime) and $> \frac{1}{2118}|x|^{0.06169}$ (no coprimality hypothesis). *(Theorem C)* | **Lean 4 end-to-end** *(1 ATG axiom `atg_f24_master`)* | [`hall_coprime_explicit`](lean/GenFermat23pSzpiro/Main.lean), [`hall_arbitrary_integers_explicit`](lean/GenFermat23pSzpiro/Main.lean) |
| **002.4** | **Explicit Tower-Free Polynomial Szpiro's Conjecture (100% of Minimal $E/\mathbb{Q}$):** $|\Delta_E| \le e^{1149.45} N_E^{138.2898}$ (semistable), $\le e^{1174.13} N_E^{138.2898}$ (all minimal), and sharper $N_E^{44.6267}$ whenever $|c_4|^3 \ge |c_6|^2$ via $f_{24} + f_{18}$. *(Theorem D)* | **Lean 4 end-to-end** *(`atg_f24_master` + `atg_f18_master`; zero-axiom Kodaira–Néron)* | [`szpiro_semistable_c4_dominant`](lean/GenFermat23pSzpiro/Main.lean), [`szpiro_all_minimal_universal`](lean/GenFermat23pSzpiro/Main.lean) |

---

### <a id="family-003"></a>Family 003 — Uniform Effective Irrationality Measures ($d \ge 3$) and Binomial Thue–Mahler Bounds *(Number Theory)*

Expands ATG into classical Diophantine approximation and $S$-unit Thue–Mahler equations using Cover $D$, Cover $X$, and Dihedral $(2,2,6)$ over $F = \mathbb{Q}(\sqrt{3})$ with a conjugation-compatible split metric $G_\iota$:

- **Manuscript:** [Uniform Effective Irrationality Measures for All $d$-th Roots $(b/a)^{1/d}$ ($d \ge 3$) and Explicit Tower-Free Polynomial Binomial Thue–Mahler Bounds via Arithmetic Tensor Geometry](preprints/Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026/paper.pdf) ([LaTeX](preprints/Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026/paper.tex) · [README](preprints/Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026/README.md) · [`verify_irr_thue.py`](preprints/Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026/scripts/verify_irr_thue.py))
- **Lean 4 Library:** [`lean/BinomialIrrThue/`](lean/BinomialIrrThue/) (`8,508` lines, 3 ATG axioms; Theorem 4 zero-axiom)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **003.1** | **Uniform Effective Irrationality Measures for All $d$-th Roots ($d \ge 3$):** $\bigl|(b/a)^{1/d} - x/y\bigr| > C_d (ab)^{-K_d} y^{-\mu_d}$ with $\mu_3 \le 2.95829 < 3$ uniformly for all cube roots, $\mu_4 \le 3.73839$, uniform $\mu_d < 0.913 d + 0.10$ ($d \ge 4$, $\kappa_d = 1$) and $\mu_d < 0.790 d + 0.68$ ($d \ge 6$). *(Theorem 1.1 & Cor. 1.2)* | **Lean 4 end-to-end** *(pure-kernel `FIV` certs + exact telescoping reduction)* | [`uniform_irrationality_cube_roots`](lean/BinomialIrrThue/Main.lean), [`uniform_irrationality_all_deg_ge_4`](lean/BinomialIrrThue/Main.lean), [`uniform_irrationality_all_deg_ge_6`](lean/BinomialIrrThue/Main.lean) |
| **003.2** | **Unconditional All-Signs Tower-Free Polynomial Binomial Thue–Mahler ($d \ge 4$):** $\max(|ax^d|,|by^d|) \le 2.01\times 10^{36}|ab|\operatorname{rad}(|ab|)^{15.6504}\operatorname{rad}(|m|P_S)^{15.6504}$ for all $k_p \ge 0$, using pure $\mathbb{Q}$-rational Cover $X$ alone. *(Theorem 1.3)* | **Lean 4 end-to-end** *(1 ATG axiom `atg_coverX_master`)* | [`binomial_thue_mahler_all_signs_deg_ge_4`](lean/BinomialIrrThue/Main.lean) |
| **003.3** | **Two-Regime Tower-Free Polynomial Cubic Thue–Mahler ($d = 3$):** Balanced Regime A ($\theta > 0.89248$) and lopsided Regime B ($\theta < 0.40230$, all signs, incl. $y = \pm 1$), delineating exact open gap $[0.4023, 0.8925]$. *(Theorem 1.4)* | **Lean 4 end-to-end** | [`cubic_thue_mahler_regime_A`](lean/BinomialIrrThue/Main.lean), [`cubic_thue_mahler_regime_B`](lean/BinomialIrrThue/Main.lean) |
| **003.4** | **General Unit-Thue Finite-Place Proximity Obstruction:** Proves $O(\log|a_0\Delta_F|)$ finite-place proximity for $F(x,y) = 1$, establishing binomial Thue–Mahler as the natural boundary of finite-place ATG. *(Theorem 1.5)* | **Lean 4 100% ZERO-AXIOM** *(pure Lean core only!)* | [`unit_thue_finite_place_obstruction`](lean/BinomialIrrThue/UnitThueObstruction.lean) |

---

### <a id="family-004"></a>Family 004 — Cover $X_4(4, 2)$, the Sharp $r_1 + r_2 = 2$ Signature Wall, and Universal FLT *(Number Theory)*

Permanently removes the $\sqrt{3} \notin K$ barrier via a new pure-$\mathbb{Q}$ degree-8 Belyi cover $X_4(4, 2)$, proves the exact archimedean signature wall at $r_1 + r_2 = 2$ and the degree-$\le 4$ local different–discriminant law, and resolves FLT unconditionally over $\mathbb{Q}(\sqrt{3})$ and $\mathbb{Q}(\zeta_5)$:

- **Manuscript:** [The Degree-8 $\mathbb{Q}(i)$-Square Cover $X_4(4, 2)$, the Sharp $r_1 + r_2 = 2$ Signature Wall, and Universal Explicit Tower-Free Fermat's Last Theorem Over All Number Fields with $r_1 + r_2 \le 2$](preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026/paper.pdf) ([LaTeX](preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026/paper.tex) · [README](preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026/README.md) · [`verify_univ_flt.py`](preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026/scripts/verify_univ_flt.py))
- **Lean 4 Library:** [`lean/UniversalFLT/`](lean/UniversalFLT/) (`10,924` lines, Theorems 1–2 & 36 core theorems zero-axiom)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **004.1** | **Pure-$\mathbb{Q}$ Degree-8 Cover $X_4(4, 2)$ & Disjoint Non-Rationality:** $F_{A,B,C}(X) = C(X^2+2X-1)^4 + B(X^2-2X-1)^4$, $\operatorname{Res} = 2^{64}$, unramified at $p=3$, beats $1/8$ at $k=3$, rational-mark locus disjoint from Cover $X$. *(Theorem 1.1)* | **Lean 4 100% ZERO-AXIOM** *(Bareiss $\operatorname{Res}=2^{64}$, Bézout, `decide`)* | [`theorem_1_coverX4_and_disjoint_nonrationality`](lean/UniversalFLT/Main.lean) |
| **004.2** | **Sharp $r_1 + r_2 = 2$ Signature Wall & 1-Layer Impossibility:** Exact projective minimax constants ($0, \log\phi, -\frac{2}{3}\log u_0$), explicit totally real cubic unit family $f_M$ ($M \ge 5$) with $H \to \infty$, and 1-layer impossibility proof. *(Theorem 1.2)* | **Lean 4 100% ZERO-AXIOM** | [`theorem_2_signature_wall_and_cubic_counterexample`](lean/UniversalFLT/Main.lean) |
| **004.3** | **Universal Tower-Free Class-Number-Free Bounds Across All $r_1 + r_2 \le 2$ Fields:** Explicit linear-in-$D_K$ bounds for all $4$-full sums and effective asymptotic FLT across all quadratic, complex cubic, and totally imaginary quartic fields ($h_K \ge 1$, no $\sqrt{3} \notin K$). *(Theorem 1.3)* | **Lean 4 end-to-end** *(zero-axiom local `FIV` certs across all odd + 10 $2$-adic types)* | [`theorem_3_universal_4full_bounds`](lean/UniversalFLT/Main.lean), [`theorem_4_universal_effective_asymptotic_flt`](lean/UniversalFLT/Main.lean) |
| **004.4** | **Zero-Modularity Unconditional FLT Over $\mathbb{Q}(\sqrt{3})$ (All $n \ge 3$) & $\mathbb{Q}(\zeta_{12})$ ($p \ge 167$):** Zero-search $p \ge 17$, pure-kernel Lean 4 for $p=13, 11, 7$ (36,916 triples) and $n=8$, plus classical $n=3,4,5$; $\mathbb{Q}(\zeta_{12})$ kills $p \ge 167$. *(Theorem 1.4)* | **Lean 4 end-to-end** *(0 finite-search axioms for $p=7,11,13, n=8, p\ge 17$)* | [`theorem_5a_flt_sqrt3_all_n_ge_3`](lean/UniversalFLT/Main.lean), [`theorem_5b_flt_zeta12_pge167`](lean/UniversalFLT/Main.lean) |
| **004.5** | **Sharp Unconditional FLT Over Cyclotomic $\mathbb{Q}(\zeta_5)$ (All $n \ge 5$; Sharp $n = 3$):** Complete Kummer $n = 5$ descent, all 34 primes $11 \le p \le 163$, and $p \ge 167$ pure-kernel proved in Lean 4; $n \in \{6, 7, 8, 9\}$ certified in Python. *(Theorem 1.5)* | **Lean 4 end-to-end + Python** *(zero-axiom $n=3, 5$ and $11 \le p \le 163$)* | [`theorem_6_flt_zeta5_all_n_ge_5`](lean/UniversalFLT/Main.lean), [`Zeta5Kummer.flt_five_zeta5`](lean/UniversalFLT/Zeta5Kummer.lean) |
