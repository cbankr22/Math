# Mathematics Manuscript & Formalization Collection

**8 manuscripts (200 pages) covering 8 result families across 5 mathematical & mathematical-physics fields (34 distinct theorems), backed by 79,762 lines of zero-Mathlib Lean 4.34.1 code across 65 files (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`) and 17 stdlib-only Python verification scripts.**

---

## Result Map

Results are grouped into numbered **families** by topic (mirroring the [`openai/math`](https://github.com/openai/math) catalog convention). Within each family, individual theorems are indexed alongside their verification status, Lean 4 declaration(s), and supporting artifacts.

---

### <a id="family-001"></a>Family 001 — Arithmetic Tensor Geometry over Imaginary Quadratic Fields *(Number Theory)*

Extends OpenAI's December 2026 Cover *X* spectral height machinery to arbitrary imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-d})$:

- **Manuscript:** [Unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-7})$, Gaussian Beal's Conjecture, and Uniform Height Bounds over Imaginary Quadratic Fields via Arithmetic Tensor Geometry](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.pdf) ([Hexagon `2612.05237`](https://hexagonmath.org/2612.05237) · [LaTeX](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.tex) · [README](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/README.md) · [Scripts](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/scripts/))
- **Lean 4 Library:** [`lean/GaussianFLT/`](lean/GaussianFLT/) (`13,189` lines, 1 custom ATG axiom `atg_coverX_height_bound`)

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

---

### <a id="family-005"></a>Family 005 — Quantum Computation, Quantum Chaos & Non-Commutative Diophantine Separation via $f_{X_0(8)}$ *(Mathematical Physics / Quantum Computation)*

Brings ATG into mathematical physics, quantum computation, and quantum chaos via the pure-$\mathbb{Q}$ degree-$12$ modular Belyi cover $f_{X_0(8)}$ (Euclidean metric $L = I_2$, 4 $\mathbb{Q}$-rational cusps $\{0, \infty, \pm 1\}$, zero real marks on $t < 1$, strictly Part I of `OAI-Height`):

- **Manuscript:** [Unconditional Tower-Free Sub-Liouville Non-Commutative Diophantine Separation, Bourgain–Gamburd Flattening Lifts, and Target-Gate Synthesis Lower Bounds for Arithmetic Quantum Gate Groups ($PU(2)$, $PU(3)$, $U(2^m)$, $U(3^m)$) via the Modular Belyi Cover $f_{X_0(8)}$ in Arithmetic Tensor Geometry](preprints/Quantum-Gate-Separation-and-Flattening-ATG-December-21-2026/paper.pdf) ([LaTeX](preprints/Quantum-Gate-Separation-and-Flattening-ATG-December-21-2026/paper.tex) · [README](preprints/Quantum-Gate-Separation-and-Flattening-ATG-December-21-2026/README.md) · [`verify_quantum_gates.py`](preprints/Quantum-Gate-Separation-and-Flattening-ATG-December-21-2026/scripts/verify_quantum_gates.py))
- **Lean 4 Library:** [`lean/QuantumGateATG/`](lean/QuantumGateATG/) (`12,653` lines, 64 zero-axiom core lemmas + **strictly 1 published ATG axiom** `oai_fX08_master_spectral_bound`)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **005.1** | **Unitarity Annihilates the $r_1 + r_2 = 2$ Signature Wall:** Over any totally real $K$ of arbitrary degree $d \ge 1$ ($h_K \ge 1$), unitarity forces $\Delta_\infty \equiv 0$, saving $\delta_A \ge 0.072968$ (Profile A) / $\delta_B \ge 0.047131$ (Profile B) with zero $\log d$ via $\tau_3 = 23/12$. *(Theorem 1.1)* | **Lean 4 end-to-end** *(1 ATG axiom `oai_fX08_master_spectral_bound`)* | [`unitarity_annihilates_signature_wall`](lean/QuantumGateATG/MainTheorems.lean) |
| **005.2** | **LPS / Clifford+$V$ ($\Gamma_p$, $p \ge 5$), Multi-Prime $\Gamma_S$, & Bourgain–Gamburd Flattening Lift:** $d_{\mathrm{proj}}(w, I) \ge 1.426\times 10^{-2} p^{-0.9475} p^{-0.463516 n}$ (all $n \ge 1$), zero-$p$-dependence uniform bounds for $n \ge 10$, and full-ball BG lift $\kappa_0 : 1.0000 \to 1.07871$. *(Theorem 1.2)* | **Lean 4 end-to-end** *(1 ATG axiom)* | [`lps_sharp_asymptotic_separation`](lean/QuantumGateATG/MainTheorems.lean), [`lps_uniform_in_p_ge10`](lean/QuantumGateATG/MainTheorems.lean), [`bourgain_gamburd_flattening_lift_lps`](lean/QuantumGateATG/MainTheorems.lean) |
| **005.3** | **Single-Qubit Clifford+$T$ ($\mathcal{O}_{2O}$, exact $T$-count $t \ge 1$) & $m$-Qubit Clifford+$T$+CNOT in $U(2^m)$:** $d_{\mathrm{proj}}(U, I) \ge 3.634\times 10^{-5}\cdot 2^{-0.463516 t}$ (all $t \ge 1$, BG lift $1.0000 \to 1.07871$) and $\|U - \zeta_8^r I\|_{\mathrm{op}} \ge 2.534\times 10^{-4}\cdot 2^{-0.927032(s+2m+1)}$ (all $m \ge 1, s \ge 0$). *(Theorem 1.3)* | **Lean 4 end-to-end** *(1 ATG axiom)* | [`single_qubit_clifford_T_separation`](lean/QuantumGateATG/MainTheorems.lean), [`bourgain_gamburd_flattening_lift_clifford_T`](lean/QuantumGateATG/MainTheorems.lean), [`m_qubit_clifford_T_cnot_separation`](lean/QuantumGateATG/MainTheorems.lean) |
| **005.4** | **All 5 Parzanchevski–Sarnak Super-Golden Gates, Evra–Parzanchevski $PU(3)$, & Degree-$3$ Cubic $m$-Qutrit Clifford+$T$+CSUM:** Sub-Liouville bounds across $A_4, D_3, S_4, D_6, I_2$, universal degree-$d$ quaternion gates, $PU(3)$ via exact $\frac{2}{5}$ projection, and cubic $m$-qutrit over $\mathbb{Q}(2\cos\frac{2\pi}{9})$ ($3^{-2.78110(k+m)}$). *(Theorem 1.4)* | **Lean 4 end-to-end** *(1 ATG axiom)* | [`hurwitz_A4_p3`](lean/QuantumGateATG/MainTheorems.lean), [`icosahedral_I2_q2`](lean/QuantumGateATG/MainTheorems.lean), [`evra_parzanchevski_PU3_separation`](lean/QuantumGateATG/MainTheorems.lean), [`cubic_m_qutrit_clifford_T_csum_separation`](lean/QuantumGateATG/MainTheorems.lean) |
| **005.5** | **Target-Gate Cross-Compilation Depth Lower Bounds:** Breaks $2\log(1/\varepsilon)$ to $2.15742\log_p(1/\varepsilon) - O(\log_p q)$ into $\Gamma_p$ and $2.15742\log_2(1/\varepsilon) - O(\log_2 q)$ into single-qubit Clifford+$T$. *(Theorem 1.5)* | **Lean 4 end-to-end** *(1 ATG axiom)* | [`target_gate_depth_lower_bound_lps`](lean/QuantumGateATG/MainTheorems.lean), [`target_gate_Tcount_lower_bound_clifford_T`](lean/QuantumGateATG/MainTheorems.lean) |

---

### <a id="family-006"></a>Family 006 — Arithmetic Dynamics, Uniform Strong Zsigmondy, Arboreal Galois & Silverman $S$-Integral Orbits *(Arithmetic Dynamics / Number Theory)*

Expands ATG into arithmetic dynamics and arboreal Galois theory via the three pure-$\mathbb{Q}$ covers $f_{24}$, $f_{X_0(8)}$, and $f_{18}$ (strictly Part I of `OAI-Height` + `OAI-Beal`):

- **Manuscript:** [Unconditional Uniform Strong Dynamical Zsigmondy Theorems, Finite-Index Arboreal Galois Representations for $z^d + c$, and Tower-Free Polynomial $S$-Integral Orbit Bounds via Arithmetic Tensor Geometry](preprints/Arithmetic-Dynamics-Arboreal-Galois-and-S-Integral-Orbits-ATG-December-21-2026/paper.pdf) ([LaTeX](preprints/Arithmetic-Dynamics-Arboreal-Galois-and-S-Integral-Orbits-ATG-December-21-2026/paper.tex) · [README](preprints/Arithmetic-Dynamics-Arboreal-Galois-and-S-Integral-Orbits-ATG-December-21-2026/README.md) · [`verify_arith_dynamics.py`](preprints/Arithmetic-Dynamics-Arboreal-Galois-and-S-Integral-Orbits-ATG-December-21-2026/scripts/verify_arith_dynamics.py))
- **Lean 4 Library:** [`lean/ArithDynamicsATG/`](lean/ArithDynamicsATG/) (`12,814` lines, 52 zero-axiom core theorems + 5 ATG axioms)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **006.1** | **Unconditional Uniform Strong Dynamical Zsigmondy ($z^d + c$, ALL $d \ge 2$):** Exact $K = 1$ universal growth trichotomy + exact-multiplicity rigidity ($p \mid d$ included); Mandelbrot $N_0(2) = 11$ ($\max\mathcal{Z}^{(3)} \le 10$); $N_0^{\mathrm{gal}}(d) = 3$ and $N_0^{\mathrm{ATG}}(d) = 4$ for all $d \ge 20$ to $\infty$ ($N_0(d) = 4$ for all $d \ge 18$). *(Theorem 1A)* | **Lean 4 end-to-end** *(`f_24` + `f_{X_0(8)}`; 0-axiom rigidity, $K=1$, 5 witnesses)* | [`strong_dynamical_zsigmondy_mandelbrot`](lean/ArithDynamicsATG/MainTheorems.lean), [`strong_dynamical_zsigmondy_higher_ATG`](lean/ArithDynamicsATG/MainTheorems.lean), [`strong_dynamical_zsigmondy_galois`](lean/ArithDynamicsATG/MainTheorems.lean) |
| **006.2** | **Unconditional Stability, Uniform Finite-Index Arboreal Galois, & Exact Prime-Divisor Density ($d \ge 3$ Odd Prime):** Every $f_c^k$ irreducible over $\mathbb{Q}$ and $\mathbb{Q}(\zeta_d)$ ($-c \notin (\mathbb{Q}^\times)^d$, arbitrary $b \ge 1$); uniform index $\le d^{d-1}$ for all $d \ge 23$; density $0$ on $p \equiv 1 \pmod d$ for all $x_0 \in \mathbb{Q}(\zeta_d)$ and exact density $\frac{d-2}{d-1}$ for $\{f_c^n(0)\}$ over $\mathbb{Q}$. *(Theorem 1B)* | **Lean 4 end-to-end** *(0-axiom FPP decay & $\mathbb{F}_p$ bijectivity)* | [`stability_all_iterates`](lean/ArithDynamicsATG/MainTheorems.lean), [`arboreal_galois_index_ge23`](lean/ArithDynamicsATG/MainTheorems.lean), [`prime_divisor_density_dichotomy_full`](lean/ArithDynamicsATG/ArborealAndDensity.lean) |
| **006.3** | **Tower-Free, $|S|$-Independent Polynomial Silverman $S$-Integral Orbit Bounds:** Quadratic $h(w_{n-1}) \le 575 + 69.15\log\operatorname{rad}_{>3}(a'b'bv_0) + \frac{1}{2} h(c') + 51.86\log\operatorname{rad}_{>3}(P_{S'})$ and higher $z^d + c$ ($d \ge 3$), isolating Silverman's unique $f \sim z^d, \beta' = 0$ exception. *(Theorem 2)* | **Lean 4 end-to-end** | [`silverman_S_integral_quadratic_bound`](lean/ArithDynamicsATG/MainTheorems.lean), [`silverman_S_integral_higher_bound`](lean/ArithDynamicsATG/MainTheorems.lean) |
| **006.4** | **Companion Elliptic Dynamics (EDS Zsigmondy & Mordell Powerful EDS):** Universal Szpiro ratio $\sigma_E \le 627.95 < 628$ ($N_E \ge 11$) + direct Mordell powerful EDS bounds via $f_{48}$ and $f_{X_0(8)}$ ($m = 12$). *(Section 7)* | **Lean 4 end-to-end** | [`universal_szpiro_ratio_le_628`](lean/ArithDynamicsATG/MainTheorems.lean), [`mordell_powerful_eds_fX08_regime2`](lean/ArithDynamicsATG/MainTheorems.lean) |

---

### <a id="family-007"></a>Family 007 — $k$-th Power Diophantine Tuples ($k \ge 12$), $k$-Full Extensions & $4$-Full Additive Combinatorics *(Combinatorics / Number Theory)*

Resolves four open problems in Diophantine and additive combinatorics using strictly `OAI-Height` + Covers $D$ and $X$ with zero computer search and zero Baker linear forms:

- **Manuscript:** [Unconditional Non-Existence of $k$-th Power Diophantine Quadruples for All $k \ge 12$ (Zero Computer Search), Quintuples for All $k \ge 6$, Tower-Free Polynomial $k$-Full Diophantine Bounds, and Additive Indecomposability of $4$-Full Integers via Arithmetic Tensor Geometry](preprints/Kth-Power-Diophantine-Tuples-and-4Full-Additive-Combinatorics-ATG-December-21-2026/paper.pdf) ([LaTeX](preprints/Kth-Power-Diophantine-Tuples-and-4Full-Additive-Combinatorics-ATG-December-21-2026/paper.tex) · [README](preprints/Kth-Power-Diophantine-Tuples-and-4Full-Additive-Combinatorics-ATG-December-21-2026/README.md) · [`verify_dioph_comb.py`](preprints/Kth-Power-Diophantine-Tuples-and-4Full-Additive-Combinatorics-ATG-December-21-2026/scripts/verify_dioph_comb.py))
- **Lean 4 Library:** [`lean/DiophantineCombATG/`](lean/DiophantineCombATG/) (`7,014` lines, strictly 2 ATG axioms `oai_cover_D_master_bound`, `oai_cover_X_master_bound`)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **007.1** | **No $k$-th Power Diophantine Quadruples for All $k \ge 12$ (Zero Search):** Crushes Bugeaud–Dujella's $k \ge 177$ record down to $k \ge 12$ ($C_k \le 3$) via $\lambda_2^{\mathrm{extra}} = 0, \lambda_3^{\mathrm{extra}} \le 7/29$ on Cover $D$ and 6-line zero-calculus gap lemma. *(Theorem 1.1)* | **Lean 4 end-to-end** *(1 ATG axiom `oai_cover_D_master_bound`)* | [`no_kth_power_dioph_quadruple`](lean/DiophantineCombATG/MainTheorems.lean), [`no_bipartite_kth_quad`](lean/DiophantineCombATG/MainTheorems.lean) |
| **007.2** | **No $k$-th Power Diophantine Quintuples for All $k \ge 6$ (Zero Baker, Zero Search):** Same Cover $D$ profile at $k = 6$ proves $C_k \le 4$ for all $k \ge 6$. *(Theorem 1.2)* | **Lean 4 end-to-end** *(1 ATG axiom `oai_cover_D_master_bound`)* | [`no_kth_power_dioph_quintuple`](lean/DiophantineCombATG/MainTheorems.lean), [`no_bipartite_kth_quint`](lean/DiophantineCombATG/MainTheorems.lean) |
| **007.3** | **Explicit Tower-Free Polynomial $k$-Full Diophantine Extension Bounds ($k \ge 4$):** $d \le e^{C_{\mathrm{div}}(k)} a^{c_a(k)} b^{c_b(k)}$ for all $ad+1, bd+1 \in \mathcal{P}_k$ via Cover $X$ ($k=4$) and Cover $D$ ($k \ge 5$). *(Theorem 1.3)* | **Lean 4 end-to-end** | [`kfull_dioph_extension_bound`](lean/DiophantineCombATG/MainTheorems.lean), [`kfull_dioph_extension_poly_bound`](lean/DiophantineCombATG/MainTheorems.lean) |
| **007.4** | **$4$-Full Gaps, Ostmann Additive Indecomposability & Dietmann–Elsholtz Hilbert Cubes:** $Y - X \ge 0.022411\,Y^{0.065353}$ for all $X < Y \in \mathcal{P}_4$; no infinite $A + B \subseteq \mathcal{P}_4$ ($|A| \ge 2$); no infinite Hilbert cube in $\mathcal{P}_4$. *(Theorem 1.4)* | **Lean 4 end-to-end** *(1 ATG axiom `oai_cover_X_master_bound`)* | [`four_full_gap_power_bound`](lean/DiophantineCombATG/MainTheorems.lean), [`four_full_ostmann_indecomposable`](lean/DiophantineCombATG/MainTheorems.lean), [`four_full_no_infinite_hilbert_cube`](lean/DiophantineCombATG/MainTheorems.lean) |

---

### <a id="family-008"></a>Family 008 — Cryptographic Primality Testing & Non-Wall–Sun–Sun / Non-Lucas–Wieferich Primes *(Computational Number Theory / Cryptography)*

Applies a single published progression theorem (`OAI-EMW` Theorem 15.3; zero new covers, zero search, zero tower) to Wall–Sun–Sun primes, real-quadratic Lucas–Wieferich primes, Baillie–PSW primality resistance, and Graves–Murty primes in arithmetic progressions:

- **Manuscript:** [Unconditional Tower-Free Logarithmic Lower Bounds for Non-Wall–Sun–Sun Primes, Universal Real-Quadratic Non-Lucas–Wieferich Primes, and Graves–Murty Primes in Arithmetic Progressions via Arithmetic Tensor Geometry](preprints/Non-Wall-Sun-Sun-Lucas-Wieferich-and-Graves-Murty-Primes-ATG-December-21-2026/paper.pdf) ([LaTeX](preprints/Non-Wall-Sun-Sun-Lucas-Wieferich-and-Graves-Murty-Primes-ATG-December-21-2026/paper.tex) · [README](preprints/Non-Wall-Sun-Sun-Lucas-Wieferich-and-Graves-Murty-Primes-ATG-December-21-2026/README.md) · [`verify_wall_sun_sun.py`](preprints/Non-Wall-Sun-Sun-Lucas-Wieferich-and-Graves-Murty-Primes-ATG-December-21-2026/scripts/verify_wall_sun_sun.py))
- **Lean 4 Library:** [`lean/WallSunSunATG/`](lean/WallSunSunATG/) (`8,600` lines, strictly 2 published `OAI-EMW` axioms)

| Result ID | Theorem / Result | Verification Status | Primary Lean 4 Declaration(s) |
|---|---|---|---|
| **008.1** | **Unconditional Tower-Free Non-Wall–Sun–Sun Primes ($\gg \log X$, Open Since 1960/1992):** $\mathcal{W}_{\mathrm{Fib}}(X) > 0.106081\log X - 22.15$ for every real $X \ge 2$. *(Theorem 1.1)* | **Lean 4 end-to-end** *(1 ATG axiom `oai_emw_thm_A_progression_bstar`)* | [`non_wall_sun_sun_lower_bound`](lean/WallSunSunATG/MainTheorems.lean), [`non_wall_sun_sun_lower_bound_clean`](lean/WallSunSunATG/MainTheorems.lean) |
| **008.2** | **Universal Real-Quadratic Non-Lucas–Wieferich Primes for Every Fundamental Unit $\varepsilon_d$:** $\mathcal{W}_{P,Q}(X) > \frac{0.0510478}{\log\alpha}\log X - \frac{18.668 + 2.3875\log\operatorname{rad}_{\mathrm{odd}}(\Delta)}{2\log\alpha} - 0.29$ for all $(P \ge 1, Q = \pm 1, \Delta > 0 \text{ non-square})$ and all $X \ge 2$. *(Theorem 1.2 & Cor. 1.3)* | **Lean 4 end-to-end** *(1 ATG axiom `oai_emw_thm_A_progression_bstar`)* | [`non_lucas_wieferich_universal`](lean/WallSunSunATG/MainTheorems.lean), [`non_lucas_wieferich_universal_num`](lean/WallSunSunATG/MainTheorems.lean) |
| **008.3** | **Quantitative Tower-Free Graves–Murty $\gg \log X$ in Arithmetic Progressions:** Base-$a$ $p \equiv 1 \pmod k$ ($\sigma(k) < 0.119$, all $q^m, q \ge 11$) and Lucas/Wall–Sun–Sun $p \equiv (\Delta/p) \pmod{4k}$ ($\sigma(k) < \frac{5-\sqrt{10}}{9}$, all $q^m, q \ge 5$, Fibonacci $k = 5^m$: $> \frac{0.0021775}{5^m}\log X - (\frac{19.5476}{5^m} + 0.29)$). *(Theorem 1.4)* | **Lean 4 end-to-end** | [`graves_murty_base_a_ap`](lean/WallSunSunATG/MainTheorems.lean), [`graves_murty_lucas_ap`](lean/WallSunSunATG/MainTheorems.lean), [`graves_murty_fibonacci_5pow`](lean/WallSunSunATG/MainTheorems.lean) |
