# Math

[![CI — Lean 4 Verification, Axiom Audit, and Python Checks](https://github.com/cbankr22/Math/actions/workflows/ci.yml/badge.svg)](https://github.com/cbankr22/Math/actions/workflows/ci.yml)
[![Hexagon: 2612.05237](https://img.shields.io/badge/Hexagon-2612.05237-teal)](https://hexagonmath.org/2612.05237)
[![DOI](https://zenodo.org/badge/github/1504711912.svg)](https://doi.org/10.5281/zenodo.25465758)
[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1-blue)](lean/lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/Code%20License-Apache--2.0-green)](LICENSE)
[![Manuscripts: CC-BY-4.0](https://img.shields.io/badge/Papers%20License-CC--BY--4.0-lightgrey)](LICENSE)

This repository is an open-source collection of mathematical manuscripts, self-contained **Lean 4.34.1** formalizations (zero Mathlib, zero `sorry`, zero `native_decide`), and exact-rational Python verification suites expanding **Arithmetic Tensor Geometry (ATG)** across **five fields** (number theory, mathematical physics / quantum computation, arithmetic dynamics & arboreal Galois theory, Diophantine & additive combinatorics, and cryptographic primality testing), developed using LLM-assisted research workflows (modeled after [`openai/math`](https://github.com/openai/math)).

Every result in this collection is documented transparently with its exact verification stage, kernel `#print axioms` boundary, and external mathematical dependencies. We defer to the mathematics community on matters of peer review, credit, and precedence, and welcome issues or pull requests auditing any proof step or formalization boundary.

---

## Navigating the Collection

The catalog currently contains **8 manuscripts** (**200 pages**) covering **8 result families** (**34 distinct theorems**), backed by **79,762 lines** of zero-Mathlib **Lean 4.34.1** code across **65 files** (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`) and **17 portable stdlib-only Python verification scripts**:

- Use the **[manuscript & result map (`CONTENTS.md`)](CONTENTS.md)** to browse every family, individual theorem, verification status, Lean declaration, and direct PDF link.
- The **[`preprints/`](preprints/)** directory holds each manuscript's compiled PDF, pdfLaTeX source, BibTeX citation, and companion verification scripts.
- The **[Lean 4 library (`lean/README.md`)](lean/README.md)** and **[formalization catalog (`lean/formalization.yaml`)](lean/formalization.yaml)** index all machine-checked proofs and `#print axioms` audits.
- Updates and additions are logged in **[`history.md`](history.md)**.

---

## Current Catalogue Overview

### [Family 001 — Arithmetic Tensor Geometry over Imaginary Quadratic Fields](CONTENTS.md#family-001) *(Number Theory · [Hexagon `2612.05237`](https://hexagonmath.org/2612.05237))*

Extends OpenAI's Cover *X* spectral height machinery to arbitrary imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-d})$ ([`paper.pdf`](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.pdf), [`lean/GaussianFLT/`](lean/GaussianFLT/) — `13,189` lines, 1 custom ATG axiom):
- **001.1–001.3:** Sharp unconditional Fermat's Last Theorem over $\mathbb{Q}(i)$ ($n \ge 3$), $\mathbb{Q}(\sqrt{-2})$ ($n \ge 4$), and $\mathbb{Q}(\sqrt{-7})$ ($n \ge 5$) — end-to-end Lean 4.
- **001.4:** Gaussian Beal's Conjecture over $\mathbb{Z}[i]$ for all $i, j, k \ge 6$ (sharp at $(3,3,4)$).
- **001.5:** Uniform tower-free height bounds for $k$-full sums over all imaginary quadratic fields ($h_K \ge 1$).

### [Family 002 — Generalized Fermat $x^2 + y^3 = z^p$ ($p \ge 11$) and Tower-Free Polynomial Szpiro's Conjecture](CONTENTS.md#family-002) *(Number Theory)*

Introduces four pure-$\mathbb{Q}$-rational Belyi covers ($S_4$, $f_{24} = X_0(3)\circ U^6$, $f_{48} = X_0(3)\circ W_X$, and $f_{18} = X_0(2)\circ U^6$) and three-piece order-$\le 2$ spectral profiles with zero rational marks ([`paper.pdf`](preprints/Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026/paper.pdf), [`lean/GenFermat23pSzpiro/`](lean/GenFermat23pSzpiro/) — `6,060` lines, 4 pure-$\mathbb{Q}$ ATG axioms + isolated classical Mordell for $|z|=1$):
- **002.1:** Unconditional non-existence of coprime positive solutions to $x^2 + y^3 = z^p$ for **all primes $p \ge 223$** ($p\log z < 149.833 < 223\log 2$).
- **002.2:** Complete all-signs resolution of $x^2 + y^3 = z^p$ for **all primes $p \ge 293$** (only $(\pm 3)^2 + (-2)^3 = 1^p$), plus explicit tower-free height bounds for **all 58 open primes $11 \le p \le 293$** — removing GRH at $p = 11$.
- **002.3:** Explicit tower-free Hall's conjecture via $f_{24}$ with and without coprimality ($|x^3 - y^2| > \frac{1}{830}|x|^{0.06722}$ coprime; $> \frac{1}{2118}|x|^{0.06169}$ arbitrary integers).
- **002.4:** Explicit tower-free **polynomial Szpiro's conjecture** for **100% of all minimal elliptic curves $E/\mathbb{Q}$** ($|\Delta_E| \le e^{1149.45} N_E^{138.2898}$ semistable; $\le e^{1174.13} N_E^{138.2898}$ all minimal; sharper $N_E^{44.6267}$ when $|c_4|^3 \ge |c_6|^2$).

### [Family 003 — Uniform Effective Irrationality Measures ($d \ge 3$) and Binomial Thue–Mahler Bounds](CONTENTS.md#family-003) *(Number Theory)*

Expands ATG into Diophantine approximation and $S$-unit Thue–Mahler equations via Cover $D$, Cover $X$, and Dihedral $(2,2,6)$ over $F = \mathbb{Q}(\sqrt{3})$ with a conjugation-compatible split metric $G_\iota$ ([`paper.pdf`](preprints/Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026/paper.pdf), [`lean/BinomialIrrThue/`](lean/BinomialIrrThue/) — `8,508` lines, 3 ATG axioms; Theorem 4 zero-axiom):
- **003.1:** Uniform effective irrationality measures $\bigl|(b/a)^{1/d} - x/y\bigr| > C_d (ab)^{-K_d} y^{-\mu_d}$ with $\mu_d < d$ for **all $d \ge 3$ and all $a, b \ge 1$**, including **$\mu_3 \le 2.95829 < 3$** for all cube roots, $\mu_4 \le 3.73839$, and uniform $\mu_d < 0.790\,d + 0.68$ ($d \ge 6$).
- **003.2:** Unconditional all-signs tower-free **polynomial binomial Thue–Mahler** bound for **every $d \ge 4$** via pure $\mathbb{Q}$-rational Cover $X$ alone: $\max(|a x^d|, |b y^d|) \le 2.01\times 10^{36} |ab| \operatorname{rad}(|ab|)^{15.6504} \operatorname{rad}(|m| P_S)^{15.6504}$ (independent of $|S|$ and all exponents $k_p$).
- **003.3:** Two-regime tower-free polynomial cubic Thue–Mahler bounds ($d = 3$) and exact open gap $\theta \in [0.4023, 0.8925]$.
- **003.4:** **Zero-axiom** finite-place proximity obstruction proving that general unit-value Thue equations $F(x, y) = 1$ have $O(\log|a_0\Delta_F|)$ finite-place proximity independent of height.

### [Family 004 — Cover $X_4(4, 2)$, the Sharp $r_1 + r_2 = 2$ Signature Wall, and Universal FLT](CONTENTS.md#family-004) *(Number Theory)*

Permanently removes the $\sqrt{3} \notin K$ barrier via a new pure-$\mathbb{Q}$ degree-8 Belyi cover $X_4(4, 2)$, proves the exact $r_1 + r_2 = 2$ signature wall and degree-$\le 4$ local different–discriminant law, and resolves FLT unconditionally over $\mathbb{Q}(\sqrt{3})$ and $\mathbb{Q}(\zeta_5)$ ([`paper.pdf`](preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026/paper.pdf), [`lean/UniversalFLT/`](lean/UniversalFLT/) — `10,924` lines, Theorems 1–2 & 36 core theorems zero-axiom):
- **004.1:** Pure-$\mathbb{Q}$ degree-8 cover $X_4(4, 2)$ ($F_{A,B,C}(X) = C(X^2+2X-1)^4 + B(X^2-2X-1)^4$, $\operatorname{Res} = 2^{64}$, unramified at $p = 3$, beats $1/8$ at $k = 3$) and Disjoint Non-Rationality Theorem.
- **004.2:** Sharp $r_1 + r_2 = 2$ archimedean signature wall (exact minimax constants + explicit totally real cubic unit family $f_M$ with unbounded height) and 1-layer impossibility proof.
- **004.3:** Universal tower-free, class-number-free linear-in-$D_K$ height and effective asymptotic FLT bounds across **all** quadratic, complex cubic, and totally imaginary quartic fields.
- **004.4:** Zero-modularity unconditional FLT over **$\mathbb{Q}(\sqrt{3})$ for all $n \ge 3$** (zero-search $p \ge 17$, pure-kernel Lean 4 for $p = 13, 11, 7$ [36,916 triples] and $n = 8$) plus $\mathbb{Q}(\zeta_{12})$ cutoff $p \ge 167$.
- **004.5:** Sharp unconditional FLT over cyclotomic **$\mathbb{Q}(\zeta_5)$ for all $n \ge 5$** (sharp at $n = 3$; Kummer $n = 5$ descent and all 34 primes $11 \le p \le 163$ pure-kernel proved in Lean 4).

### [Family 005 — Quantum Computation, Quantum Chaos & Non-Commutative Diophantine Separation via $f_{X_0(8)}$](CONTENTS.md#family-005) *(Mathematical Physics / Quantum Computation)*

Brings ATG into **quantum computation and quantum chaos** via the pure-$\mathbb{Q}$ degree-$12$ modular Belyi cover $f_{X_0(8)}$ (Euclidean metric $L = I_2$, 4 $\mathbb{Q}$-rational cusps, zero real marks on $t < 1$, strictly Part I of `OAI-Height`) ([`paper.pdf`](preprints/Quantum-Gate-Separation-and-Flattening-ATG-December-21-2026/paper.pdf), [`lean/QuantumGateATG/`](lean/QuantumGateATG/) — `12,653` lines, **strictly 1 published ATG axiom** across all 25 flagship theorems):
- **005.1:** **Unitarity annihilates the $r_1 + r_2 = 2$ signature wall** — over any totally real field $K$ of arbitrary degree $d \ge 1$, unitarity forces $\Delta_\infty \equiv 0$, saving $\delta_A \ge 0.072968$ of the Liouville exponent with zero $\log d$ via $\tau_3 = 23/12$.
- **005.2:** Sharp sub-Liouville separation for **LPS / Clifford+$V$** ($\Gamma_p \subset PU(2)$, $p \ge 5$: $p^{-0.463516 n}$; zero-$p$-dependence uniform bounds for all $n \ge 10$), multi-prime $\Gamma_S$, and **Bourgain–Gamburd flattening lift** $\kappa_0 : 1.0000 \to 1.07871$.
- **005.3:** Sub-Liouville separation for **single-qubit Clifford+$T$** in maximal order $\mathcal{O}_{2O}$ ($d_{\mathrm{proj}} \ge 3.634\times 10^{-5}\cdot 2^{-0.463516 t}$ for all $t \ge 1$, BG lift $1.0000 \to 1.07871$) and **arbitrary $m$-qubit Clifford+$T$+CNOT** in $U(2^m)$ ($\|U - \zeta_8^r I\|_{\mathrm{op}} \ge 2.534\times 10^{-4}\cdot 2^{-0.927032(s+2m+1)}$).
- **005.4:** All 5 **Parzanchevski–Sarnak Super-Golden Gates** ($A_4, D_3, S_4, D_6, I_2$), **Evra–Parzanchevski $PU(3)$**, and **degree-$3$ totally real cubic $m$-qutrit Clifford+$T$+CSUM** over $\mathbb{Q}(2\cos\frac{2\pi}{9})$ ($3^{-2.78110(k+m)}$, strictly past the $r_1+r_2=2$ wall!).
- **005.5:** Target-gate cross-compilation depth lower bounds breaking the universal Liouville barrier $2\log(1/\varepsilon)$ to **$2.15742\log(1/\varepsilon) - O(\log q)$** in both $\Gamma_p$ and single-qubit Clifford+$T$.

### [Family 006 — Arithmetic Dynamics, Uniform Strong Zsigmondy, Arboreal Galois & Silverman $S$-Integral Orbits](CONTENTS.md#family-006) *(Arithmetic Dynamics / Number Theory)*

Expands ATG into **arithmetic dynamics and arboreal Galois theory** via $f_{24}$, $f_{X_0(8)}$, and $f_{18}$ (strictly Part I of `OAI-Height` + `OAI-Beal`) ([`paper.pdf`](preprints/Arithmetic-Dynamics-Arboreal-Galois-and-S-Integral-Orbits-ATG-December-21-2026/paper.pdf), [`lean/ArithDynamicsATG/`](lean/ArithDynamicsATG/) — `12,814` lines, 52 zero-axiom core theorems + 5 ATG axioms):
- **006.1:** **Unconditional Uniform Strong Dynamical Zsigmondy** for $z^d + c$ ($d \ge 2$) via an 8-line exact $K = 1$ universal growth trichotomy: Mandelbrot $d = 2$ hits **$N_0(2) = 11$** ($\max\mathcal{Z}^{(3)} \le 10$, 100% pure ATG), and **$N_0^{\mathrm{gal}}(d) = 3, N_0^{\mathrm{ATG}}(d) = 4$ for every $d \ge 20$ to infinity** ($N_0(d) = 4$ for all $d \ge 18$).
- **006.2:** **Unconditional stability, uniform finite-index arboreal Galois, and exact prime-divisor density** for all odd primes $d \ge 3$ and $-c \notin (\mathbb{Q}^\times)^d$ (uniform index **$\le d^{d-1}$ for all $d \ge 23$**; natural density $0$ among $p \equiv 1 \pmod d$ for all $x_0 \in \mathbb{Q}(\zeta_d)$, and **exact natural density $\frac{d-2}{d-1}$** for $\{f_c^n(0)\}$ over $\mathbb{Q}$).
- **006.3:** **Tower-free, $|S|$-independent polynomial Silverman $S$-integral orbit bounds** for all quadratic polynomials ($h(w_{n-1}) \le 575 + 69.15\log\operatorname{rad}_{>3}(a'b'bv_0) + \frac{1}{2} h(c') + 51.86\log\operatorname{rad}_{>3}(P_{S'})$) and unicritical $z^d + c$ ($d \ge 3$).
- **006.4:** Companion elliptic dynamics: universal Szpiro ratio $\sigma_E \le 627.95 < 628$ for EDS Zsigmondy, plus direct Mordell-curve powerful EDS bounds via $f_{48}$ and $f_{X_0(8)}$ ($m = 12$).

### [Family 007 — $k$-th Power Diophantine Tuples ($k \ge 12$), $k$-Full Extensions & $4$-Full Additive Combinatorics](CONTENTS.md#family-007) *(Combinatorics / Number Theory)*

Resolves four open problems in **Diophantine and additive combinatorics** using strictly `OAI-Height` + Covers $D$ and $X$ with zero computer search and zero Baker linear forms ([`paper.pdf`](preprints/Kth-Power-Diophantine-Tuples-and-4Full-Additive-Combinatorics-ATG-December-21-2026/paper.pdf), [`lean/DiophantineCombATG/`](lean/DiophantineCombATG/) — `7,014` lines, 2 published ATG axioms):
- **007.1:** Crushes the 23-year-old Bugeaud–Dujella record ($k \ge 177 \to \mathbf{k \ge 12}$) with **zero computer search**: no $k$-th power Diophantine quadruple (nor bipartite $\{a,b\}\times\{c,d\}$) exists for any $k \ge 12$ ($C_k \le 3$).
- **007.2:** Eliminates all $k$-th power Diophantine quintuples for **all $k \ge 6$** ($C_k \le 4$) with zero Baker and zero search using the exact same Cover $D$ profile.
- **007.3:** Explicit tower-free polynomial bounds $d \le e^{C_{\mathrm{div}}(k)} a^{c_a(k)} b^{c_b(k)}$ for all $k$-full Diophantine extensions ($k \ge 4$, unreachable by Baker's method).
- **007.4:** Tower-free $4$-full gap bound $Y - X \ge 0.022411\,Y^{0.065353}$, settling **Ostmann additive indecomposability** (no infinite sumset $A + B \subseteq \mathcal{P}_4$ with $|A| \ge 2$) and ruling out **infinite Dietmann–Elsholtz Hilbert cubes** in $\mathcal{P}_4$.

### [Family 008 — Non-Wall–Sun–Sun Primes, Universal Real-Quadratic Non-Lucas–Wieferich Primes & Graves–Murty in APs](CONTENTS.md#family-008) *(Computational Number Theory / Cryptography)*

Applies a **single published progression theorem** (`OAI-EMW` Theorem 15.3; zero new covers, zero search, zero tower) to resolve three open problems in arithmetic number theory and Baillie–PSW cryptographic primality testing ([`paper.pdf`](preprints/Non-Wall-Sun-Sun-Lucas-Wieferich-and-Graves-Murty-Primes-ATG-December-21-2026/paper.pdf), [`lean/WallSunSunATG/`](lean/WallSunSunATG/) — `8,600` lines, strictly 2 `OAI-EMW` axioms):
- **008.1:** First unconditional tower-free $\gg \log X$ lower bound for **non-Wall–Sun–Sun primes** (open since Wall 1960 / Sun–Sun 1992): $\mathcal{W}_{\mathrm{Fib}}(X) > 0.106081\log X - 22.15$ for all $X \ge 2$.
- **008.2:** Universal **real-quadratic non-Lucas–Wieferich primes** for every fundamental unit $\varepsilon_d$ of every real quadratic field $\mathbb{Q}(\sqrt{d})$ and all $X \ge 2$.
- **008.3:** Quantitative tower-free **Graves–Murty $\gg \log X$ bounds in arithmetic progressions**: base-$a$ non-Wieferich $p \equiv 1 \pmod k$ ($\sigma(k) < 0.119$, all prime powers $q^m, q \ge 11$) and non-Wall–Sun–Sun / non-Lucas–Wieferich $p \equiv (\Delta/p) \pmod{4k}$ ($\sigma(k) < \frac{5-\sqrt{10}}{9}$, all prime powers **$q^m, q \ge 5$**).

---

## Quick Verification

### Lean 4.34.1 build & kernel axiom audits
```bash
cd lean
lake build                                        # Builds all 8 libraries (79,762 lines)
lake env lean AuditAxioms.lean                    # Family 001 (#print axioms)
lake env lean AuditAxiomsGenFermat23pSzpiro.lean  # Family 002 (#print axioms)
lake env lean AuditAxiomsBinomialIrrThue.lean     # Family 003 (#print axioms)
lake env lean AuditAxiomsUniversalFLT.lean        # Family 004 (#print axioms)
lake env lean AuditAxiomsQuantumGate.lean         # Family 005 (#print axioms)
lake env lean AuditAxiomsArithDyn.lean            # Family 006 (#print axioms)
lake env lean AuditAxiomsDiophComb.lean           # Family 007 (#print axioms)
lake env lean AuditAxiomsWallSunSun.lean          # Family 008 (#print axioms)
```

### Companion Python verification suites (stdlib only)
```bash
# Families 001–004
(cd preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026 && python3 scripts/independent_verify_all.py)
(cd preprints/Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026 && python3 scripts/verify_23p_szpiro.py)
(cd preprints/Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026 && python3 scripts/verify_irr_thue.py)
(cd preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026 && python3 scripts/verify_univ_flt.py && python3 scripts/verify_zeta5_low_exp.py)

# Families 005–008 (exact rational interval certifications, <2s total)
(cd preprints/Quantum-Gate-Separation-and-Flattening-ATG-December-21-2026 && python3 scripts/verify_quantum_gates.py)
(cd preprints/Arithmetic-Dynamics-Arboreal-Galois-and-S-Integral-Orbits-ATG-December-21-2026 && python3 scripts/verify_arith_dynamics.py)
(cd preprints/Kth-Power-Diophantine-Tuples-and-4Full-Additive-Combinatorics-ATG-December-21-2026 && python3 scripts/verify_dioph_comb.py)
(cd preprints/Non-Wall-Sun-Sun-Lucas-Wieferich-and-Graves-Murty-Primes-ATG-December-21-2026 && python3 scripts/verify_wall_sun_sun.py)
```

All eight Lean 4.34.1 libraries, comment-stripped static checks (`sorry`/`native_decide`/`admit`), `#print axioms` kernel audits, and all 17 Python verification suites run automatically on every push via [GitHub Actions CI](.github/workflows/ci.yml).

---

## How the Results Are Produced

Manuscripts, proofs, Lean 4 formalizations, and verification scripts in this repository are developed by Colin Acker ([ORCID `0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`) in collaboration with AI research assistants (Antigravity / Gemini). Every preprint includes an explicit AI-assistance, dependency, and reproducibility disclosure.

## Licensing & Citation

- **Code (Lean 4, Python, CI):** [Apache License 2.0](LICENSE).
- **Manuscripts (`preprints/*/*.tex`, `*.pdf`):** [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).
- **Citation metadata:** See [`CITATION.cff`](CITATION.cff) or individual preprint `README.md` files.
