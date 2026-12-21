# Math

[![CI — Lean 4 Verification, Axiom Audit, and Python Checks](https://github.com/cbankr22/Math/actions/workflows/ci.yml/badge.svg)](https://github.com/cbankr22/Math/actions/workflows/ci.yml)
[![Hexagon: 2612.05237](https://img.shields.io/badge/Hexagon-2612.05237-teal)](https://hexagonmath.org/2612.05237)
[![DOI](https://zenodo.org/badge/github/1504711912.svg)](https://doi.org/10.5281/zenodo.25465758)
[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1-blue)](lean/lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/Code%20License-Apache--2.0-green)](LICENSE)
[![Manuscripts: CC-BY-4.0](https://img.shields.io/badge/Papers%20License-CC--BY--4.0-lightgrey)](LICENSE)

This repository is an open-source collection of mathematical manuscripts, self-contained **Lean 4.34.1** formalizations (zero Mathlib, zero `sorry`, zero `native_decide`), and exact-rational Python verification suites developed using LLM-assisted research workflows (modeled after [`openai/math`](https://github.com/openai/math)).

Every result in this collection is documented transparently with its exact verification stage, kernel `#print axioms` boundary, and external mathematical dependencies. We defer to the mathematics community on matters of peer review, credit, and precedence, and welcome issues or pull requests auditing any proof step or formalization boundary.

---

## Navigating the Collection

The catalog currently contains **4 manuscripts** covering **4 result families** (**18 distinct theorems**), backed by **38,681 lines** of zero-Mathlib **Lean 4.34.1** code across **35 files** (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`) and **13 portable Python verification scripts**:

- Use the **[manuscript & result map (`CONTENTS.md`)](CONTENTS.md)** to browse every family, individual theorem, verification status, Lean declaration, and direct PDF link.
- The **[`preprints/`](preprints/)** directory holds each manuscript's compiled PDF, pdfLaTeX source, BibTeX citation, and companion verification scripts.
- The **[Lean 4 library (`lean/README.md`)](lean/README.md)** and **[formalization catalog (`lean/formalization.yaml`)](lean/formalization.yaml)** index all machine-checked proofs and `#print axioms` audits.
- Updates and additions are logged in **[`history.md`](history.md)**.

---

## Current Catalogue Overview

### [Family 001 — Arithmetic Tensor Geometry over Imaginary Quadratic Fields](CONTENTS.md#family-001) *(Number Theory · [Hexagon `2612.05237`](https://hexagonmath.org/2612.05237))*

Extends OpenAI's Cover *X* spectral height machinery to arbitrary imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-d})$ ([`paper.pdf`](preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026/paper.pdf), [`lean/GaussianFLT/`](lean/GaussianFLT/) — `13,115` lines, 1 custom ATG axiom):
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

---

## Quick Verification

### Lean 4.34.1 build & kernel axiom audits
```bash
cd lean
lake build
lake env lean AuditAxioms.lean
lake env lean AuditAxiomsGenFermat23pSzpiro.lean
lake env lean AuditAxiomsBinomialIrrThue.lean
lake env lean AuditAxiomsUniversalFLT.lean
```

### Companion Python verification suites (stdlib only)
```bash
# Family 001
cd preprints/Fermats-Last-Theorem-Imaginary-Quadratic-ATG-December-20-2026
python3 scripts/independent_verify_all.py

# Family 002 (exact rational interval certification, ~1.6s)
cd ../Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026
python3 scripts/verify_23p_szpiro.py

# Family 003 (exact rational interval certification, ~13s)
cd ../Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026
python3 scripts/verify_irr_thue.py

# Family 004 (exact rational interval certification + Q(zeta_5) low exponents, ~3.6s)
cd ../Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026
python3 scripts/verify_univ_flt.py
python3 scripts/verify_zeta5_low_exp.py
```

All four Lean 4.34.1 libraries, comment-stripped static checks (`sorry`/`native_decide`/`admit`), `#print axioms` kernel audits, and Python verification suites run automatically on every push via [GitHub Actions CI](.github/workflows/ci.yml).

---

## How the Results Are Produced

Manuscripts, proofs, Lean 4 formalizations, and verification scripts in this repository are developed by Colin Acker ([ORCID `0009-0004-7750-305X`](https://orcid.org/0009-0004-7750-305X), `@cbankr22`) in collaboration with AI research assistants (Antigravity / Gemini). Every preprint includes an explicit AI-assistance, dependency, and reproducibility disclosure.

## Licensing & Citation

- **Code (Lean 4, Python, CI):** [Apache License 2.0](LICENSE).
- **Manuscripts (`preprints/*/*.tex`, `*.pdf`):** [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).
- **Citation metadata:** See [`CITATION.cff`](CITATION.cff) or individual preprint `README.md` files.
