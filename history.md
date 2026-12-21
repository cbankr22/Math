# History

This log records new result families, manuscripts, formalization upgrades, and any errata or retractions.

## December 21, 2026

**Three New ATG-Expansion Result Families Added — Families 002, 003, and 004 (`+25,492` Lines of Lean 4.34.1)**

- **Family 002 — Generalized Fermat $x^2 + y^3 = z^p$ ($p \ge 11$) and Explicit Tower-Free Polynomial Szpiro's Conjecture** ([Family 002](CONTENTS.md#family-002)):
  - Introduces four pure-$\mathbb{Q}$-rational Belyi covers ($S_4$, $f_{24} = X_0(3)\circ U^6$, $f_{48} = X_0(3)\circ W_X$, and $f_{18} = X_0(2)\circ U^6$) and three-piece order-$\le 2$ spectral profiles with zero rational marks across all four covers.
  - Proves unconditional non-existence of coprime positive solutions to $x^2 + y^3 = z^p$ for all primes $p \ge 223$, complete all-signs resolution for all primes $p \ge 293$ (leaving only $(\pm 3)^2 + (-2)^3 = 1^p$), explicit tower-free height bounds for all 58 open primes $11 \le p \le 293$ (removing GRH at $p = 11$), Hall's conjecture with and without coprimality, and explicit tower-free **polynomial Szpiro's conjecture** for **100% of all minimal elliptic curves $E/\mathbb{Q}$** ($|\Delta_E| \le e^{1174.13} N_E^{138.2898}$; sharper $N_E^{44.6267}$ whenever $|c_4|^3 \ge |c_6|^2$).
  - Manuscript: [`paper.pdf`](preprints/Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026/paper.pdf) (24 pages, 31 web-verified citations); Python exact rational verifier: [`verify_23p_szpiro.py`](preprints/Generalized-Fermat-23p-and-Polynomial-Szpiro-ATG-December-21-2026/scripts/verify_23p_szpiro.py); Lean 4.34.1 library: [`lean/GenFermat23pSzpiro/`](lean/GenFermat23pSzpiro/) (`6,060` lines, 0 warnings, 0 `sorry`, 0 `native_decide`).
- **Family 003 — Uniform Effective Irrationality Measures for All $d$-th Roots ($d \ge 3$) and Tower-Free Polynomial Binomial Thue–Mahler Bounds** ([Family 003](CONTENTS.md#family-003)):
  - Expands ATG into Diophantine approximation and $S$-unit equations via Cover $D$, Cover $X$, and Dihedral $(2,2,6)$ over $F = \mathbb{Q}(\sqrt{3})$ equipped with a conjugation-compatible $F$-dependent split metric $G_\iota$ resolving the single-metric obstruction in `OAI-Height` `thm:V-relative` via `thm:V` + `lem:V-base`.
  - Proves uniform effective irrationality measures $\mu_{\mathrm{eff}}((b/a)^{1/d}) < d$ for all $d \ge 3$ and all $a, b \ge 1$ (including $\mu_3 \le 2.95829 < 3$ for all cube roots and $\mu_d < 0.790 d + 0.68$ for $d \ge 6$), unconditional all-signs tower-free polynomial binomial Thue–Mahler bounds for every $d \ge 4$ via pure $\mathbb{Q}$-rational Cover $X$ alone, two-regime cubic Thue–Mahler bounds, and a zero-axiom finite-place proximity obstruction for general unit-value Thue equations $F(x, y) = 1$.
  - Manuscript: [`paper.pdf`](preprints/Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026/paper.pdf) (23 pages, 25 web-verified citations); Python exact rational verifier: [`verify_irr_thue.py`](preprints/Uniform-Irrationality-Measures-and-Binomial-Thue-Mahler-ATG-December-21-2026/scripts/verify_irr_thue.py); Lean 4.34.1 library: [`lean/BinomialIrrThue/`](lean/BinomialIrrThue/) (`8,508` lines, 0 warnings, 0 `sorry`, 0 `native_decide`).
- **Family 004 — Pure-$\mathbb{Q}$ Degree-8 Cover $X_4(4, 2)$, Sharp $r_1 + r_2 = 2$ Signature Wall, and Universal Explicit Tower-Free FLT** ([Family 004](CONTENTS.md#family-004)):
  - Permanently removes the $\sqrt{3} \notin K$ barrier via the new degree-8 cover $X_4(4, 2)$ ($\operatorname{Res} = 2^{64}$, unramified at $p = 3$, beats $1/8$ at $k = 3$), proves the exact $r_1 + r_2 = 2$ signature wall (with explicit totally real cubic unit counterexample family $f_M$) and 1-layer impossibility, derives universal tower-free class-number-free linear-in-$D_K$ bounds across all quadratic, complex cubic, and totally imaginary quartic fields, proves zero-modularity unconditional FLT over $\mathbb{Q}(\sqrt{3})$ for all $n \ge 3$ (with $\mathbb{Q}(\zeta_{12})$ cutoff $p \ge 167$), and proves sharp unconditional FLT over cyclotomic $\mathbb{Q}(\zeta_5)$ for all $n \ge 5$ (sharp at $n = 3$).
  - Manuscript: [`paper.pdf`](preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026/paper.pdf) (25 pages, 22 web-verified citations); Python verifiers: [`verify_univ_flt.py`](preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026/scripts/verify_univ_flt.py) and [`verify_zeta5_low_exp.py`](preprints/Cover-X4-and-Universal-FLT-Signature-Wall-ATG-December-21-2026/scripts/verify_zeta5_low_exp.py); Lean 4.34.1 library: [`lean/UniversalFLT/`](lean/UniversalFLT/) (`10,924` lines, 0 warnings, 0 `sorry`, 0 `native_decide`).
- Upgraded GitHub Actions CI (`.github/workflows/ci.yml`) to build, statically audit, and `#print axioms`-verify all 4 Lean 4.34.1 libraries (`38,681` total lines) in parallel matrix jobs alongside all Python verification suites.

## December 20, 2026

**Family 001 Published on Hexagon (`hexagon:2612.05237`)**

- Published Family 001 live on Hexagon at [`https://hexagonmath.org/2612.05237`](https://hexagonmath.org/2612.05237) (Zenodo Concept DOI: [`10.5281/zenodo.25465758`](https://doi.org/10.5281/zenodo.25465758)).

**Family 001 Bibliography & Prior-Work Attribution Upgrade**

- Expanded bibliography in `paper.tex` from 7 to 21 verified references (all journals, volumes, years, and page numbers verified directly) and moved Jarvis–Meekin (2004) accurately to the real-quadratic sentence ($\mathbb{Q}(\sqrt{2})$).

**Family 001 Adversarial Audit Completed (Bulletproofing Pass)**

- Audited Family 001 line-by-line against OpenAI's published `Beal` and `Height` LaTeX sources (`build/main.tex`) and Lean 4.34.1 modules (`openai/math`); corrected 7 exact lemma/equation numbers, filled in $k \in \{8, 9, 10\}$ in Proposition 2.3, and expanded `CoverX.lean` (`527` lines, `32` pure-kernel `decide` certificates; total `13,115` lines).

**Repository Reorganized into Multi-Family Collection Layout**

- Adopted an [`openai/math`](https://github.com/openai/math)-style multi-paper catalog structure (`preprints/`, `CONTENTS.md`, `history.md`, `lean/formalization.yaml`, `lean/README.md`) alongside Family 001.
