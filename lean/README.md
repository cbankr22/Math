# Lean 4 Formalizations

This directory contains the self-contained Lean 4 formalizations accompanying all eight manuscripts in [`../preprints/`](../preprints/). See [`formalization.yaml`](formalization.yaml) for the structured catalog mapping manuscripts to Lean declarations.

## Toolchain & Dependencies

- **Toolchain:** `leanprover/lean4:v4.34.1` (pinned in [`lean-toolchain`](lean-toolchain) — identical to OpenAI's `openai/math` repository).
- **External dependencies:** None (zero Mathlib across all **79,762 lines** in **65 `.lean` files**).
- **Strict verification invariants:** `0` compiler errors, `0` compiler warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`.

## Building and Auditing

```bash
cd lean
lake build                                        # Builds all 8 libraries
lake env lean AuditAxioms.lean                    # Family 001 (#print axioms)
lake env lean AuditAxiomsGenFermat23pSzpiro.lean  # Family 002 (#print axioms)
lake env lean AuditAxiomsBinomialIrrThue.lean     # Family 003 (#print axioms)
lake env lean AuditAxiomsUniversalFLT.lean        # Family 004 (#print axioms)
lake env lean AuditAxiomsQuantumGate.lean         # Family 005 (#print axioms)
lake env lean AuditAxiomsArithDyn.lean            # Family 006 (#print axioms)
lake env lean AuditAxiomsDiophComb.lean           # Family 007 (#print axioms)
lake env lean AuditAxiomsWallSunSun.lean          # Family 008 (#print axioms)
```

Or build an individual library:
```bash
lake build GaussianFLT
lake build GenFermat23pSzpiro
lake build BinomialIrrThue
lake build UniversalFLT
lake build QuantumGateATG
lake build ArithDynamicsATG
lake build DiophantineCombATG
lake build WallSunSunATG
```

---

## Libraries Overview

| Library | Family | Lines | Files | Clean Build | Custom Axiom Boundary |
|---|---|---:|---:|---:|---|
| **`GaussianFLT`** | [001](../CONTENTS.md#family-001) | 13,189 | 10 | ~3m | 1 unified ATG axiom (`atg_coverX_height_bound`); all descents, non-rationality, 32 certs, Abel, 12 finite checks zero-axiom |
| **`GenFermat23pSzpiro`** | [002](../CONTENTS.md#family-002) | 6,060 | 6 | ~38s | 4 pure-$\mathbb{Q}$ ATG axioms (`S_4`, `f_24`, `f_48`, `f_18`) + isolated classical Mordell (`|z|=1` only); all cover identities, non-rationality, all 58 prime certs zero-axiom |
| **`BinomialIrrThue`** | [003](../CONTENTS.md#family-003) | 8,508 | 7 | ~28s | 3 ATG axioms (`Dihedral(2,2,6)`, `Cover X`, `Cover D`); Theorem 4 (`UnitThueObstruction`), all cover identities & `FIV` certs zero-axiom |
| **`UniversalFLT`** | [004](../CONTENTS.md#family-004) | 10,924 | 12 | ~4m26s | Isolated ATG (`Cover X_4`, `Cover X`) + classical/bridge boundary in `Main.lean`; 36 core theorems & Theorems 1–2 (incl. `Res=2^64`, `p=7` 36,916 triples, Kummer $n=5$, 34 primes in $\mathbb{Q}(\zeta_5)$) zero-axiom |
| **`QuantumGateATG`** | [005](../CONTENTS.md#family-005) | 12,653 | 7 | ~22s | **Strictly 1 published ATG axiom** (`oai_fX08_master_spectral_bound`, Part I of `OAI-Height`) across all 25 flagship theorems; 64 core lemmas (Belyi identity, zero real marks, Landau convexity, $\tau_3 = 23/12$, $\Delta_\infty = 0$, $SU(3)\to PU(3)$ $\frac{2}{5}$) zero-axiom |
| **`ArithDynamicsATG`** | [006](../CONTENTS.md#family-006) | 12,814 | 8 | ~51s | Strictly 5 published ATG axioms (`f_24`, `f_{X_0(8)}`, `f_18`, `OAI-Beal` `thm:beal`, `thm:catalan`); 52 core theorems (3 covers, exact-multiplicity rigidity, $K=1$ growth, 5 witnesses, FPP decay, $\mathbb{F}_p$ bijectivity, clearing) zero-axiom |
| **`DiophantineCombATG`** | [007](../CONTENTS.md#family-007) | 7,014 | 7 | ~29s | Strictly 2 published ATG axioms (`oai_cover_D_master_bound`, `oai_cover_X_master_bound`); algebraic gap lemma, all `FIV` certs, prime-by-prime $\Lambda_p$ & $p=2,3$ accounting zero-axiom |
| **`WallSunSunATG`** | [008](../CONTENTS.md#family-008) | 8,600 | 8 | ~20s | Strictly 2 published `OAI-EMW` axioms (`oai_emw_thm_A_progression_bstar`, `oai_emw_cor_A_wieferich`); Lucas arithmetic, mod-4 periodicity, quadratic-ring Frobenius/LTE, `FIV` certs, and counting lemma zero-axiom |
| **Total** | **8 Families** | **79,762** | **65 files** | **~10.5m** | **Zero `sorry`, zero `native_decide`, zero external dependencies** |

---

### 1. `GaussianFLT` — Family 001 (`13,189` lines)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`GaussianFLT/Basic.lean`](GaussianFLT/Basic.lean) | 1,380 | Generic `NormEuclidean` UFD theory, Bézout, coprime $k$-th power splitting, 6 rings, 4 sharpness witnesses (`rfl`) |
| [`GaussianFLT/DescentFour.lean`](GaussianFLT/DescentFour.lean) | 1,466 | Hilbert $x^4+y^4\neq z^2$ in $\mathbb{Z}[i]$, Fermat $a^4\pm b^4\neq c^2$ in $\mathbb{Z}$, double-chord descent in $\mathbb{Z}[\sqrt{-2}]$ |
| [`GaussianFLT/DescentThree.lean`](GaussianFLT/DescentThree.lean) | 2,122 | Unit-mod-cubes in $\mathbb{Z}[\sqrt{3}]$, 2-step 3-isogeny descent for $E^{(-1)}(\mathbb{Q})=\{\mathcal{O}\}$, Euler $n=3$ in $\mathbb{Z}[\zeta_3]$, chord reduction in $\mathbb{Z}[i]$ |
| [`GaussianFLT/CoverX.lean`](GaussianFLT/CoverX.lean) | 527 | Algebraic proof of `lem:irr` for all $K \cap \mathbb{R} = \mathbb{Q}$, exact rational `log` intervals, 32 pure-kernel `decide` Cover *X* certificates |
| [`GaussianFLT/AbelAndFinite.lean`](GaussianFLT/AbelAndFinite.lean) | 2,020 | Abel's $2$-adic lower bound in all 3 rings, Sophie Germain mod 25 in $\mathbb{Z}[i]$, pure-kernel `decide` for $p=5,7$ in $\mathbb{Z}[i]$ |
| [`GaussianFLT/Theorem2Finite.lean`](GaussianFLT/Theorem2Finite.lean) | 2,271 | Pure-kernel `decide` eliminations of $p=5,7$ and $n=6,9$ over $\mathbb{Z}[\sqrt{-2}]$ |
| [`GaussianFLT/Theorem3Finite.lean`](GaussianFLT/Theorem3Finite.lean) | 2,770 | Pure-kernel `decide` eliminations of $p=5,7,11$ and $n=6,8,9$ over $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$ |
| [`GaussianFLT/Main.lean`](GaussianFLT/Main.lean) | 551 | Single unified ATG axiom `atg_coverX_height_bound`; end-to-end Theorems 1–3 + fraction-field corollaries |
| [`GaussianFLT.lean`](GaussianFLT.lean) / [`AuditAxioms.lean`](AuditAxioms.lean) | 8 / 74 | Root export & `#print axioms` audit |

### 2. `GenFermat23pSzpiro` — Family 002 (`6,060` lines)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`GenFermat23pSzpiro/Basic.lean`](GenFermat23pSzpiro/Basic.lean) | 2,357 | Exact `Q`/`IV`/`FIV` ($10^{12}$), pure-kernel `decide` bounds for $\log 2\dots\log 11, \pi, \gamma, \Gamma_0$, `expUb`, sign dichotomies, non-coprime Hall & Kodaira–Néron reductions |
| [`GenFermat23pSzpiro/CoverIdentities.lean`](GenFermat23pSzpiro/CoverIdentities.lean) | 689 | **Zero-axiom** identities for $S_4, f_{24}, f_{48}, f_{18}$, Bézout good-reduction outside $\{2,3\}$, Landau $L_2$-norm expansions, 3-adic descent, non-rationality proofs |
| [`GenFermat23pSzpiro/SpectralCerts.lean`](GenFermat23pSzpiro/SpectralCerts.lean) | 976 | **Zero-axiom** pure-kernel `decide` certs for all 4 height excesses, 9 profiles, all 58 primes $11\le p\le 293$, uniform $p\ge 223/293$, $f_{48}$ at $p=11$, Hall, and universal Szpiro |
| [`GenFermat23pSzpiro/Main.lean`](GenFermat23pSzpiro/Main.lean) | 1,939 | Minimal 4 pure-$\mathbb{Q}$ ATG axioms + isolated classical Mordell (`|z|=1` only); all 11 end-to-end theorems (Theorems A–D) |
| [`GenFermat23pSzpiro.lean`](GenFermat23pSzpiro.lean) / [`AuditAxiomsGenFermat23pSzpiro.lean`](AuditAxiomsGenFermat23pSzpiro.lean) | 8 / 91 | Root export & `#print axioms` audit |

### 3. `BinomialIrrThue` — Family 003 (`8,508` lines)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`BinomialIrrThue/Basic.lean`](BinomialIrrThue/Basic.lean) | 3,261 | Exact `Q`/`IV`, pure-kernel `decide` logs/$\Gamma_0$/`expUb`, superadditivity, $\gcd(a x^d, b y^d)\mid ab$, $\operatorname{rad}(A_0)\mid\operatorname{rad}(|m|P_S)$, telescoping irrationality reduction |
| [`BinomialIrrThue/CoverIdentities.lean`](BinomialIrrThue/CoverIdentities.lean) | 644 | **Zero-axiom** rings $\mathbb{Z}[i], \mathbb{Z}[\sqrt{3}]$, Cover $D/X$/Dihedral $(2,2,6)$ identities, $\det G_\iota = 1$, 12 real norm-2 flags, algebraic split-height identity |
| [`BinomialIrrThue/UnitThueObstruction.lean`](BinomialIrrThue/UnitThueObstruction.lean) | 652 | **Zero-axiom** formalization of Theorem 4 (good-place vanishing, bad-place pairwise bound, cyclic cubic unit witness) |
| [`BinomialIrrThue/SpectralCerts.lean`](BinomialIrrThue/SpectralCerts.lean) | 1,598 | **Zero-axiom** fixed-scale `FIV` certs for `OAI-Beal` benchmarks, $d = 3..20$, uniform $d\ge 4/6$ families, stability spread $w_{\max}/w_{\min}<6$, Thue–Mahler Regimes A & B |
| [`BinomialIrrThue/Main.lean`](BinomialIrrThue/Main.lean) | 2,270 | Minimal 3-axiom ATG boundary; 24 proved top-level theorems (Theorems 1–4 & Corollary 1.2) |
| [`BinomialIrrThue.lean`](BinomialIrrThue.lean) / [`AuditAxiomsBinomialIrrThue.lean`](AuditAxiomsBinomialIrrThue.lean) | 5 / 78 | Root export & `#print axioms` audit |

### 4. `UniversalFLT` — Family 004 (`10,924` lines)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`UniversalFLT/Basic.lean`](UniversalFLT/Basic.lean) | 2,068 | Exact `Q`/`IV`/`FIV`, pure-kernel `decide` logs/$\log\phi$/$\Gamma_0$, generic `NormEuclidean` PID/FLT engine, `Sqrt3Int` ring & unit classification |
| [`UniversalFLT/CoverX4Identities.lean`](UniversalFLT/CoverX4Identities.lean) | 687 | **Zero-axiom** parity split, derivative/Wronskian identities, Bareiss $\operatorname{Res}(Q_+, Q_-)=2^{64}$, explicit $\mathbb{Z}[X]$ Bézout ($2^{14}$), Disjoint Non-Rationality Theorem, 1-Layer Impossibility |
| [`UniversalFLT/SignatureWall.lean`](UniversalFLT/SignatureWall.lean) | 679 | **Zero-axiom** projective Arakelov ideal-gcd cancellation, all 4 $r_1+r_2\le 2$ minimax proofs, cubic unit family $f_M$ ($M\ge 5$) |
| [`UniversalFLT/SpectralCerts.lean`](UniversalFLT/SpectralCerts.lean) | 564 | **Zero-axiom** pure-kernel `decide` `FIV` certs for $R_{X_4}, \Phi_{X_4}(3)$, all 16 $G_{X_4}(k)$ rates, odd tame/wild & all 10 $2$-adic local bounds, universal bounds, $\mathbb{Q}(\sqrt{3}), \mathbb{Q}(\zeta_{12}), \mathbb{Q}(\zeta_5)$ cutoffs |
| [`UniversalFLT/Sqrt3Showcase.lean`](UniversalFLT/Sqrt3Showcase.lean) | 1,229 | **Zero-axiom** $\mathbb{Z}[\sqrt{3}]/(\pi_2)\cong\mathbb{F}_2$, zero-search $p\ge 17$, pure-kernel `decide` for $p=13$ (360 pairs), $p=11$ (504 pairs), $n=8$ (376 pairs) |
| [`UniversalFLT/Sqrt3P7.lean`](UniversalFLT/Sqrt3P7.lean) | 849 | **Zero-axiom** $\mathbb{Z}[\sqrt{3}]$ ideal classification (norm $\le 22$), inert-7 lemma, pure-kernel `decide` across all 36,916 $p=7$ candidate triples (0 survivors) |
| [`UniversalFLT/Zeta5Ring.lean`](UniversalFLT/Zeta5Ring.lean) | 1,416 | **Zero-axiom** $\mathbb{Z}[\zeta_5]$ norm-Euclidean ring, unit theorem, root-of-unity non-sum, `rfl` sharpness witness at $n=3$ |
| [`UniversalFLT/Zeta5Kummer.lean`](UniversalFLT/Zeta5Kummer.lean) | 1,225 | **Zero-axiom** Kummer mod-$\lambda^5$ unit lemma & full $n=5$ infinite descent over $\mathbb{Z}[\zeta_5]$ |
| [`UniversalFLT/Zeta5HighPrimes.lean`](UniversalFLT/Zeta5HighPrimes.lean) | 1,109 | **Zero-axiom** unramifiedness, Unit-Abel splitting, pure-kernel `decide` across all 34 primes $11\le p\le 163$ |
| [`UniversalFLT/Main.lean`](UniversalFLT/Main.lean) | 1,013 | Minimal isolated ATG + classical/bridge axiom boundary; end-to-end proofs of Theorems 1–6 |
| [`UniversalFLT.lean`](UniversalFLT.lean) / [`AuditAxiomsUniversalFLT.lean`](AuditAxiomsUniversalFLT.lean) | 10 / 75 | Root export & `#print axioms` audit |

### 5. `QuantumGateATG` — Family 005 (`12,653` lines)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`QuantumGateATG/Basic.lean`](QuantumGateATG/Basic.lean) | 2,191 | Exact `Q`/`IV`/`FIV` ($10^{12}$), certified logs/$\pi$/$\gamma$/$\Gamma_0$, computable `padicVal`/`radGt3`/`rad3Star`, axiom-free `RealLogField` |
| [`QuantumGateATG/CoverFX08.lean`](QuantumGateATG/CoverFX08.lean) | 1,246 | **Zero-axiom** $f_{X_0(8)}$ Belyi identity, involutions, resultants/discriminants, zero real marks on $t < 1$, Landau convexity (`0.566248`/`0.594254`), exact $\tau_3 = 23/12$ & $\tau_2 = 31/8$, cubic wall sign changes |
| [`QuantumGateATG/IntervalCerts.lean`](QuantumGateATG/IntervalCerts.lean) | 593 | **Zero-axiom** pure-kernel `decide` `FIV` certs for Profiles A & B, all 11 uniform-in-$p$ rows, and every outward-rounded constant of Theorems 1–5 |
| [`QuantumGateATG/LocalAndUnitarity.lean`](QuantumGateATG/LocalAndUnitarity.lean) | 1,661 | **Zero-axiom** universal local penalty, odd-gcd absorption, active $2,3$-adic flags ($\widetilde{m}=27/2, m_3'=28/3$), $\Delta_\infty = 0$, norm-to-distance, $SU(3)\to PU(3)$ $\frac{2}{5}$ lemma, Galois unitarity |
| [`QuantumGateATG/MainTheorems.lean`](QuantumGateATG/MainTheorems.lean) | 6,812 | **Strictly 1 ATG axiom** (`oai_fX08_master_spectral_bound`); all 25 flagship theorems (Theorems 1–5, Profiles A & B) |
| [`QuantumGateATG.lean`](QuantumGateATG.lean) / [`AuditAxiomsQuantumGate.lean`](AuditAxiomsQuantumGate.lean) | 14 / 136 | Root export & `#print axioms` audit across 64 core lemmas + 25 flagship theorems |

### 6. `ArithDynamicsATG` — Family 006 (`12,814` lines)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`ArithDynamicsATG/Basic.lean`](ArithDynamicsATG/Basic.lean) | 2,440 | Exact `Q`/`IV`/`FIV` ($10^{12}$), certified transcendental bounds, computable `IsPrime`/`padicVal`/`radGt3`/`sDiv`, axiom-free `RealLogField` |
| [`ArithDynamicsATG/Covers.lean`](ArithDynamicsATG/Covers.lean) | 974 | **Zero-axiom** Belyi identities, signed discriminants, good reduction $q \ge 5$, $f_{X_0(8)}$ zero real marks on $t < 1$, global $L^2$ convexity height excesses for $f_{24}, f_{X_0(8)}, f_{18}$ |
| [`ArithDynamicsATG/CriticalOrbit.lean`](ArithDynamicsATG/CriticalOrbit.lean) | 2,883 | **Zero-axiom** pairwise-coprime $\widetilde{A}_n$ recursion, exact-multiplicity rigid divisibility ($p \mid d$ included), 6-line PCF classification, 8-line $K = 1$ universal growth trichotomy, B1/B2/Case IV bounds, 5 `decide`-verified modular witnesses |
| [`ArithDynamicsATG/IntervalCerts.lean`](ArithDynamicsATG/IntervalCerts.lean) | 1,077 | **Zero-axiom** pure-kernel `decide` `FIV` certs for all Tables 1–3 constants, $d = 2$ ($n \ge 11$ to $\infty$), $d = 3..31$ & infinite-$d$ ($d \ge 21 \to \infty$) tail, Theorem 2, and Section 7 Szpiro/Mordell |
| [`ArithDynamicsATG/ArborealAndDensity.lean`](ArithDynamicsATG/ArborealAndDensity.lean) | 1,172 | **Zero-axiom** $d$-th power stability reduction, uniform index formulas, iterate discriminants, $p_n \to 0$ decay, $\mathbb{F}_p$ bijectivity for $p \not\equiv 1 \pmod d$, axiom-free `ArborealGaloisSystem` |
| [`ArithDynamicsATG/MainTheorems.lean`](ArithDynamicsATG/MainTheorems.lean) | 4,151 | Minimal 5-axiom external ATG boundary; all 11 headline theorems (Theorems 1A, 1B, 2, Section 7) |
| [`ArithDynamicsATG.lean`](ArithDynamicsATG.lean) / [`AuditAxiomsArithDyn.lean`](AuditAxiomsArithDyn.lean) | 6 / 111 | Root export & `#print axioms` audit across 52 core theorems + 11 headline theorems |

### 7. `DiophantineCombATG` — Family 007 (`7,014` lines)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`DiophantineCombATG/Basic.lean`](DiophantineCombATG/Basic.lean) | 1,756 | Exact `Q`/`IV`/`FIV` ($10^{12}$), certified transcendental bounds, `IsKFull`, `IsBipartiteKthQuad`, `IsBipartiteKthQuint`, `HilbertCube`, axiom-free `RealLogField` |
| [`DiophantineCombATG/AlgebraicGap.lean`](DiophantineCombATG/AlgebraicGap.lean) | 470 | **Zero-axiom** telescoping, Bernoulli, and Lemma 2.1 quadruple ($d > k^k a^{k-1} b^{k-2}$) and quintuple ($e > k^{k^2} a^{k^2-k} b^{k^2-3k+1}$) gap proofs |
| [`DiophantineCombATG/IntervalCerts.lean`](DiophantineCombATG/IntervalCerts.lean) | 731 | **Zero-axiom** pure-kernel `decide` `FIV` certs for Cover $D$ (`cfgD_quad12`, `cfgD_quint6`, `cfgD_ext5..12`) and Cover $X$ (`cfgX_sharp` + `OAI-Beal` cross-check) |
| [`DiophantineCombATG/LocalAccounting.lean`](DiophantineCombATG/LocalAccounting.lean) | 1,846 | **Zero-axiom** prime-by-prime $\Lambda_p$ accounting on Cover $D$ (Cases 1–4c, $\lambda_2^{\mathrm{extra}} = 0$, $\lambda_3^{\mathrm{extra}} \le 7/29$) and Cover $X$ ($\nu \ge 4$ for $4$-full gaps) |
| [`DiophantineCombATG/MainTheorems.lean`](DiophantineCombATG/MainTheorems.lean) | 2,118 | Minimal 2-axiom ATG boundary (`oai_cover_D_master_bound`, `oai_cover_X_master_bound`); all headline Theorems 1–4 |
| [`DiophantineCombATG.lean`](DiophantineCombATG.lean) / [`AuditAxiomsDiophComb.lean`](AuditAxiomsDiophComb.lean) | 15 / 78 | Root export & `#print axioms` audit across 49 core & main theorems |

### 8. `WallSunSunATG` — Family 008 (`8,600` lines)

| Module | Lines | Verified Contents |
|---|---:|---|
| [`WallSunSunATG/Basic.lean`](WallSunSunATG/Basic.lean) | 1,970 | Exact `Q`/`IV`/`FIV` ($10^{12}$), certified logs, computable `IsPrime`/`padicExp`/`radOdd`/`unitaryPart`/`sigmaK`, axiom-free `RealLogField` |
| [`WallSunSunATG/LucasArithmetic.lean`](WallSunSunATG/LucasArithmetic.lean) | 942 | **Zero-axiom** $V_{2k}^2 - 4 = \Delta U_{2k}^2$, $U_{4k} = U_{2k} V_{2k}$, exact mod-4 periodicity ($4 \nmid V_{2k}$), coprimality, $5 \mid k$ Fibonacci saving, Binet bounds |
| [`WallSunSunATG/RankAndLTE.lean`](WallSunSunATG/RankAndLTE.lean) | 1,223 | **Zero-axiom** quadratic-ring arithmetic $(\mathbb{Z}/p\mathbb{Z})[X]/(X^2 - PX + Q)$, Frobenius theorem, geometric-sum lifting, rank of apparition, full non-Lucas–Wieferich & non-Wieferich criteria |
| [`WallSunSunATG/IntervalCerts.lean`](WallSunSunATG/IntervalCerts.lean) | 716 | **Zero-axiom** pure-kernel `decide` `FIV` certs & exact algebraic proofs of $R_*, Y_*, A_*, A_*/Y_*, R_*/(2Y_*)$ at $b_* = 1 + \sqrt{5/8}$ and $\varphi^{-4} < \log\varphi$ |
| [`WallSunSunATG/Counting.lean`](WallSunSunATG/Counting.lean) | 1,986 | **Zero-axiom** finite sums, double-sum swapping, odd-multiple bounds, primitive sieves, full repetition-bounded counting lemma (including $p = 3$ and $N = 0$) |
| [`WallSunSunATG/MainTheorems.lean`](WallSunSunATG/MainTheorems.lean) | 1,705 | Minimal 2-axiom `OAI-EMW` boundary (`oai_emw_thm_A_progression_bstar`, `oai_emw_cor_A_wieferich`); all headline Theorems 1–3 |
| [`WallSunSunATG.lean`](WallSunSunATG.lean) / [`AuditAxiomsWallSunSun.lean`](AuditAxiomsWallSunSun.lean) | 6 / 52 | Root export & `#print axioms` audit |
