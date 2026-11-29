# Re-Calibrated 3-Lens Top 40 Reorder Specification (V2)

**Purpose:** Fixes the Lens A structural distortion identified in external review (where `Cross-Frontier Impact` boosted classical/folklore/paper-bridged/parametric campaign results into Lens A Tier S) while preserving Lens B (North-Star Campaign Leverage) and introducing **Lens C (Formalization / Mathlib Milestone)** so classical Lean engineering landmarks (especially Arbitrary-Rank Henselian Hilbert Ramification Tower) receive full Tier S recognition without distorting external mathematical publishability.

---

## 1. Reformed Lens A Rubric (100 Points — Strictly External Mathematical Publishability)

- **`publishability` (`/25`)**: Standalone external interest & journal fit for model theorists, valuation theorists, and algebraic geometers outside this campaign (ZERO internal campaign boost).
- **`originality` (`/20`)**: Mathematical originality & non-folklore novelty (replaces `cross_frontier_impact` in Lens A! Classical 20th-century theorems like Hilbert ramification or Fontaine–Wintenberger APF collapse cap at `4–8/20` regardless of Lean difficulty; parametric AG wrappers cap at `10–14/20`).
- **`surprise_sharpness` (`/20`)**: Unexpected phase transitions, sharp zero-gap dichotomies, or breaking strong ambient hypotheses (`hFinResidue`, `IsHenselianVal`, `p ≠ 2`).
- **`unconditionality` (`/20`)**: Strictly uniform forensic scale across all 40 entries:
  - `20`: All primes $p \ge 2$ (or all chars), zero `hFinRes`/`hFinResidue`/extra `IsHenselianVal`/parametric/paper caveats.
  - `19`: All primes $p \ge 2$ with `hFinRes` ONLY (no `hFinResidue`, no `IsHenselianVal`), OR arbitrary-rank `stdCoarsen` ambient transfer, OR $p \ge 3$ only (no other caveats).
  - `18`: All primes $p \ge 2$ with `hFinRes` + `IsHenselianVal` (e.g. 1-var general rational $W_n$), OR `hFinResidue` without `IsHenselianVal` (e.g. affine line arrangements), OR $p = 2$-only (no other caveats).
  - `17`: Requires `hFinResidue` + `IsHenselianVal` (incl. `p ≥ 5` Weierstrass), OR $p = 2$-only with an additional domain restriction (e.g. $W_2$ at $b = t^{1/4}$).
  - `16`: Assumption-parametric external AG hypothesis (CP09 $d \le 3$, Temkin, Popescu ind-smoothness, Knaf–Kuhlmann) OR paper-bridged instantiation (`APFTowerRing`).
- **`proof_depth` (`/15`)**: Mathematical & formal proof architecture depth (re-weighted from 20 to 15 so Lean proof difficulty of classical theorems cannot crowd out original mathematics).

**Tiers:** `S` = `85–100`, `A` = `72–84`, `B` = `60–71`.

**Terminology & Framing Fixes (Mandatory):**
1. **Old `#4` (`All-Length W_n NIP/IP & TP_2`):** Remove every occurrence of `"strictly NIP"` when referring to finite unions of affine subgroup cosets (cosets under additive translates are **stable**, whereas `"strictly NIP"` means NIP and unstable!). Reframe cleanly as **"NIP (in fact stable under additive translates)"**, and spotlight the genuinely new strict top-layer $W_n$ shattering + zero-eq rational $W_n$ `IP` + $\mathrm{TP}_2$ dichotomy (crediting Kaplan–Scanlon–Wagner 2011).
2. **Old `#14` (`Cartier–Weil`):** Reframe headline away from textbook $\det(\mathrm{Res}) = \mathrm{Norm}(\det)$ / $\mathrm{Norm} = \mathrm{Frob}$ toward **"Selective $p$-Basis Multi-Equation Unwinding & Exact $\mathcal{O}_{w_1}/\mathfrak{m}_{w_1}$ Preservation"**.
3. **Old `#6` (`Multi-Op Linear QE on R_1`):** Lead externally with $R_1$ (of direct interest via Jahnke–Kartas / Anscombe–Jahnke), framing transfer to `RCrit p` as an application.
4. **Lens C (Formalization / Mathlib Milestone):** Add `form_rank` (`1..40`), `form_score` (`0..100`), `form_tier` (`S|A|B`), and `form_rationale` (1 crisp sentence) on every entry, placing **Arbitrary-Rank Henselian Hilbert Ramification Tower in Lean 4** at **`Form #1 (97, S)`**!

---

## 2. Complete 40-Item Reorder Table (Lens A V2 · Lens B Preserved · Lens C Added)

| New A# | Old A# | Score (Tier) | P/25 | O/20 | S/20 | U/20 | D/15 | B# (Camp) | C# (Form) | Bucket | Short Title |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **1** | #1 | **95 (S)** | 25 | 19 | 18 | 18 | 15 | B#9 (91) | C#2 (95) | **B1 (Paper 1)** | Global 1-Var Rational All-Length $W_n$ |
| **2** | #9 | **93 (S)** | 24 | 19 | 18 | 19 | 13 | B#17 (88) | C#6 (91) | **B1 (Paper 2)** | Carry-Free Coupled $W_n$ Polydisk, Multivar Laurent & Imperfect $\mathbb{F}_3$ Boundary |
| **3** | #5 | **92 (S)** | 23 | 19 | 18 | 19 | 13 | B#20 (86) | C#4 (93) | **B1 (Paper 3)** | Infinite-Residue 2-Var Global $W_n$ Engine (`hFinRes` Only, Zero `IsHenselianVal`) |
| **4** | #11 | **91 (S)** | 23 | 18 | 17 | 20 | 13 | B#1 (96) | C#11 (87) | **B1 (Paper 4)** | Disjoint-Ball Quantifier Compression & Two-Sided $\Sigma_3(1,1)$ Equivalence |
| **5** | #6 | **91 (S)** | 23 | 18 | 17 | 20 | 13 | B#3 (94) | C#9 (89) | B2 | All-Prime Multi-Op Linear $\mathcal{L}_{\mathrm{wild}}$ QE & Ultrametric CRT on $R_1$ |
| **6** | #3 | **90 (S)** | 23 | 18 | 17 | 17 | 15 | B#13 (89) | C#3 (94) | **B1 (Paper 5)** | All Char $p \ge 5$ Weierstrass Cubics & All-$p$ Singular/Binomial Curve $W_n$ |
| **7** | #8 | **89 (S)** | 22 | 18 | 17 | 18 | 14 | B#16 (88) | C#7 (90) | B1 | Arbitrary Finite Affine Line Arrangements, Tropical & Weighted-Blowup $W_n$ |
| **8** | #10 | **89 (S)** | 22 | 18 | 17 | 19 | 13 | B#21 (85) | C#8 (90) | B1 | Arbitrary-Rank 2-Var Moving-Pole & $M_{0,4}$ Crossing `(W-Disj)` Transfer |
| **9** | #19 | **89 (S)** | 22 | 18 | 19 | 20 | 10 | B#33 (76) | C#22 (80) | B1 | Odd-$p$ vs. Char-2 Global Bilinear Hyperquadric Dichotomy on $\mathbb{F}_p((t))$ |
| **10** | #13 | **87 (S)** | 21 | 17 | 16 | 19 | 14 | B#10 (91) | C#10 (88) | B3 | Absolute $K_0$-Unwinding of Multi-Step Kuhlmann, Bézout Ferocious & `rat.rk=2` |
| **11** | #24 | **86 (S)** | 21 | 18 | 17 | 19 | 11 | B#29 (80) | C#18 (82) | B1 | Mixed-Rank `(W-Disj)` Global Rigidity vs. Degree-1 Berkovich Cover Break |
| **12** | #26 | **86 (S)** | 21 | 17 | 17 | 19 | 12 | B#35 (74) | C#15 (84) | B1 | Zero-Gap Non-Abelian Heisenberg Dichotomy & 2-Curve Surjectivity |
| **13** | #4 | **83 (A)** | 20 | 15 | 16 | 20 | 12 | B#11 (90) | C#16 (84) | B3 | All-Length $W_n$ Top-Layer `IP` Shattering, Zero-Eq Rational `IP` & `TP_2` Dichotomy |
| **14** | #15 | **83 (A)** | 20 | 16 | 16 | 19 | 12 | B#23 (84) | C#14 (85) | B1 | Katz–Gabber, $W_2$ Superelliptic & Kummer Curves Over Henselian Fields |
| **15** | #16 | **83 (A)** | 20 | 17 | 17 | 17 | 12 | B#15 (89) | C#12 (86) | B2 | Galois `tau2`, All-$n$ `E_n`, $\mathbb{Z}$-Chains, Zero $W_2$ & Odd-$p$ $2/p$-Ball |
| **16** | #22 | **82 (A)** | 19 | 17 | 17 | 17 | 12 | B#8 (92) | C#13 (86) | B2 | Power-of-$p$ Ultrapower $u_0$ & Infinite Vertical-Tower EF Match |
| **17** | #18 | **82 (A)** | 19 | 16 | 16 | 20 | 11 | B#12 (90) | C#19 (82) | B2 | `RCritUnperf` FO Separation & Non-Isomorphism `RCrit ≇ R1` |
| **18** | #21 | **81 (A)** | 20 | 14 | 15 | 20 | 12 | B#14 (89) | C#17 (83) | B1 | Uniform $\mathcal{O}_v$-Def, $d=1$ LU & Compactness–Krasner $\Sigma_3$ Barrier |
| **19** | #7 | **79 (A)** | 19 | 12 | 15 | 20 | 13 | B#2 (95) | C#5 (92) | B3 | Explicit Hahn-Series Obstruction to Relative Ind-Smoothness |
| **20** | #17 | **78 (A)** | 20 | 14 | 16 | 16 | 12 | B#6 (93) | C#20 (81) | B3 | $d=4$ Composite-Rank Reduction & $E_0/K_1$ Coarsening Inseparability Trap |
| **21** | #23 | **78 (A)** | 18 | 15 | 15 | 20 | 10 | B#18 (87) | C#24 (79) | B2 | Ultrapower Spine Collapse & Double Annihilator |
| **22** | #27 | **78 (A)** | 18 | 15 | 16 | 19 | 10 | B#25 (83) | C#23 (80) | B1 | Unbounded Defect CIs (`S1`–`S3`) & Collision-Ray Dichotomy |
| **23** | #14 | **75 (A)** | 18 | 13 | 13 | 20 | 11 | B#22 (85) | C#21 (81) | B1 | Selective $p$-Basis Multi-Equation Unwinding & $\mathcal{O}_{w_1}/\mathfrak{m}_{w_1}$ Preservation |
| **24** | #30 | **75 (A)** | 18 | 15 | 15 | 17 | 10 | B#32 (77) | C#26 (78) | B2 | Nottingham Group $G_N$ & 3-Way Exists-Forall $R_1$ Separation |
| **25** | #25 | **74 (A)** | 18 | 14 | 15 | 16 | 11 | B#19 (86) | C#28 (77) | B3 | Ind-Smooth Transfer vs. Singular CI Zariski-Density No-Go |
| **26** | #31 | **74 (A)** | 18 | 14 | 15 | 17 | 10 | B#24 (84) | C#29 (76) | B2 | Non-Model-Completeness Hierarchy & $\Phi_N$ Incompleteness |
| **27** | #32 | **74 (A)** | 17 | 14 | 15 | 19 | 9 | B#34 (75) | C#30 (76) | B1 | $k=3$ $S_4$ Stabilizer Transition & Depth-$D$ $\mathrm{UT}_{D+1}$ Kill |
| **28** | #29 | **72 (A)** | 18 | 13 | 14 | 16 | 11 | B#26 (82) | C#27 (77) | B3 | All-$d$ Abhyankar & Cartier-Depth-2 Transfer |
| **29** | #33 | **72 (A)** | 17 | 14 | 14 | 18 | 9 | B#30 (79) | C#32 (74) | B1 | Normic Conic $H^*$ vs. $K_0((\varepsilon))$ & Tame $\Sigma_3(1,2)$ |
| **30** | #20 | **71 (B)** | 17 | 10 | 12 | 20 | 12 | B#4 (94) | C#25 (79) | B3 | 3-Way Popescu Existential Equivalence |
| **31** | #2 | **71 (B)** | 17 | 5 | 14 | 20 | 15 | B#5 (93) | **C#1 (97)** | B1 | Arbitrary-Rank Henselian Hilbert Ramification Tower in Lean 4 |
| **32** | #34 | **71 (B)** | 17 | 14 | 14 | 17 | 9 | B#27 (82) | C#31 (75) | B2 | `RCrit` $\mathrm{acl}(\emptyset)=\mathbb{F}_p$, Escape-Set & Imperf-Deg-1 Rigidity |
| **33** | #28 | **69 (B)** | 17 | 8 | 14 | 20 | 10 | B#31 (78) | C#33 (74) | B3 | 1st-Order Hasse–Schmidt Defectless Criterion (Kuhlmann–Matignon) |
| **34** | #35 | **69 (B)** | 17 | 13 | 13 | 19 | 7 | B#40 (67) | C#38 (69) | B3 | Moore–Gram Valuation Excess Closed Form |
| **35** | #37 | **69 (B)** | 17 | 13 | 14 | 18 | 7 | B#36 (73) | C#37 (70) | B2 | $R_1$ Heisenberg `IP`, `TP_2` & Depth-3 Washout |
| **36** | #38 | **68 (B)** | 17 | 12 | 13 | 18 | 8 | B#39 (69) | C#35 (72) | B1 | Rank-2 Drinfeld Ore Factorization Kill |
| **37** | #36 | **67 (B)** | 17 | 11 | 13 | 18 | 8 | B#28 (81) | C#36 (71) | B3 | Ferocious Coarsening & REL Counterexample |
| **38** | #12 | **66 (B)** | 16 | 8 | 14 | 16 | 12 | B#7 (92) | C#34 (73) | B2 | APF Truncation-Ring Collapse ($R_{\mathrm{half}} \cong R_1$) |
| **39** | #39 | **66 (B)** | 16 | 11 | 12 | 19 | 8 | B#38 (70) | C#39 (68) | B1 | Tate Descent Kill, Two-Scale Decoupling & 1-Line $\exists$-Val |
| **40** | #40 | **65 (B)** | 16 | 11 | 13 | 17 | 8 | B#37 (72) | C#40 (67) | B2 | Hasse–Arf Floor, Moore-4 Wall & $E_{n,m}$ Classification |

**Lens A V2 Tier Counts:** `S = 12` (`#1`–`#12`) · `A = 17` (`#13`–`#29`) · `B = 11` (`#30`–`#40`).

---

## 3. Top 5 Overall External Contribution with `"Ready to Lead"` (`Bucket 1`) — Assigned to `paper-writer-bee`

1. **Paper 1 (Ext `#1`, 95, B1):** Global 1-Variable General Rational All-Length Artin–Schreier–Witt Classification (`W9PerfectWnGlobalBivar.lean`)
2. **Paper 2 (Ext `#2`, 93, B1):** Carry-Free Multivariable Coupled & Laurent All-Length Artin–Schreier–Witt Classification and the Sharp Imperfect $\mathbb{F}_3((t))$ Boundary (`PerfectWittAllLength.lean`, `PosHeisLII.lean`, `W8PerfectRationalWn.lean`, `CoupledArtinSchreier.lean`)
3. **Paper 3 (Ext `#3`, 92, B1):** Global Bivariate All-Length Artin–Schreier–Witt Tameness over Infinite Residue Fields (`W10PerfectBivarGeneral.lean` §4 — zero `hFinResidue`, zero `IsHenselianVal`)
4. **Paper 4 (Ext `#4`, 91, B1):** Disjoint-Ball Quantifier Compression and Two-Sided $\Sigma_3(1,1)$ Equivalence in Henselian Valued Fields (`W7Sigma3Abhyankar.lean`)
5. **Paper 5 (Ext `#6`, 90, B1):** Global All-Length Artin–Schreier–Witt Classification for Weierstrass Cubics, Singular Plane Curves, and General Binomial Curves (`W10PerfectBivarGeneral.lean` §§1–2, 4E)
