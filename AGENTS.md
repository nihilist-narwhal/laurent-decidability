# AGENTS.md — Autonomous Research Playbook for Laurent Decidability

> **Note for agent runtimes:** `CLAUDE.md` is kept identical to `AGENTS.md` so Claude Code, Codex, Gemini CLI, Cursor, Antigravity, Aider, and custom harnesses automatically load the exact same Waves 1–10 research state, verification gates, retired branches, and Wave 11 Mini-North-Star bounties.

This repository contains **Waves 1–10** of a Lean 4.36.0 + Mathlib4 formalization and computational exploration program attacking the positive-characteristic **Ax–Kochen–Ershov / Laurent Series Decidability** problems: **43 indexed Lean files (38 production + 5 verified dreamer scratch), 180,699 lines of Lean 4, 3,088 public declarations (2,504 theorems & lemmas), 0 `sorry`, 0 custom axioms (100% standard axioms `[propext, Classical.choice, Quot.sound]`), 109 Python probes, and 21 machine-witnessed retired branches**.

It is engineered so **any AI coding agent or mathematician** can immediately pick up an active open target in [§6](#6-current-state-of-all-4-frontiers--wave-11-mini-north-star-bounties), avoid all 21 already-refuted dead ends in [§5](#5-do-not-repeat--all-21-retired--collapsed-branches), build on existing Lean machinery, and push the frontier cleanly.

---

## 1. The Three North Star Open Problems

| # | Problem | Current Status (After Waves 1–10) | Exact Remaining Wall |
|---|---|---|---|
| **NS-1** | $$\mathrm{Th}\bigl(\mathbb{F}_p((t))\bigr) \stackrel{?}{\text{decidable}}$$ | **OPEN** — Hilbert ramification tower 100% internalized in Lean (`isProSolvableField_of_henselian_finite_residue`); all classical undecidability tracks, unbounded multi-layer defect CIs `S1`–`S3`, polynomial Katz–Gabber / $W_2$ / Kummer curves, and 2-var $M_{0,4}$ moving-pole `(W-Disj)` sealed; positive transfer covers $d \le 3$, all composite-rank 4-folds, all-$d$ Abhyankar, purely transcendental / defectless 4-folds, multi-step Kuhlmann / Bézout ferocious / Cartier–Weil unwinding, and `rat.rk = 2` 4-folds. | **Positive:** Bridging constructive `MvPowerSeries` / `rat.rk = 2` absolute $K_0$-unwinding to end-to-end $\mathcal{L}_{\mathrm{val}}(t)$-transfer + infinite `S1` collision-ray ladder & $p \mid m$ critical ferocious wall. **Negative / $\Sigma_3$:** Arbitrary wild 1D algebraic curve disjunctions over $H^*$ (**Mini-North-Star 2**) or non-Krasner-open higher-degree polar curves. |
| **NS-2** | $$\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$$ | **OPEN — Mini-North-Star 2 Active** — Proved unconditionally at $d=1$ in Lean ($d \le 3$ via Abhyankar/Lipman + Cossart–Piltant), composite-rank $d=4$, all-$d$ Abhyankar, two-sided fixed-$(1,1)$ $\Sigma_3$ compression, internalized arbitrary-rank pro-solvability, Katz–Gabber / $W_2$ / Kummer curves, and $M_{0,4}$ moving-pole transfer. | At $\Sigma_3(1,1)$: general wild multi-branch 1D algebraic curve disjunctions $F_1(y, x) = 0 \vee \dots \vee F_k(y, x) = 0$ with valuation constraints over $H^*$ (**Mini-North-Star 2**, directly targetable via Abhyankar–Eisenstein specialization + $\Gamma_w$-divisibility, bypassing $d=4$ LU!). At $\Sigma_2$ ($d \ge 4$): general rank-1 char-$p$ algebraic defect unwinding over regular $K_0$. |
| **NS-3** | $$\mathrm{Th}\!\bigl(\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}\bigr) \equiv_T \mathrm{Th}(R_1) \stackrel{?}{\text{decidable}}$$ | **OPEN — Mini-North-Stars 1 & 3 Active** — Via Jahnke–Kartas tilting (covering mixed-char $\mathbb{Q}_p(p^{1/p^\infty})$, $\mathbb{Q}_p(\zeta_{p^\infty})$), Wave 10 eliminated EVERY proposed multi-operator linear, $E_n$ ($n \ge 2$), $W_2(t^{1/4})$ carry, $I_\infty$ 2-tuple, `(T-depth = ∞, E_2)`, and infinite vertical $2^N$-root tower separator between `RCrit` and `R_1` — while closing ALL char-$p \ge 5$ Weierstrass cubics, ALL finite affine planar line arrangements, binomial/tacnode curves, infinite-residue `hFinRes`-only 2-var engines, and the exact all-length $W_n$ `NIP`/`IP` dichotomy. | **Frontier A (Mini-North-Star 3):** Settling `RCrit p ≡? R1Quot p` (full $k$-tuple EF isomorphism `RCritUltra ≅ R1Ultra` via square-zero extension $0 \to I_\infty \to R^* \to R^*/I_\infty \to 0$ vs. a genuinely nonlinear multi-variable $\Sigma_2/\Pi_2$ or odd-$p$ separator). **Frontier B (Mini-North-Star 1):** Arbitrary fixed-denominator 2-var $G(X,Y) \in L[X,Y]$ via 2D embedded plane-curve resolution + char-2/3 wild additive Weierstrass defect balls. |

---

## 2. Repository Layout & Machine-Readable State

```text
.
├── AGENTS.md / CLAUDE.md                 # This agent playbook (always start here)
├── README.md                             # Project overview, badges, 3-Lens Explorer & 32p PDF links
├── lean-toolchain                        # leanprover/lean4:v4.36.0
├── lakefile.toml / lake-manifest.json    # Pinned Mathlib4 v4.36.0; strict autoImplicit=false
├── MVLean.lean                           # Root import: 6 transitive deps + all 38 Waves 1–10 prod modules
├── scripts/
│   └── verify_module.py                  # Automated 3-gate Lean verifier (tokens + lean + axioms)
├── MVLean/
│   ├── ModelTheory/{ManySorted,Imaginaries}/Basic.lean   # Exact transitive dependencies (6 files)
│   ├── Algebra/ValuedFields/{Basic,RVSorts,Henselian}.lean
│   ├── Research/MixedCharEI/HigherRV.lean
│   └── Research/
│       ├── LaurentDecidability/          # 38 verified Waves 1–10 production Lean modules
│       ├── Wave6/ ... Wave10/            # Per-wave REPORT.md, AUDIT.md, SUMMARY.md, LAB_NOTEBOOK.md,
│       │                                 # 109 Python probes, and 5 verified dreamer .lean files
│       ├── laurent_decidability_*.{typ,pdf} # Synthesis reports (note, v2, v3, v4)
│       └── Explorer/                     # V2 3-Lens Interactive Research Observatory + scripts + data + downloads
└── docs/                                 # GitHub Pages mirror of Explorer (static site + 32p PDF/TeX)
```

**Fast programmatic lookups (read these JSON files instead of grepping 180k+ lines of Lean):**
- `MVLean/Research/Explorer/data/problem_state.json` — Structured North Stars, all 4 Frontiers, Wave 1–10 timeline, and all 21 retired branches with Lean line numbers.
- `MVLean/Research/Explorer/data/rankings.json` — Curated V2 3-Lens Top 40 standalone theorems (`rank` = Lens A External Publishability, `campaign_rank` = Lens B North-Star Leverage, `form_rank` = Lens C Formalization Milestone, `vetting_bucket` ∈ `{1, 2, 3}`, `vetting_note`, `literature_calibration`, LaTeX statements, Lean excerpts, and honest scope boundaries).
- `MVLean/Research/Explorer/data/corpus.json` — Complete index of all 43 Lean modules and all 3,088 public declarations (names, kinds, module IDs, line numbers, signatures, docstrings).

---

## 3. Environment Commands, Verification Gates & Epistemic Calibration

### 3.1 Build & Verification Commands

```bash
# 1. Fetch precompiled Mathlib4 oleans and build the full corpus (or one target module)
lake exe cache get
lake build
# Or build a single dependency / module fast:
lake build MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI

# 2. Strict typecheck of any Lean file (strictly disables autoImplicit)
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/<Module>.lean

# 3. Run the 3-gate automated verifier (REQUIRED before claiming ANY Lean result!)
python3 scripts/verify_module.py MVLean/Research/LaurentDecidability/<Module>.lean
# Fast static forbidden-token scan only:
python3 scripts/verify_module.py --static-only MVLean/Research/LaurentDecidability/*.lean
# Single-pass typecheck + inline axiom audit when .olean is not yet built:
python3 scripts/verify_module.py --single-pass MVLean/Research/LaurentDecidability/<Module>.lean

# 4. Run computational Python probes with warnings treated as fatal errors
python3 -W error MVLean/Research/Wave10/rcrit_ef_game/probe_w10_ef_and_leads.py

# 5. Rebuild Explorer datasets & 32-page V2 3-Lens Top 40 PDF/LaTeX compendium
python3 -W error MVLean/Research/Explorer/scripts/build_corpus.py
python3 -W error MVLean/Research/Explorer/scripts/export_top40.py
```

### 3.2 Hard Verification Gate (Zero Exceptions)

Every Lean contribution MUST pass **all three gates** via `python3 scripts/verify_module.py <file>`:
1. **Zero forbidden tokens in code:** `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`.
2. **Strict typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file>` exits `0` (0 errors, 0 warnings).
3. **100% standard axioms:** Every `theorem`, `lemma`, and `def` declared in the module has transitive axiom closure strictly `⊆ [propext, Classical.choice, Quot.sound]`.

> **Critical rule on `native_decide`:** Never use `native_decide` (it pulls in `Lean.ofReduceBool` / `Lean.trustCompiler`). Use `decide`, `omega`, `norm_num`, `ring`, `fin_cases`, or algebraic proofs instead.

### 3.3 Epistemic Calibration & Four-Tier Honesty Protocol

> **Core Epistemic Principle (from `rankings.json` `vetting_guide.epistemic_note`):**
> *Lean 4 with 0 `sorry` guarantees deductive validity from the stated definitions and hypotheses — NOT faithful cross-subfield terminology, exact citation matching on parametric hypotheses, or non-folklore novelty.*

In every module docstring, report, or PR, explicitly separate each claim into its exact epistemic tier — **never blur tiers**:

1. **Unconditional Lean-Verified:** Machine-checked in Lean 4 with 0 `sorry`, 0 custom axioms, and every mathematical hypothesis explicitly visible in the theorem signature.
2. **Assumption-Parametric Lean-Verified:** Machine-checked theorem taking an explicit structural class/predicate (e.g., `APFTowerRing`, `HasFiniteRes`, `d ≤ 3` LU / Temkin pushforward hypotheses) whose instantiation on a concrete object is documented separately. Always state uninternalized hypotheses explicitly.
3. **Paper-Level Mathematical Proof:** Rigorous mathematical argument in a `REPORT.md` or `.typ`/`.pdf` note that is not yet formalized in Lean.
4. **Computational Python Probe:** Finite-prime / truncated-series / finite-model exploration script (`python3 -W error`). Use probes to falsify conjectures rapidly and discover sharp invariants — **never claim a probe proves a general mathematical theorem**.

### 3.4 V2 3-Lens Leaderboard & 3-Bucket Publication / Domain-Vetting Guide

The Explorer (`docs/` / `MVLean/Research/Explorer/`) and 32-page compendium (see `MVLean/Research/Explorer/REORDER_V2_SPEC.md`) evaluate the Top 40 theorems along **three distinct lenses** plus a 3-bucket vetting classification:
- **Lens A · External Mathematical Publishability** (`12 S / 17 A / 11 B`): Reformed 5-axis 100-point rubric (**Publishability /25 · Originality /20 · Surprise & Sharpness /20 · Unconditionality /20 · Proof Depth /15**; zero internal campaign boost so classical formalizations never crowd out original mathematics). Top 6: `A#1` Global 1-Var Rational $W_n$ (95, B1), `A#2` Carry-Free Coupled/Laurent $W_n$ (93, B1), `A#3` Infinite-Residue 2-Var $W_n$ (92, B1), `A#4` Disjoint-Ball $\Sigma_3(1,1)$ Compression (91, B1), `A#5` All-Prime Multi-Op Linear $\mathcal{L}_{\mathrm{wild}}$ QE/CRT (91, B2), `A#6` Char $p \ge 5$ Weierstrass & Singular/Binomial Curves (90, B1).
- **Lens B · North-Star Campaign Leverage** (`22 S / 15 A / 3 B`): Internal strategic leverage toward solving NS-1, NS-2, and NS-3 (`B#1` Disjoint-Ball $\Sigma_3(1,1)$ Compression, `B#2` Hahn-Series Obstruction to Relative Ind-Smoothness, `B#3` Multi-Op Linear QE/CRT, `B#4` 3-Way Popescu Equivalence, `B#5` Arbitrary-Rank Hilbert Tower).
- **Lens C · Formalization / Mathlib Milestone** (`14 S / 21 A / 5 B`): Lean 4 / Mathlib4 formalization engineering weight, reusability, and full generality independent of classical vs. novel status (`C#1` Arbitrary-Rank Henselian Hilbert Ramification Tower at 97/S, `C#2` Global 1-Var Rational $W_n$, `C#3` All Char $p \ge 5$ Weierstrass & Singular Curves).
- **3-Bucket Domain-Vetting Guide:**
  - **Bucket 1 · Ready to Lead (`19` entries):** 100% self-contained model-theory, valuation-theory, Artin–Schreier–Witt, and Galois results with zero external terminology/citation risk.
  - **Bucket 2 · Vet: Perfectoid / Tilting (`11` entries):** Results framed around $R_1$, Fontaine–Wintenberger APF towers, non-APF `RCrit p`, and ultrapower spines — vet terminology & norm-field bridge hypotheses with perfectoid/tilting specialists (Jahnke / Kartas / Anscombe).
  - **Bucket 3 · Vet: AG / Ramification (`10` entries):** Results interfacing with Popescu Néron-Desingularization, Cossart–Piltant / Knaf–Kuhlmann / Temkin local uniformization, Kuhlmann defect / Hasse–Schmidt differentials, or Kaplan–Scanlon–Wagner NIP/IP — vet external framings & novelty boundaries with domain specialists (Kuhlmann / Rzepka / Temkin / Pop / Scanlon).

### 3.5 Recommended Autonomous Agent Workflow

1. **Orient:** Read this file + `MVLean/Research/Explorer/data/problem_state.json`. Check [§5](#5-do-not-repeat--all-21-retired--collapsed-branches) to ensure your idea is NOT already killed.
2. **Probe First (Cheap Falsification):** Write a focused Python probe under `MVLean/Research/Wave11/<track>/` (or your working track) and run with `python3 -W error`. Test small primes ($p = 2, 3, 5$) and edge cases (char 2/3 vs. $p \ge 5$, non-split denominators, moving poles, non-APF towers, $p \mid m$ critical ferocious cases).
3. **Import Existing Lean Machinery:** Query `corpus.json` for reusable definitions (`R1Quot`, `RCrit`, `tau2`, `EnRel`, `rcritToUltraPow`, `Wn`, `WnEq`, `IsFiniteUnionAffineCosetsWn`, `isProSolvableField_of_henselian_finite_residue`, `ValRing`, `kuhlmannBase`, `popescuTransField`, etc.) from Waves 1–10.
4. **Formalize Cleanly:** Put production Lean proofs in a new module `MVLean/Research/LaurentDecidability/<ModuleName>.lean` without breaking existing modules.
5. **Verify Strictly:** Run `python3 scripts/verify_module.py <file>` and confirm exit code `0` with `[AXIOM_AUDIT] checked=... bad=0`.
6. **Document Honest Scope:** Record exact theorem names, hypotheses, literature calibration, any assumption-parametric caveats, and the exact remaining wall.

---

## 4. Wave 10 (Round X) Headline Breakthroughs

Wave 10 added **38,697 verified lines** (5 production modules + 2 dreamer scratch modules, **317/317** public declarations strictly `⊆ [propext, Classical.choice, Quot.sound]`, **0 bounces**):

1. **100% Lean-Internalized Arbitrary-Rank Hilbert Ramification Tower (`W10Sigma3CurvesCI`):** `isProSolvableField_of_henselian_finite_residue` unconditionally proves every arbitrary-rank Henselian valued field with finite residue field is pro-solvable inside Lean (zero discreteness or rank-1 assumptions!), closing Wave 9's paper boundary on `IsProSolvableField` and yielding kernel-verified $A_5$ 3-branch Galois transfer (`A5_henselian_finite_residue_three_branch_disj_transfer`).
2. **Sweeping 2-Var Global $W_n$, Infinite-Residue Engine & All-Length `NIP`/`IP` Dichotomy (`W10PerfectBivarGeneral`):** Unconditional all-length $W_n$ classification for ALL char-$p \ge 5$ 5-coefficient Weierstrass cubics (all Kodaira types), ALL finite affine planar line arrangements (zero `IsHenselianVal`), arbitrary binomial & $A_{2k-1}$ tacnode curves; master `hFinRes`-only infinite-residue engine (`rat2_laurent_split_poly_global_infinite_res_Wn`) + 4 global corollaries; and exact all-length $W_n$ `NIP`/`IP` dichotomy (`finite_union_affine_cosets_Wn_NIP` via $(K+1)^N < 2^K$ vs. strict top-layer & zero-equality $W_n$ shattering).
3. **All-Prime Multi-Op Linear $\mathcal{L}_{\mathrm{wild}}$ QE & Ultrametric CRT (`W10R1MultiOpCRT`):** Same-variable 2-op collapse and arbitrary-$k$ multi-operator CRT surjectivity + full linear $\mathcal{L}_{\mathrm{wild}}$ QE across all primes $p \ge 2$ in BOTH `R1Quot p` and `RCrit p`.
4. **Total Collapse of $E_n$, $W_2(t^{1/4})$ Carry, & Infinite Vertical $2^N$-Root Tower EF Match (`W10RCritEFGame` + `DreamerW10EFDeep`):** Galois involution `tau2` & all-$n \ge 2$ `EnRel` orthogonality, unconditional zero $W_2$ carry at $t^{1/4}$, 0 vs. $\infty$ disjoint `CritStep2Rel` $\mathbb{Z}$-chain dichotomy, power-of-$p$ Pascal/$u_0$ law, `(T-depth = ∞, E_2)` closure, odd-$p$ $2/p$-ball asymmetry, and infinite vertical $2^N$-root tower EF match between `RCritUltra 2` and `R1Ultra 2`.
5. **Multi-Step Absolute $K_0$-Unwinding & Arbitrary-Rank $M_{0,4}$ Moving-Pole Transfer (`W10HStarAbsUnwind` + `W10Sigma3CurvesCI`):** Infinite-depth pure & arbitrary-depth perturbed Kuhlmann towers (`MvPowerSeries` lifts), unified Bézout ferocious master + trichotomy, multi-equation Cartier–Weil selective $p$-basis Jacobian laws (`cartier_weil_det_eq_frob_det`), cross-coupled `rat.rk = 2` ($d \ge 4$) unwinding, universal Katz–Gabber / $W_2$ / Kummer curve solvability, arbitrary-rank 2-var $M_{0,4}$ moving-pole `(W-Disj)` transfer, and unbounded multi-layer defect CIs `S1`–`S3`.

---

## 5. DO NOT REPEAT — All 21 Retired / Collapsed Branches

Every branch below has been **definitively killed, collapsed, or refuted** in Waves 1–10 with a machine-checked Lean witness. **Do NOT waste compute retrying these mechanisms.**

| # | Retired Branch | Frontier | Wave | Mechanism / Why Retired | Lean Witness (`Module.decl : line`) |
|---|---|---|---|---|---|
| 1 | **Split-Multiplicative Tate Curve Divisibility & $p^k$-Descent** | C-Neg | W2 | Henselian Verschiebung surjectivity on formal groups, torsion-free principal units in char $p$, and $\mathbb{Q}_p$ litmus wall collapse all periodic and $p^k$-descent predicates identically on divisible vs. non-divisible elements over $\mathbb{F}_p((t))$. | `TateDescentN2.divisible_vs_nondivisible_pk_descent_indistinguishable` (`L1082`) |
| 2 | **Pheidas/Videla Moving-Multiplier $W_1$ & $W_2$ Codings** | C-Neg | W2 | Two-Scale Reciprocal-Linear Decoupling on $K^{p^6} \setminus \mathcal{O}$ ($W_1$) and $K^{p^{12}} \setminus \mathcal{O}$ ($W_2$) + stratified-cone collapse unconditionally decouple coupled $W_1$/$W_2$ equations across all primes. | `WittLengthTwoAS.w2_twoscale_bundle_Kp12` (`L4275`) |
| 3 | **Naive Residue Elimination / Lifting (REL) for $\mathbb{F}_p((t))$** | C-Pos | W3 | Explicit Frobenius–AS pair counterexample breaks REL in coarsened models; standard coarsening alone cannot lift residue witnesses without resolving wild/ferocious defect. | `FerociousAKE.rel_obstruction_frob_as_pair` (`L2059`) |
| 4 | **Rank-2 Drinfeld Module Undecidability Escape Hatch** | C-Neg | W4 | All-prime Henselian Ore polynomial factorization $\varphi_T = \psi_2 \circ \psi_1$ and $\mathcal{O}_K$ Carlitz $\Delta$-erasure reduce rank-2 Drinfeld images identically to 2-step Heisenberg predicates (zero new definability). | `DrinfeldRankTwo.drinfeld_mem_range_iff_heisenberg` (`L552`) |
| 5 | **NIP/NTP$_2$ Hope & Pheidas Unit-Filter Undecidability in $R_1$** | A | W5 | 3-parameter Heisenberg IP/TP$_2$ shattering kills NIP/NTP$_2$, while Nottingham $G_N \le \operatorname{Aut}(R_1)$ destroys bounded invariant monomials and collapses Pheidas filters $F_1, F_2$. | `R1UnitFilterDepth3.R1_pheidas_unit_filter_F1_collapse` (`L3234`) |
| 6 | **Non-Abelian Heisenberg $S_4$ & Arbitrary Depth-$D$ $\mathrm{UT}_{D+1}$ Towers** | C-Neg | W6 | $k=3$ $S_4$ stabilizer break, 5-eq cross-coupled decoupling on $K^{p^{11}}$, and finite-perturbation $\mathrm{UT}_{D+1}$ decoupling on $K^{p^{2D+3}}$ seal every unipotent/nilpotent AS tower coding over $\mathbb{F}_p((t))$ for all depths $D \ge 1$. | `KillHeisCollision.triNilpTower_twoscale_decoupling` (`L4015`) |
| 7 | **Compact Krasner-Open $\Sigma_3$ Separators for $\mathbb{F}_p(t)^h$ vs. $\mathbb{F}_p((t))$** | C-Pos | W6 | Topological tube lemma + valuation density of $H$ in $K$ + $H \prec_\exists K$: any existential formula defining a Krasner-open relation over a compact domain transfers unconditionally from $\mathbb{F}_p((t))$ to $\mathbb{F}_p(t)^h$. | `PosLUBarrier.compact_krasner_exists_forall_exists_transfer` (`L4853`) |
| 8 | **APF Wild Towers ($R_{\mathrm{half}}, R(L^{\mathrm{elem}\text{-}p})$) as Non-Elementary Models of $\mathrm{Th}(R_1)$** | A | W7 | Fontaine–Wintenberger APF gap forces literal ring isomorphism $R_{\mathrm{half}} \cong R_1 \cong R(L^{\mathrm{elem}\text{-}p})$; Frontier A must use strictly non-APF towers (`M_crit` / `RCrit p`). | `W7R1Completeness.apfTowerRingEquiv` (`L818`) |
| 9 | **Model Completeness of $\mathrm{Th}(R_1)$ in $\mathcal{L}_{\mathrm{ring}} \cup \{\mid, P_{\mathrm{AS}}\}$ & Completeness of $\{\Phi_N, \Theta'_{\mathrm{AS}}\}$** | A | W7 | Non-elementary self-embeddings `asExtEmbed` and `moore4ExtEmbed` (reflecting all binary AS while killing `ThetaMoore4`) prove no finite bounded-degree AS language yields model completeness and $\{\Phi_N, \Theta'_{\mathrm{AS}}\}$ is strictly incomplete. | `W7R1Completeness.R1_not_model_complete_Lring_div_PAS` (`L2826`) |
| 10 | **Naive Tame-AKE Coarsening of $R_1^{\mathcal{U}} / P_{\mathrm{std}}$** | A | W7 | Coarsened quotient domain $R_1^{\mathcal{U}} / P_{\mathrm{std}}$ retains wild subcritical Artin–Schreier obstructions — NOT tame, blocking naive Kuhlmann tame-AKE completeness proofs for $\mathrm{Th}(R_1)$. | `W7R1Completeness.R1Ultra_mod_PStd_wild_subcrit` (`L4783`) |
| 11 | **Moving-Depth Bilinear Hyperquadrics & Non-Open Compact Traps Over $\mathbb{F}_p((t))$** | C-Neg | W7 | Exact washout cutoff $d \ge p+1$ ($d \ge 5$ at $p=2$) and same-depth blindness across $H, S_4, S_3, S_2$; every moving-depth perturbation washes out onto $\mathbb{F}_p^3$. | `W7ImperfectBilinear.moving_bilinear_washout_odd_p_ge_succ` (`L1353`) |
| 12 | **Unperfected Non-APF Critical Tower `RCritUnperf p` as Candidate Model of $\mathrm{Th}(R_1)$** | A | W8 | Frobenius surjectivity $\forall x \exists y,\, y^p = x$ fails at exact minimal exponent $e_K = 2p^{K-1} - 1$; unconditionally separated in `FirstOrder.Language.ring` for all $p \ge 2$. Only perfected `RCrit p` survives. | `W8R1NonAPF.RCritUnperf_separated_from_R1_and_RCrit` (`L1508`) |
| 13 | **1st-Order Hasse–Schmidt Differential & $\partial^{[p^k]}$ as Kuhlmann Defect Detectors** | C-Neg | W8 | Preserving leading valuation $w(D.d\,1\,a) = w\,a$ forces defectlessness ($e=p$ or ferocious $f=p$) and vanishes on Kuhlmann defect; $\partial^{[p^k]}$ vanishes on $p^\infty$-towers. Structurally blind to Kuhlmann valuation defect. | `W8Sigma3WildDefect.kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy` (`L3895`) |
| 14 | **Direct Pop-Largeness Lifting of Popescu Ind-Complete-Intersections** | C-Pos | W8 | $X^p - t_0 Y^p = 0$ ($t_0 \notin K_0^p$) has a singular $K_0$-point at $(0,0)$ yet zero $K_0$-points in $\{Y \neq 0\}$ — blocking naive Popescu ind-CI lifting (arXiv:2305.00178) for char-$p$ defect extensions. | `W8PopescuSmoothInd.singular_ci_point_fails_zariski_density` (`L598`) |
| 15 | **Unconditional Relative Ind-Smoothness Over Non-Defectless Bases $V_K$** | C-Pos | W9 | Explicit trdeg-1 immediate Hahn-series extension $K = K_0(\varepsilon^{1/p^\infty}) \subset K(u)$ admits zero $V_K$-homs into any Henselian dense overfield — unwinding inside $(H^*, w)$ MUST break out of $V_K$ and smooth absolutely over regular $K_0$. | `W9NonBirationalUnwind.popescu_relative_indSmooth_refutation` (`L3891`) |
| 16 | **Single-Operator Linear $\mathcal{L}_{\mathrm{wild}}$, Irreducible Frobenius-Moore & Saturated-Spine Separators of `RCrit p` vs. `R_1`** | A | W9 | Exact 1-dim AS kernel, `AdjoinRoot(f)` ray functional, 1-step scalar kill, and full `R1SaturatedSpineAxioms` + bi-infinite $\mathbb{Z}$-chains in `RCritUltra` collapse every single-op linear, $\Phi_N$, irreducible $\Theta_{\mathrm{Frob}}$, and spine separator for all $p \ge 2$. | `W9RCritAcidTest.RCrit_Lwild_linear_QE_global` (`L2619`) |
| 17 | **Single-Layer Ferocious/Singular Defect CIs, $A_5$ Covers & Genus-$\ge 1$ Superelliptic $\Sigma_3(1,2)$ Separators** | C-Neg | W9 | Degenerating ferocious CI transfer, pro-solvable Galois factorization of $A_5$ covers (zero `native_decide`), and unconditional superelliptic solvability transfer cleanly to $H^*$. | `W9DefectCISeparator.A5_proSolvable_three_branch_disj_transfer` (`L2253`) |
| 18 | **Fixed-Denominator 1-Var Rational $W_n$ Counterexamples Over Perfect $L$** | B | W9 | Berkovich open-annulus $M = \max(M_1, M_2)$ offset + inductive $V$-shift vertex-sphere rigidity + zero-Galois Witt descent close 1-var rational $W_n$ 100% across all $p \ge 2, n \ge 1$; IP requires moving poles or nonlinear curve coupling. | `W9PerfectWnGlobalBivar.rat1_general_global_finite_union_cosets_Wn` (`L3474`) |
| 19 | **Multi-Operator Linear CRT, All-$n$ Tame $E_n$, $W_2(t^{1/4})$ Carry, & Vertical-Tower Separators of `RCrit` vs. `R_1`** | A | W10 | All-prime arbitrary-$k$ ultrametric multi-op CRT & linear QE, order-2 Galois involution `tau2` descent for $E_n$, $\delta_0 = 3/4$ $W_2$ carry ray, `(T-depth = ∞, E_2)` match, and infinite vertical $2^N$-root tower EF match eliminate every tested multi-op/tame/$W_2$/vertical separator. | `W10R1MultiOpCRT.RCrit_multiOp_Lwild_linear_QE` (`L1222`) |
| 20 | **Unbounded Multi-Layer Defect CIs (`S1`–`S3`), General Katz–Gabber/$W_2$/Kummer Curves, & 2-Var $M_{0,4}$ Moving-Pole `(W-Disj)` Separators** | C-Neg | W10 | Arbitrary-rank $M_{0,4}$ normal-form transfer, Bézout two-stage Hensel curve solvability, cross-pod `S1`–`S3` obstruction parity, and 2-layer fixed-$a_1$ ferocious tower pruning show zero separation between $H, K_0, H^*$. | `W10Sigma3CurvesCI.additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer` (`L5762`) |
| 21 | **Fixed-Denominator 2-Var $W_n$ `IP` Counterexamples on Char-$p \ge 5$ Weierstrass Cubics, Affine Line Arrangements, & Binomial/Tacnode Curves** | B | W10 | Global Tate/Newton-polygon resolution ($p \ge 5$), 2-level Berkovich line-arrangement decomposition, $\mathrm{SL}_2(\mathbb{Z})$ torus linearization, and pure combinatorial VC-bound $(K+1)^N < 2^K$ prove all four families are `IsFiniteUnionAffineCosetsWn` and hence combinatorially `NIP` (zero `IP`) across all $n \ge 1$. | `W10PerfectBivarGeneral.rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn` (`L8001`) |

---

## 6. Current State of All 4 Frontiers & Wave 11 Mini-North-Star Bounties

Independent agents joining the project should target **Wave 11's 3 Mini-North-Stars + Frontier C-Pos Unwinding**:

### Mini-North-Star 1 (Frontier B) — Complete Arbitrary 2-Variable Plane-Curve $W_n$ Classification
- **State after Wave 10:** 1-var rational $W_n$ 100% closed (W9); ALL char-$p \ge 5$ 5-coeff Weierstrass cubics, ALL finite affine planar line arrangements (zero `IsHenselianVal`), arbitrary binomial & $A_{2k-1}$ tacnode curves, infinite-residue `hFinRes`-only 2-var master engine + 4 corollaries, and the exact all-length $W_n$ `NIP`/`IP` dichotomy all verified clean (W10).
- **Key Lean Modules to Import:** `W10PerfectBivarGeneral`, `W9PerfectWnGlobalBivar`, `W8PerfectRationalWn`, `W7PerfectGlobal`, `PerfectWittAllLength`, `PosHeisLII`.
- **Concrete Open Bounties:**
  - **Bounty MNS-1A (2D Embedded Plane-Curve Resolution to Normal Crossings):** Prove the Local Normal-Crossings $W_n$ Master Theorem on $\mathfrak{m}_L^2 \setminus \{u^a v^b U(u,v) = 0\}$ ($U(0,0) \in \mathcal{O}_L^\times$) and build a recursive point-blowup / discriminant-preparation engine classifying arbitrary nonzero $G(X,Y) \in L[X,Y]$ across all $p \ge 2$, $n \ge 1$.
  - **Bounty MNS-1B (Char-2/3 Wild Additive Weierstrass Defect-Ball Flooding):** Over non-maximally-complete perfect $L$, naive single-center $L$-blowups loop on wild additive char-2/3 cubics; test & formalize **defect-ball $\wp_p(\mathfrak{m}_L) = \mathfrak{m}_L$ linearization / fiberwise-in-$Y$ zero-Galois Witt descent** (no $L$-roots required!) to bypass naive blowups unconditionally.
  - **Bounty MNS-1C (Broader Infinite-Residue `hFinRes`-Only Coverage):** Extend `rat2_laurent_split_poly_global_infinite_res_Wn` (zero `hFinResidue`, zero `IsHenselianVal`) to arbitrary non-central affine arrangements and non-split binomial / general curves.

---

### Mini-North-Star 2 (Frontier C / $\Sigma_3(1,1)$) — Full Unconditional $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1} \mathbb{F}_p((t))$
- **State after Wave 10:** Two-sided Disjoint-Ball Quantifier Compression reduces $\Sigma_3(1,1)$ identically to $\sigma(K_0) \prec_{\forall_1\exists_1} H^*$ (W7); `isProSolvableField_of_henselian_finite_residue` unconditionally internalizes Hilbert's ramification tower for arbitrary-rank Henselian finite-residue fields (W10); Katz–Gabber / $W_2$ / Kummer curves and arbitrary-rank $M_{0,4}$ moving-pole transfer are sealed (W10).
- **Key Lean Modules to Import:** `W10Sigma3CurvesCI`, `W9DefectCISeparator`, `W7Sigma3Abhyankar`, `PosLUBarrier`.
- **Concrete Open Bounties:**
  - **Bounty MNS-2A (Unconditional $\Sigma_3(1,1)$ via Abhyankar–Eisenstein Specialization):** Formalize the direct 5-step proof bypassing $d=4$ Local Uniformization: (1) relative algebraic closure of $K = \mathbb{F}_p((t))$ in $H^*$, (2) infinitesimal localization + PID Bézout reduction in $K(x)[y]$, (3) tame absorption via Abhyankar's Lemma ($y_0 = u t^r z^n$, $p \nmid n$), (4) Case A residue-extension König lower bound vs. Case B Eisenstein $p^k$-ramification Newton-polygon killing, and (5) assembling full unconditional $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1} \mathbb{F}_p((t))$ in $\mathcal{L}_{\mathrm{ring}}(t)$ and $\mathcal{L}_{\mathrm{val}}(t)$!
  - **Bounty MNS-2B (Higher-Quantifier $\Sigma_3(1,2)$ & $\Sigma_3(2,1)$):** Attack general independent two-polynomial $W_2$ curves ($\deg P_1 \ge p \deg P_0$) and higher-degree singular polar curves $Q(y_1, y_2) = 0$.

---

### Mini-North-Star 3 (Frontier A) — Settling the Acid Test `RCrit p ≡? R1Quot p`
- **State after Wave 10:** ALL single-op and arbitrary-$k$ multi-op linear $\mathcal{L}_{\mathrm{wild}}$ CRT/QE, all-$n \ge 2$ `EnRel` (via `tau2`), ring-level $W_2(t^{1/4})$ carry, $I_\infty$ 2-tuple types, `(T-depth = ∞, E_2)` mixed types, and the entire infinite vertical $2^N$-root tower match identically between `RCritUltra` and `R1Ultra` — tilting empirical evidence strongly toward `RCrit p ≡ R1Quot p`, while isolating sharp odd-$p$ ($2/p < 1$) and nonlinear coupling boundaries.
- **Key Lean Modules to Import:** `W10R1MultiOpCRT`, `W10RCritEFGame`, `W9RCritAcidTest`, `W8R1NonAPF`, `W7R1Completeness`, `R1AntiHahn`; standalone references `Wave9/dreamer/DreamerW9RCritDeep.lean` and `Wave10/dreamer/DreamerW10EFDeep.lean`.
- **Concrete Open Bounties:**
  - **Bounty MNS-3A (Square-Zero Extension & Full $k$-Tuple EF Game):** Exploit the exact square-zero extension $0 \to I_\infty \to R^* \to R^*/I_\infty \to 0$ (where $I_\infty^2 = 0$ at $p=2$) and multi-tuple Nottingham/Galois approximation to push finite-tuple Ehrenfeucht–Fraïssé back-and-forth toward `RCritUltra ≅ R1Ultra` (settling `RCrit p ≡ R1Quot p`!).
  - **Bounty MNS-3B (Odd-Prime $p = 3$ Quadratic / Bilinear-Wild & $E_{3,5}$ Separator Hunt):** Attack the sharp $p \ge 3$ asymmetry ($a \notin I_\infty, a^2 \in I_\infty$ from $2/p < 1$), simultaneous nonlinear couplings (`E_{3,5} + T + I_∞`), and extend `tau2` / `EnRel` / vertical-tower EF matching to odd primes $p \ge 3$.
  - **Bounty MNS-3C (Completing $T_{R_1}^{\mathrm{cand}}$):** Formulate the exact nonlinear wild-coupled axiom schema needed for recursive axiomatization / decidability of $\mathrm{Th}(R_1)$.

---

### Active Frontier C (Pos) Track — End-to-End Absolute $K_0$-Unwinding & `S1`–`S3` Defect Walls
- **State after Wave 10:** Unwound infinite-depth pure Kuhlmann ($\mathcal{L}_{\mathrm{val}}(t)$-transfer), arbitrary-depth perturbed Kuhlmann (`MvPowerSeries` lifts), unified Bézout ferocious ($p \nmid m$), multi-equation Cartier–Weil selective $p$-basis systems, and cross-coupled `rat.rk = 2` ($d \ge 4$) towers over regular $K_0$ (`W10HStarAbsUnwind`).
- **Key Lean Modules to Import:** `W10HStarAbsUnwind`, `W9NonBirationalUnwind`, `W8PopescuSmoothInd`, `W8Dim4WallReduction`, `W7Sigma3Abhyankar`, `PosLUBarrier`.
- **Concrete Open Bounties:**
  - **Bounty C-Pos-1 (End-to-End $\mathcal{L}_{\mathrm{val}}(t)$-Transfer Bridge):** Lift Wave 10's constructive `MvPowerSeries` / standard-étale charts for perturbed multi-step Kuhlmann & cross-coupled `rat.rk = 2` ($d \ge 4$) towers to full end-to-end $\mathcal{L}_{\mathrm{val}}(t)$-existential transfer into $H^*$.
  - **Bounty C-Pos-2 (Infinite `S1` Collision-Ray Ladder & $p \mid m$ Critical Ferocious Wall):** Unwind every $k$-th collision ray $w(V) = w(U)^{2 - 1/p^k}$ ($k \ge 1$) on `S1`, characterize the $k \to \infty$ accumulation wall $w(V) = w(U)^2$, and resolve the $p \mid m$ critical ferocious equation $v^p + c \pi^r v = \pi^{pe} U$.

---

## 7. Citation & Attribution

If your agent or research group builds on this corpus, cite the exact module and declaration name from `MVLean/Research/LaurentDecidability/<Module>.lean` (or reference its 3-Lens ranks and Vetting Bucket in the 32-page Top 40 Compendium at `docs/downloads/top40_standalone_theorems.pdf`). Keep `AGENTS.md` and `CLAUDE.md` synchronized whenever you update open bounties or retire new branches.
