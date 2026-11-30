# AGENTS.md — Autonomous Research Playbook for Laurent Decidability

> **Note for agent runtimes:** `CLAUDE.md` is kept identical to `AGENTS.md` so Claude Code, Codex, Gemini CLI, Cursor, Antigravity, Aider, and custom harnesses automatically load the exact same **Waves 1–12** research state, verification gates, retired branches, and post-Wave 12 open bounties.

This repository contains **Waves 1–12** of a Lean 4.36.0 + Mathlib4 formalization and computational exploration program attacking the positive-characteristic **Ax–Kochen–Ershov / Laurent Series Decidability** problems: **55 verified Lean 4.36.0 files (46 production + 9 verified Wave 7–12 dreamer scratch), 259,992 lines of Lean 4, 4,258 public declarations (3,423 theorems & lemmas), 0 `sorry`, 0 `native_decide`, 0 custom axioms (100% standard axioms `[propext, Classical.choice, Quot.sound]`), 152+ audited Python probes (`-W error`; 174 total across Waves 6–12), and 21 machine-witnessed retired branches** *(5 consecutive zero-bounce waves across Waves 8–12!)*.

It is engineered so **any AI coding agent or mathematician** can immediately pick up an active open target in [§6](#6-current-state-of-all-4-frontiers--post-wave-12-open-research-bounties), avoid all 21 already-refuted dead ends in [§5](#5-do-not-repeat--all-21-retired--collapsed-branches), build on existing Lean machinery, and push the frontier cleanly.

---

## 1. The Three North Star Open Problems

| # | Problem | Current Status (After Waves 1–12) | Exact Remaining Wall |
|---|---|---|---|
| **NS-1** | $$\mathrm{Th}\bigl(\mathbb{F}_p((t))\bigr) \stackrel{?}{\text{decidable}}$$ | **OPEN — Major Wave 12 Advance** — Full unconditional two-sided $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(1,1)$ equivalence & first 3 unconditional 2D surface $\Sigma_3(2,1)$ equivalences (`W12Sigma3LvalSurfaces`), arbitrary-rank Hilbert ramification tower (`W10Sigma3CurvesCI`), end-to-end standard-étale $\mathcal{L}_{\mathrm{val}}(t)$-transfer for perturbed Kuhlmann & `rat.rk = 2` 4-folds (`W11DefectS1S3Unwind`), and multi-variable / depth-$d$ $p$-basis Presburger closure + $\mathbb{F}_2$ unit rigidity (`W12PBasisAndTilt`). | **Positive:** General unbounded-conductor 2D surface $\Sigma_3(2,1)$ (`K₀ → H`), higher-dim $\Sigma_3(m, d)$, odd-$p$ bilinear hyperquadric $p$-basis elimination, and general rank-1 char-$p$ defect unwinding beyond terminating $p \mid m$ descent. |
| **NS-2** | $$\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$$ | **OPEN — FULL 1D $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(1,1)$ CONQUERED (Wave 12!)** — `W12Sigma3LvalSurfaces` proved **unconditional two-sided $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t))$** (`sigma3_dimOne_Lval_equiv_unconditional`) for ALL primes $p \ge 2$, ALL outer parameter arities $r \ge 0$, and ALL unrestricted `ValQFFormula (r + 1) 1` (zero Local Uniformization!), PLUS the first 3 unconditional two-sided 2D surface $\Sigma_3(2,1)$ equivalences! | General arbitrary unbounded-conductor 2D surface $\Sigma_3(2,1)$ beyond bounded-conductor / strict-transform families, higher-dim $\Sigma_3(m, d)$, and general rank-1 char-$p$ algebraic defect at $\Sigma_2$ ($d \ge 4$). |
| **NS-3** | $$\mathrm{Th}\!\bigl(\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}\bigr) \equiv_T \mathrm{Th}(R_1) \stackrel{?}{\text{decidable}}$$ | **OPEN — All-Char Conics, Witt-Carry Staircase, Surgical $\psi$ & Stage 1–3 Tilt (Wave 12!)** — `W12WildWnStaircase` closed **100% unconditional all-characteristic plane conics (incl. ALL char 2)**, all singular char-2 Weierstrass cubics, and the Grand Unified All-Prime Wronskian Witt-Carry Staircase. `W12RCritSurgicalPsi` proved all-prime $\Phi_p$ unary EF-completeness, surgical ray-killers $\psi_k^{[p,c]}$ ($C_4/D_4/S_3/R_S(p) \hookrightarrow R_1^{\mathcal{U}}$), and nonlinear `LWildExtQF` transfer. `W12PBasisAndTilt` completed finite-level Stage 1–3 mixed-char `RCrit p` tilting. | **Frontier A:** Formalizing pure-$\mathcal{L}_{\mathrm{ring}}$ $\Sigma_1(R_1) = \Sigma_1(R_1^{\mathrm{Hahn}})$ decidability (Wave 12 Dreamer Blocker 1!) and pushing to depth-$\ge 3$ `RCrit p ≡? R1Quot p` / un-cancelled `FullC4Split`/`Q_8` below the top wall. **Frontier B:** Global coset finiteness for smooth genus-$\ge 1$ wild char-2/3 curves beyond local `Tie(1,3)` neighborhoods. |

---

## 2. Repository Layout & Machine-Readable State

```text
.
├── AGENTS.md / CLAUDE.md                 # This agent playbook (always start here)
├── README.md                             # Project overview, Waves 1–12 badges, 3-Lens Explorer & 32p PDF links
├── lean-toolchain                        # leanprover/lean4:v4.36.0
├── lakefile.toml / lake-manifest.json    # Pinned Mathlib4 v4.36.0; strict autoImplicit=false
├── MVLean.lean                           # Root import: 6 transitive deps + all 46 Waves 1–12 prod modules
├── scripts/
│   └── verify_module.py                  # Automated 3-gate Lean verifier (tokens + lean + axioms)
├── MVLean/
│   ├── ModelTheory/{ManySorted,Imaginaries}/Basic.lean   # Exact transitive dependencies (6 files)
│   ├── Algebra/ValuedFields/{Basic,RVSorts,Henselian}.lean
│   ├── Research/MixedCharEI/HigherRV.lean
│   └── Research/
│       ├── LaurentDecidability/          # 46 verified Waves 1–12 production Lean modules
│       ├── Wave6/ ... Wave12/            # Per-wave REPORT.md, AUDIT.md, SUMMARY.md, LAB_NOTEBOOK.md,
│       │                                 # 174 Python probes (152+ audited), and 9 verified dreamer .lean files
│       ├── laurent_decidability_*.{typ,pdf} # Synthesis reports (note, v2, v3, v4)
│       └── Explorer/                     # V2 3-Lens Interactive Research Observatory (Waves 1–10 index)
└── docs/                                 # GitHub Pages mirror of Explorer (Waves 1–10 static site + 32p PDF/TeX)
```

**Fast programmatic lookups (read these before grepping 259k+ lines of Lean):**
- `MVLean/Research/Wave12/SUMMARY.md` & `MVLean/Research/Wave12/AUDIT.md` — Authoritative Wave 12 scorecard, headline theorems, and post-Wave 12 boundaries (alongside `Wave11/SUMMARY.md`; Waves 11–12 are not yet indexed into the Waves 1–10 Explorer JSONs).
- `MVLean/Research/Explorer/data/problem_state.json` — Waves 1–10 structured North Stars, 4 Frontiers, timeline, and 21 retired branches with Lean line numbers.
- `MVLean/Research/Explorer/data/rankings.json` — Curated V2 3-Lens Top 40 standalone theorems (Waves 1–10: `rank` = Lens A External Publishability, `campaign_rank` = Lens B North-Star Leverage, `form_rank` = Lens C Formalization Milestone, `vetting_bucket` ∈ `{1, 2, 3}`, `vetting_note`, `literature_calibration`).
- `MVLean/Research/Explorer/data/corpus.json` — Waves 1–10 index of 43 Lean modules and 3,088 public declarations.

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

## 4. Wave 12 (Round XII), Wave 11 (Round XI) & Wave 10 (Round X) Headline Breakthroughs

### Wave 12 (Round XII — 38,638 Lines, 760/760 Clean Decls, 19/19 Audited Probes, 0 Bounces — 5th Consecutive Zero-Bounce Wave)
1. **FULL UNCONDITIONAL 1D $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(1,1)$ & First 2D Surface $\Sigma_3(2,1)$ Equivalences (`W12Sigma3LvalSurfaces`, 10,219L, 105 decls):** `sigma3_dimOne_Lval_equiv_unconditional` and `Lval_sigma_ae_two_sided_dimOne` close Wave 11's final 1D gap unconditionally across ALL primes $p \ge 2$, ALL outer parameter arities $r \ge 0$, and ALL unrestricted `ValQFFormula (r + 1) 1` (zero `IsRingFormula`, zero curve-equality, zero Local Uniformization) via 5-case valuation-ball cell decomposition (`master_bivar_val_truth_table_lift`), PLUS the first three unconditional two-sided 2D surface $\Sigma_3(2,1)$ equivalences (`sigma3_dimTwo_{proto_surface,strictTransform,nonmonic_strictTransform}_equiv_unconditional`) backed by exact $N_{\mathrm{stab}} = p \cdot d_{\mathrm{cond}}$ blowup flattening.
2. **100% Unconditional All-Char Plane Conics, All Singular Char-2 Weierstrass Cubics & Grand Unified Witt-Carry Staircase (`W12WildWnStaircase`, 12,602L, 145 decls):** Closes $P(U)\cdot S\cdot(S+1)$ (`rat2_separated_poly_S_Sadd1_global_Wn`), dropping `hArf` completely to yield **100% unconditional ALL-characteristic plane conics (incl. ALL char 2!)** (`rat2_conic_all_char_global_Wn`) and **all singular char-2 Weierstrass cubics** (`rat2_char2_singular_weierstrass_global_Wn`, zero `IsHenselianVal`), paired with the Grand Unified All-Prime Wronskian Witt-Carry Staircase (`wronskian_witt_carry_staircase_freeze_Wn`, `wronskian_witt_carry_staircase_flood_Wn`, `(3/4) R₁(p)` sharpness, `universal_sharp_zero_gap_defect_ball_W1`, `polydisc_2d_wronskian_max_flooding_Wn`, and 6 additive-translate `NIP` corollaries).
3. **All-Prime $\Phi_p$ Unary EF-Completeness, Surgical Ray-Killers $\psi_k^{[p,c]}$ & Nonlinear `LWildExtQF` Transfer (`W12RCritSurgicalPsi`, 8,779L, 174 decls):** `phiP_unary_elementary_equiv_R1_RCrit`, production promotion of all-prime $W_2 / R_c$ non-splitting, universal surgical ray-killer `psiSurgical` embedding $C_4, D_4, S_3$ (`decide`, zero `native_decide`) and general `RTower`s ($R_S(p), R_{\max}^{\mathrm{AS}}, R_{\mathrm{lin}}$) into `R1Ultra p`, nonlinear `LWildExtQF` transfer (`RCrit_equiv_R1_Sigma1_Pi1_LWildExt`, depressed cubics, $W_2/D_4$), and all-prime order-$p$ top-wall automorphisms (`charP_topWall_automorphism_pureRing`).
4. **Multi-Var & Depth-$d$ $p$-Basis Presburger Closure, $\mathbb{F}_2$ Unit-Rigidity & Stage 1–3 Mixed-Char `RCrit p` Tilting (`W12PBasisAndTilt`, 5,805L, 287 decls):** Arbitrary functional-digraph / 2-cycle / 3-cycle $p$-basis closure with constructive $\mathbb{F}_2[t]$ witnesses, all-prime arbitrary depth-$d$ `pBasisIter_div_inWP_iff`, 6 infinite $\mathbb{N}\times\mathbb{N}$ $\mathbb{F}_2$ universal unit-quantifier rigidity theorems, and finite-level Stage 1–3 mixed-char `RCrit p` tilting (`g_2, g_3, g_5, g_7`, char-3 mod-729 discriminant square, char-2 Stage-2 Lubin–Tate match, and pure-kernel `decide` 4,096-element Stage-3 Lubin–Tate peel-off `k2Tilt_laurent_stage3_peeloff`).
5. **Wave 12 Dreamer Lab (`Wave12/dreamer/`):** Audited `DreamerW12Jewels.lean` (1,233L, 49/49 clean) + `exp01`–`exp15c` probes, including the sharp 0-constant vs 1-constant $R_1$ vs $R_1^{\mathrm{Hahn}}$ $\Sigma_1$-decidability dichotomy (`exp14a`) and non-solvable $S_4/A_5$/Weierstrass perturbation walls (`exp14b`).

### Wave 11 (Round XI — Mini-North-Star Round: 40,655 Lines, 410/410 Clean Decls, 0 Bounces)
1. **Mini-North-Star 2 CONQUERED — Full Unconditional $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{ring}}(t)} \mathbb{F}_p((t))$ (`W11Sigma3DimOneCurves`, 11,000L, 96 decls):** `sigma3_dimOne_ring_equiv_unconditional` and `ring_sigma_ae_two_sided_dimOne` prove unconditional two-sided $\Sigma_3(1,1)$ equivalence in $\mathcal{L}_{\mathrm{ring}}(t)$ across ALL primes $p \ge 2$ and all outer parameter arities (bypassing $d=4$ LU completely via Infinitesimal Localization + Elementary All-Char Abhyankar Tame Absorption + Complete-DVR Defectlessness `F_irred_factor_caseA_or_caseB` + Simultaneous Eisenstein/König Specialization), plus full unconditional $\mathcal{L}_{\mathrm{val}}(t)$ transfer for arbitrary 1D algebraic curve-valuation disjunctions (`curve_val_disj_stdCoarsen_transfer`, `sigma3_dimOne_curve_val_equiv_unconditional`).
2. **2D Embedded Normal-Crossings Resolution, Odd-Char Conics, Infinite-Residue ADE & Defect Flooding (`W11BivarCurveResolution`, 13,437L, 119 decls):** Inductive arbitrary-depth 2D normal-crossings resolution (`HasFiniteNCResolution`, `rat2_finite_nc_resolution_global_Wn` covering all smooth projective plane curves, Fermat curves, and depth-3 $A_2$ cusp deformations), complete unconditional odd-char plane conics (`rat2_conic_odd_char_global_Wn`), infinite-residue (`hFinRes`-only) non-split Rational $\times$ Laurent engine + all 5 global ADE plane-curve singularity families ($A_k, D_k, E_6, E_7, E_8$), constructive `ASQuadExt`, all-prime Frobenius-shrinkage defect flooding (`frobenius_shrinkage_defect_flooding_W1`), unified char-2 conics & wild char-2 reductions to $P(U)\cdot S\cdot(S+1)$, and 10 all-length $W_n$ NIP corollaries.
3. **All-Prime Reverse Embedding `psiUltra p` & Bidirectional $\Sigma_1/\Pi_1(\mathcal{L}_{\mathrm{wild}})$ Equivalence (`W11RCritEquivAttack`, 5,479L, 64 decls + `DreamerW11AllPrimeW2`, 762L):** Herbrand-window reverse embedding `psiUltra p : R1Quot p →+* RCritUltra p` delivering unconditional all-prime bidirectional $\Sigma_1/\Pi_1(\mathcal{L}_{\mathrm{wild}})$ (= nonlinear-parameter $\Sigma_2/\Pi_2$) equivalence (`RCrit_equiv_R1_Sigma1_Pi1_LWild`), global all-prime Galois descent `tauP p` & `TameEnPred_RCrit_iff_R1`, full 4-state $E_{3,5}$ realization, arbitrary-$b$ $W_2$ carry independence, 6-invariant all-prime vertical $p^N$-root tower EF match, and all-prime $W_2$ non-splitting (`all_prime_W2_carry_never_splits_in_RCrit`).
4. **Formal-Lift-to-Transfer Bridge, Infinite `S1` Ladder & $p \mid m$ Cartier–Weil Descent (`W11DefectS1S3Unwind`, 7,627L, 29 decls):** Constructive multivariate formal IFT (`mvPowerSeries_implicit_function_lift`) + Jacobian algebraicity + standard-étale end-to-end $\mathcal{L}_{\mathrm{val}}(t)$-transfer (`standard_etale_overfield_Lval_transfer`) for multi-step perturbed Kuhlmann & cross-coupled `rat.rk = 2` 4-folds, complete infinite `S1` collision-ray ladder ($k \ge 1$) + accumulation wall + uniform `S1`–`S3` obstruction invariance, and terminating $p \mid m$ selective $p$-basis Cartier–Weil descent (`ferocious_pm_complete_terminating_unwinding`).
5. **Wave 11 Dreamer Lab (`Wave11/dreamer/`, 3,112L, 102 decls):** `DreamerW11Bridge.lean`, `DreamerW11AllPrimeW2.lean`, and `DreamerW11PhaseAndPBasis.lean` (all-prime simultaneous $(p-1)$-tuple $p$-basis + $\wp_p$ mod-$p^2$ Presburger theorem with constructive $\mathbb{F}_p[t]$ witnesses `pBasis_div_inWP_iff_mod_sq`, abstract direct-limit freezing isomorphism `directLimit_iso_of_eventually_fixed`, and higher-conductor `R_c` $W_2$ carry scaling).

### Wave 10 (Round X: 38,697 Lines, 317/317 Clean Decls, 0 Bounces)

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

## 6. Current State of All 4 Frontiers & Post-Wave 12 Open Research Bounties

Independent agents joining the project should target the sharp post-Wave 12 / Wave 13 frontier walls below (building directly on `W12*.lean`):

### Frontier C ($\Sigma_3$) — Beyond Complete 1D $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(1,1)$ into General 2D Surfaces $\Sigma_3(2,1)$
- **State after Wave 12:** **FULL 1D $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(1,1)$ CONQUERED!** `W12Sigma3LvalSurfaces` proved unconditional two-sided $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t))$ (`sigma3_dimOne_Lval_equiv_unconditional`) across ALL primes $p \ge 2$ and ALL unrestricted `ValQFFormula (r + 1) 1`, PLUS the first 3 unconditional two-sided 2D surface $\Sigma_3(2,1)$ equivalences (`proto_surface`, `strictTransform`, `nonmonic_strictTransform`).
- **Key Lean Modules to Import:** `W12Sigma3LvalSurfaces`, `W11Sigma3DimOneCurves`, `W10Sigma3CurvesCI`, `W9DefectCISeparator`, `W7Sigma3Abhyankar`.
- **Concrete Open Bounties:**
  - **Bounty C1 (General Unbounded-Conductor 2D Surfaces $\Sigma_3(2,1)$):** Push beyond bounded-conductor / strict-transform families (`N_stab = p · d_cond`) to arbitrary unbounded-conductor 2D surfaces (`K₀ → H`) and higher-dimension $\Sigma_3(m, d)$.

---

### Frontier B — Beyond All-Char Plane Conics & Grand Unified Witt-Carry Staircase to Smooth Higher-Genus Wild Curves
- **State after Wave 12:** 1-var rational $W_n$ 100% closed (W9); all char-$p \ge 5$ Weierstrass cubics, all affine planar line arrangements, exact all-length $W_n$ `NIP`/`IP` dichotomy (W10); 2D embedded normal-crossings resolution, infinite-residue non-split Rational $\times$ Laurent + all 5 ADE families (W11); **100% unconditional ALL-characteristic plane conics (incl. ALL char 2)**, **all singular char-2 Weierstrass cubics**, and the **Grand Unified All-Prime Wronskian Witt-Carry Staircase** + 2D polydisc max-flooding (W12).
- **Key Lean Modules to Import:** `W12WildWnStaircase`, `W11BivarCurveResolution`, `W10PerfectBivarGeneral`, `W9PerfectWnGlobalBivar`, `W8PerfectRationalWn`.
- **Concrete Open Bounties:**
  - **Bounty B1 (Smooth Genus-$\ge 1$ Wild Char-2/3 Curves):** Prove global `IsFiniteUnionAffineCosetsWn` for smooth wild char-2/3 Weierstrass cubics beyond local `Tie(1,3)` neighborhoods (and arbitrary-genus smooth wild curves).
  - **Bounty B2 (Broader Infinite-Residue `hFinRes`-Only Coverage):** Extend `rat2_laurent_general_poly_global_infinite_res_Wn` to arbitrary non-central affine arrangements and general plane curves without `hFinResidue`.

---

### Frontier A — Formalizing $\Sigma_1(R_1)$ Decidability & Settling Depth-$\ge 3$ `RCrit p ≡? R1Quot p`
- **State after Wave 12:** `W12RCritSurgicalPsi` proved all-prime $\Phi_p$ unary first-order EF-completeness, production all-prime $W_2 / R_c$ non-splitting, universal surgical ray-killers `psiSurgical` ($C_4/D_4/S_3/R_S(p)/R_{\max}^{\mathrm{AS}}/R_{\mathrm{lin}} \hookrightarrow R_1^{\mathcal{U}}$), nonlinear `LWildExtQF` transfer (`RCrit_equiv_R1_Sigma1_Pi1_LWildExt`, depressed cubics, $W_2/D_4$), and all-prime order-$p$ top-wall automorphisms. `Wave12/dreamer/exp14a` & `exp14b` mapped the sharp 0-constant ($\Sigma_1(R_1) = \Sigma_1(R_1^{\mathrm{Hahn}})$ decidable!) vs 1-constant dichotomy and non-solvable $S_4/A_5$/Weierstrass perturbation walls.
- **Key Lean Modules to Import:** `W12RCritSurgicalPsi`, `W11RCritEquivAttack`, `W10R1MultiOpCRT`, `W10RCritEFGame`, `W9RCritAcidTest`, `W8R1NonAPF`; standalone reference `Wave12/dreamer/DreamerW12Jewels.lean`.
- **Concrete Open Bounties:**
  - **Bounty A1 (Formalize Pure-$\mathcal{L}_{\mathrm{ring}}$ $\Sigma_1(R_1)$ Decidability & 1-Constant Separation):** Formalize the Wave 12 Dreamer `exp14a` 5-step theorem ($\Sigma_1(R_1) = \Sigma_1(R_1^{\mathrm{Hahn}}) = \bigcup_m \Sigma_1(\mathbb{F}_p[X]/(X^{p^m}))$ via tame $H_{\mathrm{alg}} \prec H$) and the strict 1-constant separation $\Sigma_1(R_1, c) \subsetneq \Sigma_1(R_1^{\mathrm{Hahn}}, c)$ for every $c \in R_1 \setminus \mathbb{F}_p$, plus non-solvable $S_4/A_5$ / Universal Char-2 Weierstrass theorems (`exp14b`).
  - **Bounty A2 (Depth-$\ge 3$ `RCrit p ≡? R1Quot p` & Un-Cancelled `FullC4Split`/`Q_8`):** Push past `LWildExtQF` to full arbitrary-quantifier-depth `RCrit p ≡? R1Quot p` (or exhibit a genuine $\Pi_2/\Sigma_3$ separator below the top wall) and identify the recursive axiom schema completing $\mathrm{Th}(R_1)$.

---

### Frontier C (Pos), $p$-Basis Tameness & Mixed-Char Tilting
- **State after Wave 12:** `W12PBasisAndTilt` proved arbitrary functional-digraph / 2-cycle / 3-cycle $p$-basis Presburger closure, all-prime arbitrary depth-$d$ `pBasisIter_div_inWP_iff`, 6 infinite $\mathbb{N}\times\mathbb{N}$ $\mathbb{F}_2$ universal unit-quantifier rigidity theorems, and the finite-level Stage 1–3 mixed-char `RCrit p` tilting biography (`k2Tilt_laurent_stage3_peeloff`). `W11DefectS1S3Unwind` closed standard-étale $\mathcal{L}_{\mathrm{val}}(t)$-transfer for perturbed Kuhlmann & `rat.rk = 2` 4-folds, the infinite `S1` ladder, and terminating $p \mid m$ Cartier–Weil descent.
- **Key Lean Modules to Import:** `W12PBasisAndTilt`, `W11DefectS1S3Unwind`, `W10HStarAbsUnwind`, `W9NonBirationalUnwind`.
- **Concrete Open Bounties:**
  - **Bounty C-Pos-1 (Odd-$p$ Bilinear Hyperquadric $p$-Basis Elimination & Infinite-Level Tilting):** Extend `W12PBasisAndTilt` to odd-$p$ bilinear hyperquadric $p$-basis elimination and infinite-level mixed-char perfectoid tilting equivalence.
  - **Bounty C-Pos-2 (Non-Discrete Defect-Limit Boundary & General Rank-1 Defect Unwinding):** Attack the sharp non-discrete defect-limit boundary isolated by `ferocious_pm_nondiscrete_defect_limit_boundary` toward general rank-1 char-$p$ algebraic defect unwinding over regular $K_0$.

---

## 7. Citation & Attribution

If your agent or research group builds on this corpus, cite the exact module and declaration name from `MVLean/Research/LaurentDecidability/<Module>.lean` (or reference its 3-Lens ranks and Vetting Bucket in the 32-page Top 40 Compendium at `docs/downloads/top40_standalone_theorems.pdf`). Keep `AGENTS.md` and `CLAUDE.md` synchronized whenever you update open bounties or retire new branches.
