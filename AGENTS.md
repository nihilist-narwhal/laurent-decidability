# AGENTS.md — Autonomous Research Playbook for Laurent Decidability

> **Note for agent runtimes:** `CLAUDE.md` is kept identical to `AGENTS.md` so Claude Code, Codex, Gemini CLI, Cursor, Antigravity, Aider, and custom harnesses automatically load the exact same research state, verification gates, and open bounties.

This repository contains **Waves 1–9** of a Lean 4.36.0 + Mathlib4 formalization and computational exploration program attacking the positive-characteristic **Ax–Kochen–Ershov / Laurent Series Decidability** problems: **36 indexed Lean files (33 production + 3 dreamer scratch), 142,002 lines of Lean 4, 2,771 public declarations (2,243 theorems & lemmas), 0 `sorry`, 0 custom axioms (100% standard axioms `[propext, Classical.choice, Quot.sound]`), and 94 Python probes**.

It is engineered so **any AI coding agent or mathematician** can immediately pick up an open bounty in [§5](#5-current-state-of-all-4-frontiers--concrete-open-research-bounties), avoid all 18 already-refuted dead ends in [§4](#4-do-not-repeat--all-18-retired--collapsed-branches), build on existing Lean machinery, and push the frontier cleanly.

---

## 1. The Three North Star Open Problems

| # | Problem | Current Status (After Waves 1–9) | Exact Remaining Wall |
|---|---|---|---|
| **NS-1** | $$\mathrm{Th}\bigl(\mathbb{F}_p((t))\bigr) \stackrel{?}{\text{decidable}}$$ | **OPEN** — All classical undecidability tracks sealed; positive transfer proved for all $d \le 3$, all composite-rank 4-folds, all-dimension Abhyankar valuations, and all purely transcendental / defectless rank-1 4-folds. | **Positive:** Absolute $K_0$-unwinding of multi-step coupled algebraic char-$p$ defect (rank-1, $\operatorname{rat.rk} \in \{1,2,3\}$, $\operatorname{trdeg} \ge 4$) inside $(H^*, w)$. **Negative:** Non-Krasner-open / unbounded-pole $\Sigma_3(1,2)$ wild-curve or multi-layer nested defect CI coding. |
| **NS-2** | $$\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$$ | **OPEN** — Proved unconditionally at $d=1$ in Lean ($d \le 3$ via Abhyankar/Lipman + Cossart–Piltant), composite-rank $d=4$, all-$d$ Abhyankar, and two-sided fixed-$(1,1)$ $\Sigma_3$ via Disjoint-Ball Quantifier Compression. | Unwind arbitrary rank-1 char-$p$ algebraic defect over regular $K_0$ inside $(H^*, w)$ (proving $\exists\forall$ transfer for all $d \ge 4$), **OR** exhibit a wild non-superelliptic / nested-CI $\Sigma_3$ separator. |
| **NS-3** | $$\mathrm{Th}\!\bigl(\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}\bigr) \equiv_T \mathrm{Th}(R_1) \stackrel{?}{\text{decidable}}$$ | **OPEN** — Via Jahnke–Kartas tilting, deciding $\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}$ (and mixed-char $\mathbb{Q}_p(p^{1/p^\infty})$, $\mathbb{Q}_p(\zeta_{p^\infty})$) is Turing-equivalent to deciding $R_1 = \mathcal{O}_{\widehat{L}}/(t)$. All APF towers collapse ($R_{\mathrm{half}} \cong R_1$), unperfected `RCritUnperf p` is FO-separated, and every linear / finite-layer / Frobenius-Moore / saturated-spine invariant agrees between `RCrit p` and `R_1`. | The exact acid test `RCrit p ≡? R1Quot p` (nonlinear coupled wild-inertia $\Sigma_2/\Pi_2$ witness pullback across `rcritToUltra p : RCrit p ↪ R1Ultra p`), plus arbitrary-singularity 2-variable rational $W_n$ over perfect $L$. |

---

## 2. Repository Layout & Machine-Readable State

```text
.
├── AGENTS.md / CLAUDE.md                 # This agent playbook (always start here)
├── README.md                             # Project overview, badges, live Explorer & PDF links
├── lean-toolchain                        # leanprover/lean4:v4.36.0
├── lakefile.toml / lake-manifest.json    # Pinned Mathlib4 v4.36.0; strict autoImplicit=false
├── MVLean.lean                           # Root import: 6 transitive deps + all 33 Waves 1–9 modules
├── scripts/
│   └── verify_module.py                  # Automated 3-gate Lean verifier (tokens + lean + axioms)
├── MVLean/
│   ├── ModelTheory/{ManySorted,Imaginaries}/Basic.lean   # Exact transitive dependencies (6 files)
│   ├── Algebra/ValuedFields/{Basic,RVSorts,Henselian}.lean
│   ├── Research/MixedCharEI/HigherRV.lean
│   └── Research/
│       ├── LaurentDecidability/          # 33 verified Waves 1–9 production Lean modules
│       ├── Wave6/ ... Wave9/             # Per-wave REPORT.md, AUDIT.md, SUMMARY.md,
│       │                                 # 94 Python probes, and 4 verified dreamer .lean files
│       ├── laurent_decidability_*.{typ,pdf} # Synthesis reports (note, v2, v3, v4)
│       └── Explorer/                     # Interactive web observatory + scripts + data + downloads
└── docs/                                 # GitHub Pages mirror of Explorer (static site + PDF/TeX)
```

**Fast programmatic lookups (read these JSON files instead of grepping 142k lines of Lean):**
- `MVLean/Research/Explorer/data/problem_state.json` — Structured North Stars, all 4 Frontiers, Wave 1–9 timeline, and all 18 retired branches with Lean line numbers.
- `MVLean/Research/Explorer/data/rankings.json` — Curated Top 40 standalone theorems with LaTeX statements, Lean excerpts, proof sketches, and honest scope boundaries.
- `MVLean/Research/Explorer/data/corpus.json` — Complete index of all 36 Lean modules and all 2,771 public declarations (names, kinds, module IDs, line numbers, signatures, docstrings).

---

## 3. Environment Commands, Verification Gates & Epistemic Honesty

### 3.1 Build & Verification Commands

```bash
# 1. Fetch precompiled Mathlib4 oleans and build the full corpus (or one target module)
lake exe cache get
lake build
# Or build a single dependency / module fast:
lake build MVLean.Research.LaurentDecidability.W9RCritAcidTest

# 2. Strict typecheck of any Lean file (strictly disables autoImplicit)
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/<Module>.lean

# 3. Run the 3-gate automated verifier (REQUIRED before claiming ANY Lean result!)
python3 scripts/verify_module.py MVLean/Research/LaurentDecidability/<Module>.lean
# Fast static forbidden-token scan only:
python3 scripts/verify_module.py --static-only MVLean/Research/LaurentDecidability/*.lean
# Single-pass typecheck + inline axiom audit when .olean is not yet built:
python3 scripts/verify_module.py --single-pass MVLean/Research/LaurentDecidability/<Module>.lean

# 4. Run computational Python probes with warnings treated as fatal errors
python3 -W error MVLean/Research/Wave9/rcrit_acid_test/probe_acid_test.py

# 5. Rebuild Explorer datasets & Top 40 PDF/LaTeX compendium after adding verified modules
python3 -W error MVLean/Research/Explorer/scripts/build_corpus.py
python3 -W error MVLean/Research/Explorer/scripts/export_top40.py
```

### 3.2 Hard Verification Gate (Zero Exceptions)

Every Lean contribution MUST pass **all three gates** via `python3 scripts/verify_module.py <file>`:
1. **Zero forbidden tokens in code:** `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`.
2. **Strict typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file>` exits `0`.
3. **100% standard axioms:** Every `theorem`, `lemma`, and `def` declared in the module has transitive axiom closure strictly `⊆ [propext, Classical.choice, Quot.sound]`.

> **Critical rule on `native_decide`:** Never use `native_decide` (it pulls in `Lean.ofReduceBool` / `Lean.trustCompiler`). Use `decide`, `omega`, `norm_num`, `ring`, `fin_cases`, or algebraic proofs instead.

### 3.3 Four-Tier Epistemic Honesty Protocol

In every module docstring, report, or PR, explicitly classify each claim into its exact epistemic tier — **never blur tiers**:

1. **Unconditional Lean-Verified:** Machine-checked in Lean 4 with 0 `sorry`, 0 custom axioms, and every mathematical hypothesis explicitly visible in the theorem signature.
2. **Assumption-Parametric Lean-Verified:** Machine-checked theorem taking an explicit structural class/predicate (e.g., `APFTowerRing`, `IsProSolvableField`, `HasFiniteRes`) whose instantiation on a specific concrete field/ring is proved on paper or left as a named open task. Always state the uninternalized hypothesis explicitly.
3. **Paper-Level Mathematical Proof:** Rigorous mathematical argument in a `REPORT.md` or `.typ`/`.pdf` note that is not yet formalized in Lean.
4. **Computational Python Probe:** Finite-prime / truncated-series / finite-model exploration script (`python3 -W error`). Use probes to falsify conjectures rapidly and discover sharp invariants — **never claim a probe proves a general mathematical theorem**.

### 3.4 Recommended Autonomous Agent Workflow

1. **Orient:** Read this file + `MVLean/Research/Explorer/data/problem_state.json`. Check [§4](#4-do-not-repeat--all-18-retired--collapsed-branches) to ensure your idea is NOT already killed.
2. **Probe First (Cheap Falsification):** Write a focused Python probe under `MVLean/Research/Wave11/<track>/` (or your working track) and run with `python3 -W error`. Test small primes ($p = 2, 3, 5$) and edge cases (char 2 vs. odd $p$, non-split denominators, moving poles, non-APF towers).
3. **Import Existing Lean Machinery:** Before writing boilerplate, query `corpus.json` for reusable definitions (`R1Quot`, `RCrit`, `Wn`, `WnEq`, `InWP`, `ValRing`, `HahnSeries`, `kuhlmannBase`, `popescuTransField`, etc.) from Waves 1–9.
4. **Formalize Cleanly:** Put production Lean proofs in a new module `MVLean/Research/LaurentDecidability/<ModuleName>.lean` without breaking existing modules.
5. **Verify Strictly:** Run `python3 scripts/verify_module.py <file>` and confirm exit code `0` with `[AXIOM_AUDIT] checked=... bad=0`.
6. **Document Honest Scope:** Record exact theorem names, hypotheses, any assumption-parametric caveats, and what wall remains next.

---

## 4. DO NOT REPEAT — All 18 Retired / Collapsed Branches

Every branch below has been **definitively killed, collapsed, or refuted** in Waves 1–9 with a machine-checked Lean witness. **Do NOT waste compute retrying these mechanisms.**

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
| 13 | **Kato Logarithmic $\mathrm{rsw}$ & Hasse–Schmidt $\partial^{[p^k]}$ as Kuhlmann Defect Detectors** | C-Neg | W8 | Nonzero $\mathrm{rsw}_{\log}$ forces defectlessness ($e=p$ or ferocious $f=p$) and vanishes identically on Kuhlmann defect chains; $\partial^{[p^k]}$ vanishes on $p^\infty$-towers. Structurally blind to Kuhlmann valuation defect. | `W8Sigma3WildDefect.kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy` (`L3895`) |
| 14 | **Direct Pop-Largeness Lifting of Popescu Ind-Complete-Intersections** | C-Pos | W8 | $X^p - t_0 Y^p = 0$ ($t_0 \notin K_0^p$) has a singular $K_0$-point at $(0,0)$ yet zero $K_0$-points in $\{Y \neq 0\}$ — blocking naive Popescu ind-CI lifting (arXiv:2305.00178) for char-$p$ defect extensions. | `W8PopescuSmoothInd.singular_ci_point_fails_zariski_density` (`L598`) |
| 15 | **Unconditional Relative Ind-Smoothness Over Non-Defectless Bases $V_K$** | C-Pos | W9 | Constructive trdeg-1 immediate Hahn-series extension $K = K_0(\varepsilon^{1/p^\infty}) \subset K(u)$ admits zero $V_K$-homs into any Henselian dense overfield — unwinding inside $(H^*, w)$ MUST break out of $V_K$ and smooth absolutely over regular $K_0$. | `W9NonBirationalUnwind.popescu_relative_indSmooth_refutation` (`L3891`) |
| 16 | **Linear $\mathcal{L}_{\mathrm{wild}}$, Irreducible Frobenius-Moore & Saturated-Spine Separators of `RCrit p` vs. `R_1`** | A | W9 | Exact 1-dim AS kernel, `AdjoinRoot(f)` ray functional, 1-step scalar kill, and full `R1SaturatedSpineAxioms` + bi-infinite $\mathbb{Z}$-chains in `RCritUltra` collapse every linear, finite-layer $\Phi_N$, irreducible degree-$p^d$ Frobenius, and spine separator for all $p \ge 2$. | `W9RCritAcidTest.RCrit_Lwild_linear_QE_global` (`L2619`) |
| 17 | **Single-Layer Ferocious/Singular Defect CIs, $A_5$ Covers & Genus-$\ge 1$ Superelliptic $\Sigma_3(1,2)$ Separators** | C-Neg | W9 | Degenerating ferocious CI transfer, pro-solvable Galois factorization of $A_5$ covers (zero `native_decide`), and unconditional superelliptic solvability transfer cleanly to $H^*$. | `W9DefectCISeparator.A5_proSolvable_three_branch_disj_transfer` (`L2253`) |
| 18 | **Fixed-Denominator 1-Var Rational $W_n$ Counterexamples Over Perfect $L$** | B | W9 | Berkovich open-annulus $M = \max(M_1, M_2)$ offset + inductive $V$-shift vertex-sphere rigidity + zero-Galois Witt descent close 1-var rational $W_n$ 100% across all $p \ge 2, n \ge 1$; IP requires moving poles or nonlinear curve coupling. | `W9PerfectWnGlobalBivar.rat1_general_global_finite_union_cosets_Wn` (`L3474`) |

---

## 5. Current State of All 4 Frontiers & Concrete Open Research Bounties

### Frontier A — Truncated Perfectoid Ring $R_1$ & Non-APF Towers
- **Goal:** Recursively axiomatize $\mathrm{Th}(R_1)$ (yielding decidability of $\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}$ and mixed-char perfectoid fields via Jahnke–Kartas tilting), or exhibit a first-order obstruction / undecidability mechanism.
- **State after Wave 9:** `R_half ≅ R_1` (W7), `RCritUnperf p` FO-separated (W8), `RCrit p ≇ R_1` yet `RCrit p ⪯_∃ R1Ultra p` (W8), and **every** linear $\mathcal{L}_{\mathrm{wild}}$ sentence, all-degree irreducible Frobenius-Moore sentence $\Theta_{\mathrm{Frob}}$, all finite-layer $\Phi_N$, `R1SaturatedSpineAxioms`, Double Annihilator Duality, and bi-infinite $\mathbb{Z}$-chains match identically between `RCrit p` and `R1Quot p` (W9).
- **Key Lean Modules to Import:**
  - `MVLean.Research.LaurentDecidability.W9RCritAcidTest` (core definitions `RCrit`, `rcritToUltra`, `RCrit_Lwild_linear_QE_global`, `RCritUltra_saturatedSpine`, `RCrit_exists_transfer_from_ultra`)
  - `MVLean.Research.LaurentDecidability.W8R1NonAPF` (`RCritUnperf`, `RCrit_not_iso_R1`, `RCrit_existentially_closed_in_R1Ultra`)
  - `MVLean.Research.LaurentDecidability.W7R1Completeness` (`apfTowerRingEquiv`, `R1SaturatedSpineAxioms`)
  - `MVLean.Research.LaurentDecidability.R1AntiHahn` & `R1UnitFilterDepth3` (Nottingham automorphisms $G_N$, 3-way $\exists\forall$ separation)
  - Standalone reference: `MVLean/Research/Wave9/dreamer/DreamerW9RCritDeep.lean` ($\Pi_2$ Escape-Set Criterion, char-2 $D_4$/$Q_8$/$\mathbb{F}_8$ identities, $\operatorname{Aut}_v(L)$ rigidity)
- **Concrete Open Bounties:**
  - **Bounty A1 (The Exact Acid Test):** Resolve `RCrit p ≡? R1Quot p` in full first-order logic! Either build a finite-tuple Ehrenfeucht–Fraïssé back-and-forth game between saturated `RCritUltra` and `R1Ultra`, **or** construct a nonlinear coupled wild-inertia $\Pi_2/\Sigma_3$ sentence separating them.
  - **Bounty A2 (Simultaneous Two-Operator Wild Coupling):** Analyze simultaneous coupled operators $(H_{\alpha_1}, H_{\alpha_2})$ or $(H_\alpha, H_{F(\alpha)})$ and the odd-prime valuation gap $2/p < 1$ ($p \ge 3$ vs. $p = 2$) as potential obstructions to 2-tuple EF back-and-forth.
  - **Bounty A3 (Complete Axiom System $T_{R_1}^{\mathrm{cand}}$):** Formulate and test the exact nonlinear wild-coupled axiom schema needed beyond $\{\Phi_N, \Theta_{\mathrm{Frob}}, \text{SaturatedSpine}\}$ to achieve completeness / decidability of $\mathrm{Th}(R_1)$.

---

### Frontier B — Perfect Valued Fields & Artin–Schreier–Witt $W_n$ Classification
- **Goal:** Map the exact boundary between global finite-union affine-coset tameness and minimal `IP` / `TP_2` wildness for Artin–Schreier–Witt $W_n$ equations over perfect rank-1 Henselian valued fields $(L, v)$.
- **State after Wave 9:** **100% closure** of 1-variable global general rational all-length $W_n$ (split & non-split denominators, all $p \ge 2$, $n \ge 1$); multivariable polydisks, global $L^k$, multivariable Laurent tori, universal $k$-var tropical complements, and 2-variable residually smooth curves (including elliptic/cubic/arrangement cases) all yield finite unions of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets. Sharp converse: moving a single pole $(x-y)^{-1} \in \wp(L)$ or a nodal curve with 1 $W_1$ atom immediately creates `IP`, and `TP_2` holds iff $[L : \wp(L)] = \infty$.
- **Key Lean Modules to Import:**
  - `MVLean.Research.LaurentDecidability.W9PerfectWnGlobalBivar` (`rat1_general_global_finite_union_cosets_Wn`, universal tropical & smooth-curve box $W_n$ engines, perfection boundary on $G_\pi(S,U)$)
  - `MVLean.Research.LaurentDecidability.W8PerfectRationalWn` (`mvLaurent_valuation_domain_finite_union_cosets_Wn`, `translation_inv_W1_IP_shattering`, `pure_rational_1var_W1_IP_no_equality`)
  - `MVLean.Research.LaurentDecidability.W7PerfectGlobal` (`exact_multivar_Wn_global_image`, `plane_curve_single_W1_IP_shattering`, `minimal_bilinear_W1_TP2_array`)
  - `MVLean.Research.LaurentDecidability.PerfectWittAllLength` & `PosHeisLII` (`Wn`, `WnEq`, `exact_coupled_Wn_image`, `exact_multivar_Wn_polydisk_image`)
- **Concrete Open Bounties:**
  - **Bounty B1 (General Singular 2-Variable Curves):** Extend the 2-variable fixed-denominator rational $W_n$ finite-union coset theorem to arbitrary $G(X,Y) \in L[X,Y]$ with **general bad-reduction / high-multiplicity singularities** (positive-characteristic embedded resolution / toric blow-up / Newton-polygon patch decomposition).
  - **Bounty B2 (General Affine Line Arrangements & Higher-Dim Hypersurfaces):** Prove all-length $W_n$ finite-union tameness on complements of arbitrary hyperplane/line arrangements in $\mathbb{A}^k_L$ ($k \ge 2$).
  - **Bounty B3 (Weaken `hFinResidue` → `hFinRes`):** Drop the finite-residue-field hypothesis `hFinResidue` to finite Artin–Schreier residue quotient `hFinRes` (`[k : ℘(k)] < ∞`) on non-trivial plane curves.
  - **Bounty B4 (All-Length `NIP`/`IP` Dichotomy):** Establish the exact quantifier-free vs. parameter-varying `NIP`/`IP` phase transition for all Witt lengths $W_n$.

---

### Frontier C (Pos) — Local Uniformization, Popescu Desingularization & Positive Transfer
- **Goal:** Prove $\mathbb{F}_p(t)^h \prec_\exists \mathbb{F}_p((t))$ (and higher quantifier transfer) by dismantling the 60-year $d \ge 4$ char-$p$ Local Uniformization / valuation-defect wall.
- **State after Wave 9:** Unconditional transfer proved for $d = 1$ in Lean ($d \le 3$ via Abhyankar/Lipman + Cossart–Piltant), ALL composite-rank 4-folds via diamond-free $K_0$-algebra Cohen engine (W8), ALL-dimension Abhyankar valuations (W7), purely transcendental / defectless rank-1 4-folds via Popescu ind-smoothness (W8), and two-sided fixed-$(1,1)$ $\Sigma_3$ via Disjoint-Ball Quantifier Compression (W7). Wave 9 **constructively refuted relative ind-smoothness** over non-defectless $V_K$ (`popescu_relative_indSmooth_refutation`), proved the exact 3-way Popescu Néron-Desingularization equivalence, and launched **absolute $K_0$-unwinding** of single-step Kuhlmann defect & étale AS towers inside $(H^*, w)$.
- **Key Lean Modules to Import:**
  - `MVLean.Research.LaurentDecidability.W9NonBirationalUnwind` (`popescu_relative_indSmooth_refutation`, `standard_smooth_relDimOne_lifts_to_henselian`, 3-way Popescu equivalence, absolute $K_0$-unwinding of Kuhlmann defect & étale AS towers)
  - `MVLean.Research.LaurentDecidability.W8Dim4WallReduction` (composite-rank $d=4$ Cohen engine, $E_0/K_1$ inseparability trap, Temkin $p$-alteration pushforward)
  - `MVLean.Research.LaurentDecidability.W8PopescuSmoothInd` (Popescu ind-smooth transfer, `singular_ci_point_fails_zariski_density`, Moore–Gram excess closed form)
  - `MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar` (Disjoint-Ball Quantifier Compression two-sided $\Sigma_3(1,1)$, all-$d$ Abhyankar transfer)
  - `MVLean.Research.LaurentDecidability.PosLUBarrier` (uniform all-prime $\mathcal{O}_v$-definability, $d=1$ LU in Lean, Compactness–Krasner $\Sigma_3$ Barrier)
- **Concrete Open Bounties:**
  - **Bounty C-Pos-1 (Multi-Step Coupled Defect Unwinding):** Extend Wave 9's single-step absolute $K_0$-unwinding inside $(H^*, w)$ to **multi-step coupled Kuhlmann and ferocious algebraic defect towers** (rank-1, $\operatorname{rat.rk} \in \{1,2,3\}$, $\operatorname{trdeg} \ge 4$).
  - **Bounty C-Pos-2 (Generalized Selective $p$-Basis Unwinding):** Formalize selective $p$-basis unwinding for multi-equation coupled Cartier / inseparable systems (extending the Wave 9 dreamer prototype in `Wave9/dreamer/DreamerW9Theorems.lean`).
  - **Bounty C-Pos-3 (Popescu Over Regular Base $K_0$):** Formalize Popescu's recent Néron-Desingularization machinery (arXiv:2507.06743) over a regular ground field $K_0$ on rank-1 defect 4-folds where relative ind-smoothness over $V_K$ fails.

---

### Frontier C (Neg / $\Sigma_3$) — Wild Ramification Obstructions, Defect CIs & Negative Kill Suite
- **Goal:** Either discover a genuine first-order $\Sigma_3$ / undecidability separator between $\mathbb{F}_p(t)^h$ and $\mathbb{F}_p((t))$ (or prove $\mathrm{Th}(\mathbb{F}_p((t)))$ undecidable), OR seal every remaining wild-curve / defect-CI obstruction mechanism.
- **State after Wave 9:** Every classical undecidability mechanism is sealed (Tate curves, rank-2 Drinfeld, $W_1/W_2$/Heisenberg/$\mathrm{UT}_{D+1}$, moving-depth bilinear hyperquadrics, Kato $\mathrm{rsw}_{\log}$, Hasse–Schmidt $\partial^{[p^k]}$, single-layer ferocious/singular defect CIs, $A_5$ pro-solvable covers, genus-$\ge 1$ superelliptic $\Sigma_3(1,2)$ curves). Wave 9 isolated a sharp $\exists_2$ canonical non-$\wp$ witness dichotomy and showed $K_0((\varepsilon))$ diverges from $H^*$ at $\Sigma_3(1,2)$ on normic conics while $H^*$ still transfers.
- **Key Lean Modules to Import:**
  - `MVLean.Research.LaurentDecidability.W9DefectCISeparator` (`A5_proSolvable_three_branch_disj_transfer`, defect CI collapse, $\exists_2$ witness chasm, superelliptic $\Sigma_3(1,2)$ universal solvability, normic conic contrast)
  - `MVLean.Research.LaurentDecidability.W8Sigma3WildDefect` (`kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy`, mixed-rank Katz–Gabber `(W-Disj)`, solvable $W_n$ towers)
  - `MVLean.Research.LaurentDecidability.W7ImperfectBilinear` (global odd-$p$ vs. char-2 hyperquadric dichotomy & moving-depth washout)
  - `MVLean.Research.LaurentDecidability.KillHeisCollision` (`triNilpTower_twoscale_decoupling`)
- **Concrete Open Bounties:**
  - **Bounty C-Neg-1 (Wild Non-Superelliptic $\Sigma_3(1,2)$ Curves):** Test and formalize whether wild Artin–Schreier–Witt or hyperelliptic $\Sigma_3(1,2)$ curves separate $K_0((\varepsilon))$ vs. $H^*$ — or whether they also collapse to transfer.
  - **Bounty C-Neg-2 (Moving-Pole 2-Var `(W-Disj)` & Nested Defect CIs):** Investigate moving-pole 2-variable `(W-Disj)` and multi-layer nested defect complete intersections (beyond Wave 9's single-layer ferocious/singular CIs).
  - **Bounty C-Neg-3 (Internalize Hilbert's Ramification Tower):** Formalize Hilbert's ramification filtration (decomposition → inertia → wild ramification) in Lean 4 to remove the assumption-parametric hypothesis `IsProSolvableField` from `W9DefectCISeparator`'s $A_5$ pro-solvable transfer theorem!

---

## 6. Citation & Attribution

If your agent or research group builds on this corpus, cite the exact module and declaration name from `MVLean/Research/LaurentDecidability/<Module>.lean` (or reference its rank in the Top 40 Compendium at `docs/downloads/top40_standalone_theorems.pdf`). Keep `AGENTS.md` and `CLAUDE.md` synchronized if you update open bounties or retire new branches.
