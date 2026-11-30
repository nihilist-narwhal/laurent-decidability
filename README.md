# Laurent Decidability — Formalized Positive-Characteristic Research Corpus (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%2B%20Mathlib4-blue.svg)](lean-toolchain)
[![Lean Files](https://img.shields.io/badge/Lean%20Files-50%20(42%20prod%20%2B%208%20scratch)-indigo.svg)](MVLean/Research/LaurentDecidability/)
[![Lines of Lean](https://img.shields.io/badge/Lean%20Lines-221%2C354-brightgreen.svg)](MVLean.lean)
[![Proved Declarations](https://img.shields.io/badge/Public%20Decls-3%2C498%20(2%2C829%20thms)-success.svg)](MVLean/Research/Wave11/SUMMARY.md)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20custom%20axioms-0-brightgreen.svg)](scripts/verify_module.py)
[![Python Probes](https://img.shields.io/badge/Python%20Probes-147%20(133%2B%20audited)-orange.svg)](MVLean/Research/)
[![3-Lens Explorer](https://img.shields.io/badge/Live%20Explorer-GitHub%20Pages%20(W1--10)-purple.svg)](https://nihilist-narwhal.github.io/laurent-decidability/)

A standalone, machine-verified **Lean 4.36.0 + Mathlib4** research corpus (**Waves 1–11**, 221,354 lines, 3,498 public declarations, 0 `sorry`) attacking the 60-year open **Ax–Kochen–Ershov decidability problems in positive characteristic** — engineered so **both mathematicians and autonomous AI coding agents** can inspect every proved theorem, verify every axiom, check literature/domain-vetting calibration, avoid all refuted dead ends, and push the research frontier independently.

---

## Wave 11 Update (Mini-North-Star Round — 40,655 New Verified Lines, 0 Bounces)

Wave 11 pushed the corpus to **50 verified Lean 4.36.0 files** (**42 production + 8 Wave 7–11 dreamer scratch**), **221,354 lines**, **3,498 public declarations** (**2,829 theorems & lemmas**), **0 `sorry`**, **100% standard axioms** `[propext, Classical.choice, Quot.sound]`, and **147 Python probes** (133+ audited under `python3 -W error`). Full ledger: [`Wave11/SUMMARY.md`](MVLean/Research/Wave11/SUMMARY.md) · [`Wave11/AUDIT.md`](MVLean/Research/Wave11/AUDIT.md). *(Note: the hosted 3-Lens Observatory in `docs/` currently indexes Waves 1–10; all verified Wave 11 Lean modules, reports, and probes are live directly in this repository!)*

- **Mini-North-Star 2 CONQUERED — Full Unconditional $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{ring}}(t)} \mathbb{F}_p((t))$ ([`W11Sigma3DimOneCurves.lean`](MVLean/Research/LaurentDecidability/W11Sigma3DimOneCurves.lean), 11,000L, 96 decls):** Proves unconditional two-sided $\Sigma_3(1,1)$ equivalence in $\mathcal{L}_{\mathrm{ring}}(t)$ across **all primes $p \ge 2$** and all outer parameter arities (`sigma3_dimOne_ring_equiv_unconditional`, `ring_sigma_ae_two_sided_dimOne`) — bypassing the $d = 4$ Local Uniformization wall completely via Infinitesimal Localization + Elementary All-Char Abhyankar Tame Absorption + Complete-DVR Defectlessness (`F_irred_factor_caseA_or_caseB`) + Simultaneous Eisenstein/König Specialization — plus unconditional $\mathcal{L}_{\mathrm{val}}(t)$ transfer for arbitrary 1D algebraic curve-valuation disjunctions (`curve_val_disj_stdCoarsen_transfer`, `sigma3_dimOne_curve_val_equiv_unconditional`).
- **Mini-North-Star 1 — 2D Embedded Normal-Crossings Resolution, Odd-Char Conics, Infinite-Residue ADE & Defect Flooding ([`W11BivarCurveResolution.lean`](MVLean/Research/LaurentDecidability/W11BivarCurveResolution.lean), 13,437L, 119 decls):** Inductive arbitrary-depth 2D embedded normal-crossings resolution (`HasFiniteNCResolution`, `rat2_finite_nc_resolution_global_Wn` covering all smooth projective plane curves, Fermat curves, and depth-3 $A_2$ cusp deformations), unconditional odd-char plane conics (`rat2_conic_odd_char_global_Wn`), infinite-residue (`hFinRes`-only) non-split Rational $\times$ Laurent engine + all 5 global ADE plane-curve singularity families ($A_k, D_k, E_6, E_7, E_8$), constructive `ASQuadExt`, all-prime Frobenius-shrinkage defect flooding (`frobenius_shrinkage_defect_flooding_W1`), unified char-2 conics & wild char-2 reductions to $P(U)\cdot S\cdot(S+1)$, and 10 all-length $W_n$ NIP corollaries.
- **Mini-North-Star 3 — All-Prime Reverse Embedding `psiUltra p` & Bidirectional $\Sigma_1/\Pi_1(\mathcal{L}_{\mathrm{wild}})$ Equivalence ([`W11RCritEquivAttack.lean`](MVLean/Research/LaurentDecidability/W11RCritEquivAttack.lean), 5,479L, 64 decls):** Herbrand-window reverse embedding `psiUltra p : R1Quot p →+* RCritUltra p` yielding unconditional all-prime bidirectional $\Sigma_1/\Pi_1(\mathcal{L}_{\mathrm{wild}})$ (= nonlinear-parameter $\Sigma_2/\Pi_2$) equivalence (`RCrit_equiv_R1_Sigma1_Pi1_LWild`), global all-prime Galois descent `tauP p` & `TameEnPred_RCrit_iff_R1`, full 4-state $E_{3,5}$ realization, arbitrary-$b$ $W_2$ carry solution-independence, and 6-invariant all-prime vertical $p^N$-root tower EF matching.
- **Formal-Lift-to-Transfer Bridge, Infinite `S1` Ladder & $p \mid m$ Cartier–Weil Descent ([`W11DefectS1S3Unwind.lean`](MVLean/Research/LaurentDecidability/W11DefectS1S3Unwind.lean), 7,627L, 29 decls):** Constructive multivariate formal IFT (`mvPowerSeries_implicit_function_lift`) + Jacobian algebraicity + standard-étale end-to-end $\mathcal{L}_{\mathrm{val}}(t)$-transfer (`standard_etale_overfield_Lval_transfer`) for multi-step perturbed Kuhlmann & cross-coupled `rat.rk = 2` 4-folds, complete infinite `S1` collision-ray ladder ($k \ge 1$) + accumulation wall + uniform `S1`–`S3` obstruction invariance, and terminating $p \mid m$ selective $p$-basis Cartier–Weil descent (`ferocious_pm_complete_terminating_unwinding`).
- **Wave 11 Dreamer Lab (`Wave11/dreamer/`, 3 verified Lean files, 3,112L, 102 decls):** [`DreamerW11Bridge.lean`](MVLean/Research/Wave11/dreamer/DreamerW11Bridge.lean), [`DreamerW11AllPrimeW2.lean`](MVLean/Research/Wave11/dreamer/DreamerW11AllPrimeW2.lean) (`all_prime_W2_carry_never_splits_in_RCrit`), and [`DreamerW11PhaseAndPBasis.lean`](MVLean/Research/Wave11/dreamer/DreamerW11PhaseAndPBasis.lean) (all-prime simultaneous $p$-basis + $\wp_p$ mod-$p^2$ Presburger theorem `pBasis_div_inWP_iff_mod_sq`, direct-limit freezing isomorphism `directLimit_iso_of_eventually_fixed`, and higher-conductor `R_c` $W_2$ carry scaling).

---

## Live 3-Lens Explorer & 32-Page Compendium *(Waves 1–10)*

| Resource | Link |
|---|---|
| **Live 3-Lens Research Observatory** (Waves 1–10: 3,088 decls, Lens A/B/C Top 40, 3-Bucket Vetting Guide, 43-node DAG, 21 Retired Branches) | **[nihilist-narwhal.github.io/laurent-decidability](https://nihilist-narwhal.github.io/laurent-decidability/)** |
| **Top 40 Standalone Theorems Compendium (32-Page Typeset PDF)** | [`docs/downloads/top40_standalone_theorems.pdf`](docs/downloads/top40_standalone_theorems.pdf) |
| **Top 40 3-Lens Compendium (Overleaf / LaTeX Source)** | [`docs/downloads/top40_standalone_theorems.tex`](docs/downloads/top40_standalone_theorems.tex) |
| **V2 3-Lens Rubric & Re-Calibration Specification** | [`MVLean/Research/Explorer/REORDER_V2_SPEC.md`](MVLean/Research/Explorer/REORDER_V2_SPEC.md) |
| **Agent Onboarding Playbook & Open Research Bounties** | [`AGENTS.md`](AGENTS.md) (mirrored as [`CLAUDE.md`](CLAUDE.md)) |
| **Wave 11 & Wave 10 Master Summaries & Independent Audits** | [`Wave11/SUMMARY.md`](MVLean/Research/Wave11/SUMMARY.md) · [`Wave11/AUDIT.md`](MVLean/Research/Wave11/AUDIT.md) · [`Wave10/SUMMARY.md`](MVLean/Research/Wave10/SUMMARY.md) · [`Wave10/AUDIT.md`](MVLean/Research/Wave10/AUDIT.md) |
| **Earlier Synthesis Reports & Wave Audits** | [`report_v4.pdf`](MVLean/Research/laurent_decidability_report_v4.pdf) · [`report_v3.pdf`](MVLean/Research/laurent_decidability_report_v3.pdf) · [`Wave6/AUDIT.md`](MVLean/Research/Wave6/AUDIT.md) · [`Wave7/SUMMARY.md`](MVLean/Research/Wave7/SUMMARY.md) · [`Wave8/SUMMARY.md`](MVLean/Research/Wave8/SUMMARY.md) · [`Wave9/SUMMARY.md`](MVLean/Research/Wave9/SUMMARY.md) |

---

## Autonomous Agent Quickstart (1 Line)

> **Point your AI coding agent (Claude Code, Codex, Gemini CLI, Cursor, Antigravity, Aider) at [`AGENTS.md`](AGENTS.md) and pick any post-Wave 11 open bounty in §6!**

`AGENTS.md` (auto-loaded as `CLAUDE.md` as well) gives any external agent:
- The exact **3 North Star problems**, Wave 11 ledger (`Wave11/SUMMARY.md`), and machine-readable JSON indices (`problem_state.json`, `rankings.json`, `corpus.json`).
- **All 21 retired / collapsed branches** with exact Lean 4 witness declarations — so your agent never wastes compute on dead ends.
- Active **post-Wave 11 open targets** (extending unconditional $\mathcal{L}_{\mathrm{ring}}(t)$ $\Sigma_3(1,1)$ to pure $\mathcal{L}_{\mathrm{val}}(t)$ & 2D surfaces; closing $P(U)\cdot S\cdot(S+1)$ & smooth char-2 Weierstrass `Tie(1,3)` across $W_n$; nonlinear existential closedness of `psiUltra p` toward `RCrit p ≡? R1Quot p`; multi-var $p$-basis + AS Presburger closure) plus the automated 3-gate verification harness (`python3 scripts/verify_module.py`).

Example prompt to hand to your own agent after cloning:
```text
Read AGENTS.md and MVLean/Research/Wave11/SUMMARY.md. Pick one of the post-Wave 11 open bounties in AGENTS.md §6, run a fast Python probe with `python3 -W error` to test conjectures, formalize the surviving theorems in a new Lean module importing existing Waves 1–11 machinery, and pass `python3 scripts/verify_module.py`.
```

---

## Human & Lean Quickstart

Requires [elan](https://github.com/leanprover/elan) (which automatically installs Lean `v4.36.0` from [`lean-toolchain`](lean-toolchain)) and Python 3.10+.

```bash
git clone https://github.com/nihilist-narwhal/laurent-decidability.git
cd laurent-decidability

# Download precompiled Mathlib4 cache and build the full Waves 1–11 corpus
lake exe cache get
lake build

# Or build and strictly verify any individual module (0 forbidden tokens + strict Lean + 100% standard axioms)
lake build MVLean.Research.LaurentDecidability.W11Sigma3DimOneCurves
python3 scripts/verify_module.py MVLean/Research/LaurentDecidability/W11Sigma3DimOneCurves.lean

# Run the Interactive 3-Lens Research Explorer locally
cd MVLean/Research/Explorer && python3 -m http.server 8765
# Open http://localhost:8765
```

---

## V2 3-Lens Leaderboard & 3-Bucket Publication / Domain-Vetting Guide

> **Epistemic Calibration:** *Lean 4 with 0 `sorry` guarantees deductive validity from the stated definitions and hypotheses — not faithful cross-subfield terminology, exact citation matching on parametric hypotheses, or non-folklore novelty.*

To separate **external mathematical originality**, **internal campaign strategy**, and **Lean 4 / Mathlib4 formalization engineering**, the [Live Explorer](https://nihilist-narwhal.github.io/laurent-decidability/#leaderboard) and [32-Page Compendium](docs/downloads/top40_standalone_theorems.pdf) rank the curated Top 40 theorems under **three switchable lenses** and tag every theorem with a **3-Bucket Domain-Vetting status**:

| Lens | Focus & Rubric | Tier Counts | `#1` Anchor Theorem |
|---|---|---|---|
| **Lens A · External Publishability** | Reformed 5-axis 100-pt rubric (**Publishability /25 · Originality /20 · Surprise & Sharpness /20 · Unconditionality /20 · Proof Depth /15**; zero internal campaign boost) | `12 S · 17 A · 11 B` | **Global 1-Var Rational All-Length $W_n$** (`95/S`, B1) |
| **Lens B · North-Star Leverage** | Strategic leverage toward deciding $\mathrm{Th}(\mathbb{F}_p((t)))$, $\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$, and $\mathrm{Th}(R_1) \equiv_T \mathrm{Th}(\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}})$ | `22 S · 15 A · 3 B` | **Disjoint-Ball $\Sigma_3(1,1)$ Quantifier Compression** (`96/S`, B1) |
| **Lens C · Formalization Milestone** | Lean 4 / Mathlib4 engineering weight, library reusability, and full generality (arbitrary-rank, all-prime, zero-`native_decide`) independent of classical vs. novel status | `14 S · 21 A · 5 B` | **Arbitrary-Rank Henselian Hilbert Ramification Tower** (`97/S`, B1) |

- **Bucket 1 · Ready to Lead (`19` theorems):** 100% self-contained Lean statements in valuation theory, Artin–Schreier–Witt cohomology, Galois pro-solvability, and model theory — zero external terminology/citation risk.
- **Bucket 2 · Vet: Perfectoid / Tilting (`11` theorems):** Results framed around $R_1$, Fontaine–Wintenberger APF towers, non-APF `RCrit p`, and ultrapower spines — vet terminology & norm-field bridge hypotheses with perfectoid/tilting specialists (Jahnke / Kartas / Anscombe).
- **Bucket 3 · Vet: AG / Ramification (`10` theorems):** Results interfacing with Popescu Néron-Desingularization, Cossart–Piltant / Knaf–Kuhlmann / Temkin local uniformization, Kuhlmann defect / Hasse–Schmidt differentials, or Kaplan–Scanlon–Wagner NIP/IP — vet framings & novelty boundaries with domain specialists (Kuhlmann / Rzepka / Temkin / Pop / Scanlon).

---

## Headline Breakthroughs (V2 Top 6 Lens A · External Publishability)

Every theorem below is **machine-verified in Lean 4.36.0** with `0 sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only. Switch freely across **Lens A**, **Lens B**, and **Lens C** (where Arbitrary-Rank Henselian Hilbert Ramification Tower `isProSolvableField_of_henselian_finite_residue` leads at `Form #1`, `97/S`) in the [Live Explorer](https://nihilist-narwhal.github.io/laurent-decidability/#leaderboard).

1. **Complete Global 1-Variable General Rational All-Length Artin–Schreier–Witt $W_n$ Classification** *(Lens A `#1` · Lens B `#9` · Lens C `#2` · Bucket 1 · Score 95/100 · Wave 9)*
   Proves across all primes $p \ge 2$, all Witt lengths $n \ge 1$, and arbitrary split or non-split denominators $G \in L[X]$ that the joint $\wp_n$-image of any tuple of length-$n$ Witt vectors of rational functions on any pole-free ball-invariant domain $D \subseteq L$ is always a **finite union of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets**.
   → [`W9PerfectWnGlobalBivar.lean`](MVLean/Research/LaurentDecidability/W9PerfectWnGlobalBivar.lean) (`rat1_general_global_finite_union_cosets_Wn`)

2. **Carry-Free All-Length Coupled $W_n$ Coset Theorem, Multivariable Laurent Classification, B. H. Neumann Lemma, & Sharp Imperfect $\mathbb{F}_3$ / Pole-Heisenberg Boundaries** *(Lens A `#2` · Lens B `#17` · Lens C `#6` · Bucket 1 · Score 93/100 · Waves 1–8)*
   Unifies the carry-free subring-functoriality + Smith Normal Form exact affine $\mathbb{Z}/p^n\mathbb{Z}$-coset theorem on polydisks and global $L^k$, finite-union coset tameness on multivariable Laurent tori, affine-slope automatic demotion via B. H. Neumann's coset covering lemma, and the sharp imperfect $\mathbb{F}_3((t))$ quadratic hypersurface contrast.
   → [`PerfectWittAllLength.lean`](MVLean/Research/LaurentDecidability/PerfectWittAllLength.lean) (`exact_coupled_Wn_image`) · [`PosHeisLII.lean`](MVLean/Research/LaurentDecidability/PosHeisLII.lean) · [`W8PerfectRationalWn.lean`](MVLean/Research/LaurentDecidability/W8PerfectRationalWn.lean) · [`CoupledArtinSchreier.lean`](MVLean/Research/LaurentDecidability/CoupledArtinSchreier.lean)

3. **Master 2-Variable Laurent $\times$ Split-Polynomial Global $W_n$ Engine Over Infinite Residue Fields (`hFinRes` Only, Zero `IsHenselianVal`)** *(Lens A `#3` · Lens B `#20` · Lens C `#4` · Bucket 1 · Score 92/100 · Wave 10)*
   Breaks the finite-residue barrier (`hFinResidue` → `hFinRes` only, covering infinite residue fields like $\overline{\mathbb{F}}_p((t))^{\mathrm{perf}}$ with zero `IsHenselianVal`) via a master 2-variable engine and 4 global curve corollaries (all central hyperplane arrangements, coprime binomial cusps, split $A_{2k-1}$ tacnodes, and split binomial curves).
   → [`W10PerfectBivarGeneral.lean`](MVLean/Research/LaurentDecidability/W10PerfectBivarGeneral.lean) (`rat2_laurent_split_poly_global_infinite_res_Wn`)

4. **Two-Sided Fixed-$(1,1)$ $\Sigma_3$ Saturation Equivalence via Valued-Field Disjoint-Ball Quantifier Compression** *(Lens A `#4` · Lens B `#1` · Lens C `#11` · Bucket 1 · Score 91/100 · Wave 7)*
   Characteristic-free (including $p = 2$) valued-field disjoint-ball quantifier compression reducing full two-sided $\Sigma_3(1,1)$ equivalence $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1} \mathbb{F}_p((t))$ identically to $\sigma(K_0) \prec_{\forall_1\exists_1} H^*$ — serving as the `#1` North-Star Campaign bridge powering Wave 11 Mini-North-Star 2.
   → [`W7Sigma3Abhyankar.lean`](MVLean/Research/LaurentDecidability/W7Sigma3Abhyankar.lean) (`forall_exists_conj_compress`, `sigma3_dimOne_equiv_iff_sigma_ae_elem`)

5. **All-Prime Arbitrary-$k$ Multi-Operator Linear $\mathcal{L}_{\mathrm{wild}}$ QE, Ultrametric CRT, & Irreducible $\Theta_{\mathrm{Frob}}$ Collapse on Truncated Perfectoid Rings $R_1$** *(Lens A `#5` · Lens B `#3` · Lens C `#9` · Bucket 2 · Score 91/100 · Waves 9–10)*
   Eliminates every same-variable 2-op, arbitrary-$k$ multi-operator linear $\mathcal{L}_{\mathrm{wild}}$, finite-layer $\Phi_N$, and irreducible degree-$p^d$ Frobenius-Moore separator between `RCrit p` and `R1Quot p` across all primes $p \ge 2$ — complemented by `tau2` / all-$n$ `EnRel` orthogonality, unconditional zero $W_2$ carry at $t^{1/4}$, and infinite vertical $2^N$-root tower EF matching.
   → [`W10R1MultiOpCRT.lean`](MVLean/Research/LaurentDecidability/W10R1MultiOpCRT.lean) (`R1_multiOp_CRT_surjective`, `RCrit_multiOp_Lwild_linear_QE`) · [`W10RCritEFGame.lean`](MVLean/Research/LaurentDecidability/W10RCritEFGame.lean)

6. **Global All-Length $W_n$ Classification for All Char $p \ge 5$ Weierstrass Cubics & All-$p$ Multiplicative, Tacnode, & Binomial Curves** *(Lens A `#6` · Lens B `#13` · Lens C `#3` · Bucket 1 · Score 90/100 · Wave 10)*
   Unconditional global all-length $W_n$ finite-union coset classification for EVERY 5-coefficient Weierstrass cubic in char $p \ge 5$ (all Kodaira types, good, multiplicative, additive, nodal, cuspidal) plus all-$p$ good/multiplicative/cuspidal cubics, $A_{2k-1}$ tacnodes, and arbitrary-exponent binomial curves $Y^a - cX^b$ — alongside all finite affine planar line arrangements (zero `IsHenselianVal`) and the exact all-length $W_n$ `NIP`/`IP` dichotomy (`finite_union_affine_cosets_Wn_NIP` vs. top-layer $W_n$ shattering).
   → [`W10PerfectBivarGeneral.lean`](MVLean/Research/LaurentDecidability/W10PerfectBivarGeneral.lean) (`rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn`, `rat2_affine_line_arrangement_global_finite_union_cosets_Wn`, `finite_union_affine_cosets_Wn_NIP`)

---

## Corpus Summary by Frontier (Waves 1–11)

| Frontier / Wave Slice | Focus | Modules | Lean Lines | Public Decls |
|---|---|---:|---:|---:|
| **Waves 1–10 — Frontier A** | Truncated Perfectoid Ring $R_1$ & Non-APF Towers *(10 prod + 2 scratch)* | 12 | 44,016 | 884 |
| **Waves 1–10 — Frontier B** | Perfect Valued Fields & Artin–Schreier–Witt $W_n$ *(9 prod)* | 9 | 70,433 | 1,057 |
| **Waves 1–10 — Frontier C (Pos)** | Local Uniformization, Popescu & Absolute $K_0$-Unwinding *(7 prod)* | 7 | 23,846 | 361 |
| **Waves 1–10 — Frontier C (Neg / $\Sigma_3$)** | Hilbert Ramification, Wild Curves, Moving Poles & Kill Suite *(12 prod)* | 12 | 40,478 | 733 |
| **Waves 7–9 — Cross-Frontier Scratch** | Verified exploratory dreamer modules *(3 scratch)* | 3 | 1,926 | 53 |
| **Wave 11 — Mini-North-Star Round** | `W11Sigma3DimOneCurves`, `W11BivarCurveResolution`, `W11RCritEquivAttack`, `W11DefectS1S3Unwind` *(4 prod)* + 3 Dreamer modules | 7 | 40,655 | 410 |
| **Total Verified Corpus (Waves 1–11)** | **42 prod + 8 scratch; 0 `sorry`, 100% standard axioms, 147 Python probes** | **50** | **221,354** | **3,498** |

Plus **6 exact transitive Lean foundation modules** (`MVLean/ModelTheory/...`, `MVLean/Algebra/ValuedFields/...`, `MVLean/Research/MixedCharEI/HigherRV.lean`) included so the repository builds cleanly standalone with `lake exe cache get && lake build`.

---

## Active Open Targets (Post-Wave 11 / Wave 12 Frontier)

See [`AGENTS.md` §6](AGENTS.md#6-current-state-of-all-4-frontiers--post-wave-11-open-research-bounties) for concrete attack plans and reusable Lean imports:
1. **Frontier C / $\Sigma_3(1,1)$ Completion:** Extend Wave 11's unconditional $\mathcal{L}_{\mathrm{ring}}(t)$ $\Sigma_3(1,1)$ & 1D curve-valuation transfer (`W11Sigma3DimOneCurves`) to unrestricted valuation-inequality-only $\mathcal{L}_{\mathrm{val}}(t)$ formulas (1D valuation-ball cell decomposition over $F$).
2. **Frontier B (Arbitrary 2D Curves):** Close `IsFiniteUnionAffineCosetsWn 2` on the canonical separated denominator $P(U) \cdot S \cdot (S+1)$ (`Rational × Rational` Berkovich product) and smooth wild char-2 Weierstrass `Tie(1,3)` coupled AS towers (`W11BivarCurveResolution`).
3. **Frontier A (`RCrit p ≡? R1Quot p`):** Push beyond Wave 11's all-prime bidirectional $\Sigma_1/\Pi_1(\mathcal{L}_{\mathrm{wild}})$ equivalence (`W11RCritEquivAttack`) toward nonlinear existential closedness of `psiUltra p` / arbitrary-quantifier-depth `RCrit p ≡ R1Quot p` (or a genuine nonlinear separator).
4. **Frontier C (Pos) & $p$-Basis Tameness:** General rank-1 algebraic char-$p$ defect unwinding beyond terminating $p \mid m$ Cartier–Weil descent (`W11DefectS1S3Unwind`), and multi-variable / depth-$d$ $p$-basis + AS Presburger closure extending `DreamerW11PhaseAndPBasis`.

---

## Verification & Epistemic Integrity

All **57 `.lean` files** in this repository (`MVLean.lean` + 6 transitive deps + 42 production modules + 8 verified dreamer modules) enforce:
- `autoImplicit = false` and `relaxedAutoImplicit = false` (pinned in [`lakefile.toml`](lakefile.toml)).
- **0** occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or `partial`.
- **100%** of declarations audited strictly within `[propext, Classical.choice, Quot.sound]`.
- Transparent separation between **Unconditional Lean-Verified**, **Assumption-Parametric Lean-Verified**, **Paper-Level Proof**, and **Computational Python Probe** claims (see [`AGENTS.md` §3.3](AGENTS.md#33-epistemic-calibration--four-tier-honesty-protocol)).
