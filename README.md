# Laurent Decidability — Formalized Positive-Characteristic Research Corpus (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%2B%20Mathlib4-blue.svg)](lean-toolchain)
[![Lean Files](https://img.shields.io/badge/Lean%20Files-55%20(46%20prod%20%2B%209%20scratch)-indigo.svg)](MVLean/Research/LaurentDecidability/)
[![Lines of Lean](https://img.shields.io/badge/Lean%20Lines-259%2C992-brightgreen.svg)](MVLean.lean)
[![Proved Declarations](https://img.shields.io/badge/Public%20Decls-4%2C258%20(3%2C423%20thms)-success.svg)](MVLean/Research/Wave12/SUMMARY.md)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20native__decide%20%2F%20axioms-0-brightgreen.svg)](scripts/verify_module.py)
[![Python Probes](https://img.shields.io/badge/Python%20Probes-174%20(152%2B%20audited)-orange.svg)](MVLean/Research/)
[![3-Lens Explorer](https://img.shields.io/badge/Live%20Explorer-GitHub%20Pages%20(W1--10)-purple.svg)](https://nihilist-narwhal.github.io/laurent-decidability/)

A standalone, machine-verified **Lean 4.36.0 + Mathlib4** research corpus (**Waves 1–12**, 259,992 lines, 4,258 public declarations, 3,423 theorems & lemmas, 0 `sorry`, 0 `native_decide`) attacking the 60-year open **Ax–Kochen–Ershov decidability problems in positive characteristic** — engineered so **both mathematicians and autonomous AI coding agents** can inspect every proved theorem, verify every axiom, check literature/domain-vetting calibration, avoid all refuted dead ends, and push the research frontier independently.

---

## Wave 12 Update (Round XII — 38,638 New Verified Lines, 5th Consecutive Zero-Bounce Wave)

Wave 12 pushed the cumulative verified corpus to **55 Lean 4.36.0 files** (**46 production + 9 Wave 7–12 dreamer scratch**), **259,992 lines**, **4,258 public declarations** (**3,423 theorems & lemmas**), **0 `sorry`**, **0 `native_decide`**, **100% standard axioms** `[propext, Classical.choice, Quot.sound]`, and **152+ audited Python probes** under `python3 -W error` (174 probes total across Waves 6–12). Full ledger: [`Wave12/SUMMARY.md`](MVLean/Research/Wave12/SUMMARY.md) · [`Wave12/AUDIT.md`](MVLean/Research/Wave12/AUDIT.md). *(Note: the hosted 3-Lens Observatory in `docs/` currently indexes Waves 1–10; all verified Wave 11–12 Lean modules, reports, and probes are live directly in this repository!)*

- **Full Unconditional $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(1,1)$ Closure & First 2D Surface $\Sigma_3(2,1)$ Equivalences ([`W12Sigma3LvalSurfaces.lean`](MVLean/Research/LaurentDecidability/W12Sigma3LvalSurfaces.lean), 10,219L, 105 decls):** Closes Wave 11's final 1D gap unconditionally across **all primes $p \ge 2$**, all outer parameter arities $r \ge 0$, and **all** unrestricted quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formulas `ValQFFormula (r + 1) 1` (`sigma3_dimOne_Lval_equiv_unconditional`, `Lval_sigma_ae_two_sided_dimOne`, `master_bivar_val_truth_table_lift` — zero `IsRingFormula`, zero curve-equality, zero Local Uniformization!), PLUS the first three unconditional two-sided 2D surface $\Sigma_3(2,1)$ equivalences in $\mathcal{L}_{\mathrm{val}}(t)$ (`sigma3_dimTwo_{proto_surface,strictTransform,nonmonic_strictTransform}_equiv_unconditional`) backed by exact $N_{\mathrm{stab}} = p \cdot d_{\mathrm{cond}}$ blowup flattening.
- **100% Unconditional All-Characteristic Plane Conics, All Singular Char-2 Weierstrass Cubics & Grand Unified Witt-Carry Staircase ([`W12WildWnStaircase.lean`](MVLean/Research/LaurentDecidability/W12WildWnStaircase.lean), 12,602L, 145 decls):** Closes Wave 11's canonical separated denominator $P(U) \cdot S \cdot (S+1)$ (`rat2_separated_poly_S_Sadd1_global_Wn`), dropping `hArf` completely to prove **100% unconditional ALL-characteristic ($p \ge 2$, including ALL char 2!) global all-length $W_n$ plane conics** (`rat2_conic_all_char_global_Wn`) and **all singular char-2 Weierstrass cubics** (`rat2_char2_singular_weierstrass_global_Wn`, zero `IsHenselianVal`), paired with the Grand Unified All-Prime Wronskian Witt-Carry Staircase (`wronskian_witt_carry_staircase_freeze_Wn` + sharp `wronskian_witt_carry_staircase_flood_Wn` + `(3/4) R₁(p)` tied-AS sharpness + 2D polydisc max-flooding + 6 `NIP` additive-translate corollaries).
- **All-Prime $\Phi_p$ Unary EF-Completeness, Surgical Ray-Killers $\psi_k^{[p,c]}$ & Nonlinear `LWildExtQF` Transfer ([`W12RCritSurgicalPsi.lean`](MVLean/Research/LaurentDecidability/W12RCritSurgicalPsi.lean), 8,779L, 174 decls):** Proves all-prime $\Phi_p$ unary first-order EF-completeness (`phiP_unary_elementary_equiv_R1_RCrit`), promotes all-prime $W_2 / R_c$ non-splitting to production, constructs the universal surgical ray-killer engine `psiSurgical` embedding $C_4, D_4, S_3$, and general `RTower`s ($R_S(p), R_{\max}^{\mathrm{AS}}, R_{\mathrm{lin}}$) into `R1Ultra p` (pure-kernel `decide`, zero `native_decide`), and delivers nonlinear `LWildExtQF` transfer (`RCrit_equiv_R1_Sigma1_Pi1_LWildExt`, char-2 depressed cubics, $W_2/D_4$, and all-prime order-$p$ top-wall automorphisms).
- **Multi-Variable & Depth-$d$ $p$-Basis Presburger Closure, $\mathbb{F}_2$ Unit-Rigidity & Stage 1–3 Mixed-Char `RCrit p` Tilting ([`W12PBasisAndTilt.lean`](MVLean/Research/LaurentDecidability/W12PBasisAndTilt.lean), 5,805L, 287 decls):** Proves arbitrary functional-digraph / 2-cycle / 3-cycle $p$-basis Presburger closure with constructive $\mathbb{F}_2[t]$ witnesses, all-prime arbitrary depth-$d$ iterated $p$-basis laws (`pBasisIter_div_inWP_iff`), 6 infinite $\mathbb{N}\times\mathbb{N}$ $\mathbb{F}_2$ universal unit-quantifier rigidity theorems, and the finite-level mixed-char `RCrit p` Stage 1–3 tilting biography (Eisenstein Stage-1 $g_2, g_3, g_5, g_7$, Stage-2 cancellation + char-3 mod-729 discriminant square + char-2 Lubin–Tate match, and pure-kernel `decide` 4,096-element Stage-3 Lubin–Tate peel-off `k2Tilt_laurent_stage3_peeloff`).
- **Wave 12 Dreamer Lab (`Wave12/dreamer/`):** Audited [`DreamerW12Jewels.lean`](MVLean/Research/Wave12/dreamer/DreamerW12Jewels.lean) (1,233L, 49/49 clean: all-prime $W_n$ perturbation wall, char-2 $D_4 / W_3 / Q_8$ cocycle wall, `rlin_frozen_depth_bound`, $p=3$ $u^4/t^m$ rigidity) + `exp01`–`exp15c` Python probes (including the sharp 0-constant vs 1-constant $R_1$ vs $R_1^{\mathrm{Hahn}}$ $\Sigma_1$-decidability dichotomy and non-solvable $S_4/A_5$/Weierstrass perturbation walls).

---

## Wave 11 Highlights (Mini-North-Star Round — 40,655 Verified Lines, 0 Bounces)

Full ledger: [`Wave11/SUMMARY.md`](MVLean/Research/Wave11/SUMMARY.md) · [`Wave11/AUDIT.md`](MVLean/Research/Wave11/AUDIT.md).

- **Unconditional $\mathcal{L}_{\mathrm{ring}}(t)$ $\Sigma_3(1,1)$ & 1D Curve-Valuation Transfer ([`W11Sigma3DimOneCurves.lean`](MVLean/Research/LaurentDecidability/W11Sigma3DimOneCurves.lean), 11,000L, 96 decls):** Unconditional two-sided $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{ring}}(t)} \mathbb{F}_p((t))$ across all primes $p \ge 2$ (`sigma3_dimOne_ring_equiv_unconditional`, bypassing $d = 4$ LU) + arbitrary 1D algebraic curve-valuation disjunctions (`sigma3_dimOne_curve_val_equiv_unconditional`).
- **2D Embedded Normal-Crossings Resolution, Odd-Char Conics, Infinite-Residue ADE & Defect Flooding ([`W11BivarCurveResolution.lean`](MVLean/Research/LaurentDecidability/W11BivarCurveResolution.lean), 13,437L, 119 decls):** Inductive 2D normal-crossings resolution (`rat2_finite_nc_resolution_global_Wn`), odd-char plane conics, infinite-residue (`hFinRes`-only) non-split Rational $\times$ Laurent engine + all 5 global ADE families ($A_k, D_k, E_6, E_7, E_8$), constructive `ASQuadExt`, and all-prime Frobenius-shrinkage defect flooding.
- **All-Prime Reverse Embedding `psiUltra p` & Bidirectional $\Sigma_1/\Pi_1(\mathcal{L}_{\mathrm{wild}})$ Equivalence ([`W11RCritEquivAttack.lean`](MVLean/Research/LaurentDecidability/W11RCritEquivAttack.lean), 5,479L, 64 decls):** `RCrit_equiv_R1_Sigma1_Pi1_LWild`, global all-prime `tauP p` & `TameEnPred_RCrit_iff_R1`, full 4-state $E_{3,5}$, and all-prime vertical $p^N$-root tower EF matching.
- **Formal-Lift-to-Transfer Bridge, Infinite `S1` Ladder & $p \mid m$ Cartier–Weil Descent ([`W11DefectS1S3Unwind.lean`](MVLean/Research/LaurentDecidability/W11DefectS1S3Unwind.lean), 7,627L, 29 decls):** Constructive multivariate formal IFT + standard-étale end-to-end $\mathcal{L}_{\mathrm{val}}(t)$-transfer (`standard_etale_overfield_Lval_transfer`), complete infinite `S1` collision-ray ladder ($k \ge 1$) + accumulation wall, and terminating $p \mid m$ selective $p$-basis Cartier–Weil descent.

---

## Live 3-Lens Explorer & 32-Page Compendium *(Waves 1–10)*

| Resource | Link |
|---|---|
| **Live 3-Lens Research Observatory** (Waves 1–10: 3,088 decls, Lens A/B/C Top 40, 3-Bucket Vetting Guide, 43-node DAG, 21 Retired Branches) | **[nihilist-narwhal.github.io/laurent-decidability](https://nihilist-narwhal.github.io/laurent-decidability/)** |
| **Top 40 Standalone Theorems Compendium (32-Page Typeset PDF)** | [`docs/downloads/top40_standalone_theorems.pdf`](docs/downloads/top40_standalone_theorems.pdf) |
| **Top 40 3-Lens Compendium (Overleaf / LaTeX Source)** | [`docs/downloads/top40_standalone_theorems.tex`](docs/downloads/top40_standalone_theorems.tex) |
| **V2 3-Lens Rubric & Re-Calibration Specification** | [`MVLean/Research/Explorer/REORDER_V2_SPEC.md`](MVLean/Research/Explorer/REORDER_V2_SPEC.md) |
| **Agent Onboarding Playbook & Open Research Bounties** | [`AGENTS.md`](AGENTS.md) (mirrored as [`CLAUDE.md`](CLAUDE.md)) |
| **Wave 12, 11 & 10 Master Summaries & Independent Audits** | [`Wave12/SUMMARY.md`](MVLean/Research/Wave12/SUMMARY.md) · [`Wave12/AUDIT.md`](MVLean/Research/Wave12/AUDIT.md) · [`Wave11/SUMMARY.md`](MVLean/Research/Wave11/SUMMARY.md) · [`Wave10/SUMMARY.md`](MVLean/Research/Wave10/SUMMARY.md) |
| **Earlier Synthesis Reports & Wave Audits** | [`report_v4.pdf`](MVLean/Research/laurent_decidability_report_v4.pdf) · [`report_v3.pdf`](MVLean/Research/laurent_decidability_report_v3.pdf) · [`Wave6/AUDIT.md`](MVLean/Research/Wave6/AUDIT.md) · [`Wave7/SUMMARY.md`](MVLean/Research/Wave7/SUMMARY.md) · [`Wave8/SUMMARY.md`](MVLean/Research/Wave8/SUMMARY.md) · [`Wave9/SUMMARY.md`](MVLean/Research/Wave9/SUMMARY.md) |

---

## Autonomous Agent Quickstart (1 Line)

> **Point your AI coding agent (Claude Code, Codex, Gemini CLI, Cursor, Antigravity, Aider) at [`AGENTS.md`](AGENTS.md) and pick any post-Wave 12 open bounty in §6!**

`AGENTS.md` (auto-loaded as `CLAUDE.md` as well) gives any external agent:
- The exact **3 North Star problems**, Wave 12 ledger (`Wave12/SUMMARY.md`), and machine-readable JSON indices (`problem_state.json`, `rankings.json`, `corpus.json`).
- **All 21 retired / collapsed branches** with exact Lean 4 witness declarations — so your agent never wastes compute on dead ends.
- Active **post-Wave 12 open targets** (general unbounded-conductor 2D surface $\Sigma_3(2,1)$; smooth genus-$\ge 1$ wild char-2 Weierstrass global coset finiteness; formalizing pure-$\mathcal{L}_{\mathrm{ring}}$ $\Sigma_1(R_1)$ decidability & depth-$\ge 3$ `RCrit p ≡? R1Quot p`; infinite-level mixed-char tilting & odd-$p$ bilinear hyperquadric $p$-basis elimination) plus the automated 3-gate verification harness (`python3 scripts/verify_module.py`).

Example prompt to hand to your own agent after cloning:
```text
Read AGENTS.md and MVLean/Research/Wave12/SUMMARY.md. Pick one of the post-Wave 12 open bounties in AGENTS.md §6, run a fast Python probe with `python3 -W error` to test conjectures, formalize the surviving theorems in a new Lean module importing existing Waves 1–12 machinery, and pass `python3 scripts/verify_module.py`.
```

---

## Human & Lean Quickstart

Requires [elan](https://github.com/leanprover/elan) (which automatically installs Lean `v4.36.0` from [`lean-toolchain`](lean-toolchain)) and Python 3.10+.

```bash
git clone https://github.com/nihilist-narwhal/laurent-decidability.git
cd laurent-decidability

# Download precompiled Mathlib4 cache and build the full Waves 1–12 corpus
lake exe cache get
lake build

# Or build and strictly verify any individual module (0 forbidden tokens + strict Lean + 100% standard axioms)
lake build MVLean.Research.LaurentDecidability.W12Sigma3LvalSurfaces
python3 scripts/verify_module.py MVLean/Research/LaurentDecidability/W12Sigma3LvalSurfaces.lean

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

## Corpus Summary by Frontier (Waves 1–12)

| Frontier / Wave Slice | Focus | Modules | Lean Lines | Public Decls |
|---|---|---:|---:|---:|
| **Waves 1–10 — Frontier A** | Truncated Perfectoid Ring $R_1$ & Non-APF Towers *(10 prod + 2 scratch)* | 12 | 44,016 | 884 |
| **Waves 1–10 — Frontier B** | Perfect Valued Fields & Artin–Schreier–Witt $W_n$ *(9 prod)* | 9 | 70,433 | 1,057 |
| **Waves 1–10 — Frontier C (Pos)** | Local Uniformization, Popescu & Absolute $K_0$-Unwinding *(7 prod)* | 7 | 23,846 | 361 |
| **Waves 1–10 — Frontier C (Neg / $\Sigma_3$)** | Hilbert Ramification, Wild Curves, Moving Poles & Kill Suite *(12 prod)* | 12 | 40,478 | 733 |
| **Waves 7–9 — Cross-Frontier Scratch** | Verified exploratory dreamer modules *(3 scratch)* | 3 | 1,926 | 53 |
| **Wave 11 — Mini-North-Star Round** | `W11Sigma3DimOneCurves`, `W11BivarCurveResolution`, `W11RCritEquivAttack`, `W11DefectS1S3Unwind` *(4 prod)* + 3 Dreamer modules | 7 | 40,655 | 410 |
| **Wave 12 — Round XII** | `W12Sigma3LvalSurfaces`, `W12WildWnStaircase`, `W12RCritSurgicalPsi`, `W12PBasisAndTilt` *(4 prod)* + `DreamerW12Jewels` *(1 scratch)* | 5 | 38,638 | 760 |
| **Total Verified Corpus (Waves 1–12)** | **46 prod + 9 scratch; 3,423 thms/lems; 0 `sorry`; 0 `native_decide`; 152+ audited probes** | **55** | **259,992** | **4,258** |

Plus **6 exact transitive Lean foundation modules** (`MVLean/ModelTheory/...`, `MVLean/Algebra/ValuedFields/...`, `MVLean/Research/MixedCharEI/HigherRV.lean`) included so the repository builds cleanly standalone with `lake exe cache get && lake build`.

---

## Active Open Targets (Post-Wave 12 / Wave 13 Frontier)

See [`AGENTS.md` §6](AGENTS.md#6-current-state-of-all-4-frontiers--post-wave-12-open-research-bounties) for concrete attack plans and reusable Lean imports:
1. **Frontier C ($\Sigma_3(2,1)$ Surfaces):** Push beyond Wave 12's complete 1D $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(1,1)$ closure and first 3 unconditional 2D surface equivalences (`W12Sigma3LvalSurfaces`) to general unbounded-conductor 2D surfaces (`K₀ → H`) and higher-dimension $\Sigma_3(m, d)$.
2. **Frontier B (Smooth Higher-Genus Wild Curves):** Push beyond Wave 12's 100% all-characteristic plane conics, all singular char-2 Weierstrass cubics, and Grand Unified Witt-Carry Staircase (`W12WildWnStaircase`) to global coset finiteness on smooth genus-$\ge 1$ wild char-2/3 curves.
3. **Frontier A (`RCrit p ≡? R1Quot p` & $\Sigma_1(R_1)$ Decidability):** Formalize the Wave 12 Dreamer Blocker-1 theorem ($\Sigma_1(R_1) = \Sigma_1(R_1^{\mathrm{Hahn}})$ decidable in pure $\mathcal{L}_{\mathrm{ring}}$ vs. strict 1-constant separation!) and push beyond `LWildExtQF` / $\Phi_p$ unary EF-completeness (`W12RCritSurgicalPsi`) to depth-$\ge 3$ `RCrit p ≡? R1Quot p`.
4. **Frontier C (Pos) & Mixed-Char Tilting:** Odd-$p$ bilinear hyperquadric $p$-basis elimination, infinite-level mixed-char tilting beyond Wave 12's Stage 1–3 finite-level biography (`W12PBasisAndTilt`), and general rank-1 char-$p$ defect unwinding beyond terminating $p \mid m$ descent.

---

## Verification & Epistemic Integrity

All **62 `.lean` files** in this repository (`MVLean.lean` + 6 transitive deps + 46 production modules + 9 verified dreamer modules) enforce:
- `autoImplicit = false` and `relaxedAutoImplicit = false` (pinned in [`lakefile.toml`](lakefile.toml)).
- **0** occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or `partial`.
- **100%** of declarations audited strictly within `[propext, Classical.choice, Quot.sound]`.
- Transparent separation between **Unconditional Lean-Verified**, **Assumption-Parametric Lean-Verified**, **Paper-Level Proof**, and **Computational Python Probe** claims (see [`AGENTS.md` §3.3](AGENTS.md#33-epistemic-calibration--four-tier-honesty-protocol)).
