# Laurent Decidability — Formalized Positive-Characteristic Research Corpus (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%2B%20Mathlib4-blue.svg)](lean-toolchain)
[![Lean Files](https://img.shields.io/badge/Lean%20Files-43%20(38%20prod%20%2B%205%20scratch)-indigo.svg)](MVLean/Research/LaurentDecidability/)
[![Lines of Lean](https://img.shields.io/badge/Lean%20Lines-180%2C699-brightgreen.svg)](MVLean.lean)
[![Proved Theorems](https://img.shields.io/badge/Theorems%20%26%20Lemmas-2%2C504-success.svg)](MVLean/Research/Explorer/data/corpus.json)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20custom%20axioms-0-brightgreen.svg)](scripts/verify_module.py)
[![Python Probes](https://img.shields.io/badge/Python%20Probes-109-orange.svg)](MVLean/Research/)
[![3-Lens Explorer](https://img.shields.io/badge/Live%20Explorer-GitHub%20Pages-purple.svg)](https://nihilist-narwhal.github.io/laurent-decidability/)

A standalone, machine-verified **Lean 4.36.0 + Mathlib4** research corpus (**Waves 1–10**) attacking the 60-year open **Ax–Kochen–Ershov decidability problems in positive characteristic** — engineered so **both mathematicians and autonomous AI coding agents** can inspect every proved theorem, verify every axiom, check literature/domain-vetting calibration, avoid all 21 refuted dead ends, and push the research frontier independently.

---

## Live 3-Lens Explorer & 32-Page Compendium

| Resource | Link |
|---|---|
| **Live 3-Lens Research Observatory** (3,088 decls, Lens A/B/C Top 40, 3-Bucket Vetting Guide, 43-node DAG, 21 Retired Branches) | **[nihilist-narwhal.github.io/laurent-decidability](https://nihilist-narwhal.github.io/laurent-decidability/)** |
| **Top 40 Standalone Theorems Compendium (32-Page Typeset PDF)** | [`docs/downloads/top40_standalone_theorems.pdf`](docs/downloads/top40_standalone_theorems.pdf) |
| **Top 40 3-Lens Compendium (Overleaf / LaTeX Source)** | [`docs/downloads/top40_standalone_theorems.tex`](docs/downloads/top40_standalone_theorems.tex) |
| **V2 3-Lens Rubric & Re-Calibration Specification** | [`MVLean/Research/Explorer/REORDER_V2_SPEC.md`](MVLean/Research/Explorer/REORDER_V2_SPEC.md) |
| **Agent Onboarding Playbook & Wave 11 Mini-North-Star Bounties** | [`AGENTS.md`](AGENTS.md) (mirrored as [`CLAUDE.md`](CLAUDE.md)) |
| **Wave 10 Master Summary & Independent Audit Ledger** | [`Wave10/SUMMARY.md`](MVLean/Research/Wave10/SUMMARY.md) · [`Wave10/AUDIT.md`](MVLean/Research/Wave10/AUDIT.md) |
| **Earlier Synthesis Reports & Wave Audits** | [`report_v4.pdf`](MVLean/Research/laurent_decidability_report_v4.pdf) · [`report_v3.pdf`](MVLean/Research/laurent_decidability_report_v3.pdf) · [`Wave6/AUDIT.md`](MVLean/Research/Wave6/AUDIT.md) · [`Wave7/SUMMARY.md`](MVLean/Research/Wave7/SUMMARY.md) · [`Wave8/SUMMARY.md`](MVLean/Research/Wave8/SUMMARY.md) · [`Wave9/SUMMARY.md`](MVLean/Research/Wave9/SUMMARY.md) |

---

## Autonomous Agent Quickstart (1 Line)

> **Point your AI coding agent (Claude Code, Codex, Gemini CLI, Cursor, Antigravity, Aider) at [`AGENTS.md`](AGENTS.md) and pick any Wave 11 Mini-North-Star bounty in §6!**

`AGENTS.md` (auto-loaded as `CLAUDE.md` as well) gives any external agent:
- The exact **3 North Star problems** and machine-readable JSON indices (`problem_state.json`, `rankings.json`, `corpus.json`).
- **All 21 retired / collapsed branches** with exact Lean 4 witness declarations — so your agent never wastes compute on dead ends.
- Active **Wave 11 Mini-North-Star targets** (2D plane-curve $W_n$ resolution + defect-ball flooding; full unconditional $\Sigma_3(1,1)$ via Abhyankar–Eisenstein specialization; settling `RCrit p ≡? R1Quot p` via $p=3$ quadratic/bilinear-wild & square-zero extension $0 \to I_\infty \to R^* \to R^*/I_\infty \to 0$; end-to-end `S1`–`S3` unwinding) plus the automated 3-gate verification harness (`python3 scripts/verify_module.py`).

Example prompt to hand to your own agent after cloning:
```text
Read AGENTS.md and MVLean/Research/Explorer/data/problem_state.json. Pick one of the Wave 11 Mini-North-Star bounties in §6, run a fast Python probe with `python3 -W error` to test conjectures, formalize the surviving theorems in a new Lean module importing existing Waves 1–10 machinery, and pass `python3 scripts/verify_module.py`.
```

---

## Human & Lean Quickstart

Requires [elan](https://github.com/leanprover/elan) (which automatically installs Lean `v4.36.0` from [`lean-toolchain`](lean-toolchain)) and Python 3.10+.

```bash
git clone https://github.com/nihilist-narwhal/laurent-decidability.git
cd laurent-decidability

# Download precompiled Mathlib4 cache and build the full Waves 1–10 corpus
lake exe cache get
lake build

# Or build and strictly verify any individual module (0 forbidden tokens + strict Lean + 100% standard axioms)
lake build MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI
python3 scripts/verify_module.py MVLean/Research/LaurentDecidability/W10Sigma3CurvesCI.lean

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

## Corpus Summary by Frontier (Waves 1–10)

| Frontier | Focus | Indexed Modules | Lean Lines | Public Decls | Theorems & Lemmas |
|---|---|---:|---:|---:|---:|
| **Frontier A** | Truncated Perfectoid Ring $R_1$ & Non-APF Towers *(10 prod + 2 scratch)* | 12 | 44,016 | 884 | 676 |
| **Frontier B** | Perfect Valued Fields & Artin–Schreier–Witt $W_n$ *(9 prod)* | 9 | 70,433 | 1,057 | 881 |
| **Frontier C (Pos)** | Local Uniformization, Popescu & Absolute $K_0$-Unwinding *(7 prod)* | 7 | 23,846 | 361 | 267 |
| **Frontier C (Neg / $\Sigma_3$)** | Hilbert Ramification, Wild Curves, Moving Poles & Kill Suite *(12 prod)* | 12 | 40,478 | 733 | 635 |
| **Cross-Frontier Scratch** | Verified Waves 7–9 exploratory dreamer modules *(3 scratch)* | 3 | 1,926 | 53 | 45 |
| **Total Indexed Corpus** | **Waves 1–10 (38 prod + 5 scratch; 0 `sorry`, 0 custom axioms)** | **43** | **180,699** | **3,088** | **2,504** |

Plus **6 exact transitive Lean foundation modules** (`MVLean/ModelTheory/...`, `MVLean/Algebra/ValuedFields/...`, `MVLean/Research/MixedCharEI/HigherRV.lean`) included so the repository builds cleanly standalone with `lake exe cache get && lake build`.

---

## Active Open Targets (Wave 11 Mini-North-Stars)

See [`AGENTS.md` §6](AGENTS.md#6-current-state-of-all-4-frontiers--wave-11-mini-north-star-bounties) for concrete attack plans and reusable Lean imports:
1. **Mini-North-Star 1 (Frontier B):** Complete unconditional all-length $W_n$ classification for arbitrary 2-variable fixed-denominator rational functions $f(X,Y)/g(X,Y)$ via 2D embedded plane-curve resolution to normal crossings + defect-ball flooding for char-2/3 wild additive Weierstrass cubics.
2. **Mini-North-Star 2 (Frontier C / $\Sigma_3(1,1)$):** Full unconditional $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1} \mathbb{F}_p((t))$ via Abhyankar–Eisenstein specialization + $\Gamma_w$-divisibility + internalized pro-solvable Galois theory over arbitrary 1D algebraic curve disjunctions.
3. **Mini-North-Star 3 (Frontier A):** Settling `RCrit p ≡? R1Quot p` via full $k$-tuple EF back-and-forth on the square-zero extension $0 \to I_\infty \to R^* \to R^*/I_\infty \to 0$ OR a nonlinear $p = 3$ quadratic/bilinear-wild / $E_{3,5}$ separator.
4. **Frontier C (Pos) Unwinding:** End-to-end $\mathcal{L}_{\mathrm{val}}(t)$-transfer for perturbed multi-step Kuhlmann & `rat.rk = 2` 4-folds, infinite `S1` collision-ray ladder ($w(V) = w(U)^{2-1/p^k}$), and $p \mid m$ critical ferocious equations.

---

## Verification & Epistemic Integrity

All **50 `.lean` files** in this repository (`MVLean.lean` + 6 transitive deps + 38 production modules + 5 verified dreamer modules) enforce:
- `autoImplicit = false` and `relaxedAutoImplicit = false` (pinned in [`lakefile.toml`](lakefile.toml)).
- **0** occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or `partial`.
- **100%** of declarations audited strictly within `[propext, Classical.choice, Quot.sound]`.
- Transparent separation between **Unconditional Lean-Verified**, **Assumption-Parametric Lean-Verified**, **Paper-Level Proof**, and **Computational Python Probe** claims (see [`AGENTS.md` §3.3](AGENTS.md#33-epistemic-calibration--four-tier-honesty-protocol)).
