# Laurent Decidability — Formalized Positive-Characteristic Research Corpus (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%2B%20Mathlib4-blue.svg)](lean-toolchain)
[![Lean Files](https://img.shields.io/badge/Lean%20Files-36%20(33%20prod%20%2B%203%20scratch)-indigo.svg)](MVLean/Research/LaurentDecidability/)
[![Lines of Lean](https://img.shields.io/badge/Lean%20Lines-142%2C002-brightgreen.svg)](MVLean.lean)
[![Proved Theorems](https://img.shields.io/badge/Theorems%20%26%20Lemmas-2%2C243-success.svg)](MVLean/Research/Explorer/data/corpus.json)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20custom%20axioms-0-brightgreen.svg)](scripts/verify_module.py)
[![Python Probes](https://img.shields.io/badge/Python%20Probes-94-orange.svg)](MVLean/Research/)
[![Interactive Explorer](https://img.shields.io/badge/Live%20Explorer-GitHub%20Pages-purple.svg)](https://nihilist-narwhal.github.io/laurent-decidability/)

A standalone, machine-verified **Lean 4.36.0 + Mathlib4** research corpus (Waves 1–9) attacking the 60-year open **Ax–Kochen–Ershov decidability problems in positive characteristic** — engineered so **both mathematicians and autonomous AI coding agents** can inspect every proved theorem, verify every axiom, avoid every refuted dead end, and push the research frontier independently.

---

## Live Explorer & Printable Compendium

| Resource | Link |
|---|---|
| **Live Interactive Research Observatory** (search 2,771 decls, Top 40 leaderboard, DAG, Retired Branches) | **[nihilist-narwhal.github.io/laurent-decidability](https://nihilist-narwhal.github.io/laurent-decidability/)** |
| **Top 40 Standalone Theorems Compendium (Typeset PDF)** | [`docs/downloads/top40_standalone_theorems.pdf`](docs/downloads/top40_standalone_theorems.pdf) |
| **Top 40 Compendium (Overleaf / LaTeX Source)** | [`docs/downloads/top40_standalone_theorems.tex`](docs/downloads/top40_standalone_theorems.tex) |
| **Agent Onboarding Playbook & Open Research Bounties** | [`AGENTS.md`](AGENTS.md) (mirrored as [`CLAUDE.md`](CLAUDE.md)) |
| **Synthesis Reports (PDF / Typst)** | [`report_v4.pdf`](MVLean/Research/laurent_decidability_report_v4.pdf) · [`report_v3.pdf`](MVLean/Research/laurent_decidability_report_v3.pdf) · [`update_v2.pdf`](MVLean/Research/laurent_decidability_update_v2.pdf) · [`note.pdf`](MVLean/Research/laurent_decidability_note.pdf) |
| **Wave Summaries & Independent Audits** | [`Wave6/AUDIT.md`](MVLean/Research/Wave6/AUDIT.md) · [`Wave7/SUMMARY.md`](MVLean/Research/Wave7/SUMMARY.md) · [`Wave8/SUMMARY.md`](MVLean/Research/Wave8/SUMMARY.md) · [`Wave9/SUMMARY.md`](MVLean/Research/Wave9/SUMMARY.md) |

---

## Autonomous Agent Quickstart (1 Line)

> **Point your AI coding agent (Claude Code, Codex, Gemini CLI, Cursor, Antigravity, Aider) at [`AGENTS.md`](AGENTS.md) and pick any open research bounty in §5!**

`AGENTS.md` (auto-loaded as `CLAUDE.md` as well) gives any external agent:
- The exact **3 North Star problems** and machine-readable JSON indices (`problem_state.json`, `rankings.json`, `corpus.json`).
- **All 18 retired / collapsed branches** with exact Lean 4 witness declarations — so your agent never wastes compute on dead ends.
- Concrete **open bounties across all 4 Frontiers**, exact reusable Lean modules to import, and the automated 3-gate verification harness (`python3 scripts/verify_module.py`).

Example prompt to hand to your own agent after cloning:
```text
Read AGENTS.md and MVLean/Research/Explorer/data/problem_state.json. Pick Bounty B1 (or A1 / C-Pos-1 / C-Neg-1) in §5, run a fast Python probe with `python3 -W error` to test conjectures, formalize the surviving theorems in a new Lean module importing existing Wave 1–9 machinery, and pass `python3 scripts/verify_module.py`.
```

---

## Human & Lean Quickstart

Requires [elan](https://github.com/leanprover/elan) (which automatically installs Lean `v4.36.0` from [`lean-toolchain`](lean-toolchain)) and Python 3.10+.

```bash
git clone https://github.com/nihilist-narwhal/laurent-decidability.git
cd laurent-decidability

# Download precompiled Mathlib4 cache and build the full Waves 1–9 corpus
lake exe cache get
lake build

# Or build and strictly verify any individual module (0 forbidden tokens + strict Lean + 100% standard axioms)
lake build MVLean.Research.LaurentDecidability.W9NonBirationalUnwind
python3 scripts/verify_module.py MVLean/Research/LaurentDecidability/W9NonBirationalUnwind.lean

# Run the Interactive Research Explorer locally
cd MVLean/Research/Explorer && python3 -m http.server 8765
# Open http://localhost:8765
```

---

## The Three North Star Open Problems

1. **Decidability of $\mathrm{Th}(\mathbb{F}_p((t)))$** — Sealed all classical undecidability coding tracks (Tate curves, rank-2 Drinfeld modules, $W_1/W_2$/Heisenberg/$\mathrm{UT}_{D+1}$ nilpotent towers, Kato $\mathrm{rsw}_{\log}$, single-layer ferocious/singular defect CIs, $A_5$ pro-solvable covers) while pushing positive transfer to all $d \le 3$, all composite-rank 4-folds, all-$d$ Abhyankar valuations, and all purely transcendental / defectless rank-1 4-folds.
2. **Elementary Equivalence $\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$** — Proved unconditionally at $d=1$ in Lean ($d \le 3$ via Abhyankar/Lipman + Cossart–Piltant), composite-rank $d=4$, all-$d$ Abhyankar, and two-sided fixed-$(1,1)$ $\Sigma_3$ via Valued-Field Disjoint-Ball Quantifier Compression.
3. **Decidability of $\mathrm{Th}\!\bigl(\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}\bigr) \equiv_T \mathrm{Th}(R_1)$** — Via Jahnke–Kartas tilting (covering mixed-char $\mathbb{Q}_p(p^{1/p^\infty})$ and $\mathbb{Q}_p(\zeta_{p^\infty})$), collapsed all APF wild towers ($R_{\mathrm{half}} \cong R_1$), separated unperfected `RCritUnperf p`, proved every linear/Frobenius-Moore/finite-layer/saturated-spine invariant matches identically between `RCrit p` and `R_1`, and closed global 1-variable rational all-length $W_n$ over perfect $L$.

---

## Top 5 Standalone Breakthroughs (From the Top 40 Leaderboard)

Every theorem below is **machine-verified in Lean 4.36.0** with `0 sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only. See the full Top 40 ranking in the [Live Explorer](https://nihilist-narwhal.github.io/laurent-decidability/#leaderboard) or [`top40_standalone_theorems.pdf`](docs/downloads/top40_standalone_theorems.pdf).

1. **Constructive Hahn-Series Refutation of Unconditional Relative Ind-Smoothness Over Non-Defectless Bases** *(Frontier C-Pos · Wave 9 · Score 95/100)*
   Constructs an explicit pure-transcendental, transcendence-degree-1 immediate valuation extension $V_K \subset V' \subset \operatorname{Hahn}(\mathbb{Z}[1/p], K_0)$ over $K = K_0(\varepsilon^{1/p^\infty})$ for every prime $p \ge 2$ that admits **zero** $V_K$-algebra homomorphisms into any Henselian dense overfield — sharpening Popescu's Néron-Desingularization program and forcing absolute $K_0$-unwinding.
   → [`W9NonBirationalUnwind.lean`](MVLean/Research/LaurentDecidability/W9NonBirationalUnwind.lean) (`popescu_relative_indSmooth_refutation`)

2. **Complete Global 1-Variable General Rational All-Length Artin–Schreier–Witt $W_n$ Classification** *(Frontier B · Wave 9 · Score 94/100)*
   Proves across all primes $p \ge 2$, all Witt lengths $n \ge 1$, and arbitrary split or non-split denominators $G \in L[X]$ that the joint $\wp_n$-image of any tuple of length-$n$ Witt vectors of rational functions on any pole-free ball-invariant domain $D \subseteq L$ is always a **finite union of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets**.
   → [`W9PerfectWnGlobalBivar.lean`](MVLean/Research/LaurentDecidability/W9PerfectWnGlobalBivar.lean) (`rat1_general_global_finite_union_cosets_Wn`)

3. **APF Truncation-Ring Collapse: $R_{\mathrm{half}} \cong R_1$ and $R(L^{\mathrm{elem}\text{-}p}) \cong R_1$ Literally as Rings** *(Frontier A · Wave 7 · Score 93/100)*
   Formalizes equal-characteristic Fontaine–Wintenberger truncation-ring collapse: any APF wild tower satisfying the Herbrand conductor gap $(p-1)c_K + p \ge (1+\varepsilon)p^K$ produces a literal ring isomorphism `R1Quot p ≃+* R`, isolating strictly non-APF towers (`RCrit p`) as the sole genuine model-theoretic testbed for $\mathrm{Th}(R_1)$.
   → [`W7R1Completeness.lean`](MVLean/Research/LaurentDecidability/W7R1Completeness.lean) (`apfTowerRingEquiv`, `herbrand_Mhalf_apf_gap`)

4. **Exact Coupled All-Length Artin–Schreier–Witt $W_n$ Coset Theorem & Multivariable Polydisk / Laurent Classification** *(Frontier B · Waves 5–8 · Score 92/100)*
   Carry-free subring-functoriality + Smith Normal Form proof that joint $W_n$-images of arbitrary multivariable polynomials on open polydisks (and global $L^k$) are single exact affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets, and multivariable Laurent polynomials on valuation-invariant torus domains are finite unions of affine cosets.
   → [`PerfectWittAllLength.lean`](MVLean/Research/LaurentDecidability/PerfectWittAllLength.lean) (`exact_coupled_Wn_image`) · [`PosHeisLII.lean`](MVLean/Research/LaurentDecidability/PosHeisLII.lean) · [`W8PerfectRationalWn.lean`](MVLean/Research/LaurentDecidability/W8PerfectRationalWn.lean)

5. **Sharp Pure-Rational Zero-Equality `IP`, Plane-Curve 1-Step $W_1$ `IP`, & Exact `TP_2` Dichotomy Over Perfect $L$** *(Frontier B · Waves 7–8 · Score 91/100)*
   Matches the fixed-denominator tameness theorem with a razor-sharp converse: letting a single pole move as a parameter in $(x-y)^{-1} \in \wp(L)$ (zero field-equality atoms!) or quantifying over a nodal curve with one $W_1$ atom immediately shatters arbitrary finite sets (`IP`) whenever $L \neq \wp(L)$, while `TP_2` holds iff $[L : \wp(L)] = \infty$.
   → [`W8PerfectRationalWn.lean`](MVLean/Research/LaurentDecidability/W8PerfectRationalWn.lean) (`translation_inv_W1_IP_shattering`, `pure_rational_1var_W1_IP_no_equality`) · [`W7PerfectGlobal.lean`](MVLean/Research/LaurentDecidability/W7PerfectGlobal.lean)

---

## Corpus Summary by Frontier (Waves 1–9)

| Frontier | Focus | Prod Modules | Lean Lines | Public Decls | Theorems & Lemmas |
|---|---|---:|---:|---:|---:|
| **Frontier A** | Truncated Perfectoid Ring $R_1$ & Non-APF Towers | 8 | 34,779 | 717 | 536 |
| **Frontier B** | Perfect Valued Fields & Artin–Schreier–Witt $W_n$ | 8 | 53,936 | 1,000 | 835 |
| **Frontier C (Pos)** | Local Uniformization, Popescu Desingularization & Transfer | 6 | 19,152 | 311 | 227 |
| **Frontier C (Neg / $\Sigma_3$)** | Wild Ramification Obstructions, Defect CIs & Kill Suite | 11 | 32,209 | 690 | 600 |
| **Dreamer Scratch** | Verified Waves 7–9 exploratory modules (3 indexed + 1 bonus) | 3 (+1) | 1,926 (+562) | 53 | 45 |
| **Total Indexed Corpus** | **Waves 1–9 (100% verified, 0 `sorry`, 0 custom axioms)** | **36** | **142,002** | **2,771** | **2,243** |

Plus **6 exact transitive Lean foundation modules** (`MVLean/ModelTheory/...`, `MVLean/Algebra/ValuedFields/...`, `MVLean/Research/MixedCharEI/HigherRV.lean`) included so the repository builds cleanly standalone with `lake exe cache get && lake build`.

---

## Verification & Epistemic Integrity

All 44 `.lean` files in this repository enforce:
- `autoImplicit = false` and `relaxedAutoImplicit = false` (pinned in [`lakefile.toml`](lakefile.toml)).
- **0** occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or `partial`.
- **100%** of declarations audited strictly within `[propext, Classical.choice, Quot.sound]`.
- Clear separation between **Unconditional Lean-Verified**, **Assumption-Parametric Lean-Verified**, **Paper-Level Proof**, and **Computational Python Probe** claims (see [`AGENTS.md` §3.3](AGENTS.md#33-four-tier-epistemic-honesty-protocol)).
