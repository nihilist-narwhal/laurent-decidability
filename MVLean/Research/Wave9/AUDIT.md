# Wave 9 (R9) Independent Verification Audit (`AUDIT.md`)

Auditor: `verifier` (Gemini 4 Neon XHigh)  
Repo: `<repo-root>` (Lean 4.36.0 + Mathlib4; `autoImplicit = false`, `relaxedAutoImplicit = false`)  
Python: `/opt/homebrew/bin/python3 -W error`  
*(Wave 8 `Wave8/AUDIT.md` untouched.)*

---

## Consolidated Wave 9 Scorecard

| Pod | Module | `lake build` | Forbidden Tokens | `#print axioms` | Python Probes (`-W error`) | Semantic & Referee Audit | Status |
|---|---|---:|---:|---:|---:|---:|---|
| 1. `w9-nonbirational-unwind` | `W9NonBirationalUnwind` | PASS (0 err/warn) | 0 | 50/50 clean | 1/1 PASS | PASS (`#53` Unwind + Popescu Refutation + 3-way ↔) | **VERIFIED (W9)** |
| 2. `w9-defect-ci-separator` | `W9DefectCISeparator` | PASS (0 err/warn) | 0 | 42/42 clean | 2/2 PASS | PASS (`#54` Targets 2A + 2B.1–2B.3) | **VERIFIED (W9)** |
| 3. `w9-rcrit-acid-test` | `W9RCritAcidTest` | PASS (0 err/warn) | 0 | 61/61 clean | 2/2 PASS | PASS (`#55` Acid Test + Spine + $\Sigma_2$ Bridge; 1 `REPORT.md` bounce resolved) | **VERIFIED (W9)** |
| 4. `w9-perf-wn-global-bivar` | `W9PerfectWnGlobalBivar` | PASS (0 err/warn) | 0 | 107/107 clean | 2/2 PASS | PASS (`#56` Global 1-Var $W_n$ + 2-Var Engines/Curves + Perfection Boundary; 1 `REPORT.md` bounce resolved) | **VERIFIED (W9)** |
| **Wave 9 (4 Pods Total)** | **4 modules (24,895 lines)** | **4/4 PASS** | **0** | **260/260 clean** | **7/7 PASS** | **4/4 PASS (2 `REPORT.md`-only bounces resolved)** | **ALL 4 VERIFIED (W9)** |
| *(Optional)* `dreamer-bee-w9` | `Wave9/dreamer/DreamerW9Theorems.lean` | `lake env lean` PASS (0 err/warn) | 0 | 15/15 clean | *(scratch)* | Non-blocking scratch check PASS (747 lines) | **CLEAN (scratch)** |

---

## Pod 2: `w9-defect-ci-separator` (`W9DefectCISeparator`) — VERIFIED (W9)

- **Build:** `lake build MVLean.Research.LaurentDecidability.W9DefectCISeparator` exited 0 with 0 errors and 0 real warnings/info across 4,087 lines (only standard Mathlib `module` suggestions).
- **Forbidden tokens:** 0 in Lean code (0 `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `maxHeartbeats`).
- **Axioms:** **42/42** public declarations strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`).
- **Semantic & Referee Audit (`#54`):**
  - **Target 2A (Defect CI Collapse & $\exists_2$ Chasm, 18 decls):** Universal ferocious barrier & non-Krasner-openness, sharp open failure balls, unconditional $H^*$ transfer of fixed-$a_1$ and degenerating ferocious CIs $Z^p + (y-a)^m Z = P(y)$ (all $p \ge 2, m \ge 1$), undeformed/twisted singular CI & Pod 1 `#65` coupled CI collapses, and exact $\exists_2$ canonical witness for $c \notin \wp(K)$ in $\mathbb{Z}$-group $\mathbb{F}_p$-residue fields vs. impossibility on Kuhlmann $p$-divisible defect subfields.
  - **Target 2B.1 ($A_5$ Pro-Solvable Galois Transfer, 10 decls):** Full Lean verification of `proSolvable_galois_disj_transfer` and `A5_proSolvable_three_branch_disj_transfer` (zero `native_decide`) with explicit honesty on the ramification-tower input to `isProSolvableField_of_ramification_tower`.
  - **Target 2B.2 (General Rational-Function `(W-Disj)`, 7 decls):** Arbitrary rational $P_i/Q_i$ mixed-rank Katz–Gabber transfer to $H^*$ (pole clusters + non-split denominators), paired with the all-prime degree-1 Berkovich open-cover failure of global section rigidity (`rational_berkovich_cover_breaks_global_section_rigidity`).
  - **Target 2B.3 ($\Sigma_3(1,2)$ Genus-$\ge 1$ Curves, 7 decls):** Unconditional all-prime genus-$\ge 1$ Artin–Schreier superelliptic universal solvability (`as_superelliptic_curve_universal_solvable`, with exact char-2 binomial correction $c_{j2}$), $p \mid m$ & bounded-$x_2$ boundaries, odd-prime normic conic $H^*$ vs. `LaurentSeries K₀` contrast, and 2-var smooth curve $w$-Hensel lifting + $\Sigma_3(1,2)$ transfer engine.
- **Python Probes:** `probe_2a_defect_ci_separators.py` and `probe_2b_rat_curves_galois.py` both passed under `/opt/homebrew/bin/python3 -W error` (exit 0); all outputs match `REPORT.md` 1-to-1.

---

## Pod 1: `w9-nonbirational-unwind` (`W9NonBirationalUnwind`) — VERIFIED (W9)

- **Build:** `lake build MVLean.Research.LaurentDecidability.W9NonBirationalUnwind` exited 0 with 0 errors and 0 real warnings/info across 4,645 lines (only standard Mathlib `module` suggestions).
- **Forbidden tokens:** 0 comment-inclusive (`CLEAN_TOKENS`, 0 `maxHeartbeats`).
- **Axioms:** **50/50** public declarations strictly `⊆ [propext, Classical.choice, Quot.sound]` (48 with standard axioms, 2 axiom-free, `BAD=[]`).
- **Semantic & Referee Audit (`#53`):**
  - **§1–§2 (Non-Birational Engine & Arbitrary-Depth Étalé AS Towers):** `intermediateField_residue_preserving_of_ambient`, `nonbirational_cohen_Lval_transfer`, `nonbirational_overfield_indSmooth_Lval_transfer`, constructive `mvPowerSeries_as_root`, `mvPowerSeriesToIterLaurent(_injective)`, `rankOne_etale_as_valRing_eq_unit_loc`, `etale_as_tower_preserves_local_ps_embed`, and `nonbirational_as_tower_unwind_Lval_transfer`.
  - **§3 (Concrete All-Prime Unwinding Classes):** Absolute $K_0$-unwinding of Kuhlmann AS defect $z$ (`kuhlmann_finiteStage_z_smooth_param`) and its transcendental perturbation $u$ (`kuhlmann_finiteStage_u_etale_jacobian_unit`, 2D standard-étale with $\partial_{\pi_N} H \equiv 1 \pmod{\mathfrak{m}_w}$, all $p \ge 2, N \ge 1$), `selective_pBasis_unwind_bilinear_ci`, and `as_coupled_chain_cascade_and_preimage_unwind` (all $p \ge 2, k \ge 0$).
  - **§4 (Obstructions O1 & O2 — Constructive Popescu Relative Ind-Smoothness Refutation):** `infinitesimal_splitting_reemerges_defect_in_residue` (O1) and `popescu_relative_indSmooth_refutation` (O2, inside `HahnSeries (ZInvPSubring p) K₀` using `liouvilleGapSeries_transcendental`), proving trdeg-1 pure transcendental immediate $K(u)/K$ over non-defectless $K = K_0(\varepsilon^{1/p^\infty})$ fails relative ind-smoothness (zero $V_K$-homs to any Henselian dense overfield valuation ring, contrasting `standard_smooth_relDimOne_lifts_to_henselian`) for all primes $p \ge 2$ and all char-$p$ fields $K_0$.
  - **§5 (Exact 3-Way Meta-Theorem & Stubborn CIs):** `sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable`, `coupled_kuhlmann_ci_jacobian_rank_drop`, and `cartier_coupled_ci_forces_pth_power`. Strict Lean-vs-open honesty boundary in `REPORT.md`.
- **Python Probe:** `probe_nonbirational_unwind.py` (6/6 probes 1A–1F across $p \in \{2, 3, 5\}$) passed under `/opt/homebrew/bin/python3 -W error` (exit 0); all outputs match `REPORT.md` 1-to-1.

---

## Pod 3: `w9-rcrit-acid-test` (`W9RCritAcidTest`) — VERIFIED (W9)

- **Build:** `lake build MVLean.Research.LaurentDecidability.W9RCritAcidTest` exited 0 with 0 errors and 0 real warnings/info across 4,596 lines (only standard Mathlib `module` suggestions).
- **Forbidden tokens:** 0 comment-inclusive (`CLEAN_TOKENS`, 0 `maxHeartbeats`).
- **Axioms:** **61/61** public declarations strictly `⊆ [propext, Classical.choice, Quot.sound]` (59 with standard axioms, 2 zero-axiom defs `SplitIsInv2` & `CritStep2Rel`, `BAD=[]`).
- **Semantic & Referee Audit (`#55`):**
  - **§1–§2 (All-Prime Pascal Engine & 1-Dim AS Kernel, 8 decls):** `asExtIter_invPow_mul_pascalPN`, `asOp_telescoping_ray_sum`, and `rcrit_AS_kernel_iff` ($\ker(R_1/H \to \mathrm{RCrit}/H) = \mathbb{F}_p \cdot [1]$, all primes $p \ge 2$).
  - **§3 (All-Prime `PhiN`, `ThetaAS`, & All-Degree Irreducible `ThetaFrob`, 12 decls):** `RCrit_satisfies_PhiN` (all $p \ge 2, N \ge 1$), `RCrit_satisfies_ThetaAS` (all $p \ge 2$), `RCrit_satisfies_ThetaFrob` (all $p \ge 2$, all irreducible $f \in \mathbb{F}_p[X]$ with $\deg f \ge 2$, witnessed by `toRCrit p 0 (t^{1/p^d})` via `AdjoinRoot f` ray functional integrating `@helper-bee` `#74`), and `RCrit_satisfies_ThetaFrob_of_deg`.
  - **§4 (Global Linear $\mathcal{L}_{\mathrm{wild}}(H_\alpha)$ QE, 10 decls):** `rcrit_AS_kernel_at_stage_unit`, `rcrit_AS_one_step_kill_scalar`, and `RCrit_Lwild_linear_QE_global` (all primes $p \ge 2$, all `IsInvPElem p` parameters $\alpha$).
  - **§5 (Nonstandard Saturated Spine Collapse, 19 decls):** `RCritUltra p` satisfies all of Wave 8's `R1SaturatedSpineAxioms p` (`RCritUltra_satisfies_spineAxioms`, including `SatisfiesPAD`, prime $P_{\mathrm{std}}$, nontrivial square-zero $I_\infty$, Double Annihilator Duality `↔`, $1 \notin H$, $H + I_\infty = \mathrm{univ}$, and `RCritUltra_mod_PStd_wild_subcrit`), AND both `RCritUltra p / PStd` and `R1Ultra p / PStd` contain nonzero $\mathbb{Z}$-indexed bi-infinite critical chains (`RCritUltra_quot_PStd_has_biInf_critChain`, `R1Ultra_quot_PStd_has_biInf_critChain`).
  - **§6 (Shift-Orbit Rigidity, `CritStep2Rel` Bijection, $\Sigma_1$ Split, & $\Sigma_2$ Bridge, 12 decls):** `asExtEmbed_minLayer_strict_growth`, `RCrit_no_nonscalar_shift_invariant_finset` ($\mathrm{acl}_{\mathrm{RCrit}\,p}(\emptyset) = \mathbb{F}_p$), `isInv2Elem_critStep_bijection_R1_and_RCrit` ($p = 2$), `R1_t12_vs_alpha0_sigma1_split` ($p = 2$), and `rcritToUltra_preserves_Pi1_iff` / `_preserves_Sigma2` / `_reflects_Pi2` / `_Sigma2_elementary_iff`.
  - **Referee Bounce (`#90` → `#91`):** Caught 9 factual mismatches in `REPORT.md` vs. actual Lean signatures (`phiNWitnessR1`, `exists_monic_irreducible_zmod_of_deg` proof source, `ThetaFrob` formula/witness, `PStdRCritUltra` quantifier, `SatisfiesPAD` wording, Double Annihilator `↔` form, `RCritUltra_mod_PStd_wild_subcrit` statement, and Wave 8 `RCrit_not_ringEquiv_R1` name). All 9 resolved cleanly in `REPORT.md` without modifying `W9RCritAcidTest.lean`.
- **Python Probes:** `probe_acid_test.py` and `probe_deep_separators.py` both passed under `/opt/homebrew/bin/python3 -W error` (exit 0); all outputs match `REPORT.md` 1-to-1.

---

## Optional Non-Blocking Check: `dreamer-bee-w9` (`Wave9/dreamer/DreamerW9Theorems.lean`) — CLEAN (scratch)

- **Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` exited 0 with 0 errors and 0 real warnings across 747 lines.
- **Forbidden tokens:** 0 hits.
- **Axioms:** **15/15** public declarations strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`).

---

## Pod 4: `w9-perf-wn-global-bivar` (`W9PerfectWnGlobalBivar`) — VERIFIED (W9)

- **Build:** `lake build MVLean.Research.LaurentDecidability.W9PerfectWnGlobalBivar` exited 0 with 0 errors and 0 warnings across 11,567 lines.
- **Forbidden tokens:** 0 comment-inclusive (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `set_option`, `maxHeartbeats`, `dbg_trace`).
- **Axioms:** **107/107** public declarations strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`, including `mvLaurentEval_one'`).
- **Semantic & Referee Audit (`#56`):**
  - **Target 4A (§1–§2, Global 1-Var General Rational All-Length $W_n$):** `rat1_annulus_collapsed_offset_Wn` (`L1035`), `rat1_vertex_sphere_collapsed_Wn` (`L3323`, integrating `@helper-bee` `#73`), and all 5 master global theorems (`rat1_general_global_finite_union_cosets_Wn` `L3474`, `rat1_general_full_domain_finite_union_cosets_Wn` `L3838`, `rat1_split_global_finite_union_cosets_Wn` `L3916`, `rat1_poly_frac_global_finite_union_cosets_Wn` `L3938`, `rat1_poly_frac_ball_annulus_finite_union_cosets_Wn` `L3997`) across ALL $p \ge 2$, ALL $n \ge 1$, split & non-split denominators, finite & infinite residue fields satisfying `hFinRes_E` (zero `hNotTriv` hypothesis).
  - **Target 4B (§3–§4, Multivariate Tropical & Hensel-Smooth Engines + Global 2-Var Curves + Perfection Boundary):**
    - Engines: `mvRat_tropical_complement_finite_union_cosets_Wn` (`L4805`, arbitrary `k, G`, `hFinRes` only), `mvLaurent_approx_family_finite_union_cosets_Wn` (`L4965`), `hensel_smooth_newton_contraction` (`L5704`, integrating `@helper-bee` `#79`), and `rat2_smooth_integral_box_finite_union_cosets_Wn` (`L6934`, arbitrary-degree residually smooth curves on $\mathcal{O}_L^2$ under `IsHenselianVal v` + `hFinResidue`).
    - Global 2-var `W_n` theorems (all $p \ge 2, n \ge 1$): polynomial graphs `Y - P(X)` (`L7267`), wild inseparable `a Y^{p^k} + b X^{p^k} + c` (`L7408`), arbitrary central hyperplane arrangements (`L7568`), cuspidal cubic `Y^2 - X^3` (`L8107`), 3-line triangle arrangement `X·Y·(X+Y-1)` (`L9031`), universal 5-coeff Weierstrass exterior (`L9896`) & smooth global (`L10408`) + char-2 supersingular good-reduction (`L10465`) & odd-$p$ good-reduction elliptic (`L10530`), and nodal cubic `Y^2 - X^3 - X^2` across all primes `p ≥ 2` (`L10683`).
    - Sharp all-prime perfection contrast on `G_π(S, U) = S^p(U^p-U) + π^{-2}S^{p+1} - 2π^{-1}S^p + 1`: global $W_1$-surjectivity over any perfect `(L, v)` (`L11329`, no `IsHenselianVal v`, no `hFinRes`) vs. exact $\mathbb{Z}$-valued imperfect obstruction (`L11492`).
  - **Referee Bounce (`#94` → `#95`):** Caught char-2 elliptic classification error in `REPORT.md` (calling $j=0$ supersingular $Y^2 + Y - X^3 - aX - b$ "ordinary"), `mvPolyLocEvalHom` line range (`L5176` vs `L5198`), and Test 4 strata count (9 strata keys vs 7 pieces) + explicit `hFinResidue` clarity for Theorem 3E. All resolved cleanly in `REPORT.md` without touching `W9PerfectWnGlobalBivar.lean`.
- **Python Probes:** `probe1_wn_global_and_bivar.py` and `probe2_bivar_counterexample_hunt.py` both passed under `/opt/homebrew/bin/python3 -W error` (exit 0); all outputs match `REPORT.md` 1-to-1.

---

## Final Wave 9 Certification

All **4/4 Wave 9 pods** (`W9NonBirationalUnwind`, `W9DefectCISeparator`, `W9RCritAcidTest`, `W9PerfectWnGlobalBivar`) — **24,895 lines of Lean**, **260/260 public declarations**, and **7/7 Python verification probes** — plus the optional non-blocking check of `dreamer-bee-w9` (`DreamerW9Theorems.lean`, **747 lines**, **15/15 public declarations**) are independently verified clean with zero errors, zero real warnings, zero forbidden tokens, and 100% standard axioms (`⊆ [propext, Classical.choice, Quot.sound]`).
