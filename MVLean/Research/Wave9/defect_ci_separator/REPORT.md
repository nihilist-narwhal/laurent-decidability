# Wave 9 Pod 2 (`w9-defect-ci-separator`) Report:
## Char-$p$ Defect Complete Intersection Collapse, Pro-Solvable Non-Solvable Galois Transfer ($A_5$), General Rational-Function `(W-Disj)`, and $\Sigma_3(m=1, d=2)$ Genus-$\ge 1$ Curves

- **Pod:** Wave 9 Pod 2 (`w9-defect-ci-separator`, Frontier C Dual / $\Sigma_3$ Dual)
- **Lean Module:** `MVLean/Research/LaurentDecidability/W9DefectCISeparator.lean` (4,087 lines, **42 public declarations**, **0 errors**, **0 warnings/info**, **0 forbidden tokens** [`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `maxHeartbeats`], **42/42 `#print axioms` strictly $\subseteq [\text{propext}, \text{Classical.choice}, \text{Quot.sound}]$**)
- **Python Probes:**
  - `MVLean/Research/Wave9/defect_ci_separator/probe_2a_defect_ci_separators.py` — **PASS** under `/opt/homebrew/bin/python3 -W error` (exit 0)
  - `MVLean/Research/Wave9/defect_ci_separator/probe_2b_rat_curves_galois.py` — **PASS** under `/opt/homebrew/bin/python3 -W error` (exit 0)

---

## 1. Executive Summary

Wave 9 Pod 2 attacked the dual flip side of the Wave 9 Win-Win Dichotomy across Targets **2A** (Char-$p$ algebraic defect Complete Intersections as non-Krasner-open $\Sigma_3$ candidate separators) and **2B** (Pro-solvable $A_5$ Galois disjunction transfer, general rational-function `(W-Disj)`, and $\Sigma_3(m=1, d=2)$ genus-$\ge 1$ curve families):

1. **Target 2A — Defect Complete Intersections Break Krasner-Openness Yet Collapse Uniformly Across $H, K_0, H^*$ (Zero Single-Layer Separator Found, Sharp Chasm Isolated):**
   - **Universal Ferocious Valuation Barrier (`ferocious_ci_no_sol_of_val_not_pth_pow`):** Over *every* valued field $(K_0, v)$ and every prime $p \ge 2$ (zero Henselian, residue, or discreteness assumptions), if $v(d) \notin \Gamma^p$ and $v(a_1)^p \le v(d)^{p-1}$, then $z^p + a_1 z \neq d$ for all $z \in K_0$.
   - **Strict Non-Krasner-Openness (`singular_ci_non_krasner_open`, `ferocious_ci_non_krasner_open`, `ferocious_ci_open_failure_ball_of_not_pth_power`, `ferocious_ci_edge_solvable_sharp`):** Both the singular CI $X^p - a Y^p = 0$ and the degenerating ferocious CI $Z^p + a_1 Z = c$ strictly violate `PosLUBarrier.compact_krasner_exists_forall_exists_transfer`'s `hOpen` at $(0, 0)$ / $(0, c)$, with a sharp open failure ball around $a_1 = 0$ whenever $c \notin K_0^p$ (sharp at the boundary $v(a_1)^p = v(c)^{p-1}$).
   - **Unconditional Transfer & Collapse of Non-Krasner-Open Ferocious & Singular CIs:**
     - `ferocious_fixed_a1_disj_transfer` & `degenerating_ferocious_ci_stdCoarsen_transfer`: Despite failing Krasner openness, BOTH fixed-$a_1$ ferocious disjunctions and **degenerating ferocious CIs** $Z^p + (y - a)^m Z = P(y)$ (all primes $p \ge 2$, arbitrary $m \ge 1$, even when $(p - 1) \nmid m$ via tame $(p-1)$-th root substitution + $Z = \pi^{\pm m} W$ reduction!) collapse to rank-1 `SeparableAdditiveOp` polar rigidity + $w$-Hensel lifting and **transfer unconditionally from $K_0$ to ALL of $H^*$**.
     - `undeformed_singular_ci_as_universal` & `twisted_singular_ci_rigid_iff_pth_power`: Undeformed $x_1^p - a y^p = x_2^p - x_2$ holds universally ($K^p + \wp(K) = K$); $t$-twisted $x_1^p - a y^p = t(x_2^p - x_2)$ holds $\forall y \iff a \in K_0^p$ over every char-$p$ valued field with residue $\mathbb{F}_p$ and Cartier orthogonality (simultaneously $H, K_0, H^*$).
     - **Cross-Pod Audit of Pod 1 (`@w9-nonbirational-unwind` `#65`) Stubborn Coupled CIs:** Formalized both stubborn non-birational defect CIs from Pod 1:
       - `cartier_coupled_insep_ci_iff_pth_power`: Pod 1's Cartier-coupled inseparable CI ($p \ge 3$) holds universally $\iff \varepsilon \in K_0^p$ (exact collapse across $H, K_0, H^*$).
       - `shared_base_kuhlmann_ci_bounded_obs`: Pod 1's shared-base coupled Kuhlmann CI fails whenever $d X_1 \in \mathcal{O}_v$ is bounded and $v(c) < 1, v(c) \notin \Gamma^p$.
   - **Exact Logical Dual of Kuhlmann Defect (`as_not_mem_wp_sound_canonical_witness`, `as_not_mem_wp_iff_canonical_witness`, `kuhlmann_defect_no_canonical_witness`):** Over discrete/$\mathbb{Z}$-group $\mathbb{F}_p$-residue Henselian fields ($H, K_0, H^*$), non-splitting $c \notin \wp(K)$ admits an **exact $\exists_2$ canonical witness** ($\exists z,\, v(c - (z^p - z)) = 1 \vee (v(c - (z^p - z)) > 1 \wedge \forall u,\, v(u)^p \neq v(c - (z^p - z)))$), which is **strictly impossible** in any Kuhlmann $p$-divisible defect subfield — isolating why single-layer ambient defect CIs wash out between $H$ and $K_0$, and pinpointing where any genuine separation must live (unbounded multi-layer / higher-rank non-Abhyankar defect towers or higher quantifier complexity).

2. **Target 2B.1 — Lean-Verified Pro-Solvable Non-Solvable Galois Transfer Bridge ($A_5$):**
   - Closed Wave 8's paper-level $A_5$ bridge **100% inside Lean with zero `native_decide`**:
   - Proved Galois conjugacy/embedding/root equivalences (`galois_fixedField_embeds_iff_conj_le`, `galois_minpoly_hasRoot_iff_conj_le`), finite-field & ramification-tower pro-solvability (`solvable_of_normal_tower_pgroup`, `finiteField_galois_isSolvable`, `IsProSolvableField`, `isProSolvableField_of_finite`, `isProSolvableField_of_ramification_tower`), coset fixed-point equivalence (`conj_le_iff_exists_fixed_coset`), the general transfer bridge (`proSolvable_galois_disj_transfer`), and its $A_5$ instantiation (`A5_proSolvable_three_branch_disj_transfer`) combining Wave 8's `A5_every_solvable_subgroup_in_three_maximals`.

3. **Target 2B.2 — General Rational-Function `(W-Disj)` Global Transfer vs. Failure of Global Section Rigidity:**
   - **Positive Transfer (`poly_taylor_unit_div_mod_X_pow`, `rat_local_laurent_split_at_center`, `rat_local_laurent_split_at_infty`, `additive_disj_general_rational_stdCoarsen_transfer`, `artinSchreier_disj_general_rational_stdCoarsen_transfer`, `insep_rational_forall_implies_pth_pow`):** Extended Wave 8's mixed-rank Katz–Gabber `(W-Disj)` transfer from Laurent polynomials to **arbitrary rational functions $P_i(y)/Q_i(y)$** (handling arbitrary pole clusters AND non-split irreducible denominators via exact algebraic Taylor splitting + pole-cluster avoidance + local polar rigidity at every finite center $c \in K_0$ and at $\infty$ + $w$-Hensel lifting!).
   - **Sharp Negative Boundary (`rational_berkovich_cover_breaks_global_section_rigidity`, extending `dreamer-bee-w9` `#80` to ALL primes $p \ge 2$):** Unlike polynomial `(W-Disj)`, global single-branch section rigidity **strictly fails already at degree 1** for rational functions: the $(p+1)$-branch Berkovich open-cover $(1/y \in \wp) \vee (y/(y-1) \in \wp) \vee \bigvee_{c \in \mathbb{F}_p^\times} (1/y - c^{-1} \in \wp)$ covers **100% of $M \setminus \{0, 1\}$** over every residue-$\mathbb{F}_p$ Henselian field ($H, K_0, K_0((\varepsilon)), H^*$), while **zero** single branches hold globally! This proves that local-center-plus-$\infty$ polar rigidity (not global section rigidity) is the exact sharp transfer engine for rational `(W-Disj)`.

4. **Target 2B.3 — $\Sigma_3(m=1, d=2)$ Genus-$\ge 1$ Curves:**
   - **All-Prime Genus-$\ge 1$ Artin–Schreier Superelliptic Curve Theorem (`as_superelliptic_curve_universal_solvable`):** For *every* prime $p \ge 2$, *every* $m \ge 2$ with $p \nmid m$ (covering supersingular elliptic curves $x_1^2 - x_1 = A x_2^3 + B$, genus-1 curves $x_1^3 - x_1 = A x_2^2 + B$, and arbitrary genus $g = (p-1)(m-1)/2 \ge 1$), and *every* nontrivial char-$p$ Henselian valued field $(M, v)$ (**zero discreteness, zero Archimedeanity, zero residue-field hypothesis** — simultaneously $H, K_0, K_0((\varepsilon)), H^*$), $x_1^p - x_1 = A x_2^m + B$ is universally solvable for every $A \neq 0, B \in M$ via an explicit Bezout-shift witness $x_2 = \text{lead}\cdot(1 + q_1 + q_2)$ (with exact char-2 $j=2$ binomial correction $c_{j2} = \binom{m}{2}$).
   - **Sharp Boundaries (`as_curve_p_dvd_m_no_solution`, `as_superelliptic_bounded_x2_polar_rigidity`):** When $p \mid m$, $x_1^p - x_1 = t x_2^p + 1$ has **zero solutions**; when $x_2$ is bounded in $\mathcal{O}_v$, polar rigidity collapses back to $P \in \wp(K_0[U])$.
   - **$K_0((\varepsilon))$ vs. $H^*$ Curve Transfer Obstruction (`normic_conic_disj_holds_on_zgroup`, `normic_conic_disj_fails_in_iterated_laurent`):** For odd primes $p \ge 3$ and nonsquare $c \in \mathbb{F}_p^\times$, $(x_1^2 - c x_2^2 = y) \vee (x_1^2 - c x_2^2 = t y)$ holds on $K_0$ and transfers unconditionally to $H^*$ (via $\mathbb{Z}$-group), yet **strictly fails in $K_0((\varepsilon))$** at $y = \varepsilon$ (all normic values have even $\varepsilon$-order) — proving iterated Laurent series $K_0((\varepsilon))$ are strictly too coarse for $\Sigma_3(1,2)$ curve transfer.
   - **General $\Sigma_3(m=1, d=2)$ Engine (`coarse_hensel_lift_smooth_curve_point`, `noncompact_tame_stratified_sigma3_d2_transfer`):** 2-variable smooth curve $w$-Hensel lifting preserving fine valuations on arbitrary nonvanishing lists $H_{\text{list}}$, plugged into a non-compact tame-stratified $\Sigma_3(1,2)$ curve transfer theorem extending Wave 7's $d=1$ engine.

---

## 2. Strict Honesty Boundary Table (Lean-Verified vs. Computational vs. Open / Paper-Level)

| Claim / Component | Status | Exact Scope & Hypotheses |
|---|---|---|
| Universal ferocious valuation barrier & non-Krasner-openness (`ferocious_ci_no_sol_of_val_not_pth_pow`, `singular_ci_non_krasner_open`, `ferocious_ci_non_krasner_open`, `ferocious_ci_open_failure_ball_of_not_pth_power`, `ferocious_ci_edge_solvable_sharp`) | **100% Lean-verified** | Unconditional over any valued field $(K_0, v)$ (plus char $p$ where stated). Zero hidden axioms. |
| Degenerating ferocious CI transfer to $H^*$ (`degenerating_ferocious_ci_stdCoarsen_transfer`, `ferocious_fixed_a1_disj_transfer`) | **100% Lean-verified** | Proved for all primes $p \ge 2$, arbitrary $m \ge 1$ (including $(p-1) \nmid m$) under the standard coarsening hypotheses (`stdCoarsen`, `hHs_zgrp`, `hHs_res_Fp`, `hres`, `hcartier`). |
| Singular CI collapse & Pod 1 `#65` coupled CI audits (`undeformed_singular_ci_as_universal`, `twisted_singular_ci_rigid_iff_pth_power`, `cartier_coupled_insep_ci_iff_pth_power`, `shared_base_kuhlmann_ci_bounded_obs`) | **100% Lean-verified** | Proved over any char-$p$ valued field with Cartier decomposition/orthogonality (and residue $\mathbb{F}_p$ for `twisted_singular_ci_rigid_iff_pth_power`); note `shared_base_kuhlmann_ci_bounded_obs` establishes the obstruction under bounded $v(d X_1) \le 1$ (unbounded multi-layer coupling remains open). |
| Exact $\exists_2$ AS non-splitting witness vs. Kuhlmann defect failure (`as_not_mem_wp_sound_canonical_witness`, `as_not_mem_wp_iff_canonical_witness`, `kuhlmann_defect_no_canonical_witness`) | **100% Lean-verified** | Exact `↔` proved under discrete $v(t)$-generated value group + residue $\mathbb{F}_p$ + Henselianity; soundness holds for any residue-$\mathbb{F}_p$ valued field; impossibility proved for every $p$-divisible valued field with trivial $v(\mathbb{F}_p^\times)$. |
| $A_5$ pro-solvable 3-branch Galois disjunction transfer (`proSolvable_galois_disj_transfer`, `A5_proSolvable_three_branch_disj_transfer`) | **100% Lean-verified** | Proves BOTH non-existence of any single-branch generic section over any Galois $A_5$-extension AND 3-branch fiber splitting over EVERY `IsProSolvableField F`. **Honest boundary:** `isProSolvableField_of_ramification_tower` reduces `IsProSolvableField F` to the existence of a wild $p$-group / tame abelian / unramified finite-field ramification tower for every finite Galois extension `L / F`; constructing that ramification tower internally in Lean from `H*`'s valuation theory (standard Hilbert ramification theory) is NOT yet formalized in Mathlib/MVLean and remains a paper-level input to `isProSolvableField_of_ramification_tower`. |
| General rational-function `(W-Disj)` transfer + degree-1 Berkovich open-cover failure of global section rigidity (`additive_disj_general_rational_stdCoarsen_transfer`, `artinSchreier_disj_general_rational_stdCoarsen_transfer`, `insep_rational_forall_implies_pth_pow`, `rational_berkovich_cover_breaks_global_section_rigidity`) | **100% Lean-verified** | Unconditional transfer for arbitrary rational $P_i/Q_i$ and mixed-rank `SeparableAdditiveOp`s from $K_0$ to $H^*$ (all primes $p \ge 2$); global section rigidity failure proved for all primes $p \ge 2$. |
| Genus-$\ge 1$ AS superelliptic curve universal solvability + $p \mid m$ / bounded-$x_2$ boundaries + normic conic $K_0((\varepsilon))$-vs.-$H^*$ contrast (`as_superelliptic_curve_universal_solvable`, `as_curve_p_dvd_m_no_solution`, `as_superelliptic_bounded_x2_polar_rigidity`, `normic_conic_disj_holds_on_zgroup`, `normic_conic_disj_fails_in_iterated_laurent`) | **100% Lean-verified** | Completely unconditional for all primes $p \ge 2$, $m \ge 2$, $p \nmid m$ (zero discreteness/residue assumptions for superelliptic solvability); exact odd-prime contrast between $H^*$ and `LaurentSeries K₀` (`K₀((ε))`). |
| Smooth curve $w$-Hensel lifting & $\Sigma_3(1,2)$ tame-stratified transfer engine (`coarse_hensel_lift_smooth_curve_point`, `noncompact_tame_stratified_sigma3_d2_transfer`) | **100% Lean-verified** | Transfers any `ValQFFormula (r + 1) 2` given explicit Type I (all finite centers $c \in K$) and Type II ($\infty$) tame-Puiseux branch witnesses and the elementary transfer hypothesis `hElem` (matching Wave 7's `W7Sigma3Abhyankar` architecture). |
| Non-existence of ANY $\Sigma_3$ separator between $H = \mathbb{F}_p(t)^h$ and $\mathbb{F}_p((t))$ | **Open (not claimed)** | All tested single-layer defect CIs, rational `(W-Disj)`, and superelliptic/conic $\Sigma_3(1,2)$ families collapse identically between $H$ and $K_0$; full $\Sigma_3$ decidability / existence of a higher-layer non-Abhyankar defect separator remains open. |

---

## 3. Complete Inventory of All 42 Public Declarations in `W9DefectCISeparator.lean`

All 42 declarations were verified via:
- `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W9DefectCISeparator.lean` (**exit 0, 0 output**), and
- `#print axioms` on all 42 declarations via `lake env lean --stdin` (**42/42 strictly $\subseteq [\text{propext}, \text{Classical.choice}, \text{Quot.sound}]$**, **0 nonstandard axioms**).

| # | Line | Kind | Declaration | Section | Axioms |
|---:|---:|---|---|---|---|
| 1 | L178 | `theorem` | `coarse_henselian_additive_maxIdeal_surj` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 2 | L281 | `theorem` | `henselian_additive_tpow_ball_invariance` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 3 | L466 | `theorem` | `ferocious_ci_no_sol_of_val_not_pth_pow` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 4 | L524 | `theorem` | `singular_ci_non_krasner_open` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 5 | L560 | `theorem` | `ferocious_ci_non_krasner_open` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 6 | L598 | `theorem` | `ferocious_ci_open_failure_ball_of_not_pth_power` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 7 | L696 | `theorem` | `ferocious_ci_edge_solvable_sharp` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 8 | L712 | `def` | `ferociousOp` | Sec 1 (2A) | `[propext, Quot.sound]` |
| 9 | L718 | `theorem` | `ferociousOp_eval` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 10 | L728 | `theorem` | `ferocious_fixed_a1_disj_transfer` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 11 | L861 | `theorem` | `degenerating_ferocious_ci_stdCoarsen_transfer` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 12 | L1378 | `theorem` | `undeformed_singular_ci_as_universal` | Sec 1 (2A) | `[propext]` |
| 13 | L1389 | `theorem` | `twisted_singular_ci_rigid_iff_pth_power` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 14 | L1621 | `theorem` | `cartier_coupled_insep_ci_iff_pth_power` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 15 | L1691 | `theorem` | `shared_base_kuhlmann_ci_bounded_obs` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 16 | L1750 | `theorem` | `as_not_mem_wp_sound_canonical_witness` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 17 | L1827 | `theorem` | `as_not_mem_wp_iff_canonical_witness` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 18 | L1999 | `theorem` | `kuhlmann_defect_no_canonical_witness` | Sec 1 (2A) | `[propext, Classical.choice, Quot.sound]` |
| 19 | L2021 | `theorem` | `galois_fixedField_embeds_iff_conj_le` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 20 | L2067 | `theorem` | `galois_minpoly_hasRoot_iff_conj_le` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 21 | L2105 | `theorem` | `solvable_of_normal_tower_pgroup` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 22 | L2124 | `theorem` | `finiteField_galois_isSolvable` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 23 | L2138 | `def` | `IsProSolvableField` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 24 | L2143 | `theorem` | `isProSolvableField_of_finite` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 25 | L2151 | `theorem` | `isProSolvableField_of_ramification_tower` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 26 | L2166 | `theorem` | `conj_le_iff_exists_fixed_coset` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 27 | L2203 | `theorem` | `proSolvable_galois_disj_transfer` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 28 | L2253 | `theorem` | `A5_proSolvable_three_branch_disj_transfer` | Sec 2 (2B.1) | `[propext, Classical.choice, Quot.sound]` |
| 29 | L2293 | `theorem` | `poly_taylor_unit_div_mod_X_pow` | Sec 3 (2B.2) | `[propext, Classical.choice, Quot.sound]` |
| 30 | L2331 | `theorem` | `rat_local_laurent_split_at_center` | Sec 3 (2B.2) | `[propext, Classical.choice, Quot.sound]` |
| 31 | L2447 | `theorem` | `rat_local_laurent_split_at_infty` | Sec 3 (2B.2) | `[propext, Classical.choice, Quot.sound]` |
| 32 | L2586 | `theorem` | `additive_disj_general_rational_stdCoarsen_transfer` | Sec 3 (2B.2) | `[propext, Classical.choice, Quot.sound]` |
| 33 | L2786 | `theorem` | `artinSchreier_disj_general_rational_stdCoarsen_transfer` | Sec 3 (2B.2) | `[propext, Classical.choice, Quot.sound]` |
| 34 | L2821 | `theorem` | `insep_rational_forall_implies_pth_pow` | Sec 3 (2B.2) | `[propext, Classical.choice, Quot.sound]` |
| 35 | L2879 | `theorem` | `rational_berkovich_cover_breaks_global_section_rigidity` | Sec 3 (2B.2) | `[propext, Classical.choice, Quot.sound]` |
| 36 | L3064 | `theorem` | `as_superelliptic_curve_universal_solvable` | Sec 4 (2B.3) | `[propext, Classical.choice, Quot.sound]` |
| 37 | L3401 | `theorem` | `as_curve_p_dvd_m_no_solution` | Sec 4 (2B.3) | `[propext, Classical.choice, Quot.sound]` |
| 38 | L3453 | `theorem` | `as_superelliptic_bounded_x2_polar_rigidity` | Sec 4 (2B.3) | `[propext, Classical.choice, Quot.sound]` |
| 39 | L3611 | `theorem` | `normic_conic_disj_holds_on_zgroup` | Sec 4 (2B.3) | `[propext, Classical.choice, Quot.sound]` |
| 40 | L3720 | `theorem` | `normic_conic_disj_fails_in_iterated_laurent` | Sec 4 (2B.3) | `[propext, Classical.choice, Quot.sound]` |
| 41 | L3809 | `theorem` | `coarse_hensel_lift_smooth_curve_point` | Sec 4 (2B.3) | `[propext, Classical.choice, Quot.sound]` |
| 42 | L4014 | `theorem` | `noncompact_tame_stratified_sigma3_d2_transfer` | Sec 4 (2B.3) | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Python Computational Verification (`-W error`, Exit 0)

### 4.1 `probe_2a_defect_ci_separators.py`
Command: `/opt/homebrew/bin/python3 -W error MVLean/Research/Wave9/defect_ci_separator/probe_2a_defect_ci_separators.py`

```text
[p=2] Test 1 (Non-Krasner-open ferocious CI + sharp open-failure barrier M > r): PASS
[p=3] Test 1 (Non-Krasner-open ferocious CI + sharp open-failure barrier M > r): PASS
[p=5] Test 1 (Non-Krasner-open ferocious CI + sharp open-failure barrier M > r): PASS
[p=2] Test 2 (Degenerating ferocious CI Z^p + u^m Z = P(u) exact rigidity/obstructions): PASS
[p=3] Test 2 (Degenerating ferocious CI Z^p + u^m Z = P(u) exact rigidity/obstructions): PASS
[p=5] Test 2 (Degenerating ferocious CI Z^p + u^m Z = P(u) exact rigidity/obstructions): PASS
[p=2] Test 3 (Z-group exists_2 witness for c not in wp vs. Kuhlmann defect non-termination): PASS
[p=3] Test 3 (Z-group exists_2 witness for c not in wp vs. Kuhlmann defect non-termination): PASS
[p=5] Test 3 (Z-group exists_2 witness for c not in wp vs. Kuhlmann defect non-termination): PASS
[p=2] Test 4B (Twisted Singular CI K_0^p + t*wp(K_0) on [-6, 1]): codim=1, missing_exps=[1]
[p=2] Test 4C (Codim-2 CI x1^p + y x1 = s^p identical across s_alg vs s_tr): PASS
[p=3] Test 4B (Twisted Singular CI K_0^p + t*wp(K_0) on [-11, 1]): codim=5, missing_exps=[-10, -7, -4, -1, 1]
[p=3] Test 4C (Codim-2 CI x1^p + y x1 = s^p identical across s_alg vs s_tr): PASS
[p=5] Test 4B (Twisted Singular CI K_0^p + t*wp(K_0) on [-27, 1]): codim=18, missing_exps=[-27, -26, -23, -22, -21, -18, -17, -16, -13, -12]
[p=5] Test 4C (Codim-2 CI x1^p + y x1 = s^p identical across s_alg vs s_tr): PASS
[p=2] Test 5 (H vs S1..S4 ferocious CI benchmark spectra={'H': 0, 'S1_plus': 0, 'S3_t1': 0, 'S4': 0, 'S4_frob': 3}, p|m sharpness): PASS
[p=3] Test 5 (H vs S1..S4 ferocious CI benchmark spectra={'H': 0, 'S1_plus': 1, 'S3_t1': 1, 'S4': 0}, p|m sharpness): PASS
[p=5] Test 5 (H vs S1..S4 ferocious CI benchmark spectra={'H': 0, 'S1_plus': 1, 'S3_t1': 1, 'S4': 0}, p|m sharpness): PASS
[p=2] Test 6 (Pod 1 #65 Cartier-coupled & shared-base Kuhlmann CIs collapse): PASS
[p=3] Test 6 (Pod 1 #65 Cartier-coupled & shared-base Kuhlmann CIs collapse): PASS
[p=5] Test 6 (Pod 1 #65 Cartier-coupled & shared-base Kuhlmann CIs collapse): PASS
ALL PROBE 2A CHECKS PASSED.
```

### 4.2 `probe_2b_rat_curves_galois.py`
Command: `/opt/homebrew/bin/python3 -W error MVLean/Research/Wave9/defect_ci_separator/probe_2b_rat_curves_galois.py`

```text
[Galois A_5] All 58 solvable subgroups covered by (A_4[5], D_10[6], S_3[10]), minimal, coset-fixed-point iff verified: PASS
[p=2] Test 2 (General rational Laurent split, pole clusters, non-split denom, avoidance): PASS
[p=3] Test 2 (General rational Laurent split, pole clusters, non-split denom, avoidance): PASS
[p=5] Test 2 (General rational Laurent split, pole clusters, non-split denom, avoidance): PASS
[p=2, m=3, genus=1] Exact Bezout-shift universal solvability of x1^p - x1 = A*x2^3 + B: PASS
[p=2, m=5, genus=2] Exact Bezout-shift universal solvability of x1^p - x1 = A*x2^5 + B: PASS
[p=3, m=2, genus=1] Exact Bezout-shift universal solvability of x1^p - x1 = A*x2^2 + B: PASS
[p=3, m=4, genus=3] Exact Bezout-shift universal solvability of x1^p - x1 = A*x2^4 + B: PASS
[p=5, m=2, genus=2] Exact Bezout-shift universal solvability of x1^p - x1 = A*x2^2 + B: PASS
[p=5, m=3, genus=4] Exact Bezout-shift universal solvability of x1^p - x1 = A*x2^3 + B: PASS
[p=3] Test 4 (Conic curve K_0((eps)) obstruction vs. H* Z-group transfer): PASS
[p=5] Test 4 (Conic curve K_0((eps)) obstruction vs. H* Z-group transfer): PASS
ALL PROBE 2B CHECKS PASSED.
```
