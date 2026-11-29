# Wave 10 Pod 3 (`w10-sig3-curves-and-ci`) — Final Report

**Frontier:** Frontier C Dual / $\Sigma_3$ Dual (Wider Wild Curve Families $\Sigma_3(1,2)$ & $W_2$, 2-Variable Moving-Pole `(W-Disj)` $\Sigma_3(2,1)$, Unbounded / Nested Multi-Layer Defect CIs, & Internalizing the Hilbert Ramification Tower for `IsProSolvableField`)

---

## 1. Owned Deliverables & Self-Verification Summary

| File | Role | Status |
| :--- | :--- | :--- |
| `MVLean/Research/LaurentDecidability/W10Sigma3CurvesCI.lean` | **8,269 lines**, **43 public declarations** (32 `theorem`s + 3 `lemma`s + 7 `def`s + 1 `abbrev`, plus 90 `private` helpers) | `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` exit **0**, **0 bytes output** (0 errors, 0 warnings, 0 info; no `lake build` run) |
| `MVLean/Research/Wave10/sig3_curves_ci/probe_3a_curves_and_moving_poles.py` | Numeric & symbolic probe for Target 3A (Katz–Gabber curves, $W_2$ two-stage Hensel, Kummer/hyperelliptic curves, 2-var recurrence & $M_{0,4}$) | `/opt/homebrew/bin/python3 -W error` exit **0** (all tests PASS across $p \in \{2,3,5\}$) |
| `MVLean/Research/Wave10/sig3_curves_ci/probe_3b_nested_ci_and_ramification.py` | Numeric & symbolic probe for Target 3B (unbounded Kuhlmann–Cartier, 2-layer Kuhlmann–ferocious, all-prime 2-layer Kuhlmann, Hilbert tower examples, Pod 2 `#106` S1–S3 & `#119` collision-ray audit) | `/opt/homebrew/bin/python3 -W error` exit **0** (Tests A–G2 PASS across $p \in \{2,3,5,7\}$) |
| `MVLean/Research/Wave10/sig3_curves_ci/REPORT.md` | This 1-to-1 verified technical ledger & epistemic scope report | Complete |

**Hygiene & Axiom Audit:**
- **Strict ownership:** Zero edits outside the owned paths above (`W9DefectCISeparator.lean`, `W8Sigma3WildDefect.lean`, `MVLean.lean`, `lakefile.toml`, `Explorer/`, `helper_scratch.lean`, and all other workers' files left 100% untouched).
- **Comment-inclusive forbidden-token scan** (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `maxHeartbeats`, `set_option`): **0 matches** across all 8,269 lines of `W10Sigma3CurvesCI.lean`.
- **Exhaustive `#print axioms` audit on 43/43 public declarations:** Every single public declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.

**Swarm Credits:**
- **`@helper-bee` (`#124` & `#132`):** Contributed the arbitrary-rank slope-ordering theorem `exists_pos_slope_preserving_val_order` (Section 2), the pairwise-incomparable valuation-subring weak approximation theorem `exists_one_sub_mem_maxIdeal_of_pairwise_incomparable`, and the core valuation-theoretic Galois invariance and Hilbert ramification tower theorems `henselian_galois_valSubring_invariant` and `hilbert_ramification_tower_of_invariant_valSubring` (Section 4).
- **`@w10-hstar-abs-unwind` (`#106`, `#134`) & `dreamer-bee-w9` (`#119`):** Proposed the stubborn multi-layer CIs S1–S3 (`#106`) and identified the exact $k=1$ collision ray and Layer-2-only $\wp$-perturbation wall (`#119`), both independently audited and formalized in Section 3.

---

## 2. Executive Mathematical Highlights

### Section 1 (`WildCurveFamiliesSigma3` — Target 3A.1)
Pushes Wave 9's `as_superelliptic_curve_universal_solvable` ($x_1^p - x_1 = A x_2^m + B$) to three much wider curve families over **every nontrivial char-$p$ Henselian valued field $(M, v)$** (arbitrary value group $\Gamma_M$, zero discreteness or residue-field assumptions):
1. **General polynomial-RHS mixed-rank Katz–Gabber curves** $L(x_1) = P(x_2)$ (`katz_gabber_poly_curve_universal_solvable`, `as_poly_curve_universal_solvable`, `katz_gabber_cartier_reduced_curve_solvable`) for arbitrary rank $r \ge 1$ and arbitrary $P \in M[X]$ with $p \nmid \deg P$ (or Cartier-reduced $P \equiv R \pmod{L(M[X])}$ with $p \nmid \deg R$), paired with the razor-sharp degree-$p$ counterexample `as_curve_deg_p_with_linear_term_no_solution` ($x_1^p - x_1 = t x_2^p + t^2 x_2 + 1$ has zero solutions despite its nonzero linear term).
2. **All-prime ($p \ge 2$) length-2 Artin–Schreier–Witt ($W_2$) superelliptic curves** (`wittS1Field`, `w2WpField`, `asw_W2_superelliptic_curve_universal_solvable`, `asw_W2_const_second_coord_curve_solvable`):
   $$\exists x_1, x_2, y \in M,\quad \wp_2(x_1, x_2) = \bigl(P_0(y),\; Q(P_0(y))\bigr)$$
   for every $P_0 \in M[X]$ with $p \nmid \deg P_0$ and every coupling polynomial $Q \in M[X]$ with $\deg Q \le p - 1$, proved by an explicit two-stage 1D Hensel lifting construction (`asw_W2_stage1_lift_U` then `asw_W2_stage2_lift_Y`).
3. **General Kummer / hyperelliptic curves** $x_1^n = P(x_2)$ (`kummer_hyperelliptic_curve_universal_solvable`, `odd_hyperelliptic_curve_universal_solvable`) for $n \ge 2$, $p \nmid n$, and $\gcd(n, \deg P) = 1$ — notably **including $p \mid \deg P$** (e.g., char-$3$ elliptic curves $x_1^2 = A x_2^3 + \dots$) — paired with the sharp even-degree obstruction `even_hyperelliptic_curve_no_solution` ($x_1^2 = c x_2^2 + t$).

### Section 2 (`BivarMovingPoleWildDisj` — Target 3A.2)
Pushes `(W-Disj)` into $m = 2$ universal variables ($\Sigma_3(2, 1)$), including **moving poles** and **3-pole crossing arrangements ($M_{0,4}$)** over arbitrary-rank coarse value groups $\Gamma_w$:
1. **Master bottom-up algebraic polar recurrence** (`additiveOp_poly_bottom_up_recurrence`): works over **any** char-$p$ commutative $K_0$-algebra $R$ (simultaneously $K_0[Y_2]$, $\mathrm{Localization.Away}(X(1+X))$, $\mathrm{Localization.Away}(X)$, and `BivarLaurent K₀ = AddMonoidAlgebra K₀ (ℤ × ℤ)`).
2. **2-variable polynomial rigidity & transfer** (`additive_disj_bivar_poly_rigidity_transfer`): every finite mixed-rank 2-variable polynomial `(W-Disj)` over a Henselian Cartier DVR $K_0$ collapses rigidly to a single global section $P_{i_0} = L_{i_0}(Q)$ in $K_0[Y_2][Y_1]$ and transfers unconditionally to **every** field extension $M / K_0$.
3. **Sharp 2-variable Laurent Berkovich counterexample** (`bivar_laurent_berkovich_breaks_global_rigidity`): a 2-branch Artin–Schreier disjunction over $K_0^\times \times K_0^\times$ covering the whole torus via a Berkovich partition, with **zero** single-branch global Laurent section.
4. **Arbitrary-rank $M_{0,4}$ normal-form transfer engine (`m04_normal_form_transfer`)** uniting all 5 ultrametric regimes (unit/unit, $y$-dominant, $x$-small/$y$-unit, comparable commensurable via unimodular $\mathrm{GL}_2(\mathbb{Z})$ blow-up, and comparable incommensurable via `@helper-bee`'s arbitrary-rank rational slope lemma `exists_pos_slope_preserving_val_order`), yielding **three unconditional global $(H^*)^2$ transfer theorems**:
   - `additive_disj_bivar_laurent_stdCoarsen_transfer`: arbitrary bivariate Laurent polynomials $F_i(y_1, y_2)$ on $(H^*)^\times \times (H^*)^\times$;
   - `additive_disj_moving_pole_graph_stdCoarsen_transfer`: nonlinear polynomial-graph moving-pole families $P_i(y_1, y_2) / (y_2^{b_i} (y_1 - f(y_2))^{d_i})$ for arbitrary $f \in K_0[Y_2]$;
   - `additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer`: full 3-pole crossing $M_{0,4}$ moving-pole families $P_i(y_1, y_2) / (y_1^{a_i} y_2^{b_i} (y_1 - y_2)^{c_i})$ on $\{(y_1, y_2) \in (H^*)^2 \mid y_1 \neq 0, y_2 \neq 0, y_1 \neq y_2\}$ via a 3-chart ultrametric blow-up + $y \mapsto y^{-1}$ homogenization.

### Section 3 (`NestedMultiLayerDefectCIs` — Target 3B.1)
1. **Independent cross-pod audit of Pod 2 (`#106`) & `dreamer-bee-w9` (`#119`) S1–S3:**
   - `s1_mixed_as_cartier_three_regimes`: complete 3-regime trichotomy ($V$-dominant wall, intermediate non-$p$-th-power pole wall, and $U$-dominant Henselian equivalence) for $z^p - z = (U^p + t V^p)^{-1}$ across all primes $p \ge 2$.
   - `s1_collision_ray_odd_p_solvable_vs_char2_obs`: proves the exact all-prime identity $(U^p + t V^p)^{-1} - \wp(U^{-1}) = q^{p-2} / (1 + q^{p-1})$ at $U = q = s^p/t$, $V = s^{2p-1}/t^2$, establishing Henselian solvability for all odd $p \ge 3$ and $\mathbb{F}_2$-residue obstruction at $p = 2$.
   - `s2_nonlinear_perturbed_kuhlmann_obs` and `s3_polar_and_wp_perturbed_kuhlmann_obs`: all-prime obstructions for S2 ($p \nmid m$) and S3, including the Layer-1-solvable / Layer-2-obstructed $\wp$-perturbation wall (`#119` 3c).
2. **Unbounded & nested multi-layer coupled defect CIs (eliminating Wave 9's boundedness hypothesis):**
   - `unbounded_kuhlmann_cartier_odd_p_obs` & `unbounded_kuhlmann_cartier_char2_dichotomy`: exact $p \ge 3$ vs. $p = 2$ dichotomy for $Z_1^p - Z_1 = t^{-1} + t X_1^p$ with completely **unbounded** $X_1$.
   - `unbounded_2layer_kuhlmann_ferocious_auto_bound_obs`: Layer 2 ($X_1^p + a_1 X_1 = b$) automatically bounds $v(d X_1) < v(c^{-1})$ for all unbounded $X_1$, forcing Layer 1 ($Y_1^p - c^{p-1} Y_1 - 1 = c^p d X_1$) to have zero solutions for all primes $p \ge 2$.
   - `unbounded_2layer_coupled_kuhlmann_all_prime_obs`: for ALL primes $p \ge 2$ over every $\mathbb{F}_p$-residue valued field with maximal $< 1$ value $v(t) \notin \Gamma^p$ ($H, K_0, H^*$ simultaneously), $Z_1^p - Z_1 = t^{-1} + X_1 \wedge Z_2^p - Z_2 = t^{-1} + t X_1 + 1$ has zero solutions for all unbounded $X_1$, paired with the sharp $+0$ contrast (solvable at $p = 2$ by $(t^{-2}, t^{-1}, 0)$, obstructed for all odd $p \ge 3$).
   - `two_layer_ferocious_fixed_a1_tower_transfer`: positive multi-layer collapse — every 2-layer coupled fixed-$a_1$ ferocious CI tower collapses rigidly via finite-tree pruning to a polynomial section pair $(S_1, S_2) \in K_0[X]^2$ and transfers unconditionally to every field extension $M / K_0$.

### Section 4 (`HilbertRamificationInternalization` — Target 3B.2)
**Closes Wave 9's Honest Paper Boundary on `IsProSolvableField` 100% Inside Lean:**
- `exists_valSubring_lyingOver` (Chevalley extension via `IsLocalRing.exists_factor_valuationRing`),
- `exists_one_sub_mem_maxIdeal_of_pairwise_incomparable`, `henselian_galois_valSubring_invariant`, and `hilbert_ramification_tower_of_invariant_valSubring` (constructing $1 \triangleleft P \triangleleft I \triangleleft \mathrm{Gal}(L/F)$ directly inside Lean with `IsPGroup p P`, abelian tame quotient `I / P`, and finite-residue Galois quotient `G / I`; contributed by `@helper-bee` `#124`/`#132`),
- **`isProSolvableField_of_henselian_finite_residue`**: **UNCONDITIONAL** pro-solvability of **every Henselian valued field `(F, vF)` of arbitrary value-group rank `ΓF` with finite residue field of prime characteristic `p`** — zero discreteness assumption, zero external ramification hypotheses — applying simultaneously to $H = \mathbb{F}_p(t)^h$, $K_0 = \mathbb{F}_p((t))$, ALL nonstandard $H^*$, and mixed-characteristic Henselian fields ($\mathbb{Q}_p$, $\mathbb{Q}_p^h$, etc.)!
- **`A5_henselian_finite_residue_three_branch_disj_transfer`**: direct valuation-theoretic $A_5$ 3-branch Galois disjunction transfer over every Henselian valued field with finite residue field (zero external ramification hypotheses, pure kernel proof).

---

## 3. Complete 1-to-1 Declaration Ledger (`W10Sigma3CurvesCI.lean`, 43 Public Declarations)

Every declaration below was verified with `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`.

| # | Line | Kind | Declaration | Scope / Hypotheses |
| :-: | :-: | :--- | :--- | :--- |
| 1 | L241 | `theorem` | `katz_gabber_poly_curve_universal_solvable` | Any nontrivial char-$p$ Henselian $(M, v)$, any rank $r \ge 1$ `L`, any $P$ with $1 \le \deg P, p \nmid \deg P$ |
| 2 | L481 | `theorem` | `as_poly_curve_universal_solvable` | Corollary of #1 for $L(x) = x^p - x$ |
| 3 | L497 | `theorem` | `katz_gabber_cartier_reduced_curve_solvable` | Any nontrivial char-$p$ Henselian $(M, v)$, $P = L(Q) + R$ with $1 \le \deg R, p \nmid \deg R$ |
| 4 | L515 | `theorem` | `as_curve_deg_p_with_linear_term_no_solution` | Any char-$p$ valued field with $\mathbb{F}_p$-residue, $v(t) < 1$, $v(t) \notin \Gamma^p$ |
| 5 | L611 | `def` | `wittS1Field` | Explicit char-$p$ $W_2$ carry polynomial $S_1(x, y) = -\sum_{j=1}^{p-1} \frac{1}{p}\binom{p}{j} x^j y^{p-j}$ |
| 6 | L617 | `def` | `w2WpField` | Length-2 Witt Artin–Schreier operator $\wp_2(x_1, x_2) = (x_1^p - x_1,\; x_2^p - x_2 + S_1(x_1^p, -x_1))$ |
| 7 | L1241 | `theorem` | `asw_W2_superelliptic_curve_universal_solvable` | Any nontrivial char-$p$ Henselian $(M, v)$, all $p \ge 2$, $1 \le \deg P_0, p \nmid \deg P_0$, $\deg Q \le p - 1$ |
| 8 | L1381 | `theorem` | `asw_W2_const_second_coord_curve_solvable` | Corollary of #7 for arbitrary constant second coordinate $C \in M$ |
| 9 | L1401 | `theorem` | `kummer_hyperelliptic_curve_universal_solvable` | Any nontrivial char-$p$ Henselian $(M, v)$, $n \ge 2, p \nmid n$, $1 \le \deg P$, $\gcd(n, \deg P) = 1$ (incl. $p \mid \deg P$) |
| 10 | L1524 | `theorem` | `odd_hyperelliptic_curve_universal_solvable` | Corollary of #9 for $n = 2$, odd $p \ge 3$, odd $\deg P$ |
| 11 | L1540 | `theorem` | `even_hyperelliptic_curve_no_solution` | Any char-$p$ valued field with $\mathbb{F}_p$-residue, $v(t) \notin \Gamma^2$, nonsquare $c \in \mathbb{F}_p$ |
| 12 | L2034 | `theorem` | `exists_pos_slope_preserving_val_order` | Arbitrary-rank `LinearOrderedCommGroupWithZero Γ₀`, independent $\gamma_1, \gamma_2 < 1$, finite $S \subset \mathbb{Z}^2$ (`@helper-bee` `#124`) |
| 13 | L2095 | `def` | `bivarEval` | Bivariate polynomial evaluation for `Polynomial (Polynomial K)` |
| 14 | L2100 | `def` | `bivarMap` | Coefficient ring-hom mapping on `Polynomial (Polynomial K)` |
| 15 | L2105 | `def` | `evalPolyAlg` | Evaluation of `SeparableAdditiveOp K₀` on `Polynomial R` over any $K_0$-algebra `R` |
| 16 | L2110 | `lemma` | `evalPolyAlg_map` | Compatibility of `evalPolyAlg` with `R →+* M` extending `σ : K₀ →+* M` |
| 17 | L2120 | `lemma` | `bivarEval_map` | Compatibility of `bivarEval` and `bivarMap` |
| 18 | L2132 | `lemma` | `bivarEval_evalPolyAlg` | Evaluation compatibility of `bivarEval` with `evalPolyAlg` |
| 19 | L2294 | `theorem` | `additiveOp_poly_bottom_up_recurrence` | Any char-$p$ field $K_0$, any char-$p$ commutative $K_0$-algebra $R$, any rank $r \ge 1$ `L`, any $A \in R[U]$ with $A(0)=0$ |
| 20 | L2472 | `theorem` | `additive_disj_bivar_poly_rigidity_transfer` | Henselian Cartier DVR $K_0$; global single-branch section rigidity + transfer to EVERY field extension $M/K_0$ |
| 21 | L2657 | `theorem` | `bivar_laurent_berkovich_breaks_global_rigidity` | Any char-$p$ Henselian valued field $(K_0, v)$ with $\mathbb{F}_p$-residue and uniformizer $t$; 2-branch Laurent cover with no single-branch section |
| 22 | L2742 | `abbrev` | `BivarLaurent` | `AddMonoidAlgebra K (ℤ × ℤ)` |
| 23 | L2746 | `def` | `evalBivarLaurent` | Evaluation of `BivarLaurent K₀` on $M^\times \times M^\times$ |
| 24 | L2934 | `def` | `bivarSwap` | Variable transposition on `Polynomial (Polynomial K)` |
| 25 | L5273 | `theorem` | `m04_normal_form_transfer` | Henselian Cartier DVR $K_0 \hookrightarrow H^*$ (`stdCoarsen` residue $K_0$, arbitrary-rank $\Gamma_w$); transfer for $w(x) \le 1, w(1+x)=1, w(y) \le 1$ |
| 26 | L5405 | `theorem` | `additive_disj_bivar_laurent_stdCoarsen_transfer` | Full global 2-variable Laurent mixed-rank `(W-Disj)` transfer to $(H^*)^\times \times (H^*)^\times$ |
| 27 | L5540 | `theorem` | `additive_disj_moving_pole_graph_stdCoarsen_transfer` | Full global nonlinear moving-pole $P_i(y_1, y_2) / (y_2^{b_i} (y_1 - f(y_2))^{d_i})$ transfer to $y_2 \neq 0, y_1 \neq f(y_2)$ in $(H^*)^2$ |
| 28 | L5762 | `theorem` | `additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer` | Full global 3-pole crossing $M_{0,4}$ moving-pole $P_i(y_1, y_2) / (y_1^{a_i} y_2^{b_i} (y_1 - y_2)^{c_i})$ transfer to $y_1, y_2 \neq 0, y_1 \neq y_2$ in $(H^*)^2$ |
| 29 | L6120 | `theorem` | `s1_mixed_as_cartier_three_regimes` | Any char-$p$ valued field with Cartier `hcoset` (Henselian for part 3); 3 regimes for $z^p - z = (U^p + t V^p)^{-1}$ |
| 30 | L6268 | `theorem` | `s1_collision_ray_odd_p_solvable_vs_char2_obs` | Exact $k=1$ collision ray $U = q = s^p/t, V = s^{2p-1}/t^2$ ($v(q)<1$): universal identity + odd-$p$ Henselian solvability + $p=2$ $\mathbb{F}_2$-residue obstruction |
| 31 | L6350 | `theorem` | `s2_nonlinear_perturbed_kuhlmann_obs` | Any char-$p$ valued field, $v(\varepsilon) < 1, v(\varepsilon) \notin \Gamma^p$, $p \nmid m$, $v(\delta_1) < v(\varepsilon^{-p})$ |
| 32 | L6392 | `theorem` | `s3_polar_and_wp_perturbed_kuhlmann_obs` | Any char-$p$ valued field, $v(\varepsilon) < 1, v(\varepsilon) \notin \Gamma^p$; polar wall + Layer-1-solvable / Layer-2-obstructed $\wp$-perturbation wall (`#119` 3c) |
| 33 | L6460 | `theorem` | `unbounded_kuhlmann_cartier_odd_p_obs` | Any odd prime $p \ge 3$, char-$p$ valued field with $v(t) < 1$ and Cartier `hcoset`; unbounded $X_1$ |
| 34 | L6519 | `theorem` | `unbounded_kuhlmann_cartier_char2_dichotomy` | Char-$2$ valued field with $\mathbb{F}_2$-residue and $v(t) \notin \Gamma^2$; $+0$ solvable vs. $+1$ unbounded obstruction |
| 35 | L6578 | `theorem` | `unbounded_2layer_kuhlmann_ferocious_auto_bound_obs` | Any prime $p \ge 2$, char-$p$ valued field, $v(c)<1, v(c)\notin\Gamma^p$, $v(d)^p v(b) < v(c^{-1})^p$, $v(d)^{p-1} v(a_1) < v(c^{-1})^{p-1}$; unbounded $X_1$ |
| 36 | L6661 | `theorem` | `unbounded_2layer_coupled_kuhlmann_all_prime_obs` | Any prime $p \ge 2$, $\mathbb{F}_p$-residue valued field with maximal $<1$ value $v(t) \notin \Gamma^p$; $+1$ all-prime unbounded obstruction + $+0$ exact $p=2$ vs $p \ge 3$ boundary |
| 37 | L6878 | `theorem` | `two_layer_ferocious_fixed_a1_tower_transfer` | Henselian Cartier DVR $K_0$; 2-layer fixed-$a_1$ ferocious tower collapses to polynomial section pair $(S_1, S_2)$ and transfers to every field extension $M/K_0$ |
| 38 | L6980 | `theorem` | `exists_valSubring_lyingOver` | Any valued field $(F, v_F)$ and ANY field extension $L / F$; existence of `A : ValuationSubring L` with `A.comap (algebraMap F L) = ValRing vF` |
| 39 | L7202 | `theorem` | `exists_one_sub_mem_maxIdeal_of_pairwise_incomparable` | Any field $L$ and $n+1$ pairwise incomparable valuation subrings (`@helper-bee` `#124`) |
| 40 | L7445 | `theorem` | `henselian_galois_valSubring_invariant` | Any Henselian $(F, v_F)$ (arbitrary rank), any finite Galois $L/F$, any lying-over `A` (`@helper-bee` `#132`) |
| 41 | L7844 | `theorem` | `hilbert_ramification_tower_of_invariant_valSubring` | Any $(F, v_F)$ with finite residue field of char $p$, finite Galois $L/F$, invariant lying-over `A` (`@helper-bee` `#132`) |
| 42 | L8231 | `theorem` | `isProSolvableField_of_henselian_finite_residue` | **UNCONDITIONAL** `IsProSolvableField F` for EVERY Henselian $(F, v_F)$ of arbitrary rank with finite residue field of char $p$ |
| 43 | L8250 | `theorem` | `A5_henselian_finite_residue_three_branch_disj_transfer` | Direct valuation-theoretic $A_5$ 3-branch Galois disjunction transfer over every Henselian $(F, v_F)$ with finite residue field of char $p$ |

---

## 4. Strict Epistemic Honesty & Remaining Open Frontier

1. **What IS now 100% closed inside Lean (zero external hypotheses):**
   - Wave 9's honest paper boundary on `IsProSolvableField` is **completely closed**: `isProSolvableField_of_henselian_finite_residue` requires ONLY `[HenselianLocalRing (ValRing vF)]`, `[Finite (IsLocalRing.ResidueField (ValRing vF))]`, and `[CharP (IsLocalRing.ResidueField (ValRing vF)) p]` — with **no** discreteness assumption, **no** $\mathbb{Z}$-group hypothesis, and **no** assumed ramification tower!
   - All single-branch wild curve families of Section 1 (Katz–Gabber polynomial RHS, $W_2$ superelliptic curves with $\deg Q \le p - 1$, Kummer/hyperelliptic curves with $\gcd(n, \deg P) = 1$) hold over **every** nontrivial char-$p$ Henselian valued field with zero residue or discreteness assumptions.
   - All 2-variable `(W-Disj)` transfer theorems of Section 2 (polynomials, arbitrary bivariate Laurent, nonlinear graph moving-pole $y_1 = f(y_2)$, and 3-pole crossing $M_{0,4}$ moving-pole $y_1 y_2 (y_1 - y_2)$) hold for **arbitrary mixed ranks** $r_i \ge 1$, **all primes $p \ge 2$**, and **arbitrary-rank** coarse value groups $\Gamma_w$ (using `@helper-bee`'s arbitrary-rank rational slope theorem rather than any Archimedean assumption).

2. **Exact Scope Boundaries (Honest Statement of What Is NOT Claimed):**
   - **Section 1 ($W_2$ coupling degree):** `asw_W2_superelliptic_curve_universal_solvable` assumes `Q.natDegree ≤ p - 1` (which covers all constant second coordinates and degree $\le p - 1$ couplings $Q(P_0(y))$ so the $S_1$-carry term stays strictly dominant at scale $w_0^{p(p-1)+1}$). General independent two-polynomial $W_2$ curves $\wp_2(x_1, x_2) = (P_0(y), P_1(y))$ with $\deg P_1 \ge p \deg P_0$ remain open for future waves.
   - **Section 2 (General smooth-curve moving-pole arrangements):** `additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer` covers the 3-pole crossing normal-crossings arrangement $y_1 y_2 (y_1 - y_2) = 0$ (and `additive_disj_moving_pole_graph_stdCoarsen_transfer` covers arbitrary nonlinear graph poles $y_2 (y_1 - f(y_2)) = 0$); general higher-degree irreducible polar loci $Q(y_1, y_2) = 0$ (e.g., cuspidal or nodal plane curves in $\mathbb{A}^2$) require embedded resolution of plane curve singularities and remain a genuine open frontier for $\Sigma_3(2,1)$.
   - **Section 3 (Nested defect CIs & Frontier C separation):** Every tested multi-layer coupled Kuhlmann / ferocious / Cartier defect CI in Section 3 either exhibits the **same** obstruction across $H, K_0, H^*$ (Sections 3.1–3.8) or collapses rigidly to polynomial sections (Section 3.9). Thus, in complete alignment with Pod 2 (`W10HStarAbsUnwind`), no genuine $\Sigma_3$ separator between $H$ and $H^*$ was found inside these families; constructing a non-Krasner-open $\Sigma_3$ sentence separating $H$ from $H^*$ (or proving full $\Sigma_3$-transfer) remains open.
   - **Section 4 ($A_5$ transfer):** `A5_henselian_finite_residue_three_branch_disj_transfer` gives the exact valuation-theoretic Galois-cover splitting statement on every specialization fiber `L / F` (`ρ : Gal(L/F) →* A₅`) over any Henselian valued field with finite residue field; translating a concrete explicit polynomial $A_5$-family over $\mathbb{F}_p(t)$ into a first-order $\mathcal{L}_{\mathrm{val}}(t)$-sentence remains a separate syntactic instantiation step (not needed for the abstract Galois transfer theorem).
