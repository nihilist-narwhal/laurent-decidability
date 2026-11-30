# Wave 11 Pod 1 (`w11-bivar-curve-res`) — Final Report

**Frontier:** Frontier B — **Mini-North-Star 1** (All-Length $W_n$ Classification `IsFiniteUnionAffineCosetsWn p` for 2-Variable Fixed-Denominator Rational Functions over Perfect Rank-1 Henselian Valued Fields $(L, v)$, all primes $p \ge 2$, all Witt lengths $n \ge 1$)  
**Lean Module:** `MVLean/Research/LaurentDecidability/W11BivarCurveResolution.lean` (`13,437` lines, `119` public declarations)  
**Namespace:** `MVLean.Research.LaurentDecidability.W11BivarCurveResolution`  
**Single Precompiled Import:** `MVLean.Research.LaurentDecidability.W10PerfectBivarGeneral`  
**Python Probes (`3/3` PASS under `/opt/homebrew/bin/python3 -W error`):**
- `MVLean/Research/Wave11/bivar_curve_res/probe1_defect_and_resolution.py`
- `MVLean/Research/Wave11/bivar_curve_res/probe2_master_architecture.py`
- `MVLean/Research/Wave11/bivar_curve_res/probe3_char2_conic_and_weierstrass.py`

---

## 1. Executive Summary & Honest Scope Ledger

Wave 11 Pod 1 delivers **six verified Lean 4 sections** (`13,437` lines, `119` public declarations: `49` theorems, `55` lemmas, `13` defs, `1` inductive, `1` structure) pushing Frontier B across four major axes while drawing **exact, mechanized scope boundaries** for the remaining wild characteristic-2 defect frontiers:

1. **Local & Embedded Normal-Crossings $W_n$ Master Engines (Section 1 — `hFinRes` ONLY):**
   - Proves `IsFiniteUnionAffineCosetsWn p` on $\mathfrak{m}_L^2 \setminus \{G = 0\}$ for:
     - Monomial-times-unit normal crossings $X^a Y^b U(X,Y)$ (`rat2_normal_crossings_monomial_ball_Wn`, L287),
     - Axis-plus-smooth-branch crossings $X^a H(X,Y)^b U$ and $Y^a H(X,Y)^b U$ (`rat2_normal_crossings_axis_smooth_ball_Wn`, L562; `rat2_normal_crossings_axis_smooth_swap_ball_Wn`, L981),
     - Transverse two-curve normal crossings $H_1(X,Y)^a H_2(X,Y)^b U$ (`rat2_normal_crossings_two_curves_ball_Wn`, L1176).
   - **Key strength:** All four local normal-crossings engines require **only** `hFinRes` (finitely many residue $\wp_p$-cosets, valid over infinite residue fields!), `hHenselVal`, `hHensel`, and `hNontriv` — for **all primes $p \ge 2$** and **all Witt lengths $n \ge 1$**.

2. **Projective $\mathbb{P}^2(\mathcal{O}_L)$ Cover & General Inductive Embedded Resolution (Section 2):**
   - Builds the exact 3-chart global cover of $L^2$ by finitely many $\mathfrak{m}_L^2$-balls (`rat2_global_of_projective_local_balls_Wn`, L2149) under `hFinResidue` (for arbitrary rank-1 non-discrete value groups $\Gamma$).
   - Defines the inductive embedded-resolution tree `HasFiniteNCResolution` (L2411) supporting shifts, monomial/axis/two-curve normal-crossings leaves, and recursive point/weighted blowups of arbitrary finite depth, and proves the local and global **Embedded Resolution $W_n$ Master Theorems** (`rat2_finite_nc_resolution_ball_Wn`, L2488; `rat2_finite_nc_resolution_global_Wn`, L2925) for arbitrary degree $D$, all primes $p \ge 2$, and all $n \ge 1$.
   - Instantiates the engine on:
     - **Arbitrary-degree smooth projective plane curves** (`rat2_projective_smooth_curve_global_Wn`, L2997),
     - **Arbitrary-degree Fermat curves** $X^D + Y^D - c$ ($D \ge 1$, $p \nmid D$, $v(c) = 0$) (`rat2_fermat_curve_global_Wn`, L3118),
     - **Depth-3 all-characteristic $A_2$ cusp deformations** on $\mathfrak{m}_L^2$ (`hasFiniteNCResolution_A2_cusp_deform`, L3811; `rat2_A2_cusp_deform_ball_Wn`, L3946).

3. **Complete Unconditional Odd-Characteristic Plane Conics (Section 3 — ALL $p \ne 2$, ALL $n \ge 1$):**
   - `rat2_conic_odd_char_global_Wn` (L6589) gives a **100% unconditional** global all-length $W_n$ classification for **every** nonzero quadratic polynomial $G(X,Y) = aX^2 + bXY + cY^2 + dX + eY + f \in L[X,Y]$ in **every** odd characteristic $p \ne 2$ (`hHenselVal`, `hHensel`, `hNontriv`, `hFinResidue`), with **zero** smoothness, non-degeneracy, discriminant, or splitting hypotheses.

4. **Infinite-Residue Non-Split Rational × Laurent & Global ADE Singularity Engines (Section 4 — `hFinRes_E`/`hFinRes` ONLY, ZERO `hFinResidue`!):**
   - `rat2_laurent_general_poly_global_infinite_res_Wn` (L9256) removes the $L$-splitting hypothesis from Wave 10's `rat2_laurent_split_poly_global_infinite_res_Wn`: any polynomial $G_U \in L[U]$ that splits over a finite-dimensional perfect extension $(E, v_E)$ with `hFinRes_E` satisfies `IsFiniteUnionAffineCosetsWn p` on $L^\times \times \{u \in L \mid G_U(u) \ne 0\}$ with **zero** `hFinResidue` assumption.
   - `rat2_univariate_general_infinite_res_Wn` (L9865) handles general univariate denominators $G(Y) \in L[Y]$ under `hFinRes_E` only.
   - `rat2_monomial_times_binomial_global_infinite_res_Wn` (L10017) and `rat2_binomial_curve_general_infinite_res_Wn` (L10379) remove the splitting hypothesis on **general binomial curves** $Y^a - c X^b$ ($a, b \ge 1$, $c \ne 0$, all $p \ge 2$, `hFinRes_E` only).
   - **All 5 global ADE plane-curve singularity families** are unconditionally classified over infinite residue fields (zero `hFinResidue`):
     - $A_k$ (`rat2_ADE_Ak_infinite_res_Wn`, L10413, `hFinRes_E`),
     - $D_k$ (`rat2_ADE_Dk_infinite_res_Wn`, L10438, `hFinRes_E`),
     - $E_6$ (`rat2_ADE_E6_infinite_res_Wn`, L10476, `hFinRes` over $L$ itself),
     - $E_7$ (`rat2_ADE_E7_infinite_res_Wn`, L10496, `hFinRes` over $L$ itself),
     - $E_8$ (`rat2_ADE_E8_infinite_res_Wn`, L10528, `hFinRes` over $L$ itself).

5. **Constructive `ASQuadExt`, All-Prime Frobenius-Shrinkage Defect Flooding, Char-2 Conics, & Wild Additive Weierstrass Analysis (Section 5):**
   - **Part 5A (`ASQuadExt` & All-Prime Defect Flooding — integrating `@helper-bee`'s `#200` package):**
     - Constructs the char-2 Artin–Schreier quadratic field extension `ASQuadExt L γ` ($L[\theta]/(\theta^2 + \theta + \gamma)$ for $\gamma \notin \wp_2(L)$, L10561) together with its explicit rank-1 valuation extension `asQuadVal` ($v_E(x) = v(N_{E/L}(x))^{1/2}$, L10910), `asQuadVal_hensel` (L11046), `asQuadVal_finResidue` (L11181), `asQuadVal_finRes` (L11305), and root splitting `asQuadExt_poly_splits` (L11321).
     - Proves the **all-prime** ($p \ge 2$) **Frobenius-Shrinkage Defect Flooding** theorems `frobenius_shrinkage_defect_tower` (L11378) and `frobenius_shrinkage_defect_flooding_W1` (L11488): whenever a wild defect tower has $v(P(u_k)) \to 0^-$, the $W_1$ image of $x \mapsto c / (x^p - x + \alpha)$ floods **every** residue class modulo $\wp_p(L)$!
   - **Part 5B (Char-2 Conics):**
     - `rat2_hyperbola_XY_add_one_global_Wn` (L11730) (all primes $p \ge 2$), `rat2_char2_smooth_arf_conic_global_Wn` (L11837), and the unified char-2 conic theorem `rat2_conic_char2_tame_arf_global_Wn` (L12652) classify **all** linear, univariate quadratic, parabolic, hyperbolic, singular/degenerate (including wild-Arf homogeneous conics $aX^2 + bXY + cY^2$, handled via `ASQuadExt` + `rat2_laurent_general_poly_global_infinite_res_Wn`!), and tame-Arf ($\exists u \in L,\, v(u^2 + u + ac/b^2) \ge 0$) smooth char-2 conics.
   - **Part 5C (Exact Birational Reductions & Honest Wave 12 Frontier):**
     - **Sharp Conic / Singular-Cubic Frontier:** The sole char-2 conic class outside `rat2_conic_char2_tame_arf_global_Wn` is the wild non-degenerate defect conic $Y^2 + XY + \alpha X^2 + 1$ with $\alpha \notin \mathcal{O}_L + \wp_2(L)$. Theorems `char2_wild_conic_birational_reduction_to_separated` (L12909) and `char2_wild_singular_weierstrass_birational_reduction_to_separated` (L12993) prove that **both** this wild char-2 defect conic **and** the wild singular char-2 Weierstrass cubic $Y^2 + XY + \alpha X^2 + X^3$ reduce by exact global algebraic bijections to the **single canonical separated denominator $P(U) \cdot S \cdot (S + 1)$** ($P(U) = U^2 + U + \alpha$). Proving `IsFiniteUnionAffineCosetsWn 2` on $P(U) \cdot S \cdot (S + 1)$ (simultaneous 2D `Rational × Rational` Berkovich product) is left as a razor-sharp **Wave 12 frontier** (not claimed proved here).
     - **Sharp Smooth Wild Additive Weierstrass Frontier:** `char2_wild_weierstrass_tie12_hensel_smooth_and_tie13_coupled_AS` (L13044) gives the exact valuation/Hensel structure of the smooth wild additive char-2 Weierstrass cubic $Y^2 + XY + \alpha X^2 + X^3 + b$ ($\alpha \notin \mathcal{O}_L + \wp_2(L)$, $v(b) \ge 0$):
       - `Tie(1, 2)` is **uniformly Hensel-smooth** across all $U \in L$, with an explicit $\mathfrak{m}_L$-root $w_0$ of $W^3 + W + b / P(U)^3 = 0$;
       - `Tie(1, 3)` ($b \ne 0$) exhibits an explicit **coupled second Artin–Schreier tower** $V^2 + V + \varepsilon^{-1} + \varepsilon V^2 + \varepsilon^2 V^3$ with $v(\varepsilon^{-1}) = \frac{3}{2} v(P(U)) - \frac{1}{2} v(b) < 0$ (honest sharp Wave 12 frontier).

6. **All-Length $W_n$ `NIP` Corollaries (Section 6 — 10 Headline Corollaries):**
   - Ten direct `NIP` (no independence property under additive Witt translates; in fact stable under additive Witt translates since every finite union of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets is stable) corollaries (`L13159–L13433`) via `finite_union_affine_cosets_Wn_NIP`.

---

## 2. Python Exploration Probes (`3/3` PASS under `/opt/homebrew/bin/python3 -W error`)

| Probe | Path | Verified Findings |
| :--- | :--- | :--- |
| Probe 1 | `MVLean/Research/Wave11/bivar_curve_res/probe1_defect_and_resolution.py` | Tested 2D embedded normal-crossings simplified Newton contraction over $\mathbb{F}_2[[t]]/(t^{30})$ (`err >= M+1` at every step) and discovered the $(U, W)$ Hensel-smooth chart on `Tie(1, 2)` for char-2 additive Weierstrass cubics. |
| Probe 2 | `MVLean/Research/Wave11/bivar_curve_res/probe2_master_architecture.py` | Verified 2D vertex-sphere rigidity over infinite residue fields ($G = XY(X+Y-1)$, 43/43 points with nonzero non-square Taylor term) and all-prime ($p = 2, 3$) Frobenius-shrinkage defect flooding hitting 4/4 targets with strictly positive valuation error. |
| Probe 3 | `MVLean/Research/Wave11/bivar_curve_res/probe3_char2_conic_and_weierstrass.py` | Verified the exact birational reduction of both $Y^2 + XY + \alpha X^2 + 1$ and $Y^2 + XY + \alpha X^2 + X^3$ to $P(U) \cdot S \cdot (S + 1)$, defect tower $v(P(V_k)) = -1/2^k$, and the coupled second AS tower on `Tie(1, 3)` of smooth wild char-2 Weierstrass cubics. |

---

## 3. Complete Public Declaration Catalog (`119` Public Declarations — 1-to-1 Verified)

**Exact Tally (`119` total):** `49` `theorem` · `55` `lemma` · `13` `def` · `1` `inductive` · `1` `structure` (excluding `private` helpers and typeclass `instance`s).

### Section 1 — Local & Embedded Normal-Crossings $W_n$ Master Engines (`19` public decls: `4` theorem, `13` lemma, `2` def)

| Line | Kind | Declaration |
| :--- | :--- | :--- |
| L67 | `lemma` | `isTermwiseMonomialDom_pow_w11` |
| L76 | `lemma` | `mvPolyLocWnEval_of_mul_eq_pow` |
| L103 | `lemma` | `mvPoly2_unit_const_ne_zero_on_ball` |
| L143 | `lemma` | `mvPoly2_mul_int` |
| L154 | `lemma` | `mvPoly2_pow_int` |
| L167 | `lemma` | `mvPolyToLaurent_eq_sum` |
| L201 | `def` | `mvPoly2ToLaurPoly` |
| L206 | `lemma` | `laurPolyEvalHom_mvPoly2ToLaurPoly` |
| L234 | `lemma` | `coeff_mvPoly2ToLaurPoly` |
| L287 | `theorem` | `rat2_normal_crossings_monomial_ball_Wn` |
| L562 | `theorem` | `rat2_normal_crossings_axis_smooth_ball_Wn` |
| L946 | `lemma` | `coeff_bind₁_swap` |
| L981 | `theorem` | `rat2_normal_crossings_axis_smooth_swap_ball_Wn` |
| L1059 | `def` | `blowupOrd1Y` |
| L1063 | `lemma` | `blowupOrd1Y_spec` |
| L1073 | `lemma` | `blowupOrd1Y_int` |
| L1078 | `lemma` | `blowupOrd1Y_eval_00` |
| L1118 | `lemma` | `blowupOrd1Y_coeff_Y` |
| L1176 | `theorem` | `rat2_normal_crossings_two_curves_ball_Wn` |

### Section 2 — Projective $\mathbb{P}^2(\mathcal{O}_L)$ Cover & Inductive Embedded Resolution (`20` public decls: `7` theorem, `8` lemma, `4` def, `1` inductive)

| Line | Kind | Declaration |
| :--- | :--- | :--- |
| L1811 | `def` | `projChart1` |
| L1816 | `def` | `projChart2` |
| L1821 | `lemma` | `projChart1_int` |
| L1842 | `lemma` | `projChart2_int` |
| L1862 | `lemma` | `projChart1_eval` |
| L1884 | `lemma` | `projChart2_eval` |
| L1908 | `def` | `projChart1Pullback` |
| L1970 | `lemma` | `mvPolyLocEvalHom_projChart1Pullback` |
| L2017 | `def` | `projChart2Pullback` |
| L2080 | `lemma` | `mvPolyLocEvalHom_projChart2Pullback` |
| L2126 | `lemma` | `exists_primitive_rescale` |
| L2149 | `theorem` | `rat2_global_of_projective_local_balls_Wn` |
| L2411 | `inductive` | `HasFiniteNCResolution` |
| L2488 | `theorem` | `rat2_finite_nc_resolution_ball_Wn` |
| L2925 | `theorem` | `rat2_finite_nc_resolution_global_Wn` |
| L2956 | `lemma` | `mvPoly2_shift_int` |
| L2997 | `theorem` | `rat2_projective_smooth_curve_global_Wn` |
| L3118 | `theorem` | `rat2_fermat_curve_global_Wn` |
| L3811 | `theorem` | `hasFiniteNCResolution_A2_cusp_deform` |
| L3946 | `theorem` | `rat2_A2_cusp_deform_ball_Wn` |

### Section 3 — Complete Unconditional Odd-Characteristic Plane Conics (`4` public decls: `2` theorem, `2` lemma)

| Line | Kind | Declaration |
| :--- | :--- | :--- |
| L4025 | `lemma` | `rat2_const_one_global_Wn` |
| L4122 | `lemma` | `rat2_X1_global_Wn` |
| L6433 | `theorem` | `rat2_diagonal_conic_odd_char_global_Wn` |
| L6589 | `theorem` | `rat2_conic_odd_char_global_Wn` |

### Section 4 — Infinite-Residue Non-Split Rational × Laurent & Global ADE Engines (`9` public decls: `9` theorem)

| Line | Kind | Declaration |
| :--- | :--- | :--- |
| L9256 | `theorem` | `rat2_laurent_general_poly_global_infinite_res_Wn` |
| L9865 | `theorem` | `rat2_univariate_general_infinite_res_Wn` |
| L10017 | `theorem` | `rat2_monomial_times_binomial_global_infinite_res_Wn` |
| L10379 | `theorem` | `rat2_binomial_curve_general_infinite_res_Wn` |
| L10413 | `theorem` | `rat2_ADE_Ak_infinite_res_Wn` |
| L10438 | `theorem` | `rat2_ADE_Dk_infinite_res_Wn` |
| L10476 | `theorem` | `rat2_ADE_E6_infinite_res_Wn` |
| L10496 | `theorem` | `rat2_ADE_E7_infinite_res_Wn` |
| L10528 | `theorem` | `rat2_ADE_E8_infinite_res_Wn` |

### Section 5 — Constructive `ASQuadExt`, All-Prime Defect Flooding, Char-2 Conics, & Wild Additive Weierstrass Analysis (`57` public decls: `17` theorem, `32` lemma, `7` def, `1` structure)

#### Part 5A — `ASQuadExt` Field & Valuation Extension + All-Prime Defect Flooding (`51` public decls)

| Line | Kind | Declaration |
| :--- | :--- | :--- |
| L10561 | `structure` | `ASQuadExt` |
| L10580 | `lemma` | `ASQuadExt.zero_fst` |
| L10581 | `lemma` | `ASQuadExt.zero_snd` |
| L10582 | `lemma` | `ASQuadExt.one_fst` |
| L10583 | `lemma` | `ASQuadExt.one_snd` |
| L10584 | `lemma` | `ASQuadExt.add_fst` |
| L10585 | `lemma` | `ASQuadExt.add_snd` |
| L10586 | `lemma` | `ASQuadExt.neg_fst` |
| L10587 | `lemma` | `ASQuadExt.neg_snd` |
| L10588 | `lemma` | `ASQuadExt.sub_fst` |
| L10589 | `lemma` | `ASQuadExt.sub_snd` |
| L10590 | `lemma` | `ASQuadExt.mul_fst` |
| L10592 | `lemma` | `ASQuadExt.mul_snd` |
| L10614 | `def` | `ASQuadExt.ofBase` |
| L10623 | `lemma` | `ASQuadExt.smul_fst` |
| L10624 | `lemma` | `ASQuadExt.smul_snd` |
| L10632 | `lemma` | `ASQuadExt.algebraMap_fst` |
| L10633 | `lemma` | `ASQuadExt.algebraMap_snd` |
| L10635 | `lemma` | `ASQuadExt.algebraMap_injective` |
| L10640 | `def` | `ASQuadExt.equivFin2` |
| L10651 | `lemma` | `ASQuadExt.finrank_eq_two` |
| L10656 | `def` | `ASQuadExt.gen` |
| L10658 | `lemma` | `ASQuadExt.gen_fst` |
| L10659 | `lemma` | `ASQuadExt.gen_snd` |
| L10661 | `lemma` | `ASQuadExt.eq_algebraMap_add_mul_gen` |
| L10666 | `def` | `ASQuadExt.norm` |
| L10670 | `def` | `ASQuadExt.conj` |
| L10673 | `lemma` | `ASQuadExt.norm_zero` |
| L10674 | `lemma` | `ASQuadExt.norm_one` |
| L10675 | `lemma` | `ASQuadExt.norm_algebraMap` |
| L10704 | `lemma` | `ASQuadExt.mul_conj` |
| L10714 | `lemma` | `ASQuadExt.conj_mul` |
| L10725 | `lemma` | `ASQuadExt.norm_mul` |
| L10730 | `lemma` | `ASQuadExt.sq_eq` |
| L10741 | `lemma` | `ASQuadExt.wp_two_eq` |
| L10748 | `lemma` | `ASQuadExt.norm_one_add` |
| L10757 | `def` | `ASQuadExt.frobInvFun` |
| L10799 | `lemma` | `ASQuadExt.frobInv_one_eq` |
| L10817 | `lemma` | `ASQuadExt.norm_eq_zero_iff` |
| L10910 | `def` | `asQuadVal` |
| L10991 | `theorem` | `asQuadVal_ext` |
| L11005 | `theorem` | `asQuadVal_addVal_eq` |
| L11015 | `theorem` | `asQuadVal_addVal_algebraMap` |
| L11026 | `theorem` | `asQuadVal_hasValGe_zero_iff` |
| L11035 | `theorem` | `asQuadVal_hasValGt_zero_iff` |
| L11046 | `theorem` | `asQuadVal_hensel` |
| L11181 | `theorem` | `asQuadVal_finResidue` |
| L11305 | `theorem` | `asQuadVal_finRes` |
| L11321 | `theorem` | `asQuadExt_poly_splits` |
| L11378 | `theorem` | `frobenius_shrinkage_defect_tower` |
| L11488 | `theorem` | `frobenius_shrinkage_defect_flooding_W1` |

#### Part 5B & 5C — Char-2 Conics & Wild Char-2 Defect Birational/Weierstrass Theorems (`6` public decls)

| Line | Kind | Declaration |
| :--- | :--- | :--- |
| L11730 | `theorem` | `rat2_hyperbola_XY_add_one_global_Wn` |
| L11837 | `theorem` | `rat2_char2_smooth_arf_conic_global_Wn` |
| L12652 | `theorem` | `rat2_conic_char2_tame_arf_global_Wn` |
| L12909 | `theorem` | `char2_wild_conic_birational_reduction_to_separated` |
| L12993 | `theorem` | `char2_wild_singular_weierstrass_birational_reduction_to_separated` |
| L13044 | `theorem` | `char2_wild_weierstrass_tie12_hensel_smooth_and_tie13_coupled_AS` |

### Section 6 — All-Length $W_n$ `NIP` Corollaries (`10` public decls: `10` theorem)

| Line | Kind | Declaration |
| :--- | :--- | :--- |
| L13159 | `theorem` | `rat2_finite_nc_resolution_global_Wn_NIP` |
| L13189 | `theorem` | `rat2_projective_smooth_curve_global_Wn_NIP` |
| L13226 | `theorem` | `rat2_fermat_curve_global_Wn_NIP` |
| L13250 | `theorem` | `rat2_conic_odd_char_global_Wn_NIP` |
| L13288 | `theorem` | `rat2_conic_char2_tame_arf_global_Wn_NIP` |
| L13324 | `theorem` | `rat2_laurent_general_poly_global_infinite_res_Wn_NIP` |
| L13352 | `theorem` | `rat2_binomial_curve_general_infinite_res_Wn_NIP` |
| L13381 | `theorem` | `rat2_ADE_E6_infinite_res_Wn_NIP` |
| L13399 | `theorem` | `rat2_ADE_E7_infinite_res_Wn_NIP` |
| L13418 | `theorem` | `rat2_ADE_E8_infinite_res_Wn_NIP` |

---

## 4. Self-Audit & Verification Ledger

1. **Lean 4 Strict Typecheck (`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W11BivarCurveResolution.lean`):**
   - **Exit code `0`, `0` bytes output** (`0` errors, `0` warnings, `0` info messages). Never ran `lake build`.
2. **Comment-Inclusive Forbidden-Token Scan (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `set_option`, `maxHeartbeats`, `dbg_trace`, `#print`):**
   - **`0` strict hits, `0` broad substring hits** across all `13,437` lines (code + comments + docstrings).
3. **100% Axiom Audit via `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin`:**
   - **`119/119` public declarations** strictly depend only on subsets of `[propext, Classical.choice, Quot.sound]` (`0` non-standard axioms, `0` errors).
4. **Python Probes (`/opt/homebrew/bin/python3 -W error`):**
   - `probe1_defect_and_resolution.py` — **PASS** (exit `0`, `0` warnings).
   - `probe2_master_architecture.py` — **PASS** (exit `0`, `0` warnings).
   - `probe3_char2_conic_and_weierstrass.py` — **PASS** (exit `0`, `0` warnings).
5. **Strict Path Ownership:**
   - Only owned paths created/modified: `MVLean/Research/LaurentDecidability/W11BivarCurveResolution.lean` and `MVLean/Research/Wave11/bivar_curve_res/{REPORT.md, probe1_defect_and_resolution.py, probe2_master_architecture.py, probe3_char2_conic_and_weierstrass.py}`. Zero edits to Waves 1–10 files, `MVLean.lean`, `lakefile.toml`, `Wave11/helper_scratch.lean`, or any other pod's files.
