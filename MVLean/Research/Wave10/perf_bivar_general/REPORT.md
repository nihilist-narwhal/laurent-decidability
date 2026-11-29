# Wave 10 — Pod 4 (`w10-perf-bivar-general`) Report

**Frontier B: General Singularities, Bad-Reduction 5-Coefficient Weierstrass Cubics, General Affine Planar Line Arrangements, Infinite Residue Fields (`hFinResidue` → `hFinRes`), & Exact All-Length $W_n$ `NIP`/`IP` Dichotomy**

- **Lean module:** [`MVLean/Research/LaurentDecidability/W10PerfectBivarGeneral.lean`](../../LaurentDecidability/W10PerfectBivarGeneral.lean) (**16,497 lines**, **57 public declarations**, 0 errors, 0 warnings, 0 forbidden tokens comment-inclusive, 57/57 strictly `⊆ [propext, Classical.choice, Quot.sound]`).
- **Python verification probes:**
  - [`probe1_weierstrass_arrangements_cusps.py`](probe1_weierstrass_arrangements_cusps.py) — **PASS** under `/opt/homebrew/bin/python3 -W error`.
  - [`probe2_infinite_res_and_wn_ip.py`](probe2_infinite_res_and_wn_ip.py) — **PASS** under `/opt/homebrew/bin/python3 -W error`.
- **Collaborator credits:**
  - `@helper-bee` delivered three clean standalone modules integrated verbatim (with minor namespace/collision hygiene) into `W10PerfectBivarGeneral.lean`:
    - `#138`: Section 5 (`WnNIPIPDichotomy` — all-length $W_n$ `NIP`/`IP` dichotomy, full surjective & strict top-layer $W_n$ shattering, zero-equality `IP`).
    - `#142`: Section 3 (`GeneralAffineLineArrangements` — complete general finite affine planar line arrangements, ZERO `IsHenselianVal v`).
    - `#147`: Section 4A (`InfiniteResidueEngine` — master 2-variable Laurent × split-polynomial global engine under `hFinRes` ONLY, ZERO `hFinResidue`, ZERO `IsHenselianVal v`).
  - `dreamer-bee-w9` (`#120`): Strategic framing and wild char-2/3 Artin–Schreier defect / $W_n$ top-layer `IP` & `hFinRes` proof-architecture suggestions.

---

## 1. Executive Summary of Frontier Advances over Wave 9

Wave 9 Pod 4 (`W9PerfectWnGlobalBivar.lean`, 11,567 lines) proved global 1-variable rational $W_n$, universal $k$-variable tropical complement $W_n$, smooth integral box $W_n$, and global $L^2 \setminus \{G = 0\}$ $W_n$ classifications for polynomial graphs, wild inseparable lines, central arrangements, cuspidal cubics, 3-line triangles, residually smooth 5-coefficient Weierstrass cubics, and nodal cubics (all under `hFinResidue` for 2-variable global curve theorems).

Wave 10 Pod 4 closes **five major open Frontier B milestones** across all Witt lengths $n \ge 1$ and all primes $p \ge 2$:

1. **Reusable Local Resolution Engines (Section 1):**
   - **`rat2_laurent_smooth_annulus_Wn`** (L549): Universal 2-variable Laurent-smooth annulus $W_n$ engine over `Polynomial (MvLaurent 1 L)` via simplified Newton contraction + Wave 9 Theorem 3C, requiring ONLY `IsHenselianVal v` + `hFinRes` (**ZERO `hFinResidue`**).
   - **`rat2_weighted_blowup_singularity_ball_Wn`** (L1058) & **`rat2_weighted_sing_integral_box_finite_union_cosets_Wn`** (L1438): Universal $(1, k)$-weighted separable $m$-fold singularity resolution engine on $\mathfrak{m}_L^2 \setminus \{G = 0\}$ and sweeping integral-box theorem covering arbitrary-degree curves with arbitrarily many smooth points, ordinary nodes, ordinary $m$-fold singularities, $A_{2k-1}$ tacnodes, and higher contact points.

2. **Complete 5-Coefficient Weierstrass Cubics & Higher Singularities (Section 2):**
   - **All-characteristic Euler identity & Hensel critical point:** `weierstrass_euler_identity` (L1668), `weierstrass_unique_singular_residue_point` (L1678), and `weierstrass_mult_red_critical_point` (L1739) — proving $U \partial_U \bar{G}_s + V \partial_V \bar{G}_s - 2 \bar{G}_s = -U^3$ over any commutative ring and constructing the unique Hensel critical point $(u_0, v_0) \in \mathfrak{m}_L^2$ for every multiplicative-reduction integral Weierstrass cubic in EVERY characteristic $p \ge 2$ (including wild char 2 and char 3).
   - **All characteristics $p \ge 2$ good OR multiplicative/nodal reduction:** `rat2_weierstrass_good_or_mult_global_finite_union_cosets_Wn` (L3231) and **`rat2_weierstrass_char2_ordinary_or_mult_global_Wn`** (L3278, covering EVERY integral char-2 Weierstrass cubic with unit $c_1 \in \mathcal{O}_L^\times$, both good ordinary and multiplicative/nodal, singular or smooth).
   - **ALL 5-coefficient Weierstrass cubics in char $p \ge 5$ (UNCONDITIONAL):** **`rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn`** (L8001) — covers EVERY $(c_1, c_2, c_3, c_4, c_6) \in L^5$ (not even required to be integral!): good reduction, multiplicative/nodal reduction, ALL additive Kodaira types ($\mathrm{II}, \mathrm{III}, \mathrm{IV}, \mathrm{I}_0^*, \mathrm{I}_n^*, \mathrm{IV}^*, \mathrm{III}^*, \mathrm{II}^*$), singular nodal cubics, and singular cuspidal cubics, via global Tate/Newton-polygon recursive resolution (`p ≠ 2`, `p ≠ 3`, all $n \ge 1$).
   - **All-$p$ singular cuspidal cubics & $A_{2k-1}$ tacnodes:** `rat2_weierstrass_singular_cuspidal_global_Wn` (L8056, **ZERO `IsHenselianVal v`**, all $p \ge 2$) and `rat2_tacnode_global_finite_union_cosets_Wn` (L8093, all $p \ge 2$, all $k \ge 1$, separable discriminant $c_1^2 + 4 c_2 \in \mathcal{O}_L^\times$).

3. **Complete General Finite Affine Planar Line Arrangements (Section 3):**
   - **`rat2_affine_line_arrangement_global_finite_union_cosets_Wn`** (L10432): Unconditional global $W_n$ classification for **EVERY** finite affine planar line arrangement $G(X, Y) = \prod_{j=1}^r (a_j X + b_j Y + c_j)$ with arbitrary $r \ge 0$, arbitrary parallel/concurrent/repeated lines, arbitrary $p \ge 2$, arbitrary $n \ge 1$, and **ZERO `IsHenselianVal v`**!

4. **General Binomial Curves & Infinite Residue Fields (`hFinResidue` → `hFinRes`, Section 4):**
   - **Unconditional all-exponent binomial curves:** **`rat2_binomial_curve_general_global_Wn`** (L11174) — global $W_n$ classification for ALL $Y^a - c X^b$ ($a, b \ge 1$, $c \in L^\times$, arbitrary $\gcd(a, b) = p^e d_0$, **NO splitting hypothesis**, all $p \ge 2, n \ge 1$) via positive-exponent $\mathrm{SL}_2(\mathbb{Z})$ torus linearization (`a₁ py = 1 + b₁ px`) + `rat2_laurent_smooth_annulus_Wn`!
   - **Infinite residue fields breakthrough (`hFinRes` ONLY, ZERO `hFinResidue`, ZERO `IsHenselianVal v`):**
     - **`rat2_laurent_split_poly_global_infinite_res_Wn`** (L13906): Master 2-variable $W_n$ engine on $L^\times \times (L \setminus \{G_U = 0\})$ for EVERY split polynomial $G_U = a_G \prod_{j=1}^r (U - \alpha_j)^{e_j}$ ($r \ge 1$), using **ONLY `hFinRes`** (covering infinite residue fields like $\overline{\mathbb{F}}_p((t))^{\mathrm{perf}}$!) and **ZERO `IsHenselianVal v`**!
     - **`rat2_central_hyperplane_arr_infinite_res_Wn`** (L14701): ALL $r$-line central hyperplane arrangements under `hFinRes` ONLY (ZERO `hFinResidue`, ZERO `IsHenselianVal v`).
     - **`rat2_binomial_cusp_coprime_infinite_res_Wn`** (L15017): ALL coprime binomial cusps $Y^a - c X^b$ ($\gcd(a, b) = 1, a, b \ge 1, c \in L^\times$) under `hFinRes` ONLY (ZERO `hFinResidue`, ZERO `IsHenselianVal v`).
     - **`rat2_tacnode_split_infinite_res_Wn`** (L15180): ALL split $A_{2k-1}$ tacnodes $(Y - r_1 X^k)(Y - r_2 X^k)$ ($k \ge 1$, including inseparable char-2 double tacnodes $r_1 = r_2$!) under `hFinRes` ONLY (ZERO `hFinResidue`, ZERO `IsHenselianVal v`).
     - **`rat2_binomial_curve_split_infinite_res_Wn`** (L15427): ALL arbitrary-exponent split binomial curves $Y^a - c X^b$ ($a, b \ge 1, c \in L^\times$, $\gcd(a, b) = p^e d_0$ with $X^{d_0} - c^{1/p^e}$ split over $L$ — automatic over $\overline{\mathbb{F}}_p((t))^{\mathrm{perf}}$!) under `hFinRes` ONLY (ZERO `hFinResidue`, ZERO `IsHenselianVal v`).

5. **Exact All-Length $W_n$ `NIP`/`IP` Dichotomy (Section 5):**
   - **`NIP` side (fixed-denominator finite unions of affine cosets):** **`finite_union_affine_cosets_Wn_NIP`** (L15602) proves via the universal VC-shattering bound $(K + 1)^N < 2^K$ that EVERY `IsFiniteUnionAffineCosetsWn` set (with ZERO valuation hypotheses!) is strictly `NIP` under additive Witt translates at every Witt length $n \ge 1$. Direct curve corollaries: **`rat2_weierstrass_char_ge5_Wn_NIP`** (L16446) and **`rat2_affine_line_arrangement_Wn_NIP`** (L16469).
   - **`IP` side (parameter-varying denominators, EVERY Witt length $n \ge 1$):**
     - **`translation_inv_Wn_full_surjective_shattering`** (L16019): Arbitrary $N$-point full surjective shattering into $(W_n(L)/\wp_n W_n(L))^N$ via $y \mapsto [(y - a_i)^{-1}]$.
     - **`translation_inv_Wn_IP_shattering`** (L16122): Exact $W_n$-Artin–Schreier `IP` shattering of arbitrary subsets $S \subseteq \mathrm{Fin}\, N$.
     - **`translation_inv_Wn_top_layer_IP_shattering`** (L16152): **Strict top-layer $W_n$ `IP` shattering** — every witness $y$ has **trivial** $W_{n-1}$-truncation (`InWnWP p (n - 1)`) for ALL $i \in \mathrm{Fin}\, N$, while shattering $S$ strictly at the top Witt layer $W_n$!
     - **`pure_rational_1var_Wn_IP_no_equality`** (L16200): Pure existential 1-variable rational $W_n$ `IP` shattering with ZERO equality predicate, generalizing Wave 8's $W_1$ theorem to ALL $n \ge 1$.

---

## 2. Complete 1-to-1 Ledger of Public Declarations (57 / 57 Verified)

Every line number, kind, name, and key hypothesis below matches [`W10PerfectBivarGeneral.lean`](../../LaurentDecidability/W10PerfectBivarGeneral.lean) verbatim. All 57 declarations were audited with `#print axioms` and depend strictly on standard Lean axioms `⊆ [propext, Classical.choice, Quot.sound]`.

| # | Line | Kind | Declaration | Key Valuation / Residue Hypotheses | Summary |
|---:|---:|---|---|---|---|
| 1 | L90 | `def` | `mvLaurent1To2` | — | Embedding `MvLaurent 1 L →+* MvLaurent 2 L` (`U ↦ U`) |
| 2 | L97 | `lemma` | `mvLaurent1To2_single` | — | Action of `mvLaurent1To2` on monomials |
| 3 | L104 | `lemma` | `mvLaurentEval_mvLaurent1To2` | — | Evaluation compatibility of `mvLaurent1To2` |
| 4 | L121 | `def` | `evalLaurPoly2` | — | Evaluate `Polynomial (MvLaurent 1 L)` at `W : MvLaurent 2 L` |
| 5 | L125 | `lemma` | `evalLaurPoly2_hom` | — | Ring hom presentation of `evalLaurPoly2` |
| 6 | L130 | `def` | `laurPolyEvalHom` | — | Evaluation hom `Polynomial (MvLaurent 1 L) →+* L` at `(u, w)` |
| 7 | L135 | `lemma` | `laurPolyEvalHom_eq_eval_map` | — | Factorization via univariate `Polynomial.eval w` |
| 8 | L142 | `lemma` | `mvLaurentEval_evalLaurPoly2` | — | Evaluation compatibility of `evalLaurPoly2` |
| 9 | L157 | `def` | `laurPolyLocEvalHom` | — | Evaluation hom on `Localization.Away H` (`H : Polynomial (MvLaurent 1 L)`) |
| 10 | L162 | `lemma` | `laurPolyLocEvalHom_mk` | — | Formula on fractions `f / H^k` |
| 11 | L180 | `def` | `laurPolyLocWnEval` | — | Witt evaluation `Wn p n (Localization.Away H) → Wn p n L` |
| 12 | L186 | `lemma` | `coeff_laurPolyLocWnEval` | — | Coefficient formula for `laurPolyLocWnEval` |
| 13 | L194 | `def` | `mvPolyLocPullbackLaurPoly` | — | Pullback `Localization.Away G →+* Localization.Away H` |
| 14 | L207 | `lemma` | `laurPolyLocEvalHom_pullback` | — | Commutativity of pullback with evaluation |
| 15 | L235 | `def` | `laurSmoothNewton` | — | Simplified Newton iterates `W_k : MvLaurent 2 L` |
| 16 | L242 | `lemma` | `mvLaurentEval_laurSmoothNewton_succ` | — | Evaluation recursion for `laurSmoothNewton` |
| 17 | L256 | `lemma` | `poly1_hensel_smooth_unique_and_newton` | `IsHenselianVal v` | Unique Hensel root in `m_L` + Newton convergence for smooth 1-var polynomial |
| 18 | L375 | `lemma` | `poly1_hensel_smooth_root_val_ge` | — | Valuation lower bound on Hensel root |
| 19 | L441 | `lemma` | `poly1_hensel_smooth_newton_contraction` | — | Quantitative valuation contraction of simplified Newton iterates |
| 20 | L549 | `theorem` | **`rat2_laurent_smooth_annulus_Wn`** | `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, **`hFinRes`** (NO `hFinResidue`) | **Theorem 1A:** Universal 2-var Laurent-smooth annulus $W_n$ engine |
| 21 | L878 | `def` | `weightedBlowupPoly` | — | Strict transform $G(X, X^k T) / X^{mk}$ for $(1, k)$-weighted blowup |
| 22 | L884 | `lemma` | `weightedBlowupPoly_int` | — | Integrality of `weightedBlowupPoly` |
| 23 | L895 | `lemma` | `bind_weightedBlowup` | — | Exact identity $G(X, X^k T) = X^{mk} \cdot \mathrm{weightedBlowupPoly}(G, k, m)$ |
| 24 | L924 | `def` | `weightedLeadingPoly` | — | Weighted homogeneous leading polynomial in $T$ |
| 25 | L929 | `lemma` | `weightedBlowupPoly_eval_zero` | — | Specialization at $X = 0$ equals `weightedLeadingPoly` |
| 26 | L958 | `lemma` | `weightedBlowupPoly_shift_deriv_T` | — | Derivative preservation under residue shift $T \mapsto r_0 + W$ |
| 27 | L1058 | `theorem` | **`rat2_weighted_blowup_singularity_ball_Wn`** | `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, `hFinResidue` | **Theorem 1B:** Universal $(1, k)$-weighted separable $m$-fold singularity resolution on $\mathfrak{m}_L^2 \setminus \{G=0\}$ |
| 28 | L1438 | `theorem` | **`rat2_weighted_sing_integral_box_finite_union_cosets_Wn`** | `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, `hFinResidue` | **Theorem 1C:** Integral box $W_n$ theorem for arbitrary-degree curves with weighted singularities |
| 29 | L1562 | `lemma` | `weierstrass_shift_eq` | — | Explicit 5-coefficient Weierstrass translation formula |
| 30 | L1577 | `lemma` | `weierstrassPoly_linear_coeffs` | — | Linear coefficients of shifted Weierstrass cubic |
| 31 | L1668 | `lemma` | `weierstrass_euler_identity` | — (any `CommRing R`) | All-char Euler identity $U \partial_U \bar{G}_s + V \partial_V \bar{G}_s - 2 \bar{G}_s = -U^3$ |
| 32 | L1678 | `lemma` | `weierstrass_unique_singular_residue_point` | — | Uniqueness of singular residue point on $\mathcal{O}_L^2$ (all $p \ge 2$) |
| 33 | L1739 | `lemma` | `weierstrass_mult_red_critical_point` | `IsHenselianVal v` | Unique Hensel critical point $(u_0, v_0) \in \mathfrak{m}_L^2$ for multiplicative reduction ($c_1^2 + 4 c_2 \in \mathcal{O}_L^\times$, all $p \ge 2$) |
| 34 | L2740 | `theorem` | `rat2_weierstrass_mult_ball_Wn` | `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, `hFinResidue` | Local multiplicative/nodal ball $\mathfrak{m}_L^2 \setminus \{G = 0\}$ (all $p \ge 2, n \ge 1$) |
| 35 | L3231 | `theorem` | **`rat2_weierstrass_good_or_mult_global_finite_union_cosets_Wn`** | `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, `hFinResidue` | **Theorem 2A:** Global $W_n$ for ALL integral good or multiplicative/nodal 5-coeff Weierstrass cubics (all $p \ge 2, n \ge 1$) |
| 36 | L3278 | `theorem` | **`rat2_weierstrass_char2_ordinary_or_mult_global_Wn`** | `p = 2`, `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, `hFinResidue` | **Corollary 2A.1:** ALL char-2 integral Weierstrass cubics with unit $c_1 \in \mathcal{O}_L^\times$ (ordinary + multiplicative) |
| 37 | L3308 | `lemma` | `rat2_mvPolyLoc_bijection_Wn` | — | Transport of `IsFiniteUnionAffineCosetsWn` under polynomial ring automorphisms |
| 38 | L3375 | `lemma` | `rat2_poly1_hensel_smooth_ball_Wn` | `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, **`hFinRes`** (NO `hFinResidue`) | Smooth 1-var Hensel ball transport helper |
| 39 | L8001 | `theorem` | **`rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn`** | `p ≠ 2`, `p ≠ 3`, `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, `hFinResidue` | **Theorem 2B:** COMPLETE unconditional global $W_n$ for EVERY 5-coeff Weierstrass cubic $(c_1, c_2, c_3, c_4, c_6) \in L^5$ in char $p \ge 5$ (good, multiplicative, ALL additive Kodaira types, singular nodal & cuspidal) |
| 40 | L8056 | `theorem` | **`rat2_weierstrass_singular_cuspidal_global_Wn`** | `PerfectRing`, `hHensel`, `hNontriv`, `hFinResidue` (**NO `IsHenselianVal`**) | **Corollary 2C:** Global $W_n$ for arbitrary shifted/sheared singular cuspidal cubics $(Y - b_0 - m X)^2 - (X - x_0)^3$ (all $p \ge 2, n \ge 1$) |
| 41 | L8093 | `theorem` | **`rat2_tacnode_global_finite_union_cosets_Wn`** | `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, `hFinResidue` | **Theorem 2D:** Global $W_n$ for general $A_{2k-1}$ tacnodes $Y^2 + c_1 X^k Y - c_2 X^{2k}$ ($k \ge 1$, $c_1^2 + 4 c_2 \in \mathcal{O}_L^\times$, all $p \ge 2, n \ge 1$) |
| 42 | L10432 | `theorem` | **`rat2_affine_line_arrangement_global_finite_union_cosets_Wn`** | `PerfectRing`, `hHensel`, `hNontriv`, `hFinResidue` (**NO `IsHenselianVal`**) | **Theorem 3:** COMPLETE global $W_n$ for EVERY finite affine planar line arrangement $\prod_{j=1}^r (a_j X + b_j Y + c_j)$ (all $r \ge 0, p \ge 2, n \ge 1$) |
| 43 | L11174 | `theorem` | **`rat2_binomial_curve_general_global_Wn`** | `PerfectRing`, `IsHenselianVal`, `hHensel`, `hNontriv`, `hFinResidue` | **Theorem 4E:** Unconditional global $W_n$ for ALL binomial curves $Y^a - c X^b$ ($a, b \ge 1, c \in L^\times$, arbitrary $\gcd(a, b) = p^e d_0$, NO splitting hypothesis, all $p \ge 2, n \ge 1$) |
| 44 | L11464 | `def` | `mvLaurent1LocEvalHom` | — | Evaluation hom `AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) →+* L` at `(s, u)` |
| 45 | L11471 | `def` | `mvLaurent1LocWnEval` | — | Witt evaluation `Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)) → Wn p n L` |
| 46 | L13906 | `theorem` | **`rat2_laurent_split_poly_global_infinite_res_Wn`** | `PerfectRing`, `hHensel`, `hNontriv`, **`hFinRes`** (**NO `hFinResidue`, NO `IsHenselianVal`**) | **Theorem 4A:** Master 2-var Laurent × split-polynomial global $W_n$ engine over infinite residue fields (all $r \ge 1, p \ge 2, n \ge 1$) |
| 47 | L14701 | `theorem` | **`rat2_central_hyperplane_arr_infinite_res_Wn`** | `PerfectRing`, `hHensel`, `hNontriv`, **`hFinRes`** (**NO `hFinResidue`, NO `IsHenselianVal`**) | **Theorem 4B:** ALL $r$-line central hyperplane arrangements over infinite residue fields (all $p \ge 2, n \ge 1$) |
| 48 | L15017 | `theorem` | **`rat2_binomial_cusp_coprime_infinite_res_Wn`** | `PerfectRing`, `hHensel`, `hNontriv`, **`hFinRes`** (**NO `hFinResidue`, NO `IsHenselianVal`**) | **Theorem 4C:** ALL coprime binomial cusps $Y^a - c X^b$ ($\gcd(a, b) = 1$) over infinite residue fields (all $p \ge 2, n \ge 1$) |
| 49 | L15180 | `theorem` | **`rat2_tacnode_split_infinite_res_Wn`** | `PerfectRing`, `hHensel`, `hNontriv`, **`hFinRes`** (**NO `hFinResidue`, NO `IsHenselianVal`**) | **Theorem 4D:** ALL split $A_{2k-1}$ tacnodes $(Y - r_1 X^k)(Y - r_2 X^k)$ ($k \ge 1$, incl. inseparable $r_1 = r_2$) over infinite residue fields |
| 50 | L15427 | `theorem` | **`rat2_binomial_curve_split_infinite_res_Wn`** | `PerfectRing`, `hHensel`, `hNontriv`, **`hFinRes`** (**NO `hFinResidue`, NO `IsHenselianVal`**) | **Theorem 4D':** ALL split arbitrary-exponent binomial curves $Y^a - c X^b$ ($\gcd(a, b) = p^e d_0$, $X^{d_0} - c^{1/p^e}$ split over $L$) over infinite residue fields |
| 51 | L15602 | `theorem` | **`finite_union_affine_cosets_Wn_NIP`** | — (purely algebraic!) | **Theorem 5A:** Universal VC-shattering bound proving every `IsFiniteUnionAffineCosetsWn` set is `NIP` under additive Witt translates (all $p \ge 2, n \ge 1$) |
| 52 | L16019 | `theorem` | **`translation_inv_Wn_full_surjective_shattering`** | `PerfectRing`, `hHensel`, `hNontriv`, `hNotTriv` | **Theorem 5B:** Arbitrary $N$-point full surjective shattering into $(W_n(L)/\wp_n W_n(L))^N$ (all $p \ge 2, n \ge 1$) |
| 53 | L16122 | `theorem` | **`translation_inv_Wn_IP_shattering`** | `PerfectRing`, `hHensel`, `hNontriv`, `hNotTriv` | **Theorem 5C:** Parameter-varying $W_n$ Artin–Schreier `IP` shattering of arbitrary $S \subseteq \mathrm{Fin}\, N$ |
| 54 | L16152 | `theorem` | **`translation_inv_Wn_top_layer_IP_shattering`** | `PerfectRing`, `hHensel`, `hNontriv`, `hNotTriv` | **Theorem 5D:** Strict top-layer $W_n$ `IP` shattering (trivial $W_{n-1}$-truncations at every point!) |
| 55 | L16200 | `theorem` | **`pure_rational_1var_Wn_IP_no_equality`** | `PerfectRing`, `hHensel`, `hNontriv`, `hNotTriv` | **Theorem 5E:** Pure existential 1-var rational $W_n$ `IP` shattering with ZERO equality predicate (all $p \ge 2, n \ge 1$) |
| 56 | L16446 | `theorem` | **`rat2_weierstrass_char_ge5_Wn_NIP`** | Same as Theorem 2B (`p ≠ 2, 3`, `hFinResidue`, `IsHenselianVal`) | Direct `NIP` corollary for ALL char $p \ge 5$ 5-coeff Weierstrass cubics |
| 57 | L16469 | `theorem` | **`rat2_affine_line_arrangement_Wn_NIP`** | Same as Theorem 3 (`hFinResidue`, NO `IsHenselianVal`) | Direct `NIP` corollary for ALL finite affine planar line arrangements |

---

## 3. Honest Scope Boundaries & Explicit Mathematical Obstructions

In strict compliance with 1-to-1 mathematical honesty, we record the exact scope boundaries of our theorems and the genuine obstructions uncovered during Wave 10:

1. **Wild Additive Bad-Reduction Weierstrass Cubics in Characteristics $p = 2$ and $p = 3$ (Artin–Schreier Defect Wall):**
   - Our Theorem 2A (`rat2_weierstrass_good_or_mult_global_finite_union_cosets_Wn`, L3231) covers ALL good-reduction and ALL multiplicative/nodal-reduction integral Weierstrass cubics in **every** characteristic $p \ge 2$ (including char-2 ordinary/multiplicative via Corollary 2A.1 at L3278), Corollary 2C (L8056) covers ALL singular cuspidal cubics in **every** characteristic $p \ge 2$, and Theorem 2B (`rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn`, L8001) unconditionally closes **every** 5-coefficient Weierstrass cubic (including ALL additive Kodaira types!) in characteristic $p \ge 5$.
   - What remains open in characteristics $p = 2$ and $p = 3$ is **smooth additive (wild) bad reduction** (e.g., char 2 with $v(c_1) > 0$, or char 3 with $v(c_1^2 + 4 c_2) > 0$ and $\Delta \ne 0$). As explicitly constructed and verified in [`probe2_infinite_res_and_wn_ip.py`](probe2_infinite_res_and_wn_ip.py):
     - **Char 2:** $Y^2 + t X Y + t X^2 + X^3 + t^{100}$ hits an immediate Artin–Schreier defect extension $\alpha^2 + \alpha = t^{-1}$, causing naive Tate / weighted-blowup trees to loop infinitely with step valuations $\gamma_k = 2^{-k}$ (cumulative $12 \sum \gamma_k < 12 < v(\Delta) = 112$) over non-maximally-complete perfect fields such as $\mathbb{F}_2((t))^{\mathrm{perf}}$.
     - **Char 3 ($j = 0$ and $j \ne 0$):** Both $Y^2 - X^3 + t^4 X + t^5$ (giving $X'^3 - X' - t^{-1}$, pseudo-Cauchy valuations $-3^{-k} \to 0^-$) and $Y^2 - X^3 - t^3 X^2 - t^2$ (discovered by `probe2`, hitting a wild cubic limit at $v(u) = 11/6$ with approximant valuations $13/9, 46/27, 145/81, \dots \to 11/6$) exhibit immediate Artin–Schreier defect extensions. Resolving wild additive char-2/3 cubics therefore requires genuinely new Kaplansky immediate-extension / defect-ball machinery beyond finite blowup trees.

2. **Splitting Hypothesis in Infinite-Residue Theorem 4D' vs. Unconditional Theorem 4E:**
   - For arbitrary binomial curves $Y^a - c X^b$ ($a, b \ge 1, c \in L^\times$, $\gcd(a, b) = p^e d_0$):
     - **Theorem 4E (`rat2_binomial_curve_general_global_Wn`, L11174)** requires **NO splitting hypothesis** on $X^{d_0} - c^{1/p^e}$ at all, using `IsHenselianVal v` + `hFinResidue` (finite residue field).
     - **Theorem 4C (`rat2_binomial_cusp_coprime_infinite_res_Wn`, L15017)** requires **NO splitting hypothesis**, **NO `hFinResidue`** (uses ONLY `hFinRes`), and **NO `IsHenselianVal v`**, for all coprime pairs $\gcd(a, b) = 1$.
     - **Theorem 4D' (`rat2_binomial_curve_split_infinite_res_Wn`, L15427)** drops BOTH `hFinResidue` (using ONLY `hFinRes`) AND `IsHenselianVal v` for arbitrary $\gcd(a, b) = p^e d_0$, assuming $X^{d_0} - c^{1/p^e}$ splits into distinct linear factors over $L$ (which holds automatically whenever $L$ has an algebraically closed residue field and $p \nmid d_0$ — e.g. $L = \overline{\mathbb{F}}_p((t))^{\mathrm{perf}}$ — since $d_0$-th roots exist in $L$). Removing the splitting hypothesis over general infinite-residue fields where $X^{d_0} - c^{1/p^e}$ has non-split irreducible factors over $L$ remains an open Frontier B direction.
   - Similarly, Theorem 3 (`rat2_affine_line_arrangement_global_finite_union_cosets_Wn`, L10432) uses `hFinResidue` (for general non-central crossing arrangements, ZERO `IsHenselianVal v`), while Theorem 4B (`rat2_central_hyperplane_arr_infinite_res_Wn`, L14701) drops `hFinResidue` → `hFinRes` for all central arrangements. Extending `hFinRes` to general non-central affine arrangements and general smooth curves over infinite residue fields (where an infinite residue field can have infinitely many residue points on a curve without a single split rational fiber) is a natural Wave 11 target.

3. **Non-Separable / Higher-Order Tacnodes:**
   - Theorem 2D (`rat2_tacnode_global_finite_union_cosets_Wn`, L8093) covers non-split quadratic $A_{2k-1}$ tacnodes $Y^2 + c_1 X^k Y - c_2 X^{2k}$ with unit discriminant $c_1^2 + 4 c_2 \in \mathcal{O}_L^\times$ (using `IsHenselianVal v` + `hFinResidue`).
   - Theorem 4D (`rat2_tacnode_split_infinite_res_Wn`, L15180) covers ALL split $A_{2k-1}$ tacnodes $(Y - r_1 X^k)(Y - r_2 X^k)$ — including inseparable char-2 double tacnodes $r_1 = r_2$ — using ONLY `hFinRes` and ZERO `IsHenselianVal v`.

---

## 4. Verification & Self-Audit Summary

All verification commands were executed on the final version of `W10PerfectBivarGeneral.lean`:

1. **Lean typecheck (`autoImplicit=false`, `relaxedAutoImplicit=false`, NO `lake build`):**
   ```bash
   lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W10PerfectBivarGeneral.lean
   ```
   - **Result:** Exit code `0`, **0 bytes output** (0 errors, 0 warnings, 0 info).
   - **Size:** `16,497` lines, `57` public declarations.
2. **Comment-inclusive forbidden-token scan** (`sorry`, `admit`, `\baxiom\b`, `\bopaque\b`, `\bunsafe\b`, `implemented_by`, `native_decide`, `\bpartial\b`, `set_option`, `maxHeartbeats`, `dbg_trace`):
   - **Result:** **0 hits** across all 16,497 lines.
3. **Exhaustive `#print axioms` audit on 100% (57/57) of public declarations:**
   - **Result:** Every single public declaration depends strictly on `⊆ [propext, Classical.choice, Quot.sound]` (`weierstrass_euler_identity` depends only on `[propext, Quot.sound]`; all other 56 depend on `[propext, Classical.choice, Quot.sound]`), zero `sorryAx`, zero custom axioms.
4. **Python probes under `/opt/homebrew/bin/python3 -W error`:**
   - `probe1_weierstrass_arrangements_cusps.py`: **Exit code 0** (`ALL PROBE 1 CHECKS PASSED!`).
   - `probe2_infinite_res_and_wn_ip.py`: **Exit code 0** (`ALL PROBE 2 CHECKS PASSED!`).
5. **Repository hygiene:** Only `MVLean/Research/LaurentDecidability/W10PerfectBivarGeneral.lean` and `MVLean/Research/Wave10/perf_bivar_general/` (`REPORT.md`, `probe1_weierstrass_arrangements_cusps.py`, `probe2_infinite_res_and_wn_ip.py`) were created/modified by Pod 4.
