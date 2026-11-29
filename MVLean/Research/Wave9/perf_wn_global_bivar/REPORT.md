# Wave 9 (Pod 4 — `w9-perf-wn-global-bivar`): Research & Formalization Report

**Module:** `MVLean/Research/LaurentDecidability/W9PerfectWnGlobalBivar.lean` (11,567 lines; 107 public declarations: 39 `theorem`, 50 `lemma`, 13 `def`, 5 `noncomputable def`; plus 26 private helper lemmas)  
**Python Probes:** `MVLean/Research/Wave9/perf_wn_global_bivar/probe1_wn_global_and_bivar.py`, `probe2_bivar_counterexample_hunt.py`  
**Verification Status:**
- `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W9PerfectWnGlobalBivar.lean` exits `0` with `0` bytes of output (**0 errors, 0 warnings, 0 info**).
- Forbidden-token scan (`sorry|admit|\baxiom\b|\bopaque\b|\bunsafe\b|implemented_by|native_decide|\bpartial\b|set_option|maxHeartbeats|dbg_trace`): **0 hits** (even comment-inclusive).
- `#print axioms` audit across **107/107** public declarations: strictly `⊆ [propext, Classical.choice, Quot.sound]`.
- Both Python probes pass with exit code `0` under `/opt/homebrew/bin/python3 -W error`.

---

## 1. Executive Summary (Frontier B — Targets 4A & 4B)

Building on Wave 8's `W8PerfectRationalWn.lean` (which closed global 1-variable rational $W_1$, 1-variable rational $W_n$ pole-free shells, multivariable Laurent $W_n$, and zero-Galois Witt descent), this module closes **both** Wave 9 Frontier B targets across **all Witt lengths $n \ge 1$ and all primes $p \ge 2$**:

1. **Target 4A — Complete Global 1-Variable General Rational All-Length $W_n$ Classification (§1–§2, ALL $n \ge 1$, ALL $p \ge 2$):**
   - Lifts both core Berkovich rigidity pillars from $W_1$ to **every Witt length $n \ge 1$**:
     - `rat1_annulus_collapsed_offset_Wn` (`L1035`): **Open-Annulus Constant-Offset Theorem for $W_n$** — for any pole partition $P_{\mathrm{in}} \sqcup P_{\mathrm{out}}$, there is a single constant $C_{\mathrm{ann}} \in W_n(E)$ such that every collapsed basepoint $x_0 \in L$ in the open annulus satisfies $W(x_0) - C_{\mathrm{ann}} \in W_n(\mathcal{O}_E) + \wp_n(W_n(E))$ (proved via the $M = \max(M_1, M_2)$ uniform Laurent-truncation cancellation across arbitrary open annuli).
     - `rat1_vertex_sphere_collapsed_Wn` (`L3323`): **Vertex-Sphere Gauss-Residue Rigidity Theorem for $W_n$** — at every Berkovich vertex sphere $\mathrm{addVal}_{v_E}(x_0 - \alpha_{j_0}) = \mathrm{addVal}_{v_E}(\pi_v)$, there exist a constant $C_{\mathrm{vert}} \in W_n(E)$ and a finite exceptional set `Bad : Finset E` of residue balls (NO finite-residue-field assumption needed!) such that every collapsed $x_0$ outside `Bad` satisfies $W(x_0) - C_{\mathrm{vert}} \in W_n(\mathcal{O}_E) + \wp_n(W_n(E))$, proved by inductive `VShift` Witt layer-peeling (`vertex_sphere_Rvert_collapsed_Wn`, `L2915`) coupled with `vertex_sphere_pureE_neg_coeff_bad_balls` (`L2572`, integrating `@helper-bee` `#73`).
   - Closes all five master global 1-variable rational $W_n$ theorems (ZERO `hNotTriv` hypothesis; covers both finite and infinite residue fields satisfying `hFinRes_E`):
     - `rat1_general_global_finite_union_cosets_Wn` (`L3474`): arbitrary pole-free-ball-invariant domains $D \subseteq \{x \in L \mid G(x) \ne 0\}$, split or non-split $G \in L[X]$, ALL $n \ge 1, r \ge 1$.
     - `rat1_general_full_domain_finite_union_cosets_Wn` (`L3838`): full pole-free domain $\{x \in L \mid G(x) \ne 0\}$, ALL $n \ge 1, r \ge 0$ (including $r = 0$ polynomial case).
     - `rat1_split_global_finite_union_cosets_Wn` (`L3916`): pure-$L$ specialization ($E = L$, only `hHensel`, `hNontriv`, `hFinRes` over $L$) when $G$ splits over $L$.
     - `rat1_poly_frac_global_finite_union_cosets_Wn` (`L3938`): localization-free ordinary fraction tuples `f g : Fin m → Fin n → Polynomial L` on $\{x \in L \mid \forall i\,j,\, g_{i,j}(x) \ne 0\}$.
     - `rat1_poly_frac_ball_annulus_finite_union_cosets_Wn` (`L3997`): arbitrary valuation-defined punctured balls and annuli $\{x \in L \mid (\forall i\,j,\, g_{i,j}(x) \ne 0) \land x \ne x_c \land \mathrm{addVal}_v(x - x_c) \in I\}$ for any $I \subseteq \mathbb{R}$.

2. **Target 4B — Universal Multivariate Tropical & 2-Variable Hensel-Smooth $W_n$ Engines + Sweeping Global 2-Variable Curve & Arrangement $W_n$ Classifications + Sharp Perfection vs. Imperfect Boundary (§3–§4, ALL $n \ge 1$, ALL $p \ge 2$):**
   - **Universal Tropical Engine (§3.1):** `mvRat_tropical_monomial_dom_finite_union_cosets_Wn` (`L4347`) and `mvRat_tropical_complement_finite_union_cosets_Wn` (`L4805`) prove that for **EVERY** dimension $k$, **EVERY** Witt length $n \ge 1$, and **EVERY** polynomial $G \in L[X_1, \dots, X_k]$ (arbitrary degree, smooth or singular), the joint $W_n$-image of any rational Witt tuple on the entire open tropical complement $D_{\mathrm{trop}}(G) \subseteq (L^\times)^k$ is **always** a finite union of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets (requiring ONLY `hFinRes`, NO `IsHenselianVal v`).
   - **Universal Hensel-Smooth Box Engine (§3.2):** Via the abstract Laurent-approximable family engine `mvLaurent_approx_family_finite_union_cosets_Wn` (`L4965`) and simplified Newton contraction `smoothNewtonPoly` / `hensel_smooth_exists_unique` / `hensel_smooth_root_val_ge` / `hensel_smooth_newton_contraction` (`L5327–L5704`, integrating `@helper-bee` `#79`), **Theorem 3E** `rat2_smooth_integral_box_finite_union_cosets_Wn` (`L6934`) proves finite-union-of-affine-$\mathbb{Z}/p^n\mathbb{Z}$-cosets on the ENTIRE integral box $\{(x, y) \in \mathcal{O}_L^2 \mid G(x, y) \ne 0\}$ for **EVERY** integral curve $G \in \mathcal{O}_L[X, Y]$ of **ARBITRARY DEGREE** that is residually smooth mod $\mathfrak{m}_L$, under `IsHenselianVal v`, `hHensel`, `hNontriv`, and `hFinResidue` (finite residue field representatives $R$, whereas local smooth-ball Theorem 3D needs only `IsHenselianVal v` + `hFinRes`), for ALL $n \ge 1, p \ge 2$.
   - **Sweeping Global 2-Variable Curve & Arrangement $W_n$ Classifications (§4, ALL $n \ge 1, p \ge 2$):**
     - **Theorem 4A** `rat2_poly_graph_global_finite_union_cosets_Wn` (`L7267`): arbitrary polynomial graphs $Y - P(X)$ (only `hFinRes`, no `IsHenselianVal v`).
     - **Theorem 4B** `rat2_wild_inseparable_line_global_finite_union_cosets_Wn` (`L7408`): wild purely inseparable curves $a Y^{p^k} + b X^{p^k} + c$ ($a \ne 0 \lor b \ne 0$, all $k \ge 0$; only `hFinRes`, no `IsHenselianVal v`).
     - **Theorem 4C** `rat2_central_hyperplane_arr_global_finite_union_cosets_Wn` (`L7568`): arbitrary finite central hyperplane arrangements $\prod_{j=1}^r (a_j X + b_j Y)$ (all $r \ge 0$; `hFinResidue`, no `IsHenselianVal v`).
     - **Theorem 4D** `rat2_cuspidal_cubic_global_finite_union_cosets_Wn` (`L8107`): cuspidal cubic $Y^2 - X^3$ (`hFinResidue`, no `IsHenselianVal v`).
     - **Theorem 4E** `rat2_triangle_hyperplane_arr_global_finite_union_cosets_Wn` (`L9031`): non-concurrent 3-line triangle arrangement $X \cdot Y \cdot (X + Y - 1)$ (`hFinResidue`, no `IsHenselianVal v`).
     - **Theorem 4F** `rat2_weierstrass_exterior_finite_union_cosets_Wn` (`L9896`): universal exterior $\{(x, y) \in L^2 \mid \neg \mathrm{HasValGe}\,v\,x\,0 \lor \neg \mathrm{HasValGe}\,v\,y\,0,\, G(x, y) \ne 0\}$ for **EVERY** integral 5-coefficient Weierstrass cubic $Y^2 + c_1 XY + c_3 Y - X^3 - c_2 X^2 - c_4 X - c_6$ ($c_i \in \mathcal{O}_L$), via the infinity formal-group chart $X = S^{-2} U,\, Y = S^{-3} U$.
     - **Theorem 4G** `rat2_weierstrass_smooth_global_finite_union_cosets_Wn` (`L10408`): full global $L^2 \setminus \{G = 0\}$ $W_n$ classification for EVERY residually smooth integral 5-coefficient Weierstrass cubic (which covers both residually smooth **ordinary** char-2 elliptic curves with $c_1 \in \mathcal{O}_L^\times$ and supersingular ones), with explicit corollaries for **every char-2 supersingular good-reduction elliptic curve** $Y^2 + Y - X^3 - aX - b$ ($a_1 = 0, a_3 = 1$, Hasse invariant $a_1 = 0$, $j = 0$; `rat2_elliptic_char2_global_finite_union_cosets_Wn`, `L10465`) and **every odd-$p$ good-reduction elliptic curve** $Y^2 - X^3 - aX - b$ with $4a^3 + 27b^2 \in \mathcal{O}_L^\times$ (`rat2_elliptic_odd_good_red_global_finite_union_cosets_Wn`, `L10530`).
     - **Theorem 4H** `rat2_nodal_cubic_global_finite_union_cosets_Wn` (`L10683`): full global $W_n$ classification for the nodal cubic $Y^2 - X^3 - X^2$ across ALL characteristics $p \ge 2$ (including characteristic 2!) by combining Theorem 4F, smooth/unit-const cells away from $(0, 0)$, and the exact blowup $Y = XT$ linearizing $G(X, XT) = X^2(T^2 - 1 - X)$ at the node.
   - **Sharp All-Prime Perfection vs. Imperfect Boundary on Bad-Reduction Elliptic Family (Theorems 4I.1 & 4I.2, motivated by `dreamer-bee-w9` `#76`/`#81`):**
     - For the explicit all-prime family $G_\pi(S, U) = S^p (U^p - U) + \pi^{-2} S^{p+1} - 2 \pi^{-1} S^p + 1$ (specializing identically to $S^2(U^2 - U) - \pi^{-2} S^3 + 1$ at $p = 2$) and the 2-component map $F(s, u) = (s / \pi^2,\, s^p / G_\pi(s, u))$:
       - **Theorem 4I.1** `rat2_bad_red_elliptic_perfection_surjective_W1` (`L11329`): over **ANY** perfect valued field `(L, v)` (`[PerfectRing L p]`, `hHensel`, `π ≠ 0`, `v π < 1` — NO `IsHenselianVal v`, NO `hFinRes`!), $F$ is **GLOBALLY $W_1$-SURJECTIVE** onto $(L / \wp(L))^2$.
       - **Theorem 4I.2** `rat2_bad_red_elliptic_imperfect_obstruction` (`L11492`): over **ANY** $\mathbb{Z}$-valued field (`hZval : ∀ x ≠ 0, ∃ k : ℤ, addVal v x = k * addVal v π`, e.g., imperfect $\mathbb{F}_p((t))$ with $\pi = t$) with `hHensel`, whenever $a \in L$ has no Artin–Schreier equivalent of valuation $\ge -v(\pi)$ (`ha_obs`, e.g., $a = t^{-m}$ with $m \ge 2,\, p \nmid m$), every point $(s, u)$ satisfying $s / \pi^2 \equiv_{\wp} a$ is **FORCED** to satisfy $s^p / G_\pi(s, u) \in \mathcal{O}_L + \wp(L)$. Thus perfection is genuinely required for the global rational $W_1$-collapse even on a fixed-denominator 2-variable elliptic curve!

---

## 2. Architecture & Complete 1-to-1 Declaration Map

### Section 1: $L \to E$ $W_n$ Lift & Polynomial Artin–Schreier–Witt Reduction (L48–L960)
| Declaration | Line | Kind | Role & Exact Scope |
|---|---|---|---|
| `addVal_algebraMap_ext` / `hasValGe_algebraMap_ext` / `hasValGt_algebraMap_ext` | L57 / L68 / L73 | `lemma` | Valuation transport along $L \hookrightarrow E$ under `hv_ext` |
| `locWnMapExt` / `locWnEvalE` / `coeff_*` / `locWnEvalE_locWnMapExt` | L79–L100 | `def`/`lemma` | Localization $W_n$ extension map `Wn p n (Localization.Away G) → Wn p n (Localization.Away (G.map ...))` and evaluation at $y \in E$ |
| `map_asReduce_eq` | L112 | `lemma` | Commutation of `asReduce p` with polynomial base change `Polynomial.map` |
| `exists_polyWnReduce` | L139 | `theorem` | Canonical Artin–Schreier–Witt decomposition $W - C - R = \wp_n(U)$ on `Wn p n (Polynomial L)` via `wn_init_add_VShift` |
| `rat1_poly_approx_ge_LE` | L231 | `lemma` | Arbitrary-precision $L$-polynomial approximation of `Localization.Away G` over $E$ on pole-free $E$-balls |
| `rat1_collapsed_L_imp_collapsed_E_Wn` | L405 | `theorem` | Descent of $L$-ball $W_n$-collapse to $E$-ball $W_n$-collapse (`hn`-free, all $n \ge 0$, `hr : 1 ≤ r`) |
| `mvLaurent_collapsed_R_in_ball` | L787 | `lemma` | Monomial valuation bound for collapsed multivariable Laurent $W_n$ vectors on $B^\circ(\mathbf{x}_0, \boldsymbol{\rho})$ |
| `wn_add_hasValGe_zero` / `wn_sub_hasValGe_zero` | L927 / L944 | `lemma` | Closure of $W_n(\mathcal{O}_L)$ under Witt addition and subtraction |

### Section 2: Target 4A — Global 1-Variable General Rational All-Length $W_n$ Classification (L961–L4089)
| Declaration | Line | Kind | Role & Exact Scope |
|---|---|---|---|
| `poly_eval_diff_gt_of_bound` / `poly_eval_ge_of_bound` | L974 / L1008 | `lemma` | Ultrametric polynomial continuity bounds on balls |
| `rat1_annulus_collapsed_offset_Wn` | L1035 | `theorem` | **Open-Annulus Constant-Offset Theorem for ALL $n \ge 1$**: uniform $C_{\mathrm{ann}} \in W_n(E)$ on every Berkovich open annulus |
| `loc_eq_of_eval_eq` | L1462 | `lemma` | Identity of `Localization.Away G` elements agreeing pointwise on an infinite field |
| `vertex_sphere_uniform_rat_approx_Wn` | L1504 | `theorem` | Uniform vertex-sphere rational approximation of `W` by a reduced-poles Witt vector `H` over `Reps` |
| `vertex_sphere_pureE_neg_coeff_bad_balls` | L2572 | `theorem` | Finite exceptional residue balls `Bad : Finset E` for negative-valuation fraction-decomposition coefficients (credits `@helper-bee` `#73`) |
| `vertex_sphere_Rvert_collapsed_Wn` | L2915 | `theorem` | Inductive `VShift` Witt layer-peeling on vertex spheres for ALL $n \ge 0$ |
| `rat1_vertex_sphere_collapsed_Wn` | L3323 | `theorem` | **Vertex-Sphere Gauss-Residue Rigidity Theorem for ALL $n \ge 1$**: uniform `C_vert : Wn p n E` + finite `Bad : Finset E` |
| `inWnWP_all_of_inWP_all` | L3441 | `lemma` | Degenerate trivial-AS collapse: $(\forall u,\, \mathrm{InWP}\,p\,u) \implies \forall w \in W_n(L),\, \mathrm{InWnWP}\,p\,n\,w$ |
| `rat1_general_global_finite_union_cosets_Wn` | L3474 | `theorem` | **Master Target 4A Theorem:** global 1-var rational $W_n$ finite union of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets on ANY pole-free-ball-invariant domain $D \subseteq L$ (`hr : 1 ≤ r`, `hn : 1 ≤ n`, `hFinRes_E`) |
| `rat1_general_full_domain_finite_union_cosets_Wn` | L3838 | `theorem` | Full pole-free domain $\{x \in L \mid G(x) \ne 0\}$, ALL $r \ge 0, n \ge 1$ |
| `rat1_split_global_finite_union_cosets_Wn` | L3916 | `theorem` | Pure-$L$ specialization ($E = L$, `hFinRes` over $L$) for split $G \in L[X]$ |
| `rat1_poly_frac_global_finite_union_cosets_Wn` | L3938 | `theorem` | Localization-free ordinary fraction tuples $(f_{i,j}(X)/g_{i,j}(X))$ on $\{x \mid \forall i\,j,\, g_{i,j}(x) \ne 0\}$ |
| `rat1_poly_frac_ball_annulus_finite_union_cosets_Wn` | L3997 | `theorem` | Arbitrary valuation-defined punctured balls & annuli $\{x \mid (\forall i\,j,\, g_{i,j}(x) \ne 0) \land x \ne x_c \land \mathrm{addVal}_v(x - x_c) \in I\}$ |

### Section 3: Universal Multivariate Tropical & 2-Variable Hensel-Smooth $W_n$ Engines (L4090–L7041)
| Declaration | Line | Kind | Role & Exact Scope |
|---|---|---|---|
| `IsFiniteUnionAffineCosetsWn` / `*_or` / `*_false` / `*_biUnion` | L4102–L4139 | `def`/`lemma` | Standardized finite-union-of-affine-$\mathbb{Z}/p^n\mathbb{Z}$-cosets predicate & Boolean closure |
| `mvLaurentLocEvalHom` / `mvLaurentLocWnEval` / `mvPolyToLaurent` | L4158–L4200 | `def`/`lemma` | Evaluation homomorphisms & polynomial-to-Laurent embedding |
| `IsTermwiseMonomialDom` / `*_one` / `*_single` / `*_mul` / `*_prod` | L4225–L4286 | `def`/`lemma` | Termwise monomial-dominance predicate on `MvLaurent k L` and multiplicative closure |
| `mvRat_tropical_monomial_dom_finite_union_cosets_Wn` | L4347 | `theorem` | **Theorem 3A (Universal Tropical Dominance $W_n$ Engine):** ALL $k, n \ge 1$, `hFinRes`, NO `IsHenselianVal v` |
| `mvRat_tropical_complement_finite_union_cosets_Wn` | L4805 | `theorem` | **Theorem 3B (Universal Tropical Complement $W_n$ Theorem):** ANY $G \in L[X_1, \dots, X_k]$ on $D_{\mathrm{trop}}(G) \subseteq (L^\times)^k$, ALL $k, n \ge 1$, `hFinRes`, NO `IsHenselianVal v` |
| `mvLaurent_approx_family_finite_union_cosets_Wn` | L4965 | `theorem` | **Theorem 3C (Abstract Laurent-Approximable Family $W_n$ Engine):** ballwise-thresholded Laurent approximations yield finite unions of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets |
| `mvPolyLocEvalHom` / `mvPolyLocWnEval` / `mvPolyLocPullback` / `mvPolyLocPullbackLaurent` | L5176–L5294 | `def`/`lemma` | Functorial polynomial & Laurent pullbacks on `Localization.Away G` (`mvPolyLocEvalHom` `L5176`, `mvPolyLocWnEval` `L5199`) |
| `smoothNewtonPoly` | L5327 | `noncomputable def` | Simplified Newton iteration polynomial $Y_M(X, Z) \in L[X, Z]$ (`Y_{M+1} = Y_M - u_0^{-1}(G(X, Y_M) - Z)`) |
| `hensel_smooth_exists_unique` / `hensel_smooth_root_val_ge` / `hensel_smooth_newton_contraction` | L5609 / L5666 / L5704 | `theorem` | Hensel unique lifting, valuation lower bound, and contraction $\mathrm{val}(Y_M(x, G(x, y)) - y) \ge (M + 1)\varepsilon$ (integrates `@helper-bee` `#79`) |
| `rat2_hensel_smooth_nz_ball_finite_union_cosets_Wn` / `*_x0_slice_*` / `*_full_ball_*` / `*_full_ball_swap_*` | L5850–L6259 | `theorem` | **Theorem 3D (Hensel-Smooth Ball $W_n$ Straightening):** $\mathfrak{m}_L^2 \setminus \{G = 0\}$ for ALL $n \ge 1$ under `IsHenselianVal v` + `hFinRes` |
| `rat2_unit_const_ball_finite_union_cosets_Wn` / `*_xnz_ball_*` | L6476 / L6690 | `theorem` | Unit-constant ball $W_n$ theorems ($G(0, 0) \in \mathcal{O}_L^\times$, ALL $n \ge 1$, `hFinRes`, NO `IsHenselianVal v`) |
| `mvPoly2_shift_int` | L6882 | `lemma` | Integrality preservation under integral translation $(X, Y) \mapsto (a + X, b + Y)$ |
| `rat2_smooth_integral_box_finite_union_cosets_Wn` | L6934 | `theorem` | **Theorem 3E (General Smooth Integral Box $W_n$ Theorem):** ANY arbitrary-degree residually smooth $G \in \mathcal{O}_L[X, Y]$ on $\mathcal{O}_L^2 \setminus \{G = 0\}$, ALL $n \ge 1, p \ge 2$, under `IsHenselianVal v` + `hFinResidue` |

### Section 4: Target 4B — Global 2-Variable Curve & Arrangement $W_n$ Classifications & Perfection Boundary (L7042–L11567)
| Declaration | Line | Kind | Exact Curve / Family & Hypotheses |
|---|---|---|---|
| `rat2_laurent_monomial_chart_Wn` / `rat2_laurent_unit_chart_Wn` | L7181 / L7238 | `theorem` | Reusable chart pullbacks from `Localization.Away G` to `MvLaurent k L` |
| `rat2_poly_graph_global_finite_union_cosets_Wn` | L7267 | `theorem` | **Theorem 4A:** $G = Y - P(X)$ (any $P \in L[X]$), ALL $n \ge 1, p \ge 2$; `hFinRes`, NO `IsHenselianVal v` |
| `rat2_wild_inseparable_line_global_finite_union_cosets_Wn` | L7408 | `theorem` | **Theorem 4B:** $G = a Y^{p^k} + b X^{p^k} + c$ ($a \ne 0 \lor b \ne 0$, any $k \in \mathbb{N}$), ALL $n \ge 1, p \ge 2$; `hFinRes`, NO `IsHenselianVal v` |
| `rat2_central_hyperplane_arr_global_finite_union_cosets_Wn` | L7568 | `theorem` | **Theorem 4C:** $G = \prod_{j=1}^r (a_j X + b_j Y)$ ($a_j \ne 0 \lor b_j \ne 0$, any $r \in \mathbb{N}$), ALL $n \ge 1, p \ge 2$; `hFinResidue`, NO `IsHenselianVal v` |
| `rat2_cuspidal_cubic_global_finite_union_cosets_Wn` | L8107 | `theorem` | **Theorem 4D:** $G = Y^2 - X^3$, ALL $n \ge 1, p \ge 2$; `hFinResidue`, NO `IsHenselianVal v` |
| `rat2_triangle_hyperplane_arr_global_finite_union_cosets_Wn` | L9031 | `theorem` | **Theorem 4E:** $G = X \cdot Y \cdot (X + Y - 1)$ (3 non-concurrent lines), ALL $n \ge 1, p \ge 2$; `hFinResidue`, NO `IsHenselianVal v` (uses `private lemma rat2_triangle_unit_pos_Wn`, `L8533`) |
| `weierstrassPoly` / `weierstrassInfPoly` / `weierstrassSInv` / `mvPolyLocPullbackWeierstrassInf` | L9667–L9826 | `noncomputable def`/`lemma` | General 5-coefficient Weierstrass cubic $G = Y^2 + c_1 XY + c_3 Y - X^3 - c_2 X^2 - c_4 X - c_6$, infinity chart $H(S, U)$, and localization pullback |
| `rat2_weierstrass_exterior_finite_union_cosets_Wn` | L9896 | `theorem` | **Theorem 4F:** Universal exterior $\{(x, y) \mid x \notin \mathcal{O}_L \lor y \notin \mathcal{O}_L,\, G(x, y) \ne 0\}$ for ALL integral 5-coeff Weierstrass cubics, ALL $n \ge 1, p \ge 2$; `IsHenselianVal v`, `hFinResidue` |
| `rat2_weierstrass_smooth_global_finite_union_cosets_Wn` | L10408 | `theorem` | **Theorem 4G:** Full global $L^2 \setminus \{G = 0\}$ for ALL residually smooth integral 5-coeff Weierstrass cubics (including both residually smooth **ordinary** char-2 curves with $c_1 \in \mathcal{O}_L^\times$ and supersingular ones), ALL $n \ge 1, p \ge 2$; `IsHenselianVal v`, `hFinResidue` |
| `rat2_elliptic_char2_global_finite_union_cosets_Wn` | L10465 | `theorem` | **Corollary 4G.1:** Char-2 **supersingular** good-reduction elliptic curves $Y^2 + Y - X^3 - a X - b$ ($a_1 = 0, a_3 = 1$, Hasse invariant $0$, $j = 0$; $p = 2$, $a, b \in \mathcal{O}_L$, ALL $n \ge 1$) |
| `rat2_elliptic_odd_good_red_global_finite_union_cosets_Wn` | L10530 | `theorem` | **Corollary 4G.2:** Odd-$p$ good-reduction elliptic curves $Y^2 - X^3 - a X - b$ ($p \ne 2$, $a, b \in \mathcal{O}_L$, $4a^3 + 27b^2 \in \mathcal{O}_L^\times$, ALL $n \ge 1$) |
| `rat2_nodal_cubic_global_finite_union_cosets_Wn` | L10683 | `theorem` | **Theorem 4H:** Nodal cubic $Y^2 - X^3 - X^2$, ALL $n \ge 1, p \ge 2$ (both char 2 and odd $p$); `IsHenselianVal v`, `hFinResidue` |
| `rat2_bad_red_elliptic_perfection_surjective_W1` | L11329 | `theorem` | **Theorem 4I.1:** Global $W_1$-surjectivity of $(s/\pi^2,\, s^p/G_\pi(s, u))$ on $G_\pi(S, U) = S^p(U^p-U) + \pi^{-2} S^{p+1} - 2\pi^{-1} S^p + 1$ over ANY perfect `(L, v)` (`[PerfectRing L p]`, `hHensel`, `π ≠ 0`, `v π < 1`, ALL $p \ge 2$) |
| `rat2_bad_red_elliptic_imperfect_obstruction` | L11492 | `theorem` | **Theorem 4I.2:** Exact imperfect $\mathbb{Z}$-valued obstruction: for any $a$ with `ha_obs`, $s/\pi^2 \equiv_{\wp} a \implies s^p/G_\pi(s, u) \in \mathcal{O}_L + \wp(L)$ (ALL $p \ge 2$) |

---

## 3. Computational Probes & Key Mathematical Discoveries

Both Python probes pass with exit code `0` under `/opt/homebrew/bin/python3 -W error`:

1. **`probe1_wn_global_and_bivar.py`:**
   - **Test 1 ($W_2$ Open-Annulus $M = \max(M_1, M_2)$ Audit):** Verified exact $W_2$ constant-cancellation invariance on both outer annuli ($M = 4 \dots 32$) and middle open annuli ($0 < \rho < 2$, $P_{\mathrm{in}} = \{0, t^2\}, P_{\mathrm{out}} = \{1\}$).
   - **Test 2 (All-Prime Bad-Reduction Elliptic Curve $G_t$):** Verified for $p \in \{2, 3, 5\}$ that formalizing $G_t(S, U) = S^p(U^p - U) + t^{-2} S^{p+1} - 2t^{-1} S^p + 1$ yields the exact all-prime identity $G_t(s, u)/s^p = (u + s^{-1})^p - (u + s^{-1}) + (s - t)^2 / (t^2 s)$, catching a subtle char-2-only artifact in naive $s/t^2 - 1/s$ where the linear $2\varepsilon/t^2$ term fails to cancel in odd characteristic!
   - **Test 3 (Simplified Newton Contraction):** Verified $\mathrm{val}(Y_M(x, G(x, y)) - y) \ge (M+1)\varepsilon_0$ for $M = 0 \dots 5$ on both char-2 smooth elliptic $Y^2 + Y - X^3 - t$ and odd-$p$ ($p = 3$) infinity formal-group chart $H(S, W)$.
   - **Test 4 (3-Line Triangle Chart Partition Audit):** Exhaustively verified the **9-stratum** chart partition (`V00`, `V10`, `V01`, `Outer_lt`, `Outer_gt`, `Outer_line`, `Outer_gen`, `Unit_line`, `Unit_box`) for $X \cdot Y \cdot (X + Y - 1)$ across $p \in \{2, 3, 5\}$ (grouped into 7 pieces `hP1`–`hP7` in Theorem 4E), catching and classifying the subtle edge strata $(v(x) = 0, v(y) > 0, \bar{x} \ne 1)$ and $(v(x) = v(y) = 0, v(x+y-1) > 0)$ as clean normal-crossing charts.

2. **`probe2_bivar_counterexample_hunt.py`:**
   - **Test 1 ($W_2$ Vertex-Sphere Layer-Peeling):** Confirmed in char 3 that layer-1 carry is NOT automatically collapsed at exceptional residue balls (9 nontrivial canonical terms, min valuation $-20/3$), validating the necessity of layer-by-layer `Bad` finsets in `vertex_sphere_Rvert_collapsed_Wn`.
   - **Test 2 (Counterexample Hunt on Fixed-Denominator 2-Var Rational Tuples):** Probed residually anisotropic cubic $X^3 + X Y^2 + Y^3$ over $\mathbb{F}_2$, coupled non-linear poles $(1/(X - Y), 1/(Y^2 - X^3))$ over $\mathbb{F}_3((t))^{\mathrm{perf}}$ (hitting all $81/81$ classes mod $0, -1$), and the imperfect obstruction $t^{-m}$ ($m = 3$ for $p = 2, 5$; $m = 2$ for $p = 3$) on $G_t$. **No fixed-denominator 2-variable rational counterexample to finite-union affineness was found over perfect $(L, v)$ with finite residue field; every tested singular, coupled, and wild inseparable family stayed a finite union of affine cosets**, contrasting sharply with both imperfect $\mathbb{F}_p((t))$ (Theorem 4I.2) and parameter-varying poles (Wave 8's `translation_inv_W1_IP_shattering`).
   - **Test 3 (Nodal Cubic Linearization):** Confirmed for $p \in \{2, 3, 5\}$ that $Y^2 - X^3 - X^2$ linearizes both at infinity ($S^{-6} U^2(1 - U - S^2)$) and at the node $(0, 0)$ ($X^2(T^2 - 1 - X)$), enabling Theorem 4H uniformly across all primes $p \ge 2$.

---

## 4. Swarm Collaboration Credits & Honest Open Frontiers

- **Swarm Credits:**
  - `@helper-bee`: `#73` (`vertex_sphere_pureE_neg_coeff_bad_balls`, integrated at `L2572`) and `#79` (`smoothNewtonPoly` / `hensel_smooth_exists_unique` / `hensel_smooth_root_val_ge` / `hensel_smooth_newton_contraction`, integrated at `L5327–L5765`).
  - `dreamer-bee-w9`: `#76` and `#81`, which motivated the bad-reduction elliptic perfection-vs.-imperfect boundary analysis (Theorems 4I.1 & 4I.2).
- **Honest Scope Boundaries & Open Frontier (Wave 10+):**
  - Target 4A (global 1-variable general rational all-length $W_n$ classification) is **100% closed** in full generality (all $n \ge 1$, all $p \ge 2$, split & non-split denominators, arbitrary pole-free-ball-invariant domains, finite & infinite residue fields satisfying `hFinRes_E`).
  - Target 4B proves all-length $W_n$ finite-union affineness for: the entire tropical complement of ANY $k$-variable polynomial (Theorem 3B); the entire integral box of ANY arbitrary-degree residually smooth 2-variable curve under `IsHenselianVal v` + `hFinResidue` (Theorem 3E); and **global** $L^2 \setminus \{G = 0\}$ for polynomial graphs (4A), wild inseparable lines (4B), arbitrary central hyperplane arrangements (4C), cuspidal cubic (4D), triangle arrangement (4E), ALL residually smooth integral 5-coefficient Weierstrass cubics (4F–4G, covering residually smooth ordinary char-2 curves as well as explicit corollaries for char-2 supersingular good-reduction & odd-$p$ good-reduction elliptic curves), and the nodal cubic in all characteristics (4H), plus the sharp all-prime perfection-vs.-imperfect boundary on the bad-reduction elliptic family (4I.1–4I.2).
  - **What remains open in 2+ variables:** An unconditional single theorem covering **arbitrary** fixed-denominator 2-variable polynomials $G(X, Y) \in L[X, Y]$ with arbitrary high-multiplicity / wild / non-isolated bad-reduction singularities (requiring general embedded resolution of singularities or tropical-toric compactification in positive characteristic, plus dropping `hFinResidue` to `hFinRes` on non-trivial plane curves) remains an exciting Wave 10 target.
