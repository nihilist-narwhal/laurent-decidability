# Wave 8 (Pod 4 — `w8-perf-nip-boundary`): XHigh Research & Formalization Report

**Module:** `MVLean/Research/LaurentDecidability/W8PerfectRationalWn.lean` (9,317 lines, 70 public declarations)  
**Python Probes:** `MVLean/Research/Wave8/perf_nip/probe1_rational_shells.py`, `probe2_xhigh_rational_boundary.py`, `probe3_xhigh_ip_and_middle.py`  
**Status:** Complete, zero `sorry`/`admit`/custom `axiom`/`opaque`/`unsafe`/`implemented_by`/`native_decide`/`partial`, zero `set_option maxHeartbeats`, `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` exits `0` with `0` bytes output (0 errors, 0 warnings, 0 info), 70/70 public declarations strictly `⊆ [propext, Classical.choice, Quot.sound]`, 3/3 Python probes pass under `/opt/homebrew/bin/python3 -W error`.

---

## 1. Executive Summary (Frontier B — Targets 4A & 4B)

Over a perfect rank-1 characteristic-$p$ ($p \ge 2$) valued field $(L, v)$ with nontrivial valuation (`hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1`) and Henselian Artin–Schreier surjectivity on the maximal ideal (`hHensel : ∀ u : L, v u < 1 → InWP p u`), this module settles **both** Frontier B targets and nails down the exact rational NIP vs. IP boundary:

1. **Target 4B (All-Length Multivariable Laurent $W_n$, $n \ge 1$):**
   - `exact_mvLaurent_shell_Wn_image` (`W8PerfectRationalWn.lean:756`): For EVERY Witt length $n \ge 1$, dimension $k \ge 0$, tuple size $m \ge 0$, and basepoint $\mathbf{x}_0 \in (L^\times)^k$, the joint $W_n$-image of any multivariable Laurent Witt tuple `W : Fin m → Wn p n (MvLaurent k L)` on $B^\circ(\mathbf{x}_0, \boldsymbol{\rho})$ is **EXACTLY** the single affine $\mathbb{Z}/p^n\mathbb{Z}$-coset cut out by `mvLaurentWnCollapsedSubmodule v p W ρ` (no residue-finiteness hypothesis required).
   - `mvLaurent_valuation_domain_finite_union_cosets_Wn` (`W8PerfectRationalWn.lean:1339`): Assuming finite residue Artin–Schreier quotient `hFinRes` ($\mathcal{O}_L / (\mathcal{O}_L \cap \wp(L))$ finite), the joint $W_n$-image on **ANY** valuation-invariant domain $D \subseteq (L^\times)^k$ is a **finite union of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets**.

2. **Target 4A (Global 1-Variable General Rational $W_1$ Finite-Union Theorem & All-Length $W_n$ Pole-Free Shell Theorem):**
   - `exact_rat1_shell_Wn_image` (`W8PerfectRationalWn.lean:4259`): For EVERY Witt length $n \ge 1$, every 1-variable rational Witt tuple `W : Fin m → Wn p n (Localization.Away G)` whose denominator $G \in L[X]$ splits over an extension $(E, v_E)$ extending $(L, v)$, and every pole-free basepoint $x_0 \in L$ ($G(x_0) \ne 0$), the joint $W_n$-image on the maximal pole-free open ball $B^\circ(x_0, r(x_0))$ is **EXACTLY** the single affine $\mathbb{Z}/p^n\mathbb{Z}$-coset cut out by `rat1WnCollapsedSubmodule`.
   - **Global $W_1$ Finite-Union Classification (Split & Non-Split Denominators, Arbitrary Pole-Free-Ball-Invariant Domains):**
     - `rat1_general_global_finite_union_cosets_W1` (`W8PerfectRationalWn.lean:7198`): For EVERY $m$-tuple `F : Fin m → Localization.Away G` with $G \in L[X]$ splitting in a finite perfect valued extension $(E, v_E)/(L, v)$ satisfying `hHensel_E` and `hFinRes_E`, and **EVERY** pole-free-ball-invariant domain $D \subseteq \{x \in L \mid G(x) \ne 0\}$, the $W_1$-image of $F$ on $D$ is a **finite union of affine $\mathbb{F}_p$-cosets** (zero `hNotTriv` hypothesis, works for BOTH finite and infinite residue fields satisfying `hFinRes_E` such as algebraically closed $k_E$!).
     - `rat1_general_full_domain_finite_union_cosets_W1` (`W8PerfectRationalWn.lean:7565`): Full pole-free domain $\{x \in L \mid G(x) \ne 0\}$ for all $r \ge 0$ (including $r = 0$ global polynomials via Wave 7's `exact_multivar_W1_global_image`).
     - `rat1_split_global_finite_union_cosets_W1` (`W8PerfectRationalWn.lean:7646`): Direct pure-$L$ specialization ($E = L$, requiring ONLY `hHensel`, `hNontriv`, `hFinRes` over $L$) when $G$ splits in $L[X]$.
     - `rat1_poly_frac_global_finite_union_cosets_W1` (`W8PerfectRationalWn.lean:7671`): Localization-free statement for ordinary rational tuples $(f_1(X)/g_1(X), \dots, f_m(X)/g_m(X))$ on $\{x \in L \mid \forall i,\, g_i(x) \ne 0\}$.
     - `rat1_poly_frac_ball_annulus_finite_union_cosets_W1` (`W8PerfectRationalWn.lean:7730`): Arbitrary valuation-defined punctured balls/annuli $\{x \in L \mid (\forall i,\, g_i(x) \ne 0) \land x \ne x_c \land \mathrm{addVal}_v(x - x_c) \in I\}$ for ANY subset $I \subseteq \mathbb{R}$, proved cleanly by adjoining $(X - x_c)$ to $G$.

3. **2-Variable Rational Classification & Exact Pure-Rational `IP` Boundary (§5):**
   - **Fixed-denominator 2-variable collapses:**
     - `rat2_parabola_pole_finite_union_cosets` (`L2000`) & `rat2_hyperbola_pole_finite_union_cosets` (`L2099`): $(X, Y, (Y - X^2)^{-1})$ and $(X, Y, (X Y - 1)^{-1})$ are finite unions of affine $\mathbb{F}_p$-cosets via birational Laurent reduction.
     - `rat2_X_Y_XdivWpYsubX_surjective` (`L7845`): $(X, Y, X / (Y^p - Y - X))$ is **globally surjective** onto $(L / \wp(L))^3$ for ALL $p \ge 2$ (single full coset; debunks the 2-variable Artin–Schreier pole mirage using the double-adjoint identity `asReduce(Δ⁻¹ ℘(℘(V))) = (z - 2 z^p + z^{p^2}) V`, crediting `dreamer-bee` `#34`).
     - `rat2_invX_invY_invXsubY_mL_surjective_Wn` (`L8239`): For EVERY prime $p \ge 2$ and EVERY Witt length $n \ge 1$, the 2-variable rational map $(x, y) \mapsto (x^{-1}, y^{-1}, (x - y)^{-1})$ (Teichmüller-lifted to $W_n(L)^3$) is **ALL-LENGTH $W_n$-SURJECTIVE** onto $(W_n(L) / \wp_n(W_n(L)))^3$ ALREADY on the punctured maximal polydisk $\mathfrak{m}_L^2 \setminus \{x = y\}$ (and hence globally on $(L^\times)^2 \setminus \{x = y\}$), proved via birational Laurent reparametrization $(a, u) \mapsto (a, a + u, a^2 u^{-1} + a)$ on $B^\circ(\pi^{-3}, -3 v(\pi)) \times B^\circ(\pi^{-1}, -v(\pi))$ and minimal-weighted-valuation Witt tail peeling.
     - `rat2_anisotropic_denom_finite_union_cosets` (`L8510`): For any residually anisotropic quadratic form $Q(X, Y) = X^2 + a X Y + b Y^2$ (e.g., $X^2 + X Y + Y^2$ over $\mathbb{F}_2((t))^{\mathrm{perf}}$ or $X^2 + Y^2$ when $-1 \notin k_L^2$), the $W_1$-image of $(X, Y, Q(X, Y)^{-1})$ on $L^2 \setminus \{(0, 0)\}$ is a **genuine multi-coset finite union**: $((L/\wp(L))^2 \times \{0\}) \cup (\{0\}^2 \times (L/\wp(L))) \cup F_{\mathrm{unit}}$ (2 positive-dimensional affine cosets + finitely many unit-sphere points; covers both $p = 2$ and odd $p$).
   - **Sharp Pure-Rational `IP` Boundary (Zero Field-Equality Atoms Needed!):**
     - `translation_inv_W1_IP_shattering` (`L8838`): The single parameter-free translation-inversion atom $\psi(x; y) \equiv (x \ne y \land (x - y)^{-1} \in \wp(L))$ shatters `Fin n` for EVERY $n \in \mathbb{N}$ over EVERY perfect rank-1 $(L, v)$ with `hHensel`, `hNontriv`, and `hNotTriv : ∃ α₀, ¬ InWP p α₀` (arbitrary residue field, all $p \ge 2$). Contrast with Target 4A: fixing the poles yields a finite union of affine cosets (zero IP), while letting a single pole vary as a parameter immediately produces full IP.
     - `pure_rational_1var_W1_IP_no_equality` (`L9165`): The **zero-equality, parameter-free** existential 1-variable rational formula
       $$\Psi_{\mathrm{rat}}(a; b) \;\equiv\; \exists y \in L,\; \Big(y \ne a \;\land\; \frac{a^2}{y - a} \notin \wp(L) \;\land\; b \cdot y \in \wp(L)\Big)$$
       shatters `Fin n` for EVERY $n \in \mathbb{N}$ over EVERY perfect rank-1 $(L, v)$ with `hHensel`, `hNontriv`, and `hNotTriv` (arbitrary residue field, all $p \ge 2$). Motivated by `dreamer-bee` `#34`'s zero-equality existential rational IP proposal (our formalization uses $a^2/(y - a) \notin \wp(L)$ rather than $a^{p-1}/(y^p - a^{p-1}y - a^{p+1}) \notin \wp(L)$, avoiding a valuation escape at $\mathrm{addVal}(u) \in (-\mathrm{addVal}(a)/p, 0)$ where $\mathrm{addVal}(y)$ drops to $(1 - 1/p)\mathrm{addVal}(a)$).

---

## 2. Architecture & Proof Highlights (1-to-1 Declaration Map)

### Section 1: All-Length Multivariable Laurent $W_n$ Classification (L41–L1630)
| Declaration | Line | Role & Exact Scope |
|---|---|---|
| `mvLaurentBallSubring` | L163 | Valuation-bounded Laurent subring at $\boldsymbol{\rho} \in \mathbb{R}^k$ |
| `exists_mvLaurentWnReduce` | L299 | Canonical Artin–Schreier–Witt reduction on `Wn p n (MvLaurent k L)` via `wn_init_add_VShift` |
| `IsMvLaurentWnCollapsedAt` / `mvLaurentWnCollapsedSubmodule` | L403 / L409 | $\mathbb{Z}/p^n\mathbb{Z}$-submodule of collapsed Laurent Witt combinations |
| `laurentToPoly_eval_approx_ge` | L469 | Arbitrary-precision polynomial approximation on $B^\circ(\mathbf{x}_0, \boldsymbol{\rho})$ |
| `wn_sub_val_lt_one_of_O_L_diff_mL` / `exists_wn_sub_val_lt_one_bound` | L542 / L580 | Ultrametric $W_n$-continuity bound (using $\mathcal{O}_L \to \mathcal{O}_L/\mathfrak{m}_L$) |
| `exact_mvLaurent_shell_Wn_image` | L756 | **Theorem 1A:** Exact all-length $n \ge 1$ multivariable Laurent $W_n$ shell theorem |
| `exists_finRes_Wn` | L1212 | Inductive lift of `hFinRes` from $W_1(\mathcal{O}_L)$ to $W_n(\mathcal{O}_L)$ |
| `mvLaurent_valuation_domain_finite_union_cosets_Wn` | L1339 | **Theorem 1B:** All-length $W_n$ finite union of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets on any valuation-invariant $D \subseteq (L^\times)^k$ |

### Section 2: Basic 1-Variable Pole/Outer Collapses & 2-Variable Birational Reductions (L1640–L2180)
| Declaration | Line | Role & Exact Scope |
|---|---|---|
| `rat1_punctured_pole_ball_finite_union_cosets` | L1739 | Finite union on punctured neighborhood of a split pole |
| `rat1_outer_ball_finite_union_cosets` | L1891 | Finite union on outer neighborhood of split poles |
| `rat2_parabola_pole_finite_union_cosets` | L2000 | $(X, Y, (Y - X^2)^{-1})$ finite union of affine $\mathbb{F}_p$-cosets |
| `rat2_hyperbola_pole_finite_union_cosets` | L2099 | $(X, Y, (X Y - 1)^{-1})$ finite union of affine $\mathbb{F}_p$-cosets |

### Section 3: Exact Partial Fractions, Krasner's Bound, & Zero-Galois Witt Descent (L2185–L3875)
| Declaration | Line | Role & Exact Scope |
|---|---|---|
| `exists_partial_fraction_single_pole` / `exists_partial_fraction_of_splits` | L2201 / L2256 | Exact partial-fraction decomposition over any field $K$ when denominator splits |
| `IsHenselianVal` / `krasner_val_le_of_hensel` | L2335 / L2395 | Standalone Hensel–Krasner positive-distance bound for rootless $q \in L[X]$ splitting in $(E, v_E)$ |
| `finite_L_inter_wpE` | L2978 | Zero-Galois finiteness of $(L \cap \wp(E)) / \wp(L)$ for ANY finite extension $E/L$ in char $p$ (via $L$-linear Frobenius-$p$ independence, works for inseparable/non-normal extensions!) |
| `finite_WnL_inter_wpE` | L3778 | All-length $W_n$ lift: finiteness of $(W_n(L) \cap \wp_n(W_n(E))) / \wp_n(W_n(L))$ for all $n \ge 0$ |
| `finite_WnL_inter_WnOE_add_wpE` | L3854 | All-length $W_n$ descent of integral residue classes: finiteness of $(W_n(L) \cap (W_n(\mathcal{O}_E) + \wp_n(W_n(E)))) / \wp_n(W_n(L))$ under `hFinRes_E` |

### Section 4: Global 1-Variable General Rational $W_n$ Shell & $W_1$ Finite-Union Theorems (L3880–L7815)
| Declaration | Line | Role & Exact Scope |
|---|---|---|
| `locEvalHom`, `locWnEval`, `poleRadius`, `eval_G_ball_const_val`, `rat1_poly_approx_ge` | L3887–L4076 | Localization evaluation, pole radius $r(x_0) = \max_j \mathrm{addVal}_{v_E}(x_0 - \alpha_j)$, arbitrary-precision Taylor approximation on $B^\circ(x_0, r(x_0))$ |
| `rat1WnCollapsedSubmodule` / `exact_rat1_shell_Wn_image` | L4211 / L4259 | **Theorem 4A:** All-length $W_n$ ($n \ge 1$) 1-variable rational shell theorem on pole-free balls $B^\circ(x_0, r(x_0))$ |
| `rat1_collapsed_L_imp_collapsed_E` | L4478 | Descent of $L$-ball collapse to $E$-ball collapse (`exact_coupled_AS_image` invariance over $E$) |
| `rat1_annulus_collapsed_offset_W1` | L4842 | **Theorem 4B (Open-Annulus Constant-Offset Theorem):** For any pole partition $P_{\mathrm{in}} \sqcup P_{\mathrm{out}}$, there is a single constant $C_{\mathrm{ann}} \in E$ such that every collapsed basepoint $x_0$ in the open annulus satisfies $F(x_0) - C_{\mathrm{ann}} \in \mathcal{O}_E + \wp(E)$ |
| `rat1_vertex_sphere_collapsed_W1` | L6853 | **Theorem 4C (Vertex-Sphere Gauss-Residue Rigidity Theorem):** At each Berkovich vertex sphere $\mathrm{addVal}_{v_E}(x_0 - \alpha_{j_0}) = \mathrm{addVal}_{v_E}(\pi_v)$, there exist a constant $C_{\mathrm{vert}} \in E$ and a **finite** `Bad : Finset E` of exceptional residue balls (proved via elementary Gauss-root finiteness `exists_finite_bad_balls_of_gauss_unit` with NO `Valuation.ResidueField` machinery and NO finite-residue-field assumption!) such that every collapsed $x_0$ outside `Bad` satisfies $F(x_0) - C_{\mathrm{vert}} \in \mathcal{O}_E + \wp(E)$ |
| `finite_L_inter_OE_add_wpE` | L7009 | $W_1$ specialization of `finite_WnL_inter_WnOE_add_wpE` |
| `exact_rat1_shell_W1_image` | L7103 | $W_1$ 1-variable rational shell theorem |
| `rat1_general_global_finite_union_cosets_W1` | L7198 | **Theorem 4D (Master Global Theorem):** Complete global $W_1$ finite-union classification on ANY pole-free-ball-invariant domain $D \subseteq L$ |
| `rat1_general_full_domain_finite_union_cosets_W1` | L7565 | Full domain $\{x \in L \mid G(x) \ne 0\}$ for all $r \ge 0$ (including $r = 0$) |
| `rat1_split_global_finite_union_cosets_W1` | L7646 | Pure-$L$ specialization when $G$ splits in $L[X]$ |
| `rat1_poly_frac_global_finite_union_cosets_W1` | L7671 | Localization-free ordinary fraction tuple $(f_i(X)/g_i(X))$ on $\{x \mid \forall i,\, g_i(x) \ne 0\}$ |
| `rat1_poly_frac_ball_annulus_finite_union_cosets_W1` | L7730 | Arbitrary valuation-defined punctured balls and annuli $\{x \mid (\forall i,\, g_i(x) \ne 0) \land x \ne x_c \land \mathrm{addVal}_v(x - x_c) \in I\}$ |

### Section 5: 2-Variable Rational Collapses & Exact Pure-Rational `IP` Boundary (L7820–L9317)
| Declaration | Line | Role & Exact Scope |
|---|---|---|
| `rat2_X_Y_XdivWpYsubX_surjective` | L7845 | **Theorem 5A:** Global surjectivity of $(X, Y, X / (Y^p - Y - X))$ onto $(L/\wp(L))^3$ for all $p \ge 2$ (double-adjoint identity, crediting `dreamer-bee` `#34`) |
| `rat2_invX_invY_invXsubY_mL_surjective_Wn` | L8239 | **Theorem 5B:** **All-length $W_n$ ($n \ge 1$)** surjectivity of $(x^{-1}, y^{-1}, (x - y)^{-1})$ onto $(W_n(L)/\wp_n(W_n(L)))^3$ already on $\mathfrak{m}_L^2 \setminus \{x = y\}$ for all $p \ge 2$ |
| `rat2_anisotropic_denom_finite_union_cosets` | L8510 | **Theorem 5C:** Residually anisotropic quadratic denominator $(X, Y, (X^2 + a X Y + b Y^2)^{-1})$ on $L^2 \setminus \{(0, 0)\}$ = genuine multi-coset finite union |
| `translation_inv_W1_IP_shattering` | L8838 | **Theorem 5D:** Single parameter-free atom $(x \ne y \land (x - y)^{-1} \in \wp(L))$ shatters `Fin n` for all $n \in \mathbb{N}$ (all $p \ge 2$, arbitrary residue field) |
| `pure_rational_1var_W1_IP_no_equality` | L9165 | **Theorem 5E:** Zero-equality existential 1-variable rational formula $\exists y,\, (y \ne a \land a^2/(y-a) \notin \wp(L) \land b y \in \wp(L))$ shatters `Fin n` for all $n \in \mathbb{N}$ (all $p \ge 2$, arbitrary residue field) |

---

## 3. Honest Scope & Exact Hypotheses (Zero Overclaiming)

1. **All-Length $W_n$ vs. $W_1$ Scope:**
   - Multivariable Laurent systems (`exact_mvLaurent_shell_Wn_image`, `mvLaurent_valuation_domain_finite_union_cosets_Wn`), 1-variable rational pole-free shells (`exact_rat1_shell_Wn_image`), finite-extension Artin–Schreier–Witt descent (`finite_WnL_inter_wpE`, `finite_WnL_inter_WnOE_add_wpE`), and the 2-variable rational surjectivity of $(x^{-1}, y^{-1}, (x - y)^{-1})$ on $\mathfrak{m}_L^2 \setminus \{x = y\}$ (`rat2_invX_invY_invXsubY_mL_surjective_Wn`) are all proved for **ALL Witt lengths $n \ge 1$**.
   - The **global** 1-variable general rational finite-union theorem (`rat1_general_global_finite_union_cosets_W1` and its corollaries `L7565`, `L7646`, `L7671`, `L7730`) is proved for **Witt length $n = 1$ ($W_1$)**. Lifting the Berkovich annulus/vertex-sphere gluing (`rat1_annulus_collapsed_offset_W1` and `rat1_vertex_sphere_collapsed_W1`) from $W_1$ to global $W_n$ ($n \ge 2$) remains an open target for future work.
2. **Non-Split vs. Split Denominator Hypotheses:**
   - When the common denominator $G \in L[X]$ splits in $L[X]$, `rat1_split_global_finite_union_cosets_W1` (`L7646`) requires **only** pure-$L$ hypotheses: `[PerfectRing L p]`, `hHensel`, `hNontriv`, `hFinRes`.
   - For non-split $G \in L[X]$, `rat1_general_global_finite_union_cosets_W1` (`L7198`) and its corollaries take a finite perfect valued splitting extension `(E, vE)` of `(L, v)` satisfying `[FiniteDimensional L E]`, `hv_ext`, `hHensel`, `hHensel_E`, `hNontriv`, and `hFinRes_E` (finite $\mathcal{O}_E / (\mathcal{O}_E \cap \wp(E))$). Notably, `hFinRes_E` holds both when $k_E$ is finite and when $k_E$ is algebraically closed (or Artin–Schreier closed), so infinite residue fields are fully covered.
   - `krasner_val_le_of_hensel` (`L2395`) is formally verified under `IsHenselianVal v` as a standalone structural theorem; the global $W_1$ finite-union theorems do **not** require `IsHenselianVal v` because `rat1_annulus_collapsed_offset_W1` + `rat1_vertex_sphere_collapsed_W1` + `finite_L_inter_OE_add_wpE` already cover all basepoints unconditionally.
3. **2-Variable Rational Global Classification:**
   - Fixed-denominator 2-variable rational $W_1$-images are settled here for five distinct structural families (parabola, hyperbola, Artin–Schreier pole $Y^p - Y - X$, diagonal pole $X - Y$ even at all-length $W_n$ on $\mathfrak{m}_L^2$, and residually anisotropic quadratics $X^2 + a X Y + b Y^2$). The completely general 2-variable fixed-denominator rational $W_1$ classification for arbitrary smooth/singular curves $V(g)$ over perfect $L$ remains open, while Theorems 5D and 5E establish that either varying a pole parameter or adding a single existential quantifier immediately births full `IP` without any field-equality atoms.

---

## 4. Verification Summary

- **Lean Typecheck (no `lake build` run per lock rule):**
  ```bash
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W8PerfectRationalWn.lean
  ```
  Result: exit code `0`, **0 bytes output** (0 errors, 0 warnings, 0 info).
- **Forbidden-Token Audit:** Zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `set_option`, `maxHeartbeats`, or `dbg_trace` in Lean code.
- **Axiom Audit (100% of public declarations):** All **70/70** public declarations in `MVLean.Research.LaurentDecidability.W8PerfectRationalWn` verified via `#print axioms` to depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Python Probes (`/opt/homebrew/bin/python3 -W error`):**
  - `probe1_rational_shells.py`: PASS (3-pole cluster `{0, t, t^2}` coset decomposition & 2-var parabola/hyperbola Laurent reductions).
  - `probe2_xhigh_rational_boundary.py`: PASS (wild irreducible denominator $X^2 - X - t^{-1}$ over $\mathbb{F}_2((t))^{\mathrm{perf}}$, double-adjoint surjectivity of $(X, X/(Y^p - Y - X))$, and full 256/256 sampling surjectivity of $(1/X, 1/Y, 1/(X-Y))$ over $\mathbb{F}_2((t))^{\mathrm{perf}}$).
  - `probe3_xhigh_ip_and_middle.py`: PASS (translation-inversion IP shattering $a_i = t^{2n - i}$ for $p = 2, 3, 5, n = 1..4$; vertex-sphere Gauss-residue Taylor check at $p = 3, U = 2$; $(t^{-1} u, t^{-1} v, t^{-1}/(u - v))$ surjectivity on $\mathfrak{m}_L^2$; zero-equality 1-var rational IP valuation bounds & anisotropic $Q = X^2 + X Y + Y^2$ unit-sphere check over $\mathbb{F}_2$).
