# Wave 6 Report — Pod 2 (`Pos-Heis-L-II` / Frontier B: Perfect Rank-1 Valued Field $L$)

**Deliverables:**
- Lean 4 module: [`PosHeisLII.lean`](../../LaurentDecidability/PosHeisLII.lean) (9,066 lines; 33 public `theorem`s + supporting `lemma`/`def`s; `lake env lean` exit 0, 0 bytes output = 0 errors/warnings/info, 0 forbidden tokens).
- Python probe suite (all verified with `/opt/homebrew/bin/python3 -W error`, exit 0):
  1. [`probe_2a_leibniz_resonance.py`](probe_2a_leibniz_resonance.py)
  2. [`probe_2a_exact_convergence.py`](probe_2a_exact_convergence.py)
  3. [`probe_2b_two_curves.py`](probe_2b_two_curves.py)
  4. [`probe_2c_multivar_polydisk.py`](probe_2c_multivar_polydisk.py)

---

## Executive Summary

Over any perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$ (and nontrivial valuation; plus `HasHenselSimpleRoot v` for the nonlinear Chord–Newton theorems, covering $\mathbb{F}_q((t))^{\mathrm{perf}}$ and its completion $\widehat{\mathbb{F}_q((t))^{\mathrm{perf}}}$), we resolve all three Frontier B targets cleanly:

1. **Target 2A — Complete Leibniz Normal Form & Zero-Gap Dichotomy for General $(f_1, f_2, f_3)$:**
   - Formalized the exact $m$-row Leibniz equivalence (`heisenberg_leibniz_equiv`) and quadratic $Z_1$-shift (`heisenberg_quadratic_z1_equiv`).
   - **New Discovery (`heisenberg_odd_prime_quadratic_resonance_collapse`):** For every odd prime $p \ge 3$, every uncollapsed $f_1$, every $\alpha \in L$, and every $c \in \mathbb{F}_p^\times$, setting $f_2 = 2 c (f_1 - \alpha)$ and $f_3 = c (f_1 - \alpha)^2$ gives a **strictly uncollapsed supercritical** system whose Row-2 image collapses identically to the singleton $\{[0]\}$ via the identity $\wp(c z_1^2) = 2 c z_1 \wp(z_1) + c \wp(z_1)^2$. Thus unconditional surjectivity for uncollapsed $f_2$ does **not** hold without factoring out this unique odd-prime quadratic resonance!
   - **Collapsed $f_2$ Branch (`heisenberg_collapsed_f2_coupled_exact_affine` & `heisenberg_wave5_caveat_singleton`):** For arbitrary $f_1$ (collapsed or uncollapsed) and $m$ coupled rows whose $f_{2,i}$ are $W_1$-collapsed on $B^\circ(x_0, r)$ with $f_{2,i}(x_0) \in \wp(L)$, Leibniz peeling + shrinking-ball stabilization unconditionally eliminates $z_1$ into an explicit $(m + 1)$-row abelian $W_1$ system on $B^\circ(x_0, r^*)$, yielding an exact affine $\mathbb{F}_p$-subspace image (capturing the Wave-5 caveat $f_2 = c - c^p, f_3 = -c^p f_1$).
   - **Uncollapsed $f_2$, Constant $f_2 \notin \wp(L)$, and Characteristic-2 Self-Resonant $f_2 - f_1 \in \mathrm{Coll}(r)$ Branches with Arbitrary $f_3$ (`heisenberg_uncollapsed_f2_not_fp_f1_arbitrary_f3_surjective`, `heisenberg_const_f2_not_inWP_arbitrary_f3_surjective`, `heisenberg_char2_f2_eq_f1_arbitrary_f3_surjective`):** Proved full surjectivity onto $L / \wp(L)$ for arbitrary $f_3 \in L[X]$ and arbitrary $\alpha \in L$.
   - **Complete Zero-Gap Dichotomy (`heisenberg_general_complete_dichotomy`):** For **all** primes $p \ge 2$, **all** uncollapsed $f_1$, **all** $(f_2, f_3) \in L[X]^2$, and **all** $\alpha \in L$, the Row-2 image on $B^\circ(x_0, r)$ is **either** an exact singleton $\{[\beta_0]\}$ **or** all of $L / \wp(L)$.

2. **Target 2B — Two Simultaneous Uncollapsed Nonlinear Artin–Schreier Curves:**
   - Proved iterated Bézout + Chord–Newton joint surjectivity onto $(L / \wp(L))^2$ on $B^\circ(x_0, r)$ for two simultaneous uncollapsed nonlinear curves:
     - Constant multipliers (`two_simultaneous_nonlinear_curves_const_h_surjective`) and **all distinct degrees** $d_1 \neq d_2$ with $p \nmid d_1, d_2$, arbitrary non-power leading coefficients, unit multipliers, and **arbitrarily deep** $(\alpha_1, \alpha_2, \beta_1, \beta_2) \in L^4$ (`two_simultaneous_distinct_deg_curves_surjective`).
     - **General nonconstant multipliers** $h_1, h_2 \in L[X]$ (`two_simultaneous_nonlinear_curves_general_h_surjective`), using exact-shell Step-1 Chord–Newton combined with Target 2A's `heisenberg_general_complete_dichotomy` on the shifted linear curve $G_2$ in Step 2 (including the subtle case $h_2(x_*) \in \wp(L)$, ruled out on a smaller ball $B^\circ(x_*, \rho_{\mathrm{small}})$ via `nonresonant_coupled_AS_surjective`).

3. **Target 2C — Decisive Positive Resolution of Multivariable $W_1$ & All-Length $W_n$ ($n \ge 1$) on Open Polydisks + Sharp Imperfect Contrast:**
   - **Decisive Outcome:** Over any perfect rank-1 $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$, multivariable $W_1$ **and** all-length $W_n$ ($n \ge 1$) on arbitrary open polydisks $B^\circ(\mathbf{x}_0, \mathbf{r}) \subset L^k$ **NEVER** birth a non-affine or IP image — across pure negative, mixed ($r_1 > 0 > r_2$), boundary ($r_1 = 0 > r_2$), and positive radii!
   - Proved in full generality via airtight monomial-curve weight scaling uniqueness (`exists_monomial_curve_weights_scale_unique`), uniform subring functoriality (`monomialCurveHom_mem_polyBallSubring`), and pullback to Wave 5's univariate theorems:
     - **Multivariable $W_1$ (`exact_multivar_W1_polydisk_image`)** + explicit 3-regime corollary for $(X, Y, XY)$ (`multivar_X_Y_XY_three_regimes`).
     - **Multivariable All-Length $W_n$ (`exact_multivar_Wn_polydisk_image`, all $n \ge 1$, zero carry-tracking)** using `wn_init_add_VShift` + `isWnCollapsedAt_of_polyBallSubring` + `isWnCollapsedAt_VShift_iff`.
   - **Sharp Imperfect Contrast (`imperfect_F2_polydisk_bilinear_non_affine` vs `perfect_L_polydisk_bilinear_surjective`):** Over **imperfect** $K_2 = \mathbb{F}_2((t))$, the exact 2-variable system $(t^{-2} X, t^{-2} Y, t^{-3} X Y)$ on $\mathfrak{m}_{K_2} \times \mathfrak{m}_{K_2}$ cuts out the **exact nonlinear bilinear hyperquadric** $c = a \cdot b$ on the three $t^{-1}$-coordinates $(a, b, c) \in \mathbb{F}_2^3$ (missing the affine combination $(t^{-1}, t^{-1}, 0)$ — genuinely non-affine and IP!), whereas over **perfect** rank-1 char-2 $(L, v)$ the exact same system on $\mathfrak{m}_L \times \mathfrak{m}_L$ surjects onto **all** of $(L / \wp(L))^3$ (with explicit witness $x = y = t^{7/4} \in \mathfrak{m}_L$ hitting $([t^{-1}], [t^{-1}], [0])$). Thus perfection is **strictly indispensable**.

---

## Section 1 (Target 2A): Complete Leibniz Normal Form & General $(f_1, f_2, f_3)$ Classification

### 1.1 Exact Leibniz Equivalence & Odd-Prime Quadratic $Z_1$-Resonance

For any commutative ring $R$ of characteristic $p$, $\wp(y) = y^p - y$ satisfies both the **Leibniz identity**
$$\wp(\gamma z_1) = \gamma^p \wp(z_1) + z_1 \wp(\gamma)$$
and the **quadratic $Z_1$-shift identity** (`heisenberg_quadratic_z1_identity`, L78):
$$\wp(z_1^2) = 2 z_1 \wp(z_1) + \wp(z_1)^2.$$

Substituting $z_{2,i}' = z_{2,i} - \gamma_i(x) z_1$ (`heisenberg_leibniz_equiv_pointwise`, L89; `heisenberg_leibniz_equiv`, L114) gives an exact equivalence on $B^\circ(x_0, r)$ for any $m$ rows:
$$\big(\wp(z_1) = f_1(x) - \alpha \;\wedge\; \forall i,\, z_1 f_{2,i}(x) + f_{3,i}(x) \equiv_{\wp} \beta_i\big)
\iff
\big(\wp(z_1) = f_1(x) - \alpha \;\wedge\; \forall i,\, z_1 (f_{2,i} - \wp(\gamma_i))(x) + (f_{3,i} - \gamma_i^p(f_1 - \alpha))(x) \equiv_{\wp} \beta_i\big).$$
Likewise, substituting $z_2' = z_2 - c z_1^2$ (`heisenberg_quadratic_z1_equiv`, L133) equivalently replaces $(f_2, f_3)$ by $(f_2 - 2 c (f_1 - \alpha),\, f_3 - c (f_1 - \alpha)^2)$ for any $c \in \mathbb{F}_p$.

When $p \ge 3$ is odd, $2 \in \mathbb{F}_p^\times$ is invertible, producing a genuine non-surjective resonant obstruction (`heisenberg_odd_prime_quadratic_resonance_collapse`, L180):
- For every odd prime $p > 2$, every reduced polynomial $f_1$ with a minimal non-$p$-divisible edge (`HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d`), every $c \in \mathbb{F}_p^\times$, and every $\alpha \in L$:
  $$f_2 := 2 c (f_1 - \alpha), \qquad f_3 := c (f_1 - \alpha)^2$$
  are **both strictly uncollapsed** at $r$ (with supercritical Gauss bound $(1 + 1/p)\mu_1(r) < 0$), yet Row 2 satisfies $z_1 f_2(x) + f_3(x) = \wp(c z_1^2) \in \wp(L)$ identically on the curve $\wp(z_1) = f_1(x) - \alpha$, so its open-ball image is the **exact singleton** $\{[0]\}$.

### 1.2 Collapsed-$f_2$ Branch (Complete $z_1$-Elimination & Exact Affine Image)

When every $f_{2,i}$ is $W_1$-collapsed on $B^\circ(x_0, r)$ and $f_{2,i}(x_0) \in \wp(L)$:
1. `heisenberg_collapsed_f2_leibniz_peel` (L276) produces peeling polynomials $\gamma_i \in L[X]$ driving $\tilde{f}_{2,i} := f_{2,i} - \wp(\gamma_i)$ to satisfy $\tilde{f}_{2,i}(x_0) = 0$ and `HasGaussBound v (shiftPoly f̃₂ᵢ x₀) r' (r' - r)` for every $r' > r$ (in particular $\tilde{f}_{2,i}(x) \in \mathfrak{m}_L$ uniformly on $B^\circ(x_0, r')$).
2. `heisenberg_collapsed_f2_coupled_exact_affine` (L351, **Theorem 2A-1**) chooses a stabilized radius $r^* > r$ (preserving `¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r → ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r_opt` via continuity of `asReduce` coefficients) and finite truncation order $N^*$ so that Theorem 1.4(1) (`NonlinearHeisenbergL.lean`) eliminates $z_1$ identically across all $m$ coupled rows into the $(m + 1)$-row abelian $W_1$ system
   $$G_0 = f_1, \qquad G_{i+1} = \big(f_{3,i} - \gamma_i^p (f_1 - \alpha)\big) + (f_1 - \alpha) \sum_{j=0}^{N^*-1} \big(f_{2,i} - \wp(\gamma_i)\big)^{p^{j+1}}.$$
   Applying `exact_coupled_AS_image` yields the exact affine $\mathbb{F}_p$-subspace characterization on $B^\circ(x_0, r)$ — with **no** `HasHenselSimpleRoot` hypothesis needed and arbitrary $f_1$ (collapsed or uncollapsed).
3. `heisenberg_wave5_caveat_singleton` (L691) specializes this to the Wave-5 caveat $f_2 = c - c^p$, $f_3 = -c^p f_1$, proving via $\gamma = -c$ that $z_1(c - c^p) - c^p f_1(x) \equiv -c^p \alpha \pmod{\wp(L)}$, collapsing Row 2 to the exact singleton $\{[-c^p \alpha]\}$ whenever Row 1 is solvable on $B^\circ(x_0, r)$.

### 1.3 Uncollapsed-$f_2$, Constant-$f_2 \notin \wp(L)$, and Characteristic-2 Self-Resonant Branches

Using the general Chord–Newton transfer engine (`ChordNewtonEngineGeneral`: `exists_strict_dom_eps_of_minEdge` L810, `chordNewtonPoly_residual_gaussBound` L917, `chordNewtonPoly_sub_W1_gaussBound_general` L1048, `chordNewtonPoly_coeff01_general` L1142, `chord_newton_general_transfer` L1333, `eval_poly_on_chordNewton_coeff1_approx` L1831, `eval_poly_on_chordNewton_coeff1_exact` L2422):

- **Theorem 2A-2 (`heisenberg_uncollapsed_f2_not_fp_f1_arbitrary_f3_surjective`, L2645):**
  For **all** primes $p \ge 2$, any uncollapsed $f_1$, any $f_2$ such that $\forall c \in \mathbb{F}_p,\, \neg\mathrm{IsCollapsedAt}(f_2 - c f_1, r)$, **arbitrary** $f_3 \in L[X]$, and **arbitrary** $\alpha \in L$: the Row-2 image surjects onto **all** of $L / \wp(L)$.
  *Proof mechanism:* By `heisenberg_reduce_f1_equiv` (L2347) and `exists_addVal_between_avoiding` (L2322), choose a shell radius $r_0 \in (r, r + \varepsilon)$ avoiding the finite set of slope-tie radii between $z_1 \tilde{f}_2$ and $\tilde{f}_3$, then take the difference of the two sheet-shifted Chord–Newton polynomials $Q_1(\delta) - Q_0(\delta) = \tilde{f}_2(x_0 + Z_K(\delta))$ (using the $\mathbb{F}_p$-sheet shift $z_1 \mapsto z_1 + 1$), which cancels $f_3$ completely! Since $f_2 \notin \mathbb{F}_p f_1 + \mathrm{Coll}(r)$, the residual curve polynomial is uncollapsed on at least one sheet, giving full surjectivity via `chord_newton_general_transfer`.
- **Theorem 2A-3 (`heisenberg_const_f2_not_inWP_arbitrary_f3_surjective`, L3355):**
  For **all** primes $p \ge 2$, any uncollapsed $f_1$, any $W_1$-collapsed $f_2$ with $f_2(x_0) \notin \wp(L)$, **arbitrary** $f_3 \in L[X]$, and **arbitrary** $\alpha \in L$: the Row-2 image surjects onto **all** of $L / \wp(L)$.
  *Proof mechanism:* `heisenberg_peel_collapsed_f2_to_const` (L2964) reduces $f_2$ via Leibniz peeling + shrinking-ball $z_1$-absorption to a pure constant $c_0 := f_2(x_0) \notin \wp(L)$ on $B^\circ(x_0, r_1)$ (modifying $f_3$ to $f_{3,1}$). Because $c_0 \notin \wp(L)$, `addVal v c₀ ≤ 0`; choosing $r_0$ avoiding the finite slope-tie set guarantees the linear coefficient of `asReduce` on a Chord–Newton sheet (using $z_1 \mapsto z_1 + 1$ to cancel any tie against $f_{3,1}$) is strictly uncollapsed, yielding full surjectivity.
- **Theorem 2A-4 (`heisenberg_char2_f2_eq_f1_arbitrary_f3_surjective`, L4475):**
  At $p = 2$, when $f_1$ is uncollapsed and $f_2 - f_1$ is $W_1$-collapsed on $B^\circ(x_0, r)$, **NO** quadratic resonance exists ($2 = 0$): for **arbitrary** $f_3 \in L[X]$ and **arbitrary** $\alpha \in L$, Row 2 surjects onto **all** of $L / \wp(L)$.
  *Proof mechanism:* Peel $f_2 - f_1$ to constant $c_0$, apply constant Leibniz to kill the $X^d$-term of $h_3$, fix the deep-$\alpha$ shift $z_{1,\alpha}$ before choosing $r_0$, and use the characteristic-2 cubic identity `char2_poly_z1_cube_wp_equiv` ($z_1(\wp(z_1) + c_{\text{shift}}) \equiv A^3 + C_{\text{lin}} A + \text{const} \pmod{\wp}$). Choosing $r_0$ avoiding at most 4 slope-tie points guarantees `char2_main_poly_coeff1_exact` dominates `char2_residual_poly_collapsed`, yielding unconditional surjectivity.
- **Theorem 2A-5 (`heisenberg_general_complete_dichotomy`, L4651):**
  Combines Theorems 2A-1 through 2A-4 plus `heisenberg_quadratic_z1_equiv` (for odd $p \ge 3$ when $f_2 \in c f_1 + \mathrm{Coll}(r)$, setting $k = c / 2 \in \mathbb{F}_p$) into a **complete zero-gap dichotomy** for ALL $p \ge 2$, ALL uncollapsed $f_1$, ALL $(f_2, f_3) \in L[X]^2$, and ALL $\alpha \in L$: the Row-2 image on $B^\circ(x_0, r)$ is **either** an exact singleton $\{[\beta_0]\}$ **or** all of $L / \wp(L)$.

---

## Section 2 (Target 2B): Two Simultaneous Uncollapsed Nonlinear Artin–Schreier Curves

We formalize iterated Bézout + Chord–Newton joint surjectivity onto $(L / \wp(L))^2$ for the simultaneous 2-curve system on $B^\circ(x_0, r)$:
$$\wp(z_1) = f_1(x) - \alpha_1, \qquad \wp(z_2) = g_1(x) - \alpha_2, \qquad z_1 h_1(x) \equiv_{\wp} \beta_1, \qquad z_2 h_2(x) \equiv_{\wp} \beta_2.$$

### 2.1 Constant Multipliers & All Distinct Degrees (Arbitrarily Deep $\alpha_1, \alpha_2, \beta_1, \beta_2$)

- **Theorem 2B-1 (`two_simultaneous_nonlinear_curves_const_h_surjective`, L5363):**
  For any two uncollapsed nonlinear polynomials $f_1, g_1 \in L[X]$ with minimal non-$p$-divisible Newton-polygon edges $d_1, d_2 \ge 1$ ($p \nmid d_1, d_2$, arbitrary non-power leading coefficients), nonzero constants $c_1, c_2 \in L^\times$ satisfying
  $$\frac{\mu_1(r)}{p} + v(c_1) < 0, \qquad \mu_2(r) - \mu_1(r) + \max(0, -v(c_1)) < 0, \qquad \frac{\mu_2(r) - \mu_1(r) + \max(0, -v(c_1))}{p} + v(c_2) < 0,$$
  and **every** $\alpha_1, \alpha_2, \beta_1, \beta_2 \in L$ (shallow or arbitrarily deep): the simultaneous 2-curve system has a joint solution $(x, z_1, z_2)$ with $x \in B^\circ(x_0, r)$.
  *Proof structure:*
  1. **Step 1 (`two_curves_step1_const_h1`):** Use `chord_newton_general_transfer` (`m_r = 1, q = 1`) on Curve 1 together with the auxiliary $W_1$ row $g_1$ (`collapsedSubspace_fin2_eq_bot`, L4834; exact coeff-1 valuation comparison via `asReduce_coeff1_z1_mul_C` vs `eval_poly_on_chordNewton_coeff1_exact`) to obtain an exact-shell basepoint $(x_*, z_{1,*}, z_{2,*})$ with $v(x_* - x_0) = r_0 \in (r, r + \varepsilon)$, $\wp(z_{1,*}) = f_1(x_*) - \alpha_1$, $z_{1,*} c_1 \equiv_{\wp} \beta_1$, and $\wp(z_{2,*}) = g_1(x_*) - \alpha_2$.
  2. **Step 2 (`shift_freeze_and_linearize_curve2`, L4930):** Recenter on $B^\circ(x_*, \rho_*)$ with $\rho_* = r_0 - \mu_1(r_0) + \max(0, -v(c_1))$. On $B^\circ(x_*, \rho_*)$, $f_1(x) - f_1(x_*)$ has valuation $> \max(0, -v(c_1))$, so Hensel's lemma (`exists_wp_root_of_pos_val`) supplies $\delta z_1$ with $\wp(\delta z_1) = f_1(x) - f_1(x_*)$ and $\delta z_1 c_1 \in \mathfrak{m}_L \subseteq \wp(L)$, **freezing** Curve 1 and Row 1 modulo $\wp(L)$ identically! Meanwhile $G_2(x) := g_1(x) - g_1(x_*)$ is strictly **linear-dominant** (`HasMinEdgeNonP` of degree $1$) at $\rho_*$ with valuation $\mu_2(r_0) - \mu_1(r_0) + \max(0, -v(c_1)) < 0$, so Wave 5's single-curve Chord–Newton theorem (`uncollapsed_nonlinear_heisenberg_surjective`) solves Curve 2 for target $\beta_2 - z_{2,*} c_2$!
- **Theorem 2B-2 (`two_simultaneous_distinct_deg_curves_surjective`, L5481):**
  For **any** two uncollapsed nonlinear polynomials $f_1, g_1 \in L[X]$ with **distinct** minimal non-$p$-divisible degrees $d_1 \neq d_2$ ($p \nmid d_1, d_2$, arbitrary non-power leading coefficients), any unit multipliers $c_1, c_2 \in L^\times$ with $v(c_1) = v(c_2) = 0$ (e.g., $c_1 = c_2 = 1$), and **every** $\alpha_1, \alpha_2, \beta_1, \beta_2 \in L$, the simultaneous 2-curve system surjects onto **all** of $(L / \wp(L))^2$ on $B^\circ(x_0, r)$.
  *Proof:* Since $d_1 \neq d_2$, the tie radius $r_{\text{tie}} = (v(b_2) - v(a_1)) / (d_1 - d_2)$ is a single point; choosing $r_1 \in (r, r + \varepsilon) \setminus \{r_{\text{tie}}\}$ strictly orders $\mu_1(r_1) \neq \mu_2(r_1)$ and swaps $(f_1, g_1)$ if needed before invoking Theorem 2B-1!

### 2.2 General Nonconstant Multipliers $(h_1, h_2)$ Powered by Target 2A

- **Theorem 2B-3 (`two_simultaneous_nonlinear_curves_general_h_surjective`, L6245):**
  For any two uncollapsed nonlinear curves $f_1, g_1$ (`HasMinEdgeNonP` of degrees $d_1, d_2$), any nonzero polynomials $h_1, h_2 \in L[X]$ whose Gauss valuations $\nu_1(r), \nu_2(r)$ at $r$ satisfy
  $$\frac{\mu_1(r)}{p} + \nu_1(r) < 0, \qquad \mu_2(r) - \mu_1(r) + \max(0, -\nu_1(r)) < 0, \qquad \nu_2(r) < 0,$$
  any shallow $\alpha_1, \alpha_2$ (`HasValGt v (α₁ - f₁.eval x₀) μ₁(r)`, `HasValGt v (α₂ - g₁.eval x₀) μ₂(r)`), and **every** $\beta_1, \beta_2 \in L$, the simultaneous 2-curve system surjects onto **all** of $(L / \wp(L))^2$ on $B^\circ(x_0, r)$.
  *Proof highlights:*
  - `exists_poly_dom_shell_strict` (L5568) locates strict dominant shells for $h_1, h_2$; `two_curves_step1_general_h1` (via `asReduce_coeff1_Az_mul_H1`) constructs the exact-shell Step-1 witness $(x_*, z_{1,*}, z_{2,*})$ together with the valuation bounds `HasValGe v z₁_s (μ₁(r₀)/p)` and `HasValGe v z₂_s (μ₂(r₀)/p)` (via `hasValGe_of_wp_hasValGe_div_p`, L5551).
  - In Step 2 on $B^\circ(x_*, \rho_*)$, we invoke Target 2A's `heisenberg_general_complete_dichotomy` on $(G_2, h_2, C(z_{2,*}) h_2)$ (using `not_isCollapsedAt_of_linear_dom`, L6181, to verify `¬ IsCollapsedAt v p (shiftPoly G₂ x_s) ρ_s`).
  - To rule out the singleton branch: if $h_2(x_*) \notin \wp(L)$, evaluating at $(x_*, 1)$ immediately contradicts the singleton; if $h_2(x_*) = \wp(u) \in \wp(L)$ (so $v(u^p) = \nu_2(r_0) < 0$), we pass to the sub-ball $B^\circ(x_*, \rho_{\mathrm{small}})$ with $\rho_{\mathrm{small}} = r_0 - \mu_2(r_0) - \nu_2(r_0)/2 > \rho_*$, where $z_2'(h_2(x) - h_2(x_*)) \in \mathfrak{m}_L$ and the Leibniz-eliminated test polynomial $P_{\mathrm{test}} = C(z_{2,*})(h_2 - C(h_2(x_*))) - C(u^p) G_2$ is strictly linear-dominant (`not_isCollapsedAt_of_linear_dom`), so `nonresonant_coupled_AS_surjective` produces a witness hitting any $\gamma_{\mathrm{bad}} \notin \wp(L)$, contradicting the singleton!

*(In `probe_2b_two_curves.py`, we also verified computationally a Regime II mechanism covering consecutive degrees $d_2 = d_1 + 1$ with $h_1 = h_2 = X$, e.g., $p = 5, f_1 = X^2, g_1 = X^3, h_1 = X, h_2 = X$, where Curve 1 and Curve 2 have strictly separated coeff-1 valuations $-4/25$ vs $-29/25$, gap $+1 > 0$.)*

---

## Section 3 (Target 2C): Multivariable $W_1$ & All-Length $W_n$ on Polydisks + Imperfect Contrast

### 3.1 Decisive Resolution of Probe 2C

**Question (Make-or-Break Criterion):** Does multivariable $W_1$ (or $W_n$) over perfect rank-1 $L$ always stay a single affine subspace / $\mathbb{Z}/p^n\mathbb{Z}$-submodule coset on open polydisks $B^\circ(\mathbf{x}_0, \mathbf{r})$ (across pure negative, mixed $r_1 > 0 > r_2$, boundary $r_1 = 0 > r_2$, and positive radii), or can a 2-variable polynomial system like $(X, Y, XY)$ or $(t^{-a} X, t^{-b} Y, t^{-c} XY)$ birth a genuine non-affine / IP image?

**Decisive Answer:**
- **Over PERFECT rank-1 $(L, v)$:** **ALWAYS AFFINE / EXACT $\mathbb{Z}/p^n\mathbb{Z}$-SUBMODULE COSET** — for **all** $k, m \in \mathbb{N}$, **all** Witt lengths $n \ge 1$, and **all** radius vectors $\mathbf{r} \in \mathbb{R}^k$ (pure negative, mixed, boundary, positive)!
- **Over IMPERFECT $\mathbb{F}_2((t))$:** **GENUINE NON-AFFINE / IP BILINEAR HYPERQUADRIC** already appears on $\mathfrak{m}_K \times \mathfrak{m}_K$ for $(t^{-2} X, t^{-2} Y, t^{-3} X Y)$!

### 3.2 Key Mechanism: Airtight Monomial-Curve Weight Scaling Uniqueness

For every prime $p$ and every $k, D \in \mathbb{N}$, `exists_monomial_curve_weights_scale_unique` (L7323) constructs positive weights $w : \mathrm{Fin}\,k \to \mathbb{N}$ recursively via
$$S := D \sum_{i < k} w_i, \qquad M := p (D S + 1) + 1, \qquad w_k := p^{S + 1} M,$$
and proves that for **all** multi-indices $d_1, d_2 \in \{0, \dots, D\}^k$ and **all** $e \in \mathbb{N}$:
$$p^e \sum_{i : \mathrm{Fin}\,k} d_1(i) w(i) = \sum_{i : \mathrm{Fin}\,k} d_2(i) w(i) \implies d_2 = p^e \bullet d_1.$$
Immediately (`exists_monomial_curve_weights_injective`, L7522), distinct primitive multi-indices bounded by $D$ **never** share the same $p$-free part `(splitP p (∑ i, d i * w i)).2`!

Given any finite family $\mathcal{G}$ of `mvAsReduce`-reduced polynomials that are each uncollapsed at $\mathbf{r} \in \mathbb{R}^k$, `exists_monomial_curve_preserving_noncollapse` (L7656) picks $a_i \in L^\times$ with $r_i < v(a_i) < r_i + \varepsilon_a$ (uniformly for any sign of $r_i$!) and forms the monomial-curve ring homomorphism
$$\varphi = \mathrm{monomialCurveHom}(a, w) : L[X_1, \dots, X_k] \to L[T], \qquad X_i \mapsto a_i T^{w_i}.$$
This simultaneously satisfies:
1. **Uniform ball-subring functoriality (`monomialCurveHom_mem_polyBallSubring`, L7626):** $\varphi(\mathcal{O}_{L[\mathbf{X}], \mathbf{r}}) \subseteq \mathcal{O}_{L[T], 0}$, and for $t \in B^\circ(0, 0)$, $(a_i t^{w_i})_i \in B^\circ(\mathbf{0}, \mathbf{r})$ regardless of the signs of $r_i$.
2. **Exact non-collapse preservation:** For every $g \in \mathcal{G}$, only the single witnessing primitive monomial $d_g$ survives at $q_* = \mathrm{odd}_p(\sum_i d_g(i) w_i)$ in `asReduce p (φ g)`, forcing `¬ IsCollapsedAt v p (φ g) 0`!

### 3.3 Formalized Polydisk Theorems Over Perfect $L$

- **Theorem 2C-1 (`exact_multivar_W1_polydisk_image`, L7786):**
  For all $k, m \in \mathbb{N}$, $F : \mathrm{Fin}\,m \to L[X_1, \dots, X_k]$, $\mathbf{x}_0 \in L^k$, $\mathbf{r} \in \mathbb{R}^k$, and $\alpha \in L^m$,
  $$\big(\exists \mathbf{x} \in B^\circ(\mathbf{x}_0, \mathbf{r}),\, \forall i,\, F_i(\mathbf{x}) \equiv_{\wp} \alpha_i\big)
  \iff
  \big(\forall c \in \mathrm{mvCollapsedSubspace}(F(\mathbf{x}_0 + \cdot), \mathbf{r}),\, \sum_i c_i F_i(\mathbf{x}_0) \equiv_{\wp} \sum_i c_i \alpha_i\big).$$
- **Corollary (`multivar_X_Y_XY_three_regimes`, L7883):** Explicit 3-regime classification for $(X, Y, XY)$ on $B^\circ((0, 0), (r_1, r_2))$ when $r_2 < 0$ and $r_1 + r_2 < 0$:
  1. Pure negative ($r_1 < 0$): full surjection onto $(L / \wp(L))^3$.
  2. Mixed ($r_1 > 0$) and boundary ($r_1 = 0$): $X$ collapses to $\{[0]\}$ while $(Y, XY)$ surjects onto $\{[0]\} \times (L / \wp(L))^2$.
- **Theorem 2C-2 (`exact_multivar_Wn_polydisk_image`, L8504):**
  For **every** Witt length $n \ge 1$, all $k, m \in \mathbb{N}$, $W : \mathrm{Fin}\,m \to W_n(L[X_1, \dots, X_k])$, $\mathbf{x}_0 \in L^k$, $\mathbf{r} \in \mathbb{R}^k$, and $\xi \in W_n(L)^m$:
  $$\big(\exists \mathbf{x} \in B^\circ(\mathbf{x}_0, \mathbf{r}),\, \forall i,\, W_i(\mathbf{x}) \equiv_{\wp_n} \xi_i\big)
  \iff
  \big(\forall c \in \mathrm{mvWnCollapsedSubmodule}(W(\mathbf{x}_0 + \cdot), \mathbf{r}),\, \sum_i c_i W_i(\mathbf{x}_0) \equiv_{\wp_n} \sum_i c_i \xi_i\big).$$
  *Proof highlight (zero carry-tracking!):* For every $c \notin \mathrm{mvWnCollapsedSubmodule}$, let $i_0 < n$ be the least coordinate where $R_c := \mathrm{mvWnReduce}(W_{\mathrm{sh}} \cdot c)$ is not $W_1$-collapsed at $\mathbf{r}$, and include $R_c.\mathrm{coeff}\,i_0$ in $\mathcal{G}$. Truncating $\varphi(R_c)$ to length $i_0 + 1$, splitting via `wn_init_add_VShift` into $I + V^{i_0}(T)$, observing $I \in W_{i_0+1}(\mathcal{O}_{L[T], 0})$ is collapsed by `isWnCollapsedAt_of_polyBallSubring`, subtracting $I$, applying `isWnCollapsedAt_VShift_iff`, and pulling coordinate $0$ through `coeff_zero_sub`/`coeff_zero_wp` + `isCollapsedAt_of_asEq_poly` forces `IsCollapsedAt v p (φ (R_c.coeff i₀)) 0`, contradicting `exists_monomial_curve_preserving_noncollapse`. Wave 5's `exact_coupled_Wn_image` on $B^\circ(0, 0)$ then finishes immediately!

### 3.4 Sharp Imperfect vs. Perfect Contrast

- **Theorem 2C-3a (`imperfect_F2_polydisk_bilinear_non_affine`, L8848):**
  Over **imperfect** $K_2 = \mathrm{LaurentSeries}\;(\mathrm{ZMod}\,2)$ with $t^{-k} := \mathrm{HahnSeries.single}\,(-k)\,1$, for ALL $a, b, c \in \mathbb{F}_2$:
  $$\Big(\exists x, y \in \mathfrak{m}_{K_2},\; t^{-2} x \equiv_{\wp} a t^{-1} \;\wedge\; t^{-2} y \equiv_{\wp} b t^{-1} \;\wedge\; t^{-3} x y \equiv_{\wp} c t^{-1}\Big) \iff c = a \cdot b.$$
  In particular, $(0,0,0), (t^{-1},0,0), (0,t^{-1},0), (t^{-1},t^{-1},t^{-1})$ are all attained (witnessed by $x, y \in \{0, t\}$), whereas their affine combination $(t^{-1}, t^{-1}, 0)$ is **NOT** attained! (Proved via the exact $\mathbb{F}_2$-squaring formula `laurent_zmod2_sq_coeff` and telescoping `laurent_zmod2_wp_telescoping` over $\{ -2^k : 0 \le k \le N \}$.)
- **Theorem 2C-3b (`perfect_L_polydisk_bilinear_surjective`, L8953):**
  Over **any** perfect rank-1 characteristic-2 valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$ and any $\pi \in L^\times$ with $v(\pi) > 0$, the **exact same** system $(\pi^{-2} X, \pi^{-2} Y, \pi^{-3} X Y)$ on $\mathfrak{m}_L \times \mathfrak{m}_L = B^\circ((0, 0), (0, 0))$ **surjects onto all of $(L / \wp(L))^3$** (in particular hitting $([\pi^{-1}], [\pi^{-1}], [0])$; in $\mathbb{F}_2((t))^{\mathrm{perf}}$, explicitly via $x = y = t^{7/4} \in \mathfrak{m}_L$ since $t^{-2} t^{7/4} = t^{-1/4} \equiv_{\wp} t^{-1}$ and $t^{-3} t^{7/2} = t^{1/2} \in \mathfrak{m}_L \subseteq \wp(L)$).

---

## Section 4: Computational Probe Verification Summary

All 4 Python scripts in [`Wave6/pos_heis_l/`](./) pass cleanly under `/opt/homebrew/bin/python3 -W error` (exit 0):

| Script | Scope & Key Verified Results |
|---|---|
| `probe_2a_leibniz_resonance.py` | Verified exact Leibniz identity ($p = 2, 3, 5$); confirmed odd-prime quadratic resonance $f_1 = X^2, f_2 = 2 X^2, f_3 = X^4 \implies \text{Row 2} = \wp(z_1^2) \equiv 0$ at $p = 3, 5$; checked 15 curve systems across $p = 2, 3$; exhaustive check over all $32$ reduced $f_3 \in \mathbb{F}_2[X]$ ($\deg \le 9$, odd exponents $1, 3, 5, 7, 9$) for $f_1 = f_2 = X^3$ at $p = 2$ found **0/32 collapsed**. |
| `probe_2a_exact_convergence.py` | Exact Gauss-truncated Chord–Newton ($K$ past $K_0$): for $p = 3, d = 2, u_0 = t^{-1/3}, \eta = 1/3$, quadratic resonance $f_2 = 2 X^2, f_3 = X^4$ drops from `1` uncollapsed term at $K = 2$ to **`0` uncollapsed terms** at $K = 4, 6$; non-resonant $f_2 = 2 X^2, f_3 = 2 X^4$ retains `5` uncollapsed terms at $K = 6$; slope-tie $f_2 = X, f_3 = -X^5$ retains `3` at $K = 7$; $p = 2, d = 3, f_2 = X^3$ retains `1`–`7` uncollapsed terms across $f_3 \in \{0, X^3, X^6, X^9\}$ ($K = 6..11$). |
| `probe_2b_two_curves.py` | Verified 7 two-curve cases across $p = 2, 3, 5$ (including non-power leading coeffs $t^{-1/5} X^2$ and consecutive degrees $d_1 = 2, d_2 = 3$ with $h_1 = h_2 = X$); symbolic Regime II check at $p = 5, f_1 = X^2, g_1 = X^3, h_1 = h_2 = X$ confirms linear-dominant $\tilde{g}_1$ on $B^\circ(t^{-1}, 1)$ and exact coeff-1 valuation separation $-4/25$ vs $-29/25$ (gap $+1 > 0$). |
| `probe_2c_multivar_polydisk.py` | Verified 2-variable weight injectivity exhaustively for $p = 2, 3, 5$, $D \le 10$; checked **13 multivariable $W_1$ systems** $\times$ 2 primes ($p = 2, 3$) = **26/26** exact matches `V_mv == V_uv` across pure-negative, mixed, boundary, shifted, higher-degree $(X, Y, X^2 Y, X Y^2)$, and Frobenius-resonant pairs; direct point-sampling in $\mathbb{F}_2((t))^{\mathrm{perf}}$ confirmed `64/64` affine projected image on $B^\circ((0,0), (1/2, -2))$ and $B^\circ((0,0), (0,0))$; tested $W_2$ on mixed polydisk $B^\circ((0,0), (1/2, -2))$ (row 0 coord-0 frozen to $[t^{-1}]$, coord-1 carry hitting `4/4` classes); confirmed imperfect $\mathbb{F}_2((t))$ $(t^{-2} X, t^{-2} Y, t^{-3} X Y)$ on $\mathfrak{m}_K \times \mathfrak{m}_K$ has exact image size `16` in $\mathbb{F}_2^6$ (`is affine: False`, exact hyperquadric `row3_(-1) = row1_(-1) * row2_(-1)`), contrasted with perfect $\mathbb{F}_2((t))^{\mathrm{perf}}$ (`mvCollapsedSubspace` trivial, explicit witness $x = y = t^{7/4}$ hitting $([t^{-1}], [t^{-1}], [0])$). |

---

## Section 5: Lean Verification & Axiom Audit

- **Typecheck command:** `lake env lean MVLean/Research/LaurentDecidability/PosHeisLII.lean` → **exit 0**, 0 bytes output (0 errors, 0 warnings, 0 info).
- **Forbidden-token scan (`sorry|admit|axiom|opaque|unsafe|implemented_by|native_decide|partial`):** **0 matches**.
- **Axiom audit (`#print axioms` on all 33 public `theorem`s via `lake env lean --stdin`):** **33/33 CLEAN** — `heisenberg_quadratic_z1_identity` depends solely on `[propext, Quot.sound]`, and all remaining 32 public `theorem`s depend solely on `[propext, Classical.choice, Quot.sound]` (0 custom axioms, 0 `sorryAx`).
