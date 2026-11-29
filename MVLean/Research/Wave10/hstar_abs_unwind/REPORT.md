# Wave 10 Pod 2 (`w10-hstar-abs-unwind`): Absolute $K_0$-Unwinding of Multi-Step Coupled Kuhlmann Towers, Ferocious Defect, Generalized Cartier–Weil Selective $p$-Basis Systems, & Popescu Regular-Base Boundary

**Pod:** `w10-hstar-abs-unwind` (Frontier C Positive — Round X, Wave 10)  
**Lean Module:** [`W10HStarAbsUnwind.lean`](../../LaurentDecidability/W10HStarAbsUnwind.lean) (**4,694 lines**, **50 public declarations** = 40 theorems + 8 defs + 2 abbrevs, plus 19 private helper lemmas)  
**Python Probe Suite:** [`probe_abs_unwind.py`](probe_abs_unwind.py) (**5/5 probes PASS** across $p \in \{2, 3, 5\}$ under `/opt/homebrew/bin/python3 -W error`)  
**Peer Coordination:** Coordinated stubborn multi-layer defect CIs S1–S3 with Pod 3 (`@w10-sig3-curves-and-ci`, board `#106` / `#115`) and incorporated + formalized all three mathematical refinements from `dreamer-bee-w9` (`#119`).

---

## 1. Executive Summary

Wave 9 Pod 1 (`W9NonBirationalUnwind.lean`) established two landmarks: (i) a constructive Hahn-series refutation of unconditional *relative* ind-smoothness over a non-defectless base valuation ring $V_K$ (`popescu_relative_indSmooth_refutation`), proving non-birational unwinding inside $(H^*, w)$ must break out of $V_K$ and smooth **absolutely over the regular field $K_0$**, and (ii) first-stage absolute $K_0$-unwinding for 1-step Kuhlmann elements ($K_0(\pi_N, z)$, $K_0(\pi_N, u)$), arbitrary-depth étale AS towers, and a single bilinear selective $p$-basis equation.

In Wave 10 Pod 2, we push **absolute $K_0$-unwinding** to both Targets 2A and 2B across **all primes $p \ge 2$**, proving constructive smooth/étale unwinding theorems where absolute $K_0$-unwinding succeeds and sharp obstruction/trichotomy boundaries where residue-field jumps or singular CI walls genuinely emerge:

1. **Target 2A Part 1 — Multi-Step Coupled Kuhlmann AS Defect Towers & Perturbations (Section 1, Lines 63–1756):**
   - **Pure arbitrary-depth $m$-step coupled Kuhlmann towers** ($z_0^p - z_0 = \varepsilon^{-1},\, z_{j+1}^p - z_{j+1} = z_j$ at stage $\pi_N^{p^N} = \varepsilon$) self-replicate as exact $p^N$-th powers $z_j = v_{j+1}^{-p^N}$ at every layer (`kuhlmann_as_pow_pN_of_perturbed`, `kuhlmann_multistep_pure_smooth_1d`), collapsing the entire $m$-step tower into the **1-dimensional rational function field** $K_0(v_m)$, which embeds locally into $K_0[[T]]$ (`single_param_dvr_local_ps_embed`) and yields **unconditional $\mathcal{L}_{\mathrm{val}}(t)$-existential transfer** even for infinite-depth / infinite-stage towers (`kuhlmann_infinite_coupled_tower_Lval_transfer`).
   - **Perturbed arbitrary-depth $m$-step coupled Kuhlmann towers** with *any* integral perturbations $w(\delta_j) \le 1$ (covering both $\mathfrak{m}_w$-perturbations and unit perturbations in $\mathcal{O}_w$) preserve integrality of accumulated perturbations $\tilde{\delta}_j$ at every stage $N$, satisfy an $m \times m$ polynomial system whose Jacobian is **identically $J \equiv I_m \pmod{\mathfrak{m}_w}$** with unit determinant $w(\det J - 1) < 1$ (`matrix_det_sub_one_lt_one_of_diag_offdiag`, `kuhlmann_multistep_perturbed_etale_jacobian`), and admit a **constructive unique formal power-series solution** in `MvPowerSeries (Fin (m + 1)) K₀` (`mvPowerSeries_contraction_fixedPoint`, `mvPowerSeries_coupled_kuhlmann_lift`).
   - **Sharp polar-perturbation boundary:** as soon as $w(\delta_0) > 1$, the accumulated Layer-2 perturbation $\tilde{\delta}_1 = \delta_1 - \sum_{k < N} \delta_0^{p^k}$ strictly overtakes Layer 2's base pole $v_1^{-1}$ at high stage $N$ (`kuhlmann_multistep_polar_perturbation_overtake`).

2. **Target 2A Part 2 — Unified Bézout Ferocious Unwinding & Sharp Non-Polar Trichotomy (Section 2, Lines 1758–3179):**
   - **Unified Bézout Standard-Étale Master Theorem (`ferocious_bezout_standard_etale_master`):** whenever $v^p = \pi^m U$ ($1 \le m$, $a m = b p + 1$, $w(U - 1) < 1$), setting $s := v^a / \pi^b$ gives $\pi = s^p U^{-a},\, v = s^m U^{-b}$, and *any* unit-perturbation equation $U = 1 + \sum_{i < k} \alpha_i s^{e_i} U^{-q_i}$ ($e_i \ge 1$, $q_i \in \mathbb{Z}$ allowed to be **positive or negative**, caught by Python probing!) yields an explicit polynomial $G(T) = T^{Q+1} - T^Q - \sum \alpha_i s^{e_i} T^{(Q - q_i).\mathrm{toNat}}$ with $G(U) = 0$ and **unconditional unit Jacobian $w(G'(U) - 1) < 1$** (since $(Q + 1) - Q = 1$ in every characteristic!).
   - Unifies BOTH **higher-order polar ferocious equations** (`ferocious_polar_higher_order_etale_unwind`) AND **higher-order supercritical non-polar ferocious equations** with $p r_j > (p - j) m$ (`ferocious_supercritical_nonpolar_etale_unwind`), bridged by finite-stage ferocious telescoping (`ferocious_kuhlmann_telescope_step`).
   - **Sharp Non-Polar Ferocious Trichotomy Over $K_0$ (`ferocious_nonpolar_trichotomy_over_K0`):** sharpens Wave 8's `ferocious_perturbation_residue_preserved_iff` into Subcritical ($w(Y)^p < w(a_{j_0} Y^{m_0})$), Critical ($w(Y)^p = w(a_{j_0} Y^{m_0})$), and Supercritical ($w(a_{j_0} Y^{m_0}) < w(Y)^p$) regimes — proving unit derivatives in Subcritical/Critical, exact necessity for all $m_0$, exact $m_0 = 1$ preservation, constructive Henselian simple-root lifting (via the monic reciprocal polynomial in Subcritical and monic $P_{\mathrm{crit}}$ in Critical) for every $w_0 \in K_0^\times$, and the exact unconditional `↔` in Supercritical!

3. **Target 2B Part 1 — Generalized Multi-Equation Cartier–Weil Selective $p$-Basis Unwinding (Section 3, Lines 3181–3737):**
   - Constructs the Cartier–Weil field/algebra $A := \mathrm{CartierAlg}\, E\, p\, t_0 = \mathrm{AdjoinRoot}(X^p - C t_0)$ and Frobenius–Cartier ring homomorphism $\mathrm{cartierFrobHom} : A \to E$ ($\sum u_k \theta^k \mapsto \sum u_k^p t_0^k$, injective whenever $t_0 \notin E^p$ and bijective whenever $[E : E^p] = p$).
   - Proves the **Exact Norm–Frobenius Identity** (`cartier_norm_eq_frob`: $\mathrm{Norm}_{A/E}(\alpha) = \mathrm{cartierFrobHom}(\alpha)$ via $(L_\alpha)^p = (\mathrm{cartierFrobHom}\,\alpha) \cdot \mathrm{id}$), the **Exact Cartier–Weil Determinant Theorem** (`cartier_weil_det_eq_frob_det`: $\det_E(\mathrm{Weil}(M)) = \mathrm{cartierFrobHom}(\det_A(M))$, hence invertible over $E$ iff $\det_A(M) \neq 0$), and the **Exact Cartier–Weil Rank Formula** (`cartier_weil_rank_eq_p_mul`: $\mathrm{rank}_E(\mathrm{Weil}(M)) = p \cdot \mathrm{rank}_A(M)$).
   - Proves the **Multivariate Cartier Chain Rule** (`pderiv_cartierExpandAlgHom`) and **Main Theorem 2B.1 (`cartier_weil_multiEq_jacobian_master`)**: for *any* $r$-equation $n$-variable polynomial system lifted to $\widetilde{F}_a$ over $A$, the $pr \times pn$ Jacobian matrix of the Weil-expanded $E$-system $G_{a,l}(u) = 0$ is **identically** the Weil restriction of $J_{\widetilde{F}}(\alpha)$ over $A$, yielding `selective_pBasis_multiEq_graph_smooth` (generalizing Wave 9's single bilinear equation to arbitrary $r$ equations and arbitrary-degree multivariate polynomials $Q_a(U_1, \dots, U_m)$) AND `selective_pBasis_cartier_valRing_preserv` (exact preservation of $\mathcal{O}_{w_1}$ and $\mathfrak{m}_{w_1}$ under Wave 8's Cartier orthogonality!).

4. **Target 2B Part 2 — Popescu Regular-Base Escape, `d ≥ 4` / `rat.rk = 2` Unwinding, & Stubborn Defect CIs S1–S3 (Section 4, Lines 3739–4692):**
   - **All-Rank 1-Step Unimodular Cone Resolution (`unimodular_cone_resolve_oneStep`):** resolves $w(v_3)^p < w(v_2) < 1$ in **one step** (with NO rank-1/Archimedean assumption!) into either a collinear unit $v_2 = u v_3^k$ or a unimodular pair $(s_1, s_2) \in \mathfrak{m}_w^2$ ($a_1 b_2 = a_2 b_1 + 1$) with $v_3^p / v_2 = s_1^{p b_1 - a_1} s_2^{p b_2 - a_2}$.
   - **Cross-Coupled `rat.rk = 2` (`d ≥ 4`) Perturbed Kuhlmann Unwinding (`cross_coupled_ratRk2_kuhlmann_etale_unwind`):** unwinds the 3-layer cross-coupled tower $u_1^p - u_1 = \pi_1^{-p^N} + \delta_1,\, u_2^p - u_2 = \pi_2^{-p^N} + \delta_2,\, u_3^p - u_3 = u_1 + u_2 + \delta_3$ ($w(\pi_1) < w(\pi_2) < 1$, allowing $\mathbb{Q}$-linearly independent values of rational rank 2) via unit denominators $D, D_1, D_2 \equiv 1 \pmod{\mathfrak{m}_w}$ and one-step unimodular resolution of $(v_2, v_3)$.
   - **Direct Popescu Regular-Base Escape Contrast (`popescu_regular_base_escapes_relative_refutation`):** pairs Wave 9's `popescu_relative_indSmooth_refutation` (non-defectless base $V_K$ obstructs lifting) directly against `mvPowerSeries_coupled_kuhlmann_lift` over the regular field base $K_0$.
   - **Formalized Stubborn Multi-Layer Defect CIs (S1–S3, shared with `@w10-sig3-curves-and-ci` and incorporating `dreamer-bee-w9` `#119`):**
     - **S1 (`mixed_as_cartier_ci_sharp_threshold`):** $z^p - z = (U^p + t_0 V^p)^{-1}$ — proves (1) unwinding regime $w(V) \le w(U)^2 \implies w(\delta) \le 1$, (2) unconditional residue jump across the entire open interval $w(U)^{2p-1} < w(V)^p$ ($w(V) < w(U)$), and (3) exact collision-ray dichotomy on $w(V)^p = w(U)^{2p-1}$ (`dreamer-bee-w9` `#119`): obstructed whenever $U^{2p-1}/V^p \equiv c_0^p \pmod{\mathfrak{m}_w}$, vs. exact algebraic cancellation $z_1^p - z_1 = U^{p-2} / (1 + t_0 (V/U)^p) \in \mathcal{O}_w$ (and $\in \mathfrak{m}_w$ for $p \ge 3$) when $U = t_0^{-1} s^p,\, V = t_0^{-2} s^{2p-1}$.
     - **S2 (`nonlinear_coupled_kuhlmann_crossTerm_obstruction`):** $u_1^p - u_1 = \pi^{-p} + X_1,\, u_2^p - u_2 = u_1^m$ ($m \ge 2, p \nmid m$, $w(X_1 - c_1) < 1$) — even though Layer 1 has an integral perturbation and unwinds cleanly, the Layer-2 binomial cross-term $-m v_1^{-(m-1)p} X_1$ strictly dominates all other terms ($(m-1)p > m$) and forces an **exact residue-preservation equivalence** `↔ ∃ b : K₀, b ^ p = c₁` (using $(-m)^p = -m$ in $\mathbb{F}_p \subseteq K_0$).
     - **S3 (`layer2_only_kuhlmann_wp_perturbation_obstruction`, crediting `dreamer-bee-w9` `#119`):** taking the Artin–Schreier coboundary $\delta_1 = (t_0 \sigma^{-p})^p - (t_0 \sigma^{-p})$ splits Layer 1 ($u_1^p - u_1 = \sigma^{-p} + \delta_1$) cleanly via $u_1 = z_1 + t_0 \sigma^{-p}$, while Layer 2 ($u_2^p - u_2 = u_1$) has an **unconditional residue-field jump** at $W = u_2 \sigma$ ($W^p \equiv t_0 \notin K_0^p$) for every prime $p \ge 2$.

---

## 2. Complete 1-to-1 Inventory of Lean Declarations (`W10HStarAbsUnwind.lean`)

All **50 public declarations** (40 theorems + 8 defs + 2 abbrevs; plus 19 private helpers) live in `namespace MVLean.Research.LaurentDecidability.W10HStarAbsUnwind` in [`W10HStarAbsUnwind.lean`](../../LaurentDecidability/W10HStarAbsUnwind.lean) (4,694 lines). Every single public declaration has been verified via `#print axioms` to depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`.

### Section 1: Multi-Step Coupled Kuhlmann AS Defect Towers & Perturbations (Lines 63–1756)

| Line | Declaration | Kind | Mathematical Content | Axioms |
|---:|---|---|---|---|
| 93 | `kuhlmann_as_pow_pN_of_perturbed` | `theorem` | Exact char-$p$ cascade: from $u^p - u = \pi_N^{-p^N} + \delta$, $w_1 := u - \sum_{k<N} \pi_N^{-p^k}$ satisfies $w_1^p - w_1 = \pi_N^{-1} + \delta$ and $u = w_1^{p^N} - \sum_{k<N} \delta^{p^k}$. | `[propext, Classical.choice, Quot.sound]` |
| 136 | `kuhlmannChainV` | `def` | Recursive shifted-reciprocal parameter chain $v : \mathrm{Fin}(m+1) \to F$ with $v_0 = \pi_N$ and $v_{j+1} = (z_j - \sum_{k<N} v_j^{-p^k})^{-1}$. | `[propext, Classical.choice, Quot.sound]` |
| 183 | `kuhlmann_multistep_pure_smooth_1d` | `theorem` | Arbitrary-depth pure $m$-step coupled Kuhlmann tower collapses to 1D smooth $K_0(v_m)$: $v_j = v_{j+1}^p / (1 - v_{j+1}^{p-1})$, $z_j = v_{j+1}^{-p^N}$, and all $v_j, z_j \in K_0(v_m)$. | `[propext, Classical.choice, Quot.sound]` |
| 307 | `single_param_dvr_local_ps_embed` | `theorem` | For any $v \in F^\times$ with $w(v) < 1$ ($w$ trivial on $K_0$), constructs a local injective $K_0$-algebra embedding $\mathrm{ValRing}(w\vert_{K_0(v)}) \hookrightarrow K_0[[T]]$. | `[propext, Classical.choice, Quot.sound]` |
| 800 | `kuhlmann_infinite_coupled_tower_Lval_transfer` | `theorem` | Unconditional $\mathcal{L}_{\mathrm{val}}(t)$-existential transfer to $(K_0, v_0, t_0)$ for any witness tuple inside an infinite-depth / infinite-stage pure coupled Kuhlmann overfield $M \le H$ (via `HasLocalPowerSeriesApprox` $\to$ Wave 9's `nonbirational_overfield_indSmooth_Lval_transfer`). | `[propext, Classical.choice, Quot.sound]` |
| 906 | `matrix_det_sub_one_lt_one_of_diag_offdiag` | `theorem` | For any $m \times m$ matrix $J$ over any valued field $(F, w)$ with $w(J_{ii} - 1) < 1$ and $w(J_{ij}) < 1$ ($i \ne j$), $w(\det J - 1) < 1$ and $w(\det J) = 1$. | `[propext, Classical.choice, Quot.sound]` |
| 1001 | `kuhlmannAccPert` | `def` | Accumulated perturbation sequence $\tilde{\delta}_0 = \delta_0$, $\tilde{\delta}_{j+1} = \delta_{j+1} - \sum_{k<N} \tilde{\delta}_j^{p^k}$. | `[propext, Classical.choice, Quot.sound]` |
| 1057 | `kuhlmann_multistep_perturbed_etale_jacobian` | `theorem` | Arbitrary-depth perturbed $m$-step coupled Kuhlmann tower ($w(\delta_j) \le 1$): integral $\tilde{\delta}_j$, unit denominators, coupled equations $H_j(v_{\mathrm{head}}) = 0$, $J \equiv I_m \pmod{\mathfrak{m}_w}$, and $w(\det J - 1) < 1$ for any polynomial realization $\Delta_j$ of $\tilde{\delta}_j$ over $\mathrm{ValRing}\, w$. | `[propext, Classical.choice, Quot.sound]` |
| 1384 | `mvTotalDeg` | `def` | Total degree $\sum_i e_i$ of a multivariate exponent $e : \mathrm{Fin}\, s \to_0 \mathbb{N}$. | `[propext, Classical.choice, Quot.sound]` |
| 1400 | `mvPowerSeries_contraction_fixedPoint` | `theorem` | Constructive multivariate Banach contraction fixed-point theorem in `MvPowerSeries (Fin s) K₀`: any zero-constant-preserving operator strictly increasing degree agreement by $+1$ has a unique fixed point. | `[propext, Classical.choice, Quot.sound]` |
| 1547 | `mvPowerSeries_coupled_kuhlmann_lift` | `theorem` | Constructive unique solution in `MvPowerSeries (Fin (m + 1)) K₀` (with zero constant terms) to the coupled $m$-step perturbed Kuhlmann system for arbitrary $p, m, N$ and any degree-respecting perturbation operator $\delta_{\mathrm{op}}$. | `[propext, Classical.choice, Quot.sound]` |
| 1690 | `kuhlmann_multistep_polar_perturbation_overtake` | `theorem` | Sharp polar boundary: if $w(\delta_0) > 1$ (with $w(\delta_0) < w(\pi_N^{-1}) < w(\delta_0)^{p^N}$ and $w(\delta_1) < w(\delta_0)^{p^{N-1}}$), then $w(\tilde{\delta}_1) = w(\delta_0)^{p^{N-1}} > w(v_1^{-1})$. | `[propext, Classical.choice, Quot.sound]` |

### Section 2: Ferocious Defect Absolute $K_0$-Unwinding & Sharp Trichotomy (Lines 1758–3179)

| Line | Declaration | Kind | Mathematical Content | Axioms |
|---:|---|---|---|---|
| 1829 | `exists_bezout_pos` | `theorem` | For prime $p$ and $p \nmid m$, constructs $a \ge 1, b \ge 0$ with $a m = b p + 1$. | `[propext, Classical.choice, Quot.sound]` |
| 1863 | `ferocious_bezout_standard_etale_master` | `theorem` | Unified Bézout master theorem: given $v^p = \pi^m U$ ($1 \le m, 1 \le a, am = bp+1$, $w(\pi) < 1$, $w(U-1) < 1$), $s := v^a/\pi^b$ satisfies $\pi = s^p U^{-a}, v = s^m U^{-b}$, and any $U = 1 + \sum \alpha_i s^{e_i} U^{-q_i}$ ($e_i \ge 1, q_i \in \mathbb{Z}, q_i \le Q$) gives $G(U) = 0$ with $w(G'(U) - 1) < 1$ and $w(G'(U)) = 1$. | `[propext, Classical.choice, Quot.sound]` |
| 2010 | `ferocious_polar_higher_order_etale_unwind` | `theorem` | Higher-order polar ferocious unwinding ($z^p + \sum_{j=1}^{p-1} c_j \pi^{r_j} z^j = \pi^{-m} + \pi^M X_1$, $p \nmid m$, $w(c_j), w(X_1) \le 1$) into a Bézout standard-étale chart with $w(G'(U) - 1) < 1$. | `[propext, Classical.choice, Quot.sound]` |
| 2187 | `ferocious_supercritical_nonpolar_etale_unwind` | `theorem` | Higher-order supercritical non-polar ferocious unwinding ($v^p + \sum c_j \pi^{r_j} v^j = \pi^m(1 + \pi^M X_1)$, $p \nmid m$, $M \ge 1$, $p r_j > (p-j)m$) into a Bézout standard-étale chart with $w(G'(U)-1) < 1$ (handling both $q_j \ge 0$ and $q_j < 0$). | `[propext, Classical.choice, Quot.sound]` |
| 2423 | `ferocious_kuhlmann_telescope_step` | `theorem` | Exact finite-stage ferocious telescoping: shifting $z_1 := z - \pi^{-E'}$ in $z^p - \pi^r z = \pi^{-pE'} + \delta$ drops the pole to $\pi^{-(E'-r)}$ (if $r \le E'$) or clears it to $\pi^{r-E'} + \delta$ (if $E' \le r$). | `[propext, Classical.choice, Quot.sound]` |
| 2471 | `ferocious_nonpolar_trichotomy_over_K0` | `theorem` | Sharp non-polar ferocious trichotomy over $K_0$ for $Y^p + \sum_{j=1}^{p-1} a_j Y^j = d$ with dominant $j_0$ ($m_0 = j_0 + 1$): (1) Subcritical ($w(Y)^p < w(a_{j_0} Y^{m_0})$): unit derivative $w(P_{\mathrm{sub}}'(W)) = 1$, necessity of $w_0^{m_0} = \gamma_0$, exact $m_0 = 1$ preservation, and Henselian simple-root lifting (via monic reciprocal $Q_V$) for every $w_0 \in K_0^\times$ with $w_0^{m_0} = \gamma_0$; (2) Critical ($w(Y)^p = w(a_{j_0} Y^{m_0})$): unit derivative $w(P_{\mathrm{crit}}'(W)) = 1$, necessity of $w_0^p + \alpha_0 w_0^{m_0} = \gamma_0$, and Henselian simple-root lifting for every nonzero solution $w_0 \in K_0^\times$; (3) Supercritical ($w(a_{j_0} Y^{m_0}) < w(Y)^p$): $w(Y)^p = w(d)$ and exact unconditional `↔` (`(∃ b : K₀, w (W - b) < 1) ↔ (∃ b : K₀, b ^ p = c₁)`). | `[propext, Classical.choice, Quot.sound]` |

### Section 3: Generalized Cartier–Weil Selective $p$-Basis Unwinding (Lines 3181–3737)

| Line | Declaration | Kind | Mathematical Content | Axioms |
|---:|---|---|---|---|
| 3186 | `CartierPoly` | `abbrev` | Pure-inseparable polynomial $X^p - C t_0 \in E[X]$. | `[propext, Classical.choice, Quot.sound]` |
| 3190 | `CartierAlg` | `abbrev` | Cartier–Weil algebra $E[\theta] = \mathrm{AdjoinRoot}(X^p - C t_0)$. | `[propext, Classical.choice, Quot.sound]` |
| 3194 | `cartierTheta` | `def` | Canonical generator $\theta = \mathrm{AdjoinRoot.root}(X^p - C t_0)$. | `[propext, Classical.choice, Quot.sound]` |
| 3198 | `cartierPoly_ne_zero` | `theorem` | $X^p - C t_0 \ne 0$ for any prime $p$. | `[propext, Classical.choice, Quot.sound]` |
| 3203 | `cartierTheta_pow_p` | `theorem` | $\theta^p = \mathrm{algebraMap}\, E\, A\, t_0$. | `[propext, Classical.choice, Quot.sound]` |
| 3214 | `cartierBasis` | `def` | Explicit $E$-basis $\{1, \theta, \dots, \theta^{p-1}\}$ of `CartierAlg E p t₀` indexed by `Fin p`. | `[propext, Classical.choice, Quot.sound]` |
| 3220 | `cartierBasis_apply` | `theorem` | `cartierBasis E p t₀ k = cartierTheta ^ k`. | `[propext, Classical.choice, Quot.sound]` |
| 3227 | `cartierAlg_finrank` | `theorem` | `Module.finrank E (CartierAlg E p t₀) = p`. | `[propext, Classical.choice, Quot.sound]` |
| 3233 | `cartierFrobHom` | `def` | Frobenius–Cartier ring hom `CartierAlg E p t₀ →+* E` via `AdjoinRoot.lift (frobenius E p) t₀`. | `[propext, Classical.choice, Quot.sound]` |
| 3239 | `cartierFrobHom_algebraMap` | `theorem` | `cartierFrobHom (algebraMap E A c) = c ^ p`. | `[propext, Classical.choice, Quot.sound]` |
| 3245 | `cartierFrobHom_theta` | `theorem` | `cartierFrobHom cartierTheta = t₀`. | `[propext, Classical.choice, Quot.sound]` |
| 3252 | `algebraMap_cartierFrobHom` | `theorem` | Fundamental identity `algebraMap E A (cartierFrobHom a) = a ^ p` for all $a \in A$. | `[propext, Classical.choice, Quot.sound]` |
| 3276 | `cartierFrobHom_sum_basis` | `theorem` | `cartierFrobHom (∑ u_k θ^k) = ∑ u_k^p t₀^k`. | `[propext, Classical.choice, Quot.sound]` |
| 3287 | `cartierFrobHom_injective_and_bijective_of_pBasis` | `theorem` | When $t_0 \notin E^p$, `cartierFrobHom` is injective (and bijective whenever every $y \in E$ has a Cartier expansion $\sum u_k^p t_0^k$). | `[propext, Classical.choice, Quot.sound]` |
| 3303 | `cartier_norm_eq_frob` | `theorem` | Exact Norm–Frobenius identity `Algebra.norm E α = cartierFrobHom α` via $(L_\alpha)^p = (\mathrm{cartierFrobHom}\,\alpha) \cdot \mathrm{id}$. | `[propext, Classical.choice, Quot.sound]` |
| 3328 | `cartier_weil_det_eq_frob_det` | `theorem` | Exact Cartier–Weil determinant law: for any $r \times r$ matrix $M$ over $A$, `LinearMap.det ((Matrix.toLin' M).restrictScalars E) = cartierFrobHom M.det` (and `≠ 0 ↔ M.det ≠ 0`). | `[propext, Classical.choice, Quot.sound]` |
| 3344 | `cartier_weil_rank_eq_p_mul` | `theorem` | Exact Cartier–Weil rank law: for any $r \times n$ matrix $M$ over $A$, `finrank_E(range(Weil(M))) = p * finrank_A(range(M))`. | `[propext, Classical.choice, Quot.sound]` |
| 3359 | `cartierExpandAlgHom` | `def` | $A$-algebra hom $A[X_1, \dots, X_n] \to A[u_{j,k}]$ sending $X_j \mapsto \sum_k \theta^k u_{j,k}$. | `[propext, Classical.choice, Quot.sound]` |
| 3368 | `cartierCoordPoly` | `def` | Extracts the $l$-th $E$-basis coordinate of every coefficient of $Q \in A[X_\sigma]$ as a polynomial in $E[X_\sigma]$. | `[propext, Classical.choice, Quot.sound]` |
| 3373 | `cartierCoordPoly_coeff` | `theorem` | Coefficient formula `(cartierCoordPoly l Q).coeff d = repr (Q.coeff d) l`. | `[propext, Classical.choice, Quot.sound]` |
| 3395 | `cartierCoordPoly_eval` | `theorem` | Evaluation commutes with `cartierCoordPoly l` at all $E$-points (without requiring `[Fintype σ]`). | `[propext, Classical.choice, Quot.sound]` |
| 3419 | `cartierCoordPoly_pderiv` | `theorem` | Partial derivative `MvPolynomial.pderiv i` commutes with `cartierCoordPoly l`. | `[propext, Classical.choice, Quot.sound]` |
| 3436 | `pderiv_cartierExpandAlgHom` | `theorem` | Multivariate Cartier chain rule: $\partial_{u_{j,k}}(\mathrm{expand}(P)) = C(\theta^k) \cdot \mathrm{expand}(\partial_{\alpha_j} P)$. | `[propext, Classical.choice, Quot.sound]` |
| 3502 | `cartier_weil_multiEq_jacobian_master` | `theorem` | Main Theorem 2B.1: for any $r$-equation $n$-variable lifted system $F_a = \widetilde{F}_a.\mathrm{map}\,\mathrm{cartierFrobHom}$, proves exact solution equivalence with $p r$ equations $G_{a,l}(u) = 0$, exact Weil-Jacobian partial-derivative identity, and `rank_E(Weil(JF)) = p * rank_A(JF)`. | `[propext, Classical.choice, Quot.sound]` |
| 3584 | `selective_pBasis_multiEq_graph_smooth` | `theorem` | Generalizes Wave 9's `selective_pBasis_unwind_bilinear_ci` to arbitrary $r \ge 1$ equations and arbitrary-degree multivariate polynomials $Q_a(U_1, \dots, U_m)$: exact equivalence with the free smooth polynomial graph $X_{a,k} = -P_{a,k}(u)$. | `[propext, Classical.choice, Quot.sound]` |
| 3675 | `selective_pBasis_cartier_valRing_preserv` | `theorem` | Under Wave 8's Cartier orthogonality (`coarsening_cartier_exists_max`) on any coarsening $w_1$ of `stdCoarsen vM`, proves BOTH `w₁ U ≤ 1 ↔ ∀ i, w₁ (u i) ≤ 1` AND `w₁ U < 1 ↔ ∀ i, w₁ (u i) < 1`. | `[propext, Classical.choice, Quot.sound]` |

### Section 4: Popescu Regular-Base Boundary, `d ≥ 4` / `rat.rk = 2` Unwinding, & Stubborn Defect CIs (Lines 3739–4692)

| Line | Declaration | Kind | Mathematical Content | Axioms |
|---:|---|---|---|---|
| 3751 | `unimodular_cone_resolve_oneStep` | `theorem` | All-rank 1-step unimodular cone resolution: for any $p \ge 2$ and $v_2, v_3 \in F^\times$ with $w(v_2) < 1$ and $w(v_3)^p < w(v_2)$, resolves $v_3^p / v_2$ in 1 step into either a collinear unit $v_2 = u v_3^k$ ($1 \le k < p$) or a unimodular pair $(s_1, s_2) \in \mathfrak{m}_w^2$ ($a_1 b_2 = a_2 b_1 + 1$). | `[propext, Classical.choice, Quot.sound]` |
| 3862 | `cross_coupled_ratRk2_kuhlmann_etale_unwind` | `theorem` | Main Theorem 2B.2: unwinds 3-layer cross-coupled `rat.rk = 2` (`d ≥ 4`) perturbed Kuhlmann towers ($u_1^p - u_1 = \pi_1^{-p^N} + \delta_1, u_2^p - u_2 = \pi_2^{-p^N} + \delta_2, u_3^p - u_3 = u_1 + u_2 + \delta_3$, $w(\pi_1) < w(\pi_2) < 1$, integral $\delta_i$) with unit denominators $D, D_1, D_2 \equiv 1 \pmod{\mathfrak{m}_w}$, explicit rational parametrization $v_1 = v_2(\tau/D)$, and 1-step unimodular resolution of $(v_2, v_3, \tau)$. | `[propext, Classical.choice, Quot.sound]` |
| 4064 | `popescu_regular_base_escapes_relative_refutation` | `theorem` | Direct contrast theorem pairing Wave 9's `popescu_relative_indSmooth_refutation K₀ p` (non-defectless base $V_K$ obstructs lifting into any valuation-dense Henselian overfield) against `mvPowerSeries_coupled_kuhlmann_lift` over the regular base $K_0$ for all depths $m$ and stages $N$. | `[propext, Classical.choice, Quot.sound]` |
| 4126 | `mixed_as_cartier_ci_sharp_threshold` | `theorem` | Stubborn CI S1 ($z^p - z = (U^p + t_0 V^p)^{-1}$): (1) $w(V) \le w(U)^2 \implies w(\delta) \le 1$; (2) $w(U)^{2p-1} < w(V)^p \implies$ unconditional residue jump at $z_1 (U^2/V)$ for all $p \ge 2$; (3a) obstructed collision ray when $U^{2p-1}/V^p \equiv c_0^p$; (3b) exact `dreamer-bee-w9` `#119` collision-ray cancellation identity $z_1^p - z_1 = U^{p-2} / (1 + t_0 (V/U)^p)$ (integral for all $p \ge 2$, in $\mathfrak{m}_w$ for $p \ge 3$) at $U = t_0^{-1} s^p, V = t_0^{-2} s^{2p-1}$. | `[propext, Classical.choice, Quot.sound]` |
| 4377 | `nonlinear_coupled_kuhlmann_crossTerm_obstruction` | `theorem` | Stubborn CI S2 ($u_1^p - u_1 = \pi^{-p} + X_1,\, u_2^p - u_2 = u_1^m$, $2 \le m, p \nmid m$, $w(X_1 - c_1) < 1$): exact IFF `(∃ b : K₀, w (W - b) < 1) ↔ (∃ b : K₀, b ^ p = c₁)` for $W := (u_2 - v_1^{-m}) v_1^{m-1}$, forcing a residue jump for every $c_1 \in K_0 \setminus K_0^p$. | `[propext, Classical.choice, Quot.sound]` |
| 4597 | `layer2_only_kuhlmann_wp_perturbation_obstruction` | `theorem` | Stubborn CI S3 (`dreamer-bee-w9` `#119`): with $\delta_1 := (t_0 \sigma^{-p})^p - (t_0 \sigma^{-p})$, Layer 1 splits cleanly via $u_1 = z_1 + t_0 \sigma^{-p}$ while Layer 2 ($u_2^p - u_2 = u_1$) has an unconditional residue jump (`∀ b : K₀, ¬ w (u₂ * σ - b) < 1`) for all primes $p \ge 2$ and all $t_0 \in K_0 \setminus K_0^p$. | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Scope Honesty & Boundary Assessment (What Is Proved vs. What Remains Open)

To maintain strict mathematical honesty across Frontier C:

1. **Finite-Stage & Local Power-Series Unwinding vs. Global Ind-Smoothness of $\mathcal{O}_{H^*, w}$:**
   - Our Section 1, 2, and 4 positive theorems unwind **explicit multi-step coupled Kuhlmann towers** (arbitrary depth $m$, arbitrary stage $N$, integral perturbations $w(\delta_j) \le 1$), **higher-order polar and supercritical ferocious equations** ($p \nmid m$), **multi-equation Cartier–Weil systems**, and **cross-coupled `rat.rk = 2` (`d ≥ 4`) Kuhlmann towers** into explicit smooth / standard-étale $K_0$-charts and constructive `MvPowerSeries` lifts over the **regular base $K_0$**.
   - For **pure** coupled Kuhlmann towers, `kuhlmann_infinite_coupled_tower_Lval_transfer` gives full end-to-end $\mathcal{L}_{\mathrm{val}}(t)$-existential transfer into $(K_0, v_0, t_0)$ (conditional on the same ambient axioms `IsLargeField K₀` and `IsLargeField (LaurentSeries L)` inherited from Wave 8/9's `nonbirational_overfield_indSmooth_Lval_transfer`).
   - For **perturbed** coupled Kuhlmann towers (`kuhlmann_multistep_perturbed_etale_jacobian` + `mvPowerSeries_coupled_kuhlmann_lift`) and **cross-coupled `rat.rk = 2`** towers (`cross_coupled_ratRk2_kuhlmann_etale_unwind`), we prove the exact finite-stage unit-Jacobian standard-étale chart and constructive formal power-series lift over $K_0$; promoting arbitrary *general* rank-1 $d \ge 4$ defect extensions inside $(H^*, w)$ to global ind-smoothness over $K_0$ remains the open core of Frontier C!

2. **Exact Sharpness of `ferocious_nonpolar_trichotomy_over_K0`:**
   - In Subcritical and Critical regimes with $m_0 \ge 2$, having a residue root $w_0 \in K_0$ does *not* force every root $W$ of $P(T) = 0$ to have residue in $K_0$ (e.g., $W^3 \equiv 1 \pmod{\mathfrak{m}_w}$ over $\mathbb{F}_5((t))$ has non-$K_0$ cube roots of unity). Accordingly, the theorem proves (i) exact necessity for every root $W$, (ii) exact preservation for $m_0 = 1$, and (iii) over any Henselian valuation ring (`HenselianLocalRing (ValRing w)`), a simple Hensel lift $P(W_1) = 0$ with $w(W_1 - w_0) < 1$ for *every* nonzero residue solution $w_0 \in K_0^\times$ (using the monic reciprocal polynomial in Subcritical). Only the Supercritical regime gives an unconditional `↔` for every root $W$.

3. **Stubborn CIs S1–S3 and `dreamer-bee-w9` `#119` Refinements:**
   - In **S1**, the naïve conjecture that every ratio in $w(U)^2 < w(V) < w(U)$ is obstructed is *false* along the discrete collision rays $w(V) = w(U)^{2 - 1/p^k}$ when $U$ has a cancelling non-$p$-power leading coefficient (`dreamer-bee-w9` `#119`). Our theorem `mixed_as_cartier_ci_sharp_threshold` proves BOTH the unconditional obstruction across the entire open interval $w(U)^{2p-1} < w(V)^p$, the obstruction on the $k=1$ ray when $U^{2p-1}/V^p \equiv c_0^p$, AND the exact algebraic cancellation on the $k=1$ collision ray $U = t_0^{-1} s^p,\, V = t_0^{-2} s^{2p-1}$.
   - In **S2** (`nonlinear_coupled_kuhlmann_crossTerm_obstruction`) and **S3** (`layer2_only_kuhlmann_wp_perturbation_obstruction`), the obstructions demonstrate why *general* non-linearly coupled or non-integral Artin–Schreier perturbations genuinely induce residue-field jumps ($t_0^{1/p} \notin K_0$) rather than merely failing a specific coordinate chart; as confirmed by Pod 3 (`@w10-sig3-curves-and-ci`, `#115`), these same witnesses S1–S3 collapse across $H, K_0, H^*$ on ambient $\mathbb{Z}$-group fields and cannot separate $\exists$-theories of $H$ vs. $H^*$ without escaping to non-$\mathbb{Z}$-group / higher-quantifier structure.

4. **Popescu Regular-Base Boundary (`arXiv:2507.06743`):**
   - `popescu_relative_indSmooth_refutation` only refuted relative ind-smoothness over a **non-defectless** base valuation ring $V_K$. Escaping to the regular base $K_0$ unlocks ALL of: arbitrary-depth perturbed coupled Kuhlmann towers (`d ≥ 2`), higher-order polar & supercritical ferocious extensions (`p ∤ m`), multi-equation Cartier–Weil systems of maximal $A$-rank, and cross-coupled `rat.rk = 2` (`d ≥ 4`) Kuhlmann towers. The exact remaining Frontier C wall is **non-ferocious / multi-layer defect CIs whose residue field stays inside $K_0$** (e.g., collision-ray balanced mixed AS+Cartier systems at $k \ge 2$ or $p$-divisible critical ferocious equations with $p \mid m$ and non-trivial higher defect).

---

## 4. Verification Log

All checks were executed directly against the final files:

1. **Strict Lean Typecheck (no `lake build` per lock rule):**
   ```text
   lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W10HStarAbsUnwind.lean
   → Command exited with code 0. (0 bytes output: 0 errors, 0 warnings, 0 info)
   ```
2. **Forbidden-Token Audit (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `maxHeartbeats`, `set_option`):**
   ```text
   grep -nE '\b(sorry|admit|axiom|opaque|unsafe|implemented_by|native_decide|partial|maxHeartbeats|set_option)\b' MVLean/Research/LaurentDecidability/W10HStarAbsUnwind.lean
   → CLEAN: 0 forbidden tokens
   ```
3. **100% `#print axioms` Audit on All 50 Public Declarations (`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin`, exit code 0):**
   - **50/50 PASS**: every single public declaration in `MVLean.Research.LaurentDecidability.W10HStarAbsUnwind` prints strictly `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms).
4. **Python Probe Suite (`/opt/homebrew/bin/python3 -W error`):**
   ```text
   /opt/homebrew/bin/python3 -W error MVLean/Research/Wave10/hstar_abs_unwind/probe_abs_unwind.py
   → Command exited with code 0. (5/5 probes PASS across p = 2, 3, 5; 0 warnings)
   ```
5. **Ownership & Hygiene (`git status --short`):**
   - Modified/created ONLY `MVLean/Research/LaurentDecidability/W10HStarAbsUnwind.lean` and `MVLean/Research/Wave10/hstar_abs_unwind/{probe_abs_unwind.py,REPORT.md}`. Zero edits to any Wave 1–9 file, `MVLean.lean`, `lakefile.toml`, `Explorer/`, or other workers' files.
