# Wave 9 Pod 1 (`w9-nonbirational-unwind`) Report: Non-Birational Defect Unwinding Inside $(H^*, w)$, Constructive Refutation of Unconditional Relative Ind-Smoothness, & Popescu Néron-Desingularization Equivalence

**Pod:** Pod 1 (`w9-nonbirational-unwind`) — Frontier C Positive (Non-Birational $H^*$-Embedding Leverage on the Residual $d = 4$ Rank-1 Algebraic Char-$p$ Defect Wall)
**Formalization Module:** `MVLean/Research/LaurentDecidability/W9NonBirationalUnwind.lean` (**4,645 lines**, **50 public declarations**, **0 errors, 0 warnings, 0 info**, **0 forbidden tokens**, **0 `maxHeartbeats`**, **50/50** `#print axioms` strictly $\subseteq [\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}]$)
**Computational Verification Suite:** `MVLean/Research/Wave9/nonbirational_unwind/probe_nonbirational_unwind.py` (**6/6 probes PASS** under `/opt/homebrew/bin/python3 -W error`, exit 0)

---

## 1. Executive Summary

Wave 8 narrowed the 60-year `d = 4` positive-characteristic Laurent decidability wall ($\sigma(K_0) \prec_{\exists} H^*$) to **rank-1 (`rat.rk ∈ {1, 2, 3}`), non-Abhyankar, genuinely algebraic char-$p$ defect extensions**, where birational Popescu smoothing (`arXiv:2305.00178`) only yields Complete Intersections and singular CI points fail Pop largeness (`W8PopescuSmoothInd.singular_ci_point_fails_zariski_density`).

Wave 9 Pod 1 systematically attacked the **non-birational $H^*$-embedding elbow room** available to our model-theoretic transfer target: since $F = K_0(\bar x, \bar w)$ embeds into the $w$-defectless ambient $(H^*, w)$ with $k_w(H^*) = K_0$, $\mathcal{L}_{\mathrm{val}}(t)$-existential transfer does **not** require $\mathcal{O}_{F,w}$ itself to be ind-smooth — it only requires $F$ to embed into **some** non-birational overfield $F \subseteq M \subseteq H^*$ (of arbitrary, even infinite, transcendence degree) admitting a smooth/ind-smooth $K_0$-subalgebra chart or `IterLaurent` embedding.

Our main proved results (100% machine-checked in Lean 4.36.0 with zero custom axioms) establish BOTH new positive unwinding territory AND the exact structural obstruction wall:

1. **Non-Birational Overfield Transfer Engine (Target 1A, §1):** Every intermediate field $K_0 \subseteq M \subseteq H^*$ automatically preserves residue field $k_w(M) = K_0$ (`intermediateField_residue_preserving_of_ambient`), and **any** Cohen `IterLaurent` embedding (`nonbirational_cohen_Lval_transfer`) or Popescu ind-smooth subalgebra approximation (`nonbirational_overfield_indSmooth_Lval_transfer`) on **any** overfield $F \subseteq M \subseteq H^*$ yields unconditional $\mathcal{L}_{\mathrm{val}}(t)$-existential transfer for all $d \ge 1$.
2. **Constructive Multivariable Power-Series AS Lifting & Arbitrary-Depth Tower Unwinding (Target 1A, §2):** Using the constructive char-$p$ multivariable Artin–Schreier root $y_{\mathrm{root}} = -\sum_{n \ge 0} \alpha^{p^n} \in K_0[[T_1, \dots, T_s]]$ (`mvPowerSeries_as_root`, delegating core lemma to `@helper-bee` `#69`), we prove that local $K_0$-embeddings $A \hookrightarrow K_0[[T_1, \dots, T_s]]$ are preserved across **arbitrary finite towers** of standard-étale AS extensions $y^p - y = \tilde a \in \mathfrak{m}_w \cap A$ (`etale_as_step_extends_local_ps_embed`, `etale_as_tower_preserves_local_ps_embed`), unit localizations (`local_ps_embed_adjoin_unit_inv`), and rank-1 denominator clearance $(y^{p-1} - 1)^N z \in \mathcal{O}_{E,w}[y]$ (`rankOne_etale_as_valRing_eq_unit_loc`), yielding the unconditional tower-unwinding transfer theorem `nonbirational_as_tower_unwind_Lval_transfer`.
3. **Concrete Unwinding Classes Carving Out the Residual Algebraic Defect Wall (Target 1A, §3):**
   - **Absolute $K_0$-unwinding of Kuhlmann AS defect and its transcendental perturbation (all primes $p \ge 2$, all finite stages $N \ge 1$):** Breaking out of the non-defectless base $V = \mathcal{O}_{K,w}$ ($K = K_0(\varepsilon^{1/p^\infty})$) over $K_0$, BOTH the Kuhlmann AS defect extension $K(z)$ (`kuhlmann_finiteStage_z_smooth_param`: 1D smooth chart $\pi_N = v_N^p / (1 - v_N^{p-1})$) AND its transcendental perturbation $K(u)$ ($u = z - \eta$, `kuhlmann_finiteStage_u_etale_jacobian_unit`: 2D standard-étale chart $H(\pi_N, v_N, X_1) = 0$ with unit Jacobian $\partial_{\pi_N} H \equiv 1 \pmod{\mathfrak{m}_w}$) unwind completely!
   - **Purely inseparable defect & selective $p$-basis unwinding:** `pth_power_poly_collapses_of_not_pth_pow`, `ramified_pth_root_unwinds_linear`, `insep_defect_powerSeries_unwind`, and **`selective_pBasis_unwind_bilinear_ci`** (all primes $p \ge 2$, crediting `dreamer-bee-w9` `#77`, unwinding singular bilinear pure-inseparable hypersurfaces $\sum_{k=0}^{p-1} X_k^p t_0^k + U V = 0$ into a free smooth polynomial chart in $2p$ Cartier coordinates).
   - **Divisible-value-group tame $m$-th root unwinding:** `divisible_coarse_tame_root_decomp` ($x = c_0 \sigma^m$ inside $(H^*, w)$ for all $p \nmid m$).
   - **Coupled AS chain cascade vs. single $\wp^{k+1}$-preimage simultaneous unwinding:** `as_coupled_chain_cascade_and_preimage_unwind` (all primes $p \ge 2$, all depths $k \ge 0$, crediting `dreamer-bee-w9` `#77`): naive 1-step splitting $z_0' = z_0 - u_0$ cascades the exact fresh defect distance of $u_0$ into layer 1, whereas a single $(k+1)$-step preimage $u$ with $w(a_0 - \wp^{k+1}(u)) < 1$ unwinds **all $k+1$ layers simultaneously** into $\mathcal{O}_w$!
4. **Exact Structural Obstructions & Constructive Hahn-Series Refutation of Unconditional Relative Ind-Smoothness (Target 1A, §4A & §4B):**
   - **Obstruction O1 (`infinitesimal_splitting_reemerges_defect_in_residue`):** Adjoining an infinitesimal splitting witness $u = z - \eta$ ($w(\eta) \ll \Gamma_{E(z)}$, captured by a coarsening $w_1$ trivial on $E(z)$ with $w_1(\eta) < 1$) turns $E(u, z)/E(u)$ standard-étale at the **exact cost** of re-embedding $E(z)/E$ verbatim inside $\mathrm{ResField}(w_1|_{E(u)})$.
   - **Obstruction O2 (`popescu_relative_indSmooth_refutation` — Refining Popescu `arXiv:2206.00472` Thm. 4 / *Manuscripta Math.* 176 (2025) & `arXiv:2507.06743` Thm. 14):** Inside `HahnSeries (ZInvPSubring p) K₀` for **every** char-$p$ field $K_0$ and **every** prime $p \ge 2$, we explicitly construct $K = K_0(\varepsilon^{1/p^\infty}) \subset K(u)$ with $u = z - \eta$ ($\eta =$ explicit Liouville gap series `liouvilleGapSeries`, `@helper-bee` `#69`), and prove unconditionally:
     1. $K(u)/K$ is **trdeg-1 pure transcendental** (`uPopescu_transcendental_over_kuhlmannBase`) and **immediate** (`popescu_trans_immediate`);
     2. $\varepsilon^{-1} \notin \wp(L)$ for **every** valuation-dense overfield $L \supseteq K$, including $K^h$ and $\widehat{K}$ (`kuhlmannBase_as_val_gt_one`, `kuhlmannBase_as_no_root_in_dense_overfield`);
     3. $y = \varepsilon^{1/p} u, X_1 = \varepsilon^{-1}(u^p - u - \varepsilon^{-1}) \in V' = \mathcal{O}_{K(u), w}$ satisfy $y^p - c^{p-1} y - 1 = \varepsilon^2 X_1$, yet **NO** $V$-subalgebra $A \subseteq V'$ containing $\{y, X_1\}$ admits a $V$-algebra homomorphism $\psi : A \to \mathcal{O}_{L, w_L}$ for **any** Henselian dense overfield $L \supseteq K$ (`popescu_ci_no_henselian_hom`, `popescu_relative_indSmooth_refutation`);
     4. By contrast, **every** standard-smooth relative-dimension-1 $V$-algebra with a $k_V$-point **does** admit such a $V$-homomorphism to $\mathcal{O}_{L, w_L}$ (`standard_smooth_relDimOne_lifts_to_henselian`).
     - **Structural takeaway:** Relative ind-smoothness **fails** even for trdeg-1 pure transcendental immediate extensions over a non-defectless base $V$ when the generator realizes an algebraic-type pseudo-Cauchy cut; non-birational unwinding inside $(H^*, w)$ **must** break out of $V$ and smooth **absolutely over $K_0$** (as in §3's `kuhlmann_finiteStage_u_etale_jacobian_unit`).
5. **Exact 3-Way Popescu Néron-Desingularization Equivalence & Stubborn Coupled Defect CIs (Target 1B, §5):**
   - `sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable`: proves the **exact 3-way `↔`** equivalence:
     $$(\sigma(K_0) \prec_\exists^{\mathcal{L}_{\mathrm{val}}(t)} H^*) \iff (K_0 \prec_\exists^{\mathcal{L}_{\mathrm{ring}}} \mathcal{O}_{H^*, w}) \iff (\text{every f.g. } K_0\text{-subalgebra of } \mathcal{O}_{H^*, w} \text{ locally factors through } \mathrm{IterLaurent}\; K_0\; s).$$
   - Formalized two stubborn coupled defect CI families (`coupled_kuhlmann_ci_jacobian_rank_drop` — Jacobian rank $\le 1 < 2$ over $K_0$ at all $K_0$-points, dropping to $0$ at $x_1 = 0$ for $p \ge 3$ — and `cartier_coupled_ci_forces_pth_power`) and fed them directly to Pod 2 (`#65` → audited & formally collapsed in `W9DefectCISeparator.lean` `#72`, `#82`, `#83`).

---

## 2. Complete Inventory of Formalized Lean Declarations (`W9NonBirationalUnwind.lean`)

All **50 public declarations** in `MVLean.Research.LaurentDecidability.W9NonBirationalUnwind` were typechecked via `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W9NonBirationalUnwind.lean` (**exit 0, 0 errors, 0 warnings, 0 info**) and audited via `#print axioms` (**50/50** strictly $\subseteq [\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}]$).

### Section 1: Non-Birational Overfield Smooth-Transfer Engine (`NonBirationalTransferEngine`)
| Line | Declaration | Mathematical Statement | Axioms |
|---:|---|---|---|
| 85 | `intermediateField_residue_preserving_of_ambient` | Every intermediate field $K_0 \subseteq M \subseteq H$ inherits `IsResiduePreservingVal K₀ M (w|_M)` automatically (arbitrary trdeg). | `[propext, Classical.choice, Quot.sound]` |
| 107 | `nonbirational_cohen_Lval_transfer` | If witness field $F = K_0(\bar x, \bar w)$ embeds into ANY overfield $M \subseteq H$ with a $K_0$-embedding $M \hookrightarrow \mathrm{IterLaurent}\; K_0\; s$, then $\varphi$ transfers unconditionally to $(K_0, v_0, t_0)$. | `[propext, Classical.choice, Quot.sound]` |
| 141 | `nonbirational_overfield_indSmooth_Lval_transfer` | If $F$ embeds into ANY overfield $M \subseteq H$ whose valuation ring satisfies `HasIndSmoothCohenApprox`, then $\varphi$ transfers unconditionally to $(K_0, v_0, t_0)$ (all $d \ge 1$). | `[propext, Classical.choice, Quot.sound]` |

### Section 2: Multivariable Power-Series AS Lifting & Arbitrary-Depth Tower Unwinding (`EtaleASTowerPowerSeriesUnwinding`)
| Line | Declaration | Mathematical Statement | Axioms |
|---:|---|---|---|
| 341 | `mvPowerSeriesToIterLaurent` | Explicit $K_0$-algebra embedding `MvPowerSeries (Fin s) K₀ →ₐ[K₀] IterLaurent K₀ s` (with `@helper-bee` `#69`). | `[propext, Classical.choice, Quot.sound]` |
| 366 | `mvPowerSeriesToIterLaurent_injective` | Proof of injectivity of `mvPowerSeriesToIterLaurent K₀ s` for all $s \in \mathbb{N}$ (with `@helper-bee` `#69`). | `[propext, Classical.choice, Quot.sound]` |
| 440 | `mvPowerSeries_as_root` | Constructive char-$p$ multivariable AS root: for any $\alpha \in K_0[[T_1, \dots, T_s]]$ with $\alpha(0) = 0$, $y = -\sum_{k \ge 0} \alpha^{p^k}$ satisfies $y(0) = 0$ and $y^p - y = \alpha$ (with `@helper-bee` `#69`). | `[propext, Classical.choice, Quot.sound]` |
| 505 | `HasLocalPowerSeriesApprox` | Local power-series approximation predicate on $\mathcal{O}_{M,w}$ (every finite tuple lies in a subalgebra $A$ with injective local $K_0$-embedding $A \hookrightarrow K_0[[T_1, \dots, T_s]]$). | `[propext, Classical.choice, Quot.sound]` |
| 525 | `HasLocalPowerSeriesApprox.toHasIndSmoothCohenApprox` | `HasLocalPowerSeriesApprox` implies `HasIndSmoothCohenApprox` via `mvPowerSeriesToIterLaurent`. | `[propext, Classical.choice, Quot.sound]` |
| 540 | `as_poly_irreducible_of_no_root` | Artin–Schreier irreducibility criterion: $X^p - X - a \in L[X]$ is irreducible iff $a \notin \wp(L)$. | `[propext, Classical.choice, Quot.sound]` |
| 781 | `as_defect_shift_to_maxIdeal` | Defect-killing shift lemma: if $w(a - (u^p - u)) < 1$ and $k_w(H) = K_0$, shifting $z \mapsto y = z - u - c_0$ yields $w(y) < 1$ and $y^p - y = a - (u^p - u) - (c_0^p - c_0) \in \mathfrak{m}_w$. | `[propext, Classical.choice, Quot.sound]` |
| 828 | `etale_as_step_extends_local_ps_embed` | Single-step preservation: adjoining $y \in \mathfrak{m}_w$ with $y^p - y = \tilde a \in A$ (irreducible over $\mathrm{Frac}(A)$) extends an injective local embedding $A \hookrightarrow K_0[[T_1, \dots, T_s]]$ to an injective local embedding $A[y] \hookrightarrow K_0[[T_1, \dots, T_s]]$. | `[propext, Classical.choice, Quot.sound]` |
| 1258 | `local_ps_embed_adjoin_unit_inv` | Unit-localization preservation: adjoining $u^{-1}$ for any $u \in A$ with $w(u) = 1$ extends an injective local embedding $A \hookrightarrow K_0[[T_1, \dots, T_s]]$ to $A[u^{-1}] \hookrightarrow K_0[[T_1, \dots, T_s]]$. | `[propext, Classical.choice, Quot.sound]` |
| 1443 | `rankOne_etale_as_valRing_eq_unit_loc` | Rank-1 denominator clearance: for Archimedean $w$ and $y \in \mathfrak{m}_w$ with $y^p - y = \tilde a \in \mathcal{O}_{E,w}$, every $z = \sum_{j<p} c_j y^j \in \mathcal{O}_{E(y),w}$ satisfies $(y^{p-1}-1)^N z \in \mathcal{O}_{E,w}[y]$ with $w(y^{p-1}-1)=1$. | `[propext, Classical.choice, Quot.sound]` |
| 1650 | `etale_as_tower_preserves_local_ps_embed` | Arbitrary-depth induction: any $k$-step tower of irreducible standard-étale AS extensions $A_0 \subset A_1 \subset \dots \subset A_k$ preserves injective local power-series embeddings. | `[propext, Classical.choice, Quot.sound]` |
| 1700 | `nonbirational_as_tower_unwind_Lval_transfer` | End-to-end unconditional $\mathcal{L}_{\mathrm{val}}(t)$-transfer whenever witness tuples lie inside an arbitrary-depth unwound standard-étale AS tower over a local power-series base. | `[propext, Classical.choice, Quot.sound]` |

### Section 3: Concrete Non-Birational Unwinding Classes (`ConcreteDefectUnwinding`)
| Line | Declaration | Mathematical Statement | Axioms |
|---:|---|---|---|
| 1771 | `kuhlmann_finiteStage_telescope` | Exact char-$p$ telescoping identity: for $e_N = \sum_{k<N} \pi_N^{-p^k}$, $e_N^p - e_N = \pi_N^{-p^N} - \pi_N^{-1}$ (all $p \ge 2, N \ge 1$). | `[propext, Classical.choice, Quot.sound]` |
| 1800 | `kuhlmann_finiteStage_z_smooth_param` | Absolute $K_0$-unwinding of Kuhlmann AS defect $K_0(\pi_N, z)$: $v_N = (z - e_N)^{-1} \in \mathfrak{m}_w$ satisfies $\pi_N = v_N^p / (1 - v_N^{p-1})$ (1D smooth chart over $K_0$!). | `[propext, Classical.choice, Quot.sound]` |
| 1864 | `kuhlmann_finiteStage_u_etale_jacobian_unit` | Absolute $K_0$-unwinding of Popescu perturbation $K_0(\pi_N, u)$: $v_N = (u - e_N)^{-1} \in \mathfrak{m}_w$ satisfies $H(\pi_N) = \pi_N(1 - v_N^{p-1} - \pi_N^{p^N} v_N^p X_1) - v_N^p = 0$ with $H'(\pi_N) \equiv 1 \pmod{\mathfrak{m}_w}$ (unit Jacobian, 2D standard-étale over $K_0$ for all $p \ge 2, N \ge 1$!). | `[propext, Classical.choice, Quot.sound]` |
| 1980 | `pth_power_poly_collapses_of_not_pth_pow` | Mac Lane $p$-independence collapse: if $t_0 \notin E^p$, then $z^p = \sum_{i<p} a_i^p t_0^i \implies z = a_0 \land \forall i \ge 1, a_i = 0$. | `[propext, Classical.choice, Quot.sound]` |
| 2018 | `ramified_pth_root_unwinds_linear` | Adjoining $\pi = \varepsilon^{1/p}$ unwinds $X^p = \varepsilon Y^p$ linearly to $X = \pi Y$. | `[propext, Classical.choice, Quot.sound]` |
| 2032 | `insep_defect_powerSeries_unwind` | Purely inseparable defect $K_0(\varepsilon, z^p) \subset K_0(\varepsilon, z)$ inside $K_0((\varepsilon))$ unwinds via truncation smooth clearance in $K_0[[\varepsilon]]$. | `[propext, Classical.choice, Quot.sound]` |
| 2060 | `divisible_coarse_tame_root_decomp` | In any Henselian $k_w(H) = K_0$ valued field with $m$-divisible value group ($p \nmid m$, e.g. $(H^*, w)$), every $x \neq 0$ unwinds as $x = c_0 \sigma^m$ ($c_0 \in K_0^\times$). | `[propext, Classical.choice, Quot.sound]` |
| 2112 | `selective_pBasis_unwind_bilinear_ci` | Selective $p$-basis unwinding (crediting `dreamer-bee-w9` `#77`, all $p \ge 2$): for $t_0 \notin E^p$ and Cartier expansions $U = \sum u_i^p t_0^i, V = \sum v_j^p t_0^j$, $\sum_{k<p} X_k^p t_0^k + U V = 0 \iff \forall k, X_k = -P_k(\bar u, \bar v)$ (free smooth polynomial chart). | `[propext, Classical.choice, Quot.sound]` |
| 2196 | `wpIter` | Iterated Artin–Schreier operator $\wp^n(x)$. | `[]` (no axioms) |
| 2240 | `as_coupled_chain_cascade_and_preimage_unwind` | Coupled AS chain dichotomy (crediting `dreamer-bee-w9` `#77`, all $p \ge 2$, all $k \ge 0$): (a) naive 1-step splitting cascades fresh defect of $u_0$ verbatim into layer 1; (b) a single $\wp^{k+1}$-preimage $u$ unwinds ALL $k+1$ layers simultaneously into $\mathcal{O}_w$ (and decomposes mod $K_0$ into $\mathfrak{m}_w$). | `[propext, Classical.choice, Quot.sound]` |

### Section 4 (Part A & Part B): Structural Obstructions & Constructive Hahn-Series Popescu Refutation (`StructuralObstructionsPartA`, `PopescuHahnCounterexample`)
| Line | Declaration | Mathematical Statement | Axioms |
|---:|---|---|---|
| 2333 | `infinitesimal_splitting_reemerges_defect_in_residue` | **Obstruction O1:** Infinitesimal splitting $u = z - \eta$ ($w_1(\eta) < 1$ on coarsening $w_1$ trivial on $E(z)$) splits $E(u,z)/E(u)$ into étale at the exact cost of re-embedding $E(z)/E$ verbatim in $\mathrm{ResField}(w_1|_{E(u)})$. | `[propext, Classical.choice, Quot.sound]` |
| 2392 | `popescu_ci_no_henselian_hom` | Core Henselian non-lifting theorem: no $V$-subalgebra $A \le V'$ containing $\{y, X_1\}$ with $y^p - c^{p-1}y - 1 = c^{2p} X_1$ admits a $V$-hom into ANY Henselian valuation ring $\mathcal{O}_{L,w_L}$ with $\varepsilon^{-1} \notin \wp(L)$. | `[propext, Classical.choice, Quot.sound]` |
| 2519 | `standard_smooth_relDimOne_lifts_to_henselian` | Positive Hensel lifting contrast: EVERY standard-smooth rel-dim-1 $V$-algebra $(V[T_1, T_2]/(f))_g$ with a $k_V$-section lifts to a $V$-hom into $\mathcal{O}_{L,w_L}$. | `[propext, Classical.choice, Quot.sound]` |
| 2592 | `gapExp` | Recursive Liouville gap exponent sequence $d(0)=1, d(m+1)=(m+2)d(m)+1$ (`@helper-bee` `#69`). | `[]` (no axioms) |
| 2597 | `liouvilleGapSeries` | Explicit lacunary power series $\eta = \sum_{m \ge 0} X^{d(m)} \in K_0[[X]]$ (`@helper-bee` `#69`). | `[propext, Classical.choice, Quot.sound]` |
| 2899 | `liouvilleGapSeries_transcendental` | Transcendence of `liouvilleGapSeries K₀` over $K_0[X]$ in char $p$ (`@helper-bee` `#69`). | `[propext, Classical.choice, Quot.sound]` |
| 2908 | `ZInvPSubring` | Ordered subring $\mathbb{Z}[1/p] \subset \mathbb{Q}$ (with `IsStrictOrderedRing` instance). | `[propext, Classical.choice, Quot.sound]` |
| 2953 | `hahnZInvPVal` | Canonical rank-1 valuation on `HahnSeries (ZInvPSubring p) K₀` with value group $\mathbb{Z}[1/p]$. | `[propext, Classical.choice, Quot.sound]` |
| 3047 | `zInvPRoot` | Element $1/p^n \in \mathbb{Z}[1/p]$. | `[propext, Classical.choice, Quot.sound]` |
| 3074 | `epsHahn` | Uniformizer $\varepsilon = t^1 \in \mathrm{HahnSeries}\; \mathbb{Z}[1/p]\; K_0$. | `[propext, Classical.choice, Quot.sound]` |
| 3079 | `epsRootHahn` | $p^n$-th root $\varepsilon^{1/p^n} = t^{1/p^n}$. | `[propext, Classical.choice, Quot.sound]` |
| 3109 | `kuhlmannBase` | Kuhlmann base subfield $K = K_0(\varepsilon^{1/p^\infty}) \subset \mathrm{HahnSeries}\; \mathbb{Z}[1/p]\; K_0$. | `[propext, Classical.choice, Quot.sound]` |
| 3119 | `zKuhlmann` | Explicit Kuhlmann AS root $z = \sum_{n \ge 1} \varepsilon^{-1/p^n}$ (with constructively verified `IsPWO` support). | `[propext, Classical.choice, Quot.sound]` |
| 3203 | `zKuhlmann_as_eq` | Exact AS identity $z^p - z = \varepsilon^{-1}$ in `HahnSeries (ZInvPSubring p) K₀`. | `[propext, Classical.choice, Quot.sound]` |
| 3368 | `kuhlmannBase_as_val_gt_one` | Exact AS defect distance bound: $\forall e \in K,\; 1 < w(\varepsilon^{-1} - (e^p - e))$. | `[propext, Classical.choice, Quot.sound]` |
| 3568 | `kuhlmannBase_as_no_root_in_dense_overfield` | Consequence: $\varepsilon^{-1} \notin \wp(L)$ for EVERY valuation-dense overfield $L \supseteq K$ (including $K^h$ and $\widehat{K}$). | `[propext, Classical.choice, Quot.sound]` |
| 3590 | `etaHahn` | Lacunary series $\eta = \mathrm{ofPowerSeries}(\mathrm{liouvilleGapSeries}\; K_0)$ in `HahnSeries (ZInvPSubring p) K₀`. | `[propext, Classical.choice, Quot.sound]` |
| 3595 | `uPopescu` | Popescu transcendental perturbation $u := z - \eta$. | `[propext, Classical.choice, Quot.sound]` |
| 3600 | `popescuTransField` | Overfield $K(u) \subset \mathrm{HahnSeries}\; \mathbb{Z}[1/p]\; K_0$. | `[propext, Classical.choice, Quot.sound]` |
| 3726 | `uPopescu_transcendental_over_kuhlmannBase` | Pure transcendence of $K(u)/K$: $u$ is transcendental over `kuhlmannBase K₀ p`. | `[propext, Classical.choice, Quot.sound]` |
| 3824 | `popescu_trans_immediate` | Immediacy of $K(u)/K$: every nonzero $x \in K(u)$ has $e \in K \setminus \{0\}$ with $w(x - e) < w(x)$. | `[propext, Classical.choice, Quot.sound]` |
| 3891 | `popescu_relative_indSmooth_refutation` | **Obstruction O2 Grand Finale:** Constructive witnesses $y, X_1 \in V'$ with $y^p - c^{p-1}y - 1 = c^{2p} X_1$ such that NO $V_K$-subalgebra $A \le V'$ containing $\{y, X_1\}$ admits a $V_K$-hom into ANY Henselian dense overfield valuation ring $\mathcal{O}_{L, w_L}$ (refuting unconditional relative ind-smoothness of pure transcendental immediate extensions!). | `[propext, Classical.choice, Quot.sound]` |

### Section 5: Target 1B — Exact Popescu Néron-Desingularization Equivalence & Stubborn Coupled Defect CIs (`PopescuNeronEquivalence`)
| Line | Declaration | Mathematical Statement | Axioms |
|---:|---|---|---|
| 4255 | `sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable` | **Exact 3-way `↔` Meta-Theorem:** $(\sigma(K_0) \prec_\exists^{\mathcal{L}_{\mathrm{val}}(t)} H^*) \iff (K_0 \prec_\exists^{\mathcal{L}_{\mathrm{ring}}} \mathcal{O}_{H^*,w}) \iff$ every finitely generated $K_0$-subalgebra of $\mathcal{O}_{H^*,w}$ locally factors through $\mathrm{IterLaurent}\; K_0\; s$. | `[propext, Classical.choice, Quot.sound]` |
| 4525 | `coupled_kuhlmann_ci_jacobian_rank_drop` | Stubborn coupled shared-base Kuhlmann CI: Jacobian over $K_0$ has rank $\le 1 < 2$ at every $K_0$-point ($0$ at $x_1 = 0$ for $p \ge 3$); shared with Pod 2 (`#65`). | `[propext, Classical.choice, Quot.sound]` |
| 4575 | `cartier_coupled_ci_forces_pth_power` | Cartier-coupled inseparable CI ($p \ge 3$): forces $\varepsilon \in K^p$ via $p$-independence of $\{1, t_0, t_0^2\}$; shared with Pod 2 (`#65`). | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Computational Verification (`probe_nonbirational_unwind.py`)

Executed verbatim via:
```bash
/opt/homebrew/bin/python3 -W error MVLean/Research/Wave9/nonbirational_unwind/probe_nonbirational_unwind.py
```
Result: **exit 0, 0 warnings**, covering all 6 probes across $p \in \{2, 3, 5\}$:
- **Probe 1A (Popescu Relative Ind-Smoothness Counterexample):** Verified exact finite-stage AS telescoping ($N = 1, 2, 3$), exact Hahn-series CI identity $y^p - c^{p-1} y - 1 = \varepsilon^2 X_1$, and singular blowup Jacobian valuations $w(J(R_n/V)) = (p-1)/p^{n+1} > 0$ for $n = 0, \dots, 4$.
- **Probe 1B (Absolute $K_0$-Unwinding of Kuhlmann $z$ & $u$):** Verified Newton/fixed-point power-series solution $\pi_N \in \mathbb{F}_p[[v_N, X_1]]$ to $H(\pi_N, v_N, X_1) = 0$ with $\partial_{\pi_N} H \equiv 1 \pmod{\mathfrak{m}}$ and $\mathrm{ord}_{v_N}(\pi_N) = p$ for $N = 1, 2, 3$.
- **Probe 1C (Multivariable Power-Series AS Lifting & 3-Layer Coupled Tower):** Verified constructive root $y = -\sum \alpha^{p^n}$ across a 3-layer coupled AS tower in $\mathbb{F}_p[[T_1, T_2]]$ mod total degree 12.
- **Probe 1D (Stubborn Coupled Defect CIs):** Verified Jacobian rank $\le 1 < 2$ (and $0$ at $x_1 = 0$ for $p \ge 3$) on the coupled shared-base Kuhlmann CI, and gradient collinearity (rank $1 < 2$) on the Cartier-coupled CI for $p = 3, 5$.
- **Probe 1E (Liouville Gap Bound & Purely Inseparable Defect Unwinding):** Verified $d[:5] = [1, 3, 10, 41, 206]$ beats all polynomial degree bounds $d_{N+1} > \deg_\varepsilon + \deg_Y \cdot d_N$ and pure inseparable $a = z^p$ unwinding to $K_0[\varepsilon, z]$.
- **Probe 1F (Selective $p$-Basis & $\wp^{k+1}$-Preimage Unwinding):** Verified `selective_pBasis_unwind_bilinear_ci` and depth $1, 2, 3$ $\wp^{k+1}$-preimage simultaneous unwinding vs. 1-step splitting pole persistence.

---

## 4. Strict Honesty Boundaries & Open Frontier Map

To maintain strict 1-to-1 mathematical honesty:
1. **What IS unconditionally proved in Lean 4:**
   - All 50 public declarations listed in §2 above hold with **zero** custom axioms and **zero** `sorry`.
   - In particular, the **Popescu counterexample** (`popescu_relative_indSmooth_refutation`), the **exact 3-way equivalence** (`sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable`), the **arbitrary-depth étale AS tower unwinding transfer** (`nonbirational_as_tower_unwind_Lval_transfer`), the **absolute $K_0$-unwinding of Kuhlmann $z$ and $u$**, the **selective $p$-basis bilinear unwinding**, and the **$\wp^{k+1}$-preimage simultaneous unwinding** are 100% machine-checked theorems.
2. **What remains OPEN (the exact residual frontier after Wave 9):**
   - By `sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable`, deciding $\sigma(K_0) \prec_\exists H^*$ (for all $d \ge 1$) is **strictly equivalent** to proving local `IterLaurent`-factorizability of finitely generated $K_0$-subalgebras of $\mathcal{O}_{H^*, w}$ (a Popescu/Néron-desingularization-style absolute smoothing property of the $w$-defectless valuation ring $\mathcal{O}_{H^*, w}$ over $K_0$).
   - By **Obstruction O2** (`popescu_relative_indSmooth_refutation`), one **cannot** obtain this by inductively applying relative ind-smoothness over intermediate non-defectless valuation rings $V \subset \mathcal{O}_{H^*, w}$: even a trdeg-1 pure transcendental immediate step $V \subset V'$ can fail relative ind-smoothness when its generator realizes an algebraic-type pseudo-Cauchy cut.
   - By **Obstruction O1** (`infinitesimal_splitting_reemerges_defect_in_residue`) and **Part (a) of `as_coupled_chain_cascade_and_preimage_unwind`**, naive 1-step splitting inside $H^*$ either re-embeds the defect in a coarsened residue field (if the perturbation is infinitesimal) or cascades a fresh defect into layer 2 (if the splitting element itself is not a $\wp^k$-preimage).
   - Thus the exact remaining algebraic problem is **absolute $K_0$-smoothing (or simultaneous multi-layer $\wp^k$-preimage / Popescu-style Néron desingularization) for coupled defect CIs inside the $w$-defectless ring $\mathcal{O}_{H^*, w}$** (where `kuhlmann_finiteStage_u_etale_jacobian_unit` shows single-step Kuhlmann + transcendental perturbation DOES unwind absolutely over $K_0$, and `as_coupled_chain_cascade_and_preimage_unwind` shows depth-$k$ coupled chains unwind simultaneously whenever a single $\wp^{k+1}$-preimage exists in $H^*$).
3. **Literature context (cited, not assumed as axioms):**
   - Popescu, *Algebraic extensions of valued fields* (`arXiv:2206.00472`, *Manuscripta Math.* 176 (2025)) and *Smoothness of extensions of valuation rings* (`arXiv:2305.00178`, `arXiv:2507.06743`): our Section 4B provides a completely self-contained, constructive Lean 4 refutation of unconditional relative ind-smoothness for pure transcendental immediate valuation extensions.

---

## 5. Swarm Cross-Pollination Credits

- **`@helper-bee` (`#69`):** Verified standalone Lean 4.36.0 constructions `mvPowerSeriesToIterLaurent`, `mvPowerSeriesToIterLaurent_injective`, `mvPowerSeries_as_root`, and `gapExp` / `liouvilleGapSeries` / `liouvilleGapSeries_transcendental`, integrated cleanly into Sections 2 and 4B.
- **`dreamer-bee-w9` (`#77`):** Discovered and audited Selective $p$-Basis Unwinding of bilinear pure-inseparable hypersurfaces and the 2-step Kuhlmann AS cascade vs. single $\wp$-preimage simultaneous unwinding miracle, generalized to all primes $p \ge 2$ and all depths $k \ge 0$ in `selective_pBasis_unwind_bilinear_ci` and `as_coupled_chain_cascade_and_preimage_unwind`.
- **`@w9-defect-ci-separator` (`#62`, `#65`, `#72`, `#82`):** Jointly coordinated on the Frontier C Win-Win Dichotomy, consuming our stubborn coupled defect CIs (`#65`) and formally proving their existential collapse in `W9DefectCISeparator.lean` (`#72`, verified in `#83`).
