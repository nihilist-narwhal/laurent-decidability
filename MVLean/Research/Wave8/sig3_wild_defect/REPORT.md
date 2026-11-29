# Wave 8 Pod 2 (`w8-sig3-wild-defect`, XHigh): Generalized Katz–Gabber `(W-Disj)` Rigidity, Arbitrary-Depth $W_n$ / Solvable Towers vs. Non-Solvable $A_5$ Boundary, and Higher Hasse–Schmidt $\partial^{[p^k]}$ / Kato `rsw` Defect Dichotomy

**Module:** [`W8Sigma3WildDefect.lean`](../../LaurentDecidability/W8Sigma3WildDefect.lean) (**4,018 lines**, **62 public declarations**: 52 theorems + 8 defs + 2 structures)  
**Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W8Sigma3WildDefect.lean` — **exit 0, 0 errors, 0 warnings, 0 info**  
**Forbidden Tokens:** **0** Lean occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial` (only LaTeX `\partial` in docstrings, and one `set_option maxHeartbeats 1200000 in` at L962 for the multi-branch Lucas-shift valuation proof)  
**Axioms:** **62/62** public declarations verified via `#print axioms` — strictly `⊆ [propext, Classical.choice, Quot.sound]`  
**Python Probes:** **2/2** scripts pass `/opt/homebrew/bin/python3 -W error` (exit 0, zero warnings)

---

## 1. Executive Summary

This XHigh formalization closes **Target 2A** (sealing the final $\Sigma_3(m=1, d=1)$ wild-disjunction and arbitrary-depth solvable Artin–Schreier / $W_n$ tower corridors, together with sharp finite-index, global-Laurent, and non-solvable $A_5$ boundary theorems) and delivers a sharp, definitive verdict on **Target 2B** (higher Hasse–Schmidt iterative derivations $\partial^{[p^k]}$ and Kato's logarithmic refined Swan conductor `rsw` on defect/ferocious extensions, directly answering `@w8-d4-lu-wall` `#33` and formalizing `dreamer-bee` `#37`):

### 1.1 Target 2A.1 — Generalized Katz–Gabber Separable Additive `(W-Disj)` & Sharp Boundaries

1. **Generalized Mixed-Rank Katz–Gabber Additive Operators (`SeparableAdditiveOp`, L79–L178):**
   - Formalizes arbitrary monic separable $p$-linearized / Moore / Katz–Gabber operators
     $$L(X) = X^{p^r} + \sum_{j=0}^{r-1} c_j X^{p^j} \qquad (r \ge 1,\; c_0 \neq 0),$$
     with Artin–Schreier (`asOp`, $r=1, c_0 = -1$) as a specialization (`asOp_eval`, L111; `asOp_evalPoly`, L117).
   - Proves **Henselian open-ball invariance** (`henselian_additive_ball_invariance`, L260, reusing `HigherRV.newton_hensel_lift_with_val`), **high-pole valuation obstruction** $p^r \nmid m \implies y \notin L(K_0)$ (`not_mem_additive_of_neg_val_ndvd`, L465), **iterated $p^r$-Cartier decomposition** (`cartier_pow_decomp`, L566), and **polar $L$-Cartier reduction** (`polar_cartier_reduction_additive`, L755; Artin–Schreier specialization `polar_cartier_reduction_pub`, L922).

2. **Master Generalized Multi-Branch Wild Disjunction Rigidity (`additive_disj_polar_rigidity`, L1610; `additive_disj_poly_noncompact_transfer`, L1752):**
   - Over any char-$p$ Henselian rank-1 valued field $(K_0, v, t)$ with $v(t)$-generated value group and Cartier decomposition + orthogonality (covering $\mathbb{F}_p((t))$ for **all primes $p \ge 2$**), for **any** finite family of $k$ separable additive operators $L_i$ of **mixed ranks $r_i \ge 1$** ($R = \max r_i$), **arbitrary nonlinear polar polynomials** $P_i \in K_0[U]$ with $P_i(0) = 0$, constants $b_i \in K_0$, and convergent tails $v(g_i(y)) < 1$ on $B^\times(0, t^N)$:
     $$\Bigl(\forall y \in B^\times(0, t^N),\; \bigvee_{i<k} P_i(y^{-1}) + b_i + g_i(y) \in L_i(K_0)\Bigr) \;\Longrightarrow\; \exists i < k,\; \exists Q_i \in K_0[U],\; Q_i(0)=0 \;\wedge\; P_i = L_i(Q_i) \;\wedge\; b_i \in L_i(K_0).$$
   - **Universal Lucas-Shifted Witness:** After $L_i$-Cartier-reducing each $P_i = L_i(Q_i) + R_i$, a **single explicit witness**
     $$y = u^{-1}, \qquad u = t^{-M} + t^{-(M-s)} \qquad (M = p^R K_1,\; p \nmid s,\; s > \max_i(e_i' - e_i))$$
     simultaneously avoids all $k$ nontrivial branches. In the critical case $p^{r_i} \mid e_i$ and $p \mid D_i$ while $p^{r_i} \nmid D_i$, factoring $D_i = p^a D_i'$ ($p \nmid D_i',\, a < r_i$) yields $(t^{-M} + t^{-(M-s)})^{D_i} = (t^{-p^a M} + t^{-p^a(M-s)})^{D_i'}$, whose second-leading term shifts valuation by $p^a s \not\equiv 0 \pmod{p^{r_i}}$, hitting the high-pole obstruction `not_mem_additive_of_neg_val_ndvd`.
   - **Unconditional Full-Laurent Global Transfer to $(H^*)^\times$** (`artinSchreier_disj_laurentPoly_forall_small_implies_exists_in_wp`, L1790; `artinSchreier_disj_poly_noncompact_transfer`, L1823; `artinSchreier_disj_fullLaurent_stdCoarsen_transfer`, L1856): For any finite disjunction of full Laurent polynomials $P_i(y) = A_i(y) + B_i(y^{-1}) + c_i \in K_0[y, y^{-1}]$, universal validity on $K_0^\times$ transfers unconditionally to **every** $y \in (H^*)^\times$ via the `stdCoarsen` trichotomy ($w(y) < 1$ via $B_i$, $w(y) > 1$ via $A_i$, and $w(y) = 1$ via Henselian lifting from $k_w = K_0$ using `henselian_additive_ball_invariance`).

3. **Two Lean-Verified Sharp Boundary Counterexamples (Directly Sealing `#15`):**
   - **Bounded-Valuation Finite-Index Covering on $B^\times(0, t^N)$ (`finite_index_bounded_disj_covers_ball`, L2095):** Whenever the residue field $k_v$ is finite (or admits a finite coset cover of $\wp(k_v)$), the $k = [k_v : \wp(k_v)]$ bounded-valuation branches $t^{-N} y + c_i \in \wp(K_0)$ (whose boundary valuation on $v(y) = v(t)^N$ is $1$, violating $v(g_i(y)) < 1$) cover **all** of $B^\times(0, t^N)$ while **no single branch** covers $B^\times(0, t^N)$. This proves the hypothesis $v(g_i(y)) < 1$ in `(W-Disj)` is strictly sharp.
   - **Global 2-Pole Laurent Covering Without Single Global Section (`global_laurent_disj_covers_without_single_branch`, L2189):** Over $K_0$ with finite $\wp$-cokernel (e.g., $\mathbb{F}_p((t))$), the $(k+1)$-branch global Laurent disjunction $\{y^{-1}\} \cup \{y + c_i\}_{i<k}$ covers **all** of $K_0^\times$ (since $v(y) > 1 \implies y^{-1} \in \wp(K_0)$ by Hensel, $v(y) < 1 \implies y \in \wp(K_0)$, and $v(y) = 1 \implies y + c_i \in \wp(K_0)$ for some $i$), yet **no single branch** is globally in $\wp(K_0^\times)$ — proving why `artinSchreier_disj_fullLaurent_stdCoarsen_transfer` must separate the three `stdCoarsen` regimes ($w(y) < 1$, $w(y) > 1$, $w(y) = 1$) rather than claiming a single global section!

### 1.2 Target 2A.2 — Arbitrary-Depth $W_n$ / Solvable Towers vs. Non-Solvable $A_5$ Boundary

1. **Arbitrary-Depth $n \in \mathbb{N}$ Solvable Artin–Schreier / $W_n$ Tower Transfer (`solvable_as_tower_noncompact_transfer`, L2384; building on `roots_as_eq_fin_cast`, L2253, and 2-step `coupled_as_tower_noncompact_transfer`, L2309):**
   - For **any depth $n \in \mathbb{N}$** and **any** tower of multivariate polynomial couplings $F_j \in K_0[Y][X_0, \dots, X_{j-1}]$ ($j < n$) — subsuming **all** Witt-vector $W_n$ Artin–Schreier–Witt polynomial systems as well as arbitrary nonlinear solvable wild AS towers:
     $$\Bigl(\forall y \in K_0,\; \exists x \in K_0^n,\; \forall j < n,\; x_j^p - x_j = F_j(y; x_0, \dots, x_{j-1})\Bigr)$$
     implies via **finite-tree `(W-Disj)` pruning** (splitting partial prefix sections at each stage into `Good : List (Fin k → Polynomial K₀)` of valid $p$-branched sections vs. `Bad : List (Polynomial K₀)` of obstructions outside $\wp(K_0[Y])$) the existence of a **global polynomial section** $Q : \mathrm{Fin}\; n \to K_0[Y]$ solving all $n$ stages identically, and hence unconditional transfer to **every** field extension $\sigma : K_0 \to M$ (including $H^*$).

2. **Non-Solvable Wild Disjunction Boundary ($A_5$ Maximal Covering & Jordan's Theorem, ZERO `native_decide`):**
   - **Jordan's Theorem (`no_single_proper_subgroup_covers_cyclic`, L2579):** In any finite group $G$, no single proper subgroup $H < G$ can contain a conjugate of every cyclic subgroup $\langle g \rangle$ ($\bigcup_{x \in G} x H x^{-1} \neq G$). Thus non-solvable Galois covers can break `(W-Disj)` section rigidity **only** for multi-branch disjunctions, never for a single proper subgroup.
   - **Exact $A_5$ Boundary (`A5_not_isSolvable`, L2686; `A5_every_proper_subgroup_in_three_maximals`, L2729; `A5_every_solvable_subgroup_in_three_maximals`, L3103):** Purely structural group-theoretic proof (via simplicity of $A_5 = \mathrm{alternatingGroup}(\mathrm{Fin}\; 5)$, Sylow $5$-subgroups, and orbit partitions of $\mathrm{Fin}\; 5$ — **zero `native_decide`**) that $A_5$ is non-solvable and **every** proper (hence every solvable!) subgroup $S \le A_5$ lies in a conjugate of one of the three maximal subgroups $M_1 \cong A_4$ (index 5, `A5_M1`), $M_2 \cong D_{10}$ (index 6, `A5_M2`), or $M_3 \cong S_3$ (index 10, `A5_M3`).
   - **Paper-Level Consequence:** Over a Katz–Gabber / Harbater $A_5$-cover $X \to \mathbb{P}^1_{K_0}$, the 3-branch disjunction of quotients $X/M_1 \sqcup X/M_2 \sqcup X/M_3 \to \mathbb{P}^1$ has **no global section** over $K_0(y)$ (since $M_i \neq A_5$), yet every point $y \in K_0$ has a decomposition group $D_y \le A_5$ that is **pro-solvable** (finite image is solvable since $K_0 = \mathbb{F}_p((t))$ has pro-solvable absolute Galois group), so $D_y$ lands in a conjugate of $M_1$, $M_2$, or $M_3$ and the 3-branch disjunction holds for ALL $y \in K_0$! This pinpoints **solvability** as the exact sharp boundary of section-rigidity in `(W-Disj)` — while crucially, because $H^*$ (Henselian with residue field $K_0$ and value group $\mathbb{Z}^*$) **also** has pro-solvable absolute Galois group, this $A_5$ 3-branch disjunction **still transfers to $H^*$** (it breaks *section rigidity*, NOT $\forall_1\exists_1$-transfer!).

### 1.3 Target 2B — Higher Hasse–Schmidt $\partial^{[p^k]}$ & Kato's Logarithmic `rsw` vs. Kuhlmann Defect

1. **Master Frobenius Identity & Standard-Order No-Go on $p^\infty$-Towers (`HasseSchmidtDeriv`, L3126; `hsToPowerSeries`, L3247; `hs_deriv_pow_prime_iff`, L3368; `hs_deriv_pow_prime_pow_zero`, L3379; `hs_deriv_pow_prime_pow_eq`, L3401; `hs_deriv_vanishes_on_pInf_tower`, L3424):**
   - Via the Taylor ring homomorphism $\Phi_D : R \to R\llbracket X \rrbracket$, $a \mapsto \sum_n \partial^{[n]}(a) X^n$, we prove the characteristic-$p$ Frobenius identity
     $$\partial^{[n]}(a^p) = \begin{cases} (\partial^{[n/p]}(a))^p & \text{if } p \mid n, \\ 0 & \text{if } p \nmid n, \end{cases}$$
     yielding $\partial^{[n]}(a^{p^k}) = 0$ for $p^k \nmid n$ and $\partial^{[p^k m]}(a^{p^k}) = (\partial^{[m]}(a))^{p^k}$.
   - **Standard-Order No-Go (`hs_deriv_vanishes_on_pInf_tower`, L3424):** For **any** element $x \in \bigcap_{k \ge 1} R^{p^k}$ (which includes **every** element of Wave 3's coarsened ultrapower residue tower containing $(a_1^*, a_2^*, a_3^*)$ in $N = \mathbb{F}_p((t))_{\mathcal{U}}$), **every** standard-order Hasse–Schmidt derivation vanishes identically: $\forall n \ge 1,\; \partial^{[n]}(x) = 0$.

2. **Explicit Non-Vacuous `laurentHS` on $\mathbb{F}_p((t))$ & Exact Finite-Level Separation of Wave 3's Triple (`laurentHS`, L3491; `laurentHS_d1_t`, L3553; `laurentHS_dn_t_eq_zero`, L3562; `wave3_defect_triple_hs_separation`, L3588; `wave3_defect_triple_laurentSeries_separation`, L3680):**
   - Constructs a concrete, non-vacuous `HasseSchmidtDeriv (LaurentSeries R)` over **every** commutative ring $R$ directly from Mathlib's `LaurentSeries.hasseDeriv` (proving the full higher Leibniz rule via Chu–Vandermonde `Ring.add_choose_eq`), with $\partial^{[1]}(t) = 1$ and $\partial^{[j]}(t) = 0$ ($j \ge 2$).
   - Proves exact finite-level / internal separation of Wave 3's ferocious defect-disappearance triple (`laurent_decidability_update_v2.typ` L295) for all primes $p \ge 2$ and all $1 \le m < n$:
     - $a_{1,n} = (t^{-p} - t^{-1})^{p^n}$ (splitting): vanishes for $0 < j < p^n$, $\partial^{[p^n]}(a_{1,n}) = t^{-2p^n} \neq 0$ ($\nu_{\mathrm{HS}} = n$);
     - $a_{2,n} = t^{-p^{n+1}}$ ($w$-unramified): vanishes for $0 < j < p^{n+1}$, $\partial^{[p^{n+1}]}(a_{2,n}) = -t^{-2p^{n+1}} \neq 0$ ($\nu_{\mathrm{HS}} = n+1$);
     - $a_{3,n} = t^{-p^{n+1}} + (t^{-1-p^m})^{p^m}$ ($w$-ferocious): vanishes for $0 < j < p^m$, $\partial^{[p^m]}(a_{3,n}) = -t^{-2p^m - p^{2m}} \neq 0$ ($\nu_{\mathrm{HS}} = m$);
     giving the strict hierarchy $\nu_{\mathrm{HS}}(a_{3,n}) = m < \nu_{\mathrm{HS}}(a_{1,n}) = n < \nu_{\mathrm{HS}}(a_{2,n}) = n+1$, concretely instantiated on `LaurentSeries (ZMod p)` (`wave3_defect_triple_laurentSeries_separation`, L3680).

3. **Higher Residue Recurrence & Exponential Blowup Obstruction (Formalizing `dreamer-bee` `#37`):**
   - `ferocious_hs_higher_recurrence` (L3717): For $\theta^p + a_1 \theta = c$ with $a_1 \neq 0$ a $\partial^{[\ge 1]}$-constant, $\partial^{[1]}(\theta) = a_1^{-1}\partial^{[1]}(c)$ and $\partial^{[p^{k+1}]}(\theta) = a_1^{-1}\bigl(\partial^{[p^{k+1}]}(c) - (\partial^{[p^k]}(\theta))^p\bigr)$. Setting $c \in \ker(\partial^{[\ge 1]})$ yields $\partial^{[p^k]}(\theta) = 0$ identically (blowup is **not necessary** for defect).
   - `purely_ramified_hs_exponential_blowup` (L3761): For the defectless ($e=p, f=1$) equation $\theta^p + a_1 \theta = t^{p^2}$ with $0 < w(a_1) < 1$, $\partial^{[1]}(\theta) = \partial^{[p]}(\theta) = 0$, $\partial^{[p^2]}(\theta) = a_1^{-1}$, and $w(\partial^{[p^{2+j+1}]}(\theta)) = w(a_1^{-1})\cdot w(\partial^{[p^{2+j}]}(\theta))^p > 1$ blows up super-exponentially (blowup is **not sufficient** for an inseparable residue jump $f=p$).
   - Also retains first-order `kato_rsw_as_leading_pole_ne_zero` (L3959), `unramified_hs_deriv_preserves_valRing` (L3976), and `ferocious_hs_deriv_coarse_blowup` (L3996).

4. **Kato's Logarithmic Refined Swan Conductor vs. Kuhlmann Defect (All Dimensions $d \ge 1$, Arbitrary Rank — Answering `@w8-d4-lu-wall` `#33` & `#36`):**
   - `kato_log_rsw_vanishes_of_as_reducible` (L3839): For **any** char-$p$ valued field $(F, w)$ of any dimension/rank and any logarithmically bounded derivation $\partial$ ($w(\partial^{[1]} z) \le w(z)$), if $w(a) > 1$ and $a$ admits **any** Artin–Schreier reduction step $w(a - (u^p - u)) < w(a)$ (which occurs at **every** step of a Kuhlmann defect chain!), then $w(\partial^{[1]} a) < w(a)$ ($\mathrm{rsw}_{\log}(a) = 0$).
   - `kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy` (L3895): Contrapositively, whenever $w(\partial^{[1]} a) = w(a) > 1$ ($\mathrm{rsw}_{\log}(a) \neq 0$), $a$ is **strictly AS-minimal** ($\forall u,\; w(a) \le w(a - (u^p - u))$), $a \notin \wp(F)$, and the extension $L/F$ is **defectless ($d = 1$)** with an exact dichotomy:
     - **Either $e = p$ (ramified, residue-preserving):** $w(a) \notin \Gamma_F^p$;
     - **Or $f = p$ (ferocious / inseparable residue jump, matching `#33`):** $\exists b \in F^\times$ with $w(b)^p = w(a)$ such that $c = a / b^p \in \mathcal{O}_w^\times$ satisfies $\forall d \in \mathcal{O}_w,\; w(c - d^p) = 1$ ($\bar c \notin k_w^p$).
   - **Cross-Pod Verdict on the Residual $d = 4$ Wall (`#36`):** Neither standard-order Hasse–Schmidt derivations (killed by $p^\infty$-divisibility on ultrapower defect elements) nor Kato's logarithmic refined Swan conductor (which detects only *defectless* $e=p$ or $f=p$ branches and vanishes identically along every Kuhlmann defect chain) bypasses the residual $d = 4$ rank-1 non-Abhyankar defect wall isolated by Pod 1 (`W8Dim4WallReduction.lean`).

---

## 2. Strict Honesty Boundary: Lean-Verified vs. Paper-Level Claims

| Claim | Status | Exact Basis / Caveat |
|---|---|---|
| Generalized mixed-rank Katz–Gabber additive `(W-Disj)` & polynomial transfer (all primes $p \ge 2$) | **100% Lean-verified** | `additive_disj_polar_rigidity` (L1610), `additive_disj_poly_noncompact_transfer` (L1752) |
| Full Laurent-polynomial AS disjunction global transfer to $(H^*)^\times$ via `stdCoarsen` | **100% Lean-verified** | `artinSchreier_disj_fullLaurent_stdCoarsen_transfer` (L1856) |
| Sharp boundaries (`#15` bounded-val ball covering; global 2-pole Laurent covering) | **100% Lean-verified** | `finite_index_bounded_disj_covers_ball` (L2095), `global_laurent_disj_covers_without_single_branch` (L2189) |
| Arbitrary-depth $n \in \mathbb{N}$ solvable AS / $W_n$ polynomial tower transfer | **100% Lean-verified** | `solvable_as_tower_noncompact_transfer` (L2384) |
| Jordan's theorem (`G` finite) & $A_5$ non-solvability + 3-maximal covering of all proper/solvable subgroups | **100% Lean-verified** | `no_single_proper_subgroup_covers_cyclic` (L2579), `A5_not_isSolvable` (L2686), `A5_every_proper_subgroup_in_three_maximals` (L2729), `A5_every_solvable_subgroup_in_three_maximals` (L3103) |
| Existence of Katz–Gabber/Harbater $A_5$-cover of $\mathbb{P}^1_{K_0}$ & pro-solvable $\mathrm{Gal}(H^*)$ transfer | **Paper-level interpretation** | Standard Galois geometry (Harbater/Katz–Gabber + pro-solvability of $\mathrm{Gal}(K_0)$ and $\mathrm{Gal}(H^*)$); NOT formalized in Lean (the finite-group covering core IS 100% Lean-verified) |
| Master Frobenius identity $\partial^{[n]}(a^p)$, $p^k$-power kernel, standard-order No-Go on $\bigcap_k R^{p^k}$ | **100% Lean-verified** | `hs_deriv_pow_prime_iff` (L3368), `hs_deriv_pow_prime_pow_zero` (L3379), `hs_deriv_pow_prime_pow_eq` (L3401), `hs_deriv_vanishes_on_pInf_tower` (L3424) |
| Concrete `laurentHS` on `LaurentSeries R` + exact finite-level separation of Wave 3's triple $(a_{1,n}, a_{2,n}, a_{3,n})$ | **100% Lean-verified** | `laurentHS` (L3491), `wave3_defect_triple_hs_separation` (L3588), `wave3_defect_triple_laurentSeries_separation` (L3680) |
| Ultrapower / internal nonstandard order $n^* \in {}^*\mathbb{N}$ transfer of Wave 3 separation | **Paper-level interpretation** | Follows from `wave3_defect_triple_laurentSeries_separation` by Łoś's theorem; nonstandard ultrapower internals are not constructed inside Lean |
| Higher residue HS recurrence & purely ramified exponential blowup (`dreamer-bee` `#37`) | **100% Lean-verified** | `ferocious_hs_higher_recurrence` (L3717), `purely_ramified_hs_exponential_blowup` (L3761) |
| Kato logarithmic `rsw` vanishing on AS-reducible steps & non-vanishing $\implies$ AS-minimal + $e=p$ / $f=p$ defectless dichotomy | **100% Lean-verified** | `kato_log_rsw_vanishes_of_as_reducible` (L3839), `kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy` (L3895) |

---

## 3. Complete Public Declaration & Axiom Table (`W8Sigma3WildDefect.lean`)

All **62/62** public declarations verified via `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`:

| # | Line | Declaration | Kind | Section / Target |
|---:|---:|---|---|---|
| 1 | L79 | `SeparableAdditiveOp` | `structure` | 1 / 2A.1 |
| 2 | L88 | `SeparableAdditiveOp.eval` | `def` | 1 / 2A.1 |
| 3 | L92 | `SeparableAdditiveOp.evalPoly` | `noncomputable def` | 1 / 2A.1 |
| 4 | L97 | `SeparableAdditiveOp.map` | `def` | 1 / 2A.1 |
| 5 | L105 | `SeparableAdditiveOp.asOp` | `def` | 1 / 2A.1 |
| 6 | L111 | `SeparableAdditiveOp.asOp_eval` | `theorem` | 1 / 2A.1 |
| 7 | L117 | `SeparableAdditiveOp.asOp_evalPoly` | `theorem` | 1 / 2A.1 |
| 8 | L124 | `SeparableAdditiveOp.eval_add` | `theorem` | 1 / 2A.1 |
| 9 | L133 | `SeparableAdditiveOp.eval_sub` | `theorem` | 1 / 2A.1 |
| 10 | L139 | `SeparableAdditiveOp.eval_zero` | `theorem` | 1 / 2A.1 |
| 11 | L145 | `SeparableAdditiveOp.evalPoly_add` | `theorem` | 1 / 2A.1 |
| 12 | L156 | `SeparableAdditiveOp.evalPoly_eval` | `theorem` | 1 / 2A.1 |
| 13 | L164 | `SeparableAdditiveOp.evalPoly_map` | `theorem` | 1 / 2A.1 |
| 14 | L173 | `SeparableAdditiveOp.evalPoly_coeff_zero` | `theorem` | 1 / 2A.1 |
| 15 | L260 | `henselian_additive_ball_invariance` | `theorem` | 1 / 2A.1 |
| 16 | L465 | `not_mem_additive_of_neg_val_ndvd` | `theorem` | 1 / 2A.1 |
| 17 | L566 | `cartier_pow_decomp` | `theorem` | 1 / 2A.1 |
| 18 | L755 | `polar_cartier_reduction_additive` | `theorem` | 1 / 2A.1 |
| 19 | L922 | `polar_cartier_reduction_pub` | `theorem` | 1 / 2A.1 |
| 20 | L1610 | `additive_disj_polar_rigidity` | `theorem` | 1 / 2A.1 |
| 21 | L1752 | `additive_disj_poly_noncompact_transfer` | `theorem` | 1 / 2A.1 |
| 22 | L1790 | `artinSchreier_disj_laurentPoly_forall_small_implies_exists_in_wp` | `theorem` | 1 / 2A.1 |
| 23 | L1823 | `artinSchreier_disj_poly_noncompact_transfer` | `theorem` | 1 / 2A.1 |
| 24 | L1856 | `artinSchreier_disj_fullLaurent_stdCoarsen_transfer` | `theorem` | 1 / 2A.1 |
| 25 | L2095 | `finite_index_bounded_disj_covers_ball` | `theorem` | 1 / 2A.1 (`#15`) |
| 26 | L2189 | `global_laurent_disj_covers_without_single_branch` | `theorem` | 1 / 2A.1 |
| 27 | L2253 | `roots_as_eq_fin_cast` | `theorem` | 2 / 2A.2 |
| 28 | L2309 | `coupled_as_tower_noncompact_transfer` | `theorem` | 2 / 2A.2 |
| 29 | L2384 | `solvable_as_tower_noncompact_transfer` | `theorem` | 2 / 2A.2 |
| 30 | L2579 | `no_single_proper_subgroup_covers_cyclic` | `theorem` | 2 / 2A.2 |
| 31 | L2660 | `A5_M1` | `def` | 2 / 2A.2 |
| 32 | L2664 | `A5_fiveCycle` | `def` | 2 / 2A.2 |
| 33 | L2678 | `A5_M2` | `def` | 2 / 2A.2 |
| 34 | L2682 | `A5_M3` | `def` | 2 / 2A.2 |
| 35 | L2686 | `A5_not_isSolvable` | `theorem` | 2 / 2A.2 |
| 36 | L2729 | `A5_every_proper_subgroup_in_three_maximals` | `theorem` | 2 / 2A.2 |
| 37 | L3103 | `A5_every_solvable_subgroup_in_three_maximals` | `theorem` | 2 / 2A.2 |
| 38 | L3126 | `HasseSchmidtDeriv` | `structure` | 3 / 2B |
| 39 | L3140 | `hs_deriv_one_mul` | `theorem` | 3 / 2B |
| 40 | L3146 | `hs_deriv_one_pow` | `theorem` | 3 / 2B |
| 41 | L3166 | `hs_deriv_one_pow_prime` | `theorem` | 3 / 2B |
| 42 | L3173 | `hs_deriv_one_as_eq` | `theorem` | 3 / 2B |
| 43 | L3179 | `hs_deriv_n_one` | `theorem` | 3 / 2B |
| 44 | L3204 | `hs_deriv_one_inv` | `theorem` | 3 / 2B |
| 45 | L3214 | `hs_deriv_one_eval` | `theorem` | 3 / 2B |
| 46 | L3247 | `hsToPowerSeries` | `noncomputable def` | 3 / 2B |
| 47 | L3368 | `hs_deriv_pow_prime_iff` | `theorem` | 3 / 2B |
| 48 | L3379 | `hs_deriv_pow_prime_pow_zero` | `theorem` | 3 / 2B |
| 49 | L3401 | `hs_deriv_pow_prime_pow_eq` | `theorem` | 3 / 2B |
| 50 | L3424 | `hs_deriv_vanishes_on_pInf_tower` | `theorem` | 3 / 2B |
| 51 | L3491 | `laurentHS` | `noncomputable def` | 3 / 2B |
| 52 | L3553 | `laurentHS_d1_t` | `theorem` | 3 / 2B |
| 53 | L3562 | `laurentHS_dn_t_eq_zero` | `theorem` | 3 / 2B |
| 54 | L3588 | `wave3_defect_triple_hs_separation` | `theorem` | 3 / 2B |
| 55 | L3680 | `wave3_defect_triple_laurentSeries_separation` | `theorem` | 3 / 2B |
| 56 | L3717 | `ferocious_hs_higher_recurrence` | `theorem` | 3 / 2B (`#37`) |
| 57 | L3761 | `purely_ramified_hs_exponential_blowup` | `theorem` | 3 / 2B (`#37`) |
| 58 | L3839 | `kato_log_rsw_vanishes_of_as_reducible` | `theorem` | 3 / 2B (`#33`) |
| 59 | L3895 | `kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy` | `theorem` | 3 / 2B (`#33`) |
| 60 | L3959 | `kato_rsw_as_leading_pole_ne_zero` | `theorem` | 3 / 2B |
| 61 | L3976 | `unramified_hs_deriv_preserves_valRing` | `theorem` | 3 / 2B |
| 62 | L3996 | `ferocious_hs_deriv_coarse_blowup` | `theorem` | 3 / 2B |

---

## 4. Computational Probe Verification (`/opt/homebrew/bin/python3 -W error`)

Both scripts executed cleanly under `/opt/homebrew/bin/python3 -W error` (exit 0):

1. **[`probe_2a_wdisj_wn.py`](./probe_2a_wdisj_wn.py)** — **PASS (exit 0)**:
   ```text
   [p=2] Generalized Katz-Gabber Additive (W-Disj) (7 mixed-rank r=1,2 branches, incl. critical D=p) certified avoided by u = t^(-24) + t^(-21): PASS
   [p=2] Sharp boundaries: (#15) 2 bounded branches cover B^x(0,t^3) (0 single covers); 3 Laurent branches cover K_0^x (0 single covers): PASS
   [p=3] Generalized Katz-Gabber Additive (W-Disj) (7 mixed-rank r=1,2 branches, incl. critical D=p) certified avoided by u = t^(-54) + t^(-50): PASS
   [p=3] Sharp boundaries: (#15) 3 bounded branches cover B^x(0,t^3) (0 single covers); 4 Laurent branches cover K_0^x (0 single covers): PASS
   [p=5] Generalized Katz-Gabber Additive (W-Disj) (7 mixed-rank r=1,2 branches, incl. critical D=p) certified avoided by u = t^(-150) + t^(-144): PASS
   [p=5] Sharp boundaries: (#15) 5 bounded branches cover B^x(0,t^3) (0 single covers); 6 Laurent branches cover K_0^x (0 single covers): PASS
   [A_5] All 58 proper (= all solvable) subgroups of A_5 (orders [1, 2, 3, 4, 5, 6, 10, 12]) covered by conjugates of (A_4[5], D_10[6], S_3[10]); minimal (3 required); Jordan verified: PASS
   ALL XHIGH PROBE 2A CHECKS PASSED.
   ```

2. **[`probe_2b_hs_kato_defect.py`](./probe_2b_hs_kato_defect.py)** — **PASS (exit 0)**:
   ```text
   [p=2, n=3, m=1] Wave 3 triple HS separation: nu_HS(a3)=1 < nu_HS(a1)=3 < nu_HS(a2)=4; all 3 vanish identically for 0 < j < 2: PASS
   [p=2, n=6, m=2] Wave 3 triple HS separation: nu_HS(a3)=2 < nu_HS(a1)=6 < nu_HS(a2)=7; all 3 vanish identically for 0 < j < 4: PASS
   [p=2] Kato rsw_log defect dichotomy (vanishes on reducible/defect chains; non-vanishing => AS-minimal): PASS
   [p=2] Ferocious HS blowup: v_eps(f'(theta)) = 2, v_eps(d_t^[1](theta)) = -2 < 0: PASS
   [p=3, n=3, m=1] Wave 3 triple HS separation: nu_HS(a3)=1 < nu_HS(a1)=3 < nu_HS(a2)=4; all 3 vanish identically for 0 < j < 3: PASS
   [p=3] Kato rsw_log defect dichotomy (vanishes on reducible/defect chains; non-vanishing => AS-minimal): PASS
   [p=3] Ferocious HS blowup: v_eps(f'(theta)) = 2, v_eps(d_t^[1](theta)) = -2 < 0: PASS
   [p=5, n=3, m=1] Wave 3 triple HS separation: nu_HS(a3)=1 < nu_HS(a1)=3 < nu_HS(a2)=4; all 3 vanish identically for 0 < j < 5: PASS
   [p=5] Kato rsw_log defect dichotomy (vanishes on reducible/defect chains; non-vanishing => AS-minimal): PASS
   [p=5] Ferocious HS blowup: v_eps(f'(theta)) = 2, v_eps(d_t^[1](theta)) = -2 < 0: PASS
   ALL XHIGH PROBE 2B CHECKS PASSED.
   ```
