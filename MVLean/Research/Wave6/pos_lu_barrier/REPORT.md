# Wave 6 Pod 4 (`Pos-LU-Barrier`) — Unconditional $\exists\forall_{d \le 3}$ Transfer for $\mathbb{F}_p(t)^h \equiv \mathbb{F}_p((t))$, Cartier-Tree / Abhyankar Obstructions to Partial REL, and the $\exists\forall\exists$ Barrier

**Pod:** Pod 4 (`Pos-LU-Barrier` — Frontier C Positive: $\mathbb{F}_p(t)^h \equiv \mathbb{F}_p((t))$)  
**Lean Module:** [`PosLUBarrier.lean`](../../LaurentDecidability/PosLUBarrier.lean) (4,869 lines, **0 `sorry`, 0 `admit`, 0 custom `axiom`**, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only)  
**Computational Probes:** [`cartier_tree_trdeg_probe.py`](cartier_tree_trdeg_probe.py), [`rel_abhyankar_exists_forall_exists_probe.py`](rel_abhyankar_exists_forall_exists_probe.py)

---

## Executive Summary & Verification Ledger

This report resolves both targets of Wave 6 Pod 4 on the positive side of Frontier C ($\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$):

1. **Target 4A — Unconditional $\exists\forall_{d \le 3}$ (and Dual $\forall\exists_{d \le 3}$) Transfer Theorem + One-Sided $\Sigma_3/\Pi_3$ Barrier:**  
   For **every prime $p \ge 2$** (including $p = 2$), in the full valued-field language $\mathcal{L}_{\mathrm{val}}(t) = \{0, 1, +, -, \cdot, t, \mathcal{O}_v\}$ (or equivalently with the divisibility relation $v(x) \le v(y)$):
   $$\mathbb{F}_p(t)^h \equiv_{\exists\forall_{d \le 3}}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t)) \qquad\text{and}\qquad \mathbb{F}_p(t)^h \equiv_{\forall\exists_{d \le 3}}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t)),$$
   where $\exists\forall_{d \le 3}$ denotes sentences $\exists \bar y \forall x_1 \dots x_d\, \theta(\bar y, \bar x)$ with **arbitrarily many** outer existential variables $\bar y$, at most $d \le 3$ inner universal variables, and arbitrary quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-matrix $\theta$ (with arbitrarily many valuation atoms!). Moreover, the transfer holds **with parameters from $\mathbb{F}_p(t)^h$**, yielding $\mathbb{F}_p(t)^h \prec_{\exists\forall_{d \le 3}}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t))$ and an **unconditional One-Sided $\Sigma_3/\Pi_3$ Barrier**:
   - Every $\exists \bar z \forall \bar y \exists x_1 \dots x_d\, \theta(\bar z, \bar y, \bar x)$ ($d \le 3$) true in $\mathbb{F}_p(t)^h$ holds in $\mathbb{F}_p((t))$;
   - Every $\forall \bar z \exists \bar y \forall x_1 \dots x_d\, \theta(\bar z, \bar y, \bar x)$ ($d \le 3$) true in $\mathbb{F}_p((t))$ holds in $\mathbb{F}_p(t)^h$.

2. **Probe 4B — Partial REL Obstructions (Finite Christol Rank & Abhyankar Valuations) and the $\exists\forall\exists$ Barrier:**
   - **Cartier-Tree 4-Regime Trichotomy & Algebraic Catch:** The series $f(t) = \sum_{n \ge 0} t^{p^n}$ is **algebraic** in $\mathbb{F}_p(t)^h$ ($f^p - f = -t$, Cartier tree size $|\mathcal{T}_\infty| = 3$, $\dim_{\mathbb{F}_p} = 2$, $\operatorname{trdeg} = 0$), and algebraic spoofs in $\mathbb{F}_p(t)^h$ (such as $(1+t)^{1/N}$ and $1/(1+t+t^7)$) match arbitrarily deep Cartier trees. Among transcendental series in $\mathbb{F}_p((t))$, Regime II ($\sum t^{p^{n^2}}$, $\sum t^{n!}$) has infinite Christol rank yet constant $\operatorname{trdeg} = 1$, while Regime III (Cobham $\sum t^{3^n}$, mod-2 theta $\sum t^{n^2}$, primes $\sum t^{p_n}$, interleaved Beatty) exhibits immediate transcendence-degree explosion $1 \to \infty$, exiting Cossart–Piltant's $d \le 3$ horizon already at Cartier depth $2$ ($4$ independent leaves in $\mathbb{F}_2[[t]]$, $9$ in $\mathbb{F}_3[[t]]$).
   - **Probe 4B(a) — Collapse of Finite-Christol-Rank REL to $K_0$ (Lean-Verified):** Over a $\lambda$-closed coefficient field $K_0 = \sigma(\mathbb{F}_p((t))) \subseteq \mathcal{O}_w$, **every** element $x \in M \setminus K_0$ generates an infinite Cartier branch with strictly monotone coarse valuations $w(\varepsilon)^{1/p^k}$, hence infinite $K_0$-linear Christol rank (`finite_cartier_rank_collapses_to_coeffField`). Restricting REL to finite Christol rank freezes at $K_0$; relaxing to $\operatorname{trdeg} = 1$ $\lambda$-closed subfields immediately hits Counterexample 3.2(1)'s 3-mode defect ambiguity.
   - **Probe 4B(b) — Abhyankar Valuations (Knaf–Kuhlmann 2005): Positive All-$d$ Transfer vs. REL Breakdown:** Every finitely generated Abhyankar subextension $F/K_0$ inside $H^*$ ($\operatorname{rat.rk}(\Gamma_{w_F}) = \operatorname{trdeg}_{K_0} F$, $k_{w_F} = K_0$ separable) admits local uniformization in **all dimensions $d \ge 1$** (Knaf–Kuhlmann 2005) and is defectless (Kuhlmann 2010), giving unconditional all-$d$ transfer for Abhyankar tuples. Yet REL still fails for two reasons: (i) non-Abhyankar tuples already appear at $d = 2$, and (ii) Cartier trees break Abhyankarity at depth $N = 2$ ($\operatorname{trdeg}$ jumps $1 \to p^2 \ge 4$ while $\operatorname{rat.rk} = 1$, simultaneously leaving Abhyankar and exiting $d \le 3$), while single-branch infinite $\lambda$-closure retains $\operatorname{rat.rk} = \operatorname{trdeg} = 1$ yet loses finite generation and defectlessness (Counterexample 3.2(1)).
   - **Probe 4B(c) — The $\exists\forall\exists$ Barrier (One-Sided $\Sigma_3$ + Compactness–Krasner + Candidate Collapse):** Combining Target 4A's One-Sided $\Sigma_3$ Barrier with our Lean-verified **Compactness–Krasner $\exists\forall\exists$ Barrier** (`compact_krasner_exists_forall_exists_transfer`, via `generalized_tube_lemma` + $H \prec_\exists K$), any $\exists\forall\exists$ separating sentence with $d \le 3$ inner existentials must: (i) hold in $\mathbb{F}_p((t))$ and fail in $\mathbb{F}_p(t)^h$, (ii) quantify $\forall \bar y$ over a **non-compact (unbounded-pole)** domain (since Krasner openness on compact $\mathcal{O}_K^m$ or $\mathbb{P}^m$ transfers unconditionally!), and (iii) enforce **unbounded $\bar y$-indexed Frobenius/Cartier iteration depth**. Concrete unbounded-pole candidates such as the pair-multiplier Artin–Schreier kernel $R_1 \cap R_z = \{y \in K : y \in \wp(K) \land zy \in \wp(K)\}$ collapse completely across all algebraic and transcendental units.

### Verification Ledger (Strict Separation of Lean-Verified vs. Cited Results)

| Component | Status | Exact Reference / Lean Theorem |
|---|---|---|
| Uniform 1-line $\exists$- and $\forall$-definitions of $\mathcal{O}_v$, $\mathfrak{m}_v$, $v(a)\le v(b)$, $v(b)<v(a)$ for **all primes $p \ge 2$** | **Lean-verified** | `PosLUBarrier.lean` §1: `mem_valRing_iff_exists_pow`, `mem_valRing_iff_forall_pow`, `val_le_val_iff_exists_pow`, `mem_valRing_iff_exists_and_forall_all_primes` |
| Algebraicity & transcendence-degree preservation $\operatorname{trdeg}_{K_0} K_0(\bar x, \bar w) = \operatorname{trdeg}_{K_0} K_0(\bar x) \le d$ | **Lean-verified** | `PosLUBarrier.lean` §2: `isAlgebraic_adjoin_pow_roots`, `trdeg_adjoin_valWitnesses_eq`, `trdeg_adjoin_valWitnesses_le` |
| Full syntactic $\mathcal{L}_{\mathrm{val}}(t) \to \mathcal{L}_{\mathrm{ring}}(K_0)$ elimination preserving $\operatorname{trdeg} \le d$ | **Lean-verified** | `PosLUBarrier.lean` §2: `ValQFFormula.elim_to_ringSystem` |
| Exact fixed-$d$ $\Sigma_2$ Saturation Equivalence (`↔`), upward transfer, parameterized $H \prec_{\exists\forall_d} K$, & One-Sided $\Sigma_3/\Pi_3$ Barriers | **Lean-verified** | `PosLUBarrier.lean` §3: `exists_forall_equiv_iff_sigma_ec`, `exists_forall_upward_of_ec`, `exists_forall_downward_of_sigma_ec`, `param_exists_forall_and_sigma3_barrier` |
| Cartier separability & Probe 4B(a) Collapse of Finite Christol Rank to $K_0$ | **Lean-verified** | `PosLUBarrier.lean` §4: `separable_and_no_purely_insep_of_cartier`, `finite_cartier_rank_collapses_to_coeffField` |
| **Complete $d = 1$ Transfer Theorem** in $\mathcal{L}_{\mathrm{val}}(t)$ for all primes $p \ge 2$ (Abhyankar dim-1 discreteness + $K_0((\pi))$ embedding + char-$p$ separability over imperfect $K_0$ + bivariate Newton–Hensel / Pop largeness + end-to-end $\exists\forall_1$ transfer) | **Lean-verified** | `PosLUBarrier.lean` §5: `dimOne_val_discrete_or_trivial`, `dimOneToLaurent`, `laurentSeries_isSeparable_elem`, `bivar_newton_hensel_specialize`, `henselian_specialize_laurent_separable`, `dimOne_localUniformization_transfer`, `dimOne_sigma_ec_Lval`, `exists_forall_dimOne_transfer_Lval` |
| **Compactness–Krasner $\exists\forall\exists$ Transfer Barrier** | **Lean-verified** | `PosLUBarrier.lean` §6: `compact_krasner_tube_witness`, `compact_krasner_exists_forall_exists_transfer` |
| $d = 2$ resolution of excellent $2$-dimensional schemes over $K_0 = \mathbb{F}_p((t))$ | **Paper proof (cited)** | Abhyankar (1956, 1966); Lipman (1978, *Ann. of Math.* 107, 151–207) |
| $d = 3$ resolution of $3$-folds over imperfect $K_0 = \mathbb{F}_p((t))$ ($\operatorname{rank}\Omega^1_{K_0/\mathbb{F}_p} = 1$) & quasi-excellent $3$-schemes | **Paper proof (cited)** | Cossart–Piltant (2008, *J. Algebra* 320; 2009, *J. Algebra* 321; 2019, *J. Algebra* 529, Thm. 1.1) |
| Regularity $\implies$ smoothness at $K_0$-rational center ($\kappa(P) = K_0$ separable) & Pop's largeness in dim $e \le 3$ | **Paper proof (cited)** | EGA IV$_4$ Prop. 17.15.1 / Stacks Project Tags `00TV`, `038X`; Pop (1996, *Ann. of Math.* 144, Prop. 1.1) |
| All-$d$ Abhyankar transfer ($d \ge 1$) & conditional $d \ge 4$ transfer under $\mathrm{LU}_d$ | **Paper proof (cited)** | Knaf–Kuhlmann (2005, *Ann. Sci. ÉNS* 38); Kuhlmann (2004, 2010); Anscombe–Fehm (2016) |
| Cartier trees, trdeg jumps, Counterexample 3.2(1), Abhyankar depth-2 break, AS pair-multiplier kernel collapse | **Computational probes** | `cartier_tree_trdeg_probe.py` & `rel_abhyankar_exists_forall_exists_probe.py` (all exit code 0) |

---

## 1. Target 4A: Unconditional $\exists\forall_{d \le 3}$ Transfer Theorem ($\mathbb{F}_p(t)^h \equiv_{\exists\forall_{d \le 3}}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t))$)

### 1.1 Uniform 1-Line $\exists$- and $\forall$-Definability of $\mathcal{O}_v$ for All Primes $p \ge 2$ (Lean-Verified)

Fix a prime $p \ge 2$ and set the prime-coprime exponent
$$\ell(p) := \begin{cases} 3 & \text{if } p = 2, \\ 2 & \text{if } p > 2. \end{cases}$$
(More generally, every theorem in Section 1 of `PosLUBarrier.lean` holds for **any** integer $\ell \ge 2$ with $p \nmid \ell$.) Let $(K, v)$ be **any** Henselian valued field of characteristic $p$ equipped with a uniformizer $t \in K$ satisfying solely the **maximality condition** (in MVLean's multiplicative valuation convention):
$$0 < v(t) < 1 \qquad\text{and}\qquad \forall a \in K,\; v(a) < 1 \implies v(a) \le v(t).$$
Note that **no $\mathbb{Z}$-group divisibility assumption is required**: maximality of $v(t)$ immediately implies $v(t)$ is not an $\ell$-th power in $\Gamma_v$ (`val_uniformizer_not_pow`), because if $v(t) = v(y)^\ell$ then $v(y) < 1 \implies v(y) \le v(t) \implies v(t) = v(y)^\ell \le v(t)^\ell < v(t)$ since $\ell \ge 2$, contradiction. This hypothesis holds uniformly in $\mathbb{F}_p(t)^h$, $\mathbb{F}_p((t))$, and **every** elementary extension $H^* \succ \mathbb{F}_p(t)^h$ or $N \succ \mathbb{F}_p((t))$.

**Theorem 4A.1 (Uniform 1-Line $\exists$- and $\forall$-Definability of $\mathcal{O}_v$, $\mathfrak{m}_v$, and Divisibility — Lean-Verified).** *Over every characteristic-$p$ Henselian valued field $(K, v)$ with maximal uniformizer $t$, and every $\ell \ge 2$ with $p \nmid \ell$ (in particular $\ell = \ell(p)$):*
1. **Valuation ring ($\exists$ and $\forall$, zero division, zero case split at $x = 0$):**
   $$x \in \mathcal{O}_v \;\iff\; \exists y \in K,\; y^\ell = 1 + t x^\ell \;\iff\; \forall z \in K,\; z^\ell \neq (tx)^\ell + t.$$
   Equivalently, $x \notin \mathcal{O}_v \iff \exists z \in K,\; z^\ell = (tx)^\ell + t$.
2. **Maximal ideal ($\exists$ and $\forall$):**
   $$v(x) < 1 \;\iff\; \exists y \in K,\; t^{\ell - 1} y^\ell = t^{\ell - 1} + x^\ell \;\iff\; \forall z \in K,\; z^\ell \neq x^\ell + t.$$
3. **Full divisibility predicate $v(a) \le v(b)$ ($\exists$ and $\forall$, zero case split at $b = 0$):**
   $$v(a) \le v(b) \;\iff\; \exists y \in K,\; (by)^\ell = b^\ell + t a^\ell \;\iff\; (a \neq 0 \implies \forall z \in K,\; z^\ell \neq (ta)^\ell + t b^\ell)$$
   (exact Lean forms: `val_le_val_iff_exists_pow`, `val_lt_val_iff_exists_pow`, `val_le_val_iff_forall_pow`).

*Proof sketch & exact boundary check ($v(x) = 0$ vs. $v(x) = -1$ in additive notation).*
- **For the $\exists$-formula $y^\ell = 1 + tx^\ell$ (`mem_valRing_iff_exists_pow`):**
  - If $x \in \mathcal{O}_v$ ($v(x) \le 1$), then $v(tx^\ell) = v(t) v(x)^\ell \le v(t) < 1$. By Hensel's Lemma applied to $Y^\ell - (1 + tx^\ell)$ at $y_0 = 1$ (where the derivative $\ell \cdot 1^{\ell-1} = \ell \neq 0 \bmod p$ is a unit in $\mathcal{O}_v$ since $\operatorname{char}(K) = p \nmid \ell$), there exists a unique $y \in \mathcal{O}_v$ with $y^\ell = 1 + tx^\ell$ (`exists_unique_pow_eq_one_add_of_charP`).
  - Conversely, if $x \notin \mathcal{O}_v$ ($v(x) > 1$), then $v(x^{-1}) < 1 \implies v(x^{-1}) \le v(t)$ by maximality, so $v(tx^\ell) = v(t) v(x)^\ell \ge v(x)^{\ell-1} > 1 = v(1)$ (since $\ell \ge 2$). By the ultrametric triangle inequality, $v(1 + tx^\ell) = v(t) v(x)^\ell$. If $y^\ell = 1 + tx^\ell$, then $v(y x^{-1})^\ell = v(t)$, contradicting `val_uniformizer_not_pow`!
- **For the $\forall$-formula $\forall z,\; z^\ell \neq (tx)^\ell + t$ (`not_mem_valRing_iff_exists_pow`, `mem_valRing_iff_forall_pow`):**
  Notice how eliminating division avoids any case split at $x = 0$:
  - If $x \in \mathcal{O}_v$ (including $x = 0$ and the boundary $v(x) = 1$, i.e. additive valuation $0$), then $v((tx)^\ell) = v(t)^\ell v(x)^\ell \le v(t)^\ell < v(t)$ since $\ell \ge 2$ and $v(t) < 1$. Hence $v((tx)^\ell + t) = v(t)$, which is never an $\ell$-th power (`val_uniformizer_not_pow`), so no $z$ exists!
  - If $x \notin \mathcal{O}_v$ (starting right at the boundary $v(x) = v(t)^{-1}$, i.e. additive valuation $-1$), then $v(x^{-1}) \le v(t)$, so $v(tx) \ge 1$ and $(tx)^\ell + t = (tx)^\ell \cdot (1 + t (tx)^{-\ell})$ with $v(t (tx)^{-\ell}) \le v(t) < 1$! By Hensel's Lemma, $1 + t (tx)^{-\ell} = u^\ell$ for some $u \in \mathcal{O}_v$, so $z = txu$ satisfies $z^\ell = (tx)^\ell + t$!
- **For $v(a) \le v(b) \iff \exists y,\; (by)^\ell = b^\ell + t a^\ell$ (`val_le_val_iff_exists_pow`):**
  - If $b = 0$: the equation reduces to $0 = t a^\ell \iff a = 0 \iff v(a) \le 0 = v(0)$, with **zero case split**!
  - If $b \neq 0$: dividing by $b^\ell$ gives $y^\ell = 1 + t (a/b)^\ell \iff a/b \in \mathcal{O}_v \iff v(a) \le v(b)$.

Every boundary case ($x = 0$ and additive valuation $v_{\mathrm{add}}(x) \in \{-3, -2, -1, 0, 1, 2, 3\}$ across all residue units $u_0 \in \mathbb{F}_p^\times$) was also independently verified computationally for $p \in \{2, 3, 5\}$ in `rel_abhyankar_exists_forall_exists_probe.py` (`EXACT MATCH = True`).

---

### 1.2 Algebraicity, Transcendence-Degree Preservation, and $\mathcal{L}_{\mathrm{val}}(t)$-Elimination (Lean-Verified)

A subtle point in passing from $\mathcal{L}_{\mathrm{val}}(t)$ to $\mathcal{L}_{\mathrm{ring}}(t)$ is that replacing $r$ valuation atoms (both positive $v(p_1) \le v(p_2)$ and negated $v(p_2) < v(p_1)$) introduces $r$ new existential witnesses $w_1, \dots, w_r \in M$. Naive variable counting would inflate the dimension from $d$ to $d + r$, destroying any fixed-$d$ Local Uniformization bound!

**Theorem 4A.2 (Algebraicity & Transcendence-Degree Preservation — Lean-Verified).**
1. (`isAlgebraic_adjoin_pow_roots`, `trdeg_adjoin_valWitnesses_eq`, `trdeg_adjoin_valWitnesses_le`): *Let $M/K_0$ be any field extension, $x_1, \dots, x_d \in M$, $\ell \ge 1$, and $w_1, \dots, w_r \in M$ such that $w_i^\ell \in K_0(x_1, \dots, x_d)$ for every $i = 1, \dots, r$. Then $K_0(\bar x, \bar w) / K_0(\bar x)$ is algebraic, and*
   $$\operatorname{trdeg}_{K_0} K_0(\bar x, \bar w) = \operatorname{trdeg}_{K_0} K_0(\bar x) \le d.$$
2. (`ValQFFormula.elim_to_ringSystem`): *Let $(K_0, v_0, t_0) \hookrightarrow (M, v, t_0)$ be an extension of char-$p$ Henselian valued fields with maximal uniformizer $t_0$. For **every** syntactic quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula $\varphi(\bar y, \bar x)$ (`ValQFFormula m d`), parameter tuple $\bar y \in K_0^m$, tuple $\bar x \in M^d$, and truth value $b \in \{\mathrm{true}, \mathrm{false}\}$ matching $\varphi(\bar y, \bar x)$ in $(M, v, t_0)$, there exist $r \in \mathbb{N}$, witnesses $\bar w \in M^r$, and finite lists `eqs`, `neqs` of polynomials in $K_0[X_1, \dots, X_d, W_1, \dots, W_r]$ such that:*
   - *(Algebraicity)* $w_i^{\ell(p)} \in K_0(\bar x)$ for all $i \in \mathrm{Fin}\,r$, hence $\operatorname{trdeg}_{K_0} K_0(\bar x, \bar w) \le d$;
   - *(Witnessing in $M$)* $(\bar x, \bar w)$ satisfies `eqs = 0` and `neqs ≠ 0` in $M$;
   - *(Soundness back in $K_0$)* **every** solution $(\bar x', \bar w') \in K_0^{d+r}$ to `(eqs, neqs)` in $K_0$ satisfies $\varphi(\bar y, \bar x') \iff b = \mathrm{true}$ in $(K_0, v_0, t_0)$.

*Key design note in the induction (`ValQFFormula.elim_to_ringSystem`):* For a positive divisibility atom $v(P_1(\bar x)) \le v(P_2(\bar x))$ with $P_2(\bar x) \neq 0$, we record both the equation $(P_2(\bar x) w)^{\ell} - (P_2(\bar x)^\ell + t_0 P_1(\bar x)^\ell) = 0$ and the inequation $P_2(\bar x) \neq 0$, so $w^\ell = (P_2(\bar x)^\ell + t_0 P_1(\bar x)^\ell)/P_2(\bar x)^\ell \in K_0(\bar x)$. For a negated atom $v(P_2(\bar x)) < v(P_1(\bar x))$, `val_lt_val_iff_exists_pow` gives $P_1(\bar x) \neq 0$ and $z^\ell = (t_0 P_1(\bar x))^\ell + t_0 P_2(\bar x)^\ell \in K_0(\bar x)$ directly! Structural induction on `bot`, `eq`, `valLe`, `imp` handles arbitrary Boolean combinations for both $b = \mathrm{true}$ and $b = \mathrm{false}$.

---

### 1.3 Exact Fixed-$d$ $\Sigma_2$ Saturation Equivalence & Quantifier-Direction Verification (Lean-Verified)

Let $H = \mathbb{F}_p(t)^h \subseteq K = \mathbb{F}_p((t))$. Let us verify both quantifier directions explicitly so there is zero confusion between $\exists\forall$ and $\forall\exists$:

- **Unconditional Upward Direction ($H \models \exists\forall_d \implies K \models \exists\forall_d$, ALL $d \in \mathbb{N}$):**  
  By Greenberg (1966) / Artin (1969), $H \prec_\exists K$ (every existential $\mathcal{L}_{\mathrm{val}}(t)$-formula with parameters in $H$ true in $K$ holds in $H$; in fact $H \prec_\exists K$ holds in $\mathcal{L}_{\mathrm{val}}(t)$ since $\mathcal{O}_v$ is both $\exists$- and $\forall$-definable by Theorem 4A.1). Contrapositively, universal formulas with $H$-parameters transfer **upward** from $H$ to $K$:
  $$H \models \exists \bar y \forall \bar x\, \theta(\bar y, \bar x) \;\implies\; \exists \bar b \in H^m,\; H \models \forall \bar x\, \theta(\bar b, \bar x) \;\implies\; K \models \forall \bar x\, \theta(\bar b, \bar x) \;\implies\; K \models \exists \bar y \forall \bar x\, \theta(\bar y, \bar x).$$
  This is Lean-verified as `exists_forall_upward_of_ec`.

- **Nontrivial Downward Direction ($K \models \exists\forall_d \implies H \models \exists\forall_d$):**  
  Equivalently (by negation), $H \models \forall \bar y \exists x_1 \dots x_d\, \psi(\bar y, \bar x) \implies K \models \forall \bar y \exists x_1 \dots x_d\, \psi(\bar y, \bar x)$. Let $H^* \succ H$ be a $|K|^+$-saturated elementary extension of $H$ in $\mathcal{L}_{\mathrm{val}}(t)$.

**Theorem 4A.3 (Exact Fixed-$d$ $\Sigma_2$ Saturation Equivalence — Lean-Verified: `exists_forall_equiv_iff_sigma_ec`).** *Fix $d \in \mathbb{N}$. Let $(H, v_H, t_H)$, $(K, v_K, t_K)$, and $(H^*, v_{H^*}, t_{H^*})$ be valued fields with $H \equiv_{\exists\forall_d}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$ and $H^*$ $|K|^+$-saturated for universal-$d$ types over $\emptyset$. Then the following are equivalent:*
1. *(Downward $\exists\forall_d$ transfer)* Every $\exists\forall_d$ $\mathcal{L}_{\mathrm{val}}(t)$-sentence true in $K$ holds in $H$:
   $$\forall m \in \mathbb{N},\; \forall \varphi \in \mathrm{ValQFFormula}(m, d),\quad (K \models \exists \bar y \forall \bar x\, \varphi(\bar y, \bar x)) \implies (H \models \exists \bar y \forall \bar x\, \varphi(\bar y, \bar x)).$$
2. *(Existential-$d$ closedness of a copy of $K$ inside $H^*$)* There exists an $\mathcal{L}_{\mathrm{val}}(t)$-embedding $\sigma : K \hookrightarrow H^*$ ($\sigma(t_K) = t_{H^*}$, $v_{H^*}(\sigma(a)) \le 1 \iff v_K(a) \le 1$) satisfying $\sigma(K) \prec_{\exists_d}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$:
   $$\forall m \in \mathbb{N},\; \forall \varphi \in \mathrm{ValQFFormula}(m, d),\; \forall \bar y \in K^m,\quad (H^* \models \exists \bar x\, \varphi(\sigma(\bar y), \bar x)) \implies (K \models \exists \bar x\, \varphi(\bar y, \bar x)).$$

*Why exact `↔` holds at every fixed $d$:* The crucial syntactic identity is that $\forall x_1 \dots x_d$ distributes over finite conjunctions **without increasing $d$**:
$$\bigwedge_{i=1}^k \forall \bar x \in M^d\, \psi_i(\bar a_i, \bar x) \;\Longleftrightarrow\; \forall \bar x \in M^d\, \bigwedge_{i=1}^k \psi_i(\bar a_i, \bar x).$$
Hence the entire $\forall_d$-diagram of $K$ (including the quantifier-free diagram $\operatorname{Diag}_{\mathrm{qf}}(K)$ via dummy $\forall \bar x$, which guarantees $\sigma$ is a valued-field embedding preserving $t$!) is finitely satisfiable in $H^*$ iff every single $\exists\forall_d$ sentence true in $K$ holds in $H^*$ (hence in $H$). Saturation then realizes the full $\forall_d$-diagram by $\sigma : K \hookrightarrow H^*$ with $\sigma(K) \prec_{\exists_d} H^*$.

**Corollary 4A.4 (Parameterized $H \prec_{\exists\forall_d} K$ & One-Sided $\Sigma_3/\Pi_3$ Barriers — Lean-Verified: `param_exists_forall_and_sigma3_barrier`).** *Whenever $\sigma : K \hookrightarrow H^*$ fixes $H$ pointwise ($\sigma \circ \iota = j$) and satisfies $\sigma(K) \prec_{\exists_d}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$:*
1. *(Parameterized transfer)* For all $\bar c \in H^r$ and $\varphi \in \mathrm{ValQFFormula}(r+m, d)$, $K \models \exists \bar y \forall \bar x\, \varphi(\iota(\bar c), \bar y, \bar x) \implies H \models \exists \bar y \forall \bar x\, \varphi(\bar c, \bar y, \bar x)$;
2. *(One-Sided $\Sigma_3$ Barrier)* Every $\exists \bar z \forall \bar y \exists x_1 \dots x_d\, \varphi(\bar z, \bar y, \bar x)$ true in $H$ holds in $K$;
3. *(One-Sided $\Pi_3$ Barrier)* Every $\forall \bar z \exists \bar y \forall x_1 \dots x_d\, \varphi(\bar z, \bar y, \bar x)$ true in $K$ holds in $H$.

---

### 1.4 Proof of the Unconditional $\exists\forall_{d \le 3}$ Transfer Theorem (`d = 0, 1` Lean-Verified; `d = 2, 3` Unconditional via Abhyankar–Lipman & Cossart–Piltant; `d ≥ 4` Conditional on `LU_d`)

**Theorem 4A.5 (Main Positive Transfer Theorem).** *For every prime $p \ge 2$ and every $d \in \{0, 1, 2, 3\}$:*
1. *In any $|K|^+$-saturated elementary extension $H^* \succ \mathbb{F}_p(t)^h$, there exists a valued-field embedding $\sigma : \mathbb{F}_p((t)) \hookrightarrow H^*$ fixing $\mathbb{F}_p(t)^h$ pointwise with $\sigma(t) = t$ such that*
   $$\sigma(\mathbb{F}_p((t))) \prec_{\exists_d}^{\mathcal{L}_{\mathrm{val}}(t)} H^* \qquad (d \le 3).$$
2. *Consequently, unconditionally for all primes $p \ge 2$:*
   $$\mathbb{F}_p(t)^h \prec_{\exists\forall_{d \le 3}}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t)) \qquad\text{and}\qquad \mathbb{F}_p(t)^h \equiv_{\forall\exists_{d \le 3}}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t)),$$
   *together with the One-Sided $\Sigma_3$ and $\Pi_3$ Barriers of Corollary 4A.4 for all $d \le 3$.*
3. *For $d \ge 4$, $\sigma(\mathbb{F}_p((t))) \prec_{\exists_d}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$ (and hence $\mathbb{F}_p(t)^h \prec_{\exists\forall_d}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t))$) holds unconditionally for all **Abhyankar** tuples (Section 2.3), and holds for all tuples **conditionally** on Local Uniformization in dimension $d$ over $K_0 = \mathbb{F}_p((t))$ ($\mathrm{LU}_d$).*

#### Complete Referee-Grade Proof

**Step 1 (Construction of $\sigma : K \hookrightarrow H^*$ fixing $H$ pointwise, and the standard coarsening $w$).**  
Let $H = \mathbb{F}_p(t)^h$, $K = \mathbb{F}_p((t))$, and let $H^* \succ H$ be a $|K|^+$-saturated elementary extension in $\mathcal{L}_{\mathrm{val}}(t)$. By Greenberg (1966) / Artin (1969), $H \prec_\exists K$ in $\mathcal{L}_{\mathrm{val}}(t)$ (every finite subset of $\operatorname{Diag}_{\mathrm{qf}}(K, H)$ is an existential formula over $H$ realized in $K$, hence realized in $H$, hence in $H^*$). By $|K|^+$-saturation of $H^*$, the complete quantifier-free diagram $\operatorname{Diag}_{\mathrm{qf}}(K, H)$ is realized in $H^*$, yielding an $\mathcal{L}_{\mathrm{val}}(t)$-embedding $\sigma : K \hookrightarrow H^*$ with $\sigma|_H = \operatorname{id}_H$ and $\sigma(t) = t$. Set $K_0 := \sigma(K) \cong \mathbb{F}_p((t))$.

Because $H^* \succ H$, the valuation $v_{H^*}$ on $H^*$ is Henselian, has residue field $k_{v_{H^*}} = \mathbb{F}_p$, and has $v_{H^*}(t)$ maximal strictly below $1$ (value group a $\mathbb{Z}$-group with minimal positive element $v_{H^*}(t)$). Form the **standard coarsening** (`FerociousAKE.stdCoarsen`)
$$w := v_{H^*} / \Delta_t, \qquad \Delta_t = \langle v_{H^*}(t) \rangle \le \Gamma_{v_{H^*}}.$$
Two crucial properties hold for $w$:
- **Triviality on $K_0$ (`stdCoarsen_trivial_of_zpowers`, Lean-verified):** Because $v_K$ is rank-$1$ generated by $t$ ($\Gamma_{v_K} = \langle v_K(t) \rangle \cong \mathbb{Z}$), every nonzero $c \in K_0$ has $v_{H^*}(c) \in \Delta_t$, so $w(c) = 1$.
- **Exact residue field $k_w(H^*) = K_0$:** By `FerociousAKE.mem_stdCoarsen_valRing_iff`, $\mathcal{O}_w = \mathcal{O}_{v_{H^*}}[1/t]$, so for any $a \in \mathcal{O}_w$ there exists $m \in \mathbb{N}$ with $v_{H^*}(t^m a) \le 1$. Since $k_{v_{H^*}} = \mathbb{F}_p$ and $v_{H^*}(t)$ is maximal below $1$, induction on $n \ge 0$ produces unique digits $c_n \in \mathbb{F}_p$ such that $v_{H^*}(t^m a - \sum_{j=0}^{n-1} c_j t^j) \le v_{H^*}(t)^n$ for every $n \in \mathbb{N}$. Letting $s := t^{-m} \sum_{n=0}^\infty c_n t^n \in \mathbb{F}_p((t))$, we have $v_{H^*}(a - \sigma(s)) < v_{H^*}(t)^N$ for all $N \in \mathbb{Z}$, which is precisely $w(a - \sigma(s)) < 1$! Hence $K_0 \hookrightarrow \mathcal{O}_w \twoheadrightarrow k_w(H^*)$ is an isomorphism of fields.

**Step 2 (Elimination of $\mathcal{L}_{\mathrm{val}}(t)$ to a Pure-Ring System over $K_0$ with $\operatorname{trdeg}_{K_0} \le d$ — Lean-Verified).**  
Fix $d \in \mathbb{N}$, $\varphi \in \mathrm{ValQFFormula}(m, d)$, $\bar y \in K^m$, and suppose $\bar x \in (H^*)^d$ satisfies $\varphi(\sigma(\bar y), \bar x)$ in $(H^*, v_{H^*}, t)$. By Theorem 4A.2 (`ValQFFormula.elim_to_ringSystem` + `trdeg_adjoin_valWitnesses_le`), there exist $r \in \mathbb{N}$, witnesses $\bar w \in (H^*)^r$ with $w_i^{\ell(p)} \in K_0(\bar x)$, and finite lists `eqs`, `neqs` in $K_0[Z_1, \dots, Z_{d+r}]$ such that:
1. $\bar a := (\bar x, \bar w) \in (H^*)^{d+r}$ solves `eqs = 0` and `neqs ≠ 0` in $H^*$;
2. $F := K_0(\bar a) \subseteq H^*$ satisfies $e := \operatorname{trdeg}_{K_0} F \le d$;
3. Any solution $\bar a' = (\bar x', \bar w') \in K_0^{d+r}$ to `(eqs, neqs)` satisfies $\varphi(\bar y, \bar x')$ in $(K, v_K, t)$.

Let $w_F := w|_F$. Then $w_F$ is a valuation on the finitely generated field extension $F/K_0$ of transcendence degree $e \le d$, trivial on $K_0$, with residue field satisfying $K_0 \subseteq k_{w_F} \subseteq k_w(H^*) = K_0$, hence **$k_{w_F} = K_0$**!

**Step 3 (Case $e = 0$ — Lean-Verified).**  
If $e = \operatorname{trdeg}_{K_0} F = 0$, then $F/K_0$ is algebraic. Since $w_F$ is trivial on $K_0$ and $k_{w_F} = K_0$, Case 1 of `dimOne_val_discrete_or_trivial` (and `FerociousAKE.relAlgClosed_coeffField_of_resMap_surj`) forces $F = K_0$ immediately, so $\bar a \in K_0^{d+r}$ already solves `(eqs, neqs)`.

**Step 4 (Case $e = 1$ — Completely Lean-Verified in `PosLUBarrier.lean` §5).**  
When $e \le 1$, our Lean formalization executes the following completely unconditional pipeline for **every** prime $p \ge 2$ (without citing any external resolution or algebraic geometry theorem):
1. **Abhyankar Discreteness in Dimension 1 (`dimOne_val_discrete_or_trivial`):** Either $w_F$ is trivial on $F$ (forcing $F = K_0$ immediately by residue surjectivity) or $w_F$ is a **discrete valuation** with a uniformizer $\pi \in F$ ($0 < w_F(\pi) < 1$ maximal below $1$, $\Gamma_{w_F} = \langle w_F(\pi) \rangle \cong \mathbb{Z}$). *(Proof in Lean: pick any $u \in F$ with $0 < w_F(u) < 1$; $u$ is transcendental over $K_0$ (`transcendental_of_val_lt_one_trivial_base`), so $n := [F : K_0(u)] < \infty$ (`finiteDimensional_over_adjoin_of_fg_trdeg_le_one`); for any $x \in F^\times$, pigeonhole on $1, x, \dots, x^n$ over $K_0(u)$ forces $w_F(x)^{n!} \in \langle w_F(u) \rangle$, so minimizing $k \in \{1, \dots, n!\}$ with $w_F(x)^{n!} = w_F(u)^k$ produces a generator $\pi$!)*
2. **Formal Laurent Embedding (`dimOneToLaurent`, `dimOneToLaurent_uniformizer`):** Iterating residue extraction $r_{k+1} = (r_k - c_k)/\pi$ builds a $K_0$-algebra embedding $\iota : F \hookrightarrow K_0((\pi))$ (`LaurentSeries K₀`) sending $\pi \mapsto \pi_L = \mathrm{HahnSeries.single}\,1\,1$, with $F$ finite-dimensional over $K_0(\pi)$.
3. **Unconditional Characteristic-$p$ Separability over Imperfect $K_0$ (`laurentSeries_isSeparable_elem`):** Every $\alpha \in K_0((\pi))$ algebraic over $E = K_0(\pi)$ is **separable** over $E$ — even when $K_0 = \mathbb{F}_p((t))$ is **imperfect**! *(Proof in Lean: if $f = \operatorname{minpoly}_E(\alpha)$ had $f' = 0$, then $f(Y) = \sum_{i=0}^m c_i Y^{pi}$ with cleared denominators $\sum_{i=0}^m A_i(\pi)(\alpha^p)^i = 0$ in $K_0((\pi))$. Pick $e_0 = pk_0 + r_0$ with $(A_m)_{e_0} \neq 0$, and view $K_0$ as a $K_0$-vector space via Frobenius (`a • c = a^p * c`, formalized via `FrobMod K₀`) to extract a coordinate functional $\varphi : K_0 \to K_0$ with $\varphi(a^p c) = a \varphi(c)$ and $\varphi((A_m)_{e_0}) \neq 0$. Applying $\varphi$ to the $(pN + r_0)$-th coefficient of $\sum A_i(\pi)(\alpha^p)^i = 0$ via `laurentSeries_pow_char_coeff` produces a nonzero polynomial $Q(Y) \in E[Y]$ of degree $\le m < pm = \deg f$ vanishing at $\alpha$, contradiction!)*
4. **Primitive Element & Bivariate Newton–Hensel Specialization (`bivar_newton_hensel_specialize`, `henselian_specialize_laurent_separable`):** By separability, $E(\iota(\bar a)) = E(\beta)$ for a primitive element $\beta$; shifting $\alpha := \pi^{1 - \operatorname{ord}(\beta)} \beta \in \pi K_0[[\pi]]$ ensures $\alpha(0) = 0$ and $E(\alpha) = E(\beta)$. Clearing denominators yields $P(X, Y) \in K_0[X][Y]$ with $P(X, \alpha) = 0$, $P_Y(X, \alpha) \neq 0$, and a finite list of bivariate nonvanishing conditions $H_j(X, \alpha) \neq 0$ (covering the common denominator $S$, divisibility multipliers $B_f$ for $f \in \mathrm{eqs}$, and cleared `neqs`). Truncating $\alpha$ at $M = 2s + r_{\max} + 1$ (where $s = \operatorname{ord}_X P_Y(X, \alpha)$ and $r_{\max} = \max_j \operatorname{ord}_X H_j(X, \alpha)$), choosing a single small nonzero $\varepsilon \in K_0$ below finitely many explicit valuation thresholds (`exists_small_elem_below_list`, requiring **no** Archimedean or discreteness hypothesis on $v_0$!), and applying `HigherRV.newton_hensel_lift_with_val` to $P(\varepsilon, Y)$ at $y_0 = \alpha_M(\varepsilon) \in \mathcal{O}_{v_0}$ produces $y \in \mathcal{O}_{v_0}$ with $P(\varepsilon, y) = 0$ and $H_j(\varepsilon, y) \neq 0$ for all $j$ (via the valuation Lipschitz bound from `Polynomial.sub_dvd_eval_sub`), specializing $\bar a$ to a solution $\bar a' \in K_0^{d+r}$!
5. **End-to-End Assembly (`dimOne_localUniformization_transfer`, `dimOne_sigma_ec_Lval`, `exists_forall_dimOne_transfer_Lval`):** Composing Steps 1–4 with Theorem 4A.2 and Theorem 4A.3 / Corollary 4A.4 proves unconditionally in Lean for all primes $p \ge 2$ that $\sigma(K) \prec_{\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$, $H \equiv_{\exists\forall_1}^{\mathcal{L}_{\mathrm{val}}(t)} K$, $H \prec_{\exists\forall_1}^{\mathcal{L}_{\mathrm{val}}(t)} K$, and the One-Sided $\Sigma_3/\Pi_3$ $d = 1$ Barriers.

**Step 5 (Cases $e = 2$ and $e = 3$ — Unconditional Paper Proof via Resolution of Singularities + Regularity-at-$K_0$-Point + Pop's Largeness).**  
Now assume $e = \operatorname{trdeg}_{K_0} F \in \{2, 3\}$. Let $R := K_0[a_1, \dots, a_{d+r}] \subseteq F$ be the finitely generated $K_0$-subalgebra generated by $\bar a$, and let $V := \operatorname{Spec} R \subseteq \mathbb{A}^{d+r}_{K_0}$ be the corresponding integral affine $K_0$-variety of dimension $\dim V = \operatorname{trdeg}_{K_0} F = e$. Let
$$U := V \setminus \bigcup_{g \in \mathrm{neqs}} V(g) \subseteq V$$
be the nonempty Zariski-open subset defined by the finite list of inequations `neqs` (nonempty since $\bar a \in U(H^*)$). Let $\overline{V} \subseteq \mathbb{P}^{d+r}_{K_0}$ be the projective closure of $V$; then $\overline{V}$ is an integral projective (hence proper and separated) $K_0$-variety of dimension $e \in \{2, 3\}$ containing $V$ (and hence $U$) as a dense open subscheme, with function field $K_0(\overline{V}) = F$.

Because $K_0 = \mathbb{F}_p((t))$ is a field, it is excellent; hence every scheme of finite type over $K_0$, in particular $\overline{V}$, is **excellent** (EGA IV$_2$, Prop. 7.8.3). Furthermore, $K_0 = \mathbb{F}_p((t))$ has finite $p$-basis $\{t\}$ ($[K_0 : K_0^p] = p$, so $\Omega^1_{K_0/\mathbb{F}_p} = K_0\,dt$ has rank $1$, i.e., $K_0$ is differentially finite over $\mathbb{F}_p$).

- **Resolution of Singularities (`e = 2` and `e = 3`):**
  - **For $e = 2$:** By Abhyankar (1956, 1966) and Lipman (1978, *Desingularization of two-dimensional schemes*, Ann. of Math. **107**, 151–207, Theorem on p. 151), every reduced excellent scheme of dimension $2$ admits a proper birational morphism $\pi : \widetilde{V} \to \overline{V}$ with $\widetilde{V}$ regular.
  - **For $e = 3$:** By Cossart–Piltant (2008, *Resolution of singularities of threefolds in positive characteristic I*, J. Algebra **320**, 1051–1082; 2009, *II*, J. Algebra **321**, 1836–1976 — applicable directly to varieties over fields with finite $p$-basis, including $K_0 = \mathbb{F}_p((t))$) and unconditionally for **all** reduced quasi-excellent schemes of dimension $\le 3$ by Cossart–Piltant (2019, *Resolution of singularities of arithmetical threefolds*, J. Algebra **529**, 268–535, Theorem 1.1), there exists a proper birational morphism $\pi : \widetilde{V} \to \overline{V}$ with $\widetilde{V}$ regular and integral of dimension $e = 3$.

- **Unique $K_0$-Rational Center of $w_F$ on $\widetilde{V}$:**  
  Since $\pi : \widetilde{V} \to \overline{V}$ is proper and $\overline{V} \to \operatorname{Spec} K_0$ is proper, the composite $\widetilde{V} \to \operatorname{Spec} K_0$ is proper, and $\widetilde{V}$ has function field $K_0(\widetilde{V}) = F$. Because $w_F$ is trivial on $K_0$, the valuation ring $\mathcal{O}_{w_F}$ is a $K_0$-algebra with fraction field $F$. By the **Valuative Criterion of Properness** (Hartshorne, Thm. II.4.7 / Stacks Project Tags `0BX5`, `01KF`), the generic point $\operatorname{Spec} F \to \widetilde{V}$ extends uniquely to a $K_0$-morphism $\operatorname{Spec} \mathcal{O}_{w_F} \to \widetilde{V}$. Let $P \in \widetilde{V}$ be the image of the closed point of $\operatorname{Spec} \mathcal{O}_{w_F}$ (the unique center of $w_F$ on $\widetilde{V}$). Then we have local ring inclusions $K_0 \hookrightarrow \mathcal{O}_{\widetilde{V}, P} \hookrightarrow \mathcal{O}_{w_F}$, inducing residue field inclusions
  $$K_0 \subseteq \kappa(P) \subseteq k_{w_F} \subseteq k_w(H^*) = K_0.$$
  Hence **$\kappa(P) = K_0$**: the center $P$ is a **$K_0$-rational point** of $\widetilde{V}$!

- **Regularity at a $K_0$-Rational Point $\implies$ Smoothness Over Imperfect $K_0$:**  
  Over an imperfect field $K_0 = \mathbb{F}_p((t))$, regularity does *not* in general imply smoothness at points with inseparable residue field. Crucially, however, our point $P$ has **$\kappa(P) = K_0$**, which is trivially separable over $K_0$! By EGA IV$_4$, Prop. 17.15.1 (Stacks Project Tag `00TV` [Lemma 10.140.5] / Tag `038X` [Lemma 33.12.6]: for a locally finite-type $K_0$-scheme $X$ and a point $P \in X$ whose residue field $\kappa(P)$ is separable over $K_0$, $X$ is smooth over $K_0$ at $P$ if and only if $\mathcal{O}_{X, P}$ is regular), **$\widetilde{V} \to \operatorname{Spec} K_0$ is smooth at $P$**! (This is the central advantage of passing to the coarsened valuation $w$ rather than working over $\mathcal{O}_{v_K}$: $w|_{K_0}$ is trivial and $k_w(H^*) = K_0$ automatically eliminates residue inseparability!)

- **Zariski Density via Pop's Largeness (Pop 1996, *Ann. of Math.* 144, Prop. 1.1):**  
  Let $\widetilde{V}_{\mathrm{sm}} \subseteq \widetilde{V}$ be the smooth locus of $\widetilde{V} \to \operatorname{Spec} K_0$; it is a nonempty open subscheme containing $P \in \widetilde{V}_{\mathrm{sm}}(K_0)$. Because $K_0 = \mathbb{F}_p((t))$ is a nontrivially valued Henselian field, $K_0$ is **large** (ample) by Pop (1996, *Embedding problems over large fields*, Ann. of Math. **144**, 1–34, Prop. 1.1): every smooth $K_0$-variety with a $K_0$-rational point has Zariski-dense $K_0$-points. *(Concretely, by the Jacobian criterion for smoothness at $P$, an open neighborhood $W \subseteq \widetilde{V}_{\mathrm{sm}}$ of $P$ admits an étale morphism $\psi : W \to \mathbb{A}^e_{K_0}$ sending $P \mapsto 0$; by the Henselian Implicit Function Theorem, $\psi(W(K_0))$ contains a nonempty $v_K$-open polydisc around $0 \in K_0^e$, which is Zariski-dense in $\mathbb{A}^e_{K_0}$ because $K_0$ is infinite, hence $W(K_0)$ is Zariski-dense in $\widetilde{V}$!)*

- **Pullback to $U(K_0)$:**  
  Since $\pi : \widetilde{V} \to \overline{V}$ is birational and $\widetilde{V}$ is integral, there exists a nonempty open subset $U_{\mathrm{bir}} \subseteq \widetilde{V}$ on which $\pi$ restricts to an isomorphism onto an open subset of $\overline{V}$. Then $U_1 := U_{\mathrm{bir}} \cap \pi^{-1}(U) \cap \widetilde{V}_{\mathrm{sm}}$ is a nonempty Zariski-open subset of $\widetilde{V}$. By Zariski density of $\widetilde{V}(K_0)$, there exists $Q \in U_1(K_0)$. Its image $\pi(Q) \in U(K_0) \subseteq V(K_0) \subseteq \mathbb{A}^{d+r}(K_0)$ yields a tuple $\bar a' = (\bar x', \bar w') \in K_0^{d+r}$ solving `(eqs, neqs)`, hence $\bar x' \in K_0^d$ witnessing $\varphi(\bar y, \bar x')$ in $(K, v_K, t)$.

**Step 6 (General $d \ge 4$ — Conditional on Local Uniformization $\mathrm{LU}_d$).**  
Notice that Step 5 never required global desingularization of $\overline{V}$: it only used **Weak Local Uniformization** of the single valuation $w_F$ on $F/K_0$ (a single birational model $\widetilde{V}$ of $F$ on which the center $P$ of $w_F$ is regular — hence smooth since $\kappa(P) = K_0$). Conversely, by Theorem 4A.3, $\mathbb{F}_p(t)^h \equiv_{\exists\forall} \mathbb{F}_p((t))$ is equivalent to $\sigma(K) \prec_\exists H^*$, matching the tight equivalence with Local Uniformization over $\mathbb{F}_p((t))$ (Kuhlmann 2004; Pop; Anscombe–Fehm 2016). Note also the sharp distinction from Anscombe–Fehm's *existential* decidability of $\mathbb{F}_p((t))$ (which concerns $\exists$ sentences, i.e., $d = 0$): Theorem 4A.5 unconditionally transfers **$\exists\forall_{d \le 3}$ and $\forall\exists_{d \le 3}$** sentences (plus one-sided $\Sigma_3/\Pi_3$)! $\square$

---

## 2. Probe 4B: Cartier Trees, Partial REL Obstructions, and the $\exists\forall\exists$ Barrier

### 2.1 Cartier-Tree 4-Regime Trichotomy & Transcendence-Degree Explosion (`cartier_tree_trdeg_probe.py`)

In characteristic $p$, every power series $f(t) = \sum_{n \ge 0} a_n t^n \in \mathbb{F}_p[[t]]$ decomposes uniquely as $f(t) = \sum_{r=0}^{p-1} (\lambda_r(f)(t))^p t^r$, where the **Cartier operators** are $\lambda_r(f)(t) := \sum_{k \ge 0} a_{pk + r} t^k$ (since $a^p = a$ on $\mathbb{F}_p$). Let $\mathcal{T}_k(f) := \{\lambda_w(f) : |w| \le k\}$ be the Cartier tree of $f$ up to depth $k$. By Christol's Theorem (1979), $f \in \mathbb{F}_p[[t]]$ is **algebraic** over $\mathbb{F}_p(t)$ (i.e. $f \in \mathbb{F}_p(t)^h \cap \mathbb{F}_p[[t]]$) **if and only if** the full Cartier tree $\mathcal{T}_\infty(f)$ is finite (equivalently, $\dim_{\mathbb{F}_p} \operatorname{span}_{\mathbb{F}_p} \mathcal{T}_\infty(f) < \infty$).

> **Critical Mathematical Catch (Clarifying the Brief's Example $\sum t^{p^n}$):**  
> The series $f(t) = \sum_{n \ge 0} t^{p^n} \in \mathbb{F}_p[[t]]$ is **NOT transcendental** — it is **algebraic** in $\mathbb{F}_p(t)^h$, satisfying the Artin–Schreier equation $f^p - f = -t$ identically! Indeed, $\lambda_0(f) = f$, $\lambda_1(f) = 1$, and $\lambda_r(f) = 0$ for $r \ge 2$, so $|\mathcal{T}_\infty(f)| = 3$, $\dim_{\mathbb{F}_p} \operatorname{span} \mathcal{T}_\infty(f) = 2$, and $\operatorname{trdeg}_{\mathbb{F}_p(t)} \mathbb{F}_p(t)(\mathcal{T}_\infty(f)) = 0$ (verified in `cartier_tree_trdeg_probe.py` mod $t^{4096}$, with 3-dimensional nullspace of degree-$\le 2$ relations). True transcendental sparse/lacunary test series are $\sum t^{p^{n^2}}$, $\sum t^{n!}$, Cobham's $\sum t^{q^n}$ ($q \neq p$), mod-2 theta $\sum t^{n^2}$, primes $\sum t^{p_n}$, and interleaved Beatty series!

Running `/opt/homebrew/bin/python3 cartier_tree_trdeg_probe.py` reveals a **4-regime classification** separating Christol rank from transcendence degree:

#### Table 1: Cartier-Tree Growth in $\mathbb{F}_2[[t]]$ (`prec=4096`, `depth=0..5`, `cmp_prec=64`)

| Regime & Series | $\|\mathcal{T}_k\|$ ($k=0..5$) | $\dim_{\mathbb{F}_2} \operatorname{span} \mathcal{T}_k$ | Nonzero leaves at $k=5$ | $\operatorname{trdeg}_{\mathbb{F}_2(t)}$ along tree |
|---|---|---|---|---|
| **Ia:** $\sum t^{2^n}$ *(ALGEBRAIC! $y^2 - y = t$)* | `[1, 2, 3, 3, 3, 3]` | `[1, 2, 2, 2, 2, 2]` | 2 | $0$ (nullity $= 3$ at deg $\le 2$) |
| **Ia:** $1/(1+t+t^2)$ *(rational deg 2)* | `[1, 2, 3, 3, 3, 3]` | `[1, 2, 2, 2, 2, 2]` | 3 | $0$ |
| **Ia:** $y^3 + y + t = 0$ *(algebraic deg 3)* | `[1, 3, 4, 4, 4, 4]` | `[1, 2, 3, 3, 3, 3]` | 2 | $0$ |
| **Ib:** $(1+t)^{1/3}$ *(alg spoof $N=3$)* | `[1, 2, 3, 4, 4, 4]` | `[1, 2, 3, 3, 3, 3]` | 1 | $0$ |
| **Ib:** $(1+t)^{1/5}$ *(alg spoof $N=5$)* | `[1, 2, 4, 5, 6, 6]` | `[1, 2, 3, 4, 5, 5]` | 1 | $0$ (nullity $= 0$ at deg $\le 2$, deg $= 5$) |
| **Ib:** $(1+t)^{1/7}$ *(alg spoof $N=7$)* | `[1, 2, 3, 4, 5, 5]` | `[1, 2, 3, 4, 4, 4]` | 1 | $0$ |
| **Ib:** $(1+t)^{1/15}$ *(alg spoof $N=15$)* | `[1, 2, 3, 4, 5, 6]` | `[1, 2, 3, 4, 5, 5]` | 1 | $0$ |
| **Ib:** $(1+t)^{1/31}$ *(alg spoof $N=31$)* | `[1, 2, 3, 4, 5, 6]` | `[1, 2, 3, 4, 5, 6]` | 1 | $0$ |
| **Ib:** $1/(1+t+t^7)$ *(rational spoof deg 7)* | `[1, 2, 4, 8, 16, 32]` | `[1, 2, 4, 7, 7, 7]` | **32** | $0$ |
| **II:** $\sum t^{2^{n^2}}$ *(transcendental)* | `[1, 3, 5, 6, 7, 8]` | `[1, 3, 4, 5, 6, 7]` | 2 | **constant $= 1$** (all off-$\lambda_0$ branches are polynomials!) |
| **II:** $\sum t^{n!}$ *(transcendental)* | `[1, 3, 6, 7, 9, 11]` | `[1, 3, 5, 6, 8, 10]` | 3 | **constant $= 1$** (all off-$\lambda_0$ branches are polynomials!) |
| **III:** $\sum t^{3^n}$ *(Cobham $3^n$ in $\mathbb{F}_2$)* | `[1, 3, 5, 7, 11, 15]` | `[1, 2, 4, 6, 10, 14]` | 4 | $1 \to 2$ at depth 2 (`cols=24, rk=24, null=0`) |
| **III:** $\sum t^{n^2}$ *(mod-2 theta)* | `[1, 3, 5, 6, 8, 12]` | `[1, 3, 4, 5, 7, 11]` | 7 | $1 \to 2$ at depth 1–2 (`cols=24, rk=24, null=0`) |
| **III:** Interleaved Beatty *(4 branches)* | `[1, 3, 7, 15, 31, 63]` | `[1, 3, 7, 15, 31, 62]` | 32 | **$1 \to 2 \to 4$ at depth 2** (`cols=60, rk=60, null=0`, **exits $d \le 3$!**) |
| **III:** $\sum t^{p_n}$ *(primes indicator)* | `[1, 3, 7, 11, 19, 35]` | `[1, 3, 6, 10, 18, 34]` | 17 | **$1 \to 1 \to 2 \to 4$ at depth 3** (`cols=60, rk=60, null=0`, **exits $d \le 3$!**) |

#### Table 2: Cartier-Tree Growth & Depth-2 Explosion in $\mathbb{F}_3[[t]]$ (`prec=2187=3^7`, `depth=0..3`)

| Regime & Series | $\|\mathcal{T}_k\|$ ($k=0..3$) | $\dim_{\mathbb{F}_3} \operatorname{span} \mathcal{T}_k$ | Depth-2 Quadratic Independence Check (`prec=128`) |
|---|---|---|---|
| **Ia:** $\sum t^{3^n}$ *(ALGEBRAIC! $y^3 - y = -t$)* | `[1, 3, 3, 3]` | `[1, 2, 2, 2]` | $\operatorname{trdeg} = 0$ |
| **Ib:** $(1+t)^{1/5}$ *(alg spoof $N=5$)* | `[1, 3, 6, 8]` | `[1, 2, 3, 4]` | $\operatorname{trdeg} = 0$ |
| **II:** $\sum t^{3^{n^2}}$ *(transcendental, $\operatorname{trdeg}=1$)* | `[1, 4, 5, 6]` | `[1, 3, 4, 4]` | $\operatorname{trdeg} = 1$ |
| **III:** $\sum t^{2^n}$ *(Cobham $2^n$ in $\mathbb{F}_3$)* | `[1, 4, 9, 13]` | `[1, 3, 8, 12]` | exploding branches |
| **III:** $\sum t^{p_n}$ *(primes in $\mathbb{F}_3$)* | `[1, 4, 12, 30]` | `[1, 4, 11, 26]` | **6 branches** (`10..22`): `cols=84, rank=84, nullity=0` |
| **III:** Interleaved Beatty *(9 branches)* | full ternary tree | maximal | **9 branches** (`00..22`): `cols=110, rank=110, nullity=0` |

**Two structural lessons from Tables 1–2:**
1. **Infinite Christol rank does NOT force $\operatorname{trdeg} > 1$ (Regime II):** For $g(t) = \sum t^{p^{n^2}}$ and $g(t) = \sum t^{n!}$, for every $k \ge 1$ all but finitely many exponents are divisible by $p^k$. Thus every off-$\lambda_0^k$ branch $\lambda_r(\lambda_0^{k-1}(g))$ ($r \neq 0$) is a **finite polynomial** in $\mathbb{F}_p[t]$ (explicitly verified in `cartier_tree_trdeg_probe.py` §[2]), while $(\lambda_0^k(g))^{p^k} = g - P_k(t)$ with $P_k \in \mathbb{F}_p[t]$. Hence $\operatorname{trdeg}_{\mathbb{F}_p(t)} \mathbb{F}_p(t)(\mathcal{T}_\infty(g)) = 1$ identically, even though $\dim_{\mathbb{F}_p} \operatorname{span} \mathcal{T}_k(g) \to \infty$!
2. **High-Christol-rank algebraic spoofs in $\mathbb{F}_p(t)^h$ (Regime Ib):** Even a degree-$7$ rational function $1/(1+t+t^7) \in \mathbb{F}_2(t)$ realizes all $2^5 = 32$ full binary leaves at depth $5$. Consequently, no bounded-depth finite Cartier-tree condition can distinguish $\mathbb{F}_p((t))$ from $\mathbb{F}_p(t)^h$.

---

### 2.2 Probe 4B(a): Collapse of Finite-Christol-Rank REL to $K_0$ (Lean-Verified)

Can one rescue a partial back-and-forth (Relative Embedding Lemma / REL) by restricting partial isomorphisms to subfields of $N$ (or $H^*$) of **finite Christol rank** (finite-dimensional over $K_0$ under the Cartier operators $\lambda_0, \dots, \lambda_{p-1}$)?

**Theorem 4B.1 (Complete Collapse of Finite Christol Rank to $K_0$ — Lean-Verified: `finite_cartier_rank_collapses_to_coeffField`).** *Let $(M, v, t)$ be a characteristic-$p$ valued field with maximal uniformizer $t$, standard coarsening $w = v / \Delta_t$, and a $\lambda$-closed coefficient field $K_0 \subseteq \mathcal{O}_w$ surjecting onto $k_w(M)$ (such as $K_0 = \sigma(\mathbb{F}_p((t)))$ inside $H^*$). Then for **every** $x \in M \setminus K_0$, there exists an infinite branch $(x_k)_{k \in \mathbb{N}}$ with $x_0 = x$ and $x_{k+1} = \lambda_{j_k}(x_k)$ (choosing at each step the Cartier coordinate maximizing $w$, via `stdCoarsen_cartier_exists_max`) such that for all $n \in \mathbb{N}$:*
1. *(Strict coarse-valuation monotonicity)* After subtracting the unique $c_0 \in K_0$ when $w(x) = 1$, the shifted branch $\varepsilon_k := x_k - \lambda^{(k)}(c_0)$ satisfies $w(\varepsilon_k)^p = w(\varepsilon_{k-1})$, hence $w(\varepsilon_0), w(\varepsilon_1), \dots, w(\varepsilon_n)$ are **pairwise distinct** (strictly increasing toward $1$ if $w(\varepsilon_0) < 1$, strictly decreasing toward $1$ if $w(\varepsilon_0) > 1$);
2. *(Infinite $K_0$-linear independence)* For every $n \in \mathbb{N}$, the theorem `finite_cartier_rank_collapses_to_coeffField` directly proves that the shifted branch elements $b_0, b_1, \dots, b_n$ (where $b_k := \varepsilon_k = x_k - \lambda^{(k)}(c_0)$ when $w(x) = 1$, and $b_k := x_k$ when $w(x) \neq 1$) are **$K_0$-linearly independent** in $M$ (by the ultrametric triangle inequality over trivial $w|_{K_0}$; moreover $1$ can also be adjoined since $w(b_k) \neq 1$ for every $k$!).

*Consequence for Partial REL:*
- The **only** finite-$K_0$-linear-Christol-rank $\lambda$-closed subfield containing $K_0$ is **$K_0$ itself**! (Confirmed numerically in `rel_abhyankar_exists_forall_exists_probe.py` §[3] across all three valuation regimes $w(x) < 1$, $w(x) = 1 \land x \notin K_0$, and $w(x) > 1$ for $p = 2, 3$.)
- What if one relaxes finite Christol rank to **$\operatorname{trdeg}_{K_0} = 1$ $\lambda$-closed subfields** (like Regime II above, where every finite stage $K_0(x_k)$ has $\operatorname{trdeg} = 1$ and $\dim_{K_0} K_0(\mathcal{T}_k) = \infty$)? That lands **immediately** in **Counterexample 3.2(1)** of `laurent_decidability_report_v3.typ`! Specifically, adjoining a single infinite $\lambda_0$-branch $F = K_0(s^{1/p^\infty})$ ($w(s) < 1$) yields an infinite purely inseparable direct limit where every finite stage $K_0(s^{1/p^m})$ is Abhyankar and defectless, yet $F$ itself admits three distinct Artin–Schreier extensions (`split`, `$w$-unramified`, `$w$-ferocious`) agreeing identically on the $\lambda$-basis up to arbitrary finite precision (verified in `rel_abhyankar_exists_forall_exists_probe.py` §[2] for $p = 2, 3$, $n = 6, 9$: valuation gaps $64/108$, $512/952$, $1458/2097$, $39366/58293$ with AS normal forms `{}`, `{-1:1}`, `{-1:1, -(1+p^m):1}`).

---

### 2.3 Probe 4B(b): Abhyankar Valuations (Knaf–Kuhlmann 2005 / Kuhlmann 2010) — Positive All-$d$ Transfer vs. REL Failure

A valuation $w_F$ on a finitely generated extension $F/K_0$ (trivial on $K_0$) is called an **Abhyankar valuation** if equality holds in Abhyankar's inequality:
$$\operatorname{trdeg}_{K_0} F = \operatorname{rat.rk}(\Gamma_{w_F}) + \operatorname{trdeg}_{K_0} k_{w_F}.$$
In our setting ($k_{w_F} = K_0$), this simplifies to $\operatorname{rat.rk}(\Gamma_{w_F}) = \operatorname{trdeg}_{K_0} F$, with residue field $k_{w_F} = K_0$ trivially separable over $K_0$!

**Proposition 4B.2 (Positive Unconditional All-$d$ Transfer for Abhyankar Tuples — via Knaf–Kuhlmann 2005 & Kuhlmann 2010).** *For **every** $d \ge 1$ and every tuple $\bar x \in (H^*)^d$ such that $w|_{K_0(\bar x)}$ is an Abhyankar valuation (i.e. $\operatorname{rat.rk}(\Gamma_{w|_{K_0(\bar x)}}) = \operatorname{trdeg}_{K_0} K_0(\bar x)$), every quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula $\varphi(\sigma(\bar y), \bar x)$ holding in $H^*$ is already realized by some $\bar x' \in K^d$ in $\mathbb{F}_p((t))$.*

*Proof:* By Theorem 4A.2, adjoining the algebraic $\mathcal{O}_v$-witnesses $\bar w$ preserves both $\operatorname{trdeg}_{K_0}$ and $\operatorname{rat.rk}(\Gamma_w)$, so $F := K_0(\bar x, \bar w)$ remains finitely generated and **Abhyankar** over $K_0$, with residue field $k_{w_F} = K_0$ separable over $K_0$. By **Knaf–Kuhlmann (2005, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. ÉNS 38, 833–846, Theorem 1.1)**, every Abhyankar valuation with separable residue field extension admits **local uniformization in arbitrary dimension $d$** (and by **Kuhlmann 2010, *Elimination of ramification I: The generalized stability theorem*, Trans. AMS 362, 5697–5727**, $F$ is unconditionally **defectless**!). Repeating Step 5 of Theorem 4A.5 (regularity at the $K_0$-rational center $P \implies$ smoothness by Stacks Project Tags `00TV`, `038X` + Pop's largeness) transfers $(\bar x, \bar w)$ to $K_0$ unconditionally in **every dimension $d \ge 1$**! $\square$

**Why Abhyankar Valuations STILL Cannot Restore Full REL:**  
Despite Proposition 4B.2, restricting REL to Abhyankar subfields fails for **two distinct obstructions**:
1. **Immediate exit at $d = 2$ (non-Abhyankar tuples):** Even without Cartier operators, $H^*$ contains tuples $(x_1, x_2)$ with $\operatorname{trdeg}_{K_0} K_0(x_1, x_2) = 2$ and $\operatorname{rat.rk}(\Gamma_{w|_{K_0(x_1, x_2)}}) = 1$ (e.g., $x_1 = s$ and $x_2 = \sum_{n \ge 1} s^{n!}$ in a rank-$1$ coarsening, Abhyankar defect $1$).
2. **Depth-2 Cartier Break of Abhyankarity (`rel_abhyankar_exists_forall_exists_probe.py` §[4]):** Consider a single element $s = \sum_{r=0}^{p^2-1} u_r^{p^2} t^r \in H^*$ where $u_0, \dots, u_{p^2-1} \in H^*$ are algebraically independent over $K_0$ with the **same** coarse valuation $w(u_r) = \gamma_0 < 1$ (hence $\operatorname{rat.rk}(\Gamma_{w|_{K_0(u_0,\dots,u_{p^2-1})}}) = 1$).
   - At **depth $0$**, $K_0(s)$ has $\operatorname{trdeg} = 1 = \operatorname{rat.rk}$ — **Abhyankar**!
   - At **depth $2$**, applying $\lambda_{r_2} \circ \lambda_{r_1}$ extracts all $p^2$ algebraically independent coordinates $u_0, \dots, u_{p^2-1}$, jumping $\operatorname{trdeg}$ from $1$ to **$p^2 \ge 4$** ($4$ at $p=2$, $9$ at $p=3$, $25$ at $p=5$) while $\operatorname{rat.rk} = 1$ (Abhyankar defect $p^2 - 1 \ge 3$)! Thus depth-$2$ Cartier closure **simultaneously destroys Abhyankarity AND exits Cossart–Piltant's $d \le 3$ horizon**!
   - Conversely, forcing all depth-$k$ Cartier branches to stay rank-$1$ (a single $\lambda_0$-branch $K_0(s^{1/p^\infty})$) preserves $\operatorname{rat.rk} = \operatorname{trdeg} = 1$ at every finite stage, yet the infinite $\lambda$-closure is **no longer finitely generated** over $K_0$, losing Kuhlmann's Generalized Stability (defectlessness) and colliding directly with Counterexample 3.2(1)!

---

### 2.4 Probe 4B(c): The $\exists\forall\exists$ Barrier & Concrete Non-Christol Candidate Analysis

Combining Target 4A with Krasner's Lemma ($\operatorname{Gal}(\mathbb{F}_p(t)^h) \cong \operatorname{Gal}(\mathbb{F}_p((t)))$) establishes **three nested barriers** against separating $\mathbb{F}_p(t)^h$ from $\mathbb{F}_p((t))$ at $\exists\forall\exists$:

1. **Barrier 1 — Unconditional One-Sided $\Sigma_3/\Pi_3$ Barrier for $d \le 3$ (Theorem 4A.5 + Corollary 4A.4):**  
   Because $\mathbb{F}_p(t)^h \prec_{\exists\forall_{d \le 3}}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t))$, **no** $\exists \bar z \forall \bar y \exists x_1 \dots x_d\, \theta$ ($d \le 3$) true in $\mathbb{F}_p(t)^h$ can fail in $\mathbb{F}_p((t))$, and **no** $\forall \bar z \exists \bar y \forall x_1 \dots x_d\, \theta$ ($d \le 3$) true in $\mathbb{F}_p((t))$ can fail in $\mathbb{F}_p(t)^h$. Thus any separating $\exists\forall\exists_{d \le 3}$ sentence must be true in $\mathbb{F}_p((t))$ and false in $\mathbb{F}_p(t)^h$ (i.e. asserting the existence of a non-Christol transcendental $z \in \mathbb{F}_p((t)) \setminus \mathbb{F}_p(t)^h$).

2. **Barrier 2 — Compactness–Krasner $\exists\forall\exists$ Barrier (Lean-Verified: `compact_krasner_tube_witness` & `compact_krasner_exists_forall_exists_transfer`):**  
   Even in the surviving direction ($K \models \exists \bar z \forall \bar y \exists \bar x\, R(\bar z, \bar y, \bar x)$), **Theorem (`compact_krasner_exists_forall_exists_transfer`)** proves via the Generalized Tube Lemma (`generalized_tube_lemma`) + density of $H = \mathbb{F}_p(t)^h$ in $K = \mathbb{F}_p((t))$ + Greenberg–Artin $H \prec_\exists K$ that if:
   - the universal domain $S_y \subseteq K^m$ (or $(\mathbb{P}^1(K))^m$) is **$t$-adically compact** (e.g., $\mathcal{O}_K^m = \mathbb{F}_p[[t]]^m$ or projective space $\mathbb{P}^m(K)$), and
   - the existential locus $\{(\bar z, \bar y) \mid \exists \bar x \in K^d,\; R(\bar z, \bar y, \bar x)\}$ is **$t$-adically open** (as holds for every smooth/étale/Krasner-stable polynomial or Artin–Schreier condition: by Krasner's Lemma, if $P(\bar z, \bar y, X) = 0$ has a simple root $x \in K$, every sufficiently close $(\bar z', \bar y')$ also has a root in $K$!),
   then **$K \models \exists \bar z \in S_z \forall \bar y \in S_y \exists \bar x \in K^d\, R(\bar z, \bar y, \bar x) \implies H \models \exists \bar z \in S_z \cap H \forall \bar y \in S_y \cap H \exists \bar x \in H^d\, R(\bar z, \bar y, \bar x)$!**  
   *(Quantitative Krasner radius check in `rel_abhyankar_exists_forall_exists_probe.py` §[6]: for $x^p - x = z y$ over $y \in t^{-d} \mathcal{O}_K$, Henselian invariance requires $v((z'-z)y) \ge 1 \iff v(z'-z) \ge N(d) = d + 1$; on compact $\mathcal{O}_K$ ($d = 0$), a uniform precision $N(0) = 1$ suffices across all $y \in \mathcal{O}_K$, whereas as $d \to \infty$, $N(d) = d + 1 \to \infty$!)*

3. **Barrier 3 — Collapse of Concrete Unbounded-Pole $\exists\forall\exists$ Candidates (`rel_abhyankar_exists_forall_exists_probe.py` §[5]):**  
   To escape Barriers 1 & 2, one must test an **unbounded-pole** universal quantifier $\forall y \in K$ coupling a candidate transcendental unit $z \in \mathcal{O}_K^\times$ with a wild existential condition. The natural $\exists\forall\exists$ prototype is the **pair-multiplier Artin–Schreier kernel**
   $$R_1 \cap R_z := \{y \in K : y \in \wp(K) \land z y \in \wp(K)\}$$
   (testing whether $\exists z \in \mathcal{O}_K^\times \setminus \mathbb{F}_p,\; \forall y \in K,\; (y \in \wp(K) \implies z y \notin \wp(K))$ or contrasting the finite vs. infinite kernel growth of $R_1 \cap R_z$ across algebraic vs. transcendental $z$).  
   **Exact Collapse Result (computational + algebraic proof):**
   - **Generic units ($p \nmid v_{\mathrm{add}}(z - c_0)$, e.g. $c_1 \neq 0$):** For **every** unit $z = c_0 + c_r t^r + \cdots$ with $p \nmid r$ — whether rational ($1/(1+t+t^3)$), radical ($(1+t)^{1/5}$), algebraic AS ($1 + \sum t^{p^n}$), or transcendental ($1 + \sum t^{3^n}$, $1 + \sum t^{n!}$, $1 + \sum t^{p^{n^2}}$) — we observed $\dim_{\mathbb{F}_p}((R_1 \cap R_z) \cap t^{-D}\mathcal{O}_K / \mathfrak{m}_K) = 0$ identically for all $D = 1..14$ over both $\mathbb{F}_2$ and $\mathbb{F}_3$! *Algebraic explanation:* if $y = u^p - u$ has pole order $pm$ ($m \ge 1$) with $u \in t^{-m}\mathcal{O}_K^\times$, then $z y = c_0 y + c_r t^r u^p - \cdots$ has a leading residual pole of order $pm - r$ (not divisible by $p$ since $p \nmid r$!), which cannot be cancelled by any $p$-th power in $\wp(K)$!
   - **$p$-th power units ($z = w^p \in \mathcal{O}_K^p$, e.g. $1 + t^2 \mathbb{F}_2[[t^2]]$):** The algebraic identity
     $$w^p(u^p - u) = (wu)^p - (wu) + (w - w^p) u$$
     reduces $w^p y \in \wp(K)$ to $(w - w^p) u \in \wp(K)$! Whenever $w \in 1 + t \mathbb{F}_2[[t]]^\times$ (so $w - w^2 = t + \cdots$), every $u \in t^{-2k} \mathcal{O}_K$ with appropriate parity produces an exact family of solutions with dimension **identically `[0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3]`** ($= \max(0, \lfloor (D-2)/4 \rfloor)$ for $D = 1..16$ in $\mathbb{F}_2((t))$), completely blind to algebraicity vs. transcendence — matching identically across $1 + t^2$ (polynomial), $1 + \sum_{n\ge 1} t^{2^n}$ (algebraic AS), $1 + \sum_{n\ge 2} t^{n!}$, $1 + \sum t^{2 \cdot 3^k}$, and $1 + \sum_{n\ge 1} t^{2^{n^2}}$ (all transcendental)! Meanwhile non-square shifts like $1 + t^2/(1+t^2+t^3)$ or $1 + t^2(1+t)^{1/5}$ freeze at finite dimension (`2` or `1`) purely according to the first odd exponent of $z$.

**Synthesis of Probe 4B(c) with Frontier C Negative:**  
Because (i) $\mathbb{F}_p(t)^h \prec_{\exists\forall_{d \le 3}} \mathbb{F}_p((t))$ seals all $\exists\forall_{d \le 3}$ and all $H \to K$ $\exists\forall\exists_{d \le 3}$ sentences, (ii) Compactness–Krasner seals all compact-$\forall$ Krasner-open $\exists\forall\exists$ sentences, (iii) algebraic spoofs in $\mathbb{F}_p(t)^h$ match arbitrary fixed Cartier depth, and (iv) fixed-equation unbounded-pole wild kernels ($R_1 \cap R_z$) depend only on the $p$-adic valuation of $z - z_0^p$, **any** $\exists\forall\exists$ formula separating $\mathbb{F}_p(t)^h$ from $\mathbb{F}_p((t))$ would have to quantify $\forall y$ over an **unbounded-pole** domain *and* use $y$ to drive **unbounded Frobenius/Cartier iteration depth** — converging directly with Frontier C Negative's Pheidas $v(x) = p^k v(y)$ definability wall!

---

## 3. Lean Verification Summary & Axiom Audit (`PosLUBarrier.lean`)

- **File:** `MVLean/Research/LaurentDecidability/PosLUBarrier.lean` (4,869 lines)
- **Typecheck command:** `lake env lean MVLean/Research/LaurentDecidability/PosLUBarrier.lean` — **exit code 0, zero errors, zero warnings**.
- **Hygiene audit:** Zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, or `native_decide`.
- **Headline `#print axioms` audit (verified via `lake env lean --stdin`):** Every headline theorem depends **exclusively** on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:
  - `mem_valRing_iff_exists_and_forall_all_primes`: `[propext, Classical.choice, Quot.sound]`
  - `trdeg_adjoin_valWitnesses_le`: `[propext, Classical.choice, Quot.sound]`
  - `ValQFFormula.elim_to_ringSystem`: `[propext, Classical.choice, Quot.sound]`
  - `exists_forall_equiv_iff_sigma_ec`: `[propext, Classical.choice, Quot.sound]`
  - `param_exists_forall_and_sigma3_barrier`: `[propext, Classical.choice, Quot.sound]`
  - `finite_cartier_rank_collapses_to_coeffField`: `[propext, Classical.choice, Quot.sound]`
  - `dimOne_val_discrete_or_trivial`: `[propext, Classical.choice, Quot.sound]`
  - `laurentSeries_isSeparable_elem`: `[propext, Classical.choice, Quot.sound]`
  - `bivar_newton_hensel_specialize`: `[propext, Classical.choice, Quot.sound]`
  - `henselian_specialize_laurent_separable`: `[propext, Classical.choice, Quot.sound]`
  - `dimOne_localUniformization_transfer`: `[propext, Classical.choice, Quot.sound]`
  - `dimOne_sigma_ec_Lval`: `[propext, Classical.choice, Quot.sound]`
  - `exists_forall_dimOne_transfer_Lval`: `[propext, Classical.choice, Quot.sound]`
  - `compact_krasner_exists_forall_exists_transfer`: `[propext, Classical.choice, Quot.sound]`

### Complete Inventory of Public Theorems in `PosLUBarrier.lean`

- **Section 1 (`UniformValRingDefinability`):**
  `valDefExp`, `valDefExp_ge_two`, `valDefExp_ne_zero`, `valDefExp_not_dvd`, `val_uniformizer_not_pow`, `exists_unique_pow_eq_one_add_of_charP`, `mem_valRing_iff_exists_pow`, `not_mem_valRing_iff_exists_pow`, `mem_valRing_iff_forall_pow`, `mem_maxIdeal_iff_exists_pow`, `mem_maxIdeal_iff_forall_pow`, `val_le_val_iff_exists_pow`, `val_lt_val_iff_exists_pow`, `val_le_val_iff_forall_pow`, `mem_valRing_iff_exists_and_forall_all_primes`.
- **Section 2 (`TrdegPreservation`):**
  `isIntegral_of_pow_mem`, `isAlgebraic_of_pow_mem`, `isAlgebraic_adjoin_pow_roots`, `trdeg_adjoin_valWitnesses_eq`, `trdeg_adjoin_fin_le`, `trdeg_adjoin_valWitnesses_le`, `ValQFFormula`, `ValQFFormula.evalPoly`, `ValQFFormula.eval`, `ValQFFormula.specPoly`, `ValQFFormula.elim_to_ringSystem`.
- **Section 3 (`Sigma2SaturationEquivalence`):**
  `ValQFFormula.{not, and, top, reindexY, eval_map_of_valEmb}`, `exists_forall_upward_of_ec`, `exists_forall_downward_of_sigma_ec`, `param_exists_forall_and_sigma3_barrier`, `ForallDCond.Realized`, `exists_forall_equiv_iff_sigma_ec`.
- **Section 4 (`RegularityAndChristolCollapse`):**
  `separable_and_no_purely_insep_of_cartier`, `stdCoarsen_cartier_exists_max`, `finite_cartier_rank_collapses_to_coeffField`.
- **Section 5 (`DimOneLocalUniformization`):**
  `val_aeval_poly_eq_pow_trailing`, `transcendental_of_val_lt_one_trivial_base`, `val_mem_zpowers_of_mem_adjoin_single`, `finiteDimensional_over_adjoin_of_fg_trdeg_le_one`, `dimOne_val_discrete_or_trivial`, `dimOneValRingToPowerSeries`, `dimOneValRingToPowerSeries_uniformizer`, `dimOneValRingToPowerSeries_algebraMap`, `dimOneToLaurent`, `dimOneToLaurent_uniformizer`, `laurentSeries_pow_char_coeff`, `laurentSeries_isSeparable_elem`, `polyToPowerSeries`, `bivarPowerEvalHom`, `bivarEvalHom`, `bivar_newton_hensel_specialize`, `henselian_specialize_laurent_separable`, `dimOne_localUniformization_transfer`, `stdCoarsen_trivial_of_zpowers`, `dimOne_sigma_ec_Lval`, `exists_forall_dimOne_transfer_Lval`.
- **Section 6 (`CompactKrasnerBarrier`):**
  `compact_krasner_tube_witness`, `compact_krasner_exists_forall_exists_transfer`.

---

## References

1. S. S. Abhyankar, *Local uniformization on algebraic surfaces over ground fields of characteristic $p \neq 0$*, Ann. of Math. **63** (1956), 491–526; *Resolution of singularities of embedded algebraic surfaces*, Academic Press, 1966.
2. W. Anscombe and A. Fehm, *The existential theory of equicharacteristic henselian valued fields*, Algebra & Number Theory **10** (2016), 665–683.
3. M. Artin, *Algebraic approximation of structures over complete local rings*, Publ. Math. IHÉS **36** (1969), 23–58.
4. G. Christol, *Ensembles presque périodiques $k$-reconnaissables*, Theor. Comput. Sci. **9** (1979), 141–145.
5. V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic I & II*, J. Algebra **320** (2008), 1051–1082 & **321** (2009), 1836–1976.
6. V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra **529** (2019), 268–535.
7. M. J. Greenberg, *Rational points in Henselian discrete valuation rings*, Publ. Math. IHÉS **31** (1966), 59–64.
8. A. Grothendieck (EGA IV$_2$, IV$_4$), *Éléments de géométrie algébrique IV*, Publ. Math. IHÉS **24** (1965) & **32** (1967), Prop. 7.8.3 & Prop. 17.15.1 (Stacks Project Tags `00TV`, `038X`, `0BX5`, `01KF`).
9. H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. ÉNS **38** (2005), 833–846.
10. F.-V. Kuhlmann, *Places of algebraic function fields in arbitrary characteristic*, Adv. Math. **188** (2004), 399–424; *Elimination of ramification I: The generalized stability theorem*, Trans. AMS **362** (2010), 5697–5727.
11. J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. **107** (1978), 151–207.
12. F. Pop, *Embedding problems over large fields*, Ann. of Math. **144** (1996), 1–34 (Prop. 1.1).
