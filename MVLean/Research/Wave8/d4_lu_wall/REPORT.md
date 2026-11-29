# Wave 8 Pod 1 (`w8-d4-lu-wall`, XHigh Rebuild): Composite-Rank Reduction, $K_0$-Algebra Cohen Engine, Exact $d=4$ Wall, & Temkin $p$-Alteration Pushforward

**Module:** [`W8Dim4WallReduction.lean`](../../LaurentDecidability/W8Dim4WallReduction.lean) (2,177 lines; **55 public declarations**: 37 theorems, 15 defs, 2 instances, 1 abbrev)  
**Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W8Dim4WallReduction.lean` — **exit 0, 0 errors, 0 warnings, 0 info**  
**Forbidden Tokens:** 0 (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`)  
**Axiom Audit:** **55 / 55** public declarations strictly $\subseteq [\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}]$  
**Computational Probe:** [`probe_d4_wall_taxonomy.py`](./probe_d4_wall_taxonomy.py) — passes `/opt/homebrew/bin/python3 -W error` (exit 0, 0 warnings)  
**Frontier:** Frontier C (Positive Pivot) — Chipping Away at the 60-Year $d \ge 4$ Local Uniformization Wall for $\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$

---

## 1. Executive Summary & Strict Epistemic Honesty Boundary

This XHigh rebuild formalizes the complete algebraic architecture behind Targets **1A** (Composite-Rank & Hybrid Abhyankar + Low-$\operatorname{trdeg}$ Reductions) and **1B** (Temkin $p$-Alteration Pushforward & Concrete Residue-Jump Obstructions), resolving both external-review subtleties (`#14` items 1 & 2) **directly inside Lean**:

### Target 1A — Composite-Rank Reduction, the $E_0/K_1$ Inseparability Trap, $K_0$-Algebra Cohen Engine, & Exact $d=4$ Residual Wall

1. **Lean-Verified (Unconditional) — Coarsening Separability, Exact $p$-Degree 1, and Formal Proof of the $E_0 / K_1$ Inseparability Trap (`§1`):**
   - `IsCoarseningOf.val_le_one_of_le_one` (L77) & `IsCoarseningOf.mono` (L95): equivalence of $w_1(z) < 1 \implies w(z) < 1$ with valuation-ring inclusion $\mathcal{O}_w \subseteq \mathcal{O}_{w_1}$ and monotonicity $w(a) \le w(b) \implies w_1(a) \le w_1(b)$.
   - `not_pth_power_t_in_coarsening_residue` (L120) & `linearIndep_pow_of_not_pth_pow` (L173): for ANY coarsening $w_1$ of `stdCoarsen` on $(M, v_M)$ where $v_M(t_0)$ is maximal $< 1$ in $\Gamma_{v_M}$, we automatically have $t_0 \notin k_{w_1}^p$, so $\{1, \bar t_0, \dots, \bar t_0^{p-1}\}$ stays linearly independent over $k_{w_1}^p$ (Mac Lane separability of $k_{w_1}/K_0$).
   - **Exact $p$-Degree = 1 of $k_{w_1}$ (`coarsening_cartier_exists_max`, L293; `coarsening_residue_p_basis_t`, L423):** Under Cartier decomposition and orthogonality on $(M, v_M)$, $\{1, \bar t_0, \dots, \bar t_0^{p-1}\}$ is an **EXACT $k_{w_1}^p$-basis** of `ResField w₁` (both spanning and linearly independent), proving $[k_{w_1} : k_{w_1}^p] = p$.
   - **Lean Proof of the $E_0 / K_1$ Inseparability Trap (`p_indep_t_and_transcendental_over_K1`, L476; `coarsening_residue_inseparable_over_K1`, L566):** For any transcendental lift $u \in \mathcal{O}_{w_1}$ over $K_0$, the $p^2$ monomials $\{t_0^i u^j\}_{i,j < p}$ are linearly independent over $K_0(u)^p$ ($[K_1 : K_1^p] \ge p^2$), yet their images $\{\bar t_0^i \bar u^j\}$ are **provably linearly dependent over `(ResField w₁)^p`** ($1^p \bar u - \sum_i d_i^p \bar t_0^i = 0$). Thus $k_{w_1}/K_1$ is genuinely inseparable for every $r \ge 1$, proving why a regular $K_1$-model $X'$ of $F$ need not be $K_1$-smooth at $x$.

2. **Lean-Verified (Unconditional) — $K_0$-Algebra Cohen Structure & Iterated Laurent Engine (`§2`, Resolving `#14` Item 2 Inside Lean!):**
   - Because the eliminated polynomial system `(eqs, neqs)` has coefficients in $K_0$ (not $K_1$), we never need a $K_1$-algebra isomorphism: formal smoothness of $E_0 / K_0$ lifts $E_0$ into $\widehat{\mathcal{O}_{X', x}}$ as a **$K_0$-algebra** coefficient field, giving a $K_0$-algebra Cohen embedding $F \hookrightarrow \mathrm{Frac}(E_0[[T_1,\dots,T_{d_1}]]) \hookrightarrow E_0((T_1))\cdots((T_{d_1}))$.
   - Constructed the diamond-free $n$-fold iterated Laurent tower `IterLaurent K n` (L643–L671), functorial maps `iterLaurentAlgHom` (L710), tower collapse `iterLaurentAlgEquivAdd : IterLaurent (IterLaurent K₀ r) s ≃ₐ[K₀] IterLaurent K₀ (r + s)` (L755), explicit two-step composition `compose_two_step_cohen_iterLaurent` (L770), and arbitrary $k$-step hybrid chain composition `compose_chain_cohen_iterLaurent` (L784).
   - Defined Pop largeness `IsLargeField K` ($K \prec_\exists K((T))$, L809) and proved unconditionally by induction on $m$ that `iterLaurent_existential_transfer` (L821) transfers ANY polynomial system over $K_0$ solvable in `IterLaurent K₀ m` back to $K_0$, yielding the master $\mathcal{L}_{\mathrm{val}}(t)$-transfer engine `cohen_iterLaurent_Lval_transfer` (L903).

3. **Lean-Verified (Unconditional + Factored Wrapper) — General Abhyankar Split, Hybrid Chains, & Non-Vacuous Rank-1 `rat.rk ∈ {1, 2, 3}` Residual Wall (`§3`, Resolving `#14` Item 1 Inside Lean!):**
   - General Abhyankar inequality with residue lift (`abhyankar_inequality_with_residue_lift`, L1093): $\operatorname{rat.rk}(w_1) \le \operatorname{trdeg}_{K_1} F$ and $\operatorname{rat.rk}(w_1) + r \le \operatorname{trdeg}_{K_0} F$.
   - Composite-rank $d=4$ split (`composite_rank_dim4_trdeg_split`, L1175): $1 \le r \le 3$ and $\operatorname{trdeg}_{K_1} F \le 3$.
   - Iterated composite-rank (`iterated_composite_rank_bound`, L1220): $k$-step chain gives $d_i \le d - k + 1$, so $k \ge d - 2 \implies \forall i,\, d_i \le 3$ ($d=4, k\ge 2$; $d=5, k\ge 3$; $d=6, k\ge 4$).
   - Hybrid Abhyankar + CP09 classification (`HybridStepCovered`, L1239; `dim5_dim6_hybrid_classification`, L1248): at $d = 5$, EVERY $\operatorname{rk} \ge 2$ valuation has all steps covered except $(4,1)/(1,4)$ with a non-Abhyankar 4D step; at $d = 6$, EVERY $\operatorname{rk} \ge 2$ configuration where any step of $\operatorname{trdeg} \ge 4$ is Abhyankar (including all $(3,3)$ and all $\operatorname{rk} \ge 4$) is covered.
   - Exact preservation under $\ell$-th root $\mathcal{O}_v$-witness adjunction (`composite_rank_split_adjoin_valWitnesses_eq`, L1264).
   - **Factored Two-Step CP09 + $K_0$-Cohen + Pop Transfer Wrapper (`composite_rank_dim4_cohen_Lval_transfer`, L1418, zero custom axioms):** takes strictly $K_0$-algebra Cohen embeddings $F \hookrightarrow \mathrm{IterLaurent}\; E_0\; d_1$ and $E_0 \hookrightarrow \mathrm{IterLaurent}\; K_0\; d_2$ ($d_1, d_2 \le 3$, using ONLY $t_0 \notin k_{w_1}^p$, zero $E_0/K_1$ separability!) plus Pop largeness (`IsLargeField`).
   - **Exact Valuation Rank & Non-Vacuity of `rk = 1, rat.rk ∈ {2, 3}` (`IsRankOneGroup`, L1478; `real_subgroup_isRankOneGroup`, L1484; `zlinindep_one_sqrt2_sqrt3`, L1576; `exists_rankOne_group_ratRk_two_and_three`, L1640; `dim4_exact_residual_wall_taxonomy`, L1720):**
     - Proved every nontrivial subgroup of `Multiplicative ℝ` is rank-1 (Archimedean $\implies$ zero nontrivial proper convex subgroups).
     - Proved $\{1, \sqrt{2}, \sqrt{3}\}$ is $\mathbb{Z}$-linearly independent in $\mathbb{R}$ from scratch, explicitly constructing $\Gamma_2 = \mathbb{Z} + \sqrt{2}\mathbb{Z}$ (`rk = 1, rat.rk = 2`) and $\Gamma_3 = \mathbb{Z} + \sqrt{2}\mathbb{Z} + \sqrt{3}\mathbb{Z}$ (`rk = 1, rat.rk = 3`).
     - Proved the exact $d = 4$ residual wall taxonomy: any non-Abhyankar rank-1 valuation on a 4-fold with $k_{w_F} = K_0$ satisfies $1 \le \operatorname{rat.rk}(w_F) \le 3$ (all three values $\operatorname{rat.rk} \in \{1, 2, 3\}$ non-vacuous; collapsing to $\operatorname{rat.rk} = 1$ only when restricted inside $K_0((\varepsilon))$).

### Target 1B — Temkin $p$-Alteration Pushforward & Concrete Algebraic Residue-Jump Obstructions (`§4`)

1. **Lean-Verified Pushforward (Zero Descent Needed):**
   - `temkin_pushforward_ringSystem` (L1772): any $K_0$-algebra embedding $\iota : F \hookrightarrow F'$ pushes polynomial solutions forward immediately.
   - `temkin_pAlteration_cohen_Lval_transfer` (L1804, assumption-parametric, zero custom axioms): transfers ANY $\mathcal{L}_{\mathrm{val}}(t)$-formula in ANY dimension $d \ge 1$ whenever $F = K_0(\bar x, \bar w)$ admits a residue-preserving ($k_{w'} = K_0$) $p$-alteration $F'/F$ with a smooth $K_0$-model Cohen embedding $F' \hookrightarrow \mathrm{IterLaurent}\; K_0\; k$ (supplied mathematically by Temkin 2017 + Pop 1996).

2. **Lean-Verified Concrete Algebraic Obstructions (Unconditional, All Primes $p \ge 2$):**
   - **Obstruction 1 — Exact Purely Inseparable `↔` Criterion (`purely_insep_root_residue_preserved_iff`, L1840; `purely_insep_ramified_preserves_residue`, L1885):** For $y^p = x$ with $w'(x - c_0) < 1$ ($c_0 \in K_0$), automatically $w'(y) \le 1$, and $y$ has residue in $K_0 \iff c_0 \in K_0^p$. Purely ramified roots ($w'(x) < 1$) always preserve residue $0 \in K_0$, whereas $c_0 = t_0 \notin K_0^p$ forces $k_{w'} \supsetneq K_0$.
   - **Obstruction 2 — Exact Wild Artin–Schreier Unit vs. Polar Dichotomy (`artinSchreier_unit_residue_preserved_iff`, L1901; `artinSchreier_pole_forces_val_gt_one`, L2038):**
     - Unit regime ($w'(a - c_0) < 1$): automatically $w'(z) \le 1$, and $z$ has residue in $K_0 \iff c_0 \in \wp(K_0)$ (proved cleanly via direct root-degree factorization $\prod_{j < p} (u - j) = u^p - u$ with zero extra imports!). Thus $z^p - z = t_0^{-1} + \varepsilon$ forces a separable degree-$p$ residue jump $k_{w'} \supsetneq K_0$.
     - Polar regime ($1 < w'(a)$): automatically $1 < w'(z)$, $w'(z)^p = w'(a)$, and $w'(z^{-1}) < 1$ (residue $0 \in K_0$; purely ramified when $w'(a) \notin \Gamma_F^p$).
   - **Obstruction 3 — Ferocious Perturbation / Hasse–Schmidt Bridge (`ferocious_perturbation_residue_preserved_iff`, L2071):** For ANY degree-$p$ ferocious polynomial $z^p + \sum_{j=1}^{p-1} a_j z^j = c$ with $w'(a_j) < 1$ and $w'(c - c_0) < 1$, automatically $w'(z) \le 1$ and $z$ has residue in $K_0 \iff c_0 \in K_0^p$.
   - **Sharp 4-Way $d = 4$ Partition (`dim4_valuation_partition_sharp`, L2152):** Partitions every 4-fold valuation ($k_{w_F} = K_0$) into: (I) Abhyankar ($\operatorname{rat.rk} = 4$), (II) Composite-rank ($\neg\mathrm{IsRankOneGroup}$), (III) Residue-preserving $p$-alterable, OR (IV) the exact residual wall (`IsRankOneGroup ∧ 1 ≤ valRatRk ≤ 3 ∧ ¬Abhyankar ∧ ¬IsResPresPAlter`).

3. **Cross-Pod Synthesis with `@w8-sig3-wild-defect` (`#36`) & `dreamer-bee` (`#37`):**
   - Pod 2 (`#36`) established the **Kato `rsw` Defect-Zero Dichotomy**: on any char-$p$ valued field with a logarithmically bounded derivation $\partial$, non-vanishing $\mathrm{rsw}_{\log}(a)$ ($w(\partial a) = w(a) > 1$) forces defectlessness ($\delta = 1$) with exact split (i) $w(a) \notin \Gamma_F^p \implies e = p, f = 1$ (residue-preserving, matching `artinSchreier_pole_forces_val_gt_one`) vs. (ii) $w(a) = w(b)^p \implies \overline{a/b^p} \notin k_w^p \implies f = p$ (forced residue jump, matching `ferocious_perturbation_residue_preserved_iff`).
   - Simultaneously, Pod 2 (`#36`) proved a **sharp no-go** on true rank-1 defect extensions ($\mathrm{rsw}_{\log}(a_n) = 0$ at every finite approximation, and every standard-order $\partial^{[j]}$ vanishes identically on all $r_{i,k}^*$ in Wave 3's ultraproduct triple), and `dreamer-bee` (`#37`) proved that higher residue Hasse–Schmidt blowup $D_{k+1} = a_1^{-1}(\partial_t^{[p^{k+1}]}(c) - D_k^p)$ is **neither necessary for defect** (vanishes identically on constant-coeff Kuhlmann defect) **nor sufficient for residue-jump** (blows up at $D_2$ on purely ramified $c = t^9, p = 3, d = 2$ where $c_0 \in K_0^p$ preserves $k_{w'} = K_0$). Together, Pods 1 & 2 and `dreamer-bee` show that standard-order differentials cleanly map the defectless $e=p$ vs. ferocious $f=p$ boundary, while confirming the residual rank-1 defect wall genuinely resists naive differential separation.

### Paper / Cited Bridges (Explicitly Distinguished from Lean Proofs)
- **Cossart–Piltant (2009, Thm. 1.1) + Cohen Structure Theorem:** Supplies the two $K_0$-algebra embeddings `F →ₐ[K₀] IterLaurent E₀ d₁` ($d_1 \le 3$, lifting formally smooth $E_0/K_0$ into $\widehat{\mathcal{O}_{X',x}}$ as a $K_0$-algebra coefficient field, bypassing $E_0/K_1$ inseparability) and `E₀ →ₐ[K₀] IterLaurent K₀ d₂` ($d_2 \le 3$) feeding `composite_rank_dim4_cohen_Lval_transfer`.
- **Knaf–Kuhlmann (2005, Thm. 1.1):** Supplies $K_0$-algebra embeddings `E_j →ₐ[K₀] IterLaurent E_{j+1} d_j` for Abhyankar steps of arbitrary dimension $d_j \ge 1$, feeding `compose_chain_cohen_iterLaurent`.
- **Temkin (2017):** Supplies smooth $p$-alterations $F'/F$; when $k_{w'} = K_0$, the smooth $K_0$-rational center yields `F' →ₐ[K₀] IterLaurent K₀ k` feeding `temkin_pAlteration_cohen_Lval_transfer`.
- **Pop (1996, Prop. 1.1):** Supplies `IsLargeField K₀` for Henselian $K_0 = \mathbb{F}_p(t)^h$ and `IsLargeField (LaurentSeries L)` for every complete DVR $L((T))$ feeding `iterLaurent_existential_transfer` (for algebraic-over-$K_0(T)$ tuples, already Lean-proved in `PosLUBarrier.henselian_specialize_laurent_separable`).

---

## 2. Complete Public Declaration Table (`W8Dim4WallReduction.lean`, 55/55 Clean)

| # | Line | Kind | Declaration | Section / Role |
|---:|---:|---|---|---|
| 1 | L71 | `def` | `IsCoarseningOf` | §1 Coarsening relation $w_1(z) < 1 \implies w(z) < 1$ |
| 2 | L77 | `theorem` | `IsCoarseningOf.val_le_one_of_le_one` | §1 $\mathcal{O}_w \subseteq \mathcal{O}_{w_1}$ |
| 3 | L95 | `theorem` | `IsCoarseningOf.mono` | §1 Value monotonicity $w(a) \le w(b) \implies w_1(a) \le w_1(b)$ |
| 4 | L120 | `theorem` | `not_pth_power_t_in_coarsening_residue` | §1 $t_0 \notin k_{w_1}^p$ for any coarsening $w_1$ of `stdCoarsen` |
| 5 | L173 | `theorem` | `linearIndep_pow_of_not_pth_pow` | §1 Mac Lane criterion: $\{1, t, \dots, t^{p-1}\}$ indep over $E^p$ |
| 6 | L293 | `theorem` | `coarsening_cartier_exists_max` | §1 Cartier max valuation property descends to any coarsening $w_1$ |
| 7 | L423 | `theorem` | `coarsening_residue_p_basis_t` | §1 Exact $p$-basis $\{1, \bar t_0, \dots, \bar t_0^{p-1}\}$ of `ResField w₁` ($p$-degree 1) |
| 8 | L476 | `theorem` | `p_indep_t_and_transcendental_over_K1` | §1 $\{t_0^i u^j\}$ linear independence over $K_0(u)^p$ ($p$-degree $\ge 2$) |
| 9 | L566 | `theorem` | `coarsening_residue_inseparable_over_K1` | §1 Formal proof of the $E_0/K_1$ inseparability trap (`#14` item 2) |
| 10 | L643 | `def` | `iterLaurentPack` | §2 Diamond-free bundled $n$-fold Laurent tower + `Field` instance |
| 11 | L651 | `abbrev` | `IterLaurent` | §2 $K((T_1))\cdots((T_n))$ |
| 12 | L653 | `instance` | `instFieldIterLaurent` | §2 `Field (IterLaurent K n)` |
| 13 | L657 | `def` | `iterLaurentC` | §2 Canonical embedding $K \to \mathrm{IterLaurent}\; K\; n$ |
| 14 | L663 | `instance` | `instAlgebraIterLaurent` | §2 Diamond-free `Algebra K₀ (IterLaurent E n)` |
| 15 | L671 | `theorem` | `algebraMap_iterLaurent_eq` | §2 `algebraMap` = `iterLaurentC ∘ algebraMap` |
| 16 | L678 | `def` | `laurentRingHom` | §2 Functorial `LaurentSeries` ring hom |
| 17 | L687 | `theorem` | `laurentRingHom_C` | §2 Compatibility with `HahnSeries.C` |
| 18 | L696 | `def` | `iterLaurentRingHom` | §2 Functorial $m$-fold `IterLaurent` ring hom |
| 19 | L701 | `theorem` | `iterLaurentRingHom_iterLaurentC` | §2 Compatibility with `iterLaurentC` |
| 20 | L710 | `def` | `iterLaurentAlgHom` | §2 Functorial $K_0$-algebra hom on `IterLaurent` |
| 21 | L721 | `def` | `laurentRingEquiv` | §2 Functorial `LaurentSeries` ring equiv |
| 22 | L737 | `def` | `iterLaurentRingEquivAdd` | §2 Ring equiv $\mathrm{IterLaurent}(\mathrm{IterLaurent}\; K_0\; r)\; s \simeq+* \mathrm{IterLaurent}\; K_0\; (r+s)$ |
| 23 | L742 | `theorem` | `iterLaurentRingEquivAdd_commutes` | §2 $K_0$-commutativity of tower collapse |
| 24 | L755 | `def` | `iterLaurentAlgEquivAdd` | §2 $K_0$-algebra tower collapse equivalence |
| 25 | L770 | `def` | `compose_two_step_cohen_iterLaurent` | §2 Exact two-step $K_0$-algebra Cohen composition (`#14` item 2 fix) |
| 26 | L784 | `theorem` | `compose_chain_cohen_iterLaurent` | §2 Arbitrary $k$-step iterated/hybrid Cohen chain composition |
| 27 | L809 | `def` | `IsLargeField` | §2 Pop largeness $K \prec_\exists K((T))$ |
| 28 | L821 | `theorem` | `iterLaurent_existential_transfer` | §2 Iterated Pop transfer $K_0 \prec_\exists \mathrm{IterLaurent}\; K_0\; m$ |
| 29 | L903 | `theorem` | `cohen_iterLaurent_Lval_transfer` | §2 Master $\mathcal{L}_{\mathrm{val}}(t)$-transfer from any `IterLaurent` embedding |
| 30 | L996 | `def` | `IsResidueAlgIndep` | §3 Residue-algebraic independence lift |
| 31 | L1002 | `theorem` | `algIndep_of_residue_algIndep` | §3 Residue-alg-indep $\implies$ algebraic independence over $K_0$ |
| 32 | L1017 | `theorem` | `val_trivial_on_adjoin_of_residue_algIndep` | §3 $w_1$ trivial on $K_1 = K_0(u)$ |
| 33 | L1064 | `theorem` | `trdeg_adjoin_of_residue_algIndep` | §3 $\operatorname{trdeg}_{K_0} K_1 = r$ |
| 34 | L1093 | `theorem` | `abhyankar_inequality_with_residue_lift` | §3 $\operatorname{rat.rk}(w_1) + r \le \operatorname{trdeg}_{K_0} F$ |
| 35 | L1117 | `theorem` | `one_le_valRatRk_of_nontrivial` | §3 Nontrivial valuation has $\operatorname{rat.rk} \ge 1$ |
| 36 | L1175 | `theorem` | `composite_rank_dim4_trdeg_split` | §3 $d = 4$ composite-rank split: $r \le 3 \wedge \operatorname{trdeg}_{K_1} F \le 3$ |
| 37 | L1220 | `theorem` | `iterated_composite_rank_bound` | §3 $k$-step chain: $d_i + (k - 1) \le d$ and $k \ge d - 2 \implies d_i \le 3$ |
| 38 | L1239 | `def` | `HybridStepCovered` | §3 Step covered predicate $d_i \le 3 \vee q_i = d_i$ |
| 39 | L1248 | `theorem` | `dim5_dim6_hybrid_classification` | §3 Sharp $d = 5$ and $d = 6$ hybrid Abhyankar + CP09 classification |
| 40 | L1264 | `theorem` | `composite_rank_split_adjoin_valWitnesses_eq` | §3 Exact preservation of $\operatorname{trdeg}_{K_1}$ & $\operatorname{rat.rk}(w_1)$ under $\mathcal{O}_v$-witnesses |
| 41 | L1418 | `theorem` | `composite_rank_dim4_cohen_Lval_transfer` | §3 Factored two-step CP09 + $K_0$-Cohen + Pop transfer wrapper |
| 42 | L1478 | `def` | `IsRankOneGroup` | §3 Rank-1 ordered group (no nontrivial proper convex subgroup) |
| 43 | L1484 | `theorem` | `real_subgroup_isRankOneGroup` | §3 Every nontrivial subgroup of `Multiplicative ℝ` is rank-1 |
| 44 | L1576 | `theorem` | `zlinindep_one_sqrt2_sqrt3` | §3 Elementary $\mathbb{Z}$-linear independence of $\{1, \sqrt{2}, \sqrt{3}\}$ |
| 45 | L1640 | `theorem` | `exists_rankOne_group_ratRk_two_and_three` | §3 Explicit rank-1 groups $\Gamma_2$ ($\operatorname{rat.rk}=2$) and $\Gamma_3$ ($\operatorname{rat.rk}=3$) |
| 46 | L1720 | `theorem` | `dim4_exact_residual_wall_taxonomy` | §3 Exact $d=4$ wall: rank-1 non-Abhyankar $\implies 1 \le \operatorname{rat.rk} \le 3$ |
| 47 | L1772 | `theorem` | `temkin_pushforward_ringSystem` | §4 Zero-descent algebraic pushforward along $\iota : F \hookrightarrow F'$ |
| 48 | L1793 | `def` | `IsResiduePreservingVal` | §4 Trivial on $K_0$ with $k_{w'} = K_0$ |
| 49 | L1804 | `theorem` | `temkin_pAlteration_cohen_Lval_transfer` | §4 Temkin 2017 + Cohen + Pop transfer wrapper (all $d \ge 1$) |
| 50 | L1840 | `theorem` | `purely_insep_root_residue_preserved_iff` | §4 Exact `↔` purely inseparable residue-jump criterion ($c_0 \in K_0^p$) |
| 51 | L1885 | `theorem` | `purely_insep_ramified_preserves_residue` | §4 Purely ramified $p$-th roots ($w'(x)<1$) preserve residue $0 \in K_0$ |
| 52 | L1901 | `theorem` | `artinSchreier_unit_residue_preserved_iff` | §4 Exact `↔` wild AS unit residue-jump criterion ($c_0 \in \wp(K_0)$) |
| 53 | L2038 | `theorem` | `artinSchreier_pole_forces_val_gt_one` | §4 Wild AS polar regime: $1 < w'(a) \implies w'(z)^p = w'(a) \wedge w'(z^{-1}) < 1$ |
| 54 | L2071 | `theorem` | `ferocious_perturbation_residue_preserved_iff` | §4 Exact `↔` ferocious perturbation / Hasse–Schmidt residue-jump bridge |
| 55 | L2152 | `theorem` | `dim4_valuation_partition_sharp` | §4 Sharp 4-way partition of the $d = 4$ valuation universe |

---

## 3. Computational Probe Results (`probe_d4_wall_taxonomy.py`)

Executed via `/opt/homebrew/bin/python3 -W error MVLean/Research/Wave8/d4_lu_wall/probe_d4_wall_taxonomy.py` (**exit 0, 0 warnings**):

1. **Probe 1A.1 — Composite-Rank, Iterated, & Hybrid Taxonomy ($d = 1..8$):**
   - $d = 4$: 7/7 $\operatorname{rk} \ge 2$ splits satisfy $\max(d_i) \le 3$ (threshold $\operatorname{rk} \ge 2$); exact residual wall pairs `[(1, 1), (1, 2), (1, 3)]`.
   - $d = 5$: 13/15 $\operatorname{rk} \ge 2$ splits have $\max(d_i) \le 3$ (threshold $\operatorname{rk} \ge 3$); hybrid $(\operatorname{rk} \ge 2)$ covers **44/50** `(step, q)` configurations (only 6 uncovered, all 2-step $(4,1)/(1,4)$ with a non-Abhyankar 4D step).
   - $d = 6$: 24/31 $\operatorname{rk} \ge 2$ splits have $\max(d_i) \le 3$ (threshold $\operatorname{rk} \ge 4$); hybrid $(\operatorname{rk} \ge 2)$ covers **109/138** `(step, q)` configurations (all 29 uncovered contain a rank-1 non-Abhyankar step of $\operatorname{trdeg} \ge 4$).
   - $d = 7, 8$: `all_steps<=3` = 44/63 ($\operatorname{rk} \ge 5$ guaranteed) and 81/127 ($\operatorname{rk} \ge 6$ guaranteed).
2. **Probe 1A.2 — $E_0 / K_1$ Inseparability Trap ($p = 2, 3, 5$):**
   - Verified $[K_1 : K_1^p] \ge p^2 \in \{4, 9, 25\}$ (distinct mod-$p$ bidegrees) vs. $[k_{w_1} : k_{w_1}^p] = p \in \{2, 3, 5\}$, with explicit witness $\bar u = t + t^{p+1} = (1+t)^p \cdot t \in k_{w_1}^p(\bar t)$ forcing $k_{w_1}/K_1$ inseparability.
3. **Probe 1B.1 — Concrete $d = 4$ Rank-1 Non-Abhyankar 4-Folds (`rat.rk = 1, 2, 3`):**
   - Verified Archimedean rank-1 subgroups $\mathbb{Z}$, $\mathbb{Z} + \sqrt{2}\mathbb{Z}$, and $\mathbb{Z} + \sqrt{2}\mathbb{Z} + \sqrt{3}\mathbb{Z}$ (`min_pos` in $[-4,4]^q$: `1.000000`, `0.171573`, `0.046488`; Archimedean step counts `5`, `58`, `358`), yielding explicit non-Abhyankar 4-folds in $K_0((\Gamma_q))$ for all three residual rational ranks $q \in \{1, 2, 3\}$.
4. **Probe 1B.2 — Temkin $p$-Alteration Residue-Jump Obstructions ($p = 2, 3, 5$):**
   - Verified exact $p/p^2$ preservation ratio (`2/4, 3/9, 5/25`, iff $a_1 = 0$) for Obstruction 1 (purely inseparable), forced $f = p$ jump for $t^{-1} \notin \wp(K_0)$ in Obstruction 2 (wild AS unit), and the Obstruction 3 ferocious dichotomy ($c_0 = t$ forces jump + $D_0 \neq 0$ vs. $c_0 = t^{p^2}$ preserves $K_0$ as purely ramified).
