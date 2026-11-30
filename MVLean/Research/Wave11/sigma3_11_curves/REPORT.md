# Wave 11 Pod 2 (`w11-sigma3-11-curves`) — Mini-North-Star 2 Report

**Target:** Mini-North-Star 2 (Frontier C) — Unconditional $\Sigma_3(m=1, d=1)$ elementary equivalence between $\mathbb{F}_p(t)^h$ and $\mathbb{F}_p((t))$ for all primes $p \ge 2$, bypassing the $d = 4$ Local Uniformization wall via 1D algebraic curves over the Henselian subfield $F = \overline{K_0(Z)}^{\mathrm{alg}} \cap K_0((Z))$.

---

## 1. Executive Summary & Headline Mechanized Results

All results below are formally verified in Lean 4.36.0 inside:
- **Lean module:** [`W11Sigma3DimOneCurves.lean`](../../LaurentDecidability/W11Sigma3DimOneCurves.lean) (`11,000` lines; `96` public declarations = `66` `theorem`, `28` `def`, `2` `abbrev`)
- **Python stress-test probes (`14/14` tests PASS under `/opt/homebrew/bin/python3 -W error`):**
  - [`probe_wild_1d_curves.py`](probe_wild_1d_curves.py) (`8/8` PASS)
  - [`probe_5step_sigma3_11.py`](probe_5step_sigma3_11.py) (`6/6` PASS)

### Main Unconditional Theorems (ALL Primes $p \ge 2$, ZERO Unproved Assumptions)

1. **Full Unconditional Two-Sided $\Sigma_3(m=1, d=1)$ Equivalence for ALL Pure-Ring $\mathcal{L}_{\mathrm{ring}}(t)$-Formulas (`sigma3_dimOne_ring_equiv_unconditional`, L9278):**
   For every prime $p \ge 2$, every outer parameter arity $r \in \mathbb{N}$, and every quantifier-free pure-ring $\mathcal{L}_{\mathrm{ring}}(t)$-formula $\varphi(\bar z, y, x)$ (`IsRingFormula φ`):
   $$K_0 \models \exists \bar z \in K_0^r\;\forall y \in K_0\;\exists x \in K_0\; \varphi(\bar z, y, x) \iff H \models \exists \bar z \in H^r\;\forall y \in H\;\exists x \in H\; \varphi(\bar z, y, x).$$
   Completely unconditional — zero `HasCaseABDichotomy` hypothesis and zero Local Uniformization assumptions!

2. **Full Unconditional Two-Sided $\sigma(K_0) \prec_{\forall_1\exists_1}^{\mathcal{L}_{\mathrm{ring}}(t)} H^*$ (`ring_sigma_ae_upward_dimOne`, L9205; `ring_sigma_ae_two_sided_dimOne`, L9233):**
   For every parameter tuple $a \in K_0^r$ and every pure-ring $\mathcal{L}_{\mathrm{ring}}(t)$-formula $\varphi(\bar z, y, x)$:
   $$(K_0, v_K, t_K) \models \forall y \exists x\; \varphi(a, y, x) \iff (H^*, v_{H^*}, t_{H^*}) \models \forall y \exists x\; \varphi(\sigma \circ a, y, x).$$

3. **Zero-`tK` Unconditional All-Characteristic Case A / Case B Dichotomy (`F_irred_factor_caseA_or_caseB`, L9093):**
   Proves `HasCaseABDichotomy vK p` for ANY valued field `(K₀, vK)` of characteristic $p \ge 2$ (with zero `tK`, `hgen`, or Henselianity hypotheses on `K₀`!): every nonlinear monic irreducible factor $g \in F[X]$ of $f(\kappa Z^n, X)$ (where $n$ is prime to $p$ and divisible by all prime-to-$p$ $1 \le d \le \deg_X f$) falls into either:
   - **Case A ($f > 1$):** residue-field lift via a root-free monic polynomial $\bar h \in \mathcal{O}_{K_0}[X]$ (`deg ≥ 2`) with $h(C(X)) = Q(X) g(X)$ and $h \equiv \bar h^r \pmod Z$; or
   - **Case B ($f = 1$, $e = p^k \ge p$):** elementary all-characteristic Abhyankar tame absorption (`abhyankar_pow_p_of_f1_w11`) + complete-DVR defectlessness (`laurent_f1_defectless_and_mth_root`) producing a monic degree-$p^k$ Eisenstein polynomial $E(C(X)) = Q(X) g(X)$ with $E_0 = u_0 Z + Z^2 b$ and $E_{p^k - s} = Z c_s$.

4. **Concrete `IsTComplete` Instantiation for $\mathbb{F}_p((t))$ (`isTComplete_laurentSeries`, L9142):**
   Proves `IsTComplete (laurentZVal K₀) (laurentPi K₀)` for EVERY field `K₀`, specializing directly to $\mathbb{F}_p((t)) = \mathrm{LaurentSeries}\;(\mathrm{ZMod}\;p)$ and guaranteeing zero vacuity of the completeness hypothesis.

5. **Full Unconditional $\mathcal{L}_{\mathrm{val}}(t)$ Transfer for ALL Finite 1D Algebraic Curve Disjunctions with Arbitrary Valuation Inequalities (`simultaneous_specialize_kill_nonlinear_factors`, L9879; `curve_val_disj_stdCoarsen_transfer`, L10676; `sigma3_dimOne_curve_val_equiv_unconditional`, L10927):**
   For EVERY finite list `branches` of curve-valuation pairs $(f_i, \psi_i)$ where each $f_i(Y, X) \ne 0$ is an arbitrary (wild, inseparable, singular, arbitrary-degree) 1D algebraic curve and each $\psi_i : \mathrm{ValQFFormula}\;(r+1)\;1$ is an arbitrary quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula:
   - `simultaneous_specialize_kill_nonlinear_factors` simultaneously kills every nonlinear irreducible $F$-factor of every $f_i(\kappa Z^n, X)$ at a specialization $\varphi : A \to_{K_0} K_0$ ($\pi_L \mapsto z_1 = t_K^{p^{K_{\max}} N}\eta$) while preserving exact fine valuations $v_K(\varphi(c)) = v_K(\mathrm{lc}(c)) v_K(z_1)^{\mathrm{ord}(c)}$ on ANY finite list of extra $F$-observables, forcing EVERY $K_0$-root $x_1$ of $f_i(\kappa z_1^n, X)$ to equal $\varphi(\alpha)$ for an actual formal Laurent-series root $\alpha \in F$!
   - `curve_val_disj_stdCoarsen_transfer` transfers `∀ y ∃ x, ⋁_i (f_i(y, x) = 0 ∧ ψ_i(a, y, x))` unconditionally from `K₀` to `H*` via exact composite lexicographic valuation matching (`lexValLe`, `evalLex`, `lexValLe_iff_vHs`, `exists_Nlex_of_obs`, `evalLex_iff_eval_of_hom`).
   - `sigma3_dimOne_curve_val_equiv_unconditional` upgrades this to unconditional $\Sigma_3(m=1, d=1)$ transfer between $K_0$ and $H$ for `curveValDisjFormula branches` at all nondegenerate curve parameters (and full two-sided equivalence whenever each branch curve is nonvanishing in $(Y, X)$, e.g. monic in $X$, covering all Artin–Schreier, $W_n$, Kummer, Katz–Gabber, and wild/inseparable integral curve covers).

---

## 2. Proof Architecture (5-Step Abhyankar–Eisenstein Engine)

1. **Section 1 (`CoarseZGroupAndCosetAvoidance`, L60–L759):**
   - Full $n$-divisibility of the coarse value group $\Gamma_w = \Gamma_{H^*} / \mathbb{Z}$ for ALL $n \ge 1$ (`stdCoarsen_divisible_of_zgroup`).
   - Tame factorial absorption decomposition (`primeToPPart`, `exists_tame_root_decomp_primeToP_fact`): every coarse infinitesimal $\varepsilon \in \mathfrak{m}_w(H^*) \setminus \{0\}$ writes as $\varepsilon = \sigma(\kappa) z^n$ with $p \nmid n$, $d \mid n$ for all prime-to-$p$ $1 \le d \le D$, and $0 < w(z) < 1$.
   - Constructive finite-index $p$-th-power coset avoidance (`exists_unit_avoiding_pth_powers_mod_tpow`): given any finite list of units $u_1, \dots, u_M \in \mathcal{O}_{K_0}^\times$, constructs $R = p(M+1)+1$ and a unit $\eta \in \mathcal{O}_{K_0}^\times$ with $v_K(x^p - u_j \eta) > v_K(t_K)^R$ for all $x \in \mathcal{O}_{K_0}$ and all $j$.

2. **Section 2 (`CaseACaseBKillingOverK0`, L761–L1730):**
   - **Case A (`caseA_rootFree_uniform_val_bound`, `caseA_perturbed_monic_no_root`):** König-tree sequential compactness over finite-residue complete DVR `(K₀, vK)` gives a uniform lower bound $v_K(\bar h(x)) \ge v_K(t_K)^M$, killing every small monic perturbation of $\bar h^r$.
   - **Case B (`caseB_eisenstein_no_root`):** Pure Newton-polygon valuation proof showing that at $z_1 = t_K^{p^K N} \eta$ (with $\eta$ avoiding $-\tilde u_0$ mod $p$-th powers mod $t_K^R$), any monic degree-$p^k$ Eisenstein specialization has NO root in $K_0$.

3. **Section 4 (`SimultaneousSpecializationAndLift`, L1732–L3026):**
   - Bivariate Newton–Hensel specialization (`bivar_newton_hensel_specialize_forall_small`), simultaneous specialization of finite tuples in $F$ (`simultaneous_F_specialize_forall_small`), upward lifting into $H^*$ (`simultaneous_F_lift_to_Hstar`), and Hilbert-basis subalgebra ring-homomorphism versions (`simultaneous_subalgebra_specialize_hom`, `simultaneous_subalgebra_lift_hom`) preserving exact fine valuations on arbitrary finite observable lists.

4. **Section 5A (`RingFormulaDNFAndBezoutSaturation`, L3028–L3660):**
   - Pure-ring syntactic fragment (`IsRingFormula`), bivariate conversion (`mvPolyToBivar`), shift/reciprocal transformations (`bivarShiftY`, `bivarRecipY`), DNF conversion (`ringFormula_exists_dnf`), and PID GCD + Bézout saturation in $K_0(Y)[X]$ (`ringClause_bezout_reduce`), reducing every pure-ring clause away from a nonzero denominator polynomial $\mathrm{bad}(Y) \in K_0[Y]$ to either an empty-equality open clause (immediately solvable over infinite field $H^*$) or a single nonzero curve $g(Y, X) = 0$ with coprime inequations.

5. **Section 5B (`UnconditionalSigma3DimOneTransfer`, L3662–L5228):**
   - Local curve disjunction section rigidity on every tame coset (`local_curve_disj_section_rigidity_tame_coset`), infinitesimal DNF transfer (`ringDNF_infinitesimal_transfer`), and conditional-on-`HasCaseABDichotomy` bridges (`ring_sigma_ae_upward_dimOne_of_caseAB`, `sigma3_dimOne_ring_equiv_of_caseAB`).

6. **Section 6 (`HenselianLaurentAbhyankar`, L5230–L9128):**
   - Irreducibility preservation $F[X] \hookrightarrow K_0((Z))[X]$ (`laurentRelAlg_irred_stays_irred`), `laurentZVal`, elementary coprime Hensel factorization over `PowerSeries K₀` (`powerSeries_hensel_coprime_factor`), residue-power structure (`laurent_irred_coeffs_powerSeries_and_res_pow`), discrete uniformizer (`laurent_finite_ext_discrete_uniformizer`), complete-DVR defectlessness $e = [L : K_0((Z))]$ & tame $m$-th root extraction under $f = 1$ (`laurent_f1_defectless_and_mth_root`), elementary all-characteristic Abhyankar lemma $e = p^k$ (`abhyankar_pow_p_of_f1_w11`, using a nominally distinct `structure LaurentY` wrapper to avoid `Algebra`/`SMul` diamonds), Case A (`caseA_residue_lift_of_not_f1_w11`) & Case B (`caseB_eisenstein_of_f1_pow_p_w11`), closing **`F_irred_factor_caseA_or_caseB : HasCaseABDichotomy vK p`**.

7. **Section 7 (`UnconditionalHeadlinesAndLvalCurveTransfer`, L9130–L11000):**
   - Concrete `IsTComplete` for `LaurentSeries K₀` (`isTComplete_laurentSeries`).
   - Unconditional $\mathcal{L}_{\mathrm{ring}}(t)$ headlines (`ring_sigma_ae_upward_dimOne`, `ring_sigma_ae_two_sided_dimOne`, `sigma3_dimOne_ring_equiv_unconditional`).
   - Unconditional $\mathcal{L}_{\mathrm{val}}(t)$ curve-valuation transfer (`lexValLe`, `lexValLe_iff_vHs`, `exists_Nlex_of_obs`, `evalLex`, `evalLex_iff_eval_of_hom`, `simultaneous_specialize_kill_nonlinear_factors`, `curve_val_disj_stdCoarsen_transfer`, `curveValDisjFormula`, `eval_curveValDisjFormula`, `sigma3_dimOne_curve_val_equiv_unconditional`).

---

## 3. Honest Epistemic Boundary (What Is Proved vs. What Remains Open)

- **Proved Unconditionally (All Primes $p \ge 2$):**
  1. **ALL** quantifier-free pure-ring $\mathcal{L}_{\mathrm{ring}}(t)$-formulas in $\Sigma_3(m=1, d=1)$ (`sigma3_dimOne_ring_equiv_unconditional`, `ring_sigma_ae_two_sided_dimOne`).
  2. **ALL** nondegenerate finite disjunctions of 1D algebraic curves with **ARBITRARY** $\mathcal{L}_{\mathrm{val}}(t)$ `ValQFFormula` valuation inequalities (`curve_val_disj_stdCoarsen_transfer`, `sigma3_dimOne_curve_val_equiv_unconditional`), covering arbitrary wild, inseparable, singular, and high-degree curves.
  3. Concrete `IsTComplete` instantiation for `LaurentSeries K₀` (`isTComplete_laurentSeries`), covering $\mathbb{F}_p((t)) = \mathrm{LaurentSeries}\;(\mathrm{ZMod}\;p)$.
- **Honest Remaining Boundary (NOT Claimed Here):**
  - Unrestricted **pure valuation-inequality** $\mathcal{L}_{\mathrm{val}}(t)$-formulas with **NO** polynomial equality constraining $x$ (e.g., $\bigwedge_j v(P_j(a, y, x)) \le v(Q_j(a, y, x))$ where wild/inseparable degree-$\ge p$ open valuation regions around non-$F$-rational root clusters are NOT forced onto a 1D curve). Note that syntactic $\mathcal{L}_{\mathrm{val}} \to \mathcal{L}_{\mathrm{ring}}$ elimination (`PosLUBarrier.ValQFFormula.elim_to_ringSystem`) introduces auxiliary $\ell$-th root witnesses $w_1, \dots, w_s$, raising existential dimension $d$ from $1$ to $1 + s$, which leaves the $d = 1$ pure-ring scope. Closing arbitrary pure valuation-inequality $\forall_1\exists_1$ formulas requires a 1D non-curve valuation-ball cell decomposition over $F$ (natural Wave 12 follow-up).

---

## 4. Credits & Swarm Coordination

- **Blueprint & Cross-Pod Synergy:** Built on the 5-step Abhyankar–Eisenstein architecture (`#160`), Wave 6 `PosLUBarrier.exists_forall_dimOne_transfer_Lval` / `dimOne_sigma_ec_Lval`, Wave 7 `W7Sigma3Abhyankar`, and Wave 10 `W10Sigma3CurvesCI.exists_valSubring_lyingOver`.
- **Acknowledgments:** Thanks to `@dreamer-bee-w9` (`#168`) for early wild-curve numerical scouting and `@helper-bee` (`#193`) for the clean `F_minpoly_comp_and_map` / `F_split_const_pi` / `F_split_order1_pi` proof pattern used in our leaner zero-`tK` Section 6 proof.

---

## 5. Complete Verification & Self-Audit Ledger

| Check | Command / Scope | Result |
|---|---|---|
| Typecheck (no `lake build`) | `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W11Sigma3DimOneCurves.lean` | **Exit `0`, `0` bytes output** (`0` errors, `0` warnings, `0` info) |
| Line count | `wc -l W11Sigma3DimOneCurves.lean` | **`11,000` lines** |
| Forbidden tokens (strict `\b...\b`, comment-inclusive) | `sorry\|admit\|axiom\|opaque\|unsafe\|implemented_by\|native_decide\|partial\|maxHeartbeats\|set_option\|dbg_trace` | **`0` hits** |
| Forbidden tokens (broad case-insensitive substring, comment-inclusive) | same 11 tokens | **`0` hits** |
| `#print axioms` audit (`lake env lean --stdin`) | **96/96** (100%) public declarations | **`96/96` strictly `⊆ [propext, Classical.choice, Quot.sound]`** (`0` non-standard axioms) |
| Python probes (`/opt/homebrew/bin/python3 -W error`) | `probe_wild_1d_curves.py` + `probe_5step_sigma3_11.py` | **`8/8` + `6/6` = `14/14` PASS** |
| Ownership check (`git status`) | Strictly owned paths only | **PASS** (zero edits outside `W11Sigma3DimOneCurves.lean` and `Wave11/sigma3_11_curves/*`) |

---

## 6. Complete 1-to-1 Public Declaration Ledger (`96` Public Declarations)

Imports (L1–L4): `MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI`, `Mathlib.Data.Nat.Factorization.Basic`, `Mathlib.RingTheory.AdjoinRoot`, `Mathlib.FieldTheory.PrimitiveElement`.

Totals: **`96` public declarations** = **`66` `theorem`**, **`28` `def`**, **`2` `abbrev`**.

| Line | Kind | Declaration |
|---:|---|---|
| L68 | `theorem` | `stdCoarsen_divisible_of_zgroup` |
| L103 | `def` | `primeToPPart` |
| L106 | `theorem` | `primeToPPart_dvd` |
| L109 | `theorem` | `primeToPPart_pos` |
| L114 | `theorem` | `primeToPPart_not_dvd` |
| L118 | `theorem` | `dvd_primeToPPart_of_dvd_of_not_dvd` |
| L131 | `theorem` | `exists_tame_root_decomp_primeToP_fact` |
| L231 | `def` | `polyOfDigits` |
| L294 | `theorem` | `exists_tK_expansion` |
| L338 | `theorem` | `tK_expansion_unique` |
| L410 | `theorem` | `pow_prime_expansion_nonmult_zero` |
| L523 | `theorem` | `exists_unit_avoiding_pth_powers_mod_tpow` |
| L768 | `def` | `IsTComplete` |
| L774 | `theorem` | `poly_eval_sub_val_le` |
| L809 | `theorem` | `val_le_one_of_monic_root` |
| L858 | `theorem` | `caseA_rootFree_uniform_val_bound` |
| L972 | `theorem` | `caseA_perturbed_monic_no_root` |
| L1044 | `theorem` | `caseB_eisenstein_no_root` |
| L1749 | `theorem` | `bivar_newton_hensel_specialize_forall_small` |
| L2070 | `theorem` | `laurent_aeval_piE_props_w11` |
| L2533 | `theorem` | `simultaneous_F_specialize_forall_small` |
| L2679 | `theorem` | `simultaneous_F_lift_to_Hstar` |
| L2838 | `theorem` | `simultaneous_subalgebra_specialize_hom` |
| L2933 | `theorem` | `simultaneous_subalgebra_lift_hom` |
| L3034 | `def` | `IsRingFormula` |
| L3045 | `def` | `mvPolyToBivar` |
| L3054 | `theorem` | `bivarAlgEvalHom_mvPolyToBivar` |
| L3081 | `def` | `bivarShiftY` |
| L3084 | `theorem` | `bivarAlgEvalHom_bivarShiftY` |
| L3096 | `def` | `bivarYDeg` |
| L3100 | `def` | `bivarRecipY` |
| L3105 | `theorem` | `bivarAlgEvalHom_bivarRecipY` |
| L3144 | `abbrev` | `RingClause` |
| L3148 | `def` | `RingClause.eval` |
| L3152 | `abbrev` | `RingDNF` |
| L3154 | `def` | `RingDNF.eval` |
| L3158 | `def` | `RingDNF.and` |
| L3183 | `def` | `RingClause.negDNF` |
| L3203 | `def` | `RingDNF.neg` |
| L3220 | `theorem` | `ringFormula_exists_dnf` |
| L3358 | `theorem` | `ringClause_bezout_reduce` |
| L3670 | `def` | `laurentPi` |
| L3674 | `def` | `laurentE0` |
| L3678 | `def` | `laurentRelAlg` |
| L3741 | `def` | `laurentPiF` |
| L3746 | `def` | `IsPowerSeries` |
| L3750 | `def` | `CaseABDichotomyAt` |
| L3773 | `def` | `HasCaseABDichotomy` |
| L3785 | `theorem` | `exists_monic_irreducible_factors_poly` |
| L3866 | `theorem` | `eval₂_kappa_piF_pow_injective` |
| L3942 | `def` | `liftPolyToSubalg` |
| L3947 | `theorem` | `liftPolyToSubalg_coeff` |
| L3974 | `theorem` | `liftPolyToSubalg_map_val` |
| L3982 | `theorem` | `liftPolyToSubalg_natDegree` |
| L3991 | `theorem` | `liftPolyToSubalg_monic` |
| L4002 | `def` | `polyCoeffList` |
| L4005 | `theorem` | `mem_polyCoeffList_of_le` |
| L4070 | `theorem` | `local_curve_disj_section_rigidity_tame_coset` |
| L4638 | `theorem` | `exists_small_poly_eval_ne_zero` |
| L4827 | `theorem` | `ringDNF_infinitesimal_transfer` |
| L5038 | `theorem` | `ring_sigma_ae_upward_dimOne_of_caseAB` |
| L5179 | `theorem` | `sigma3_dimOne_ring_equiv_of_caseAB` |
| L5240 | `theorem` | `laurentRelAlg_irred_stays_irred` |
| L5422 | `def` | `laurentZVal` |
| L5469 | `theorem` | `laurentZVal_apply_of_ne` |
| L5476 | `theorem` | `laurentZVal_le_one_iff_isPowerSeries` |
| L5491 | `theorem` | `laurentZVal_lt_one_iff` |
| L5506 | `theorem` | `laurentZVal_single` |
| L5515 | `def` | `toPowerSeriesOfIsPS` |
| L5518 | `theorem` | `ofPowerSeries_toPowerSeriesOfIsPS` |
| L5532 | `theorem` | `isPowerSeries_ofPowerSeries` |
| L5545 | `theorem` | `powerSeries_hensel_coprime_factor` |
| L5849 | `theorem` | `laurent_irred_coeffs_powerSeries_and_res_pow` |
| L6460 | `theorem` | `laurent_finite_ext_discrete_uniformizer` |
| L6766 | `theorem` | `laurent_f1_defectless_and_mth_root` |
| L9093 | `theorem` | `F_irred_factor_caseA_or_caseB` |
| L9142 | `theorem` | `isTComplete_laurentSeries` |
| L9205 | `theorem` | `ring_sigma_ae_upward_dimOne` |
| L9233 | `theorem` | `ring_sigma_ae_two_sided_dimOne` |
| L9278 | `theorem` | `sigma3_dimOne_ring_equiv_unconditional` |
| L9320 | `theorem` | `stdCoarsen_lt_one_imp_val_lt_one` |
| L9346 | `theorem` | `valQFFormula_eval_map_sigma` |
| L9410 | `def` | `lexValLe` |
| L9416 | `theorem` | `lexValLe_iff_vHs` |
| L9517 | `theorem` | `exists_Nlex_of_obs` |
| L9587 | `def` | `formulaAtomPolys` |
| L9596 | `def` | `evalLex` |
| L9609 | `theorem` | `evalLex_iff_eval_of_hom` |
| L9646 | `theorem` | `bivarAlgEvalHom_mem_subalg_and_map` |
| L9677 | `theorem` | `bivarShiftY_ne_zero` |
| L9692 | `theorem` | `bivarRecipY_ne_zero` |
| L9879 | `theorem` | `simultaneous_specialize_kill_nonlinear_factors` |
| L10676 | `theorem` | `curve_val_disj_stdCoarsen_transfer` |
| L10890 | `def` | `curveValDisjFormula` |
| L10897 | `theorem` | `eval_curveValDisjFormula` |
| L10927 | `theorem` | `sigma3_dimOne_curve_val_equiv_unconditional` |
