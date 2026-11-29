# Wave 10 Frontier A Report (`w10-r1-multiop-crt`): All-Prime Same-Variable Two-Operator Collapse, Arbitrary-$k$ Multi-Operator CRT & Linear QE, Power-of-$p$ Single-Monomial $I_\infty$ Identity, Odd-$p$ $2/p$-Ball Asymmetry, Exact $p = 3$ `CritStep3Rel`, & All-Prime Tame $E_n^{(p)}$ Orthogonality

- **Module:** [`MVLean/Research/LaurentDecidability/W10R1MultiOpCRT.lean`](../../LaurentDecidability/W10R1MultiOpCRT.lean) (3,530 lines, **84 public declarations**: 13 definitions + 71 theorems)
- **Independent Verification Script:** [`MVLean/Research/Wave10/r1_multiop_crt/verify_multiop_crt_and_odd_p.py`](verify_multiop_crt_and_odd_p.py) (passes `/opt/homebrew/bin/python3 -W error` with 0 warnings)
- **Lean Typecheck Command:**
  `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W10R1MultiOpCRT.lean`
  — **exit code 0, 0 errors, 0 warnings, 0 info**
- **Hygiene & Axioms:** Zero `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `maxHeartbeats`, `set_option`; 100% of all 84 public declarations depend strictly on `⊆ [propext, Classical.choice, Quot.sound]`.

---

## Executive Summary

This module unconditionally formalizes all three Round X Frontier A all-prime targets (`#107` / `#110`) for **every prime $p \ge 2$** across both `R1Quot p` and the perfected non-APF critical tower ring `RCrit p`, together with exact structural sharpenings discovered during formalization:

1. **Target 1 — All-Prime Same-Variable Two-Operator Collapse (`R1Quot p` & `RCrit p`):**
   - By Fermat's Little Theorem ($c_0^{p-1} = 1$ in $\mathbb{F}_p^\times$), every $\alpha \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$ satisfies $\alpha^{p-1} = t^{(p-1)/p} + \text{higher}$, so ANY nonzero difference $\Delta := \alpha_1^{p-1} - \alpha_2^{p-1}$ **automatically** has leading valuation $\gamma \in (\frac{p-1}{p}, 1)$ (`invPElem_R1_pow_pred_sub_leadingVal_gt`).
   - Since $p(1 - \gamma) < \frac{p-1}{p} + (1 - \gamma)$, the Frobenius term $w^p$ strictly dominates $\alpha_1^{p-1} w$ at valuation $1 - \gamma$, yielding `R1ValGe p (p * (1 - γ)) (w^p - α₁^(p-1) * w) ↔ R1ValGe p (1 - γ) w` (`R1_twoOp_valGe_of_asOp_valGe`).
   - Consequently, the simultaneous same-variable system $\exists z,\; (z^p - \alpha_1^{p-1} z = c_1 \land z^p - \alpha_2^{p-1} z = c_2)$ reduces **100% equivalently** to the single-operator condition $(\alpha_1^{p-1} - \alpha_2^{p-1}) \mid (c_2 - c_1) \land v(c_1 - z_0^p + \alpha_1^{p-1} z_0) \ge p(1-\gamma) \land c_1 \in H_{\alpha_1}$ (`R1_sameVar_twoOp_collapse_val`, `R1_sameVar_twoOp_collapse_of_sol`), AND admits a zero-case-split pure-ring-intrinsic characterization in BOTH `R1Quot p` (`R1_sameVar_twoOp_collapse_pureRing`) and `RCrit p` (`RCrit_sameVar_twoOp_collapse_pureRing`).

2. **Target 2 — All-Prime Arbitrary-$k$ Multi-Operator CRT & Multi-Operator Linear QE Collapse (`R1Quot p` & `RCrit p`):**
   - Every $\alpha = t^{1/p} u \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$ canonically determines a unique inverse-$p$-th-power scale unit `invPPowScaleR1 p α hα = u⁻ᵖ ∈ (R1Quot p)ˣ` (`invPPowScaleR1_unique`), modeling $t \cdot \alpha^{-p} \in R_1 \cong t^{-1}\mathcal{O}_L/\mathcal{O}_L$ with `InHR1 p α c ↔ InH p (u⁻ᵖ * c)` (`inHR1_iff_inH_mul_invPPowScale`).
   - `asExtEmbed p` scales every `invPPowScaleR1` by the **single global unit** `(pascalPN p 1 1)^p` (`invPPowScaleR1_asExtEmbed`), preserving all $\mathbb{F}_p$-linear dependence/independence relations mod $\mathcal{O}_L$ **verbatim** (`asExtEmbed_preserves_invPPowScale_linDep_iff`, `asExtIter_preserves_invPPowScale_linDep_iff`).
   - Via ultrametric Gaussian elimination (`R1_fp_echelon_basis`) + disjoint valuation-band back-substitution (`R1_echelon_surj_kfold`), for ALL primes $p \ge 2$ and ALL $k \in \mathbb{N}$, `R1Quot p →+ ∀ i : Fin k, R1Quot p ⧸ HSubgroupR1 p (α i)` is **100% surjective** whenever $\{u_i^{-p}\}$ are $\mathbb{F}_p$-linearly independent mod $\mathcal{O}_L$ (`R1_multiOp_CRT`, `R1_multiOp_CRT_surjective`), and identically in `RCrit p` via pure-ring unique unit ratios `invPRatioInvPowRCrit` (`RCrit_multiOp_CRT`, `RCrit_multiOp_CRT_surjective`, `RCrit_multiOp_CRT_of_toRCrit`).
   - Furthermore, full **positive + negative** multi-operator linear $\mathcal{L}_{\mathrm{wild}}(H_{\alpha_1}, \dots, H_{\alpha_k}; H_{\beta_1}, \dots, H_{\beta_m})$ Quantifier Elimination holds identically in BOTH `R1Quot p` (`R1_multiOp_Lwild_linear_QE`) and `RCrit p` (`RCrit_multiOp_Lwild_linear_QE`), ruling out ALL linear multi-operator $(H_{\alpha_1}, \dots, H_{\alpha_k})$ / $(H_\alpha, H_{T(\alpha)})$ separators between `RCrit p` and `R1Quot p`.
   - For $k = 2$, we prove the exact **4-way all-prime dichotomy** in both rings (`R1_twoOp_sum_eq_univ_iff`, `RCrit_twoOp_sum_eq_univ_iff`): $\alpha_1^{p-1} \neq \alpha_2^{p-1} \iff \{u_1^{-p}, u_2^{-p}\}$ $\mathbb{F}_p$-independent $\iff H_{\alpha_1} + H_{\alpha_2} = R \iff H_{\alpha_1} \neq H_{\alpha_2}$.
   - We also formalize the concrete $p = 2, k = 3$ witness (`p2_k3_dep_mod_wp_still_CRT_surj`) where $\sum_{i=1}^3 u_i^{-2} \equiv 1 \pmod{\mathrm{InH}\,2}$ (killed at stage $K=1$ in `RCrit 2`), yet CRT is already 100% surjective in `R1Quot 2`.

3. **Target 3A — All-Prime Single-Monomial $(p-1)$-th Power $I_\infty$ Identity & Odd-$p$ $2/p$-Ball Asymmetry:**
   - For ALL primes $p \ge 2$ and ALL $K \in \mathbb{N}$: `(asExtIter p K (tInvPR1 p))^(p-1) = betaR1 p * pascalPN p 1 K` (`asExtIter_tInvP_pow_pred_eq_mul_pascalPN`).
   - At $K = p^m$, all $p^m - 1$ intermediate binomial coefficients vanish mod $p$ (`pascalPN_pow_prime`), yielding the exact single-monomial identity (`asExtIter_pow_prime_tInvP_pow_pred`):
     $$(\mathrm{asExtIter}\,p\,(p^m)\,(t^{1/p}))^{p-1} = t^{(p-1)/p} - t^{1 - 1/p^{p^m + 1}} \pmod t$$
     alongside the exact $p$-term geometric expansion of $\mathrm{asExtIter}\,p\,(p^m)\,(t^{1/p})$ itself (`asExtIter_pow_prime_tInvP_eq_geom`).
   - Along the power-of-$p$ existentially closed ultrapower embedding `rcritToUltraPow p : RCrit p →+* R1Ultra p` (`rcritToUltraPow_injective`, `rcritToUltraPow_existentially_closed`), we prove for ALL primes $p \ge 2$:
     $$\bigl(\mathrm{rcritToUltraPow}\,p\,(\mathrm{toRCrit}\,p\,0\,(t^{1/p}))\bigr)^{p-1} - \mathrm{diagUltra}\,p\,(t^{(p-1)/p}) \in \mathrm{IInfUltra}\,p \setminus \{0\}$$
     (`rcritToUltraPow_tInvP_pow_pred_sub_mem_IInf`), contrasting sharply with `rcritToUltraPow p (toRCrit p 0 (t^{1/p})) - diagUltra p (t^{1/p})` itself, which lies in `IInfUltra 2` at $p = 2$ yet **fails** to lie in `IInfUltra p` for EVERY odd prime $p \ge 3$ (`rcritToUltraPow_tInvP_sub_IInf_dichotomy`).
   - We prove all-prime $2/p$-ball constant-splitting invariance (including `asExtEmbed p`-invariance of the $2/p$-ball) and odd-prime $p$-th root sensitivity (`R1_two_div_p_ball_const_splitting`, `R1_odd_prime_two_div_p_asymmetry`).

4. **Target 3B — Exact $p = 3$ `CritStep3Rel` & All-Prime Tame $E_n^{(p)}$ Orthogonality:**
   - For $p = 3$ in BOTH `R1Quot 3` and `RCrit 3` (`critStep3_R1_and_RCrit`): `CritStep3Rel R b a := ∃ s, s^3 = b ∧ a = b*(1 + s^2)` maps every `b ∈ IsInvPElem 3 R` into `SplitIsInv3 R` (explicit witness $z = 1 + s^2$ solving $z^3 - a^2 z = 1$), determines $a^2$ uniquely and $a$ uniquely mod the $2/3$-ball ($b^2 \mid (a_1 - a_2)$), and conversely hits every $a \in \mathrm{SplitIsInv3}\,R$ up to $a^2$ (and $b^2 \mid (a' - a)$) with $b^2$ uniquely determined!
   - **Sharp Contrast with $p = 2$:** We prove `R1_p3_split_no_exact_critStep3`: $a := t^{1/3} + t^{5/9} + t^{2/3} \in \mathrm{SplitIsInv3}\,(\mathrm{R1Quot}\,3)$ has **no** exact solution to $s^3(1 + s^2) = a$ in `R1Quot 3` (the $t^{2/3}$ coefficient is identically $c^3 + 2c = 0 \in \mathbb{F}_3$), rigorously establishing why $p = 3$ lives on $a^2$ / mod the $2/3$-ball rather than literally on $a$.
   - **All-Prime Tame $E_n^{(p)}$ Hensel Invariance & $\Sigma_1$-Type Split:** For ALL primes $p \ge 2$ and ALL $n \ge 2$, `TameEnPred p n (R1Quot p) a := ∃ U, U^(p^n) = a*(1 + U)` is 100% invariant under all perturbations strictly above `tameCutoff p n = p^n / (p(p^n - 1))` (`R1_tame_En_hensel_solve`, `R1_tame_En_hensel_invariance`) — which includes the entire $2/p$-ball AND every `asExtIter p K` perturbation of $t^{1/p}$ (valuation $\ge \frac{2p-1}{p^2} > q_{\mathrm{cut}}$). Combining this with `R1_tInvPR1_not_tameEn` yields the all-prime, all-$n \ge 2$ pure-ring $\Sigma_1$-type split in BOTH `R1Quot p` and `RCrit p` (`R1_and_RCrit_tame_En_split_all_prime`).

---

## 1-to-1 Declaration Index (`W10R1MultiOpCRT.lean`)

| Section | Headline Declarations | Mathematical Content |
| :--- | :--- | :--- |
| **Sec. 1** | `tInvPR1`, `InHR1`, `HSubgroupR1`, `HSubgroupRCrit`, `as_unit_rescale_iff` | Operator subgroups $H_\alpha$ & universal ring-theoretic unit-rescaling identity |
| **Sec. 1** | `invPElem_R1_pow_pred_leadingVal`, `invPElem_R1_pow_pred_sub_leadingVal_gt` | Fermat leading term $t^{(p-1)/p}$ (coeff $1$) & automatic $\gamma \in (\frac{p-1}{p}, 1)$ gap |
| **Sec. 1** | `invPPowScaleR1`, `invPPowScaleR1_unique`, `inHR1_iff_inH_mul_invPPowScale`, `invPPowScaleR1_asExtEmbed`, `asExtEmbed_preserves_invPPowScale_linDep_iff`, `asExtIter_preserves_invPPowScale_linDep_iff` | Canonical mod-$\mathcal{O}_L$ inverse-$p$-th-power scale $u^{-p}$ & exact preservation of mod-$\mathcal{O}_L$ linear dependence under `asExtEmbed p` / `asExtIter p K` |
| **Sec. 1** | `invPRatioInvPowRCrit`, `invPRatioInvPowRCrit_unique`, `inHRCrit_iff_mul_ratio`, `invPRatioInvPowRCrit_toRCrit_linDep_iff` | Pure-ring unique unit ratio $r^{-p} \in (\mathrm{RCrit}\,p)^\times$ & stage compatibility |
| **Sec. 2** | `R1_twoOp_valGe_of_asOp_valGe`, `R1_sameVar_twoOp_collapse_val`, `R1_sameVar_twoOp_collapse_of_sol`, `R1_sameVar_twoOp_collapse_pureRing`, `RCrit_sameVar_twoOp_collapse_pureRing` | **Target 1:** All-prime same-variable 2-op collapse (valuation form, $z_0$-independent form, and zero-case-split pure-ring form in `R1Quot p` & `RCrit p`) |
| **Sec. 3** | `multiOpQuotHomR1`, `multiOpQuotHomRCrit`, `R1_multiOp_CRT`, `R1_multiOp_CRT_surjective`, `R1_multiOp_CRT_image_iff`, `R1_multiOp_Lwild_linear_QE`, `RCrit_multiOp_Lwild_linear_QE`, `RCrit_multiOp_CRT`, `RCrit_multiOp_CRT_surjective`, `RCrit_multiOp_CRT_of_toRCrit` | **Target 2:** All-prime arbitrary-$k$ multi-operator CRT & full positive+negative multi-operator linear $\mathcal{L}_{\mathrm{wild}}$ QE in `R1Quot p` & `RCrit p` |
| **Sec. 3** | `invPPowScaleR1_linIndep_pair_iff_pow_pred_ne`, `R1_twoOp_sum_eq_univ_iff`, `RCrit_twoOp_sum_eq_univ_iff`, `p2_k3_dep_mod_wp_still_CRT_surj` | All-prime $k = 2$ 4-way dichotomy ($H_{\alpha_1} + H_{\alpha_2} = R \iff \alpha_1^{p-1} \neq \alpha_2^{p-1}$) & $p=2, k=3$ mod-$(\wp_2+\mathcal{O}_L)$ witness |
| **Sec. 4** | `pascalPN_sub_one_valGe`, `asExtIter_tInvP_pow_pred_eq_mul_pascalPN`, `pascalPN_pow_prime`, `asExtIter_pow_prime_tInvP_pow_pred`, `asExtIter_pow_prime_tInvP_eq_geom` | **Target 3A:** All-$K$ Pascal $(p-1)$-th power formula, $K = p^m$ single-monomial collapse, & exact $p$-term expansion |
| **Sec. 4** | `rcritToUltraPow`, `rcritToUltraPow_injective`, `rcritToUltraPow_existentially_closed`, `rcritToUltraPow_tInvP_pow_pred_sub_mem_IInf`, `rcritToUltraPow_tInvP_sub_IInf_dichotomy` | Power-of-$p$ existentially closed embedding `RCrit p ⪯_∃ R1Ultra p`, all-prime $(p-1)$-th power $I_\infty$ membership, & sharp $p=2$ vs. odd-$p$ $I_\infty$ dichotomy |
| **Sec. 4** | `R1_two_div_p_ball_const_splitting`, `R1_odd_prime_two_div_p_asymmetry` | All-prime $2/p$-ball constant-splitting invariance (including `asExtEmbed p`-invariance) & odd-$p$ $p$-th root sensitivity |
| **Sec. 5** | `SplitIsInv3`, `CritStep3Rel`, `critStep3_R1_and_RCrit`, `R1_p3_split_no_exact_critStep3` | **Target 3B:** Exact $p = 3$ `CritStep3Rel` in `R1Quot 3` & `RCrit 3` + sharp counterexample to literal equality |
| **Sec. 5** | `TameEnPred`, `tameCutoff`, `R1_tame_En_hensel_solve`, `R1_tame_En_hensel_invariance`, `R1_tInvPR1_not_tameEn`, `R1_and_RCrit_tame_En_split_all_prime` | All-prime, all-$n \ge 2$ tame $E_n^{(p)}$ Hensel cutoff invariance & pure-ring $\Sigma_1$-type split in `R1Quot p` & `RCrit p` |

---

## Honest Scope & Boundary Notes

1. **`rcritToUltraPow p` vs. `rcritToUltra p` (Target 3A):**
   Because `omegaUltra := Ultrafilter.of Filter.cofinite` in `W7R1Completeness.lean` is an unspecified nonprincipal ultrafilter on $\mathbb{N}$ (not constrained to contain $p^n \mathbb{N}$), the un-subsequenced embedding `rcritToUltra p` evaluates at arbitrary $K \in \mathbb{N}$, where our exact all-$K$ identity `asExtIter_tInvP_pow_pred_eq_mul_pascalPN` shows $(\mathrm{asExtIter}\,p\,K\,(t^{1/p}))^{p-1} - t^{(p-1)/p} = \sum_{j=1}^K (-1)^j \binom{K}{j} t^{1 - 1/p^{j+1}}$ has a non-infinitesimal $j = 1$ term $-K t^{1 - 1/p^2}$ whenever $p \nmid K$. Re-indexing along the cofinal subsequence $m \mapsto p^m$ yields the genuine existentially closed embedding `rcritToUltraPow p : RCrit p →+* R1Ultra p` into the exact same ultrapower `R1Ultra p`, where the $(p-1)$-th power difference lands in `IInfUltra p \ {0}` unconditionally for every prime $p \ge 2$.
2. **`CritStep3Rel` Bijection Level (Target 3B):**
   At $p = 3$, `CritStep3Rel R b a` determines $a^2$ uniquely and $a$ uniquely mod the $2/3$-ball (`b^2 ∣ (a₁ - a₂)`), and conversely recovers $b^2$ uniquely for every $a \in \mathrm{SplitIsInv3}\,R$ with `b^2 ∣ (a' - a)`. As proved rigorously by `R1_p3_split_no_exact_critStep3`, literal surjectivity onto $a$ fails at $a = t^{1/3} + t^{5/9} + t^{2/3}$.
3. **Tame $E_n^{(p)}$ Scope (Target 3C):**
   `R1_tame_En_hensel_invariance` establishes exact invariance of `TameEnPred p n` for all perturbations strictly above `tameCutoff p n = p^n / (p(p^n - 1))` (covering the $2/p$-ball and all `asExtIter p K` images of $t^{1/p}$, proving `R1_and_RCrit_tame_En_split_all_prime` unconditionally for all $p \ge 2, n \ge 2$). Global preservation `TameEnPred p n (asExtEmbed p a) ↔ TameEnPred p n a` for arbitrary elements $a \in \mathrm{IsInvPElem}\,p$ carrying high-denominator terms inside $(1/p, q_{\mathrm{cut}})$ is outside this module's scope and is not claimed here.
