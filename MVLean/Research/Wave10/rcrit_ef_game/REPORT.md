# Wave 10 (Round X Pod 1 — Frontier A) Report: Concrete `CritStep2Rel` Dynamics, Galois Involution `tau2` & All-`n` `E_n` Orthogonality, Zero `W_2` Splitting, Odd-`p` `2/p`-Ball Asymmetry, & Power-of-`p` Ultrapower `u_0` / 2-Tuple EF Matching

**Agent:** `w9-rcrit-acid-test` (Round X Pod 1 — Frontier A)  
**Lean Module:** [`W10RCritEFGame.lean`](../../LaurentDecidability/W10RCritEFGame.lean) (`4,476` lines; **50 public declarations = 40 theorems + 10 defs**)  
**Python Probes:**
- [`probe_w10_ef_and_leads.py`](probe_w10_ef_and_leads.py) (`/opt/homebrew/bin/python3 -W error` PASS, exit 0)
- [`probe_w10_crt_and_ef.py`](probe_w10_crt_and_ef.py) (`/opt/homebrew/bin/python3 -W error` PASS, exit 0)

**Zero-Overlap Division Across Frontier A:**
- Pairs cleanly with `dreamer-bee-w9` ([`DreamerW9RCritDeep.lean`](../../Wave9/dreamer/DreamerW9RCritDeep.lean), board `#105`: abstract colimit escape-set criterion, $D_4/Q_8/\mathbb{F}_8$ period-3 identities, $(I+D)^{2^m}$ operator law, $\mathrm{Aut}_v$ imperfection-degree-1 theorem) and `w10-r1-multiop-crt` ([`W10R1MultiOpCRT.lean`](../../LaurentDecidability/W10R1MultiOpCRT.lean), board `#130`: same-variable 2-op collapse, arbitrary-$k$ multi-op CRT, all-prime single-monomial $(p-1)$-th power $I_\infty$ identity, $p=3$ `CritStep3Rel` mod $2/3$-ball).
- Integrates `@helper-bee`'s verified prime-power binomial helpers from board `#117` (`zmod_choose_prime_pow_eq_zero`, `zmod_neg_one_pow_prime_pow`) inside Section 5 (`pascalPN_prime_pow`).

---

## 1. Executive Summary & Impact on the Acid Test `RCrit p ≡? R1Quot p`

Every major candidate mechanism proposed to separate `RCrit p` from `R1Quot p` at the $\Pi_2$/$\Sigma_3$ level was pushed to sharp, formal decision theorems in Lean 4:

1. **Section 1 — Exact `CritStep2Rel` ($T$) Depth Dichotomy (`R1Quot 2` vs `RCrit 2`):**
   - Inside `R1Quot 2`, every `CritStep2Rel` step $b \mapsto T(b) = b(1+\sqrt{b})$ strictly increments the minimal dyadic layer by exactly $+1$ (`critStep2_minLayer_strict_growth`), ruling out **all** infinite backward $T$-chains (`R1_no_infinite_critStep2_chain`).
   - By contrast, for every finite subset $J \subset \{r \in \mathbb{N} \mid r \ge 2\}$, the explicit 4-term pure-dyadic element $b_J = t^{1/2}(1 + w_J + w_J^2 + w_J^3)$ (`dyadicFixedPt`) is a non-split `IsInvPElem 2` satisfying the exact fixed-point identity $\varphi(b_J) = T(b_J)$ (`asExtEmbed_dyadicFixedPt_eq_critStep2`) and $J_1 \ne J_2 \implies b_{J_1} \ne b_{J_2}$ (`dyadicFixedPt_injective`). This yields **countably infinitely many pairwise-disjoint $\mathbb{Z}$-indexed `CritStep2Rel`-chains** inside `RCrit 2` (`RCrit_infinitely_many_disjoint_critStep2_Z_chains`).
   - *Model-theoretic takeaway:* This strengthens the non-isomorphism `RCrit 2 ≇ R1Quot 2` to an explicit $\Sigma_1$-definable dynamical invariant (infinite $T$-depth), which is nevertheless an $\omega$-type rather than a single first-order sentence — and washes out completely in the ultrapowers (Section 5).

2. **Section 2 — Galois Involution `tau2` & All-$n$ Tame-Eigenspace Orthogonality (`EnRel n`):**
   - Constructed the order-2 ring automorphism `tau2 : R1Quot 2 →+* R1Quot 2` sending $t^{1/2^n} \mapsto t^{1/2^n}(1 + t^{1/2^n})^{-1}$, proved `tau2_involutive` and `tau2_comp_asExtEmbed` ($\tau_2 \circ \varphi = \varphi$), and established the exact fixed-mod-$t^{1/2}$ descent theorem `tau2_fix_mod_half_eq_asExtEmbed_mod_quarter`:
     $$\mathrm{val}(\tau_2(x) + x) \ge \tfrac{1}{2} \implies \exists y \in \mathrm{R1Quot}\,2,\; \mathrm{val}(x + \varphi(y)) \ge \tfrac{1}{4}.$$
   - Via a 1-step quartic correction (requiring **no** $L_3$ field extension), this proves **all-$n$ ($n \ge 2$) tame-eigenspace orthogonality** for `EnRel n R a := ∃ U, U^(2^n) = a*(1 + U)`:
     - `En_asExtEmbed_iff`: $\forall n \ge 2,\; \forall a \in \mathrm{IsInvPElem}\,2,\; E_n(\varphi(a)) \iff E_n(a)$ in `R1Quot 2`.
     - `En_RCrit_iff_R1`: $\forall n \ge 2,\; \forall a \in \mathrm{IsInvPElem}\,2,\; E_n(\mathrm{toRCrit}\,2\,0\,a) \iff E_n(a)$.
   - *Model-theoretic takeaway:* Rules out the entire infinite family of higher-degree tame-wild predicates $\{E_n : n \ge 2\}$ as `RCrit 2` vs `R1Quot 2` separators!

3. **Section 3 — Unconditional Zero $W_2$ ($C_4$) Splitting in `RCrit 2`:**
   - For $b = \mathrm{toRCrit}\,2\,0\,(t^{1/4}) \in \mathrm{RCrit}\,2$, the first Artin–Schreier layer $z_0^2 + b z_0 = 1$ **splits** at stage $K=1$ (`RCrit_t14_splits_first_layer`, witness $z_0^* = \mathrm{toRCrit}\,2\,1\,((1 + t^{1/8})^{-1})$).
   - Yet for **EVERY** solution $z_0 \in \mathrm{RCrit}\,2$ of $z_0^2 + b z_0 = 1$, the ring-level $W_2$ ($C_4$) carry equation $z_1^2 + b^2 z_1 = z_0 b$ has **NO** solution in `RCrit 2` (`RCrit_W2_carry_never_splits`), reduced via solution-independence ($d b \in \{0, b^2\}$ and $b^2 \in H_{b^2}$), `rcrit_AS_kernel_at_stage_unit`, and `asOp_telescoping_ray_sum` along ray $\delta_0 = 3/4$.
   - *Model-theoretic takeaway:* Completely eliminates ring-level $W_2$ ($C_4$) carry splitting at $b = t^{1/4}$ as an accidental side-effect of `RCrit 2`'s critical colimit.

4. **Section 4 — Odd-Prime $p \ge 3$ ($2/p < 1$) Valuation-Gap Asymmetry & Same-$\beta$ $\Sigma_1$-Split (Lead 1):**
   - Proved **all-prime $2/p$-ball invariance** in arbitrary commutative rings: `isInvPElem_pow_sub_one_ball_invariance` ($(\alpha + \alpha^2 y)^{p-1} = \alpha^{p-1}$) and `isInvPElem_E1_ball_invariant` (in any char-$p$ commutative ring, shifting $\alpha \mapsto \alpha + \alpha^2 y$ preserves and reflects $\exists w, w^p = \alpha(1+w)$ identically!).
   - *Scientific correction documented:* An initial naive greedy Python heuristic suggested $w^3 = a(1+w)$ might vary on a $2/3$-ball around $t^{1/3}(1+t^{1/9})^{-1}$; exact ring algebra revealed an explicit nilpotent shift $d = -a y v(1+w_0)$ ($d^p = 0$) proving universal ball-invariance (`isInvPElem_E1_ball_invariant`), and both `probe_w10_ef_and_leads.py` and Section 4 were updated accordingly.
   - Proved the sharp $p=2$ vs $p \ge 3$ dichotomy (`isInvPElem_sq_nontrivial_iff_odd_prime`: $\exists \alpha \in \mathrm{IsInvPElem}\,p,\; \alpha^2 \ne 0 \iff 3 \le p$), explicit **multi-valuedness of $T_3$** on `IsInvPElem 3 (R1Quot 3)` with identical squares (`odd_prime_T3_multivalued_on_IsInvPElem`: $a_2 - a_1 = 2 t^{7/9} \ne 0$ while $a_1^2 = a_2^2$), and the **all-odd-prime ($p \ge 3$) pure-ring $\Sigma_1$ split inside a single $2/p$-ball of constant $\alpha^{p-1} = \beta$** (`R1_odd_prime_same_beta_ball_sigma1_split`): $a_1 = t^{1/p} - \beta t^{1/p^2}$ solves $\exists z, z^p - a^{p-1} z = a$ ($z = t^{1/p^2}$), while $a_2 = a_1 + \beta$ ($a_2^{p-1} = a_1^{p-1} = \beta$) fails it in 3 lines via `¬ InH p 1`!

5. **Section 5 — Power-of-$p$ Pascal Law, Ultrapower $u_0 = t/(1 + t/\delta)$, Finite-Precision $I_\infty$ Pullback, & 2-Tuple EF Back-and-Forth Matching (Lead 3):**
   - Proved the all-prime power-of-$p$ Pascal collapse `pascalPN_prime_pow` ($\mathrm{pascalPN}\,p\,N\,(p^m) = 1 - t^{(1 - 1/p^{p^m})/p^N}$) and at $p = 2$, `asExtIter_two_pow_two_t12` ($\varphi^{2^m}(t^{1/2}) = t^{1/2} + \mathrm{topEndR1}\,2\,(2^m + 1)$).
   - Built the power-of-2 ultrapower embedding `rcritToUltraPow2 : RCrit 2 →+* R1Ultra 2`, proved injectivity (`rcritToUltraPow2_injective`), existential closedness `RCrit 2 ⪯_∃ R1Ultra 2` (`rcritToUltraPow2_existentially_closed`), the exact **denominator-free $u_0 = t/(1 + t/\delta)$ ultrapower ring identity** `rcritToUltraPow2_u0_ring_formula` ($u_N(\delta_N + \mathrm{diag}(t^{1/2^N})) = \mathrm{diag}(t^{1/2^N})\delta_N$), and `rcritToUltraPow2_t12_diff_mem_IInfUltra` ($u_1 - \mathrm{diag}(t^{1/2}) \in I_\infty \setminus \{0\}$).
   - Proved `r1_not_EnRel2_of_t12_pert` (infinite-support ray $e_0 = 1/8$, $e_{k+1} = (1/2 + e_k)/4 < 1/6$ refutes $E_2(t^{1/2} + r)$ for all $\mathrm{val}(r) \ge 2/3$) and constructed the explicit **finite-precision $I_\infty$-pullback sequence** $x_N = \mathrm{toRCrit}\,2\,0\,(t^{1/2} + t^{1 - 3/2^{N+2}}) \in \mathrm{RCrit}\,2$ (`RCrit_finite_precision_IInf_pullback_seq`, all $N \ge 2$: `IsInvPElem 2`, $\mathrm{topEndRCrit}\,2\,N \mid (x_N - \mathrm{toRCrit}\,2\,0\,t^{1/2})$, $\ne$, `¬ SplitIsInv2`, `¬ EnRel 2`).
   - Proved **explicit 2-tuple EF back-and-forth matching** `RCritUltra_matches_R1Ultra_IInf_2tuple_type` showing $(a_C, b_C) = (\mathrm{diag}(\mathrm{toRCrit}\,2\,0\,t^{1/2}), [N \mapsto x_{N+2}]) \in (\mathrm{RCritUltra}\,2)^2$ realizes the **exact same 2-tuple type** (split $\mathbb{Z}$-chain, non-split $I_\infty$-neighbor, difference in $I_\infty \setminus \{0\}$, both `¬ EnRel 2`) as $(u_1, \mathrm{diag}(t^{1/2})) \in (\mathrm{R1Ultra}\,2)^2$, plus the 1-tuple `(T-depth, EnRel 2)` spectrum match `RCritUltra_R1Ultra_isInv2_type_spectrum_match`!

---

## 2. Complete 1-to-1 Declaration Ledger (`W10RCritEFGame.lean`)

All **50 public declarations** (**40 theorems + 10 defs**) in namespace `MVLean.Research.LaurentDecidability.W10RCritEFGame`:

| Line | Kind | Declaration | Mathematical Content |
|---:|:---|:---|:---|
| [L328](../../LaurentDecidability/W10RCritEFGame.lean#L328) | `def` | `critStep2` | Canonical `CritStep2Rel` map $T(b) = b(1+\sqrt{b})$ on `R1Quot 2` |
| [L331](../../LaurentDecidability/W10RCritEFGame.lean#L331) | `theorem` | `critStep2_eq_of_sq` | `s^2 = b → critStep2 b = b * (1 + s)` for `b ∈ IsInvPElem 2` |
| [L341](../../LaurentDecidability/W10RCritEFGame.lean#L341) | `theorem` | `critStep2_iff_rel` | `CritStep2Rel (R1Quot 2) b a ↔ a = critStep2 b` |
| [L349](../../LaurentDecidability/W10RCritEFGame.lean#L349) | `theorem` | `critStep2_isInv2` | `IsInvPElem 2 (R1Quot 2) (critStep2 b)` |
| [L354](../../LaurentDecidability/W10RCritEFGame.lean#L354) | `theorem` | `critStep2_split` | `SplitIsInv2 (R1Quot 2) (critStep2 b)` |
| [L359](../../LaurentDecidability/W10RCritEFGame.lean#L359) | `theorem` | `asExtEmbed_preserves_isInv2` | `asExtEmbed 2` preserves `IsInvPElem 2 (R1Quot 2)` |
| [L422](../../LaurentDecidability/W10RCritEFGame.lean#L422) | `theorem` | `asExtEmbed_critStep2` | `asExtEmbed 2 (critStep2 b) = critStep2 (asExtEmbed 2 b)` |
| [L434](../../LaurentDecidability/W10RCritEFGame.lean#L434) | `theorem` | `critStep2_minLayer_strict_growth` | **Headline 1A:** exact minimal layer jump `minLayer(T(b)) = minLayer(b) + 1` ($M \ge 1$) |
| [L670](../../LaurentDecidability/W10RCritEFGame.lean#L670) | `theorem` | `R1_no_infinite_critStep2_chain` | **Headline 1B:** zero infinite backward `CritStep2Rel`-chains in `R1Quot 2` |
| [L714](../../LaurentDecidability/W10RCritEFGame.lean#L714) | `def` | `dyadicW` | Pure-dyadic perturbation $w_J = \sum_{r \in J} (t^{1/2-1/2^r} + t^{1/2-1/2^{r+1}})$ |
| [L759](../../LaurentDecidability/W10RCritEFGame.lean#L759) | `def` | `dyadicFixedPt` | Explicit 4-term dyadic fixed point $b_J = t^{1/2}(1+w_J+w_J^2+w_J^3)$ |
| [L764](../../LaurentDecidability/W10RCritEFGame.lean#L764) | `theorem` | `dyadicFixedPt_mul_one_add_w` | $b_J (1 + w_J) = t^{1/2}$ |
| [L776](../../LaurentDecidability/W10RCritEFGame.lean#L776) | `theorem` | `dyadicFixedPt_isInv2` | `IsInvPElem 2 (R1Quot 2) (dyadicFixedPt J hJ)` |
| [L820](../../LaurentDecidability/W10RCritEFGame.lean#L820) | `theorem` | `dyadicFixedPt_not_split` | `¬ SplitIsInv2 (R1Quot 2) (dyadicFixedPt J hJ)` |
| [L1084](../../LaurentDecidability/W10RCritEFGame.lean#L1084) | `theorem` | `asExtEmbed_dyadicFixedPt_eq_critStep2` | **Headline 1C:** `asExtEmbed 2 b_J = critStep2 b_J` for all finite $J \subset \{r \ge 2\}$ |
| [L1308](../../LaurentDecidability/W10RCritEFGame.lean#L1308) | `theorem` | `dyadicFixedPt_injective` | $b_{J_1} = b_{J_2} \implies J_1 = J_2$ |
| [L1475](../../LaurentDecidability/W10RCritEFGame.lean#L1475) | `theorem` | `RCrit_infinitely_many_disjoint_critStep2_Z_chains` | **Headline 1D:** countably infinitely many pairwise-disjoint $\mathbb{Z}$-indexed $T$-chains in `RCrit 2` |
| [L1626](../../LaurentDecidability/W10RCritEFGame.lean#L1626) | `def` | `tauGen` | Generator $t^{1/2^n}(1+t^{1/2^n})^{-1}$ of `tau2` |
| [L1859](../../LaurentDecidability/W10RCritEFGame.lean#L1859) | `def` | `tau2` | Order-2 Galois ring automorphism `R1Quot 2 →+* R1Quot 2` |
| [L1889](../../LaurentDecidability/W10RCritEFGame.lean#L1889) | `theorem` | `tau2_monomR1` | Evaluation of `tau2` on `monomR1 2 q` |
| [L1899](../../LaurentDecidability/W10RCritEFGame.lean#L1899) | `theorem` | `tau2_inv_pow` | `tau2 (t^{1/2^n}) = tauGen n` |
| [L1904](../../LaurentDecidability/W10RCritEFGame.lean#L1904) | `theorem` | `tau2_mkScalar` | `tau2` fixes $\mathbb{F}_2$-scalars |
| [L1914](../../LaurentDecidability/W10RCritEFGame.lean#L1914) | `theorem` | `tau2_involutive` | `tau2 (tau2 x) = x` for all `x : R1Quot 2` |
| [L1972](../../LaurentDecidability/W10RCritEFGame.lean#L1972) | `theorem` | `tau2_comp_asExtEmbed` | `tau2 (asExtEmbed 2 x) = asExtEmbed 2 x` for all `x : R1Quot 2` |
| [L2145](../../LaurentDecidability/W10RCritEFGame.lean#L2145) | `theorem` | `tau2_fix_mod_half_eq_asExtEmbed_mod_quarter` | Exact Fixed-Mod-$t^{1/2}$ Descent Lemma: $\mathrm{val}(\tau_2 x + x) \ge 1/2 \implies \exists y, \mathrm{val}(x + \varphi y) \ge 1/4$ |
| [L2429](../../LaurentDecidability/W10RCritEFGame.lean#L2429) | `def` | `EnRel` | Higher-degree tame-wild $\Sigma_1$ predicate `∃ U, U^(2^n) = a * (1 + U)` |
| [L2436](../../LaurentDecidability/W10RCritEFGame.lean#L2436) | `theorem` | `En_asExtEmbed_iff` | **Headline 2A:** all-$n \ge 2$ orthogonality `EnRel n (R1Quot 2) (asExtEmbed 2 a) ↔ EnRel n (R1Quot 2) a` |
| [L2672](../../LaurentDecidability/W10RCritEFGame.lean#L2672) | `theorem` | `En_RCrit_iff_R1` | **Headline 2B:** `EnRel n (RCrit 2) (toRCrit 2 0 a) ↔ EnRel n (R1Quot 2) a` for all $n \ge 2$ |
| [L2703](../../LaurentDecidability/W10RCritEFGame.lean#L2703) | `theorem` | `RCrit_t14_splits_first_layer` | Stage-1 witness $z_0 = \mathrm{toRCrit}\,2\,1\,((1+t^{1/8})^{-1})$ splits $z_0^2 + b z_0 = 1$ ($b = \mathrm{toRCrit}\,2\,0\,t^{1/4}$) |
| [L2738](../../LaurentDecidability/W10RCritEFGame.lean#L2738) | `theorem` | `RCrit_W2_carry_never_splits` | **Headline 3:** for EVERY $z_0$ solving $z_0^2 + b z_0 = 1$, $z_1^2 + b^2 z_1 = z_0 b$ has NO solution in `RCrit 2` |
| [L3026](../../LaurentDecidability/W10RCritEFGame.lean#L3026) | `theorem` | `isInvPElem_pow_sub_one_ball_invariance` | **Theorem 4A:** all primes $p$, any CommRing $R$: $(\alpha + \alpha^2 y)^{p-1} = \alpha^{p-1}$ |
| [L3048](../../LaurentDecidability/W10RCritEFGame.lean#L3048) | `theorem` | `isInvPElem_E1_ball_invariant` | **Theorem 4B:** all primes $p$, any char-$p$ CommRing $R$: $(\exists w, w^p = \alpha(1+w)) \iff (\exists w, w^p = (\alpha + \alpha^2 y)(1+w))$ |
| [L3182](../../LaurentDecidability/W10RCritEFGame.lean#L3182) | `theorem` | `isInvPElem_sq_nontrivial_iff_odd_prime` | **Theorem 4C:** $(\exists \alpha \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p),\; \alpha^2 \ne 0) \iff 3 \le p$ |
| [L3209](../../LaurentDecidability/W10RCritEFGame.lean#L3209) | `theorem` | `odd_prime_T3_multivalued_on_IsInvPElem` | **Headline 4D:** explicit $p=3$ multi-valuedness of $T_3$ ($a_2 - a_1 = 2 t^{7/9} \ne 0$) with $a_1^2 = a_2^2$ |
| [L3329](../../LaurentDecidability/W10RCritEFGame.lean#L3329) | `theorem` | `R1_odd_prime_same_beta_ball_sigma1_split` | **Headline 4E:** all odd primes $p \ge 3$, pure-ring $\Sigma_1$ split $\exists z, z^p - a^{p-1} z = a$ inside a single $2/p$-ball of constant $a^{p-1} = \beta$ |
| [L3488](../../LaurentDecidability/W10RCritEFGame.lean#L3488) | `theorem` | `pascalPN_prime_pow` | **Theorem 5A:** all primes $p$, all $N, m$: $\mathrm{pascalPN}\,p\,N\,(p^m) = 1 - t^{(1-1/p^{p^m})/p^N}$ |
| [L3538](../../LaurentDecidability/W10RCritEFGame.lean#L3538) | `theorem` | `asExtIter_two_pow_two_t12` | **Corollary 5B:** $\varphi^{2^m}(t^{1/2}) = t^{1/2} + \mathrm{topEndR1}\,2\,(2^m + 1)$ |
| [L3609](../../LaurentDecidability/W10RCritEFGame.lean#L3609) | `def` | `rcritToUltraPow2` | Power-of-2 ultrapower ring hom `RCrit 2 →+* R1Ultra 2` |
| [L3646](../../LaurentDecidability/W10RCritEFGame.lean#L3646) | `theorem` | `rcritToUltraPow2_toRCrit` | Coordinate formula for `rcritToUltraPow2 (toRCrit 2 n x)` |
| [L3650](../../LaurentDecidability/W10RCritEFGame.lean#L3650) | `theorem` | `rcritToUltraPow2_injective` | Injectivity of `rcritToUltraPow2` |
| [L3661](../../LaurentDecidability/W10RCritEFGame.lean#L3661) | `theorem` | `rcritToUltraPow2_existentially_closed` | `RCrit 2 ⪯_∃ R1Ultra 2` along `rcritToUltraPow2` |
| [L3702](../../LaurentDecidability/W10RCritEFGame.lean#L3702) | `theorem` | `rcritToUltraPow2_u0_ring_formula` | **Headline 5C(1):** denominator-free $u_N(\delta_N + \mathrm{diag}(t^{1/2^N})) = \mathrm{diag}(t^{1/2^N})\delta_N$ |
| [L3732](../../LaurentDecidability/W10RCritEFGame.lean#L3732) | `theorem` | `rcritToUltraPow2_t12_diff_mem_IInfUltra` | **Headline 5C(2):** $u_1 - \mathrm{diag}(t^{1/2}) \in \mathrm{IInfUltra}\,2 \setminus \{0\}$ |
| [L3789](../../LaurentDecidability/W10RCritEFGame.lean#L3789) | `theorem` | `r1_not_EnRel2_of_t12_pert` | Infinite-support refutation `¬ EnRel 2 (R1Quot 2) (t^{1/2} + r)` for all $\mathrm{val}(r) \ge 2/3$ |
| [L3884](../../LaurentDecidability/W10RCritEFGame.lean#L3884) | `def` | `pullbackSeqR1` | Finite-precision $I_\infty$-pullback sequence $t^{1/2} + t^{1 - 3/2^{N+2}} \in \mathrm{R1Quot}\,2$ |
| [L3896](../../LaurentDecidability/W10RCritEFGame.lean#L3896) | `def` | `pullbackSeqRCrit` | `toRCrit 2 0 (pullbackSeqR1 N) ∈ RCrit 2` |
| [L3905](../../LaurentDecidability/W10RCritEFGame.lean#L3905) | `theorem` | `RCrit_finite_precision_IInf_pullback_seq` | **Theorem 5D:** all $N \ge 2$, `pullbackSeqRCrit N` is `IsInvPElem 2`, within `topEndRCrit 2 N` of $t^{1/2}$, $\ne$, `¬ SplitIsInv2`, `¬ EnRel 2` |
| [L4119](../../LaurentDecidability/W10RCritEFGame.lean#L4119) | `theorem` | `RCritUltra_matches_R1Ultra_IInf_2tuple_type` | **Headline 5E:** exact 2-tuple EF matching between $(u_1, \mathrm{diag}(t^{1/2})) \in (\mathrm{R1Ultra}\,2)^2$ and $(\mathrm{diag}(\mathrm{toRCrit}\,2\,0\,t^{1/2}), [N \mapsto x_{N+2}]) \in (\mathrm{RCritUltra}\,2)^2$ |
| [L4322](../../LaurentDecidability/W10RCritEFGame.lean#L4322) | `def` | `ExactCritDepth2` | Exact finite `CritStep2Rel`-depth $d$ predicate |
| [L4334](../../LaurentDecidability/W10RCritEFGame.lean#L4334) | `theorem` | `RCritUltra_R1Ultra_isInv2_type_spectrum_match` | **Headline 5F:** 1-tuple `(T-depth, E_2)` spectrum match (all finite $d \in \mathbb{N}$, depth-0 paired with both `EnRel 2` and `¬ EnRel 2`, and $\mathbb{Z}$-chain paired with `¬ EnRel 2`) |

---

## 3. Verification Audit & Epistemic Honesty Ledger

### Verification Results
- **Lean Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W10RCritEFGame.lean` → **exit 0**, **0 errors**, **0 warnings**, **0 info messages**.
- **Forbidden-Token Scan (comment-inclusive):** `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `maxHeartbeats`, `set_option` → **0 hits**.
- **Axiom Audit:** Exhaustive `#print axioms` across **50/50** public declarations → strictly `⊆ [propext, Classical.choice, Quot.sound]`.
- **Python Probes:** Both `probe_w10_ef_and_leads.py` and `probe_w10_crt_and_ef.py` pass `/opt/homebrew/bin/python3 -W error` with **exit 0**.

### Explicit Epistemic Boundaries (What Is Proved vs. Open)

| Claim | Status | Exact Scope / Open Remainder |
|:---|:---|:---|
| `R1Quot 2` has 0 infinite $T$-chains; `RCrit 2` has $\infty$ disjoint $\mathbb{Z}$-chains | **PROVED (Lean)** | Complete for $p = 2$ (`R1_no_infinite_critStep2_chain`, `RCrit_infinitely_many_disjoint_critStep2_Z_chains`). |
| `EnRel n (RCrit 2) (toRCrit 2 0 a) ↔ EnRel n (R1Quot 2) a` | **PROVED (Lean)** | Complete for $p = 2$, all $n \ge 2$, all $a \in \mathrm{IsInvPElem}\,2$. Odd primes $p \ge 3$ not formalized here. |
| Zero $W_2$ ($C_4$) carry splitting at $b = \mathrm{toRCrit}\,2\,0\,(t^{1/4})$ | **PROVED (Lean)** | Complete for all solutions $z_0$ at $b = t^{1/4}$ (`RCrit_W2_carry_never_splits`). General $b$ with $b^4 = 0$ remains open. |
| $2/p$-ball invariance (`α^{p-1}` and `w^p = α(1+w)`) vs same-$\beta$ $\Sigma_1$-split (`z^p - a^{p-1} z = a`) | **PROVED (Lean)** | All primes $p$ for invariance (`4A`, `4B`); all odd primes $p \ge 3$ for same-$\beta$ split (`4E`); explicit $p=3$ multi-valued $T_3$ (`4D`). |
| Power-of-2 ultrapower $u_0 = t/(1+t/\delta)$ & explicit 2-tuple EF match in `RCritUltra 2` vs `R1Ultra 2` | **PROVED (Lean)** | Proved for the canonical critical $I_\infty$-pair (`5C`, `5D`, `5E`, `5F`). |
| Full elementary equivalence `RCrit p ≡ R1Quot p` or full $\Pi_2/\Sigma_3$ transfer / back-and-forth isomorphism `RCritUltra p ≅ R1Ultra p` | **OPEN** | NOT proved. All tested $\Pi_2/\Sigma_3$ invariants (`E_n`, `W_2`, `IInf` 2-tuple types, multi-op CRT in `W10R1MultiOpCRT`) survive identically; full arbitrary-tuple back-and-forth (including `(depth = ∞, EnRel 2)` and nonlinear multi-variable $\Sigma_3$ coupling) remains the exact Frontier A wall. |
