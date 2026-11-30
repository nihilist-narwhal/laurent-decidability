# Wave 11 Pod 3 (`w11-rcrit-equiv-attack` — Mini-North-Star 3 / Frontier A) Report

**Target:** Directly attack **Mini-North-Star 3**: settle whether $\mathrm{RCrit}\,p \equiv \mathrm{R}_1(p)$ across all primes $p \ge 2$ — either proving full elementary equivalence / $\Sigma_2$–$\Pi_2$ transfer between `RCrit p` and `R1Quot p`, or discovering a genuine higher-order nonlinear first-order separator.

**Owned Deliverables:**
- Lean 4 module: [`MVLean/Research/LaurentDecidability/W11RCritEquivAttack.lean`](../../LaurentDecidability/W11RCritEquivAttack.lean) (**5,479 lines**, **64 public declarations**: 50 theorems, 13 definitions, 1 inductive)
- Python probes (all exit 0 under `/opt/homebrew/bin/python3 -W error`):
  - [`probe_01_p3_bilinear_and_nonlinear.py`](probe_01_p3_bilinear_and_nonlinear.py)
  - [`probe_02_psi_m_and_quotient_structure.py`](probe_02_psi_m_and_quotient_structure.py)
  - [`probe_03_deep_nonlinear_and_psi_reflection.py`](probe_03_deep_nonlinear_and_psi_reflection.py)
- This report: [`REPORT.md`](REPORT.md)

---

## 1. Executive Verdict on Mini-North-Star 3 (`RCrit p ≡? R1Quot p`)

1. **Prong 3A (Negative Stress-Test) — ZERO Nonlinear First-Order Separators Found:**
   Every higher-order nonlinear candidate separator we stress-tested across $p = 2, 3, 5$ — including all-prime `TameEnPred p n` ($n \ge 2$, arbitrary $a$), `E_{3,5}` and its coupling with `critStep2` ($T$), arbitrary-$b$ Witt length-2 ($W_2 / C_4$) carry splitting, $p = 3$ bilinear-wild products $z_1 z_2 = d$ with $z_i^3 - a_i^2 z_i = c_i$, the $p = 3$ critical ($\tau = 1$) twisted $\mathbb{F}_9$-Artin–Schreier equation $U^9 = a^2(1 + U^4)$, and arbitrary quantifier-free $\mathcal{L}_{\mathrm{wild}}(p)$ combinations of polynomial equations, divisibilities, `IsInvPElem p`, and positive + negative binary Artin–Schreier predicates — **collapsed unconditionally in favor of equivalence** between `RCrit p` and `R1Quot p`!
   - **Bonus discovery during formalization of $E_{3,5}$:** Contrary to naive expectation from `b₀ = t^{1/2} + t^{13/16}`, `E35Pred` and `E35Pred ∘ critStep2` are **NOT** universally mutually exclusive! The explicit witness $U_1 = t^{1/16}(1 + t^{3/128})$, $b_1 = U_1^8(1 + U_1^5)$ satisfies **both** $E_{3,5}(b_1)$ and $E_{3,5}(T(b_1))$ (proved algebraically via 1-step linear correction $V_0 = U_1 + t^{3/32}$ with residual valuation $\ge 7/8$). Consequently, **all four** Boolean states $(E_{3,5}(b), E_{3,5}(T(b))) \in \{(T,F), (F,T), (T,T), (F,F)\}$ are realized identically in both `R1Quot 2` and `RCrit 2` (`E35_critStep2_all_four_states`).

2. **Prong 3B (Positive Breakthrough) — All-Prime Reverse $\mathcal{L}_{\mathrm{wild}}$-Embedding `psiUltra p`, All-Prime $\Sigma_1(\mathcal{L}_{\mathrm{wild}})$ / $\Pi_1(\mathcal{L}_{\mathrm{wild}})$ (= Nonlinear-Parameter $\Sigma_2$/$\Pi_2$) Equivalence, & All-Prime 6-Invariant Vertical Tower Match:**
   - **Breakthrough 1 (Section 1 — All-Prime Galois Descent & Global `TameEnPred` Reflection):** Built the universal endomorphism constructor `mkR1Endo` and the all-prime order-$p$ Nottingham-type Galois automorphism `tauP p : R1Quot p →+* R1Quot p` ($t^{1/p^n} \mapsto t^{1/p^n}(1 + t^{1/p^n})^{-1}$, `tauPEquiv p : R1Quot p ≃+* R1Quot p`, `tauP_comp_asExtEmbed`), proved the sharp $p = 2$ vs. odd-$p$ fixed-point asymmetry (`tauP_tInvP_asymmetry`), proved the parameterized all-prime descent theorem `tauP_fix_mod_pow_descent` ($1/p^d \to 1/p^{d+1}$ for all $p \ge 2, d \ge 1$), and unconditionally proved **Global All-Prime, All-$n \ge 2$, Arbitrary-$a$ `TameEnPred` Reflection** (`TameEnPred_asExtEmbed_iff`, `TameEnPred_RCrit_iff_R1`), simultaneously closing the explicit open remainders of both `W10RCritEFGame` and `W10R1MultiOpCRT`.
   - **Breakthrough 2 (Section 2 — All-Prime Reverse Ultrapower Embedding `psiUltra p` & $\Sigma_1(\mathcal{L}_{\mathrm{wild}})$ / $\Pi_1(\mathcal{L}_{\mathrm{wild}})$ Equivalence):** Constructed the Herbrand-window perturbation ring endomorphisms `psiMap p m : R1Quot p →+* R1Quot p` sending $t^{1/p^N} \mapsto t^{1/p^N}(1 + t^{(1 - (p(m+1)+1)/p^{m+3})/p^N})$ and their ultrapower limit `psiUltra p : R1Quot p →+* RCritUltra p`. Proved exact leading-valuation/divisibility/`IsInvPElem` preservation and exact ray-separation binary Artin–Schreier reflection (`psiUltra_inH_iff`, `psiUltra_preserves_LWildQF`). Combined with `rcritToUltraPow p : RCrit p →+* R1Ultra p` (`rcritToUltraPow_preserves_LWildQF`), this yields the unconditional **All-Prime Bidirectional $\Sigma_1(\mathcal{L}_{\mathrm{wild}})$ & $\Pi_1(\mathcal{L}_{\mathrm{wild}})$ Equivalence** `RCrit_equiv_R1_Sigma1_Pi1_LWild` — transferring **every** existential and universal sentence over arbitrary Boolean combinations of multivariable nonlinear polynomial equations/inequations, divisibilities, `IsInvPElem p`, and positive/negative binary Artin–Schreier predicates $P_{\mathrm{AS}}(f(\bar v), g(\bar v))$ (a strict nonlinear-parameter fragment of $\Sigma_2$/$\Pi_2$ in $\mathcal{L}_{\mathrm{ring}}$) for **every prime $p \ge 2$**!
   - **Breakthrough 3 (Section 3 — Complete $E_{3,5}$, Arbitrary-$b$ $W_2$, & $p = 3$ Bilinear/Critical Analysis):** Proved 1-step `tauP 2` mod-$1/4$ descent reflection `E35_asExtEmbed_iff` / `E35_RCrit_iff_R1`, period-2 invariance `E35_critStep2_sq_iff`, full 4-state realization `E35_critStep2_all_four_states`, arbitrary-$b$ $W_2$ carry solution-independence (`W2_layer1_split_b_sq_in_H_pureRing`, `W2_layer1_split_solution_indep_R1/RCrit`) plus both split and nonsplit witnesses in both rings (`W2_both_split_and_nonsplit_R1_and_RCrit`), $p = 3$ bilinear-wild product collapse (`p3_asOp_ker_eq_dvd_R1/RCrit`, `p3_bilinear_AS_collapse_R1/RCrit`), and unconditional survival of the $p = 3$ critical ($\tau = 1$) twisted $\mathbb{F}_9$-AS equation $U^9 = a^2(1 + U^4)$ across all stages of `RCrit 3` (`RCrit3_crit_U9_a2_U4_never_splits`, via alternating ray-1 telescoping to $2^K \neq 0$ in $\mathbb{Z}/3\mathbb{Z}$).
   - **Breakthrough 4 (Section 4 — All-Prime 6-Invariant Vertical Tower Match, Arbitrary-$\alpha$ $H_\alpha + I_\infty = R^*$, & Frobenius Self-Similarity):** Proved all-prime, all-$N \ge 1$ Layer-1 splitting of `toRCrit p 0 (t^{1/p^N})` (`RCrit_tInvPN_layer1_split`), the `psiUltra p` infinitesimal $(p-1)$-th power law and sharp $p = 2$ vs. odd-$p$ $I_\infty$ dichotomy (`psiUltra_tInvP_pow_pred_and_IInf_dichotomy`), the **6-Invariant All-Prime Infinite Vertical $p^N$-Root Tower Match** (`RCritUltra_R1Ultra_vertical_tower_match_all_prime`), all-prime arbitrary-$\alpha$ density $H_\alpha + I_\infty = R^*$ in both ultrapowers (`R1Ultra_H_alpha_add_IInf_eq_univ`, `RCritUltra_H_alpha_add_IInf_eq_univ`), exact Frobenius self-similarity $S / \ker(\mathrm{Frob}) \simeq+* S$ across all four rings $S \in \{\mathrm{R}_1(p), \mathrm{RCrit}(p), \mathrm{R}_1^{\mathcal{U}}(p)/I_\infty, \mathrm{RCrit}^{\mathcal{U}}(p)/I_\infty\}$ (`R1_RCrit_and_ultrapower_quot_IInf_frob_self_similar`), and the clean non-isomorphism vs. bidirectional ultrapower realization summary (`R1_RCrit_nonIso_and_ultrapower_realization_summary`).

---

## 2. Detailed Mathematical Results by Section

### Section 1: All-Prime Order-$p$ Galois Automorphism `tauP p` & Global `TameEnPred` Reflection
- **Universal endomorphism builder (`mkR1Endo`):** Given any compatible $p$-th-root sequence $g : \mathbb{N} \to \mathrm{R}_1(p)$ with $g(0) = 0$ and $g(n+1)^p = g(n)$, defines a canonical ring endomorphism `R1Quot p →+* R1Quot p` sending $t^{a/p^n} \mapsto g(n)^a$ (`mkR1Endo_monomR1`, `mkR1Endo_inv_pow`).
- **All-prime Galois automorphism (`tauP p`, `tauPEquiv p`):** Defined by $g(n) = t^{1/p^n}(1 + t^{1/p^n})^{-1}$, proved to have exact order $p$ (`tauP_iterate_prime`) and to fix the image of `asExtEmbed p` (`tauP_comp_asExtEmbed`).
- **Sharp $p = 2$ vs. odd-$p$ asymmetry (`tauP_tInvP_asymmetry`):**
  - `tauP p (t^{1/p}) = t^{1/p}` holds **if and only if** $p = 2$ (at odd $p$, $\tau_p(t^{1/p}) - t^{1/p} = -t^{2/p} + \dots \neq 0$);
  - Yet `(tauP p (t^{1/p}))^(p-1) = (t^{1/p})^(p-1)` holds for **every** prime $p \ge 2$!
- **Parameterized All-Prime Descent (`tauP_fix_mod_pow_descent`):** For all primes $p \ge 2$, all $d \ge 1$, and all $x \in \mathrm{R}_1(p)$, if $v(\tau_p(x) - x) \ge 1/p^d$, then $\exists y \in \mathrm{R}_1(p)$ with $v(x - \phi_p(y)) \ge 1/p^{d+1}$.
- **Global All-Prime `TameEnPred` Reflection (`TameEnPred_asExtEmbed_iff`, `TameEnPred_RCrit_iff_R1`):** For every prime $p \ge 2$, every $n \ge 2$, and every $a \in \mathrm{IsInvPElem}\,p\,(\mathrm{R}_1(p))$:
  $$(\exists U,\; U^{p^n} = \phi_p(a)(1 + U)) \iff (\exists U,\; U^{p^n} = a(1 + U)),$$
  and therefore $T_{p,n}(\mathrm{RCrit}\,p,\, \iota_0(a)) \iff T_{p,n}(\mathrm{R}_1(p),\, a)$. The proof combines `tauP_fix_mod_pow_descent` at $d = 1$ (using $(p^n - 1) \nmid p^k$) with $1/p + 1/p^2 > \mathrm{tameCutoff}(p, n) = \frac{1}{p} + \frac{1}{p(p^n - 1)}$ and Hensel lifting (`R1_tame_En_hensel_solve`).

### Section 2: All-Prime Reverse $\mathcal{L}_{\mathrm{wild}}$-Embedding `psiUltra p` & $\Sigma_1(\mathcal{L}_{\mathrm{wild}})$ / $\Pi_1(\mathcal{L}_{\mathrm{wild}})$ Equivalence
- **Herbrand-window perturbation (`psiMap p m`):** Using `psiQ p m = p*(m + 1) + 1` and `psiEpsExp p m = 1 - psiQ p m / p^(m + 3) ∈ [1/2, 1)`, defines `psiMap p m : R1Quot p →+* R1Quot p` via `mkR1Endo` sending $t^{1/p^N} \mapsto t^{1/p^N}(1 + t^{\varepsilon_m / p^N})$.
- **Exact valuation & algebraic invariants:** `psiMap p m` strictly preserves leading valuations (`psiMap_preserves_leadingVal`), is injective (`psiMap_injective`), reflects divisibility (`psiMap_preserves_dvd`), and preserves `IsInvPElem p` (`psiMap_preserves_isInvPElem`). Passing to the $\omega$-ultrapower gives `psiUltra p : R1Quot p →+* RCritUltra p` with exact preservation of `=`, `∣`, and `IsInvPElem p`.
- **Ray-separation Artin–Schreier reflection (`psiMap_as_reflection_eventually`, `psiUltra_inH_iff`):** For any $a \in \mathrm{IsInvPElem}\,p\,(\mathrm{R}_1(p))$ and any $c \in \mathrm{R}_1(p)$ with $c \notin H_a(\mathrm{R}_1(p))$, for all sufficiently large $m$ the Herbrand-window shift separates the non-zero obstruction ray of $c$ from the critical ray $1$ (introducing a fresh non-canceling ray at `psiQ p m` whenever ray $1$ is the sole obstruction, or keeping the prime-to-$p$ ray $r > 1$ uncollided with `psiQ p m`), forcing $\iota_0(\psi_{p,m}(c)) \notin H_{\iota_0(\psi_{p,m}(a))}(\mathrm{RCrit}\,p)$!
- **All-Prime $\Sigma_1(\mathcal{L}_{\mathrm{wild}})$ / $\Pi_1(\mathcal{L}_{\mathrm{wild}})$ Equivalence (`RCrit_equiv_R1_Sigma1_Pi1_LWild`):** Defining quantifier-free $\mathcal{L}_{\mathrm{wild}}(p)$ formulas `LWildQF p m` (generated by `eq`, `dvd`, `inH`, `not`, `and` over $\mathbb{Z}[X_0, \dots, X_{m-1}]$), we prove both `psiUltra_preserves_LWildQF` and `rcritToUltraPow_preserves_LWildQF` and deduce full bidirectional $\Sigma_1(\mathcal{L}_{\mathrm{wild}})$ and $\Pi_1(\mathcal{L}_{\mathrm{wild}})$ equivalence between `RCrit p` and `R1Quot p` for **all primes $p \ge 2$**.
- **Exact depth & `TameEnPred` preservation (`psiUltra_depth2_and_not_tameEn_tInvP`):** At $p = 2$, `psiUltra 2` preserves `ExactCritDepth2 d` for every $d \in \mathbb{N}$; for every prime $p \ge 2$ and every $n \ge 2$, `¬ TameEnPred p n (RCritUltra p) (psiUltra p (tInvPR1 p))`.

### Section 3: Complete $E_{3,5}$ Dynamics, Arbitrary-$b$ $W_2$ Carry Independence, $p = 3$ Bilinear Collapse & Critical $U^9 = a^2(1 + U^4)$
- **$E_{3,5}$ reflection & 4-state dynamics (`E35_asExtEmbed_iff`, `E35_RCrit_iff_R1`, `E35_critStep2_sq_iff`, `E35_critStep2_all_four_states`):**
  - 1-step linear solver `R1_E35_solve_of_approx` at threshold $7/8 > 6/7$ gives `R1_E35_hensel_invariance`.
  - Using `tauP_fix_mod_pow_descent 2 2` (since $3/28 \notin \mathbb{Z}[1/2]$ forces $v(\tau_2(U) + U) \ge 1/4$, hence $v(U + \phi_2(y)) \ge 1/8$, hence residual valuation $\ge 3/4 + 1/8 = 7/8$), proves exact reflection $E_{3,5}(\phi_2(b)) \iff E_{3,5}(b)$ and $E_{3,5}(\mathrm{RCrit}\,2, \iota_0(b)) \iff E_{3,5}(\mathrm{R}_1(2), b)$.
  - Proves universal period-2 invariance $E_{3,5}(T^2(b)) \iff E_{3,5}(b)$ (`E35_critStep2_sq_iff`, since $v(T^2(b) + b) \ge 7/8$).
  - Proves **all four** truth-table combinations $(E_{3,5}(b), E_{3,5}(T(b))) \in \{(T,F), (F,T), (T,T), (F,F)\}$ are realized in both `R1Quot 2` and `RCrit 2`:
    - $(T, F)$: $b_0 = t^{1/2} + t^{13/16}$ (non-solvability of $T(b_0)$ via telescoping degree-8 ray $q_0 = 3/4$);
    - $(F, T)$: $T(b_0)$ (via `E35_critStep2_sq_iff`);
    - $(T, T)$: $b_1 = U_1^8(1 + U_1^5)$ with $U_1 = t^{1/16}(1 + t^{3/128})$ ($T(b_1)$ solved via `R1_E35_solve_of_approx` at $V_0 = U_1 + t^{3/32}$);
    - $(F, F)$: $t^{1/2}$ (both $t^{1/2}$ and $T(t^{1/2}) = t^{1/2} + t^{3/4}$ refuted via telescoping degree-8 ray $q_0 = 13/16$).
- **Arbitrary-$b$ $W_2$ ($C_4$) carry splitting (`W2_layer1_split_b_sq_in_H_pureRing`, `W2_layer1_split_solution_indep_R1/RCrit`, `W2_both_split_and_nonsplit_R1_and_RCrit`):**
  - Pure-ring identity $(z_0 b)^2 + b^2(z_0 b) = b^2$ whenever $z_0^2 + b z_0 = 1$, giving universal independence of $W_2$ carry splitting from the choice of Layer-1 root $z_0$ in both `R1Quot 2` and `RCrit 2`.
  - Explicit 6-term witness $b_1 = x^4 + x^6 + x^8 + x^9 + x^{11} + x^{14}$ ($x = t^{1/16}$) splitting **both** Layer 1 ($z_0 = 1 + x^2 + b_1 x$) and the $W_2$ carry ($z_1 = x^2$), paired with Layer-1-split, $W_2$-nonsplit witnesses `asExtEmbed 2 (t^{1/4})` in `R1Quot 2` and `toRCrit 2 0 (t^{1/4})` in `RCrit 2`.
- **$p = 3$ bilinear-wild collapse (`p3_asOp_ker_eq_dvd_R1/RCrit`, `p3_bilinear_AS_collapse_R1/RCrit`):** Exact kernel identity $\ker(z \mapsto z^3 - a^2 z) = (a)$ in both `R1Quot 3` and `RCrit 3`, proving that coupled bilinear-wild systems $z_1^3 - a_1^2 z_1 = c_1 \wedge z_2^3 - a_2^2 z_2 = c_2 \wedge z_1 z_2 = d$ collapse to the full $(a_1)$-ball around $z_{10} z_{20}$ whenever $z_{10}$ is a unit.
- **$p = 3$ critical ($\tau = 1$) twisted $\mathbb{F}_9$-AS survival (`RCrit3_crit_U9_a2_U4_never_splits`):** Proves unconditionally that $\neg \exists U \in \mathrm{RCrit}\,3,\; U^9 = \iota_0(t^{1/3})^2(1 + U^4)$ across all stages $K \in \mathbb{N}$ of `RCrit 3` (algebraic reduction to $Z^3 + \beta_3 Z = t^{8/9} \cdot \mathrm{pascalPN}\,3\,2\,K$ and alternating ray-1 telescoping to $0 = 2^K \neq 0$ in $\mathbb{Z}/3\mathbb{Z}$).

### Section 4: All-Prime Vertical Tower Match, Arbitrary-$\alpha$ $H_\alpha + I_\infty = R^*$, Frobenius Self-Similarity, & Non-Isomorphism vs. Ultrapower Realization
- **All-prime, all-$N \ge 1$ Layer-1 splitting (`RCrit_tInvPN_layer1_split`):** For every prime $p \ge 2$ and every $N \ge 1$, $z_0 = \iota_1((\mathrm{pascalPN}\,p\,N\,1)^{-1})$ splits `toRCrit p 0 (t^{1/p^N})` at Layer 1: $z_0^p - \iota_0(t^{1/p^N})^{p-1} z_0 = 1$.
- **All-prime `psiUltra p` infinitesimal $(p-1)$-th power law & sharp $p = 2$ vs. odd-$p$ dichotomy (`psiUltra_tInvP_pow_pred_and_IInf_dichotomy`):** Proves inside `RCritUltra p` the exact mirror of `W10R1MultiOpCRT`'s `rcritToUltraPow_tInvP_sub_IInf_dichotomy`:
  - $(\psi^*(t^{1/p}))^{p-1} - (\mathrm{diag}(\iota_0(t^{1/p})))^{p-1} \in I_\infty(\mathrm{RCrit}^{\mathcal{U}}(p)) \setminus \{0\}$ for **all** primes $p \ge 2$;
  - $\psi^*(t^{1/p}) - \mathrm{diag}(\iota_0(t^{1/p})) \in I_\infty(\mathrm{RCrit}^{\mathcal{U}}(p)) \iff p = 2$.
- **All-prime 6-invariant vertical $p^N$-root tower match (`RCritUltra_R1Ultra_vertical_tower_match_all_prime`):** Simultaneously matches $(u_N, t_N)$ in `R1Ultra p` with $(a_N, b_N)$ in `RCritUltra p` across vertical $p$-th roots, $N=1$ split/nonsplit `IsInvPElem p`, $(p-1)$-th power $I_\infty \setminus \{0\}$, the sharp $p = 2$ vs. odd-$p$ $I_\infty$ dichotomy, all-$n \ge 2$ `¬ TameEnPred`, and all-$N \ge 1$ Layer-1 splitting.
- **All-prime arbitrary-$\alpha$ $H_\alpha + I_\infty = R^*$ (`R1Ultra_H_alpha_add_IInf_eq_univ`, `RCritUltra_H_alpha_add_IInf_eq_univ`):** Upgrades `W9RCritAcidTest`'s $\beta$-only density to arbitrary $\alpha \in \mathrm{IsInvPElem}\,p$ in both ultrapowers.
- **All-prime exact Frobenius self-similarity (`R1_RCrit_and_ultrapower_quot_IInf_frob_self_similar`):** Canonical ring isomorphisms $S / \ker(\mathrm{Frob}) \simeq+* S$ for all four rings $S \in \{\mathrm{R}_1(p), \mathrm{RCrit}(p), \mathrm{R}_1^{\mathcal{U}}(p)/I_\infty, \mathrm{RCrit}^{\mathcal{U}}(p)/I_\infty\}$ for every prime $p \ge 2$.
- **Non-isomorphism vs. bidirectional ultrapower realization (`R1_RCrit_nonIso_and_ultrapower_realization_summary`):** Bundles `¬ Nonempty (R1Quot 2 ≃+* RCrit 2)` (infinite `CritStep2Rel` chain omitted in `R1Quot 2`, realized in `RCrit 2`), realization of that chain in `R1Ultra 2` via `rcritToUltraPow 2`, and realization of the full `LWildQF` + `ExactCritDepth2 0` + all-$n$ `¬ TameEnPred` type of `tInvPR1 2` in `RCritUltra 2` via `psiUltra 2`.

---

## 3. Complete 1-to-1 Public Declaration Ledger (`W11RCritEquivAttack.lean`)

All **64 public declarations** (verified at exact line numbers; zero `private` helpers listed):

| Line | Kind | Declaration | Honest Scope |
|---:|---|---|---|
| L479 | `def` | `mkR1Endo` | Universal `R1Quot p →+* R1Quot p` from any compatible $p^n$-root tower ($g(0)=0, g(n+1)^p=g(n)$) |
| L507 | `theorem` | `mkR1Endo_monomR1` | `mkR1Endo` evaluates on $t^{a/p^n}$ as $g(n)^a$ |
| L520 | `theorem` | `mkR1Endo_inv_pow` | `mkR1Endo` evaluates on $t^{1/p^n}$ as $g(n)$ |
| L533 | `def` | `tauPGen` | All-prime Nottingham generator $t^{1/p^n}(1 + t^{1/p^n})^{-1}$ |
| L575 | `def` | `tauP` | All-prime Galois ring endomorphism `R1Quot p →+* R1Quot p` |
| L578 | `theorem` | `tauP_inv_pow` | `tauP p` on $t^{1/p^n}$ equals `tauPGen p n` |
| L582 | `theorem` | `tauP_mkScalar` | `tauP p` fixes all `ZMod p` scalars |
| L599 | `theorem` | `tauP_iterate_prime` | Exact order $p$: `(tauP p)^[p] x = x` for all primes $p \ge 2$ |
| L634 | `def` | `tauPEquiv` | All-prime Galois ring automorphism `R1Quot p ≃+* R1Quot p` |
| L650 | `theorem` | `tauP_comp_asExtEmbed` | `tauP p (asExtEmbed p x) = asExtEmbed p x` for all primes $p \ge 2$ |
| L726 | `theorem` | `tauP_tInvP_asymmetry` | `tauP p (t^{1/p}) = t^{1/p} ↔ p = 2`, while `(tauP p (t^{1/p}))^(p-1) = (t^{1/p})^(p-1)` for all $p \ge 2$ |
| L869 | `theorem` | `tauP_fix_mod_pow_descent` | Parameterized all-prime descent ($d \ge 1$): $v(\tau_p x - x) \ge 1/p^d \implies \exists y, v(x - \phi_p y) \ge 1/p^{d+1}$ |
| L1141 | `theorem` | `TameEnPred_asExtEmbed_iff` | Global all-prime, all-$n \ge 2$, arbitrary-$a$ reflection of `TameEnPred` along `asExtEmbed p` |
| L1285 | `theorem` | `TameEnPred_RCrit_iff_R1` | Global all-prime, all-$n \ge 2$, arbitrary-$a$ reflection `TameEnPred (RCrit p) (ι₀ a) ↔ TameEnPred (R1Quot p) a` |
| L1312 | `def` | `psiQ` | Prime-to-$p$ ray index `p*(m + 1) + 1` |
| L1343 | `def` | `psiEpsExp` | Perturbation exponent `1 - psiQ p m / p^(m + 3) ∈ [1/2, 1)` |
| L1370 | `def` | `psiEpsR1` | Square-zero perturbation monomial $t^{\varepsilon_m} \in \mathrm{R}_1(p)$ |
| L1373 | `theorem` | `psiEpsR1_sq` | `(psiEpsR1 p m)^2 = 0` |
| L1380 | `def` | `psiGen` | Herbrand-window generator $t^{1/p^n}(1 + t^{\varepsilon_m / p^n})$ |
| L1405 | `def` | `psiMap` | All-prime Herbrand-window ring endomorphism `R1Quot p →+* R1Quot p` |
| L1408 | `theorem` | `psiMap_inv_pow` | `psiMap p m` on $t^{1/p^n}$ equals `psiGen p m n` |
| L1413 | `theorem` | `psiMap_monomR1` | `psiMap p m` on $t^{a/p^n}$ equals `psiGen p m n ^ a` |
| L1418 | `theorem` | `psiMap_mkScalar` | `psiMap p m` fixes all `ZMod p` scalars |
| L1464 | `theorem` | `psiMap_preserves_leadingVal` | Exact preservation of `HasLeadingVal p q` under `psiMap p m` |
| L1515 | `theorem` | `psiMap_injective` | Injectivity of `psiMap p m` |
| L1524 | `theorem` | `psiMap_preserves_dvd` | Exact divisibility preservation/reflection under `psiMap p m` |
| L1548 | `theorem` | `psiMap_preserves_isInvPElem` | `IsInvPElem p` preservation under `psiMap p m` |
| L1568 | `def` | `psiUltra` | All-prime reverse ultrapower embedding `R1Quot p →+* RCritUltra p` |
| L1579 | `theorem` | `psiUltra_injective` | Injectivity of `psiUltra p` |
| L1584 | `theorem` | `psiUltra_preserves_dvd` | Exact divisibility preservation/reflection along `psiUltra p` |
| L1606 | `theorem` | `psiUltra_preserves_isInvPElem_iff` | Exact `IsInvPElem p` preservation/reflection along `psiUltra p` |
| L1963 | `theorem` | `psiMap_as_reflection_eventually` | All-prime ray-separation Artin–Schreier reflection for all sufficiently large $m$ |
| L2375 | `theorem` | `psiUltra_inH_iff` | Exact binary Artin–Schreier predicate reflection along `psiUltra p` for arbitrary $a \in \mathrm{IsInvPElem}\,p, c \in \mathrm{R}_1(p)$ |
| L2404 | `inductive` | `LWildQF` | Quantifier-free $\mathcal{L}_{\mathrm{wild}}(p)$ formulas (`eq`, `dvd`, `inH`, `not`, `and`) |
| L2412 | `def` | `LWildQF.eval` | Semantics of `LWildQF p m` in any commutative ring |
| L2437 | `theorem` | `psiUltra_preserves_LWildQF` | Exact preservation/reflection of all `LWildQF p m` along `psiUltra p` |
| L2521 | `theorem` | `LWildQF_germ_iff` | Łoś's theorem for `LWildQF p m` on any $\omega$-ultrapower |
| L2615 | `theorem` | `rcritToUltraPow_preserves_LWildQF` | Exact preservation/reflection of all `LWildQF p m` along `rcritToUltraPow p` |
| L2712 | `theorem` | `RCrit_equiv_R1_Sigma1_Pi1_LWild` | **Headline:** All-prime bidirectional $\Sigma_1(\mathcal{L}_{\mathrm{wild}})$ & $\Pi_1(\mathcal{L}_{\mathrm{wild}})$ equivalence between `RCrit p` and `R1Quot p` |
| L2747 | `theorem` | `psiUltra_depth2_and_not_tameEn_tInvP` | `psiUltra 2` preserves `ExactCritDepth2 d`; `psiUltra p (t^{1/p})` fails `TameEnPred p n` for all $p \ge 2, n \ge 2$ |
| L2960 | `def` | `E35Pred` | Nonlinear predicate $\exists U,\; U^8 = b(1 + U^5)$ |
| L3012 | `theorem` | `R1_E35_solve_of_approx` | 1-step linear exact solver for `E35Pred` from residual valuation $\ge 7/8$ |
| L3064 | `theorem` | `R1_E35_hensel_invariance` | `E35Pred` invariance under perturbations of valuation $\ge 7/8$ |
| L3084 | `theorem` | `E35_asExtEmbed_iff` | Exact reflection `E35Pred (asExtEmbed 2 b) ↔ E35Pred b` via `tauP_fix_mod_pow_descent 2 2` |
| L3215 | `theorem` | `E35_RCrit_iff_R1` | Exact reflection `E35Pred (RCrit 2) (ι₀ b) ↔ E35Pred (R1Quot 2) b` |
| L3237 | `theorem` | `E35_critStep2_sq_iff` | Universal period-2 invariance `E35Pred (T^2 b) ↔ E35Pred b` |
| L3782 | `theorem` | `E35_critStep2_all_four_states` | Complete realization of all 4 Boolean states `(T,F), (F,T), (T,T), (F,F)` for `(E_{3,5}(b), E_{3,5}(T b))` in both `R1Quot 2` and `RCrit 2` |
| L3817 | `theorem` | `W2_layer1_split_b_sq_in_H_pureRing` | Pure-ring identity $(z_0 b)^2 + b^2(z_0 b) = b^2$ for any Layer-1 root $z_0$ |
| L3911 | `theorem` | `W2_layer1_split_solution_indep_R1` | Universal $W_2$ carry independence from Layer-1 root $z_0$ in `R1Quot 2` |
| L3933 | `theorem` | `W2_layer1_split_solution_indep_RCrit` | Universal $W_2$ carry independence from Layer-1 root $z_0$ in `RCrit 2` |
| L3985 | `theorem` | `W2_both_split_and_nonsplit_R1_and_RCrit` | Explicit Layer-1-split witnesses with both $W_2$-split and $W_2$-nonsplit carries in both `R1Quot 2` and `RCrit 2` |
| L4124 | `theorem` | `p3_asOp_ker_eq_dvd_R1` | Exact kernel $\ker(z \mapsto z^3 - a^2 z) = (a)$ in `R1Quot 3` |
| L4154 | `theorem` | `p3_asOp_ker_eq_dvd_RCrit` | Exact kernel $\ker(z \mapsto z^3 - a^2 z) = (a)$ in `RCrit 3` |
| L4211 | `theorem` | `p3_bilinear_AS_collapse_R1` | Bilinear-wild product $z_1 z_2 = d$ collapse in `R1Quot 3` (unit $z_{10}$) |
| L4220 | `theorem` | `p3_bilinear_AS_collapse_RCrit` | Bilinear-wild product $z_1 z_2 = d$ collapse in `RCrit 3` (unit $z_{10}$) |
| L4237 | `theorem` | `RCrit3_crit_U9_a2_U4_never_splits` | Unconditional non-splitting of $U^9 = \iota_0(t^{1/3})^2(1 + U^4)$ across all stages of `RCrit 3` |
| L4650 | `theorem` | `RCrit_tInvPN_layer1_split` | All-prime, all-$N \ge 1$ Layer-1 splitting of `toRCrit p 0 (t^{1/p^N})` |
| L4806 | `theorem` | `psiUltra_tInvP_pow_pred_and_IInf_dichotomy` | All-prime `psiUltra p` $(p-1)$-th power $I_\infty \setminus \{0\}$ law & sharp $p=2$ vs. odd-$p$ $I_\infty$ dichotomy |
| L4922 | `theorem` | `RCritUltra_R1Ultra_vertical_tower_match_all_prime` | **Headline:** All-prime 6-invariant infinite vertical $p^N$-root tower match between `RCritUltra p` and `R1Ultra p` |
| L5132 | `theorem` | `R1Ultra_H_alpha_add_IInf_eq_univ` | All-prime arbitrary-$\alpha \in \mathrm{IsInvPElem}\,p$ density $H_\alpha + I_\infty = \mathrm{R}_1^{\mathcal{U}}(p)$ |
| L5167 | `theorem` | `RCritUltra_H_alpha_add_IInf_eq_univ` | All-prime arbitrary-$\alpha \in \mathrm{IsInvPElem}\,p$ density $H_\alpha + I_\infty = \mathrm{RCrit}^{\mathcal{U}}(p)$ |
| L5224 | `def` | `frobRingHom` | Explicit Frobenius ring endomorphism $x \mapsto x^p$ on any characteristic-$p$ commutative ring |
| L5277 | `theorem` | `R1_RCrit_and_ultrapower_quot_IInf_frob_self_similar` | All-prime exact Frobenius self-similarity $S/\ker(\mathrm{Frob}) \simeq+* S$ across `R1Quot p`, `RCrit p`, `R1Ultra p / IInfUltra p`, `RCritUltra p / IInfRCritUltra p` |
| L5367 | `theorem` | `R1_RCrit_nonIso_and_ultrapower_realization_summary` | `¬ Nonempty (R1Quot 2 ≃+* RCrit 2)` vs. bidirectional ultrapower realization via `rcritToUltraPow 2` and `psiUltra 2` |

---

## 4. Verification & Hygiene Audit

- **Lean 4 Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W11RCritEquivAttack.lean` → **exit 0**, **0 errors**, **0 warnings**, **0 info** (no `lake build` invoked).
- **Comment-Inclusive Hygiene Scan:** 0 hits across all 5,479 lines (including comments and docstrings) for every forbidden token (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `maxHeartbeats`, `set_option`).
- **Exhaustive Axiom Audit (`#print axioms` on 64/64 public declarations):** 100% strictly $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.
- **Python Probes:** All 3 scripts (`probe_01`, `probe_02`, `probe_03`) exit 0 under `/opt/homebrew/bin/python3 -W error`.
- **Owned Paths Only:** Strictly touched only `W11RCritEquivAttack.lean` and `Wave11/rcrit_equiv_attack/{REPORT.md, probe_01..03.py}`.

---

## 5. Explicit Epistemic Honesty — Exact Remaining Open Problem for Full `RCrit p ≡ R1Quot p`

What **IS** unconditionally proved here:
- All-prime bidirectional $\Sigma_1(\mathcal{L}_{\mathrm{wild}})$ and $\Pi_1(\mathcal{L}_{\mathrm{wild}})$ equivalence (`RCrit_equiv_R1_Sigma1_Pi1_LWild`), where $\mathcal{L}_{\mathrm{wild}}(p)$ includes arbitrary nonlinear polynomials, divisibility, `IsInvPElem p`, and positive + negative binary Artin–Schreier predicates $P_{\mathrm{AS}}(f, g)$;
- Exact reflection along `asExtEmbed p` and into `RCrit p` for all-prime, all-$n \ge 2$, arbitrary-$a$ `TameEnPred`, for $p = 2$ `E35Pred` (with all 4 `(E35, E35 ∘ T)` states), for arbitrary-$b$ $W_2$ carry splitting (both split and nonsplit), and for $p = 3$ bilinear-wild products and the critical twisted $\mathbb{F}_9$-AS curve $U^9 = a^2(1+U^4)$;
- Exact all-prime 6-invariant infinite vertical $p^N$-root tower matching between `RCritUltra p` and `R1Ultra p`, all-prime arbitrary-$\alpha$ density $H_\alpha + I_\infty = R^*$, and all-prime Frobenius self-similarity on $R^* / I_\infty$.

What **REMAINS OPEN** (NOT claimed proved):
1. **Full arbitrary-quantifier-depth elementary equivalence $\mathrm{RCrit}\,p \equiv \mathrm{R}_1(p)$** (and even full existential closedness of `psiUltra p : R1Quot p →+* RCritUltra p` on **arbitrary** multivariable polynomial systems $P(\bar x, \bar y) = 0$ outside $\mathcal{L}_{\mathrm{wild}}(p)$).
2. Specifically, while `rcritToUltraPow p : RCrit p →+* R1Ultra p` IS unconditionally existentially closed for ALL multivariable polynomial systems (`W10R1MultiOpCRT`), proving full **$\Sigma_2(\mathcal{L}_{\mathrm{ring}})$ equivalence** (or constructing a back-and-forth saturation isomorphism `RCritUltra p ≅ R1Ultra p` under CH) requires either:
   - proving existential closedness of `psiUltra p` (or a refined reverse embedding `R1Quot p →+* RCritUltra p`) on arbitrary nonlinear systems $P(\bar x, \bar y) = 0$ — in particular controlling arbitrary high-degree nonlinear equations in the top $I_\infty$-band; **or**
   - discovering a genuinely higher-quantifier-depth ($\Sigma_3/\Pi_3$ or arbitrary-curve $\Sigma_2$) separator outside $\mathcal{L}_{\mathrm{wild}}(p)$ that breaks `psiUltra p`.
   Note also that by `R1_RCrit_and_ultrapower_quot_IInf_frob_self_similar` and `R1Ultra_H_alpha_add_IInf_eq_univ` / `RCritUltra_H_alpha_add_IInf_eq_univ`, any isomorphism of ultrapowers must carefully track the square-zero extension $0 \to I_\infty \to R^* \to R^* / I_\infty \to 0$ (where $R^*/I_\infty$ kills $1 \notin H_\alpha$ for every $\alpha \in \mathrm{IsInvPElem}\,p$, so the wild splitting obstruction lives strictly in the $I_\infty$-extension cocycle!).
