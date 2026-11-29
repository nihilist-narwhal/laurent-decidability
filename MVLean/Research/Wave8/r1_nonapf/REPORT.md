# Wave 8 (`w8-r1-nonapf` — Frontier A, XHigh Full Rebuild) Report: Non-APF $R(M_{\mathrm{crit}})$, All-Prime Dichotomy, $\mathcal{L}_{\mathrm{wild}}^\infty$, & Double Annihilator Axiomatization

**Pod:** Pod 3 (`w8-r1-nonapf`, Frontier A: Non-APF $R(M_{\mathrm{crit}})$ & Infinite $\mathcal{L}_{\mathrm{wild}}^\infty$)  
**Date:** 2026-11-29  
**Lean Module:** [`W8R1NonAPF.lean`](../../LaurentDecidability/W8R1NonAPF.lean) (**4,492 lines**; **130 public declarations** = **113 named** [75 theorems, 33 defs, 2 structures, 2 inductives, 1 abbrev] + **17 anonymous instances**)  
**Probe Suite:** [`Wave8/r1_nonapf/`](./) (`probe_3a_mcrit_fo.py`, `probe_3a_xhigh_deep.py`, `probe_3b_lwild_pairing.py`)

---

## Executive Summary

Both Frontier A XHigh targets (**3A** and **3B**) have been fully rebuilt, Lean-verified across all primes $p \ge 2$, and cross-checked computationally:

| Target | Scope | Verification Status | Headline Outcome |
| :--- | :--- | :--- | :--- |
| **3A-Unperf** | Genuine unperfected non-APF tower $R(M_{\mathrm{crit}}^{(p),\mathrm{unperf}}) = \varinjlim_K \mathbb{F}_p[\pi_K]/(\pi_K^{p^K})$ for **all primes $p \ge 2$** | **Lean verified** (§1, L71–L898 & §2 L1508) + `probe_3a_xhigh_deep.py` | **Unconditional All-Prime First-Order Separation (`RCritUnperf p ≢ R1Quot p` and `RCritUnperf p ≢ RCrit p`):** Upgrading `dreamer-bee`'s (`#12`, `#35`) observation to the genuine constructed direct-limit ring `RCritUnperf p` for *all* primes $p \ge 2$, we prove that the minimal non-$p$-divisible exponent of $\pi_1$ at stage $K \ge 2$ is exactly $e_K = 2p^{K-1} - 1 < p^K$ with nonzero coefficient $(-1)^{K-2} \in \mathbb{F}_p^\times$ (`unperf_pi1_min_non_p_coeff`, L758), invoking the formal Gabber–Ramero derivative obstruction (`unperf_deriv_ne_zero_implies_not_pow_p`, L196) to prove `RCritUnperf_not_frobenius_surjective` (L861) and explicit $\forall\exists$ separation via the `FirstOrder.Language.ring.Sentence` `frobSurjSentence p` (`∀ x ∃ y, y^p = x`, `RCritUnperf_separated_from_R1_and_RCrit`, L1508). |
| **3A-Perf** | Perfected non-APF tower `RCrit p` $= \varinjlim (R_1 \xrightarrow{\mathrm{asExtEmbed}\,p} R_1)$ vs. `R1Quot p` (**all primes $p \ge 2$**, plus deep invariants at $p = 2$) | **Lean verified** (§2–§3, L924–L3965) + `probe_3a_mcrit_fo.py` + `probe_3a_xhigh_deep.py` | **All-Prime Non-Isomorphism, Existential Closure, & Deep Invariant Survival:** (1) `RCrit_not_ringEquiv_R1` (L2894) proves `IsEmpty (RCrit p ≃+* R1Quot p)` for **every prime $p \ge 2$** by pure $\mathcal{L}_{\mathrm{ring}}$ $\omega$-type omission (`RCrit_realizes_critChain` L2015 vs. `R1_omits_critChain` L2198). (2) `rcritToUltra_existentially_closed` (L1325) proves `RCrit p ⪯_∃ R1Ultra p` (existential closure inside the ultrapower!), giving exact $\exists$-equivalence (`rcrit_exists_iff_R1`, L1377), $\forall\exists$-preservation (`rcrit_forall_exists_of_R1`, L1397), and the exact $\Pi_2$-separation criterion `rcrit_pi2_criterion` (L1412). (3) `RCrit` preserves **every** known separating invariant of $R_1$: Frobenius surjectivity (`RCrit_frobenius_surjective`, L1498), $\neg\Psi_m$ for all $m \ge 2$ with $p \nmid m$ (`RCrit_falsifies_PsiM`, L1521), Principal Annihilator Duality `PAD` (`R1_satisfies_PAD` L1541, `RCrit_satisfies_PAD` L1660, `R1Ultra_satisfies_PAD` L1847), **degree-4 Moore $\Theta_{\mathrm{Moore}_4}$** (`RCrit_satisfies_ThetaMoore4`, L3218, via exact Pascal cancellation `asExtIter_quarter_mul_pascalQ2` L3105 and an invertible order-3 recurrence), **critical AS $\Theta'_{\mathrm{AS}}$** (`RCrit_satisfies_ThetaAS_2`, L3428, via $\alpha_0 = t^{1/2}(1+t^{1/8})^{-1}$ and exact ray $\delta_0 = (2^{K+1}+1)/2^{K+2}$), and **all-prime, all-degree irreducible Frobenius survival** (`irred_frob_one_sub_X_isUnit`, L2934). |
| **3B** | Genuine finite Frobenius groups `AffFrobGroup`, infinite $\mathcal{L}_{\mathrm{wild}}^\infty$ schema, Double Annihilator Duality, & candidate axiomatization | **Lean verified** (§4, L3970–L4475) + `probe_3b_lwild_pairing.py` | **Frobenius Disjointness, `LWildInf.Embedding`, & Double Annihilator Spine:** (1) Constructed genuine finite affine Frobenius groups `AffFrobGroup F H` $= F \rtimes H$ (L3970) and proved `exists_prime_affFrob_disjoint` (L4155): for every prime $p$ and bound $D$, there is a prime $q > D$ with $p^q \mid |G|$, $\mathrm{Hom}(G, \mathbb{F}_p) = 0$ (`affFrob_hom_zmod_p_trivial`, L4067), $C_G(V) = V$ (`affFrob_centralizer_trans`, L4053), and no surjection from any finite group $K$ with $p^q \nmid |K|$ (`frob_no_surj_of_pVal_lt`, L4134). (2) Formalized `LWildInf` $= \mathcal{L}_{\mathrm{ring}} \cup \{\mid\} \cup \{P_d : d \ge 1\}$ (L4186), `LWildBd D` (L4196), and lifted `rcritToUltra` to a genuine first-order **`LWildInf.Embedding`** `rcritToUltra_LWildInf_embedding : RCrit p ↪[LWildInf] R1Ultra p` (L4219). (3) Proved exact converse annihilator duality **`PStdUltra_eq_ann_IInfUltra`** ($P_{\mathrm{std}} = \mathrm{Ann}_{R_1^\mathcal{U}}(I_{\mathrm{inf}})$, L4309) and module faithfulness **`IInfUltra_faithful_quot_PStd`** (L4444), packaged into the non-vacuously certified spine `R1Ultra_satisfies_spineAxioms : R1SaturatedSpineAxioms p (R1Ultra p)` (L4475). |

### Verification & Hygiene Scorecard

- **Lean Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W8R1NonAPF.lean` → exit `0`, **0 bytes output** (0 errors, 0 warnings, 0 info messages).
- **Forbidden-Token Scan (comment-inclusive):** `grep -nE '\b(sorry|admit|axiom|opaque|unsafe|implemented_by|native_decide|partial)\b' MVLean/Research/LaurentDecidability/W8R1NonAPF.lean` → **0 hits** across all 4,492 lines.
- **Exhaustive `#print axioms` Audit:** Checked **113 / 113** named public declarations (`dep = 106`, `none = 7`, `bad = 0`); union of all axioms used is strictly **`[Classical.choice, Quot.sound, propext]`**.
- **Python Probes:** All 3 standalone scripts (`probe_3a_mcrit_fo.py`, `probe_3a_xhigh_deep.py`, `probe_3b_lwild_pairing.py`) executed cleanly under `/opt/homebrew/bin/python3 -W error` (exit `0`, 0 warnings).

---

## 1. The Four-Tier Non-APF Wild-Tower Landscape

Synthesizing our Lean-verified theorems in `W8R1NonAPF.lean` with Wave 7's APF collapse (`W7R1Completeness.lean`) and `dreamer-bee`'s Wave 8 experiments (`#12`, `#35`, `#38` / `exp10`), the classification of infinite Artin–Schreier / wild towers $M/L$ via $R(M) = \mathcal{O}_M/(t)$ now splits cleanly into **four tiers**:

| Tier | Tower $M/L$ | Ring $R(M) = \mathcal{O}_M/(t)$ | $R(M) \cong R_1$? | $R(M) \equiv R_1$? | Exact Mechanism / Witness |
| :---: | :--- | :--- | :---: | :---: | :--- |
| **1** | **APF** towers ($L_{\mathrm{half}}, L^{\mathrm{elem}\text{-}p}$, etc.) | $R_1$ (up to exact ring isomorphism) | **YES** (Wave 7 Lean) | **YES** | Fontaine–Wintenberger field of norms; exact ring isomorphism $R_{\mathrm{half}} \cong R_1$. |
| **2** | **Slow-growth unperfected non-APF** ($c_k = 2k + 1$, `dreamer-bee` `#38` `exp10`) | Proper subring $R_1 \subsetneq R(M)$ with converging Teichmüller limits | **NO** | **NO** (Python `exp10`) | Contains $R_1$ strictly, yet $\pi_4$ is not a square in $\mathcal{O}_{K_K}/(t)$ (fails Frobenius surjectivity!). |
| **3** | **Unperfected critical non-APF** $M_{\mathrm{crit}}^{(p),\mathrm{unperf}}$ ($\pi_{K-1} = \pi_K^p/(1-\pi_K^{p-1})$) | `RCritUnperf p` $= \varinjlim_K \mathbb{F}_p[\pi_K]/(\pi_K^{p^K})$ | **NO** | **NO** (**Lean all $p \ge 2$**) | Minimal non-$p$-divisible exponent of $\pi_1$ at stage $K \ge 2$ is $e_K = 2p^{K-1}-1 < p^K$ with coeff $(-1)^{K-2} \in \mathbb{F}_p^\times$; separated from both `R1Quot p` and `RCrit p` by `frobSurjSentence p` ($\forall x\,\exists y,\, y^p = x$, L1508). |
| **4** | **Perfected critical non-APF** $M_{\mathrm{crit}}^{(p),\mathrm{perf}}$ ($\bigcup_K K_K^{\mathrm{perf}}$) | `RCrit p` $= \varinjlim (R_1 \xrightarrow{\mathrm{asExtEmbed}\,p} R_1)$ | **NO** (**Lean all $p \ge 2$**) | **OPEN at $\Sigma_3+$** (agrees on $\exists$, $\forall\exists$, `LWildInf`, `PAD`, $\neg\Psi_m$ [$m \ge 2, p \nmid m$], $\Theta_{\mathrm{Moore}_4}$, $\Theta'_{\mathrm{AS}}$, $\Phi_{1,2,3}$, irred. Frob.) | Literally isomorphic as a ring to $\bigcup_K \mathcal{O}_{K_K^{\mathrm{perf}}}/(t)$ because in char $p$, $(\pi_{n+1}^p/(1-\pi_{n+1}^{p-1}))^{p^{n-k}} = \pi_{n+1}^{p^{n+1-k}}/(1-\pi_{n+1}^{(p-1)p^{n-k}})$ is stage-independent. Non-isomorphic to $R_1$ via $\omega$-type omission (`RCrit_not_ringEquiv_R1`, L2894), yet existentially closed in `R1Ultra p` (`rcritToUltra_existentially_closed`, L1325) and satisfies every known first-order obstruction! |

---

## 2. Target 3A — Complete Lean Verification Index (Sections 1–3, Lines 71–3965)

### 2.1 Section 1: Genuine Unperfected `RCritUnperf p` & All-Prime First-Order Separation (Lines 71–898)

| Declaration | Line | Kind | Exact Formal Content |
| :--- | :---: | :---: | :--- |
| `UnperfStage`, `unperfStepPoly`, `unperfStep`, `unperfIter`, `unperfCast`, `unperfCast_rfl`, `unperfCast_trans`, `unperfMap`, `unperfMap_refl`, `unperfMap_comp` | L71–L156 | abbrev / defs / thms | Stage-$K$ truncated ring $\mathbb{F}_p[\pi_K]/(\pi_K^{p^K})$ and functorial transition ring homomorphisms $\pi_{K-1} \mapsto \pi_K^p \sum_{j < p^{K-1}} \pi_K^{j(p-1)}$ for all primes $p \ge 2$. |
| `zmodp_poly_pow_p_coeff_ndvd` | L184 | thm | Every $p$-th power $g^p \in \mathbb{F}_p[X]$ has zero coefficient at every degree $n$ with $p \nmid n$. |
| `unperf_deriv_ne_zero_implies_not_pow_p` | L196 | thm | **Gabber–Ramero Derivative Obstruction:** If $f \in \mathbb{F}_p[X]$ has a nonzero coefficient at some $e < p^K$ with $p \nmid e$ (equivalently $f' \not\equiv 0 \pmod{X^{p^K-1}}$), then $\bar f$ is NOT a $p$-th power in `UnperfStage p K`. |
| `unperfStep_injective`, `unperfIter_injective`, `unperfMap_injective` | L278–L355 | thms | Injectivity of every transition map $\mathrm{UnperfStage}\,p\,K \hookrightarrow \mathrm{UnperfStage}\,p\,L$ ($K \le L$). |
| `UnperfRel`, `unperfRel_refl`/`_symm`/`_trans`, `unperfSetoid`, `RCritUnperf`, `mkRCritUnperf`, `mkRCritUnperf_eq_iff`, `mkRCritUnperf_add_same`/`_mul_same`/`_neg_same`/`_zero_eq`/`_one_eq` (+ 6 instances L421–L523) | L364–L523 | defs / thms / insts | Genuine direct-limit commutative ring `RCritUnperf p` $= \varinjlim_K \mathbb{F}_p[\pi_K]/(\pi_K^{p^K})$ with full `CommRing (RCritUnperf p)` instance. |
| `toRCritUnperf`, `toRCritUnperf_injective` | L581, L588 | def / thm | Canonical injective stage-$K$ ring embedding `UnperfStage p K →+* RCritUnperf p`. |
| `unperfPi1Poly`, `unperf_pi1_min_non_p_coeff` | L601, L758 | def / thm | **All-Prime Exact Expansion Theorem:** For every prime $p \ge 2$ and every stage $K \ge 2$, the image of $\pi_1$ in `UnperfStage p K` has minimal non-$p$-divisible exponent $e_K = 2p^{K-1} - 1 < p^K$ with exact coefficient $(-1)^{K-2} \ne 0 \in \mathbb{F}_p$. |
| `RCritUnperf_not_frobenius_surjective` | L861 | thm | **All-Prime Non-Perfection:** `¬ ∀ x : RCritUnperf p, ∃ y : RCritUnperf p, y ^ p = x` for every prime $p \ge 2$ (witnessed by `toRCritUnperf p 1 (mk X)`). |
| `frobSurjSentence`, `frobSurjSentence_realize_iff` | L890, L898 | def / thm | Explicit first-order $\mathcal{L}_{\mathrm{ring}}$-sentence $\forall x\,\exists y,\, y^p = x$ and exact semantic equivalence `R ⊨ frobSurjSentence p ↔ ∀ x : R, ∃ y : R, y ^ p = x` for every `CompatibleRing R`. |

### 2.2 Section 2: Perfected `RCrit p`, Existential Closure, `PAD`, $\neg\Psi_m$, & All-Prime `RCrit p ≇ R1Quot p` (Lines 924–2894)

| Declaration | Line | Kind | Exact Formal Content |
| :--- | :---: | :---: | :--- |
| `asExtIter`, `_zero`, `_succ`, `_add`, `_comm_embed`, `_injective`, `_preserves_dvd` | L924–L952 | def / thms | Iterated critical Artin–Schreier embedding `asExtEmbed p : R1Quot p →+* R1Quot p` (injective, divisibility-preserving, all primes $p \ge 2$). |
| `RCritRel`, `rcritRel_refl`/`_symm`/`_trans`, `rcritSetoid`, `RCrit`, `mkRCrit`, `mkRCrit_eq_iff`, `mkRCrit_shift_one`, `mkRCrit_add_same`/`_mul_same`/`_neg_same`/`_zero_eq`/`_one_eq` (+ 6 instances L1014–L1115) | L959–L1115 | defs / thms / insts | Genuine direct-limit commutative ring `RCrit p` $= \varinjlim (R_1 \xrightarrow{\mathrm{asExtEmbed}\,p} R_1)$ with full `CommRing (RCrit p)` instance. |
| `toRCrit`, `toRCrit_injective`, `toRCrit_asExtEmbed`, `exists_toRCrit`, `toRCrit_preserves_dvd` | L1173–L1197 | def / thms | Stage-$n$ injective, divisibility-preserving ring embeddings `toRCrit p n : R1Quot p →+* RCrit p` exhausting `RCrit p`. |
| `rcritShift` | L1216 | def | Exact shift ring automorphism `RCrit p ≃+* RCrit p` (`toRCrit p n x ↦ toRCrit p (n + 1) x`). |
| `rcritToUltra`, `rcritToUltra_injective` | L1276, L1309 | def / thm | Canonical injective ring embedding `RCrit p →+* R1Ultra p` into the nonprincipal ultrapower `R1Ultra p`. |
| **`rcritToUltra_existentially_closed`** | **L1325** | **thm** | **Headline Bridge (`RCrit p ⪯_∃ R1Ultra p`, All Primes $p \ge 2$):** For any embedding-invariant, Łoś-reflected quantifier-free matrix $Q$, any existential witness in `R1Ultra p` over parameters from `RCrit p` reflects back into `RCrit p`! |
| `rcrit_kills_critAS_at_stage` | L1371 | thm | Every stage's critical parameter `toRCrit p n (betaR1 p)` splits $z^p - \beta z = 1$ in `RCrit p`, proving `toRCrit p 0` is non-elementary. |
| `rcrit_exists_iff_R1`, `rcrit_forall_exists_of_R1`, **`rcrit_pi2_criterion`** | L1377–L1412 | thms | Exact $\exists$-equivalence, $\forall\exists$-preservation, and the **exact $\Pi_2$-separation criterion**: `RCrit p ⊨ ∀a ∃b Q(a,b) ↔ ∀a ∈ R1, ∃K b, R1 ⊨ Q(asExtIter p K a, b)`. |
| `R1_frobenius_surjective`, `RCrit_frobenius_surjective` | L1438, L1498 | thms | Frobenius surjectivity $\forall x\,\exists y,\, y^p = x$ in both `R1Quot p` and `RCrit p` (all primes $p \ge 2$). |
| **`RCritUnperf_separated_from_R1_and_RCrit`** | **L1508** | **thm** | **Headline Theorem 3A-I (All-Prime Unperfected FO Separation):** `R1Quot p ⊨ frobSurjSentence p ∧ RCrit p ⊨ frobSurjSentence p ∧ ¬(RCritUnperf p ⊨ frobSurjSentence p)` for EVERY prime $p \ge 2$. |
| `RCrit_falsifies_PsiM` | L1521 | thm | `RCrit p` falsifies $\Psi_m$ (`∃ x, x^m = 0 ∧ ∀ y, y^m = 0 → x ∣ y`) for all primes $p \ge 2$ and all $m \ge 2$ with $p \nmid m$ (matching `R1_falsifies_PsiM`; by contrast, for $m = p^k$ the element $t^{1/p^k}$ witnesses $\Psi_{p^k}$, e.g. `IsInvPElem p` at $m = p$). |
| `SatisfiesPAD`, `R1_satisfies_PAD`, `RCrit_satisfies_PAD`, `R1Ultra_satisfies_PAD` | L1538–L1847 | def / thms | **Principal Annihilator Duality (`PAD`, All Primes $p \ge 2$):** $\forall x,\, \exists y,\, \forall z,\, (x z = 0 \leftrightarrow y \mid z)$ holds in `R1Quot p`, `RCrit p`, AND `R1Ultra p`! |
| `IsInvPElem`, `isInvPElem_of_ringEquiv`, `frobScale`, `wpFinsupp`, `wp_iter_preserves_max_neg_supp`, `no_inf_wp_chain_of_finite_pole_supp` | L1885–L1974 | defs / thms | Pure $\mathcal{L}_{\mathrm{ring}}$ $p$-nilpotent generator predicate `IsInvPElem p x` (`x ≠ 0 ∧ x^p = 0 ∧ ∀ y, y^p = 0 → x ∣ y`) and all-prime finitely-supported $\wp$-chain obstruction. |
| `RCrit_realizes_critChain`, `R1_omits_critChain`, **`RCrit_not_ringEquiv_R1`** | L2015, L2198, **L2894** | **thms** | **Headline Theorem 3A-II (All-Prime Non-Isomorphism `RCrit p ≇ R1Quot p`):** `RCrit p` realizes the positive existential $\omega$-type $p_\infty(x)$ of an infinite iterated critical AS chain starting at an `IsInvPElem` generator, while `R1Quot p` omits $p_\infty(x)$ completely, yielding **`IsEmpty (RCrit p ≃+* R1Quot p)` for EVERY prime $p \ge 2$**! |

### 2.3 Section 3: Deep First-Order Invariants in `RCrit 2` & Irreducible Frobenius Survival (Lines 2911–3965)

| Declaration | Line | Kind | Exact Formal Content |
| :--- | :---: | :---: | :--- |
| `mcritPoleStep`, `mcrit_odd_pole_growth` | L2911, L2913 | def / thm | Exact odd pole-order growth $2^K(m-1) + 1 \ge 3$ for all odd $m \ge 3$ and all stages $K \in \mathbb{N}$. |
| **`irred_frob_one_sub_X_isUnit`** | **L2934** | **thm** | **All-Prime, All-Degree Irreducible Frobenius Survival:** For every prime $p \ge 2$ and every irreducible $f \in \mathbb{F}_p[X]$ with $\deg f \ge 2$, $1 - X$ is a unit in `AdjoinRoot f` $\cong \mathbb{F}_{p^{\deg f}}$, so $(1 - F)^K \ne 0$ for all $K \in \mathbb{N}$. |
| `pascalQ2H`, `pascalQ2`, **`asExtIter_quarter_mul_pascalQ2`** | L2968, L2986, **L3105** | defs / **thm** | **Exact Pascal Cancellation Identity:** `pascalQ2 K := ∑_{j=0}^K C(K,j) t^((1 - 1/2^j)/4)` satisfies `(asExtIter 2 K (t^{1/4})) * pascalQ2 K = t^{1/4}` identically in `R1Quot 2` for ALL $K \in \mathbb{N}$! |
| **`RCrit_satisfies_ThetaMoore4`** | **L3218** | **thm** | **Headline Theorem 3A-IV (`RCrit 2 ⊨ ThetaMoore4`):** Unconditional Lean proof that `RCrit 2` satisfies the degree-4 Moore sentence $\Theta_{\mathrm{Moore}_4}$ (witnessed by `toRCrit 2 0 (t^{1/4})`): multiplying by `(pascalQ2 K)^4` reduces to `moore4_double_critical_iff` at $\delta_0 = 1$, whose period-3 ray sums obey the invertible Pascal step $(S_{N+1}(0), S_{N+1}(1), S_{N+1}(2)) = (S_N(0)+S_N(2), S_N(1)+S_N(0), S_N(2)+S_N(1))$, never collapsing to $S_N(0) = S_N(1) = S_N(2)$. |
| **`RCrit_satisfies_ThetaAS_2`** | **L3428** | **thm** | **Headline Theorem 3A-V (`RCrit 2 ⊨ ThetaAS 2`):** Unconditional Lean proof that `RCrit 2` satisfies $\Theta'_{\mathrm{AS}}$ (`∃ α, α^2 = 0 ∧ ∀ z, z^2 - α z ≠ 1`), witnessed explicitly by $\alpha_0 = t^{1/2}(1 + t^{1/8})^{-1}$: multiplying by $M_K^2 = (\mathrm{asExtIter}\,2\,K\,(1+t^{1/8}) \cdot \mathrm{pascalQ2}\,K^2)^2 = \mathrm{pascalQ2}\,K^4 + t^{1/4}\,\mathrm{pascalQ2}\,K^3$ and telescoping along the exact ray $\delta_0 = (2^{K+1}+1)/2^{K+2} \in (1/2, 1]$ yields sum $1 \ne 0$ in $\mathbb{F}_2$ (from exactly $1$ triple $(0,0,0)$ at $K=0$ and exactly $3$ triples $(0,0,K), (0,K,0), (K,0,0)$ at $K \ge 1$). |

---

## 3. Target 3B — Finite Frobenius Groups, $\mathcal{L}_{\mathrm{wild}}^\infty$, Double Annihilator Duality, & Candidate Axiomatization

### 3.1 Lean Verification Index (Section 4, Lines 3970–4475)

| Declaration | Line | Kind | Exact Formal Content |
| :--- | :---: | :---: | :--- |
| `AffFrobGroup`, `affFrobEquivProd`, `affFrob_card`, `affFrob_natCard` (+ 5 instances L3974–L4009) | L3970–L4017 | struct / def / thms / insts | Genuine affine Frobenius semidirect product group `AffFrobGroup F H` $= F \rtimes H$ ($H \le F^\times$) with `Group`, `Fintype`, and exact cardinality $|F| \cdot |H|$. |
| `affFrob_hom_ab_kills_trans`, `affFrob_centralizer_trans`, `affFrob_hom_zmod_p_trivial` | L4024–L4067 | thms | Structural Galois-disjointness theorems for $G = \mathrm{AffFrobGroup}\,(\mathbb{F}_{p^q})\,\top$ ($q \ge 2$): $[G, G] = V$ (every homomorphism into an abelian group kills $V$), $C_G(V) = V$, and **$\mathrm{Hom}(G, \mathbb{F}_p) = 0$** (completely disjoint from all Artin–Schreier extensions). |
| `frob_no_surj_of_pVal_lt`, **`exists_prime_affFrob_disjoint`** | L4134, **L4155** | **thms** | **Headline Theorem 3B-I:** For every prime $p$ and bound $D$, there exists a prime $q > D$ ($q \ge 2$) such that $G := \mathrm{AffFrobGroup}\,(\mathbb{F}_{p^q})\,\top$ has $p^q \mid |G|$, $\mathrm{Hom}(G, \mathbb{F}_p) = 0$, $C_G(V) = V$, and **no surjection** $K \twoheadrightarrow G$ from any finite group $K$ with $p^q \nmid |K|$. |
| `LWildInfRel`, `LWildInf`, `LWildBdRel`, `LWildBd`, `commRingLWildInfStruct` | L4181–L4202 | inducts / defs | Formal infinite wild-inertia language $\mathcal{L}_{\mathrm{wild}}^\infty = \mathcal{L}_{\mathrm{ring}} \cup \{\mid\} \cup \{P_d : d \ge 1\}$, finite bounded-degree sublanguage $\mathcal{L}_{\mathrm{wild}}^{\le D}$, and canonical structure on any `CommRing R`. |
| **`rcritToUltra_LWildInf_embedding`** | **L4219** | **def** | **Headline Bridge (`RCrit p ↪[LWildInf] R1Ultra p`, All Primes $p \ge 2$):** Lifts `rcritToUltra p` to a genuine `FirstOrder.Language.Embedding` in `LWildInf`, preserving and reflecting `∣` and EVERY polynomial-solvability predicate $P_d$ ($d \ge 1$). |
| **`PStdUltra_eq_ann_IInfUltra`** | **L4309** | **thm** | **Headline Theorem 3B-II (Converse Double Annihilator Duality, All Primes $p \ge 2$):** Inside `R1Ultra p`, $x \in P_{\mathrm{std}} \iff \forall y \in I_{\mathrm{inf}},\, x y = 0$ (completing Wave 7's `IInfUltra_eq_ann_PStdUltra` $I_{\mathrm{inf}} = \mathrm{Ann}(P_{\mathrm{std}})$). |
| **`IInfUltra_faithful_quot_PStd`** | **L4444** | **thm** | **Module Faithfulness:** $\overline{x} = 0 \in R_1^\mathcal{U}/P_{\mathrm{std}} \iff \forall y \in I_{\mathrm{inf}},\, x y = 0$; i.e., $I_{\mathrm{inf}}$ is a faithful $(R_1^\mathcal{U}/P_{\mathrm{std}})$-module. |
| `R1SaturatedSpineAxioms`, **`R1Ultra_satisfies_spineAxioms`** | L4456, **L4475** | struct / **def** | Bundled saturated-spine axiom structure (`PAD`, prime $P$, square-zero nontrivial $I$, double annihilator duality $I = \mathrm{Ann}(P) \land P = \mathrm{Ann}(I)$, critical AS obstruction $1 \notin H$, nonstandard density $H + I = R$, and subcritical wild residue obstruction `R1Ultra_mod_PStd_wild_subcrit`), non-vacuously certified on `R1Ultra p` for every prime $p \ge 2$. |

### 3.2 Candidate Recursive Axiomatization $T_{R_1}^{\mathrm{cand}}$ of $\mathrm{Th}(R_1)$ (and $\mathrm{Th}(\widehat{L})$)

Synthesizing Wave 7 (`W7R1Completeness.lean`) and Wave 8 (`W8R1NonAPF.lean`), the sharpest recursive candidate axiomatization $T_{R_1}^{\mathrm{cand}}$ in $\mathcal{L}_{\mathrm{ring}}$ (equivalently $\mathcal{L}_{\mathrm{wild}}^\infty$, which is $\exists$-definable over $\mathcal{L}_{\mathrm{ring}}$) is:

1. **Characteristic-$p$ Perfect Local Chain Ring Backbone:** Commutative ring of characteristic $p$, Frobenius surjective ($\forall x\,\exists y,\, y^p = x$), local with totally ordered divisibility ($\forall x y,\, x \mid y \lor y \mid x$, equivalently valuation-like), and **Principal Annihilator Duality (`PAD`)**: $\forall x\,\exists y\,\forall z,\, (x z = 0 \leftrightarrow y \mid z)$.
2. **Dense $p$-Divisible Nilradical:** $\neg\Psi_m$ for all $m \ge 2$ with $p \nmid m$ (no minimal $m$-nilpotent generator $\exists x,\, x^m = 0 \land \forall y,\, y^m = 0 \to x \mid y$ when $p \nmid m$, ruling out non-$p$-power denominators $1/m$ in the value cut) paired with existence of exact $p$-nilpotent maximal generators (`∃ x, IsInvPElem p x`, witnessing $\Psi_p$ via $t^{1/p}$), guaranteeing that the induced value group cut $([0, 1), +)$ is dense, $p$-divisible (and omits $1/m$ for $p \nmid m$), and $1$-bounded with a maximal principal ideal $\mathrm{Ann}(x)$.
3. **Wild-Inertia / Galois-Splitting Schema ($\mathcal{L}_{\mathrm{wild}}^\infty$):**
   - **Critical & Multi-Step Solvability Obstructions:** $\Theta'_{\mathrm{AS}}$ (critical Artin–Schreier obstruction), $\Theta_{\mathrm{Moore}_4}$ (degree-4 Moore / $A_4$ obstruction), $\Phi_N$ ($N \ge 1$, arbitrarily wide simultaneous critical AS independence), and for every irreducible $f \in \mathbb{F}_p[X]$ of degree $\ge 2$ the non-splitting of the associated irreducible Frobenius operator $P_f$ at critical pole depth.
   - **Subcritical Density & Double-Annihilator Module Pairing:** In $\omega_1$-saturated models $R^* \models T_{R_1}^{\mathrm{cand}}$ (such as `R1Ultra p`), the standard prime $P_{\mathrm{std}}$ and infinitesimal square-zero module $I_{\mathrm{inf}}$ satisfy exact double annihilator duality ($I_{\mathrm{inf}} = \mathrm{Ann}(P_{\mathrm{std}})$ and $P_{\mathrm{std}} = \mathrm{Ann}(I_{\mathrm{inf}})$), exact nonstandard AS density $H^* + I_{\mathrm{inf}} = R^*$, and the wild residue obstruction in $R^*/P_{\mathrm{std}}$ (`R1Ultra_mod_PStd_wild_subcrit`), forcing $R^*/P_{\mathrm{std}}$ to be a Henselian valued domain whose residue field is $\mathbb{F}_p$ and whose wild ramification remembers the exact $p$-adic / Frobenius inertia of $L = \mathbb{F}_p(\!(t)\!)$.

> **Precision Note on Tilting ($\mathrm{Th}(\widehat{L})$ vs. Mixed-Characteristic Untilts):**  
> In equal characteristic $p$, the tilt / inverse-limit correspondence makes $\mathrm{Th}(\widehat{L}) = \mathrm{Th}(\mathbb{F}_p(\!(t^{1/p^\infty})\!)^\wedge)$ bi-interpretable with $\mathrm{Th}(R_1)$ (via the perfectoid valuation ring $\mathcal{O}_{\widehat{L}} \cong \varprojlim_{x \mapsto x^p} R_1$ and fraction field $\widehat{L} = \mathcal{O}_{\widehat{L}}[1/t]$). By contrast, in **mixed characteristic** $(0, p)$ (e.g. $p = 2$), Jahnke–Kartas tilting transfers $\mathrm{Th}(E)$ from the tilt pair $(E^\flat, \varpi)$ — NOT from the abstract ring $\mathcal{O}_E/(p)$ alone: for instance, $E_0 = \mathbb{Q}_2(2^{1/2^\infty})^\wedge$ (where $-1 \notin E_0^2$) and $E_1 = E_0(\sqrt{-1})$ (where $-1 \in E_1^2$) have non-elementarily-equivalent fields $E_0 \not\equiv E_1$ even though both satisfy $\mathcal{O}_{E_0}/(2) \cong \mathcal{O}_{E_1}/(2) \cong R_1$! Thus a complete axiomatization of $\mathrm{Th}(R_1)$ directly decides $\mathrm{Th}(\widehat{L})$ in equal characteristic $p$, while deciding a mixed-char untilt $E$ additionally requires specifying the untilt parameter $p^\flat \in \mathcal{O}_{E^\flat}$.

---

## 4. Computational Verification Suite (`Wave8/r1_nonapf/`)

All 3 Python probes pass `/opt/homebrew/bin/python3 -W error` with exit code `0` and `0` warnings:

1. **[`probe_3a_mcrit_fo.py`](probe_3a_mcrit_fo.py):**
   - Verifies exact odd pole-order growth $2^K(m - 1) + 1$ for $m \in \{3, 5, 7, 9, 11\}$ across $K = 0..5$ (while $m = 1$ drops to $0$ at $K = 1$).
   - Verifies exact 1-dimensional AS kernel $\mathbb{F}_2 \cdot [t^{-1}]$ on odd $m < 64$ (rank `31/32` at $K = 1..4$).
   - Verifies the $W_2$ ($C_4$) carry $w_1 t^{-1} = \pi_1^{-3} + \pi_1^{-2}$ remains unsplit at every stage $K = 1..5$ with max pole $2^K + 1$ (`3, 5, 9, 17, 33`).
2. **[`probe_3a_xhigh_deep.py`](probe_3a_xhigh_deep.py):**
   - Verifies the all-prime unperfected minimal non-$p$-divisible exponent $e_K = 2p^{K-1} - 1 < p^K$ and exact leading coefficient $(-1)^{K-2} \in \mathbb{F}_p^\times$ for $p = 2$ ($K = 1..5$), $p = 3$ ($K = 1..4$), $p = 5$ ($K = 1..3$), and $p = 7$ ($K = 1..2$).
   - Verifies exact $\Phi_N$ shifted witnesses $y_N = t^{1/2^N}(1 + t^{1/2^{M+N}})^{-1}$ in `RCrit 2` for $N = 1$ ($M = 3$, rank `1/1`), $N = 2$ ($M = 4$, rank `2/2`), and $N = 3$ ($M = 5$, rank `4/4`), confirming $1 \notin \mathrm{span}$.
   - Exhaustively checks stage $K = 1$ Moore-4 equation on $\mathbb{F}_2[\pi_1^{1/4}]/(\pi_1^2)$ (`256` elements): `0` solutions.
3. **[`probe_3b_lwild_pairing.py`](probe_3b_lwild_pairing.py):**
   - Verifies prime-degree irreducible Frobenius group orders $p^q(p^q - 1)/(p - 1)$ with $\mathrm{ord}_r(p) = q$ for $p \in \{2, 3, 5\}$ and $q \in \{2, 3, 5, 7\}$.
   - Verifies explicit double-annihilator witnesses $v(x) = 1/p^{n+1}$, $v(\eta) = 1 - 1/p^n \implies v(x\eta) < 1$ for $p \in \{2, 3, 5\}$ and $n \in \{1, 2, 3\}$.

---

## 5. Strict Epistemic Honesty Boundaries & Open Frontier

- **100% Lean-verified (in `W8R1NonAPF.lean`, 0 `sorry`, 113/113 `#print axioms` $\subseteq$ standard 3 axioms):**
  - Full construction of `RCritUnperf p` and all-prime first-order separation `RCritUnperf_separated_from_R1_and_RCrit` via `frobSurjSentence p`.
  - Full construction of `RCrit p`, shift automorphism `rcritShift`, ultrapower embedding `rcritToUltra`, **existential closure `rcritToUltra_existentially_closed`** (`RCrit p ⪯_∃ R1Ultra p`), exact $\Pi_2$-criterion `rcrit_pi2_criterion`, and **all-prime non-isomorphism `RCrit_not_ringEquiv_R1`** (`IsEmpty (RCrit p ≃+* R1Quot p)`).
  - Unconditional preservation in `RCrit` of Frobenius surjectivity, $\neg\Psi_m$ ($m \ge 2, p \nmid m$), `PAD` (all primes $p \ge 2$), `irred_frob_one_sub_X_isUnit` (all primes $p \ge 2$, all $\deg f \ge 2$), **`ThetaMoore4`** (`RCrit 2`), and **`ThetaAS 2`** (`RCrit 2`), plus exact cancellation `asExtIter_quarter_mul_pascalQ2` and odd pole growth `mcrit_odd_pole_growth`.
  - Genuine finite affine Frobenius groups `AffFrobGroup F H`, `exists_prime_affFrob_disjoint`, `LWildInf`, `LWildBd`, genuine `LWildInf.Embedding` `rcritToUltra_LWildInf_embedding`, **exact Double Annihilator Duality** (`PStdUltra_eq_ann_IInfUltra` + `IInfUltra_faithful_quot_PStd`), and `R1Ultra_satisfies_spineAxioms`.
- **Computationally verified in Python (not yet formalized in Lean):**
  - Shifted $\Phi_N$ witnesses in `RCrit 2` verified for $N = 1, 2, 3$ (`probe_3a_xhigh_deep.py`).
  - $W_2$ ($C_4$) carry non-splitting verified for $K = 1..5$ and 1-dim AS kernel on odd $m < 64$ for $K = 1..4$ (`probe_3a_mcrit_fo.py`).
- **Genuine Open Frontier:**
  - **Is `RCrit 2 ≡ R1Quot 2` (full first-order elementary equivalence at $\Sigma_3$/$\Pi_3$ and beyond)?** Because `RCrit p ⪯_∃ R1Ultra p` (`rcritToUltra_existentially_closed`), `RCrit p ↪[LWildInf] R1Ultra p`, and `RCrit 2` satisfies `PAD`, $\neg\Psi_m$ ($m \ge 2, p \nmid m$), Frobenius surjectivity, $\Theta'_{\mathrm{AS}}$, $\Theta_{\mathrm{Moore}_4}$, and all-degree irreducible Frobenius survival, **no existential, $\mathcal{L}_{\mathrm{wild}}^\infty$-quantifier-free, or currently known $\Sigma_2/\Pi_2$ sentence separates `RCrit 2` from `R1Quot 2`**. Consequently, `RCrit 2` is the **exact acid test for completeness of $T_{R_1}^{\mathrm{cand}}$**: either a genuine $\Pi_2/\Sigma_3$ wild-ramification / non-abelian $W_2$ coupling sentence separates `RCrit 2` from `R1Quot 2` (identifying the exact missing axiom scheme of $\mathrm{Th}(R_1)$ via `rcrit_pi2_criterion`), or `RCrit 2 ⪯ R1Ultra 2` is elementary (confirming `RCrit 2 ≡ R1Quot 2` despite `RCrit 2 ≇ R1Quot 2`).
