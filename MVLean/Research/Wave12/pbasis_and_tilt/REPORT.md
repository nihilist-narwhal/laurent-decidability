# Wave 12 Pod 4 (`w12-pbasis-and-tilt`) — Production Delivery Report

**Owned Deliverables:**
- Lean production module: `MVLean/Research/LaurentDecidability/W12PBasisAndTilt.lean` (5,805 lines; 286 public declarations across 8 sections)
- Standalone Python verification probes:
  - `MVLean/Research/Wave12/pbasis_and_tilt/probe_01_pbasis_depth_cycles_rigidity.py`
  - `MVLean/Research/Wave12/pbasis_and_tilt/probe_02_mixed_char_rcrit_tilting.py`

---

## 1. Zero-Tolerance Verification & Hygiene Scorecard

| Audit Check | Exact Command / Scope | Result |
|---|---|---|
| Typecheck (lock-rule compliant, no `lake build`) | `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W12PBasisAndTilt.lean` | **PASS** — exit `0`, **0 errors, 0 warnings, 0 info** |
| Forbidden-token scan (case-insensitive, comment-inclusive) | `grep -niE 'sorry\|admit\|axiom\|opaque\|unsafe\|implemented_by\|native_decide\|partial\|set_option\|maxHeartbeats\|dbg_trace'` | **PASS** — **0 hits** |
| `#print axioms` audit (100% of public declarations via `lake env lean --stdin`) | All **286 / 286** public `def`/`structure`/`lemma`/`theorem` declarations in `MVLean.Research.LaurentDecidability.W12PBasisAndTilt` | **PASS** — strictly `⊆ [propext, Classical.choice, Quot.sound]` (`propext`: 76, `Quot.sound`: 43, `Classical.choice`: 10; **0** `sorryAx`, **0** `Lean.ofReduceBool`, **0** `Lean.trustCompiler`) |
| Python probe 1 (`Target 4A`) | `/opt/homebrew/bin/python3 -W error MVLean/Research/Wave12/pbasis_and_tilt/probe_01_pbasis_depth_cycles_rigidity.py` | **PASS** — exit `0`, 0 warnings |
| Python probe 2 (`Target 4B`) | `/opt/homebrew/bin/python3 -W error MVLean/Research/Wave12/pbasis_and_tilt/probe_02_mixed_char_rcrit_tilting.py` | **PASS** — exit `0`, 0 warnings |
| Ownership boundary | `git status --short` | Only `W12PBasisAndTilt.lean` and `Wave12/pbasis_and_tilt/*` created; zero edits to Waves 1–11, `MVLean.lean`, `lakefile.toml`, or other pods |

---

## 2. Part I (Target 4A — North Star #1): Imperfect $\mathbb{F}_p((t))$ $p$-Basis + $\wp_p$ Presburger Closure, Depth-$d$ Laws, Exact $\mathbb{F}_2$ Universal Rigidity, & Direct-Limit Freezing

All declarations below reside in namespace `MVLean.Research.LaurentDecidability.W12PBasisAndTilt`.

### Section 1: All-Prime Simultaneous $(p-1)$-Tuple $p$-Basis + $\wp_p$ `mod p^2` Presburger Theorem
Promoted cleanly from Wave 11's `DreamerW11PhaseAndPBasis.lean` Section 1 into production:

| Claim | Exact Lean Declaration | Line |
|---|---|---|
| Exact $p$-basis coordinate projection $\lambda_r(x)$ and full decomposition $x = \sum_{r<p} t^r \lambda_r(x)^p$ | `pBasisCoord`, `laurent_pBasis_decomp`, `pBasisCoord_single_mul_pow_p` | L98, L148, L196 |
| Prime-to-$p$ Artin–Schreier ray projection $\mathrm{ray}_{p,m}(y)$ vanishing on $\wp_p$ and constant-term obstruction ($y \in \mathcal{O} \cap \wp_p \implies y_0 = 0$) | `laurentASRay`, `laurentASRay_eq_zero_of_inWP`, `coeff_zero_eq_zero_of_inWP`, `one_not_inWP`, `not_inWP_of_unique_neg_pole` | L300, L372, L402, L410, L454 |
| All-prime necessity: $\lambda_r(x)/x \notin \wp_p$ unless $p \mid n$ or $n \equiv r(p+1) \pmod{p^2}$ | `dvd_pole_iff_mod_sq`, `pBasis_div_not_inWP_of_not_dvd`, `pBasis_div_not_inWP_of_mod_sq_ne` | L540, L613, L675 |
| All-prime constructive polynomial witness in $\mathbb{F}_p[t] \subset \mathbb{F}_p(t)^h$ and exact simultaneous $(p-1)$-tuple mod-$p^2$ Presburger biconditional | `pBasis_div_inWP_constructive`, `pBasis_div_inWP_iff_mod_sq`, `pBasis_div_inWP_poly_iff_laurent` | L960, L1046, L1090 |

### Section 2: 2-Variable & Arbitrary Functional-Digraph (Incl. 2-Cycle & 3-Cycle) $p$-Basis + $\wp_2$ Closure
Extends single-variable closure to coupled multi-variable systems over $\mathbb{F}_2((t))$:

| Claim | Exact Lean Declaration | Line |
|---|---|---|
| Exact 2-variable Presburger predicate `TwoVarPBasisPred m n` (`2 ∣ m ∨ n < m/2 ∨ (m/2 < n ∧ 2 ∣ (n - m/2))`) and necessity | `TwoVarPBasisPred`, `twoVar_pBasis_div_not_inWP` | L1129, L1140 |
| Constructive 3-term polynomial witness ($P_x = X^m$, $P_y = X^n (1 + X^{d'} + X^{2d'})$) and exact 2-variable biconditional + $\mathbb{F}_2[t] \leftrightarrow \mathbb{F}_2((t))$ transfer | `twoVar_pBasis_div_inWP_constructive`, `twoVar_pBasis_div_inWP_iff`, `twoVar_pBasis_div_inWP_poly_iff_laurent` | L1196, L1313, L1325 |
| **General functional-digraph closure** for ANY $N \in \mathbb{N}$ and ANY $\sigma : \mathrm{Fin}\,N \to \mathrm{Fin}\,N$ via contractive square-unit recursion ($x_i = t^{n_i} v_i^2$, $v_i \equiv (1 + t^{D_i}) v_{\sigma(i)}^2 \pmod{t^{d_i+1}}$) with explicit $\mathbb{F}_2[t]$ polynomial witnesses | `funcGraph_pBasis_div_inWP_constructive`, `funcGraph_pBasis_div_inWP_iff` | L1362, L1565 |
| Explicit 2-cycle and unconditional all-$(l, m, n) \in \mathbb{N}^3$ 3-cycle Presburger biconditionals + polynomial witnesses | `twoCycle_pBasis_div_inWP_iff`, `threeCycle_pBasis_div_inWP_iff`, `threeCycle_pBasis_div_inWP_poly_witness` | L1579, L1602, L1624 |

### Section 3: All-Prime Depth-$d$ Iterated $p$-Basis Laws & Universal $\lambda_i(x)/\lambda_0(x) \in \wp_p$
Generalizes depth-2 $\lambda_1(\lambda_1(x))/x \in \wp_2 \iff n \not\equiv 3 \pmod 8$ to ALL primes $p$, ALL depths $d \ge 1$, and ALL $1 \le r < p$:

| Claim | Exact Lean Declaration | Line |
|---|---|---|
| Iterated $p$-basis projection $\lambda_r^{\circ d}$ and repunit arithmetic `repunit p d = (p^d - 1)/(p - 1)` | `pBasisCoordIter`, `repunit`, `coeff_pBasisCoordIter`, `pBasisCoordIter_single_mul_pow_pd` | L1647, L1653, L1708, L1722 |
| **All-prime arbitrary depth-$d$ Presburger biconditional:** $(\exists x,\; \mathrm{ord}(x)=n \land \lambda_r^{\circ d}(x)/x \in \wp_p) \iff (n \bmod p^d \ne r\cdot\mathrm{repunit}(p,d) \lor n \bmod p^{d+1} = r\cdot\mathrm{repunit}(p,d+1))$ with explicit $\mathbb{F}_p[t]$ polynomial witnesses | `dvd_depth_pole_iff_mod_pow_succ`, `pBasisIter_div_not_inWP`, `pBasisIter_div_inWP_constructive`, `pBasisIter_div_inWP_iff`, `pBasisIter_div_inWP_poly_iff_laurent` | L1741, L1812, L1890, L1995, L2011 |
| Exact char-2 specialization: $\lambda_1^{\circ d}(x)/x \in \wp_2 \iff n \bmod 2^{d+1} \ne 2^d - 1$, and explicit depth-2 law $n \bmod 8 \ne 3$ | `pBasisIter_char2_iff`, `pBasisIter_depth2_char2_iff` | L2026, L2071 |
| **All-prime universal solubility of $\lambda_i(x)/\lambda_0(x) \in \wp_p$** for ALL $n \in \mathbb{Z}$ (3-term witness $t^n - t^{n+p(p-1)} + t^{n+p^2-r}$, specializing to $t^n + t^{n+2} + t^{n+3}$ for $p = 2$) and polynomial witness for all $n \in \mathbb{N}$ | `pBasis_coord_div_coord0_universal_int`, `pBasis_coord_div_coord0_universal_poly` | L2082, L2176 |

### Section 4: Exact $\mathbb{F}_2$ Universal Unit-Quantifier Rigidity (Infinite $\mathbb{N} \times \mathbb{N}$ Collapse)
Proves unconditionally for **ALL $m, n \ge 1$** that every $\forall u \in \mathcal{O}^\times$ (and $\forall u \in t\mathcal{O}$) $\wp_2$ implication matrix collapses strictly to a pure Presburger diagonal or the empty set (zero multiplication-driven PA leakage):

| Universal Implication Matrix ($\forall m, n \ge 1$) | Exact Proved Characterization | Exact Lean Declaration | Line |
|---|---|---|---|
| $\forall u \in \mathcal{O}^\times,\; u/t^m \in \wp_2 \implies u/t^n \in \wp_2$ | $\neg(2 \mid m) \lor m = n$ (consistent collapse: exact diagonal $m = n$) | `forall_unit_div_inWP_iff` | L2416 |
| $\forall u \in t\mathcal{O},\; u/t^m \in \wp_2 \implies u/t^n \in \wp_2$ | $m = n \lor (2 \mid m \land n = 1)$ | `forall_mIdeal_div_inWP_iff` | L2496 |
| $\forall u \in \mathcal{O}^\times,\; \lambda_1(t^m u)/t^m \in \wp_2 \implies \lambda_1(t^n u)/t^n \in \wp_2$ | $m \bmod 4 = 1 \lor m = n$ (consistent collapse: exact diagonal $m = n$) | `forall_unit_lambda1_div_inWP_iff` | L2591 |
| $\forall u \in \mathcal{O}^\times,\; u^2/t^m \in \wp_2 \implies u/t^n \in \wp_2$ | $\neg(2 \mid m) \lor m = 2n$ (consistent collapse: exact Frobenius line $m = 2n$) | `forall_unit_sq_div_inWP_iff` | L2769 |
| $\forall u \in \mathcal{O}^\times,\; u^3/t^m \in \wp_2 \implies u/t^n \in \wp_2$ | $\neg(2 \mid m)$ (consistent collapse: $\emptyset$; uses exact char-2 cubic identity $(1+s+s^2)^3 = 1+s+s^3+s^5+s^6$) | `forall_unit_cube_div_inWP_iff` | L2801 |
| $\forall u \in \mathcal{O}^\times,\; (u^2 + t u)/t^m \in \wp_2 \implies u/t^n \in \wp_2$ | $m \ne 2$ (uniquely consistent at $m = 2$, killed for all $n \ge 1$ by $u = 1$; consistent collapse: $\emptyset$) | `forall_unit_sq_add_t_mul_div_inWP_iff` | L2995 |

### Section 5: Exponential-Conductor Direct-Limit Freezing & $R_c$ Carry Scaling
Promoted cleanly from Wave 11's `DreamerW11PhaseAndPBasis.lean` Section 2 into production:

| Claim | Exact Lean Declaration | Line |
|---|---|---|
| Explicit sequential direct limit `SeqDirectLimit R φ` and stabilization ring isomorphism $\mathrm{SeqDirectLimit}(R, \varphi) \simeq_{+*} R$ under eventual orbit-freezing | `SeqDirectLimit`, `ofStage`, `limitHomOfOrbitFrozen`, `directLimit_iso_of_eventually_fixed` | L3136, L3332, L3349, L3450 |
| Exact exponential-conductor freezing bounds $1/p^N + (p^{k+1}-1)/p^{N+1} > 1$ for $k \ge N$ | `exp_conductor_freezes_layer`, `exp_conductor_freezes_perturbation` | L3503, L3527 |
| Higher-conductor $R_c$ Witt-2 carry non-splitting across all prime-to-$p$ twists | `Rc_witt2_max_pole_formula`, `Rc_witt2_max_pole_ne_zero`, `Rc_witt2_carry_never_splits_with_twists` | L3973, L3979, L3986 |

---

## 3. Part II (Target 4B — North Star #3): All-Prime Mixed-Characteristic `RCrit p` Stage 1–3 Tilting Biography

Formulated inside clean, finite-level quotient rings with **zero Mathlib cyclotomic field bloat** and **pure-kernel `decide`** (zero `native_decide`):

### Section 6: All-Prime Stage 1 Shifted Gauss-Period Eisenstein Lift

| Claim | Exact Lean Declaration | Line |
|---|---|---|
| Universal integral unit and tilt identities over ANY `CommRing R` given $\pi^p = p$, $u z = -\pi$, $u^p - p u^{p-1} + p + p^2 H = 0$ | `stage1_integral_unit_identity`, `stage1_integral_tilt_identity` | L4129, L4164 |
| **All-Prime Stage-1 Unit & Tilt Theorem:** In any $p$-torsion-free `CommRing R`, $z$ is a unit with explicit inverse $z^{p-1}(-1)^p(u^{p-1}-1-pH)$, solves $z^p - \pi^{p-1} z \equiv 1 \pmod p$ (exact equality when $p$ odd and $H = 0$), and solves $(mk\,z)^p - (mk\,\pi)^{p-1}(mk\,z) = 1$ in $R/(p)$ | `stage1_gauss_eisenstein_unit_and_tilt`, `stage1_gauss_eisenstein_quot_mod_p` | L4197, L4234 |
| Universal finite-level quotient generator identity in $(\mathbb{Z}/p^2\mathbb{Z})[X]/(X^p - p X^{p-1} + p)$ | `eisensteinModP2`, `eisensteinModP2_quot_root` | L4252, L4257 |
| Concrete shifted Gauss-period minimal polynomials $g_2, g_3, g_5, g_7 \in \mathbb{Z}[X]$: exact $p^2$-decompositions, exact reductions mod $p^2$ matching `eisensteinModP2 p`, and pure-kernel cyclotomic divisibility $\Phi_{p^2} \mid g_p(u_p)$ in $\mathbb{Z}[X]$ | `g_2..g_7`, `g_*_eisenstein_decomp`, `g_*_mod_p_sq`, `u_2..u_7`, `cyclotomic_{4,9,25,49}_dvd_g*_comp_u*` | L4299–L4637 |

### Section 7: All-Prime Stage 2 Cancellation, Minimal-Conductor Pure Cyclic $C_p$, All-Level Non-Cyclotomicity, & Char-3 Discriminant Square

| Claim | Exact Lean Declaration | Line |
|---|---|---|
| Exact $b_1$ cancellation: $\pi^{p-1}(z^{-1})^{p-1} = (-1)^{p-1} u^{p-1}$ (and $= u^{p-1}$ for odd $p$) | `stage2_all_prime_cancellation`, `stage2_odd_prime_cancellation` | L4658, L4668 |
| Exact Artin–Schreier rewrite $z_1 = 1 + u W$ and normalized form $W^p - W - u^{-1} + \sum_{k=1}^{p-1}\binom{p}{k} u^{-(p-k)} W^k$ | `stage2_AS_expansion`, `stage2_AS_normalized` | L4678, L4706 |
| All-prime Hensel cross-term valuation lower bound ($p \mid \binom{p}{k}$, $1 - (p-k)/p = k/p \ge 1/p > 0$) and Hilbert different $2(p-1)/p^2$ / discriminant $2(p-1)/p$ at minimal wild break $t_1 = 1$ | `stage2_hensel_shift_val_ge`, `stage2_different_formula` | L4748, L4775 |
| **All-Prime All-Level ($m \ge 2$) Non-Cyclotomicity:** For every prime $p$ and every $m \ge 2$, $X^{p^m} \nmid z^p - X^{(p-1)p^{m-1}} z - 1$ in $\mathbb{F}_p[X]$ (no root in $\mathbb{F}_p[X]/(X^{p^m})$) | `stage2_not_in_pure_ramified_mod_p`, `stage2_no_root_in_trunc_quot` | L4836, L4936 |
| Concrete cubic ring `L3Ring R = R[u]/(u^3 - 3u^2 + 3)` and exact char-3 Stage-2 discriminant square $(542 + 306 u + 648 u^2)^2 = -23 + 9 u$ in `L3Ring (ZMod 729)` (pure-kernel `decide`) | `L3Ring`, `L3Ring.u_cube_sub_three_sq_add_three`, `L3Ring.u_sq_mul_three_sub_u`, `L3Ring.zmod729_disc_sq`, `L3Ring.zmod729_disc_sq_eq_u` | L4957–L5084 |

### Section 8: Exact Char-2 Stage-2 Lubin–Tate Match vs. Stage-3 Peel-Off

| Claim | Exact Lean Declaration | Line |
|---|---|---|
| Concrete Gaussian ring `GaussRing R = R[i]/(i^2 + 1)`: exact Stage-2 Lubin–Tate bijection $X_2 = -i z_2 - 1$ ($X_2^2 + \pi_0 X_2 + \pi_0 = -(z_2^2 + \pi_0 z_2 - 1)$) and discriminant match $\Delta_{\mathrm{LT2}} = -\Delta_{\mathrm{RC2}} = (i\pi_0)^2(1 + 2i)$ | `GaussRing`, `GaussRing.stage2_LT_eq_neg_RC`, `GaussRing.stage2_disc_eq` | L5104, L5201, L5210 |
| Concrete Stage-2 ring of integers `OK2Ring R = (GaussRing R)[y]/(y^2 - (-3+i)y - (-1+i))`: Stage-2 root verification and exact Stage-3 factorizations $\pi_0^2 + 4 z_2^2 = \pi_0^2 A_{\mathrm{RC3}}$ and $\pi_0^2 + 4 X_2 = \pi_0^2 A_{\mathrm{LT3}}$ over ANY `CommRing R` (incl. $\mathbb{Z}$ and $\mathbb{Z}/8\mathbb{Z}$) | `OK2Ring`, `OK2Ring.z2_stage2_root`, `OK2Ring.X2_stage2_root`, `OK2Ring.stage3_RC3_disc_eq`, `OK2Ring.stage3_LT3_disc_eq` | L5229–L5361 |
| Exhaustive pure-kernel non-squareness of ALL FOUR targets $A_{\mathrm{RC3}}$, $A_{\mathrm{LT3}}$, $A_{\mathrm{RC3}} A_{\mathrm{LT3}}$, and $i A_{\mathrm{RC3}} A_{\mathrm{LT3}}$ across all 4,096 elements of `OK2Ring (ZMod 8)` (via exact 256-element `Fin 4` square-lifting theorem `zmod8_sq_eq_embed4_sq`) | `OK2Ring.zmod8_sq_eq_embed4_sq`, `OK2Ring.zmod8_A_RC3_not_sq`, `OK2Ring.zmod8_A_LT3_not_sq`, `OK2Ring.zmod8_A_RC3_mul_A_LT3_not_sq`, `OK2Ring.zmod8_I_mul_A_RC3_mul_A_LT3_not_sq` | L5390–L5441 |
| **Exact Char-2 Tilt Stage-3 Peel-Off:** Concrete algebra `K2Tilt L π = L[X_2]/(X_2^2 - π X_2 - π)` specialized to $L = \mathbb{F}_2((t))$, $\pi = t$: proves $\alpha_{\mathrm{RC}} = z_2^2/t^2$ ($t c_{\mathrm{RC}} = 1$), $\alpha_{\mathrm{LT}} = X_2/t^2$ ($t c_{\mathrm{LT}} = t^{-1}$), and $\alpha_{\mathrm{RC}} + \alpha_{\mathrm{LT}}$ ($t(c_{\mathrm{RC}} + c_{\mathrm{LT}}) = 1 + t^{-1}$) are ALL outside $\wp_2(K_2^\flat)$ (strict $\mathbb{F}_2$-linear independence mod $\wp_2$) | `K2Tilt`, `K2Tilt.X2_stage2_tilt_eq`, `K2Tilt.z2_stage2_tilt_eq`, `K2Tilt.wp_eq`, `K2Tilt.snd_mem_wp_implies_scaled`, `K2Tilt.alphaRC_eq`, `K2Tilt.alphaLT_eq`, `K2Tilt.alphaRC_stage3_equiv`, `K2Tilt.alphaLT_stage3_equiv`, `k2Tilt_laurent_stage3_peeloff` | L5454–L5737 |

---

## 4. Strict Honesty Notes, Sign Correction, & Next-Wave Frontiers

1. **Corrected Sign in Wave 11 `exp13` Formula for $A_{\mathrm{RC3}}$:**
   - Wave 11's `LAB_NOTEBOOK.md` (`exp13`) wrote $A_{\mathrm{RC3}} = (3 + 4i) + (2 + 2i)y$ with a sign error on the $y$-coefficient coming from dividing $-4(1 - i)$ by $\pi_0^2 = -2i$ (exact value: $-4(1 - i)/(-2i) = -2 - 2i$).
   - The exact integral factorization proved in `OK2Ring.stage3_RC3_disc_eq` over $\mathbb{Z}$ is $\pi_0^2 + 4 z_2^2 = \pi_0^2 \cdot (-1 + (-2 - 2i)y)$ (mod 8: `((7, 0), (6, 6))`), and $\pi_0^2 + 4 X_2 = \pi_0^2 \cdot ((3 - 2i) + 2y)$ (`((3, 6), (2, 0))` mod 8). All four peel-off targets ($A_{\mathrm{RC3}}$, $A_{\mathrm{LT3}}$, $A_{\mathrm{RC3}} A_{\mathrm{LT3}}$, $i A_{\mathrm{RC3}} A_{\mathrm{LT3}}$) are confirmed non-squares across all 4,096 elements of `OK2Ring (ZMod 8)` both in Lean and in `probe_02`.
2. **Exact Formal Scope Boundaries:**
   - Section 6 proves the Stage-1 unit inverse and tilt congruence `stage1_gauss_eisenstein_unit_and_tilt` universally over any $p$-torsion-free `CommRing R` and verifies the concrete Gauss-period minimal polynomials $g_2, g_3, g_5, g_7$ and $\Phi_{p^2} \mid g_p(u_p)$ in Lean (`probe_02` additionally verifies $g_{11}(u) \equiv u^{11} - 11 u^{10} + 11 \pmod{121}$ computationally).
   - Section 7 verifies the char-3 Stage-2 discriminant square modulo $729 = 3^6$ in `L3Ring (ZMod 729)` (which lies in the Hensel convergence ball since $v_3(4) = 0$; `probe_02` additionally lifts it to $3^{10}$); full $p$-adic field completion Hensel lifting is not duplicated inside this finite-level module.
3. **Next-Wave Empirical Frontier (from `@dreamer-bee-w12`, board `#249`, `exp04` — NOT formalized in this module):**
   - `@dreamer-bee-w12`'s `exp04` stress-test found two sharp $p=2$ vs. odd-$p$ ($p=3$) asymmetries in universal unit rigidity (both still 100% Presburger): (i) $u^{p+1}/t^m \implies u/t^n$ holds at $m = 3, 6$ for $p=3$ before breaking at $m = p^2 = 9$, and (ii) $\lambda_r(t^m u)/t^m \implies \lambda_r(t^n u)/t^n$ exhibits infinite Presburger off-diagonal vertical lines $\{(9k+8, 2)\}$ ($r=1$) and $\{(9k+7, 1)\}$ ($r=2$). Bilinear hyperquadrics $c = ab$ ($\Sigma_1, \Pi_2, \Sigma_2$) also stayed 100% Presburger. Formalizing odd-$p$ universal unit rigidity and bilinear hyperquadric closure is a crisp Wave 13 target.

---

## 5. Standalone Python Verification Probes

1. `probe_01_pbasis_depth_cycles_rigidity.py` (Target 4A): verifies mod-$p^2$ laws for $p \in \{2,3,5,7\}$, 121/121 2-var pairs, 170/343 3-cycle solvable triples and 4-cycles via contractive square-unit witnesses, depth-$d$ laws for $p \in \{2,3,5\}$ ($d = 1..4$), all-prime universal $\lambda_i/\lambda_0$, and all 6 $\mathbb{F}_2$ universal unit-rigidity theorems across $[1..16]^2$.
2. `probe_02_mixed_char_rcrit_tilting.py` (Target 4B): verifies $g_2, g_3, g_5, g_7, g_{11}$ mod $p^2$, the all-prime Stage-2 non-cyclotomicity contradiction chain $k = p^m - 1$ for $p \in \{2,3,5,7,11\}, m \in \{2,3,4\}$, Hensel valuations and different, char-3 discriminant square mod $729$ and Hensel-lifted mod $3^{10}$, exact `OK2Ring ℤ` factorizations, 4,096-element exhaustive `OK2Ring (ZMod 8)` non-square check (96 squares mod 8), and char-2 tilt linear independence.
