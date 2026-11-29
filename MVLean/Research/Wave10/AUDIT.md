# Wave 10 (Round X) Independent Verification Audit (`AUDIT.md`)

Auditor: `verifier` (Gemini 4 Neon XHigh)  
Repo: `<repo-root>` (Lean 4.36.0 + Mathlib4; `autoImplicit = false`, `relaxedAutoImplicit = false`)  
Python: `/opt/homebrew/bin/python3 -W error`  
*(Wave 8 `Wave8/AUDIT.md` and Wave 9 `Wave9/AUDIT.md` untouched.)*

---

## Consolidated Wave 10 (Round X) Scorecard

| Pod | Module | `lake build` | Forbidden Tokens | `#print axioms` | Python Probes (`-W error`) | Semantic & Referee Audit | Status |
|---|---|---:|---:|---:|---:|---:|---|
| 1. `w10-r1-multiop-crt` | `W10R1MultiOpCRT` | PASS (0 err/warn) | 0 | 84/84 clean | 1/1 PASS | PASS (`#107`/`#110` Targets 1, 2, 3A, 3B/3C; 3,530 lines) | **VERIFIED (X)** |
| 2. `w9-rcrit-acid-test` | `W10RCritEFGame` | PASS (0 err/warn) | 0 | 50/50 clean | 2/2 PASS | PASS (`#136` Sections 1–5; 4,476 lines) | **VERIFIED (X)** |
| 3. `w10-hstar-abs-unwind` | `W10HStarAbsUnwind` | PASS (0 err/warn) | 0 | 50/50 clean | 1/1 PASS | PASS (`#134` Targets 2A + 2B + S1–S3; 4,694 lines) | **VERIFIED (X)** |
| 4. `w10-sig3-curves-and-ci` | `W10Sigma3CurvesCI` | PASS (0 err/warn) | 0 | 43/43 clean | 2/2 PASS | PASS (`#140` Targets 3A + 3B + Hilbert Tower; 8,269 lines) | **VERIFIED (X)** |
| 5. `w10-perf-bivar-general` | `W10PerfectBivarGeneral` | PASS (0 err/warn) | 0 | 57/57 clean | 2/2 PASS | PASS (`#150` Sections 1–5; 16,497 lines) | **VERIFIED (X)** |
| **Wave 10 (5 Prod Modules Total)** | **5 modules (37,466 lines)** | **5/5 PASS** | **0** | **284/284 clean** | **8/8 PASS** | **5/5 PASS (0 bounces)** | **ALL 5 VERIFIED (X)** |
| *(Optional)* `dreamer-bee-w9` | `Wave9/dreamer/DreamerW9RCritDeep.lean` | `lake env lean` PASS (0 err/warn) | 0 | 22/22 clean | *(scratch)* | Non-blocking scratch check PASS (562 lines) | **CLEAN (scratch)** |
| *(Optional)* `dreamer-bee-w9` | `Wave10/dreamer/DreamerW10EFDeep.lean` | `lake env lean` PASS (0 err/warn) | 0 | 11/11 clean | 3/3 PASS (`exp05`–`07`) | Non-blocking scratch check PASS (669 lines; `#145`) | **CLEAN (scratch)** |

---

## Pod 1: `w10-r1-multiop-crt` (`W10R1MultiOpCRT`) — VERIFIED (X)

- **Build:** Sequential `lake build MVLean.Research.LaurentDecidability.W10R1MultiOpCRT` exited 0 with 0 errors and 0 warnings/info on `W10R1MultiOpCRT.lean` across 3,530 lines.
- **Forbidden tokens:** 0 hits across all 3,530 lines (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `set_option`, `maxHeartbeats`, `dbg_trace`).
- **Axioms:** **84/84** public declarations (71 theorems + 13 defs) strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`, `MISSING=[]`).
- **Semantic & Referee Audit (`#107` / `#110` / `#128`):**
  - **Target 1 (All-Prime Same-Variable Two-Operator Collapse):** `invPElem_R1_pow_pred_leadingVal`, `invPElem_R1_pow_pred_sub_leadingVal_gt` ($\gamma \in (\frac{p-1}{p}, 1)$ by Fermat $c_0^{p-1} = 1$), `R1_twoOp_valGe_of_asOp_valGe`, `R1_sameVar_twoOp_collapse_val`, `R1_sameVar_twoOp_collapse_of_sol`, `R1_sameVar_twoOp_collapse_pureRing`, and `RCrit_sameVar_twoOp_collapse_pureRing` verified non-vacuous for every prime $p \ge 2$ in both `R1Quot p` and `RCrit p`.
  - **Target 2 (All-Prime Arbitrary-$k$ Multi-Operator CRT & Linear $\mathcal{L}_{\mathrm{wild}}$ QE):** Canonical `invPPowScaleR1` & `invPRatioInvPowRCrit`, `asExtEmbed_preserves_invPPowScale_linDep_iff`, `R1_multiOp_CRT(_surjective)`, `RCrit_multiOp_CRT(_surjective, _of_toRCrit)`, full positive + negative `R1_multiOp_Lwild_linear_QE` & `RCrit_multiOp_Lwild_linear_QE`, $k=2$ dichotomy (`R1_twoOp_sum_eq_univ_iff` proving the 4-way equivalence including `FpLinIndep`, and `RCrit_twoOp_sum_eq_univ_iff` proving the pure-ring 3-way equivalence $\alpha_1^{p-1} \neq \alpha_2^{p-1} \iff H_{\alpha_1} + H_{\alpha_2} = \mathrm{RCrit}\,p \iff H_{\alpha_1} \neq H_{\alpha_2}$), and concrete $p=2, k=3$ witness `p2_k3_dep_mod_wp_still_CRT_surj`.
  - **Target 3A (All-Prime Single-Monomial $(p-1)$-th Power $I_\infty$ Identity & Odd-$p$ $2/p$-Ball Asymmetry):** Exact all-$K$ Pascal identity `asExtIter_tInvP_pow_pred_eq_mul_pascalPN`, $K = p^m$ collapse `pascalPN_pow_prime` & `asExtIter_pow_prime_tInvP_pow_pred`, $p$-term expansion `asExtIter_pow_prime_tInvP_eq_geom`, existentially closed subsequence embedding `rcritToUltraPow` (`_injective`, `_existentially_closed`, `_tInvP_pow_pred_sub_mem_IInf`, `_tInvP_sub_IInf_dichotomy` separating $p=2$ from every odd prime $p \ge 3$), and `R1_two_div_p_ball_const_splitting` / `R1_odd_prime_two_div_p_asymmetry`. Scope note in `REPORT.md` honestly distinguishes `rcritToUltraPow p` from un-subsequenced `rcritToUltra p` (exact formula checked).
  - **Target 3B/3C (Exact $p=3$ `CritStep3Rel` & All-Prime Tame $E_n^{(p)}$ Orthogonality):** `critStep3_R1_and_RCrit` + sharp literal-surjectivity counterexample `R1_p3_split_no_exact_critStep3` ($a = t^{1/3} + t^{5/9} + t^{2/3}$), plus all-prime, all-$n \ge 2$ Hensel cutoff invariance `R1_tame_En_hensel_solve` / `R1_tame_En_hensel_invariance` above `tameCutoff p n = p^n / (p(p^n - 1))` and pure-ring $\Sigma_1$-type split `R1_and_RCrit_tame_En_split_all_prime` with exact scope honesty in `REPORT.md`.
- **Python Verification Script:** `Wave10/r1_multiop_crt/verify_multiop_crt_and_odd_p.py` passed under `/opt/homebrew/bin/python3 -W error` (exit 0, 5/5 checks PASS); stdout matches `REPORT.md`.

---

## Pod 2: `w9-rcrit-acid-test` (`W10RCritEFGame`) — VERIFIED (X)

- **Build:** Sequential `lake build MVLean.Research.LaurentDecidability.W10RCritEFGame` exited 0 with 0 errors and 0 warnings/info on `W10RCritEFGame.lean` across 4,476 lines.
- **Forbidden tokens:** 0 hits comment-inclusive across all 4,476 lines (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `set_option`, `maxHeartbeats`, `dbg_trace`).
- **Axioms:** **50/50** public declarations (40 theorems + 10 defs) strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`, `MISSING=[]`).
- **Semantic & Referee Audit (`#136`):**
  - **Section 1 (`CritStep2Rel` Depth Dichotomy):** `critStep2_minLayer_strict_growth` ($\mathrm{minLayer}(T(b)) = \mathrm{minLayer}(b) + 1$), `R1_no_infinite_critStep2_chain` (0 infinite backward $T$-chains in `R1Quot 2`), explicit 4-term dyadic fixed points `dyadicFixedPt` (`asExtEmbed_dyadicFixedPt_eq_critStep2`, `dyadicFixedPt_injective`), and `RCrit_infinitely_many_disjoint_critStep2_Z_chains` (countably infinitely many pairwise-disjoint $\mathbb{Z}$-chains in `RCrit 2`).
  - **Section 2 (Galois Involution `tau2` & All-$n$ `EnRel` Orthogonality):** Order-2 ring automorphism `tau2` (`tau2_involutive`, `tau2_comp_asExtEmbed`), exact fixed-mod-$t^{1/2}$ descent `tau2_fix_mod_half_eq_asExtEmbed_mod_quarter`, and 1-step quartic-correction proof of all-$n \ge 2$ orthogonality `En_asExtEmbed_iff` & `En_RCrit_iff_R1`.
  - **Section 3 (Unconditional Zero $W_2$ Splitting in `RCrit 2`):** `RCrit_t14_splits_first_layer` + `RCrit_W2_carry_never_splits` (for $b = \mathrm{toRCrit}\,2\,0\,(t^{1/4})$, $z_0^2 + b z_0 = 1$ splits at stage 1 yet for EVERY solution $z_0$, the ring-level $W_2$ carry $z_1^2 + b^2 z_1 = z_0 b$ has NO solution in `RCrit 2`).
  - **Section 4 (Odd-Prime $2/p$-Ball Asymmetry):** Universal all-prime `isInvPElem_pow_sub_one_ball_invariance` & `isInvPElem_E1_ball_invariant` (with honest documentation of the self-caught correction), `isInvPElem_sq_nontrivial_iff_odd_prime`, explicit $p=3$ multi-valuedness `odd_prime_T3_multivalued_on_IsInvPElem` ($a_2 - a_1 = 2 t^{7/9} \ne 0$, $a_1^2 = a_2^2$), and all-odd-prime pure-ring $\Sigma_1$-split inside a single $2/p$-ball `R1_odd_prime_same_beta_ball_sigma1_split`.
  - **Section 5 (Power-of-$p$ Pascal Law, Ultrapower $u_0$, Pullback Sequence, & 2-Tuple EF Matching):** All-prime `pascalPN_prime_pow`, `asExtIter_two_pow_two_t12`, existentially closed `rcritToUltraPow2`, denominator-free `rcritToUltraPow2_u0_ring_formula`, `rcritToUltraPow2_t12_diff_mem_IInfUltra`, infinite-support `r1_not_EnRel2_of_t12_pert`, `RCrit_finite_precision_IInf_pullback_seq` (all $N \ge 2$), explicit 2-tuple EF matching `RCritUltra_matches_R1Ultra_IInf_2tuple_type`, and 1-tuple `(T-depth, E_2)` spectrum match `RCritUltra_R1Ultra_isInv2_type_spectrum_match`. All 50 declaration line numbers and epistemic boundaries match `REPORT.md` 1-to-1.
- **Python Probes:** Both `Wave10/rcrit_ef_game/probe_w10_ef_and_leads.py` and `Wave10/rcrit_ef_game/probe_w10_crt_and_ef.py` passed under `/opt/homebrew/bin/python3 -W error` (exit 0); stdout matches `REPORT.md`.

---

## Pod 3: `w10-hstar-abs-unwind` (`W10HStarAbsUnwind`) — VERIFIED (X)

- **Build:** Sequential `lake build MVLean.Research.LaurentDecidability.W10HStarAbsUnwind` exited 0 with 0 errors and 0 real warnings/info across 4,694 lines (only standard Mathlib `module` suggestions).
- **Forbidden tokens:** 0 hits comment-inclusive across all 4,694 lines (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `set_option`, `maxHeartbeats`, `dbg_trace`).
- **Axioms:** **50/50** public declarations (40 theorems + 8 defs + 2 abbrevs) strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`, `MISSING=[]`).
- **Semantic & Referee Audit (`#134`):**
  - **Target 2A.1 (Multi-Step Coupled Kuhlmann Towers):** `kuhlmann_as_pow_pN_of_perturbed`, `kuhlmann_multistep_pure_smooth_1d` (1D smooth $K_0(v_m)$ collapse for arbitrary depth $m$, stage $N$, prime $p \ge 2$), `single_param_dvr_local_ps_embed`, unconditional infinite-depth/stage `kuhlmann_infinite_coupled_tower_Lval_transfer`, arbitrary-depth integral-perturbation unit-Jacobian `kuhlmann_multistep_perturbed_etale_jacobian` ($J \equiv I_m \pmod{\mathfrak{m}_w}$, $w(\det J - 1) < 1$), constructive `mvPowerSeries_contraction_fixedPoint` & `mvPowerSeries_coupled_kuhlmann_lift`, and sharp polar overtake boundary `kuhlmann_multistep_polar_perturbation_overtake`.
  - **Target 2A.2 (Unified Bézout Ferocious Unwinding & Trichotomy):** `ferocious_bezout_standard_etale_master` ($G'(U) \equiv 1 \pmod{\mathfrak{m}_w}$ for all $q_i \in \mathbb{Z}$, handling both positive and negative exponents), unifying `ferocious_polar_higher_order_etale_unwind` and `ferocious_supercritical_nonpolar_etale_unwind`, plus `ferocious_kuhlmann_telescope_step` and sharp `ferocious_nonpolar_trichotomy_over_K0` (Subcritical/Critical unit derivative, necessity, $m_0 = 1$, and Henselian simple-root lifting; Supercritical exact `↔`).
  - **Target 2B.1 (Generalized Cartier–Weil Selective $p$-Basis):** `CartierAlg`, `cartierFrobHom`, `cartier_norm_eq_frob` ($\mathrm{Norm}_{A/E}(\alpha) = \mathrm{cartierFrobHom}(\alpha)$), `cartier_weil_det_eq_frob_det`, `cartier_weil_rank_eq_p_mul`, multivariate chain rule `pderiv_cartierExpandAlgHom`, `cartier_weil_multiEq_jacobian_master`, `selective_pBasis_multiEq_graph_smooth`, and `selective_pBasis_cartier_valRing_preserv` (exact $\mathcal{O}_{w_1}$ and $\mathfrak{m}_{w_1}$ preservation).
  - **Target 2B.2 (Popescu Regular-Base Boundary & Stubborn CIs S1–S3):** All-rank 1-step `unimodular_cone_resolve_oneStep`, `cross_coupled_ratRk2_kuhlmann_etale_unwind` (`d ≥ 4`, `rat.rk = 2`), `popescu_regular_base_escapes_relative_refutation`, and stubborn defect CIs S1 (`mixed_as_cartier_ci_sharp_threshold`, including `dreamer-bee-w9` `#119` collision-ray dichotomy & exact cancellation), S2 (`nonlinear_coupled_kuhlmann_crossTerm_obstruction`, exact `↔` for $m \ge 2, p \nmid m$), and S3 (`layer2_only_kuhlmann_wp_perturbation_obstruction`, `#119`). All 50 declaration line numbers and scope boundaries match `REPORT.md` 1-to-1.
- **Python Probe Suite:** `Wave10/hstar_abs_unwind/probe_abs_unwind.py` passed under `/opt/homebrew/bin/python3 -W error` (exit 0, 5/5 probes PASS across $p \in \{2, 3, 5\}$); stdout matches `REPORT.md`.

---

## Pod 4: `w10-sig3-curves-and-ci` (`W10Sigma3CurvesCI`) — VERIFIED (X)

- **Build:** Sequential `lake build MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI` exited 0 with 0 errors and 0 real warnings/info across 8,269 lines (only standard Mathlib `module` suggestions).
- **Forbidden tokens:** 0 hits comment-inclusive across all 8,269 lines (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `set_option`, `maxHeartbeats`, `dbg_trace`).
- **Axioms:** **43/43** public declarations (32 theorems + 3 lemmas + 7 defs + 1 abbrev) strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`, `MISSING=[]`).
- **Semantic & Referee Audit (`#140`):**
  - **Section 1 (`WildCurveFamiliesSigma3` — Target 3A.1):** General polynomial-RHS mixed-rank Katz–Gabber curves `katz_gabber_poly_curve_universal_solvable` / `katz_gabber_cartier_reduced_curve_solvable` + sharp degree-$p$ boundary `as_curve_deg_p_with_linear_term_no_solution`; all-prime length-2 Artin–Schreier–Witt ($W_2$) superelliptic curves `asw_W2_superelliptic_curve_universal_solvable` ($\deg Q \le p - 1$); general Kummer/hyperelliptic curves `kummer_hyperelliptic_curve_universal_solvable` (including $p \mid \deg P$) + sharp even-degree boundary `even_hyperelliptic_curve_no_solution`.
  - **Section 2 (`BivarMovingPoleWildDisj` — Target 3A.2):** Arbitrary-rank rational slope ordering `exists_pos_slope_preserving_val_order` (`#124`), bottom-up polar recurrence `additiveOp_poly_bottom_up_recurrence`, 2-var polynomial global single-branch rigidity & transfer `additive_disj_bivar_poly_rigidity_transfer`, sharp 2-var Laurent Berkovich counterexample `bivar_laurent_berkovich_breaks_global_rigidity`, and unconditional arbitrary-rank global $(H^*)^2$ transfer via `m04_normal_form_transfer` for bivariate Laurent (`additive_disj_bivar_laurent_stdCoarsen_transfer`), nonlinear graph moving-pole $y_1 = f(y_2)$ (`additive_disj_moving_pole_graph_stdCoarsen_transfer`), and 3-pole crossing $M_{0,4}$ moving-pole $y_1 y_2 (y_1 - y_2)$ (`additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer`).
  - **Section 3 (`NestedMultiLayerDefectCIs` — Target 3B.1):** Independent audit of S1–S3 (`s1_mixed_as_cartier_three_regimes`, `s1_collision_ray_odd_p_solvable_vs_char2_obs`, `s2_nonlinear_perturbed_kuhlmann_obs`, `s3_polar_and_wp_perturbed_kuhlmann_obs`), unbounded Kuhlmann–Cartier $p \ge 3$ vs. $p = 2$ dichotomy, unbounded 2-layer Kuhlmann–ferocious auto-bound obstruction, all-prime unbounded 2-layer coupled Kuhlmann obstruction + $+0$ sharp boundary, and positive 2-layer coupled fixed-$a_1$ ferocious CI tower transfer (`two_layer_ferocious_fixed_a1_tower_transfer`).
  - **Section 4 (`HilbertRamificationInternalization` — Target 3B.2):** **Closes Wave 9's honest paper boundary on `IsProSolvableField` 100% inside Lean:** `exists_valSubring_lyingOver` + `exists_one_sub_mem_maxIdeal_of_pairwise_incomparable` + `henselian_galois_valSubring_invariant` + `hilbert_ramification_tower_of_invariant_valSubring` (`#124`/`#132`) $\implies$ unconditional `isProSolvableField_of_henselian_finite_residue` (arbitrary-rank Henselian valued field with finite residue field, zero discreteness or external ramification hypotheses) and `A5_henselian_finite_residue_three_branch_disj_transfer`. All 43 declaration line numbers and scope boundaries match `REPORT.md` 1-to-1.
- **Python Probes:** Both `Wave10/sig3_curves_ci/probe_3a_curves_and_moving_poles.py` and `Wave10/sig3_curves_ci/probe_3b_nested_ci_and_ramification.py` passed under `/opt/homebrew/bin/python3 -W error` (exit 0); stdout matches `REPORT.md`.

---

## Pod 5: `w10-perf-bivar-general` (`W10PerfectBivarGeneral`) — VERIFIED (X)

- **Build:** Sequential `lake build MVLean.Research.LaurentDecidability.W10PerfectBivarGeneral` exited 0 with 0 errors and 0 real warnings/info across 16,497 lines.
- **Forbidden tokens:** 0 hits comment-inclusive across all 16,497 lines (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `set_option`, `maxHeartbeats`, `dbg_trace`).
- **Axioms:** **57/57** public declarations (23 theorems + 23 lemmas + 11 defs) strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`, `MISSING=[]`; `weierstrass_euler_identity` uses only `[propext, Quot.sound]`, all other 56 use `[propext, Classical.choice, Quot.sound]`).
- **Semantic & Referee Audit (`#150`):**
  - **Section 1 (Reusable Engines):** `rat2_laurent_smooth_annulus_Wn` (ONLY `hFinRes`, NO `hFinResidue`), `rat2_weighted_blowup_singularity_ball_Wn`, and `rat2_weighted_sing_integral_box_finite_union_cosets_Wn`.
  - **Section 2 (Complete 5-Coeff Weierstrass Cubics & Higher Singularities):** `weierstrass_euler_identity`, `weierstrass_unique_singular_residue_point`, `weierstrass_mult_red_critical_point`, `rat2_weierstrass_good_or_mult_global_finite_union_cosets_Wn` (all $p \ge 2$), `rat2_weierstrass_char2_ordinary_or_mult_global_Wn` ($p=2, c_1 \in \mathcal{O}_L^\times$), **UNCONDITIONAL** `rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn` (ALL $(c_1, c_2, c_3, c_4, c_6) \in L^5$, $p \ge 5$, all Kodaira + singular types), `rat2_weierstrass_singular_cuspidal_global_Wn` (NO `IsHenselianVal v`), and `rat2_tacnode_global_finite_union_cosets_Wn` ($A_{2k-1}$, all $p \ge 2, k \ge 1$).
  - **Section 3 (General Affine Planar Line Arrangements, `#142`):** `rat2_affine_line_arrangement_global_finite_union_cosets_Wn` (ALL $r \ge 0$, all $p \ge 2, n \ge 1$, ZERO `IsHenselianVal v`).
  - **Section 4 (General Binomial Curves & Infinite Residue Fields, `#147`):** Unconditional `rat2_binomial_curve_general_global_Wn` (all $a, b \ge 1$, no splitting, `hFinResidue`), plus master infinite-residue engine `rat2_laurent_split_poly_global_infinite_res_Wn` (ONLY `hFinRes`, ZERO `hFinResidue`, ZERO `IsHenselianVal v`) and 4 global `hFinRes`-only corollaries (`rat2_central_hyperplane_arr_infinite_res_Wn`, `rat2_binomial_cusp_coprime_infinite_res_Wn`, `rat2_tacnode_split_infinite_res_Wn`, `rat2_binomial_curve_split_infinite_res_Wn`).
  - **Section 5 (Exact All-Length $W_n$ `NIP`/`IP` Dichotomy, `#138`):** Pure combinatorial `finite_union_affine_cosets_Wn_NIP` ($(K+1)^N < 2^K$), `translation_inv_Wn_full_surjective_shattering`, `translation_inv_Wn_IP_shattering`, strict top-layer `translation_inv_Wn_top_layer_IP_shattering`, zero-equality `pure_rational_1var_Wn_IP_no_equality`, and direct `NIP` corollaries `rat2_weierstrass_char_ge5_Wn_NIP` & `rat2_affine_line_arrangement_Wn_NIP`. All 57 declaration line numbers and honest scope boundaries (char-2/3 wild additive AS defect wall + splitting in 4D' vs 4E) match `REPORT.md` 1-to-1.
- **Python Probes:** Both `Wave10/perf_bivar_general/probe1_weierstrass_arrangements_cusps.py` and `Wave10/perf_bivar_general/probe2_infinite_res_and_wn_ip.py` passed under `/opt/homebrew/bin/python3 -W error` (exit 0); stdout matches `REPORT.md`.

---

## Optional Non-Blocking Check: `dreamer-bee-w9` (`Wave9/dreamer/DreamerW9RCritDeep.lean`) — CLEAN (scratch)

- **Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/Wave9/dreamer/DreamerW9RCritDeep.lean` exited 0 with 0 errors and 0 warnings across 562 lines.
- **Forbidden tokens:** 0 hits.
- **Axioms:** **22/22** public declarations (including `IterColimit.ι_comm_iterate` and `IterColimit.φ_injective`) strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`, `MISSING=[]`).

---

## Optional Non-Blocking Check: `dreamer-bee-w9` (`Wave10/dreamer/DreamerW10EFDeep.lean`) — CLEAN (scratch)

- **Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/Wave10/dreamer/DreamerW10EFDeep.lean` exited 0 with 0 errors and 0 warnings across 669 lines.
- **Forbidden tokens:** 0 hits comment-inclusive across all 669 lines.
- **Axioms:** **11/11** public declarations (10 theorems + 1 def: `EnRel_prime_Tp_iff`, `RCritUltra_R1Ultra_Zchain_EnRel2_match`, `RCritUltra_R1Ultra_vertical_tower_match`, `EnmRel`, `critStep2_sq_E23_pureRing`, `two_pow_sub_one_dvd_iff_top`, `E35_explicit_witness_R1Quot`, etc.) strictly `⊆ [propext, Classical.choice, Quot.sound]` (`BAD=[]`, `MISSING=[]`).
- **Python Probes:** `exp05_ef_game_and_mixed_types.py`, `exp06_E35_paradox_and_EF_deep.py`, and `exp07_E35_reflection_and_sigma2_audit.py` all passed under `/opt/homebrew/bin/python3 -W error` (exit 0).
