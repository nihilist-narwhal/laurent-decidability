import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MonoidAlgebra.Basic
import MVLean.Research.LaurentDecidability.PosHeisLII
import MVLean.Research.LaurentDecidability.PerfectWittAllLength
import MVLean.Research.LaurentDecidability.HeisenbergPerfectR1

/-!
# Wave 7 (Pod 2 — `w7-perf-global`): Punctured/Global `W_n`, Laurent/Rational Classification, Constrained Varieties, & Minimal `IP`/`TP_2` Boundary Over Perfect `L`

This module resolves Frontier B (Targets 2A & 2B) over perfect rank-1 characteristic-$p$ valued
fields $(L, v)$ with nontrivial valuation and $\mathfrak{m}_L \subseteq \wp(L)$:

1. **Section 1 — Global Multivariable All-Length $W_n$ ($n \ge 1$) on $L^k$ & Open Poly-Annulus / Punctured-Polydisk Collapse:**
   - `exact_multivar_Wn_global_image` & `exact_multivar_W1_global_image`: Global polynomial $W_n$
     images over all of $L^k$ stabilize to a single exact $\mathbb{Z}/p^n\mathbb{Z}$-submodule coset
     cut out purely algebraically by `mvWnGlobalCollapsedSubmodule` ($\wp_n(W_n(L[\mathbf{X}]))$).
   - `exact_multivar_Wn_global_mixed_boolean_iff`: Full mixed positive/negative Boolean reduction
     for global multivariable $W_n$ over $L^k$ when $L / \wp(L)$ is infinite.
   - `mvWnCollapsedSubmodule_shift_eq`: Translation invariance of `mvPolyBallSubring` and
     `mvWnCollapsedSubmodule` across $\overline{B}(\mathbf{0}, \mathbf{r})$.
   - `exact_multivar_Wn_poly_annulus_image`, `exact_multivar_Wn_punctured_polydisk_image`,
     `exact_multivar_Wn_torus_image`, `exact_multivar_Wn_polydisk_diff_finset_image`: Polynomial
     $W_n$ images on open poly-annuli $A(\mathbf{r}_1, \mathbf{r}_2)$, punctured polydisks
     $(\mathfrak{m}_L \setminus \{0\})^k$, coordinate tori $(L^\times)^k$, and polydisks minus any
     finite set are **identical** to the full open polydisk / global coset.

2. **Section 2 — Closed Balls, Valuation Spheres, & All-Prime Smooth Anisotropic Conics:**
   - `closed_ball_char2_univariate_W1_affine`, `closed_ball_and_sphere_odd_p_non_affine`,
     `closed_ball_char2_bivar_bilinear_non_affine`,
     `exists_anisotropic_quad_fp`, `anisotropic_conic_global_W1_non_affine`.

3. **Section 3 — Exact Multivariable & Univariate Laurent $W_1$ Shell Theorem & Finite-Union Classification:**
   - `exact_mvLaurent_shell_W1_image`, `mvLaurent_valuation_domain_finite_union_cosets`,
     `laurent_X_invX_exact_image_and_non_affine`, `laurent_punctured_mL_exact_image_and_non_affine`,
     `laurent_punctured_mL_overlap_surjective`, `laurent_four_row_boundary_decoupling`.

4. **Section 4 — Rational Functions with Poles & Pole-Heisenberg Sharp Valuation Threshold:**
   - `rational_invX_invXsub1_exact_image`, `rational_unramified_wp_denom_exact_image`,
     `pole_heisenberg_punctured_mL_sharp_threshold`.

5. **Section 5 — Exact Minimal 1-Equation Bilinear $W_1$ `IP`, All-Order `IP_d`, Plane-Curve `IP`, & `TP_2` Boundary:**
   - `bilinear_wp_target_realization`, `minimal_bilinear_W1_IP_shattering`,
     `minimal_punctured_ball_W1_IP_shattering`, `minimal_multilinear_W1_IPd_shattering`,
     `plane_curve_single_W1_IP_shattering`, `minimal_bilinear_W1_TP2_array`,
     `finite_wp_blocks_bilinear_TP2`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W7PerfectGlobal

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
open MVLean.Research.LaurentDecidability.PerfectWittAllLength
open MVLean.Research.LaurentDecidability.PosHeisLII
open Polynomial Finset

/-! ## Section 1: Global Multivariable All-Length $W_n$ on $L^k$ & Poly-Annulus / Punctured Collapse -/

section GlobalAndAnnulusWn

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-! ### 1.1 Purely Algebraic Global $W_n$ & $W_1$ Collapse -/

omit [CharP L p] in
private lemma mvWnEval_sub {n k : ℕ} (W₁ W₂ : Wn p n (MvPolynomial (Fin k) L)) (x : Fin k → L) :
    mvWnEval p (W₁ - W₂) x = mvWnEval p W₁ x - mvWnEval p W₂ x :=
  map_sub (wnMap p n (MvPolynomial.eval x)) W₁ W₂

private lemma mvWnEval_wp {n k : ℕ} (U : Wn p n (MvPolynomial (Fin k) L)) (x : Fin k → L) :
    mvWnEval p (wnWp p n U) x = wnWp p n (mvWnEval p U x) :=
  wnMap_wp p n (MvPolynomial.eval x) U

omit [CharP L p] in
private lemma wnEval_sub {n : ℕ} (W₁ W₂ : Wn p n (Polynomial L)) (x : L) :
    wnEval p (W₁ - W₂) x = wnEval p W₁ x - wnEval p W₂ x :=
  map_sub (wnMap p n (Polynomial.evalRingHom x)) W₁ W₂

private lemma wnEval_wp {n : ℕ} (U : Wn p n (Polynomial L)) (x : L) :
    wnEval p (wnWp p n U) x = wnWp p n (wnEval p U x) :=
  wnMap_wp p n (Polynomial.evalRingHom x) U

private lemma wnZsmul_neg_one {R : Type*} [CommRing R] [CharP R p] {n : ℕ} (x : Wn p n R) :
    wnZsmul p n (-1) x = -x := by
  have h : wnZsmul p n (-1) x + x = 0 := by
    have h1 : wnZsmul p n (-1) x + wnZsmul p n 1 x = 0 := by
      rw [← wnZsmul_add_scalar, neg_add_cancel, wnZsmul_zero]
    rwa [wnZsmul_one] at h1
  exact eq_neg_of_add_eq_zero_left h

private lemma mv_eval_zero_eq_coeff_zero' {k : ℕ} (f : MvPolynomial (Fin k) L) :
    MvPolynomial.eval (0 : Fin k → L) f = f.coeff 0 := by
  conv_lhs => rw [f.as_sum, map_sum]
  by_cases h0 : (0 : Fin k →₀ ℕ) ∈ f.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro d _ hd0
      rw [MvPolynomial.eval_monomial]
      have hex : ∃ i : Fin k, d i ≠ 0 := by
        by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hex
      have hp0 : d.prod (fun n e => (0 : Fin k → L) n ^ e) = 0 := by
        unfold Finsupp.prod
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
      rw [hp0, mul_zero]
    · intro h; exact (h h0).elim
  · rw [MvPolynomial.notMem_support_iff.mp h0]
    apply Finset.sum_eq_zero; intro d hd
    have hd0 : d ≠ 0 := fun heq => h0 (heq ▸ hd)
    rw [MvPolynomial.eval_monomial]
    have hex : ∃ i : Fin k, d i ≠ 0 := by
      by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    have hp0 : d.prod (fun n e => (0 : Fin k → L) n ^ e) = 0 := by
      unfold Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
    rw [hp0, mul_zero]

private lemma exists_pos_coord_of_ne_zero {k : ℕ} {d : Fin k →₀ ℕ} (hd0 : d ≠ 0) :
    ∃ j : Fin k, 1 ≤ d j := by
  by_contra hall; push Not at hall
  apply hd0; ext j
  have hj := hall j
  change d j = 0; omega

/-- Purely algebraic global $W_1$-collapse: `mvAsReduce p f` has no nonzero monomials
(equivalently, `f - C (f.coeff 0) ∈ wp (MvPolynomial (Fin k) L)`). -/
def IsMvGlobalCollapsed [PerfectRing L p] {k : ℕ} (f : MvPolynomial (Fin k) L) : Prop :=
  ∀ d : Fin k →₀ ℕ, d ≠ 0 → (mvAsReduce p f).coeff d = 0

lemma isMvGlobalCollapsed_iff_inWP [PerfectRing L p] {k : ℕ} (f : MvPolynomial (Fin k) L) :
    IsMvGlobalCollapsed p f ↔
      ∃ u : MvPolynomial (Fin k) L, wp p u = f - MvPolynomial.C (MvPolynomial.eval 0 f) := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  constructor
  · intro hglob
    refine ⟨mvAsReduceU p f, ?_⟩
    have hwp := wp_mvAsReduceU p f
    have hred_eq : mvAsReduce p f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
      ext d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd
      · subst hd; rw [mvAsReduce_coeff_zero, mv_eval_zero_eq_coeff_zero']
      · exact hglob d (Ne.symm hd)
    rw [hred_eq] at hwp
    exact hwp
  · rintro ⟨u, hu⟩ d hd
    have hu_sub : MvPolynomial.eval 0 f = f.coeff 0 := mv_eval_zero_eq_coeff_zero' f
    let u₀ : MvPolynomial (Fin k) L := u - MvPolynomial.C (u.coeff 0)
    have hu₀_zero : u₀.coeff 0 = 0 := by simp [u₀]
    have hwp_u₀ : wp p u₀ = f - MvPolynomial.C (f.coeff 0) - MvPolynomial.C (wp p (u.coeff 0)) := by
      dsimp only [u₀]
      rw [wp_sub, hu, hu_sub]
      have hC : wp p (MvPolynomial.C (u.coeff 0) : MvPolynomial (Fin k) L) =
          MvPolynomial.C (wp p (u.coeff 0)) := by
        unfold wp; rw [← map_pow, ← map_sub]
      rw [hC]
    have hf_eq : f = MvPolynomial.C (f.coeff 0 + wp p (u.coeff 0)) + wp p u₀ := by
      rw [hwp_u₀, map_add]; ring
    rw [hf_eq, mvAsReduce_add, mvAsReduce_wp_eq_zero_of_coeff_zero p u₀ hu₀_zero, add_zero]
    rw [mvAsReduce_coeff]
    apply Finset.sum_eq_zero; intro e he
    have he0 : e = 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at he
      split_ifs at he with h
      · exact h.symm
      · exact (he rfl).elim
    subst he0
    rw [mvSplitP_zero]
    simp [hd.symm]

/-- Global `W_1`-collapsed `𝔽_p`-subspace of `F : Fin m → L[X_1, ..., X_k]`. -/
def mvGlobalCollapsedSubspace [PerfectRing L p] {k m : ℕ} (F : Fin m → MvPolynomial (Fin k) L) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := { c | IsMvGlobalCollapsed p (mvLinComb p F c) }
  zero_mem' := by
    change IsMvGlobalCollapsed p (mvLinComb p F 0)
    have h0 : mvLinComb p F 0 = 0 := by unfold mvLinComb; simp
    rw [h0]; intro d _; rw [mvAsReduce_zero]; simp
  add_mem' := fun {a b} ha hb d hd => by
    change (mvAsReduce p (mvLinComb p F (a + b))).coeff d = 0
    have hadd : mvLinComb p F (a + b) = mvLinComb p F a + mvLinComb p F b := by
      unfold mvLinComb; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; simp [add_mul]
    rw [hadd, mvAsReduce_add]
    have hc : (mvAsReduce p (mvLinComb p F a) + mvAsReduce p (mvLinComb p F b)).coeff d =
        (mvAsReduce p (mvLinComb p F a)).coeff d + (mvAsReduce p (mvLinComb p F b)).coeff d := by
      simp
    rw [hc, ha d hd, hb d hd, add_zero]
  smul_mem' := fun a {c} hc d hd => by
    change (mvAsReduce p (mvLinComb p F (a • c))).coeff d = 0
    have hsm : mvLinComb p F (a • c) = MvPolynomial.C (zcast p a) * mvLinComb p F c := by
      unfold mvLinComb; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    rw [hsm, mvAsReduce_zcast_smul, MvPolynomial.coeff_C_mul, hc d hd, mul_zero]

/-- Purely algebraic global $W_n$-collapse: `mvWnReduce p W = 0`
(equivalently, `W - mvWnConst p (mvWnEval p W 0) ∈ ℘_n(W_n(L[X_1, ..., X_k]))`). -/
def IsMvWnGlobalCollapsed [PerfectRing L p] {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) : Prop :=
  mvWnReduce p W = 0

lemma isMvWnGlobalCollapsed_iff_inWnWP [PerfectRing L p] {n k : ℕ}
    (W : Wn p n (MvPolynomial (Fin k) L)) :
    IsMvWnGlobalCollapsed p W ↔
      InWnWP p n (W - mvWnConst p (mvWnEval p W 0)) := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  constructor
  · intro h0
    obtain ⟨U, _, hwp⟩ := mvWnReduce_sub_inWnWP p W
    rw [h0, sub_zero] at hwp
    exact ⟨U, hwp.symm⟩
  · rintro ⟨U, hU⟩
    let U₀ : Wn p n (MvPolynomial (Fin k) L) := U - mvWnConst p (mvWnEval p U 0)
    have hU₀_eval : mvWnEval p U₀ 0 = 0 := by
      dsimp only [U₀]
      rw [mvWnEval_sub, mvWnEval_const, sub_self]
    have hwp_U0 : wnWp p n (mvWnEval p U 0) = 0 := by
      have hev := congrArg (fun X => mvWnEval p X 0) hU
      rw [mvWnEval_wp, mvWnEval_sub, mvWnEval_const, sub_self] at hev
      exact hev
    have hwp_U₀ : wnWp p n U₀ = W - mvWnConst p (mvWnEval p W 0) := by
      dsimp only [U₀]
      rw [map_sub, hU]
      have hconst_wp : wnWp p n (mvWnConst (k := k) p (mvWnEval p U 0)) = 0 := by
        unfold mvWnConst
        rw [← wnMap_wp, hwp_U0, map_zero]
      rw [hconst_wp, sub_zero]
    obtain ⟨V, hV0, hVwp⟩ := mvWnReduce_sub_inWnWP p W
    have hdiff : mvWnReduce p W - 0 = wnWp p n (U₀ - V) := by
      rw [sub_zero, map_sub, hwp_U₀, ← hVwp]; abel
    exact (mvWnReduce_unique p
      (R₁ := mvWnReduce p W) (R₂ := 0) (U := U₀ - V)
      (mvWnReduce_coord_reduced p W)
      (fun i => by rw [TruncatedWittVector.coeff_zero, mvAsReduce_zero])
      (by rw [mvWnEval_sub, hU₀_eval, hV0, sub_zero])
      hdiff).1

lemma isMvWnGlobalCollapsed_of_forall_collapsed [PerfectRing L p] {n k : ℕ}
    (W : Wn p n (MvPolynomial (Fin k) L)) :
    IsMvWnGlobalCollapsed p W → ∀ r : Fin k → ℝ, IsMvWnCollapsedAt v p W r := by
  intro h0 r i
  rw [h0, TruncatedWittVector.coeff_zero]
  exact isMvCollapsedAt_zero v p r

/-- If `W` is NOT globally $W_n$-collapsed, there exists a finite radius `R : ℝ` such that
`W` is NOT `W_n`-collapsed on `B°(0, (r, ..., r))` for ANY `r ≤ R`. -/
lemma exists_radius_not_isMvWnCollapsedAt [PerfectRing L p] {n k : ℕ}
    {W : Wn p n (MvPolynomial (Fin k) L)}
    (hnc : ¬ IsMvWnGlobalCollapsed p W) :
    ∃ R : ℝ, ∀ r : ℝ, r ≤ R → ¬ IsMvWnCollapsedAt v p W (fun _ => r) := by
  have hex_i : ∃ i : Fin n, (mvWnReduce p W).coeff i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hnc
    exact TruncatedWittVector.ext fun i => by rw [TruncatedWittVector.coeff_zero]; exact hall i
  obtain ⟨i, hi_ne⟩ := hex_i
  set f := (mvWnReduce p W).coeff i
  have hf_red : mvAsReduce p f = f := mvWnReduce_coord_reduced p W i
  have hf_coeff0 : f.coeff 0 = 0 := by
    have := congrArg (fun x => x.coeff i) (mvWnReduce_eval_zero p W)
    rw [coeff_mvWnEval, TruncatedWittVector.coeff_zero, mv_eval_zero_eq_coeff_zero'] at this
    exact this
  have hex_d : ∃ d : Fin k →₀ ℕ, d ≠ 0 ∧ f.coeff d ≠ 0 := by
    by_contra hall; push Not at hall
    apply hi_ne; ext d
    by_cases hd0 : d = 0
    · subst hd0; rw [hf_coeff0]; simp
    · rw [hall d hd0]; simp
  obtain ⟨d, hd0, hfd⟩ := hex_d
  have hd_prim : ∃ j : Fin k, ¬ (p ∣ d j) := by
    by_contra hall; push Not at hall
    have hzero : (mvAsReduce p f).coeff d = 0 := mvAsReduce_coeff_all_dvd p f hd0 hall
    rw [hf_red] at hzero
    exact hfd hzero
  have hsum_ge1 : (1 : ℝ) ≤ ∑ j : Fin k, (d j : ℝ) := by
    obtain ⟨j₀, hj₀⟩ := exists_pos_coord_of_ne_zero hd0
    have hle : (d j₀ : ℝ) ≤ ∑ j : Fin k, (d j : ℝ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg (d j)) (Finset.mem_univ j₀)
    have hj1 : (1 : ℝ) ≤ (d j₀ : ℝ) := by exact_mod_cast hj₀
    linarith
  refine ⟨-(|addVal v (f.coeff d)| + 1), fun r hr hcol => ?_⟩
  have hge := hcol i d hd0 hd_prim
  rw [hf_red] at hge
  rcases hge with hzero | hval_ge
  · exact hfd hzero
  · have hdot : mvDotR d (fun _ => r) = (∑ j : Fin k, (d j : ℝ)) * r := by
      unfold mvDotR; rw [Finset.sum_mul]
    rw [hdot] at hval_ge
    have hr_neg : r < 0 := by
      have : 0 ≤ |addVal v (f.coeff d)| := abs_nonneg _
      linarith
    have hmul : (∑ j : Fin k, (d j : ℝ)) * r ≤ 1 * r :=
      mul_le_mul_of_nonpos_right hsum_ge1 hr_neg.le
    have habs : addVal v (f.coeff d) ≤ |addVal v (f.coeff d)| := le_abs_self _
    linarith

/-- Global algebraic $W_n$-collapsed `ℤ/p^nℤ`-submodule of `W : Fin m → W_n(L[X_1, ..., X_k])`. -/
def mvWnGlobalCollapsedSubmodule [PerfectRing L p] {n k m : ℕ}
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L)) :
    Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)) where
  carrier := { c | IsMvWnGlobalCollapsed p (wnLinComb p W c) }
  zero_mem' := by
    have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
    change IsMvWnGlobalCollapsed p (wnLinComb p W 0)
    rw [wnLinComb_zero, isMvWnGlobalCollapsed_iff_inWnWP]
    have h0 : mvWnEval p (0 : Wn p n (MvPolynomial (Fin k) L)) 0 = 0 := by
      unfold mvWnEval; rw [map_zero]
    rw [h0]
    have hc0 : mvWnConst p (0 : Wn p n L) = (0 : Wn p n (MvPolynomial (Fin k) L)) := by
      unfold mvWnConst; rw [map_zero]
    rw [hc0, sub_zero]
    exact inWnWP_zero p n
  add_mem' := fun {a b} ha hb => by
    have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
    change IsMvWnGlobalCollapsed p (wnLinComb p W a) at ha
    change IsMvWnGlobalCollapsed p (wnLinComb p W b) at hb
    change IsMvWnGlobalCollapsed p (wnLinComb p W (a + b))
    rw [wnLinComb_add, isMvWnGlobalCollapsed_iff_inWnWP]
    rw [isMvWnGlobalCollapsed_iff_inWnWP] at ha hb
    have hrew : (wnLinComb p W a + wnLinComb p W b) -
        mvWnConst p (mvWnEval p (wnLinComb p W a + wnLinComb p W b) 0) =
        (wnLinComb p W a - mvWnConst p (mvWnEval p (wnLinComb p W a) 0)) +
        (wnLinComb p W b - mvWnConst p (mvWnEval p (wnLinComb p W b) 0)) := by
      have hev : mvWnEval p (wnLinComb p W a + wnLinComb p W b) 0 =
          mvWnEval p (wnLinComb p W a) 0 + mvWnEval p (wnLinComb p W b) 0 := map_add _ _ _
      have hc : mvWnConst (k := k) p (mvWnEval p (wnLinComb p W a) 0 + mvWnEval p (wnLinComb p W b) 0) =
          mvWnConst (k := k) p (mvWnEval p (wnLinComb p W a) 0) +
          mvWnConst (k := k) p (mvWnEval p (wnLinComb p W b) 0) :=
        map_add (wnMap p n (MvPolynomial.C (σ := Fin k))) _ _
      rw [hev, hc]; abel
    rw [hrew]
    exact inWnWP_add p ha hb
  smul_mem' := fun a {c} hc => by
    have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
    change IsMvWnGlobalCollapsed p (wnLinComb p W c) at hc
    change IsMvWnGlobalCollapsed p (wnLinComb p W (a • c))
    rw [wnLinComb_smul, isMvWnGlobalCollapsed_iff_inWnWP]
    rw [isMvWnGlobalCollapsed_iff_inWnWP] at hc
    have hrew : wnZsmul p n a (wnLinComb p W c) -
        mvWnConst p (mvWnEval p (wnZsmul p n a (wnLinComb p W c)) 0) =
        wnZsmul p n a (wnLinComb p W c - mvWnConst p (mvWnEval p (wnLinComb p W c) 0)) := by
      have hev : mvWnEval p (wnZsmul p n a (wnLinComb p W c)) 0 =
          wnZsmul p n a (mvWnEval p (wnLinComb p W c) 0) := wnMap_zsmul p n _ a _
      have hcz : mvWnConst (k := k) p (wnZsmul p n a (mvWnEval p (wnLinComb p W c) 0)) =
          wnZsmul p n a (mvWnConst (k := k) p (mvWnEval p (wnLinComb p W c) 0)) :=
        wnMap_zsmul p n (MvPolynomial.C (σ := Fin k)) a _
      rw [hev, hcz, wnZsmul_sub]
    rw [hrew]
    exact inWnWP_nsmul p a.val hc

@[simp]
lemma mem_mvWnGlobalCollapsedSubmodule [PerfectRing L p] {n k m : ℕ}
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L)) (c : Fin m → ZMod (p ^ n)) :
    c ∈ mvWnGlobalCollapsedSubmodule p W ↔ IsMvWnGlobalCollapsed p (wnLinComb p W c) :=
  Iff.rfl

/-- **Finite-Radius Stabilization:** For EVERY multivariable Witt polynomial tuple `W`,
there exists a finite threshold `R₀ : ℝ` such that for ALL `r ≤ R₀`, the open-polydisk
collapsed submodule `mvWnCollapsedSubmodule v p W (fun _ => r)` equals the purely algebraic
global kernel `mvWnGlobalCollapsedSubmodule p W`! -/
theorem exists_radius_mvWnCollapsedSubmodule_eq_global [PerfectRing L p]
    {n k m : ℕ}
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L)) :
    ∃ R₀ : ℝ, ∀ r : ℝ, r ≤ R₀ →
      mvWnCollapsedSubmodule v p W (fun _ => r) = mvWnGlobalCollapsedSubmodule p W := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  let badC : Finset (Fin m → ZMod (p ^ n)) :=
    Finset.univ.filter fun c => c ∉ mvWnGlobalCollapsedSubmodule p W
  have hex : ∀ c ∈ badC,
      ∃ R : ℝ, ∀ r : ℝ, r ≤ R → ¬ IsMvWnCollapsedAt v p (wnLinComb p W c) (fun _ => r) := by
    intro c hc
    have hnot : ¬ IsMvWnGlobalCollapsed p (wnLinComb p W c) := by
      simpa [mem_mvWnGlobalCollapsedSubmodule] using (Finset.mem_filter.mp hc).2
    exact exists_radius_not_isMvWnCollapsedAt v p hnot
  choose R_of hR_of using fun c : {c // c ∈ badC} => hex c.1 c.2
  let S : Finset ℝ := insert 0 (badC.attach.image R_of)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨S.min' hS_ne, fun r hr => ?_⟩
  ext c
  constructor
  · intro hc
    by_contra hnot
    have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot⟩
    have hmemS : R_of ⟨c, hc_bad⟩ ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨c, hc_bad⟩, Finset.mem_attach _ _, rfl⟩)
    have hr_le : r ≤ R_of ⟨c, hc_bad⟩ := le_trans hr (Finset.min'_le S _ hmemS)
    exact hR_of ⟨c, hc_bad⟩ r hr_le hc
  · intro hc
    rw [mem_mvWnGlobalCollapsedSubmodule] at hc
    exact isMvWnGlobalCollapsed_of_forall_collapsed v p (wnLinComb p W c) hc (fun _ => r)

omit [Fact p.Prime] [CharP L p] in
private lemma mvShiftPoly_zero_vec {k : ℕ} (f : MvPolynomial (Fin k) L) :
    mvShiftPoly f 0 = f := by
  unfold mvShiftPoly mvShiftPolyHom
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => rw [map_add, hg, hh]
  | mul_X g i hg => simp

omit [CharP L p] in
private lemma mvWnShift_zero_vec {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) :
    mvWnShift p W 0 = W :=
  TruncatedWittVector.ext fun j => by rw [coeff_mvWnShift]; exact mvShiftPoly_zero_vec _

/-- **THEOREM 1A (Exact Global Multivariable All-Length $W_n$ Theorem on ALL of $L^k$ — Target 2B):**
Over ANY perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation, for EVERY Witt length $n \ge 1$, EVERY $k, m \in \mathbb{N}$, EVERY
$W : \mathrm{Fin}\,m \to W_n(L[X_1, \dots, X_k])$, and EVERY $\xi : \mathrm{Fin}\,m \to W_n(L)$:
the global joint image over ALL of $L^k$ (no ball restriction, unbounded poles!) is **EXACTLY**
the single $\mathbb{Z}/p^n\mathbb{Z}$-submodule coset cut out purely algebraically by
`mvWnGlobalCollapsedSubmodule p W`! -/
theorem exact_multivar_Wn_global_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n k m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L))
    (ξ : Fin m → Wn p n L) :
    (∃ x : Fin k → L, ∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ↔
    (∀ c ∈ mvWnGlobalCollapsedSubmodule p W,
      WnEq p n (wnLinComb p (fun i => mvWnEval p (W i) 0) c) (wnLinComb p ξ c)) := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  constructor
  · rintro ⟨x, hsol⟩ c hc
    rw [mem_mvWnGlobalCollapsedSubmodule, isMvWnGlobalCollapsed_iff_inWnWP] at hc
    obtain ⟨U, hU⟩ := hc
    have hev := congrArg (fun X => mvWnEval p X x) hU
    rw [mvWnEval_wp, mvWnEval_sub, mvWnEval_const] at hev
    have hweq : WnEq p n (mvWnEval p (wnLinComb p W c) 0) (mvWnEval p (wnLinComb p W c) x) :=
      wnEq_symm p ⟨mvWnEval p U x, hev⟩
    have hev0 : mvWnEval p (wnLinComb p W c) 0 = wnLinComb p (fun i => mvWnEval p (W i) 0) c := by
      unfold mvWnEval; rw [wnLinComb_map]
    have hevx : mvWnEval p (wnLinComb p W c) x = wnLinComb p (fun i => mvWnEval p (W i) x) c := by
      unfold mvWnEval; rw [wnLinComb_map]
    rw [hev0, hevx] at hweq
    exact wnEq_trans p hweq (wnEq_linComb p c hsol)
  · intro haff
    obtain ⟨R₀, hR₀⟩ := exists_radius_mvWnCollapsedSubmodule_eq_global v p W
    have hshift0 : (fun i => mvWnShift p (W i) 0) = W := funext fun i => mvWnShift_zero_vec p (W i)
    have hpoly := (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn W 0 (fun _ => R₀) ξ).mpr
    rw [hshift0, hR₀ R₀ le_rfl] at hpoly
    obtain ⟨x, _, hsol⟩ := hpoly haff
    exact ⟨x, hsol⟩

/-- **Corollary 1A' (Exact Global Multivariable $W_1$ Image on ALL of $L^k$):**
Specialized to $W_1$, the global image of `(F_1, ..., F_m) : Fin m → L[X_1, ..., X_k]` over all
of $L^k$ is the single affine $\mathbb{F}_p$-subspace cut out by `mvGlobalCollapsedSubspace p F`. -/
theorem exact_multivar_W1_global_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {k m : ℕ} (F : Fin m → MvPolynomial (Fin k) L) (α : Fin m → L) :
    (∃ x : Fin k → L, ∀ i : Fin m, ASEq p (MvPolynomial.eval x (F i)) (α i)) ↔
    (∀ c ∈ mvGlobalCollapsedSubspace p F,
      ASEq p (∑ i : Fin m, zcast p (c i) * MvPolynomial.eval 0 (F i))
             (∑ i : Fin m, zcast p (c i) * α i)) := by
  classical
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  constructor
  · rintro ⟨x, hsol⟩ c hc
    have hwp_in := (isMvGlobalCollapsed_iff_inWP p (mvLinComb p F c)).mp hc
    obtain ⟨u, hu⟩ := hwp_in
    have hev := congrArg (MvPolynomial.eval x) hu
    simp only [map_sub, MvPolynomial.eval_C] at hev
    have hwp_x : InWP p (MvPolynomial.eval x (mvLinComb p F c) -
        MvPolynomial.eval 0 (mvLinComb p F c)) := by
      refine ⟨MvPolynomial.eval x u, ?_⟩
      simpa [wp] using hev
    have hcomb_eval : ∀ z : Fin k → L,
        MvPolynomial.eval z (mvLinComb p F c) =
          ∑ i : Fin m, zcast p (c i) * MvPolynomial.eval z (F i) := by
      intro z; unfold mvLinComb; simp
    rw [hcomb_eval x, hcomb_eval 0] at hwp_x
    have h0x : ASEq p (∑ i : Fin m, zcast p (c i) * MvPolynomial.eval 0 (F i))
        (∑ i : Fin m, zcast p (c i) * MvPolynomial.eval x (F i)) :=
      asEq_symm p hwp_x
    have hxα : ASEq p (∑ i : Fin m, zcast p (c i) * MvPolynomial.eval x (F i))
        (∑ i : Fin m, zcast p (c i) * α i) := by
      apply asEq_sum; intro i _
      exact asEq_zcast_mul p (c i) (hsol i)
    exact asEq_trans p h0x hxα
  · intro haff
    let badC : Finset (Fin m → ZMod p) :=
      Finset.univ.filter fun c => c ∉ mvGlobalCollapsedSubspace p F
    have hex : ∀ c ∈ badC,
        ∃ R : ℝ, ∀ r : ℝ, r ≤ R → ¬ IsMvCollapsedAt v p (mvLinComb p F c) (fun _ => r) := by
      intro c hc
      have hnot : ¬ IsMvGlobalCollapsed p (mvLinComb p F c) := (Finset.mem_filter.mp hc).2
      unfold IsMvGlobalCollapsed at hnot; push Not at hnot
      obtain ⟨d, hd0, hfd⟩ := hnot
      have hd_prim : ∃ j : Fin k, ¬ (p ∣ d j) := by
        by_contra hall; push Not at hall
        exact hfd (mvAsReduce_coeff_all_dvd p _ hd0 hall)
      have hsum_ge1 : (1 : ℝ) ≤ ∑ j : Fin k, (d j : ℝ) := by
        obtain ⟨j₀, hj₀⟩ := exists_pos_coord_of_ne_zero hd0
        have hle : (d j₀ : ℝ) ≤ ∑ j : Fin k, (d j : ℝ) :=
          Finset.single_le_sum (fun j _ => Nat.cast_nonneg (d j)) (Finset.mem_univ j₀)
        have hj1 : (1 : ℝ) ≤ (d j₀ : ℝ) := by exact_mod_cast hj₀
        linarith
      let R : ℝ := -(|addVal v ((mvAsReduce p (mvLinComb p F c)).coeff d)| + 1)
      refine ⟨R, fun r hr hcol => ?_⟩
      rcases hcol d hd0 hd_prim with h0 | hge
      · exact hfd h0
      · have hdot : mvDotR d (fun _ => r) = (∑ j : Fin k, (d j : ℝ)) * r := by
          unfold mvDotR; rw [Finset.sum_mul]
        rw [hdot] at hge
        have hr_neg : r < 0 := by
          have : 0 ≤ |addVal v ((mvAsReduce p (mvLinComb p F c)).coeff d)| := abs_nonneg _
          linarith
        have hmul : (∑ j : Fin k, (d j : ℝ)) * r ≤ 1 * r :=
          mul_le_mul_of_nonpos_right hsum_ge1 hr_neg.le
        have habs : addVal v ((mvAsReduce p (mvLinComb p F c)).coeff d) ≤
            |addVal v ((mvAsReduce p (mvLinComb p F c)).coeff d)| := le_abs_self _
        linarith
    choose R_of hR_of using fun c : {c // c ∈ badC} => hex c.1 c.2
    let S : Finset ℝ := insert 0 (badC.attach.image R_of)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
    let R₀ : ℝ := S.min' hS_ne
    have hshift0 : (fun i => mvShiftPoly (F i) 0) = F := funext fun i => mvShiftPoly_zero_vec (F i)
    have hpoly := (exact_multivar_W1_polydisk_image v p hHensel hNontriv F 0 (fun _ => R₀) α).mpr
    rw [hshift0] at hpoly
    have hsub_eq : mvCollapsedSubspace v p F (fun _ => R₀) = mvGlobalCollapsedSubspace p F := by
      ext c; constructor
      · intro hc
        by_contra hnot
        have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot⟩
        have hmemS : R_of ⟨c, hc_bad⟩ ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨c, hc_bad⟩, Finset.mem_attach _ _, rfl⟩)
        exact hR_of ⟨c, hc_bad⟩ R₀ (Finset.min'_le S _ hmemS) hc
      · intro hc d hd _; rw [hc d hd]; exact hasValGe_zero v _
    rw [hsub_eq] at hpoly
    obtain ⟨x, _, hsol⟩ := hpoly haff
    exact ⟨x, hsol⟩

/-- **THEOREM 1B (Global Multivariable All-Length $W_n$ Mixed Positive/Negative Boolean Reduction):**
When $L / \wp_1(L)$ is infinite, any finite conjunction of positive global $W_n$-equations and
negated global $W_n$-inequalities on $L^k$ is simultaneously solvable **iff** the positive system
is solvable and each negated clause is individually consistent with the positive system! -/
theorem exact_multivar_Wn_global_mixed_boolean_iff [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hInf : ∀ s : Finset L, ∃ a : L, ∀ x ∈ s, ¬ ASEq p a x)
    {n k m q : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L)) (ξ : Fin m → Wn p n L)
    (U : Fin q → Wn p n (MvPolynomial (Fin k) L)) (η : Fin q → Wn p n L) :
    (∃ x : Fin k → L,
      (∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ∧
      (∀ j : Fin q, ¬ WnEq p n (mvWnEval p (U j) x) (η j))) ↔
    ((∃ x : Fin k → L, ∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ∧
     (∀ j : Fin q, ∃ x : Fin k → L,
      (∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ∧
      ¬ WnEq p n (mvWnEval p (U j) x) (η j))) := by
  classical
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  constructor
  · rintro ⟨x, hpos, hneg⟩
    exact ⟨⟨x, hpos⟩, fun j => ⟨x, hpos, hneg j⟩⟩
  · rintro ⟨⟨x_pos, hpos_sol⟩, hneg_each⟩
    let WU : Fin (m + q) → Wn p n (MvPolynomial (Fin k) L) := Fin.append W U
    obtain ⟨R₀, hR₀⟩ := exists_radius_mvWnCollapsedSubmodule_eq_global v p WU
    let r : Fin k → ℝ := fun _ => R₀
    let badC : Finset (Fin (m + q) → ZMod (p ^ n)) :=
      Finset.univ.filter fun c => c ∉ mvWnCollapsedSubmodule v p WU r
    have hfirst_ex : ∀ c ∈ badC,
        ∃ i₀ : ℕ, ∃ hi₀ : i₀ < n,
          ¬ IsMvCollapsedAt v p ((mvWnReduce p (wnLinComb p WU c)).coeff ⟨i₀, hi₀⟩) r ∧
          ∀ j : ℕ, j < i₀ → ∀ hj : j < n,
            IsMvCollapsedAt v p ((mvWnReduce p (wnLinComb p WU c)).coeff ⟨j, hj⟩) r := by
      intro c hc
      have hnc : ¬ IsMvWnCollapsedAt v p (wnLinComb p WU c) r := (Finset.mem_filter.mp hc).2
      unfold IsMvWnCollapsedAt at hnc; push Not at hnc
      obtain ⟨i, hi⟩ := hnc
      have hex : ∃ j : ℕ, ∃ hj : j < n,
          ¬ IsMvCollapsedAt v p ((mvWnReduce p (wnLinComb p WU c)).coeff ⟨j, hj⟩) r :=
        ⟨i.1, i.2, hi⟩
      let i₀ := Nat.find hex
      obtain ⟨hi₀, hnot⟩ := Nat.find_spec hex
      refine ⟨i₀, hi₀, hnot, fun j hjlt hj => ?_⟩
      by_contra hbad
      exact Nat.find_min hex hjlt ⟨hj, hbad⟩
    choose i₀_of hi₀_of hnot_of hmin_of using fun c : {c // c ∈ badC} => hfirst_ex c.1 c.2
    let 𝒢 : Finset (MvPolynomial (Fin k) L) :=
      badC.attach.image fun c => (mvWnReduce p (wnLinComb p WU c.1)).coeff ⟨i₀_of c, hi₀_of c⟩
    have h𝒢_red : ∀ g ∈ 𝒢, mvAsReduce p g = g := by
      intro g hg
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hg
      exact mvWnReduce_coord_reduced p _ _
    have h𝒢_nc : ∀ g ∈ 𝒢, ¬ IsMvCollapsedAt v p g r := by
      intro g hg
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hg
      exact hnot_of c
    obtain ⟨a, w, hw_pos, ha_ne, ha_gt, hφ_nc⟩ :=
      exists_monomial_curve_preserving_noncollapse v p hNontriv r 𝒢 h𝒢_red h𝒢_nc
    let φ : MvPolynomial (Fin k) L →+* Polynomial L := monomialCurveHom a w
    let W_uv : Fin m → Wn p n (Polynomial L) := fun i => wnMap p n φ (W i)
    let U_uv : Fin q → Wn p n (Polynomial L) := fun j => wnMap p n φ (U j)
    let WU_uv : Fin (m + q) → Wn p n (Polynomial L) := Fin.append W_uv U_uv
    have hφ_ev0 : ∀ f : MvPolynomial (Fin k) L, (φ f).eval 0 = MvPolynomial.eval 0 f :=
      fun f => monomialCurveHom_eval_zero a hw_pos f
    have hφ_ev0_wn : ∀ Z : Wn p n (MvPolynomial (Fin k) L),
        wnEval p (wnMap p n φ Z) 0 = mvWnEval p Z 0 := fun Z =>
      TruncatedWittVector.ext fun idx => by
        rw [coeff_wnEval, coeff_wnMap, coeff_mvWnEval, hφ_ev0]
    have hφ_const : ∀ y : Wn p n L, wnMap p n φ (mvWnConst p y) = wnConst p y := fun y =>
      TruncatedWittVector.ext fun idx => by
        rw [coeff_wnMap, coeff_mvWnConst, coeff_wnConst]
        exact MvPolynomial.eval₂Hom_C _ _ _
    have hsub_eq : wnCollapsedSubmodule v p WU_uv 0 = mvWnGlobalCollapsedSubmodule p WU := by
      rw [← hR₀ R₀ le_rfl]
      ext c
      change IsWnCollapsedAt v p (wnLinComb p WU_uv c) 0 ↔ c ∈ mvWnCollapsedSubmodule v p WU r
      have hcomb_eq : wnLinComb p WU_uv c = wnMap p n φ (wnLinComb p WU c) := by
        rw [wnLinComb_map]
        refine congrArg (fun f => wnLinComb p f c) (funext fun t => ?_)
        refine Fin.addCases (fun i => by simp [WU_uv, WU, W_uv]) (fun j => by simp [WU_uv, WU, U_uv]) t
      rw [hcomb_eq]
      constructor
      · intro hcol_uv
        by_contra hnot_mv
        have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot_mv⟩
        let c_sub : {c // c ∈ badC} := ⟨c, hc_bad⟩
        let i₀ : ℕ := i₀_of c_sub
        have hi₀ : i₀ < n := hi₀_of c_sub
        let R_mv : Wn p n (MvPolynomial (Fin k) L) := mvWnReduce p (wnLinComb p WU c)
        have hR_not_uv : ¬ IsCollapsedAt v p (φ (R_mv.coeff ⟨i₀, hi₀⟩)) 0 :=
          hφ_nc _ (Finset.mem_image.mpr ⟨c_sub, Finset.mem_attach _ _, rfl⟩)
        obtain ⟨U_red, hU_red0, hU_red_wp⟩ := mvWnReduce_sub_inWnWP p (wnLinComb p WU c)
        have hcol_R_uv : IsWnCollapsedAt v p (wnMap p n φ R_mv) 0 := by
          have hdiff : wnMap p n φ (wnLinComb p WU c) -
              wnConst p (wnEval p (wnMap p n φ (wnLinComb p WU c)) 0) =
              wnMap p n φ R_mv + wnWp p n (wnMap p n φ U_red) := by
            have hm := congrArg (wnMap p n φ) hU_red_wp
            rw [map_sub, map_sub, hφ_const, wnMap_wp] at hm
            rw [hφ_ev0_wn]; rw [← hm]; abel
          have hR_uv_0 : wnEval p (wnMap p n φ R_mv) 0 = 0 := by
            rw [hφ_ev0_wn]; exact mvWnReduce_eval_zero p _
          have hU_uv_0 : wnEval p (wnMap p n φ U_red) 0 = 0 := by
            rw [hφ_ev0_wn]; exact hU_red0
          have hred_eq := wnReduce_eq_of_wnEq_poly_zero p
            (W₁ := wnMap p n φ (wnLinComb p WU c)) (W₂ := wnMap p n φ R_mv)
            (U := wnMap p n φ U_red) hU_uv_0
            (by rw [hdiff, hR_uv_0]; have hc0 : wnConst p (0 : Wn p n L) = 0 := by
                  unfold wnConst; rw [map_zero]
                rw [hc0, sub_zero]; abel)
          unfold IsWnCollapsedAt; rw [← hred_eq]; exact hcol_uv
        have htrunc_le : i₀ + 1 ≤ n := hi₀
        let R_tr : Wn p (i₀ + 1) (Polynomial L) :=
          TruncatedWittVector.truncate htrunc_le (wnMap p n φ R_mv)
        have hcol_tr : IsWnCollapsedAt v p R_tr 0 := by
          intro j
          have htr := wnReduce_truncate p htrunc_le (wnMap p n φ R_mv)
          have hcj := congrArg (fun X => X.coeff j) htr
          rw [TruncatedWittVector.coeff_truncate] at hcj
          rw [← hcj]
          exact hcol_R_uv ⟨j.1, lt_of_lt_of_le j.2 htrunc_le⟩
        have hinit_tail := wn_init_add_VShift p (Nat.le_succ i₀) R_tr
        have hinit_0 : wnEval p (wnInit p (Nat.le_succ i₀) R_tr) 0 = 0 :=
          TruncatedWittVector.ext fun j => by
            rw [coeff_wnEval, TruncatedWittVector.coeff_zero, coeff_wnInit]
            split_ifs with hjlt
            · dsimp only [R_tr]
              rw [TruncatedWittVector.coeff_truncate, coeff_wnMap, hφ_ev0]
              have h := congrArg (fun X => X.coeff (Fin.castLE htrunc_le j)) (mvWnReduce_eval_zero p (wnLinComb p WU c))
              rw [coeff_mvWnEval, TruncatedWittVector.coeff_zero] at h
              exact h
            · simp
        have hinit_ball : ∀ j : Fin (i₀ + 1),
            (wnInit p (Nat.le_succ i₀) R_tr).coeff j ∈ polyBallSubring v 0 := by
          intro j; rw [coeff_wnInit]
          split_ifs with hjlt
          · have hmv_mem : R_mv.coeff ⟨j.1, lt_trans hjlt hi₀⟩ ∈ mvPolyBallSubring v r := by
              intro d
              have hred_j := mvWnReduce_coord_reduced p (wnLinComb p WU c) ⟨j.1, lt_trans hjlt hi₀⟩
              by_cases hd0 : d = 0
              · subst hd0
                have h0 : (R_mv.coeff ⟨j.1, lt_trans hjlt hi₀⟩).coeff 0 = 0 := by
                  have := congrArg (fun X => X.coeff ⟨j.1, lt_trans hjlt hi₀⟩) (mvWnReduce_eval_zero p (wnLinComb p WU c))
                  rw [coeff_mvWnEval, TruncatedWittVector.coeff_zero, mv_eval_zero_eq_coeff_zero'] at this
                  exact this
                rw [h0]; exact hasValGe_zero v _
              · by_cases hprim : ∃ s : Fin k, ¬ (p ∣ d s)
                · have hc_j := hmin_of c_sub j.1 hjlt (lt_trans hjlt hi₀) d hd0 hprim
                  rwa [hred_j] at hc_j
                · push Not at hprim
                  have h0 := mvAsReduce_coeff_all_dvd p (R_mv.coeff ⟨j.1, lt_trans hjlt hi₀⟩) hd0 hprim
                  rw [hred_j] at h0; rw [h0]; exact hasValGe_zero v _
            have htr_c : R_tr.coeff j = φ (R_mv.coeff ⟨j.1, lt_trans hjlt hi₀⟩) := by
              dsimp only [R_tr]
              rw [TruncatedWittVector.coeff_truncate, coeff_wnMap]
              rfl
            rw [htr_c]
            exact monomialCurveHom_mem_polyBallSubring v ha_ne (fun s => (ha_gt s).le) hmv_mem
          · exact (polyBallSubring v 0).zero_mem
        have hinit_col : IsWnCollapsedAt v p (wnInit p (Nat.le_succ i₀) R_tr) 0 :=
          isWnCollapsedAt_of_polyBallSubring v p hinit_0 hinit_ball
        have htail_vshift_eq : wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) R_tr) =
            R_tr + wnZsmul p (i₀ + 1) (-1) (wnInit p (Nat.le_succ i₀) R_tr) := by
          rw [wnZsmul_neg_one p]
          exact eq_add_neg_of_add_eq (by rw [add_comm]; exact hinit_tail)
        have htail_col : IsWnCollapsedAt v p (wnTail p (Nat.le_succ i₀) R_tr) 0 := by
          rw [← isWnCollapsedAt_VShift_iff v p (Nat.le_succ i₀)]
          rw [htail_vshift_eq]
          exact isWnCollapsedAt_add v p hcol_tr (isWnCollapsedAt_zsmul v p (-1) hinit_col)
        have htail_c0 : (wnTail p (Nat.le_succ i₀) R_tr).coeff ⟨0, by omega⟩ =
            φ (R_mv.coeff ⟨i₀, hi₀⟩) := by
          rw [coeff_wnTail]; dsimp only [R_tr]
          rw [TruncatedWittVector.coeff_truncate, coeff_wnMap]
          congr 2; ext; simp
        have hcol_c0 : IsCollapsedAt v p (φ (R_mv.coeff ⟨i₀, hi₀⟩)) 0 := by
          obtain ⟨Ut, _, hUt_wp⟩ := wnReduce_sub_inWnWP p (wnTail p (Nat.le_succ i₀) R_tr)
          have hc0_eq := congrArg (fun X => X.coeff ⟨0, by omega⟩) hUt_wp
          have h1pos : 1 ≤ (i₀ + 1) - i₀ := by omega
          rw [coeff_zero_sub p h1pos, coeff_zero_sub p h1pos, coeff_zero_wp p h1pos] at hc0_eq
          have hconst0 : (wnConst p (wnEval p (wnTail p (Nat.le_succ i₀) R_tr) 0)).coeff ⟨0, by omega⟩ =
              Polynomial.C ((φ (R_mv.coeff ⟨i₀, hi₀⟩)).eval 0) := by
            rw [coeff_wnConst, coeff_wnEval, htail_c0]
          rw [htail_c0, hconst0] at hc0_eq
          -- Note `φ (R_mv.coeff i₀) - red - C _ = wp (Ut.coeff 0)` and `(φ (R_mv.coeff i₀)).eval 0 = 0`!
          have hev_r0 : (φ (R_mv.coeff ⟨i₀, hi₀⟩)).eval 0 = 0 := by
            rw [hφ_ev0]
            have h := congrArg (fun X => X.coeff ⟨i₀, hi₀⟩) (mvWnReduce_eval_zero p (wnLinComb p WU c))
            rw [coeff_mvWnEval, TruncatedWittVector.coeff_zero] at h
            exact h
          rw [hev_r0, map_zero, sub_zero] at hc0_eq
          exact isCollapsedAt_of_asEq_poly v p ⟨Ut.coeff ⟨0, by omega⟩, hc0_eq.symm⟩
            (htail_col ⟨0, by omega⟩)
        exact hR_not_uv hcol_c0
      · intro hc_mv
        rw [hR₀ R₀ le_rfl, mem_mvWnGlobalCollapsedSubmodule] at hc_mv
        obtain ⟨U_glob, hU_glob⟩ := (isMvWnGlobalCollapsed_iff_inWnWP p (wnLinComb p WU c)).mp hc_mv
        have hm := congrArg (wnMap p n φ) hU_glob
        rw [wnMap_wp, map_sub, hφ_const, ← hφ_ev0_wn] at hm
        let U_uv_red := wnMap p n φ U_glob - wnConst p (wnEval p (wnMap p n φ U_glob) 0)
        have hU_uv0 : wnEval p U_uv_red 0 = 0 := by
          dsimp only [U_uv_red]; rw [wnEval_sub, wnEval_const, sub_self]
        have hwp_Uuv : wnWp p n U_uv_red = wnMap p n φ (wnLinComb p WU c) -
            wnConst p (wnEval p (wnMap p n φ (wnLinComb p WU c)) 0) := by
          dsimp only [U_uv_red]; rw [map_sub, hm]
          have h0 : wnWp p n (wnEval p (wnMap p n φ U_glob) 0) = 0 := by
            have hev := congrArg (fun X => wnEval p X 0) hm
            rw [wnEval_wp, wnEval_sub, wnEval_const, sub_self] at hev
            exact hev
          have hc0 : wnWp p n (wnConst p (wnEval p (wnMap p n φ U_glob) 0)) = 0 := by
            unfold wnConst; rw [← wnMap_wp, h0, map_zero]
          rw [hc0, sub_zero]
        have hred0 : wnReduce p (wnMap p n φ (wnLinComb p WU c)) = 0 := by
          obtain ⟨V, hV0, hVwp⟩ := wnReduce_sub_inWnWP p (wnMap p n φ (wnLinComb p WU c))
          exact (wnReduce_unique p (R₁ := wnReduce p _) (R₂ := 0) (U := U_uv_red - V)
            (wnReduce_eval_zero p _)
            (by unfold wnEval; rw [map_zero])
            (wnReduce_coord_reduced p _)
            (fun i => by rw [TruncatedWittVector.coeff_zero, asReduce_zero])
            (by rw [wnEval_sub, hU_uv0, hV0, sub_zero])
            (by rw [sub_zero, map_sub, hwp_Uuv, ← hVwp]; abel)).1
        intro i; rw [hred0, TruncatedWittVector.coeff_zero]; exact isCollapsedAt_zero v p 0
    have hW_sub_eq : wnCollapsedSubmodule v p W_uv 0 = mvWnGlobalCollapsedSubmodule p W := by
      ext c
      let c_pad : Fin (m + q) → ZMod (p ^ n) := Fin.append c 0
      have h1 : wnLinComb p WU_uv c_pad = wnLinComb p W_uv c := by
        unfold wnLinComb; rw [Fin.sum_univ_add]
        have h2 : ∑ j : Fin q, wnZsmul p n (c_pad (Fin.natAdd m j)) (WU_uv (Fin.natAdd m j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [c_pad, wnZsmul_zero]
        rw [h2, add_zero]
        exact Finset.sum_congr rfl fun i _ => by simp [c_pad, WU_uv]
      have h2 : wnLinComb p WU c_pad = wnLinComb p W c := by
        unfold wnLinComb; rw [Fin.sum_univ_add]
        have hz : ∑ j : Fin q, wnZsmul p n (c_pad (Fin.natAdd m j)) (WU (Fin.natAdd m j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [c_pad, wnZsmul_zero]
        rw [hz, add_zero]
        exact Finset.sum_congr rfl fun i _ => by simp [c_pad, WU]
      have hmem := SetLike.ext_iff.mp hsub_eq c_pad
      rw [mem_mvWnGlobalCollapsedSubmodule] at hmem
      have hmem1 : c_pad ∈ wnCollapsedSubmodule v p WU_uv 0 ↔ IsWnCollapsedAt v p (wnLinComb p WU_uv c_pad) 0 := Iff.rfl
      rw [hmem1, h1, h2] at hmem
      rw [mem_mvWnGlobalCollapsedSubmodule]
      exact hmem
    have hW_uv_ev0 : ∀ i : Fin m, wnEval p (W_uv i) 0 = mvWnEval p (W i) 0 :=
      fun i => hφ_ev0_wn (W i)
    have hU_uv_ev0 : ∀ j : Fin q, wnEval p (U_uv j) 0 = mvWnEval p (U j) 0 :=
      fun j => hφ_ev0_wn (U j)
    have hpos_uv : ∃ t : L, HasValGt v (t - 0) 0 ∧ ∀ i : Fin m, WnEq p n (wnEval p (W_uv i) t) (ξ i) := by
      rw [exact_coupled_Wn_image v p hHensel hNontriv hn W_uv 0 0 ξ]
      have hsh0 : (fun i => wnShift p (W_uv i) 0) = W_uv := funext fun i => wnShift_zero p _
      rw [hsh0, hW_sub_eq]
      have haff := (exact_multivar_Wn_global_image v p hHensel hNontriv hn W ξ).mp ⟨x_pos, hpos_sol⟩
      intro c hc
      have hev : (fun i => wnEval p (W_uv i) 0) = (fun i => mvWnEval p (W i) 0) := funext hW_uv_ev0
      rw [hev]; exact haff c hc
    have hneg_uv : ∀ j : Fin q, ∃ t : L, HasValGt v (t - 0) 0 ∧
        (∀ i : Fin m, WnEq p n (wnEval p (W_uv i) t) (ξ i)) ∧
        ¬ WnEq p n (wnEval p (U_uv j) t) (η j) := by
      intro j
      obtain ⟨xj, hxj_pos, hxj_neg⟩ := hneg_each j
      let targ : Fin (m + q) → Wn p n L := Fin.append ξ (fun j' => mvWnEval p (U j') xj)
      have hglob_targ : ∀ c ∈ mvWnGlobalCollapsedSubmodule p WU,
          WnEq p n (wnLinComb p (fun idx => mvWnEval p (WU idx) 0) c) (wnLinComb p targ c) := by
        apply (exact_multivar_Wn_global_image v p hHensel hNontriv hn WU targ).mp
        refine ⟨xj, fun idx => ?_⟩
        refine Fin.addCases (fun i => ?_) (fun j' => ?_) idx
        · simpa [WU, targ] using hxj_pos i
        · simpa [WU, targ] using wnEq_refl p _
      have hsh0 : (fun idx => wnShift p (WU_uv idx) 0) = WU_uv := funext fun idx => wnShift_zero p _
      have hev0_all : (fun idx => wnEval p (WU_uv idx) 0) = (fun idx => mvWnEval p (WU idx) 0) := by
        funext idx
        refine Fin.addCases (fun i => by simp [WU_uv, WU, hW_uv_ev0])
          (fun j' => by simp [WU_uv, WU, hU_uv_ev0]) idx
      have hsol_uv := (exact_coupled_Wn_image v p hHensel hNontriv hn WU_uv 0 0 targ).mpr
      rw [hsh0, hsub_eq, hev0_all] at hsol_uv
      obtain ⟨t, ht, htsol⟩ := hsol_uv hglob_targ
      refine ⟨t, ht, fun i => ?_, fun hbad => hxj_neg ?_⟩
      · simpa [WU_uv, targ] using htsol (Fin.castAdd q i)
      · have hj_eq : WnEq p n (wnEval p (U_uv j) t) (mvWnEval p (U j) xj) := by
          simpa [WU_uv, targ] using htsol (Fin.natAdd m j)
        exact wnEq_trans p (wnEq_symm p hj_eq) hbad
    obtain ⟨t, _, hpos_t, hneg_t⟩ :=
      (exact_coupled_Wn_mixed_boolean_iff v p hHensel hNontriv hInf hn W_uv ξ U_uv η 0 0).mpr
        ⟨hpos_uv, hneg_uv⟩
    let x : Fin k → L := fun s => a s * t ^ w s
    have hev_push : ∀ Z : Wn p n (MvPolynomial (Fin k) L),
        mvWnEval p Z x = wnEval p (wnMap p n φ Z) t := fun Z =>
      TruncatedWittVector.ext fun idx => by
        rw [coeff_mvWnEval, coeff_wnEval, coeff_wnMap]
        exact (monomialCurveHom_eval a w (Z.coeff idx) t).symm
    refine ⟨x, fun i => ?_, fun j => ?_⟩
    · rw [hev_push]; exact hpos_t i
    · rw [hev_push]; exact hneg_t j

/-! ### 1.2 Translation Invariance of `mvPolyBallSubring` & Open Poly-Annulus / Punctured Polydisk Collapse -/

/-- Shifted Gauss bound on `MvPolynomial (Fin k) L` at radius vector `r`:
every coefficient `f.coeff d` has valuation `≥ M - mvDotR d r`. -/
def HasMvGaussGe {k : ℕ} (r : Fin k → ℝ) (f : MvPolynomial (Fin k) L) (M : ℝ) : Prop :=
  ∀ d : Fin k →₀ ℕ, HasValGe v (f.coeff d) (M - mvDotR d r)

omit [Fact p.Prime] [CharP L p] in
lemma hasMvGaussGe_zero {k : ℕ} (r : Fin k → ℝ) (M : ℝ) :
    HasMvGaussGe v r (0 : MvPolynomial (Fin k) L) M :=
  fun _ => by simp [hasValGe_zero]

omit [Fact p.Prime] [CharP L p] in
lemma hasMvGaussGe_one {k : ℕ} (r : Fin k → ℝ) :
    HasMvGaussGe v r (1 : MvPolynomial (Fin k) L) 0 := by
  classical
  intro d; rw [MvPolynomial.coeff_one]
  split_ifs with hd
  · subst hd; rw [mvDotR_zero, sub_zero]; exact Or.inr (le_of_eq (addVal_one v).symm)
  · exact hasValGe_zero v _

omit [Fact p.Prime] [CharP L p] in
lemma hasMvGaussGe_add {k : ℕ} {r : Fin k → ℝ} {f g : MvPolynomial (Fin k) L} {M : ℝ}
    (hf : HasMvGaussGe v r f M) (hg : HasMvGaussGe v r g M) :
    HasMvGaussGe v r (f + g) M := by
  intro d
  have hc : (f + g).coeff d = f.coeff d + g.coeff d := by simp
  rw [hc]; exact CoupledAS.hasValGe_add v (hf d) (hg d)

omit [Fact p.Prime] [CharP L p] in
lemma hasMvGaussGe_sum {k : ℕ} {ι : Type*} (s : Finset ι) {r : Fin k → ℝ}
    (f : ι → MvPolynomial (Fin k) L) {M : ℝ} (hf : ∀ i ∈ s, HasMvGaussGe v r (f i) M) :
    HasMvGaussGe v r (∑ i ∈ s, f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasMvGaussGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasMvGaussGe_add v (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Fact p.Prime] [CharP L p] in
lemma hasMvGaussGe_mul {k : ℕ} {r : Fin k → ℝ} {f g : MvPolynomial (Fin k) L} {M₁ M₂ : ℝ}
    (hf : HasMvGaussGe v r f M₁) (hg : HasMvGaussGe v r g M₂) :
    HasMvGaussGe v r (f * g) (M₁ + M₂) := by
  classical
  intro d; rw [MvPolynomial.coeff_mul]
  apply hasValGe_sum; intro x hx
  have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hm := CoupledAS.hasValGe_mul v (hf x.1) (hg x.2)
  apply CoupledAS.hasValGe_mono v _ hm
  rw [← hsum, mvDotR_add]; linarith

omit [Fact p.Prime] [CharP L p] in
lemma hasMvGaussGe_pow {k : ℕ} {r : Fin k → ℝ} {f : MvPolynomial (Fin k) L} {M : ℝ}
    (hf : HasMvGaussGe v r f M) (n : ℕ) :
    HasMvGaussGe v r (f ^ n) ((n : ℝ) * M) := by
  induction n with
  | zero => simpa using hasMvGaussGe_one v r
  | succ n ih =>
    rw [pow_succ]
    have hm := hasMvGaussGe_mul v ih hf
    intro d
    apply CoupledAS.hasValGe_mono v _ (hm d)
    push_cast; linarith

omit [Fact p.Prime] [CharP L p] in
lemma hasMvGaussGe_C {k : ℕ} {r : Fin k → ℝ} {a : L} {M : ℝ} (ha : HasValGe v a M) :
    HasMvGaussGe v r (MvPolynomial.C a : MvPolynomial (Fin k) L) M := by
  classical
  intro d; rw [MvPolynomial.coeff_C]
  split_ifs with hd
  · subst hd; rw [mvDotR_zero, sub_zero]; exact ha
  · exact hasValGe_zero v _

omit [Fact p.Prime] [CharP L p] in
/-- Shifting a multivariable polynomial by `x₀` with `∀ j, v(x₀ j) ≥ r j` preserves
`mvPolyBallSubring v r`! -/
lemma mvShiftPoly_mem_mvPolyBallSubring {k : ℕ} {r : Fin k → ℝ} {x₀ : Fin k → L}
    (hx₀ : ∀ j : Fin k, HasValGe v (x₀ j) (r j))
    {f : MvPolynomial (Fin k) L} (hf : f ∈ mvPolyBallSubring v r) :
    mvShiftPoly f x₀ ∈ mvPolyBallSubring v r := by
  classical
  have hlin : ∀ j : Fin k,
      HasMvGaussGe v r (MvPolynomial.C (x₀ j) + MvPolynomial.X j : MvPolynomial (Fin k) L) (r j) := by
    intro j
    apply hasMvGaussGe_add v (hasMvGaussGe_C v (hx₀ j))
    intro d
    rw [MvPolynomial.coeff_X]
    split_ifs with hd
    · subst hd
      have hdot : mvDotR (Finsupp.single j 1) r = r j := by
        unfold mvDotR
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hdot, sub_self]; exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact hasValGe_zero v _
  have hzero : HasMvGaussGe v r (mvShiftPoly f x₀) 0 := by
    conv_lhs => rw [f.as_sum]
    unfold mvShiftPoly
    rw [map_sum]
    apply hasMvGaussGe_sum v; intro d _
    unfold mvShiftPolyHom
    rw [MvPolynomial.eval₂Hom_monomial]
    have hprod_ge : ∀ s : Finset (Fin k),
        HasMvGaussGe v r (∏ j ∈ s, (MvPolynomial.C (x₀ j) + MvPolynomial.X j) ^ d j)
          (∑ j ∈ s, (d j : ℝ) * r j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hasMvGaussGe_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact hasMvGaussGe_mul v (hasMvGaussGe_pow v (hlin a) (d a)) ih
    have hprod_eq : d.prod (fun j e => (MvPolynomial.C (x₀ j) + MvPolynomial.X j) ^ e) =
        ∏ j : Fin k, (MvPolynomial.C (x₀ j) + MvPolynomial.X j) ^ d j := by
      unfold Finsupp.prod
      exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
        dsimp only; rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    rw [hprod_eq]
    have hm := hasMvGaussGe_mul v (hasMvGaussGe_C v (hf d)) (hprod_ge Finset.univ)
    intro e
    apply CoupledAS.hasValGe_mono v _ (hm e)
    unfold mvDotR; linarith
  intro d
  simpa using hzero d

omit [Fact p.Prime] [CharP L p] in
lemma mvShiftPoly_comp {k : ℕ} (f : MvPolynomial (Fin k) L) (x₀ x₁ : Fin k → L) :
    mvShiftPoly (mvShiftPoly f x₀) x₁ = mvShiftPoly f (fun j => x₀ j + x₁ j) := by
  unfold mvShiftPoly mvShiftPolyHom
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => rw [map_add, map_add, map_add, hg, hh]
  | mul_X g i hg =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', map_add, MvPolynomial.eval₂Hom_C, hg]
    ring

/-- Translation invariance of `IsMvWnCollapsedAt`: whenever `∀ j, v(x₀ j) ≥ r j`,
`mvWnShift p W x₀` is `W_n`-collapsed at `r` iff `W` is `W_n`-collapsed at `r`! -/
theorem isMvWnCollapsedAt_shift_iff [PerfectRing L p] {n k : ℕ} {r : Fin k → ℝ} {x₀ : Fin k → L}
    (hx₀ : ∀ j : Fin k, HasValGe v (x₀ j) (r j))
    (W : Wn p n (MvPolynomial (Fin k) L)) :
    IsMvWnCollapsedAt v p (mvWnShift p W x₀) r ↔ IsMvWnCollapsedAt v p W r := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  have hfwd : ∀ (y₀ : Fin k → L), (∀ j, HasValGe v (y₀ j) (r j)) →
      ∀ (Z : Wn p n (MvPolynomial (Fin k) L)),
      IsMvWnCollapsedAt v p Z r → IsMvWnCollapsedAt v p (mvWnShift p Z y₀) r := by
    intro y₀ hy₀ Z hZ
    obtain ⟨U, _, hU⟩ := mvWnReduce_sub_inWnWP p Z
    have hsh_const : ∀ c : Wn p n L, mvWnShift p (mvWnConst p c) y₀ = mvWnConst p c := fun c =>
      TruncatedWittVector.ext fun i => by
        rw [coeff_mvWnShift, coeff_mvWnConst]
        exact MvPolynomial.eval₂Hom_C _ _ _
    have hsh_wp : mvWnShift p (wnWp p n U) y₀ = wnWp p n (mvWnShift p U y₀) :=
      wnMap_wp p n (mvShiftPolyHom y₀) U
    have hmap : mvWnShift p Z y₀ - mvWnConst p (mvWnEval p Z 0) -
        mvWnShift p (mvWnReduce p Z) y₀ = wnWp p n (mvWnShift p U y₀) := by
      have hm := congrArg (fun X => mvWnShift p X y₀) hU
      have hm1 : mvWnShift p (Z - mvWnConst p (mvWnEval p Z 0) - mvWnReduce p Z) y₀ =
          mvWnShift p Z y₀ - mvWnShift p (mvWnConst p (mvWnEval p Z 0)) y₀ -
            mvWnShift p (mvWnReduce p Z) y₀ := by
        unfold mvWnShift; rw [map_sub, map_sub]
      rw [hm1, hsh_const, hsh_wp] at hm
      exact hm
    -- Set `S := mvWnShift (mvWnReduce Z) y₀` and `S₀ := S - C(S(0))`.
    let S : Wn p n (MvPolynomial (Fin k) L) := mvWnShift p (mvWnReduce p Z) y₀
    have hS_ball : ∀ i : Fin n, S.coeff i ∈ mvPolyBallSubring v r := fun i => by
      dsimp only [S]; rw [coeff_mvWnShift]
      exact mvShiftPoly_mem_mvPolyBallSubring v hy₀
        ((mvWnReduce_mem_mvPolyBallSubring_iff v p Z r).mp hZ i)
    -- Every coordinate of `mvWnConst p (mvWnEval p S 0)` ALSO lies in `mvPolyBallSubring v r`!
    have hS0_const_ball : ∀ i : Fin n, (mvWnConst p (mvWnEval p S 0)).coeff i ∈ mvPolyBallSubring v r := by
      intro i
      rw [coeff_mvWnConst, coeff_mvWnEval, mv_eval_zero_eq_coeff_zero']
      have h0 : HasValGe v ((S.coeff i).coeff 0) 0 := by
        simpa [mvDotR_zero] using hS_ball i 0
      intro d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd
      · subst hd; rw [mvDotR_zero, neg_zero]; exact h0
      · exact hasValGe_zero v _
    -- Lift `S` and `mvWnConst (mvWnEval S 0)` into `W_n(mvPolyBallSubring v r)` so `S - C(S(0))` lies in it!
    let B := mvPolyBallSubring v r
    let SB : Wn p n B := TruncatedWittVector.mk p fun i => ⟨S.coeff i, hS_ball i⟩
    let CB : Wn p n B := TruncatedWittVector.mk p fun i =>
      ⟨(mvWnConst p (mvWnEval p S 0)).coeff i, hS0_const_ball i⟩
    have hSB : wnMap p n B.subtype SB = S := TruncatedWittVector.ext fun i => by simp [SB]
    have hCB : wnMap p n B.subtype CB = mvWnConst p (mvWnEval p S 0) :=
      TruncatedWittVector.ext fun i => by simp [CB]
    let S₀ : Wn p n (MvPolynomial (Fin k) L) := S - mvWnConst p (mvWnEval p S 0)
    have hS₀_ball : ∀ i : Fin n, S₀.coeff i ∈ mvPolyBallSubring v r := fun i => by
      have heq : S₀ = wnMap p n B.subtype (SB - CB) := by rw [map_sub, hSB, hCB]
      rw [heq, coeff_wnMap]; exact ((SB - CB).coeff i).2
    have hS₀_0 : mvWnEval p S₀ 0 = 0 := by
      dsimp only [S₀]; rw [mvWnEval_sub, mvWnEval_const, sub_self]
    have hS₀_col : IsMvWnCollapsedAt v p S₀ r :=
      isMvWnCollapsedAt_of_mvPolyBallSubring v p hS₀_0 hS₀_ball
    let U' : Wn p n (MvPolynomial (Fin k) L) :=
      mvWnShift p U y₀ - mvWnConst p (mvWnEval p (mvWnShift p U y₀) 0)
    have hU'_0 : mvWnEval p U' 0 = 0 := by
      dsimp only [U']; rw [mvWnEval_sub, mvWnEval_const, sub_self]
    have hwp_U0 : wnWp p n (mvWnEval p (mvWnShift p U y₀) 0) =
        mvWnEval p (mvWnShift p Z y₀) 0 - mvWnEval p Z 0 - mvWnEval p S 0 := by
      have hev := congrArg (fun X => mvWnEval p X 0) hmap
      rw [mvWnEval_wp, mvWnEval_sub, mvWnEval_sub, mvWnEval_const] at hev
      exact hev.symm
    have hwp_U' : (mvWnShift p Z y₀ - mvWnConst p (mvWnEval p (mvWnShift p Z y₀) 0)) -
        (S₀ - mvWnConst p (mvWnEval p S₀ 0)) = wnWp p n U' := by
      dsimp only [U', S₀]
      rw [map_sub]
      have hcwp : wnWp p n (mvWnConst (k := k) p (mvWnEval p (mvWnShift p U y₀) 0)) =
          mvWnConst (k := k) p (wnWp p n (mvWnEval p (mvWnShift p U y₀) 0)) := by
        unfold mvWnConst; exact (wnMap_wp p n _ _).symm
      have hc0 : mvWnConst (k := k) p (mvWnEval p (S - mvWnConst p (mvWnEval p S 0)) 0) = 0 := by
        rw [mvWnEval_sub, mvWnEval_const, sub_self]; unfold mvWnConst; rw [map_zero]
      rw [hc0, sub_zero, hcwp, hwp_U0, ← hmap]
      have hcm1 : mvWnConst (k := k) p (mvWnEval p (mvWnShift p Z y₀) 0 - mvWnEval p Z 0 - mvWnEval p S 0) =
          mvWnConst (k := k) p (mvWnEval p (mvWnShift p Z y₀) 0) -
          mvWnConst (k := k) p (mvWnEval p Z 0) - mvWnConst (k := k) p (mvWnEval p S 0) := by
        unfold mvWnConst; rw [map_sub, map_sub]
      rw [hcm1]; abel
    have hred_eq := mvWnReduce_eq_of_wnEq_poly_zero p hU'_0 hwp_U'
    unfold IsMvWnCollapsedAt; rw [hred_eq]; exact hS₀_col
  constructor
  · intro hsh
    have hneg : ∀ j : Fin k, HasValGe v (-x₀ j) (r j) :=
      fun j => CoupledAS.hasValGe_neg v (hx₀ j)
    have hback := hfwd (-x₀) hneg (mvWnShift p W x₀) hsh
    have heq : mvWnShift p (mvWnShift p W x₀) (-x₀) = W :=
      TruncatedWittVector.ext fun i => by
        rw [coeff_mvWnShift, coeff_mvWnShift, mvShiftPoly_comp]
        have hz : (fun j : Fin k => x₀ j + (-x₀) j) = 0 := funext fun j => add_neg_cancel (x₀ j)
        rw [hz, mvShiftPoly_zero_vec]
    rwa [heq] at hback
  · exact hfwd x₀ hx₀ W

/-- Translation invariance of `mvWnCollapsedSubmodule` on `B̄(0, r)`. -/
theorem mvWnCollapsedSubmodule_shift_eq [PerfectRing L p] {n k m : ℕ} {r : Fin k → ℝ}
    {x₀ : Fin k → L} (hx₀ : ∀ j : Fin k, HasValGe v (x₀ j) (r j))
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L)) :
    mvWnCollapsedSubmodule v p (fun i => mvWnShift p (W i) x₀) r =
      mvWnCollapsedSubmodule v p W r := by
  ext c
  change IsMvWnCollapsedAt v p (wnLinComb p (fun i => mvWnShift p (W i) x₀) c) r ↔
    IsMvWnCollapsedAt v p (wnLinComb p W c) r
  have hsh : wnLinComb p (fun i => mvWnShift p (W i) x₀) c =
      mvWnShift p (wnLinComb p W c) x₀ := by
    unfold mvWnShift; rw [wnLinComb_map]
  rw [hsh]
  exact isMvWnCollapsedAt_shift_iff v p hx₀ (wnLinComb p W c)

/-- **THEOREM 1C (Open Poly-Annulus Collapse — All $n \ge 1, k, m \ge 0$):**
For EVERY polynomial Witt system `W : Fin m → W_n(L[X_1, ..., X_k])` and EVERY open poly-annulus
`A(r₁, r₂) = { x ∈ L^k | ∀ j, r₁ j < v(x j) < r₂ j }` (with `∀ j, r₁ j < r₂ j`),
the joint `W_n`-image on `A(r₁, r₂)` is **IDENTICAL** to the joint `W_n`-image on the full open
polydisk `B°(0, r₁)` — STILL a single exact `ℤ/p^nℤ`-submodule coset! -/
theorem exact_multivar_Wn_poly_annulus_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n k m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L))
    (r₁ r₂ : Fin k → ℝ) (hr : ∀ j : Fin k, r₁ j < r₂ j)
    (ξ : Fin m → Wn p n L) :
    (∃ x : Fin k → L, (∀ j : Fin k, HasValGt v (x j) (r₁ j) ∧ x j ≠ 0 ∧ addVal v (x j) < r₂ j) ∧
      ∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ↔
    (∀ c ∈ mvWnCollapsedSubmodule v p W r₁,
      WnEq p n (wnLinComb p (fun i => mvWnEval p (W i) 0) c) (wnLinComb p ξ c)) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have hshift0 : (fun i => mvWnShift p (W i) 0) = W := funext fun i => mvWnShift_zero_vec p (W i)
  constructor
  · rintro ⟨x, hx, hsol⟩
    have hpoly := (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn W 0 r₁ ξ).mp
      ⟨x, fun j => by simpa using (hx j).1, hsol⟩
    rwa [hshift0] at hpoly
  · intro haff
    let badC : Finset (Fin m → ZMod (p ^ n)) :=
      Finset.univ.filter fun c => c ∉ mvWnCollapsedSubmodule v p W r₁
    have hbad_eps : ∀ c ∈ badC,
        ∃ ε : ℝ, 0 < ε ∧ ∀ r'' : Fin k → ℝ, (∀ j, r'' j < r₁ j + ε) →
          ¬ IsMvWnCollapsedAt v p (wnLinComb p W c) r'' := by
      intro c hc
      have hnc : ¬ IsMvWnCollapsedAt v p (wnLinComb p W c) r₁ := (Finset.mem_filter.mp hc).2
      unfold IsMvWnCollapsedAt IsMvCollapsedAt at hnc
      push Not at hnc
      obtain ⟨i, d, hd0, hprim, hnotge⟩ := hnc
      set a := (mvAsReduce p ((mvWnReduce p (wnLinComb p W c)).coeff i)).coeff d
      have ha_ne : a ≠ 0 := fun h0 => hnotge (Or.inl h0)
      have ha_lt : addVal v a < -mvDotR d r₁ := by
        by_contra hge; push Not at hge; exact hnotge (Or.inr hge)
      have hgap : 0 < -mvDotR d r₁ - addVal v a := by linarith
      obtain ⟨j₀, hj₀⟩ := exists_pos_coord_of_ne_zero hd0
      have hsum_pos : (0 : ℝ) < ∑ j : Fin k, (d j : ℝ) := by
        have hle : (d j₀ : ℝ) ≤ ∑ j : Fin k, (d j : ℝ) :=
          Finset.single_le_sum (fun j _ => Nat.cast_nonneg (d j)) (Finset.mem_univ j₀)
        have hj1 : (1 : ℝ) ≤ (d j₀ : ℝ) := by exact_mod_cast hj₀
        linarith
      refine ⟨(-mvDotR d r₁ - addVal v a) / (∑ j : Fin k, (d j : ℝ)), div_pos hgap hsum_pos, ?_⟩
      intro r'' hr'' hcol
      rcases hcol i d hd0 hprim with h0 | hge
      · exact ha_ne h0
      · have hdot_strict : mvDotR d r'' < mvDotR d r₁ +
            (∑ j : Fin k, (d j : ℝ)) * ((-mvDotR d r₁ - addVal v a) / (∑ j : Fin k, (d j : ℝ))) := by
          unfold mvDotR
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_lt_sum
          · intro j _
            have hdj : (0 : ℝ) ≤ (d j : ℝ) := Nat.cast_nonneg _
            have hj_le := (hr'' j).le
            calc (d j : ℝ) * r'' j
                ≤ (d j : ℝ) * (r₁ j + (-mvDotR d r₁ - addVal v a) / ∑ s : Fin k, (d s : ℝ)) :=
                  mul_le_mul_of_nonneg_left hj_le hdj
              _ = (d j : ℝ) * r₁ j + (d j : ℝ) * ((-mvDotR d r₁ - addVal v a) / ∑ s : Fin k, (d s : ℝ)) :=
                  mul_add _ _ _
          · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
            have hdj : (0 : ℝ) < (d j₀ : ℝ) := by exact_mod_cast (by omega : 0 < d j₀)
            calc (d j₀ : ℝ) * r'' j₀
                < (d j₀ : ℝ) * (r₁ j₀ + (-mvDotR d r₁ - addVal v a) / ∑ s : Fin k, (d s : ℝ)) :=
                  mul_lt_mul_of_pos_left (hr'' j₀) hdj
              _ = (d j₀ : ℝ) * r₁ j₀ + (d j₀ : ℝ) * ((-mvDotR d r₁ - addVal v a) / ∑ s : Fin k, (d s : ℝ)) :=
                  mul_add _ _ _
        rw [mul_div_cancel₀ _ hsum_pos.ne'] at hdot_strict
        linarith
    choose ε_of hε_pos hε_nc using fun c : {c // c ∈ badC} => hbad_eps c.1 c.2
    let epsSet : Finset ℝ :=
      insert 1 ((badC.attach.image ε_of) ∪ (Finset.univ.image fun j : Fin k => r₂ j - r₁ j))
    have heps_ne : epsSet.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let ε : ℝ := epsSet.min' heps_ne
    have hε_gt0 : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact one_pos
      · rcases Finset.mem_union.mp hy' with hy1 | hy2
        · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy1; exact hε_pos c
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy2; linarith [hr j]
    have hx₀_ex : ∀ j : Fin k, ∃ a : L, a ≠ 0 ∧ r₁ j < addVal v a ∧ addVal v a < r₁ j + ε :=
      fun j => exists_addVal_between v p hNontriv (by linarith : r₁ j < r₁ j + ε)
    choose x₀ hx₀_ne hx₀_gt hx₀_lt using hx₀_ex
    let r'' : Fin k → ℝ := fun j => addVal v (x₀ j)
    have hsub_r'' : mvWnCollapsedSubmodule v p W r'' = mvWnCollapsedSubmodule v p W r₁ := by
      ext c
      constructor
      · intro hc
        by_contra hnot
        have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot⟩
        have hε_le : ε ≤ ε_of ⟨c, hc_bad⟩ :=
          Finset.min'_le epsSet _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨c, hc_bad⟩, Finset.mem_attach _ _, rfl⟩)))
        exact hε_nc ⟨c, hc_bad⟩ r'' (fun j => lt_of_lt_of_le (hx₀_lt j) (by linarith)) hc
      · intro hc i d hd0 hprim
        have h1 := hc i d hd0 hprim
        apply CoupledAS.hasValGe_mono v _ h1
        have hdot_le : mvDotR d r₁ ≤ mvDotR d r'' := by
          unfold mvDotR; apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (hx₀_gt j).le (Nat.cast_nonneg _)
        linarith
    have hx₀_ge : ∀ j : Fin k, HasValGe v (x₀ j) (r'' j) := fun j => Or.inr le_rfl
    have hsub_sh : mvWnCollapsedSubmodule v p (fun i => mvWnShift p (W i) x₀) r'' =
        mvWnCollapsedSubmodule v p W r₁ := by
      rw [mvWnCollapsedSubmodule_shift_eq v p hx₀_ge W, hsub_r'']
    have haff_x₀ : ∀ c ∈ mvWnCollapsedSubmodule v p (fun i => mvWnShift p (W i) x₀) r'',
        WnEq p n (wnLinComb p (fun i => mvWnEval p (W i) x₀) c) (wnLinComb p ξ c) := by
      intro c hc
      rw [hsub_sh] at hc
      have hrel := isMvWnCollapsedAt_eval_wnEq v p hHensel hc (z := x₀)
        (fun j => Or.inr (hx₀_gt j))
      have hev_x₀ : mvWnEval p (wnLinComb p W c) x₀ = wnLinComb p (fun i => mvWnEval p (W i) x₀) c := by
        unfold mvWnEval; rw [wnLinComb_map]
      have hev_0 : mvWnEval p (wnLinComb p W c) 0 = wnLinComb p (fun i => mvWnEval p (W i) 0) c := by
        unfold mvWnEval; rw [wnLinComb_map]
      rw [hev_x₀, hev_0] at hrel
      exact wnEq_trans p hrel (haff c hc)
    obtain ⟨x, hx_ball, hx_sol⟩ :=
      (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn W x₀ r'' ξ).mpr haff_x₀
    refine ⟨x, fun j => ?_, hx_sol⟩
    have hε_le_r2 : ε ≤ r₂ j - r₁ j :=
      Finset.min'_le epsSet _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
    have hrew : x j = x₀ j + (x j - x₀ j) := by ring
    obtain ⟨hne, hval_eq⟩ := addVal_add_eq_of_hasValGt v (hx₀_ne j) (hx_ball j)
    rw [← hrew] at hne hval_eq
    refine ⟨Or.inr (by rw [hval_eq]; exact hx₀_gt j), hne, ?_⟩
    rw [hval_eq]; linarith [hx₀_lt j]

/-- **Corollary 1C-1 (Punctured Open Polydisk / $(\mathfrak{m}_L \setminus \{0\})^k$ Collapse):**
Removing the coordinate hyperplanes `⋃ {x_j = 0}` from ANY open polydisk `B°(0, r)`
(in particular `r = 0`, giving `(𝔪_L \ {0})^k`!) leaves the joint polynomial `W_n`-image
**100% unchanged** — still a single exact `ℤ/p^nℤ`-submodule coset! -/
theorem exact_multivar_Wn_punctured_polydisk_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n k m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L))
    (r : Fin k → ℝ) (ξ : Fin m → Wn p n L) :
    (∃ x : Fin k → L, (∀ j : Fin k, x j ≠ 0 ∧ HasValGt v (x j) (r j)) ∧
      ∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ↔
    (∀ c ∈ mvWnCollapsedSubmodule v p W r,
      WnEq p n (wnLinComb p (fun i => mvWnEval p (W i) 0) c) (wnLinComb p ξ c)) := by
  have hshift0 : (fun i => mvWnShift p (W i) 0) = W := funext fun i => mvWnShift_zero_vec p (W i)
  constructor
  · rintro ⟨x, hx, hsol⟩
    have hpoly := (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn W 0 r ξ).mp
      ⟨x, fun j => by simpa using (hx j).2, hsol⟩
    rwa [hshift0] at hpoly
  · intro haff
    obtain ⟨x, hx, hsol⟩ :=
      (exact_multivar_Wn_poly_annulus_image v p hHensel hNontriv hn W r (fun j => r j + 1)
        (fun j => by linarith) ξ).mpr haff
    exact ⟨x, fun j => ⟨(hx j).2.1, (hx j).1⟩, hsol⟩

/-- **Corollary 1C-2 (Global Coordinate Torus `(Lˣ)^k` Collapse for Polynomials):**
For polynomials `W : Fin m → W_n(L[X_1, ..., X_k])`, restricting from `L^k` to `(Lˣ)^k`
leaves the joint `W_n`-image identical to `mvWnGlobalCollapsedSubmodule p W`! -/
theorem exact_multivar_Wn_torus_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n k m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L)) (ξ : Fin m → Wn p n L) :
    (∃ x : Fin k → L, (∀ j : Fin k, x j ≠ 0) ∧
      ∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ↔
    (∀ c ∈ mvWnGlobalCollapsedSubmodule p W,
      WnEq p n (wnLinComb p (fun i => mvWnEval p (W i) 0) c) (wnLinComb p ξ c)) := by
  constructor
  · rintro ⟨x, _, hsol⟩
    exact (exact_multivar_Wn_global_image v p hHensel hNontriv hn W ξ).mp ⟨x, hsol⟩
  · intro haff
    obtain ⟨R₀, hR₀⟩ := exists_radius_mvWnCollapsedSubmodule_eq_global v p W
    have hpun := (exact_multivar_Wn_punctured_polydisk_image v p hHensel hNontriv hn W (fun _ => R₀) ξ).mpr
    rw [hR₀ R₀ le_rfl] at hpun
    obtain ⟨x, hx, hsol⟩ := hpun haff
    exact ⟨x, fun j => (hx j).1, hsol⟩

/-- **Corollary 1C-3 (Removing ANY Finite Set `S` from an Open Polydisk Preserves the Polynomial `W_n`-Image):**
For any finite set `S : Finset (Fin k → L)` and `k ≥ 1`, removing `S` from `B°(x₀, r)` leaves the
joint polynomial `W_n`-image completely unchanged! -/
theorem exact_multivar_Wn_polydisk_diff_finset_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L))
    (x₀ : Fin k → L) (r : Fin k → ℝ) (S : Finset (Fin k → L))
    (ξ : Fin m → Wn p n L) :
    (∃ x : Fin k → L, x ∉ S ∧ (∀ j : Fin k, HasValGt v (x j - x₀ j) (r j)) ∧
      ∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ↔
    (∀ c ∈ mvWnCollapsedSubmodule v p (fun i => mvWnShift p (W i) x₀) r,
      WnEq p n (wnLinComb p (fun i => mvWnEval p (W i) x₀) c) (wnLinComb p ξ c)) := by
  classical
  constructor
  · rintro ⟨x, _, hx, hsol⟩
    exact (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn W x₀ r ξ).mp ⟨x, hx, hsol⟩
  · intro haff
    obtain ⟨x_s, hx_s, hsol_s⟩ :=
      (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn W x₀ r ξ).mpr haff
    let j₀ : Fin k := ⟨0, hk⟩
    -- Every `mvWnShift p (W i) x_s` becomes `W_n`-collapsed at some finite positive radius `R_i`!
    have hex_R_wn : ∀ i : Fin m,
        ∃ R : ℝ, 0 < R ∧ IsMvWnCollapsedAt v p (mvWnShift p (W i) x_s) (fun _ => R) := by
      intro i
      let W_red := mvWnReduce p (mvWnShift p (W i) x_s)
      let allVals : Finset ℝ :=
        insert 0 (Finset.univ.biUnion fun t : Fin n =>
          (W_red.coeff t).support.image fun d => |addVal v ((W_red.coeff t).coeff d)|)
      have hne : allVals.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
      let R : ℝ := allVals.max' hne + 1
      have hR_pos : 0 < R := by
        have : 0 ≤ allVals.max' hne := Finset.le_max' allVals 0 (Finset.mem_insert_self 0 _)
        linarith
      refine ⟨R, hR_pos, fun t d hd0 _ => ?_⟩
      rw [mvWnReduce_coord_reduced p (mvWnShift p (W i) x_s) t]
      by_cases hmem : d ∈ (W_red.coeff t).support
      · right
        have hle_max : |addVal v ((W_red.coeff t).coeff d)| ≤ allVals.max' hne :=
          Finset.le_max' allVals _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨t, Finset.mem_univ t, Finset.mem_image.mpr ⟨d, hmem, rfl⟩⟩))
        have hsum_ge1 : (1 : ℝ) ≤ ∑ j : Fin k, (d j : ℝ) := by
          obtain ⟨j₁, hj₁⟩ := exists_pos_coord_of_ne_zero hd0
          have hle : (d j₁ : ℝ) ≤ ∑ j : Fin k, (d j : ℝ) :=
            Finset.single_le_sum (fun j _ => Nat.cast_nonneg (d j)) (Finset.mem_univ j₁)
          have hj1 : (1 : ℝ) ≤ (d j₁ : ℝ) := by exact_mod_cast hj₁
          linarith
        have hdot : mvDotR d (fun _ => R) = (∑ j : Fin k, (d j : ℝ)) * R := by
          unfold mvDotR; rw [Finset.sum_mul]
        rw [hdot]
        have hge_neg : -|addVal v ((W_red.coeff t).coeff d)| ≤ addVal v ((W_red.coeff t).coeff d) :=
          neg_abs_le _
        have hmul : 1 * R ≤ (∑ j : Fin k, (d j : ℝ)) * R :=
          mul_le_mul_of_nonneg_right hsum_ge1 hR_pos.le
        linarith
      · left; exact MvPolynomial.notMem_support_iff.mp hmem
    choose R_wn hR_wn_pos hR_wn_col using hex_R_wn
    let bigSet : Finset ℝ :=
      insert 0 ((Finset.univ.image R_wn) ∪
        ((Finset.univ.image r) ∪
         (S.image fun y => addVal v (y j₀ - x_s j₀))))
    have hbig_ne : bigSet.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
    let R_big : ℝ := bigSet.max' hbig_ne + 1
    obtain ⟨δ₀, hδ₀_ne, hδ₀_gt, _⟩ :=
      exists_addVal_between v p hNontriv (by linarith : R_big < R_big + 1)
    let δ : Fin k → L := fun j => if j = j₀ then δ₀ else 0
    have hδ_gt : ∀ j : Fin k, HasValGt v (δ j) R_big := by
      intro j; dsimp only [δ]
      split_ifs
      · exact Or.inr hδ₀_gt
      · exact hasValGt_zero v _
    let x : Fin k → L := fun j => x_s j + δ j
    have hx_notS : x ∉ S := by
      intro hmem
      have hle_big : addVal v (x j₀ - x_s j₀) ≤ bigSet.max' hbig_ne :=
        Finset.le_max' bigSet _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hmem, rfl⟩))))
      have hxj0 : x j₀ - x_s j₀ = δ₀ := by simp [x, δ]
      rw [hxj0] at hle_big
      linarith
    have hx_ball : ∀ j : Fin k, HasValGt v (x j - x₀ j) (r j) := by
      intro j
      have hrew : x j - x₀ j = (x_s j - x₀ j) + δ j := by dsimp only [x]; ring
      rw [hrew]
      have hrj_le : r j ≤ R_big := by
        have := Finset.le_max' bigSet (r j) (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))))
        linarith
      exact hasValGt_add v (hx_s j) (hasValGt_mono v hrj_le (hδ_gt j))
    have hx_sol : ∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i) := by
      intro i
      have hRi_le : R_wn i ≤ R_big := by
        have := Finset.le_max' bigSet (R_wn i) (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
        linarith
      have hsame := isMvWnCollapsedAt_eval_wnEq v p hHensel (hR_wn_col i) (z := δ)
        (fun j => hasValGt_mono v hRi_le (hδ_gt j))
      have hev_x : mvWnEval p (mvWnShift p (W i) x_s) δ = mvWnEval p (W i) x := by
        rw [mvWnEval_shift]
      have hev_0 : mvWnEval p (mvWnShift p (W i) x_s) 0 = mvWnEval p (W i) x_s := by
        rw [mvWnEval_shift]; simp
      rw [hev_x, hev_0] at hsame
      exact wnEq_trans p hsame (hsol_s i)
    exact ⟨x, hx_notS, hx_ball, hx_sol⟩

end GlobalAndAnnulusWn

/-! ## Section 2: Closed Balls, Valuation Spheres, & All-Prime Smooth Anisotropic Conics -/

section ClosedBallsAndConics

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

private lemma addVal_div_eq {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    addVal v (x / y) = addVal v x - addVal v y := by
  rw [div_eq_mul_inv, addVal_mul v hx (inv_ne_zero hy), CoupledAS.addVal_inv v hy]; ring

/-- Over a char-$p$ valued field with residue field $\mathbb{F}_p$ (`hResFp`), `zcast p c ∈ wp(L)`
iff `c = 0` (so $\mathbb{F}_p$ embeds injectively into $L / \wp(L)$!). -/
theorem inWP_zcast_iff_eq_zero
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - zcast p c) 0)
    (c : ZMod p) : InWP p (zcast p c : L) ↔ c = 0 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  constructor
  · rintro ⟨z, hz⟩
    have hzc_ge : HasValGe v (zcast p c) 0 := by
      by_cases hc0 : c = 0
      · subst hc0; rw [zcast_zero]; exact hasValGe_zero v _
      · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hc0).symm)
    -- First show `HasValGe v z 0`: if `addVal v z < 0`, then `addVal v (wp p z) = p * addVal v z < 0`!
    have hz_ge : HasValGe v z 0 := by
      by_contra hlt
      have hz_ne : z ≠ 0 := fun h0 => hlt (Or.inl h0)
      have hz_neg : addVal v z < 0 := by
        by_contra hge; push Not at hge; exact hlt (Or.inr hge)
      have hpow_lt : addVal v (z ^ p) < addVal v (-z) := by
        rw [addVal_pow v hz_ne, addVal_neg v]
        nlinarith
      have ⟨hwp_ne, hwp_val⟩ := addVal_add_eq_left v (pow_ne_zero p hz_ne) (neg_ne_zero.mpr hz_ne) hpow_lt
      have hrew : z ^ p + -z = wp p z := by unfold wp; ring
      rw [hrew, hz] at hwp_ne hwp_val
      rcases hzc_ge with h0 | hge0
      · exact hwp_ne h0
      · rw [addVal_pow v hz_ne] at hwp_val; nlinarith
    obtain ⟨a, ha_gt⟩ := hResFp z hz_ge
    have hwp_a : wp p (zcast p a : L) = 0 := by
      unfold wp
      have hpow : (zcast p a : L) ^ p = zcast p a := by
        unfold zcast; rw [← map_pow, ZMod.pow_card]
      rw [hpow, sub_self]
    have hwp_diff : wp p (z - zcast p a) = zcast p c := by
      rw [wp_sub, hz, hwp_a, sub_zero]
    -- Since `z - zcast p a ∈ 𝔪_L`, `wp p (z - zcast p a) ∈ 𝔪_L`, forcing `c = 0`!
    have hwp_gt : HasValGt v (zcast p c) 0 := by
      rw [← hwp_diff]; unfold wp
      have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_le
      have h1 : HasValGt v ((z - zcast p a) ^ p) 0 := by
        have := hasValGt_pow v ha_gt hp_pos
        simpa using this
      exact hasValGt_sub v h1 ha_gt
    by_contra hc_ne
    have hneL : (zcast p c : L) ≠ 0 := by
      intro h0
      have hv0 : addVal v (zcast p c : L) = 0 := addVal_zcast_eq_zero_of_ne v p hc_ne
      -- `zcast` is injective since `CharP L p`!
      have : (c.val : L) = 0 := by simpa [zcast] using h0
      have hdvd : p ∣ c.val := (CharP.cast_eq_zero_iff L p c.val).mp this
      have hltp : c.val < p := c.val_lt
      have hvz : c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hltp
      exact hc_ne ((ZMod.val_eq_zero c).mp hvz)
    rcases hwp_gt with h0 | hgt0
    · exact hneL h0
    · rw [addVal_zcast_eq_zero_of_ne v p hc_ne] at hgt0; linarith
  · rintro rfl; rw [zcast_zero]; exact inWP_zero p

theorem asEq_zcast_iff_eq
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - zcast p c) 0)
    (c₁ c₂ : ZMod p) : ASEq p (zcast p c₁ : L) (zcast p c₂ : L) ↔ c₁ = c₂ := by
  unfold ASEq
  have hsub : (zcast p c₁ : L) - zcast p c₂ = zcast p (c₁ - c₂) := by
    unfold zcast; rw [← map_sub]
  rw [hsub, inWP_zcast_iff_eq_zero v p hResFp, sub_eq_zero]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h c

/-- Translation invariance of `IsMvCollapsedAt` on `B̄(0, r)` (pure `W_1`, zero Witt vectors!). -/
lemma isMvCollapsedAt_shift_iff [PerfectRing L p] {k : ℕ} {r : Fin k → ℝ} {x₀ : Fin k → L}
    (hx₀ : ∀ j : Fin k, HasValGe v (x₀ j) (r j)) (f : MvPolynomial (Fin k) L) :
    IsMvCollapsedAt v p (mvShiftPoly f x₀) r ↔ IsMvCollapsedAt v p f r := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  have hfwd : ∀ (y₀ : Fin k → L), (∀ j, HasValGe v (y₀ j) (r j)) →
      ∀ (g : MvPolynomial (Fin k) L), IsMvCollapsedAt v p g r →
        IsMvCollapsedAt v p (mvShiftPoly g y₀) r := by
    intro y₀ hy₀ g hg
    -- `g - C (g.coeff 0) = (mvAsReduce g - C (g.coeff 0)) + wp (mvAsReduceU g)`
    -- and `R := mvAsReduce g - C (g.coeff 0) ∈ mvPolyBallSubring v r`!
    let R : MvPolynomial (Fin k) L := mvAsReduce p g - MvPolynomial.C (g.coeff 0)
    have hR_ball : R ∈ mvPolyBallSubring v r := by
      intro d
      dsimp only [R]
      have hc : (mvAsReduce p g - MvPolynomial.C (g.coeff 0)).coeff d =
          (mvAsReduce p g).coeff d - (MvPolynomial.C (g.coeff 0)).coeff d := by simp
      rw [hc, MvPolynomial.coeff_C]
      split_ifs with hd
      · subst hd; rw [mvAsReduce_coeff_zero, sub_self]; exact hasValGe_zero v _
      · rw [sub_zero]
        by_cases hprim : ∃ i : Fin k, ¬ (p ∣ d i)
        · exact hg d (Ne.symm hd) hprim
        · push Not at hprim
          rw [mvAsReduce_coeff_all_dvd p g (Ne.symm hd) hprim]; exact hasValGe_zero v _
    have hR_sh_ball : mvShiftPoly R y₀ ∈ mvPolyBallSubring v r :=
      mvShiftPoly_mem_mvPolyBallSubring v hy₀ hR_ball
    have hR_sh_col : IsMvCollapsedAt v p (mvShiftPoly R y₀) r := fun d _ _ =>
      mvPolyBallSubring_mvAsReduce v p hR_sh_ball d
    have hwp_g := wp_mvAsReduceU p g
    have hg_eq : mvShiftPoly g y₀ = mvShiftPoly R y₀ + MvPolynomial.C (g.coeff 0) +
        wp p (mvShiftPoly (mvAsReduceU p g) y₀) := by
      have hm := congrArg (fun h => mvShiftPoly h y₀) hwp_g
      have hsh_wp : mvShiftPoly (wp p (mvAsReduceU p g)) y₀ =
          wp p (mvShiftPoly (mvAsReduceU p g) y₀) := by
        unfold wp mvShiftPoly; rw [map_sub, map_pow]
      have hsh_sub : mvShiftPoly (g - mvAsReduce p g) y₀ =
          mvShiftPoly g y₀ - mvShiftPoly (mvAsReduce p g) y₀ := map_sub _ _ _
      have hsh_R : mvShiftPoly R y₀ = mvShiftPoly (mvAsReduce p g) y₀ - MvPolynomial.C (g.coeff 0) := by
        dsimp only [R]; unfold mvShiftPoly; rw [map_sub]; simp [mvShiftPolyHom]
      rw [hsh_wp, hsh_sub] at hm
      rw [hsh_R, hm]; ring
    have hcol_C : ∀ a : L, IsMvCollapsedAt v p (MvPolynomial.C a : MvPolynomial (Fin k) L) r := by
      intro a d hd _
      rw [mvAsReduce_coeff]
      have h0 : ∑ e ∈ (MvPolynomial.C a : MvPolynomial (Fin k) L).support,
          (if (mvSplitP p e).2 = d then frobInv p (mvSplitP p e).1 ((MvPolynomial.C a).coeff e) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at he
        split_ifs at he with h
        · subst h; rw [mvSplitP_zero]; simp [hd.symm]
        · exact (he rfl).elim
      rw [h0]; exact hasValGe_zero v _
    have hcol_wp : ∀ u : MvPolynomial (Fin k) L, IsMvCollapsedAt v p (wp p u) r := by
      intro u
      let u₀ := u - MvPolynomial.C (u.coeff 0)
      have hu0 : u₀.coeff 0 = 0 := by simp [u₀]
      have hsplit : wp p u = wp p u₀ + MvPolynomial.C (wp p (u.coeff 0)) := by
        dsimp only [u₀]; rw [wp_sub]
        have hC : wp p (MvPolynomial.C (u.coeff 0) : MvPolynomial (Fin k) L) =
            MvPolynomial.C (wp p (u.coeff 0)) := by unfold wp; rw [← map_pow, ← map_sub]
        rw [hC]; ring
      rw [hsplit]
      apply isMvCollapsedAt_add v p
      · intro d _ _; rw [mvAsReduce_wp_eq_zero_of_coeff_zero p u₀ hu0]; simp [hasValGe_zero]
      · exact hcol_C _
    rw [hg_eq]
    exact isMvCollapsedAt_add v p (isMvCollapsedAt_add v p hR_sh_col (hcol_C _)) (hcol_wp _)
  constructor
  · intro hsh
    have hneg : ∀ j : Fin k, HasValGe v (-x₀ j) (r j) := fun j => CoupledAS.hasValGe_neg v (hx₀ j)
    have hback := hfwd (-x₀) hneg (mvShiftPoly f x₀) hsh
    rw [mvShiftPoly_comp] at hback
    have hz : (fun j : Fin k => x₀ j + (-x₀) j) = 0 := funext fun j => add_neg_cancel (x₀ j)
    rwa [hz, mvShiftPoly_zero_vec] at hback
  · exact hfwd x₀ hx₀ f

/-- **THEOREM 2A (Char-2 Univariate Closed-Ball Affine Survival):**
At $p = 2$ with residue field $\mathbb{F}_2$ (`hResFp`), for EVERY univariate polynomial tuple
`F : Fin m → L[X]`, EVERY center `x₀ ∈ L`, and EVERY radius `r ∈ ℝ`, the joint $W_1$-image on
the **closed** ball `B̄(x₀, r) = { x | HasValGe v (x - x₀) r }` is ALWAYS a single affine
$\mathbb{F}_2$-subspace!
(Because `mvPolyBallSubring v r` is shift-invariant across `B̄(0, r)`, the two open sub-balls
`B°(x₀, r)` and `B°(x₀ + π_r, r)` share the exact same subspace `V^\perp`, and a union of
`≤ 2` parallel cosets over `𝔽_2` is ALWAYS affine!) -/
theorem closed_ball_char2_univariate_W1_affine
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod 2, HasValGt v (u - zcast 2 c) 0)
    {m : ℕ} (F : Fin m → Polynomial L) (x₀ : L) (r : ℝ) :
    let Img : (Fin m → L) → Prop := fun α =>
      ∃ x : L, HasValGe v (x - x₀) r ∧ ∀ i : Fin m, ASEq 2 (F i |>.eval x) (α i)
    ∀ α₁ α₂ α₃ : Fin m → L, Img α₁ → Img α₂ → Img α₃ →
      Img (fun i => α₁ i + α₂ i + α₃ i) := by
  intro Img α₁ α₂ α₃ h1 h2 h3
  have h2L : ∀ z : L, z + z = 0 := fun z => by
    have h20 : (2 : L) = 0 := by simpa using (CharP.cast_eq_zero L 2)
    have : (2 : L) * z = 0 := by rw [h20, zero_mul]
    linear_combination this
  by_cases hr_val : ∃ πr : L, πr ≠ 0 ∧ addVal v πr = r
  · obtain ⟨πr, hπr_ne, hπr_val⟩ := hr_val
    have hsplit : ∀ x : L, HasValGe v (x - x₀) r →
        HasValGt v (x - x₀) r ∨ HasValGt v (x - (x₀ + πr)) r := by
      intro x hx
      by_cases hgt : HasValGt v (x - x₀) r
      · exact Or.inl hgt
      · right
        have hx_ne : x - x₀ ≠ 0 := fun h0 => hgt (Or.inl h0)
        have hq_ge : HasValGe v ((x - x₀) / πr) 0 := by
          right
          rw [addVal_div_eq v hx_ne hπr_ne, hπr_val]
          rcases hx with h0 | hge
          · exact (hx_ne h0).elim
          · linarith
        obtain ⟨c, hc_gt⟩ := hResFp ((x - x₀) / πr) hq_ge
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · rw [zcast_zero, sub_zero] at hc_gt
          have hmul : HasValGt v (((x - x₀) / πr) * πr) (0 + r) :=
            hasValGt_mul_of_gt_ge v hc_gt (Or.inr (le_of_eq hπr_val.symm))
          rw [div_mul_cancel₀ _ hπr_ne, zero_add] at hmul
          exact (hgt hmul).elim
        · have h1c : (zcast 2 (1 : ZMod 2) : L) = (1 : L) := by simp [zcast]
          rw [h1c] at hc_gt
          have hmul : HasValGt v (((x - x₀) / πr - 1) * πr) (0 + r) :=
            hasValGt_mul_of_gt_ge v hc_gt (Or.inr (le_of_eq hπr_val.symm))
          have hrew : ((x - x₀) / πr - 1) * πr = x - (x₀ + πr) := by
            rw [sub_mul, div_mul_cancel₀ _ hπr_ne, one_mul]; ring
          rw [hrew, zero_add] at hmul
          exact hmul
    let toMv : Polynomial L →+* MvPolynomial (Fin 1) L :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    have htoMv_eval : ∀ (f : Polynomial L) (x : L),
        MvPolynomial.eval (fun _ : Fin 1 => x) (toMv f) = f.eval x := by
      intro f x
      induction f using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
      | monomial k a =>
        change MvPolynomial.eval (fun _ : Fin 1 => x)
          (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) (Polynomial.monomial k a)) =
          (Polynomial.monomial k a).eval x
        rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial]; simp
    let F_mv : Fin m → MvPolynomial (Fin 1) L := fun i => toMv (F i)
    let V0 := mvCollapsedSubspace v 2 (fun i => mvShiftPoly (F_mv i) (fun _ => x₀)) (fun _ => r)
    have hball_iff : ∀ (y₀ : L) (hy₀ : HasValGe v (y₀ - x₀) r) (α : Fin m → L),
        (∃ x : L, HasValGt v (x - y₀) r ∧ ∀ i : Fin m, ASEq 2 (F i |>.eval x) (α i)) ↔
        (∀ c ∈ V0, ASEq 2 (∑ i : Fin m, zcast 2 (c i) * (F i).eval y₀)
                          (∑ i : Fin m, zcast 2 (c i) * α i)) := by
      intro y₀ hy₀ α
      have hsh_eq : mvCollapsedSubspace v 2 (fun i => mvShiftPoly (F_mv i) (fun _ => y₀)) (fun _ => r) = V0 := by
        ext c
        change IsMvCollapsedAt v 2 (mvLinComb 2 (fun i => mvShiftPoly (F_mv i) (fun _ => y₀)) c) (fun _ => r) ↔
          IsMvCollapsedAt v 2 (mvLinComb 2 (fun i => mvShiftPoly (F_mv i) (fun _ => x₀)) c) (fun _ => r)
        have hlc : mvLinComb 2 (fun i => mvShiftPoly (F_mv i) (fun _ => y₀)) c =
            mvShiftPoly (mvLinComb 2 (fun i => mvShiftPoly (F_mv i) (fun _ => x₀)) c) (fun _ => y₀ - x₀) := by
          unfold mvLinComb mvShiftPoly
          rw [map_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [map_mul]
          have hC : mvShiftPolyHom (fun _ : Fin 1 => y₀ - x₀) (MvPolynomial.C (zcast 2 (c i))) =
              MvPolynomial.C (zcast 2 (c i)) := MvPolynomial.eval₂Hom_C _ _ _
          rw [hC]; congr 1
          change mvShiftPoly (F_mv i) (fun _ => y₀) =
            mvShiftPoly (mvShiftPoly (F_mv i) (fun _ => x₀)) (fun _ => y₀ - x₀)
          rw [mvShiftPoly_comp]; congr 1; funext _; ring
        rw [hlc]
        exact isMvCollapsedAt_shift_iff v 2 (fun _ => hy₀) _
      have heq_mv := exact_multivar_W1_polydisk_image v 2 hHensel hNontriv F_mv (fun _ => y₀) (fun _ => r) α
      rw [hsh_eq] at heq_mv
      have hev_y0 : ∀ i : Fin m, MvPolynomial.eval (fun _ : Fin 1 => y₀) (F_mv i) = (F i).eval y₀ :=
        fun i => htoMv_eval (F i) y₀
      simp_rw [hev_y0] at heq_mv
      rw [← heq_mv]
      constructor
      · rintro ⟨x, hx, hsol⟩
        exact ⟨fun _ => x, fun _ => hx, fun i => by simpa [F_mv, htoMv_eval] using hsol i⟩
      · rintro ⟨x, hx, hsol⟩
        refine ⟨x 0, hx 0, fun i => ?_⟩
        have hx0 : (fun _ : Fin 1 => x 0) = x := funext fun j => by fin_cases j; rfl
        have hi := hsol i
        rw [← hx0, htoMv_eval] at hi; exact hi
    have hcoset : ∀ α : Fin m → L, Img α →
        ∃ b : Bool, ∀ c ∈ V0,
          ASEq 2 (∑ i : Fin m, zcast 2 (c i) * (F i).eval (if b then x₀ + πr else x₀))
                 (∑ i : Fin m, zcast 2 (c i) * α i) := by
      rintro α ⟨x, hx, hsol⟩
      rcases hsplit x hx with h0 | h1b
      · exact ⟨false, (hball_iff x₀ (by rw [sub_self]; exact hasValGe_zero v _) α).mp ⟨x, h0, hsol⟩⟩
      · exact ⟨true, (hball_iff (x₀ + πr) (by rw [add_sub_cancel_left]; exact Or.inr (le_of_eq hπr_val.symm)) α).mp
          ⟨x, h1b, hsol⟩⟩
    obtain ⟨b₁, hb₁⟩ := hcoset α₁ h1
    obtain ⟨b₂, hb₂⟩ := hcoset α₂ h2
    obtain ⟨b₃, hb₃⟩ := hcoset α₃ h3
    let b_out : Bool := xor (xor b₁ b₂) b₃
    let y_out : L := if b_out then x₀ + πr else x₀
    have hy_out_ge : HasValGe v (y_out - x₀) r := by
      dsimp only [y_out]
      split_ifs
      · rw [add_sub_cancel_left]; exact Or.inr (le_of_eq hπr_val.symm)
      · rw [sub_self]; exact hasValGe_zero v _
    have hsol_out : ∃ x : L, HasValGt v (x - y_out) r ∧
        ∀ i : Fin m, ASEq 2 (F i |>.eval x) (α₁ i + α₂ i + α₃ i) := by
      rw [hball_iff y_out hy_out_ge]
      intro c hc
      have hsum3 := asEq_add 2 (asEq_add 2 (hb₁ c hc) (hb₂ c hc)) (hb₃ c hc)
      let u₀ : L := ∑ i : Fin m, zcast 2 (c i) * (F i).eval x₀
      let u₁ : L := ∑ i : Fin m, zcast 2 (c i) * (F i).eval (x₀ + πr)
      have hu_if : ∀ b : Bool,
          (∑ i : Fin m, zcast 2 (c i) * (F i).eval (if b then x₀ + πr else x₀)) =
          if b then u₁ else u₀ := fun b => by cases b <;> rfl
      have hlhs : (if b₁ then u₁ else u₀) + (if b₂ then u₁ else u₀) + (if b₃ then u₁ else u₀) =
          if b_out then u₁ else u₀ := by
        dsimp only [b_out]
        cases b₁ <;> cases b₂ <;> cases b₃ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
        · rw [h2L, zero_add]
        · rw [h2L, zero_add]
        · rw [add_comm u₀ u₁, add_assoc, h2L, add_zero]
        · rw [add_assoc, h2L, add_zero]
        · rw [add_assoc, h2L, add_zero]
        · rw [add_comm u₁ u₀, add_assoc, h2L, add_zero]
        · rw [h2L, zero_add]
        · rw [h2L, zero_add]
      have hrhs : (∑ i : Fin m, zcast 2 (c i) * α₁ i) +
          (∑ i : Fin m, zcast 2 (c i) * α₂ i) +
          (∑ i : Fin m, zcast 2 (c i) * α₃ i) =
          ∑ i : Fin m, zcast 2 (c i) * (α₁ i + α₂ i + α₃ i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hu_if b₁, hu_if b₂, hu_if b₃, hlhs, hrhs] at hsum3
      rwa [hu_if b_out]
    obtain ⟨x, hx_gt, hsol⟩ := hsol_out
    refine ⟨x, ?_, hsol⟩
    have hrew : x - x₀ = (x - y_out) + (y_out - x₀) := by ring
    rw [hrew]
    exact CoupledAS.hasValGe_add v (hasValGt_imp_hasValGe v hx_gt) hy_out_ge
  · have heq_open : ∀ x : L, HasValGe v (x - x₀) r ↔ HasValGt v (x - x₀) r := by
      intro x; constructor
      · intro hge
        rcases hge with h0 | hle
        · exact Or.inl h0
        · by_cases hx0 : x - x₀ = 0
          · exact Or.inl hx0
          · right
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlt
            · exact (hr_val ⟨x - x₀, hx0, heq.symm⟩).elim
      · exact hasValGt_imp_hasValGe v
    have hopen : ∀ α : Fin m → L, Img α ↔
        ∀ c ∈ collapsedSubspace v 2 (fun i => shiftPoly (F i) x₀) r,
          ASEq 2 (∑ i : Fin m, zcast 2 (c i) * (F i).eval x₀) (∑ i : Fin m, zcast 2 (c i) * α i) := by
      intro α
      rw [← exact_coupled_AS_image v 2 hHensel hNontriv F x₀ r α]
      exact exists_congr fun x => by rw [heq_open]
    rw [hopen] at h1 h2 h3 ⊢
    intro c hc
    have h123 := asEq_add 2 (asEq_add 2 (h1 c hc) (h2 c hc)) (h3 c hc)
    have hlhs : (∑ i : Fin m, zcast 2 (c i) * (F i).eval x₀) +
        (∑ i : Fin m, zcast 2 (c i) * (F i).eval x₀) +
        (∑ i : Fin m, zcast 2 (c i) * (F i).eval x₀) =
        ∑ i : Fin m, zcast 2 (c i) * (F i).eval x₀ := by
      rw [h2L, zero_add]
    have hrhs : (∑ i : Fin m, zcast 2 (c i) * α₁ i) +
        (∑ i : Fin m, zcast 2 (c i) * α₂ i) +
        (∑ i : Fin m, zcast 2 (c i) * α₃ i) =
        ∑ i : Fin m, zcast 2 (c i) * (α₁ i + α₂ i + α₃ i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rwa [hlhs, hrhs] at h123

/-- **THEOREM 2B (Odd-Prime Closed-Ball Parabola & Unit-Sphere Non-Affine Breaks):**
For every odd prime $p \ge 3$ with residue field $\mathbb{F}_p$ and $\mathfrak{m}_L \subseteq \wp(L)$:
1. On the closed ball $\mathcal{O}_L$, $(X, X^2)$ has exact image $\{([c], [c^2]) : c \in \mathbb{F}_p\}$,
   explicitly breaking affineness: $(0, 0), (1, 1), (2, 4)$ are attained, while the affine combination
   $2 \cdot (1, 1) - (0, 0) = (2, 2)$ is **NOT** attained!
2. On the unit sphere $\mathcal{O}_L^\times$, $X$ has exact image $\{[c] : c \in \mathbb{F}_p^\times\}$,
   attaining $[1]$ and $[-1]$ while missing their affine midpoint $[0]$! -/
theorem closed_ball_and_sphere_odd_p_non_affine
    (hp_odd : 3 ≤ p)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - zcast p c) 0) :
    (∀ α β : L, (∃ x : L, HasValGe v x 0 ∧ ASEq p x α ∧ ASEq p (x ^ 2) β) ↔
      ∃ c : ZMod p, ASEq p (zcast p c) α ∧ ASEq p (zcast p (c ^ 2)) β) ∧
    (¬ ∃ x : L, HasValGe v x 0 ∧ ASEq p x (zcast p 2) ∧ ASEq p (x ^ 2) (zcast p 2)) ∧
    (∀ α : L, (∃ x : L, x ≠ 0 ∧ addVal v x = 0 ∧ ASEq p x α) ↔
      ∃ c : ZMod p, c ≠ 0 ∧ ASEq p (zcast p c) α) ∧
    (¬ ∃ x : L, x ≠ 0 ∧ addVal v x = 0 ∧ ASEq p x 0) := by
  have h1 : ∀ α β : L, (∃ x : L, HasValGe v x 0 ∧ ASEq p x α ∧ ASEq p (x ^ 2) β) ↔
      ∃ c : ZMod p, ASEq p (zcast p c) α ∧ ASEq p (zcast p (c ^ 2)) β := by
    intro α β; constructor
    · rintro ⟨x, hx, hα, hβ⟩
      obtain ⟨c, hc_gt⟩ := hResFp x hx
      have hxc : ASEq p (zcast p c) x := asEq_symm p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hc_gt))
      have hxc2 : ASEq p (zcast p (c ^ 2)) (x ^ 2) := by
        have hzc2 : (zcast p (c ^ 2) : L) = (zcast p c) ^ 2 := by unfold zcast; rw [map_pow]
        rw [hzc2]
        have hdiff : x ^ 2 - (zcast p c) ^ 2 = (x - zcast p c) * (x + zcast p c) := by ring
        have hsum_ge : HasValGe v (x + zcast p c) 0 := by
          apply CoupledAS.hasValGe_add v hx
          by_cases hc0 : c = 0
          · subst hc0; rw [zcast_zero]; exact hasValGe_zero v _
          · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hc0).symm)
        have hgt2 : HasValGt v (x ^ 2 - (zcast p c) ^ 2) 0 := by
          rw [hdiff]; simpa using hasValGt_mul_of_gt_ge v hc_gt hsum_ge
        exact asEq_symm p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hgt2))
      exact ⟨c, asEq_trans p hxc hα, asEq_trans p hxc2 hβ⟩
    · rintro ⟨c, hα, hβ⟩
      refine ⟨zcast p c, ?_, hα, ?_⟩
      · by_cases hc0 : c = 0
        · subst hc0; rw [zcast_zero]; exact hasValGe_zero v _
        · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hc0).symm)
      · have hzc2 : (zcast p c : L) ^ 2 = zcast p (c ^ 2) := by unfold zcast; rw [map_pow]
        rwa [hzc2]
  have h2 : ¬ ∃ x : L, HasValGe v x 0 ∧ ASEq p x (zcast p 2) ∧ ASEq p (x ^ 2) (zcast p 2) := by
    rw [h1]
    rintro ⟨c, hc1, hc2⟩
    have hc_eq : c = 2 := (asEq_zcast_iff_eq v p hResFp c 2).mp hc1
    have hsq_eq : c ^ 2 = 2 := (asEq_zcast_iff_eq v p hResFp (c ^ 2) 2).mp hc2
    rw [hc_eq] at hsq_eq
    have h2eq0 : (2 : ZMod p) = 0 := by linear_combination hsq_eq
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2eq0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have h3 : ∀ α : L, (∃ x : L, x ≠ 0 ∧ addVal v x = 0 ∧ ASEq p x α) ↔
      ∃ c : ZMod p, c ≠ 0 ∧ ASEq p (zcast p c) α := by
    intro α; constructor
    · rintro ⟨x, hx_ne, hx0, hα⟩
      obtain ⟨c, hc_gt⟩ := hResFp x (Or.inr (le_of_eq hx0.symm))
      have hc_ne : c ≠ 0 := by
        rintro rfl; rw [zcast_zero, sub_zero] at hc_gt
        rcases hc_gt with h0 | hgt
        · exact hx_ne h0
        · linarith
      have hxc : ASEq p (zcast p c) x := asEq_symm p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hc_gt))
      exact ⟨c, hc_ne, asEq_trans p hxc hα⟩
    · rintro ⟨c, hc_ne, hα⟩
      have hneL : (zcast p c : L) ≠ 0 := by
        intro h0
        have : (c.val : L) = 0 := by simpa [zcast] using h0
        have hdvd : p ∣ c.val := (CharP.cast_eq_zero_iff L p c.val).mp this
        exact hc_ne ((ZMod.val_eq_zero c).mp (Nat.eq_zero_of_dvd_of_lt hdvd c.val_lt))
      exact ⟨zcast p c, hneL, addVal_zcast_eq_zero_of_ne v p hc_ne, hα⟩
  have h4 : ¬ ∃ x : L, x ≠ 0 ∧ addVal v x = 0 ∧ ASEq p x 0 := by
    rw [h3]
    rintro ⟨c, hc_ne, h0⟩
    rw [← zcast_zero p (R := L)] at h0
    exact hc_ne ((asEq_zcast_iff_eq v p hResFp c 0).mp h0)
  exact ⟨h1, h2, h3, h4⟩

/-- **THEOREM 2C (Char-2 Closed-Polydisk Bilinear Non-Affine Break on $\mathcal{O}_L^2$):**
At $p = 2$ with residue field $\mathbb{F}_2$, $(X, Y, X Y)$ on the closed polydisk $\mathcal{O}_L^2$
cuts out the exact non-affine bilinear hyperquadric $c = a \cdot b$ on $\mathbb{F}_2^3$,
attaining $(0,0,0), (1,0,0), (0,1,0), (1,1,1)$ while missing $(1,1,0)$! -/
theorem closed_ball_char2_bivar_bilinear_non_affine
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod 2, HasValGt v (u - zcast 2 c) 0)
    (a b c : ZMod 2) :
    (∃ x y : L, HasValGe v x 0 ∧ HasValGe v y 0 ∧
      ASEq 2 x (zcast 2 a) ∧ ASEq 2 y (zcast 2 b) ∧ ASEq 2 (x * y) (zcast 2 c)) ↔
    c = a * b := by
  constructor
  · rintro ⟨x, y, hx, hy, hxa, hyb, hxyc⟩
    obtain ⟨a', ha'⟩ := hResFp x hx
    obtain ⟨b', hb'⟩ := hResFp y hy
    have ha_eq : a' = a := (asEq_zcast_iff_eq v 2 hResFp a' a).mp
      (asEq_trans 2 (asEq_symm 2 (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr ha'))) hxa)
    have hb_eq : b' = b := (asEq_zcast_iff_eq v 2 hResFp b' b).mp
      (asEq_trans 2 (asEq_symm 2 (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hb'))) hyb)
    rw [ha_eq] at ha'; rw [hb_eq] at hb'
    have hxy_ab : HasValGt v (x * y - zcast 2 (a * b)) 0 := by
      have hzab : (zcast 2 (a * b) : L) = zcast 2 a * zcast 2 b := by unfold zcast; rw [map_mul]
      rw [hzab]
      have hrew : x * y - zcast 2 a * zcast 2 b = (x - zcast 2 a) * y + zcast 2 a * (y - zcast 2 b) := by ring
      rw [hrew]
      have hza_ge : HasValGe v (zcast 2 a : L) 0 := by
        by_cases ha0 : a = 0
        · subst ha0; rw [zcast_zero]; exact hasValGe_zero v _
        · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v 2 ha0).symm)
      exact hasValGt_add v (by simpa using hasValGt_mul_of_gt_ge v ha' hy)
        (by simpa using hasValGt_mul_of_ge_gt v hza_ge hb')
    have hab_xy : ASEq 2 (zcast 2 (a * b)) (x * y) :=
      asEq_symm 2 (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hxy_ab))
    exact ((asEq_zcast_iff_eq v 2 hResFp (a * b) c).mp (asEq_trans 2 hab_xy hxyc)).symm
  · rintro rfl
    refine ⟨zcast 2 a, zcast 2 b, ?_, ?_, asEq_refl 2 _, asEq_refl 2 _, ?_⟩
    · by_cases ha0 : a = 0
      · subst ha0; rw [zcast_zero]; exact hasValGe_zero v _
      · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v 2 ha0).symm)
    · by_cases hb0 : b = 0
      · subst hb0; rw [zcast_zero]; exact hasValGe_zero v _
      · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v 2 hb0).symm)
    · have hzab : (zcast 2 a : L) * zcast 2 b = zcast 2 (a * b) := by unfold zcast; rw [map_mul]
      rw [hzab]; exact asEq_refl 2 _

private lemma zmod2_aniso : ∀ u : ZMod 2, u ^ 2 + 1 * u + 1 ≠ 0 := by decide

/-- For EVERY prime $p \ge 2$, there exist $a, b \in \mathbb{F}_p$ such that $u^2 + a u + b \neq 0$
for ALL $u \in \mathbb{F}_p$ (at $p = 2$: $a = 1, b = 1$; at odd $p \ge 3$: $a = 0, b = -d$ for a
non-square $d \in \mathbb{F}_p^\times$). -/
theorem exists_anisotropic_quad_fp :
    ∃ a b : ZMod p, ∀ u : ZMod p, u ^ 2 + a * u + b ≠ 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, 1, zmod2_aniso⟩
  · -- Odd prime `p ≥ 3`: the squaring map `u ↦ u^2` on `ZMod p` is NOT surjective since `1^2 = (-1)^2` and `1 ≠ -1`!
    have hp_prime : p.Prime := Fact.out
    have hnot_inj : ¬ Function.Injective (fun u : ZMod p => u ^ 2) := by
      intro hinj
      have heq : (1 : ZMod p) = (-1 : ZMod p) := hinj (by ring)
      have h2eq0 : (2 : ZMod p) = 0 := by linear_combination heq
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2eq0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      have hge2 : 2 ≤ p := hp_prime.two_le
      omega
    have hnot_surj : ¬ Function.Surjective (fun u : ZMod p => u ^ 2) := by
      intro hsurj
      exact hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
    unfold Function.Surjective at hnot_surj; push Not at hnot_surj
    obtain ⟨d, hd⟩ := hnot_surj
    refine ⟨0, -d, fun u hu => hd u ?_⟩
    linear_combination hu

/-- **THEOREM 2D (All-Prime Compact Global Conic Non-Affine Break — ZERO Poles, ZERO Valuation Restrictions!):**
For **EVERY** prime $p \ge 2$ and ANY anisotropic binary quadratic form $u^2 + a u + b \neq 0$
over $\mathbb{F}_p$ (guaranteed by `exists_anisotropic_quad_fp`), over ANY char-$p$ valued field
$(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$ and residue field $\mathbb{F}_p$:
consider the smooth affine conic $V(L) = \{(x, y) \in L^2 : x^2 + a x y + b y^2 = 1\}$ with
**pure linear** coordinate projections $(X, Y)$ over **ALL of $L^2$**!
1. **Automatic Valuation Compactness:** Every $(x, y) \in V(L)$ satisfies $x \in \mathcal{O}_L$ and
   $y \in \mathcal{O}_L$ (`HasValGe v x 0 ∧ HasValGe v y 0`)!
2. **Exact Finite Global $W_1$-Image:**
   $(\exists (x, y) \in V(L),\; x \equiv_{\wp} \alpha \wedge y \equiv_{\wp} \beta) \iff \exists u, w \in \mathbb{F}_p,\; u^2 + a u w + b w^2 = 1 \wedge [u] = [\alpha] \wedge [w] = [\beta]$!
3. **Explicit All-Prime Failure of Affineness:**
   - $(0, 0)$ is **NEVER** in the global image;
   - For odd $p \ge 3$: $(1, 0)$ and $(-1, 0)$ are attained, while their affine combination
     $2^{-1}(1, 0) + (1 - 2^{-1})(-1, 0) = (0, 0)$ is **NOT** attained!
   - For $p = 2$ (where $a = 1, b = 1$): $(1, 0), (0, 1), (1, 1)$ are ALL attained, while their
     affine combination $(1, 0) + (0, 1) - (1, 1) = (0, 0)$ is **NOT** attained! -/
theorem anisotropic_conic_global_W1_non_affine
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - zcast p c) 0)
    (a b : ZMod p) (haniso : ∀ u : ZMod p, u ^ 2 + a * u + b ≠ 0) :
    let V : L → L → Prop := fun x y => x ^ 2 + zcast p a * x * y + zcast p b * y ^ 2 = 1
    (∀ x y : L, V x y → HasValGe v x 0 ∧ HasValGe v y 0) ∧
    (∀ α β : L, (∃ x y : L, V x y ∧ ASEq p x α ∧ ASEq p y β) ↔
      ∃ u w : ZMod p, u ^ 2 + a * u * w + b * w ^ 2 = 1 ∧
        ASEq p (zcast p u) α ∧ ASEq p (zcast p w) β) ∧
    (¬ ∃ x y : L, V x y ∧ ASEq p x 0 ∧ ASEq p y 0) ∧
    ((∃ x y : L, V x y ∧ ASEq p x 1 ∧ ASEq p y 0) ∧
     (∃ x y : L, V x y ∧ ASEq p x (-1) ∧ ASEq p y 0)) := by
  intro V
  have hb_ne : b ≠ 0 := fun h0 => haniso 0 (by simp [h0])
  have hcompact : ∀ x y : L, V x y → HasValGe v x 0 ∧ HasValGe v y 0 := by
    intro x y hV
    by_contra hnot
    -- Either `addVal v x < 0` or `addVal v y < 0`.
    have hcase : (x ≠ 0 ∧ addVal v x < 0 ∧ HasValGe v (y / x) 0) ∨
                 (y ≠ 0 ∧ addVal v y < 0 ∧ HasValGe v (x / y) 0) := by
      by_cases hx : HasValGe v x 0
      · have hy : ¬ HasValGe v y 0 := fun hy' => hnot ⟨hx, hy'⟩
        have hy_ne : y ≠ 0 := fun h0 => hy (Or.inl h0)
        have hy_neg : addVal v y < 0 := by by_contra h; push Not at h; exact hy (Or.inr h)
        right; refine ⟨hy_ne, hy_neg, ?_⟩
        rcases hx with h0 | hge
        · rw [h0, zero_div]; exact hasValGe_zero v _
        · by_cases hx0 : x = 0
          · rw [hx0, zero_div]; exact hasValGe_zero v _
          · right; rw [addVal_div_eq v hx0 hy_ne]; linarith
      · have hx_ne : x ≠ 0 := fun h0 => hx (Or.inl h0)
        have hx_neg : addVal v x < 0 := by by_contra h; push Not at h; exact hx (Or.inr h)
        by_cases hy0 : y = 0
        · left; refine ⟨hx_ne, hx_neg, by rw [hy0, zero_div]; exact hasValGe_zero v _⟩
        · by_cases hxy : addVal v x ≤ addVal v y
          · left; exact ⟨hx_ne, hx_neg, Or.inr (by rw [addVal_div_eq v hy0 hx_ne]; linarith)⟩
          · push Not at hxy
            right; exact ⟨hy0, by linarith, Or.inr (by rw [addVal_div_eq v hx_ne hy0]; linarith)⟩
    rcases hcase with ⟨hx_ne, hx_neg, hq_ge⟩ | ⟨hy_ne, hy_neg, hq_ge⟩
    · have hdiv : 1 + zcast p a * (y / x) + zcast p b * (y / x) ^ 2 = (x ^ 2)⁻¹ := by
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
        dsimp only [V] at hV
        field_simp [hx_ne, hx2]
        linear_combination hV
      obtain ⟨w, hw_gt⟩ := hResFp (y / x) hq_ge
      have hq_inv : HasValGt v ((x ^ 2)⁻¹) 0 := by
        right; rw [CoupledAS.addVal_inv v (pow_ne_zero 2 hx_ne), addVal_pow v hx_ne]; push_cast; linarith
      have hquad_gt : HasValGt v (zcast p (1 + a * w + b * w ^ 2) : L) 0 := by
        have hzc_eq : (zcast p (1 + a * w + b * w ^ 2) : L) =
            1 + zcast p a * zcast p w + zcast p b * (zcast p w) ^ 2 := by
          unfold zcast; simp [map_add, map_mul, map_pow]
        rw [hzc_eq]
        have hrew : (1 + zcast p a * zcast p w + zcast p b * (zcast p w) ^ 2) =
            (x ^ 2)⁻¹ - zcast p a * (y / x - zcast p w) -
            zcast p b * ((y / x - zcast p w) * (y / x + zcast p w)) := by
          rw [← hdiv]; ring
        rw [hrew]
        have hza : HasValGe v (zcast p a : L) 0 := by
          by_cases ha0 : a = 0
          · subst ha0; rw [zcast_zero]; exact hasValGe_zero v _
          · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p ha0).symm)
        have hzb : HasValGe v (zcast p b : L) 0 :=
          Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hb_ne).symm)
        have hzw : HasValGe v (zcast p w : L) 0 := by
          by_cases hw0 : w = 0
          · subst hw0; rw [zcast_zero]; exact hasValGe_zero v _
          · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hw0).symm)
        have ht1 : HasValGt v (zcast p a * (y / x - zcast p w)) 0 := by
          simpa using hasValGt_mul_of_ge_gt v hza hw_gt
        have ht2 : HasValGt v (zcast p b * ((y / x - zcast p w) * (y / x + zcast p w))) 0 := by
          have hs := CoupledAS.hasValGe_add v hq_ge hzw
          have hp1 : HasValGt v ((y / x - zcast p w) * (y / x + zcast p w)) 0 := by
            simpa using hasValGt_mul_of_gt_ge v hw_gt hs
          simpa using hasValGt_mul_of_ge_gt v hzb hp1
        exact hasValGt_sub v (hasValGt_sub v hq_inv ht1) ht2
      have hzero : (1 + a * w + b * w ^ 2 : ZMod p) = 0 := by
        have hin := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hquad_gt)
        exact (inWP_zcast_iff_eq_zero v p hResFp _).mp hin
      by_cases hw0 : w = 0
      · subst hw0; simp at hzero
      · have hroot := haniso (w⁻¹)
        apply hroot
        have hmul : w ^ 2 * ((w⁻¹) ^ 2 + a * w⁻¹ + b) = 1 + a * w + b * w ^ 2 := by
          field_simp [hw0]
        have : w ^ 2 * ((w⁻¹) ^ 2 + a * w⁻¹ + b) = 0 := by rw [hmul, hzero]
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hw0)
    · have hdiv : (x / y) ^ 2 + zcast p a * (x / y) + zcast p b = (y ^ 2)⁻¹ := by
        have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy_ne
        dsimp only [V] at hV
        field_simp [hy_ne, hy2]
        linear_combination hV
      obtain ⟨u, hu_gt⟩ := hResFp (x / y) hq_ge
      have hq_inv : HasValGt v ((y ^ 2)⁻¹) 0 := by
        right; rw [CoupledAS.addVal_inv v (pow_ne_zero 2 hy_ne), addVal_pow v hy_ne]; push_cast; linarith
      have hquad_gt : HasValGt v (zcast p (u ^ 2 + a * u + b) : L) 0 := by
        have hzc_eq : (zcast p (u ^ 2 + a * u + b) : L) =
            (zcast p u) ^ 2 + zcast p a * zcast p u + zcast p b := by
          unfold zcast; simp [map_add, map_mul, map_pow]
        rw [hzc_eq]
        have hrew : ((zcast p u) ^ 2 + zcast p a * zcast p u + zcast p b) =
            (y ^ 2)⁻¹ - (x / y - zcast p u) * (x / y + zcast p u) -
            zcast p a * (x / y - zcast p u) := by
          rw [← hdiv]; ring
        rw [hrew]
        have hza : HasValGe v (zcast p a : L) 0 := by
          by_cases ha0 : a = 0
          · subst ha0; rw [zcast_zero]; exact hasValGe_zero v _
          · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p ha0).symm)
        have hzu : HasValGe v (zcast p u : L) 0 := by
          by_cases hu0 : u = 0
          · subst hu0; rw [zcast_zero]; exact hasValGe_zero v _
          · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hu0).symm)
        have ht1 : HasValGt v ((x / y - zcast p u) * (x / y + zcast p u)) 0 := by
          simpa using hasValGt_mul_of_gt_ge v hu_gt (CoupledAS.hasValGe_add v hq_ge hzu)
        have ht2 : HasValGt v (zcast p a * (x / y - zcast p u)) 0 := by
          simpa using hasValGt_mul_of_ge_gt v hza hu_gt
        exact hasValGt_sub v (hasValGt_sub v hq_inv ht1) ht2
      have hzero : (u ^ 2 + a * u + b : ZMod p) = 0 :=
        (inWP_zcast_iff_eq_zero v p hResFp _).mp (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hquad_gt))
      exact haniso u hzero
  have hexact : ∀ α β : L, (∃ x y : L, V x y ∧ ASEq p x α ∧ ASEq p y β) ↔
      ∃ u w : ZMod p, u ^ 2 + a * u * w + b * w ^ 2 = 1 ∧
        ASEq p (zcast p u) α ∧ ASEq p (zcast p w) β := by
    intro α β; constructor
    · rintro ⟨x, y, hV, hα, hβ⟩
      obtain ⟨hx, hy⟩ := hcompact x y hV
      obtain ⟨u, hu_gt⟩ := hResFp x hx
      obtain ⟨w, hw_gt⟩ := hResFp y hy
      have hxu : ASEq p (zcast p u) x := asEq_symm p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hu_gt))
      have hyw : ASEq p (zcast p w) y := asEq_symm p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hw_gt))
      have hza : HasValGe v (zcast p a : L) 0 := by
        by_cases ha0 : a = 0
        · subst ha0; rw [zcast_zero]; exact hasValGe_zero v _
        · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p ha0).symm)
      have hzb : HasValGe v (zcast p b : L) 0 :=
        Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hb_ne).symm)
      have hzu : HasValGe v (zcast p u : L) 0 := by
        by_cases hu0 : u = 0
        · subst hu0; rw [zcast_zero]; exact hasValGe_zero v _
        · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hu0).symm)
      have hzw : HasValGe v (zcast p w : L) 0 := by
        by_cases hw0 : w = 0
        · subst hw0; rw [zcast_zero]; exact hasValGe_zero v _
        · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p hw0).symm)
      have hdiff_gt : HasValGt v (zcast p (u ^ 2 + a * u * w + b * w ^ 2 - 1) : L) 0 := by
        have hzc : (zcast p (u ^ 2 + a * u * w + b * w ^ 2 - 1) : L) =
            (zcast p u) ^ 2 + zcast p a * zcast p u * zcast p w + zcast p b * (zcast p w) ^ 2 - 1 := by
          unfold zcast; simp [map_sub, map_add, map_mul, map_pow]
        rw [hzc]
        have hrew : (zcast p u) ^ 2 + zcast p a * zcast p u * zcast p w + zcast p b * (zcast p w) ^ 2 - 1 =
            -((x - zcast p u) * (x + zcast p u)) -
            zcast p a * ((x - zcast p u) * y + zcast p u * (y - zcast p w)) -
            zcast p b * ((y - zcast p w) * (y + zcast p w)) := by
          dsimp only [V] at hV; linear_combination hV
        rw [hrew]
        have ht1 : HasValGt v (-((x - zcast p u) * (x + zcast p u))) 0 :=
          hasValGt_neg v (by simpa using hasValGt_mul_of_gt_ge v hu_gt (CoupledAS.hasValGe_add v hx hzu))
        have ht2 : HasValGt v (zcast p a * ((x - zcast p u) * y + zcast p u * (y - zcast p w))) 0 := by
          have hi := hasValGt_add v (by simpa using hasValGt_mul_of_gt_ge v hu_gt hy)
            (by simpa using hasValGt_mul_of_ge_gt v hzu hw_gt)
          simpa using hasValGt_mul_of_ge_gt v hza hi
        have ht3 : HasValGt v (zcast p b * ((y - zcast p w) * (y + zcast p w))) 0 := by
          have hi : HasValGt v ((y - zcast p w) * (y + zcast p w)) 0 := by
            simpa using hasValGt_mul_of_gt_ge v hw_gt (CoupledAS.hasValGe_add v hy hzw)
          simpa using hasValGt_mul_of_ge_gt v hzb hi
        exact hasValGt_sub v (hasValGt_sub v ht1 ht2) ht3
      have huw : u ^ 2 + a * u * w + b * w ^ 2 = 1 :=
        sub_eq_zero.mp ((inWP_zcast_iff_eq_zero v p hResFp _).mp
          (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hdiff_gt)))
      exact ⟨u, w, huw, asEq_trans p hxu hα, asEq_trans p hyw hβ⟩
    · rintro ⟨u, w, huw, hα, hβ⟩
      refine ⟨zcast p u, zcast p w, ?_, hα, hβ⟩
      dsimp only [V]
      have hzc : (zcast p u : L) ^ 2 + zcast p a * zcast p u * zcast p w + zcast p b * (zcast p w) ^ 2 =
          zcast p (u ^ 2 + a * u * w + b * w ^ 2) := by
        unfold zcast; simp [map_add, map_mul, map_pow]
      rw [hzc, huw]; simp [zcast]
  have hno00 : ¬ ∃ x y : L, V x y ∧ ASEq p x 0 ∧ ASEq p y 0 := by
    rw [hexact]
    rintro ⟨u, w, huw, hu0, hw0⟩
    rw [← zcast_zero p (R := L)] at hu0 hw0
    have hu : u = 0 := (asEq_zcast_iff_eq v p hResFp u 0).mp hu0
    have hw : w = 0 := (asEq_zcast_iff_eq v p hResFp w 0).mp hw0
    rw [hu, hw] at huw; simp at huw
  have h10 : ∃ x y : L, V x y ∧ ASEq p x 1 ∧ ASEq p y 0 :=
    ⟨1, 0, by dsimp only [V]; ring, asEq_refl p 1, asEq_refl p 0⟩
  have hm10 : ∃ x y : L, V x y ∧ ASEq p x (-1) ∧ ASEq p y 0 :=
    ⟨-1, 0, by dsimp only [V]; ring, asEq_refl p (-1), asEq_refl p 0⟩
  exact ⟨hcompact, hexact, hno00, h10, hm10⟩

end ClosedBallsAndConics

/-! ## Section 3: Exact Multivariable & Univariate Laurent $W_1$ Shell Theorem & Finite-Union Classification -/

section MultivariableLaurentW1

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- Multivariable Laurent polynomial ring `L[X_1^{±1}, ..., X_k^{±1}]` realized as
`AddMonoidAlgebra L (Fin k → ℤ)`. -/
abbrev MvLaurent (k : ℕ) (L : Type*) [Field L] := AddMonoidAlgebra L (Fin k → ℤ)

private lemma natCast_mvLaurent {k : ℕ} (n : ℕ) :
    (n : MvLaurent k L) = AddMonoidAlgebra.single (0 : Fin k → ℤ) (n : L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h1 : (1 : MvLaurent k L) = AddMonoidAlgebra.single (0 : Fin k → ℤ) (1 : L) := rfl
    rw [ih, h1, ← AddMonoidAlgebra.single_add]

omit [Fact p.Prime] in
lemma charP_mvLaurent (k : ℕ) : CharP (MvLaurent k L) p := by
  refine ⟨fun n => ?_⟩
  rw [natCast_mvLaurent]
  constructor
  · intro h
    have h0 : (n : L) = 0 := by
      have := congrArg (fun f : MvLaurent k L => f.coeff 0) h
      simpa using this
    exact (CharP.cast_eq_zero_iff L p n).mp h0
  · intro hdvd
    rw [(CharP.cast_eq_zero_iff L p n).mpr hdvd, AddMonoidAlgebra.single_zero]

/-- Pointwise evaluation of a multivariable Laurent polynomial `F ∈ L[X_1^{±1}, ..., X_k^{±1}]`
at `x : Fin k → L`. -/
def mvLaurentEval {k : ℕ} (x : Fin k → L) (F : MvLaurent k L) : L :=
  F.coeff.sum fun q a => a * ∏ j : Fin k, (x j) ^ (q j)

omit [Fact p.Prime] [CharP L p] in
lemma mvLaurentEval_zero {k : ℕ} (x : Fin k → L) :
    mvLaurentEval x (0 : MvLaurent k L) = 0 := by
  unfold mvLaurentEval; simp

omit [Fact p.Prime] [CharP L p] in
lemma mvLaurentEval_single {k : ℕ} (x : Fin k → L) (q : Fin k → ℤ) (a : L) :
    mvLaurentEval x (AddMonoidAlgebra.single q a) = a * ∏ j : Fin k, (x j) ^ (q j) := by
  unfold mvLaurentEval
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

omit [Fact p.Prime] [CharP L p] in
lemma mvLaurentEval_add {k : ℕ} (x : Fin k → L) (F G : MvLaurent k L) :
    mvLaurentEval x (F + G) = mvLaurentEval x F + mvLaurentEval x G := by
  unfold mvLaurentEval
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

omit [Fact p.Prime] [CharP L p] in
lemma mvLaurentEval_sub {k : ℕ} (x : Fin k → L) (F G : MvLaurent k L) :
    mvLaurentEval x (F - G) = mvLaurentEval x F - mvLaurentEval x G := by
  have h := mvLaurentEval_add x (F - G) G
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

omit [Fact p.Prime] [CharP L p] in
lemma mvLaurentEval_sum {k : ℕ} {ι : Type*} (s : Finset ι) (x : Fin k → L) (f : ι → MvLaurent k L) :
    mvLaurentEval x (∑ i ∈ s, f i) = ∑ i ∈ s, mvLaurentEval x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvLaurentEval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mvLaurentEval_add, ih]

omit [Fact p.Prime] [CharP L p] in
lemma mvLaurentEval_mul {k : ℕ} {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0)
    (F G : MvLaurent k L) :
    mvLaurentEval x (F * G) = mvLaurentEval x F * mvLaurentEval x G := by
  have hsingle : ∀ (q₁ q₂ : Fin k → ℤ) (a b : L),
      mvLaurentEval x (AddMonoidAlgebra.single q₁ a * AddMonoidAlgebra.single q₂ b) =
      mvLaurentEval x (AddMonoidAlgebra.single q₁ a) * mvLaurentEval x (AddMonoidAlgebra.single q₂ b) := by
    intro q₁ q₂ a b
    rw [AddMonoidAlgebra.single_mul_single, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single]
    have hprod : ∏ j : Fin k, x j ^ (q₁ + q₂) j =
        (∏ j : Fin k, x j ^ q₁ j) * ∏ j : Fin k, x j ^ q₂ j := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      exact zpow_add₀ (hx j) (q₁ j) (q₂ j)
    rw [hprod]; ring
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F, ← AddMonoidAlgebra.sum_coeff_single G]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single F, ← AddMonoidAlgebra.sum_coeff_single G]
  unfold Finsupp.sum
  rw [Finset.sum_mul, mvLaurentEval_sum, mvLaurentEval_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro q₁ _
  rw [Finset.mul_sum, mvLaurentEval_sum, mvLaurentEval_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q₂ _
  exact hsingle q₁ q₂ _ _

omit [Fact p.Prime] [CharP L p] in
lemma mvLaurentEval_pow {k : ℕ} {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0)
    (F : MvLaurent k L) (n : ℕ) :
    mvLaurentEval x (F ^ n) = (mvLaurentEval x F) ^ n := by
  induction n with
  | zero =>
    have h1 : (1 : MvLaurent k L) = AddMonoidAlgebra.single (0 : Fin k → ℤ) (1 : L) := rfl
    rw [pow_zero, pow_zero, h1, mvLaurentEval_single]; simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mvLaurentEval_mul hx, ih]

omit [Fact p.Prime] [CharP L p] in
lemma mvLaurentEval_wp {k : ℕ} {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0)
    (U : MvLaurent k L) :
    mvLaurentEval x (wp p U) = wp p (mvLaurentEval x U) := by
  unfold wp; rw [mvLaurentEval_sub, mvLaurentEval_pow hx]

/-- Extract the largest power of `p` dividing all coordinates of `q : Fin k → ℤ`:
returns `(e, q')` with `q j = p^e * q' j` and (for `q ≠ 0`) `∃ j, ¬ (p ∣ q' j)`. -/
def mvIntSplitP {k : ℕ} (q : Fin k → ℤ) : ℕ × (Fin k → ℤ) :=
  if h : 2 ≤ p ∧ q ≠ 0 ∧ ∀ j : Fin k, (p : ℤ) ∣ q j then
    let res := mvIntSplitP (fun j => q j / (p : ℤ))
    (res.1 + 1, res.2)
  else
    (0, q)
termination_by ∑ j : Fin k, (q j).natAbs
decreasing_by
  have hp2 : 2 ≤ p := h.1
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  have hex : ∃ j₀ : Fin k, q j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact h.2.1 (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  apply Finset.sum_lt_sum
  · intro j _
    obtain ⟨c, hc⟩ := h.2.2 j
    rw [hc, Int.mul_ediv_cancel_left c hp_pos.ne', Int.natAbs_mul]
    have : 1 * c.natAbs ≤ (p : ℤ).natAbs * c.natAbs :=
      Nat.mul_le_mul_right c.natAbs (by simp; omega)
    simpa using this
  · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
    obtain ⟨c, hc⟩ := h.2.2 j₀
    have hc_ne : c ≠ 0 := fun h0 => hj₀ (by rw [hc, h0, mul_zero])
    have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc_ne
    rw [hc, Int.mul_ediv_cancel_left c hp_pos.ne', Int.natAbs_mul]
    have hp_abs : 2 ≤ (p : ℤ).natAbs := by simp; omega
    nlinarith

omit [Fact p.Prime] in
lemma mvIntSplitP_zero {k : ℕ} : mvIntSplitP p (0 : Fin k → ℤ) = (0, 0) := by
  unfold mvIntSplitP; simp

omit [Fact p.Prime] in
lemma mvIntSplitP_spec_eq {k : ℕ} (q : Fin k → ℤ) :
    ∀ j : Fin k, q j = ((p : ℤ) ^ (mvIntSplitP p q).1) * (mvIntSplitP p q).2 j := by
  induction hn : ∑ j : Fin k, (q j).natAbs using Nat.strong_induction_on generalizing q with
  | ind m ih =>
    unfold mvIntSplitP
    split_ifs with h
    · have hp2 : 2 ≤ p := h.1
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have hlt : ∑ j : Fin k, (q j / (p : ℤ)).natAbs < m := by
        rw [← hn]
        have hex : ∃ j₀ : Fin k, q j₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact h.2.1 (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        apply Finset.sum_lt_sum
        · intro j _
          obtain ⟨c, hc⟩ := h.2.2 j
          rw [hc, Int.mul_ediv_cancel_left c hp_pos.ne', Int.natAbs_mul]
          have : 1 * c.natAbs ≤ (p : ℤ).natAbs * c.natAbs :=
            Nat.mul_le_mul_right c.natAbs (by simp; omega)
          simpa using this
        · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
          obtain ⟨c, hc⟩ := h.2.2 j₀
          have hc_ne : c ≠ 0 := fun h0 => hj₀ (by rw [hc, h0, mul_zero])
          have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc_ne
          rw [hc, Int.mul_ediv_cancel_left c hp_pos.ne', Int.natAbs_mul]
          have hp_abs : 2 ≤ (p : ℤ).natAbs := by simp; omega
          nlinarith
      have hrec := ih _ hlt (fun j => q j / (p : ℤ)) rfl
      intro j
      obtain ⟨c, hc⟩ := h.2.2 j
      have hj := hrec j
      rw [hc, Int.mul_ediv_cancel_left c hp_pos.ne'] at hj
      dsimp only
      rw [pow_succ, mul_comm ((p : ℤ) ^ _) (p : ℤ), mul_assoc, ← hj, hc]
    · intro j; simp

lemma mvIntSplitP_spec_prim {k : ℕ} {q : Fin k → ℤ} (hq : q ≠ 0) :
    ∃ j : Fin k, ¬ ((p : ℤ) ∣ (mvIntSplitP p q).2 j) := by
  induction hn : ∑ j : Fin k, (q j).natAbs using Nat.strong_induction_on generalizing q with
  | ind m ih =>
    unfold mvIntSplitP
    split_ifs with h
    · have hp2 : 2 ≤ p := h.1
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have hdiv_ne : (fun j : Fin k => q j / (p : ℤ)) ≠ 0 := by
        intro h0
        apply hq; ext j
        obtain ⟨c, hc⟩ := h.2.2 j
        have hc0 : c = 0 := by
          have := congrFun h0 j
          rwa [hc, Int.mul_ediv_cancel_left c hp_pos.ne'] at this
        rw [hc, hc0, mul_zero]; rfl
      have hlt : ∑ j : Fin k, (q j / (p : ℤ)).natAbs < m := by
        rw [← hn]
        have hex : ∃ j₀ : Fin k, q j₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact h.2.1 (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        apply Finset.sum_lt_sum
        · intro j _
          obtain ⟨c, hc⟩ := h.2.2 j
          rw [hc, Int.mul_ediv_cancel_left c hp_pos.ne', Int.natAbs_mul]
          have : 1 * c.natAbs ≤ (p : ℤ).natAbs * c.natAbs :=
            Nat.mul_le_mul_right c.natAbs (by simp; omega)
          simpa using this
        · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
          obtain ⟨c, hc⟩ := h.2.2 j₀
          have hc_ne : c ≠ 0 := fun h0 => hj₀ (by rw [hc, h0, mul_zero])
          have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc_ne
          rw [hc, Int.mul_ediv_cancel_left c hp_pos.ne', Int.natAbs_mul]
          have hp_abs : 2 ≤ (p : ℤ).natAbs := by simp; omega
          nlinarith
      exact ih _ hlt hdiv_ne rfl
    · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      push Not at h
      exact h hp2 hq

omit [Fact p.Prime] in
lemma mvIntSplitP_of_prim {k : ℕ} {q : Fin k → ℤ} (hprim : ∃ j : Fin k, ¬ ((p : ℤ) ∣ q j)) :
    mvIntSplitP p q = (0, q) := by
  unfold mvIntSplitP
  split_ifs with h
  · obtain ⟨j, hj⟩ := hprim; exact (hj (h.2.2 j)).elim
  · rfl

lemma mvIntSplitP_snd_ne_zero {k : ℕ} {q : Fin k → ℤ} (hq : q ≠ 0) :
    (mvIntSplitP p q).2 ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := mvIntSplitP_spec_prim p hq
  rw [h0] at hj; exact hj (dvd_zero _)

/-- Canonical multivariable Laurent Artin–Schreier reduction `mvLaurentAsReduce p F`. -/
def mvLaurentAsReduce [PerfectRing L p] {k : ℕ} (F : MvLaurent k L) : MvLaurent k L :=
  F.coeff.sum fun q a => AddMonoidAlgebra.single (mvIntSplitP p q).2 (frobInv p (mvIntSplitP p q).1 a)

/-- Accompanying Artin–Schreier witness `U` such that `wp p U = F - mvLaurentAsReduce p F`. -/
def mvLaurentAsReduceU [PerfectRing L p] {k : ℕ} (F : MvLaurent k L) : MvLaurent k L :=
  F.coeff.sum fun q a =>
    ∑ s ∈ Finset.range (mvIntSplitP p q).1,
      AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p q).2 j)
        (frobInv p ((mvIntSplitP p q).1 - s) a)

private lemma finsupp_sum_apply_aux {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

lemma mvLaurentAsReduce_coeff [PerfectRing L p] {k : ℕ} (F : MvLaurent k L) (q' : Fin k → ℤ) :
    (mvLaurentAsReduce p F).coeff q' =
      ∑ q ∈ F.coeff.support,
        if (mvIntSplitP p q).2 = q' then frobInv p (mvIntSplitP p q).1 (F.coeff q) else 0 := by
  unfold mvLaurentAsReduce Finsupp.sum
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma mvLaurentAsReduce_zero [PerfectRing L p] {k : ℕ} :
    mvLaurentAsReduce p (0 : MvLaurent k L) = 0 := by
  unfold mvLaurentAsReduce; simp

lemma mvLaurentAsReduce_add [PerfectRing L p] {k : ℕ} (F G : MvLaurent k L) :
    mvLaurentAsReduce p (F + G) = mvLaurentAsReduce p F + mvLaurentAsReduce p G := by
  unfold mvLaurentAsReduce
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro q; rw [map_zero, AddMonoidAlgebra.single_zero]
  · intro q a b; rw [map_add, AddMonoidAlgebra.single_add]

lemma mvLaurentAsReduce_zcast_smul [PerfectRing L p] {k : ℕ} (c : ZMod p) (F : MvLaurent k L) :
    mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p c) * F) =
      AddMonoidAlgebra.single 0 (zcast p c) * mvLaurentAsReduce p F := by
  have hsingle_mul : ∀ (q : Fin k → ℤ) (a : L),
      AddMonoidAlgebra.single (0 : Fin k → ℤ) (zcast p c) * AddMonoidAlgebra.single q a =
        AddMonoidAlgebra.single q (zcast p c * a) := fun q a => by
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
  have hfrob_zc : ∀ (e : ℕ) (a : L), frobInv p e (zcast p c * a) = zcast p c * frobInv p e a := by
    intro e a
    rw [map_mul, frobInv_zcast]
  have hcoeff_mul : ∀ (G : MvLaurent k L) (q : Fin k → ℤ),
      (AddMonoidAlgebra.single (0 : Fin k → ℤ) (zcast p c) * G).coeff q = zcast p c * G.coeff q := by
    intro G q
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single G]
    unfold Finsupp.sum
    rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
    simp only [hsingle_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hq : q ∈ G.coeff.support
    · rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq; simp [hrq]
      · intro h; exact (h hq).elim
    · rw [Finsupp.notMem_support_iff.mp hq, mul_zero]
      apply Finset.sum_eq_zero; intro r hr
      have hrq : r ≠ q := fun h => hq (h ▸ hr)
      simp [hrq]
  apply AddMonoidAlgebra.ext; ext q'
  rw [mvLaurentAsReduce_coeff, hcoeff_mul, mvLaurentAsReduce_coeff, Finset.mul_sum]
  have hsupp_sub : (AddMonoidAlgebra.single (0 : Fin k → ℤ) (zcast p c) * F).coeff.support ⊆ F.coeff.support := by
    intro q hq
    rw [Finsupp.mem_support_iff, hcoeff_mul] at hq
    exact Finsupp.mem_support_iff.mpr fun h0 => hq (by rw [h0, mul_zero])
  rw [Finset.sum_subset hsupp_sub]
  · apply Finset.sum_congr rfl; intro q _
    rw [hcoeff_mul, hfrob_zc]
    split_ifs <;> simp
  · intro q _ hq
    rw [Finsupp.notMem_support_iff, hcoeff_mul] at hq
    rw [hcoeff_mul, hq, map_zero]; split_ifs <;> rfl

lemma mvLaurentAsReduce_coeff_zero [PerfectRing L p] {k : ℕ} (F : MvLaurent k L) :
    (mvLaurentAsReduce p F).coeff 0 = F.coeff 0 := by
  rw [mvLaurentAsReduce_coeff]
  by_cases h0 : (0 : Fin k → ℤ) ∈ F.coeff.support
  · rw [Finset.sum_eq_single 0]
    · simp [mvIntSplitP_zero, frobInv_zero]
    · intro q _ hq0
      have hsnd := mvIntSplitP_snd_ne_zero p hq0
      simp [hsnd]
    · intro h; exact (h h0).elim
  · rw [Finsupp.notMem_support_iff.mp h0]
    apply Finset.sum_eq_zero; intro q hq
    have hq0 : q ≠ 0 := fun h => h0 (h ▸ hq)
    have hsnd := mvIntSplitP_snd_ne_zero p hq0
    simp [hsnd]

lemma mvLaurentAsReduce_coeff_all_dvd [PerfectRing L p] {k : ℕ} (F : MvLaurent k L)
    {q' : Fin k → ℤ} (hq' : q' ≠ 0) (hdvd : ∀ j : Fin k, (p : ℤ) ∣ q' j) :
    (mvLaurentAsReduce p F).coeff q' = 0 := by
  rw [mvLaurentAsReduce_coeff]
  apply Finset.sum_eq_zero; intro q _
  split_ifs with heq
  · by_cases hq0 : q = 0
    · subst hq0; rw [mvIntSplitP_zero] at heq; exact (hq' heq.symm).elim
    · obtain ⟨j, hj⟩ := mvIntSplitP_spec_prim p hq0
      rw [heq] at hj; exact (hj (hdvd j)).elim
  · rfl

lemma mvLaurentAsReduce_idempotent [PerfectRing L p] {k : ℕ} (F : MvLaurent k L) :
    mvLaurentAsReduce p (mvLaurentAsReduce p F) = mvLaurentAsReduce p F := by
  apply AddMonoidAlgebra.ext; ext q'
  rw [mvLaurentAsReduce_coeff]
  by_cases hmem : q' ∈ (mvLaurentAsReduce p F).coeff.support
  · have hq'_split : mvIntSplitP p q' = (0, q') := by
      by_cases h0 : q' = 0
      · subst h0; exact mvIntSplitP_zero p
      · apply mvIntSplitP_of_prim
        by_contra hall; push Not at hall
        exact (Finsupp.mem_support_iff.mp hmem) (mvLaurentAsReduce_coeff_all_dvd p F h0 hall)
    rw [Finset.sum_eq_single q']
    · rw [hq'_split]; simp [frobInv_zero]
    · intro q hq hqq'
      have hq_split : mvIntSplitP p q = (0, q) := by
        by_cases h0 : q = 0
        · subst h0; exact mvIntSplitP_zero p
        · apply mvIntSplitP_of_prim
          by_contra hall; push Not at hall
          exact (Finsupp.mem_support_iff.mp hq) (mvLaurentAsReduce_coeff_all_dvd p F h0 hall)
      rw [hq_split]; simp [hqq']
    · intro h; exact (h hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem]
    apply Finset.sum_eq_zero; intro q hq
    have hq_split : mvIntSplitP p q = (0, q) := by
      by_cases h0 : q = 0
      · subst h0; exact mvIntSplitP_zero p
      · apply mvIntSplitP_of_prim
        by_contra hall; push Not at hall
        exact (Finsupp.mem_support_iff.mp hq) (mvLaurentAsReduce_coeff_all_dvd p F h0 hall)
    have hqq' : q ≠ q' := fun h => hmem (h ▸ hq)
    rw [hq_split]; simp [hqq']

lemma wp_mvLaurentAsReduceU [PerfectRing L p] {k : ℕ} (F : MvLaurent k L) :
    wp p (mvLaurentAsReduceU p F) = F - mvLaurentAsReduce p F := by
  have : CharP (MvLaurent k L) p := charP_mvLaurent p k
  have hsingle_pow : ∀ (q : Fin k → ℤ) (a : L),
      (AddMonoidAlgebra.single q a : MvLaurent k L) ^ p =
        AddMonoidAlgebra.single (fun j => (p : ℤ) * q j) (a ^ p) := by
    intro q a
    have hpow_nat : ∀ n : ℕ, (AddMonoidAlgebra.single q a : MvLaurent k L) ^ n =
        AddMonoidAlgebra.single (fun j => (n : ℤ) * q j) (a ^ n) := by
      intro n; induction n with
      | zero =>
        have h1 : (1 : MvLaurent k L) = AddMonoidAlgebra.single (0 : Fin k → ℤ) (1 : L) := rfl
        rw [pow_zero, pow_zero, h1]; congr 1; ext j; simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ih, AddMonoidAlgebra.single_mul_single]
        congr 1; ext j; dsimp only [Pi.add_apply]; push_cast; ring
    exact hpow_nat p
  unfold mvLaurentAsReduceU mvLaurentAsReduce
  conv_rhs => arg 1; rw [← AddMonoidAlgebra.sum_coeff_single F]
  unfold Finsupp.sum
  rw [wp_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro q _
  rw [wp_sum]
  set e := (mvIntSplitP p q).1
  set q' := (mvIntSplitP p q).2
  set a := F.coeff q
  have htele : ∀ n : ℕ, n ≤ e →
      ∑ s ∈ Finset.range n,
        wp p (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * q' j) (frobInv p (e - s) a) : MvLaurent k L) =
      AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ n) * q' j) (frobInv p (e - n) a) -
      AddMonoidAlgebra.single q' (frobInv p e a) := by
    intro n; induction n with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, pow_zero, one_mul]
      exact (sub_self _).symm
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have hterm : wp p (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ n) * q' j)
          (frobInv p (e - n) a) : MvLaurent k L) =
        AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ (n + 1)) * q' j) (frobInv p (e - (n + 1)) a) -
        AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ n) * q' j) (frobInv p (e - n) a) := by
        unfold wp
        rw [hsingle_pow]
        congr 1
        · congr 1
          · ext j; rw [pow_succ]; ring
          · have hsub : e - n = (e - (n + 1)) + 1 := by omega
            rw [hsub, frobInv_succ]
            exact frobeniusEquiv_symm_pow_p L p (frobInv p (e - (n + 1)) a)
      rw [hterm]; abel
  rw [htele e le_rfl, Nat.sub_self, frobInv_zero]
  have hq_eq : (fun j : Fin k => ((p : ℤ) ^ e) * q' j) = q :=
    funext fun j => (mvIntSplitP_spec_eq p q j).symm
  rw [hq_eq]

/-- Weighted Laurent degree `∑ j, (q j : ℝ) * ρ j`. -/
def mvLaurentDotR {k : ℕ} (q : Fin k → ℤ) (ρ : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, (q j : ℝ) * ρ j

/-- Multivariable Laurent `W_1`-collapse at valuation vector `ρ : Fin k → ℝ`:
every nonzero primitive monomial `q` of `mvLaurentAsReduce p F` satisfies
`v(coeff q) + q · ρ ≥ 0`. -/
def IsMvLaurentCollapsedAt [PerfectRing L p] {k : ℕ} (F : MvLaurent k L) (ρ : Fin k → ℝ) : Prop :=
  ∀ q : Fin k → ℤ, q ≠ 0 → (∃ j : Fin k, ¬ ((p : ℤ) ∣ q j)) →
    HasValGe v ((mvLaurentAsReduce p F).coeff q) (-mvLaurentDotR q ρ)

/-- `𝔽_p`-linear combination of `m` multivariable Laurent polynomials. -/
def mvLaurentLinComb {k m : ℕ} (F : Fin m → MvLaurent k L) (c : Fin m → ZMod p) : MvLaurent k L :=
  ∑ i : Fin m, AddMonoidAlgebra.single 0 (zcast p (c i)) * F i

/-- The `𝔽_p`-subspace of Laurent `W_1`-collapsed linear combinations at valuation vector `ρ`. -/
def mvLaurentCollapsedSubspace [PerfectRing L p] {k m : ℕ}
    (F : Fin m → MvLaurent k L) (ρ : Fin k → ℝ) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := { c | IsMvLaurentCollapsedAt v p (mvLaurentLinComb p F c) ρ }
  zero_mem' := by
    change IsMvLaurentCollapsedAt v p (mvLaurentLinComb p F 0) ρ
    have h0 : mvLaurentLinComb p F 0 = 0 := by
      unfold mvLaurentLinComb
      apply Finset.sum_eq_zero; intro i _
      simp
    rw [h0]; intro q _ _; rw [mvLaurentAsReduce_zero]; simp [hasValGe_zero]
  add_mem' := fun {a b} ha hb q hq hprim => by
    change HasValGe v ((mvLaurentAsReduce p (mvLaurentLinComb p F (a + b))).coeff q) (-mvLaurentDotR q ρ)
    have hadd : mvLaurentLinComb p F (a + b) = mvLaurentLinComb p F a + mvLaurentLinComb p F b := by
      unfold mvLaurentLinComb; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hz : (zcast p (a i + b i) : L) = zcast p (a i) + zcast p (b i) := by
        unfold zcast; rw [map_add]
      simp only [Pi.add_apply, hz, AddMonoidAlgebra.single_add, add_mul]
    rw [hadd, mvLaurentAsReduce_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact CoupledAS.hasValGe_add v (ha q hq hprim) (hb q hq hprim)
  smul_mem' := fun a {c} hc q hq hprim => by
    change HasValGe v ((mvLaurentAsReduce p (mvLaurentLinComb p F (a • c))).coeff q) (-mvLaurentDotR q ρ)
    have hsm : mvLaurentLinComb p F (a • c) =
        AddMonoidAlgebra.single 0 (zcast p a) * mvLaurentLinComb p F c := by
      unfold mvLaurentLinComb; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have hz : (zcast p (a * c i) : L) = zcast p a * zcast p (c i) := by
        unfold zcast; rw [map_mul]
      simp only [Pi.smul_apply, smul_eq_mul, hz, ← mul_assoc, AddMonoidAlgebra.single_mul_single, add_zero]
    rw [hsm, mvLaurentAsReduce_zcast_smul]
    -- `(single 0 (zcast a) * R).coeff q = zcast a * R.coeff q`
    have hcm : (AddMonoidAlgebra.single (0 : Fin k → ℤ) (zcast p a) *
        mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff q =
        zcast p a * (mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff q := by
      set R := mvLaurentAsReduce p (mvLaurentLinComb p F c)
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single R]
      unfold Finsupp.sum
      rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
      simp only [AddMonoidAlgebra.single_mul_single, zero_add,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hq' : q ∈ R.coeff.support
      · rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hrq; simp [hrq]
        · intro h; exact (h hq').elim
      · rw [Finsupp.notMem_support_iff.mp hq', mul_zero]
        apply Finset.sum_eq_zero; intro r hr
        have hrq : r ≠ q := fun h => hq' (h ▸ hr)
        simp [hrq]
    rw [hcm]
    have hza : HasValGe v (zcast p a : L) 0 := by
      by_cases ha0 : a = 0
      · subst ha0; rw [zcast_zero]; exact hasValGe_zero v _
      · exact Or.inr (le_of_eq (addVal_zcast_eq_zero_of_ne v p ha0).symm)
    simpa using CoupledAS.hasValGe_mul v hza (hc q hq hprim)

/-! ### 3.1 Truncated Taylor Pullback & the $p \mid D$ Non-Collapse Engine -/

/-- Degree-`< N` geometric truncation `∑_{r < N} (-X_j)^r` approximating `(1 + X_j)^{-1}`. -/
def truncInvPoly {k : ℕ} (N : ℕ) (j : Fin k) : MvPolynomial (Fin k) L :=
  ∑ r ∈ Finset.range N, (-MvPolynomial.X j : MvPolynomial (Fin k) L) ^ r

/-- Polynomial pullback of a single Laurent monomial `q : Fin k → ℤ` under `X_j ↦ 1 + δ_j`
with negative powers truncated at `N`. -/
def laurentMonomialToPoly {k : ℕ} (N : ℕ) (q : Fin k → ℤ) : MvPolynomial (Fin k) L :=
  ∏ j : Fin k,
    if 0 ≤ q j then (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (q j).toNat
    else (truncInvPoly (L := L) N j) ^ (-q j).toNat

/-- Polynomial pullback of a multivariable Laurent polynomial `F` around `x₀ ∈ (Lˣ)^k` under
`X_j ↦ x₀ j * (1 + δ_j)` truncated at `N`. -/
def laurentToPoly {k : ℕ} (x₀ : Fin k → L) (N : ℕ) (F : MvLaurent k L) : MvPolynomial (Fin k) L :=
  F.coeff.sum fun q a =>
    MvPolynomial.C (a * ∏ j : Fin k, (x₀ j) ^ (q j)) * laurentMonomialToPoly (L := L) N q

omit [Fact p.Prime] [CharP L p] in
private lemma one_add_X_mul_truncInvPoly {k : ℕ} (N : ℕ) (j : Fin k) :
    (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) * truncInvPoly N j =
      1 - (-MvPolynomial.X j : MvPolynomial (Fin k) L) ^ N := by
  induction N with
  | zero => simp [truncInvPoly]
  | succ N ih =>
    unfold truncInvPoly at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

omit [Fact p.Prime] [CharP L p] in
private lemma truncInvPoly_eval_zero {k : ℕ} {N : ℕ} (hN : 1 ≤ N) (j : Fin k) :
    MvPolynomial.eval (0 : Fin k → L) (truncInvPoly (L := L) N j) = 1 := by
  unfold truncInvPoly
  rw [map_sum, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0; rw [map_pow, map_neg, MvPolynomial.eval_X, Pi.zero_apply, neg_zero, zero_pow hr0]
  · intro h; exact (h (Finset.mem_range.mpr hN)).elim

omit [Fact p.Prime] [CharP L p] in
private lemma laurentToPoly_eval_zero {k : ℕ} (x₀ : Fin k → L) {N : ℕ} (hN : 1 ≤ N)
    (F : MvLaurent k L) :
    MvPolynomial.eval (0 : Fin k → L) (laurentToPoly x₀ N F) = mvLaurentEval x₀ F := by
  unfold laurentToPoly mvLaurentEval Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [map_mul, MvPolynomial.eval_C]
  have h1 : MvPolynomial.eval (0 : Fin k → L) (laurentMonomialToPoly (L := L) N q) = 1 := by
    unfold laurentMonomialToPoly
    rw [map_prod]
    apply Finset.prod_eq_one; intro j _
    split_ifs
    · simp
    · rw [map_pow, truncInvPoly_eval_zero hN j, one_pow]
  rw [h1, mul_one]

omit [Fact p.Prime] [CharP L p] in
private lemma addVal_zpow_eq {x : L} (hx : x ≠ 0) (q : ℤ) :
    addVal v (x ^ q) = (q : ℝ) * addVal v x := by
  cases q with
  | ofNat n => simp [addVal_pow v hx]
  | negSucc n =>
    rw [zpow_negSucc, CoupledAS.addVal_inv v (pow_ne_zero (n + 1) hx), addVal_pow v hx]
    push_cast; ring

omit [Fact p.Prime] [CharP L p] in
private lemma addVal_prod_zpow {k : ℕ} {x₀ : Fin k → L} (hx₀ : ∀ j : Fin k, x₀ j ≠ 0)
    (q : Fin k → ℤ) :
    (∏ j : Fin k, x₀ j ^ q j) ≠ 0 ∧
    addVal v (∏ j : Fin k, x₀ j ^ q j) = mvLaurentDotR q (fun j => addVal v (x₀ j)) := by
  have hgen : ∀ s : Finset (Fin k),
      (∏ j ∈ s, x₀ j ^ q j) ≠ 0 ∧
      addVal v (∏ j ∈ s, x₀ j ^ q j) = ∑ j ∈ s, (q j : ℝ) * addVal v (x₀ j) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [addVal_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_ne : x₀ a ^ q a ≠ 0 := zpow_ne_zero (q a) (hx₀ a)
      refine ⟨mul_ne_zero ha_ne ih.1, ?_⟩
      rw [addVal_mul v ha_ne ih.1, addVal_zpow_eq v (hx₀ a), ih.2]
  exact hgen Finset.univ

omit [Fact p.Prime] [CharP L p] in
private lemma eval_truncInvPoly_sub_inv_hasValGt {k : ℕ} {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    {δ : Fin k → L} (hδ : ∀ j : Fin k, HasValGt v (δ j) ε) (j : Fin k) :
    (1 + δ j) ≠ 0 ∧
    HasValGt v ((1 + δ j)⁻¹ - MvPolynomial.eval δ (truncInvPoly (L := L) N j)) ((N : ℝ) * ε) := by
  have hδ0 : HasValGt v (δ j) 0 := hasValGt_mono v hε.le (hδ j)
  have h1d_add := addVal_add_eq_of_hasValGt v (one_ne_zero (α := L)) (y := δ j) (by rwa [addVal_one])
  have h1d_ne : 1 + δ j ≠ 0 := h1d_add.1
  have h1d_val : addVal v (1 + δ j) = 0 := by
    have hv := h1d_add.2; rwa [addVal_one] at hv
  refine ⟨h1d_ne, ?_⟩
  have hid := congrArg (MvPolynomial.eval δ) (one_add_X_mul_truncInvPoly (L := L) N j)
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_neg, MvPolynomial.eval_X] at hid
  have hdiff : (1 + δ j)⁻¹ - MvPolynomial.eval δ (truncInvPoly (L := L) N j) =
      (1 + δ j)⁻¹ * (-δ j) ^ N := by
    apply mul_left_cancel₀ h1d_ne
    rw [mul_sub, mul_inv_cancel₀ h1d_ne, hid, ← mul_assoc, mul_inv_cancel₀ h1d_ne, one_mul]
    ring
  rw [hdiff]
  have hinv_ge : HasValGe v (1 + δ j)⁻¹ 0 :=
    Or.inr (by rw [CoupledAS.addVal_inv v h1d_ne, h1d_val, neg_zero])
  have hpow_gt : HasValGt v ((-δ j) ^ N) ((N : ℝ) * ε) :=
    hasValGt_pow v (hasValGt_neg v (hδ j)) hN
  simpa using hasValGt_mul_of_ge_gt v hinv_ge hpow_gt

omit [Fact p.Prime] [CharP L p] in
private lemma eval_laurentMonomialToPoly_sub_hasValGt {k : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 < ε) {δ : Fin k → L} (hδ : ∀ j : Fin k, HasValGt v (δ j) ε)
    (q : Fin k → ℤ) :
    HasValGt v ((∏ j : Fin k, (1 + δ j) ^ (q j)) -
      MvPolynomial.eval δ (laurentMonomialToPoly (L := L) N q)) ((N : ℝ) * ε) := by
  have hcoord : ∀ j : Fin k,
      HasValGe v ((1 + δ j) ^ (q j)) 0 ∧
      HasValGe v (MvPolynomial.eval δ
        (if 0 ≤ q j then (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (q j).toNat
         else (truncInvPoly (L := L) N j) ^ (-q j).toNat)) 0 ∧
      HasValGt v ((1 + δ j) ^ (q j) - MvPolynomial.eval δ
        (if 0 ≤ q j then (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (q j).toNat
         else (truncInvPoly (L := L) N j) ^ (-q j).toNat)) ((N : ℝ) * ε) := by
    intro j
    have ⟨h1d_ne, hinv_gt⟩ := eval_truncInvPoly_sub_inv_hasValGt v hN hε hδ j
    have h1d_ge : HasValGe v (1 + δ j) 0 :=
      CoupledAS.hasValGe_add v (Or.inr (le_of_eq (addVal_one v).symm))
        (hasValGt_imp_hasValGe v (hasValGt_mono v hε.le (hδ j)))
    have h1d_val : addVal v (1 + δ j) = 0 := by
      have hv := (addVal_add_eq_of_hasValGt v (one_ne_zero (α := L)) (y := δ j)
        (by rw [addVal_one]; exact hasValGt_mono v hε.le (hδ j))).2
      rwa [addVal_one] at hv
    split_ifs with hq
    · have hq_eq : ((q j).toNat : ℤ) = q j := Int.toNat_of_nonneg hq
      have hsame : (1 + δ j) ^ (q j) = MvPolynomial.eval δ ((1 + MvPolynomial.X j) ^ (q j).toNat) := by
        rw [← hq_eq, zpow_natCast]
        simp only [map_pow, map_add, map_one, MvPolynomial.eval_X, Int.toNat_natCast]
      rw [← hsame, sub_self]
      have hge : HasValGe v ((1 + δ j) ^ (q j)) 0 := by
        right; rw [addVal_zpow_eq v h1d_ne, h1d_val, mul_zero]
      exact ⟨hge, hge, hasValGt_zero v _⟩
    · have hq_neg : 0 ≤ -q j := by omega
      have hq_eq : -(((-q j).toNat : ℤ)) = q j := by omega
      have ha_eq : (1 + δ j) ^ (q j) = ((1 + δ j)⁻¹) ^ (-q j).toNat := by
        conv_lhs => rw [← hq_eq, zpow_neg, zpow_natCast, ← inv_pow]
      have hb_eq : MvPolynomial.eval δ ((truncInvPoly (L := L) N j) ^ (-q j).toNat) =
          (MvPolynomial.eval δ (truncInvPoly (L := L) N j)) ^ (-q j).toNat := map_pow _ _ _
      have ha_ge : HasValGe v (1 + δ j)⁻¹ 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv v h1d_ne, h1d_val, neg_zero])
      have hb_ge : HasValGe v (MvPolynomial.eval δ (truncInvPoly (L := L) N j)) 0 := by
        have hrew : MvPolynomial.eval δ (truncInvPoly (L := L) N j) =
            (1 + δ j)⁻¹ - ((1 + δ j)⁻¹ - MvPolynomial.eval δ (truncInvPoly (L := L) N j)) := by ring
        rw [hrew]
        have hNε_ge : 0 ≤ (N : ℝ) * ε := by positivity
        exact CoupledAS.hasValGe_sub v ha_ge (hasValGt_imp_hasValGe v (hasValGt_mono v hNε_ge hinv_gt))
      rw [ha_eq, hb_eq]
      refine ⟨by simpa using CoupledAS.hasValGe_pow v ha_ge (-q j).toNat,
              by simpa using CoupledAS.hasValGe_pow v hb_ge (-q j).toNat, ?_⟩
      -- `a^s - b^s = (a - b) * ∑_{t < s} a^t * b^{s - 1 - t}` has val > N * ε!
      have hpow_sub : ∀ (s : ℕ) (a b : L), HasValGe v a 0 → HasValGe v b 0 →
          HasValGt v (a - b) ((N : ℝ) * ε) → HasValGt v (a ^ s - b ^ s) ((N : ℝ) * ε) := by
        intro s a b ha hb hab
        induction s with
        | zero => simp [hasValGt_zero]
        | succ s ih =>
          have hrew : a ^ (s + 1) - b ^ (s + 1) = (a - b) * a ^ s + b * (a ^ s - b ^ s) := by ring
          rw [hrew]
          have ht1 : HasValGt v ((a - b) * a ^ s) ((N : ℝ) * ε) := by
            have h1 := hasValGt_mul_of_gt_ge v hab (by simpa using CoupledAS.hasValGe_pow v ha s)
            rwa [add_zero] at h1
          have ht2 : HasValGt v (b * (a ^ s - b ^ s)) ((N : ℝ) * ε) := by
            have h2 := hasValGt_mul_of_ge_gt v hb ih
            rwa [zero_add] at h2
          exact hasValGt_add v ht1 ht2
      exact hpow_sub (-q j).toNat _ _ ha_ge hb_ge hinv_gt
  -- Lift coordinate difference to finite product `∏ j ∈ s, A j - ∏ j ∈ s, B j`!
  let A : Fin k → L := fun j => (1 + δ j) ^ (q j)
  let B : Fin k → L := fun j => MvPolynomial.eval δ
    (if 0 ≤ q j then (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (q j).toNat
     else (truncInvPoly (L := L) N j) ^ (-q j).toNat)
  have hprod_diff : ∀ s : Finset (Fin k),
      HasValGe v (∏ j ∈ s, A j) 0 ∧ HasValGe v (∏ j ∈ s, B j) 0 ∧
      HasValGt v ((∏ j ∈ s, A j) - (∏ j ∈ s, B j)) ((N : ℝ) * ε) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, sub_self]
      exact ⟨Or.inr (le_of_eq (addVal_one v).symm), Or.inr (le_of_eq (addVal_one v).symm),
        hasValGt_zero v _⟩
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hc := hcoord a
      refine ⟨by simpa using CoupledAS.hasValGe_mul v hc.1 ih.1,
              by simpa using CoupledAS.hasValGe_mul v hc.2.1 ih.2.1, ?_⟩
      have hrew : A a * ∏ j ∈ s, A j - B a * ∏ j ∈ s, B j =
          (A a - B a) * ∏ j ∈ s, A j + B a * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j) := by ring
      rw [hrew]
      exact hasValGt_add v
        (by simpa using hasValGt_mul_of_gt_ge v hc.2.2 ih.1)
        (by simpa using hasValGt_mul_of_ge_gt v hc.2.1 ih.2.2)
  have hev_prod : MvPolynomial.eval δ (laurentMonomialToPoly (L := L) N q) = ∏ j : Fin k, B j := by
    unfold laurentMonomialToPoly; rw [map_prod]
  rw [hev_prod]
  exact (hprod_diff Finset.univ).2.2

omit [Fact p.Prime] [CharP L p] in
/-- **Uniform Polynomial Approximation on `B°(0, ε)`:** For any finite family of Laurent
polynomials `F` and any `ε > 0`, for sufficiently large truncation `N`, evaluating `F` at
`x₀ * (1 + δ)` agrees modulo `𝔪_L` with evaluating `laurentToPoly x₀ N F` at `δ`! -/
lemma laurentToPoly_eval_approx {k : ℕ} (x₀ : Fin k → L)
    (F : MvLaurent k L) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ δ : Fin k → L, (∀ j : Fin k, HasValGt v (δ j) ε) →
        HasValGt v (mvLaurentEval (fun j => x₀ j * (1 + δ j)) F -
          MvPolynomial.eval δ (laurentToPoly x₀ N F)) 0 := by
  classical
  -- Find lower bound `M ≤ 0` on `addVal v (F.coeff q * ∏ j, x₀ j ^ q j)` over `q ∈ F.coeff.support`.
  let vals : Finset ℝ :=
    insert 0 (F.coeff.support.image fun q => addVal v (F.coeff q * ∏ j : Fin k, x₀ j ^ q j))
  have hne : vals.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  let M : ℝ := vals.min' hne
  have hM_le0 : M ≤ 0 := Finset.min'_le vals 0 (Finset.mem_insert_self 0 _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((-M) / ε + 1)
  have hN₀_ge1 : 1 ≤ N₀ := by
    have : (1 : ℝ) < (N₀ : ℝ) := by
      have : 0 ≤ (-M) / ε := div_nonneg (by linarith) hε.le
      linarith
    exact_mod_cast this.le
  refine ⟨N₀, hN₀_ge1, fun N hN δ hδ => ?_⟩
  unfold mvLaurentEval laurentToPoly Finsupp.sum
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply hasValGt_sum; intro q hq
  rw [map_mul, MvPolynomial.eval_C]
  have hprod_split : ∏ j : Fin k, (x₀ j * (1 + δ j)) ^ q j =
      (∏ j : Fin k, x₀ j ^ q j) * ∏ j : Fin k, (1 + δ j) ^ q j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _
    exact mul_zpow (x₀ j) (1 + δ j) (q j)
  dsimp only
  rw [hprod_split, ← mul_assoc, ← mul_sub]
  have hbase_ge : HasValGe v (F.coeff q * ∏ j : Fin k, x₀ j ^ q j) M :=
    Or.inr (Finset.min'_le vals _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩)))
  have hdiff_gt := eval_laurentMonomialToPoly_sub_hasValGt v (le_trans hN₀_ge1 hN) hε hδ q
  have hm := hasValGt_mul_of_ge_gt v hbase_ge hdiff_gt
  apply hasValGt_mono v _ hm
  have hN_gt : (-M) / ε < (N : ℝ) := by
    have hle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have := (div_lt_iff₀ hε).mp hN_gt
  linarith

omit [Fact p.Prime] [CharP L p] in
private lemma laurentMonomialToPoly_coeffs_ge0 {k : ℕ} (N : ℕ) (q : Fin k → ℤ) :
    ∀ d : Fin k →₀ ℕ, HasValGe v ((laurentMonomialToPoly (L := L) N q).coeff d) 0 := by
  -- Every coefficient of `laurentMonomialToPoly N q` is an integer cast, hence lies in `mvPolyBallSubring v 0`!
  have hmem : laurentMonomialToPoly (L := L) N q ∈ mvPolyBallSubring v (fun _ => 0) := by
    unfold laurentMonomialToPoly
    apply Subring.prod_mem; intro j _
    split_ifs
    · apply Subring.pow_mem
      apply (mvPolyBallSubring v _).add_mem (mvPolyBallSubring v _).one_mem
      intro d; rw [MvPolynomial.coeff_X]
      split_ifs with hd
      · subst hd; simp [mvDotR]; exact Or.inr (le_of_eq (addVal_one v).symm)
      · exact hasValGe_zero v _
    · apply Subring.pow_mem
      unfold truncInvPoly
      apply Subring.sum_mem; intro r _
      apply Subring.pow_mem
      apply (mvPolyBallSubring v _).neg_mem
      intro d; rw [MvPolynomial.coeff_X]
      split_ifs with hd
      · subst hd; simp [mvDotR]; exact Or.inr (le_of_eq (addVal_one v).symm)
      · exact hasValGe_zero v _
  intro d; simpa [mvDotR] using hmem d

omit [Fact p.Prime] [CharP L p] in
/-- Polynomial clearing-denominators identity: if `∀ j, |q j| ≤ D` and `∀ j, m j < N`, then
`(laurentMonomialToPoly N q * ∏ j, (1 + X_j)^D).coeff m = (∏ j, (1 + X_j)^(D + q j).toNat).coeff m`! -/
private lemma laurentMonomialToPoly_mul_PD_coeff {k : ℕ} {D N : ℕ} {q : Fin k → ℤ}
    (hqD : ∀ j : Fin k, (q j).natAbs ≤ D) {m : Fin k →₀ ℕ} (hm : ∀ j : Fin k, m j < N) :
    (laurentMonomialToPoly (L := L) N q *
      ∏ j : Fin k, (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ D).coeff m =
    (∏ j : Fin k, (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (D + q j).toNat).coeff m := by
  classical
  -- Show the difference lies in the span of `{ X_j ^ N | j }`, whose coefficients at `m` vanish!
  have hvanish : ∀ (j : Fin k) (g : MvPolynomial (Fin k) L) (m' : Fin k →₀ ℕ),
      (∀ t : Fin k, m' t < N) → ((MvPolynomial.X j : MvPolynomial (Fin k) L) ^ N * g).coeff m' = 0 := by
    intro j g m' hm'
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero; intro x hx
    have hsum : x.1 + x.2 = m' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hxj : ((MvPolynomial.X j : MvPolynomial (Fin k) L) ^ N).coeff x.1 = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hmj : m' j = x.1 j + x.2 j := by rw [← hsum]; rfl
        have hx1j : x.1 j = N := by rw [← heq, Finsupp.single_eq_same]
        have := hm' j
        omega
      · rfl
    rw [hxj, zero_mul]
  let A : Fin k → MvPolynomial (Fin k) L := fun j =>
    (if 0 ≤ q j then (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (q j).toNat
     else (truncInvPoly (L := L) N j) ^ (-q j).toNat) *
    (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ D
  let B : Fin k → MvPolynomial (Fin k) L := fun j =>
    (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (D + q j).toNat
  have hcoord_div : ∀ j : Fin k, ∃ h : MvPolynomial (Fin k) L,
      A j - B j = (MvPolynomial.X j : MvPolynomial (Fin k) L) ^ N * h := by
    intro j
    dsimp only [A, B]
    split_ifs with hq
    · have hexp : (q j).toNat + D = (D + q j).toNat := by omega
      rw [← pow_add, hexp, sub_self]
      exact ⟨0, by ring⟩
    · set s : ℕ := (-q j).toNat
      have hs_le : s ≤ D := by have := hqD j; omega
      have hrem : (D + q j).toNat = D - s := by omega
      rw [hrem]
      have hD_split : (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ D =
          (1 + MvPolynomial.X j) ^ s * (1 + MvPolynomial.X j) ^ (D - s) := by
        rw [← pow_add, Nat.add_sub_cancel' hs_le]
      rw [hD_split, ← mul_assoc, ← mul_pow, mul_comm (truncInvPoly N j), one_add_X_mul_truncInvPoly]
      have hpow_div : ∀ t : ℕ, ∃ g : MvPolynomial (Fin k) L,
          (1 - (-MvPolynomial.X j : MvPolynomial (Fin k) L) ^ N) ^ t - 1 =
            (MvPolynomial.X j : MvPolynomial (Fin k) L) ^ N * g := by
        intro t; induction t with
        | zero => exact ⟨0, by simp⟩
        | succ t ih =>
          obtain ⟨g, hg⟩ := ih
          refine ⟨g - (-1 : MvPolynomial (Fin k) L) ^ N * (1 - (-MvPolynomial.X j) ^ N) ^ t, ?_⟩
          have hneg : (-MvPolynomial.X j : MvPolynomial (Fin k) L) ^ N =
              (-1 : MvPolynomial (Fin k) L) ^ N * (MvPolynomial.X j) ^ N := by
            rw [← mul_pow]; congr 1; ring
          calc (1 - (-MvPolynomial.X j) ^ N) ^ (t + 1) - 1
              = ((1 - (-MvPolynomial.X j) ^ N) ^ t - 1) -
                  (-MvPolynomial.X j) ^ N * (1 - (-MvPolynomial.X j) ^ N) ^ t := by ring
            _ = (MvPolynomial.X j) ^ N * g -
                  ((-1) ^ N * (MvPolynomial.X j) ^ N) * (1 - (-MvPolynomial.X j) ^ N) ^ t := by
                  rw [hg, hneg]
            _ = (MvPolynomial.X j) ^ N * (g - (-1) ^ N * (1 - (-MvPolynomial.X j) ^ N) ^ t) := by ring
      obtain ⟨g, hg⟩ := hpow_div s
      refine ⟨g * (1 + MvPolynomial.X j) ^ (D - s), ?_⟩
      calc (1 - (-MvPolynomial.X j) ^ N) ^ s * (1 + MvPolynomial.X j) ^ (D - s) -
              (1 + MvPolynomial.X j) ^ (D - s)
          = ((1 - (-MvPolynomial.X j) ^ N) ^ s - 1) * (1 + MvPolynomial.X j) ^ (D - s) := by ring
        _ = (MvPolynomial.X j) ^ N * (g * (1 + MvPolynomial.X j) ^ (D - s)) := by rw [hg]; ring
  have hprod_eq : ∀ (s : Finset (Fin k)) (m' : Fin k →₀ ℕ),
      (∀ t : Fin k, m' t < N) → ((∏ j ∈ s, A j) - (∏ j ∈ s, B j)).coeff m' = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro m' _; simp
    | insert a s ha ih =>
      intro m' hm'
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hrew : A a * ∏ j ∈ s, A j - B a * ∏ j ∈ s, B j =
          (A a - B a) * ∏ j ∈ s, A j + B a * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j) := by ring
      rw [hrew]
      have hadd : ((A a - B a) * ∏ j ∈ s, A j + B a * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j)).coeff m' =
          ((A a - B a) * ∏ j ∈ s, A j).coeff m' + (B a * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j)).coeff m' := by
        simp
      rw [hadd]
      obtain ⟨h, hh⟩ := hcoord_div a
      have ht1 : ((A a - B a) * ∏ j ∈ s, A j).coeff m' = 0 := by
        rw [hh, mul_assoc]; exact hvanish a _ m' hm'
      have ht2 : (B a * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j)).coeff m' = 0 := by
        rw [MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero; intro x hx
        have hsum : x.1 + x.2 = m' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2 : ∀ t : Fin k, x.2 t < N := fun t => by
          have ht : m' t = x.1 t + x.2 t := by rw [← hsum]; rfl
          have := hm' t; omega
        rw [ih x.2 hx2, mul_zero]
      rw [ht1, ht2, add_zero]
  have hprodA : laurentMonomialToPoly (L := L) N q *
      ∏ j : Fin k, (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ D = ∏ j : Fin k, A j := by
    unfold laurentMonomialToPoly; rw [← Finset.prod_mul_distrib]
  have hsub0 := hprod_eq Finset.univ m hm
  rw [← hprodA] at hsub0
  have hcoeff_sub : (laurentMonomialToPoly (L := L) N q *
      ∏ j : Fin k, (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ D - ∏ j : Fin k, B j).coeff m =
      (laurentMonomialToPoly (L := L) N q *
      ∏ j : Fin k, (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ D).coeff m -
      (∏ j : Fin k, B j).coeff m := by simp
  rw [hcoeff_sub] at hsub0
  exact sub_eq_zero.mp hsub0

/-- **Key $p \mid D$ Non-Collapse Lemma for Reduced Laurent Polynomials:**
If `R : MvLaurent k L` is reduced (`mvLaurentAsReduce p R = R`), vanishes at `q = 0`, and
is NOT Laurent-collapsed at `ρ = addVal v ∘ x₀`, then there is a finite degree bound `B_deg`
(depending ONLY on `R`) and `μ < 0` such that for **EVERY** truncation `N ≥ B_deg`,
`laurentToPoly x₀ N R` has a **primitive** monomial `m` with `∀ j, m j < B_deg` whose
`mvAsReduce` coefficient has exact valuation `μ < 0`! -/
lemma laurentToPoly_not_collapsed_of_not_laurentCollapsed [PerfectRing L p]
    {k : ℕ} {x₀ : Fin k → L} (hx₀ : ∀ j : Fin k, x₀ j ≠ 0)
    {R : MvLaurent k L} (hR_red : mvLaurentAsReduce p R = R) (hR0 : R.coeff 0 = 0)
    (hnc : ¬ IsMvLaurentCollapsedAt v p R (fun j => addVal v (x₀ j))) :
    ∃ (B_deg : ℕ) (μ : ℝ), μ < 0 ∧
      ∀ N : ℕ, B_deg ≤ N →
        ∃ m : Fin k →₀ ℕ, m ≠ 0 ∧ (∃ j : Fin k, ¬ (p ∣ m j)) ∧ (∀ j : Fin k, m j < B_deg) ∧
          ¬ HasValGt v ((mvAsReduce p (laurentToPoly x₀ N R)).coeff m) μ := by
  classical
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  let ρ : Fin k → ℝ := fun j => addVal v (x₀ j)
  -- Step 1: Extract the minimum valuation `μ < 0` attained at a primitive `q* ∈ R.coeff.support`!
  unfold IsMvLaurentCollapsedAt at hnc; push Not at hnc
  obtain ⟨q_bad, hq_bad0, hq_bad_prim, hq_bad_notge⟩ := hnc
  rw [hR_red] at hq_bad_notge
  have hsupp_ne : R.coeff.support.Nonempty := by
    refine ⟨q_bad, Finsupp.mem_support_iff.mpr fun h0 => hq_bad_notge (Or.inl h0)⟩
  let valOf : (Fin k → ℤ) → ℝ := fun q => addVal v (R.coeff q * ∏ j : Fin k, x₀ j ^ q j)
  obtain ⟨q_star, hq_star_supp, hq_star_min⟩ := Finset.exists_min_image R.coeff.support valOf hsupp_ne
  set μ : ℝ := valOf q_star
  have hq_star_ne0 : q_star ≠ 0 := fun h0 => (Finsupp.mem_support_iff.mp hq_star_supp) (h0 ▸ hR0)
  have hq_star_prim : ∃ j : Fin k, ¬ ((p : ℤ) ∣ q_star j) := by
    by_contra hall; push Not at hall
    have h0 := mvLaurentAsReduce_coeff_all_dvd p R hq_star_ne0 hall
    rw [hR_red] at h0
    exact (Finsupp.mem_support_iff.mp hq_star_supp) h0
  have hμ_lt0 : μ < 0 := by
    have hbad_ne : R.coeff q_bad ≠ 0 := fun h0 => hq_bad_notge (Or.inl h0)
    have hbad_lt : addVal v (R.coeff q_bad) < -mvLaurentDotR q_bad ρ := by
      by_contra hge; push Not at hge; exact hq_bad_notge (Or.inr hge)
    have hbad_mem : q_bad ∈ R.coeff.support := Finsupp.mem_support_iff.mpr hbad_ne
    have hle := hq_star_min q_bad hbad_mem
    have ⟨hp_ne, hp_val⟩ := addVal_prod_zpow v hx₀ q_bad
    have hval_bad : valOf q_bad = addVal v (R.coeff q_bad) + mvLaurentDotR q_bad ρ := by
      dsimp only [valOf]; rw [addVal_mul v hbad_ne hp_ne, hp_val]
    linarith
  have hall_ge : ∀ q : Fin k → ℤ, HasValGe v (R.coeff q * ∏ j : Fin k, x₀ j ^ q j) μ := by
    intro q
    by_cases hmem : q ∈ R.coeff.support
    · exact Or.inr (hq_star_min q hmem)
    · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]; exact hasValGe_zero v _
  have hstar_ne : R.coeff q_star * ∏ j : Fin k, x₀ j ^ q_star j ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp hq_star_supp) (addVal_prod_zpow v hx₀ q_star).1
  -- Step 2: Choose `D := p * (1 + max |q j|)` so `p ∣ D` and `∀ q ∈ supp, |q j| ≤ D`, and `B_deg := 2 * D + 1`!
  let M_exp : ℕ :=
    (insert 0 (R.coeff.support.biUnion fun q => Finset.univ.image fun j : Fin k => (q j).natAbs)).max'
      ⟨0, Finset.mem_insert_self 0 _⟩
  let M1 : ℕ := M_exp + 1
  let D : ℕ := p * M1
  let B_deg : ℕ := 2 * D + 1
  have hqD : ∀ q ∈ R.coeff.support, ∀ j : Fin k, (q j).natAbs ≤ D := by
    intro q hq j
    have hle_M : (q j).natAbs ≤ M_exp :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨q, hq, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩))
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    dsimp only [D, M1]
    nlinarith
  refine ⟨B_deg, μ, hμ_lt0, fun N hN => ?_⟩
  let Q : MvPolynomial (Fin k) L := laurentToPoly x₀ N R
  -- Every coefficient of `Q` has valuation `≥ μ`!
  have hQ_ge : ∀ d : Fin k →₀ ℕ, HasValGe v (Q.coeff d) μ := by
    intro d; dsimp only [Q, laurentToPoly, Finsupp.sum]
    rw [MvPolynomial.coeff_sum]
    apply hasValGe_sum; intro q _
    rw [MvPolynomial.coeff_C_mul]
    simpa using CoupledAS.hasValGe_mul v (hall_ge q) (laurentMonomialToPoly_coeffs_ge0 v N q d)
  -- Step 3: Prove `∃ m` primitive with `∀ j, m j < B_deg` and `¬ HasValGt v (Q.coeff m) μ` via the `p ∣ D` shift trick!
  have hex_m : ∃ m : Fin k →₀ ℕ, m ≠ 0 ∧ (∃ j : Fin k, ¬ (p ∣ m j)) ∧ (∀ j : Fin k, m j < B_deg) ∧
      ¬ HasValGt v (Q.coeff m) μ := by
    by_contra hall_gt
    push Not at hall_gt
    -- So for every `m` with `∀ j, m j < B_deg` and `∃ j, ¬ (p ∣ m j)` (which implies `m ≠ 0`!), `HasValGt v (Q.coeff m) μ`!
    have hQ_nonp_gt : ∀ m : Fin k →₀ ℕ, (∀ j : Fin k, m j < B_deg) → (∃ j : Fin k, ¬ (p ∣ m j)) →
        HasValGt v (Q.coeff m) μ := by
      intro m hm hprim
      have hm0 : m ≠ 0 := by
        intro h0; subst h0; obtain ⟨j, hj⟩ := hprim; exact hj (dvd_zero _)
      exact hall_gt m hm0 hprim hm
    let P_D : MvPolynomial (Fin k) L := ∏ j : Fin k, (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ D
    -- Because `D = p * M1`, `P_D = ∏ j, (1 + X_j^p)^M1`, so EVERY monomial in `P_D` has ALL coords divisible by `p`
    -- AND all coefficients of `P_D` have valuation `≥ 0`!
    have hPD_pdiv : ∀ b : Fin k →₀ ℕ, P_D.coeff b ≠ 0 → ∀ j : Fin k, p ∣ b j := by
      have hPD_eq : P_D = ∏ j : Fin k, (1 + (MvPolynomial.X j : MvPolynomial (Fin k) L) ^ p) ^ M1 := by
        dsimp only [P_D, D]
        apply Finset.prod_congr rfl; intro j _
        rw [pow_mul, add_pow_char, one_pow]
      have hgen : ∀ (f : MvPolynomial (Fin k) L),
          (∀ b : Fin k →₀ ℕ, f.coeff b ≠ 0 → ∀ j : Fin k, p ∣ b j) →
          ∀ (g : MvPolynomial (Fin k) L),
          (∀ b : Fin k →₀ ℕ, g.coeff b ≠ 0 → ∀ j : Fin k, p ∣ b j) →
          ∀ b : Fin k →₀ ℕ, (f * g).coeff b ≠ 0 → ∀ j : Fin k, p ∣ b j := by
        intro f hf g hg b hb j
        by_contra hnd
        apply hb
        rw [MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero; intro x hx
        have hsum : x.1 + x.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases h1 : f.coeff x.1 = 0
        · rw [h1, zero_mul]
        · by_cases h2 : g.coeff x.2 = 0
          · rw [h2, mul_zero]
          · exfalso; apply hnd
            have hbj : b j = x.1 j + x.2 j := by rw [← hsum]; rfl
            rw [hbj]; exact dvd_add (hf x.1 h1 j) (hg x.2 h2 j)
      have hpow_pdiv : ∀ (f : MvPolynomial (Fin k) L),
          (∀ b, f.coeff b ≠ 0 → ∀ j, p ∣ b j) → ∀ n : ℕ,
          ∀ b, (f ^ n).coeff b ≠ 0 → ∀ j, p ∣ b j := by
        intro f hf n; induction n with
        | zero =>
          intro b hb j
          rw [pow_zero, MvPolynomial.coeff_one] at hb
          split_ifs at hb with h0
          · subst h0; exact dvd_zero _
          · exact (hb rfl).elim
        | succ n ih => rw [pow_succ]; exact hgen _ ih _ hf
      have hprod_pdiv : ∀ (s : Finset (Fin k)) (F : Fin k → MvPolynomial (Fin k) L),
          (∀ a ∈ s, ∀ b, (F a).coeff b ≠ 0 → ∀ j, p ∣ b j) →
          ∀ b, (∏ a ∈ s, F a).coeff b ≠ 0 → ∀ j, p ∣ b j := by
        intro s F hF; induction s using Finset.induction_on with
        | empty =>
          intro b hb j; rw [Finset.prod_empty, MvPolynomial.coeff_one] at hb
          split_ifs at hb with h0
          · subst h0; exact dvd_zero _
          · exact (hb rfl).elim
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact hgen _ (hF a (Finset.mem_insert_self a s)) _
            (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))
      rw [hPD_eq]
      apply hprod_pdiv; intro a _
      apply hpow_pdiv; intro b hb j
      have hc : (1 + (MvPolynomial.X a : MvPolynomial (Fin k) L) ^ p).coeff b =
          (1 : MvPolynomial (Fin k) L).coeff b + ((MvPolynomial.X a : MvPolynomial (Fin k) L) ^ p).coeff b := by
        simp
      rw [hc, MvPolynomial.coeff_one, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hb
      by_cases h0 : 0 = b
      · subst h0; exact dvd_zero _
      · by_cases h1 : Finsupp.single a p = b
        · subst h1
          by_cases hja : j = a
          · subst hja; rw [Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne hja]; exact dvd_zero _
        · simp [h0, h1] at hb
    have hPD_ge0 : ∀ b : Fin k →₀ ℕ, HasValGe v (P_D.coeff b) 0 := by
      have hmem : P_D ∈ mvPolyBallSubring v (fun _ => 0) := by
        dsimp only [P_D]
        apply Subring.prod_mem; intro j _
        apply Subring.pow_mem
        apply (mvPolyBallSubring v _).add_mem (mvPolyBallSubring v _).one_mem
        intro d; rw [MvPolynomial.coeff_X]
        split_ifs with hd
        · subst hd; simp [mvDotR]; exact Or.inr (le_of_eq (addVal_one v).symm)
        · exact hasValGe_zero v _
      intro b; simpa [mvDotR] using hmem b
    let G : MvPolynomial (Fin k) L :=
      R.coeff.sum fun q a => MvPolynomial.C (a * ∏ j : Fin k, x₀ j ^ q j) *
        ∏ j : Fin k, (1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (D + q j).toNat
    -- For every `m` with `∀ j, m j < B_deg`, `(Q * P_D).coeff m = G.coeff m`!
    have hQPD_eq_G : ∀ m : Fin k →₀ ℕ, (∀ j : Fin k, m j < B_deg) → (Q * P_D).coeff m = G.coeff m := by
      intro m hm
      dsimp only [Q, laurentToPoly, G, Finsupp.sum]
      rw [Finset.sum_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      apply Finset.sum_congr rfl; intro q hq
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
      congr 1
      exact laurentMonomialToPoly_mul_PD_coeff (hqD q hq) (fun j => lt_of_lt_of_le (hm j) hN)
    -- Every `m ∈ G.support` satisfies `∀ j, m j < B_deg` (since `D + q j ≤ 2 D < 2 D + 1 = B_deg`)!
    have hG_deg : ∀ m : Fin k →₀ ℕ, G.coeff m ≠ 0 → ∀ j : Fin k, m j < B_deg := by
      intro m hm j
      by_contra hge; push Not at hge
      apply hm
      dsimp only [G, Finsupp.sum]
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero; intro q hq
      rw [MvPolynomial.coeff_C_mul]
      have hzero_prod : (∏ t : Fin k, (1 + MvPolynomial.X t : MvPolynomial (Fin k) L) ^ (D + q t).toNat).coeff m = 0 := by
        have hdeg_le : ∀ (s : Finset (Fin k)) (d : Fin k →₀ ℕ),
            (∏ t ∈ s, (1 + MvPolynomial.X t : MvPolynomial (Fin k) L) ^ (D + q t).toNat).coeff d ≠ 0 →
            d j ≤ if j ∈ s then (D + q j).toNat else 0 := by
          intro s; induction s using Finset.induction_on with
          | empty =>
            intro d hd; rw [Finset.prod_empty, MvPolynomial.coeff_one] at hd
            split_ifs at hd with h0
            · subst h0; simp
            · exact (hd rfl).elim
          | insert a s ha ih =>
            intro d hd; rw [Finset.prod_insert ha, MvPolynomial.coeff_mul] at hd
            have hex : ∃ x ∈ Finset.HasAntidiagonal.antidiagonal d,
                ((1 + MvPolynomial.X a : MvPolynomial (Fin k) L) ^ (D + q a).toNat).coeff x.1 *
                (∏ t ∈ s, (1 + MvPolynomial.X t : MvPolynomial (Fin k) L) ^ (D + q t).toNat).coeff x.2 ≠ 0 := by
              by_contra hall; push Not at hall
              exact hd (Finset.sum_eq_zero hall)
            obtain ⟨x, hx_mem, hx_ne⟩ := hex
            have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx_mem
            have h1_ne : ((1 + MvPolynomial.X a : MvPolynomial (Fin k) L) ^ (D + q a).toNat).coeff x.1 ≠ 0 :=
              left_ne_zero_of_mul hx_ne
            have h2_ne : (∏ t ∈ s, (1 + MvPolynomial.X t : MvPolynomial (Fin k) L) ^ (D + q t).toNat).coeff x.2 ≠ 0 :=
              right_ne_zero_of_mul hx_ne
            have hx2 := ih x.2 h2_ne
            have hx1 : x.1 j ≤ if j = a then (D + q a).toNat else 0 := by
              have hpow_deg : ∀ (n : ℕ) (e : Fin k →₀ ℕ),
                  ((1 + MvPolynomial.X a : MvPolynomial (Fin k) L) ^ n).coeff e ≠ 0 →
                  e j ≤ if j = a then n else 0 := by
                intro n; induction n with
                | zero =>
                  intro e he; rw [pow_zero, MvPolynomial.coeff_one] at he
                  split_ifs at he with h0
                  · subst h0; simp
                  · exact (he rfl).elim
                | succ n ihn =>
                  intro e he; rw [pow_succ, MvPolynomial.coeff_mul] at he
                  have hex' : ∃ y ∈ Finset.HasAntidiagonal.antidiagonal e,
                      ((1 + MvPolynomial.X a : MvPolynomial (Fin k) L) ^ n).coeff y.1 *
                      (1 + MvPolynomial.X a : MvPolynomial (Fin k) L).coeff y.2 ≠ 0 := by
                    by_contra hall; push Not at hall; exact he (Finset.sum_eq_zero hall)
                  obtain ⟨y, hy_mem, hy_ne⟩ := hex'
                  have hysum : y.1 + y.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hy_mem
                  have hy1 := ihn y.1 (left_ne_zero_of_mul hy_ne)
                  have hy2_ne : (1 + MvPolynomial.X a : MvPolynomial (Fin k) L).coeff y.2 ≠ 0 :=
                    right_ne_zero_of_mul hy_ne
                  have hy2 : y.2 j ≤ if j = a then 1 else 0 := by
                    have hc : (1 + MvPolynomial.X a : MvPolynomial (Fin k) L).coeff y.2 =
                        (1 : MvPolynomial (Fin k) L).coeff y.2 + (MvPolynomial.X a : MvPolynomial (Fin k) L).coeff y.2 := by
                      simp
                    rw [hc, MvPolynomial.coeff_one, MvPolynomial.coeff_X] at hy2_ne
                    by_cases h0 : 0 = y.2
                    · rw [← h0]; simp
                    · by_cases h1 : Finsupp.single a 1 = y.2
                      · rw [← h1]
                        by_cases hja : j = a
                        · subst hja; simp
                        · simp [hja, Finsupp.single_eq_of_ne hja]
                      · simp [h0, h1] at hy2_ne
                  have hej : e j = y.1 j + y.2 j := by rw [← hysum]; rfl
                  split_ifs at hy1 hy2 ⊢ <;> omega
              exact hpow_deg _ _ h1_ne
            have hdj : d j = x.1 j + x.2 j := by rw [← hsum]; rfl
            by_cases hja : j = a
            · subst hja; simp [ha] at hx1 hx2 ⊢; omega
            · simp [hja] at hx1 ⊢; omega
        by_contra hne_p
        have hle := hdeg_le Finset.univ m hne_p
        simp only [Finset.mem_univ, ↓reduceIte] at hle
        have hqle := hqD q hq j
        have hbound : (D + q j).toNat ≤ 2 * D := by omega
        omega
      rw [hzero_prod, mul_zero]
    -- Hence for ALL `m : Fin k →₀ ℕ` with `∃ j, ¬ (p ∣ m j)`, `HasValGt v (G.coeff m) μ`!
    have hG_nonp_gt : ∀ m : Fin k →₀ ℕ, (∃ j : Fin k, ¬ (p ∣ m j)) → HasValGt v (G.coeff m) μ := by
      intro m hprim
      by_cases hm_lt : ∀ j : Fin k, m j < B_deg
      · rw [← hQPD_eq_G m hm_lt, MvPolynomial.coeff_mul]
        apply hasValGt_sum; intro x hx
        have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases hb0 : P_D.coeff x.2 = 0
        · rw [hb0, mul_zero]; exact hasValGt_zero v _
        · have hx2_pdiv := hPD_pdiv x.2 hb0
          have hx1_lt : ∀ j : Fin k, x.1 j < B_deg := fun j => by
            have : m j = x.1 j + x.2 j := by rw [← hsum]; rfl
            have := hm_lt j; omega
          have hx1_prim : ∃ j : Fin k, ¬ (p ∣ x.1 j) := by
            obtain ⟨j, hj⟩ := hprim
            refine ⟨j, fun hd => hj ?_⟩
            have : m j = x.1 j + x.2 j := by rw [← hsum]; rfl
            rw [this]; exact dvd_add hd (hx2_pdiv j)
          simpa using hasValGt_mul_of_gt_ge v (hQ_nonp_gt x.1 hx1_lt hx1_prim) (hPD_ge0 x.2)
      · push Not at hm_lt
        obtain ⟨j, hj⟩ := hm_lt
        have h0 : G.coeff m = 0 := by
          by_contra hne; exact (not_lt.mpr hj) (hG_deg m hne j)
        rw [h0]; exact hasValGt_zero v _
    -- Step 4: Shift `G` by `-1` (`mvShiftPoly G (fun _ => -1)`)!
    -- On the one hand, `mvShiftPoly G (-1)` evaluates at `d* := fun j => (D + q_star j).toNat` to `R.coeff q_star * x₀^{q_star}`!
    let d_star : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (D + q_star j).toNat
    have hd_star_prim : ∃ j : Fin k, ¬ (p ∣ d_star j) := by
      obtain ⟨j, hj⟩ := hq_star_prim
      refine ⟨j, fun hd => hj ?_⟩
      have hds : d_star j = (D + q_star j).toNat := by simp [d_star]
      have hnonneg : 0 ≤ (D : ℤ) + q_star j := by have := hqD q_star hq_star_supp j; omega
      have hcast : ((d_star j : ℕ) : ℤ) = (D : ℤ) + q_star j := by rw [hds]; exact Int.toNat_of_nonneg hnonneg
      have hd_int : (p : ℤ) ∣ (D : ℤ) + q_star j := by
        rw [← hcast]; exact_mod_cast hd
      have hD_dvd : (p : ℤ) ∣ (D : ℤ) := ⟨(M1 : ℤ), by dsimp only [D]; push_cast; ring⟩
      have hsub := dvd_sub hd_int hD_dvd
      simpa using hsub
    -- Compute `(mvShiftPoly G (-1)).coeff d_star` directly from definition of `G`!
    have hshift_G_eq : mvShiftPoly G (fun _ => -1) =
        R.coeff.sum fun q a =>
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (D + q j).toNat)
            (a * ∏ j : Fin k, x₀ j ^ q j) := by
      dsimp only [G, mvShiftPoly, Finsupp.sum]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [map_mul, map_prod]
      have hC : mvShiftPolyHom (fun _ : Fin k => (-1 : L)) (MvPolynomial.C (R.coeff q * ∏ j : Fin k, x₀ j ^ q j)) =
          MvPolynomial.C (R.coeff q * ∏ j : Fin k, x₀ j ^ q j) := MvPolynomial.eval₂Hom_C _ _ _
      rw [hC]
      have hprod_X : ∏ j : Fin k, mvShiftPolyHom (fun _ : Fin k => (-1 : L))
          ((1 + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (D + q j).toNat) =
          ∏ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) L) ^ (D + q j).toNat := by
        apply Finset.prod_congr rfl; intro j _
        rw [map_pow, map_add, map_one]
        unfold mvShiftPolyHom; rw [MvPolynomial.eval₂Hom_X']
        congr 1; simp
      rw [hprod_X]
      rw [MvPolynomial.monomial_eq]
      congr 1
      unfold Finsupp.prod
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      · intro j _ hj; dsimp only; rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    have hshift_G_coeff : (mvShiftPoly G (fun _ => -1)).coeff d_star =
        R.coeff q_star * ∏ j : Fin k, x₀ j ^ q_star j := by
      rw [hshift_G_eq]
      unfold Finsupp.sum
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single q_star]
      · simp [d_star]
      · intro q hq hq_ne
        rw [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso; apply hq_ne; ext j
          have hj : ((D : ℤ) + q j).toNat = ((D : ℤ) + q_star j).toNat := by
            have := congrArg (fun f : Fin k →₀ ℕ => f j) heq
            simpa [d_star] using this
          have h1 : 0 ≤ (D : ℤ) + q j := by have := hqD q hq j; omega
          have h2 : 0 ≤ (D : ℤ) + q_star j := by have := hqD q_star hq_star_supp j; omega
          omega
        · rfl
      · intro h; exact (h hq_star_supp).elim
    -- On the other hand, split `G = ∑_{m ∈ G.support} monomial m (G.coeff m)`:
    -- - if `∀ j, p ∣ m j`, shifting `monomial m c` by `-1` yields `c * ∏ j, (X_j^p - 1)^{m j / p}`,
    --   whose coefficient at `d_star` is `0` (since `∃ j, ¬ (p ∣ d_star j)`)!
    -- - if `∃ j, ¬ (p ∣ m j)`, `HasValGt v (G.coeff m) μ`, so shifting by `-1` keeps `HasValGt v _ μ`!
    have hshift_G_gt : HasValGt v ((mvShiftPoly G (fun _ => -1)).coeff d_star) μ := by
      conv_lhs => rw [G.as_sum]
      unfold mvShiftPoly
      rw [map_sum, MvPolynomial.coeff_sum]
      apply hasValGt_sum; intro m _
      by_cases hmp : ∀ j : Fin k, p ∣ m j
      · -- Shift of a `p`-divisible monomial has `coeff d_star = 0`!
        have hzero : (mvShiftPolyHom (fun _ : Fin k => (-1 : L)) (MvPolynomial.monomial m (G.coeff m))).coeff d_star = 0 := by
          unfold mvShiftPolyHom; rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul]
          have hprod_pdiv : ∀ (s : Finset (Fin k)) (d : Fin k →₀ ℕ),
              (∏ j ∈ s, (MvPolynomial.C (-1 : L) + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ m j).coeff d ≠ 0 →
              ∀ t : Fin k, p ∣ d t := by
            intro s; induction s using Finset.induction_on with
            | empty =>
              intro d hd t; rw [Finset.prod_empty, MvPolynomial.coeff_one] at hd
              split_ifs at hd with h0
              · subst h0; exact dvd_zero _
              · exact (hd rfl).elim
            | insert a s ha ih =>
              intro d hd t; rw [Finset.prod_insert ha, MvPolynomial.coeff_mul] at hd
              by_contra hnd; apply hd
              apply Finset.sum_eq_zero; intro x hx
              have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
              by_cases h2 : (∏ j ∈ s, (MvPolynomial.C (-1 : L) + MvPolynomial.X j) ^ m j).coeff x.2 = 0
              · rw [h2, mul_zero]
              · have hx2 := ih x.2 h2 t
                by_cases h1 : ((MvPolynomial.C (-1 : L) + MvPolynomial.X a) ^ m a).coeff x.1 = 0
                · rw [h1, zero_mul]
                · exfalso; apply hnd
                  obtain ⟨r, hr⟩ := hmp a
                  have hrew_p : (MvPolynomial.C (-1 : L) + MvPolynomial.X a : MvPolynomial (Fin k) L) ^ m a =
                      (MvPolynomial.C ((-1 : L) ^ p) + (MvPolynomial.X a : MvPolynomial (Fin k) L) ^ p) ^ r := by
                    rw [hr, pow_mul, add_pow_char, map_pow]
                  rw [hrew_p] at h1
                  have hpow_p : ∀ (n : ℕ) (e : Fin k →₀ ℕ),
                      ((MvPolynomial.C ((-1 : L) ^ p) + (MvPolynomial.X a : MvPolynomial (Fin k) L) ^ p) ^ n).coeff e ≠ 0 →
                      p ∣ e t := by
                    intro n; induction n with
                    | zero =>
                      intro e he; rw [pow_zero, MvPolynomial.coeff_one] at he
                      split_ifs at he with h0
                      · subst h0; exact dvd_zero _
                      · exact (he rfl).elim
                    | succ n ihn =>
                      intro e he; rw [pow_succ, MvPolynomial.coeff_mul] at he
                      by_contra hnd'; apply he
                      apply Finset.sum_eq_zero; intro y hy
                      have hysum : y.1 + y.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
                      by_cases hy1 : ((MvPolynomial.C ((-1 : L) ^ p) + (MvPolynomial.X a) ^ p) ^ n).coeff y.1 = 0
                      · rw [hy1, zero_mul]
                      · by_cases hy2 : (MvPolynomial.C ((-1 : L) ^ p) + (MvPolynomial.X a : MvPolynomial (Fin k) L) ^ p).coeff y.2 = 0
                        · rw [hy2, mul_zero]
                        · exfalso; apply hnd'
                          have hp1 := ihn y.1 hy1
                          have hp2 : p ∣ y.2 t := by
                            have hc : (MvPolynomial.C ((-1 : L) ^ p) + (MvPolynomial.X a : MvPolynomial (Fin k) L) ^ p).coeff y.2 =
                                (MvPolynomial.C ((-1 : L) ^ p) : MvPolynomial (Fin k) L).coeff y.2 +
                                ((MvPolynomial.X a : MvPolynomial (Fin k) L) ^ p).coeff y.2 := by simp
                            rw [hc, MvPolynomial.coeff_C, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hy2
                            by_cases h0 : 0 = y.2
                            · rw [← h0]; exact dvd_zero _
                            · by_cases hsp : Finsupp.single a p = y.2
                              · rw [← hsp]
                                by_cases hta : t = a
                                · subst hta; rw [Finsupp.single_eq_same]
                                · rw [Finsupp.single_eq_of_ne hta]; exact dvd_zero _
                              · simp [h0, hsp] at hy2
                          have het : e t = y.1 t + y.2 t := by rw [← hysum]; rfl
                          rw [het]; exact dvd_add hp1 hp2
                  have hdt : d t = x.1 t + x.2 t := by rw [← hsum]; rfl
                  rw [hdt]; exact dvd_add (hpow_p r x.1 h1) hx2
          have hprod_eq : m.prod (fun j e => (MvPolynomial.C (-1 : L) + MvPolynomial.X j) ^ e) =
              ∏ j : Fin k, (MvPolynomial.C (-1 : L) + MvPolynomial.X j) ^ m j := by
            unfold Finsupp.prod
            exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
              dsimp only; rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
          rw [hprod_eq]
          have hc0 : (∏ j : Fin k, (MvPolynomial.C (-1 : L) + MvPolynomial.X j) ^ m j).coeff d_star = 0 := by
            by_contra hne
            obtain ⟨t, ht⟩ := hd_star_prim
            exact ht (hprod_pdiv Finset.univ d_star hne t)
          rw [hc0, mul_zero]
        rw [hzero]; exact hasValGt_zero v _
      · push Not at hmp
        have hGm_gt : HasValGt v (G.coeff m) μ := hG_nonp_gt m hmp
        unfold mvShiftPolyHom; rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul]
        -- All coefficients of `m.prod (fun j e => (C (-1) + X j)^e)` have valuation `≥ 0`!
        have hmem_ball : m.prod (fun j e => (MvPolynomial.C (-1 : L) + MvPolynomial.X j : MvPolynomial (Fin k) L) ^ e) ∈
            mvPolyBallSubring v (fun _ => 0) := by
          unfold Finsupp.prod
          apply Subring.prod_mem; intro j _
          apply Subring.pow_mem
          apply (mvPolyBallSubring v _).add_mem
          · intro d; rw [MvPolynomial.coeff_C]
            split_ifs with hd
            · subst hd; simp [mvDotR]; exact CoupledAS.hasValGe_neg v (Or.inr (le_of_eq (addVal_one v).symm))
            · exact hasValGe_zero v _
          · intro d; rw [MvPolynomial.coeff_X]
            split_ifs with hd
            · subst hd; simp [mvDotR]; exact Or.inr (le_of_eq (addVal_one v).symm)
            · exact hasValGe_zero v _
        have hc_ge0 : HasValGe v ((m.prod fun j e => (MvPolynomial.C (-1 : L) + MvPolynomial.X j) ^ e).coeff d_star) 0 := by
          simpa [mvDotR] using hmem_ball d_star
        simpa using hasValGt_mul_of_gt_ge v hGm_gt hc_ge0
    -- Contradiction: `hshift_G_coeff` says this equals `R.coeff q_star * x₀^{q_star}` of exact val `μ`!
    rw [hshift_G_coeff] at hshift_G_gt
    rcases hshift_G_gt with h0 | hgt
    · exact hstar_ne h0
    · dsimp only [μ, valOf] at hgt; linarith
  -- Step 5: Because `μ < 0`, for the primitive `m` with `¬ HasValGt v (Q.coeff m) μ`,
  -- EVERY `e ≥ 1` term `frobInv p e (Q.coeff (p^e • m))` has valuation `≥ μ / p > μ`!
  -- Therefore `(mvAsReduce p Q).coeff m` STILL satisfies `¬ HasValGt v _ μ`!
  obtain ⟨m, hm0, hm_prim, hm_lt, hm_notgt⟩ := hex_m
  refine ⟨m, hm0, hm_prim, hm_lt, ?_⟩
  have hQm_ne : Q.coeff m ≠ 0 := fun h0 => hm_notgt (Or.inl h0)
  have hQm_val : addVal v (Q.coeff m) = μ := by
    have hle : addVal v (Q.coeff m) ≤ μ := by
      by_contra hgt; push Not at hgt; exact hm_notgt (Or.inr hgt)
    have hge : μ ≤ addVal v (Q.coeff m) := (hQ_ge m).resolve_left hQm_ne
    linarith
  have hm_supp : m ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQm_ne
  rw [mvAsReduce_coeff, ← Finset.add_sum_erase Q.support _ hm_supp]
  have hm_split : mvSplitP p m = (0, m) := mvSplitP_of_prim p hm_prim
  rw [hm_split]
  simp only [↓reduceIte, frobInv_zero]
  -- Every term `d ∈ Q.support.erase m` with `(mvSplitP p d).2 = m` has `(mvSplitP p d).1 ≥ 1`,
  -- so `HasValGt v (frobInv p e (Q.coeff d)) μ`!
  have htail_gt : HasValGt v (∑ d ∈ Q.support.erase m,
      if (mvSplitP p d).2 = m then frobInv p (mvSplitP p d).1 (Q.coeff d) else 0) μ := by
    apply hasValGt_sum; intro d hd
    have hdm : d ≠ m := (Finset.mem_erase.mp hd).1
    split_ifs with heq
    · have he_pos : 1 ≤ (mvSplitP p d).1 := by
        by_contra h0; push Not at h0
        have he0 : (mvSplitP p d).1 = 0 := by omega
        have hspec := mvSplitP_spec_eq p d
        rw [he0, heq, pow_zero, one_smul] at hspec
        exact hdm hspec
      have hfi := hasValGe_frobInv v p (mvSplitP p d).1 (hQ_ge d)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hpow_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ (mvSplitP p d).1 := by
        calc (2 : ℝ) ≤ (p : ℝ) ^ 1 := by simpa using hp2
          _ ≤ (p : ℝ) ^ (mvSplitP p d).1 := pow_le_pow_right₀ (by linarith) he_pos
      have hstrict : μ < μ / (p : ℝ) ^ (mvSplitP p d).1 := by
        rw [lt_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) ^ (mvSplitP p d).1)]
        nlinarith
      rcases hfi with h0 | hge
      · exact Or.inl h0
      · exact Or.inr (lt_of_lt_of_le hstrict hge)
    · exact hasValGt_zero v _
  have hadd := addVal_add_eq_of_hasValGt v hQm_ne (by rw [hQm_val]; exact htail_gt)
  intro hbad
  rcases hbad with h0 | hgt
  · exact hadd.1 h0
  · linarith [hadd.2]

/-- **THEOREM 3A (Exact Multivariable Laurent Shell $W_1$ Theorem):**
Over ANY perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation, for EVERY $k, m \in \mathbb{N}$, EVERY multivariable Laurent tuple
$F : \mathrm{Fin}\,m \to L[X_1^{\pm 1}, \dots, X_k^{\pm 1}]$, EVERY basepoint
$\mathbf{x}_0 \in (L^\times)^k$ with valuation vector $\boldsymbol{\rho} = v(\mathbf{x}_0)$, and
EVERY target $\boldsymbol{\alpha} \in L^m$:
the joint $W_1$-image of $(F_1, \dots, F_m)$ on the valuation ball
$B^\circ(\mathbf{x}_0, \boldsymbol{\rho}) = \{\mathbf{x} \in L^k : \forall j, v(x_j - x_{0,j}) > v(x_{0,j})\} \subseteq (L^\times)^k$
is **EXACTLY** the single affine $\mathbb{F}_p$-subspace cut out by `mvLaurentCollapsedSubspace v p F ρ`! -/
theorem exact_mvLaurent_shell_W1_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {k m : ℕ} (F : Fin m → MvLaurent k L)
    {x₀ : Fin k → L} (hx₀ : ∀ j : Fin k, x₀ j ≠ 0)
    (α : Fin m → L) :
    let ρ : Fin k → ℝ := fun j => addVal v (x₀ j)
    (∃ x : Fin k → L, (∀ j : Fin k, HasValGt v (x j - x₀ j) (ρ j)) ∧
      ∀ i : Fin m, ASEq p (mvLaurentEval x (F i)) (α i)) ↔
    (∀ c ∈ mvLaurentCollapsedSubspace v p F ρ,
      ASEq p (∑ i : Fin m, zcast p (c i) * mvLaurentEval x₀ (F i))
             (∑ i : Fin m, zcast p (c i) * α i)) := by
  classical
  have : CharP (MvLaurent k L) p := charP_mvLaurent p k
  intro ρ
  have hcomb_eval : ∀ (x : Fin k → L) (c : Fin m → ZMod p),
      mvLaurentEval x (mvLaurentLinComb p F c) =
        ∑ i : Fin m, zcast p (c i) * mvLaurentEval x (F i) := by
    intro x c; unfold mvLaurentLinComb
    rw [mvLaurentEval_sum]
    apply Finset.sum_congr rfl; intro i _
    have hmul : ∀ G : MvLaurent k L,
        mvLaurentEval x (AddMonoidAlgebra.single (0 : Fin k → ℤ) (zcast p (c i)) * G) =
        zcast p (c i) * mvLaurentEval x G := by
      intro G
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single G]
      conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single G]
      unfold Finsupp.sum
      rw [Finset.mul_sum, mvLaurentEval_sum, mvLaurentEval_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentEval_single, mvLaurentEval_single, mul_assoc]
    exact hmul (F i)
  constructor
  · rintro ⟨x, hx_ball, hsol⟩ c hc
    have hx_ne : ∀ j : Fin k, x j ≠ 0 := fun j => by
      have hrew : x j = x₀ j + (x j - x₀ j) := by ring
      have ⟨hne, _⟩ := addVal_add_eq_of_hasValGt v (hx₀ j) (hx_ball j)
      rwa [← hrew] at hne
    -- `mvLaurentLinComb F c - mvLaurentAsReduce (mvLaurentLinComb F c) = wp U`
    set G := mvLaurentLinComb p F c
    set R := mvLaurentAsReduce p G
    have hwp_G := wp_mvLaurentAsReduceU p G
    have hGx_Rx : ASEq p (mvLaurentEval x G) (mvLaurentEval x R) := by
      refine ⟨mvLaurentEval x (mvLaurentAsReduceU p G), ?_⟩
      rw [← mvLaurentEval_wp p hx_ne, hwp_G, mvLaurentEval_sub]
    have hGx0_Rx0 : ASEq p (mvLaurentEval x₀ G) (mvLaurentEval x₀ R) := by
      refine ⟨mvLaurentEval x₀ (mvLaurentAsReduceU p G), ?_⟩
      rw [← mvLaurentEval_wp p hx₀, hwp_G, mvLaurentEval_sub]
    -- Show `mvLaurentEval x R - mvLaurentEval x₀ R ∈ 𝔪_L ⊆ wp(L)`!
    have hRx_Rx0 : HasValGt v (mvLaurentEval x R - mvLaurentEval x₀ R) 0 := by
      unfold mvLaurentEval Finsupp.sum
      rw [← Finset.sum_sub_distrib]
      apply hasValGt_sum; intro q hq
      rw [← mul_sub]
      by_cases hq0 : q = 0
      · subst hq0; simp [hasValGt_zero]
      · have hq_prim : ∃ j : Fin k, ¬ ((p : ℤ) ∣ q j) := by
          by_contra hall; push Not at hall
          have h0 := mvLaurentAsReduce_coeff_all_dvd p G hq0 hall
          exact (Finsupp.mem_support_iff.mp hq) h0
        have hcol_q : HasValGe v (R.coeff q) (-mvLaurentDotR q ρ) := hc q hq0 hq_prim
        -- Factor `x j = x₀ j * (1 + δ j)` where `δ j := (x j - x₀ j) / x₀ j ∈ 𝔪_L`!
        let δ : Fin k → L := fun j => (x j - x₀ j) / x₀ j
        have hδ_gt : ∀ j : Fin k, HasValGt v (δ j) 0 := fun j => by
          dsimp only [δ]
          by_cases h0 : x j - x₀ j = 0
          · rw [h0, zero_div]; exact hasValGt_zero v _
          · right
            have hgt := (hx_ball j).resolve_left h0
            rw [addVal_div_eq v h0 (hx₀ j)]; linarith
        have hx_prod : (∏ j : Fin k, x j ^ q j) - (∏ j : Fin k, x₀ j ^ q j) =
            (∏ j : Fin k, x₀ j ^ q j) * ((∏ j : Fin k, (1 + δ j) ^ q j) - 1) := by
          have hxj : ∀ j : Fin k, x j = x₀ j * (1 + δ j) := fun j => by
            dsimp only [δ]; field_simp [hx₀ j]; ring
          have h1 : ∏ j : Fin k, x j ^ q j = (∏ j : Fin k, x₀ j ^ q j) * ∏ j : Fin k, (1 + δ j) ^ q j := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro j _
            rw [hxj j, mul_zpow]
          rw [h1]; ring
        rw [hx_prod, ← mul_assoc]
        have ⟨hp_ne, hp_val⟩ := addVal_prod_zpow v hx₀ q
        have hbase_ge0 : HasValGe v (R.coeff q * ∏ j : Fin k, x₀ j ^ q j) 0 := by
          have hm := CoupledAS.hasValGe_mul v hcol_q (Or.inr (le_of_eq hp_val.symm))
          simpa [ρ] using hm
        -- Every `(1 + δ j) ^ q j - 1 ∈ 𝔪_L`!
        have hunit_gt : HasValGt v ((∏ j : Fin k, (1 + δ j) ^ q j) - 1) 0 := by
          -- Use `eval_laurentMonomialToPoly_sub_hasValGt` at `N = 1`? Or 6-line induction!
          have h1_coord : ∀ j : Fin k, HasValGe v ((1 + δ j) ^ q j) 0 ∧
              HasValGt v ((1 + δ j) ^ q j - 1) 0 := by
            intro j
            have h1d_ne : 1 + δ j ≠ 0 :=
              (addVal_add_eq_of_hasValGt v one_ne_zero (by rw [addVal_one]; exact hδ_gt j)).1
            have h1d_val : addVal v (1 + δ j) = 0 := by
              have h := (addVal_add_eq_of_hasValGt v one_ne_zero (by rw [addVal_one]; exact hδ_gt j)).2
              rwa [addVal_one] at h
            have hge : HasValGe v ((1 + δ j) ^ q j) 0 :=
              Or.inr (by rw [addVal_zpow_eq v h1d_ne, h1d_val, mul_zero])
            refine ⟨hge, ?_⟩
            have hnat : ∀ (n : ℕ) (u : L), HasValGt v (u - 1) 0 → HasValGt v (u ^ n - 1) 0 := by
              intro n u hu; induction n with
              | zero => simp [hasValGt_zero]
              | succ n ih =>
                have hrew : u ^ (n + 1) - 1 = (u - 1) * u ^ n + (u ^ n - 1) := by ring
                have hu_ge : HasValGe v u 0 := by
                  have : u = 1 + (u - 1) := by ring
                  rw [this]
                  exact CoupledAS.hasValGe_add v (Or.inr (le_of_eq (addVal_one v).symm))
                    (hasValGt_imp_hasValGe v hu)
                rw [hrew]
                exact hasValGt_add v (by simpa using hasValGt_mul_of_gt_ge v hu (by simpa using CoupledAS.hasValGe_pow v hu_ge n)) ih
            cases hqj : q j with
            | ofNat n =>
              change HasValGt v ((1 + δ j) ^ (n : ℤ) - 1) 0
              rw [zpow_natCast]
              exact hnat n (1 + δ j) (by simpa using hδ_gt j)
            | negSucc n =>
              rw [zpow_negSucc, ← inv_pow]
              have hinv_sub : (1 + δ j)⁻¹ - 1 = -(1 + δ j)⁻¹ * δ j := by
                field_simp [h1d_ne]; ring
              have hinv_gt : HasValGt v ((1 + δ j)⁻¹ - 1) 0 := by
                rw [hinv_sub]
                have hinv_ge : HasValGe v (-(1 + δ j)⁻¹) 0 :=
                  CoupledAS.hasValGe_neg v (Or.inr (by rw [CoupledAS.addVal_inv v h1d_ne, h1d_val, neg_zero]))
                simpa using hasValGt_mul_of_ge_gt v hinv_ge (hδ_gt j)
              exact hnat (n + 1) (1 + δ j)⁻¹ hinv_gt
          have hprod_1 : ∀ s : Finset (Fin k),
              HasValGe v (∏ j ∈ s, (1 + δ j) ^ q j) 0 ∧
              HasValGt v ((∏ j ∈ s, (1 + δ j) ^ q j) - 1) 0 := by
            intro s; induction s using Finset.induction_on with
            | empty => exact ⟨Or.inr (le_of_eq (addVal_one v).symm), by simp [hasValGt_zero]⟩
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have hca := h1_coord a
              refine ⟨by simpa using CoupledAS.hasValGe_mul v hca.1 ih.1, ?_⟩
              have hrew : (1 + δ a) ^ q a * ∏ j ∈ s, (1 + δ j) ^ q j - 1 =
                  ((1 + δ a) ^ q a - 1) * ∏ j ∈ s, (1 + δ j) ^ q j +
                  ((∏ j ∈ s, (1 + δ j) ^ q j) - 1) := by ring
              rw [hrew]
              exact hasValGt_add v (by simpa using hasValGt_mul_of_gt_ge v hca.2 ih.1) ih.2
          exact (hprod_1 Finset.univ).2
        simpa using hasValGt_mul_of_ge_gt v hbase_ge0 hunit_gt
    have hRx_eq : ASEq p (mvLaurentEval x R) (mvLaurentEval x₀ R) :=
      hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hRx_Rx0)
    have hG_eq : ASEq p (mvLaurentEval x₀ G) (mvLaurentEval x G) :=
      asEq_trans p hGx0_Rx0 (asEq_trans p (asEq_symm p hRx_eq) (asEq_symm p hGx_Rx))
    rw [hcomb_eval x₀ c, hcomb_eval x c] at hG_eq
    exact asEq_trans p hG_eq (asEq_sum p Finset.univ _ _ fun i _ => asEq_zcast_mul p (c i) (hsol i))
  · intro haff
    -- Trivial case: if `L = wp(L)`, `x := x₀` solves everything immediately!
    by_cases hTriv : ∀ u : L, InWP p u
    · refine ⟨x₀, fun j => by rw [sub_self]; exact hasValGt_zero v _, fun i => hTriv _⟩
    push Not at hTriv
    obtain ⟨α₀, hα₀⟩ := hTriv
    -- Non-trivial case: `α₀ ∉ wp(L)`.
    -- For each `c ∉ V_Lau(F, ρ)`, strip constant term from `mvLaurentAsReduce (mvLaurentLinComb F c)`
    -- and get `(B_deg c, μ c)` from `laurentToPoly_not_collapsed_of_not_laurentCollapsed`!
    let badC : Finset (Fin m → ZMod p) :=
      Finset.univ.filter fun c => c ∉ mvLaurentCollapsedSubspace v p F ρ
    let R_of : (Fin m → ZMod p) → MvLaurent k L := fun c =>
      mvLaurentAsReduce p (mvLaurentLinComb p F c) -
        AddMonoidAlgebra.single 0 ((mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff 0)
    have hR_spec : ∀ c ∈ badC,
        mvLaurentAsReduce p (R_of c) = R_of c ∧ (R_of c).coeff 0 = 0 ∧
        ¬ IsMvLaurentCollapsedAt v p (R_of c) ρ := by
      intro c hc
      have hnc : ¬ IsMvLaurentCollapsedAt v p (mvLaurentLinComb p F c) ρ := (Finset.mem_filter.mp hc).2
      set R0 := mvLaurentAsReduce p (mvLaurentLinComb p F c)
      have hR0_red : mvLaurentAsReduce p R0 = R0 := mvLaurentAsReduce_idempotent p _
      have hC_red : mvLaurentAsReduce p (AddMonoidAlgebra.single (0 : Fin k → ℤ) (R0.coeff 0)) =
          AddMonoidAlgebra.single 0 (R0.coeff 0) := by
        unfold mvLaurentAsReduce
        rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
        rw [mvIntSplitP_zero, frobInv_zero]
      have hR_red : mvLaurentAsReduce p (R_of c) = R_of c := by
        dsimp only [R_of]
        have hsub : R0 - AddMonoidAlgebra.single 0 (R0.coeff 0) =
            R0 + AddMonoidAlgebra.single 0 (-R0.coeff 0) := by
          rw [AddMonoidAlgebra.single_neg]; abel
        rw [hsub, mvLaurentAsReduce_add, hR0_red]
        congr 1
        unfold mvLaurentAsReduce
        rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
        rw [mvIntSplitP_zero, frobInv_zero]
      have hR_zero : (R_of c).coeff 0 = 0 := by
        dsimp only [R_of]
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, sub_self]
      have hR_nc : ¬ IsMvLaurentCollapsedAt v p (R_of c) ρ := by
        intro hcol; apply hnc; intro q hq hprim
        have h1 := hcol q hq hprim
        rw [hR_red] at h1
        have hc_eq : (R_of c).coeff q = R0.coeff q := by
          dsimp only [R_of]
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hq, sub_zero]
        rwa [hc_eq] at h1
      exact ⟨hR_red, hR_zero, hR_nc⟩
    have hex_B : ∀ c : {c // c ∈ badC},
        ∃ (B_deg : ℕ) (μ : ℝ), μ < 0 ∧
          ∀ N : ℕ, B_deg ≤ N →
            ∃ m_idx : Fin k →₀ ℕ, m_idx ≠ 0 ∧ (∃ j : Fin k, ¬ (p ∣ m_idx j)) ∧
              (∀ j : Fin k, m_idx j < B_deg) ∧
              ¬ HasValGt v ((mvAsReduce p (laurentToPoly x₀ N (R_of c.1))).coeff m_idx) μ :=
      fun c => laurentToPoly_not_collapsed_of_not_laurentCollapsed v p hx₀
        (hR_spec c.1 c.2).1 (hR_spec c.1 c.2).2.1 (hR_spec c.1 c.2).2.2
    choose B_of μ_of hμ_neg hB_spec using hex_B
    -- Choose ONE `ε > 0` small enough that for EVERY `c ∈ badC`, `μ_of c + (k * B_of c) * ε < 0`!
    let epsCands : Finset ℝ :=
      insert 1 (badC.attach.image fun c => (-μ_of c) / ((k : ℝ) * (B_of c : ℝ) + 1))
    have heps_ne : epsCands.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let ε : ℝ := epsCands.min' heps_ne / 2
    have hε_pos : 0 < ε := by
      have hmin_pos : 0 < epsCands.min' heps_ne := by
        rw [Finset.lt_min'_iff]; intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact one_pos
        · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy'
          exact div_pos (by linarith [hμ_neg c]) (by positivity)
      dsimp only [ε]; linarith
    -- Choose ONE `N ≥ 1` large enough for BOTH `B_of c ≤ N` AND `laurentToPoly_eval_approx` on all `F i` and `R_of c`!
    choose NF_of hNF1 hNF_spec using fun i : Fin m => laurentToPoly_eval_approx v x₀ (F i) hε_pos
    choose NR_of hNR1 hNR_spec using fun c : {c // c ∈ badC} => laurentToPoly_eval_approx v x₀ (R_of c.1) hε_pos
    let Nset : Finset ℕ :=
      insert 1 ((badC.attach.image B_of) ∪ ((Finset.univ.image NF_of) ∪ (badC.attach.image NR_of)))
    let N : ℕ := Nset.max' ⟨1, Finset.mem_insert_self 1 _⟩
    have hN1 : 1 ≤ N := Finset.le_max' Nset 1 (Finset.mem_insert_self 1 _)
    -- Build the polynomial tuple `T i := laurentToPoly x₀ N (F i)` on `B°(0, (fun _ => ε))`!
    let T : Fin m → MvPolynomial (Fin k) L := fun i => laurentToPoly x₀ N (F i)
    -- Show `mvCollapsedSubspace v p T (fun _ => ε) ≤ mvLaurentCollapsedSubspace v p F ρ`!
    have hsub_le : mvCollapsedSubspace v p T (fun _ => ε) ≤ mvLaurentCollapsedSubspace v p F ρ := by
      intro c hc_T
      by_contra hnot_F
      have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot_F⟩
      let cs : {c // c ∈ badC} := ⟨c, hc_bad⟩
      have hBN : B_of cs ≤ N := Finset.le_max' Nset _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cs, Finset.mem_attach _ _, rfl⟩)))
      obtain ⟨m_idx, hm0, hm_prim, hm_lt, hm_notgt⟩ := hB_spec cs N hBN
      -- Show `Q_c := laurentToPoly x₀ N (R_of c)` is NOT collapsed at `(fun _ => ε)`!
      let Q_c : MvPolynomial (Fin k) L := laurentToPoly x₀ N (R_of c)
      have hQ_nc : ¬ IsMvCollapsedAt v p Q_c (fun _ => ε) := by
        intro hQ_col
        have hge := hQ_col m_idx hm0 hm_prim
        have hdot_lt : mvDotR m_idx (fun _ => ε) < -μ_of cs := by
          have hsum_le : ∑ j : Fin k, (m_idx j : ℝ) ≤ (k : ℝ) * (B_of cs : ℝ) := by
            calc ∑ j : Fin k, (m_idx j : ℝ)
                ≤ ∑ _j : Fin k, (B_of cs : ℝ) := Finset.sum_le_sum fun j _ => by exact_mod_cast (hm_lt j).le
              _ = (k : ℝ) * (B_of cs : ℝ) := by simp
          have hdot_eq : mvDotR m_idx (fun _ => ε) = (∑ j : Fin k, (m_idx j : ℝ)) * ε := by
            unfold mvDotR; rw [Finset.sum_mul]
          rw [hdot_eq]
          have hε_le : ε ≤ ((-μ_of cs) / ((k : ℝ) * (B_of cs : ℝ) + 1)) / 2 := by
            have hle := Finset.min'_le epsCands _ (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨cs, Finset.mem_attach _ _, rfl⟩))
            dsimp only [ε]; linarith
          have hpos_den : (0 : ℝ) < (k : ℝ) * (B_of cs : ℝ) + 1 := by positivity
          have hfrac_nonneg : 0 ≤ ((-μ_of cs) / ((k : ℝ) * (B_of cs : ℝ) + 1)) / 2 :=
            div_nonneg (div_nonneg (by linarith [hμ_neg cs]) hpos_den.le) (by norm_num)
          have h1 : (∑ j : Fin k, (m_idx j : ℝ)) * ε ≤
              ((k : ℝ) * (B_of cs : ℝ)) * (((-μ_of cs) / ((k : ℝ) * (B_of cs : ℝ) + 1)) / 2) := by
            have h0 : 0 ≤ ∑ j : Fin k, (m_idx j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
            calc (∑ j : Fin k, (m_idx j : ℝ)) * ε
                ≤ (∑ j : Fin k, (m_idx j : ℝ)) * (((-μ_of cs) / ((k : ℝ) * (B_of cs : ℝ) + 1)) / 2) :=
                  mul_le_mul_of_nonneg_left hε_le h0
              _ ≤ ((k : ℝ) * (B_of cs : ℝ)) * (((-μ_of cs) / ((k : ℝ) * (B_of cs : ℝ) + 1)) / 2) :=
                  mul_le_mul_of_nonneg_right hsum_le hfrac_nonneg
          have h2 : ((k : ℝ) * (B_of cs : ℝ)) * ((-μ_of cs) / ((k : ℝ) * (B_of cs : ℝ) + 1)) < -μ_of cs := by
            rw [mul_div_assoc', div_lt_iff₀ hpos_den]
            nlinarith [hμ_neg cs]
          nlinarith [hμ_neg cs]
        rcases hge with h0 | hval_ge
        · exact hm_notgt (Or.inl h0)
        · exact hm_notgt (Or.inr (by linarith))
      -- By `exact_multivar_W1_polydisk_image` (with `m = 1`!) on `Q_c`, there exists `δ ∈ B°(0, ε)`
      -- with `Q_c(δ) ≡_wp Q_c(0) + α₀`!
      have hQ_surj : ∃ δ : Fin k → L, (∀ j : Fin k, HasValGt v (δ j) ε) ∧
          ASEq p (MvPolynomial.eval δ Q_c) (MvPolynomial.eval 0 Q_c + α₀) := by
        have h1row := (exact_multivar_W1_polydisk_image v p hHensel hNontriv
          (fun _ : Fin 1 => Q_c) 0 (fun _ => ε) (fun _ : Fin 1 => MvPolynomial.eval 0 Q_c + α₀)).mpr
        have hshift0 : (fun _ : Fin 1 => mvShiftPoly Q_c 0) = (fun _ : Fin 1 => Q_c) :=
          funext fun _ => mvShiftPoly_zero_vec Q_c
        rw [hshift0] at h1row
        have htriv_col : ∀ d ∈ mvCollapsedSubspace v p (fun _ : Fin 1 => Q_c) (fun _ => ε), d = 0 := by
          intro d hd; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
          by_contra hd0
          have hd0' : d 0 ≠ 0 := hd0
          have hlc : mvLinComb p (fun _ : Fin 1 => Q_c) d = MvPolynomial.C (zcast p (d 0)) * Q_c := by
            unfold mvLinComb; simp
          have hcol_d : IsMvCollapsedAt v p (MvPolynomial.C (zcast p (d 0)) * Q_c) (fun _ => ε) := by
            rw [← hlc]; exact hd
          have hinv := isMvCollapsedAt_zcast_smul v p (d 0)⁻¹ hcol_d
          have h1 : MvPolynomial.C (zcast p (d 0)⁻¹ : L) * (MvPolynomial.C (zcast p (d 0)) * Q_c) = Q_c := by
            rw [← mul_assoc, ← map_mul]
            have hzc : (zcast p (d 0)⁻¹ : L) * zcast p (d 0) = 1 := by
              unfold zcast; rw [← map_mul, inv_mul_cancel₀ hd0', map_one]
            rw [hzc, map_one, one_mul]
          rw [h1] at hinv
          exact hQ_nc hinv
        obtain ⟨δ, hδ, hsol_δ⟩ := h1row fun d hd => by
          rw [htriv_col d hd]; simp [asEq_refl]
        exact ⟨δ, fun j => by simpa using hδ j, hsol_δ 0⟩
      obtain ⟨δ, hδ, hQ_δ⟩ := hQ_surj
      -- Yet `hc_T` says `mvLinComb p T c` IS collapsed at `ε`, forcing `eval δ (mvLinComb T c) ≡_wp eval 0 (mvLinComb T c)`!
      have hT_eq : ASEq p (MvPolynomial.eval δ (mvLinComb p T c)) (MvPolynomial.eval 0 (mvLinComb p T c)) :=
        mv_eval_isMvCollapsedAt_asEq v p hHensel hc_T hδ
      -- Bridge `eval δ (mvLinComb T c) ≡_wp eval x_δ (mvLaurentLinComb F c) ≡_wp eval x_δ (R_of c) + const ≡_wp Q_c(δ) + const`!
      let x_δ : Fin k → L := fun j => x₀ j * (1 + δ j)
      have hxδ_ne : ∀ j : Fin k, x_δ j ≠ 0 := fun j =>
        mul_ne_zero (hx₀ j) (addVal_add_eq_of_hasValGt v one_ne_zero
          (by rw [addVal_one]; exact hasValGt_mono v hε_pos.le (hδ j))).1
      have hT_F_δ : ASEq p (mvLaurentEval x_δ (mvLaurentLinComb p F c)) (MvPolynomial.eval δ (mvLinComb p T c)) := by
        rw [hcomb_eval x_δ c]
        have hTev : MvPolynomial.eval δ (mvLinComb p T c) =
            ∑ i : Fin m, zcast p (c i) * MvPolynomial.eval δ (T i) := by
          unfold mvLinComb; simp
        rw [hTev]
        apply asEq_sum; intro i _
        apply asEq_zcast_mul
        have hNFi : NF_of i ≤ N := Finset.le_max' Nset _ (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
        exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (hNF_spec i N hNFi δ hδ))
      have hT_F_0 : MvPolynomial.eval 0 (mvLinComb p T c) = mvLaurentEval x₀ (mvLaurentLinComb p F c) := by
        rw [hcomb_eval x₀ c]
        unfold mvLinComb; simp only [map_sum, map_mul, MvPolynomial.eval_C]
        apply Finset.sum_congr rfl; intro i _
        rw [laurentToPoly_eval_zero x₀ hN1 (F i)]
      have hF_R_diff : ∀ y : Fin k → L, (∀ j, y j ≠ 0) →
          ASEq p (mvLaurentEval y (mvLaurentLinComb p F c))
                 (mvLaurentEval y (R_of c) + (mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff 0) := by
        intro y hy
        set G := mvLaurentLinComb p F c
        have hwpG := wp_mvLaurentAsReduceU p G
        have hG_R : G - (R_of c + AddMonoidAlgebra.single 0 ((mvLaurentAsReduce p G).coeff 0)) =
            wp p (mvLaurentAsReduceU p G) := by
          dsimp only [R_of]; rw [hwpG]; abel
        refine ⟨mvLaurentEval y (mvLaurentAsReduceU p G), ?_⟩
        rw [← mvLaurentEval_wp p hy, ← hG_R, mvLaurentEval_sub, mvLaurentEval_add, mvLaurentEval_single]
        simp
      have hNRi : NR_of cs ≤ N := Finset.le_max' Nset _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨cs, Finset.mem_attach _ _, rfl⟩))))
      have hR_Q_δ : ASEq p (mvLaurentEval x_δ (R_of c)) (MvPolynomial.eval δ Q_c) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (hNR_spec cs N hNRi δ hδ))
      have hR_Q_0 : MvPolynomial.eval 0 Q_c = mvLaurentEval x₀ (R_of c) :=
        laurentToPoly_eval_zero x₀ hN1 (R_of c)
      -- Combine: `Q_c(δ) + const ≡_wp F_c(x_δ) ≡_wp T_c(δ) ≡_wp T_c(0) = F_c(x₀) ≡_wp Q_c(0) + const`!
      set c0 := (mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff 0
      have hchain1 : ASEq p (MvPolynomial.eval δ Q_c + c0) (MvPolynomial.eval 0 Q_c + c0) := by
        have s1 : ASEq p (MvPolynomial.eval δ Q_c + c0) (mvLaurentEval x_δ (R_of c) + c0) :=
          asEq_add p (asEq_symm p hR_Q_δ) (asEq_refl p c0)
        have s2 : ASEq p (mvLaurentEval x_δ (R_of c) + c0) (mvLaurentEval x_δ (mvLaurentLinComb p F c)) :=
          asEq_symm p (hF_R_diff x_δ hxδ_ne)
        have s3 : ASEq p (mvLaurentEval x_δ (mvLaurentLinComb p F c)) (mvLaurentEval x₀ (mvLaurentLinComb p F c)) :=
          asEq_trans p hT_F_δ (by rwa [hT_F_0] at hT_eq)
        have s4 : ASEq p (mvLaurentEval x₀ (mvLaurentLinComb p F c)) (MvPolynomial.eval 0 Q_c + c0) := by
          rw [hR_Q_0]; exact hF_R_diff x₀ hx₀
        exact asEq_trans p s1 (asEq_trans p s2 (asEq_trans p s3 s4))
      have hQ_same : ASEq p (MvPolynomial.eval δ Q_c) (MvPolynomial.eval 0 Q_c) := by
        have h := asEq_sub p hchain1 (asEq_refl p c0)
        simpa using h
      have hα₀_wp : InWP p α₀ := by
        have h := asEq_trans p (asEq_symm p hQ_same) hQ_δ
        unfold ASEq at h
        have hrew : MvPolynomial.eval 0 Q_c - (MvPolynomial.eval 0 Q_c + α₀) = -α₀ := by ring
        rw [hrew] at h
        have h2 := inWP_neg p h
        simpa using h2
      exact hα₀ hα₀_wp
    -- Finally apply `exact_multivar_W1_polydisk_image` to `T` on `B°(0, (fun _ => ε))`!
    have hshift0_T : (fun i => mvShiftPoly (T i) 0) = T := funext fun i => mvShiftPoly_zero_vec (T i)
    have hT_sol := (exact_multivar_W1_polydisk_image v p hHensel hNontriv T 0 (fun _ => ε) α).mpr
    rw [hshift0_T] at hT_sol
    have hT_aff : ∀ c ∈ mvCollapsedSubspace v p T (fun _ => ε),
        ASEq p (∑ i : Fin m, zcast p (c i) * MvPolynomial.eval 0 (T i))
               (∑ i : Fin m, zcast p (c i) * α i) := by
      intro c hc
      have hev0 : ∀ i : Fin m, MvPolynomial.eval 0 (T i) = mvLaurentEval x₀ (F i) :=
        fun i => laurentToPoly_eval_zero x₀ hN1 (F i)
      simp_rw [hev0]
      exact haff c (hsub_le hc)
    obtain ⟨δ, hδ_ball, hδ_sol⟩ := hT_sol hT_aff
    have hδ : ∀ j : Fin k, HasValGt v (δ j) ε := fun j => by simpa using hδ_ball j
    let x : Fin k → L := fun j => x₀ j * (1 + δ j)
    refine ⟨x, fun j => ?_, fun i => ?_⟩
    · have hrew : x j - x₀ j = x₀ j * δ j := by dsimp only [x]; ring
      rw [hrew]
      have hδ0 : HasValGt v (δ j) 0 := hasValGt_mono v hε_pos.le (hδ j)
      simpa [ρ] using hasValGt_mul_of_ge_gt v (Or.inr (le_refl (addVal v (x₀ j)))) hδ0
    · have hNFi : NF_of i ≤ N := Finset.le_max' Nset _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
      have happrox : ASEq p (mvLaurentEval x (F i)) (MvPolynomial.eval δ (T i)) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (hNF_spec i N hNFi δ hδ))
      exact asEq_trans p happrox (hδ_sol i)

/-- **THEOREM 3B (Finite-Union Classification for Multivariable Laurent $W_1$ on ANY Valuation-Invariant Domain!):**
Over ANY perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$,
nontrivial valuation, and finite residue-ring image in $L/\wp(L)$ (`hFinRes`, covering every
finite residue field $k_L = \mathbb{F}_q$ AND algebraically closed $k_L = \overline{\mathbb{F}_p}$!):
for **EVERY** $k, m \in \mathbb{N}$, **EVERY** multivariable Laurent tuple
$F : \mathrm{Fin}\,m \to L[X_1^{\pm 1}, \dots, X_k^{\pm 1}]$, and **EVERY** valuation-invariant
domain $D \subseteq (L^\times)^k$ (meaning $\mathbf{x}_0 \in D \implies B^\circ(\mathbf{x}_0, v(\mathbf{x}_0)) \subseteq D$,
covering $(L^\times)^k$, $(\mathfrak{m}_L \setminus \{0\})^k$, all open/closed/half-open annuli,
spheres, and arbitrary valuation-coupled cones!):
the joint $W_1$-image of $(F_1, \dots, F_m)$ on $D$ is **ALWAYS A FINITE UNION OF AFFINE $\mathbb{F}_p$-SUBSPACES**
(explicitly realized by a finite set of basepoints `pts : Finset (Fin k → L)` in `D`)! -/
theorem mvLaurent_valuation_domain_finite_union_cosets [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {k m : ℕ} (F : Fin m → MvLaurent k L)
    (D : Set (Fin k → L))
    (hD_nz : ∀ x ∈ D, ∀ j : Fin k, x j ≠ 0)
    (hD_valInv : ∀ x₀ ∈ D, ∀ x : Fin k → L, (∀ j : Fin k, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) → x ∈ D) :
    ∃ (pts : Finset (Fin k → L)),
      (∀ x₀ ∈ pts, x₀ ∈ D) ∧
      ∀ α : Fin m → L,
        (∃ x ∈ D, ∀ i : Fin m, ASEq p (mvLaurentEval x (F i)) (α i)) ↔
        ∃ x₀ ∈ pts, ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun j => addVal v (x₀ j)),
          ASEq p (∑ i : Fin m, zcast p (c i) * mvLaurentEval x₀ (F i))
                 (∑ i : Fin m, zcast p (c i) * α i) := by
  classical
  have : CharP (MvLaurent k L) p := charP_mvLaurent p k
  obtain ⟨S, hS⟩ := hFinRes
  -- To each `x₀ ∈ D`, associate a finite "signature" consisting of:
  -- 1. The finite subset `V(x₀) := { c : Fin m → ZMod p | c ∈ mvLaurentCollapsedSubspace v p F (v(x₀)) }`
  -- 2. For each `c ∈ V(x₀)`, a representative `s(c) ∈ S` such that
  --    `mvLaurentEval x₀ (mvLaurentLinComb F c) - const_c ≡_wp s(c)`!
  -- Because `Finset (Fin m → ZMod p)` and `(Fin m → ZMod p) → Option S` are FINITE types,
  -- there are only finitely many signatures across ALL of `D`!
  let constOf : (Fin m → ZMod p) → L := fun c =>
    (mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff 0
  have hcol_res : ∀ (x₀ : Fin k → L), (∀ j, x₀ j ≠ 0) →
      ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun j => addVal v (x₀ j)),
        ∃ s ∈ S, ASEq p (∑ i : Fin m, zcast p (c i) * mvLaurentEval x₀ (F i)) (constOf c + s) := by
    intro x₀ hx₀ c hc
    set G := mvLaurentLinComb p F c
    set R := mvLaurentAsReduce p G
    have hcomb_ev : mvLaurentEval x₀ G = ∑ i : Fin m, zcast p (c i) * mvLaurentEval x₀ (F i) := by
      unfold G mvLaurentLinComb; rw [mvLaurentEval_sum]
      apply Finset.sum_congr rfl; intro i _
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (F i)]
      conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (F i)]
      unfold Finsupp.sum
      rw [Finset.mul_sum, mvLaurentEval_sum, mvLaurentEval_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentEval_single, mvLaurentEval_single, mul_assoc]
    have hGx_Rx : ASEq p (mvLaurentEval x₀ G) (mvLaurentEval x₀ R) := by
      refine ⟨mvLaurentEval x₀ (mvLaurentAsReduceU p G), ?_⟩
      rw [← mvLaurentEval_wp p hx₀, wp_mvLaurentAsReduceU p G, mvLaurentEval_sub]
    -- `mvLaurentEval x₀ R - R.coeff 0` has valuation `≥ 0`!
    have hdiff_ge0 : HasValGe v (mvLaurentEval x₀ R - constOf c) 0 := by
      dsimp only [constOf, mvLaurentEval, Finsupp.sum]
      have hdiff_eq : (∑ q ∈ R.coeff.support, R.coeff q * ∏ j : Fin k, x₀ j ^ q j) - R.coeff 0 =
          ∑ q ∈ R.coeff.support.erase 0, R.coeff q * ∏ j : Fin k, x₀ j ^ q j := by
        by_cases h0 : (0 : Fin k → ℤ) ∈ R.coeff.support
        · rw [← Finset.add_sum_erase R.coeff.support _ h0]; simp
        · rw [Finset.erase_eq_of_notMem h0, Finsupp.notMem_support_iff.mp h0, sub_zero]
      rw [hdiff_eq]
      apply hasValGe_sum; intro q hq
      have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
      have hq_supp : q ∈ R.coeff.support := (Finset.mem_erase.mp hq).2
      have hq_prim : ∃ j : Fin k, ¬ ((p : ℤ) ∣ q j) := by
        by_contra hall; push Not at hall
        exact (Finsupp.mem_support_iff.mp hq_supp) (mvLaurentAsReduce_coeff_all_dvd p G hq0 hall)
      have ⟨_, hp_val⟩ := addVal_prod_zpow v hx₀ q
      have hm := CoupledAS.hasValGe_mul v (hc q hq0 hq_prim) (Or.inr (le_of_eq hp_val.symm))
      simpa using hm
    obtain ⟨s, hs_mem, hs_eq⟩ := hS _ hdiff_ge0
    refine ⟨s, hs_mem, ?_⟩
    rw [← hcomb_ev]
    have hRs : ASEq p (mvLaurentEval x₀ R) (constOf c + s) := by
      unfold ASEq at hs_eq ⊢
      have hrew : mvLaurentEval x₀ R - (constOf c + s) = (mvLaurentEval x₀ R - constOf c) - s := by ring
      rwa [hrew]
    exact asEq_trans p hGx_Rx hRs
  -- Define signature type `Sig := Finset (Fin m → ZMod p) × ((Fin m → ZMod p) → Option {s // s ∈ S})` (FINITE!)
  let Sig := Finset (Fin m → ZMod p) × ((Fin m → ZMod p) → Option {s // s ∈ S})
  have hFin_Sig : Finite Sig := by infer_instance
  let sigOf : {x₀ // x₀ ∈ D} → Sig := fun x₀ =>
    (Finset.univ.filter (fun c => c ∈ mvLaurentCollapsedSubspace v p F (fun j => addVal v (x₀.1 j))),
     fun c => if hc : c ∈ mvLaurentCollapsedSubspace v p F (fun j => addVal v (x₀.1 j)) then
       let h := hcol_res x₀.1 (hD_nz x₀.1 x₀.2) c hc
       some ⟨h.choose, h.choose_spec.1⟩
     else none)
  -- The image of `sigOf` is a subset of the finite type `Sig`, hence finite!
  have hImg_fin : (Set.range sigOf).Finite := Set.toFinite _
  -- Pick one representative `x₀ ∈ D` for each signature in `Set.range sigOf`!
  let sigFinset : Finset Sig := hImg_fin.toFinset
  choose repOf hrepOf using fun σ : {σ // σ ∈ sigFinset} =>
    (Set.Finite.mem_toFinset hImg_fin).mp σ.2
  let pts : Finset (Fin k → L) := sigFinset.attach.image fun σ => (repOf σ).1
  refine ⟨pts, ?_, fun α => ?_⟩
  · intro x₀ hx₀
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx₀
    exact (repOf σ).2
  · constructor
    · rintro ⟨x, hxD, hsol⟩
      let σ : Sig := sigOf ⟨x, hxD⟩
      have hσ_mem : σ ∈ sigFinset := (Set.Finite.mem_toFinset hImg_fin).mpr ⟨⟨x, hxD⟩, rfl⟩
      let x₀_sub : {y // y ∈ D} := repOf ⟨σ, hσ_mem⟩
      have hsig_eq : sigOf x₀_sub = σ := hrepOf ⟨σ, hσ_mem⟩
      have hx₀_pts : x₀_sub.1 ∈ pts :=
        Finset.mem_image.mpr ⟨⟨σ, hσ_mem⟩, Finset.mem_attach _ _, rfl⟩
      refine ⟨x₀_sub.1, hx₀_pts, fun c hc => ?_⟩
      -- Since `sigOf x₀_sub = sigOf ⟨x, hxD⟩`, `c` is ALSO collapsed at `x`, and has the SAME `s ∈ S`!
      have hV_eq : (sigOf x₀_sub).1 = (sigOf ⟨x, hxD⟩).1 := congrArg Prod.fst hsig_eq
      have hc_x : c ∈ mvLaurentCollapsedSubspace v p F (fun j => addVal v (x j)) := by
        have hmem1 : c ∈ (sigOf x₀_sub).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
        rw [hV_eq] at hmem1
        exact (Finset.mem_filter.mp hmem1).2
      have hopt_eq : (sigOf x₀_sub).2 c = (sigOf ⟨x, hxD⟩).2 c := congrFun (congrArg Prod.snd hsig_eq) c
      dsimp only [sigOf] at hopt_eq
      simp only [hc, hc_x, ↓reduceDIte] at hopt_eq
      have hs_eq_val : (hcol_res x₀_sub.1 (hD_nz x₀_sub.1 x₀_sub.2) c hc).choose =
          (hcol_res x (hD_nz x hxD) c hc_x).choose := by
        have := Option.some.inj hopt_eq
        exact congrArg Subtype.val this
      have h1 := (hcol_res x₀_sub.1 (hD_nz x₀_sub.1 x₀_sub.2) c hc).choose_spec.2
      have h2 := (hcol_res x (hD_nz x hxD) c hc_x).choose_spec.2
      rw [← hs_eq_val] at h2
      have hsame_base : ASEq p (∑ i : Fin m, zcast p (c i) * mvLaurentEval x₀_sub.1 (F i))
          (∑ i : Fin m, zcast p (c i) * mvLaurentEval x (F i)) :=
        asEq_trans p h1 (asEq_symm p h2)
      exact asEq_trans p hsame_base (asEq_sum p Finset.univ _ _ fun i _ => asEq_zcast_mul p (c i) (hsol i))
    · rintro ⟨x₀, hx₀_pts, haff⟩
      have hx₀_D : x₀ ∈ D := by
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx₀_pts
        exact (repOf σ).2
      obtain ⟨x, hx_ball, hx_sol⟩ :=
        (exact_mvLaurent_shell_W1_image v p hHensel hNontriv F (hD_nz x₀ hx₀_D) α).mpr haff
      exact ⟨x, hD_valInv x₀ hx₀_D x hx_ball, hx_sol⟩

/-! ### 3.2 Sharp Open-Domain Non-Affine Emergence: `(X, X⁻¹)` on `Lˣ`, `(π⁻¹ X, π X⁻¹)` on `𝔪_L \ {0}`, Overlap Contrast & `(X, X⁻¹, Y, XY)` Decoupling -/

/-- Reusable 1D open-ball linear Artin–Schreier surjectivity: whenever `a ≠ 0` and
`addVal v a + r < 0`, the affine map `x ↦ a * x` on `B°(x₀, r)` surjects onto `L / ℘(L)`. -/
private lemma linear_ball_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {a : L} (ha : a ≠ 0) (x₀ : L) (r : ℝ) (hr : addVal v a + r < 0) (γ : L) :
    ∃ x : L, HasValGt v (x - x₀) r ∧ ASEq p (a * x) γ := by
  have hsurj := (exact_coupled_AS_image v p hHensel hNontriv
    (fun _ : Fin 1 => Polynomial.C a * Polynomial.X) x₀ r (fun _ : Fin 1 => γ)).mpr
  have htriv : ∀ c ∈ collapsedSubspace v p (fun _ : Fin 1 => shiftPoly (Polynomial.C a * Polynomial.X) x₀) r,
      c = 0 := by
    intro c hc; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    by_contra hc0
    have hc0' : c 0 ≠ 0 := hc0
    have hlin : linComb p (fun _ : Fin 1 => shiftPoly (Polynomial.C a * Polynomial.X) x₀) c =
        Polynomial.C (zcast p (c 0) * a * x₀) + Polynomial.monomial 1 (zcast p (c 0) * a) := by
      unfold linComb shiftPoly
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [← pow_one Polynomial.X, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul, map_mul]
      ring
    have hcol : IsCollapsedAt v p
        (Polynomial.C (zcast p (c 0) * a * x₀) + Polynomial.monomial 1 (zcast p (c 0) * a)) r := by
      rw [← hlin]; exact hc
    have hq1 := hcol 1 le_rfl (by intro hdvd; exact (Fact.out : p.Prime).not_dvd_one hdvd)
    have hsp1 : splitP p 1 = (0, 1) :=
      splitP_of_not_dvd p (by intro hdvd; exact (Fact.out : p.Prime).not_dvd_one hdvd)
    have hred : (asReduce p (Polynomial.C (zcast p (c 0) * a * x₀) +
        Polynomial.monomial 1 (zcast p (c 0) * a))).coeff 1 = zcast p (c 0) * a := by
      rw [asReduce_add, Polynomial.coeff_add]
      have hC0 : (asReduce p (Polynomial.C (zcast p (c 0) * a * x₀))).coeff 1 = 0 := by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero,
          Polynomial.coeff_monomial]
        simp
      have hX1 : (asReduce p (Polynomial.monomial 1 (zcast p (c 0) * a))).coeff 1 = zcast p (c 0) * a := by
        rw [asReduce_monomial, hsp1, frobInv_zero, Polynomial.coeff_monomial]
        simp
      rw [hC0, hX1, zero_add]
    rw [hred] at hq1
    have hzc_ne : (zcast p (c 0) : L) ≠ 0 := by
      intro h0
      have : ((c 0).val : L) = 0 := by simpa [zcast] using h0
      exact hc0' ((ZMod.val_eq_zero _).mp
        (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 0).val_lt))
    rcases hq1 with h0 | hge
    · exact mul_ne_zero hzc_ne ha h0
    · rw [addVal_mul v hzc_ne ha, addVal_zcast_eq_zero_of_ne v p hc0', zero_add] at hge
      simp at hge; linarith
  obtain ⟨x, hx_ball, hx_sol⟩ := hsurj fun c hc => by rw [htriv c hc]; simp [asEq_refl]
  exact ⟨x, hx_ball, by simpa using hx_sol 0⟩

/-- **THEOREM 3C (Minimal Open-Domain Non-Affine Break — `(X, X⁻¹)` on `Lˣ` & Hyperbola `XY = 1`):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$,
nontrivial valuation, and residue field $\mathbb{F}_p$:
the exact $W_1$-image of $(X, X^{-1})$ on $L^\times$ (equivalently of $(X, Y)$ on the hyperbola
$V = \{x y = 1\} \subset L^2$!) is:
$$(\exists x \in L^\times,\; x \equiv_{\wp} \alpha \wedge x^{-1} \equiv_{\wp} \beta)
  \iff \alpha \in \wp(L) \;\lor\; \beta \in \wp(L) \;\lor\; \exists u \in \mathbb{F}_p^\times,\; \alpha \equiv_{\wp} u \wedge \beta \equiv_{\wp} u^{-1}!$$
Whenever $\exists \alpha_0 \in L,\; \forall u \in \mathbb{F}_p,\; \alpha_0 \not\equiv_{\wp} u$ (true for
ALL primes $p \ge 2$ in $\mathbb{F}_p((t))^{\mathrm{perf}}$ and $\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}$!),
$(0, 0), (\alpha_0, 0), (0, \alpha_0)$ are ALL attained while $(\alpha_0, \alpha_0)$ is **NOT** attained! -/
theorem laurent_X_invX_exact_image_and_non_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - zcast p c) 0) :
    (∀ α β : L, (∃ x : L, x ≠ 0 ∧ ASEq p x α ∧ ASEq p x⁻¹ β) ↔
      InWP p α ∨ InWP p β ∨ ∃ u : ZMod p, u ≠ 0 ∧ ASEq p (zcast p u) α ∧ ASEq p (zcast p u⁻¹) β) ∧
    (∀ α₀ : L, (∀ u : ZMod p, ¬ ASEq p (zcast p u) α₀) →
      (∃ x : L, x ≠ 0 ∧ ASEq p x 0 ∧ ASEq p x⁻¹ 0) ∧
      (∃ x : L, x ≠ 0 ∧ ASEq p x α₀ ∧ ASEq p x⁻¹ 0) ∧
      (∃ x : L, x ≠ 0 ∧ ASEq p x 0 ∧ ASEq p x⁻¹ α₀) ∧
      (¬ ∃ x : L, x ≠ 0 ∧ ASEq p x α₀ ∧ ASEq p x⁻¹ α₀)) := by
  -- Helper: `{x ≠ 0 | addVal v x < 0}` surjects onto `L / wp(L)`!
  have hneg_surj : ∀ γ : L, ∃ x : L, x ≠ 0 ∧ addVal v x < 0 ∧ ASEq p x γ := by
    intro γ
    obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
    have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
    have hinv_ne : π⁻¹ ≠ 0 := inv_ne_zero hπ_ne
    have hinv_val : addVal v π⁻¹ = -addVal v π := CoupledAS.addVal_inv v hπ_ne
    obtain ⟨x, hx_ball, hx_sol⟩ := linear_ball_surjective v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
      (one_ne_zero (α := L)) π⁻¹ (-addVal v π) (by rw [addVal_one]; linarith) γ
    have hrew : x = π⁻¹ + (x - π⁻¹) := by ring
    obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hinv_ne (by rwa [hinv_val])
    rw [← hrew] at hne hval
    refine ⟨x, hne, by rw [hval, hinv_val]; linarith, by simpa using hx_sol⟩
  have hchar : ∀ α β : L, (∃ x : L, x ≠ 0 ∧ ASEq p x α ∧ ASEq p x⁻¹ β) ↔
      InWP p α ∨ InWP p β ∨ ∃ u : ZMod p, u ≠ 0 ∧ ASEq p (zcast p u) α ∧ ASEq p (zcast p u⁻¹) β := by
    intro α β; constructor
    · rintro ⟨x, hx_ne, hα, hβ⟩
      rcases lt_trichotomy (addVal v x) 0 with hlt | heq | hgt
      · -- `addVal v x < 0` => `addVal v x⁻¹ > 0` => `x⁻¹ ∈ 𝔪_L ⊆ wp(L)` => `β ∈ wp(L)`!
        right; left
        have hinv_gt : HasValGt v x⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hx_ne]; linarith)
        have hinv_wp : InWP p x⁻¹ := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hinv_gt)
        have hrew : β = x⁻¹ - (x⁻¹ - β) := by ring
        rw [hrew]; exact inWP_sub p hinv_wp hβ
      · -- `addVal v x = 0` => `x ≡ u ∈ F_pˣ (mod 𝔪_L)` and `x⁻¹ ≡ u⁻¹ (mod 𝔪_L)`!
        right; right
        obtain ⟨u, hu_gt⟩ := hResFp x (Or.inr (le_of_eq heq.symm))
        have hu_ne : u ≠ 0 := by
          rintro rfl; rw [zcast_zero, sub_zero] at hu_gt
          rcases hu_gt with h0 | hgt0
          · exact hx_ne h0
          · linarith
        have hzu_ne : (zcast p u : L) ≠ 0 := by
          intro h0
          have : (u.val : L) = 0 := by simpa [zcast] using h0
          exact hu_ne ((ZMod.val_eq_zero u).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) u.val_lt))
        have hinv_gt : HasValGt v (x⁻¹ - zcast p u⁻¹) 0 := by
          have hzu_inv : (zcast p u⁻¹ : L) = (zcast p u)⁻¹ := by
            apply mul_left_cancel₀ hzu_ne
            rw [mul_inv_cancel₀ hzu_ne]; unfold zcast; rw [← map_mul, mul_inv_cancel₀ hu_ne, map_one]
          rw [hzu_inv]
          have hrew : x⁻¹ - (zcast p u)⁻¹ = -(x⁻¹ * (zcast p u)⁻¹) * (x - zcast p u) := by
            field_simp [hx_ne, hzu_ne]; ring
          rw [hrew]
          have hge : HasValGe v (-(x⁻¹ * (zcast p u)⁻¹)) 0 := by
            apply CoupledAS.hasValGe_neg v
            have h1 : HasValGe v x⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hx_ne, heq, neg_zero])
            have h2 : HasValGe v (zcast p u)⁻¹ 0 :=
              Or.inr (by rw [CoupledAS.addVal_inv v hzu_ne, addVal_zcast_eq_zero_of_ne v p hu_ne, neg_zero])
            simpa using CoupledAS.hasValGe_mul v h1 h2
          simpa using hasValGt_mul_of_ge_gt v hge hu_gt
        have h1 : ASEq p (zcast p u) x := asEq_symm p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hu_gt))
        have h2 : ASEq p (zcast p u⁻¹) x⁻¹ := asEq_symm p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hinv_gt))
        exact ⟨u, hu_ne, asEq_trans p h1 hα, asEq_trans p h2 hβ⟩
      · -- `addVal v x > 0` => `x ∈ 𝔪_L ⊆ wp(L)` => `α ∈ wp(L)`!
        left
        have hx_wp : InWP p x := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (Or.inr hgt))
        have hrew : α = x - (x - α) := by ring
        rw [hrew]; exact inWP_sub p hx_wp hα
    · rintro (hα | hβ | ⟨u, hu_ne, hα, hβ⟩)
      · obtain ⟨y, hy_ne, hy_neg, hy_β⟩ := hneg_surj β
        refine ⟨y⁻¹, inv_ne_zero hy_ne, ?_, by rwa [inv_inv]⟩
        have hyinv_wp : InWP p y⁻¹ :=
          hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (Or.inr (by rw [CoupledAS.addVal_inv v hy_ne]; linarith)))
        exact inWP_sub p hyinv_wp hα
      · obtain ⟨x, hx_ne, hx_neg, hx_α⟩ := hneg_surj α
        refine ⟨x, hx_ne, hx_α, ?_⟩
        have hxinv_wp : InWP p x⁻¹ :=
          hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (Or.inr (by rw [CoupledAS.addVal_inv v hx_ne]; linarith)))
        exact inWP_sub p hxinv_wp hβ
      · have hzu_ne : (zcast p u : L) ≠ 0 := by
          intro h0
          have : (u.val : L) = 0 := by simpa [zcast] using h0
          exact hu_ne ((ZMod.val_eq_zero u).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) u.val_lt))
        have hzu_inv : (zcast p u : L)⁻¹ = zcast p u⁻¹ := by
          apply mul_left_cancel₀ hzu_ne
          rw [mul_inv_cancel₀ hzu_ne]; unfold zcast; rw [← map_mul, mul_inv_cancel₀ hu_ne, map_one]
        exact ⟨zcast p u, hzu_ne, hα, by rwa [hzu_inv]⟩
  refine ⟨hchar, fun α₀ hα₀ => ?_⟩
  have hnot_wp : ¬ InWP p α₀ := fun hwp => hα₀ 0 (by rw [zcast_zero]; exact asEq_symm p (by simpa [ASEq] using hwp))
  refine ⟨(hchar 0 0).mpr (Or.inl (inWP_zero p)),
          (hchar α₀ 0).mpr (Or.inr (Or.inl (inWP_zero p))),
          (hchar 0 α₀).mpr (Or.inl (inWP_zero p)), ?_⟩
  rw [hchar]
  rintro (h1 | h2 | ⟨u, _, hu, _⟩)
  · exact hnot_wp h1
  · exact hnot_wp h2
  · exact hα₀ u hu

/-- **Corollary 3C' (Punctured Maximal Ideal $\mathfrak{m}_L \setminus \{0\}$ Non-Affine Laurent Break):**
For ANY uniformizer/element $\pi \in \mathfrak{m}_L \setminus \{0\}$, the 2-row Laurent system
$(\pi^{-1} X, \pi X^{-1})$ on the **punctured ball $\mathfrak{m}_L \setminus \{0\}$** has the
EXACT SAME non-affine axes + hyperbola image (via $x \mapsto \pi^{-1} x$, shifting the breakpoint
from $0$ to $v(\pi) > 0$ — in sharp contrast to polynomials on $\mathfrak{m}_L \setminus \{0\}$,
which ALWAYS collapse to a single coset by Corollary 1C-1)! -/
theorem laurent_punctured_mL_exact_image_and_non_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_lt1 : v π < 1)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - zcast p c) 0) :
    ∀ α β : L, (∃ x : L, x ≠ 0 ∧ HasValGt v x 0 ∧ ASEq p (π⁻¹ * x) α ∧ ASEq p (π * x⁻¹) β) ↔
      InWP p α ∨ InWP p β ∨ ∃ u : ZMod p, u ≠ 0 ∧ ASEq p (zcast p u) α ∧ ASEq p (zcast p u⁻¹) β := by
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  intro α β; constructor
  · rintro ⟨x, hx_ne, _, hα, hβ⟩
    refine ((laurent_X_invX_exact_image_and_non_affine v p hHensel ⟨π, hπ_ne, hπ_lt1⟩ hResFp).1 α β).mp ?_
    refine ⟨π⁻¹ * x, mul_ne_zero (inv_ne_zero hπ_ne) hx_ne, hα, ?_⟩
    have hinv : (π⁻¹ * x)⁻¹ = π * x⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
    rwa [hinv]
  · rintro (hα | hβ | ⟨u, hu_ne, hα, hβ⟩)
    · -- Hit `(0, β)` on `addVal v x > addVal v π` via `x₀ := π ^ 2`!
      let F : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single (fun _ => 1) π⁻¹,
                                          AddMonoidAlgebra.single (fun _ => -1) π]
      have hF0 : F 0 = AddMonoidAlgebra.single (fun _ => 1) π⁻¹ := rfl
      have hF1 : F 1 = AddMonoidAlgebra.single (fun _ => -1) π := rfl
      have hx₀_ne : ∀ _ : Fin 1, π ^ 2 ≠ 0 := fun _ => pow_ne_zero 2 hπ_ne
      have hshell := (exact_mvLaurent_shell_W1_image v p hHensel ⟨π, hπ_ne, hπ_lt1⟩ F hx₀_ne ![α, β]).mpr
      have hsub : ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun _ => addVal v (π ^ 2)), c 1 = 0 := by
        intro c hc
        by_contra hc1
        have hq := hc (fun _ => -1) (fun h0 => by have := congrFun h0 0; norm_num at this)
          ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by
            have : (p : ℤ) ∣ (1 : ℤ) := by simpa using dvd_neg.mpr hdvd
            exact_mod_cast this)⟩
        have hred_coeff : (mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff (fun _ => -1) = zcast p (c 1) * π := by
          unfold mvLaurentLinComb
          rw [Fin.sum_univ_two, mvLaurentAsReduce_add]
          have h0 : (mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p (c 0)) * F 0)).coeff (fun _ => -1) = 0 := by
            rw [hF0, AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentAsReduce_coeff]
            apply Finset.sum_eq_zero; intro q hq
            have hq1 : q = fun _ => 1 := by
              rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hq
              split_ifs at hq with heq
              · exact heq.symm
              · exact (hq rfl).elim
            subst hq1
            have hsp : mvIntSplitP p (fun _ : Fin 1 => (1 : ℤ)) = (0, fun _ => 1) :=
              mvIntSplitP_of_prim p ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hdvd)⟩
            rw [hsp]; split_ifs with hbad
            · exfalso; have := congrFun hbad 0; norm_num at this
            · rfl
          have h1 : (mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p (c 1)) * F 1)).coeff (fun _ => -1) =
              zcast p (c 1) * π := by
            rw [hF1, AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentAsReduce_coeff]
            have hne1 : zcast p (c 1) * π ≠ 0 := mul_ne_zero (by
              intro h0
              have : ((c 1).val : L) = 0 := by simpa [zcast] using h0
              exact hc1 ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 1).val_lt))) hπ_ne
            have hsupp : (AddMonoidAlgebra.single (fun _ : Fin 1 => (-1 : ℤ)) (zcast p (c 1) * π)).coeff.support =
                {fun _ => -1} := by
              rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hne1]
            rw [hsupp, Finset.sum_singleton]
            have hsp : mvIntSplitP p (fun _ : Fin 1 => (-1 : ℤ)) = (0, fun _ => -1) :=
              mvIntSplitP_of_prim p ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by
                have : (p : ℤ) ∣ (1 : ℤ) := by simpa using dvd_neg.mpr hdvd
                exact_mod_cast this)⟩
            rw [hsp]; simp only [↓reduceIte, frobInv_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0, h1, zero_add]
        rw [hred_coeff] at hq
        rcases hq with h0 | hge
        · have hzc0 : zcast p (c 1) = (0 : L) := (mul_eq_zero.mp h0).resolve_right hπ_ne
          have : ((c 1).val : L) = 0 := by simpa [zcast] using hzc0
          exact hc1 ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 1).val_lt))
        · have hzc_ne : (zcast p (c 1) : L) ≠ 0 := by
            intro h0
            have : ((c 1).val : L) = 0 := by simpa [zcast] using h0
            exact hc1 ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 1).val_lt))
          rw [addVal_mul v hzc_ne hπ_ne, addVal_zcast_eq_zero_of_ne v p hc1, zero_add] at hge
          unfold mvLaurentDotR at hge
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_neg,
            Int.cast_one, neg_mul, one_mul, neg_neg, addVal_pow v hπ_ne] at hge
          push_cast at hge; linarith
      obtain ⟨x_vec, hx_ball, hx_sol⟩ := hshell fun c hc => by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, hsub c hc, zcast_zero, zero_mul, zero_mul, add_zero, add_zero]
        apply asEq_zcast_mul
        have hev0 : mvLaurentEval (fun _ : Fin 1 => π ^ 2) (F 0) = π := by
          rw [hF0, mvLaurentEval_single]; simp [sq, inv_mul_cancel_left₀ hπ_ne]
        rw [hev0]
        exact inWP_sub p (hHensel π hπ_lt1) hα
      have hrew : x_vec 0 = π ^ 2 + (x_vec 0 - π ^ 2) := by ring
      obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v (pow_ne_zero 2 hπ_ne) (hx_ball 0)
      rw [← hrew] at hne hval
      refine ⟨x_vec 0, hne, Or.inr (by rw [hval, addVal_pow v hπ_ne]; push_cast; linarith), ?_, ?_⟩
      · have s0 := hx_sol 0; rw [hF0, mvLaurentEval_single] at s0; simpa using s0
      · have s1 := hx_sol 1; rw [hF1, mvLaurentEval_single] at s1; simpa using s1
    · -- Hit `(α, 0)` on `0 < addVal v x < addVal v π`! Pick `x₀` with `0 < addVal v x₀ < addVal v π`!
      obtain ⟨x₀, hx₀_ne, hx₀_pos, hx₀_lt⟩ := exists_addVal_between v p ⟨π, hπ_ne, hπ_lt1⟩ hπ_pos
      let F : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single (fun _ => 1) π⁻¹,
                                          AddMonoidAlgebra.single (fun _ => -1) π]
      have hF0 : F 0 = AddMonoidAlgebra.single (fun _ => 1) π⁻¹ := rfl
      have hF1 : F 1 = AddMonoidAlgebra.single (fun _ => -1) π := rfl
      have hshell := (exact_mvLaurent_shell_W1_image v p hHensel ⟨π, hπ_ne, hπ_lt1⟩ F (fun _ => hx₀_ne) ![α, β]).mpr
      have hsub : ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun _ => addVal v x₀), c 0 = 0 := by
        intro c hc
        by_contra hc0
        have hq := hc (fun _ => 1) (fun h0 => by have := congrFun h0 0; norm_num at this)
          ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hdvd)⟩
        have hred_coeff : (mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff (fun _ => 1) = zcast p (c 0) * π⁻¹ := by
          unfold mvLaurentLinComb
          rw [Fin.sum_univ_two, mvLaurentAsReduce_add]
          have h0 : (mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p (c 0)) * F 0)).coeff (fun _ => 1) =
              zcast p (c 0) * π⁻¹ := by
            rw [hF0, AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentAsReduce_coeff]
            have hne0 : zcast p (c 0) * π⁻¹ ≠ 0 := mul_ne_zero (by
              intro h0
              have : ((c 0).val : L) = 0 := by simpa [zcast] using h0
              exact hc0 ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 0).val_lt)))
              (inv_ne_zero hπ_ne)
            have hsupp : (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ)) (zcast p (c 0) * π⁻¹)).coeff.support =
                {fun _ => 1} := by
              rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hne0]
            rw [hsupp, Finset.sum_singleton]
            have hsp : mvIntSplitP p (fun _ : Fin 1 => (1 : ℤ)) = (0, fun _ => 1) :=
              mvIntSplitP_of_prim p ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hdvd)⟩
            rw [hsp]; simp only [↓reduceIte, frobInv_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          have h1 : (mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p (c 1)) * F 1)).coeff (fun _ => 1) = 0 := by
            rw [hF1, AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentAsReduce_coeff]
            apply Finset.sum_eq_zero; intro q hq
            have hq1 : q = fun _ => -1 := by
              rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hq
              split_ifs at hq with heq
              · exact heq.symm
              · exact (hq rfl).elim
            subst hq1
            have hsp : mvIntSplitP p (fun _ : Fin 1 => (-1 : ℤ)) = (0, fun _ => -1) :=
              mvIntSplitP_of_prim p ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by
                have : (p : ℤ) ∣ (1 : ℤ) := by simpa using dvd_neg.mpr hdvd
                exact_mod_cast this)⟩
            rw [hsp]; split_ifs with hbad
            · exfalso; have := congrFun hbad 0; norm_num at this
            · rfl
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0, h1, add_zero]
        rw [hred_coeff] at hq
        rcases hq with h0 | hge
        · have hzc0 : zcast p (c 0) = (0 : L) := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hπ_ne)
          have : ((c 0).val : L) = 0 := by simpa [zcast] using hzc0
          exact hc0 ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 0).val_lt))
        · have hzc_ne : (zcast p (c 0) : L) ≠ 0 := by
            intro h0
            have : ((c 0).val : L) = 0 := by simpa [zcast] using h0
            exact hc0 ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 0).val_lt))
          rw [addVal_mul v hzc_ne (inv_ne_zero hπ_ne), addVal_zcast_eq_zero_of_ne v p hc0, zero_add,
            CoupledAS.addVal_inv v hπ_ne] at hge
          unfold mvLaurentDotR at hge
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_one, one_mul] at hge
          linarith
      obtain ⟨x_vec, hx_ball, hx_sol⟩ := hshell fun c hc => by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, hsub c hc, zcast_zero, zero_mul, zero_mul, zero_add, zero_add]
        apply asEq_zcast_mul
        have hev1 : mvLaurentEval (fun _ : Fin 1 => x₀) (F 1) = π * x₀⁻¹ := by
          rw [hF1, mvLaurentEval_single]; simp
        rw [hev1]
        have hgt0 : HasValGt v (π * x₀⁻¹) 0 := Or.inr (by
          rw [addVal_mul v hπ_ne (inv_ne_zero hx₀_ne), CoupledAS.addVal_inv v hx₀_ne]; linarith)
        exact inWP_sub p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hgt0)) hβ
      have hrew : x_vec 0 = x₀ + (x_vec 0 - x₀) := by ring
      obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hx₀_ne (hx_ball 0)
      rw [← hrew] at hne hval
      refine ⟨x_vec 0, hne, Or.inr (by rw [hval]; exact hx₀_pos), ?_, ?_⟩
      · have s0 := hx_sol 0; rw [hF0, mvLaurentEval_single] at s0; simpa using s0
      · have s1 := hx_sol 1; rw [hF1, mvLaurentEval_single] at s1; simpa using s1
    · -- Hit `(u, u⁻¹)` at `x := π * zcast p u ∈ 𝔪_L \ {0}`!
      have hzu_ne : (zcast p u : L) ≠ 0 := by
        intro h0
        have : (u.val : L) = 0 := by simpa [zcast] using h0
        exact hu_ne ((ZMod.val_eq_zero u).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) u.val_lt))
      have hzu_inv : (zcast p u : L)⁻¹ = zcast p u⁻¹ := by
        apply mul_left_cancel₀ hzu_ne
        rw [mul_inv_cancel₀ hzu_ne]; unfold zcast; rw [← map_mul, mul_inv_cancel₀ hu_ne, map_one]
      refine ⟨π * zcast p u, mul_ne_zero hπ_ne hzu_ne, ?_, ?_, ?_⟩
      · right; rw [addVal_mul v hπ_ne hzu_ne, addVal_zcast_eq_zero_of_ne v p hu_ne, add_zero]; exact hπ_pos
      · rwa [← mul_assoc, inv_mul_cancel₀ hπ_ne, one_mul]
      · rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hπ_ne, one_mul, hzu_inv]
        exact hβ

/-- **THEOREM 3D (Overlap Annulus Full Surjection Contrast on $\mathfrak{m}_L \setminus \{0\}$):**
In sharp contrast to $(\pi^{-1} X, \pi X^{-1})$ (Corollary 3C'), the 2-row Laurent system
$(\pi^{-1} X, X^{-1})$ on $\mathfrak{m}_L \setminus \{0\}$ has nonempty overlap annulus
$0 < v(x) < v(\pi)$ where BOTH rows are uncollapsed simultaneously, so by Theorem 3A it
**SURJECTS ONTO ALL OF $(L / \wp(L))^2$** for EVERY prime $p \ge 2$! -/
theorem laurent_punctured_mL_overlap_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_lt1 : v π < 1)
    (α β : L) :
    ∃ x : L, x ≠ 0 ∧ HasValGt v x 0 ∧ ASEq p (π⁻¹ * x) α ∧ ASEq p x⁻¹ β := by
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  obtain ⟨x₀, hx₀_ne, hx₀_pos, hx₀_lt⟩ := exists_addVal_between v p ⟨π, hπ_ne, hπ_lt1⟩ hπ_pos
  let F : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single (fun _ => 1) π⁻¹,
                                      AddMonoidAlgebra.single (fun _ => -1) 1]
  have hF0 : F 0 = AddMonoidAlgebra.single (fun _ => 1) π⁻¹ := rfl
  have hF1 : F 1 = AddMonoidAlgebra.single (fun _ => -1) 1 := rfl
  have hshell := (exact_mvLaurent_shell_W1_image v p hHensel ⟨π, hπ_ne, hπ_lt1⟩ F (fun _ => hx₀_ne) ![α, β]).mpr
  -- Show `mvLaurentCollapsedSubspace v p F (fun _ => addVal v x₀) = ⊥`!
  have hbot : ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun _ => addVal v x₀), c = 0 := by
    intro c hc; ext i; fin_cases i
    · by_contra hc0
      have hc0' : c 0 ≠ 0 := by simpa using hc0
      have hq := hc (fun _ => 1) (fun h0 => by have := congrFun h0 0; norm_num at this)
        ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hdvd)⟩
      have hred_coeff : (mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff (fun _ => 1) = zcast p (c 0) * π⁻¹ := by
        unfold mvLaurentLinComb; rw [Fin.sum_univ_two, mvLaurentAsReduce_add]
        have h0 : (mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p (c 0)) * F 0)).coeff (fun _ => 1) =
            zcast p (c 0) * π⁻¹ := by
          rw [hF0, AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentAsReduce_coeff]
          have hne0 : zcast p (c 0) * π⁻¹ ≠ 0 := mul_ne_zero (by
            intro h0
            have : ((c 0).val : L) = 0 := by simpa [zcast] using h0
            exact hc0' ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 0).val_lt)))
            (inv_ne_zero hπ_ne)
          have hsupp : (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ)) (zcast p (c 0) * π⁻¹)).coeff.support = {fun _ => 1} := by
            rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hne0]
          rw [hsupp, Finset.sum_singleton]
          have hsp : mvIntSplitP p (fun _ : Fin 1 => (1 : ℤ)) = (0, fun _ => 1) :=
            mvIntSplitP_of_prim p ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hdvd)⟩
          rw [hsp]; simp only [↓reduceIte, frobInv_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        have h1 : (mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p (c 1)) * F 1)).coeff (fun _ => 1) = 0 := by
          rw [hF1, AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentAsReduce_coeff]
          apply Finset.sum_eq_zero; intro q hq
          have hq1 : q = fun _ => -1 := by
            rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hq
            split_ifs at hq with heq
            · exact heq.symm
            · exact (hq rfl).elim
          subst hq1
          have hsp : mvIntSplitP p (fun _ : Fin 1 => (-1 : ℤ)) = (0, fun _ => -1) :=
            mvIntSplitP_of_prim p ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one
              (by exact_mod_cast (show (p : ℤ) ∣ (1 : ℤ) by simpa using dvd_neg.mpr hdvd))⟩
          rw [hsp]; split_ifs with hbad
          · exfalso; have := congrFun hbad 0; norm_num at this
          · rfl
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0, h1, add_zero]
      rw [hred_coeff] at hq
      have hzc_ne : (zcast p (c 0) : L) ≠ 0 := by
        intro h0
        have : ((c 0).val : L) = 0 := by simpa [zcast] using h0
        exact hc0' ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 0).val_lt))
      rcases hq with h0 | hge
      · exact mul_ne_zero hzc_ne (inv_ne_zero hπ_ne) h0
      · rw [addVal_mul v hzc_ne (inv_ne_zero hπ_ne), addVal_zcast_eq_zero_of_ne v p hc0', zero_add,
          CoupledAS.addVal_inv v hπ_ne] at hge
        unfold mvLaurentDotR at hge
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_one, one_mul] at hge
        linarith
    · by_contra hc1
      have hc1' : c 1 ≠ 0 := by simpa using hc1
      have hq := hc (fun _ => -1) (fun h0 => by have := congrFun h0 0; norm_num at this)
        ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one
          (by exact_mod_cast (show (p : ℤ) ∣ (1 : ℤ) by simpa using dvd_neg.mpr hdvd))⟩
      have hred_coeff : (mvLaurentAsReduce p (mvLaurentLinComb p F c)).coeff (fun _ => -1) = zcast p (c 1) := by
        unfold mvLaurentLinComb; rw [Fin.sum_univ_two, mvLaurentAsReduce_add]
        have h0 : (mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p (c 0)) * F 0)).coeff (fun _ => -1) = 0 := by
          rw [hF0, AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentAsReduce_coeff]
          apply Finset.sum_eq_zero; intro q hq
          have hq1 : q = fun _ => 1 := by
            rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hq
            split_ifs at hq with heq
            · exact heq.symm
            · exact (hq rfl).elim
          subst hq1
          have hsp : mvIntSplitP p (fun _ : Fin 1 => (1 : ℤ)) = (0, fun _ => 1) :=
            mvIntSplitP_of_prim p ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hdvd)⟩
          rw [hsp]; split_ifs with hbad
          · exfalso; have := congrFun hbad 0; norm_num at this
          · rfl
        have h1 : (mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (zcast p (c 1)) * F 1)).coeff (fun _ => -1) =
            zcast p (c 1) := by
          rw [hF1, AddMonoidAlgebra.single_mul_single, zero_add, mul_one, mvLaurentAsReduce_coeff]
          have hzc_ne : (zcast p (c 1) : L) ≠ 0 := by
            intro h0
            have : ((c 1).val : L) = 0 := by simpa [zcast] using h0
            exact hc1' ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 1).val_lt))
          have hsupp : (AddMonoidAlgebra.single (fun _ : Fin 1 => (-1 : ℤ)) (zcast p (c 1) : L)).coeff.support = {fun _ => -1} := by
            rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single (fun _ : Fin 1 => (-1 : ℤ)) hzc_ne]
          rw [hsupp, Finset.sum_singleton]
          have hsp : mvIntSplitP p (fun _ : Fin 1 => (-1 : ℤ)) = (0, fun _ => -1) :=
            mvIntSplitP_of_prim p ⟨0, fun hdvd => (Fact.out : p.Prime).not_dvd_one
              (by exact_mod_cast (show (p : ℤ) ∣ (1 : ℤ) by simpa using dvd_neg.mpr hdvd))⟩
          rw [hsp]; simp only [↓reduceIte, frobInv_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0, h1, zero_add]
      rw [hred_coeff] at hq
      have hzc_ne : (zcast p (c 1) : L) ≠ 0 := by
        intro h0
        have : ((c 1).val : L) = 0 := by simpa [zcast] using h0
        exact hc1' ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 1).val_lt))
      rcases hq with h0 | hge
      · exact hzc_ne h0
      · rw [addVal_zcast_eq_zero_of_ne v p hc1'] at hge
        unfold mvLaurentDotR at hge
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_neg,
          Int.cast_one, neg_mul, one_mul, neg_neg] at hge
        linarith
  obtain ⟨x_vec, hx_ball, hx_sol⟩ := hshell fun c hc => by rw [hbot c hc]; simp [asEq_refl]
  have hrew : x_vec 0 = x₀ + (x_vec 0 - x₀) := by ring
  obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hx₀_ne (hx_ball 0)
  rw [← hrew] at hne hval
  refine ⟨x_vec 0, hne, Or.inr (by rw [hval]; exact hx₀_pos), ?_, ?_⟩
  · have s0 := hx_sol 0; rw [hF0, mvLaurentEval_single] at s0; simpa using s0
  · have s1 := hx_sol 1; rw [hF1, mvLaurentEval_single] at s1; simpa using s1

/-- **THEOREM 3E (Multivariable Laurent `(X, X⁻¹, Y, XY)` Boundary-Stratum Decoupling):**
On the boundary stratum `{v(x) = 0, v(y) < 0} ⊂ (Lˣ)²` (where `X` and `X⁻¹` are BOTH frozen to
the residue hyperbola `([u], [u⁻¹])`), the pair `(Y, X Y)` **completely decouples** and surjects
onto ALL of `(L / ℘(L))²` for every `u ∈ 𝔽_pˣ` (via `x = u + m, m ∈ 𝔪_L`)! -/
theorem laurent_four_row_boundary_decoupling [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (u : ZMod p) (hu : u ≠ 0) (β γ : L) :
    ∃ x y : L, x ≠ 0 ∧ y ≠ 0 ∧ addVal v x = 0 ∧ addVal v y < 0 ∧
      ASEq p x (zcast p u) ∧ ASEq p x⁻¹ (zcast p u⁻¹) ∧ ASEq p y β ∧ ASEq p (x * y) γ := by
  obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  -- Step 1: Pick `y` with `addVal v y = -addVal v π < 0` and `ASEq p y β`!
  have hinv_ne : π⁻¹ ≠ 0 := inv_ne_zero hπ_ne
  have hinv_val : addVal v π⁻¹ = -addVal v π := CoupledAS.addVal_inv v hπ_ne
  obtain ⟨y, hy_ball, hy_sol⟩ := linear_ball_surjective v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
    (one_ne_zero (α := L)) π⁻¹ (-addVal v π) (by rw [addVal_one]; linarith) β
  have hy_rew : y = π⁻¹ + (y - π⁻¹) := by ring
  obtain ⟨hy_ne, hy_val⟩ := addVal_add_eq_of_hasValGt v hinv_ne (by rwa [hinv_val])
  rw [← hy_rew] at hy_ne hy_val
  have hy_neg : addVal v y < 0 := by rw [hy_val, hinv_val]; linarith
  -- Step 2: Solve `y * m ≡_wp γ - zcast p u * y` for `m ∈ B°(0, 0) = 𝔪_L`!
  obtain ⟨m, hm_ball, hm_sol⟩ := linear_ball_surjective v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
    hy_ne 0 0 (by linarith) (γ - zcast p u * y)
  have hm_gt0 : HasValGt v m 0 := by simpa using hm_ball
  -- Step 3: Set `x := zcast p u + m`!
  let x : L := zcast p u + m
  have hzu_ne : (zcast p u : L) ≠ 0 := by
    intro h0
    have : (u.val : L) = 0 := by simpa [zcast] using h0
    exact hu ((ZMod.val_eq_zero u).mp (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) u.val_lt))
  have hzu_val : addVal v (zcast p u : L) = 0 := addVal_zcast_eq_zero_of_ne v p hu
  obtain ⟨hx_ne, hx_val⟩ := addVal_add_eq_of_hasValGt v hzu_ne (by rwa [hzu_val])
  rw [hzu_val] at hx_val
  have hzu_inv : (zcast p u : L)⁻¹ = zcast p u⁻¹ := by
    apply mul_left_cancel₀ hzu_ne
    rw [mul_inv_cancel₀ hzu_ne]; unfold zcast; rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  refine ⟨x, y, hx_ne, hy_ne, hx_val, hy_neg, ?_, ?_, by simpa using hy_sol, ?_⟩
  · have hsub : x - zcast p u = m := by dsimp only [x]; ring
    rw [ASEq, hsub]; exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hm_gt0)
  · rw [← hzu_inv]
    have hinv_sub : x⁻¹ - (zcast p u)⁻¹ = -(x⁻¹ * (zcast p u)⁻¹) * m := by
      dsimp only [x]; field_simp [hx_ne, hzu_ne]; ring
    rw [ASEq, hinv_sub]
    have hge : HasValGe v (-(x⁻¹ * (zcast p u)⁻¹)) 0 :=
      CoupledAS.hasValGe_neg v (by
        have h1 : HasValGe v x⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hx_ne, hx_val, neg_zero])
        have h2 : HasValGe v (zcast p u)⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hzu_ne, hzu_val, neg_zero])
        simpa using CoupledAS.hasValGe_mul v h1 h2)
    exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v hge hm_gt0))
  · have hm_eq : ASEq p (y * m) (γ - zcast p u * y) := hm_sol
    unfold ASEq at hm_eq ⊢
    have hrew : x * y - γ = y * m - (γ - zcast p u * y) := by dsimp only [x]; ring
    rwa [hrew]

end MultivariableLaurentW1

/-! ## Section 4: Rational Functions with Poles & the Pole-Heisenberg Sharp Threshold -/

section RationalAndPoleHeisenberg

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

private lemma zcast_ne_zero_of_ne {u : ZMod p} (hu : u ≠ 0) : (zcast p u : L) ≠ 0 := by
  intro h0
  have : (u.val : L) = 0 := by simpa [zcast] using h0
  exact hu ((ZMod.val_eq_zero u).mp
    (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) u.val_lt))

private lemma zcast_inv_eq {u : ZMod p} (hu : u ≠ 0) : (zcast p u : L)⁻¹ = zcast p u⁻¹ := by
  have hzu_ne := zcast_ne_zero_of_ne (L := L) p hu
  apply mul_left_cancel₀ hzu_ne
  rw [mul_inv_cancel₀ hzu_ne]
  unfold zcast; rw [← map_mul, mul_inv_cancel₀ hu, map_one]

private lemma zcast_one_eq : (zcast p (1 : ZMod p) : L) = 1 := by
  unfold zcast; exact map_one _

private lemma zcast_neg_one_eq : (zcast p (-1 : ZMod p) : L) = -1 := by
  unfold zcast; rw [map_neg, map_one]

private lemma wp_zcast_eq (c : ZMod p) : wp p (zcast p c : L) = 0 := by
  unfold wp zcast; rw [← map_pow, ZMod.pow_card, sub_self]

omit [CharP L p] in
private lemma addVal_wp_of_neg {z : L} (hz_ne : z ≠ 0) (hz_neg : addVal v z < 0) :
    wp p z ≠ 0 ∧ addVal v (wp p z) = (p : ℝ) * addVal v z := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpow_ne : z ^ p ≠ 0 := pow_ne_zero p hz_ne
  have hpow_val : addVal v (z ^ p) = (p : ℝ) * addVal v z := addVal_pow v hz_ne p
  have hgt : HasValGt v (-z) (addVal v (z ^ p)) := by
    right; rw [addVal_neg, hpow_val]; nlinarith
  have hadd := addVal_add_eq_of_hasValGt v hpow_ne hgt
  have hrew : wp p z = z ^ p + (-z) := by unfold wp; ring
  rw [hrew, hadd.2, hpow_val]
  exact ⟨hadd.1, rfl⟩

/-- **THEOREM 4A (Rational Two-Pole Non-Affine Break — `(1/X, 1/(X - 1))` on `L \ {0, 1}`):**
Over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)`, nontrivial valuation,
and residue field `𝔽_p`: the exact `W_1`-image of `(X⁻¹, (X - 1)⁻¹)` on `L \ {0, 1}` is the
4-stratum finite union of affine cosets:
- `{v(x) < 0}` → `([0], [0])`,
- `{v(x) > 0}` → `(L / ℘(L)) × {[-1]}`,
- `{v(x - 1) > 0}` → `{[1]} × (L / ℘(L))`,
- `{v(x) = v(x - 1) = 0}` → `{([u⁻¹], [(u - 1)⁻¹]) | u ∈ 𝔽_p \ {0, 1}}` (empty at `p = 2`!).
Whenever `∃ α₀ ∉ 𝔽_p + ℘(L)`, `([1], [-1])`, `([α₀], [-1])`, `([1], [α₀])` are attained while
`([α₀], [α₀])` is NOT attained (strictly non-affine for ALL `p ≥ 2`!). -/
theorem rational_invX_invXsub1_exact_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - zcast p c) 0) :
    (∀ α β : L, (∃ x : L, x ≠ 0 ∧ x ≠ 1 ∧ ASEq p x⁻¹ α ∧ ASEq p (x - 1)⁻¹ β) ↔
      (InWP p α ∧ InWP p β) ∨
      ASEq p (-1) β ∨
      ASEq p 1 α ∨
      ∃ u : ZMod p, u ≠ 0 ∧ u ≠ 1 ∧ ASEq p (zcast p u⁻¹) α ∧ ASEq p (zcast p (u - 1)⁻¹) β) ∧
    (∀ α₀ : L, (∀ u : ZMod p, ¬ ASEq p (zcast p u) α₀) →
      (∃ x : L, x ≠ 0 ∧ x ≠ 1 ∧ ASEq p x⁻¹ 1 ∧ ASEq p (x - 1)⁻¹ (-1)) ∧
      (∃ x : L, x ≠ 0 ∧ x ≠ 1 ∧ ASEq p x⁻¹ α₀ ∧ ASEq p (x - 1)⁻¹ (-1)) ∧
      (∃ x : L, x ≠ 0 ∧ x ≠ 1 ∧ ASEq p x⁻¹ 1 ∧ ASEq p (x - 1)⁻¹ α₀) ∧
      (¬ ∃ x : L, x ≠ 0 ∧ x ≠ 1 ∧ ASEq p x⁻¹ α₀ ∧ ASEq p (x - 1)⁻¹ α₀)) := by
  obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  have hneg_surj : ∀ γ : L, ∃ y : L, y ≠ 0 ∧ addVal v y < 0 ∧ ASEq p y γ := by
    intro γ
    have hinv_ne : π⁻¹ ≠ 0 := inv_ne_zero hπ_ne
    have hinv_val : addVal v π⁻¹ = -addVal v π := CoupledAS.addVal_inv v hπ_ne
    obtain ⟨y, hy_ball, hy_sol⟩ := linear_ball_surjective v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
      (one_ne_zero (α := L)) π⁻¹ (-addVal v π) (by rw [addVal_one]; linarith) γ
    have hrew : y = π⁻¹ + (y - π⁻¹) := by ring
    obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hinv_ne (by rwa [hinv_val])
    rw [← hrew] at hne hval
    exact ⟨y, hne, by rw [hval, hinv_val]; linarith, by simpa using hy_sol⟩
  have hchar : ∀ α β : L, (∃ x : L, x ≠ 0 ∧ x ≠ 1 ∧ ASEq p x⁻¹ α ∧ ASEq p (x - 1)⁻¹ β) ↔
      (InWP p α ∧ InWP p β) ∨ ASEq p (-1) β ∨ ASEq p 1 α ∨
      ∃ u : ZMod p, u ≠ 0 ∧ u ≠ 1 ∧ ASEq p (zcast p u⁻¹) α ∧ ASEq p (zcast p (u - 1)⁻¹) β := by
    intro α β; constructor
    · rintro ⟨x, hx0, hx1, hα, hβ⟩
      rcases lt_trichotomy (addVal v x) 0 with hlt | heq | hgt
      · -- `addVal v x < 0` => both `x⁻¹` and `(x - 1)⁻¹` lie in `𝔪_L ⊆ wp(L)`!
        left
        have h1_gt : HasValGt v x⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hx0]; linarith)
        have hxm1_add := addVal_add_eq_of_hasValGt v hx0 (y := (-1 : L))
          (Or.inr (by rw [addVal_neg, addVal_one]; exact hlt))
        have hxm1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
        have hxm1_val : addVal v (x - 1) = addVal v x := by
          have : x - 1 = x + (-1) := by ring
          rw [this]; exact hxm1_add.2
        have h2_gt : HasValGt v (x - 1)⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hxm1_ne, hxm1_val]; linarith)
        have hw1 : InWP p x⁻¹ := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr h1_gt)
        have hw2 : InWP p (x - 1)⁻¹ := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr h2_gt)
        refine ⟨?_, ?_⟩
        · have hrew : α = x⁻¹ - (x⁻¹ - α) := by ring
          rw [hrew]; exact inWP_sub p hw1 hα
        · have hrew : β = (x - 1)⁻¹ - ((x - 1)⁻¹ - β) := by ring
          rw [hrew]; exact inWP_sub p hw2 hβ
      · -- `addVal v x = 0`: lift residue `u : ZMod p`!
        obtain ⟨u, hu_gt⟩ := hResFp x (Or.inr (le_of_eq heq.symm))
        by_cases hu0 : u = 0
        · subst hu0; rw [zcast_zero, sub_zero] at hu_gt
          rcases hu_gt with h0 | hgt0
          · exact (hx0 h0).elim
          · linarith
        · by_cases hu1 : u = 1
          · -- `x ≡ 1 (mod 𝔪_L)` => `x⁻¹ ≡ 1 (mod 𝔪_L)`!
            right; right; left
            subst hu1; rw [zcast_one_eq] at hu_gt
            have hinv_sub : (1 : L) - x⁻¹ = x⁻¹ * (x - 1) := by field_simp [hx0]
            have hinv_ge : HasValGe v x⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hx0, heq, neg_zero])
            have h1_eq : ASEq p 1 x⁻¹ := by
              rw [ASEq, hinv_sub]
              exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v hinv_ge hu_gt))
            exact asEq_trans p h1_eq hα
          · -- `u ≠ 0 ∧ u ≠ 1`: both `x⁻¹ ≡ u⁻¹` and `(x - 1)⁻¹ ≡ (u - 1)⁻¹ (mod 𝔪_L)`!
            right; right; right
            refine ⟨u, hu0, hu1, ?_, ?_⟩
            · have hzu_ne := zcast_ne_zero_of_ne (L := L) p hu0
              have hinv_sub : zcast p u⁻¹ - x⁻¹ = (x⁻¹ * (zcast p u)⁻¹) * (x - zcast p u) := by
                rw [← zcast_inv_eq p hu0]; field_simp [hx0, hzu_ne]
              have hge : HasValGe v (x⁻¹ * (zcast p u)⁻¹) 0 := by
                have h1 : HasValGe v x⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hx0, heq, neg_zero])
                have h2 : HasValGe v (zcast p u)⁻¹ 0 :=
                  Or.inr (by rw [CoupledAS.addVal_inv v hzu_ne, addVal_zcast_eq_zero_of_ne v p hu0, neg_zero])
                simpa using CoupledAS.hasValGe_mul v h1 h2
              have h1_eq : ASEq p (zcast p u⁻¹) x⁻¹ := by
                rw [ASEq, hinv_sub]
                exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v hge hu_gt))
              exact asEq_trans p h1_eq hα
            · have hum1_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
              have hzum1_ne := zcast_ne_zero_of_ne (L := L) p hum1_ne
              have hzum1_eq : (zcast p (u - 1) : L) = zcast p u - 1 := by
                unfold zcast; rw [map_sub, map_one]
              have hxm1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
              have hdiff_gt : HasValGt v ((x - 1) - zcast p (u - 1)) 0 := by
                have : (x - 1) - (zcast p (u - 1) : L) = x - zcast p u := by rw [hzum1_eq]; ring
                rwa [this]
              have hxm1_val : addVal v (x - 1) = 0 := by
                have hrew : x - 1 = zcast p (u - 1) + ((x - 1) - zcast p (u - 1)) := by ring
                have hadd := addVal_add_eq_of_hasValGt v hzum1_ne
                  (by rw [addVal_zcast_eq_zero_of_ne v p hum1_ne]; exact hdiff_gt)
                rw [← hrew] at hadd; rw [hadd.2, addVal_zcast_eq_zero_of_ne v p hum1_ne]
              have hinv_sub : zcast p (u - 1)⁻¹ - (x - 1)⁻¹ =
                  ((x - 1)⁻¹ * (zcast p (u - 1))⁻¹) * ((x - 1) - zcast p (u - 1)) := by
                rw [← zcast_inv_eq p hum1_ne]; field_simp [hxm1_ne, hzum1_ne]
              have hge : HasValGe v ((x - 1)⁻¹ * (zcast p (u - 1))⁻¹) 0 := by
                have h1 : HasValGe v (x - 1)⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hxm1_ne, hxm1_val, neg_zero])
                have h2 : HasValGe v (zcast p (u - 1))⁻¹ 0 :=
                  Or.inr (by rw [CoupledAS.addVal_inv v hzum1_ne, addVal_zcast_eq_zero_of_ne v p hum1_ne, neg_zero])
                simpa using CoupledAS.hasValGe_mul v h1 h2
              have h2_eq : ASEq p (zcast p (u - 1)⁻¹) (x - 1)⁻¹ := by
                rw [ASEq, hinv_sub]
                exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v hge hdiff_gt))
              exact asEq_trans p h2_eq hβ
      · -- `addVal v x > 0` => `(x - 1)⁻¹ ≡ -1 (mod 𝔪_L)`!
        right; left
        have hxm1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
        have hxm1_val : addVal v (x - 1) = 0 := by
          have hrew : x - 1 = (-1) + x := by ring
          have hadd := addVal_add_eq_of_hasValGt v (neg_ne_zero.mpr (one_ne_zero (α := L))) (y := x)
            (Or.inr (by rw [addVal_neg, addVal_one]; exact hgt))
          rw [← hrew] at hadd; rw [hadd.2, addVal_neg, addVal_one]
        have hinv_sub : (-1 : L) - (x - 1)⁻¹ = -(x - 1)⁻¹ * x := by field_simp [hxm1_ne]; ring
        have hge : HasValGe v (-(x - 1)⁻¹) 0 :=
          CoupledAS.hasValGe_neg v (Or.inr (by rw [CoupledAS.addVal_inv v hxm1_ne, hxm1_val, neg_zero]))
        have h_eq : ASEq p (-1) (x - 1)⁻¹ := by
          rw [ASEq, hinv_sub]
          exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v hge (Or.inr hgt)))
        exact asEq_trans p h_eq hβ
    · rintro (⟨hα, hβ⟩ | hβ | hα | ⟨u, hu0, hu1, hα, hβ⟩)
      · -- Stratum 1: `x := π⁻¹`!
        have hne0 : π⁻¹ ≠ 0 := inv_ne_zero hπ_ne
        have hne1 : π⁻¹ ≠ 1 := by
          intro h1
          have := congrArg (addVal v) h1
          rw [CoupledAS.addVal_inv v hπ_ne, addVal_one] at this; linarith
        refine ⟨π⁻¹, hne0, hne1, ?_, ?_⟩
        · rw [inv_inv]; exact inWP_sub p (hHensel π hπ_lt1) hα
        · have hxm1_ne : π⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hne1
          have hxm1_val : addVal v (π⁻¹ - 1) = -addVal v π := by
            have hrew : π⁻¹ - 1 = π⁻¹ + (-1) := by ring
            have hadd := addVal_add_eq_of_hasValGt v hne0 (y := (-1 : L))
              (Or.inr (by rw [CoupledAS.addVal_inv v hπ_ne, addVal_neg, addVal_one]; linarith))
            rw [← hrew] at hadd; rw [hadd.2, CoupledAS.addVal_inv v hπ_ne]
          have hgt : HasValGt v (π⁻¹ - 1)⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hxm1_ne, hxm1_val]; linarith)
          exact inWP_sub p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hgt)) hβ
      · -- Stratum 2: pick `y` with `addVal v y < 0`, `ASEq p y α`, set `x := y⁻¹`!
        obtain ⟨y, hy_ne, hy_neg, hy_α⟩ := hneg_surj α
        have hx0 : y⁻¹ ≠ 0 := inv_ne_zero hy_ne
        have hx_pos : 0 < addVal v y⁻¹ := by rw [CoupledAS.addVal_inv v hy_ne]; linarith
        have hx1 : y⁻¹ ≠ 1 := by intro h1; rw [h1, addVal_one] at hx_pos; linarith
        refine ⟨y⁻¹, hx0, hx1, by rwa [inv_inv], ?_⟩
        have hxm1_ne : y⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hx1
        have hxm1_val : addVal v (y⁻¹ - 1) = 0 := by
          have hrew : y⁻¹ - 1 = (-1) + y⁻¹ := by ring
          have hadd := addVal_add_eq_of_hasValGt v (neg_ne_zero.mpr (one_ne_zero (α := L))) (y := y⁻¹)
            (Or.inr (by rw [addVal_neg, addVal_one]; exact hx_pos))
          rw [← hrew] at hadd; rw [hadd.2, addVal_neg, addVal_one]
        have hinv_sub : (y⁻¹ - 1)⁻¹ - (-1 : L) = (y⁻¹ - 1)⁻¹ * y⁻¹ := by
          apply mul_left_cancel₀ hxm1_ne
          rw [mul_sub, mul_inv_cancel₀ hxm1_ne, ← mul_assoc, mul_inv_cancel₀ hxm1_ne]
          ring
        have hge : HasValGe v (y⁻¹ - 1)⁻¹ 0 := Or.inr (by rw [CoupledAS.addVal_inv v hxm1_ne, hxm1_val, neg_zero])
        have h_eq : ASEq p (y⁻¹ - 1)⁻¹ (-1) := by
          rw [ASEq, hinv_sub]
          exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v hge (Or.inr hx_pos)))
        exact asEq_trans p h_eq hβ
      · -- Stratum 3: pick `y` with `addVal v y < 0`, `ASEq p y β`, set `x := 1 + y⁻¹`!
        obtain ⟨y, hy_ne, hy_neg, hy_β⟩ := hneg_surj β
        have hyinv_pos : 0 < addVal v y⁻¹ := by rw [CoupledAS.addVal_inv v hy_ne]; linarith
        have hadd := addVal_add_eq_of_hasValGt v (one_ne_zero (α := L)) (y := y⁻¹)
          (Or.inr (by rw [addVal_one]; exact hyinv_pos))
        have hx0 : 1 + y⁻¹ ≠ 0 := hadd.1
        have hx_val : addVal v (1 + y⁻¹) = 0 := by rw [hadd.2, addVal_one]
        have hx1 : 1 + y⁻¹ ≠ 1 := by intro h; exact inv_ne_zero hy_ne (by linear_combination h)
        refine ⟨1 + y⁻¹, hx0, hx1, ?_, ?_⟩
        · have hinv_sub : (1 + y⁻¹)⁻¹ - 1 = -(1 + y⁻¹)⁻¹ * y⁻¹ := by
            apply mul_left_cancel₀ hx0
            rw [mul_sub, mul_inv_cancel₀ hx0, ← mul_assoc, mul_neg, mul_inv_cancel₀ hx0]
            ring
          have hge : HasValGe v (-(1 + y⁻¹)⁻¹) 0 :=
            CoupledAS.hasValGe_neg v (Or.inr (by rw [CoupledAS.addVal_inv v hx0, hx_val, neg_zero]))
          have h_eq : ASEq p (1 + y⁻¹)⁻¹ 1 := by
            rw [ASEq, hinv_sub]
            exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v hge (Or.inr hyinv_pos)))
          exact asEq_trans p h_eq hα
        · have hrew : (1 + y⁻¹ - 1)⁻¹ = y := by simp
          rwa [hrew]
      · -- Stratum 4: `x := zcast p u`!
        have hx0 : (zcast p u : L) ≠ 0 := zcast_ne_zero_of_ne p hu0
        have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
        have hx1 : (zcast p u : L) ≠ 1 := by
          intro h1
          have h0 : (zcast p (u - 1) : L) = 0 := by unfold zcast; rw [map_sub, map_one]; exact sub_eq_zero.mpr h1
          exact zcast_ne_zero_of_ne p hum1 h0
        refine ⟨zcast p u, hx0, hx1, ?_, ?_⟩
        · rwa [zcast_inv_eq p hu0]
        · have hsub : (zcast p u : L) - 1 = zcast p (u - 1) := by unfold zcast; rw [map_sub, map_one]
          rw [hsub, zcast_inv_eq p hum1]; exact hβ
  refine ⟨hchar, fun α₀ hα₀ => ?_⟩
  refine ⟨(hchar 1 (-1)).mpr (Or.inr (Or.inl (asEq_refl p _))),
          (hchar α₀ (-1)).mpr (Or.inr (Or.inl (asEq_refl p _))),
          (hchar 1 α₀).mpr (Or.inr (Or.inr (Or.inl (asEq_refl p _)))), ?_⟩
  rw [hchar]
  rintro (⟨h0, _⟩ | hneg1 | h1 | ⟨u, _, _, hu, _⟩)
  · exact hα₀ 0 (by rw [zcast_zero]; exact asEq_symm p (by simpa [ASEq] using h0))
  · exact hα₀ (-1) (by rwa [zcast_neg_one_eq])
  · exact hα₀ 1 (by rwa [zcast_one_eq])
  · exact hα₀ u⁻¹ hu

/-- **THEOREM 4B (Pole-Free Global Rational Non-Affine Break — `(X, 1/(℘(X) - 1))` on ALL of `L`):**
Over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)`, nontrivial valuation,
and residue field `𝔽_p`:
1. `wp p x - 1 ≠ 0` for **EVERY** `x ∈ L` (zero poles in `L`!).
2. The exact `W_1`-image of `(X, (℘(X) - 1)⁻¹)` on all of `L` is:
   `(L / ℘(L)) × {[0]}  ∪  (𝔽_p / ℘) × {[-1]}`!
3. Whenever `∃ α₀ ∉ 𝔽_p + ℘(L)`, `([0], [0])`, `([α₀], [0])`, `([0], [-1])` are ALL attained
   while `([α₀], [-1])` is **NOT** attained (strictly non-affine for ALL `p ≥ 2`!). -/
theorem rational_unramified_wp_denom_exact_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - zcast p c) 0) :
    (∀ x : L, wp p x - 1 ≠ 0) ∧
    (∀ α β : L, (∃ x : L, ASEq p x α ∧ ASEq p (wp p x - 1)⁻¹ β) ↔
      InWP p β ∨ (ASEq p (-1) β ∧ ∃ c : ZMod p, ASEq p (zcast p c) α)) ∧
    (∀ α₀ : L, (∀ c : ZMod p, ¬ ASEq p (zcast p c) α₀) →
      (∃ x : L, ASEq p x 0 ∧ ASEq p (wp p x - 1)⁻¹ 0) ∧
      (∃ x : L, ASEq p x α₀ ∧ ASEq p (wp p x - 1)⁻¹ 0) ∧
      (∃ x : L, ASEq p x 0 ∧ ASEq p (wp p x - 1)⁻¹ (-1)) ∧
      (¬ ∃ x : L, ASEq p x α₀ ∧ ASEq p (wp p x - 1)⁻¹ (-1))) := by
  have h1_not_wp : ¬ InWP p (1 : L) := by
    rw [← zcast_one_eq (L := L) p, inWP_zcast_iff_eq_zero v p hResFp]
    exact one_ne_zero
  have hpole_free : ∀ x : L, wp p x - 1 ≠ 0 := fun x h0 => h1_not_wp ⟨x, sub_eq_zero.mp h0⟩
  obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  have hneg_surj : ∀ γ : L, ∃ x : L, x ≠ 0 ∧ addVal v x < 0 ∧ ASEq p x γ := by
    intro γ
    have hinv_ne : π⁻¹ ≠ 0 := inv_ne_zero hπ_ne
    have hinv_val : addVal v π⁻¹ = -addVal v π := CoupledAS.addVal_inv v hπ_ne
    obtain ⟨x, hx_ball, hx_sol⟩ := linear_ball_surjective v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
      (one_ne_zero (α := L)) π⁻¹ (-addVal v π) (by rw [addVal_one]; linarith) γ
    have hrew : x = π⁻¹ + (x - π⁻¹) := by ring
    obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hinv_ne (by rwa [hinv_val])
    rw [← hrew] at hne hval
    exact ⟨x, hne, by rw [hval, hinv_val]; linarith, by simpa using hx_sol⟩
  have hchar : ∀ α β : L, (∃ x : L, ASEq p x α ∧ ASEq p (wp p x - 1)⁻¹ β) ↔
      InWP p β ∨ (ASEq p (-1) β ∧ ∃ c : ZMod p, ASEq p (zcast p c) α) := by
    intro α β; constructor
    · rintro ⟨x, hα, hβ⟩
      by_cases hge : HasValGe v x 0
      · -- `v(x) ≥ 0`: `x = c + m`, `wp p x = wp p m ∈ 𝔪_L`, so `(wp p x - 1)⁻¹ ≡ -1 (mod 𝔪_L)`!
        right
        obtain ⟨c, hc_gt⟩ := hResFp x hge
        have hm_wp_gt : HasValGt v (wp p x) 0 := by
          have hwp_eq : wp p x = wp p (x - zcast p c) := by
            have h1 : x = zcast p c + (x - zcast p c) := by ring
            conv_lhs => rw [h1]
            rw [wp_add, wp_zcast_eq, zero_add]
          rw [hwp_eq]
          unfold wp
          exact hasValGt_sub v (by simpa using hasValGt_pow v hc_gt (Fact.out : p.Prime).one_le) hc_gt
        have hden_ne : wp p x - 1 ≠ 0 := hpole_free x
        have hden_val : addVal v (wp p x - 1) = 0 := by
          have hrew : wp p x - 1 = (-1) + wp p x := by ring
          have hadd := addVal_add_eq_of_hasValGt v (neg_ne_zero.mpr (one_ne_zero (α := L))) (y := wp p x)
            (by rw [addVal_neg, addVal_one]; exact hm_wp_gt)
          rw [← hrew] at hadd; rw [hadd.2, addVal_neg, addVal_one]
        have hinv_sub : (-1 : L) - (wp p x - 1)⁻¹ = -(wp p x - 1)⁻¹ * wp p x := by
          field_simp [hden_ne]; ring
        have hinv_ge : HasValGe v (-(wp p x - 1)⁻¹) 0 :=
          CoupledAS.hasValGe_neg v (Or.inr (by rw [CoupledAS.addVal_inv v hden_ne, hden_val, neg_zero]))
        have hβ_eq : ASEq p (-1) β := asEq_trans p (by
          rw [ASEq, hinv_sub]
          exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v hinv_ge hm_wp_gt))) hβ
        have hα_eq : ASEq p (zcast p c) α :=
          asEq_trans p (asEq_symm p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hc_gt))) hα
        exact ⟨hβ_eq, c, hα_eq⟩
      · -- `v(x) < 0`: `v(wp p x - 1) = p * v(x) < 0`, so `(wp p x - 1)⁻¹ ∈ 𝔪_L ⊆ wp(L)`!
        left
        have hx_ne : x ≠ 0 := fun h0 => hge (Or.inl h0)
        have hx_neg : addVal v x < 0 := by
          by_contra hnonneg; push Not at hnonneg; exact hge (Or.inr hnonneg)
        obtain ⟨hwp_ne, hwp_val⟩ := addVal_wp_of_neg v p hx_ne hx_neg
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hwp_neg : addVal v (wp p x) < 0 := by rw [hwp_val]; nlinarith
        have hden_add := addVal_add_eq_of_hasValGt v hwp_ne (y := (-1 : L))
          (Or.inr (by rw [addVal_neg, addVal_one]; exact hwp_neg))
        have hden_ne : wp p x - 1 ≠ 0 := hpole_free x
        have hden_val : addVal v (wp p x - 1) = addVal v (wp p x) := by
          have : wp p x - 1 = wp p x + (-1) := by ring
          rw [this]; exact hden_add.2
        have hinv_gt : HasValGt v (wp p x - 1)⁻¹ 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv v hden_ne, hden_val]; linarith)
        have hw : InWP p (wp p x - 1)⁻¹ := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hinv_gt)
        have : β = (wp p x - 1)⁻¹ - ((wp p x - 1)⁻¹ - β) := by ring
        rw [this]; exact inWP_sub p hw hβ
    · rintro (hβ | ⟨hβ, c, hα⟩)
      · obtain ⟨x, hx_ne, hx_neg, hx_α⟩ := hneg_surj α
        refine ⟨x, hx_α, ?_⟩
        obtain ⟨hwp_ne, hwp_val⟩ := addVal_wp_of_neg v p hx_ne hx_neg
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hwp_neg : addVal v (wp p x) < 0 := by rw [hwp_val]; nlinarith
        have hden_add := addVal_add_eq_of_hasValGt v hwp_ne (y := (-1 : L))
          (Or.inr (by rw [addVal_neg, addVal_one]; exact hwp_neg))
        have hden_ne : wp p x - 1 ≠ 0 := hpole_free x
        have hden_val : addVal v (wp p x - 1) = addVal v (wp p x) := by
          have : wp p x - 1 = wp p x + (-1) := by ring
          rw [this]; exact hden_add.2
        have hinv_gt : HasValGt v (wp p x - 1)⁻¹ 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv v hden_ne, hden_val]; linarith)
        exact inWP_sub p (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hinv_gt)) hβ
      · refine ⟨zcast p c, hα, ?_⟩
        rw [wp_zcast_eq]; simpa using hβ
  refine ⟨hpole_free, hchar, fun α₀ hα₀ => ?_⟩
  refine ⟨(hchar 0 0).mpr (Or.inl (inWP_zero p)),
          (hchar α₀ 0).mpr (Or.inl (inWP_zero p)),
          (hchar 0 (-1)).mpr (Or.inr ⟨asEq_refl p _, 0, by rw [zcast_zero]; exact asEq_refl p _⟩), ?_⟩
  rw [hchar]
  rintro (hneg1_wp | ⟨_, c, hc⟩)
  · exact h1_not_wp (by simpa using inWP_neg p hneg1_wp)
  · exact hα₀ c hc

/-- **THEOREM 4C (Pole-Heisenberg Sharp Valuation Threshold on `𝔪_L \ {0}` & Failure of Quotient Descent):**
Over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)` and nontrivial valuation
(ALL primes `p ≥ 2`, ZERO Hensel-root hypothesis!), consider the 2-step coupled pole-Heisenberg system
on the punctured ball `x ∈ 𝔪_L \ {0}`:
$$\wp(z_1) = x^{-1} - \alpha, \qquad z_1 x \equiv_{\wp} \beta.$$
1. **Integer Regime (`v(α) ≥ 0`):** The Row-2 image is the **exact singleton `{[0]}`** (`β ∈ ℘(L)`).
2. **Pole Regime (`v(α) < 0`):** The Row-2 image **SURJECTS ONTO ALL OF `L / ℘(L)`**!
   (Proved uniformly via `k = 3`, `u = -(α^{1/p} + α^{1/p²} + α^{1/p³})`, `C = α^{1/p³}`,
   `r_δ = (3/4)(p² - 2) η` + linear open-ball surjectivity on `δ ↦ (u/C² - (u/C²)^{1/p}) δ`!)
3. **Failure of Quotient Descent to `(L / ℘(L))²`:** Even though `α₁ = 0` and `α₂ = ℘(π⁻¹)` represent
   the **EXACT SAME class `[0] ∈ L / ℘(L)`**, `α₁` collapses Row 2 to `{[0]}` while `α₂` surjects
   Row 2 onto ALL of `L / ℘(L)`! -/
theorem pole_heisenberg_punctured_mL_sharp_threshold [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1) :
    (∀ α : L, HasValGe v α 0 →
      ∀ β : L, (∃ x z₁ : L, x ≠ 0 ∧ HasValGt v x 0 ∧ wp p z₁ = x⁻¹ - α ∧ ASEq p (z₁ * x) β) ↔
        InWP p β) ∧
    (∀ α : L, ¬ HasValGe v α 0 →
      ∀ β : L, ∃ x z₁ : L, x ≠ 0 ∧ HasValGt v x 0 ∧ wp p z₁ = x⁻¹ - α ∧ ASEq p (z₁ * x) β) ∧
    (∃ α₁ α₂ : L, ASEq p α₁ α₂ ∧
      (∀ β : L, (∃ x z₁ : L, x ≠ 0 ∧ HasValGt v x 0 ∧ wp p z₁ = x⁻¹ - α₁ ∧ ASEq p (z₁ * x) β) ↔ InWP p β) ∧
      (∀ β : L, ∃ x z₁ : L, x ≠ 0 ∧ HasValGt v x 0 ∧ wp p z₁ = x⁻¹ - α₂ ∧ ASEq p (z₁ * x) β)) := by
  obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  -- Part 1: `HasValGe v α 0` => exact singleton `{[0]}`!
  have hpart1 : ∀ α : L, HasValGe v α 0 →
      ∀ β : L, (∃ x z₁ : L, x ≠ 0 ∧ HasValGt v x 0 ∧ wp p z₁ = x⁻¹ - α ∧ ASEq p (z₁ * x) β) ↔
        InWP p β := by
    intro α hα_ge β; constructor
    · rintro ⟨x, z₁, hx_ne, hx_gt0, hwp_eq, hβ⟩
      have hx_pos : 0 < addVal v x := hx_gt0.resolve_left hx_ne
      have hxinv_ne : x⁻¹ ≠ 0 := inv_ne_zero hx_ne
      have hxinv_val : addVal v x⁻¹ = -addVal v x := CoupledAS.addVal_inv v hx_ne
      have hα_gt : HasValGt v (-α) (addVal v x⁻¹) := by
        rcases CoupledAS.hasValGe_neg v hα_ge with h0 | hge
        · exact Or.inl h0
        · exact Or.inr (by rw [hxinv_val]; linarith)
      have hdiff_add := addVal_add_eq_of_hasValGt v hxinv_ne hα_gt
      have hwp_val : addVal v (wp p z₁) = -addVal v x := by
        have hrew : wp p z₁ = x⁻¹ + (-α) := by rw [hwp_eq]; ring
        rw [hrew, hdiff_add.2, hxinv_val]
      have hwp_ne : wp p z₁ ≠ 0 := by
        have hrew : wp p z₁ = x⁻¹ + (-α) := by rw [hwp_eq]; ring
        rw [hrew]; exact hdiff_add.1
      have hz₁_ne : z₁ ≠ 0 := fun h0 => hwp_ne (by rw [h0, wp_zero])
      have hz₁_neg : addVal v z₁ < 0 := by
        by_contra hnonneg; push Not at hnonneg
        have hge0 : HasValGe v (wp p z₁) 0 :=
          CoupledAS.hasValGe_sub v (by simpa using CoupledAS.hasValGe_pow v (Or.inr hnonneg) p) (Or.inr hnonneg)
        have := hge0.resolve_left hwp_ne
        linarith
      have hwp_z₁ := (addVal_wp_of_neg v p hz₁_ne hz₁_neg).2
      have hprod_gt : HasValGt v (z₁ * x) 0 := by
        right; rw [addVal_mul v hz₁_ne hx_ne]; nlinarith
      have hprod_wp : InWP p (z₁ * x) := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hprod_gt)
      have hrew : β = z₁ * x - (z₁ * x - β) := by ring
      rw [hrew]; exact inWP_sub p hprod_wp hβ
    · intro hβ_wp
      -- Pick `z₁ := π⁻¹`: `v(wp p π⁻¹) = -p v(π) < 0 ≤ v(α)`, so `x := (wp p π⁻¹ + α)⁻¹ ∈ 𝔪_L \ {0}`!
      have hz_ne : π⁻¹ ≠ 0 := inv_ne_zero hπ_ne
      have hz_neg : addVal v π⁻¹ < 0 := by rw [CoupledAS.addVal_inv v hπ_ne]; linarith
      obtain ⟨hwp_ne, hwp_val⟩ := addVal_wp_of_neg v p hz_ne hz_neg
      have hwp_neg : addVal v (wp p π⁻¹) < 0 := by rw [hwp_val]; nlinarith
      have hα_gt : HasValGt v α (addVal v (wp p π⁻¹)) := by
        rcases hα_ge with h0 | hge
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      obtain ⟨hden_ne, hden_val⟩ := addVal_add_eq_of_hasValGt v hwp_ne hα_gt
      let x : L := (wp p π⁻¹ + α)⁻¹
      have hx_ne : x ≠ 0 := inv_ne_zero hden_ne
      have hx_val : addVal v x = -addVal v (wp p π⁻¹) := by
        dsimp only [x]; rw [CoupledAS.addVal_inv v hden_ne, hden_val]
      have hx_gt0 : HasValGt v x 0 := Or.inr (by linarith)
      have hprod_gt : HasValGt v (π⁻¹ * x) 0 := by
        right; rw [addVal_mul v hz_ne hx_ne, hx_val, hwp_val]; nlinarith
      have hprod_wp : InWP p (π⁻¹ * x) := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hprod_gt)
      refine ⟨x, π⁻¹, hx_ne, hx_gt0, ?_, inWP_sub p hprod_wp hβ_wp⟩
      dsimp only [x]; rw [inv_inv]; ring
  -- Part 2: `¬ HasValGe v α 0` (`α ≠ 0 ∧ addVal v α < 0`) => FULL SURJECTION onto ALL of `L / wp(L)`!
  have hpart2 : ∀ α : L, ¬ HasValGe v α 0 →
      ∀ β : L, ∃ x z₁ : L, x ≠ 0 ∧ HasValGt v x 0 ∧ wp p z₁ = x⁻¹ - α ∧ ASEq p (z₁ * x) β := by
    intro α hα_notge β
    have hα_ne : α ≠ 0 := fun h0 => hα_notge (Or.inl h0)
    have hα_neg : addVal v α < 0 := by
      by_contra hnonneg; push Not at hnonneg; exact hα_notge (Or.inr hnonneg)
    let M : ℝ := -addVal v α
    have hM_pos : 0 < M := by dsimp only [M]; linarith
    let η : ℝ := M / ((p : ℝ) ^ 3)
    have hη_pos : 0 < η := div_pos hM_pos (by positivity)
    -- Set `f₁ := α^{1/p}`, `f₂ := α^{1/p²}`, `C := α^{1/p³}`, `u := -(f₁ + f₂ + C)`!
    let f₁ : L := frobInv p 1 α
    let f₂ : L := frobInv p 2 α
    let C : L := frobInv p 3 α
    let u : L := -(f₁ + f₂ + C)
    have hp2sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hp_sq_sub_pos : (0 : ℝ) < ((p : ℝ) ^ 2 - 2) * η := mul_pos (by linarith) hη_pos
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0; dsimp only [f₁] at h0; apply hα_ne
      rw [← frobInv_pow_p_iter p 1 α, h0]; exact zero_pow (pow_ne_zero 1 (Fact.out : p.Prime).ne_zero)
    have hf₂_ne : f₂ ≠ 0 := by
      intro h0; dsimp only [f₂] at h0; apply hα_ne
      rw [← frobInv_pow_p_iter p 2 α, h0]; exact zero_pow (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
    have hC_ne : C ≠ 0 := by
      intro h0; dsimp only [C] at h0; apply hα_ne
      rw [← frobInv_pow_p_iter p 3 α, h0]; exact zero_pow (pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
    have hf₁_val : addVal v f₁ = -((p : ℝ) ^ 2) * η := by
      dsimp only [f₁, η, M]; rw [addVal_frobInv v p 1 hα_ne]; field_simp
    have hf₂_val : addVal v f₂ = -(p : ℝ) * η := by
      dsimp only [f₂, η, M]; rw [addVal_frobInv v p 2 hα_ne]; field_simp
    have hC_val : addVal v C = -η := by
      dsimp only [C, η, M]; rw [addVal_frobInv v p 3 hα_ne]; field_simp
    have hu_add : u ≠ 0 ∧ addVal v u = -((p : ℝ) ^ 2) * η := by
      have h23_gt : HasValGt v (f₂ + C) (addVal v f₁) := by
        apply hasValGt_add v
        · right; rw [hf₁_val, hf₂_val]
          have : (p : ℝ) * η < ((p : ℝ) ^ 2) * η := mul_lt_mul_of_pos_right (by nlinarith) hη_pos
          linarith
        · right; rw [hf₁_val, hC_val]
          have : η < ((p : ℝ) ^ 2) * η := lt_mul_of_one_lt_left hη_pos (by linarith)
          linarith
      have hsum := addVal_add_eq_of_hasValGt v hf₁_ne h23_gt
      have hu_rew : u = -(f₁ + (f₂ + C)) := by dsimp only [u]; ring
      refine ⟨by rw [hu_rew]; exact neg_ne_zero.mpr hsum.1, ?_⟩
      rw [hu_rew, addVal_neg, hsum.2, hf₁_val]
    have hu_ne : u ≠ 0 := hu_add.1
    have hu_val : addVal v u = -((p : ℝ) ^ 2) * η := hu_add.2
    -- Key telescoping identity: `wp p u + α = C`!
    have hwp_u : wp p u + α = C := by
      have h1 : f₁ ^ p = α := by simpa using frobInv_pow_p_iter p 1 α
      have h2 : f₂ ^ p = f₁ := by
        dsimp only [f₂, f₁]; rw [show (2 : ℕ) = 1 + 1 from rfl, frobInv_succ]
        exact frobeniusEquiv_symm_pow_p L p (frobInv p 1 α)
      have h3 : C ^ p = f₂ := by
        dsimp only [C, f₂]; rw [show (3 : ℕ) = 2 + 1 from rfl, frobInv_succ]
        exact frobeniusEquiv_symm_pow_p L p (frobInv p 2 α)
      have hwp_sum : wp p (f₁ + f₂ + C) = α - C := by
        rw [wp_add, wp_add]
        unfold wp; rw [h1, h2, h3]; ring
      have hwp_neg : wp p u = -(wp p (f₁ + f₂ + C)) := by
        dsimp only [u]; rw [← zero_sub, wp_sub, wp_zero, zero_sub]
      rw [hwp_neg, hwp_sum]; ring
    -- Linearized coefficient `A := u / C^2 - frobInv p 1 (u / C^2)` has exact val `-(p² - 2) * η < 0`!
    let K : L := u / (C ^ 2)
    have hK_ne : K ≠ 0 := div_ne_zero hu_ne (pow_ne_zero 2 hC_ne)
    have hK_val : addVal v K = -(((p : ℝ) ^ 2 - 2) * η) := by
      dsimp only [K]; rw [addVal_div_eq v hu_ne (pow_ne_zero 2 hC_ne), addVal_pow v hC_ne 2, hu_val, hC_val]
      push_cast; ring
    let A : L := K - frobInv p 1 K
    have hfK_ne : frobInv p 1 K ≠ 0 := by
      intro h0; apply hK_ne; rw [← frobInv_pow_p_iter p 1 K, h0]
      exact zero_pow (pow_ne_zero 1 (Fact.out : p.Prime).ne_zero)
    have hfK_val : addVal v (frobInv p 1 K) = -(((p : ℝ) ^ 2 - 2) * η) / (p : ℝ) := by
      rw [addVal_frobInv v p 1 hK_ne, hK_val]; simp
    have hA_add : A ≠ 0 ∧ addVal v A = -(((p : ℝ) ^ 2 - 2) * η) := by
      have hgt : HasValGt v (-frobInv p 1 K) (addVal v K) := by
        right; rw [addVal_neg, hfK_val, hK_val]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        rw [lt_div_iff₀ hp_pos]
        have : (((p : ℝ) ^ 2 - 2) * η) < (((p : ℝ) ^ 2 - 2) * η) * (p : ℝ) :=
          lt_mul_of_one_lt_right hp_sq_sub_pos (by linarith)
        linarith
      have h := addVal_add_eq_of_hasValGt v hK_ne hgt
      have hrew : A = K + (-frobInv p 1 K) := by dsimp only [A]; ring
      rw [hrew, h.2, hK_val]; exact ⟨h.1, rfl⟩
    -- Radius `r_δ := (3 / 4) * ((p^2 - 2) * η) > 0`: satisfies BOTH `v(A) + r_δ < 0` AND `2 r_δ > (p² - 3) η`!
    let r_δ : ℝ := (3 / 4 : ℝ) * (((p : ℝ) ^ 2 - 2) * η)
    have hr_pos : 0 < r_δ := by dsimp only [r_δ]; linarith
    have hAr_neg : addVal v A + r_δ < 0 := by rw [hA_add.2]; dsimp only [r_δ]; linarith
    obtain ⟨δ, hδ_ball, hδ_sol⟩ := linear_ball_surjective v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
      hA_add.1 0 r_δ hAr_neg (β - u / C)
    have hδ_gt : HasValGt v δ r_δ := by simpa using hδ_ball
    have hδ_gt0 : HasValGt v δ 0 := hasValGt_mono v hr_pos.le hδ_gt
    -- `w := wp p δ` has `HasValGt v w r_δ`!
    let w : L := wp p δ
    have hw_gt : HasValGt v w r_δ := by
      dsimp only [w]; unfold wp
      have hpow_gt : HasValGt v (δ ^ p) ((p : ℝ) * r_δ) := hasValGt_pow v hδ_gt (Fact.out : p.Prime).one_le
      exact hasValGt_sub v (hasValGt_mono v (by nlinarith) hpow_gt) hδ_gt
    have hw_gt_C : HasValGt v w (addVal v C) := hasValGt_mono v (by rw [hC_val]; linarith) hw_gt
    obtain ⟨hCw_ne, hCw_val⟩ := addVal_add_eq_of_hasValGt v hC_ne hw_gt_C
    -- Set `z₁ := u + δ` and `x := (C + w)⁻¹`!
    let z₁ : L := u + δ
    let x : L := (C + w)⁻¹
    have hx_ne : x ≠ 0 := inv_ne_zero hCw_ne
    have hx_val : addVal v x = η := by
      dsimp only [x]; rw [CoupledAS.addVal_inv v hCw_ne, hCw_val, hC_val, neg_neg]
    have hx_gt0 : HasValGt v x 0 := Or.inr (by rw [hx_val]; exact hη_pos)
    have hwp_z₁ : wp p z₁ = x⁻¹ - α := by
      dsimp only [z₁, x, w]; rw [inv_inv, wp_add]; linear_combination hwp_u
    refine ⟨x, z₁, hx_ne, hx_gt0, hwp_z₁, ?_⟩
    -- Exact algebraic decomposition: `z₁ * x - (u / C - K * w) = δ / (C + w) + u * w² / (C² * (C + w))`!
    have halg : z₁ * x - (u / C - K * w) = δ / (C + w) + (u * w ^ 2) / (C ^ 2 * (C + w)) := by
      dsimp only [z₁, x, K]
      field_simp [hC_ne, hCw_ne]; ring
    -- Error term 1: `v(δ / (C + w)) > r_δ + η > 0`!
    have herr1 : HasValGt v (δ / (C + w)) 0 := by
      rw [div_eq_mul_inv]
      have hinv_ge : HasValGe v (C + w)⁻¹ η := Or.inr (by rw [CoupledAS.addVal_inv v hCw_ne, hCw_val, hC_val, neg_neg])
      exact hasValGt_mono v (by linarith) (hasValGt_mul_of_gt_ge v hδ_gt hinv_ge)
    -- Error term 2: `v(u * w² / (C² (C + w))) > -p² η + 2 r_δ + 3 η = (1/2) p² η > 0`!
    have herr2 : HasValGt v ((u * w ^ 2) / (C ^ 2 * (C + w))) 0 := by
      rw [div_eq_mul_inv]
      have hw2_gt : HasValGt v (w ^ 2) ((2 : ℝ) * r_δ) := by
        simpa using hasValGt_pow v hw_gt (by decide : 1 ≤ 2)
      have hnum_gt : HasValGt v (u * w ^ 2) (addVal v u + (2 : ℝ) * r_δ) :=
        hasValGt_mul_of_ge_gt v (Or.inr (le_refl _)) hw2_gt
      have hden_inv_ge : HasValGe v (C ^ 2 * (C + w))⁻¹ (3 * η) := by
        right
        rw [CoupledAS.addVal_inv v (mul_ne_zero (pow_ne_zero 2 hC_ne) hCw_ne),
          addVal_mul v (pow_ne_zero 2 hC_ne) hCw_ne, addVal_pow v hC_ne 2, hCw_val, hC_val]
        push_cast; linarith
      have htot := hasValGt_mul_of_gt_ge v hnum_gt hden_inv_ge
      apply hasValGt_mono v _ htot
      rw [hu_val]; dsimp only [r_δ]; nlinarith
    have herr_wp : ASEq p (z₁ * x) (u / C - K * w) := by
      rw [ASEq, halg]
      exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (hasValGt_add v herr1 herr2))
    -- Modulo `wp(L)`: `-K * w = -K * δ^p + K * δ ≡_wp -frobInv 1 K * δ + K * δ = A * δ`!
    have hKw_as : ASEq p (-(K * w)) (A * δ) := by
      have h1 : ASEq p (K * δ ^ p) (frobInv p 1 K * δ) := by
        have h := asEq_frobInv p 1 (K * δ ^ p)
        have hfp : frobInv p 1 (K * δ ^ p) = frobInv p 1 K * δ := by
          rw [map_mul, frobInv_succ, frobInv_zero]
          congr 1
          change (frobeniusEquiv L p).symm (frobeniusEquiv L p δ) = δ
          exact (frobeniusEquiv L p).symm_apply_apply δ
        rwa [hfp] at h
      have hrew1 : -(K * w) = K * δ - K * δ ^ p := by dsimp only [w]; unfold wp; ring
      have hrew2 : A * δ = K * δ - frobInv p 1 K * δ := by dsimp only [A]; ring
      rw [hrew1, hrew2]
      exact asEq_sub p (asEq_refl p (K * δ)) h1
    have hstep2 : ASEq p (u / C - K * w) (u / C + A * δ) := by
      have : u / C - K * w = u / C + (-(K * w)) := by ring
      rw [this]; exact asEq_add p (asEq_refl p (u / C)) hKw_as
    have hstep3 : ASEq p (u / C + A * δ) β := by
      have h := asEq_add p (asEq_refl p (u / C)) hδ_sol
      simpa [add_sub_cancel] using h
    exact asEq_trans p herr_wp (asEq_trans p hstep2 hstep3)
  -- Part 3: Explicit descent failure via `α₁ = 0` vs `α₂ = wp p π⁻¹`!
  refine ⟨hpart1, hpart2, 0, wp p π⁻¹, ?_, hpart1 0 (hasValGe_zero v _), hpart2 (wp p π⁻¹) ?_⟩
  · exact ⟨-π⁻¹, by rw [zero_sub, ← zero_sub (π⁻¹), wp_sub, wp_zero, zero_sub]⟩
  · intro hge
    have hz_ne : π⁻¹ ≠ 0 := inv_ne_zero hπ_ne
    have hz_neg : addVal v π⁻¹ < 0 := by rw [CoupledAS.addVal_inv v hπ_ne]; linarith
    obtain ⟨hwp_ne, hwp_val⟩ := addVal_wp_of_neg v p hz_ne hz_neg
    have := hge.resolve_left hwp_ne
    rw [hwp_val] at this; nlinarith

end RationalAndPoleHeisenberg

/-! ## Section 5: The Exact Minimal `IP`, All-Order `IP_d`, Plane-Curve 1-Step `W_1` `IP`, `TP_2`, & Hahn `NTP_2` Boundary -/

section MinimalIPAndTP2Boundary

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- **Master Target-Realization Engine (`bilinear_wp_target_realization`):**
Over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)` and nontrivial
valuation: given ANY `N : ℕ`, ANY strictly valuation-increasing tuple `a : Fin N → L` of
nonzero elements, ANY lower bound `B < addVal v (a i)` (`∀ i`), and ANY Artin–Schreier target
vector `d : Fin N → L`, there exists `y : L` with `HasValGt v y B` realizing ALL `N` targets
simultaneously:
$$\forall i : \mathrm{Fin}\,N,\quad a_i^{-1} \cdot y \equiv_{\wp} d_i.$$ -/
theorem bilinear_wp_target_realization [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {N : ℕ} (a : Fin N → L) (ha : ∀ i : Fin N, a i ≠ 0)
    (hmono : ∀ i j : Fin N, i < j → addVal v (a i) < addVal v (a j))
    (B : ℝ) (hB : ∀ i : Fin N, B < addVal v (a i))
    (d : Fin N → L) :
    ∃ y : L, HasValGt v y B ∧ ∀ i : Fin N, ASEq p ((a i)⁻¹ * y) (d i) := by
  induction N with
  | zero => exact ⟨0, hasValGt_zero v B, fun i => Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨y₀, hy₀_gt, hy₀_sol⟩ := ih
      (fun i => a i.castSucc) (fun i => ha i.castSucc)
      (fun i j hij => hmono i.castSucc j.castSucc hij)
      (fun i => hB i.castSucc) (fun i => d i.castSucc)
    let r_δ : ℝ := if hN : N = 0 then B else addVal v (a ⟨N - 1, by omega⟩)
    have hr_B : B ≤ r_δ := by
      dsimp only [r_δ]
      split_ifs with hN
      · exact le_refl B
      · exact (hB ⟨N - 1, by omega⟩).le
    have hr_prev : ∀ i : Fin N, addVal v (a i.castSucc) ≤ r_δ := by
      intro i
      dsimp only [r_δ]
      split_ifs with hN
      · subst hN; exact Fin.elim0 i
      · have hle : i.1 ≤ N - 1 := by omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact (hmono i.castSucc ⟨N - 1, by omega⟩ (by simpa [Fin.lt_def] using hlt)).le
        · have hi_eq : i.castSucc = (⟨N - 1, by omega⟩ : Fin (N + 1)) := by ext; exact heq
          rw [hi_eq]
    have hr_last : r_δ < addVal v (a (Fin.last N)) := by
      dsimp only [r_δ]
      split_ifs with hN
      · exact hB (Fin.last N)
      · exact hmono ⟨N - 1, by omega⟩ (Fin.last N) (by simp [Fin.lt_def]; omega)
    have hlast_inv_ne : (a (Fin.last N))⁻¹ ≠ 0 := inv_ne_zero (ha (Fin.last N))
    have hrad : addVal v (a (Fin.last N))⁻¹ + r_δ < 0 := by
      rw [CoupledAS.addVal_inv v (ha (Fin.last N))]; linarith
    obtain ⟨δ, hδ_ball, hδ_sol⟩ := linear_ball_surjective v p hHensel hNontriv
      hlast_inv_ne 0 r_δ hrad (d (Fin.last N) - (a (Fin.last N))⁻¹ * y₀)
    have hδ_gt : HasValGt v δ r_δ := by simpa using hδ_ball
    refine ⟨y₀ + δ, hasValGt_add v hy₀_gt (hasValGt_mono v hr_B hδ_gt), fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [mul_add]
      have h := asEq_add p (asEq_refl p ((a (Fin.last N))⁻¹ * y₀)) hδ_sol
      simpa [add_sub_cancel] using h
    · rw [mul_add]
      have hinv_ge : HasValGe v (a j.castSucc)⁻¹ (-addVal v (a j.castSucc)) :=
        Or.inr (le_of_eq (CoupledAS.addVal_inv v (ha j.castSucc)).symm)
      have hpert_gt : HasValGt v ((a j.castSucc)⁻¹ * δ) 0 :=
        hasValGt_mono v (by linarith [hr_prev j]) (hasValGt_mul_of_ge_gt v hinv_ge hδ_gt)
      have hpert_wp : InWP p ((a j.castSucc)⁻¹ * δ) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hpert_gt)
      have hpert_eq : ASEq p ((a j.castSucc)⁻¹ * δ) 0 := by simpa [ASEq] using hpert_wp
      have h := asEq_add p (hy₀_sol j) hpert_eq
      simpa using h

/-- **THEOREM 5A (Exact Minimal Bilinear `W_1` `IP` Boundary — Sharp Equivalence with `L ≠ ℘(L)`):**
Over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)` and nontrivial valuation
(covering `𝔽_p((t))^perf`, its completion, AND the Hahn field `𝔽_p((t^{ℤ[1/p]}))`, all `p ≥ 2`!):
the single-equation bilinear `W_1` formula `Phi_IP(x; y) := InWP p (x * y)` has the
**Independence Property (IP)** (shattering arbitrarily large finite subsets via `y ∈ 𝔪_L`)
**IF AND ONLY IF** `L` is not Artin–Schreier closed (`∃ α₀, ¬ InWP p α₀`), matching
Kaplan–Scanlon–Wagner (2011) with ZERO Heisenberg nesting and ZERO valuation predicate! -/
theorem minimal_bilinear_W1_IP_shattering [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1) :
    (∀ N : ℕ, ∃ x : Fin N → L, ∀ S : Fin N → Prop,
      ∃ y : L, HasValGt v y 0 ∧ ∀ i : Fin N, InWP p (x i * y) ↔ S i) ↔
    (∃ α₀ : L, ¬ InWP p α₀) := by
  classical
  constructor
  · intro hIP
    obtain ⟨x, hx⟩ := hIP 1
    obtain ⟨y, _, hy⟩ := hx (fun _ => False)
    exact ⟨x 0 * y, (hy 0).not.mpr not_false⟩
  · rintro ⟨α₀, hα₀⟩ N
    obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
    have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
    let a : Fin N → L := fun i => π ^ (i.1 + 1)
    have ha_ne : ∀ i : Fin N, a i ≠ 0 := fun i => pow_ne_zero _ hπ_ne
    have hmono : ∀ i j : Fin N, i < j → addVal v (a i) < addVal v (a j) := by
      intro i j hij
      dsimp only [a]; rw [addVal_pow v hπ_ne, addVal_pow v hπ_ne]
      have hlt : ((i.1 + 1 : ℕ) : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
      exact mul_lt_mul_of_pos_right hlt hπ_pos
    have hB : ∀ i : Fin N, (0 : ℝ) < addVal v (a i) := by
      intro i; dsimp only [a]; rw [addVal_pow v hπ_ne]
      have hpos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
      exact mul_pos hpos hπ_pos
    refine ⟨fun i => (a i)⁻¹, fun S => ?_⟩
    let d : Fin N → L := fun i => if S i then 0 else α₀
    obtain ⟨y, hy_gt, hy_sol⟩ := bilinear_wp_target_realization v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
      a ha_ne hmono 0 hB d
    refine ⟨y, hy_gt, fun i => ?_⟩
    have hsol := hy_sol i
    by_cases hSi : S i
    · simp only [hSi, iff_true]
      have hd0 : d i = 0 := by simp [d, hSi]
      rw [hd0] at hsol; simpa [ASEq] using hsol
    · simp only [hSi, iff_false]
      have hdα : d i = α₀ := by simp [d, hSi]
      rw [hdα] at hsol
      intro hwp
      apply hα₀
      have hrew : α₀ = (a i)⁻¹ * y - ((a i)⁻¹ * y - α₀) := by ring
      rw [hrew]; exact inWP_sub p hwp hsol

/-- **Corollary 5A' (Punctured-Ball `y / a ∈ ℘(L)` `IP` on `(𝔪_L \ {0}) × 𝔪_L`):**
Both the parameter `a_i ∈ 𝔪_L \ {0}` and the witness `y ∈ 𝔪_L` live strictly inside the
maximal ideal `𝔪_L`, proving `IP` emerges immediately on the punctured ball `𝔪_L \ {0}` once
a multiplicative ratio `y / a` is permitted! -/
theorem minimal_punctured_ball_W1_IP_shattering [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotASClosed : ∃ α₀ : L, ¬ InWP p α₀)
    (N : ℕ) :
    ∃ a : Fin N → L, (∀ i : Fin N, a i ≠ 0 ∧ HasValGt v (a i) 0) ∧
      ∀ S : Fin N → Prop, ∃ y : L, HasValGt v y 0 ∧ ∀ i : Fin N, InWP p (y / a i) ↔ S i := by
  classical
  obtain ⟨α₀, hα₀⟩ := hNotASClosed
  obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  let a : Fin N → L := fun i => π ^ (i.1 + 1)
  have ha_ne : ∀ i : Fin N, a i ≠ 0 := fun i => pow_ne_zero _ hπ_ne
  have hB : ∀ i : Fin N, (0 : ℝ) < addVal v (a i) := fun i => by
    dsimp only [a]; rw [addVal_pow v hπ_ne]
    exact mul_pos (by positivity) hπ_pos
  have hmono : ∀ i j : Fin N, i < j → addVal v (a i) < addVal v (a j) := fun i j hij => by
    dsimp only [a]; rw [addVal_pow v hπ_ne, addVal_pow v hπ_ne]
    have hlt : ((i.1 + 1 : ℕ) : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
    exact mul_lt_mul_of_pos_right hlt hπ_pos
  refine ⟨a, fun i => ⟨ha_ne i, Or.inr (hB i)⟩, fun S => ?_⟩
  let d : Fin N → L := fun i => if S i then 0 else α₀
  obtain ⟨y, hy_gt, hy_sol⟩ := bilinear_wp_target_realization v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
    a ha_ne hmono 0 hB d
  refine ⟨y, hy_gt, fun i => ?_⟩
  have hdiv : y / a i = (a i)⁻¹ * y := by rw [div_eq_mul_inv, mul_comm]
  rw [hdiv]
  have hsol := hy_sol i
  by_cases hSi : S i
  · simp only [hSi, iff_true]
    have hd0 : d i = 0 := by simp [d, hSi]
    rw [hd0] at hsol; simpa [ASEq] using hsol
  · simp only [hSi, iff_false]
    have hdα : d i = α₀ := by simp [d, hSi]
    rw [hdα] at hsol
    intro hwp; apply hα₀
    have hrew : α₀ = (a i)⁻¹ * y - ((a i)⁻¹ * y - α₀) := by ring
    rw [hrew]; exact inWP_sub p hwp hsol

private lemma baseRadixSum_inj {d N : ℕ} :
    Function.Injective (fun idx : Fin d → Fin N =>
      ∑ r : Fin d, ((idx r).1 + 1) * (N + 1) ^ r.1) := by
  induction d with
  | zero => intro f g _; ext r; exact Fin.elim0 r
  | succ d ih =>
    intro f g hfg
    dsimp only at hfg
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hfg
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ'] at hfg
    have hfactor : ∀ h : Fin (d + 1) → Fin N,
        ∑ r : Fin d, ((h r.succ).1 + 1) * ((N + 1) * (N + 1) ^ r.1) =
        (N + 1) * ∑ r : Fin d, ((h r.succ).1 + 1) * (N + 1) ^ r.1 := fun h => by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hfactor f, hfactor g] at hfg
    have hf0_lt : (f 0).1 + 1 < N + 1 := Nat.succ_lt_succ (f 0).2
    have hg0_lt : (g 0).1 + 1 < N + 1 := Nat.succ_lt_succ (g 0).2
    have hmod : ((f 0).1 + 1) % (N + 1) = ((g 0).1 + 1) % (N + 1) := by
      have := congrArg (fun n => n % (N + 1)) hfg
      simpa [Nat.add_mul_mod_self_left] using this
    rw [Nat.mod_eq_of_lt hf0_lt, Nat.mod_eq_of_lt hg0_lt] at hmod
    have h0 : f 0 = g 0 := Fin.ext (by omega)
    have htail_mul : (N + 1) * ∑ r : Fin d, ((f r.succ).1 + 1) * (N + 1) ^ r.1 =
        (N + 1) * ∑ r : Fin d, ((g r.succ).1 + 1) * (N + 1) ^ r.1 := by omega
    have htail : ∑ r : Fin d, ((f r.succ).1 + 1) * (N + 1) ^ r.1 =
        ∑ r : Fin d, ((g r.succ).1 + 1) * (N + 1) ^ r.1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) htail_mul
    have hsucc : (fun r : Fin d => f r.succ) = (fun r : Fin d => g r.succ) := ih htail
    ext r
    refine Fin.cases ?_ (fun r' => ?_) r
    · exact congrArg Fin.val h0
    · exact congrArg (fun h : Fin d → Fin N => (h r').1) hsucc

/-- **THEOREM 5B (All-Order `IP_d` in One Multilinear `W_1` Equation — Sharp Equivalence with `L ≠ ℘(L)`):**
For **EVERY** order `d ≥ 1`, over ANY perfect rank-1 char-`p` valued field `(L, v)` with
`𝔪_L ⊆ ℘(L)` and nontrivial valuation (all primes `p ≥ 2`): the single-equation `(d + 1)`-linear
`W_1` formula `Phi_IPd(x; y_1, ..., y_d) := InWP p (x * ∏ r, y_r)` has **`IP_d`** (shattering
EVERY `N^d` hypercube `S : (Fin d → Fin N) → Prop` via `x ∈ 𝔪_L`) **IF AND ONLY IF**
`∃ α₀ : L, ¬ InWP p α₀` (`L ≠ ℘(L)`)! -/
theorem minimal_multilinear_W1_IPd_shattering [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ N : ℕ, ∃ y : Fin d → Fin N → L,
      ∀ S : (Fin d → Fin N) → Prop,
        ∃ x : L, HasValGt v x 0 ∧
          ∀ idx : Fin d → Fin N, InWP p (x * ∏ r : Fin d, y r (idx r)) ↔ S idx) ↔
    (∃ α₀ : L, ¬ InWP p α₀) := by
  classical
  constructor
  · intro hIPd
    obtain ⟨y, hy⟩ := hIPd 1
    obtain ⟨x, _, hx⟩ := hy (fun _ => False)
    let idx0 : Fin d → Fin 1 := fun _ => 0
    exact ⟨x * ∏ r : Fin d, y r (idx0 r), (hx idx0).not.mpr not_false⟩
  · rintro ⟨α₀, hα₀⟩ N
    obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
    have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
    let y : Fin d → Fin N → L := fun r j => π⁻¹ ^ ((j.1 + 1) * (N + 1) ^ r.1)
    let E : (Fin d → Fin N) → ℕ := fun idx => ∑ r : Fin d, ((idx r).1 + 1) * (N + 1) ^ r.1
    have hE_inj : Function.Injective E := baseRadixSum_inj
    have hE_pos : ∀ idx : Fin d → Fin N, 0 < E idx := by
      intro idx
      have hr0 : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      have hterm_pos : 0 < ((idx ⟨0, hd⟩).1 + 1) * (N + 1) ^ (0 : ℕ) := by simp
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun r : Fin d => ((idx r).1 + 1) * (N + 1) ^ r.1)
          (fun _ _ => Nat.zero_le _) hr0)
    have hprod_eq : ∀ idx : Fin d → Fin N, (∏ r : Fin d, y r (idx r)) = (π ^ E idx)⁻¹ := by
      intro idx
      dsimp only [y, E]
      rw [← inv_pow]
      exact Finset.prod_pow_eq_pow_sum Finset.univ (fun r : Fin d => ((idx r).1 + 1) * (N + 1) ^ r.1) π⁻¹
    let Eset : Finset ℕ := Finset.univ.image E
    let M : ℕ := Eset.card
    let emb : Fin M ↪o ℕ := Eset.orderEmbOfFin rfl
    have hemb_mem : ∀ m : Fin M, emb m ∈ Eset := fun m => Finset.orderEmbOfFin_mem Eset rfl m
    choose idxOf hidxOf using fun m : Fin M => (Finset.mem_image.mp (hemb_mem m))
    let a : Fin M → L := fun m => π ^ (emb m)
    have ha_ne : ∀ m : Fin M, a m ≠ 0 := fun m => pow_ne_zero _ hπ_ne
    have hmono : ∀ m₁ m₂ : Fin M, m₁ < m₂ → addVal v (a m₁) < addVal v (a m₂) := by
      intro m₁ m₂ hlt
      dsimp only [a]; rw [addVal_pow v hπ_ne, addVal_pow v hπ_ne]
      have he_lt : (emb m₁ : ℝ) < (emb m₂ : ℝ) := by exact_mod_cast emb.strictMono hlt
      exact mul_lt_mul_of_pos_right he_lt hπ_pos
    have hB : ∀ m : Fin M, (0 : ℝ) < addVal v (a m) := by
      intro m
      dsimp only [a]; rw [addVal_pow v hπ_ne]
      have hm_pos : 0 < emb m := by rw [← (hidxOf m).2]; exact hE_pos (idxOf m)
      have hm_r : (0 : ℝ) < (emb m : ℝ) := by exact_mod_cast hm_pos
      exact mul_pos hm_r hπ_pos
    refine ⟨y, fun S => ?_⟩
    let d_tgt : Fin M → L := fun m => if S (idxOf m) then 0 else α₀
    obtain ⟨x, hx_gt, hx_sol⟩ := bilinear_wp_target_realization v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
      a ha_ne hmono 0 hB d_tgt
    refine ⟨x, hx_gt, fun idx => ?_⟩
    have hmem : E idx ∈ Eset := Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩
    have hrange : E idx ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin Eset rfl]; exact hmem
    obtain ⟨m, hm⟩ := hrange
    have hidx_eq : idxOf m = idx := hE_inj ((hidxOf m).2.trans hm)
    have hmul_eq : x * ∏ r : Fin d, y r (idx r) = (a m)⁻¹ * x := by
      rw [hprod_eq idx, mul_comm]; dsimp only [a]; rw [hm]
    rw [hmul_eq]
    have hsol := hx_sol m
    by_cases hSi : S idx
    · simp only [hSi, iff_true]
      have hd0 : d_tgt m = 0 := by dsimp only [d_tgt]; rw [hidx_eq]; simp [hSi]
      rw [hd0] at hsol; simpa [ASEq] using hsol
    · simp only [hSi, iff_false]
      have hdα : d_tgt m = α₀ := by dsimp only [d_tgt]; rw [hidx_eq]; simp [hSi]
      rw [hdα] at hsol
      intro hwp; apply hα₀
      have hrew : α₀ = (a m)⁻¹ * x - ((a m)⁻¹ * x - α₀) := by ring
      rw [hrew]; exact inWP_sub p hwp hsol

/-- **THEOREM 5C (Parameter-Free Plane-Curve + 1 `W_1` Atom All-Prime `IP` — `dreamer-bee` #16):**
Over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)`, nontrivial valuation,
and `L ≠ ℘(L)` (ALL primes `p ≥ 2`, ZERO nested Artin–Schreier!), the single existential
plane-curve + single `W_1`-atom formula
$$\varphi_p(a; b) \;:=\; \exists y \in L,\; y^p - a^{p-1} y = a^{p+1} \;\wedge\; b y \in \wp(L)$$
shatters ALL finite subsets `S : Fin N → Prop` (with `b ∈ 𝔪_L`), because all `p` sheets of the
curve differ by `t * a_i` with `t^p = t` (`v(t) ≥ 0`), collapsing identically modulo `𝔪_L ⊆ ℘(L)`
once `v(b) > p (p + 1) > -v(a_i)` while `(a_i u_i) b` retains valuation gap `((p+1) r_i) > p (p+1)`! -/
theorem plane_curve_single_W1_IP_shattering [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotASClosed : ∃ α₀ : L, ¬ InWP p α₀)
    (N : ℕ) :
    ∃ a : Fin N → L, ∀ S : Fin N → Prop,
      ∃ b : L, HasValGt v b 0 ∧
        ∀ i : Fin N,
          (∃ y : L, y ^ p - a i ^ (p - 1) * y = a i ^ (p + 1) ∧ InWP p (b * y)) ↔ S i := by
  classical
  obtain ⟨α₀, hα₀⟩ := hNotASClosed
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  -- Choose `w i ≠ 0` with `p + i/(N+1) < addVal v (w i) < p + (i+1)/(N+1)`!
  have hex_w : ∀ i : Fin N, ∃ w : L, w ≠ 0 ∧
      (p : ℝ) + (i.1 : ℝ) / ((N : ℝ) + 1) < addVal v w ∧
      addVal v w < (p : ℝ) + ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) := by
    intro i
    have hlt : (p : ℝ) + (i.1 : ℝ) / ((N : ℝ) + 1) < (p : ℝ) + ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) := by
      have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have : (i.1 : ℝ) / ((N : ℝ) + 1) < ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) :=
        div_lt_div_of_pos_right (by linarith) hden
      linarith
    exact exists_addVal_between v p hNontriv hlt
  choose w hw_ne hw_lo hw_hi using hex_w
  let u : Fin N → L := fun i => (w i)⁻¹
  have hu_ne : ∀ i : Fin N, u i ≠ 0 := fun i => inv_ne_zero (hw_ne i)
  have hw_gt_p : ∀ i : Fin N, (p : ℝ) < addVal v (w i) := fun i => by
    have hnn : (0 : ℝ) ≤ (i.1 : ℝ) / ((N : ℝ) + 1) := by positivity
    linarith [hw_lo i]
  have hw_lt_p1 : ∀ i : Fin N, addVal v (w i) < (p : ℝ) + 1 := fun i => by
    have hlt1 : ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
      linarith
    linarith [hw_hi i]
  have hu_val : ∀ i : Fin N, addVal v (u i) = -addVal v (w i) := fun i => CoupledAS.addVal_inv v (hw_ne i)
  have hu_neg : ∀ i : Fin N, addVal v (u i) < 0 := fun i => by rw [hu_val i]; linarith [hw_gt_p i]
  let a : Fin N → L := fun i => wp p (u i)
  have ha_spec : ∀ i : Fin N, a i ≠ 0 ∧ addVal v (a i) = -(p : ℝ) * addVal v (w i) := fun i => by
    have h := addVal_wp_of_neg v p (hu_ne i) (hu_neg i)
    rw [hu_val i] at h
    exact ⟨h.1, by dsimp only [a]; rw [h.2]; ring⟩
  let c : Fin N → L := fun i => (a i * u i)⁻¹
  have hc_ne : ∀ i : Fin N, c i ≠ 0 := fun i => inv_ne_zero (mul_ne_zero (ha_spec i).1 (hu_ne i))
  have hc_val : ∀ i : Fin N, addVal v (c i) = ((p : ℝ) + 1) * addVal v (w i) := fun i => by
    dsimp only [c]
    rw [CoupledAS.addVal_inv v (mul_ne_zero (ha_spec i).1 (hu_ne i)),
      addVal_mul v (ha_spec i).1 (hu_ne i), (ha_spec i).2, hu_val i]
    ring
  have hc_mono : ∀ i j : Fin N, i < j → addVal v (c i) < addVal v (c j) := by
    intro i j hij
    rw [hc_val i, hc_val j]
    have hw_lt : addVal v (w i) < addVal v (w j) := by
      have hle : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
      have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hdiv : ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) ≤ (j.1 : ℝ) / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_right hle hden.le
      linarith [hw_hi i, hw_lo j]
    exact mul_lt_mul_of_pos_left hw_lt (by linarith)
  let B : ℝ := (p : ℝ) * ((p : ℝ) + 1)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_lt : ∀ i : Fin N, B < addVal v (c i) := fun i => by
    rw [hc_val i]; dsimp only [B]
    have := mul_lt_mul_of_pos_left (hw_gt_p i) (by linarith : (0 : ℝ) < (p : ℝ) + 1)
    linarith
  refine ⟨a, fun S => ?_⟩
  let d : Fin N → L := fun i => if S i then 0 else α₀
  obtain ⟨b, hb_gtB, hb_sol⟩ := bilinear_wp_target_realization v p hHensel hNontriv
    c hc_ne hc_mono B hB_lt d
  refine ⟨b, hasValGt_mono v hB_pos.le hb_gtB, fun i => ?_⟩
  have hba_gt0 : HasValGt v (b * a i) 0 := by
    have hge_a : HasValGe v (a i) (-(p : ℝ) * addVal v (w i)) := Or.inr (le_of_eq (ha_spec i).2.symm)
    have hmul := hasValGt_mul_of_gt_ge v hb_gtB hge_a
    apply hasValGt_mono v _ hmul
    dsimp only [B]
    have := mul_lt_mul_of_pos_left (hw_lt_p1 i) hp_pos
    linarith
  have hsol_i : ASEq p (b * (a i * u i)) (d i) := by
    have h := hb_sol i
    have hrew : (c i)⁻¹ * b = b * (a i * u i) := by dsimp only [c]; rw [inv_inv, mul_comm]
    rwa [hrew] at h
  have hp1_sub : (p - 1) + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  constructor
  · rintro ⟨y, hy_eq, hby_wp⟩
    -- Set `t := y / a i - u i`: then `wp p t = 0`, so `t ^ p = t`, hence `HasValGe v t 0`!
    let t : L := y / a i - u i
    have ht_wp : wp p t = 0 := by
      have ha_ne_i := (ha_spec i).1
      have hdiv_wp : wp p (y / a i) = a i := by
        unfold wp
        apply mul_left_cancel₀ (pow_ne_zero p ha_ne_i)
        rw [mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero p ha_ne_i)]
        have hpow_split : a i ^ p * (y / a i) = a i ^ (p - 1) * y := by
          conv_lhs => rw [← hp1_sub]
          rw [pow_succ, mul_assoc, mul_div_cancel₀ _ ha_ne_i]
        rw [hpow_split, hy_eq, pow_succ]
      dsimp only [t]; rw [wp_sub, hdiv_wp]; dsimp only [a]; exact sub_self _
    have ht_ge0 : HasValGe v t 0 := by
      by_contra hnotge
      have ht_ne : t ≠ 0 := fun h0 => hnotge (Or.inl h0)
      have ht_neg : addVal v t < 0 := by
        by_contra hnn; push Not at hnn; exact hnotge (Or.inr hnn)
      exact (addVal_wp_of_neg v p ht_ne ht_neg).1 ht_wp
    have hy_decomp : b * y = b * (a i * u i) + t * (b * a i) := by
      have ha_ne_i := (ha_spec i).1
      dsimp only [t]; field_simp [ha_ne_i]; ring
    have hpert_wp : InWP p (t * (b * a i)) :=
      hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (by simpa using hasValGt_mul_of_ge_gt v ht_ge0 hba_gt0))
    have hbase_wp : InWP p (b * (a i * u i)) := by
      have hrew : b * (a i * u i) = b * y - t * (b * a i) := by rw [hy_decomp]; ring
      rw [hrew]; exact inWP_sub p hby_wp hpert_wp
    by_contra hnotS
    have hdα : d i = α₀ := by simp [d, hnotS]
    rw [hdα] at hsol_i
    apply hα₀
    have hrew : α₀ = b * (a i * u i) - (b * (a i * u i) - α₀) := by ring
    rw [hrew]; exact inWP_sub p hbase_wp hsol_i
  · intro hSi
    refine ⟨a i * u i, ?_, ?_⟩
    · have hpow_split : a i ^ (p - 1) * (a i * u i) = a i ^ p * u i := by
        rw [← mul_assoc, ← pow_succ, hp1_sub]
      rw [mul_pow, hpow_split, ← mul_sub]
      have hwp_ui : u i ^ p - u i = a i := rfl
      rw [hwp_ui, pow_succ]
    · have hd0 : d i = 0 := by simp [d, hSi]
      rw [hd0] at hsol_i; simpa [ASEq] using hsol_i

omit [Fact p.Prime] [CharP L p] in
private noncomputable def distinctASSeq [DecidableEq L]
    (hInfWP : ∀ S : Finset L, ∃ u : L, ∀ s ∈ S, ¬ ASEq p u s) (n : ℕ) : L :=
  let S : Finset L := (Finset.range n).attach.image fun k => distinctASSeq hInfWP k.1
  (hInfWP S).choose
termination_by n
decreasing_by exact Finset.mem_range.mp k.2

/-- **THEOREM 5D (Minimal Bilinear `W_1` `TP_2` — Infinite `L / ℘(L)` Implies Full `TP_2` in `𝔪_L`):**
Over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)`, nontrivial valuation,
and **infinite** Artin–Schreier quotient `L / ℘(L)` (covering `𝔽_p((t))^perf` and its completion
for ALL primes `p ≥ 2`!): the single-equation bilinear `W_1` formula `Phi_TP2(x; y, d) := ASEq p (x * y) d`
admits an infinite `TP_2` parameter array `b : ℕ → ℕ → L × L` with:
1. **Row 2-inconsistency:** for every row `i` and distinct columns `j₁ ≠ j₂`, no `x ∈ L` satisfies both;
2. **Arbitrary finite path consistency in `𝔪_L`:** for every `N : ℕ` and every path `f : Fin N → ℕ`,
   there exists `x ∈ 𝔪_L` simultaneously realizing `(i, f i)` for all `i < N`! -/
theorem minimal_bilinear_W1_TP2_array [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hInfWP : ∀ S : Finset L, ∃ u : L, ∀ s ∈ S, ¬ ASEq p u s) :
    ∃ b : ℕ → ℕ → L × L,
      (∀ i j₁ j₂ : ℕ, j₁ ≠ j₂ →
        ¬ ∃ x : L, ASEq p (x * (b i j₁).1) (b i j₁).2 ∧ ASEq p (x * (b i j₂).1) (b i j₂).2) ∧
      (∀ (N : ℕ) (f : Fin N → ℕ),
        ∃ x : L, HasValGt v x 0 ∧
          ∀ i : Fin N, ASEq p (x * (b i.1 (f i)).1) (b i.1 (f i)).2) := by
  classical
  obtain ⟨π, hπ_ne, hπ_lt1⟩ := hNontriv
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  let γ : ℕ → L := distinctASSeq p hInfWP
  have hγ_lt : ∀ j₁ j₂ : ℕ, j₁ < j₂ → ¬ ASEq p (γ j₂) (γ j₁) := by
    intro j₁ j₂ hlt
    dsimp only [γ]; rw [distinctASSeq]
    exact (hInfWP _).choose_spec (distinctASSeq p hInfWP j₁)
      (Finset.mem_image.mpr ⟨⟨j₁, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, rfl⟩)
  have hγ_ne : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → ¬ ASEq p (γ j₁) (γ j₂) := by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · intro h; exact hγ_lt j₁ j₂ hlt (asEq_symm p h)
    · exact hγ_lt j₂ j₁ hgt
  let b : ℕ → ℕ → L × L := fun i j => (π⁻¹ ^ (i + 1), γ j)
  refine ⟨b, ?_, ?_⟩
  · intro i j₁ j₂ hne ⟨x, h1, h2⟩
    exact hγ_ne j₁ j₂ hne (asEq_trans p (asEq_symm p h1) h2)
  · intro N f
    let a : Fin N → L := fun i => π ^ (i.1 + 1)
    have ha_ne : ∀ i : Fin N, a i ≠ 0 := fun i => pow_ne_zero _ hπ_ne
    have hmono : ∀ i j : Fin N, i < j → addVal v (a i) < addVal v (a j) := fun i j hij => by
      dsimp only [a]; rw [addVal_pow v hπ_ne, addVal_pow v hπ_ne]
      have hlt : ((i.1 + 1 : ℕ) : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
      exact mul_lt_mul_of_pos_right hlt hπ_pos
    have hB : ∀ i : Fin N, (0 : ℝ) < addVal v (a i) := fun i => by
      dsimp only [a]; rw [addVal_pow v hπ_ne]
      exact mul_pos (by positivity) hπ_pos
    obtain ⟨x, hx_gt, hx_sol⟩ := bilinear_wp_target_realization v p hHensel ⟨π, hπ_ne, hπ_lt1⟩
      a ha_ne hmono 0 hB (fun i => γ (f i))
    refine ⟨x, hx_gt, fun i => ?_⟩
    have h := hx_sol i
    have hrew : x * (b i.1 (f i)).1 = (a i)⁻¹ * x := by
      dsimp only [b, a]; rw [inv_pow, mul_comm]
    rw [hrew]; exact h

/-- **THEOREM 5E (Sharp Hahn-Field `NTP_2` Contrast — Finite `L / ℘(L)` Blocks Unrestricted `TP_2`):**
Conversely, over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)`, nontrivial
valuation, and **finite** Artin–Schreier quotient `|L / ℘(L)| ≤ S.card` (covering the Hahn field
`H = 𝔽_p((t^{ℤ[1/p]}))` where `|H / ℘(H)| = p`!):
for **EVERY** length `M > S.card` and **EVERY** 1-consistent row `(y_j, d_j)_{j ∈ Fin M}` with
**ARBITRARILY VARYING** parameters `y_j, d_j ∈ L`, there exist distinct columns `j₁ ≠ j₂` that are
**jointly consistent** for `ASEq p (x * y) d`!
Thus `Phi_TP2(x; y, d)` has `TP_2` **IF AND ONLY IF** `[L : ℘(L)] = ∞` (separating `𝔽_p((t))^perf`
and its completion from the Hahn field, while BOTH have `IP` and all-order `IP_d` by Theorems 5A–5B!). -/
theorem finite_wp_blocks_bilinear_TP2 [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {S : Finset L} (hFinWP : ∀ u : L, ∃ s ∈ S, ASEq p u s)
    {M : ℕ} (hM : S.card < M)
    (y d : Fin M → L)
    (hcons : ∀ j : Fin M, ∃ x : L, ASEq p (x * y j) (d j)) :
    ∃ j₁ j₂ : Fin M, j₁ ≠ j₂ ∧
      ∃ x : L, ASEq p (x * y j₁) (d j₁) ∧ ASEq p (x * y j₂) (d j₂) := by
  classical
  by_contra hno
  push Not at hno
  -- `S` is nonempty (since `hFinWP 0`), so `1 ≤ S.card` and hence `2 ≤ M`!
  have hS_pos : 1 ≤ S.card := by
    obtain ⟨s, hs, _⟩ := hFinWP 0
    exact Finset.one_le_card.mpr ⟨s, hs⟩
  have hM2 : 2 ≤ M := by omega
  let j₀ : Fin M := ⟨0, by omega⟩
  -- Every `y j` must be nonzero (if `y j = 0`, 1-consistency gives `InWP p (d j)`, compatible with every other column!).
  have hy_ne : ∀ j : Fin M, y j ≠ 0 := by
    intro j hy0
    obtain ⟨x₁, hx₁⟩ := hcons j
    rw [hy0, mul_zero] at hx₁
    -- Pick some `j' ≠ j` (possible since `2 ≤ M`).
    have hex_other : ∃ j' : Fin M, j' ≠ j := by
      by_cases hj : j.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = j.1 := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = j.1 := congrArg Fin.val h; omega⟩
    obtain ⟨j', hj'_ne⟩ := hex_other
    obtain ⟨x₂, hx₂⟩ := hcons j'
    exact hno j' j hj'_ne x₂ hx₂ (by rw [hy0, mul_zero]; exact hx₁)
  -- For every `j : Fin M`, `y j` must be an `𝔽_pˣ`-multiple of `y j₀` (otherwise Theorem 1A gives joint solvability!).
  have hlin_dep : ∀ j : Fin M, ∃ u : ZMod p, u ≠ 0 ∧ y j = zcast p u * y j₀ := by
    intro j
    by_cases hjj₀ : j = j₀
    · subst hjj₀; exact ⟨1, one_ne_zero, by rw [zcast_one_eq, one_mul]⟩
    · let F : Fin 2 → MvPolynomial (Fin 1) L :=
        ![MvPolynomial.C (y j₀) * MvPolynomial.X 0, MvPolynomial.C (y j) * MvPolynomial.X 0]
      have hF0 : F 0 = MvPolynomial.C (y j₀) * MvPolynomial.X 0 := rfl
      have hF1 : F 1 = MvPolynomial.C (y j) * MvPolynomial.X 0 := rfl
      have hno_sol : ¬ ∃ x : Fin 1 → L, ∀ i : Fin 2, ASEq p (MvPolynomial.eval x (F i)) (![d j₀, d j] i) := by
        rintro ⟨x, hx⟩
        have h0 := hx 0; rw [hF0] at h0; simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero] at h0
        have h1 := hx 1; rw [hF1] at h1; simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        exact hno j₀ j (Ne.symm hjj₀) (x 0) (by rwa [mul_comm]) (by rwa [mul_comm])
      have hgl := exact_multivar_W1_global_image v p hHensel hNontriv F ![d j₀, d j]
      rw [hgl] at hno_sol
      push Not at hno_sol
      obtain ⟨c, hc_col, hc_not_eq⟩ := hno_sol
      -- `c ≠ 0` since `c = 0` would give `ASEq p 0 0`!
      have hc_ne0 : c ≠ 0 := by
        rintro rfl; apply hc_not_eq; simp [asEq_refl]
      -- Compute `mvLinComb p F c = C (zcast (c 0) * y j₀ + zcast (c 1) * y j) * X 0`!
      let A : L := zcast p (c 0) * y j₀ + zcast p (c 1) * y j
      have hlc : mvLinComb p F c = MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) A := by
        unfold mvLinComb
        rw [Fin.sum_univ_two, hF0, hF1]
        have hX : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L) =
            MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
        rw [hX, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
          ← map_add (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1))]
      -- Since `mvLinComb p F c` is globally collapsed, its primitive degree-1 coeff `A` MUST be `0`!
      have hA0 : A = 0 := by
        have hcol_mon : IsMvGlobalCollapsed p (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) A) := by
          rw [← hlc]; exact hc_col
        have hprim : ∃ r : Fin 1, ¬ (p ∣ (Finsupp.single (0 : Fin 1) 1) r) :=
          ⟨0, by simp [(Fact.out : p.Prime).not_dvd_one]⟩
        have hne_s : (Finsupp.single (0 : Fin 1) 1) ≠ 0 := by
          intro h0; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h0; simp at this
        have hred0 := hcol_mon (Finsupp.single 0 1) hne_s
        have hred_val : (mvAsReduce p (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) A)).coeff
            (Finsupp.single 0 1) = A := by
          rw [mvAsReduce_coeff]
          by_cases hA_eq0 : A = 0
          · rw [hA_eq0]; simp
          · have hsupp : (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) A).support =
                {Finsupp.single 0 1} := by rw [MvPolynomial.support_monomial]; simp [hA_eq0]
            rw [hsupp, Finset.sum_singleton, mvSplitP_of_prim p hprim]
            simp [frobInv_zero, MvPolynomial.coeff_monomial]
        rwa [hred_val] at hred0
      -- Both `c 0 ≠ 0` and `c 1 ≠ 0`!
      have hc1_ne : c 1 ≠ 0 := by
        intro hc1
        have h0 : zcast p (c 0) * y j₀ = 0 := by
          dsimp only [A] at hA0; rw [hc1, zcast_zero, zero_mul, add_zero] at hA0; exact hA0
        have hzc0 : (zcast p (c 0) : L) = 0 := (mul_eq_zero.mp h0).resolve_right (hy_ne j₀)
        have hc0 : c 0 = 0 := by
          by_contra hne; exact zcast_ne_zero_of_ne (L := L) p hne hzc0
        apply hc_ne0; ext i; fin_cases i
        · exact hc0
        · exact hc1
      have hc0_ne : c 0 ≠ 0 := by
        intro hc0
        have h0 : zcast p (c 1) * y j = 0 := by
          dsimp only [A] at hA0; rw [hc0, zcast_zero, zero_mul, zero_add] at hA0; exact hA0
        have hzc1 : (zcast p (c 1) : L) = 0 := (mul_eq_zero.mp h0).resolve_right (hy_ne j)
        exact zcast_ne_zero_of_ne (L := L) p hc1_ne hzc1
      let u : ZMod p := -(c 1)⁻¹ * c 0
      have hu_ne : u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc1_ne)) hc0_ne
      refine ⟨u, hu_ne, ?_⟩
      have hzc1_ne : (zcast p (c 1) : L) ≠ 0 := zcast_ne_zero_of_ne p hc1_ne
      apply mul_left_cancel₀ hzc1_ne
      have hzc_u : (zcast p (c 1) : L) * zcast p u = -zcast p (c 0) := by
        dsimp only [u]; unfold zcast
        rw [← map_mul, ← mul_assoc, mul_neg, mul_inv_cancel₀ hc1_ne, neg_one_mul, map_neg]
      rw [← mul_assoc, hzc_u, neg_mul]
      dsimp only [A] at hA0
      linear_combination hA0
  choose u hu_ne hy_eq using hlin_dep
  -- Map each `j : Fin M` to a representative `s j ∈ S` of `zcast p (u j)⁻¹ * d j` mod `wp(L)`!
  choose s hs_mem hs_eq using fun j : Fin M => hFinWP (zcast p (u j)⁻¹ * d j)
  let fMap : Fin M → {x // x ∈ S} := fun j => ⟨s j, hs_mem j⟩
  have hcard : Fintype.card {x // x ∈ S} < Fintype.card (Fin M) := by
    simp only [Fintype.card_coe, Fintype.card_fin]; exact hM
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt fMap hcard
  have hs_same : s j₁ = s j₂ := congrArg Subtype.val heq
  have hd_eq : ASEq p (zcast p (u j₁)⁻¹ * d j₁) (zcast p (u j₂)⁻¹ * d j₂) := by
    have h2 := hs_eq j₂; rw [← hs_same] at h2
    exact asEq_trans p (hs_eq j₁) (asEq_symm p h2)
  -- Take a witness `x` for column `j₁`: it ALSO satisfies column `j₂`!
  obtain ⟨x, hx₁⟩ := hcons j₁
  have hx₀ : ASEq p (x * y j₀) (zcast p (u j₁)⁻¹ * d j₁) := by
    have h := asEq_zcast_mul p (u j₁)⁻¹ hx₁
    have hrew : zcast p (u j₁)⁻¹ * (x * y j₁) = x * y j₀ := by
      have h1 : (zcast p (u j₁)⁻¹ : L) * zcast p (u j₁) = 1 := by
        unfold zcast; rw [← map_mul, inv_mul_cancel₀ (hu_ne j₁), map_one]
      calc zcast p (u j₁)⁻¹ * (x * y j₁)
          = x * ((zcast p (u j₁)⁻¹ * zcast p (u j₁)) * y j₀) := by rw [hy_eq j₁]; ring
        _ = x * y j₀ := by rw [h1, one_mul]
    rwa [hrew] at h
  have hx₀' : ASEq p (x * y j₀) (zcast p (u j₂)⁻¹ * d j₂) := asEq_trans p hx₀ hd_eq
  have hx₂ : ASEq p (x * y j₂) (d j₂) := by
    have h := asEq_zcast_mul p (u j₂) hx₀'
    have hrew1 : zcast p (u j₂) * (x * y j₀) = x * y j₂ := by
      rw [hy_eq j₂]; ring
    have hrew2 : zcast p (u j₂) * (zcast p (u j₂)⁻¹ * d j₂) = d j₂ := by
      rw [← mul_assoc]
      have h1 : (zcast p (u j₂) : L) * zcast p (u j₂)⁻¹ = 1 := by
        unfold zcast; rw [← map_mul, mul_inv_cancel₀ (hu_ne j₂), map_one]
      rw [h1, one_mul]
    rwa [hrew1, hrew2] at h
  exact hno j₁ j₂ hne x hx₁ hx₂

end MinimalIPAndTP2Boundary

end MVLean.Research.LaurentDecidability.W7PerfectGlobal
