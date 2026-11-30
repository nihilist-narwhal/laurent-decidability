import MVLean.Research.LaurentDecidability.W10PerfectBivarGeneral

/-!
# Wave 11 (Pod 1 — `w11-bivar-curve-res`): General 2D Embedded Plane-Curve Resolution, All-Characteristic Conics, Infinite-Residue Non-Split & ADE Engines, All-Prime Defect Flooding, and Char-2 Wild Additive Weierstrass Analysis

Building on Wave 8 (`W8PerfectRationalWn.lean`), Wave 9 (`W9PerfectWnGlobalBivar.lean`), and
Wave 10 (`W10PerfectBivarGeneral.lean`), this module drives Frontier B toward **Mini-North-Star 1**
(all-length $W_n$ finite-union-of-affine-cosets classification `IsFiniteUnionAffineCosetsWn p`
for 2-variable fixed-denominator rational functions over perfect rank-1 Henselian valued fields
$(L, v)$, all $p \ge 2$, all $n \ge 1$):

1. **Section 1 — Local & Embedded Normal-Crossings $W_n$ Master Engines (`hFinRes` ONLY!):**
   - `rat2_normal_crossings_monomial_ball_Wn`, `rat2_normal_crossings_axis_smooth_ball_Wn`,
     `rat2_normal_crossings_axis_smooth_swap_ball_Wn`, and `rat2_normal_crossings_two_curves_ball_Wn`.
2. **Section 2 — Projective $\mathbb{P}^2(\mathcal{O}_L)$ Cover & Inductive Embedded Resolution:**
   - 3-chart global cover `rat2_global_of_projective_local_balls_Wn`, inductive embedded resolution
     tree `HasFiniteNCResolution` + `rat2_finite_nc_resolution_ball_Wn` + `rat2_finite_nc_resolution_global_Wn`,
     arbitrary-degree smooth projective curves `rat2_projective_smooth_curve_global_Wn`,
     Fermat curves `rat2_fermat_curve_global_Wn`, and depth-3 all-char $A_2$ cusp deformations.
3. **Section 3 — Complete Unconditional Odd-Characteristic Plane Conics (`p ≠ 2`):**
   - `rat2_const_one_global_Wn`, `rat2_X1_global_Wn`, `rat2_quad_Y_only_odd_char_global_Wn`,
     `rat2_diagonal_conic_odd_char_global_Wn`, and `rat2_conic_odd_char_global_Wn`
     (ALL nonzero conics in ALL odd characteristics $p \ne 2$, ALL $n \ge 1$, arbitrary non-discrete rank-1 $\Gamma$).
4. **Section 4 — Infinite-Residue Non-Split Rational × Laurent & Global ADE Engines (`hFinRes_E` ONLY!):**
   - `rat2_laurent_general_poly_global_infinite_res_Wn`, `rat2_univariate_general_infinite_res_Wn`,
     `rat2_monomial_times_binomial_global_infinite_res_Wn`, `rat2_binomial_curve_general_infinite_res_Wn`,
     and all 5 global ADE singularity families (`A_k`, `D_k`, `E_6`, `E_7`, `E_8`) with ZERO `hFinResidue`.
5. **Section 5 — Constructive `ASQuadExt`, All-Prime Defect Flooding, Char-2 Conics, & Wild Additive Weierstrass Analysis:**
   - Constructive char-2 Artin–Schreier quadratic extension `(ASQuadExt L γ, asQuadVal)` (all field/valuation/Hensel/residue/splitting theorems),
     all-prime `frobenius_shrinkage_defect_tower` & `frobenius_shrinkage_defect_flooding_W1`,
     char-2 conic theorem `rat2_conic_char2_tame_arf_global_Wn` (all linear, univariate, parabolic,
     hyperbolic, degenerate/singular including wild-Arf homogeneous, and tame-Arf smooth conics),
     exact birational reductions of wild char-2 defect conics and wild singular char-2 Weierstrass cubics
     to `P(U) * S * (S + 1)`, and exact `Tie(1, 2)` uniform Hensel-smoothness + `Tie(1, 3)` coupled
     second Artin–Schreier tower analysis for wild additive char-2 Weierstrass cubics.
6. **Section 6 — All-Length $W_n$ `NIP` Corollaries (10 headline corollaries under additive Witt translates).**
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W11BivarCurveResolution

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
open MVLean.Research.LaurentDecidability.PerfectWittAllLength
open MVLean.Research.LaurentDecidability.PosHeisLII
open MVLean.Research.LaurentDecidability.W7PerfectGlobal
open MVLean.Research.LaurentDecidability.W8PerfectRationalWn
open MVLean.Research.LaurentDecidability.W9PerfectWnGlobalBivar
open MVLean.Research.LaurentDecidability.W10PerfectBivarGeneral
open Polynomial Finset

/-! ## Section 1: Local & Embedded Normal-Crossings $W_n$ Master Engines (`hFinRes` ONLY!) -/

section LocalNormalCrossings

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-! ### 1.1 Algebraic & Valuation Support Lemmas -/

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- Power closure for `IsTermwiseMonomialDom`. -/
lemma isTermwiseMonomialDom_pow_w11 {k : ℕ} {H : MvLaurent k L} {D : Set (Fin k → L)}
    (hH : IsTermwiseMonomialDom v H D) (e : ℕ) :
    IsTermwiseMonomialDom v (H ^ e) D := by
  induction e with
  | zero => rw [pow_zero]; exact isTermwiseMonomialDom_one v D
  | succ e ih => rw [pow_succ]; exact isTermwiseMonomialDom_mul v ih hH

omit [CharP L p] in
/-- Pullback compatibility of `mvPolyLocWnEval` when `G * Q = H ^ s`. -/
lemma mvPolyLocWnEval_of_mul_eq_pow {n mw : ℕ} {G H Q : MvPolynomial (Fin 2) L} {s : ℕ}
    (hdiv : G * Q = H ^ s)
    (W : Fin mw → Wn p n (Localization.Away G))
    (x y : L) (hH : MvPolynomial.eval ![x, y] H ≠ 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0)
    (i : Fin mw) :
    let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hdiv' : MvPolynomial.bind₁ ψ_id G * Q = H ^ s := by
      have hid : MvPolynomial.bind₁ ψ_id G = G := by
        have hψ : ψ_id = MvPolynomial.X := by funext j; fin_cases j <;> rfl
        rw [hψ, MvPolynomial.bind₁_X_left]; rfl
      rwa [hid]
    mvPolyLocWnEval p (wnMap p n (mvPolyLocPullback ψ_id G H Q s hdiv') (W i)) hH =
      mvPolyLocWnEval p (W i) hG := by
  intro ψ_id hdiv'
  have hfn : (fun j : Fin 2 => MvPolynomial.eval ![x, y] (ψ_id j)) = ![x, y] := by
    funext j; fin_cases j <;> simp [ψ_id]
  ext j
  rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap]
  rw [mvPolyLocEvalHom_pullback ψ_id G H Q s hdiv' ![x, y] hH (by rwa [hfn])]
  have hcg : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
      u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
    rintro u₁ _ hu₁ hu₂ rfl; rfl
  exact hcg _ _ _ _ hfn

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- An integral bivariate polynomial `U ∈ 𝒪_L[X, Y]` with unit constant term `U(0, 0) ∈ 𝒪_Lˣ`
has constant valuation `0` (and is nonzero) on the entire open polydisk `𝔪_L²`. -/
lemma mvPoly2_unit_const_ne_zero_on_ball (U : MvPolynomial (Fin 2) L)
    (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
    (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0)
    {x y : L} (hx : HasValGt v x 0) (hy : HasValGt v y 0) :
    MvPolynomial.eval ![x, y] U ≠ 0 ∧ addVal v (MvPolynomial.eval ![x, y] U) = 0 := by
  have hdiff : HasValGt v (MvPolynomial.eval ![x, y] U - MvPolynomial.eval 0 U) 0 := by
    rw [U.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply hasValGt_sum; intro d _
    by_cases hd0 : d = 0
    · subst hd0; simp; exact hasValGt_zero v 0
    · have h0_ev : MvPolynomial.eval (0 : Fin 2 → L) (MvPolynomial.monomial d (U.coeff d)) = 0 := by
        rw [MvPolynomial.eval_monomial]
        have hex : ∃ j : Fin 2, d j ≠ 0 := by
          by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
        obtain ⟨j, hj⟩ := hex
        rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
        have hfac : ((0 : Fin 2 → L) j) ^ d j = 0 := by simp [zero_pow hj]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hfac, mul_zero]
      rw [h0_ev, sub_zero, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hxy : HasValGt v (x ^ d 0 * y ^ d 1) 0 := by
        have hpos : 0 < d 0 ∨ 0 < d 1 := by
          by_contra h0; push Not at h0
          apply hd0; ext j; fin_cases j <;> simp <;> omega
        rcases hpos with h0 | h1
        · have hx' := hasValGt_pow v hx h0; rw [mul_zero] at hx'
          have hy' := CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hy) (d 1); rw [mul_zero] at hy'
          have hm := hasValGt_mul_of_gt_ge v hx' hy'; rwa [add_zero] at hm
        · have hx' := CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hx) (d 0); rw [mul_zero] at hx'
          have hy' := hasValGt_pow v hy h1; rw [mul_zero] at hy'
          have hm := hasValGt_mul_of_ge_gt v hx' hy'; rwa [zero_add] at hm
      have hm := hasValGt_mul_of_ge_gt v (hU_int d) hxy; rwa [zero_add] at hm
  have hrew : MvPolynomial.eval ![x, y] U =
      MvPolynomial.eval 0 U + (MvPolynomial.eval ![x, y] U - MvPolynomial.eval 0 U) := by ring
  rw [hrew]
  have h := addVal_add_eq_of_hasValGt v hU0.1 (by rwa [hU0.2])
  exact ⟨h.1, h.2.trans hU0.2⟩

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- Product of two integral bivariate polynomials is integral. -/
lemma mvPoly2_mul_int (A B : MvPolynomial (Fin 2) L)
    (hA : ∀ d, HasValGe v (A.coeff d) 0) (hB : ∀ d, HasValGe v (B.coeff d) 0) :
    ∀ d, HasValGe v ((A * B).coeff d) 0 := by
  intro d
  rw [MvPolynomial.coeff_mul]
  apply hasValGe_sum; intro x _
  have hm := CoupledAS.hasValGe_mul v (hA x.1) (hB x.2)
  rwa [add_zero] at hm

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- Power of an integral bivariate polynomial is integral. -/
lemma mvPoly2_pow_int (A : MvPolynomial (Fin 2) L) (hA : ∀ d, HasValGe v (A.coeff d) 0) (k : ℕ) :
    ∀ d, HasValGe v ((A ^ k).coeff d) 0 := by
  induction k with
  | zero =>
    intro d; rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ]; exact mvPoly2_mul_int v _ _ ih hA

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- Exact expansion of `mvPolyToLaurent` on `MvPolynomial (Fin 2) L`. -/
lemma mvPolyToLaurent_eq_sum (P : MvPolynomial (Fin 2) L) :
    mvPolyToLaurent P = ∑ d ∈ P.support, AddMonoidAlgebra.single ![(d 0 : ℤ), (d 1 : ℤ)] (P.coeff d) := by
  have h0 : ∀ n : ℕ, (AddMonoidAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) (1 : L) : MvLaurent 2 L) ^ n =
      AddMonoidAlgebra.single ![(n : ℤ), 0] 1 := fun n => by
    induction n with
    | zero => rw [pow_zero, AddMonoidAlgebra.one_def]; congr 1; funext s; fin_cases s <;> rfl
    | succ n ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; funext s; fin_cases s <;> simp
  have h1 : ∀ n : ℕ, (AddMonoidAlgebra.single (Pi.single (1 : Fin 2) (1 : ℤ)) (1 : L) : MvLaurent 2 L) ^ n =
      AddMonoidAlgebra.single ![0, (n : ℤ)] 1 := fun n => by
    induction n with
    | zero => rw [pow_zero, AddMonoidAlgebra.one_def]; congr 1; funext s; fin_cases s <;> rfl
    | succ n ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; funext s; fin_cases s <;> simp
  conv_lhs => rw [P.as_sum, map_sum]
  apply Finset.sum_congr rfl; intro d _
  dsimp only [mvPolyToLaurent]
  change (MvPolynomial.aeval fun j : Fin 2 => (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : L) : MvLaurent 2 L))
      (MvPolynomial.monomial d (P.coeff d)) = _
  rw [MvPolynomial.aeval_monomial]
  have hprod : (d.prod fun i k => (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : L) : MvLaurent 2 L) ^ k) =
      AddMonoidAlgebra.single ![(d 0 : ℤ), (d 1 : ℤ)] (1 : L) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two, h0, h1,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext s; fin_cases s <;> simp
  change AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (P.coeff d) *
    (d.prod fun i k => (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : L) : MvLaurent 2 L) ^ k) = _
  rw [hprod, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- Converting `P : MvPolynomial (Fin 2) L` into `Polynomial (MvLaurent 1 L)` (variable `0` in `MvLaurent 1 L`,
variable `1` as the polynomial indeterminate). -/
def mvPoly2ToLaurPoly (P : MvPolynomial (Fin 2) L) : Polynomial (MvLaurent 1 L) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp mvLaurentConstHom)
    ![Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)), Polynomial.X] P

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma laurPolyEvalHom_mvPoly2ToLaurPoly (P : MvPolynomial (Fin 2) L) (x y : L) (hx : x ≠ 0) :
    laurPolyEvalHom x hx y (mvPoly2ToLaurPoly P) = MvPolynomial.eval ![x, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    dsimp only [mvPoly2ToLaurPoly]
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval_C]
    dsimp only [laurPolyEvalHom]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact RingHom.congr_fun
      (mvLaurentEvalHom_comp_const ![x] (fun j => by rw [Subsingleton.elim j 0]; exact hx)) a
  | add p₁ p₂ h₁ h₂ =>
    dsimp only [mvPoly2ToLaurPoly] at h₁ h₂ ⊢
    rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X p₁ j h₁ =>
    dsimp only [mvPoly2ToLaurPoly] at h₁ ⊢
    rw [map_mul, map_mul, map_mul, h₁, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    congr 1
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      dsimp only [laurPolyEvalHom]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change mvLaurentEval ![x] (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) = x
      rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp only [laurPolyEvalHom]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma coeff_mvPoly2ToLaurPoly (P : MvPolynomial (Fin 2) L) (j : ℕ) :
    (mvPoly2ToLaurPoly P).coeff j =
      ∑ d ∈ P.support.filter (fun d => d 1 = j),
        AddMonoidAlgebra.single ![(d 0 : ℤ)] (P.coeff d) := by
  have hpow : ∀ a : ℕ, (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L) : MvLaurent 1 L) ^ a =
      AddMonoidAlgebra.single ![(a : ℤ)] (1 : L) := fun a => by
    induction a with
    | zero =>
      rw [pow_zero, AddMonoidAlgebra.one_def]; congr 1; funext i; rw [Subsingleton.elim i 0]; rfl
    | succ a ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; funext i; rw [Subsingleton.elim i 0]; simp
  conv_lhs => rw [P.as_sum, mvPoly2ToLaurPoly, map_sum, coeff_finset_sum]
  rw [← Finset.sum_filter_add_sum_filter_not P.support (fun d => d 1 = j)]
  have hmon : ∀ d : Fin 2 →₀ ℕ,
      (MvPolynomial.eval₂Hom (Polynomial.C.comp mvLaurentConstHom)
        ![Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)), Polynomial.X]
        (MvPolynomial.monomial d (P.coeff d))).coeff j =
      if d 1 = j then AddMonoidAlgebra.single ![(d 0 : ℤ)] (P.coeff d) else 0 := fun d => by
    rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
    have hprod : (d.prod fun i e => (![Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)),
        Polynomial.X] i : Polynomial (MvLaurent 1 L)) ^ e) =
        Polynomial.C (AddMonoidAlgebra.single ![(d 0 : ℤ)] (1 : L)) * Polynomial.X ^ d 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← map_pow, hpow]
    rw [hprod, ← mul_assoc, ← map_mul]
    have hcmul : mvLaurentConstHom (k := 1) (P.coeff d) * AddMonoidAlgebra.single ![(d 0 : ℤ)] (1 : L) =
        AddMonoidAlgebra.single ![(d 0 : ℤ)] (P.coeff d) := by
      change AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (P.coeff d) *
        AddMonoidAlgebra.single ![(d 0 : ℤ)] (1 : L) = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hcmul, Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : d 1 = j
    · simp [h1]
    · have hne : j ≠ d 1 := fun h => h1 h.symm
      simp [h1, hne]
  have hzero : ∑ d ∈ P.support.filter (fun d => ¬ d 1 = j),
      (MvPolynomial.eval₂Hom (Polynomial.C.comp mvLaurentConstHom)
        ![Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)), Polynomial.X]
        (MvPolynomial.monomial d (P.coeff d))).coeff j = 0 := by
    apply Finset.sum_eq_zero; intro d hd
    rw [hmon d]; exact ite_eq_right (Finset.mem_filter.mp hd).2
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro d hd
  rw [hmon d]; exact ite_eq_left (Finset.mem_filter.mp hd).2

/-! ### 1.2 Theorem 1A: Local Monomial Normal-Crossings $W_n$ Master Theorem (`hFinRes` ONLY, ZERO `IsHenselianVal`!) -/

/-- **THEOREM 1A (Local Monomial Normal-Crossings $W_n$ Master Theorem — ALL `a, b ≥ 0`, ALL `p ≥ 2`, ALL `n ≥ 1`, `hFinRes` ONLY, ZERO `hFinResidue`, ZERO `IsHenselianVal`!):**
For ANY `a, b : ℕ` and ANY integral `U ∈ 𝒪_L[X, Y]` with unit constant term `U(0, 0) ∈ 𝒪_Lˣ`:
on `{(x, y) ∈ 𝔪_L² | x^a * y^b * U(x, y) ≠ 0}`, the joint $W_n$-image of ANY rational Witt tuple
`W : Fin mw → Wn p n (Localization.Away (X 0 ^ a * X 1 ^ b * U))` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_normal_crossings_monomial_ball_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) (a b : ℕ)
    (U : MvPolynomial (Fin 2) L)
    (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
    (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b * U))) :
    let G : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b * U
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  let G : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b * U
  -- Stratum 1: `x ≠ 0 ∧ y ≠ 0` (2D `IsTermwiseMonomialDom` on `D2 = (𝔪_L \ {0})²`!)
  let D2 : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ HasValGt v (q 0) 0 ∧ HasValGt v (q 1) 0}
  have hD2_nz : ∀ q ∈ D2, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1]
  have hD2_gt : ∀ q ∈ D2, ∀ j : Fin 2, q j ≠ 0 ∧ HasValGt v (q j) 0 := fun q hq j => by
    fin_cases j <;> [exact ⟨hq.1, hq.2.2.1⟩; exact ⟨hq.2.1, hq.2.2.2⟩]
  have hD2_valInv : ∀ q₀ ∈ D2, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D2 := fun q₀ hq₀ q hb => by
    have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact addVal_add_eq_of_hasValGt v (hD2_nz q₀ hq₀ j) (hb j)
    exact ⟨(hi 0).1, (hi 1).1, Or.inr (by rw [(hi 0).2]; exact hq₀.2.2.1.resolve_left hq₀.1),
      Or.inr (by rw [(hi 1).2]; exact hq₀.2.2.2.resolve_left hq₀.2.1)⟩
  let ψ2 : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
  have haeval2 : MvPolynomial.aeval ψ2 G = mvPolyToLaurent G := by
    have hhom : (MvPolynomial.aeval ψ2).toRingHom = mvPolyToLaurent (L := L) (k := 2) := by
      apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c; simp [mvPolyToLaurent]
      · intro j; fin_cases j
        · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
            mvPolyToLaurent, ψ2, Fin.zero_eta, Matrix.cons_val_zero]
          congr 1; funext s; fin_cases s <;> rfl
        · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
            mvPolyToLaurent, ψ2, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          congr 1; funext s; fin_cases s <;> rfl
    exact RingHom.congr_fun hhom G
  have hdom2 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2 G) D2 := by
    rw [haeval2]
    dsimp only [G]
    rw [map_mul, map_mul, map_pow, map_pow]
    have hX0 : IsTermwiseMonomialDom v (mvPolyToLaurent (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L)) D2 := by
      simpa [mvPolyToLaurent] using isTermwiseMonomialDom_single v (one_ne_zero : (1 : L) ≠ 0) (Pi.single (0 : Fin 2) (1 : ℤ)) D2
    have hX1 : IsTermwiseMonomialDom v (mvPolyToLaurent (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L)) D2 := by
      simpa [mvPolyToLaurent] using isTermwiseMonomialDom_single v (one_ne_zero : (1 : L) ≠ 0) (Pi.single (1 : Fin 2) (1 : ℤ)) D2
    exact isTermwiseMonomialDom_mul v
      (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_pow_w11 v hX0 a) (isTermwiseMonomialDom_pow_w11 v hX1 b))
      (isTermwiseMonomialDom_unit_const_ball v U hU_int hU0 D2 hD2_gt)
  have hP2 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ2
    (MvPolynomial.aeval ψ2 G) 1 1 (by rw [mul_one, pow_one]) D2 hD2_nz hD2_valInv hdom2 W
  -- Stratum 2: `x = 0 ∧ y ≠ 0` (only nonempty when `a = 0`!)
  let P_x0 : (Fin mw → Wn p n L) → Prop := fun ξ =>
    ∃ (y : L) (_ : y ≠ 0) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0),
      ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
  have hP_x0 : IsFiniteUnionAffineCosetsWn p P_x0 := by
    cases a with
    | succ a' =>
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      constructor
      · intro h; exact h.elim
      · rintro ⟨y, _, _, hG, _⟩
        exfalso; apply hG
        dsimp only [G]; simp [zero_pow (Nat.succ_ne_zero a')]
    | zero =>
      let D1 : Set (Fin 1 → L) := {q : Fin 1 → L | q 0 ≠ 0 ∧ HasValGt v (q 0) 0}
      have hD1_nz : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1
      have hD1_gt : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 ∧ HasValGt v (q j) 0 := fun q hq j => by
        rw [Subsingleton.elim j 0]; exact hq
      have hD1_valInv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
          (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb => by
        have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
        rw [← hrew] at hne hval
        exact ⟨hne, Or.inr (by rw [hval]; exact hq₀.2.resolve_left hq₀.1)⟩
      let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
      let U_0y : MvPolynomial (Fin 1) L := MvPolynomial.bind₁ ![0, MvPolynomial.X (0 : Fin 1)] U
      have hU0y_int : ∀ d, HasValGe v (U_0y.coeff d) 0 := fun d => by
        dsimp only [U_0y]; rw [U.as_sum, map_sum, MvPolynomial.coeff_sum]
        apply hasValGe_sum; intro e _
        rw [MvPolynomial.bind₁_monomial]
        have hprod : (e.prod fun i k => (![0, MvPolynomial.X (0 : Fin 1)] i : MvPolynomial (Fin 1) L) ^ k) =
            (0 : MvPolynomial (Fin 1) L) ^ e 0 * MvPolynomial.X (0 : Fin 1) ^ e 1 := by
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]; rfl
        change HasValGe v ((MvPolynomial.C (U.coeff e) * (e.prod fun i k => (![0, MvPolynomial.X (0 : Fin 1)] i : MvPolynomial (Fin 1) L) ^ k)).coeff d) 0
        rw [hprod]
        by_cases he0 : e 0 = 0
        · rw [he0, pow_zero, one_mul, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          split_ifs; exact hU_int e; exact Or.inl rfl
        · rw [zero_pow he0, zero_mul, mul_zero, AddMonoidAlgebra.coeff_zero]; exact Or.inl rfl
      have hU0y_0 : MvPolynomial.eval 0 U_0y = MvPolynomial.eval 0 U := by
        dsimp only [U_0y]
        change MvPolynomial.eval₂Hom (RingHom.id L) 0 (MvPolynomial.bind₁ ![0, MvPolynomial.X 0] U) = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        have hfn : (fun i : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) (0 : Fin 1 → L) (![0, MvPolynomial.X 0] i)) = 0 := by
          funext i; fin_cases i <;> simp
        rw [hfn]; rfl
      have haeval_U : MvPolynomial.aeval ψ_x0 U = mvPolyToLaurent U_0y := by
        dsimp only [U_0y]
        have hhom : (MvPolynomial.aeval ψ_x0).toRingHom =
            (mvPolyToLaurent (L := L) (k := 1)).comp (MvPolynomial.bind₁ ![0, MvPolynomial.X (0 : Fin 1)]).toRingHom := by
          apply MvPolynomial.ringHom_ext'
          · apply RingHom.ext; intro c; simp [mvPolyToLaurent]
          · intro j; fin_cases j
            · simp [ψ_x0]
            · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, AlgHom.coe_toRingHom,
                MvPolynomial.aeval_X, MvPolynomial.bind₁_X_right, mvPolyToLaurent, ψ_x0,
                Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
              congr 1; funext s; rw [Subsingleton.elim s 0]; rfl
        exact RingHom.congr_fun hhom U
      have hdom_x0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_x0 G) D1 := by
        dsimp only [G]; rw [pow_zero, one_mul, map_mul, map_pow, haeval_U]
        have hX1 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_x0 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L)) D1 := by
          rw [MvPolynomial.aeval_X]
          exact isTermwiseMonomialDom_single v one_ne_zero ![1] D1
        exact isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_pow_w11 v hX1 b)
          (isTermwiseMonomialDom_unit_const_ball v U_0y hU0y_int (by rwa [hU0y_0]) D1 hD1_gt)
      have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_x0
        (MvPolynomial.aeval ψ_x0 G) 1 1 (by rw [mul_one, pow_one]) D1 hD1_nz hD1_valInv hdom_x0 W
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
      have hpt_eq : ∀ y : L, (fun i : Fin 2 => mvLaurentEval ![y] (ψ_x0 i)) = ![0, y] := fun y => by
        funext i; fin_cases i
        · simp [ψ_x0, mvLaurentEval]
        · change mvLaurentEval ![y] (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) = y
          rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
      constructor
      · rintro ⟨q, hqD, hG, hsol⟩
        have hq : q = ![q 0] := by funext s; rw [Subsingleton.elim s 0]; rfl
        have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, q 0] := by rw [hq]; exact hpt_eq (q 0)
        refine ⟨q 0, hqD.1, hqD.2, by rwa [← hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
      · rintro ⟨y, hy0, hygt, hG, hsol⟩
        refine ⟨![y], ⟨hy0, hygt⟩, by rwa [hpt_eq y], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt_eq y)]; exact hsol i
  -- Stratum 3: `x ≠ 0 ∧ y = 0` (only nonempty when `b = 0`!)
  let P_y0 : (Fin mw → Wn p n L) → Prop := fun ξ =>
    ∃ (x : L) (_ : x ≠ 0) (_ : HasValGt v x 0) (hG : MvPolynomial.eval ![x, 0] G ≠ 0),
      ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
  have hP_y0 : IsFiniteUnionAffineCosetsWn p P_y0 := by
    cases b with
    | succ b' =>
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      constructor
      · intro h; exact h.elim
      · rintro ⟨x, _, _, hG, _⟩
        exfalso; apply hG
        dsimp only [G]; simp [zero_pow (Nat.succ_ne_zero b')]
    | zero =>
      let D1 : Set (Fin 1 → L) := {q : Fin 1 → L | q 0 ≠ 0 ∧ HasValGt v (q 0) 0}
      have hD1_nz : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1
      have hD1_gt : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 ∧ HasValGt v (q j) 0 := fun q hq j => by
        rw [Subsingleton.elim j 0]; exact hq
      have hD1_valInv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
          (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb => by
        have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
        rw [← hrew] at hne hval
        exact ⟨hne, Or.inr (by rw [hval]; exact hq₀.2.resolve_left hq₀.1)⟩
      let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
      let U_x0 : MvPolynomial (Fin 1) L := MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 1), 0] U
      have hUx0_int : ∀ d, HasValGe v (U_x0.coeff d) 0 := fun d => by
        dsimp only [U_x0]; rw [U.as_sum, map_sum, MvPolynomial.coeff_sum]
        apply hasValGe_sum; intro e _
        rw [MvPolynomial.bind₁_monomial]
        have hprod : (e.prod fun i k => (![MvPolynomial.X (0 : Fin 1), 0] i : MvPolynomial (Fin 1) L) ^ k) =
            MvPolynomial.X (0 : Fin 1) ^ e 0 * (0 : MvPolynomial (Fin 1) L) ^ e 1 := by
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]; rfl
        change HasValGe v ((MvPolynomial.C (U.coeff e) * (e.prod fun i k => (![MvPolynomial.X (0 : Fin 1), 0] i : MvPolynomial (Fin 1) L) ^ k)).coeff d) 0
        rw [hprod]
        by_cases he1 : e 1 = 0
        · rw [he1, pow_zero, mul_one, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          split_ifs; exact hU_int e; exact Or.inl rfl
        · rw [zero_pow he1, mul_zero, mul_zero, AddMonoidAlgebra.coeff_zero]; exact Or.inl rfl
      have hUx0_0 : MvPolynomial.eval 0 U_x0 = MvPolynomial.eval 0 U := by
        dsimp only [U_x0]
        change MvPolynomial.eval₂Hom (RingHom.id L) 0 (MvPolynomial.bind₁ ![MvPolynomial.X 0, 0] U) = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        have hfn : (fun i : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) (0 : Fin 1 → L) (![MvPolynomial.X 0, 0] i)) = 0 := by
          funext i; fin_cases i <;> simp
        rw [hfn]; rfl
      have haeval_U : MvPolynomial.aeval ψ_y0 U = mvPolyToLaurent U_x0 := by
        dsimp only [U_x0]
        have hhom : (MvPolynomial.aeval ψ_y0).toRingHom =
            (mvPolyToLaurent (L := L) (k := 1)).comp (MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 1), 0]).toRingHom := by
          apply MvPolynomial.ringHom_ext'
          · apply RingHom.ext; intro c; simp [mvPolyToLaurent]
          · intro j; fin_cases j
            · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, AlgHom.coe_toRingHom,
                MvPolynomial.aeval_X, MvPolynomial.bind₁_X_right, mvPolyToLaurent, ψ_y0,
                Fin.zero_eta, Matrix.cons_val_zero]
              congr 1; funext s; rw [Subsingleton.elim s 0]; rfl
            · simp [ψ_y0]
        exact RingHom.congr_fun hhom U
      have hdom_y0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_y0 G) D1 := by
        dsimp only [G]; rw [pow_zero, mul_one, map_mul, map_pow, haeval_U]
        have hX0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_y0 (MvPolynomial.X (R := L) (0 : Fin 2))) D1 := by
          rw [MvPolynomial.aeval_X]
          exact isTermwiseMonomialDom_single v one_ne_zero ![1] D1
        exact isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_pow_w11 v hX0 a)
          (isTermwiseMonomialDom_unit_const_ball v U_x0 hUx0_int (by rwa [hUx0_0]) D1 hD1_gt)
      have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_y0
        (MvPolynomial.aeval ψ_y0 G) 1 1 (by rw [mul_one, pow_one]) D1 hD1_nz hD1_valInv hdom_y0 W
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
      have hpt_eq : ∀ x : L, (fun i : Fin 2 => mvLaurentEval ![x] (ψ_y0 i)) = ![x, 0] := fun x => by
        funext i; fin_cases i
        · change mvLaurentEval ![x] (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) = x
          rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
        · simp [ψ_y0, mvLaurentEval]
      constructor
      · rintro ⟨q, hqD, hG, hsol⟩
        have hq : q = ![q 0] := by funext s; rw [Subsingleton.elim s 0]; rfl
        have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_y0 i)) = ![q 0, 0] := by rw [hq]; exact hpt_eq (q 0)
        refine ⟨q 0, hqD.1, hqD.2, by rwa [← hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
      · rintro ⟨x, hx0, hxgt, hG, hsol⟩
        refine ⟨![x], ⟨hx0, hxgt⟩, by rwa [hpt_eq x], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt_eq x)]; exact hsol i
  -- Stratum 4: `(0, 0)` (singleton coset if `G(0, 0) ≠ 0`, empty otherwise!)
  let P_00 : (Fin mw → Wn p n L) → Prop := fun ξ =>
    ∃ (hG : MvPolynomial.eval ![0, 0] G ≠ 0),
      ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
  have hP_00 : IsFiniteUnionAffineCosetsWn p P_00 := by
    by_cases h00 : MvPolynomial.eval ![0, 0] G ≠ 0
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
        (isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) h00))
      constructor
      · intro h; exact ⟨h00, h⟩
      · rintro ⟨_, h⟩; exact h
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      constructor
      · intro h; exact h.elim
      · rintro ⟨hG, _⟩; exact h00 hG
  -- Combine all 4 strata!
  have hall := isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hP2 hP_x0)
    (isFiniteUnionAffineCosetsWn_or p hP_y0 hP_00)
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
  have hpt2 : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) = ![q 0, q 1] := fun q => by
    funext i; fin_cases i
    · change mvLaurentEval q (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L)) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
    · change mvLaurentEval q (AddMonoidAlgebra.single ![0, (1 : ℤ)] (1 : L)) = q 1
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
  constructor
  · rintro ((⟨q, hqD, hG, hsol⟩ | ⟨y, _, hygt, hG, hsol⟩) | (⟨x, _, hxgt, hG, hsol⟩ | ⟨hG, hsol⟩))
    · refine ⟨q 0, q 1, hqD.2.2.1, hqD.2.2.2, by rwa [← hpt2 q], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt2 q).symm]; exact hsol i
    · exact ⟨0, y, hasValGt_zero v 0, hygt, hG, hsol⟩
    · exact ⟨x, 0, hxgt, hasValGt_zero v 0, hG, hsol⟩
    · exact ⟨0, 0, hasValGt_zero v 0, hasValGt_zero v 0, hG, hsol⟩
  · rintro ⟨x, y, hxgt, hygt, hG, hsol⟩
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · subst hy0; exact Or.inr (Or.inr ⟨hG, hsol⟩)
      · exact Or.inl (Or.inr ⟨y, hy0, hygt, hG, hsol⟩)
    · by_cases hy0 : y = 0
      · subst hy0; exact Or.inr (Or.inl ⟨x, hx0, hxgt, hG, hsol⟩)
      · left; left
        refine ⟨![x, y], ⟨hx0, hy0, hxgt, hygt⟩, by rwa [hpt2 ![x, y]], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt2 ![x, y])]; exact hsol i

/-! ### 1.3 Theorem 1B: Embedded Normal Crossings on an Exceptional Divisor `X^a * H^b * U` (`hFinRes` ONLY!) -/

/-- **THEOREM 1B (Embedded Normal-Crossings Master Theorem on an Exceptional Divisor — ALL `a, b ≥ 0`, ALL `p ≥ 2`, ALL `n ≥ 1`, `IsHenselianVal v` + `hFinRes` ONLY, ZERO `hFinResidue`!):**
For ANY `a, b : ℕ`, ANY integral `H, U ∈ 𝒪_L[X, Y]` with `H(0, 0) ∈ 𝔪_L`,
`∂_Y H(0, 0) = H.coeff (single 1 1) ∈ 𝒪_Lˣ` (smooth curve transverse to the exceptional divisor `X = 0`),
and `U(0, 0) ∈ 𝒪_Lˣ`:
on `{(x, y) ∈ 𝔪_L² | x^a * H(x, y)^b * U(x, y) ≠ 0}`, the joint $W_n$-image of ANY rational Witt tuple
`W : Fin mw → Wn p n (Localization.Away (X 0 ^ a * H ^ b * U))` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_normal_crossings_axis_smooth_ball_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) (a b : ℕ)
    (H U : MvPolynomial (Fin 2) L)
    (hH_int : ∀ d, HasValGe v (H.coeff d) 0)
    (hH0 : HasValGt v (MvPolynomial.eval 0 H) 0)
    (hHY : H.coeff (Finsupp.single (1 : Fin 2) 1) ≠ 0 ∧
           addVal v (H.coeff (Finsupp.single (1 : Fin 2) 1)) = 0)
    (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
    (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) ^ a * H ^ b * U))) :
    let G : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) ^ a * H ^ b * U
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  cases b with
  | zero =>
    have hG_eq : MvPolynomial.X (0 : Fin 2) ^ a * H ^ 0 * U =
        MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ 0 * U := by simp
    have hmain := rat2_normal_crossings_monomial_ball_Wn v p hHensel hNontriv hFinRes hn a 0 U hU_int hU0
      (hG_eq ▸ W)
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
    cases hG_eq; exact Iff.rfl
  | succ b' =>
    let G : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) ^ a * H ^ (b' + 1) * U
    let HU : MvPolynomial (Fin 2) L := H * U
    have hHU_int : ∀ d, HasValGe v (HU.coeff d) 0 := mvPoly2_mul_int v H U hH_int hU_int
    have hHU0 : HasValGt v (MvPolynomial.eval 0 HU) 0 := by
      dsimp only [HU]; rw [map_mul]
      have hm := hasValGt_mul_of_gt_ge v hH0 (Or.inr (le_of_eq hU0.2.symm))
      rwa [add_zero] at hm
    have hHU_c0 : HU.coeff 0 = MvPolynomial.eval 0 HU := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    have hH_c0 : H.coeff 0 = MvPolynomial.eval 0 H := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    have hU_c0 : U.coeff 0 = MvPolynomial.eval 0 U := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    have hHU_Y_eq : HU.coeff (Finsupp.single (1 : Fin 2) 1) =
        H.coeff (Finsupp.single (1 : Fin 2) 1) * U.coeff 0 +
        H.coeff 0 * U.coeff (Finsupp.single (1 : Fin 2) 1) := by
      dsimp only [HU]; rw [MvPolynomial.coeff_mul]
      have hpair : HasAntidiagonal.antidiagonal (Finsupp.single (1 : Fin 2) 1) =
          {(Finsupp.single (1 : Fin 2) 1, 0), (0, Finsupp.single (1 : Fin 2) 1)} := by
        ext ⟨d₁, d₂⟩
        simp only [HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro h
          have h0 : d₁ 0 + d₂ 0 = 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simpa using this
          have h1 : d₁ 1 + d₂ 1 = 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simpa using this
          by_cases h11 : d₁ 1 = 0
          · right; constructor <;> (ext j; fin_cases j <;> simp <;> omega)
          · left; constructor <;> (ext j; fin_cases j <;> simp <;> omega)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [hpair, Finset.sum_pair]
      intro heq
      have := congrArg (fun q : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => q.1 1) heq; simp at this
    have hHU_Y : HU.coeff (Finsupp.single (1 : Fin 2) 1) ≠ 0 ∧
        addVal v (HU.coeff (Finsupp.single (1 : Fin 2) 1)) = 0 := by
      rw [hHU_Y_eq, hU_c0, hH_c0]
      have hlead_ne : H.coeff (Finsupp.single (1 : Fin 2) 1) * MvPolynomial.eval 0 U ≠ 0 :=
        mul_ne_zero hHY.1 hU0.1
      have hlead_val : addVal v (H.coeff (Finsupp.single (1 : Fin 2) 1) * MvPolynomial.eval 0 U) = 0 := by
        rw [addVal_mul v hHY.1 hU0.1, hHY.2, hU0.2, add_zero]
      have hrem_gt : HasValGt v (MvPolynomial.eval 0 H * U.coeff (Finsupp.single (1 : Fin 2) 1)) 0 := by
        have hm := hasValGt_mul_of_gt_ge v hH0 (hU_int (Finsupp.single (1 : Fin 2) 1))
        rwa [add_zero] at hm
      have h := addVal_add_eq_of_hasValGt v hlead_ne (by rwa [hlead_val])
      exact ⟨h.1, h.2.trans hlead_val⟩
    set u₀ : L := HU.coeff (Finsupp.single (1 : Fin 2) 1)
    -- Part 1: `x ∈ 𝔪_L \ {0}, y ∈ 𝔪_L` via Wave 10's `rat2_laurent_smooth_annulus_Wn`!
    let D₁ : Set L := {x : L | x ≠ 0 ∧ HasValGt v x 0}
    have hD₁_nz : ∀ x ∈ D₁, x ≠ 0 := fun _ hx => hx.1
    have hD₁_valInv : ∀ x₀ ∈ D₁, ∀ x : L, HasValGt v (x - x₀) (addVal v x₀) → x ∈ D₁ := fun x₀ hx₀ x hb => by
      have hrew : x = x₀ + (x - x₀) := by ring
      have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hx₀.1 hb
      rw [← hrew] at hne hval
      exact ⟨hne, Or.inr (by rw [hval]; exact hx₀.2.resolve_left hx₀.1)⟩
    let H_laur : Polynomial (MvLaurent 1 L) := mvPoly2ToLaurPoly HU
    let ψ_laur : Fin 2 → Polynomial (MvLaurent 1 L) :=
      ![Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)), Polynomial.X]
    let Q_laur : Polynomial (MvLaurent 1 L) :=
      Polynomial.C (AddMonoidAlgebra.single ![-(a : ℤ)] (1 : L)) * mvPoly2ToLaurPoly (U ^ b')
    have hdiv_laur :
        MvPolynomial.eval₂Hom (Polynomial.C.comp mvLaurentConstHom) ψ_laur G * Q_laur =
        H_laur ^ (b' + 1) := by
      have hpow_pos : ∀ k : ℕ, (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L) : MvLaurent 1 L) ^ k =
          AddMonoidAlgebra.single ![(k : ℤ)] (1 : L) := fun k => by
        induction k with
        | zero =>
          rw [pow_zero, AddMonoidAlgebra.one_def]; congr 1; funext j; rw [Subsingleton.elim j 0]; rfl
        | succ k ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; funext j; rw [Subsingleton.elim j 0]; simp
      have hX_inv : (Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) : Polynomial (MvLaurent 1 L)) ^ a *
          Polynomial.C (AddMonoidAlgebra.single ![-(a : ℤ)] (1 : L)) = 1 := by
        rw [← map_pow, hpow_pos a, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
        have h0 : ![(a : ℤ)] + ![-(a : ℤ)] = (0 : Fin 1 → ℤ) := by
          funext j; rw [Subsingleton.elim j 0]; simp
        rw [h0, ← AddMonoidAlgebra.one_def, map_one]
      have hG_ev : MvPolynomial.eval₂Hom (Polynomial.C.comp mvLaurentConstHom) ψ_laur G =
          (Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L))) ^ a *
          mvPoly2ToLaurPoly H ^ (b' + 1) * mvPoly2ToLaurPoly U := by
        dsimp only [G, mvPoly2ToLaurPoly]
        rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval₂Hom_X']
        simp [ψ_laur]
      rw [hG_ev]
      dsimp only [Q_laur, H_laur, HU]
      have hHU_ev : mvPoly2ToLaurPoly (H * U) = mvPoly2ToLaurPoly H * mvPoly2ToLaurPoly U := by
        dsimp only [mvPoly2ToLaurPoly]; rw [map_mul]
      have hUb_ev : mvPoly2ToLaurPoly (U ^ b') = mvPoly2ToLaurPoly U ^ b' := by
        dsimp only [mvPoly2ToLaurPoly]; rw [map_pow]
      rw [hHU_ev, hUb_ev, mul_pow]
      calc ((Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L))) ^ a * mvPoly2ToLaurPoly H ^ (b' + 1) *
              mvPoly2ToLaurPoly U) *
            (Polynomial.C (AddMonoidAlgebra.single ![-(a : ℤ)] (1 : L)) * mvPoly2ToLaurPoly U ^ b')
          = ((Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L))) ^ a *
              Polynomial.C (AddMonoidAlgebra.single ![-(a : ℤ)] (1 : L))) *
            (mvPoly2ToLaurPoly H ^ (b' + 1) * (mvPoly2ToLaurPoly U ^ b' * mvPoly2ToLaurPoly U)) := by ring
        _ = mvPoly2ToLaurPoly H ^ (b' + 1) * mvPoly2ToLaurPoly U ^ (b' + 1) := by
            rw [hX_inv, one_mul, pow_succ (mvPoly2ToLaurPoly U) b']
    have hcoeff_single : ∀ (j : ℕ) (q : Fin 1 → ℤ),
        ((H_laur.coeff j).coeff q) =
          if h : 0 ≤ q 0 then HU.coeff (Finsupp.single (0 : Fin 2) (q 0).toNat + Finsupp.single (1 : Fin 2) j)
          else 0 := fun j q => by
      dsimp only [H_laur]
      rw [coeff_mvPoly2ToLaurPoly]
      have hsum_c : ∀ s : Finset (Fin 2 →₀ ℕ),
          (∑ d ∈ s, (AddMonoidAlgebra.single ![(d 0 : ℤ)] (HU.coeff d) : MvLaurent 1 L)).coeff q =
          ∑ d ∈ s, (if ![(d 0 : ℤ)] = q then HU.coeff d else 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [AddMonoidAlgebra.coeff_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, ih, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [hsum_c]
      split_ifs with hq0
      · set a0 : ℕ := (q 0).toNat
        have hq_eq : q = ![(a0 : ℤ)] := by
          funext s; rw [Subsingleton.elim s 0]; simp [a0, Int.toNat_of_nonneg hq0]
        set d0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) a0 + Finsupp.single (1 : Fin 2) j
        have hd0_0 : d0 0 = a0 := by simp [d0]
        have hd0_1 : d0 1 = j := by simp [d0]
        by_cases hmem : d0 ∈ HU.support
        · have hmemf : d0 ∈ HU.support.filter (fun d => d 1 = j) := Finset.mem_filter.mpr ⟨hmem, hd0_1⟩
          rw [Finset.sum_eq_single d0]
          · exact ite_eq_left (by rw [hd0_0, hq_eq])
          · intro d hd hne
            apply ite_eq_right
            intro heq; apply hne
            have h0eq : (d 0 : ℤ) = q 0 := congrArg (fun f : Fin 1 → ℤ => f 0) heq
            have hd0_eq : d 0 = a0 := by omega
            have hd1_eq : d 1 = j := (Finset.mem_filter.mp hd).2
            ext s; fin_cases s <;> simp [d0, hd0_eq, hd1_eq]
          · intro h; exact (h hmemf).elim
        · have hc0 : HU.coeff d0 = 0 := MvPolynomial.notMem_support_iff.mp hmem
          rw [hc0]
          apply Finset.sum_eq_zero; intro d hd
          apply ite_eq_right
          intro heq
          have h0eq : (d 0 : ℤ) = q 0 := congrArg (fun f : Fin 1 → ℤ => f 0) heq
          have hd0_eq : d 0 = a0 := by omega
          have hd1_eq : d 1 = j := (Finset.mem_filter.mp hd).2
          have hdeq : d = d0 := by ext s; fin_cases s <;> simp [d0, hd0_eq, hd1_eq]
          exact hmem (hdeq ▸ (Finset.mem_filter.mp hd).1)
      · apply Finset.sum_eq_zero; intro d _
        apply ite_eq_right
        intro heq
        have h0eq : (d 0 : ℤ) = q 0 := congrArg (fun f : Fin 1 → ℤ => f 0) heq
        omega
    have hH0_cond : ∀ x ∈ D₁, ∀ q ∈ (H_laur.coeff 0).coeff.support,
        0 < addVal v ((H_laur.coeff 0).coeff q) + (q 0 : ℝ) * addVal v x := by
      intro x hxD q hq
      have hne : (H_laur.coeff 0).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      have hq_nn : 0 ≤ q 0 := by
        by_contra hlt; rw [hcoeff_single 0 q, dite_eq_right hlt] at hne; exact hne rfl
      rw [hcoeff_single 0 q, dite_eq_left hq_nn] at hne ⊢
      have hvx : 0 < addVal v x := hxD.2.resolve_left hxD.1
      by_cases hq0 : q 0 = 0
      · have hd0 : Finsupp.single (0 : Fin 2) (q 0).toNat + Finsupp.single (1 : Fin 2) 0 = 0 := by
          simp [hq0]
        rw [hd0] at hne ⊢
        rw [hq0]; simp only [Int.cast_zero, zero_mul, add_zero]
        rw [hHU_c0] at hne ⊢
        exact hHU0.resolve_left hne
      · have hpos : 0 < (q 0 : ℝ) := by exact_mod_cast lt_of_le_of_ne hq_nn (Ne.symm hq0)
        have hge := (hHU_int _).resolve_left hne
        nlinarith
    have hH1_cond : ∀ x ∈ D₁, ∀ q ∈ (H_laur.coeff 1 - AddMonoidAlgebra.single 0 u₀).coeff.support,
        0 < addVal v ((H_laur.coeff 1 - AddMonoidAlgebra.single 0 u₀).coeff q) + (q 0 : ℝ) * addVal v x := by
      intro x hxD q hq
      have hne : (H_laur.coeff 1 - AddMonoidAlgebra.single 0 u₀).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      have hsub : (H_laur.coeff 1 - AddMonoidAlgebra.single 0 u₀).coeff q =
          (H_laur.coeff 1).coeff q - (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) u₀).coeff q := by
        rw [AddMonoidAlgebra.coeff_sub]; rfl
      rw [hsub] at hne ⊢
      by_cases hq0 : q = 0
      · subst hq0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl,
          hcoeff_single 1 0, dite_eq_left (by simp : (0 : ℤ) ≤ (0 : Fin 1 → ℤ) 0)] at hne
        simp only [Pi.zero_apply, Int.toNat_zero, Finsupp.single_zero, zero_add] at hne
        exact (hne (sub_self u₀)).elim
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hq0), sub_zero] at hne ⊢
        have hq_nn : 0 ≤ q 0 := by
          by_contra hlt; rw [hcoeff_single 1 q, dite_eq_right hlt] at hne; exact hne rfl
        rw [hcoeff_single 1 q, dite_eq_left hq_nn] at hne ⊢
        have hq0_ne : q 0 ≠ 0 := fun h0 => hq0 (by funext s; rw [Subsingleton.elim s 0]; exact h0)
        have hpos : 0 < (q 0 : ℝ) := by exact_mod_cast lt_of_le_of_ne hq_nn (Ne.symm hq0_ne)
        have hvx : 0 < addVal v x := hxD.2.resolve_left hxD.1
        have hge := (hHU_int _).resolve_left hne
        nlinarith
    have hHj_cond : ∀ j : ℕ, 2 ≤ j → ∀ x ∈ D₁, ∀ q ∈ (H_laur.coeff j).coeff.support,
        0 ≤ addVal v ((H_laur.coeff j).coeff q) + (q 0 : ℝ) * addVal v x := by
      intro j _ x hxD q hq
      have hne : (H_laur.coeff j).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      have hq_nn : 0 ≤ q 0 := by
        by_contra hlt; rw [hcoeff_single j q, dite_eq_right hlt] at hne; exact hne rfl
      rw [hcoeff_single j q, dite_eq_left hq_nn] at hne ⊢
      have hge := (hHU_int _).resolve_left hne
      have hvx : 0 < addVal v x := hxD.2.resolve_left hxD.1
      have hq_nnR : (0 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast hq_nn
      nlinarith
    let W_laur : Fin mw → Wn p n (Localization.Away H_laur) := fun i =>
      wnMap p n (mvPolyLocPullbackLaurPoly ψ_laur G H_laur Q_laur (b' + 1) hdiv_laur) (W i)
    have hPart1_raw := rat2_laurent_smooth_annulus_Wn v p hHenselVal hHensel hNontriv hFinRes hn
      D₁ hD₁_nz hD₁_valInv H_laur u₀ hHU_Y hH0_cond hH1_cond hHj_cond W_laur
    let P_xnz : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (_ : x ≠ 0) (_ : HasValGt v x 0) (_ : HasValGt v y 0)
        (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    have hPart1 : IsFiniteUnionAffineCosetsWn p P_xnz := by
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hPart1_raw
      have hψ_ev : ∀ (x y : L) (hx : x ≠ 0),
          (fun s : Fin 2 => laurPolyEvalHom x hx y (ψ_laur s)) = ![x, y] := fun x y hx => by
        funext s; fin_cases s
        · dsimp only [ψ_laur, laurPolyEvalHom]
          simp only [Fin.zero_eta, Matrix.cons_val_zero, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change mvLaurentEval ![x] (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) = x
          rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
        · dsimp only [ψ_laur, laurPolyEvalHom]
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      have hW_ev : ∀ (x y : L) (hx : x ≠ 0) (hH : laurPolyEvalHom x hx y H_laur ≠ 0)
          (hG : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin mw),
          laurPolyLocWnEval p (W_laur i) hx hH = mvPolyLocWnEval p (W i) hG := fun x y hx hH hG i => by
        ext j; rw [coeff_laurPolyLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [W_laur]; rw [coeff_wnMap]
        rw [laurPolyLocEvalHom_pullback ψ_laur G H_laur Q_laur (b' + 1) hdiv_laur x hx y hH (by rwa [hψ_ev x y hx])]
        have hcg : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
            u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
          rintro u₁ _ hu₁ hu₂ rfl; rfl
        exact hcg _ _ _ _ (hψ_ev x y hx)
      constructor
      · rintro ⟨x, y, hxD, hygt, hH_ne, hsol⟩
        have hHU_ne : MvPolynomial.eval ![x, y] HU ≠ 0 := by
          rwa [← laurPolyEvalHom_mvPoly2ToLaurPoly HU x y hxD.1]
        have hHne : MvPolynomial.eval ![x, y] H ≠ 0 := left_ne_zero_of_mul (by simpa [HU] using hHU_ne)
        have hUne : MvPolynomial.eval ![x, y] U ≠ 0 := right_ne_zero_of_mul (by simpa [HU] using hHU_ne)
        have hG : MvPolynomial.eval ![x, y] G ≠ 0 := by
          dsimp only [G]; simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero a hxD.1) (pow_ne_zero _ hHne)) hUne
        refine ⟨x, y, hxD.1, hxD.2, hygt, hG, fun i => ?_⟩
        rw [← hW_ev x y hxD.1 hH_ne hG i]; exact hsol i
      · rintro ⟨x, y, hx0, hxgt, hygt, hG, hsol⟩
        have hHne : MvPolynomial.eval ![x, y] H ≠ 0 := by
          intro h0; apply hG; dsimp only [G]; simp [h0, zero_pow (Nat.succ_ne_zero b')]
        have hUne : MvPolynomial.eval ![x, y] U ≠ 0 := (mvPoly2_unit_const_ne_zero_on_ball v U hU_int hU0 hxgt hygt).1
        have hH_ne : laurPolyEvalHom x hx0 y H_laur ≠ 0 := by
          dsimp only [H_laur]; rw [laurPolyEvalHom_mvPoly2ToLaurPoly]
          dsimp only [HU]; rw [map_mul]; exact mul_ne_zero hHne hUne
        refine ⟨x, y, ⟨hx0, hxgt⟩, hygt, hH_ne, fun i => ?_⟩
        rw [hW_ev x y hx0 hH_ne hG i]; exact hsol i
    -- Part 2: `x = 0, y ∈ 𝔪_L` (empty if `a ≥ 1`, else 1D Hensel smooth ball on `HU(0, Y)`!)
    let P_x0 : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (y : L) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    have hPart2 : IsFiniteUnionAffineCosetsWn p P_x0 := by
      cases a with
      | succ a' =>
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
        constructor
        · intro h; exact h.elim
        · rintro ⟨y, _, hG, _⟩; exfalso; apply hG
          dsimp only [G]; simp [zero_pow (Nat.succ_ne_zero a')]
      | zero =>
        let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.X 1]
        have hdiv_HU : MvPolynomial.bind₁ ψ_id G * U ^ b' = HU ^ (b' + 1) := by
          have hid : MvPolynomial.bind₁ ψ_id G = G := by
            have hψ : ψ_id = MvPolynomial.X := by funext j; fin_cases j <;> rfl
            rw [hψ, MvPolynomial.bind₁_X_left]; rfl
          rw [hid]; dsimp only [G, HU]; rw [pow_zero, one_mul, mul_pow, pow_succ]; ring
        let W_HU : Fin mw → Wn p n (Localization.Away HU) := fun i =>
          wnMap p n (mvPolyLocPullback ψ_id G HU (U ^ b') (b' + 1) hdiv_HU) (W i)
        let ψ_0y : Fin 2 → Polynomial L := ![0, Polynomial.X]
        let H_0y : Polynomial L := MvPolynomial.eval₂Hom Polynomial.C ψ_0y HU
        have hH0y_coeff : ∀ k : ℕ, H_0y.coeff k = HU.coeff (Finsupp.single (1 : Fin 2) k) := fun k => by
          dsimp only [H_0y]; conv_lhs => rw [HU.as_sum, map_sum, coeff_finset_sum]
          have hterm : ∀ d : Fin 2 →₀ ℕ,
              (MvPolynomial.eval₂Hom Polynomial.C ψ_0y (MvPolynomial.monomial d (HU.coeff d))).coeff k =
              if d = Finsupp.single (1 : Fin 2) k then HU.coeff d else 0 := fun d => by
            rw [MvPolynomial.eval₂Hom_monomial]
            have hprod : (d.prod fun i e => (ψ_0y i) ^ e) =
                (0 : Polynomial L) ^ d 0 * Polynomial.X ^ d 1 := by
              rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]; rfl
            rw [hprod]
            by_cases hd0 : d 0 = 0
            · rw [hd0, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow]
              by_cases h1 : k = d 1
              · rw [ite_eq_left h1, ite_eq_left (by ext s; fin_cases s <;> simp [hd0, h1])]
              · rw [ite_eq_right h1, ite_eq_right (fun heq => h1 (by have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simpa using this.symm))]
            · rw [zero_pow hd0, zero_mul, mul_zero, Polynomial.coeff_zero, ite_eq_right]
              intro heq; apply hd0; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa using this
          simp_rw [hterm]
          by_cases hmem : Finsupp.single (1 : Fin 2) k ∈ HU.support
          · rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) k)]
            · simp
            · intro d _ hne; exact ite_eq_right hne
            · intro h; exact (h hmem).elim
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            apply Finset.sum_eq_zero; intro d hd
            exact ite_eq_right (fun (h : d = Finsupp.single (1 : Fin 2) k) => hmem (h ▸ hd))
        have hH0y_int : ∀ k, HasValGe v (H_0y.coeff k) 0 := fun k => by
          rw [hH0y_coeff k]; exact hHU_int _
        have hH0y_0 : HasValGt v (H_0y.eval 0) 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, hH0y_coeff 0, Finsupp.single_zero, hHU_c0]
          exact hHU0
        have hH0y_der : H_0y.derivative.eval 0 ≠ 0 ∧ addVal v (H_0y.derivative.eval 0) = 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
          simp only [zero_add, Nat.cast_zero, mul_one, hH0y_coeff 1]
          exact hHU_Y
        have h1d := rat2_poly1_hensel_smooth_ball_Wn v p hHenselVal hHensel hNontriv hFinRes hn
          HU ψ_0y H_0y 1 one_ne_zero (by simp [H_0y]) hH0y_int hH0y_0 hH0y_der W_HU
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) h1d
        have hψ_pt : ∀ y : L, ![Polynomial.eval y (ψ_0y 0), Polynomial.eval y (ψ_0y 1)] = ![0, y] := fun y => by
          funext s; fin_cases s <;> simp [ψ_0y]
        have hdiv0 : G * U ^ b' = HU ^ (b' + 1) := by
          dsimp only [G, HU]; rw [pow_zero, one_mul, mul_pow, pow_succ]; ring
        constructor
        · rintro ⟨y, hygt, hHU_ne, hsol⟩
          have hHU_ne' : MvPolynomial.eval ![0, y] HU ≠ 0 := by rwa [← hψ_pt y]
          have hHne : MvPolynomial.eval ![0, y] H ≠ 0 := left_ne_zero_of_mul (by simpa [HU] using hHU_ne')
          have hUne : MvPolynomial.eval ![0, y] U ≠ 0 := right_ne_zero_of_mul (by simpa [HU] using hHU_ne')
          have hG : MvPolynomial.eval ![0, y] G ≠ 0 := by
            dsimp only [G]; rw [pow_zero, one_mul, map_mul, map_pow]
            exact mul_ne_zero (pow_ne_zero _ hHne) hUne
          refine ⟨y, hygt, hG, fun i => ?_⟩
          have hev := mvPolyLocWnEval_of_mul_eq_pow p hdiv0 W 0 y hHU_ne' hG i
          dsimp only at hev
          rw [← hev, mvPolyLocWnEval_congr p (W_HU i) hHU_ne' hHU_ne (hψ_pt y).symm]
          exact hsol i
        · rintro ⟨y, hygt, hG, hsol⟩
          have hHne : MvPolynomial.eval ![0, y] H ≠ 0 := by
            intro h0; apply hG; dsimp only [G]; simp [h0, zero_pow (Nat.succ_ne_zero b')]
          have hUne : MvPolynomial.eval ![0, y] U ≠ 0 :=
            (mvPoly2_unit_const_ne_zero_on_ball v U hU_int hU0 (hasValGt_zero v 0) hygt).1
          have hHU_ne' : MvPolynomial.eval ![0, y] HU ≠ 0 := by
            dsimp only [HU]; rw [map_mul]; exact mul_ne_zero hHne hUne
          have hHU_ne : MvPolynomial.eval ![Polynomial.eval y (ψ_0y 0), Polynomial.eval y (ψ_0y 1)] HU ≠ 0 := by
            rwa [hψ_pt y]
          refine ⟨y, hygt, hHU_ne, fun i => ?_⟩
          have hev := mvPolyLocWnEval_of_mul_eq_pow p hdiv0 W 0 y hHU_ne' hG i
          dsimp only at hev
          rw [mvPolyLocWnEval_congr p (W_HU i) hHU_ne hHU_ne' (hψ_pt y), hev]
          exact hsol i
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
      (isFiniteUnionAffineCosetsWn_or p hPart1 hPart2)
    constructor
    · rintro (⟨x, y, _, hxgt, hygt, hG, hsol⟩ | ⟨y, hygt, hG, hsol⟩)
      · exact ⟨x, y, hxgt, hygt, hG, hsol⟩
      · exact ⟨0, y, hasValGt_zero v 0, hygt, hG, hsol⟩
    · rintro ⟨x, y, hxgt, hygt, hG, hsol⟩
      by_cases hx0 : x = 0
      · subst hx0; exact Or.inr ⟨y, hygt, hG, hsol⟩
      · exact Or.inl ⟨x, y, hx0, hxgt, hygt, hG, hsol⟩

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- Coefficient transformation under coordinate swap `(X, Y) ↦ (Y, X)`. -/
lemma coeff_bind₁_swap (P : MvPolynomial (Fin 2) L) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.bind₁ ![MvPolynomial.X (1 : Fin 2), MvPolynomial.X (0 : Fin 2)] P).coeff d =
      P.coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0)) := by
  let ψ_sw : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 1, MvPolynomial.X 0]
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ e : Fin 2 →₀ ℕ,
      (MvPolynomial.bind₁ ψ_sw (MvPolynomial.monomial e (P.coeff e))).coeff d =
      if e = Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0) then P.coeff e else 0 := fun e => by
    rw [MvPolynomial.bind₁_monomial]
    have hprod : (e.prod fun i k => ψ_sw i ^ k) =
        MvPolynomial.monomial (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0)) 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp only [ψ_sw, Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.X, MvPolynomial.monomial_pow,
        one_pow, MvPolynomial.monomial_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul, add_comm]
    change (MvPolynomial.C (P.coeff e) * (e.prod fun i k => ψ_sw i ^ k)).coeff d = _
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases h1 : Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 0) = d
    · rw [ite_eq_left h1, ite_eq_left]
      ext s; fin_cases s
      · have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1; simpa using this
      · have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1; simpa using this
    · rw [ite_eq_right h1, ite_eq_right]
      intro h2; apply h1; subst h2; ext s; fin_cases s <;> simp
  change (∑ e ∈ P.support, (MvPolynomial.bind₁ ψ_sw (MvPolynomial.monomial e (P.coeff e))).coeff d) = _
  simp_rw [hterm]
  by_cases hmem : Finsupp.single (0 : Fin 2) (d 1) + Finsupp.single (1 : Fin 2) (d 0) ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0))]
    · rw [ite_eq_left rfl]
    · intro e _ hne; exact ite_eq_right hne
    · intro h; exact (h hmem).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    apply Finset.sum_eq_zero; intro e he
    exact ite_eq_right (fun (h : e = Finsupp.single (0 : Fin 2) (d 1) + Finsupp.single (1 : Fin 2) (d 0)) => hmem (h ▸ he))

/-- **THEOREM 1B' (Swapped Axis `Y^a * H^b * U` Embedded Normal-Crossings Master Theorem — `hFinRes` ONLY!):** -/
theorem rat2_normal_crossings_axis_smooth_swap_ball_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) (a b : ℕ)
    (H U : MvPolynomial (Fin 2) L)
    (hH_int : ∀ d, HasValGe v (H.coeff d) 0)
    (hH0 : HasValGt v (MvPolynomial.eval 0 H) 0)
    (hHX : H.coeff (Finsupp.single (0 : Fin 2) 1) ≠ 0 ∧
           addVal v (H.coeff (Finsupp.single (0 : Fin 2) 1)) = 0)
    (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
    (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ a * H ^ b * U))) :
    let G : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ a * H ^ b * U
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  let G : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ a * H ^ b * U
  let ψ_sw : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 1, MvPolynomial.X 0]
  let H' : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_sw H
  let U' : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_sw U
  let G' : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) ^ a * H' ^ b * U'
  have hsw_ev : ∀ (P : MvPolynomial (Fin 2) L) (u w : L),
      MvPolynomial.eval ![u, w] (MvPolynomial.bind₁ ψ_sw P) = MvPolynomial.eval ![w, u] P := fun P u w => by
    change MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (MvPolynomial.bind₁ ψ_sw P) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (ψ_sw s)) = ![w, u] := by
      funext s; fin_cases s <;> simp [ψ_sw]
    rw [hfn]; rfl
  have hdiv : MvPolynomial.bind₁ ψ_sw G * 1 = G' ^ 1 := by
    rw [mul_one, pow_one]; dsimp only [G, G', H', U']
    rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.bind₁_X_right]; rfl
  let W' : Fin mw → Wn p n (Localization.Away G') := fun i =>
    wnMap p n (mvPolyLocPullback ψ_sw G G' 1 1 hdiv) (W i)
  have hH'_0 : MvPolynomial.eval 0 H' = MvPolynomial.eval 0 H := by
    have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext s; fin_cases s <;> rfl
    rw [h0, hsw_ev]
  have hU'_0 : MvPolynomial.eval 0 U' = MvPolynomial.eval 0 U := by
    have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext s; fin_cases s <;> rfl
    rw [h0, hsw_ev]
  have hH'_Y : H'.coeff (Finsupp.single (1 : Fin 2) 1) = H.coeff (Finsupp.single (0 : Fin 2) 1) := by
    dsimp only [H']; rw [coeff_bind₁_swap]; simp
  have hmain := rat2_normal_crossings_axis_smooth_ball_Wn v p hHenselVal hHensel hNontriv hFinRes hn a b
    H' U' (fun d => by dsimp only [H']; rw [coeff_bind₁_swap]; exact hH_int _)
    (by rwa [hH'_0]) (by rwa [hH'_Y])
    (fun d => by dsimp only [U']; rw [coeff_bind₁_swap]; exact hU_int _)
    (by rwa [hU'_0]) W'
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
  have hG'_ev : ∀ u w : L, MvPolynomial.eval ![u, w] G' = MvPolynomial.eval ![w, u] G := fun u w => by
    have h := congrArg (MvPolynomial.eval ![u, w]) hdiv
    rw [mul_one, pow_one, hsw_ev] at h; exact h.symm
  have hW'_ev : ∀ (u w : L) (h1 : MvPolynomial.eval ![u, w] G' ≠ 0) (h2 : MvPolynomial.eval ![w, u] G ≠ 0) (i : Fin mw),
      mvPolyLocWnEval p (W' i) h1 = mvPolyLocWnEval p (W i) h2 := fun u w h1 h2 i => by
    have hfn : (fun s : Fin 2 => MvPolynomial.eval ![u, w] (ψ_sw s)) = ![w, u] := by
      funext s; fin_cases s <;> simp [ψ_sw]
    ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
    dsimp only [W']; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_sw G G' 1 1 hdiv ![u, w] h1 (by rwa [hfn])]
    have hcg : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
        u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
      rintro u₁ _ hu₁ hu₂ rfl; rfl
    exact hcg _ _ _ _ hfn
  constructor
  · rintro ⟨u, w, hu, hw, hG', hsol⟩
    have hG : MvPolynomial.eval ![w, u] G ≠ 0 := by rwa [← hG'_ev u w]
    refine ⟨w, u, hw, hu, hG, fun i => ?_⟩
    rw [← hW'_ev u w hG' hG i]; exact hsol i
  · rintro ⟨x, y, hx, hy, hG, hsol⟩
    have hG' : MvPolynomial.eval ![y, x] G' ≠ 0 := by rwa [hG'_ev y x]
    refine ⟨y, x, hy, hx, hG', fun i => ?_⟩
    rw [hW'_ev y x hG' hG i]; exact hsol i

/-! ### 1.4 Theorem 1C: Transverse Normal Crossings of Two Smooth Curves `H₁^a * H₂^b * U` (`hFinRes` ONLY!) -/

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- Exact `(1, 1)`-blowup strict transform `P(X, X*T) / X` for any `P ∈ L[X, Y]` with `P(0, 0) = 0`. -/
def blowupOrd1Y (P : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) L :=
  weightedBlowupPoly P 1 1

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma blowupOrd1Y_spec (P : MvPolynomial (Fin 2) L) (hP0 : P.coeff 0 = 0) :
    MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)] P =
      MvPolynomial.X (0 : Fin 2) * blowupOrd1Y P := by
  have hord : ∀ d ∈ P.support, 1 * 1 ≤ d 0 + 1 * d 1 := fun d hd => by
    have hd0 : d ≠ 0 := fun h0 => (MvPolynomial.mem_support_iff.mp hd) (h0 ▸ hP0)
    by_contra hlt
    apply hd0; ext j; fin_cases j <;> simp <;> omega
  simpa [blowupOrd1Y] using bind_weightedBlowup P 1 1 hord

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma blowupOrd1Y_int (P : MvPolynomial (Fin 2) L) (hP_int : ∀ d, HasValGe v (P.coeff d) 0) :
    ∀ d, HasValGe v ((blowupOrd1Y P).coeff d) 0 :=
  weightedBlowupPoly_int v P 1 1 hP_int

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma blowupOrd1Y_eval_00 (P : MvPolynomial (Fin 2) L) (hP0 : P.coeff 0 = 0) :
    MvPolynomial.eval 0 (blowupOrd1Y P) = P.coeff (Finsupp.single (0 : Fin 2) 1) := by
  have hord : ∀ d ∈ P.support, 1 * 1 ≤ d 0 + 1 * d 1 := fun d hd => by
    have hd0 : d ≠ 0 := fun h0 => (MvPolynomial.mem_support_iff.mp hd) (h0 ▸ hP0)
    by_contra hlt; apply hd0; ext j; fin_cases j <;> simp <;> omega
  have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext s; fin_cases s <;> rfl
  rw [h0, blowupOrd1Y, weightedBlowupPoly_eval_zero P 1 1 hord 0]
  dsimp only [weightedLeadingPoly]
  change (Polynomial.evalRingHom 0) _ = _
  rw [map_sum]
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      (Polynomial.evalRingHom (0 : L)) (Polynomial.monomial (d 1) (P.coeff d)) =
      if d 1 = 0 then P.coeff d else 0 := fun d => by
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    by_cases h1 : d 1 = 0
    · rw [h1, pow_zero, mul_one, ite_eq_left rfl]
    · rw [zero_pow h1, mul_zero, ite_eq_right h1]
  simp_rw [hterm]
  by_cases hmem : Finsupp.single (0 : Fin 2) 1 ∈ P.support
  · have hmemf : Finsupp.single (0 : Fin 2) 1 ∈ P.support.filter (fun d => d 0 + 1 * d 1 = 1 * 1) :=
      Finset.mem_filter.mpr ⟨hmem, by simp⟩
    rw [Finset.sum_eq_single (Finsupp.single (0 : Fin 2) 1)]
    · simp
    · intro d hd hne
      split_ifs with hd1
      · exfalso; apply hne
        have heq := (Finset.mem_filter.mp hd).2
        ext s; fin_cases s <;> simp <;> omega
      · rfl
    · intro h; exact (h hmemf).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    apply Finset.sum_eq_zero; intro d hd
    split_ifs with hd1
    · exfalso; apply hmem
      have heq := (Finset.mem_filter.mp hd).2
      have hdeq : d = Finsupp.single (0 : Fin 2) 1 := by ext s; fin_cases s <;> simp <;> omega
      exact hdeq ▸ (Finset.mem_filter.mp hd).1
    · rfl

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma blowupOrd1Y_coeff_Y (P : MvPolynomial (Fin 2) L) (hP0 : P.coeff 0 = 0) :
    (blowupOrd1Y P).coeff (Finsupp.single (1 : Fin 2) 1) = P.coeff (Finsupp.single (1 : Fin 2) 1) := by
  have hord : ∀ d ∈ P.support, 1 * 1 ≤ d 0 + 1 * d 1 := fun d hd => by
    have hd0 : d ≠ 0 := fun h0 => (MvPolynomial.mem_support_iff.mp hd) (h0 ▸ hP0)
    by_contra hlt; apply hd0; ext j; fin_cases j <;> simp <;> omega
  have hsh := weightedBlowupPoly_shift_deriv_T P 1 1 hord 0
  have hid : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C (0 : L) + MvPolynomial.X (1 : Fin 2)]
      (weightedBlowupPoly P 1 1) = weightedBlowupPoly P 1 1 := by
    have hψ : (![MvPolynomial.X (0 : Fin 2), MvPolynomial.C (0 : L) + MvPolynomial.X (1 : Fin 2)] :
        Fin 2 → MvPolynomial (Fin 2) L) = MvPolynomial.X := by
      funext j; fin_cases j <;> simp
    rw [hψ, MvPolynomial.bind₁_X_left]; rfl
  rw [hid] at hsh
  change (weightedBlowupPoly P 1 1).coeff (Finsupp.single 1 1) = _
  rw [hsh]
  dsimp only [weightedLeadingPoly]
  rw [map_sum]
  change (Polynomial.evalRingHom 0) _ = _
  rw [map_sum]
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      (Polynomial.evalRingHom (0 : L)) (Polynomial.derivative (Polynomial.monomial (d 1) (P.coeff d))) =
      if d 1 = 1 then P.coeff d else 0 := fun d => by
    rw [Polynomial.derivative_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    cases h1 : d 1 with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]
  simp_rw [hterm]
  by_cases hmem : Finsupp.single (1 : Fin 2) 1 ∈ P.support
  · have hmemf : Finsupp.single (1 : Fin 2) 1 ∈ P.support.filter (fun d => d 0 + 1 * d 1 = 1 * 1) :=
      Finset.mem_filter.mpr ⟨hmem, by simp⟩
    rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) 1)]
    · simp
    · intro d hd hne
      split_ifs with hd1
      · exfalso; apply hne
        have heq := (Finset.mem_filter.mp hd).2
        ext s; fin_cases s <;> simp <;> omega
      · rfl
    · intro h; exact (h hmemf).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    apply Finset.sum_eq_zero; intro d hd
    split_ifs with hd1
    · exfalso; apply hmem
      have heq := (Finset.mem_filter.mp hd).2
      have hdeq : d = Finsupp.single (1 : Fin 2) 1 := by ext s; fin_cases s <;> simp <;> omega
      exact hdeq ▸ (Finset.mem_filter.mp hd).1
    · rfl

/-- **THEOREM 1C (Transverse Embedded Normal-Crossings Master Theorem for Two Smooth Curves `H₁^a * H₂^b * U` — ALL `a, b ≥ 0`, ALL `p ≥ 2`, ALL `n ≥ 1`, `IsHenselianVal v` + `hFinRes` ONLY, ZERO `hFinResidue`!):**
For ANY `a, b : ℕ`, ANY integral `H₁, H₂, U ∈ 𝒪_L[X, Y]` with `H₁(0, 0) = H₂(0, 0) = 0`,
invertible Jacobian at `(0, 0)` (`det [[∂_X H₁, ∂_Y H₁], [∂_X H₂, ∂_Y H₂]](0, 0) ∈ 𝒪_Lˣ`),
and unit factor `U(0, 0) ∈ 𝒪_Lˣ`:
on `{(x, y) ∈ 𝔪_L² | H₁(x, y)^a * H₂(x, y)^b * U(x, y) ≠ 0}`, the joint $W_n$-image of ANY
`W : Fin mw → Wn p n (Localization.Away (H₁^a * H₂^b * U))` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_normal_crossings_two_curves_ball_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) (a b : ℕ)
    (H₁ H₂ U : MvPolynomial (Fin 2) L)
    (hH₁_int : ∀ d, HasValGe v (H₁.coeff d) 0)
    (hH₂_int : ∀ d, HasValGe v (H₂.coeff d) 0)
    (hH₁_0 : H₁.coeff 0 = 0) (hH₂_0 : H₂.coeff 0 = 0)
    (hJac :
      let detJ : L :=
        H₁.coeff (Finsupp.single 0 1) * H₂.coeff (Finsupp.single 1 1) -
        H₁.coeff (Finsupp.single 1 1) * H₂.coeff (Finsupp.single 0 1)
      detJ ≠ 0 ∧ addVal v detJ = 0)
    (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
    (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0)
    (W : Fin mw → Wn p n (Localization.Away (H₁ ^ a * H₂ ^ b * U))) :
    let G : MvPolynomial (Fin 2) L := H₁ ^ a * H₂ ^ b * U
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  let G : MvPolynomial (Fin 2) L := H₁ ^ a * H₂ ^ b * U
  -- Step 1: Invertible `𝒪_L`-linear change of coordinates normalizing `J(0, 0) = I₂`!
  let j11 : L := H₁.coeff (Finsupp.single 0 1)
  let j12 : L := H₁.coeff (Finsupp.single 1 1)
  let j21 : L := H₂.coeff (Finsupp.single 0 1)
  let j22 : L := H₂.coeff (Finsupp.single 1 1)
  let detJ : L := j11 * j22 - j12 * j21
  have hdet_ne : detJ ≠ 0 := hJac.1
  have hdet_val : addVal v detJ = 0 := hJac.2
  have hdet_inv_ge : HasValGe v detJ⁻¹ 0 :=
    Or.inr (by rw [CoupledAS.addVal_inv v hdet_ne, hdet_val, neg_zero])
  let m11 : L := j22 * detJ⁻¹
  let m12 : L := -j12 * detJ⁻¹
  let m21 : L := -j21 * detJ⁻¹
  let m22 : L := j11 * detJ⁻¹
  have hm_int : HasValGe v m11 0 ∧ HasValGe v m12 0 ∧ HasValGe v m21 0 ∧ HasValGe v m22 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := CoupledAS.hasValGe_mul v (hH₂_int (Finsupp.single 1 1)) hdet_inv_ge; rwa [add_zero] at this
    · have := CoupledAS.hasValGe_mul v (CoupledAS.hasValGe_neg v (hH₁_int (Finsupp.single 1 1))) hdet_inv_ge; rwa [add_zero] at this
    · have := CoupledAS.hasValGe_mul v (CoupledAS.hasValGe_neg v (hH₂_int (Finsupp.single 0 1))) hdet_inv_ge; rwa [add_zero] at this
    · have := CoupledAS.hasValGe_mul v (hH₁_int (Finsupp.single 0 1)) hdet_inv_ge; rwa [add_zero] at this
  let ψ_lin : Fin 2 → MvPolynomial (Fin 2) L :=
    ![MvPolynomial.C m11 * MvPolynomial.X 0 + MvPolynomial.C m12 * MvPolynomial.X 1,
      MvPolynomial.C m21 * MvPolynomial.X 0 + MvPolynomial.C m22 * MvPolynomial.X 1]
  have hlin_int : ∀ P : MvPolynomial (Fin 2) L, (∀ d, HasValGe v (P.coeff d) 0) →
      ∀ d, HasValGe v ((MvPolynomial.bind₁ ψ_lin P).coeff d) 0 := fun P hP d => by
    have hψ_i : ∀ i : Fin 2, ∀ e, HasValGe v ((ψ_lin i).coeff e) 0 := fun i e => by
      fin_cases i
      · change HasValGe v ((MvPolynomial.C m11 * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C m12 * MvPolynomial.X (1 : Fin 2)).coeff e) 0
        rw [AddMonoidAlgebra.coeff_add]
        apply CoupledAS.hasValGe_add v
        · change HasValGe v ((MvPolynomial.C m11 * MvPolynomial.X (0 : Fin 2)).coeff e) 0
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          split_ifs
          · rw [mul_one]; exact hm_int.1
          · rw [mul_zero]; exact Or.inl rfl
        · change HasValGe v ((MvPolynomial.C m12 * MvPolynomial.X (1 : Fin 2)).coeff e) 0
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          split_ifs
          · rw [mul_one]; exact hm_int.2.1
          · rw [mul_zero]; exact Or.inl rfl
      · change HasValGe v ((MvPolynomial.C m21 * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C m22 * MvPolynomial.X (1 : Fin 2)).coeff e) 0
        rw [AddMonoidAlgebra.coeff_add]
        apply CoupledAS.hasValGe_add v
        · change HasValGe v ((MvPolynomial.C m21 * MvPolynomial.X (0 : Fin 2)).coeff e) 0
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          split_ifs
          · rw [mul_one]; exact hm_int.2.2.1
          · rw [mul_zero]; exact Or.inl rfl
        · change HasValGe v ((MvPolynomial.C m22 * MvPolynomial.X (1 : Fin 2)).coeff e) 0
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          split_ifs
          · rw [mul_one]; exact hm_int.2.2.2
          · rw [mul_zero]; exact Or.inl rfl
    conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    apply hasValGe_sum; intro e _
    rw [MvPolynomial.bind₁_monomial]
    have hprod : (e.prod fun i k => ψ_lin i ^ k) = ψ_lin 0 ^ e 0 * ψ_lin 1 ^ e 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    change HasValGe v ((MvPolynomial.C (P.coeff e) * (e.prod fun i k => ψ_lin i ^ k)).coeff d) 0
    rw [hprod]
    exact mvPoly2_mul_int v _ _ (fun q => by
      rw [MvPolynomial.coeff_C]; split_ifs; exact hP e; exact Or.inl rfl)
      (mvPoly2_mul_int v _ _ (mvPoly2_pow_int v _ (hψ_i 0) (e 0)) (mvPoly2_pow_int v _ (hψ_i 1) (e 1))) d
  have hlin_c0 : ∀ P : MvPolynomial (Fin 2) L, (MvPolynomial.bind₁ ψ_lin P).coeff 0 = P.coeff 0 := fun P => by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, ← MvPolynomial.constantCoeff_eq,
      ← MvPolynomial.eval_zero]
    change MvPolynomial.eval₂Hom (RingHom.id L) 0 (MvPolynomial.bind₁ ψ_lin P) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) (0 : Fin 2 → L) (ψ_lin s)) = 0 := by
      funext s; fin_cases s <;> simp [ψ_lin]
    rw [hfn]; rfl
  have hlin_deg1 : ∀ (P : MvPolynomial (Fin 2) L),
      (MvPolynomial.bind₁ ψ_lin P).coeff (Finsupp.single 0 1) =
        P.coeff (Finsupp.single 0 1) * m11 + P.coeff (Finsupp.single 1 1) * m21 ∧
      (MvPolynomial.bind₁ ψ_lin P).coeff (Finsupp.single 1 1) =
        P.coeff (Finsupp.single 0 1) * m12 + P.coeff (Finsupp.single 1 1) * m22 := by
    have hdeg_hom : ∀ (Q : MvPolynomial (Fin 2) L), (∀ d ∈ Q.support, 2 ≤ d 0 + d 1) →
        Q.coeff (Finsupp.single 0 1) = 0 ∧ Q.coeff (Finsupp.single 1 1) = 0 := fun Q hQ => by
      constructor <;>
      · by_contra hne
        have h := hQ _ (MvPolynomial.mem_support_iff.mpr hne); simp at h
    have hhom_mul : ∀ (A B : MvPolynomial (Fin 2) L) (m₁ m₂ : ℕ),
        (∀ d ∈ A.support, m₁ ≤ d 0 + d 1) → (∀ d ∈ B.support, m₂ ≤ d 0 + d 1) →
        ∀ d ∈ (A * B).support, m₁ + m₂ ≤ d 0 + d 1 := fun A B m₁ m₂ hA hB d hd => by
      have hne : (A * B).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_mul] at hne
      obtain ⟨⟨d₁, d₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hd1 := hA d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm))
      have hd2 := hB d₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm))
      have hadd := HasAntidiagonal.mem_antidiagonal.mp hmem
      have h0 : d₁ 0 + d₂ 0 = d 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hadd
      have h1 : d₁ 1 + d₂ 1 = d 1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hadd
      omega
    have hψ_ord1 : ∀ i : Fin 2, ∀ d ∈ (ψ_lin i).support, 1 ≤ d 0 + d 1 := fun i d hd => by
      have hne : (ψ_lin i).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      by_contra hlt
      have hd0 : d = 0 := by ext s; fin_cases s <;> simp <;> omega
      subst hd0; fin_cases i <;> simp [ψ_lin] at hne
    have hψ_pow_ord : ∀ (i : Fin 2) (k : ℕ), ∀ d ∈ (ψ_lin i ^ k).support, k ≤ d 0 + d 1 := fun i k => by
      induction k with
      | zero => intro d _; omega
      | succ k ih => rw [pow_succ]; exact hhom_mul _ _ k 1 ih (hψ_ord1 i)
    intro P
    have hcoeff_single_sum : ∀ (j : Fin 2),
        (MvPolynomial.bind₁ ψ_lin P).coeff (Finsupp.single j 1) =
          P.coeff (Finsupp.single 0 1) * (ψ_lin 0).coeff (Finsupp.single j 1) +
          P.coeff (Finsupp.single 1 1) * (ψ_lin 1).coeff (Finsupp.single j 1) := fun j => by
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ e : Fin 2 →₀ ℕ,
          (MvPolynomial.bind₁ ψ_lin (MvPolynomial.monomial e (P.coeff e))).coeff (Finsupp.single j 1) =
          if e = Finsupp.single 0 1 then P.coeff e * (ψ_lin 0).coeff (Finsupp.single j 1)
          else if e = Finsupp.single 1 1 then P.coeff e * (ψ_lin 1).coeff (Finsupp.single j 1)
          else 0 := fun e => by
        rw [MvPolynomial.bind₁_monomial]
        have hprod : (e.prod fun i k => ψ_lin i ^ k) = ψ_lin 0 ^ e 0 * ψ_lin 1 ^ e 1 := by
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
        change (MvPolynomial.C (P.coeff e) * (e.prod fun i k => ψ_lin i ^ k)).coeff (Finsupp.single j 1) = _
        rw [hprod, MvPolynomial.coeff_C_mul]
        by_cases he0 : e = Finsupp.single 0 1
        · subst he0; simp
        · rw [ite_eq_right he0]
          by_cases he1 : e = Finsupp.single 1 1
          · subst he1; simp
          · rw [ite_eq_right he1]
            by_cases hsum0 : e 0 + e 1 = 0
            · have hez : e = 0 := by ext s; fin_cases s <;> simp <;> omega
              subst hez
              simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one, MvPolynomial.coeff_one]
              rw [ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), mul_zero]
            · have hge2 : 2 ≤ e 0 + e 1 := by
                by_contra hlt
                have h1 : e 0 + e 1 = 1 := by omega
                by_cases h0 : e 0 = 1
                · exact he0 (by ext s; fin_cases s <;> simp <;> omega)
                · exact he1 (by ext s; fin_cases s <;> simp <;> omega)
              have hord := hhom_mul _ _ (e 0) (e 1) (hψ_pow_ord 0 (e 0)) (hψ_pow_ord 1 (e 1))
              have h0c : (ψ_lin 0 ^ e 0 * ψ_lin 1 ^ e 1).coeff (Finsupp.single j 1) = 0 := by
                have := hdeg_hom _ (fun d hd => le_trans hge2 (hord d hd))
                fin_cases j; exact this.1; exact this.2
              rw [h0c, mul_zero]
      simp_rw [hterm]
      have hdisj : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have h1 : ∑ e ∈ P.support, (if e = Finsupp.single 0 1 then P.coeff e * (ψ_lin 0).coeff (Finsupp.single j 1)
          else if e = Finsupp.single 1 1 then P.coeff e * (ψ_lin 1).coeff (Finsupp.single j 1) else 0) =
        (∑ e ∈ P.support, if e = Finsupp.single 0 1 then P.coeff e * (ψ_lin 0).coeff (Finsupp.single j 1) else 0) +
        (∑ e ∈ P.support, if e = Finsupp.single 1 1 then P.coeff e * (ψ_lin 1).coeff (Finsupp.single j 1) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _
        by_cases h0 : e = Finsupp.single 0 1
        · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right (h0 ▸ hdisj), add_zero]
        · rw [ite_eq_right h0, ite_eq_right h0, zero_add]
      rw [h1, Finset.sum_ite_eq', Finset.sum_ite_eq']
      congr 1
      · split_ifs with hmem
        · rfl
        · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
      · split_ifs with hmem
        · rfl
        · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
    have hψc : (ψ_lin 0).coeff (Finsupp.single 0 1) = m11 ∧ (ψ_lin 1).coeff (Finsupp.single 0 1) = m21 ∧
        (ψ_lin 0).coeff (Finsupp.single 1 1) = m12 ∧ (ψ_lin 1).coeff (Finsupp.single 1 1) = m22 := by
      have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have hne10 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := hne01.symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [ψ_lin, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne01]
      · simp [ψ_lin, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne01]
      · simp [ψ_lin, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne10]
      · simp [ψ_lin, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne10]
    exact ⟨by rw [hcoeff_single_sum 0, hψc.1, hψc.2.1], by rw [hcoeff_single_sum 1, hψc.2.2.1, hψc.2.2.2]⟩
  let K₁ : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_lin H₁
  let K₂ : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_lin H₂
  let V : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_lin U
  let G' : MvPolynomial (Fin 2) L := K₁ ^ a * K₂ ^ b * V
  have hK₁_int := hlin_int H₁ hH₁_int
  have hK₂_int := hlin_int H₂ hH₂_int
  have hV_int := hlin_int U hU_int
  have hK₁_0 : K₁.coeff 0 = 0 := (hlin_c0 H₁).trans hH₁_0
  have hK₂_0 : K₂.coeff 0 = 0 := (hlin_c0 H₂).trans hH₂_0
  have hK₁_lin : K₁.coeff (Finsupp.single 0 1) = 1 ∧ K₁.coeff (Finsupp.single 1 1) = 0 := by
    have ⟨h0, h1⟩ := hlin_deg1 H₁
    constructor
    · rw [h0]; change j11 * (j22 * detJ⁻¹) + j12 * (-j21 * detJ⁻¹) = 1
      have hrew : j11 * (j22 * detJ⁻¹) + j12 * (-j21 * detJ⁻¹) = detJ * detJ⁻¹ := by dsimp only [detJ]; ring
      rw [hrew, mul_inv_cancel₀ hdet_ne]
    · rw [h1]; change j11 * (-j12 * detJ⁻¹) + j12 * (j11 * detJ⁻¹) = 0; ring
  have hK₂_lin : K₂.coeff (Finsupp.single 0 1) = 0 ∧ K₂.coeff (Finsupp.single 1 1) = 1 := by
    have ⟨h0, h1⟩ := hlin_deg1 H₂
    constructor
    · rw [h0]; change j21 * (j22 * detJ⁻¹) + j22 * (-j21 * detJ⁻¹) = 0; ring
    · rw [h1]; change j21 * (-j12 * detJ⁻¹) + j22 * (j11 * detJ⁻¹) = 1
      have hrew : j21 * (-j12 * detJ⁻¹) + j22 * (j11 * detJ⁻¹) = detJ * detJ⁻¹ := by dsimp only [detJ]; ring
      rw [hrew, mul_inv_cancel₀ hdet_ne]
  have hV0 : MvPolynomial.eval 0 V ≠ 0 ∧ addVal v (MvPolynomial.eval 0 V) = 0 := by
    have hV_eq : MvPolynomial.eval 0 V = MvPolynomial.eval 0 U := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq]
      exact hlin_c0 U
    rwa [hV_eq]
  have hdiv_lin : MvPolynomial.bind₁ ψ_lin G * 1 = G' ^ 1 := by
    rw [mul_one, pow_one]; dsimp only [G, G', K₁, K₂, V]; rw [map_mul, map_mul, map_pow, map_pow]
  let W' : Fin mw → Wn p n (Localization.Away G') := fun i =>
    wnMap p n (mvPolyLocPullback ψ_lin G G' 1 1 hdiv_lin) (W i)
  -- Step 2: Solve `G' = K₁^a * K₂^b * V` on `𝔪_L²` (ZERO `hFinResidue`!)
  -- (A) `x ≠ 0, y ≠ 0, v(x) = v(y)`: `K₁` dominated by `X`, `K₂` dominated by `Y`, `V` dominated by `V(0,0)`!
  let D_eq : Set (Fin 2 → L) :=
    {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ HasValGt v (q 0) 0 ∧ HasValGt v (q 1) 0 ∧ addVal v (q 0) = addVal v (q 1)}
  have hDeq_nz : ∀ q ∈ D_eq, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1]
  have hDeq_gt : ∀ q ∈ D_eq, ∀ j : Fin 2, q j ≠ 0 ∧ HasValGt v (q j) 0 := fun q hq j => by
    fin_cases j <;> [exact ⟨hq.1, hq.2.2.1⟩; exact ⟨hq.2.1, hq.2.2.2.1⟩]
  have hDeq_valInv : ∀ q₀ ∈ D_eq, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_eq := fun q₀ hq₀ q hb => by
    have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact addVal_add_eq_of_hasValGt v (hDeq_nz q₀ hq₀ j) (hb j)
    refine ⟨(hi 0).1, (hi 1).1, Or.inr (by rw [(hi 0).2]; exact hq₀.2.2.1.resolve_left hq₀.1),
      Or.inr (by rw [(hi 1).2]; exact hq₀.2.2.2.1.resolve_left hq₀.2.1), ?_⟩
    rw [(hi 0).2, (hi 1).2, hq₀.2.2.2.2]
  have hdom_K1_eq : IsTermwiseMonomialDom v (mvPolyToLaurent K₁) D_eq := by
    rw [mvPolyToLaurent_eq_sum]
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈ K₁.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hK₁_lin.1]; exact one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      hK₁_lin.1, Nat.cast_one, Nat.cast_zero]
    refine isTermwiseMonomialDom_single_add_sum v _ 1 one_ne_zero ![(1 : ℤ), 0]
      (fun d => K₁.coeff d) (fun d => ![(d 0 : ℤ), (d 1 : ℤ)]) D_eq fun q hq d hd => ?_
    have hne : d ≠ Finsupp.single 0 1 := (Finset.mem_erase.mp hd).1
    have hd_supp : d ∈ K₁.support := (Finset.mem_erase.mp hd).2
    have hge2 : 2 ≤ d 0 + d 1 := by
      by_contra hlt
      have hd_ne0 : K₁.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd_supp
      by_cases h0 : d 0 = 0
      · by_cases h1 : d 1 = 0
        · have heq : d = 0 := by ext s; fin_cases s <;> simp [h0, h1]
          exact hd_ne0 (heq ▸ hK₁_0)
        · have heq : d = Finsupp.single 1 1 := by ext s; fin_cases s <;> simp [h0]; omega
          exact hd_ne0 (heq ▸ hK₁_lin.2)
      · exact hne (by ext s; fin_cases s <;> simp <;> omega)
    rcases hK₁_int d with h0 | hval
    · exact Or.inl h0
    · right
      have hvx : 0 < addVal v (q 0) := hq.2.2.1.resolve_left hq.1
      have hdot1 : mvLaurentDotR ![(1 : ℤ), 0] (fun j => addVal v (q j)) = addVal v (q 0) := by
        unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
      have hdot2 : mvLaurentDotR ![(d 0 : ℤ), (d 1 : ℤ)] (fun j => addVal v (q j)) =
          ((d 0 : ℝ) + (d 1 : ℝ)) * addVal v (q 0) := by
        unfold mvLaurentDotR; rw [Fin.sum_univ_two]; dsimp only; rw [← hq.2.2.2.2]; simp; ring
      rw [addVal_one, zero_add, hdot1, hdot2]
      have hge2R : (2 : ℝ) ≤ (d 0 : ℝ) + (d 1 : ℝ) := by exact_mod_cast hge2
      nlinarith
  have hdom_K2_eq : IsTermwiseMonomialDom v (mvPolyToLaurent K₂) D_eq := by
    rw [mvPolyToLaurent_eq_sum]
    have hmem : Finsupp.single (1 : Fin 2) 1 ∈ K₂.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hK₂_lin.2]; exact one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      hK₂_lin.2, Nat.cast_one, Nat.cast_zero]
    refine isTermwiseMonomialDom_single_add_sum v _ 1 one_ne_zero ![0, (1 : ℤ)]
      (fun d => K₂.coeff d) (fun d => ![(d 0 : ℤ), (d 1 : ℤ)]) D_eq fun q hq d hd => ?_
    have hne : d ≠ Finsupp.single 1 1 := (Finset.mem_erase.mp hd).1
    have hd_supp : d ∈ K₂.support := (Finset.mem_erase.mp hd).2
    have hge2 : 2 ≤ d 0 + d 1 := by
      by_contra hlt
      have hd_ne0 : K₂.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd_supp
      by_cases h0 : d 0 = 0
      · by_cases h1 : d 1 = 0
        · have heq : d = 0 := by ext s; fin_cases s <;> simp [h0, h1]
          exact hd_ne0 (heq ▸ hK₂_0)
        · exact hne (by ext s; fin_cases s <;> simp [h0]; omega)
      · have heq : d = Finsupp.single 0 1 := by ext s; fin_cases s <;> simp <;> omega
        exact hd_ne0 (heq ▸ hK₂_lin.1)
    rcases hK₂_int d with h0 | hval
    · exact Or.inl h0
    · right
      have hvx : 0 < addVal v (q 0) := hq.2.2.1.resolve_left hq.1
      have hdot1 : mvLaurentDotR ![0, (1 : ℤ)] (fun j => addVal v (q j)) = addVal v (q 0) := by
        unfold mvLaurentDotR; rw [Fin.sum_univ_two]; dsimp only; rw [← hq.2.2.2.2]; simp
      have hdot2 : mvLaurentDotR ![(d 0 : ℤ), (d 1 : ℤ)] (fun j => addVal v (q j)) =
          ((d 0 : ℝ) + (d 1 : ℝ)) * addVal v (q 0) := by
        unfold mvLaurentDotR; rw [Fin.sum_univ_two]; dsimp only; rw [← hq.2.2.2.2]; simp; ring
      rw [addVal_one, zero_add, hdot1, hdot2]
      have hge2R : (2 : ℝ) ≤ (d 0 : ℝ) + (d 1 : ℝ) := by exact_mod_cast hge2
      nlinarith
  let ψ2 : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
  have haeval2_G' : MvPolynomial.aeval ψ2 G' = mvPolyToLaurent G' := by
    have hhom : (MvPolynomial.aeval ψ2).toRingHom = mvPolyToLaurent (L := L) (k := 2) := by
      apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c; simp [mvPolyToLaurent]
      · intro j; fin_cases j
        · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
            mvPolyToLaurent, ψ2, Fin.zero_eta, Matrix.cons_val_zero]
          congr 1; funext s; fin_cases s <;> rfl
        · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
            mvPolyToLaurent, ψ2, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          congr 1; funext s; fin_cases s <;> rfl
    exact RingHom.congr_fun hhom G'
  have hdom_eq : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2 G') D_eq := by
    rw [haeval2_G']; dsimp only [G']; rw [map_mul, map_mul, map_pow, map_pow]
    exact isTermwiseMonomialDom_mul v
      (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_pow_w11 v hdom_K1_eq a)
        (isTermwiseMonomialDom_pow_w11 v hdom_K2_eq b))
      (isTermwiseMonomialDom_unit_const_ball v V hV_int hV0 D_eq hDeq_gt)
  have hRegA := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G' ψ2
    (MvPolynomial.aeval ψ2 G') 1 1 (by rw [mul_one, pow_one]) D_eq hDeq_nz hDeq_valInv hdom_eq W'
  -- (B) `x ≠ 0, v(y) > v(x) > 0` (`y = x * t`, `x, t ∈ 𝔪_L`): Theorem 1B!
  let ψ_blY : Fin 2 → MvPolynomial (Fin 2) L :=
    ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
  let U_blY : MvPolynomial (Fin 2) L := blowupOrd1Y K₁ ^ a * MvPolynomial.bind₁ ψ_blY V
  let G_blY : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) ^ (a + b) * blowupOrd1Y K₂ ^ b * U_blY
  have hdiv_blY : MvPolynomial.bind₁ ψ_blY G' * 1 = G_blY ^ 1 := by
    rw [mul_one, pow_one]
    dsimp only [G', G_blY, U_blY]
    rw [map_mul, map_mul, map_pow, map_pow, blowupOrd1Y_spec K₁ hK₁_0, blowupOrd1Y_spec K₂ hK₂_0,
      mul_pow, mul_pow, pow_add]
    ring
  let W_blY : Fin mw → Wn p n (Localization.Away G_blY) := fun i =>
    wnMap p n (mvPolyLocPullback ψ_blY G' G_blY 1 1 hdiv_blY) (W' i)
  have hV_blY_int : ∀ d, HasValGe v ((MvPolynomial.bind₁ ψ_blY V).coeff d) 0 := by
    have hV_eq := bind_weightedBlowup V 1 0 (fun _ _ => Nat.zero_le _)
    rw [zero_mul, pow_zero, one_mul, pow_one] at hV_eq
    simpa [ψ_blY, hV_eq] using weightedBlowupPoly_int v V 1 0 hV_int
  have hU_blY_int : ∀ d, HasValGe v (U_blY.coeff d) 0 :=
    mvPoly2_mul_int v _ _ (mvPoly2_pow_int v _ (blowupOrd1Y_int v K₁ hK₁_int) a) hV_blY_int
  have hU_blY_0 : MvPolynomial.eval 0 U_blY ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U_blY) = 0 := by
    dsimp only [U_blY]
    have hK10 : MvPolynomial.eval 0 (blowupOrd1Y K₁) = 1 :=
      (blowupOrd1Y_eval_00 K₁ hK₁_0).trans hK₁_lin.1
    have hV0_bl : MvPolynomial.eval 0 (MvPolynomial.bind₁ ψ_blY V) = MvPolynomial.eval 0 V := by
      change MvPolynomial.eval₂Hom (RingHom.id L) 0 (MvPolynomial.bind₁ ψ_blY V) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) (0 : Fin 2 → L) (ψ_blY s)) = 0 := by
        funext s; fin_cases s <;> simp [ψ_blY]
      rw [hfn]; rfl
    rw [map_mul, map_pow, hK10, one_pow, one_mul, hV0_bl]; exact hV0
  have hK2_blY_0 : HasValGt v (MvPolynomial.eval 0 (blowupOrd1Y K₂)) 0 := by
    rw [blowupOrd1Y_eval_00 K₂ hK₂_0, hK₂_lin.1]; exact hasValGt_zero v 0
  have hK2_blY_Y : (blowupOrd1Y K₂).coeff (Finsupp.single 1 1) ≠ 0 ∧
      addVal v ((blowupOrd1Y K₂).coeff (Finsupp.single 1 1)) = 0 := by
    rw [blowupOrd1Y_coeff_Y K₂ hK₂_0, hK₂_lin.2]; exact ⟨one_ne_zero, addVal_one v⟩
  have hRegB_raw := rat2_normal_crossings_axis_smooth_ball_Wn v p hHenselVal hHensel hNontriv hFinRes hn
    (a + b) b (blowupOrd1Y K₂) U_blY (blowupOrd1Y_int v K₂ hK₂_int) hK2_blY_0 hK2_blY_Y
    hU_blY_int hU_blY_0 W_blY
  -- (C) `y ≠ 0, v(x) > v(y) > 0` (`x = y * s`, `y, s ∈ 𝔪_L`): symmetric via `coeff_bind₁_swap` + Theorem 1B!
  let ψ_sw : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 1, MvPolynomial.X 0]
  let K₁s : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_sw K₁
  let K₂s : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_sw K₂
  let Vs : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_sw V
  have hK1s_0 : K₁s.coeff 0 = 0 := by dsimp only [K₁s]; rw [coeff_bind₁_swap]; simpa using hK₁_0
  have hK2s_0 : K₂s.coeff 0 = 0 := by dsimp only [K₂s]; rw [coeff_bind₁_swap]; simpa using hK₂_0
  have hK1s_int : ∀ d, HasValGe v (K₁s.coeff d) 0 := fun d => by dsimp only [K₁s]; rw [coeff_bind₁_swap]; exact hK₁_int _
  have hK2s_int : ∀ d, HasValGe v (K₂s.coeff d) 0 := fun d => by dsimp only [K₂s]; rw [coeff_bind₁_swap]; exact hK₂_int _
  have hVs_int : ∀ d, HasValGe v (Vs.coeff d) 0 := fun d => by dsimp only [Vs]; rw [coeff_bind₁_swap]; exact hV_int _
  let ψ_blX : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0]
  have hbind_blX : ∀ P : MvPolynomial (Fin 2) L,
      MvPolynomial.bind₁ ψ_blX P = MvPolynomial.bind₁ ψ_blY (MvPolynomial.bind₁ ψ_sw P) := fun P => by
    rw [MvPolynomial.bind₁_bind₁]
    have hfn : ψ_blX = fun j => MvPolynomial.bind₁ ψ_blY (ψ_sw j) := by
      funext j; fin_cases j <;> simp [ψ_blX, ψ_blY, ψ_sw]
    rw [hfn]
  let U_blX : MvPolynomial (Fin 2) L := blowupOrd1Y K₂s ^ b * MvPolynomial.bind₁ ψ_blY Vs
  let G_blX : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) ^ (a + b) * blowupOrd1Y K₁s ^ a * U_blX
  have hdiv_blX : MvPolynomial.bind₁ ψ_blX G' * 1 = G_blX ^ 1 := by
    rw [mul_one, pow_one]
    dsimp only [G', G_blX, U_blX]
    rw [map_mul, map_mul, map_pow, map_pow, hbind_blX K₁, hbind_blX K₂, hbind_blX V]
    change (MvPolynomial.bind₁ ψ_blY K₁s) ^ a * (MvPolynomial.bind₁ ψ_blY K₂s) ^ b *
        MvPolynomial.bind₁ ψ_blY Vs = _
    rw [blowupOrd1Y_spec K₁s hK1s_0, blowupOrd1Y_spec K₂s hK2s_0, mul_pow, mul_pow, pow_add]
    ring
  let W_blX : Fin mw → Wn p n (Localization.Away G_blX) := fun i =>
    wnMap p n (mvPolyLocPullback ψ_blX G' G_blX 1 1 hdiv_blX) (W' i)
  have hVs_blY_int : ∀ d, HasValGe v ((MvPolynomial.bind₁ ψ_blY Vs).coeff d) 0 := by
    have hV_eq := bind_weightedBlowup Vs 1 0 (fun _ _ => Nat.zero_le _)
    rw [zero_mul, pow_zero, one_mul, pow_one] at hV_eq
    simpa [ψ_blY, hV_eq] using weightedBlowupPoly_int v Vs 1 0 hVs_int
  have hU_blX_int : ∀ d, HasValGe v (U_blX.coeff d) 0 :=
    mvPoly2_mul_int v _ _ (mvPoly2_pow_int v _ (blowupOrd1Y_int v K₂s hK2s_int) b) hVs_blY_int
  have hU_blX_0 : MvPolynomial.eval 0 U_blX ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U_blX) = 0 := by
    dsimp only [U_blX]
    have hK2s0 : MvPolynomial.eval 0 (blowupOrd1Y K₂s) = 1 := by
      rw [blowupOrd1Y_eval_00 K₂s hK2s_0]; dsimp only [K₂s]; rw [coeff_bind₁_swap]; simpa using hK₂_lin.2
    have hVs0_bl : MvPolynomial.eval 0 (MvPolynomial.bind₁ ψ_blY Vs) = MvPolynomial.eval 0 V := by
      change MvPolynomial.eval₂Hom (RingHom.id L) 0 (MvPolynomial.bind₁ ψ_blY (MvPolynomial.bind₁ ψ_sw V)) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) (0 : Fin 2 → L) (ψ_blY s)) = 0 := by
        funext s; fin_cases s <;> simp [ψ_blY]
      rw [hfn]; change MvPolynomial.eval₂Hom (RingHom.id L) 0 (MvPolynomial.bind₁ ψ_sw V) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      have hfn2 : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) (0 : Fin 2 → L) (ψ_sw s)) = 0 := by
        funext s; fin_cases s <;> simp [ψ_sw]
      rw [hfn2]; rfl
    rw [map_mul, map_pow, hK2s0, one_pow, one_mul, hVs0_bl]; exact hV0
  have hK1s_bl_0 : HasValGt v (MvPolynomial.eval 0 (blowupOrd1Y K₁s)) 0 := by
    rw [blowupOrd1Y_eval_00 K₁s hK1s_0]; dsimp only [K₁s]; rw [coeff_bind₁_swap]
    have : K₁.coeff (Finsupp.single 1 1) = 0 := hK₁_lin.2
    simpa [this] using hasValGt_zero v 0
  have hK1s_bl_Y : (blowupOrd1Y K₁s).coeff (Finsupp.single 1 1) ≠ 0 ∧
      addVal v ((blowupOrd1Y K₁s).coeff (Finsupp.single 1 1)) = 0 := by
    rw [blowupOrd1Y_coeff_Y K₁s hK1s_0]; dsimp only [K₁s]; rw [coeff_bind₁_swap]
    simpa [hK₁_lin.1] using (⟨one_ne_zero, addVal_one v⟩ : (1 : L) ≠ 0 ∧ addVal v (1 : L) = 0)
  have hRegC_raw := rat2_normal_crossings_axis_smooth_ball_Wn v p hHenselVal hHensel hNontriv hFinRes hn
    (a + b) a (blowupOrd1Y K₁s) U_blX (blowupOrd1Y_int v K₁s hK1s_int) hK1s_bl_0 hK1s_bl_Y
    hU_blX_int hU_blX_0 W_blX
  -- (D) Origin `(0, 0)`: singleton/empty!
  let P_00 : (Fin mw → Wn p n L) → Prop := fun ξ =>
    ∃ (hG' : MvPolynomial.eval ![0, 0] G' ≠ 0),
      ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W' i) hG') (ξ i)
  have hP_00 : IsFiniteUnionAffineCosetsWn p P_00 := by
    by_cases h00 : MvPolynomial.eval ![0, 0] G' ≠ 0
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
        (isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W' i) h00))
      constructor
      · intro h; exact ⟨h00, h⟩
      · rintro ⟨_, h⟩; exact h
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      constructor
      · intro h; exact h.elim
      · rintro ⟨hG', _⟩; exact h00 hG'
  -- Assemble all 4 pieces on `G'`!
  have hG'_ball : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (u w : L) (_ : HasValGt v u 0) (_ : HasValGt v w 0) (hG' : MvPolynomial.eval ![u, w] G' ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W' i) hG') (ξ i) := by
    have hall := isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hRegA hRegB_raw)
      (isFiniteUnionAffineCosetsWn_or p hRegC_raw hP_00)
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
    have hpt2 : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) = ![q 0, q 1] := fun q => by
      funext i; fin_cases i
      · change mvLaurentEval q (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L)) = q 0
        rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
      · change mvLaurentEval q (AddMonoidAlgebra.single ![0, (1 : ℤ)] (1 : L)) = q 1
        rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
    have hblY_ev : ∀ u t : L, MvPolynomial.eval ![u, t] G_blY = MvPolynomial.eval ![u, u * t] G' := fun u t => by
      have h := congrArg (MvPolynomial.eval ![u, t]) hdiv_blY
      rw [mul_one, pow_one] at h
      change MvPolynomial.eval₂Hom (RingHom.id L) ![u, t] (MvPolynomial.bind₁ ψ_blY G') = _ at h
      rw [MvPolynomial.eval₂Hom_bind₁] at h
      have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![u, t] (ψ_blY s)) = ![u, u * t] := by
        funext s; fin_cases s <;> simp [ψ_blY]
      rw [hfn] at h; exact h.symm
    have hblX_ev : ∀ w s : L, MvPolynomial.eval ![w, s] G_blX = MvPolynomial.eval ![w * s, w] G' := fun w s => by
      have h := congrArg (MvPolynomial.eval ![w, s]) hdiv_blX
      rw [mul_one, pow_one] at h
      change MvPolynomial.eval₂Hom (RingHom.id L) ![w, s] (MvPolynomial.bind₁ ψ_blX G') = _ at h
      rw [MvPolynomial.eval₂Hom_bind₁] at h
      have hfn : (fun i : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![w, s] (ψ_blX i)) = ![w * s, w] := by
        funext i; fin_cases i <;> simp [ψ_blX]
      rw [hfn] at h; exact h.symm
    have hWblY_ev : ∀ (u t : L) (h1 : MvPolynomial.eval ![u, t] G_blY ≠ 0)
        (h2 : MvPolynomial.eval ![u, u * t] G' ≠ 0) (i : Fin mw),
        mvPolyLocWnEval p (W_blY i) h1 = mvPolyLocWnEval p (W' i) h2 := fun u t h1 h2 i => by
      have hfn : (fun s : Fin 2 => MvPolynomial.eval ![u, t] (ψ_blY s)) = ![u, u * t] := by
        funext s; fin_cases s <;> simp [ψ_blY]
      ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [W_blY]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_blY G' G_blY 1 1 hdiv_blY ![u, t] h1 (by rwa [hfn])]
      have hcg : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G' ≠ 0) (hu₂ : MvPolynomial.eval u₂ G' ≠ 0),
          u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W' i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W' i).coeff j) := by
        rintro u₁ _ hu₁ hu₂ rfl; rfl
      exact hcg _ _ _ _ hfn
    have hWblX_ev : ∀ (w s : L) (h1 : MvPolynomial.eval ![w, s] G_blX ≠ 0)
        (h2 : MvPolynomial.eval ![w * s, w] G' ≠ 0) (i : Fin mw),
        mvPolyLocWnEval p (W_blX i) h1 = mvPolyLocWnEval p (W' i) h2 := fun w s h1 h2 i => by
      have hfn : (fun i : Fin 2 => MvPolynomial.eval ![w, s] (ψ_blX i)) = ![w * s, w] := by
        funext i; fin_cases i <;> simp [ψ_blX]
      ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [W_blX]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_blX G' G_blX 1 1 hdiv_blX ![w, s] h1 (by rwa [hfn])]
      have hcg : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G' ≠ 0) (hu₂ : MvPolynomial.eval u₂ G' ≠ 0),
          u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W' i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W' i).coeff j) := by
        rintro u₁ _ hu₁ hu₂ rfl; rfl
      exact hcg _ _ _ _ hfn
    constructor
    · rintro ((⟨q, hqD, hG, hsol⟩ | ⟨u, t, hu, ht, hGbl, hsol⟩) | (⟨w, s, hw, hs, hGbl, hsol⟩ | ⟨h00, hsol⟩))
      · refine ⟨q 0, q 1, hqD.2.2.1, hqD.2.2.2.1, by rwa [← hpt2 q], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W' i) _ hG (hpt2 q).symm]; exact hsol i
      · have hut : HasValGt v (u * t) 0 := by
          have hm := hasValGt_mul_of_gt_ge v hu (hasValGt_imp_hasValGe v ht); rwa [add_zero] at hm
        have hG' : MvPolynomial.eval ![u, u * t] G' ≠ 0 := by rwa [← hblY_ev u t]
        refine ⟨u, u * t, hu, hut, hG', fun i => ?_⟩
        rw [← hWblY_ev u t hGbl hG' i]; exact hsol i
      · have hws : HasValGt v (w * s) 0 := by
          have hm := hasValGt_mul_of_gt_ge v hw (hasValGt_imp_hasValGe v hs); rwa [add_zero] at hm
        have hG' : MvPolynomial.eval ![w * s, w] G' ≠ 0 := by rwa [← hblX_ev w s]
        refine ⟨w * s, w, hws, hw, hG', fun i => ?_⟩
        rw [← hWblX_ev w s hGbl hG' i]; exact hsol i
      · exact ⟨0, 0, hasValGt_zero v 0, hasValGt_zero v 0, h00, hsol⟩
    · rintro ⟨u, w, hu, hw, hG', hsol⟩
      by_cases hu0 : u = 0
      · subst hu0
        by_cases hw0 : w = 0
        · subst hw0; exact Or.inr (Or.inr ⟨hG', hsol⟩)
        · right; left
          have hGbl : MvPolynomial.eval ![w, 0] G_blX ≠ 0 := by rw [hblX_ev, mul_zero]; exact hG'
          refine ⟨w, 0, hw, hasValGt_zero v 0, hGbl, fun i => ?_⟩
          have hG2 : MvPolynomial.eval ![w * 0, w] G' ≠ 0 := by rwa [mul_zero]
          rw [hWblX_ev w 0 hGbl hG2 i, mvPolyLocWnEval_congr p (W' i) hG2 hG' (by simp)]; exact hsol i
      · by_cases hw0 : w = 0
        · subst hw0
          left; right
          have hGbl : MvPolynomial.eval ![u, 0] G_blY ≠ 0 := by rw [hblY_ev, mul_zero]; exact hG'
          refine ⟨u, 0, hu, hasValGt_zero v 0, hGbl, fun i => ?_⟩
          have hG2 : MvPolynomial.eval ![u, u * 0] G' ≠ 0 := by rwa [mul_zero]
          rw [hWblY_ev u 0 hGbl hG2 i, mvPolyLocWnEval_congr p (W' i) hG2 hG' (by simp)]; exact hsol i
        · rcases lt_trichotomy (addVal v u) (addVal v w) with hlt | heq | hgt
          · left; right
            have ht : HasValGt v (w / u) 0 := Or.inr (by
              rw [div_eq_mul_inv, addVal_mul v hw0 (inv_ne_zero hu0), CoupledAS.addVal_inv v hu0]; linarith)
            have hpt : ![u, u * (w / u)] = ![u, w] := by rw [mul_div_cancel₀ w hu0]
            have hG2 : MvPolynomial.eval ![u, u * (w / u)] G' ≠ 0 := by rwa [hpt]
            have hGbl : MvPolynomial.eval ![u, w / u] G_blY ≠ 0 := by rw [hblY_ev]; exact hG2
            refine ⟨u, w / u, hu, ht, hGbl, fun i => ?_⟩
            rw [hWblY_ev u (w / u) hGbl hG2 i, mvPolyLocWnEval_congr p (W' i) hG2 hG' hpt]; exact hsol i
          · left; left
            refine ⟨![u, w], ⟨hu0, hw0, hu, hw, heq⟩, by rwa [hpt2 ![u, w]], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W' i) _ hG' (hpt2 ![u, w])]; exact hsol i
          · right; left
            have hs : HasValGt v (u / w) 0 := Or.inr (by
              rw [div_eq_mul_inv, addVal_mul v hu0 (inv_ne_zero hw0), CoupledAS.addVal_inv v hw0]; linarith)
            have hpt : ![w * (u / w), w] = ![u, w] := by rw [mul_div_cancel₀ u hw0]
            have hG2 : MvPolynomial.eval ![w * (u / w), w] G' ≠ 0 := by rwa [hpt]
            have hGbl : MvPolynomial.eval ![w, u / w] G_blX ≠ 0 := by rw [hblX_ev]; exact hG2
            refine ⟨w, u / w, hw, hs, hGbl, fun i => ?_⟩
            rw [hWblX_ev w (u / w) hGbl hG2 i, mvPolyLocWnEval_congr p (W' i) hG2 hG' hpt]; exact hsol i
  -- Step 3: Transport from `(G', W')` back to `(G, W)` via the `𝒪_L`-linear bijection `ψ_lin : 𝔪_L² ≃ 𝔪_L²`!
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hG'_ball
  have hlin_ev : ∀ u w : L,
      MvPolynomial.eval ![u, w] G' = MvPolynomial.eval ![m11 * u + m12 * w, m21 * u + m22 * w] G := fun u w => by
    have h := congrArg (MvPolynomial.eval ![u, w]) hdiv_lin
    rw [mul_one, pow_one] at h
    change MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (MvPolynomial.bind₁ ψ_lin G) = _ at h
    rw [MvPolynomial.eval₂Hom_bind₁] at h
    have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (ψ_lin s)) =
        ![m11 * u + m12 * w, m21 * u + m22 * w] := by
      funext s; fin_cases s <;> simp [ψ_lin]
    rw [hfn] at h; exact h.symm
  have hW'_ev : ∀ (u w : L) (h1 : MvPolynomial.eval ![u, w] G' ≠ 0)
      (h2 : MvPolynomial.eval ![m11 * u + m12 * w, m21 * u + m22 * w] G ≠ 0) (i : Fin mw),
      mvPolyLocWnEval p (W' i) h1 = mvPolyLocWnEval p (W i) h2 := fun u w h1 h2 i => by
    have hfn : (fun s : Fin 2 => MvPolynomial.eval ![u, w] (ψ_lin s)) =
        ![m11 * u + m12 * w, m21 * u + m22 * w] := by
      funext s; fin_cases s <;> simp [ψ_lin]
    ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
    dsimp only [W']; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_lin G G' 1 1 hdiv_lin ![u, w] h1 (by rwa [hfn])]
    have hcg : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
        u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
      rintro u₁ _ hu₁ hu₂ rfl; rfl
    exact hcg _ _ _ _ hfn
  constructor
  · rintro ⟨u, w, hu, hw, hG', hsol⟩
    have hx : HasValGt v (m11 * u + m12 * w) 0 := hasValGt_add v
      (by have := hasValGt_mul_of_ge_gt v hm_int.1 hu; rwa [zero_add] at this)
      (by have := hasValGt_mul_of_ge_gt v hm_int.2.1 hw; rwa [zero_add] at this)
    have hy : HasValGt v (m21 * u + m22 * w) 0 := hasValGt_add v
      (by have := hasValGt_mul_of_ge_gt v hm_int.2.2.1 hu; rwa [zero_add] at this)
      (by have := hasValGt_mul_of_ge_gt v hm_int.2.2.2 hw; rwa [zero_add] at this)
    have hG : MvPolynomial.eval ![m11 * u + m12 * w, m21 * u + m22 * w] G ≠ 0 := by rwa [← hlin_ev u w]
    refine ⟨m11 * u + m12 * w, m21 * u + m22 * w, hx, hy, hG, fun i => ?_⟩
    rw [← hW'_ev u w hG' hG i]; exact hsol i
  · rintro ⟨x, y, hx, hy, hG, hsol⟩
    let u : L := j11 * x + j12 * y
    let w : L := j21 * x + j22 * y
    have hu : HasValGt v u 0 := hasValGt_add v
      (by have := hasValGt_mul_of_ge_gt v (hH₁_int (Finsupp.single 0 1)) hx; rwa [zero_add] at this)
      (by have := hasValGt_mul_of_ge_gt v (hH₁_int (Finsupp.single 1 1)) hy; rwa [zero_add] at this)
    have hw : HasValGt v w 0 := hasValGt_add v
      (by have := hasValGt_mul_of_ge_gt v (hH₂_int (Finsupp.single 0 1)) hx; rwa [zero_add] at this)
      (by have := hasValGt_mul_of_ge_gt v (hH₂_int (Finsupp.single 1 1)) hy; rwa [zero_add] at this)
    have hinv1 : m11 * u + m12 * w = x := by
      have hrew : m11 * u + m12 * w = (detJ * detJ⁻¹) * x := by
        dsimp only [m11, m12, u, w, detJ]; ring
      rw [hrew, mul_inv_cancel₀ hdet_ne, one_mul]
    have hinv2 : m21 * u + m22 * w = y := by
      have hrew : m21 * u + m22 * w = (detJ * detJ⁻¹) * y := by
        dsimp only [m21, m22, u, w, detJ]; ring
      rw [hrew, mul_inv_cancel₀ hdet_ne, one_mul]
    have hpt : ![m11 * u + m12 * w, m21 * u + m22 * w] = ![x, y] := by rw [hinv1, hinv2]
    have hG2 : MvPolynomial.eval ![m11 * u + m12 * w, m21 * u + m22 * w] G ≠ 0 := by rwa [hpt]
    have hG' : MvPolynomial.eval ![u, w] G' ≠ 0 := by rw [hlin_ev u w]; exact hG2
    refine ⟨u, w, hu, hw, hG', fun i => ?_⟩
    rw [hW'_ev u w hG' hG2 i, mvPolyLocWnEval_congr p (W i) hG2 hG hpt]; exact hsol i

end LocalNormalCrossings

/-! ## Section 2: 3-Chart `ℙ²(𝒪_L)` Projective Cover & Recursive Embedded Resolution (`HasFiniteNCResolution`)

In this section we build:
1. The exact 3-chart projective cover of `L²` by `𝒪_L²` (Chart 0), `𝔪_L × 𝒪_L` (Chart 1:
   `(x, y) = (u⁻¹, t u⁻¹)`), and `𝔪_L × 𝔪_L` (Chart 2: `(x, y) = (s w⁻¹, w⁻¹)`), with exact
   localization pullbacks `projChart1Pullback` / `projChart2Pullback` and global-to-local master
   reduction `rat2_global_of_projective_local_balls_Wn` for arbitrary degree-`D` polynomials.
2. The inductive embedded resolution tree `HasFiniteNCResolution v G` combining all Section 1 normal-
   crossings leaves, Wave 10's `(1, k)`-weighted separable singularities, coordinate changes
   (`swap`, `rescale`, `pow_root`, `gl2_change`), and arbitrary-depth exact point blowups
   `point_blowup` (where Charts 1 and 2 absorb both exceptional axes automatically!).
3. Concrete arbitrary-degree and wild-characteristic applications:
   - `rat2_projective_smooth_curve_global_Wn` (arbitrary total degree `D ≥ 1`, all `p ≥ 2, n ≥ 1`),
   - `rat2_fermat_curve_global_Wn` (`X^D + Y^D - c`, `p ∤ D`, `c ∈ 𝒪_Lˣ`, all `D ≥ 1`),
   - `hasFiniteNCResolution_A2_cusp_deform` & `rat2_A2_cusp_deform_ball_Wn` (arbitrary higher-order
     deformations of `Y² - c X³` in ALL characteristics `p ≥ 2`, including `p = 2, 3`, via an
     explicit depth-3 point-blowup tree to pure monomial normal crossings!). -/

section ProjectiveCoverAndEmbeddedResolution

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP L p]

/-! ### Part 2A: Exact 3-Chart `ℙ²(𝒪_L)` Projective Charts & Pullbacks -/

/-- Projective Chart 1 homogenization: `u^D * G(u⁻¹, t * u⁻¹)` for `deg(G) ≤ D`. -/
noncomputable def projChart1 (D : ℕ) (G : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) L :=
  ∑ d ∈ G.support, MvPolynomial.monomial
    (Finsupp.single (0 : Fin 2) (D - d 0 - d 1) + Finsupp.single (1 : Fin 2) (d 1)) (G.coeff d)

/-- Projective Chart 2 homogenization: `w^D * G(s * w⁻¹, w⁻¹)` for `deg(G) ≤ D`. -/
noncomputable def projChart2 (D : ℕ) (G : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) L :=
  ∑ d ∈ G.support, MvPolynomial.monomial
    (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (D - d 0 - d 1)) (G.coeff d)

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma projChart1_int (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ d, HasValGe v (G.coeff d) 0) :
    ∀ m, HasValGe v ((projChart1 D G).coeff m) 0 := by
  intro m
  have hsum : ∀ s : Finset (Fin 2 →₀ ℕ),
      HasValGe v ((∑ d ∈ s, MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) (D - d 0 - d 1) + Finsupp.single (1 : Fin 2) (d 1))
        (G.coeff d)).coeff m) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.coeff_zero]; exact Or.inl rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      refine CoupledAS.hasValGe_add v ?_ ih
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      · exact hG_int a
      · exact Or.inl rfl
  exact hsum G.support

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma projChart2_int (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ d, HasValGe v (G.coeff d) 0) :
    ∀ m, HasValGe v ((projChart2 D G).coeff m) 0 := by
  intro m
  have hsum : ∀ s : Finset (Fin 2 →₀ ℕ),
      HasValGe v ((∑ d ∈ s, MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (D - d 0 - d 1))
        (G.coeff d)).coeff m) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.coeff_zero]; exact Or.inl rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      refine CoupledAS.hasValGe_add v ?_ ih
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      · exact hG_int a
      · exact Or.inl rfl
  exact hsum G.support

lemma projChart1_eval (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D) {u : L} (hu : u ≠ 0) (t : L) :
    MvPolynomial.eval ![u, t] (projChart1 D G) = u ^ D * MvPolynomial.eval ![u⁻¹, t * u⁻¹] G := by
  rw [projChart1, map_sum]
  conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d hd
  have hle : d 0 + d 1 ≤ D := hdeg d hd
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => by simp),
      Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsplit : u ^ D = u ^ (D - d 0 - d 1) * u ^ (d 0) * u ^ (d 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hsplit, mul_pow, inv_pow, inv_pow]
  have hu0 : u ^ d 0 ≠ 0 := pow_ne_zero _ hu
  have hu1 : u ^ d 1 ≠ 0 := pow_ne_zero _ hu
  field_simp [hu0, hu1]

lemma projChart2_eval (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D) (s : L) {w : L} (hw : w ≠ 0) :
    MvPolynomial.eval ![s, w] (projChart2 D G) = w ^ D * MvPolynomial.eval ![s * w⁻¹, w⁻¹] G := by
  rw [projChart2, map_sum]
  conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d hd
  have hle : d 0 + d 1 ≤ D := hdeg d hd
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => by simp),
      Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsplit : w ^ D = w ^ (D - d 0 - d 1) * w ^ (d 0) * w ^ (d 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hsplit, mul_pow, inv_pow, inv_pow]
  have hw0 : w ^ d 0 ≠ 0 := pow_ne_zero _ hw
  have hw1 : w ^ d 1 ≠ 0 := pow_ne_zero _ hw
  field_simp [hw0, hw1]

/-- Localization pullback for Projective Chart 1:
`Localization.Away G →+* Localization.Away (X 0 * projChart1 D G)` sending `(X 0, X 1) ↦ (X 0⁻¹, X 1 * X 0⁻¹)`. -/
noncomputable def projChart1Pullback (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D) :
    Localization.Away G →+* Localization.Away (MvPolynomial.X (0 : Fin 2) * projChart1 D G) :=
  let G1 : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) * projChart1 D G
  let hG1_u : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) G1) :=
    IsLocalization.Away.algebraMap_isUnit G1
  let hX0_u : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0)) :=
    isUnit_of_mul_isUnit_left (by simpa [G1, map_mul] using hG1_u)
  let hP1_u : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (projChart1 D G)) :=
    isUnit_of_mul_isUnit_right (by simpa [G1, map_mul] using hG1_u)
  let invX0 : Localization.Away G1 := ↑(hX0_u.unit⁻¹)
  let φ₁ : MvPolynomial (Fin 2) L →+* Localization.Away G1 :=
    MvPolynomial.eval₂Hom
      ((algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1)).comp MvPolynomial.C)
      ![invX0, algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 1) * invX0]
  have hX0_mul : algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0) * invX0 = 1 := by
    change (hX0_u.unit : Localization.Away G1) * ↑(hX0_u.unit⁻¹) = 1
    exact Units.mul_inv hX0_u.unit
  have hφ₁_G : φ₁ G = algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (projChart1 D G) * invX0 ^ D := by
    have hmul : φ₁ G * algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0 ^ D) =
        algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (projChart1 D G) := by
      conv_lhs => rw [G.as_sum, map_sum, Finset.sum_mul]
      rw [projChart1, map_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hle : d 0 + d 1 ≤ D := hdeg d hd
      dsimp only [φ₁]
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp only [RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hX0_split : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ D =
          MvPolynomial.X 0 ^ (D - d 0 - d 1) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 0 ^ (d 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hX0_split, mul_pow, map_mul, map_mul, map_pow, map_pow, map_pow]
      have hcancel : ∀ k : ℕ, invX0 ^ k *
          algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0) ^ k = 1 := fun k => by
        rw [← mul_pow, mul_comm, hX0_mul, one_pow]
      have hrearr :
          algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.C (G.coeff d)) *
            (invX0 ^ d 0 * (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 1) ^ d 1 * invX0 ^ d 1)) *
            (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0) ^ (D - d 0 - d 1) *
              algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0) ^ d 0 *
              algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0) ^ d 1) =
          algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.C (G.coeff d)) *
            algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0) ^ (D - d 0 - d 1) *
            algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 1) ^ d 1 *
            (invX0 ^ d 0 * algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0) ^ d 0) *
            (invX0 ^ d 1 * algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0) ^ d 1) := by
        ring
      rw [hrearr, hcancel (d 0), hcancel (d 1), mul_one, mul_one, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_assoc]
    calc φ₁ G
        = φ₁ G * (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0 ^ D) * invX0 ^ D) := by
            rw [map_pow, ← mul_pow, hX0_mul, one_pow, mul_one]
      _ = (φ₁ G * algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (MvPolynomial.X 0 ^ D)) * invX0 ^ D := by ring
      _ = algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G1) (projChart1 D G) * invX0 ^ D := by rw [hmul]
  IsLocalization.Away.lift G (by
    rw [hφ₁_G]
    exact hP1_u.mul (IsUnit.pow D (hX0_u.unit⁻¹).isUnit))

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvPolyLocEvalHom_projChart1Pullback (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D) {u t : L}
    (h1 : MvPolynomial.eval ![u, t] (MvPolynomial.X (0 : Fin 2) * projChart1 D G) ≠ 0)
    (hG : MvPolynomial.eval ![u⁻¹, t * u⁻¹] G ≠ 0) (z : Localization.Away G) :
    mvPolyLocEvalHom ![u, t] h1 (projChart1Pullback D G hdeg z) =
    mvPolyLocEvalHom ![u⁻¹, t * u⁻¹] hG z := by
  have hu : u ≠ 0 := by
    intro h0; apply h1; rw [map_mul, MvPolynomial.eval_X]; simp [h0]
  have hcomp : (mvPolyLocEvalHom ![u, t] h1).comp (projChart1Pullback D G hdeg) =
      mvPolyLocEvalHom ![u⁻¹, t * u⁻¹] hG := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G)
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext; intro c
      simp only [RingHom.comp_apply, projChart1Pullback, IsLocalization.Away.lift_eq,
        MvPolynomial.eval₂Hom_C, mvPolyLocEvalHom, MvPolynomial.eval_C]
    · intro j
      simp only [RingHom.comp_apply, projChart1Pullback, IsLocalization.Away.lift_eq,
        MvPolynomial.eval₂Hom_X']
      have hinv_ev : ∀ (hX0_u : IsUnit (algebraMap (MvPolynomial (Fin 2) L)
          (Localization.Away (MvPolynomial.X (0 : Fin 2) * projChart1 D G)) (MvPolynomial.X (0 : Fin 2)))),
          mvPolyLocEvalHom ![u, t] h1 ↑(hX0_u.unit⁻¹) = u⁻¹ := fun hX0_u => by
        have hm : mvPolyLocEvalHom ![u, t] h1 (algebraMap (MvPolynomial (Fin 2) L)
              (Localization.Away (MvPolynomial.X (0 : Fin 2) * projChart1 D G)) (MvPolynomial.X (0 : Fin 2))) *
            mvPolyLocEvalHom ![u, t] h1 ↑(hX0_u.unit⁻¹) = 1 := by
          rw [← map_mul]
          have h1' : algebraMap (MvPolynomial (Fin 2) L)
              (Localization.Away (MvPolynomial.X (0 : Fin 2) * projChart1 D G)) (MvPolynomial.X (0 : Fin 2)) *
              ↑(hX0_u.unit⁻¹) = 1 := by
            conv_lhs => arg 1; rw [← hX0_u.unit_spec]
            exact Units.mul_inv hX0_u.unit
          rw [h1', map_one]
        have hXev : mvPolyLocEvalHom ![u, t] h1 (algebraMap (MvPolynomial (Fin 2) L)
            (Localization.Away (MvPolynomial.X (0 : Fin 2) * projChart1 D G)) (MvPolynomial.X (0 : Fin 2))) = u := by
          simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
        rw [hXev] at hm
        exact mul_left_cancel₀ hu (by rw [hm, mul_inv_cancel₀ hu])
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [hinv_ev]
        simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul]
        rw [hinv_ev]
        simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
  exact congrArg (fun φ => φ z) hcomp

/-- Localization pullback for Projective Chart 2:
`Localization.Away G →+* Localization.Away (X 1 * projChart2 D G)` sending `(X 0, X 1) ↦ (X 0 * X 1⁻¹, X 1⁻¹)`. -/
noncomputable def projChart2Pullback (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D) :
    Localization.Away G →+* Localization.Away (MvPolynomial.X (1 : Fin 2) * projChart2 D G) :=
  let G2 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) * projChart2 D G
  let hG2_u : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) G2) :=
    IsLocalization.Away.algebraMap_isUnit G2
  let hX1_u : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1)) :=
    isUnit_of_mul_isUnit_left (by simpa [G2, map_mul] using hG2_u)
  let hP2_u : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (projChart2 D G)) :=
    isUnit_of_mul_isUnit_right (by simpa [G2, map_mul] using hG2_u)
  let invX1 : Localization.Away G2 := ↑(hX1_u.unit⁻¹)
  let φ₂ : MvPolynomial (Fin 2) L →+* Localization.Away G2 :=
    MvPolynomial.eval₂Hom
      ((algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2)).comp MvPolynomial.C)
      ![algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 0) * invX1, invX1]
  have hX1_mul : algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1) * invX1 = 1 := by
    change (hX1_u.unit : Localization.Away G2) * ↑(hX1_u.unit⁻¹) = 1
    exact Units.mul_inv hX1_u.unit
  have hφ₂_G : φ₂ G = algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (projChart2 D G) * invX1 ^ D := by
    have hmul : φ₂ G * algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1 ^ D) =
        algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (projChart2 D G) := by
      conv_lhs => rw [G.as_sum, map_sum, Finset.sum_mul]
      rw [projChart2, map_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hle : d 0 + d 1 ≤ D := hdeg d hd
      dsimp only [φ₂]
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp only [RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hX1_split : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ D =
          MvPolynomial.X 1 ^ (D - d 0 - d 1) * MvPolynomial.X 1 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hX1_split, mul_pow, map_mul, map_mul, map_pow, map_pow, map_pow]
      have hcancel : ∀ k : ℕ, invX1 ^ k *
          algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1) ^ k = 1 := fun k => by
        rw [← mul_pow, mul_comm, hX1_mul, one_pow]
      have hrearr :
          algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.C (G.coeff d)) *
            (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 0) ^ d 0 * invX1 ^ d 0 *
              invX1 ^ d 1) *
            (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1) ^ (D - d 0 - d 1) *
              algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1) ^ d 0 *
              algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1) ^ d 1) =
          algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.C (G.coeff d)) *
            algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 0) ^ d 0 *
            algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1) ^ (D - d 0 - d 1) *
            (invX1 ^ d 0 * algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1) ^ d 0) *
            (invX1 ^ d 1 * algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1) ^ d 1) := by
        ring
      rw [hrearr, hcancel (d 0), hcancel (d 1), mul_one, mul_one, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_assoc]
    calc φ₂ G
        = φ₂ G * (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1 ^ D) * invX1 ^ D) := by
            rw [map_pow, ← mul_pow, hX1_mul, one_pow, mul_one]
      _ = (φ₂ G * algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (MvPolynomial.X 1 ^ D)) * invX1 ^ D := by ring
      _ = algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G2) (projChart2 D G) * invX1 ^ D := by rw [hmul]
  IsLocalization.Away.lift G (by
    rw [hφ₂_G]
    exact hP2_u.mul (IsUnit.pow D (hX1_u.unit⁻¹).isUnit))

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvPolyLocEvalHom_projChart2Pullback (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D) {s w : L}
    (h2 : MvPolynomial.eval ![s, w] (MvPolynomial.X (1 : Fin 2) * projChart2 D G) ≠ 0)
    (hG : MvPolynomial.eval ![s * w⁻¹, w⁻¹] G ≠ 0) (z : Localization.Away G) :
    mvPolyLocEvalHom ![s, w] h2 (projChart2Pullback D G hdeg z) =
    mvPolyLocEvalHom ![s * w⁻¹, w⁻¹] hG z := by
  have hw : w ≠ 0 := by
    intro h0; apply h2; rw [map_mul, MvPolynomial.eval_X]; simp [h0]
  have hcomp : (mvPolyLocEvalHom ![s, w] h2).comp (projChart2Pullback D G hdeg) =
      mvPolyLocEvalHom ![s * w⁻¹, w⁻¹] hG := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G)
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext; intro c
      simp only [RingHom.comp_apply, projChart2Pullback, IsLocalization.Away.lift_eq,
        MvPolynomial.eval₂Hom_C, mvPolyLocEvalHom, MvPolynomial.eval_C]
    · intro j
      simp only [RingHom.comp_apply, projChart2Pullback, IsLocalization.Away.lift_eq,
        MvPolynomial.eval₂Hom_X']
      have hinv_ev : ∀ (hX1_u : IsUnit (algebraMap (MvPolynomial (Fin 2) L)
          (Localization.Away (MvPolynomial.X (1 : Fin 2) * projChart2 D G)) (MvPolynomial.X (1 : Fin 2)))),
          mvPolyLocEvalHom ![s, w] h2 ↑(hX1_u.unit⁻¹) = w⁻¹ := fun hX1_u => by
        have hm : mvPolyLocEvalHom ![s, w] h2 (algebraMap (MvPolynomial (Fin 2) L)
              (Localization.Away (MvPolynomial.X (1 : Fin 2) * projChart2 D G)) (MvPolynomial.X (1 : Fin 2))) *
            mvPolyLocEvalHom ![s, w] h2 ↑(hX1_u.unit⁻¹) = 1 := by
          rw [← map_mul]
          have h1' : algebraMap (MvPolynomial (Fin 2) L)
              (Localization.Away (MvPolynomial.X (1 : Fin 2) * projChart2 D G)) (MvPolynomial.X (1 : Fin 2)) *
              ↑(hX1_u.unit⁻¹) = 1 := by
            conv_lhs => arg 1; rw [← hX1_u.unit_spec]
            exact Units.mul_inv hX1_u.unit
          rw [h1', map_one]
        have hXev : mvPolyLocEvalHom ![s, w] h2 (algebraMap (MvPolynomial (Fin 2) L)
            (Localization.Away (MvPolynomial.X (1 : Fin 2) * projChart2 D G)) (MvPolynomial.X (1 : Fin 2))) = w := by
          simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
        rw [hXev] at hm
        exact mul_left_cancel₀ hw (by rw [hm, mul_inv_cancel₀ hw])
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul]
        rw [hinv_ev]
        simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hinv_ev]
        simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
  exact congrArg (fun φ => φ z) hcomp

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma exists_primitive_rescale (G : MvPolynomial (Fin 2) L) (hG : G ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ (∀ d, HasValGe v ((MvPolynomial.C c * G).coeff d) 0) ∧
      ∃ d₀, (MvPolynomial.C c * G).coeff d₀ = 1 := by
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := Finset.exists_min_image G.support (fun d => addVal v (G.coeff d)) hne
  have hc₀_ne : G.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀_mem
  refine ⟨(G.coeff d₀)⁻¹, inv_ne_zero hc₀_ne, fun d => ?_, d₀, ?_⟩
  · rw [MvPolynomial.coeff_C_mul]
    by_cases hd : G.coeff d = 0
    · rw [hd, mul_zero]; exact Or.inl rfl
    · right
      rw [addVal_mul v (inv_ne_zero hc₀_ne) hd, BoundedASOverR1.addVal_inv v hc₀_ne]
      have hle := hd₀_min d (MvPolynomial.mem_support_iff.mpr hd)
      linarith
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc₀_ne]

/-- **THEOREM 2A (3-Chart `ℙ²(𝒪_L)` Global-to-Local Reduction — ALL `p ≥ 2`, ALL `n ≥ 1`, ARBITRARY DEGREE `D`!):**
For ANY polynomial `G ∈ L[X, Y]` of total degree `≤ D` over a valued field with finite residue field
`hFinResidue`, global all-length `W_n` finite-union-of-cosets on `L² \ {G = 0}` reduces directly to
local `𝔪_L²` balls at:
- Chart 0: `(r₁, r₂) + 𝔪_L²` on `G` (`r₁, r₂ ∈ 𝒪_L`),
- Chart 1: `(0, r) + 𝔪_L²` on `X 0 * projChart1 D G` (`r ∈ 𝒪_L`),
- Chart 2: `(0, 0) + 𝔪_L²` on `X 1 * projChart2 D G`. -/
theorem rat2_global_of_projective_local_balls_Wn
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw D : ℕ}
    (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D)
    (W : Fin mw → Wn p n (Localization.Away G))
    (hChart0 : ∀ r₁ r₂ : L, HasValGe v r₁ 0 → HasValGe v r₂ 0 →
      let ψ0 : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.C r₁ + MvPolynomial.X 0, MvPolynomial.C r₂ + MvPolynomial.X 1]
      let G0 : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ0 G
      let hdiv0 : MvPolynomial.bind₁ ψ0 G * 1 = G0 ^ 1 := by rw [mul_one, pow_one]
      let W0 : Fin mw → Wn p n (Localization.Away G0) :=
        fun i => wnMap p n (mvPolyLocPullback ψ0 G G0 1 1 hdiv0) (W i)
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG0 : MvPolynomial.eval ![x, y] G0 ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W0 i) hG0) (ξ i))
    (hChart1 : ∀ r : L, HasValGe v r 0 →
      let G1_raw : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) * projChart1 D G
      let ψ1 : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
      let G1 : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ1 G1_raw
      let hdiv1 : MvPolynomial.bind₁ ψ1 G1_raw * 1 = G1 ^ 1 := by rw [mul_one, pow_one]
      let W1 : Fin mw → Wn p n (Localization.Away G1) :=
        fun i => wnMap p n ((mvPolyLocPullback ψ1 G1_raw G1 1 1 hdiv1).comp (projChart1Pullback D G hdeg)) (W i)
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (u t : L) (_ : HasValGt v u 0) (_ : HasValGt v t 0) (hG1 : MvPolynomial.eval ![u, t] G1 ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W1 i) hG1) (ξ i))
    (hChart2 :
      let G2 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) * projChart2 D G
      let W2 : Fin mw → Wn p n (Localization.Away G2) :=
        fun i => wnMap p n (projChart2Pullback D G hdeg) (W i)
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (s w : L) (_ : HasValGt v s 0) (_ : HasValGt v w 0) (hG2 : MvPolynomial.eval ![s, w] G2 ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W2 i) hG2) (ξ i)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
  -- Chart 0 union over `R ×ˢ R`:
  have hC0_union : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ ab ∈ R ×ˢ R,
        let ψ0 : Fin 2 → MvPolynomial (Fin 2) L :=
          ![MvPolynomial.C ab.1 + MvPolynomial.X 0, MvPolynomial.C ab.2 + MvPolynomial.X 1]
        let G0 : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ0 G
        let hdiv0 : MvPolynomial.bind₁ ψ0 G * 1 = G0 ^ 1 := by rw [mul_one, pow_one]
        let W0 : Fin mw → Wn p n (Localization.Away G0) :=
          fun i => wnMap p n (mvPolyLocPullback ψ0 G G0 1 1 hdiv0) (W i)
        ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG0 : MvPolynomial.eval ![x, y] G0 ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W0 i) hG0) (ξ i) := by
    refine isFiniteUnionAffineCosetsWn_biUnion p (R ×ˢ R) _ fun ab hab => ?_
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact hChart0 ab.1 ab.2 (hR_int ab.1 ha) (hR_int ab.2 hb)
  -- Chart 1 union over `R`:
  have hC1_union : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ r ∈ R,
        let G1_raw : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) * projChart1 D G
        let ψ1 : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
        let G1 : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ1 G1_raw
        let hdiv1 : MvPolynomial.bind₁ ψ1 G1_raw * 1 = G1 ^ 1 := by rw [mul_one, pow_one]
        let W1 : Fin mw → Wn p n (Localization.Away G1) :=
          fun i => wnMap p n ((mvPolyLocPullback ψ1 G1_raw G1 1 1 hdiv1).comp (projChart1Pullback D G hdeg)) (W i)
        ∃ (u t : L) (_ : HasValGt v u 0) (_ : HasValGt v t 0) (hG1 : MvPolynomial.eval ![u, t] G1 ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W1 i) hG1) (ξ i) :=
    isFiniteUnionAffineCosetsWn_biUnion p R _ fun r hr => hChart1 r (hR_int r hr)
  -- Combine all 3 charts:
  have hall := isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hC0_union hC1_union) hChart2
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
  constructor
  · rintro ((⟨ab, _, x, y, _, _, hG0, hsol⟩ | ⟨r, _, u, t, _, _, hG1, hsol⟩) | ⟨s, w, _, _, hG2, hsol⟩)
    · -- Chart 0 -> Global `(ab.1 + x, ab.2 + y)`
      let ψ0 : Fin 2 → MvPolynomial (Fin 2) L :=
        ![MvPolynomial.C ab.1 + MvPolynomial.X 0, MvPolynomial.C ab.2 + MvPolynomial.X 1]
      have hfn0 : (fun j : Fin 2 => MvPolynomial.eval ![x, y] (ψ0 j)) = ![ab.1 + x, ab.2 + y] := by
        funext j; fin_cases j <;> simp [ψ0]
      have hG : MvPolynomial.eval ![ab.1 + x, ab.2 + y] G ≠ 0 := by
        have hev : MvPolynomial.eval ![x, y] (MvPolynomial.bind₁ ψ0 G) =
            MvPolynomial.eval ![ab.1 + x, ab.2 + y] G := by
          change MvPolynomial.eval₂Hom (RingHom.id L) ![x, y] (MvPolynomial.bind₁ ψ0 G) = _
          rw [MvPolynomial.eval₂Hom_bind₁]; exact congrArg (fun q => MvPolynomial.eval q G) hfn0
        rwa [← hev]
      refine ⟨ab.1 + x, ab.2 + y, hG, fun i => ?_⟩
      have hW : mvPolyLocWnEval p (wnMap p n (mvPolyLocPullback ψ0 G (MvPolynomial.bind₁ ψ0 G) 1 1
          (by rw [mul_one, pow_one])) (W i)) hG0 = mvPolyLocWnEval p (W i) hG := by
        ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap]
        rw [mvPolyLocEvalHom_pullback ψ0 G (MvPolynomial.bind₁ ψ0 G) 1 1 (by rw [mul_one, pow_one]) ![x, y] hG0
          (by rwa [hfn0])]
        have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
            q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff j) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff j) := by
          rintro q₁ _ h₁ h₂ rfl; rfl
        exact hcg _ _ _ _ hfn0
      rw [← hW]; exact hsol i
    · -- Chart 1 -> Global `(u⁻¹, (r + t) * u⁻¹)`
      let G1_raw : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) * projChart1 D G
      let ψ1 : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
      have hfn1 : (fun j : Fin 2 => MvPolynomial.eval ![u, t] (ψ1 j)) = ![u, r + t] := by
        funext j; fin_cases j <;> simp [ψ1]
      have hG1_raw : MvPolynomial.eval ![u, r + t] G1_raw ≠ 0 := by
        have hev : MvPolynomial.eval ![u, t] (MvPolynomial.bind₁ ψ1 G1_raw) =
            MvPolynomial.eval ![u, r + t] G1_raw := by
          change MvPolynomial.eval₂Hom (RingHom.id L) ![u, t] (MvPolynomial.bind₁ ψ1 G1_raw) = _
          rw [MvPolynomial.eval₂Hom_bind₁]; exact congrArg (fun q => MvPolynomial.eval q G1_raw) hfn1
        rwa [← hev]
      have hu_ne : u ≠ 0 := fun h0 => hG1_raw (by dsimp only [G1_raw]; rw [map_mul, MvPolynomial.eval_X]; simp [h0])
      have hG : MvPolynomial.eval ![u⁻¹, (r + t) * u⁻¹] G ≠ 0 := by
        intro h0; apply hG1_raw
        dsimp only [G1_raw]
        rw [map_mul, MvPolynomial.eval_X, projChart1_eval D G hdeg hu_ne (r + t), h0, mul_zero, mul_zero]
      refine ⟨u⁻¹, (r + t) * u⁻¹, hG, fun i => ?_⟩
      have hW : mvPolyLocWnEval p (wnMap p n ((mvPolyLocPullback ψ1 G1_raw (MvPolynomial.bind₁ ψ1 G1_raw) 1 1
          (by rw [mul_one, pow_one])).comp (projChart1Pullback D G hdeg)) (W i)) hG1 =
          mvPolyLocWnEval p (W i) hG := by
        ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap, RingHom.comp_apply]
        rw [mvPolyLocEvalHom_pullback ψ1 G1_raw (MvPolynomial.bind₁ ψ1 G1_raw) 1 1 (by rw [mul_one, pow_one])
          ![u, t] hG1 (by rwa [hfn1])]
        have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G1_raw ≠ 0) (h₂ : MvPolynomial.eval q₂ G1_raw ≠ 0),
            q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ (projChart1Pullback D G hdeg ((W i).coeff j)) =
              mvPolyLocEvalHom q₂ h₂ (projChart1Pullback D G hdeg ((W i).coeff j)) := by
          rintro q₁ _ h₁ h₂ rfl; rfl
        rw [hcg _ _ _ hG1_raw hfn1]
        exact mvPolyLocEvalHom_projChart1Pullback D G hdeg hG1_raw hG ((W i).coeff j)
      rw [← hW]; exact hsol i
    · -- Chart 2 -> Global `(s * w⁻¹, w⁻¹)`
      have hw_ne : w ≠ 0 := fun h0 => hG2 (by rw [map_mul, MvPolynomial.eval_X]; simp [h0])
      have hG : MvPolynomial.eval ![s * w⁻¹, w⁻¹] G ≠ 0 := by
        intro h0; apply hG2
        rw [map_mul, MvPolynomial.eval_X, projChart2_eval D G hdeg s hw_ne, h0, mul_zero, mul_zero]
      refine ⟨s * w⁻¹, w⁻¹, hG, fun i => ?_⟩
      have hW : mvPolyLocWnEval p (wnMap p n (projChart2Pullback D G hdeg) (W i)) hG2 =
          mvPolyLocWnEval p (W i) hG := by
        ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap]
        exact mvPolyLocEvalHom_projChart2Pullback D G hdeg hG2 hG ((W i).coeff j)
      rw [← hW]; exact hsol i
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hbox : HasValGe v x 0 ∧ HasValGe v y 0
    · -- Chart 0
      left; left
      obtain ⟨r₁, hr₁, hxr₁⟩ := hR_cov x hbox.1
      obtain ⟨r₂, hr₂, hyr₂⟩ := hR_cov y hbox.2
      refine ⟨(r₁, r₂), Finset.mem_product.mpr ⟨hr₁, hr₂⟩, x - r₁, y - r₂, hxr₁, hyr₂, ?_, fun i => ?_⟩
      · let ψ0 : Fin 2 → MvPolynomial (Fin 2) L :=
          ![MvPolynomial.C r₁ + MvPolynomial.X 0, MvPolynomial.C r₂ + MvPolynomial.X 1]
        have hfn0 : (fun j : Fin 2 => MvPolynomial.eval ![x - r₁, y - r₂] (ψ0 j)) = ![x, y] := by
          funext j; fin_cases j <;> simp [ψ0]
        change MvPolynomial.eval₂Hom (RingHom.id L) ![x - r₁, y - r₂] (MvPolynomial.bind₁ ψ0 G) ≠ 0
        rw [MvPolynomial.eval₂Hom_bind₁]
        exact (congrArg (fun q => MvPolynomial.eval q G) hfn0).symm ▸ hG
      · let ψ0 : Fin 2 → MvPolynomial (Fin 2) L :=
          ![MvPolynomial.C r₁ + MvPolynomial.X 0, MvPolynomial.C r₂ + MvPolynomial.X 1]
        have hfn0 : (fun j : Fin 2 => MvPolynomial.eval ![x - r₁, y - r₂] (ψ0 j)) = ![x, y] := by
          funext j; fin_cases j <;> simp [ψ0]
        have hG0 : MvPolynomial.eval ![x - r₁, y - r₂] (MvPolynomial.bind₁ ψ0 G) ≠ 0 := by
          change MvPolynomial.eval₂Hom (RingHom.id L) ![x - r₁, y - r₂] (MvPolynomial.bind₁ ψ0 G) ≠ 0
          rw [MvPolynomial.eval₂Hom_bind₁]
          exact (congrArg (fun q => MvPolynomial.eval q G) hfn0).symm ▸ hG
        have hW : mvPolyLocWnEval p (wnMap p n (mvPolyLocPullback ψ0 G (MvPolynomial.bind₁ ψ0 G) 1 1
            (by rw [mul_one, pow_one])) (W i)) hG0 = mvPolyLocWnEval p (W i) hG := by
          ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap]
          rw [mvPolyLocEvalHom_pullback ψ0 G (MvPolynomial.bind₁ ψ0 G) 1 1 (by rw [mul_one, pow_one])
            ![x - r₁, y - r₂] hG0 (by rwa [hfn0])]
          have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
              q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff j) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff j) := by
            rintro q₁ _ h₁ h₂ rfl; rfl
          exact hcg _ _ _ _ hfn0
        rw [hW]; exact hsol i
    · by_cases hC1 : ¬ HasValGe v x 0 ∧ (y = 0 ∨ addVal v x ≤ addVal v y)
      · -- Chart 1: `u = x⁻¹ ∈ 𝔪_L \ {0}`, `t = y * x⁻¹ ∈ 𝒪_L`
        left; right
        have hx_ne : x ≠ 0 := fun h0 => hC1.1 (Or.inl h0)
        have hvx_neg : addVal v x < 0 := by
          by_contra hge; exact hC1.1 (Or.inr (not_lt.mp hge))
        have hu_gt : HasValGt v x⁻¹ 0 := Or.inr (by rw [BoundedASOverR1.addVal_inv v hx_ne]; linarith)
        have ht_ge : HasValGe v (y * x⁻¹) 0 := by
          rcases hC1.2 with hy0 | hle
          · rw [hy0, zero_mul]; exact Or.inl rfl
          · by_cases hy : y = 0
            · rw [hy, zero_mul]; exact Or.inl rfl
            · right; rw [addVal_mul v hy (inv_ne_zero hx_ne), BoundedASOverR1.addVal_inv v hx_ne]; linarith
        obtain ⟨r, hr, htr⟩ := hR_cov (y * x⁻¹) ht_ge
        let G1_raw : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) * projChart1 D G
        let ψ1 : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
        have hfn1 : (fun j : Fin 2 => MvPolynomial.eval ![x⁻¹, y * x⁻¹ - r] (ψ1 j)) = ![x⁻¹, y * x⁻¹] := by
          funext j; fin_cases j <;> simp [ψ1]
        have hpt_back : ![(x⁻¹)⁻¹, (y * x⁻¹) * (x⁻¹)⁻¹] = ![x, y] := by
          simp [inv_inv, mul_assoc, inv_mul_cancel₀ hx_ne]
        have hG_back : MvPolynomial.eval ![(x⁻¹)⁻¹, (y * x⁻¹) * (x⁻¹)⁻¹] G ≠ 0 := by rwa [hpt_back]
        have hG1_raw : MvPolynomial.eval ![x⁻¹, y * x⁻¹] G1_raw ≠ 0 := by
          dsimp only [G1_raw]
          rw [map_mul, MvPolynomial.eval_X, projChart1_eval D G hdeg (inv_ne_zero hx_ne) (y * x⁻¹)]
          exact mul_ne_zero (inv_ne_zero hx_ne) (mul_ne_zero (pow_ne_zero D (inv_ne_zero hx_ne)) hG_back)
        have hG1 : MvPolynomial.eval ![x⁻¹, y * x⁻¹ - r] (MvPolynomial.bind₁ ψ1 G1_raw) ≠ 0 := by
          change MvPolynomial.eval₂Hom (RingHom.id L) ![x⁻¹, y * x⁻¹ - r] (MvPolynomial.bind₁ ψ1 G1_raw) ≠ 0
          rw [MvPolynomial.eval₂Hom_bind₁]
          exact (congrArg (fun q => MvPolynomial.eval q G1_raw) hfn1).symm ▸ hG1_raw
        refine ⟨r, hr, x⁻¹, y * x⁻¹ - r, hu_gt, htr, hG1, fun i => ?_⟩
        have hW : mvPolyLocWnEval p (wnMap p n ((mvPolyLocPullback ψ1 G1_raw (MvPolynomial.bind₁ ψ1 G1_raw) 1 1
            (by rw [mul_one, pow_one])).comp (projChart1Pullback D G hdeg)) (W i)) hG1 =
            mvPolyLocWnEval p (W i) hG := by
          ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap, RingHom.comp_apply]
          rw [mvPolyLocEvalHom_pullback ψ1 G1_raw (MvPolynomial.bind₁ ψ1 G1_raw) 1 1 (by rw [mul_one, pow_one])
            ![x⁻¹, y * x⁻¹ - r] hG1 (by rwa [hfn1])]
          have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G1_raw ≠ 0) (h₂ : MvPolynomial.eval q₂ G1_raw ≠ 0),
              q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ (projChart1Pullback D G hdeg ((W i).coeff j)) =
                mvPolyLocEvalHom q₂ h₂ (projChart1Pullback D G hdeg ((W i).coeff j)) := by
            rintro q₁ _ h₁ h₂ rfl; rfl
          rw [hcg _ _ _ hG1_raw hfn1, mvPolyLocEvalHom_projChart1Pullback D G hdeg hG1_raw hG_back]
          have hcg2 : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
              q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff j) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff j) := by
            rintro q₁ _ h₁ h₂ rfl; rfl
          exact hcg2 _ _ _ _ hpt_back
        rw [hW]; exact hsol i
      · -- Chart 2: `w = y⁻¹ ∈ 𝔪_L \ {0}`, `s = x * y⁻¹ ∈ 𝔪_L`
        right
        have hy_not_ge : ¬ HasValGe v y 0 := by
          intro hy_ge
          have hx_not_ge : ¬ HasValGe v x 0 := fun hx_ge => hbox ⟨hx_ge, hy_ge⟩
          apply hC1; refine ⟨hx_not_ge, ?_⟩
          rcases hy_ge with hy0 | hvy_nn
          · exact Or.inl hy0
          · right
            have hvx_neg : addVal v x < 0 := by
              by_contra hge; exact hx_not_ge (Or.inr (not_lt.mp hge))
            linarith
        have hy_ne : y ≠ 0 := fun h0 => hy_not_ge (Or.inl h0)
        have hvy_neg : addVal v y < 0 := by
          by_contra hge; exact hy_not_ge (Or.inr (not_lt.mp hge))
        have hw_gt : HasValGt v y⁻¹ 0 := Or.inr (by rw [BoundedASOverR1.addVal_inv v hy_ne]; linarith)
        have hs_gt : HasValGt v (x * y⁻¹) 0 := by
          by_cases hx0 : x = 0
          · rw [hx0, zero_mul]; exact Or.inl rfl
          · right; rw [addVal_mul v hx0 (inv_ne_zero hy_ne), BoundedASOverR1.addVal_inv v hy_ne]
            by_cases hx_ge : HasValGe v x 0
            · have hvx_nn : 0 ≤ addVal v x := hx_ge.resolve_left hx0
              linarith
            · have hlt : addVal v y < addVal v x := by
                by_contra hle; exact hC1 ⟨hx_ge, Or.inr (not_lt.mp hle)⟩
              linarith
        have hpt_back : ![(x * y⁻¹) * (y⁻¹)⁻¹, (y⁻¹)⁻¹] = ![x, y] := by
          simp [inv_inv, mul_assoc, inv_mul_cancel₀ hy_ne]
        have hG_back : MvPolynomial.eval ![(x * y⁻¹) * (y⁻¹)⁻¹, (y⁻¹)⁻¹] G ≠ 0 := by rwa [hpt_back]
        have hG2 : MvPolynomial.eval ![x * y⁻¹, y⁻¹] (MvPolynomial.X (1 : Fin 2) * projChart2 D G) ≠ 0 := by
          rw [map_mul, MvPolynomial.eval_X, projChart2_eval D G hdeg (x * y⁻¹) (inv_ne_zero hy_ne)]
          exact mul_ne_zero (inv_ne_zero hy_ne) (mul_ne_zero (pow_ne_zero D (inv_ne_zero hy_ne)) hG_back)
        refine ⟨x * y⁻¹, y⁻¹, hs_gt, hw_gt, hG2, fun i => ?_⟩
        have hW : mvPolyLocWnEval p (wnMap p n (projChart2Pullback D G hdeg) (W i)) hG2 =
            mvPolyLocWnEval p (W i) hG := by
          ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap]
          rw [mvPolyLocEvalHom_projChart2Pullback D G hdeg hG2 hG_back]
          have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
              q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff j) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff j) := by
            rintro q₁ _ h₁ h₂ rfl; rfl
          exact hcg _ _ _ _ hpt_back
        rw [hW]; exact hsol i

/-! ### Part 2B: Inductive Embedded Normal-Crossings Resolution Tree (`HasFiniteNCResolution`) -/

/-- **Inductive Embedded Normal-Crossings Resolution Predicate (`HasFiniteNCResolution v G`):**
A polynomial `G ∈ L[X, Y]` possesses a finite embedded resolution on the local ball `𝔪_L²` if it can
be reduced in finitely many steps — via exact point blowups (`point_blowup`), `GL₂(𝒪_L)` linear
changes (`gl2_change`), coordinate swaps (`swap`), nonzero rescalings (`rescale`), and power roots
(`pow_root`) — to Section 1's normal-crossings leaves (`unit`, `nc_monomial`, `nc_axis_smooth_Y`,
`nc_axis_smooth_X`, `nc_two_curves`) or Wave 10's `(1, k)`-weighted separable singularities
(`weighted_sing`). -/
inductive HasFiniteNCResolution : MvPolynomial (Fin 2) L → Prop
  | unit (G : MvPolynomial (Fin 2) L)
      (hG_int : ∀ d, HasValGe v (G.coeff d) 0)
      (hG0 : MvPolynomial.eval 0 G ≠ 0 ∧ addVal v (MvPolynomial.eval 0 G) = 0) :
      HasFiniteNCResolution G
  | nc_monomial (a b : ℕ) (U : MvPolynomial (Fin 2) L)
      (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
      (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0) :
      HasFiniteNCResolution (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b * U)
  | nc_axis_smooth_Y (a b : ℕ) (H U : MvPolynomial (Fin 2) L)
      (hH_int : ∀ d, HasValGe v (H.coeff d) 0)
      (hH0 : HasValGt v (MvPolynomial.eval 0 H) 0)
      (hHY : H.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (H.coeff (Finsupp.single 1 1)) = 0)
      (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
      (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0) :
      HasFiniteNCResolution (MvPolynomial.X (0 : Fin 2) ^ a * H ^ b * U)
  | nc_axis_smooth_X (a b : ℕ) (H U : MvPolynomial (Fin 2) L)
      (hH_int : ∀ d, HasValGe v (H.coeff d) 0)
      (hH0 : HasValGt v (MvPolynomial.eval 0 H) 0)
      (hHX : H.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (H.coeff (Finsupp.single 0 1)) = 0)
      (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
      (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0) :
      HasFiniteNCResolution (MvPolynomial.X (1 : Fin 2) ^ a * H ^ b * U)
  | nc_two_curves (a b : ℕ) (H₁ H₂ U : MvPolynomial (Fin 2) L)
      (hH₁_int : ∀ d, HasValGe v (H₁.coeff d) 0)
      (hH₂_int : ∀ d, HasValGe v (H₂.coeff d) 0)
      (hH₁_0 : H₁.coeff 0 = 0) (hH₂_0 : H₂.coeff 0 = 0)
      (hJac : let detJ := H₁.coeff (Finsupp.single 0 1) * H₂.coeff (Finsupp.single 1 1) -
                          H₁.coeff (Finsupp.single 1 1) * H₂.coeff (Finsupp.single 0 1)
              detJ ≠ 0 ∧ addVal v detJ = 0)
      (hU_int : ∀ d, HasValGe v (U.coeff d) 0)
      (hU0 : MvPolynomial.eval 0 U ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U) = 0) :
      HasFiniteNCResolution (H₁ ^ a * H₂ ^ b * U)
  | weighted_sing (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (G : MvPolynomial (Fin 2) L)
      (hG_int : ∀ d, HasValGe v (G.coeff d) 0)
      (hord : ∀ d ∈ G.support, m * k ≤ d 0 + k * d 1)
      (hYm : G.coeff (Finsupp.single 1 m) ≠ 0 ∧ addVal v (G.coeff (Finsupp.single 1 m)) = 0)
      (hSep : ∀ r₀ : L, HasValGe v r₀ 0 → HasValGt v ((weightedLeadingPoly G k m).eval r₀) 0 →
        (Polynomial.derivative (weightedLeadingPoly G k m)).eval r₀ ≠ 0 ∧
        addVal v ((Polynomial.derivative (weightedLeadingPoly G k m)).eval r₀) = 0) :
      HasFiniteNCResolution G
  | swap (G : MvPolynomial (Fin 2) L)
      (h : HasFiniteNCResolution (MvPolynomial.bind₁ ![MvPolynomial.X 1, MvPolynomial.X 0] G)) :
      HasFiniteNCResolution G
  | rescale (G : MvPolynomial (Fin 2) L) (c : L) (hc : c ≠ 0)
      (h : HasFiniteNCResolution (MvPolynomial.C c * G)) :
      HasFiniteNCResolution G
  | pow_root (G H : MvPolynomial (Fin 2) L) (e : ℕ) (he : 1 ≤ e) (hpow : G = H ^ e)
      (h : HasFiniteNCResolution H) :
      HasFiniteNCResolution G
  | gl2_change (G : MvPolynomial (Fin 2) L) (m11 m12 m21 m22 : L)
      (hm_int : HasValGe v m11 0 ∧ HasValGe v m12 0 ∧ HasValGe v m21 0 ∧ HasValGe v m22 0)
      (hdet : m11 * m22 - m12 * m21 ≠ 0 ∧ addVal v (m11 * m22 - m12 * m21) = 0)
      (h : HasFiniteNCResolution (MvPolynomial.bind₁
        ![MvPolynomial.C m11 * MvPolynomial.X 0 + MvPolynomial.C m12 * MvPolynomial.X 1,
          MvPolynomial.C m21 * MvPolynomial.X 0 + MvPolynomial.C m22 * MvPolynomial.X 1] G)) :
      HasFiniteNCResolution G
  | shift_mL (G : MvPolynomial (Fin 2) L) (a b : L)
      (ha : HasValGt v a 0) (hb : HasValGt v b 0)
      (h : HasFiniteNCResolution (MvPolynomial.bind₁
        ![MvPolynomial.C a + MvPolynomial.X 0, MvPolynomial.C b + MvPolynomial.X 1] G)) :
      HasFiniteNCResolution G
  | point_blowup (G : MvPolynomial (Fin 2) L) (a b : ℕ) (G1 G2 : MvPolynomial (Fin 2) L)
      (hchart1 : MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] G =
        MvPolynomial.X (0 : Fin 2) ^ a * G1)
      (hchart2 : MvPolynomial.bind₁ ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] G =
        MvPolynomial.X (1 : Fin 2) ^ b * G2)
      (hres1 : ∀ r : L, HasValGe v r 0 →
        HasFiniteNCResolution (MvPolynomial.X (0 : Fin 2) *
          MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1))
      (hres2 : HasFiniteNCResolution (MvPolynomial.X (1 : Fin 2) * G2)) :
      HasFiniteNCResolution G

/-- **THEOREM 2B (Local Master Embedded Normal-Crossings Resolution Theorem on `𝔪_L²` — ALL `p ≥ 2`, ALL `n ≥ 1`!):**
For ANY `G ∈ L[X, Y]` satisfying `HasFiniteNCResolution v G`, EVERY rational Witt tuple
`W : Fin mw → Wn p n (Localization.Away G)` has joint `W_n`-image on `𝔪_L² \ {G = 0}` equal to a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_finite_nc_resolution_ball_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {G : MvPolynomial (Fin 2) L}
    (hRes : HasFiniteNCResolution v G)
    (W : Fin mw → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  induction hRes with
  | unit G hG_int hG0 =>
    exact rat2_unit_const_ball_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn G hG_int hG0 W
  | nc_monomial a b U hU_int hU0 =>
    exact rat2_normal_crossings_monomial_ball_Wn v p hHensel hNontriv hFinRes hn a b U hU_int hU0 W
  | nc_axis_smooth_Y a b H U hH_int hH0 hHY hU_int hU0 =>
    exact rat2_normal_crossings_axis_smooth_ball_Wn v p hHenselVal hHensel hNontriv hFinRes hn a b H U
      hH_int hH0 hHY hU_int hU0 W
  | nc_axis_smooth_X a b H U hH_int hH0 hHX hU_int hU0 =>
    exact rat2_normal_crossings_axis_smooth_swap_ball_Wn v p hHenselVal hHensel hNontriv hFinRes hn a b H U
      hH_int hH0 hHX hU_int hU0 W
  | nc_two_curves a b H₁ H₂ U hH₁_int hH₂_int hH₁_0 hH₂_0 hJac hU_int hU0 =>
    exact rat2_normal_crossings_two_curves_ball_Wn v p hHenselVal hHensel hNontriv hFinRes hn a b H₁ H₂ U
      hH₁_int hH₂_int hH₁_0 hH₂_0 hJac hU_int hU0 W
  | weighted_sing k m hk hm G hG_int hord hYm hSep =>
    exact rat2_weighted_blowup_singularity_ball_Wn v p hHenselVal hHensel hNontriv hFinResidue hn hk hm
      G hG_int hord hYm hSep W
  | swap G _ ih =>
    let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 1, MvPolynomial.X 0]
    let Gs : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ G
    have hdiv : MvPolynomial.bind₁ ψ G * 1 = Gs ^ 1 := by rw [mul_one, pow_one]
    let Ws : Fin mw → Wn p n (Localization.Away Gs) :=
      fun i => wnMap p n (mvPolyLocPullback ψ G Gs 1 1 hdiv) (W i)
    have hres := ih Ws
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hres
    have hev : ∀ u w : L, MvPolynomial.eval ![u, w] Gs = MvPolynomial.eval ![w, u] G := fun u w => by
      dsimp only [Gs]; change MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (MvPolynomial.bind₁ ψ G) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      exact congrArg (fun q => MvPolynomial.eval q G) (by funext j; fin_cases j <;> simp [ψ])
    have hW_ev : ∀ (u w : L) (h1 : MvPolynomial.eval ![u, w] Gs ≠ 0) (h2 : MvPolynomial.eval ![w, u] G ≠ 0) (i : Fin mw),
        mvPolyLocWnEval p (Ws i) h1 = mvPolyLocWnEval p (W i) h2 := fun u w h1 h2 i => by
      have hfn : (fun j : Fin 2 => MvPolynomial.eval ![u, w] (ψ j)) = ![w, u] := by
        funext j; fin_cases j <;> simp [ψ]
      ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [Ws]; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback ψ G Gs 1 1 hdiv ![u, w] h1 (by rwa [hfn])]
      have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
          q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
        rintro q₁ _ h₁ h₂ rfl; rfl
      exact hcg _ _ _ _ hfn
    constructor
    · rintro ⟨u, w, hu, hw, h1, hsol⟩
      have h2 : MvPolynomial.eval ![w, u] G ≠ 0 := by rwa [← hev u w]
      exact ⟨w, u, hw, hu, h2, fun i => by rw [← hW_ev u w h1 h2 i]; exact hsol i⟩
    · rintro ⟨x, y, hx, hy, h2, hsol⟩
      have h1 : MvPolynomial.eval ![y, x] Gs ≠ 0 := by rwa [hev y x]
      exact ⟨y, x, hy, hx, h1, fun i => by rw [hW_ev y x h1 h2 i]; exact hsol i⟩
  | rescale G c hc _ ih =>
    let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hbind_id : MvPolynomial.bind₁ ψ G = G := by
      have hψ : ψ = MvPolynomial.X := by funext j; fin_cases j <;> rfl
      rw [hψ, MvPolynomial.bind₁_X_left]; rfl
    have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C c = (MvPolynomial.C c * G) ^ 1 := by
      rw [hbind_id, pow_one, mul_comm]
    let W' : Fin mw → Wn p n (Localization.Away (MvPolynomial.C c * G)) :=
      fun i => wnMap p n (mvPolyLocPullback ψ G (MvPolynomial.C c * G) (MvPolynomial.C c) 1 hdiv) (W i)
    have hres := ih W'
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hres
    have hW_ev : ∀ (x y : L) (h1 : MvPolynomial.eval ![x, y] (MvPolynomial.C c * G) ≠ 0)
        (h2 : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin mw),
        mvPolyLocWnEval p (W' i) h1 = mvPolyLocWnEval p (W i) h2 := fun x y h1 h2 i => by
      have hfn : (fun j : Fin 2 => MvPolynomial.eval ![x, y] (ψ j)) = ![x, y] := by
        funext j; fin_cases j <;> simp [ψ]
      ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W']; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback ψ G (MvPolynomial.C c * G) (MvPolynomial.C c) 1 hdiv ![x, y] h1 (by rwa [hfn])]
      have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
          q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
        rintro q₁ _ h₁ h₂ rfl; rfl
      exact hcg _ _ _ _ hfn
    constructor
    · rintro ⟨x, y, hx, hy, h1, hsol⟩
      have h2 : MvPolynomial.eval ![x, y] G ≠ 0 := fun h0 => h1 (by rw [map_mul, h0, mul_zero])
      exact ⟨x, y, hx, hy, h2, fun i => by rw [← hW_ev x y h1 h2 i]; exact hsol i⟩
    · rintro ⟨x, y, hx, hy, h2, hsol⟩
      have h1 : MvPolynomial.eval ![x, y] (MvPolynomial.C c * G) ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_C]; exact mul_ne_zero hc h2
      exact ⟨x, y, hx, hy, h1, fun i => by rw [hW_ev x y h1 h2 i]; exact hsol i⟩
  | pow_root G H e he hpow _ ih =>
    let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hbind_id : MvPolynomial.bind₁ ψ G = G := by
      have hψ : ψ = MvPolynomial.X := by funext j; fin_cases j <;> rfl
      rw [hψ, MvPolynomial.bind₁_X_left]; rfl
    have hdiv : MvPolynomial.bind₁ ψ G * 1 = H ^ e := by rw [hbind_id, mul_one, hpow]
    let W' : Fin mw → Wn p n (Localization.Away H) :=
      fun i => wnMap p n (mvPolyLocPullback ψ G H 1 e hdiv) (W i)
    have hres := ih W'
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hres
    have hW_ev : ∀ (x y : L) (h1 : MvPolynomial.eval ![x, y] H ≠ 0)
        (h2 : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin mw),
        mvPolyLocWnEval p (W' i) h1 = mvPolyLocWnEval p (W i) h2 := fun x y h1 h2 i => by
      have hfn : (fun j : Fin 2 => MvPolynomial.eval ![x, y] (ψ j)) = ![x, y] := by
        funext j; fin_cases j <;> simp [ψ]
      ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W']; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback ψ G H 1 e hdiv ![x, y] h1 (by rwa [hfn])]
      have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
          q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
        rintro q₁ _ h₁ h₂ rfl; rfl
      exact hcg _ _ _ _ hfn
    constructor
    · rintro ⟨x, y, hx, hy, h1, hsol⟩
      have h2 : MvPolynomial.eval ![x, y] G ≠ 0 := by rw [hpow, map_pow]; exact pow_ne_zero e h1
      exact ⟨x, y, hx, hy, h2, fun i => by rw [← hW_ev x y h1 h2 i]; exact hsol i⟩
    · rintro ⟨x, y, hx, hy, h2, hsol⟩
      have h1 : MvPolynomial.eval ![x, y] H ≠ 0 := fun h0 =>
        h2 (by rw [hpow, map_pow, h0, zero_pow (by omega)])
      exact ⟨x, y, hx, hy, h1, fun i => by rw [hW_ev x y h1 h2 i]; exact hsol i⟩
  | gl2_change G m11 m12 m21 m22 hm_int hdet _ ih =>
    let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.C m11 * MvPolynomial.X 0 + MvPolynomial.C m12 * MvPolynomial.X 1,
        MvPolynomial.C m21 * MvPolynomial.X 0 + MvPolynomial.C m22 * MvPolynomial.X 1]
    let G' : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ G
    have hdiv : MvPolynomial.bind₁ ψ G * 1 = G' ^ 1 := by rw [mul_one, pow_one]
    let W' : Fin mw → Wn p n (Localization.Away G') :=
      fun i => wnMap p n (mvPolyLocPullback ψ G G' 1 1 hdiv) (W i)
    have hres := ih W'
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hres
    let detM : L := m11 * m22 - m12 * m21
    have hdet_inv_ge : HasValGe v detM⁻¹ 0 := Or.inr (by rw [BoundedASOverR1.addVal_inv v hdet.1, hdet.2]; linarith)
    have hev : ∀ u w : L, MvPolynomial.eval ![u, w] G' =
        MvPolynomial.eval ![m11 * u + m12 * w, m21 * u + m22 * w] G := fun u w => by
      dsimp only [G']; change MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (MvPolynomial.bind₁ ψ G) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      exact congrArg (fun q => MvPolynomial.eval q G) (by funext j; fin_cases j <;> simp [ψ])
    have hW_ev : ∀ (u w : L) (h1 : MvPolynomial.eval ![u, w] G' ≠ 0)
        (h2 : MvPolynomial.eval ![m11 * u + m12 * w, m21 * u + m22 * w] G ≠ 0) (i : Fin mw),
        mvPolyLocWnEval p (W' i) h1 = mvPolyLocWnEval p (W i) h2 := fun u w h1 h2 i => by
      have hfn : (fun j : Fin 2 => MvPolynomial.eval ![u, w] (ψ j)) = ![m11 * u + m12 * w, m21 * u + m22 * w] := by
        funext j; fin_cases j <;> simp [ψ]
      ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W']; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback ψ G G' 1 1 hdiv ![u, w] h1 (by rwa [hfn])]
      have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
          q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
        rintro q₁ _ h₁ h₂ rfl; rfl
      exact hcg _ _ _ _ hfn
    constructor
    · rintro ⟨u, w, hu, hw, h1, hsol⟩
      have hx : HasValGt v (m11 * u + m12 * w) 0 := hasValGt_add v
        (by have := hasValGt_mul_of_ge_gt v hm_int.1 hu; rwa [zero_add] at this)
        (by have := hasValGt_mul_of_ge_gt v hm_int.2.1 hw; rwa [zero_add] at this)
      have hy : HasValGt v (m21 * u + m22 * w) 0 := hasValGt_add v
        (by have := hasValGt_mul_of_ge_gt v hm_int.2.2.1 hu; rwa [zero_add] at this)
        (by have := hasValGt_mul_of_ge_gt v hm_int.2.2.2 hw; rwa [zero_add] at this)
      have h2 : MvPolynomial.eval ![m11 * u + m12 * w, m21 * u + m22 * w] G ≠ 0 := by rwa [← hev u w]
      exact ⟨m11 * u + m12 * w, m21 * u + m22 * w, hx, hy, h2, fun i => by rw [← hW_ev u w h1 h2 i]; exact hsol i⟩
    · rintro ⟨x, y, hx, hy, h2, hsol⟩
      let u : L := (m22 * x - m12 * y) * detM⁻¹
      let w : L := (-m21 * x + m11 * y) * detM⁻¹
      have hu_num : HasValGt v (m22 * x - m12 * y) 0 := by
        rw [sub_eq_add_neg]; refine hasValGt_add v
          (by have := hasValGt_mul_of_ge_gt v hm_int.2.2.2 hx; rwa [zero_add] at this)
          (hasValGt_neg v (by have := hasValGt_mul_of_ge_gt v hm_int.2.1 hy; rwa [zero_add] at this))
      have hw_num : HasValGt v (-m21 * x + m11 * y) 0 := hasValGt_add v
        (by have := hasValGt_mul_of_ge_gt v (CoupledAS.hasValGe_neg v hm_int.2.2.1) hx; rwa [zero_add] at this)
        (by have := hasValGt_mul_of_ge_gt v hm_int.1 hy; rwa [zero_add] at this)
      have hu : HasValGt v u 0 := by
        dsimp only [u]; rw [mul_comm]; have := hasValGt_mul_of_ge_gt v hdet_inv_ge hu_num; rwa [zero_add] at this
      have hw : HasValGt v w 0 := by
        dsimp only [w]; rw [mul_comm]; have := hasValGt_mul_of_ge_gt v hdet_inv_ge hw_num; rwa [zero_add] at this
      have hinv1 : m11 * u + m12 * w = x := by
        have hr : m11 * u + m12 * w = (detM * detM⁻¹) * x := by dsimp only [u, w, detM]; ring
        rw [hr, mul_inv_cancel₀ hdet.1, one_mul]
      have hinv2 : m21 * u + m22 * w = y := by
        have hr : m21 * u + m22 * w = (detM * detM⁻¹) * y := by dsimp only [u, w, detM]; ring
        rw [hr, mul_inv_cancel₀ hdet.1, one_mul]
      have hpt : ![m11 * u + m12 * w, m21 * u + m22 * w] = ![x, y] := by rw [hinv1, hinv2]
      have h2' : MvPolynomial.eval ![m11 * u + m12 * w, m21 * u + m22 * w] G ≠ 0 := by rwa [hpt]
      have h1 : MvPolynomial.eval ![u, w] G' ≠ 0 := by rw [hev u w]; exact h2'
      refine ⟨u, w, hu, hw, h1, fun i => ?_⟩
      rw [hW_ev u w h1 h2' i, mvPolyLocWnEval_congr p (W i) h2' h2 hpt]; exact hsol i
  | shift_mL G a b ha hb _ ih =>
    let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.C a + MvPolynomial.X 0, MvPolynomial.C b + MvPolynomial.X 1]
    let G' : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ G
    have hdiv : MvPolynomial.bind₁ ψ G * 1 = G' ^ 1 := by rw [mul_one, pow_one]
    let W' : Fin mw → Wn p n (Localization.Away G') :=
      fun i => wnMap p n (mvPolyLocPullback ψ G G' 1 1 hdiv) (W i)
    have hres := ih W'
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hres
    have hev : ∀ u w : L, MvPolynomial.eval ![u, w] G' = MvPolynomial.eval ![a + u, b + w] G := fun u w => by
      dsimp only [G']; change MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (MvPolynomial.bind₁ ψ G) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      exact congrArg (fun q => MvPolynomial.eval q G) (by funext j; fin_cases j <;> simp [ψ])
    have hW_ev : ∀ (u w : L) (h1 : MvPolynomial.eval ![u, w] G' ≠ 0)
        (h2 : MvPolynomial.eval ![a + u, b + w] G ≠ 0) (i : Fin mw),
        mvPolyLocWnEval p (W' i) h1 = mvPolyLocWnEval p (W i) h2 := fun u w h1 h2 i => by
      have hfn : (fun j : Fin 2 => MvPolynomial.eval ![u, w] (ψ j)) = ![a + u, b + w] := by
        funext j; fin_cases j <;> simp [ψ]
      ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W']; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback ψ G G' 1 1 hdiv ![u, w] h1 (by rwa [hfn])]
      have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
          q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
        rintro q₁ _ h₁ h₂ rfl; rfl
      exact hcg _ _ _ _ hfn
    constructor
    · rintro ⟨u, w, hu, hw, h1, hsol⟩
      have h2 : MvPolynomial.eval ![a + u, b + w] G ≠ 0 := by rwa [← hev u w]
      exact ⟨a + u, b + w, hasValGt_add v ha hu, hasValGt_add v hb hw, h2,
        fun i => by rw [← hW_ev u w h1 h2 i]; exact hsol i⟩
    · rintro ⟨x, y, hx, hy, h2, hsol⟩
      have hu : HasValGt v (x - a) 0 := by
        rw [sub_eq_add_neg]; exact hasValGt_add v hx (hasValGt_neg v ha)
      have hw : HasValGt v (y - b) 0 := by
        rw [sub_eq_add_neg]; exact hasValGt_add v hy (hasValGt_neg v hb)
      have hpt : ![a + (x - a), b + (y - b)] = ![x, y] := by simp
      have h2' : MvPolynomial.eval ![a + (x - a), b + (y - b)] G ≠ 0 := by rwa [hpt]
      have h1 : MvPolynomial.eval ![x - a, y - b] G' ≠ 0 := by rw [hev (x - a) (y - b)]; exact h2'
      refine ⟨x - a, y - b, hu, hw, h1, fun i => ?_⟩
      rw [hW_ev (x - a) (y - b) h1 h2' i, mvPolyLocWnEval_congr p (W i) h2' h2 hpt]; exact hsol i
  | point_blowup G a b G1 G2 hchart1 hchart2 _ _ ih1 ih2 =>
    obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
    -- Origin stratum `(x, y) = (0, 0)` (empty or singleton!)
    have h00 : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (hG0 : MvPolynomial.eval ![(0 : L), 0] G ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG0) (ξ i) := by
      by_cases hG0 : MvPolynomial.eval ![(0 : L), 0] G = 0
      · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
        constructor
        · intro h; exact False.elim h
        · rintro ⟨h, _⟩; exact h hG0
      · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
          (isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) hG0))
        exact ⟨fun h => ⟨hG0, h⟩, fun ⟨_, h⟩ => h⟩
    -- Chart 1 union over `r ∈ R`: `(u, t') ∈ 𝔪_L² ↦ (u, u * (r + t'))`
    have hC1 : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ r ∈ R,
          let ψ1r : Fin 2 → MvPolynomial (Fin 2) L :=
            ![MvPolynomial.X 0, MvPolynomial.X 0 * (MvPolynomial.C r + MvPolynomial.X 1)]
          let G1r : MvPolynomial (Fin 2) L :=
            MvPolynomial.X (0 : Fin 2) *
              MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1
          let hdiv1r : MvPolynomial.bind₁ ψ1r G *
              (MvPolynomial.X 0 * MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1 ^ a) =
              G1r ^ (a + 1) := by
            have hcomp : MvPolynomial.bind₁ ψ1r G =
                MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
                  (MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] G) := by
              rw [MvPolynomial.bind₁_bind₁]
              congr 1; congr 1; funext j; fin_cases j <;> simp [ψ1r]
            rw [hcomp, hchart1, map_mul, map_pow, MvPolynomial.bind₁_X_right]
            simp only [Matrix.cons_val_zero]; dsimp only [G1r]; ring
          let W1r : Fin mw → Wn p n (Localization.Away G1r) :=
            fun i => wnMap p n (mvPolyLocPullback ψ1r G G1r _ (a + 1) hdiv1r) (W i)
          ∃ (u t' : L) (_ : HasValGt v u 0) (_ : HasValGt v t' 0) (h1 : MvPolynomial.eval ![u, t'] G1r ≠ 0),
            ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W1r i) h1) (ξ i) := by
      refine isFiniteUnionAffineCosetsWn_biUnion p R _ fun r hr => ?_
      exact ih1 r (hR_int r hr) _
    -- Chart 2: `(s, w) ∈ 𝔪_L² ↦ (s * w, w)`
    let ψ2 : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
    let G2' : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) * G2
    have hdiv2 : MvPolynomial.bind₁ ψ2 G * (MvPolynomial.X 1 * G2 ^ b) = G2' ^ (b + 1) := by
      rw [hchart2]; dsimp only [G2']; ring
    let W2 : Fin mw → Wn p n (Localization.Away G2') :=
      fun i => wnMap p n (mvPolyLocPullback ψ2 G G2' (MvPolynomial.X 1 * G2 ^ b) (b + 1) hdiv2) (W i)
    have hC2 := ih2 W2
    -- Combine origin + Chart 1 + Chart 2:
    have hall := isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p h00 hC1) hC2
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
    constructor
    · rintro ((⟨hG0, hsol⟩ | ⟨r, hr, u, t', hu, ht', h1, hsol⟩) | ⟨s, w, hs, hw, h2, hsol⟩)
      · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, hG0, hsol⟩
      · -- Chart 1 -> `(u, u * (r + t')) ∈ 𝔪_L²`
        let ψ1r : Fin 2 → MvPolynomial (Fin 2) L :=
          ![MvPolynomial.X 0, MvPolynomial.X 0 * (MvPolynomial.C r + MvPolynomial.X 1)]
        let G1r : MvPolynomial (Fin 2) L :=
          MvPolynomial.X (0 : Fin 2) *
            MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1
        have hcomp1 : MvPolynomial.bind₁ ψ1r G =
            MvPolynomial.X 0 ^ a * MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1 := by
          have hc : MvPolynomial.bind₁ ψ1r G =
              MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
                (MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] G) := by
            rw [MvPolynomial.bind₁_bind₁]; congr 1; congr 1; funext j; fin_cases j <;> simp [ψ1r]
          rw [hc, hchart1, map_mul, map_pow, MvPolynomial.bind₁_X_right]; simp
        have hfn1 : (fun j : Fin 2 => MvPolynomial.eval ![u, t'] (ψ1r j)) = ![u, u * (r + t')] := by
          funext j; fin_cases j <;> simp [ψ1r]
        have hu_ne : u ≠ 0 := fun h0 => h1 (by rw [map_mul, MvPolynomial.eval_X]; simp [h0])
        have hG1_ne : MvPolynomial.eval ![u, t']
            (MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1) ≠ 0 := fun h0 =>
          h1 (by rw [map_mul, h0, mul_zero])
        have hG : MvPolynomial.eval ![u, u * (r + t')] G ≠ 0 := by
          have hev : MvPolynomial.eval ![u, u * (r + t')] G = MvPolynomial.eval ![u, t'] (MvPolynomial.bind₁ ψ1r G) := by
            change _ = MvPolynomial.eval₂Hom (RingHom.id L) ![u, t'] (MvPolynomial.bind₁ ψ1r G)
            rw [MvPolynomial.eval₂Hom_bind₁]; exact congrArg (fun q => MvPolynomial.eval q G) hfn1.symm
          rw [hev, hcomp1, map_mul, map_pow, MvPolynomial.eval_X]
          exact mul_ne_zero (pow_ne_zero a hu_ne) hG1_ne
        have hy_gt : HasValGt v (u * (r + t')) 0 := by
          rw [mul_comm]
          have hrt_ge : HasValGe v (r + t') 0 := CoupledAS.hasValGe_add v (hR_int r hr) (hasValGt_imp_hasValGe v ht')
          have := hasValGt_mul_of_ge_gt v hrt_ge hu; rwa [zero_add] at this
        refine ⟨u, u * (r + t'), hu, hy_gt, hG, fun i => ?_⟩
        have hdiv1r : MvPolynomial.bind₁ ψ1r G *
            (MvPolynomial.X 0 * MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1 ^ a) =
            G1r ^ (a + 1) := by rw [hcomp1]; dsimp only [G1r]; ring
        have hW_ev : mvPolyLocWnEval p (wnMap p n (mvPolyLocPullback ψ1r G G1r _ (a + 1) hdiv1r) (W i)) h1 =
            mvPolyLocWnEval p (W i) hG := by
          ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap]
          rw [mvPolyLocEvalHom_pullback ψ1r G G1r _ (a + 1) hdiv1r ![u, t'] h1 (by rwa [hfn1])]
          have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
              q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
            rintro q₁ _ h₁ h₂ rfl; rfl
          exact hcg _ _ _ _ hfn1
        rw [← hW_ev]; exact hsol i
      · -- Chart 2 -> `(s * w, w) ∈ 𝔪_L²`
        have hfn2 : (fun j : Fin 2 => MvPolynomial.eval ![s, w] (ψ2 j)) = ![s * w, w] := by
          funext j; fin_cases j <;> simp [ψ2]
        have hw_ne : w ≠ 0 := fun h0 => h2 (by rw [map_mul, MvPolynomial.eval_X]; simp [h0])
        have hG2_ne : MvPolynomial.eval ![s, w] G2 ≠ 0 := fun h0 =>
          h2 (by rw [map_mul, h0, mul_zero])
        have hG : MvPolynomial.eval ![s * w, w] G ≠ 0 := by
          have hev : MvPolynomial.eval ![s * w, w] G = MvPolynomial.eval ![s, w] (MvPolynomial.bind₁ ψ2 G) := by
            change _ = MvPolynomial.eval₂Hom (RingHom.id L) ![s, w] (MvPolynomial.bind₁ ψ2 G)
            rw [MvPolynomial.eval₂Hom_bind₁]; exact congrArg (fun q => MvPolynomial.eval q G) hfn2.symm
          rw [hev, hchart2, map_mul, map_pow, MvPolynomial.eval_X]
          exact mul_ne_zero (pow_ne_zero b hw_ne) hG2_ne
        have hx_gt : HasValGt v (s * w) 0 := by
          have := hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hs) hw; rwa [zero_add] at this
        refine ⟨s * w, w, hx_gt, hw, hG, fun i => ?_⟩
        have hW_ev : mvPolyLocWnEval p (W2 i) h2 = mvPolyLocWnEval p (W i) hG := by
          ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W2]; rw [coeff_wnMap]
          rw [mvPolyLocEvalHom_pullback ψ2 G G2' _ (b + 1) hdiv2 ![s, w] h2 (by rwa [hfn2])]
          have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
              q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
            rintro q₁ _ h₁ h₂ rfl; rfl
          exact hcg _ _ _ _ hfn2
        rw [← hW_ev]; exact hsol i
    · rintro ⟨x, y, hx, hy, hG, hsol⟩
      by_cases hxy0 : x = 0 ∧ y = 0
      · left; left
        have hpt : ![x, y] = ![(0 : L), 0] := by rw [hxy0.1, hxy0.2]
        have hG0 : MvPolynomial.eval ![(0 : L), 0] G ≠ 0 := by rwa [← hpt]
        exact ⟨hG0, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG0 hpt]; exact hsol i⟩
      · by_cases hC1_case : x ≠ 0 ∧ (y = 0 ∨ addVal v x ≤ addVal v y)
        · -- Chart 1: `u = x`, `t = y * x⁻¹ ∈ 𝒪_L`
          left; right
          have ht_ge : HasValGe v (y * x⁻¹) 0 := by
            rcases hC1_case.2 with hy0 | hle
            · rw [hy0, zero_mul]; exact Or.inl rfl
            · by_cases hy0 : y = 0
              · rw [hy0, zero_mul]; exact Or.inl rfl
              · right; rw [addVal_mul v hy0 (inv_ne_zero hC1_case.1), BoundedASOverR1.addVal_inv v hC1_case.1]; linarith
          obtain ⟨r, hr, htr⟩ := hR_cov (y * x⁻¹) ht_ge
          let ψ1r : Fin 2 → MvPolynomial (Fin 2) L :=
            ![MvPolynomial.X 0, MvPolynomial.X 0 * (MvPolynomial.C r + MvPolynomial.X 1)]
          let G1r : MvPolynomial (Fin 2) L :=
            MvPolynomial.X (0 : Fin 2) *
              MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1
          have hcomp1 : MvPolynomial.bind₁ ψ1r G =
              MvPolynomial.X 0 ^ a * MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1 := by
            have hc : MvPolynomial.bind₁ ψ1r G =
                MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
                  (MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] G) := by
              rw [MvPolynomial.bind₁_bind₁]; congr 1; congr 1; funext j; fin_cases j <;> simp [ψ1r]
            rw [hc, hchart1, map_mul, map_pow, MvPolynomial.bind₁_X_right]; simp
          have hfn1 : (fun j : Fin 2 => MvPolynomial.eval ![x, y * x⁻¹ - r] (ψ1r j)) = ![x, y] := by
            funext j; fin_cases j
            · simp [ψ1r]
            · simp only [ψ1r, Fin.mk_one, Matrix.cons_val_one, map_mul, map_add,
                MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero]
              rw [add_sub_cancel, mul_comm x, mul_assoc, inv_mul_cancel₀ hC1_case.1, mul_one]
          have hG1_ne : MvPolynomial.eval ![x, y * x⁻¹ - r] G1r ≠ 0 := by
            have hev : MvPolynomial.eval ![x, y * x⁻¹ - r] (MvPolynomial.bind₁ ψ1r G) = MvPolynomial.eval ![x, y] G := by
              change MvPolynomial.eval₂Hom (RingHom.id L) ![x, y * x⁻¹ - r] (MvPolynomial.bind₁ ψ1r G) = _
              rw [MvPolynomial.eval₂Hom_bind₁]; exact congrArg (fun q => MvPolynomial.eval q G) hfn1
            have hprod_ne : MvPolynomial.eval ![x, y * x⁻¹ - r] (MvPolynomial.X 0 ^ a *
                MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1) ≠ 0 := by
              rw [← hcomp1, hev]; exact hG
            rw [map_mul] at hprod_ne
            dsimp only [G1r]; rw [map_mul, MvPolynomial.eval_X]
            exact mul_ne_zero hC1_case.1 (right_ne_zero_of_mul hprod_ne)
          refine ⟨r, hr, x, y * x⁻¹ - r, hx, htr, hG1_ne, fun i => ?_⟩
          have hdiv1r : MvPolynomial.bind₁ ψ1r G *
              (MvPolynomial.X 0 * MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1] G1 ^ a) =
              G1r ^ (a + 1) := by rw [hcomp1]; dsimp only [G1r]; ring
          have hW_ev : mvPolyLocWnEval p (wnMap p n (mvPolyLocPullback ψ1r G G1r _ (a + 1) hdiv1r) (W i)) hG1_ne =
              mvPolyLocWnEval p (W i) hG := by
            ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval, coeff_wnMap]
            rw [mvPolyLocEvalHom_pullback ψ1r G G1r _ (a + 1) hdiv1r ![x, y * x⁻¹ - r] hG1_ne (by rwa [hfn1])]
            have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
                q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
              rintro q₁ _ h₁ h₂ rfl; rfl
            exact hcg _ _ _ _ hfn1
          rw [hW_ev]; exact hsol i
        · -- Chart 2: `s = x * y⁻¹ ∈ 𝔪_L`, `w = y ∈ 𝔪_L \ {0}`
          right
          have hy_ne : y ≠ 0 := by
            intro hy0; by_cases hx0 : x = 0
            · exact hxy0 ⟨hx0, hy0⟩
            · exact hC1_case ⟨hx0, Or.inl hy0⟩
          have hs_gt : HasValGt v (x * y⁻¹) 0 := by
            by_cases hx0 : x = 0
            · rw [hx0, zero_mul]; exact Or.inl rfl
            · right; rw [addVal_mul v hx0 (inv_ne_zero hy_ne), BoundedASOverR1.addVal_inv v hy_ne]
              have hlt : addVal v y < addVal v x := by
                by_contra hle; exact hC1_case ⟨hx0, Or.inr (not_lt.mp hle)⟩
              linarith
          have hfn2 : (fun j : Fin 2 => MvPolynomial.eval ![x * y⁻¹, y] (ψ2 j)) = ![x, y] := by
            funext j; fin_cases j
            · simp [ψ2, mul_assoc, inv_mul_cancel₀ hy_ne]
            · simp [ψ2]
          have hG2_ne : MvPolynomial.eval ![x * y⁻¹, y] G2' ≠ 0 := by
            have hev : MvPolynomial.eval ![x * y⁻¹, y] (MvPolynomial.bind₁ ψ2 G) = MvPolynomial.eval ![x, y] G := by
              change MvPolynomial.eval₂Hom (RingHom.id L) ![x * y⁻¹, y] (MvPolynomial.bind₁ ψ2 G) = _
              rw [MvPolynomial.eval₂Hom_bind₁]; exact congrArg (fun q => MvPolynomial.eval q G) hfn2
            have hprod_ne : MvPolynomial.eval ![x * y⁻¹, y] (MvPolynomial.X 1 ^ b * G2) ≠ 0 := by
              rw [← hchart2, hev]; exact hG
            rw [map_mul] at hprod_ne
            dsimp only [G2']; rw [map_mul, MvPolynomial.eval_X]
            exact mul_ne_zero hy_ne (right_ne_zero_of_mul hprod_ne)
          refine ⟨x * y⁻¹, y, hs_gt, hy, hG2_ne, fun i => ?_⟩
          have hW_ev : mvPolyLocWnEval p (W2 i) hG2_ne = mvPolyLocWnEval p (W i) hG := by
            ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W2]; rw [coeff_wnMap]
            rw [mvPolyLocEvalHom_pullback ψ2 G G2' _ (b + 1) hdiv2 ![x * y⁻¹, y] hG2_ne (by rwa [hfn2])]
            have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
                q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
              rintro q₁ _ h₁ h₂ rfl; rfl
            exact hcg _ _ _ _ hfn2
          rw [hW_ev]; exact hsol i

/-- **THEOREM 2C (Global Master Embedded Resolution Theorem on `L²` — ALL `p ≥ 2`, ALL `n ≥ 1`, ARBITRARY DEGREE `D`!):**
For ANY `G ∈ L[X, Y]` of total degree `≤ D` having a `HasFiniteNCResolution` at every residue point
of all 3 `ℙ²(𝒪_L)` charts, the GLOBAL all-length `W_n` image of ANY tuple
`W : Fin mw → Wn p n (Localization.Away G)` on `{(x, y) ∈ L² | G(x, y) ≠ 0}` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_finite_nc_resolution_global_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw D : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D)
    (hRes0 : ∀ r₁ r₂ : L, HasValGe v r₁ 0 → HasValGe v r₂ 0 →
      HasFiniteNCResolution v (MvPolynomial.bind₁
        ![MvPolynomial.C r₁ + MvPolynomial.X 0, MvPolynomial.C r₂ + MvPolynomial.X 1] G))
    (hRes1 : ∀ r : L, HasValGe v r 0 →
      HasFiniteNCResolution v (MvPolynomial.bind₁
        ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
        (MvPolynomial.X (0 : Fin 2) * projChart1 D G)))
    (hRes2 : HasFiniteNCResolution v (MvPolynomial.X (1 : Fin 2) * projChart2 D G))
    (W : Fin mw → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) :=
  rat2_global_of_projective_local_balls_Wn v p hFinResidue G hdeg W
    (fun r₁ r₂ hr₁ hr₂ => rat2_finite_nc_resolution_ball_Wn v p hHenselVal hHensel hNontriv hFinResidue hn
      (hRes0 r₁ r₂ hr₁ hr₂) _)
    (fun r hr => rat2_finite_nc_resolution_ball_Wn v p hHenselVal hHensel hNontriv hFinResidue hn
      (hRes1 r hr) _)
    (rat2_finite_nc_resolution_ball_Wn v p hHenselVal hHensel hNontriv hFinResidue hn hRes2 _)

/-! ### Part 2C: Concrete Arbitrary-Degree Smooth Projective Curves, Fermat Curves, & Wild-Char `A₂` Cusp Deformations -/

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvPoly2_shift_int (G : MvPolynomial (Fin 2) L) (hG_int : ∀ d, HasValGe v (G.coeff d) 0)
    (r₁ r₂ : L) (hr₁ : HasValGe v r₁ 0) (hr₂ : HasValGe v r₂ 0) :
    ∀ d, HasValGe v ((MvPolynomial.bind₁
      ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G).coeff d) 0 := by
  let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
    ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)]
  have hψ0_int : ∀ d, HasValGe v ((ψ 0).coeff d) 0 := fun d => by
    dsimp only [ψ]
    rw [Matrix.cons_val_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
    refine CoupledAS.hasValGe_add v ?_ ?_
    · split_ifs; exacts [hr₁, Or.inl rfl]
    · split_ifs; exacts [Or.inr (le_of_eq (addVal_one v).symm), Or.inl rfl]
  have hψ1_int : ∀ d, HasValGe v ((ψ 1).coeff d) 0 := fun d => by
    dsimp only [ψ]
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_C, MvPolynomial.coeff_X]
    refine CoupledAS.hasValGe_add v ?_ ?_
    · split_ifs; exacts [hr₂, Or.inl rfl]
    · split_ifs; exacts [Or.inr (le_of_eq (addVal_one v).symm), Or.inl rfl]
  intro m
  rw [G.as_sum, map_sum]
  have hsum : ∀ s : Finset (Fin 2 →₀ ℕ),
      HasValGe v ((∑ d ∈ s, MvPolynomial.bind₁ ψ (MvPolynomial.monomial d (G.coeff d))).coeff m) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.coeff_zero]; exact Or.inl rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      refine CoupledAS.hasValGe_add v ?_ ih
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right,
          Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two, map_mul, map_pow, map_pow,
          MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, MvPolynomial.coeff_C_mul]
      have hprod := mvPoly2_mul_int v _ _ (mvPoly2_pow_int v _ hψ0_int (a 0)) (mvPoly2_pow_int v _ hψ1_int (a 1)) m
      simpa [zero_add] using CoupledAS.hasValGe_mul v (hG_int a) hprod
  exact hsum G.support

/-- **THEOREM 2D (Smooth Projective Plane Curves of ARBITRARY Degree `D ≥ 1`, ALL `p ≥ 2`, ALL `n ≥ 1`!):**
For ANY integral polynomial `G ∈ 𝒪_L[X, Y]` of ARBITRARY total degree `D ≥ 1` whose projective
closure over the residue field is smooth and transverse to the line at infinity `Z = 0`, the global
all-length `W_n` image of ANY rational Witt tuple `W : Fin mw → Wn p n (Localization.Away G)` on ALL
of `{(x, y) ∈ L² | G(x, y) ≠ 0}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_projective_smooth_curve_global_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw D : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ d, HasValGe v (G.coeff d) 0)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D)
    (hSmooth0 : ∀ r₁ r₂ : L, HasValGe v r₁ 0 → HasValGe v r₂ 0 →
      HasValGt v (MvPolynomial.eval ![r₁, r₂] G) 0 →
      let Gs : MvPolynomial (Fin 2) L := MvPolynomial.bind₁
        ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G
      (Gs.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 1 1)) = 0) ∨
      (Gs.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 0 1)) = 0))
    (hTrans1 : ∀ r : L, HasValGe v r 0 →
      HasValGt v (MvPolynomial.eval ![0, r] (projChart1 D G)) 0 →
      let H1 : MvPolynomial (Fin 2) L := MvPolynomial.bind₁
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] (projChart1 D G)
      H1.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (H1.coeff (Finsupp.single 1 1)) = 0)
    (hTrans2 : HasValGt v (MvPolynomial.eval ![0, 0] (projChart2 D G)) 0 →
      (projChart2 D G).coeff (Finsupp.single 0 1) ≠ 0 ∧
      addVal v ((projChart2 D G).coeff (Finsupp.single 0 1)) = 0)
    (W : Fin mw → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  have h1_int : ∀ d, HasValGe v ((1 : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_one]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  have h1_0 : MvPolynomial.eval 0 (1 : MvPolynomial (Fin 2) L) ≠ 0 ∧
      addVal v (MvPolynomial.eval 0 (1 : MvPolynomial (Fin 2) L)) = 0 := by
    rw [map_one]; exact ⟨one_ne_zero, addVal_one v⟩
  refine rat2_finite_nc_resolution_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn G hdeg ?_ ?_ ?_ W
  · -- Chart 0: smooth or unit at every `(r₁, r₂) ∈ 𝒪_L²`
    intro r₁ r₂ hr₁ hr₂
    let Gs : MvPolynomial (Fin 2) L :=
      MvPolynomial.bind₁ ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G
    have hGs_int : ∀ d, HasValGe v (Gs.coeff d) 0 := mvPoly2_shift_int v G hG_int r₁ r₂ hr₁ hr₂
    have hGs_0 : MvPolynomial.eval 0 Gs = MvPolynomial.eval ![r₁, r₂] G := by
      dsimp only [Gs]; change MvPolynomial.eval₂Hom (RingHom.id L) 0 _ = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      exact congrArg (fun q => MvPolynomial.eval q G) (by funext j; fin_cases j <;> simp)
    by_cases hval : HasValGt v (MvPolynomial.eval ![r₁, r₂] G) 0
    · rcases hSmooth0 r₁ r₂ hr₁ hr₂ hval with hY | hX
      · change HasFiniteNCResolution v Gs
        have hrew : Gs = MvPolynomial.X (0 : Fin 2) ^ 0 * Gs ^ 1 * 1 := by ring
        rw [hrew]
        exact HasFiniteNCResolution.nc_axis_smooth_Y 0 1 Gs 1 hGs_int (by rwa [hGs_0]) hY h1_int h1_0
      · change HasFiniteNCResolution v Gs
        have hrew : Gs = MvPolynomial.X (1 : Fin 2) ^ 0 * Gs ^ 1 * 1 := by ring
        rw [hrew]
        exact HasFiniteNCResolution.nc_axis_smooth_X 0 1 Gs 1 hGs_int (by rwa [hGs_0]) hX h1_int h1_0
    · have hne : MvPolynomial.eval 0 Gs ≠ 0 := fun h0 => hval (by rw [← hGs_0, h0]; exact Or.inl rfl)
      have hge : 0 ≤ addVal v (MvPolynomial.eval 0 Gs) := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        exact (hGs_int 0).resolve_left (by rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero])
      have hle : addVal v (MvPolynomial.eval 0 Gs) ≤ 0 := by
        by_contra hgt; exact hval (Or.inr (by rw [← hGs_0]; exact not_le.mp hgt))
      exact HasFiniteNCResolution.unit Gs hGs_int ⟨hne, le_antisymm hle hge⟩
  · -- Chart 1: `X 0 * H1` where `H1` is unit or smooth in `Y` (transverse to `X 0 = 0`)
    intro r hr
    let P1 : MvPolynomial (Fin 2) L := projChart1 D G
    have hP1_int : ∀ d, HasValGe v (P1.coeff d) 0 := projChart1_int v D G hG_int
    let H1 : MvPolynomial (Fin 2) L :=
      MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] P1
    have hH1_eq : MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
        (MvPolynomial.X (0 : Fin 2) * P1) = MvPolynomial.X (0 : Fin 2) * H1 := by
      rw [map_mul, MvPolynomial.bind₁_X_right]; rfl
    rw [hH1_eq]
    have hH1_int : ∀ d, HasValGe v (H1.coeff d) 0 := by
      have hpsi : ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] =
          ![MvPolynomial.C (0 : L) + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] := by
        funext j; fin_cases j <;> simp
      dsimp only [H1]; rw [hpsi]
      exact mvPoly2_shift_int v P1 hP1_int 0 r (Or.inl rfl) hr
    have hH1_0 : MvPolynomial.eval 0 H1 = MvPolynomial.eval ![0, r] P1 := by
      dsimp only [H1]; change MvPolynomial.eval₂Hom (RingHom.id L) 0 _ = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      exact congrArg (fun q => MvPolynomial.eval q P1) (by funext j; fin_cases j <;> simp)
    by_cases hval : HasValGt v (MvPolynomial.eval ![0, r] P1) 0
    · have hrew : MvPolynomial.X (0 : Fin 2) * H1 = MvPolynomial.X (0 : Fin 2) ^ 1 * H1 ^ 1 * 1 := by ring
      rw [hrew]
      have hT1 : H1.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (H1.coeff (Finsupp.single 1 1)) = 0 :=
        hTrans1 r hr hval
      exact HasFiniteNCResolution.nc_axis_smooth_Y 1 1 H1 1 hH1_int (by rwa [hH1_0]) hT1 h1_int h1_0
    · have hne : MvPolynomial.eval 0 H1 ≠ 0 := fun h0 => hval (by rw [← hH1_0, h0]; exact Or.inl rfl)
      have hge : 0 ≤ addVal v (MvPolynomial.eval 0 H1) := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        exact (hH1_int 0).resolve_left (by rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero])
      have hle : addVal v (MvPolynomial.eval 0 H1) ≤ 0 := by
        by_contra hgt; exact hval (Or.inr (by rw [← hH1_0]; exact not_le.mp hgt))
      have hrew : MvPolynomial.X (0 : Fin 2) * H1 = MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 0 * H1 := by ring
      rw [hrew]
      exact HasFiniteNCResolution.nc_monomial 1 0 H1 hH1_int ⟨hne, le_antisymm hle hge⟩
  · -- Chart 2: `X 1 * P2` where `P2` is unit or smooth in `X` (transverse to `X 1 = 0`)
    let P2 : MvPolynomial (Fin 2) L := projChart2 D G
    have hP2_int : ∀ d, HasValGe v (P2.coeff d) 0 := projChart2_int v D G hG_int
    have hP2_0 : MvPolynomial.eval 0 P2 = MvPolynomial.eval ![0, 0] P2 :=
      congrArg (fun q => MvPolynomial.eval q P2) (by funext j; fin_cases j <;> simp)
    by_cases hval : HasValGt v (MvPolynomial.eval ![0, 0] P2) 0
    · have hrew : MvPolynomial.X (1 : Fin 2) * P2 = MvPolynomial.X (1 : Fin 2) ^ 1 * P2 ^ 1 * 1 := by ring
      rw [hrew]
      exact HasFiniteNCResolution.nc_axis_smooth_X 1 1 P2 1 hP2_int (by rwa [hP2_0])
        (hTrans2 hval) h1_int h1_0
    · have hne : MvPolynomial.eval 0 P2 ≠ 0 := fun h0 => hval (by rw [← hP2_0, h0]; exact Or.inl rfl)
      have hge : 0 ≤ addVal v (MvPolynomial.eval 0 P2) := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        exact (hP2_int 0).resolve_left (by rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero])
      have hle : addVal v (MvPolynomial.eval 0 P2) ≤ 0 := by
        by_contra hgt; exact hval (Or.inr (by rw [← hP2_0]; exact not_le.mp hgt))
      have hrew : MvPolynomial.X (1 : Fin 2) * P2 = MvPolynomial.X (0 : Fin 2) ^ 0 * MvPolynomial.X (1 : Fin 2) ^ 1 * P2 := by ring
      rw [hrew]
      exact HasFiniteNCResolution.nc_monomial 0 1 P2 hP2_int ⟨hne, le_antisymm hle hge⟩

/-- **COROLLARY 2E (ALL Fermat Curves `X^D + Y^D - c` of Arbitrary Degree `D ≥ 1`, `p ∤ D`, `c ∈ 𝒪_Lˣ`):**
For EVERY degree `D ≥ 1` coprime to `p` and EVERY unit `c ∈ 𝒪_Lˣ`, the Fermat curve `X^D + Y^D - c`
is globally smooth projective and transverse to `Z = 0`, so its all-length `W_n` image on ALL of
`{(x, y) ∈ L² | x^D + y^D ≠ c}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_fermat_curve_global_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hpD : ¬ (p ∣ D))
    {c : L} (hc : c ≠ 0 ∧ addVal v c = 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (0 : Fin 2) ^ D + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (0 : Fin 2) ^ D + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (0 : Fin 2) ^ D + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c
  have h1_ge : HasValGe v (1 : L) 0 := Or.inr (le_of_eq (addVal_one v).symm)
  have hc_ge : HasValGe v c 0 := Or.inr (le_of_eq hc.2.symm)
  -- `D` as an element of `L` is a valuation unit (`p ∤ D`)!
  have hDL_ne : (D : L) ≠ 0 := by
    intro h0; exact hpD ((CharP.cast_eq_zero_iff L p D).mp h0)
  have hDL_unit : (D : L) ≠ 0 ∧ addVal v (D : L) = 0 := by
    refine ⟨hDL_ne, ?_⟩
    have hnat_ge : ∀ m : ℕ, HasValGe v (m : L) 0 := fun m => by
      induction m with
      | zero => exact Or.inl (by simp)
      | succ m ih => rw [Nat.cast_succ]; exact CoupledAS.hasValGe_add v ih h1_ge
    have hge : 0 ≤ addVal v (D : L) := (hnat_ge D).resolve_left hDL_ne
    -- Every nonzero element of the prime subfield `𝔽_p` has valuation `0` since `x^(p-1) = 1`!
    have hpow : ((D : L)) ^ (p - 1) = 1 := by
      have hfp : (D : ZMod p) ≠ 0 := by
        intro h0; exact hpD ((ZMod.natCast_eq_zero_iff D p).mp h0)
      have h1 : ((D : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hfp
      have hmap := congrArg (ZMod.castHom (dvd_refl p) L) h1
      simpa using hmap
    have hmul : ((p - 1 : ℕ) : ℝ) * addVal v (D : L) = 0 := by
      have := addVal_pow v hDL_ne (p - 1)
      rw [hpow, addVal_one v] at this; linarith
    have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have hp2 := (Fact.out : Nat.Prime p).two_le
      exact_mod_cast (show 0 < p - 1 by omega)
    nlinarith
  have hG_coeff : ∀ d, G.coeff d =
      (if d = Finsupp.single 0 D then (1 : L) else 0) +
      (if d = Finsupp.single 1 D then (1 : L) else 0) -
      (if d = 0 then c else 0) := fun d => by
    dsimp only [G]
    rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X_pow,
        MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C]
    simp [eq_comm]
  have hG_int : ∀ d, HasValGe v (G.coeff d) 0 := fun d => by
    rw [hG_coeff d, sub_eq_add_neg]
    refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v ?_ ?_) (CoupledAS.hasValGe_neg v ?_)
    · split_ifs; exacts [h1_ge, Or.inl rfl]
    · split_ifs; exacts [h1_ge, Or.inl rfl]
    · split_ifs; exacts [hc_ge, Or.inl rfl]
  have hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D := fun d hd => by
    have hne : G.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [hG_coeff d] at hne
    by_cases h0 : d = Finsupp.single 0 D
    · simp [h0]
    · by_cases h1 : d = Finsupp.single 1 D
      · simp [h1]
      · by_cases h2 : d = 0
        · simp [h2]
        · exfalso; apply hne; simp [h0, h1, h2]
  -- Explicit formulas for `projChart1 D G` and `projChart2 D G`:
  have hd0_ne_d1 : Finsupp.single (0 : Fin 2) D ≠ Finsupp.single (1 : Fin 2) D := fun h => by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at h0; omega
  have hd0_ne_0 : Finsupp.single (0 : Fin 2) D ≠ 0 := fun h => by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at h0; omega
  have hd1_ne_0 : Finsupp.single (1 : Fin 2) D ≠ 0 := fun h => by
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at h1; omega
  have hsupp_G : G.support = {Finsupp.single (0 : Fin 2) D, Finsupp.single (1 : Fin 2) D, 0} := by
    ext d; simp only [MvPolynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [hG_coeff d]
    constructor
    · intro hne
      by_contra hnot; push Not at hnot
      apply hne; simp [hnot.1, hnot.2.1, hnot.2.2]
    · rintro (rfl | rfl | rfl)
      · simp [hd0_ne_d1, hd0_ne_0]
      · simp [hd0_ne_d1.symm, hd1_ne_0]
      · simp [hd0_ne_0.symm, hd1_ne_0.symm, hc.1]
  have hP1_eq : projChart1 D G = 1 + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ D := by
    rw [projChart1, hsupp_G]
    rw [Finset.sum_insert (by simp [hd0_ne_d1, hd0_ne_0]),
        Finset.sum_insert (by simp [hd1_ne_0]), Finset.sum_singleton]
    have hc1 : G.coeff (Finsupp.single 0 D) = 1 := by rw [hG_coeff]; simp [hd0_ne_d1, hd0_ne_0]
    have hc2 : G.coeff (Finsupp.single 1 D) = 1 := by rw [hG_coeff]; simp [hd0_ne_d1.symm, hd1_ne_0]
    have hc3 : G.coeff 0 = -c := by rw [hG_coeff]; simp [hd0_ne_0.symm, hd1_ne_0.symm]
    rw [hc1, hc2, hc3]
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Finsupp.coe_zero, Pi.zero_apply,
      Nat.sub_self, Nat.sub_zero, Finsupp.single_zero, add_zero, zero_add]
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1,
        MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
    simp only [Finsupp.prod_single_index, pow_zero, map_neg, MvPolynomial.C_1, one_mul, neg_mul]
    ring
  have hP2_eq : projChart2 D G = MvPolynomial.X (0 : Fin 2) ^ D + 1 - MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ D := by
    rw [projChart2, hsupp_G]
    rw [Finset.sum_insert (by simp [hd0_ne_d1, hd0_ne_0]),
        Finset.sum_insert (by simp [hd1_ne_0]), Finset.sum_singleton]
    have hc1 : G.coeff (Finsupp.single 0 D) = 1 := by rw [hG_coeff]; simp [hd0_ne_d1, hd0_ne_0]
    have hc2 : G.coeff (Finsupp.single 1 D) = 1 := by rw [hG_coeff]; simp [hd0_ne_d1.symm, hd1_ne_0]
    have hc3 : G.coeff 0 = -c := by rw [hG_coeff]; simp [hd0_ne_0.symm, hd1_ne_0.symm]
    rw [hc1, hc2, hc3]
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Finsupp.coe_zero, Pi.zero_apply,
      Nat.sub_self, Nat.sub_zero, Finsupp.single_zero, add_zero, zero_add]
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1,
        MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
    simp only [Finsupp.prod_single_index, pow_zero, map_neg, MvPolynomial.C_1, one_mul, neg_mul]
    ring
  -- Helper: `(C r + X j)^D` has linear coeff `(D : L) * r^(D-1)` at `single j 1` and `0` at `single j' 1` (`j' ≠ j`):
  have hlin_shift_pow : ∀ (j : Fin 2) (r : L),
      ((MvPolynomial.C r + MvPolynomial.X j) ^ D).coeff (Finsupp.single j 1) = (D : L) * r ^ (D - 1) ∧
      ∀ j' : Fin 2, j' ≠ j → ((MvPolynomial.C r + MvPolynomial.X j) ^ D).coeff (Finsupp.single j' 1) = 0 := by
    intro j r
    have hbinom : (MvPolynomial.C r + MvPolynomial.X j) ^ D =
        ∑ k ∈ Finset.range (D + 1), MvPolynomial.C ((D.choose k : L) * r ^ (D - k)) * MvPolynomial.X j ^ k := by
      rw [add_comm, add_pow]
      apply Finset.sum_congr rfl; intro k _
      rw [← map_pow, map_mul, map_natCast]; ring
    have hcoeff_single : ∀ (j' : Fin 2),
        ((MvPolynomial.C r + MvPolynomial.X j) ^ D).coeff (Finsupp.single j' 1) =
        ∑ k ∈ Finset.range (D + 1),
          ((D.choose k : L) * r ^ (D - k)) * (if Finsupp.single j' 1 = Finsupp.single j k then (1 : L) else 0) := by
      intro j'; rw [hbinom]
      have hsum : ∀ s : Finset ℕ,
          (∑ k ∈ s, MvPolynomial.C ((D.choose k : L) * r ^ (D - k)) * MvPolynomial.X j ^ k).coeff
            (Finsupp.single j' 1) =
          ∑ k ∈ s, ((D.choose k : L) * r ^ (D - k)) *
            (if Finsupp.single j' 1 = Finsupp.single j k then (1 : L) else 0) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [AddMonoidAlgebra.coeff_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
              MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
          simp [eq_comm]
      exact hsum (Finset.range (D + 1))
    constructor
    · rw [hcoeff_single j, Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right]
      · intro k _ hk1
        have hne : Finsupp.single j 1 ≠ Finsupp.single j k := fun h => hk1 (by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f j) h; simp at this; exact this.symm)
        simp [hne]
      · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
    · intro j' hj'
      rw [hcoeff_single j']; apply Finset.sum_eq_zero; intro k _
      have hne : Finsupp.single j' 1 ≠ Finsupp.single j k := fun h => by
        have hval := congrArg (fun f : Fin 2 →₀ ℕ => f j') h
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj'] at hval
        exact one_ne_zero hval
      simp [hne]
  refine rat2_projective_smooth_curve_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn G hG_int hdeg
    ?_ ?_ ?_ W
  · -- Chart 0 smoothness: if `r₁^D + r₂^D - c ∈ 𝔪_L`, then at least one of `r₁, r₂` is a unit!
    intro r₁ r₂ hr₁ hr₂ hval
    have hev : MvPolynomial.eval ![r₁, r₂] G = r₁ ^ D + r₂ ^ D - c := by
      dsimp only [G]; simp
    rw [hev] at hval
    have hGs_eq : MvPolynomial.bind₁ ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G =
        (MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2)) ^ D +
        (MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)) ^ D - MvPolynomial.C c := by
      dsimp only [G]; simp
    have hcoeffY : (MvPolynomial.bind₁ ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G).coeff
        (Finsupp.single 1 1) = (D : L) * r₂ ^ (D - 1) := by
      rw [hGs_eq, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C]
      have h0 := (hlin_shift_pow 0 r₁).2 1 (by decide)
      have h1 := (hlin_shift_pow 1 r₂).1
      erw [h0, h1]
      have hne0 : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := by intro h; have := congrArg (fun f => f 1) h; simp at this
      simp [hne0.symm]
    have hcoeffX : (MvPolynomial.bind₁ ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G).coeff
        (Finsupp.single 0 1) = (D : L) * r₁ ^ (D - 1) := by
      rw [hGs_eq, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C]
      have h0 := (hlin_shift_pow 0 r₁).1
      have h1 := (hlin_shift_pow 1 r₂).2 0 (by decide)
      erw [h0, h1]
      have hne0 : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := by intro h; have := congrArg (fun f => f 0) h; simp at this
      simp [hne0.symm]
    -- At least one of `r₁, r₂` is NOT in `𝔪_L` (else `r₁^D + r₂^D ∈ 𝔪_L`, contradicting `c ∈ 𝒪_Lˣ`)!
    have hnot_both : ¬ (HasValGt v r₁ 0 ∧ HasValGt v r₂ 0) := by
      rintro ⟨h1, h2⟩
      have hp1 : HasValGt v (r₁ ^ D) 0 := by
        by_cases hr1 : r₁ = 0
        · rw [hr1, zero_pow (by omega)]; exact Or.inl rfl
        · right; rw [addVal_pow v hr1 D]
          have hv1 : 0 < addVal v r₁ := h1.resolve_left hr1
          have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
          nlinarith
      have hp2 : HasValGt v (r₂ ^ D) 0 := by
        by_cases hr2 : r₂ = 0
        · rw [hr2, zero_pow (by omega)]; exact Or.inl rfl
        · right; rw [addVal_pow v hr2 D]
          have hv2 : 0 < addVal v r₂ := h2.resolve_left hr2
          have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
          nlinarith
      have hsum : HasValGt v (r₁ ^ D + r₂ ^ D) 0 := hasValGt_add v hp1 hp2
      have hc_gt : HasValGt v c 0 := by
        have hrew : c = (r₁ ^ D + r₂ ^ D) - (r₁ ^ D + r₂ ^ D - c) := by ring
        rw [hrew, sub_eq_add_neg]; exact hasValGt_add v hsum (hasValGt_neg v hval)
      have := hc_gt.resolve_left hc.1; linarith [hc.2]
    dsimp only
    by_cases hr₂_gt : HasValGt v r₂ 0
    · right
      have hr₁_ne : r₁ ≠ 0 := fun h0 => hnot_both ⟨Or.inl h0, hr₂_gt⟩
      have hr₁_val : addVal v r₁ = 0 := le_antisymm
        (by by_contra hlt; exact hnot_both ⟨Or.inr (not_le.mp hlt), hr₂_gt⟩)
        (hr₁.resolve_left hr₁_ne)
      rw [hcoeffX]
      refine ⟨mul_ne_zero hDL_unit.1 (pow_ne_zero _ hr₁_ne), ?_⟩
      rw [addVal_mul v hDL_unit.1 (pow_ne_zero _ hr₁_ne), hDL_unit.2, addVal_pow v hr₁_ne _, hr₁_val]; simp
    · left
      have hr₂_ne : r₂ ≠ 0 := fun h0 => hr₂_gt (Or.inl h0)
      have hr₂_val : addVal v r₂ = 0 := le_antisymm
        (by by_contra hlt; exact hr₂_gt (Or.inr (not_le.mp hlt)))
        (hr₂.resolve_left hr₂_ne)
      rw [hcoeffY]
      refine ⟨mul_ne_zero hDL_unit.1 (pow_ne_zero _ hr₂_ne), ?_⟩
      rw [addVal_mul v hDL_unit.1 (pow_ne_zero _ hr₂_ne), hDL_unit.2, addVal_pow v hr₂_ne _, hr₂_val]; simp
  · -- Chart 1 transversality at `Z = 0`: `1 + r^D ∈ 𝔪_L ⇒ r ∈ 𝒪_Lˣ ⇒ ∂_Y = D r^(D-1) ∈ 𝒪_Lˣ`!
    intro r hr hval
    rw [hP1_eq] at hval ⊢
    have hev : MvPolynomial.eval ![0, r]
        (1 + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ D) = 1 + r ^ D := by
      simp [zero_pow (show D ≠ 0 by omega)]
    rw [hev] at hval
    have hr_not_gt : ¬ HasValGt v r 0 := by
      intro hgt
      have hrp : HasValGt v (r ^ D) 0 := by
        by_cases hr0 : r = 0
        · rw [hr0, zero_pow (by omega)]; exact Or.inl rfl
        · right; rw [addVal_pow v hr0 D]
          have hv : 0 < addVal v r := hgt.resolve_left hr0
          have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
          nlinarith
      have h1_gt : HasValGt v (1 : L) 0 := by
        have hrew : (1 : L) = (1 + r ^ D) - r ^ D := by ring
        rw [hrew, sub_eq_add_neg]; exact hasValGt_add v hval (hasValGt_neg v hrp)
      have := h1_gt.resolve_left one_ne_zero; rw [addVal_one v] at this; linarith
    have hr_ne : r ≠ 0 := fun h0 => hr_not_gt (Or.inl h0)
    have hr_val : addVal v r = 0 := le_antisymm
      (by by_contra hlt; exact hr_not_gt (Or.inr (not_le.mp hlt)))
      (hr.resolve_left hr_ne)
    have hH1_eq : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)]
        (1 + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ D) =
        1 + (MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)) ^ D - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ D := by simp
    have hcoeffY : (MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)]
        (1 + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ D)).coeff
        (Finsupp.single 1 1) = (D : L) * r ^ (D - 1) := by
      rw [hH1_eq, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      have h1 := (hlin_shift_pow 1 r).1
      erw [h1]
      have hne0 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := fun h => by have := congrArg (fun f => f 1) h; simp at this
      have hneD : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) D := fun h => by
        have := congrArg (fun f => f 1) h; simp at this
      simp [hne0.symm, hneD.symm]
    dsimp only; rw [hcoeffY]
    refine ⟨mul_ne_zero hDL_unit.1 (pow_ne_zero _ hr_ne), ?_⟩
    rw [addVal_mul v hDL_unit.1 (pow_ne_zero _ hr_ne), hDL_unit.2, addVal_pow v hr_ne _, hr_val]; simp
  · -- Chart 2 at `(0, 0)`: `P2(0, 0) = 1 ∈ 𝒪_Lˣ`, so `hTrans2` is vacuously true!
    intro hval
    rw [hP2_eq] at hval
    have hev : MvPolynomial.eval ![0, 0]
        (MvPolynomial.X (0 : Fin 2) ^ D + 1 - MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ D) = 1 := by
      simp [zero_pow (show D ≠ 0 by omega)]
    rw [hev] at hval
    exfalso; have := hval.resolve_left one_ne_zero; rw [addVal_one v] at this; linarith

omit [Fact (Nat.Prime p)] [CharP L p] in
private lemma extract_blowup_X0 (P : MvPolynomial (Fin 2) L) (k : ℕ)
    (hP_int : ∀ d, HasValGe v (P.coeff d) 0)
    (hP_ord : ∀ d ∈ P.support, k ≤ d 0 + d 1) :
    ∃ Q : MvPolynomial (Fin 2) L,
      MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)] P =
        MvPolynomial.X (0 : Fin 2) ^ k * Q ∧
      (∀ d, HasValGe v (Q.coeff d) 0) ∧
      (∀ d ∈ Q.support, ∃ d' ∈ P.support, d 0 = d' 0 + d' 1 - k ∧ d 1 = d' 1) := by
  let Q : MvPolynomial (Fin 2) L :=
    ∑ d ∈ P.support, MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) (d 0 + d 1 - k) + Finsupp.single (1 : Fin 2) (d 1)) (P.coeff d)
  refine ⟨Q, ?_, ?_, ?_⟩
  · conv_lhs => rw [P.as_sum, map_sum]
    dsimp only [Q]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d hd
    have hk := hP_ord d hd
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two, map_mul, map_pow, map_pow,
        MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    have hpow : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (d 0) * MvPolynomial.X (0 : Fin 2) ^ (d 1) =
        MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (0 : Fin 2) ^ (d 0 + d 1 - k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) L) *
          (MvPolynomial.X (0 : Fin 2) ^ d 0 * (MvPolynomial.X (0 : Fin 2) ^ d 1 * MvPolynomial.X (1 : Fin 2) ^ d 1))
        = MvPolynomial.C (P.coeff d) *
          ((MvPolynomial.X (0 : Fin 2) ^ d 0 * MvPolynomial.X (0 : Fin 2) ^ d 1) * MvPolynomial.X (1 : Fin 2) ^ d 1) := by ring
      _ = MvPolynomial.C (P.coeff d) *
          ((MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (0 : Fin 2) ^ (d 0 + d 1 - k)) * MvPolynomial.X (1 : Fin 2) ^ d 1) := by
            rw [hpow]
      _ = MvPolynomial.X (0 : Fin 2) ^ k *
          (MvPolynomial.C (P.coeff d) * (MvPolynomial.X (0 : Fin 2) ^ (d 0 + d 1 - k) * MvPolynomial.X (1 : Fin 2) ^ d 1)) := by ring
  · intro m
    have hs : ∀ s : Finset (Fin 2 →₀ ℕ),
        HasValGe v ((∑ d ∈ s, MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (d 0 + d 1 - k) + Finsupp.single (1 : Fin 2) (d 1))
          (P.coeff d)).coeff m) 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.coeff_zero]; exact Or.inl rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        refine CoupledAS.hasValGe_add v ?_ ih
        rw [MvPolynomial.coeff_monomial]; split_ifs; exacts [hP_int a, Or.inl rfl]
    exact hs P.support
  · intro d hd
    have hne : Q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    by_contra hnone; push Not at hnone
    apply hne
    have hz : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ d' ∈ s, d 0 = d' 0 + d' 1 - k → d 1 ≠ d' 1) →
        (∑ d' ∈ s, MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (d' 0 + d' 1 - k) + Finsupp.single (1 : Fin 2) (d' 1))
          (P.coeff d')).coeff d = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp [AddMonoidAlgebra.coeff_zero]
      | insert a s ha ih =>
        intro hnot
        rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          ih (fun x hx => hnot x (Finset.mem_insert_of_mem hx)), add_zero, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
          exact hnot a (Finset.mem_insert_self a s) h0.symm h1.symm
        · rfl
    exact hz P.support hnone

omit [Fact (Nat.Prime p)] [CharP L p] in
private lemma extract_blowup_X1 (P : MvPolynomial (Fin 2) L) (k : ℕ)
    (hP_int : ∀ d, HasValGe v (P.coeff d) 0)
    (hP_ord : ∀ d ∈ P.support, k ≤ d 0 + d 1) :
    ∃ Q : MvPolynomial (Fin 2) L,
      MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2), MvPolynomial.X (1 : Fin 2)] P =
        MvPolynomial.X (1 : Fin 2) ^ k * Q ∧
      (∀ d, HasValGe v (Q.coeff d) 0) ∧
      (∀ d ∈ Q.support, ∃ d' ∈ P.support, d 0 = d' 0 ∧ d 1 = d' 0 + d' 1 - k) := by
  let Q : MvPolynomial (Fin 2) L :=
    ∑ d ∈ P.support, MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 0 + d 1 - k)) (P.coeff d)
  refine ⟨Q, ?_, ?_, ?_⟩
  · conv_lhs => rw [P.as_sum, map_sum]
    dsimp only [Q]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d hd
    have hk := hP_ord d hd
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two, map_mul, map_pow, map_pow,
        MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    have hpow : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1) =
        MvPolynomial.X (1 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ (d 0 + d 1 - k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) L) *
          ((MvPolynomial.X (0 : Fin 2) ^ d 0 * MvPolynomial.X (1 : Fin 2) ^ d 0) * MvPolynomial.X (1 : Fin 2) ^ d 1)
        = MvPolynomial.C (P.coeff d) *
          (MvPolynomial.X (0 : Fin 2) ^ d 0 * (MvPolynomial.X (1 : Fin 2) ^ d 0 * MvPolynomial.X (1 : Fin 2) ^ d 1)) := by ring
      _ = MvPolynomial.C (P.coeff d) *
          (MvPolynomial.X (0 : Fin 2) ^ d 0 * (MvPolynomial.X (1 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ (d 0 + d 1 - k))) := by
            rw [hpow]
      _ = MvPolynomial.X (1 : Fin 2) ^ k *
          (MvPolynomial.C (P.coeff d) * (MvPolynomial.X (0 : Fin 2) ^ d 0 * MvPolynomial.X (1 : Fin 2) ^ (d 0 + d 1 - k))) := by ring
  · intro m
    have hs : ∀ s : Finset (Fin 2 →₀ ℕ),
        HasValGe v ((∑ d ∈ s, MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 0 + d 1 - k))
          (P.coeff d)).coeff m) 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.coeff_zero]; exact Or.inl rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        refine CoupledAS.hasValGe_add v ?_ ih
        rw [MvPolynomial.coeff_monomial]; split_ifs; exacts [hP_int a, Or.inl rfl]
    exact hs P.support
  · intro d hd
    have hne : Q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    by_contra hnone; push Not at hnone
    apply hne
    have hz : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ d' ∈ s, d 0 = d' 0 → d 1 ≠ d' 0 + d' 1 - k) →
        (∑ d' ∈ s, MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (d' 0) + Finsupp.single (1 : Fin 2) (d' 0 + d' 1 - k))
          (P.coeff d')).coeff d = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp [AddMonoidAlgebra.coeff_zero]
      | insert a s ha ih =>
        intro hnot
        rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          ih (fun x hx => hnot x (Finset.mem_insert_of_mem hx)), add_zero, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
          exact hnot a (Finset.mem_insert_self a s) h0.symm h1.symm
        · rfl
    exact hz P.support hnone

omit [Fact (Nat.Prime p)] [CharP L p] in
private lemma hasFiniteNCResolution_A2_step3
    {c : L} (hc : c ≠ 0 ∧ addVal v c = 0)
    (Rb2 : MvPolynomial (Fin 2) L)
    (hRb2_int : ∀ d, HasValGe v (Rb2.coeff d) 0)
    (hRb2_deg2 : ∀ d ∈ Rb2.support, 2 ≤ d 0 + d 1) :
    HasFiniteNCResolution v
      (MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (0 : Fin 2) *
        (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + Rb2))) := by
  have h1_int : ∀ d, HasValGe v ((1 : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_one]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  have hc_int : ∀ d, HasValGe v ((MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_C]; split_ifs
    · exact Or.inr (le_of_eq hc.2.symm)
    · exact Or.inl rfl
  have hX0_int : ∀ d, HasValGe v ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_X]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  have hX1_int : ∀ d, HasValGe v ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_X]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  obtain ⟨R31, hR31_eq, hR31_int, _⟩ := extract_blowup_X0 v Rb2 2 hRb2_int hRb2_deg2
  obtain ⟨R32, hR32_eq, hR32_int, _⟩ := extract_blowup_X1 v Rb2 2 hRb2_int hRb2_deg2
  let H31 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) *
    (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c + MvPolynomial.X (0 : Fin 2) * R31)
  let H32 : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) *
    (1 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) * R32)
  have hB3_c1 : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)]
      (MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (0 : Fin 2) *
        (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + Rb2))) =
      MvPolynomial.X (0 : Fin 2) ^ 3 * H31 := by
    dsimp only [H31]
    rw [map_mul, map_mul, map_add, map_sub, map_mul, MvPolynomial.bind₁_C_right,
      MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, hR31_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hB3_c2 : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2), MvPolynomial.X (1 : Fin 2)]
      (MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (0 : Fin 2) *
        (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + Rb2))) =
      MvPolynomial.X (1 : Fin 2) ^ 3 * H32 := by
    dsimp only [H32]
    rw [map_mul, map_mul, map_add, map_sub, map_mul, MvPolynomial.bind₁_C_right,
      MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, hR32_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine HasFiniteNCResolution.point_blowup _ 3 3 H31 H32 hB3_c1 hB3_c2 ?_ ?_
  · intro r2 hr2
    have hshift_back : ∀ (a : L),
        MvPolynomial.bind₁ ![MvPolynomial.C (0 : L) + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C (a - r2) + MvPolynomial.X (1 : Fin 2)]
          (MvPolynomial.X (0 : Fin 2) * MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2),
            MvPolynomial.C r2 + MvPolynomial.X (1 : Fin 2)] H31) =
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C a + MvPolynomial.X (1 : Fin 2)] H31 := by
      intro a
      rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_bind₁]
      simp only [Matrix.cons_val_zero, map_zero, zero_add]
      refine congrArg (MvPolynomial.X (0 : Fin 2) * ·) ?_
      refine congrArg (fun ψ => MvPolynomial.bind₁ ψ H31) ?_
      funext j; fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, MvPolynomial.bind₁_X_right]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_sub,
          MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
        ring
    by_cases hr2_0 : HasValGt v r2 0
    · refine HasFiniteNCResolution.shift_mL _ 0 (0 - r2) (Or.inl rfl) (by rw [zero_sub]; exact hasValGt_neg v hr2_0) ?_
      rw [hshift_back 0]
      have hbind0 : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C (0 : L) + MvPolynomial.X (1 : Fin 2)] H31 = H31 := by
        have hψ : ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C (0 : L) + MvPolynomial.X (1 : Fin 2)] = MvPolynomial.X := by
          funext j; fin_cases j <;> simp
        rw [hψ, MvPolynomial.bind₁_X_left]; rfl
      rw [hbind0]
      let U31 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c + MvPolynomial.X (0 : Fin 2) * R31
      have hU31_int : ∀ d, HasValGe v (U31.coeff d) 0 := fun d => by
        dsimp only [U31]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, sub_eq_add_neg]
        exact CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v (hX1_int d) (CoupledAS.hasValGe_neg v (hc_int d)))
          (mvPoly2_mul_int v _ _ hX0_int hR31_int d)
      have hU31_0 : MvPolynomial.eval 0 U31 ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U31) = 0 := by
        have hev : MvPolynomial.eval 0 U31 = -c := by dsimp only [U31]; simp
        rw [hev]; exact ⟨neg_ne_zero.mpr hc.1, by rw [addVal_neg v c, hc.2]⟩
      have hrew : MvPolynomial.X (0 : Fin 2) * H31 =
          MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 1 * U31 := by
        dsimp only [H31, U31]; ring
      rw [hrew]
      exact HasFiniteNCResolution.nc_monomial 1 1 U31 hU31_int hU31_0
    · by_cases hr2_c : HasValGt v (r2 - c) 0
      · refine HasFiniteNCResolution.shift_mL _ 0 (c - r2) (Or.inl rfl)
          (by rw [show c - r2 = -(r2 - c) by ring]; exact hasValGt_neg v hr2_c) ?_
        rw [hshift_back c]
        let R31_c : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C c + MvPolynomial.X (1 : Fin 2)] R31
        let H_c : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2) * R31_c
        let U_c : MvPolynomial (Fin 2) L := MvPolynomial.C c + MvPolynomial.X (1 : Fin 2)
        have hR31c_int : ∀ d, HasValGe v (R31_c.coeff d) 0 := by
          have hpsi : ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C c + MvPolynomial.X (1 : Fin 2)] =
              ![MvPolynomial.C (0 : L) + MvPolynomial.X (0 : Fin 2), MvPolynomial.C c + MvPolynomial.X (1 : Fin 2)] := by
            funext j; fin_cases j <;> simp
          dsimp only [R31_c]; rw [hpsi]
          exact mvPoly2_shift_int v R31 hR31_int 0 c (Or.inl rfl) (Or.inr (le_of_eq hc.2.symm))
        have hHc_int : ∀ d, HasValGe v (H_c.coeff d) 0 := fun d => by
          dsimp only [H_c]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          exact CoupledAS.hasValGe_add v (hX1_int d) (mvPoly2_mul_int v _ _ hX0_int hR31c_int d)
        have hHc_0 : HasValGt v (MvPolynomial.eval 0 H_c) 0 := by
          have hev : MvPolynomial.eval 0 H_c = 0 := by dsimp only [H_c]; simp
          rw [hev]; exact Or.inl rfl
        have hHc_Y : H_c.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (H_c.coeff (Finsupp.single 1 1)) = 0 := by
          have hce : H_c.coeff (Finsupp.single 1 1) = 1 := by
            dsimp only [H_c]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X_mul']
            simp
          rw [hce]; exact ⟨one_ne_zero, addVal_one v⟩
        have hUc_int : ∀ d, HasValGe v (U_c.coeff d) 0 := fun d => by
          dsimp only [U_c]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          exact CoupledAS.hasValGe_add v (hc_int d) (hX1_int d)
        have hUc_0 : MvPolynomial.eval 0 U_c ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U_c) = 0 := by
          have hev : MvPolynomial.eval 0 U_c = c := by dsimp only [U_c]; simp
          rw [hev]; exact hc
        have hrew : MvPolynomial.X (0 : Fin 2) *
            MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C c + MvPolynomial.X (1 : Fin 2)] H31 =
            MvPolynomial.X (0 : Fin 2) ^ 1 * H_c ^ 1 * U_c := by
          dsimp only [H31, H_c, U_c, R31_c]
          simp only [map_mul, map_add, map_sub, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hrew]
        exact HasFiniteNCResolution.nc_axis_smooth_Y 1 1 H_c U_c hHc_int hHc_0 hHc_Y hUc_int hUc_0
      · let U_gen : MvPolynomial (Fin 2) L :=
          MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r2 + MvPolynomial.X (1 : Fin 2)] H31
        have hH31_int : ∀ d, HasValGe v (H31.coeff d) 0 := fun d => by
          dsimp only [H31]
          refine mvPoly2_mul_int v _ _ hX1_int (fun m => ?_) d
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, sub_eq_add_neg]
          exact CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v (hX1_int m) (CoupledAS.hasValGe_neg v (hc_int m)))
            (mvPoly2_mul_int v _ _ hX0_int hR31_int m)
        have hUgen_int : ∀ d, HasValGe v (U_gen.coeff d) 0 := by
          have hpsi : ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r2 + MvPolynomial.X (1 : Fin 2)] =
              ![MvPolynomial.C (0 : L) + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r2 + MvPolynomial.X (1 : Fin 2)] := by
            funext j; fin_cases j <;> simp
          dsimp only [U_gen]; rw [hpsi]
          exact mvPoly2_shift_int v H31 hH31_int 0 r2 (Or.inl rfl) hr2
        have hr2_ne : r2 ≠ 0 := fun h0 => hr2_0 (Or.inl h0)
        have hr2_val : addVal v r2 = 0 := le_antisymm
          (by by_contra hlt; exact hr2_0 (Or.inr (not_le.mp hlt))) (hr2.resolve_left hr2_ne)
        have hr2c_ne : r2 - c ≠ 0 := fun h0 => hr2_c (Or.inl h0)
        have hr2c_ge : HasValGe v (r2 - c) 0 := by
          rw [sub_eq_add_neg]; exact CoupledAS.hasValGe_add v hr2 (CoupledAS.hasValGe_neg v (Or.inr (le_of_eq hc.2.symm)))
        have hr2c_val : addVal v (r2 - c) = 0 := le_antisymm
          (by by_contra hlt; exact hr2_c (Or.inr (not_le.mp hlt))) (hr2c_ge.resolve_left hr2c_ne)
        have hUgen_0 : MvPolynomial.eval 0 U_gen ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U_gen) = 0 := by
          have hev : MvPolynomial.eval 0 U_gen = r2 * (r2 - c) := by
            dsimp only [U_gen, H31]
            change MvPolynomial.eval₂Hom (RingHom.id L) 0 _ = _
            rw [MvPolynomial.eval₂Hom_bind₁]; simp
          rw [hev]
          exact ⟨mul_ne_zero hr2_ne hr2c_ne, by rw [addVal_mul v hr2_ne hr2c_ne, hr2_val, hr2c_val, add_zero]⟩
        have hrew : MvPolynomial.X (0 : Fin 2) * U_gen =
            MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 0 * U_gen := by ring
        rw [hrew]
        exact HasFiniteNCResolution.nc_monomial 1 0 U_gen hUgen_int hUgen_0
  · let U32 : MvPolynomial (Fin 2) L := 1 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) * R32
    have hU32_int : ∀ d, HasValGe v (U32.coeff d) 0 := fun d => by
      dsimp only [U32]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, sub_eq_add_neg]
      exact CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v (h1_int d)
        (CoupledAS.hasValGe_neg v (mvPoly2_mul_int v _ _ hc_int hX0_int d)))
        (mvPoly2_mul_int v _ _ hX1_int hR32_int d)
    have hU32_0 : MvPolynomial.eval 0 U32 ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U32) = 0 := by
      have hev : MvPolynomial.eval 0 U32 = 1 := by dsimp only [U32]; simp
      rw [hev]; exact ⟨one_ne_zero, addVal_one v⟩
    have hrew : MvPolynomial.X (1 : Fin 2) * H32 =
        MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 1 * U32 := by
      dsimp only [H32, U32]; ring
    rw [hrew]
    exact HasFiniteNCResolution.nc_monomial 1 1 U32 hU32_int hU32_0

omit [Fact (Nat.Prime p)] [CharP L p] in
private lemma hasFiniteNCResolution_A2_step2
    {c : L} (hc : c ≠ 0 ∧ addVal v c = 0)
    (R1 : MvPolynomial (Fin 2) L)
    (hR1_int : ∀ d, HasValGe v (R1.coeff d) 0)
    (hR1_wt : ∀ d ∈ R1.support, 1 ≤ d 0 ∧ 3 ≤ 2 * d 0 + d 1) :
    HasFiniteNCResolution v
      (MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + R1)) := by
  have hc_int : ∀ d, HasValGe v ((MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_C]; split_ifs
    · exact Or.inr (le_of_eq hc.2.symm)
    · exact Or.inl rfl
  have hX0_int : ∀ d, HasValGe v ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_X]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  have hX1_int : ∀ d, HasValGe v ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_X]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  let G1 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + R1
  have hR1_deg2 : ∀ d ∈ R1.support, 2 ≤ d 0 + d 1 := fun d hd => by
    have := hR1_wt d hd; omega
  obtain ⟨R11, hR11_eq, hR11_int, _⟩ := extract_blowup_X0 v R1 2 hR1_int hR1_deg2
  obtain ⟨R12, hR12_eq, hR12_int, hR12_supp⟩ := extract_blowup_X1 v R1 2 hR1_int hR1_deg2
  let H21 : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c + MvPolynomial.X (0 : Fin 2) * R11
  let H22 : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) *
    (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) * R12)
  have hB2_c1 : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)]
      (MvPolynomial.X (0 : Fin 2) * G1) = MvPolynomial.X (0 : Fin 2) ^ 2 * H21 := by
    dsimp only [G1, H21]
    rw [map_mul, MvPolynomial.bind₁_X_right, map_add, map_sub, map_pow, map_mul,
      MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, hR11_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hB2_c2 : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2), MvPolynomial.X (1 : Fin 2)]
      (MvPolynomial.X (0 : Fin 2) * G1) = MvPolynomial.X (1 : Fin 2) ^ 2 * H22 := by
    dsimp only [G1, H22]
    rw [map_mul, MvPolynomial.bind₁_X_right, map_add, map_sub, map_pow, map_mul,
      MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, hR12_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine HasFiniteNCResolution.point_blowup (MvPolynomial.X (0 : Fin 2) * G1) 2 2 H21 H22 hB2_c1 hB2_c2 ?_ ?_
  · intro r1 hr1
    have hH21_int : ∀ d, HasValGe v (H21.coeff d) 0 := fun d => by
      dsimp only [H21]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, sub_eq_add_neg]
      refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v
        (mvPoly2_mul_int v _ _ hX0_int (mvPoly2_pow_int v _ hX1_int 2) d)
        (CoupledAS.hasValGe_neg v (hc_int d))) (mvPoly2_mul_int v _ _ hX0_int hR11_int d)
    let U21 : MvPolynomial (Fin 2) L :=
      MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r1 + MvPolynomial.X (1 : Fin 2)] H21
    have hU21_int : ∀ d, HasValGe v (U21.coeff d) 0 := by
      have hpsi : ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r1 + MvPolynomial.X (1 : Fin 2)] =
          ![MvPolynomial.C (0 : L) + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r1 + MvPolynomial.X (1 : Fin 2)] := by
        funext j; fin_cases j <;> simp
      dsimp only [U21]; rw [hpsi]
      exact mvPoly2_shift_int v H21 hH21_int 0 r1 (Or.inl rfl) hr1
    have hU21_0 : MvPolynomial.eval 0 U21 ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U21) = 0 := by
      have hev : MvPolynomial.eval 0 U21 = -c := by
        dsimp only [U21, H21]
        change MvPolynomial.eval₂Hom (RingHom.id L) 0 _ = _
        rw [MvPolynomial.eval₂Hom_bind₁]; simp
      rw [hev]; exact ⟨neg_ne_zero.mpr hc.1, by rw [addVal_neg v c, hc.2]⟩
    have hrew : MvPolynomial.X (0 : Fin 2) * U21 =
        MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 0 * U21 := by ring
    rw [hrew]
    exact HasFiniteNCResolution.nc_monomial 1 0 U21 hU21_int hU21_0
  · let Rb2 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) * R12
    have hRb2_int : ∀ d, HasValGe v (Rb2.coeff d) 0 := mvPoly2_mul_int v _ _ hX1_int hR12_int
    have hRb2_deg2 : ∀ d ∈ Rb2.support, 2 ≤ d 0 + d 1 := fun d hd => by
      have hne : Rb2.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      dsimp only [Rb2] at hne
      rw [MvPolynomial.coeff_X_mul'] at hne
      split_ifs at hne with h1
      · have hmem : d - Finsupp.single 1 1 ∈ R12.support := MvPolynomial.mem_support_iff.mpr hne
        obtain ⟨d', hd', h0, h1'⟩ := hR12_supp (d - Finsupp.single 1 1) hmem
        have hwt := hR1_wt d' hd'
        have hd1_pos : 1 ≤ d 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h1)
        have hd0 : ((d - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = d 0 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero]
        have hd1 : ((d - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = d 1 - 1 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · exact absurd rfl hne
    exact hasFiniteNCResolution_A2_step3 v hc Rb2 hRb2_int hRb2_deg2

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- **THEOREM 2F (Depth-3 Embedded Point-Blowup Resolution of Arbitrary Higher-Order `A₂` Cusp Deformations — ALL `p ≥ 2`, INCLUDING `p = 2, 3`!):**
For EVERY characteristic `p ≥ 2` (including `p = 2, 3`!), EVERY unit `c ∈ 𝒪_Lˣ`, and EVERY integral
higher-order deformation `G = Y² - c X³ + R(X, Y)` whose remainder `R ∈ 𝒪_L[X, Y]` satisfies
`2 * d₀ + 3 * d₁ ≥ 7` on its support (covering `X⁴, X²Y, XY², Y³` and all higher-weight terms):
`G` has a **DEPTH-3 EMBEDDED POINT-BLOWUP RESOLUTION** (`HasFiniteNCResolution v G`) to pure
monomial normal crossings — hence the local all-length `W_n` image on `𝔪_L² \ {G = 0}` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem hasFiniteNCResolution_A2_cusp_deform
    {c : L} (hc : c ≠ 0 ∧ addVal v c = 0)
    (R_rem : MvPolynomial (Fin 2) L)
    (hR_int : ∀ d, HasValGe v (R_rem.coeff d) 0)
    (hR_wt : ∀ d ∈ R_rem.support, 7 ≤ 2 * d 0 + 3 * d 1) :
    HasFiniteNCResolution v
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3 + R_rem) := by
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3 + R_rem
  have hR_deg3 : ∀ d ∈ R_rem.support, 3 ≤ d 0 + d 1 := fun d hd => by
    have := hR_wt d hd; omega
  have h1_int : ∀ d, HasValGe v ((1 : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_one]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  have hc_int : ∀ d, HasValGe v ((MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_C]; split_ifs
    · exact Or.inr (le_of_eq hc.2.symm)
    · exact Or.inl rfl
  have hX0_int : ∀ d, HasValGe v ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_X]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  have hX1_int : ∀ d, HasValGe v ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
    rw [MvPolynomial.coeff_X]; split_ifs
    · exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact Or.inl rfl
  obtain ⟨R1, hR1_eq, hR1_int, hR1_supp⟩ := extract_blowup_X0 v R_rem 2 hR_int (fun d hd => by have := hR_deg3 d hd; omega)
  obtain ⟨R2, hR2_eq, hR2_int, hR2_supp⟩ := extract_blowup_X1 v R_rem 2 hR_int (fun d hd => by have := hR_deg3 d hd; omega)
  let G1 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) + R1
  let G2 : MvPolynomial (Fin 2) L := 1 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3 * MvPolynomial.X (1 : Fin 2) + R2
  have hB1_c1 : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)] G =
      MvPolynomial.X (0 : Fin 2) ^ 2 * G1 := by
    dsimp only [G, G1]; rw [map_add, map_sub, map_mul, map_pow, map_pow, MvPolynomial.bind₁_C_right,
      MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, hR1_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hB1_c2 : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2), MvPolynomial.X (1 : Fin 2)] G =
      MvPolynomial.X (1 : Fin 2) ^ 2 * G2 := by
    dsimp only [G, G2]; rw [map_add, map_sub, map_mul, map_pow, map_pow, MvPolynomial.bind₁_C_right,
      MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, hR2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hR1_wt : ∀ d ∈ R1.support, 1 ≤ d 0 ∧ 3 ≤ 2 * d 0 + d 1 := fun d hd => by
    obtain ⟨d', hd', h0, h1⟩ := hR1_supp d hd
    have hw := hR_wt d' hd'; have h3 := hR_deg3 d' hd'; omega
  have hR2_pos : ∀ d ∈ R2.support, 1 ≤ d 1 := fun d hd => by
    obtain ⟨d', hd', _, h1⟩ := hR2_supp d hd
    have h3 := hR_deg3 d' hd'; omega
  refine HasFiniteNCResolution.point_blowup G 2 2 G1 G2 hB1_c1 hB1_c2 ?_ ?_
  · have hG1_int : ∀ d, HasValGe v (G1.coeff d) 0 := fun d => by
      dsimp only [G1]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, sub_eq_add_neg]
      refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v (mvPoly2_pow_int v _ hX1_int 2 d)
        (CoupledAS.hasValGe_neg v (mvPoly2_mul_int v _ _ hc_int hX0_int d))) (hR1_int d)
    have hR1_0y : ∀ t : L, MvPolynomial.eval ![0, t] R1 = 0 := fun t => by
      rw [R1.as_sum, map_sum]; apply Finset.sum_eq_zero; intro d hd
      have h0 := (hR1_wt d hd).1
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp [zero_pow (show d 0 ≠ 0 by omega)]
    intro r hr
    by_cases hr_gt : HasValGt v r 0
    · refine HasFiniteNCResolution.shift_mL _ 0 (-r) (Or.inl rfl) (hasValGt_neg v hr_gt) ?_
      have hback : MvPolynomial.bind₁ ![MvPolynomial.C (0 : L) + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C (-r) + MvPolynomial.X (1 : Fin 2)]
          (MvPolynomial.X (0 : Fin 2) * MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2),
            MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] G1) =
          MvPolynomial.X (0 : Fin 2) * G1 := by
        rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_bind₁]
        simp only [Matrix.cons_val_zero, map_zero, zero_add]
        refine congrArg (MvPolynomial.X (0 : Fin 2) * ·) ?_
        have hψ_id : (fun j : Fin 2 => MvPolynomial.bind₁
            ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C (-r) + MvPolynomial.X (1 : Fin 2)]
            (![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] j)) = MvPolynomial.X := by
          funext j; fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, MvPolynomial.bind₁_X_right]
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_add,
              MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, map_neg]
            ring
        rw [hψ_id, MvPolynomial.bind₁_X_left]; rfl
      rw [hback]
      exact hasFiniteNCResolution_A2_step2 v hc R1 hR1_int hR1_wt
    · let U1 : MvPolynomial (Fin 2) L :=
        MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] G1
      have hU1_int : ∀ d, HasValGe v (U1.coeff d) 0 := by
        have hpsi : ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] =
            ![MvPolynomial.C (0 : L) + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] := by
          funext j; fin_cases j <;> simp
        dsimp only [U1]; rw [hpsi]
        exact mvPoly2_shift_int v G1 hG1_int 0 r (Or.inl rfl) hr
      have hr_ne : r ≠ 0 := fun h0 => hr_gt (Or.inl h0)
      have hr_val : addVal v r = 0 := le_antisymm
        (by by_contra hlt; exact hr_gt (Or.inr (not_le.mp hlt))) (hr.resolve_left hr_ne)
      have hU1_0 : MvPolynomial.eval 0 U1 ≠ 0 ∧ addVal v (MvPolynomial.eval 0 U1) = 0 := by
        have hev : MvPolynomial.eval 0 U1 = r ^ 2 := by
          dsimp only [U1, G1]
          change MvPolynomial.eval₂Hom (RingHom.id L) 0 _ = _
          rw [MvPolynomial.eval₂Hom_bind₁]
          have hfn : (fun j : Fin 2 => MvPolynomial.eval (0 : Fin 2 → L)
              (![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] j)) = ![0, r] := by
            funext j; fin_cases j
            · simp only [Fin.zero_eta, Matrix.cons_val_zero, MvPolynomial.eval_X, Pi.zero_apply]
            · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_add,
                MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply, add_zero]
          change MvPolynomial.eval (fun j : Fin 2 => MvPolynomial.eval (0 : Fin 2 → L)
            (![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] j)) _ = _
          rw [hfn]
          simp only [map_add, map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, hR1_0y r, mul_zero, sub_zero, add_zero]
        rw [hev]
        exact ⟨pow_ne_zero 2 hr_ne, by rw [addVal_pow v hr_ne 2, hr_val]; simp⟩
      have hrew : MvPolynomial.X (0 : Fin 2) * U1 =
          MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 0 * U1 := by ring
      rw [hrew]
      exact HasFiniteNCResolution.nc_monomial 1 0 U1 hU1_int hU1_0
  · have hG2_int : ∀ d, HasValGe v (G2.coeff d) 0 := fun d => by
      dsimp only [G2]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, sub_eq_add_neg]
      refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v (h1_int d) (CoupledAS.hasValGe_neg v ?_)) (hR2_int d)
      exact mvPoly2_mul_int v _ _ (mvPoly2_mul_int v _ _ hc_int (mvPoly2_pow_int v _ hX0_int 3)) hX1_int d
    have hR2_0 : MvPolynomial.eval 0 R2 = 0 := by
      rw [R2.as_sum, map_sum]; apply Finset.sum_eq_zero; intro d hd
      have h1 := hR2_pos d hd
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp [zero_pow (show d 1 ≠ 0 by omega)]
    have hG2_0 : MvPolynomial.eval 0 G2 ≠ 0 ∧ addVal v (MvPolynomial.eval 0 G2) = 0 := by
      have hev : MvPolynomial.eval 0 G2 = 1 := by
        dsimp only [G2]
        rw [map_add, map_sub, map_one, map_mul, map_mul, map_pow, MvPolynomial.eval_C,
          MvPolynomial.eval_X, MvPolynomial.eval_X, hR2_0]
        simp
      rw [hev]; exact ⟨one_ne_zero, addVal_one v⟩
    have hrew : MvPolynomial.X (1 : Fin 2) * G2 = MvPolynomial.X (0 : Fin 2) ^ 0 * MvPolynomial.X (1 : Fin 2) ^ 1 * G2 := by ring
    rw [hrew]
    exact HasFiniteNCResolution.nc_monomial 0 1 G2 hG2_int hG2_0

/-- **COROLLARY 2F' (Local `W_n` Theorem for Arbitrary Higher-Order `A₂` Cusp Deformations — ALL `p ≥ 2`, INCLUDING `p = 2, 3`!):** -/
theorem rat2_A2_cusp_deform_ball_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {c : L} (hc : c ≠ 0 ∧ addVal v c = 0)
    (R_rem : MvPolynomial (Fin 2) L)
    (hR_int : ∀ d, HasValGe v (R_rem.coeff d) 0)
    (hR_wt : ∀ d ∈ R_rem.support, 7 ≤ 2 * d 0 + 3 * d 1)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3 + R_rem))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3 + R_rem
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) :=
  rat2_finite_nc_resolution_ball_Wn v p hHenselVal hHensel hNontriv hFinResidue hn
    (hasFiniteNCResolution_A2_cusp_deform v hc R_rem hR_int hR_wt) W

end ProjectiveCoverAndEmbeddedResolution

/-! ## Section 3: Complete Unconditional All-Length `W_n` Classification for ALL Odd-Characteristic Conics

In this section we prove **`rat2_conic_odd_char_global_Wn`**: for **EVERY** odd prime `p ≠ 2`,
**EVERY** Witt length `n ≥ 1`, and **EVERY** nonzero degree-`≤ 2` polynomial
$$G(X, Y) = a X^2 + b X Y + c Y^2 + d X + e Y + f \in L[X, Y] \setminus \{0\}$$
over ANY perfect rank-1 Henselian valued field `(L, v)` with finite residue field (`hFinResidue`,
arbitrary — possibly non-discrete! — rank-1 value group `Γ ⊆ ℝ`):
the global joint `W_n`-image of ANY tuple `W : Fin mw → Wn p n (Localization.Away G)` on
`{(x, y) ∈ L² | G(x, y) ≠ 0}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**.

The proof handles all cases unconditionally:
1. Constant / linear / parabola (`G` reduces to `1` or `X₁` under `hFinRes` ONLY),
2. Univariate quadratics `Y² - β` (split over `L` via Wave 10's infinite-residue engine; non-square
   in `𝒪_Lˣ` via Hensel non-vanishing on `𝒪_L`; non-even valuation via monomial dominance),
3. Diagonal conics `Y² - α X² - β` (`α, β ≠ 0`) via the exact `2Γ` coset classification of
   `(v(α), v(β), v(β) - v(α))`:
   - both even: smooth projective curve via Section 2 `rat2_projective_smooth_curve_global_Wn`,
   - one even: monomial-dominated shells + Wave 10's `rat2_laurent_smooth_annulus_Wn`,
   - none even: 100% termwise monomial-dominated (works under `hFinRes` ONLY!),
4. General odd-characteristic completing the square (`c ≠ 0`, `a ≠ 0`, `b ≠ 0`, plus `β = 0` via
   Wave 10's `rat2_binomial_curve_general_global_Wn`). -/

section CompleteOddCharConics

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP L p]

/-! ### Part 3A: Basic Helpers (`2 ∈ 𝒪_Lˣ`, Constant `1`, Linear `X 1`, Univariate `Y² - β`) -/

private lemma two_is_val_unit (hp2 : p ≠ 2) :
    ((2 : L) ≠ 0) ∧ addVal v (2 : L) = 0 := by
  have hp_ndvd : ¬ (p ∣ 2) := fun hdvd => by
    have hp_ge2 := (Fact.out : Nat.Prime p).two_le
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2_ne : (2 : L) ≠ 0 := by
    intro h0
    have hcast : ((2 : ℕ) : L) = 0 := by simpa using h0
    exact hp_ndvd ((CharP.cast_eq_zero_iff L p 2).mp hcast)
  refine ⟨h2_ne, ?_⟩
  have hpow : ((2 : L)) ^ (p - 1) = 1 := by
    have hfp : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h0; exact hp_ndvd ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have h1 : (((2 : ℕ) : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hfp
    have hmap := congrArg (ZMod.castHom (dvd_refl p) L) h1
    rw [map_pow, map_one, map_natCast, Nat.cast_ofNat] at hmap
    exact hmap
  have hmul : ((p - 1 : ℕ) : ℝ) * addVal v (2 : L) = 0 := by
    have := addVal_pow v h2_ne (p - 1)
    rw [hpow, addVal_one v] at this; linarith
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have hp2' := (Fact.out : Nat.Prime p).two_le
    exact_mod_cast (show 0 < p - 1 by omega)
  nlinarith

/-- Global `W_n` theorem for denominator `G = 1` (works under `hFinRes` ONLY!). -/
lemma rat2_const_one_global_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n)
    (W : Fin mw → Wn p n (Localization.Away (1 : MvPolynomial (Fin 2) L))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] (1 : MvPolynomial (Fin 2) L) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  let D2 : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0}
  have hD2_nz : ∀ q ∈ D2, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2]
  have hD2_inv : ∀ q₀ ∈ D2, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D2 := fun q₀ hq₀ q hb => by
    have hi : ∀ j : Fin 2, q j ≠ 0 := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hD2_nz q₀ hq₀ j) (hb j)).1
    exact ⟨hi 0, hi 1⟩
  let ψ2 : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
  have hdom2 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2 (1 : MvPolynomial (Fin 2) L)) D2 := by
    rw [map_one, AddMonoidAlgebra.one_def]; exact isTermwiseMonomialDom_single v one_ne_zero 0 D2
  have h2 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn 1 ψ2
    (MvPolynomial.aeval ψ2 1) 1 1 (by rw [mul_one, pow_one]) D2 hD2_nz hD2_inv hdom2 W
  let D1 : Set (Fin 1 → L) := {q | q 0 ≠ 0}
  have hD1_nz : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq
  have hD1_inv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb => by
    change q 0 ≠ 0
    have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v hq₀ (hb 0)).1
  let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
  have hdom_x0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_x0 (1 : MvPolynomial (Fin 2) L)) D1 := by
    rw [map_one, AddMonoidAlgebra.one_def]; exact isTermwiseMonomialDom_single v one_ne_zero 0 D1
  have hx0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn 1 ψ_x0
    (MvPolynomial.aeval ψ_x0 1) 1 1 (by rw [mul_one, pow_one]) D1 hD1_nz hD1_inv hdom_x0 W
  let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
  have hdom_y0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_y0 (1 : MvPolynomial (Fin 2) L)) D1 := by
    rw [map_one, AddMonoidAlgebra.one_def]; exact isTermwiseMonomialDom_single v one_ne_zero 0 D1
  have hy0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn 1 ψ_y0
    (MvPolynomial.aeval ψ_y0 1) 1 1 (by rw [mul_one, pow_one]) D1 hD1_nz hD1_inv hdom_y0 W
  have h1_ne : MvPolynomial.eval ![(0 : L), 0] (1 : MvPolynomial (Fin 2) L) ≠ 0 := by simp
  have h00 := isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) h1_ne)
  have hall := isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p h2 hx0)
    (isFiniteUnionAffineCosetsWn_or p hy0 h00)
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
  have hpt2 : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) = ![q 0, q 1] := fun q => by
    funext i; fin_cases i
    · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
    · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
  have hptx : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, q 0] := fun q => by
    funext i; fin_cases i
    · simp [ψ_x0, mvLaurentEval]
    · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
  have hpty : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_y0 i)) = ![q 0, 0] := fun q => by
    funext i; fin_cases i
    · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
    · simp [ψ_y0, mvLaurentEval]
  constructor
  · rintro ((⟨q, _, hG, hsol⟩ | ⟨q, _, hG, hsol⟩) | (⟨q, _, hG, hsol⟩ | hsol))
    · have hG' : MvPolynomial.eval ![q 0, q 1] (1 : MvPolynomial (Fin 2) L) ≠ 0 := by rwa [← hpt2 q]
      exact ⟨q 0, q 1, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hpt2 q)]; exact hsol i⟩
    · have hG' : MvPolynomial.eval ![0, q 0] (1 : MvPolynomial (Fin 2) L) ≠ 0 := by rwa [← hptx q]
      exact ⟨0, q 0, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hptx q)]; exact hsol i⟩
    · have hG' : MvPolynomial.eval ![q 0, 0] (1 : MvPolynomial (Fin 2) L) ≠ 0 := by rwa [← hpty q]
      exact ⟨q 0, 0, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hpty q)]; exact hsol i⟩
    · exact ⟨0, 0, h1_ne, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · right; right
        have hpt : ![x, y] = ![(0 : L), 0] := by rw [hx, hy]
        exact fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG h1_ne hpt]; exact hsol i
      · left; right
        have hG' : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![y] (ψ_x0 i)) (1 : MvPolynomial (Fin 2) L) ≠ 0 := by
          simp
        refine ⟨![y], hy, hG', fun i => ?_⟩
        have hpt : (fun i : Fin 2 => mvLaurentEval ![y] (ψ_x0 i)) = ![x, y] := by rw [hptx ![y], hx]; rfl
        rw [mvPolyLocWnEval_congr p (W i) hG' hG hpt]; exact hsol i
    · by_cases hy : y = 0
      · right; left
        have hG' : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x] (ψ_y0 i)) (1 : MvPolynomial (Fin 2) L) ≠ 0 := by
          simp
        refine ⟨![x], hx, hG', fun i => ?_⟩
        have hpt : (fun i : Fin 2 => mvLaurentEval ![x] (ψ_y0 i)) = ![x, y] := by rw [hpty ![x], hy]; rfl
        rw [mvPolyLocWnEval_congr p (W i) hG' hG hpt]; exact hsol i
      · left; left
        have hG' : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x, y] (ψ2 i)) (1 : MvPolynomial (Fin 2) L) ≠ 0 := by
          rw [hpt2 ![x, y]]; exact hG
        refine ⟨![x, y], ⟨hx, hy⟩, hG', fun i => ?_⟩
        have hpt : (fun i : Fin 2 => mvLaurentEval ![x, y] (ψ2 i)) = ![x, y] := by rw [hpt2 ![x, y]]; rfl
        rw [mvPolyLocWnEval_congr p (W i) hG' hG hpt]; exact hsol i

/-- Global `W_n` theorem for denominator `G = X 1` (works under `hFinRes` ONLY!). -/
lemma rat2_X1_global_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] (MvPolynomial.X (1 : Fin 2)) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  let D2 : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0}
  have hD2_nz : ∀ q ∈ D2, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2]
  have hD2_inv : ∀ q₀ ∈ D2, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D2 := fun q₀ hq₀ q hb => by
    have hi : ∀ j : Fin 2, q j ≠ 0 := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hD2_nz q₀ hq₀ j) (hb j)).1
    exact ⟨hi 0, hi 1⟩
  let ψ2 : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
  have hdom2 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L)) D2 := by
    rw [MvPolynomial.aeval_X]; exact isTermwiseMonomialDom_single v one_ne_zero ![0, 1] D2
  have h2 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn (MvPolynomial.X (1 : Fin 2)) ψ2
    (MvPolynomial.aeval ψ2 (MvPolynomial.X (1 : Fin 2))) 1 1 (by rw [mul_one, pow_one]) D2 hD2_nz hD2_inv hdom2 W
  let D1 : Set (Fin 1 → L) := {q | q 0 ≠ 0}
  have hD1_nz : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq
  have hD1_inv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb => by
    change q 0 ≠ 0
    have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v hq₀ (hb 0)).1
  let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
  have hdom_x0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_x0 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L)) D1 := by
    rw [MvPolynomial.aeval_X]; exact isTermwiseMonomialDom_single v one_ne_zero ![1] D1
  have hx0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn (MvPolynomial.X (1 : Fin 2)) ψ_x0
    (MvPolynomial.aeval ψ_x0 (MvPolynomial.X (1 : Fin 2))) 1 1 (by rw [mul_one, pow_one]) D1 hD1_nz hD1_inv hdom_x0 W
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p h2 hx0)
  have hpt2 : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) = ![q 0, q 1] := fun q => by
    funext i; fin_cases i
    · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
    · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
  have hptx : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, q 0] := fun q => by
    funext i; fin_cases i
    · simp [ψ_x0, mvLaurentEval]
    · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
  constructor
  · rintro (⟨q, _, hG, hsol⟩ | ⟨q, _, hG, hsol⟩)
    · have hG' : MvPolynomial.eval ![q 0, q 1] (MvPolynomial.X (1 : Fin 2)) ≠ 0 := by rwa [← hpt2 q]
      exact ⟨q 0, q 1, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hpt2 q)]; exact hsol i⟩
    · have hG' : MvPolynomial.eval ![0, q 0] (MvPolynomial.X (1 : Fin 2)) ≠ 0 := by rwa [← hptx q]
      exact ⟨0, q 0, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hptx q)]; exact hsol i⟩
  · rintro ⟨x, y, hG, hsol⟩
    have hy : y ≠ 0 := by simpa using hG
    by_cases hx : x = 0
    · right
      have hG' : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![y] (ψ_x0 i)) (MvPolynomial.X (1 : Fin 2)) ≠ 0 := by
        rw [hptx ![y]]; simp [hy]
      refine ⟨![y], hy, hG', fun i => ?_⟩
      have hpt : (fun i : Fin 2 => mvLaurentEval ![y] (ψ_x0 i)) = ![x, y] := by rw [hptx ![y], hx]; rfl
      rw [mvPolyLocWnEval_congr p (W i) hG' hG hpt]; exact hsol i
    · left
      have hG' : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x, y] (ψ2 i)) (MvPolynomial.X (1 : Fin 2)) ≠ 0 := by
        rw [hpt2 ![x, y]]; exact hG
      refine ⟨![x, y], ⟨hx, hy⟩, hG', fun i => ?_⟩
      have hpt : (fun i : Fin 2 => mvLaurentEval ![x, y] (ψ2 i)) = ![x, y] := by rw [hpt2 ![x, y]]; rfl
      rw [mvPolyLocWnEval_congr p (W i) hG' hG hpt]; exact hsol i

/-- Univariate quadratic denominator `G = Y² - C β` in odd char `p ≠ 2`. -/
private lemma rat2_quad_Y_only_odd_char_global_Wn [PerfectRing L p]
    (hp2 : p ≠ 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n) (β : L)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C β))) :
    let G : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C β
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  have h2u := two_is_val_unit v p hp2
  let G : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C β
  by_cases hβ0 : β = 0
  · -- `β = 0`: `G = X 1 ^ 2`, pull back to `X 1`!
    let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)]
    have hdiv : MvPolynomial.bind₁ ψ_id G * 1 = MvPolynomial.X (1 : Fin 2) ^ 2 := by
      dsimp only [G, ψ_id]; rw [hβ0, map_zero, sub_zero, mul_one, map_pow, MvPolynomial.bind₁_X_right]; rfl
    let W' : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2))) :=
      fun i => wnMap p n (mvPolyLocPullback ψ_id G (MvPolynomial.X (1 : Fin 2)) 1 2 hdiv) (W i)
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (rat2_X1_global_Wn v p hHensel hNontriv hFinRes hn W')
    have hW_ev : ∀ (x y : L) (h1 : MvPolynomial.eval ![x, y] (MvPolynomial.X (1 : Fin 2)) ≠ 0)
        (h2 : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin mw),
        mvPolyLocWnEval p (W' i) h1 = mvPolyLocWnEval p (W i) h2 := fun x y h1 h2 i => by
      have hfn : (fun j : Fin 2 => MvPolynomial.eval ![x, y] (ψ_id j)) = ![x, y] := by funext j; fin_cases j <;> simp [ψ_id]
      ext k; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W']; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback ψ_id G (MvPolynomial.X (1 : Fin 2)) 1 2 hdiv ![x, y] h1 (by rwa [hfn])]
      have hcg : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : MvPolynomial.eval q₁ G ≠ 0) (h₂ : MvPolynomial.eval q₂ G ≠ 0),
          q₁ = q₂ → mvPolyLocEvalHom q₁ h₁ ((W i).coeff k) = mvPolyLocEvalHom q₂ h₂ ((W i).coeff k) := by
        rintro q₁ _ h₁ h₂ rfl; rfl
      exact hcg _ _ _ _ hfn
    constructor
    · rintro ⟨x, y, h1, hsol⟩
      have h2 : MvPolynomial.eval ![x, y] G ≠ 0 := by
        dsimp only [G]; rw [hβ0, map_zero, sub_zero, map_pow]; exact pow_ne_zero 2 h1
      exact ⟨x, y, h2, fun i => by rw [← hW_ev x y h1 h2 i]; exact hsol i⟩
    · rintro ⟨x, y, h2, hsol⟩
      have h1 : MvPolynomial.eval ![x, y] (MvPolynomial.X (1 : Fin 2)) ≠ 0 := fun h0 => by
        change MvPolynomial.eval ![x, y] (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C β) ≠ 0 at h2
        rw [hβ0, map_zero, sub_zero, map_pow, h0] at h2; simp at h2
      exact ⟨x, y, h1, fun i => by rw [hW_ev x y h1 h2 i]; exact hsol i⟩
  · by_cases hsq : ∃ s : L, s ^ 2 = β
    · -- `β = s²` (`s ≠ 0`): `Y² - β = (Y - s)(Y + s)` splits over `L`!
      obtain ⟨s, hs⟩ := hsq
      have hs_ne : s ≠ 0 := fun h0 => hβ0 (by rw [← hs, h0]; simp)
      have hs_ne_neg : s ≠ -s := fun h => by
        have h2s : (2 : L) * s = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h
        exact hs_ne ((mul_eq_zero.mp h2s).resolve_left h2u.1)
      let Q : Polynomial L := Polynomial.X ^ 2 - Polynomial.C β
      have hQ_split : Q = Polynomial.C (1 : L) * ∏ j : Fin 2, (Polynomial.X - Polynomial.C (![s, -s] j)) ^ (![1, 1] j) := by
        rw [Fin.prod_univ_two]; dsimp only [Q]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_one, one_mul, map_neg, sub_neg_eq_add]
        rw [← hs, map_pow]; ring
      have hα_inj : Function.Injective ![s, -s] := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hs_ne_neg.symm]
      -- Stratum 1: `x ≠ 0` via Wave 10's `rat2_laurent_split_poly_global_infinite_res_Wn`!
      let s0Hom : Localization.Away Q →+* AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
        AddMonoidAlgebra.singleZeroRingHom
      let φ_loc : Localization.Away G →+* AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
        IsLocalization.Away.lift G
          (g := MvPolynomial.eval₂Hom
            (s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C))
            ![AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q),
              s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X)])
          (by
            have hG_map : MvPolynomial.eval₂Hom
                (s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C))
                ![AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q),
                  s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X)] G =
                s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Q) := by
              dsimp only [G, Q]
              rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, map_sub, map_pow,
                  map_sub, map_pow]
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero, RingHom.comp_apply]
            rw [hG_map]
            exact (IsLocalization.Away.algebraMap_isUnit Q).map _)
      let W_laur : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ)) :=
        fun i => wnMap p n φ_loc (W i)
      have hx_ne := rat2_laurent_split_poly_global_infinite_res_Wn v p hHensel hNontriv hFinRes
        (show 1 ≤ 2 by decide) hn one_ne_zero hα_inj (fun j => by fin_cases j <;> decide) hQ_split W_laur
      -- Stratum 2: `x = 0` via Wave 9's `rat1_general_global_finite_union_cosets_Wn` (`E = L`)!
      let φ_x0 : Localization.Away G →+* Localization.Away Q :=
        IsLocalization.Away.lift G
          (g := MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C)
            ![0, algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X])
          (by
            have hG_map : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C)
                ![0, algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X] G =
                algebraMap (Polynomial L) (Localization.Away Q) Q := by
              dsimp only [G, Q]; simp
            rw [hG_map]; exact IsLocalization.Away.algebraMap_isUnit Q)
      let W_x0 : Fin mw → Wn p n (Localization.Away Q) := fun i => wnMap p n φ_x0 (W i)
      have hQ_split_id : Q.map (algebraMap L L) =
          Polynomial.C (1 : L) * ∏ j : Fin 2, (Polynomial.X - Polynomial.C (![s, -s] j)) ^ (![1, 1] j) := by
        simpa [Polynomial.map_id] using hQ_split
      have hx_0 : IsFiniteUnionAffineCosetsWn p fun ξ =>
          ∃ (y : L) (hy : Q.eval y ≠ 0), ∀ i : Fin mw, WnEq p n (locWnEval p (W_x0 i) hy) (ξ i) := by
        obtain ⟨N, S, a, hiff⟩ := rat1_general_global_finite_union_cosets_Wn (L := L) (E := L) v v p
          (fun _ => rfl) hHensel hHensel hNontriv hFinRes (show 1 ≤ 2 by decide) hn one_ne_zero hα_inj
          (fun j => by fin_cases j <;> decide) hQ_split_id W_x0 {y : L | Q.eval y ≠ 0} (fun _ hy => hy)
          (fun y₀ hy₀ y hball =>
            (eval_G_ball_const_val (L := L) (E := L) v v (fun _ => rfl) (show 1 ≤ 2 by decide) one_ne_zero
              (fun j => by fin_cases j <;> decide) hQ_split_id hy₀ le_rfl (by simpa using hball)).1)
        exact ⟨N, S, a, hiff⟩
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hx_ne hx_0)
      have hQ_ev : ∀ x y : L, MvPolynomial.eval ![x, y] G = Q.eval y := fun x y => by
        dsimp only [G, Q]; simp
      have hW_laur_ev : ∀ (x y : L) (hx : x ≠ 0) (hy : Q.eval y ≠ 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin mw),
          mvLaurent1LocWnEval p (W_laur i) hx hy = mvPolyLocWnEval p (W i) hG := fun x y hx hy hG i => by
        ext k; dsimp only [mvLaurent1LocWnEval, W_laur]; rw [coeff_wnMap, coeff_wnMap, coeff_mvPolyLocWnEval]
        have hcomp : (mvLaurent1LocEvalHom x hx y hy).comp φ_loc = mvPolyLocEvalHom ![x, y] hG := by
          apply IsLocalization.ringHom_ext (Submonoid.powers G)
          apply MvPolynomial.ringHom_ext'
          · apply RingHom.ext; intro c
            simp only [RingHom.comp_apply, φ_loc, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_C,
              mvPolyLocEvalHom, MvPolynomial.eval_C, mvLaurent1LocEvalHom, s0Hom, AddMonoidAlgebra.singleZeroRingHom_apply]
            change mvLaurentEval ![x] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom y hy)
              (AddMonoidAlgebra.single 0 (algebraMap (Polynomial L) (Localization.Away Q) (Polynomial.C c)))) = c
            rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]
            simp [locEvalHom, IsLocalization.Away.lift_eq]
          · intro j
            simp only [RingHom.comp_apply, φ_loc, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X',
              mvPolyLocEvalHom, MvPolynomial.eval_X, mvLaurent1LocEvalHom]
            fin_cases j
            · change mvLaurentEval ![x] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom y hy)
                (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q))) = x
              rw [AddMonoidAlgebra.mapRingHom_single, map_one, mvLaurentEval_single, Fin.prod_univ_one]; simp
            · change mvLaurentEval ![x] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom y hy)
                (s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X))) = y
              change mvLaurentEval ![x] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom y hy)
                (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X))) = y
              rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]
              simp [locEvalHom, IsLocalization.Away.lift_eq]
        exact congrArg (fun φ => φ ((W i).coeff k)) hcomp
      have hW_x0_ev : ∀ (y : L) (hy : Q.eval y ≠ 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0) (i : Fin mw),
          locWnEval p (W_x0 i) hy = mvPolyLocWnEval p (W i) hG := fun y hy hG i => by
        ext k; rw [coeff_locWnEval, coeff_mvPolyLocWnEval]; dsimp only [W_x0]; rw [coeff_wnMap]
        have hcomp : (locEvalHom y hy).comp φ_x0 = mvPolyLocEvalHom ![0, y] hG := by
          apply IsLocalization.ringHom_ext (Submonoid.powers G)
          apply MvPolynomial.ringHom_ext'
          · apply RingHom.ext; intro c
            simp [φ_x0, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
          · intro j; fin_cases j <;> simp [φ_x0, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
        exact congrArg (fun φ => φ ((W i).coeff k)) hcomp
      constructor
      · rintro (⟨x, y, hx, hy, hsol⟩ | ⟨y, hy, hsol⟩)
        · have hG : MvPolynomial.eval ![x, y] G ≠ 0 := by rw [hQ_ev]; exact hy
          exact ⟨x, y, hG, fun i => by rw [← hW_laur_ev x y hx hy hG i]; exact hsol i⟩
        · have hG : MvPolynomial.eval ![0, y] G ≠ 0 := by rw [hQ_ev]; exact hy
          exact ⟨0, y, hG, fun i => by rw [← hW_x0_ev y hy hG i]; exact hsol i⟩
      · rintro ⟨x, y, hG, hsol⟩
        have hy : Q.eval y ≠ 0 := by rw [← hQ_ev x y]; exact hG
        by_cases hx : x = 0
        · right; refine ⟨y, hy, fun i => ?_⟩
          have hG0 : MvPolynomial.eval ![0, y] G ≠ 0 := by rw [hQ_ev]; exact hy
          rw [hW_x0_ev y hy hG0 i, mvPolyLocWnEval_congr p (W i) hG0 hG (by rw [hx])]; exact hsol i
        · left; exact ⟨x, y, hx, hy, fun i => by rw [hW_laur_ev x y hx hy hG i]; exact hsol i⟩
    · -- `β` is NOT a square in `L`:
      -- Helper for a single 2D or 1D monomial-dominated region on `G = Y² - β`:
      have hG_eval2 : ∀ (D : Set (Fin 2 → L)),
          (∀ q ∈ D, q 0 ≠ 0 ∧ q 1 ≠ 0) →
          (∀ q₀ ∈ D, ∀ q : Fin 2 → L, (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D) →
          ((∀ q ∈ D, 2 * addVal v (q 1) < addVal v β) ∨ (∀ q ∈ D, addVal v β < 2 * addVal v (q 1))) →
          IsFiniteUnionAffineCosetsWn p fun ξ =>
            ∃ (q : Fin 2 → L) (_ : q ∈ D) (hG : MvPolynomial.eval ![q 0, q 1] G ≠ 0),
              ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
        intro D hD_nz hD_inv hdom_case
        let ψ2 : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
        have haev : MvPolynomial.aeval ψ2 G =
            AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) := by
          dsimp only [G]; rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp only [ψ2, Matrix.cons_val_one, Matrix.cons_val_zero, sq, AddMonoidAlgebra.single_mul_single, mul_one]
          have h0 : ![(0 : ℤ), 1] + ![(0 : ℤ), 1] = ![(0 : ℤ), 2] := by funext j; fin_cases j <;> simp
          have h00 : (0 : Fin 2 → ℤ) = ![(0 : ℤ), 0] := by funext j; fin_cases j <;> rfl
          rw [h0, sub_eq_add_neg]; change _ + -AddMonoidAlgebra.single (0 : Fin 2 → ℤ) β = _
          rw [h00, ← AddMonoidAlgebra.single_neg]
        have hdom : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2 G) D := by
          rw [haev]
          rcases hdom_case with hlt | hgt
          · have hsum : AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) =
                AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) +
                  ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) := by simp
            rw [hsum]
            refine isTermwiseMonomialDom_single_add_sum v _ 1 one_ne_zero ![(0 : ℤ), 2]
              (fun _ => -β) (fun _ => ![(0 : ℤ), 0]) D fun q hq _ _ => Or.inr (by
                unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
                simp [addVal_one v, addVal_neg v β]; linarith [hlt q hq])
          · rw [add_comm]
            have hsum : AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) + AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) =
                AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) +
                  ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) := by simp
            rw [hsum]
            refine isTermwiseMonomialDom_single_add_sum v _ (-β) (neg_ne_zero.mpr hβ0) ![(0 : ℤ), 0]
              (fun _ => 1) (fun _ => ![(0 : ℤ), 2]) D fun q hq _ _ => Or.inr (by
                unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
                simp [addVal_one v, addVal_neg v β]; linarith [hgt q hq])
        have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ2
          (MvPolynomial.aeval ψ2 G) 1 1 (by rw [mul_one, pow_one]) D
          (fun q hq j => by fin_cases j <;> [exact (hD_nz q hq).1; exact (hD_nz q hq).2]) hD_inv hdom W
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
        have hpt2 : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) = ![q 0, q 1] := fun q => by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
            rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
          · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1
            rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        constructor
        · rintro ⟨q, hq, hG1, hsol⟩
          have hG2 : MvPolynomial.eval ![q 0, q 1] G ≠ 0 := by rwa [← hpt2 q]
          exact ⟨q, hq, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt2 q)]; exact hsol i⟩
        · rintro ⟨q, hq, hG2, hsol⟩
          have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) G ≠ 0 := by rwa [hpt2 q]
          exact ⟨q, hq, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt2 q)]; exact hsol i⟩
      have hG_eval_x0 : ∀ (D : Set (Fin 1 → L)),
          (∀ q ∈ D, q 0 ≠ 0) →
          (∀ q₀ ∈ D, ∀ q : Fin 1 → L, (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D) →
          ((∀ q ∈ D, 2 * addVal v (q 0) < addVal v β) ∨ (∀ q ∈ D, addVal v β < 2 * addVal v (q 0))) →
          IsFiniteUnionAffineCosetsWn p fun ξ =>
            ∃ (q : Fin 1 → L) (_ : q ∈ D) (hG : MvPolynomial.eval ![0, q 0] G ≠ 0),
              ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
        intro D hD_nz hD_inv hdom_case
        let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
        have haev : MvPolynomial.aeval ψ_x0 G =
            AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by
          dsimp only [G]; rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp only [ψ_x0, Matrix.cons_val_one, Matrix.cons_val_zero, sq, AddMonoidAlgebra.single_mul_single, mul_one]
          have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          have h0 : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
          rw [h2, sub_eq_add_neg]; change _ + -AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
          rw [h0, ← AddMonoidAlgebra.single_neg]
        have hdom : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_x0 G) D := by
          rw [haev]
          rcases hdom_case with hlt | hgt
          · have hsum : AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) =
                AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) +
                  ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by simp
            rw [hsum]
            refine isTermwiseMonomialDom_single_add_sum v _ 1 one_ne_zero ![(2 : ℤ)]
              (fun _ => -β) (fun _ => ![(0 : ℤ)]) D fun q hq _ _ => Or.inr (by
                unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]
                simp [addVal_one v, addVal_neg v β]; linarith [hlt q hq])
          · rw [add_comm]
            have hsum : AddMonoidAlgebra.single ![(0 : ℤ)] (-β) + AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) =
                AddMonoidAlgebra.single ![(0 : ℤ)] (-β) +
                  ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) := by simp
            rw [hsum]
            refine isTermwiseMonomialDom_single_add_sum v _ (-β) (neg_ne_zero.mpr hβ0) ![(0 : ℤ)]
              (fun _ => 1) (fun _ => ![(2 : ℤ)]) D fun q hq _ _ => Or.inr (by
                unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]
                simp [addVal_one v, addVal_neg v β]; linarith [hgt q hq])
        have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_x0
          (MvPolynomial.aeval ψ_x0 G) 1 1 (by rw [mul_one, pow_one]) D
          (fun q hq j => by rw [Subsingleton.elim j 0]; exact hD_nz q hq) hD_inv hdom W
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
        have hptx : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, q 0] := fun q => by
          funext i; fin_cases i
          · simp [ψ_x0, mvLaurentEval]
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0
            rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
        constructor
        · rintro ⟨q, hq, hG1, hsol⟩
          have hG2 : MvPolynomial.eval ![0, q 0] G ≠ 0 := by rwa [← hptx q]
          exact ⟨q, hq, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hptx q)]; exact hsol i⟩
        · rintro ⟨q, hq, hG2, hsol⟩
          have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) G ≠ 0 := by rwa [hptx q]
          exact ⟨q, hq, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG2 (hptx q)]; exact hsol i⟩
      -- Axis `y = 0` (`x ≠ 0` and `(0, 0)`): `G(x, 0) = -β ≠ 0`!
      have hy0_axis : IsFiniteUnionAffineCosetsWn p fun ξ =>
          ∃ (x : L) (hG : MvPolynomial.eval ![x, 0] G ≠ 0),
            ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
        let D1 : Set (Fin 1 → L) := {q | q 0 ≠ 0}
        have hD1_nz : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq
        have hD1_inv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
            (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb => by
          change q 0 ≠ 0
          have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
          rw [hrew]; exact (addVal_add_eq_of_hasValGt v hq₀ (hb 0)).1
        let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
        have hdom_y0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_y0 G) D1 := by
          have haev : MvPolynomial.aeval ψ_y0 G = AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (-β) := by
            dsimp only [G]; rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
            simp [ψ_y0, AddMonoidAlgebra.single_neg]
          rw [haev]; exact isTermwiseMonomialDom_single v (neg_ne_zero.mpr hβ0) 0 D1
        have hxne := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_y0
          (MvPolynomial.aeval ψ_y0 G) 1 1 (by rw [mul_one, pow_one]) D1 hD1_nz hD1_inv hdom_y0 W
        have h00_ne : MvPolynomial.eval ![(0 : L), 0] G ≠ 0 := by dsimp only [G]; simp [hβ0]
        have h00 := isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) h00_ne)
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hxne h00)
        have hpty : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_y0 i)) = ![q 0, 0] := fun q => by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0
            rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
          · simp [ψ_y0, mvLaurentEval]
        constructor
        · rintro (⟨q, _, hG1, hsol⟩ | hsol)
          · have hG2 : MvPolynomial.eval ![q 0, 0] G ≠ 0 := by rwa [← hpty q]
            exact ⟨q 0, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpty q)]; exact hsol i⟩
          · exact ⟨0, h00_ne, hsol⟩
        · rintro ⟨x, hG, hsol⟩
          by_cases hx : x = 0
          · right; exact fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG h00_ne (by rw [hx])]; exact hsol i
          · left
            have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x] (ψ_y0 i)) G ≠ 0 := by
              rw [hpty ![x]]; exact hG
            refine ⟨![x], hx, hG1, fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpty ![x]]; rfl)]; exact hsol i
      -- Outer (`2 v(y) < v(β)`) and Inner (`2 v(y) > v(β)`) regions (for both `x ≠ 0` and `x = 0`):
      let D2_lt : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 2 * addVal v (q 1) < addVal v β}
      let D2_gt : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v β < 2 * addVal v (q 1)}
      let D1_lt : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ 2 * addVal v (q 0) < addVal v β}
      let D1_gt : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ addVal v β < 2 * addVal v (q 0)}
      have h2_lt := hG_eval2 D2_lt (fun q hq => ⟨hq.1, hq.2.1⟩) (fun q₀ hq₀ q hb => by
        have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
        have h1 := addVal_add_eq_of_hasValGt v hq₀.2.1 (hb 1)
        have hr0 : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
        have hr1 : q 1 = q₀ 1 + (q 1 - q₀ 1) := by ring
        rw [← hr0] at h0; rw [← hr1] at h1
        exact ⟨h0.1, h1.1, by rw [h1.2]; exact hq₀.2.2⟩) (Or.inl fun _ hq => hq.2.2)
      have h2_gt := hG_eval2 D2_gt (fun q hq => ⟨hq.1, hq.2.1⟩) (fun q₀ hq₀ q hb => by
        have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
        have h1 := addVal_add_eq_of_hasValGt v hq₀.2.1 (hb 1)
        have hr0 : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
        have hr1 : q 1 = q₀ 1 + (q 1 - q₀ 1) := by ring
        rw [← hr0] at h0; rw [← hr1] at h1
        exact ⟨h0.1, h1.1, by rw [h1.2]; exact hq₀.2.2⟩) (Or.inr fun _ hq => hq.2.2)
      have h1_lt := hG_eval_x0 D1_lt (fun q hq => hq.1) (fun q₀ hq₀ q hb => by
        have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
        have hr0 : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
        rw [← hr0] at h0; exact ⟨h0.1, by rw [h0.2]; exact hq₀.2⟩) (Or.inl fun _ hq => hq.2)
      have h1_gt := hG_eval_x0 D1_gt (fun q hq => hq.1) (fun q₀ hq₀ q hb => by
        have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
        have hr0 : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
        rw [← hr0] at h0; exact ⟨h0.1, by rw [h0.2]; exact hq₀.2⟩) (Or.inr fun _ hq => hq.2)
      -- Middle sphere `2 * addVal v y = addVal v β`: either empty OR `β = δ² β'` with `β' ∈ 𝒪_Lˣ` non-square!
      have hmid : IsFiniteUnionAffineCosetsWn p fun ξ =>
          ∃ (x y : L) (_ : y ≠ 0) (_ : 2 * addVal v y = addVal v β) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
            ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
        by_cases heven : ∃ δ : L, δ ≠ 0 ∧ 2 * addVal v δ = addVal v β
        · obtain ⟨δ, hδ_ne, hδ_val⟩ := heven
          let β' : L := β * (δ ^ 2)⁻¹
          have hβ'_ne : β' ≠ 0 := mul_ne_zero hβ0 (inv_ne_zero (pow_ne_zero 2 hδ_ne))
          have hβ'_val : addVal v β' = 0 := by
            dsimp only [β']; rw [addVal_mul v hβ0 (inv_ne_zero (pow_ne_zero 2 hδ_ne)),
              BoundedASOverR1.addVal_inv v (pow_ne_zero 2 hδ_ne), addVal_pow v hδ_ne 2]; push_cast; linarith
          -- Because `β` is NOT a square and `IsHenselianVal v` + `p ≠ 2`, for EVERY `r ∈ 𝒪_L`, `r² - β' ∈ 𝒪_Lˣ`!
          have hunit_r : ∀ r : L, HasValGe v r 0 → r ^ 2 - β' ≠ 0 ∧ addVal v (r ^ 2 - β') = 0 := by
            intro r hr
            have hge : HasValGe v (r ^ 2 - β') 0 := by
              rw [sub_eq_add_neg]; refine CoupledAS.hasValGe_add v ?_ (CoupledAS.hasValGe_neg v (Or.inr (le_of_eq hβ'_val.symm)))
              rw [sq]; simpa [zero_add] using CoupledAS.hasValGe_mul v hr hr
            have hnot_gt : ¬ HasValGt v (r ^ 2 - β') 0 := by
              intro hgt
              -- If `r² - β' ∈ 𝔪_L`, then `r ∈ 𝒪_Lˣ` so `2 r ∈ 𝒪_Lˣ`, so Hensel yields a root `s' ∈ 𝒪_L` of `X² - β'`!
              have hr_not_gt : ¬ HasValGt v r 0 := by
                intro hrg
                have hr2_gt : HasValGt v (r ^ 2) 0 := by
                  rw [sq]; have := hasValGt_mul_of_ge_gt v hr hrg; rwa [zero_add] at this
                have hβ'_gt : HasValGt v β' 0 := by
                  have hrew : β' = r ^ 2 - (r ^ 2 - β') := by ring
                  rw [hrew, sub_eq_add_neg]; exact hasValGt_add v hr2_gt (hasValGt_neg v hgt)
                have := hβ'_gt.resolve_left hβ'_ne; linarith
              have hr_ne : r ≠ 0 := fun h0 => hr_not_gt (Or.inl h0)
              have hr_val : addVal v r = 0 := le_antisymm
                (by by_contra hlt; exact hr_not_gt (Or.inr (not_le.mp hlt))) (hr.resolve_left hr_ne)
              have h2r_ne : (2 * r : L) ≠ 0 := mul_ne_zero h2u.1 hr_ne
              have h2r_val : addVal v (2 * r) = 0 := by rw [addVal_mul v h2u.1 hr_ne, h2u.2, hr_val, add_zero]
              have h2r_inv_val : addVal v (2 * r)⁻¹ = 0 := by rw [BoundedASOverR1.addVal_inv v h2r_ne, h2r_val, neg_zero]
              let f : Polynomial L := Polynomial.C (2 * r)⁻¹ * ((Polynomial.C r + Polynomial.X) ^ 2 - Polynomial.C β')
              have hf_exp : f = Polynomial.C ((2 * r)⁻¹ * (r ^ 2 - β')) + Polynomial.X + Polynomial.C (2 * r)⁻¹ * Polynomial.X ^ 2 := by
                dsimp only [f]
                have h2c : (Polynomial.C (2 * r)⁻¹ : Polynomial L) * (Polynomial.C (2 : L) * Polynomial.C r) = 1 := by
                  rw [← map_mul, ← map_mul, inv_mul_cancel₀ h2r_ne, map_one]
                have h2p : (2 : Polynomial L) = Polynomial.C 2 := by rw [map_ofNat]
                calc Polynomial.C (2 * r)⁻¹ * ((Polynomial.C r + Polynomial.X) ^ 2 - Polynomial.C β')
                    = Polynomial.C (2 * r)⁻¹ * (Polynomial.C r ^ 2 - Polynomial.C β') +
                      (Polynomial.C (2 * r)⁻¹ * (2 * Polynomial.C r)) * Polynomial.X +
                      Polynomial.C (2 * r)⁻¹ * Polynomial.X ^ 2 := by ring
                  _ = Polynomial.C ((2 * r)⁻¹ * (r ^ 2 - β')) + Polynomial.X + Polynomial.C (2 * r)⁻¹ * Polynomial.X ^ 2 := by
                      rw [h2p, h2c, one_mul, ← map_pow, ← map_sub, ← map_mul]
              have hf_int : ∀ j, HasValGe v (f.coeff j) 0 := fun j => by
                rw [hf_exp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
                    Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v ?_ ?_) ?_
                · split_ifs
                  · simpa [zero_add] using CoupledAS.hasValGe_mul v (Or.inr (le_of_eq h2r_inv_val.symm)) (hasValGt_imp_hasValGe v hgt)
                  · exact Or.inl rfl
                · split_ifs; exacts [Or.inr (le_of_eq (addVal_one v).symm), Or.inl rfl]
                · split_ifs
                  · rw [mul_one]; exact Or.inr (le_of_eq h2r_inv_val.symm)
                  · rw [mul_zero]; exact Or.inl rfl
              have hfr_gt : HasValGt v (f.eval 0) 0 := by
                dsimp only [f]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
                  Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero]
                simpa [zero_add] using hasValGt_mul_of_ge_gt v (Or.inr (le_of_eq h2r_inv_val.symm)) hgt
              have hfd_unit : HasValGt v (f.derivative.eval 0 - 1) 0 := by
                have hder : f.derivative.eval 0 = 1 := by
                  rw [hf_exp, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C,
                      Polynomial.derivative_X, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
                  simp
                rw [hder, sub_self]; exact Or.inl rfl
              obtain ⟨w', _, hw'_root⟩ := hHenselVal f hf_int hfr_gt hfd_unit
              apply hsq; refine ⟨δ * (r + w'), ?_⟩
              have hs'2 : (r + w') ^ 2 = β' := by
                dsimp only [f] at hw'_root
                simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
                  Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X] at hw'_root
                exact sub_eq_zero.mp ((mul_eq_zero.mp hw'_root).resolve_left (inv_ne_zero h2r_ne))
              rw [mul_pow, hs'2]; dsimp only [β']; field_simp [pow_ne_zero 2 hδ_ne]
            have hne : r ^ 2 - β' ≠ 0 := fun h0 => hnot_gt (Or.inl h0)
            exact ⟨hne, le_antisymm (by by_contra hlt; exact hnot_gt (Or.inr (not_le.mp hlt))) (hge.resolve_left hne)⟩
          -- Now cover `2 v(y) = v(β)` (i.e. `y = δ * (r + w)`, `r ∈ R`, `w ∈ 𝔪_L`) by finitely many `r ∈ R`!
          obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
          have hcell : ∀ r ∈ R, IsFiniteUnionAffineCosetsWn p fun ξ =>
              ∃ (x w : L) (_ : HasValGt v w 0) (hG : MvPolynomial.eval ![x, δ * (r + w)] G ≠ 0),
                ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
            intro r hr
            have hru := hunit_r r (hR_int r hr)
            -- `G(x, δ * (r + w)) = δ² * ((r² - β') + 2 r w + w²)`: dominated by `δ² (r² - β')` on `w ∈ 𝔪_L`!
            have hc0_ne : δ ^ 2 * (r ^ 2 - β') ≠ 0 := mul_ne_zero (pow_ne_zero 2 hδ_ne) hru.1
            have hc0_val : addVal v (δ ^ 2 * (r ^ 2 - β')) = 2 * addVal v δ := by
              rw [addVal_mul v (pow_ne_zero 2 hδ_ne) hru.1, addVal_pow v hδ_ne 2, hru.2]; push_cast; ring
            -- 4 strata on `(x, w) ∈ L × 𝔪_L`: `(x≠0, w≠0)`, `(x=0, w≠0)`, `(x≠0, w=0)`, `(0, 0)`!
            let D2r : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ HasValGt v (q 1) 0}
            have hD2r_nz : ∀ q ∈ D2r, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1]
            have hD2r_inv : ∀ q₀ ∈ D2r, ∀ q : Fin 2 → L,
                (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D2r := fun q₀ hq₀ q hb => by
              have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
              have h1 := addVal_add_eq_of_hasValGt v hq₀.2.1 (hb 1)
              have hr0 : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
              have hr1 : q 1 = q₀ 1 + (q 1 - q₀ 1) := by ring
              rw [← hr0] at h0; rw [← hr1] at h1
              exact ⟨h0.1, h1.1, Or.inr (by rw [h1.2]; exact hq₀.2.2.resolve_left hq₀.2.1)⟩
            let ψ2r : Fin 2 → MvLaurent 2 L :=
              ![AddMonoidAlgebra.single ![1, 0] 1,
                AddMonoidAlgebra.single ![0, 0] (δ * r) + AddMonoidAlgebra.single ![0, 1] δ]
            have haev2r : MvPolynomial.aeval ψ2r G =
                AddMonoidAlgebra.single ![(0 : ℤ), 0] (δ ^ 2 * (r ^ 2 - β')) +
                (AddMonoidAlgebra.single ![(0 : ℤ), 1] (2 * δ ^ 2 * r) +
                 AddMonoidAlgebra.single ![(0 : ℤ), 2] (δ ^ 2)) := by
              dsimp only [G, ψ2r]
              rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
              conv_lhs => rw [sq, add_mul, mul_add, mul_add, AddMonoidAlgebra.single_mul_single,
                AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
              have h00 : ![(0 : ℤ), 0] + ![(0 : ℤ), 0] = ![(0 : ℤ), 0] := by funext j; fin_cases j <;> simp
              have h01 : ![(0 : ℤ), 0] + ![(0 : ℤ), 1] = ![(0 : ℤ), 1] := by funext j; fin_cases j <;> simp
              have h10 : ![(0 : ℤ), 1] + ![(0 : ℤ), 0] = ![(0 : ℤ), 1] := by funext j; fin_cases j <;> simp
              have h11 : ![(0 : ℤ), 1] + ![(0 : ℤ), 1] = ![(0 : ℤ), 2] := by funext j; fin_cases j <;> simp
              have hz0 : (0 : Fin 2 → ℤ) = ![(0 : ℤ), 0] := by funext j; fin_cases j <;> rfl
              rw [h00, h01, h10, h11]
              change _ - AddMonoidAlgebra.single (0 : Fin 2 → ℤ) β = _
              rw [hz0, sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
              have hrel : δ * r * (δ * r) + -β = δ ^ 2 * (r ^ 2 - β') := by
                dsimp only [β']; field_simp [pow_ne_zero 2 hδ_ne]; ring
              have hrel2 : δ * r * δ + δ * (δ * r) = 2 * δ ^ 2 * r := by ring
              have hrel3 : δ * δ = δ ^ 2 := by ring
              rw [hrel3]
              calc AddMonoidAlgebra.single ![(0 : ℤ), 0] (δ * r * (δ * r)) +
                    AddMonoidAlgebra.single ![(0 : ℤ), 1] (δ * r * δ) +
                    (AddMonoidAlgebra.single ![(0 : ℤ), 1] (δ * (δ * r)) +
                      AddMonoidAlgebra.single ![(0 : ℤ), 2] (δ ^ 2)) +
                    AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β)
                  = (AddMonoidAlgebra.single ![(0 : ℤ), 0] (δ * r * (δ * r)) +
                      AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β)) +
                    ((AddMonoidAlgebra.single ![(0 : ℤ), 1] (δ * r * δ) +
                      AddMonoidAlgebra.single ![(0 : ℤ), 1] (δ * (δ * r))) +
                      AddMonoidAlgebra.single ![(0 : ℤ), 2] (δ ^ 2)) := by abel
                _ = AddMonoidAlgebra.single ![(0 : ℤ), 0] (δ ^ 2 * (r ^ 2 - β')) +
                    (AddMonoidAlgebra.single ![(0 : ℤ), 1] (2 * δ ^ 2 * r) +
                      AddMonoidAlgebra.single ![(0 : ℤ), 2] (δ ^ 2)) := by
                    rw [← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add, hrel, hrel2]
            have hdom2r : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2r G) D2r := by
              rw [haev2r]
              have hsum : AddMonoidAlgebra.single ![(0 : ℤ), 0] (δ ^ 2 * (r ^ 2 - β')) +
                  (AddMonoidAlgebra.single ![(0 : ℤ), 1] (2 * δ ^ 2 * r) +
                    AddMonoidAlgebra.single ![(0 : ℤ), 2] (δ ^ 2)) =
                  AddMonoidAlgebra.single ![(0 : ℤ), 0] (δ ^ 2 * (r ^ 2 - β')) +
                    ∑ i : Fin 2, AddMonoidAlgebra.single (![![(0 : ℤ), 1], ![(0 : ℤ), 2]] i)
                      (![2 * δ ^ 2 * r, δ ^ 2] i) := by rw [Fin.sum_univ_two]; rfl
              rw [hsum]
              refine isTermwiseMonomialDom_single_add_sum v _ _ hc0_ne ![(0 : ℤ), 0]
                (fun i => ![2 * δ ^ 2 * r, δ ^ 2] i) (fun i => ![![(0 : ℤ), 1], ![(0 : ℤ), 2]] i) D2r fun q hq i _ => ?_
              have hw_pos : 0 < addVal v (q 1) := hq.2.2.resolve_left hq.2.1
              fin_cases i
              · by_cases hr0 : r = 0
                · left; simp [hr0]
                · right
                  have hr_nn : 0 ≤ addVal v r := (hR_int r hr).resolve_left hr0
                  unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
                  simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
                    zero_mul, one_mul, zero_add, add_zero, hc0_val]
                  have hne_c : 2 * δ ^ 2 * r ≠ 0 := mul_ne_zero (mul_ne_zero h2u.1 (pow_ne_zero 2 hδ_ne)) hr0
                  rw [addVal_mul v (mul_ne_zero h2u.1 (pow_ne_zero 2 hδ_ne)) hr0,
                      addVal_mul v h2u.1 (pow_ne_zero 2 hδ_ne), h2u.2, addVal_pow v hδ_ne 2]
                  push_cast; linarith
              · right
                unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
                simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat,
                  zero_mul, zero_add, add_zero, hc0_val, addVal_pow v hδ_ne 2]
                push_cast; linarith
            have hc2r := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ2r
              (MvPolynomial.aeval ψ2r G) 1 1 (by rw [mul_one, pow_one]) D2r hD2r_nz hD2r_inv hdom2r W
            -- Stratum `x = 0, w ∈ 𝔪_L \ {0}`:
            let D1w : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ HasValGt v (q 0) 0}
            have hD1w_nz : ∀ q ∈ D1w, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1
            have hD1w_inv : ∀ q₀ ∈ D1w, ∀ q : Fin 1 → L,
                (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1w := fun q₀ hq₀ q hb => by
              have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
              have hr0 : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
              rw [← hr0] at h0; exact ⟨h0.1, Or.inr (by rw [h0.2]; exact hq₀.2.resolve_left hq₀.1)⟩
            let ψ1w : Fin 2 → MvLaurent 1 L :=
              ![0, AddMonoidAlgebra.single ![0] (δ * r) + AddMonoidAlgebra.single ![1] δ]
            have hdom1w : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ1w G) D1w := by
              have haev1w : MvPolynomial.aeval ψ1w G =
                  AddMonoidAlgebra.single ![(0 : ℤ)] (δ ^ 2 * (r ^ 2 - β')) +
                  ∑ i : Fin 2, AddMonoidAlgebra.single (![![(1 : ℤ)], ![(2 : ℤ)]] i) (![2 * δ ^ 2 * r, δ ^ 2] i) := by
                rw [Fin.sum_univ_two]; dsimp only [G, ψ1w]
                rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
                simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
                conv_lhs => rw [sq, add_mul, mul_add, mul_add, AddMonoidAlgebra.single_mul_single,
                  AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
                have h00 : ![(0 : ℤ)] + ![(0 : ℤ)] = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
                have h01 : ![(0 : ℤ)] + ![(1 : ℤ)] = ![(1 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
                have h10 : ![(1 : ℤ)] + ![(0 : ℤ)] = ![(1 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
                have h11 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
                have hz0 : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
                rw [h00, h01, h10, h11]
                change _ - AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
                rw [hz0, sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
                have hrel : δ * r * (δ * r) + -β = δ ^ 2 * (r ^ 2 - β') := by
                  dsimp only [β']; field_simp [pow_ne_zero 2 hδ_ne]; ring
                have hrel2 : δ * r * δ + δ * (δ * r) = 2 * δ ^ 2 * r := by ring
                have hrel3 : δ * δ = δ ^ 2 := by ring
                rw [hrel3]
                calc AddMonoidAlgebra.single ![(0 : ℤ)] (δ * r * (δ * r)) +
                      AddMonoidAlgebra.single ![(1 : ℤ)] (δ * r * δ) +
                      (AddMonoidAlgebra.single ![(1 : ℤ)] (δ * (δ * r)) +
                        AddMonoidAlgebra.single ![(2 : ℤ)] (δ ^ 2)) +
                      AddMonoidAlgebra.single ![(0 : ℤ)] (-β)
                    = (AddMonoidAlgebra.single ![(0 : ℤ)] (δ * r * (δ * r)) +
                        AddMonoidAlgebra.single ![(0 : ℤ)] (-β)) +
                      ((AddMonoidAlgebra.single ![(1 : ℤ)] (δ * r * δ) +
                        AddMonoidAlgebra.single ![(1 : ℤ)] (δ * (δ * r))) +
                        AddMonoidAlgebra.single ![(2 : ℤ)] (δ ^ 2)) := by abel
                  _ = _ := by
                    rw [← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add, hrel, hrel2]
              rw [haev1w]
              refine isTermwiseMonomialDom_single_add_sum v _ _ hc0_ne ![(0 : ℤ)]
                (fun i => ![2 * δ ^ 2 * r, δ ^ 2] i) (fun i => ![![(1 : ℤ)], ![(2 : ℤ)]] i) D1w fun q hq i _ => ?_
              have hw_pos : 0 < addVal v (q 0) := hq.2.resolve_left hq.1
              fin_cases i
              · by_cases hr0 : r = 0
                · left; simp [hr0]
                · right
                  have hr_nn : 0 ≤ addVal v r := (hR_int r hr).resolve_left hr0
                  unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]
                  simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_zero, Int.cast_one,
                    zero_mul, one_mul, add_zero, hc0_val]
                  rw [addVal_mul v (mul_ne_zero h2u.1 (pow_ne_zero 2 hδ_ne)) hr0,
                      addVal_mul v h2u.1 (pow_ne_zero 2 hδ_ne), h2u.2, addVal_pow v hδ_ne 2]
                  push_cast; linarith
              · right
                unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]
                simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat,
                  zero_mul, add_zero, hc0_val, addVal_pow v hδ_ne 2]
                push_cast; linarith
            have hc1w := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ1w
              (MvPolynomial.aeval ψ1w G) 1 1 (by rw [mul_one, pow_one]) D1w hD1w_nz hD1w_inv hdom1w W
            -- Stratum `w = 0, x ≠ 0` and `(x = 0, w = 0)`:
            let D1x : Set (Fin 1 → L) := {q | q 0 ≠ 0}
            have hD1x_nz : ∀ q ∈ D1x, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq
            have hD1x_inv : ∀ q₀ ∈ D1x, ∀ q : Fin 1 → L,
                (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1x := fun q₀ hq₀ q hb => by
              change q 0 ≠ 0
              have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
              rw [hrew]; exact (addVal_add_eq_of_hasValGt v hq₀ (hb 0)).1
            let ψ1x : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, AddMonoidAlgebra.single 0 (δ * r)]
            have hdom1x : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ1x G) D1x := by
              have haev1x : MvPolynomial.aeval ψ1x G = AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (δ ^ 2 * (r ^ 2 - β')) := by
                dsimp only [G, ψ1x]; rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
                simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sq, AddMonoidAlgebra.single_mul_single, add_zero]
                rw [sub_eq_add_neg]; change AddMonoidAlgebra.single (0 : Fin 1 → ℤ) _ + -AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
                rw [← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_add]
                congr 1; dsimp only [β']; field_simp [pow_ne_zero 2 hδ_ne]; ring
              rw [haev1x]; exact isTermwiseMonomialDom_single v hc0_ne 0 D1x
            have hc1x := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ1x
              (MvPolynomial.aeval ψ1x G) 1 1 (by rw [mul_one, pow_one]) D1x hD1x_nz hD1x_inv hdom1x W
            have h0r_ne : MvPolynomial.eval ![0, δ * (r + 0)] G ≠ 0 := by
              dsimp only [G]; simp only [add_zero, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
                Matrix.cons_val_one, Matrix.cons_val_zero]
              have hrew : (δ * r) ^ 2 - β = δ ^ 2 * (r ^ 2 - β') := by
                dsimp only [β']; field_simp [pow_ne_zero 2 hδ_ne]
              rw [hrew]; exact hc0_ne
            have hc0r := isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) h0r_ne)
            have hall_r := isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hc2r hc1w)
              (isFiniteUnionAffineCosetsWn_or p hc1x hc0r)
            refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall_r
            have hpt2r : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2r i)) = ![q 0, δ * (r + q 1)] := fun q => by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
                rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] (δ * r) + AddMonoidAlgebra.single ![0, 1] δ) = δ * (r + q 1)
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp; ring
            have hpt1w : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ1w i)) = ![0, δ * (r + q 0)] := fun q => by
              funext i; fin_cases i
              · simp [ψ1w, mvLaurentEval]
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0] (δ * r) + AddMonoidAlgebra.single ![1] δ) = δ * (r + q 0)
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_one, Fin.prod_univ_one]; simp; ring
            have hpt1x : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ1x i)) = ![q 0, δ * (r + 0)] := fun q => by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0
                rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
              · change mvLaurentEval q (AddMonoidAlgebra.single 0 (δ * r)) = δ * (r + 0)
                rw [mvLaurentEval_single]; simp
            constructor
            · rintro ((⟨q, hq, hG1, hsol⟩ | ⟨q, hq, hG1, hsol⟩) | (⟨q, _, hG1, hsol⟩ | hsol))
              · have hG2 : MvPolynomial.eval ![q 0, δ * (r + q 1)] G ≠ 0 := by rwa [← hpt2r q]
                exact ⟨q 0, q 1, hq.2.2, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt2r q)]; exact hsol i⟩
              · have hG2 : MvPolynomial.eval ![0, δ * (r + q 0)] G ≠ 0 := by rwa [← hpt1w q]
                exact ⟨0, q 0, hq.2, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt1w q)]; exact hsol i⟩
              · have hG2 : MvPolynomial.eval ![q 0, δ * (r + 0)] G ≠ 0 := by rwa [← hpt1x q]
                exact ⟨q 0, 0, Or.inl rfl, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt1x q)]; exact hsol i⟩
              · exact ⟨0, 0, Or.inl rfl, h0r_ne, hsol⟩
            · rintro ⟨x, w, hw, hG, hsol⟩
              by_cases hx : x = 0
              · by_cases hw0 : w = 0
                · right; right
                  have hpt : ![x, δ * (r + w)] = ![0, δ * (r + 0)] := by rw [hx, hw0]
                  exact fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG h0r_ne hpt]; exact hsol i
                · left; right
                  have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![w] (ψ1w i)) G ≠ 0 := by
                    rw [hpt1w ![w]]; simpa [hx] using hG
                  refine ⟨![w], ⟨hw0, hw⟩, hG1, fun i => ?_⟩
                  rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpt1w ![w], hx]; rfl)]; exact hsol i
              · by_cases hw0 : w = 0
                · right; left
                  have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x] (ψ1x i)) G ≠ 0 := by
                    rw [hpt1x ![x]]; simpa [hw0] using hG
                  refine ⟨![x], hx, hG1, fun i => ?_⟩
                  rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpt1x ![x], hw0]; rfl)]; exact hsol i
                · left; left
                  have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x, w] (ψ2r i)) G ≠ 0 := by
                    rw [hpt2r ![x, w]]; exact hG
                  refine ⟨![x, w], ⟨hx, hw0, hw⟩, hG1, fun i => ?_⟩
                  rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpt2r ![x, w]]; rfl)]; exact hsol i
          let R_unit : Finset L := R.filter fun r => ¬ HasValGt v r 0
          have hR_bi := isFiniteUnionAffineCosetsWn_biUnion p R_unit _ (fun r hr => hcell r (Finset.mem_filter.mp hr).1)
          refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hR_bi
          constructor
          · rintro ⟨r, hr, x, w, hw, hG, hsol⟩
            have hr_mem : r ∈ R := (Finset.mem_filter.mp hr).1
            have hr_not_gt : ¬ HasValGt v r 0 := (Finset.mem_filter.mp hr).2
            have hr_ne : r ≠ 0 := fun h0 => hr_not_gt (Or.inl h0)
            have hr_val : addVal v r = 0 := le_antisymm
              (by by_contra hlt; exact hr_not_gt (Or.inr (not_le.mp hlt))) ((hR_int r hr_mem).resolve_left hr_ne)
            have hrw := addVal_add_eq_of_hasValGt v hr_ne (by rw [hr_val]; exact hw)
            have hy_ne : δ * (r + w) ≠ 0 := mul_ne_zero hδ_ne hrw.1
            have hy_val : 2 * addVal v (δ * (r + w)) = addVal v β := by
              rw [addVal_mul v hδ_ne hrw.1, hrw.2, hr_val, add_zero, hδ_val]
            exact ⟨x, δ * (r + w), hy_ne, hy_val, hG, hsol⟩
          · rintro ⟨x, y, hy, hval, hG, hsol⟩
            have hq_ne : y * δ⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero hδ_ne)
            have hq_val : addVal v (y * δ⁻¹) = 0 := by
              rw [addVal_mul v hy (inv_ne_zero hδ_ne), BoundedASOverR1.addVal_inv v hδ_ne]; linarith
            obtain ⟨r, hr, hwr⟩ := hR_cov (y * δ⁻¹) (Or.inr (le_of_eq hq_val.symm))
            have hr_not_gt : ¬ HasValGt v r 0 := by
              intro hrg
              have hq_gt : HasValGt v (y * δ⁻¹) 0 := by
                have hrew : y * δ⁻¹ = r + (y * δ⁻¹ - r) := by ring
                rw [hrew]; exact hasValGt_add v hrg hwr
              have := hq_gt.resolve_left hq_ne; linarith
            have hy_eq : δ * (r + (y * δ⁻¹ - r)) = y := by field_simp [hδ_ne]; ring
            have hG' : MvPolynomial.eval ![x, δ * (r + (y * δ⁻¹ - r))] G ≠ 0 := by rwa [hy_eq]
            refine ⟨r, Finset.mem_filter.mpr ⟨hr, hr_not_gt⟩, x, y * δ⁻¹ - r, hwr, hG', fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) hG' hG (by rw [hy_eq])]; exact hsol i
        · -- `¬ ∃ δ ≠ 0, 2 v(δ) = v(β)`: middle sphere is EMPTY!
          refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
          constructor
          · exact False.elim
          · rintro ⟨_, y, hy, hval, _, _⟩; exact heven ⟨y, hy, hval⟩
      -- Assemble all strata:
      have hall := isFiniteUnionAffineCosetsWn_or p
        (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p h2_lt h2_gt)
          (isFiniteUnionAffineCosetsWn_or p h1_lt h1_gt))
        (isFiniteUnionAffineCosetsWn_or p hy0_axis hmid)
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
      constructor
      · rintro ((((⟨q, _, hG, hsol⟩ | ⟨q, _, hG, hsol⟩) | (⟨q, _, hG, hsol⟩ | ⟨q, _, hG, hsol⟩))) | (⟨x, hG, hsol⟩ | ⟨x, y, _, _, hG, hsol⟩))
        · exact ⟨q 0, q 1, hG, hsol⟩
        · exact ⟨q 0, q 1, hG, hsol⟩
        · exact ⟨0, q 0, hG, hsol⟩
        · exact ⟨0, q 0, hG, hsol⟩
        · exact ⟨x, 0, hG, hsol⟩
        · exact ⟨x, y, hG, hsol⟩
      · rintro ⟨x, y, hG, hsol⟩
        by_cases hy : y = 0
        · right; left
          have hG0 : MvPolynomial.eval ![x, 0] G ≠ 0 := by
            have hpt : ![x, 0] = ![x, y] := by rw [hy]
            rwa [hpt]
          exact ⟨x, hG0, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG0 hG (by rw [hy])]; exact hsol i⟩
        · rcases lt_trichotomy (2 * addVal v y) (addVal v β) with hlt | heq | hgt
          · by_cases hx : x = 0
            · left; right; left
              have hG0 : MvPolynomial.eval ![0, (![y] : Fin 1 → L) 0] G ≠ 0 := by
                have hpt : ![0, (![y] : Fin 1 → L) 0] = ![x, y] := by rw [hx]; rfl
                rwa [hpt]
              exact ⟨![y], ⟨hy, hlt⟩, hG0, fun i => by
                have hpt : ![0, (![y] : Fin 1 → L) 0] = ![x, y] := by rw [hx]; rfl
                rw [mvPolyLocWnEval_congr p (W i) hG0 hG hpt]; exact hsol i⟩
            · left; left; left
              exact ⟨![x, y], ⟨hx, hy, hlt⟩, hG, hsol⟩
          · right; right; exact ⟨x, y, hy, heq, hG, hsol⟩
          · by_cases hx : x = 0
            · left; right; right
              have hG0 : MvPolynomial.eval ![0, (![y] : Fin 1 → L) 0] G ≠ 0 := by
                have hpt : ![0, (![y] : Fin 1 → L) 0] = ![x, y] := by rw [hx]; rfl
                rwa [hpt]
              exact ⟨![y], ⟨hy, hgt⟩, hG0, fun i => by
                have hpt : ![0, (![y] : Fin 1 → L) 0] = ![x, y] := by rw [hx]; rfl
                rw [mvPolyLocWnEval_congr p (W i) hG0 hG hpt]; exact hsol i⟩
            · left; left; right
              exact ⟨![x, y], ⟨hx, hy, hgt⟩, hG, hsol⟩

/-! ### Part 3B: Complete Diagonal Conics `Y² - α X² - β` & General Odd-Char Conics (`p ≠ 2`) -/

/-- Helper 3B.1: The three strictly monomial-dominated 2D regions of `Y² - α X² - β` (`α, β ≠ 0`). -/
private lemma rat2_diag_conic_monomial_regions_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) {α β : L} (hα : α ≠ 0) (hβ : β ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : x ≠ 0) (_ : y ≠ 0),
        ((2 * addVal v y < addVal v α + 2 * addVal v x ∧ 2 * addVal v y < addVal v β) ∨
         (addVal v α + 2 * addVal v x < 2 * addVal v y ∧ addVal v α + 2 * addVal v x < addVal v β) ∨
         (addVal v β < 2 * addVal v y ∧ addVal v β < addVal v α + 2 * addVal v x)) ∧
        ∃ (hG : MvPolynomial.eval ![x, y] G ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
  let ψ2 : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
  have haev : MvPolynomial.aeval ψ2 G =
      AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) +
      AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α) +
      AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) := by
    dsimp only [G, ψ2]
    rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq, AddMonoidAlgebra.single_mul_single, mul_one]
    have h02 : ![(0 : ℤ), 1] + ![(0 : ℤ), 1] = ![(0 : ℤ), 2] := by funext j; fin_cases j <;> simp
    have h20 : ![(1 : ℤ), 0] + ![(1 : ℤ), 0] = ![(2 : ℤ), 0] := by funext j; fin_cases j <;> simp
    have hz0 : (0 : Fin 2 → ℤ) = ![(0 : ℤ), 0] := by funext j; fin_cases j <;> rfl
    have h020 : ![(0 : ℤ), 0] + ![(2 : ℤ), 0] = ![(2 : ℤ), 0] := by funext j; fin_cases j <;> simp
    rw [h02, h20]
    change AddMonoidAlgebra.single ![(0 : ℤ), 2] 1 -
      AddMonoidAlgebra.single (0 : Fin 2 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ), 0] 1 -
      AddMonoidAlgebra.single (0 : Fin 2 → ℤ) β = _
    rw [hz0, AddMonoidAlgebra.single_mul_single, h020, mul_one, sub_eq_add_neg, sub_eq_add_neg,
        ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
  have hpt2 : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) = ![q 0, q 1] := fun q => by
    funext i; fin_cases i
    · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
    · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
  let D_y : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 2 * addVal v (q 1) < addVal v α + 2 * addVal v (q 0) ∧ 2 * addVal v (q 1) < addVal v β}
  let D_x : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v α + 2 * addVal v (q 0) < 2 * addVal v (q 1) ∧ addVal v α + 2 * addVal v (q 0) < addVal v β}
  let D_b : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v β < 2 * addVal v (q 1) ∧ addVal v β < addVal v α + 2 * addVal v (q 0)}
  have hchart_of : ∀ (D : Set (Fin 2 → L)),
      (∀ q ∈ D, q 0 ≠ 0 ∧ q 1 ≠ 0) →
      (∀ q₀ ∈ D, ∀ q : Fin 2 → L, (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D) →
      IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2 G) D →
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (q : Fin 2 → L) (_ : q ∈ D) (hG : MvPolynomial.eval ![q 0, q 1] G ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := fun D hnz hinv hdom => by
    have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ2
      (MvPolynomial.aeval ψ2 G) 1 1 (by rw [mul_one, pow_one]) D
      (fun q hq j => by fin_cases j <;> [exact (hnz q hq).1; exact (hnz q hq).2]) hinv hdom W
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
    constructor
    · rintro ⟨q, hq, hG1, hsol⟩
      have hG2 : MvPolynomial.eval ![q 0, q 1] G ≠ 0 := by rwa [← hpt2 q]
      exact ⟨q, hq, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt2 q)]; exact hsol i⟩
    · rintro ⟨q, hq, hG2, hsol⟩
      have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) G ≠ 0 := by rwa [hpt2 q]
      exact ⟨q, hq, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt2 q)]; exact hsol i⟩
  have hval_inv : ∀ (q₀ q : Fin 2 → L), q₀ 0 ≠ 0 → q₀ 1 ≠ 0 →
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) →
      q 0 ≠ 0 ∧ addVal v (q 0) = addVal v (q₀ 0) ∧ q 1 ≠ 0 ∧ addVal v (q 1) = addVal v (q₀ 1) := fun q₀ q h0 h1 hb => by
    have ha := addVal_add_eq_of_hasValGt v h0 (hb 0)
    have hb' := addVal_add_eq_of_hasValGt v h1 (hb 1)
    have hr0 : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
    have hr1 : q 1 = q₀ 1 + (q 1 - q₀ 1) := by ring
    rw [← hr0] at ha; rw [← hr1] at hb'; exact ⟨ha.1, ha.2, hb'.1, hb'.2⟩
  have h_y : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (q : Fin 2 → L) (_ : q ∈ D_y) (hG : MvPolynomial.eval ![q 0, q 1] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    refine hchart_of D_y (fun q hq => ⟨hq.1, hq.2.1⟩) (fun q₀ hq₀ q hb => by
      obtain ⟨h0, hv0, h1, hv1⟩ := hval_inv q₀ q hq₀.1 hq₀.2.1 hb
      exact ⟨h0, h1, by rw [hv0, hv1]; exact hq₀.2.2.1, by rw [hv1]; exact hq₀.2.2.2⟩) ?_
    rw [haev]
    have hsum : AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) +
        AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α) + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) =
        AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) +
        ∑ i : Fin 2, AddMonoidAlgebra.single (![![(2 : ℤ), 0], ![(0 : ℤ), 0]] i) (![-α, -β] i) := by
      rw [Fin.sum_univ_two]; simp [add_assoc]
    rw [hsum]
    refine isTermwiseMonomialDom_single_add_sum v _ 1 one_ne_zero ![(0 : ℤ), 2]
      (fun i => ![-α, -β] i) (fun i => ![![(2 : ℤ), 0], ![(0 : ℤ), 0]] i) D_y fun q hq i _ => ?_
    right; fin_cases i <;>
      (unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two];
       simp [addVal_one v, addVal_neg v]; linarith [hq.2.2.1, hq.2.2.2])
  have h_x : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (q : Fin 2 → L) (_ : q ∈ D_x) (hG : MvPolynomial.eval ![q 0, q 1] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    refine hchart_of D_x (fun q hq => ⟨hq.1, hq.2.1⟩) (fun q₀ hq₀ q hb => by
      obtain ⟨h0, hv0, h1, hv1⟩ := hval_inv q₀ q hq₀.1 hq₀.2.1 hb
      exact ⟨h0, h1, by rw [hv0, hv1]; exact hq₀.2.2.1, by rw [hv0]; exact hq₀.2.2.2⟩) ?_
    rw [haev]
    have hsum : AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) +
        AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α) + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) =
        AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α) +
        ∑ i : Fin 2, AddMonoidAlgebra.single (![![(0 : ℤ), 2], ![(0 : ℤ), 0]] i) (![(1 : L), -β] i) := by
      rw [Fin.sum_univ_two]; simp; abel
    rw [hsum]
    refine isTermwiseMonomialDom_single_add_sum v _ (-α) (neg_ne_zero.mpr hα) ![(2 : ℤ), 0]
      (fun i => ![(1 : L), -β] i) (fun i => ![![(0 : ℤ), 2], ![(0 : ℤ), 0]] i) D_x fun q hq i _ => ?_
    right; fin_cases i <;>
      (unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two];
       simp [addVal_one v, addVal_neg v]; linarith [hq.2.2.1, hq.2.2.2])
  have h_b : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (q : Fin 2 → L) (_ : q ∈ D_b) (hG : MvPolynomial.eval ![q 0, q 1] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    refine hchart_of D_b (fun q hq => ⟨hq.1, hq.2.1⟩) (fun q₀ hq₀ q hb => by
      obtain ⟨h0, hv0, h1, hv1⟩ := hval_inv q₀ q hq₀.1 hq₀.2.1 hb
      exact ⟨h0, h1, by rw [hv1]; exact hq₀.2.2.1, by rw [hv0]; exact hq₀.2.2.2⟩) ?_
    rw [haev]
    have hsum : AddMonoidAlgebra.single ![(0 : ℤ), 2] (1 : L) +
        AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α) + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) =
        AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β) +
        ∑ i : Fin 2, AddMonoidAlgebra.single (![![(0 : ℤ), 2], ![(2 : ℤ), 0]] i) (![(1 : L), -α] i) := by
      rw [Fin.sum_univ_two]; simp; abel
    rw [hsum]
    refine isTermwiseMonomialDom_single_add_sum v _ (-β) (neg_ne_zero.mpr hβ) ![(0 : ℤ), 0]
      (fun i => ![(1 : L), -α] i) (fun i => ![![(0 : ℤ), 2], ![(2 : ℤ), 0]] i) D_b fun q hq i _ => ?_
    right; fin_cases i <;>
      (unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two];
       simp [addVal_one v, addVal_neg v]; linarith [hq.2.2.1, hq.2.2.2])
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
    (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p h_y h_x) h_b)
  constructor
  · rintro ((⟨q, hq, hG, hsol⟩ | ⟨q, hq, hG, hsol⟩) | ⟨q, hq, hG, hsol⟩)
    · exact ⟨q 0, q 1, hq.1, hq.2.1, Or.inl hq.2.2, hG, hsol⟩
    · exact ⟨q 0, q 1, hq.1, hq.2.1, Or.inr (Or.inl hq.2.2), hG, hsol⟩
    · exact ⟨q 0, q 1, hq.1, hq.2.1, Or.inr (Or.inr hq.2.2), hG, hsol⟩
  · rintro ⟨x, y, hx, hy, hdom | hdom | hdom, hG, hsol⟩
    · left; left; exact ⟨![x, y], ⟨hx, hy, hdom⟩, hG, hsol⟩
    · left; right; exact ⟨![x, y], ⟨hx, hy, hdom⟩, hG, hsol⟩
    · right; exact ⟨![x, y], ⟨hx, hy, hdom⟩, hG, hsol⟩

/-- Helper 3B.2: 1D axis `c₁ T² + c₀` (`c₁, c₀ ≠ 0`) when `v(c₁) + 2 v(t) ≠ v(c₀)` for all `t ≠ 0`. -/
private lemma rat2_axis_quad_noneven_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L) (ψ : Fin 2 → MvLaurent 1 L) (c₁ c₀ : L) (hc₁ : c₁ ≠ 0) (hc₀ : c₀ ≠ 0)
    (haev : MvPolynomial.aeval ψ G = AddMonoidAlgebra.single ![(2 : ℤ)] c₁ + AddMonoidAlgebra.single ![(0 : ℤ)] c₀)
    (hnoneven : ∀ t : L, t ≠ 0 → addVal v c₁ + 2 * addVal v t ≠ addVal v c₀)
    (W : Fin mw → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (t : L) (_ : t ≠ 0) (hG : MvPolynomial.eval (fun j => mvLaurentEval ![t] (ψ j)) G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  let D_lt : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ addVal v c₁ + 2 * addVal v (q 0) < addVal v c₀}
  let D_gt : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ addVal v c₀ < addVal v c₁ + 2 * addVal v (q 0)}
  have hdom_lt : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ G) D_lt := by
    rw [haev]
    have hsum : AddMonoidAlgebra.single ![(2 : ℤ)] c₁ + AddMonoidAlgebra.single ![(0 : ℤ)] c₀ =
        AddMonoidAlgebra.single ![(2 : ℤ)] c₁ + ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(0 : ℤ)] c₀ := by simp
    rw [hsum]
    refine isTermwiseMonomialDom_single_add_sum v _ c₁ hc₁ ![(2 : ℤ)] (fun _ => c₀) (fun _ => ![(0 : ℤ)]) D_lt
      fun q hq _ _ => Or.inr (by
        unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp; linarith [hq.2])
  have hdom_gt : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ G) D_gt := by
    rw [haev, add_comm]
    have hsum : AddMonoidAlgebra.single ![(0 : ℤ)] c₀ + AddMonoidAlgebra.single ![(2 : ℤ)] c₁ =
        AddMonoidAlgebra.single ![(0 : ℤ)] c₀ + ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(2 : ℤ)] c₁ := by simp
    rw [hsum]
    refine isTermwiseMonomialDom_single_add_sum v _ c₀ hc₀ ![(0 : ℤ)] (fun _ => c₁) (fun _ => ![(2 : ℤ)]) D_gt
      fun q hq _ _ => Or.inr (by
        unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp; linarith [hq.2])
  have hlt := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ
    (MvPolynomial.aeval ψ G) 1 1 (by rw [mul_one, pow_one]) D_lt
    (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1)
    (fun q₀ hq₀ q hb => by
      have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
      have hr : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
      rw [← hr] at h0; exact ⟨h0.1, by rw [h0.2]; exact hq₀.2⟩) hdom_lt W
  have hgt := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ
    (MvPolynomial.aeval ψ G) 1 1 (by rw [mul_one, pow_one]) D_gt
    (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1)
    (fun q₀ hq₀ q hb => by
      have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
      have hr : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
      rw [← hr] at h0; exact ⟨h0.1, by rw [h0.2]; exact hq₀.2⟩) hdom_gt W
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hlt hgt)
  constructor
  · rintro (⟨q, hq, hG, hsol⟩ | ⟨q, hq, hG, hsol⟩)
    · have hqeq : ![q 0] = q := by funext j; rw [Subsingleton.elim j 0]; rfl
      have hG' : MvPolynomial.eval (fun j => mvLaurentEval ![q 0] (ψ j)) G ≠ 0 := by rwa [hqeq]
      exact ⟨q 0, hq.1, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (by rw [hqeq])]; exact hsol i⟩
    · have hqeq : ![q 0] = q := by funext j; rw [Subsingleton.elim j 0]; rfl
      have hG' : MvPolynomial.eval (fun j => mvLaurentEval ![q 0] (ψ j)) G ≠ 0 := by rwa [hqeq]
      exact ⟨q 0, hq.1, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (by rw [hqeq])]; exact hsol i⟩
  · rintro ⟨t, ht, hG, hsol⟩
    rcases lt_or_gt_of_ne (hnoneven t ht) with h1 | h2
    · left; exact ⟨![t], ⟨ht, h1⟩, hG, hsol⟩
    · right; exact ⟨![t], ⟨ht, h2⟩, hG, hsol⟩

/-- Helper 3B.3 (Case A): Diagonal conic `Y² - α X² - β` with BOTH `α, β ∈ 𝒪_Lˣ` (`p ≠ 2`)
via Section 2's smooth projective curve theorem `rat2_projective_smooth_curve_global_Wn`! -/
private lemma rat2_diag_conic_unit_unit_odd_char_Wn [PerfectRing L p]
    (hp2 : p ≠ 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {α β : L} (hα : α ≠ 0 ∧ addVal v α = 0) (hβ : β ≠ 0 ∧ addVal v β = 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  dsimp only
  have h2u := two_is_val_unit v p hp2
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
  have hG_coeff : ∀ d, G.coeff d =
      (if d = Finsupp.single 1 2 then (1 : L) else 0) -
      (if d = Finsupp.single 0 2 then α else 0) -
      (if d = 0 then β else 0) := fun d => by
    dsimp only [G]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C]
    simp [eq_comm]
  have hG_int : ∀ d, HasValGe v (G.coeff d) 0 := fun d => by
    rw [hG_coeff d, sub_eq_add_neg, sub_eq_add_neg]
    refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v ?_ (CoupledAS.hasValGe_neg v ?_)) (CoupledAS.hasValGe_neg v ?_)
    · split_ifs; exacts [Or.inr (le_of_eq (addVal_one v).symm), Or.inl rfl]
    · split_ifs; exacts [Or.inr (le_of_eq hα.2.symm), Or.inl rfl]
    · split_ifs; exacts [Or.inr (le_of_eq hβ.2.symm), Or.inl rfl]
  have hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ 2 := fun d hd => by
    have hne : G.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [hG_coeff d] at hne
    by_cases h1 : d = Finsupp.single 1 2
    · simp [h1]
    · by_cases h0 : d = Finsupp.single 0 2
      · simp [h0]
      · by_cases h2 : d = 0
        · simp [h2]
        · exfalso; apply hne; simp [h1, h0, h2]
  have hd1_ne_d0 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := fun h => by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  have hd1_ne_0 : Finsupp.single (1 : Fin 2) 2 ≠ 0 := fun h => by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  have hd0_ne_0 : Finsupp.single (0 : Fin 2) 2 ≠ 0 := fun h => by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hsupp_G : G.support = {Finsupp.single (1 : Fin 2) 2, Finsupp.single (0 : Fin 2) 2, 0} := by
    ext d; simp only [MvPolynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [hG_coeff d]
    constructor
    · intro hne; by_contra hnot; push Not at hnot; apply hne; simp [hnot.1, hnot.2.1, hnot.2.2]
    · rintro (rfl | rfl | rfl)
      · simp [hd1_ne_d0, hd1_ne_0]
      · simp [hd1_ne_d0.symm, hd0_ne_0, hα.1]
      · simp [hd1_ne_0.symm, hd0_ne_0.symm, hβ.1]
  have hP1_eq : projChart1 2 G = MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α - MvPolynomial.C β * MvPolynomial.X (0 : Fin 2) ^ 2 := by
    rw [projChart1, hsupp_G]
    rw [Finset.sum_insert (by simp [hd1_ne_d0, hd1_ne_0]),
        Finset.sum_insert (by simp [hd0_ne_0]), Finset.sum_singleton]
    have hc1 : G.coeff (Finsupp.single 1 2) = 1 := by rw [hG_coeff]; simp [hd1_ne_d0, hd1_ne_0]
    have hc2 : G.coeff (Finsupp.single 0 2) = -α := by rw [hG_coeff]; simp [hd1_ne_d0.symm, hd0_ne_0]
    have hc3 : G.coeff 0 = -β := by rw [hG_coeff]; simp [hd1_ne_0.symm, hd0_ne_0.symm]
    rw [hc1, hc2, hc3]
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Finsupp.coe_zero, Pi.zero_apply,
      Nat.sub_self, Nat.sub_zero, Finsupp.single_zero, add_zero, zero_add]
    rw [MvPolynomial.monomial_zero', MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
    simp only [Finsupp.prod_single_index, pow_zero, map_neg, MvPolynomial.C_1, one_mul, neg_mul]
    ring
  have hP2_eq : projChart2 2 G = 1 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β * MvPolynomial.X (1 : Fin 2) ^ 2 := by
    rw [projChart2, hsupp_G]
    rw [Finset.sum_insert (by simp [hd1_ne_d0, hd1_ne_0]),
        Finset.sum_insert (by simp [hd0_ne_0]), Finset.sum_singleton]
    have hc1 : G.coeff (Finsupp.single 1 2) = 1 := by rw [hG_coeff]; simp [hd1_ne_d0, hd1_ne_0]
    have hc2 : G.coeff (Finsupp.single 0 2) = -α := by rw [hG_coeff]; simp [hd1_ne_d0.symm, hd0_ne_0]
    have hc3 : G.coeff 0 = -β := by rw [hG_coeff]; simp [hd1_ne_0.symm, hd0_ne_0.symm]
    rw [hc1, hc2, hc3]
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Finsupp.coe_zero, Pi.zero_apply,
      Nat.sub_self, Nat.sub_zero, Finsupp.single_zero, add_zero, zero_add]
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
    simp only [Finsupp.prod_single_index, pow_zero, map_neg, neg_mul]
    ring
  have hsq_lin : ∀ (j : Fin 2) (r : L),
      ((MvPolynomial.C r + MvPolynomial.X j) ^ 2).coeff (Finsupp.single j 1) = 2 * r ∧
      ∀ j' : Fin 2, j' ≠ j → ((MvPolynomial.C r + MvPolynomial.X j) ^ 2).coeff (Finsupp.single j' 1) = 0 := by
    intro j r
    have hexp : (MvPolynomial.C r + MvPolynomial.X j) ^ 2 =
        MvPolynomial.C (r ^ 2) + MvPolynomial.C (2 * r) * MvPolynomial.X j + MvPolynomial.X j ^ 2 := by
      rw [map_pow, map_mul, map_ofNat]; ring
    have hne0 : Finsupp.single j 1 ≠ (0 : Fin 2 →₀ ℕ) := fun h => by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f j) h; simp at this
    have hne2 : Finsupp.single j 1 ≠ Finsupp.single j 2 := fun h => by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f j) h; simp at this
    constructor
    · rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
      simp [hne0.symm, hne2.symm]
    · intro j' hj'
      have hne0' : Finsupp.single j' 1 ≠ (0 : Fin 2 →₀ ℕ) := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f j') h; simp at this
      have hne1' : Finsupp.single j' 1 ≠ Finsupp.single j 1 := fun h => by
        have hval := congrArg (fun f : Fin 2 →₀ ℕ => f j') h
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj'] at hval; exact one_ne_zero hval
      have hne2' : Finsupp.single j' 1 ≠ Finsupp.single j 2 := fun h => by
        have hval := congrArg (fun f : Fin 2 →₀ ℕ => f j') h
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj'] at hval; exact one_ne_zero hval
      rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
      simp [hne0'.symm, hne1'.symm, hne2'.symm]
  refine rat2_projective_smooth_curve_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn G hG_int hdeg ?_ ?_ ?_ W
  · intro r₁ r₂ hr₁ hr₂ hval
    have hev : MvPolynomial.eval ![r₁, r₂] G = r₂ ^ 2 - α * r₁ ^ 2 - β := by dsimp only [G]; simp
    rw [hev] at hval
    have hGs_eq : MvPolynomial.bind₁
        ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G =
        (MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)) ^ 2 -
        MvPolynomial.C α * (MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2)) ^ 2 - MvPolynomial.C β := by
      dsimp only [G]; simp
    have hnot_both : ¬ (HasValGt v r₁ 0 ∧ HasValGt v r₂ 0) := by
      rintro ⟨h1, h2⟩
      have h2sq : HasValGt v (r₂ ^ 2) 0 := by rw [sq]; have := hasValGt_mul_of_ge_gt v hr₂ h2; rwa [zero_add] at this
      have h1sq : HasValGt v (α * r₁ ^ 2) 0 := by
        rw [sq]; have h1' := hasValGt_mul_of_ge_gt v hr₁ h1; rw [zero_add] at h1'
        have := hasValGt_mul_of_ge_gt v (Or.inr (le_of_eq hα.2.symm)) h1'; rwa [zero_add] at this
      have hβ_gt : HasValGt v β 0 := by
        have hrew : β = (r₂ ^ 2 + -(α * r₁ ^ 2)) + -(r₂ ^ 2 - α * r₁ ^ 2 - β) := by ring
        rw [hrew]
        exact hasValGt_add v (hasValGt_add v h2sq (hasValGt_neg v h1sq)) (hasValGt_neg v hval)
      have := hβ_gt.resolve_left hβ.1; linarith [hβ.2]
    dsimp only
    by_cases hr₂_gt : HasValGt v r₂ 0
    · right
      have hr₁_ne : r₁ ≠ 0 := fun h0 => hnot_both ⟨Or.inl h0, hr₂_gt⟩
      have hr₁_val : addVal v r₁ = 0 := le_antisymm
        (by by_contra hlt; exact hnot_both ⟨Or.inr (not_le.mp hlt), hr₂_gt⟩) (hr₁.resolve_left hr₁_ne)
      have hcoeffX : (MvPolynomial.bind₁
          ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G).coeff
          (Finsupp.single 0 1) = -(α * (2 * r₁)) := by
        rw [hGs_eq, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
            MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C]
        have h0 := (hsq_lin 1 r₂).2 0 (by decide)
        have h1 := (hsq_lin 0 r₁).1
        erw [h0, h1]
        have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := fun h => by have := congrArg (fun f => f 0) h; simp at this
        simp [hne0.symm]
      rw [hcoeffX]
      have hne : α * (2 * r₁) ≠ 0 := mul_ne_zero hα.1 (mul_ne_zero h2u.1 hr₁_ne)
      refine ⟨neg_ne_zero.mpr hne, ?_⟩
      rw [addVal_neg v, addVal_mul v hα.1 (mul_ne_zero h2u.1 hr₁_ne), hα.2, addVal_mul v h2u.1 hr₁_ne, h2u.2, hr₁_val]
      simp
    · left
      have hr₂_ne : r₂ ≠ 0 := fun h0 => hr₂_gt (Or.inl h0)
      have hr₂_val : addVal v r₂ = 0 := le_antisymm
        (by by_contra hlt; exact hr₂_gt (Or.inr (not_le.mp hlt))) (hr₂.resolve_left hr₂_ne)
      have hcoeffY : (MvPolynomial.bind₁
          ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G).coeff
          (Finsupp.single 1 1) = 2 * r₂ := by
        rw [hGs_eq, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
            MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C]
        have h0 := (hsq_lin 1 r₂).1
        have h1 := (hsq_lin 0 r₁).2 1 (by decide)
        erw [h0, h1]
        have hne0 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := fun h => by have := congrArg (fun f => f 1) h; simp at this
        simp [hne0.symm]
      rw [hcoeffY]
      exact ⟨mul_ne_zero h2u.1 hr₂_ne, by rw [addVal_mul v h2u.1 hr₂_ne, h2u.2, hr₂_val, add_zero]⟩
  · intro r hr hval
    rw [hP1_eq] at hval ⊢
    have hev : MvPolynomial.eval ![0, r]
        (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α - MvPolynomial.C β * MvPolynomial.X (0 : Fin 2) ^ 2) =
        r ^ 2 - α := by simp
    rw [hev] at hval
    have hr_not_gt : ¬ HasValGt v r 0 := by
      intro hgt
      have hr2 : HasValGt v (r ^ 2) 0 := by rw [sq]; have := hasValGt_mul_of_ge_gt v hr hgt; rwa [zero_add] at this
      have hα_gt : HasValGt v α 0 := by
        have hrew : α = r ^ 2 - (r ^ 2 - α) := by ring
        rw [hrew, sub_eq_add_neg]; exact hasValGt_add v hr2 (hasValGt_neg v hval)
      have := hα_gt.resolve_left hα.1; linarith [hα.2]
    have hr_ne : r ≠ 0 := fun h0 => hr_not_gt (Or.inl h0)
    have hr_val : addVal v r = 0 := le_antisymm
      (by by_contra hlt; exact hr_not_gt (Or.inr (not_le.mp hlt))) (hr.resolve_left hr_ne)
    have hH1_eq : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)]
        (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α - MvPolynomial.C β * MvPolynomial.X (0 : Fin 2) ^ 2) =
        (MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)) ^ 2 - MvPolynomial.C α -
        MvPolynomial.C β * MvPolynomial.X (0 : Fin 2) ^ 2 := by simp
    dsimp only
    have hcoeffY : (MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)]
        (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α - MvPolynomial.C β * MvPolynomial.X (0 : Fin 2) ^ 2)).coeff
        (Finsupp.single 1 1) = 2 * r := by
      rw [hH1_eq, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      have h1 := (hsq_lin 1 r).1; erw [h1]
      have hne0 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := fun h => by have := congrArg (fun f => f 1) h; simp at this
      have hne2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
        have := congrArg (fun f => f 1) h; simp at this
      simp [hne0.symm, hne2]
    rw [hcoeffY]
    exact ⟨mul_ne_zero h2u.1 hr_ne, by rw [addVal_mul v h2u.1 hr_ne, h2u.2, hr_val, add_zero]⟩
  · intro hval
    rw [hP2_eq] at hval
    have hev : MvPolynomial.eval ![0, 0]
        (1 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β * MvPolynomial.X (1 : Fin 2) ^ 2) = 1 := by simp
    rw [hev] at hval
    exfalso; have := hval.resolve_left one_ne_zero; rw [addVal_one v] at this; linarith

/-- Helper 3B.4 (Case B): Diagonal conic `Y² - α X² - β` with `β ∈ 𝒪_Lˣ` and `v(α) ∉ 2 Γ` (`p ≠ 2`). -/
private lemma rat2_diag_conic_noneven_unit_odd_char_Wn [PerfectRing L p]
    (hp2 : p ≠ 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {α β : L} (hα : α ≠ 0) (hβ : β ≠ 0 ∧ addVal v β = 0)
    (hα_noneven : ∀ x : L, x ≠ 0 → addVal v α + 2 * addVal v x ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  have h2u := two_is_val_unit v p hp2
  obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
  -- Consequence of `hα_noneven`: `v(α) + 2 v(x) ≠ 2 v(y)` for all `x, y ≠ 0`!
  have hα_ne_2y : ∀ x y : L, x ≠ 0 → y ≠ 0 → addVal v α + 2 * addVal v x ≠ 2 * addVal v y := fun x y hx hy heq => by
    apply hα_noneven (x * y⁻¹) (mul_ne_zero hx (inv_ne_zero hy))
    rw [addVal_mul v hx (inv_ne_zero hy), BoundedASOverR1.addVal_inv v hy]; linarith
  -- 1. Strictly monomial-dominated 2D regions:
  have hmon2 := rat2_diag_conic_monomial_regions_Wn v p hHensel hNontriv hFinRes hn hα hβ.1 W
  -- 2. Origin `(0, 0)`: `G(0, 0) = -β ≠ 0`
  have h00_ne : MvPolynomial.eval ![(0 : L), 0] G ≠ 0 := by dsimp only [G]; simp [hβ.1]
  have h00 := isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) h00_ne)
  -- 3. Axis `y = 0, x ≠ 0`: `-α x² - β` never ties!
  let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
  have haev_y0 : MvPolynomial.aeval ψ_y0 G =
      AddMonoidAlgebra.single ![(2 : ℤ)] (-α) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by
    dsimp only [G, ψ_y0]; rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), zero_sub, sq,
      AddMonoidAlgebra.single_mul_single, mul_one]
    have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    have hz : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
    have h02 : ![(0 : ℤ)] + ![(2 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    rw [h2]; change -(AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ)] 1) -
      AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
    rw [hz, AddMonoidAlgebra.single_mul_single, h02, mul_one, sub_eq_add_neg,
        ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
  have hy0_axis := rat2_axis_quad_noneven_Wn v p hHensel hNontriv hFinRes hn G ψ_y0 (-α) (-β)
    (neg_ne_zero.mpr hα) (neg_ne_zero.mpr hβ.1) haev_y0
    (fun t ht => by rw [addVal_neg v, addVal_neg v, hβ.2]; exact hα_noneven t ht) W
  -- 4. Axis `x = 0, y ≠ 0`: `y² - β` (`β ∈ 𝒪_Lˣ`)! Split `v(y) < 0`, `v(y) > 0`, and `y = r + w` (`r ∈ R`, `w ∈ 𝔪_L`)!
  let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
  have haev_x0 : MvPolynomial.aeval ψ_x0 G =
      AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by
    dsimp only [G, ψ_x0]; rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, sq,
      AddMonoidAlgebra.single_mul_single, mul_one]
    have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    have hz : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
    rw [h2, sub_eq_add_neg]; change _ + -AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
    rw [hz, ← AddMonoidAlgebra.single_neg]
  have hx0_lt : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (y : L) (_ : y ≠ 0) (_ : addVal v y < 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    let D : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ addVal v (q 0) < 0}
    have hdom : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_x0 G) D := by
      rw [haev_x0]
      have hs : AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) =
          AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) + ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by simp
      rw [hs]; refine isTermwiseMonomialDom_single_add_sum v _ 1 one_ne_zero ![(2 : ℤ)] (fun _ => -β) (fun _ => ![(0 : ℤ)]) D
        fun q hq _ _ => Or.inr (by
          unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp [addVal_one v, addVal_neg v, hβ.2]; linarith [hq.2])
    have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_x0
      (MvPolynomial.aeval ψ_x0 G) 1 1 (by rw [mul_one, pow_one]) D
      (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1)
      (fun q₀ hq₀ q hb => by
        have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
        have hr : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
        rw [← hr] at h0; exact ⟨h0.1, by rw [h0.2]; exact hq₀.2⟩) hdom W
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
    have hpt : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, q 0] := fun q => by
      funext i; fin_cases i
      · simp [ψ_x0, mvLaurentEval]
      · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
    constructor
    · rintro ⟨q, hq, hG1, hsol⟩
      have hG2 : MvPolynomial.eval ![0, q 0] G ≠ 0 := by rwa [← hpt q]
      exact ⟨q 0, hq.1, hq.2, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt q)]; exact hsol i⟩
    · rintro ⟨y, hy, hvy, hG2, hsol⟩
      have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![y] (ψ_x0 i)) G ≠ 0 := by rwa [hpt ![y]]
      exact ⟨![y], ⟨hy, hvy⟩, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG2 (by rw [hpt ![y]]; rfl)]; exact hsol i⟩
  have hx0_cell : ∀ r ∈ R, IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (w : L) (_ : HasValGt v w 0) (hG : MvPolynomial.eval ![0, r + w] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    intro r hr
    by_cases hrt : HasValGt v (r ^ 2 - β) 0
    · -- Smooth 1D ball via Wave 10's `rat2_poly1_hensel_smooth_ball_Wn`!
      have hr_not_gt : ¬ HasValGt v r 0 := by
        intro hrg
        have hr2 : HasValGt v (r ^ 2) 0 := by rw [sq]; have := hasValGt_mul_of_ge_gt v (hR_int r hr) hrg; rwa [zero_add] at this
        have hβ_gt : HasValGt v β 0 := by
          have hrew : β = r ^ 2 - (r ^ 2 - β) := by ring
          rw [hrew, sub_eq_add_neg]; exact hasValGt_add v hr2 (hasValGt_neg v hrt)
        have := hβ_gt.resolve_left hβ.1; linarith [hβ.2]
      have hr_ne : r ≠ 0 := fun h0 => hr_not_gt (Or.inl h0)
      have hr_val : addVal v r = 0 := le_antisymm
        (by by_contra hlt; exact hr_not_gt (Or.inr (not_le.mp hlt))) ((hR_int r hr).resolve_left hr_ne)
      let ψ1 : Fin 2 → Polynomial L := ![0, Polynomial.C r + Polynomial.X]
      let H1 : Polynomial L := (Polynomial.C r + Polynomial.X) ^ 2 - Polynomial.C β
      have hdiv1 : MvPolynomial.eval₂Hom Polynomial.C ψ1 G * Polynomial.C 1 = H1 := by
        dsimp only [G, ψ1, H1]; simp
      have hH1_exp : H1 = Polynomial.C (r ^ 2 - β) + Polynomial.C (2 * r) * Polynomial.X + Polynomial.X ^ 2 := by
        dsimp only [H1]; rw [map_sub, map_pow, map_mul, map_ofNat]; ring
      have hH1_int : ∀ j, HasValGe v (H1.coeff j) 0 := fun j => by
        rw [hH1_exp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_X_pow]
        refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v ?_ ?_) ?_
        · split_ifs; exacts [hasValGt_imp_hasValGe v hrt, Or.inl rfl]
        · split_ifs
          · rw [mul_one]; simpa [zero_add] using CoupledAS.hasValGe_mul v (Or.inr (le_of_eq h2u.2.symm)) (hR_int r hr)
          · rw [mul_zero]; exact Or.inl rfl
        · split_ifs; exacts [Or.inr (le_of_eq (addVal_one v).symm), Or.inl rfl]
      have hH1_0 : HasValGt v (H1.eval 0) 0 := by dsimp only [H1]; simpa using hrt
      have hH1_d0 : H1.derivative.eval 0 ≠ 0 ∧ addVal v (H1.derivative.eval 0) = 0 := by
        have hder : H1.derivative.eval 0 = 2 * r := by
          rw [hH1_exp, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C,
              Polynomial.derivative_C_mul_X, Polynomial.derivative_X_pow]
          simp
        rw [hder]; exact ⟨mul_ne_zero h2u.1 hr_ne, by rw [addVal_mul v h2u.1 hr_ne, h2u.2, hr_val, add_zero]⟩
      have hball := rat2_poly1_hensel_smooth_ball_Wn v p hHenselVal hHensel hNontriv hFinRes hn G ψ1 H1 1 one_ne_zero
        hdiv1 hH1_int hH1_0 hH1_d0 W
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hball
      have hpt : ∀ w : L, ![Polynomial.eval w (ψ1 0), Polynomial.eval w (ψ1 1)] = ![0, r + w] := fun w => by
        funext j; fin_cases j <;> simp [ψ1]
      constructor
      · rintro ⟨w, hw, hG1, hsol⟩
        have hG2 : MvPolynomial.eval ![0, r + w] G ≠ 0 := by rwa [← hpt w]
        exact ⟨w, hw, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt w)]; exact hsol i⟩
      · rintro ⟨w, hw, hG2, hsol⟩
        have hG1 : MvPolynomial.eval ![Polynomial.eval w (ψ1 0), Polynomial.eval w (ψ1 1)] G ≠ 0 := by rwa [hpt w]
        exact ⟨w, hw, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt w)]; exact hsol i⟩
    · -- Unit constant `r² - β ∈ 𝒪_Lˣ`: monomial-dominated on `w ∈ 𝔪_L \ {0}` + singleton `w = 0`!
      have hge : HasValGe v (r ^ 2 - β) 0 := by
        rw [sub_eq_add_neg]; refine CoupledAS.hasValGe_add v ?_ (CoupledAS.hasValGe_neg v (Or.inr (le_of_eq hβ.2.symm)))
        rw [sq]; simpa [zero_add] using CoupledAS.hasValGe_mul v (hR_int r hr) (hR_int r hr)
      have hc0_ne : r ^ 2 - β ≠ 0 := fun h0 => hrt (Or.inl h0)
      have hc0_val : addVal v (r ^ 2 - β) = 0 := le_antisymm
        (by by_contra hlt; exact hrt (Or.inr (not_le.mp hlt))) (hge.resolve_left hc0_ne)
      let D1w : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ HasValGt v (q 0) 0}
      let ψ1w : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![0] r + AddMonoidAlgebra.single ![1] 1]
      have hdom1w : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ1w G) D1w := by
        have haev : MvPolynomial.aeval ψ1w G = AddMonoidAlgebra.single ![(0 : ℤ)] (r ^ 2 - β) +
            ∑ i : Fin 2, AddMonoidAlgebra.single (![![(1 : ℤ)], ![(2 : ℤ)]] i) (![2 * r, (1 : L)] i) := by
          rw [Fin.sum_univ_two]; dsimp only [G, ψ1w]
          rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
            sq, add_mul, mul_add, AddMonoidAlgebra.single_mul_single, one_mul, mul_one]
          have h00 : ![(0 : ℤ)] + ![(0 : ℤ)] = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          have h01 : ![(0 : ℤ)] + ![(1 : ℤ)] = ![(1 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          have h10 : ![(1 : ℤ)] + ![(0 : ℤ)] = ![(1 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          have h11 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          have hz0 : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
          rw [h00, h01, h10, h11]; change _ - AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
          rw [hz0, sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
          calc AddMonoidAlgebra.single ![(0 : ℤ)] (r * r) + AddMonoidAlgebra.single ![(1 : ℤ)] r +
                (AddMonoidAlgebra.single ![(1 : ℤ)] r + AddMonoidAlgebra.single ![(2 : ℤ)] 1) +
                AddMonoidAlgebra.single ![(0 : ℤ)] (-β)
              = (AddMonoidAlgebra.single ![(0 : ℤ)] (r * r) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β)) +
                ((AddMonoidAlgebra.single ![(1 : ℤ)] r + AddMonoidAlgebra.single ![(1 : ℤ)] r) +
                  AddMonoidAlgebra.single ![(2 : ℤ)] 1) := by abel
            _ = _ := by
              rw [← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
              rw [show r * r + -β = r * r - β by ring, show r + r = 2 * r by ring]
        rw [haev]
        refine isTermwiseMonomialDom_single_add_sum v _ (r ^ 2 - β) hc0_ne ![(0 : ℤ)]
          (fun i => ![2 * r, (1 : L)] i) (fun i => ![![(1 : ℤ)], ![(2 : ℤ)]] i) D1w fun q hq i _ => ?_
        have hw_pos : 0 < addVal v (q 0) := hq.2.resolve_left hq.1
        fin_cases i
        · by_cases hr0 : r = 0
          · left; simp [hr0]
          · right; unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]
            simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_zero, Int.cast_one, zero_mul, one_mul, add_zero, hc0_val]
            rw [addVal_mul v h2u.1 hr0, h2u.2, zero_add]; linarith [(hR_int r hr).resolve_left hr0]
        · right; unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat,
            zero_mul, add_zero, hc0_val, addVal_one v]; linarith
      have hc1w := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ1w
        (MvPolynomial.aeval ψ1w G) 1 1 (by rw [mul_one, pow_one]) D1w
        (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1)
        (fun q₀ hq₀ q hb => by
          have h0 := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
          have hr' : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
          rw [← hr'] at h0; exact ⟨h0.1, Or.inr (by rw [h0.2]; exact hq₀.2.resolve_left hq₀.1)⟩) hdom1w W
      have h0r_ne : MvPolynomial.eval ![0, r + 0] G ≠ 0 := by dsimp only [G]; simp [hc0_ne]
      have hc0r := isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) h0r_ne)
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hc1w hc0r)
      have hpt : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ1w i)) = ![0, r + q 0] := fun q => by
        funext i; fin_cases i
        · simp [ψ1w, mvLaurentEval]
        · change mvLaurentEval q (AddMonoidAlgebra.single ![0] r + AddMonoidAlgebra.single ![1] 1) = r + q 0
          rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_one, Fin.prod_univ_one]; simp
      constructor
      · rintro (⟨q, hq, hG1, hsol⟩ | hsol)
        · have hG2 : MvPolynomial.eval ![0, r + q 0] G ≠ 0 := by rwa [← hpt q]
          exact ⟨q 0, hq.2, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt q)]; exact hsol i⟩
        · exact ⟨0, Or.inl rfl, h0r_ne, hsol⟩
      · rintro ⟨w, hw, hG, hsol⟩
        by_cases hw0 : w = 0
        · right; exact fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG h0r_ne (by rw [hw0])]; exact hsol i
        · left
          have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![w] (ψ1w i)) G ≠ 0 := by rwa [hpt ![w]]
          exact ⟨![w], ⟨hw0, hw⟩, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpt ![w]]; rfl)]; exact hsol i⟩
  have hx0_box := isFiniteUnionAffineCosetsWn_biUnion p R _ hx0_cell
  -- 5. Smooth-annulus tie region: `x ≠ 0, v(α) + 2 v(x) > 0, y = r + w` (`r ∈ R_unit, w ∈ 𝔪_L`)!
  let D1_pos : Set L := {x | x ≠ 0 ∧ 0 < addVal v α + 2 * addVal v x}
  have hD1p_nz : ∀ x ∈ D1_pos, x ≠ 0 := fun _ hx => hx.1
  have hD1p_inv : ∀ x₀ ∈ D1_pos, ∀ x : L, HasValGt v (x - x₀) (addVal v x₀) → x ∈ D1_pos := fun x₀ hx₀ x hb => by
    have h0 := addVal_add_eq_of_hasValGt v hx₀.1 hb
    have hr : x = x₀ + (x - x₀) := by ring
    rw [← hr] at h0; exact ⟨h0.1, by rw [h0.2]; exact hx₀.2⟩
  let R_unit : Finset L := R.filter fun r => ¬ HasValGt v r 0
  have htie_cell : ∀ r ∈ R_unit, IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x w : L) (_ : x ∈ D1_pos) (_ : HasValGt v w 0) (hG : MvPolynomial.eval ![x, r + w] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    intro r hr
    have hr_mem : r ∈ R := (Finset.mem_filter.mp hr).1
    have hr_not_gt : ¬ HasValGt v r 0 := (Finset.mem_filter.mp hr).2
    have hr_ne : r ≠ 0 := fun h0 => hr_not_gt (Or.inl h0)
    have hr_val : addVal v r = 0 := le_antisymm
      (by by_contra hlt; exact hr_not_gt (Or.inr (not_le.mp hlt))) ((hR_int r hr_mem).resolve_left hr_ne)
    by_cases hrt : HasValGt v (r ^ 2 - β) 0
    · -- `r² - β ∈ 𝔪_L`: `2 r ∈ 𝒪_Lˣ`, smooth annulus via Wave 10's `rat2_laurent_smooth_annulus_Wn`!
      let ψ_laur : Fin 2 → Polynomial (MvLaurent 1 L) :=
        ![Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)),
          Polynomial.C (AddMonoidAlgebra.single 0 r) + Polynomial.X]
      let H_laur : Polynomial (MvLaurent 1 L) :=
        Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2 - β) + AddMonoidAlgebra.single ![(2 : ℤ)] (-α)) +
        Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) * Polynomial.X + Polynomial.X ^ 2
      have hdiv_laur : MvPolynomial.eval₂Hom (Polynomial.C.comp mvLaurentConstHom) ψ_laur G * 1 = H_laur ^ 1 := by
        rw [mul_one, pow_one]; dsimp only [G, ψ_laur, H_laur]
        rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
            MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply, mvLaurentConstHom]
        have h2 : (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L) : MvLaurent 1 L) ^ 2 =
            AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) := by
          rw [sq, AddMonoidAlgebra.single_mul_single, mul_one]; congr 1; funext j; rw [Subsingleton.elim j 0]; simp
        have hmulα : (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α : MvLaurent 1 L) *
            AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) = AddMonoidAlgebra.single ![(2 : ℤ)] α := by
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        have hsq : (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) + Polynomial.X : Polynomial (MvLaurent 1 L)) ^ 2 =
            Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2)) +
            Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) * Polynomial.X + Polynomial.X ^ 2 := by
          have h2r : (2 : Polynomial (MvLaurent 1 L)) * Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) =
              Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) := by
            rw [two_mul, two_mul, ← map_add, ← AddMonoidAlgebra.single_add]
          have hr2 : (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) : Polynomial (MvLaurent 1 L)) ^ 2 =
              Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2)) := by
            rw [sq, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, sq]
          calc (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) + Polynomial.X) ^ 2
              = (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r)) ^ 2 +
                (2 * Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r)) * Polynomial.X + Polynomial.X ^ 2 := by ring
            _ = _ := by rw [hr2, h2r]
        rw [hsq, ← map_pow, h2, ← map_mul]
        change _ - Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ)] 1) -
          Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β) = _
        rw [hmulα]
        have hcomb : (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (r ^ 2)) : Polynomial (MvLaurent 1 L)) -
            Polynomial.C (AddMonoidAlgebra.single ![(2 : ℤ)] α) - Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β) =
            Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2 - β) + AddMonoidAlgebra.single ![(2 : ℤ)] (-α)) := by
          rw [← map_sub, ← map_sub, sub_eq_add_neg, sub_eq_add_neg, ← AddMonoidAlgebra.single_neg,
              ← AddMonoidAlgebra.single_neg]
          congr 1
          calc AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (r ^ 2) + AddMonoidAlgebra.single ![(2 : ℤ)] (-α) +
                AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (-β)
              = (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (r ^ 2) + AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (-β)) +
                AddMonoidAlgebra.single ![(2 : ℤ)] (-α) := by abel
            _ = _ := by rw [← AddMonoidAlgebra.single_add, ← sub_eq_add_neg]
        calc Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2)) + Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) * Polynomial.X +
              Polynomial.X ^ 2 - Polynomial.C (AddMonoidAlgebra.single ![(2 : ℤ)] α) -
              Polynomial.C (AddMonoidAlgebra.single 0 β)
            = (Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2)) - Polynomial.C (AddMonoidAlgebra.single ![(2 : ℤ)] α) -
                Polynomial.C (AddMonoidAlgebra.single 0 β)) +
              Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) * Polynomial.X + Polynomial.X ^ 2 := by abel
          _ = _ := by rw [hcomb]
      let W_laur : Fin mw → Wn p n (Localization.Away H_laur) :=
        fun i => wnMap p n (mvPolyLocPullbackLaurPoly ψ_laur G H_laur 1 1 hdiv_laur) (W i)
      have hH0 : ∀ x ∈ D1_pos, ∀ q ∈ (H_laur.coeff 0).coeff.support,
          0 < addVal v ((H_laur.coeff 0).coeff q) + (q 0 : ℝ) * addVal v x := by
        intro x hx q hq
        have hc0 : H_laur.coeff 0 = AddMonoidAlgebra.single 0 (r ^ 2 - β) + AddMonoidAlgebra.single ![(2 : ℤ)] (-α) := by
          dsimp only [H_laur]; simp [Polynomial.coeff_C, Polynomial.coeff_X_pow]
        rw [hc0] at hq ⊢
        have hne : (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (r ^ 2 - β) + AddMonoidAlgebra.single ![(2 : ℤ)] (-α)).coeff q ≠ 0 :=
          Finsupp.mem_support_iff.mp hq
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply] at hne ⊢
        by_cases hq0 : q = 0
        · subst hq0
          have hne2 : ![(2 : ℤ)] ≠ (0 : Fin 1 → ℤ) := fun h => by have := congrArg (fun f : Fin 1 → ℤ => f 0) h; simp at this
          simp only [↓reduceIte, hne2, add_zero, Pi.zero_apply, Int.cast_zero, zero_mul] at hne ⊢
          exact hrt.resolve_left hne
        · by_cases hq2 : q = ![(2 : ℤ)]
          · subst hq2
            have hne0' : (0 : Fin 1 → ℤ) ≠ ![(2 : ℤ)] := Ne.symm hq0
            simp only [hne0', ↓reduceIte, zero_add, Matrix.cons_val_zero, Int.cast_ofNat, addVal_neg v]
            exact hx.2
          · exfalso; apply hne; simp [Ne.symm hq0, Ne.symm hq2]
      have hH1 : ∀ x ∈ D1_pos, ∀ q ∈ (H_laur.coeff 1 - AddMonoidAlgebra.single 0 (2 * r)).coeff.support,
          0 < addVal v ((H_laur.coeff 1 - AddMonoidAlgebra.single 0 (2 * r)).coeff q) + (q 0 : ℝ) * addVal v x := by
        intro x _ q hq
        have hc1 : H_laur.coeff 1 = AddMonoidAlgebra.single 0 (2 * r) := by
          dsimp only [H_laur]; simp [Polynomial.coeff_C, Polynomial.coeff_X_pow]
        rw [hc1, sub_self] at hq; simp at hq
      have hHj : ∀ j : ℕ, 2 ≤ j → ∀ x ∈ D1_pos, ∀ q ∈ (H_laur.coeff j).coeff.support,
          0 ≤ addVal v ((H_laur.coeff j).coeff q) + (q 0 : ℝ) * addVal v x := by
        intro j hj x _ q hq
        have hcj : H_laur.coeff j = if j = 2 then (1 : MvLaurent 1 L) else 0 := by
          dsimp only [H_laur]; rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow]
          have hj0 : j ≠ 0 := by omega
          have hj1 : j ≠ 1 := by omega
          simp [hj0, hj1]
        rw [hcj] at hq ⊢
        split_ifs at hq ⊢ with hj2
        · rw [AddMonoidAlgebra.one_def] at hq ⊢
          have hq0 : q = 0 := by
            by_contra hne; apply Finsupp.mem_support_iff.mp hq
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
          subst hq0; simp [AddMonoidAlgebra.coeff_single, addVal_one v]
        · simp at hq
      have hsm := rat2_laurent_smooth_annulus_Wn v p hHenselVal hHensel hNontriv hFinRes hn D1_pos hD1p_nz hD1p_inv
        H_laur (2 * r) ⟨mul_ne_zero h2u.1 hr_ne, by rw [addVal_mul v h2u.1 hr_ne, h2u.2, hr_val, add_zero]⟩
        hH0 hH1 hHj W_laur
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hsm
      have hfn_ev : ∀ (x : L) (hx : x ≠ 0) (w : L),
          (fun j : Fin 2 => laurPolyEvalHom x hx w (ψ_laur j)) = ![x, r + w] := fun x hx w => by
        funext j; fin_cases j
        · change laurPolyEvalHom x hx w (Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L))) = x
          dsimp only [laurPolyEvalHom]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change mvLaurentEval ![x] (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) = x
          rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
        · change laurPolyEvalHom x hx w (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) + Polynomial.X) = r + w
          dsimp only [laurPolyEvalHom]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
              Polynomial.eval₂_C, Polynomial.eval₂_X]
          change mvLaurentEval ![x] (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) + w = r + w
          rw [mvLaurentEval_single]; simp
      have hH_ev : ∀ (x : L) (hx : x ≠ 0) (w : L), laurPolyEvalHom x hx w H_laur = MvPolynomial.eval ![x, r + w] G := fun x hx w => by
        have h1 := congrArg (laurPolyEvalHom x hx w) hdiv_laur
        rw [map_mul, map_one, mul_one, pow_one] at h1
        change (laurPolyEvalHom x hx w) (MvPolynomial.eval₂ (Polynomial.C.comp mvLaurentConstHom) ψ_laur G) = _ at h1
        rw [MvPolynomial.hom_eval₂] at h1
        have hcomp : (laurPolyEvalHom x hx w).comp (Polynomial.C.comp mvLaurentConstHom) = RingHom.id L := by
          apply RingHom.ext; intro c
          change (laurPolyEvalHom x hx w) (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) c)) = c
          dsimp only [laurPolyEvalHom]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change mvLaurentEval ![x] (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) c) = c
          rw [mvLaurentEval_single]; simp
        rw [hcomp] at h1; rw [← h1]
        exact congrArg (fun q => MvPolynomial.eval q G) (hfn_ev x hx w)
      have hW_ev : ∀ (x : L) (hx : x ≠ 0) (w : L) (h1 : laurPolyEvalHom x hx w H_laur ≠ 0)
          (h2 : MvPolynomial.eval ![x, r + w] G ≠ 0) (i : Fin mw),
          laurPolyLocWnEval p (W_laur i) hx h1 = mvPolyLocWnEval p (W i) h2 := fun x hx w h1 h2 i => by
        ext k; rw [coeff_laurPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W_laur]; rw [coeff_wnMap]
        rw [laurPolyLocEvalHom_pullback ψ_laur G H_laur 1 1 hdiv_laur x hx w h1 (by rwa [hfn_ev x hx w])]
        have hcg : ∀ (q₁ q₂ : Fin 2 → L) (ha : MvPolynomial.eval q₁ G ≠ 0) (hb : MvPolynomial.eval q₂ G ≠ 0),
            q₁ = q₂ → mvPolyLocEvalHom q₁ ha ((W i).coeff k) = mvPolyLocEvalHom q₂ hb ((W i).coeff k) := by
          rintro q₁ _ ha hb rfl; rfl
        exact hcg _ _ _ _ (hfn_ev x hx w)
      constructor
      · rintro ⟨x, w, hxD, hw, h1, hsol⟩
        have h2 : MvPolynomial.eval ![x, r + w] G ≠ 0 := by rwa [← hH_ev x hxD.1 w]
        exact ⟨x, w, hxD, hw, h2, fun i => by rw [← hW_ev x hxD.1 w h1 h2 i]; exact hsol i⟩
      · rintro ⟨x, w, hxD, hw, h2, hsol⟩
        have h1 : laurPolyEvalHom x hxD.1 w H_laur ≠ 0 := by rwa [hH_ev x hxD.1 w]
        exact ⟨x, w, hxD, hw, h1, fun i => by rw [hW_ev x hxD.1 w h1 h2 i]; exact hsol i⟩
    · -- `r² - β ∈ 𝒪_Lˣ`: unit-dominated on `D1_pos × 𝔪_L` (`w = 0` 1D + `w ∈ 𝔪_L \ {0}` 2D)!
      have hge : HasValGe v (r ^ 2 - β) 0 := by
        rw [sub_eq_add_neg]; refine CoupledAS.hasValGe_add v ?_ (CoupledAS.hasValGe_neg v (Or.inr (le_of_eq hβ.2.symm)))
        rw [sq]; simpa [zero_add] using CoupledAS.hasValGe_mul v (hR_int r hr_mem) (hR_int r hr_mem)
      have hc0_ne : r ^ 2 - β ≠ 0 := fun h0 => hrt (Or.inl h0)
      have hc0_val : addVal v (r ^ 2 - β) = 0 := le_antisymm
        (by by_contra hlt; exact hrt (Or.inr (not_le.mp hlt))) (hge.resolve_left hc0_ne)
      let D2r : Set (Fin 2 → L) := {q | q 0 ∈ D1_pos ∧ q 1 ≠ 0 ∧ HasValGt v (q 1) 0}
      let ψ2r : Fin 2 → MvLaurent 2 L :=
        ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 0] r + AddMonoidAlgebra.single ![0, 1] 1]
      have hdom2r : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2r G) D2r := by
        have haev : MvPolynomial.aeval ψ2r G = AddMonoidAlgebra.single ![(0 : ℤ), 0] (r ^ 2 - β) +
            ∑ i : Fin 3, AddMonoidAlgebra.single (![![(0 : ℤ), 1], ![(0 : ℤ), 2], ![(2 : ℤ), 0]] i)
              (![2 * r, (1 : L), -α] i) := by
          rw [Fin.sum_univ_three]; dsimp only [G, ψ2r]
          rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq, add_mul, mul_add,
            AddMonoidAlgebra.single_mul_single, one_mul, mul_one]
          have h00 : ![(0 : ℤ), 0] + ![(0 : ℤ), 0] = ![(0 : ℤ), 0] := by funext j; fin_cases j <;> simp
          have h01 : ![(0 : ℤ), 0] + ![(0 : ℤ), 1] = ![(0 : ℤ), 1] := by funext j; fin_cases j <;> simp
          have h10 : ![(0 : ℤ), 1] + ![(0 : ℤ), 0] = ![(0 : ℤ), 1] := by funext j; fin_cases j <;> simp
          have h11 : ![(0 : ℤ), 1] + ![(0 : ℤ), 1] = ![(0 : ℤ), 2] := by funext j; fin_cases j <;> simp
          have h20 : ![(1 : ℤ), 0] + ![(1 : ℤ), 0] = ![(2 : ℤ), 0] := by funext j; fin_cases j <;> simp
          have hz0 : (0 : Fin 2 → ℤ) = ![(0 : ℤ), 0] := by funext j; fin_cases j <;> rfl
          have h020 : ![(0 : ℤ), 0] + ![(2 : ℤ), 0] = ![(2 : ℤ), 0] := by funext j; fin_cases j <;> simp
          rw [h00, h01, h10, h11, h20]
          change _ - AddMonoidAlgebra.single (0 : Fin 2 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ), 0] 1 -
            AddMonoidAlgebra.single (0 : Fin 2 → ℤ) β = _
          rw [hz0, AddMonoidAlgebra.single_mul_single, h020, mul_one, sub_eq_add_neg, sub_eq_add_neg,
              ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
          calc AddMonoidAlgebra.single ![(0 : ℤ), 0] (r * r) + AddMonoidAlgebra.single ![(0 : ℤ), 1] r +
                (AddMonoidAlgebra.single ![(0 : ℤ), 1] r + AddMonoidAlgebra.single ![(0 : ℤ), 2] 1) +
                AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α) + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β)
              = (AddMonoidAlgebra.single ![(0 : ℤ), 0] (r * r) + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β)) +
                ((AddMonoidAlgebra.single ![(0 : ℤ), 1] r + AddMonoidAlgebra.single ![(0 : ℤ), 1] r) +
                  AddMonoidAlgebra.single ![(0 : ℤ), 2] 1 + AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α)) := by abel
            _ = _ := by
              rw [← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
              rw [show r * r + -β = r * r - β by ring, show r + r = 2 * r by ring]; rfl
        rw [haev]
        refine isTermwiseMonomialDom_single_add_sum v _ (r ^ 2 - β) hc0_ne ![(0 : ℤ), 0]
          (fun i => ![2 * r, (1 : L), -α] i)
          (fun i => ![![(0 : ℤ), 1], ![(0 : ℤ), 2], ![(2 : ℤ), 0]] i) D2r fun q hq i _ => ?_
        have hw_pos : 0 < addVal v (q 1) := hq.2.2.resolve_left hq.2.1
        right; fin_cases i
        · unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp [hc0_val, addVal_mul v h2u.1 hr_ne, h2u.2, hr_val]; linarith
        · unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [hc0_val, addVal_one v]; linarith
        · unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp [hc0_val, addVal_neg v]; linarith [hq.1.2]
      have hc2r := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ2r
        (MvPolynomial.aeval ψ2r G) 1 1 (by rw [mul_one, pow_one]) D2r
        (fun q hq j => by fin_cases j <;> [exact hq.1.1; exact hq.2.1])
        (fun q₀ hq₀ q hb => by
          have h1 := addVal_add_eq_of_hasValGt v hq₀.2.1 (hb 1)
          have hr1 : q 1 = q₀ 1 + (q 1 - q₀ 1) := by ring
          rw [← hr1] at h1
          exact ⟨hD1p_inv (q₀ 0) hq₀.1 (q 0) (hb 0), h1.1, Or.inr (by rw [h1.2]; exact hq₀.2.2.resolve_left hq₀.2.1)⟩)
        hdom2r W
      -- `w = 0, x ∈ D1_pos`: `r² - β - α x²` dominated by `r² - β`!
      let D1r : Set (Fin 1 → L) := {q | q 0 ∈ D1_pos}
      let ψ1r : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, AddMonoidAlgebra.single 0 r]
      have hdom1r : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ1r G) D1r := by
        have haev : MvPolynomial.aeval ψ1r G = AddMonoidAlgebra.single ![(0 : ℤ)] (r ^ 2 - β) +
            ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(2 : ℤ)] (-α) := by
          simp only [Finset.sum_singleton]; dsimp only [G, ψ1r]
          rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq, AddMonoidAlgebra.single_mul_single, add_zero, mul_one]
          have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          have hz : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
          have h02 : ![(0 : ℤ)] + ![(2 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          rw [h2]
          change AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (r * r) -
            AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ)] 1 -
            AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
          rw [hz, AddMonoidAlgebra.single_mul_single, h02, mul_one, sub_eq_add_neg, sub_eq_add_neg,
              ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
          calc AddMonoidAlgebra.single ![(0 : ℤ)] (r * r) + AddMonoidAlgebra.single ![(2 : ℤ)] (-α) +
                AddMonoidAlgebra.single ![(0 : ℤ)] (-β)
              = (AddMonoidAlgebra.single ![(0 : ℤ)] (r * r) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β)) +
                AddMonoidAlgebra.single ![(2 : ℤ)] (-α) := by abel
            _ = _ := by rw [← AddMonoidAlgebra.single_add]; congr 2; ring
        rw [haev]
        refine isTermwiseMonomialDom_single_add_sum v _ (r ^ 2 - β) hc0_ne ![(0 : ℤ)]
          (fun _ => -α) (fun _ => ![(2 : ℤ)]) D1r fun q hq _ _ => Or.inr (by
            unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp [hc0_val, addVal_neg v]; linarith [hq.2])
      have hc1r := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ1r
        (MvPolynomial.aeval ψ1r G) 1 1 (by rw [mul_one, pow_one]) D1r
        (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1)
        (fun q₀ hq₀ q hb => hD1p_inv (q₀ 0) hq₀ (q 0) (hb 0)) hdom1r W
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hc2r hc1r)
      have hpt2 : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2r i)) = ![q 0, r + q 1] := fun q => by
        funext i; fin_cases i
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] r + AddMonoidAlgebra.single ![0, 1] 1) = r + q 1
          rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
      have hpt1 : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ1r i)) = ![q 0, r + 0] := fun q => by
        funext i; fin_cases i
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
        · change mvLaurentEval q (AddMonoidAlgebra.single 0 r) = r + 0; rw [mvLaurentEval_single]; simp
      constructor
      · rintro (⟨q, hq, hG1, hsol⟩ | ⟨q, hq, hG1, hsol⟩)
        · have hG2 : MvPolynomial.eval ![q 0, r + q 1] G ≠ 0 := by rwa [← hpt2 q]
          exact ⟨q 0, q 1, hq.1, hq.2.2, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt2 q)]; exact hsol i⟩
        · have hG2 : MvPolynomial.eval ![q 0, r + 0] G ≠ 0 := by rwa [← hpt1 q]
          exact ⟨q 0, 0, hq, Or.inl rfl, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt1 q)]; exact hsol i⟩
      · rintro ⟨x, w, hxD, hw, hG, hsol⟩
        by_cases hw0 : w = 0
        · right
          have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x] (ψ1r i)) G ≠ 0 := by rw [hpt1 ![x]]; simpa [hw0] using hG
          exact ⟨![x], hxD, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpt1 ![x], hw0]; rfl)]; exact hsol i⟩
        · left
          have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x, w] (ψ2r i)) G ≠ 0 := by rwa [hpt2 ![x, w]]
          exact ⟨![x, w], ⟨hxD, hw0, hw⟩, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpt2 ![x, w]]; rfl)]; exact hsol i⟩
  have htie := isFiniteUnionAffineCosetsWn_biUnion p R_unit _ htie_cell
  -- Combine ALL 6 strata!
  have hall := isFiniteUnionAffineCosetsWn_or p
    (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hmon2 h00) hy0_axis)
    (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hx0_lt hx0_box) htie)
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
  have hpty : ∀ t : L, (fun j : Fin 2 => mvLaurentEval ![t] (ψ_y0 j)) = ![t, 0] := fun t => by
    funext j; fin_cases j
    · change mvLaurentEval ![t] (AddMonoidAlgebra.single ![1] 1) = t; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
    · simp [ψ_y0, mvLaurentEval]
  constructor
  · rintro (((⟨x, y, _, _, _, hG, hsol⟩ | hsol) | ⟨t, _, hG, hsol⟩) |
            ((⟨y, _, _, hG, hsol⟩ | ⟨r, _, w, _, hG, hsol⟩) | ⟨r, _, x, w, _, _, hG, hsol⟩))
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨0, 0, h00_ne, hsol⟩
    · have hG' : MvPolynomial.eval ![t, 0] G ≠ 0 := by rwa [← hpty t]
      exact ⟨t, 0, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hpty t)]; exact hsol i⟩
    · exact ⟨0, y, hG, hsol⟩
    · exact ⟨0, r + w, hG, hsol⟩
    · exact ⟨x, r + w, hG, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · left; left; right
        exact fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG h00_ne (by rw [hx, hy])]; exact hsol i
      · by_cases hvy : addVal v y < 0
        · right; left; left
          have hG0 : MvPolynomial.eval ![0, y] G ≠ 0 := by
            have hpt : ![0, y] = ![x, y] := by rw [hx]
            rwa [hpt]
          exact ⟨y, hy, hvy, hG0, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG0 hG (by rw [hx])]; exact hsol i⟩
        · right; left; right
          obtain ⟨r, hr, hwr⟩ := hR_cov y (Or.inr (not_lt.mp hvy))
          have hG0 : MvPolynomial.eval ![0, r + (y - r)] G ≠ 0 := by
            have hpt : ![0, r + (y - r)] = ![x, y] := by rw [add_sub_cancel, hx]
            rwa [hpt]
          exact ⟨r, hr, y - r, hwr, hG0, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG0 hG (by rw [add_sub_cancel, hx])]; exact hsol i⟩
    · by_cases hy : y = 0
      · left; right
        have hG1 : MvPolynomial.eval (fun j : Fin 2 => mvLaurentEval ![x] (ψ_y0 j)) G ≠ 0 := by
          have hpt : (fun j : Fin 2 => mvLaurentEval ![x] (ψ_y0 j)) = ![x, y] := by rw [hpty x, hy]
          rwa [hpt]
        exact ⟨x, hx, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpty x, hy])]; exact hsol i⟩
      · have hne1 := hα_noneven x hx
        have hne2 := hα_ne_2y x y hx hy
        by_cases htie_c : addVal v y = 0 ∧ 0 < addVal v α + 2 * addVal v x
        · right; right
          obtain ⟨r, hr, hwr⟩ := hR_cov y (Or.inr (le_of_eq htie_c.1.symm))
          have hr_not_gt : ¬ HasValGt v r 0 := by
            intro hrg
            have hy_gt : HasValGt v y 0 := by
              have hrew : y = r + (y - r) := by ring
              rw [hrew]; exact hasValGt_add v hrg hwr
            have := hy_gt.resolve_left hy; linarith [htie_c.1]
          have hG1 : MvPolynomial.eval ![x, r + (y - r)] G ≠ 0 := by rw [add_sub_cancel]; exact hG
          exact ⟨r, Finset.mem_filter.mpr ⟨hr, hr_not_gt⟩, x, y - r, ⟨hx, htie_c.2⟩, hwr, hG1,
            fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [add_sub_cancel])]; exact hsol i⟩
        · left; left; left
          refine ⟨x, y, hx, hy, ?_, hG, hsol⟩
          rw [hβ.2]
          rcases lt_or_gt_of_ne hne1 with hαlt | hαgt
          · rcases lt_or_gt_of_ne hne2 with h1 | h2
            · right; left; exact ⟨h1, hαlt⟩
            · left; exact ⟨h2, by linarith⟩
          · rcases lt_trichotomy (addVal v y) 0 with hylt | hyeq | hygt
            · left; exact ⟨by linarith, by linarith⟩
            · exfalso; exact htie_c ⟨hyeq, hαgt⟩
            · right; right; exact ⟨by linarith, hαgt⟩

/-- Helper 3B.5 (Case C): Diagonal conic `Y² - α X² - β` with `α ∈ 𝒪_Lˣ` and `v(β) ∉ 2 Γ` (`p ≠ 2`). -/
private lemma rat2_diag_conic_unit_noneven_odd_char_Wn [PerfectRing L p]
    (hp2 : p ≠ 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {α β : L} (hα : α ≠ 0 ∧ addVal v α = 0) (hβ : β ≠ 0)
    (hβ_noneven : ∀ x : L, x ≠ 0 → 2 * addVal v x ≠ addVal v β)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  have h2u := two_is_val_unit v p hp2
  obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
  -- 1. Strictly monomial-dominated 2D regions + origin + BOTH non-even 1D axes!
  have hmon2 := rat2_diag_conic_monomial_regions_Wn v p hHensel hNontriv hFinRes hn hα.1 hβ W
  have h00_ne : MvPolynomial.eval ![(0 : L), 0] G ≠ 0 := by dsimp only [G]; simp [hβ]
  have h00 := isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) h00_ne)
  let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
  have haev_y0 : MvPolynomial.aeval ψ_y0 G =
      AddMonoidAlgebra.single ![(2 : ℤ)] (-α) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by
    dsimp only [G, ψ_y0]; rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), zero_sub, sq,
      AddMonoidAlgebra.single_mul_single, mul_one]
    have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    have hz : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
    have h02 : ![(0 : ℤ)] + ![(2 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    rw [h2]; change -(AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ)] 1) -
      AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
    rw [hz, AddMonoidAlgebra.single_mul_single, h02, mul_one, sub_eq_add_neg,
        ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
  have hy0_axis := rat2_axis_quad_noneven_Wn v p hHensel hNontriv hFinRes hn G ψ_y0 (-α) (-β)
    (neg_ne_zero.mpr hα.1) (neg_ne_zero.mpr hβ) haev_y0
    (fun t ht => by rw [addVal_neg v, addVal_neg v, hα.2, zero_add]; exact hβ_noneven t ht) W
  let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
  have haev_x0 : MvPolynomial.aeval ψ_x0 G =
      AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by
    dsimp only [G, ψ_x0]; rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, sq,
      AddMonoidAlgebra.single_mul_single, mul_one]
    have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    have hz : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
    rw [h2, sub_eq_add_neg]; change _ + -AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
    rw [hz, ← AddMonoidAlgebra.single_neg]
  have hx0_axis := rat2_axis_quad_noneven_Wn v p hHensel hNontriv hFinRes hn G ψ_x0 1 (-β)
    one_ne_zero (neg_ne_zero.mpr hβ) haev_x0
    (fun t ht => by rw [addVal_one v, addVal_neg v, zero_add]; exact hβ_noneven t ht) W
  -- 2. Smooth-annulus tie region: `x ≠ 0, 2 v(x) < v(β), y = x * (r + w)` (`r ∈ R_unit, w ∈ 𝔪_L`)!
  let D1_lt : Set L := {x | x ≠ 0 ∧ 2 * addVal v x < addVal v β}
  have hD1l_nz : ∀ x ∈ D1_lt, x ≠ 0 := fun _ hx => hx.1
  have hD1l_inv : ∀ x₀ ∈ D1_lt, ∀ x : L, HasValGt v (x - x₀) (addVal v x₀) → x ∈ D1_lt := fun x₀ hx₀ x hb => by
    have h0 := addVal_add_eq_of_hasValGt v hx₀.1 hb
    have hr : x = x₀ + (x - x₀) := by ring
    rw [← hr] at h0; exact ⟨h0.1, by rw [h0.2]; exact hx₀.2⟩
  let R_unit : Finset L := R.filter fun r => ¬ HasValGt v r 0
  have htie_cell : ∀ r ∈ R_unit, IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x w : L) (_ : x ∈ D1_lt) (_ : HasValGt v w 0) (hG : MvPolynomial.eval ![x, x * (r + w)] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    intro r hr
    have hr_mem : r ∈ R := (Finset.mem_filter.mp hr).1
    have hr_not_gt : ¬ HasValGt v r 0 := (Finset.mem_filter.mp hr).2
    have hr_ne : r ≠ 0 := fun h0 => hr_not_gt (Or.inl h0)
    have hr_val : addVal v r = 0 := le_antisymm
      (by by_contra hlt; exact hr_not_gt (Or.inr (not_le.mp hlt))) ((hR_int r hr_mem).resolve_left hr_ne)
    by_cases hrt : HasValGt v (r ^ 2 - α) 0
    · -- `r² - α ∈ 𝔪_L`: `G(x, x*(r+w)) * x⁻² = (r² - α - β x⁻²) + 2 r w + w²` -> `rat2_laurent_smooth_annulus_Wn`!
      let X1 : MvLaurent 1 L := AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)
      let Xm2 : MvLaurent 1 L := AddMonoidAlgebra.single ![(-2 : ℤ)] (1 : L)
      let ψ_laur : Fin 2 → Polynomial (MvLaurent 1 L) :=
        ![Polynomial.C X1, Polynomial.C X1 * (Polynomial.C (AddMonoidAlgebra.single 0 r) + Polynomial.X)]
      let H_laur : Polynomial (MvLaurent 1 L) :=
        Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2 - α) + AddMonoidAlgebra.single ![(-2 : ℤ)] (-β)) +
        Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) * Polynomial.X + Polynomial.X ^ 2
      have hdiv_laur : MvPolynomial.eval₂Hom (Polynomial.C.comp mvLaurentConstHom) ψ_laur G * Polynomial.C Xm2 =
          H_laur ^ 1 := by
        rw [pow_one]; dsimp only [G, ψ_laur, H_laur, X1, Xm2]
        rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
            MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply, mvLaurentConstHom]
        have hX2_inv : (Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) : Polynomial (MvLaurent 1 L)) ^ 2 *
            Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] (1 : L)) = 1 := by
          rw [sq, ← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
              mul_one, mul_one]
          have hz : ![(1 : ℤ)] + ![(1 : ℤ)] + ![(-2 : ℤ)] = (0 : Fin 1 → ℤ) := by
            funext j; rw [Subsingleton.elim j 0]; simp
          rw [hz, ← AddMonoidAlgebra.one_def, map_one]
        have hmulβ : (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β) : Polynomial (MvLaurent 1 L)) *
            Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] (1 : L)) =
            Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] β) := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        have hsq : (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) + Polynomial.X : Polynomial (MvLaurent 1 L)) ^ 2 =
            Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2)) +
            Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) * Polynomial.X + Polynomial.X ^ 2 := by
          have h2r : (2 : Polynomial (MvLaurent 1 L)) * Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) =
              Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) := by
            rw [two_mul, two_mul, ← map_add, ← AddMonoidAlgebra.single_add]
          have hr2 : (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) : Polynomial (MvLaurent 1 L)) ^ 2 =
              Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2)) := by
            rw [sq, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, sq]
          calc (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) + Polynomial.X) ^ 2
              = (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r)) ^ 2 +
                (2 * Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r)) * Polynomial.X + Polynomial.X ^ 2 := by ring
            _ = _ := by rw [hr2, h2r]
        rw [mul_pow, sub_mul, sub_mul]
        change _ - Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α) * _ * _ -
          Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β) * _ = _
        rw [hmulβ]
        have h1 : (Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) : Polynomial (MvLaurent 1 L)) ^ 2 *
            (Polynomial.C (AddMonoidAlgebra.single 0 r) + Polynomial.X) ^ 2 *
            Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] 1) =
            (Polynomial.C (AddMonoidAlgebra.single 0 r) + Polynomial.X) ^ 2 := by
          calc _ = ((Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] 1)) ^ 2 *
                    Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] 1)) *
                    (Polynomial.C (AddMonoidAlgebra.single 0 r) + Polynomial.X) ^ 2 := by ring
            _ = _ := by rw [hX2_inv, one_mul]
        have h2 : Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α) *
            (Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) : Polynomial (MvLaurent 1 L)) ^ 2 *
            Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] 1) =
            Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α) := by
          rw [mul_assoc, hX2_inv, mul_one]
        rw [h1, h2, hsq]
        have hcomb : (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (r ^ 2)) : Polynomial (MvLaurent 1 L)) -
            Polynomial.C (AddMonoidAlgebra.single 0 α) - Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] β) =
            Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2 - α) + AddMonoidAlgebra.single ![(-2 : ℤ)] (-β)) := by
          rw [← map_sub, ← map_sub, sub_eq_add_neg, sub_eq_add_neg, ← AddMonoidAlgebra.single_neg,
              ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_add, ← sub_eq_add_neg]
        calc Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2)) + Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) * Polynomial.X +
              Polynomial.X ^ 2 - Polynomial.C (AddMonoidAlgebra.single 0 α) -
              Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] β)
            = (Polynomial.C (AddMonoidAlgebra.single 0 (r ^ 2)) - Polynomial.C (AddMonoidAlgebra.single 0 α) -
                Polynomial.C (AddMonoidAlgebra.single ![(-2 : ℤ)] β)) +
              Polynomial.C (AddMonoidAlgebra.single 0 (2 * r)) * Polynomial.X + Polynomial.X ^ 2 := by abel
          _ = _ := by rw [hcomb]
      let W_laur : Fin mw → Wn p n (Localization.Away H_laur) :=
        fun i => wnMap p n (mvPolyLocPullbackLaurPoly ψ_laur G H_laur (Polynomial.C Xm2) 1 hdiv_laur) (W i)
      have hH0 : ∀ x ∈ D1_lt, ∀ q ∈ (H_laur.coeff 0).coeff.support,
          0 < addVal v ((H_laur.coeff 0).coeff q) + (q 0 : ℝ) * addVal v x := by
        intro x hx q hq
        have hc0 : H_laur.coeff 0 = AddMonoidAlgebra.single 0 (r ^ 2 - α) + AddMonoidAlgebra.single ![(-2 : ℤ)] (-β) := by
          dsimp only [H_laur]; simp [Polynomial.coeff_C, Polynomial.coeff_X_pow]
        rw [hc0] at hq ⊢
        have hne : (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (r ^ 2 - α) + AddMonoidAlgebra.single ![(-2 : ℤ)] (-β)).coeff q ≠ 0 :=
          Finsupp.mem_support_iff.mp hq
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply] at hne ⊢
        by_cases hq0 : q = 0
        · subst hq0
          have hne2 : ![(-2 : ℤ)] ≠ (0 : Fin 1 → ℤ) := fun h => by have := congrArg (fun f : Fin 1 → ℤ => f 0) h; simp at this
          simp only [↓reduceIte, hne2, add_zero, Pi.zero_apply, Int.cast_zero, zero_mul] at hne ⊢
          exact hrt.resolve_left hne
        · by_cases hq2 : q = ![(-2 : ℤ)]
          · subst hq2
            have hne0' : (0 : Fin 1 → ℤ) ≠ ![(-2 : ℤ)] := Ne.symm hq0
            simp only [hne0', ↓reduceIte, zero_add, Matrix.cons_val_zero, Int.cast_neg, Int.cast_ofNat, addVal_neg v]
            linarith [hx.2]
          · exfalso; apply hne; simp [Ne.symm hq0, Ne.symm hq2]
      have hH1 : ∀ x ∈ D1_lt, ∀ q ∈ (H_laur.coeff 1 - AddMonoidAlgebra.single 0 (2 * r)).coeff.support,
          0 < addVal v ((H_laur.coeff 1 - AddMonoidAlgebra.single 0 (2 * r)).coeff q) + (q 0 : ℝ) * addVal v x := by
        intro x _ q hq
        have hc1 : H_laur.coeff 1 = AddMonoidAlgebra.single 0 (2 * r) := by
          dsimp only [H_laur]; simp [Polynomial.coeff_C, Polynomial.coeff_X_pow]
        rw [hc1, sub_self] at hq; simp at hq
      have hHj : ∀ j : ℕ, 2 ≤ j → ∀ x ∈ D1_lt, ∀ q ∈ (H_laur.coeff j).coeff.support,
          0 ≤ addVal v ((H_laur.coeff j).coeff q) + (q 0 : ℝ) * addVal v x := by
        intro j hj x _ q hq
        have hcj : H_laur.coeff j = if j = 2 then (1 : MvLaurent 1 L) else 0 := by
          dsimp only [H_laur]; rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow]
          have hj0 : j ≠ 0 := by omega
          have hj1 : j ≠ 1 := by omega
          simp [hj0, hj1]
        rw [hcj] at hq ⊢
        split_ifs at hq ⊢ with hj2
        · rw [AddMonoidAlgebra.one_def] at hq ⊢
          have hq0 : q = 0 := by
            by_contra hne; apply Finsupp.mem_support_iff.mp hq
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
          subst hq0; simp [AddMonoidAlgebra.coeff_single, addVal_one v]
        · simp at hq
      have hsm := rat2_laurent_smooth_annulus_Wn v p hHenselVal hHensel hNontriv hFinRes hn D1_lt hD1l_nz hD1l_inv
        H_laur (2 * r) ⟨mul_ne_zero h2u.1 hr_ne, by rw [addVal_mul v h2u.1 hr_ne, h2u.2, hr_val, add_zero]⟩
        hH0 hH1 hHj W_laur
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hsm
      have hfn_ev : ∀ (x : L) (hx : x ≠ 0) (w : L),
          (fun j : Fin 2 => laurPolyEvalHom x hx w (ψ_laur j)) = ![x, x * (r + w)] := fun x hx w => by
        funext j; fin_cases j
        · change laurPolyEvalHom x hx w (Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L))) = x
          dsimp only [laurPolyEvalHom]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change mvLaurentEval ![x] (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) = x
          rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
        · change laurPolyEvalHom x hx w (Polynomial.C (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) *
            (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) + Polynomial.X)) = x * (r + w)
          dsimp only [laurPolyEvalHom]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
              Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
          change mvLaurentEval ![x] (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : L)) *
            (mvLaurentEval ![x] (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r) + w) = x * (r + w)
          rw [mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_one]; simp
      have hH_ev : ∀ (x : L) (hx : x ≠ 0) (w : L),
          laurPolyEvalHom x hx w H_laur = MvPolynomial.eval ![x, x * (r + w)] G * (x ^ 2)⁻¹ := fun x hx w => by
        have h1 := congrArg (laurPolyEvalHom x hx w) hdiv_laur
        rw [map_mul, pow_one] at h1
        change (laurPolyEvalHom x hx w) (MvPolynomial.eval₂ (Polynomial.C.comp mvLaurentConstHom) ψ_laur G) * _ = _ at h1
        rw [MvPolynomial.hom_eval₂] at h1
        have hcomp : (laurPolyEvalHom x hx w).comp (Polynomial.C.comp mvLaurentConstHom) = RingHom.id L := by
          apply RingHom.ext; intro c
          change (laurPolyEvalHom x hx w) (Polynomial.C (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) c)) = c
          dsimp only [laurPolyEvalHom]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change mvLaurentEval ![x] (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) c) = c
          rw [mvLaurentEval_single]; simp
        rw [hcomp] at h1; rw [← h1]
        have hXm2 : laurPolyEvalHom x hx w (Polynomial.C Xm2) = (x ^ 2)⁻¹ := by
          dsimp only [Xm2, laurPolyEvalHom]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change mvLaurentEval ![x] (AddMonoidAlgebra.single ![(-2 : ℤ)] (1 : L)) = (x ^ 2)⁻¹
          rw [mvLaurentEval_single, Fin.prod_univ_one]; simp [zpow_neg]
        rw [hXm2]; congr 1; exact congrArg (fun q => MvPolynomial.eval q G) (hfn_ev x hx w)
      have hW_ev : ∀ (x : L) (hx : x ≠ 0) (w : L) (h1 : laurPolyEvalHom x hx w H_laur ≠ 0)
          (h2 : MvPolynomial.eval ![x, x * (r + w)] G ≠ 0) (i : Fin mw),
          laurPolyLocWnEval p (W_laur i) hx h1 = mvPolyLocWnEval p (W i) h2 := fun x hx w h1 h2 i => by
        ext k; rw [coeff_laurPolyLocWnEval, coeff_mvPolyLocWnEval]; dsimp only [W_laur]; rw [coeff_wnMap]
        rw [laurPolyLocEvalHom_pullback ψ_laur G H_laur (Polynomial.C Xm2) 1 hdiv_laur x hx w h1 (by rwa [hfn_ev x hx w])]
        have hcg : ∀ (q₁ q₂ : Fin 2 → L) (ha : MvPolynomial.eval q₁ G ≠ 0) (hb : MvPolynomial.eval q₂ G ≠ 0),
            q₁ = q₂ → mvPolyLocEvalHom q₁ ha ((W i).coeff k) = mvPolyLocEvalHom q₂ hb ((W i).coeff k) := by
          rintro q₁ _ ha hb rfl; rfl
        exact hcg _ _ _ _ (hfn_ev x hx w)
      constructor
      · rintro ⟨x, w, hxD, hw, h1, hsol⟩
        have h2 : MvPolynomial.eval ![x, x * (r + w)] G ≠ 0 := fun h0 =>
          h1 (by rw [hH_ev x hxD.1 w, h0, zero_mul])
        exact ⟨x, w, hxD, hw, h2, fun i => by rw [← hW_ev x hxD.1 w h1 h2 i]; exact hsol i⟩
      · rintro ⟨x, w, hxD, hw, h2, hsol⟩
        have h1 : laurPolyEvalHom x hxD.1 w H_laur ≠ 0 := by
          rw [hH_ev x hxD.1 w]; exact mul_ne_zero h2 (inv_ne_zero (pow_ne_zero 2 hxD.1))
        exact ⟨x, w, hxD, hw, h1, fun i => by rw [hW_ev x hxD.1 w h1 h2 i]; exact hsol i⟩
    · -- `r² - α ∈ 𝒪_Lˣ`: `x² (r² - α)` dominates `G(x, x*(r+w))` on `D1_lt × 𝔪_L`!
      have hge : HasValGe v (r ^ 2 - α) 0 := by
        rw [sub_eq_add_neg]; refine CoupledAS.hasValGe_add v ?_ (CoupledAS.hasValGe_neg v (Or.inr (le_of_eq hα.2.symm)))
        rw [sq]; simpa [zero_add] using CoupledAS.hasValGe_mul v (hR_int r hr_mem) (hR_int r hr_mem)
      have hc0_ne : r ^ 2 - α ≠ 0 := fun h0 => hrt (Or.inl h0)
      have hc0_val : addVal v (r ^ 2 - α) = 0 := le_antisymm
        (by by_contra hlt; exact hrt (Or.inr (not_le.mp hlt))) (hge.resolve_left hc0_ne)
      let D2r : Set (Fin 2 → L) := {q | q 0 ∈ D1_lt ∧ q 1 ≠ 0 ∧ HasValGt v (q 1) 0}
      let ψ2r : Fin 2 → MvLaurent 2 L :=
        ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![1, 0] r + AddMonoidAlgebra.single ![1, 1] 1]
      have hdom2r : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2r G) D2r := by
        have haev : MvPolynomial.aeval ψ2r G = AddMonoidAlgebra.single ![(2 : ℤ), 0] (r ^ 2 - α) +
            ∑ i : Fin 3, AddMonoidAlgebra.single (![![(2 : ℤ), 1], ![(2 : ℤ), 2], ![(0 : ℤ), 0]] i)
              (![2 * r, (1 : L), -β] i) := by
          rw [Fin.sum_univ_three]; dsimp only [G, ψ2r]
          rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq, add_mul, mul_add,
            AddMonoidAlgebra.single_mul_single, one_mul, mul_one]
          have h20 : ![(1 : ℤ), 0] + ![(1 : ℤ), 0] = ![(2 : ℤ), 0] := by funext j; fin_cases j <;> simp
          have h21 : ![(1 : ℤ), 0] + ![(1 : ℤ), 1] = ![(2 : ℤ), 1] := by funext j; fin_cases j <;> simp
          have h12 : ![(1 : ℤ), 1] + ![(1 : ℤ), 0] = ![(2 : ℤ), 1] := by funext j; fin_cases j <;> simp
          have h22 : ![(1 : ℤ), 1] + ![(1 : ℤ), 1] = ![(2 : ℤ), 2] := by funext j; fin_cases j <;> simp
          have hz0 : (0 : Fin 2 → ℤ) = ![(0 : ℤ), 0] := by funext j; fin_cases j <;> rfl
          have h020 : ![(0 : ℤ), 0] + ![(2 : ℤ), 0] = ![(2 : ℤ), 0] := by funext j; fin_cases j <;> simp
          rw [h20, h21, h12, h22]
          change _ - AddMonoidAlgebra.single (0 : Fin 2 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ), 0] 1 -
            AddMonoidAlgebra.single (0 : Fin 2 → ℤ) β = _
          rw [hz0, AddMonoidAlgebra.single_mul_single, h020, mul_one, sub_eq_add_neg, sub_eq_add_neg,
              ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
          calc AddMonoidAlgebra.single ![(2 : ℤ), 0] (r * r) + AddMonoidAlgebra.single ![(2 : ℤ), 1] r +
                (AddMonoidAlgebra.single ![(2 : ℤ), 1] r + AddMonoidAlgebra.single ![(2 : ℤ), 2] 1) +
                AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α) + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β)
              = (AddMonoidAlgebra.single ![(2 : ℤ), 0] (r * r) + AddMonoidAlgebra.single ![(2 : ℤ), 0] (-α)) +
                ((AddMonoidAlgebra.single ![(2 : ℤ), 1] r + AddMonoidAlgebra.single ![(2 : ℤ), 1] r) +
                  AddMonoidAlgebra.single ![(2 : ℤ), 2] 1 + AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β)) := by abel
            _ = _ := by
              rw [← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
              rw [show r * r + -α = r * r - α by ring, show r + r = 2 * r by ring]; rfl
        rw [haev]
        refine isTermwiseMonomialDom_single_add_sum v _ (r ^ 2 - α) hc0_ne ![(2 : ℤ), 0]
          (fun i => ![2 * r, (1 : L), -β] i)
          (fun i => ![![(2 : ℤ), 1], ![(2 : ℤ), 2], ![(0 : ℤ), 0]] i) D2r fun q hq i _ => ?_
        have hw_pos : 0 < addVal v (q 1) := hq.2.2.resolve_left hq.2.1
        right; fin_cases i
        · unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp [hc0_val, addVal_mul v h2u.1 hr_ne, h2u.2, hr_val]; linarith
        · unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [hc0_val, addVal_one v]; linarith
        · unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp [hc0_val, addVal_neg v]; linarith [hq.1.2]
      have hc2r := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ2r
        (MvPolynomial.aeval ψ2r G) 1 1 (by rw [mul_one, pow_one]) D2r
        (fun q hq j => by fin_cases j <;> [exact hq.1.1; exact hq.2.1])
        (fun q₀ hq₀ q hb => by
          have h1 := addVal_add_eq_of_hasValGt v hq₀.2.1 (hb 1)
          have hr1 : q 1 = q₀ 1 + (q 1 - q₀ 1) := by ring
          rw [← hr1] at h1
          exact ⟨hD1l_inv (q₀ 0) hq₀.1 (q 0) (hb 0), h1.1, Or.inr (by rw [h1.2]; exact hq₀.2.2.resolve_left hq₀.2.1)⟩)
        hdom2r W
      -- `w = 0, x ∈ D1_lt`: `x² (r² - α) - β` dominated by `x² (r² - α)`!
      let D1r : Set (Fin 1 → L) := {q | q 0 ∈ D1_lt}
      let ψ1r : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, AddMonoidAlgebra.single ![1] r]
      have hdom1r : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ1r G) D1r := by
        have haev : MvPolynomial.aeval ψ1r G = AddMonoidAlgebra.single ![(2 : ℤ)] (r ^ 2 - α) +
            ∑ _i ∈ ({()} : Finset Unit), AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by
          simp only [Finset.sum_singleton]; dsimp only [G, ψ1r]
          rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq, AddMonoidAlgebra.single_mul_single, mul_one]
          have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          have hz : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
          have h02 : ![(0 : ℤ)] + ![(2 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
          rw [h2]
          change AddMonoidAlgebra.single ![(2 : ℤ)] (r * r) -
            AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ)] 1 -
            AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
          rw [hz, AddMonoidAlgebra.single_mul_single, h02, mul_one, sub_eq_add_neg, sub_eq_add_neg,
              ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_add]
          congr 2; ring
        rw [haev]
        refine isTermwiseMonomialDom_single_add_sum v _ (r ^ 2 - α) hc0_ne ![(2 : ℤ)]
          (fun _ => -β) (fun _ => ![(0 : ℤ)]) D1r fun q hq _ _ => Or.inr (by
            unfold mvLaurentDotR; rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp [hc0_val, addVal_neg v]; exact hq.2)
      have hc1r := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ1r
        (MvPolynomial.aeval ψ1r G) 1 1 (by rw [mul_one, pow_one]) D1r
        (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1)
        (fun q₀ hq₀ q hb => hD1l_inv (q₀ 0) hq₀ (q 0) (hb 0)) hdom1r W
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hc2r hc1r)
      have hpt2 : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ2r i)) = ![q 0, q 0 * (r + q 1)] := fun q => by
        funext i; fin_cases i
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] r + AddMonoidAlgebra.single ![1, 1] 1) = q 0 * (r + q 1)
          rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp; ring
      have hpt1 : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ1r i)) = ![q 0, q 0 * (r + 0)] := fun q => by
        funext i; fin_cases i
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] r) = q 0 * (r + 0)
          rw [mvLaurentEval_single, Fin.prod_univ_one]; simp; ring
      constructor
      · rintro (⟨q, hq, hG1, hsol⟩ | ⟨q, hq, hG1, hsol⟩)
        · have hG2 : MvPolynomial.eval ![q 0, q 0 * (r + q 1)] G ≠ 0 := by rwa [← hpt2 q]
          exact ⟨q 0, q 1, hq.1, hq.2.2, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt2 q)]; exact hsol i⟩
        · have hG2 : MvPolynomial.eval ![q 0, q 0 * (r + 0)] G ≠ 0 := by rwa [← hpt1 q]
          exact ⟨q 0, 0, hq, Or.inl rfl, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt1 q)]; exact hsol i⟩
      · rintro ⟨x, w, hxD, hw, hG, hsol⟩
        by_cases hw0 : w = 0
        · right
          have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x] (ψ1r i)) G ≠ 0 := by rw [hpt1 ![x]]; simpa [hw0] using hG
          exact ⟨![x], hxD, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpt1 ![x], hw0]; rfl)]; exact hsol i⟩
        · left
          have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x, w] (ψ2r i)) G ≠ 0 := by rwa [hpt2 ![x, w]]
          exact ⟨![x, w], ⟨hxD, hw0, hw⟩, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpt2 ![x, w]]; rfl)]; exact hsol i⟩
  have htie := isFiniteUnionAffineCosetsWn_biUnion p R_unit _ htie_cell
  have hall := isFiniteUnionAffineCosetsWn_or p
    (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hmon2 h00) hy0_axis)
    (isFiniteUnionAffineCosetsWn_or p hx0_axis htie)
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
  have hpty : ∀ t : L, (fun j : Fin 2 => mvLaurentEval ![t] (ψ_y0 j)) = ![t, 0] := fun t => by
    funext j; fin_cases j
    · change mvLaurentEval ![t] (AddMonoidAlgebra.single ![1] 1) = t; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
    · simp [ψ_y0, mvLaurentEval]
  have hptx : ∀ t : L, (fun j : Fin 2 => mvLaurentEval ![t] (ψ_x0 j)) = ![0, t] := fun t => by
    funext j; fin_cases j
    · simp [ψ_x0, mvLaurentEval]
    · change mvLaurentEval ![t] (AddMonoidAlgebra.single ![1] 1) = t; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
  constructor
  · rintro (((⟨x, y, _, _, _, hG, hsol⟩ | hsol) | ⟨t, _, hG, hsol⟩) | (⟨t, _, hG, hsol⟩ | ⟨r, _, x, w, _, _, hG, hsol⟩))
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨0, 0, h00_ne, hsol⟩
    · have hG' : MvPolynomial.eval ![t, 0] G ≠ 0 := by rwa [← hpty t]
      exact ⟨t, 0, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hpty t)]; exact hsol i⟩
    · have hG' : MvPolynomial.eval ![0, t] G ≠ 0 := by rwa [← hptx t]
      exact ⟨0, t, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hptx t)]; exact hsol i⟩
    · exact ⟨x, x * (r + w), hG, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · left; left; right
        exact fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG h00_ne (by rw [hx, hy])]; exact hsol i
      · right; left
        have hG1 : MvPolynomial.eval (fun j : Fin 2 => mvLaurentEval ![y] (ψ_x0 j)) G ≠ 0 := by
          have hpt : (fun j : Fin 2 => mvLaurentEval ![y] (ψ_x0 j)) = ![x, y] := by rw [hptx y, hx]
          rwa [hpt]
        exact ⟨y, hy, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hptx y, hx])]; exact hsol i⟩
    · by_cases hy : y = 0
      · left; right
        have hG1 : MvPolynomial.eval (fun j : Fin 2 => mvLaurentEval ![x] (ψ_y0 j)) G ≠ 0 := by
          have hpt : (fun j : Fin 2 => mvLaurentEval ![x] (ψ_y0 j)) = ![x, y] := by rw [hpty x, hy]
          rwa [hpt]
        exact ⟨x, hx, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpty x, hy])]; exact hsol i⟩
      · have hne_x := hβ_noneven x hx
        have hne_y := hβ_noneven y hy
        by_cases htie_c : addVal v y = addVal v x ∧ 2 * addVal v x < addVal v β
        · right; right
          have hq_ne : y * x⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero hx)
          have hq_val : addVal v (y * x⁻¹) = 0 := by
            rw [addVal_mul v hy (inv_ne_zero hx), BoundedASOverR1.addVal_inv v hx, htie_c.1, add_neg_cancel]
          obtain ⟨r, hr, hwr⟩ := hR_cov (y * x⁻¹) (Or.inr (le_of_eq hq_val.symm))
          have hr_not_gt : ¬ HasValGt v r 0 := by
            intro hrg
            have hq_gt : HasValGt v (y * x⁻¹) 0 := by
              have hrew : y * x⁻¹ = r + (y * x⁻¹ - r) := by ring
              rw [hrew]; exact hasValGt_add v hrg hwr
            have := hq_gt.resolve_left hq_ne; linarith
          have hy_eq : x * (r + (y * x⁻¹ - r)) = y := by field_simp [hx]; ring
          have hG1 : MvPolynomial.eval ![x, x * (r + (y * x⁻¹ - r))] G ≠ 0 := by rwa [hy_eq]
          exact ⟨r, Finset.mem_filter.mpr ⟨hr, hr_not_gt⟩, x, y * x⁻¹ - r, ⟨hx, htie_c.2⟩, hwr, hG1,
            fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hy_eq])]; exact hsol i⟩
        · left; left; left
          refine ⟨x, y, hx, hy, ?_, hG, hsol⟩
          rw [hα.2, zero_add]
          rcases lt_trichotomy (addVal v y) (addVal v x) with hlt | heq | hgt
          · rcases lt_or_gt_of_ne hne_y with h1 | h2
            · left; exact ⟨by linarith, h1⟩
            · right; right; exact ⟨h2, by linarith⟩
          · rcases lt_or_gt_of_ne hne_x with h1 | h2
            · exfalso; exact htie_c ⟨heq, h1⟩
            · right; right; exact ⟨by linarith, h2⟩
          · rcases lt_or_gt_of_ne hne_x with h1 | h2
            · right; left; exact ⟨by linarith, h1⟩
            · right; right; exact ⟨by linarith, h2⟩

/-- Helper 3B.6 (Case D): Diagonal conic `Y² - α X² - β` when NONE of `v(α), v(β), v(β) - v(α)` lies in `2 Γ`
(100% monomial-dominated — works under `hFinRes` ONLY, ZERO `IsHenselianVal`!). -/
private lemma rat2_diag_conic_all_noneven_odd_char_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n)
    {α β : L} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα_ne : ∀ t : L, t ≠ 0 → 2 * addVal v t ≠ addVal v α)
    (hβ_ne : ∀ t : L, t ≠ 0 → 2 * addVal v t ≠ addVal v β)
    (hβα_ne : ∀ t : L, t ≠ 0 → addVal v α + 2 * addVal v t ≠ addVal v β)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
  have hmon2 := rat2_diag_conic_monomial_regions_Wn v p hHensel hNontriv hFinRes hn hα hβ W
  have h00_ne : MvPolynomial.eval ![(0 : L), 0] G ≠ 0 := by dsimp only [G]; simp [hβ]
  have h00 := isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) h00_ne)
  let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
  have haev_y0 : MvPolynomial.aeval ψ_y0 G =
      AddMonoidAlgebra.single ![(2 : ℤ)] (-α) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by
    dsimp only [G, ψ_y0]; rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), zero_sub, sq,
      AddMonoidAlgebra.single_mul_single, mul_one]
    have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    have hz : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
    have h02 : ![(0 : ℤ)] + ![(2 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    rw [h2]; change -(AddMonoidAlgebra.single (0 : Fin 1 → ℤ) α * AddMonoidAlgebra.single ![(2 : ℤ)] 1) -
      AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
    rw [hz, AddMonoidAlgebra.single_mul_single, h02, mul_one, sub_eq_add_neg,
        ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg]
  have hy0_axis := rat2_axis_quad_noneven_Wn v p hHensel hNontriv hFinRes hn G ψ_y0 (-α) (-β)
    (neg_ne_zero.mpr hα) (neg_ne_zero.mpr hβ) haev_y0
    (fun t ht => by rw [addVal_neg v, addVal_neg v]; exact hβα_ne t ht) W
  let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
  have haev_x0 : MvPolynomial.aeval ψ_x0 G =
      AddMonoidAlgebra.single ![(2 : ℤ)] (1 : L) + AddMonoidAlgebra.single ![(0 : ℤ)] (-β) := by
    dsimp only [G, ψ_x0]; rw [map_sub, map_sub, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, sq,
      AddMonoidAlgebra.single_mul_single, mul_one]
    have h2 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    have hz : (0 : Fin 1 → ℤ) = ![(0 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; rfl
    rw [h2, sub_eq_add_neg]; change _ + -AddMonoidAlgebra.single (0 : Fin 1 → ℤ) β = _
    rw [hz, ← AddMonoidAlgebra.single_neg]
  have hx0_axis := rat2_axis_quad_noneven_Wn v p hHensel hNontriv hFinRes hn G ψ_x0 1 (-β)
    one_ne_zero (neg_ne_zero.mpr hβ) haev_x0
    (fun t ht => by rw [addVal_one v, addVal_neg v, zero_add]; exact hβ_ne t ht) W
  have hall := isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hmon2 h00)
    (isFiniteUnionAffineCosetsWn_or p hy0_axis hx0_axis)
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
  have hpty : ∀ t : L, (fun j : Fin 2 => mvLaurentEval ![t] (ψ_y0 j)) = ![t, 0] := fun t => by
    funext j; fin_cases j
    · change mvLaurentEval ![t] (AddMonoidAlgebra.single ![1] 1) = t; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
    · simp [ψ_y0, mvLaurentEval]
  have hptx : ∀ t : L, (fun j : Fin 2 => mvLaurentEval ![t] (ψ_x0 j)) = ![0, t] := fun t => by
    funext j; fin_cases j
    · simp [ψ_x0, mvLaurentEval]
    · change mvLaurentEval ![t] (AddMonoidAlgebra.single ![1] 1) = t; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
  constructor
  · rintro ((⟨x, y, _, _, _, hG, hsol⟩ | hsol) | (⟨t, _, hG, hsol⟩ | ⟨t, _, hG, hsol⟩))
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨0, 0, h00_ne, hsol⟩
    · have hG' : MvPolynomial.eval ![t, 0] G ≠ 0 := by rwa [← hpty t]
      exact ⟨t, 0, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hpty t)]; exact hsol i⟩
    · have hG' : MvPolynomial.eval ![0, t] G ≠ 0 := by rwa [← hptx t]
      exact ⟨0, t, hG', fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG hG' (hptx t)]; exact hsol i⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · left; right; exact fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG h00_ne (by rw [hx, hy])]; exact hsol i
      · right; right
        have hG1 : MvPolynomial.eval (fun j : Fin 2 => mvLaurentEval ![y] (ψ_x0 j)) G ≠ 0 := by
          have hpt : (fun j : Fin 2 => mvLaurentEval ![y] (ψ_x0 j)) = ![x, y] := by rw [hptx y, hx]
          rwa [hpt]
        exact ⟨y, hy, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hptx y, hx])]; exact hsol i⟩
    · by_cases hy : y = 0
      · right; left
        have hG1 : MvPolynomial.eval (fun j : Fin 2 => mvLaurentEval ![x] (ψ_y0 j)) G ≠ 0 := by
          have hpt : (fun j : Fin 2 => mvLaurentEval ![x] (ψ_y0 j)) = ![x, y] := by rw [hpty x, hy]
          rwa [hpt]
        exact ⟨x, hx, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (by rw [hpty x, hy])]; exact hsol i⟩
      · left; left
        refine ⟨x, y, hx, hy, ?_, hG, hsol⟩
        have hne_yx : 2 * addVal v y ≠ addVal v α + 2 * addVal v x := fun h =>
          hα_ne (y * x⁻¹) (mul_ne_zero hy (inv_ne_zero hx))
            (by rw [addVal_mul v hy (inv_ne_zero hx), BoundedASOverR1.addVal_inv v hx]; linarith)
        have hne_yb : 2 * addVal v y ≠ addVal v β := hβ_ne y hy
        have hne_xb : addVal v α + 2 * addVal v x ≠ addVal v β := hβα_ne x hx
        rcases lt_or_gt_of_ne hne_yx with h1 | h2
        · rcases lt_or_gt_of_ne hne_yb with h3 | h4
          · left; exact ⟨h1, h3⟩
          · right; right; exact ⟨h4, by linarith⟩
        · rcases lt_or_gt_of_ne hne_xb with h3 | h4
          · right; left; exact ⟨h2, h3⟩
          · right; right; exact ⟨by linarith, h4⟩

/-- **PROPOSITION 3A (Complete Diagonal Odd-Char Conics `Y² - α X² - β`, ALL `α, β ≠ 0`, ALL `p ≠ 2`, ALL `n ≥ 1`!):** -/
theorem rat2_diagonal_conic_odd_char_global_Wn [PerfectRing L p]
    (hp2 : p ≠ 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n) {α β : L} (hα : α ≠ 0) (hβ : β ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
  by_cases hβ_ev : ∃ δ : L, δ ≠ 0 ∧ 2 * addVal v δ = addVal v β
  · obtain ⟨δ, hδ_ne, hδ_val⟩ := hβ_ev
    by_cases hα_ev : ∃ γ : L, γ ≠ 0 ∧ 2 * addVal v γ = addVal v α
    · -- Case A: BOTH `v(α), v(β) ∈ 2 Γ`: rescale `X = (δ / γ) X', Y = δ Y'` and divide by `δ²`!
      obtain ⟨γ, hγ_ne, hγ_val⟩ := hα_ev
      let α' : L := α * (γ ^ 2)⁻¹
      let β' : L := β * (δ ^ 2)⁻¹
      have hα' : α' ≠ 0 ∧ addVal v α' = 0 := ⟨mul_ne_zero hα (inv_ne_zero (pow_ne_zero 2 hγ_ne)), by
        dsimp only [α']; rw [addVal_mul v hα (inv_ne_zero (pow_ne_zero 2 hγ_ne)),
          BoundedASOverR1.addVal_inv v (pow_ne_zero 2 hγ_ne), addVal_pow v hγ_ne 2]; push_cast; linarith⟩
      have hβ' : β' ≠ 0 ∧ addVal v β' = 0 := ⟨mul_ne_zero hβ (inv_ne_zero (pow_ne_zero 2 hδ_ne)), by
        dsimp only [β']; rw [addVal_mul v hβ (inv_ne_zero (pow_ne_zero 2 hδ_ne)),
          BoundedASOverR1.addVal_inv v (pow_ne_zero 2 hδ_ne), addVal_pow v hδ_ne 2]; push_cast; linarith⟩
      let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.C (δ * γ⁻¹) * MvPolynomial.X 0, MvPolynomial.C δ * MvPolynomial.X 1]
      let G' : MvPolynomial (Fin 2) L :=
        MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α' * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β'
      have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C (δ ^ 2)⁻¹ = G' ^ 1 := by
        rw [pow_one]; dsimp only [G, G', ψ, α', β']
        simp only [map_sub, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
        have hδc : (MvPolynomial.C δ : MvPolynomial (Fin 2) L) ^ 2 * MvPolynomial.C (δ ^ 2)⁻¹ = 1 := by
          rw [← map_pow, ← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hδ_ne), map_one]
        have hγc : (MvPolynomial.C γ⁻¹ : MvPolynomial (Fin 2) L) ^ 2 = MvPolynomial.C (γ ^ 2)⁻¹ := by
          rw [← map_pow, inv_pow]
        calc (MvPolynomial.C δ ^ 2 * MvPolynomial.X (1 : Fin 2) ^ 2 -
                MvPolynomial.C α * (MvPolynomial.C δ ^ 2 * MvPolynomial.C γ⁻¹ ^ 2 * MvPolynomial.X (0 : Fin 2) ^ 2) -
                MvPolynomial.C β) * MvPolynomial.C (δ ^ 2)⁻¹
            = (MvPolynomial.C δ ^ 2 * MvPolynomial.C (δ ^ 2)⁻¹) * MvPolynomial.X (1 : Fin 2) ^ 2 -
              MvPolynomial.C α * (MvPolynomial.C δ ^ 2 * MvPolynomial.C (δ ^ 2)⁻¹) *
                MvPolynomial.C γ⁻¹ ^ 2 * MvPolynomial.X (0 : Fin 2) ^ 2 -
              MvPolynomial.C β * MvPolynomial.C (δ ^ 2)⁻¹ := by ring
          _ = MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.C (γ ^ 2)⁻¹ * MvPolynomial.X (0 : Fin 2) ^ 2 -
              MvPolynomial.C β * MvPolynomial.C (δ ^ 2)⁻¹ := by rw [hδc, hγc]; ring
      refine rat2_mvPolyLoc_bijection_Wn p ψ (δ ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hδ_ne)) hdiv
        (fun xy => (xy.1 * (γ * δ⁻¹), xy.2 * δ⁻¹))
        (fun x y => by simp [ψ]; constructor <;> field_simp [hδ_ne, hγ_ne]) W ?_
      exact rat2_diag_conic_unit_unit_odd_char_Wn v p hp2 hHenselVal hHensel hNontriv hFinResidue hn hα' hβ' _
    · -- Case B: `v(β) ∈ 2 Γ`, `v(α) ∉ 2 Γ`: rescale `Y = δ Y', X = δ X'`, divide by `δ²`!
      let β' : L := β * (δ ^ 2)⁻¹
      have hβ' : β' ≠ 0 ∧ addVal v β' = 0 := ⟨mul_ne_zero hβ (inv_ne_zero (pow_ne_zero 2 hδ_ne)), by
        dsimp only [β']; rw [addVal_mul v hβ (inv_ne_zero (pow_ne_zero 2 hδ_ne)),
          BoundedASOverR1.addVal_inv v (pow_ne_zero 2 hδ_ne), addVal_pow v hδ_ne 2]; push_cast; linarith⟩
      let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.C δ * MvPolynomial.X 0, MvPolynomial.C δ * MvPolynomial.X 1]
      let G' : MvPolynomial (Fin 2) L :=
        MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β'
      have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C (δ ^ 2)⁻¹ = G' ^ 1 := by
        rw [pow_one]; dsimp only [G, G', ψ, β']
        simp only [map_sub, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
        have h1 : (MvPolynomial.C (δ ^ 2) * MvPolynomial.X (1 : Fin 2) ^ 2 -
            MvPolynomial.C α * (MvPolynomial.C (δ ^ 2) * MvPolynomial.X (0 : Fin 2) ^ 2) -
            MvPolynomial.C β) * MvPolynomial.C (δ ^ 2)⁻¹ =
            MvPolynomial.C (δ ^ 2 * (δ ^ 2)⁻¹) * MvPolynomial.X (1 : Fin 2) ^ 2 -
            MvPolynomial.C (α * (δ ^ 2 * (δ ^ 2)⁻¹)) * MvPolynomial.X (0 : Fin 2) ^ 2 -
            MvPolynomial.C (β * (δ ^ 2)⁻¹) := by simp only [map_mul, map_pow]; ring
        rw [show (MvPolynomial.C δ : MvPolynomial (Fin 2) L) ^ 2 = MvPolynomial.C (δ ^ 2) by rw [map_pow]]
        rw [h1, mul_inv_cancel₀ (pow_ne_zero 2 hδ_ne), mul_one, map_one, one_mul]
        simp only [← map_mul]
      refine rat2_mvPolyLoc_bijection_Wn p ψ (δ ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hδ_ne)) hdiv
        (fun xy => (xy.1 * δ⁻¹, xy.2 * δ⁻¹))
        (fun x y => by simp [ψ]; constructor <;> field_simp [hδ_ne]) W ?_
      exact rat2_diag_conic_noneven_unit_odd_char_Wn v p hp2 hHenselVal hHensel hNontriv hFinResidue hn hα hβ'
        (fun x hx heq => hα_ev ⟨x⁻¹, inv_ne_zero hx, by rw [BoundedASOverR1.addVal_inv v hx]; linarith⟩) _
  · by_cases hα_ev : ∃ γ : L, γ ≠ 0 ∧ 2 * addVal v γ = addVal v α
    · -- Case C: `v(β) ∉ 2 Γ`, `v(α) ∈ 2 Γ`: rescale `X = γ⁻¹ X'`!
      obtain ⟨γ, hγ_ne, hγ_val⟩ := hα_ev
      let α' : L := α * (γ ^ 2)⁻¹
      have hα' : α' ≠ 0 ∧ addVal v α' = 0 := ⟨mul_ne_zero hα (inv_ne_zero (pow_ne_zero 2 hγ_ne)), by
        dsimp only [α']; rw [addVal_mul v hα (inv_ne_zero (pow_ne_zero 2 hγ_ne)),
          BoundedASOverR1.addVal_inv v (pow_ne_zero 2 hγ_ne), addVal_pow v hγ_ne 2]; push_cast; linarith⟩
      let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.C γ⁻¹ * MvPolynomial.X 0, MvPolynomial.X 1]
      let G' : MvPolynomial (Fin 2) L :=
        MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α' * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β
      have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C 1 = G' ^ 1 := by
        rw [map_one, mul_one, pow_one]; dsimp only [G, G', ψ, α']
        simp only [map_sub, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
        rw [show (MvPolynomial.C γ⁻¹ : MvPolynomial (Fin 2) L) ^ 2 = MvPolynomial.C ((γ ^ 2)⁻¹) by
          rw [← map_pow, inv_pow]]
        ring
      refine rat2_mvPolyLoc_bijection_Wn p ψ 1 one_ne_zero hdiv (fun xy => (xy.1 * γ, xy.2))
        (fun x y => by simp [ψ]; field_simp [hγ_ne]) W ?_
      exact rat2_diag_conic_unit_noneven_odd_char_Wn v p hp2 hHenselVal hHensel hNontriv hFinResidue hn hα' hβ
        (fun x hx heq => hβ_ev ⟨x, hx, heq⟩) _
    · by_cases hβα_ev : ∃ δ : L, δ ≠ 0 ∧ addVal v α + 2 * addVal v δ = addVal v β
      · -- Case D1: `v(β) - v(α) ∈ 2 Γ`, `v(α), v(β) ∉ 2 Γ`: swap `(X, Y)` and multiply by `-α⁻¹` -> Case B!
        obtain ⟨δ, hδ_ne, hδ_val⟩ := hβα_ev
        let α' : L := α⁻¹
        let β' : L := -β * α⁻¹ * (δ ^ 2)⁻¹
        have hα' : α' ≠ 0 := inv_ne_zero hα
        have hβ' : β' ≠ 0 ∧ addVal v β' = 0 := ⟨mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβ) (inv_ne_zero hα))
            (inv_ne_zero (pow_ne_zero 2 hδ_ne)), by
          dsimp only [β']
          rw [addVal_mul v (mul_ne_zero (neg_ne_zero.mpr hβ) (inv_ne_zero hα)) (inv_ne_zero (pow_ne_zero 2 hδ_ne)),
              addVal_mul v (neg_ne_zero.mpr hβ) (inv_ne_zero hα), addVal_neg v,
              BoundedASOverR1.addVal_inv v hα, BoundedASOverR1.addVal_inv v (pow_ne_zero 2 hδ_ne),
              addVal_pow v hδ_ne 2]
          push_cast; linarith⟩
        let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.C δ * MvPolynomial.X 1, MvPolynomial.C δ * MvPolynomial.X 0]
        let G' : MvPolynomial (Fin 2) L :=
          MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α' * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β'
        have hu_ne : (-α⁻¹ * (δ ^ 2)⁻¹ : L) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hα)) (inv_ne_zero (pow_ne_zero 2 hδ_ne))
        have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C (-α⁻¹ * (δ ^ 2)⁻¹) = G' ^ 1 := by
          rw [pow_one]; dsimp only [G, G', ψ, α', β']
          simp only [map_sub, map_mul, map_pow, map_neg, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
          have hδc : (MvPolynomial.C δ : MvPolynomial (Fin 2) L) ^ 2 * MvPolynomial.C (δ ^ 2)⁻¹ = 1 := by
            rw [← map_pow, ← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hδ_ne), map_one]
          have hαc : (MvPolynomial.C α : MvPolynomial (Fin 2) L) * MvPolynomial.C α⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hα, map_one]
          calc (MvPolynomial.C δ ^ 2 * MvPolynomial.X (0 : Fin 2) ^ 2 -
                  MvPolynomial.C α * (MvPolynomial.C δ ^ 2 * MvPolynomial.X (1 : Fin 2) ^ 2) - MvPolynomial.C β) *
                (-(MvPolynomial.C α⁻¹) * MvPolynomial.C (δ ^ 2)⁻¹)
              = (MvPolynomial.C α * MvPolynomial.C α⁻¹) * (MvPolynomial.C δ ^ 2 * MvPolynomial.C (δ ^ 2)⁻¹) *
                  MvPolynomial.X (1 : Fin 2) ^ 2 -
                MvPolynomial.C α⁻¹ * (MvPolynomial.C δ ^ 2 * MvPolynomial.C (δ ^ 2)⁻¹) *
                  MvPolynomial.X (0 : Fin 2) ^ 2 -
                -(MvPolynomial.C β) * MvPolynomial.C α⁻¹ * MvPolynomial.C (δ ^ 2)⁻¹ := by ring
            _ = MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α⁻¹ * MvPolynomial.X (0 : Fin 2) ^ 2 -
                -(MvPolynomial.C β) * MvPolynomial.C α⁻¹ * MvPolynomial.C (δ ^ 2)⁻¹ := by rw [hαc, hδc]; ring
        refine rat2_mvPolyLoc_bijection_Wn p ψ (-α⁻¹ * (δ ^ 2)⁻¹) hu_ne hdiv
          (fun xy => (xy.2 * δ⁻¹, xy.1 * δ⁻¹))
          (fun x y => by simp [ψ]; constructor <;> field_simp [hδ_ne]) W ?_
        exact rat2_diag_conic_noneven_unit_odd_char_Wn v p hp2 hHenselVal hHensel hNontriv hFinResidue hn hα' hβ'
          (fun x hx heq => hα_ev ⟨x, hx, by dsimp only [α'] at heq; rw [BoundedASOverR1.addVal_inv v hα] at heq; linarith⟩) _
      · -- Case D2: NONE of `v(α), v(β), v(β) - v(α)` in `2 Γ`: 100% monomial-dominated!
        exact rat2_diag_conic_all_noneven_odd_char_Wn v p hHensel hNontriv hFinRes hn hα hβ
          (fun t ht heq => hα_ev ⟨t, ht, heq⟩) (fun t ht heq => hβ_ev ⟨t, ht, heq⟩)
          (fun t ht heq => hβα_ev ⟨t, ht, heq⟩) W

/-- **THEOREM 3B (Complete Unconditional Odd-Characteristic Conics Theorem — ALL `p ≠ 2`, ALL `n ≥ 1`, ALL Nonzero Degree-`≤ 2` Polynomials!):**
For **EVERY** odd prime `p ≠ 2`, **EVERY** Witt length `n ≥ 1`, and **EVERY** nonzero conic
`G(X, Y) = a X² + b X Y + c Y² + d X + e Y + f ≠ 0` over ANY perfect rank-1 Henselian valued field
`(L, v)` with finite residue field `hFinResidue` (arbitrary rank-1 value group `Γ ⊆ ℝ`):
the global joint `W_n`-image of ANY tuple `W : Fin mw → Wn p n (Localization.Away G)` on
`{(x, y) ∈ L² | G(x, y) ≠ 0}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_conic_odd_char_global_Wn [PerfectRing L p]
    (hp2 : p ≠ 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a b c d e f : L)
    (hG_ne : MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
             MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
             MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
             MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
             MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
       MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
       MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
       MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
       MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
      MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
      MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  have h2_ne : (2 : L) ≠ 0 := (two_is_val_unit v p hp2).1
  -- Core solver when `c' ≠ 0`: complete the square in `Y`, then classify by `a'`, `d'`, `β`!
  have hsolve_c : ∀ (a' b' c' d' e' f' : L), c' ≠ 0 →
      ∀ (W' : Fin mw → Wn p n (Localization.Away
        (MvPolynomial.C a' * MvPolynomial.X (0 : Fin 2) ^ 2 +
         MvPolynomial.C b' * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
         MvPolynomial.C c' * MvPolynomial.X (1 : Fin 2) ^ 2 +
         MvPolynomial.C d' * MvPolynomial.X (0 : Fin 2) +
         MvPolynomial.C e' * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f'))),
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.C a' * MvPolynomial.X (0 : Fin 2) ^ 2 +
           MvPolynomial.C b' * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
           MvPolynomial.C c' * MvPolynomial.X (1 : Fin 2) ^ 2 +
           MvPolynomial.C d' * MvPolynomial.X (0 : Fin 2) +
           MvPolynomial.C e' * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f') ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W' i) hG) (ξ i) := by
    intro a' b' c' d' e' f' hc' W'
    let G0 : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a' * MvPolynomial.X (0 : Fin 2) ^ 2 +
      MvPolynomial.C b' * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C c' * MvPolynomial.X (1 : Fin 2) ^ 2 +
      MvPolynomial.C d' * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C e' * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f'
    -- Shift `Y = Y₁ - (b'/(2c')) X - e'/(2c')` and divide by `c'`:
    let lam1 : L := -b' * (2 * c')⁻¹
    let μ1 : L := -e' * (2 * c')⁻¹
    let a1 : L := (a' - b' ^ 2 * (4 * c')⁻¹) * c'⁻¹
    let d1 : L := (d' - b' * e' * (2 * c')⁻¹) * c'⁻¹
    let f1 : L := (f' - e' ^ 2 * (4 * c')⁻¹) * c'⁻¹
    let G1 : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C a1 * MvPolynomial.X (0 : Fin 2) ^ 2 +
      MvPolynomial.C d1 * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C f1
    let ψ1 : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C lam1 * MvPolynomial.X 0 + MvPolynomial.C μ1]
    have h4_ne : (4 : L) ≠ 0 := by rw [show (4 : L) = 2 * 2 by ring]; exact mul_ne_zero h2_ne h2_ne
    have hdiv1 : MvPolynomial.bind₁ ψ1 G0 * MvPolynomial.C c'⁻¹ = G1 ^ 1 := by
      rw [pow_one]; dsimp only [G0, G1, ψ1]
      simp only [map_add, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hX02 : (a' + b' * lam1 + c' * lam1 ^ 2) * c'⁻¹ = a1 := by
        dsimp only [lam1, a1]; field_simp [h2_ne, h4_ne, hc']; ring
      have hX01 : (b' + 2 * c' * lam1) * c'⁻¹ = 0 := by
        dsimp only [lam1]; field_simp [h2_ne, hc']; ring
      have hX10 : (2 * c' * μ1 + e') * c'⁻¹ = 0 := by
        dsimp only [μ1]; field_simp [h2_ne, hc']; ring
      have hX0 : (b' * μ1 + 2 * c' * lam1 * μ1 + e' * lam1 + d') * c'⁻¹ = d1 := by
        dsimp only [lam1, μ1, d1]; field_simp [h2_ne, hc']; ring
      have hC0 : (c' * μ1 ^ 2 + e' * μ1 + f') * c'⁻¹ = f1 := by
        dsimp only [μ1, f1]; field_simp [h2_ne, h4_ne, hc']; ring
      have hc1 : c' * c'⁻¹ = 1 := mul_inv_cancel₀ hc'
      calc (MvPolynomial.C a' * MvPolynomial.X (0 : Fin 2) ^ 2 +
              MvPolynomial.C b' * MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C lam1 * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C μ1) +
              MvPolynomial.C c' * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C lam1 * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C μ1) ^ 2 +
              MvPolynomial.C d' * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C e' * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C lam1 * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C μ1) +
              MvPolynomial.C f') * MvPolynomial.C c'⁻¹
          = MvPolynomial.C (c' * c'⁻¹) * MvPolynomial.X (1 : Fin 2) ^ 2 +
            MvPolynomial.C ((b' + 2 * c' * lam1) * c'⁻¹) * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.C ((2 * c' * μ1 + e') * c'⁻¹) * MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.C ((a' + b' * lam1 + c' * lam1 ^ 2) * c'⁻¹) * MvPolynomial.X (0 : Fin 2) ^ 2 +
            MvPolynomial.C ((b' * μ1 + 2 * c' * lam1 * μ1 + e' * lam1 + d') * c'⁻¹) * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C ((c' * μ1 ^ 2 + e' * μ1 + f') * c'⁻¹) := by
            simp only [map_add, map_mul, map_pow, map_ofNat]; ring
        _ = _ := by rw [hc1, hX01, hX10, hX02, hX0, hC0]; simp
    refine rat2_mvPolyLoc_bijection_Wn p ψ1 c'⁻¹ (inv_ne_zero hc') hdiv1
      (fun xy => (xy.1, xy.2 - lam1 * xy.1 - μ1))
      (fun x y => by simp [ψ1]; ring) W' ?_
    by_cases ha1 : a1 = 0
    · by_cases hd1 : d1 = 0
      · -- Pure univariate quadratic `Y² - (-f1)`!
        let G2 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C (-f1)
        have hG12 : G1 = G2 := by dsimp only [G1, G2]; rw [ha1, hd1]; simp [sub_neg_eq_add]
        let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.X 1]
        have hdiv2 : MvPolynomial.bind₁ ψ_id G1 * MvPolynomial.C 1 = G2 ^ 1 := by
          rw [map_one, mul_one, pow_one, hG12]
          have hψ : ψ_id = MvPolynomial.X := by funext j; fin_cases j <;> rfl
          rw [hψ, MvPolynomial.bind₁_X_left]; rfl
        refine rat2_mvPolyLoc_bijection_Wn p ψ_id 1 one_ne_zero hdiv2 id (fun x y => by simp [ψ_id]) _ ?_
        exact rat2_quad_Y_only_odd_char_global_Wn v p hp2 hHenselVal hHensel hNontriv hFinResidue hn (-f1) _
      · -- Parabola `Y² + d1 X + f1` (`d1 ≠ 0`): polynomial bijection `X = (Y' - X'² - f1) / d1, Y = X'` -> `G = Y'`!
        let ψ_par : Fin 2 → MvPolynomial (Fin 2) L :=
          ![MvPolynomial.C d1⁻¹ * (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.C f1), MvPolynomial.X 0]
        have hdiv_par : MvPolynomial.bind₁ ψ_par G1 * MvPolynomial.C 1 = MvPolynomial.X (1 : Fin 2) ^ 1 := by
          rw [map_one, mul_one, pow_one]; dsimp only [G1, ψ_par]; rw [ha1]
          simp only [map_add, map_mul, map_pow, map_zero, zero_mul, add_zero, MvPolynomial.bind₁_C_right,
            MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hd1c : (MvPolynomial.C d1 : MvPolynomial (Fin 2) L) * MvPolynomial.C d1⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hd1, map_one]
          calc MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C d1 * (MvPolynomial.C d1⁻¹ *
                (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C f1)) + MvPolynomial.C f1
              = MvPolynomial.X (0 : Fin 2) ^ 2 + (MvPolynomial.C d1 * MvPolynomial.C d1⁻¹) *
                (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C f1) + MvPolynomial.C f1 := by ring
            _ = _ := by rw [hd1c]; ring
        refine rat2_mvPolyLoc_bijection_Wn p ψ_par 1 one_ne_zero hdiv_par
          (fun xy => (xy.2, xy.2 ^ 2 + d1 * xy.1 + f1))
          (fun x y => by simp [ψ_par]; field_simp [hd1]; ring) _ ?_
        exact rat2_X1_global_Wn v p hHensel hNontriv hFinRes hn _
    · -- `a1 ≠ 0`: complete the square in `X` (`X = X₂ - d1 / (2 a1)`) -> `Y² - (-a1) X₂² - β₂`!
      let μ2 : L := -d1 * (2 * a1)⁻¹
      let α2 : L := -a1
      let β2 : L := -(f1 - d1 ^ 2 * (4 * a1)⁻¹)
      have hα2 : α2 ≠ 0 := neg_ne_zero.mpr ha1
      let G2 : MvPolynomial (Fin 2) L :=
        MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α2 * MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C β2
      let ψ2 : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0 + MvPolynomial.C μ2, MvPolynomial.X 1]
      have hdiv2 : MvPolynomial.bind₁ ψ2 G1 * MvPolynomial.C 1 = G2 ^ 1 := by
        rw [map_one, mul_one, pow_one]; dsimp only [G1, G2, ψ2]
        simp only [map_add, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hX0 : 2 * a1 * μ2 + d1 = 0 := by dsimp only [μ2]; field_simp [h2_ne, ha1]; ring
        have hC0 : a1 * μ2 ^ 2 + d1 * μ2 + f1 = -β2 := by dsimp only [μ2, β2]; field_simp [h2_ne, h4_ne, ha1]; ring
        calc MvPolynomial.X 1 ^ 2 + MvPolynomial.C a1 * (MvPolynomial.X 0 + MvPolynomial.C μ2) ^ 2 +
              MvPolynomial.C d1 * (MvPolynomial.X 0 + MvPolynomial.C μ2) + MvPolynomial.C f1
            = MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C (-a1) * MvPolynomial.X (0 : Fin 2) ^ 2 +
              MvPolynomial.C (2 * a1 * μ2 + d1) * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C (a1 * μ2 ^ 2 + d1 * μ2 + f1) := by
              simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]; ring
          _ = _ := by rw [hX0, hC0]; dsimp only [α2]; simp [sub_eq_add_neg]
      refine rat2_mvPolyLoc_bijection_Wn p ψ2 1 one_ne_zero hdiv2 (fun xy => (xy.1 - μ2, xy.2))
        (fun x y => by simp [ψ2]) _ ?_
      by_cases hβ2 : β2 = 0
      · -- `β2 = 0`: `Y² - α2 X²` via Wave 10's `rat2_binomial_curve_general_global_Wn`!
        let G3 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C α2 * MvPolynomial.X (0 : Fin 2) ^ 2
        have hG23 : G2 = G3 := by dsimp only [G2, G3]; rw [hβ2, map_zero, sub_zero]
        let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.X 1]
        have hdiv3 : MvPolynomial.bind₁ ψ_id G2 * MvPolynomial.C 1 = G3 ^ 1 := by
          rw [map_one, mul_one, pow_one, hG23]
          have hψ : ψ_id = MvPolynomial.X := by funext j; fin_cases j <;> rfl
          rw [hψ, MvPolynomial.bind₁_X_left]; rfl
        refine rat2_mvPolyLoc_bijection_Wn p ψ_id 1 one_ne_zero hdiv3 id (fun x y => by simp [ψ_id]) _ ?_
        exact rat2_binomial_curve_general_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn
          (by decide) (by decide) hα2 _
      · exact rat2_diagonal_conic_odd_char_global_Wn v p hp2 hHenselVal hHensel hNontriv hFinResidue hn hα2 hβ2 _
  -- Now dispatch on `(c, a, b, d, e, f)`!
  by_cases hc : c ≠ 0
  · exact hsolve_c a b c d e f hc W
  · push Not at hc
    by_cases ha : a ≠ 0
    · -- Swap `(X, Y)` so `c' = a ≠ 0`!
      let G_orig := MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
      let G_sw := MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C e * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C d * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
      let ψ_sw : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 1, MvPolynomial.X 0]
      have hdiv_sw : MvPolynomial.bind₁ ψ_sw G_orig * MvPolynomial.C 1 = G_sw ^ 1 := by
        rw [map_one, mul_one, pow_one]; dsimp only [G_orig, G_sw, ψ_sw]
        simp only [map_add, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      refine rat2_mvPolyLoc_bijection_Wn p ψ_sw 1 one_ne_zero hdiv_sw (fun xy => (xy.2, xy.1))
        (fun x y => by simp [ψ_sw]) W ?_
      exact hsolve_c c b a e d f ha _
    · push Not at ha
      by_cases hb : b ≠ 0
      · -- `a = c = 0, b ≠ 0`: rotate `X = X' + Y', Y = X' - Y'` -> `b X Y = b X'² - b Y'²` (`c' = -b ≠ 0`)!
        let G_orig := MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
          MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
          MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
        let G_rot := MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) ^ 2 +
          MvPolynomial.C 0 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C (-b) * MvPolynomial.X (1 : Fin 2) ^ 2 +
          MvPolynomial.C (d + e) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (d - e) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
        let ψ_rot : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 - MvPolynomial.X 1]
        have hdiv_rot : MvPolynomial.bind₁ ψ_rot G_orig * MvPolynomial.C 1 = G_rot ^ 1 := by
          rw [map_one, mul_one, pow_one]; dsimp only [G_orig, G_rot, ψ_rot]; rw [ha, hc]
          simp only [map_add, map_sub, map_mul, map_zero, map_neg, zero_mul, zero_add, add_zero,
            MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        refine rat2_mvPolyLoc_bijection_Wn p ψ_rot 1 one_ne_zero hdiv_rot
          (fun xy => ((xy.1 + xy.2) * (2 : L)⁻¹, (xy.1 - xy.2) * (2 : L)⁻¹))
          (fun x y => by simp [ψ_rot]; constructor <;> field_simp [h2_ne] <;> ring) W ?_
        exact hsolve_c b 0 (-b) (d + e) (d - e) f (neg_ne_zero.mpr hb) _
      · push Not at hb
        -- `a = b = c = 0`: linear or constant `d X + e Y + f ≠ 0`!
        let G_orig := MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
          MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
          MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
        by_cases he : e ≠ 0
        · let ψ_lin : Fin 2 → MvPolynomial (Fin 2) L :=
            ![MvPolynomial.X 0, MvPolynomial.C e⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C d * MvPolynomial.X 0 - MvPolynomial.C f)]
          have hdiv_lin : MvPolynomial.bind₁ ψ_lin G_orig * MvPolynomial.C 1 = MvPolynomial.X (1 : Fin 2) ^ 1 := by
            rw [map_one, mul_one, pow_one]; dsimp only [G_orig, ψ_lin]; rw [ha, hb, hc]
            simp only [map_add, map_mul, map_zero, zero_mul, zero_add,
              MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
            have hec : (MvPolynomial.C e : MvPolynomial (Fin 2) L) * MvPolynomial.C e⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel₀ he, map_one]
            calc MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e * (MvPolynomial.C e⁻¹ *
                  (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C f)) + MvPolynomial.C f
                = MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) + (MvPolynomial.C e * MvPolynomial.C e⁻¹) *
                  (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C f) + MvPolynomial.C f := by ring
              _ = _ := by rw [hec]; ring
          refine rat2_mvPolyLoc_bijection_Wn p ψ_lin 1 one_ne_zero hdiv_lin (fun xy => (xy.1, d * xy.1 + e * xy.2 + f))
            (fun x y => by simp [ψ_lin]; field_simp [he]; ring) W ?_
          exact rat2_X1_global_Wn v p hHensel hNontriv hFinRes hn _
        · push Not at he
          by_cases hd : d ≠ 0
          · let ψ_lin : Fin 2 → MvPolynomial (Fin 2) L :=
              ![MvPolynomial.C d⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C f), MvPolynomial.X 0]
            have hdiv_lin : MvPolynomial.bind₁ ψ_lin G_orig * MvPolynomial.C 1 = MvPolynomial.X (1 : Fin 2) ^ 1 := by
              rw [map_one, mul_one, pow_one]; dsimp only [G_orig, ψ_lin]; rw [ha, hb, hc, he]
              simp only [map_add, map_mul, map_zero, zero_mul, zero_add, add_zero,
                MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero]
              have hdc : (MvPolynomial.C d : MvPolynomial (Fin 2) L) * MvPolynomial.C d⁻¹ = 1 := by
                rw [← map_mul, mul_inv_cancel₀ hd, map_one]
              calc MvPolynomial.C d * (MvPolynomial.C d⁻¹ * (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C f)) + MvPolynomial.C f
                  = (MvPolynomial.C d * MvPolynomial.C d⁻¹) * (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C f) + MvPolynomial.C f := by ring
                _ = _ := by rw [hdc]; ring
            refine rat2_mvPolyLoc_bijection_Wn p ψ_lin 1 one_ne_zero hdiv_lin (fun xy => (xy.2, d * xy.1 + f))
              (fun x y => by simp [ψ_lin]; field_simp [hd]) W ?_
            exact rat2_X1_global_Wn v p hHensel hNontriv hFinRes hn _
          · push Not at hd
            have hf : f ≠ 0 := fun hf0 => hG_ne (by rw [ha, hb, hc, hd, he, hf0]; simp)
            let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.X 1]
            have hdiv_c : MvPolynomial.bind₁ ψ_id G_orig * MvPolynomial.C f⁻¹ = (1 : MvPolynomial (Fin 2) L) ^ 1 := by
              rw [pow_one]; dsimp only [G_orig, ψ_id]; rw [ha, hb, hc, hd, he]
              simp only [map_zero, zero_mul, zero_add, add_zero, MvPolynomial.bind₁_C_right]
              rw [← map_mul, mul_inv_cancel₀ hf, map_one]
            refine rat2_mvPolyLoc_bijection_Wn p ψ_id f⁻¹ (inv_ne_zero hf) hdiv_c id (fun x y => by simp [ψ_id]) W ?_
            exact rat2_const_one_global_Wn v p hHensel hNontriv hFinRes hn _

end CompleteOddCharConics

/-!
## Section 4: Infinite-Residue Non-Split Laurent × Rational Master Engine & Global ADE Singularities

In this section we remove the base-field splitting hypothesis from Wave 10's infinite-residue
engine (`rat2_laurent_split_poly_global_infinite_res_Wn`), proving **Theorem 4A**
(`rat2_laurent_general_poly_global_infinite_res_Wn`) for **arbitrary** non-split `G_U ∈ L[U]`
splitting over a finite perfect extension `(E, vE)` using **ONLY `hFinRes_E`** — with **ZERO**
residue-field finiteness (`hFinResidue`) and **ZERO** Henselianity (`IsHenselianVal`).

Immediate corollaries over infinite residue fields (ZERO `hFinResidue`, ZERO `IsHenselianVal`):
- **Corollary 4B (`rat2_univariate_general_infinite_res_Wn`)**: arbitrary non-split univariate
  denominators `Q(Y) ∈ L[Y]` in two variables.
- **Theorem 4C (`rat2_monomial_times_binomial_global_infinite_res_Wn`)**: arbitrary monomial ×
  non-split binomial curves `X^{r_x} Y^{r_y} (Y^a - c X^b)`.
- **Corollary 4D (`rat2_binomial_curve_general_infinite_res_Wn`)**: ALL non-split binomial curves
  `Y^a - c X^b` (`a, b ≥ 1, c ≠ 0`), removing Wave 10's splitting assumption.
- **Corollaries 4E (`rat2_ADE_Ak/Dk/E6/E7/E8_infinite_res_Wn`)**: ALL FIVE global ADE plane-curve
  singularity families (`A_k, D_k, E_6, E_7, E_8`) over infinite residue fields!
-/

section InfiniteResidueNonSplitAndADE

/-! ### Part 4A: Valuation-Extension, Frobenius `S`-ASW Reduction, and `Nonneg1` Local Shell Helpers -/

section NSBaseHelpers

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))

private lemma ns_addVal_ext {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) (x : L) :
    addVal vE (algebraMap L E x) = addVal v x := by
  by_cases hx : x = 0
  · subst hx; simp [addVal]
  · have hax : algebraMap L E x ≠ 0 := fun h0 => hx ((algebraMap L E).injective (by simpa using h0))
    have h1 := val_eq_ofAdd_neg_addVal vE hax
    rw [hv_ext, val_eq_ofAdd_neg_addVal v hx] at h1
    have h2 := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp h1)
    simpa using h2.symm

private lemma ns_hasValGe_iff_ext {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) {x : L} {γ : ℝ} :
    HasValGe v x γ ↔ HasValGe vE (algebraMap L E x) γ := by
  unfold HasValGe
  rw [map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective, ns_addVal_ext v vE hv_ext]

private lemma ns_hasValGt_iff_ext {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) {x : L} {γ : ℝ} :
    HasValGt v x γ ↔ HasValGt vE (algebraMap L E x) γ := by
  unfold HasValGt
  rw [map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective, ns_addVal_ext v vE hv_ext]

private lemma ns_exists_notMem_finset_of_nontriv (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (S : Finset L) : ∃ u : L, u ∉ S := by
  obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
  have hπ_pos : 0 < addVal v π :=
    ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt).resolve_left hπ_ne
  have hinj : Function.Injective (fun k : ℕ => π ^ k) := by
    intro k₁ k₂ h
    have hv := congrArg (addVal v) h
    rw [addVal_pow v hπ_ne k₁, addVal_pow v hπ_ne k₂] at hv
    exact_mod_cast (mul_right_cancel₀ hπ_pos.ne' hv)
  obtain ⟨u, _, hu_not⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset S
  exact ⟨u, hu_not⟩

private lemma ns_addVal_eq_of_ball {k : ℕ} {q₀ q : Fin k → L}
    (hq₀ : ∀ j : Fin k, q₀ j ≠ 0)
    (hball : ∀ j : Fin k, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) :
    ∀ j : Fin k, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
  have hrew : q j = q₀ j + (q j - q₀ j) := by ring
  rw [hrew]; exact addVal_add_eq_of_hasValGt v (hq₀ j) (hball j)

private lemma ns_prod_one_add_sub_one_hasValGe {ι : Type*} (s : Finset ι) (z : ι → L) {η : ℝ} (hη : 0 ≤ η)
    (hz : ∀ j ∈ s, HasValGe v (z j) η) :
    HasValGe v ((∏ j ∈ s, (1 + z j)) - 1) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasValGe_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hza : HasValGe v (z a) η := hz a (Finset.mem_insert_self a s)
    have hzs : HasValGe v ((∏ j ∈ s, (1 + z j)) - 1) η :=
      ih fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hrew : (1 + z a) * (∏ j ∈ s, (1 + z j)) - 1 =
        z a + ((∏ j ∈ s, (1 + z j)) - 1) + z a * ((∏ j ∈ s, (1 + z j)) - 1) := by ring
    rw [hrew]
    apply CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v hza hzs)
    exact CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v hza hzs)

private lemma ns_prod_one_add_sub_one_hasValGt_zero {ι : Type*} (s : Finset ι) (z : ι → L)
    (hz : ∀ j ∈ s, HasValGt v (z j) 0) :
    HasValGt v ((∏ j ∈ s, (1 + z j)) - 1) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasValGt_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hza := hz a (Finset.mem_insert_self a s)
    have hzs := ih fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hrew : (1 + z a) * (∏ j ∈ s, (1 + z j)) - 1 =
        z a + ((∏ j ∈ s, (1 + z j)) - 1) + z a * ((∏ j ∈ s, (1 + z j)) - 1) := by ring
    rw [hrew]
    apply hasValGt_add v (hasValGt_add v hza hzs)
    have hm := hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hza) hzs
    rwa [zero_add] at hm

private lemma ns_pow_one_add_sub_one_hasValGe {z : L} {η : ℝ} (hη : 0 ≤ η)
    (hz : HasValGe v z η) (m : ℕ) : HasValGe v ((1 + z) ^ m - 1) η := by
  have hprod := ns_prod_one_add_sub_one_hasValGe v (Finset.range m) (fun _ => z) hη (fun _ _ => hz)
  simpa only [Finset.prod_const, Finset.card_range] using hprod

private lemma ns_pow_one_add_sub_one_hasValGt_zero {z : L} (hz : HasValGt v z 0) (m : ℕ) :
    HasValGt v ((1 + z) ^ m - 1) 0 := by
  have hprod := ns_prod_one_add_sub_one_hasValGt_zero v (Finset.range m) (fun _ => z) (fun _ _ => hz)
  simpa only [Finset.prod_const, Finset.card_range] using hprod

private lemma ns_zpow_one_add_sub_one_hasValGt_zero {z : L} (hz : HasValGt v z 0) (m : ℤ) :
    HasValGt v ((1 + z) ^ m - 1) 0 := by
  obtain ⟨h1z_ne, h1z_val'⟩ := addVal_add_eq_of_hasValGt v one_ne_zero (y := z) (by rwa [addVal_one])
  have h1z_val : addVal v (1 + z) = 0 := by rwa [addVal_one] at h1z_val'
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact ns_pow_one_add_sub_one_hasValGt_zero v hz k
  | negSucc k =>
    rw [zpow_negSucc]
    have hpow_ne : (1 + z) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) h1z_ne
    have hpow_val : addVal v ((1 + z) ^ (k + 1)) = 0 := by
      rw [addVal_pow v h1z_ne (k + 1), h1z_val, mul_zero]
    have hrew : ((1 + z) ^ (k + 1))⁻¹ - 1 = -(((1 + z) ^ (k + 1))⁻¹ * ((1 + z) ^ (k + 1) - 1)) := by
      field_simp [hpow_ne]; ring
    rw [hrew]; apply hasValGt_neg v
    have hinv_ge : HasValGe v ((1 + z) ^ (k + 1))⁻¹ 0 := by
      right; rw [BoundedASOverR1.addVal_inv v hpow_ne, hpow_val, neg_zero]
    have hm := hasValGt_mul_of_ge_gt v hinv_ge (ns_pow_one_add_sub_one_hasValGt_zero v hz (k + 1))
    rwa [zero_add] at hm

private lemma ns_hasValGe_pow {x : L} {γ : ℝ} (hx : HasValGe v x γ) (m : ℕ) :
    HasValGe v (x ^ m) ((m : ℝ) * γ) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact Or.inr (by rw [addVal_one])
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact CoupledAS.hasValGe_mul v ih hx

private lemma ns_hasValGe_pow_zero {x : L} (hx : HasValGe v x 0) (m : ℕ) :
    HasValGe v (x ^ m) 0 := by
  have h := ns_hasValGe_pow v hx m; rwa [mul_zero] at h

private lemma ns_poly_eval_hasValGe_zero (N : Polynomial L) (hN : ∀ d, HasValGe v (N.coeff d) 0)
    {u : L} (hu : HasValGe v u 0) : HasValGe v (N.eval u) 0 := by
  rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
  apply hasValGe_sum v; intro d _
  have hm := CoupledAS.hasValGe_mul v (hN d) (ns_hasValGe_pow_zero v hu d)
  rwa [add_zero] at hm

private lemma ns_poly_eval_add_sub_hasValGt_zero (N : Polynomial L) (hN : ∀ d, HasValGe v (N.coeff d) 0)
    {u δ : L} (hu : HasValGe v u 0) (hδ : HasValGt v δ 0) :
    HasValGt v (N.eval (u + δ) - N.eval u) 0 := by
  have hpow_diff : ∀ k : ℕ, HasValGt v ((u + δ) ^ k - u ^ k) 0 := fun k => by
    induction k with
    | zero => simp [hasValGt_zero]
    | succ k ih =>
      have hrew : (u + δ) ^ (k + 1) - u ^ (k + 1) =
          (u + δ) ^ k * δ + ((u + δ) ^ k - u ^ k) * u := by ring
      rw [hrew]
      have hud_ge : HasValGe v (u + δ) 0 := CoupledAS.hasValGe_add v hu (hasValGt_imp_hasValGe v hδ)
      apply hasValGt_add v
      · have hm := hasValGt_mul_of_ge_gt v (ns_hasValGe_pow_zero v hud_ge k) hδ
        rwa [zero_add] at hm
      · have hm := hasValGt_mul_of_gt_ge v ih hu
        rwa [add_zero] at hm
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]; unfold Polynomial.sum
  rw [← Finset.sum_sub_distrib]
  apply hasValGt_sum v; intro d _
  rw [← mul_sub]
  have hm := hasValGt_mul_of_ge_gt v (hN d) (hpow_diff d)
  rwa [zero_add] at hm

private lemma ns_exists_finite_bad_balls_of_gauss_unit
    (N : Polynomial L) (hN_int : ∀ d, HasValGe v (N.coeff d) 0)
    (hN_unit : ∃ d, N.coeff d ≠ 0 ∧ addVal v (N.coeff d) = 0) :
    ∃ Bad : Finset L, ∀ u : L, HasValGe v u 0 → HasValGt v (N.eval u) 0 →
      ∃ b ∈ Bad, HasValGt v (u - b) 0 := by
  classical
  induction hn : N.natDegree using Nat.strong_induction_on generalizing N with
  | ind deg ih =>
    by_cases hex : ∃ u₀ : L, HasValGe v u₀ 0 ∧ HasValGt v (N.eval u₀) 0
    · obtain ⟨u₀, hu₀_ge, hu₀_gt⟩ := hex
      have hdeg_pos : 1 ≤ N.natDegree := by
        by_contra hlt
        have h0 : N.natDegree = 0 := by omega
        obtain ⟨d, hd_ne, hd_val⟩ := hN_unit
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Polynomial.le_natDegree_of_ne_zero hd_ne)
        subst hd0
        have hN_C : N = Polynomial.C (N.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hev : N.eval u₀ = N.coeff 0 := by conv_lhs => rw [hN_C]; simp
        rw [hev] at hu₀_gt
        have hgt := hu₀_gt.resolve_left hd_ne; linarith
      set Q : Polynomial L := N /ₘ (Polynomial.X - Polynomial.C u₀)
      have hN_div : N = Polynomial.C (N.eval u₀) + (Polynomial.X - Polynomial.C u₀) * Q := by
        have h1 := Polynomial.modByMonic_add_div N (Polynomial.X - Polynomial.C u₀)
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1; exact h1.symm
      have hcoeff_succ : ∀ d : ℕ, N.coeff (d + 1) = Q.coeff d - u₀ * Q.coeff (d + 1) := fun d => by
        conv_lhs => rw [hN_div]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hQ_deg_lt : Q.natDegree < deg := by
        subst hn
        have hmon : (Polynomial.X - Polynomial.C u₀).Monic := Polynomial.monic_X_sub_C u₀
        have hQ_ne : Q ≠ 0 := by
          intro hQ0; rw [hQ0, mul_zero, add_zero] at hN_div
          have h0 : N.natDegree = 0 := by rw [hN_div]; exact Polynomial.natDegree_C _
          omega
        have hdeg_mul : ((Polynomial.X - Polynomial.C u₀) * Q).natDegree = Q.natDegree + 1 := by
          rw [Polynomial.natDegree_mul hmon.ne_zero hQ_ne, Polynomial.natDegree_X_sub_C]; ring
        have hdeg_C_lt : (Polynomial.C (N.eval u₀)).natDegree < ((Polynomial.X - Polynomial.C u₀) * Q).natDegree := by
          rw [Polynomial.natDegree_C, hdeg_mul]; omega
        have hN_deg : N.natDegree = Q.natDegree + 1 := by
          conv_lhs => rw [hN_div]
          rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_C_lt, hdeg_mul]
        omega
      have hQ_int : ∀ d : ℕ, HasValGe v (Q.coeff d) 0 := by
        have hdown : ∀ k : ℕ, HasValGe v (Q.coeff (Q.natDegree + 1 - k)) 0 := by
          intro k; induction k with
          | zero =>
            rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
            exact hasValGe_zero v 0
          | succ k ihk =>
            by_cases hk : k + 1 ≤ Q.natDegree + 1
            · set d := Q.natDegree + 1 - (k + 1)
              have hd1 : d + 1 = Q.natDegree + 1 - k := by omega
              have hqeq : Q.coeff d = N.coeff (d + 1) + u₀ * Q.coeff (d + 1) :=
                eq_add_of_sub_eq (hcoeff_succ d).symm
              rw [hqeq]; apply CoupledAS.hasValGe_add v (hN_int (d + 1))
              have hm := CoupledAS.hasValGe_mul v hu₀_ge (hd1 ▸ ihk)
              rwa [add_zero] at hm
            · have h0 : Q.natDegree + 1 - (k + 1) = 0 := by omega
              have h1 : Q.natDegree + 1 - k = 0 := by omega
              rw [h0]; rwa [h1] at ihk
        intro d
        by_cases hd : d ≤ Q.natDegree + 1
        · have heq : d = Q.natDegree + 1 - (Q.natDegree + 1 - d) := by omega
          rw [heq]; exact hdown (Q.natDegree + 1 - d)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact hasValGe_zero v 0
      have hQ_unit : ∃ d : ℕ, Q.coeff d ≠ 0 ∧ addVal v (Q.coeff d) = 0 := by
        by_contra hno; push Not at hno
        have hQ_gt : ∀ d : ℕ, HasValGt v (Q.coeff d) 0 := fun d => by
          by_cases h0 : Q.coeff d = 0
          · exact Or.inl h0
          · exact Or.inr (lt_of_le_of_ne ((hQ_int d).resolve_left h0) (Ne.symm (hno d h0)))
        obtain ⟨d, hd_ne, hd_val⟩ := hN_unit
        have hNd_gt : HasValGt v (N.coeff d) 0 := by
          cases d with
          | zero =>
            have h0 : N.coeff 0 = N.eval u₀ - u₀ * Q.coeff 0 := by
              conv_lhs => rw [hN_div]
              rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, sub_mul, Polynomial.coeff_sub,
                Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_sub, sub_eq_add_neg]
            rw [h0]; apply hasValGt_sub v hu₀_gt
            have hm := hasValGt_mul_of_ge_gt v hu₀_ge (hQ_gt 0); rwa [zero_add] at hm
          | succ d =>
            rw [hcoeff_succ d]; apply hasValGt_sub v (hQ_gt d)
            have hm := hasValGt_mul_of_ge_gt v hu₀_ge (hQ_gt (d + 1)); rwa [zero_add] at hm
        have hgt := hNd_gt.resolve_left hd_ne; linarith
      obtain ⟨Bad_Q, hBad_Q⟩ := ih Q.natDegree hQ_deg_lt Q hQ_int hQ_unit rfl
      refine ⟨insert u₀ Bad_Q, fun u hu_ge hu_gt => ?_⟩
      by_cases h1 : HasValGt v (u - u₀) 0
      · exact ⟨u₀, Finset.mem_insert_self u₀ Bad_Q, h1⟩
      · have hne : u - u₀ ≠ 0 := fun h0 => h1 (Or.inl h0)
        have hval0 : addVal v (u - u₀) = 0 := le_antisymm
          (not_lt.mp fun hgt => h1 (Or.inr hgt)) ((CoupledAS.hasValGe_sub v hu_ge hu₀_ge).resolve_left hne)
        have hprod_gt : HasValGt v ((u - u₀) * Q.eval u) 0 := by
          have hev : N.eval u = N.eval u₀ + (u - u₀) * Q.eval u := by
            conv_lhs => rw [hN_div]; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub]
          rw [eq_sub_of_add_eq' hev.symm]; exact hasValGt_sub v hu_gt hu₀_gt
        have hQu_gt : HasValGt v (Q.eval u) 0 := by
          by_cases hQ0 : Q.eval u = 0
          · exact Or.inl hQ0
          · have hgt := hprod_gt.resolve_left (mul_ne_zero hne hQ0)
            rw [addVal_mul v hne hQ0, hval0, zero_add] at hgt; exact Or.inr hgt
        obtain ⟨b, hb_mem, hb_gt⟩ := hBad_Q u hu_ge hQu_gt
        exact ⟨b, Finset.mem_insert_of_mem hb_mem, hb_gt⟩
    · push Not at hex
      exact ⟨∅, fun u hu_ge hu_gt => (hex u hu_ge hu_gt).elim⟩

private lemma ns_mvLaurent_asReduce_of_prim_support (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (F : MvLaurent 1 L) (hsupp : ∀ d ∈ F.coeff.support, d 0 ≠ 0 ∧ ¬ ((p : ℤ) ∣ d 0)) :
    F.coeff 0 = 0 ∧ mvLaurentAsReduce p F = F := by
  constructor
  · by_contra hne; exact (hsupp 0 (Finsupp.mem_support_iff.mpr hne)).1 rfl
  · unfold mvLaurentAsReduce
    have hsum : (F.coeff.sum fun q a => AddMonoidAlgebra.single (mvIntSplitP p q).2 (frobInv p (mvIntSplitP p q).1 a)) =
        F.coeff.sum fun q a => AddMonoidAlgebra.single q a := by
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun q hq => ?_
      have hsp : mvIntSplitP p q = (0, q) := mvIntSplitP_of_prim p ⟨0, (hsupp q hq).2⟩
      dsimp only; rw [hsp]; simp [frobInv_zero]
    rw [hsum]; exact AddMonoidAlgebra.sum_coeff_single F

end NSBaseHelpers

section NSFrobPullbackASW

variable {L : Type*} [Field L]
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

private def ns_polyFrobSub (M : ℕ) : Polynomial L →+* Polynomial L :=
  (Polynomial.aeval (Polynomial.X ^ (p ^ M) : Polynomial L)).toRingHom

private lemma ns_polyFrobSub_eq_map_pow (M : ℕ) (f : Polynomial L) :
    ns_polyFrobSub p M f = (f.map (frobInv p M).toRingHom) ^ (p ^ M) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, Polynomial.map_add, add_pow_char_pow, h₁, h₂]
  | monomial n a =>
    dsimp only [ns_polyFrobSub]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Polynomial.algebraMap_eq, Polynomial.map_monomial, Polynomial.monomial_pow,
      RingEquiv.toRingHom_eq_coe, frobInv_pow_p_iter, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [mul_comm]

omit [Fact (Nat.Prime p)] [CharP L p] [PerfectRing L p] in
private lemma ns_eval_polyFrobSub (M : ℕ) (f : Polynomial L) (u : L) :
    (ns_polyFrobSub p M f).eval u = f.eval (u ^ (p ^ M)) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, Polynomial.eval_add, h₁, h₂]
  | monomial n a =>
    dsimp only [ns_polyFrobSub]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Polynomial.algebraMap_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_monomial, ← pow_mul]

private lemma ns_eval_map_frobInv_pow (M : ℕ) (f : Polynomial L) (u : L) :
    ((f.map (frobInv p M).toRingHom).eval u) ^ (p ^ M) = f.eval (u ^ (p ^ M)) := by
  rw [← Polynomial.eval_pow, ← ns_polyFrobSub_eq_map_pow p M f, ns_eval_polyFrobSub]

private def ns_locFrobPull (M : ℕ) (G_U : Polynomial L) :
    Localization.Away G_U →+* Localization.Away (G_U.map (frobInv p M).toRingHom) :=
  IsLocalization.Away.lift G_U
    (g := (algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom))).comp
      (ns_polyFrobSub p M))
    (by
      change IsUnit (algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom))
        (ns_polyFrobSub p M G_U))
      rw [ns_polyFrobSub_eq_map_pow p M G_U, map_pow]
      exact (IsLocalization.map_units _
        (⟨G_U.map (frobInv p M).toRingHom, 1, pow_one _⟩ :
          Submonoid.powers (G_U.map (frobInv p M).toRingHom))).pow (p ^ M))

private def ns_frobInvLoc (M : ℕ) (G_U : Polynomial L) :
    Localization.Away G_U →+* Localization.Away (G_U.map (frobInv p M).toRingHom) :=
  IsLocalization.Away.lift G_U
    (g := (algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom))).comp
      (Polynomial.mapRingHom (frobInv p M).toRingHom))
    (by
      change IsUnit (algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom))
        (G_U.map (frobInv p M).toRingHom))
      exact IsLocalization.map_units _
        (⟨G_U.map (frobInv p M).toRingHom, 1, pow_one _⟩ :
          Submonoid.powers (G_U.map (frobInv p M).toRingHom)))

omit [Fact (Nat.Prime p)] [PerfectRing L p] in
private lemma ns_charP_locAway {G : Polynomial L} (hG : G ≠ 0) : CharP (Localization.Away G) p := by
  have hinj : Function.Injective (algebraMap (Polynomial L) (Localization.Away G)) :=
    IsLocalization.injective (M := Submonoid.powers G) (Localization.Away G) fun x hx => by
      rcases hx with ⟨k, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hG)
  exact charP_of_injective_ringHom hinj p

private def ns_locAwayCast {G₁ G₂ : Polynomial L} (h : G₁ = G₂) :
    Localization.Away G₁ ≃+* Localization.Away G₂ := h ▸ RingEquiv.refl _

private lemma ns_locAwayCast_alg {G₁ G₂ : Polynomial L} (h : G₁ = G₂) (f : Polynomial L) :
    ns_locAwayCast h (algebraMap (Polynomial L) (Localization.Away G₁) f) =
      algebraMap (Polynomial L) (Localization.Away G₂) f := by subst h; rfl

private lemma ns_coeff_finset_sum {R M ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private def ns_laurentConstHom (R : Type*) [CommRing R] : R →+* AddMonoidAlgebra R (Fin 1 → ℤ) where
  toFun a := AddMonoidAlgebra.single 0 a
  map_one' := rfl
  map_mul' a b := by rw [AddMonoidAlgebra.single_mul_single, add_zero]
  map_zero' := AddMonoidAlgebra.single_zero 0
  map_add' a b := AddMonoidAlgebra.single_add 0 a b

private lemma ns_laurentConstHom_apply {R : Type*} [CommRing R] (a : R) :
    ns_laurentConstHom R a = AddMonoidAlgebra.single 0 a := rfl

private local instance ns_instCharPAddMonoidAlgebra {R : Type*} [CommRing R] [CharP R p] :
    CharP (AddMonoidAlgebra R (Fin 1 → ℤ)) p := by
  have hinj : Function.Injective (ns_laurentConstHom R) := by
    intro a b h
    have := congrArg (fun F : AddMonoidAlgebra R (Fin 1 → ℤ) => F.coeff 0) h
    simpa [ns_laurentConstHom_apply] using this
  exact charP_of_injective_ringHom hinj p

private lemma ns_map_frobInv_ne_zero (M : ℕ) {G : Polynomial L} (hG : G ≠ 0) :
    G.map (frobInv p M).toRingHom ≠ 0 := fun h0 =>
  hG ((Polynomial.map_injective (frobInv p M).toRingHom (frobInv p M).injective)
    (by rw [h0, Polynomial.map_zero]))

private lemma ns_frobInvLoc_pow_eq_locFrobPull (M : ℕ) {G_U : Polynomial L} (hG : G_U ≠ 0)
    (a : Localization.Away G_U) :
    (ns_frobInvLoc p M G_U a) ^ (p ^ M) = ns_locFrobPull p M G_U a := by
  have : CharP (Localization.Away (G_U.map (frobInv p M).toRingHom)) p :=
    ns_charP_locAway p (ns_map_frobInv_ne_zero p M hG)
  let φ : Localization.Away G_U →+* Localization.Away (G_U.map (frobInv p M).toRingHom) :=
    (iterateFrobenius (Localization.Away (G_U.map (frobInv p M).toRingHom)) p M).comp (ns_frobInvLoc p M G_U)
  have hEq : φ = ns_locFrobPull p M G_U := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G_U)
    apply RingHom.ext; intro f
    simp only [φ, RingHom.comp_apply, iterateFrobenius_def, ns_frobInvLoc, ns_locFrobPull,
      IsLocalization.Away.lift_eq, Polynomial.coe_mapRingHom, ← map_pow, ← ns_polyFrobSub_eq_map_pow]
  exact congrArg (fun f => f a) hEq

private lemma ns_locEvalHom_comp_locFrobPull (M : ℕ) (G_U : Polynomial L)
    (u : L) (hu' : (G_U.map (frobInv p M).toRingHom).eval u ≠ 0)
    (hu : G_U.eval (u ^ (p ^ M)) ≠ 0) :
    (locEvalHom u hu').comp (ns_locFrobPull p M G_U) = locEvalHom (u ^ (p ^ M)) hu := by
  apply IsLocalization.ringHom_ext (Submonoid.powers G_U)
  apply RingHom.ext; intro f
  simp only [RingHom.comp_apply, ns_locFrobPull, locEvalHom, IsLocalization.Away.lift_eq,
    Polynomial.coe_evalRingHom]
  exact ns_eval_polyFrobSub p M f u

private lemma ns_map_frobInv_add (M₁ M₂ : ℕ) (G : Polynomial L) :
    (G.map (frobInv p M₁).toRingHom).map (frobInv p M₂).toRingHom =
      G.map (frobInv p (M₁ + M₂)).toRingHom := by
  rw [Polynomial.map_map]; congr 1
  apply RingHom.ext; intro a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, frobInv]
  rw [add_comm M₁ M₂, pow_add]; rfl

private lemma ns_locFrobPull_comp_eq (M₁ M₂ : ℕ) (G : Polynomial L) :
    (IsLocalization.Away.lift (G.map (frobInv p M₁).toRingHom)
      (g := (algebraMap (Polynomial L) (Localization.Away (G.map (frobInv p (M₁ + M₂)).toRingHom))).comp
        (ns_polyFrobSub p M₂))
      (by
        change IsUnit (algebraMap _ _ (ns_polyFrobSub p M₂ (G.map (frobInv p M₁).toRingHom)))
        rw [ns_polyFrobSub_eq_map_pow p M₂, ns_map_frobInv_add p M₁ M₂ G, map_pow]
        exact (IsLocalization.map_units _
          (⟨G.map (frobInv p (M₁ + M₂)).toRingHom, 1, pow_one _⟩ :
            Submonoid.powers (G.map (frobInv p (M₁ + M₂)).toRingHom))).pow (p ^ M₂))).comp
      (ns_locFrobPull p M₁ G) =
    ns_locFrobPull p (M₁ + M₂) G := by
  apply IsLocalization.ringHom_ext (Submonoid.powers G)
  apply RingHom.ext; intro f
  simp only [RingHom.comp_apply, ns_locFrobPull, IsLocalization.Away.lift_eq]
  congr 1
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | monomial n a =>
    dsimp only [ns_polyFrobSub]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Polynomial.algebraMap_eq, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← pow_mul]
    congr 2; rw [pow_add]; ring

omit [CharP L p] [PerfectRing L p] in
private lemma ns_wn_asw_step_combine {R₁ R₂ R₃ A₁ A₂ A₃ : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing A₁] [CommRing A₂] [CommRing A₃]
    [CharP A₁ p] [CharP A₂ p] [CharP A₃ p]
    {n : ℕ}
    (s₁ : R₁ →+* A₁) (s₂ : R₂ →+* A₂) (s₃ : R₃ →+* A₃)
    (eR : R₂ →+* R₃) (pR : R₁ →+* R₃)
    (eA : A₂ →+* A₃) (pA : A₁ →+* A₃) (qA : A₁ →+* A₂)
    (hcomp : pA = eA.comp qA)
    (hcomm1 : pA.comp s₁ = s₃.comp pR)
    (hcomm2 : eA.comp s₂ = s₃.comp eR)
    (X : Wn p (n + 1) A₁)
    (z0 : R₁) (r0 h0 : A₁)
    (Xrem : Wn p (n + 1) A₁)
    (hXrem : Xrem = X - wnMap p (n + 1) s₁ (wnTeich p (n + 1) z0) -
        wnTeich p (n + 1) r0 - wnWp p (n + 1) (wnTeich p (n + 1) h0))
    (hVrem : Xrem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) Xrem))
    (Zt : Wn p n R₂) (Rt Ht : Wn p n A₂)
    (hIH : wnMap p n qA (wnTail p (Nat.succ_pos n) Xrem) =
        wnMap p n s₂ Zt + Rt + wnWp p n Ht) :
    wnMap p (n + 1) pA X =
      wnMap p (n + 1) s₃ (wnTeich p (n + 1) (pR z0) + wnVShift p (Nat.succ_pos n) (wnMap p n eR Zt)) +
      (wnTeich p (n + 1) (pA r0) + wnVShift p (Nat.succ_pos n) (wnMap p n eA Rt)) +
      wnWp p (n + 1) (wnTeich p (n + 1) (pA h0) + wnVShift p (Nat.succ_pos n) (wnMap p n eA Ht)) := by
  have hX : X = wnMap p (n + 1) s₁ (wnTeich p (n + 1) z0) + wnTeich p (n + 1) r0 +
      wnWp p (n + 1) (wnTeich p (n + 1) h0) + wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) Xrem) := by
    rw [← hVrem, hXrem]; abel
  rw [hX, map_add, map_add, map_add, wnMap_VShift, wnMap_wp]
  have hz0 : wnMap p (n + 1) pA (wnMap p (n + 1) s₁ (wnTeich p (n + 1) z0)) =
      wnMap p (n + 1) s₃ (wnTeich p (n + 1) (pR z0)) := by
    rw [← wnMap_comp, hcomm1, wnMap_comp, wnMap_teich]
  have htail : wnMap p n pA (wnTail p (Nat.succ_pos n) Xrem) =
      wnMap p n s₃ (wnMap p n eR Zt) + wnMap p n eA Rt + wnWp p n (wnMap p n eA Ht) := by
    rw [hcomp, wnMap_comp, hIH, map_add, map_add, wnMap_wp, ← wnMap_comp, hcomm2, wnMap_comp]
  have hVtail : wnVShift p (Nat.succ_pos n) (wnMap p (n + 1 - 1) pA (wnTail p (Nat.succ_pos n) Xrem)) =
      wnVShift p (Nat.succ_pos n) (wnMap p n s₃ (wnMap p n eR Zt) + wnMap p n eA Rt + wnWp p n (wnMap p n eA Ht)) :=
    congrArg (wnVShift p (Nat.succ_pos n)) htail
  rw [hz0, wnMap_teich, wnMap_teich, wnMap_teich, hVtail, map_add, map_add,
    map_add, wnMap_teich, wnMap_VShift, map_add, wnVShift_wp]
  have hvs3 : wnVShift p (Nat.succ_pos n) (wnMap p n s₃ (wnMap p n eR Zt)) =
      wnVShift p (Nat.succ_pos n) (wnMap p (n + 1 - 1) s₃ (wnMap p n eR Zt)) := rfl
  rw [hvs3]; abel

private lemma ns_exists_frob_asw_reduce_family {ι : Type*} [Fintype ι] :
    ∀ (n : ℕ) (G_U : Polynomial L) (hG_ne : G_U ≠ 0)
      (A : ι → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))),
      ∃ (M : ℕ),
        let _ : CharP (Localization.Away (G_U.map (frobInv p M).toRingHom)) p :=
          ns_charP_locAway p (ns_map_frobInv_ne_zero p M hG_ne)
        ∃ (Z_const : ι → Wn p n (Localization.Away (G_U.map (frobInv p M).toRingHom)))
          (R H : ι → Wn p n (AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p M).toRingHom)) (Fin 1 → ℤ))),
          (∀ c : ι,
            wnMap p n (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (ns_locFrobPull p M G_U)) (A c) =
              wnMap p n (ns_laurentConstHom _) (Z_const c) + R c + wnWp p n (H c)) ∧
          (∀ (c : ι) (i : Fin n) (d : Fin 1 → ℤ),
            d ∈ ((R c).coeff i).coeff.support → d 0 ≠ 0 ∧ ¬ ((p : ℤ) ∣ d 0)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro G_U hG_ne A
    refine ⟨0, 0, 0, 0, fun c => ?_, fun _ i => i.elim0⟩
    ext i; exact i.elim0
  | succ n ih =>
    intro G_U hG_ne A
    let M₁ : ℕ := (Finset.univ : Finset ι).sup fun c =>
      ((A c).coeff ⟨0, Nat.succ_pos n⟩).coeff.support.sup fun d => (mvIntSplitP p d).1
    let G₁ : Polynomial L := G_U.map (frobInv p M₁).toRingHom
    have hG₁_ne : G₁ ≠ 0 := ns_map_frobInv_ne_zero p M₁ hG_ne
    have : CharP (Localization.Away G₁) p := ns_charP_locAway p hG₁_ne
    let pull₁ : AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) →+*
        AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ) :=
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (ns_locFrobPull p M₁ G_U)
    let A₁ : ι → Wn p (n + 1) (AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)) :=
      fun c => wnMap p (n + 1) pull₁ (A c)
    have hcoord0 : ∀ c : ι,
        ∃ (z0 : Localization.Away G₁) (r0 h0 : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)),
          (A₁ c).coeff ⟨0, Nat.succ_pos n⟩ = AddMonoidAlgebra.single 0 z0 + r0 + wp p h0 ∧
          (∀ d ∈ r0.coeff.support, d 0 ≠ 0 ∧ ¬ ((p : ℤ) ∣ d 0)) := by
      intro c
      let f0 : AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) := (A c).coeff ⟨0, Nat.succ_pos n⟩
      have hA1_0 : (A₁ c).coeff ⟨0, Nat.succ_pos n⟩ = pull₁ f0 := by dsimp only [A₁, f0]; rw [coeff_wnMap]
      let z0 : Localization.Away G₁ := ns_locFrobPull p M₁ G_U (f0.coeff 0)
      let rootOf : (Fin 1 → ℤ) → Localization.Away G₁ := fun d =>
        (ns_frobInvLoc p M₁ G_U (f0.coeff d)) ^ (p ^ (M₁ - (mvIntSplitP p d).1))
      let r0 : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ) :=
        (f0.coeff.support.erase 0).sum fun d => AddMonoidAlgebra.single (mvIntSplitP p d).2 (rootOf d)
      let h0 : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ) :=
        (f0.coeff.support.erase 0).sum fun d =>
          ∑ s ∈ Finset.range (mvIntSplitP p d).1,
            AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p d).2 j) ((rootOf d) ^ (p ^ s))
      have htele : ∀ d ∈ f0.coeff.support,
          wp p (∑ s ∈ Finset.range (mvIntSplitP p d).1,
            (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p d).2 j)
              ((rootOf d) ^ (p ^ s)) : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ))) =
          AddMonoidAlgebra.single d (ns_locFrobPull p M₁ G_U (f0.coeff d)) -
          AddMonoidAlgebra.single (mvIntSplitP p d).2 (rootOf d) := by
        intro d hd
        have he_le : (mvIntSplitP p d).1 ≤ M₁ :=
          le_trans (Finset.le_sup (f := fun d' => (mvIntSplitP p d').1) hd)
            (Finset.le_sup (f := fun c' =>
              ((A c').coeff ⟨0, Nat.succ_pos n⟩).coeff.support.sup fun d' => (mvIntSplitP p d').1) (Finset.mem_univ c))
        set e := (mvIntSplitP p d).1
        set q' := (mvIntSplitP p d).2
        set a := rootOf d
        have hstep : ∀ m : ℕ,
            wp p (∑ s ∈ Finset.range m,
              (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * q' j) (a ^ (p ^ s)) :
                AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ))) =
            AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ m) * q' j) (a ^ (p ^ m)) -
            AddMonoidAlgebra.single q' a := by
          intro m; induction m with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, pow_one, sub_self]
            unfold wp; simp [zero_pow (Fact.out : p.Prime).ne_zero]
          | succ m ihm =>
            rw [Finset.sum_range_succ, wp_add p, ihm]
            have hsingle_wp :
                wp p (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ m) * q' j) (a ^ (p ^ m)) :
                  AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)) =
                AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ (m + 1)) * q' j) (a ^ (p ^ (m + 1))) -
                AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ m) * q' j) (a ^ (p ^ m)) := by
              unfold wp; congr 1
              rw [AddMonoidAlgebra.single_pow, ← pow_mul, ← pow_succ]; congr 1
              ext j; simp only [Pi.smul_apply, nsmul_eq_mul, pow_succ]; ring
            rw [hsingle_wp]; abel
        rw [hstep e]
        have ha_pow : a ^ (p ^ e) = ns_locFrobPull p M₁ G_U (f0.coeff d) := by
          dsimp only [a, rootOf]; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel he_le]
          exact ns_frobInvLoc_pow_eq_locFrobPull p M₁ hG_ne (f0.coeff d)
        have hd_eq : (fun j => ((p : ℤ) ^ e) * q' j) = d := funext fun j => (mvIntSplitP_spec_eq p d j).symm
        rw [ha_pow, hd_eq]
      refine ⟨z0, r0, h0, ?_, ?_⟩
      · rw [hA1_0]
        have hwp_h0 : wp p h0 =
            (f0.coeff.support.erase 0).sum (fun d => AddMonoidAlgebra.single d (ns_locFrobPull p M₁ G_U (f0.coeff d))) - r0 := by
          dsimp only [h0, r0]; rw [wp_sum p, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun d hd => htele d (Finset.mem_of_mem_erase hd)
        rw [hwp_h0]
        have hpull_eq : pull₁ f0 = AddMonoidAlgebra.single 0 z0 +
            (f0.coeff.support.erase 0).sum (fun d => AddMonoidAlgebra.single d (ns_locFrobPull p M₁ G_U (f0.coeff d))) := by
          have hf0_sum : f0 = AddMonoidAlgebra.single 0 (f0.coeff 0) +
              (f0.coeff.support.erase 0).sum (fun d => AddMonoidAlgebra.single d (f0.coeff d)) := by
            ext q
            by_cases hq0 : q = 0
            · subst hq0
              rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_same, ns_coeff_finset_sum]
              have hrest : (f0.coeff.support.erase 0).sum (fun d => (AddMonoidAlgebra.single d (f0.coeff d)).coeff 0) = 0 :=
                Finset.sum_eq_zero fun d hd => by
                  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hd))]
              rw [hrest, add_zero]
            · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_of_ne hq0, zero_add, ns_coeff_finset_sum]
              by_cases hqm : q ∈ f0.coeff.support
              · rw [Finset.sum_eq_single q]
                · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
                · intro d _ hdq; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hdq.symm]
                · intro h; exact (h (Finset.mem_erase.mpr ⟨hq0, hqm⟩)).elim
              · rw [Finsupp.notMem_support_iff.mp hqm]
                exact (Finset.sum_eq_zero fun d hd => by
                  rw [AddMonoidAlgebra.coeff_single,
                    Finsupp.single_eq_of_ne (fun h : q = d => hqm (h ▸ Finset.mem_of_mem_erase hd))]).symm
          conv_lhs => rw [hf0_sum]
          rw [map_add, map_sum]; congr 1
          · dsimp only [pull₁, z0]; rw [AddMonoidAlgebra.mapRingHom_single]
          · exact Finset.sum_congr rfl fun d _ => AddMonoidAlgebra.mapRingHom_single _ _ _
        rw [hpull_eq]; abel
      · intro d hd
        have hd_ne : r0.coeff d ≠ 0 := Finsupp.mem_support_iff.mp hd
        dsimp only [r0] at hd_ne; rw [ns_coeff_finset_sum] at hd_ne
        have hex : ∃ d' ∈ f0.coeff.support.erase 0, (AddMonoidAlgebra.single (mvIntSplitP p d').2 (rootOf d')).coeff d ≠ 0 := by
          by_contra hno; push Not at hno; exact hd_ne (Finset.sum_eq_zero hno)
        obtain ⟨d', hd'_er, hne'⟩ := hex
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne'
        split_ifs at hne' with heq
        · subst heq
          obtain ⟨j, hj⟩ := mvIntSplitP_spec_prim p (Finset.ne_of_mem_erase hd'_er)
          rw [Subsingleton.elim j 0] at hj
          exact ⟨fun h0 => hj (by rw [h0]; exact dvd_zero _), hj⟩
        · exact (hne' rfl).elim
    choose z0 r0 h0 h0_eq hr0_supp using hcoord0
    let A_rem : ι → Wn p (n + 1) (AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)) := fun c =>
      A₁ c - wnMap p (n + 1) (ns_laurentConstHom _) (wnTeich p (n + 1) (z0 c)) -
        wnTeich p (n + 1) (r0 c) - wnWp p (n + 1) (wnTeich p (n + 1) (h0 c))
    have hV_rem : ∀ c : ι, A_rem c = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) (A_rem c)) := fun c => by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n); intro j hj
      have hj0 : j = ⟨0, Nat.succ_pos n⟩ := by ext; change j.1 = 0; omega
      rw [hj0]; dsimp only [A_rem]
      have h1 := Nat.succ_pos n
      rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_wp p h1]
      simp only [coeff_wnMap, coeff_wnTeich, ↓reduceIte]
      change pull₁ ((A c).coeff ⟨0, h1⟩) - AddMonoidAlgebra.single 0 (z0 c) - r0 c - wp p (h0 c) = 0
      have hA1c : pull₁ ((A c).coeff ⟨0, h1⟩) = (A₁ c).coeff ⟨0, h1⟩ := by dsimp only [A₁]; rw [coeff_wnMap]
      rw [hA1c, h0_eq c]; abel
    obtain ⟨M₂, Z_t, R_t, H_t, hIH_eq, hIH_supp⟩ :=
      ih G₁ hG₁_ne (fun c => wnTail p (Nat.succ_pos n) (A_rem c))
    have hG_eq : G₁.map (frobInv p M₂).toRingHom = G_U.map (frobInv p (M₁ + M₂)).toRingHom :=
      ns_map_frobInv_add p M₁ M₂ G_U
    have hG_mid_ne : G₁.map (frobInv p M₂).toRingHom ≠ 0 := ns_map_frobInv_ne_zero p M₂ hG₁_ne
    have hG_fin_ne : G_U.map (frobInv p (M₁ + M₂)).toRingHom ≠ 0 := ns_map_frobInv_ne_zero p (M₁ + M₂) hG_ne
    have : CharP (Localization.Away (G₁.map (frobInv p M₂).toRingHom)) p := ns_charP_locAway p hG_mid_ne
    have : CharP (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) p := ns_charP_locAway p hG_fin_ne
    let eLoc : Localization.Away (G₁.map (frobInv p M₂).toRingHom) ≃+*
        Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom) := ns_locAwayCast hG_eq
    let pull₂ : Localization.Away G₁ →+* Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom) :=
      eLoc.toRingHom.comp (ns_locFrobPull p M₂ G₁)
    have hpull_comp : pull₂.comp (ns_locFrobPull p M₁ G_U) = ns_locFrobPull p (M₁ + M₂) G_U := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G_U)
      apply RingHom.ext; intro f
      change eLoc (ns_locFrobPull p M₂ G₁ (ns_locFrobPull p M₁ G_U (algebraMap (Polynomial L) _ f))) =
        ns_locFrobPull p (M₁ + M₂) G_U (algebraMap (Polynomial L) _ f)
      have hstep1 : ns_locFrobPull p M₁ G_U (algebraMap (Polynomial L) _ f) =
          algebraMap (Polynomial L) (Localization.Away G₁) (ns_polyFrobSub p M₁ f) := IsLocalization.Away.lift_eq _ _ f
      have hstep2 : ns_locFrobPull p M₂ G₁ (algebraMap (Polynomial L) (Localization.Away G₁) (ns_polyFrobSub p M₁ f)) =
          algebraMap (Polynomial L) _ (ns_polyFrobSub p M₂ (ns_polyFrobSub p M₁ f)) := IsLocalization.Away.lift_eq _ _ _
      have hstep3 : ns_locFrobPull p (M₁ + M₂) G_U (algebraMap (Polynomial L) _ f) =
          algebraMap (Polynomial L) _ (ns_polyFrobSub p (M₁ + M₂) f) := IsLocalization.Away.lift_eq _ _ f
      rw [hstep1, hstep2, hstep3]
      change ns_locAwayCast hG_eq (algebraMap (Polynomial L) _ (ns_polyFrobSub p M₂ (ns_polyFrobSub p M₁ f))) = _
      rw [ns_locAwayCast_alg hG_eq]
      have hcomp2 := congrArg (fun φ : Localization.Away G_U →+* _ => φ (algebraMap (Polynomial L) _ f))
        (ns_locFrobPull_comp_eq p M₁ M₂ G_U)
      simpa only [RingHom.comp_apply, ns_locFrobPull, IsLocalization.Away.lift_eq] using hcomp2
    let mapP₂ : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ) →+*
        AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ) :=
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) pull₂
    let mapE : AddMonoidAlgebra (Localization.Away (G₁.map (frobInv p M₂).toRingHom)) (Fin 1 → ℤ) →+*
        AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ) :=
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) eLoc.toRingHom
    let Z_final : ι → Wn p (n + 1) (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) :=
      fun c => wnTeich p (n + 1) (pull₂ (z0 c)) + wnVShift p (Nat.succ_pos n) (wnMap p n eLoc.toRingHom (Z_t c))
    let R_final : ι → Wn p (n + 1) (AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ)) :=
      fun c => wnTeich p (n + 1) (mapP₂ (r0 c)) + wnVShift p (Nat.succ_pos n) (wnMap p n mapE (R_t c))
    let H_final : ι → Wn p (n + 1) (AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ)) :=
      fun c => wnTeich p (n + 1) (mapP₂ (h0 c)) + wnVShift p (Nat.succ_pos n) (wnMap p n mapE (H_t c))
    refine ⟨M₁ + M₂, Z_final, R_final, H_final, ?_, ?_⟩
    · intro c
      have h1 : wnMap p (n + 1) (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (ns_locFrobPull p (M₁ + M₂) G_U)) (A c) =
          wnMap p (n + 1) mapP₂ (A₁ c) := by
        dsimp only [A₁]; rw [← wnMap_comp]
        have hhom : AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (ns_locFrobPull p (M₁ + M₂) G_U) = mapP₂.comp pull₁ := by
          dsimp only [mapP₂, pull₁]; rw [← hpull_comp, AddMonoidAlgebra.mapRingHom_comp]
        rw [hhom]
      rw [h1]
      exact ns_wn_asw_step_combine p
        (ns_laurentConstHom _) (ns_laurentConstHom _) (ns_laurentConstHom _)
        eLoc.toRingHom pull₂ mapE mapP₂ (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (ns_locFrobPull p M₂ G₁))
        (by dsimp only [mapP₂, mapE, pull₂]; rw [AddMonoidAlgebra.mapRingHom_comp])
        (by apply RingHom.ext; intro a; exact AddMonoidAlgebra.mapRingHom_single _ _ _)
        (by apply RingHom.ext; intro a; exact AddMonoidAlgebra.mapRingHom_single _ _ _)
        (A₁ c) (z0 c) (r0 c) (h0 c) (A_rem c) rfl (hV_rem c) (Z_t c) (R_t c) (H_t c) (hIH_eq c)
    · intro c i d hd
      let R' : Wn p (n + 1) (AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ)) :=
        TruncatedWittVector.mk p fun j =>
          if h : j.1 = 0 then mapP₂ (r0 c) else (wnMap p n mapE (R_t c)).coeff ⟨j.1 - 1, by omega⟩
      have hR'_init : wnInit p (Nat.succ_pos n) R' = wnTeich p (n + 1) (mapP₂ (r0 c)) := by
        ext j; rw [coeff_wnInit, coeff_wnTeich]
        split_ifs with h1 h2 h2
        · dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp [show j.1 = 0 by omega]
        · omega
        · omega
        · rfl
      have hR'_tail : wnTail p (Nat.succ_pos n) R' = wnMap p n mapE (R_t c) := by
        ext j; rw [coeff_wnTail]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp
      have hR_eq : R_final c = R' := by
        dsimp only [R_final]; rw [← hR'_init, ← hR'_tail, wn_init_add_VShift]
      rw [hR_eq] at hd; dsimp only [R'] at hd; rw [TruncatedWittVector.coeff_mk] at hd
      split_ifs at hd with hi
      · have hne : pull₂ ((r0 c).coeff d) ≠ 0 := by
          have := Finsupp.mem_support_iff.mp hd; rwa [AddMonoidAlgebra.coeff_mapRingHom] at this
        exact hr0_supp c d (Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero]))
      · rw [coeff_wnMap] at hd
        have hne : eLoc (((R_t c).coeff ⟨i.1 - 1, by omega⟩).coeff d) ≠ 0 := by
          have := Finsupp.mem_support_iff.mp hd; rwa [AddMonoidAlgebra.coeff_mapRingHom] at this
        exact hIH_supp c ⟨i.1 - 1, by omega⟩ d (Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero]))

end NSFrobPullbackASW

section NSNonneg1LocalShell

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

private def ns_mvLaurentNonneg1Subring (L : Type*) [Field L] : Subring (MvLaurent 2 L) where
  carrier := { F : MvLaurent 2 L | ∀ q ∈ F.coeff.support, 0 ≤ q 1 }
  mul_mem' {F G} hF hG q hq := by
    have hne : (F * G).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [AddMonoidAlgebra.coeff_mul] at hne; unfold Finsupp.sum at hne
    have hex : ∃ q₁ ∈ F.coeff.support, ∃ q₂ ∈ G.coeff.support, q₁ + q₂ = q := by
      by_contra hno; push Not at hno; apply hne
      apply Finset.sum_eq_zero; intro q₁ hq₁; apply Finset.sum_eq_zero; intro q₂ hq₂
      dsimp only; split_ifs with heq
      · exact (hno q₁ hq₁ q₂ hq₂ heq).elim
      · rfl
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hex
    exact add_nonneg (hF q₁ hq₁) (hG q₂ hq₂)
  one_mem' q hq := by
    have hne : (1 : MvLaurent 2 L).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    change (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (1 : L)).coeff q ≠ 0 at hne
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with h0
    · subst h0; exact le_rfl
    · exact (hne rfl).elim
  add_mem' {F G} hF hG q hq := by
    have hne : (F + G).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
    by_cases h1 : F.coeff q = 0
    · rw [h1, zero_add] at hne; exact hG q (Finsupp.mem_support_iff.mpr hne)
    · exact hF q (Finsupp.mem_support_iff.mpr h1)
  zero_mem' q hq := by simp at hq
  neg_mem' {F} hF q hq := by
    have hne : (-F).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hne
    exact hF q (Finsupp.mem_support_iff.mpr hne)

private local instance ns_instCharPNonneg1 {K : Type*} [Field K] {q : ℕ} [Fact q.Prime] [CharP K q] :
    CharP (ns_mvLaurentNonneg1Subring K) q := by
  have : CharP (MvLaurent 2 K) q := charP_mvLaurent q 2
  refine ⟨fun n => ?_⟩
  rw [← map_eq_zero_iff (ns_mvLaurentNonneg1Subring K).subtype (ns_mvLaurentNonneg1Subring K).subtype_injective,
    map_natCast]
  exact CharP.cast_eq_zero_iff (MvLaurent 2 K) q n

private def ns_singleNonneg1 {K : Type*} [Field K] (q : Fin 2 → ℤ) (hq : 0 ≤ q 1) (c : K) :
    ns_mvLaurentNonneg1Subring K :=
  ⟨AddMonoidAlgebra.single q c, fun r hr => by
    have hne := Finsupp.mem_support_iff.mp hr
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with h0
    · rw [← h0]; exact hq
    · exact (hne rfl).elim⟩

private def ns_constToNonneg1 (L : Type*) [Field L] : L →+* ns_mvLaurentNonneg1Subring L where
  toFun c := ⟨AddMonoidAlgebra.single 0 c, fun q hq => by
    have hne := Finsupp.mem_support_iff.mp hq
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with h0
    · subst h0; exact le_rfl
    · exact (hne rfl).elim⟩
  map_one' := Subtype.ext rfl
  map_mul' a b := Subtype.ext (by
    change AddMonoidAlgebra.single 0 (a * b) = AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single 0 b
    rw [AddMonoidAlgebra.single_mul_single, add_zero])
  map_zero' := Subtype.ext (AddMonoidAlgebra.single_zero 0)
  map_add' a b := Subtype.ext (AddMonoidAlgebra.single_add 0 a b)

private def ns_evalPolyW (s : L) (hs : s ≠ 0) (w : L) : ns_mvLaurentNonneg1Subring L →+* L where
  toFun F := F.1.coeff.sum fun q c => c * s ^ (q 0) * w ^ (q 1).toNat
  map_one' := by
    change (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (1 : L)).coeff.sum _ = 1
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; simp
  map_zero' := by simp
  map_add' F G := by
    change (F.1.coeff + G.1.coeff).sum _ = _
    rw [Finsupp.sum_add_index'] <;> intros <;> ring
  map_mul' F G := by
    change (F.1 * G.1).coeff.sum (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) =
      (F.1.coeff.sum fun q₁ c₁ => c₁ * s ^ (q₁ 0) * w ^ (q₁ 1).toNat) *
      (G.1.coeff.sum fun q₂ c₂ => c₂ * s ^ (q₂ 0) * w ^ (q₂ 1).toNat)
    rw [AddMonoidAlgebra.mul_def]
    have hsum_coeff : ∀ (S : Finset (Fin 2 → ℤ)) (f : (Fin 2 → ℤ) → MvLaurent 2 L),
        (∑ i ∈ S, f i).coeff.sum (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) =
        ∑ i ∈ S, (f i).coeff.sum (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (by intros; ring) (by intros; ring), ih]
    change (∑ q₁ ∈ F.1.coeff.support, ∑ q₂ ∈ G.1.coeff.support,
        (AddMonoidAlgebra.single (q₁ + q₂) (F.1.coeff q₁ * G.1.coeff q₂) : MvLaurent 2 L)).coeff.sum
          (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) =
      (∑ q₁ ∈ F.1.coeff.support, F.1.coeff q₁ * s ^ (q₁ 0) * w ^ (q₁ 1).toNat) *
      (∑ q₂ ∈ G.1.coeff.support, G.1.coeff q₂ * s ^ (q₂ 0) * w ^ (q₂ 1).toNat)
    rw [hsum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [hsum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    change (F.1.coeff q₁ * G.1.coeff q₂) * s ^ (q₁ 0 + q₂ 0) * w ^ (q₁ 1 + q₂ 1).toNat = _
    rw [zpow_add₀ hs, Int.toNat_add (F.2 q₁ hq₁) (G.2 q₂ hq₂), pow_add]; ring

private lemma ns_evalPolyW_single (s : L) (hs : s ≠ 0) (w : L)
    (q : Fin 2 → ℤ) (hq : 0 ≤ q 1) (c : L) :
    ns_evalPolyW s hs w (ns_singleNonneg1 q hq c) = c * s ^ (q 0) * w ^ (q 1).toNat := by
  change (AddMonoidAlgebra.single q c : MvLaurent 2 L).coeff.sum
    (fun r a => a * s ^ (r 0) * w ^ (r 1).toNat) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

private lemma ns_evalPolyW_const (s : L) (hs : s ≠ 0) (w : L) (c : L) :
    ns_evalPolyW s hs w (ns_constToNonneg1 L c) = c := by
  change (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) c : MvLaurent 2 L).coeff.sum
    (fun r a => a * s ^ (r 0) * w ^ (r 1).toNat) = c
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; simp

private lemma ns_evalPolyW_eq_mvLaurentEval {s w : L} (hs : s ≠ 0)
    (F : ns_mvLaurentNonneg1Subring L) :
    ns_evalPolyW s hs w F = mvLaurentEval ![s, w] F.1 := by
  change F.1.coeff.sum (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) =
    F.1.coeff.sum (fun q c => c * ∏ j : Fin 2, ![s, w] j ^ q j)
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun q hq => ?_
  dsimp only; rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show w ^ (q 1).toNat = w ^ (q 1) by rw [← zpow_natCast, Int.toNat_of_nonneg (F.2 q hq)], mul_assoc]

private lemma ns_mvLaurentAsReduce_mem_nonneg1 [PerfectRing L p] (F : ns_mvLaurentNonneg1Subring L) :
    mvLaurentAsReduce p F.1 ∈ ns_mvLaurentNonneg1Subring L := by
  intro q hq
  have hne : (mvLaurentAsReduce p F.1).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
  unfold mvLaurentAsReduce Finsupp.sum at hne; rw [ns_coeff_finset_sum] at hne
  have hex : ∃ d ∈ F.1.coeff.support,
      (AddMonoidAlgebra.single (mvIntSplitP p d).2 (frobInv p (mvIntSplitP p d).1 (F.1.coeff d))).coeff q ≠ 0 := by
    by_contra hno; push Not at hno; exact hne (Finset.sum_eq_zero hno)
  obtain ⟨d, hd, hne'⟩ := hex
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne'
  split_ifs at hne' with heq
  · subst heq
    have hsp := mvIntSplitP_spec_eq p d 1
    have hd1 : 0 ≤ d 1 := F.2 d hd
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ (mvIntSplitP p d).1 :=
      pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    nlinarith
  · exact (hne' rfl).elim

private lemma ns_mvLaurentAsReduceU_mem_nonneg1 [PerfectRing L p] (F : ns_mvLaurentNonneg1Subring L) :
    mvLaurentAsReduceU p F.1 ∈ ns_mvLaurentNonneg1Subring L := by
  intro q hq
  have hne : (mvLaurentAsReduceU p F.1).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
  unfold mvLaurentAsReduceU Finsupp.sum at hne; rw [ns_coeff_finset_sum] at hne
  have hex : ∃ d ∈ F.1.coeff.support,
      (∑ s ∈ Finset.range (mvIntSplitP p d).1,
        (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p d).2 j)
          (frobInv p ((mvIntSplitP p d).1 - s) (F.1.coeff d)) : MvLaurent 2 L)).coeff q ≠ 0 := by
    by_contra hno; push Not at hno; exact hne (Finset.sum_eq_zero hno)
  obtain ⟨d, hd, hne'⟩ := hex; rw [ns_coeff_finset_sum] at hne'
  have hex2 : ∃ s ∈ Finset.range (mvIntSplitP p d).1,
      (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p d).2 j)
        (frobInv p ((mvIntSplitP p d).1 - s) (F.1.coeff d)) : MvLaurent 2 L).coeff q ≠ 0 := by
    by_contra hno; push Not at hno; exact hne' (Finset.sum_eq_zero hno)
  obtain ⟨s, _, hne''⟩ := hex2
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne''
  split_ifs at hne'' with heq
  · subst heq
    have hsp := mvIntSplitP_spec_eq p d 1
    have hd1 : 0 ≤ d 1 := F.2 d hd
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ (mvIntSplitP p d).1 :=
      pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    have hq'1 : 0 ≤ (mvIntSplitP p d).2 1 := by nlinarith
    exact mul_nonneg (pow_nonneg (by exact_mod_cast (Fact.out : p.Prime).pos.le) _) hq'1
  · exact (hne'' rfl).elim

private lemma ns_exists_nonneg1_wnReduce [PerfectRing L p] :
    ∀ (n : ℕ) (W : Wn p n (ns_mvLaurentNonneg1Subring L)),
      ∃ (C : Wn p n L) (R U : Wn p n (ns_mvLaurentNonneg1Subring L)),
        (∀ i : Fin n, mvLaurentAsReduce p (R.coeff i).1 = (R.coeff i).1) ∧
        (∀ i : Fin n, (R.coeff i).1.coeff 0 = 0) ∧
        W - wnMap p n (ns_constToNonneg1 L) C - R = wnWp p n U := by
  intro n
  have : CharP (MvLaurent 2 L) p := charP_mvLaurent p 2
  induction n with
  | zero =>
    intro W; refine ⟨0, 0, 0, fun i => i.elim0, fun i => i.elim0, ?_⟩; ext i; exact i.elim0
  | succ n ih =>
    intro W
    let f0 : ns_mvLaurentNonneg1Subring L := W.coeff 0
    let c0 : L := (mvLaurentAsReduce p f0.1).coeff 0
    let u0 : ns_mvLaurentNonneg1Subring L := ⟨mvLaurentAsReduceU p f0.1, ns_mvLaurentAsReduceU_mem_nonneg1 p f0⟩
    let r0 : ns_mvLaurentNonneg1Subring L :=
      ⟨mvLaurentAsReduce p f0.1, ns_mvLaurentAsReduce_mem_nonneg1 p f0⟩ - ns_constToNonneg1 L c0
    have hr0_red : mvLaurentAsReduce p r0.1 = r0.1 := by
      change mvLaurentAsReduce p (mvLaurentAsReduce p f0.1 - AddMonoidAlgebra.single 0 c0) = _
      have hsub : mvLaurentAsReduce p f0.1 - AddMonoidAlgebra.single (0 : Fin 2 → ℤ) c0 =
          mvLaurentAsReduce p f0.1 + AddMonoidAlgebra.single 0 (-c0) := by rw [AddMonoidAlgebra.single_neg]; abel
      rw [hsub, mvLaurentAsReduce_add, mvLaurentAsReduce_idempotent]
      have h1 : mvLaurentAsReduce p (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (-c0)) =
          AddMonoidAlgebra.single 0 (-c0) := by
        unfold mvLaurentAsReduce
        rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), mvIntSplitP_zero, frobInv_zero]
      rw [h1, ← hsub]; rfl
    have hr0_c0 : r0.1.coeff 0 = 0 := by
      change (mvLaurentAsReduce p f0.1 - AddMonoidAlgebra.single 0 c0).coeff 0 = 0
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, sub_self]
    have hf0_eq : f0 - ns_constToNonneg1 L c0 - r0 = wp p u0 := by
      apply Subtype.ext
      change f0.1 - AddMonoidAlgebra.single 0 c0 - (mvLaurentAsReduce p f0.1 - AddMonoidAlgebra.single 0 c0) =
        wp p (mvLaurentAsReduceU p f0.1)
      rw [wp_mvLaurentAsReduceU p f0.1]; abel
    let W_rem : Wn p (n + 1) (ns_mvLaurentNonneg1Subring L) :=
      W - wnMap p (n + 1) (ns_constToNonneg1 L) (wnTeich p (n + 1) c0) -
        wnTeich p (n + 1) r0 - wnWp p (n + 1) (wnTeich p (n + 1) u0)
    have hW_rem0 : W_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      have h1 := Nat.succ_pos n
      dsimp only [W_rem]
      rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_sub p h1,
        coeff_zero_wp p h1, coeff_wnMap, coeff_wnTeich, coeff_wnTeich, coeff_wnTeich]
      simp only [↓reduceIte]
      change f0 - ns_constToNonneg1 L c0 - r0 - wp p u0 = 0
      rw [hf0_eq, sub_self]
    have hV_rem : W_rem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) W_rem) := by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n)
      intro i hi; have hi0 : i = ⟨0, Nat.succ_pos n⟩ := by ext; change i.1 = 0; omega
      rw [hi0]; exact hW_rem0
    obtain ⟨C_t, R_t, U_t, hRt_red, hRt_c0, hRt_eq⟩ := ih (wnTail p (Nat.succ_pos n) W_rem)
    let C : Wn p (n + 1) L := wnTeich p (n + 1) c0 + wnVShift p (Nat.succ_pos n) C_t
    let R : Wn p (n + 1) (ns_mvLaurentNonneg1Subring L) := wnTeich p (n + 1) r0 + wnVShift p (Nat.succ_pos n) R_t
    let U : Wn p (n + 1) (ns_mvLaurentNonneg1Subring L) := wnTeich p (n + 1) u0 + wnVShift p (Nat.succ_pos n) U_t
    have hR_coeff : ∀ i : Fin (n + 1),
        R.coeff i = if h : i.1 = 0 then r0 else R_t.coeff ⟨i.1 - 1, by omega⟩ := fun i => by
      let R' : Wn p (n + 1) (ns_mvLaurentNonneg1Subring L) :=
        TruncatedWittVector.mk p fun j => if h : j.1 = 0 then r0 else R_t.coeff ⟨j.1 - 1, by omega⟩
      have hR'_init : wnInit p (Nat.succ_pos n) R' = wnTeich p (n + 1) r0 := by
        ext j; rw [coeff_wnInit, coeff_wnTeich]
        split_ifs with h1 h2 h2
        · dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp [show j.1 = 0 by omega]
        · omega
        · omega
        · rfl
      have hR'_tail : wnTail p (Nat.succ_pos n) R' = R_t := by
        ext j; rw [coeff_wnTail]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp
      have hR_eq : R = R' := by dsimp only [R]; rw [← hR'_init, ← hR'_tail, wn_init_add_VShift]
      rw [hR_eq]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]
    refine ⟨C, R, U, ?_, ?_, ?_⟩
    · intro i; rw [hR_coeff i]; split_ifs with hi; exacts [hr0_red, hRt_red ⟨i.1 - 1, by omega⟩]
    · intro i; rw [hR_coeff i]; split_ifs with hi; exacts [hr0_c0, hRt_c0 ⟨i.1 - 1, by omega⟩]
    · have hV_eq := congrArg (wnVShift p (Nat.succ_pos n)) hRt_eq
      rw [map_sub, map_sub] at hV_eq
      have hC_map : wnMap p (n + 1) (ns_constToNonneg1 L) C =
          wnMap p (n + 1) (ns_constToNonneg1 L) (wnTeich p (n + 1) c0) +
            wnVShift p (Nat.succ_pos n) (wnMap p n (ns_constToNonneg1 L) C_t) := by
        dsimp only [C]; rw [map_add, wnMap_VShift]; rfl
      have hU_wp : wnWp p (n + 1) U =
          wnWp p (n + 1) (wnTeich p (n + 1) u0) + wnVShift p (Nat.succ_pos n) (wnWp p n U_t) := by
        dsimp only [U]; rw [map_add, wnVShift_wp]; rfl
      rw [hC_map, hU_wp]; dsimp only [R]; rw [← hV_eq, ← hV_rem]; dsimp only [W_rem]; abel

private lemma ns_evalPolyW_ball_diff
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {n : ℕ} {s₀ δ s_c w_c : L} (hs₀ : s₀ ≠ 0) (hs_c : s_c ≠ 0)
    (hs_ball : HasValGt v (s_c - s₀) (addVal v s₀))
    (hw_small : w_c = 0 ∨ addVal v δ < addVal v w_c)
    (R : Wn p n (ns_mvLaurentNonneg1Subring L))
    (hR_ball : ∀ i : Fin n, (R.coeff i).1 ∈ mvLaurentBallSubring v ![addVal v s₀, addVal v δ]) :
    WnEq p n (wnMap p n (ns_evalPolyW s_c hs_c w_c) R) (wnMap p n (ns_evalPolyW s₀ hs₀ 0) R) := by
  have hs_eq : addVal v s_c = addVal v s₀ := by
    have hrew : s_c = s₀ + (s_c - s₀) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v hs₀ hs_ball).2
  have hz_gt : HasValGt v (s_c / s₀ - 1) 0 := by
    have hrew : s_c / s₀ - 1 = s₀⁻¹ * (s_c - s₀) := by field_simp [hs₀]
    rw [hrew]
    have hm := hasValGt_mul_of_ge_gt v (Or.inr le_rfl : HasValGe v s₀⁻¹ (addVal v s₀⁻¹)) hs_ball
    rwa [BoundedASOverR1.addVal_inv v hs₀, neg_add_cancel] at hm
  have hcoord : ∀ i : Fin n,
      HasValGe v ((wnMap p n (ns_evalPolyW s₀ hs₀ 0) R).coeff i) 0 ∧
      HasValGt v ((wnMap p n (ns_evalPolyW s_c hs_c w_c) R).coeff i -
                  (wnMap p n (ns_evalPolyW s₀ hs₀ 0) R).coeff i) 0 := fun i => by
    rw [coeff_wnMap, coeff_wnMap]
    change HasValGe v ((R.coeff i).1.coeff.sum fun q c => c * s₀ ^ (q 0) * (0 : L) ^ (q 1).toNat) 0 ∧
      HasValGt v (((R.coeff i).1.coeff.sum fun q c => c * s_c ^ (q 0) * w_c ^ (q 1).toNat) -
                  ((R.coeff i).1.coeff.sum fun q c => c * s₀ ^ (q 0) * (0 : L) ^ (q 1).toNat)) 0
    unfold Finsupp.sum; rw [← Finset.sum_sub_distrib]
    constructor
    · apply hasValGe_sum v; intro q hq; dsimp only
      have hq1_nn : 0 ≤ q 1 := (R.coeff i).2 q hq
      have hdot : mvLaurentDotR q ![addVal v s₀, addVal v δ] =
          (q 0 : ℝ) * addVal v s₀ + (q 1 : ℝ) * addVal v δ := by
        unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
      by_cases hq1_0 : q 1 = 0
      · rw [hq1_0]; simp only [Int.toNat_zero, pow_zero, mul_one]
        have hball_q := hR_ball i q; rw [hdot, hq1_0] at hball_q
        simp only [Int.cast_zero, zero_mul, add_zero] at hball_q
        have hm := CoupledAS.hasValGe_mul v hball_q
          (Or.inr (le_of_eq (addVal_zpow v hs₀ (q 0)).symm) : HasValGe v (s₀ ^ (q 0)) ((q 0 : ℝ) * addVal v s₀))
        rwa [neg_add_cancel] at hm
      · rw [zero_pow (show (q 1).toNat ≠ 0 by omega), mul_zero]; exact hasValGe_zero v 0
    · apply hasValGt_sum v; intro q hq; dsimp only
      have hq1_nn : 0 ≤ q 1 := (R.coeff i).2 q hq
      have hdot : mvLaurentDotR q ![addVal v s₀, addVal v δ] =
          (q 0 : ℝ) * addVal v s₀ + (q 1 : ℝ) * addVal v δ := by
        unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
      have hball_q := hR_ball i q; rw [hdot] at hball_q
      by_cases hq1_0 : q 1 = 0
      · rw [hq1_0] at hball_q ⊢
        simp only [Int.toNat_zero, pow_zero, mul_one, Int.cast_zero, zero_mul, add_zero] at hball_q ⊢
        have hrew : (R.coeff i).1.coeff q * s_c ^ (q 0) - (R.coeff i).1.coeff q * s₀ ^ (q 0) =
            ((R.coeff i).1.coeff q * s₀ ^ (q 0)) * ((1 + (s_c / s₀ - 1)) ^ (q 0) - 1) := by
          rw [show 1 + (s_c / s₀ - 1) = s_c / s₀ by ring, div_zpow]
          field_simp [zpow_ne_zero (q 0) hs₀]
        rw [hrew]
        have hcs0_ge : HasValGe v ((R.coeff i).1.coeff q * s₀ ^ (q 0)) 0 := by
          have hm := CoupledAS.hasValGe_mul v hball_q
            (Or.inr (le_of_eq (addVal_zpow v hs₀ (q 0)).symm) : HasValGe v (s₀ ^ (q 0)) ((q 0 : ℝ) * addVal v s₀))
          rwa [neg_add_cancel] at hm
        have hm := hasValGt_mul_of_ge_gt v hcs0_ge (ns_zpow_one_add_sub_one_hasValGt_zero v hz_gt (q 0))
        rwa [zero_add] at hm
      · have hpos : 0 < (q 1).toNat := by omega
        rw [zero_pow hpos.ne', mul_zero, sub_zero]
        rcases hw_small with rfl | hw_gt
        · rw [zero_pow hpos.ne', mul_zero]; exact hasValGt_zero v 0
        · by_cases hwc0 : w_c = 0
          · rw [hwc0, zero_pow hpos.ne', mul_zero]; exact hasValGt_zero v 0
          · have hc_ne : (R.coeff i).1.coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
            have hc_ge := hball_q.resolve_left hc_ne
            right
            rw [addVal_mul v (mul_ne_zero hc_ne (zpow_ne_zero (q 0) hs_c)) (pow_ne_zero _ hwc0),
              addVal_mul v hc_ne (zpow_ne_zero (q 0) hs_c),
              addVal_zpow v hs_c (q 0), hs_eq, addVal_pow v hwc0 (q 1).toNat]
            have hq1_cast : ((q 1).toNat : ℝ) = (q 1 : ℝ) := by
              have : ((q 1).toNat : ℤ) = q 1 := Int.toNat_of_nonneg hq1_nn; exact_mod_cast this
            rw [hq1_cast]
            have hq1_pos : (0 : ℝ) < (q 1 : ℝ) := by
              have hq1_z : (0 : ℤ) < q 1 := by omega
              exact_mod_cast hq1_z
            nlinarith
  have hge_c : ∀ i : Fin n, HasValGe v ((wnMap p n (ns_evalPolyW s_c hs_c w_c) R).coeff i) 0 := fun i => by
    have hrew : (wnMap p n (ns_evalPolyW s_c hs_c w_c) R).coeff i =
        (wnMap p n (ns_evalPolyW s₀ hs₀ 0) R).coeff i +
        ((wnMap p n (ns_evalPolyW s_c hs_c w_c) R).coeff i - (wnMap p n (ns_evalPolyW s₀ hs₀ 0) R).coeff i) := by ring
    rw [hrew]; exact CoupledAS.hasValGe_add v (hcoord i).1 (hasValGt_imp_hasValGe v (hcoord i).2)
  exact inWnWP_of_val_lt_one p v hHensel n _
    (wn_sub_val_lt_one_of_O_L_diff_mL v p hge_c (fun i => (hcoord i).1) (fun i => (hcoord i).2))

/-- Local collapsed submodule of `W` on the open polydisk `B°_L(s₀, v(s₀)) × B°_L(u₀, poleRadius_E(u₀))`. -/
private def ns_localCollapsedSubmodule {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    {r n mw : ℕ} (hr : 1 ≤ r)
    {G_U : Polynomial L} (α : Fin r → E)
    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)))
    {s₀ u₀ : L} (hs₀ : s₀ ≠ 0) (hu₀ : G_U.eval u₀ ≠ 0) :
    Submodule (ZMod (p ^ n)) (Fin mw → ZMod (p ^ n)) where
  carrier := { c | ∀ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
    HasValGt v (s - s₀) (addVal v s₀) →
    HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
    WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs hu) c)
             (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c) }
  zero_mem' s u hs hu _ _ := by rw [wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0
  add_mem' {c₁ c₂} h₁ h₂ s u hs hu hsb hub := by
    rw [wnLinComb_add, wnLinComb_add]
    exact wnEq_add p (h₁ s u hs hu hsb hub) (h₂ s u hs hu hsb hub)
  smul_mem' r₀ {c} hc s u hs hu hsb hub := by
    rw [wnLinComb_smul, wnLinComb_smul]
    exact wnEq_zsmul p r₀ (hc s u hs hu hsb hub)

/-- **Non-Split Exact Local Open-Ball Shell Theorem:**
For ANY non-split `G_U ∈ L[U]` splitting over `(E, vE)` (`hv_ext`) and ANY `(s₀, u₀)` with `s₀ ≠ 0`
and `G_U.eval u₀ ≠ 0`, the joint `W_n`-image of `W` on `B°_L(s₀, v(s₀)) × B°_L(u₀, poleRadius_E(u₀))`
is **EXACTLY** the affine `ℤ/p^nℤ`-coset cut out by `ns_localCollapsedSubmodule`! -/
private theorem rat2_laurent_nonsplit_local_shell_Wn [PerfectRing L p]
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    {r n mw : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E}
    {α : Fin r → E} {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)))
    {s₀ u₀ : L} (hs₀ : s₀ ≠ 0) (hu₀ : G_U.eval u₀ ≠ 0)
    (ξ : Fin mw → Wn p n L) :
    (∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
      HasValGt v (s - s₀) (addVal v s₀) ∧
      HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) ∧
      ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (ξ i)) ↔
    (∀ c ∈ ns_localCollapsedSubmodule v p vE hr α W hs₀ hu₀,
      WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c) (wnLinComb p ξ c)) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  let ρ_u : ℝ := poleRadius (L := L) vE hr α u₀
  let K := ns_localCollapsedSubmodule v p vE hr α W hs₀ hu₀
  constructor
  · rintro ⟨s, u, hs, hu, hsb, hub, hsol⟩ c hc
    exact wnEq_trans p (wnEq_symm p (hc s u hs hu hsb hub)) (wnEq_linComb p c hsol)
  · intro haff
    let BadC : Finset (Fin mw → ZMod (p ^ n)) := Finset.univ.filter fun c => c ∉ K
    have hex_wit : ∀ c ∈ BadC, ∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
        HasValGt v (s - s₀) (addVal v s₀) ∧ HasValGt v (u - u₀) ρ_u ∧
        ¬ WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs hu) c)
                   (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c) := fun c hc => by
      have hnotK : c ∉ K := (Finset.mem_filter.mp hc).2
      change ¬ ∀ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
        HasValGt v (s - s₀) (addVal v s₀) → HasValGt v (u - u₀) ρ_u →
        WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs hu) c)
                 (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c) at hnotK
      push Not at hnotK; exact hnotK
    choose s_w u_w hs_w hu_w hsb_w hub_w hneq_w using fun c : {c // c ∈ BadC} => hex_wit c.1 c.2
    by_cases hall_u0 : ∀ c : {c // c ∈ BadC}, u_w c = u₀
    · let W_u0 : Fin mw → Wn p n (MvLaurent 1 L) := fun i =>
        wnMap p n (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀)) (W i)
      have hev_u0 : ∀ (s : L) (hs : s ≠ 0) (hs' : ∀ j : Fin 1, (![s] : Fin 1 → L) j ≠ 0) (i : Fin mw),
          mvLaurentWnEval p (W_u0 i) hs' = mvLaurent1LocWnEval p (W i) hs hu₀ := fun s hs hs' i => by
        dsimp only [W_u0, mvLaurentWnEval, mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [wnMap_comp]
      have hsub_K : mvLaurentWnCollapsedSubmodule v p W_u0 (fun j => addVal v ((![s₀] : Fin 1 → L) j)) ≤ K := by
        intro c hc; by_contra hnotK
        let cb : {c // c ∈ BadC} := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnotK⟩⟩
        have hs0_ne : ∀ j : Fin 1, (![s₀] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hs₀
        have hsc_ne : ∀ j : Fin 1, (![s_w cb] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hs_w cb
        have hball1 : ∀ j : Fin 1, HasValGt v ((![s_w cb] : Fin 1 → L) j - (![s₀] : Fin 1 → L) j)
            (addVal v ((![s₀] : Fin 1 → L) j)) := fun j => by rw [Subsingleton.elim j 0]; exact hsb_w cb
        have hsh_fwd := (exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn W_u0 hs0_ne
          (fun i => mvLaurentWnEval p (W_u0 i) hsc_ne)).mp ⟨![s_w cb], hsc_ne, hball1, fun i => wnEq_refl p _⟩ c hc
        have hcongr_u : ∀ i : Fin mw,
            mvLaurent1LocWnEval p (W i) (hs_w cb) (hu_w cb) = mvLaurent1LocWnEval p (W i) (hs_w cb) hu₀ := fun i => by
          have hfn : ∀ (u₁ u₂ : L) (h₁ : G_U.eval u₁ ≠ 0) (h₂ : G_U.eval u₂ ≠ 0), u₁ = u₂ →
              mvLaurent1LocWnEval p (W i) (hs_w cb) h₁ = mvLaurent1LocWnEval p (W i) (hs_w cb) h₂ := by
            rintro u₁ _ h₁ h₂ rfl; rfl
          exact hfn _ _ (hu_w cb) hu₀ (hall_u0 cb)
        apply hneq_w cb
        have h1 : (fun i => mvLaurent1LocWnEval p (W i) (hs_w cb) (hu_w cb)) =
            (fun i => mvLaurentWnEval p (W_u0 i) hsc_ne) := funext fun i => by
          rw [hcongr_u i, hev_u0 (s_w cb) (hs_w cb) hsc_ne i]
        have h2 : (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) =
            (fun i => mvLaurentWnEval p (W_u0 i) hs0_ne) := funext fun i => (hev_u0 s₀ hs₀ hs0_ne i).symm
        rw [h1, h2]; exact wnEq_symm p hsh_fwd
      have hs0_ne : ∀ j : Fin 1, (![s₀] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hs₀
      have haff1 : ∀ c ∈ mvLaurentWnCollapsedSubmodule v p W_u0 (fun j => addVal v ((![s₀] : Fin 1 → L) j)),
          WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (W_u0 i) hs0_ne) c) (wnLinComb p ξ c) := fun c hc => by
        rw [show (fun i => mvLaurentWnEval p (W_u0 i) hs0_ne) =
          (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) from funext fun i => hev_u0 s₀ hs₀ hs0_ne i]
        exact haff c (hsub_K hc)
      obtain ⟨q, hq_ne, hq_ball, hq_sol⟩ :=
        (exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn W_u0 hs0_ne ξ).mpr haff1
      refine ⟨q 0, u₀, hq_ne 0, hu₀, hq_ball 0, by rw [sub_self]; exact hasValGt_zero v _, fun i => ?_⟩
      have hq_eq : q = ![q 0] := by ext j; rw [Subsingleton.elim j 0]; rfl
      have hq0_ne : ∀ j : Fin 1, (![q 0] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hq_ne 0
      have hcongr_q : mvLaurentWnEval p (W_u0 i) hq_ne = mvLaurent1LocWnEval p (W i) (hq_ne 0) hu₀ := by
        rw [← hev_u0 (q 0) (hq_ne 0) hq0_ne i]
        have hfn : ∀ (q₁ q₂ : Fin 1 → L) (h₁ : ∀ j, q₁ j ≠ 0) (h₂ : ∀ j, q₂ j ≠ 0), q₁ = q₂ →
            mvLaurentWnEval p (W_u0 i) h₁ = mvLaurentWnEval p (W_u0 i) h₂ := by rintro q₁ _ h₁ h₂ rfl; rfl
        exact hfn q ![q 0] hq_ne hq0_ne hq_eq
      rw [← hcongr_q]; exact hq_sol i
    · push Not at hall_u0
      let U_ne : Finset {c // c ∈ BadC} := Finset.univ.filter fun cb => u_w cb ≠ u₀
      have hUne_ne : U_ne.Nonempty := by
        obtain ⟨cb, hcb⟩ := hall_u0; exact ⟨cb, Finset.mem_filter.mpr ⟨Finset.mem_univ cb, hcb⟩⟩
      let ρ₁ : ℝ := (U_ne.image fun cb => addVal v (u_w cb - u₀)).min' (hUne_ne.image _)
      have hρ_lt : ρ_u < ρ₁ := by
        obtain ⟨cb, hcb, hcb_eq⟩ := Finset.mem_image.mp
          (Finset.min'_mem (U_ne.image fun cb => addVal v (u_w cb - u₀)) (hUne_ne.image _))
        dsimp only [ρ₁]; rw [← hcb_eq]
        exact (hub_w cb).resolve_left (sub_ne_zero.mpr (Finset.mem_filter.mp hcb).2)
      obtain ⟨δ, hδ_ne, hδ_gt, hδ_lt⟩ := exists_addVal_between v p hNontriv hρ_lt
      let η : ℝ := addVal v δ - ρ_u
      have hη_pos : 0 < η := sub_pos.mpr hδ_gt
      have hu0E_ne : (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) ≠ 0 := by
        rw [Polynomial.eval_map_apply]; exact fun h0 => hu₀ ((algebraMap L E).injective (by simpa using h0))
      have hu0_ne_α : ∀ j : Fin r, algebraMap L E u₀ - α j ≠ 0 := fun j h0 => by
        apply hu0E_ne; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E u₀) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
          exact zero_pow (Nat.ne_of_gt (he_pos j))
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
      let uShift : ns_mvLaurentNonneg1Subring L :=
        ns_singleNonneg1 ![(0 : ℤ), 0] (by simp) u₀ + ns_singleNonneg1 ![(0 : ℤ), 1] (by simp) 1
      have heval_uShift : ∀ (s : L) (hs : s ≠ 0) (w : L), ns_evalPolyW s hs w uShift = u₀ + w := fun s hs w => by
        dsimp only [uShift]; rw [map_add, ns_evalPolyW_single, ns_evalPolyW_single]; simp
      have heval_poly : ∀ (s : L) (hs : s ≠ 0) (w : L) (f : Polynomial L),
          ns_evalPolyW s hs w (Polynomial.eval₂ (ns_constToNonneg1 L) uShift f) = f.eval (u₀ + w) := fun s hs w f => by
        rw [Polynomial.hom_eval₂]
        have hcomp : (ns_evalPolyW s hs w).comp (ns_constToNonneg1 L) = RingHom.id L := by
          apply RingHom.ext; intro c; exact ns_evalPolyW_const s hs w c
        rw [hcomp, heval_uShift s hs w]; rfl
      let G_shift : ns_mvLaurentNonneg1Subring L := Polynomial.eval₂ (ns_constToNonneg1 L) uShift G_U
      let Δ_G : ns_mvLaurentNonneg1Subring L :=
        ns_constToNonneg1 L (G_U.eval u₀)⁻¹ * (G_shift - ns_constToNonneg1 L (G_U.eval u₀))
      -- KEY `E`-EXTENSION STEP: bound `Δ_G(s, w)` via `vE` and `hv_ext`!
      have hΔ_ge : ∀ (s : L) (hs : s ≠ 0) (w : L), HasValGe v w (addVal v δ) →
          HasValGe v (ns_evalPolyW s hs w Δ_G) η ∧
          ns_evalPolyW s hs w G_shift = G_U.eval u₀ * (1 + ns_evalPolyW s hs w Δ_G) := fun s hs w hw_ge => by
        have hGev : ns_evalPolyW s hs w G_shift = G_U.eval (u₀ + w) := heval_poly s hs w G_U
        have hΔev : ns_evalPolyW s hs w Δ_G = (G_U.eval u₀)⁻¹ * (G_U.eval (u₀ + w) - G_U.eval u₀) := by
          dsimp only [Δ_G]; rw [map_mul, map_sub, hGev, ns_evalPolyW_const, ns_evalPolyW_const]
        constructor
        · rw [hΔev, ns_hasValGe_iff_ext v vE hv_ext]
          have hratio : algebraMap L E ((G_U.eval u₀)⁻¹ * (G_U.eval (u₀ + w) - G_U.eval u₀)) =
              (∏ j : Fin r, (1 + (algebraMap L E u₀ - α j)⁻¹ * algebraMap L E w) ^ e j) - 1 := by
            rw [map_mul, map_inv₀, map_sub, ← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply, map_add]
            have h1 : (G_U.map (algebraMap L E)).eval (algebraMap L E u₀ + algebraMap L E w) =
                (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) *
                  ∏ j : Fin r, (1 + (algebraMap L E u₀ - α j)⁻¹ * algebraMap L E w) ^ e j := by
              rw [hG_split]
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
                Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
              rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← mul_pow]; congr 1; field_simp [hu0_ne_α j]; ring
            rw [h1]; field_simp [hu0E_ne]
          rw [hratio]
          have hwE_ge : HasValGe vE (algebraMap L E w) (addVal v δ) := (ns_hasValGe_iff_ext v vE hv_ext).mp hw_ge
          have hfac : ∀ j : Fin r, HasValGe vE ((1 + (algebraMap L E u₀ - α j)⁻¹ * algebraMap L E w) ^ e j - 1) η := fun j => by
            apply ns_pow_one_add_sub_one_hasValGe vE hη_pos.le
            have hinv : HasValGe vE (algebraMap L E u₀ - α j)⁻¹ (-ρ_u) := by
              right; rw [BoundedASOverR1.addVal_inv vE (hu0_ne_α j)]
              have hle : addVal vE (algebraMap L E u₀ - α j) ≤ ρ_u := le_poleRadius (L := L) vE hr α u₀ j
              linarith
            exact CoupledAS.hasValGe_mono vE (by dsimp only [η]; linarith) (CoupledAS.hasValGe_mul vE hinv hwE_ge)
          have hprod := ns_prod_one_add_sub_one_hasValGe vE Finset.univ
            (fun j : Fin r => (1 + (algebraMap L E u₀ - α j)⁻¹ * algebraMap L E w) ^ e j - 1) hη_pos.le (fun j _ => hfac j)
          simpa only [add_sub_cancel] using hprod
        · rw [hGev, hΔev]; field_simp [hu₀]; ring
      let invG : ℕ → ns_mvLaurentNonneg1Subring L := fun N =>
        ns_constToNonneg1 L (G_U.eval u₀)⁻¹ * ∑ t ∈ Finset.range N, (-Δ_G) ^ t
      have hinvG_err : ∀ (N : ℕ) (s : L) (hs : s ≠ 0) (w : L), HasValGe v w (addVal v δ) →
          G_U.eval (u₀ + w) ≠ 0 ∧
          addVal v (G_U.eval (u₀ + w)) = addVal v (G_U.eval u₀) ∧
          HasValGe v (ns_evalPolyW s hs w (invG N)) (-addVal v (G_U.eval u₀)) ∧
          HasValGe v ((G_U.eval (u₀ + w))⁻¹ - ns_evalPolyW s hs w (invG N))
            ((N : ℝ) * η - addVal v (G_U.eval u₀)) := fun N s hs w hw_ge => by
        obtain ⟨hZ_ge, hG_eq⟩ := hΔ_ge s hs w hw_ge
        set Z : L := ns_evalPolyW s hs w Δ_G
        have hZ_gt0 : HasValGt v Z 0 := hasValGe_imp_hasValGt v hη_pos hZ_ge
        have h1Z := addVal_add_eq_of_hasValGt v one_ne_zero (by rwa [addVal_one])
        have hGuw_eq : G_U.eval (u₀ + w) = G_U.eval u₀ * (1 + Z) := by rw [← heval_poly s hs w G_U]; exact hG_eq
        have hGuw_ne : G_U.eval (u₀ + w) ≠ 0 := by rw [hGuw_eq]; exact mul_ne_zero hu₀ h1Z.1
        have hGuw_val : addVal v (G_U.eval (u₀ + w)) = addVal v (G_U.eval u₀) := by
          rw [hGuw_eq, addVal_mul v hu₀ h1Z.1, h1Z.2, addVal_one, add_zero]
        have hgeom : (1 + Z) * ∑ t ∈ Finset.range N, (-Z) ^ t = 1 - (-Z) ^ N := by
          induction N with
          | zero => simp
          | succ N ihN => rw [Finset.sum_range_succ, mul_add, ihN, pow_succ]; ring
        have hinv_ev : ns_evalPolyW s hs w (invG N) = (G_U.eval u₀)⁻¹ * ∑ t ∈ Finset.range N, (-Z) ^ t := by
          dsimp only [invG]; rw [map_mul, map_sum, ns_evalPolyW_const]
          exact congrArg _ (Finset.sum_congr rfl fun t _ => by rw [map_pow, map_neg])
        have hsum_ge : HasValGe v (∑ t ∈ Finset.range N, (-Z) ^ t) 0 :=
          hasValGe_sum v _ _ _ fun t _ => ns_hasValGe_pow_zero v (CoupledAS.hasValGe_neg v (CoupledAS.hasValGe_mono v hη_pos.le hZ_ge)) t
        have hinv_ge : HasValGe v (ns_evalPolyW s hs w (invG N)) (-addVal v (G_U.eval u₀)) := by
          rw [hinv_ev]
          have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (BoundedASOverR1.addVal_inv v hu₀).symm)) hsum_ge
          rwa [add_zero] at hm
        have herr_eq : (G_U.eval (u₀ + w))⁻¹ - ns_evalPolyW s hs w (invG N) =
            (G_U.eval (u₀ + w))⁻¹ * (-Z) ^ N := by
          rw [hinv_ev, hGuw_eq, mul_inv]
          have h1 : (1 + Z)⁻¹ - ∑ t ∈ Finset.range N, (-Z) ^ t = (1 + Z)⁻¹ * (-Z) ^ N := by
            apply mul_left_cancel₀ h1Z.1
            rw [mul_sub, mul_inv_cancel₀ h1Z.1, hgeom, ← mul_assoc, mul_inv_cancel₀ h1Z.1, one_mul]; ring
          calc (G_U.eval u₀)⁻¹ * (1 + Z)⁻¹ - (G_U.eval u₀)⁻¹ * ∑ t ∈ Finset.range N, (-Z) ^ t
              = (G_U.eval u₀)⁻¹ * ((1 + Z)⁻¹ - ∑ t ∈ Finset.range N, (-Z) ^ t) := by ring
            _ = (G_U.eval u₀)⁻¹ * ((1 + Z)⁻¹ * (-Z) ^ N) := by rw [h1]
            _ = (G_U.eval u₀)⁻¹ * (1 + Z)⁻¹ * (-Z) ^ N := by ring
        have herr_ge : HasValGe v ((G_U.eval (u₀ + w))⁻¹ - ns_evalPolyW s hs w (invG N))
            ((N : ℝ) * η - addVal v (G_U.eval u₀)) := by
          rw [herr_eq]
          have hinvG_ge : HasValGe v (G_U.eval (u₀ + w))⁻¹ (-addVal v (G_U.eval u₀)) := by
            right; rw [BoundedASOverR1.addVal_inv v hGuw_ne, hGuw_val]
          exact CoupledAS.hasValGe_mono v (by linarith)
            (CoupledAS.hasValGe_mul v hinvG_ge (ns_hasValGe_pow v (CoupledAS.hasValGe_neg v hZ_ge) N))
        exact ⟨hGuw_ne, hGuw_val, hinv_ge, herr_ge⟩
      have hsurj : ∀ (i : Fin mw) (j : Fin n) (d : Fin 1 → ℤ),
          ∃ (f : Polynomial L) (k : ℕ),
            ((W i).coeff j).coeff d =
              IsLocalization.mk' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U) := fun i j d => by
        obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hf⟩ := IsLocalization.surj (Submonoid.powers G_U) (((W i).coeff j).coeff d)
        exact ⟨f, k, IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hf)⟩
      choose f_num d_exp hf_mk using hsurj
      let singleS : (Fin 1 → ℤ) → ns_mvLaurentNonneg1Subring L := fun d => ns_singleNonneg1 ![d 0, 0] (by simp) 1
      let L_N : ℕ → Fin mw → Wn p n (ns_mvLaurentNonneg1Subring L) := fun N i =>
        TruncatedWittVector.mk p fun j =>
          (((W i).coeff j).coeff.support).sum fun d =>
            singleS d * Polynomial.eval₂ (ns_constToNonneg1 L) uShift (f_num i j d) * (invG N) ^ (d_exp i j d)
      have hpoly_lb : ∀ f : Polynomial L, ∃ B_f : ℝ, 0 ≤ B_f ∧
          ∀ w : L, HasValGe v w (addVal v δ) → HasValGe v (f.eval (u₀ + w)) (-B_f) := fun f => by
        let M_uw : ℝ := min 0 (min (addVal v u₀) (addVal v δ))
        have huw_ge : ∀ w : L, HasValGe v w (addVal v δ) → HasValGe v (u₀ + w) M_uw := fun w hw => by
          apply CoupledAS.hasValGe_add v
          · by_cases hu00 : u₀ = 0
            · exact Or.inl hu00
            · exact Or.inr (le_trans (min_le_right _ _) (min_le_left _ _))
          · exact CoupledAS.hasValGe_mono v (le_trans (min_le_right _ _) (min_le_right _ _)) hw
        let cands : Finset ℝ := insert 0 (f.support.image fun m => |addVal v (f.coeff m)| + (m : ℝ) * (-M_uw))
        let B_f : ℝ := cands.max' ⟨0, Finset.mem_insert_self 0 _⟩
        refine ⟨B_f, Finset.le_max' cands 0 (Finset.mem_insert_self 0 _), fun w hw => ?_⟩
        rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
        apply hasValGe_sum v; intro m hm
        have hprod := CoupledAS.hasValGe_mul v
          (Or.inr le_rfl : HasValGe v (f.coeff m) (addVal v (f.coeff m))) (ns_hasValGe_pow v (huw_ge w hw) m)
        have hle : |addVal v (f.coeff m)| + (m : ℝ) * (-M_uw) ≤ B_f :=
          Finset.le_max' cands _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))
        have habs : -|addVal v (f.coeff m)| ≤ addVal v (f.coeff m) := neg_abs_le _
        exact CoupledAS.hasValGe_mono v (by linarith) hprod
      choose Bf_of hBf_nn hBf_spec using fun (t : Fin mw × Fin n × (Fin 1 → ℤ)) => hpoly_lb (f_num t.1 t.2.1 t.2.2)
      let allTerms : Finset (Fin mw × Fin n × (Fin 1 → ℤ)) :=
        (Finset.univ : Finset (Fin mw × Fin n)).biUnion fun ij =>
          (((W ij.1).coeff ij.2).coeff.support).image fun d => (ij.1, ij.2, d)
      let B_cands : Finset ℝ := insert 0 (allTerms.image fun t =>
        Bf_of t + |(t.2.2 0 : ℝ) * addVal v s₀| + (d_exp t.1 t.2.1 t.2.2 : ℝ) * |addVal v (G_U.eval u₀)|)
      let B_val : ℝ := B_cands.max' ⟨0, Finset.mem_insert_self 0 _⟩
      obtain ⟨M_wn, _, hMwn_spec⟩ := exists_wn_sub_val_lt_one_bound v p n B_val
        (Finset.le_max' B_cands 0 (Finset.mem_insert_self 0 _))
      let C_cands : Finset ℝ := insert 0 (allTerms.image fun t =>
        Bf_of t + |(t.2.2 0 : ℝ) * addVal v s₀| + ((d_exp t.1 t.2.1 t.2.2 + 1 : ℕ) : ℝ) * |addVal v (G_U.eval u₀)|)
      let C_err : ℝ := C_cands.max' ⟨0, Finset.mem_insert_self 0 _⟩
      obtain ⟨N_big, hN_big⟩ := exists_nat_gt ((M_wn + C_err) / η)
      have happrox : ∀ (s : L) (hs : s ≠ 0) (w : L) (hsb : HasValGt v (s - s₀) (addVal v s₀))
          (hw_ge : HasValGe v w (addVal v δ)) (hu : G_U.eval (u₀ + w) ≠ 0) (i : Fin mw),
          WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (wnMap p n (ns_evalPolyW s hs w) (L_N N_big i)) := fun s hs w hsb hw_ge hu i => by
        have hs_val : addVal v s = addVal v s₀ := by
          have hrew : s = s₀ + (s - s₀) := by ring
          rw [hrew]; exact (addVal_add_eq_of_hasValGt v hs₀ hsb).2
        obtain ⟨hGuw_ne, hGuw_val, hinv_ge, herr_ge⟩ := hinvG_err N_big s hs w hw_ge
        have hmk_eval : ∀ (j : Fin n) (d : Fin 1 → ℤ),
            locEvalHom (u₀ + w) hu (((W i).coeff j).coeff d) =
            (f_num i j d).eval (u₀ + w) * (G_U.eval (u₀ + w))⁻¹ ^ (d_exp i j d) := fun j d => by
          rw [hf_mk i j d]
          have hspec := congrArg (locEvalHom (u₀ + w) hu)
            (IsLocalization.mk'_spec' (Localization.Away G_U) (f_num i j d)
              (⟨G_U ^ (d_exp i j d), d_exp i j d, rfl⟩ : Submonoid.powers G_U))
          rw [map_mul] at hspec
          have halg : ∀ g : Polynomial L,
              locEvalHom (u₀ + w) hu (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval (u₀ + w) :=
            fun g => IsLocalization.Away.lift_eq _ _ g
          rw [halg, halg, Polynomial.eval_pow] at hspec
          have hGpow_ne : G_U.eval (u₀ + w) ^ (d_exp i j d) ≠ 0 := pow_ne_zero _ hu
          rw [inv_pow]; apply mul_left_cancel₀ hGpow_ne; rw [hspec]; field_simp [hGpow_ne]
        have hW_coeff : ∀ j : Fin n,
            (mvLaurent1LocWnEval p (W i) hs hu).coeff j =
            (((W i).coeff j).coeff.support).sum fun d =>
              (f_num i j d).eval (u₀ + w) * (G_U.eval (u₀ + w))⁻¹ ^ (d_exp i j d) * s ^ (d 0) := fun j => by
          dsimp only [mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [coeff_wnMap]
          change mvLaurentEval ![s] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom (u₀ + w) hu) ((W i).coeff j)) = _
          unfold mvLaurentEval Finsupp.sum
          have hsub : (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom (u₀ + w) hu) ((W i).coeff j)).coeff.support ⊆
              ((W i).coeff j).coeff.support := fun d hd => by
            have hne := Finsupp.mem_support_iff.mp hd; rw [AddMonoidAlgebra.coeff_mapRingHom] at hne
            exact Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero])
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun d _ => ?_
            dsimp only; rw [AddMonoidAlgebra.coeff_mapRingHom, hmk_eval j d, Fin.prod_univ_one]; simp
          · intro d _ hd_not; dsimp only; rw [Finsupp.notMem_support_iff.mp hd_not, zero_mul]
        have hL_coeff : ∀ j : Fin n,
            (wnMap p n (ns_evalPolyW s hs w) (L_N N_big i)).coeff j =
            (((W i).coeff j).coeff.support).sum fun d =>
              (f_num i j d).eval (u₀ + w) * (ns_evalPolyW s hs w (invG N_big)) ^ (d_exp i j d) * s ^ (d 0) := fun j => by
          rw [coeff_wnMap]; dsimp only [L_N]; rw [TruncatedWittVector.coeff_mk, map_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [map_mul, map_mul, map_pow, heval_poly s hs w (f_num i j d)]
          have hs_ev : ns_evalPolyW s hs w (singleS d) = s ^ (d 0) := by
            dsimp only [singleS]; rw [ns_evalPolyW_single s hs w ![d 0, 0] (by simp) 1]; simp
          rw [hs_ev]; ring
        have hW_ge : ∀ j : Fin n, HasValGe v ((mvLaurent1LocWnEval p (W i) hs hu).coeff j) (-B_val) := fun j => by
          rw [hW_coeff j]; apply hasValGe_sum v; intro d hd
          have ht_mem : (i, j, d) ∈ allTerms :=
            Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
          have hGinv_ge : HasValGe v ((G_U.eval (u₀ + w))⁻¹ ^ (d_exp i j d))
              (-((d_exp i j d : ℝ) * addVal v (G_U.eval u₀))) := by
            right; rw [addVal_pow v (inv_ne_zero hGuw_ne), BoundedASOverR1.addVal_inv v hGuw_ne, hGuw_val]; linarith
          have hs_ge : HasValGe v (s ^ (d 0)) ((d 0 : ℝ) * addVal v s₀) := by
            right; rw [addVal_zpow v hs (d 0), hs_val]
          have hm2 := CoupledAS.hasValGe_mul v (CoupledAS.hasValGe_mul v (hBf_spec (i, j, d) w hw_ge) hGinv_ge) hs_ge
          have hle_B : Bf_of (i, j, d) + |(d 0 : ℝ) * addVal v s₀| +
              (d_exp i j d : ℝ) * |addVal v (G_U.eval u₀)| ≤ B_val :=
            Finset.le_max' B_cands _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht_mem))
          have h1 : -|(d 0 : ℝ) * addVal v s₀| ≤ (d 0 : ℝ) * addVal v s₀ := neg_abs_le _
          have h3 : (d_exp i j d : ℝ) * addVal v (G_U.eval u₀) ≤ (d_exp i j d : ℝ) * |addVal v (G_U.eval u₀)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
          exact CoupledAS.hasValGe_mono v (by linarith) hm2
        have hdiff_gt : ∀ j : Fin n, HasValGt v
            ((mvLaurent1LocWnEval p (W i) hs hu).coeff j -
             (wnMap p n (ns_evalPolyW s hs w) (L_N N_big i)).coeff j) M_wn := fun j => by
          rw [hW_coeff j, hL_coeff j, ← Finset.sum_sub_distrib]
          apply hasValGt_sum v; intro d hd
          have ht_mem : (i, j, d) ∈ allTerms :=
            Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
          set A := (G_U.eval (u₀ + w))⁻¹
          set B := ns_evalPolyW s hs w (invG N_big)
          set k := d_exp i j d
          have hrew : (f_num i j d).eval (u₀ + w) * A ^ k * s ^ (d 0) -
              (f_num i j d).eval (u₀ + w) * B ^ k * s ^ (d 0) =
              ((f_num i j d).eval (u₀ + w) * s ^ (d 0)) * (A ^ k - B ^ k) := by ring
          rw [hrew]
          have hA_ge : HasValGe v A (-addVal v (G_U.eval u₀)) := by
            right; dsimp only [A]; rw [BoundedASOverR1.addVal_inv v hGuw_ne, hGuw_val]
          have hpow_diff : HasValGe v (A ^ k - B ^ k) ((N_big : ℝ) * η - (k : ℝ) * |addVal v (G_U.eval u₀)| - |addVal v (G_U.eval u₀)|) := by
            have hA_ge' : HasValGe v A (-|addVal v (G_U.eval u₀)|) :=
              CoupledAS.hasValGe_mono v (by linarith [le_abs_self (addVal v (G_U.eval u₀))]) hA_ge
            have hB_ge' : HasValGe v B (-|addVal v (G_U.eval u₀)|) :=
              CoupledAS.hasValGe_mono v (by linarith [le_abs_self (addVal v (G_U.eval u₀))]) hinv_ge
            have herr' : HasValGe v (A - B) ((N_big : ℝ) * η - |addVal v (G_U.eval u₀)|) :=
              CoupledAS.hasValGe_mono v (by linarith [le_abs_self (addVal v (G_U.eval u₀))]) herr_ge
            induction k with
            | zero => simp [hasValGe_zero]
            | succ k ihk =>
              rw [show A ^ (k + 1) - B ^ (k + 1) = (A - B) * A ^ k + B * (A ^ k - B ^ k) by ring, Nat.cast_succ]
              have hAk_ge : HasValGe v (A ^ k) (-((k : ℝ) * |addVal v (G_U.eval u₀)|)) :=
                CoupledAS.hasValGe_mono v (by ring_nf; rfl) (ns_hasValGe_pow v hA_ge' k)
              apply CoupledAS.hasValGe_add v
              · exact CoupledAS.hasValGe_mono v (by linarith [abs_nonneg (addVal v (G_U.eval u₀))]) (CoupledAS.hasValGe_mul v herr' hAk_ge)
              · exact CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v hB_ge' ihk)
          have hs_pow_ge : HasValGe v (s ^ (d 0)) ((d 0 : ℝ) * addVal v s₀) := by
            right; rw [addVal_zpow v hs (d 0), hs_val]
          have hfs_ge : HasValGe v ((f_num i j d).eval (u₀ + w) * s ^ (d 0))
              (-Bf_of (i, j, d) - |(d 0 : ℝ) * addVal v s₀|) :=
            CoupledAS.hasValGe_mono v (by linarith [neg_abs_le ((d 0 : ℝ) * addVal v s₀)])
              (CoupledAS.hasValGe_mul v (hBf_spec (i, j, d) w hw_ge) hs_pow_ge)
          have hle_C : Bf_of (i, j, d) + |(d 0 : ℝ) * addVal v s₀| +
              ((d_exp i j d + 1 : ℕ) : ℝ) * |addVal v (G_U.eval u₀)| ≤ C_err :=
            Finset.le_max' C_cands _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht_mem))
          have hN_mul : M_wn + C_err < (N_big : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN_big
          exact hasValGe_imp_hasValGt v (by push_cast at hle_C; linarith) (CoupledAS.hasValGe_mul v hfs_ge hpow_diff)
        exact inWnWP_of_val_lt_one p v hHensel n _ (hMwn_spec _ _ hW_ge hdiff_gt)
      let L_2d : Fin mw → Wn p n (MvLaurent 2 L) := fun i =>
        wnMap p n (ns_mvLaurentNonneg1Subring L).subtype (L_N N_big i)
      let t₀ : Fin 2 → L := ![s₀, δ]
      have ht₀_ne : ∀ j : Fin 2, t₀ j ≠ 0 := fun j => by fin_cases j; exact hs₀; exact hδ_ne
      have hL2d_ev : ∀ (s w : L) (hs : s ≠ 0) (hq_ne : ∀ j : Fin 2, (![s, w] : Fin 2 → L) j ≠ 0) (i : Fin mw),
          mvLaurentWnEval p (L_2d i) hq_ne = wnMap p n (ns_evalPolyW s hs w) (L_N N_big i) := fun s w hs hq_ne i => by
        dsimp only [L_2d, mvLaurentWnEval]; rw [← wnMap_comp]
        have hhom : (mvLaurentEvalHom ![s, w] hq_ne).comp (ns_mvLaurentNonneg1Subring L).subtype = ns_evalPolyW s hs w := by
          apply RingHom.ext; intro F; exact (ns_evalPolyW_eq_mvLaurentEval hs F).symm
        rw [hhom]
      have hsub_K : mvLaurentWnCollapsedSubmodule v p L_2d (fun j => addVal v (t₀ j)) ≤ K := by
        intro c hc; by_contra hnotK
        let cb : {c // c ∈ BadC} := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnotK⟩⟩
        have hcol_2d : ∀ (t : Fin 2 → L) (ht_ne : ∀ j : Fin 2, t j ≠ 0),
            (∀ j : Fin 2, HasValGt v (t j - t₀ j) (addVal v (t₀ j))) →
            WnEq p n (mvLaurentWnEval p (wnLinComb p L_2d c) ht_ne)
                     (mvLaurentWnEval p (wnLinComb p L_2d c) ht₀_ne) := fun t ht_ne ht_ball => by
          have hlin1 : mvLaurentWnEval p (wnLinComb p L_2d c) ht_ne =
              wnLinComb p (fun i => mvLaurentWnEval p (L_2d i) ht_ne) c := wnLinComb_map p _ L_2d c
          have hlin2 : mvLaurentWnEval p (wnLinComb p L_2d c) ht₀_ne =
              wnLinComb p (fun i => mvLaurentWnEval p (L_2d i) ht₀_ne) c := wnLinComb_map p _ L_2d c
          rw [hlin1, hlin2]
          exact wnEq_symm p ((exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn L_2d ht₀_ne
            (fun i => mvLaurentWnEval p (L_2d i) ht_ne)).mp ⟨t, ht_ne, ht_ball, fun i => wnEq_refl p _⟩ c hc)
        obtain ⟨C_c, R_c, U_c, hRc_red, hRc_c0, hRc_eq⟩ :=
          ns_exists_nonneg1_wnReduce p n (wnLinComb p (L_N N_big) c)
        have : CharP (MvLaurent 2 L) p := charP_mvLaurent p 2
        have hRc_2d : wnLinComb p L_2d c - mvLaurentWnConst (k := 2) p C_c -
            wnMap p n (ns_mvLaurentNonneg1Subring L).subtype R_c =
            wnWp p n (wnMap p n (ns_mvLaurentNonneg1Subring L).subtype U_c) := by
          have hm := congrArg (wnMap p n (ns_mvLaurentNonneg1Subring L).subtype) hRc_eq
          rw [map_sub, map_sub, wnMap_wp, ← wnMap_comp] at hm
          have hlin_sub : wnMap p n (ns_mvLaurentNonneg1Subring L).subtype (wnLinComb p (L_N N_big) c) =
              wnLinComb p L_2d c := wnLinComb_map p _ (L_N N_big) c
          have hconst_sub : (ns_mvLaurentNonneg1Subring L).subtype.comp (ns_constToNonneg1 L) = mvLaurentConstHom (k := 2) := by
            apply RingHom.ext; intro a; rfl
          rwa [hlin_sub, hconst_sub] at hm
        have hRc_ball : ∀ i : Fin n, (R_c.coeff i).1 ∈ mvLaurentBallSubring v ![addVal v s₀, addVal v δ] := by
          have hb := mvLaurent_collapsed_R_in_ball v p hHensel hNontriv hNotTriv
            (wnLinComb p L_2d c) C_c
            (wnMap p n (ns_mvLaurentNonneg1Subring L).subtype R_c)
            (wnMap p n (ns_mvLaurentNonneg1Subring L).subtype U_c)
            (fun i => by rw [coeff_wnMap]; exact hRc_red i)
            (fun i => by rw [coeff_wnMap]; exact hRc_c0 i)
            hRc_2d ht₀_ne hcol_2d
          intro i; have hbi := hb i; rw [coeff_wnMap] at hbi
          rwa [show (fun j : Fin 2 => addVal v (t₀ j)) = ![addVal v s₀, addVal v δ] by ext j; fin_cases j <;> rfl] at hbi
        let w_c : L := u_w cb - u₀
        have hwc_small : w_c = 0 ∨ addVal v δ < addVal v w_c := by
          by_cases h0 : u_w cb = u₀
          · left; dsimp only [w_c]; rw [h0, sub_self]
          · right
            have hle : ρ₁ ≤ addVal v w_c := Finset.min'_le _ _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ cb, h0⟩))
            linarith
        have hwc_ge : HasValGe v w_c (addVal v δ) := by
          rcases hwc_small with h0 | hgt; exacts [Or.inl h0, Or.inr hgt.le]
        have hRc_eq_ev := ns_evalPolyW_ball_diff v p hHensel hs₀ (hs_w cb) (hsb_w cb) hwc_small R_c hRc_ball
        have hLN_eq : WnEq p n
            (wnLinComb p (fun i => wnMap p n (ns_evalPolyW (s_w cb) (hs_w cb) w_c) (L_N N_big i)) c)
            (wnLinComb p (fun i => wnMap p n (ns_evalPolyW s₀ hs₀ 0) (L_N N_big i)) c) := by
          have hev_rel : ∀ (s : L) (hs : s ≠ 0) (w : L),
              wnLinComb p (fun i => wnMap p n (ns_evalPolyW s hs w) (L_N N_big i)) c =
              C_c + wnMap p n (ns_evalPolyW s hs w) R_c + wnWp p n (wnMap p n (ns_evalPolyW s hs w) U_c) := fun s hs w => by
            have hm := congrArg (wnMap p n (ns_evalPolyW s hs w)) hRc_eq
            rw [map_sub, map_sub, wnMap_wp, ← wnMap_comp] at hm
            have hcid : (ns_evalPolyW s hs w).comp (ns_constToNonneg1 L) = RingHom.id L := by
              apply RingHom.ext; intro a; exact ns_evalPolyW_const s hs w a
            rw [wnLinComb_map p (ns_evalPolyW s hs w) (L_N N_big) c, hcid, wnMap_id] at hm
            rw [← hm]; abel
          rw [hev_rel (s_w cb) (hs_w cb) w_c, hev_rel s₀ hs₀ 0]
          have h1 := wnEq_add p (wnEq_refl p C_c) hRc_eq_ev
          have hwp_c : WnEq p n (wnWp p n (wnMap p n (ns_evalPolyW (s_w cb) (hs_w cb) w_c) U_c)) 0 := by
            unfold WnEq; rw [sub_zero]; exact ⟨_, rfl⟩
          have hwp_0 : WnEq p n (wnWp p n (wnMap p n (ns_evalPolyW s₀ hs₀ 0) U_c)) 0 := by
            unfold WnEq; rw [sub_zero]; exact ⟨_, rfl⟩
          exact wnEq_add p h1 (wnEq_trans p hwp_c (wnEq_symm p hwp_0))
        have hu_rew : u₀ + w_c = u_w cb := by dsimp only [w_c]; ring
        have hu_c' : G_U.eval (u₀ + w_c) ≠ 0 := by rw [hu_rew]; exact hu_w cb
        have hu_0' : G_U.eval (u₀ + 0) ≠ 0 := by rw [add_zero]; exact hu₀
        have hW_c_L : WnEq p n
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) (hs_w cb) (hu_w cb)) c)
            (wnLinComb p (fun i => wnMap p n (ns_evalPolyW (s_w cb) (hs_w cb) w_c) (L_N N_big i)) c) :=
          wnEq_linComb p c fun i => by
            have hfn : ∀ (u₁ u₂ : L) (h₁ : G_U.eval u₁ ≠ 0) (h₂ : G_U.eval u₂ ≠ 0), u₁ = u₂ →
                mvLaurent1LocWnEval p (W i) (hs_w cb) h₁ = mvLaurent1LocWnEval p (W i) (hs_w cb) h₂ := by
              rintro u₁ _ h₁ h₂ rfl; rfl
            rw [hfn _ _ (hu_w cb) hu_c' hu_rew.symm]
            exact happrox (s_w cb) (hs_w cb) w_c (hsb_w cb) hwc_ge hu_c' i
        have hW_0_L : WnEq p n
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c)
            (wnLinComb p (fun i => wnMap p n (ns_evalPolyW s₀ hs₀ 0) (L_N N_big i)) c) :=
          wnEq_linComb p c fun i => by
            have hfn : ∀ (u₁ u₂ : L) (h₁ : G_U.eval u₁ ≠ 0) (h₂ : G_U.eval u₂ ≠ 0), u₁ = u₂ →
                mvLaurent1LocWnEval p (W i) hs₀ h₁ = mvLaurent1LocWnEval p (W i) hs₀ h₂ := by
              rintro u₁ _ h₁ h₂ rfl; rfl
            rw [hfn _ _ hu₀ hu_0' (add_zero u₀).symm]
            exact happrox s₀ hs₀ 0 (by rw [sub_self]; exact hasValGt_zero v _) (hasValGe_zero v _) hu_0' i
        exact hneq_w cb (wnEq_trans p hW_c_L (wnEq_trans p hLN_eq (wnEq_symm p hW_0_L)))
      have hGu0δ : G_U.eval (u₀ + δ) ≠ 0 := (hinvG_err N_big s₀ hs₀ δ (Or.inr le_rfl)).1
      have haff2 : ∀ c ∈ mvLaurentWnCollapsedSubmodule v p L_2d (fun j => addVal v (t₀ j)),
          WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (L_2d i) ht₀_ne) c) (wnLinComb p ξ c) := fun c hc => by
        have hcK : c ∈ K := hsub_K hc
        have hL_Wδ : WnEq p n
            (wnLinComb p (fun i => mvLaurentWnEval p (L_2d i) ht₀_ne) c)
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hGu0δ) c) :=
          wnEq_linComb p c fun i => by
            rw [hL2d_ev s₀ δ hs₀ ht₀_ne i]
            exact wnEq_symm p (happrox s₀ hs₀ δ (by rw [sub_self]; exact hasValGt_zero v _) (Or.inr le_rfl) hGu0δ i)
        have hWδ_W0 := hcK s₀ (u₀ + δ) hs₀ hGu0δ (by rw [sub_self]; exact hasValGt_zero v _)
          (by rw [add_sub_cancel_left]; exact Or.inr hδ_gt)
        exact wnEq_trans p hL_Wδ (wnEq_trans p hWδ_W0 (haff c hcK))
      obtain ⟨q, hq_ne, hq_ball, hq_sol⟩ :=
        (exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn L_2d ht₀_ne ξ).mpr haff2
      have hq1_val : addVal v (q 1) = addVal v δ := (ns_addVal_eq_of_ball v ht₀_ne hq_ball 1).2
      have hq1_ge : HasValGe v (q 1) (addVal v δ) := Or.inr hq1_val.ge
      have hu_q : G_U.eval (u₀ + q 1) ≠ 0 := (hinvG_err N_big (q 0) (hq_ne 0) (q 1) hq1_ge).1
      refine ⟨q 0, u₀ + q 1, hq_ne 0, hu_q, hq_ball 0,
        by rw [add_sub_cancel_left]; exact Or.inr (by rw [hq1_val]; exact hδ_gt), fun i => ?_⟩
      have h1 := happrox (q 0) (hq_ne 0) (q 1) (hq_ball 0) hq1_ge hu_q i
      have hq_eq : q = ![q 0, q 1] := by ext j; fin_cases j <;> rfl
      have hq_ne' : ∀ j : Fin 2, (![q 0, q 1] : Fin 2 → L) j ≠ 0 := fun j => by fin_cases j <;> [exact hq_ne 0; exact hq_ne 1]
      have hcongr : wnMap p n (ns_evalPolyW (q 0) (hq_ne 0) (q 1)) (L_N N_big i) = mvLaurentWnEval p (L_2d i) hq_ne := by
        rw [← hL2d_ev (q 0) (q 1) (hq_ne 0) hq_ne' i]
        have hfn : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : ∀ j, q₁ j ≠ 0) (h₂ : ∀ j, q₂ j ≠ 0), q₁ = q₂ →
            mvLaurentWnEval p (L_2d i) h₁ = mvLaurentWnEval p (L_2d i) h₂ := by rintro q₁ _ h₁ h₂ rfl; rfl
        exact hfn ![q 0, q 1] q hq_ne' hq_ne hq_eq.symm
      rw [hcongr] at h1; exact wnEq_trans p h1 (hq_sol i)

end NSNonneg1LocalShell

/-! ### Part 4B: Shifted Monomial-Dominated Charts, Open-Annulus & Critical-Sphere `R`-Rigidity over `(E, vE)` -/

section NSRigidityAndBadBalls

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

private def ns_mvLaurent1LocPullTo2 (G_U : Polynomial L) (c₀ : L) :
    AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) →+*
    Localization.Away (Polynomial.eval₂ (mvLaurentConstHom (k := 2))
      (AddMonoidAlgebra.single ![(0 : ℤ), 0] c₀ + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) G_U) := by
  let uExp : MvLaurent 2 L := AddMonoidAlgebra.single ![(0 : ℤ), 0] c₀ + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1
  let H : MvLaurent 2 L := Polynomial.eval₂ (mvLaurentConstHom (k := 2)) uExp G_U
  let locToH : Localization.Away G_U →+* Localization.Away H :=
    IsLocalization.Away.lift G_U
      (g := (algebraMap (MvLaurent 2 L) (Localization.Away H)).comp
        (Polynomial.eval₂RingHom (mvLaurentConstHom (k := 2)) uExp))
      (by
        change IsUnit (algebraMap (MvLaurent 2 L) (Localization.Away H) H)
        exact IsLocalization.map_units (Localization.Away H) (⟨H, 1, pow_one H⟩ : Submonoid.powers H))
  let sMon : Multiplicative (Fin 1 → ℤ) →* Localization.Away H :=
    { toFun := fun d => algebraMap (MvLaurent 2 L) (Localization.Away H)
        (AddMonoidAlgebra.single ![(Multiplicative.toAdd d) 0, 0] 1)
      map_one' := by
        change algebraMap (MvLaurent 2 L) (Localization.Away H) (AddMonoidAlgebra.single ![(0 : ℤ), 0] 1) = 1
        have h0 : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
        rw [h0]; exact map_one _
      map_mul' := fun d₁ d₂ => by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]; congr 2
        ext i; fin_cases i <;> simp [toAdd_mul] }
  exact AddMonoidAlgebra.liftNCRingHom locToH sMon fun _ _ => Commute.all _ _

private lemma ns_mvLaurentLocEvalHom_comp_pullTo2 (G_U : Polynomial L) (c₀ : L)
    (q : Fin 2 → L) (hq : ∀ j : Fin 2, q j ≠ 0)
    (hH : mvLaurentEval q (Polynomial.eval₂ (mvLaurentConstHom (k := 2))
      (AddMonoidAlgebra.single ![(0 : ℤ), 0] c₀ + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) G_U) ≠ 0)
    (hG : G_U.eval (c₀ + q 1) ≠ 0) :
    (mvLaurentLocEvalHom q hq hH).comp (ns_mvLaurent1LocPullTo2 G_U c₀) =
      mvLaurent1LocEvalHom (q 0) (hq 0) (c₀ + q 1) hG := by
  let uExp : MvLaurent 2 L := AddMonoidAlgebra.single ![(0 : ℤ), 0] c₀ + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1
  have hev_u : mvLaurentEvalHom q hq uExp = c₀ + q 1 := by
    change mvLaurentEval q _ = _
    rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
  have hev_poly : ∀ f : Polynomial L,
      mvLaurentEvalHom q hq (Polynomial.eval₂ (mvLaurentConstHom (k := 2)) uExp f) = f.eval (c₀ + q 1) := fun f => by
    rw [Polynomial.hom_eval₂]
    have hcomp : (mvLaurentEvalHom q hq).comp (mvLaurentConstHom (k := 2)) = RingHom.id L := by
      apply RingHom.ext; intro c; change mvLaurentEval q (AddMonoidAlgebra.single 0 c) = c
      rw [mvLaurentEval_single]; simp
    rw [hcomp, hev_u]; rfl
  apply AddMonoidAlgebra.ringHom_ext'
  · apply IsLocalization.ringHom_ext (Submonoid.powers G_U); apply RingHom.ext; intro f
    change (mvLaurentLocEvalHom q hq hH)
        (ns_mvLaurent1LocPullTo2 G_U c₀ (AddMonoidAlgebra.single 0 (algebraMap (Polynomial L) (Localization.Away G_U) f))) =
      mvLaurent1LocEvalHom (q 0) (hq 0) (c₀ + q 1) hG
        (AddMonoidAlgebra.single 0 (algebraMap (Polynomial L) (Localization.Away G_U) f))
    dsimp only [ns_mvLaurent1LocPullTo2, mvLaurent1LocEvalHom, mvLaurentLocEvalHom]
    rw [AddMonoidAlgebra.liftNCRingHom_single, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single]
    have h1 : (Multiplicative.ofAdd (0 : Fin 1 → ℤ)) = 1 := rfl
    rw [h1, map_one, mul_one, IsLocalization.Away.lift_eq, RingHom.comp_apply,
      Polynomial.coe_eval₂RingHom, IsLocalization.Away.lift_eq]
    have h2 : locEvalHom (c₀ + q 1) hG (algebraMap (Polynomial L) (Localization.Away G_U) f) = f.eval (c₀ + q 1) :=
      IsLocalization.Away.lift_eq _ _ f
    rw [h2]
    change mvLaurentEvalHom q hq (Polynomial.eval₂ (mvLaurentConstHom (k := 2)) uExp f) =
      mvLaurentEval ![q 0] (AddMonoidAlgebra.single 0 (f.eval (c₀ + q 1)))
    rw [hev_poly f, mvLaurentEval_single]; simp
  · apply MonoidHom.ext; intro d
    change (mvLaurentLocEvalHom q hq hH)
        (ns_mvLaurent1LocPullTo2 G_U c₀ (AddMonoidAlgebra.single (Multiplicative.toAdd d) 1)) =
      mvLaurent1LocEvalHom (q 0) (hq 0) (c₀ + q 1) hG (AddMonoidAlgebra.single (Multiplicative.toAdd d) 1)
    dsimp only [ns_mvLaurent1LocPullTo2, mvLaurent1LocEvalHom, mvLaurentLocEvalHom]
    rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul, RingHom.comp_apply,
      AddMonoidAlgebra.mapRingHom_single, map_one]
    change IsLocalization.Away.lift _ _ (algebraMap (MvLaurent 2 L) _
        (AddMonoidAlgebra.single ![(Multiplicative.toAdd d) 0, 0] 1)) =
      mvLaurentEval ![q 0] (AddMonoidAlgebra.single (Multiplicative.toAdd d) 1)
    rw [IsLocalization.Away.lift_eq]
    change mvLaurentEval q (AddMonoidAlgebra.single ![(Multiplicative.toAdd d) 0, 0] 1) = _
    rw [mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_one]; simp

private lemma ns_rat2_shifted_laurent_chart_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n)
    (G_U : Polynomial L) (c₀ : L)
    (D : Set (Fin 2 → L))
    (hD_nz : ∀ q ∈ D, ∀ j : Fin 2, q j ≠ 0)
    (hD_valInv : ∀ q₀ ∈ D, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D)
    (hdom : IsTermwiseMonomialDom v
      (Polynomial.eval₂ (mvLaurentConstHom (k := 2))
        (AddMonoidAlgebra.single ![(0 : ℤ), 0] c₀ + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) G_U) D)
    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (q : Fin 2 → L) (hqD : q ∈ D) (hG : G_U.eval (c₀ + q 1) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) (hD_nz q hqD 0) hG) (ξ i) := by
  let H : MvLaurent 2 L := Polynomial.eval₂ (mvLaurentConstHom (k := 2))
    (AddMonoidAlgebra.single ![(0 : ℤ), 0] c₀ + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) G_U
  let W_H : Fin mw → Wn p n (Localization.Away H) := fun i =>
    wnMap p n (ns_mvLaurent1LocPullTo2 G_U c₀) (W i)
  have hmain := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes
    hn D hD_nz hD_valInv hdom W_H
  have hH_eval_eq : ∀ (q : Fin 2 → L) (hq : ∀ j : Fin 2, q j ≠ 0),
      mvLaurentEval q H = G_U.eval (c₀ + q 1) := fun q hq => by
    change mvLaurentEvalHom q hq H = _; dsimp only [H]; rw [Polynomial.hom_eval₂]
    have hcomp : (mvLaurentEvalHom q hq).comp (mvLaurentConstHom (k := 2)) = RingHom.id L := by
      apply RingHom.ext; intro c; change mvLaurentEval q (AddMonoidAlgebra.single 0 c) = c
      rw [mvLaurentEval_single]; simp
    have hu : mvLaurentEvalHom q hq (AddMonoidAlgebra.single ![(0 : ℤ), 0] c₀ + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) = c₀ + q 1 := by
      change mvLaurentEval q _ = _
      rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
    rw [hcomp, hu]; rfl
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
  constructor
  · rintro ⟨q, hqD, hsol⟩
    have hH_ne := mvLaurentEval_ne_zero_of_termwiseDom v hdom hqD (hD_nz q hqD)
    have hG_ne : G_U.eval (c₀ + q 1) ≠ 0 := by rwa [← hH_eval_eq q (hD_nz q hqD)]
    refine ⟨q, hqD, hG_ne, fun i => ?_⟩
    have heq : mvLaurentLocWnEval p (W_H i) (hD_nz q hqD) hH_ne =
        mvLaurent1LocWnEval p (W i) (hD_nz q hqD 0) hG_ne := by
      dsimp only [W_H, mvLaurentLocWnEval, mvLaurent1LocWnEval]
      rw [← wnMap_comp, ns_mvLaurentLocEvalHom_comp_pullTo2 G_U c₀ q (hD_nz q hqD) hH_ne hG_ne]
    rw [← heq]; exact hsol i
  · rintro ⟨q, hqD, hG_ne, hsol⟩
    have hH_ne := mvLaurentEval_ne_zero_of_termwiseDom v hdom hqD (hD_nz q hqD)
    refine ⟨q, hqD, fun i => ?_⟩
    have heq : mvLaurentLocWnEval p (W_H i) (hD_nz q hqD) hH_ne =
        mvLaurent1LocWnEval p (W i) (hD_nz q hqD 0) hG_ne := by
      dsimp only [W_H, mvLaurentLocWnEval, mvLaurent1LocWnEval]
      rw [← wnMap_comp, ns_mvLaurentLocEvalHom_comp_pullTo2 G_U c₀ q (hD_nz q hqD) hH_ne hG_ne]
    rw [heq]; exact hsol i

private lemma ns_rat1_fixed_u_laurent_chart_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n)
    (G_U : Polynomial L) {x_b : L} (hxb : G_U.eval x_b ≠ 0)
    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (s : L) (hs : s ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) hs hxb) (ξ i) := by
  let D : Set (Fin 1 → L) := { q : Fin 1 → L | q 0 ≠ 0 }
  have hD_nz : ∀ q ∈ D, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq
  have hD_valInv : ∀ q₀ ∈ D, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D := fun q₀ hq₀ q hball =>
    (ns_addVal_eq_of_ball v (hD_nz q₀ hq₀) hball 0).1
  let W_1 : Fin mw → Wn p n (Localization.Away (1 : MvLaurent 1 L)) := fun i =>
    wnMap p n ((algebraMap (MvLaurent 1 L) (Localization.Away (1 : MvLaurent 1 L))).comp
      (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom x_b hxb))) (W i)
  have hmain := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes
    hn D hD_nz hD_valInv (isTermwiseMonomialDom_one v D) W_1
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
  have hev_eq : ∀ (q : Fin 1 → L) (hqD : q ∈ D) (h1 : mvLaurentEval q (1 : MvLaurent 1 L) ≠ 0) (i : Fin mw),
      mvLaurentLocWnEval p (W_1 i) (hD_nz q hqD) h1 = mvLaurent1LocWnEval p (W i) hqD hxb := fun q hqD h1 i => by
    dsimp only [W_1, mvLaurentLocWnEval, mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [← wnMap_comp]
    have hq_eq : q = ![q 0] := by ext j; rw [Subsingleton.elim j 0]; rfl
    have hhom : (mvLaurentLocEvalHom q (hD_nz q hqD) h1).comp
        ((algebraMap (MvLaurent 1 L) (Localization.Away (1 : MvLaurent 1 L))).comp
          (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom x_b hxb))) =
        (mvLaurentEvalHom ![q 0] (fun j => by rw [Subsingleton.elim j 0]; exact hqD)).comp
          (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom x_b hxb)) := by
      apply RingHom.ext; intro F
      simp only [RingHom.comp_apply, mvLaurentLocEvalHom, IsLocalization.Away.lift_eq]
      change mvLaurentEval q _ = mvLaurentEval ![q 0] _; conv_lhs => rw [hq_eq]
    rw [hhom]
  constructor
  · rintro ⟨q, hqD, hsol⟩; exact ⟨q 0, hqD, fun i => by rw [← hev_eq q hqD _ i]; exact hsol i⟩
  · rintro ⟨s, hs, hsol⟩; exact ⟨![s], hs, fun i => by rw [hev_eq ![s] hs _ i]; exact hsol i⟩

/-- **Shifted-Ball Monomial Dominance via `E`-Splitting (`u_b ∈ L` pole-separated at radius `γ`):**
If `G_U ∈ L[U]` splits over `(E, vE)` and `u_b ∈ L` satisfies `∀ j, ι u_b - α j ≠ 0 ∧ addVal vE (ι u_b - α j) ≤ γ`,
then `G_U(u_b + W)` is `IsTermwiseMonomialDom v` on `{q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ γ < addVal v (q 1)}`! -/
private lemma ns_isTermwiseMonomialDom_shifted_poly_of_split_E
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    {r : ℕ} {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} {e : Fin r → ℕ}
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    {u_b : L} {γ : ℝ}
    (hsep : ∀ j : Fin r, algebraMap L E u_b - α j ≠ 0 ∧ addVal vE (algebraMap L E u_b - α j) ≤ γ) :
    IsTermwiseMonomialDom v
      (Polynomial.eval₂ (mvLaurentConstHom (k := 2))
        (AddMonoidAlgebra.single ![(0 : ℤ), 0] u_b + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) G_U)
      { q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ γ < addVal v (q 1) } := by
  classical
  let D : Set (Fin 2 → L) := { q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ γ < addVal v (q 1) }
  let P : Polynomial L := G_U.comp (Polynomial.C u_b + Polynomial.X)
  have hGu_ne : G_U.eval u_b ≠ 0 := by
    intro h0
    have hE0 : (G_U.map (algebraMap L E)).eval (algebraMap L E u_b) = 0 := by
      rw [Polynomial.eval_map_apply, h0, map_zero]
    rw [hG_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hE0
    have hne : aG * ∏ j : Fin r, ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E u_b) ≠ 0 := by
      apply mul_ne_zero haG; apply Finset.prod_ne_zero_iff.mpr; intro j _
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (hsep j).1
    exact hne hE0
  have hP0 : P.coeff 0 = G_U.eval u_b := by
    dsimp only [P]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
  -- Bound every coefficient `P.coeff m` over `E`: `HasValGe vE (ι (P.coeff m)) (addVal v (G_U.eval u_b) - m * γ)`!
  have hP_map : P.map (algebraMap L E) =
      Polynomial.C (algebraMap L E (G_U.eval u_b)) *
      ∏ j : Fin r, (1 + Polynomial.C (algebraMap L E u_b - α j)⁻¹ * Polynomial.X) ^ e j := by
    dsimp only [P]
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, hG_split]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    have hGu_E : algebraMap L E (G_U.eval u_b) = aG * ∏ j : Fin r, (algebraMap L E u_b - α j) ^ e j := by
      rw [← Polynomial.eval_map_apply, hG_split]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hGu_E, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        map_pow, ← mul_pow]
    congr 1; rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hsep j).1, map_one, one_mul]
    rw [map_sub]; ring
  have hprod_bound : ∀ (Q₁ Q₂ : Polynomial E),
      (∀ m : ℕ, HasValGe vE (Q₁.coeff m) (-(m : ℝ) * γ)) →
      (∀ m : ℕ, HasValGe vE (Q₂.coeff m) (-(m : ℝ) * γ)) →
      ∀ m : ℕ, HasValGe vE ((Q₁ * Q₂).coeff m) (-(m : ℝ) * γ) := fun Q₁ Q₂ h₁ h₂ m => by
    rw [Polynomial.coeff_mul]
    apply hasValGe_sum vE; intro x hx
    have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hm := CoupledAS.hasValGe_mul vE (h₁ x.1) (h₂ x.2)
    have heq : (-(x.1 : ℝ) * γ) + (-(x.2 : ℝ) * γ) = -(m : ℝ) * γ := by
      have hcast : ((x.1 : ℝ) + (x.2 : ℝ)) = (m : ℝ) := by exact_mod_cast hsum
      calc -(x.1 : ℝ) * γ + -(x.2 : ℝ) * γ = -((x.1 : ℝ) + (x.2 : ℝ)) * γ := by ring
        _ = -(m : ℝ) * γ := by rw [hcast]
    rwa [heq] at hm
  have h1_bound : ∀ m : ℕ, HasValGe vE ((1 : Polynomial E).coeff m) (-(m : ℝ) * γ) := fun m => by
    rw [Polynomial.coeff_one]; split_ifs with hm
    · subst hm; simp only [Nat.cast_zero, neg_zero, zero_mul]; exact Or.inr (by rw [addVal_one])
    · exact hasValGe_zero vE _
  have hfac_bound : ∀ j : Fin r, ∀ m : ℕ,
      HasValGe vE (((1 + Polynomial.C (algebraMap L E u_b - α j)⁻¹ * Polynomial.X) ^ e j).coeff m) (-(m : ℝ) * γ) := fun j => by
    have hlin : ∀ m : ℕ,
        HasValGe vE ((1 + Polynomial.C (algebraMap L E u_b - α j)⁻¹ * Polynomial.X).coeff m) (-(m : ℝ) * γ) := fun m => by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      cases m with
      | zero =>
        simp only [↓reduceIte, Nat.one_ne_zero, mul_zero, add_zero, Nat.cast_zero, neg_zero, zero_mul]
        exact Or.inr (by rw [addVal_one])
      | succ m =>
        cases m with
        | zero =>
          simp only [Nat.reduceEqDiff, ↓reduceIte, mul_one, zero_add, Nat.cast_one, neg_mul, one_mul]
          right; rw [BoundedASOverR1.addVal_inv vE (hsep j).1]; linarith [(hsep j).2]
        | succ m => simp [hasValGe_zero]
    induction e j with
    | zero => simpa using h1_bound
    | succ k ihk => rw [pow_succ]; exact hprod_bound _ _ ihk hlin
  have hP_prod_bound : ∀ (S : Finset (Fin r)) (m : ℕ),
      HasValGe vE ((∏ j ∈ S, (1 + Polynomial.C (algebraMap L E u_b - α j)⁻¹ * Polynomial.X) ^ e j).coeff m)
        (-(m : ℝ) * γ) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using h1_bound
    | insert a S ha ihS =>
      rw [Finset.prod_insert ha]; exact hprod_bound _ _ (hfac_bound a) ihS
  have hP_coeff_ge : ∀ m : ℕ, HasValGe v (P.coeff m) (addVal v (G_U.eval u_b) - (m : ℝ) * γ) := fun m => by
    rw [ns_hasValGe_iff_ext v vE hv_ext, ← Polynomial.coeff_map, hP_map, Polynomial.coeff_C_mul]
    have hGu_ge : HasValGe vE (algebraMap L E (G_U.eval u_b)) (addVal v (G_U.eval u_b)) :=
      Or.inr (le_of_eq (ns_addVal_ext v vE hv_ext (G_U.eval u_b)).symm)
    have hm := CoupledAS.hasValGe_mul vE hGu_ge (hP_prod_bound Finset.univ m)
    exact CoupledAS.hasValGe_mono vE (by ring_nf; rfl) hm
  -- Express `eval₂ _ (single ![0, 0] u_b + single ![0, 1] 1) G_U` as `single ![0, 0] (P.coeff 0) + ∑_{m ∈ P.support.erase 0} single ![0, m] (P.coeff m)`!
  have hrew : Polynomial.eval₂ (mvLaurentConstHom (k := 2))
      (AddMonoidAlgebra.single ![(0 : ℤ), 0] u_b + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) G_U =
      AddMonoidAlgebra.single ![(0 : ℤ), 0] (G_U.eval u_b) +
      ∑ m ∈ P.support.erase 0, AddMonoidAlgebra.single ![(0 : ℤ), (m : ℤ)] (P.coeff m) := by
    have hcomp : Polynomial.eval₂ (mvLaurentConstHom (k := 2))
        (AddMonoidAlgebra.single ![(0 : ℤ), 0] u_b + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) G_U =
        Polynomial.eval₂ (mvLaurentConstHom (k := 2)) (AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) P := by
      dsimp only [P]
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X]
      congr 2; change AddMonoidAlgebra.single ![(0 : ℤ), 0] u_b = AddMonoidAlgebra.single (0 : Fin 2 → ℤ) u_b
      congr 1; funext j; fin_cases j <;> rfl
    rw [hcomp, Polynomial.eval₂_eq_sum]; unfold Polynomial.sum
    have hpow_single : ∀ m : ℕ,
        (mvLaurentConstHom (k := 2)) (P.coeff m) * (AddMonoidAlgebra.single ![(0 : ℤ), 1] (1 : L)) ^ m =
        AddMonoidAlgebra.single ![(0 : ℤ), (m : ℤ)] (P.coeff m) := fun m => by
      have hp : (AddMonoidAlgebra.single ![(0 : ℤ), 1] (1 : L) : MvLaurent 2 L) ^ m =
          AddMonoidAlgebra.single ![(0 : ℤ), (m : ℤ)] 1 := by
        rw [AddMonoidAlgebra.single_pow, one_pow]; congr 1
        funext j; fin_cases j <;> simp
      rw [hp]; change AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (P.coeff m) * _ = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [Finset.sum_congr rfl fun m _ => hpow_single m]
    have h0_mem : 0 ∈ P.support := Polynomial.mem_support_iff.mpr (by rw [hP0]; exact hGu_ne)
    rw [← Finset.add_sum_erase _ _ h0_mem, hP0, Nat.cast_zero]
  rw [hrew]
  refine isTermwiseMonomialDom_single_add_sum v (P.support.erase 0) (G_U.eval u_b) hGu_ne ![(0 : ℤ), 0]
    (fun m => P.coeff m) (fun m => ![(0 : ℤ), (m : ℤ)]) D fun q hq m hm => ?_
  have hm_ne : P.coeff m ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hm))
  right
  unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast, zero_mul, zero_add, add_zero]
  have hge := (hP_coeff_ge m).resolve_left hm_ne
  nlinarith [hq.2.2]

/-- **Open-Annulus `R`-Rigidity over `(E, vE)` (`ZERO` bad balls outside `V_poly`!):**
Given `R_c : Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))` and `j₀ : Fin r`,
there exists a FINITE set `V_poly : Finset ℝ` of Newton-polygon tie radii such that for EVERY
`(s₀, u₀)` with `poleRadius_E(u₀) = addVal vE (ι u₀ - α j₀) ∉ V_poly` and
`R_c(S, u₀) ∈ mvLaurentBallSubring v ![addVal v s₀]`:
1. `R_c(s₀, u₀) ∈ W_n(𝒪_L)`, AND
2. `R_c(s₀, u) ≡_{℘_n} R_c(s₀, u₀)` for EVERY `u ∈ B°_L(u₀, poleRadius_E(u₀))`! -/
private lemma rat2_annulus_R_const_Wn_E
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {r n : ℕ} (hr : 1 ≤ r)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (R_c : Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)))
    (j₀ : Fin r) :
    ∃ V_poly : Finset ℝ,
      ∀ (s₀ u₀ : L) (hs₀ : s₀ ≠ 0) (hu₀ : G_U.eval u₀ ≠ 0),
        addVal vE (algebraMap L E u₀ - α j₀) = poleRadius (L := L) vE hr α u₀ →
        poleRadius (L := L) vE hr α u₀ ∉ V_poly →
        (∀ i : Fin n, AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀) (R_c.coeff i) ∈
            mvLaurentBallSubring v ![addVal v s₀]) →
        (∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0) ∧
        (∀ (u : L), HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
            ∀ (hu : G_U.eval u ≠ 0),
          WnEq p n (mvLaurent1LocWnEval p R_c hs₀ hu) (mvLaurent1LocWnEval p R_c hs₀ hu₀)) := by
  classical
  have hsurj : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      ∃ (f : Polynomial L) (k : ℕ),
        (R_c.coeff i).coeff d =
          IsLocalization.mk' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U) := fun i d => by
    obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hf⟩ := IsLocalization.surj (Submonoid.powers G_U) ((R_c.coeff i).coeff d)
    exact ⟨f, k, IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hf)⟩
  choose f_num d_exp hf_mk using hsurj
  have hsingle : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      ∃ V_f : Finset ℝ,
        ∀ (u₀ u : L) (hu₀ : G_U.eval u₀ ≠ 0) (hu : G_U.eval u ≠ 0),
          addVal vE (algebraMap L E u₀ - α j₀) = poleRadius (L := L) vE hr α u₀ →
          poleRadius (L := L) vE hr α u₀ ∉ V_f →
          HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) = 0 ∧ locEvalHom u hu ((R_c.coeff i).coeff d) = 0) ∨
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) ≠ 0 ∧
            HasValGt v (locEvalHom u hu ((R_c.coeff i).coeff d) /
                        locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) - 1) 0) := fun i d => by
    let f : Polynomial L := f_num i d
    let k : ℕ := d_exp i d
    let P : Polynomial E := (f.map (algebraMap L E)).comp (Polynomial.C (α j₀) + Polynomial.X)
    let V_f : Finset ℝ :=
      ((P.support ×ˢ P.support).filter fun mm => mm.1 ≠ mm.2).image fun mm =>
        (addVal vE (P.coeff mm.1) - addVal vE (P.coeff mm.2)) / ((mm.2 : ℝ) - (mm.1 : ℝ))
    refine ⟨V_f, fun u₀ u hu₀ hu hrad hnotV hub => ?_⟩
    by_cases hP0 : P = 0
    · left
      have hev0 : ∀ x : L, f.eval x = 0 := fun x => by
        apply (algebraMap L E).injective
        rw [map_zero, ← Polynomial.eval_map_apply]
        have hx : algebraMap L E x = α j₀ + (algebraMap L E x - α j₀) := by ring
        rw [hx]
        have hc : (f.map (algebraMap L E)).eval (α j₀ + (algebraMap L E x - α j₀)) =
            P.eval (algebraMap L E x - α j₀) := by dsimp only [P]; rw [Polynomial.eval_comp]; simp
        rw [hc, hP0, Polynomial.eval_zero]
      have hloc0 : ∀ (x : L) (hx : G_U.eval x ≠ 0), locEvalHom x hx ((R_c.coeff i).coeff d) = 0 := fun x hx => by
        rw [hf_mk i d]
        have hspec := congrArg (locEvalHom x hx)
          (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
        rw [map_mul] at hspec
        have halg : ∀ g : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval x :=
          fun g => IsLocalization.Away.lift_eq _ _ g
        rw [halg, halg, Polynomial.eval_pow, hev0 x] at hspec
        exact (mul_eq_zero.mp hspec).resolve_left (pow_ne_zero k hx)
      exact ⟨hloc0 u₀ hu₀, hloc0 u hu⟩
    · right
      have hu0E_ne : (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) ≠ 0 := by
        rw [Polynomial.eval_map_apply]; exact fun h0 => hu₀ ((algebraMap L E).injective (by simpa using h0))
      have hu0_ne_α : ∀ j : Fin r, algebraMap L E u₀ - α j ≠ 0 := fun j h0 => by
        apply hu0E_ne; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E u₀) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
          exact zero_pow (Nat.ne_of_gt (he_pos j))
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
      let ρ₀ : ℝ := poleRadius (L := L) vE hr α u₀
      let t₀ : E := algebraMap L E u₀ - α j₀
      let δ : E := algebraMap L E u - algebraMap L E u₀
      have ht0_ne : t₀ ≠ 0 := hu0_ne_α j₀
      have ht0_val : addVal vE t₀ = ρ₀ := hrad
      have hδ_gt : HasValGt vE δ ρ₀ := by
        dsimp only [δ]; rw [← map_sub]; exact (ns_hasValGt_iff_ext v vE hv_ext).mp hub
      obtain ⟨m₀, hm₀_mem, hm₀_le⟩ := Finset.exists_min_image P.support
        (fun m => addVal vE (P.coeff m) + (m : ℝ) * ρ₀) (Polynomial.support_nonempty.mpr hP0)
      have hm₀_strict : ∀ m ∈ P.support, m ≠ m₀ →
          addVal vE (P.coeff m₀) + (m₀ : ℝ) * ρ₀ < addVal vE (P.coeff m) + (m : ℝ) * ρ₀ := fun m hm hne => by
        apply lt_of_le_of_ne (hm₀_le m hm)
        intro heq; apply hnotV
        refine Finset.mem_image.mpr ⟨(m₀, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₀_mem, hm⟩, hne.symm⟩, ?_⟩
        have hdiff_ne : ((m : ℝ) - (m₀ : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        exact (div_eq_iff hdiff_ne).mpr (by linarith)
      let v₀ : ℝ := addVal vE (P.coeff m₀) + (m₀ : ℝ) * ρ₀
      have hlead_ne : P.coeff m₀ * t₀ ^ m₀ ≠ 0 :=
        mul_ne_zero (Polynomial.mem_support_iff.mp hm₀_mem) (pow_ne_zero m₀ ht0_ne)
      have hlead_val : addVal vE (P.coeff m₀ * t₀ ^ m₀) = v₀ := by
        rw [addVal_mul vE (Polynomial.mem_support_iff.mp hm₀_mem) (pow_ne_zero m₀ ht0_ne),
            addVal_pow vE ht0_ne m₀, ht0_val]
      have hP_eval0 : P.eval t₀ ≠ 0 ∧ addVal vE (P.eval t₀) = v₀ := by
        rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
        rw [← Finset.add_sum_erase _ _ hm₀_mem]
        have htail_gt : HasValGt vE (∑ m ∈ P.support.erase m₀, P.coeff m * t₀ ^ m) v₀ := by
          apply hasValGt_sum vE; intro m hm
          have hm_mem := Finset.mem_of_mem_erase hm
          have hne_c : P.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm_mem
          right; rw [addVal_mul vE hne_c (pow_ne_zero m ht0_ne), addVal_pow vE ht0_ne m, ht0_val]
          exact hm₀_strict m hm_mem (Finset.ne_of_mem_erase hm)
        have hadd := addVal_add_eq_of_hasValGt vE hlead_ne (by rwa [hlead_val])
        exact ⟨hadd.1, hadd.2.trans hlead_val⟩
      have hP_diff : HasValGt vE (P.eval (t₀ + δ) - P.eval t₀) v₀ := by
        rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]; unfold Polynomial.sum
        rw [← Finset.sum_sub_distrib]
        apply hasValGt_sum vE; intro m hm
        have hne_c : P.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
        have hrew : P.coeff m * (t₀ + δ) ^ m - P.coeff m * t₀ ^ m =
            (P.coeff m * t₀ ^ m) * ((1 + t₀⁻¹ * δ) ^ m - 1) := by
          have h1 : t₀ + δ = t₀ * (1 + t₀⁻¹ * δ) := by field_simp [ht0_ne]
          rw [h1, mul_pow]; ring
        rw [hrew]
        have hterm_ge : HasValGe vE (P.coeff m * t₀ ^ m) v₀ := by
          right; rw [addVal_mul vE hne_c (pow_ne_zero m ht0_ne), addVal_pow vE ht0_ne m, ht0_val]
          exact hm₀_le m hm
        have hrat_gt : HasValGt vE (t₀⁻¹ * δ) 0 := by
          have hm1 := hasValGt_mul_of_ge_gt vE
            (Or.inr (le_of_eq (by rw [BoundedASOverR1.addVal_inv vE ht0_ne, ht0_val])) : HasValGe vE t₀⁻¹ (-ρ₀)) hδ_gt
          rwa [neg_add_cancel] at hm1
        have hm2 := hasValGt_mul_of_ge_gt vE hterm_ge (ns_pow_one_add_sub_one_hasValGt_zero vE hrat_gt m)
        rwa [add_zero] at hm2
      have hf_eq0 : algebraMap L E (f.eval u₀) = P.eval t₀ := by
        rw [← Polynomial.eval_map_apply]; dsimp only [P, t₀]; rw [Polynomial.eval_comp]; simp
      have hf_eq1 : algebraMap L E (f.eval u) = P.eval (t₀ + δ) := by
        rw [← Polynomial.eval_map_apply]; dsimp only [P, t₀, δ]; rw [Polynomial.eval_comp]; simp
      have hf_u0_ne : f.eval u₀ ≠ 0 := fun h0 => hP_eval0.1 (by rw [← hf_eq0, h0, map_zero])
      have hf_ratio : HasValGt v (f.eval u / f.eval u₀ - 1) 0 := by
        rw [ns_hasValGt_iff_ext v vE hv_ext, map_sub, map_div₀, map_one, hf_eq0, hf_eq1]
        have hrew : P.eval (t₀ + δ) / P.eval t₀ - 1 = (P.eval t₀)⁻¹ * (P.eval (t₀ + δ) - P.eval t₀) := by
          field_simp [hP_eval0.1]
        rw [hrew]
        have hinv_ge : HasValGe vE (P.eval t₀)⁻¹ (-v₀) := by
          right; rw [BoundedASOverR1.addVal_inv vE hP_eval0.1, hP_eval0.2]
        have hm := hasValGt_mul_of_ge_gt vE hinv_ge hP_diff
        rwa [neg_add_cancel] at hm
      have hG_ratio : HasValGt v (G_U.eval u / G_U.eval u₀ - 1) 0 := by
        rw [ns_hasValGt_iff_ext v vE hv_ext, map_sub, map_div₀, map_one,
            ← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply]
        have h1 : (G_U.map (algebraMap L E)).eval (algebraMap L E u) /
            (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) =
            ∏ j : Fin r, (1 + (algebraMap L E u₀ - α j)⁻¹ * δ) ^ e j := by
          rw [hG_split]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
          rw [mul_div_mul_left _ _ haG, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← div_pow]; congr 1; dsimp only [δ]; field_simp [hu0_ne_α j]; ring
        rw [h1]
        have hfac : ∀ j : Fin r, HasValGt vE ((1 + (algebraMap L E u₀ - α j)⁻¹ * δ) ^ e j - 1) 0 := fun j => by
          apply ns_pow_one_add_sub_one_hasValGt_zero vE
          have hinv_ge : HasValGe vE (algebraMap L E u₀ - α j)⁻¹ (-ρ₀) := by
            right; rw [BoundedASOverR1.addVal_inv vE (hu0_ne_α j)]
            linarith [le_poleRadius (L := L) vE hr α u₀ j]
          have hm := hasValGt_mul_of_ge_gt vE hinv_ge hδ_gt; rwa [neg_add_cancel] at hm
        have hprod := ns_prod_one_add_sub_one_hasValGt_zero vE Finset.univ
          (fun j : Fin r => (1 + (algebraMap L E u₀ - α j)⁻¹ * δ) ^ e j - 1) (fun j _ => hfac j)
        simpa only [add_sub_cancel] using hprod
      have hGk_ratio : HasValGt v ((G_U.eval u₀ / G_U.eval u) ^ k - 1) 0 := by
        have hrew : (G_U.eval u₀ / G_U.eval u) ^ k = (1 + (G_U.eval u / G_U.eval u₀ - 1)) ^ (-(k : ℤ)) := by
          rw [show 1 + (G_U.eval u / G_U.eval u₀ - 1) = G_U.eval u / G_U.eval u₀ by ring,
              zpow_neg, zpow_natCast, ← inv_pow, inv_div]
        rw [hrew]; exact ns_zpow_one_add_sub_one_hasValGt_zero v hG_ratio (-(k : ℤ))
      have hmk_eval : ∀ (x : L) (hx : G_U.eval x ≠ 0),
          locEvalHom x hx ((R_c.coeff i).coeff d) = f.eval x / (G_U.eval x ^ k) := fun x hx => by
        rw [hf_mk i d]
        have hspec := congrArg (locEvalHom x hx)
          (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
        rw [map_mul] at hspec
        have halg : ∀ g : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval x :=
          fun g => IsLocalization.Away.lift_eq _ _ g
        rw [halg, halg, Polynomial.eval_pow] at hspec
        have hGpow_ne : G_U.eval x ^ k ≠ 0 := pow_ne_zero k hx
        apply mul_left_cancel₀ hGpow_ne; rw [hspec]; field_simp [hGpow_ne]
      rw [hmk_eval u₀ hu₀, hmk_eval u hu]
      refine ⟨div_ne_zero hf_u0_ne (pow_ne_zero k hu₀), ?_⟩
      set z₁ := f.eval u / f.eval u₀ - 1
      set z₂ := (G_U.eval u₀ / G_U.eval u) ^ k - 1
      have hdiv_eq : (f.eval u / G_U.eval u ^ k) / (f.eval u₀ / G_U.eval u₀ ^ k) - 1 = z₁ + z₂ + z₁ * z₂ := by
        dsimp only [z₁, z₂]; rw [div_pow]; field_simp [hf_u0_ne, pow_ne_zero k hu₀, pow_ne_zero k hu]; ring
      rw [hdiv_eq]
      apply hasValGt_add v (hasValGt_add v hf_ratio hGk_ratio)
      have hm := hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hf_ratio) hGk_ratio
      rwa [zero_add] at hm
  choose V_of hV_of using hsingle
  let V_poly : Finset ℝ := (Finset.univ : Finset (Fin n)).biUnion fun i =>
    (R_c.coeff i).coeff.support.biUnion fun d => V_of i d
  refine ⟨V_poly, fun s₀ u₀ hs₀ hu₀ hrad hnotV hball => ?_⟩
  have hterm_ge : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      HasValGe v (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0)) 0 := fun i d => by
    have hb := hball i d; rw [AddMonoidAlgebra.coeff_mapRingHom] at hb
    have hdot : mvLaurentDotR d ![addVal v s₀] = (d 0 : ℝ) * addVal v s₀ := by
      unfold mvLaurentDotR; rw [Fin.sum_univ_one]; simp
    rw [hdot] at hb
    have hm := CoupledAS.hasValGe_mul v hb
      (Or.inr (le_of_eq (addVal_zpow v hs₀ (d 0)).symm) : HasValGe v (s₀ ^ (d 0)) ((d 0 : ℝ) * addVal v s₀))
    rwa [neg_add_cancel] at hm
  have hev_sum : ∀ (u : L) (hu : G_U.eval u ≠ 0) (i : Fin n),
      (mvLaurent1LocWnEval p R_c hs₀ hu).coeff i =
      (R_c.coeff i).coeff.support.sum fun d => locEvalHom u hu ((R_c.coeff i).coeff d) * s₀ ^ (d 0) := fun u hu i => by
    dsimp only [mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [coeff_wnMap]
    change mvLaurentEval ![s₀] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) (R_c.coeff i)) = _
    unfold mvLaurentEval Finsupp.sum
    have hsub : (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) (R_c.coeff i)).coeff.support ⊆
        (R_c.coeff i).coeff.support := fun d hd => by
      have hne := Finsupp.mem_support_iff.mp hd; rw [AddMonoidAlgebra.coeff_mapRingHom] at hne
      exact Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero])
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only; rw [AddMonoidAlgebra.coeff_mapRingHom, Fin.prod_univ_one]; simp
    · intro d _ hd_not; dsimp only; rw [Finsupp.notMem_support_iff.mp hd_not, zero_mul]
  have hR0_ge : ∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0 := fun i => by
    rw [hev_sum u₀ hu₀ i]; exact hasValGe_sum v _ _ _ fun d _ => hterm_ge i d
  refine ⟨hR0_ge, fun u hub hu => ?_⟩
  have hdiff_gt : ∀ i : Fin n,
      HasValGt v ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i -
                  (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0 := fun i => by
    rw [hev_sum u hu i, hev_sum u₀ hu₀ i, ← Finset.sum_sub_distrib]
    apply hasValGt_sum v; intro d hd
    have hnot_d : poleRadius (L := L) vE hr α u₀ ∉ V_of i d := fun hmem =>
      hnotV (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨d, hd, hmem⟩⟩)
    rcases hV_of i d u₀ u hu₀ hu hrad hnot_d hub with ⟨h0, h1⟩ | ⟨hne0, hratio⟩
    · rw [h0, h1, zero_mul, sub_self]; exact hasValGt_zero v 0
    · have hrew : locEvalHom u hu ((R_c.coeff i).coeff d) * s₀ ^ (d 0) -
          locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0) =
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0)) *
          (locEvalHom u hu ((R_c.coeff i).coeff d) / locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) - 1) := by
        field_simp [hne0]
      rw [hrew]; have hm := hasValGt_mul_of_ge_gt v (hterm_ge i d) hratio; rwa [zero_add] at hm
  have hRu_ge : ∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i) 0 := fun i => by
    have hrew : (mvLaurent1LocWnEval p R_c hs₀ hu).coeff i =
        (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i +
        ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i - (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) := by ring
    rw [hrew]; exact CoupledAS.hasValGe_add v (hR0_ge i) (hasValGt_imp_hasValGe v (hdiff_gt i))
  exact inWnWP_of_val_lt_one p v hHensel n _ (wn_sub_val_lt_one_of_O_L_diff_mL v p hRu_ge hR0_ge hdiff_gt)

/-- **Critical-Sphere `R`-Rigidity over `(E, vE)`:**
For ANY `R_c : Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))` and any critical sphere
`(j₀, π_v)` (`π_v ∈ Eˣ`), there exists a FINITE set `Bad_poly : Finset E` such that for EVERY `(s₀, u₀)`
on the sphere avoiding `Bad_poly` where `R_c(S, u₀) ∈ mvLaurentBallSubring v ![addVal v s₀]`:
1. `R_c(s₀, u₀) ∈ W_n(𝒪_L)`, AND
2. `R_c(s₀, u) ≡_{℘_n} R_c(s₀, u₀)` for EVERY `u ∈ B°_L(u₀, poleRadius_E(u₀))`! -/
private lemma rat2_vertex_sphere_R_const_and_bad_balls_E
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {r n : ℕ} (hr : 1 ≤ r)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (R_c : Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)))
    (j₀ : Fin r) (π_v : E) (hπv_ne : π_v ≠ 0) :
    ∃ Bad_poly : Finset E,
      ∀ (s₀ u₀ : L) (hs₀ : s₀ ≠ 0) (hu₀ : G_U.eval u₀ ≠ 0),
        addVal vE (algebraMap L E u₀ - α j₀) = poleRadius (L := L) vE hr α u₀ →
        addVal vE (algebraMap L E u₀ - α j₀) = addVal vE π_v →
        (∀ b ∈ Bad_poly, ¬ HasValGt vE ((algebraMap L E u₀ - α j₀) / π_v - b) 0) →
        (∀ i : Fin n, AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀) (R_c.coeff i) ∈
            mvLaurentBallSubring v ![addVal v s₀]) →
        (∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0) ∧
        (∀ (u : L), HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
            ∀ (hu : G_U.eval u ≠ 0),
          WnEq p n (mvLaurent1LocWnEval p R_c hs₀ hu) (mvLaurent1LocWnEval p R_c hs₀ hu₀)) := by
  classical
  have hsurj : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      ∃ (f : Polynomial L) (k : ℕ),
        (R_c.coeff i).coeff d =
          IsLocalization.mk' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U) := fun i d => by
    obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hf⟩ := IsLocalization.surj (Submonoid.powers G_U) ((R_c.coeff i).coeff d)
    exact ⟨f, k, IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hf)⟩
  choose f_num d_exp hf_mk using hsurj
  have hbad_single : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      ∃ Bad_f : Finset E,
        ∀ (u₀ u : L) (hu₀ : G_U.eval u₀ ≠ 0) (hu : G_U.eval u ≠ 0),
          addVal vE (algebraMap L E u₀ - α j₀) = poleRadius (L := L) vE hr α u₀ →
          addVal vE (algebraMap L E u₀ - α j₀) = addVal vE π_v →
          HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
          (∀ b ∈ Bad_f, ¬ HasValGt vE ((algebraMap L E u₀ - α j₀) / π_v - b) 0) →
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) = 0 ∧ locEvalHom u hu ((R_c.coeff i).coeff d) = 0) ∨
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) ≠ 0 ∧
            HasValGt v (locEvalHom u hu ((R_c.coeff i).coeff d) /
                        locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) - 1) 0) := fun i d => by
    let f : Polynomial L := f_num i d
    let k : ℕ := d_exp i d
    let f_shift : Polynomial E := (f.map (algebraMap L E)).comp (Polynomial.C (α j₀) + Polynomial.C π_v * Polynomial.X)
    by_cases hfs0 : f_shift = 0
    · refine ⟨∅, fun u₀ u hu₀ hu _ _ _ _ => Or.inl ?_⟩
      have hev0 : ∀ x : L, f.eval x = 0 := fun x => by
        apply (algebraMap L E).injective; rw [map_zero, ← Polynomial.eval_map_apply]
        have hx : algebraMap L E x = α j₀ + π_v * ((algebraMap L E x - α j₀) / π_v) := by field_simp [hπv_ne]; ring
        rw [hx]
        have hc : (f.map (algebraMap L E)).eval (α j₀ + π_v * ((algebraMap L E x - α j₀) / π_v)) =
            f_shift.eval ((algebraMap L E x - α j₀) / π_v) := by dsimp only [f_shift]; rw [Polynomial.eval_comp]; simp
        rw [hc, hfs0, Polynomial.eval_zero]
      have hloc0 : ∀ (x : L) (hx : G_U.eval x ≠ 0), locEvalHom x hx ((R_c.coeff i).coeff d) = 0 := fun x hx => by
        rw [hf_mk i d]
        have hspec := congrArg (locEvalHom x hx)
          (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
        rw [map_mul] at hspec
        have halg : ∀ g : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval x :=
          fun g => IsLocalization.Away.lift_eq _ _ g
        rw [halg, halg, Polynomial.eval_pow, hev0 x] at hspec
        exact (mul_eq_zero.mp hspec).resolve_left (pow_ne_zero k hx)
      exact ⟨hloc0 u₀ hu₀, hloc0 u hu⟩
    · obtain ⟨m_min, hm_min_mem, hm_min_le⟩ :=
        Finset.exists_min_image f_shift.support (fun m => addVal vE (f_shift.coeff m))
          (Polynomial.support_nonempty.mpr hfs0)
      let c_min : E := f_shift.coeff m_min
      have hc_min_ne : c_min ≠ 0 := Polynomial.mem_support_iff.mp hm_min_mem
      let N : Polynomial E := Polynomial.C c_min⁻¹ * f_shift
      have hN_int : ∀ m : ℕ, HasValGe vE (N.coeff m) 0 := fun m => by
        dsimp only [N]; rw [Polynomial.coeff_C_mul]
        by_cases h0 : f_shift.coeff m = 0
        · rw [h0, mul_zero]; exact hasValGe_zero vE 0
        · right; rw [addVal_mul vE (inv_ne_zero hc_min_ne) h0, BoundedASOverR1.addVal_inv vE hc_min_ne]
          linarith [hm_min_le m (Polynomial.mem_support_iff.mpr h0)]
      have hN_unit : ∃ m : ℕ, N.coeff m ≠ 0 ∧ addVal vE (N.coeff m) = 0 :=
        ⟨m_min, by dsimp only [N]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc_min_ne]; exact one_ne_zero,
                by dsimp only [N]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc_min_ne, addVal_one]⟩
      obtain ⟨Bad_f, hBad_f⟩ := ns_exists_finite_bad_balls_of_gauss_unit vE N hN_int hN_unit
      refine ⟨Bad_f, fun u₀ u hu₀ hu hrad hval hub hnot_bad => Or.inr ?_⟩
      let t₀ : E := (algebraMap L E u₀ - α j₀) / π_v
      let δ_t : E := (algebraMap L E u - algebraMap L E u₀) / π_v
      have hu0E_ne : (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) ≠ 0 := by
        rw [Polynomial.eval_map_apply]; exact fun h0 => hu₀ ((algebraMap L E).injective (by simpa using h0))
      have hu0_ne_α : ∀ j : Fin r, algebraMap L E u₀ - α j ≠ 0 := fun j h0 => by
        apply hu0E_ne; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E u₀) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
          exact zero_pow (Nat.ne_of_gt (he_pos j))
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
      have ht0_ge : HasValGe vE t₀ 0 := by
        dsimp only [t₀]; right
        rw [div_eq_mul_inv, addVal_mul vE (hu0_ne_α j₀) (inv_ne_zero hπv_ne), BoundedASOverR1.addVal_inv vE hπv_ne]; linarith
      have hδE_gt : HasValGt vE (algebraMap L E u - algebraMap L E u₀) (poleRadius (L := L) vE hr α u₀) := by
        rw [← map_sub]; exact (ns_hasValGt_iff_ext v vE hv_ext).mp hub
      have hδt_gt : HasValGt vE δ_t 0 := by
        dsimp only [δ_t]; rw [div_eq_mul_inv]
        have h1 : HasValGt vE (algebraMap L E u - algebraMap L E u₀) (addVal vE π_v) := by rwa [← hval, hrad]
        have hm := hasValGt_mul_of_gt_ge vE h1 (Or.inr le_rfl : HasValGe vE π_v⁻¹ (addVal vE π_v⁻¹))
        rwa [BoundedASOverR1.addVal_inv vE hπv_ne, add_neg_cancel] at hm
      have hNt0_not_gt : ¬ HasValGt vE (N.eval t₀) 0 := fun hgt => by
        obtain ⟨b, hb_mem, hb_gt⟩ := hBad_f t₀ ht0_ge hgt; exact hnot_bad b hb_mem hb_gt
      have hNt0_ne : N.eval t₀ ≠ 0 := fun h0 => hNt0_not_gt (Or.inl h0)
      have hNt0_val : addVal vE (N.eval t₀) = 0 := le_antisymm
        (not_lt.mp fun hgt => hNt0_not_gt (Or.inr hgt)) ((ns_poly_eval_hasValGe_zero vE N hN_int ht0_ge).resolve_left hNt0_ne)
      have hN_diff := ns_poly_eval_add_sub_hasValGt_zero vE N hN_int ht0_ge hδt_gt
      have hf_eq0 : algebraMap L E (f.eval u₀) = c_min * N.eval t₀ := by
        rw [← Polynomial.eval_map_apply]
        have hu0_eq : algebraMap L E u₀ = α j₀ + π_v * t₀ := by dsimp only [t₀]; field_simp [hπv_ne]; ring
        have hc : (f.map (algebraMap L E)).eval (algebraMap L E u₀) = f_shift.eval t₀ := by
          dsimp only [f_shift]; rw [Polynomial.eval_comp]; simp [hu0_eq]
        rw [hc]; dsimp only [N]; rw [Polynomial.eval_mul, Polynomial.eval_C]; field_simp [hc_min_ne]
      have hf_eq1 : algebraMap L E (f.eval u) = c_min * N.eval (t₀ + δ_t) := by
        rw [← Polynomial.eval_map_apply]
        have hu_eq : algebraMap L E u = α j₀ + π_v * (t₀ + δ_t) := by dsimp only [t₀, δ_t]; field_simp [hπv_ne]; ring
        have hc : (f.map (algebraMap L E)).eval (algebraMap L E u) = f_shift.eval (t₀ + δ_t) := by
          dsimp only [f_shift]; rw [Polynomial.eval_comp]; simp [hu_eq]
        rw [hc]; dsimp only [N]; rw [Polynomial.eval_mul, Polynomial.eval_C]; field_simp [hc_min_ne]
      have hf_u0_ne : f.eval u₀ ≠ 0 := fun h0 =>
        mul_ne_zero hc_min_ne hNt0_ne (by rw [← hf_eq0, h0, map_zero])
      have hf_ratio : HasValGt v (f.eval u / f.eval u₀ - 1) 0 := by
        rw [ns_hasValGt_iff_ext v vE hv_ext, map_sub, map_div₀, map_one, hf_eq0, hf_eq1]
        have hrew : (c_min * N.eval (t₀ + δ_t)) / (c_min * N.eval t₀) - 1 =
            (N.eval t₀)⁻¹ * (N.eval (t₀ + δ_t) - N.eval t₀) := by field_simp [hc_min_ne, hNt0_ne]
        rw [hrew]
        have hinv_ge : HasValGe vE (N.eval t₀)⁻¹ 0 := by right; rw [BoundedASOverR1.addVal_inv vE hNt0_ne, hNt0_val, neg_zero]
        have hm := hasValGt_mul_of_ge_gt vE hinv_ge hN_diff; rwa [zero_add] at hm
      have hG_ratio : HasValGt v (G_U.eval u / G_U.eval u₀ - 1) 0 := by
        rw [ns_hasValGt_iff_ext v vE hv_ext, map_sub, map_div₀, map_one,
            ← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply]
        have h1 : (G_U.map (algebraMap L E)).eval (algebraMap L E u) /
            (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) =
            ∏ j : Fin r, (1 + (algebraMap L E u₀ - α j)⁻¹ * (algebraMap L E u - algebraMap L E u₀)) ^ e j := by
          rw [hG_split]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
          rw [mul_div_mul_left _ _ haG, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← div_pow]; congr 1; field_simp [hu0_ne_α j]; ring
        rw [h1]
        have hfac : ∀ j : Fin r,
            HasValGt vE ((1 + (algebraMap L E u₀ - α j)⁻¹ * (algebraMap L E u - algebraMap L E u₀)) ^ e j - 1) 0 := fun j => by
          apply ns_pow_one_add_sub_one_hasValGt_zero vE
          have hinv_ge : HasValGe vE (algebraMap L E u₀ - α j)⁻¹ (-poleRadius (L := L) vE hr α u₀) := by
            right; rw [BoundedASOverR1.addVal_inv vE (hu0_ne_α j)]; linarith [le_poleRadius (L := L) vE hr α u₀ j]
          have hm := hasValGt_mul_of_ge_gt vE hinv_ge hδE_gt; rwa [neg_add_cancel] at hm
        have hprod := ns_prod_one_add_sub_one_hasValGt_zero vE Finset.univ
          (fun j : Fin r => (1 + (algebraMap L E u₀ - α j)⁻¹ * (algebraMap L E u - algebraMap L E u₀)) ^ e j - 1)
          (fun j _ => hfac j)
        simpa only [add_sub_cancel] using hprod
      have hGk_ratio : HasValGt v ((G_U.eval u₀ / G_U.eval u) ^ k - 1) 0 := by
        have hrew : (G_U.eval u₀ / G_U.eval u) ^ k = (1 + (G_U.eval u / G_U.eval u₀ - 1)) ^ (-(k : ℤ)) := by
          rw [show 1 + (G_U.eval u / G_U.eval u₀ - 1) = G_U.eval u / G_U.eval u₀ by ring,
              zpow_neg, zpow_natCast, ← inv_pow, inv_div]
        rw [hrew]; exact ns_zpow_one_add_sub_one_hasValGt_zero v hG_ratio (-(k : ℤ))
      have hmk_eval : ∀ (x : L) (hx : G_U.eval x ≠ 0),
          locEvalHom x hx ((R_c.coeff i).coeff d) = f.eval x / (G_U.eval x ^ k) := fun x hx => by
        rw [hf_mk i d]
        have hspec := congrArg (locEvalHom x hx)
          (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
        rw [map_mul] at hspec
        have halg : ∀ g : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval x :=
          fun g => IsLocalization.Away.lift_eq _ _ g
        rw [halg, halg, Polynomial.eval_pow] at hspec
        have hGpow_ne : G_U.eval x ^ k ≠ 0 := pow_ne_zero k hx
        apply mul_left_cancel₀ hGpow_ne; rw [hspec]; field_simp [hGpow_ne]
      rw [hmk_eval u₀ hu₀, hmk_eval u hu]
      refine ⟨div_ne_zero hf_u0_ne (pow_ne_zero k hu₀), ?_⟩
      set z₁ := f.eval u / f.eval u₀ - 1
      set z₂ := (G_U.eval u₀ / G_U.eval u) ^ k - 1
      have hdiv_eq : (f.eval u / G_U.eval u ^ k) / (f.eval u₀ / G_U.eval u₀ ^ k) - 1 = z₁ + z₂ + z₁ * z₂ := by
        dsimp only [z₁, z₂]; rw [div_pow]; field_simp [hf_u0_ne, pow_ne_zero k hu₀, pow_ne_zero k hu]; ring
      rw [hdiv_eq]
      apply hasValGt_add v (hasValGt_add v hf_ratio hGk_ratio)
      have hm := hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hf_ratio) hGk_ratio
      rwa [zero_add] at hm
  choose Bad_of hBad_of using hbad_single
  let Bad_poly : Finset E := (Finset.univ : Finset (Fin n)).biUnion fun i =>
    (R_c.coeff i).coeff.support.biUnion fun d => Bad_of i d
  refine ⟨Bad_poly, fun s₀ u₀ hs₀ hu₀ hrad hval hnot_bad hball => ?_⟩
  have hterm_ge : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      HasValGe v (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0)) 0 := fun i d => by
    have hb := hball i d; rw [AddMonoidAlgebra.coeff_mapRingHom] at hb
    have hdot : mvLaurentDotR d ![addVal v s₀] = (d 0 : ℝ) * addVal v s₀ := by
      unfold mvLaurentDotR; rw [Fin.sum_univ_one]; simp
    rw [hdot] at hb
    have hm := CoupledAS.hasValGe_mul v hb
      (Or.inr (le_of_eq (addVal_zpow v hs₀ (d 0)).symm) : HasValGe v (s₀ ^ (d 0)) ((d 0 : ℝ) * addVal v s₀))
    rwa [neg_add_cancel] at hm
  have hev_sum : ∀ (u : L) (hu : G_U.eval u ≠ 0) (i : Fin n),
      (mvLaurent1LocWnEval p R_c hs₀ hu).coeff i =
      (R_c.coeff i).coeff.support.sum fun d => locEvalHom u hu ((R_c.coeff i).coeff d) * s₀ ^ (d 0) := fun u hu i => by
    dsimp only [mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [coeff_wnMap]
    change mvLaurentEval ![s₀] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) (R_c.coeff i)) = _
    unfold mvLaurentEval Finsupp.sum
    have hsub : (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) (R_c.coeff i)).coeff.support ⊆
        (R_c.coeff i).coeff.support := fun d hd => by
      have hne := Finsupp.mem_support_iff.mp hd; rw [AddMonoidAlgebra.coeff_mapRingHom] at hne
      exact Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero])
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only; rw [AddMonoidAlgebra.coeff_mapRingHom, Fin.prod_univ_one]; simp
    · intro d _ hd_not; dsimp only; rw [Finsupp.notMem_support_iff.mp hd_not, zero_mul]
  have hR0_ge : ∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0 := fun i => by
    rw [hev_sum u₀ hu₀ i]; exact hasValGe_sum v _ _ _ fun d _ => hterm_ge i d
  refine ⟨hR0_ge, fun u hub hu => ?_⟩
  have hdiff_gt : ∀ i : Fin n,
      HasValGt v ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i -
                  (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0 := fun i => by
    rw [hev_sum u hu i, hev_sum u₀ hu₀ i, ← Finset.sum_sub_distrib]
    apply hasValGt_sum v; intro d hd
    have hnot_d : ∀ b ∈ Bad_of i d, ¬ HasValGt vE ((algebraMap L E u₀ - α j₀) / π_v - b) 0 := fun b hb =>
      hnot_bad b (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨d, hd, hb⟩⟩)
    rcases hBad_of i d u₀ u hu₀ hu hrad hval hub hnot_d with ⟨h0, h1⟩ | ⟨hne0, hratio⟩
    · rw [h0, h1, zero_mul, sub_self]; exact hasValGt_zero v 0
    · have hrew : locEvalHom u hu ((R_c.coeff i).coeff d) * s₀ ^ (d 0) -
          locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0) =
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0)) *
          (locEvalHom u hu ((R_c.coeff i).coeff d) / locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) - 1) := by
        field_simp [hne0]
      rw [hrew]; have hm := hasValGt_mul_of_ge_gt v (hterm_ge i d) hratio; rwa [zero_add] at hm
  have hRu_ge : ∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i) 0 := fun i => by
    have hrew : (mvLaurent1LocWnEval p R_c hs₀ hu).coeff i =
        (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i +
        ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i - (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) := by ring
    rw [hrew]; exact CoupledAS.hasValGe_add v (hR0_ge i) (hasValGt_imp_hasValGe v (hdiff_gt i))
  exact inWnWP_of_val_lt_one p v hHensel n _ (wn_sub_val_lt_one_of_O_L_diff_mL v p hRu_ge hR0_ge hdiff_gt)

end NSRigidityAndBadBalls

/-! ### Part 4C: Main Non-Split Infinite-Residue Master Theorem & Global ADE Corollaries -/

section NSMainAndADE

/-- **THEOREM 4A (Non-Split 2-Variable Laurent × Rational `W_n` Master Theorem over Infinite Residue Fields —
ALL `r ≥ 1`, ALL `p ≥ 2`, ALL `n ≥ 1`, ONLY `hFinRes_E`, ZERO `hFinResidue`, ZERO `IsHenselianVal`!):**
For ANY perfect rank-1 valued field `(L, v)` with `hHensel`, ANY finite perfect extension `(E, vE)`
extending `v` (`hv_ext`) with `hHensel_E` and `hFinRes_E` (finite `𝒪_E / (𝒪_E ∩ ℘(E))` — allowing
arbitrary infinite residue fields!), ANY `G_U ∈ L[U]` splitting over `E`, and ANY tuple
`W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))`:
the global joint `W_n`-image on `{(s, u) ∈ L² | s ≠ 0 ∧ G_U.eval u ≠ 0}` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_laurent_general_poly_global_infinite_res_Wn
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} (hα_inj : Function.Injective α)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (ξ i) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  -- Step 0: Derive `hFinRes_L` from `hFinRes_E` via `finite_WnL_inter_WnOE_add_wpE`!
  have hFinRes_L : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s := by
    obtain ⟨S_1, hS1⟩ := finite_WnL_inter_WnOE_add_wpE (L := L) (E := E) vE p hFinRes_E 1
    refine ⟨S_1.image (fun A => A.coeff ⟨0, Nat.zero_lt_one⟩), fun u hu => ?_⟩
    have hO : ∃ O : Wn p 1 E, (∀ i : Fin 1, HasValGe vE (O.coeff i) 0) ∧
        WnEq p 1 (wnMap p 1 (algebraMap L E) (wnTeich p 1 u)) O := by
      refine ⟨wnTeich p 1 (algebraMap L E u), fun i => ?_, ?_⟩
      · rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩, coeff_wnTeich]; simp
        exact (ns_hasValGe_iff_ext v vE hv_ext).mp hu
      · rw [wnMap_teich]; exact wnEq_refl p _
    obtain ⟨A, hA_mem, hA_eq⟩ := hS1 (wnTeich p 1 u) hO
    refine ⟨A.coeff ⟨0, Nat.zero_lt_one⟩, Finset.mem_image_of_mem _ hA_mem, ?_⟩
    obtain ⟨U, hU⟩ := hA_eq
    have h0 := congrArg (fun X => X.coeff ⟨0, Nat.zero_lt_one⟩) hU
    rw [coeff_zero_sub p Nat.zero_lt_one, coeff_zero_wp p Nat.zero_lt_one, coeff_wnTeich] at h0
    simp only [↓reduceIte] at h0
    exact ⟨U.coeff ⟨0, Nat.zero_lt_one⟩, h0⟩
  -- Step 1: Eliminate degenerate cases `L = ℘(L)` or `E = ℘(E)` via `finite_WnL_inter_wpE`!
  have hG_ne : G_U ≠ 0 := by
    intro h0
    have hmap : G_U.map (algebraMap L E) = 0 := by rw [h0, Polynomial.map_zero]
    rw [hG_split] at hmap
    have hlead : (Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j) ≠ 0 := by
      apply mul_ne_zero (Polynomial.C_ne_zero.mpr haG)
      apply Finset.prod_ne_zero_iff.mpr; intro j _
      exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (α j))
    exact hlead hmap
  by_cases hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀
  swap
  · push Not at hNotTriv_L
    have hAllWn : ∀ A : Wn p n L, InWnWP p n A := inWnWP_all_of_inWP_all p hNotTriv_L n
    have hroots_fin : (G_U.roots.toFinset : Finset L).card ≤ G_U.natDegree := by
      exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' G_U)
    obtain ⟨u_any, hu_any_not⟩ := ns_exists_notMem_finset_of_nontriv v hNontriv G_U.roots.toFinset
    have hu_any : G_U.eval u_any ≠ 0 := fun h0 => hu_any_not
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr h0))
    refine ⟨1, fun _ => ⊥, fun _ _ => 0, fun ξ => ?_⟩
    constructor
    · intro _; refine ⟨0, fun c hc => ?_⟩
      have hc0 : c = 0 := hc; rw [hc0, wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0
    · intro _; exact ⟨1, u_any, one_ne_zero, hu_any, fun _ => hAllWn _⟩
  by_cases hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀
  swap
  · push Not at hNotTriv_E
    have hAllWnE : ∀ A : Wn p n E, InWnWP p n A := inWnWP_all_of_inWP_all p hNotTriv_E n
    obtain ⟨K, hK⟩ := finite_WnL_inter_wpE (L := L) (E := E) p n
    let Tuples : Finset (Fin mw → {k // k ∈ K}) := Finset.univ.filter fun tup =>
      ∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (tup i).1
    have hbi := isFiniteUnionAffineCosetsWn_biUnion p Tuples
      (fun tup ξ => ∀ i : Fin mw, WnEq p n (tup i).1 (ξ i))
      (fun tup _ => isFiniteUnionAffineCosetsWn_singleton p (fun i => (tup i).1))
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hbi
    constructor
    · rintro ⟨tup, htup, hξ⟩
      obtain ⟨s, u, hs, hu, hsol⟩ := (Finset.mem_filter.mp htup).2
      exact ⟨s, u, hs, hu, fun i => wnEq_trans p (hsol i) (hξ i)⟩
    · rintro ⟨s, u, hs, hu, hsol⟩
      have hex : ∀ i : Fin mw, ∃ k : {k // k ∈ K}, WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) k.1 := fun i => by
        obtain ⟨k, hk_mem, hk_eq⟩ := hK (mvLaurent1LocWnEval p (W i) hs hu) (hAllWnE _)
        exact ⟨⟨k, hk_mem⟩, hk_eq⟩
      choose tup htup using hex
      refine ⟨tup, Finset.mem_filter.mpr ⟨Finset.mem_univ tup, s, u, hs, hu, htup⟩,
        fun i => wnEq_trans p (wnEq_symm p (htup i)) (hsol i)⟩
  -- Step 2: Exact `S`-variable ASW reduction via `U ↦ U^(p^M)`!
  obtain ⟨M, Z_const, R_of, H_of, hASW_eq, hR_supp⟩ :=
    ns_exists_frob_asw_reduce_family p n G_U hG_ne (fun c : Fin mw → ZMod (p ^ n) => wnLinComb p W c)
  let G_M : Polynomial L := G_U.map (frobInv p M).toRingHom
  have hGM_ne : G_M ≠ 0 := ns_map_frobInv_ne_zero p M hG_ne
  have : CharP (Localization.Away G_M) p := ns_charP_locAway p hGM_ne
  have : CharP (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)) p := ns_instCharPAddMonoidAlgebra p
  let aG_M : E := frobInv p M aG
  have haG_M : aG_M ≠ 0 := fun h0 => haG ((frobInv p M).injective (by simpa [aG_M] using h0))
  let α_M : Fin r → E := fun j => frobInv p M (α j)
  have hαM_inj : Function.Injective α_M := fun j₁ j₂ h => hα_inj ((frobInv p M).injective h)
  have hfrob_comm : ∀ x : L, algebraMap L E (frobInv p M x) = frobInv p M (algebraMap L E x) := fun x => by
    have hpow_inj : ∀ k : ℕ, Function.Injective (fun y : E => y ^ (p ^ k)) := by
      intro k; induction k with
      | zero => intro a b hab; simpa using hab
      | succ k ih =>
        intro a b hab
        apply ih; apply (frobeniusEquiv E p).injective
        change (a ^ (p ^ k)) ^ p = (b ^ (p ^ k)) ^ p
        rw [← pow_mul, ← pow_mul, ← pow_succ]; exact hab
    apply hpow_inj M; dsimp only
    rw [← map_pow, frobInv_pow_p_iter, frobInv_pow_p_iter]
  have hGM_split : G_M.map (algebraMap L E) =
      Polynomial.C aG_M * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α_M j)) ^ e j := by
    have hcomp : G_M.map (algebraMap L E) = (G_U.map (algebraMap L E)).map (frobInv p M).toRingHom := by
      dsimp only [G_M]; rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; apply RingHom.ext; intro x; exact hfrob_comm x
    rw [hcomp, hG_split, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  let W_M : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)) := fun i =>
    wnMap p n (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (ns_locFrobPull p M G_U)) (W i)
  have hWM_lin : ∀ c : Fin mw → ZMod (p ^ n),
      wnLinComb p W_M c =
        wnMap p n (ns_laurentConstHom (Localization.Away G_M)) (Z_const c) + R_of c + wnWp p n (H_of c) := fun c =>
    (wnLinComb_map p (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (ns_locFrobPull p M G_U)) W c).symm.trans (hASW_eq c)
  let P_M : (Fin mw → Wn p n L) → Prop := fun ξ =>
    ∃ (s u : L) (hs : s ≠ 0) (hu : G_M.eval u ≠ 0),
      ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W_M i) hs hu) (ξ i)
  have hP_iff : ∀ ξ : Fin mw → Wn p n L,
      P_M ξ ↔ ∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (ξ i) := by
    intro ξ
    have hpull_ev : ∀ (s u' : L) (hs : s ≠ 0) (hu' : G_M.eval u' ≠ 0) (hu : G_U.eval (u' ^ (p ^ M)) ≠ 0) (i : Fin mw),
        mvLaurent1LocWnEval p (W_M i) hs hu' = mvLaurent1LocWnEval p (W i) hs hu := fun s u' hs hu' hu i => by
      dsimp only [W_M, mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [← wnMap_comp]
      have hhom : ((mvLaurentEvalHom ![s] fun j => by rw [Subsingleton.elim j 0]; exact hs).comp
          (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u' hu'))).comp
          (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (ns_locFrobPull p M G_U)) =
          (mvLaurentEvalHom ![s] fun j => by rw [Subsingleton.elim j 0]; exact hs).comp
            (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom (u' ^ (p ^ M)) hu)) := by
        rw [RingHom.comp_assoc, ← AddMonoidAlgebra.mapRingHom_comp,
          ns_locEvalHom_comp_locFrobPull p M G_U u' hu' hu]
      rw [hhom]
    constructor
    · rintro ⟨s, u', hs, hu', hsol⟩
      have hu : G_U.eval (u' ^ (p ^ M)) ≠ 0 := by
        rw [← ns_eval_map_frobInv_pow p M G_U u']; exact pow_ne_zero _ hu'
      exact ⟨s, u' ^ (p ^ M), hs, hu, fun i => by rw [← hpull_ev s u' hs hu' hu i]; exact hsol i⟩
    · rintro ⟨s, u, hs, hu, hsol⟩
      let u' : L := frobInv p M u
      have hu_pow : u' ^ (p ^ M) = u := frobInv_pow_p_iter p M u
      have hu' : G_M.eval u' ≠ 0 := fun h0 => by
        have h1 := ns_eval_map_frobInv_pow p M G_U u'; rw [hu_pow] at h1
        change (G_M.eval u') ^ (p ^ M) = G_U.eval u at h1
        rw [h0, zero_pow (pow_ne_zero M (Fact.out : p.Prime).ne_zero)] at h1; exact hu h1.symm
      have hu2 : G_U.eval (u' ^ (p ^ M)) ≠ 0 := by rwa [hu_pow]
      refine ⟨s, u', hs, hu', fun i => ?_⟩
      rw [hpull_ev s u' hs hu' hu2 i]
      have hfn : ∀ (x₁ x₂ : L) (h₁ : G_U.eval x₁ ≠ 0) (h₂ : G_U.eval x₂ ≠ 0), x₁ = x₂ →
          mvLaurent1LocWnEval p (W i) hs h₁ = mvLaurent1LocWnEval p (W i) hs h₂ := by rintro x₁ _ h₁ h₂ rfl; rfl
      rw [hfn _ _ hu2 hu hu_pow]; exact hsol i
  refine isFiniteUnionAffineCosetsWn_congr p hP_iff ?_
  -- Step 3: Collect ALL annulus constants, ALL critical radii `V_crit`, and ALL critical-sphere constants/bad balls!
  choose C_ann hC_ann using
    fun (tr : {q : Fin r × Finset (Fin r) // q.1 ∈ q.2} × (Fin mw → ZMod (p ^ n))) =>
      rat1_annulus_collapsed_offset_Wn (L := L) (E := E) v vE p hv_ext hHensel hHensel_E hNontriv
        hNotTriv_E hNotTriv_L hr haG_M hαM_inj he_pos hGM_split (Z_const tr.2) tr.1.1.1 tr.1.1.2 tr.1.2
  choose V_ann hV_ann using
    fun (pair : Fin r × (Fin mw → ZMod (p ^ n))) =>
      rat2_annulus_R_const_Wn_E v p vE hv_ext hHensel hr haG_M he_pos hGM_split (R_of pair.2) pair.1
  let NePairs : Finset (Fin r × Fin r) := Finset.univ.filter fun q => q.1 ≠ q.2
  let V_roots : Finset ℝ := NePairs.image fun q => addVal vE (α_M q.2 - α_M q.1)
  let V_crit : Finset ℝ := V_roots ∪ (Finset.univ : Finset (Fin r × (Fin mw → ZMod (p ^ n)))).biUnion V_ann
  -- Pick ONE `Eˣ` scale `π_v` for every `(j₀, γ) ∈ Fin r × V_crit` that is hit by some `u ∈ L`!
  let HitCrit : Finset (Fin r × {γ // γ ∈ V_crit}) :=
    Finset.univ.filter fun jg => ∃ u : L, algebraMap L E u - α_M jg.1 ≠ 0 ∧ addVal vE (algebraMap L E u - α_M jg.1) = jg.2.1
  choose u_anc hu_anc_ne hu_anc_val using fun jg : {jg // jg ∈ HitCrit} => (Finset.mem_filter.mp jg.2).2
  let π_of : {jg // jg ∈ HitCrit} → E := fun jg => algebraMap L E (u_anc jg) - α_M jg.1.1
  have hπ_ne : ∀ jg : {jg // jg ∈ HitCrit}, π_of jg ≠ 0 := hu_anc_ne
  have hπ_val : ∀ jg : {jg // jg ∈ HitCrit}, addVal vE (π_of jg) = jg.1.2.1 := hu_anc_val
  choose C_vert Bad_const hC_vert using
    fun (pair : {jg // jg ∈ HitCrit} × (Fin mw → ZMod (p ^ n))) =>
      rat1_vertex_sphere_collapsed_Wn (L := L) (E := E) v vE p hv_ext hHensel hHensel_E hNontriv
        hNotTriv_E hNotTriv_L hr haG_M hαM_inj he_pos hGM_split (Z_const pair.2) pair.1.1.1 (π_of pair.1) (hπ_ne pair.1)
  choose Bad_poly hBad_poly using
    fun (pair : {jg // jg ∈ HitCrit} × (Fin mw → ZMod (p ^ n))) =>
      rat2_vertex_sphere_R_const_and_bad_balls_E v p vE hv_ext hHensel hr haG_M he_pos hGM_split
        (R_of pair.2) pair.1.1.1 (π_of pair.1) (hπ_ne pair.1)
  let Bad_all : {jg // jg ∈ HitCrit} → Finset E := fun jg =>
    Finset.univ.biUnion fun c : Fin mw → ZMod (p ^ n) => Bad_const (jg, c) ∪ Bad_poly (jg, c)
  -- Region 1: Valid Bad Balls `(jg, b)` (`b ∈ Bad_all jg`) that contain a pole-separated `L`-witness `u_b ∈ L`!
  let CandBad : Finset ({jg // jg ∈ HitCrit} × E) :=
    (Finset.univ : Finset {jg // jg ∈ HitCrit}).biUnion fun jg => (Bad_all jg).image fun b => (jg, b)
  let ValidBad : Finset ({jg // jg ∈ HitCrit} × E) :=
    CandBad.filter fun tr =>
      ∃ u_b : L, HasValGt vE ((algebraMap L E u_b - α_M tr.1.1.1) / π_of tr.1 - tr.2) 0 ∧
        ∀ j : Fin r, algebraMap L E u_b - α_M j ≠ 0 ∧ addVal vE (algebraMap L E u_b - α_M j) ≤ tr.1.1.2.1
  choose ubOf hub_ball hub_sep using fun tr : {tr // tr ∈ ValidBad} => (Finset.mem_filter.mp tr.2).2
  let D_bad : {tr // tr ∈ ValidBad} → Set (Fin 2 → L) := fun tr =>
    { q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ tr.1.1.1.2.1 < addVal v (q 1) }
  let P_bad : {tr // tr ∈ ValidBad} → (Fin mw → Wn p n L) → Prop := fun tr ξ =>
    (∃ (s : L) (hs : s ≠ 0) (hub : G_M.eval (ubOf tr) ≠ 0),
      ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W_M i) hs hub) (ξ i)) ∨
    (∃ (q : Fin 2 → L) (hqD : q ∈ D_bad tr) (hG : G_M.eval (ubOf tr + q 1) ≠ 0),
      ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W_M i) hqD.1 hG) (ξ i))
  have hP_bad_coset : ∀ tr : {tr // tr ∈ ValidBad}, IsFiniteUnionAffineCosetsWn p (P_bad tr) := fun tr => by
    have hub_ne : G_M.eval (ubOf tr) ≠ 0 := by
      intro h0
      have hE0 : (G_M.map (algebraMap L E)).eval (algebraMap L E (ubOf tr)) = 0 := by
        rw [Polynomial.eval_map_apply, h0, map_zero]
      rw [hGM_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hE0
      have hne : aG_M * ∏ j : Fin r, ((Polynomial.X - Polynomial.C (α_M j)) ^ e j).eval (algebraMap L E (ubOf tr)) ≠ 0 := by
        apply mul_ne_zero haG_M; apply Finset.prod_ne_zero_iff.mpr; intro j _
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact pow_ne_zero _ (hub_sep tr j).1
      exact hne hE0
    have hP0 : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (s : L) (hs : s ≠ 0) (hub : G_M.eval (ubOf tr) ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W_M i) hs hub) (ξ i) := by
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
        (ns_rat1_fixed_u_laurent_chart_Wn v p hHensel hNontriv hFinRes_L hn G_M hub_ne W_M)
      exact ⟨fun ⟨s, hs, hsol⟩ => ⟨s, hs, hub_ne, hsol⟩, fun ⟨s, hs, _, hsol⟩ => ⟨s, hs, hsol⟩⟩
    have hD_nz : ∀ q ∈ D_bad tr, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1]
    have hD_valInv : ∀ q₀ ∈ D_bad tr, ∀ q : Fin 2 → L,
        (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_bad tr := fun q₀ hq₀ q hball => by
      have hi := ns_addVal_eq_of_ball v (hD_nz q₀ hq₀) hball
      exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 1).2]; exact hq₀.2.2⟩
    have hdom := ns_isTermwiseMonomialDom_shifted_poly_of_split_E v vE hv_ext haG_M hGM_split (hub_sep tr)
    have hP2d := ns_rat2_shifted_laurent_chart_Wn v p hHensel hNontriv hFinRes_L hn G_M (ubOf tr)
      (D_bad tr) hD_nz hD_valInv hdom W_M
    exact isFiniteUnionAffineCosetsWn_or p hP0 hP2d
  let Q_bad : (Fin mw → Wn p n L) → Prop := fun ξ => ∃ tr ∈ (Finset.univ : Finset {tr // tr ∈ ValidBad}), P_bad tr ξ
  have hQ_bad_coset : IsFiniteUnionAffineCosetsWn p Q_bad :=
    isFiniteUnionAffineCosetsWn_biUnion p Finset.univ P_bad fun tr _ => hP_bad_coset tr
  -- Region 2: Unified `GoodPt` (BOTH open-annulus points `ρ₀ ∉ V_crit` AND good critical-sphere points avoiding `Bad_all`)!
  let GoodPt := { pt : L × L //
    pt.1 ≠ 0 ∧ G_M.eval pt.2 ≠ 0 ∧
    ((∃ (j₀ : Fin r) (P_in : Finset (Fin r)) (_ : j₀ ∈ P_in),
      addVal vE (algebraMap L E pt.2 - α_M j₀) = poleRadius (L := L) vE hr α_M pt.2 ∧
      poleRadius (L := L) vE hr α_M pt.2 ∉ V_crit ∧
      (∀ j ∈ P_in, HasValGt vE (α_M j - α_M j₀) (addVal vE (algebraMap L E pt.2 - α_M j₀))) ∧
      (∀ j : Fin r, j ∉ P_in → addVal vE (α_M j - α_M j₀) < addVal vE (algebraMap L E pt.2 - α_M j₀))) ∨
    (∃ jg : {jg // jg ∈ HitCrit},
      addVal vE (algebraMap L E pt.2 - α_M jg.1.1) = poleRadius (L := L) vE hr α_M pt.2 ∧
      addVal vE (algebraMap L E pt.2 - α_M jg.1.1) = jg.1.2.1 ∧
      ∀ b ∈ Bad_all jg, ¬ HasValGt vE ((algebraMap L E pt.2 - α_M jg.1.1) / π_of jg - b) 0)) }
  -- Common `S`-collapse extraction helper at any `(s₀, u₀)` and `c ∈ ns_localCollapsedSubmodule`:
  have hR_ball_of_col : ∀ (s₀ u₀ : L) (hs₀ : s₀ ≠ 0) (hu₀ : G_M.eval u₀ ≠ 0)
      (c : Fin mw → ZMod (p ^ n)),
      c ∈ ns_localCollapsedSubmodule v p vE hr α_M W_M hs₀ hu₀ →
      ∀ i : Fin n, AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀) ((R_of c).coeff i) ∈
        mvLaurentBallSubring v ![addVal v s₀] := fun s₀ u₀ hs₀ hu₀ c hcK => by
    let evU0 : AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ) →+* MvLaurent 1 L :=
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀)
    have : CharP (MvLaurent 1 L) p := charP_mvLaurent p 1
    have hR_u0_rel : wnMap p n evU0 (wnLinComb p W_M c) -
        mvLaurentWnConst (k := 1) p (locWnEval p (Z_const c) hu₀) - wnMap p n evU0 (R_of c) =
        wnWp p n (wnMap p n evU0 (H_of c)) := by
      have hm := congrArg (wnMap p n evU0) (hWM_lin c)
      rw [map_add, map_add, wnMap_wp] at hm
      have hZ_comm : wnMap p n evU0 (wnMap p n (ns_laurentConstHom (Localization.Away G_M)) (Z_const c)) =
          mvLaurentWnConst (k := 1) p (locWnEval p (Z_const c) hu₀) := by
        dsimp only [mvLaurentWnConst, locWnEval]; rw [← wnMap_comp, ← wnMap_comp]
        have hhom : evU0.comp (ns_laurentConstHom (Localization.Away G_M)) =
            (mvLaurentConstHom (k := 1)).comp (locEvalHom u₀ hu₀) := by
          apply RingHom.ext; intro a; exact AddMonoidAlgebra.mapRingHom_single _ _ _
        rw [hhom]
      rw [hZ_comm] at hm; rw [hm]; abel
    have hR_u0_prim : ∀ i : Fin n,
        ((wnMap p n evU0 (R_of c)).coeff i).coeff 0 = 0 ∧
        mvLaurentAsReduce p ((wnMap p n evU0 (R_of c)).coeff i) = (wnMap p n evU0 (R_of c)).coeff i := fun i => by
      apply ns_mvLaurent_asReduce_of_prim_support p; intro d hd
      rw [coeff_wnMap] at hd
      have hne : locEvalHom u₀ hu₀ (((R_of c).coeff i).coeff d) ≠ 0 := by
        have := Finsupp.mem_support_iff.mp hd; rwa [AddMonoidAlgebra.coeff_mapRingHom] at this
      exact hR_supp c i d (Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero]))
    let s0vec : Fin 1 → L := ![s₀]
    have hs0vec : ∀ j : Fin 1, s0vec j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hs₀
    have hcol_s : ∀ (t : Fin 1 → L) (ht_ne : ∀ j : Fin 1, t j ≠ 0),
        (∀ j : Fin 1, HasValGt v (t j - s0vec j) (addVal v (s0vec j))) →
        WnEq p n (mvLaurentWnEval p (wnMap p n evU0 (wnLinComb p W_M c)) ht_ne)
                 (mvLaurentWnEval p (wnMap p n evU0 (wnLinComb p W_M c)) hs0vec) := fun t ht_ne ht_ball => by
      have hev_t : ∀ (x : Fin 1 → L) (hx : ∀ j : Fin 1, x j ≠ 0),
          mvLaurentWnEval p (wnMap p n evU0 (wnLinComb p W_M c)) hx =
          wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) (hx 0) hu₀) c := fun x hx => by
        dsimp only [mvLaurentWnEval, mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [← wnMap_comp, wnLinComb_map]
        have hx_eq : x = ![x 0] := by ext j; rw [Subsingleton.elim j 0]; rfl
        have hhom : (mvLaurentEvalHom x hx).comp evU0 =
            (mvLaurentEvalHom ![x 0] (fun j => by rw [Subsingleton.elim j 0]; exact hx 0)).comp evU0 := by
          apply RingHom.ext; intro F; change mvLaurentEval x _ = mvLaurentEval ![x 0] _; conv_lhs => rw [hx_eq]
        rw [hhom]
      rw [hev_t t ht_ne, hev_t s0vec hs0vec]
      exact hcK (t 0) u₀ (ht_ne 0) hu₀ (ht_ball 0) (by rw [sub_self]; exact hasValGt_zero v _)
    have hb := mvLaurent_collapsed_R_in_ball v p hHensel hNontriv hNotTriv_L
      (wnMap p n evU0 (wnLinComb p W_M c)) (locWnEval p (Z_const c) hu₀)
      (wnMap p n evU0 (R_of c)) (wnMap p n evU0 (H_of c))
      (fun i => (hR_u0_prim i).2) (fun i => (hR_u0_prim i).1) hR_u0_rel hs0vec hcol_s
    intro i; have hbi := hb i; rw [coeff_wnMap] at hbi
    rwa [show (fun j : Fin 1 => addVal v (s0vec j)) = ![addVal v s₀] by ext j; rw [Subsingleton.elim j 0]; rfl] at hbi
  have hev_lin : ∀ (s₀ u : L) (hs₀ : s₀ ≠ 0) (hu : G_M.eval u ≠ 0) (c : Fin mw → ZMod (p ^ n)),
      wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) hs₀ hu) c =
      locWnEval p (Z_const c) hu + mvLaurent1LocWnEval p (R_of c) hs₀ hu +
      wnWp p n (mvLaurent1LocWnEval p (H_of c) hs₀ hu) := fun s₀ u hs₀ hu c => by
    have hm := congrArg (wnMap p n (mvLaurent1LocEvalHom s₀ hs₀ u hu)) (hWM_lin c)
    rw [wnLinComb_map, map_add, map_add, wnMap_wp] at hm
    have hZ_ev : wnMap p n (mvLaurent1LocEvalHom s₀ hs₀ u hu)
        (wnMap p n (ns_laurentConstHom (Localization.Away G_M)) (Z_const c)) = locWnEval p (Z_const c) hu := by
      dsimp only [locWnEval]; rw [← wnMap_comp]
      have hhom : (mvLaurent1LocEvalHom s₀ hs₀ u hu).comp (ns_laurentConstHom (Localization.Away G_M)) =
          locEvalHom u hu := by
        apply RingHom.ext; intro a
        change mvLaurentEval ![s₀] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu)
          (AddMonoidAlgebra.single 0 a)) = locEvalHom u hu a
        rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]; simp
      rw [hhom]
    rwa [hZ_ev] at hm
  -- Unified finite bucket type: `Sum` of Annulus buckets and Critical-Sphere buckets, paired with `Kset pt`!
  let RegionTag := Sum {q : Fin r × Finset (Fin r) // q.1 ∈ q.2} {jg // jg ∈ HitCrit}
  let C_tag : RegionTag → (Fin mw → ZMod (p ^ n)) → Wn p n E := fun tag c =>
    match tag with
    | Sum.inl jP => C_ann (jP, c)
    | Sum.inr jg => C_vert (jg, c)
  let Bkt := RegionTag × Finset (Fin mw → ZMod (p ^ n))
  let Kset : GoodPt → Finset (Fin mw → ZMod (p ^ n)) := fun pt =>
    Finset.univ.filter fun c => c ∈ ns_localCollapsedSubmodule v p vE hr α_M W_M pt.2.1 pt.2.2.1
  -- Unified rigidity for EVERY `pt : GoodPt` and EVERY `c ∈ Kset pt`!
  have hgood_bkt : ∀ pt : GoodPt,
      ∃ β : Bkt, β.2 = Kset pt ∧
        ∀ c ∈ β.2, ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
          WnEq p n (wnMap p n (algebraMap L E)
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c) - C_tag β.1 c) O := by
    intro pt
    let s₀ := pt.1.1; let u₀ := pt.1.2
    have hs₀ : s₀ ≠ 0 := pt.2.1; have hu₀ : G_M.eval u₀ ≠ 0 := pt.2.2.1
    have hZ_col_of : ∀ (c : Fin mw → ZMod (p ^ n)),
        c ∈ ns_localCollapsedSubmodule v p vE hr α_M W_M hs₀ hu₀ →
        (∀ (u : L), HasValGt v (u - u₀) (poleRadius (L := L) vE hr α_M u₀) →
          ∀ (hu : G_M.eval u ≠ 0), WnEq p n (mvLaurent1LocWnEval p (R_of c) hs₀ hu)
                                            (mvLaurent1LocWnEval p (R_of c) hs₀ hu₀)) →
        ∀ (u : L) (hu_ball : HasValGt v (u - u₀) (poleRadius (L := L) vE hr α_M u₀)),
          WnEq p n (locWnEval p (Z_const c)
              (eval_G_ball_const_val (L := L) (E := E) v vE hv_ext hr haG_M he_pos hGM_split
                hu₀ le_rfl (by simpa using hu_ball)).1)
            (locWnEval p (Z_const c) hu₀) := fun c hcK hR_const u hu_ball => by
      set hu := (eval_G_ball_const_val (L := L) (E := E) v vE hv_ext hr haG_M he_pos hGM_split
        hu₀ le_rfl (by simpa using hu_ball)).1
      have hW_col := hcK s₀ u hs₀ hu (by rw [sub_self]; exact hasValGt_zero v _) hu_ball
      have hR_col := hR_const u hu_ball hu
      have hH_col : WnEq p n (wnWp p n (mvLaurent1LocWnEval p (H_of c) hs₀ hu))
                             (wnWp p n (mvLaurent1LocWnEval p (H_of c) hs₀ hu₀)) := by
        unfold WnEq; rw [← map_sub]; exact ⟨_, rfl⟩
      rw [hev_lin s₀ u hs₀ hu c, hev_lin s₀ u₀ hs₀ hu₀ c] at hW_col
      have hsub := wnEq_sub p hW_col (wnEq_add p hR_col hH_col)
      have hrew1 : (locWnEval p (Z_const c) hu + mvLaurent1LocWnEval p (R_of c) hs₀ hu +
          wnWp p n (mvLaurent1LocWnEval p (H_of c) hs₀ hu)) -
          (mvLaurent1LocWnEval p (R_of c) hs₀ hu + wnWp p n (mvLaurent1LocWnEval p (H_of c) hs₀ hu)) =
          locWnEval p (Z_const c) hu := by abel
      have hrew2 : (locWnEval p (Z_const c) hu₀ + mvLaurent1LocWnEval p (R_of c) hs₀ hu₀ +
          wnWp p n (mvLaurent1LocWnEval p (H_of c) hs₀ hu₀)) -
          (mvLaurent1LocWnEval p (R_of c) hs₀ hu₀ + wnWp p n (mvLaurent1LocWnEval p (H_of c) hs₀ hu₀)) =
          locWnEval p (Z_const c) hu₀ := by abel
      rwa [hrew1, hrew2] at hsub
    have hfinish : ∀ (c : Fin mw → ZMod (p ^ n)) (C_c O₁ : Wn p n E),
        (∀ i : Fin n, HasValGe vE (O₁.coeff i) 0) →
        WnEq p n (wnMap p n (algebraMap L E) (locWnEval p (Z_const c) hu₀) - C_c) O₁ →
        (∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p (R_of c) hs₀ hu₀).coeff i) 0) →
        ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
          WnEq p n (wnMap p n (algebraMap L E)
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) hs₀ hu₀) c) - C_c) O := fun c C_c O₁ hO₁_ge hO₁_eq hR0_ge => by
      have hR0E_ge : ∀ i : Fin n, HasValGe vE ((wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R_of c) hs₀ hu₀)).coeff i) 0 :=
        fun i => by rw [coeff_wnMap]; exact (ns_hasValGe_iff_ext v vE hv_ext).mp (hR0_ge i)
      refine ⟨O₁ + wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R_of c) hs₀ hu₀),
        wn_add_hasValGe_zero vE p hO₁_ge hR0E_ge, ?_⟩
      rw [hev_lin s₀ u₀ hs₀ hu₀ c, map_add, map_add, wnMap_wp]
      have hrew : (wnMap p n (algebraMap L E) (locWnEval p (Z_const c) hu₀) +
          wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R_of c) hs₀ hu₀) +
          wnWp p n (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (H_of c) hs₀ hu₀))) - C_c =
          (wnMap p n (algebraMap L E) (locWnEval p (Z_const c) hu₀) - C_c) +
          wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R_of c) hs₀ hu₀) +
          wnWp p n (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (H_of c) hs₀ hu₀)) := by abel
      rw [hrew]
      have h1 := wnEq_add p hO₁_eq (wnEq_refl p (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R_of c) hs₀ hu₀)))
      have hwp0 : WnEq p n (wnWp p n (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (H_of c) hs₀ hu₀))) 0 := by
        unfold WnEq; rw [sub_zero]; exact ⟨_, rfl⟩
      have h2 := wnEq_add p h1 hwp0; rwa [add_zero] at h2
    rcases pt.2.2.2 with ⟨j₀, P_in, hj₀_in, hrad, hnotV, hPin, hPout⟩ | ⟨jg, hrad, hval, hnot_bad⟩
    · refine ⟨(Sum.inl ⟨(j₀, P_in), hj₀_in⟩, Kset pt), rfl, fun c hc => ?_⟩
      have hcK := (Finset.mem_filter.mp hc).2
      have hnotVc : poleRadius (L := L) vE hr α_M u₀ ∉ V_ann (j₀, c) := fun hm =>
        hnotV (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(j₀, c), Finset.mem_univ _, hm⟩))
      obtain ⟨hR0_ge, hR_const⟩ := hV_ann (j₀, c) s₀ u₀ hs₀ hu₀ hrad hnotVc (hR_ball_of_col s₀ u₀ hs₀ hu₀ c hcK)
      obtain ⟨O₁, hO₁_ge, hO₁_eq⟩ := hC_ann (⟨(j₀, P_in), hj₀_in⟩, c) u₀ hu₀ hrad hPin hPout (hZ_col_of c hcK hR_const)
      exact hfinish c (C_ann (⟨(j₀, P_in), hj₀_in⟩, c)) O₁ hO₁_ge hO₁_eq hR0_ge
    · refine ⟨(Sum.inr jg, Kset pt), rfl, fun c hc => ?_⟩
      have hcK := (Finset.mem_filter.mp hc).2
      have hnot_poly : ∀ b ∈ Bad_poly (jg, c), ¬ HasValGt vE ((algebraMap L E u₀ - α_M jg.1.1) / π_of jg - b) 0 :=
        fun b hb => hnot_bad b (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_union_right _ hb⟩)
      obtain ⟨hR0_ge, hR_const⟩ := hBad_poly (jg, c) s₀ u₀ hs₀ hu₀ hrad (hval.trans (hπ_val jg).symm) hnot_poly
        (hR_ball_of_col s₀ u₀ hs₀ hu₀ c hcK)
      have hnot_const : ∀ b ∈ Bad_const (jg, c), ¬ HasValGt vE ((algebraMap L E u₀ - α_M jg.1.1) / π_of jg - b) 0 :=
        fun b hb => hnot_bad b (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_union_left _ hb⟩)
      rcases hC_vert (jg, c) u₀ hu₀ hrad (hval.trans (hπ_val jg).symm) (hZ_col_of c hcK hR_const) with
        ⟨b, hb, hgt⟩ | ⟨O₁, hO₁_ge, hO₁_eq⟩
      · exact (hnot_const b hb hgt).elim
      · exact hfinish c (C_vert (jg, c)) O₁ hO₁_ge hO₁_eq hR0_ge
  -- Step 4: Unified Finite-Bucket + `finite_WnL_inter_WnOE_add_wpE` Signature Compression on `GoodPt`!
  obtain ⟨S_L, hSL⟩ := finite_WnL_inter_WnOE_add_wpE (L := L) (E := E) vE p hFinRes_E n
  obtain ⟨s₀_L, hs₀_L_mem, _⟩ := hSL 0 ⟨0, fun i => by rw [TruncatedWittVector.coeff_zero]; exact hasValGe_zero vE 0,
    by rw [map_zero]; exact wnEq_refl p 0⟩
  let s₀_sub : {s // s ∈ S_L} := ⟨s₀_L, hs₀_L_mem⟩
  choose bktOf hbkt_K hbkt_O using hgood_bkt
  have hBkt_fin : (Set.range bktOf).Finite := Set.toFinite _
  let HitBkt : Finset Bkt := hBkt_fin.toFinset
  choose baseOf hbaseOf using fun β : {β // β ∈ HitBkt} => (Set.Finite.mem_toFinset hBkt_fin).mp β.2
  let Sig := (Fin mw → ZMod (p ^ n)) → {s // s ∈ S_L}
  let FullBkt := Bkt × Sig
  have hsig_ex : ∀ pt : GoodPt, ∃ sig : Sig,
      ∀ (hβ : bktOf pt ∈ HitBkt) (c : Fin mw → ZMod (p ^ n)), c ∈ Kset pt →
        WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c -
                  wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i)
                    (baseOf ⟨bktOf pt, hβ⟩).2.1 (baseOf ⟨bktOf pt, hβ⟩).2.2.1) c) (sig c).1 := by
    intro pt
    have hβ : bktOf pt ∈ HitBkt := (Set.Finite.mem_toFinset hBkt_fin).mpr ⟨pt, rfl⟩
    let pt₀ := baseOf ⟨bktOf pt, hβ⟩
    have hpt₀_bkt : bktOf pt₀ = bktOf pt := hbaseOf ⟨bktOf pt, hβ⟩
    have hsub : ∀ c : Fin mw → ZMod (p ^ n), ∃ s : {s // s ∈ S_L}, c ∈ Kset pt →
        WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c -
                  wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt₀.2.1 pt₀.2.2.1) c) s.1 := fun c => by
      by_cases hc : c ∈ Kset pt
      · have hc1 : c ∈ (bktOf pt).2 := (hbkt_K pt).symm ▸ hc
        have hc2 : c ∈ (bktOf pt₀).2 := by rw [hpt₀_bkt]; exact hc1
        obtain ⟨O₁, hO₁_ge, hO₁_eq⟩ := hbkt_O pt c hc1
        obtain ⟨O₂, hO₂_ge, hO₂_eq⟩ := hbkt_O pt₀ c hc2
        rw [hpt₀_bkt] at hO₂_eq
        have hdiff_E : WnEq p n
            (wnMap p n (algebraMap L E)
              (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c -
               wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt₀.2.1 pt₀.2.2.1) c)) (O₁ - O₂) := by
          rw [map_sub]
          have hrew : wnMap p n (algebraMap L E) (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c) -
              wnMap p n (algebraMap L E) (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt₀.2.1 pt₀.2.2.1) c) =
              (wnMap p n (algebraMap L E) (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c) -
                C_tag (bktOf pt).1 c) -
              (wnMap p n (algebraMap L E) (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt₀.2.1 pt₀.2.2.1) c) -
                C_tag (bktOf pt).1 c) := by abel
          rw [hrew]; exact wnEq_sub p hO₁_eq hO₂_eq
        obtain ⟨s, hs_mem, hs_eq⟩ := hSL _ ⟨O₁ - O₂, wn_sub_hasValGe_zero vE p hO₁_ge hO₂_ge, hdiff_E⟩
        exact ⟨⟨s, hs_mem⟩, fun _ => hs_eq⟩
      · exact ⟨s₀_sub, fun h => (hc h).elim⟩
    choose sig hsig using hsub; exact ⟨sig, fun _ c hc => hsig c hc⟩
  choose sigOf hsigOf using hsig_ex
  let fullOf : GoodPt → FullBkt := fun pt => (bktOf pt, sigOf pt)
  have hImg_fin : (Set.range fullOf).Finite := Set.toFinite _
  let HitFull : Finset FullBkt := hImg_fin.toFinset
  let eFull : Fin HitFull.card ≃ {fb // fb ∈ HitFull} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe HitFull)).symm
  choose witOf hwit_eq using fun k : Fin HitFull.card => (Set.Finite.mem_toFinset hImg_fin).mp (eFull k).2
  let Q_good : (Fin mw → Wn p n L) → Prop := fun ξ =>
    ∃ k : Fin HitFull.card,
      ∀ c ∈ ns_localCollapsedSubmodule v p vE hr α_M W_M (witOf k).2.1 (witOf k).2.2.1,
        WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1) c)
                 (wnLinComb p ξ c)
  have hQ_good_coset : IsFiniteUnionAffineCosetsWn p Q_good :=
    ⟨HitFull.card,
     fun k => ns_localCollapsedSubmodule v p vE hr α_M W_M (witOf k).2.1 (witOf k).2.2.1,
     fun k i => mvLaurent1LocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1,
     fun _ => ⟨fun ⟨k, hk⟩ => ⟨k, fun c hc => wnEq_symm p (hk c hc)⟩,
               fun ⟨k, hk⟩ => ⟨k, fun c hc => wnEq_symm p (hk c hc)⟩⟩⟩
  have hQ_good_sound : ∀ ξ, Q_good ξ → P_M ξ := by
    rintro ξ ⟨k, hk⟩
    obtain ⟨s, u, hs, hu, _, _, hsol⟩ :=
      (rat2_laurent_nonsplit_local_shell_Wn v p vE hv_ext hHensel hNontriv hNotTriv_L hr hn he_pos hGM_split
        W_M (witOf k).2.1 (witOf k).2.2.1 ξ).mpr hk
    exact ⟨s, u, hs, hu, hsol⟩
  -- Step 5: Assemble `Q_bad ∨ Q_good` via Soundness + Coverage!
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hQ_bad_coset hQ_good_coset)
  constructor
  · rintro (⟨tr, _, ⟨s, hs, hub, hsol⟩ | ⟨q, hqD, hG, hsol⟩⟩ | hgood)
    · exact ⟨s, ubOf tr, hs, hub, hsol⟩
    · exact ⟨q 0, ubOf tr + q 1, hqD.1, hG, hsol⟩
    · exact hQ_good_sound ξ hgood
  · rintro ⟨s, u, hs, hu, hsol⟩
    obtain ⟨j₀, hj₀_rad⟩ := exists_poleRadius_eq (L := L) vE hr α_M u
    have huE_ne : (G_M.map (algebraMap L E)).eval (algebraMap L E u) ≠ 0 := by
      rw [Polynomial.eval_map_apply]; exact fun h0 => hu ((algebraMap L E).injective (by simpa using h0))
    have hu_ne_α : ∀ j : Fin r, algebraMap L E u - α_M j ≠ 0 := fun j h0 => by
      apply huE_ne; rw [hGM_split, Polynomial.eval_mul, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α_M j)) ^ e j).eval (algebraMap L E u) = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
        exact zero_pow (Nat.ne_of_gt (he_pos j))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    have hfinish_good : ∀ pt : GoodPt, pt.1 = (s, u) → Q_good ξ := fun pt hpt_eq => by
      have hmem : fullOf pt ∈ HitFull := (Set.Finite.mem_toFinset hImg_fin).mpr ⟨pt, rfl⟩
      let k : Fin HitFull.card := eFull.symm ⟨fullOf pt, hmem⟩
      have hwk : fullOf (witOf k) = fullOf pt := by
        have h1 := hwit_eq k; dsimp only [k] at h1; rw [Equiv.apply_symm_apply] at h1; exact h1
      have hbkt_eq : bktOf (witOf k) = bktOf pt := congrArg Prod.fst hwk
      have hsig_eq : sigOf (witOf k) = sigOf pt := congrArg Prod.snd hwk
      have hK_eq : Kset (witOf k) = Kset pt := by rw [← hbkt_K (witOf k), hbkt_eq, hbkt_K pt]
      have hβ_pt : bktOf pt ∈ HitBkt := (Set.Finite.mem_toFinset hBkt_fin).mpr ⟨pt, rfl⟩
      have hβ_wk : bktOf (witOf k) ∈ HitBkt := by rwa [hbkt_eq]
      refine ⟨k, fun c hc => ?_⟩
      have hc_wk : c ∈ Kset (witOf k) := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      have hc_pt : c ∈ Kset pt := hK_eq ▸ hc_wk
      have h1 := hsigOf (witOf k) hβ_wk c hc_wk
      have h2 := hsigOf pt hβ_pt c hc_pt
      have hbase_eq : baseOf ⟨bktOf (witOf k), hβ_wk⟩ = baseOf ⟨bktOf pt, hβ_pt⟩ := by
        congr 1; exact Subtype.ext hbkt_eq
      have h1' : WnEq p n
          (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1) c -
           wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i)
             (baseOf ⟨bktOf pt, hβ_pt⟩).2.1 (baseOf ⟨bktOf pt, hβ_pt⟩).2.2.1) c) (sigOf pt c).1 := by
        rw [← hsig_eq]
        have hfn : ∀ (q₁ q₂ : GoodPt), q₁ = q₂ →
            wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) q₁.2.1 q₁.2.2.1) c =
            wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) q₂.2.1 q₂.2.2.1) c := by rintro q₁ _ rfl; rfl
        rw [← hfn _ _ hbase_eq]; exact h1
      have hwk_pt : WnEq p n
          (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1) c)
          (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c) := by
        have hsub := wnEq_sub p h1' h2
        rw [sub_self] at hsub
        have hrew : (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1) c -
            wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) (baseOf ⟨bktOf pt, hβ_pt⟩).2.1 (baseOf ⟨bktOf pt, hβ_pt⟩).2.2.1) c) -
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c -
            wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) (baseOf ⟨bktOf pt, hβ_pt⟩).2.1 (baseOf ⟨bktOf pt, hβ_pt⟩).2.2.1) c) =
            wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1) c -
            wnLinComb p (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) c := by abel
        unfold WnEq at hsub ⊢; rwa [sub_zero, hrew] at hsub
      have hpt_eq_ev : (fun i => mvLaurent1LocWnEval p (W_M i) pt.2.1 pt.2.2.1) =
          (fun i => mvLaurent1LocWnEval p (W_M i) hs hu) := funext fun i => by
        have hs_eq : pt.1.1 = s := congrArg Prod.fst hpt_eq
        have hu_eq : pt.1.2 = u := congrArg Prod.snd hpt_eq
        have hfn : ∀ (s₁ s₂ u₁ u₂ : L) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hu₁ : G_M.eval u₁ ≠ 0) (hu₂ : G_M.eval u₂ ≠ 0),
            s₁ = s₂ → u₁ = u₂ → mvLaurent1LocWnEval p (W_M i) hs₁ hu₁ = mvLaurent1LocWnEval p (W_M i) hs₂ hu₂ := by
          rintro s₁ _ u₁ _ hs₁ hs₂ hu₁ hu₂ rfl rfl; rfl
        exact hfn _ _ _ _ pt.2.1 hs pt.2.2.1 hu hs_eq hu_eq
      rw [hpt_eq_ev] at hwk_pt
      exact wnEq_trans p hwk_pt (wnEq_linComb p c hsol)
    by_cases hcrit : poleRadius (L := L) vE hr α_M u ∈ V_crit
    · -- Critical sphere `γ = poleRadius_E(u) ∈ V_crit`!
      have hjg_mem : (j₀, ⟨poleRadius (L := L) vE hr α_M u, hcrit⟩) ∈ HitCrit :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_ne_α j₀, hj₀_rad⟩
      let jg : {jg // jg ∈ HitCrit} := ⟨(j₀, ⟨poleRadius (L := L) vE hr α_M u, hcrit⟩), hjg_mem⟩
      by_cases hbad : ∃ b ∈ Bad_all jg, HasValGt vE ((algebraMap L E u - α_M j₀) / π_of jg - b) 0
      · -- Falls in a bad ball `(jg, b)`: `u` itself witnesses `ValidBad`!
        left
        obtain ⟨b, hb_mem, hb_gt⟩ := hbad
        have htr_mem : (jg, b) ∈ ValidBad := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨jg, Finset.mem_univ jg, Finset.mem_image_of_mem _ hb_mem⟩,
           u, hb_gt, fun j => ⟨hu_ne_α j, le_poleRadius (L := L) vE hr α_M u j⟩⟩
        let tr : {tr // tr ∈ ValidBad} := ⟨(jg, b), htr_mem⟩
        refine ⟨tr, Finset.mem_univ tr, ?_⟩
        by_cases hu_eq : u = ubOf tr
        · left
          have hub : G_M.eval (ubOf tr) ≠ 0 := by rwa [← hu_eq]
          refine ⟨s, hs, hub, fun i => ?_⟩
          have hfn : ∀ (u₁ u₂ : L) (h₁ : G_M.eval u₁ ≠ 0) (h₂ : G_M.eval u₂ ≠ 0), u₁ = u₂ →
              mvLaurent1LocWnEval p (W_M i) hs h₁ = mvLaurent1LocWnEval p (W_M i) hs h₂ := by rintro u₁ _ h₁ h₂ rfl; rfl
          rw [hfn _ _ hub hu hu_eq.symm]; exact hsol i
        · right
          have hdiff_ne : u - ubOf tr ≠ 0 := sub_ne_zero.mpr hu_eq
          have hdiff_gt : tr.1.1.1.2.1 < addVal v (u - ubOf tr) := by
            have h1 := hb_gt
            have h2 := hub_ball tr
            have hsub := hasValGt_sub vE h1 h2
            have hrew : ((algebraMap L E u - α_M j₀) / π_of jg - b) -
                ((algebraMap L E (ubOf tr) - α_M j₀) / π_of jg - b) =
                (algebraMap L E (u - ubOf tr)) * (π_of jg)⁻¹ := by
              rw [map_sub]; field_simp [hπ_ne jg]; ring
            rw [hrew] at hsub
            have hgt := hsub.resolve_left (mul_ne_zero
              (fun h0 => hdiff_ne ((algebraMap L E).injective (by simpa using h0))) (inv_ne_zero (hπ_ne jg)))
            rw [addVal_mul vE (fun h0 => hdiff_ne ((algebraMap L E).injective (by simpa using h0))) (inv_ne_zero (hπ_ne jg)),
                ns_addVal_ext v vE hv_ext, BoundedASOverR1.addVal_inv vE (hπ_ne jg), hπ_val jg] at hgt
            linarith
          have hu_rew : ubOf tr + (u - ubOf tr) = u := by ring
          have hu_rew1 : ubOf tr + (![s, u - ubOf tr] : Fin 2 → L) 1 = u := hu_rew
          have hG' : G_M.eval (ubOf tr + (![s, u - ubOf tr] : Fin 2 → L) 1) ≠ 0 := by rwa [hu_rew1]
          have hqD : (![s, u - ubOf tr] : Fin 2 → L) ∈ D_bad tr :=
            ⟨by simpa using hs, by simpa using hdiff_ne, by simpa using hdiff_gt⟩
          refine ⟨![s, u - ubOf tr], hqD, hG', fun i => ?_⟩
          have hev : mvLaurent1LocWnEval p (W_M i) hqD.1 hG' = mvLaurent1LocWnEval p (W_M i) hs hu := by
            have hfn : ∀ (u₁ u₂ : L) (h₁ : G_M.eval u₁ ≠ 0) (h₂ : G_M.eval u₂ ≠ 0), u₁ = u₂ →
                mvLaurent1LocWnEval p (W_M i) hqD.1 h₁ = mvLaurent1LocWnEval p (W_M i) hs h₂ := by
              rintro u₁ _ h₁ h₂ rfl; rfl
            exact hfn _ _ hG' hu hu_rew1
          rw [hev]; exact hsol i
      · -- Good critical-sphere point!
        push Not at hbad; right
        exact hfinish_good ⟨(s, u), hs, hu, Or.inr ⟨jg, hj₀_rad, hj₀_rad, hbad⟩⟩ rfl
    · -- Open annulus (`poleRadius_E(u) ∉ V_crit`)!
      right
      let P_in : Finset (Fin r) := Finset.univ.filter fun j =>
        HasValGt vE (α_M j - α_M j₀) (addVal vE (algebraMap L E u - α_M j₀))
      have hj₀_in : j₀ ∈ P_in := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by rw [sub_self]; exact hasValGt_zero vE _⟩
      have hPin : ∀ j ∈ P_in, HasValGt vE (α_M j - α_M j₀) (addVal vE (algebraMap L E u - α_M j₀)) :=
        fun j hj => (Finset.mem_filter.mp hj).2
      have hPout : ∀ j : Fin r, j ∉ P_in → addVal vE (α_M j - α_M j₀) < addVal vE (algebraMap L E u - α_M j₀) := fun j hj => by
        have hnot : ¬ HasValGt vE (α_M j - α_M j₀) (addVal vE (algebraMap L E u - α_M j₀)) :=
          fun hgt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
        have hne : j ≠ j₀ := fun heq => hj (heq ▸ hj₀_in)
        have hle : addVal vE (α_M j - α_M j₀) ≤ addVal vE (algebraMap L E u - α_M j₀) :=
          not_lt.mp fun hgt => hnot (Or.inr hgt)
        apply lt_of_le_of_ne hle; intro heq
        apply hcrit; apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨(j₀, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, ?_⟩
        rw [heq, hj₀_rad]
      exact hfinish_good ⟨(s, u), hs, hu, Or.inl ⟨j₀, P_in, hj₀_in, hj₀_rad, hcrit, hPin, hPout⟩⟩ rfl

/-- **COROLLARY 4B (General Non-Split Univariate Denominator in Two Variables over Infinite Residue Fields —
ONLY `hFinRes_E`, ZERO `hFinResidue`, ZERO `IsHenselianVal`!):** -/
theorem rat2_univariate_general_infinite_res_Wn
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {Q : Polynomial L} {aQ : E} (haQ : aQ ≠ 0)
    {α : Fin r → E} (hα_inj : Function.Injective α)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hQ_split : Q.map (algebraMap L E) =
      Polynomial.C aQ * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin mw → Wn p n (Localization.Away (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) Q))) :
    let G : MvPolynomial (Fin 2) L := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) Q
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) Q
  -- Stratum 1: `x ≠ 0` via Theorem 4A (`rat2_laurent_general_poly_global_infinite_res_Wn`)!
  let s0Hom : Localization.Away Q →+* AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
    AddMonoidAlgebra.singleZeroRingHom
  let φ_loc : Localization.Away G →+* AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
    IsLocalization.Away.lift G
      (g := MvPolynomial.eval₂Hom
        (s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C))
        ![AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q),
          s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X)])
      (by
        have hG_map : MvPolynomial.eval₂Hom
            (s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C))
            ![AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q),
              s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X)] G =
            s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Q) := by
          dsimp only [G]
          rw [Polynomial.hom_eval₂ (f := MvPolynomial.C) (g := MvPolynomial.eval₂Hom _ _)]
          have h1 : (MvPolynomial.eval₂Hom
              (s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C))
              ![AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q),
                s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X)]).comp MvPolynomial.C =
              s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C) := by
            apply RingHom.ext; intro c; exact MvPolynomial.eval₂Hom_C _ _ c
          have h2 : MvPolynomial.eval₂Hom
              (s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C))
              ![AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q),
                s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X)] (MvPolynomial.X (1 : Fin 2)) =
              s0Hom (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X) := by
            rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2]
          change Polynomial.eval₂ ((s0Hom.comp (algebraMap (Polynomial L) (Localization.Away Q))).comp Polynomial.C)
              ((s0Hom.comp (algebraMap (Polynomial L) (Localization.Away Q))) Polynomial.X) Q =
              (s0Hom.comp (algebraMap (Polynomial L) (Localization.Away Q))) Q
          rw [← Polynomial.hom_eval₂ (f := Polynomial.C) (g := s0Hom.comp (algebraMap (Polynomial L) (Localization.Away Q))),
              Polynomial.eval₂_C_X]
        rw [hG_map]; exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Q) Q).map _)
  let W_laur : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ)) :=
    fun i => wnMap p n φ_loc (W i)
  have hx_ne := rat2_laurent_general_poly_global_infinite_res_Wn v vE p hv_ext hHensel hHensel_E hNontriv
    hFinRes_E hr hn haQ hα_inj he_pos hQ_split W_laur
  -- Stratum 2: `x = 0` via Wave 9's `rat1_general_global_finite_union_cosets_Wn`!
  let φ_x0 : Localization.Away G →+* Localization.Away Q :=
    IsLocalization.Away.lift G
      (g := MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C)
        ![0, algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X])
      (by
        have hG_map : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C)
            ![0, algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X] G =
            algebraMap (Polynomial L) (Localization.Away Q) Q := by
          dsimp only [G]
          rw [Polynomial.hom_eval₂ (f := MvPolynomial.C) (g := MvPolynomial.eval₂Hom _ _)]
          have h1 : (MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C)
              ![0, algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X]).comp MvPolynomial.C =
              (algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C := by
            apply RingHom.ext; intro c; exact MvPolynomial.eval₂Hom_C _ _ c
          have h2 : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C)
              ![0, algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X] (MvPolynomial.X (1 : Fin 2)) =
              algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X := by
            rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, ← Polynomial.hom_eval₂ (f := Polynomial.C) (g := algebraMap (Polynomial L) (Localization.Away Q)),
              Polynomial.eval₂_C_X]
        rw [hG_map]; exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Q) Q)
  let W_x0 : Fin mw → Wn p n (Localization.Away Q) := fun i => wnMap p n φ_x0 (W i)
  have hx_0 : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (y : L) (hy : Q.eval y ≠ 0), ∀ i : Fin mw, WnEq p n (locWnEval p (W_x0 i) hy) (ξ i) := by
    obtain ⟨N, S, a, hiff⟩ := rat1_general_global_finite_union_cosets_Wn (L := L) (E := E) v vE p
      hv_ext hHensel hHensel_E hNontriv hFinRes_E hr hn haQ hα_inj he_pos hQ_split W_x0
      {y : L | Q.eval y ≠ 0} (fun _ hy => hy)
      (fun y₀ hy₀ y hball =>
        (eval_G_ball_const_val (L := L) (E := E) v vE hv_ext hr haQ he_pos hQ_split hy₀ le_rfl (by simpa using hball)).1)
    exact ⟨N, S, a, hiff⟩
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hx_ne hx_0)
  have hQ_ev : ∀ x y : L, MvPolynomial.eval ![x, y] G = Q.eval y := fun x y => by
    dsimp only [G]
    change (MvPolynomial.eval ![x, y]) (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) Q) = _
    rw [Polynomial.hom_eval₂ (f := MvPolynomial.C) (g := MvPolynomial.eval ![x, y])]
    have h1 : (MvPolynomial.eval ![x, y]).comp MvPolynomial.C = RingHom.id L := by
      apply RingHom.ext; intro c; simp
    rw [h1]; simp
  have hW_laur_ev : ∀ (x y : L) (hx : x ≠ 0) (hy : Q.eval y ≠ 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin mw),
      mvLaurent1LocWnEval p (W_laur i) hx hy = mvPolyLocWnEval p (W i) hG := fun x y hx hy hG i => by
    ext k; dsimp only [mvLaurent1LocWnEval, W_laur]; rw [coeff_wnMap, coeff_wnMap, coeff_mvPolyLocWnEval]
    have hcomp : (mvLaurent1LocEvalHom x hx y hy).comp φ_loc = mvPolyLocEvalHom ![x, y] hG := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c
        simp only [RingHom.comp_apply, φ_loc, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_C,
          mvPolyLocEvalHom, MvPolynomial.eval_C, mvLaurent1LocEvalHom]
        change mvLaurentEval ![x] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom y hy)
          (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (algebraMap (Polynomial L) (Localization.Away Q) (Polynomial.C c)))) = c
        rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]; simp [locEvalHom, IsLocalization.Away.lift_eq]
      · intro j
        simp only [RingHom.comp_apply, φ_loc, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X',
          mvPolyLocEvalHom, MvPolynomial.eval_X, mvLaurent1LocEvalHom]
        fin_cases j
        · change mvLaurentEval ![x] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom y hy)
            (AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q))) = x
          rw [AddMonoidAlgebra.mapRingHom_single, map_one, mvLaurentEval_single, Fin.prod_univ_one]; simp
        · change mvLaurentEval ![x] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom y hy)
            (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (algebraMap (Polynomial L) (Localization.Away Q) Polynomial.X))) = y
          rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]; simp [locEvalHom, IsLocalization.Away.lift_eq]
    exact congrArg (fun φ => φ ((W i).coeff k)) hcomp
  have hW_x0_ev : ∀ (y : L) (hy : Q.eval y ≠ 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0) (i : Fin mw),
      locWnEval p (W_x0 i) hy = mvPolyLocWnEval p (W i) hG := fun y hy hG i => by
    ext k; rw [coeff_locWnEval, coeff_mvPolyLocWnEval]; dsimp only [W_x0]; rw [coeff_wnMap]
    have hcomp : (locEvalHom y hy).comp φ_x0 = mvPolyLocEvalHom ![0, y] hG := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c; simp [φ_x0, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      · intro j; fin_cases j <;> simp [φ_x0, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
    exact congrArg (fun φ => φ ((W i).coeff k)) hcomp
  constructor
  · rintro (⟨x, y, hx, hy, hsol⟩ | ⟨y, hy, hsol⟩)
    · have hG : MvPolynomial.eval ![x, y] G ≠ 0 := by rw [hQ_ev]; exact hy
      exact ⟨x, y, hG, fun i => by rw [← hW_laur_ev x y hx hy hG i]; exact hsol i⟩
    · have hG : MvPolynomial.eval ![0, y] G ≠ 0 := by rw [hQ_ev]; exact hy
      exact ⟨0, y, hG, fun i => by rw [← hW_x0_ev y hy hG i]; exact hsol i⟩
  · rintro ⟨x, y, hG, hsol⟩
    have hy : Q.eval y ≠ 0 := by rw [← hQ_ev x y]; exact hG
    by_cases hx : x = 0
    · right; refine ⟨y, hy, fun i => ?_⟩
      have hG0 : MvPolynomial.eval ![0, y] G ≠ 0 := by rw [hQ_ev]; exact hy
      rw [hW_x0_ev y hy hG0 i, mvPolyLocWnEval_congr p (W i) hG0 hG (by rw [hx])]; exact hsol i
    · left; exact ⟨x, y, hx, hy, fun i => by rw [hW_laur_ev x y hx hy hG i]; exact hsol i⟩

/-- **THEOREM 4C (Global Monomial × Non-Split Binomial Curves over Infinite Residue Fields —
ALL `r_x, r_y ≥ 0`, ALL `a, b ≥ 1`, ALL `c ≠ 0`, ALL `p ≥ 2`, ALL `n ≥ 1`, ONLY `hFinRes_E`!):**
For ANY `r_x, r_y : ℕ`, `a, b ≥ 1`, `c ≠ 0` such that `X^{d₀} - frobInv p e c` (`d = gcd(a, b) = p^e d₀`)
splits into `d₀` distinct linear factors over a finite perfect extension `(E, vE)` (`hv_ext`, `hFinRes_E` ONLY,
ZERO `hFinResidue`, ZERO `IsHenselianVal`!): the global joint `W_n`-image for denominator
`G(X, Y) = X^{r_x} Y^{r_y} (Y^a - c X^b)` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_monomial_times_binomial_global_infinite_res_Wn
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r_x r_y a b e d₀ n mw : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd₀ : 1 ≤ d₀) (hn : 1 ≤ n)
    (hd_eq : Nat.gcd a b = p ^ e * d₀)
    {c : L} (hc : c ≠ 0)
    {α₀ : Fin d₀ → E} (hα₀_inj : Function.Injective α₀)
    (hsplit₀ : (Polynomial.X ^ d₀ - Polynomial.C (frobInv p e c)).map (algebraMap L E) =
      Polynomial.C (1 : E) * ∏ j : Fin d₀, (Polynomial.X - Polynomial.C (α₀ j)) ^ 1)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (0 : Fin 2) ^ r_x * MvPolynomial.X (1 : Fin 2) ^ r_y *
        (MvPolynomial.X (1 : Fin 2) ^ a - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ b)))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (0 : Fin 2) ^ r_x * MvPolynomial.X (1 : Fin 2) ^ r_y *
        (MvPolynomial.X (1 : Fin 2) ^ a - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ b)
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (0 : Fin 2) ^ r_x * MvPolynomial.X (1 : Fin 2) ^ r_y *
      (MvPolynomial.X (1 : Fin 2) ^ a - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ b)
  -- Derive `hFinRes_L` for the 1D axis Laurent strata!
  have hFinRes_L : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s := by
    obtain ⟨S_1, hS1⟩ := finite_WnL_inter_WnOE_add_wpE (L := L) (E := E) vE p hFinRes_E 1
    refine ⟨S_1.image (fun A => A.coeff ⟨0, Nat.zero_lt_one⟩), fun u hu => ?_⟩
    obtain ⟨A, hA_mem, hA_eq⟩ := hS1 (wnTeich p 1 u)
      ⟨wnTeich p 1 (algebraMap L E u), fun i => by
        rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩, coeff_wnTeich]; simp
        exact (ns_hasValGe_iff_ext v vE hv_ext).mp hu,
       by rw [wnMap_teich]; exact wnEq_refl p _⟩
    refine ⟨A.coeff ⟨0, Nat.zero_lt_one⟩, Finset.mem_image_of_mem _ hA_mem, ?_⟩
    obtain ⟨U, hU⟩ := hA_eq
    have h0 := congrArg (fun X => X.coeff ⟨0, Nat.zero_lt_one⟩) hU
    rw [coeff_zero_sub p Nat.zero_lt_one, coeff_zero_wp p Nat.zero_lt_one, coeff_wnTeich] at h0
    simp only [↓reduceIte] at h0; exact ⟨U.coeff ⟨0, Nat.zero_lt_one⟩, h0⟩
  -- Stratum 1: `(Lˣ)²` via Bezout monomial automorphism to `G_U(U) = U * (U^{d₀} - frobInv p e c)`!
  let d : ℕ := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (by omega)
  let a' : ℕ := a / d
  let b' : ℕ := b / d
  have ha_eq : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : Nat.Coprime a' b' := by
    have := Nat.gcd_div (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    rwa [Nat.div_self hd_pos] at this
  let u_bez : ℤ := Nat.gcdA a' b'
  let w_bez : ℤ := -Nat.gcdB a' b'
  have hbez : (a' : ℤ) * u_bez - (b' : ℤ) * w_bez = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab a' b'
    rw [hcop.gcd_eq_one, Nat.cast_one] at h1
    dsimp only [u_bez, w_bez]; linarith
  let c₀ : L := frobInv p e c
  have hc₀_ne : c₀ ≠ 0 := fun h0 => hc ((frobInv p e).injective (by simpa [c₀] using h0))
  let Q₀ : Polynomial L := Polynomial.X ^ d₀ - Polynomial.C c₀
  let G_U : Polynomial L := Polynomial.X * Q₀
  -- Roots of `G_U.map ι` are `0` and `α₀ j` (`d₀ + 1` distinct roots in `E`)!
  have hα₀_ne0 : ∀ j : Fin d₀, α₀ j ≠ 0 := fun j h0 => by
    have hev0 : (Q₀.map (algebraMap L E)).eval 0 = -(algebraMap L E c₀) := by
      dsimp only [Q₀]; rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      simp [zero_pow (by omega : d₀ ≠ 0)]
    have hev0' : (Q₀.map (algebraMap L E)).eval 0 = 0 := by
      rw [hsplit₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α₀ j)) ^ 1).eval 0 = 0 := by simp [h0]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    rw [hev0] at hev0'
    exact hc₀_ne ((algebraMap L E).injective (by simpa using neg_eq_zero.mp hev0'))
  let α_all : Fin (d₀ + 1) → E := Fin.cons 0 α₀
  have hα_inj : Function.Injective α_all := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro _; rfl
    · intro hij; exfalso; exact hα₀_ne0 j' (by simpa [α_all] using hij.symm)
    · intro hij; exfalso; exact hα₀_ne0 i' (by simpa [α_all] using hij)
    · intro hij; exact congrArg Fin.succ (hα₀_inj (by simpa [α_all] using hij))
  have hGU_split : G_U.map (algebraMap L E) =
      Polynomial.C (1 : E) * ∏ j : Fin (d₀ + 1), (Polynomial.X - Polynomial.C (α_all j)) ^ 1 := by
    dsimp only [G_U]
    rw [Polynomial.map_mul, Polynomial.map_X, hsplit₀, Fin.prod_univ_succ]
    simp only [α_all, Fin.cons_zero, Fin.cons_succ, map_zero, sub_zero, pow_one, map_one, one_mul]
  -- Construct pullback `φ_tor : Localization.Away G →+* AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)`!
  have hu_unit_loc : IsUnit (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X) := by
    have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_U) G_U
    dsimp only [G_U] at h1; rw [map_mul] at h1; exact isUnit_of_mul_isUnit_left h1
  have hQ₀_unit_loc : IsUnit (algebraMap (Polynomial L) (Localization.Away G_U) Q₀) := by
    have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_U) G_U
    dsimp only [G_U] at h1; rw [map_mul] at h1; exact isUnit_of_mul_isUnit_right h1
  let uU : (Localization.Away G_U)ˣ := hu_unit_loc.unit
  let s0Hom : Localization.Away G_U →+* AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) :=
    AddMonoidAlgebra.singleZeroRingHom
  let X_img : AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) :=
    AddMonoidAlgebra.single ![(a' : ℤ)] ((uU ^ w_bez : (Localization.Away G_U)ˣ) : Localization.Away G_U)
  let Y_img : AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) :=
    AddMonoidAlgebra.single ![(b' : ℤ)] ((uU ^ u_bez : (Localization.Away G_U)ˣ) : Localization.Away G_U)
  let ψ_base : MvPolynomial (Fin 2) L →+* AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) :=
    MvPolynomial.eval₂Hom (s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C))
      ![X_img, Y_img]
  have hsingle_unit : ∀ (k : ℤ) (vU : (Localization.Away G_U)ˣ),
      IsUnit (AddMonoidAlgebra.single ![k] (vU : Localization.Away G_U) : AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)) :=
    fun k vU => isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single ![-k] ((vU⁻¹ : (Localization.Away G_U)ˣ) : Localization.Away G_U), by
      rw [AddMonoidAlgebra.single_mul_single, Units.mul_inv]
      have hz : ![k] + ![-k] = (0 : Fin 1 → ℤ) := by funext j; rw [Subsingleton.elim j 0]; simp
      rw [hz]; rfl⟩
  have hψ_G_unit : IsUnit (ψ_base G) := by
    have hX_pow : X_img ^ b = AddMonoidAlgebra.single ![(b : ℤ) * (a' : ℤ)]
        ((uU ^ ((b : ℤ) * w_bez) : (Localization.Away G_U)ˣ) : Localization.Away G_U) := by
      dsimp only [X_img]; rw [AddMonoidAlgebra.single_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      congr 1
      · funext j; rw [Subsingleton.elim j 0]; simp
      · congr 2; ring
    have hY_pow : Y_img ^ a = AddMonoidAlgebra.single ![(a : ℤ) * (b' : ℤ)]
        ((uU ^ ((a : ℤ) * u_bez) : (Localization.Away G_U)ˣ) : Localization.Away G_U) := by
      dsimp only [Y_img]; rw [AddMonoidAlgebra.single_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      congr 1
      · funext j; rw [Subsingleton.elim j 0]; simp
      · congr 2; ring
    have hexp_s : (a : ℤ) * (b' : ℤ) = (b : ℤ) * (a' : ℤ) := by
      have : a * b' = b * a' := by rw [← ha_eq, ← hb_eq]; ring
      exact_mod_cast this
    have hexp_u : (a : ℤ) * u_bez = (b : ℤ) * w_bez + (d : ℤ) := by
      have ha_z : (a : ℤ) = (d : ℤ) * (a' : ℤ) := by exact_mod_cast ha_eq.symm
      have hb_z : (b : ℤ) = (d : ℤ) * (b' : ℤ) := by exact_mod_cast hb_eq.symm
      rw [ha_z, hb_z]; nlinarith [hbez]
    have hbin_eq : Y_img ^ a - s0Hom (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C c)) * X_img ^ b =
        AddMonoidAlgebra.single ![(b : ℤ) * (a' : ℤ)]
          ((uU ^ ((b : ℤ) * w_bez) : (Localization.Away G_U)ˣ) : Localization.Away G_U) *
        s0Hom (algebraMap (Polynomial L) (Localization.Away G_U) (Q₀ ^ (p ^ e))) := by
      rw [hY_pow, hX_pow, hexp_s, hexp_u, zpow_add, Units.val_mul, zpow_natCast]
      have hQd : (Q₀ ^ (p ^ e) : Polynomial L) = Polynomial.X ^ d - Polynomial.C c := by
        dsimp only [Q₀, c₀]; rw [sub_pow_char_pow, ← pow_mul, ← map_pow, frobInv_pow_p_iter,
          show d₀ * p ^ e = d by rw [mul_comm, ← hd_eq]]
      rw [hQd, map_sub, map_pow, map_sub, map_pow]
      have huU_val : (uU : Localization.Away G_U) = algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X :=
        hu_unit_loc.unit_spec
      rw [Units.val_pow_eq_pow_val, huU_val]
      have hs0_eq : ∀ a : Localization.Away G_U, s0Hom a = AddMonoidAlgebra.single (0 : Fin 1 → ℤ) a := fun _ => rfl
      rw [hs0_eq, hs0_eq, AddMonoidAlgebra.single_pow, nsmul_zero, mul_sub,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, zero_add, add_zero,
          mul_comm (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C c))]
    dsimp only [G, ψ_base]
    rw [map_mul, map_mul, map_sub, map_mul, map_pow, map_pow, map_pow, map_pow,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
    rw [hbin_eq]
    refine ((hsingle_unit (a' : ℤ) (uU ^ w_bez)).pow r_x).mul ((hsingle_unit (b' : ℤ) (uU ^ u_bez)).pow r_y) |>.mul ?_
    exact (hsingle_unit ((b : ℤ) * (a' : ℤ)) (uU ^ ((b : ℤ) * w_bez))).mul
      ((by rw [map_pow]; exact hQ₀_unit_loc.pow (p ^ e) : IsUnit (algebraMap (Polynomial L) (Localization.Away G_U) (Q₀ ^ p ^ e))).map s0Hom)
  let φ_tor : Localization.Away G →+* AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) :=
    IsLocalization.Away.lift G hψ_G_unit
  let W_tor : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)) :=
    fun i => wnMap p n φ_tor (W i)
  have htor := rat2_laurent_general_poly_global_infinite_res_Wn v vE p hv_ext hHensel hHensel_E hNontriv
    hFinRes_E (by omega : 1 ≤ d₀ + 1) hn one_ne_zero hα_inj (fun _ => le_rfl) hGU_split W_tor
  -- Stratum 2: Axis `x = 0, y ≠ 0` (nonempty iff `r_x = 0`, where `G(0, y) = y^{r_y + a}`!)
  have hx0_axis : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (y : L) (_ : y ≠ 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    by_cases hrx : r_x = 0
    · let D1 : Set (Fin 1 → L) := {q | q 0 ≠ 0}
      let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![(1 : ℤ)] 1]
      have hdom : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_x0 G) D1 := by
        have haev : MvPolynomial.aeval ψ_x0 G = AddMonoidAlgebra.single ![(r_y + a : ℤ)] (1 : L) := by
          dsimp only [G, ψ_x0]; rw [hrx, pow_zero, one_mul, map_mul, map_sub, map_mul, map_pow, map_pow, map_pow,
            MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by omega : b ≠ 0), mul_zero, sub_zero]
          rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_pow, mul_one]
          congr 1; funext j; rw [Subsingleton.elim j 0]; simp
        rw [haev]; exact isTermwiseMonomialDom_single v one_ne_zero _ D1
      have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes_L hn G ψ_x0
        (MvPolynomial.aeval ψ_x0 G) 1 1 (by rw [mul_one, pow_one]) D1
        (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq)
        (fun q₀ hq₀ q hb => (ns_addVal_eq_of_ball v (fun j => by rw [Subsingleton.elim j 0]; exact hq₀) hb 0).1) hdom W
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
      have hpt : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, q 0] := fun q => by
        funext i; fin_cases i
        · simp [ψ_x0, mvLaurentEval]
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
      constructor
      · rintro ⟨q, hq, hG1, hsol⟩
        have hG2 : MvPolynomial.eval ![0, q 0] G ≠ 0 := by rwa [← hpt q]
        exact ⟨q 0, hq, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt q)]; exact hsol i⟩
      · rintro ⟨y, hy, hG2, hsol⟩
        have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![y] (ψ_x0 i)) G ≠ 0 := by rwa [hpt ![y]]
        exact ⟨![y], hy, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG2 (by rw [hpt ![y]]; rfl)]; exact hsol i⟩
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      exact ⟨False.elim, fun ⟨y, _, hG, _⟩ => hG (by dsimp only [G]; simp [zero_pow hrx])⟩
  -- Stratum 3: Axis `y = 0, x ≠ 0` (nonempty iff `r_y = 0`, where `G(x, 0) = -c * x^{r_x + b}`!)
  have hy0_axis : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x : L) (_ : x ≠ 0) (hG : MvPolynomial.eval ![x, 0] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    by_cases hry : r_y = 0
    · let D1 : Set (Fin 1 → L) := {q | q 0 ≠ 0}
      let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![(1 : ℤ)] 1, 0]
      have hdom : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_y0 G) D1 := by
        have haev : MvPolynomial.aeval ψ_y0 G = AddMonoidAlgebra.single ![(r_x + b : ℤ)] (-c) := by
          dsimp only [G, ψ_y0]; rw [hry, pow_zero, mul_one, map_mul, map_sub, map_mul, map_pow, map_pow, map_pow,
            MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by omega : a ≠ 0), zero_sub]
          rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, one_pow, one_pow, mul_neg]
          change -(AddMonoidAlgebra.single _ 1 * (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) c * AddMonoidAlgebra.single _ 1)) = _
          rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.single_neg,
              zero_add, one_mul, mul_one]
          congr 1; funext j; rw [Subsingleton.elim j 0]; simp
        rw [haev]; exact isTermwiseMonomialDom_single v (neg_ne_zero.mpr hc) _ D1
      have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes_L hn G ψ_y0
        (MvPolynomial.aeval ψ_y0 G) 1 1 (by rw [mul_one, pow_one]) D1
        (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq)
        (fun q₀ hq₀ q hb => (ns_addVal_eq_of_ball v (fun j => by rw [Subsingleton.elim j 0]; exact hq₀) hb 0).1) hdom W
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
      have hpt : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_y0 i)) = ![q 0, 0] := fun q => by
        funext i; fin_cases i
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
        · simp [ψ_y0, mvLaurentEval]
      constructor
      · rintro ⟨q, hq, hG1, hsol⟩
        have hG2 : MvPolynomial.eval ![q 0, 0] G ≠ 0 := by rwa [← hpt q]
        exact ⟨q 0, hq, hG2, fun i => by rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (hpt q)]; exact hsol i⟩
      · rintro ⟨x, hx, hG2, hsol⟩
        have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x] (ψ_y0 i)) G ≠ 0 := by rwa [hpt ![x]]
        exact ⟨![x], hx, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG2 (by rw [hpt ![x]]; rfl)]; exact hsol i⟩
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      exact ⟨False.elim, fun ⟨x, _, hG, _⟩ => hG (by dsimp only [G]; simp [zero_pow hry])⟩
  -- Combine Torus (`x ≠ 0, y ≠ 0`) ∨ Axis `x = 0` ∨ Axis `y = 0` (`(0, 0)` has `G(0, 0) = 0`)!
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
    (isFiniteUnionAffineCosetsWn_or p htor (isFiniteUnionAffineCosetsWn_or p hx0_axis hy0_axis))
  have htor_ev : ∀ (s t : L) (hs : s ≠ 0) (ht : G_U.eval t ≠ 0),
      let x := s ^ (a' : ℤ) * t ^ w_bez
      let y := s ^ (b' : ℤ) * t ^ u_bez
      MvPolynomial.eval ![x, y] G ≠ 0 ∧
      ∀ (hG : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin mw),
        mvLaurent1LocWnEval p (W_tor i) hs ht = mvPolyLocWnEval p (W i) hG := fun s t hs ht => by
    have ht0 : t ≠ 0 := fun h0 => ht (by dsimp only [G_U]; simp [h0])
    have hQt : Q₀.eval t ≠ 0 := fun h0 => ht (by dsimp only [G_U]; simp [h0])
    let x : L := s ^ (a' : ℤ) * t ^ w_bez
    let y : L := s ^ (b' : ℤ) * t ^ u_bez
    have hx_ne : x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht0)
    have hy_ne : y ≠ 0 := mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht0)
    have hloc_uU : locEvalHom t ht (uU : Localization.Away G_U) = t := by
      have h1 := hu_unit_loc.unit_spec
      change locEvalHom t ht (uU : Localization.Away G_U) = t
      rw [h1]; simp [locEvalHom, IsLocalization.Away.lift_eq]
    have hloc_uU_zpow : ∀ m : ℤ, locEvalHom t ht ((uU ^ m : (Localization.Away G_U)ˣ) : Localization.Away G_U) = t ^ m := fun m => by
      have h1 : (Units.map (locEvalHom t ht).toMonoidHom uU : Lˣ) ^ m =
          Units.map (locEvalHom t ht).toMonoidHom (uU ^ m) := (map_zpow _ uU m).symm
      have h2 := congrArg Units.val h1
      rw [Units.val_zpow_eq_zpow_val] at h2
      change (Units.map (locEvalHom t ht).toMonoidHom (uU ^ m) : L) = t ^ m
      rw [← h2]; simp [hloc_uU]
    have hcomp_base : ∀ f : MvPolynomial (Fin 2) L,
        mvLaurent1LocEvalHom s hs t ht (ψ_base f) = MvPolynomial.eval ![x, y] f := fun f => by
      have hhom : (mvLaurent1LocEvalHom s hs t ht).comp ψ_base = MvPolynomial.eval ![x, y] := by
        apply MvPolynomial.ringHom_ext'
        · apply RingHom.ext; intro r₀
          simp only [RingHom.comp_apply, ψ_base, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C, mvLaurent1LocEvalHom]
          change mvLaurentEval ![s] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom t ht)
            (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀)))) = r₀
          rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]; simp [locEvalHom, IsLocalization.Away.lift_eq]
        · intro j
          simp only [RingHom.comp_apply, ψ_base, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, mvLaurent1LocEvalHom]
          fin_cases j
          · change mvLaurentEval ![s] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom t ht) X_img) = x
            dsimp only [X_img]; rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single, Fin.prod_univ_one]
            simp only [Matrix.cons_val_zero, hloc_uU_zpow]; dsimp only [x]; ring
          · change mvLaurentEval ![s] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom t ht) Y_img) = y
            dsimp only [Y_img]; rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single, Fin.prod_univ_one]
            simp only [Matrix.cons_val_zero, hloc_uU_zpow]; dsimp only [y]; ring
      exact congrArg (fun φ => φ f) hhom
    have hG_ne_xy : MvPolynomial.eval ![x, y] G ≠ 0 := by
      rw [← hcomp_base G]; exact (hψ_G_unit.map (mvLaurent1LocEvalHom s hs t ht)).ne_zero
    refine ⟨hG_ne_xy, fun hG i => ?_⟩
    ext k; dsimp only [mvLaurent1LocWnEval, W_tor]; rw [coeff_wnMap, coeff_wnMap, coeff_mvPolyLocWnEval]
    have hcomp : (mvLaurent1LocEvalHom s hs t ht).comp φ_tor = mvPolyLocEvalHom ![x, y] hG := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply RingHom.ext; intro f
      simp only [RingHom.comp_apply, φ_tor, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      exact hcomp_base f
    exact congrArg (fun φ => φ ((W i).coeff k)) hcomp
  constructor
  · rintro (⟨s, t, hs, ht, hsol⟩ | (⟨y, _, hG, hsol⟩ | ⟨x, _, hG, hsol⟩))
    · obtain ⟨hG, hev⟩ := htor_ev s t hs ht
      exact ⟨_, _, hG, fun i => by rw [← hev hG i]; exact hsol i⟩
    · exact ⟨0, y, hG, hsol⟩
    · exact ⟨x, 0, hG, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exfalso; apply hG; rw [hx, hy]
        simp [zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0)]
      · right; left
        have hG0 : MvPolynomial.eval ![0, y] G ≠ 0 := by
          have hpt : ![0, y] = ![x, y] := by rw [hx]
          rwa [hpt]
        exact ⟨y, hy, hG0, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG0 hG (by rw [hx])]; exact hsol i⟩
    · by_cases hy : y = 0
      · right; right
        have hG0 : MvPolynomial.eval ![x, 0] G ≠ 0 := by
          have hpt : ![x, 0] = ![x, y] := by rw [hy]
          rwa [hpt]
        exact ⟨x, hx, hG0, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG0 hG (by rw [hy])]; exact hsol i⟩
      · left
        let s : L := x ^ u_bez * y ^ (-w_bez)
        let t : L := x ^ (-(b' : ℤ)) * y ^ (a' : ℤ)
        have hs : s ≠ 0 := mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy)
        have ht0 : t ≠ 0 := mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy)
        have hx_rec : s ^ (a' : ℤ) * t ^ w_bez = x := by
          dsimp only [s, t]
          rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
          calc x ^ (u_bez * (a' : ℤ)) * y ^ (-w_bez * (a' : ℤ)) * (x ^ (-(b' : ℤ) * w_bez) * y ^ ((a' : ℤ) * w_bez))
              = (x ^ (u_bez * (a' : ℤ)) * x ^ (-(b' : ℤ) * w_bez)) *
                (y ^ (-w_bez * (a' : ℤ)) * y ^ ((a' : ℤ) * w_bez)) := by ring
            _ = x ^ (u_bez * (a' : ℤ) + -(b' : ℤ) * w_bez) * y ^ (-w_bez * (a' : ℤ) + (a' : ℤ) * w_bez) := by
                rw [← zpow_add₀ hx, ← zpow_add₀ hy]
            _ = x := by
                rw [show u_bez * (a' : ℤ) + -(b' : ℤ) * w_bez = 1 by linarith [hbez],
                    show -w_bez * (a' : ℤ) + (a' : ℤ) * w_bez = 0 by ring]; simp
        have hy_rec : s ^ (b' : ℤ) * t ^ u_bez = y := by
          dsimp only [s, t]
          rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
          calc x ^ (u_bez * (b' : ℤ)) * y ^ (-w_bez * (b' : ℤ)) * (x ^ (-(b' : ℤ) * u_bez) * y ^ ((a' : ℤ) * u_bez))
              = (x ^ (u_bez * (b' : ℤ)) * x ^ (-(b' : ℤ) * u_bez)) *
                (y ^ (-w_bez * (b' : ℤ)) * y ^ ((a' : ℤ) * u_bez)) := by ring
            _ = x ^ (u_bez * (b' : ℤ) + -(b' : ℤ) * u_bez) * y ^ (-w_bez * (b' : ℤ) + (a' : ℤ) * u_bez) := by
                rw [← zpow_add₀ hx, ← zpow_add₀ hy]
            _ = y := by
                rw [show u_bez * (b' : ℤ) + -(b' : ℤ) * u_bez = 0 by ring,
                    show -w_bez * (b' : ℤ) + (a' : ℤ) * u_bez = 1 by linarith [hbez]]; simp
        have ht : G_U.eval t ≠ 0 := by
          dsimp only [G_U, Q₀]; rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          apply mul_ne_zero ht0; intro h0
          have htd : t ^ d = c := by
            have h1 : (t ^ d₀ - c₀) ^ (p ^ e) = 0 := by rw [h0, zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
            rw [sub_pow_char_pow, ← pow_mul, show d₀ * p ^ e = d by rw [mul_comm, ← hd_eq]] at h1
            have hc0p : c₀ ^ (p ^ e) = c := frobInv_pow_p_iter p e c
            rw [hc0p] at h1; exact sub_eq_zero.mp h1
          have hya : y ^ a = c * x ^ b := by
            have htd_eq : (t : L) ^ (d : ℤ) = y ^ (a : ℤ) * x ^ (-(b : ℤ)) := by
              dsimp only [t]; rw [mul_zpow, ← zpow_mul, ← zpow_mul]
              have ha_z : (a' : ℤ) * (d : ℤ) = (a : ℤ) := by exact_mod_cast (mul_comm a' d).trans ha_eq
              have hb_z : -(b' : ℤ) * (d : ℤ) = -(b : ℤ) := by
                have : (b' : ℤ) * (d : ℤ) = (b : ℤ) := by exact_mod_cast (mul_comm b' d).trans hb_eq
                linarith
              rw [ha_z, hb_z]; ring
            rw [zpow_natCast, htd, zpow_natCast, zpow_neg, zpow_natCast] at htd_eq
            have hxb : x ^ b ≠ 0 := pow_ne_zero b hx
            have := congrArg (· * x ^ b) htd_eq
            rw [mul_assoc, inv_mul_cancel₀ hxb, mul_one] at this; exact this.symm
          apply hG; simp [hya]
        obtain ⟨hG_rec, hev⟩ := htor_ev s t hs ht
        refine ⟨s, t, hs, ht, fun i => ?_⟩
        rw [hev hG_rec i, mvPolyLocWnEval_congr p (W i) hG_rec hG (by rw [hx_rec, hy_rec])]; exact hsol i

/-- **COROLLARY 4D (Non-Split General Binomial Curves `Y^a - c X^b` over Infinite Residue Fields —
Removes Wave 10's Splitting Hypothesis! ONLY `hFinRes_E`, ZERO `hFinResidue`, ZERO `IsHenselianVal`!):** -/
theorem rat2_binomial_curve_general_infinite_res_Wn
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {a b e d₀ n mw : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd₀ : 1 ≤ d₀) (hn : 1 ≤ n)
    (hd_eq : Nat.gcd a b = p ^ e * d₀)
    {c : L} (hc : c ≠ 0)
    {α₀ : Fin d₀ → E} (hα₀_inj : Function.Injective α₀)
    (hsplit₀ : (Polynomial.X ^ d₀ - Polynomial.C (frobInv p e c)).map (algebraMap L E) =
      Polynomial.C (1 : E) * ∏ j : Fin d₀, (Polynomial.X - Polynomial.C (α₀ j)) ^ 1)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ a - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ b))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) ^ a - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ b) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  let G : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ a - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ b
  let G' : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) ^ 0 * MvPolynomial.X (1 : Fin 2) ^ 0 * G
  have hGG' : G = G' := by dsimp only [G, G']; simp
  let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)]
  have hdiv : MvPolynomial.bind₁ ψ_id G * MvPolynomial.C 1 = G' ^ 1 := by
    rw [map_one, mul_one, pow_one, hGG']
    have hψ : ψ_id = MvPolynomial.X := by funext j; fin_cases j <;> rfl
    rw [hψ, MvPolynomial.bind₁_X_left]; rfl
  refine rat2_mvPolyLoc_bijection_Wn p ψ_id 1 one_ne_zero hdiv id (fun x y => by simp [ψ_id]) W ?_
  exact rat2_monomial_times_binomial_global_infinite_res_Wn v vE p hv_ext hHensel hHensel_E hNontriv
    hFinRes_E ha hb hd₀ hn hd_eq hc hα₀_inj hsplit₀ _

/-- **COROLLARY 4E.1 (ALL Global `A_k` Singularities `Y² - c X^{k+1}` over Infinite Residue Fields!):** -/
theorem rat2_ADE_Ak_infinite_res_Wn
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {k e d₀ n mw : ℕ} (hd₀ : 1 ≤ d₀) (hn : 1 ≤ n)
    (hd_eq : Nat.gcd 2 (k + 1) = p ^ e * d₀)
    {c : L} (hc : c ≠ 0)
    {α₀ : Fin d₀ → E} (hα₀_inj : Function.Injective α₀)
    (hsplit₀ : (Polynomial.X ^ d₀ - Polynomial.C (frobInv p e c)).map (algebraMap L E) =
      Polynomial.C (1 : E) * ∏ j : Fin d₀, (Polynomial.X - Polynomial.C (α₀ j)) ^ 1)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ (k + 1)))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ (k + 1)) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) :=
  rat2_binomial_curve_general_infinite_res_Wn v vE p hv_ext hHensel hHensel_E hNontriv hFinRes_E
    (by decide) (Nat.succ_pos k) hd₀ hn hd_eq hc hα₀_inj hsplit₀ W

/-- **COROLLARY 4E.2 (ALL Global `D_k` Singularities `X (Y² - c X^{k-2})` over Infinite Residue Fields!):** -/
theorem rat2_ADE_Dk_infinite_res_Wn
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {k e d₀ n mw : ℕ} (hk : 4 ≤ k) (hd₀ : 1 ≤ d₀) (hn : 1 ≤ n)
    (hd_eq : Nat.gcd 2 (k - 2) = p ^ e * d₀)
    {c : L} (hc : c ≠ 0)
    {α₀ : Fin d₀ → E} (hα₀_inj : Function.Injective α₀)
    (hsplit₀ : (Polynomial.X ^ d₀ - Polynomial.C (frobInv p e c)).map (algebraMap L E) =
      Polynomial.C (1 : E) * ∏ j : Fin d₀, (Polynomial.X - Polynomial.C (α₀ j)) ^ 1)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ (k - 2))))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ (k - 2))) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ (k - 2))
  let G' : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 0 *
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ (k - 2))
  let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)]
  have hdiv : MvPolynomial.bind₁ ψ_id G * MvPolynomial.C 1 = G' ^ 1 := by
    rw [map_one, mul_one, pow_one]
    have hψ : ψ_id = MvPolynomial.X := by funext j; fin_cases j <;> rfl
    rw [hψ, MvPolynomial.bind₁_X_left]; dsimp only [G, G']; simp
  refine rat2_mvPolyLoc_bijection_Wn p ψ_id 1 one_ne_zero hdiv id (fun x y => by simp [ψ_id]) W ?_
  exact rat2_monomial_times_binomial_global_infinite_res_Wn v vE p hv_ext hHensel hHensel_E hNontriv
    hFinRes_E (by decide) (by omega) hd₀ hn hd_eq hc hα₀_inj hsplit₀ _

/-- **COROLLARY 4E.3 (Global `E_6` Singularity `Y³ - c X⁴` over Infinite Residue Fields —
ALL `p ≥ 2`, ALL `n ≥ 1`, ALL `c ≠ 0`, ZERO Field Extension, ONLY `hFinRes`!):** -/
theorem rat2_ADE_E6_infinite_res_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) {c : L} (hc : c ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ 3 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 4))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) ^ 3 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 4) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) :=
  rat2_binomial_curve_general_infinite_res_Wn (L := L) (E := L) v v p (fun _ => rfl) hHensel hHensel
    hNontriv hFinRes (e := 0) (d₀ := 1) (by decide) (by decide) (by decide) hn (by simp) hc
    (α₀ := fun _ => c) (fun i j _ => Subsingleton.elim i j)
    (by simp only [pow_one, Fin.prod_univ_one, map_one, one_mul, frobInv_zero,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl) W

/-- **COROLLARY 4E.4 (Global `E_7` Singularity `Y (Y² - c X³)` over Infinite Residue Fields —
ALL `p ≥ 2`, ALL `n ≥ 1`, ALL `c ≠ 0`, ZERO Field Extension, ONLY `hFinRes`!):** -/
theorem rat2_ADE_E7_infinite_res_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) {c : L} (hc : c ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3)))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3)) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3)
  let G' : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (0 : Fin 2) ^ 0 * MvPolynomial.X (1 : Fin 2) ^ 1 *
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3)
  let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)]
  have hdiv : MvPolynomial.bind₁ ψ_id G * MvPolynomial.C 1 = G' ^ 1 := by
    rw [map_one, mul_one, pow_one]
    have hψ : ψ_id = MvPolynomial.X := by funext j; fin_cases j <;> rfl
    rw [hψ, MvPolynomial.bind₁_X_left]; dsimp only [G, G']; simp
  refine rat2_mvPolyLoc_bijection_Wn p ψ_id 1 one_ne_zero hdiv id (fun x y => by simp [ψ_id]) W ?_
  exact rat2_monomial_times_binomial_global_infinite_res_Wn (L := L) (E := L) v v p (fun _ => rfl)
    hHensel hHensel hNontriv hFinRes (e := 0) (d₀ := 1) (by decide) (by decide) (by decide) hn (by simp) hc
    (α₀ := fun _ => c) (fun i j _ => Subsingleton.elim i j)
    (by simp only [pow_one, Fin.prod_univ_one, map_one, one_mul, frobInv_zero,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl) _

/-- **COROLLARY 4E.5 (Global `E_8` Singularity `Y³ - c X⁵` over Infinite Residue Fields —
ALL `p ≥ 2`, ALL `n ≥ 1`, ALL `c ≠ 0`, ZERO Field Extension, ONLY `hFinRes`!):** -/
theorem rat2_ADE_E8_infinite_res_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) {c : L} (hc : c ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ 3 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 5))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) ^ 3 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 5) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) :=
  rat2_binomial_curve_general_infinite_res_Wn (L := L) (E := L) v v p (fun _ => rfl) hHensel hHensel
    hNontriv hFinRes (e := 0) (d₀ := 1) (by decide) (by decide) (by decide) hn (by simp) hc
    (α₀ := fun _ => c) (fun i j _ => Subsingleton.elim i j)
    (by simp only [pow_one, Fin.prod_univ_one, map_one, one_mul, frobInv_zero,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl) W

end NSMainAndADE

end InfiniteResidueNonSplitAndADE

/-! ## Section 5: Constructive Char-2 Artin–Schreier Extensions, All-Prime Defect Flooding, Char-2 Conics, & Wild Additive Weierstrass Analysis -/

section WildDefectFloodingAndChar2Curves

/-! ### Part 5A: Constructive Char-2 Artin–Schreier Quadratic Extension `(ASQuadExt L γ, asQuadVal)` & All-Prime Defect Tower / `W₁` Flooding -/

section ASQuadExtCore

/-- Explicit constructive degree-2 Artin–Schreier extension `L[θ] / (θ² + θ + γ)` over `L`,
represented as pairs `a + b · θ` with multiplication `(a, b) * (c, d) = (ac + γbd, ad + bc + bd)`. -/
@[ext]
structure ASQuadExt (L : Type*) (γ : L) where
  fst : L
  snd : L

namespace ASQuadExt

section CommRingInst

variable {L : Type*} [CommRing L] {γ : L}

instance : Zero (ASQuadExt L γ) := ⟨⟨0, 0⟩⟩
instance : One (ASQuadExt L γ) := ⟨⟨1, 0⟩⟩
instance : Add (ASQuadExt L γ) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (ASQuadExt L γ) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (ASQuadExt L γ) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (ASQuadExt L γ) :=
  ⟨fun x y => ⟨x.fst * y.fst + γ * x.snd * y.snd,
    x.fst * y.snd + x.snd * y.fst + x.snd * y.snd⟩⟩

@[simp] lemma zero_fst : (0 : ASQuadExt L γ).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : ASQuadExt L γ).snd = 0 := rfl
@[simp] lemma one_fst : (1 : ASQuadExt L γ).fst = 1 := rfl
@[simp] lemma one_snd : (1 : ASQuadExt L γ).snd = 0 := rfl
@[simp] lemma add_fst (x y : ASQuadExt L γ) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : ASQuadExt L γ) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : ASQuadExt L γ) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : ASQuadExt L γ) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : ASQuadExt L γ) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd (x y : ASQuadExt L γ) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma mul_fst (x y : ASQuadExt L γ) :
    (x * y).fst = x.fst * y.fst + γ * x.snd * y.snd := rfl
@[simp] lemma mul_snd (x y : ASQuadExt L γ) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst + x.snd * y.snd := rfl

instance : CommRing (ASQuadExt L γ) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical ring embedding `L →+* ASQuadExt L γ`, sending `a ↦ (a, 0)`. -/
def ofBase : L →+* ASQuadExt L γ where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : SMul L (ASQuadExt L γ) := ⟨fun r z => ⟨r * z.fst, r * z.snd⟩⟩

@[simp] lemma smul_fst (r : L) (z : ASQuadExt L γ) : (r • z).fst = r * z.fst := rfl
@[simp] lemma smul_snd (r : L) (z : ASQuadExt L γ) : (r • z).snd = r * z.snd := rfl

instance : Algebra L (ASQuadExt L γ) where
  algebraMap := ofBase
  smul := (· • ·)
  commutes' r z := by ext <;> simp [ofBase] <;> ring
  smul_def' r z := by ext <;> simp [ofBase]

@[simp] lemma algebraMap_fst (a : L) : (algebraMap L (ASQuadExt L γ) a).fst = a := rfl
@[simp] lemma algebraMap_snd (a : L) : (algebraMap L (ASQuadExt L γ) a).snd = 0 := rfl

lemma algebraMap_injective : Function.Injective (algebraMap L (ASQuadExt L γ)) := by
  intro a b h
  exact congrArg ASQuadExt.fst h

/-- Explicit `L`-linear equivalence `ASQuadExt L γ ≃ₗ[L] (Fin 2 → L)`. -/
def equivFin2 : ASQuadExt L γ ≃ₗ[L] (Fin 2 → L) where
  toFun z := ![z.fst, z.snd]
  invFun f := ⟨f 0, f 1⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  left_inv z := by ext <;> simp
  right_inv f := by ext i; fin_cases i <;> simp

instance : Module.Finite L (ASQuadExt L γ) :=
  Module.Finite.equiv equivFin2.symm

lemma finrank_eq_two {K : Type*} [Field K] (γ : K) :
    Module.finrank K (ASQuadExt K γ) = 2 := by
  rw [LinearEquiv.finrank_eq (equivFin2 (L := K) (γ := γ)), Module.finrank_fin_fun]

/-- The distinguished Artin–Schreier generator `θ = (0, 1)` satisfying `θ² = θ + γ`. -/
def gen : ASQuadExt L γ := ⟨0, 1⟩

@[simp] lemma gen_fst : (gen : ASQuadExt L γ).fst = 0 := rfl
@[simp] lemma gen_snd : (gen : ASQuadExt L γ).snd = 1 := rfl

lemma eq_algebraMap_add_mul_gen (z : ASQuadExt L γ) :
    z = algebraMap L (ASQuadExt L γ) z.fst + algebraMap L (ASQuadExt L γ) z.snd * gen := by
  ext <;> simp

/-- Norm map `N(a, b) = a² + ab + γb²` from `ASQuadExt L γ` to `L`. -/
def norm (z : ASQuadExt L γ) : L :=
  z.fst ^ 2 + z.fst * z.snd + γ * z.snd ^ 2

/-- Galois involution `σ(a + bθ) = a + b(θ + 1) = (a + b) + bθ`. -/
def conj (z : ASQuadExt L γ) : ASQuadExt L γ :=
  ⟨z.fst + z.snd, z.snd⟩

@[simp] lemma norm_zero : norm (0 : ASQuadExt L γ) = 0 := by simp [norm]
@[simp] lemma norm_one : norm (1 : ASQuadExt L γ) = 1 := by simp [norm]
@[simp] lemma norm_algebraMap (a : L) :
    norm (algebraMap L (ASQuadExt L γ) a) = a ^ 2 := by simp [norm]

end CommRingInst

section Char2Core

private lemma asq_char2_two_eq_zero {R : Type*} [Ring R] [CharP R 2] : (2 : R) = 0 :=
  CharP.cast_eq_zero R 2

private lemma asq_char2_add_self {R : Type*} [CommRing R] [CharP R 2] (x : R) : x + x = 0 := by
  calc x + x = (2 : R) * x := by ring
    _ = 0 := by rw [asq_char2_two_eq_zero, zero_mul]

private lemma asq_char2_neg_eq {R : Type*} [CommRing R] [CharP R 2] (x : R) : -x = x :=
  neg_eq_of_add_eq_zero_right (asq_char2_add_self x)

private lemma asq_char2_sub_eq_add {R : Type*} [CommRing R] [CharP R 2] (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, asq_char2_neg_eq]

private lemma asq_char2_wp_eq_add {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    wp 2 x = x ^ 2 + x := by
  rw [wp, asq_char2_sub_eq_add]

variable {L : Type*} [CommRing L] [CharP L 2] {γ : L}

instance : CharP (ASQuadExt L γ) 2 :=
  charP_of_injective_ringHom (algebraMap_injective (L := L) (γ := γ)) 2

lemma mul_conj (z : ASQuadExt L γ) :
    z * conj z = algebraMap L (ASQuadExt L γ) (norm z) := by
  ext
  · simp only [mul_fst, conj, algebraMap_fst, norm]; ring
  · simp only [mul_snd, conj, algebraMap_snd]
    have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
    calc z.fst * z.snd + z.snd * (z.fst + z.snd) + z.snd * z.snd
        = (2 : L) * (z.fst * z.snd + z.snd ^ 2) := by ring
      _ = 0 := by rw [h2, zero_mul]

lemma conj_mul (x y : ASQuadExt L γ) : conj (x * y) = conj x * conj y := by
  have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
  ext
  · simp only [conj, mul_fst, mul_snd]; ring
  · simp only [conj, mul_snd]
    calc x.fst * y.snd + x.snd * y.fst + x.snd * y.snd
        = (x.fst + x.snd) * y.snd + x.snd * (y.fst + y.snd) + x.snd * y.snd -
          (2 : L) * (x.snd * y.snd) := by ring
      _ = (x.fst + x.snd) * y.snd + x.snd * (y.fst + y.snd) + x.snd * y.snd := by
          rw [h2, zero_mul, sub_zero]

lemma norm_mul (x y : ASQuadExt L γ) : norm (x * y) = norm x * norm y := by
  apply algebraMap_injective (L := L) (γ := γ)
  rw [map_mul, ← mul_conj, ← mul_conj, ← mul_conj, conj_mul]
  ring

lemma sq_eq (z : ASQuadExt L γ) :
    z ^ 2 = ⟨z.fst ^ 2 + γ * z.snd ^ 2, z.snd ^ 2⟩ := by
  rw [sq]
  ext
  · simp; ring
  · simp only [mul_snd]
    have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
    calc z.fst * z.snd + z.snd * z.fst + z.snd * z.snd
        = (2 : L) * (z.fst * z.snd) + z.snd ^ 2 := by ring
      _ = z.snd ^ 2 := by rw [h2, zero_mul, zero_add]

lemma wp_two_eq (z : ASQuadExt L γ) :
    wp 2 z = ⟨wp 2 z.fst + γ * z.snd ^ 2, wp 2 z.snd⟩ := by
  rw [wp, sq_eq]
  ext
  · simp [wp]; ring
  · simp [wp]

lemma norm_one_add (z : ASQuadExt L γ) :
    norm (1 + z) = norm z + 1 + z.snd := by
  simp only [norm, add_fst, add_snd, one_fst, one_snd, zero_add]
  have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
  calc (1 + z.fst) ^ 2 + (1 + z.fst) * z.snd + γ * z.snd ^ 2
      = (z.fst ^ 2 + z.fst * z.snd + γ * z.snd ^ 2) + 1 + z.snd + (2 : L) * z.fst := by ring
    _ = (z.fst ^ 2 + z.fst * z.snd + γ * z.snd ^ 2) + 1 + z.snd := by rw [h2, zero_mul, add_zero]

/-- Explicit inverse Frobenius `(u, w) ↦ (F⁻¹(u + wγ), F⁻¹(w))` on `ASQuadExt L γ`. -/
def frobInvFun [PerfectRing L 2] (z : ASQuadExt L γ) : ASQuadExt L γ :=
  ⟨frobInv 2 1 (z.fst + z.snd * γ), frobInv 2 1 z.snd⟩

private lemma asq_frobInv_one_sq [PerfectRing L 2] (a : L) : (frobInv 2 1 a) ^ 2 = a := by
  simpa using frobInv_pow_p_iter 2 1 a

private lemma asq_frobInv_one_of_sq [PerfectRing L 2] (a : L) : frobInv 2 1 (a ^ 2) = a := by
  have hinj := (frobeniusEquiv L 2).injective
  apply hinj
  change (frobInv 2 1 (a ^ 2)) ^ 2 = a ^ 2
  exact asq_frobInv_one_sq (a ^ 2)

instance [PerfectRing L 2] : PerfectRing (ASQuadExt L γ) 2 where
  bijective_frobenius := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only at hxy
      have hsq : ∀ z : ASQuadExt L γ, frobInvFun (z ^ 2) = z := by
        intro z
        rw [sq_eq]
        ext
        · simp only [frobInvFun]
          have hcancel : z.fst ^ 2 + γ * z.snd ^ 2 + z.snd ^ 2 * γ = z.fst ^ 2 := by
            have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
            calc z.fst ^ 2 + γ * z.snd ^ 2 + z.snd ^ 2 * γ
                = z.fst ^ 2 + (2 : L) * (γ * z.snd ^ 2) := by ring
              _ = z.fst ^ 2 := by rw [h2, zero_mul, add_zero]
          rw [hcancel, asq_frobInv_one_of_sq]
        · simp only [frobInvFun, asq_frobInv_one_of_sq]
      rw [← hsq x, ← hsq y, hxy]
    · intro z
      refine ⟨frobInvFun z, ?_⟩
      dsimp only
      rw [sq_eq]
      ext
      · simp only [frobInvFun, asq_frobInv_one_sq]
        have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
        calc z.fst + z.snd * γ + γ * z.snd
            = z.fst + (2 : L) * (γ * z.snd) := by ring
          _ = z.fst := by rw [h2, zero_mul, add_zero]
      · simp only [frobInvFun, asq_frobInv_one_sq]

lemma frobInv_one_eq [PerfectRing L 2] (z : ASQuadExt L γ) :
    frobInv 2 1 z = ⟨frobInv 2 1 (z.fst + z.snd * γ), frobInv 2 1 z.snd⟩ := by
  apply (frobeniusEquiv (ASQuadExt L γ) 2).injective
  change (frobInv 2 1 z) ^ 2 = (frobInvFun z) ^ 2
  rw [asq_frobInv_one_sq, sq_eq]
  ext
  · simp only [frobInvFun, asq_frobInv_one_sq]
    have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
    calc z.fst = z.fst + (2 : L) * (γ * z.snd) := by rw [h2, zero_mul, add_zero]
      _ = z.fst + z.snd * γ + γ * z.snd := by ring
  · simp only [frobInvFun, asq_frobInv_one_sq]

end Char2Core

section FieldInst

variable {L : Type*} [Field L] [CharP L 2] {γ : L}

lemma norm_eq_zero_iff (hγ : ¬ InWP 2 γ) (z : ASQuadExt L γ) :
    norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_cases hb : z.snd = 0
    · simp only [norm, hb, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h
      have ha : z.fst = 0 := eq_zero_of_pow_eq_zero h
      ext <;> assumption
    · exfalso
      apply hγ
      refine ⟨z.fst / z.snd, ?_⟩
      rw [asq_char2_wp_eq_add]
      have hdiv : (z.fst ^ 2 + z.fst * z.snd + γ * z.snd ^ 2) / z.snd ^ 2 = 0 := by
        rw [show z.fst ^ 2 + z.fst * z.snd + γ * z.snd ^ 2 = norm z from rfl, h, zero_div]
      have hsimp : (z.fst / z.snd) ^ 2 + z.fst / z.snd + γ = 0 := by
        calc (z.fst / z.snd) ^ 2 + z.fst / z.snd + γ
            = (z.fst ^ 2 + z.fst * z.snd + γ * z.snd ^ 2) / z.snd ^ 2 := by
              field_simp [hb]
          _ = 0 := hdiv
      have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
      calc (z.fst / z.snd) ^ 2 + z.fst / z.snd
          = ((z.fst / z.snd) ^ 2 + z.fst / z.snd + γ) + γ - (2 : L) * γ := by ring
        _ = γ := by rw [hsimp, h2, zero_mul, sub_zero, zero_add]
  · intro hz; rw [hz, norm_zero]

instance [hγ : Fact (¬ InWP 2 γ)] : Field (ASQuadExt L γ) where
  inv z := ⟨(norm z)⁻¹ * (z.fst + z.snd), (norm z)⁻¹ * z.snd⟩
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg ASQuadExt.fst h)⟩
  inv_zero := by ext <;> simp
  mul_inv_cancel z hz := by
    have hn : norm z ≠ 0 := fun h0 => hz ((norm_eq_zero_iff hγ.out z).mp h0)
    have hinv_eq : (⟨(norm z)⁻¹ * (z.fst + z.snd), (norm z)⁻¹ * z.snd⟩ : ASQuadExt L γ) =
        algebraMap L (ASQuadExt L γ) (norm z)⁻¹ * conj z := by
      ext <;> simp [conj]
    change z * ⟨(norm z)⁻¹ * (z.fst + z.snd), (norm z)⁻¹ * z.snd⟩ = 1
    rw [hinv_eq, mul_left_comm, mul_conj, ← map_mul, inv_mul_cancel₀ hn, map_one]
  nnqsmul := _
  qsmul := _

end FieldInst

end ASQuadExt

end ASQuadExtCore

section ASQuadValSection

open ASQuadExt

variable {L : Type*} [Field L] [CharP L 2]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))

private lemma asq_hasValGe_snd_of_norm {γ : L}
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u) (hγ : ¬ InWP 2 γ)
    {z : ASQuadExt L γ} (hz : HasValGe v (norm z) 0) :
    HasValGe v z.snd 0 := by
  by_cases hb : z.snd = 0
  · exact Or.inl hb
  · right
    by_contra hlt
    push Not at hlt
    have hb2_ne : z.snd ^ 2 ≠ 0 := pow_ne_zero 2 hb
    have hinv_gt : HasValGt v (z.snd ^ 2)⁻¹ 0 := by
      right
      rw [BoundedASOverR1.addVal_inv v hb2_ne, addVal_pow v hb 2]
      push_cast
      linarith
    have hmul_gt : HasValGt v (norm z * (z.snd ^ 2)⁻¹) 0 := by
      simpa using hasValGt_mul_of_ge_gt v hz hinv_gt
    have hmul_lt1 : v (norm z * (z.snd ^ 2)⁻¹) < 1 :=
      (val_lt_one_iff_hasValGt_zero v _).mpr hmul_gt
    have hmul_inWP : InWP 2 (norm z * (z.snd ^ 2)⁻¹) := hHensel _ hmul_lt1
    have hmul_eq : norm z * (z.snd ^ 2)⁻¹ = wp 2 (z.fst / z.snd) + γ := by
      rw [asq_char2_wp_eq_add, norm]
      field_simp [hb]
    rw [hmul_eq] at hmul_inWP
    apply hγ
    have hsub : InWP 2 ((wp 2 (z.fst / z.snd) + γ) - wp 2 (z.fst / z.snd)) :=
      inWP_sub 2 hmul_inWP ⟨z.fst / z.snd, rfl⟩
    simpa using hsub

private lemma asq_hasValGe_norm_one_add {γ : L}
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u) (hγ : ¬ InWP 2 γ)
    {z : ASQuadExt L γ} (hz : HasValGe v (norm z) 0) :
    HasValGe v (norm (1 + z)) 0 := by
  rw [norm_one_add]
  have h1 : HasValGe v (1 : L) 0 := Or.inr (by rw [addVal_one])
  have hb : HasValGe v z.snd 0 := asq_hasValGe_snd_of_norm v hHensel hγ hz
  exact CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v hz h1) hb

/-- The unique extension valuation `asQuadVal` on `ASQuadExt L γ`, given by
`addVal vE z = (1 / 2) * addVal v (N z)`. -/
def asQuadVal (hHensel : ∀ u : L, v u < 1 → InWP 2 u) {γ : L} (hγ : ¬ InWP 2 γ) :
    Valuation (ASQuadExt L γ) (WithZero (Multiplicative ℝ)) := by
  classical
  exact
    { toFun := fun z =>
        if z = 0 then 0
        else ((Multiplicative.ofAdd (-(addVal v (norm z) / 2)) : Multiplicative ℝ) :
          WithZero (Multiplicative ℝ))
      map_zero' := by simp
      map_one' := by
        have h1 : (1 : ASQuadExt L γ) ≠ 0 := fun h => one_ne_zero (congrArg ASQuadExt.fst h)
        simp [h1, addVal_one]
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · subst hx; simp
        · by_cases hy : y = 0
          · subst hy; simp
          · have hnx : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero_iff hγ x).mp h0)
            have hny : norm y ≠ 0 := fun h0 => hy ((norm_eq_zero_iff hγ y).mp h0)
            have hnxy : norm (x * y) ≠ 0 := by rw [norm_mul]; exact mul_ne_zero hnx hny
            have hxy : x * y ≠ 0 := fun h0 => hnxy (by rw [h0, norm_zero])
            simp only [hxy, hx, hy, ite_false]
            rw [norm_mul, addVal_mul v hnx hny, ← WithZero.coe_mul, ← ofAdd_add]
            congr 2
            ring
      map_add_le_max' := fun x y => by
        have : Fact (¬ InWP 2 γ) := ⟨hγ⟩
        by_cases hxy : x + y = 0
        · simp only [hxy, ite_true]; exact zero_le
        · by_cases hx : x = 0
          · subst hx; simp
          · by_cases hy : y = 0
            · subst hy; simp
            · have hstep : ∀ a b : ASQuadExt L γ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
                  addVal v (norm a) ≤ addVal v (norm b) →
                  addVal v (norm a) ≤ addVal v (norm (a + b)) := by
                intro a b ha hb hab hle
                have hna : norm a ≠ 0 := fun h0 => ha ((norm_eq_zero_iff hγ a).mp h0)
                have hnb : norm b ≠ 0 := fun h0 => hb ((norm_eq_zero_iff hγ b).mp h0)
                let w : ASQuadExt L γ := b * a⁻¹
                have hnw_eq : norm w = norm b * (norm a)⁻¹ := by
                  have h1 : norm w * norm a = norm b := by
                    rw [← norm_mul]; dsimp only [w]; rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
                  rw [← h1, mul_assoc, mul_inv_cancel₀ hna, mul_one]
                have hw_ge : HasValGe v (norm w) 0 := by
                  right
                  rw [hnw_eq, addVal_mul v hnb (inv_ne_zero hna), BoundedASOverR1.addVal_inv v hna]
                  linarith
                have h1w_ge : HasValGe v (norm (1 + w)) 0 :=
                  asq_hasValGe_norm_one_add v hHensel hγ hw_ge
                have hab_eq : a + b = a * (1 + w) := by
                  dsimp only [w]
                  rw [mul_add, mul_one, mul_comm b a⁻¹, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
                have h1w_ne : (1 : ASQuadExt L γ) + w ≠ 0 :=
                  fun h0 => hab (by rw [hab_eq, h0, mul_zero])
                have hn1w_ne : norm (1 + w) ≠ 0 :=
                  fun h0 => h1w_ne ((norm_eq_zero_iff hγ _).mp h0)
                have h1w_nonneg : 0 ≤ addVal v (norm (1 + w)) := h1w_ge.resolve_left hn1w_ne
                rw [hab_eq, norm_mul, addVal_mul v hna hn1w_ne]
                linarith
              simp only [hxy, hx, hy, ite_false]
              rcases le_total (addVal v (norm x)) (addVal v (norm y)) with hle | hle
              · refine le_max_of_le_left ?_
                rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
                have h := hstep x y hx hy hxy hle
                linarith
              · refine le_max_of_le_right ?_
                rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
                have h := hstep y x hy hx (by rwa [add_comm]) hle
                rw [add_comm] at h
                linarith }

private lemma asq_asQuadVal_of_ne_zero (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {γ : L} (hγ : ¬ InWP 2 γ) {z : ASQuadExt L γ} (hz : z ≠ 0) :
    asQuadVal v hHensel hγ z =
      ((Multiplicative.ofAdd (-(addVal v (norm z) / 2)) : Multiplicative ℝ) :
        WithZero (Multiplicative ℝ)) := by
  classical
  simp [asQuadVal, hz]

/-- `asQuadVal` restricts to `v` on `L`. -/
theorem asQuadVal_ext (hHensel : ∀ u : L, v u < 1 → InWP 2 u) {γ : L} (hγ : ¬ InWP 2 γ) :
    ∀ x : L, asQuadVal v hHensel hγ (algebraMap L (ASQuadExt L γ) x) = v x := by
  intro x
  by_cases hx : x = 0
  · subst hx; simp
  · have hax : algebraMap L (ASQuadExt L γ) x ≠ 0 :=
      fun h0 => hx (algebraMap_injective (by rw [h0, map_zero]))
    rw [asq_asQuadVal_of_ne_zero v hHensel hγ hax, norm_algebraMap, addVal_pow v hx 2,
      val_eq_ofAdd_neg_addVal v hx]
    congr 2
    push_cast
    ring

/-- Formula `addVal vE z = (1 / 2) * addVal v (norm z)` for nonzero `z`. -/
theorem asQuadVal_addVal_eq (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {γ : L} [hγ : Fact (¬ InWP 2 γ)] {z : ASQuadExt L γ} (hz : z ≠ 0) :
    addVal (asQuadVal v hHensel hγ.out) z = addVal v (norm z) / 2 := by
  have h1 := val_eq_ofAdd_neg_addVal (asQuadVal v hHensel hγ.out) hz
  rw [asq_asQuadVal_of_ne_zero v hHensel hγ.out hz] at h1
  have h3 := WithZero.coe_inj.mp h1
  have h4 := congrArg Multiplicative.toAdd h3
  simp at h4
  linarith

theorem asQuadVal_addVal_algebraMap (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {γ : L} [hγ : Fact (¬ InWP 2 γ)] (x : L) :
    addVal (asQuadVal v hHensel hγ.out) (algebraMap L (ASQuadExt L γ) x) = addVal v x := by
  by_cases hx : x = 0
  · subst hx; simp [addVal]
  · have hax : algebraMap L (ASQuadExt L γ) x ≠ 0 :=
      fun h0 => hx (algebraMap_injective (by rw [h0, map_zero]))
    rw [asQuadVal_addVal_eq v hHensel hax, norm_algebraMap, addVal_pow v hx 2]
    push_cast
    ring

theorem asQuadVal_hasValGe_zero_iff (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {γ : L} [hγ : Fact (¬ InWP 2 γ)] (z : ASQuadExt L γ) :
    HasValGe (asQuadVal v hHensel hγ.out) z 0 ↔ HasValGe v (norm z) 0 := by
  by_cases hz : z = 0
  · subst hz; simp [HasValGe]
  · have hnz : norm z ≠ 0 := fun h0 => hz ((norm_eq_zero_iff hγ.out z).mp h0)
    simp only [HasValGe, hz, hnz, false_or, asQuadVal_addVal_eq v hHensel hz]
    constructor <;> intro h <;> linarith

theorem asQuadVal_hasValGt_zero_iff (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {γ : L} [hγ : Fact (¬ InWP 2 γ)] (z : ASQuadExt L γ) :
    HasValGt (asQuadVal v hHensel hγ.out) z 0 ↔ HasValGt v (norm z) 0 := by
  by_cases hz : z = 0
  · subst hz; simp [HasValGt]
  · have hnz : norm z ≠ 0 := fun h0 => hz ((norm_eq_zero_iff hγ.out z).mp h0)
    simp only [HasValGt, hz, hnz, false_or, asQuadVal_addVal_eq v hHensel hz]
    constructor <;> intro h <;> linarith

/-- Henselian Artin–Schreier lifting on `(ASQuadExt L γ, asQuadVal)`:
every element `z` with `asQuadVal z < 1` lies in `℘(ASQuadExt L γ)`. -/
theorem asQuadVal_hensel (hHensel : ∀ u : L, v u < 1 → InWP 2 u) {γ : L} (hγ : ¬ InWP 2 γ) :
    ∀ z : ASQuadExt L γ, asQuadVal v hHensel hγ z < 1 → InWP 2 z := by
  have : Fact (¬ InWP 2 γ) := ⟨hγ⟩
  intro z hz_lt1
  by_cases hz0 : z = 0
  · subst hz0; exact inWP_zero 2
  · have hnz : norm z ≠ 0 := fun h0 => hz0 ((norm_eq_zero_iff hγ z).mp h0)
    have hgt0 : HasValGt (asQuadVal v hHensel hγ) z 0 :=
      (val_lt_one_iff_hasValGt_zero (asQuadVal v hHensel hγ) z).mp hz_lt1
    have hδ_pos : 0 < addVal v (norm z) := by
      have h := (asQuadVal_hasValGt_zero_iff v hHensel z).mp hgt0
      exact h.resolve_left hnz
    let M : ℝ := max 0 (-addVal v γ)
    have hM_nonneg : 0 ≤ M := le_max_left 0 _
    have hγ_ge : HasValGe v γ (-M) := by
      by_cases hγ0 : γ = 0
      · exact Or.inl hγ0
      · right; have : -addVal v γ ≤ M := le_max_right 0 _; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 * M + 2) / addVal v (norm z))
    have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by
      have hnat : k < 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hpow_gt : 2 * M + 2 < (2 : ℝ) ^ k * addVal v (norm z) := by
      have h1 : (2 * M + 2) / addVal v (norm z) < (2 : ℝ) ^ k := hk.trans hk_pow
      exact (div_lt_iff₀ hδ_pos).mp h1
    let z' : ASQuadExt L γ := z ^ (2 ^ k)
    have hz'_ne : z' ≠ 0 := pow_ne_zero (2 ^ k) hz0
    have hnorm_pow : ∀ m : ℕ, norm (z ^ m) = (norm z) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, norm_mul, ih]
    have hnz'_val : 2 * M + 2 < addVal v (norm z') := by
      dsimp only [z']
      rw [hnorm_pow, addVal_pow v hnz (2 ^ k)]
      push_cast
      exact hpow_gt
    have hb'_gt : HasValGt v z'.snd (M + 1) := by
      by_cases hb0 : z'.snd = 0
      · exact Or.inl hb0
      · right
        by_contra hle
        push Not at hle
        have hb2_ne : z'.snd ^ 2 ≠ 0 := pow_ne_zero 2 hb0
        have hnz'_ne : norm z' ≠ 0 := fun h0 => hz'_ne ((norm_eq_zero_iff hγ z').mp h0)
        have hmul_gt : HasValGt v (norm z' * (z'.snd ^ 2)⁻¹) 0 := by
          right
          rw [addVal_mul v hnz'_ne (inv_ne_zero hb2_ne), BoundedASOverR1.addVal_inv v hb2_ne, addVal_pow v hb0 2]
          push_cast
          linarith
        have hmul_inWP : InWP 2 (norm z' * (z'.snd ^ 2)⁻¹) :=
          hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hmul_gt)
        have hmul_eq : norm z' * (z'.snd ^ 2)⁻¹ = wp 2 (z'.fst / z'.snd) + γ := by
          rw [asq_char2_wp_eq_add, norm]
          field_simp [hb0]
        rw [hmul_eq] at hmul_inWP
        apply hγ
        simpa using inWP_sub 2 hmul_inWP ⟨z'.fst / z'.snd, rfl⟩
    have ha'_gt : HasValGt v z'.fst 0 := by
      by_cases ha0 : z'.fst = 0
      · exact Or.inl ha0
      · right
        by_contra hle
        push Not at hle
        have ha2_ne : z'.fst ^ 2 ≠ 0 := pow_ne_zero 2 ha0
        have ha2_val : addVal v (z'.fst ^ 2) = 2 * addVal v z'.fst := by
          rw [addVal_pow v ha0 2]; push_cast; ring
        have hab_gt : HasValGt v (z'.fst * z'.snd) (addVal v (z'.fst ^ 2)) := by
          have h1 := hasValGt_mul_of_ge_gt v (Or.inr (le_refl (addVal v z'.fst))) hb'_gt
          exact hasValGt_mono v (by linarith) h1
        have hγb2_gt : HasValGt v (γ * z'.snd ^ 2) (addVal v (z'.fst ^ 2)) := by
          have hb2_gt : HasValGt v (z'.snd ^ 2) (2 * (M + 1)) := by
            by_cases hb0 : z'.snd = 0
            · left; simp [hb0]
            · right; rw [addVal_pow v hb0 2]; push_cast
              have := hb'_gt.resolve_left hb0; linarith
          have h1 := hasValGt_mul_of_ge_gt v hγ_ge hb2_gt
          exact hasValGt_mono v (by linarith) h1
        have hrest_gt : HasValGt v (z'.fst * z'.snd + γ * z'.snd ^ 2) (addVal v (z'.fst ^ 2)) :=
          hasValGt_add v hab_gt hγb2_gt
        have hsum := addVal_add_eq_of_hasValGt v ha2_ne hrest_gt
        have hnorm_eq : z'.fst ^ 2 + (z'.fst * z'.snd + γ * z'.snd ^ 2) = norm z' := by
          simp only [norm]; ring
        rw [hnorm_eq] at hsum
        linarith [hsum.2]
    have hw_exists : ∃ w₀ : L, wp 2 w₀ = z'.snd ∧ HasValGt v w₀ (M + 1) := by
      by_cases hb0 : z'.snd = 0
      · exact ⟨0, by rw [hb0, wp_zero], hasValGt_zero v _⟩
      · have hb'_lt1 : v z'.snd < 1 :=
          (val_lt_one_iff_hasValGt_zero v _).mpr (hasValGt_mono v (by linarith) hb'_gt)
        obtain ⟨w, hw⟩ := hHensel z'.snd hb'_lt1
        have hw_prod : w * (w + 1) = z'.snd := by
          rw [← hw, asq_char2_wp_eq_add]; ring
        have hw_ne : w ≠ 0 := fun h0 => hb0 (by rw [← hw_prod, h0, zero_mul])
        have hw1_ne : w + 1 ≠ 0 := fun h0 => hb0 (by rw [← hw_prod, h0, mul_zero])
        have hsum_val : addVal v w + addVal v (w + 1) = addVal v z'.snd := by
          rw [← addVal_mul v hw_ne hw1_ne, hw_prod]
        have hb'_val : M + 1 < addVal v z'.snd := hb'_gt.resolve_left hb0
        by_cases hw_pos : 0 < addVal v w
        · have hw1_val : addVal v (w + 1) = 0 := by
            have h := addVal_add_eq_of_hasValGt v (x := (1 : L)) (y := w) one_ne_zero
              (Or.inr (by rw [addVal_one]; exact hw_pos))
            rw [add_comm] at h
            rw [h.2, addVal_one]
          exact ⟨w, hw, Or.inr (by linarith)⟩
        · push Not at hw_pos
          have hw1_wp : wp 2 (w + 1) = z'.snd := by
            rw [wp_add, hw, show wp 2 (1 : L) = 0 by simp [wp], add_zero]
          exact ⟨w + 1, hw1_wp, Or.inr (by linarith)⟩
    obtain ⟨w₀, hw₀_wp, hw₀_gt⟩ := hw_exists
    have hγw2_gt : HasValGt v (γ * w₀ ^ 2) 0 := by
      have hw02_gt : HasValGt v (w₀ ^ 2) (2 * (M + 1)) := by
        by_cases hw0 : w₀ = 0
        · left; simp [hw0]
        · right; rw [addVal_pow v hw0 2]; push_cast
          have := hw₀_gt.resolve_left hw0; linarith
      exact hasValGt_mono v (by linarith) (hasValGt_mul_of_ge_gt v hγ_ge hw02_gt)
    have hu_lt1 : v (z'.fst + γ * w₀ ^ 2) < 1 :=
      (val_lt_one_iff_hasValGt_zero v _).mpr (hasValGt_add v ha'_gt hγw2_gt)
    obtain ⟨u, hu_wp⟩ := hHensel _ hu_lt1
    have hz'_inWP : InWP 2 z' := by
      refine ⟨⟨u, w₀⟩, ?_⟩
      rw [wp_two_eq]
      ext
      · simp only [hu_wp]
        have h2 : (2 : L) = 0 := asq_char2_two_eq_zero
        calc z'.fst + γ * w₀ ^ 2 + γ * w₀ ^ 2
            = z'.fst + (2 : L) * (γ * w₀ ^ 2) := by ring
          _ = z'.fst := by rw [h2, zero_mul, add_zero]
      · exact hw₀_wp
    have hpow_asEq : ASEq 2 z' z := asEq_pow_p_iter 2 z k
    unfold ASEq at hpow_asEq
    have hsub : InWP 2 (z' - (z' - z)) := inWP_sub 2 hz'_inWP hpow_asEq
    simpa using hsub

/-- Finite residue representative lift from `(L, v)` to `(ASQuadExt L γ, asQuadVal)`. -/
theorem asQuadVal_finResidue (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {γ : L} [hγ : Fact (¬ InWP 2 γ)]
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0) :
    let vE := asQuadVal v hHensel hγ.out
    ∃ R_E : Finset (ASQuadExt L γ), (∀ r ∈ R_E, HasValGe vE r 0) ∧
      ∀ u : ASQuadExt L γ, HasValGe vE u 0 → ∃ r ∈ R_E, HasValGt vE (u - r) 0 := by
  classical
  let vE := asQuadVal v hHensel hγ.out
  obtain ⟨R, hR_ge, hR_cov⟩ := hFinResidue
  have hge_alg : ∀ x : L, HasValGe vE (algebraMap L (ASQuadExt L γ) x) 0 ↔ HasValGe v x 0 := by
    intro x
    rw [← val_le_one_iff_hasValGe_zero vE, ← val_le_one_iff_hasValGe_zero v, asQuadVal_ext]
  have hgt_alg : ∀ x : L, HasValGt vE (algebraMap L (ASQuadExt L γ) x) 0 ↔ HasValGt v x 0 := by
    intro x
    rw [← val_lt_one_iff_hasValGt_zero vE, ← val_lt_one_iff_hasValGt_zero v, asQuadVal_ext]
  by_cases hall : ∀ u : ASQuadExt L γ, HasValGe vE u 0 →
      ∃ r ∈ R, HasValGt vE (u - algebraMap L (ASQuadExt L γ) r) 0
  · refine ⟨R.image (algebraMap L (ASQuadExt L γ)), ?_, ?_⟩
    · intro r hr
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
      exact (hge_alg c).mpr (hR_ge c hc)
    · intro u hu
      obtain ⟨r, hr, hgt⟩ := hall u hu
      exact ⟨algebraMap L (ASQuadExt L γ) r, Finset.mem_image_of_mem _ hr, hgt⟩
  · push Not at hall
    obtain ⟨ω, hω_ge, hω_not⟩ := hall
    have hω_snd_ne : ω.snd ≠ 0 := by
      intro h0
      have hω_eq : ω = algebraMap L (ASQuadExt L γ) ω.fst := by ext <;> simp [h0]
      have hfst_ge : HasValGe v ω.fst 0 := (hge_alg ω.fst).mp (hω_eq ▸ hω_ge)
      obtain ⟨r, hr, hgt⟩ := hR_cov ω.fst hfst_ge
      apply hω_not r hr
      rw [hω_eq, ← map_sub]
      exact (hgt_alg _).mpr hgt
    refine ⟨(R ×ˢ R).image (fun p => algebraMap L (ASQuadExt L γ) p.1 +
        algebraMap L (ASQuadExt L γ) p.2 * ω), ?_, ?_⟩
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have h1 : HasValGe vE (algebraMap L (ASQuadExt L γ) p.1) 0 := (hge_alg p.1).mpr (hR_ge p.1 hp1)
      have h2 : HasValGe vE (algebraMap L (ASQuadExt L γ) p.2 * ω) 0 := by
        simpa using CoupledAS.hasValGe_mul vE ((hge_alg p.2).mpr (hR_ge p.2 hp2)) hω_ge
      exact CoupledAS.hasValGe_add vE h1 h2
    · intro u hu
      let c₂ : L := u.snd / ω.snd
      let c₁ : L := u.fst - c₂ * ω.fst
      have hu_decomp : u = algebraMap L (ASQuadExt L γ) c₁ +
          algebraMap L (ASQuadExt L γ) c₂ * ω := by
        ext
        · simp only [add_fst, algebraMap_fst, mul_fst, algebraMap_snd, mul_zero, zero_mul, add_zero]
          dsimp only [c₁]; ring
        · simp only [add_snd, algebraMap_snd, zero_add, mul_snd, algebraMap_fst, zero_mul, add_zero]
          dsimp only [c₂]; field_simp [hω_snd_ne]
      have hc₂_ge : HasValGe v c₂ 0 := by
        by_cases hc₂0 : c₂ = 0
        · exact Or.inl hc₂0
        · right
          by_contra hlt
          push Not at hlt
          have hinv_gt : HasValGt v c₂⁻¹ 0 := by
            right; rw [BoundedASOverR1.addVal_inv v hc₂0]; linarith
          have hinv_gtE : HasValGt vE (algebraMap L (ASQuadExt L γ) c₂⁻¹) 0 :=
            (hgt_alg c₂⁻¹).mpr hinv_gt
          have hmul_gtE : HasValGt vE (algebraMap L (ASQuadExt L γ) c₂⁻¹ * u) 0 := by
            rw [mul_comm]
            have h := hasValGt_mul_of_ge_gt vE hu hinv_gtE
            rwa [add_zero] at h
          have hmul_eq : algebraMap L (ASQuadExt L γ) c₂⁻¹ * u =
              algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) + ω := by
            rw [hu_decomp, mul_add, ← mul_assoc, ← map_mul, ← map_mul,
              inv_mul_cancel₀ hc₂0, map_one, one_mul]
          rw [hmul_eq] at hmul_gtE
          have hratio_geE : HasValGe vE (algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁)) 0 := by
            have hsub : algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) =
                (algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) + ω) - ω := by ring
            rw [hsub]
            exact CoupledAS.hasValGe_sub vE (hasValGt_imp_hasValGe vE hmul_gtE) hω_ge
          have hratio_ge : HasValGe v (c₂⁻¹ * c₁) 0 := (hge_alg _).mp hratio_geE
          obtain ⟨r, hr, hgt_r⟩ := hR_cov (c₂⁻¹ * c₁) hratio_ge
          have hgt_rE : HasValGt vE (algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) -
              algebraMap L (ASQuadExt L γ) r) 0 := by
            rw [← map_sub]; exact (hgt_alg _).mpr hgt_r
          have hω_sub_gt : HasValGt vE (ω - algebraMap L (ASQuadExt L γ) r) 0 := by
            have heq : ω - algebraMap L (ASQuadExt L γ) r =
                (algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) + ω) +
                (algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) - algebraMap L (ASQuadExt L γ) r) := by
              have h2 : (2 : ASQuadExt L γ) = 0 := asq_char2_two_eq_zero
              calc ω - algebraMap L (ASQuadExt L γ) r
                  = (algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) + ω) +
                    (algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) - algebraMap L (ASQuadExt L γ) r) -
                    (2 : ASQuadExt L γ) * algebraMap L (ASQuadExt L γ) (c₂⁻¹ * c₁) := by ring
                _ = _ := by rw [h2, zero_mul, sub_zero]
            rw [heq]
            exact hasValGt_add vE hmul_gtE hgt_rE
          exact hω_not r hr hω_sub_gt
      have hc₁_ge : HasValGe v c₁ 0 := by
        apply (hge_alg c₁).mp
        have heq : algebraMap L (ASQuadExt L γ) c₁ =
            u - algebraMap L (ASQuadExt L γ) c₂ * ω := by
          rw [hu_decomp]; ring
        rw [heq]
        have h2 : HasValGe vE (algebraMap L (ASQuadExt L γ) c₂ * ω) 0 := by
          simpa using CoupledAS.hasValGe_mul vE ((hge_alg c₂).mpr hc₂_ge) hω_ge
        exact CoupledAS.hasValGe_sub vE hu h2
      obtain ⟨r₁, hr₁, hgt₁⟩ := hR_cov c₁ hc₁_ge
      obtain ⟨r₂, hr₂, hgt₂⟩ := hR_cov c₂ hc₂_ge
      refine ⟨algebraMap L (ASQuadExt L γ) r₁ + algebraMap L (ASQuadExt L γ) r₂ * ω,
        Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_product.mpr ⟨hr₁, hr₂⟩, rfl⟩, ?_⟩
      have hdiff : u - (algebraMap L (ASQuadExt L γ) r₁ + algebraMap L (ASQuadExt L γ) r₂ * ω) =
          algebraMap L (ASQuadExt L γ) (c₁ - r₁) +
          algebraMap L (ASQuadExt L γ) (c₂ - r₂) * ω := by
        rw [hu_decomp, map_sub (algebraMap L (ASQuadExt L γ)) c₁ r₁,
          map_sub (algebraMap L (ASQuadExt L γ)) c₂ r₂]
        ring
      rw [hdiff]
      have ht1 : HasValGt vE (algebraMap L (ASQuadExt L γ) (c₁ - r₁)) 0 := (hgt_alg _).mpr hgt₁
      have ht2 : HasValGt vE (algebraMap L (ASQuadExt L γ) (c₂ - r₂) * ω) 0 := by
        rw [mul_comm]
        have h := hasValGt_mul_of_ge_gt vE hω_ge ((hgt_alg _).mpr hgt₂)
        rwa [add_zero] at h
      exact hasValGt_add vE ht1 ht2

/-- Finite Artin–Schreier residue-class cover `hFinRes` on `(ASQuadExt L γ, asQuadVal)`. -/
theorem asQuadVal_finRes (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {γ : L} [hγ : Fact (¬ InWP 2 γ)]
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0) :
    let vE := asQuadVal v hHensel hγ.out
    ∃ S_E : Finset (ASQuadExt L γ),
      ∀ u : ASQuadExt L γ, HasValGe vE u 0 → ∃ s ∈ S_E, ASEq 2 u s := by
  let vE := asQuadVal v hHensel hγ.out
  obtain ⟨R_E, _, hR_cov⟩ := asQuadVal_finResidue v hHensel (γ := γ) hFinResidue
  refine ⟨R_E, fun u hu => ?_⟩
  obtain ⟨r, hr, hgt⟩ := hR_cov u hu
  refine ⟨r, hr, ?_⟩
  exact asQuadVal_hensel v hHensel hγ.out (u - r) ((val_lt_one_iff_hasValGt_zero vE _).mpr hgt)

/-- Explicit splitting of `X² + X + γ` over `ASQuadExt L γ` into distinct linear factors
`(X - θ)(X - (θ + 1))`. -/
theorem asQuadExt_poly_splits (γ : L) :
    let θ : ASQuadExt L γ := ⟨0, 1⟩
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C γ).map (algebraMap L (ASQuadExt L γ)) =
      Polynomial.C (1 : ASQuadExt L γ) *
        ∏ j : Fin 2, (Polynomial.X - Polynomial.C (![θ, θ + 1] j)) ^ (![1, 1] j) ∧
    Function.Injective (![θ, θ + 1] : Fin 2 → ASQuadExt L γ) := by
  let θ : ASQuadExt L γ := ⟨0, 1⟩
  have hθ_sum : θ + (θ + 1) = 1 := by
    ext
    · simp [θ]
    · simp only [add_snd, one_snd, add_zero, θ]
      exact asq_char2_add_self (1 : L)
  have hθ_prod : θ * (θ + 1) = algebraMap L (ASQuadExt L γ) γ := by
    ext
    · simp [θ]
    · simp only [mul_snd, add_fst, add_snd, one_fst, one_snd, zero_add, add_zero,
        zero_mul, one_mul, algebraMap_snd, θ]
      exact asq_char2_add_self (1 : L)
  refine ⟨?_, ?_⟩
  · rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_one, one_mul,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have h2 : (2 : Polynomial (ASQuadExt L γ)) = 0 := by
      have : (2 : ASQuadExt L γ) = 0 := asq_char2_two_eq_zero
      rw [← map_ofNat Polynomial.C 2, this, map_zero]
    have hnegX : -Polynomial.X = (Polynomial.X : Polynomial (ASQuadExt L γ)) := by
      calc -Polynomial.X = Polynomial.X - (2 : Polynomial (ASQuadExt L γ)) * Polynomial.X := by ring
        _ = Polynomial.X := by rw [h2, zero_mul, sub_zero]
    calc Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (algebraMap L (ASQuadExt L γ) γ)
        = Polynomial.X ^ 2 - Polynomial.C (1 : ASQuadExt L γ) * Polynomial.X +
            Polynomial.C (algebraMap L (ASQuadExt L γ) γ) := by
          rw [map_one, one_mul, sub_eq_add_neg, hnegX]
      _ = Polynomial.X ^ 2 - Polynomial.C (θ + (θ + 1)) * Polynomial.X +
            Polynomial.C (θ * (θ + 1)) := by rw [hθ_sum, hθ_prod]
      _ = (Polynomial.X - Polynomial.C θ) * (Polynomial.X - Polynomial.C (θ + 1)) := by
          rw [map_add, map_mul]; ring
  · intro i j hij
    have hne : θ ≠ θ + 1 := by
      intro heq
      have := congrArg ASQuadExt.fst heq
      simp [θ] at this
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl

end ASQuadValSection

section FrobeniusShrinkageDefectTower

/-- **THEOREM 5A (All-Prime Constructive Frobenius-Shrinkage Defect Tower, `p ≥ 2`):**
Exact telescoping tower `x_k = -∑_{j < k} F^{-(j+1)}(a)` for any prime `p ≥ 2` and any non-`℘` pole
`a ∉ ℘(L)` (`addVal v a < 0`):
- `x_k^p - x_k + a = F^{-k}(a)` with `addVal v (F^{-k}(a)) = addVal v a / p^k < 0`,
- universal defect barrier: `∀ x : L, x^p - x + a ≠ 0 ∧ ¬ HasValGt v (x^p - x + a) 0 ∧ addVal v (x^p - x + a) ≤ 0`,
- and `addVal v (x^p - x + a)` approaches `0⁻` arbitrarily closely (`∀ ε > 0, ∃ x, -ε < addVal < 0`). -/
theorem frobenius_shrinkage_defect_tower
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact (Nat.Prime p)] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {a : L} (ha_ne : a ≠ 0) (ha_neg : addVal v a < 0) (ha_not_wp : ¬ InWP p a) :
    (∀ k : ℕ,
      let x_k : L := -∑ j ∈ Finset.range k, frobInv p (j + 1) a
      x_k ^ p - x_k + a = frobInv p k a ∧
      frobInv p k a ≠ 0 ∧
      addVal v (frobInv p k a) = addVal v a / (p : ℝ) ^ k ∧
      addVal v (x_k ^ p - x_k + a) = addVal v a / (p : ℝ) ^ k ∧
      addVal v (x_k ^ p - x_k + a) < 0) ∧
    (∀ x : L, x ^ p - x + a ≠ 0 ∧ ¬ HasValGt v (x ^ p - x + a) 0 ∧ addVal v (x ^ p - x + a) ≤ 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x : L, x ^ p - x + a ≠ 0 ∧
      -ε < addVal v (x ^ p - x + a) ∧ addVal v (x ^ p - x + a) < 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have htele : ∀ k : ℕ,
      let x_k : L := -∑ j ∈ Finset.range k, frobInv p (j + 1) a
      x_k ^ p - x_k + a = frobInv p k a := by
    intro k
    induction k with
    | zero =>
      simp [frobInv_zero, hp.out.ne_zero]
    | succ k ih =>
      change wp p (-∑ j ∈ Finset.range (k + 1), frobInv p (j + 1) a) + a = frobInv p (k + 1) a
      rw [Finset.sum_range_succ, neg_add, wp_add]
      have hprev : wp p (-∑ j ∈ Finset.range k, frobInv p (j + 1) a) + a = frobInv p k a := ih
      have hneg_step : wp p (-frobInv p (k + 1) a) = -(frobInv p k a - frobInv p (k + 1) a) := by
        rw [wp_neg, wp, frobInv_succ, frobeniusEquiv_symm_pow_p, ← frobInv_succ]
      rw [hneg_step]
      linear_combination hprev
  have hfrob_ne : ∀ k : ℕ, frobInv p k a ≠ 0 := by
    intro k h0
    apply ha_ne
    have := congrArg (fun t : L => t ^ (p ^ k)) h0
    rw [frobInv_pow_p_iter, zero_pow (pow_ne_zero k hp.out.ne_zero)] at this
    exact this
  have hfrob_val : ∀ k : ℕ, addVal v (frobInv p k a) = addVal v a / (p : ℝ) ^ k := by
    intro k
    have hpow : ((p ^ k : ℕ) : ℝ) * addVal v (frobInv p k a) = addVal v a := by
      rw [← addVal_pow v (hfrob_ne k) (p ^ k), frobInv_pow_p_iter]
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    push_cast at hpow
    exact eq_div_of_mul_eq (ne_of_gt hpk_pos) (by linarith)
  have hpart1 : ∀ k : ℕ,
      let x_k : L := -∑ j ∈ Finset.range k, frobInv p (j + 1) a
      x_k ^ p - x_k + a = frobInv p k a ∧
      frobInv p k a ≠ 0 ∧
      addVal v (frobInv p k a) = addVal v a / (p : ℝ) ^ k ∧
      addVal v (x_k ^ p - x_k + a) = addVal v a / (p : ℝ) ^ k ∧
      addVal v (x_k ^ p - x_k + a) < 0 := by
    intro k
    dsimp only
    have h1 := htele k
    have h2 := hfrob_ne k
    have h3 := hfrob_val k
    have h4 : addVal v ((-∑ j ∈ Finset.range k, frobInv p (j + 1) a) ^ p -
        (-∑ j ∈ Finset.range k, frobInv p (j + 1) a) + a) = addVal v a / (p : ℝ) ^ k := by
      rw [h1, h3]
    have h5 : addVal v ((-∑ j ∈ Finset.range k, frobInv p (j + 1) a) ^ p -
        (-∑ j ∈ Finset.range k, frobInv p (j + 1) a) + a) < 0 := by
      rw [h4]
      exact div_neg_of_neg_of_pos ha_neg (pow_pos hp_pos k)
    exact ⟨h1, h2, h3, h4, h5⟩
  have hpart2 : ∀ x : L, x ^ p - x + a ≠ 0 ∧ ¬ HasValGt v (x ^ p - x + a) 0 ∧
      addVal v (x ^ p - x + a) ≤ 0 := by
    intro x
    have hne : x ^ p - x + a ≠ 0 := by
      intro h0
      apply ha_not_wp
      refine ⟨-x, ?_⟩
      rw [wp_neg, wp]
      linear_combination -h0
    have hnotgt : ¬ HasValGt v (x ^ p - x + a) 0 := by
      intro hgt
      have hlt1 : v (x ^ p - x + a) < 1 := (val_lt_one_iff_hasValGt_zero v _).mpr hgt
      have hin : InWP p (x ^ p - x + a) := hHensel _ hlt1
      apply ha_not_wp
      have hsub := inWP_sub p hin ⟨x, rfl⟩
      simpa [wp] using hsub
    have hle : addVal v (x ^ p - x + a) ≤ 0 := by
      by_contra hlt
      push Not at hlt
      exact hnotgt (Or.inr hlt)
    exact ⟨hne, hnotgt, hle⟩
  have hpart3 : ∀ ε : ℝ, 0 < ε → ∃ x : L, x ^ p - x + a ≠ 0 ∧
      -ε < addVal v (x ^ p - x + a) ∧ addVal v (x ^ p - x + a) < 0 := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt ((-addVal v a) / ε)
    have hk_pow : (k : ℝ) < (p : ℝ) ^ k := by
      have hnat : k < p ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le k)
      exact_mod_cast hnat
    have hpk_gt : -addVal v a < ε * (p : ℝ) ^ k := by
      have h1 : (-addVal v a) / ε < (p : ℝ) ^ k := hk.trans hk_pow
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    let x_k : L := -∑ j ∈ Finset.range k, frobInv p (j + 1) a
    obtain ⟨h1, h2, _, h4, h5⟩ := hpart1 k
    refine ⟨x_k, by rw [h1]; exact h2, ?_, h5⟩
    rw [h4]
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    rw [lt_div_iff₀ hpk_pos]
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **THEOREM 5B (All-Prime Constructive Frobenius-Shrinkage `W₁` Defect Flooding, `p ≥ 2`):**
For ANY prime `p ≥ 2`, ANY `a ≠ 0` with `addVal v a < 0` (including non-`℘` defect poles `a ∉ ℘(L)`!),
and ANY target `ξ : L`, there exists `x : L` such that `x^p - x + a ≠ 0`, `addVal v (x^p - x + a) < 0`,
and `ASEq p (a / (x^p - x + a)) ξ`. Thus even when the defect tower has NO zero in `L`, the reciprocal
`a / (x^p - x + a)` still surjects onto 100% of `L / ℘(L)`! -/
theorem frobenius_shrinkage_defect_flooding_W1
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact (Nat.Prime p)] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {a : L} (ha_ne : a ≠ 0) (ha_neg : addVal v a < 0)
    (ξ : L) :
    ∃ x : L, x ^ p - x + a ≠ 0 ∧ addVal v (x ^ p - x + a) < 0 ∧
      ASEq p (a / (x ^ p - x + a)) ξ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hfrob_ne : ∀ {u : L}, u ≠ 0 → ∀ k : ℕ, frobInv p k u ≠ 0 := by
    intro u hu k h0
    apply hu
    have := congrArg (fun t : L => t ^ (p ^ k)) h0
    rw [frobInv_pow_p_iter, zero_pow (pow_ne_zero k hp.out.ne_zero)] at this
    exact this
  have hfrob_val : ∀ {u : L}, u ≠ 0 → ∀ k : ℕ, addVal v (frobInv p k u) = addVal v u / (p : ℝ) ^ k := by
    intro u hu k
    have hpow : ((p ^ k : ℕ) : ℝ) * addVal v (frobInv p k u) = addVal v u := by
      rw [← addVal_pow v (hfrob_ne hu k) (p ^ k), frobInv_pow_p_iter]
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    push_cast at hpow
    exact eq_div_of_mul_eq (ne_of_gt hpk_pos) (by linarith)
  have hasEq_symm : ∀ {u w : L}, ASEq p u w → ASEq p w u := by
    intro u w h
    obtain ⟨t, ht⟩ := h
    refine ⟨-t, ?_⟩
    rw [wp_neg, ht]; ring
  have hasEq_trans : ∀ {u w z : L}, ASEq p u w → ASEq p w z → ASEq p u z := by
    intro u w z h1 h2
    have h := inWP_add p h1 h2
    simpa [ASEq] using h
  let A : ℝ := -addVal v a
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hcM_exists : ∃ c_M : L, c_M ≠ 0 ∧ ASEq p c_M ξ ∧ -A / 2 < addVal v c_M ∧ addVal v c_M < 0 := by
    by_cases hξ_neg : ξ ≠ 0 ∧ addVal v ξ < 0
    · obtain ⟨hξ_ne, hξ_lt⟩ := hξ_neg
      obtain ⟨M, hM⟩ := exists_nat_gt ((-addVal v ξ) / (A / 2))
      have hM_pow : (M : ℝ) < (p : ℝ) ^ M := by
        have hnat : M < p ^ M := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le M)
        exact_mod_cast hnat
      have hpM_pos : (0 : ℝ) < (p : ℝ) ^ M := pow_pos hp_pos M
      have hgt : -addVal v ξ < (A / 2) * (p : ℝ) ^ M := by
        have h1 : (-addVal v ξ) / (A / 2) < (p : ℝ) ^ M := hM.trans hM_pow
        have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < A / 2)).mp h1
        linarith
      refine ⟨frobInv p M ξ, hfrob_ne hξ_ne M, hasEq_symm (asEq_frobInv p M ξ), ?_, ?_⟩
      · rw [hfrob_val hξ_ne M, lt_div_iff₀ hpM_pos]; linarith
      · rw [hfrob_val hξ_ne M]; exact div_neg_of_neg_of_pos hξ_lt hpM_pos
    · have hξ_ge : HasValGe v ξ 0 := by
        by_cases hξ0 : ξ = 0
        · exact Or.inl hξ0
        · right; by_contra hlt; push Not at hlt; exact hξ_neg ⟨hξ0, hlt⟩
      let b : L := frobInv p 3 a
      have hb_ne : b ≠ 0 := hfrob_ne ha_ne 3
      have hb_val : addVal v b = addVal v a / (p : ℝ) ^ 3 := hfrob_val ha_ne 3
      have hbp_ne : b ^ p ≠ 0 := pow_ne_zero p hb_ne
      have hbp_val : addVal v (b ^ p) = addVal v a / (p : ℝ) ^ 2 := by
        rw [addVal_pow v hb_ne p, hb_val]
        have hp0 : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
        field_simp [hp0]
      have hbp_lt_b : addVal v (b ^ p) < addVal v (-b) := by
        rw [addVal_neg, hbp_val, hb_val]
        have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos hp_pos 2
        have hp3_pos : (0 : ℝ) < (p : ℝ) ^ 3 := pow_pos hp_pos 3
        rw [div_lt_div_iff₀ hp2_pos hp3_pos]
        have hlt_pow : (p : ℝ) ^ 2 < (p : ℝ) ^ 3 := by nlinarith
        nlinarith
      have hwpb : wp p b ≠ 0 ∧ addVal v (wp p b) = addVal v a / (p : ℝ) ^ 2 := by
        have h := addVal_add_eq_left v hbp_ne (neg_ne_zero.mpr hb_ne) hbp_lt_b
        simpa [wp, sub_eq_add_neg, hbp_val] using h
      have hwpb_lt0 : addVal v (wp p b) < 0 := by
        rw [hwpb.2]; exact div_neg_of_neg_of_pos ha_neg (pow_pos hp_pos 2)
      have hwpb_gt : -A / 2 < addVal v (wp p b) := by
        rw [hwpb.2]
        have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos hp_pos 2
        rw [lt_div_iff₀ hp2_pos]
        have hp2_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        dsimp only [A]
        nlinarith
      have hξ_gt : HasValGt v ξ (addVal v (wp p b)) :=
        hasValGe_imp_hasValGt v hwpb_lt0 hξ_ge
      have hcM_val : ξ + wp p b ≠ 0 ∧ addVal v (ξ + wp p b) = addVal v (wp p b) := by
        have h := addVal_add_eq_of_hasValGt v (x := wp p b) (y := ξ) hwpb.1 hξ_gt
        rwa [add_comm] at h
      refine ⟨ξ + wp p b, hcM_val.1, ⟨b, by ring⟩, by rw [hcM_val.2]; exact hwpb_gt,
        by rw [hcM_val.2]; exact hwpb_lt0⟩
  obtain ⟨c_M, hcM_ne, hcM_asEq, hcM_gt, hcM_lt⟩ := hcM_exists
  let δ : ℝ := -addVal v c_M
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h2δ_lt_A : 2 * δ < A := by dsimp only [δ]; linarith
  let y₀ : L := a / c_M
  have hy₀_ne : y₀ ≠ 0 := div_ne_zero ha_ne hcM_ne
  have hy₀_val : addVal v y₀ = -A + δ := by
    dsimp only [y₀, A, δ]
    rw [div_eq_mul_inv, addVal_mul v ha_ne (inv_ne_zero hcM_ne), BoundedASOverR1.addVal_inv v hcM_ne]
    ring
  let d : L := a - y₀
  have hy'_exists : ∃ y' : L, ASEq p y' d ∧ HasValGt v y' (-A + 2 * δ) := by
    by_cases hd_neg : d ≠ 0 ∧ addVal v d < 0
    · obtain ⟨hd_ne, _⟩ := hd_neg
      have hgap_pos : 0 < A - 2 * δ := by linarith
      obtain ⟨K, hK⟩ := exists_nat_gt ((-addVal v d) / (A - 2 * δ))
      have hK_pow : (K : ℝ) < (p : ℝ) ^ K := by
        have hnat : K < p ^ K := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le K)
        exact_mod_cast hnat
      have hpK_pos : (0 : ℝ) < (p : ℝ) ^ K := pow_pos hp_pos K
      have hgt : -addVal v d < (A - 2 * δ) * (p : ℝ) ^ K := by
        have h1 : (-addVal v d) / (A - 2 * δ) < (p : ℝ) ^ K := hK.trans hK_pow
        have h2 := (div_lt_iff₀ hgap_pos).mp h1
        linarith
      refine ⟨frobInv p K d, hasEq_symm (asEq_frobInv p K d), Or.inr ?_⟩
      rw [hfrob_val hd_ne K, lt_div_iff₀ hpK_pos]
      linarith
    · have hd_ge : HasValGe v d 0 := by
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · right; by_contra hlt; push Not at hlt; exact hd_neg ⟨hd0, hlt⟩
      exact ⟨d, asEq_refl p d, hasValGe_imp_hasValGt v (by linarith) hd_ge⟩
  obtain ⟨y', hy'_asEq, hy'_gt⟩ := hy'_exists
  let y : L := y₀ + y'
  have hy_sub_a : InWP p (y - a) := by
    have heq : y - a = y' - d := by dsimp only [y, d]; ring
    rw [heq]; exact hy'_asEq
  obtain ⟨x, hx⟩ := hy_sub_a
  have hxy : x ^ p - x + a = y := by
    have : wp p x = y - a := hx
    rw [wp] at this
    linear_combination this
  have hy'_gt_y₀ : HasValGt v y' (addVal v y₀) := by
    rw [hy₀_val]; exact hasValGt_mono v (by linarith) hy'_gt
  have hy_val : y ≠ 0 ∧ addVal v y = -A + δ := by
    have h := addVal_add_eq_of_hasValGt v hy₀_ne hy'_gt_y₀
    rw [hy₀_val] at h
    exact h
  have hy_lt0 : addVal v y < 0 := by rw [hy_val.2]; linarith
  have hdiff_eq : a / y - c_M = -(c_M * y') / y := by
    have hcy : c_M * y = a + c_M * y' := by
      change c_M * (a / c_M + y') = a + c_M * y'
      rw [mul_add, mul_div_cancel₀ a hcM_ne]
    apply mul_right_cancel₀ hy_val.1
    rw [sub_mul, div_mul_cancel₀ _ hy_val.1, div_mul_cancel₀ _ hy_val.1, hcy]
    ring
  have hdiff_gt0 : HasValGt v (a / y - c_M) 0 := by
    rw [hdiff_eq]
    by_cases hy'0 : y' = 0
    · left; simp [hy'0]
    · right
      have hy'_val : -A + 2 * δ < addVal v y' := hy'_gt.resolve_left hy'0
      rw [neg_div, addVal_neg, div_eq_mul_inv,
        addVal_mul v (mul_ne_zero hcM_ne hy'0) (inv_ne_zero hy_val.1),
        addVal_mul v hcM_ne hy'0, BoundedASOverR1.addVal_inv v hy_val.1, hy_val.2]
      dsimp only [δ]
      linarith
  have hay_asEq_cM : ASEq p (a / y) c_M :=
    hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hdiff_gt0)
  refine ⟨x, by rw [hxy]; exact hy_val.1, by rw [hxy]; exact hy_lt0, ?_⟩
  rw [hxy]
  exact hasEq_trans hay_asEq_cM hcM_asEq

end FrobeniusShrinkageDefectTower

/-! ### Part 5B: Complete Characteristic-2 Conics (All Non-Wild-Arf Cases) via `ASQuadExt`, Section 4, & Section 2 -/

section Char2Conics

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))

private lemma c2_two_zero {R : Type*} [Ring R] [CharP R 2] : (2 : R) = 0 :=
  CharP.cast_eq_zero R 2

private lemma c2_add_self {R : Type*} [CommRing R] [CharP R 2] (x : R) : x + x = 0 := by
  calc x + x = (2 : R) * x := by ring
    _ = 0 := by rw [c2_two_zero, zero_mul]

private lemma c2_neg_eq {R : Type*} [CommRing R] [CharP R 2] (x : R) : -x = x :=
  neg_eq_of_add_eq_zero_right (c2_add_self x)

private lemma c2_sub_eq_add {R : Type*} [CommRing R] [CharP R 2] (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, c2_neg_eq]

private lemma c2_projChart1_eq_sum_of_subset (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (S : Finset (Fin 2 →₀ ℕ)) (hS : G.support ⊆ S) :
    projChart1 D G = ∑ d ∈ S, MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) (D - d 0 - d 1) + Finsupp.single (1 : Fin 2) (d 1)) (G.coeff d) :=
  Finset.sum_subset hS fun d _ hd => by rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]

private lemma c2_projChart2_eq_sum_of_subset (D : ℕ) (G : MvPolynomial (Fin 2) L)
    (S : Finset (Fin 2 →₀ ℕ)) (hS : G.support ⊆ S) :
    projChart2 D G = ∑ d ∈ S, MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (D - d 0 - d 1)) (G.coeff d) :=
  Finset.sum_subset hS fun d _ hd => by rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]

/-- Monomial product `X * Y` global all-length `W_n` classification (all primes `p ≥ 2`, `hFinRes` ONLY!). -/
private theorem rat2_XY_global_Wn
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  let G : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)
  let D : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0}
  let ψ : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![(1 : ℤ), 0] 1, AddMonoidAlgebra.single ![(0 : ℤ), 1] 1]
  have haev : MvPolynomial.aeval ψ G = AddMonoidAlgebra.single ![(1 : ℤ), 1] (1 : L) := by
    dsimp only [G, ψ]; rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; fin_cases j <;> simp
  have hdom : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ G) D := by
    rw [haev]; exact isTermwiseMonomialDom_single v one_ne_zero _ D
  have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ
    (MvPolynomial.aeval ψ G) 1 1 (by rw [mul_one, pow_one]) D
    (fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2])
    (fun q₀ hq₀ q hball => by
      have hi := ns_addVal_eq_of_ball v (fun j => by fin_cases j <;> [exact hq₀.1; exact hq₀.2]) hball
      exact ⟨(hi 0).1, (hi 1).1⟩) hdom W
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
  have hpt : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ i)) = q := fun q => by
    funext i; fin_cases i
    · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
    · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
  constructor
  · rintro ⟨q, _, hG1, hsol⟩
    have hG2 : MvPolynomial.eval ![q 0, q 1] G ≠ 0 := by
      have hq : ![q 0, q 1] = (fun i : Fin 2 => mvLaurentEval q (ψ i)) := by
        rw [hpt q]; funext i; fin_cases i <;> rfl
      rwa [hq]
    refine ⟨q 0, q 1, hG2, fun i => ?_⟩
    rw [← mvPolyLocWnEval_congr p (W i) hG1 hG2 (by rw [hpt q]; funext i; fin_cases i <;> rfl)]
    exact hsol i
  · rintro ⟨x, y, hG, hsol⟩
    have hx : x ≠ 0 := fun hx0 => hG (by simp [hx0])
    have hy : y ≠ 0 := fun hy0 => hG (by simp [hy0])
    have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![x, y] (ψ i)) G ≠ 0 := by rwa [hpt ![x, y]]
    exact ⟨![x, y], ⟨hx, hy⟩, hG1, fun i => by rw [mvPolyLocWnEval_congr p (W i) hG1 hG (hpt ![x, y])]; exact hsol i⟩

/-- Hyperbola `X * Y + 1` global all-length `W_n` classification (ALL primes `p ≥ 2`, via Theorem 2D!). -/
theorem rat2_hyperbola_XY_add_one_global_Wn
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + 1))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + 1) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  let G : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + 1
  have h1_ge : HasValGe v (1 : L) 0 := Or.inr (le_of_eq (addVal_one v).symm)
  let d11 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
  have hXY_mon : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) * MvPolynomial.X (1 : Fin 2) =
      MvPolynomial.monomial d11 (1 : L) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp [d11]
  have hG_coeff : ∀ d, G.coeff d = (if d = d11 then (1 : L) else 0) + (if d = 0 then (1 : L) else 0) := fun d => by
    dsimp only [G]; rw [hXY_mon, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_one]
    simp [eq_comm]
  have hG_int : ∀ d, HasValGe v (G.coeff d) 0 := fun d => by
    rw [hG_coeff d]; apply CoupledAS.hasValGe_add v <;> split_ifs <;> first | exact h1_ge | exact Or.inl rfl
  have hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ 2 := fun d hd => by
    have hne := MvPolynomial.mem_support_iff.mp hd; rw [hG_coeff d] at hne
    by_cases h1 : d = d11
    · subst h1; simp [d11]
    · by_cases h0 : d = 0
      · subst h0; simp
      · exfalso; apply hne; simp [h1, h0]
  have hd11_ne_0 : d11 ≠ 0 := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d11] at this
  have hG_supp : G.support ⊆ {d11, 0} := fun d hd => by
    have hne := MvPolynomial.mem_support_iff.mp hd; rw [hG_coeff d] at hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot; push Not at hnot; apply hne; simp [hnot.1, hnot.2]
  have hprod_s : ∀ (i : Fin 2) (k : ℕ),
      (Finsupp.single i k).prod (fun n e => (MvPolynomial.X n : MvPolynomial (Fin 2) L) ^ e) =
        MvPolynomial.X i ^ k := fun i k => Finsupp.prod_single_index (pow_zero _)
  have hP1 : projChart1 2 G = MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2) ^ 2 := by
    rw [c2_projChart1_eq_sum_of_subset 2 G {d11, 0} hG_supp, Finset.sum_insert (by simp [hd11_ne_0]), Finset.sum_singleton]
    have hc1 : G.coeff d11 = 1 := by rw [hG_coeff]; simp [hd11_ne_0]
    have hc0 : G.coeff 0 = 1 := by rw [hG_coeff]; simp [hd11_ne_0.symm]
    rw [hc1, hc0]
    simp only [d11, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.coe_zero, Pi.zero_apply, add_zero, zero_add, Nat.sub_zero, Nat.reduceSub, Finsupp.single_zero]
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_one, one_mul, one_mul, hprod_s, hprod_s, pow_one]
  have hP2 : projChart2 2 G = MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) ^ 2 := by
    rw [c2_projChart2_eq_sum_of_subset 2 G {d11, 0} hG_supp, Finset.sum_insert (by simp [hd11_ne_0]), Finset.sum_singleton]
    have hc1 : G.coeff d11 = 1 := by rw [hG_coeff]; simp [hd11_ne_0]
    have hc0 : G.coeff 0 = 1 := by rw [hG_coeff]; simp [hd11_ne_0.symm]
    rw [hc1, hc0]
    simp only [d11, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.coe_zero, Pi.zero_apply, add_zero, zero_add, Nat.sub_zero, Nat.reduceSub, Finsupp.single_zero]
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_one, one_mul, one_mul, hprod_s, hprod_s, pow_one]
  refine rat2_projective_smooth_curve_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn G hG_int hdeg ?_ ?_ ?_ W
  · intro r₁ r₂ hr₁ hr₂ hgt
    let Gs := MvPolynomial.bind₁ ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G
    have hGs_eq : Gs = MvPolynomial.C (r₁ * r₂ + 1) + MvPolynomial.C r₂ * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C r₁ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) := by
      dsimp only [Gs, G]; simp only [map_add, map_mul, map_one, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hc1 : Gs.coeff (Finsupp.single (1 : Fin 2) 1) = r₁ := by
      rw [hGs_eq, hXY_mon]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_monomial]
      have h0 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have h11 : d11 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d11] at this
      simp [h0.symm, h01, h11]
    left
    change Gs.coeff (Finsupp.single (1 : Fin 2) 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single (1 : Fin 2) 1)) = 0
    rw [hc1]
    have hgt1 : HasValGt v (r₁ * r₂ + 1) 0 := by simpa [G] using hgt
    have hr1_not_gt : ¬ HasValGt v r₁ 0 := by
      intro hr1_gt
      have hmul_gt : HasValGt v (r₁ * r₂) 0 := by simpa using hasValGt_mul_of_gt_ge v hr1_gt hr₂
      have h1_gt : HasValGt v (1 : L) 0 := by
        rw [show (1 : L) = (r₁ * r₂ + 1) - r₁ * r₂ by ring]; exact hasValGt_sub v hgt1 hmul_gt
      have := h1_gt.resolve_left one_ne_zero; rw [addVal_one] at this; linarith
    have hr1_ne : r₁ ≠ 0 := fun h0 => hr1_not_gt (Or.inl h0)
    exact ⟨hr1_ne, le_antisymm (not_lt.mp fun hlt => hr1_not_gt (Or.inr hlt)) (hr₁.resolve_left hr1_ne)⟩
  · intro r _ _
    let H1 := MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] (projChart1 2 G)
    have hH1_eq : H1 = MvPolynomial.C r + MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2) ^ 2 := by
      dsimp only [H1]; rw [hP1]; simp only [map_add, map_pow, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc1 : H1.coeff (Finsupp.single (1 : Fin 2) 1) = 1 := by
      rw [hH1_eq]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
      have h0 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have h2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      simp [h0.symm, h2]
    change H1.coeff (Finsupp.single (1 : Fin 2) 1) ≠ 0 ∧ addVal v (H1.coeff (Finsupp.single (1 : Fin 2) 1)) = 0
    rw [hc1]; exact ⟨one_ne_zero, addVal_one v⟩
  · intro _
    have hc0 : (projChart2 2 G).coeff (Finsupp.single (0 : Fin 2) 1) = 1 := by
      rw [hP2]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
      have h2 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      simp [h2]
    rw [hc0]; exact ⟨one_ne_zero, addVal_one v⟩

/-- **THEOREM 5C (Smooth Char-2 Arf-Integral Conic `Y² + X Y + α X² + 1`, `HasValGe v α 0`, ALL `n ≥ 1`):**
For ANY `α ∈ 𝒪_L` (`HasValGe v α 0`), the projective closure of `Y² + X Y + α X² + 1` in char 2 is smooth
and transverse to `Z = 0`, so Theorem 2D gives an immediate unconditional all-length `W_n` classification! -/
theorem rat2_char2_smooth_arf_conic_global_Wn
    [CharP L 2] [PerfectRing L 2]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {α : L} (hα_ge : HasValGe v α 0)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1
  have h1_ge : HasValGe v (1 : L) 0 := Or.inr (le_of_eq (addVal_one v).symm)
  let d02 : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 2
  let d11 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
  let d20 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 2
  have hXY_mon : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) * MvPolynomial.X (1 : Fin 2) =
      MvPolynomial.monomial d11 (1 : L) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp [d11]
  have hG_coeff : ∀ d, G.coeff d =
      (if d = d02 then (1 : L) else 0) + (if d = d11 then (1 : L) else 0) +
      (if d = d20 then α else 0) + (if d = 0 then (1 : L) else 0) := fun d => by
    dsimp only [G]
    rw [hXY_mon, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_one]
    simp [d02, d20, eq_comm]
  have hG_int : ∀ d, HasValGe v (G.coeff d) 0 := fun d => by
    rw [hG_coeff d]
    refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v ?_ ?_) ?_) ?_ <;>
      split_ifs <;> first | exact h1_ge | exact hα_ge | exact Or.inl rfl
  have hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ 2 := fun d hd => by
    have hne := MvPolynomial.mem_support_iff.mp hd; rw [hG_coeff d] at hne
    by_cases h1 : d = d02
    · subst h1; simp [d02]
    · by_cases h2 : d = d11
      · subst h2; simp [d11]
      · by_cases h3 : d = d20
        · subst h3; simp [d20]
        · by_cases h4 : d = 0
          · subst h4; simp
          · exfalso; apply hne; simp [h1, h2, h3, h4]
  have hne_02_11 : d02 ≠ d11 := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d02, d11] at this
  have hne_02_20 : d02 ≠ d20 := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d02, d20] at this
  have hne_02_0 : d02 ≠ 0 := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [d02] at this
  have hne_11_20 : d11 ≠ d20 := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [d11, d20] at this
  have hne_11_0 : d11 ≠ 0 := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d11] at this
  have hne_20_0 : d20 ≠ 0 := fun h => by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d20] at this
  have hG_supp : G.support ⊆ {d02, d11, d20, 0} := fun d hd => by
    have hne := MvPolynomial.mem_support_iff.mp hd; rw [hG_coeff d] at hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot; push Not at hnot; apply hne; simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
  have hc02 : G.coeff d02 = 1 := by rw [hG_coeff]; simp [hne_02_11, hne_02_20, hne_02_0]
  have hc11 : G.coeff d11 = 1 := by rw [hG_coeff]; simp [hne_02_11.symm, hne_11_20, hne_11_0]
  have hc20 : G.coeff d20 = α := by rw [hG_coeff]; simp [hne_02_20.symm, hne_11_20.symm, hne_20_0]
  have hc00 : G.coeff 0 = 1 := by rw [hG_coeff]; simp [hne_02_0.symm, hne_11_0.symm, hne_20_0.symm]
  have hprod_s : ∀ (i : Fin 2) (k : ℕ),
      (Finsupp.single i k).prod (fun n e => (MvPolynomial.X n : MvPolynomial (Fin 2) L) ^ e) =
        MvPolynomial.X i ^ k := fun i k => Finsupp.prod_single_index (pow_zero _)
  have hP1 : projChart1 2 G = MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C α + MvPolynomial.X (0 : Fin 2) ^ 2 := by
    rw [c2_projChart1_eq_sum_of_subset 2 G {d02, d11, d20, 0} hG_supp,
      Finset.sum_insert (by simp [hne_02_11, hne_02_20, hne_02_0]),
      Finset.sum_insert (by simp [hne_11_20, hne_11_0]),
      Finset.sum_insert (by simp [hne_20_0]), Finset.sum_singleton, hc02, hc11, hc20, hc00]
    simp only [d02, d11, d20, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.coe_zero, Pi.zero_apply, add_zero, zero_add, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Finsupp.single_zero]
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
      map_one, one_mul, one_mul, one_mul, hprod_s, hprod_s, hprod_s, Finsupp.prod_zero_index, pow_one, mul_one]
    ring
  have hP2 : projChart2 2 G = 1 + MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) ^ 2 := by
    rw [c2_projChart2_eq_sum_of_subset 2 G {d02, d11, d20, 0} hG_supp,
      Finset.sum_insert (by simp [hne_02_11, hne_02_20, hne_02_0]),
      Finset.sum_insert (by simp [hne_11_20, hne_11_0]),
      Finset.sum_insert (by simp [hne_20_0]), Finset.sum_singleton, hc02, hc11, hc20, hc00]
    simp only [d02, d11, d20, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.coe_zero, Pi.zero_apply, add_zero, zero_add, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Finsupp.single_zero]
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
      map_one, one_mul, one_mul, one_mul, hprod_s, hprod_s, hprod_s, Finsupp.prod_zero_index, pow_one]
    ring
  have h2P : (2 : MvPolynomial (Fin 2) L) = 0 := by
    rw [← map_ofNat MvPolynomial.C 2, c2_two_zero, map_zero]
  refine rat2_projective_smooth_curve_global_Wn v 2 hHenselVal hHensel hNontriv hFinResidue hn G hG_int hdeg ?_ ?_ ?_ W
  · intro r₁ r₂ hr₁ hr₂ hgt
    let Gs := MvPolynomial.bind₁ ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G
    have hGs_eq : Gs = MvPolynomial.C (r₂ ^ 2 + r₁ * r₂ + α * r₁ ^ 2 + 1) +
        MvPolynomial.C r₂ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C r₁ * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 := by
      dsimp only [Gs, G]
      simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)) ^ 2 +
            (MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2)) * (MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)) +
            MvPolynomial.C α * (MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2)) ^ 2 + 1
          = (MvPolynomial.C r₂ ^ 2 + MvPolynomial.C r₁ * MvPolynomial.C r₂ + MvPolynomial.C α * MvPolynomial.C r₁ ^ 2 + 1) +
            MvPolynomial.C r₂ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C r₁ * MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 +
            (2 : MvPolynomial (Fin 2) L) * (MvPolynomial.C r₂ * MvPolynomial.X (1 : Fin 2) +
              MvPolynomial.C α * MvPolynomial.C r₁ * MvPolynomial.X (0 : Fin 2)) := by ring
        _ = _ := by rw [h2P, zero_mul, add_zero]
    have hc1 : Gs.coeff (Finsupp.single (1 : Fin 2) 1) = r₁ := by
      rw [hGs_eq, hXY_mon]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_monomial]
      have ha1 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have ha2 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have ha3 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have ha4 : d11 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d11] at this
      have ha5 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      simp [ha1.symm, ha2, ha3, ha4, ha5]
    have hc0 : Gs.coeff (Finsupp.single (0 : Fin 2) 1) = r₂ := by
      rw [hGs_eq, hXY_mon]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_monomial]
      have ha1 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have ha2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have ha3 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have ha4 : d11 ≠ Finsupp.single (0 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [d11] at this
      have ha5 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      simp [ha1.symm, ha2, ha3, ha4, ha5]
    have hgt1 : HasValGt v (r₂ ^ 2 + r₁ * r₂ + α * r₁ ^ 2 + 1) 0 := by simpa [G] using hgt
    by_cases hr1_gt : HasValGt v r₁ 0
    · right
      change Gs.coeff (Finsupp.single (0 : Fin 2) 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single (0 : Fin 2) 1)) = 0
      rw [hc0]
      have hr2_not_gt : ¬ HasValGt v r₂ 0 := by
        intro hr2_gt
        have ht1 : HasValGt v (r₂ ^ 2) 0 := by rw [sq]; simpa using hasValGt_mul_of_gt_ge v hr2_gt hr₂
        have ht2 : HasValGt v (r₁ * r₂) 0 := by simpa using hasValGt_mul_of_gt_ge v hr1_gt hr₂
        have ht3 : HasValGt v (α * r₁ ^ 2) 0 := by
          have hr12 : HasValGt v (r₁ ^ 2) 0 := by rw [sq]; simpa using hasValGt_mul_of_gt_ge v hr1_gt hr₁
          simpa using hasValGt_mul_of_ge_gt v hα_ge hr12
        have h1_gt : HasValGt v (1 : L) 0 := by
          rw [show (1 : L) = (r₂ ^ 2 + r₁ * r₂ + α * r₁ ^ 2 + 1) - (r₂ ^ 2 + r₁ * r₂ + α * r₁ ^ 2) by ring]
          exact hasValGt_sub v hgt1 (hasValGt_add v (hasValGt_add v ht1 ht2) ht3)
        have := h1_gt.resolve_left one_ne_zero; rw [addVal_one] at this; linarith
      have hr2_ne : r₂ ≠ 0 := fun h0 => hr2_not_gt (Or.inl h0)
      exact ⟨hr2_ne, le_antisymm (not_lt.mp fun hlt => hr2_not_gt (Or.inr hlt)) (hr₂.resolve_left hr2_ne)⟩
    · left
      change Gs.coeff (Finsupp.single (1 : Fin 2) 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single (1 : Fin 2) 1)) = 0
      rw [hc1]
      have hr1_ne : r₁ ≠ 0 := fun h0 => hr1_gt (Or.inl h0)
      exact ⟨hr1_ne, le_antisymm (not_lt.mp fun hlt => hr1_gt (Or.inr hlt)) (hr₁.resolve_left hr1_ne)⟩
  · intro r _ _
    let H1 := MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] (projChart1 2 G)
    have hH1_eq : H1 = MvPolynomial.C (r ^ 2 + r + α) + MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 2 := by
      dsimp only [H1]; rw [hP1]
      simp only [map_add, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)) ^ 2 + (MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)) +
            MvPolynomial.C α + MvPolynomial.X (0 : Fin 2) ^ 2
          = (MvPolynomial.C r ^ 2 + MvPolynomial.C r + MvPolynomial.C α) + MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 2 +
            (2 : MvPolynomial (Fin 2) L) * (MvPolynomial.C r * MvPolynomial.X (1 : Fin 2)) := by ring
        _ = _ := by rw [h2P, zero_mul, add_zero]
    have hc1 : H1.coeff (Finsupp.single (1 : Fin 2) 1) = 1 := by
      rw [hH1_eq]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
      have ha1 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have ha2 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have ha3 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      simp [ha1.symm, ha2, ha3]
    change H1.coeff (Finsupp.single (1 : Fin 2) 1) ≠ 0 ∧ addVal v (H1.coeff (Finsupp.single (1 : Fin 2) 1)) = 0
    rw [hc1]; exact ⟨one_ne_zero, addVal_one v⟩
  · intro _
    have hc0 : (projChart2 2 G).coeff (Finsupp.single (0 : Fin 2) 1) = 1 := by
      rw [hP2]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      have ha1 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have ha2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have ha3 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 1 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      simp [ha1.symm, ha2, ha3]
    rw [hc0]; exact ⟨one_ne_zero, addVal_one v⟩

/-- Univariate Artin–Schreier quadratic `Y² + Y + γ` in two variables over char 2 (ALL `γ : L`,
splitting over `L` if `γ ∈ ℘(L)` or constructively over `ASQuadExt L γ` if `γ ∉ ℘(L)`!). -/
private theorem rat2_char2_Y2_add_Y_add_const_global_Wn
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n) (γ : L)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) + MvPolynomial.C γ))) :
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) + MvPolynomial.C γ) ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  let Q : Polynomial L := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C γ
  let G : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) + MvPolynomial.C γ
  let G' : MvPolynomial (Fin 2) L := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) Q
  have hQ_eq : G' = G := by
    dsimp only [G', G, Q]; simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)]
  have hdiv : MvPolynomial.bind₁ ψ_id G * MvPolynomial.C 1 = G' ^ 1 := by
    rw [map_one, mul_one, pow_one, hQ_eq]
    have hψ : ψ_id = MvPolynomial.X := by funext j; fin_cases j <;> rfl
    rw [hψ, MvPolynomial.bind₁_X_left]; rfl
  refine rat2_mvPolyLoc_bijection_Wn 2 ψ_id 1 one_ne_zero hdiv id (fun x y => by simp [ψ_id]) W ?_
  have hFinRes := hFinResidue_imp_hFinRes v 2 hHensel hFinResidue
  by_cases hγ : InWP 2 γ
  · obtain ⟨r, hr⟩ := hγ
    have hr_eq : r ^ 2 + r = γ := by rw [← c2_sub_eq_add]; exact hr
    have hQ_split : Q.map (algebraMap L L) =
        Polynomial.C (1 : L) * ∏ j : Fin 2, (Polynomial.X - Polynomial.C (![r, r + 1] j)) ^ (![1, 1] j) := by
      rw [show Q.map (algebraMap L L) = Q from Polynomial.map_id, Fin.prod_univ_two]
      simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_one, one_mul]
      have h2P : (2 : Polynomial L) = 0 := by rw [← map_ofNat Polynomial.C 2, c2_two_zero, map_zero]
      calc Polynomial.X ^ 2 + Polynomial.X + Polynomial.C γ
          = Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (r ^ 2 + r) := by rw [hr_eq]
        _ = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + 1)) +
            (2 : Polynomial L) * (Polynomial.C r * Polynomial.X + Polynomial.X) := by
            simp only [map_add, map_pow, map_one]; ring
        _ = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + 1)) := by
            rw [h2P, zero_mul, add_zero]
    have hinj : Function.Injective (![r, r + 1] : Fin 2 → L) := by
      intro i j hij
      have hne : r ≠ r + 1 := fun h => one_ne_zero (add_left_cancel (a := r) (by simpa using h.symm))
      fin_cases i <;> fin_cases j <;> simp_all
    exact rat2_univariate_general_infinite_res_Wn (L := L) (E := L) v v 2
      (fun _ => rfl) hHensel hHensel hNontriv hFinRes (by decide) hn one_ne_zero hinj
      (fun j => by fin_cases j <;> decide) hQ_split _
  · have : Fact (¬ InWP 2 γ) := ⟨hγ⟩
    let vE := asQuadVal v hHensel hγ
    obtain ⟨hQ_split, hinj⟩ := asQuadExt_poly_splits (L := L) γ
    exact rat2_univariate_general_infinite_res_Wn (L := L) (E := ASQuadExt L γ) v vE 2
      (asQuadVal_ext v hHensel hγ) hHensel (asQuadVal_hensel v hHensel hγ) hNontriv
      (asQuadVal_finRes v hHensel (γ := γ) hFinResidue) (by decide) hn one_ne_zero hinj
      (fun j => by fin_cases j <;> decide) hQ_split _

/-- Homogeneous char-2 quadratic `a X² + b X Y + c Y²` (`b ≠ 0`, `c ≠ 0`) global all-length `W_n`
classification (unconditional for ALL `a, b, c`, including wild `a c / b² ∉ 𝒪_L + ℘(L)`, via `ASQuadExt`
and Theorem 4A!). -/
private theorem rat2_char2_homog_quad_global_Wn
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {a b c : L} (hb : b ≠ 0) (hc : c ≠ 0)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
      MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2
  have hFinRes := hFinResidue_imp_hFinRes v 2 hHensel hFinResidue
  -- Stratum 1: `x = 0, y ≠ 0` (`G(0, y) = c * y²`)
  have hx0 : IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (y : L) (_ : y ≠ 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
    let D1 : Set (Fin 1 → L) := {q | q 0 ≠ 0}
    let ψ0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![(1 : ℤ)] 1]
    have haev : MvPolynomial.aeval ψ0 G = AddMonoidAlgebra.single ![(2 : ℤ)] c := by
      dsimp only [G, ψ0]
      simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add]
      rw [AddMonoidAlgebra.single_pow, one_pow]
      change AddMonoidAlgebra.single (0 : Fin 1 → ℤ) c * AddMonoidAlgebra.single _ 1 = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      congr 1; funext j; rw [Subsingleton.elim j 0]; simp
    have hdom : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ0 G) D1 := by
      rw [haev]; exact isTermwiseMonomialDom_single v hc _ D1
    have hch := rat2_laurent_monomial_chart_Wn v 2 hHensel hNontriv hFinRes hn G ψ0
      (MvPolynomial.aeval ψ0 G) 1 1 (by rw [mul_one, pow_one]) D1
      (fun q hq j => by rw [Subsingleton.elim j 0]; exact hq)
      (fun q₀ hq₀ q hball => (ns_addVal_eq_of_ball v (fun j => by rw [Subsingleton.elim j 0]; exact hq₀) hball 0).1) hdom W
    refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_) hch
    have hpt : ∀ q : Fin 1 → L, (fun i : Fin 2 => mvLaurentEval q (ψ0 i)) = ![0, q 0] := fun q => by
      funext i; fin_cases i
      · simp [ψ0, mvLaurentEval]
      · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_one]; simp
    constructor
    · rintro ⟨q, hq, hG1, hsol⟩
      have hG2 : MvPolynomial.eval ![0, q 0] G ≠ 0 := by rwa [← hpt q]
      exact ⟨q 0, hq, hG2, fun i => by rw [← mvPolyLocWnEval_congr 2 (W i) hG1 hG2 (hpt q)]; exact hsol i⟩
    · rintro ⟨y, hy, hG2, hsol⟩
      have hG1 : MvPolynomial.eval (fun i : Fin 2 => mvLaurentEval ![y] (ψ0 i)) G ≠ 0 := by rwa [hpt ![y]]
      exact ⟨![y], hy, hG1, fun i => by rw [mvPolyLocWnEval_congr 2 (W i) hG1 hG2 (by rw [hpt ![y]]; rfl)]; exact hsol i⟩
  -- Stratum 2: `x ≠ 0` via `X = s`, `Y = s * (b * c⁻¹ * u)` → `G = s² * (b² c⁻¹) * (u² + u + α)`!
  let α : L := a * c * (b ^ 2)⁻¹
  let Q : Polynomial L := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C α
  let s0Hom : Localization.Away Q →+* AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
    AddMonoidAlgebra.singleZeroRingHom
  let X_img : AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
    AddMonoidAlgebra.single ![(1 : ℤ)] (1 : Localization.Away Q)
  let Y_img : AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
    AddMonoidAlgebra.single ![(1 : ℤ)] (algebraMap (Polynomial L) (Localization.Away Q) (Polynomial.C (b * c⁻¹) * Polynomial.X))
  let ψ_base : MvPolynomial (Fin 2) L →+* AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
    MvPolynomial.eval₂Hom (s0Hom.comp ((algebraMap (Polynomial L) (Localization.Away Q)).comp Polynomial.C)) ![X_img, Y_img]
  have hψ_G_eq : ψ_base G = AddMonoidAlgebra.single ![(2 : ℤ)] (1 : Localization.Away Q) *
      s0Hom (algebraMap (Polynomial L) (Localization.Away Q) (Polynomial.C (b ^ 2 * c⁻¹) * Q)) := by
    have hs0 : ∀ r : Localization.Away Q, s0Hom r = AddMonoidAlgebra.single (0 : Fin 1 → ℤ) r := fun _ => rfl
    have h2v : (2 : ℕ) • ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    have h11 : ![(1 : ℤ)] + ![(1 : ℤ)] = ![(2 : ℤ)] := by funext j; rw [Subsingleton.elim j 0]; simp
    let locA := algebraMap (Polynomial L) (Localization.Away Q)
    have hLHS : ψ_base G = AddMonoidAlgebra.single ![(2 : ℤ)]
        (locA (Polynomial.C a + Polynomial.C b * (Polynomial.C (b * c⁻¹) * Polynomial.X) +
          Polynomial.C c * (Polynomial.C (b * c⁻¹) * Polynomial.X) ^ 2)) := by
      dsimp only [G, ψ_base, X_img, Y_img, locA]
      conv_lhs =>
        simp only [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
      rw [hs0, hs0, hs0, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, one_pow, h2v,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, zero_add, zero_add, h11, mul_one, mul_one,
        ← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
      congr 1; simp only [map_add, map_mul, map_pow]
    have hRHS : AddMonoidAlgebra.single ![(2 : ℤ)] (1 : Localization.Away Q) *
        s0Hom (locA (Polynomial.C (b ^ 2 * c⁻¹) * Q)) =
        AddMonoidAlgebra.single ![(2 : ℤ)] (locA (Polynomial.C (b ^ 2 * c⁻¹) * Q)) := by
      rw [hs0, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rw [hLHS, hRHS]; congr 2
    dsimp only [Q, α]
    have hc1 : b ^ 2 * c⁻¹ * (a * c * (b ^ 2)⁻¹) = a := by field_simp [hb, hc]
    have hc2 : b * (b * c⁻¹) = b ^ 2 * c⁻¹ := by ring
    have hc3 : c * (b * c⁻¹) ^ 2 = b ^ 2 * c⁻¹ := by field_simp [hc]
    rw [mul_add, mul_add, ← map_mul, hc1, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, hc2, ← mul_assoc, ← map_mul, hc3]
    ring
  have hψ_G_unit : IsUnit (ψ_base G) := by
    rw [hψ_G_eq]
    have hu_s : IsUnit (AddMonoidAlgebra.single ![(2 : ℤ)] (1 : Localization.Away Q)) :=
      isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single ![(-2 : ℤ)] 1, by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        have hz : ![(2 : ℤ)] + ![(-2 : ℤ)] = 0 := by funext j; rw [Subsingleton.elim j 0]; simp
        rw [hz]; rfl⟩
    have hu_c : IsUnit (algebraMap (Polynomial L) (Localization.Away Q) (Polynomial.C (b ^ 2 * c⁻¹))) :=
      ((IsUnit.mk0 (b ^ 2 * c⁻¹) (mul_ne_zero (pow_ne_zero 2 hb) (inv_ne_zero hc))).map Polynomial.C).map _
    have hu_Q : IsUnit (algebraMap (Polynomial L) (Localization.Away Q) Q) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Q) Q
    rw [map_mul]
    exact hu_s.mul ((hu_c.mul hu_Q).map s0Hom)
  let φ_xne : Localization.Away G →+* AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ) :=
    IsLocalization.Away.lift G hψ_G_unit
  let W_xne : Fin mw → Wn 2 n (AddMonoidAlgebra (Localization.Away Q) (Fin 1 → ℤ)) :=
    fun i => wnMap 2 n φ_xne (W i)
  have hxne : IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (s u : L) (hs : s ≠ 0) (hu : Q.eval u ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvLaurent1LocWnEval 2 (W_xne i) hs hu) (ξ i) := by
    by_cases hα : InWP 2 α
    · obtain ⟨r, hr⟩ := hα
      have hr_eq : r ^ 2 + r = α := by rw [← c2_sub_eq_add]; exact hr
      have hQ_split : Q.map (algebraMap L L) =
          Polynomial.C (1 : L) * ∏ j : Fin 2, (Polynomial.X - Polynomial.C (![r, r + 1] j)) ^ (![1, 1] j) := by
        rw [show Q.map (algebraMap L L) = Q from Polynomial.map_id, Fin.prod_univ_two]
        simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_one, one_mul]
        have h2P : (2 : Polynomial L) = 0 := by rw [← map_ofNat Polynomial.C 2, c2_two_zero, map_zero]
        calc Polynomial.X ^ 2 + Polynomial.X + Polynomial.C α
            = Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (r ^ 2 + r) := by rw [hr_eq]
          _ = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + 1)) +
              (2 : Polynomial L) * (Polynomial.C r * Polynomial.X + Polynomial.X) := by
              simp only [map_add, map_pow, map_one]; ring
          _ = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + 1)) := by
              rw [h2P, zero_mul, add_zero]
      have hinj : Function.Injective (![r, r + 1] : Fin 2 → L) := by
        intro i j hij
        have hne : r ≠ r + 1 := fun h => one_ne_zero (add_left_cancel (a := r) (by simpa using h.symm))
        fin_cases i <;> fin_cases j <;> simp_all
      exact rat2_laurent_general_poly_global_infinite_res_Wn (L := L) (E := L) v v 2
        (fun _ => rfl) hHensel hHensel hNontriv hFinRes (by decide) hn one_ne_zero hinj
        (fun j => by fin_cases j <;> decide) hQ_split W_xne
    · have : Fact (¬ InWP 2 α) := ⟨hα⟩
      let vE := asQuadVal v hHensel hα
      obtain ⟨hQ_split, hinj⟩ := asQuadExt_poly_splits (L := L) α
      exact rat2_laurent_general_poly_global_infinite_res_Wn (L := L) (E := ASQuadExt L α) v vE 2
        (asQuadVal_ext v hHensel hα) hHensel (asQuadVal_hensel v hHensel hα) hNontriv
        (asQuadVal_finRes v hHensel (γ := α) hFinResidue) (by decide) hn one_ne_zero hinj
        (fun j => by fin_cases j <;> decide) hQ_split W_xne
  refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or 2 hxne hx0)
  have hxne_ev : ∀ (s u : L) (hs : s ≠ 0) (hu : Q.eval u ≠ 0),
      let y := s * (b * c⁻¹ * u)
      MvPolynomial.eval ![s, y] G ≠ 0 ∧
      ∀ (hG : MvPolynomial.eval ![s, y] G ≠ 0) (i : Fin mw),
        mvLaurent1LocWnEval 2 (W_xne i) hs hu = mvPolyLocWnEval 2 (W i) hG := fun s u hs hu => by
    let y : L := s * (b * c⁻¹ * u)
    have hcomp_base : ∀ f : MvPolynomial (Fin 2) L,
        mvLaurent1LocEvalHom s hs u hu (ψ_base f) = MvPolynomial.eval ![s, y] f := fun f => by
      have hhom : (mvLaurent1LocEvalHom s hs u hu).comp ψ_base = MvPolynomial.eval ![s, y] := by
        apply MvPolynomial.ringHom_ext'
        · apply RingHom.ext; intro r₀
          simp only [RingHom.comp_apply, ψ_base, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C, mvLaurent1LocEvalHom]
          change mvLaurentEval ![s] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu)
            (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (algebraMap (Polynomial L) (Localization.Away Q) (Polynomial.C r₀)))) = r₀
          rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]; simp [locEvalHom, IsLocalization.Away.lift_eq]
        · intro j
          simp only [RingHom.comp_apply, ψ_base, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, mvLaurent1LocEvalHom]
          fin_cases j
          · change mvLaurentEval ![s] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) X_img) = s
            dsimp only [X_img]; rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single, Fin.prod_univ_one]; simp
          · change mvLaurentEval ![s] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) Y_img) = y
            dsimp only [Y_img]; rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single, Fin.prod_univ_one]
            simp only [Matrix.cons_val_zero, zpow_one, locEvalHom, IsLocalization.Away.lift_eq,
              Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            dsimp only [y]; ring
      exact congrArg (fun φ => φ f) hhom
    have hG_ne : MvPolynomial.eval ![s, y] G ≠ 0 := by
      rw [← hcomp_base G]; exact (hψ_G_unit.map (mvLaurent1LocEvalHom s hs u hu)).ne_zero
    refine ⟨hG_ne, fun hG i => ?_⟩
    ext k; dsimp only [mvLaurent1LocWnEval, W_xne]; rw [coeff_wnMap, coeff_wnMap, coeff_mvPolyLocWnEval]
    have hcomp : (mvLaurent1LocEvalHom s hs u hu).comp φ_xne = mvPolyLocEvalHom ![s, y] hG := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply RingHom.ext; intro f
      simp only [RingHom.comp_apply, φ_xne, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]; exact hcomp_base f
    exact congrArg (fun φ => φ ((W i).coeff k)) hcomp
  constructor
  · rintro (⟨s, u, hs, hu, hsol⟩ | ⟨y, _, hG, hsol⟩)
    · obtain ⟨hG, hev⟩ := hxne_ev s u hs hu
      exact ⟨s, s * (b * c⁻¹ * u), hG, fun i => by rw [← hev hG i]; exact hsol i⟩
    · exact ⟨0, y, hG, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exfalso; apply hG; rw [hx, hy]; simp
      · right
        have hG0 : MvPolynomial.eval ![0, y] G ≠ 0 := by
          have hpt : ![0, y] = ![x, y] := by rw [hx]
          rwa [hpt]
        exact ⟨y, hy, hG0, fun i => by rw [mvPolyLocWnEval_congr 2 (W i) hG0 hG (by rw [hx])]; exact hsol i⟩
    · left
      let u : L := y * x⁻¹ * (c * b⁻¹)
      have hy_rec : x * (b * c⁻¹ * u) = y := by dsimp only [u]; field_simp [hx, hb, hc]
      have hu : Q.eval u ≠ 0 := by
        intro h0; apply hG
        have hev : MvPolynomial.eval ![x, y] G = x ^ 2 * (b ^ 2 * c⁻¹) * Q.eval u := by
          dsimp only [G, Q, α, u]
          simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
            MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          field_simp [hx, hb, hc]; ring
        rw [hev, h0, mul_zero]
      obtain ⟨hG_rec, hev⟩ := hxne_ev x u hx hu
      exact ⟨x, u, hx, hu, fun i => by rw [hev hG_rec i, mvPolyLocWnEval_congr 2 (W i) hG_rec hG (by rw [hy_rec])]; exact hsol i⟩

private lemma c2_ring_id1 {R : Type*} [CommRing R] (a c ci s t f X Y : R) :
    (a * X ^ 2 + c * (Y + s * X + t) ^ 2 + f) * ci =
      (c * ci) * Y ^ 2 +
      2 * ((a * X ^ 2 + f + c * (Y * s * X + Y * t + s * X * t)) * ci) +
      ((c * s ^ 2 - a) * X ^ 2 + (c * t ^ 2 - f)) * ci := by ring

private lemma c2_ring_id2 {R : Type*} [CommRing R] (a c d e f ec s sc X Y : R) :
    (a * X ^ 2 + c * (ec * Y + s * X) ^ 2 + d * X + e * (ec * Y + s * X) + f) * sc =
      (c * ec ^ 2 * sc) * Y ^ 2 + (e * ec * sc) * Y + (f * sc) +
      (a + c * s ^ 2) * X ^ 2 * sc + (d + e * s) * X * sc +
      2 * (c * ec * s * X * Y * sc) := by ring

private lemma c2_ring_id3 {R : Type*} [CommRing R] (a c d e f s di X Y : R) :
    a * (di * (Y + c * X ^ 2 + e * X + f)) ^ 2 +
      c * (X + s * (di * (Y + c * X ^ 2 + e * X + f))) ^ 2 +
      d * (di * (Y + c * X ^ 2 + e * X + f)) +
      e * (X + s * (di * (Y + c * X ^ 2 + e * X + f))) + f =
      (a + c * s ^ 2) * (di * (Y + c * X ^ 2 + e * X + f)) ^ 2 +
      2 * (c * X * s * (di * (Y + c * X ^ 2 + e * X + f))) +
      ((d + e * s) * di) * (Y + c * X ^ 2 + e * X + f) +
      (c * X ^ 2 + e * X + f) := by ring

private lemma c2_ring_id3b {R : Type*} [CommRing R] (Y A B C : R) :
    (Y + A + B + C) + (A + B + C) = Y + 2 * (A + B + C) := by ring

private lemma c2_ring_id4 {R : Type*} [CommRing R] (a b bi d e f eb ab db X Y : R) :
    a * (X + eb) ^ 2 + b * (X + eb) * (Y + ab * X + db) +
      d * (X + eb) + e * (Y + ab * X + db) + f =
      b * X * Y + (f + a * eb ^ 2 + d * e * bi) +
      (a + b * ab) * X ^ 2 + (d + b * db) * X + (e + b * eb) * Y +
      (e * ab + b * eb * ab) * X + (e * db + b * eb * db) +
      2 * (a * eb * X) + (d * eb - d * e * bi) := by ring

private lemma c2_ring_id5 {R : Type*} [CommRing R] (a b bi c d e f eb db X Y : R) :
    a * (X + eb) ^ 2 + b * (X + eb) * (Y + db) + c * (Y + db) ^ 2 +
      d * (X + eb) + e * (Y + db) + f =
      a * X ^ 2 + b * X * Y + c * Y ^ 2 +
      (f + a * eb ^ 2 + c * db ^ 2 + d * e * bi) +
      (d + b * db) * X + (e + b * eb) * Y +
      2 * (a * eb * X + c * db * Y) +
      (d * eb + e * db + b * eb * db - d * e * bi) := by ring

private lemma c2_ring_id6 {R : Type*} [CommRing R] (a b c f fi r1 r2 u X Y : R) :
    (a * (r1 * X) ^ 2 + b * (r1 * X) * (r2 * (Y + u * X)) +
      c * (r2 * (Y + u * X)) ^ 2 + f) * fi =
      (c * r2 ^ 2 * fi) * Y ^ 2 + (b * r1 * r2 * fi) * (X * Y) +
      ((a * r1 ^ 2 + b * r1 * r2 * u + c * r2 ^ 2 * u ^ 2) * fi) * X ^ 2 +
      f * fi + 2 * (c * r2 ^ 2 * u * X * Y * fi) := by ring

private lemma bind₁_add {R σ τ : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (p q : MvPolynomial σ R) :
    MvPolynomial.bind₁ f (p + q) = MvPolynomial.bind₁ f p + MvPolynomial.bind₁ f q := map_add _ _ _

private lemma bind₁_mul {R σ τ : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (p q : MvPolynomial σ R) :
    MvPolynomial.bind₁ f (p * q) = MvPolynomial.bind₁ f p * MvPolynomial.bind₁ f q := map_mul _ _ _

private lemma bind₁_pow {R σ τ : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) (k : ℕ) :
    MvPolynomial.bind₁ f (p ^ k) = MvPolynomial.bind₁ f p ^ k := map_pow _ _ _

private lemma bind₁_comp_eq {R σ : Type*} [CommSemiring R] (g f : σ → MvPolynomial σ R)
    (p : MvPolynomial σ R) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.bind₁ g (f i)) p =
      MvPolynomial.bind₁ g (MvPolynomial.bind₁ f p) := by
  change (MvPolynomial.bind₁ (fun i => MvPolynomial.bind₁ g (f i))) p =
    ((MvPolynomial.bind₁ g).comp (MvPolynomial.bind₁ f)) p
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp

private theorem rat2_X1_sq_global_Wn
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq 2 u s)
    {n mw : ℕ} (hn : 1 ≤ n)
    (W : Fin mw → Wn 2 n (Localization.Away ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ 2))) :
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ 2) ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  let X1 : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2)
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away X1) (X1 ^ 2)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away X1) X1).pow 2
  let φ : Localization.Away (X1 ^ 2) →+* Localization.Away X1 := IsLocalization.Away.lift (X1 ^ 2) hunit
  refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_)
    (rat2_X1_global_Wn v 2 hHensel hNontriv hFinRes hn (fun i => wnMap 2 n φ (W i)))
  have hrel : ∀ (x y : L) (h1 : MvPolynomial.eval ![x, y] X1 ≠ 0) (h2 : MvPolynomial.eval ![x, y] (X1 ^ 2) ≠ 0) (i : Fin mw),
      mvPolyLocWnEval 2 (wnMap 2 n φ (W i)) h1 = mvPolyLocWnEval 2 (W i) h2 := fun x y h1 h2 i => by
    ext k; simp only [coeff_mvPolyLocWnEval, coeff_wnMap]
    have hcomp : (mvPolyLocEvalHom ![x, y] h1).comp φ = mvPolyLocEvalHom ![x, y] h2 := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (X1 ^ 2)); apply RingHom.ext; intro f
      simp only [RingHom.comp_apply, φ, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
    exact congrArg (fun g => g ((W i).coeff k)) hcomp
  constructor
  · rintro ⟨x, y, h1, hsol⟩
    have h2 : MvPolynomial.eval ![x, y] (X1 ^ 2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero 2 h1
    exact ⟨x, y, h2, fun i => by rw [← hrel x y h1 h2 i]; exact hsol i⟩
  · rintro ⟨x, y, h2, hsol⟩
    have h1 : MvPolynomial.eval ![x, y] X1 ≠ 0 := fun h0 => h2 (by rw [map_pow, h0, zero_pow (by decide : 2 ≠ 0)])
    exact ⟨x, y, h1, fun i => by rw [hrel x y h1 h2 i]; exact hsol i⟩

/-- Helper for char-2 conics with `b = 0, c ≠ 0`: `a₀ X² + c₀ Y² + d₀ X + e₀ Y + f₀`. -/
private theorem rat2_char2_b0_cne_global_Wn
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a₀ c₀ d₀ e₀ f₀ : L) (hc₀ : c₀ ≠ 0)
    (W₀ : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C c₀ * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀))) :
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 +
            MvPolynomial.C c₀ * MvPolynomial.X (1 : Fin 2) ^ 2 +
            MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀) ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W₀ i) hG) (ξ i) := by
  have hFinRes := hFinResidue_imp_hFinRes v 2 hHensel hFinResidue
  have h2P : (2 : MvPolynomial (Fin 2) L) = 0 := by rw [← map_ofNat MvPolynomial.C 2, c2_two_zero, map_zero]
  let s : L := frobInv 2 1 (a₀ * c₀⁻¹)
  have hs_sq : c₀ * s ^ 2 = a₀ := by
    have h1 : s ^ 2 = a₀ * c₀⁻¹ := by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (a₀ * c₀⁻¹)
    rw [h1]; field_simp [hc₀]
  let d₁ : L := d₀ + e₀ * s
  by_cases hd₁ : d₁ = 0
  · by_cases he₀ : e₀ = 0
    · let t : L := frobInv 2 1 (f₀ * c₀⁻¹)
      have ht_sq : c₀ * t ^ 2 = f₀ := by
        have h1 : t ^ 2 = f₀ * c₀⁻¹ := by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f₀ * c₀⁻¹)
        rw [h1]; field_simp [hc₀]
      let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2) + MvPolynomial.C s * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C t]
      have hdiv : MvPolynomial.bind₁ ψ
          (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C c₀ * MvPolynomial.X (1 : Fin 2) ^ 2 +
            MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀) *
          MvPolynomial.C c₀⁻¹ = ((MvPolynomial.X (1 : Fin 2)) ^ 2) ^ 1 := by
        rw [pow_one]
        have hd₀0 : d₀ = 0 := by dsimp only [d₁] at hd₁; rw [he₀, zero_mul, add_zero] at hd₁; exact hd₁
        dsimp only [ψ]; rw [he₀, hd₀0, map_zero, zero_mul, zero_mul, add_zero, add_zero]
        simp only [bind₁_add, bind₁_mul, bind₁_pow, MvPolynomial.bind₁_C_right,
          MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hc1 : (MvPolynomial.C c₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C s ^ 2 = MvPolynomial.C a₀ := by
          rw [← map_pow, ← map_mul, hs_sq]
        have hc2 : (MvPolynomial.C c₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C t ^ 2 = MvPolynomial.C f₀ := by
          rw [← map_pow, ← map_mul, ht_sq]
        have hc3 : (MvPolynomial.C c₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C c₀⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc₀, map_one]
        rw [c2_ring_id1, hc1, hc2, hc3, h2P]
        simp only [one_mul, zero_mul, sub_self, add_zero]
      refine rat2_mvPolyLoc_bijection_Wn 2 ψ c₀⁻¹ (inv_ne_zero hc₀) hdiv
        (fun xy => (xy.1, xy.2 - s * xy.1 - t))
        (fun x y => by
          simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
          exact ⟨trivial, by ring⟩) W₀ ?_
      exact rat2_X1_sq_global_Wn v hHensel hNontriv hFinRes hn _
    · let γ : L := c₀ * f₀ * (e₀ ^ 2)⁻¹
      let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C (e₀ * c₀⁻¹) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C s * MvPolynomial.X (0 : Fin 2)]
      have hdiv : MvPolynomial.bind₁ ψ
          (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C c₀ * MvPolynomial.X (1 : Fin 2) ^ 2 +
            MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀) *
          MvPolynomial.C (c₀ * (e₀ ^ 2)⁻¹) =
          (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) + MvPolynomial.C γ) ^ 1 := by
        rw [pow_one]; dsimp only [ψ, γ]
        simp only [bind₁_add, bind₁_mul, bind₁_pow, MvPolynomial.bind₁_C_right,
          MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd₀_eq : d₀ + e₀ * s = 0 := hd₁
        have hc_a : a₀ + c₀ * s ^ 2 = 0 := by rw [hs_sq]; exact c2_add_self a₀
        have hc_y2 : c₀ * (e₀ * c₀⁻¹) ^ 2 * (c₀ * (e₀ ^ 2)⁻¹) = 1 := by field_simp [hc₀, he₀]
        have hc_y1 : e₀ * (e₀ * c₀⁻¹) * (c₀ * (e₀ ^ 2)⁻¹) = 1 := by field_simp [hc₀, he₀]
        have hc_x2 : (MvPolynomial.C a₀ + MvPolynomial.C c₀ * MvPolynomial.C s ^ 2 : MvPolynomial (Fin 2) L) = 0 := by
          rw [← map_pow, ← map_mul, ← map_add, hc_a, map_zero]
        have hc_x1 : (MvPolynomial.C d₀ + MvPolynomial.C e₀ * MvPolynomial.C s : MvPolynomial (Fin 2) L) = 0 := by
          rw [← map_mul, ← map_add, hd₀_eq, map_zero]
        have hcy2 : (MvPolynomial.C c₀ * MvPolynomial.C (e₀ * c₀⁻¹) ^ 2 * MvPolynomial.C (c₀ * (e₀ ^ 2)⁻¹) : MvPolynomial (Fin 2) L) = 1 := by
          rw [← map_pow, ← map_mul, ← map_mul, hc_y2, map_one]
        have hcy1 : (MvPolynomial.C e₀ * MvPolynomial.C (e₀ * c₀⁻¹) * MvPolynomial.C (c₀ * (e₀ ^ 2)⁻¹) : MvPolynomial (Fin 2) L) = 1 := by
          rw [← map_mul, ← map_mul, hc_y1, map_one]
        have hcf : (MvPolynomial.C f₀ * MvPolynomial.C (c₀ * (e₀ ^ 2)⁻¹) : MvPolynomial (Fin 2) L) = MvPolynomial.C (c₀ * f₀ * (e₀ ^ 2)⁻¹) := by
          rw [← map_mul]; congr 1; ring
        rw [c2_ring_id2, hcy2, hcy1, hcf, hc_x2, hc_x1, h2P]
        simp only [one_mul, zero_mul, add_zero]
      refine rat2_mvPolyLoc_bijection_Wn 2 ψ (c₀ * (e₀ ^ 2)⁻¹) (mul_ne_zero hc₀ (inv_ne_zero (pow_ne_zero 2 he₀))) hdiv
        (fun xy => (xy.1, (xy.2 - s * xy.1) * (c₀ * e₀⁻¹)))
        (fun x y => by
          simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
          exact ⟨trivial, by field_simp [hc₀, he₀]; ring⟩) W₀ ?_
      exact rat2_char2_Y2_add_Y_add_const_global_Wn v hHensel hNontriv hFinResidue hn γ _
  · let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.C d₁⁻¹ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C c₀ * MvPolynomial.X (0 : Fin 2) ^ 2 +
          MvPolynomial.C e₀ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C f₀),
        MvPolynomial.X (0 : Fin 2) + MvPolynomial.C s *
          (MvPolynomial.C d₁⁻¹ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C c₀ * MvPolynomial.X (0 : Fin 2) ^ 2 +
            MvPolynomial.C e₀ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C f₀))]
    have hdiv : MvPolynomial.bind₁ ψ
        (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C c₀ * MvPolynomial.X (1 : Fin 2) ^ 2 +
          MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀) *
        MvPolynomial.C 1 = (MvPolynomial.X (1 : Fin 2)) ^ 1 := by
      rw [map_one, mul_one, pow_one]; dsimp only [ψ]
      simp only [bind₁_add, bind₁_mul, bind₁_pow, MvPolynomial.bind₁_C_right,
        MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc_a : (MvPolynomial.C a₀ + MvPolynomial.C c₀ * MvPolynomial.C s ^ 2 : MvPolynomial (Fin 2) L) = 0 := by
        rw [← map_pow, ← map_mul, ← map_add, hs_sq, c2_add_self, map_zero]
      have hc_d1 : (MvPolynomial.C d₀ + MvPolynomial.C e₀ * MvPolynomial.C s : MvPolynomial (Fin 2) L) * MvPolynomial.C d₁⁻¹ = 1 := by
        rw [← map_mul, ← map_add, ← map_mul, mul_inv_cancel₀ hd₁, map_one]
      rw [c2_ring_id3, hc_a, h2P, hc_d1, zero_mul, zero_mul, zero_add, zero_add, one_mul,
        c2_ring_id3b, h2P, zero_mul, add_zero]
    refine rat2_mvPolyLoc_bijection_Wn 2 ψ 1 one_ne_zero hdiv
      (fun xy => (xy.2 + s * xy.1, d₁ * xy.1 + c₀ * (xy.2 + s * xy.1) ^ 2 + e₀ * (xy.2 + s * xy.1) + f₀))
      (fun x y => by
        simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
        have h2L : (2 : L) = 0 := c2_two_zero
        have h1 : d₁⁻¹ * (d₁ * x + c₀ * (y + s * x) ^ 2 + e₀ * (y + s * x) + f₀ +
            c₀ * (y + s * x) ^ 2 + e₀ * (y + s * x) + f₀) = x := by
          have hcan : d₁ * x + c₀ * (y + s * x) ^ 2 + e₀ * (y + s * x) + f₀ +
              c₀ * (y + s * x) ^ 2 + e₀ * (y + s * x) + f₀ = d₁ * x := by
            calc _ = d₁ * x + (2 : L) * (c₀ * (y + s * x) ^ 2 + e₀ * (y + s * x) + f₀) := by ring
              _ = d₁ * x := by rw [h2L, zero_mul, add_zero]
          rw [hcan]; field_simp [hd₁]
        refine ⟨h1, ?_⟩
        rw [h1]
        calc y + s * x + s * x = y + (2 : L) * (s * x) := by ring
          _ = y := by rw [h2L, zero_mul, add_zero]) W₀ ?_
    exact rat2_X1_global_Wn v 2 hHensel hNontriv hFinRes hn _

/-- Helper for char-2 conics with `b ≠ 0, c = 0`: `a₀ X² + b₀ X Y + d₀ X + e₀ Y + f₀`. -/
private theorem rat2_char2_bne_c0_global_Wn
    [CharP L 2] [PerfectRing L 2]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a₀ b₀ d₀ e₀ f₀ : L) (hb₀ : b₀ ≠ 0)
    (W₀ : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b₀ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀))) :
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 +
            MvPolynomial.C b₀ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀) ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W₀ i) hG) (ξ i) := by
  have hFinRes := hFinResidue_imp_hFinRes v 2 hHensel hFinResidue
  have h2P : (2 : MvPolynomial (Fin 2) L) = 0 := by rw [← map_ofNat MvPolynomial.C 2, c2_two_zero, map_zero]
  let f' : L := f₀ + a₀ * (e₀ * b₀⁻¹) ^ 2 + d₀ * e₀ * b₀⁻¹
  let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
    ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (e₀ * b₀⁻¹),
      MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (a₀ * b₀⁻¹) * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (d₀ * b₀⁻¹)]
  have hpull : MvPolynomial.bind₁ ψ
      (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C b₀ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀) =
      MvPolynomial.C b₀ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f' := by
    dsimp only [ψ]
    simp only [bind₁_add, bind₁_mul, bind₁_pow, MvPolynomial.bind₁_C_right,
      MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (MvPolynomial.C b₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C (a₀ * b₀⁻¹) = MvPolynomial.C a₀ := by
      rw [← map_mul]; congr 1; field_simp [hb₀]
    have h2 : (MvPolynomial.C b₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C (d₀ * b₀⁻¹) = MvPolynomial.C d₀ := by
      rw [← map_mul]; congr 1; field_simp [hb₀]
    have h3 : (MvPolynomial.C b₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C (e₀ * b₀⁻¹) = MvPolynomial.C e₀ := by
      rw [← map_mul]; congr 1; field_simp [hb₀]
    have h7 : (MvPolynomial.C d₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C (e₀ * b₀⁻¹) =
        MvPolynomial.C d₀ * MvPolynomial.C e₀ * MvPolynomial.C b₀⁻¹ := by
      rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
    have hCf' : (MvPolynomial.C f₀ + MvPolynomial.C a₀ * MvPolynomial.C (e₀ * b₀⁻¹) ^ 2 +
        MvPolynomial.C d₀ * MvPolynomial.C e₀ * MvPolynomial.C b₀⁻¹ : MvPolynomial (Fin 2) L) = MvPolynomial.C f' := by
      dsimp only [f']; rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
    rw [c2_ring_id4 (bi := MvPolynomial.C b₀⁻¹), h1, h2, h3, h7, hCf', h2P]
    simp only [c2_add_self, sub_self, zero_mul, add_zero]
  by_cases hf' : f' = 0
  · have hdiv : MvPolynomial.bind₁ ψ
        (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C b₀ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀) *
        MvPolynomial.C b₀⁻¹ = (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ 1 := by
      rw [hpull, hf', map_zero, add_zero, pow_one]
      have hc : (MvPolynomial.C b₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C b₀⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hb₀, map_one]
      calc MvPolynomial.C b₀ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) * MvPolynomial.C b₀⁻¹
          = (MvPolynomial.C b₀ * MvPolynomial.C b₀⁻¹) * (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) := by ring
        _ = MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) := by rw [hc, one_mul]
    refine rat2_mvPolyLoc_bijection_Wn 2 ψ b₀⁻¹ (inv_ne_zero hb₀) hdiv
      (fun xy => (xy.1 + e₀ * b₀⁻¹, xy.2 + a₀ * b₀⁻¹ * (xy.1 + e₀ * b₀⁻¹) + d₀ * b₀⁻¹))
      (fun x y => by
        simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
        have h2L : (2 : L) = 0 := c2_two_zero
        constructor
        · calc x + e₀ * b₀⁻¹ + e₀ * b₀⁻¹ = x + (2 : L) * (e₀ * b₀⁻¹) := by ring
            _ = x := by rw [h2L, zero_mul, add_zero]
        · calc y + a₀ * b₀⁻¹ * (x + e₀ * b₀⁻¹) + d₀ * b₀⁻¹ + a₀ * b₀⁻¹ * (x + e₀ * b₀⁻¹) + d₀ * b₀⁻¹
              = y + (2 : L) * (a₀ * b₀⁻¹ * (x + e₀ * b₀⁻¹) + d₀ * b₀⁻¹) := by ring
            _ = y := by rw [h2L, zero_mul, add_zero]) W₀ ?_
    exact rat2_XY_global_Wn v 2 hHensel hNontriv hFinRes hn _
  · let ψ₂ : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.C (f' * b₀⁻¹) * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (e₀ * b₀⁻¹),
        MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (a₀ * b₀⁻¹) * (MvPolynomial.C (f' * b₀⁻¹) * MvPolynomial.X (0 : Fin 2)) + MvPolynomial.C (d₀ * b₀⁻¹)]
    have hcomp_ψ : ψ₂ = fun i => MvPolynomial.bind₁ ![MvPolynomial.C (f' * b₀⁻¹) * MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] (ψ i) := by
      funext i; fin_cases i <;> simp [ψ, ψ₂]
    have hdiv : MvPolynomial.bind₁ ψ₂
        (MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C b₀ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C d₀ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e₀ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f₀) *
        MvPolynomial.C f'⁻¹ = (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + 1) ^ 1 := by
      rw [pow_one, hcomp_ψ, bind₁_comp_eq, hpull]
      simp only [bind₁_add, bind₁_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc1 : (MvPolynomial.C b₀ : MvPolynomial (Fin 2) L) * MvPolynomial.C (f' * b₀⁻¹) * MvPolynomial.C f'⁻¹ = 1 := by
        rw [← map_mul, ← map_mul]; rw [show b₀ * (f' * b₀⁻¹) * f'⁻¹ = 1 by field_simp [hb₀, hf'], map_one]
      have hc2 : (MvPolynomial.C f' : MvPolynomial (Fin 2) L) * MvPolynomial.C f'⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hf', map_one]
      calc (MvPolynomial.C b₀ * (MvPolynomial.C (f' * b₀⁻¹) * MvPolynomial.X (0 : Fin 2)) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f') * MvPolynomial.C f'⁻¹
          = (MvPolynomial.C b₀ * MvPolynomial.C (f' * b₀⁻¹) * MvPolynomial.C f'⁻¹) * (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) +
            MvPolynomial.C f' * MvPolynomial.C f'⁻¹ := by ring
        _ = MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + 1 := by rw [hc1, hc2, one_mul]
    refine rat2_mvPolyLoc_bijection_Wn 2 ψ₂ f'⁻¹ (inv_ne_zero hf') hdiv
      (fun xy => ((xy.1 + e₀ * b₀⁻¹) * (b₀ * f'⁻¹), xy.2 + a₀ * b₀⁻¹ * (xy.1 + e₀ * b₀⁻¹) + d₀ * b₀⁻¹))
      (fun x y => by
        simp only [ψ₂, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
        have h2L : (2 : L) = 0 := c2_two_zero
        have hsc : f' * b₀⁻¹ * ((x + e₀ * b₀⁻¹) * (b₀ * f'⁻¹)) = x + e₀ * b₀⁻¹ := by field_simp [hb₀, hf']
        rw [hsc]; constructor
        · calc x + e₀ * b₀⁻¹ + e₀ * b₀⁻¹ = x + (2 : L) * (e₀ * b₀⁻¹) := by ring
            _ = x := by rw [h2L, zero_mul, add_zero]
        · calc y + a₀ * b₀⁻¹ * (x + e₀ * b₀⁻¹) + d₀ * b₀⁻¹ + a₀ * b₀⁻¹ * (x + e₀ * b₀⁻¹) + d₀ * b₀⁻¹
              = y + (2 : L) * (a₀ * b₀⁻¹ * (x + e₀ * b₀⁻¹) + d₀ * b₀⁻¹) := by ring
            _ = y := by rw [h2L, zero_mul, add_zero]) W₀ ?_
    exact rat2_hyperbola_XY_add_one_global_Wn v 2 hHenselVal hHensel hNontriv hFinResidue hn _

/-- **THEOREM 5D (Char-2 Conics `a X² + b X Y + c Y² + d X + e Y + f ≠ 0` — Complete Tame-Arf & Degenerate Classification, ALL `n ≥ 1`):**
Over ANY perfect rank-1 Henselian valued field `(L, v)` of characteristic `2` with finite residue field
(`hHenselVal`, `hHensel`, `hNontriv`, `hFinResidue`), for **EVERY** nonzero quadratic polynomial
`G(X, Y) = a X² + b X Y + c Y² + d X + e Y + f` whose non-degenerate cross-term Arf invariant (when
`a, b, c ≠ 0` and `f' = f + a(e/b)² + c(d/b)² + de/b ≠ 0`) lies in `𝒪_L + ℘(L)`
(automatically vacuous whenever `b = 0`, `a = 0`, `c = 0`, or `f' = 0` — covering ALL linear,
univariate quadratic, parabolic, hyperbolic, singular/degenerate including wild-Arf homogeneous,
split, and Arf-integral smooth conics!):
the GLOBAL joint all-length `W_n` image on `{(x, y) ∈ L² | G(x, y) ≠ 0}` is a
**FINITE UNION OF AFFINE `ℤ/2^nℤ`-COSETS**! -/
theorem rat2_conic_char2_tame_arf_global_Wn
    [CharP L 2] [PerfectRing L 2]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a b c d e f : L)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hArf : b ≠ 0 → a ≠ 0 → c ≠ 0 →
      f + a * (e * b⁻¹) ^ 2 + c * (d * b⁻¹) ^ 2 + d * e * b⁻¹ ≠ 0 →
      ∃ u : L, HasValGe v (u ^ 2 + u + a * c * (b ^ 2)⁻¹) 0)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v 2 hHensel hFinResidue
  have h2P : (2 : MvPolynomial (Fin 2) L) = 0 := by rw [← map_ofNat MvPolynomial.C 2, c2_two_zero, map_zero]
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
      MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
      MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
  by_cases hb0 : b = 0
  · by_cases hc0 : c = 0
    · by_cases ha0 : a = 0
      · by_cases he0 : e = 0
        · by_cases hd0 : d = 0
          · have hf0 : f ≠ 0 := by
              rcases hne with ha | hb | hc | hd | he | hf
              exacts [absurd ha0 ha, absurd hb0 hb, absurd hc0 hc, absurd hd0 hd, absurd he0 he, hf]
            let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 0, MvPolynomial.X 1]
            have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C f⁻¹ = (1 : MvPolynomial (Fin 2) L) ^ 1 := by
              rw [pow_one]; dsimp only [G, ψ]
              rw [ha0, hb0, hc0, hd0, he0]; simp [mul_inv_cancel₀ hf0, ← map_mul]
            refine rat2_mvPolyLoc_bijection_Wn 2 ψ f⁻¹ (inv_ne_zero hf0) hdiv id (fun x y => by simp [ψ]) W ?_
            exact rat2_const_one_global_Wn v 2 hHensel hNontriv hFinRes hn _
          · let ψ : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.C d⁻¹ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f), MvPolynomial.X (0 : Fin 2)]
            have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C 1 = (MvPolynomial.X (1 : Fin 2)) ^ 1 := by
              rw [map_one, mul_one, pow_one]; dsimp only [G, ψ]
              rw [ha0, hb0, hc0, he0]
              simp only [map_zero, zero_mul, zero_add, add_zero, bind₁_add, bind₁_mul,
                MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero]
              have hdd : (MvPolynomial.C d : MvPolynomial (Fin 2) L) * MvPolynomial.C d⁻¹ = 1 := by
                rw [← map_mul, mul_inv_cancel₀ hd0, map_one]
              calc MvPolynomial.C d * (MvPolynomial.C d⁻¹ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f)) + MvPolynomial.C f
                  = (MvPolynomial.C d * MvPolynomial.C d⁻¹) * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f) + MvPolynomial.C f := by ring
                _ = MvPolynomial.X (1 : Fin 2) + (MvPolynomial.C f + MvPolynomial.C f) := by rw [hdd, one_mul]; ring
                _ = MvPolynomial.X (1 : Fin 2) := by rw [c2_add_self, add_zero]
            refine rat2_mvPolyLoc_bijection_Wn 2 ψ 1 one_ne_zero hdiv
              (fun xy => (xy.2, d * xy.1 + f)) (fun x y => by
                simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
                  MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
                refine ⟨?_, trivial⟩
                have hcan : d * x + f + f = d * x := by rw [add_assoc, c2_add_self, add_zero]
                rw [hcan]; field_simp [hd0]) W ?_
            exact rat2_X1_global_Wn v 2 hHensel hNontriv hFinRes hn _
        · let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
            ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C e⁻¹ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C f)]
          have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C 1 = (MvPolynomial.X (1 : Fin 2)) ^ 1 := by
            rw [map_one, mul_one, pow_one]; dsimp only [G, ψ]
            rw [ha0, hb0, hc0]
            simp only [map_zero, zero_mul, zero_add, add_zero, bind₁_add, bind₁_mul,
              MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
            have hee : (MvPolynomial.C e : MvPolynomial (Fin 2) L) * MvPolynomial.C e⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel₀ he0, map_one]
            calc MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
                  MvPolynomial.C e * (MvPolynomial.C e⁻¹ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C f)) +
                  MvPolynomial.C f
                = MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
                  (MvPolynomial.C e * MvPolynomial.C e⁻¹) * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C f) +
                  MvPolynomial.C f := by ring
              _ = MvPolynomial.X (1 : Fin 2) + (MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C d * MvPolynomial.X (0 : Fin 2)) +
                  (MvPolynomial.C f + MvPolynomial.C f) := by rw [hee, one_mul]; ring
              _ = MvPolynomial.X (1 : Fin 2) := by rw [c2_add_self, c2_add_self]; ring
          refine rat2_mvPolyLoc_bijection_Wn 2 ψ 1 one_ne_zero hdiv
            (fun xy => (xy.1, e * xy.2 + d * xy.1 + f)) (fun x y => by
              simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
                MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
              refine ⟨trivial, ?_⟩
              have hcan : e * y + d * x + f + d * x + f = e * y := by
                calc _ = e * y + (d * x + d * x) + (f + f) := by ring
                  _ = e * y := by rw [c2_add_self, c2_add_self]; ring
              rw [hcan]; field_simp [he0]) W ?_
          exact rat2_X1_global_Wn v 2 hHensel hNontriv hFinRes hn _
      · let ψ_sw : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (1 : Fin 2), MvPolynomial.X (0 : Fin 2)]
        let G' : MvPolynomial (Fin 2) L :=
          MvPolynomial.C 0 * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ 2 +
            MvPolynomial.C e * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C d * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
        have hdiv : MvPolynomial.bind₁ ψ_sw G * MvPolynomial.C 1 = G' ^ 1 := by
          rw [map_one, mul_one, pow_one]; dsimp only [G, G', ψ_sw]; rw [hb0, hc0]
          simp only [map_add, map_mul, map_pow, map_zero, zero_mul, add_zero, zero_add,
            MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        refine rat2_mvPolyLoc_bijection_Wn 2 ψ_sw 1 one_ne_zero hdiv (fun xy => (xy.2, xy.1))
          (fun x y => by simp [ψ_sw]) W ?_
        exact rat2_char2_b0_cne_global_Wn v hHensel hNontriv hFinResidue hn 0 a e d f ha0 _
    · let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)]
      let G' : MvPolynomial (Fin 2) L :=
        MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
          MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
      have hdiv : MvPolynomial.bind₁ ψ_id G * MvPolynomial.C 1 = G' ^ 1 := by
        rw [map_one, mul_one, pow_one]; dsimp only [G, G', ψ_id]; rw [hb0]
        simp only [map_add, map_mul, map_pow, map_zero, zero_mul, add_zero,
          MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine rat2_mvPolyLoc_bijection_Wn 2 ψ_id 1 one_ne_zero hdiv id (fun x y => by simp [ψ_id]) W ?_
      exact rat2_char2_b0_cne_global_Wn v hHensel hNontriv hFinResidue hn a c d e f hc0 _
  · by_cases hc0 : c = 0
    · let ψ_id : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)]
      let G' : MvPolynomial (Fin 2) L :=
        MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
      have hdiv : MvPolynomial.bind₁ ψ_id G * MvPolynomial.C 1 = G' ^ 1 := by
        rw [map_one, mul_one, pow_one]; dsimp only [G, G', ψ_id]; rw [hc0]
        simp only [map_add, map_mul, map_pow, map_zero, zero_mul, add_zero,
          MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine rat2_mvPolyLoc_bijection_Wn 2 ψ_id 1 one_ne_zero hdiv id (fun x y => by simp [ψ_id]) W ?_
      exact rat2_char2_bne_c0_global_Wn v hHenselVal hHensel hNontriv hFinResidue hn a b d e f hb0 _
    · by_cases ha0 : a = 0
      · let ψ_sw : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (1 : Fin 2), MvPolynomial.X (0 : Fin 2)]
        let G' : MvPolynomial (Fin 2) L :=
          MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.C e * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C d * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
        have hdiv : MvPolynomial.bind₁ ψ_sw G * MvPolynomial.C 1 = G' ^ 1 := by
          rw [map_one, mul_one, pow_one]; dsimp only [G, G', ψ_sw]; rw [ha0]
          simp only [map_add, map_mul, map_pow, map_zero, zero_mul, zero_add,
            MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        refine rat2_mvPolyLoc_bijection_Wn 2 ψ_sw 1 one_ne_zero hdiv (fun xy => (xy.2, xy.1))
          (fun x y => by simp [ψ_sw]) W ?_
        exact rat2_char2_bne_c0_global_Wn v hHenselVal hHensel hNontriv hFinResidue hn c b e d f hb0 _
      · let f' : L := f + a * (e * b⁻¹) ^ 2 + c * (d * b⁻¹) ^ 2 + d * e * b⁻¹
        let ψ_tr : Fin 2 → MvPolynomial (Fin 2) L :=
          ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (e * b⁻¹), MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (d * b⁻¹)]
        have htr_pull : MvPolynomial.bind₁ ψ_tr G =
            MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
              MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C f' := by
          dsimp only [G, ψ_tr]
          simp only [bind₁_add, bind₁_mul, bind₁_pow, MvPolynomial.bind₁_C_right,
            MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hbd : (MvPolynomial.C b : MvPolynomial (Fin 2) L) * MvPolynomial.C (d * b⁻¹) = MvPolynomial.C d := by
            rw [← map_mul]; congr 1; field_simp [hb0]
          have hbe : (MvPolynomial.C b : MvPolynomial (Fin 2) L) * MvPolynomial.C (e * b⁻¹) = MvPolynomial.C e := by
            rw [← map_mul]; congr 1; field_simp [hb0]
          have hde : (MvPolynomial.C d : MvPolynomial (Fin 2) L) * MvPolynomial.C (e * b⁻¹) =
              MvPolynomial.C d * MvPolynomial.C e * MvPolynomial.C b⁻¹ := by
            rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
          have hed : (MvPolynomial.C e : MvPolynomial (Fin 2) L) * MvPolynomial.C (d * b⁻¹) =
              MvPolynomial.C d * MvPolynomial.C e * MvPolynomial.C b⁻¹ := by
            rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
          have hCf' : (MvPolynomial.C f + MvPolynomial.C a * MvPolynomial.C (e * b⁻¹) ^ 2 +
              MvPolynomial.C c * MvPolynomial.C (d * b⁻¹) ^ 2 +
              MvPolynomial.C d * MvPolynomial.C e * MvPolynomial.C b⁻¹ : MvPolynomial (Fin 2) L) = MvPolynomial.C f' := by
            dsimp only [f']
            rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_add]
          rw [c2_ring_id5 (bi := MvPolynomial.C b⁻¹), hbd, hbe, hde, hed, hCf', h2P]
          simp only [c2_add_self, zero_add, sub_self, zero_mul, add_zero]
        by_cases hf' : f' = 0
        · have hdiv : MvPolynomial.bind₁ ψ_tr G * MvPolynomial.C 1 =
              (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
                MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2) ^ 1 := by
            rw [map_one, mul_one, pow_one, htr_pull, hf', map_zero, add_zero]
          refine rat2_mvPolyLoc_bijection_Wn 2 ψ_tr 1 one_ne_zero hdiv
            (fun xy => (xy.1 + e * b⁻¹, xy.2 + d * b⁻¹))
            (fun x y => by
              simp only [ψ_tr, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
                MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
              constructor <;> rw [add_assoc, c2_add_self, add_zero]) W ?_
          exact rat2_char2_homog_quad_global_Wn v hHensel hNontriv hFinResidue hn hb0 hc0 _
        · obtain ⟨u, hu_ge⟩ := hArf hb0 ha0 hc0 hf'
          let α' : L := u ^ 2 + u + a * c * (b ^ 2)⁻¹
          let ρ₁ : L := frobInv 2 1 (f' * c) * b⁻¹
          let ρ₂ : L := frobInv 2 1 (f' * c⁻¹)
          have hρ₁_ne : ρ₁ ≠ 0 := by
            apply mul_ne_zero _ (inv_ne_zero hb0)
            intro h0; have := congrArg (· ^ 2) h0
            rw [show (frobInv 2 1 (f' * c)) ^ 2 = f' * c by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f' * c), zero_pow (by decide : 2 ≠ 0)] at this
            exact mul_ne_zero hf' hc0 this
          have hρ₂_ne : ρ₂ ≠ 0 := by
            intro h0; have := congrArg (· ^ 2) h0
            rw [show (frobInv 2 1 (f' * c⁻¹)) ^ 2 = f' * c⁻¹ by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f' * c⁻¹), zero_pow (by decide : 2 ≠ 0)] at this
            exact mul_ne_zero hf' (inv_ne_zero hc0) this
          have hρ₁_sq : ρ₁ ^ 2 = f' * c * (b ^ 2)⁻¹ := by
            dsimp only [ρ₁]; rw [mul_pow, inv_pow, show (frobInv 2 1 (f' * c)) ^ 2 = f' * c by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f' * c)]
          have hρ₂_sq : ρ₂ ^ 2 = f' * c⁻¹ := by
            dsimp only [ρ₂]; simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f' * c⁻¹)
          have hρ₁₂ : b * ρ₁ * ρ₂ = f' := by
            have hsq : (b * ρ₁ * ρ₂) ^ 2 = f' ^ 2 := by
              rw [mul_pow, mul_pow, hρ₁_sq, hρ₂_sq]; field_simp [hb0, hc0]
            exact (frobeniusEquiv L 2).injective hsq
          let ψ_sc : Fin 2 → MvPolynomial (Fin 2) L :=
            ![MvPolynomial.C ρ₁ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (e * b⁻¹),
              MvPolynomial.C ρ₂ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C u * MvPolynomial.X (0 : Fin 2)) + MvPolynomial.C (d * b⁻¹)]
          have hcomp_sc : ψ_sc = fun i => MvPolynomial.bind₁
              ![MvPolynomial.C ρ₁ * MvPolynomial.X (0 : Fin 2),
                MvPolynomial.C ρ₂ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C u * MvPolynomial.X (0 : Fin 2))] (ψ_tr i) := by
            funext i; fin_cases i <;> simp [ψ_tr, ψ_sc]
          have hdiv : MvPolynomial.bind₁ ψ_sc G * MvPolynomial.C f'⁻¹ =
              (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
                MvPolynomial.C α' * MvPolynomial.X (0 : Fin 2) ^ 2 + 1) ^ 1 := by
            rw [pow_one, hcomp_sc, bind₁_comp_eq, htr_pull]
            simp only [bind₁_add, bind₁_mul, bind₁_pow, MvPolynomial.bind₁_C_right,
              MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
            have hc_y2 : (MvPolynomial.C c : MvPolynomial (Fin 2) L) * MvPolynomial.C ρ₂ ^ 2 * MvPolynomial.C f'⁻¹ = 1 := by
              rw [← map_pow, ← map_mul, ← map_mul, hρ₂_sq, show c * (f' * c⁻¹) * f'⁻¹ = 1 by field_simp [hc0, hf'], map_one]
            have hc_xy : (MvPolynomial.C b : MvPolynomial (Fin 2) L) * MvPolynomial.C ρ₁ * MvPolynomial.C ρ₂ * MvPolynomial.C f'⁻¹ = 1 := by
              rw [← map_mul, ← map_mul, ← map_mul, hρ₁₂, mul_inv_cancel₀ hf', map_one]
            have hc_x2 : (MvPolynomial.C a * MvPolynomial.C ρ₁ ^ 2 + MvPolynomial.C b * MvPolynomial.C ρ₁ * MvPolynomial.C ρ₂ * MvPolynomial.C u +
                MvPolynomial.C c * MvPolynomial.C ρ₂ ^ 2 * MvPolynomial.C u ^ 2 : MvPolynomial (Fin 2) L) * MvPolynomial.C f'⁻¹ = MvPolynomial.C α' := by
              simp only [← map_pow MvPolynomial.C, ← map_mul MvPolynomial.C, ← map_add MvPolynomial.C]
              rw [hρ₁_sq, hρ₁₂, hρ₂_sq]
              congr 1; dsimp only [α']; field_simp [hb0, hc0, hf']; ring
            have hc_f : (MvPolynomial.C f' : MvPolynomial (Fin 2) L) * MvPolynomial.C f'⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel₀ hf', map_one]
            rw [c2_ring_id6, hc_y2, hc_xy, hc_x2, hc_f, h2P, one_mul, one_mul, zero_mul, add_zero]
          refine rat2_mvPolyLoc_bijection_Wn 2 ψ_sc f'⁻¹ (inv_ne_zero hf') hdiv
            (fun xy => ((xy.1 + e * b⁻¹) * ρ₁⁻¹, (xy.2 + d * b⁻¹) * ρ₂⁻¹ + u * ((xy.1 + e * b⁻¹) * ρ₁⁻¹)))
            (fun x y => by
              simp only [ψ_sc, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
                MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
              have h1 : ρ₁ * ((x + e * b⁻¹) * ρ₁⁻¹) + e * b⁻¹ = x := by
                rw [mul_left_comm, mul_inv_cancel₀ hρ₁_ne, mul_one, add_assoc, c2_add_self, add_zero]
              refine ⟨h1, ?_⟩
              have hcan : (y + d * b⁻¹) * ρ₂⁻¹ + u * ((x + e * b⁻¹) * ρ₁⁻¹) + u * ((x + e * b⁻¹) * ρ₁⁻¹) =
                  (y + d * b⁻¹) * ρ₂⁻¹ := by rw [add_assoc, c2_add_self, add_zero]
              rw [hcan, mul_left_comm, mul_inv_cancel₀ hρ₂_ne, mul_one, add_assoc, c2_add_self, add_zero]) W ?_
          exact rat2_char2_smooth_arf_conic_global_Wn v hHenselVal hHensel hNontriv hFinResidue hn hu_ge _

end Char2Conics

/-! ### Part 5C: Exact Wild Char-2 Defect Birational Reductions & Wild Additive Weierstrass `Tie(1,2)`/`Tie(1,3)` Analysis -/

section WildChar2DefectReductions

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))

/-- **THEOREM 5E (Exact Birational Reduction of the Wild Char-2 Defect Conic to Separated Form `P(U) * S * (S + 1)`):**
For ANY `α : L` with `¬ InWP 2 α` (in particular any wild Arf invariant `∀ u, ¬ HasValGe v (u² + u + α) 0`),
setting `P(U) := U² + U + α`:
1. `∀ U : L, P(U) ≠ 0 ∧ addVal v (P U) ≤ 0` (and if `α ∉ 𝒪_L + ℘(L)`, strictly `addVal v (P U) < 0`),
2. `(U, S) ↦ (S / P(U), 1 + U * S / P(U))` is a global bijection `{(U, S) | S ≠ 0} ≃ {(X, Y) | X ≠ 0}`
   with explicit inverse `(X, Y) ↦ ((Y + 1) / X, X * P((Y + 1) / X))`,
3. pulling the wild char-2 conic `Y² + X Y + α X² + 1` back identically to **`S * (S + 1) / P(U)`**! -/
theorem char2_wild_conic_birational_reduction_to_separated
    [CharP L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {α : L} (hα : ¬ InWP 2 α) :
    let P : L → L := fun U => U ^ 2 + U + α
    (∀ U : L, P U ≠ 0 ∧ addVal v (P U) ≤ 0) ∧
    ((∀ u : L, ¬ HasValGe v (P u) 0) → ∀ U : L, addVal v (P U) < 0) ∧
    (∀ U S : L,
      let X := S / P U
      let Y := 1 + U * S / P U
      Y ^ 2 + X * Y + α * X ^ 2 + 1 = S * (S + 1) / P U) ∧
    (∀ U S : L, S ≠ 0 →
      let X := S / P U
      let Y := 1 + U * S / P U
      X ≠ 0 ∧ (Y + 1) / X = U ∧ X * P ((Y + 1) / X) = S) ∧
    (∀ X Y : L, X ≠ 0 →
      let U := (Y + 1) / X
      let S := X * P U
      S ≠ 0 ∧ S / P U = X ∧ 1 + U * S / P U = Y) := by
  dsimp only
  let P : L → L := fun U => U ^ 2 + U + α
  have h2L : (2 : L) = 0 := c2_two_zero
  have hP_prop : ∀ U : L, P U ≠ 0 ∧ addVal v (P U) ≤ 0 := fun U => by
    have hne : P U ≠ 0 := by
      intro h0; apply hα; refine ⟨U, ?_⟩
      rw [wp, c2_sub_eq_add]
      calc U ^ 2 + U = (U ^ 2 + U + α) + α := by rw [add_assoc, c2_add_self, add_zero]
        _ = α := by rw [show U ^ 2 + U + α = P U from rfl, h0, zero_add]
    have hle : addVal v (P U) ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hin : InWP 2 (P U) := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (Or.inr hgt))
      apply hα
      have hsub := inWP_sub 2 hin ⟨U, rfl⟩
      have heq : P U - wp 2 U = α := by
        dsimp only [P]; rw [wp, c2_sub_eq_add, c2_sub_eq_add]
        calc U ^ 2 + U + α + (U ^ 2 + U) = α + ((U ^ 2 + U) + (U ^ 2 + U)) := by ring
          _ = α := by rw [c2_add_self, add_zero]
      rwa [heq] at hsub
    exact ⟨hne, hle⟩
  refine ⟨hP_prop, ?_, ?_, ?_, ?_⟩
  · intro hnot U
    by_contra hge; push Not at hge; exact hnot U (Or.inr hge)
  · intro U S
    have hPU : P U ≠ 0 := (hP_prop U).1
    have hP2 : P U ^ 2 ≠ 0 := pow_ne_zero 2 hPU
    apply mul_right_cancel₀ hP2
    have h1 : (1 + U * S / P U) ^ 2 * P U ^ 2 = (P U + U * S) ^ 2 := by
      rw [← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hPU]
    have h2 : S / P U * (1 + U * S / P U) * P U ^ 2 = S * (P U + U * S) := by
      calc S / P U * (1 + U * S / P U) * P U ^ 2
          = (S / P U * P U) * ((1 + U * S / P U) * P U) := by ring
        _ = S * (P U + U * S) := by rw [div_mul_cancel₀ _ hPU, add_mul, one_mul, div_mul_cancel₀ _ hPU]
    have h3 : α * (S / P U) ^ 2 * P U ^ 2 = α * S ^ 2 := by
      rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hPU]
    have h4 : S * (S + 1) / P U * P U ^ 2 = S * (S + 1) * P U := by
      calc S * (S + 1) / P U * P U ^ 2 = (S * (S + 1) / P U * P U) * P U := by ring
        _ = S * (S + 1) * P U := by rw [div_mul_cancel₀ _ hPU]
    rw [add_mul, add_mul, add_mul, one_mul, h1, h2, h3, h4]
    calc (P U + U * S) ^ 2 + S * (P U + U * S) + α * S ^ 2 + P U ^ 2
        = S ^ 2 * (U ^ 2 + U + α) + S * P U + (2 : L) * (P U ^ 2 + P U * U * S) := by ring
      _ = S * (S + 1) * P U := by rw [show U ^ 2 + U + α = P U from rfl, h2L, zero_mul, add_zero]; ring
  · intro U S hS
    have hPU : P U ≠ 0 := (hP_prop U).1
    have hX : S / P U ≠ 0 := div_ne_zero hS hPU
    have hU : (1 + U * S / P U + 1) / (S / P U) = U := by
      have h1 : 1 + U * S / P U + 1 = U * S / P U := by
        calc 1 + U * S / P U + 1 = U * S / P U + (1 + 1) := by ring
          _ = U * S / P U := by rw [c2_add_self, add_zero]
      rw [h1, div_div_div_cancel_right₀ hPU, mul_div_cancel_right₀ U hS]
    refine ⟨hX, hU, ?_⟩
    rw [hU, div_mul_cancel₀ S hPU]
  · intro X Y hX
    let U : L := (Y + 1) / X
    have hPU : P U ≠ 0 := (hP_prop U).1
    refine ⟨mul_ne_zero hX hPU, mul_div_cancel_right₀ X hPU, ?_⟩
    have h1 : U * (X * P U) / P U = Y + 1 := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ hPU]
      dsimp only [U]; exact div_mul_cancel₀ (Y + 1) hX
    rw [h1]
    calc 1 + (Y + 1) = Y + (1 + 1) := by ring
      _ = Y := by rw [c2_add_self, add_zero]

/-- **THEOREM 5F (Exact Birational Reduction of the Wild Singular Char-2 Weierstrass Cubic `Y² + X Y + α X² + X³`
to the EXACT SAME Separated Denominator `P(U) * S * (S + 1)`!):** -/
theorem char2_wild_singular_weierstrass_birational_reduction_to_separated
    [CharP L 2]
    {α : L} (hα : ¬ InWP 2 α) :
    let P : L → L := fun U => U ^ 2 + U + α
    (∀ U : L, P U ≠ 0) ∧
    (∀ U S : L,
      let X := P U * S
      let Y := U * P U * S
      Y ^ 2 + X * Y + α * X ^ 2 + X ^ 3 = P U ^ 3 * S ^ 2 * (S + 1)) ∧
    (∀ U S : L, S ≠ 0 →
      let X := P U * S
      let Y := U * P U * S
      X ≠ 0 ∧ Y / X = U ∧ X / P (Y / X) = S) ∧
    (∀ X Y : L, X ≠ 0 →
      let U := Y / X
      let S := X / P U
      S ≠ 0 ∧ P U * S = X ∧ U * P U * S = Y) := by
  dsimp only
  let P : L → L := fun U => U ^ 2 + U + α
  have hPU_ne : ∀ U : L, P U ≠ 0 := fun U h0 => by
    apply hα; refine ⟨U, ?_⟩
    rw [wp, c2_sub_eq_add]
    calc U ^ 2 + U = (U ^ 2 + U + α) + α := by rw [add_assoc, c2_add_self, add_zero]
      _ = α := by rw [show U ^ 2 + U + α = P U from rfl, h0, zero_add]
  refine ⟨hPU_ne, ?_, ?_, ?_⟩
  · intro U S
    calc (U * P U * S) ^ 2 + P U * S * (U * P U * S) + α * (P U * S) ^ 2 + (P U * S) ^ 3
        = P U ^ 2 * (U ^ 2 + U + α) * S ^ 2 + P U ^ 3 * S ^ 3 := by ring
      _ = P U ^ 3 * S ^ 2 * (S + 1) := by rw [show U ^ 2 + U + α = P U from rfl]; ring
  · intro U S hS
    have hPU := hPU_ne U
    have hX : P U * S ≠ 0 := mul_ne_zero hPU hS
    have hU : U * P U * S / (P U * S) = U := by rw [mul_assoc, mul_div_cancel_right₀ U hX]
    exact ⟨hX, hU, by rw [hU, mul_div_cancel_left₀ S hPU]⟩
  · intro X Y hX
    have hPU := hPU_ne (Y / X)
    refine ⟨div_ne_zero hX hPU, mul_div_cancel₀ X hPU, ?_⟩
    rw [mul_assoc, mul_div_cancel₀ X hPU, div_mul_cancel₀ Y hX]

/-- **THEOREM 5G (Wave 10 Wild Additive Char-2 Weierstrass Benchmark `Y² + X Y + α X² + X³ + b` —
Exact `Tie(1, 2)` Uniform Hensel-Smoothness & `Tie(1, 3)` Coupled Second Artin–Schreier Tower!):**
For ANY char-2 wild additive Weierstrass cubic `H(X, Y) = Y² + X Y + α X² + X³ + b` with
`∀ u : L, ¬ HasValGe v (u² + u + α) 0` (wild Arf pole, e.g. `α = t⁻¹`) and `HasValGe v b 0`
(e.g. Wave 10's benchmark `Y² + t X Y + t X² + X³ + t^{100}` rescaled to `α = t⁻¹, b = t^{94}`):
1. **`Tie(1, 2)` Uniform Hensel-Smoothness:** For EVERY `U ∈ L`, substituting `X = P(U)(1 + W), Y = U P(U)(1 + W)`
   gives `H(X, Y) = P(U)³ (W³ + W + b / P(U)³)` with `HasValGt v (b / P(U)³) 0` and derivative `1` at `W = 0`,
   so `IsHenselianVal v` yields a Hensel root `w₀ ∈ 𝔪_L` uniformly for ALL `U ∈ L`!
2. **`Tie(1, 3)` Coupled Second Artin–Schreier Tower:** Whenever `b ≠ 0`, setting `s := F⁻¹(b / P(U))` (`s² = b / P(U)`)
   and `ε := s / P(U)` (`HasValGt v ε 0`), substituting `X = s (1 + ε V), Y = U s (1 + ε V)` yields the exact
   coupled Artin–Schreier equation
   `H(X, Y) = b * ε² * (V² + V + ε⁻¹ + ε V² + ε² V³)` with `addVal v ε⁻¹ = (3/2) addVal v (P U) - (1/2) addVal v b < 0`! -/
theorem char2_wild_weierstrass_tie12_hensel_smooth_and_tie13_coupled_AS
    [CharP L 2] [PerfectRing L 2]
    (hHenselVal : IsHenselianVal v)
    {α b : L} (hα_wild : ∀ u : L, ¬ HasValGe v (u ^ 2 + u + α) 0) (hb_ge : HasValGe v b 0) :
    let P : L → L := fun U => U ^ 2 + U + α
    (∀ U : L, P U ≠ 0 ∧ addVal v (P U) < 0) ∧
    (∀ U W : L,
      let X := P U * (1 + W)
      let Y := U * P U * (1 + W)
      Y ^ 2 + X * Y + α * X ^ 2 + X ^ 3 + b = P U ^ 3 * (W ^ 3 + W + b / P U ^ 3)) ∧
    (∀ U : L, HasValGt v (b / P U ^ 3) 0 ∧
      ∃ w₀ : L, HasValGt v w₀ 0 ∧ w₀ ^ 3 + w₀ + b / P U ^ 3 = 0) ∧
    (b ≠ 0 → ∀ U : L,
      let s : L := frobInv 2 1 (b / P U)
      let ε : L := s / P U
      s ≠ 0 ∧ ε ≠ 0 ∧ HasValGt v ε 0 ∧
      addVal v ε⁻¹ = (3 / 2 : ℝ) * addVal v (P U) - (1 / 2 : ℝ) * addVal v b ∧
      addVal v ε⁻¹ < 0 ∧
      ∀ V : L,
        let X := s * (1 + ε * V)
        let Y := U * s * (1 + ε * V)
        Y ^ 2 + X * Y + α * X ^ 2 + X ^ 3 + b =
          b * ε ^ 2 * (V ^ 2 + V + ε⁻¹ + ε * V ^ 2 + ε ^ 2 * V ^ 3)) := by
  dsimp only
  let P : L → L := fun U => U ^ 2 + U + α
  have h2L : (2 : L) = 0 := c2_two_zero
  have hP_neg : ∀ U : L, P U ≠ 0 ∧ addVal v (P U) < 0 := fun U => by
    have hne : P U ≠ 0 := fun h0 => hα_wild U (Or.inl h0)
    have hlt : addVal v (P U) < 0 := by by_contra hge; push Not at hge; exact hα_wild U (Or.inr hge)
    exact ⟨hne, hlt⟩
  refine ⟨hP_neg, ?_, ?_, ?_⟩
  · intro U W
    have hPU : P U ≠ 0 := (hP_neg U).1
    have hP3 : P U ^ 3 ≠ 0 := pow_ne_zero 3 hPU
    calc (U * P U * (1 + W)) ^ 2 + P U * (1 + W) * (U * P U * (1 + W)) +
          α * (P U * (1 + W)) ^ 2 + (P U * (1 + W)) ^ 3 + b
        = P U ^ 2 * (U ^ 2 + U + α) * (1 + W) ^ 2 + P U ^ 3 * (1 + W) ^ 3 + b := by ring
      _ = P U ^ 3 * ((1 + W) ^ 2 + (1 + W) ^ 3) + b := by rw [show U ^ 2 + U + α = P U from rfl]; ring
      _ = P U ^ 3 * (W ^ 3 + W + (2 : L) * (1 + 2 * W + 2 * W ^ 2)) + b := by ring
      _ = P U ^ 3 * (W ^ 3 + W) + b := by rw [h2L, zero_mul, add_zero]
      _ = P U ^ 3 * (W ^ 3 + W + b / P U ^ 3) := by conv_rhs => rw [mul_add, mul_div_cancel₀ b hP3]
  · intro U
    obtain ⟨hPU, hPU_lt⟩ := hP_neg U
    have hP3_ne : P U ^ 3 ≠ 0 := pow_ne_zero 3 hPU
    have hP3_inv_gt : HasValGt v (P U ^ 3)⁻¹ 0 := by
      right; rw [BoundedASOverR1.addVal_inv v hP3_ne, addVal_pow v hPU 3]; push_cast; linarith
    have hc_gt : HasValGt v (b / P U ^ 3) 0 := by
      rw [div_eq_mul_inv]; simpa using hasValGt_mul_of_ge_gt v hb_ge hP3_inv_gt
    refine ⟨hc_gt, ?_⟩
    let f : Polynomial L := Polynomial.X ^ 3 + Polynomial.X + Polynomial.C (b / P U ^ 3)
    have hf_int : ∀ k : ℕ, HasValGe v (f.coeff k) 0 := fun k => by
      dsimp only [f]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      refine CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v ?_ ?_) ?_
      · split_ifs; exacts [Or.inr (by rw [addVal_one]), Or.inl rfl]
      · split_ifs; exacts [Or.inr (by rw [addVal_one]), Or.inl rfl]
      · split_ifs; exacts [hasValGt_imp_hasValGe v hc_gt, Or.inl rfl]
    have hf0 : HasValGt v (f.eval 0) 0 := by
      simpa [f] using hc_gt
    have hf'0 : HasValGt v (f.derivative.eval 0 - 1) 0 := by
      have hd : f.derivative = Polynomial.C (3 : L) * Polynomial.X ^ 2 + 1 := by
        dsimp only [f]
        simp [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C]
      rw [hd]; simp [hasValGt_zero]
    obtain ⟨w₀, hw₀_gt, hw₀_root⟩ := hHenselVal f hf_int hf0 hf'0
    exact ⟨w₀, hw₀_gt, by simpa [f] using hw₀_root⟩
  · intro hb_ne U
    obtain ⟨hPU, hPU_lt⟩ := hP_neg U
    let s : L := frobInv 2 1 (b / P U)
    let ε : L := s / P U
    have hs_sq : s ^ 2 = b / P U := by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (b / P U)
    have hs_ne : s ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hs_sq
      exact div_ne_zero hb_ne hPU hs_sq.symm
    have hε_ne : ε ≠ 0 := div_ne_zero hs_ne hPU
    have hs_val : addVal v s = (addVal v b - addVal v (P U)) / 2 := by
      have h1 : 2 * addVal v s = addVal v b - addVal v (P U) := by
        have h2 := addVal_pow v hs_ne 2
        rw [hs_sq, div_eq_mul_inv, addVal_mul v hb_ne (inv_ne_zero hPU), BoundedASOverR1.addVal_inv v hPU] at h2
        push_cast at h2; linarith
      linarith
    have hε_val : addVal v ε = (1 / 2 : ℝ) * addVal v b - (3 / 2 : ℝ) * addVal v (P U) := by
      dsimp only [ε]; rw [div_eq_mul_inv, addVal_mul v hs_ne (inv_ne_zero hPU), BoundedASOverR1.addVal_inv v hPU, hs_val]; ring
    have hb_nn : 0 ≤ addVal v b := hb_ge.resolve_left hb_ne
    have hε_pos : 0 < addVal v ε := by rw [hε_val]; linarith
    have hεinv_val : addVal v ε⁻¹ = (3 / 2 : ℝ) * addVal v (P U) - (1 / 2 : ℝ) * addVal v b := by
      rw [BoundedASOverR1.addVal_inv v hε_ne, hε_val]; ring
    refine ⟨hs_ne, hε_ne, Or.inr hε_pos, hεinv_val, by linarith, fun V => ?_⟩
    have hs3 : s ^ 3 = b * ε := by
      dsimp only [ε]; calc s ^ 3 = s ^ 2 * s := by ring
        _ = (b / P U) * s := by rw [hs_sq]
        _ = b * (s / P U) := by ring
    have hs2P : s ^ 2 * P U = b := by rw [hs_sq]; field_simp [hPU]
    calc (U * s * (1 + ε * V)) ^ 2 + s * (1 + ε * V) * (U * s * (1 + ε * V)) +
          α * (s * (1 + ε * V)) ^ 2 + (s * (1 + ε * V)) ^ 3 + b
        = (s ^ 2 * (U ^ 2 + U + α)) * (1 + ε * V) ^ 2 + s ^ 3 * (1 + ε * V) ^ 3 + b := by ring
      _ = b * (1 + ε * V) ^ 2 + (b * ε) * (1 + ε * V) ^ 3 + b := by rw [show U ^ 2 + U + α = P U from rfl, hs2P, hs3]
      _ = b * ε ^ 2 * (V ^ 2 + V + ε⁻¹ + ε * V ^ 2 + ε ^ 2 * V ^ 3) +
          (2 : L) * (b + b * ε * V + b * ε ^ 2 * V + b * ε ^ 3 * V ^ 2) := by
          have hεε : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε_ne
          calc b * (1 + ε * V) ^ 2 + b * ε * (1 + ε * V) ^ 3 + b
              = b * ε ^ 2 * (V ^ 2 + V + ε * V ^ 2 + ε ^ 2 * V ^ 3) + b * ε * (ε * ε⁻¹) +
                (2 : L) * (b + b * ε * V + b * ε ^ 2 * V + b * ε ^ 3 * V ^ 2) := by rw [hεε]; ring
            _ = _ := by ring
      _ = b * ε ^ 2 * (V ^ 2 + V + ε⁻¹ + ε * V ^ 2 + ε ^ 2 * V ^ 3) := by rw [h2L, zero_mul, add_zero]

end WildChar2DefectReductions

end WildDefectFloodingAndChar2Curves

/-! ## Section 6: All-Length `W_n` `NIP` Corollaries (No Independence Property Under Additive Witt Translates) -/

section AllLengthWnNIPCorollaries

/-- **`NIP` Corollary 6.1 (General Global Embedded Finite NC-Resolution Curves — Arbitrary Degree `D`, ALL `p ≥ 2`, ALL `n ≥ 1`):** -/
theorem rat2_finite_nc_resolution_global_Wn_NIP
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw D : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D)
    (hRes0 : ∀ r₁ r₂ : L, HasValGe v r₁ 0 → HasValGe v r₂ 0 →
      HasFiniteNCResolution v (MvPolynomial.bind₁
        ![MvPolynomial.C r₁ + MvPolynomial.X 0, MvPolynomial.C r₂ + MvPolynomial.X 1] G))
    (hRes1 : ∀ r : L, HasValGe v r 0 →
      HasFiniteNCResolution v (MvPolynomial.bind₁
        ![MvPolynomial.X 0, MvPolynomial.C r + MvPolynomial.X 1]
        (MvPolynomial.X (0 : Fin 2) * projChart1 D G)))
    (hRes2 : HasFiniteNCResolution v (MvPolynomial.X (1 : Fin 2) * projChart2 D G))
    (W : Fin mw → Wn p n (Localization.Away G)) :
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_finite_nc_resolution_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn G hdeg hRes0 hRes1 hRes2 W)

/-- **`NIP` Corollary 6.2 (Arbitrary-Degree Smooth Projective Plane Curves, ALL `p ≥ 2`, ALL `n ≥ 1`):** -/
theorem rat2_projective_smooth_curve_global_Wn_NIP
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw D : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ d, HasValGe v (G.coeff d) 0)
    (hdeg : ∀ d ∈ G.support, d 0 + d 1 ≤ D)
    (hSmooth0 : ∀ r₁ r₂ : L, HasValGe v r₁ 0 → HasValGe v r₂ 0 →
      HasValGt v (MvPolynomial.eval ![r₁, r₂] G) 0 →
      let Gs : MvPolynomial (Fin 2) L := MvPolynomial.bind₁
        ![MvPolynomial.C r₁ + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₂ + MvPolynomial.X (1 : Fin 2)] G
      (Gs.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 1 1)) = 0) ∨
      (Gs.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 0 1)) = 0))
    (hTrans1 : ∀ r : L, HasValGe v r 0 →
      HasValGt v (MvPolynomial.eval ![0, r] (projChart1 D G)) 0 →
      let H1 : MvPolynomial (Fin 2) L := MvPolynomial.bind₁
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r + MvPolynomial.X (1 : Fin 2)] (projChart1 D G)
      H1.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (H1.coeff (Finsupp.single 1 1)) = 0)
    (hTrans2 : HasValGt v (MvPolynomial.eval ![0, 0] (projChart2 D G)) 0 →
      (projChart2 D G).coeff (Finsupp.single 0 1) ≠ 0 ∧
      addVal v ((projChart2 D G).coeff (Finsupp.single 0 1)) = 0)
    (W : Fin mw → Wn p n (Localization.Away G)) :
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_projective_smooth_curve_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn G hG_int hdeg hSmooth0 hTrans1 hTrans2 W)

/-- **`NIP` Corollary 6.3 (Arbitrary-Degree Fermat Curves `X^D + Y^D - c`, `p ∤ D`, ALL `n ≥ 1`):** -/
theorem rat2_fermat_curve_global_Wn_NIP
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hpD : ¬ (p ∣ D))
    {c : L} (hc : c ≠ 0 ∧ addVal v c = 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (0 : Fin 2) ^ D + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (0 : Fin 2) ^ D + MvPolynomial.X (1 : Fin 2) ^ D - MvPolynomial.C c
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_fermat_curve_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn hD hpD hc W)

/-- **`NIP` Corollary 6.4 (ALL Odd-Char Plane Conics `a X² + b X Y + c Y² + d X + e Y + f ≠ 0`, ALL `p ≠ 2`, ALL `n ≥ 1`):** -/
theorem rat2_conic_odd_char_global_Wn_NIP
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hp2 : p ≠ 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a b c d e f : L)
    (hne : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f : MvPolynomial (Fin 2) L) ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_conic_odd_char_global_Wn v p hp2 hHenselVal hHensel hNontriv hFinResidue hn a b c d e f hne W)

/-- **`NIP` Corollary 6.5 (Char-2 Tame-Arf & Degenerate Plane Conics, ALL `n ≥ 1`):** -/
theorem rat2_conic_char2_tame_arf_global_Wn_NIP
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a b c d e f : L)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hArf : b ≠ 0 → a ≠ 0 → c ≠ 0 →
      f + a * (e * b⁻¹) ^ 2 + c * (d * b⁻¹) ^ 2 + d * e * b⁻¹ ≠ 0 →
      ∃ u : L, HasValGe v (u ^ 2 + u + a * c * (b ^ 2)⁻¹) 0)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    let P : (Fin mw → Wn 2 n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn 2 n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn 2 n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP 2
    (rat2_conic_char2_tame_arf_global_Wn v hHenselVal hHensel hNontriv hFinResidue hn a b c d e f hne hArf W)

/-- **`NIP` Corollary 6.6 (Infinite-Residue Non-Split Laurent × Rational Functions — `hFinRes_E` ONLY!):** -/
theorem rat2_laurent_general_poly_global_infinite_res_Wn_NIP
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} (hα_inj : Function.Injective α)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))) :
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_laurent_general_poly_global_infinite_res_Wn v vE p hv_ext hHensel hHensel_E hNontriv
      hFinRes_E hr hn haG hα_inj he_pos hG_split W)

/-- **`NIP` Corollary 6.7 (Infinite-Residue Non-Split Binomial Curves `Y^a - c X^b` — `hFinRes_E` ONLY!):** -/
theorem rat2_binomial_curve_general_infinite_res_Wn_NIP
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {a b e d₀ n mw : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd₀ : 1 ≤ d₀) (hn : 1 ≤ n)
    (hd_eq : Nat.gcd a b = p ^ e * d₀)
    {c : L} (hc : c ≠ 0)
    {α₀ : Fin d₀ → E} (hα₀_inj : Function.Injective α₀)
    (hsplit₀ : (Polynomial.X ^ d₀ - Polynomial.C (frobInv p e c)).map (algebraMap L E) =
      Polynomial.C (1 : E) * ∏ j : Fin d₀, (Polynomial.X - Polynomial.C (α₀ j)) ^ 1)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ a - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ b))) :
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) ^ a - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ b) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_binomial_curve_general_infinite_res_Wn v vE p hv_ext hHensel hHensel_E hNontriv
      hFinRes_E ha hb hd₀ hn hd_eq hc hα₀_inj hsplit₀ W)

/-- **`NIP` Corollary 6.8 (Global `E_6` Singularity `Y³ - c X⁴` over Infinite Residue Fields — `hFinRes` ONLY!):** -/
theorem rat2_ADE_E6_infinite_res_Wn_NIP
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) {c : L} (hc : c ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ 3 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 4))) :
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) ^ 3 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 4) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p (rat2_ADE_E6_infinite_res_Wn v p hHensel hNontriv hFinRes hn hc W)

/-- **`NIP` Corollary 6.9 (Global `E_7` Singularity `Y (Y² - c X³)` over Infinite Residue Fields — `hFinRes` ONLY!):** -/
theorem rat2_ADE_E7_infinite_res_Wn_NIP
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) {c : L} (hc : c ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3)))) :
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 3)) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p (rat2_ADE_E7_infinite_res_Wn v p hHensel hNontriv hFinRes hn hc W)

/-- **`NIP` Corollary 6.10 (Global `E_8` Singularity `Y³ - c X⁵` over Infinite Residue Fields — `hFinRes` ONLY!):** -/
theorem rat2_ADE_E8_infinite_res_Wn_NIP
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw : ℕ} (hn : 1 ≤ n) {c : L} (hc : c ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away (MvPolynomial.X (1 : Fin 2) ^ 3 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 5))) :
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y]
          (MvPolynomial.X (1 : Fin 2) ^ 3 - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ 5) ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p (rat2_ADE_E8_infinite_res_Wn v p hHensel hNontriv hFinRes hn hc W)

end AllLengthWnNIPCorollaries

end MVLean.Research.LaurentDecidability.W11BivarCurveResolution
