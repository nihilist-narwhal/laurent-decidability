import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MonoidAlgebra.Basic
import MVLean.Research.LaurentDecidability.W7PerfectGlobal

/-!
# Wave 8 (Pod 4 — `w8-perf-nip-boundary`): All-Length Multivariable Laurent $W_n$ Classification, Full Global 1-Variable Rational $W_1$ Finite-Union Theorem, 2-Variable Rational Collapses, & Pure-Rational `IP` Boundary Over Perfect `L`

This module resolves Frontier B (Targets 4A & 4B) over perfect rank-1 characteristic-$p$ valued
fields $(L, v)$ with nontrivial valuation and $\mathfrak{m}_L \subseteq \wp(L)$:

1. **Section 1 — All-Length Multivariable Laurent $W_n$ ($n \ge 1$) Shell Theorem & Finite-Union Classification (Target 4B):**
   - `mvLaurentBallSubring`, `exists_mvLaurentWnReduce`, `mvLaurentWnCollapsedSubmodule`
   - `exact_mvLaurent_shell_Wn_image`: Exact all-length $n \ge 1$ multivariable Laurent $W_n$ Shell Theorem on $B^\circ(\mathbf{x}_0, \boldsymbol{\rho})$.
   - `mvLaurent_valuation_domain_finite_union_cosets_Wn`: Every multivariable all-length Laurent $W_n$ system on ANY valuation-invariant domain $D \subseteq (L^\times)^k$ (with finite residue quotient) is a **finite union of affine $\mathbb{Z}/p^n\mathbb{Z}$-cosets**.

2. **Section 2 — Basic 1-Variable Punctured-Pole/Outer-Ball Collapses & 2-Variable Parabola/Hyperbola Collapses:**
   - `rat1_punctured_pole_ball_finite_union_cosets`, `rat1_outer_ball_finite_union_cosets`
   - `rat2_parabola_pole_finite_union_cosets` & `rat2_hyperbola_pole_finite_union_cosets`

3. **Section 3 — Exact Partial Fractions, Krasner's Positive-Distance Bound, & Zero-Galois Artin–Schreier–Witt Finite-Extension Descent:**
   - `exists_partial_fraction_single_pole`, `exists_partial_fraction_of_splits`
   - `IsHenselianVal`, `krasner_val_le_of_hensel`
   - `finite_L_inter_wpE`, `finite_WnL_inter_wpE`, `finite_WnL_inter_WnOE_add_wpE`

4. **Section 4 — Full Global 1-Variable General Rational $W_n$ Shell Theorem & Global $W_1$ Finite-Union Theorem (Target 4A):**
   - `exact_rat1_shell_Wn_image`, `rat1WnCollapsedSubmodule`: All-length $W_n$ ($n \ge 1$) shell theorem for arbitrary 1-variable rational tuples on pole-free valuation balls $B^\circ(x_0, r(x_0))$.
   - `rat1_annulus_collapsed_offset_W1`: Open-Annulus Constant-Offset Theorem.
   - `rat1_vertex_sphere_collapsed_W1`: Vertex-Sphere Gauss-Residue Rigidity Theorem (works for both finite and infinite residue fields via elementary Gauss-root finiteness).
   - `rat1_general_global_finite_union_cosets_W1`, `rat1_general_full_domain_finite_union_cosets_W1`,
     `rat1_split_global_finite_union_cosets_W1`, `rat1_poly_frac_global_finite_union_cosets_W1`,
     `rat1_poly_frac_ball_annulus_finite_union_cosets_W1`: Complete global 1-variable general rational $W_1$ finite-union classification on arbitrary pole-free-ball-invariant domains (including full domains and valuation balls/annuli, both split and non-split denominators).

5. **Section 5 — 2-Variable Rational Collapses & Exact Pure-Rational `IP` Boundary:**
   - `rat2_X_Y_XdivWpYsubX_surjective`: Global surjectivity of $(X, Y, X / (Y^p - Y - X))$ onto $(L / \wp(L))^3$.
   - `rat2_invX_invY_invXsubY_mL_surjective_Wn`: All-length $W_n$ ($n \ge 1$) surjectivity of $(X^{-1}, Y^{-1}, (X - Y)^{-1})$ already on $\mathfrak{m}_L^2 \setminus \{X = Y\}$.
   - `rat2_anisotropic_denom_finite_union_cosets`: 2-variable residually anisotropic quadratic denominator $(X, Y, (X^2 + a X Y + b Y^2)^{-1})$ = genuine multi-coset finite union.
   - `translation_inv_W1_IP_shattering`: Single parameter-free translation-inversion atom $(x \ne y \land (x - y)^{-1} \in \wp(L))$ shatters `Fin n` for all $n$.
   - `pure_rational_1var_W1_IP_no_equality`: Zero-equality existential 1-variable rational formula $\exists y,\, y \ne a \land a^2/(y-a) \notin \wp(L) \land b y \in \wp(L)$ shatters `Fin n` for all $n$.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W8PerfectRationalWn

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
open MVLean.Research.LaurentDecidability.PerfectWittAllLength
open MVLean.Research.LaurentDecidability.PosHeisLII
open MVLean.Research.LaurentDecidability.W7PerfectGlobal
open Polynomial Finset

/-! ## Section 1: All-Length Multivariable Laurent $W_n$ Shell Theorem & Finite-Union Classification (Target 4B) -/

section MultivarLaurentWn

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

local instance instCharPMvLaurent (k : ℕ) : CharP (MvLaurent k L) p := charP_mvLaurent p k

private lemma addVal_div_eq' {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    addVal v (a / b) = addVal v a - addVal v b := by
  rw [div_eq_mul_inv, addVal_mul v ha (inv_ne_zero hb), CoupledAS.addVal_inv v hb]; ring

private lemma addVal_zpow_eq' {a : L} (ha : a ≠ 0) (q : ℤ) :
    addVal v (a ^ q) = (q : ℝ) * addVal v a := by
  cases q with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, CoupledAS.addVal_pow v ha n]
  | negSucc n =>
    rw [zpow_negSucc, CoupledAS.addVal_inv v (pow_ne_zero (n + 1) ha), CoupledAS.addVal_pow v ha (n + 1)]
    push_cast; ring

private lemma addVal_prod_zpow' {k : ℕ} {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0)
    (q : Fin k → ℤ) :
    (∏ j : Fin k, x j ^ q j) ≠ 0 ∧
    addVal v (∏ j : Fin k, x j ^ q j) = ∑ j : Fin k, (q j : ℝ) * addVal v (x j) := by
  have hrec : ∀ s : Finset (Fin k),
      (∏ j ∈ s, x j ^ q j) ≠ 0 ∧
      addVal v (∏ j ∈ s, x j ^ q j) = ∑ j ∈ s, (q j : ℝ) * addVal v (x j) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨one_ne_zero, by simp [addVal_one]⟩
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hpa : x a ^ q a ≠ 0 := zpow_ne_zero (q a) (hx a)
      refine ⟨mul_ne_zero hpa ih.1, ?_⟩
      rw [addVal_mul v hpa ih.1, addVal_zpow_eq' v (hx a) (q a), ih.2]
  exact hrec Finset.univ

/-! ### 1.1 Ring Homomorphisms & Evaluation on `MvLaurent k L` -/

/-- Evaluation `mvLaurentEval x` packaged as a `RingHom` for `x ∈ (Lˣ)^k`. -/
def mvLaurentEvalHom {k : ℕ} (x : Fin k → L) (hx : ∀ j : Fin k, x j ≠ 0) :
    MvLaurent k L →+* L where
  toFun := mvLaurentEval x
  map_one' := by
    change mvLaurentEval x (AddMonoidAlgebra.single (0 : Fin k → ℤ) (1 : L)) = 1
    rw [mvLaurentEval_single]; simp
  map_mul' := fun F G => mvLaurentEval_mul hx F G
  map_zero' := mvLaurentEval_zero x
  map_add' := fun F G => mvLaurentEval_add x F G

/-- Evaluation of a Witt vector of multivariable Laurent polynomials at `x ∈ (Lˣ)^k`. -/
def mvLaurentWnEval {n k : ℕ} (W : Wn p n (MvLaurent k L))
    {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) : Wn p n L :=
  wnMap p n (mvLaurentEvalHom x hx) W

omit [CharP L p] in
lemma coeff_mvLaurentWnEval {n k : ℕ} (W : Wn p n (MvLaurent k L))
    {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) (i : Fin n) :
    (mvLaurentWnEval p W hx).coeff i = mvLaurentEval x (W.coeff i) :=
  coeff_wnMap p n (mvLaurentEvalHom x hx) W i

omit [CharP L p] in
lemma mvLaurentWnEval_sub {n k : ℕ} (W₁ W₂ : Wn p n (MvLaurent k L))
    {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) :
    mvLaurentWnEval p (W₁ - W₂) hx = mvLaurentWnEval p W₁ hx - mvLaurentWnEval p W₂ hx :=
  map_sub (wnMap p n (mvLaurentEvalHom x hx)) W₁ W₂

lemma mvLaurentWnEval_wp {n k : ℕ} (U : Wn p n (MvLaurent k L))
    {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) :
    mvLaurentWnEval p (wnWp p n U) hx = wnWp p n (mvLaurentWnEval p U hx) :=
  wnMap_wp p n (mvLaurentEvalHom x hx) U

private lemma laurentToPoly_eval_zero' {k : ℕ} (x₀ : Fin k → L) {N : ℕ} (hN : 1 ≤ N)
    (F : MvLaurent k L) :
    MvPolynomial.eval (0 : Fin k → L) (laurentToPoly x₀ N F) = mvLaurentEval x₀ F := by
  unfold laurentToPoly mvLaurentEval Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [map_mul, MvPolynomial.eval_C]
  have h1 : MvPolynomial.eval (0 : Fin k → L) (laurentMonomialToPoly N q) = 1 := by
    unfold laurentMonomialToPoly
    rw [map_prod]
    apply Finset.prod_eq_one; intro j _
    cases q j with
    | ofNat e => simp
    | negSucc e =>
      have hneg : ¬ (0 ≤ Int.negSucc e) := by omega
      simp only [hneg, ↓reduceIte, map_pow]
      have hinv : MvPolynomial.eval (0 : Fin k → L) (truncInvPoly (k := k) N j) = 1 := by
        unfold truncInvPoly
        rw [map_sum, Finset.sum_eq_single 0]
        · simp
        · intro r _ hr0; simp [zero_pow hr0]
        · intro h; exact (h (Finset.mem_range.mpr hN)).elim
      rw [hinv, one_pow]
  rw [h1, mul_one]

/-- Constant-term embedding `L →+* MvLaurent k L`. -/
def mvLaurentConstHom {k : ℕ} : L →+* MvLaurent k L :=
  AddMonoidAlgebra.singleZeroRingHom

/-- Constant Witt vector in `Wn p n (MvLaurent k L)`. -/
def mvLaurentWnConst {n k : ℕ} (C : Wn p n L) : Wn p n (MvLaurent k L) :=
  wnMap p n (mvLaurentConstHom (k := k)) C

lemma mvLaurentEvalHom_comp_const {k : ℕ} (x : Fin k → L) (hx : ∀ j : Fin k, x j ≠ 0) :
    (mvLaurentEvalHom x hx).comp (mvLaurentConstHom (k := k)) = RingHom.id L := by
  ext a
  change mvLaurentEval x (AddMonoidAlgebra.single (0 : Fin k → ℤ) a) = a
  rw [mvLaurentEval_single]; simp

omit [CharP L p] in
lemma mvLaurentWnEval_const {n k : ℕ} (C : Wn p n L)
    {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) :
    mvLaurentWnEval p (mvLaurentWnConst (k := k) p C) hx = C := by
  unfold mvLaurentWnEval mvLaurentWnConst
  rw [← wnMap_comp, mvLaurentEvalHom_comp_const, wnMap_id]

/-! ### 1.2 Valuation-Bounded Laurent Subring `mvLaurentBallSubring` -/

/-- The subring of `MvLaurent k L` consisting of Laurent polynomials `F` whose monomials all
satisfy `v(F.coeff q) + q · ρ ≥ 0`. -/
def mvLaurentBallSubring {k : ℕ} (ρ : Fin k → ℝ) : Subring (MvLaurent k L) where
  carrier := { F | ∀ q : Fin k → ℤ, HasValGe v (F.coeff q) (-mvLaurentDotR q ρ) }
  zero_mem' := fun q => by simp [hasValGe_zero]
  one_mem' := fun q => by
    change HasValGe v ((AddMonoidAlgebra.single (0 : Fin k → ℤ) (1 : L)).coeff q) (-mvLaurentDotR q ρ)
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hq : q = 0
    · subst hq; simp [mvLaurentDotR]; exact Or.inr (le_of_eq (addVal_one v).symm)
    · rw [Finsupp.single_eq_of_ne hq]; exact hasValGe_zero v _
  add_mem' := fun {F G} hF hG q => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact CoupledAS.hasValGe_add v (hF q) (hG q)
  neg_mem' := fun {F} hF q => by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
    exact CoupledAS.hasValGe_neg v (hF q)
  mul_mem' := fun {F G} hF hG q => by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply hasValGe_sum; intro a₁ _
    apply hasValGe_sum; intro a₂ _
    by_cases hsum : a₁ + a₂ = q
    · simp only [hsum, ↓reduceIte]
      have hdot : -mvLaurentDotR a₁ ρ + -mvLaurentDotR a₂ ρ = -mvLaurentDotR q ρ := by
        rw [← hsum]; unfold mvLaurentDotR
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1; apply Finset.sum_congr rfl; intro j _
        simp [Pi.add_apply, Int.cast_add, add_mul]
      have hm := CoupledAS.hasValGe_mul v (hF a₁) (hG a₂)
      rwa [hdot] at hm
    · simp only [hsum, ↓reduceIte]; exact hasValGe_zero v _

lemma mvLaurentEval_mem_ballSubring_ge {k : ℕ} {ρ : Fin k → ℝ}
    {x₀ : Fin k → L} (hx₀ : ∀ j : Fin k, x₀ j ≠ 0) (hρ : ∀ j : Fin k, ρ j = addVal v (x₀ j))
    {F : MvLaurent k L} (hF : F ∈ mvLaurentBallSubring v ρ) :
    HasValGe v (mvLaurentEval x₀ F) 0 := by
  unfold mvLaurentEval Finsupp.sum
  apply hasValGe_sum; intro q _
  have ⟨_, hp_val⟩ := addVal_prod_zpow' v hx₀ q
  have hdot : mvLaurentDotR q ρ = ∑ j : Fin k, (q j : ℝ) * addVal v (x₀ j) := by
    unfold mvLaurentDotR; apply Finset.sum_congr rfl; intro j _; rw [hρ j]
  have hm := CoupledAS.hasValGe_mul v (hF q) (Or.inr (le_of_eq hp_val.symm))
  rw [hdot] at hm
  simpa using hm

lemma mvLaurentEval_mem_ballSubring_diff_gt {k : ℕ} {x₀ x : Fin k → L}
    (hx₀ : ∀ j : Fin k, x₀ j ≠ 0)
    (hx : ∀ j : Fin k, HasValGt v (x j - x₀ j) (addVal v (x₀ j)))
    {F : MvLaurent k L} (hF : F ∈ mvLaurentBallSubring v (fun j => addVal v (x₀ j))) :
    HasValGt v (mvLaurentEval x F - mvLaurentEval x₀ F) 0 := by
  unfold mvLaurentEval Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply hasValGt_sum; intro q _
  rw [← mul_sub]
  let δ : Fin k → L := fun j => (x j - x₀ j) / x₀ j
  have hδ_gt : ∀ j : Fin k, HasValGt v (δ j) 0 := fun j => by
    dsimp only [δ]
    by_cases h0 : x j - x₀ j = 0
    · rw [h0, zero_div]; exact hasValGt_zero v _
    · right
      have hgt := (hx j).resolve_left h0
      rw [addVal_div_eq' v h0 (hx₀ j)]; linarith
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
  have ⟨_, hp_val⟩ := addVal_prod_zpow' v hx₀ q
  have hbase_ge0 : HasValGe v (F.coeff q * ∏ j : Fin k, x₀ j ^ q j) 0 := by
    have hm := CoupledAS.hasValGe_mul v (hF q) (Or.inr (le_of_eq hp_val.symm))
    simpa [mvLaurentDotR] using hm
  have hunit_gt : HasValGt v ((∏ j : Fin k, (1 + δ j) ^ q j) - 1) 0 := by
    have h1_coord : ∀ j : Fin k, HasValGe v ((1 + δ j) ^ q j) 0 ∧
        HasValGt v ((1 + δ j) ^ q j - 1) 0 := by
      intro j
      have h1d_ne : 1 + δ j ≠ 0 :=
        (addVal_add_eq_of_hasValGt v one_ne_zero (by rw [addVal_one]; exact hδ_gt j)).1
      have h1d_val : addVal v (1 + δ j) = 0 := by
        have h := (addVal_add_eq_of_hasValGt v one_ne_zero (by rw [addVal_one]; exact hδ_gt j)).2
        rwa [addVal_one] at h
      have hge : HasValGe v ((1 + δ j) ^ q j) 0 :=
        Or.inr (by rw [addVal_zpow_eq' v h1d_ne, h1d_val, mul_zero])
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

/-! ### 1.3 Canonical `W_n` Artin–Schreier–Witt Reduction on `MvLaurent k L` -/

/-- Step-by-step Artin–Schreier–Witt reduction on `Wn p n (MvLaurent k L)`:
returns `(C, R, U)` such that `W - mvLaurentWnConst p C - R = wnWp p n U`,
every coordinate of `R` is `mvLaurentAsReduce`-reduced, and `(R.coeff i).coeff 0 = 0`! -/
theorem exists_mvLaurentWnReduce [PerfectRing L p] {k : ℕ} :
    ∀ (n : ℕ) (W : Wn p n (MvLaurent k L)),
      ∃ (C : Wn p n L) (R U : Wn p n (MvLaurent k L)),
        (∀ i : Fin n, mvLaurentAsReduce p (R.coeff i) = R.coeff i) ∧
        (∀ i : Fin n, (R.coeff i).coeff 0 = 0) ∧
        W - mvLaurentWnConst (k := k) p C - R = wnWp p n U := by
  intro n
  induction n with
  | zero =>
    intro W
    refine ⟨0, 0, 0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i; exact i.elim0
  | succ n ih =>
    intro W
    let f0 : MvLaurent k L := W.coeff 0
    let c0 : L := (mvLaurentAsReduce p f0).coeff 0
    let u0 : MvLaurent k L := mvLaurentAsReduceU p f0
    let r0 : MvLaurent k L := mvLaurentAsReduce p f0 - AddMonoidAlgebra.single 0 c0
    have hr0_red : mvLaurentAsReduce p r0 = r0 := by
      dsimp only [r0]
      have hsub : mvLaurentAsReduce p f0 - AddMonoidAlgebra.single (0 : Fin k → ℤ) c0 =
          mvLaurentAsReduce p f0 + AddMonoidAlgebra.single 0 (-c0) := by
        rw [AddMonoidAlgebra.single_neg]; abel
      rw [hsub, mvLaurentAsReduce_add, mvLaurentAsReduce_idempotent]
      congr 1
      unfold mvLaurentAsReduce
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
      rw [mvIntSplitP_zero, frobInv_zero]
    have hr0_c0 : r0.coeff 0 = 0 := by
      dsimp only [r0]
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, sub_self]
    have hf0_eq : f0 - AddMonoidAlgebra.single 0 c0 - r0 = wp p u0 := by
      dsimp only [r0, u0]; rw [wp_mvLaurentAsReduceU p f0]; abel
    let W_rem : Wn p (n + 1) (MvLaurent k L) :=
      W - mvLaurentWnConst (k := k) p (wnTeich p (n + 1) c0) -
        wnTeich p (n + 1) r0 - wnWp p (n + 1) (wnTeich p (n + 1) u0)
    have hW_rem0 : W_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      dsimp only [W_rem]
      rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_sub p h1,
        coeff_zero_wp p h1, coeff_wnTeich, coeff_wnTeich,
        show (mvLaurentWnConst (k := k) p (wnTeich p (n + 1) c0)).coeff ⟨0, h1⟩ =
          AddMonoidAlgebra.single (0 : Fin k → ℤ) c0 from by
          unfold mvLaurentWnConst; rw [coeff_wnMap, coeff_wnTeich]; simp [mvLaurentConstHom]]
      simp only [↓reduceIte]
      change f0 - AddMonoidAlgebra.single 0 c0 - r0 - wp p u0 = 0
      rw [hf0_eq, sub_self]
    have hV_rem : W_rem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) W_rem) := by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n)
      intro i hi
      have hi0 : i = ⟨0, Nat.succ_pos n⟩ := by
        ext; change i.1 = 0; omega
      rw [hi0]; exact hW_rem0
    obtain ⟨C_t, R_t, U_t, hRt_red, hRt_c0, hRt_eq⟩ := ih (wnTail p (Nat.succ_pos n) W_rem)
    let C : Wn p (n + 1) L := wnTeich p (n + 1) c0 + wnVShift p (Nat.succ_pos n) C_t
    let R : Wn p (n + 1) (MvLaurent k L) := wnTeich p (n + 1) r0 + wnVShift p (Nat.succ_pos n) R_t
    let U : Wn p (n + 1) (MvLaurent k L) := wnTeich p (n + 1) u0 + wnVShift p (Nat.succ_pos n) U_t
    have hR_coeff : ∀ i : Fin (n + 1),
        R.coeff i = if h : i.1 = 0 then r0 else R_t.coeff ⟨i.1 - 1, by omega⟩ := by
      intro i
      let R' : Wn p (n + 1) (MvLaurent k L) :=
        TruncatedWittVector.mk p fun j => if h : j.1 = 0 then r0 else R_t.coeff ⟨j.1 - 1, by omega⟩
      have hR'_init : wnInit p (Nat.succ_pos n) R' = wnTeich p (n + 1) r0 := by
        ext j; rw [coeff_wnInit, coeff_wnTeich]
        split_ifs with h1 h2 h2
        · dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp [show j.1 = 0 by omega]
        · omega
        · omega
        · rfl
      have hR'_tail : wnTail p (Nat.succ_pos n) R' = R_t := by
        ext j; rw [coeff_wnTail]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]
        simp
      have hR_eq : R = R' := by
        dsimp only [R]; rw [← hR'_init, ← hR'_tail, wn_init_add_VShift]
      rw [hR_eq]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]
    refine ⟨C, R, U, ?_, ?_, ?_⟩
    · intro i; rw [hR_coeff i]; split_ifs with hi
      · exact hr0_red
      · exact hRt_red ⟨i.1 - 1, by omega⟩
    · intro i; rw [hR_coeff i]; split_ifs with hi
      · exact hr0_c0
      · exact hRt_c0 ⟨i.1 - 1, by omega⟩
    · have hV_eq := congrArg (wnVShift p (Nat.succ_pos n)) hRt_eq
      rw [map_sub, map_sub] at hV_eq
      have hC_map : mvLaurentWnConst (k := k) p C =
          mvLaurentWnConst (k := k) p (wnTeich p (n + 1) c0) +
            wnVShift p (Nat.succ_pos n) (mvLaurentWnConst (k := k) p C_t) := by
        dsimp only [C, mvLaurentWnConst]
        rw [map_add, wnMap_VShift]
      have hU_wp : wnWp p (n + 1) U =
          wnWp p (n + 1) (wnTeich p (n + 1) u0) + wnVShift p (Nat.succ_pos n) (wnWp p n U_t) := by
        dsimp only [U]; rw [map_add, wnVShift_wp]; rfl
      rw [hC_map, hU_wp]
      dsimp only [R]
      rw [← hV_eq, ← hV_rem]
      dsimp only [W_rem]
      abel

/-! ### 1.4 All-Length Laurent $W_n$ Collapsed Submodule `mvLaurentWnCollapsedSubmodule` -/

/-- A multivariable Laurent Witt vector `W : Wn p n (MvLaurent k L)` is collapsed at `ρ`
iff modulo `mvLaurentWnConst` and `℘_n(W_n(L[X^{±1}]))` it is represented by a Witt vector
whose coordinates all lie in `mvLaurentBallSubring v ρ`. -/
def IsMvLaurentWnCollapsedAt {n k : ℕ} (W : Wn p n (MvLaurent k L)) (ρ : Fin k → ℝ) : Prop :=
  ∃ (C : Wn p n L) (R U : Wn p n (MvLaurent k L)),
    (∀ i : Fin n, R.coeff i ∈ mvLaurentBallSubring v ρ) ∧
    W - mvLaurentWnConst (k := k) p C - R = wnWp p n U

/-- The `ℤ/p^nℤ`-submodule of collapsed linear combinations of `W : Fin m → Wn p n (MvLaurent k L)` at `ρ`. -/
def mvLaurentWnCollapsedSubmodule {n k m : ℕ}
    (W : Fin m → Wn p n (MvLaurent k L)) (ρ : Fin k → ℝ) :
    Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)) where
  carrier := { c | IsMvLaurentWnCollapsedAt v p (wnLinComb p W c) ρ }
  zero_mem' := by
    change IsMvLaurentWnCollapsedAt v p (wnLinComb p W 0) ρ
    rw [wnLinComb_zero]
    refine ⟨0, 0, 0, fun i => by rw [TruncatedWittVector.coeff_zero]; exact (mvLaurentBallSubring v ρ).zero_mem, ?_⟩
    simp [mvLaurentWnConst]
  add_mem' := fun {a b} ha hb => by
    obtain ⟨Ca, Ra, Ua, hRa, heq_a⟩ := ha
    obtain ⟨Cb, Rb, Ub, hRb, heq_b⟩ := hb
    change IsMvLaurentWnCollapsedAt v p (wnLinComb p W (a + b)) ρ
    rw [wnLinComb_add]
    refine ⟨Ca + Cb, Ra + Rb, Ua + Ub, ?_, ?_⟩
    · intro i
      let ι : mvLaurentBallSubring v ρ →+* MvLaurent k L := (mvLaurentBallSubring v ρ).subtype
      let Ra' : Wn p n (mvLaurentBallSubring v ρ) := TruncatedWittVector.mk p fun j => ⟨Ra.coeff j, hRa j⟩
      let Rb' : Wn p n (mvLaurentBallSubring v ρ) := TruncatedWittVector.mk p fun j => ⟨Rb.coeff j, hRb j⟩
      have hRa_eq : wnMap p n ι Ra' = Ra :=
        TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
      have hRb_eq : wnMap p n ι Rb' = Rb :=
        TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
      have hsum : Ra + Rb = wnMap p n ι (Ra' + Rb') := by rw [map_add, hRa_eq, hRb_eq]
      rw [hsum, coeff_wnMap]
      exact ((Ra' + Rb').coeff i).2
    · have hC : mvLaurentWnConst (k := k) p (Ca + Cb) =
          mvLaurentWnConst (k := k) p Ca + mvLaurentWnConst (k := k) p Cb :=
        map_add (wnMap p n (mvLaurentConstHom (k := k))) Ca Cb
      rw [hC, map_add, ← heq_a, ← heq_b]; abel
  smul_mem' := fun a {c} hc => by
    obtain ⟨Cc, Rc, Uc, hRc, heq_c⟩ := hc
    change IsMvLaurentWnCollapsedAt v p (wnLinComb p W (a • c)) ρ
    rw [wnLinComb_smul]
    refine ⟨wnZsmul p n a Cc, wnZsmul p n a Rc, wnZsmul p n a Uc, ?_, ?_⟩
    · intro i
      let ι : mvLaurentBallSubring v ρ →+* MvLaurent k L := (mvLaurentBallSubring v ρ).subtype
      let Rc' : Wn p n (mvLaurentBallSubring v ρ) := TruncatedWittVector.mk p fun j => ⟨Rc.coeff j, hRc j⟩
      have hRc_eq : wnMap p n ι Rc' = Rc :=
        TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
      have hsm : wnZsmul p n a Rc = wnMap p n ι (wnZsmul p n a Rc') := by
        rw [← hRc_eq, ← wnMap_zsmul]
      rw [hsm, coeff_wnMap]
      exact ((wnZsmul p n a Rc').coeff i).2
    · have hC : mvLaurentWnConst (k := k) p (wnZsmul p n a Cc) =
          wnZsmul p n a (mvLaurentWnConst (k := k) p Cc) := wnMap_zsmul p n _ a _
      have hwp : wnWp p n (wnZsmul p n a Uc) = wnZsmul p n a (wnWp p n Uc) :=
        map_nsmul (wnWp p n) a.val Uc
      rw [hC, hwp, ← heq_c, wnZsmul_sub, wnZsmul_sub]

@[simp]
lemma mem_mvLaurentWnCollapsedSubmodule {n k m : ℕ}
    (W : Fin m → Wn p n (MvLaurent k L)) (ρ : Fin k → ℝ) (c : Fin m → ZMod (p ^ n)) :
    c ∈ mvLaurentWnCollapsedSubmodule v p W ρ ↔
      IsMvLaurentWnCollapsedAt v p (wnLinComb p W c) ρ :=
  Iff.rfl

/-! ### 1.5 Arbitrary-Precision Laurent Approximation & Witt-Vector Continuity -/

/-- Arbitrary-precision polynomial approximation of a multivariable Laurent polynomial on `B°(0, ε)`. -/
lemma laurentToPoly_eval_approx_ge
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {k : ℕ} (x₀ : Fin k → L) (F : MvLaurent k L)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ δ : Fin k → L, (∀ j : Fin k, HasValGt v (δ j) ε) →
        HasValGt v (mvLaurentEval (fun j => x₀ j * (1 + δ j)) F -
                    MvPolynomial.eval δ (laurentToPoly x₀ N F)) M := by
  obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
  have hπ_pos : 0 < addVal v π := by
    have h := (val_lt_one_iff_hasValGt_zero v π).mp hπ_lt
    exact h.resolve_left hπ_ne
  obtain ⟨m, hm⟩ := exists_nat_gt (M / addVal v π)
  have hm_val : M < (m : ℝ) * addVal v π := (div_lt_iff₀ hπ_pos).mp hm
  let c : L := (π ^ m)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (pow_ne_zero m hπ_ne)
  have hc_val : addVal v c = -((m : ℝ) * addVal v π) := by
    dsimp only [c]; rw [CoupledAS.addVal_inv v (pow_ne_zero m hπ_ne), CoupledAS.addVal_pow v hπ_ne m]
  let cF : MvLaurent k L := AddMonoidAlgebra.single 0 c * F
  obtain ⟨N₀, hN₀1, hN₀_spec⟩ := laurentToPoly_eval_approx v x₀ cF hε
  refine ⟨N₀, hN₀1, fun N hN δ hδ => ?_⟩
  have h0 := hN₀_spec N hN δ hδ
  -- `mvLaurentEval x cF = c * mvLaurentEval x F` and `eval δ (laurentToPoly x₀ N cF) = c * eval δ (laurentToPoly x₀ N F)`
  have hev_cF : mvLaurentEval (fun j => x₀ j * (1 + δ j)) cF =
      c * mvLaurentEval (fun j => x₀ j * (1 + δ j)) F := by
    dsimp only [cF]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
    unfold Finsupp.sum
    rw [Finset.mul_sum, mvLaurentEval_sum, mvLaurentEval_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mvLaurentEval_single, mvLaurentEval_single, mul_assoc]
  have hpoly_cF : MvPolynomial.eval δ (laurentToPoly x₀ N cF) =
      c * MvPolynomial.eval δ (laurentToPoly x₀ N F) := by
    dsimp only [cF, laurentToPoly]
    have hcoeff : ∀ q : Fin k → ℤ, (AddMonoidAlgebra.single (0 : Fin k → ℤ) c * F).coeff q = c * F.coeff q := by
      intro q; rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      unfold Finsupp.sum
      by_cases hq : q ∈ F.coeff.support
      · rw [Finset.sum_eq_single q]
        · simp
        · intro b _ hbq; simp [hbq]
        · intro h; exact (h hq).elim
      · rw [Finsupp.notMem_support_iff.mp hq, mul_zero]
        apply Finset.sum_eq_zero; intro b hb
        have hbq : b ≠ q := fun heq => hq (heq ▸ hb)
        simp [hbq]
    unfold Finsupp.sum
    rw [map_sum, map_sum, Finset.mul_sum]
    have hsupp : (AddMonoidAlgebra.single (0 : Fin k → ℤ) c * F).coeff.support = F.coeff.support := by
      ext q; simp only [Finsupp.mem_support_iff, hcoeff]
      exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hc_ne h⟩
    rw [hsupp]
    apply Finset.sum_congr rfl; intro q _
    dsimp only
    rw [hcoeff q]
    simp only [map_mul, MvPolynomial.eval_C]
    ring
  rw [hev_cF, hpoly_cF, ← mul_sub] at h0
  have hπm_ge : HasValGe v (π ^ m) ((m : ℝ) * addVal v π) :=
    Or.inr (le_of_eq (CoupledAS.addVal_pow v hπ_ne m).symm)
  have hmul := hasValGt_mul_of_ge_gt v hπm_ge h0
  have hcancel : π ^ m * (c * (mvLaurentEval (fun j => x₀ j * (1 + δ j)) F -
      MvPolynomial.eval δ (laurentToPoly x₀ N F))) =
      mvLaurentEval (fun j => x₀ j * (1 + δ j)) F - MvPolynomial.eval δ (laurentToPoly x₀ N F) := by
    dsimp only [c]; field_simp [pow_ne_zero m hπ_ne]
  rw [hcancel, add_zero] at hmul
  exact hasValGt_mono v hm_val.le hmul

omit [CharP L p] in
/-- Valuation stability of `Wn` subtraction: if `A, B ∈ W_n(L)` have coordinates in `𝒪_L`
and `A.coeff i - B.coeff i ∈ 𝔪_L` for all `i`, then `(A - B).coeff i ∈ 𝔪_L` for all `i`! -/
lemma wn_sub_val_lt_one_of_O_L_diff_mL {n : ℕ} {A B : Wn p n L}
    (hA : ∀ i : Fin n, HasValGe v (A.coeff i) 0)
    (hB : ∀ i : Fin n, HasValGe v (B.coeff i) 0)
    (hdiff : ∀ i : Fin n, HasValGt v (A.coeff i - B.coeff i) 0) :
    ∀ i : Fin n, v ((A - B).coeff i) < 1 := by
  -- Use the quotient ring homomorphism `𝒪_L →+* 𝒪_L / 𝔪_L`!
  -- Lift `A, B` to `Wn p n v.valuationSubring`; their images in `Wn p n (v.valuationSubring ⧸ IsLocalRing.maximalIdeal _)`
  -- are EQUAL, so `(A' - B')` maps to `0`, hence every coordinate of `A' - B'` lies in `maximalIdeal`!
  let O := v.valuationSubring
  let A' : Wn p n O := TruncatedWittVector.mk p fun j =>
    ⟨A.coeff j, (val_le_one_iff_hasValGe_zero v _).mpr (hA j)⟩
  let B' : Wn p n O := TruncatedWittVector.mk p fun j =>
    ⟨B.coeff j, (val_le_one_iff_hasValGe_zero v _).mpr (hB j)⟩
  have hA_eq : wnMap p n O.subtype A' = A :=
    TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
  have hB_eq : wnMap p n O.subtype B' = B :=
    TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
  let I := IsLocalRing.maximalIdeal O
  let πq : O →+* O ⧸ I := Ideal.Quotient.mk I
  have hq_eq : wnMap p n πq A' = wnMap p n πq B' := by
    ext j
    rw [coeff_wnMap, coeff_wnMap, Ideal.Quotient.eq]
    rw [Valuation.mem_maximalIdeal_iff (v := v)]
    exact (val_lt_one_iff_hasValGt_zero v _).mpr (hdiff j)
  have hsub0 : wnMap p n πq (A' - B') = 0 := by rw [map_sub, hq_eq, sub_self]
  intro i
  have hci : πq ((A' - B').coeff i) = 0 := by
    have := congrArg (fun X => X.coeff i) hsub0
    rwa [coeff_wnMap, TruncatedWittVector.coeff_zero] at this
  have hmemI : (A' - B').coeff i ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hci
  have hsub_eq : A - B = wnMap p n O.subtype (A' - B') := by rw [map_sub, hA_eq, hB_eq]
  rw [hsub_eq, coeff_wnMap]
  exact (Valuation.mem_maximalIdeal_iff (v := v)).mp hmemI

omit [CharP L p] in
/-- General Witt-vector continuity: for any `n : ℕ` and bound `B ≥ 0`, there exists `M : ℝ`
such that for all `A, B' : Wn p n L` with `HasValGe v (A.coeff i) (-B)` and
`HasValGt v (A.coeff i - B'.coeff i) M`, we have `∀ i, v ((A - B').coeff i) < 1`! -/
lemma exists_wn_sub_val_lt_one_bound (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (A B' : Wn p n L),
      (∀ i : Fin n, HasValGe v (A.coeff i) (-B)) →
      (∀ i : Fin n, HasValGt v (A.coeff i - B'.coeff i) M) →
      ∀ i : Fin n, v ((A - B').coeff i) < 1 := by
  classical
  -- Each `(A - B').coeff i` is `MvPolynomial.eval₂ (Int.castRingHom L) (Sum.elim A.coeff B'.coeff) (wittSub p i)`
  -- Wait: use `TruncatedWittVector.coeff_sub` or `WittVector.sub_coeff`!
  -- Even simpler: prove by induction on `i`? No, `wittSub p i` is ALREADY a `MvPolynomial` over `ℤ`!
  -- Let's check: for any `P : MvPolynomial (Bool × ℕ) ℤ` and any `a b : ℕ → L`,
  -- `eval₂ (a, b) P - eval₂ (a, a) P` has valuation `> M - deg(P) * B`!
  -- Let `D := max_{i < n} (wittSub p i).totalDegree`. Take `M := (D : ℝ) * B + 1`!
  let D : ℕ := (Finset.univ : Finset (Fin n)).sup fun i => (WittVector.wittSub p i.1).totalDegree
  refine ⟨(D : ℝ) * B + 1, by positivity, fun A B' hA hdiff i => ?_⟩
  rw [val_lt_one_iff_hasValGt_zero]
  -- Lift `A, B'` to `WittVector p L` with zero tail
  let Al : WittVector p L := WittVector.mk p fun k => if h : k < n then A.coeff ⟨k, h⟩ else 0
  let Bl : WittVector p L := WittVector.mk p fun k => if h : k < n then B'.coeff ⟨k, h⟩ else 0
  have hAl_tr : WittVector.truncate n Al = A :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate]; simp [Al, j.2]
  have hBl_tr : WittVector.truncate n Bl = B' :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate]; simp [Bl, j.2]
  have hAB_c : (A - B').coeff i = (Al - Bl).coeff i.1 := by
    rw [← hAl_tr, ← hBl_tr, ← map_sub, WittVector.coeff_truncate]
  rw [hAB_c, WittVector.sub_coeff]
  -- Also `(Al - Al).coeff i.1 = 0`, so `aeval (Al, Al) (wittSub p i.1) = 0`!
  have hAA0 : MvPolynomial.aeval (fun x : Fin 2 × ℕ => Matrix.vecCons Al.coeff (Matrix.vecCons Al.coeff Matrix.vecEmpty) x.1 x.2)
      (WittVector.wittSub p i.1) = 0 := by
    have h := congrArg (fun X : WittVector p L => X.coeff i.1) (sub_self Al)
    rw [WittVector.sub_coeff, WittVector.zero_coeff] at h
    exact h
  change HasValGt v (MvPolynomial.aeval (fun x : Fin 2 × ℕ => Matrix.vecCons Al.coeff (Matrix.vecCons Bl.coeff Matrix.vecEmpty) x.1 x.2)
      (WittVector.wittSub p i.1)) 0
  rw [← sub_zero (MvPolynomial.aeval _ (WittVector.wittSub p i.1)), ← hAA0]
  -- Now bound `aeval f P - aeval g P` for `P := wittSub p i.1`!
  let f : Fin 2 × ℕ → L := fun ⟨idx, k⟩ => if idx = 0 then Al.coeff k else Bl.coeff k
  let g : Fin 2 × ℕ → L := fun ⟨_, k⟩ => Al.coeff k
  -- Wait: `WittVector.sub_coeff` uses `peval` which is `aeval (fun (k : Fin 2 × ℕ) => ...)`
  -- Let's check: `hAl_ge : ∀ k, HasValGe v (Al.coeff k) (-B)` and `hdiff_l : ∀ k, HasValGt v (Al.coeff k - Bl.coeff k) ((D : ℝ) * B + 1)`
  have hAl_ge : ∀ k : ℕ, HasValGe v (Al.coeff k) (-B) := fun k => by
    dsimp only [Al]; split_ifs with hk
    · exact hA ⟨k, hk⟩
    · exact hasValGe_zero v _
  have hdiff_l : ∀ k : ℕ, HasValGt v (Al.coeff k - Bl.coeff k) ((D : ℝ) * B + 1) := fun k => by
    dsimp only [Al, Bl]; split_ifs with hk
    · exact hdiff ⟨k, hk⟩
    · rw [sub_self]; exact hasValGt_zero v _
  have hBl_ge : ∀ k : ℕ, HasValGe v (Bl.coeff k) (-B) := fun k => by
    have hrew : Bl.coeff k = Al.coeff k - (Al.coeff k - Bl.coeff k) := by ring
    rw [hrew]
    exact CoupledAS.hasValGe_sub v (hAl_ge k)
      (hasValGt_imp_hasValGe v (hasValGt_mono v (by nlinarith) (hdiff_l k)))
  -- General lemma: for any `Q : MvPolynomial (Fin 2 × ℕ) ℤ` with `Q.totalDegree ≤ D`,
  -- `HasValGt v (aeval f Q - aeval g Q) 0`!
  have hpoly_diff : ∀ (Q : MvPolynomial (Fin 2 × ℕ) ℤ), Q.totalDegree ≤ D →
      HasValGt v (MvPolynomial.aeval (fun x : Fin 2 × ℕ => Matrix.vecCons Al.coeff (Matrix.vecCons Bl.coeff Matrix.vecEmpty) x.1 x.2) Q -
                  MvPolynomial.aeval (fun x : Fin 2 × ℕ => Matrix.vecCons Al.coeff (Matrix.vecCons Al.coeff Matrix.vecEmpty) x.1 x.2) Q) 0 := by
    intro Q hQdeg
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply hasValGt_sum; intro d hd
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub]
    have hInt_ge : HasValGe v ((Q.coeff d : ℤ) : L) 0 := by
      have hnat_ge : ∀ m : ℕ, HasValGe v (m : L) 0 := by
        intro m; induction m with
        | zero => simp [hasValGe_zero]
        | succ m ih =>
          rw [Nat.cast_succ]
          exact CoupledAS.hasValGe_add v ih (Or.inr (le_of_eq (addVal_one v).symm))
      cases hq : Q.coeff d with
      | ofNat m => simpa using hnat_ge m
      | negSucc m =>
        rw [Int.cast_negSucc]
        exact CoupledAS.hasValGe_neg v (hnat_ge (m + 1))
    -- Bound the monomial difference `∏ x ∈ d.support, f' x ^ d x - ∏ x ∈ d.support, g' x ^ d x`!
    let f' : Fin 2 × ℕ → L := fun x => Matrix.vecCons Al.coeff (Matrix.vecCons Bl.coeff Matrix.vecEmpty) x.1 x.2
    let g' : Fin 2 × ℕ → L := fun x => Matrix.vecCons Al.coeff (Matrix.vecCons Al.coeff Matrix.vecEmpty) x.1 x.2
    have hf'_ge : ∀ x, HasValGe v (f' x) (-B) := fun ⟨idx, k⟩ => by
      fin_cases idx
      · simpa [f'] using hAl_ge k
      · simpa [f'] using hBl_ge k
    have hg'_ge : ∀ x, HasValGe v (g' x) (-B) := fun ⟨idx, k⟩ => by
      fin_cases idx
      · simpa [g'] using hAl_ge k
      · simpa [g'] using hAl_ge k
    have hfg_diff : ∀ x, HasValGt v (f' x - g' x) ((D : ℝ) * B + 1) := fun ⟨idx, k⟩ => by
      fin_cases idx
      · simp [f', g', hasValGt_zero]
      · simpa [f', g'] using hasValGt_neg v (hdiff_l k)
    have hd_sum_le : (d.sum fun _ e => e) ≤ D :=
      le_trans (MvPolynomial.le_totalDegree hd) hQdeg
    have hpow_bound : ∀ (x : Fin 2 × ℕ) (e : ℕ),
        HasValGe v (f' x ^ e) (-((e : ℝ) * B)) ∧
        HasValGe v (g' x ^ e) (-((e : ℝ) * B)) ∧
        HasValGt v (f' x ^ e - g' x ^ e) ((D : ℝ) * B + 1 - (e : ℝ) * B) := by
      intro x e
      refine ⟨by simpa [mul_neg] using CoupledAS.hasValGe_pow v (hf'_ge x) e,
              by simpa [mul_neg] using CoupledAS.hasValGe_pow v (hg'_ge x) e, ?_⟩
      induction e with
      | zero => simp [hasValGt_zero]
      | succ e ih =>
        have hrew : f' x ^ (e + 1) - g' x ^ (e + 1) =
            (f' x - g' x) * f' x ^ e + g' x * (f' x ^ e - g' x ^ e) := by ring
        rw [hrew]
        have hf_e : HasValGe v (f' x ^ e) (-((e : ℝ) * B)) := by
          simpa [mul_neg] using CoupledAS.hasValGe_pow v (hf'_ge x) e
        have ht1 := hasValGt_mul_of_gt_ge v (hfg_diff x) hf_e
        have ht2 := hasValGt_mul_of_ge_gt v (hg'_ge x) ih
        apply hasValGt_add v
        · exact hasValGt_mono v (by push_cast; nlinarith) ht1
        · exact hasValGt_mono v (by push_cast; linarith) ht2
    have hprod_bound : ∀ s : Finset (Fin 2 × ℕ),
        HasValGe v (∏ x ∈ s, f' x ^ d x) (-(∑ x ∈ s, (d x : ℝ)) * B) ∧
        HasValGe v (∏ x ∈ s, g' x ^ d x) (-(∑ x ∈ s, (d x : ℝ)) * B) ∧
        HasValGt v ((∏ x ∈ s, f' x ^ d x) - (∏ x ∈ s, g' x ^ d x))
          ((D : ℝ) * B + 1 - (∑ x ∈ s, (d x : ℝ)) * B) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        refine ⟨by simp; exact Or.inr (le_of_eq (addVal_one v).symm),
                by simp; exact Or.inr (le_of_eq (addVal_one v).symm),
                by simp [hasValGt_zero]⟩
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
        obtain ⟨hfa, hga, hda⟩ := hpow_bound a (d a)
        refine ⟨?_, ?_, ?_⟩
        · have hm := CoupledAS.hasValGe_mul v hfa ih.1
          exact CoupledAS.hasValGe_mono v (by linarith) hm
        · have hm := CoupledAS.hasValGe_mul v hga ih.2.1
          exact CoupledAS.hasValGe_mono v (by linarith) hm
        · have hrew : f' a ^ d a * ∏ x ∈ s, f' x ^ d x - g' a ^ d a * ∏ x ∈ s, g' x ^ d x =
              (f' a ^ d a - g' a ^ d a) * ∏ x ∈ s, f' x ^ d x +
              g' a ^ d a * ((∏ x ∈ s, f' x ^ d x) - (∏ x ∈ s, g' x ^ d x)) := by ring
          rw [hrew]
          apply hasValGt_add v
          · exact hasValGt_mono v (by linarith) (hasValGt_mul_of_gt_ge v hda ih.1)
          · exact hasValGt_mono v (by linarith) (hasValGt_mul_of_ge_gt v hga ih.2.2)
    have hpb := (hprod_bound d.support).2.2
    have hsum_cast : ∑ x ∈ d.support, (d x : ℝ) ≤ (D : ℝ) := by
      have : (∑ x ∈ d.support, d x : ℕ) ≤ D := hd_sum_le
      exact_mod_cast this
    have hpb0 : HasValGt v ((∏ x ∈ d.support, f' x ^ d x) - (∏ x ∈ d.support, g' x ^ d x)) 0 :=
      hasValGt_mono v (by nlinarith) hpb
    have hmul := hasValGt_mul_of_ge_gt v hInt_ge hpb0
    rw [zero_add] at hmul
    exact hmul
  have hdeg_le : (WittVector.wittSub p i.1).totalDegree ≤ D :=
    Finset.le_sup (f := fun j : Fin n => (WittVector.wittSub p j.1).totalDegree) (Finset.mem_univ i)
  exact hpoly_diff (WittVector.wittSub p i.1) hdeg_le

/-! ### 1.6 THEOREM 1A: Exact All-Length Multivariable Laurent $W_n$ Shell Theorem (Target 4B) -/

/-- **THEOREM 1A (Exact All-Length Multivariable Laurent $W_n$ Shell Theorem):**
Over ANY perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation, for EVERY Witt length $n \ge 1$, EVERY $k, m \in \mathbb{N}$, EVERY
multivariable Laurent Witt tuple $W : \mathrm{Fin}\,m \to W_n(L[X_1^{\pm 1}, \dots, X_k^{\pm 1}])$,
EVERY basepoint $\mathbf{x}_0 \in (L^\times)^k$ with valuation vector $\boldsymbol{\rho} = v(\mathbf{x}_0)$,
and EVERY target $\boldsymbol{\xi} \in W_n(L)^m$:
the joint $W_n$-image of $(W_1, \dots, W_m)$ on $B^\circ(\mathbf{x}_0, \boldsymbol{\rho})$ is
**EXACTLY** the single affine $\mathbb{Z}/p^n\mathbb{Z}$-coset cut out by
`mvLaurentWnCollapsedSubmodule v p W ρ`! -/
theorem exact_mvLaurent_shell_Wn_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n k m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (MvLaurent k L))
    {x₀ : Fin k → L} (hx₀ : ∀ j : Fin k, x₀ j ≠ 0)
    (ξ : Fin m → Wn p n L) :
    let ρ : Fin k → ℝ := fun j => addVal v (x₀ j)
    (∃ x : Fin k → L, ∃ hx : (∀ j : Fin k, x j ≠ 0),
      (∀ j : Fin k, HasValGt v (x j - x₀ j) (ρ j)) ∧
      ∀ i : Fin m, WnEq p n (mvLaurentWnEval p (W i) hx) (ξ i)) ↔
    (∀ c ∈ mvLaurentWnCollapsedSubmodule v p W ρ,
      WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (W i) hx₀) c) (wnLinComb p ξ c)) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  intro ρ
  constructor
  · rintro ⟨x, hx, hx_ball, hsol⟩ c hc
    obtain ⟨C, R, U, hR_ball, hW_eq⟩ := hc
    -- Evaluate `wnLinComb W c - const C - R = wp U` at `x` and `x₀`
    have hGx_Rx : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hx)
        (C + mvLaurentWnEval p R hx) := by
      refine ⟨mvLaurentWnEval p U hx, ?_⟩
      have hm := congrArg (mvLaurentWnEval p · hx) hW_eq
      rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
      rw [← hm]; abel
    have hGx0_Rx0 : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hx₀)
        (C + mvLaurentWnEval p R hx₀) := by
      refine ⟨mvLaurentWnEval p U hx₀, ?_⟩
      have hm := congrArg (mvLaurentWnEval p · hx₀) hW_eq
      rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
      rw [← hm]; abel
    have hRx_Rx0 : WnEq p n (mvLaurentWnEval p R hx) (mvLaurentWnEval p R hx₀) := by
      apply inWnWP_of_val_lt_one p v hHensel n
      apply wn_sub_val_lt_one_of_O_L_diff_mL v p
      · intro i; rw [coeff_mvLaurentWnEval]
        have h_val : ∀ j : Fin k, addVal v (x j) = ρ j := fun j => by
          have hrew : x j = x₀ j + (x j - x₀ j) := by ring
          rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hx₀ j) (hx_ball j)).2
        exact mvLaurentEval_mem_ballSubring_ge v hx (fun j => (h_val j).symm) (hR_ball i)
      · intro i; rw [coeff_mvLaurentWnEval]
        exact mvLaurentEval_mem_ballSubring_ge v hx₀ (fun _ => rfl) (hR_ball i)
      · intro i; rw [coeff_mvLaurentWnEval, coeff_mvLaurentWnEval]
        exact mvLaurentEval_mem_ballSubring_diff_gt v hx₀ hx_ball (hR_ball i)
    have hC_eq : WnEq p n (C + mvLaurentWnEval p R hx₀) (C + mvLaurentWnEval p R hx) :=
      wnEq_add p (wnEq_refl p C) (wnEq_symm p hRx_Rx0)
    have hG_eq : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hx₀)
        (mvLaurentWnEval p (wnLinComb p W c) hx) :=
      wnEq_trans p hGx0_Rx0 (wnEq_trans p hC_eq (wnEq_symm p hGx_Rx))
    have hev0 : mvLaurentWnEval p (wnLinComb p W c) hx₀ =
        wnLinComb p (fun i => mvLaurentWnEval p (W i) hx₀) c := by
      unfold mvLaurentWnEval; rw [wnLinComb_map]
    have hevx : mvLaurentWnEval p (wnLinComb p W c) hx =
        wnLinComb p (fun i => mvLaurentWnEval p (W i) hx) c := by
      unfold mvLaurentWnEval; rw [wnLinComb_map]
    rw [hev0, hevx] at hG_eq
    exact wnEq_trans p hG_eq (wnEq_linComb p c hsol)
  · intro haff
    -- Trivial case: if `L = wp(L)`, then `x := x₀` solves every `W_n` system!
    by_cases hTriv : ∀ u : L, InWP p u
    · refine ⟨x₀, hx₀, fun j => by rw [sub_self]; exact hasValGt_zero v _, fun i => ?_⟩
      -- Every element of `Wn p n L` is in `InWnWP p n` when `∀ u, InWP p u`
      have hAllWn : ∀ (d : ℕ) (z : Wn p d L), InWnWP p d z := by
        intro d; induction d with
        | zero => intro z; have hz0 : z = 0 := by ext j; exact j.elim0
                  rw [hz0]; exact inWnWP_zero p 0
        | succ d ih =>
          intro z
          obtain ⟨u, hu⟩ := hTriv (z.coeff 0)
          let uT := wnTeich p (d + 1) u
          have hz0 : (z - wnWp p (d + 1) uT).coeff ⟨0, Nat.succ_pos d⟩ = 0 := by
            rw [coeff_zero_sub p (Nat.succ_pos d), coeff_zero_wp p (Nat.succ_pos d), coeff_wnTeich]
            simp only [↓reduceIte]; change z.coeff 0 - wp p u = 0; rw [hu, sub_self]
          have hV := wn_eq_VShift_tail_of_zero p (Nat.succ_pos d) (x := z - wnWp p (d + 1) uT)
            (fun j hj => by have hj0 : j = ⟨0, Nat.succ_pos d⟩ := by ext; change j.1 = 0; omega
                            rw [hj0]; exact hz0)
          have ht_in : InWnWP p (d + 1) (z - wnWp p (d + 1) uT) := by
            rw [hV]; exact (inWnWP_VShift_iff p (Nat.succ_pos d) _).mpr (ih _)
          have hrew : z = (z - wnWp p (d + 1) uT) + wnWp p (d + 1) uT := by abel
          rw [hrew]; exact inWnWP_add p ht_in ⟨uT, rfl⟩
      exact hAllWn n _
    push Not at hTriv
    obtain ⟨α₀, hα₀⟩ := hTriv
    -- Non-trivial case: `α₀ ∉ wp(L)`.
    let badC : Finset (Fin m → ZMod (p ^ n)) :=
      Finset.univ.filter fun c => c ∉ mvLaurentWnCollapsedSubmodule v p W ρ
    -- For each `c ∈ badC`, pick reduced `(C_c, R_c, U_c)` from `exists_mvLaurentWnReduce`
    choose C_of R_of U_of hR_red hR_c0 hR_eq using
      fun c : {c // c ∈ badC} => exists_mvLaurentWnReduce p n (wnLinComb p W c.1)
    -- For each `c ∈ badC`, `R_of c` has a FIRST coordinate `i₀ < n` NOT in `mvLaurentBallSubring v ρ`
    -- (hence NOT `IsMvLaurentCollapsedAt v p _ ρ`)!
    have hfirst_ex : ∀ c : {c // c ∈ badC},
        ∃ i₀ : ℕ, ∃ hi₀ : i₀ < n,
          ¬ IsMvLaurentCollapsedAt v p ((R_of c).coeff ⟨i₀, hi₀⟩) ρ ∧
          ∀ j : ℕ, j < i₀ → ∀ hj : j < n,
            (R_of c).coeff ⟨j, hj⟩ ∈ mvLaurentBallSubring v ρ := by
      intro c
      have hnc : ¬ IsMvLaurentWnCollapsedAt v p (wnLinComb p W c.1) ρ := (Finset.mem_filter.mp c.2).2
      have hex_notball : ∃ i : Fin n, (R_of c).coeff i ∉ mvLaurentBallSubring v ρ := by
        by_contra hall; push Not at hall
        exact hnc ⟨C_of c, R_of c, U_of c, hall, hR_eq c⟩
      obtain ⟨i, hi⟩ := hex_notball
      have hex : ∃ j : ℕ, ∃ hj : j < n, (R_of c).coeff ⟨j, hj⟩ ∉ mvLaurentBallSubring v ρ :=
        ⟨i.1, i.2, hi⟩
      let i₀ := Nat.find hex
      obtain ⟨hi₀, hnot_ball⟩ := Nat.find_spec hex
      refine ⟨i₀, hi₀, ?_, fun j hjlt hj => ?_⟩
      · intro hcol; apply hnot_ball; intro q
        by_cases hq0 : q = 0
        · subst hq0; rw [hR_c0 c ⟨i₀, hi₀⟩]; exact hasValGe_zero v _
        · by_cases hprim : ∃ s : Fin k, ¬ ((p : ℤ) ∣ q s)
          · have h1 := hcol q hq0 hprim
            rwa [hR_red c ⟨i₀, hi₀⟩] at h1
          · push Not at hprim
            have h0 := mvLaurentAsReduce_coeff_all_dvd p ((R_of c).coeff ⟨i₀, hi₀⟩) hq0 hprim
            rw [hR_red c ⟨i₀, hi₀⟩] at h0; rw [h0]; exact hasValGe_zero v _
      · by_contra hbad
        exact Nat.find_min hex hjlt ⟨hj, hbad⟩
    choose i₀_of hi₀_of hnot_of hmin_of using hfirst_ex
    -- Apply Wave 7's `laurentToPoly_not_collapsed_of_not_laurentCollapsed` to `(R_of c).coeff i₀`!
    have hex_B : ∀ c : {c // c ∈ badC},
        ∃ (B_deg : ℕ) (μ : ℝ), μ < 0 ∧
          ∀ N : ℕ, B_deg ≤ N →
            ∃ m_idx : Fin k →₀ ℕ, m_idx ≠ 0 ∧ (∃ j : Fin k, ¬ (p ∣ m_idx j)) ∧
              (∀ j : Fin k, m_idx j < B_deg) ∧
              ¬ HasValGt v ((mvAsReduce p (laurentToPoly x₀ N ((R_of c).coeff ⟨i₀_of c, hi₀_of c⟩))).coeff m_idx) μ :=
      fun c => laurentToPoly_not_collapsed_of_not_laurentCollapsed v p hx₀
        (hR_red c ⟨i₀_of c, hi₀_of c⟩) (hR_c0 c ⟨i₀_of c, hi₀_of c⟩) (hnot_of c)
    choose B_of μ_of hμ_neg hB_spec using hex_B
    -- Choose ONE `ε > 0` small enough that for every `c ∈ badC`, `μ_of c + (k * B_of c) * ε < 0`!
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
    -- Uniform valuation lower bound `-B_val` on all coordinates of `W i` evaluated on `B°(x₀, ρ)`!
    -- Wait: for any `F : MvLaurent k L`, on `x_δ = x₀ * (1 + δ)` with `δ ∈ B°(0, ε)`:
    -- every monomial `q ∈ F.coeff.support` has `addVal v (F.coeff q * ∏ x_δ^q) = addVal v (F.coeff q) + q · ρ`!
    -- So `B_val ≥ 0` depends ONLY on `W` and `x₀` (independent of `δ`)!
    let coeffVals : Finset ℝ :=
      insert 0 ((Finset.univ : Finset (Fin m × Fin n)).biUnion fun ij =>
        ((W ij.1).coeff ij.2).coeff.support.image fun q =>
          |addVal v (((W ij.1).coeff ij.2).coeff q) + mvLaurentDotR q ρ|)
    let B_val : ℝ := coeffVals.max' ⟨0, Finset.mem_insert_self 0 _⟩
    have hB_nonneg : 0 ≤ B_val := Finset.le_max' coeffVals 0 (Finset.mem_insert_self 0 _)
    have hW_ge_B : ∀ (i : Fin m) (j : Fin n) (δ : Fin k → L),
        (∀ s : Fin k, HasValGt v (δ s) ε) →
        HasValGe v (mvLaurentEval (fun s => x₀ s * (1 + δ s)) ((W i).coeff j)) (-B_val) := by
      intro i j δ hδ
      unfold mvLaurentEval Finsupp.sum
      apply hasValGe_sum; intro q hq
      have h1d_ne : ∀ s : Fin k, 1 + δ s ≠ 0 := fun s =>
        (addVal_add_eq_of_hasValGt v one_ne_zero (by rw [addVal_one]; exact hasValGt_mono v hε_pos.le (hδ s))).1
      have h1d_val : ∀ s : Fin k, addVal v (1 + δ s) = 0 := fun s => by
        have h := (addVal_add_eq_of_hasValGt v one_ne_zero (by rw [addVal_one]; exact hasValGt_mono v hε_pos.le (hδ s))).2
        rwa [addVal_one] at h
      have hxδ_ne : ∀ s : Fin k, x₀ s * (1 + δ s) ≠ 0 := fun s => mul_ne_zero (hx₀ s) (h1d_ne s)
      have hxδ_val : ∀ s : Fin k, addVal v (x₀ s * (1 + δ s)) = ρ s := fun s => by
        rw [addVal_mul v (hx₀ s) (h1d_ne s), h1d_val s, add_zero]
      have ⟨hp_ne, hp_val⟩ := addVal_prod_zpow' v hxδ_ne q
      have hcq_ne : ((W i).coeff j).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      right
      rw [addVal_mul v hcq_ne hp_ne, hp_val]
      have hsum_eq : ∑ s : Fin k, (q s : ℝ) * addVal v (x₀ s * (1 + δ s)) = mvLaurentDotR q ρ := by
        unfold mvLaurentDotR; apply Finset.sum_congr rfl; intro s _; rw [hxδ_val s]
      rw [hsum_eq]
      have hmem : |addVal v (((W i).coeff j).coeff q) + mvLaurentDotR q ρ| ∈ coeffVals :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
          Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩)
      have hle := Finset.le_max' coeffVals _ hmem
      linarith [neg_abs_le (addVal v (((W i).coeff j).coeff q) + mvLaurentDotR q ρ)]
    -- Get the Witt-vector continuity threshold `M_wn` for `(n, B_val)`!
    obtain ⟨M_wn, hM_nonneg, hM_spec⟩ := exists_wn_sub_val_lt_one_bound v p n B_val hB_nonneg
    -- Choose ONE `N ≥ 1` large enough for:
    -- (1) `B_of c ≤ N` for all `c ∈ badC`
    -- (2) `laurentToPoly_eval_approx_ge` with precision `M_wn` for every `(W i).coeff j`
    -- (3) `laurentToPoly_eval_approx` (precision `0`) for every `(R_of c).coeff i₀`!
    choose NW_of hNW1 hNW_spec using fun ij : Fin m × Fin n =>
      laurentToPoly_eval_approx_ge v hNontriv x₀ ((W ij.1).coeff ij.2) hε_pos M_wn
    choose NR_of hNR1 hNR_spec using fun c : {c // c ∈ badC} =>
      laurentToPoly_eval_approx v x₀ ((R_of c).coeff ⟨i₀_of c, hi₀_of c⟩) hε_pos
    let Nset : Finset ℕ :=
      insert 1 ((badC.attach.image B_of) ∪
        (((Finset.univ : Finset (Fin m × Fin n)).image NW_of) ∪ (badC.attach.image NR_of)))
    let N : ℕ := Nset.max' ⟨1, Finset.mem_insert_self 1 _⟩
    have hN1 : 1 ≤ N := Finset.le_max' Nset 1 (Finset.mem_insert_self 1 _)
    -- Build the polynomial Witt tuple `T i : Wn p n (MvPolynomial (Fin k) L)` coordinatewise!
    let T : Fin m → Wn p n (MvPolynomial (Fin k) L) := fun i =>
      TruncatedWittVector.mk p fun j => laurentToPoly x₀ N ((W i).coeff j)
    have hT_ev0 : ∀ i : Fin m, mvWnEval p (T i) 0 = mvLaurentWnEval p (W i) hx₀ := fun i =>
      TruncatedWittVector.ext fun j => by
        rw [coeff_mvWnEval, coeff_mvLaurentWnEval]
        dsimp only [T]; rw [TruncatedWittVector.coeff_mk]
        exact laurentToPoly_eval_zero' x₀ hN1 ((W i).coeff j)
    have hT_approx : ∀ (i : Fin m) (δ : Fin k → L) (hδ : ∀ s : Fin k, HasValGt v (δ s) ε),
        let x_δ : Fin k → L := fun s => x₀ s * (1 + δ s)
        have hxδ_ne : ∀ s : Fin k, x_δ s ≠ 0 := fun s =>
          mul_ne_zero (hx₀ s) (addVal_add_eq_of_hasValGt v one_ne_zero
            (by rw [addVal_one]; exact hasValGt_mono v hε_pos.le (hδ s))).1
        WnEq p n (mvLaurentWnEval p (W i) hxδ_ne) (mvWnEval p (T i) δ) := by
      intro i δ hδ x_δ hxδ_ne
      apply inWnWP_of_val_lt_one p v hHensel n
      apply hM_spec
      · intro j; rw [coeff_mvLaurentWnEval]; exact hW_ge_B i j δ hδ
      · intro j; rw [coeff_mvLaurentWnEval, coeff_mvWnEval]
        dsimp only [T]; rw [TruncatedWittVector.coeff_mk]
        have hNij : NW_of (i, j) ≤ N := Finset.le_max' Nset _ (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))))
        exact hNW_spec (i, j) N hNij δ hδ
    -- Show `mvWnCollapsedSubmodule v p T (fun _ => ε) ≤ mvLaurentWnCollapsedSubmodule v p W ρ`!
    have hsub_le : mvWnCollapsedSubmodule v p T (fun _ => ε) ≤ mvLaurentWnCollapsedSubmodule v p W ρ := by
      intro c hc_T
      by_contra hnot_W
      have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot_W⟩
      let cs : {c // c ∈ badC} := ⟨c, hc_bad⟩
      have hBN : B_of cs ≤ N := Finset.le_max' Nset _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cs, Finset.mem_attach _ _, rfl⟩)))
      obtain ⟨m_idx, hm0, hm_prim, hm_lt, hm_notgt⟩ := hB_spec cs N hBN
      let Q_c : MvPolynomial (Fin k) L := laurentToPoly x₀ N ((R_of cs).coeff ⟨i₀_of cs, hi₀_of cs⟩)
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
            rw [mul_div_assoc', div_lt_iff₀ hpos_den]; nlinarith [hμ_neg cs]
          nlinarith [hμ_neg cs]
        rcases hge with h0 | hval_ge
        · exact hm_notgt (Or.inl h0)
        · exact hm_notgt (Or.inr (by linarith))
      -- By `exact_multivar_W1_polydisk_image` on `Q_c`, pick `δ ∈ B°(0, ε)` with `Q_c(δ) ≡_wp Q_c(0) + α₀`!
      have hQ_surj : ∃ δ : Fin k → L, (∀ j : Fin k, HasValGt v (δ j) ε) ∧
          ASEq p (MvPolynomial.eval δ Q_c) (MvPolynomial.eval 0 Q_c + α₀) := by
        have h1row := (exact_multivar_W1_polydisk_image v p hHensel hNontriv
          (fun _ : Fin 1 => Q_c) 0 (fun _ => ε) (fun _ : Fin 1 => MvPolynomial.eval 0 Q_c + α₀)).mpr
        have hshift0 : (fun _ : Fin 1 => mvShiftPoly Q_c 0) = (fun _ : Fin 1 => Q_c) :=
          funext fun _ => by
            unfold mvShiftPoly mvShiftPolyHom
            induction Q_c using MvPolynomial.induction_on with
            | C a => simp
            | add g h hg hh => rw [map_add, hg, hh]
            | mul_X g i hg => simp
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
          rw [h1] at hinv; exact hQ_nc hinv
        obtain ⟨δ, hδ, hsol_δ⟩ := h1row fun d hd => by rw [htriv_col d hd]; simp [asEq_refl]
        exact ⟨δ, fun j => by simpa using hδ j, hsol_δ 0⟩
      obtain ⟨δ, hδ, hQ_δ⟩ := hQ_surj
      -- Yet `hc_T` forces `mvWnEval (wnLinComb T c) δ ≡_{℘_n} mvWnEval (wnLinComb T c) 0`!
      have hT_eq : WnEq p n (mvWnEval p (wnLinComb p T c) δ) (mvWnEval p (wnLinComb p T c) 0) := by
        have hshift0_T : (fun i => mvWnShift p (T i) 0) = T := funext fun i =>
          TruncatedWittVector.ext fun j => by
            rw [coeff_mvWnShift]
            unfold mvShiftPoly mvShiftPolyHom
            induction (T i).coeff j using MvPolynomial.induction_on with
            | C a => simp
            | add g h hg hh => rw [map_add, hg, hh]
            | mul_X g s hg => simp
        have hfwd := (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn T 0 (fun _ => ε)
          (fun i => mvWnEval p (T i) δ)).mp
          ⟨δ, fun j => by simpa using hδ j, fun i => wnEq_refl p _⟩ c (by rwa [hshift0_T])
        have h1 : mvWnEval p (wnLinComb p T c) δ = wnLinComb p (fun i => mvWnEval p (T i) δ) c := by
          unfold mvWnEval; rw [wnLinComb_map]
        have h2 : mvWnEval p (wnLinComb p T c) 0 = wnLinComb p (fun i => mvWnEval p (T i) 0) c := by
          unfold mvWnEval; rw [wnLinComb_map]
        rw [h1, h2]; exact wnEq_symm p hfwd
      let x_δ : Fin k → L := fun s => x₀ s * (1 + δ s)
      have hxδ_ne : ∀ s : Fin k, x_δ s ≠ 0 := fun s =>
        mul_ne_zero (hx₀ s) (addVal_add_eq_of_hasValGt v one_ne_zero
          (by rw [addVal_one]; exact hasValGt_mono v hε_pos.le (hδ s))).1
      have hxδ_ball : ∀ s : Fin k, HasValGt v (x_δ s - x₀ s) (ρ s) := fun s => by
        have hrew : x_δ s - x₀ s = x₀ s * δ s := by dsimp only [x_δ]; ring
        rw [hrew]
        simpa [ρ] using hasValGt_mul_of_ge_gt v (Or.inr (le_refl (addVal v (x₀ s))))
          (hasValGt_mono v hε_pos.le (hδ s))
      -- Bridge: `R_of cs (x_δ) ≡_{℘_n} R_of cs (x₀)`!
      have hW_T_δ : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hxδ_ne)
          (mvWnEval p (wnLinComb p T c) δ) := by
        have h1 : mvLaurentWnEval p (wnLinComb p W c) hxδ_ne =
            wnLinComb p (fun i => mvLaurentWnEval p (W i) hxδ_ne) c := by
          unfold mvLaurentWnEval; rw [wnLinComb_map]
        have h2 : mvWnEval p (wnLinComb p T c) δ =
            wnLinComb p (fun i => mvWnEval p (T i) δ) c := by
          unfold mvWnEval; rw [wnLinComb_map]
        rw [h1, h2]
        exact wnEq_linComb p c fun i => hT_approx i δ hδ
      have hW_T_0 : mvWnEval p (wnLinComb p T c) 0 =
          mvLaurentWnEval p (wnLinComb p W c) hx₀ := by
        have h1 : mvWnEval p (wnLinComb p T c) 0 =
            wnLinComb p (fun i => mvWnEval p (T i) 0) c := by
          unfold mvWnEval; rw [wnLinComb_map]
        have h2 : mvLaurentWnEval p (wnLinComb p W c) hx₀ =
            wnLinComb p (fun i => mvLaurentWnEval p (W i) hx₀) c := by
          unfold mvLaurentWnEval; rw [wnLinComb_map]
        rw [h1, h2]; simp_rw [hT_ev0]
      have hW_same : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hxδ_ne)
          (mvLaurentWnEval p (wnLinComb p W c) hx₀) :=
        wnEq_trans p hW_T_δ (by rwa [hW_T_0] at hT_eq)
      have hR_same : WnEq p n (mvLaurentWnEval p (R_of cs) hxδ_ne)
          (mvLaurentWnEval p (R_of cs) hx₀) := by
        have hGx_Rx : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hxδ_ne)
            (C_of cs + mvLaurentWnEval p (R_of cs) hxδ_ne) := by
          refine ⟨mvLaurentWnEval p (U_of cs) hxδ_ne, ?_⟩
          have hm := congrArg (mvLaurentWnEval p · hxδ_ne) (hR_eq cs)
          rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
          rw [← hm]; abel
        have hGx0_Rx0 : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hx₀)
            (C_of cs + mvLaurentWnEval p (R_of cs) hx₀) := by
          refine ⟨mvLaurentWnEval p (U_of cs) hx₀, ?_⟩
          have hm := congrArg (mvLaurentWnEval p · hx₀) (hR_eq cs)
          rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
          rw [← hm]; abel
        have hC_same : WnEq p n (C_of cs + mvLaurentWnEval p (R_of cs) hxδ_ne)
            (C_of cs + mvLaurentWnEval p (R_of cs) hx₀) :=
          wnEq_trans p (wnEq_symm p hGx_Rx) (wnEq_trans p hW_same hGx0_Rx0)
        have hsub := wnEq_sub p hC_same (wnEq_refl p (C_of cs))
        simpa using hsub
      -- Truncate to `i₀ + 1 ≤ n` and peel off `wnInit` (which is in `W_{i₀+1}(𝒪_L)` with `𝔪_L`-close diff!)
      let i₀ := i₀_of cs
      have hi₀ : i₀ < n := hi₀_of cs
      have htr_le : i₀ + 1 ≤ n := hi₀
      let A_tr : Wn p (i₀ + 1) L := TruncatedWittVector.truncate htr_le (mvLaurentWnEval p (R_of cs) hxδ_ne)
      let B_tr : Wn p (i₀ + 1) L := TruncatedWittVector.truncate htr_le (mvLaurentWnEval p (R_of cs) hx₀)
      have htr_eq : WnEq p (i₀ + 1) A_tr B_tr := wnEq_truncate p htr_le hR_same
      have hinit_eq : WnEq p (i₀ + 1) (wnInit p (Nat.le_succ i₀) A_tr)
          (wnInit p (Nat.le_succ i₀) B_tr) := by
        apply inWnWP_of_val_lt_one p v hHensel (i₀ + 1)
        apply wn_sub_val_lt_one_of_O_L_diff_mL v p
        · intro j; rw [coeff_wnInit]; split_ifs with hjlt
          · dsimp only [A_tr]; rw [TruncatedWittVector.coeff_truncate, coeff_mvLaurentWnEval]
            have h_val : ∀ s : Fin k, addVal v (x_δ s) = ρ s := fun s => by
              have hrew : x_δ s = x₀ s + (x_δ s - x₀ s) := by ring
              rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hx₀ s) (hxδ_ball s)).2
            exact mvLaurentEval_mem_ballSubring_ge v hxδ_ne (fun s => (h_val s).symm)
              (hmin_of cs j.1 hjlt (lt_trans hjlt hi₀))
          · exact hasValGe_zero v _
        · intro j; rw [coeff_wnInit]; split_ifs with hjlt
          · dsimp only [B_tr]; rw [TruncatedWittVector.coeff_truncate, coeff_mvLaurentWnEval]
            exact mvLaurentEval_mem_ballSubring_ge v hx₀ (fun _ => rfl)
              (hmin_of cs j.1 hjlt (lt_trans hjlt hi₀))
          · exact hasValGe_zero v _
        · intro j; rw [coeff_wnInit, coeff_wnInit]; split_ifs with hjlt
          · dsimp only [A_tr, B_tr]
            rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate,
              coeff_mvLaurentWnEval, coeff_mvLaurentWnEval]
            exact mvLaurentEval_mem_ballSubring_diff_gt v hx₀ hxδ_ball
              (hmin_of cs j.1 hjlt (lt_trans hjlt hi₀))
          · rw [sub_self]; exact hasValGt_zero v _
      -- Subtract `wnInit` using `wn_init_add_VShift`: `V^{i₀}(tail A_tr) ≡_{℘_{i₀+1}} V^{i₀}(tail B_tr)`!
      have hV_tail_eq : WnEq p (i₀ + 1)
          (wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) A_tr))
          (wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) B_tr)) := by
        have hA_split := wn_init_add_VShift p (Nat.le_succ i₀) A_tr
        have hB_split := wn_init_add_VShift p (Nat.le_succ i₀) B_tr
        have hsub := wnEq_sub p htr_eq hinit_eq
        have hA_rew : A_tr - wnInit p (Nat.le_succ i₀) A_tr =
            wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) A_tr) :=
          sub_eq_of_eq_add' hA_split.symm
        have hB_rew : B_tr - wnInit p (Nat.le_succ i₀) B_tr =
            wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) B_tr) :=
          sub_eq_of_eq_add' hB_split.symm
        rwa [hA_rew, hB_rew] at hsub
      have htail_eq : WnEq p ((i₀ + 1) - i₀)
          (wnTail p (Nat.le_succ i₀) A_tr) (wnTail p (Nat.le_succ i₀) B_tr) :=
        (wnEq_VShift_iff p (Nat.le_succ i₀) _ _).mp hV_tail_eq
      -- Extract 0-th coordinate of `htail_eq`: `ASEq p (R_i₀(x_δ)) (R_i₀(x₀))`!
      obtain ⟨Ut, hUt⟩ := htail_eq
      have hRi0_same : ASEq p (mvLaurentEval x_δ ((R_of cs).coeff ⟨i₀, hi₀⟩))
          (mvLaurentEval x₀ ((R_of cs).coeff ⟨i₀, hi₀⟩)) := by
        refine ⟨Ut.coeff ⟨0, by omega⟩, ?_⟩
        have hc0 := congrArg (fun X => X.coeff ⟨0, by omega⟩) hUt
        rw [coeff_zero_wp p (by omega : 1 ≤ (i₀ + 1) - i₀),
          coeff_zero_sub p (by omega : 1 ≤ (i₀ + 1) - i₀),
          coeff_wnTail, coeff_wnTail] at hc0
        dsimp only [A_tr, B_tr] at hc0
        rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate,
          coeff_mvLaurentWnEval, coeff_mvLaurentWnEval] at hc0
        have hidx : (⟨i₀ + 0, by omega⟩ : Fin (i₀ + 1)).castLE htr_le = ⟨i₀, hi₀⟩ := by ext; simp
        simpa [hidx] using hc0
      -- Approximate `R_i₀(x_δ)` by `Q_c(δ)` and contradict `hQ_δ`!
      have hNRi : NR_of cs ≤ N := Finset.le_max' Nset _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨cs, Finset.mem_attach _ _, rfl⟩))))
      have hR_Q_δ : ASEq p (mvLaurentEval x_δ ((R_of cs).coeff ⟨i₀, hi₀⟩)) (MvPolynomial.eval δ Q_c) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (hNR_spec cs N hNRi δ hδ))
      have hR_Q_0 : MvPolynomial.eval 0 Q_c = mvLaurentEval x₀ ((R_of cs).coeff ⟨i₀, hi₀⟩) :=
        laurentToPoly_eval_zero' x₀ hN1 ((R_of cs).coeff ⟨i₀, hi₀⟩)
      have hQ_same : ASEq p (MvPolynomial.eval δ Q_c) (MvPolynomial.eval 0 Q_c) := by
        rw [hR_Q_0]; exact asEq_trans p (asEq_symm p hR_Q_δ) hRi0_same
      have hα₀_wp : InWP p α₀ := by
        have h := asEq_trans p (asEq_symm p hQ_same) hQ_δ
        unfold ASEq at h
        have hrew : MvPolynomial.eval 0 Q_c - (MvPolynomial.eval 0 Q_c + α₀) = -α₀ := by ring
        rw [hrew] at h
        simpa using inWP_neg p h
      exact hα₀ hα₀_wp
    -- Apply `exact_multivar_Wn_polydisk_image` to `T` on `B°(0, ε)`!
    have hshift0_T : (fun i => mvWnShift p (T i) 0) = T := funext fun i =>
      TruncatedWittVector.ext fun j => by
        rw [coeff_mvWnShift]
        unfold mvShiftPoly mvShiftPolyHom
        induction (T i).coeff j using MvPolynomial.induction_on with
        | C a => simp
        | add g h hg hh => rw [map_add, hg, hh]
        | mul_X g s hg => simp
    have hT_sol := (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn T 0 (fun _ => ε) ξ).mpr
    rw [hshift0_T] at hT_sol
    have hT_aff : ∀ c ∈ mvWnCollapsedSubmodule v p T (fun _ => ε),
        WnEq p n (wnLinComb p (fun i => mvWnEval p (T i) 0) c) (wnLinComb p ξ c) := by
      intro c hc
      simp_rw [hT_ev0]
      exact haff c (hsub_le hc)
    obtain ⟨δ, hδ_ball, hδ_sol⟩ := hT_sol hT_aff
    have hδ : ∀ j : Fin k, HasValGt v (δ j) ε := fun j => by simpa using hδ_ball j
    let x : Fin k → L := fun j => x₀ j * (1 + δ j)
    have hx_ne : ∀ j : Fin k, x j ≠ 0 := fun j =>
      mul_ne_zero (hx₀ j) (addVal_add_eq_of_hasValGt v one_ne_zero
        (by rw [addVal_one]; exact hasValGt_mono v hε_pos.le (hδ j))).1
    refine ⟨x, hx_ne, fun j => ?_, fun i => ?_⟩
    · have hrew : x j - x₀ j = x₀ j * δ j := by dsimp only [x]; ring
      rw [hrew]
      simpa [ρ] using hasValGt_mul_of_ge_gt v (Or.inr (le_refl (addVal v (x₀ j))))
        (hasValGt_mono v hε_pos.le (hδ j))
    · exact wnEq_trans p (hT_approx i δ hδ) (hδ_sol i)

/-! ### 1.7 THEOREM 1B: Finite-Union Classification for All-Length Multivariable Laurent $W_n$ (Target 4B) -/

/-- Lifting finite residue quotient `𝒪_L / (𝒪_L ∩ ℘_1(L))` to all Witt lengths `n`:
`W_n(𝒪_L) / (W_n(𝒪_L) ∩ ℘_n(W_n(L)))` is FINITE! -/
lemma exists_finRes_Wn
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s) :
    ∀ n : ℕ, ∃ S_n : Finset (Wn p n L), ∀ A : Wn p n L,
      (∀ i : Fin n, HasValGe v (A.coeff i) 0) →
      ∃ s ∈ S_n, WnEq p n A s := by
  classical
  obtain ⟨S, hS⟩ := hFinRes
  -- Filter `S` to elements in `𝒪_L` (Wait: if `u ∈ 𝒪_L` and `u - s = wp(z)`, we want `s ∈ 𝒪_L` so `z ∈ 𝒪_L`!)
  -- Even simpler: for each `s ∈ S` that has SOME `u ∈ 𝒪_L` with `ASEq p u s`, pick ONE such `u_s ∈ 𝒪_L`!
  -- Then `u_s ∈ 𝒪_L` and `ASEq p u u_s`!
  have hS_O : ∃ S₀ : Finset L, (∀ s ∈ S₀, HasValGe v s 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ s ∈ S₀, ASEq p u s := by
    let S_hit := S.filter fun s => ∃ u : L, HasValGe v u 0 ∧ ASEq p u s
    choose repOf hrepOf using fun s : {s // s ∈ S_hit} => (Finset.mem_filter.mp s.2).2
    refine ⟨S_hit.attach.image repOf, ?_, ?_⟩
    · intro y hy
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hrepOf s).1
    · intro u hu
      obtain ⟨s, hs, hus⟩ := hS u hu
      have hs_hit : s ∈ S_hit := Finset.mem_filter.mpr ⟨hs, u, hu, hus⟩
      refine ⟨repOf ⟨s, hs_hit⟩, Finset.mem_image.mpr ⟨⟨s, hs_hit⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      exact asEq_trans p hus (asEq_symm p (hrepOf ⟨s, hs_hit⟩).2)
  obtain ⟨S₀, hS₀_O, hS₀_cov⟩ := hS_O
  intro n
  induction n with
  | zero =>
    refine ⟨{0}, fun A _ => ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    have hA0 : A = 0 := by ext i; exact i.elim0
    rw [hA0]; exact wnEq_refl p 0
  | succ n ih =>
    obtain ⟨S_n, hSn⟩ := ih
    let S_succ : Finset (Wn p (n + 1) L) :=
      (S₀ ×ˢ S_n).image fun pair => wnTeich p (n + 1) pair.1 + wnVShift p (Nat.succ_pos n) pair.2
    refine ⟨S_succ, fun A hA => ?_⟩
    obtain ⟨s0, hs0_mem, hs0_eq⟩ := hS₀_cov (A.coeff 0) (hA 0)
    obtain ⟨u0, hu0_wp⟩ := hs0_eq
    -- Since `A.coeff 0 - s0 ∈ 𝒪_L`, `u0^p - u0 ∈ 𝒪_L` forces `u0 ∈ 𝒪_L`!
    have hu0_O : HasValGe v u0 0 := by
      by_contra hneg
      have hu0_ne : u0 ≠ 0 := fun h0 => hneg (by rw [h0]; exact hasValGe_zero v _)
      have hu0_lt : addVal v u0 < 0 := by
        by_contra hge; push Not at hge; exact hneg (Or.inr hge)
      have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hup_lt : addVal v (u0 ^ p) < addVal v u0 := by
        rw [CoupledAS.addVal_pow v hu0_ne p]; nlinarith
      have hwp_val : addVal v (u0 ^ p - u0) = addVal v (u0 ^ p) := by
        have hrew : u0 ^ p - u0 = u0 ^ p + (-u0) := by ring
        rw [hrew]
        exact (addVal_add_eq_of_hasValGt v (pow_ne_zero p hu0_ne)
          (Or.inr (by rw [CoupledAS.addVal_neg]; exact hup_lt))).2
      have hdiff_O : HasValGe v (u0 ^ p - u0) 0 := by
        change HasValGe v (wp p u0) 0
        rw [hu0_wp]
        exact CoupledAS.hasValGe_sub v (hA 0) (hS₀_O s0 hs0_mem)
      rcases hdiff_O with h0 | hge
      · have hne := (addVal_add_eq_of_hasValGt v (pow_ne_zero p hu0_ne)
          (Or.inr (by rw [CoupledAS.addVal_neg]; exact hup_lt))).1
        exact hne (by rw [← sub_eq_add_neg]; exact h0)
      · rw [hwp_val] at hge; linarith
    -- Subtract `wnTeich s0 + wnWp (wnTeich u0)` from `A`: stays in `W_{n+1}(𝒪_L)` and has 0-th coord `0`!
    let A_rem : Wn p (n + 1) L :=
      A - wnTeich p (n + 1) s0 - wnWp p (n + 1) (wnTeich p (n + 1) u0)
    have hA_rem_O : ∀ i : Fin (n + 1), HasValGe v (A_rem.coeff i) 0 := by
      let O := v.valuationSubring
      have : CharP O p := by
        have hinj : Function.Injective O.subtype := Subtype.val_injective
        exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
          (hinj (by simp))
      let A' : Wn p (n + 1) O := TruncatedWittVector.mk p fun j =>
        ⟨A.coeff j, (val_le_one_iff_hasValGe_zero v _).mpr (hA j)⟩
      let s0' : O := ⟨s0, (val_le_one_iff_hasValGe_zero v _).mpr (hS₀_O s0 hs0_mem)⟩
      let u0' : O := ⟨u0, (val_le_one_iff_hasValGe_zero v _).mpr hu0_O⟩
      let rem' : Wn p (n + 1) O :=
        A' - wnTeich p (n + 1) s0' - wnWp p (n + 1) (wnTeich p (n + 1) u0')
      have hmap : wnMap p (n + 1) O.subtype rem' = A_rem := by
        dsimp only [rem', A_rem]
        rw [map_sub, map_sub, wnMap_teich, wnMap_wp, wnMap_teich]
        have hA' : wnMap p (n + 1) O.subtype A' = A :=
          TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
        rw [hA']; rfl
      intro i; rw [← hmap, coeff_wnMap]
      exact (val_le_one_iff_hasValGe_zero v _).mp (rem'.coeff i).2
    have hA_rem0 : A_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      dsimp only [A_rem]
      rw [coeff_zero_sub p (Nat.succ_pos n), coeff_zero_sub p (Nat.succ_pos n),
        coeff_zero_wp p (Nat.succ_pos n), coeff_wnTeich, coeff_wnTeich]
      simp only [↓reduceIte]; change A.coeff 0 - s0 - wp p u0 = 0; rw [hu0_wp, sub_self]
    have hV_rem : A_rem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) A_rem) :=
      wn_eq_VShift_tail_of_zero p (Nat.succ_pos n) fun j hj => by
        have hj0 : j = ⟨0, Nat.succ_pos n⟩ := by ext; change j.1 = 0; omega
        rw [hj0]; exact hA_rem0
    obtain ⟨s_t, hst_mem, hst_eq⟩ := hSn (wnTail p (Nat.succ_pos n) A_rem) fun j => by
      have hc := coeff_wnTail p (Nat.succ_pos n) A_rem (j : Fin ((n + 1) - 1))
      rw [hc]; exact hA_rem_O _
    refine ⟨wnTeich p (n + 1) s0 + wnVShift p (Nat.succ_pos n) s_t,
      Finset.mem_image.mpr ⟨(s0, s_t), Finset.mem_product.mpr ⟨hs0_mem, hst_mem⟩, rfl⟩, ?_⟩
    have hV_eq : WnEq p (n + 1) A_rem (wnVShift p (Nat.succ_pos n) s_t) := by
      rw [hV_rem]; exact (wnEq_VShift_iff p (Nat.succ_pos n) _ _).mpr hst_eq
    have hA_eq : WnEq p (n + 1) A (wnTeich p (n + 1) s0 + A_rem) := by
      refine ⟨wnTeich p (n + 1) u0, ?_⟩
      dsimp only [A_rem]; abel
    exact wnEq_trans p hA_eq (wnEq_add p (wnEq_refl p _) hV_eq)

/-- **THEOREM 1B (Finite-Union Classification for All-Length Multivariable Laurent $W_n$ on ANY Valuation-Invariant Domain!):**
Over ANY perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$,
nontrivial valuation, and finite residue quotient $\mathcal{O}_L / (\mathcal{O}_L \cap \wp(L))$:
for **EVERY** Witt length $n \ge 1$, **EVERY** $k, m \in \mathbb{N}$, **EVERY** multivariable Laurent
Witt tuple $W : \mathrm{Fin}\,m \to W_n(L[X_1^{\pm 1}, \dots, X_k^{\pm 1}])$, and **EVERY**
valuation-invariant domain $D \subseteq (L^\times)^k$:
the joint $W_n$-image of $(W_1, \dots, W_m)$ on $D$ is **ALWAYS A FINITE UNION OF AFFINE $\mathbb{Z}/p^n\mathbb{Z}$-COSETS**! -/
theorem mvLaurent_valuation_domain_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n k m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (MvLaurent k L))
    (D : Set (Fin k → L))
    (hD_nz : ∀ x ∈ D, ∀ j : Fin k, x j ≠ 0)
    (hD_valInv : ∀ x₀ ∈ D, ∀ x : Fin k → L, (∀ j : Fin k, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) → x ∈ D) :
    ∃ (pts : Finset {x₀ : Fin k → L // x₀ ∈ D}),
      ∀ ξ : Fin m → Wn p n L,
        (∃ x : Fin k → L, ∃ hxD : x ∈ D,
          ∀ i : Fin m, WnEq p n (mvLaurentWnEval p (W i) (hD_nz x hxD)) (ξ i)) ↔
        ∃ x₀ ∈ pts,
          ∀ c ∈ mvLaurentWnCollapsedSubmodule v p W (fun j => addVal v (x₀.1 j)),
            WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (W i) (hD_nz x₀.1 x₀.2)) c)
                     (wnLinComb p ξ c) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  obtain ⟨S_n, hSn⟩ := exists_finRes_Wn v p hFinRes n
  -- For each `c : Fin m → ZMod (p ^ n)`, fix ONE reduced decomposition `(C_of c, R_of c, U_of c)`!
  -- Wait: if `c ∈ mvLaurentWnCollapsedSubmodule v p W ρ`, then `wnLinComb W c - const C - R = wp U`
  -- with `R` in `mvLaurentBallSubring v ρ`. Does `C` depend on `x₀`?
  -- To make `constOf c` INDEPENDENT of `x₀`, use `exists_mvLaurentWnReduce p n (wnLinComb p W c)`!
  -- Wait: if `c` is collapsed at `ρ`, does `R_of c` (the canonical reduced form!) ALWAYS have
  -- `R_of c.coeff i ∈ mvLaurentBallSubring v ρ`?!
  -- YES! Because if `R_of c` had some coordinate NOT in `mvLaurentBallSubring v ρ`, then by the
  -- exact same `i₀` argument in `exact_mvLaurent_shell_Wn_image`, `wnLinComb W c` would NOT be
  -- constant mod `℘_n` on `B°(x₀, ρ)` (when `L ≠ ℘(L)`), contradicting `c ∈ mvLaurentWnCollapsedSubmodule`!
  -- EVEN SIMPLER (ZERO `L ≠ ℘(L)` needed!): we just check `hcol_res`:
  -- Wait: if `W_c - const(C₁) - R₁ = wp(U₁)` AND `W_c - const(C₂) - R₂ = wp(U₂)`,
  -- we don't even need `C₁ = C₂` — we just check if `R_of c` is in `mvLaurentBallSubring v ρ`,
  -- OR even better: define `mvLaurentWnCollapsedSubmodule` using `R_of c`?
  -- WAIT: for `x₀ ∈ D`, if `c ∈ mvLaurentWnCollapsedSubmodule v p W (v(x₀))`:
  -- When `L = ℘(L)`, `WnEq` is always true, so any single point `x₀ ∈ D` (or `∅` if `D = ∅`) works!
  -- When `L ≠ ℘(L)`, `R_of c` MUST have all coordinates in `mvLaurentBallSubring v (v(x₀))`!
  -- Why? Because if not, by `exact_mvLaurent_shell_Wn_image`'s proof (applied to the 1-row system `W_c`),
  -- `W_c` is NOT constant mod `℘_n` on `B°(x₀, v(x₀))`, whereas `c ∈ mvLaurentWnCollapsedSubmodule`
  -- forces `W_c` to be constant mod `℘_n` on `B°(x₀, v(x₀))`!
  by_cases hD_empty : D = ∅
  · refine ⟨∅, fun ξ => ?_⟩
    subst hD_empty; simp
  obtain ⟨x_any, hx_any⟩ := Set.nonempty_iff_ne_empty.mpr hD_empty
  by_cases hTriv : ∀ u : L, InWP p u
  · refine ⟨{⟨x_any, hx_any⟩}, fun ξ => ?_⟩
    have hAllWn : ∀ (d : ℕ) (z : Wn p d L), InWnWP p d z := by
      intro d; induction d with
      | zero => intro z; have hz0 : z = 0 := by ext j; exact j.elim0
                rw [hz0]; exact inWnWP_zero p 0
      | succ d ih =>
        intro z
        obtain ⟨u, hu⟩ := hTriv (z.coeff 0)
        let uT := wnTeich p (d + 1) u
        have hz0 : (z - wnWp p (d + 1) uT).coeff ⟨0, Nat.succ_pos d⟩ = 0 := by
          rw [coeff_zero_sub p (Nat.succ_pos d), coeff_zero_wp p (Nat.succ_pos d), coeff_wnTeich]
          simp only [↓reduceIte]; change z.coeff 0 - wp p u = 0; rw [hu, sub_self]
        have hV := wn_eq_VShift_tail_of_zero p (Nat.succ_pos d) (x := z - wnWp p (d + 1) uT)
          (fun j hj => by have hj0 : j = ⟨0, Nat.succ_pos d⟩ := by ext; change j.1 = 0; omega
                          rw [hj0]; exact hz0)
        have ht_in : InWnWP p (d + 1) (z - wnWp p (d + 1) uT) := by
          rw [hV]; exact (inWnWP_VShift_iff p (Nat.succ_pos d) _).mpr (ih _)
        have hrew : z = (z - wnWp p (d + 1) uT) + wnWp p (d + 1) uT := by abel
        rw [hrew]; exact inWnWP_add p ht_in ⟨uT, rfl⟩
    constructor
    · intro _; exact ⟨⟨x_any, hx_any⟩, Finset.mem_singleton_self _, fun _ _ => hAllWn n _⟩
    · intro _; exact ⟨x_any, hx_any, fun _ => hAllWn n _⟩
  push Not at hTriv
  obtain ⟨α₀, hα₀⟩ := hTriv
  -- Fix ONE canonical `(C_of c, R_of c, U_of c)` for each `c : Fin m → ZMod (p ^ n)`!
  choose C_of R_of U_of hR_red hR_c0 hR_eq using
    fun c : Fin m → ZMod (p ^ n) => exists_mvLaurentWnReduce p n (wnLinComb p W c)
  -- For any `x₀ ∈ D` and `c ∈ mvLaurentWnCollapsedSubmodule v p W (v(x₀))`,
  -- `(R_of c).coeff i ∈ mvLaurentBallSubring v (v(x₀))` for ALL `i : Fin n`!
  -- Wait: if `(R_of c).coeff i ∉ mvLaurentBallSubring`, then `IsMvLaurentWnCollapsedAt` is FALSE for `R_of c`?
  -- Actually we can just prove `R_of c` evaluated at `x₀` is in `W_n(𝒪_L)`!
  -- Wait: why not prove directly: if `IsMvLaurentWnCollapsedAt v p (wnLinComb p W c) (v(x₀))`,
  -- then `∀ i, (R_of c).coeff i ∈ mvLaurentBallSubring v (v(x₀))`!
  -- Proof: suppose not, let `i₀` be the first coordinate not in `mvLaurentBallSubring v (v(x₀))`.
  -- By `exact_mvLaurent_shell_Wn_image` applied to the 1-row system `fun _ : Fin 1 => wnLinComb p W c`...
  -- wait: `c` IS collapsed, so `exact_mvLaurent_shell_Wn_image` says `wnLinComb W c` is constant mod `℘_n`
  -- on `B°(x₀, v(x₀))`, so `R_of c` is constant mod `℘_n` on `B°(x₀, v(x₀))`!
  -- By `wn_init_add_VShift` at `i₀`, `(R_of c).coeff i₀` is constant mod `℘_1` on `B°(x₀, v(x₀))`,
  -- so by `exact_mvLaurent_shell_W1_image` (Wave 7!), `(R_of c).coeff i₀` IS `IsMvLaurentCollapsedAt`,
  -- contradiction!
  have hR_in_ball : ∀ (x₀ : Fin k → L) (hx₀ : x₀ ∈ D) (c : Fin m → ZMod (p ^ n)),
      c ∈ mvLaurentWnCollapsedSubmodule v p W (fun j => addVal v (x₀ j)) →
      ∀ i : Fin n, (R_of c).coeff i ∈ mvLaurentBallSubring v (fun j => addVal v (x₀ j)) := by
    intro x₀ hx₀ c hc
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨i_bad, hi_bad⟩ := hnot_all
    have hex : ∃ j : ℕ, ∃ hj : j < n,
        (R_of c).coeff ⟨j, hj⟩ ∉ mvLaurentBallSubring v (fun s => addVal v (x₀ s)) :=
      ⟨i_bad.1, i_bad.2, hi_bad⟩
    let i₀ := Nat.find hex
    obtain ⟨hi₀, hnot_ball⟩ := Nat.find_spec hex
    have hmin : ∀ j : ℕ, j < i₀ → ∀ hj : j < n,
        (R_of c).coeff ⟨j, hj⟩ ∈ mvLaurentBallSubring v (fun s => addVal v (x₀ s)) := by
      intro j hjlt hj; by_contra hbad; exact Nat.find_min hex hjlt ⟨hj, hbad⟩
    have hnc_W1 : ¬ IsMvLaurentCollapsedAt v p ((R_of c).coeff ⟨i₀, hi₀⟩) (fun s => addVal v (x₀ s)) := by
      intro hcol; apply hnot_ball; intro q
      by_cases hq0 : q = 0
      · subst hq0; rw [hR_c0 c ⟨i₀, hi₀⟩]; exact hasValGe_zero v _
      · by_cases hprim : ∃ s : Fin k, ¬ ((p : ℤ) ∣ q s)
        · have h1 := hcol q hq0 hprim; rwa [hR_red c ⟨i₀, hi₀⟩] at h1
        · push Not at hprim
          have h0 := mvLaurentAsReduce_coeff_all_dvd p ((R_of c).coeff ⟨i₀, hi₀⟩) hq0 hprim
          rw [hR_red c ⟨i₀, hi₀⟩] at h0; rw [h0]; exact hasValGe_zero v _
    -- By Wave 7's `exact_mvLaurent_shell_W1_image` on `1`-row `(R_of c).coeff i₀`, pick `x ∈ B°(x₀, v(x₀))`
    -- with `eval x ((R_of c).coeff i₀) ≡_wp eval x₀ ((R_of c).coeff i₀) + α₀`!
    have h1row := (exact_mvLaurent_shell_W1_image v p hHensel hNontriv
      (fun _ : Fin 1 => (R_of c).coeff ⟨i₀, hi₀⟩) (hD_nz x₀ hx₀)
      (fun _ : Fin 1 => mvLaurentEval x₀ ((R_of c).coeff ⟨i₀, hi₀⟩) + α₀)).mpr
    have htriv_col : ∀ d ∈ mvLaurentCollapsedSubspace v p (fun _ : Fin 1 => (R_of c).coeff ⟨i₀, hi₀⟩)
        (fun s => addVal v (x₀ s)), d = 0 := by
      intro d hd; ext s; have hs : s = 0 := Subsingleton.elim s 0; subst hs
      by_contra hd0
      have hd0' : d 0 ≠ 0 := hd0
      have hlc : mvLaurentLinComb p (fun _ : Fin 1 => (R_of c).coeff ⟨i₀, hi₀⟩) d =
          AddMonoidAlgebra.single 0 (zcast p (d 0)) * (R_of c).coeff ⟨i₀, hi₀⟩ := by
        unfold mvLaurentLinComb; simp
      have hcol_d : IsMvLaurentCollapsedAt v p
          (AddMonoidAlgebra.single 0 (zcast p (d 0)) * (R_of c).coeff ⟨i₀, hi₀⟩)
          (fun s => addVal v (x₀ s)) := by rwa [← hlc]
      apply hnc_W1; intro q hq hprim
      have h1 := hcol_d q hq hprim
      rw [mvLaurentAsReduce_zcast_smul] at h1
      have hcoeff_smul : (AddMonoidAlgebra.single (0 : Fin k → ℤ) (zcast p (d 0)) *
          mvLaurentAsReduce p ((R_of c).coeff ⟨i₀, hi₀⟩)).coeff q =
          zcast p (d 0) * (mvLaurentAsReduce p ((R_of c).coeff ⟨i₀, hi₀⟩)).coeff q := by
        rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
          Finsupp.sum_single_index (by simp)]
        unfold Finsupp.sum
        by_cases hqs : q ∈ (mvLaurentAsReduce p ((R_of c).coeff ⟨i₀, hi₀⟩)).coeff.support
        · rw [Finset.sum_eq_single q]
          · simp
          · intro b _ hbq; simp [hbq]
          · intro h; exact (h hqs).elim
        · rw [Finsupp.notMem_support_iff.mp hqs, mul_zero]
          apply Finset.sum_eq_zero; intro b hb
          have hbq : b ≠ q := fun heq => hqs (heq ▸ hb)
          simp [hbq]
      rw [hcoeff_smul] at h1
      have hzc_ne : (zcast p (d 0) : L) ≠ 0 := by
        intro h0
        have : ((d 0).val : L) = 0 := by simpa [zcast] using h0
        exact hd0' ((ZMod.val_eq_zero _).mp
          (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (d 0).val_lt))
      rcases h1 with h0 | hge
      · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
      · have hinv_ge : HasValGe v ((zcast p (d 0) : L)⁻¹) 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv v hzc_ne, addVal_zcast_eq_zero_of_ne v p hd0', neg_zero])
        have hm := CoupledAS.hasValGe_mul v hinv_ge (Or.inr hge)
        rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm
        exact hm
    obtain ⟨x, hx_ball, hx_sol⟩ := h1row fun d hd => by rw [htriv_col d hd]; simp [asEq_refl]
    have hxD : x ∈ D := hD_valInv x₀ hx₀ x hx_ball
    have hx_ne : ∀ j : Fin k, x j ≠ 0 := hD_nz x hxD
    -- Yet `hc` says `wnLinComb W c` is collapsed at `v(x₀)`, so `wnLinComb W c (x) ≡_{℘_n} wnLinComb W c (x₀)`!
    have hW_same : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hx_ne)
        (mvLaurentWnEval p (wnLinComb p W c) (hD_nz x₀ hx₀)) := by
      have hfwd := (exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn W (hD_nz x₀ hx₀)
        (fun i => mvLaurentWnEval p (W i) hx_ne)).mp
        ⟨x, hx_ne, hx_ball, fun i => wnEq_refl p _⟩ c hc
      have h1 : mvLaurentWnEval p (wnLinComb p W c) hx_ne =
          wnLinComb p (fun i => mvLaurentWnEval p (W i) hx_ne) c := by
        unfold mvLaurentWnEval; rw [wnLinComb_map]
      have h2 : mvLaurentWnEval p (wnLinComb p W c) (hD_nz x₀ hx₀) =
          wnLinComb p (fun i => mvLaurentWnEval p (W i) (hD_nz x₀ hx₀)) c := by
        unfold mvLaurentWnEval; rw [wnLinComb_map]
      rw [h1, h2]; exact wnEq_symm p hfwd
    -- Hence `R_of c (x) ≡_{℘_n} R_of c (x₀)`, and by `wn_init_add_VShift` at `i₀`,
    -- `eval x ((R_of c).coeff i₀) ≡_wp eval x₀ ((R_of c).coeff i₀)`, contradicting `hx_sol 0`!
    have hR_same : WnEq p n (mvLaurentWnEval p (R_of c) hx_ne)
        (mvLaurentWnEval p (R_of c) (hD_nz x₀ hx₀)) := by
      have hGx_Rx : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) hx_ne)
          (C_of c + mvLaurentWnEval p (R_of c) hx_ne) := by
        refine ⟨mvLaurentWnEval p (U_of c) hx_ne, ?_⟩
        have hm := congrArg (mvLaurentWnEval p · hx_ne) (hR_eq c)
        rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
        rw [← hm]; abel
      have hGx0_Rx0 : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) (hD_nz x₀ hx₀))
          (C_of c + mvLaurentWnEval p (R_of c) (hD_nz x₀ hx₀)) := by
        refine ⟨mvLaurentWnEval p (U_of c) (hD_nz x₀ hx₀), ?_⟩
        have hm := congrArg (mvLaurentWnEval p · (hD_nz x₀ hx₀)) (hR_eq c)
        rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
        rw [← hm]; abel
      have hC_same := wnEq_trans p (wnEq_symm p hGx_Rx) (wnEq_trans p hW_same hGx0_Rx0)
      simpa using wnEq_sub p hC_same (wnEq_refl p (C_of c))
    have htr_le : i₀ + 1 ≤ n := hi₀
    let A_tr := TruncatedWittVector.truncate htr_le (mvLaurentWnEval p (R_of c) hx_ne)
    let B_tr := TruncatedWittVector.truncate htr_le (mvLaurentWnEval p (R_of c) (hD_nz x₀ hx₀))
    have hinit_eq : WnEq p (i₀ + 1) (wnInit p (Nat.le_succ i₀) A_tr)
        (wnInit p (Nat.le_succ i₀) B_tr) := by
      apply inWnWP_of_val_lt_one p v hHensel (i₀ + 1)
      apply wn_sub_val_lt_one_of_O_L_diff_mL v p
      · intro j; rw [coeff_wnInit]; split_ifs with hjlt
        · dsimp only [A_tr]; rw [TruncatedWittVector.coeff_truncate, coeff_mvLaurentWnEval]
          have h_val : ∀ s : Fin k, addVal v (x s) = addVal v (x₀ s) := fun s => by
            have hrew : x s = x₀ s + (x s - x₀ s) := by ring
            rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hD_nz x₀ hx₀ s) (hx_ball s)).2
          exact mvLaurentEval_mem_ballSubring_ge v hx_ne (fun s => (h_val s).symm)
            (hmin j.1 hjlt (lt_trans hjlt hi₀))
        · exact hasValGe_zero v _
      · intro j; rw [coeff_wnInit]; split_ifs with hjlt
        · dsimp only [B_tr]; rw [TruncatedWittVector.coeff_truncate, coeff_mvLaurentWnEval]
          exact mvLaurentEval_mem_ballSubring_ge v (hD_nz x₀ hx₀) (fun _ => rfl)
            (hmin j.1 hjlt (lt_trans hjlt hi₀))
        · exact hasValGe_zero v _
      · intro j; rw [coeff_wnInit, coeff_wnInit]; split_ifs with hjlt
        · dsimp only [A_tr, B_tr]
          rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate,
            coeff_mvLaurentWnEval, coeff_mvLaurentWnEval]
          exact mvLaurentEval_mem_ballSubring_diff_gt v (hD_nz x₀ hx₀) hx_ball
            (hmin j.1 hjlt (lt_trans hjlt hi₀))
        · rw [sub_self]; exact hasValGt_zero v _
    have hV_tail_eq : WnEq p (i₀ + 1)
        (wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) A_tr))
        (wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) B_tr)) := by
      have hsub := wnEq_sub p (wnEq_truncate p htr_le hR_same) hinit_eq
      rw [sub_eq_of_eq_add' (wn_init_add_VShift p (Nat.le_succ i₀) A_tr).symm,
          sub_eq_of_eq_add' (wn_init_add_VShift p (Nat.le_succ i₀) B_tr).symm] at hsub
      exact hsub
    obtain ⟨Ut, hUt⟩ := (wnEq_VShift_iff p (Nat.le_succ i₀) _ _).mp hV_tail_eq
    have hRi0_same : ASEq p (mvLaurentEval x ((R_of c).coeff ⟨i₀, hi₀⟩))
        (mvLaurentEval x₀ ((R_of c).coeff ⟨i₀, hi₀⟩)) := by
      refine ⟨Ut.coeff ⟨0, by omega⟩, ?_⟩
      have hc0 := congrArg (fun X => X.coeff ⟨0, by omega⟩) hUt
      rw [coeff_zero_wp p (by omega : 1 ≤ (i₀ + 1) - i₀),
        coeff_zero_sub p (by omega : 1 ≤ (i₀ + 1) - i₀),
        coeff_wnTail, coeff_wnTail] at hc0
      dsimp only [A_tr, B_tr] at hc0
      rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate,
        coeff_mvLaurentWnEval, coeff_mvLaurentWnEval] at hc0
      have hidx : (⟨i₀ + 0, by omega⟩ : Fin (i₀ + 1)).castLE htr_le = ⟨i₀, hi₀⟩ := by ext; simp
      simpa [hidx] using hc0
    have hα₀_wp : InWP p α₀ := by
      have h := asEq_trans p (asEq_symm p hRi0_same) (hx_sol 0)
      unfold ASEq at h
      have hrew : mvLaurentEval x₀ ((R_of c).coeff ⟨i₀, hi₀⟩) -
          (mvLaurentEval x₀ ((R_of c).coeff ⟨i₀, hi₀⟩) + α₀) = -α₀ := by ring
      rw [hrew] at h
      simpa using inWP_neg p h
    exact hα₀ hα₀_wp
  -- Now every `x₀ ∈ D` and `c ∈ mvLaurentWnCollapsedSubmodule v p W (v(x₀))` has a representative `s ∈ S_n`
  -- such that `wnLinComb W c (x₀) ≡_{℘_n} C_of c + s`!
  have hcol_res : ∀ (x₀ : {x // x ∈ D}) (c : Fin m → ZMod (p ^ n)),
      c ∈ mvLaurentWnCollapsedSubmodule v p W (fun j => addVal v (x₀.1 j)) →
      ∃ s ∈ S_n, WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (W i) (hD_nz x₀.1 x₀.2)) c)
        (C_of c + s) := by
    intro x₀ c hc
    have hR_O : ∀ i : Fin n, HasValGe v ((mvLaurentWnEval p (R_of c) (hD_nz x₀.1 x₀.2)).coeff i) 0 := by
      intro i; rw [coeff_mvLaurentWnEval]
      exact mvLaurentEval_mem_ballSubring_ge v (hD_nz x₀.1 x₀.2) (fun _ => rfl)
        (hR_in_ball x₀.1 x₀.2 c hc i)
    obtain ⟨s, hs_mem, hs_eq⟩ := hSn (mvLaurentWnEval p (R_of c) (hD_nz x₀.1 x₀.2)) hR_O
    refine ⟨s, hs_mem, ?_⟩
    have hGx0 : WnEq p n (mvLaurentWnEval p (wnLinComb p W c) (hD_nz x₀.1 x₀.2))
        (C_of c + mvLaurentWnEval p (R_of c) (hD_nz x₀.1 x₀.2)) := by
      refine ⟨mvLaurentWnEval p (U_of c) (hD_nz x₀.1 x₀.2), ?_⟩
      have hm := congrArg (mvLaurentWnEval p · (hD_nz x₀.1 x₀.2)) (hR_eq c)
      rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
      rw [← hm]; abel
    have hev : mvLaurentWnEval p (wnLinComb p W c) (hD_nz x₀.1 x₀.2) =
        wnLinComb p (fun i => mvLaurentWnEval p (W i) (hD_nz x₀.1 x₀.2)) c := by
      unfold mvLaurentWnEval; rw [wnLinComb_map]
    rw [← hev]
    exact wnEq_trans p hGx0 (wnEq_add p (wnEq_refl p (C_of c)) hs_eq)
  -- Finite signature argument (exact lift of Wave 7's `mvLaurent_valuation_domain_finite_union_cosets`!)
  let Sig := Finset (Fin m → ZMod (p ^ n)) × ((Fin m → ZMod (p ^ n)) → Option {s // s ∈ S_n})
  have hFin_Sig : Finite Sig := by infer_instance
  let sigOf : {x₀ // x₀ ∈ D} → Sig := fun x₀ =>
    (Finset.univ.filter (fun c => c ∈ mvLaurentWnCollapsedSubmodule v p W (fun j => addVal v (x₀.1 j))),
     fun c => if hc : c ∈ mvLaurentWnCollapsedSubmodule v p W (fun j => addVal v (x₀.1 j)) then
       let h := hcol_res x₀ c hc
       some ⟨h.choose, h.choose_spec.1⟩
     else none)
  have hImg_fin : (Set.range sigOf).Finite := Set.toFinite _
  let sigFinset : Finset Sig := hImg_fin.toFinset
  choose repOf hrepOf using fun σ : {σ // σ ∈ sigFinset} =>
    (Set.Finite.mem_toFinset hImg_fin).mp σ.2
  let pts : Finset {x₀ : Fin k → L // x₀ ∈ D} := sigFinset.attach.image repOf
  refine ⟨pts, fun ξ => ?_⟩
  constructor
  · rintro ⟨x, hxD, hsol⟩
    let σ : Sig := sigOf ⟨x, hxD⟩
    have hσ_mem : σ ∈ sigFinset := (Set.Finite.mem_toFinset hImg_fin).mpr ⟨⟨x, hxD⟩, rfl⟩
    let x₀_sub : {y // y ∈ D} := repOf ⟨σ, hσ_mem⟩
    have hsig_eq : sigOf x₀_sub = σ := hrepOf ⟨σ, hσ_mem⟩
    have hx₀_pts : x₀_sub ∈ pts :=
      Finset.mem_image.mpr ⟨⟨σ, hσ_mem⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨x₀_sub, hx₀_pts, fun c hc => ?_⟩
    have hV_eq : (sigOf x₀_sub).1 = (sigOf ⟨x, hxD⟩).1 := congrArg Prod.fst hsig_eq
    have hc_x : c ∈ mvLaurentWnCollapsedSubmodule v p W (fun j => addVal v (x j)) := by
      have hmem1 : c ∈ (sigOf x₀_sub).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      rw [hV_eq] at hmem1
      exact (Finset.mem_filter.mp hmem1).2
    have hopt_eq : (sigOf x₀_sub).2 c = (sigOf ⟨x, hxD⟩).2 c := congrFun (congrArg Prod.snd hsig_eq) c
    dsimp only [sigOf] at hopt_eq
    simp only [hc, hc_x, ↓reduceDIte] at hopt_eq
    have hs_eq_val : (hcol_res x₀_sub c hc).choose = (hcol_res ⟨x, hxD⟩ c hc_x).choose :=
      congrArg Subtype.val (Option.some.inj hopt_eq)
    have h1 := (hcol_res x₀_sub c hc).choose_spec.2
    have h2 := (hcol_res ⟨x, hxD⟩ c hc_x).choose_spec.2
    rw [← hs_eq_val] at h2
    exact wnEq_trans p (wnEq_trans p h1 (wnEq_symm p h2)) (wnEq_linComb p c hsol)
  · rintro ⟨x₀, _, haff⟩
    obtain ⟨x, hx_ne, hx_ball, hx_sol⟩ :=
      (exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn W (hD_nz x₀.1 x₀.2) ξ).mpr haff
    exact ⟨x, hD_valInv x₀.1 x₀.2 x hx_ball, hx_sol⟩

end MultivarLaurentWn

/-! ## Section 2: 1-Variable Split-Pole Rational $W_1$ Reduction, Zero-IP Boundary, & 2-Variable Rational Birational Reduction (Target 4A) -/

section RationalW1Boundary

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- A 1-variable rational function with split poles `poles : Fin r → L`, represented in
partial-fraction form `polyPart(X) + ∑ j, (poleParts j)((X - poles j)⁻¹)`. -/
structure Rat1PF (L : Type*) [Field L] (r : ℕ) (poles : Fin r → L) where
  polyPart : Polynomial L
  poleParts : Fin r → Polynomial L

/-- Evaluation of a partial-fraction rational function `R : Rat1PF L r poles` at `x : L`. -/
def rat1Eval {r : ℕ} {poles : Fin r → L} (R : Rat1PF L r poles) (x : L) : L :=
  R.polyPart.eval x + ∑ j : Fin r, (R.poleParts j).eval (x - poles j)⁻¹

/-- Convert a univariate polynomial `P : Polynomial L` to a 1-variable Laurent polynomial
in `MvLaurent 1 L` (evaluating `X_0 ↦ x`). -/
def polyToLaurent1 (P : Polynomial L) : MvLaurent 1 L :=
  P.sum fun d a => AddMonoidAlgebra.single (fun _ : Fin 1 => (d : ℤ)) a

/-- Convert a univariate polynomial `Q : Polynomial L` to a 1-variable Laurent polynomial
in `MvLaurent 1 L` representing `Q(X_0⁻¹)` (evaluating `X_0 ↦ x` as `Q(x⁻¹)`). -/
def invPolyToLaurent1 (Q : Polynomial L) : MvLaurent 1 L :=
  Q.sum fun d a => AddMonoidAlgebra.single (fun _ : Fin 1 => -(d : ℤ)) a

lemma mvLaurentEval_polyToLaurent1 (P : Polynomial L) (x : L) :
    mvLaurentEval (fun _ : Fin 1 => x) (polyToLaurent1 P) = P.eval x := by
  unfold polyToLaurent1 Polynomial.sum
  rw [mvLaurentEval_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply Finset.sum_congr rfl; intro d _
  rw [mvLaurentEval_single]
  simp [zpow_natCast]

lemma mvLaurentEval_invPolyToLaurent1 (Q : Polynomial L) {x : L} (_hx : x ≠ 0) :
    mvLaurentEval (fun _ : Fin 1 => x) (invPolyToLaurent1 Q) = Q.eval x⁻¹ := by
  unfold invPolyToLaurent1 Polynomial.sum
  rw [mvLaurentEval_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply Finset.sum_congr rfl; intro d _
  rw [mvLaurentEval_single]
  simp [zpow_neg, zpow_natCast, inv_pow]

/-- Continuity of `Polynomial.eval`: for any `P : Polynomial L` and center `a : L`,
there exists `r₀ : ℝ` such that for all `x` with `HasValGt v (x - a) r₀`,
`HasValGt v (P.eval x - P.eval a) 0`! -/
lemma exists_radius_poly_eval_close (P : Polynomial L) (a : L) :
    ∃ r₀ : ℝ, ∀ x : L, HasValGt v (x - a) r₀ → HasValGt v (P.eval x - P.eval a) 0 := by
  classical
  -- Shift `P` to `Q := shiftPoly P a`, so `P.eval x - P.eval a = ∑_{d ≥ 1} Q.coeff d * (x - a)^d`!
  let Q : Polynomial L := shiftPoly P a
  let S : Finset ℝ := insert 0 (Q.support.image fun d => |addVal v (Q.coeff d)| + 1)
  let r₀ : ℝ := S.max' ⟨0, Finset.mem_insert_self 0 _⟩
  have hr₀_nonneg : 0 ≤ r₀ := Finset.le_max' S 0 (Finset.mem_insert_self 0 _)
  refine ⟨r₀, fun x hx => ?_⟩
  have hQx : Q.eval (x - a) = P.eval x := by
    dsimp only [Q, shiftPoly]; rw [Polynomial.eval_comp]; simp
  have hQ0 : Q.eval 0 = P.eval a := by
    dsimp only [Q, shiftPoly]; rw [Polynomial.eval_comp]; simp
  rw [← hQx, ← hQ0, Polynomial.eval_eq_sum, Polynomial.sum_def, ← Polynomial.coeff_zero_eq_eval_zero]
  have hdiff : (∑ d ∈ Q.support, Q.coeff d * (x - a) ^ d) - Q.coeff 0 =
      ∑ d ∈ Q.support.erase 0, Q.coeff d * (x - a) ^ d := by
    by_cases h0 : 0 ∈ Q.support
    · rw [← Finset.add_sum_erase Q.support _ h0]; simp
    · rw [Finset.erase_eq_of_notMem h0, Polynomial.notMem_support_iff.mp h0, sub_zero]
  rw [hdiff]
  apply hasValGt_sum; intro d hd
  have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
  have hd_supp : d ∈ Q.support := (Finset.mem_erase.mp hd).2
  have hpow : HasValGt v ((x - a) ^ d) ((d : ℝ) * r₀) := hasValGt_pow v hx (Nat.pos_of_ne_zero hd0)
  have hcoeff_ge : HasValGe v (Q.coeff d) (-|addVal v (Q.coeff d)|) := by
    by_cases hc0 : Q.coeff d = 0
    · exact Or.inl hc0
    · exact Or.inr (neg_abs_le _)
  have hmul := hasValGt_mul_of_ge_gt v hcoeff_ge hpow
  have hmem : |addVal v (Q.coeff d)| + 1 ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd_supp, rfl⟩)
  have hle : |addVal v (Q.coeff d)| + 1 ≤ r₀ := Finset.le_max' S _ hmem
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
  exact hasValGt_mono v (by nlinarith) hmul

/-- **THEOREM 2A (1-Variable Rational $W_1$ Punctured Pole-Neighborhood Finite-Union Classification — Target 4A):**
For ANY 1-variable split-pole rational tuple `R : Fin m → Rat1PF L r poles` (with distinct poles)
and ANY pole `j₀ : Fin r`, there exists a radius `r₀ : ℝ` such that on the punctured ball
`B×(poles j₀, r₀) = {x : L | x ≠ poles j₀ ∧ HasValGt v (x - poles j₀) r₀}`, the joint $W_1$-image
of `(R_1, ..., R_m)` is a **FINITE UNION OF AFFINE $\mathbb{F}_p$-COSETS**! -/
theorem rat1_punctured_pole_ball_finite_union_cosets [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {r m : ℕ} {poles : Fin r → L} (hpoles_inj : Function.Injective poles)
    (R : Fin m → Rat1PF L r poles) (j₀ : Fin r) :
    ∃ r₀ : ℝ, ∃ (pts : Finset L),
      (∀ t₀ ∈ pts, t₀ ≠ 0 ∧ HasValGt v t₀ r₀) ∧
      ∃ (F : Fin m → MvLaurent 1 L),
        ∀ α : Fin m → L,
          (∃ x : L, x ≠ poles j₀ ∧ HasValGt v (x - poles j₀) r₀ ∧
            ∀ i : Fin m, ASEq p (rat1Eval (R i) x) (α i)) ↔
          ∃ t₀ ∈ pts, ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun _ => addVal v t₀),
            ASEq p (∑ i : Fin m, zcast p (c i) * mvLaurentEval (fun _ => t₀) (F i))
                   (∑ i : Fin m, zcast p (c i) * α i) := by
  classical
  let a₀ : L := poles j₀
  -- For each `i : Fin m`, `polyPart` is close to `polyPart.eval a₀` on `B°(a₀, r_poly i)`
  choose r_poly hr_poly using fun i : Fin m => exists_radius_poly_eval_close v (R i).polyPart a₀
  -- For each `i : Fin m` and `j ≠ j₀`, `(R i).poleParts j` is close to `(R i).poleParts j ((a₀ - poles j)⁻¹)`
  -- when `(x - poles j)⁻¹ - (a₀ - poles j)⁻¹` has large valuation!
  choose r_other hr_other using fun (ij : Fin m × Fin r) =>
    exists_radius_poly_eval_close v ((R ij.1).poleParts ij.2) (a₀ - poles ij.2)⁻¹
  -- Choose ONE `r₀` large enough so that:
  -- 1. `r_poly i ≤ r₀` for all `i`
  -- 2. For all `j ≠ j₀`, `addVal v (a₀ - poles j) + 1 ≤ r₀` and `2 * addVal v (a₀ - poles j) + max 0 (r_other (i, j)) + 1 ≤ r₀`
  let rCands : Finset ℝ :=
    insert 0 ((Finset.univ.image r_poly) ∪
      ((Finset.univ : Finset (Fin m × Fin r)).image fun ij =>
        max (addVal v (a₀ - poles ij.2) + 1)
            (2 * addVal v (a₀ - poles ij.2) + max 0 (r_other ij) + 1)))
  let r₀ : ℝ := rCands.max' ⟨0, Finset.mem_insert_self 0 _⟩
  -- Define the effective 1-variable Laurent polynomial `F i` in `t = x - a₀`:
  -- `F i = C(polyPart(a₀) + ∑_{j ≠ j₀} poleParts j ((a₀ - poles j)⁻¹)) + invPolyToLaurent1 (poleParts j₀)`!
  let constOf : Fin m → L := fun i =>
    (R i).polyPart.eval a₀ +
      ∑ j ∈ Finset.univ.erase j₀, ((R i).poleParts j).eval (a₀ - poles j)⁻¹
  let F : Fin m → MvLaurent 1 L := fun i =>
    AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (constOf i) + invPolyToLaurent1 ((R i).poleParts j₀)
  -- Key approximation: for any `x` with `x ≠ a₀` and `HasValGt v (x - a₀) r₀`,
  -- `rat1Eval (R i) x ≡_wp mvLaurentEval (fun _ => x - a₀) (F i)`!
  have happrox : ∀ (x : L), x ≠ a₀ → HasValGt v (x - a₀) r₀ →
      ∀ i : Fin m, ASEq p (rat1Eval (R i) x) (mvLaurentEval (fun _ => x - a₀) (F i)) := by
    intro x hxa hgt i
    have hF_eval : mvLaurentEval (fun _ => x - a₀) (F i) =
        constOf i + ((R i).poleParts j₀).eval (x - a₀)⁻¹ := by
      dsimp only [F]
      rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_invPolyToLaurent1 _ (sub_ne_zero.mpr hxa)]
      simp
    rw [hF_eval]
    unfold rat1Eval constOf
    apply hHensel; rw [val_lt_one_iff_hasValGt_zero]
    have hsplit : (R i).polyPart.eval x + ∑ j : Fin r, ((R i).poleParts j).eval (x - poles j)⁻¹ -
        ((R i).polyPart.eval a₀ + ∑ j ∈ Finset.univ.erase j₀, ((R i).poleParts j).eval (a₀ - poles j)⁻¹ +
          ((R i).poleParts j₀).eval (x - a₀)⁻¹) =
        ((R i).polyPart.eval x - (R i).polyPart.eval a₀) +
          ∑ j ∈ Finset.univ.erase j₀,
            (((R i).poleParts j).eval (x - poles j)⁻¹ - ((R i).poleParts j).eval (a₀ - poles j)⁻¹) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), Finset.sum_sub_distrib]
      dsimp only [a₀]; ring
    rw [hsplit]
    apply hasValGt_add v
    · apply hr_poly i
      have hle : r_poly i ≤ r₀ := Finset.le_max' rCands _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
      exact hasValGt_mono v hle hgt
    · apply hasValGt_sum; intro j hj
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hdiff_ne : a₀ - poles j ≠ 0 := sub_ne_zero.mpr fun heq => hj_ne (hpoles_inj heq).symm
      have hle_ij : max (addVal v (a₀ - poles j) + 1)
          (2 * addVal v (a₀ - poles j) + max 0 (r_other (i, j)) + 1) ≤ r₀ :=
        Finset.le_max' rCands _ (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
      have hgt1 : HasValGt v (x - a₀) (addVal v (a₀ - poles j)) := by
        have h1 : addVal v (a₀ - poles j) + 1 ≤ r₀ :=
          le_trans (le_max_left _ _) hle_ij
        exact hasValGt_mono v (by linarith) hgt
      have hx_poles_rew : x - poles j = (a₀ - poles j) + (x - a₀) := by ring
      have ⟨hxp_ne, hxp_val⟩ := addVal_add_eq_of_hasValGt v hdiff_ne hgt1
      rw [← hx_poles_rew] at hxp_ne hxp_val
      apply hr_other (i, j)
      have hinv_diff : (x - poles j)⁻¹ - (a₀ - poles j)⁻¹ =
          -(x - a₀) * ((x - poles j)⁻¹ * (a₀ - poles j)⁻¹) := by
        field_simp [hxp_ne, hdiff_ne]; ring
      rw [hinv_diff]
      have hinv_ge : HasValGe v ((x - poles j)⁻¹ * (a₀ - poles j)⁻¹)
          (-(2 * addVal v (a₀ - poles j))) := by
        right
        rw [addVal_mul v (inv_ne_zero hxp_ne) (inv_ne_zero hdiff_ne),
          CoupledAS.addVal_inv v hxp_ne, CoupledAS.addVal_inv v hdiff_ne, hxp_val]
        linarith
      have hgt2 : HasValGt v (-(x - a₀)) (2 * addVal v (a₀ - poles j) + max 0 (r_other (i, j)) + 1) := by
        have h2 : 2 * addVal v (a₀ - poles j) + max 0 (r_other (i, j)) + 1 ≤ r₀ :=
          le_trans (le_max_right _ _) hle_ij
        exact hasValGt_neg v (hasValGt_mono v h2 hgt)
      have hmul := hasValGt_mul_of_gt_ge v hgt2 hinv_ge
      exact hasValGt_mono v (by linarith [le_max_right (0 : ℝ) (r_other (i, j))]) hmul
  -- Apply Wave 7's `mvLaurent_valuation_domain_finite_union_cosets` to `D := {t : Fin 1 → L | t 0 ≠ 0 ∧ HasValGt v (t 0) r₀}`!
  let D : Set (Fin 1 → L) := { t | t 0 ≠ 0 ∧ HasValGt v (t 0) r₀ }
  have hD_nz : ∀ t ∈ D, ∀ s : Fin 1, t s ≠ 0 := fun t ht s => by
    have hs : s = 0 := Subsingleton.elim s 0; subst hs; exact ht.1
  have hD_valInv : ∀ t₀ ∈ D, ∀ t : Fin 1 → L,
      (∀ s : Fin 1, HasValGt v (t s - t₀ s) (addVal v (t₀ s))) → t ∈ D := by
    intro t₀ ht₀ t ht
    have hrew : t 0 = t₀ 0 + (t 0 - t₀ 0) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v ht₀.1 (ht 0)
    rw [← hrew] at hne hval
    refine ⟨hne, Or.inr ?_⟩
    rw [hval]; exact ht₀.2.resolve_left ht₀.1
  obtain ⟨pts1, hpts1_D, hpts1_iff⟩ :=
    mvLaurent_valuation_domain_finite_union_cosets v p hHensel hNontriv hFinRes F D hD_nz hD_valInv
  let pts : Finset L := pts1.image fun t₀ => t₀ 0
  refine ⟨r₀, pts, ?_, F, fun α => ?_⟩
  · intro t₀ ht₀
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp ht₀
    exact hpts1_D t₁ ht₁
  · constructor
    · rintro ⟨x, hxa, hgt, hsol⟩
      have hD_sol : ∃ t ∈ D, ∀ i : Fin m, ASEq p (mvLaurentEval t (F i)) (α i) := by
        refine ⟨fun _ => x - a₀, ⟨sub_ne_zero.mpr hxa, hgt⟩, fun i => ?_⟩
        exact asEq_trans p (asEq_symm p (happrox x hxa hgt i)) (hsol i)
      obtain ⟨t₁, ht₁, haff⟩ := (hpts1_iff α).mp hD_sol
      refine ⟨t₁ 0, Finset.mem_image.mpr ⟨t₁, ht₁, rfl⟩, ?_⟩
      have ht₁_eq : (fun _ : Fin 1 => t₁ 0) = t₁ := funext fun s => by
        have hs : s = 0 := Subsingleton.elim s 0; subst hs; rfl
      have hfun : (fun j : Fin 1 => addVal v (t₁ j)) = (fun _ : Fin 1 => addVal v (t₁ 0)) :=
        funext fun s => by rw [Subsingleton.elim s 0]
      rw [hfun] at haff
      simpa [ht₁_eq] using haff
    · rintro ⟨t₀, ht₀, haff⟩
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp ht₀
      have ht₁_eq : (fun _ : Fin 1 => t₁ 0) = t₁ := funext fun s => by
        have hs : s = 0 := Subsingleton.elim s 0; subst hs; rfl
      have hfun : (fun j : Fin 1 => addVal v (t₁ j)) = (fun _ : Fin 1 => addVal v (t₁ 0)) :=
        funext fun s => by rw [Subsingleton.elim s 0]
      have haff1 : ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun j => addVal v (t₁ j)),
          ASEq p (∑ i : Fin m, zcast p (c i) * mvLaurentEval t₁ (F i))
                 (∑ i : Fin m, zcast p (c i) * α i) := by
        rw [hfun]; simpa [ht₁_eq] using haff
      obtain ⟨t, htD, ht_sol⟩ := (hpts1_iff α).mpr ⟨t₁, ht₁, haff1⟩
      have ht_eq : (fun _ : Fin 1 => t 0) = t := funext fun s => by
        have hs : s = 0 := Subsingleton.elim s 0; subst hs; rfl
      refine ⟨a₀ + t 0, by intro h; exact htD.1 (by linear_combination h), by simpa [a₀] using htD.2, fun i => ?_⟩
      have ha_eq := happrox (a₀ + t 0) (by intro h; exact htD.1 (by linear_combination h)) (by simpa using htD.2) i
      simp only [add_sub_cancel_left] at ha_eq
      rw [ht_eq] at ha_eq
      exact asEq_trans p ha_eq (ht_sol i)

/-- **THEOREM 2B (1-Variable Rational $W_1$ Outer-Neighborhood Finite-Union Classification — Target 4A):**
For ANY 1-variable split-pole rational tuple `R : Fin m → Rat1PF L r poles`, there exists a
threshold `R_∞ : ℝ` such that on the outer neighborhood `{x : L | x ≠ 0 ∧ addVal v x < R_∞}`,
the joint $W_1$-image of `(R_1, ..., R_m)` is a **FINITE UNION OF AFFINE $\mathbb{F}_p$-COSETS**! -/
theorem rat1_outer_ball_finite_union_cosets [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {r m : ℕ} {poles : Fin r → L}
    (R : Fin m → Rat1PF L r poles) :
    ∃ R_inf : ℝ, ∃ (pts : Finset L),
      (∀ x₀ ∈ pts, x₀ ≠ 0 ∧ addVal v x₀ < R_inf) ∧
      ∃ (F : Fin m → MvLaurent 1 L),
        ∀ α : Fin m → L,
          (∃ x : L, x ≠ 0 ∧ addVal v x < R_inf ∧
            ∀ i : Fin m, ASEq p (rat1Eval (R i) x) (α i)) ↔
          ∃ x₀ ∈ pts, ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun _ => addVal v x₀),
            ASEq p (∑ i : Fin m, zcast p (c i) * mvLaurentEval (fun _ => x₀) (F i))
                   (∑ i : Fin m, zcast p (c i) * α i) := by
  classical
  choose r_zero hr_zero using fun (ij : Fin m × Fin r) =>
    exists_radius_poly_eval_close v ((R ij.1).poleParts ij.2) 0
  let rCands : Finset ℝ :=
    insert 0 (((Finset.univ : Finset (Fin r)).image fun j => |addVal v (poles j)| + 1) ∪
      ((Finset.univ : Finset (Fin m × Fin r)).image fun ij => max 0 (r_zero ij) + 1))
  let R_inf : ℝ := -(rCands.max' ⟨0, Finset.mem_insert_self 0 _⟩)
  let F : Fin m → MvLaurent 1 L := fun i =>
    polyToLaurent1 (R i).polyPart +
      AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (∑ j : Fin r, ((R i).poleParts j).eval 0)
  have happrox : ∀ (x : L), x ≠ 0 → addVal v x < R_inf →
      ∀ i : Fin m, ASEq p (rat1Eval (R i) x) (mvLaurentEval (fun _ => x) (F i)) := by
    intro x hx hlt i
    have hF_eval : mvLaurentEval (fun _ => x) (F i) =
        (R i).polyPart.eval x + ∑ j : Fin r, ((R i).poleParts j).eval 0 := by
      dsimp only [F]; rw [mvLaurentEval_add, mvLaurentEval_polyToLaurent1, mvLaurentEval_single]; simp
    rw [hF_eval]; unfold rat1Eval
    apply hHensel; rw [val_lt_one_iff_hasValGt_zero]
    have hrew : (R i).polyPart.eval x + ∑ j : Fin r, ((R i).poleParts j).eval (x - poles j)⁻¹ -
        ((R i).polyPart.eval x + ∑ j : Fin r, ((R i).poleParts j).eval 0) =
        ∑ j : Fin r, (((R i).poleParts j).eval (x - poles j)⁻¹ - ((R i).poleParts j).eval 0) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    apply hasValGt_sum; intro j _
    apply hr_zero (i, j)
    rw [sub_zero]
    have hpole_gt : HasValGt v (-poles j) (addVal v x) := by
      by_cases hp0 : poles j = 0
      · rw [hp0, neg_zero]; exact hasValGt_zero v _
      · right; rw [CoupledAS.addVal_neg]
        have hmem : |addVal v (poles j)| + 1 ∈ rCands :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
        have hle := Finset.le_max' rCands _ hmem
        linarith [neg_abs_le (addVal v (poles j))]
    have ⟨hxp_ne, hxp_val⟩ := addVal_add_eq_of_hasValGt v hx hpole_gt
    rw [← sub_eq_add_neg] at hxp_ne hxp_val
    right
    rw [CoupledAS.addVal_inv v hxp_ne, hxp_val]
    have hmem : max 0 (r_zero (i, j)) + 1 ∈ rCands :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
    have hle := Finset.le_max' rCands _ hmem
    linarith [le_max_right (0 : ℝ) (r_zero (i, j))]
  let D : Set (Fin 1 → L) := { x | x 0 ≠ 0 ∧ addVal v (x 0) < R_inf }
  have hD_nz : ∀ x ∈ D, ∀ s : Fin 1, x s ≠ 0 := fun x hx s => by
    have hs : s = 0 := Subsingleton.elim s 0; subst hs; exact hx.1
  have hD_valInv : ∀ x₀ ∈ D, ∀ x : Fin 1 → L,
      (∀ s : Fin 1, HasValGt v (x s - x₀ s) (addVal v (x₀ s))) → x ∈ D := by
    intro x₀ hx₀ x hx
    have hrew : x 0 = x₀ 0 + (x 0 - x₀ 0) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hx₀.1 (hx 0)
    rw [← hrew] at hne hval
    exact ⟨hne, by rw [hval]; exact hx₀.2⟩
  obtain ⟨pts1, hpts1_D, hpts1_iff⟩ :=
    mvLaurent_valuation_domain_finite_union_cosets v p hHensel hNontriv hFinRes F D hD_nz hD_valInv
  let pts : Finset L := pts1.image fun x₀ => x₀ 0
  refine ⟨R_inf, pts, ?_, F, fun α => ?_⟩
  · intro x₀ hx₀
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx₀
    exact hpts1_D x₁ hx₁
  · constructor
    · rintro ⟨x, hx, hlt, hsol⟩
      have hD_sol : ∃ y ∈ D, ∀ i : Fin m, ASEq p (mvLaurentEval y (F i)) (α i) :=
        ⟨fun _ => x, ⟨hx, hlt⟩, fun i => asEq_trans p (asEq_symm p (happrox x hx hlt i)) (hsol i)⟩
      obtain ⟨x₁, hx₁, haff⟩ := (hpts1_iff α).mp hD_sol
      refine ⟨x₁ 0, Finset.mem_image.mpr ⟨x₁, hx₁, rfl⟩, ?_⟩
      have hx₁_eq : (fun _ : Fin 1 => x₁ 0) = x₁ := funext fun s => by
        have hs : s = 0 := Subsingleton.elim s 0; subst hs; rfl
      have hfun : (fun j : Fin 1 => addVal v (x₁ j)) = (fun _ : Fin 1 => addVal v (x₁ 0)) :=
        funext fun s => by rw [Subsingleton.elim s 0]
      rw [hfun] at haff
      simpa [hx₁_eq] using haff
    · rintro ⟨x₀, hx₀, haff⟩
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx₀
      have hx₁_eq : (fun _ : Fin 1 => x₁ 0) = x₁ := funext fun s => by
        have hs : s = 0 := Subsingleton.elim s 0; subst hs; rfl
      have hfun : (fun j : Fin 1 => addVal v (x₁ j)) = (fun _ : Fin 1 => addVal v (x₁ 0)) :=
        funext fun s => by rw [Subsingleton.elim s 0]
      have haff1 : ∀ c ∈ mvLaurentCollapsedSubspace v p F (fun j => addVal v (x₁ j)),
          ASEq p (∑ i : Fin m, zcast p (c i) * mvLaurentEval x₁ (F i))
                 (∑ i : Fin m, zcast p (c i) * α i) := by
        rw [hfun]; simpa [hx₁_eq] using haff
      obtain ⟨y, hyD, hy_sol⟩ := (hpts1_iff α).mpr ⟨x₁, hx₁, haff1⟩
      have hy_eq : (fun _ : Fin 1 => y 0) = y := funext fun s => by
        have hs : s = 0 := Subsingleton.elim s 0; subst hs; rfl
      refine ⟨y 0, hyD.1, hyD.2, fun i => ?_⟩
      have ha_eq := happrox (y 0) hyD.1 hyD.2 i
      rw [hy_eq] at ha_eq
      exact asEq_trans p ha_eq (hy_sol i)

/-- **THEOREM 2C (2-Variable Rational Birational-Laurent Reduction — Parabola Pole `(X, Y, (Y - X^2)⁻¹)`):**
The 2-variable rational tuple `(X, Y, (Y - X^2)⁻¹)` on `{(x, y) ∈ L² : y ≠ x²}` has a $W_1$-image
that is a **FINITE UNION OF AFFINE $\mathbb{F}_p$-COSETS** (zero IP)! -/
theorem rat2_parabola_pole_finite_union_cosets [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s) :
    ∃ (N : ℕ) (V : Fin N → Submodule (ZMod p) (Fin 3 → ZMod p)) (b : Fin N → Fin 3 → L),
      ∀ α : Fin 3 → L,
        (∃ x y : L, y ≠ x ^ 2 ∧
          ASEq p x (α 0) ∧ ASEq p y (α 1) ∧ ASEq p (y - x ^ 2)⁻¹ (α 2)) ↔
        ∃ t : Fin N, ∀ c ∈ V t,
          ASEq p (∑ i : Fin 3, zcast p (c i) * b t i) (∑ i : Fin 3, zcast p (c i) * α i) := by
  classical
  -- Change of variables `(u, w) = (x, y - x^2)`:
  -- Case 1 (`u = 0`): `(0, w, w⁻¹)` on `w ∈ Lˣ` -> 1-var Laurent `(0, X₀, X₀⁻¹)`!
  -- Case 2 (`u ≠ 0`): `(u, w + u^2, w⁻¹)` on `(u, w) ∈ (Lˣ)²` -> 2-var Laurent!
  let F1 : Fin 3 → MvLaurent 1 L :=
    ![0, AddMonoidAlgebra.single (fun _ => 1) 1, AddMonoidAlgebra.single (fun _ => -1) 1]
  let F2 : Fin 3 → MvLaurent 2 L :=
    ![AddMonoidAlgebra.single ![1, 0] 1,
      AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![2, 0] 1,
      AddMonoidAlgebra.single ![0, -1] 1]
  let D1 : Set (Fin 1 → L) := { w | ∀ j : Fin 1, w j ≠ 0 }
  let D2 : Set (Fin 2 → L) := { uw | ∀ j : Fin 2, uw j ≠ 0 }
  have hD1_inv : ∀ x₀ ∈ D1, ∀ x : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) → x ∈ D1 := by
    intro x₀ hx₀ x hx j
    have hrew : x j = x₀ j + (x j - x₀ j) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hx₀ j) (hx j)).1
  have hD2_inv : ∀ x₀ ∈ D2, ∀ x : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) → x ∈ D2 := by
    intro x₀ hx₀ x hx j
    have hrew : x j = x₀ j + (x j - x₀ j) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hx₀ j) (hx j)).1
  obtain ⟨pts1, _, hpts1⟩ :=
    mvLaurent_valuation_domain_finite_union_cosets v p hHensel hNontriv hFinRes F1 D1 (fun _ h => h) hD1_inv
  obtain ⟨pts2, _, hpts2⟩ :=
    mvLaurent_valuation_domain_finite_union_cosets v p hHensel hNontriv hFinRes F2 D2 (fun _ h => h) hD2_inv
  let e1 := pts1.equivFin
  let e2 := pts2.equivFin
  refine ⟨pts1.card + pts2.card,
    Fin.append (fun t => mvLaurentCollapsedSubspace v p F1 (fun j => addVal v ((e1.symm t).1 j)))
               (fun t => mvLaurentCollapsedSubspace v p F2 (fun j => addVal v ((e2.symm t).1 j))),
    Fin.append (fun t i => mvLaurentEval (e1.symm t).1 (F1 i))
               (fun t i => mvLaurentEval (e2.symm t).1 (F2 i)),
    fun α => ?_⟩
  have hF1_ev : ∀ (w : Fin 1 → L),
      mvLaurentEval w (F1 0) = 0 ∧ mvLaurentEval w (F1 1) = w 0 ∧ mvLaurentEval w (F1 2) = (w 0)⁻¹ := by
    intro w
    refine ⟨by simp [F1, mvLaurentEval_zero],
            by simp [F1, mvLaurentEval_single],
            by simp [F1, mvLaurentEval_single]⟩
  have hF2_ev : ∀ (uw : Fin 2 → L),
      mvLaurentEval uw (F2 0) = uw 0 ∧
      mvLaurentEval uw (F2 1) = uw 1 + (uw 0) ^ 2 ∧
      mvLaurentEval uw (F2 2) = (uw 1)⁻¹ := by
    intro uw
    refine ⟨by simp [F2, mvLaurentEval_single, Fin.prod_univ_two],
            by simp [F2, mvLaurentEval_add, mvLaurentEval_single, Fin.prod_univ_two],
            by simp [F2, mvLaurentEval_single, Fin.prod_univ_two]⟩
  constructor
  · rintro ⟨x, y, hne, hx, hy, hinv⟩
    by_cases hx0 : x = 0
    · subst hx0
      have hsol1 : ∃ w ∈ D1, ∀ i : Fin 3, ASEq p (mvLaurentEval w (F1 i)) (α i) := by
        refine ⟨fun _ => y, fun _ => by simpa using hne, fun i => ?_⟩
        fin_cases i
        · simpa [(hF1_ev _).1] using hx
        · simpa [(hF1_ev _).2.1] using hy
        · simpa [(hF1_ev _).2.2] using hinv
      obtain ⟨w₀, hw₀, haff⟩ := (hpts1 α).mp hsol1
      refine ⟨Fin.castAdd pts2.card (e1 ⟨w₀, hw₀⟩), ?_⟩
      simpa using haff
    · have hsol2 : ∃ uw ∈ D2, ∀ i : Fin 3, ASEq p (mvLaurentEval uw (F2 i)) (α i) := by
        refine ⟨![x, y - x ^ 2], fun j => by fin_cases j <;> simp [hx0, sub_ne_zero.mpr hne], fun i => ?_⟩
        fin_cases i
        · simpa [(hF2_ev _).1] using hx
        · have hy_eq : (y - x ^ 2) + x ^ 2 = y := by ring
          simpa [(hF2_ev _).2.1, hy_eq] using hy
        · simpa [(hF2_ev _).2.2] using hinv
      obtain ⟨uw₀, huw₀, haff⟩ := (hpts2 α).mp hsol2
      refine ⟨Fin.natAdd pts1.card (e2 ⟨uw₀, huw₀⟩), ?_⟩
      simpa using haff
  · rintro ⟨t, haff⟩
    refine Fin.addCases (fun t1 => ?_) (fun t2 => ?_) t haff
    · intro haff1
      obtain ⟨w, hwD, hw_sol⟩ := (hpts1 α).mpr ⟨(e1.symm t1).1, (e1.symm t1).2, by simpa using haff1⟩
      refine ⟨0, w 0, by simpa using hwD 0, ?_, ?_, ?_⟩
      · simpa [(hF1_ev w).1] using hw_sol 0
      · simpa [(hF1_ev w).2.1] using hw_sol 1
      · simpa [(hF1_ev w).2.2] using hw_sol 2
    · intro haff2
      obtain ⟨uw, huwD, huw_sol⟩ := (hpts2 α).mpr ⟨(e2.symm t2).1, (e2.symm t2).2, by simpa using haff2⟩
      refine ⟨uw 0, uw 1 + (uw 0) ^ 2, by simp [huwD 1], ?_, ?_, ?_⟩
      · simpa [(hF2_ev uw).1] using huw_sol 0
      · simpa [(hF2_ev uw).2.1] using huw_sol 1
      · simpa [(hF2_ev uw).2.2] using huw_sol 2

/-- **THEOREM 2D (2-Variable Rational Birational-Laurent Reduction — Hyperbola Pole `(X, Y, (X Y - 1)⁻¹)`):**
The 2-variable rational tuple `(X, Y, (X Y - 1)⁻¹)` on `{(x, y) ∈ L² : x y ≠ 1}` has a $W_1$-image
that is a **FINITE UNION OF AFFINE $\mathbb{F}_p$-COSETS** (zero IP)! -/
theorem rat2_hyperbola_pole_finite_union_cosets [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s) :
    ∃ (N : ℕ) (V : Fin N → Submodule (ZMod p) (Fin 3 → ZMod p)) (b : Fin N → Fin 3 → L),
      ∀ α : Fin 3 → L,
        (∃ x y : L, x * y ≠ 1 ∧
          ASEq p x (α 0) ∧ ASEq p y (α 1) ∧ ASEq p (x * y - 1)⁻¹ (α 2)) ↔
        ∃ t : Fin N, ∀ c ∈ V t,
          ASEq p (∑ i : Fin 3, zcast p (c i) * b t i) (∑ i : Fin 3, zcast p (c i) * α i) := by
  classical
  -- Case 1 (`x = 0`): `(0, y, -1)` for arbitrary `y ∈ L` -> single affine coset `{α | α 0 ≡ 0 ∧ α 2 ≡ -1}`!
  -- Case 2 (`x ≠ 0`): `(x, u) = (x, x*y - 1) ∈ (Lˣ)²` -> `(x, x⁻¹ + u*x⁻¹, u⁻¹)` (2-var Laurent)!
  let F2 : Fin 3 → MvLaurent 2 L :=
    ![AddMonoidAlgebra.single ![1, 0] 1,
      AddMonoidAlgebra.single ![-1, 0] 1 + AddMonoidAlgebra.single ![-1, 1] 1,
      AddMonoidAlgebra.single ![0, -1] 1]
  let D2 : Set (Fin 2 → L) := { xu | ∀ j : Fin 2, xu j ≠ 0 }
  have hD2_inv : ∀ x₀ ∈ D2, ∀ x : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) → x ∈ D2 := by
    intro x₀ hx₀ x hx j
    have hrew : x j = x₀ j + (x j - x₀ j) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hx₀ j) (hx j)).1
  obtain ⟨pts2, _, hpts2⟩ :=
    mvLaurent_valuation_domain_finite_union_cosets v p hHensel hNontriv hFinRes F2 D2 (fun _ h => h) hD2_inv
  let e2 := pts2.equivFin
  let V0 : Submodule (ZMod p) (Fin 3 → ZMod p) :=
    { carrier := { c | c 1 = 0 }
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a 1 + b 1 = 0; rw [show a 1 = 0 from ha, show b 1 = 0 from hb, add_zero]
      smul_mem' := fun a {c} hc => by
        change a * c 1 = 0; rw [show c 1 = 0 from hc, mul_zero] }
  refine ⟨1 + pts2.card,
    Fin.append (fun _ : Fin 1 => V0)
               (fun t => mvLaurentCollapsedSubspace v p F2 (fun j => addVal v ((e2.symm t).1 j))),
    Fin.append (fun _ : Fin 1 => ![0, 0, -1])
               (fun t i => mvLaurentEval (e2.symm t).1 (F2 i)),
    fun α => ?_⟩
  have hF2_ev : ∀ (xu : Fin 2 → L),
      mvLaurentEval xu (F2 0) = xu 0 ∧
      mvLaurentEval xu (F2 1) = (xu 0)⁻¹ + (xu 0)⁻¹ * xu 1 ∧
      mvLaurentEval xu (F2 2) = (xu 1)⁻¹ := by
    intro xu
    refine ⟨by simp [F2, mvLaurentEval_single, Fin.prod_univ_two],
            by simp [F2, mvLaurentEval_add, mvLaurentEval_single, Fin.prod_univ_two],
            by simp [F2, mvLaurentEval_single, Fin.prod_univ_two]⟩
  constructor
  · rintro ⟨x, y, hne, hx, hy, hinv⟩
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨Fin.castAdd pts2.card 0, fun c hc => ?_⟩
      have hc1 : c 1 = 0 := by simpa [V0] using hc
      simp only [Fin.append_left, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc1, zcast_zero, zero_mul,
        mul_zero, zero_add, add_zero]
      have h0 := asEq_zcast_mul p (c 0) hx
      have h2 := asEq_zcast_mul p (c 2) (by simpa using hinv)
      simpa using asEq_add p h0 h2
    · have hsol2 : ∃ xu ∈ D2, ∀ i : Fin 3, ASEq p (mvLaurentEval xu (F2 i)) (α i) := by
        refine ⟨![x, x * y - 1], fun j => by fin_cases j <;> simp [hx0, sub_ne_zero.mpr hne], fun i => ?_⟩
        fin_cases i
        · simpa [(hF2_ev _).1] using hx
        · have hy_eq : x⁻¹ + x⁻¹ * (x * y - 1) = y := by field_simp [hx0]; ring
          simpa [(hF2_ev _).2.1, hy_eq] using hy
        · simpa [(hF2_ev _).2.2] using hinv
      obtain ⟨xu₀, hxu₀, haff⟩ := (hpts2 α).mp hsol2
      refine ⟨Fin.natAdd 1 (e2 ⟨xu₀, hxu₀⟩), ?_⟩
      simpa using haff
  · rintro ⟨t, haff⟩
    refine Fin.addCases (fun t1 => ?_) (fun t2 => ?_) t haff
    · intro haff1
      -- Extract `ASEq p 0 (α 0)` from `c = ![1, 0, 0] ∈ V0` and `ASEq p (-1) (α 2)` from `c = ![0, 0, 1] ∈ V0`!
      have h0 : ASEq p 0 (α 0) := by
        have h := haff1 ![1, 0, 0] (by simp [V0])
        simpa [Fin.sum_univ_three] using h
      have h2 : ASEq p (-1) (α 2) := by
        have h := haff1 ![0, 0, 1] (by simp [V0])
        simpa [Fin.sum_univ_three] using h
      refine ⟨0, α 1, by simp, h0, asEq_refl p (α 1), by simpa using h2⟩
    · intro haff2
      obtain ⟨xu, hxuD, hxu_sol⟩ := (hpts2 α).mpr ⟨(e2.symm t2).1, (e2.symm t2).2, by simpa using haff2⟩
      have hx0 : xu 0 ≠ 0 := hxuD 0
      refine ⟨xu 0, (xu 0)⁻¹ + (xu 0)⁻¹ * xu 1, ?_, ?_, ?_, ?_⟩
      · have hprod : xu 0 * ((xu 0)⁻¹ + (xu 0)⁻¹ * xu 1) = 1 + xu 1 := by field_simp [hx0]
        rw [hprod]; intro heq; exact hxuD 1 (by linear_combination heq)
      · simpa [(hF2_ev xu).1] using hxu_sol 0
      · simpa [(hF2_ev xu).2.1] using hxu_sol 1
      · have hprod : xu 0 * ((xu 0)⁻¹ + (xu 0)⁻¹ * xu 1) - 1 = xu 1 := by field_simp [hx0]; ring
        rw [hprod]; simpa [(hF2_ev xu).2.2] using hxu_sol 2

end RationalW1Boundary

/-! ## Section 3: Algebraic Foundations for General 1-Variable Rational $W_n$ (Partial Fractions, Krasner's Lemma, & Artin–Schreier–Witt Descent) -/

section GeneralRationalFoundations

/-! ### 3.1 Exact Partial Fraction Decomposition over Any Splitting Field -/

/-- Exact partial fraction decomposition of a rational function `f / ((X - C α)^e)` over any field `K`:
there exist `P, Q : Polynomial K` with `Q.coeff 0 = 0` such that for all `x ≠ α`,
`f.eval x / (x - α)^e = P.eval x + Q.eval (x - α)⁻¹`. -/
lemma exists_partial_fraction_single_pole {K : Type*} [Field K]
    (f : Polynomial K) (α : K) (e : ℕ) :
    ∃ (P Q : Polynomial K), Q.coeff 0 = 0 ∧
      ∀ x : K, x ≠ α → f.eval x / (x - α) ^ e = P.eval x + Q.eval (x - α)⁻¹ := by
  classical
  -- Shift `f` to `S := f.comp (X + C α)` so `f(x) = S(x - α) = ∑_{k} S.coeff k * (x - α)^k`!
  let S : Polynomial K := f.comp (Polynomial.X + Polynomial.C α)
  -- Split `k < e` into `Q` (coeff at `e - k` is `S.coeff k`) and `k ≥ e` into `P`!
  let P_shift : Polynomial K :=
    ∑ k ∈ S.support.filter (fun k => e ≤ k), Polynomial.monomial (k - e) (S.coeff k)
  let P : Polynomial K := P_shift.comp (Polynomial.X - Polynomial.C α)
  let Q : Polynomial K :=
    ∑ k ∈ S.support.filter (fun k => k < e), Polynomial.monomial (e - k) (S.coeff k)
  refine ⟨P, Q, ?_, fun x hx => ?_⟩
  · dsimp only [Q]
    change (Polynomial.lcoeff K 0) (∑ k ∈ S.support.filter (fun k => k < e), Polynomial.monomial (e - k) (S.coeff k)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero; intro k hk
    have hlt : k < e := (Finset.mem_filter.mp hk).2
    change (Polynomial.monomial (e - k) (S.coeff k)).coeff 0 = 0
    rw [Polynomial.coeff_monomial]; simp [show e - k ≠ 0 by omega]
  · have hxa : x - α ≠ 0 := sub_ne_zero.mpr hx
    have hf_eq : f.eval x = S.eval (x - α) := by
      dsimp only [S]; rw [Polynomial.eval_comp]; simp
    have hP_eval : P.eval x = P_shift.eval (x - α) := by
      dsimp only [P]; rw [Polynomial.eval_comp]; simp
    rw [hf_eq, hP_eval, Polynomial.eval_eq_sum, Polynomial.sum_def]
    dsimp only [P_shift, Q]
    rw [show ∀ (s : Finset ℕ) (g : ℕ → Polynomial K) (y : K), (∑ k ∈ s, g k).eval y = ∑ k ∈ s, (g k).eval y from
      fun s g y => map_sum (Polynomial.evalRingHom y) g s,
      show ∀ (s : Finset ℕ) (g : ℕ → Polynomial K) (y : K), (∑ k ∈ s, g k).eval y = ∑ k ∈ s, (g k).eval y from
      fun s g y => map_sum (Polynomial.evalRingHom y) g s,
      show ∀ (s : Finset ℕ) (g : ℕ → K) (c : K), (∑ k ∈ s, g k) / c = ∑ k ∈ s, g k / c from
      fun s g c => by simp only [div_eq_mul_inv, Finset.sum_mul]]
    rw [← Finset.sum_filter_add_sum_filter_not S.support (fun k => e ≤ k)]
    have hnot : S.support.filter (fun k => ¬ e ≤ k) = S.support.filter (fun k => k < e) := by
      ext k; simp
    rw [hnot]
    congr 1
    · apply Finset.sum_congr rfl; intro k hk
      have hge : e ≤ k := (Finset.mem_filter.mp hk).2
      rw [Polynomial.eval_monomial]
      have hpow : (x - α) ^ k = (x - α) ^ (k - e) * (x - α) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hge]
      rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero e hxa)]
    · apply Finset.sum_congr rfl; intro k hk
      have hlt : k < e := (Finset.mem_filter.mp hk).2
      rw [Polynomial.eval_monomial]
      have hpow : (x - α) ^ e = (x - α) ^ k * (x - α) ^ (e - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hpow, inv_pow, ← div_eq_mul_inv]
      field_simp [hxa]

/-- Exact partial fraction decomposition of ANY `f / g` over a field `K` whenever
`g = C a * ∏_{j : Fin r} (X - C (α j)) ^ (e j)` with `a ≠ 0` and pairwise distinct `α j`! -/
theorem exists_partial_fraction_of_splits {K : Type*} [Field K] :
    ∀ (r : ℕ) (α : Fin r → K), Function.Injective α →
      ∀ (e : Fin r → ℕ) (a : K), a ≠ 0 →
      ∀ (f : Polynomial K),
        ∃ (P : Polynomial K) (Q : Fin r → Polynomial K),
          (∀ j : Fin r, (Q j).coeff 0 = 0) ∧
          ∀ x : K, (∀ j : Fin r, x ≠ α j) →
            f.eval x / (a * ∏ j : Fin r, (x - α j) ^ (e j)) =
              P.eval x + ∑ j : Fin r, (Q j).eval (x - α j)⁻¹ := by
  intro r
  induction r with
  | zero =>
    intro α _ e a ha f
    refine ⟨Polynomial.C a⁻¹ * f, fun j => j.elim0, fun j => j.elim0, fun x _ => ?_⟩
    simp [div_eq_mul_inv, mul_comm]
  | succ r ih =>
    intro α hinj e a ha f
    let α0 : K := α 0
    let e0 : ℕ := e 0
    let α' : Fin r → K := fun j => α j.succ
    let e' : Fin r → ℕ := fun j => e j.succ
    have hinj' : Function.Injective α' := fun i j h => Fin.succ_injective _ (hinj h)
    let g0 : Polynomial K := (Polynomial.X - Polynomial.C α0) ^ e0
    let g' : Polynomial K := Polynomial.C a * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α' j)) ^ (e' j)
    -- `g0` and `g'` are coprime since `α0 ∉ range α'`!
    have hcop : IsCoprime g0 g' := by
      dsimp only [g0, g']
      apply IsCoprime.pow_left
      have hcop_a : IsCoprime (Polynomial.X - Polynomial.C α0) (Polynomial.C a) :=
        ⟨0, Polynomial.C a⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ ha, map_one]⟩
      apply IsCoprime.mul_right hcop_a
      apply IsCoprime.prod_right; intro j _
      apply IsCoprime.pow_right
      have hne : α0 - α' j ≠ 0 := sub_ne_zero.mpr fun heq => Fin.succ_ne_zero j (hinj heq).symm
      refine ⟨Polynomial.C (α' j - α0)⁻¹, Polynomial.C (α0 - α' j)⁻¹, ?_⟩
      have h1 : Polynomial.C (α' j - α0)⁻¹ * (Polynomial.X - Polynomial.C α0) +
          Polynomial.C (α0 - α' j)⁻¹ * (Polynomial.X - Polynomial.C (α' j)) =
          Polynomial.C ((α' j - α0)⁻¹ * (-α0) + (α0 - α' j)⁻¹ * (-α' j)) +
          Polynomial.C ((α' j - α0)⁻¹ + (α0 - α' j)⁻¹) * Polynomial.X := by
        simp only [map_add, map_mul, map_neg]; ring
      rw [h1]
      have hne' : α' j - α0 ≠ 0 := sub_ne_zero.mpr fun heq => Fin.succ_ne_zero j (hinj heq)
      have hX0 : (α' j - α0)⁻¹ + (α0 - α' j)⁻¹ = 0 := by field_simp [hne, hne']; ring
      have hC1 : (α' j - α0)⁻¹ * (-α0) + (α0 - α' j)⁻¹ * (-α' j) = 1 := by field_simp [hne, hne']; ring
      rw [hX0, hC1, map_zero, zero_mul, add_zero, map_one]
    obtain ⟨u, w, huw⟩ := hcop
    -- `f = (f * u) * g0 + (f * w) * g'`, so `f / (g0 * g') = (f * u) / g' + (f * w) / g0`!
    obtain ⟨P', Q', hQ'0, hPF'⟩ := ih α' hinj' e' a ha (f * u)
    obtain ⟨P0, Q0, hQ00, hPF0⟩ := exists_partial_fraction_single_pole (f * w) α0 e0
    refine ⟨P' + P0, Fin.cons Q0 Q', fun j => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simpa using hQ00
      · simpa using hQ'0 j'
    · have hg0_ne : (x - α0) ^ e0 ≠ 0 := pow_ne_zero e0 (sub_ne_zero.mpr (hx 0))
      have hprod_ne : ∏ j : Fin r, (x - α' j) ^ e' j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero (e' j) (sub_ne_zero.mpr (hx j.succ))
      have hg'_ne : a * ∏ j : Fin r, (x - α' j) ^ e' j ≠ 0 := mul_ne_zero ha hprod_ne
      have hev_uw : (u.eval x) * (x - α0) ^ e0 + (w.eval x) * (a * ∏ j : Fin r, (x - α' j) ^ e' j) = 1 := by
        have h := congrArg (Polynomial.eval x) huw
        simpa [g0, g', Polynomial.eval_prod] using h
      have hsplit : f.eval x / (a * ∏ j : Fin (r + 1), (x - α j) ^ e j) =
          (f * u).eval x / (a * ∏ j : Fin r, (x - α' j) ^ e' j) +
          (f * w).eval x / (x - α0) ^ e0 := by
        rw [Fin.prod_univ_succ]
        change f.eval x / (a * ((x - α0) ^ e0 * ∏ j : Fin r, (x - α' j) ^ e' j)) = _
        rw [Polynomial.eval_mul, Polynomial.eval_mul]
        have h1 : f.eval x = f.eval x * 1 := (mul_one _).symm
        conv_lhs => rw [h1, ← hev_uw]
        field_simp [hg0_ne, hg'_ne]
      rw [hsplit, hPF' x (fun j => hx j.succ), hPF0 x (hx 0), Polynomial.eval_add, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change P'.eval x + ∑ j : Fin r, (Q' j).eval (x - α' j)⁻¹ + (P0.eval x + Q0.eval (x - α0)⁻¹) =
        P'.eval x + P0.eval x + (Q0.eval (x - α0)⁻¹ + ∑ j : Fin r, (Q' j).eval (x - α' j)⁻¹)
      ring

/-! ### 3.2 Krasner's Positive-Distance Lemma for Non-Split Separable Denominators (All Chars `p ≥ 2`, Zero Division by `m!`) -/

/-- Standard Hensel root-lifting axiom over a valued field `(L, v)`:
any polynomial `H ∈ 𝒪_L[X]` with `H(0) ∈ 𝔪_L` and `H'(0) ≡ 1 (mod 𝔪_L)` has a root in `𝔪_L`. -/
def IsHenselianVal {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ))) : Prop :=
  ∀ H : Polynomial L,
    (∀ k : ℕ, HasValGe v (H.coeff k) 0) →
    HasValGt v (H.eval 0) 0 →
    HasValGt v ((Polynomial.derivative H).eval 0 - 1) 0 →
    ∃ z : L, HasValGt v z 0 ∧ H.eval z = 0

/-- Expansion of `∏_{j ∈ s} (1 + b_j Y)` in `K[Y]`: for every `m ≥ 1`, its `Y^m`-coefficient is
the elementary symmetric sum `∑_{T ⊆ s, #T = m} ∏_{j ∈ T} b_j` (valid in ALL characteristics!). -/
private lemma coeff_prod_one_add_C_mul_X {K : Type*} [CommRing K]
    {ι : Type*} [DecidableEq ι] (b : ι → K) :
    ∀ (s : Finset ι) (m : ℕ),
      (∏ j ∈ s, (1 + Polynomial.C (b j) * Polynomial.X)).coeff m =
        ∑ T ∈ s.powersetCard m, ∏ j ∈ T, b j := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro m; cases m with
    | zero => simp
    | succ m =>
      rw [Finset.prod_empty, Polynomial.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro T hT
      have hTe : T = ∅ := Finset.subset_empty.mp (Finset.mem_powersetCard.mp hT).1
      have hcard := (Finset.mem_powersetCard.mp hT).2
      rw [hTe, Finset.card_empty] at hcard; omega
  | insert a s ha ih =>
    intro m
    rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul]
    cases m with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, ih 0]
      simp
    | succ m =>
      rw [Polynomial.coeff_X_mul, ih (m + 1), ih m, Finset.powersetCard_succ_insert ha,
        Finset.sum_union]
      · congr 1
        rw [Finset.mul_sum, Finset.sum_image]
        · apply Finset.sum_congr rfl; intro T hT
          have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
          rw [Finset.prod_insert haT]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
          have ha2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
          have := congrArg (fun u => u.erase a) heq
          rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
        exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a U))

/-- **THEOREM 3A (Krasner's Positive-Distance Lemma from Standard Hensel's Lemma — `#16`):**
Let `(L, v)` be a Henselian valued field embedded in an extension `(E, vE)` extending `v`
(`∀ x : L, vE (ι x) = v x`). Let `q : Polynomial L` be a monic polynomial with NO root in `L`
that splits in `E` with `d ≥ 2` pairwise distinct roots `α : Fin d → E`.
Then for EVERY `x ∈ L` and EVERY root `α i`:
$$\bar{v}(x - \alpha_i) \le \max_{j \ne k} \bar{v}(\alpha_j - \alpha_k)!$$
In particular, EVERY non-split separable denominator has strictly positive minimum distance
from `L`, keeping `1 / q(x)` valuation-bounded away from `∞`! -/
theorem krasner_val_le_of_hensel
    {L E : Type*} [Field L] [Field E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (ι : L →+* E) (hv_ext : ∀ x : L, vE (ι x) = v x)
    (hHensel : IsHenselianVal v)
    {d : ℕ} (_hd : 2 ≤ d)
    (q : Polynomial L) (hq_noroot : ∀ x : L, q.eval x ≠ 0)
    (α : Fin d → E) (hα_inj : Function.Injective α)
    (hq_split : q.map ι = ∏ j : Fin d, (Polynomial.X - Polynomial.C (α j)))
    (Δ : ℝ) (hΔ : ∀ j k : Fin d, j ≠ k → addVal vE (α j - α k) ≤ Δ) :
    ∀ (x : L) (i₀ : Fin d), addVal vE (ι x - α i₀) ≤ Δ := by
  classical
  have haddVal_ext : ∀ y : L, addVal vE (ι y) = addVal v y := fun y => by
    by_cases hy : y = 0
    · subst hy; simp [addVal]
    · have hiy : ι y ≠ 0 := fun h => hy (ι.injective (by simpa using h))
      unfold addVal
      simp only [hiy, hy, ↓reduceDIte]
      congr 2
      have h1 : ∀ (a b : WithZero (Multiplicative ℝ)) (ha : a ≠ 0) (hb : b ≠ 0), a = b → WithZero.unzero ha = WithZero.unzero hb := by
        rintro a b ha hb rfl; rfl
      exact h1 _ _ _ _ (hv_ext y)
  have hge_ext : ∀ (y : L) (M : ℝ), HasValGe vE (ι y) M ↔ HasValGe v y M := fun y M => by
    unfold HasValGe; rw [haddVal_ext y, map_eq_zero_iff ι ι.injective]
  have hgt_ext : ∀ (y : L) (M : ℝ), HasValGt vE (ι y) M ↔ HasValGt v y M := fun y M => by
    unfold HasValGt; rw [haddVal_ext y, map_eq_zero_iff ι ι.injective]
  intro x i₀
  by_contra hgt_Δ
  push Not at hgt_Δ
  -- Step 1: For every `j ≠ i₀`, `addVal vE (ι x - α j) = addVal vE (α i₀ - α j) ≤ Δ < addVal vE (ι x - α i₀)`!
  have hne_all : ∀ j : Fin d, ι x - α j ≠ 0 := fun j h0 => by
    have hqx : (q.map ι).eval (ι x) = 0 := by
      rw [hq_split, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hqx
    exact hq_noroot x (ι.injective (by simpa using hqx))
  have hval_other : ∀ j : Fin d, j ≠ i₀ → addVal vE (ι x - α j) < addVal vE (ι x - α i₀) := by
    intro j hj
    have hrew : ι x - α j = (α i₀ - α j) + (ι x - α i₀) := by ring
    have hdiff_ne : α i₀ - α j ≠ 0 := sub_ne_zero.mpr fun h => hj (hα_inj h).symm
    have hgt_term : HasValGt vE (ι x - α i₀) (addVal vE (α i₀ - α j)) :=
      Or.inr (lt_of_le_of_lt (hΔ i₀ j hj.symm) hgt_Δ)
    have hval := (addVal_add_eq_of_hasValGt vE hdiff_ne hgt_term).2
    rw [← hrew] at hval
    rw [hval]; exact lt_of_le_of_lt (hΔ i₀ j hj.symm) hgt_Δ
  -- Step 2: Compute `ι (q.eval x)` and `ι ((derivative q).eval x)` in `E`!
  have hqx_eq : ι (q.eval x) = ∏ j : Fin d, (ι x - α j) := by
    have h := congrArg (Polynomial.eval (ι x)) hq_split
    rw [Polynomial.eval_map, Polynomial.eval_prod] at h
    simpa [Polynomial.eval₂_at_apply] using h
  have hq'x_eq : ι ((Polynomial.derivative q).eval x) =
      ∑ k : Fin d, ∏ j ∈ Finset.univ.erase k, (ι x - α j) := by
    have hderiv_finset : ∀ s : Finset (Fin d),
        Polynomial.derivative (∏ j ∈ s, (Polynomial.X - Polynomial.C (α j))) =
        ∑ k ∈ s, ∏ j ∈ s.erase k, (Polynomial.X - Polynomial.C (α j)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
          Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro k hk
        have hka : k ≠ a := fun h => ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]
    have hderiv := congrArg Polynomial.derivative hq_split
    rw [Polynomial.derivative_map, hderiv_finset] at hderiv
    have h := congrArg (Polynomial.eval (ι x)) hderiv
    rw [Polynomial.eval_map, show ∀ (s : Finset (Fin d)) (g : Fin d → Polynomial E),
      (∑ k ∈ s, g k).eval (ι x) = ∑ k ∈ s, (g k).eval (ι x) from
      fun s g => map_sum (Polynomial.evalRingHom (ι x)) g s] at h
    simpa [Polynomial.eval₂_at_apply, Polynomial.eval_prod] using h
  -- The `k = i₀` term strictly dominates all `k ≠ i₀` terms in `q'(x)`!
  have hprod_ne : ∀ k : Fin d, ∏ j ∈ Finset.univ.erase k, (ι x - α j) ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hne_all j
  have haddVal_prod : ∀ s : Finset (Fin d),
      addVal vE (∏ j ∈ s, (ι x - α j)) = ∑ j ∈ s, addVal vE (ι x - α j) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [addVal_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        addVal_mul vE (hne_all a) (Finset.prod_ne_zero_iff.mpr fun j _ => hne_all j), ih]
  have hq'x_dom : HasValGt vE (∑ k ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase k, (ι x - α j))
      (addVal vE (∏ j ∈ Finset.univ.erase i₀, (ι x - α j))) := by
    apply hasValGt_sum; intro k hk
    have hki : k ≠ i₀ := (Finset.mem_erase.mp hk).1
    right
    rw [haddVal_prod, haddVal_prod]
    have h1 := Finset.add_sum_erase Finset.univ (fun j => addVal vE (ι x - α j)) (Finset.mem_univ k)
    have h2 := Finset.add_sum_erase Finset.univ (fun j => addVal vE (ι x - α j)) (Finset.mem_univ i₀)
    have hlt := hval_other k hki
    linarith
  have hq'x_split : ι ((Polynomial.derivative q).eval x) =
      (∏ j ∈ Finset.univ.erase i₀, (ι x - α j)) +
      ∑ k ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase k, (ι x - α j) := by
    rw [hq'x_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have ⟨hq'x_ne_E, hq'x_val⟩ := addVal_add_eq_of_hasValGt vE (hprod_ne i₀) hq'x_dom
  rw [← hq'x_split] at hq'x_ne_E hq'x_val
  have hq'x_ne : (Polynomial.derivative q).eval x ≠ 0 := fun h0 => hq'x_ne_E (by rw [h0, map_zero])
  -- Step 3: Set `c := q(x) / q'(x) ∈ Lˣ`, and form `H(Z) := q(x + c * (Z - 1)) / q(x) ∈ L[Z]`!
  let c : L := q.eval x / (Polynomial.derivative q).eval x
  have hc_ne : c ≠ 0 := div_ne_zero (hq_noroot x) hq'x_ne
  have hc_val : addVal vE (ι c) = addVal vE (ι x - α i₀) := by
    have hce : ι c = ι (q.eval x) / ι ((Polynomial.derivative q).eval x) := map_div₀ ι _ _
    rw [hce, div_eq_mul_inv, addVal_mul vE (by rw [hqx_eq]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hne_all j)
      (inv_ne_zero hq'x_ne_E), CoupledAS.addVal_inv vE hq'x_ne_E, hqx_eq, hq'x_val, haddVal_prod, haddVal_prod]
    have hsum := Finset.add_sum_erase Finset.univ (fun j => addVal vE (ι x - α j)) (Finset.mem_univ i₀)
    linarith
  -- Define `P(Y) := q(x + c * Y) / q(x) ∈ L[Y]` and `H(Z) := P(Z - 1) ∈ L[Z]`!
  let P : Polynomial L := Polynomial.C (q.eval x)⁻¹ * q.comp (Polynomial.C x + Polynomial.C c * Polynomial.X)
  let H : Polynomial L := P.comp (Polynomial.X - 1)
  -- In `E[Y]`, `P.map ι = ∏ j : Fin d, (1 + C (ι c / (ι x - α j)) * X)`!
  let b : Fin d → E := fun j => ι c / (ι x - α j)
  have hP_map : P.map ι = ∏ j : Fin d, (1 + Polynomial.C (b j) * Polynomial.X) := by
    have hmap_comp : (q.comp (Polynomial.C x + Polynomial.C c * Polynomial.X)).map ι =
        (q.map ι).comp (Polynomial.C (ι x) + Polynomial.C (ι c) * Polynomial.X) := by
      rw [Polynomial.map_comp]; simp
    dsimp only [P]
    rw [Polynomial.map_mul, Polynomial.map_C, hmap_comp, hq_split, Polynomial.prod_comp]
    rw [map_inv₀, hqx_eq, ← Finset.prod_inv_distrib]
    have hCprod : Polynomial.C (∏ j : Fin d, (ι x - α j)⁻¹) =
        ∏ j : Fin d, Polynomial.C (ι x - α j)⁻¹ := map_prod Polynomial.C _ _
    rw [hCprod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, b]
    rw [mul_sub, mul_add, ← map_mul, ← mul_assoc, ← map_mul, ← map_mul]
    have h1 : (ι x - α j)⁻¹ * ι x - (ι x - α j)⁻¹ * α j = 1 := by
      have : (ι x - α j)⁻¹ * ι x - (ι x - α j)⁻¹ * α j = (ι x - α j)⁻¹ * (ι x - α j) := by ring
      rw [this, inv_mul_cancel₀ (hne_all j)]
    have h2 : (ι x - α j)⁻¹ * ι c = ι c / (ι x - α j) := by ring
    rw [add_sub_right_comm, ← map_sub, h1, map_one, h2]
  -- Valuations of `b j`: `b i₀` has val `0`, and every `b j` (`j ≠ i₀`) has val `> 0`!
  have hb_ge0 : ∀ j : Fin d, HasValGe vE (b j) 0 := fun j => by
    dsimp only [b]; right
    rw [div_eq_mul_inv, addVal_mul vE (by intro h; exact hc_ne (ι.injective (by simpa using h)))
      (inv_ne_zero (hne_all j)), CoupledAS.addVal_inv vE (hne_all j), hc_val]
    by_cases hj : j = i₀
    · subst hj; linarith
    · linarith [hval_other j hj]
  have hb_gt0 : ∀ j : Fin d, j ≠ i₀ → HasValGt vE (b j) 0 := fun j hj => by
    dsimp only [b]; right
    rw [div_eq_mul_inv, addVal_mul vE (by intro h; exact hc_ne (ι.injective (by simpa using h)))
      (inv_ne_zero (hne_all j)), CoupledAS.addVal_inv vE (hne_all j), hc_val]
    linarith [hval_other j hj]
  -- Therefore: `P.coeff 0 = 1`, `P.coeff 1 = 1`, and for every `m ≥ 2`, `HasValGt v (P.coeff m) 0`!
  have hP0 : P.coeff 0 = 1 := by
    apply ι.injective; rw [← Polynomial.coeff_map, hP_map, coeff_prod_one_add_C_mul_X]; simp
  have hP1 : P.coeff 1 = 1 := by
    have h1 : P.coeff 1 = (Polynomial.derivative P).eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    dsimp only [P] at h1
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_add,
      Polynomial.derivative_C, zero_add, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, mul_zero, add_zero] at h1
    rw [h1]; dsimp only [c]; field_simp [hq_noroot x, hq'x_ne]
  have hPm_gt : ∀ m : ℕ, 2 ≤ m → HasValGt v (P.coeff m) 0 := by
    intro m hm
    rw [← hgt_ext, ← Polynomial.coeff_map, hP_map, coeff_prod_one_add_C_mul_X]
    apply hasValGt_sum; intro T hT
    have hcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
    -- Since `#T = m ≥ 2`, `T` contains some `j₁ ≠ i₀`!
    have hex : ∃ j₁ ∈ T, j₁ ≠ i₀ := by
      by_contra hall; push Not at hall
      have hsub : T ⊆ {i₀} := fun j hj => Finset.mem_singleton.mpr (hall j hj)
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton, hcard] at hle; omega
    obtain ⟨j₁, hj₁_T, hj₁_ne⟩ := hex
    rw [← Finset.mul_prod_erase T _ hj₁_T]
    have hrest : HasValGe vE (∏ j ∈ T.erase j₁, b j) 0 := by
      have hrec : ∀ s : Finset (Fin d), HasValGe vE (∏ j ∈ s, b j) 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => exact Or.inr (le_of_eq (addVal_one vE).symm)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          simpa using CoupledAS.hasValGe_mul vE (hb_ge0 a) ih
      exact hrec (T.erase j₁)
    simpa using hasValGt_mul_of_gt_ge vE (hb_gt0 j₁ hj₁_ne) hrest
  have hP_ge0 : ∀ k : ℕ, HasValGe v (P.coeff k) 0 := fun k => by
    rcases k with _ | _ | k
    · rw [hP0]; exact Or.inr (le_of_eq (addVal_one v).symm)
    · rw [hP1]; exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact hasValGt_imp_hasValGe v (hPm_gt (k + 2) (by omega))
  -- Check Hensel hypotheses for `H(Z) = P(Z - 1)`!
  have hH_ge0 : ∀ k : ℕ, HasValGe v (H.coeff k) 0 := by
    intro k
    dsimp only [H]
    rw [P.as_sum_range, Polynomial.sum_comp]
    have hcoeff_sum : (∑ m ∈ Finset.range (P.natDegree + 1),
        (Polynomial.monomial m (P.coeff m)).comp (Polynomial.X - 1)).coeff k =
        ∑ m ∈ Finset.range (P.natDegree + 1),
        ((Polynomial.monomial m (P.coeff m)).comp (Polynomial.X - 1)).coeff k :=
      map_sum (Polynomial.lcoeff L k) _ _
    rw [hcoeff_sum]
    apply hasValGe_sum; intro m _
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
    have hpow_ge : HasValGe v (((Polynomial.X - 1 : Polynomial L) ^ m).coeff k) 0 := by
      have hint : ∀ n : ℕ, ∀ j : ℕ, HasValGe v (((Polynomial.X - 1 : Polynomial L) ^ n).coeff j) 0 := by
        intro n; induction n with
        | zero =>
          intro j; rw [pow_zero, Polynomial.coeff_one]
          split_ifs
          · exact Or.inr (le_of_eq (addVal_one v).symm)
          · exact hasValGe_zero v _
        | succ n ih =>
          intro j
          rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub]
          apply CoupledAS.hasValGe_sub v
          · cases j with
            | zero => rw [Polynomial.coeff_mul_X_zero]; exact hasValGe_zero v _
            | succ j => rw [Polynomial.coeff_mul_X]; exact ih j
          · exact ih j
      exact hint m k
    simpa using CoupledAS.hasValGe_mul v (hP_ge0 m) hpow_ge
  have hH0_gt : HasValGt v (H.eval 0) 0 := by
    dsimp only [H]
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, zero_sub]
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    -- `P(-1) = 1 - 1 + ∑_{m ≥ 2} P.coeff m * (-1)^m`!
    have hrew : ∑ m ∈ P.support, P.coeff m * (-1 : L) ^ m =
        (P.coeff 0 + P.coeff 1 * (-1 : L)) +
        ∑ m ∈ P.support.filter (fun m => 2 ≤ m), P.coeff m * (-1 : L) ^ m := by
      have h01 : ∑ m ∈ P.support.filter (fun m => ¬ 2 ≤ m), P.coeff m * (-1 : L) ^ m =
          P.coeff 0 + P.coeff 1 * (-1 : L) := by
        have hsub : P.support.filter (fun m => ¬ 2 ≤ m) ⊆ {0, 1} := fun m hm => by
          have : ¬ 2 ≤ m := (Finset.mem_filter.mp hm).2
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        rw [Finset.sum_subset hsub]
        · simp
        · intro m hm hnot
          have hnot_supp : m ∉ P.support := fun hs =>
            hnot (Finset.mem_filter.mpr ⟨hs, by
              rcases Finset.mem_insert.mp hm with rfl | hm1
              · omega
              · rcases Finset.mem_singleton.mp hm1 with rfl; omega⟩)
          rw [Polynomial.notMem_support_iff.mp hnot_supp, zero_mul]
      rw [← Finset.sum_filter_add_sum_filter_not P.support (fun m => 2 ≤ m), h01, add_comm]
    rw [hrew, hP0, hP1]
    have h11 : (1 : L) + 1 * (-1 : L) = 0 := by ring
    rw [h11, zero_add]
    apply hasValGt_sum; intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
    have hneg1 : HasValGe v ((-1 : L) ^ m) 0 := by
      simpa using CoupledAS.hasValGe_pow v (CoupledAS.hasValGe_neg v (Or.inr (le_of_eq (addVal_one v).symm))) m
    simpa using hasValGt_mul_of_gt_ge v (hPm_gt m hm2) hneg1
  have hH'0_gt : HasValGt v ((Polynomial.derivative H).eval 0 - 1) 0 := by
    dsimp only [H]
    rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, sub_zero, one_mul, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, zero_sub]
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hrew : (∑ m ∈ (Polynomial.derivative P).support, (Polynomial.derivative P).coeff m * (-1 : L) ^ m) - 1 =
        ((Polynomial.derivative P).coeff 0 - 1) +
        ∑ m ∈ (Polynomial.derivative P).support.erase 0, (Polynomial.derivative P).coeff m * (-1 : L) ^ m := by
      by_cases h0 : 0 ∈ (Polynomial.derivative P).support
      · rw [← Finset.add_sum_erase (Polynomial.derivative P).support _ h0]; simp; ring
      · rw [Finset.erase_eq_of_notMem h0, Polynomial.notMem_support_iff.mp h0]; ring
    rw [hrew, Polynomial.coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one, hP1, sub_self, zero_add]
    apply hasValGt_sum; intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    rw [Polynomial.coeff_derivative]
    have hnat_ge : ∀ n : ℕ, HasValGe v (n : L) 0 := by
      intro n; induction n with
      | zero => simp [hasValGe_zero]
      | succ n ih => rw [Nat.cast_succ]; exact CoupledAS.hasValGe_add v ih (Or.inr (le_of_eq (addVal_one v).symm))
    have hneg1 : HasValGe v ((-1 : L) ^ m) 0 := by
      simpa using CoupledAS.hasValGe_pow v (CoupledAS.hasValGe_neg v (Or.inr (le_of_eq (addVal_one v).symm))) m
    have h1 := hasValGt_mul_of_gt_ge v (hPm_gt (m + 1) (by omega)) (hnat_ge (m + 1))
    simpa using hasValGt_mul_of_gt_ge v (by simpa using h1) hneg1
  -- Apply Hensel's Lemma to `H`!
  obtain ⟨z, _, hz_root⟩ := hHensel H hH_ge0 hH0_gt hH'0_gt
  dsimp only [H, P] at hz_root
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hz_root
  have hroot := (mul_eq_zero.mp hz_root).resolve_left (inv_ne_zero (hq_noroot x))
  exact hq_noroot (x + c * (z - 1)) hroot

/-! ### 3.3 Artin–Schreier & Artin–Schreier–Witt Finite-Extension Descent (`[E : L] < ∞`) -/

private lemma algebraMap_zcast {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) [Fact p.Prime] [CharP F p] [CharP E p] (c : ZMod p) :
    algebraMap F E (zcast p c) = zcast p c := by
  unfold zcast
  rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast]

/-- Elementary Artin–Schreier degree lemma: if `a ∈ F \ ℘(F)` (char `p`) and `θ ∈ E` satisfies
`θ^p - θ = a`, then `{1, θ, ..., θ^(p-1)}` is `F`-linearly independent in `E`! -/
private lemma as_powers_linearIndep {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) [Fact p.Prime] [CharP F p] [CharP E p]
    {a : F} (ha : ¬ InWP p a) {θ : E} (hθ : wp p θ = algebraMap F E a) :
    LinearIndependent F (fun k : Fin p => θ ^ k.1) := by
  classical
  -- Prove by minimal-degree polynomial in `F[X]` vanishing at `θ`: if `g ≠ 0` has `g.natDegree < p`
  -- and `aeval θ g = 0`, pick a monic `g` of MINIMAL positive degree `1 ≤ d < p` vanishing at `θ`!
  -- Since `X^p - X - C a` vanishes at `θ`, `g ∣ X^p - X - C a` in `F[X]`.
  -- Over `E`, `X^p - X - C a = ∏_{c : ZMod p} (X - C (θ + zcast c))`, so every root of `g` in `E`
  -- has the form `θ + c`, forcing the `X^(d-1)` coefficient of `g` to be `-(d * θ + const) ∈ F`!
  -- Since `1 ≤ d < p`, `d ≠ 0` in `F`, giving `θ ∈ F`, contradicting `ha`!
  rw [Fintype.linearIndependent_iff]
  intro f hf_sum
  by_contra hnot0
  push Not at hnot0
  let g0 : Polynomial F := ∑ k : Fin p, Polynomial.monomial k.1 (f k)
  have hg0_ne : g0 ≠ 0 := by
    obtain ⟨k0, hk0⟩ := hnot0
    intro h0
    have hc := congrArg (fun P : Polynomial F => P.coeff k0.1) h0
    have hsum_c : g0.coeff k0.1 = ∑ k : Fin p, (Polynomial.monomial k.1 (f k)).coeff k0.1 :=
      map_sum (Polynomial.lcoeff F k0.1) _ _
    rw [hsum_c, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single k0] at hc
    · rw [Polynomial.coeff_monomial] at hc; simp at hc; exact hk0 hc
    · intro k _ hk; rw [Polynomial.coeff_monomial]; simp [Fin.val_ne_of_ne hk]
    · intro h; exact (h (Finset.mem_univ k0)).elim
  have hg0_deg : g0.natDegree < p := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    change Finset.univ.sup (fun k : Fin p => (Polynomial.monomial k.1 (f k)).natDegree) < p
    rw [Finset.sup_lt_iff (Fact.out : p.Prime).pos]
    intro k _
    exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) k.2
  have hg0_eval : Polynomial.aeval θ g0 = 0 := by
    dsimp only [g0]
    rw [map_sum]
    simpa [Polynomial.aeval_monomial, Algebra.smul_def] using hf_sum
  have hex_deg : ∃ d : ℕ, ∃ g : Polynomial F, g ≠ 0 ∧ g.natDegree = d ∧ Polynomial.aeval θ g = 0 :=
    ⟨g0.natDegree, g0, hg0_ne, rfl, hg0_eval⟩
  let d := Nat.find hex_deg
  obtain ⟨g_raw, hg_raw_ne, hg_raw_deg, hg_raw_eval⟩ := Nat.find_spec hex_deg
  have hd_lt : d < p := lt_of_le_of_lt (Nat.find_min' hex_deg ⟨g0, hg0_ne, rfl, hg0_eval⟩) hg0_deg
  have hd_pos : 1 ≤ d := by
    by_contra h0; push Not at h0
    have hd0 : g_raw.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hg_raw_ne hg_raw_eval
    simp only [Polynomial.aeval_C] at hg_raw_eval
    have hzero : g_raw.coeff 0 = 0 := (algebraMap F E).injective (by simpa using hg_raw_eval)
    exact hg_raw_ne (by rw [hzero, map_zero])
  let g : Polynomial F := Polynomial.C g_raw.leadingCoeff⁻¹ * g_raw
  have hg_monic : g.Monic := by
    dsimp only [g]; rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg_raw_ne)]
  have hg_deg : g.natDegree = d := by
    dsimp only [g]; rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_raw_ne)), hg_raw_deg]
  have hg_eval : Polynomial.aeval θ g = 0 := by
    dsimp only [g]; rw [map_mul, hg_raw_eval, mul_zero]
  let P_as : Polynomial F := Polynomial.X ^ p - Polynomial.X - Polynomial.C a
  have hP_as_eval : Polynomial.aeval θ P_as = 0 := by
    dsimp only [P_as]; simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change wp p θ - algebraMap F E a = 0; rw [hθ, sub_self]
  have hr_zero : P_as %ₘ g = 0 := by
    by_contra hr_ne
    have hr_lt : (P_as %ₘ g).natDegree < d := by
      rw [← hg_deg]
      have hdeg := Polynomial.degree_modByMonic_lt P_as hg_monic
      exact Polynomial.natDegree_lt_natDegree hr_ne hdeg
    have hr_eval : Polynomial.aeval θ (P_as %ₘ g) = 0 := by
      have hdiv := Polynomial.modByMonic_add_div P_as g
      have hev := congrArg (Polynomial.aeval θ) hdiv
      rw [map_add, map_mul, hg_eval, zero_mul, add_zero, hP_as_eval] at hev
      exact hev
    exact Nat.find_min hex_deg hr_lt ⟨P_as %ₘ g, hr_ne, rfl, hr_eval⟩
  have hg_dvd : g ∣ P_as := (Polynomial.modByMonic_eq_zero_iff_dvd hg_monic).mp hr_zero
  -- Over `E`, `P_as.map (algebraMap F E) = ∏ c : ZMod p, (X - C (θ + zcast p c))`!
  have hP_split : P_as.map (algebraMap F E) =
      ∏ c : ZMod p, (Polynomial.X - Polynomial.C (θ + zcast p c)) := by
    have hprod_eval : ∀ c : ZMod p, (P_as.map (algebraMap F E)).IsRoot (θ + zcast p c) := by
      intro c
      rw [Polynomial.IsRoot.def, Polynomial.eval_map]
      dsimp only [P_as]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hwp_add : (θ + zcast p c) ^ p - (θ + zcast p c) = wp p θ + wp p (zcast p c) := by
        unfold wp; rw [add_pow_char]; ring
      have hwp_z : wp p (zcast p c : E) = 0 := by
        unfold wp zcast
        rw [← map_pow, ZMod.pow_card, sub_self]
      rw [hwp_add, hwp_z, add_zero, hθ, sub_self]
    have hdiv_prod : (∏ c : ZMod p, (Polynomial.X - Polynomial.C (θ + zcast p c))) ∣
        P_as.map (algebraMap F E) := by
      apply Finset.prod_dvd_of_coprime
      · intro c₁ _ c₂ _ hne
        have hdiff : (θ + zcast p c₁) - (θ + zcast p c₂) ≠ 0 := by
          intro h0
          have hz : (zcast p (c₁ - c₂) : E) = 0 := by
            unfold zcast; rw [map_sub]; linear_combination h0
          have hval : ((c₁ - c₂).val : E) = 0 := by simpa [zcast] using hz
          have hcz : c₁ - c₂ = 0 := (ZMod.val_eq_zero _).mp
            (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff E p _).mp hval) (c₁ - c₂).val_lt)
          exact hne (sub_eq_zero.mp hcz)
        refine ⟨Polynomial.C ((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹,
                Polynomial.C ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹, ?_⟩
        have hdiff' : (θ + zcast p c₂) - (θ + zcast p c₁) ≠ 0 := fun h => hdiff (by linear_combination -h)
        have hrew : Polynomial.C ((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ * (Polynomial.X - Polynomial.C (θ + zcast p c₁)) +
            Polynomial.C ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹ * (Polynomial.X - Polynomial.C (θ + zcast p c₂)) =
            Polynomial.C (((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ * -(θ + zcast p c₁) +
              ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹ * -(θ + zcast p c₂)) +
            Polynomial.C (((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ +
              ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹) * Polynomial.X := by
          simp only [map_add, map_mul, map_neg]; ring
        rw [hrew]
        have h1 : ((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ + ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹ = 0 := by
          field_simp [hdiff, hdiff']; ring
        have h2 : ((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ * -(θ + zcast p c₁) +
            ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹ * -(θ + zcast p c₂) = 1 := by
          field_simp [hdiff, hdiff']; ring
        rw [h1, h2, map_zero, zero_mul, add_zero, map_one]
      · intro c _; exact Polynomial.dvd_iff_isRoot.mpr (hprod_eval c)
    have hmonic_P : (P_as.map (algebraMap F E)).Monic := by
      dsimp only [P_as]
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      have hdeg_lt : (Polynomial.X + Polynomial.C (algebraMap F E a)).natDegree < (Polynomial.X ^ p : Polynomial E).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        calc (Polynomial.X + Polynomial.C (algebraMap F E a)).natDegree
            ≤ max Polynomial.X.natDegree (Polynomial.C (algebraMap F E a)).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp [Polynomial.natDegree_X, Polynomial.natDegree_C]
          _ < p := (Fact.out : p.Prime).one_lt
      have hrew : (Polynomial.X : Polynomial E) ^ p - Polynomial.X - Polynomial.C (algebraMap F E a) =
          Polynomial.X ^ p - (Polynomial.X + Polynomial.C (algebraMap F E a)) := by ring
      rw [hrew]
      exact (Polynomial.monic_X_pow p).sub_of_left (Polynomial.degree_lt_degree hdeg_lt)
    have hmonic_prod : (∏ c : ZMod p, (Polynomial.X - Polynomial.C (θ + zcast p c))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C _
    have hdeg_P : (P_as.map (algebraMap F E)).natDegree = p := by
      dsimp only [P_as]
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      have hrew : (Polynomial.X : Polynomial E) ^ p - Polynomial.X - Polynomial.C (algebraMap F E a) =
          Polynomial.X ^ p - (Polynomial.X + Polynomial.C (algebraMap F E a)) := by ring
      rw [hrew, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_X_pow]
        calc (Polynomial.X + Polynomial.C (algebraMap F E a)).natDegree
            ≤ max Polynomial.X.natDegree (Polynomial.C (algebraMap F E a)).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp [Polynomial.natDegree_X, Polynomial.natDegree_C]
          _ < p := (Fact.out : p.Prime).one_lt
    have hdeg_prod : (∏ c : ZMod p, (Polynomial.X - Polynomial.C (θ + zcast p c))).natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]; simp
    obtain ⟨q_fac, hq_fac⟩ := hdiv_prod
    have hq_monic : q_fac.Monic := by
      have h := congrArg Polynomial.leadingCoeff hq_fac
      rw [Polynomial.leadingCoeff_mul, hmonic_P.leadingCoeff, hmonic_prod.leadingCoeff, one_mul] at h
      exact h.symm
    have hq_deg0 : q_fac.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hq_fac
      rw [Polynomial.natDegree_mul hmonic_prod.ne_zero hq_monic.ne_zero, hdeg_P, hdeg_prod] at h
      omega
    have hq_one : q_fac = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg0
    rw [hq_fac, hq_one, mul_one]
  -- Since `g.map (algebraMap F E)` divides `∏_{c : ZMod p} (X - C(θ + c))` and is monic of degree `d`,
  -- it equals `∏_{c ∈ S} (X - C(θ + c))` for some `S : Finset (ZMod p)` of cardinality `d`!
  have hgE_dvd : g.map (algebraMap F E) ∣ ∏ c : ZMod p, (Polynomial.X - Polynomial.C (θ + zcast p c)) := by
    rw [← hP_split]; exact Polynomial.map_dvd (algebraMap F E) hg_dvd
  let S : Finset (ZMod p) := Finset.univ.filter fun c => (g.map (algebraMap F E)).IsRoot (θ + zcast p c)
  have hgE_eq : g.map (algebraMap F E) = ∏ c ∈ S, (Polynomial.X - Polynomial.C (θ + zcast p c)) := by
    -- Every irreducible factor `(X - C(θ + c))` dividing `g.map` has `c ∈ S`, and the remaining
    -- factor divides `∏_{c ∉ S} (X - C(θ + c))` yet shares no root with it, so must be `1`!
    have hdivS : (∏ c ∈ S, (Polynomial.X - Polynomial.C (θ + zcast p c))) ∣ g.map (algebraMap F E) := by
      apply Finset.prod_dvd_of_coprime
      · intro c₁ _ c₂ _ hne
        have hdiff : (θ + zcast p c₁) - (θ + zcast p c₂) ≠ 0 := by
          intro h0
          have hz : (zcast p (c₁ - c₂) : E) = 0 := by unfold zcast; rw [map_sub]; linear_combination h0
          have hval : ((c₁ - c₂).val : E) = 0 := by simpa [zcast] using hz
          exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp
            (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff E p _).mp hval) (c₁ - c₂).val_lt)))
        have hdiff' : (θ + zcast p c₂) - (θ + zcast p c₁) ≠ 0 := fun h => hdiff (by linear_combination -h)
        refine ⟨Polynomial.C ((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹,
                Polynomial.C ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹, ?_⟩
        have hrew : Polynomial.C ((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ * (Polynomial.X - Polynomial.C (θ + zcast p c₁)) +
            Polynomial.C ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹ * (Polynomial.X - Polynomial.C (θ + zcast p c₂)) =
            Polynomial.C (((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ * -(θ + zcast p c₁) +
              ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹ * -(θ + zcast p c₂)) +
            Polynomial.C (((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ +
              ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹) * Polynomial.X := by
          simp only [map_add, map_mul, map_neg]; ring
        rw [hrew]
        have h1 : ((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ + ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹ = 0 := by
          field_simp [hdiff, hdiff']; ring
        have h2 : ((θ + zcast p c₂) - (θ + zcast p c₁))⁻¹ * -(θ + zcast p c₁) +
            ((θ + zcast p c₁) - (θ + zcast p c₂))⁻¹ * -(θ + zcast p c₂) = 1 := by
          field_simp [hdiff, hdiff']; ring
        rw [h1, h2, map_zero, zero_mul, add_zero, map_one]
      · intro c hc; exact Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hc).2
    obtain ⟨Q, hQ⟩ := hdivS
    have hmonic_S : (∏ c ∈ S, (Polynomial.X - Polynomial.C (θ + zcast p c))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C _
    have hmonic_gE : (g.map (algebraMap F E)).Monic := hg_monic.map _
    have hQ_monic : Q.Monic := by
      have h := congrArg Polynomial.leadingCoeff hQ
      rw [Polynomial.leadingCoeff_mul, hmonic_gE.leadingCoeff, hmonic_S.leadingCoeff, one_mul] at h
      exact h.symm
    have hQ_dvd_compl : Q ∣ ∏ c ∈ Finset.univ.filter (fun c => c ∉ S), (Polynomial.X - Polynomial.C (θ + zcast p c)) := by
      have hsplit_univ : (∏ c : ZMod p, (Polynomial.X - Polynomial.C (θ + zcast p c))) =
          (∏ c ∈ S, (Polynomial.X - Polynomial.C (θ + zcast p c))) *
          (∏ c ∈ Finset.univ.filter (fun c => c ∉ S), (Polynomial.X - Polynomial.C (θ + zcast p c))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c => c ∈ S)]
        congr 1; apply Finset.prod_congr _ (fun _ _ => rfl)
        ext c; simp [S]
      rw [hQ, hsplit_univ] at hgE_dvd
      exact (mul_dvd_mul_iff_left hmonic_S.ne_zero).mp hgE_dvd
    -- If `Q` had degree ≥ 1, it would have a root `θ + c` (`c ∉ S`), contradicting `c ∉ S`!
    have hQ_deg0 : Q.natDegree = 0 := by
      by_contra hQpos
      -- Since `Q` divides a product of linear factors `(X - C (θ + c))` (`c ∉ S`), by `Polynomial.splits_of_dvd`
      -- or directly: `Q` has a root in `{θ + c : c ∉ S}`!
      have hQ_not_unit : ¬ IsUnit Q := fun hu => hQpos (Polynomial.natDegree_eq_zero_of_isUnit hu)
      -- Every element `c ∉ S` satisfies `Q.eval (θ + zcast c) ≠ 0`, so `IsCoprime Q (X - C (θ + zcast c))`!
      have hQ_cop : IsCoprime Q (∏ c ∈ Finset.univ.filter (fun c => c ∉ S), (Polynomial.X - Polynomial.C (θ + zcast p c))) := by
        apply IsCoprime.prod_right; intro c hc
        have hc_notS : c ∉ S := (Finset.mem_filter.mp hc).2
        have hQ_ne : Q.eval (θ + zcast p c) ≠ 0 := by
          intro h0; apply hc_notS
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ c, ?_⟩
          rw [Polynomial.IsRoot.def, hQ, Polynomial.eval_mul, h0, mul_zero]
        exact (Polynomial.irreducible_X_sub_C (θ + zcast p c)).coprime_iff_not_dvd.mpr
          (fun hdvd => hQ_ne (Polynomial.dvd_iff_isRoot.mp hdvd)) |>.symm
      exact hQ_not_unit (hQ_cop.isUnit_of_dvd' dvd_rfl hQ_dvd_compl)
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg0, mul_one]
  -- Compare degree and `X^(d-1)` coefficient of `g.map = ∏_{c ∈ S} (X - C(θ + c))`!
  have hS_card : S.card = d := by
    have h1 := congrArg Polynomial.natDegree hgE_eq
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, hg_deg,
      Polynomial.natDegree_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C _] at h1
    simp_rw [Polynomial.natDegree_X_sub_C] at h1
    simpa using h1.symm
  have hcoeff_d1 : ∀ (T : Finset (ZMod p)),
      (∏ c ∈ T, (Polynomial.X - Polynomial.C (θ + zcast p c))).coeff (T.card - 1) =
        if T.card = 0 then 1 else -∑ c ∈ T, (θ + zcast p c) := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hmul : (Polynomial.X - Polynomial.C (θ + zcast p a)) *
          ∏ c ∈ T, (Polynomial.X - Polynomial.C (θ + zcast p c)) =
          Polynomial.X * (∏ c ∈ T, (Polynomial.X - Polynomial.C (θ + zcast p c))) -
          Polynomial.C (θ + zcast p a) * (∏ c ∈ T, (Polynomial.X - Polynomial.C (θ + zcast p c))) := by ring
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hmon_T : (∏ c ∈ T, (Polynomial.X - Polynomial.C (θ + zcast p c))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C _
      have hdeg_T : (∏ c ∈ T, (Polynomial.X - Polynomial.C (θ + zcast p c))).natDegree = T.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C _]
        simp_rw [Polynomial.natDegree_X_sub_C]; simp
      have hlead_T : (∏ c ∈ T, (Polynomial.X - Polynomial.C (θ + zcast p c))).coeff T.card = 1 := by
        rw [← hdeg_T]; exact hmon_T.leadingCoeff
      cases hTc : T.card with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero]
        have hTe : T = ∅ := Finset.card_eq_zero.mp hTc
        subst hTe; simp
      | succ m =>
        rw [Polynomial.coeff_X_mul]
        have hlead_m : (∏ c ∈ T, (Polynomial.X - Polynomial.C (θ + zcast p c))).coeff (m + 1) = 1 := by
          rw [← hTc]; exact hlead_T
        have ih' := ih
        rw [hTc] at ih'
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ih'
        rw [ih', hlead_m, mul_one, Finset.sum_insert ha]; ring
  have hc_eq := congrArg (fun P : Polynomial E => P.coeff (d - 1)) hgE_eq
  rw [Polynomial.coeff_map, ← hS_card, hcoeff_d1 S] at hc_eq
  simp only [hS_card, show d ≠ 0 by omega, ↓reduceIte] at hc_eq
  rw [Finset.sum_add_distrib, Finset.sum_const, hS_card, nsmul_eq_mul] at hc_eq
  have hd_ne_F : (d : F) ≠ 0 := fun h0 => by
    have hdvd := (CharP.cast_eq_zero_iff F p d).mp h0
    have := Nat.eq_zero_of_dvd_of_lt hdvd hd_lt
    omega
  let θ_F : F := (d : F)⁻¹ * (-g.coeff (d - 1) - ∑ c ∈ S, (zcast p c : F))
  have hθ_eq : algebraMap F E θ_F = θ := by
    have hmap_sum : algebraMap F E (∑ c ∈ S, (zcast p c : F)) = ∑ c ∈ S, (zcast p c : E) := by
      rw [map_sum]; apply Finset.sum_congr rfl; intro c _
      exact algebraMap_zcast p c
    have hd_ne_E : (d : E) ≠ 0 := fun h0 => hd_ne_F ((algebraMap F E).injective (by simpa using h0))
    have h1 : (d : E) * θ = algebraMap F E (-g.coeff (d - 1) - ∑ c ∈ S, (zcast p c : F)) := by
      rw [map_sub, map_neg, hmap_sum, hc_eq]; ring
    dsimp only [θ_F]
    rw [map_mul, map_inv₀, map_natCast, ← h1, ← mul_assoc, inv_mul_cancel₀ hd_ne_E, one_mul]
  apply ha; refine ⟨θ_F, (algebraMap F E).injective ?_⟩
  rw [← hθ, ← hθ_eq]; unfold wp; simp

/-- **THEOREM 3B (Artin–Schreier Finite-Extension Kernel Bound — Elementary Zero-Galois Proof):**
For ANY finite field extension `E / L` of characteristic `p`, the quotient `(L ∩ ℘(E)) / ℘(L)`
is **FINITE** (in fact, every `𝔽_p`-linearly independent subset of `L` mod `℘(L)` that splits
in `E` has size `s` with `p^s ≤ Module.finrank L E`)! -/
theorem finite_L_inter_wpE {L E : Type*} [Field L] [Field E] [Algebra L E]
    [FiniteDimensional L E] (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] :
    ∃ K : Finset L, ∀ a : L, InWP p (algebraMap L E a) → ∃ k ∈ K, ASEq p a k := by
  classical
  -- Step 1: Prove by induction on `s` that if `a : Fin s → L` are `𝔽_p`-linearly independent mod `℘(L)`
  -- and `θ : Fin s → E` satisfy `wp p (θ i) = algebraMap L E (a i)`, then the `p^s` monomials
  -- `∏ i, θ i ^ (e i)` (`e : Fin s → Fin p`) are `L`-linearly independent in `E`!
  -- Wait: even simpler! Show by induction on `s` that for any `IntermediateField L E` `F`,
  -- if `F` is generated by `θ_0, ..., θ_{s-1}` with `wp (θ_i) = a_i ∈ L` (`𝔽_p`-independent mod `℘(L)`):
  -- (a) `F` admits `L`-algebra automorphisms `σ_i` (`i < s`) with `σ_i(θ_j) = θ_j + δ_{i,j}`
  -- (b) `L`-linearly independent monomials `∏ θ_i^{e_i}` form a basis of `F` over `L`!
  -- Wait: let's prove `(a)` and `(b)` cleanly together by induction on `s`:
  -- Given `F` with basis `∏_{i<s} θ_i^{e_i}` and automorphisms `σ_0, ..., σ_{s-1}` with `σ_i(θ_j) = θ_j + δ_{i,j}`:
  -- if `w ∈ F` satisfies `wp(w) = algebraMap L E b` (`b ∈ L`), then for every `i < s`,
  -- `wp(σ_i(w) - w) = σ_i(b) - b = 0`, so `σ_i(w) - w = zcast (c_i)` for some `c_i : ZMod p`!
  -- Then `w' := w - ∑ i, zcast (c_i) * θ_i ∈ F` satisfies `σ_i(w') = w'` for ALL `i < s`!
  -- By a 5-line coordinate check on the basis `∏ θ_i^{e_i}`, any element of `F` fixed by ALL `σ_i`
  -- lies in `L`! Hence `b - ∑ c_i a_i = wp(w') ∈ ℘(L)`, contradicting linear independence!
  -- Thus `b ∉ ℘(F)`, so by `as_powers_linearIndep`, `{1, θ_s, ..., θ_s^{p-1}}` is `F`-linearly independent!
  -- Therefore `p^s ≤ Module.finrank L E`!
  -- WAIT A SECOND! We can implement this WITHOUT `IntermediateField` at all — just a `Subalgebra L E`
  -- with a `Basis (Fin s → Fin p) L` (or directly on `Fin s → Fin p → L` via an explicit `RingHom`!)!
  -- Even better: define inductively the predicate on `s : ℕ`:
  -- `∀ (a : Fin s → L) (θ : Fin s → E), (∀ c : Fin s → ZMod p, InWP p (∑ i, zcast p (c i) * a i) → c = 0) →
  --   (∀ i, wp p (θ i) = algebraMap L E (a i)) →
  --   LinearIndependent L (fun e : Fin s → Fin p => ∏ i : Fin s, θ i ^ (e i).1)`!
  have hIndep : ∀ (s : ℕ) (a : Fin s → L) (θ : Fin s → E),
      (∀ c : Fin s → ZMod p, InWP p (∑ i : Fin s, zcast p (c i) * a i) → c = 0) →
      (∀ i : Fin s, wp p (θ i) = algebraMap L E (a i)) →
      LinearIndependent L (fun e : Fin s → Fin p => ∏ i : Fin s, θ i ^ (e i).1) := by
    intro s
    induction s with
    | zero =>
      intro a θ _ _
      rw [Fintype.linearIndependent_iff]
      intro f hf e
      have he : e = Fin.elim0 := funext fun i => i.elim0
      have h1 : (∑ e' : Fin 0 → Fin p, f e' • (∏ i : Fin 0, θ i ^ (e' i).1)) =
          algebraMap L E (f e) := by
        rw [Finset.sum_eq_single e]
        · simp [Algebra.smul_def]
        · intro e' _ hne; exact (hne (funext fun i => i.elim0)).elim
        · intro h; exact (h (Finset.mem_univ e)).elim
      rw [h1] at hf
      exact (algebraMap L E).injective (by simpa using hf)
    | succ s ih =>
      intro a θ hind hwp
      let a' : Fin s → L := fun i => a i.castSucc
      let θ' : Fin s → E := fun i => θ i.castSucc
      have hind' : ∀ c : Fin s → ZMod p, InWP p (∑ i : Fin s, zcast p (c i) * a' i) → c = 0 := by
        intro c hc
        let c_ext : Fin (s + 1) → ZMod p := Fin.snoc c 0
        have hsum : ∑ i : Fin (s + 1), zcast p (c_ext i) * a i = ∑ i : Fin s, zcast p (c i) * a' i := by
          rw [Fin.sum_univ_castSucc]; simp [c_ext, a']
        have h0 := hind c_ext (by rwa [hsum])
        ext i; have := congrFun h0 i.castSucc; simpa [c_ext] using this
      have hLI' := ih a' θ' hind' (fun i => hwp i.castSucc)
      -- Let `F : IntermediateField L E := IntermediateField.adjoin L (Set.range θ')`!
      -- Wait: EVERY element of `Subalgebra.adjoin L (Set.range θ')` is ALREADY an `L`-linear combination
      -- of `∏ i, θ' i ^ (e i).1` (because `θ' i ^ p = θ' i + a' i` reduces all powers `< p`!)!
      -- So `Subalgebra.adjoin L (Set.range θ')` IS a finite-dimensional integral domain over `L`, hence a FIELD!
      let A : Subalgebra L E := Algebra.adjoin L (Set.range θ')
      have hspan : ∀ x ∈ A, x ∈ Submodule.span L (Set.range fun e : Fin s → Fin p => ∏ i : Fin s, θ' i ^ (e i).1) := by
        -- Show `M := span L (range ...)` is closed under `1`, `+`, `•`, and multiplication by each `θ' i`, hence `A ≤ M`!
        let M : Submodule L E := Submodule.span L (Set.range fun e : Fin s → Fin p => ∏ i : Fin s, θ' i ^ (e i).1)
        have h1_mem : (1 : E) ∈ M := by
          apply Submodule.subset_span
          refine ⟨fun _ => ⟨0, (Fact.out : p.Prime).pos⟩, by simp⟩
        have hmul_θ : ∀ (j : Fin s) (x : E), x ∈ M → θ' j * x ∈ M := by
          intro j x hx
          refine Submodule.span_induction (p := fun y _ => θ' j * y ∈ M) ?_ ?_ ?_ ?_ hx
          · rintro y ⟨e, rfl⟩
            by_cases hlt : (e j).1 + 1 < p
            · let e' : Fin s → Fin p := Function.update e j ⟨(e j).1 + 1, hlt⟩
              have heq : θ' j * ∏ i : Fin s, θ' i ^ (e i).1 = ∏ i : Fin s, θ' i ^ (e' i).1 := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
                congr 1
                · simp [e', pow_succ']
                · apply Finset.prod_congr rfl; intro i hi
                  have hne : i ≠ j := (Finset.mem_erase.mp hi).1
                  simp [e', hne]
              rw [heq]; exact Submodule.subset_span ⟨e', rfl⟩
            · have hej : (e j).1 + 1 = p := by have := (e j).2; omega
              let e1 : Fin s → Fin p := Function.update e j ⟨1, (Fact.out : p.Prime).one_lt⟩
              let e0 : Fin s → Fin p := Function.update e j ⟨0, (Fact.out : p.Prime).pos⟩
              have hrew : θ' j * ∏ i : Fin s, θ' i ^ (e i).1 =
                  (∏ i : Fin s, θ' i ^ (e1 i).1) + a' j • (∏ i : Fin s, θ' i ^ (e0 i).1) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
                have hp_eq : θ' j * θ' j ^ (e j).1 = θ' j + algebraMap L E (a' j) := by
                  rw [← pow_succ', hej]
                  have h := hwp j.castSucc; unfold wp at h; linear_combination h
                have hprod_eq1 : ∏ i ∈ Finset.univ.erase j, θ' i ^ (e1 i).1 =
                    ∏ i ∈ Finset.univ.erase j, θ' i ^ (e i).1 :=
                  Finset.prod_congr rfl fun i hi => by simp [e1, (Finset.mem_erase.mp hi).1]
                have hprod_eq0 : ∏ i ∈ Finset.univ.erase j, θ' i ^ (e0 i).1 =
                    ∏ i ∈ Finset.univ.erase j, θ' i ^ (e i).1 :=
                  Finset.prod_congr rfl fun i hi => by simp [e0, (Finset.mem_erase.mp hi).1]
                rw [← mul_assoc, hp_eq, hprod_eq1, hprod_eq0]
                simp [e1, e0, Algebra.smul_def, add_mul]
              rw [hrew]
              exact M.add_mem (Submodule.subset_span ⟨e1, rfl⟩)
                (M.smul_mem (a' j) (Submodule.subset_span ⟨e0, rfl⟩))
          · rw [mul_zero]; exact M.zero_mem
          · intro y z _ _ hy hz; rw [mul_add]; exact M.add_mem hy hz
          · intro c y _ hy; rw [mul_smul_comm]; exact M.smul_mem c hy
        have hmul_M : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
          intro x hx y hy
          refine Submodule.span_induction (p := fun z _ => z * y ∈ M) ?_ ?_ ?_ ?_ hx
          · rintro z ⟨e, rfl⟩
            have hprod : ∀ (S : Finset (Fin s)), (∏ i ∈ S, θ' i ^ (e i).1) * y ∈ M := by
              intro S; induction S using Finset.induction_on with
              | empty => simpa using hy
              | insert j S hj ihS =>
                rw [Finset.prod_insert hj, mul_assoc]
                have hpow : ∀ n : ℕ, ∀ w ∈ M, θ' j ^ n * w ∈ M := by
                  intro n; induction n with
                  | zero => intro w hw; simpa using hw
                  | succ n ihn => intro w hw; rw [pow_succ', mul_assoc]; exact hmul_θ j _ (ihn w hw)
                exact hpow (e j).1 _ ihS
            exact hprod Finset.univ
          · rw [zero_mul]; exact M.zero_mem
          · intro z₁ z₂ _ _ h₁ h₂; rw [add_mul]; exact M.add_mem h₁ h₂
          · intro c z _ hz; rw [smul_mul_assoc]; exact M.smul_mem c hz
        let S_alg : Subalgebra L E :=
          { carrier := M
            add_mem' := fun hx hy => M.add_mem hx hy
            zero_mem' := M.zero_mem
            one_mem' := h1_mem
            mul_mem' := fun hx hy => hmul_M _ hx _ hy
            algebraMap_mem' := fun c => by
              rw [Algebra.algebraMap_eq_smul_one]; exact M.smul_mem c h1_mem }
        have hle : A ≤ S_alg := Algebra.adjoin_le fun y hy => by
          obtain ⟨j, rfl⟩ := hy
          have h := hmul_θ j 1 h1_mem; rwa [mul_one] at h
        intro x hx; exact hle hx
      -- Build the `L`-basis `bas` of `A` FIRST, then deduce `F.toSubalgebra = A` in 8 lines!
      have hmemA : ∀ e : Fin s → Fin p, (∏ i : Fin s, θ' i ^ (e i).1) ∈ A := fun e =>
        A.prod_mem fun i _ => A.pow_mem (Algebra.subset_adjoin ⟨i, rfl⟩) _
      let vA : (Fin s → Fin p) → A := fun e => ⟨∏ i : Fin s, θ' i ^ (e i).1, hmemA e⟩
      have hvA_LI : LinearIndependent L vA := by
        have : (A.val.toLinearMap) ∘ vA = fun e => ∏ i : Fin s, θ' i ^ (e i).1 := rfl
        exact LinearIndependent.of_comp A.val.toLinearMap (by rwa [this])
      have hvA_span : ⊤ ≤ Submodule.span L (Set.range vA) := by
        intro x _; have hx := hspan x.1 x.2
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx ⊢
        obtain ⟨c, hc⟩ := hx
        refine ⟨c, Subtype.ext ?_⟩
        have hsum_val : (c.sum fun e r => r • vA e).1 = c.sum fun e r => r • (∏ i : Fin s, θ' i ^ (e i).1) := by
          unfold Finsupp.sum
          change A.val (∑ e ∈ c.support, c e • vA e) = _
          rw [map_sum A.val]
          rfl
        rw [hsum_val]; exact hc
      let bas : Module.Basis (Fin s → Fin p) L A := Module.Basis.mk hvA_LI hvA_span
      have : FiniteDimensional L A := Module.Finite.of_basis bas
      let F : IntermediateField L E := IntermediateField.adjoin L (Set.range θ')
      have hF_eq_A : F.toSubalgebra = A := by
        -- Build `A_field : IntermediateField L E` with `A_field.toSubalgebra = A`!
        let A_field : IntermediateField L E :=
          { A with
            inv_mem' := fun x hx => by
              by_cases hx0 : x = 0
              · subst hx0; rw [inv_zero]; exact A.zero_mem
              · -- Multiplication by `⟨x, hx⟩` on finite-dimensional `A` is injective, hence surjective!
                let mulX : A →ₗ[L] A := LinearMap.mulLeft L (⟨x, hx⟩ : A)
                have hinj : Function.Injective mulX := fun y₁ y₂ h => Subtype.ext (by
                  have h' := congrArg Subtype.val h
                  exact mul_left_cancel₀ hx0 h')
                have hsurj : Function.Surjective mulX := LinearMap.injective_iff_surjective.mp hinj
                obtain ⟨y, hy⟩ := hsurj 1
                have hy_eq : x * y.1 = 1 := congrArg Subtype.val hy
                have hinv_eq : x⁻¹ = y.1 := by
                  rw [← mul_one x⁻¹, ← hy_eq, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
                rw [hinv_eq]; exact y.2 }
        apply le_antisymm
        · have hle : F ≤ A_field := IntermediateField.adjoin_le_iff.mpr fun y hy => Algebra.subset_adjoin hy
          exact hle
        · exact Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin L _ hy
      -- Now show `a (Fin.last s) ∉ wp(F)`!
      have ha_last_not_wp : ¬ InWP p (algebraMap L F (a (Fin.last s))) := by
        rintro ⟨w, hw⟩
        have hwA : w.1 ∈ A := by rw [← hF_eq_A]; exact w.2
        let evalAt : (Fin s → E) → (MvPolynomial (Fin s) L →ₐ[L] E) := fun y => MvPolynomial.aeval y
        let liftP : A → MvPolynomial (Fin s) L := fun x =>
          ∑ e : Fin s → Fin p, MvPolynomial.C (bas.repr x e) * ∏ i : Fin s, MvPolynomial.X i ^ (e i).1
        have heval_liftP : ∀ x : A, evalAt θ' (liftP x) = x.1 := by
          intro x; dsimp only [liftP, evalAt]
          rw [map_sum]
          have h1 : ∑ e : Fin s → Fin p, MvPolynomial.aeval θ'
              (MvPolynomial.C (bas.repr x e) * ∏ i : Fin s, MvPolynomial.X i ^ (e i).1) =
              (∑ e : Fin s → Fin p, bas.repr x e • vA e).1 := by
            change _ = A.val (∑ e : Fin s → Fin p, bas.repr x e • vA e)
            rw [map_sum A.val]
            apply Finset.sum_congr rfl; intro e _
            simp [vA, Algebra.smul_def, map_prod]
          rw [h1]
          have hsum := bas.sum_repr x
          have hbas : ∀ e, bas e = vA e := fun e => by simp [bas]
          simp_rw [hbas] at hsum
          rw [hsum]
        -- Reduction of any `P : MvPolynomial (Fin s) L` modulo `X_i^p - X_i - C (a' i)`:
        -- `evalAt y P = 0` whenever `evalAt θ' P = 0` and `∀ i, wp p (y i) = algebraMap L E (a' i)`!
        have hker_invar : ∀ (y : Fin s → E), (∀ i : Fin s, wp p (y i) = algebraMap L E (a' i)) →
            ∀ P : MvPolynomial (Fin s) L, evalAt θ' P = 0 → evalAt y P = 0 := by
          intro y hy P hP0
          -- Prove by strong induction on `∑ d ∈ P.support, ∑ i, d i` (total sum of exponents) that
          -- `∃ Q : MvPolynomial (Fin s) L, (∀ d ∈ Q.support, ∀ i, d i < p) ∧ evalAt θ' Q = evalAt θ' P ∧ evalAt y Q = evalAt y P`!
          have hex_red : ∀ (P : MvPolynomial (Fin s) L),
              ∃ Q : MvPolynomial (Fin s) L,
                (∀ d ∈ Q.support, ∀ i : Fin s, d i < p) ∧
                evalAt θ' Q = evalAt θ' P ∧ evalAt y Q = evalAt y P := by
            intro P0
            -- Prove for a single monomial `C c * ∏ X_i^{d_i}` by induction on `∑ i, d i`, then sum over `P0.support`!
            have hmono : ∀ (N : ℕ) (d : Fin s →₀ ℕ), (∑ i : Fin s, d i) = N →
                ∃ Q : MvPolynomial (Fin s) L,
                  (∀ m ∈ Q.support, ∀ i : Fin s, m i < p) ∧
                  evalAt θ' Q = ∏ i : Fin s, θ' i ^ d i ∧
                  evalAt y Q = ∏ i : Fin s, y i ^ d i := by
              intro N
              induction N using Nat.strong_induction_on with
              | ind N ihN =>
                intro d hdN
                by_cases hall : ∀ i : Fin s, d i < p
                · refine ⟨MvPolynomial.monomial d 1, ?_, ?_, ?_⟩
                  · intro m hm i
                    have hmd : m = d := by
                      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
                      by_contra hne; exact hm (by simp [Ne.symm hne])
                    rw [hmd]; exact hall i
                  · simp [evalAt, MvPolynomial.aeval_monomial, Finsupp.prod]
                    apply Finset.prod_subset (Finset.subset_univ _)
                    intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
                  · simp [evalAt, MvPolynomial.aeval_monomial, Finsupp.prod]
                    apply Finset.prod_subset (Finset.subset_univ _)
                    intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
                · push Not at hall
                  obtain ⟨i₀, hi₀⟩ := hall
                  -- Replace `d i₀ ≥ p` by `d i₀ - p + 1` and `d i₀ - p` using `z^p = z + a' i₀`!
                  let d1 : Fin s →₀ ℕ := d.update i₀ (d i₀ - p + 1)
                  let d0 : Fin s →₀ ℕ := d.update i₀ (d i₀ - p)
                  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
                  have hlt1 : (∑ i : Fin s, d1 i) < N := by
                    rw [← hdN, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
                      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
                    have hrest : ∑ i ∈ Finset.univ.erase i₀, d1 i = ∑ i ∈ Finset.univ.erase i₀, d i :=
                      Finset.sum_congr rfl fun i hi => by simp [d1, (Finset.mem_erase.mp hi).1]
                    rw [hrest]; simp only [d1, Finsupp.coe_update, Function.update_self]; omega
                  have hlt0 : (∑ i : Fin s, d0 i) < N := by
                    rw [← hdN, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
                      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
                    have hrest : ∑ i ∈ Finset.univ.erase i₀, d0 i = ∑ i ∈ Finset.univ.erase i₀, d i :=
                      Finset.sum_congr rfl fun i hi => by simp [d0, (Finset.mem_erase.mp hi).1]
                    rw [hrest]; simp only [d0, Finsupp.coe_update, Function.update_self]; omega
                  obtain ⟨Q1, hQ1_lt, hQ1_θ, hQ1_y⟩ := ihN _ hlt1 d1 rfl
                  obtain ⟨Q0, hQ0_lt, hQ0_θ, hQ0_y⟩ := ihN _ hlt0 d0 rfl
                  refine ⟨Q1 + MvPolynomial.C (a' i₀) * Q0, ?_, ?_, ?_⟩
                  · intro m hm i
                    have hm' : m ∈ Q1.support ∨ m ∈ (MvPolynomial.C (a' i₀) * Q0).support :=
                      Finset.mem_union.mp (MvPolynomial.support_add hm)
                    rcases hm' with hm1 | hm0
                    · exact hQ1_lt m hm1 i
                    · have hmQ0 : m ∈ Q0.support := by
                        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm0
                        exact MvPolynomial.mem_support_iff.mpr fun h => hm0 (by rw [h, mul_zero])
                      exact hQ0_lt m hmQ0 i
                  · rw [map_add, map_mul, MvPolynomial.aeval_C, hQ1_θ, hQ0_θ]
                    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
                    have hr1 : ∏ i ∈ Finset.univ.erase i₀, θ' i ^ d1 i = ∏ i ∈ Finset.univ.erase i₀, θ' i ^ d i :=
                      Finset.prod_congr rfl fun i hi => by simp [d1, (Finset.mem_erase.mp hi).1]
                    have hr0 : ∏ i ∈ Finset.univ.erase i₀, θ' i ^ d0 i = ∏ i ∈ Finset.univ.erase i₀, θ' i ^ d i :=
                      Finset.prod_congr rfl fun i hi => by simp [d0, (Finset.mem_erase.mp hi).1]
                    rw [hr1, hr0]; simp only [d1, d0, Finsupp.coe_update, Function.update_self]
                    have hpow : θ' i₀ ^ d i₀ = θ' i₀ ^ (d i₀ - p + 1) + algebraMap L E (a' i₀) * θ' i₀ ^ (d i₀ - p) := by
                      have h1 : θ' i₀ ^ d i₀ = θ' i₀ ^ p * θ' i₀ ^ (d i₀ - p) := by
                        rw [← pow_add, Nat.add_sub_cancel' hi₀]
                      have hp_eq : θ' i₀ ^ p = θ' i₀ + algebraMap L E (a' i₀) := by
                        have h := hwp i₀.castSucc; unfold wp at h; linear_combination h
                      rw [h1, hp_eq, add_mul, pow_succ']
                    rw [hpow]; ring
                  · rw [map_add, map_mul, MvPolynomial.aeval_C, hQ1_y, hQ0_y]
                    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
                    have hr1 : ∏ i ∈ Finset.univ.erase i₀, y i ^ d1 i = ∏ i ∈ Finset.univ.erase i₀, y i ^ d i :=
                      Finset.prod_congr rfl fun i hi => by simp [d1, (Finset.mem_erase.mp hi).1]
                    have hr0 : ∏ i ∈ Finset.univ.erase i₀, y i ^ d0 i = ∏ i ∈ Finset.univ.erase i₀, y i ^ d i :=
                      Finset.prod_congr rfl fun i hi => by simp [d0, (Finset.mem_erase.mp hi).1]
                    rw [hr1, hr0]; simp only [d1, d0, Finsupp.coe_update, Function.update_self]
                    have hpow : y i₀ ^ d i₀ = y i₀ ^ (d i₀ - p + 1) + algebraMap L E (a' i₀) * y i₀ ^ (d i₀ - p) := by
                      have h1 : y i₀ ^ d i₀ = y i₀ ^ p * y i₀ ^ (d i₀ - p) := by
                        rw [← pow_add, Nat.add_sub_cancel' hi₀]
                      have hp_eq : y i₀ ^ p = y i₀ + algebraMap L E (a' i₀) := by
                        have h := hy i₀; unfold wp at h; linear_combination h
                      rw [h1, hp_eq, add_mul, pow_succ']
                    rw [hpow]; ring
            choose Q_of hQ_lt hQ_θ hQ_y using fun d : Fin s →₀ ℕ => hmono _ d rfl
            refine ⟨∑ d ∈ P0.support, MvPolynomial.C (P0.coeff d) * Q_of d, ?_, ?_, ?_⟩
            · intro m hm i
              obtain ⟨d, _, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hmd
              exact hQ_lt d m (MvPolynomial.mem_support_iff.mpr fun h => hmd (by rw [h, mul_zero])) i
            · rw [map_sum]; conv_rhs => rw [P0.as_sum, map_sum]
              apply Finset.sum_congr rfl; intro d _
              rw [map_mul, MvPolynomial.aeval_C, hQ_θ d, MvPolynomial.aeval_monomial]
              congr 1; unfold Finsupp.prod
              symm; apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi]; exact pow_zero _
            · rw [map_sum]; conv_rhs => rw [P0.as_sum, map_sum]
              apply Finset.sum_congr rfl; intro d _
              rw [map_mul, MvPolynomial.aeval_C, hQ_y d, MvPolynomial.aeval_monomial]
              congr 1; unfold Finsupp.prod
              symm; apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi]; exact pow_zero _
          obtain ⟨Q, hQ_lt, hQ_θ, hQ_y⟩ := hex_red P
          rw [hP0] at hQ_θ
          have hQ0 : Q = 0 := by
            let fQ : (Fin s → Fin p) → L := fun e => Q.coeff (Finsupp.equivFunOnFinite.symm fun i => (e i).1)
            have hQ_sum : ∑ e : Fin s → Fin p, fQ e • (∏ i : Fin s, θ' i ^ (e i).1) = 0 := by
              rw [← hQ_θ, Q.as_sum, map_sum]
              let emb : (Fin s → Fin p) → (Fin s →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i).1
              have hemb_inj : Function.Injective emb := fun e₁ e₂ h => funext fun i => Fin.ext (by
                have := congrFun (congrArg Finsupp.equivFunOnFinite h) i; simpa [emb] using this)
              have hsub : Q.support ⊆ Finset.univ.image emb := fun d hd =>
                Finset.mem_image.mpr ⟨fun i => ⟨d i, hQ_lt d hd i⟩, Finset.mem_univ _, by ext i; simp [emb]⟩
              rw [Finset.sum_subset hsub]
              · rw [Finset.sum_image (fun e₁ _ e₂ _ h => hemb_inj h)]
                apply Finset.sum_congr rfl; intro e _
                rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
                congr 1; unfold Finsupp.prod
                symm; apply Finset.prod_subset (Finset.subset_univ _)
                intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi]; exact pow_zero _
              · intro d _ hd_not
                rw [MvPolynomial.notMem_support_iff.mp hd_not, map_zero, map_zero]
            have hfQ0 := (Fintype.linearIndependent_iff.mp hLI') fQ hQ_sum
            ext d
            by_cases hd : d ∈ Q.support
            · let e : Fin s → Fin p := fun i => ⟨d i, hQ_lt d hd i⟩
              have he_eq : Finsupp.equivFunOnFinite.symm (fun i => (e i).1) = d := by ext i; simp [e]
              have := hfQ0 e; dsimp only [fQ] at this; rw [he_eq] at this; simpa using this
            · simpa using MvPolynomial.notMem_support_iff.mp hd
          rw [← hQ_y, hQ0, map_zero]
        let θ_shift : Fin s → Fin s → E := fun j i => if i = j then θ' i + 1 else θ' i
        have hshift_wp : ∀ (j i : Fin s), wp p (θ_shift j i) = algebraMap L E (a' i) := fun j i => by
          dsimp only [θ_shift]; split_ifs
          · unfold wp; rw [add_pow_char, one_pow]
            have h1 : θ' i ^ p + 1 - (θ' i + 1) = wp p (θ' i) := by unfold wp; ring
            rw [h1]; exact hwp i.castSucc
          · exact hwp i.castSucc
        let σ : Fin s → A → E := fun j x => evalAt (θ_shift j) (liftP x)
        have hσ_add : ∀ (j : Fin s) (x y : A), σ j (x + y) = σ j x + σ j y := fun j x y => by
          dsimp only [σ]
          have h0 : evalAt θ' (liftP (x + y) - (liftP x + liftP y)) = 0 := by
            rw [map_sub, map_add, heval_liftP, heval_liftP, heval_liftP]; simp
          have h1 := hker_invar (θ_shift j) (hshift_wp j) _ h0
          rw [map_sub, map_add] at h1; exact sub_eq_zero.mp h1
        have hσ_mul : ∀ (j : Fin s) (x y : A), σ j (x * y) = σ j x * σ j y := fun j x y => by
          dsimp only [σ]
          have h0 : evalAt θ' (liftP (x * y) - liftP x * liftP y) = 0 := by
            rw [map_sub, map_mul, heval_liftP, heval_liftP, heval_liftP]; simp
          have h1 := hker_invar (θ_shift j) (hshift_wp j) _ h0
          rw [map_sub, map_mul] at h1; exact sub_eq_zero.mp h1
        have hσ_pow : ∀ (j : Fin s) (x : A) (k : ℕ), σ j (x ^ k) = (σ j x) ^ k := fun j x k => by
          induction k with
          | zero =>
            dsimp only [σ]
            have h0 : evalAt θ' (liftP 1 - 1) = 0 := by rw [map_sub, map_one, heval_liftP]; simp
            exact sub_eq_zero.mp (by simpa using hker_invar (θ_shift j) (hshift_wp j) _ h0)
          | succ k ihk => rw [pow_succ, hσ_mul, ihk, pow_succ]
        have hσ_alg : ∀ (j : Fin s) (c : L), σ j (algebraMap L A c) = algebraMap L E c := fun j c => by
          dsimp only [σ]
          have h0 : evalAt θ' (liftP (algebraMap L A c) - MvPolynomial.C c) = 0 := by
            rw [map_sub, heval_liftP]; simp [evalAt]
          have h1 := hker_invar (θ_shift j) (hshift_wp j) _ h0
          rw [map_sub, MvPolynomial.aeval_C] at h1; exact sub_eq_zero.mp h1
        have hσ_θ : ∀ (j i : Fin s), σ j ⟨θ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = θ_shift j i := fun j i => by
          dsimp only [σ]
          have h0 : evalAt θ' (liftP ⟨θ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ - MvPolynomial.X i) = 0 := by
            rw [map_sub, heval_liftP]; simp [evalAt]
          have h1 := hker_invar (θ_shift j) (hshift_wp j) _ h0
          rw [map_sub, MvPolynomial.aeval_X] at h1; exact sub_eq_zero.mp h1
        -- Let `wA : A := ⟨w.1, hwA⟩`. Then `wp (σ j wA - w.1) = 0`, so `σ j wA - w.1 = zcast p (c j)`!
        let wA : A := ⟨w.1, hwA⟩
        have hwp_wA : wA ^ p - wA = algebraMap L A (a (Fin.last s)) := Subtype.ext (by
          have hwE := congrArg Subtype.val hw
          simpa [wA, wp] using hwE)
        have hσ_diff : ∀ j : Fin s, ∃ c : ZMod p, σ j wA - w.1 = zcast p c := by
          intro j
          have hwp0 : wp p (σ j wA - w.1) = 0 := by
            have h1 : σ j (wA ^ p) - σ j wA = algebraMap L E (a (Fin.last s)) := by
              have h2 := congrArg (σ j) (show wA ^ p = wA + algebraMap L A (a (Fin.last s)) by linear_combination hwp_wA)
              rw [hσ_add, hσ_alg] at h2; linear_combination h2
            rw [hσ_pow] at h1
            have hwE : w.1 ^ p - w.1 = algebraMap L E (a (Fin.last s)) := by
              have := congrArg Subtype.val hw; simpa [wp] using this
            unfold wp; rw [sub_pow_char]; linear_combination h1 - hwE
          -- Roots of `Z^p - Z = 0` in field `E` of char `p` are `zcast p c` (`c : ZMod p`)!
          have hroots : ∀ z : E, wp p z = 0 → ∃ c : ZMod p, z = zcast p c := by
            intro z hz
            let Qz : Polynomial E := Polynomial.X ^ p - Polynomial.X
            have hQz_split : Qz = ∏ c : ZMod p, (Polynomial.X - Polynomial.C (zcast p c)) := by
              have hdiv : (∏ c : ZMod p, (Polynomial.X - Polynomial.C (zcast p c))) ∣ Qz := by
                apply Finset.prod_dvd_of_coprime
                · intro c₁ _ c₂ _ hne
                  have hd : (zcast p c₁ : E) - zcast p c₂ ≠ 0 := by
                    intro h0; have hz' : (zcast p (c₁ - c₂) : E) = 0 := by unfold zcast; rw [map_sub]; exact h0
                    exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp
                      (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff E p _).mp (by simpa [zcast] using hz')) (c₁ - c₂).val_lt)))
                  have hd' : (zcast p c₂ : E) - zcast p c₁ ≠ 0 := fun h => hd (by linear_combination -h)
                  refine ⟨Polynomial.C ((zcast p c₂ : E) - zcast p c₁)⁻¹, Polynomial.C ((zcast p c₁ : E) - zcast p c₂)⁻¹, ?_⟩
                  have hrew : Polynomial.C ((zcast p c₂ : E) - zcast p c₁)⁻¹ * (Polynomial.X - Polynomial.C (zcast p c₁)) +
                      Polynomial.C ((zcast p c₁ : E) - zcast p c₂)⁻¹ * (Polynomial.X - Polynomial.C (zcast p c₂)) =
                      Polynomial.C (((zcast p c₂ : E) - zcast p c₁)⁻¹ * -(zcast p c₁) + ((zcast p c₁ : E) - zcast p c₂)⁻¹ * -(zcast p c₂)) +
                      Polynomial.C (((zcast p c₂ : E) - zcast p c₁)⁻¹ + ((zcast p c₁ : E) - zcast p c₂)⁻¹) * Polynomial.X := by
                    simp only [map_add, map_mul, map_neg]; ring
                  rw [hrew]
                  have h1 : ((zcast p c₂ : E) - zcast p c₁)⁻¹ + ((zcast p c₁ : E) - zcast p c₂)⁻¹ = 0 := by field_simp [hd, hd']; ring
                  have h2 : ((zcast p c₂ : E) - zcast p c₁)⁻¹ * -(zcast p c₁) + ((zcast p c₁ : E) - zcast p c₂)⁻¹ * -(zcast p c₂) = 1 := by field_simp [hd, hd']; ring
                  rw [h1, h2, map_zero, zero_mul, add_zero, map_one]
                · intro c _
                  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
                  dsimp only [Qz]; simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
                  unfold zcast; rw [← map_pow, ZMod.pow_card, sub_self]
              obtain ⟨q0, hq0⟩ := hdiv
              have hmonP : (∏ c : ZMod p, (Polynomial.X - Polynomial.C (zcast p c : E))).Monic :=
                Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
              have hmonQ : Qz.Monic := (Polynomial.monic_X_pow p).sub_of_left
                (Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact (Fact.out : p.Prime).one_lt))
              have hq0_mon : q0.Monic := by
                have h := congrArg Polynomial.leadingCoeff hq0
                rw [Polynomial.leadingCoeff_mul, hmonQ.leadingCoeff, hmonP.leadingCoeff, one_mul] at h; exact h.symm
              have hdegQ : Qz.natDegree = p := by
                dsimp only [Qz]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
                · exact Polynomial.natDegree_X_pow p
                · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact (Fact.out : p.Prime).one_lt
              have hdegP : (∏ c : ZMod p, (Polynomial.X - Polynomial.C (zcast p c : E))).natDegree = p := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]; simp
              have hq0_deg : q0.natDegree = 0 := by
                have h := congrArg Polynomial.natDegree hq0
                rw [Polynomial.natDegree_mul hmonP.ne_zero hq0_mon.ne_zero, hdegQ, hdegP] at h; omega
              rw [hq0, Polynomial.eq_one_of_monic_natDegree_zero hq0_mon hq0_deg, mul_one]
            have hev : Qz.eval z = 0 := by simpa [Qz, wp] using hz
            rw [hQz_split, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev
            obtain ⟨c, _, hc⟩ := hev
            exact ⟨c, sub_eq_zero.mp (by simpa using hc)⟩
          exact hroots _ hwp0
        choose c_vec hc_vec using hσ_diff
        -- Form `w₀ := wA - ∑ j, zcast (c_vec j) • ⟨θ' j, ...⟩ ∈ A`! It satisfies `σ j w₀ = w₀.1` for ALL `j`!
        let w₀ : A := wA - ∑ j : Fin s, (zcast p (c_vec j) : L) • ⟨θ' j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
        have hσ_fix : ∀ j : Fin s, σ j w₀ = w₀.1 := by
          intro j
          have hσ_sub : ∀ x y : A, σ j (x - y) = σ j x - σ j y := fun x y => by
            have h := hσ_add j (x - y) y; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
          have hσ_sum : ∀ (S : Finset (Fin s)) (g : Fin s → A), σ j (∑ i ∈ S, g i) = ∑ i ∈ S, σ j (g i) := by
            intro S g; induction S using Finset.induction_on with
            | empty =>
              have h := hσ_alg j 0; simpa using h
            | insert i S hi ihS => rw [Finset.sum_insert hi, hσ_add, ihS, Finset.sum_insert hi]
          have hσ_smul : ∀ (r : L) (x : A), σ j (r • x) = algebraMap L E r * σ j x := fun r x => by
            rw [Algebra.smul_def, hσ_mul, hσ_alg]
          dsimp only [w₀]
          rw [hσ_sub, hσ_sum]
          have hzc_map : ∀ c : ZMod p, algebraMap L E (zcast p c : L) = (zcast p c : E) :=
            algebraMap_zcast p
          have hsum_diff : (∑ i : Fin s, σ j ((zcast p (c_vec i) : L) • ⟨θ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)) -
              (∑ i : Fin s, (zcast p (c_vec i) : E) * θ' i) = zcast p (c_vec j) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
            · rw [hσ_smul, hσ_θ j j, hzc_map]; simp [θ_shift]; ring
            · intro i _ hij
              rw [hσ_smul, hσ_θ j i, hzc_map]; simp [θ_shift, hij]
            · intro h; exact (h (Finset.mem_univ j)).elim
          have hsub_val : (wA - ∑ i : Fin s, (zcast p (c_vec i) : L) • ⟨θ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩).1 =
              w.1 - ∑ i : Fin s, (zcast p (c_vec i) : E) * θ' i := by
            change A.val (wA - ∑ i : Fin s, (zcast p (c_vec i) : L) • ⟨θ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩) = _
            rw [map_sub, map_sum A.val]
            congr 1; apply Finset.sum_congr rfl; intro i _
            rw [map_smul, Algebra.smul_def, hzc_map]; rfl
          rw [hsub_val]; linear_combination hc_vec j - hsum_diff
        -- Show `w₀.1 = algebraMap L E (bas.repr w₀ 0)` (every `e ≠ 0` has `bas.repr w₀ e = 0`)!
        have hw₀_in_L : w₀.1 = algebraMap L E (bas.repr w₀ (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)) := by
          -- If some `e ≠ 0` has `bas.repr w₀ e ≠ 0`, pick `j : Fin s` with `e j > 0`, and pick `e`
          -- MAXIMIZING `(e j).1` among all `e` with `bas.repr w₀ e ≠ 0`!
          -- In `σ j w₀ - w₀.1 = 0`, the monomial `e' := update e j (e j - 1)` receives `(e j : L) * bas.repr w₀ e`
          -- from `e` and ZERO from any other `e₂` (since `(e₂ j).1 ≤ (e j).1`!), forcing `(e j : L) * bas.repr w₀ e = 0`,
          -- contradiction since `1 ≤ (e j).1 < p`!
          have hzero_all : ∀ e : Fin s → Fin p, (∃ j : Fin s, 0 < (e j).1) → bas.repr w₀ e = 0 := by
            intro e hex
            obtain ⟨j, hj⟩ := hex
            by_contra hne
            let S_nz : Finset (Fin s → Fin p) := Finset.univ.filter fun e' => bas.repr w₀ e' ≠ 0 ∧ ∀ i, i ≠ j → e' i = e i
            have he_mem : e ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne, fun _ _ => rfl⟩
            obtain ⟨e_max, he_max_mem, he_max_le⟩ := Finset.exists_max_image S_nz (fun e' => (e' j).1) ⟨e, he_mem⟩
            have hmax_pos : 1 ≤ (e_max j).1 := by
              have := he_max_le e he_mem; omega
            have hmax_ne : bas.repr w₀ e_max ≠ 0 := (Finset.mem_filter.mp he_max_mem).2.1
            have hmax_eq : ∀ i, i ≠ j → e_max i = e i := (Finset.mem_filter.mp he_max_mem).2.2
            -- Expand `σ j w₀ - w₀.1 = 0` in the `L`-linearly independent basis `vA`!
            let e_tgt : Fin s → Fin p := Function.update e_max j ⟨(e_max j).1 - 1, by have := (e_max j).2; omega⟩
            -- Directly expand `evalAt (θ_shift j) (liftP w₀) - evalAt θ' (liftP w₀) = 0`:
            have hdiff0 : evalAt (θ_shift j) (liftP w₀) - evalAt θ' (liftP w₀) = 0 := by
              rw [heval_liftP]; exact sub_eq_zero.mpr (hσ_fix j)
            -- Rewrite `liftP w₀` evaluated at `θ_shift j` as a linear combination of `∏ θ' i ^ (e' i).1`!
            -- Notice `(θ' j + 1)^k = ∑_{r ≤ k} C(k, r) θ' j^r`, so the coefficient of `∏ θ' i ^ (e_tgt i).1`
            -- in `σ j w₀ - w₀.1` is `∑_{e' : ∀ i ≠ j, e' i = e_max i ∧ e' j > e_tgt j} bas.repr w₀ e' * C(e' j, e_tgt j)`!
            -- Since `e_max j` is MAXIMAL in `S_nz`, ONLY `e' = e_max` contributes, with coeff
            -- `bas.repr w₀ e_max * Nat.choose (e_max j).1 ((e_max j).1 - 1) = bas.repr w₀ e_max * (e_max j).1 ≠ 0`!
            let coeffOf : (Fin s → Fin p) → L := fun e' =>
              ∑ e1 : Fin s → Fin p,
                if (∀ i, i ≠ j → e1 i = e' i) ∧ (e' j).1 < (e1 j).1 then
                  bas.repr w₀ e1 * (Nat.choose (e1 j).1 (e' j).1 : L)
                else 0
            have hdiff_eq : ∑ e' : Fin s → Fin p, coeffOf e' • (∏ i : Fin s, θ' i ^ (e' i).1) = 0 := by
              rw [← hdiff0]; dsimp only [liftP, evalAt]
              rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
              -- Expand each `e1` term: `(θ' j + 1)^(e1 j) - θ' j^(e1 j) = ∑_{r < e1 j} C(e1 j, r) θ' j^r`!
              have hterm : ∀ e1 : Fin s → Fin p,
                  MvPolynomial.aeval (θ_shift j) (MvPolynomial.C (bas.repr w₀ e1) * ∏ i : Fin s, MvPolynomial.X i ^ (e1 i).1) -
                  MvPolynomial.aeval θ' (MvPolynomial.C (bas.repr w₀ e1) * ∏ i : Fin s, MvPolynomial.X i ^ (e1 i).1) =
                  ∑ e' : Fin s → Fin p,
                    (if (∀ i, i ≠ j → e1 i = e' i) ∧ (e' j).1 < (e1 j).1 then
                      bas.repr w₀ e1 * (Nat.choose (e1 j).1 (e' j).1 : L) else 0) •
                      (∏ i : Fin s, θ' i ^ (e' i).1) := by
                intro e1
                simp only [map_mul, MvPolynomial.aeval_C, map_prod, map_pow, MvPolynomial.aeval_X]
                rw [← mul_sub, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
                have hrest : ∏ i ∈ Finset.univ.erase j, θ_shift j i ^ (e1 i).1 =
                    ∏ i ∈ Finset.univ.erase j, θ' i ^ (e1 i).1 :=
                  Finset.prod_congr rfl fun i hi => by simp [θ_shift, (Finset.mem_erase.mp hi).1]
                rw [hrest, ← sub_mul]
                simp only [θ_shift, ↓reduceIte]
                have hbinom : (θ' j + 1) ^ (e1 j).1 - θ' j ^ (e1 j).1 =
                    ∑ r ∈ Finset.range (e1 j).1, (Nat.choose (e1 j).1 r : E) * θ' j ^ r := by
                  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_one,
                    add_sub_cancel_right]
                  apply Finset.sum_congr rfl; intro r _; simp [mul_comm]
                rw [hbinom, Finset.sum_mul, Finset.mul_sum]
                -- Reindex `r ∈ range (e1 j).1` to `e' = update e1 j ⟨r, ...⟩`!
                symm
                have hite_smul : ∀ e' : Fin s → Fin p,
                    (if (∀ i, i ≠ j → e1 i = e' i) ∧ (e' j).1 < (e1 j).1 then
                      bas.repr w₀ e1 * (Nat.choose (e1 j).1 (e' j).1 : L) else 0) •
                      (∏ i : Fin s, θ' i ^ (e' i).1) =
                    if (∀ i, i ≠ j → e1 i = e' i) ∧ (e' j).1 < (e1 j).1 then
                      (bas.repr w₀ e1 * (Nat.choose (e1 j).1 (e' j).1 : L)) •
                        (∏ i : Fin s, θ' i ^ (e' i).1)
                    else 0 := fun e' => by split_ifs <;> simp
                simp_rw [hite_smul]
                rw [← Finset.sum_filter]
                have hbij : Finset.univ.filter (fun e' : Fin s → Fin p => (∀ i, i ≠ j → e1 i = e' i) ∧ (e' j).1 < (e1 j).1) =
                    (Finset.range (e1 j).1).attach.image (fun r => Function.update e1 j ⟨r.1, lt_trans (Finset.mem_range.mp r.2) (e1 j).2⟩) := by
                  ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
                  constructor
                  · rintro ⟨hother, hlt⟩
                    refine ⟨(e' j).1, Finset.mem_range.mpr hlt, ?_⟩
                    ext i; by_cases hi : i = j
                    · subst hi; simp
                    · simp [hi, hother i hi]
                  · rintro ⟨r, hr, rfl⟩
                    exact ⟨fun i hi => by simp [hi], by simp [Finset.mem_range.mp hr]⟩
                rw [hbij, Finset.sum_image]
                · rw [← Finset.sum_attach (Finset.range (e1 j).1)]
                  apply Finset.sum_congr rfl; intro r _
                  have hlt_r : r.1 < (e1 j).1 := Finset.mem_range.mp r.2
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
                  have hrest2 : ∏ i ∈ Finset.univ.erase j, θ' i ^ (Function.update e1 j ⟨r.1, lt_trans hlt_r (e1 j).2⟩ i).1 =
                      ∏ i ∈ Finset.univ.erase j, θ' i ^ (e1 i).1 :=
                    Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
                  rw [hrest2, Function.update_self]
                  simp only [Algebra.smul_def, map_mul, map_natCast]; ring
                · intro r1 _ r2 _ heq
                  have := congrFun heq j; simp only [Function.update_self] at this
                  exact Subtype.ext (congrArg Fin.val this)
              simp_rw [hterm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro e' _
              dsimp only [coeffOf]; rw [Finset.sum_smul]
            have hctgt0 : coeffOf e_tgt = 0 := (Fintype.linearIndependent_iff.mp hLI') coeffOf hdiff_eq e_tgt
            have hctgt_val : coeffOf e_tgt = bas.repr w₀ e_max * ((e_max j).1 : L) := by
              dsimp only [coeffOf]
              rw [Finset.sum_eq_single e_max]
              · have hcond : (∀ i, i ≠ j → e_max i = e_tgt i) ∧ (e_tgt j).1 < (e_max j).1 :=
                  ⟨fun i hi => by simp [e_tgt, hi], by simp only [e_tgt, Function.update_self]; omega⟩
                rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
                congr 1
                have hch : Nat.choose (e_max j).1 ((e_max j).1 - 1) = (e_max j).1 := by
                  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (e_max j).1 ≠ 0)
                  rw [hm]; simp [Nat.choose_succ_self_right]
                simp [e_tgt, hch]
              · intro e1 _ he1_ne
                split_ifs with hcond
                · by_cases hrep0 : bas.repr w₀ e1 = 0
                  · rw [hrep0, zero_mul]
                  · exfalso
                    have he1_S : e1 ∈ S_nz := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ e1, hrep0, fun i hi => by
                        rw [hcond.1 i hi, show e_tgt i = e_max i by simp [e_tgt, hi], hmax_eq i hi]⟩
                    have hle := he_max_le e1 he1_S
                    have hlt : (e_max j).1 - 1 < (e1 j).1 := by
                      have := hcond.2; simpa [e_tgt] using this
                    have heq_j : e1 j = e_max j := Fin.ext (by omega)
                    apply he1_ne; funext i
                    by_cases hi : i = j
                    · subst hi; exact heq_j
                    · rw [hcond.1 i hi]; simp [e_tgt, hi]
                · rfl
              · intro h; exact (h (Finset.mem_univ e_max)).elim
            rw [hctgt_val] at hctgt0
            have hcast_ne : ((e_max j).1 : L) ≠ 0 := fun h0 => by
              have hdvd := (CharP.cast_eq_zero_iff L p (e_max j).1).mp h0
              have := Nat.eq_zero_of_dvd_of_lt hdvd (e_max j).2
              omega
            exact hmax_ne ((mul_eq_zero.mp hctgt0).resolve_right hcast_ne)
          have hsum := congrArg A.val (bas.sum_repr w₀)
          rw [map_sum A.val] at hsum
          rw [Finset.sum_eq_single (fun _ : Fin s => (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p))] at hsum
          · have h0 : (bas (fun _ : Fin s => (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p))).1 = 1 := by
              simp [bas, vA]
            change A.val w₀ = _
            rw [← hsum, map_smul, Algebra.smul_def]
            change algebraMap L E _ * (bas (fun _ : Fin s => (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p))).1 = _
            rw [h0, mul_one]
          · intro e _ he0
            have hex : ∃ j : Fin s, 0 < (e j).1 := by
              by_contra hall; push Not at hall
              apply he0; funext j; exact Fin.ext (by have := hall j; change (e j).1 = 0; omega)
            rw [hzero_all e hex, zero_smul, map_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        let c0 : L := bas.repr w₀ (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)
        let c_full : Fin (s + 1) → ZMod p := Fin.snoc (-c_vec) 1
        have hwp_comb : InWP p (∑ i : Fin (s + 1), zcast p (c_full i) * a i) := by
          refine ⟨c0, (algebraMap L E).injective ?_⟩
          have hwp_c0 : algebraMap L E (wp p c0) = wp p w₀.1 := by
            rw [hw₀_in_L]; dsimp only [c0]; unfold wp; rw [map_sub, map_pow]
          rw [hwp_c0]
          have hzc_map : ∀ c : ZMod p, algebraMap L E (zcast p c : L) = (zcast p c : E) :=
            algebraMap_zcast p
          have hw₀_val : w₀.1 = w.1 - ∑ j : Fin s, (zcast p (c_vec j) : E) * θ' j := by
            dsimp only [w₀]
            change A.val (wA - ∑ j : Fin s, (zcast p (c_vec j) : L) • ⟨θ' j, Algebra.subset_adjoin ⟨j, rfl⟩⟩) = _
            rw [map_sub, map_sum A.val]
            congr 1; apply Finset.sum_congr rfl; intro j _
            rw [map_smul, Algebra.smul_def, hzc_map]; rfl
          rw [hw₀_val, wp_sub, wp_sum]
          have hwp_w : wp p w.1 = algebraMap L E (a (Fin.last s)) := by
            have := congrArg Subtype.val hw; simpa [wp] using this
          rw [hwp_w, Fin.sum_univ_castSucc, map_add, map_sum]
          have hlast : zcast p (c_full (Fin.last s)) * a (Fin.last s) = a (Fin.last s) := by
            simp [c_full]
          rw [hlast]
          have hsum_eq : ∑ j : Fin s, wp p ((zcast p (c_vec j) : E) * θ' j) =
              -(∑ j : Fin s, algebraMap L E (zcast p (c_full j.castSucc) * a j.castSucc)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro j _
            have hwp_m : wp p ((zcast p (c_vec j) : E) * θ' j) = (zcast p (c_vec j) : E) * wp p (θ' j) := by
              unfold wp; rw [mul_pow]; have hz : (zcast p (c_vec j) : E) ^ p = zcast p (c_vec j) := by
                unfold zcast; rw [← map_pow, ZMod.pow_card]
              rw [hz]; ring
            rw [hwp_m, hwp j.castSucc]
            simp only [c_full, Fin.snoc_castSucc, Pi.neg_apply, map_mul]
            have hzc : algebraMap L E (zcast p (-c_vec j) : L) = -(zcast p (c_vec j) : E) := by
              rw [hzc_map]; unfold zcast; simp
            rw [hzc]; ring
          rw [hsum_eq]; ring
        have hc0 := hind c_full hwp_comb
        have h10 : (1 : ZMod p) = 0 := by
          have := congrFun hc0 (Fin.last s); simp [c_full] at this
        exact one_ne_zero h10
      -- Apply `as_powers_linearIndep` over `F` to `θ (Fin.last s)` and combine with `hLI'`!
      have hCharF : CharP F p := by
        have hinj : Function.Injective (algebraMap F E) := Subtype.val_injective
        exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (hinj (by simp))
      have hLI_last : LinearIndependent F (fun k : Fin p => θ (Fin.last s) ^ k.1) :=
        as_powers_linearIndep p ha_last_not_wp (hwp (Fin.last s))
      rw [Fintype.linearIndependent_iff]
      intro f hf e
      have hmemF : ∀ e' : Fin s → Fin p, (∏ i : Fin s, θ' i ^ (e' i).1) ∈ F := fun e' => by
        change (∏ i : Fin s, θ' i ^ (e' i).1) ∈ F.toSubalgebra
        rw [hF_eq_A]; exact A.prod_mem fun i _ => A.pow_mem (Algebra.subset_adjoin ⟨i, rfl⟩) _
      let snocFin : (Fin s → Fin p) → Fin p → (Fin (s + 1) → Fin p) :=
        fun e' k => Fin.snoc (α := fun _ => Fin p) e' k
      have hgroup : ∑ k : Fin p,
          (∑ e' : Fin s → Fin p, f (snocFin e' k) • (⟨∏ i : Fin s, θ' i ^ (e' i).1, hmemF e'⟩ : F)) •
            θ (Fin.last s) ^ k.1 = 0 := by
        rw [← hf]
        let splitEquiv : (Fin (s + 1) → Fin p) ≃ (Fin s → Fin p) × Fin p :=
          { toFun := fun e => (fun i => e i.castSucc, e (Fin.last s))
            invFun := fun ek => snocFin ek.1 ek.2
            left_inv := fun e => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocFin]
            right_inv := fun ⟨e', k⟩ => by ext <;> simp [snocFin] }
        rw [Fintype.sum_equiv splitEquiv _ (fun ek => f (snocFin ek.1 ek.2) • ∏ i : Fin (s + 1), θ i ^ (snocFin ek.1 ek.2 i).1)]
        · rw [Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl; intro k _
          have hval_sum : (∑ e' : Fin s → Fin p, f (snocFin e' k) • (⟨∏ i : Fin s, θ' i ^ (e' i).1, hmemF e'⟩ : F)).1 =
              ∑ e' : Fin s → Fin p, algebraMap L E (f (snocFin e' k)) * ∏ i : Fin s, θ' i ^ (e' i).1 := by
            change F.val (∑ e' : Fin s → Fin p, f (snocFin e' k) • (⟨∏ i : Fin s, θ' i ^ (e' i).1, hmemF e'⟩ : F)) = _
            rw [map_sum F.val]
            apply Finset.sum_congr rfl; intro e' _
            simp [Algebra.smul_def]
          change (∑ e' : Fin s → Fin p, f (snocFin e' k) • (⟨∏ i : Fin s, θ' i ^ (e' i).1, hmemF e'⟩ : F)).1 *
              θ (Fin.last s) ^ k.1 = _
          rw [hval_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro e' _
          rw [Fin.prod_univ_castSucc]; simp [Algebra.smul_def, θ', snocFin, mul_assoc]
        · intro e0
          have he0 : snocFin (fun i => e0 i.castSucc) (e0 (Fin.last s)) = e0 := by
            funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocFin]
          change f e0 • ∏ i : Fin (s + 1), θ i ^ (e0 i).1 =
            f (snocFin (fun i => e0 i.castSucc) (e0 (Fin.last s))) •
              ∏ i : Fin (s + 1), θ i ^ (snocFin (fun i => e0 i.castSucc) (e0 (Fin.last s)) i).1
          rw [he0]
      have hk0 := (Fintype.linearIndependent_iff.mp hLI_last) _ hgroup (e (Fin.last s))
      have hk0E : ∑ e' : Fin s → Fin p, f (snocFin e' (e (Fin.last s))) • (∏ i : Fin s, θ' i ^ (e' i).1) = 0 := by
        have := congrArg F.val hk0
        rw [map_sum F.val, map_zero] at this
        exact this
      have he'0 := (Fintype.linearIndependent_iff.mp hLI') _ hk0E (fun i => e i.castSucc)
      have hsnoc : snocFin (fun i : Fin s => e i.castSucc) (e (Fin.last s)) = e := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocFin]
      rwa [hsnoc] at he'0
  -- Step 2: By `hIndep`, every `𝔽_p`-linearly independent family in `(L ∩ ℘(E)) / ℘(L)` has size `s`
  -- with `p^s ≤ Module.finrank L E`! Pick a maximal such family `a : Fin s → L` (exists since `s ≤ finrank L E`);
  -- then its `𝔽_p`-span `K := image (fun c => ∑ i, zcast (c i) * a i) univ` covers all of `L ∩ ℘(E)` mod `℘(L)`!
  have hbound : ∀ (s : ℕ) (a : Fin s → L),
      (∀ i : Fin s, InWP p (algebraMap L E (a i))) →
      (∀ c : Fin s → ZMod p, InWP p (∑ i : Fin s, zcast p (c i) * a i) → c = 0) →
      p ^ s ≤ Module.finrank L E := by
    intro s a hwp hind
    choose θ hθ using hwp
    have hLI := hIndep s a θ hind hθ
    have hcard := hLI.fintype_card_le_finrank
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  have hle_rank : ∀ s : ℕ, (∃ a : Fin s → L,
      (∀ i : Fin s, InWP p (algebraMap L E (a i))) ∧
      (∀ c : Fin s → ZMod p, InWP p (∑ i : Fin s, zcast p (c i) * a i) → c = 0)) →
      s ≤ Module.finrank L E := by
    rintro s ⟨a, hwp, hind⟩
    have h1 := hbound s a hwp hind
    have h2 : s < p ^ s := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    omega
  -- Pick the LARGEST `s ≤ Module.finrank L E` admitting such a family!
  let validS : Finset ℕ := (Finset.range (Module.finrank L E + 1)).filter fun s =>
    ∃ a : Fin s → L, (∀ i : Fin s, InWP p (algebraMap L E (a i))) ∧
      (∀ c : Fin s → ZMod p, InWP p (∑ i : Fin s, zcast p (c i) * a i) → c = 0)
  have h0_mem : 0 ∈ validS := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), ⟨Fin.elim0, fun i => i.elim0, fun c _ => funext fun i => i.elim0⟩⟩
  let s_max : ℕ := validS.max' ⟨0, h0_mem⟩
  have hs_mem : s_max ∈ validS := Finset.max'_mem validS ⟨0, h0_mem⟩
  obtain ⟨a, ha_wp, ha_ind⟩ := (Finset.mem_filter.mp hs_mem).2
  let K : Finset L := Finset.univ.image fun c : Fin s_max → ZMod p => ∑ i : Fin s_max, zcast p (c i) * a i
  refine ⟨K, fun b hb => ?_⟩
  -- If `b` were NOT `ASEq` to any `∑ zcast (c i) * a i`, then `Fin.snoc a b` would be linearly independent
  -- of size `s_max + 1`, contradicting maximality of `s_max`!
  by_contra hnot
  push Not at hnot
  let snocL : Fin (s_max + 1) → L := Fin.snoc (α := fun _ => L) a b
  have hsnoc_ind : ∀ c : Fin (s_max + 1) → ZMod p,
      InWP p (∑ i : Fin (s_max + 1), zcast p (c i) * snocL i) → c = 0 := by
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [snocL, Fin.snoc_castSucc, Fin.snoc_last] at hc
    by_cases hlast : c (Fin.last s_max) = 0
    · rw [hlast, zcast_zero, zero_mul, add_zero] at hc
      have h0 := ha_ind (fun i => c i.castSucc) hc
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hlast
      · exact congrFun h0 j
    · let inv_c : ZMod p := (c (Fin.last s_max))⁻¹
      let d : Fin s_max → ZMod p := fun i => -(inv_c * c i.castSucc)
      have hbd : ASEq p b (∑ i : Fin s_max, zcast p (d i) * a i) := by
        have hmul := inWP_zcast_mul p inv_c hc
        unfold ASEq
        have hrew : b - ∑ i : Fin s_max, zcast p (d i) * a i =
            zcast p inv_c * ((∑ i : Fin s_max, zcast p (c i.castSucc) * a i) + zcast p (c (Fin.last s_max)) * b) := by
          rw [mul_add, Finset.mul_sum, ← mul_assoc]
          have h1 : (zcast p inv_c : L) * zcast p (c (Fin.last s_max)) = 1 := by
            unfold zcast; rw [← map_mul, inv_mul_cancel₀ hlast, map_one]
          rw [h1, one_mul, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1; apply Finset.sum_congr rfl; intro i _
          have h2 : (zcast p (d i) : L) = -((zcast p inv_c : L) * zcast p (c i.castSucc)) := by
            dsimp only [d]; unfold zcast; simp
          rw [h2]; ring
        rwa [hrew]
      exact False.elim (hnot (∑ i : Fin s_max, zcast p (d i) * a i)
        (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩) hbd)
  have hsnoc_wp : ∀ i : Fin (s_max + 1), InWP p (algebraMap L E (snocL i)) := fun i =>
    Fin.lastCases (by simpa [snocL] using hb) (fun j => by simpa [snocL] using ha_wp j) i
  have hle_max := hle_rank (s_max + 1) ⟨snocL, hsnoc_wp, hsnoc_ind⟩
  have hmem_succ : s_max + 1 ∈ validS :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨snocL, hsnoc_wp, hsnoc_ind⟩⟩
  have hcontr := Finset.le_max' validS (s_max + 1) hmem_succ
  omega

/-- **COROLLARY 3B' (Artin–Schreier–Witt Finite-Extension Kernel Bound for ALL Witt Lengths `n ≥ 1`):**
For ANY finite field extension `E / L` of characteristic `p` and ANY Witt length `n`,
`(W_n(L) ∩ ℘_n(W_n(E))) / ℘_n(W_n(L))` is **FINITE**! -/
theorem finite_WnL_inter_wpE {L E : Type*} [Field L] [Field E] [Algebra L E]
    [FiniteDimensional L E] (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] :
    ∀ n : ℕ, ∃ K : Finset (Wn p n L), ∀ A : Wn p n L,
      InWnWP p n (wnMap p n (algebraMap L E) A) → ∃ k ∈ K, WnEq p n A k := by
  classical
  obtain ⟨K1, hK1⟩ := finite_L_inter_wpE (L := L) (E := E) p
  intro n
  induction n with
  | zero =>
    refine ⟨{0}, fun A _ => ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    have hA0 : A = 0 := by ext i; exact i.elim0
    rw [hA0]; exact wnEq_refl p 0
  | succ n ih =>
    obtain ⟨Kn, hKn⟩ := ih
    -- Pick for each `k ∈ K1` (that lifts to `InWnWP p (n+1)`)? Even simpler:
    -- For any `A : Wn p (n+1) L` with `wnMap A ∈ ℘_{n+1}(W_{n+1}(E))`:
    -- 1. Coordinate 0 satisfies `A.coeff 0 ∈ L ∩ ℘_1(E)`, so `∃ k0 ∈ K1, ASEq p (A.coeff 0) k0`!
    --    Wait: `A - wnTeich k0 - wnWp (wnTeich u0)` has 0-th coord `0`, so equals `V(tail)`!
    --    HOWEVER, `wnMap (wnTeich k0)` is ONLY in `℘_{n+1}(W_{n+1}(E))` if we subtract a SPECIFIC
    --    `A_k0 ∈ W_{n+1}(L)` with `wnMap A_k0 ∈ ℘_{n+1}(W_{n+1}(E))` and `A_k0.coeff 0 ≡_wp k0`!
    -- Pick ONE representative `rep(k0) : Wn p (n+1) L` for each `k0 ∈ K1` that occurs as `A.coeff 0` mod `℘_1(L)`
    -- among `{A : InWnWP (wnMap A)}`!
    let K1_hit : Finset L := K1.filter fun k0 =>
      ∃ A0 : Wn p (n + 1) L, InWnWP p (n + 1) (wnMap p (n + 1) (algebraMap L E) A0) ∧ ASEq p (A0.coeff 0) k0
    choose repOf hrep_wp hrep_c0 using fun k0 : {k // k ∈ K1_hit} => (Finset.mem_filter.mp k0.2).2
    let K_succ : Finset (Wn p (n + 1) L) :=
      (K1_hit.attach ×ˢ Kn).image fun pair => repOf pair.1 + wnVShift p (Nat.succ_pos n) pair.2
    refine ⟨K_succ, fun A hA_wp => ?_⟩
    -- Coordinate 0 of `hA_wp` gives `InWP p (algebraMap L E (A.coeff 0))`!
    have hc0_wp : InWP p (algebraMap L E (A.coeff 0)) := by
      obtain ⟨U, hU⟩ := hA_wp
      refine ⟨U.coeff ⟨0, Nat.succ_pos n⟩, ?_⟩
      have h0 := congrArg (fun X => X.coeff ⟨0, Nat.succ_pos n⟩) hU
      rw [coeff_zero_wp p (Nat.succ_pos n), coeff_wnMap] at h0
      exact h0
    obtain ⟨k0, hk0_mem, hk0_eq⟩ := hK1 (A.coeff 0) hc0_wp
    have hk0_hit : k0 ∈ K1_hit := Finset.mem_filter.mpr ⟨hk0_mem, A, hA_wp, hk0_eq⟩
    let k0s : {k // k ∈ K1_hit} := ⟨k0, hk0_hit⟩
    -- `A - repOf k0s` has `wnMap (A - repOf k0s) ∈ ℘_{n+1}(W_{n+1}(E))` AND 0-th coord `∈ ℘_1(L)`!
    have hdiff_c0 : InWP p ((A - repOf k0s).coeff ⟨0, Nat.succ_pos n⟩) := by
      rw [coeff_zero_sub p (Nat.succ_pos n)]
      exact asEq_trans p hk0_eq (asEq_symm p (hrep_c0 k0s))
    obtain ⟨u0, hu0⟩ := hdiff_c0
    let A_rem : Wn p (n + 1) L := A - repOf k0s - wnWp p (n + 1) (wnTeich p (n + 1) u0)
    have hrem0 : A_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      dsimp only [A_rem]
      rw [coeff_zero_sub p (Nat.succ_pos n), coeff_zero_wp p (Nat.succ_pos n), coeff_wnTeich]
      simp only [↓reduceIte, hu0, sub_self]
    have hV_rem : A_rem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) A_rem) :=
      wn_eq_VShift_tail_of_zero p (Nat.succ_pos n) fun j hj => by
        have hj0 : j = ⟨0, Nat.succ_pos n⟩ := by ext; change j.1 = 0; omega
        rw [hj0]; exact hrem0
    have hrem_wpE : InWnWP p (n + 1) (wnMap p (n + 1) (algebraMap L E) A_rem) := by
      dsimp only [A_rem]
      rw [map_sub, map_sub, wnMap_wp]
      exact inWnWP_sub p (inWnWP_sub p hA_wp (hrep_wp k0s)) ⟨_, rfl⟩
    have htail_wpE : InWnWP p n (wnMap p n (algebraMap L E) (wnTail p (Nat.succ_pos n) A_rem)) := by
      have h1 : wnMap p (n + 1) (algebraMap L E) A_rem =
          wnVShift p (Nat.succ_pos n) (wnMap p n (algebraMap L E) (wnTail p (Nat.succ_pos n) A_rem)) := by
        conv_lhs => rw [hV_rem]
        rw [wnMap_VShift]; rfl
      rw [h1] at hrem_wpE
      exact (inWnWP_VShift_iff p (Nat.succ_pos n) _).mp hrem_wpE
    obtain ⟨kt, hkt_mem, hkt_eq⟩ := hKn (wnTail p (Nat.succ_pos n) A_rem) htail_wpE
    refine ⟨repOf k0s + wnVShift p (Nat.succ_pos n) kt,
      Finset.mem_image.mpr ⟨(k0s, kt), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, hkt_mem⟩, rfl⟩, ?_⟩
    have hV_eq : WnEq p (n + 1) A_rem (wnVShift p (Nat.succ_pos n) kt) := by
      rw [hV_rem]; exact (wnEq_VShift_iff p (Nat.succ_pos n) _ _).mpr hkt_eq
    have hA_eq : WnEq p (n + 1) A (repOf k0s + A_rem) := by
      refine ⟨wnTeich p (n + 1) u0, ?_⟩; dsimp only [A_rem]; abel
    exact wnEq_trans p hA_eq (wnEq_add p (wnEq_refl p _) hV_eq)

/-- **THEOREM 3C (Full All-Length Descent of `W_n(L) ∩ (W_n(𝒪_E) + ℘_n(W_n(E)))`):**
For ANY finite extension `(E, vE)` of `(L, v)` with finite residue quotient `𝒪_E / (𝒪_E ∩ ℘_1(E))`
and ANY Witt length `n`, there is a FINITE set `S_L : Finset (Wn p n L)` covering every
`A ∈ W_n(L)` whose image in `W_n(E)` lies in `W_n(𝒪_E) + ℘_n(W_n(E))` modulo `℘_n(W_n(L))`! -/
theorem finite_WnL_inter_WnOE_add_wpE
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p]
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    (n : ℕ) :
    ∃ S_L : Finset (Wn p n L), ∀ A : Wn p n L,
      (∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
        WnEq p n (wnMap p n (algebraMap L E) A) O) →
      ∃ s ∈ S_L, WnEq p n A s := by
  classical
  obtain ⟨S_E, hSE⟩ := exists_finRes_Wn vE p hFinRes_E n
  obtain ⟨K_L, hKL⟩ := finite_WnL_inter_wpE (L := L) (E := E) p n
  -- For each `s_E ∈ S_E` that is hit by some `A₀ ∈ W_n(L)`, pick ONE representative `rep(s_E) ∈ W_n(L)`!
  -- Then for ANY `A ∈ W_n(L)` hitting `s_E`, `A - rep(s_E) ∈ W_n(L) ∩ ℘_n(W_n(E))`,
  -- so `∃ k ∈ K_L, WnEq p n (A - rep(s_E)) k`, hence `WnEq p n A (rep(s_E) + k)`!
  let S_hit := S_E.filter fun sE =>
    ∃ A0 : Wn p n L, WnEq p n (wnMap p n (algebraMap L E) A0) sE
  choose repOf hrepOf using fun sE : {s // s ∈ S_hit} => (Finset.mem_filter.mp sE.2).2
  let S_L : Finset (Wn p n L) :=
    (S_hit.attach ×ˢ K_L).image fun pair => repOf pair.1 + pair.2
  refine ⟨S_L, fun A ⟨O, hO_ge, hAO⟩ => ?_⟩
  obtain ⟨sE, hsE_mem, hsE_eq⟩ := hSE O hO_ge
  have hAsE : WnEq p n (wnMap p n (algebraMap L E) A) sE := wnEq_trans p hAO hsE_eq
  have hsE_hit : sE ∈ S_hit := Finset.mem_filter.mpr ⟨hsE_mem, A, hAsE⟩
  let sEs : {s // s ∈ S_hit} := ⟨sE, hsE_hit⟩
  have hdiff_wpE : InWnWP p n (wnMap p n (algebraMap L E) (A - repOf sEs)) := by
    rw [map_sub]
    exact wnEq_trans p hAsE (wnEq_symm p (hrepOf sEs))
  obtain ⟨k, hk_mem, hk_eq⟩ := hKL (A - repOf sEs) hdiff_wpE
  refine ⟨repOf sEs + k,
    Finset.mem_image.mpr ⟨(sEs, k), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, hk_mem⟩, rfl⟩, ?_⟩
  have hrew : A - (repOf sEs + k) = (A - repOf sEs) - k := by abel
  unfold WnEq; rwa [hrew]

end GeneralRationalFoundations

/-! ## Section 4: Complete Global 1-Variable General Rational $W_1$ & All-Length $W_n$ Finite-Union Classification (Target 4A — Zero Punt!) -/

section GlobalGeneralRational

variable {L E : Type*} [Field L] [Field E] [Algebra L E]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (vE : Valuation E (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p]

/-! ### 4.1 Evaluation & Arbitrary-Precision Polynomial Approximation on `Localization.Away G` -/

/-- Ring homomorphism `Localization.Away G →+* L` evaluating at `x : L` whenever `G.eval x ≠ 0`. -/
def locEvalHom {G : Polynomial L} (x : L) (hx : G.eval x ≠ 0) :
    Localization.Away G →+* L :=
  IsLocalization.Away.lift G (g := Polynomial.evalRingHom x)
    (show IsUnit ((Polynomial.evalRingHom x) G) from hx.isUnit)

lemma locEvalHom_mk {G : Polynomial L} (x : L) (hx : G.eval x ≠ 0)
    (f : Polynomial L) (k : ℕ) :
    locEvalHom x hx (IsLocalization.mk' (Localization.Away G) f (⟨G ^ k, k, rfl⟩ : Submonoid.powers G)) =
      f.eval x / (G.eval x) ^ k := by
  have hGk : (G.eval x) ^ k ≠ 0 := pow_ne_zero k hx
  rw [eq_div_iff hGk]
  have h1 := congrArg (locEvalHom x hx)
    (IsLocalization.mk'_spec' (Localization.Away G) f (⟨G ^ k, k, rfl⟩ : Submonoid.powers G))
  unfold locEvalHom at h1 ⊢
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h1
  simpa [Polynomial.eval_pow, mul_comm] using h1

/-- Evaluation of a Witt vector over `Localization.Away G` at `x : L` (`G.eval x ≠ 0`). -/
def locWnEval {n : ℕ} {G : Polynomial L} (W : Wn p n (Localization.Away G))
    {x : L} (hx : G.eval x ≠ 0) : Wn p n L :=
  wnMap p n (locEvalHom x hx) W

omit [CharP L p] in
lemma coeff_locWnEval {n : ℕ} {G : Polynomial L} (W : Wn p n (Localization.Away G))
    {x : L} (hx : G.eval x ≠ 0) (i : Fin n) :
    (locWnEval p W hx).coeff i = locEvalHom x hx (W.coeff i) :=
  coeff_wnMap p n (locEvalHom x hx) W i

/-- Canonical base-change map `Localization.Away G →+* Localization.Away (G.map (algebraMap L E))`. -/
def locMapExt {G : Polynomial L} :
    Localization.Away G →+* Localization.Away (G.map (algebraMap L E)) :=
  IsLocalization.Away.lift G
    (g := (algebraMap (Polynomial E) (Localization.Away (G.map (algebraMap L E)))).comp
            (Polynomial.mapRingHom (algebraMap L E)))
    (by
      change IsUnit (algebraMap (Polynomial E) (Localization.Away (G.map (algebraMap L E))) (G.map (algebraMap L E)))
      exact IsLocalization.map_units _ (⟨G.map (algebraMap L E), 1, pow_one _⟩ : Submonoid.powers (G.map (algebraMap L E))))

/-- Evaluation at `x : E` on `Localization.Away (G.map (algebraMap L E))` when `(G.map _).eval x ≠ 0`. -/
def locEvalHomE {G : Polynomial L} (x : E) (hx : (G.map (algebraMap L E)).eval x ≠ 0) :
    Localization.Away (G.map (algebraMap L E)) →+* E :=
  IsLocalization.Away.lift (G.map (algebraMap L E)) (g := Polynomial.evalRingHom x)
    (show IsUnit ((Polynomial.evalRingHom x) (G.map (algebraMap L E))) from hx.isUnit)

lemma locEvalHomE_comp_locMapExt {G : Polynomial L} (x : L) (hx : G.eval x ≠ 0)
    (hxE : (G.map (algebraMap L E)).eval (algebraMap L E x) ≠ 0) :
    (locEvalHomE (E := E) (algebraMap L E x) hxE).comp (locMapExt (E := E)) =
      (algebraMap L E).comp (locEvalHom x hx) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers G)
  apply Polynomial.ringHom_ext'
  · ext a
    simp only [RingHom.comp_apply, locEvalHomE, locMapExt, locEvalHom]
    rw [IsLocalization.Away.lift_eq]
    simp only [RingHom.comp_apply]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp
  · simp only [RingHom.comp_apply, locEvalHomE, locMapExt, locEvalHom]
    rw [IsLocalization.Away.lift_eq]
    simp only [RingHom.comp_apply]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp

/-- Pole-radius of `x₀ : L` relative to the splitting roots `α : Fin r → E` of `G`:
`r_G(x₀) = max_{j : Fin r} addVal vE (algebraMap L E x₀ - α j)` (when `1 ≤ r`). -/
def poleRadius {r : ℕ} (hr : 1 ≤ r) (α : Fin r → E) (x₀ : L) : ℝ :=
  (Finset.univ.image fun j : Fin r => addVal vE (algebraMap L E x₀ - α j)).max'
    ⟨addVal vE (algebraMap L E x₀ - α ⟨0, hr⟩),
      Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩

lemma le_poleRadius {r : ℕ} (hr : 1 ≤ r) (α : Fin r → E) (x₀ : L) (j : Fin r) :
    addVal vE (algebraMap L E x₀ - α j) ≤ poleRadius (L := L) vE hr α x₀ := by
  unfold poleRadius
  exact Finset.le_max' (Finset.univ.image fun k : Fin r => addVal vE (algebraMap L E x₀ - α k))
    (addVal vE (algebraMap L E x₀ - α j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

lemma exists_poleRadius_eq {r : ℕ} (hr : 1 ≤ r) (α : Fin r → E) (x₀ : L) :
    ∃ j₀ : Fin r, addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ := by
  have hmem := Finset.max'_mem
    (Finset.univ.image fun j : Fin r => addVal vE (algebraMap L E x₀ - α j))
    ⟨addVal vE (algebraMap L E x₀ - α ⟨0, hr⟩),
      Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hmem
  exact ⟨j₀, hj₀⟩

/-- On a pole-free ball `B°(x₀, poleRadius vE hr α x₀ + ε)` (`ε ≥ 0`):
every `x` with `HasValGt v (x - x₀) (poleRadius + ε)` satisfies `G.eval x ≠ 0`,
`addVal v (G.eval x) = addVal v (G.eval x₀)`, AND `HasValGt v (G.eval x / G.eval x₀ - 1) ε`! -/
lemma eval_G_ball_const_val
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    {r : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    {x₀ : L} (hx₀ : G.eval x₀ ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    {x : L} (hx_ball : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀ + ε)) :
    G.eval x ≠ 0 ∧ addVal v (G.eval x) = addVal v (G.eval x₀) ∧
      HasValGt v (G.eval x / G.eval x₀ - 1) ε := by
  have haddVal_ext : ∀ y : L, addVal vE (algebraMap L E y) = addVal v y := fun y => by
    by_cases hy : y = 0
    · subst hy; simp [addVal]
    · have hiy : algebraMap L E y ≠ 0 := fun h => hy ((algebraMap L E).injective (by simpa using h))
      unfold addVal; simp only [hiy, hy, ↓reduceDIte]
      congr 2
      have h1 : ∀ (a b : WithZero (Multiplicative ℝ)) (ha : a ≠ 0) (hb : b ≠ 0),
          a = b → WithZero.unzero ha = WithZero.unzero hb := by rintro a b ha hb rfl; rfl
      exact h1 _ _ _ _ (hv_ext y)
  have hgt_ext : ∀ (y : L) (M : ℝ), HasValGt vE (algebraMap L E y) M ↔ HasValGt v y M := fun y M => by
    unfold HasValGt; rw [haddVal_ext y, map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective]
  have hGx₀_E : algebraMap L E (G.eval x₀) = aG * ∏ j : Fin r, (algebraMap L E x₀ - α j) ^ e j := by
    have h := congrArg (Polynomial.eval (algebraMap L E x₀)) hG_split
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at h
    simpa [Polynomial.eval_prod] using h
  have hGx_E : algebraMap L E (G.eval x) = aG * ∏ j : Fin r, (algebraMap L E x - α j) ^ e j := by
    have h := congrArg (Polynomial.eval (algebraMap L E x)) hG_split
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at h
    simpa [Polynomial.eval_prod] using h
  have hx₀_ne_α : ∀ j : Fin r, algebraMap L E x₀ - α j ≠ 0 := fun j h0 => by
    have hGx0 : algebraMap L E (G.eval x₀) = 0 := by
      rw [hGx₀_E, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, zero_pow (by have := he_pos j; omega)]), mul_zero]
    exact hx₀ ((algebraMap L E).injective (by simpa using hGx0))
  have hdiff_gt : HasValGt vE (algebraMap L E x - algebraMap L E x₀)
      (poleRadius (L := L) vE hr α x₀ + ε) := by
    rw [← map_sub]; exact (hgt_ext _ _).mpr hx_ball
  -- For each `j`, `δ_j := (ι x - ι x₀) / (ι x₀ - α j)` has `HasValGt vE δ_j ε`!
  let δ : Fin r → E := fun j => (algebraMap L E x - algebraMap L E x₀) / (algebraMap L E x₀ - α j)
  have hδ_gt : ∀ j : Fin r, HasValGt vE (δ j) ε := fun j => by
    dsimp only [δ]
    by_cases h0 : algebraMap L E x - algebraMap L E x₀ = 0
    · rw [h0, zero_div]; exact hasValGt_zero vE _
    · right
      have hgt := hdiff_gt.resolve_left h0
      have hle := le_poleRadius (L := L) vE hr α x₀ j
      rw [div_eq_mul_inv, addVal_mul vE h0 (inv_ne_zero (hx₀_ne_α j)), CoupledAS.addVal_inv vE (hx₀_ne_α j)]
      linarith
  -- `ι (G.eval x / G.eval x₀) = ∏ j : Fin r, (1 + δ j) ^ e j`!
  have hratio : algebraMap L E (G.eval x / G.eval x₀) = ∏ j : Fin r, (1 + δ j) ^ e j := by
    rw [map_div₀, hGx_E, hGx₀_E]
    have hprod_ne : ∏ j : Fin r, (algebraMap L E x₀ - α j) ^ e j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero (e j) (hx₀_ne_α j)
    rw [mul_div_mul_left _ _ haG, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl; intro j _
    rw [← div_pow]
    congr 1; dsimp only [δ]; field_simp [hx₀_ne_α j]; ring
  -- Show `HasValGt vE ((∏ j, (1 + δ j) ^ e j) - 1) ε`!
  have hunit_gt : HasValGt vE ((∏ j : Fin r, (1 + δ j) ^ e j) - 1) ε := by
    have hpow : ∀ (n : ℕ) (u : E), HasValGt vE u ε → HasValGe vE ((1 + u) ^ n) 0 ∧ HasValGt vE ((1 + u) ^ n - 1) ε := by
      intro n u hu
      have h1u_ge : HasValGe vE (1 + u) 0 :=
        CoupledAS.hasValGe_add vE (Or.inr (le_of_eq (addVal_one vE).symm))
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE hε hu))
      refine ⟨by simpa using CoupledAS.hasValGe_pow vE h1u_ge n, ?_⟩
      induction n with
      | zero => simp [hasValGt_zero]
      | succ n ih =>
        have hrew : (1 + u) ^ (n + 1) - 1 = u * (1 + u) ^ n + ((1 + u) ^ n - 1) := by ring
        rw [hrew]
        have hm := hasValGt_mul_of_gt_ge vE hu (by simpa using CoupledAS.hasValGe_pow vE h1u_ge n)
        rw [add_zero] at hm
        exact hasValGt_add vE hm ih
    have hprod : ∀ s : Finset (Fin r),
        HasValGe vE (∏ j ∈ s, (1 + δ j) ^ e j) 0 ∧ HasValGt vE ((∏ j ∈ s, (1 + δ j) ^ e j) - 1) ε := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨Or.inr (le_of_eq (addVal_one vE).symm), by simp [hasValGt_zero]⟩
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hca := hpow (e a) (δ a) (hδ_gt a)
        refine ⟨by simpa using CoupledAS.hasValGe_mul vE hca.1 ih.1, ?_⟩
        have hrew : (1 + δ a) ^ e a * ∏ j ∈ s, (1 + δ j) ^ e j - 1 =
            ((1 + δ a) ^ e a - 1) * ∏ j ∈ s, (1 + δ j) ^ e j + ((∏ j ∈ s, (1 + δ j) ^ e j) - 1) := by ring
        rw [hrew]
        exact hasValGt_add vE (by simpa using hasValGt_mul_of_gt_ge vE hca.2 ih.1) ih.2
    exact (hprod Finset.univ).2
  have hsub1 : HasValGt v (G.eval x / G.eval x₀ - 1) ε := by
    rw [← hgt_ext, map_sub, map_one, hratio]; exact hunit_gt
  have hratio_1 : G.eval x / G.eval x₀ = 1 + (G.eval x / G.eval x₀ - 1) := by ring
  have h1sub_gt : HasValGt v (G.eval x / G.eval x₀ - 1) (addVal v (1 : L)) := by
    rw [addVal_one]; exact hasValGt_mono v hε hsub1
  have ⟨hr_ne, hr_val⟩ := addVal_add_eq_of_hasValGt v one_ne_zero h1sub_gt
  rw [← hratio_1] at hr_ne hr_val
  rw [addVal_one] at hr_val
  have hGx_ne : G.eval x ≠ 0 := fun h0 => hr_ne (by rw [h0, zero_div])
  have hGx_val : addVal v (G.eval x) = addVal v (G.eval x₀) := by
    rw [div_eq_mul_inv, addVal_mul v hGx_ne (inv_ne_zero hx₀), CoupledAS.addVal_inv v hx₀] at hr_val
    linarith
  exact ⟨hGx_ne, hGx_val, hsub1⟩

/-- Arbitrary-precision polynomial approximation of ANY `F : Localization.Away G` on
`B°(x₀, poleRadius + ε)` (`ε > 0`)! -/
lemma rat1_poly_approx_ge
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    {r : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    {x₀ : L} (hx₀ : G.eval x₀ ≠ 0)
    (F : Localization.Away G) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ T : Polynomial L, T.eval 0 = locEvalHom x₀ hx₀ F ∧
      ∀ h : L, (hh : HasValGt v h (poleRadius (L := L) vE hr α x₀ + ε)) →
        have hx_ne : G.eval (x₀ + h) ≠ 0 :=
          (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε.le (by simpa using hh)).1
        HasValGt v (locEvalHom (x₀ + h) hx_ne F - T.eval h) M := by
  classical
  -- Write `F = mk' f ⟨G^k, k, rfl⟩`!
  obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hF_eq⟩ := IsLocalization.surj (Submonoid.powers G) F
  have hF_mk : F = IsLocalization.mk' (Localization.Away G) f (⟨G ^ k, k, rfl⟩ : Submonoid.powers G) := by
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr; simpa using hF_eq
  let r0 : ℝ := poleRadius (L := L) vE hr α x₀
  -- Define `δ_poly(h) := (G(x₀ + h) / G(x₀) - 1) ∈ L[h]`!
  let δ_poly : Polynomial L := Polynomial.C (G.eval x₀)⁻¹ * shiftPoly G x₀ - 1
  have hδ_eval : ∀ h : L, δ_poly.eval h = G.eval (x₀ + h) / G.eval x₀ - 1 := fun h => by
    dsimp only [δ_poly, shiftPoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [div_eq_mul_inv, mul_comm]
  have hδ0 : δ_poly.eval 0 = 0 := by rw [hδ_eval, add_zero, div_self hx₀, sub_self]
  -- Define `f_shift := shiftPoly f x₀`, bounded below in valuation on `B°(0, r0 + ε)`!
  let f_shift : Polynomial L := shiftPoly f x₀
  let fCands : Finset ℝ :=
    insert 0 (f_shift.support.image fun d => |addVal v (f_shift.coeff d) + (d : ℝ) * (r0 + ε)|)
  let B_f : ℝ := fCands.max' ⟨0, Finset.mem_insert_self 0 _⟩
  have hBf_ge : ∀ h : L, HasValGt v h (r0 + ε) → HasValGe v (f.eval (x₀ + h)) (-B_f) := by
    intro h hh
    have hf_eq : f.eval (x₀ + h) = f_shift.eval h := by
      dsimp only [f_shift, shiftPoly]; rw [Polynomial.eval_comp]; simp [add_comm]
    rw [hf_eq, Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply hasValGe_sum; intro d hd
    have hcoeff_ne : f_shift.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd
    have hmem : |addVal v (f_shift.coeff d) + (d : ℝ) * (r0 + ε)| ∈ fCands :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
    have hle : |addVal v (f_shift.coeff d) + (d : ℝ) * (r0 + ε)| ≤ B_f := Finset.le_max' fCands _ hmem
    by_cases hd0 : d = 0
    · subst hd0; simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at hle ⊢
      exact Or.inr (by linarith [neg_abs_le (addVal v (f_shift.coeff 0))])
    · have hpow : HasValGe v (h ^ d) ((d : ℝ) * (r0 + ε)) :=
        hasValGt_imp_hasValGe v (hasValGt_pow v hh (Nat.pos_of_ne_zero hd0))
      have hm := CoupledAS.hasValGe_mul v (Or.inr (le_refl (addVal v (f_shift.coeff d)))) hpow
      exact CoupledAS.hasValGe_mono v (by linarith [neg_abs_le (addVal v (f_shift.coeff d) + (d : ℝ) * (r0 + ε))]) hm
  -- Choose `N ≥ 1` so `N * ε - B_f - k * addVal v (G.eval x₀) ≥ M`!
  let C_err : ℝ := B_f + (k : ℝ) * addVal v (G.eval x₀)
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((M + C_err) / ε)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have hNε : M + C_err < (N : ℝ) * ε := by
    have h1 : M + C_err < (N0 : ℝ) * ε := (div_lt_iff₀ hε).mp hN0
    have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 N0
    nlinarith
  -- Truncated inverse polynomial for `(1 + δ_poly)^{-k}`: `(∑_{s < N} (-δ_poly)^s)^k`!
  -- Wait: use `inv1_N := ∑_{s ∈ range N} (-δ_poly)^s`, so `1 - (1 + δ_poly) * inv1_N = (-δ_poly)^N`!
  -- Then `invk_N := inv1_N ^ k` satisfies `1 - (1 + δ_poly)^k * invk_N` is divisible by `(-δ_poly)^N`!
  let inv1 : Polynomial L := ∑ s ∈ Finset.range N, (-δ_poly) ^ s
  let T : Polynomial L := Polynomial.C ((G.eval x₀) ^ k)⁻¹ * f_shift * inv1 ^ k
  refine ⟨T, ?_, fun h hh => ?_⟩
  · -- `T.eval 0 = f(x₀) / G(x₀)^k = locEvalHom x₀ hx₀ F`!
    rw [hF_mk, locEvalHom_mk]
    dsimp only [T]
    have hinv1_0 : inv1.eval 0 = 1 := by
      dsimp only [inv1]
      rw [show (∑ s ∈ Finset.range N, (-δ_poly) ^ s).eval 0 = ∑ s ∈ Finset.range N, ((-δ_poly) ^ s).eval 0 from
        map_sum (Polynomial.evalRingHom 0) _ _]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro s _ hs0; rw [Polynomial.eval_pow, Polynomial.eval_neg, hδ0, neg_zero, zero_pow hs0]
      · intro h; exact (h (Finset.mem_range.mpr hN1)).elim
    have hf0 : f_shift.eval 0 = f.eval x₀ := by dsimp only [f_shift, shiftPoly]; rw [Polynomial.eval_comp]; simp
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hf0, hinv1_0, one_pow, mul_one]
    rw [div_eq_mul_inv, mul_comm]
  · intro hx_ne
    rw [hF_mk, locEvalHom_mk]
    have hG_info := eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε.le (x := x₀ + h) (by simpa using hh)
    have hδh_gt : HasValGt v (δ_poly.eval h) ε := by rw [hδ_eval]; exact hG_info.2.2
    -- Algebraic identity: `(1 + d) * (∑_{s < N} (-d)^s) = 1 - (-d)^N`!
    set d : L := δ_poly.eval h
    have hgeom : (1 + d) * inv1.eval h = 1 - (-d) ^ N := by
      dsimp only [inv1]
      have hev_sum : (∑ s ∈ Finset.range N, (-δ_poly) ^ s).eval h = ∑ s ∈ Finset.range N, (-d) ^ s := by
        change (Polynomial.evalRingHom h) (∑ s ∈ Finset.range N, (-δ_poly) ^ s) = _
        rw [map_sum]
        apply Finset.sum_congr rfl; intro s _; simp [d]
      rw [hev_sum]
      have h1 : (∑ s ∈ Finset.range N, (-d) ^ s) * (1 - (-d)) = 1 - (-d) ^ N := geom_sum_mul_neg (-d) N
      rw [mul_comm] at h1
      have h1d : 1 + d = 1 - (-d) := by ring
      rw [h1d]; exact h1
    have hdiff_pow : HasValGt v (1 - ((1 + d) * inv1.eval h) ^ k) ((N : ℝ) * ε) := by
      rw [hgeom]
      have hdN : HasValGt v ((-d) ^ N) ((N : ℝ) * ε) :=
        hasValGt_pow v (hasValGt_neg v hδh_gt) hN1
      have hbase_ge : HasValGe v (1 - (-d) ^ N) 0 :=
        CoupledAS.hasValGe_sub v (Or.inr (le_of_eq (addVal_one v).symm))
          (hasValGt_imp_hasValGe v (hasValGt_mono v (by positivity) hdN))
      have hrec : ∀ m : ℕ, HasValGt v (1 - (1 - (-d) ^ N) ^ m) ((N : ℝ) * ε) := by
        intro m; induction m with
        | zero => simp [hasValGt_zero]
        | succ m ihm =>
          have hrew : 1 - (1 - (-d) ^ N) ^ (m + 1) =
              (-d) ^ N * (1 - (-d) ^ N) ^ m + (1 - (1 - (-d) ^ N) ^ m) := by ring
          rw [hrew]
          have hm := hasValGt_mul_of_gt_ge v hdN (by simpa using CoupledAS.hasValGe_pow v hbase_ge m)
          rw [add_zero] at hm
          exact hasValGt_add v hm ihm
      exact hrec k
    -- Express `f(x₀+h)/G(x₀+h)^k - T(h) = (f(x₀+h) / G(x₀+h)^k) * (1 - ((1+d) * inv1(h))^k)`!
    have h1d_eq : 1 + d = G.eval (x₀ + h) / G.eval x₀ := by dsimp only [d]; rw [hδ_eval]; ring
    have hf_shift_ev : f_shift.eval h = f.eval (x₀ + h) := by
      dsimp only [f_shift, shiftPoly]; rw [Polynomial.eval_comp]; simp [add_comm]
    have hrem : f.eval (x₀ + h) / (G.eval (x₀ + h)) ^ k - T.eval h =
        (f.eval (x₀ + h) * ((G.eval (x₀ + h)) ^ k)⁻¹) * (1 - ((1 + d) * inv1.eval h) ^ k) := by
      dsimp only [T]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hf_shift_ev]
      rw [h1d_eq, mul_pow, div_pow]
      field_simp [hx_ne, hx₀]
    rw [hrem]
    have hGk_ge : HasValGe v (((G.eval (x₀ + h)) ^ k)⁻¹) (-((k : ℝ) * addVal v (G.eval x₀))) := by
      right
      rw [CoupledAS.addVal_inv v (pow_ne_zero k hx_ne), CoupledAS.addVal_pow v hx_ne k, hG_info.2.1]
    have hpref_ge : HasValGe v (f.eval (x₀ + h) * ((G.eval (x₀ + h)) ^ k)⁻¹) (-C_err) := by
      have hm := CoupledAS.hasValGe_mul v (hBf_ge h hh) hGk_ge
      exact CoupledAS.hasValGe_mono v (by dsimp only [C_err]; linarith) hm
    have hmul := hasValGt_mul_of_ge_gt v hpref_ge hdiff_pow
    exact hasValGt_mono v (by linarith) hmul

/-- The `ℤ/p^nℤ`-submodule of collapsed linear combinations of a general 1-variable rational Witt
tuple `W : Fin m → Wn p n (Localization.Away G)` on the pole-free ball `B°(x₀, poleRadius)`! -/
def rat1WnCollapsedSubmodule
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    {r n m : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin m → Wn p n (Localization.Away G))
    {x₀ : L} (hx₀ : G.eval x₀ ≠ 0) :
    Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)) where
  carrier := { c | ∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
    WnEq p n (wnLinComb p (fun i => locWnEval p (W i)
      (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1) c)
      (wnLinComb p (fun i => locWnEval p (W i) hx₀) c) }
  zero_mem' := fun x hx => by
    change WnEq p n (wnLinComb p _ 0) (wnLinComb p _ 0)
    rw [wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0
  add_mem' := fun {a b} ha hb x hx => by
    change WnEq p n (wnLinComb p _ (a + b)) (wnLinComb p _ (a + b))
    rw [wnLinComb_add, wnLinComb_add]
    exact wnEq_add p (ha x hx) (hb x hx)
  smul_mem' := fun a {c} hc x hx => by
    change WnEq p n (wnLinComb p _ (a • c)) (wnLinComb p _ (a • c))
    rw [wnLinComb_smul, wnLinComb_smul]
    exact wnEq_zsmul p a (hc x hx)

omit [CharP E p] in
/-- **THEOREM 4A (Exact All-Length 1-Variable General Rational $W_n$ Shell Theorem — Split OR Non-Split Denominators, ALL `n ≥ 1`!):**
For ANY 1-variable rational Witt tuple `W : Fin m → Wn p n (Localization.Away G)` (with `G` splitting
in any extension `(E, vE)` of `(L, v)`), ANY `x₀ ∈ L` with `G.eval x₀ ≠ 0`, and ANY target
`ξ : Fin m → Wn p n L`:
the joint $W_n$-image of `(W_1, ..., W_m)` on the pole-free ball `B°(x₀, poleRadius vE hr α x₀)`
is **EXACTLY** the single affine `ℤ/p^nℤ`-coset cut out by `rat1WnCollapsedSubmodule`! -/
theorem exact_rat1_shell_Wn_image [PerfectRing L p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {r n m : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin m → Wn p n (Localization.Away G))
    {x₀ : L} (hx₀ : G.eval x₀ ≠ 0)
    (ξ : Fin m → Wn p n L) :
    (∃ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
      ∀ i : Fin m, WnEq p n (locWnEval p (W i)
        (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1) (ξ i)) ↔
    (∀ c ∈ rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W hx₀,
      WnEq p n (wnLinComb p (fun i => locWnEval p (W i) hx₀) c) (wnLinComb p ξ c)) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have : CharP (MvPolynomial (Fin 1) L) p := charP_mvPoly p 1
  let r0 : ℝ := poleRadius (L := L) vE hr α x₀
  constructor
  · rintro ⟨x, hx, hsol⟩ c hc
    exact wnEq_trans p (wnEq_symm p (hc x hx)) (wnEq_linComb p c hsol)
  · intro haff
    -- For each `c ∉ V_rat`, pick ONE witness `x_c ∈ B°(x₀, r0)` with `¬ WnEq (W_c x_c) (W_c x₀)`!
    let V := rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W hx₀
    let badC : Finset (Fin m → ZMod (p ^ n)) := Finset.univ.filter fun c => c ∉ V
    have hex_wit : ∀ c : {c // c ∈ badC},
        ∃ (x : L) (hx : HasValGt v (x - x₀) r0),
          ¬ WnEq p n (wnLinComb p (fun i => locWnEval p (W i)
              (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1) c.1)
            (wnLinComb p (fun i => locWnEval p (W i) hx₀) c.1) := by
      intro c
      have hnot : c.1 ∉ V := (Finset.mem_filter.mp c.2).2
      change ¬ ∀ (x : L) (hx : HasValGt v (x - x₀) r0), _ at hnot
      push Not at hnot; exact hnot
    choose x_of hx_of hnot_of using hex_wit
    -- Choose ONE `ε > 0` small enough that EVERY `x_of c` has `HasValGt v (x_of c - x₀) (r0 + ε)`!
    have hxc_ne : ∀ c : {c // c ∈ badC}, x_of c - x₀ ≠ 0 := fun c h0 => by
      have hx_eq : x_of c = x₀ := sub_eq_zero.mp h0
      apply hnot_of c
      have hloc_congr : ∀ (i : Fin m) (y₁ y₂ : L) (h1 : G.eval y₁ ≠ 0) (h2 : G.eval y₂ ≠ 0),
          y₁ = y₂ → locWnEval p (W i) h1 = locWnEval p (W i) h2 := by
        rintro i y₁ _ h1 h2 rfl; rfl
      have hev_eq : (fun i => locWnEval p (W i)
          (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx_of c)).1) =
          (fun i => locWnEval p (W i) hx₀) := funext fun i => hloc_congr i _ _ _ _ hx_eq
      rw [hev_eq]; exact wnEq_refl p _
    let epsCands : Finset ℝ :=
      insert 1 (badC.attach.image fun c => (addVal v (x_of c - x₀) - r0) / 2)
    have heps_ne : epsCands.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let ε : ℝ := epsCands.min' heps_ne
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]; intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact one_pos
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy'
        have hgt := (hx_of c).resolve_left (hxc_ne c)
        linarith
    have hx_of_in : ∀ c : {c // c ∈ badC}, HasValGt v (x_of c - x₀) (r0 + ε) := fun c => by
      right
      have hgt := (hx_of c).resolve_left (hxc_ne c)
      have hle : ε ≤ (addVal v (x_of c - x₀) - r0) / 2 := Finset.min'_le epsCands _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, rfl⟩))
      linarith
    -- Uniform valuation lower bound `-B_val` for `(W i).coeff j` on `B°(x₀, r0 + ε)`!
    -- Wait: approximate each `(W i).coeff j` to precision `0` first to get a uniform lower bound `-B_val`
    -- (since `eval_approx` gives `|v(F(x) - T0(h))| > 0`, and `T0(h)` is a polynomial bounded below on `B°(0, r0+ε)`!)!
    choose T0_of hT0_ev0 hT0_spec using fun ij : Fin m × Fin n =>
      rat1_poly_approx_ge v vE hv_ext hr haG he_pos hG_split hx₀ ((W ij.1).coeff ij.2) hε_pos 0
    let coeffVals : Finset ℝ :=
      insert 0 ((Finset.univ : Finset (Fin m × Fin n)).biUnion fun ij =>
        (T0_of ij).support.image fun d => |addVal v ((T0_of ij).coeff d) + (d : ℝ) * (r0 + ε)|)
    let B_val : ℝ := coeffVals.max' ⟨0, Finset.mem_insert_self 0 _⟩
    have hB_nonneg : 0 ≤ B_val := Finset.le_max' coeffVals 0 (Finset.mem_insert_self 0 _)
    have hW_ge_B : ∀ (i : Fin m) (j : Fin n) (h : L) (hh : HasValGt v h (r0 + ε)),
        HasValGe v (locEvalHom (x₀ + h)
          (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (by simpa using hh)).1
          ((W i).coeff j)) (-B_val) := by
      intro i j h hh
      have hT0_ge : HasValGe v ((T0_of (i, j)).eval h) (-B_val) := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        apply hasValGe_sum; intro d hd
        have hmem : |addVal v ((T0_of (i, j)).coeff d) + (d : ℝ) * (r0 + ε)| ∈ coeffVals :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
            Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)
        have hle := Finset.le_max' coeffVals _ hmem
        by_cases hd0 : d = 0
        · subst hd0; simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at hle ⊢
          by_cases hc0 : (T0_of (i, j)).coeff 0 = 0
          · exact Or.inl hc0
          · exact Or.inr (by linarith [neg_abs_le (addVal v ((T0_of (i, j)).coeff 0))])
        · have hpow := hasValGt_imp_hasValGe v (hasValGt_pow v hh (Nat.pos_of_ne_zero hd0))
          have hm := CoupledAS.hasValGe_mul v
            (by by_cases hc0 : (T0_of (i, j)).coeff d = 0
                · exact Or.inl hc0
                · exact Or.inr (le_refl _)) hpow
          exact CoupledAS.hasValGe_mono v (by linarith [neg_abs_le (addVal v ((T0_of (i, j)).coeff d) + (d : ℝ) * (r0 + ε))]) hm
      have hdiff0 := hT0_spec (i, j) h hh
      have hrew : locEvalHom (x₀ + h)
          (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (by simpa using hh)).1
          ((W i).coeff j) =
          (T0_of (i, j)).eval h + (locEvalHom (x₀ + h)
            (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (by simpa using hh)).1
            ((W i).coeff j) - (T0_of (i, j)).eval h) := by ring
      rw [hrew]
      exact CoupledAS.hasValGe_add v hT0_ge
        (hasValGt_imp_hasValGe v (hasValGt_mono v (by linarith) hdiff0))
    -- Get Witt-vector continuity bound `M_wn` and approximate every `(W i).coeff j` to precision `M_wn`!
    obtain ⟨M_wn, _, hM_spec⟩ := exists_wn_sub_val_lt_one_bound v p n B_val hB_nonneg
    choose T_poly hT_ev0 hT_spec using fun ij : Fin m × Fin n =>
      rat1_poly_approx_ge v vE hv_ext hr haG he_pos hG_split hx₀ ((W ij.1).coeff ij.2) hε_pos M_wn
    -- Embed univariate polynomials `T_poly (i, j)` into `MvPolynomial (Fin 1) L`!
    let toMv : Polynomial L →+* MvPolynomial (Fin 1) L :=
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L)).toRingHom
    have htoMv_eval : ∀ (P : Polynomial L) (h : L),
        MvPolynomial.eval (fun _ : Fin 1 => h) (toMv P) = P.eval h := fun P h => by
      dsimp only [toMv]
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, Polynomial.eval_add, hp₁, hp₂]
      | monomial k a => simp [Polynomial.aeval_monomial]
    let T_mv : Fin m → Wn p n (MvPolynomial (Fin 1) L) := fun i =>
      TruncatedWittVector.mk p fun j => toMv (T_poly (i, j))
    have hTmv_ev0 : ∀ i : Fin m, mvWnEval p (T_mv i) 0 = locWnEval p (W i) hx₀ := fun i =>
      TruncatedWittVector.ext fun j => by
        rw [coeff_mvWnEval, coeff_locWnEval]
        dsimp only [T_mv]; rw [TruncatedWittVector.coeff_mk]
        change MvPolynomial.eval (fun _ : Fin 1 => (0 : L)) (toMv (T_poly (i, j))) = _
        rw [htoMv_eval, hT_ev0 (i, j)]
    have hTmv_approx : ∀ (i : Fin m) (h : L) (hh : HasValGt v h (r0 + ε)),
        WnEq p n (locWnEval p (W i)
          (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (x := x₀ + h) (by simpa using hh)).1)
          (mvWnEval p (T_mv i) (fun _ => h)) := by
      intro i h hh
      apply inWnWP_of_val_lt_one p v hHensel n
      apply hM_spec
      · intro j; rw [coeff_locWnEval]; exact hW_ge_B i j h hh
      · intro j; rw [coeff_locWnEval, coeff_mvWnEval]
        dsimp only [T_mv]; rw [TruncatedWittVector.coeff_mk, htoMv_eval]
        exact hT_spec (i, j) h hh
    -- Show `mvWnCollapsedSubmodule v p T_mv (fun _ => r0 + ε) ≤ V`!
    have hsub_le : mvWnCollapsedSubmodule v p T_mv (fun _ => r0 + ε) ≤ V := by
      intro c hc_T
      by_contra hnot_V
      have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot_V⟩
      let cs : {c // c ∈ badC} := ⟨c, hc_bad⟩
      let h_c : L := x_of cs - x₀
      have hh_c : HasValGt v h_c (r0 + ε) := hx_of_in cs
      -- `hc_T` forces `wnLinComb T_mv c (h_c) ≡_{℘_n} wnLinComb T_mv c (0)`!
      have hshift0_T : (fun i => mvWnShift p (T_mv i) 0) = T_mv := funext fun i =>
        TruncatedWittVector.ext fun j => by
          rw [coeff_mvWnShift]; unfold mvShiftPoly mvShiftPolyHom
          induction (T_mv i).coeff j using MvPolynomial.induction_on with
          | C a => simp
          | add g₁ g₂ h₁ h₂ => rw [map_add, h₁, h₂]
          | mul_X g s hg => simp
      have hT_same := (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn T_mv 0 (fun _ => r0 + ε)
        (fun i => mvWnEval p (T_mv i) (fun _ => h_c))).mp
        ⟨fun _ => h_c, fun _ => by simpa using hh_c, fun i => wnEq_refl p _⟩ c (by rwa [hshift0_T])
      -- Bridge to `locWnEval` at `x_of cs = x₀ + h_c`!
      have hW_T : WnEq p n
          (wnLinComb p (fun i => locWnEval p (W i)
            (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (x := x₀ + h_c) (by simpa using hh_c)).1) c)
          (wnLinComb p (fun i => mvWnEval p (T_mv i) (fun _ => h_c)) c) :=
        wnEq_linComb p c fun i => hTmv_approx i h_c hh_c
      have hsame_W : WnEq p n
          (wnLinComb p (fun i => locWnEval p (W i)
            (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx_of cs)).1) c)
          (wnLinComb p (fun i => locWnEval p (W i) hx₀) c) := by
        have hx_eq : x₀ + h_c = x_of cs := by dsimp only [h_c]; ring
        have hloc_congr : ∀ (i : Fin m) (y₁ y₂ : L) (h1 : G.eval y₁ ≠ 0) (h2 : G.eval y₂ ≠ 0),
            y₁ = y₂ → locWnEval p (W i) h1 = locWnEval p (W i) h2 := by
          rintro i y₁ _ h1 h2 rfl; rfl
        have h1 : (fun i => locWnEval p (W i)
            (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx_of cs)).1) =
            (fun i => locWnEval p (W i)
              (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (x := x₀ + h_c) (by simpa using hh_c)).1) :=
          funext fun i => hloc_congr i _ _ _ _ hx_eq.symm
        rw [h1]
        have h0_eq : wnLinComb p (fun i => mvWnEval p (T_mv i) 0) c =
            wnLinComb p (fun i => locWnEval p (W i) hx₀) c := by simp_rw [hTmv_ev0]
        rw [← h0_eq]
        exact wnEq_trans p hW_T (wnEq_symm p hT_same)
      exact hnot_of cs hsame_W
    -- Apply `exact_multivar_Wn_polydisk_image` to `T_mv` on `B°(0, r0 + ε)`!
    have hshift0_T : (fun i => mvWnShift p (T_mv i) 0) = T_mv := funext fun i =>
      TruncatedWittVector.ext fun j => by
        rw [coeff_mvWnShift]; unfold mvShiftPoly mvShiftPolyHom
        induction (T_mv i).coeff j using MvPolynomial.induction_on with
        | C a => simp
        | add g₁ g₂ h₁ h₂ => rw [map_add, h₁, h₂]
        | mul_X g s hg => simp
    have hT_sol := (exact_multivar_Wn_polydisk_image v p hHensel hNontriv hn T_mv 0 (fun _ => r0 + ε) ξ).mpr
    rw [hshift0_T] at hT_sol
    have hT_aff : ∀ c ∈ mvWnCollapsedSubmodule v p T_mv (fun _ => r0 + ε),
        WnEq p n (wnLinComb p (fun i => mvWnEval p (T_mv i) 0) c) (wnLinComb p ξ c) := by
      intro c hc; simp_rw [hTmv_ev0]; exact haff c (hsub_le hc)
    obtain ⟨h_vec, hh_ball, hh_sol⟩ := hT_sol hT_aff
    have hh_gt : HasValGt v (h_vec 0) (r0 + ε) := by simpa using hh_ball 0
    have hvec_eq : (fun _ : Fin 1 => h_vec 0) = h_vec := funext fun s => by rw [Subsingleton.elim s 0]
    refine ⟨x₀ + h_vec 0, hasValGt_mono v (le_add_of_nonneg_right hε_pos.le) (by simpa [r0] using hh_gt), fun i => ?_⟩
    have ha_eq := hTmv_approx i (h_vec 0) hh_gt
    rw [hvec_eq] at ha_eq
    exact wnEq_trans p ha_eq (hh_sol i)

/-! ### 4.2 Lifting $W_1$-Collapse from `L` to `E` & Open-Annulus Constant-Offset Theorem -/

/-- `asReduce` commutes with `Polynomial.map (algebraMap L E)` over perfect fields `L, E` of char `p`! -/
private lemma map_asReduce_eq [PerfectRing L p] [PerfectRing E p] (P : Polynomial L) :
    (asReduce p P).map (algebraMap L E) = asReduce p (P.map (algebraMap L E)) := by
  have hfrob1 : ∀ a : L, algebraMap L E ((frobeniusEquiv L p).symm a) =
      (frobeniusEquiv E p).symm (algebraMap L E a) := fun a => by
    apply frobenius_inj E p
    change (algebraMap L E ((frobeniusEquiv L p).symm a)) ^ p =
      ((frobeniusEquiv E p).symm (algebraMap L E a)) ^ p
    rw [← map_pow]
    have hL : ((frobeniusEquiv L p).symm a) ^ p = a := (frobeniusEquiv L p).apply_symm_apply a
    have hE : ((frobeniusEquiv E p).symm (algebraMap L E a)) ^ p = algebraMap L E a :=
      (frobeniusEquiv E p).apply_symm_apply (algebraMap L E a)
    rw [hL, hE]
  have hfrob : ∀ (k : ℕ) (a : L), algebraMap L E (frobInv p k a) = frobInv p k (algebraMap L E a) := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a; rw [frobInv_succ, frobInv_succ, hfrob1, ih]
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [asReduce_add, Polynomial.map_add, Polynomial.map_add, asReduce_add, h₁, h₂]
  | monomial d a =>
    rw [asReduce_monomial, Polynomial.map_monomial, Polynomial.map_monomial, asReduce_monomial, hfrob]

/-- **L-to-E Collapse Lift:** If `L ≠ ℘(L)` and `F : Localization.Away G` is `W_1`-collapsed on
`B°(x₀, poleRadius) ∩ L`, then its base-change `locMapExt F` is `W_1`-collapsed on ALL of
`B°(algebraMap L E x₀, poleRadius) ⊆ E`! -/
lemma rat1_collapsed_L_imp_collapsed_E [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    {r : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Localization.Away G) {x₀ : L} (hx₀ : G.eval x₀ ≠ 0)
    (hcol_L : ∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
      ASEq p (locEvalHom x (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1 F)
             (locEvalHom x₀ hx₀ F)) :
    ∀ (y : E) (hy : HasValGt vE (y - algebraMap L E x₀) (poleRadius (L := L) vE hr α x₀)),
      have hy_ne : (G.map (algebraMap L E)).eval y ≠ 0 := by
        -- From `eval_G_ball_const_val` over `E`!
        have hGE : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
          rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
          exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
        exact (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
          (by simpa using hG_split) hGE le_rfl (by simpa [poleRadius] using hy)).1
      ASEq p (locEvalHomE (E := E) y hy_ne (locMapExt (E := E) F))
             (algebraMap L E (locEvalHom x₀ hx₀ F)) := by
  classical
  obtain ⟨α₀, hα₀⟩ := hNotTriv_L
  have haddVal_ext : ∀ z : L, addVal vE (algebraMap L E z) = addVal v z := fun z => by
    by_cases hz : z = 0
    · subst hz; simp [addVal]
    · have hiz : algebraMap L E z ≠ 0 := fun h => hz ((algebraMap L E).injective (by simpa using h))
      unfold addVal; simp only [hiz, hz, ↓reduceDIte]
      congr 2
      have h1 : ∀ (a b : WithZero (Multiplicative ℝ)) (ha : a ≠ 0) (hb : b ≠ 0),
          a = b → WithZero.unzero ha = WithZero.unzero hb := by rintro a b ha hb rfl; rfl
      exact h1 _ _ _ _ (hv_ext z)
  have hge_ext : ∀ (z : L) (M : ℝ), HasValGe vE (algebraMap L E z) M ↔ HasValGe v z M := fun z M => by
    unfold HasValGe; rw [haddVal_ext z, map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective]
  have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
  let r0 : ℝ := poleRadius (L := L) vE hr α x₀
  intro y hy hy_ne
  by_cases hy0 : y = algebraMap L E x₀
  · subst hy0
    have hcomp := RingHom.congr_fun (locEvalHomE_comp_locMapExt (E := E) x₀ hx₀ hx₀E) F
    simp only [RingHom.comp_apply] at hcomp
    have hcongr : locEvalHomE (E := E) (algebraMap L E x₀) hy_ne (locMapExt (E := E) F) =
        locEvalHomE (E := E) (algebraMap L E x₀) hx₀E (locMapExt (E := E) F) := rfl
    rw [hcongr, hcomp]; exact asEq_refl p _
  -- Non-trivial `y ≠ ι x₀`: pick `ε := (addVal vE (y - ι x₀) - r0) / 2 > 0`!
  have hynz : y - algebraMap L E x₀ ≠ 0 := sub_ne_zero.mpr hy0
  have hgt_y : r0 < addVal vE (y - algebraMap L E x₀) := hy.resolve_left hynz
  let ε : ℝ := (addVal vE (y - algebraMap L E x₀) - r0) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hy_in : HasValGt vE (y - algebraMap L E x₀) (r0 + ε) := Or.inr (by dsimp only [ε]; linarith)
  -- Build a polynomial `T : Polynomial L` approximating `F` within `𝔪_L` on `B°(x₀, r0 + ε)` AND
  -- whose base-change `T.map (algebraMap L E)` approximates `locMapExt F` within `𝔪_E` on `B°(ι x₀, r0 + ε)`!
  -- Wait: we get this directly from `rat1_poly_approx_ge`'s EXPLICIT construction `T_N` (same `N` works for both `L` and `E`!)!
  obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hF_eq⟩ := IsLocalization.surj (Submonoid.powers G) F
  have hF_mk : F = IsLocalization.mk' (Localization.Away G) f (⟨G ^ k, k, rfl⟩ : Submonoid.powers G) :=
    IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hF_eq)
  let δ_poly : Polynomial L := Polynomial.C (G.eval x₀)⁻¹ * shiftPoly G x₀ - 1
  let f_shift : Polynomial L := shiftPoly f x₀
  let fCands : Finset ℝ :=
    insert 0 (f_shift.support.image fun d => |addVal v (f_shift.coeff d) + (d : ℝ) * (r0 + ε)|)
  let B_f : ℝ := fCands.max' ⟨0, Finset.mem_insert_self 0 _⟩
  let C_err : ℝ := B_f + (k : ℝ) * addVal v (G.eval x₀)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C_err / ε)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have hNε : C_err < (N : ℝ) * ε := by
    have h1 : C_err < (N0 : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN0
    have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 N0
    nlinarith
  let inv1 : Polynomial L := ∑ s ∈ Finset.range N, (-δ_poly) ^ s
  let T : Polynomial L := Polynomial.C ((G.eval x₀) ^ k)⁻¹ * f_shift * inv1 ^ k
  have hT_ev0 : T.eval 0 = locEvalHom x₀ hx₀ F := by
    rw [hF_mk, locEvalHom_mk]
    dsimp only [T]
    have hδ0 : δ_poly.eval 0 = 0 := by
      dsimp only [δ_poly, shiftPoly]; simp [inv_mul_cancel₀ hx₀]
    have hinv1_0 : inv1.eval 0 = 1 := by
      dsimp only [inv1]
      change (Polynomial.evalRingHom 0) (∑ s ∈ Finset.range N, (-δ_poly) ^ s) = 1
      rw [map_sum, Finset.sum_eq_single 0]
      · simp
      · intro s _ hs0; simp [hδ0, zero_pow hs0]
      · intro h; exact (h (Finset.mem_range.mpr hN1)).elim
    have hf0 : f_shift.eval 0 = f.eval x₀ := by dsimp only [f_shift, shiftPoly]; rw [Polynomial.eval_comp]; simp
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hf0, hinv1_0, one_pow, mul_one]
    rw [div_eq_mul_inv, mul_comm]
  -- Approximation over `E` (holds for ALL `h ∈ E` with `HasValGt vE h (r0 + ε)`, hence also for `L`!)
  have happrox_E : ∀ (h : E) (hh : HasValGt vE h (r0 + ε)),
      have hxE_ne : (G.map (algebraMap L E)).eval (algebraMap L E x₀ + h) ≠ 0 :=
        (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
          (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + h) (by simpa [poleRadius, r0] using hh)).1
      HasValGt vE (locEvalHomE (E := E) (algebraMap L E x₀ + h) hxE_ne (locMapExt (E := E) F) -
                   (T.map (algebraMap L E)).eval h) 0 := by
    intro h hh hxE_ne
    have hGE_info := eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
      (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + h) (by simpa [poleRadius, r0] using hh)
    -- Compute `locEvalHomE (locMapExt F) = (f.map ι).eval (ι x₀ + h) / ((G.map ι).eval (ι x₀ + h))^k`!
    have hF_evE : locEvalHomE (E := E) (algebraMap L E x₀ + h) hxE_ne (locMapExt (E := E) F) =
        (f.map (algebraMap L E)).eval (algebraMap L E x₀ + h) /
        ((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k := by
      have hGk_ne : ((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k ≠ 0 := pow_ne_zero k hxE_ne
      rw [eq_div_iff hGk_ne]
      have h1 := congrArg (fun z => locEvalHomE (E := E) (algebraMap L E x₀ + h) hxE_ne (locMapExt (E := E) z)) hF_eq
      rw [map_mul, map_mul] at h1
      have hlift : ∀ P : Polynomial L,
          locEvalHomE (E := E) (algebraMap L E x₀ + h) hxE_ne
            (locMapExt (E := E) (algebraMap (Polynomial L) (Localization.Away G) P)) =
          (P.map (algebraMap L E)).eval (algebraMap L E x₀ + h) := fun P => by
        dsimp only [locEvalHomE, locMapExt]
        rw [IsLocalization.Away.lift_eq]; simp only [RingHom.comp_apply]
        rw [IsLocalization.Away.lift_eq]; rfl
      rw [hlift, hlift] at h1
      simpa [Polynomial.map_pow, Polynomial.eval_pow] using h1
    rw [hF_evE]
    set d : E := (δ_poly.map (algebraMap L E)).eval h
    have hd_eq : d = (G.map (algebraMap L E)).eval (algebraMap L E x₀ + h) /
        (G.map (algebraMap L E)).eval (algebraMap L E x₀) - 1 := by
      dsimp only [d, δ_poly, shiftPoly]
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one,
        Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, map_inv₀]
      have hGx0_eq : algebraMap L E (G.eval x₀) = (G.map (algebraMap L E)).eval (algebraMap L E x₀) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [hGx0_eq, div_eq_mul_inv, mul_comm]
    have hd_gt : HasValGt vE d ε := by rw [hd_eq]; exact hGE_info.2.2
    have hgeom : (1 + d) * (inv1.map (algebraMap L E)).eval h = 1 - (-d) ^ N := by
      dsimp only [inv1]
      rw [Polynomial.map_sum]
      have hev : (∑ s ∈ Finset.range N, ((-δ_poly) ^ s).map (algebraMap L E)).eval h =
          ∑ s ∈ Finset.range N, (-d) ^ s := by
        change (Polynomial.evalRingHom h) _ = _
        rw [map_sum]; apply Finset.sum_congr rfl; intro s _
        simp [d, Polynomial.map_pow, Polynomial.map_neg]
      rw [hev]
      have h1 : (∑ s ∈ Finset.range N, (-d) ^ s) * (1 - (-d)) = 1 - (-d) ^ N := geom_sum_mul_neg (-d) N
      rw [mul_comm] at h1
      have h1d : 1 + d = 1 - (-d) := by ring
      rw [h1d]; exact h1
    have hdiff_pow : HasValGt vE (1 - ((1 + d) * (inv1.map (algebraMap L E)).eval h) ^ k) ((N : ℝ) * ε) := by
      rw [hgeom]
      have hdN : HasValGt vE ((-d) ^ N) ((N : ℝ) * ε) :=
        hasValGt_pow vE (hasValGt_neg vE hd_gt) hN1
      have hbase_ge : HasValGe vE (1 - (-d) ^ N) 0 :=
        CoupledAS.hasValGe_sub vE (Or.inr (le_of_eq (addVal_one vE).symm))
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by positivity) hdN))
      have hrec : ∀ m : ℕ, HasValGt vE (1 - (1 - (-d) ^ N) ^ m) ((N : ℝ) * ε) := by
        intro m; induction m with
        | zero => simp [hasValGt_zero]
        | succ m ihm =>
          have hrew : 1 - (1 - (-d) ^ N) ^ (m + 1) =
              (-d) ^ N * (1 - (-d) ^ N) ^ m + (1 - (1 - (-d) ^ N) ^ m) := by ring
          rw [hrew]
          have hm := hasValGt_mul_of_gt_ge vE hdN (by simpa using CoupledAS.hasValGe_pow vE hbase_ge m)
          rw [add_zero] at hm
          exact hasValGt_add vE hm ihm
      exact hrec k
    have hf_shift_ev : (f_shift.map (algebraMap L E)).eval h =
        (f.map (algebraMap L E)).eval (algebraMap L E x₀ + h) := by
      dsimp only [f_shift, shiftPoly]
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_comp]
      simp
    have hrem : (f.map (algebraMap L E)).eval (algebraMap L E x₀ + h) /
        ((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k - (T.map (algebraMap L E)).eval h =
        ((f.map (algebraMap L E)).eval (algebraMap L E x₀ + h) *
          (((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k)⁻¹) *
          (1 - ((1 + d) * (inv1.map (algebraMap L E)).eval h) ^ k) := by
      dsimp only [T]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hf_shift_ev, map_inv₀, map_pow]
      have hGx0_eq : algebraMap L E (G.eval x₀) = (G.map (algebraMap L E)).eval (algebraMap L E x₀) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      have h1d_eq : 1 + d = (G.map (algebraMap L E)).eval (algebraMap L E x₀ + h) /
          (G.map (algebraMap L E)).eval (algebraMap L E x₀) := by rw [hd_eq]; ring
      rw [hGx0_eq, h1d_eq, mul_pow, div_pow]
      field_simp [hxE_ne, hx₀E]
    rw [hrem]
    have hBf_geE : HasValGe vE ((f.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) (-B_f) := by
      rw [← hf_shift_ev, Polynomial.eval_eq_sum, Polynomial.sum_def]
      apply hasValGe_sum; intro deg hdeg
      have hdeg_L : deg ∈ f_shift.support := by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hdeg
        exact Polynomial.mem_support_iff.mpr fun h0 => hdeg (by rw [h0, map_zero])
      have hmem : |addVal v (f_shift.coeff deg) + (deg : ℝ) * (r0 + ε)| ∈ fCands :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨deg, hdeg_L, rfl⟩)
      have hle := Finset.le_max' fCands _ hmem
      rw [Polynomial.coeff_map]
      by_cases hd0 : deg = 0
      · subst hd0; simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at hle ⊢
        rw [hge_ext]; exact Or.inr (by linarith [neg_abs_le (addVal v (f_shift.coeff 0))])
      · have hpow := hasValGt_imp_hasValGe vE (hasValGt_pow vE hh (Nat.pos_of_ne_zero hd0))
        have hcoeff_ge : HasValGe vE (algebraMap L E (f_shift.coeff deg)) (addVal v (f_shift.coeff deg)) := by
          rw [hge_ext]; exact Or.inr (le_refl _)
        have hm := CoupledAS.hasValGe_mul vE hcoeff_ge hpow
        exact CoupledAS.hasValGe_mono vE (by linarith [neg_abs_le (addVal v (f_shift.coeff deg) + (deg : ℝ) * (r0 + ε))]) hm
    have hGk_geE : HasValGe vE ((((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k)⁻¹)
        (-((k : ℝ) * addVal v (G.eval x₀))) := by
      right
      rw [CoupledAS.addVal_inv vE (pow_ne_zero k hxE_ne), CoupledAS.addVal_pow vE hxE_ne k, hGE_info.2.1]
      have hGx0_eq : (G.map (algebraMap L E)).eval (algebraMap L E x₀) = algebraMap L E (G.eval x₀) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [hGx0_eq, haddVal_ext]
    have hpref_ge := CoupledAS.hasValGe_mono vE (show -C_err ≤ -B_f + -((k : ℝ) * addVal v (G.eval x₀)) by linarith)
      (CoupledAS.hasValGe_mul vE hBf_geE hGk_geE)
    exact hasValGt_mono vE (by linarith) (hasValGt_mul_of_ge_gt vE hpref_ge hdiff_pow)
  -- Step 1: `T` is `IsCollapsedAt v p T (r0 + ε)` over `L`!
  have hT_col_L : IsCollapsedAt v p T (r0 + ε) := by
    by_contra hnc
    -- By `exact_coupled_AS_image` over `L` on `T` at `(0, r0 + ε)`, pick `h ∈ B°(0, r0 + ε)` with `T(h) ≡_wp T(0) + α₀`!
    have h1row := (exact_coupled_AS_image v p hHensel hNontriv
      (fun _ : Fin 1 => T) 0 (r0 + ε) (fun _ : Fin 1 => T.eval 0 + α₀)).mpr
    have hshift0 : (fun _ : Fin 1 => shiftPoly T 0) = (fun _ : Fin 1 => T) := funext fun _ => by
      unfold shiftPoly; simp
    rw [hshift0] at h1row
    have htriv : ∀ c ∈ collapsedSubspace v p (fun _ : Fin 1 => T) (r0 + ε), c = 0 := by
      intro c hc; ext i; rw [Subsingleton.elim i 0]; by_contra hc0
      have hc0' : c 0 ≠ 0 := hc0
      have hlin : linComb p (fun _ : Fin 1 => T) c = Polynomial.C (zcast p (c 0)) * T := by
        unfold linComb; simp
      have hcol_c : IsCollapsedAt v p (Polynomial.C (zcast p (c 0)) * T) (r0 + ε) := by rwa [← hlin]
      apply hnc; intro m hm hprim
      have h1 := hcol_c m hm hprim
      rw [asReduce_zcast_smul, Polynomial.coeff_C_mul] at h1
      have hzc_ne : (zcast p (c 0) : L) ≠ 0 := fun h0 => by
        have : ((c 0).val : L) = 0 := by simpa [zcast] using h0
        exact hc0' ((ZMod.val_eq_zero _).mp
          (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 0).val_lt))
      rcases h1 with h0 | hge
      · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
      · have hinv_ge : HasValGe v ((zcast p (c 0) : L)⁻¹) 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv v hzc_ne, addVal_zcast_eq_zero_of_ne v p hc0', neg_zero])
        have hm' := CoupledAS.hasValGe_mul v hinv_ge (Or.inr hge)
        rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm'
        exact hm'
    obtain ⟨h, hh0, hTh⟩ := h1row fun c hc => by rw [htriv c hc]; simp [asEq_refl]
    have hh : HasValGt v h (r0 + ε) := by simpa using hh0
    have hhh_E : HasValGt vE (algebraMap L E h) (r0 + ε) := by
      unfold HasValGt; rw [haddVal_ext, map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective]; exact hh
    have hdiff_E := happrox_E (algebraMap L E h) hhh_E
    have hx_ne_L : G.eval (x₀ + h) ≠ 0 :=
      (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (x := x₀ + h) (by simpa [r0] using hh)).1
    have hdiff_L : HasValGt v (locEvalHom (x₀ + h) hx_ne_L F - T.eval h) 0 := by
      unfold HasValGt at hdiff_E ⊢
      have heq : algebraMap L E (locEvalHom (x₀ + h) hx_ne_L F - T.eval h) =
          locEvalHomE (E := E) (algebraMap L E x₀ + algebraMap L E h)
            (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
              (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + algebraMap L E h)
              (by simpa [poleRadius, r0] using hhh_E)).1 (locMapExt (E := E) F) -
          (T.map (algebraMap L E)).eval (algebraMap L E h) := by
        rw [map_sub]
        have hcomp := RingHom.congr_fun (locEvalHomE_comp_locMapExt (E := E) (x₀ + h) hx_ne_L
          (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact fun h0 => hx_ne_L ((algebraMap L E).injective (by simpa using h0)))) F
        simp only [RingHom.comp_apply] at hcomp
        have hcongr : ∀ (y₁ y₂ : E) (h1 : (G.map (algebraMap L E)).eval y₁ ≠ 0) (h2 : (G.map (algebraMap L E)).eval y₂ ≠ 0),
            y₁ = y₂ → locEvalHomE (E := E) y₁ h1 (locMapExt (E := E) F) = locEvalHomE (E := E) y₂ h2 (locMapExt (E := E) F) := by
          rintro y₁ _ h1 h2 rfl; rfl
        rw [← hcomp]; congr 1
        · exact hcongr _ _ _ _ (map_add (algebraMap L E) x₀ h)
        · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [← haddVal_ext, ← map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective, heq]
      exact hdiff_E
    have hFT : ASEq p (locEvalHom (x₀ + h) hx_ne_L F) (T.eval h) :=
      hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hdiff_L)
    have hcol_h := hcol_L (x₀ + h) (hasValGt_mono v (le_add_of_nonneg_right hε_pos.le) (by simpa [r0] using hh))
    have hloc_congr : locEvalHom (x₀ + h) hx_ne_L F =
        locEvalHom (x₀ + h) (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hasValGt_mono v (le_add_of_nonneg_right hε_pos.le) (by simpa [r0] using hh))).1 F := rfl
    rw [← hloc_congr] at hcol_h
    have hT_same : ASEq p (T.eval h) (T.eval 0) := by
      rw [hT_ev0]; exact asEq_trans p (asEq_symm p hFT) hcol_h
    have hα0_wp : InWP p α₀ := by
      have h := asEq_trans p (asEq_symm p hT_same) (hTh 0)
      unfold ASEq at h
      have hrew : T.eval 0 - (T.eval 0 + α₀) = -α₀ := by ring
      rw [hrew] at h; simpa using inWP_neg p h
    exact hα₀ hα0_wp
  -- Step 2: `T.map (algebraMap L E)` is `IsCollapsedAt vE p _ (r0 + ε)` over `E`!
  have hT_col_E : IsCollapsedAt vE p (T.map (algebraMap L E)) (r0 + ε) := by
    intro m hm hprim
    rw [← map_asReduce_eq, Polynomial.coeff_map, hge_ext]
    exact hT_col_L m hm hprim
  -- Step 3: Evaluate at `h_y := y - ι x₀ ∈ B°(0, r0 + ε) ⊆ E`!
  let h_y : E := y - algebraMap L E x₀
  have hT_y_eq : ASEq p ((T.map (algebraMap L E)).eval h_y) ((T.map (algebraMap L E)).eval 0) := by
    -- By `asReduce`, `(T.map ι)(h_y) ≡_wp (asReduce (T.map ι))(h_y) ≡_{𝔪_E} (asReduce (T.map ι))(0) = (T.map ι)(0)`!
    have h1 : ASEq p ((T.map (algebraMap L E)).eval h_y) ((asReduce p (T.map (algebraMap L E))).eval h_y) :=
      asReduce_eval_asEq p (T.map (algebraMap L E)) h_y
    have h2 : HasValGt vE ((asReduce p (T.map (algebraMap L E))).eval h_y -
        (asReduce p (T.map (algebraMap L E))).eval 0) 0 := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, ← Polynomial.coeff_zero_eq_eval_zero]
      have hsub : (∑ d ∈ (asReduce p (T.map (algebraMap L E))).support,
          (asReduce p (T.map (algebraMap L E))).coeff d * h_y ^ d) -
          (asReduce p (T.map (algebraMap L E))).coeff 0 =
          ∑ d ∈ (asReduce p (T.map (algebraMap L E))).support.erase 0,
            (asReduce p (T.map (algebraMap L E))).coeff d * h_y ^ d := by
        by_cases h0 : 0 ∈ (asReduce p (T.map (algebraMap L E))).support
        · rw [← Finset.add_sum_erase _ _ h0]; simp
        · rw [Finset.erase_eq_of_notMem h0, Polynomial.notMem_support_iff.mp h0, sub_zero]
      rw [hsub]
      apply hasValGt_sum; intro d hd
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      have hd_supp : d ∈ (asReduce p (T.map (algebraMap L E))).support := (Finset.mem_erase.mp hd).2
      have hprim : ¬ p ∣ d := fun hdvd =>
        (Polynomial.mem_support_iff.mp hd_supp) (asReduce_coeff_dvd p _ hd0 hdvd)
      have hpow := hasValGt_pow vE hy_in (Nat.pos_of_ne_zero hd0)
      have hm := hasValGt_mul_of_ge_gt vE (hT_col_E d (Nat.pos_of_ne_zero hd0) hprim) hpow
      simpa using hm
    have h3 : (asReduce p (T.map (algebraMap L E))).eval 0 = (T.map (algebraMap L E)).eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, asReduce_coeff_zero]
    rw [h3] at h2
    exact asEq_trans p h1 (hHensel_E _ ((val_lt_one_iff_hasValGt_zero vE _).mpr h2))
  have hT_ev0_E : (T.map (algebraMap L E)).eval 0 = algebraMap L E (locEvalHom x₀ hx₀ F) := by
    rw [← hT_ev0, ← map_zero (algebraMap L E), Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hFy_T : ASEq p (locEvalHomE (E := E) (algebraMap L E x₀ + h_y)
      (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
        (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + h_y) (by simpa [poleRadius, r0] using hy_in)).1
      (locMapExt (E := E) F)) ((T.map (algebraMap L E)).eval h_y) :=
    hHensel_E _ ((val_lt_one_iff_hasValGt_zero vE _).mpr (happrox_E h_y hy_in))
  have hy_eq : algebraMap L E x₀ + h_y = y := by dsimp only [h_y]; ring
  have hcongr : ∀ (y₁ y₂ : E) (h1 : (G.map (algebraMap L E)).eval y₁ ≠ 0) (h2 : (G.map (algebraMap L E)).eval y₂ ≠ 0),
      y₁ = y₂ → locEvalHomE (E := E) y₁ h1 (locMapExt (E := E) F) = locEvalHomE (E := E) y₂ h2 (locMapExt (E := E) F) := by
    rintro y₁ _ h1 h2 rfl; rfl
  rw [hcongr _ _ _ hy_ne hy_eq] at hFy_T
  rw [hT_ev0_E] at hT_y_eq
  exact asEq_trans p hFy_T hT_y_eq

private lemma mvLaurent_coeff_sum {k : ℕ} {R : Type*} [Field R] {ι : Type*}
    (s : Finset ι) (f : ι → MvLaurent k R) (q : Fin k → ℤ) :
    (∑ i ∈ s, f i).coeff q = ∑ i ∈ s, (f i).coeff q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

/-- **THEOREM 4B (Open-Annulus Constant-Offset Theorem for General 1-Variable Rational $W_1$):**
Fix ANY `F : Localization.Away G`, ANY root index `j₀ : Fin r`, and ANY subset `P_in : Finset (Fin r)`
with `j₀ ∈ P_in`. There exists a **SINGLE FIXED CONSTANT `C_ann : E`** (completely independent of `x₀`!)
such that for EVERY `x₀ ∈ L` with `G.eval x₀ ≠ 0` lying in the open annulus `(j₀, P_in)`:
- `addVal vE (ι x₀ - α j₀) = poleRadius vE hr α x₀`,
- `∀ j ∈ P_in, HasValGt vE (α j - α j₀) (addVal vE (ι x₀ - α j₀))`,
- `∀ j ∉ P_in, addVal vE (α j - α j₀) < addVal vE (ι x₀ - α j₀)`,
whenever `F` is `W_1`-collapsed on `B°(x₀, poleRadius) ∩ L`, we have:
$$\exists o \in E,\quad \text{HasValGe } v_E\; o\; 0 \;\land\; \text{ASEq } p\; (\iota (F(x_0)) - C_{\mathrm{ann}})\; o!!$$ -/
theorem rat1_annulus_collapsed_offset_W1 [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    {r : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Localization.Away G) (j₀ : Fin r) (P_in : Finset (Fin r)) (hj₀_in : j₀ ∈ P_in) :
    ∃ C_ann : E, ∀ (x₀ : L) (hx₀ : G.eval x₀ ≠ 0),
      addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ →
      (∀ j ∈ P_in, HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀))) →
      (∀ j : Fin r, j ∉ P_in → addVal vE (α j - α j₀) < addVal vE (algebraMap L E x₀ - α j₀)) →
      (∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
        ASEq p (locEvalHom x (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1 F)
               (locEvalHom x₀ hx₀ F)) →
      ∃ o : E, HasValGe vE o 0 ∧ ASEq p (algebraMap L E (locEvalHom x₀ hx₀ F) - C_ann) o := by
  classical
  -- Step 1: Decompose `F` into partial fractions over `E` using `exists_partial_fraction_of_splits`!
  obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hF_eq⟩ := IsLocalization.surj (Submonoid.powers G) F
  have hGk_split : (G.map (algebraMap L E)) ^ k =
      Polynomial.C (aG ^ k) * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ (k * e j) := by
    rw [hG_split, mul_pow, ← map_pow, ← Finset.prod_pow]
    congr 1; apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, mul_comm]
  obtain ⟨P, Q, hQ0, hPF⟩ := exists_partial_fraction_of_splits r α hα_inj (fun j => k * e j)
    (aG ^ k) (pow_ne_zero k haG) (f.map (algebraMap L E))
  have hFE_pf : ∀ (y : E) (hy : (G.map (algebraMap L E)).eval y ≠ 0),
      locEvalHomE (E := E) y hy (locMapExt (E := E) F) =
        P.eval y + ∑ j : Fin r, (Q j).eval (y - α j)⁻¹ := by
    intro y hy
    have hy_ne_α : ∀ j : Fin r, y ≠ α j := fun j heq => by
      subst heq; apply hy; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (α j) = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        exact zero_pow (Nat.ne_of_gt (he_pos j))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    rw [← hPF y hy_ne_α]
    have hGk_eval : ((G.map (algebraMap L E)).eval y) ^ k =
        aG ^ k * ∏ j : Fin r, (y - α j) ^ (k * e j) := by
      have h := congrArg (Polynomial.eval y) hGk_split
      simpa [Polynomial.eval_pow, Polynomial.eval_prod] using h
    rw [← hGk_eval, eq_div_iff (pow_ne_zero k hy)]
    have h1 := congrArg (fun z => locEvalHomE (E := E) y hy (locMapExt (E := E) z)) hF_eq
    rw [map_mul, map_mul] at h1
    have hlift : ∀ H : Polynomial L,
        locEvalHomE (E := E) y hy (locMapExt (E := E) (algebraMap (Polynomial L) (Localization.Away G) H)) =
        (H.map (algebraMap L E)).eval y := fun H => by
      dsimp only [locEvalHomE, locMapExt]
      rw [IsLocalization.Away.lift_eq]; simp only [RingHom.comp_apply]
      rw [IsLocalization.Away.lift_eq]; rfl
    rw [hlift, hlift] at h1
    simpa [Polynomial.map_pow, Polynomial.eval_pow] using h1
  -- Step 2: Define the `x₀`-INDEPENDENT constant `C_ann := P.eval (α j₀) + ∑ j ∉ P_in, (Q j).eval (α j₀ - α j)⁻¹`!
  let C_ann : E := P.eval (α j₀) + ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), (Q j).eval (α j₀ - α j)⁻¹
  refine ⟨C_ann, fun x₀ hx₀ hrad_eq hPin hPout hcol_L => ?_⟩
  -- Lift collapse from `L` to ALL of `B°(ι x₀, ρ) ⊆ E`!
  have hcol_E := rat1_collapsed_L_imp_collapsed_E v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_L
    hr haG he_pos hG_split F hx₀ hcol_L
  let t₀ : E := algebraMap L E x₀ - α j₀
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0; apply hx₀
    have h0' : algebraMap L E x₀ - α j₀ = 0 := h0
    have hGE : (G.map (algebraMap L E)).eval (algebraMap L E x₀) = 0 := by
      rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α j₀)) ^ e j₀).eval (algebraMap L E x₀) = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0']
        exact zero_pow (Nat.ne_of_gt (he_pos j₀))
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hterm, mul_zero]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hGE
    exact (algebraMap L E).injective (by simpa using hGE)
  let ρ : ℝ := addVal vE t₀
  have hNontriv_E : ∃ π : E, π ≠ 0 ∧ vE π < 1 := by
    obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
    exact ⟨algebraMap L E π, fun h => hπ_ne ((algebraMap L E).injective (by simpa using h)), by rwa [hv_ext]⟩
  -- Step 3: Build a 1-variable Laurent polynomial `L_M : MvLaurent 1 E` in `T = y - α j₀` with
  --   (a) `L_M.coeff 0 = C_ann` (EXACT!)
  --   (b) `∀ y ∈ B°(ι x₀, ρ) ⊆ E, HasValGt vE (locEvalHomE y (locMapExt F) - mvLaurentEval (fun _ => y - α j₀) L_M) 0`!
  -- For each `j ∈ P_in`, `w_j := (α j - α j₀) / T` has `HasValGt vE w_j δ_in` (`δ_in > 0` for fixed `x₀`)!
  -- For each `j ∉ P_in`, `u_j := T / (α j₀ - α j)` has `HasValGt vE u_j δ_out` (`δ_out > 0` for fixed `x₀`)!
  -- So choosing ONE `M ≥ 1` large enough gives the geometric-series Laurent polynomial `L_M`!
  let δCands : Finset ℝ :=
    insert 1 ((P_in.filter (fun j => α j - α j₀ ≠ 0)).image (fun j => addVal vE (α j - α j₀) - ρ) ∪
      (Finset.univ.filter (fun j => j ∉ P_in)).image (fun j => ρ - addVal vE (α j - α j₀)))
  let δ : ℝ := δCands.min' ⟨1, Finset.mem_insert_self 1 _⟩
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ δCands := Finset.min'_mem δCands ⟨1, Finset.mem_insert_self 1 _⟩
    rcases Finset.mem_insert.mp hmem with h1 | hz'
    · rw [h1]; exact one_pos
    · rcases Finset.mem_union.mp hz' with hz1 | hz2
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hz1
        have hne : α j - α j₀ ≠ 0 := (Finset.mem_filter.mp hj).2
        have hgt := (hPin j (Finset.mem_filter.mp hj).1).resolve_left hne
        linarith
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hz2
        have hlt := hPout j (Finset.mem_filter.mp hj).2
        linarith
  -- Construct `invIn_M j : MvLaurent 1 E := ∑_{s < M} single (- (s + 1)) ((α j - α j₀)^s)` (purely negative powers!)
  -- and `invOut_M j : MvLaurent 1 E := ∑_{s < M} single s ((-1)^s * (α j₀ - α j)^{-(s+1)})` (non-negative powers, coeff 0 = (α j₀ - α j)⁻¹!)
  -- For each `j ∈ P_in`: `(Q j).aeval (invIn_M j)` has coeff `0` equal to `(Q j).coeff 0 = 0`!
  -- For each `j ∉ P_in`: `(Q j).aeval (invOut_M j)` has coeff `0` equal to `(Q j).eval (α j₀ - α j)⁻¹`!
  -- And `polyToLaurent1 (shiftPoly P (α j₀))` has coeff `0` equal to `P.eval (α j₀)`!
  -- So for EVERY `M ≥ 1`, `L_M.coeff 0 = C_ann`!
  let invIn : ℕ → Fin r → MvLaurent 1 E := fun M j =>
    ∑ s ∈ Finset.range M, AddMonoidAlgebra.single (fun _ : Fin 1 => -((s + 1 : ℕ) : ℤ)) ((α j - α j₀) ^ s)
  let invOut : ℕ → Fin r → MvLaurent 1 E := fun M j =>
    ∑ s ∈ Finset.range M, AddMonoidAlgebra.single (fun _ : Fin 1 => (s : ℤ)) ((-1 : E) ^ s * ((α j₀ - α j) ^ (s + 1))⁻¹)
  let L_of : ℕ → MvLaurent 1 E := fun M =>
    polyToLaurent1 (shiftPoly P (α j₀)) +
    ∑ j ∈ P_in, Polynomial.aeval (invIn M j) (Q j) +
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), Polynomial.aeval (invOut M j) (Q j)
  -- Helper: `(invIn M j)` has ONLY strictly negative exponents, so `(invIn M j)^d` (`d ≥ 1`) has coeff `0 = 0`!
  have hinvIn_neg : ∀ (M : ℕ) (j : Fin r) (d : ℕ), 1 ≤ d →
      ∀ q : Fin 1 → ℤ, ((invIn M j) ^ d).coeff q ≠ 0 → q 0 < 0 := by
    intro M j d hd
    have h1 : ∀ q : Fin 1 → ℤ, (invIn M j).coeff q ≠ 0 → q 0 < 0 := by
      intro q hq; dsimp only [invIn] at hq
      rw [mvLaurent_coeff_sum] at hq
      have hex : ∃ s ∈ Finset.range M, (AddMonoidAlgebra.single (fun _ : Fin 1 => -((s + 1 : ℕ) : ℤ)) ((α j - α j₀) ^ s)).coeff q ≠ 0 := by
        by_contra hall; push Not at hall; exact hq (Finset.sum_eq_zero hall)
      obtain ⟨s, _, hs⟩ := hex
      rw [AddMonoidAlgebra.coeff_single] at hs
      have hq_eq : q = (fun _ : Fin 1 => -((s + 1 : ℕ) : ℤ)) := by
        by_contra hne; exact hs (Finsupp.single_eq_of_ne hne)
      rw [hq_eq]; simp; omega
    induction d with
    | zero => omega
    | succ d ih =>
      cases d with
      | zero => simpa using h1
      | succ d =>
        intro q hq; rw [pow_succ, AddMonoidAlgebra.coeff_mul] at hq
        unfold Finsupp.sum at hq
        have hex : ∃ a₁ ∈ ((invIn M j) ^ (d + 1)).coeff.support,
            ∃ a₂ ∈ (invIn M j).coeff.support, a₁ + a₂ = q := by
          by_contra hall; push Not at hall
          apply hq; apply Finset.sum_eq_zero; intro a₁ ha₁
          apply Finset.sum_eq_zero; intro a₂ ha₂
          have hne : a₁ + a₂ ≠ q := fun heq => hall a₁ ha₁ a₂ ha₂ heq
          simp [hne]
        obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hex
        have hlt1 := ih (Nat.succ_pos d) a₁ (Finsupp.mem_support_iff.mp ha₁)
        have hlt2 := h1 a₂ (Finsupp.mem_support_iff.mp ha₂)
        change a₁ 0 + a₂ 0 < 0; omega
  -- Helper: `(invOut M j)` has ONLY non-negative exponents and coeff `0` equal to `(α j₀ - α j)⁻¹` (when `1 ≤ M`)!
  have hinvOut_nonneg : ∀ (M : ℕ) (hM : 1 ≤ M) (j : Fin r) (d : ℕ),
      (∀ q : Fin 1 → ℤ, ((invOut M j) ^ d).coeff q ≠ 0 → 0 ≤ q 0) ∧
      ((invOut M j) ^ d).coeff 0 = ((α j₀ - α j)⁻¹) ^ d := by
    intro M hM j d
    have h1_nn : ∀ q : Fin 1 → ℤ, (invOut M j).coeff q ≠ 0 → 0 ≤ q 0 := by
      intro q hq; dsimp only [invOut] at hq
      rw [mvLaurent_coeff_sum] at hq
      have hex : ∃ s ∈ Finset.range M, (AddMonoidAlgebra.single (fun _ : Fin 1 => (s : ℤ))
          ((-1 : E) ^ s * ((α j₀ - α j) ^ (s + 1))⁻¹)).coeff q ≠ 0 := by
        by_contra hall; push Not at hall; exact hq (Finset.sum_eq_zero hall)
      obtain ⟨s, _, hs⟩ := hex
      rw [AddMonoidAlgebra.coeff_single] at hs
      have hq_eq : q = (fun _ : Fin 1 => (s : ℤ)) := by
        by_contra hne; exact hs (Finsupp.single_eq_of_ne hne)
      rw [hq_eq]; simp
    have h1_c0 : (invOut M j).coeff 0 = (α j₀ - α j)⁻¹ := by
      dsimp only [invOut]
      rw [mvLaurent_coeff_sum, Finset.sum_eq_single 0]
      · have h0fun : (fun _ : Fin 1 => ((0 : ℕ) : ℤ)) = (0 : Fin 1 → ℤ) := by ext; simp
        rw [h0fun, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; simp
      · intro s _ hs0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
        intro heq; have h0 := congrFun heq 0; simp at h0; exact hs0 (Int.natCast_eq_zero.mp h0.symm)
      · intro h; exact (h (Finset.mem_range.mpr hM)).elim
    induction d with
    | zero =>
      refine ⟨fun q hq => ?_, by rw [pow_zero, pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]⟩
      rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hq
      have hq0 : q = 0 := by by_contra hne; exact hq (Finsupp.single_eq_of_ne hne)
      subst hq0; simp
    | succ d ih =>
      refine ⟨fun q hq => ?_, ?_⟩
      · rw [pow_succ, AddMonoidAlgebra.coeff_mul] at hq; unfold Finsupp.sum at hq
        have hex : ∃ a₁ ∈ ((invOut M j) ^ d).coeff.support, ∃ a₂ ∈ (invOut M j).coeff.support, a₁ + a₂ = q := by
          by_contra hall; push Not at hall; apply hq
          apply Finset.sum_eq_zero; intro a₁ ha₁; apply Finset.sum_eq_zero; intro a₂ ha₂
          simp [show a₁ + a₂ ≠ q from fun heq => hall a₁ ha₁ a₂ ha₂ heq]
        obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hex
        have hnn1 := ih.1 a₁ (Finsupp.mem_support_iff.mp ha₁)
        have hnn2 := h1_nn a₂ (Finsupp.mem_support_iff.mp ha₂)
        change 0 ≤ a₁ 0 + a₂ 0; omega
      · rw [pow_succ, pow_succ, ← ih.2, ← h1_c0, AddMonoidAlgebra.coeff_mul]
        unfold Finsupp.sum
        by_cases h01 : (0 : Fin 1 → ℤ) ∈ ((invOut M j) ^ d).coeff.support
        · rw [Finset.sum_eq_single 0]
          · dsimp only
            by_cases h02 : (0 : Fin 1 → ℤ) ∈ (invOut M j).coeff.support
            · rw [Finset.sum_eq_single 0]
              · simp
              · intro a₂ _ ha₂; simp [ha₂]
              · intro h; exact (h h02).elim
            · rw [Finsupp.notMem_support_iff.mp h02, mul_zero]
              apply Finset.sum_eq_zero; intro a₂ ha₂
              have hne : a₂ ≠ 0 := fun h => h02 (h ▸ ha₂)
              simp [hne]
          · intro a₁ ha₁ ha10
            apply Finset.sum_eq_zero; intro a₂ ha₂
            have hnn1 := ih.1 a₁ (Finsupp.mem_support_iff.mp ha₁)
            have hnn2 := h1_nn a₂ (Finsupp.mem_support_iff.mp ha₂)
            have hpos1 : 0 < a₁ 0 := by
              by_contra hle; apply ha10; ext s; rw [Subsingleton.elim s 0]; change a₁ 0 = 0; omega
            have hsum_ne : a₁ + a₂ ≠ 0 := fun heq => by
              have := congrFun heq 0; change a₁ 0 + a₂ 0 = 0 at this; omega
            simp [hsum_ne]
          · intro h; exact (h h01).elim
        · rw [Finsupp.notMem_support_iff.mp h01, zero_mul]
          apply Finset.sum_eq_zero; intro a₁ ha₁
          apply Finset.sum_eq_zero; intro a₂ ha₂
          have ha10 : a₁ ≠ 0 := fun h => h01 (h ▸ ha₁)
          have hnn1 := ih.1 a₁ (Finsupp.mem_support_iff.mp ha₁)
          have hnn2 := h1_nn a₂ (Finsupp.mem_support_iff.mp ha₂)
          have hpos1 : 0 < a₁ 0 := by
            by_contra hle; apply ha10; ext s; rw [Subsingleton.elim s 0]; change a₁ 0 = 0; omega
          have hsum_ne : a₁ + a₂ ≠ 0 := fun heq => by
            have := congrFun heq 0; change a₁ 0 + a₂ 0 = 0 at this; omega
          simp [hsum_ne]
  -- Exact constant term `(L_of M).coeff 0 = C_ann` for EVERY `M ≥ 1`!
  have hL_coeff0 : ∀ M : ℕ, 1 ≤ M → (L_of M).coeff 0 = C_ann := by
    intro M hM
    dsimp only [L_of, C_ann]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hP0 : (polyToLaurent1 (shiftPoly P (α j₀))).coeff 0 = P.eval (α j₀) := by
      dsimp only [polyToLaurent1, Polynomial.sum]
      rw [mvLaurent_coeff_sum]
      have hsh0 : (shiftPoly P (α j₀)).coeff 0 = P.eval (α j₀) := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; dsimp only [shiftPoly]; rw [Polynomial.eval_comp]; simp
      by_cases h0 : 0 ∈ (shiftPoly P (α j₀)).support
      · rw [Finset.sum_eq_single 0]
        · have h0fun : (fun _ : Fin 1 => ((0 : ℕ) : ℤ)) = (0 : Fin 1 → ℤ) := by ext; simp
          rw [h0fun, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, hsh0]
        · intro d _ hd0; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
          intro heq; have h0' := congrFun heq 0; simp at h0'; exact hd0 (Int.natCast_eq_zero.mp h0'.symm)
        · intro h; exact (h h0).elim
      · rw [← hsh0, Polynomial.notMem_support_iff.mp h0]
        apply Finset.sum_eq_zero; intro d hd
        have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
        intro heq; have h0' := congrFun heq 0; simp at h0'; exact hd0 (Int.natCast_eq_zero.mp h0'.symm)
    have hIn0 : (∑ j ∈ P_in, Polynomial.aeval (invIn M j) (Q j)).coeff 0 = 0 := by
      rw [mvLaurent_coeff_sum]; apply Finset.sum_eq_zero; intro j _
      rw [(Q j).as_sum_support, map_sum, mvLaurent_coeff_sum]
      apply Finset.sum_eq_zero; intro d hd
      have hd0 : 1 ≤ d := by
        by_contra hlt; have : d = 0 := by omega
        subst this; exact (Polynomial.mem_support_iff.mp hd) (hQ0 j)
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      have h0 : ((invIn M j) ^ d).coeff 0 = 0 := by
        by_contra hne; have := hinvIn_neg M j d hd0 0 hne; simp at this
      rw [h0, mul_zero]
    have hOut0 : (∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), Polynomial.aeval (invOut M j) (Q j)).coeff 0 =
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), (Q j).eval (α j₀ - α j)⁻¹ := by
      rw [mvLaurent_coeff_sum]; apply Finset.sum_congr rfl; intro j _
      conv_rhs => rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      conv_lhs => rw [(Q j).as_sum_support, map_sum, mvLaurent_coeff_sum]
      apply Finset.sum_congr rfl; intro d _
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, (hinvOut_nonneg M hM j d).2]
    rw [hP0, hIn0, hOut0, add_zero]
  -- Step 4: Choose ONE `M ≥ 1` large enough so that on ALL of `B°(ι x₀, ρ) ⊆ E`,
  -- `HasValGt vE (locEvalHomE y (locMapExt F) - mvLaurentEval (fun _ => y - α j₀) (L_of M)) 0`!
  -- Each `(Q j)` is continuous at `(y - α j)⁻¹` on the bounded-valuation annulus shell `addVal vE (y - α j₀) = ρ`!
  have hex_M : ∃ M : ℕ, 1 ≤ M ∧
      ∀ (y : E) (hy : HasValGt vE (y - algebraMap L E x₀) ρ)
        (hy_ne : (G.map (algebraMap L E)).eval y ≠ 0),
        HasValGt vE (locEvalHomE (E := E) y hy_ne (locMapExt (E := E) F) -
                     mvLaurentEval (fun _ : Fin 1 => y - α j₀) (L_of M)) 0 := by
    -- Uniform bound `B_q` on the derivatives/differences of `Q j` at valuation `≥ -max(|ρ|, |addVal (α j₀ - α j)|)`!
    -- For ANY polynomial `Q : Polynomial E` and ANY `B ≥ 0`:
    -- if `HasValGe vE a (-B)` and `HasValGe vE b (-B)` and `HasValGt vE (a - b) M_Q`, then `HasValGt vE (Q.eval a - Q.eval b) 0`!
    have hQ_unif : ∀ (Q_p : Polynomial E) (B : ℝ), 0 ≤ B →
        ∃ M_Q : ℝ, 0 ≤ M_Q ∧ ∀ a b : E, HasValGe vE a (-B) → HasValGe vE b (-B) →
          HasValGt vE (a - b) M_Q → HasValGt vE (Q_p.eval a - Q_p.eval b) 0 := by
      intro Q_p B hB
      let Sc : Finset ℝ := insert 0 (Q_p.support.image fun d => |addVal vE (Q_p.coeff d)| + (d : ℝ) * B)
      let M_Q : ℝ := Sc.max' ⟨0, Finset.mem_insert_self 0 _⟩
      refine ⟨M_Q, Finset.le_max' Sc 0 (Finset.mem_insert_self 0 _), fun a b ha hb hab => ?_⟩
      rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
        ← Finset.sum_sub_distrib]
      apply hasValGt_sum; intro d hd
      rw [← mul_sub]
      have hpow_diff : ∀ m : ℕ, HasValGt vE (a ^ m - b ^ m) (M_Q - (m : ℝ) * B) := by
        intro m; induction m with
        | zero => simp [hasValGt_zero]
        | succ m ihm =>
          have hrew : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
          rw [hrew]
          have ha_m : HasValGe vE (a ^ m) (-((m : ℝ) * B)) := by simpa [mul_neg] using CoupledAS.hasValGe_pow vE ha m
          apply hasValGt_add vE
          · exact hasValGt_mono vE (by push_cast; nlinarith) (hasValGt_mul_of_gt_ge vE hab ha_m)
          · exact hasValGt_mono vE (by push_cast; linarith) (hasValGt_mul_of_ge_gt vE hb ihm)
      have hcoeff_ge : HasValGe vE (Q_p.coeff d) (-|addVal vE (Q_p.coeff d)|) := by
        by_cases hc0 : Q_p.coeff d = 0
        · exact Or.inl hc0
        · exact Or.inr (neg_abs_le _)
      have hmem : |addVal vE (Q_p.coeff d)| + (d : ℝ) * B ∈ Sc :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
      have hle : |addVal vE (Q_p.coeff d)| + (d : ℝ) * B ≤ M_Q := Finset.le_max' Sc _ hmem
      exact hasValGt_mono vE (by linarith) (hasValGt_mul_of_ge_gt vE hcoeff_ge (hpow_diff d))
    let S_inv : Finset ℝ := insert 0 (Finset.univ.image fun j : Fin r => max |ρ| |addVal vE (α j - α j₀)|)
    let B_inv : ℝ := S_inv.max' ⟨0, Finset.mem_insert_self 0 _⟩
    have hB_inv_nn : 0 ≤ B_inv := Finset.le_max' S_inv 0 (Finset.mem_insert_self 0 _)
    choose MQ_of hMQ_nn hMQ_spec using fun j : Fin r => hQ_unif (Q j) B_inv hB_inv_nn
    let M_max : ℝ := (insert 0 (Finset.univ.image MQ_of)).max' ⟨0, Finset.mem_insert_self 0 _⟩
    obtain ⟨M0, hM0⟩ := exists_nat_gt ((M_max + B_inv) / δ)
    let M : ℕ := max 1 M0
    have hM1 : 1 ≤ M := le_max_left 1 M0
    have hMδ : M_max + B_inv < (M : ℝ) * δ := by
      have h1 : M_max + B_inv < (M0 : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM0
      have h2 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 M0
      nlinarith
    refine ⟨M, hM1, fun y hy hy_ne => ?_⟩
    -- Compute `y - α j₀ = t₀ + (y - ι x₀)`, so `y - α j₀ ≠ 0` and `addVal vE (y - α j₀) = ρ`!
    have hy_t_rew : y - α j₀ = t₀ + (y - algebraMap L E x₀) := by dsimp only [t₀]; ring
    have ⟨hyt_ne, hyt_val⟩ := addVal_add_eq_of_hasValGt vE ht₀_ne hy
    rw [← hy_t_rew] at hyt_ne hyt_val
    -- Evaluate `L_of M` at `y - α j₀`!
    have hL_ev : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (L_of M) =
        P.eval y +
        ∑ j ∈ P_in, (Q j).eval (mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j)) +
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), (Q j).eval (mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j)) := by
      dsimp only [L_of]
      rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_polyToLaurent1, mvLaurentEval_sum, mvLaurentEval_sum]
      have hP_ev : (shiftPoly P (α j₀)).eval (y - α j₀) = P.eval y := by
        dsimp only [shiftPoly]; rw [Polynomial.eval_comp]; simp
      have haeval_ev : ∀ (H : MvLaurent 1 E) (Qp : Polynomial E),
          mvLaurentEval (fun _ : Fin 1 => y - α j₀) (Polynomial.aeval H Qp) =
          Qp.eval (mvLaurentEval (fun _ : Fin 1 => y - α j₀) H) := fun H Qp => by
        have hhom : mvLaurentEvalHom (fun _ : Fin 1 => y - α j₀) (fun _ => hyt_ne) (Polynomial.aeval H Qp) =
            Qp.eval (mvLaurentEvalHom (fun _ : Fin 1 => y - α j₀) (fun _ => hyt_ne) H) := by
          induction Qp using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
          | monomial d a =>
            rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow]
            congr 1; change mvLaurentEval _ (AddMonoidAlgebra.single 0 a) = a; rw [mvLaurentEval_single]; simp
        exact hhom
      rw [hP_ev]
      congr 1; congr 1
      · apply Finset.sum_congr rfl; intro j _; exact haeval_ev _ _
      · apply Finset.sum_congr rfl; intro j _; exact haeval_ev _ _
    rw [hFE_pf y hy_ne, hL_ev]
    have hsplit : (P.eval y + ∑ j : Fin r, (Q j).eval (y - α j)⁻¹) -
        (P.eval y + ∑ j ∈ P_in, (Q j).eval (mvLaurentEval (fun _ => y - α j₀) (invIn M j)) +
         ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), (Q j).eval (mvLaurentEval (fun _ => y - α j₀) (invOut M j))) =
        (∑ j ∈ P_in, ((Q j).eval (y - α j)⁻¹ - (Q j).eval (mvLaurentEval (fun _ => y - α j₀) (invIn M j)))) +
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in),
          ((Q j).eval (y - α j)⁻¹ - (Q j).eval (mvLaurentEval (fun _ => y - α j₀) (invOut M j)))) := by
      have hpart : ∑ j : Fin r, (Q j).eval (y - α j)⁻¹ =
          (∑ j ∈ P_in, (Q j).eval (y - α j)⁻¹) +
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), (Q j).eval (y - α j)⁻¹ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ P_in)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp
      rw [hpart, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    apply hasValGt_add vE
    · apply hasValGt_sum; intro j hj
      have hMQ_le : MQ_of j ≤ M_max := Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      have hB_ρ : |ρ| ≤ B_inv := le_trans (le_max_left |ρ| |addVal vE (α j - α j₀)|)
        (Finset.le_max' S_inv _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
      -- `y - α j = (y - α j₀) - (α j - α j₀)`, with `HasValGt vE (α j - α j₀) ρ`!
      have hyj_rew : y - α j = (y - α j₀) + (-(α j - α j₀)) := by ring
      have ⟨hyj_ne, hyj_val⟩ := addVal_add_eq_of_hasValGt vE hyt_ne (y := -(α j - α j₀))
        (by rw [hyt_val]; exact hasValGt_neg vE (hPin j hj))
      rw [← hyj_rew] at hyj_ne hyj_val
      have hρ_def : addVal vE t₀ = ρ := rfl
      have hinv_y_ge : HasValGe vE (y - α j)⁻¹ (-B_inv) := by
        right; rw [CoupledAS.addVal_inv vE hyj_ne, hyj_val, hyt_val, hρ_def]; linarith [le_abs_self ρ]
      let w_j : E := (α j - α j₀) / (y - α j₀)
      have hw_ge : HasValGe vE w_j δ := by
        dsimp only [w_j]
        by_cases h0 : α j - α j₀ = 0
        · rw [h0, zero_div]; exact Or.inl rfl
        · right
          rw [div_eq_mul_inv, addVal_mul vE h0 (inv_ne_zero hyt_ne), CoupledAS.addVal_inv vE hyt_ne, hyt_val, hρ_def]
          have hmem : addVal vE (α j - α j₀) - ρ ∈ δCands :=
            Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h0⟩, rfl⟩))
          have hle : δ ≤ addVal vE (α j - α j₀) - ρ := Finset.min'_le δCands _ hmem
          linarith
      have hinvIn_ev : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j) =
          (y - α j₀)⁻¹ * ∑ s ∈ Finset.range M, w_j ^ s := by
        dsimp only [invIn]; rw [mvLaurentEval_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [mvLaurentEval_single]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
          zpow_neg, zpow_natCast, div_pow, w_j]
        rw [pow_succ', mul_inv]; ring
      have hdiff_eq : (y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j) =
          (y - α j)⁻¹ * w_j ^ M := by
        rw [hinvIn_ev]
        have hgeom : (∑ s ∈ Finset.range M, w_j ^ s) * (1 - w_j) = 1 - w_j ^ M := geom_sum_mul_neg w_j M
        have h1w : 1 - w_j = (y - α j) / (y - α j₀) := by dsimp only [w_j]; field_simp [hyt_ne]; ring
        have h1w_ne : 1 - w_j ≠ 0 := by rw [h1w]; exact div_ne_zero hyj_ne hyt_ne
        have hsum_eq : ∑ s ∈ Finset.range M, w_j ^ s = (1 - w_j ^ M) / (1 - w_j) :=
          eq_div_of_mul_eq h1w_ne hgeom
        rw [hsum_eq, h1w]; field_simp [hyj_ne, hyt_ne]; ring
      have hdiff_gt : HasValGt vE ((y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j)) (MQ_of j) := by
        rw [hdiff_eq]
        have hm := CoupledAS.hasValGe_mul vE hinv_y_ge (CoupledAS.hasValGe_pow vE hw_ge M)
        rcases hm with h0 | hval
        · exact Or.inl h0
        · right; linarith
      have hinvIn_ge : HasValGe vE (mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j)) (-B_inv) := by
        have hrew : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j) =
            (y - α j)⁻¹ - ((y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j)) := by ring
        rw [hrew]
        exact CoupledAS.hasValGe_sub vE hinv_y_ge
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith [hMQ_nn j]) hdiff_gt))
      exact hMQ_spec j _ _ hinv_y_ge hinvIn_ge hdiff_gt
    · apply hasValGt_sum; intro j hj
      have hj_not : j ∉ P_in := (Finset.mem_filter.mp hj).2
      have hMQ_le : MQ_of j ≤ M_max := Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      have hB_j : |addVal vE (α j - α j₀)| ≤ B_inv := le_trans (le_max_right |ρ| |addVal vE (α j - α j₀)|)
        (Finset.le_max' S_inv _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
      have hdiff_ne : α j₀ - α j ≠ 0 := by
        intro h0; have hjeq : α j = α j₀ := (sub_eq_zero.mp h0).symm
        exact hj_not (hα_inj hjeq ▸ hj₀_in)
      have hdiff_val : addVal vE (α j₀ - α j) = addVal vE (α j - α j₀) := by
        have hrew : α j₀ - α j = -(α j - α j₀) := by ring
        rw [hrew, CoupledAS.addVal_neg]
      have hyj_rew : y - α j = (α j₀ - α j) + (y - α j₀) := by ring
      have ⟨hyj_ne, hyj_val⟩ := addVal_add_eq_of_hasValGt vE hdiff_ne (y := y - α j₀)
        (Or.inr (by rw [hyt_val, hdiff_val]; exact hPout j hj_not))
      rw [← hyj_rew] at hyj_ne hyj_val
      have hinv_y_ge : HasValGe vE (y - α j)⁻¹ (-B_inv) := by
        right; rw [CoupledAS.addVal_inv vE hyj_ne, hyj_val, hdiff_val]
        linarith [le_abs_self (addVal vE (α j - α j₀))]
      let u_j : E := -(y - α j₀) / (α j₀ - α j)
      have hρ_def : addVal vE t₀ = ρ := rfl
      have hu_ge : HasValGe vE u_j δ := by
        dsimp only [u_j]; right
        rw [div_eq_mul_inv, addVal_mul vE (neg_ne_zero.mpr hyt_ne) (inv_ne_zero hdiff_ne),
          CoupledAS.addVal_neg, CoupledAS.addVal_inv vE hdiff_ne, hyt_val, hdiff_val, hρ_def]
        have hmem : ρ - addVal vE (α j - α j₀) ∈ δCands :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
        have hle : δ ≤ ρ - addVal vE (α j - α j₀) := Finset.min'_le δCands _ hmem
        linarith
      have hinvOut_ev : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j) =
          (α j₀ - α j)⁻¹ * ∑ s ∈ Finset.range M, u_j ^ s := by
        dsimp only [invOut]; rw [mvLaurentEval_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [mvLaurentEval_single]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
          zpow_natCast, u_j]
        have hneg : (-(y - α j₀)) ^ s = (-1 : E) ^ s * (y - α j₀) ^ s := by rw [neg_eq_neg_one_mul, mul_pow]
        rw [div_pow, hneg, pow_succ', mul_inv]; ring
      have hdiff_eq : (y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j) =
          (y - α j)⁻¹ * u_j ^ M := by
        rw [hinvOut_ev]
        have hgeom : (∑ s ∈ Finset.range M, u_j ^ s) * (1 - u_j) = 1 - u_j ^ M := geom_sum_mul_neg u_j M
        have h1u : 1 - u_j = (y - α j) / (α j₀ - α j) := by dsimp only [u_j]; field_simp [hdiff_ne]; ring
        have h1u_ne : 1 - u_j ≠ 0 := by rw [h1u]; exact div_ne_zero hyj_ne hdiff_ne
        have hsum_eq : ∑ s ∈ Finset.range M, u_j ^ s = (1 - u_j ^ M) / (1 - u_j) :=
          eq_div_of_mul_eq h1u_ne hgeom
        rw [hsum_eq, h1u]; field_simp [hyj_ne, hdiff_ne]; ring
      have hdiff_gt : HasValGt vE ((y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j)) (MQ_of j) := by
        rw [hdiff_eq]
        have hm := CoupledAS.hasValGe_mul vE hinv_y_ge (CoupledAS.hasValGe_pow vE hu_ge M)
        rcases hm with h0 | hval
        · exact Or.inl h0
        · right; linarith
      have hinvOut_ge : HasValGe vE (mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j)) (-B_inv) := by
        have hrew : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j) =
            (y - α j)⁻¹ - ((y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j)) := by ring
        rw [hrew]
        exact CoupledAS.hasValGe_sub vE hinv_y_ge
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith [hMQ_nn j]) hdiff_gt))
      exact hMQ_spec j _ _ hinv_y_ge hinvOut_ge hdiff_gt
  obtain ⟨M, hM1, hM_spec⟩ := hex_M
  -- Step 5: Show `IsMvLaurentCollapsedAt vE p (L_of M) (fun _ => ρ)` using `exact_mvLaurent_shell_W1_image` over `E`!
  have hLM_col : IsMvLaurentCollapsedAt vE p (L_of M) (fun _ => ρ) := by
    by_contra hnc
    obtain ⟨α₀E, hα₀E⟩ := hNotTriv_E
    have h1row := (exact_mvLaurent_shell_W1_image vE p hHensel_E hNontriv_E
      (fun _ : Fin 1 => L_of M) (x₀ := fun _ : Fin 1 => t₀) (fun _ => ht₀_ne)
      (fun _ : Fin 1 => mvLaurentEval (fun _ : Fin 1 => t₀) (L_of M) + α₀E)).mpr
    have htriv : ∀ c ∈ mvLaurentCollapsedSubspace vE p (fun _ : Fin 1 => L_of M) (fun _ => addVal vE t₀), c = 0 := by
      intro c hc; ext i; rw [Subsingleton.elim i 0]; by_contra hc0
      have hc0' : c 0 ≠ 0 := hc0
      have hlc : mvLaurentLinComb p (fun _ : Fin 1 => L_of M) c =
          AddMonoidAlgebra.single 0 (zcast p (c 0)) * L_of M := by unfold mvLaurentLinComb; simp
      have hcol_c : IsMvLaurentCollapsedAt vE p (AddMonoidAlgebra.single 0 (zcast p (c 0)) * L_of M) (fun _ => ρ) := by
        rwa [← hlc]
      apply hnc; intro q hq hprim
      have h1 := hcol_c q hq hprim
      rw [mvLaurentAsReduce_zcast_smul] at h1
      have hcoeff_smul : (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (zcast p (c 0)) * mvLaurentAsReduce p (L_of M)).coeff q =
          zcast p (c 0) * (mvLaurentAsReduce p (L_of M)).coeff q := by
        rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
        unfold Finsupp.sum
        by_cases hqs : q ∈ (mvLaurentAsReduce p (L_of M)).coeff.support
        · rw [Finset.sum_eq_single q]; · simp
          · intro b _ hbq; simp [hbq]
          · intro h; exact (h hqs).elim
        · rw [Finsupp.notMem_support_iff.mp hqs, mul_zero]
          apply Finset.sum_eq_zero; intro b hb; simp [show b ≠ q from fun h => hqs (h ▸ hb)]
      rw [hcoeff_smul] at h1
      have hzc_ne : (zcast p (c 0) : E) ≠ 0 := fun h0 => by
        have : ((c 0).val : E) = 0 := by simpa [zcast] using h0
        exact hc0' ((ZMod.val_eq_zero _).mp
          (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff E p _).mp this) (c 0).val_lt))
      rcases h1 with h0 | hge
      · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
      · have hinv_ge : HasValGe vE ((zcast p (c 0) : E)⁻¹) 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv vE hzc_ne, addVal_zcast_eq_zero_of_ne vE p hc0', neg_zero])
        have hm := CoupledAS.hasValGe_mul vE hinv_ge (Or.inr hge)
        rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm; exact hm
    obtain ⟨t_vec, ht_ball, ht_sol⟩ := h1row fun c hc => by rw [htriv c hc]; simp [asEq_refl]
    have ht_eq : (fun _ : Fin 1 => t_vec 0) = t_vec := funext fun s => by rw [Subsingleton.elim s 0]
    let y : E := α j₀ + t_vec 0
    have hy_ball : HasValGt vE (y - algebraMap L E x₀) ρ := by
      have hrew : y - algebraMap L E x₀ = t_vec 0 - t₀ := by dsimp only [y, t₀]; ring
      rw [hrew]; exact ht_ball 0
    have hy_ne_E : (G.map (algebraMap L E)).eval y ≠ 0 :=
      (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
        (by simpa using hG_split) (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0)))
        le_rfl (by simpa [poleRadius, ρ, t₀, hrad_eq] using hy_ball)).1
    have hFy_L : ASEq p (locEvalHomE (E := E) y hy_ne_E (locMapExt (E := E) F))
        (mvLaurentEval t_vec (L_of M)) := by
      have h1 := hM_spec y hy_ball hy_ne_E
      have hrew : y - α j₀ = t_vec 0 := by dsimp only [y]; ring
      rw [hrew, ht_eq] at h1
      exact hHensel_E _ ((val_lt_one_iff_hasValGt_zero vE _).mpr h1)
    have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
    have hFx0_L : ASEq p (algebraMap L E (locEvalHom x₀ hx₀ F))
        (mvLaurentEval (fun _ : Fin 1 => t₀) (L_of M)) := by
      have h1 := hM_spec (algebraMap L E x₀) (by rw [sub_self]; exact hasValGt_zero vE _) hx₀E
      have hcomp := RingHom.congr_fun (locEvalHomE_comp_locMapExt (E := E) x₀ hx₀ hx₀E) F
      simp only [RingHom.comp_apply] at hcomp
      rw [hcomp] at h1
      exact hHensel_E _ ((val_lt_one_iff_hasValGt_zero vE _).mpr h1)
    have hcol_y := hcol_E y (by simpa [ρ, t₀, hrad_eq] using hy_ball)
    have hL_same : ASEq p (mvLaurentEval t_vec (L_of M)) (mvLaurentEval (fun _ : Fin 1 => t₀) (L_of M)) :=
      asEq_trans p (asEq_symm p hFy_L) (asEq_trans p hcol_y hFx0_L)
    have hα0_wp : InWP p α₀E := by
      have h := asEq_trans p (asEq_symm p hL_same) (ht_sol 0)
      unfold ASEq at h
      have hrew : mvLaurentEval (fun _ : Fin 1 => t₀) (L_of M) - (mvLaurentEval (fun _ : Fin 1 => t₀) (L_of M) + α₀E) = -α₀E := by ring
      rw [hrew] at h; simpa using inWP_neg p h
    exact hα₀E hα0_wp
  -- Step 6: Conclude `o := mvLaurentEval (fun _ => t₀) (mvLaurentAsReduce p (L_of M)) - C_ann` has `HasValGe vE o 0`
  -- and `ASEq p (algebraMap L E (locEvalHom x₀ hx₀ F) - C_ann) o`!
  set R_M := mvLaurentAsReduce p (L_of M)
  have hRM_c0 : R_M.coeff 0 = C_ann := by
    dsimp only [R_M]; rw [mvLaurentAsReduce_coeff_zero, hL_coeff0 M hM1]
  let o : E := mvLaurentEval (fun _ : Fin 1 => t₀) R_M - C_ann
  refine ⟨o, ?_, ?_⟩
  · dsimp only [o, mvLaurentEval, Finsupp.sum]
    have hdiff_eq : (∑ q ∈ R_M.coeff.support, R_M.coeff q * ∏ _j : Fin 1, t₀ ^ q _j) - C_ann =
        ∑ q ∈ R_M.coeff.support.erase 0, R_M.coeff q * ∏ _j : Fin 1, t₀ ^ q _j := by
      rw [← hRM_c0]
      by_cases h0 : (0 : Fin 1 → ℤ) ∈ R_M.coeff.support
      · rw [← Finset.add_sum_erase R_M.coeff.support _ h0]; simp
      · rw [Finset.erase_eq_of_notMem h0, Finsupp.notMem_support_iff.mp h0, sub_zero]
    rw [hdiff_eq]
    apply hasValGe_sum; intro q hq
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have hq_supp : q ∈ R_M.coeff.support := (Finset.mem_erase.mp hq).2
    have hq_prim : ∃ j : Fin 1, ¬ ((p : ℤ) ∣ q j) := by
      by_contra hall; push Not at hall
      exact (Finsupp.mem_support_iff.mp hq_supp) (mvLaurentAsReduce_coeff_all_dvd p (L_of M) hq0 hall)
    have ⟨_, hp_val⟩ := addVal_prod_zpow' vE (x := fun _ : Fin 1 => t₀) (fun _ => ht₀_ne) q
    have hm := CoupledAS.hasValGe_mul vE (hLM_col q hq0 hq_prim) (Or.inr (le_of_eq hp_val.symm))
    simpa [mvLaurentDotR, ρ] using hm
  · have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
    have hFx0_L : ASEq p (algebraMap L E (locEvalHom x₀ hx₀ F))
        (mvLaurentEval (fun _ : Fin 1 => t₀) (L_of M)) := by
      have h1 := hM_spec (algebraMap L E x₀) (by rw [sub_self]; exact hasValGt_zero vE _) hx₀E
      have hcomp := RingHom.congr_fun (locEvalHomE_comp_locMapExt (E := E) x₀ hx₀ hx₀E) F
      simp only [RingHom.comp_apply] at hcomp
      rw [hcomp] at h1
      exact hHensel_E _ ((val_lt_one_iff_hasValGt_zero vE _).mpr h1)
    have hL_R : ASEq p (mvLaurentEval (fun _ : Fin 1 => t₀) (L_of M))
        (mvLaurentEval (fun _ : Fin 1 => t₀) R_M) := by
      refine ⟨mvLaurentEval (fun _ : Fin 1 => t₀) (mvLaurentAsReduceU p (L_of M)), ?_⟩
      rw [← mvLaurentEval_wp p (fun _ => ht₀_ne), wp_mvLaurentAsReduceU p (L_of M), mvLaurentEval_sub]
    have htot := asEq_trans p hFx0_L hL_R
    exact asEq_sub p htot (asEq_refl p C_ann)

/-! ### 4.3 Vertex-Sphere Gauss-Residue Rigidity Theorem (Finite & Infinite Residue Fields) -/

/-- **Elementary Non-Archimedean Gauss-Root Finiteness Lemma (No Residue-Field Boilerplate):**
For ANY valued field `(E, vE)` and ANY polynomial `N : Polynomial E` with integral coefficients
(`∀ d, HasValGe vE (N.coeff d) 0`) and at least one unit coefficient (`∃ d, N.coeff d ≠ 0 ∧ addVal vE (N.coeff d) = 0`),
there exists a finite set `Bad : Finset E` covering every `u ∈ 𝒪_E` with `HasValGt vE (N.eval u) 0`
by open unit balls `B°(b, 0)`! Works for BOTH finite AND infinite residue fields `k_E`! -/
private lemma exists_finite_bad_balls_of_gauss_unit
    {E : Type*} [Field E] (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (N : Polynomial E) (hN_int : ∀ d, HasValGe vE (N.coeff d) 0)
    (hN_unit : ∃ d, N.coeff d ≠ 0 ∧ addVal vE (N.coeff d) = 0) :
    ∃ Bad : Finset E, ∀ u : E, HasValGe vE u 0 → HasValGt vE (N.eval u) 0 →
      ∃ b ∈ Bad, HasValGt vE (u - b) 0 := by
  classical
  induction hn : N.natDegree using Nat.strong_induction_on generalizing N with
  | ind deg ih =>
    by_cases hex : ∃ u₀ : E, HasValGe vE u₀ 0 ∧ HasValGt vE (N.eval u₀) 0
    · obtain ⟨u₀, hu₀_ge, hu₀_gt⟩ := hex
      -- `N.natDegree ≥ 1` (if `0`, `N.eval u₀ = N.coeff 0` contradicts `hN_unit`)!
      have hdeg_pos : 1 ≤ N.natDegree := by
        by_contra hlt
        have h0 : N.natDegree = 0 := by omega
        obtain ⟨d, hd_ne, hd_val⟩ := hN_unit
        have hd_le : d ≤ 0 := h0 ▸ Polynomial.le_natDegree_of_ne_zero hd_ne
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd_le
        subst hd0
        have hN_C : N = Polynomial.C (N.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hev : N.eval u₀ = N.coeff 0 := by conv_lhs => rw [hN_C]; simp
        rw [hev] at hu₀_gt
        have hgt := hu₀_gt.resolve_left hd_ne
        linarith
      -- Divide `N` by monic `X - C u₀`: `N = C (N.eval u₀) + (X - C u₀) * Q`!
      set Q : Polynomial E := N /ₘ (Polynomial.X - Polynomial.C u₀)
      have hN_div : N = Polynomial.C (N.eval u₀) + (Polynomial.X - Polynomial.C u₀) * Q := by
        have h1 := Polynomial.modByMonic_add_div N (Polynomial.X - Polynomial.C u₀)
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
        exact h1.symm
      -- Exact coefficient recurrence: `N.coeff (d + 1) = Q.coeff d - u₀ * Q.coeff (d + 1)`!
      have hcoeff_succ : ∀ d : ℕ, N.coeff (d + 1) = Q.coeff d - u₀ * Q.coeff (d + 1) := fun d => by
        conv_lhs => rw [hN_div]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hcoeff_zero : N.coeff 0 = N.eval u₀ - u₀ * Q.coeff 0 := by
        conv_lhs => rw [hN_div]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul]; ring
      -- Degree drops: `Q.natDegree < deg`!
      have hQ_deg_lt : Q.natDegree < deg := by
        rw [← hn]
        by_cases hQ0 : Q = 0
        · rw [hQ0, Polynomial.natDegree_zero]; omega
        · have hX_ne : (Polynomial.X - Polynomial.C u₀ : Polynomial E) ≠ 0 := Polynomial.X_sub_C_ne_zero u₀
          have hmul_deg : ((Polynomial.X - Polynomial.C u₀) * Q).natDegree = 1 + Q.natDegree := by
            rw [Polynomial.natDegree_mul hX_ne hQ0, Polynomial.natDegree_X_sub_C]
          have hN_eq_deg : N.natDegree = ((Polynomial.X - Polynomial.C u₀) * Q).natDegree := by
            conv_lhs => rw [hN_div]
            rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
            rw [Polynomial.natDegree_C, hmul_deg]; omega
          omega
      -- Downward Gauss lemma: `∀ d, HasValGe vE (Q.coeff d) 0`!
      have hQ_int : ∀ d : ℕ, HasValGe vE (Q.coeff d) 0 := by
        have hdown : ∀ k : ℕ, HasValGe vE (Q.coeff (Q.natDegree + 1 - k)) 0 := by
          intro k
          induction k with
          | zero =>
            rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
            exact Or.inl rfl
          | succ k ihk =>
            by_cases hle : k + 1 ≤ Q.natDegree + 1
            · set d := Q.natDegree + 1 - (k + 1)
              have hd1 : d + 1 = Q.natDegree + 1 - k := by omega
              have hrec : Q.coeff d = N.coeff (d + 1) + u₀ * Q.coeff (d + 1) := by
                have h := hcoeff_succ d; linear_combination -h
              rw [hrec, hd1]
              have hmul := CoupledAS.hasValGe_mul vE hu₀_ge ihk
              rw [add_zero] at hmul
              exact CoupledAS.hasValGe_add vE (hN_int _) hmul
            · have h0 : Q.natDegree + 1 - (k + 1) = 0 := by omega
              have h0' : Q.natDegree + 1 - k = 0 := by omega
              rw [h0]; rwa [h0'] at ihk
        intro d
        by_cases hlt : Q.natDegree < d
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; exact Or.inl rfl
        · have heq : d = Q.natDegree + 1 - (Q.natDegree + 1 - d) := by omega
          rw [heq]; exact hdown (Q.natDegree + 1 - d)
      -- Unit coefficient of `Q` (otherwise every coeff of `N` would have `HasValGt > 0`)!
      have hQ_unit : ∃ d, Q.coeff d ≠ 0 ∧ addVal vE (Q.coeff d) = 0 := by
        by_contra hno; push Not at hno
        have hQ_gt : ∀ d : ℕ, HasValGt vE (Q.coeff d) 0 := fun d => by
          by_cases hc0 : Q.coeff d = 0
          · exact Or.inl hc0
          · right
            have hge := (hQ_int d).resolve_left hc0
            exact lt_of_le_of_ne hge (Ne.symm (hno d hc0))
        obtain ⟨d, hd_ne, hd_val⟩ := hN_unit
        have hNd_gt : HasValGt vE (N.coeff d) 0 := by
          cases d with
          | zero =>
            rw [hcoeff_zero]
            have hm := hasValGt_mul_of_ge_gt vE hu₀_ge (hQ_gt 0)
            rw [add_zero] at hm
            exact hasValGt_sub vE hu₀_gt hm
          | succ k =>
            rw [hcoeff_succ k]
            have hm := hasValGt_mul_of_ge_gt vE hu₀_ge (hQ_gt (k + 1))
            rw [add_zero] at hm
            exact hasValGt_sub vE (hQ_gt k) hm
        have hgt := hNd_gt.resolve_left hd_ne
        linarith
      -- Apply strong IH to `Q`!
      obtain ⟨Bad_Q, hBad_Q⟩ := ih Q.natDegree hQ_deg_lt Q hQ_int hQ_unit rfl
      refine ⟨insert u₀ Bad_Q, fun u hu_ge hu_gt => ?_⟩
      have hprod_eq : (u - u₀) * Q.eval u = N.eval u - N.eval u₀ := by
        have h1 := congrArg (Polynomial.eval u) hN_div
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X] at h1
        linear_combination -h1
      have hprod_gt : HasValGt vE ((u - u₀) * Q.eval u) 0 := by
        rw [hprod_eq]; exact hasValGt_sub vE hu_gt hu₀_gt
      have huu₀_ge : HasValGe vE (u - u₀) 0 := CoupledAS.hasValGe_sub vE hu_ge hu₀_ge
      have hQu_ge : HasValGe vE (Q.eval u) 0 := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        apply hasValGe_sum; intro d _
        have hp : HasValGe vE (u ^ d) 0 := by simpa using CoupledAS.hasValGe_pow vE hu_ge d
        have hm := CoupledAS.hasValGe_mul vE (hQ_int d) hp
        simpa using hm
      by_cases h1 : HasValGt vE (u - u₀) 0
      · exact ⟨u₀, Finset.mem_insert_self u₀ Bad_Q, h1⟩
      · have hQu_gt : HasValGt vE (Q.eval u) 0 := by
          by_contra h2
          have hne1 : u - u₀ ≠ 0 := fun h0 => h1 (Or.inl h0)
          have hne2 : Q.eval u ≠ 0 := fun h0 => h2 (Or.inl h0)
          have hv1 : addVal vE (u - u₀) = 0 :=
            le_antisymm (not_lt.mp fun hgt => h1 (Or.inr hgt)) (huu₀_ge.resolve_left hne1)
          have hv2 : addVal vE (Q.eval u) = 0 :=
            le_antisymm (not_lt.mp fun hgt => h2 (Or.inr hgt)) (hQu_ge.resolve_left hne2)
          have hp_gt := hprod_gt.resolve_left (mul_ne_zero hne1 hne2)
          rw [addVal_mul vE hne1 hne2, hv1, hv2, add_zero] at hp_gt
          exact lt_irrefl 0 hp_gt
        obtain ⟨b, hb_mem, hb_gt⟩ := hBad_Q u hu_ge hQu_gt
        exact ⟨b, Finset.mem_insert_of_mem hb_mem, hb_gt⟩
    · push Not at hex
      exact ⟨∅, fun u hu_ge hu_gt => (hex u hu_ge hu_gt).elim⟩

/-- **Strict-Dominance Valuation of `(asReduce p T).coeff 1`:**
If `lam > 0`, every positive-degree coeff of `T` has valuation `≥ -lam`, and `T.coeff 1` has
exact valuation `-lam`, then EVERY higher `p^e`-power contribution (`e ≥ 1`) to `(asReduce p T).coeff 1`
has valuation `≥ -lam / p^e > -lam`, so `(asReduce p T).coeff 1` has exact valuation `-lam`! -/
private lemma addVal_asReduce_coeff_one_of_strict_dom
    {E : Type*} [Field E] (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP E p] [PerfectRing E p]
    (T : Polynomial E) {lam : ℝ} (hlam : 0 < lam)
    (hT_ge : ∀ m : ℕ, 1 ≤ m → HasValGe vE (T.coeff m) (-lam))
    (hT1_ne : T.coeff 1 ≠ 0) (hT1_val : addVal vE (T.coeff 1) = -lam) :
    (asReduce p T).coeff 1 ≠ 0 ∧ addVal vE ((asReduce p T).coeff 1) = -lam := by
  classical
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  -- Compute `(asReduce p T).coeff 1` directly from `asReduce` definition!
  have hred_c1 : (asReduce p T).coeff 1 =
      T.coeff 1 + ∑ n ∈ T.support.erase 1,
        (Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (T.coeff n))).coeff 1 := by
    unfold asReduce
    rw [coeff_finset_sum]
    have h1_mem : 1 ∈ T.support := Polynomial.mem_support_iff.mpr hT1_ne
    rw [← Finset.add_sum_erase T.support _ h1_mem]
    congr 1
    have hsp1 : splitP p 1 = (0, 1) :=
      splitP_unique p Nat.one_ne_zero (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) (by ring)
    rw [hsp1, frobInv_zero, Polynomial.coeff_monomial_same]
  -- Every term in `T.support.erase 1` has `HasValGt vE _ (-lam)`!
  have hrest_gt : HasValGt vE (∑ n ∈ T.support.erase 1,
      (Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (T.coeff n))).coeff 1) (-lam) := by
    apply hasValGt_sum; intro n hn
    have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    have hn_supp : n ∈ T.support := (Finset.mem_erase.mp hn).2
    by_cases hsp2 : (splitP p n).2 = 1
    · rw [hsp2, Polynomial.coeff_monomial_same]
      have hn0 : n ≠ 0 := by
        intro h0; subst h0
        have : (splitP p 0).2 = 0 := by rw [splitP_zero]
        omega
      have hspec := (splitP_spec p n).1
      have he_pos : 1 ≤ (splitP p n).1 := by
        by_contra hlt
        have he0 : (splitP p n).1 = 0 := by omega
        rw [he0, hsp2, pow_zero, mul_one] at hspec
        exact hn1 hspec
      set e := (splitP p n).1
      by_cases hfn0 : frobInv p e (T.coeff n) = 0
      · exact Or.inl hfn0
      · right
        have hcn0 : T.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn_supp
        have hpow_eq : (frobInv p e (T.coeff n)) ^ (p ^ e) = T.coeff n := frobInv_pow_p_iter p e (T.coeff n)
        have hval_pow : ((p ^ e : ℕ) : ℝ) * addVal vE (frobInv p e (T.coeff n)) = addVal vE (T.coeff n) := by
          rw [← CoupledAS.addVal_pow vE hfn0 (p ^ e), hpow_eq]
        have hcn_ge : -lam ≤ addVal vE (T.coeff n) := (hT_ge n (Nat.pos_of_ne_zero hn0)).resolve_left hcn0
        have hpe_gt1 : (1 : ℝ) < ((p ^ e : ℕ) : ℝ) := by
          have : 1 < p ^ e := one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt (by omega)
          exact_mod_cast this
        nlinarith
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hsp2)]; exact Or.inl rfl
  rw [hred_c1]
  have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt vE hT1_ne
    (y := ∑ n ∈ T.support.erase 1, (Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (T.coeff n))).coeff 1)
    (by rwa [hT1_val])
  exact ⟨hne, by rw [hval, hT1_val]⟩

omit [CharP L p] in
/-- Helper 4.3a: Uniform Artin–Schreier normal-form partial-fraction approximation on the
entire vertex sphere `addVal vE (y - α j₀) = addVal vE π_v`. -/
private lemma vertex_sphere_uniform_asReduce_approx [PerfectRing E p]
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    {r : ℕ} {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Localization.Away G) (j₀ : Fin r) (π_v : E) (hπv_ne : π_v ≠ 0) :
    ∃ (Reps : Finset (Fin r)) (C_vert : E) (P_tilde : Polynomial E) (Q_red : Fin r → Polynomial E),
      (∀ s ∈ Reps, HasValGe vE ((α s - α j₀) / π_v) 0) ∧
      (∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ →
        (α s₁ - α j₀) / π_v - (α s₂ - α j₀) / π_v ≠ 0 ∧
        addVal vE ((α s₁ - α j₀) / π_v - (α s₂ - α j₀) / π_v) = 0) ∧
      (∀ d, p ∣ d → P_tilde.coeff d = 0) ∧
      (∀ s d, p ∣ d → (Q_red s).coeff d = 0) ∧
      (∀ (u : E), HasValGe vE u 0 →
        (∀ s ∈ Reps, u - (α s - α j₀) / π_v ≠ 0 ∧ addVal vE (u - (α s - α j₀) / π_v) = 0) →
        ∀ (hy_ne : (G.map (algebraMap L E)).eval (α j₀ + π_v * u) ≠ 0),
        ASEq p (locEvalHomE (E := E) (α j₀ + π_v * u) hy_ne (locMapExt (E := E) F))
               (C_vert + P_tilde.eval u + ∑ s ∈ Reps, (Q_red s).eval (u - (α s - α j₀) / π_v)⁻¹)) := by
  classical
  set v₀ : ℝ := addVal vE π_v
  -- Step 1: Partial fraction decomposition of `F` over `E`!
  obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hF_eq⟩ := IsLocalization.surj (Submonoid.powers G) F
  have hGk_split : (G.map (algebraMap L E)) ^ k =
      Polynomial.C (aG ^ k) * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ (k * e j) := by
    rw [hG_split, mul_pow, ← map_pow, ← Finset.prod_pow]
    congr 1; apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, mul_comm]
  obtain ⟨P, Q, hQ0, hPF⟩ := exists_partial_fraction_of_splits r α hα_inj (fun j => k * e j)
    (aG ^ k) (pow_ne_zero k haG) (f.map (algebraMap L E))
  have hFE_pf : ∀ (y : E) (hy : (G.map (algebraMap L E)).eval y ≠ 0),
      locEvalHomE (E := E) y hy (locMapExt (E := E) F) =
        P.eval y + ∑ j : Fin r, (Q j).eval (y - α j)⁻¹ := by
    intro y hy
    have hy_ne_α : ∀ j : Fin r, y ≠ α j := fun j heq => by
      subst heq; apply hy; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (α j) = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        exact zero_pow (Nat.ne_of_gt (he_pos j))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    rw [← hPF y hy_ne_α]
    have hGk_eval : ((G.map (algebraMap L E)).eval y) ^ k =
        aG ^ k * ∏ j : Fin r, (y - α j) ^ (k * e j) := by
      have h := congrArg (Polynomial.eval y) hGk_split
      simpa [Polynomial.eval_pow, Polynomial.eval_prod] using h
    rw [← hGk_eval, eq_div_iff (pow_ne_zero k hy)]
    have h1 := congrArg (fun z => locEvalHomE (E := E) y hy (locMapExt (E := E) z)) hF_eq
    rw [map_mul, map_mul] at h1
    have hlift : ∀ H : Polynomial L,
        locEvalHomE (E := E) y hy (locMapExt (E := E) (algebraMap (Polynomial L) (Localization.Away G) H)) =
        (H.map (algebraMap L E)).eval y := fun H => by
      dsimp only [locEvalHomE, locMapExt]
      rw [IsLocalization.Away.lift_eq]; simp only [RingHom.comp_apply]
      rw [IsLocalization.Away.lift_eq]; rfl
    rw [hlift, hlift] at h1
    simpa [Polynomial.map_pow, Polynomial.eval_pow] using h1
  -- Step 2: Partition poles into `P_cl := {j | HasValGe vE (α j - α j₀) v₀}` and `P_out := {j | ¬ HasValGe vE (α j - α j₀) v₀}`!
  let P_cl : Finset (Fin r) := Finset.univ.filter fun j => HasValGe vE (α j - α j₀) v₀
  let P_out : Finset (Fin r) := Finset.univ.filter fun j => ¬ HasValGe vE (α j - α j₀) v₀
  let β : Fin r → E := fun j => (α j - α j₀) / π_v
  have hβ_ge : ∀ j ∈ P_cl, HasValGe vE (β j) 0 := fun j hj => by
    have hge := (Finset.mem_filter.mp hj).2
    dsimp only [β]
    rcases hge with h0 | hval
    · rw [h0, zero_div]; exact Or.inl rfl
    · by_cases h0 : α j - α j₀ = 0
      · rw [h0, zero_div]; exact Or.inl rfl
      · right; rw [div_eq_mul_inv, addVal_mul vE h0 (inv_ne_zero hπv_ne), CoupledAS.addVal_inv vE hπv_ne]; linarith
  -- Partition `P_cl` into residue-equivalence classes modulo `𝔪_E` (`HasValGt vE (β j - β j') 0`)!
  let resCl : Fin r → Finset (Fin r) := fun j => P_cl.filter fun j' => HasValGt vE (β j - β j') 0
  let Blocks : Finset (Finset (Fin r)) := P_cl.image resCl
  have hBlock_nonempty : ∀ B ∈ Blocks, B.Nonempty := fun B hB => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [sub_self]; exact hasValGt_zero vE 0⟩⟩
  let repB : ∀ B : Finset (Fin r), B ∈ Blocks → Fin r := fun B hB => (hBlock_nonempty B hB).choose
  have hrepB_mem : ∀ B (hB : B ∈ Blocks), repB B hB ∈ B := fun B hB => (hBlock_nonempty B hB).choose_spec
  let Reps : Finset (Fin r) := Blocks.attach.image fun B => repB B.1 B.2
  -- Key properties of `resCl` and `Reps`:
  have hresCl_eq : ∀ j₁ ∈ P_cl, ∀ j₂ ∈ P_cl, HasValGt vE (β j₁ - β j₂) 0 → resCl j₁ = resCl j₂ := by
    intro j₁ _ j₂ _ h12
    ext j'; simp only [resCl, Finset.mem_filter, and_congr_right_iff]; intro _
    constructor
    · intro h1'
      have hrew : β j₂ - β j' = (β j₁ - β j') - (β j₁ - β j₂) := by ring
      rw [hrew]; exact hasValGt_sub vE h1' h12
    · intro h2'
      have hrew : β j₁ - β j' = (β j₁ - β j₂) + (β j₂ - β j') := by ring
      rw [hrew]; exact hasValGt_add vE h12 h2'
  have hReps_sub : Reps ⊆ P_cl := by
    intro s hs
    obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j, _, hBeq⟩ := Finset.mem_image.mp hB
    have hm : repB B hB ∈ resCl j := hBeq ▸ hrepB_mem B hB
    exact (Finset.mem_filter.mp hm).1
  have hReps_sep : ∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → β s₁ - β s₂ ≠ 0 ∧ addVal vE (β s₁ - β s₂) = 0 := by
    intro s₁ hs₁ s₂ hs₂ hne
    obtain ⟨⟨B₁, hB₁⟩, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨⟨B₂, hB₂⟩, _, rfl⟩ := Finset.mem_image.mp hs₂
    have hrep_congr : ∀ (A B : Finset (Fin r)) (hA : A ∈ Blocks) (hB : B ∈ Blocks),
        A = B → repB A hA = repB B hB := by rintro A _ hA hB rfl; rfl
    have hnot_gt : ¬ HasValGt vE (β (repB B₁ hB₁) - β (repB B₂ hB₂)) 0 := by
      intro hgt
      have hB1_eq : B₁ = resCl (repB B₁ hB₁) := by
        obtain ⟨j₁, hj₁, h1⟩ := Finset.mem_image.mp hB₁
        have hm : repB B₁ hB₁ ∈ resCl j₁ := h1 ▸ hrepB_mem B₁ hB₁
        exact h1.symm.trans (hresCl_eq j₁ hj₁ _ (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
      have hB2_eq : B₂ = resCl (repB B₂ hB₂) := by
        obtain ⟨j₂, hj₂, h2⟩ := Finset.mem_image.mp hB₂
        have hm : repB B₂ hB₂ ∈ resCl j₂ := h2 ▸ hrepB_mem B₂ hB₂
        exact h2.symm.trans (hresCl_eq j₂ hj₂ _ (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
      have hB12 : B₁ = B₂ := by
        rw [hB1_eq, hB2_eq]
        exact hresCl_eq _ (hReps_sub (Finset.mem_image.mpr ⟨⟨B₁, hB₁⟩, Finset.mem_attach _ _, rfl⟩))
          _ (hReps_sub (Finset.mem_image.mpr ⟨⟨B₂, hB₂⟩, Finset.mem_attach _ _, rfl⟩)) hgt
      exact hne (hrep_congr B₁ B₂ hB₁ hB₂ hB12)
    have hsub_ne : β (repB B₁ hB₁) - β (repB B₂ hB₂) ≠ 0 := fun h0 => hnot_gt (Or.inl h0)
    have hge := CoupledAS.hasValGe_sub vE
      (hβ_ge _ (hReps_sub (Finset.mem_image.mpr ⟨⟨B₁, hB₁⟩, Finset.mem_attach _ _, rfl⟩)))
      (hβ_ge _ (hReps_sub (Finset.mem_image.mpr ⟨⟨B₂, hB₂⟩, Finset.mem_attach _ _, rfl⟩)))
    exact ⟨hsub_ne, le_antisymm (not_lt.mp fun hgt => hnot_gt (Or.inr hgt)) (hge.resolve_left hsub_ne)⟩
  -- Each `j ∈ P_cl` belongs to `resCl s` for a UNIQUE `s ∈ Reps`!
  have hPcl_disj : ∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → Disjoint (resCl s₁) (resCl s₂) := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hgt : HasValGt vE (β s₁ - β s₂) 0 := by
      have hrew : β s₁ - β s₂ = (β s₁ - β j) - (β s₂ - β j) := by ring
      rw [hrew]; exact hasValGt_sub vE h1 h2
    have ⟨hsub_ne, hval0⟩ := hReps_sep s₁ hs₁ s₂ hs₂ hne
    have hpos := hgt.resolve_left hsub_ne; linarith
  have hPcl_biUnion : Reps.biUnion resCl = P_cl := by
    ext j; simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨s, _, hj⟩; exact (Finset.mem_filter.mp hj).1
    · intro hj
      have hB_mem : resCl j ∈ Blocks := Finset.mem_image.mpr ⟨j, hj, rfl⟩
      let s := repB (resCl j) hB_mem
      have hs_rep : s ∈ Reps := Finset.mem_image.mpr ⟨⟨resCl j, hB_mem⟩, Finset.mem_attach _ _, rfl⟩
      have hs_in : s ∈ resCl j := hrepB_mem (resCl j) hB_mem
      have hjs_gt : HasValGt vE (β s - β j) 0 := by
        have hrew : β s - β j = -(β j - β s) := by ring
        rw [hrew]; exact hasValGt_neg vE (Finset.mem_filter.mp hs_in).2
      exact ⟨s, hs_rep, Finset.mem_filter.mpr ⟨hj, hjs_gt⟩⟩
  -- Step 3: Uniformly approximate ALL outer terms `(Q j).eval (y - α j)⁻¹` (`j ∈ P_out`) by polynomials in `U = (y - α j₀)/π_v`
  -- AND ALL inner terms `(Q j).eval (y - α j)⁻¹` (`j ∈ resCl s`, `s ∈ Reps`) by polynomials in `Z = (U - β s)⁻¹`!
  -- Uniform spectral gap `δ_v > 0`!
  let δCands : Finset ℝ :=
    insert 1 (
      (P_out.image fun j => v₀ - addVal vE (α j - α j₀)) ∪
      (Reps.biUnion fun s => ((resCl s).filter fun j => β j - β s ≠ 0).image fun j => addVal vE (β j - β s)))
  let δ_v : ℝ := δCands.min' ⟨1, Finset.mem_insert_self 1 _⟩
  have hδv_pos : 0 < δ_v := by
    have hmem : δ_v ∈ δCands := Finset.min'_mem δCands ⟨1, Finset.mem_insert_self 1 _⟩
    rcases Finset.mem_insert.mp hmem with h1 | h12
    · rw [h1]; exact one_pos
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h1
        have hnot := (Finset.mem_filter.mp hj).2
        have hne : α j - α j₀ ≠ 0 := fun h0 => hnot (Or.inl h0)
        have hlt : addVal vE (α j - α j₀) < v₀ := not_le.mp fun hge => hnot (Or.inr hge)
        linarith
      · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hs
        have hne : β j - β s ≠ 0 := (Finset.mem_filter.mp hj).2
        have hgt_sj := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hgt_js : HasValGt vE (β j - β s) 0 := by
          have hrew : β j - β s = -(β s - β j) := by ring
          rw [hrew]; exact hasValGt_neg vE hgt_sj
        have hpos := hgt_js.resolve_left hne
        linarith
  -- Uniform polynomial continuity lemma on bounded valuation `-B`:
  have hQ_unif : ∀ (Q_p : Polynomial E) (B : ℝ), 0 ≤ B →
      ∃ M_Q : ℝ, 0 ≤ M_Q ∧ ∀ a b : E, HasValGe vE a (-B) → HasValGe vE b (-B) →
        HasValGt vE (a - b) M_Q → HasValGt vE (Q_p.eval a - Q_p.eval b) 0 := by
    intro Q_p B hB
    let Sc : Finset ℝ := insert 0 (Q_p.support.image fun d => |addVal vE (Q_p.coeff d)| + (d : ℝ) * B)
    let M_Q : ℝ := Sc.max' ⟨0, Finset.mem_insert_self 0 _⟩
    refine ⟨M_Q, Finset.le_max' Sc 0 (Finset.mem_insert_self 0 _), fun a b ha hb hab => ?_⟩
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, ← Finset.sum_sub_distrib]
    apply hasValGt_sum; intro d hd
    rw [← mul_sub]
    have hpow_diff : ∀ m : ℕ, HasValGt vE (a ^ m - b ^ m) (M_Q - (m : ℝ) * B) := by
      intro m; induction m with
      | zero => simp [hasValGt_zero]
      | succ m ihm =>
        have hrew : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
        rw [hrew]
        have ha_m : HasValGe vE (a ^ m) (-((m : ℝ) * B)) := by simpa [mul_neg] using CoupledAS.hasValGe_pow vE ha m
        apply hasValGt_add vE
        · exact hasValGt_mono vE (by push_cast; nlinarith) (hasValGt_mul_of_gt_ge vE hab ha_m)
        · exact hasValGt_mono vE (by push_cast; linarith) (hasValGt_mul_of_ge_gt vE hb ihm)
    have hcoeff_ge : HasValGe vE (Q_p.coeff d) (-|addVal vE (Q_p.coeff d)|) := by
      by_cases hc0 : Q_p.coeff d = 0
      · exact Or.inl hc0
      · exact Or.inr (neg_abs_le _)
    have hle : |addVal vE (Q_p.coeff d)| + (d : ℝ) * B ≤ M_Q :=
      Finset.le_max' Sc _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd, rfl⟩))
    exact hasValGt_mono vE (by linarith) (hasValGt_mul_of_ge_gt vE hcoeff_ge (hpow_diff d))
  let S_B : Finset ℝ := insert 0 (Finset.univ.image fun j : Fin r => max |v₀| |addVal vE (α j - α j₀)|)
  let B_v : ℝ := S_B.max' ⟨0, Finset.mem_insert_self 0 _⟩
  have hBv_nn : 0 ≤ B_v := Finset.le_max' S_B 0 (Finset.mem_insert_self 0 _)
  choose MQ_of hMQ_nn hMQ_spec using fun j : Fin r => hQ_unif (Q j) B_v hBv_nn
  let S_M : Finset ℝ := insert 0 (Finset.univ.image MQ_of)
  let M_max : ℝ := S_M.max' ⟨0, Finset.mem_insert_self 0 _⟩
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((M_max + B_v) / δ_v)
  let M_unif : ℕ := max 1 M0
  have hMδ : M_max + B_v < (M_unif : ℝ) * δ_v := by
    have h1 : M_max + B_v < (M0 : ℝ) * δ_v := (div_lt_iff₀ hδv_pos).mp hM0
    have h2 : (M0 : ℝ) ≤ (M_unif : ℝ) := by exact_mod_cast le_max_right 1 M0
    nlinarith
  -- Construct the FIXED polynomials `P_tot : Polynomial E` (in `U`) and `Q_tot : Fin r → Polynomial E` (in `Z = (U - β s)⁻¹`):
  -- For `j ∈ P_out`: `polyOut j : Polynomial E := (Q j).comp (∑ m < M_unif, C ((α j₀ - α j)⁻¹ * (-π_v / (α j₀ - α j))^m) * X^m)`!
  let invOutPoly : Fin r → Polynomial E := fun j =>
    ∑ m ∈ Finset.range M_unif, Polynomial.C ((α j₀ - α j)⁻¹ * (-π_v / (α j₀ - α j)) ^ m) * Polynomial.X ^ m
  -- For `s ∈ Reps`, `j ∈ resCl s`: `invInPoly s j : Polynomial E := ∑ m < M_unif, C (π_v⁻¹ * (β j - β s)^m) * X^(m + 1)`!
  let invInPoly : Fin r → Fin r → Polynomial E := fun s j =>
    ∑ m ∈ Finset.range M_unif, Polynomial.C (π_v⁻¹ * (β j - β s) ^ m) * Polynomial.X ^ (m + 1)
  let P_tot : Polynomial E :=
    P.comp (Polynomial.C (α j₀) + Polynomial.C π_v * Polynomial.X) +
    ∑ j ∈ P_out, (Q j).comp (invOutPoly j)
  let Q_tot : Fin r → Polynomial E := fun s =>
    ∑ j ∈ resCl s, (Q j).comp (invInPoly s j)
  have hQ_tot_c0 : ∀ s : Fin r, (Q_tot s).coeff 0 = 0 := fun s => by
    dsimp only [Q_tot]; rw [coeff_finset_sum]
    apply Finset.sum_eq_zero; intro j _
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    have h0 : (invInPoly s j).eval 0 = 0 := by
      dsimp only [invInPoly]
      change (Polynomial.evalRingHom 0) _ = 0
      rw [map_sum]; apply Finset.sum_eq_zero; intro m _
      simp [zero_pow (Nat.succ_ne_zero m)]
    rw [h0, ← Polynomial.coeff_zero_eq_eval_zero, hQ0 j]
  -- Uniform approximation on ALL `u ∈ 𝒪_E` with `∀ s ∈ Reps, addVal vE (u - β s) = 0` (`u - β s ≠ 0`)!
  have hunif_approx : ∀ (u : E) (hu_ge : HasValGe vE u 0)
      (hu_sep : ∀ s ∈ Reps, u - β s ≠ 0 ∧ addVal vE (u - β s) = 0)
      (hy_ne : (G.map (algebraMap L E)).eval (α j₀ + π_v * u) ≠ 0),
      HasValGt vE (locEvalHomE (E := E) (α j₀ + π_v * u) hy_ne (locMapExt (E := E) F) -
        (P_tot.eval u + ∑ s ∈ Reps, (Q_tot s).eval (u - β s)⁻¹)) 0 := by
    intro u hu_ge hu_sep hy_ne
    set y : E := α j₀ + π_v * u
    rw [hFE_pf y hy_ne]
    have hPtot_ev : P_tot.eval u = P.eval y + ∑ j ∈ P_out, (Q j).eval ((invOutPoly j).eval u) := by
      dsimp only [P_tot, y]
      rw [Polynomial.eval_add, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      congr 1
      change (Polynomial.evalRingHom u) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro j _; simp [Polynomial.eval_comp]
    have hQtot_ev : ∑ s ∈ Reps, (Q_tot s).eval (u - β s)⁻¹ =
        ∑ s ∈ Reps, ∑ j ∈ resCl s, (Q j).eval ((invInPoly s j).eval (u - β s)⁻¹) := by
      apply Finset.sum_congr rfl; intro s _
      dsimp only [Q_tot]
      change (Polynomial.evalRingHom (u - β s)⁻¹) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro j _; simp [Polynomial.eval_comp]
    have hpart : ∑ j : Fin r, (Q j).eval (y - α j)⁻¹ =
        (∑ j ∈ P_out, (Q j).eval (y - α j)⁻¹) +
        ∑ s ∈ Reps, ∑ j ∈ resCl s, (Q j).eval (y - α j)⁻¹ := by
      have h1 : ∑ j : Fin r, (Q j).eval (y - α j)⁻¹ =
          (∑ j ∈ P_cl, (Q j).eval (y - α j)⁻¹) + ∑ j ∈ P_out, (Q j).eval (y - α j)⁻¹ := by
        dsimp only [P_cl, P_out]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => HasValGe vE (α j - α j₀) v₀) _).symm
      rw [h1, add_comm, ← hPcl_biUnion, Finset.sum_biUnion (fun s₁ hs₁ s₂ hs₂ hne => hPcl_disj s₁ hs₁ s₂ hs₂ hne)]
    rw [hPtot_ev, hQtot_ev, hpart]
    have hsplit : (P.eval y + ((∑ j ∈ P_out, (Q j).eval (y - α j)⁻¹) +
          ∑ s ∈ Reps, ∑ j ∈ resCl s, (Q j).eval (y - α j)⁻¹)) -
        (P.eval y + ∑ j ∈ P_out, (Q j).eval ((invOutPoly j).eval u) +
          ∑ s ∈ Reps, ∑ j ∈ resCl s, (Q j).eval ((invInPoly s j).eval (u - β s)⁻¹)) =
        (∑ j ∈ P_out, ((Q j).eval (y - α j)⁻¹ - (Q j).eval ((invOutPoly j).eval u))) +
        ∑ s ∈ Reps, ∑ j ∈ resCl s, ((Q j).eval (y - α j)⁻¹ - (Q j).eval ((invInPoly s j).eval (u - β s)⁻¹)) := by
      rw [Finset.sum_sub_distrib]
      have h2 : (∑ s ∈ Reps, ∑ j ∈ resCl s, (Q j).eval (y - α j)⁻¹) -
          (∑ s ∈ Reps, ∑ j ∈ resCl s, (Q j).eval ((invInPoly s j).eval (u - β s)⁻¹)) =
          ∑ s ∈ Reps, ∑ j ∈ resCl s, ((Q j).eval (y - α j)⁻¹ - (Q j).eval ((invInPoly s j).eval (u - β s)⁻¹)) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro s _; rw [← Finset.sum_sub_distrib]
      linear_combination h2
    rw [hsplit]
    apply hasValGt_add vE
    · -- Outer terms `j ∈ P_out`:
      apply hasValGt_sum; intro j hj
      have hMQ_le : MQ_of j ≤ M_max := Finset.le_max' S_M _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      have hB_j : |addVal vE (α j - α j₀)| ≤ B_v := le_trans (le_max_right |v₀| |addVal vE (α j - α j₀)|)
        (Finset.le_max' S_B _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
      have hnot := (Finset.mem_filter.mp hj).2
      have hα_ne : α j - α j₀ ≠ 0 := fun h0 => hnot (Or.inl h0)
      have hα_lt : addVal vE (α j - α j₀) < v₀ := not_le.mp fun hge => hnot (Or.inr hge)
      have hdiff_ne : α j₀ - α j ≠ 0 := by intro h0; apply hα_ne; linear_combination -h0
      have hdiff_val : addVal vE (α j₀ - α j) = addVal vE (α j - α j₀) := by
        have hrew : α j₀ - α j = -(α j - α j₀) := by ring
        rw [hrew, CoupledAS.addVal_neg]
      have hπu_ge : HasValGe vE (π_v * u) v₀ := by
        have hm := CoupledAS.hasValGe_mul vE (Or.inr (le_refl v₀)) hu_ge; rwa [add_zero] at hm
      have hyj_rew : y - α j = (α j₀ - α j) + π_v * u := by dsimp only [y]; ring
      have hπu_gt : HasValGt vE (π_v * u) (addVal vE (α j₀ - α j)) := by
        rcases hπu_ge with h0 | hval
        · exact Or.inl h0
        · right; rw [hdiff_val]; linarith
      have ⟨hyj_ne, hyj_val⟩ := addVal_add_eq_of_hasValGt vE hdiff_ne hπu_gt
      rw [← hyj_rew] at hyj_ne hyj_val
      have hinv_y_ge : HasValGe vE (y - α j)⁻¹ (-B_v) := by
        right; rw [CoupledAS.addVal_inv vE hyj_ne, hyj_val, hdiff_val]
        linarith [le_abs_self (addVal vE (α j - α j₀))]
      let w : E := (-π_v / (α j₀ - α j)) * u
      have hw_ge : HasValGe vE w δ_v := by
        have hbase_ge : HasValGe vE (-π_v / (α j₀ - α j)) δ_v := by
          right
          rw [div_eq_mul_inv, addVal_mul vE (neg_ne_zero.mpr hπv_ne) (inv_ne_zero hdiff_ne),
            CoupledAS.addVal_neg, CoupledAS.addVal_inv vE hdiff_ne, hdiff_val]
          have hle : δ_v ≤ v₀ - addVal vE (α j - α j₀) := Finset.min'_le δCands _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
          have hv0_def : addVal vE π_v = v₀ := rfl
          linarith
        have hm := CoupledAS.hasValGe_mul vE hbase_ge hu_ge
        rwa [add_zero] at hm
      have hev_out : (invOutPoly j).eval u = (α j₀ - α j)⁻¹ * ∑ m ∈ Finset.range M_unif, w ^ m := by
        dsimp only [invOutPoly]
        change (Polynomial.evalRingHom u) _ = _
        rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, w, mul_pow]
        ring
      have hdiff_eq : (y - α j)⁻¹ - (invOutPoly j).eval u = (y - α j)⁻¹ * w ^ M_unif := by
        rw [hev_out]
        have hgeom := geom_sum_mul_neg w M_unif
        have h1w : 1 - w = (y - α j) / (α j₀ - α j) := by dsimp only [w, y]; field_simp [hdiff_ne]; ring
        have h1w_ne : 1 - w ≠ 0 := by rw [h1w]; exact div_ne_zero hyj_ne hdiff_ne
        have hsum_eq : ∑ m ∈ Finset.range M_unif, w ^ m = (1 - w ^ M_unif) / (1 - w) := eq_div_of_mul_eq h1w_ne hgeom
        rw [hsum_eq, h1w]; field_simp [hyj_ne, hdiff_ne]; ring
      have hdiff_gt : HasValGt vE ((y - α j)⁻¹ - (invOutPoly j).eval u) (MQ_of j) := by
        rw [hdiff_eq]
        have hm := CoupledAS.hasValGe_mul vE hinv_y_ge (CoupledAS.hasValGe_pow vE hw_ge M_unif)
        rcases hm with h0 | hval
        · exact Or.inl h0
        · right; linarith
      have hinvOut_ge : HasValGe vE ((invOutPoly j).eval u) (-B_v) := by
        have hrew : (invOutPoly j).eval u = (y - α j)⁻¹ - ((y - α j)⁻¹ - (invOutPoly j).eval u) := by ring
        rw [hrew]
        exact CoupledAS.hasValGe_sub vE hinv_y_ge
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith [hMQ_nn j]) hdiff_gt))
      exact hMQ_spec j _ _ hinv_y_ge hinvOut_ge hdiff_gt
    · -- Inner terms `s ∈ Reps`, `j ∈ resCl s`:
      apply hasValGt_sum; intro s hs
      apply hasValGt_sum; intro j hj
      have hMQ_le : MQ_of j ≤ M_max := Finset.le_max' S_M _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      have hB_v0 : |v₀| ≤ B_v := le_trans (le_max_left |v₀| |addVal vE (α j - α j₀)|)
        (Finset.le_max' S_B _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
      have ⟨hus_ne, hus_val⟩ := hu_sep s hs
      have hgt_sj := (Finset.mem_filter.mp hj).2
      have hgt_js : HasValGt vE (β j - β s) 0 := by
        have hrew : β j - β s = -(β s - β j) := by ring
        rw [hrew]; exact hasValGt_neg vE hgt_sj
      have huj_rew : u - β j = (u - β s) + (-(β j - β s)) := by ring
      have ⟨huj_ne, huj_val⟩ := addVal_add_eq_of_hasValGt vE hus_ne (y := -(β j - β s))
        (by rw [hus_val]; exact hasValGt_neg vE hgt_js)
      rw [← huj_rew] at huj_ne huj_val
      have hyj_eq : y - α j = π_v * (u - β j) := by
        dsimp only [y, β]; field_simp [hπv_ne]; ring
      have hyj_ne : y - α j ≠ 0 := by rw [hyj_eq]; exact mul_ne_zero hπv_ne huj_ne
      have hinv_y_ge : HasValGe vE (y - α j)⁻¹ (-B_v) := by
        right; rw [CoupledAS.addVal_inv vE hyj_ne, hyj_eq, addVal_mul vE hπv_ne huj_ne, huj_val, hus_val, add_zero]
        have hv0_def : addVal vE π_v = v₀ := rfl
        linarith [le_abs_self v₀]
      let w : E := (β j - β s) * (u - β s)⁻¹
      have hev_in : (invInPoly s j).eval (u - β s)⁻¹ =
          π_v⁻¹ * (u - β s)⁻¹ * ∑ m ∈ Finset.range M_unif, w ^ m := by
        dsimp only [invInPoly]
        change (Polynomial.evalRingHom (u - β s)⁻¹) _ = _
        rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, w, mul_pow]
        rw [pow_succ]; ring
      have hdiff_eq : (y - α j)⁻¹ - (invInPoly s j).eval (u - β s)⁻¹ = (y - α j)⁻¹ * w ^ M_unif := by
        rw [hev_in, hyj_eq]
        have hgeom := geom_sum_mul_neg w M_unif
        have h1w : 1 - w = (u - β j) * (u - β s)⁻¹ := by dsimp only [w]; field_simp [hus_ne]; ring
        have h1w_ne : 1 - w ≠ 0 := by rw [h1w]; exact mul_ne_zero huj_ne (inv_ne_zero hus_ne)
        have hsum_eq : ∑ m ∈ Finset.range M_unif, w ^ m = (1 - w ^ M_unif) / (1 - w) := eq_div_of_mul_eq h1w_ne hgeom
        rw [hsum_eq, h1w]; field_simp [hπv_ne, huj_ne, hus_ne]; ring
      have hw_ge : HasValGe vE w δ_v := by
        dsimp only [w]
        by_cases h0 : β j - β s = 0
        · rw [h0, zero_mul]; exact Or.inl rfl
        · right
          rw [addVal_mul vE h0 (inv_ne_zero hus_ne), CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero, add_zero]
          exact Finset.min'_le δCands _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h0⟩, rfl⟩⟩)))
      have hdiff_gt : HasValGt vE ((y - α j)⁻¹ - (invInPoly s j).eval (u - β s)⁻¹) (MQ_of j) := by
        rw [hdiff_eq]
        have hm := CoupledAS.hasValGe_mul vE hinv_y_ge (CoupledAS.hasValGe_pow vE hw_ge M_unif)
        rcases hm with h0 | hval
        · exact Or.inl h0
        · right; linarith
      have hinvIn_ge : HasValGe vE ((invInPoly s j).eval (u - β s)⁻¹) (-B_v) := by
        have hrew : (invInPoly s j).eval (u - β s)⁻¹ = (y - α j)⁻¹ - ((y - α j)⁻¹ - (invInPoly s j).eval (u - β s)⁻¹) := by ring
        rw [hrew]
        exact CoupledAS.hasValGe_sub vE hinv_y_ge
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith [hMQ_nn j]) hdiff_gt))
      exact hMQ_spec j _ _ hinv_y_ge hinvIn_ge hdiff_gt
  -- Step 4: Apply `asReduce p` to `P_tot` and each `Q_tot s`!
  let P_red : Polynomial E := asReduce p P_tot
  let Q_red : Fin r → Polynomial E := fun s => asReduce p (Q_tot s)
  let C_vert : E := P_red.coeff 0
  let P_tilde : Polynomial E := P_red - Polynomial.C C_vert
  have hPt_c0 : P_tilde.coeff 0 = 0 := by simp [P_tilde, C_vert]
  have hQr_c0 : ∀ s : Fin r, (Q_red s).coeff 0 = 0 := fun s => by
    dsimp only [Q_red]; rw [asReduce_coeff_zero, hQ_tot_c0 s]
  have hPt_dvd : ∀ d : ℕ, p ∣ d → P_tilde.coeff d = 0 := fun d hd => by
    by_cases hd0 : d = 0
    · subst hd0; exact hPt_c0
    · dsimp only [P_tilde, P_red]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C]
      simp only [hd0, ↓reduceIte, sub_zero]
      exact asReduce_coeff_dvd p P_tot hd0 hd
  have hQr_dvd : ∀ (s : Fin r) (d : ℕ), p ∣ d → (Q_red s).coeff d = 0 := fun s d hd => by
    by_cases hd0 : d = 0
    · subst hd0; exact hQr_c0 s
    · exact asReduce_coeff_dvd p (Q_tot s) hd0 hd
  -- Exact `ASEq p` equivalence between `F(α j₀ + π_v u)` and `C_vert + P_tilde(u) + ∑ Q_red s ((u - β s)⁻¹)`!
  refine ⟨Reps, C_vert, P_tilde, Q_red,
    fun s hs => hβ_ge s (hReps_sub hs),
    hReps_sep, hPt_dvd, hQr_dvd, fun u hu_ge hu_sep hy_ne => ?_⟩
  have h1 : ASEq p (locEvalHomE (E := E) (α j₀ + π_v * u) hy_ne (locMapExt (E := E) F))
      (P_tot.eval u + ∑ s ∈ Reps, (Q_tot s).eval (u - β s)⁻¹) :=
    hHensel_E _ ((val_lt_one_iff_hasValGt_zero vE _).mpr (hunif_approx u hu_ge hu_sep hy_ne))
  have hP_eq : ASEq p (P_tot.eval u) (C_vert + P_tilde.eval u) := by
    have hrew : C_vert + P_tilde.eval u = P_red.eval u := by dsimp only [P_tilde]; simp
    rw [hrew]; exact asReduce_eval_asEq p P_tot u
  have hQ_eq : ASEq p (∑ s ∈ Reps, (Q_tot s).eval (u - β s)⁻¹) (∑ s ∈ Reps, (Q_red s).eval (u - β s)⁻¹) := by
    apply asEq_sum; intro s _; exact asReduce_eval_asEq p (Q_tot s) (u - β s)⁻¹
  have h2 : ASEq p (P_tot.eval u + ∑ s ∈ Reps, (Q_tot s).eval (u - β s)⁻¹)
      (C_vert + P_tilde.eval u + ∑ s ∈ Reps, (Q_red s).eval (u - β s)⁻¹) :=
    asEq_add p hP_eq hQ_eq
  exact asEq_trans p h1 h2

private noncomputable def polyKeepUnit {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (R : Polynomial E) : Polynomial E := by
  classical
  exact ∑ d ∈ R.support, if addVal vE (R.coeff d) = 0 then Polynomial.monomial d (R.coeff d) else 0

private lemma polyKeepUnit_coeff {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (R : Polynomial E) (d : ℕ) :
    letI := Classical.decEq E; letI := Classical.decEq ℝ
    (polyKeepUnit vE R).coeff d = if R.coeff d ≠ 0 ∧ addVal vE (R.coeff d) = 0 then R.coeff d else 0 := by
  classical
  unfold polyKeepUnit; rw [coeff_finset_sum]
  by_cases hmem : d ∈ R.support
  · rw [Finset.sum_eq_single d]
    · have hd_ne : R.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hmem
      split_ifs with h1 h2 h2
      · rw [Polynomial.coeff_monomial_same]
      · exact (h2 ⟨hd_ne, h1⟩).elim
      · exact (h1 h2.2).elim
      · simp
    · intro k _ hkd
      split_ifs
      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hkd)]
      · simp
    · intro h; exact (h hmem).elim
  · have hd0 : R.coeff d = 0 := Polynomial.notMem_support_iff.mp hmem
    simp only [hd0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    apply Finset.sum_eq_zero; intro k hk
    have hkd : k ≠ d := fun h => hmem (h ▸ hk)
    split_ifs
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hkd)]
    · simp

private lemma poly_mul_int {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (A B : Polynomial E)
    (hA : ∀ d, HasValGe vE (A.coeff d) 0) (hB : ∀ d, HasValGe vE (B.coeff d) 0) :
    ∀ d, HasValGe vE ((A * B).coeff d) 0 := fun d => by
  rw [Polynomial.coeff_mul]
  apply hasValGe_sum; intro x _
  have hm := CoupledAS.hasValGe_mul vE (hA x.1) (hB x.2); rwa [add_zero] at hm

private lemma poly_pow_int {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (A : Polynomial E) (m : ℕ)
    (hA : ∀ d, HasValGe vE (A.coeff d) 0) :
    ∀ d, HasValGe vE ((A ^ m).coeff d) 0 := by
  induction m with
  | zero =>
    intro d; rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact Or.inr (le_of_eq (addVal_one vE).symm)
    · exact Or.inl rfl
  | succ m ihm => rw [pow_succ]; exact poly_mul_int vE _ _ ihm hA

private lemma poly_prod_int {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) {ι : Type*} (S : Finset ι) (g : ι → Polynomial E)
    (hg : ∀ i ∈ S, ∀ d, HasValGe vE ((g i).coeff d) 0) :
    ∀ d, HasValGe vE ((∏ i ∈ S, g i).coeff d) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro d; rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact Or.inr (le_of_eq (addVal_one vE).symm)
    · exact Or.inl rfl
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact poly_mul_int vE _ _ (hg a (Finset.mem_insert_self a S))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma nat_hasValGe_zero {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (m : ℕ) : HasValGe vE (m : E) 0 := by
  induction m with
  | zero => simp [HasValGe]
  | succ m ihm =>
    rw [Nat.cast_succ]; exact CoupledAS.hasValGe_add vE ihm (Or.inr (le_of_eq (addVal_one vE).symm))

private lemma nat_addVal_zero_of_not_dvd {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (p : ℕ) [Fact p.Prime] [CharP E p]
    (m : ℕ) (hnd : ¬ p ∣ m) : (m : E) ≠ 0 ∧ addVal vE (m : E) = 0 := by
  have hne : (m : E) ≠ 0 := fun h0 => hnd ((CharP.cast_eq_zero_iff E p m).mp h0)
  have hge := (nat_hasValGe_zero vE m).resolve_left hne
  have hpow : ∀ k : ℕ, ((k : E)) ^ p = (k : E) := fun k => by
    induction k with
    | zero => simp [zero_pow (Fact.out : Nat.Prime p).ne_zero]
    | succ k ihk => rw [Nat.cast_succ, add_pow_char, ihk, one_pow]
  have hp_val : (p : ℝ) * addVal vE (m : E) = addVal vE (m : E) := by
    rw [← CoupledAS.addVal_pow vE hne p, hpow m]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  exact ⟨hne, by nlinarith⟩

/-- Helper 4.3b: Given integral `P_star, Q_star s ∈ 𝒪_E[·]` with `p ∣ d → coeff d = 0` and at least
one coefficient equal to `1` (`addVal = 0`), produces a FINITE set `Bad : Finset E` such that for
every `u₀ ∈ 𝒪_E` avoiding `Bad` and `{β s | s ∈ Reps}` mod `𝔪_E`, the exact first derivative
`a1_star(u₀)` of `P_star(U) + ∑ Q_star s ((U - β s)⁻¹)` is a unit (`addVal = 0`)! -/
private lemma vertex_sphere_deriv_bad_balls
    {E : Type*} [Field E] (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP E p]
    {r : ℕ} (Reps : Finset (Fin r)) (β : Fin r → E)
    (hβ_ge : ∀ s ∈ Reps, HasValGe vE (β s) 0)
    (hReps_sep : ∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → β s₁ - β s₂ ≠ 0 ∧ addVal vE (β s₁ - β s₂) = 0)
    (P_star : Polynomial E) (Q_star : Fin r → Polynomial E)
    (hPstar_int : ∀ d, HasValGe vE (P_star.coeff d) 0)
    (hQstar_int : ∀ s ∈ Reps, ∀ d, HasValGe vE ((Q_star s).coeff d) 0)
    (hPstar_dvd : ∀ d, p ∣ d → P_star.coeff d = 0)
    (hQstar_dvd : ∀ s d, p ∣ d → (Q_star s).coeff d = 0)
    (hunit_att : (∃ d, P_star.coeff d = 1) ∨ (∃ s ∈ Reps, ∃ d, (Q_star s).coeff d = 1)) :
    ∃ Bad : Finset E, ∀ u₀ : E, HasValGe vE u₀ 0 →
      (∀ s ∈ Reps, u₀ - β s ≠ 0 ∧ addVal vE (u₀ - β s) = 0) →
      (∀ b ∈ Bad, ¬ HasValGt vE (u₀ - b) 0) →
      let a1_star : E := (Polynomial.derivative P_star).eval u₀ -
        ∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)
      a1_star ≠ 0 ∧ addVal vE a1_star = 0 := by
  classical
  -- Drop all `𝔪_E` coefficients (keep ONLY exact valuation-0 units) to form `P_dom` and `Q_dom s`!
  set P_dom : Polynomial E := polyKeepUnit vE P_star
  set Q_dom : Fin r → Polynomial E := fun s => polyKeepUnit vE (Q_star s)
  have hPdom_dvd : ∀ d, p ∣ d → P_dom.coeff d = 0 := fun d hd => by
    dsimp only [P_dom]; rw [polyKeepUnit_coeff]; split_ifs with h
    · exfalso; exact h.1 (hPstar_dvd d hd)
    · rfl
  have hQdom_dvd : ∀ s d, p ∣ d → (Q_dom s).coeff d = 0 := fun s d hd => by
    dsimp only [Q_dom]; rw [polyKeepUnit_coeff]; split_ifs with h
    · exfalso; exact h.1 (hQstar_dvd s d hd)
    · rfl
  have hPdom_unit : ∀ d, P_dom.coeff d ≠ 0 → addVal vE (P_dom.coeff d) = 0 := fun d hd => by
    dsimp only [P_dom] at hd ⊢; rw [polyKeepUnit_coeff] at hd ⊢; split_ifs at hd ⊢ with h
    · exact h.2
    · exact (hd rfl).elim
  have hQdom_unit : ∀ s d, (Q_dom s).coeff d ≠ 0 → addVal vE ((Q_dom s).coeff d) = 0 := fun s d hd => by
    dsimp only [Q_dom] at hd ⊢; rw [polyKeepUnit_coeff] at hd ⊢; split_ifs at hd ⊢ with h
    · exact h.2
    · exact (hd rfl).elim
  have hPdiff_gt : ∀ d, HasValGt vE ((P_star - P_dom).coeff d) 0 := fun d => by
    dsimp only [P_dom]; rw [Polynomial.coeff_sub, polyKeepUnit_coeff]
    split_ifs with h
    · rw [sub_self]; exact Or.inl rfl
    · rw [sub_zero]
      by_cases hc0 : P_star.coeff d = 0
      · exact Or.inl hc0
      · right
        have hge := (hPstar_int d).resolve_left hc0
        exact lt_of_le_of_ne hge (Ne.symm fun h0 => h ⟨hc0, h0⟩)
  have hQdiff_gt : ∀ s ∈ Reps, ∀ d, HasValGt vE ((Q_star s - Q_dom s).coeff d) 0 := fun s hs d => by
    dsimp only [Q_dom]; rw [Polynomial.coeff_sub, polyKeepUnit_coeff]
    split_ifs with h
    · rw [sub_self]; exact Or.inl rfl
    · rw [sub_zero]
      by_cases hc0 : (Q_star s).coeff d = 0
      · exact Or.inl hc0
      · right
        have hge := (hQstar_int s hs d).resolve_left hc0
        exact lt_of_le_of_ne hge (Ne.symm fun h0 => h ⟨hc0, h0⟩)
  have hdom_nonempty : P_dom ≠ 0 ∨ ∃ s ∈ Reps, Q_dom s ≠ 0 := by
    rcases hunit_att with ⟨d, hd_eq⟩ | ⟨s, hs, d, hd_eq⟩
    · left; intro h0
      have hc : P_dom.coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
      dsimp only [P_dom] at hc; rw [polyKeepUnit_coeff, hd_eq] at hc
      simp [one_ne_zero, addVal_one vE] at hc
    · right; refine ⟨s, hs, fun h0 => ?_⟩
      have hc : (Q_dom s).coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
      dsimp only [Q_dom] at hc; rw [polyKeepUnit_coeff, hd_eq] at hc
      simp [one_ne_zero, addVal_one vE] at hc
  set S_act : Finset (Fin r) := Reps.filter fun s => Q_dom s ≠ 0
  set D_of : Fin r → ℕ := fun s => (Q_dom s).natDegree
  set W_poly : Polynomial E := ∏ s ∈ S_act, (Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1)
  set N_star : Polynomial E :=
    Polynomial.derivative P_dom * W_poly -
    ∑ s ∈ S_act,
      (∑ d ∈ (Q_dom s).support,
        Polynomial.C ((d : E) * (Q_dom s).coeff d) * (Polynomial.X - Polynomial.C (β s)) ^ (D_of s - d)) *
      ∏ s' ∈ S_act.erase s, (Polynomial.X - Polynomial.C (β s')) ^ (D_of s' + 1)
  have hXsub_int : ∀ s ∈ Reps, ∀ d, HasValGe vE ((Polynomial.X - Polynomial.C (β s)).coeff d) 0 := fun s hs d => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    apply CoupledAS.hasValGe_sub vE
    · split_ifs
      · exact Or.inr (le_of_eq (addVal_one vE).symm)
      · exact Or.inl rfl
    · split_ifs
      · exact hβ_ge s hs
      · exact Or.inl rfl
  have hSact_sub : ∀ s ∈ S_act, s ∈ Reps := fun s hs => by
    change s ∈ Reps.filter _ at hs; exact (Finset.mem_filter.mp hs).1
  have hSact_ne : ∀ s ∈ S_act, Q_dom s ≠ 0 := fun s hs => by
    change s ∈ Reps.filter _ at hs; exact (Finset.mem_filter.mp hs).2
  have hW_int : ∀ d, HasValGe vE (W_poly.coeff d) 0 :=
    poly_prod_int vE S_act (fun s => (Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1))
      (fun s hs => poly_pow_int vE (Polynomial.X - Polynomial.C (β s)) (D_of s + 1) (hXsub_int s (hSact_sub s hs)))
  have hPdom_der_int : ∀ k, HasValGe vE ((Polynomial.derivative P_dom).coeff k) 0 := fun k => by
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
    have hPd : HasValGe vE (P_dom.coeff (k + 1)) 0 := by
      by_cases hc0 : P_dom.coeff (k + 1) = 0
      · exact Or.inl hc0
      · exact Or.inr (le_of_eq (hPdom_unit _ hc0).symm)
    have hm := CoupledAS.hasValGe_mul vE hPd (nat_hasValGe_zero vE (k + 1)); rwa [add_zero] at hm
  have hN_int : ∀ d, HasValGe vE (N_star.coeff d) 0 := fun d => by
    dsimp only [N_star]
    rw [Polynomial.coeff_sub]
    apply CoupledAS.hasValGe_sub vE (poly_mul_int vE _ _ hPdom_der_int hW_int d)
    rw [coeff_finset_sum]; apply hasValGe_sum; intro s hs
    apply poly_mul_int vE _ _
    · intro k; rw [coeff_finset_sum]; apply hasValGe_sum; intro m _
      rw [Polynomial.coeff_C_mul]
      have hQd : HasValGe vE ((Q_dom s).coeff m) 0 := by
        by_cases hc0 : (Q_dom s).coeff m = 0
        · exact Or.inl hc0
        · exact Or.inr (le_of_eq (hQdom_unit s m hc0).symm)
      have hm1 := CoupledAS.hasValGe_mul vE (nat_hasValGe_zero vE m) hQd; rw [add_zero] at hm1
      have hm2 := CoupledAS.hasValGe_mul vE hm1
        (poly_pow_int vE (Polynomial.X - Polynomial.C (β s)) (D_of s - m) (hXsub_int s (hSact_sub s hs)) k)
      rwa [add_zero] at hm2
    · exact poly_prod_int vE (S_act.erase s) (fun s' => (Polynomial.X - Polynomial.C (β s')) ^ (D_of s' + 1))
        (fun s' hs' => poly_pow_int vE (Polynomial.X - Polynomial.C (β s')) (D_of s' + 1)
          (hXsub_int s' (hSact_sub s' (Finset.mem_erase.mp hs').2)))
  have hN_unit : ∃ d, N_star.coeff d ≠ 0 ∧ addVal vE (N_star.coeff d) = 0 := by
    by_contra hno; push Not at hno
    have hN_gt : ∀ d, HasValGt vE (N_star.coeff d) 0 := fun d => by
      by_cases hc0 : N_star.coeff d = 0
      · exact Or.inl hc0
      · right; exact lt_of_le_of_ne ((hN_int d).resolve_left hc0) (Ne.symm (hno d hc0))
    by_cases hS : S_act.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hS
      have hs₀_rep : s₀ ∈ Reps := hSact_sub s₀ hs₀
      have hQ0_ne : Q_dom s₀ ≠ 0 := hSact_ne s₀ hs₀
      have hD0_lc : (Q_dom s₀).coeff (D_of s₀) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0_ne
      have hD0_ndvd : ¬ p ∣ D_of s₀ := fun hdvd => hD0_lc (hQdom_dvd s₀ _ hdvd)
      have hN_ev_s0 : N_star.eval (β s₀) =
          -((D_of s₀ : E) * (Q_dom s₀).coeff (D_of s₀) *
            ∏ s' ∈ S_act.erase s₀, (β s₀ - β s') ^ (D_of s' + 1)) := by
        dsimp only [N_star, W_poly]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod]
        have hW0 : ∏ s ∈ S_act, ((Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1)).eval (β s₀) = 0 :=
          Finset.prod_eq_zero hs₀ (by simp [zero_pow (Nat.succ_ne_zero _)])
        rw [hW0, mul_zero, zero_sub]; congr 1
        change (Polynomial.evalRingHom (β s₀)) _ = _
        rw [map_sum, Finset.sum_eq_single s₀]
        · rw [map_mul, map_sum, map_prod]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
          congr 1
          have hD0_mem : D_of s₀ ∈ (Q_dom s₀).support := Polynomial.mem_support_iff.mpr hD0_lc
          rw [Finset.sum_eq_single (D_of s₀)]
          · simp
          · intro d hd hdne
            have hd_le : d ≤ D_of s₀ := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hd)
            have hpos : D_of s₀ - d ≠ 0 := by omega
            simp [zero_pow hpos]
          · intro h; exact (h hD0_mem).elim
        · intro s _ hsne
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          have h0 : ∏ s' ∈ S_act.erase s, (β s₀ - β s') ^ (D_of s' + 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hsne, hs₀⟩) (by simp [zero_pow (Nat.succ_ne_zero _)])
          rw [h0, mul_zero]
        · intro h; exact (h hs₀).elim
      have hprod_unit : (∏ s' ∈ S_act.erase s₀, (β s₀ - β s') ^ (D_of s' + 1)) ≠ 0 ∧
          addVal vE (∏ s' ∈ S_act.erase s₀, (β s₀ - β s') ^ (D_of s' + 1)) = 0 := by
        have hind : ∀ T : Finset (Fin r), (∀ s' ∈ T, s' ∈ Reps ∧ s' ≠ s₀) →
            (∏ s' ∈ T, (β s₀ - β s') ^ (D_of s' + 1)) ≠ 0 ∧
            addVal vE (∏ s' ∈ T, (β s₀ - β s') ^ (D_of s' + 1)) = 0 := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; exact ⟨one_ne_zero, addVal_one vE⟩
          | insert a T ha ih =>
            intro hT
            rw [Finset.prod_insert ha]
            have ⟨ha_rep, ha_ne⟩ := hT a (Finset.mem_insert_self a T)
            have ⟨hd_ne, hd_val⟩ := hReps_sep s₀ hs₀_rep a ha_rep ha_ne.symm
            have ⟨hT_ne, hT_val⟩ := ih fun s' hs' => hT s' (Finset.mem_insert_of_mem hs')
            refine ⟨mul_ne_zero (pow_ne_zero _ hd_ne) hT_ne, ?_⟩
            rw [addVal_mul vE (pow_ne_zero _ hd_ne) hT_ne, CoupledAS.addVal_pow vE hd_ne, hd_val, hT_val]; ring
        exact hind (S_act.erase s₀) fun s' hs' =>
          ⟨hSact_sub s' (Finset.mem_erase.mp hs').2, (Finset.mem_erase.mp hs').1⟩
      have ⟨hD_ne, hD_val⟩ := nat_addVal_zero_of_not_dvd vE p (D_of s₀) hD0_ndvd
      have hlc_val := hQdom_unit s₀ (D_of s₀) hD0_lc
      have hEv_ne : N_star.eval (β s₀) ≠ 0 := by
        rw [hN_ev_s0]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hD_ne hD0_lc) hprod_unit.1)
      have hEv_val : addVal vE (N_star.eval (β s₀)) = 0 := by
        rw [hN_ev_s0, CoupledAS.addVal_neg, addVal_mul vE (mul_ne_zero hD_ne hD0_lc) hprod_unit.1,
          addVal_mul vE hD_ne hD0_lc, hD_val, hlc_val, hprod_unit.2]; ring
      have hEv_gt : HasValGt vE (N_star.eval (β s₀)) 0 := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        apply hasValGt_sum; intro d _
        have hm := hasValGt_mul_of_gt_ge vE (hN_gt d)
          (by simpa using CoupledAS.hasValGe_pow vE (hβ_ge s₀ hs₀_rep) d)
        rwa [add_zero] at hm
      have hpos := hEv_gt.resolve_left hEv_ne; linarith
    · have hS_empty : S_act = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hPdom_ne : P_dom ≠ 0 := hdom_nonempty.resolve_right fun ⟨s, hs, hq⟩ =>
        (Finset.notMem_empty s) (hS_empty ▸ Finset.mem_filter.mpr ⟨hs, hq⟩)
      have hN_eq : N_star = Polynomial.derivative P_dom := by
        dsimp only [N_star, W_poly]; rw [hS_empty]; simp
      set d₀ := P_dom.natDegree
      have hd₀_lc : P_dom.coeff d₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPdom_ne
      have hd₀_ndvd : ¬ p ∣ d₀ := fun hdvd => hd₀_lc (hPdom_dvd d₀ hdvd)
      have hd₀_pos : 1 ≤ d₀ := by
        by_contra hlt; have : d₀ = 0 := by omega
        exact hd₀_ndvd (this ▸ dvd_zero p)
      have hc_eq : N_star.coeff (d₀ - 1) = P_dom.coeff d₀ * (d₀ : E) := by
        rw [hN_eq, Polynomial.coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd₀_pos]
      have ⟨hdu_ne, hdu_val⟩ := nat_addVal_zero_of_not_dvd vE p d₀ hd₀_ndvd
      have hne : N_star.coeff (d₀ - 1) ≠ 0 := by rw [hc_eq]; exact mul_ne_zero hd₀_lc hdu_ne
      have hval : addVal vE (N_star.coeff (d₀ - 1)) = 0 := by
        rw [hc_eq, addVal_mul vE hd₀_lc hdu_ne, hPdom_unit d₀ hd₀_lc, hdu_val, add_zero]
      have hpos := (hN_gt (d₀ - 1)).resolve_left hne; linarith
  obtain ⟨Bad, hBad⟩ := exists_finite_bad_balls_of_gauss_unit vE N_star hN_int hN_unit
  refine ⟨Bad, fun u₀ hu0_ge hu0_sep hnot_bad => ?_⟩
  have hN_u0_not_gt : ¬ HasValGt vE (N_star.eval u₀) 0 := fun hgt => by
    obtain ⟨b, hb_mem, hb_gt⟩ := hBad u₀ hu0_ge hgt
    exact hnot_bad b hb_mem hb_gt
  have hN_u0_ge : HasValGe vE (N_star.eval u₀) 0 := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; apply hasValGe_sum; intro d _
    have hm := CoupledAS.hasValGe_mul vE (hN_int d) (by simpa using CoupledAS.hasValGe_pow vE hu0_ge d)
    rwa [add_zero] at hm
  have hN_u0_ne : N_star.eval u₀ ≠ 0 := fun h0 => hN_u0_not_gt (Or.inl h0)
  have hN_u0_val : addVal vE (N_star.eval u₀) = 0 :=
    le_antisymm (not_lt.mp fun hgt => hN_u0_not_gt (Or.inr hgt)) (hN_u0_ge.resolve_left hN_u0_ne)
  have hW_u0 : W_poly.eval u₀ ≠ 0 ∧ addVal vE (W_poly.eval u₀) = 0 := by
    dsimp only [W_poly]; rw [Polynomial.eval_prod]
    have hind : ∀ T : Finset (Fin r), (∀ s ∈ T, s ∈ Reps) →
        (∏ s ∈ T, ((Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1)).eval u₀) ≠ 0 ∧
        addVal vE (∏ s ∈ T, ((Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1)).eval u₀) = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact ⟨one_ne_zero, addVal_one vE⟩
      | insert a T ha ih =>
        intro hT; rw [Finset.prod_insert ha]
        have ⟨ha_ne, ha_val⟩ := hu0_sep a (hT a (Finset.mem_insert_self a T))
        have ⟨hT_ne, hT_val⟩ := ih fun s hs => hT s (Finset.mem_insert_of_mem hs)
        have ha_ev : ((Polynomial.X - Polynomial.C (β a)) ^ (D_of a + 1)).eval u₀ = (u₀ - β a) ^ (D_of a + 1) := by simp
        rw [ha_ev]
        refine ⟨mul_ne_zero (pow_ne_zero _ ha_ne) hT_ne, ?_⟩
        rw [addVal_mul vE (pow_ne_zero _ ha_ne) hT_ne, CoupledAS.addVal_pow vE ha_ne, ha_val, hT_val]; ring
    exact hind S_act fun s hs => hSact_sub s hs
  let a1_dom : E := (Polynomial.derivative P_dom).eval u₀ -
    ∑ s ∈ S_act, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)
  have ha1_dom_eq : a1_dom = N_star.eval u₀ / W_poly.eval u₀ := by
    rw [eq_div_iff hW_u0.1]
    dsimp only [a1_dom, N_star]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, sub_mul]; congr 1
    change (∑ s ∈ S_act, _) * W_poly.eval u₀ = (Polynomial.evalRingHom u₀) _
    rw [Finset.sum_mul, map_sum]; apply Finset.sum_congr rfl; intro s hs
    have hW_split : W_poly.eval u₀ =
        (u₀ - β s) ^ (D_of s + 1) * ∏ s' ∈ S_act.erase s, (u₀ - β s') ^ (D_of s' + 1) := by
      dsimp only [W_poly]; rw [Polynomial.eval_prod, ← Finset.mul_prod_erase S_act _ hs]
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [map_mul, map_sum, map_prod]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hW_split, ← mul_assoc]; congr 1
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d hd
    have ⟨hus_ne, _⟩ := hu0_sep s (hSact_sub s hs)
    have hd_le : d ≤ D_of s := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hd)
    have hexp : D_of s + 1 = (D_of s - d) + (d + 1) := by omega
    rw [hexp, pow_add, inv_pow]; field_simp [hus_ne]; ring
  have ha1_dom_ne : a1_dom ≠ 0 := by rw [ha1_dom_eq]; exact div_ne_zero hN_u0_ne hW_u0.1
  have ha1_dom_val : addVal vE a1_dom = 0 := by
    rw [ha1_dom_eq, div_eq_mul_inv, addVal_mul vE hN_u0_ne (inv_ne_zero hW_u0.1),
      CoupledAS.addVal_inv vE hW_u0.1, hN_u0_val, hW_u0.2]; ring
  let a1_star : E := (Polynomial.derivative P_star).eval u₀ -
    ∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)
  have ha1_diff_gt : HasValGt vE (a1_star - a1_dom) 0 := by
    have hP_diff_gt : HasValGt vE ((Polynomial.derivative P_star).eval u₀ - (Polynomial.derivative P_dom).eval u₀) 0 := by
      rw [← Polynomial.eval_sub, ← map_sub Polynomial.derivative, Polynomial.eval_eq_sum, Polynomial.sum_def]
      apply hasValGt_sum; intro d _
      rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
      have hm1 := hasValGt_mul_of_gt_ge vE (hPdiff_gt (d + 1)) (nat_hasValGe_zero vE (d + 1)); rw [add_zero] at hm1
      have hp := CoupledAS.hasValGe_pow vE hu0_ge d; rw [mul_zero] at hp
      have hm2 := hasValGt_mul_of_gt_ge vE hm1 hp
      rwa [add_zero] at hm2
    have hQ_diff_gt : HasValGt vE (
        (∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) -
        (∑ s ∈ S_act, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1))) 0 := by
      have hSact_sum : ∑ s ∈ S_act, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1) =
          ∑ s ∈ Reps, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1) := by
        dsimp only [S_act]
        exact Finset.sum_subset (Finset.filter_subset _ Reps) fun s hs_rep hs => by
          have hq0 : Q_dom s = 0 := by by_contra hne; exact hs (Finset.mem_filter.mpr ⟨hs_rep, hne⟩)
          rw [hq0, Polynomial.support_zero, Finset.sum_empty]
      rw [hSact_sum, ← Finset.sum_sub_distrib]
      apply hasValGt_sum; intro s hs
      have hsupp_sub : (Q_dom s).support ⊆ (Q_star s).support := fun d hd => by
        dsimp only [Q_dom] at hd; rw [Polynomial.mem_support_iff, polyKeepUnit_coeff] at hd
        split_ifs at hd with h
        · exact Polynomial.mem_support_iff.mpr h.1
        · exact (hd rfl).elim
      have hsub_inner : (∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) -
          (∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) =
          ∑ d ∈ (Q_star s).support, (d : E) * ((Q_star s - Q_dom s).coeff d) * ((u₀ - β s)⁻¹) ^ (d + 1) := by
        have h1 : ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1) =
            ∑ d ∈ (Q_star s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1) :=
          Finset.sum_subset hsupp_sub fun d _ hd => by rw [Polynomial.notMem_support_iff.mp hd]; ring
        rw [h1, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro d _
        rw [Polynomial.coeff_sub]; ring
      rw [hsub_inner]; apply hasValGt_sum; intro d _
      have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
      have hinv_ge : HasValGe vE ((u₀ - β s)⁻¹) 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero])
      have hm1 := hasValGt_mul_of_ge_gt vE (nat_hasValGe_zero vE d) (hQdiff_gt s hs d); rw [zero_add] at hm1
      have hp := CoupledAS.hasValGe_pow vE hinv_ge (d + 1); rw [mul_zero] at hp
      have hm2 := hasValGt_mul_of_gt_ge vE hm1 hp
      rwa [add_zero] at hm2
    have hrew : a1_star - a1_dom =
        ((Polynomial.derivative P_star).eval u₀ - (Polynomial.derivative P_dom).eval u₀) -
        ((∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) -
         (∑ s ∈ S_act, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1))) := by
      dsimp only [a1_star, a1_dom]; ring
    rw [hrew]; exact hasValGt_sub vE hP_diff_gt hQ_diff_gt
  have ha1_rew : a1_star = a1_dom + (a1_star - a1_dom) := by ring
  have ⟨ha1_star_ne, ha1_star_val⟩ := addVal_add_eq_of_hasValGt vE ha1_dom_ne (y := a1_star - a1_dom) (by rw [ha1_dom_val]; exact ha1_diff_gt)
  rw [← ha1_rew] at ha1_star_ne ha1_star_val
  rw [ha1_dom_val] at ha1_star_val
  exact ⟨ha1_star_ne, ha1_star_val⟩

/-- Helper 4.3c: Given a point `x₀` on the vertex sphere where the rescaled first derivative `a1_star`
is a valuation-0 unit and `addVal vE γ = -lam < 0`, strict dominance at `m = 1` contradicts `W_1`-collapse! -/
private lemma vertex_sphere_neg_coeff_contradiction [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    {r : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Localization.Away G) (j₀ : Fin r) (π_v : E) (hπv_ne : π_v ≠ 0)
    (Reps : Finset (Fin r)) (C_vert : E) (P_tilde : Polynomial E) (Q_red : Fin r → Polynomial E)
    (hQr_c0 : ∀ s : Fin r, (Q_red s).coeff 0 = 0)
    (hF_asEq_H : ∀ (u : E), HasValGe vE u 0 →
      (∀ s ∈ Reps, u - (α s - α j₀) / π_v ≠ 0 ∧ addVal vE (u - (α s - α j₀) / π_v) = 0) →
      ∀ (hy_ne : (G.map (algebraMap L E)).eval (α j₀ + π_v * u) ≠ 0),
      ASEq p (locEvalHomE (E := E) (α j₀ + π_v * u) hy_ne (locMapExt (E := E) F))
             (C_vert + P_tilde.eval u + ∑ s ∈ Reps, (Q_red s).eval (u - (α s - α j₀) / π_v)⁻¹))
    (γ : E) (hγ_ne : γ ≠ 0) (hγ_lt : addVal vE γ < 0)
    (hPstar_int : ∀ d, HasValGe vE ((Polynomial.C γ⁻¹ * P_tilde).coeff d) 0)
    (hQstar_int : ∀ s ∈ Reps, ∀ d, HasValGe vE ((Polynomial.C γ⁻¹ * Q_red s).coeff d) 0)
    {x₀ : L} (hx₀ : G.eval x₀ ≠ 0)
    (hrad_eq : addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀)
    (hv0_eq : addVal vE (algebraMap L E x₀ - α j₀) = addVal vE π_v)
    (hcol_L : ∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
      ASEq p (locEvalHom x (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1 F)
             (locEvalHom x₀ hx₀ F))
    (hu0_ge : HasValGe vE ((algebraMap L E x₀ - α j₀) / π_v) 0)
    (hu0_sep : ∀ s ∈ Reps, (algebraMap L E x₀ - α j₀) / π_v - (α s - α j₀) / π_v ≠ 0 ∧
      addVal vE ((algebraMap L E x₀ - α j₀) / π_v - (α s - α j₀) / π_v) = 0)
    (ha1_unit :
      let u₀ := (algebraMap L E x₀ - α j₀) / π_v
      let a1_star : E := (Polynomial.derivative (Polynomial.C γ⁻¹ * P_tilde)).eval u₀ -
        ∑ s ∈ Reps, ∑ d ∈ (Polynomial.C γ⁻¹ * Q_red s).support,
          (d : E) * (Polynomial.C γ⁻¹ * Q_red s).coeff d * ((u₀ - (α s - α j₀) / π_v)⁻¹) ^ (d + 1)
      a1_star ≠ 0 ∧ addVal vE a1_star = 0) : False := by
  classical
  set β : Fin r → E := fun s => (α s - α j₀) / π_v
  set u₀ : E := (algebraMap L E x₀ - α j₀) / π_v
  set lam : ℝ := -addVal vE γ
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hγ_val : addVal vE γ = -lam := by dsimp only [lam]; ring
  let P_star : Polynomial E := Polynomial.C γ⁻¹ * P_tilde
  let Q_star : Fin r → Polynomial E := fun s => Polynomial.C γ⁻¹ * Q_red s
  let a1_star : E := (Polynomial.derivative P_star).eval u₀ -
    ∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)
  have ha1_star_ne : a1_star ≠ 0 := ha1_unit.1
  have ha1_star_val : addVal vE a1_star = 0 := ha1_unit.2
  have hpoly_mul_int : ∀ A B : Polynomial E,
      (∀ d, HasValGe vE (A.coeff d) 0) → (∀ d, HasValGe vE (B.coeff d) 0) →
      ∀ d, HasValGe vE ((A * B).coeff d) 0 := fun A B hA hB d => by
    rw [Polynomial.coeff_mul]
    apply hasValGe_sum; intro x _
    have hm := CoupledAS.hasValGe_mul vE (hA x.1) (hB x.2); rwa [add_zero] at hm
  have hpoly_pow_int : ∀ (A : Polynomial E) (m : ℕ),
      (∀ d, HasValGe vE (A.coeff d) 0) → ∀ d, HasValGe vE ((A ^ m).coeff d) 0 := fun A m hA => by
    induction m with
    | zero =>
      intro d; rw [pow_zero, Polynomial.coeff_one]
      split_ifs
      · exact Or.inr (le_of_eq (addVal_one vE).symm)
      · exact Or.inl rfl
    | succ m ihm => rw [pow_succ]; exact hpoly_mul_int _ _ ihm hA
  set ε_w : ℝ := lam / 2
  have hεw_pos : 0 < ε_w := by dsimp only [ε_w]; linarith
  let geom_s : Fin r → Polynomial E := fun s =>
    ∑ m ∈ Finset.range 3, Polynomial.C ((u₀ - β s)⁻¹ * (-(u₀ - β s)⁻¹) ^ m) * Polynomial.X ^ m
  let T_star : Polynomial E :=
    shiftPoly P_star u₀ + ∑ s ∈ Reps, (Q_star s).comp (geom_s s)
  let T_w : Polynomial E := Polynomial.C C_vert + Polynomial.C γ * T_star
  have hTstar_int : ∀ m, HasValGe vE (T_star.coeff m) 0 := by
    have hshift_int : ∀ m, HasValGe vE ((shiftPoly P_star u₀).coeff m) 0 := by
      dsimp only [shiftPoly]
      rw [P_star.as_sum_support, Polynomial.sum_comp]
      intro m; rw [coeff_finset_sum]; apply hasValGe_sum; intro d _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul]
      have hp := hpoly_pow_int (Polynomial.C u₀ + Polynomial.X) d (fun k => by
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
        apply CoupledAS.hasValGe_add vE
        · split_ifs
          · exact hu0_ge
          · exact Or.inl rfl
        · split_ifs
          · exact Or.inr (le_of_eq (addVal_one vE).symm)
          · exact Or.inl rfl) m
      have hm := CoupledAS.hasValGe_mul vE (hPstar_int d) hp; rwa [add_zero] at hm
    have hgeom_int : ∀ s ∈ Reps, ∀ m, HasValGe vE ((geom_s s).coeff m) 0 := fun s hs m => by
      dsimp only [geom_s]; rw [coeff_finset_sum]; apply hasValGe_sum; intro j _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · rw [mul_one]
        have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
        have hinv_ge : HasValGe vE (u₀ - β s)⁻¹ 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero])
        have hp := CoupledAS.hasValGe_pow vE (CoupledAS.hasValGe_neg vE hinv_ge) j; rw [mul_zero] at hp
        have hm1 := CoupledAS.hasValGe_mul vE hinv_ge hp
        rwa [add_zero] at hm1
      · rw [mul_zero]; exact Or.inl rfl
    intro m; dsimp only [T_star]
    rw [Polynomial.coeff_add, coeff_finset_sum]
    apply CoupledAS.hasValGe_add vE (hshift_int m)
    apply hasValGe_sum; intro s hs
    rw [(Q_star s).as_sum_support, Polynomial.sum_comp, coeff_finset_sum]
    apply hasValGe_sum; intro d _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
    have hm := CoupledAS.hasValGe_mul vE (hQstar_int s hs d) (hpoly_pow_int _ d (hgeom_int s hs) m)
    rwa [add_zero] at hm
  have hTstar_c1 : T_star.coeff 1 = a1_star := by
    dsimp only [T_star, a1_star]
    rw [Polynomial.coeff_add, coeff_finset_sum]
    have hP1 : (shiftPoly P_star u₀).coeff 1 = (Polynomial.derivative P_star).eval u₀ := by
      have h1 : ∀ R : Polynomial E, R.coeff 1 = (Polynomial.derivative R).eval 0 := fun R => by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [h1 (shiftPoly P_star u₀)]
      dsimp only [shiftPoly]
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_X, zero_add, one_mul, Polynomial.eval_comp]; simp
    have hQ1 : ∀ s ∈ Reps, ((Q_star s).comp (geom_s s)).coeff 1 =
        -(∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) := fun s _ => by
      have h1 : ∀ R : Polynomial E, R.coeff 1 = (Polynomial.derivative R).eval 0 := fun R => by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [h1, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
      have hg0 : (geom_s s).eval 0 = (u₀ - β s)⁻¹ := by
        dsimp only [geom_s]; change (Polynomial.evalRingHom 0) _ = _
        rw [map_sum, Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0; simp [zero_pow hm0]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      have hdg0 : (Polynomial.derivative (geom_s s)).eval 0 = -((u₀ - β s)⁻¹ ^ 2) := by
        rw [← h1 (geom_s s)]; dsimp only [geom_s]; rw [coeff_finset_sum, Finset.sum_eq_single 1]
        · simp [pow_two]
        · intro m _ hm1
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp only [Ne.symm hm1, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      rw [hg0, hdg0]
      have hgen : ∀ R : Polynomial E,
          (Polynomial.derivative R).eval (u₀ - β s)⁻¹ =
          ∑ d ∈ R.support, (d : E) * R.coeff d * (u₀ - β s)⁻¹ ^ (d - 1) := fun R => by
        conv_lhs => rw [R.as_sum_support, map_sum]
        change (Polynomial.evalRingHom (u₀ - β s)⁻¹) _ = _
        rw [map_sum]; apply Finset.sum_congr rfl; intro d _
        rw [Polynomial.derivative_monomial]
        cases d with
        | zero => simp
        | succ d =>
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Nat.add_sub_cancel, Nat.cast_succ]
          ring
      rw [hgen (Q_star s), neg_mul, Finset.mul_sum]; congr 1
      apply Finset.sum_congr rfl; intro d hd
      have hd_pos : 1 ≤ d := by
        by_contra hlt; have hd0 : d = 0 := by omega
        subst hd0; apply Polynomial.mem_support_iff.mp hd
        dsimp only [Q_star]; rw [Polynomial.coeff_C_mul, hQr_c0 s, mul_zero]
      have hexp : 2 + (d - 1) = d + 1 := by omega
      have hrew : (u₀ - β s)⁻¹ ^ 2 * ((d : E) * (Q_star s).coeff d * (u₀ - β s)⁻¹ ^ (d - 1)) =
          (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹ ^ 2 * (u₀ - β s)⁻¹ ^ (d - 1)) := by ring
      rw [hrew, ← pow_add, hexp]
    rw [hP1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro s hs; exact hQ1 s hs
  have hTw_ge : ∀ m, 1 ≤ m → HasValGe vE (T_w.coeff m) (-lam) := fun m hm => by
    dsimp only [T_w]
    have hm0 : m ≠ 0 := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C]; simp only [hm0, ↓reduceIte, zero_add]
    rw [Polynomial.coeff_C_mul]
    have h1 := CoupledAS.hasValGe_mul vE (Or.inr (le_of_eq hγ_val.symm)) (hTstar_int m)
    rwa [add_zero] at h1
  have hTw_c1 : T_w.coeff 1 = γ * a1_star := by
    dsimp only [T_w]
    rw [Polynomial.coeff_add, Polynomial.coeff_C]; simp only [one_ne_zero, ↓reduceIte, zero_add]
    rw [Polynomial.coeff_C_mul, hTstar_c1]
  have hTw1_ne : T_w.coeff 1 ≠ 0 := by rw [hTw_c1]; exact mul_ne_zero hγ_ne ha1_star_ne
  have hTw1_val : addVal vE (T_w.coeff 1) = -lam := by
    rw [hTw_c1, addVal_mul vE hγ_ne ha1_star_ne, hγ_val, ha1_star_val, add_zero]
  have ⟨hred1_ne, hred1_val⟩ :=
    addVal_asReduce_coeff_one_of_strict_dom vE p T_w hlam_pos hTw_ge hTw1_ne hTw1_val
  have hTw_not_col : ¬ IsCollapsedAt vE p T_w ε_w := fun hcol => by
    have h1 := hcol 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p))
    have hge := h1.resolve_left hred1_ne
    rw [hred1_val] at hge; dsimp only [ε_w] at hge; linarith
  obtain ⟨α₀E, hα₀E⟩ := hNotTriv_E
  have hNontriv_E : ∃ π : E, π ≠ 0 ∧ vE π < 1 := by
    obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
    exact ⟨algebraMap L E π, fun h => hπ_ne ((algebraMap L E).injective (by simpa using h)), by rwa [hv_ext]⟩
  have h1row := (exact_coupled_AS_image vE p hHensel_E hNontriv_E
    (fun _ : Fin 1 => T_w) 0 ε_w (fun _ : Fin 1 => T_w.eval 0 + α₀E)).mpr
  have hshift0 : (fun _ : Fin 1 => shiftPoly T_w 0) = (fun _ : Fin 1 => T_w) := funext fun _ => by
    unfold shiftPoly; simp
  rw [hshift0] at h1row
  have htriv : ∀ c ∈ collapsedSubspace vE p (fun _ : Fin 1 => T_w) ε_w, c = 0 := by
    intro c hc; ext i; rw [Subsingleton.elim i 0]; by_contra hc0
    have hc0' : c 0 ≠ 0 := hc0
    have hlin : linComb p (fun _ : Fin 1 => T_w) c = Polynomial.C (zcast p (c 0)) * T_w := by unfold linComb; simp
    have hcol_c : IsCollapsedAt vE p (Polynomial.C (zcast p (c 0)) * T_w) ε_w := by rwa [← hlin]
    apply hTw_not_col; intro m hm hprim
    have h1 := hcol_c m hm hprim
    rw [asReduce_zcast_smul, Polynomial.coeff_C_mul] at h1
    have hzc_ne : (zcast p (c 0) : E) ≠ 0 := fun h0 => by
      have : ((c 0).val : E) = 0 := by simpa [zcast] using h0
      exact hc0' ((ZMod.val_eq_zero _).mp
        (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff E p _).mp this) (c 0).val_lt))
    rcases h1 with h0 | hge
    · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
    · have hinv_ge : HasValGe vE ((zcast p (c 0) : E)⁻¹) 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv vE hzc_ne, addVal_zcast_eq_zero_of_ne vE p hc0', neg_zero])
      have hm' := CoupledAS.hasValGe_mul vE hinv_ge (Or.inr hge)
      rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm'; exact hm'
  obtain ⟨w, hw0, hTw_sol⟩ := h1row fun c hc => by rw [htriv c hc]; simp [asEq_refl]
  have hw_gt : HasValGt vE w ε_w := by simpa using hw0
  have hw_gt0 : HasValGt vE w 0 := hasValGt_mono vE hεw_pos.le hw_gt
  let y : E := algebraMap L E x₀ + π_v * w
  have hy_eq : y = α j₀ + π_v * (u₀ + w) := by dsimp only [y, u₀]; field_simp [hπv_ne]; ring
  have hy_ball : HasValGt vE (y - algebraMap L E x₀) (poleRadius (L := L) vE hr α x₀) := by
    have hrew : y - algebraMap L E x₀ = π_v * w := by dsimp only [y]; ring
    rw [hrew, ← hrad_eq, hv0_eq]
    have hm := hasValGt_mul_of_ge_gt vE (Or.inr (le_refl (addVal vE π_v))) hw_gt0
    rwa [add_zero] at hm
  have hcol_E := rat1_collapsed_L_imp_collapsed_E v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_L
    hr haG he_pos hG_split F hx₀ hcol_L y hy_ball
  have huw_ge : HasValGe vE (u₀ + w) 0 := CoupledAS.hasValGe_add vE hu0_ge (hasValGt_imp_hasValGe vE hw_gt0)
  have huw_sep : ∀ s ∈ Reps, (u₀ + w) - β s ≠ 0 ∧ addVal vE ((u₀ + w) - β s) = 0 := fun s hs => by
    have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
    have hrew : (u₀ + w) - β s = (u₀ - β s) + w := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt vE hus_ne (y := w) (by rwa [hus_val])
    rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hus_val]⟩
  have hH_Tw_w : HasValGt vE ((C_vert + P_tilde.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval ((u₀ + w) - β s)⁻¹) -
      T_w.eval w) 0 := by
    have hP_fact : P_tilde.eval (u₀ + w) = γ * (shiftPoly P_star u₀).eval w := by
      dsimp only [shiftPoly, P_star]; rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    have hQ_fact : ∀ s ∈ Reps, (Q_red s).eval ((u₀ + w) - β s)⁻¹ = γ * (Q_star s).eval ((u₀ + w) - β s)⁻¹ := fun s _ => by
      dsimp only [Q_star]; rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    have hTw_ev : T_w.eval w = C_vert + γ * ((shiftPoly P_star u₀).eval w + ∑ s ∈ Reps, (Q_star s).eval ((geom_s s).eval w)) := by
      dsimp only [T_w, T_star]
      rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
      congr 2; congr 1; change (Polynomial.evalRingHom w) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro s _; simp [Polynomial.eval_comp]
    rw [hP_fact, Finset.sum_congr rfl hQ_fact, ← Finset.mul_sum, hTw_ev]
    have hrew : (C_vert + γ * (shiftPoly P_star u₀).eval w + γ * ∑ s ∈ Reps, (Q_star s).eval ((u₀ + w) - β s)⁻¹) -
        (C_vert + γ * ((shiftPoly P_star u₀).eval w + ∑ s ∈ Reps, (Q_star s).eval ((geom_s s).eval w))) =
        γ * ∑ s ∈ Reps, ((Q_star s).eval ((u₀ + w) - β s)⁻¹ - (Q_star s).eval ((geom_s s).eval w)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hsum_gt : HasValGt vE (∑ s ∈ Reps, ((Q_star s).eval ((u₀ + w) - β s)⁻¹ - (Q_star s).eval ((geom_s s).eval w))) lam := by
      apply hasValGt_sum; intro s hs
      have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
      have ⟨huws_ne, huws_val⟩ := huw_sep s hs
      let z : E := -(u₀ - β s)⁻¹ * w
      have hz_gt : HasValGt vE z ε_w := by
        dsimp only [z]
        have hinv_ge : HasValGe vE (-(u₀ - β s)⁻¹) 0 :=
          CoupledAS.hasValGe_neg vE (Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero]))
        have hm := hasValGt_mul_of_ge_gt vE hinv_ge hw_gt; rwa [zero_add] at hm
      have hgeom_ev : (geom_s s).eval w = (u₀ - β s)⁻¹ * ∑ m ∈ Finset.range 3, z ^ m := by
        dsimp only [geom_s]; change (Polynomial.evalRingHom w) _ = _
        rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, z, mul_pow]; ring
      have hdiff_inv : ((u₀ + w) - β s)⁻¹ - (geom_s s).eval w = ((u₀ + w) - β s)⁻¹ * z ^ 3 := by
        rw [hgeom_ev]
        have hgeom := geom_sum_mul_neg z 3
        have hus_ne' : u₀ - β s ≠ 0 := hus_ne
        have h1z : 1 - z = ((u₀ + w) - β s) * (u₀ - β s)⁻¹ := by
          dsimp only [z]; field_simp [hus_ne']; ring
        have h1z_ne : 1 - z ≠ 0 := by rw [h1z]; exact mul_ne_zero huws_ne (inv_ne_zero hus_ne')
        have hsum_eq : ∑ m ∈ Finset.range 3, z ^ m = (1 - z ^ 3) / (1 - z) := eq_div_of_mul_eq h1z_ne hgeom
        rw [hsum_eq, h1z]; field_simp [huws_ne, hus_ne']; ring
      have ha_ge : HasValGe vE ((u₀ + w) - β s)⁻¹ 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv vE huws_ne, huws_val, neg_zero])
      have hdiff_gt : HasValGt vE (((u₀ + w) - β s)⁻¹ - (geom_s s).eval w) lam := by
        rw [hdiff_inv]
        have hz3 := hasValGt_pow vE hz_gt (by omega : 1 ≤ 3)
        have hm := hasValGt_mul_of_ge_gt vE ha_ge hz3
        exact hasValGt_mono vE (by dsimp only [ε_w]; push_cast; linarith) hm
      have hb_ge : HasValGe vE ((geom_s s).eval w) 0 := by
        have hrew2 : (geom_s s).eval w = ((u₀ + w) - β s)⁻¹ - (((u₀ + w) - β s)⁻¹ - (geom_s s).eval w) := by ring
        rw [hrew2]; exact CoupledAS.hasValGe_sub vE ha_ge (hasValGt_imp_hasValGe vE (hasValGt_mono vE hlam_pos.le hdiff_gt))
      rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, ← Finset.sum_sub_distrib]
      apply hasValGt_sum; intro d _
      rw [← mul_sub]
      have hpow_d : ∀ m : ℕ, HasValGt vE (((u₀ + w) - β s)⁻¹ ^ m - ((geom_s s).eval w) ^ m) lam := by
        intro m; induction m with
        | zero => simp [hasValGt_zero]
        | succ m ihm =>
          have hrew3 : ((u₀ + w) - β s)⁻¹ ^ (m + 1) - ((geom_s s).eval w) ^ (m + 1) =
              (((u₀ + w) - β s)⁻¹ - (geom_s s).eval w) * ((u₀ + w) - β s)⁻¹ ^ m +
              (geom_s s).eval w * (((u₀ + w) - β s)⁻¹ ^ m - ((geom_s s).eval w) ^ m) := by ring
          rw [hrew3]
          apply hasValGt_add vE
          · have hp := CoupledAS.hasValGe_pow vE ha_ge m; rw [mul_zero] at hp
            have hm := hasValGt_mul_of_gt_ge vE hdiff_gt hp
            rwa [add_zero] at hm
          · have hm := hasValGt_mul_of_ge_gt vE hb_ge ihm; rwa [zero_add] at hm
      have hm := hasValGt_mul_of_ge_gt vE (hQstar_int s hs d) (hpow_d d)
      rwa [zero_add] at hm
    have htot := hasValGt_mul_of_ge_gt vE (Or.inr (le_of_eq hγ_val.symm)) hsum_gt
    exact hasValGt_mono vE (by linarith) htot
  have hTw0_eq : T_w.eval 0 = C_vert + P_tilde.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹ := by
    dsimp only [T_w, T_star]
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
    have hsh0 : (shiftPoly P_star u₀).eval 0 = P_star.eval u₀ := by dsimp only [shiftPoly]; rw [Polynomial.eval_comp]; simp
    have hsum0 : (∑ s ∈ Reps, (Q_star s).comp (geom_s s)).eval 0 = ∑ s ∈ Reps, (Q_star s).eval (u₀ - β s)⁻¹ := by
      change (Polynomial.evalRingHom 0) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro s _
      have hg0 : (geom_s s).eval 0 = (u₀ - β s)⁻¹ := by
        dsimp only [geom_s]; change (Polynomial.evalRingHom 0) _ = _
        rw [map_sum, Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0; simp [zero_pow hm0]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      simp [Polynomial.eval_comp, hg0]
    rw [hsh0, hsum0, mul_add, Finset.mul_sum]
    have hP : γ * P_star.eval u₀ = P_tilde.eval u₀ := by
      dsimp only [P_star]; rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    have hQ : ∀ s ∈ Reps, γ * (Q_star s).eval (u₀ - β s)⁻¹ = (Q_red s).eval (u₀ - β s)⁻¹ := fun s _ => by
      dsimp only [Q_star]; rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    rw [hP, Finset.sum_congr rfl hQ]; ring
  have hx₀_eq_y0 : α j₀ + π_v * u₀ = algebraMap L E x₀ := by dsimp only [u₀]; field_simp [hπv_ne]; ring
  have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
  have hFx0_H : ASEq p (algebraMap L E (locEvalHom x₀ hx₀ F)) (T_w.eval 0) := by
    rw [hTw0_eq]
    have hcomp := RingHom.congr_fun (locEvalHomE_comp_locMapExt (E := E) x₀ hx₀ hx₀E) F
    simp only [RingHom.comp_apply] at hcomp
    have h1 := hF_asEq_H u₀ hu0_ge hu0_sep (by rwa [hx₀_eq_y0])
    have hcongr : ∀ (y₁ y₂ : E) (h1 : (G.map (algebraMap L E)).eval y₁ ≠ 0) (h2 : (G.map (algebraMap L E)).eval y₂ ≠ 0),
        y₁ = y₂ → locEvalHomE (E := E) y₁ h1 (locMapExt (E := E) F) = locEvalHomE (E := E) y₂ h2 (locMapExt (E := E) F) := by
      rintro y₁ _ h1 h2 rfl; rfl
    rw [hcongr _ _ _ hx₀E hx₀_eq_y0, hcomp] at h1
    exact h1
  have hy_ne_val : (G.map (algebraMap L E)).eval y ≠ 0 :=
    (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
      (by simpa using hG_split) hx₀E le_rfl (by simpa [poleRadius] using hy_ball)).1
  have hFy_Tw : ASEq p (locEvalHomE (E := E) y hy_ne_val (locMapExt (E := E) F)) (T_w.eval w) := by
    have hy_ne' : (G.map (algebraMap L E)).eval (α j₀ + π_v * (u₀ + w)) ≠ 0 := by rwa [← hy_eq]
    have h1 := hF_asEq_H (u₀ + w) huw_ge huw_sep hy_ne'
    have h2 := hHensel_E _ ((val_lt_one_iff_hasValGt_zero vE _).mpr hH_Tw_w)
    have hcongr : ∀ (y₁ y₂ : E) (h1 : (G.map (algebraMap L E)).eval y₁ ≠ 0) (h2 : (G.map (algebraMap L E)).eval y₂ ≠ 0),
        y₁ = y₂ → locEvalHomE (E := E) y₁ h1 (locMapExt (E := E) F) = locEvalHomE (E := E) y₂ h2 (locMapExt (E := E) F) := by
      rintro y₁ _ h1 h2 rfl; rfl
    rw [hcongr _ _ hy_ne' hy_ne_val hy_eq.symm] at h1
    exact asEq_trans p h1 h2
  have hcol_E' : ASEq p (locEvalHomE (E := E) y hy_ne_val (locMapExt (E := E) F))
      (algebraMap L E (locEvalHom x₀ hx₀ F)) := hcol_E
  have hTw_same : ASEq p (T_w.eval w) (T_w.eval 0) :=
    asEq_trans p (asEq_symm p hFy_Tw) (asEq_trans p hcol_E' hFx0_H)
  have hα0_wp : InWP p α₀E := by
    have h := asEq_trans p (asEq_symm p hTw_same) (hTw_sol 0)
    unfold ASEq at h
    have hrew : T_w.eval 0 - (T_w.eval 0 + α₀E) = -α₀E := by ring
    rw [hrew] at h; simpa using inWP_neg p h
  exact hα₀E hα0_wp

/-- **THEOREM 4C (Vertex-Sphere Gauss-Residue Rigidity Theorem — Arbitrary Finite or Infinite Residue Field!):**
Fix ANY `F : Localization.Away G`, ANY root index `j₀ : Fin r`, and ANY nonzero scale `π_v : E`.
There exist a **SINGLE FIXED CONSTANT `C_vert : E`** and a **FINITE SET OF BAD RESIDUE CENTERS `Bad : Finset E`**
(both completely independent of `x₀`!) such that for EVERY `x₀ ∈ L` (`G.eval x₀ ≠ 0`) on the vertex sphere
`addVal vE (ι x₀ - α j₀) = poleRadius = addVal vE π_v` where `F` is `W_1`-collapsed on `B°(x₀, poleRadius) ∩ L`:
- **EITHER** `(ι x₀ - α j₀) / π_v` lies in one of the finitely many bad residue balls `B°(b, 0)` (`b ∈ Bad`),
- **OR** `ι (F(x₀)) - C_vert ∈ 𝒪_E + ℘(E)`! -/
theorem rat1_vertex_sphere_collapsed_W1 [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    {r : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Localization.Away G) (j₀ : Fin r) (π_v : E) (hπv_ne : π_v ≠ 0) :
    ∃ (C_vert : E) (Bad : Finset E), ∀ (x₀ : L) (hx₀ : G.eval x₀ ≠ 0),
      addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ →
      addVal vE (algebraMap L E x₀ - α j₀) = addVal vE π_v →
      (∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
        ASEq p (locEvalHom x (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1 F)
               (locEvalHom x₀ hx₀ F)) →
      (∃ b ∈ Bad, HasValGt vE ((algebraMap L E x₀ - α j₀) / π_v - b) 0) ∨
      (∃ o : E, HasValGe vE o 0 ∧ ASEq p (algebraMap L E (locEvalHom x₀ hx₀ F) - C_vert) o) := by
  classical
  obtain ⟨Reps, C_vert, P_tilde, Q_red, hβ_ge, hReps_sep, hPt_dvd, hQr_dvd, hF_asEq_H⟩ :=
    vertex_sphere_uniform_asReduce_approx vE p hHensel_E haG hα_inj he_pos hG_split F j₀ π_v hπv_ne
  let β : Fin r → E := fun s => (α s - α j₀) / π_v
  have hSphere_u0 : ∀ (x₀ : L) (hx₀ : G.eval x₀ ≠ 0),
      addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ →
      addVal vE (algebraMap L E x₀ - α j₀) = addVal vE π_v →
      let u₀ := (algebraMap L E x₀ - α j₀) / π_v
      HasValGe vE u₀ 0 ∧ ∀ s ∈ Reps, u₀ - β s ≠ 0 ∧ addVal vE (u₀ - β s) = 0 := by
    intro x₀ hx₀ hrad_eq hv0_eq u₀
    have hxt_ne : ∀ j : Fin r, algebraMap L E x₀ - α j ≠ 0 := fun j h0 => by
      apply hx₀
      have hGE : (G.map (algebraMap L E)).eval (algebraMap L E x₀) = 0 := by
        rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E x₀) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
          exact zero_pow (Nat.ne_of_gt (he_pos j))
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hGE
      exact (algebraMap L E).injective (by simpa using hGE)
    have hu0_val : addVal vE u₀ = 0 := by
      dsimp only [u₀]; rw [div_eq_mul_inv, addVal_mul vE (hxt_ne j₀) (inv_ne_zero hπv_ne),
        CoupledAS.addVal_inv vE hπv_ne, hv0_eq]; exact sub_self _
    refine ⟨Or.inr (le_of_eq hu0_val.symm), fun s hs => ?_⟩
    have hus_eq : u₀ - β s = (algebraMap L E x₀ - α s) / π_v := by dsimp only [u₀, β]; ring
    have hus_ne : u₀ - β s ≠ 0 := by rw [hus_eq]; exact div_ne_zero (hxt_ne s) hπv_ne
    have hus_ge : HasValGe vE (u₀ - β s) 0 :=
      CoupledAS.hasValGe_sub vE (Or.inr (le_of_eq hu0_val.symm)) (hβ_ge s hs)
    have hus_le : addVal vE (u₀ - β s) ≤ 0 := by
      rw [hus_eq, div_eq_mul_inv, addVal_mul vE (hxt_ne s) (inv_ne_zero hπv_ne), CoupledAS.addVal_inv vE hπv_ne]
      have hle := le_poleRadius (L := L) vE hr α x₀ s
      linarith
    exact ⟨hus_ne, le_antisymm hus_le (hus_ge.resolve_left hus_ne)⟩
  let coeffSet : Finset E :=
    (P_tilde.support.image fun d => P_tilde.coeff d) ∪
    (Reps.biUnion fun s => (Q_red s).support.image fun d => (Q_red s).coeff d)
  let negCoeffs : Finset E := coeffSet.filter fun c => c ≠ 0 ∧ addVal vE c < 0
  by_cases hneg : negCoeffs.Nonempty
  · obtain ⟨γ, hγ_mem, hγ_min⟩ := Finset.exists_min_image negCoeffs (addVal vE) hneg
    have hγ_ne : γ ≠ 0 := (Finset.mem_filter.mp hγ_mem).2.1
    have hγ_lt : addVal vE γ < 0 := (Finset.mem_filter.mp hγ_mem).2.2
    have hall_ge : ∀ c ∈ coeffSet, HasValGe vE c (addVal vE γ) := fun c hc => by
      by_cases hc0 : c = 0
      · exact Or.inl hc0
      · right
        by_cases hlt : addVal vE c < 0
        · exact hγ_min c (Finset.mem_filter.mpr ⟨hc, hc0, hlt⟩)
        · linarith
    have hPstar_int : ∀ d, HasValGe vE ((Polynomial.C γ⁻¹ * P_tilde).coeff d) 0 := fun d => by
      rw [Polynomial.coeff_C_mul]
      by_cases hd : P_tilde.coeff d = 0
      · rw [hd, mul_zero]; exact Or.inl rfl
      · have hmem : P_tilde.coeff d ∈ coeffSet :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, Polynomial.mem_support_iff.mpr hd, rfl⟩)
        have hge := (hall_ge _ hmem).resolve_left hd
        right; rw [addVal_mul vE (inv_ne_zero hγ_ne) hd, CoupledAS.addVal_inv vE hγ_ne]; linarith
    have hQstar_int : ∀ s ∈ Reps, ∀ d, HasValGe vE ((Polynomial.C γ⁻¹ * Q_red s).coeff d) 0 := fun s hs d => by
      rw [Polynomial.coeff_C_mul]
      by_cases hd : (Q_red s).coeff d = 0
      · rw [hd, mul_zero]; exact Or.inl rfl
      · have hmem : (Q_red s).coeff d ∈ coeffSet :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨d, Polynomial.mem_support_iff.mpr hd, rfl⟩⟩)
        have hge := (hall_ge _ hmem).resolve_left hd
        right; rw [addVal_mul vE (inv_ne_zero hγ_ne) hd, CoupledAS.addVal_inv vE hγ_ne]; linarith
    have hunit_att : (∃ d, (Polynomial.C γ⁻¹ * P_tilde).coeff d = 1) ∨
        (∃ s ∈ Reps, ∃ d, (Polynomial.C γ⁻¹ * Q_red s).coeff d = 1) := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hγ_mem).1 with h1 | h2
      · obtain ⟨d, _, hd_eq⟩ := Finset.mem_image.mp h1
        exact Or.inl ⟨d, by rw [Polynomial.coeff_C_mul, hd_eq, inv_mul_cancel₀ hγ_ne]⟩
      · obtain ⟨s, hs, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨d, _, hd_eq⟩ := Finset.mem_image.mp h2'
        exact Or.inr ⟨s, hs, d, by rw [Polynomial.coeff_C_mul, hd_eq, inv_mul_cancel₀ hγ_ne]⟩
    obtain ⟨Bad, hBad⟩ := vertex_sphere_deriv_bad_balls vE p Reps β hβ_ge hReps_sep
      (Polynomial.C γ⁻¹ * P_tilde) (fun s => Polynomial.C γ⁻¹ * Q_red s)
      hPstar_int hQstar_int
      (fun d hd => by rw [Polynomial.coeff_C_mul, hPt_dvd d hd, mul_zero])
      (fun s d hd => by rw [Polynomial.coeff_C_mul, hQr_dvd s d hd, mul_zero])
      hunit_att
    refine ⟨C_vert, Bad, fun x₀ hx₀ hrad_eq hv0_eq hcol_L => Or.inl ?_⟩
    by_contra hnot_bad; push Not at hnot_bad
    have ⟨hu0_ge, hu0_sep⟩ := hSphere_u0 x₀ hx₀ hrad_eq hv0_eq
    have ha1_unit := hBad _ hu0_ge hu0_sep hnot_bad
    exact vertex_sphere_neg_coeff_contradiction v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_E hNotTriv_L
      hr haG he_pos hG_split F j₀ π_v hπv_ne Reps C_vert P_tilde Q_red
      (fun s => hQr_dvd s 0 (dvd_zero p)) hF_asEq_H γ hγ_ne hγ_lt hPstar_int hQstar_int
      hx₀ hrad_eq hv0_eq hcol_L hu0_ge hu0_sep ha1_unit
  · have hall_int : ∀ c ∈ coeffSet, HasValGe vE c 0 := fun c hc => by
      by_cases hc0 : c = 0
      · exact Or.inl hc0
      · right; by_contra hlt; push Not at hlt
        exact hneg ⟨c, Finset.mem_filter.mpr ⟨hc, hc0, hlt⟩⟩
    refine ⟨C_vert, ∅, fun x₀ hx₀ hrad_eq hv0_eq _ => Or.inr ?_⟩
    set u₀ : E := (algebraMap L E x₀ - α j₀) / π_v
    have ⟨hu0_ge, hu0_sep⟩ := hSphere_u0 x₀ hx₀ hrad_eq hv0_eq
    let o : E := P_tilde.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹
    refine ⟨o, ?_, ?_⟩
    · dsimp only [o]
      apply CoupledAS.hasValGe_add vE
      · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        apply hasValGe_sum; intro d hd
        have hc := hall_int _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩))
        have hm := CoupledAS.hasValGe_mul vE hc (by simpa using CoupledAS.hasValGe_pow vE hu0_ge d)
        rwa [add_zero] at hm
      · apply hasValGe_sum; intro s hs
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        apply hasValGe_sum; intro d hd
        have hc := hall_int _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩))
        have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
        have hinv_ge : HasValGe vE (u₀ - β s)⁻¹ 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero])
        have hp := CoupledAS.hasValGe_pow vE hinv_ge d; rw [mul_zero] at hp
        have hm := CoupledAS.hasValGe_mul vE hc hp
        rwa [add_zero] at hm
    · have hx₀_eq_y0 : α j₀ + π_v * u₀ = algebraMap L E x₀ := by dsimp only [u₀]; field_simp [hπv_ne]; ring
      have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
        exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
      have hcomp := RingHom.congr_fun (locEvalHomE_comp_locMapExt (E := E) x₀ hx₀ hx₀E) F
      simp only [RingHom.comp_apply] at hcomp
      have h1 := hF_asEq_H u₀ hu0_ge hu0_sep (by rwa [hx₀_eq_y0])
      have hcongr : ∀ (y₁ y₂ : E) (h1 : (G.map (algebraMap L E)).eval y₁ ≠ 0) (h2 : (G.map (algebraMap L E)).eval y₂ ≠ 0),
          y₁ = y₂ → locEvalHomE (E := E) y₁ h1 (locMapExt (E := E) F) = locEvalHomE (E := E) y₂ h2 (locMapExt (E := E) F) := by
        rintro y₁ _ h1 h2 rfl; rfl
      rw [hcongr _ _ _ hx₀E hx₀_eq_y0, hcomp] at h1
      have h2 := asEq_sub p h1 (asEq_refl p C_vert)
      have hrew : (C_vert + P_tilde.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹) - C_vert = o := by
        dsimp only [o]; ring
      rwa [hrew] at h2

/-! ### 4.4 Complete Global 1-Variable General Rational $W_1$ Finite-Union Classification (Zero Punt!) -/

/-- **1-Variable Descent of `L ∩ (𝒪_E + ℘(E))` modulo `℘(L)`:**
Clean `n = 1` specialization of `finite_L_inter_wpE` + `hFinRes_E`: for any finite field extension
`E / L` of char `p` with finite residue quotient `𝒪_E / (𝒪_E ∩ ℘(E))`, there is a FINITE set
`S_L : Finset L` covering every `a ∈ L` with `algebraMap L E a ∈ 𝒪_E + ℘(E)` modulo `℘(L)`! -/
theorem finite_L_inter_OE_add_wpE
    {L E : Type*} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p]
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s) :
    ∃ S_L : Finset L, ∀ a : L,
      (∃ o : E, HasValGe vE o 0 ∧ ASEq p (algebraMap L E a) o) →
      ∃ s ∈ S_L, ASEq p a s := by
  classical
  obtain ⟨S_E, hSE⟩ := hFinRes_E
  obtain ⟨K_L, hKL⟩ := finite_L_inter_wpE (L := L) (E := E) p
  let S_hit := S_E.filter fun sE => ∃ a0 : L, ASEq p (algebraMap L E a0) sE
  choose repOf hrepOf using fun sE : {s // s ∈ S_hit} => (Finset.mem_filter.mp sE.2).2
  let S_L : Finset L := (S_hit.attach ×ˢ K_L).image fun pair => repOf pair.1 + pair.2
  refine ⟨S_L, fun a ⟨o, ho_ge, hao⟩ => ?_⟩
  obtain ⟨sE, hsE_mem, hsE_eq⟩ := hSE o ho_ge
  have hasE : ASEq p (algebraMap L E a) sE := asEq_trans p hao hsE_eq
  have hsE_hit : sE ∈ S_hit := Finset.mem_filter.mpr ⟨hsE_mem, a, hasE⟩
  let sEs : {s // s ∈ S_hit} := ⟨sE, hsE_hit⟩
  have hdiff_wpE : InWP p (algebraMap L E (a - repOf sEs)) := by
    rw [map_sub]; exact asEq_trans p hasE (asEq_symm p (hrepOf sEs))
  obtain ⟨k, hk_mem, hk_eq⟩ := hKL (a - repOf sEs) hdiff_wpE
  refine ⟨repOf sEs + k,
    Finset.mem_image.mpr ⟨(sEs, k), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, hk_mem⟩, rfl⟩, ?_⟩
  have hrew : a - (repOf sEs + k) = (a - repOf sEs) - k := by ring
  unfold ASEq; rwa [hrew]

/-- Linear combination of a 1-variable rational tuple `F : Fin m → Localization.Away G` over `ZMod p`. -/
noncomputable def rat1W1LinComb {G : Polynomial L} {m : ℕ}
    (F : Fin m → Localization.Away G) (c : Fin m → ZMod p) : Localization.Away G :=
  ∑ i : Fin m, algebraMap (Polynomial L) (Localization.Away G) (Polynomial.C (zcast p (c i))) * F i

private lemma asEq_zcast_mul {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s : ZMod p) {a b : R} (h : ASEq p a b) : ASEq p (zcast p s * a) (zcast p s * b) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨zcast p s * u, ?_⟩
  rw [wp, mul_pow, zcast_pow_p, ← mul_sub]
  change zcast p s * wp p u = zcast p s * a - zcast p s * b
  rw [hu, mul_sub]

omit [Fact (Nat.Prime p)] in
private lemma locEvalHom_rat1W1LinComb {G : Polynomial L} {m : ℕ}
    (x : L) (hx : G.eval x ≠ 0) (F : Fin m → Localization.Away G) (c : Fin m → ZMod p) :
    locEvalHom x hx (rat1W1LinComb p F c) = ∑ i : Fin m, zcast p (c i) * locEvalHom x hx (F i) := by
  unfold rat1W1LinComb
  rw [map_sum]; apply Finset.sum_congr rfl; intro i _
  rw [map_mul]; congr 1
  dsimp only [locEvalHom]; rw [IsLocalization.Away.lift_eq]; simp

/-- The `ZMod p`-subspace of linear combinations `c : Fin m → ZMod p` that are `W_1`-collapsed on
the pole-free open ball `B°(x₀, poleRadius vE hr α x₀)`. -/
def rat1W1CollapsedSubspace
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    {r m : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Fin m → Localization.Away G) {x₀ : L} (hx₀ : G.eval x₀ ≠ 0) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := { c | ∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
    ASEq p (locEvalHom x (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1
             (rat1W1LinComb p F c))
           (locEvalHom x₀ hx₀ (rat1W1LinComb p F c)) }
  zero_mem' := fun x hx => by
    rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb]
    simp [zcast, asEq_refl]
  add_mem' := fun {a b} ha hb x hx => by
    rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb]
    have h1 := ha x hx; have h2 := hb x hx
    rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb] at h1 h2
    have hadd : ∀ (g : Fin m → L),
        ∑ i : Fin m, zcast p ((a + b) i) * g i =
        (∑ i : Fin m, zcast p (a i) * g i) + ∑ i : Fin m, zcast p (b i) * g i := fun g => by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
      have hzc : (zcast p ((a + b) i) : L) = zcast p (a i) + zcast p (b i) := by
        simp [zcast]
      rw [hzc, add_mul]
    rw [hadd, hadd]; exact asEq_add p h1 h2
  smul_mem' := fun s {c} hc x hx => by
    rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb]
    have h1 := hc x hx
    rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb] at h1
    have hsm : ∀ (g : Fin m → L),
        ∑ i : Fin m, zcast p ((s • c) i) * g i = zcast p s * ∑ i : Fin m, zcast p (c i) * g i := fun g => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      have hzc : (zcast p ((s • c) i) : L) = zcast p s * zcast p (c i) := by
        simp [zcast, smul_eq_mul]
      rw [hzc, mul_assoc]
    rw [hsm, hsm]
    exact asEq_zcast_mul p s h1

omit [CharP E p] in
/-- Exact `W_1` specialization of `exact_rat1_shell_Wn_image`: the joint `W_1`-image of `F` on
`B°(x₀, poleRadius)` is **EXACTLY** the single affine `𝔽_p`-coset cut out by `rat1W1CollapsedSubspace`! -/
theorem exact_rat1_shell_W1_image [PerfectRing L p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {r m : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Fin m → Localization.Away G) {x₀ : L} (hx₀ : G.eval x₀ ≠ 0) (y : Fin m → L) :
    (∃ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
      ∀ i : Fin m, ASEq p (locEvalHom x (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1 (F i)) (y i)) ↔
    (∀ c ∈ rat1W1CollapsedSubspace v vE p hv_ext hr haG he_pos hG_split F hx₀,
      ASEq p (∑ i : Fin m, zcast p (c i) * locEvalHom x₀ hx₀ (F i))
             (∑ i : Fin m, zcast p (c i) * y i)) := by
  classical
  have h1iff : ∀ A B : Wn p 1 L, WnEq p 1 A B ↔ ASEq p (A.coeff ⟨0, Nat.one_pos⟩) (B.coeff ⟨0, Nat.one_pos⟩) := fun A B => by
    constructor
    · rintro ⟨U, hU⟩
      refine ⟨U.coeff ⟨0, Nat.one_pos⟩, ?_⟩
      have h0 := congrArg (fun X => X.coeff ⟨0, Nat.one_pos⟩) hU
      rw [coeff_zero_wp p Nat.one_pos, coeff_zero_sub p Nat.one_pos] at h0
      exact h0
    · rintro ⟨u, hu⟩
      refine ⟨wnTeich p 1 u, TruncatedWittVector.ext fun j => ?_⟩
      have hj0 : j = ⟨0, Nat.one_pos⟩ := by ext; omega
      subst hj0
      rw [coeff_zero_wp p Nat.one_pos, coeff_zero_sub p Nat.one_pos, coeff_wnTeich]
      simp only [↓reduceIte, hu]
  -- Map `ZMod (p ^ 1) → ZMod p` via `ZMod.cast`!
  let eqP : ZMod (p ^ 1) → ZMod p := ZMod.cast
  have hcast_eq : ∀ z : ZMod (p ^ 1), ((z.val : L)) = zcast p (eqP z) := fun z => by
    dsimp only [zcast, eqP]
    have hlt : z.val < p := by simpa [pow_one] using z.val_lt
    have hval : (ZMod.cast z : ZMod p).val = z.val := by
      rw [ZMod.cast_eq_val, ZMod.val_natCast_of_lt hlt]
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, hval]
  let W : Fin m → Wn p 1 (Localization.Away G) := fun i => wnTeich p 1 (F i)
  have hW_ev : ∀ (x : L) (hx : G.eval x ≠ 0) (i : Fin m),
      (locWnEval p (W i) hx).coeff ⟨0, Nat.one_pos⟩ = locEvalHom x hx (F i) := fun x hx i => by
    rw [coeff_locWnEval]; dsimp only [W]; rw [coeff_wnTeich]; simp
  have hlin_c0 : ∀ (g : Fin m → Wn p 1 L) (c : Fin m → ZMod (p ^ 1)),
      (wnLinComb p g c).coeff ⟨0, Nat.one_pos⟩ =
      ∑ i : Fin m, zcast p (eqP (c i)) * (g i).coeff ⟨0, Nat.one_pos⟩ := fun g c => by
    unfold wnLinComb
    have hsum_c0 : ∀ (s : Finset (Fin m)) (f : Fin m → Wn p 1 L),
        (∑ i ∈ s, f i).coeff ⟨0, Nat.one_pos⟩ = ∑ i ∈ s, (f i).coeff ⟨0, Nat.one_pos⟩ := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [TruncatedWittVector.coeff_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_zero_add p Nat.one_pos, ih]
    rw [hsum_c0]; apply Finset.sum_congr rfl; intro i _
    have hnsmul : ∀ (k : ℕ) (X : Wn p 1 L), (k • X).coeff ⟨0, Nat.one_pos⟩ = (k : L) * X.coeff ⟨0, Nat.one_pos⟩ := by
      intro k X; induction k with
      | zero => simp [TruncatedWittVector.coeff_zero]
      | succ k ihk => rw [succ_nsmul, coeff_zero_add p Nat.one_pos, ihk, Nat.cast_succ]; ring
    unfold wnZsmul; rw [hnsmul, hcast_eq]
  have hshell := exact_rat1_shell_Wn_image v vE p hv_ext hHensel hNontriv hr (le_refl 1) haG he_pos hG_split
    W hx₀ (fun i => wnTeich p 1 (y i))
  constructor
  · rintro ⟨x, hx, hsol⟩ c hc
    have h1 := hc x hx
    rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb] at h1
    have h2 : ASEq p (∑ i : Fin m, zcast p (c i) * locEvalHom x
        (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1 (F i))
        (∑ i : Fin m, zcast p (c i) * y i) := by
      apply asEq_sum; intro i _; exact asEq_zcast_mul p (c i) (hsol i)
    exact asEq_trans p (asEq_symm p h1) h2
  · intro haff
    have hwn_aff : ∀ c ∈ rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W hx₀,
        WnEq p 1 (wnLinComb p (fun i => locWnEval p (W i) hx₀) c)
                 (wnLinComb p (fun i => wnTeich p 1 (y i)) c) := by
      intro c hc
      rw [h1iff, hlin_c0, hlin_c0]
      let c' : Fin m → ZMod p := fun i => eqP (c i)
      have hc' : c' ∈ rat1W1CollapsedSubspace v vE p hv_ext hr haG he_pos hG_split F hx₀ := by
        intro x hx
        have hcx := hc x hx
        rw [h1iff, hlin_c0, hlin_c0] at hcx
        rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb]
        simpa only [c', hW_ev] using hcx
      have hres := haff c' hc'
      simpa only [c', hW_ev, coeff_wnTeich, ↓reduceIte] using hres
    obtain ⟨x, hx, hsol⟩ := hshell.mpr hwn_aff
    refine ⟨x, hx, fun i => ?_⟩
    have hi := (h1iff _ _).mp (hsol i)
    simpa only [hW_ev, coeff_wnTeich, ↓reduceIte] using hi

/-- **THEOREM 4D (COMPLETE GLOBAL 1-VARIABLE GENERAL RATIONAL $W_1$ FINITE-UNION THEOREM — ZERO PUNT!):**
Let `(L, v)` be a perfect rank-1 valued field of characteristic `p` with Artin–Schreier Hensel property
and nontrivial valuation, and let `E / L` be a finite perfect valued field extension with `vE` extending `v`,
Artin–Schreier Hensel property, and finite residue-AS quotient `𝒪_E / (𝒪_E ∩ ℘(E))` (covering BOTH finite
AND algebraically closed residue fields!). Let `G : Polynomial L` split over `E` with `r ≥ 1` distinct roots,
and let `F : Fin m → Localization.Away G` be ANY `m`-tuple of 1-variable rational functions.
For ANY domain `D ⊆ {x : L | G.eval x ≠ 0}` invariant under pole-free open balls `B°(x₀, poleRadius)`
(in particular `D = {x : L | G.eval x ≠ 0}`!), the joint `W_1`-image of `F` on `D` is **EXACTLY** a
**FINITE UNION OF AFFINE `𝔽_p`-COSETS**! -/
theorem rat1_general_global_finite_union_cosets_W1
    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r m : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Fin m → Localization.Away G)
    (D : Set L)
    (hD_poleFree : ∀ x ∈ D, G.eval x ≠ 0)
    (hD_ball : ∀ x₀ ∈ D, ∀ x : L, HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀) → x ∈ D) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod p) (Fin m → ZMod p)) (a : Fin N → Fin m → L),
      ∀ y : Fin m → L,
        (∃ (x : L) (hx : x ∈ D), ∀ i : Fin m, ASEq p (locEvalHom x (hD_poleFree x hx) (F i)) (y i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          ASEq p (∑ i : Fin m, zcast p (c i) * y i) (∑ i : Fin m, zcast p (c i) * a k i) := by
  classical
  -- Helper: if `L / ℘(L)` is covered by a FINITE set `K : Finset L`, ANY image is a finite union of singleton cosets!
  have hfin_triv : (∃ K : Finset L, ∀ z : L, ∃ k ∈ K, ASEq p z k) →
      ∃ (N : ℕ) (S : Fin N → Submodule (ZMod p) (Fin m → ZMod p)) (a : Fin N → Fin m → L),
        ∀ y : Fin m → L,
          (∃ (x : L) (hx : x ∈ D), ∀ i : Fin m, ASEq p (locEvalHom x (hD_poleFree x hx) (F i)) (y i)) ↔
          ∃ k : Fin N, ∀ c ∈ S k,
            ASEq p (∑ i : Fin m, zcast p (c i) * y i) (∑ i : Fin m, zcast p (c i) * a k i) := by
    rintro ⟨K, hK⟩
    let Tup := Fin m → {k // k ∈ K}
    let Hit : Finset Tup := Finset.univ.filter fun t =>
      ∃ (x : L) (hx : x ∈ D), ∀ i : Fin m, ASEq p (locEvalHom x (hD_poleFree x hx) (F i)) (t i).1
    let eHit : Fin Hit.card ≃ {t // t ∈ Hit} := (Fintype.equivFinOfCardEq (Fintype.card_coe Hit)).symm
    refine ⟨Hit.card, fun _ => ⊤, fun k i => ((eHit k).1 i).1, fun y => ?_⟩
    constructor
    · rintro ⟨x, hx, hsol⟩
      choose t_of ht_mem ht_eq using fun i : Fin m => hK (locEvalHom x (hD_poleFree x hx) (F i))
      let t : Tup := fun i => ⟨t_of i, ht_mem i⟩
      have ht_hit : t ∈ Hit := Finset.mem_filter.mpr ⟨Finset.mem_univ t, x, hx, fun i => ht_eq i⟩
      refine ⟨eHit.symm ⟨t, ht_hit⟩, fun c _ => ?_⟩
      simp only [Equiv.apply_symm_apply]
      apply asEq_sum; intro i _
      exact asEq_zcast_mul p (c i) (asEq_trans p (asEq_symm p (hsol i)) (ht_eq i))
    · rintro ⟨k, hk⟩
      obtain ⟨x, hx, hxt⟩ := (Finset.mem_filter.mp (eHit k).2).2
      refine ⟨x, hx, fun i => ?_⟩
      let ei : Fin m → ZMod p := fun j => if j = i then 1 else 0
      have hci := hk ei Submodule.mem_top
      have hsum_e : ∀ g : Fin m → L, ∑ j : Fin m, zcast p (ei j) * g j = g i := fun g => by
        rw [Finset.sum_eq_single i]
        · simp [ei, zcast]
        · intro j _ hji; simp [ei, hji, zcast]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hsum_e, hsum_e] at hci
      exact asEq_trans p (hxt i) (asEq_symm p hci)
  -- Eliminate degenerate cases `E = ℘(E)` or `L = ℘(L)` via `finite_L_inter_wpE`!
  by_cases hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀
  swap
  · push Not at hNotTriv_E
    obtain ⟨K, hK⟩ := finite_L_inter_wpE (L := L) (E := E) p
    exact hfin_triv ⟨K, fun z => hK z (hNotTriv_E (algebraMap L E z))⟩
  by_cases hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀
  swap
  · push Not at hNotTriv_L
    exact hfin_triv ⟨{0}, fun z => ⟨0, Finset.mem_singleton_self 0, by simpa [ASEq] using hNotTriv_L z⟩⟩
  -- Both `L ≠ ℘(L)` and `E ≠ ℘(E)`! Now deploy Theorems 4A + 4B + 4C + 3C!
  have haddVal_ext : ∀ z : L, addVal vE (algebraMap L E z) = addVal v z := fun z => by
    by_cases hz : z = 0
    · subst hz; simp [addVal]
    · have hiz : algebraMap L E z ≠ 0 := fun h => hz ((algebraMap L E).injective (by simpa using h))
      unfold addVal; simp only [hiz, hz, ↓reduceDIte]
      congr 2
      have h1 : ∀ (a b : WithZero (Multiplicative ℝ)) (ha : a ≠ 0) (hb : b ≠ 0),
          a = b → WithZero.unzero ha = WithZero.unzero hb := by rintro a b ha hb rfl; rfl
      exact h1 _ _ _ _ (hv_ext z)
  -- Step 1: Collect `C_ann` (Theorem 4B) for all `(j₀, P_in, c)` with `j₀ ∈ P_in`!
  choose C_ann hC_ann using fun (triple : {p : Fin r × Finset (Fin r) // p.1 ∈ p.2} × (Fin m → ZMod p)) =>
    rat1_annulus_collapsed_offset_W1 v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_E hNotTriv_L
      hr haG hα_inj he_pos hG_split (rat1W1LinComb p F triple.2) triple.1.1.1 triple.1.1.2 triple.1.2
  -- Step 2: Collect `(C_vert, Bad)` (Theorem 4C) for all `(j₀, j₁, j₂, c)` with `j₁ ≠ j₂`!
  let NePairs : Finset (Fin r × Fin r) := Finset.univ.filter fun q => q.1 ≠ q.2
  have hπ_ne : ∀ q : {q : Fin r × Fin r // q ∈ NePairs}, α q.1.2 - α q.1.1 ≠ 0 := fun q h0 =>
    (Finset.mem_filter.mp q.2).2 (hα_inj (sub_eq_zero.mp h0).symm)
  choose C_vert Bad_of hC_vert using
    fun (quad : Fin r × {q : Fin r × Fin r // q ∈ NePairs} × (Fin m → ZMod p)) =>
      rat1_vertex_sphere_collapsed_W1 v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_E hNotTriv_L
        hr haG hα_inj he_pos hG_split (rat1W1LinComb p F quad.2.2) quad.1 (α quad.2.1.1.2 - α quad.2.1.1.1)
        (hπ_ne quad.2.1)
  -- Form ONE unified finite set `Bad_union : Finset E` of ALL bad residue centers across all `(j₀, q, c)`!
  let Bad_all : Fin r → {q : Fin r × Fin r // q ∈ NePairs} → Finset E := fun j₀ q =>
    Finset.univ.biUnion fun c : Fin m → ZMod p => Bad_of (j₀, q, c)
  let Bad_union : Finset E :=
    Finset.univ.biUnion fun j₀ : Fin r => Finset.univ.biUnion fun q : {q : Fin r × Fin r // q ∈ NePairs} => Bad_all j₀ q
  -- Step 3: Finite descent cover `S_L : Finset L` for `L ∩ (𝒪_E + ℘(E))` mod `℘(L)`!
  obtain ⟨S_L, hSL⟩ := finite_L_inter_OE_add_wpE (L := L) (E := E) vE p hFinRes_E
  obtain ⟨s₀_L, hs₀_L_mem, _⟩ := hSL 0 ⟨0, Or.inl rfl, by simp [asEq_refl]⟩
  let s₀_sub : {s // s ∈ S_L} := ⟨s₀_L, hs₀_L_mem⟩
  -- Step 4: Define the FINITE bucket type `Bkt` (Annulus | Vertex-Good | Vertex-BadBall)!
  -- `Kset x₀` records the collapsed subspace of `F` at `x₀` as a `Finset (Fin m → ZMod p)`.
  let Kset : (x₀ : L) → (hx₀ : G.eval x₀ ≠ 0) → Finset (Fin m → ZMod p) := fun x₀ hx₀ =>
    Finset.univ.filter fun c => c ∈ rat1W1CollapsedSubspace v vE p hv_ext hr haG he_pos hG_split F hx₀
  let Bkt :=
    ({p : Fin r × Finset (Fin r) // p.1 ∈ p.2} × Finset (Fin m → ZMod p)) ⊕
    ((Fin r × {q : Fin r × Fin r // q ∈ NePairs} × Finset (Fin m → ZMod p)) ⊕
     (Fin r × {q : Fin r × Fin r // q ∈ NePairs} × {b // b ∈ Bad_union}))
  -- Classify EVERY `x₀ ∈ D` into a bucket `bktOf x₀ : Bkt` with full geometric witness!
  let V_P : Finset ℝ := NePairs.image fun q => addVal vE (α q.2 - α q.1)
  have hclassify_bkt : ∀ (x₀ : L) (hx₀ : G.eval x₀ ≠ 0),
      ∃ β : Bkt,
        match β with
        | Sum.inl (⟨(j₀, P_in), hj₀⟩, Ks) =>
            Ks = Kset x₀ hx₀ ∧
            ∀ c ∈ Ks, ∃ o : E, HasValGe vE o 0 ∧
              ASEq p (algebraMap L E (locEvalHom x₀ hx₀ (rat1W1LinComb p F c)) - C_ann (⟨(j₀, P_in), hj₀⟩, c)) o
        | Sum.inr (Sum.inl (j₀, q, Ks)) =>
            Ks = Kset x₀ hx₀ ∧
            ∀ c ∈ Ks, ∃ o : E, HasValGe vE o 0 ∧
              ASEq p (algebraMap L E (locEvalHom x₀ hx₀ (rat1W1LinComb p F c)) - C_vert (j₀, q, c)) o
        | Sum.inr (Sum.inr (j₀, q, b)) =>
            addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ ∧
            addVal vE (algebraMap L E x₀ - α j₀) = addVal vE (α q.1.2 - α q.1.1) ∧
            HasValGt vE ((algebraMap L E x₀ - α j₀) / (α q.1.2 - α q.1.1) - b.1) 0 := by
    intro x₀ hx₀
    obtain ⟨j₀, hj₀_rad⟩ := exists_poleRadius_eq (L := L) vE hr α x₀
    by_cases hV : poleRadius (L := L) vE hr α x₀ ∈ V_P
    · -- Vertex sphere!
      obtain ⟨q_raw, hq_mem, hq_val⟩ := Finset.mem_image.mp hV
      let q : {q : Fin r × Fin r // q ∈ NePairs} := ⟨q_raw, hq_mem⟩
      by_cases hbad : ∃ b ∈ Bad_all j₀ q, HasValGt vE ((algebraMap L E x₀ - α j₀) / (α q.1.2 - α q.1.1) - b) 0
      · obtain ⟨b, hb_mem, hb_gt⟩ := hbad
        have hb_u : b ∈ Bad_union :=
          Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hb_mem⟩⟩
        exact ⟨Sum.inr (Sum.inr (j₀, q, ⟨b, hb_u⟩)), hj₀_rad, hj₀_rad.trans hq_val.symm, hb_gt⟩
      · push Not at hbad
        refine ⟨Sum.inr (Sum.inl (j₀, q, Kset x₀ hx₀)), rfl, fun c hc => ?_⟩
        have hc_col : c ∈ rat1W1CollapsedSubspace v vE p hv_ext hr haG he_pos hG_split F hx₀ :=
          (Finset.mem_filter.mp hc).2
        rcases hC_vert (j₀, q, c) x₀ hx₀ hj₀_rad (hj₀_rad.trans hq_val.symm) hc_col with ⟨b, hb, hgt⟩ | ho
        · exfalso
          exact hbad b (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hb⟩) hgt
        · exact ho
    · -- Open annulus!
      let P_in : Finset (Fin r) := Finset.univ.filter fun j =>
        HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀))
      have hj₀_in : j₀ ∈ P_in := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by rw [sub_self]; exact hasValGt_zero vE _⟩
      have hPin : ∀ j ∈ P_in, HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀)) := fun j hj =>
        (Finset.mem_filter.mp hj).2
      have hPout : ∀ j : Fin r, j ∉ P_in → addVal vE (α j - α j₀) < addVal vE (algebraMap L E x₀ - α j₀) := by
        intro j hj
        have hnot : ¬ HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀)) := fun h =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hne_α : α j - α j₀ ≠ 0 := fun h0 => hnot (Or.inl h0)
        have hj_ne : j₀ ≠ j := fun heq => hne_α (by rw [heq, sub_self])
        have hle : addVal vE (α j - α j₀) ≤ addVal vE (algebraMap L E x₀ - α j₀) :=
          not_lt.mp fun hgt => hnot (Or.inr hgt)
        have hmemV : addVal vE (α j - α j₀) ∈ V_P :=
          Finset.mem_image.mpr ⟨(j₀, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩, rfl⟩
        exact lt_of_le_of_ne hle fun heq => hV (by rw [← hj₀_rad, ← heq]; exact hmemV)
      refine ⟨Sum.inl (⟨(j₀, P_in), hj₀_in⟩, Kset x₀ hx₀), rfl, fun c hc => ?_⟩
      have hc_col : c ∈ rat1W1CollapsedSubspace v vE p hv_ext hr haG he_pos hG_split F hx₀ :=
        (Finset.mem_filter.mp hc).2
      exact hC_ann (⟨(j₀, P_in), hj₀_in⟩, c) x₀ hx₀ hj₀_rad hPin hPout hc_col
  -- Pick `bktOf` for every `x₀ ∈ D`!
  choose bktOf hbktOf using fun x : {x // x ∈ D} => hclassify_bkt x.1 (hD_poleFree x.1 x.2)
  -- For each `β : Bkt` hit by some `x ∈ D`, pick ONE basepoint `baseOf β : {x // x ∈ D}`!
  let HitBkt : Finset Bkt := Finset.univ.filter fun β => ∃ x : {x // x ∈ D}, bktOf x = β
  choose baseOf hbaseOf using fun β : {β // β ∈ HitBkt} => (Finset.mem_filter.mp β.2).2
  -- Step 5: Refine each `x ∈ D` by a finite signature `sigOf x : (Fin m → ZMod p) → {s // s ∈ S_L}` relative to `baseOf (bktOf x)`!
  let Sig := (Fin m → ZMod p) → {s // s ∈ S_L}
  let FullBkt := Bkt × Sig
  have hsig_ex : ∀ x : {x // x ∈ D}, ∃ sig : Sig,
      (∀ (jP : {p : Fin r × Finset (Fin r) // p.1 ∈ p.2}) (Ks : Finset (Fin m → ZMod p))
         (hβ : Sum.inl (jP, Ks) ∈ HitBkt),
        bktOf x = Sum.inl (jP, Ks) →
        ∀ c ∈ Ks, ASEq p (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c) -
                          locEvalHom (baseOf ⟨Sum.inl (jP, Ks), hβ⟩).1
                            (hD_poleFree _ (baseOf ⟨Sum.inl (jP, Ks), hβ⟩).2) (rat1W1LinComb p F c)) (sig c).1) ∧
      (∀ (j₀ : Fin r) (q : {q : Fin r × Fin r // q ∈ NePairs}) (Ks : Finset (Fin m → ZMod p))
         (hβ : Sum.inr (Sum.inl (j₀, q, Ks)) ∈ HitBkt),
        bktOf x = Sum.inr (Sum.inl (j₀, q, Ks)) →
        ∀ c ∈ Ks, ASEq p (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c) -
                          locEvalHom (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ⟩).1
                            (hD_poleFree _ (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ⟩).2) (rat1W1LinComb p F c)) (sig c).1) := by
    intro x
    cases hβ_eq : bktOf x with
    | inl p1 =>
      rcases p1 with ⟨jP, Ks⟩
      have hβ : Sum.inl (jP, Ks) ∈ HitBkt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hβ_eq⟩
      set x₀ := baseOf ⟨Sum.inl (jP, Ks), hβ⟩
      have hx_spec := hbktOf x; rw [hβ_eq] at hx_spec
      have hx₀_spec := hbktOf x₀; rw [hbaseOf ⟨Sum.inl (jP, Ks), hβ⟩] at hx₀_spec
      have hsub_ex : ∀ c : Fin m → ZMod p, ∃ s : {s // s ∈ S_L}, c ∈ Ks →
          ASEq p (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c) -
                  locEvalHom x₀.1 (hD_poleFree x₀.1 x₀.2) (rat1W1LinComb p F c)) s.1 := fun c => by
        by_cases hc : c ∈ Ks
        · obtain ⟨o1, ho1_ge, ho1_eq⟩ := hx_spec.2 c hc
          obtain ⟨o2, ho2_ge, ho2_eq⟩ := hx₀_spec.2 c hc
          have hdiff_oe : ASEq p (algebraMap L E (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c) -
              locEvalHom x₀.1 (hD_poleFree x₀.1 x₀.2) (rat1W1LinComb p F c))) (o1 - o2) := by
            rw [map_sub]
            have hrew : algebraMap L E (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c)) -
                algebraMap L E (locEvalHom x₀.1 (hD_poleFree x₀.1 x₀.2) (rat1W1LinComb p F c)) =
                (algebraMap L E (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c)) - C_ann (jP, c)) -
                (algebraMap L E (locEvalHom x₀.1 (hD_poleFree x₀.1 x₀.2) (rat1W1LinComb p F c)) - C_ann (jP, c)) := by ring
            rw [hrew]; exact asEq_sub p ho1_eq ho2_eq
          obtain ⟨s, hs_mem, hs_eq⟩ := hSL _ ⟨o1 - o2, CoupledAS.hasValGe_sub vE ho1_ge ho2_ge, hdiff_oe⟩
          exact ⟨⟨s, hs_mem⟩, fun _ => hs_eq⟩
        · exact ⟨s₀_sub, fun h => (hc h).elim⟩
      choose sig hsig using hsub_ex
      refine ⟨sig, ?_, ?_⟩
      · intro jP' Ks' hβ' heq c hc
        have hpair : (jP, Ks) = (jP', Ks') := Sum.inl.inj heq
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact hsig c hc
      · intro j₀ q Ks' _ heq; exact nomatch heq
    | inr p2 =>
      cases p2 with
      | inl p2a =>
        rcases p2a with ⟨j₀, q, Ks⟩
        have hβ : Sum.inr (Sum.inl (j₀, q, Ks)) ∈ HitBkt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hβ_eq⟩
        set x₀ := baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ⟩
        have hx_spec := hbktOf x; rw [hβ_eq] at hx_spec
        have hx₀_spec := hbktOf x₀; rw [hbaseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ⟩] at hx₀_spec
        have hsub_ex : ∀ c : Fin m → ZMod p, ∃ s : {s // s ∈ S_L}, c ∈ Ks →
            ASEq p (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c) -
                    locEvalHom x₀.1 (hD_poleFree x₀.1 x₀.2) (rat1W1LinComb p F c)) s.1 := fun c => by
          by_cases hc : c ∈ Ks
          · obtain ⟨o1, ho1_ge, ho1_eq⟩ := hx_spec.2 c hc
            obtain ⟨o2, ho2_ge, ho2_eq⟩ := hx₀_spec.2 c hc
            have hdiff_oe : ASEq p (algebraMap L E (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c) -
                locEvalHom x₀.1 (hD_poleFree x₀.1 x₀.2) (rat1W1LinComb p F c))) (o1 - o2) := by
              rw [map_sub]
              have hrew : algebraMap L E (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c)) -
                  algebraMap L E (locEvalHom x₀.1 (hD_poleFree x₀.1 x₀.2) (rat1W1LinComb p F c)) =
                  (algebraMap L E (locEvalHom x.1 (hD_poleFree x.1 x.2) (rat1W1LinComb p F c)) - C_vert (j₀, q, c)) -
                  (algebraMap L E (locEvalHom x₀.1 (hD_poleFree x₀.1 x₀.2) (rat1W1LinComb p F c)) - C_vert (j₀, q, c)) := by ring
              rw [hrew]; exact asEq_sub p ho1_eq ho2_eq
            obtain ⟨s, hs_mem, hs_eq⟩ := hSL _ ⟨o1 - o2, CoupledAS.hasValGe_sub vE ho1_ge ho2_ge, hdiff_oe⟩
            exact ⟨⟨s, hs_mem⟩, fun _ => hs_eq⟩
          · exact ⟨s₀_sub, fun h => (hc h).elim⟩
        choose sig hsig using hsub_ex
        refine ⟨sig, ?_, ?_⟩
        · intro jP' Ks' _ heq; exact nomatch heq
        · intro j₀' q' Ks' hβ' heq c hc
          have htriple : (j₀, q, Ks) = (j₀', q', Ks') := Sum.inl.inj (Sum.inr.inj heq)
          rcases Prod.mk.inj htriple with ⟨rfl, hqK⟩
          rcases Prod.mk.inj hqK with ⟨rfl, rfl⟩
          exact hsig c hc
      | inr p2b =>
        refine ⟨fun _ => s₀_sub, ?_, ?_⟩
        · intro jP' Ks' _ heq; exact nomatch heq
        · intro j₀' q' Ks' _ heq; exact nomatch heq
  choose sigOf hsigOf using hsig_ex
  -- Step 6: Any two `x₁, x₂ ∈ D` with the SAME `(bktOf, sigOf)` agree on ALL collapsed linear combinations of `x₂`!
  have hsame_coset : ∀ (x₁ x₂ : {x // x ∈ D}),
      bktOf x₁ = bktOf x₂ → sigOf x₁ = sigOf x₂ →
      ∀ c ∈ rat1W1CollapsedSubspace v vE p hv_ext hr haG he_pos hG_split F (hD_poleFree x₂.1 x₂.2),
        ASEq p (locEvalHom x₁.1 (hD_poleFree x₁.1 x₁.2) (rat1W1LinComb p F c))
               (locEvalHom x₂.1 (hD_poleFree x₂.1 x₂.2) (rat1W1LinComb p F c)) := by
    intro x₁ x₂ hbkt hsig c hc
    have hb1 := hbktOf x₁
    have hb2 := hbktOf x₂
    cases hβ : bktOf x₂ with
    | inl p1 =>
      rcases p1 with ⟨jP, Ks⟩
      rw [hβ] at hb2
      have hc_Ks : c ∈ Ks := hb2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      have hβ_hit : Sum.inl (jP, Ks) ∈ HitBkt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₂, hβ⟩
      have h1 := (hsigOf x₁).1 jP Ks hβ_hit (hbkt.trans hβ) c hc_Ks
      have h2 := (hsigOf x₂).1 jP Ks hβ_hit hβ c hc_Ks
      rw [hsig] at h1
      have hdiff := asEq_sub p h1 h2
      have hrew1 : (locEvalHom x₁.1 (hD_poleFree x₁.1 x₁.2) (rat1W1LinComb p F c) -
            locEvalHom (baseOf ⟨Sum.inl (jP, Ks), hβ_hit⟩).1
              (hD_poleFree _ (baseOf ⟨Sum.inl (jP, Ks), hβ_hit⟩).2) (rat1W1LinComb p F c)) -
          (locEvalHom x₂.1 (hD_poleFree x₂.1 x₂.2) (rat1W1LinComb p F c) -
            locEvalHom (baseOf ⟨Sum.inl (jP, Ks), hβ_hit⟩).1
              (hD_poleFree _ (baseOf ⟨Sum.inl (jP, Ks), hβ_hit⟩).2) (rat1W1LinComb p F c)) =
          locEvalHom x₁.1 (hD_poleFree x₁.1 x₁.2) (rat1W1LinComb p F c) -
          locEvalHom x₂.1 (hD_poleFree x₂.1 x₂.2) (rat1W1LinComb p F c) := by ring
      rw [hrew1, sub_self] at hdiff; unfold ASEq at hdiff ⊢; rwa [sub_zero] at hdiff
    | inr p2 =>
      cases p2 with
      | inl p2a =>
        rcases p2a with ⟨j₀, q, Ks⟩
        rw [hβ] at hb2
        have hc_Ks : c ∈ Ks := hb2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
        have hβ_hit : Sum.inr (Sum.inl (j₀, q, Ks)) ∈ HitBkt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₂, hβ⟩
        have h1 := (hsigOf x₁).2 j₀ q Ks hβ_hit (hbkt.trans hβ) c hc_Ks
        have h2 := (hsigOf x₂).2 j₀ q Ks hβ_hit hβ c hc_Ks
        rw [hsig] at h1
        have hdiff := asEq_sub p h1 h2
        have hrew1 : (locEvalHom x₁.1 (hD_poleFree x₁.1 x₁.2) (rat1W1LinComb p F c) -
              locEvalHom (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ_hit⟩).1
                (hD_poleFree _ (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ_hit⟩).2) (rat1W1LinComb p F c)) -
            (locEvalHom x₂.1 (hD_poleFree x₂.1 x₂.2) (rat1W1LinComb p F c) -
              locEvalHom (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ_hit⟩).1
                (hD_poleFree _ (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ_hit⟩).2) (rat1W1LinComb p F c)) =
            locEvalHom x₁.1 (hD_poleFree x₁.1 x₁.2) (rat1W1LinComb p F c) -
            locEvalHom x₂.1 (hD_poleFree x₂.1 x₂.2) (rat1W1LinComb p F c) := by ring
        rw [hrew1, sub_self] at hdiff; unfold ASEq at hdiff ⊢; rwa [sub_zero] at hdiff
      | inr p2b =>
        -- Type C (Bad residue ball): `x₁` lies directly inside `B°(x₂, poleRadius x₂)`!
        rcases p2b with ⟨j₀, q, b⟩
        rw [hβ] at hb2
        rw [hbkt, hβ] at hb1
        set π_v := α q.1.2 - α q.1.1
        have hπv_ne : π_v ≠ 0 := hπ_ne q
        have hdiff_gt : HasValGt vE ((algebraMap L E x₁.1 - algebraMap L E x₂.1) / π_v) 0 := by
          have hrew : (algebraMap L E x₁.1 - algebraMap L E x₂.1) / π_v =
              ((algebraMap L E x₁.1 - α j₀) / π_v - b.1) - ((algebraMap L E x₂.1 - α j₀) / π_v - b.1) := by ring
          rw [hrew]; exact hasValGt_sub vE hb1.2.2 hb2.2.2
        have hmul_gt : HasValGt vE (algebraMap L E (x₁.1 - x₂.1)) (addVal vE π_v) := by
          have hrew : algebraMap L E (x₁.1 - x₂.1) = π_v * ((algebraMap L E x₁.1 - algebraMap L E x₂.1) / π_v) := by
            rw [map_sub]; field_simp [hπv_ne]
          rw [hrew]
          have hm := hasValGt_mul_of_ge_gt vE (Or.inr (le_refl (addVal vE π_v))) hdiff_gt
          rwa [add_zero] at hm
        have hx1_in_ball : HasValGt v (x₁.1 - x₂.1) (poleRadius (L := L) vE hr α x₂.1) := by
          rw [← hb2.1, hb2.2.1]
          unfold HasValGt at hmul_gt ⊢
          rwa [map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective, haddVal_ext] at hmul_gt
        have hcol_x1 := hc x₁.1 hx1_in_ball
        exact hcol_x1
  -- Step 7: Index all hit `(bkt, sig)` pairs by `Fin HitFull.card`!
  let HitFull : Finset FullBkt := Finset.univ.filter fun fb =>
    ∃ x : {x // x ∈ D}, bktOf x = fb.1 ∧ sigOf x = fb.2
  let eFull : Fin HitFull.card ≃ {fb // fb ∈ HitFull} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe HitFull)).symm
  choose witOf hwit_bkt hwit_sig using fun k : Fin HitFull.card =>
    (Finset.mem_filter.mp (eFull k).2).2
  refine ⟨HitFull.card,
    fun k => rat1W1CollapsedSubspace v vE p hv_ext hr haG he_pos hG_split F (hD_poleFree (witOf k).1 (witOf k).2),
    fun k i => locEvalHom (witOf k).1 (hD_poleFree (witOf k).1 (witOf k).2) (F i),
    fun y => ?_⟩
  constructor
  · rintro ⟨x, hx, hsol⟩
    let xs : {x // x ∈ D} := ⟨x, hx⟩
    have hfb_mem : (bktOf xs, sigOf xs) ∈ HitFull :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, xs, rfl, rfl⟩
    let k : Fin HitFull.card := eFull.symm ⟨(bktOf xs, sigOf xs), hfb_mem⟩
    have hwk_bkt : bktOf xs = bktOf (witOf k) := by
      have h1 := hwit_bkt k; dsimp only [k] at h1; simp only [Equiv.apply_symm_apply] at h1; exact h1.symm
    have hwk_sig : sigOf xs = sigOf (witOf k) := by
      have h1 := hwit_sig k; dsimp only [k] at h1; simp only [Equiv.apply_symm_apply] at h1; exact h1.symm
    refine ⟨k, fun c hc => ?_⟩
    have hsame := hsame_coset xs (witOf k) hwk_bkt hwk_sig c hc
    rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb] at hsame
    have hxy : ASEq p (∑ i : Fin m, zcast p (c i) * locEvalHom x (hD_poleFree x hx) (F i))
        (∑ i : Fin m, zcast p (c i) * y i) := by
      apply asEq_sum; intro i _; exact asEq_zcast_mul p (c i) (hsol i)
    exact asEq_trans p (asEq_symm p hxy) hsame
  · rintro ⟨k, hk⟩
    have haff : ∀ c ∈ rat1W1CollapsedSubspace v vE p hv_ext hr haG he_pos hG_split F
        (hD_poleFree (witOf k).1 (witOf k).2),
        ASEq p (∑ i : Fin m, zcast p (c i) * locEvalHom (witOf k).1 (hD_poleFree (witOf k).1 (witOf k).2) (F i))
               (∑ i : Fin m, zcast p (c i) * y i) := fun c hc => asEq_symm p (hk c hc)
    obtain ⟨x, hx_ball, hsol⟩ := (exact_rat1_shell_W1_image v vE p hv_ext hHensel hNontriv hr haG he_pos hG_split
      F (hD_poleFree (witOf k).1 (witOf k).2) y).mpr haff
    have hx_D : x ∈ D := hD_ball (witOf k).1 (witOf k).2 x hx_ball
    exact ⟨x, hx_D, hsol⟩

/-- **COROLLARY 4D' (Full Punctured Affine Line `{x : L | G.eval x ≠ 0}`, Including `r = 0` Polynomials!):**
For ANY `G : Polynomial L` splitting over a finite perfect extension `E / L` with ANY number `r ≥ 0`
of roots (so BOTH genuine rational functions `r ≥ 1` AND global polynomials `r = 0` are covered uniformly!)
and ANY `F : Fin m → Localization.Away G`, the global `W_1`-image of `F` on `{x : L | G.eval x ≠ 0}`
is a **FINITE UNION OF AFFINE `𝔽_p`-COSETS**! -/
theorem rat1_general_full_domain_finite_union_cosets_W1
    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r m : ℕ} {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Fin m → Localization.Away G) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod p) (Fin m → ZMod p)) (a : Fin N → Fin m → L),
      ∀ y : Fin m → L,
        (∃ (x : L) (hx : G.eval x ≠ 0), ∀ i : Fin m, ASEq p (locEvalHom x hx (F i)) (y i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          ASEq p (∑ i : Fin m, zcast p (c i) * y i) (∑ i : Fin m, zcast p (c i) * a k i) := by
  classical
  cases r with
  | zero =>
    -- `r = 0`: `G` is a nonzero constant `C cG`, so `F i` is a global polynomial `P i : Polynomial L`!
    have hG_deg0 : G.natDegree = 0 := by
      have h1 : (G.map (algebraMap L E)).natDegree = 0 := by
        rw [hG_split]; simp [Polynomial.natDegree_C]
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap L E).injective] at h1
    have hG_C : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hG_deg0
    have hG0_ne : G.coeff 0 ≠ 0 := fun h0 => by
      have hG0 : G = 0 := by rw [hG_C, h0, map_zero]
      rw [hG0, Polynomial.map_zero] at hG_split
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hG_split
      exact haG (Polynomial.C_eq_zero.mp hG_split.symm)
    -- Lift each `F i : Localization.Away G` to an actual polynomial `P i : Polynomial L`!
    have hpoly_of : ∀ i : Fin m, ∃ P : Polynomial L,
        ∀ (x : L) (hx : G.eval x ≠ 0), locEvalHom x hx (F i) = P.eval x := fun i => by
      obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hFeq⟩ := IsLocalization.surj (Submonoid.powers G) (F i)
      refine ⟨Polynomial.C ((G.coeff 0) ^ k)⁻¹ * f, fun x hx => ?_⟩
      have hGx : G.eval x = G.coeff 0 := by conv_lhs => rw [hG_C]; simp
      have h1 := congrArg (locEvalHom x hx) hFeq
      rw [map_mul] at h1
      have hlift : ∀ H : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G) H) = H.eval x := fun H => by
        dsimp only [locEvalHom]; rw [IsLocalization.Away.lift_eq]; rfl
      rw [hlift, hlift] at h1
      simp only [Polynomial.eval_pow, hGx] at h1
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← div_eq_inv_mul, eq_div_iff (pow_ne_zero k hG0_ne)]
      exact h1
    choose P hP using hpoly_of
    -- By Wave 7's `exact_multivar_W1_global_image` (or directly `exact_coupled_AS_global_image`),
    -- the global polynomial image of `P` on `L` is a SINGLE affine `𝔽_p`-coset!
    have hGx_ne : ∀ x : L, G.eval x ≠ 0 := fun x => by rw [hG_C, Polynomial.eval_C]; exact hG0_ne
    -- Use `exact_coupled_AS_image` on `B°(0, -R)`? Better: embed `P i` into `MvPolynomial (Fin 1) L` and apply `exact_multivar_W1_global_image`!
    let toMv : Polynomial L →+* MvPolynomial (Fin 1) L :=
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L)).toRingHom
    have htoMv_ev : ∀ (Q : Polynomial L) (x : L), MvPolynomial.eval (fun _ : Fin 1 => x) (toMv Q) = Q.eval x := fun Q x => by
      dsimp only [toMv]; induction Q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
      | monomial k a => simp [Polynomial.aeval_monomial]
    let Qmv : Fin m → MvPolynomial (Fin 1) L := fun i => toMv (P i)
    refine ⟨1, fun _ => mvGlobalCollapsedSubspace p Qmv, fun _ i => (P i).eval 0, fun y => ?_⟩
    have hglob := exact_multivar_W1_global_image v p hHensel hNontriv Qmv y
    constructor
    · rintro ⟨x, hx, hsol⟩
      refine ⟨0, fun c hc => ?_⟩
      have h1 := hglob.mp ⟨fun _ => x, fun i => by rw [htoMv_ev, ← hP i x hx]; exact hsol i⟩ c hc
      have hev0 : ∀ i, MvPolynomial.eval 0 (Qmv i) = (P i).eval 0 := fun i => htoMv_ev (P i) 0
      simpa only [hev0] using asEq_symm p h1
    · rintro ⟨_, hk⟩
      have hev0 : ∀ i, MvPolynomial.eval 0 (Qmv i) = (P i).eval 0 := fun i => htoMv_ev (P i) 0
      obtain ⟨xv, hxv⟩ := hglob.mpr fun c hc => by
        simpa only [hev0] using asEq_symm p (hk c hc)
      refine ⟨xv 0, hGx_ne (xv 0), fun i => ?_⟩
      have hxv_eq : (fun _ : Fin 1 => xv 0) = xv := funext fun j => by rw [Subsingleton.elim j 0]
      rw [hP i (xv 0) (hGx_ne (xv 0)), ← htoMv_ev (P i) (xv 0), hxv_eq]
      exact hxv i
  | succ r' =>
    exact rat1_general_global_finite_union_cosets_W1 v vE p hv_ext hHensel hHensel_E hNontriv hFinRes_E
      (Nat.succ_pos r') haG hα_inj he_pos hG_split F {x : L | G.eval x ≠ 0} (fun _ hx => hx)
      (fun x₀ hx₀ x hx => (eval_G_ball_const_val v vE hv_ext (Nat.succ_pos r') haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1)

/-- **COROLLARY 4E (Split-Denominator Pure-`L` Global 1-Variable Rational $W_1$ Theorem):**
When the common denominator `G : Polynomial L` splits over `L` itself (taking `E = L`), ONLY the
pure `L`-hypotheses (`PerfectRing L p`, `hHensel`, `hNontriv`, `hFinRes`) are needed! -/
theorem rat1_split_global_finite_union_cosets_W1
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {r m : ℕ} {G : Polynomial L}
    {aG : L} (haG : aG ≠ 0) {α : Fin r → L} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (F : Fin m → Localization.Away G) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod p) (Fin m → ZMod p)) (a : Fin N → Fin m → L),
      ∀ y : Fin m → L,
        (∃ (x : L) (hx : G.eval x ≠ 0), ∀ i : Fin m, ASEq p (locEvalHom x hx (F i)) (y i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          ASEq p (∑ i : Fin m, zcast p (c i) * y i) (∑ i : Fin m, zcast p (c i) * a k i) :=
  rat1_general_full_domain_finite_union_cosets_W1 (L := L) (E := L) v v p
    (fun _ => rfl) hHensel hHensel hNontriv hFinRes haG hα_inj he_pos
    (by simpa [Polynomial.map_id] using hG_split) F

/-- **COROLLARY 4F (Ordinary 1-Variable Rational Fraction Tuple `(f_1(X)/g_1(X), ..., f_m(X)/g_m(X))`):**
Direct, localization-free statement for ANY `m`-tuple of ordinary 1-variable rational functions
`(f i / g i)` (`g i ≠ 0`) whose common denominator `G := ∏ i, g i` splits in a finite perfect
extension `(E, vE)` of `(L, v)`: the `W_1`-image of `x ↦ (f_1(x)/g_1(x), ..., f_m(x)/g_m(x))` on
`{x : L | ∀ i, (g i).eval x ≠ 0}` is a **FINITE UNION OF AFFINE `𝔽_p`-COSETS**! -/
theorem rat1_poly_frac_global_finite_union_cosets_W1
    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r m : ℕ} (f g : Fin m → Polynomial L)
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : (∏ i : Fin m, g i).map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod p) (Fin m → ZMod p)) (a : Fin N → Fin m → L),
      ∀ y : Fin m → L,
        (∃ x : L, (∀ i : Fin m, (g i).eval x ≠ 0) ∧
          ∀ i : Fin m, ASEq p ((f i).eval x / (g i).eval x) (y i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          ASEq p (∑ i : Fin m, zcast p (c i) * y i) (∑ i : Fin m, zcast p (c i) * a k i) := by
  classical
  let G : Polynomial L := ∏ i : Fin m, g i
  let F : Fin m → Localization.Away G := fun i =>
    IsLocalization.mk' (Localization.Away G) (f i * ∏ j ∈ Finset.univ.erase i, g j)
      (⟨G ^ 1, 1, rfl⟩ : Submonoid.powers G)
  obtain ⟨N, S, a, hspec⟩ := rat1_general_full_domain_finite_union_cosets_W1 v vE p
    hv_ext hHensel hHensel_E hNontriv hFinRes_E haG hα_inj he_pos hG_split F
  refine ⟨N, S, a, fun y => ?_⟩
  rw [← hspec y]
  have hFi_eval : ∀ (x : L) (hGx : G.eval x ≠ 0) (i : Fin m),
      locEvalHom x hGx (F i) = (f i).eval x / (g i).eval x := fun x hGx i => by
    have hgx : ∀ j : Fin m, (g j).eval x ≠ 0 := fun j => by
      dsimp only [G] at hGx; rw [Polynomial.eval_prod] at hGx
      exact (Finset.prod_ne_zero_iff.mp hGx) j (Finset.mem_univ j)
    dsimp only [F]
    have hmk := locEvalHom_mk x hGx (f i * ∏ j ∈ Finset.univ.erase i, g j) 1
    have hG_split_i : G.eval x = (g i).eval x * ∏ j ∈ Finset.univ.erase i, (g j).eval x := by
      dsimp only [G]; rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hprod_ne : ∏ j ∈ Finset.univ.erase i, (g j).eval x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hgx j
    rw [hmk, pow_one, Polynomial.eval_mul, Polynomial.eval_prod, hG_split_i]
    field_simp [hgx i, hprod_ne]
  constructor
  · rintro ⟨x, hgx, hsol⟩
    have hGx : G.eval x ≠ 0 := by
      dsimp only [G]; rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hgx i
    refine ⟨x, hGx, fun i => ?_⟩
    rw [hFi_eval x hGx i]; exact hsol i
  · rintro ⟨x, hGx, hsol⟩
    have hgx : ∀ i : Fin m, (g i).eval x ≠ 0 := fun i => by
      rw [Polynomial.eval_prod] at hGx
      exact (Finset.prod_ne_zero_iff.mp hGx) i (Finset.mem_univ i)
    refine ⟨x, hgx, fun i => ?_⟩
    rw [← hFi_eval x hGx i]; exact hsol i

/-- **COROLLARY 4G (Arbitrary Open/Closed Balls & Annuli Centered at ANY `x_c ∈ L`):**
For ANY 1-variable rational tuple `(f_1/g_1, ..., f_m/g_m)` and ANY valuation-defined annulus/ball
`D_val := {x ∈ L | ∀ i, (g i).eval x ≠ 0 ∧ x ≠ x_c ∧ addVal v (x - x_c) ∈ I}` (for ANY set `I : Set ℝ`,
covering open balls, closed balls, open/closed/half-open annuli, and arbitrary unions of spheres centered
at `x_c`!), the `W_1`-image on `D_val` (and hence also on `D_val ∪ {x_c}`) is a **FINITE UNION OF AFFINE `𝔽_p`-COSETS**! -/
theorem rat1_poly_frac_ball_annulus_finite_union_cosets_W1
    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r m : ℕ} (f g : Fin m → Polynomial L) (x_c : L) (I : Set ℝ)
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : ((Polynomial.X - Polynomial.C x_c) * ∏ i : Fin m, g i).map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod p) (Fin m → ZMod p)) (a : Fin N → Fin m → L),
      ∀ y : Fin m → L,
        (∃ x : L, (∀ i : Fin m, (g i).eval x ≠ 0) ∧ x ≠ x_c ∧ addVal v (x - x_c) ∈ I ∧
          ∀ i : Fin m, ASEq p ((f i).eval x / (g i).eval x) (y i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          ASEq p (∑ i : Fin m, zcast p (c i) * y i) (∑ i : Fin m, zcast p (c i) * a k i) := by
  classical
  let G : Polynomial L := (Polynomial.X - Polynomial.C x_c) * ∏ i : Fin m, g i
  -- Notice `r ≥ 1` automatically because `algebraMap L E x_c` is a root of `G.map ι`!
  have hr : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    have hev : (G.map (algebraMap L E)).eval (algebraMap L E x_c) = 0 := by
      dsimp only [G]; rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp
    rw [hG_split] at hev
    subst hr0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Polynomial.eval_C] at hev
    exact haG hev
  -- Find the index `j_c : Fin r` with `α j_c = algebraMap L E x_c`!
  have hxc_root : ∃ j_c : Fin r, α j_c = algebraMap L E x_c := by
    have hev : (G.map (algebraMap L E)).eval (algebraMap L E x_c) = 0 := by
      dsimp only [G]; rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; simp
    rw [hG_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev
    have hprod0 : ∏ j : Fin r, ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E x_c) = 0 :=
      (mul_eq_zero.mp hev).resolve_left haG
    obtain ⟨j_c, _, hjc⟩ := Finset.prod_eq_zero_iff.mp hprod0
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hjc
    exact ⟨j_c, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hjc)).symm⟩
  obtain ⟨j_c, hj_c⟩ := hxc_root
  have haddVal_ext : ∀ z : L, addVal vE (algebraMap L E z) = addVal v z := fun z => by
    by_cases hz : z = 0
    · subst hz; simp [addVal]
    · have hiz : algebraMap L E z ≠ 0 := fun h => hz ((algebraMap L E).injective (by simpa using h))
      unfold addVal; simp only [hiz, hz, ↓reduceDIte]
      congr 2
      have h1 : ∀ (a b : WithZero (Multiplicative ℝ)) (ha : a ≠ 0) (hb : b ≠ 0),
          a = b → WithZero.unzero ha = WithZero.unzero hb := by rintro a b ha hb rfl; rfl
      exact h1 _ _ _ _ (hv_ext z)
  let D : Set L := {x : L | G.eval x ≠ 0 ∧ addVal v (x - x_c) ∈ I}
  have hD_ball : ∀ x₀ ∈ D, ∀ x : L, HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀) → x ∈ D := by
    intro x₀ hx₀ x hx_ball
    refine ⟨(eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀.1 le_rfl (by simpa using hx_ball)).1, ?_⟩
    have hx₀_ne : x₀ - x_c ≠ 0 := fun h0 => hx₀.1 (by dsimp only [G]; simp [sub_eq_zero.mp h0])
    have hle_rad : addVal v (x₀ - x_c) ≤ poleRadius (L := L) vE hr α x₀ := by
      rw [← haddVal_ext, map_sub, ← hj_c]; exact le_poleRadius (L := L) vE hr α x₀ j_c
    have hgt : HasValGt v (x - x₀) (addVal v (x₀ - x_c)) := hasValGt_mono v hle_rad hx_ball
    have hrew : x - x_c = (x₀ - x_c) + (x - x₀) := by ring
    have ⟨_, hval⟩ := addVal_add_eq_of_hasValGt v hx₀_ne hgt
    rw [hrew, hval]; exact hx₀.2
  let F : Fin m → Localization.Away G := fun i =>
    IsLocalization.mk' (Localization.Away G) (f i * (Polynomial.X - Polynomial.C x_c) * ∏ j ∈ Finset.univ.erase i, g j)
      (⟨G ^ 1, 1, rfl⟩ : Submonoid.powers G)
  obtain ⟨N, S, a, hspec⟩ := rat1_general_global_finite_union_cosets_W1 v vE p
    hv_ext hHensel hHensel_E hNontriv hFinRes_E hr haG hα_inj he_pos hG_split F D (fun _ hx => hx.1) hD_ball
  refine ⟨N, S, a, fun y => ?_⟩
  rw [← hspec y]
  have hFi_eval : ∀ (x : L) (hGx : G.eval x ≠ 0) (i : Fin m),
      locEvalHom x hGx (F i) = (f i).eval x / (g i).eval x := fun x hGx i => by
    have hxc : x - x_c ≠ 0 := fun h0 => hGx (by dsimp only [G]; simp [sub_eq_zero.mp h0])
    have hgx : ∀ j : Fin m, (g j).eval x ≠ 0 := fun j => by
      dsimp only [G] at hGx; rw [Polynomial.eval_mul, Polynomial.eval_prod] at hGx
      exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hGx)) j (Finset.mem_univ j)
    dsimp only [F]
    have hmk := locEvalHom_mk x hGx (f i * (Polynomial.X - Polynomial.C x_c) * ∏ j ∈ Finset.univ.erase i, g j) 1
    have hG_ev : G.eval x = (x - x_c) * ((g i).eval x * ∏ j ∈ Finset.univ.erase i, (g j).eval x) := by
      dsimp only [G]; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hprod_ne : ∏ j ∈ Finset.univ.erase i, (g j).eval x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hgx j
    rw [hmk, pow_one, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, hG_ev]
    field_simp [hxc, hgx i, hprod_ne]
  constructor
  · rintro ⟨x, hgx, hxc, hI, hsol⟩
    have hGx : G.eval x ≠ 0 := by
      dsimp only [G]; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
      exact mul_ne_zero (sub_ne_zero.mpr hxc) (Finset.prod_ne_zero_iff.mpr fun i _ => hgx i)
    refine ⟨x, ⟨hGx, hI⟩, fun i => ?_⟩
    rw [hFi_eval x hGx i]; exact hsol i
  · rintro ⟨x, ⟨hGx, hI⟩, hsol⟩
    have hxc : x ≠ x_c := fun h0 => hGx (by dsimp only [G]; simp [h0])
    have hgx : ∀ j : Fin m, (g j).eval x ≠ 0 := fun j => by
      dsimp only [G] at hGx; rw [Polynomial.eval_mul, Polynomial.eval_prod] at hGx
      exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hGx)) j (Finset.mem_univ j)
    refine ⟨x, hgx, hxc, hI, fun i => ?_⟩
    rw [← hFi_eval x hGx i]; exact hsol i

end GlobalGeneralRational

/-! ## Section 5: 2-Variable Rational Collapses & Exact Pure-Rational `IP` Boundary -/

section Rat2AndPureRationalIP

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- **THEOREM 5A (Global Surjectivity of `(X, Y, X / (Y^p - Y - X))` — Debunking the 2-Var AS Pole Mirage):**
For EVERY prime `p ≥ 2` and EVERY perfect rank-1 valued field `(L, v)` with `hHensel` and `hNontriv`,
the 2-variable rational map `(x, y) ↦ (x, y, x / (y^p - y - x))` on `{(x, y) | y^p - y - x ≠ 0}`
is **GLOBALLY SURJECTIVE** onto `(L / ℘(L))^3` (a single affine coset)!
Uses the double-adjoint identity `asReduce(Δ⁻¹ ℘(℘(V))) = ℘(℘(Δ^{-1/p^2})) · V` (crediting `dreamer-bee` `#34`). -/
theorem rat2_X_Y_XdivWpYsubX_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (a b c : L) :
    ∃ x y : L, y ^ p - y - x ≠ 0 ∧
      ASEq p x a ∧ ASEq p y b ∧ ASEq p (x / (y ^ p - y - x)) c := by
  classical
  obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
  have hvπ_pos : 0 < addVal v π := (val_lt_one_iff_hasValGt_zero v π).mp hπ_lt |>.resolve_left hπ_ne
  let d : L := b ^ p - b - a
  -- Choose `k ≥ 1` large enough that `addVal v (π⁻¹ ^ k) < min 0 (addVal v d)`!
  obtain ⟨k0, hk0⟩ := exists_nat_gt ((max 0 (-addVal v d) + 1) / addVal v π)
  let k : ℕ := max 1 k0
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 k0)
  let w : L := (π ^ k)⁻¹
  have hw_ne : w ≠ 0 := inv_ne_zero (pow_ne_zero k hπ_ne)
  have hw_val : addVal v w = -(k : ℝ) * addVal v π := by
    dsimp only [w]; rw [CoupledAS.addVal_inv v (pow_ne_zero k hπ_ne), CoupledAS.addVal_pow v hπ_ne k]; ring
  have hw_lt0 : addVal v w < 0 := by
    rw [hw_val]; have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  have hw_lt_d : addVal v w < addVal v d := by
    have h1 : max 0 (-addVal v d) + 1 < (k0 : ℝ) * addVal v π := (div_lt_iff₀ hvπ_pos).mp hk0
    have h2 : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 k0
    have h3 : -addVal v d ≤ max 0 (-addVal v d) := le_max_right _ _
    rw [hw_val]; nlinarith
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  -- Compute `Δ := d + wp p w = d + w^p - w`: `w^p` strictly dominates both `-w` and `d`!
  let Δ : L := d + wp p w
  have hwp_val : addVal v (w ^ p) = (p : ℝ) * addVal v w := CoupledAS.addVal_pow v hw_ne p
  have hwp_ne : w ^ p ≠ 0 := pow_ne_zero p hw_ne
  have hrest_gt : HasValGt v (d - w) (addVal v (w ^ p)) := by
    apply hasValGt_sub v
    · by_cases hd0 : d = 0
      · exact Or.inl hd0
      · right; rw [hwp_val]; nlinarith
    · right; rw [hwp_val]; nlinarith
  have hΔ_rew : Δ = w ^ p + (d - w) := by dsimp only [Δ, wp]; ring
  have ⟨hΔ_ne, hΔ_val⟩ := addVal_add_eq_of_hasValGt v hwp_ne (y := d - w) hrest_gt
  rw [← hΔ_rew] at hΔ_ne hΔ_val
  have hΔ_lt0 : addVal v Δ < 0 := by rw [hΔ_val, hwp_val]; nlinarith
  -- Now set `f(V) := C ((a - wp p w) / Δ) + C Δ⁻¹ * (X ^ (p ^ 2) - C (2 : L) * X ^ p + X)`!
  let f : Polynomial L :=
    Polynomial.C ((a - wp p w) / Δ) +
    Polynomial.C Δ⁻¹ * (Polynomial.X ^ (p ^ 2) - Polynomial.C (2 : L) * Polynomial.X ^ p + Polynomial.X)
  -- Compute `(asReduce p f).coeff 1 = z + (-2 * z^p + z^(p^2))` where `z := frobInv p 2 Δ⁻¹` has `addVal v z > 0`!
  set z : L := frobInv p 2 Δ⁻¹
  have hz_pow2 : z ^ (p ^ 2) = Δ⁻¹ := frobInv_pow_p_iter p 2 Δ⁻¹
  have hz_ne : z ≠ 0 := fun h0 => by
    have : (0 : L) ^ (p ^ 2) = Δ⁻¹ := by rwa [h0] at hz_pow2
    rw [zero_pow (pow_ne_zero 2 (Fact.out : Nat.Prime p).ne_zero)] at this
    exact inv_ne_zero hΔ_ne this.symm
  have hz_val : ((p ^ 2 : ℕ) : ℝ) * addVal v z = -addVal v Δ := by
    rw [← CoupledAS.addVal_pow v hz_ne (p ^ 2), hz_pow2, CoupledAS.addVal_inv v hΔ_ne]
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos (Fact.out : Nat.Prime p).pos 2
  have hz_pos : 0 < addVal v z := by nlinarith
  have hz_frob1 : frobInv p 1 Δ⁻¹ = z ^ p := by
    apply (frobeniusEquiv L p).injective
    change (frobInv p 1 Δ⁻¹) ^ p = (z ^ p) ^ p
    have h1 : (frobInv p 1 Δ⁻¹) ^ (p ^ 1) = Δ⁻¹ := frobInv_pow_p_iter p 1 Δ⁻¹
    rw [pow_one] at h1
    rw [h1, ← pow_mul, ← pow_two, hz_pow2]
  have hred_f : asReduce p f =
      Polynomial.C ((a - wp p w) / Δ) + Polynomial.monomial 1 (z - 2 * z ^ p + z ^ (p ^ 2)) := by
    have hsplit_f : f = Polynomial.monomial 0 ((a - wp p w) / Δ) +
        (Polynomial.monomial (p ^ 2) Δ⁻¹ +
          (Polynomial.monomial p (-(2 : L) * Δ⁻¹) + Polynomial.monomial 1 Δ⁻¹)) := by
      dsimp only [f]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul, map_neg, map_ofNat]
      ring
    rw [hsplit_f, asReduce_add, asReduce_add, asReduce_add,
      asReduce_monomial, asReduce_monomial, asReduce_monomial, asReduce_monomial]
    have hsp0 : splitP p 0 = (0, 0) := splitP_zero p
    have hsp1 : splitP p 1 = (0, 1) :=
      splitP_unique p Nat.one_ne_zero (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) (by ring)
    have hspp : splitP p p = (1, 1) :=
      splitP_unique p (Fact.out : Nat.Prime p).ne_zero (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) (by ring)
    have hspp2 : splitP p (p ^ 2) = (2, 1) :=
      splitP_unique p (pow_ne_zero 2 (Fact.out : Nat.Prime p).ne_zero)
        (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) (by ring)
    rw [hsp0, hsp1, hspp, hspp2, frobInv_zero, frobInv_zero, map_mul, map_neg, map_ofNat, hz_frob1,
      Polynomial.monomial_zero_left]
    change Polynomial.C ((a - wp p w) / Δ) +
      (Polynomial.monomial 1 z + (Polynomial.monomial 1 (-(2 : L) * z ^ p) + Polynomial.monomial 1 Δ⁻¹)) = _
    rw [← hz_pow2, ← map_add, ← map_add]
    congr 2; ring
  -- Strict dominance: `addVal v z < addVal v (-2 * z^p)` and `addVal v z < addVal v (z^(p^2))`, so `coeff 1 ≠ 0`!
  have hcoeff1_ne : (asReduce p f).coeff 1 ≠ 0 := by
    rw [hred_f, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_monomial_same]
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    have htail_gt : HasValGt v (-(2 : L) * z ^ p + z ^ (p ^ 2)) (addVal v z) := by
      apply hasValGt_add v
      · have h2ge : HasValGe v (-(2 : L)) 0 := by
          have h2_eq : (2 : L) = ((2 : ℕ) : L) := by norm_num
          rw [h2_eq]; exact CoupledAS.hasValGe_neg v (nat_hasValGe_zero v 2)
        have hzp_gt : HasValGt v (z ^ p) (addVal v z) := by
          right; rw [CoupledAS.addVal_pow v hz_ne p]; nlinarith
        have hm := hasValGt_mul_of_ge_gt v h2ge hzp_gt; rwa [zero_add] at hm
      · right; rw [CoupledAS.addVal_pow v hz_ne (p ^ 2)]
        have hp2_gt1 : (1 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
        nlinarith
    have hrew : z - 2 * z ^ p + z ^ (p ^ 2) = z + (-(2 : L) * z ^ p + z ^ (p ^ 2)) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v hz_ne (y := -(2 : L) * z ^ p + z ^ (p ^ 2)) htail_gt).1
  -- Apply `exact_coupled_AS_image` to `f` at `x₀ = 0` and radius `ρ := -addVal v ((asReduce p f).coeff 1) - 1`!
  let ρ : ℝ := -addVal v ((asReduce p f).coeff 1) - 1
  have hf_not_col : ¬ IsCollapsedAt v p f ρ := fun hcol => by
    have h1 := hcol 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p))
    have hge := h1.resolve_left hcoeff1_ne
    dsimp only [ρ] at hge; push_cast at hge; linarith
  have htriv : ∀ g ∈ collapsedSubspace v p (fun _ : Fin 1 => f) ρ, g = 0 := by
    intro g hg; ext i; rw [Subsingleton.elim i 0]; by_contra hg0
    have hg0' : g 0 ≠ 0 := hg0
    have hlin : linComb p (fun _ : Fin 1 => f) g = Polynomial.C (zcast p (g 0)) * f := by unfold linComb; simp
    have hcol_g : IsCollapsedAt v p (Polynomial.C (zcast p (g 0)) * f) ρ := by rwa [← hlin]
    apply hf_not_col; intro m hm hprim
    have h1 := hcol_g m hm hprim
    rw [asReduce_zcast_smul, Polynomial.coeff_C_mul] at h1
    have hzc_ne : (zcast p (g 0) : L) ≠ 0 := fun h0 => by
      have : ((g 0).val : L) = 0 := by simpa [zcast] using h0
      exact hg0' ((ZMod.val_eq_zero _).mp
        (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (g 0).val_lt))
    rcases h1 with h0 | hge
    · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
    · have hinv_ge : HasValGe v ((zcast p (g 0) : L)⁻¹) 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv v hzc_ne, addVal_zcast_eq_zero_of_ne v p hg0', neg_zero])
      have hm' := CoupledAS.hasValGe_mul v hinv_ge (Or.inr hge)
      rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm'; exact hm'
  have hshift0 : (fun _ : Fin 1 => shiftPoly f 0) = (fun _ : Fin 1 => f) := funext fun _ => by unfold shiftPoly; simp
  have h1row := (exact_coupled_AS_image v p hHensel ⟨π, hπ_ne, hπ_lt⟩ (fun _ : Fin 1 => f) 0 ρ (fun _ => c)).mpr
  rw [hshift0] at h1row
  obtain ⟨v0, _, hv0_sol⟩ := h1row fun g hg => by rw [htriv g hg]; simp [asEq_refl]
  -- Set `u := wp p v0 - w`, `x := a + wp p u`, `y := b + wp p v0`!
  let u : L := wp p v0 - w
  let x : L := a + wp p u
  let y : L := b + wp p v0
  have hdenom : y ^ p - y - x = Δ := by
    have hwp_y : y ^ p - y = wp p b + wp p (wp p v0) := by
      dsimp only [y]; change wp p (b + wp p v0) = _; exact wp_add p b (wp p v0)
    have hwp_u : wp p u = wp p (wp p v0) - wp p w := wp_sub p (wp p v0) w
    dsimp only [x, Δ, d]; rw [hwp_y, hwp_u]; unfold wp; ring
  have hquot : x / (y ^ p - y - x) = f.eval v0 := by
    rw [hdenom]
    have hwp2 : wp p (wp p v0) = v0 ^ (p ^ 2) - 2 * v0 ^ p + v0 := by
      unfold wp
      rw [sub_pow_char, ← pow_mul, ← pow_two]; ring
    have hx_eq : x = (a - wp p w) + wp p (wp p v0) := by
      dsimp only [x]; rw [wp_sub p (wp p v0) w]; ring
    rw [hx_eq, hwp2]
    dsimp only [f]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    field_simp [hΔ_ne]
  refine ⟨x, y, by rwa [hdenom], ⟨u, by dsimp only [x]; ring⟩, ⟨v0, by dsimp only [y]; ring⟩, ?_⟩
  rw [hquot]; exact hv0_sol 0

private lemma mvLaurent2_wp_ball_of_prim
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (ρ : Fin 2 → ℝ) (f r0 u : MvLaurent 2 L) (c0 : L)
    (hf_prim : ∀ q : Fin 2 → ℤ, (∀ j : Fin 2, (p : ℤ) ∣ q j) → f.coeff q = 0)
    (hr0 : r0 ∈ mvLaurentBallSubring v ρ)
    (heq : f - AddMonoidAlgebra.single 0 c0 - r0 = wp p u) :
    (∀ q : Fin 2 → ℤ, q ≠ 0 → HasValGe v (u.coeff q) (-mvLaurentDotR q ρ)) ∧
    (∀ q : Fin 2 → ℤ, q ≠ 0 → HasValGe v (f.coeff q) (-mvLaurentDotR q ρ)) := by
  classical
  have : CharP (MvLaurent 2 L) p := charP_mvLaurent p 2
  have hpowp_expand : u ^ p = ∑ m ∈ u.coeff.support, AddMonoidAlgebra.single (p • m) ((u.coeff m) ^ p) := by
    have hsum : u = ∑ m ∈ u.coeff.support, AddMonoidAlgebra.single m (u.coeff m) := by
      ext x; rw [mvLaurent_coeff_sum]
      by_cases hx : x ∈ u.coeff.support
      · rw [Finset.sum_eq_single x]
        · simp [AddMonoidAlgebra.coeff_single]
        · intro b _ hbx; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hbx)]
        · intro h; exact (h hx).elim
      · rw [Finsupp.notMem_support_iff.mp hx]
        symm; apply Finset.sum_eq_zero; intro b hb
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h : x = b => hx (h.symm ▸ hb))]
    conv_lhs => rw [hsum]
    change (frobenius (MvLaurent 2 L) p) (∑ m ∈ u.coeff.support, AddMonoidAlgebra.single m (u.coeff m)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro m _
    change (AddMonoidAlgebra.single m (u.coeff m)) ^ p = _
    have hsp : ∀ r : ℕ, (AddMonoidAlgebra.single m (u.coeff m)) ^ r =
        AddMonoidAlgebra.single (r • m) ((u.coeff m) ^ r) := fun r => by
      induction r with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ r ihr => rw [pow_succ, pow_succ, ihr, AddMonoidAlgebra.single_mul_single, succ_nsmul]
    exact hsp p
  have hpm_inj : Function.Injective (fun m : Fin 2 → ℤ => p • m) := fun m₁ m₂ h => funext fun j => by
    have := congrFun h j; simp only [Pi.smul_apply, nsmul_eq_mul] at this
    exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero) this
  have hpowp_coeff_mul : ∀ q : Fin 2 → ℤ, (u ^ p).coeff (p • q) = (u.coeff q) ^ p := fun q => by
    rw [hpowp_expand, mvLaurent_coeff_sum]
    by_cases hq : q ∈ u.coeff.support
    · rw [Finset.sum_eq_single q]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro b _ hbq
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hbq (hpm_inj h).symm)]
      · intro h; exact (h hq).elim
    · rw [Finsupp.notMem_support_iff.mp hq, zero_pow (Fact.out : Nat.Prime p).ne_zero]
      apply Finset.sum_eq_zero; intro b hb
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h : p • q = p • b => hq ((hpm_inj h).symm ▸ hb))]
  have hdot_nsmul : ∀ q : Fin 2 → ℤ, mvLaurentDotR (p • q) ρ = (p : ℝ) * mvLaurentDotR q ρ := fun q => by
    unfold mvLaurentDotR; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; ring
  have hu_ball : ∀ q : Fin 2 → ℤ, q ≠ 0 → HasValGe v (u.coeff q) (-mvLaurentDotR q ρ) := by
    by_contra hnot; push Not at hnot
    obtain ⟨q_bad, hq_bad_ne, hq_bad_not⟩ := hnot
    have hbad_ne : (u.coeff.support.filter fun q => q ≠ 0 ∧ addVal v (u.coeff q) + mvLaurentDotR q ρ < 0).Nonempty := by
      refine ⟨q_bad, Finset.mem_filter.mpr ⟨?_, hq_bad_ne, ?_⟩⟩
      · exact Finsupp.mem_support_iff.mpr fun h0 => hq_bad_not (Or.inl h0)
      · by_contra hge; exact hq_bad_not (Or.inr (by linarith))
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
      Finset.exists_min_image _ (fun q => addVal v (u.coeff q) + mvLaurentDotR q ρ) hbad_ne
    obtain ⟨hq₀_supp, hq₀_ne, hM_lt0⟩ := Finset.mem_filter.mp hq₀_mem
    have huq₀_ne : u.coeff q₀ ≠ 0 := Finsupp.mem_support_iff.mp hq₀_supp
    set M : ℝ := addVal v (u.coeff q₀) + mvLaurentDotR q₀ ρ
    let q₁ : Fin 2 → ℤ := p • q₀
    have hq₁_ne : q₁ ≠ 0 := fun h0 => hq₀_ne (hpm_inj (by simpa [q₁] using h0))
    have hq₁_dvd : ∀ j : Fin 2, (p : ℤ) ∣ q₁ j := fun j => ⟨q₀ j, by simp [q₁, nsmul_eq_mul]⟩
    have hwp_q₁ : (wp p u).coeff q₁ = -r0.coeff q₁ := by
      have h := congrArg (fun g : MvLaurent 2 L => g.coeff q₁) heq.symm
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        hf_prim q₁ hq₁_dvd, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hq₁_ne] at h
      simpa using h
    have hwp_ge : HasValGe v ((wp p u).coeff q₁) (-mvLaurentDotR q₁ ρ) := by
      rw [hwp_q₁]; exact CoupledAS.hasValGe_neg v (hr0 q₁)
    have hup_eq : (u ^ p).coeff q₁ = (u.coeff q₀) ^ p := hpowp_coeff_mul q₀
    have hup_ne : (u ^ p).coeff q₁ ≠ 0 := by rw [hup_eq]; exact pow_ne_zero p huq₀_ne
    have hup_val : addVal v ((u ^ p).coeff q₁) = (p : ℝ) * M - mvLaurentDotR q₁ ρ := by
      rw [hup_eq, CoupledAS.addVal_pow v huq₀_ne p, hdot_nsmul q₀]; dsimp only [M]; ring
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    have huq₁_gt : HasValGt v (-u.coeff q₁) (addVal v ((u ^ p).coeff q₁)) := by
      by_cases h0 : u.coeff q₁ = 0
      · left; simp [h0]
      · right; rw [CoupledAS.addVal_neg, hup_val]
        by_cases hq₁_bad : q₁ ∈ u.coeff.support.filter fun q => q ≠ 0 ∧ addVal v (u.coeff q) + mvLaurentDotR q ρ < 0
        · have := hq₀_min q₁ hq₁_bad; nlinarith
        · have hge0 : 0 ≤ addVal v (u.coeff q₁) + mvLaurentDotR q₁ ρ := by
            by_contra hlt; exact hq₁_bad (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, hq₁_ne, by linarith⟩)
          nlinarith
    have hwp_rew : (wp p u).coeff q₁ = (u ^ p).coeff q₁ + (-u.coeff q₁) := by
      unfold wp; rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_add_neg]
    have ⟨hw_ne, hw_val⟩ := addVal_add_eq_of_hasValGt v hup_ne (y := -u.coeff q₁) huq₁_gt
    rw [← hwp_rew] at hw_ne hw_val
    have hge := hwp_ge.resolve_left hw_ne
    rw [hw_val, hup_val] at hge; nlinarith
  refine ⟨hu_ball, fun q hq0 => ?_⟩
  have hf_eq : f.coeff q = r0.coeff q + (u ^ p).coeff q - u.coeff q := by
    have h := congrArg (fun g : MvLaurent 2 L => g.coeff q) heq
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hq0, sub_zero] at h
    unfold wp at h; rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h
    linear_combination h
  rw [hf_eq]
  have hup_ge : HasValGe v ((u ^ p).coeff q) (-mvLaurentDotR q ρ) := by
    rw [hpowp_expand, mvLaurent_coeff_sum]
    apply hasValGe_sum; intro m _
    by_cases hm : p • m = q
    · rw [AddMonoidAlgebra.coeff_single, hm, Finsupp.single_eq_same]
      have hm0 : m ≠ 0 := fun h0 => hq0 (by rw [← hm, h0, smul_zero])
      have h1 := CoupledAS.hasValGe_pow v (hu_ball m hm0) p
      rw [← hm, hdot_nsmul m]; simpa [mul_neg] using h1
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hm)]; exact Or.inl rfl
  exact CoupledAS.hasValGe_sub v (CoupledAS.hasValGe_add v (hr0 q) hup_ge) (hu_ball q hq0)

private lemma isMvLaurentWnCollapsedAt_wnTail_of_coeff_zero
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (ρ : Fin 2 → ℝ) (r : ℕ) (X : Wn p (r + 1) (MvLaurent 2 L))
    (hX0 : X.coeff ⟨0, Nat.succ_pos r⟩ = 0)
    (hcol : IsMvLaurentWnCollapsedAt v p X ρ) :
    IsMvLaurentWnCollapsedAt v p (wnTail p (Nat.succ_pos r) X) ρ := by
  classical
  have : CharP (MvLaurent 2 L) p := charP_mvLaurent p 2
  have : CharP (mvLaurentBallSubring v ρ) p :=
    ⟨fun k => by
      rw [← Subtype.coe_inj]
      change ((k : MvLaurent 2 L)) = 0 ↔ p ∣ k
      exact CharP.cast_eq_zero_iff (MvLaurent 2 L) p k⟩
  obtain ⟨C, R, U, hR_ball, hEq⟩ := hcol
  have h1 : 1 ≤ r + 1 := Nat.succ_pos r
  have h0_eq : (0 : MvLaurent 2 L) - AddMonoidAlgebra.single 0 (C.coeff ⟨0, h1⟩) - R.coeff ⟨0, h1⟩ =
      wp p (U.coeff ⟨0, h1⟩) := by
    have h := congrArg (fun Z : Wn p (r + 1) (MvLaurent 2 L) => Z.coeff ⟨0, h1⟩) hEq
    rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_wp p h1, hX0] at h
    have hC0 : (mvLaurentWnConst (k := 2) p C).coeff ⟨0, h1⟩ = AddMonoidAlgebra.single 0 (C.coeff ⟨0, h1⟩) := by
      unfold mvLaurentWnConst; rw [coeff_wnMap]; rfl
    rwa [hC0] at h
  have hu0_ball := (mvLaurent2_wp_ball_of_prim v p ρ 0 (R.coeff ⟨0, h1⟩) (U.coeff ⟨0, h1⟩) (C.coeff ⟨0, h1⟩)
    (fun _ _ => rfl) (hR_ball ⟨0, h1⟩) h0_eq).1
  let uc : L := (U.coeff ⟨0, h1⟩).coeff 0
  let ur : MvLaurent 2 L := U.coeff ⟨0, h1⟩ - AddMonoidAlgebra.single 0 uc
  have hur_ball : ur ∈ mvLaurentBallSubring v ρ := fun q => by
    dsimp only [ur]; rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single]
    by_cases hq0 : q = 0
    · subst hq0; simp [uc]; exact Or.inl rfl
    · rw [Finsupp.single_eq_of_ne hq0, sub_zero]; exact hu0_ball q hq0
  let ι : mvLaurentBallSubring v ρ →+* MvLaurent 2 L := (mvLaurentBallSubring v ρ).subtype
  have hball_lift : ∀ Z : Wn p (r + 1) (MvLaurent 2 L),
      (∀ j, Z.coeff j ∈ mvLaurentBallSubring v ρ) →
      ∃ Z' : Wn p (r + 1) (mvLaurentBallSubring v ρ), wnMap p (r + 1) ι Z' = Z := fun Z hZ =>
    ⟨TruncatedWittVector.mk p fun j => ⟨Z.coeff j, hZ j⟩,
      TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl⟩
  let dUc : Wn p (r + 1) L := wnTeich p (r + 1) uc
  let dUr : Wn p (r + 1) (MvLaurent 2 L) := wnTeich p (r + 1) ur
  let U' : Wn p (r + 1) (MvLaurent 2 L) := U - mvLaurentWnConst (k := 2) p dUc - dUr
  let C' : Wn p (r + 1) L := C + wnWp p (r + 1) dUc
  let R' : Wn p (r + 1) (MvLaurent 2 L) := R + wnWp p (r + 1) dUr
  have hR'_ball : ∀ j, R'.coeff j ∈ mvLaurentBallSubring v ρ := by
    obtain ⟨R_l, hR_l⟩ := hball_lift R hR_ball
    have hdUr_b : ∀ j, dUr.coeff j ∈ mvLaurentBallSubring v ρ := fun j => by
      dsimp only [dUr]; rw [coeff_wnTeich]; split_ifs
      · exact hur_ball
      · exact (mvLaurentBallSubring v ρ).zero_mem
    obtain ⟨dUr_l, hdUr_l⟩ := hball_lift dUr hdUr_b
    have hR'_eq : R' = wnMap p (r + 1) ι (R_l + wnWp p (r + 1) dUr_l) := by
      dsimp only [R']; rw [map_add, wnMap_wp, hR_l, hdUr_l]
    intro j; rw [hR'_eq, coeff_wnMap]; exact ((R_l + wnWp p (r + 1) dUr_l).coeff j).2
  have hEq' : X - mvLaurentWnConst (k := 2) p C' - R' = wnWp p (r + 1) U' := by
    dsimp only [C', R', U']
    have hC_m : mvLaurentWnConst (k := 2) p (C + wnWp p (r + 1) dUc) =
        mvLaurentWnConst (k := 2) p C + wnWp p (r + 1) (mvLaurentWnConst (k := 2) p dUc) := by
      unfold mvLaurentWnConst; rw [map_add, wnMap_wp]
    rw [hC_m, map_sub, map_sub, ← hEq]; abel
  have hU'0 : U'.coeff ⟨0, h1⟩ = 0 := by
    dsimp only [U', dUc, dUr]
    rw [coeff_zero_sub p h1, coeff_zero_sub p h1]
    have h1' : (mvLaurentWnConst (k := 2) p (wnTeich p (r + 1) uc)).coeff ⟨0, h1⟩ = AddMonoidAlgebra.single 0 uc := by
      unfold mvLaurentWnConst; rw [coeff_wnMap, coeff_wnTeich]; simp [mvLaurentConstHom]
    rw [h1', coeff_wnTeich]; simp only [↓reduceIte, ur]; abel
  have hC'R'0 : AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (C'.coeff ⟨0, h1⟩) = -R'.coeff ⟨0, h1⟩ := by
    have h := congrArg (fun Z : Wn p (r + 1) (MvLaurent 2 L) => Z.coeff ⟨0, h1⟩) hEq'
    rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_wp p h1, hX0, hU'0] at h
    have hwp0 : wp p (0 : MvLaurent 2 L) = 0 := by simp [wp, zero_pow (Fact.out : Nat.Prime p).ne_zero]
    have hC'0 : (mvLaurentWnConst (k := 2) p C').coeff ⟨0, h1⟩ = AddMonoidAlgebra.single 0 (C'.coeff ⟨0, h1⟩) := by
      unfold mvLaurentWnConst; rw [coeff_wnMap]; rfl
    rw [hC'0, hwp0] at h
    linear_combination -h
  let dC : Wn p (r + 1) L := wnTeich p (r + 1) (C'.coeff ⟨0, h1⟩)
  let C'' : Wn p (r + 1) L := C' - dC
  let R'' : Wn p (r + 1) (MvLaurent 2 L) := R' + mvLaurentWnConst (k := 2) p dC
  have hR''_ball : ∀ j, R''.coeff j ∈ mvLaurentBallSubring v ρ := by
    obtain ⟨R'_l, hR'_l⟩ := hball_lift R' hR'_ball
    have hdC_b : ∀ j, (mvLaurentWnConst (k := 2) p dC).coeff j ∈ mvLaurentBallSubring v ρ := fun j => by
      unfold mvLaurentWnConst; rw [coeff_wnMap]; dsimp only [dC]; rw [coeff_wnTeich]
      split_ifs
      · change AddMonoidAlgebra.single 0 (C'.coeff ⟨0, h1⟩) ∈ mvLaurentBallSubring v ρ
        rw [hC'R'0]; exact (mvLaurentBallSubring v ρ).neg_mem (hR'_ball ⟨0, h1⟩)
      · rw [map_zero]; exact (mvLaurentBallSubring v ρ).zero_mem
    obtain ⟨dC_l, hdC_l⟩ := hball_lift (mvLaurentWnConst (k := 2) p dC) hdC_b
    have hR''_eq : R'' = wnMap p (r + 1) ι (R'_l + dC_l) := by
      dsimp only [R'']; rw [map_add, hR'_l, hdC_l]
    intro j; rw [hR''_eq, coeff_wnMap]; exact ((R'_l + dC_l).coeff j).2
  have hEq'' : X - mvLaurentWnConst (k := 2) p C'' - R'' = wnWp p (r + 1) U' := by
    dsimp only [C'', R'']
    have hC_s : mvLaurentWnConst (k := 2) p (C' - dC) =
        mvLaurentWnConst (k := 2) p C' - mvLaurentWnConst (k := 2) p dC := by
      unfold mvLaurentWnConst; rw [map_sub]
    rw [hC_s, ← hEq']; abel
  have hC''0 : C''.coeff ⟨0, h1⟩ = 0 := by
    dsimp only [C'', dC]; rw [coeff_zero_sub p h1, coeff_wnTeich]; simp
  have hR''0 : R''.coeff ⟨0, h1⟩ = 0 := by
    dsimp only [R'', dC]; rw [coeff_zero_add p h1]
    have h1' : (mvLaurentWnConst (k := 2) p (wnTeich p (r + 1) (C'.coeff ⟨0, h1⟩))).coeff ⟨0, h1⟩ =
        AddMonoidAlgebra.single 0 (C'.coeff ⟨0, h1⟩) := by
      unfold mvLaurentWnConst; rw [coeff_wnMap, coeff_wnTeich]; simp [mvLaurentConstHom]
    rw [h1', hC'R'0, add_neg_cancel]
  have hfin0 : ∀ i : Fin (r + 1), i.1 < 1 → i = ⟨0, h1⟩ := fun i hi =>
    Fin.ext (show i.1 = 0 by omega)
  have hV_X : X = wnVShift p h1 (wnTail p h1 X) :=
    wn_eq_VShift_tail_of_zero p h1 fun i hi => by rw [hfin0 i hi]; exact hX0
  have hV_C : C'' = wnVShift p h1 (wnTail p h1 C'') :=
    wn_eq_VShift_tail_of_zero p h1 fun i hi => by rw [hfin0 i hi]; exact hC''0
  have hV_R : R'' = wnVShift p h1 (wnTail p h1 R'') :=
    wn_eq_VShift_tail_of_zero p h1 fun i hi => by rw [hfin0 i hi]; exact hR''0
  have hV_U : U' = wnVShift p h1 (wnTail p h1 U') :=
    wn_eq_VShift_tail_of_zero p h1 fun i hi => by rw [hfin0 i hi]; exact hU'0
  refine ⟨wnTail p h1 C'', wnTail p h1 R'', wnTail p h1 U',
    fun j => by rw [coeff_wnTail]; exact hR''_ball ⟨j.1 + 1, by omega⟩, ?_⟩
  apply wnVShift_injective p h1
  rw [map_sub, map_sub, ← wnVShift_wp]
  have hC_V : wnVShift p h1 (mvLaurentWnConst (k := 2) p (wnTail p h1 C'')) =
      mvLaurentWnConst (k := 2) p C'' := by
    conv_rhs => rw [hV_C]
    unfold mvLaurentWnConst; exact (wnMap_VShift p h1 _ _).symm
  rw [hC_V, ← hV_X, ← hV_R, ← hV_U]; exact hEq''

/-- **THEOREM 5B (All-Length $W_n$ Surjectivity of `(1/X, 1/Y, 1/(X - Y))` on BOTH `𝔪_L² \ {X = Y}` AND `(L^×)² \ {X = Y}`):**
For EVERY prime `p ≥ 2`, EVERY Witt length `n ≥ 1`, and EVERY perfect rank-1 valued field `(L, v)` with
`hHensel` and `hNontriv`, the 2-variable rational map `(x, y) ↦ (x⁻¹, y⁻¹, (x - y)⁻¹)` (lifted via
Teichmüller `wnTeich p n`) is **SURJECTIVE** onto `(W_n(L) / ℘_n(W_n(L)))^3` ALREADY on the
punctured maximal polydisk `{(x, y) ∈ 𝔪_L² | x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y}`!
Proof: birational Laurent reparametrization `(a, u) ↦ (a, a + u, a² u⁻¹ + a)` on `B°(π⁻³, -3 v(π)) × B°(π⁻¹, -v(π))`,
where the three primitive exponents `(1, 0), (0, 1), (2, -1)` are distinct and strictly negative-weighted for ALL primes `p ≥ 2`! -/
theorem rat2_invX_invY_invXsubY_mL_surjective_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n : ℕ} (hn : 1 ≤ n)
    (ξ : Fin 3 → Wn p n L) :
    ∃ x y : L, v x < 1 ∧ v y < 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      WnEq p n (wnTeich p n x⁻¹) (ξ 0) ∧
      WnEq p n (wnTeich p n y⁻¹) (ξ 1) ∧
      WnEq p n (wnTeich p n (x - y)⁻¹) (ξ 2) := by
  classical
  have : CharP (MvLaurent 2 L) p := charP_mvLaurent p 2
  obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
  have hvπ_pos : 0 < addVal v π := (val_lt_one_iff_hasValGt_zero v π).mp hπ_lt |>.resolve_left hπ_ne
  -- Construct the 3 Laurent polynomials `L₀ = A`, `L₁ = A + U`, `L₂ = A² U⁻¹ + A` in `MvLaurent 2 L`!
  let qA : Fin 2 → ℤ := ![1, 0]
  let qU : Fin 2 → ℤ := ![0, 1]
  let qAU : Fin 2 → ℤ := ![2, -1]
  let L0 : MvLaurent 2 L := AddMonoidAlgebra.single qA 1
  let L1 : MvLaurent 2 L := AddMonoidAlgebra.single qA 1 + AddMonoidAlgebra.single qU 1
  let L2 : MvLaurent 2 L := AddMonoidAlgebra.single qAU 1 + AddMonoidAlgebra.single qA 1
  let W_of : ∀ r : ℕ, Fin 3 → Wn p r (MvLaurent 2 L) := fun r =>
    ![wnTeich p r L0, wnTeich p r L1, wnTeich p r L2]
  let W : Fin 3 → Wn p n (MvLaurent 2 L) := W_of n
  -- Basepoint `t₀ := ![π⁻³, π⁻¹]`!
  let t₀ : Fin 2 → L := ![(π ^ 3)⁻¹, π⁻¹]
  have ht₀_ne : ∀ j : Fin 2, t₀ j ≠ 0 := fun j => by
    fin_cases j
    · exact inv_ne_zero (pow_ne_zero 3 hπ_ne)
    · exact inv_ne_zero hπ_ne
  have ht₀_val : addVal v (t₀ 0) = -3 * addVal v π ∧ addVal v (t₀ 1) = -addVal v π := by
    constructor
    · change addVal v (π ^ 3)⁻¹ = _
      rw [CoupledAS.addVal_inv v (pow_ne_zero 3 hπ_ne), CoupledAS.addVal_pow v hπ_ne 3]; ring
    · change addVal v π⁻¹ = _; rw [CoupledAS.addVal_inv v hπ_ne]
  let ρ : Fin 2 → ℝ := fun j => addVal v (t₀ j)
  -- Prove `mvLaurentWnCollapsedSubmodule v p (W_of r) ρ = ⊥` for ALL `r : ℕ` by induction on `r`!
  have htriv_all : ∀ r : ℕ, ∀ c ∈ mvLaurentWnCollapsedSubmodule v p (W_of r) ρ, c = 0 := by
    intro r
    induction r with
    | zero =>
      intro c _; ext i
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim (c i) 0
    | succ r ih =>
      intro c hc
      have h1 : 1 ≤ r + 1 := Nat.succ_pos r
      -- Step 1: Coordinate `0` + `mvLaurent2_wp_ball_of_prim` forces `p ∣ (c i).val` for all `i : Fin 3`!
      have hc_dvd : ∀ i : Fin 3, p ∣ (c i).val := by
        obtain ⟨C, R, U, hR_ball, hEq⟩ := hc
        let aA : L := ((c 0).val : L) + ((c 1).val : L) + ((c 2).val : L)
        let aU : L := ((c 1).val : L)
        let aAU : L := ((c 2).val : L)
        let f0 : MvLaurent 2 L :=
          AddMonoidAlgebra.single qA aA + AddMonoidAlgebra.single qU aU + AddMonoidAlgebra.single qAU aAU
        have hlin0 : (wnLinComb p (W_of (r + 1)) c).coeff ⟨0, h1⟩ = f0 := by
          unfold wnLinComb
          have hsum_c0 : ∀ (s : Finset (Fin 3)) (g : Fin 3 → Wn p (r + 1) (MvLaurent 2 L)),
              (∑ i ∈ s, g i).coeff ⟨0, h1⟩ = ∑ i ∈ s, (g i).coeff ⟨0, h1⟩ := by
            intro s g; induction s using Finset.induction_on with
            | empty => simp [TruncatedWittVector.coeff_zero]
            | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_zero_add p h1, ihs]
          rw [hsum_c0, Fin.sum_univ_three]
          have hnsmul : ∀ (k : ℕ) (X : Wn p (r + 1) (MvLaurent 2 L)),
              (k • X).coeff ⟨0, h1⟩ = (k : MvLaurent 2 L) * X.coeff ⟨0, h1⟩ := by
            intro k X; induction k with
            | zero => simp [TruncatedWittVector.coeff_zero]
            | succ k ihk => rw [succ_nsmul, coeff_zero_add p h1, ihk, Nat.cast_succ]; ring
          unfold wnZsmul; rw [hnsmul, hnsmul, hnsmul]
          have hW0 : (W_of (r + 1) 0).coeff ⟨0, h1⟩ = L0 := by simp [W_of, coeff_wnTeich]
          have hW1 : (W_of (r + 1) 1).coeff ⟨0, h1⟩ = L1 := by simp [W_of, coeff_wnTeich]
          have hW2 : (W_of (r + 1) 2).coeff ⟨0, h1⟩ = L2 := by simp [W_of, coeff_wnTeich]
          rw [hW0, hW1, hW2]
          have hnat : ∀ k : ℕ, (k : MvLaurent 2 L) = AddMonoidAlgebra.single 0 (k : L) := fun k => by
            induction k with
            | zero => simp
            | succ k ihk => rw [Nat.cast_succ, Nat.cast_succ, ihk, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]
          rw [hnat, hnat, hnat]
          dsimp only [L0, L1, L2, f0, aA, aU, aAU]
          simp only [mul_add, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
          rw [AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_add]; abel
        have hf0_eq : f0 - AddMonoidAlgebra.single 0 (C.coeff ⟨0, h1⟩) - R.coeff ⟨0, h1⟩ = wp p (U.coeff ⟨0, h1⟩) := by
          have h := congrArg (fun Z : Wn p (r + 1) (MvLaurent 2 L) => Z.coeff ⟨0, h1⟩) hEq
          rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_wp p h1, hlin0] at h
          have hC0 : (mvLaurentWnConst (k := 2) p C).coeff ⟨0, h1⟩ = AddMonoidAlgebra.single 0 (C.coeff ⟨0, h1⟩) := by
            unfold mvLaurentWnConst; rw [coeff_wnMap]; rfl
          rwa [hC0] at h
        have hprimA : ¬ ((p : ℤ) ∣ qA 0) := by
          change ¬ ((p : ℤ) ∣ 1); exact_mod_cast Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)
        have hprimU : ¬ ((p : ℤ) ∣ qU 1) := by
          change ¬ ((p : ℤ) ∣ 1); exact_mod_cast Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)
        have hprimAU : ¬ ((p : ℤ) ∣ qAU 1) := by
          change ¬ ((p : ℤ) ∣ -1); rw [dvd_neg]; exact_mod_cast Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)
        have hneq_AU : qA ≠ qU := fun h => by have := congrFun h 0; simp [qA, qU] at this
        have hneq_AAU : qA ≠ qAU := fun h => by have := congrFun h 0; simp [qA, qAU] at this
        have hneq_UAU : qU ≠ qAU := fun h => by have := congrFun h 0; simp [qU, qAU] at this
        have hqA_ne0 : qA ≠ 0 := fun h => by have := congrFun h 0; simp [qA] at this
        have hqU_ne0 : qU ≠ 0 := fun h => by have := congrFun h 1; simp [qU] at this
        have hqAU_ne0 : qAU ≠ 0 := fun h => by have := congrFun h 1; simp [qAU] at this
        have hf0_prim : ∀ q : Fin 2 → ℤ, (∀ j : Fin 2, (p : ℤ) ∣ q j) → f0.coeff q = 0 := by
          intro q hqd
          have h1' : qA ≠ q := fun h => hprimA (h ▸ hqd 0)
          have h2' : qU ≠ q := fun h => hprimU (h ▸ hqd 1)
          have h3' : qAU ≠ q := fun h => hprimAU (h ▸ hqd 1)
          dsimp only [f0]
          simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, h1', h2', h3']
        have hf0_ball := (mvLaurent2_wp_ball_of_prim v p ρ f0 (R.coeff ⟨0, h1⟩) (U.coeff ⟨0, h1⟩) (C.coeff ⟨0, h1⟩)
          hf0_prim (hR_ball ⟨0, h1⟩) hf0_eq).2
        have hfp_val : ∀ k : ℕ, (k : L) ≠ 0 → addVal v (k : L) = 0 := fun k hk =>
          (nat_addVal_zero_of_not_dvd v p k fun hdvd => hk ((CharP.cast_eq_zero_iff L p k).mpr hdvd)).2
        have hzero_of_dot_neg : ∀ (q : Fin 2 → ℤ) (a : L),
            q ≠ 0 → f0.coeff q = a → (a ≠ 0 → addVal v a = 0) → mvLaurentDotR q ρ < 0 → a = 0 := by
          intro q a hq0 hceq hval0 hdot; by_contra ha0
          have hge := (hf0_ball q hq0).resolve_left (by rwa [hceq])
          rw [hceq, hval0 ha0] at hge; linarith
        have hU0 : aU = 0 := hzero_of_dot_neg qU aU hqU_ne0
          (by dsimp only [f0]; simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, hneq_AU, hneq_UAU.symm])
          (hfp_val (c 1).val)
          (by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp [qU, ρ, ht₀_val.1, ht₀_val.2]; linarith)
        have hAU0 : aAU = 0 := hzero_of_dot_neg qAU aAU hqAU_ne0
          (by dsimp only [f0]; simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, hneq_AAU, hneq_UAU])
          (hfp_val (c 2).val)
          (by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp [qAU, ρ, ht₀_val.1, ht₀_val.2]; linarith)
        have hA0 : aA = 0 := hzero_of_dot_neg qA aA hqA_ne0
          (by dsimp only [f0]; simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, hneq_AU.symm, hneq_AAU.symm])
          (by intro hne; have : aA = (((c 0).val + (c 1).val + (c 2).val : ℕ) : L) := by simp [aA]
              rw [this] at hne ⊢; exact hfp_val _ hne)
          (by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp [qA, ρ, ht₀_val.1, ht₀_val.2]; linarith)
        have hc1 : p ∣ (c 1).val := (CharP.cast_eq_zero_iff L p (c 1).val).mp hU0
        have hc2 : p ∣ (c 2).val := (CharP.cast_eq_zero_iff L p (c 2).val).mp hAU0
        have hc0_L : ((c 0).val : L) = 0 := by
          dsimp only [aA] at hA0; dsimp only [aU] at hU0; dsimp only [aAU] at hAU0
          rw [hU0, hAU0] at hA0; simpa using hA0
        have hc0 : p ∣ (c 0).val := (CharP.cast_eq_zero_iff L p (c 0).val).mp hc0_L
        intro i; fin_cases i; exacts [hc0, hc1, hc2]
      -- Step 2: Write `c = p • d0`, peel `p • X = V (F (trunc X))` via `isMvLaurentWnCollapsedAt_wnTail_of_coeff_zero`, and apply `ih` at length `r`!
      let d0 : Fin 3 → ZMod (p ^ (r + 1)) := fun i => (((c i).val / p : ℕ) : ZMod (p ^ (r + 1)))
      let d_tr : Fin 3 → ZMod (p ^ r) := fun i => (((c i).val / p : ℕ) : ZMod (p ^ r))
      have hq_lt : ∀ i : Fin 3, (c i).val / p < p ^ r := fun i =>
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (c i).val_lt)
      have hc_eq : c = ((p : ℕ) : ZMod (p ^ (r + 1))) • d0 := by
        ext i
        change c i = ((p : ℕ) : ZMod (p ^ (r + 1))) * (((c i).val / p : ℕ) : ZMod (p ^ (r + 1)))
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (hc_dvd i), ZMod.natCast_zmod_val]
      have hlin_p : wnLinComb p (W_of (r + 1)) c = (p ^ 1 : ℕ) • wnLinComb p (W_of (r + 1)) d0 := by
        rw [hc_eq, wnLinComb_smul]; unfold wnZsmul
        by_cases hr0 : r = 0
        · subst hr0
          have hp0 : ((p : ℕ) : ZMod (p ^ 1)) = 0 := by rw [pow_one]; exact ZMod.natCast_self p
          rw [hp0, ZMod.val_zero, zero_smul, pow_one]
          have hX0 : wnLinComb p (W_of 1) d0 = 0 := by
            have hd0_0 : d0 = 0 := by
              ext i; have hlt1 := hq_lt i; rw [pow_zero] at hlt1
              have hdiv0 : (c i).val / p = 0 := Nat.lt_one_iff.mp hlt1
              dsimp only [d0]; rw [hdiv0]; simp
            rw [hd0_0, wnLinComb_zero]
          rw [hX0, smul_zero]
        · have hp_lt : p < p ^ (r + 1) := by
            have h1' : 1 < r + 1 := by omega
            simpa using Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt h1'
          rw [ZMod.val_natCast_of_lt hp_lt, pow_one]
      have hp_VF := wn_p_pow_nsmul p h1 (wnLinComb p (W_of (r + 1)) d0)
      rw [← hlin_p] at hp_VF
      have hX0 : (wnLinComb p (W_of (r + 1)) c).coeff ⟨0, h1⟩ = 0 := by
        rw [hp_VF, coeff_wnVShift]; simp
      have hfin0 : ∀ i : Fin (r + 1), i.1 < 1 → i = ⟨0, h1⟩ := fun i hi =>
        Fin.ext (show i.1 = 0 by omega)
      have htail_eq : wnTail p h1 (wnLinComb p (W_of (r + 1)) c) =
          wnFrob p r (TruncatedWittVector.truncate (Nat.le_succ r) (wnLinComb p (W_of (r + 1)) d0)) := by
        apply wnVShift_injective p h1
        rw [← wn_eq_VShift_tail_of_zero p h1 (fun i hi => by rw [hfin0 i hi]; exact hX0)]
        exact hp_VF
      have hfrob_col : IsMvLaurentWnCollapsedAt v p
          (wnFrob p r (TruncatedWittVector.truncate (Nat.le_succ r) (wnLinComb p (W_of (r + 1)) d0))) ρ := by
        rw [← htail_eq]; exact isMvLaurentWnCollapsedAt_wnTail_of_coeff_zero v p ρ r _ hX0 hc
      -- Subtract `wnWp p r Y = wnFrob p r Y - Y` to get `IsMvLaurentWnCollapsedAt v p Y ρ`!
      have hY_col : IsMvLaurentWnCollapsedAt v p
          (TruncatedWittVector.truncate (Nat.le_succ r) (wnLinComb p (W_of (r + 1)) d0)) ρ := by
        obtain ⟨C, R, U, hR_b, hE⟩ := hfrob_col
        let Y := TruncatedWittVector.truncate (Nat.le_succ r) (wnLinComb p (W_of (r + 1)) d0)
        refine ⟨C, R, U - Y, hR_b, ?_⟩
        rw [map_sub, ← hE, wnWp_apply]; abel
      have htr_lin : TruncatedWittVector.truncate (Nat.le_succ r) (wnLinComb p (W_of (r + 1)) d0) =
          wnLinComb p (W_of r) d_tr := by
        unfold wnLinComb wnZsmul; rw [map_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [map_nsmul]
        have hd0_val : (d0 i).val = (c i).val / p :=
          ZMod.val_natCast_of_lt (lt_of_lt_of_le (hq_lt i) (Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos (Nat.le_succ r)))
        have hdtr_val : (d_tr i).val = (c i).val / p := ZMod.val_natCast_of_lt (hq_lt i)
        rw [hd0_val, hdtr_val]
        congr 1
        refine TruncatedWittVector.ext fun j => ?_
        rw [TruncatedWittVector.coeff_truncate]
        fin_cases i
        · change (wnTeich p (r + 1) L0).coeff (Fin.castLE (Nat.le_succ r) j) = (wnTeich p r L0).coeff j
          rw [coeff_wnTeich, coeff_wnTeich]; simp
        · change (wnTeich p (r + 1) L1).coeff (Fin.castLE (Nat.le_succ r) j) = (wnTeich p r L1).coeff j
          rw [coeff_wnTeich, coeff_wnTeich]; simp
        · change (wnTeich p (r + 1) L2).coeff (Fin.castLE (Nat.le_succ r) j) = (wnTeich p r L2).coeff j
          rw [coeff_wnTeich, coeff_wnTeich]; simp
      rw [htr_lin] at hY_col
      have hdtr_zero : d_tr = 0 := ih d_tr hY_col
      ext i
      have h0 := congrFun hdtr_zero i
      have hdiv0 : (c i).val / p = 0 := by
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (hq_lt i), Pi.zero_apply, ZMod.val_zero] at this; exact this
      have hcval0 : (c i).val = 0 := by rw [← Nat.mul_div_cancel' (hc_dvd i), hdiv0, mul_zero]
      exact (ZMod.val_eq_zero _).mp hcval0
  have htriv : ∀ c ∈ mvLaurentWnCollapsedSubmodule v p W ρ, c = 0 := htriv_all n
  -- Apply Section 1's `exact_mvLaurent_shell_Wn_image` at `t₀`!
  obtain ⟨t, ht_nz, ht_ball, ht_sol⟩ :=
    (exact_mvLaurent_shell_Wn_image v p hHensel ⟨π, hπ_ne, hπ_lt⟩ hn W ht₀_ne ξ).mpr
      (fun c hc => by rw [htriv c hc, wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0)
  -- Recover `(x, y) := ((t 0)⁻¹, (t 0 + t 1)⁻¹)`!
  have ht0_ne_v : t 0 ≠ 0 ∧ addVal v (t 0) = -3 * addVal v π := by
    have hrew : t 0 = t₀ 0 + (t 0 - t₀ 0) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v (ht₀_ne 0) (y := t 0 - t₀ 0) (ht_ball 0)
    rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, ht₀_val.1]⟩
  have ht1_ne_v : t 1 ≠ 0 ∧ addVal v (t 1) = -addVal v π := by
    have hrew : t 1 = t₀ 1 + (t 1 - t₀ 1) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v (ht₀_ne 1) (y := t 1 - t₀ 1) (ht_ball 1)
    rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, ht₀_val.2]⟩
  have ht01_ne_v : t 0 + t 1 ≠ 0 ∧ addVal v (t 0 + t 1) = -3 * addVal v π := by
    have hgt : HasValGt v (t 1) (addVal v (t 0)) := Or.inr (by rw [ht0_ne_v.2, ht1_ne_v.2]; linarith)
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v ht0_ne_v.1 hgt
    exact ⟨hne, by rw [hval, ht0_ne_v.2]⟩
  let x : L := (t 0)⁻¹
  let y : L := (t 0 + t 1)⁻¹
  have hx_ne : x ≠ 0 := inv_ne_zero ht0_ne_v.1
  have hy_ne : y ≠ 0 := inv_ne_zero ht01_ne_v.1
  have hxy_ne : x ≠ y := fun heq => ht1_ne_v.1 (by
    have h1 : t 0 = t 0 + t 1 := inv_injective heq
    linear_combination -h1)
  have hvx_lt : v x < 1 := (val_lt_one_iff_hasValGt_zero v x).mpr
    (Or.inr (by dsimp only [x]; rw [CoupledAS.addVal_inv v ht0_ne_v.1, ht0_ne_v.2]; linarith))
  have hvy_lt : v y < 1 := (val_lt_one_iff_hasValGt_zero v y).mpr
    (Or.inr (by dsimp only [y]; rw [CoupledAS.addVal_inv v ht01_ne_v.1, ht01_ne_v.2]; linarith))
  have hev_teich : ∀ (H : MvLaurent 2 L),
      mvLaurentWnEval p (wnTeich p n H) ht_nz = wnTeich p n (mvLaurentEval t H) := fun H =>
    TruncatedWittVector.ext fun j => by
      rw [coeff_mvLaurentWnEval, coeff_wnTeich, coeff_wnTeich]
      split_ifs
      · rfl
      · exact mvLaurentEval_zero t
  have h0_eq : mvLaurentEval t L0 = x⁻¹ := by
    dsimp only [L0, x]; rw [mvLaurentEval_single, inv_inv]
    simp [qA, Fin.prod_univ_two]
  have h1_eq : mvLaurentEval t L1 = y⁻¹ := by
    dsimp only [L1, y]; rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, inv_inv]
    simp [qA, qU, Fin.prod_univ_two]
  have h2_eq : mvLaurentEval t L2 = (x - y)⁻¹ := by
    dsimp only [L2, x, y]
    rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single]
    simp only [qAU, qA, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_neg, zpow_ofNat, one_mul]
    field_simp [ht0_ne_v.1, ht1_ne_v.1, ht01_ne_v.1]; ring
  refine ⟨x, y, hvx_lt, hvy_lt, hx_ne, hy_ne, hxy_ne, ?_, ?_, ?_⟩
  · have h : WnEq p n (mvLaurentWnEval p (wnTeich p n L0) ht_nz) (ξ 0) := ht_sol 0
    rw [hev_teich, h0_eq] at h; exact h
  · have h : WnEq p n (mvLaurentWnEval p (wnTeich p n L1) ht_nz) (ξ 1) := ht_sol 1
    rw [hev_teich, h1_eq] at h; exact h
  · have h : WnEq p n (mvLaurentWnEval p (wnTeich p n L2) ht_nz) (ξ 2) := ht_sol 2
    rw [hev_teich, h2_eq] at h; exact h

/-- **THEOREM 5C (2-Variable Residually Anisotropic Quadratic Denominator = Genuine Multi-Coset Finite Union!):**
Let `Q(X, Y) := X² + a X Y + b Y²` be residually anisotropic over `(L, v)` (`a, b ∈ 𝒪_L` and
`∀ u, w ∈ 𝒪_L, (addVal u = 0 ∨ addVal w = 0) → Q(u, w) ≠ 0 ∧ addVal(Q(u, w)) = 0`, e.g. `X² + Y²`
when `-1 ∉ (k_L)²`). Then the `W_1`-image of `(X, Y, (X² + a X Y + b Y²)⁻¹)` on `L² \ {(0, 0)}`
is a **GENUINE FINITE UNION OF AFFINE `𝔽_p`-COSETS**:
`((L/℘(L))² × {0}) ∪ ({0}² × (L/℘(L))) ∪ F_unit` (2 positive-dimensional affine cosets + finitely many unit-sphere points)! -/
theorem rat2_anisotropic_denom_finite_union_cosets [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    (a b : L)
    (haniso : ∀ u w : L, HasValGe v u 0 → HasValGe v w 0 →
      ((u ≠ 0 ∧ addVal v u = 0) ∨ (w ≠ 0 ∧ addVal v w = 0)) →
      u ^ 2 + a * u * w + b * w ^ 2 ≠ 0 ∧ addVal v (u ^ 2 + a * u * w + b * w ^ 2) = 0) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod p) (Fin 3 → ZMod p)) (c0 : Fin N → Fin 3 → L),
      ∀ y : Fin 3 → L,
        (∃ x₁ x₂ : L, (x₁ ≠ 0 ∨ x₂ ≠ 0) ∧
          x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2 ≠ 0 ∧
          ASEq p x₁ (y 0) ∧ ASEq p x₂ (y 1) ∧ ASEq p (x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2)⁻¹ (y 2)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          ASEq p (∑ i : Fin 3, zcast p (c i) * y i) (∑ i : Fin 3, zcast p (c i) * c0 k i) := by
  classical
  obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
  have hvπ_pos : 0 < addVal v π := (val_lt_one_iff_hasValGt_zero v π).mp hπ_lt |>.resolve_left hπ_ne
  obtain ⟨Sres, hSres⟩ := hFinRes
  -- Scaling lemma: for ANY `(x₁, x₂) ≠ (0, 0)`, letting `M := min(addVal x₁, addVal x₂)` (attained by the smaller-val coord `s`),
  -- `(x₁/s, x₂/s)` lies in `𝒪_L²` with one unit coord, so `Q(x₁, x₂) = s² Q(x₁/s, x₂/s)` has `Q(x₁, x₂) ≠ 0` and exact val `2 * addVal s`!
  have hQ_homog : ∀ x₁ x₂ : L, (x₁ ≠ 0 ∨ x₂ ≠ 0) →
      ∃ s : L, s ≠ 0 ∧ HasValGe v x₁ (addVal v s) ∧ HasValGe v x₂ (addVal v s) ∧
        (s = x₁ ∨ s = x₂) ∧
        x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2 ≠ 0 ∧
        addVal v (x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2) = 2 * addVal v s := by
    intro x₁ x₂ hne
    have hs_ex : ∃ s : L, s ≠ 0 ∧ HasValGe v x₁ (addVal v s) ∧ HasValGe v x₂ (addVal v s) ∧ (s = x₁ ∨ s = x₂) := by
      by_cases hx1 : x₁ = 0
      · have hx2 : x₂ ≠ 0 := hne.resolve_left (not_not.mpr hx1)
        exact ⟨x₂, hx2, Or.inl hx1, Or.inr (le_refl _), Or.inr rfl⟩
      · by_cases hx2 : x₂ = 0
        · exact ⟨x₁, hx1, Or.inr (le_refl _), Or.inl hx2, Or.inl rfl⟩
        · by_cases hle : addVal v x₁ ≤ addVal v x₂
          · exact ⟨x₁, hx1, Or.inr (le_refl _), Or.inr hle, Or.inl rfl⟩
          · exact ⟨x₂, hx2, Or.inr (le_of_not_ge hle), Or.inr (le_refl _), Or.inr rfl⟩
    obtain ⟨s, hs_ne, hx1_ge, hx2_ge, hs_eq⟩ := hs_ex
    let u := x₁ / s; let w := x₂ / s
    have hu_ge : HasValGe v u 0 := by
      rcases hx1_ge with h0 | hval
      · left; simp [u, h0]
      · by_cases h0 : x₁ = 0; · left; simp [u, h0]
        · right; dsimp only [u]; rw [div_eq_mul_inv, addVal_mul v h0 (inv_ne_zero hs_ne), CoupledAS.addVal_inv v hs_ne]; linarith
    have hw_ge : HasValGe v w 0 := by
      rcases hx2_ge with h0 | hval
      · left; simp [w, h0]
      · by_cases h0 : x₂ = 0; · left; simp [w, h0]
        · right; dsimp only [w]; rw [div_eq_mul_inv, addVal_mul v h0 (inv_ne_zero hs_ne), CoupledAS.addVal_inv v hs_ne]; linarith
    have hunit : (u ≠ 0 ∧ addVal v u = 0) ∨ (w ≠ 0 ∧ addVal v w = 0) := by
      rcases hs_eq with rfl | rfl
      · left; have : u = 1 := div_self hs_ne; rw [this]; exact ⟨one_ne_zero, addVal_one v⟩
      · right; have : w = 1 := div_self hs_ne; rw [this]; exact ⟨one_ne_zero, addVal_one v⟩
    have ⟨hQuw_ne, hQuw_val⟩ := haniso u w hu_ge hw_ge hunit
    have hscale : x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2 = s ^ 2 * (u ^ 2 + a * u * w + b * w ^ 2) := by
      dsimp only [u, w]; field_simp [hs_ne]
    refine ⟨s, hs_ne, hx1_ge, hx2_ge, hs_eq, ?_, ?_⟩
    · rw [hscale]; exact mul_ne_zero (pow_ne_zero 2 hs_ne) hQuw_ne
    · rw [hscale, addVal_mul v (pow_ne_zero 2 hs_ne) hQuw_ne, CoupledAS.addVal_pow v hs_ne 2, hQuw_val, add_zero]
      push_cast; ring
  -- Subspace 1: `{(y₀, y₁, y₂) | y₂ ∈ ℘(L)}` (outer region `addVal s < 0`)!
  let S_out : Submodule (ZMod p) (Fin 3 → ZMod p) :=
    Submodule.span (ZMod p) {(![0, 0, 1] : Fin 3 → ZMod p)}
  -- Subspace 2: `{(y₀, y₁, y₂) | y₀ ∈ ℘(L) ∧ y₁ ∈ ℘(L)}` (inner region `addVal s > 0`)!
  let S_in : Submodule (ZMod p) (Fin 3 → ZMod p) :=
    Submodule.span (ZMod p) {(![1, 0, 0] : Fin 3 → ZMod p), (![0, 1, 0] : Fin 3 → ZMod p)}
  -- Finite unit-sphere tuples `HitUnit ⊆ (Fin 3 → {s // s ∈ Sres})`!
  let Tup := Fin 3 → {s // s ∈ Sres}
  let HitUnit : Finset Tup := Finset.univ.filter fun t =>
    ∃ x₁ x₂ : L, (x₁ ≠ 0 ∨ x₂ ≠ 0) ∧ x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2 ≠ 0 ∧
      ASEq p x₁ (t 0).1 ∧ ASEq p x₂ (t 1).1 ∧ ASEq p (x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2)⁻¹ (t 2).1
  let eU : Fin HitUnit.card ≃ {t // t ∈ HitUnit} := (Fintype.equivFinOfCardEq (Fintype.card_coe HitUnit)).symm
  -- Total `N = 2 + HitUnit.card`: index `0` = `S_out`, index `1` = `S_in`, index `2 + k` = `⊤` at `eU k`!
  let S_arr : Fin (HitUnit.card + 2) → Submodule (ZMod p) (Fin 3 → ZMod p) := fun k =>
    if hk0 : k.1 = 0 then S_out
    else if hk1 : k.1 = 1 then S_in
    else ⊤
  let c_arr : Fin (HitUnit.card + 2) → Fin 3 → L := fun k =>
    if hk0 : k.1 = 0 then 0
    else if hk1 : k.1 = 1 then 0
    else fun i => ((eU ⟨k.1 - 2, by omega⟩).1 i).1
  refine ⟨HitUnit.card + 2, S_arr, c_arr, fun y => ?_⟩
  constructor
  · rintro ⟨x₁, x₂, hne, hQne, h0, h1, h2⟩
    obtain ⟨s, hs_ne, hx1_ge, hx2_ge, _, _, hQval⟩ := hQ_homog x₁ x₂ hne
    rcases lt_trichotomy (addVal v s) 0 with hlt | heq0 | hgt
    · -- Outer region (`addVal s < 0` → `Q⁻¹ ∈ 𝔪_L ⊆ ℘(L)`): lands in coset `0` (`S_out`)!
      have hQinv_wp : InWP p (x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2)⁻¹ :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr
          (Or.inr (by rw [CoupledAS.addVal_inv v hQne, hQval]; linarith)))
      have hy2_wp : InWP p (y 2) := by
        have h := asEq_trans p (asEq_symm p h2) (show ASEq p _ 0 by unfold ASEq; simpa using hQinv_wp)
        unfold ASEq at h; simpa using h
      refine ⟨⟨0, by omega⟩, fun c hc => ?_⟩
      simp only [S_arr, c_arr, ↓reduceDIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hc ⊢
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hc
      have hce : ∑ i : Fin 3, zcast p (c i) * y i = zcast p r * y 2 := by
        rw [← hr, Fin.sum_univ_three]; simp [zcast]
      rw [hce]; simpa using asEq_zcast_mul p r (show ASEq p (y 2) 0 by unfold ASEq; simpa using hy2_wp)
    · -- Unit sphere (`addVal s = 0` → `x₁, x₂, Q⁻¹ ∈ 𝒪_L`): lands in `HitUnit`!
      rw [heq0] at hx1_ge hx2_ge hQval
      have hQinv_ge : HasValGe v (x₁ ^ 2 + a * x₁ * x₂ + b * x₂ ^ 2)⁻¹ 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv v hQne, hQval]; linarith)
      obtain ⟨s0, hs0_m, hs0_e⟩ := hSres x₁ hx1_ge
      obtain ⟨s1, hs1_m, hs1_e⟩ := hSres x₂ hx2_ge
      obtain ⟨s2, hs2_m, hs2_e⟩ := hSres _ hQinv_ge
      let t : Tup := ![⟨s0, hs0_m⟩, ⟨s1, hs1_m⟩, ⟨s2, hs2_m⟩]
      have ht_hit : t ∈ HitUnit := Finset.mem_filter.mpr ⟨Finset.mem_univ t, x₁, x₂, hne, hQne, hs0_e, hs1_e, hs2_e⟩
      let idx := eU.symm ⟨t, ht_hit⟩
      refine ⟨⟨idx.1 + 2, by omega⟩, fun c _ => ?_⟩
      have hne0 : idx.1 + 2 ≠ 0 := by omega
      have hne1 : idx.1 + 2 ≠ 1 := by omega
      have heU_eq : (eU idx).1 = t := by
        dsimp only [idx]; exact congrArg Subtype.val (Equiv.apply_symm_apply eU ⟨t, ht_hit⟩)
      simp only [c_arr, hne0, hne1, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      rw [heU_eq]
      apply asEq_sum; intro i _
      apply asEq_zcast_mul
      fin_cases i
      · exact asEq_trans p (asEq_symm p h0) hs0_e
      · exact asEq_trans p (asEq_symm p h1) hs1_e
      · exact asEq_trans p (asEq_symm p h2) hs2_e
    · -- Inner region (`addVal s > 0` → `x₁, x₂ ∈ 𝔪_L ⊆ ℘(L)`): lands in coset `1` (`S_in`)!
      have hx1_wp : InWP p x₁ := hHensel x₁ ((val_lt_one_iff_hasValGt_zero v x₁).mpr
        (hx1_ge.elim Or.inl fun hval => Or.inr (by linarith)))
      have hx2_wp : InWP p x₂ := hHensel x₂ ((val_lt_one_iff_hasValGt_zero v x₂).mpr
        (hx2_ge.elim Or.inl fun hval => Or.inr (by linarith)))
      have hy0_wp : InWP p (y 0) := by
        have h := asEq_trans p (asEq_symm p h0) (show ASEq p _ 0 by unfold ASEq; simpa using hx1_wp)
        unfold ASEq at h; simpa using h
      have hy1_wp : InWP p (y 1) := by
        have h := asEq_trans p (asEq_symm p h1) (show ASEq p _ 0 by unfold ASEq; simpa using hx2_wp)
        unfold ASEq at h; simpa using h
      refine ⟨⟨1, by omega⟩, fun c hc => ?_⟩
      simp only [S_arr, c_arr, one_ne_zero, ↓reduceDIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hc ⊢
      have hc2 : c 2 = 0 := by
        rw [Submodule.mem_span_pair] at hc
        obtain ⟨r1, r2, hr⟩ := hc
        have h2' := congrFun hr 2; simpa using h2'.symm
      rw [Fin.sum_univ_three, hc2, show (zcast p (0 : ZMod p) : L) = 0 by simp [zcast], zero_mul, add_zero]
      simpa using asEq_add p (asEq_zcast_mul p (c 0) (show ASEq p (y 0) 0 by unfold ASEq; simpa using hy0_wp))
        (asEq_zcast_mul p (c 1) (show ASEq p (y 1) 0 by unfold ASEq; simpa using hy1_wp))
  · -- Reverse direction: realize coset `0`, coset `1`, and every unit-sphere coset `2 + k`!
    rintro ⟨k, hk⟩
    by_cases hk0 : k.1 = 0
    · -- Realize `(y 0, y 1, 0)` in the outer region by picking `x₁ = y 0 + wp p u₁`, `x₂ = y 1` with `addVal x₁ < 0`!
      have hy2_wp : InWP p (y 2) := by
        have hc := hk (![0, 0, 1]) (by simp only [S_arr, hk0, ↓reduceDIte]; exact Submodule.subset_span (Set.mem_singleton _))
        simp only [c_arr, hk0, ↓reduceDIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hc
        rw [Fin.sum_univ_three] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          show (zcast p (0 : ZMod p) : L) = 0 by simp [zcast],
          zero_mul, zero_add] at hc
        have hzc1 : (zcast p (1 : ZMod p) : L) = 1 := by simp [zcast]
        have hc' : ASEq p (y 2) 0 := by simpa [hzc1] using hc
        unfold ASEq at hc'; simpa using hc'
      -- Pick `m ≥ 1` huge so `u₁ := (π ^ m)⁻¹` gives `addVal (y 0 + wp p u₁) < min 0 (addVal (y 1))`!
      obtain ⟨m0, hm0⟩ := exists_nat_gt ((max 0 (max (-addVal v (y 0)) (-addVal v (y 1))) + 1) / addVal v π)
      let m : ℕ := max 1 m0
      let u₁ : L := (π ^ m)⁻¹
      have hu₁_ne : u₁ ≠ 0 := inv_ne_zero (pow_ne_zero m hπ_ne)
      have hu₁_val : addVal v u₁ = -(m : ℝ) * addVal v π := by
        dsimp only [u₁]; rw [CoupledAS.addVal_inv v (pow_ne_zero m hπ_ne), CoupledAS.addVal_pow v hπ_ne m]; ring
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
      have hm_big : max 0 (max (-addVal v (y 0)) (-addVal v (y 1))) + 1 < (m : ℝ) * addVal v π := by
        have h1 := (div_lt_iff₀ hvπ_pos).mp hm0
        have h2 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 m0
        nlinarith
      have hle0_m : (0 : ℝ) ≤ max 0 (max (-addVal v (y 0)) (-addVal v (y 1))) := le_max_left _ _
      have hu₁_lt0 : addVal v u₁ < 0 := by rw [hu₁_val]; nlinarith
      let x₁ : L := y 0 + wp p u₁
      have hx₁_rew : x₁ = u₁ ^ p + (y 0 - u₁) := by dsimp only [x₁, wp]; ring
      have hrest_gt : HasValGt v (y 0 - u₁) (addVal v (u₁ ^ p)) := by
        rw [CoupledAS.addVal_pow v hu₁_ne p]
        apply hasValGt_sub v
        · by_cases h0 : y 0 = 0
          · exact Or.inl h0
          · right
            have hle_y0 := le_trans (le_max_left (-addVal v (y 0)) (-addVal v (y 1))) (le_max_right 0 _)
            nlinarith
        · right; nlinarith
      have ⟨hx₁_ne, hx₁_val⟩ := addVal_add_eq_of_hasValGt v (pow_ne_zero p hu₁_ne) (y := y 0 - u₁) hrest_gt
      rw [← hx₁_rew] at hx₁_ne hx₁_val
      rw [CoupledAS.addVal_pow v hu₁_ne p] at hx₁_val
      have hx₁_lt0 : addVal v x₁ < 0 := by nlinarith
      obtain ⟨s, _, hx1_ge, _, _, hQne, hQval⟩ := hQ_homog x₁ (y 1) (Or.inl hx₁_ne)
      have hs_lt0 : addVal v s < 0 := by have := hx1_ge.resolve_left hx₁_ne; linarith
      refine ⟨x₁, y 1, Or.inl hx₁_ne, hQne, ⟨u₁, by dsimp only [x₁]; ring⟩, asEq_refl p _, ?_⟩
      have hQinv_wp : InWP p (x₁ ^ 2 + a * x₁ * y 1 + b * y 1 ^ 2)⁻¹ :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr
          (Or.inr (by rw [CoupledAS.addVal_inv v hQne, hQval]; linarith)))
      exact asEq_trans p (show ASEq p _ 0 by unfold ASEq; simpa using hQinv_wp)
        (asEq_symm p (show ASEq p (y 2) 0 by unfold ASEq; simpa using hy2_wp))
    · by_cases hk1 : k.1 = 1
      · -- Realize `(0, 0, y 2)` in the inner region using `(x₁, 0) ↦ (x₁, 0, x₁⁻²)`!
        have hy0_wp : InWP p (y 0) := by
          have hc := hk (![1, 0, 0]) (by simp only [S_arr, hk1, ↓reduceDIte]; exact Submodule.subset_span (Set.mem_insert _ _))
          have hcz : ∑ i : Fin 3, zcast p ((![1, 0, 0] : Fin 3 → ZMod p) i) * c_arr k i = 0 := by
            simp [c_arr, hk1]
          rw [hcz, Fin.sum_univ_three] at hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            show (zcast p (0 : ZMod p) : L) = 0 by simp [zcast], show (zcast p (1 : ZMod p) : L) = 1 by simp [zcast],
            zero_mul, one_mul, add_zero] at hc
          unfold ASEq at hc; simpa using hc
        have hy1_wp : InWP p (y 1) := by
          have hc := hk (![0, 1, 0]) (by simp only [S_arr, hk1, ↓reduceDIte]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          have hcz : ∑ i : Fin 3, zcast p ((![0, 1, 0] : Fin 3 → ZMod p) i) * c_arr k i = 0 := by
            simp [c_arr, hk1]
          rw [hcz, Fin.sum_univ_three] at hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            show (zcast p (0 : ZMod p) : L) = 0 by simp [zcast], show (zcast p (1 : ZMod p) : L) = 1 by simp [zcast],
            zero_mul, one_mul, zero_add] at hc
          unfold ASEq at hc; simpa using hc
        -- Need `x₁ ∈ 𝔪_L \ {0}` with `ASEq p (x₁⁻²) (y 2)`!
        have hex_x1 : ∃ x₁ : L, x₁ ≠ 0 ∧ v x₁ < 1 ∧ ASEq p (x₁ ^ 2)⁻¹ (y 2) := by
          by_cases hp2 : p = 2
          · obtain ⟨m0, hm0⟩ := exists_nat_gt ((max 0 (-addVal v (y 2)) + 1) / addVal v π)
            let m : ℕ := max 1 m0
            let u : L := (π ^ m)⁻¹
            have hu_ne : u ≠ 0 := inv_ne_zero (pow_ne_zero m hπ_ne)
            have hu_val : addVal v u = -(m : ℝ) * addVal v π := by
              dsimp only [u]; rw [CoupledAS.addVal_inv v (pow_ne_zero m hπ_ne), CoupledAS.addVal_pow v hπ_ne m]; ring
            have hm_big : max 0 (-addVal v (y 2)) + 1 < (m : ℝ) * addVal v π := by
              have h1 := (div_lt_iff₀ hvπ_pos).mp hm0
              have h2 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 m0
              nlinarith
            have hle0_2 : (0 : ℝ) ≤ max 0 (-addVal v (y 2)) := le_max_left _ _
            have hu_lt0 : addVal v u < 0 := by rw [hu_val]; nlinarith
            let z : L := y 2 + wp p u
            have hz_rew : z = u ^ p + (y 2 - u) := by dsimp only [z, wp]; ring
            have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
            have hrest_gt : HasValGt v (y 2 - u) (addVal v (u ^ p)) := by
              rw [CoupledAS.addVal_pow v hu_ne p]
              apply hasValGt_sub v
              · by_cases h0 : y 2 = 0
                · exact Or.inl h0
                · right; have := le_max_right 0 (-addVal v (y 2)); nlinarith
              · right; nlinarith
            have ⟨hz_ne, hz_val⟩ := addVal_add_eq_of_hasValGt v (pow_ne_zero p hu_ne) (y := y 2 - u) hrest_gt
            rw [← hz_rew] at hz_ne hz_val
            rw [CoupledAS.addVal_pow v hu_ne p] at hz_val
            have hz_lt0 : addVal v z < 0 := by nlinarith
            refine ⟨z⁻¹, inv_ne_zero hz_ne,
              (val_lt_one_iff_hasValGt_zero v z⁻¹).mpr (Or.inr (by rw [CoupledAS.addVal_inv v hz_ne]; linarith)), ?_⟩
            rw [inv_pow, inv_inv]
            have hzp : z ^ 2 = z ^ p := by rw [hp2]
            rw [hzp]
            exact asEq_trans p (show ASEq p (z ^ p) z from ⟨z, rfl⟩) ⟨u, by dsimp only [z]; ring⟩
          · -- Odd prime `p ≠ 2`: `X²` on `B°(π⁻¹, -v(π))` (`t₀ := π⁻¹`, `ρ := -v(π)`) is non-collapsed!
            have hndvd2 : ¬ p ∣ 2 := fun hdvd =>
              hp2 ((Nat.Prime.dvd_iff_eq Nat.prime_two (Fact.out : Nat.Prime p).ne_one).mp hdvd).symm
            let P2 : Polynomial L := Polynomial.X ^ 2
            have hP2_not_col : ¬ IsCollapsedAt v p (shiftPoly P2 π⁻¹) (-addVal v π) := fun hcol => by
              have hsh : shiftPoly P2 π⁻¹ = Polynomial.C (π⁻¹ ^ 2) + Polynomial.C (2 * π⁻¹) * Polynomial.X + Polynomial.X ^ 2 := by
                dsimp only [shiftPoly, P2]; rw [Polynomial.pow_comp, Polynomial.X_comp]
                simp only [map_mul, map_pow, map_ofNat]; ring
              have hred2 : (asReduce p (shiftPoly P2 π⁻¹)).coeff 2 = 1 := by
                have hsplit : shiftPoly P2 π⁻¹ = Polynomial.monomial 0 (π⁻¹ ^ 2) +
                    (Polynomial.monomial 1 (2 * π⁻¹) + Polynomial.monomial 2 1) := by
                  rw [hsh]; simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_one, one_mul]; ring
                rw [hsplit, asReduce_add, asReduce_add, asReduce_monomial, asReduce_monomial, asReduce_monomial]
                have hsp0 : splitP p 0 = (0, 0) := splitP_zero p
                have hsp1 : splitP p 1 = (0, 1) :=
                  splitP_unique p Nat.one_ne_zero (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) (by ring)
                have hsp2 : splitP p 2 = (0, 2) := splitP_unique p (by norm_num) hndvd2 (by ring)
                rw [hsp0, hsp1, hsp2, frobInv_zero, frobInv_zero, frobInv_zero]
                simp [Polynomial.coeff_monomial]
              have h1 := hcol 2 (by omega) hndvd2
              rw [hred2] at h1
              have hge := h1.resolve_left one_ne_zero
              rw [addVal_one v] at hge; push_cast at hge; linarith
            have htriv : ∀ g ∈ collapsedSubspace v p (fun _ : Fin 1 => shiftPoly P2 π⁻¹) (-addVal v π), g = 0 := by
              intro g hg; ext i; rw [Subsingleton.elim i 0]; by_contra hg0
              have hg0' : g 0 ≠ 0 := hg0
              have hlin : linComb p (fun _ : Fin 1 => shiftPoly P2 π⁻¹) g = Polynomial.C (zcast p (g 0)) * shiftPoly P2 π⁻¹ := by
                unfold linComb; simp
              have hcol_g : IsCollapsedAt v p (Polynomial.C (zcast p (g 0)) * shiftPoly P2 π⁻¹) (-addVal v π) := by rwa [← hlin]
              apply hP2_not_col; intro m hm hprim
              have h1 := hcol_g m hm hprim
              rw [asReduce_zcast_smul, Polynomial.coeff_C_mul] at h1
              have hzc_ne : (zcast p (g 0) : L) ≠ 0 := fun h0 => by
                have : ((g 0).val : L) = 0 := by simpa [zcast] using h0
                exact hg0' ((ZMod.val_eq_zero _).mp
                  (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (g 0).val_lt))
              rcases h1 with h0 | hge
              · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
              · have hinv_ge : HasValGe v ((zcast p (g 0) : L)⁻¹) 0 :=
                  Or.inr (by rw [CoupledAS.addVal_inv v hzc_ne, addVal_zcast_eq_zero_of_ne v p hg0', neg_zero])
                have hm' := CoupledAS.hasValGe_mul v hinv_ge (Or.inr hge)
                rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm'; exact hm'
            obtain ⟨z, hz_ball, hz_sol⟩ := (exact_coupled_AS_image v p hHensel ⟨π, hπ_ne, hπ_lt⟩
              (fun _ : Fin 1 => P2) π⁻¹ (-addVal v π) (fun _ => y 2)).mpr
              (fun g hg => by rw [htriv g hg]; simp [asEq_refl])
            have hrew : z = π⁻¹ + (z - π⁻¹) := by ring
            have ⟨hz_ne, hz_val⟩ := addVal_add_eq_of_hasValGt v (inv_ne_zero hπ_ne) (y := z - π⁻¹)
              (by rwa [CoupledAS.addVal_inv v hπ_ne])
            rw [← hrew] at hz_ne hz_val
            rw [CoupledAS.addVal_inv v hπ_ne] at hz_val
            refine ⟨z⁻¹, inv_ne_zero hz_ne,
              (val_lt_one_iff_hasValGt_zero v z⁻¹).mpr (Or.inr (by rw [CoupledAS.addVal_inv v hz_ne, hz_val]; linarith)), ?_⟩
            rw [inv_pow, inv_inv]
            simpa [P2] using hz_sol 0
        obtain ⟨x₁, hx₁_ne, hvx₁_lt, hx₁_sol⟩ := hex_x1
        refine ⟨x₁, 0, Or.inl hx₁_ne, by simpa using pow_ne_zero 2 hx₁_ne, ?_, ?_, by simpa using hx₁_sol⟩
        · exact asEq_trans p (show ASEq p x₁ 0 by unfold ASEq; simpa using hHensel x₁ hvx₁_lt)
            (asEq_symm p (show ASEq p (y 0) 0 by unfold ASEq; simpa using hy0_wp))
        · exact asEq_symm p (show ASEq p (y 1) 0 by unfold ASEq; simpa using hy1_wp)
      · -- Unit-sphere singleton coset `2 + idx`!
        let idx : Fin HitUnit.card := ⟨k.1 - 2, by omega⟩
        obtain ⟨x₁, x₂, hne, hQne, h0, h1, h2⟩ := (Finset.mem_filter.mp (eU idx).2).2
        have hyi : ∀ i : Fin 3, ASEq p (y i) ((eU idx).1 i).1 := fun i => by
          let ei : Fin 3 → ZMod p := fun j => if j = i then 1 else 0
          have hc := hk ei (by simp only [S_arr, hk0, hk1, ↓reduceDIte]; exact Submodule.mem_top)
          simp only [c_arr, hk0, hk1, ↓reduceDIte] at hc
          have hsum_e : ∀ g : Fin 3 → L, ∑ j : Fin 3, zcast p (ei j) * g j = g i := fun g => by
            rw [Finset.sum_eq_single i]
            · simp [ei, zcast]
            · intro j _ hji; simp [ei, hji, zcast]
            · intro h; exact (h (Finset.mem_univ i)).elim
          rw [hsum_e, hsum_e] at hc; exact hc
        exact ⟨x₁, x₂, hne, hQne, asEq_trans p h0 (asEq_symm p (hyi 0)),
          asEq_trans p h1 (asEq_symm p (hyi 1)), asEq_trans p h2 (asEq_symm p (hyi 2))⟩

/-- **THEOREM 5D (Sharp Pure-Rational `IP` Boundary #1 — Parameter-Free Translation-Inversion Atom):**
Over EVERY perfect rank-1 valued field `(L, v)` of characteristic `p ≥ 2` (arbitrary residue field!)
with `hHensel`, `hNontriv`, and `∃ α₀, ¬ InWP p α₀`, the SINGLE parameter-free pure-rational atom
$$\psi(x; y) \;\equiv\; (x \ne y \;\land\; (x - y)^{-1} \in \wp(L))$$
has the **Independence Property (`IP`)** — shattering EVERY finite set `Fin n` (`n : ℕ`)!
Contrast with Theorem 4D: fixing the poles gives a finite union of affine cosets (zero IP),
whereas letting a single pole vary as a parameter `x` immediately births full `IP`! -/
theorem translation_inv_W1_IP_shattering [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    (n : ℕ) :
    ∃ a : Fin n → L, ∀ S : Finset (Fin n), ∃ y : L,
      ∀ i : Fin n, y ≠ a i ∧ (InWP p (y - a i)⁻¹ ↔ i ∈ S) := by
  classical
  cases n with
  | zero => exact ⟨Fin.elim0, fun _ => ⟨0, fun i => i.elim0⟩⟩
  | succ n' =>
    let m : ℕ := n' + 1
    have hm_pos : 1 ≤ m := Nat.succ_pos n'
    obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
    obtain ⟨α₀, hα₀⟩ := hNotTriv
    have hvπ_pos : 0 < addVal v π := (val_lt_one_iff_hasValGt_zero v π).mp hπ_lt |>.resolve_left hπ_ne
    -- Pole family `a i := π ^ (2 * m - i.1)` (`i : Fin m`), strictly decreasing valuations in `[(m+1) vπ, 2m vπ]`!
    let a : Fin m → L := fun i => π ^ (2 * m - i.1)
    have ha_ne : ∀ i : Fin m, a i ≠ 0 := fun i => pow_ne_zero _ hπ_ne
    have ha_val : ∀ i : Fin m, addVal v (a i) = ((2 * m - i.1 : ℕ) : ℝ) * addVal v π := fun i =>
      CoupledAS.addVal_pow v hπ_ne (2 * m - i.1)
    -- Form `G := ∏ i : Fin m, (X - C (a i))` and `F i := (X - C (a i))⁻¹ ∈ Localization.Away G`!
    let G : Polynomial L := ∏ i : Fin m, (Polynomial.X - Polynomial.C (a i)) ^ 1
    have hG_split : G.map (algebraMap L L) = Polynomial.C (1 : L) * ∏ i : Fin m, (Polynomial.X - Polynomial.C (a i)) ^ 1 := by
      simp [G]
    have hG0_ne : G.eval 0 ≠ 0 := by
      dsimp only [G]; rw [Polynomial.eval_prod]
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      simp [ha_ne i]
    -- Compute `poleRadius v hm_pos a 0 = 2 * m * addVal v π`!
    have hrad0 : poleRadius (L := L) v hm_pos a 0 = (2 * m : ℝ) * addVal v π := by
      apply le_antisymm
      · obtain ⟨i₀, hi₀⟩ := exists_poleRadius_eq (L := L) v hm_pos a 0
        rw [← hi₀]; simp only [map_zero, zero_sub, CoupledAS.addVal_neg, ha_val]
        have hle : ((2 * m - i₀.1 : ℕ) : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast Nat.sub_le (2 * m) i₀.1
        nlinarith
      · have hle := le_poleRadius (L := L) v hm_pos a 0 ⟨0, hm_pos⟩
        simp only [map_zero, zero_sub, CoupledAS.addVal_neg, ha_val, Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat] at hle
        exact hle
    let F : Fin m → Localization.Away G := fun i =>
      IsLocalization.mk' (Localization.Away G) (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)))
        (⟨G ^ 1, 1, rfl⟩ : Submonoid.powers G)
    have hF_eval : ∀ (y : L) (hy : G.eval y ≠ 0) (i : Fin m),
        locEvalHom y hy (F i) = (y - a i)⁻¹ := fun y hy i => by
      have hy_ai : ∀ j : Fin m, y - a j ≠ 0 := fun j h0 => hy (by
        dsimp only [G]; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0]))
      dsimp only [F]
      have hmk := locEvalHom_mk y hy (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j))) 1
      have hG_ev : G.eval y = (y - a i) * ∏ j ∈ Finset.univ.erase i, (y - a j) := by
        dsimp only [G]; rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [pow_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hprod_ne : ∏ j ∈ Finset.univ.erase i, (y - a j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hy_ai j
      rw [hmk, pow_one, Polynomial.eval_prod, hG_ev]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hy_ai i, hprod_ne]
    -- Key step: prove `rat1W1CollapsedSubspace` at `x₀ = 0` is `{0}`!
    have htriv : ∀ c ∈ rat1W1CollapsedSubspace v v p (fun _ => rfl) hm_pos one_ne_zero (fun _ => le_refl 1) hG_split F hG0_ne,
        c = 0 := by
      intro c hc
      by_contra hc_ne
      -- Pick the SMALLEST index `i₀ : Fin m` with `c i₀ ≠ 0` (so `a i₀` has the LARGEST valuation `r₀ = (2m - i₀) vπ`)!
      have hsupp_ne : (Finset.univ.filter fun i : Fin m => c i ≠ 0).Nonempty := by
        by_contra hempty; apply hc_ne; ext i
        by_contra hi; exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ : Fin m := (Finset.univ.filter fun i : Fin m => c i ≠ 0).min' hsupp_ne
      have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hsupp_ne)).2
      have hi₀_min : ∀ i : Fin m, c i ≠ 0 → i₀ ≤ i := fun i hi =>
        Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      set r₀ : ℝ := addVal v (a i₀)
      have hr₀_pos : 0 < r₀ := by
        dsimp only [r₀]; rw [ha_val i₀]
        have hpos : (0 : ℝ) < ((2 * m - i₀.1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * m - i₀.1 by omega)
        nlinarith
      -- Choose radius `ρ_e := 2 * m * vπ + vπ / 2` (`ε := vπ / 2 > 0`) and truncation `M ≥ 2` with `M * (vπ / 2) > 2 * m * vπ` (`M := 4 * m + 1`)!
      set ε : ℝ := addVal v π / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; linarith
      let M : ℕ := 4 * m + 1
      -- Geometric-series Taylor polynomial `T_M(Y) := ∑ i, C (-zcast (c i) * (a i)⁻¹) * ∑ k < M, C ((a i)⁻¹ ^ k) * Y^k`!
      let T_M : Polynomial L :=
        ∑ i : Fin m, ∑ k ∈ Finset.range M, Polynomial.C (-zcast p (c i) * ((a i)⁻¹) ^ (k + 1)) * Polynomial.X ^ k
      -- 1. Uniform approximation on `B°(0, 2m * vπ + ε)`: `HasValGt v (∑ zcast (c i) * (y - a i)⁻¹ - T_M.eval y) 0`!
      have happrox : ∀ (y : L) (hy : HasValGt v y ((2 * m : ℝ) * addVal v π + ε)),
          HasValGt v ((∑ i : Fin m, zcast p (c i) * (y - a i)⁻¹) - T_M.eval y) 0 := by
        intro y hy
        have hTM_ev : T_M.eval y = ∑ i : Fin m, (-zcast p (c i) * (a i)⁻¹ * ∑ k ∈ Finset.range M, (y / a i) ^ k) := by
          dsimp only [T_M]; change (Polynomial.evalRingHom y) _ = _
          rw [map_sum]; apply Finset.sum_congr rfl; intro i _
          rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, pow_succ, div_eq_mul_inv]
          ring
        rw [hTM_ev, ← Finset.sum_sub_distrib]
        apply hasValGt_sum; intro i _
        have hy_gt_ai : HasValGt v y (addVal v (a i)) := by
          have hle : addVal v (a i) ≤ (2 * m : ℝ) * addVal v π + ε := by
            rw [ha_val i]; have h1 : ((2 * m - i.1 : ℕ) : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast Nat.sub_le (2 * m) i.1
            nlinarith
          exact hasValGt_mono v hle hy
        have hyai_rew : y - a i = (-a i) + y := by ring
        have ⟨hyai_ne, hyai_val⟩ := addVal_add_eq_of_hasValGt v (neg_ne_zero.mpr (ha_ne i))
          (y := y) (by rwa [CoupledAS.addVal_neg])
        rw [← hyai_rew] at hyai_ne hyai_val
        rw [CoupledAS.addVal_neg] at hyai_val
        have hdiff_i : zcast p (c i) * (y - a i)⁻¹ - (-zcast p (c i) * (a i)⁻¹ * ∑ k ∈ Finset.range M, (y / a i) ^ k) =
            zcast p (c i) * (y - a i)⁻¹ * (y / a i) ^ M := by
          have hgeom := geom_sum_mul_neg (y / a i) M
          have h1w : 1 - y / a i = -(y - a i) / a i := by field_simp [ha_ne i]; ring
          have h1w_ne : 1 - y / a i ≠ 0 := by rw [h1w]; exact div_ne_zero (neg_ne_zero.mpr hyai_ne) (ha_ne i)
          have hsum_eq : ∑ k ∈ Finset.range M, (y / a i) ^ k = (1 - (y / a i) ^ M) / (1 - y / a i) :=
            eq_div_of_mul_eq h1w_ne hgeom
          rw [hsum_eq, h1w]; field_simp [ha_ne i, hyai_ne]; ring
        rw [hdiff_i]
        have hzc_ge : HasValGe v (zcast p (c i) : L) 0 := by
          by_cases h0 : c i = 0; · left; simp [zcast, h0]
          · right; exact le_of_eq (addVal_zcast_eq_zero_of_ne v p h0).symm
        have hinv_ge : HasValGe v (y - a i)⁻¹ (-((2 * m : ℝ) * addVal v π)) := by
          right; rw [CoupledAS.addVal_inv v hyai_ne, hyai_val, ha_val i]
          have h1 : ((2 * m - i.1 : ℕ) : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast Nat.sub_le (2 * m) i.1
          nlinarith
        have hya_gt : HasValGt v (y / a i) ε := by
          rw [div_eq_mul_inv]
          have hainv_ge : HasValGe v (a i)⁻¹ (-((2 * m : ℝ) * addVal v π)) := by
            right; rw [CoupledAS.addVal_inv v (ha_ne i), ha_val i]
            have h1 : ((2 * m - i.1 : ℕ) : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast Nat.sub_le (2 * m) i.1
            nlinarith
          have hm := hasValGt_mul_of_gt_ge v hy hainv_ge
          exact hasValGt_mono v (by linarith) hm
        have hpow_gt := hasValGt_pow v hya_gt (show 1 ≤ M by dsimp only [M]; omega)
        have hpref_ge := CoupledAS.hasValGe_mul v hzc_ge hinv_ge
        rw [zero_add] at hpref_ge
        have htot := hasValGt_mul_of_ge_gt v hpref_ge hpow_gt
        have hM_big : (0 : ℝ) ≤ -((2 * m : ℝ) * addVal v π) + (M : ℝ) * ε := by
          dsimp only [M, ε]; push_cast; linarith
        exact hasValGt_mono v hM_big htot
      -- 2. Exact valuation of `T_M.coeff k = -(k + 1) * r₀` for ALL `1 ≤ k < M` (and `0` for `k ≥ M`)!
      have hTM_coeff : ∀ k : ℕ, k < M →
          T_M.coeff k ≠ 0 ∧ addVal v (T_M.coeff k) = -((k + 1 : ℕ) : ℝ) * r₀ := by
        intro k hk
        have hck : T_M.coeff k = ∑ i : Fin m, -zcast p (c i) * ((a i)⁻¹) ^ (k + 1) := by
          dsimp only [T_M]; rw [coeff_finset_sum]; apply Finset.sum_congr rfl; intro i _
          rw [coeff_finset_sum, Finset.sum_eq_single k]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp only [↓reduceIte, mul_one]
          · intro j _ hjk; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [Ne.symm hjk]
          · intro h; exact (h (Finset.mem_range.mpr hk)).elim
        rw [hck, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hzc0_ne : (zcast p (c i₀) : L) ≠ 0 := fun h0 => by
          have : ((c i₀).val : L) = 0 := by simpa [zcast] using h0
          exact hi₀_ne ((ZMod.val_eq_zero _).mp
            (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c i₀).val_lt))
        have hlead_ne : -zcast p (c i₀) * ((a i₀)⁻¹) ^ (k + 1) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr hzc0_ne) (pow_ne_zero _ (inv_ne_zero (ha_ne i₀)))
        have hlead_val : addVal v (-zcast p (c i₀) * ((a i₀)⁻¹) ^ (k + 1)) = -((k + 1 : ℕ) : ℝ) * r₀ := by
          rw [addVal_mul v (neg_ne_zero.mpr hzc0_ne) (pow_ne_zero _ (inv_ne_zero (ha_ne i₀))),
            CoupledAS.addVal_neg, addVal_zcast_eq_zero_of_ne v p hi₀_ne, zero_add,
            CoupledAS.addVal_pow v (inv_ne_zero (ha_ne i₀)), CoupledAS.addVal_inv v (ha_ne i₀)]
          dsimp only [r₀]; ring
        have hrest_gt : HasValGt v (∑ i ∈ Finset.univ.erase i₀, -zcast p (c i) * ((a i)⁻¹) ^ (k + 1))
            (addVal v (-zcast p (c i₀) * ((a i₀)⁻¹) ^ (k + 1))) := by
          rw [hlead_val]; apply hasValGt_sum; intro i hi
          have hi_ne0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          by_cases hci : c i = 0
          · left; simp [zcast, hci]
          · right
            have hzc_i_ne : (zcast p (c i) : L) ≠ 0 := fun h0 => by
              have : ((c i).val : L) = 0 := by simpa [zcast] using h0
              exact hci ((ZMod.val_eq_zero _).mp
                (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c i).val_lt))
            rw [addVal_mul v (neg_ne_zero.mpr hzc_i_ne) (pow_ne_zero _ (inv_ne_zero (ha_ne i))),
              CoupledAS.addVal_neg, addVal_zcast_eq_zero_of_ne v p hci, zero_add,
              CoupledAS.addVal_pow v (inv_ne_zero (ha_ne i)), CoupledAS.addVal_inv v (ha_ne i)]
            have hlt_i : i₀.1 < i.1 := lt_of_le_of_ne (hi₀_min i hci) (fun h => hi_ne0 (Fin.ext h.symm))
            have hval_lt : addVal v (a i) < r₀ := by
              dsimp only [r₀]; rw [ha_val i, ha_val i₀]
              have hnat_lt : ((2 * m - i.1 : ℕ) : ℝ) < ((2 * m - i₀.1 : ℕ) : ℝ) := by exact_mod_cast (show 2 * m - i.1 < 2 * m - i₀.1 by omega)
              nlinarith
            have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            nlinarith
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hlead_ne
          (y := ∑ i ∈ Finset.univ.erase i₀, -zcast p (c i) * ((a i)⁻¹) ^ (k + 1)) hrest_gt
        exact ⟨hne, by rw [hval, hlead_val]⟩
      -- 3. Strict dominance for `(asReduce p T_M).coeff 1`: `-2 * r₀` strictly beats `-(1 + 1/p^e) * r₀` for all `e ≥ 1`!
      have h1_lt_M : 1 < M := by dsimp only [M]; omega
      have ⟨hT1_ne, hT1_val⟩ := hTM_coeff 1 h1_lt_M
      have hred_c1 : (asReduce p T_M).coeff 1 =
          T_M.coeff 1 + ∑ k ∈ T_M.support.erase 1,
            (Polynomial.monomial (splitP p k).2 (frobInv p (splitP p k).1 (T_M.coeff k))).coeff 1 := by
        unfold asReduce; rw [coeff_finset_sum]
        rw [← Finset.add_sum_erase T_M.support _ (Polynomial.mem_support_iff.mpr hT1_ne)]
        congr 1
        have hsp1 : splitP p 1 = (0, 1) :=
          splitP_unique p Nat.one_ne_zero (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) (by ring)
        rw [hsp1, frobInv_zero, Polynomial.coeff_monomial_same]
      have hrest_red_gt : HasValGt v (∑ k ∈ T_M.support.erase 1,
          (Polynomial.monomial (splitP p k).2 (frobInv p (splitP p k).1 (T_M.coeff k))).coeff 1) (-2 * r₀) := by
        apply hasValGt_sum; intro k hk
        have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
        have hk_supp : k ∈ T_M.support := (Finset.mem_erase.mp hk).2
        by_cases hsp2 : (splitP p k).2 = 1
        · rw [hsp2, Polynomial.coeff_monomial_same]
          have hk0 : k ≠ 0 := fun h0 => by
            subst h0; rw [splitP_zero] at hsp2; exact zero_ne_one hsp2
          have hspec := (splitP_spec p k).1
          have he_pos : 1 ≤ (splitP p k).1 := by
            by_contra hlt; have he0 : (splitP p k).1 = 0 := by omega
            rw [he0, hsp2, pow_zero, mul_one] at hspec; exact hk1 hspec
          have hk_lt_M : k < M := by
            by_contra hge; push Not at hge
            apply Polynomial.mem_support_iff.mp hk_supp
            dsimp only [T_M]; rw [coeff_finset_sum]; apply Finset.sum_eq_zero; intro i _
            rw [coeff_finset_sum]; apply Finset.sum_eq_zero; intro j hj
            have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            simp only [hjk.symm, ↓reduceIte, mul_zero]
          set e := (splitP p k).1
          have hkeq : k = p ^ e := by rw [hsp2, mul_one] at hspec; exact hspec
          by_cases hfn0 : frobInv p e (T_M.coeff k) = 0
          · exact Or.inl hfn0
          · right
            have ⟨_, hck_val⟩ := hTM_coeff k hk_lt_M
            have hval_pow : ((p ^ e : ℕ) : ℝ) * addVal v (frobInv p e (T_M.coeff k)) = addVal v (T_M.coeff k) := by
              rw [← CoupledAS.addVal_pow v hfn0 (p ^ e), frobInv_pow_p_iter]
            have hk_cast : ((k : ℕ) : ℝ) = ((p ^ e : ℕ) : ℝ) := by exact_mod_cast hkeq
            rw [hck_val, Nat.cast_add, Nat.cast_one, hk_cast] at hval_pow
            have hpe_ge2 : (2 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by
              have : 2 ≤ p ^ e := le_trans (Fact.out : Nat.Prime p).two_le (Nat.le_self_pow (by omega) p)
              exact_mod_cast this
            nlinarith
        · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hsp2)]; exact Or.inl rfl
      have hT1_val' : addVal v (T_M.coeff 1) = -2 * r₀ := by simpa using hT1_val
      have ⟨hred1_ne, hred1_val⟩ := addVal_add_eq_of_hasValGt v hT1_ne
        (y := ∑ k ∈ T_M.support.erase 1, (Polynomial.monomial (splitP p k).2 (frobInv p (splitP p k).1 (T_M.coeff k))).coeff 1)
        (by rwa [hT1_val'])
      rw [← hred_c1] at hred1_ne hred1_val
      rw [hT1_val'] at hred1_val
      -- 4. Check `-2 * r₀ + (2m * vπ + ε) < 0` (`i₀ < m` → `2m - 2 i₀ ≥ 2` → `-(2m - 2i₀) + 1/2 ≤ -3/2 < 0`)!
      have hTM_not_col : ¬ IsCollapsedAt v p T_M ((2 * m : ℝ) * addVal v π + ε) := fun hcol => by
        have h1 := hcol 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p))
        have hge := h1.resolve_left hred1_ne
        rw [hred1_val] at hge
        have hr₀_eq : r₀ = ((2 * m - i₀.1 : ℕ) : ℝ) * addVal v π := ha_val i₀
        have hi0_le : ((i₀.1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i₀.2
        have hsub_cast : ((2 * m - i₀.1 : ℕ) : ℝ) = 2 * (m : ℝ) - (i₀.1 : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hr₀_eq, hsub_cast] at hge; dsimp only [ε] at hge; nlinarith
      -- 5. By `exact_coupled_AS_image` on `T_M` at `(0, 2m * vπ + ε)`, pick `y` with `T_M(y) ≡_wp T_M(0) + α₀`, contradicting `hc`!
      have htriv1 : ∀ g ∈ collapsedSubspace v p (fun _ : Fin 1 => T_M) ((2 * m : ℝ) * addVal v π + ε), g = 0 := by
        intro g hg; ext j; rw [Subsingleton.elim j 0]; by_contra hg0
        have hg0' : g 0 ≠ 0 := hg0
        have hlin : linComb p (fun _ : Fin 1 => T_M) g = Polynomial.C (zcast p (g 0)) * T_M := by unfold linComb; simp
        have hcol_g : IsCollapsedAt v p (Polynomial.C (zcast p (g 0)) * T_M) ((2 * m : ℝ) * addVal v π + ε) := by rwa [← hlin]
        apply hTM_not_col; intro k hk hprim
        have h1 := hcol_g k hk hprim
        rw [asReduce_zcast_smul, Polynomial.coeff_C_mul] at h1
        have hzc_ne : (zcast p (g 0) : L) ≠ 0 := fun h0 => by
          have : ((g 0).val : L) = 0 := by simpa [zcast] using h0
          exact hg0' ((ZMod.val_eq_zero _).mp
            (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (g 0).val_lt))
        rcases h1 with h0 | hge
        · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
        · have hinv_ge : HasValGe v ((zcast p (g 0) : L)⁻¹) 0 :=
            Or.inr (by rw [CoupledAS.addVal_inv v hzc_ne, addVal_zcast_eq_zero_of_ne v p hg0', neg_zero])
          have hm' := CoupledAS.hasValGe_mul v hinv_ge (Or.inr hge)
          rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm'; exact hm'
      have hshift0 : (fun _ : Fin 1 => shiftPoly T_M 0) = (fun _ : Fin 1 => T_M) := funext fun _ => by unfold shiftPoly; simp
      have h1row := (exact_coupled_AS_image v p hHensel ⟨π, hπ_ne, hπ_lt⟩
        (fun _ : Fin 1 => T_M) 0 ((2 * m : ℝ) * addVal v π + ε) (fun _ => T_M.eval 0 + α₀)).mpr
      rw [hshift0] at h1row
      obtain ⟨y, hy0, hTM_sol⟩ := h1row fun g hg => by rw [htriv1 g hg]; simp [asEq_refl]
      have hy_gt : HasValGt v y ((2 * m : ℝ) * addVal v π + ε) := by simpa using hy0
      have hy_ball : HasValGt v (y - 0) (poleRadius (L := L) v hm_pos a 0) := by
        rw [sub_zero, hrad0]; exact hasValGt_mono v (by linarith) hy_gt
      have hcol_y := hc y hy_ball
      rw [locEvalHom_rat1W1LinComb, locEvalHom_rat1W1LinComb] at hcol_y
      have hyG_y : G.eval y ≠ 0 :=
        (eval_G_ball_const_val v v (fun _ => rfl) hm_pos one_ne_zero (fun _ => le_refl 1) hG_split hG0_ne le_rfl (by simpa using hy_ball)).1
      have hev_y : ∑ i : Fin m, zcast p (c i) * locEvalHom y hyG_y (F i) = ∑ i : Fin m, zcast p (c i) * (y - a i)⁻¹ :=
        Finset.sum_congr rfl fun i _ => by rw [hF_eval]
      have hev_0 : ∑ i : Fin m, zcast p (c i) * locEvalHom 0 hG0_ne (F i) = ∑ i : Fin m, zcast p (c i) * (0 - a i)⁻¹ :=
        Finset.sum_congr rfl fun i _ => by rw [hF_eval]
      rw [hev_y, hev_0] at hcol_y
      have hFy_TM : ASEq p (∑ i : Fin m, zcast p (c i) * (y - a i)⁻¹) (T_M.eval y) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (happrox y hy_gt))
      have hF0_TM : ASEq p (∑ i : Fin m, zcast p (c i) * (0 - a i)⁻¹) (T_M.eval 0) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (happrox 0 (hasValGt_zero v _)))
      have hTM_same : ASEq p (T_M.eval y) (T_M.eval 0) :=
        asEq_trans p (asEq_symm p hFy_TM) (asEq_trans p hcol_y hF0_TM)
      have hα_wp : InWP p α₀ := by
        have h := asEq_trans p (asEq_symm p hTM_same) (hTM_sol 0)
        unfold ASEq at h
        have hrew : T_M.eval 0 - (T_M.eval 0 + α₀) = -α₀ := by ring
        rw [hrew] at h; simpa using inWP_neg p h
      exact hα₀ hα_wp
    -- Conclude shattering for EVERY `S : Finset (Fin m)` via `exact_rat1_shell_W1_image`!
    refine ⟨a, fun S => ?_⟩
    let target : Fin m → L := fun i => if i ∈ S then 0 else α₀
    obtain ⟨y, hy_ball, hy_sol⟩ := (exact_rat1_shell_W1_image v v p (fun _ => rfl) hHensel ⟨π, hπ_ne, hπ_lt⟩
      hm_pos one_ne_zero (fun _ => le_refl 1) hG_split F hG0_ne target).mpr
      (fun c hc => by rw [htriv c hc]; simp [zcast, asEq_refl])
    refine ⟨y, fun i => ?_⟩
    have hyG : G.eval y ≠ 0 :=
      (eval_G_ball_const_val v v (fun _ => rfl) hm_pos one_ne_zero (fun _ => le_refl 1) hG_split hG0_ne le_rfl (by simpa using hy_ball)).1
    have hy_ne_ai : y ≠ a i := fun heq => hyG (by
      dsimp only [G]; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [heq]))
    refine ⟨hy_ne_ai, ?_⟩
    have hsi := hy_sol i
    rw [hF_eval y hyG i] at hsi
    dsimp only [target] at hsi
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, iff_true] at hsi ⊢
      unfold ASEq at hsi; simpa using hsi
    · simp only [hi, ↓reduceIte, iff_false] at hsi ⊢
      intro hwp
      exact hα₀ (by
        have h := asEq_trans p (asEq_symm p hsi) (show ASEq p _ 0 by unfold ASEq; simpa using hwp)
        unfold ASEq at h; simpa using h)

/-- **THEOREM 5E (Sharp Pure-Rational `IP` Boundary #2 — Zero-Equality Existential 1-Variable Rational Formula):**
Over EVERY perfect rank-1 valued field `(L, v)` of characteristic `p ≥ 2` (arbitrary residue field!)
with `hHensel`, `hNontriv`, and `∃ α₀, ¬ InWP p α₀`, the **ZERO-EQUALITY, PARAMETER-FREE** existential
1-variable rational `W_1` formula
$$\Psi_{\mathrm{rat}}(a; b) \;\equiv\; \exists y \in L,\; \Big(y \ne a \;\land\; \frac{a^2}{y - a} \notin \wp(L) \;\land\; b \cdot y \in \wp(L)\Big)$$
shatters EVERY finite set `Fin n` (`n : ℕ`)!
This shows that existential projection of 1-variable rational `W_1` predicates already has full `IP`
without any field equality atoms (completing the boundary with Theorem 4D and motivated by `dreamer-bee` `#34`). -/
theorem pure_rational_1var_W1_IP_no_equality [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    (n : ℕ) :
    ∃ a : Fin n → L, ∀ S : Finset (Fin n), ∃ b : L,
      ∀ i : Fin n,
        (∃ y : L, y ≠ a i ∧ ¬ InWP p ((a i) ^ 2 / (y - a i)) ∧ InWP p (b * y)) ↔ i ∈ S := by
  classical
  cases n with
  | zero => exact ⟨Fin.elim0, fun _ => ⟨0, fun i => i.elim0⟩⟩
  | succ n' =>
    let m : ℕ := n' + 1
    obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
    obtain ⟨α₀, hα₀⟩ := hNotTriv
    have hvπ_pos : 0 < addVal v π := (val_lt_one_iff_hasValGt_zero v π).mp hπ_lt |>.resolve_left hπ_ne
    have hα₀_ne : α₀ ≠ 0 := fun h0 => hα₀ (by rw [h0]; exact ⟨0, by simp [wp, zero_pow (Fact.out : Nat.Prime p).ne_zero]⟩)
    have hα₀_le0 : addVal v α₀ ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hα₀ (hHensel α₀ ((val_lt_one_iff_hasValGt_zero v α₀).mpr (Or.inr hgt)))
    -- Set `a i := π ^ (m + i.1)` (`i : Fin m`), so `addVal(a i) = (m + i) vπ ∈ [m vπ, (2m - 1) vπ]`!
    let a : Fin m → L := fun i => π ^ (m + i.1)
    have ha_ne : ∀ i : Fin m, a i ≠ 0 := fun i => pow_ne_zero _ hπ_ne
    have ha_val : ∀ i : Fin m, addVal v (a i) = ((m + i.1 : ℕ) : ℝ) * addVal v π := fun i =>
      CoupledAS.addVal_pow v hπ_ne (m + i.1)
    -- Ball radius `ρ := -(2 * m - 1/2) * vπ`: linear polynomials `P_i(B) = a_i * B` are uncollapsed on `B°(0, ρ)`!
    let ρ : ℝ := -((2 * (m : ℝ) - 1 / 2) * addVal v π)
    let P_lin : Fin m → Polynomial L := fun i => Polynomial.C (a i) * Polynomial.X
    have htriv : ∀ c ∈ collapsedSubspace v p P_lin ρ, c = 0 := by
      intro c hc
      by_contra hc_ne
      have hsupp_ne : (Finset.univ.filter fun i : Fin m => c i ≠ 0).Nonempty := by
        by_contra hempty; apply hc_ne; ext i
        by_contra hi; exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ : Fin m := (Finset.univ.filter fun i : Fin m => c i ≠ 0).min' hsupp_ne
      have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hsupp_ne)).2
      have hi₀_min : ∀ i : Fin m, c i ≠ 0 → i₀ ≤ i := fun i hi =>
        Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      -- `linComb p P_lin c = C (∑ zcast (c i) * a i) * X`, which is ALREADY `asReduce`-reduced!
      have hlc : linComb p P_lin c = Polynomial.monomial 1 (∑ i : Fin m, zcast p (c i) * a i) := by
        unfold linComb; dsimp only [P_lin]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; rw [← mul_assoc, ← map_mul]
      have hred_c1 : (asReduce p (linComb p P_lin c)).coeff 1 = ∑ i : Fin m, zcast p (c i) * a i := by
        rw [hlc, asReduce_monomial]
        have hsp1 : splitP p 1 = (0, 1) :=
          splitP_unique p Nat.one_ne_zero (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) (by ring)
        rw [hsp1, frobInv_zero, Polynomial.coeff_monomial_same]
      -- `i₀` strictly dominates `∑ i, zcast (c i) * a i`!
      have hzc0_ne : (zcast p (c i₀) : L) ≠ 0 := fun h0 => by
        have : ((c i₀).val : L) = 0 := by simpa [zcast] using h0
        exact hi₀_ne ((ZMod.val_eq_zero _).mp
          (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c i₀).val_lt))
      have hlead_ne : zcast p (c i₀) * a i₀ ≠ 0 := mul_ne_zero hzc0_ne (ha_ne i₀)
      have hlead_val : addVal v (zcast p (c i₀) * a i₀) = addVal v (a i₀) := by
        rw [addVal_mul v hzc0_ne (ha_ne i₀), addVal_zcast_eq_zero_of_ne v p hi₀_ne, zero_add]
      have hrest_gt : HasValGt v (∑ i ∈ Finset.univ.erase i₀, zcast p (c i) * a i)
          (addVal v (zcast p (c i₀) * a i₀)) := by
        rw [hlead_val]; apply hasValGt_sum; intro i hi
        have hi_ne0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        by_cases hci : c i = 0
        · left; simp [zcast, hci]
        · right
          have hzc_i_ne : (zcast p (c i) : L) ≠ 0 := fun h0 => by
            have : ((c i).val : L) = 0 := by simpa [zcast] using h0
            exact hci ((ZMod.val_eq_zero _).mp
              (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c i).val_lt))
          rw [addVal_mul v hzc_i_ne (ha_ne i), addVal_zcast_eq_zero_of_ne v p hci, zero_add, ha_val i, ha_val i₀]
          have hlt : i₀.1 < i.1 := lt_of_le_of_ne (hi₀_min i hci) (fun h => hi_ne0 (Fin.ext h.symm))
          have hltR : ((m + i₀.1 : ℕ) : ℝ) < ((m + i.1 : ℕ) : ℝ) := by exact_mod_cast (show m + i₀.1 < m + i.1 by omega)
          nlinarith
      have ⟨hsum_ne, hsum_val⟩ := addVal_add_eq_of_hasValGt v hlead_ne
        (y := ∑ i ∈ Finset.univ.erase i₀, zcast p (c i) * a i) hrest_gt
      have hsum_eq := Finset.add_sum_erase Finset.univ (fun i : Fin m => zcast p (c i) * a i) (Finset.mem_univ i₀)
      rw [hsum_eq] at hsum_ne hsum_val
      rw [hlead_val] at hsum_val
      have h1 := hc 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p))
      rw [hred_c1] at h1
      have hge := h1.resolve_left hsum_ne
      rw [hsum_val, ha_val i₀] at hge
      have hi0_le : ((m + i₀.1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) - 1 := by
        have : m + i₀.1 + 1 ≤ 2 * m := by omega
        have hR : ((m + i₀.1 + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR ⊢; linarith
      dsimp only [ρ] at hge; push_cast at hge hi0_le; nlinarith
    -- For ANY `S : Finset (Fin m)`, pick `b ∈ B°(0, ρ)` with `b * a i ≡_wp (if i ∈ S then 0 else α₀)`!
    refine ⟨a, fun S => ?_⟩
    let target : Fin m → L := fun i => if i ∈ S then 0 else α₀
    have hshift0 : (fun i => shiftPoly (P_lin i) 0) = P_lin := funext fun i => by unfold shiftPoly; simp
    have hsol_ex := (exact_coupled_AS_image v p hHensel ⟨π, hπ_ne, hπ_lt⟩ P_lin 0 ρ target).mpr
    rw [hshift0] at hsol_ex
    obtain ⟨b, hb0, hb_sol⟩ := hsol_ex fun c hc => by rw [htriv c hc]; simp [zcast, asEq_refl]
    have hb_gt : HasValGt v b ρ := by simpa using hb0
    refine ⟨b, fun i => ?_⟩
    have hbi_sol : ASEq p (b * a i) (target i) := by
      have h := hb_sol i; dsimp only [P_lin] at h
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm] at h
      exact h
    -- Helper: ANY `h` with `HasValGe v h (2 * addVal v (a i))` satisfies `b * h ∈ 𝔪_L ⊆ ℘(L)`!
    have hbh_wp : ∀ h : L, HasValGe v h (2 * addVal v (a i)) → InWP p (b * h) := fun h hh => by
      apply hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr _)
      have h2m : (2 * (m : ℝ)) * addVal v π ≤ 2 * addVal v (a i) := by
        rw [ha_val i]; have : (m : ℝ) ≤ ((m + i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m i.1
        nlinarith
      have hh' := CoupledAS.hasValGe_mono v h2m hh
      have hm := hasValGt_mul_of_gt_ge v hb_gt hh'
      exact hasValGt_mono v (by dsimp only [ρ]; linarith) hm
    constructor
    · rintro ⟨y, hy_ne, hnot_wp, hby_wp⟩
      have hdiff_ne : y - a i ≠ 0 := sub_ne_zero.mpr hy_ne
      have hdiv_le0 : addVal v ((a i) ^ 2 / (y - a i)) ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hnot_wp (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (Or.inr hgt)))
      have hya_ge : HasValGe v (y - a i) (2 * addVal v (a i)) := by
        right
        rw [div_eq_mul_inv, addVal_mul v (pow_ne_zero 2 (ha_ne i)) (inv_ne_zero hdiff_ne),
          CoupledAS.addVal_pow v (ha_ne i) 2, CoupledAS.addVal_inv v hdiff_ne] at hdiv_le0
        push_cast at hdiv_le0; linarith
      have hbai_wp : InWP p (b * a i) := by
        have hrew : b * a i = b * y - b * (y - a i) := by ring
        rw [hrew]; exact inWP_sub p hby_wp (hbh_wp (y - a i) hya_ge)
      by_contra hi_not
      dsimp only [target] at hbi_sol; simp only [hi_not, ↓reduceIte] at hbi_sol
      exact hα₀ (by
        have h := asEq_trans p (asEq_symm p hbi_sol) (show ASEq p (b * a i) 0 by unfold ASEq; simpa using hbai_wp)
        unfold ASEq at h; simpa using h)
    · intro hi_in
      -- Witness `y := a i + (a i)^2 / α₀`!
      let y : L := a i + (a i) ^ 2 / α₀
      have hdiff : y - a i = (a i) ^ 2 / α₀ := by dsimp only [y]; ring
      have hy_ne : y ≠ a i := fun heq => by
        have h0 : (a i) ^ 2 / α₀ = 0 := by rw [← hdiff, heq, sub_self]
        exact div_ne_zero (pow_ne_zero 2 (ha_ne i)) hα₀_ne h0
      have hquot : (a i) ^ 2 / (y - a i) = α₀ := by
        rw [hdiff]; field_simp [ha_ne i, hα₀_ne]
      have hya_ge : HasValGe v (y - a i) (2 * addVal v (a i)) := by
        rw [hdiff]; right
        rw [div_eq_mul_inv, addVal_mul v (pow_ne_zero 2 (ha_ne i)) (inv_ne_zero hα₀_ne),
          CoupledAS.addVal_pow v (ha_ne i) 2, CoupledAS.addVal_inv v hα₀_ne]
        push_cast; linarith
      have hbai_wp : InWP p (b * a i) := by
        dsimp only [target] at hbi_sol; simp only [hi_in, ↓reduceIte] at hbi_sol
        unfold ASEq at hbi_sol; simpa using hbi_sol
      have hby_wp : InWP p (b * y) := by
        have hrew : b * y = b * a i + b * (y - a i) := by ring
        rw [hrew]; exact inWP_add p hbai_wp (hbh_wp (y - a i) hya_ge)
      exact ⟨y, hy_ne, by rwa [hquot], hby_wp⟩

end Rat2AndPureRationalIP

end MVLean.Research.LaurentDecidability.W8PerfectRationalWn


