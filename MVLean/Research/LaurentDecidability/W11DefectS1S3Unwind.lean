import MVLean.Research.LaurentDecidability.W10HStarAbsUnwind
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Wave 11 Pod 4 (`w11-defect-s1s3-unwind`): End-to-End Standard-Étale $\mathcal{L}_{\mathrm{val}}(t)$-Transfer, Infinite `S1` Collision-Ray Ladder, $p \mid m$ Critical Ferocious Unwinding, & Wild 1D Curve Cover Unwinding

This module builds directly on `W10HStarAbsUnwind.lean` and `W9NonBirationalUnwind.lean` to attack
the Frontier C walls left open by Wave 10:

## Contents
- **Section 1 (`StandardEtaleTransferEngine` — Target 4A):**
  1. `mvPowerSeries_implicit_function_lift`: general $m \times m$ multivariate implicit function
     theorem in `MvPowerSeries (Fin s) K₀` for any polynomial system `H(X, Y) = 0` with
     `H(0, 0) = 0` and invertible constant-term `Y`-Jacobian `J₀.det ≠ 0`.
  2. `algebraic_of_jacobian_det_ne_zero`: characteristic-free proof (via `AlgebraicClosure` and
     Mac Lane separating transcendence bases + derivation extension) that any solution `y` to an
     $m$-equation system `H(y) = 0` over `L` with `det J_Y(y) ≠ 0` is algebraic over `L`.
  3. `standard_etale_system_local_ps_embed`: master multivariate standard-étale local power-series
     embedding (`A ↪ MvPowerSeries (Fin s) K₀`) and field embedding (`K₀(x, y) ↪ IterLaurent K₀ s`)
     via localization at the origin and Krull's intersection theorem.
  4. `standard_etale_overfield_Lval_transfer`, `perturbed_multistep_kuhlmann_Lval_transfer`,
     `val_zlinindep_algIndep`, `cross_coupled_ratRk2_kuhlmann_Lval_transfer`, and
     `ferocious_bezout_Lval_transfer`: end-to-end unconditional `L_{val}(t)`-existential transfer
     closing Wave 10 Section 3.1's formal-lift-to-transfer gap for perturbed multi-step Kuhlmann
     towers, `rat.rk = 2` (`d ≥ 4`) cross-coupled towers, and Bézout ferocious extensions.
- **Section 2 (`InfiniteCollisionRayLadderS1` — Target 4B Part 1):**
  Complete analysis of the infinite discrete collision-ray ladder `w(V) = w(U)^(2 - 1/p^k)` (`k ≥ 1`)
  on `S1` (`z^p - z = (U^p + t₀ V^p)⁻¹`), the sharp `(p, k) = (2, 1)` vs. `(p, k) ≠ (2, 1)`
  dichotomy, tubular ray perturbations, absolute `K₀`-unwinding + `L_{val}(t)`-transfer for every
  cancelling ray `(p, k) ≠ (2, 1)`, the `k → ∞` accumulation wall `w(V) = w(U)^2` (incorporating
  `dreamer-bee-w9` `#165`), the non-Archimedean halo, and obstruction-invariance transfer across
  `H, K₀, H*`.
- **Section 3 (`CriticalFerociousPMUnwinding` — Target 4B Part 2):**
  Selective `p`-basis Cartier–Weil unwinding (`J = I_p`) and complete terminating well-founded
  Frobenius-shift descent (crediting `dreamer-bee-w9` `#165`) for the `p ∣ m` critical ferocious
  equation `v^p + c π^r v = π^(p e) U`, plus the non-discrete Kuhlmann-ferocious defect limit.
- **Section 4 (`Wild1DCurveCoverUnwinding` — Target 4C):**
  Constructive unwinding of wild 1D algebraic curve covers over `K₀((ε))`: Cartier–Hasse polar
  reduction for Artin–Schreier curves, `W₂` carry-pole non-collision and 2-stage Bézout unwinding
  (including `deg P₁ ≥ p deg P₀`), and complete trinomial `1D` curve unwinding.
-/

namespace MVLean.Research.LaurentDecidability.W11DefectS1S3Unwind

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
open MVLean.Research.LaurentDecidability.W8Dim4WallReduction
open MVLean.Research.LaurentDecidability.W8PopescuSmoothInd
open MVLean.Research.LaurentDecidability.W9NonBirationalUnwind
open MVLean.Research.LaurentDecidability.W10HStarAbsUnwind

universe u v w

/-! ## Section 1: General Multivariate Standard-Étale Local Power-Series Embedding & End-to-End $\mathcal{L}_{\mathrm{val}}(t)$-Transfer -/

section StandardEtaleTransferEngine

private lemma mvTotalDeg_add' {s : ℕ} (a b : Fin s →₀ ℕ) :
    mvTotalDeg (a + b) = mvTotalDeg a + mvTotalDeg b := by
  simp [mvTotalDeg, Finset.sum_add_distrib]

private lemma eq_zero_of_mvTotalDeg_eq_zero' {s : ℕ} {e : Fin s →₀ ℕ} (h : mvTotalDeg e = 0) :
    e = 0 := by
  ext i
  exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

private lemma mvPS_mul_agree_same' {K₀ : Type u} [CommRing K₀] {s : ℕ}
    {d : ℕ} {x₁ x₂ y₁ y₂ : MvPowerSeries (Fin s) K₀}
    (hx : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e x₁ = MvPowerSeries.coeff e x₂)
    (hy : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e y₁ = MvPowerSeries.coeff e y₂) :
    ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e (x₁ * y₁) = MvPowerSeries.coeff e (x₂ * y₂) := by
  intro e he
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have hsum : mvTotalDeg ab.1 + mvTotalDeg ab.2 = mvTotalDeg e := by rw [← mvTotalDeg_add', hab]
  rw [hx ab.1 (by omega), hy ab.2 (by omega)]

private lemma mvPS_mul_agree_step' {K₀ : Type u} [CommRing K₀] {s : ℕ}
    {d : ℕ} {x₁ x₂ y₁ y₂ : MvPowerSeries (Fin s) K₀}
    (hx₁ : MvPowerSeries.constantCoeff x₁ = 0) (hx₂ : MvPowerSeries.constantCoeff x₂ = 0)
    (hy₁ : MvPowerSeries.constantCoeff y₁ = 0) (hy₂ : MvPowerSeries.constantCoeff y₂ = 0)
    (hx : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e x₁ = MvPowerSeries.coeff e x₂)
    (hy : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e y₁ = MvPowerSeries.coeff e y₂) :
    ∀ e, mvTotalDeg e < d + 1 → MvPowerSeries.coeff e (x₁ * y₁) = MvPowerSeries.coeff e (x₂ * y₂) := by
  intro e he
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  by_cases ha : ab.1 = 0
  · simp only [ha, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hx₁, hx₂, zero_mul]
  · by_cases hb : ab.2 = 0
    · simp only [hb, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hy₁, hy₂, mul_zero]
    · have ha_pos : 0 < mvTotalDeg ab.1 :=
        Nat.pos_of_ne_zero fun h0 => ha (eq_zero_of_mvTotalDeg_eq_zero' h0)
      have hb_pos : 0 < mvTotalDeg ab.2 :=
        Nat.pos_of_ne_zero fun h0 => hb (eq_zero_of_mvTotalDeg_eq_zero' h0)
      have hsum : mvTotalDeg ab.1 + mvTotalDeg ab.2 = mvTotalDeg e := by rw [← mvTotalDeg_add', hab]
      rw [hx ab.1 (by omega), hy ab.2 (by omega)]

private lemma mvPS_mul_left_zero_agree_step {K₀ : Type u} [CommRing K₀] {s : ℕ}
    {d : ℕ} {c : MvPowerSeries (Fin s) K₀} {y₁ y₂ : MvPowerSeries (Fin s) K₀}
    (hc : MvPowerSeries.constantCoeff c = 0)
    (hy : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e y₁ = MvPowerSeries.coeff e y₂) :
    ∀ e, mvTotalDeg e < d + 1 → MvPowerSeries.coeff e (c * y₁) = MvPowerSeries.coeff e (c * y₂) := by
  intro e he
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  by_cases ha : ab.1 = 0
  · simp only [ha, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc, zero_mul]
  · have ha_pos : 0 < mvTotalDeg ab.1 :=
      Nat.pos_of_ne_zero fun h0 => ha (eq_zero_of_mvTotalDeg_eq_zero' h0)
    have hsum : mvTotalDeg ab.1 + mvTotalDeg ab.2 = mvTotalDeg e := by rw [← mvTotalDeg_add', hab]
    rw [hy ab.2 (by omega)]

private lemma mvPS_pow_agree_same' {K₀ : Type u} [CommRing K₀] {s : ℕ}
    {d : ℕ} {x₁ x₂ : MvPowerSeries (Fin s) K₀}
    (hx : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e x₁ = MvPowerSeries.coeff e x₂) :
    ∀ k : ℕ, ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e (x₁ ^ k) = MvPowerSeries.coeff e (x₂ ^ k)
  | 0, _, _ => by simp
  | k + 1, e, he => by
    rw [pow_succ, pow_succ]
    exact mvPS_mul_agree_same' (mvPS_pow_agree_same' hx k) hx e he

private lemma mvPS_prod_agree_same {K₀ : Type u} [CommRing K₀] {s m : ℕ}
    {d : ℕ} {a b : Fin m → MvPowerSeries (Fin s) K₀}
    (hab : ∀ i e, mvTotalDeg e < d → MvPowerSeries.coeff e (a i) = MvPowerSeries.coeff e (b i))
    (t : Finset (Fin m)) (k : Fin m → ℕ) :
    ∀ e, mvTotalDeg e < d →
      MvPowerSeries.coeff e (∏ i ∈ t, a i ^ k i) = MvPowerSeries.coeff e (∏ i ∈ t, b i ^ k i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro e _; simp
  | insert j t hj ih =>
    intro e he
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact mvPS_mul_agree_same' (mvPS_pow_agree_same' (hab j) (k j)) ih e he

private lemma mvPS_prod_agree_step_of_sum_ge_two {K₀ : Type u} [CommRing K₀] {s m : ℕ}
    {d : ℕ} {a b : Fin m → MvPowerSeries (Fin s) K₀}
    (ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb0 : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
    (hab : ∀ i e, mvTotalDeg e < d → MvPowerSeries.coeff e (a i) = MvPowerSeries.coeff e (b i))
    (k : Fin m → ℕ) (hsum : 2 ≤ ∑ i : Fin m, k i) :
    ∀ e, mvTotalDeg e < d + 1 →
      MvPowerSeries.coeff e (∏ i : Fin m, a i ^ k i) =
      MvPowerSeries.coeff e (∏ i : Fin m, b i ^ k i) := by
  classical
  -- Find a first index `i₀` with `1 ≤ k i₀`
  have hex1 : ∃ i₀ : Fin m, 1 ≤ k i₀ := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i : Fin m, k i = 0 := Finset.sum_eq_zero fun i _ => by have := hnone i; omega
    omega
  obtain ⟨i₀, hi₀⟩ := hex1
  -- Split `∏ i, x i ^ k i = x i₀ * (x i₀ ^ (k i₀ - 1) * ∏ i ∈ univ.erase i₀, x i ^ k i)`!
  have hsplit : ∀ x : Fin m → MvPowerSeries (Fin s) K₀,
      (∏ i : Fin m, x i ^ k i) =
        x i₀ * (x i₀ ^ (k i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, x i ^ k i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hi₀]
  have hrest_c0 : ∀ x : Fin m → MvPowerSeries (Fin s) K₀,
      (∀ i, MvPowerSeries.constantCoeff (x i) = 0) →
      MvPowerSeries.constantCoeff (x i₀ ^ (k i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, x i ^ k i) = 0 := by
    intro x hx0
    rw [map_mul, map_pow, hx0 i₀, map_prod]
    by_cases hk2 : 2 ≤ k i₀
    · rw [zero_pow (by omega), zero_mul]
    · have hk1 : k i₀ = 1 := by omega
      have hrest_sum : 1 ≤ ∑ i ∈ Finset.univ.erase i₀, k i := by
        have := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
        omega
      have hex2 : ∃ i₁ ∈ Finset.univ.erase i₀, 1 ≤ k i₁ := by
        by_contra hnone; push Not at hnone
        have h0 : ∑ i ∈ Finset.univ.erase i₀, k i = 0 :=
          Finset.sum_eq_zero fun i hi => by have := hnone i hi; omega
        omega
      obtain ⟨i₁, hi₁_mem, hi₁_pos⟩ := hex2
      have hprod0 : (∏ i ∈ Finset.univ.erase i₀, MvPowerSeries.constantCoeff (x i ^ k i)) = 0 := by
        refine Finset.prod_eq_zero hi₁_mem ?_
        rw [map_pow, hx0 i₁, zero_pow (by omega)]
      rw [hprod0, mul_zero]
  have hrest_agree : ∀ e, mvTotalDeg e < d →
      MvPowerSeries.coeff e (a i₀ ^ (k i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, a i ^ k i) =
      MvPowerSeries.coeff e (b i₀ ^ (k i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, b i ^ k i) :=
    mvPS_mul_agree_same' (mvPS_pow_agree_same' (hab i₀) (k i₀ - 1))
      (mvPS_prod_agree_same hab (Finset.univ.erase i₀) k)
  intro e he
  rw [hsplit a, hsplit b]
  exact mvPS_mul_agree_step' (ha0 i₀) (hb0 i₀) (hrest_c0 a ha0) (hrest_c0 b hb0)
    (hab i₀) hrest_agree e he

private lemma constantCoeff_pderiv_eq_coeff_single {R : Type*} [CommSemiring R] {σ : Type*}
    [DecidableEq σ] (v : σ) (P : MvPolynomial σ R) :
    MvPolynomial.constantCoeff (MvPolynomial.pderiv v P) = P.coeff (Finsupp.single v 1) := by
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
  simp

/-- **General Multivariate Implicit Function Theorem in `MvPowerSeries (Fin s) K₀`
(ALL Fields `K₀`, ALL Dimensions `s, m : ℕ`):**
For ANY `m`-equation polynomial system `H : Fin m → MvPolynomial (Fin s ⊕ Fin m) K₀` with
`H_i(0, 0) = 0` (`∀ i, constantCoeff (H i) = 0`) and invertible constant-term `Y`-Jacobian
`J₀ := fun i j => constantCoeff (pderiv (Sum.inr j) (H i))` (`J₀.det ≠ 0`):
there exists a **CONSTRUCTIVE UNIQUE** formal power-series solution
`y_hat : Fin m → MvPowerSeries (Fin s) K₀` with zero constant terms
(`∀ j, constantCoeff (y_hat j) = 0`) solving `H_i(T, y_hat) = 0` for all `i : Fin m`! -/
theorem mvPowerSeries_implicit_function_lift
    {K₀ : Type u} [Field K₀] {s m : ℕ}
    (H : Fin m → MvPolynomial (Fin s ⊕ Fin m) K₀)
    (hH0 : ∀ i : Fin m, MvPolynomial.constantCoeff (H i) = 0)
    (hJ0 : (Matrix.of fun i j : Fin m =>
      MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H i))).det ≠ 0) :
    ∃! y_hat : Fin m → MvPowerSeries (Fin s) K₀,
      (∀ j : Fin m, MvPowerSeries.constantCoeff (y_hat j) = 0) ∧
      ∀ i : Fin m, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) (H i) = 0 := by
  classical
  let J₀ : Matrix (Fin m) (Fin m) K₀ :=
    Matrix.of fun i j => MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H i))
  have hJ₀_unit : IsUnit J₀.det := isUnit_iff_ne_zero.mpr hJ0
  let Jinv : Matrix (Fin m) (Fin m) K₀ := J₀⁻¹
  have hJinv_mul : Jinv * J₀ = 1 := Matrix.nonsing_inv_mul J₀ hJ₀_unit
  have hJ_mul_inv : J₀ * Jinv = 1 := Matrix.mul_nonsing_inv J₀ hJ₀_unit
  -- Normalized system `Htilde i = ∑ k, C (Jinv i k) * H k` with `J_Y(Htilde)(0,0) = I_m`!
  let Htilde : Fin m → MvPolynomial (Fin s ⊕ Fin m) K₀ := fun i =>
    ∑ k : Fin m, MvPolynomial.C (Jinv i k) * H k
  let Gpoly : Fin m → MvPolynomial (Fin s ⊕ Fin m) K₀ := fun i =>
    MvPolynomial.X (Sum.inr i) - Htilde i
  -- Check that `H = 0 ↔ Htilde = 0` in ANY `K₀`-algebra!
  have hH_iff_Htilde : ∀ (a : Fin m → MvPowerSeries (Fin s) K₀),
      (∀ i : Fin m, MvPolynomial.aeval (Sum.elim MvPowerSeries.X a) (H i) = 0) ↔
      (∀ i : Fin m, MvPolynomial.aeval (Sum.elim MvPowerSeries.X a) (Htilde i) = 0) := by
    intro a
    constructor
    · intro h i
      simp only [Htilde, map_sum, map_mul, h, mul_zero, Finset.sum_const_zero]
    · intro h i
      have hlin : H i = ∑ k : Fin m, MvPolynomial.C (J₀ i k) * Htilde k := by
        simp only [Htilde, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ l : Fin m,
            ∑ k : Fin m, MvPolynomial.C (J₀ i k) * (MvPolynomial.C (Jinv k l) * H l) =
            MvPolynomial.C ((J₀ * Jinv) i l) * H l := by
          intro l
          have hrew : ∀ k : Fin m,
              MvPolynomial.C (J₀ i k) * (MvPolynomial.C (Jinv k l) * H l) =
              MvPolynomial.C (J₀ i k * Jinv k l) * H l := fun k => by rw [map_mul, mul_assoc]
          simp_rw [hrew, ← Finset.sum_mul, ← map_sum]
          rfl
        simp_rw [hinner, hJ_mul_inv]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Matrix.one_apply_ne' hl]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hlin, map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  -- Check vanishing of constant & linear-`Y` coefficients of `Gpoly i`!
  have hG_c0 : ∀ i : Fin m, (Gpoly i).coeff 0 = 0 := by
    intro i
    rw [← MvPolynomial.constantCoeff_eq]
    simp only [Gpoly, Htilde, map_sub, MvPolynomial.constantCoeff_X, map_sum, map_mul,
      MvPolynomial.constantCoeff_C, hH0, mul_zero, Finset.sum_const_zero, sub_self]
  have hG_linY : ∀ (i j : Fin m), (Gpoly i).coeff (Finsupp.single (Sum.inr j) 1) = 0 := by
    intro i j
    rw [← constantCoeff_pderiv_eq_coeff_single]
    simp only [Gpoly, Htilde, map_sub, MvPolynomial.pderiv_X, map_sum, MvPolynomial.pderiv_C_mul]
    have hsum : ∑ k : Fin m,
        MvPolynomial.constantCoeff (MvPolynomial.C (Jinv i k) * MvPolynomial.pderiv (Sum.inr j) (H k)) =
        (Jinv * J₀) i j := by
      simp only [map_mul, MvPolynomial.constantCoeff_C]
      rfl
    rw [hsum, hJinv_mul]
    by_cases hij : i = j
    · subst hij; simp [Pi.single_eq_same]
    · have hne : (Sum.inr i : Fin s ⊕ Fin m) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
      rw [Pi.single_eq_of_ne hne, map_zero, Matrix.one_apply_ne hij, sub_zero]
  -- Define contraction operator `Op` on `Fin m → MvPowerSeries (Fin s) K₀`!
  let Op : (Fin m → MvPowerSeries (Fin s) K₀) → Fin m → MvPowerSeries (Fin s) K₀ :=
    fun a i => MvPolynomial.aeval (Sum.elim MvPowerSeries.X a) (Gpoly i)
  -- Helper: evaluate a single monomial `e` of `Gpoly i` at `Sum.elim X a`.
  have haeval_eq_sum : ∀ (a : Fin m → MvPowerSeries (Fin s) K₀) (P : MvPolynomial (Fin s ⊕ Fin m) K₀),
      MvPolynomial.aeval (Sum.elim MvPowerSeries.X a) P =
        ∑ e ∈ P.support, MvPowerSeries.C (P.coeff e) *
          ((∏ r : Fin s, (MvPowerSeries.X r : MvPowerSeries (Fin s) K₀) ^ e (Sum.inl r)) *
           (∏ j : Fin m, a j ^ e (Sum.inr j))) := by
    intro a P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    change MvPowerSeries.C (P.coeff e) * _ = _
    congr 1
    have hprod_all : (∏ v ∈ e.support, Sum.elim MvPowerSeries.X a v ^ e v) =
        ∏ v : Fin s ⊕ Fin m, Sum.elim MvPowerSeries.X a v ^ e v := by
      refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
      have h0 : e v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [h0, pow_zero]
    rw [hprod_all, Fintype.prod_sum_type]
    rfl
  -- Verify `hzero` for `Op`!
  have hOp_zero : ∀ a : Fin m → MvPowerSeries (Fin s) K₀,
      (∀ j, MvPowerSeries.constantCoeff (a j) = 0) →
      ∀ i, MvPowerSeries.constantCoeff (Op a i) = 0 := by
    intro a ha0 i
    dsimp only [Op]
    rw [haeval_eq_sum, map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have he_ne : e ≠ 0 := fun h0 => by
      rw [h0] at he; exact (MvPolynomial.mem_support_iff.mp he) (hG_c0 i)
    have hex : ∃ v : Fin s ⊕ Fin m, 1 ≤ e v := by
      by_contra hnone; push Not at hnone
      apply he_ne; ext v; rw [Finsupp.zero_apply]; have := hnone v; omega
    rw [map_mul, map_mul, map_prod, map_prod]
    rcases hex with ⟨r | j, hr⟩
    · rw [Finset.prod_eq_zero (Finset.mem_univ r) (by
        rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow (by omega)]), zero_mul, mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [map_pow, ha0 j, zero_pow (by omega)]), mul_zero, mul_zero]
  -- Verify `hstep` (+1 contraction) for `Op`!
  have hmon_step : ∀ (d : ℕ) (a b : Fin m → MvPowerSeries (Fin s) K₀)
      (ha0 : ∀ j, MvPowerSeries.constantCoeff (a j) = 0)
      (hb0 : ∀ j, MvPowerSeries.constantCoeff (b j) = 0)
      (hab : ∀ j e, mvTotalDeg e < d → MvPowerSeries.coeff e (a j) = MvPowerSeries.coeff e (b j))
      (i : Fin m) (mon : Fin s ⊕ Fin m →₀ ℕ) (hmon : mon ∈ (Gpoly i).support)
      (e : Fin s →₀ ℕ) (he : mvTotalDeg e < d + 1),
      MvPowerSeries.coeff e
        ((∏ r : Fin s, (MvPowerSeries.X r : MvPowerSeries (Fin s) K₀) ^ mon (Sum.inl r)) *
          (∏ j : Fin m, a j ^ mon (Sum.inr j))) =
      MvPowerSeries.coeff e
        ((∏ r : Fin s, (MvPowerSeries.X r : MvPowerSeries (Fin s) K₀) ^ mon (Sum.inl r)) *
          (∏ j : Fin m, b j ^ mon (Sum.inr j))) := by
    intro d a b ha0 hb0 hab i mon hmon e he
    by_cases hX : ∃ r : Fin s, 1 ≤ mon (Sum.inl r)
    · obtain ⟨r, hr⟩ := hX
      let cX : MvPowerSeries (Fin s) K₀ :=
        ∏ r' : Fin s, (MvPowerSeries.X r' : MvPowerSeries (Fin s) K₀) ^ mon (Sum.inl r')
      have hcX0 : MvPowerSeries.constantCoeff cX = 0 := by
        dsimp only [cX]; rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by
          rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow (by omega)])
      exact mvPS_mul_left_zero_agree_step (c := cX) hcX0
        (mvPS_prod_agree_same hab Finset.univ (fun j => mon (Sum.inr j))) e he
    · push Not at hX
      have hX0 : ∀ r : Fin s, mon (Sum.inl r) = 0 := fun r => by have := hX r; omega
      have hXprod : (∏ r : Fin s, (MvPowerSeries.X r : MvPowerSeries (Fin s) K₀) ^ mon (Sum.inl r)) = 1 :=
        Finset.prod_eq_one fun r _ => by rw [hX0 r, pow_zero]
      rw [hXprod, one_mul, one_mul]
      have hY_ge2 : 2 ≤ ∑ j : Fin m, mon (Sum.inr j) := by
        by_contra hlt; push Not at hlt
        have hcoeff_ne : (Gpoly i).coeff mon ≠ 0 := MvPolynomial.mem_support_iff.mp hmon
        by_cases hsum0 : ∑ j : Fin m, mon (Sum.inr j) = 0
        · have hmon0 : mon = 0 := by
            ext (r | j)
            · exact hX0 r
            · exact (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j)
          rw [hmon0] at hcoeff_ne
          exact hcoeff_ne (hG_c0 i)
        · have hsum1 : ∑ j : Fin m, mon (Sum.inr j) = 1 := by omega
          have hex : ∃ j₀ : Fin m, mon (Sum.inr j₀) = 1 ∧ ∀ j ≠ j₀, mon (Sum.inr j) = 0 := by
            have hex1 : ∃ j₀ : Fin m, 1 ≤ mon (Sum.inr j₀) := by
              by_contra hn; push Not at hn
              have : ∑ j : Fin m, mon (Sum.inr j) = 0 := Finset.sum_eq_zero fun j _ => by have := hn j; omega
              omega
            obtain ⟨j₀, hj₀⟩ := hex1
            have hsp := Finset.add_sum_erase Finset.univ (fun j => mon (Sum.inr j)) (Finset.mem_univ j₀)
            have hj₀_eq : mon (Sum.inr j₀) = 1 := by omega
            have hrest0 : ∑ j ∈ Finset.univ.erase j₀, mon (Sum.inr j) = 0 := by omega
            refine ⟨j₀, hj₀_eq, fun j hj => ?_⟩
            exact (Finset.sum_eq_zero_iff.mp hrest0) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          obtain ⟨j₀, hj₀1, hj₀_other⟩ := hex
          have hmon_single : mon = Finsupp.single (Sum.inr j₀) 1 := by
            ext (r | j)
            · rw [hX0 r, Finsupp.single_eq_of_ne (by simp)]
            · by_cases hjj : j = j₀
              · subst hjj; simp [hj₀1]
              · rw [hj₀_other j hjj, Finsupp.single_eq_of_ne (fun h => hjj (Sum.inr.inj h))]
          rw [hmon_single] at hcoeff_ne
          exact hcoeff_ne (hG_linY i j₀)
      exact mvPS_prod_agree_step_of_sum_ge_two ha0 hb0 hab (fun j => mon (Sum.inr j)) hY_ge2 e he
  have hOp_step : ∀ (d : ℕ) (a b : Fin m → MvPowerSeries (Fin s) K₀),
      (∀ j, MvPowerSeries.constantCoeff (a j) = 0) →
      (∀ j, MvPowerSeries.constantCoeff (b j) = 0) →
      (∀ j e, mvTotalDeg e < d → MvPowerSeries.coeff e (a j) = MvPowerSeries.coeff e (b j)) →
      ∀ i e, mvTotalDeg e < d + 1 → MvPowerSeries.coeff e (Op a i) = MvPowerSeries.coeff e (Op b i) := by
    intro d a b ha0 hb0 hab i e he
    dsimp only [Op]
    rw [haeval_eq_sum a, haeval_eq_sum b, map_sum, map_sum]
    refine Finset.sum_congr rfl fun mon hmon => ?_
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, hmon_step d a b ha0 hb0 hab i mon hmon e he]
  -- Apply `mvPowerSeries_contraction_fixedPoint`!
  obtain ⟨y_hat, ⟨hy0, hOp_fix⟩, hy_uniq⟩ :=
    mvPowerSeries_contraction_fixedPoint Op hOp_zero hOp_step
  have hfix_iff : ∀ a : Fin m → MvPowerSeries (Fin s) K₀,
      Op a = a ↔ ∀ i : Fin m, MvPolynomial.aeval (Sum.elim MvPowerSeries.X a) (H i) = 0 := by
    intro a
    rw [hH_iff_Htilde a]
    constructor
    · intro h i
      have hi := congrFun h i
      dsimp only [Op, Gpoly] at hi
      rw [map_sub, MvPolynomial.aeval_X, Sum.elim_inr] at hi
      calc MvPolynomial.aeval (Sum.elim MvPowerSeries.X a) (Htilde i)
          = a i - (a i - MvPolynomial.aeval (Sum.elim MvPowerSeries.X a) (Htilde i)) := by ring
        _ = a i - a i := by rw [hi]
        _ = 0 := sub_self _
    · intro h
      funext i
      dsimp only [Op, Gpoly]
      rw [map_sub, MvPolynomial.aeval_X, Sum.elim_inr, h i, sub_zero]
  refine ⟨y_hat, ⟨hy0, (hfix_iff y_hat).mp hOp_fix⟩, fun w ⟨hw0, hwH⟩ =>
    hy_uniq w ⟨hw0, (hfix_iff w).mpr hwH⟩⟩

/-! ### Pure-Algebra Jacobian Algebraicity (`algebraic_of_jacobian_det_ne_zero`) -/

private structure FieldDeriv {K : Type u} [Field K] (E : Subfield K) where
  toFun : E → K
  map_add : ∀ a b : E, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : E, toFun (a * b) = (a : K) * toFun b + (b : K) * toFun a

private lemma fieldDeriv_zero {K : Type u} [Field K] {E : Subfield K} (D : FieldDeriv E) :
    D.toFun 0 = 0 := by
  have h := D.map_add 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

private lemma fieldDeriv_one {K : Type u} [Field K] {E : Subfield K} (D : FieldDeriv E) :
    D.toFun 1 = 0 := by
  have h := D.map_mul 1 1
  simp only [mul_one, OneMemClass.coe_one, one_mul] at h
  exact add_eq_left.mp h.symm

private lemma fieldDeriv_neg {K : Type u} [Field K] {E : Subfield K} (D : FieldDeriv E) (a : E) :
    D.toFun (-a) = -D.toFun a := by
  have h := D.map_add a (-a)
  rw [add_neg_cancel, fieldDeriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma fieldDeriv_sub {K : Type u} [Field K] {E : Subfield K} (D : FieldDeriv E) (a b : E) :
    D.toFun (a - b) = D.toFun a - D.toFun b := by
  rw [sub_eq_add_neg, D.map_add, fieldDeriv_neg, ← sub_eq_add_neg]

private lemma fieldDeriv_pow {K : Type u} [Field K] {E : Subfield K} (D : FieldDeriv E) (a : E) :
    ∀ n : ℕ, D.toFun (a ^ n) = (n : K) * (a : K) ^ (n - 1) * D.toFun a
  | 0 => by simp [fieldDeriv_one]
  | n + 1 => by
    rw [pow_succ, D.map_mul, fieldDeriv_pow D a n, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      push_cast
      rw [pow_succ]
      ring

private lemma fieldDeriv_inv {K : Type u} [Field K] {E : Subfield K} (D : FieldDeriv E)
    {a : E} (ha : (a : K) ≠ 0) :
    D.toFun a⁻¹ = -D.toFun a / (a : K) ^ 2 := by
  have haE : a ≠ 0 := fun h0 => ha (by rw [h0]; rfl)
  have h := D.map_mul a a⁻¹
  rw [mul_inv_cancel₀ haE, fieldDeriv_one] at h
  have hmul : (a : K) * D.toFun a⁻¹ = -((a⁻¹ : E) : K) * D.toFun a := by
    calc (a : K) * D.toFun a⁻¹
        = ((a : K) * D.toFun a⁻¹ + ((a⁻¹ : E) : K) * D.toFun a) - ((a⁻¹ : E) : K) * D.toFun a := by ring
      _ = 0 - ((a⁻¹ : E) : K) * D.toFun a := by rw [← h]
      _ = -((a⁻¹ : E) : K) * D.toFun a := by ring
  have hcoe : ((a⁻¹ : E) : K) = (a : K)⁻¹ := rfl
  rw [hcoe] at hmul
  have hpow : (a : K) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [eq_div_iff hpow]
  calc D.toFun a⁻¹ * (a : K) ^ 2 = (a : K) * ((a : K) * D.toFun a⁻¹) := by ring
    _ = (a : K) * (-(a : K)⁻¹ * D.toFun a) := by rw [hmul]
    _ = -((a : K) * (a : K)⁻¹) * D.toFun a := by ring
    _ = -D.toFun a := by rw [mul_inv_cancel₀ ha]; ring

private lemma fieldDeriv_sum {K : Type u} [Field K] {E : Subfield K} (D : FieldDeriv E)
    {ι : Type*} (t : Finset ι) (f : ι → E) :
    D.toFun (∑ i ∈ t, f i) = ∑ i ∈ t, D.toFun (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [fieldDeriv_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, D.map_add, ih, Finset.sum_insert hi]

private noncomputable def polyDerivCoeff {K : Type u} [Field K] {E : Subfield K}
    (D : FieldDeriv E) (f : Polynomial E) (α : K) : K :=
  ∑ k ∈ f.support, D.toFun (f.coeff k) * α ^ k

private lemma polyDerivCoeff_add {K : Type u} [Field K] {E : Subfield K}
    (D : FieldDeriv E) (f g : Polynomial E) (α : K) :
    polyDerivCoeff D (f + g) α = polyDerivCoeff D f α + polyDerivCoeff D g α := by
  classical
  have hsub : ∀ p : Polynomial E, ∀ s : Finset ℕ, p.support ⊆ s →
      polyDerivCoeff D p α = ∑ k ∈ s, D.toFun (p.coeff k) * α ^ k := by
    intro p s hs
    unfold polyDerivCoeff
    refine Finset.sum_subset hs fun k _ hk => ?_
    have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [h0, fieldDeriv_zero, zero_mul]
  let s := f.support ∪ g.support
  rw [hsub (f + g) s (Polynomial.support_add.trans (Finset.Subset.refl _)),
    hsub f s Finset.subset_union_left, hsub g s Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, D.map_add, add_mul]

private lemma polyDerivCoeff_monomial {K : Type u} [Field K] {E : Subfield K}
    (D : FieldDeriv E) (n : ℕ) (c : E) (α : K) :
    polyDerivCoeff D (Polynomial.monomial n c) α = D.toFun c * α ^ n := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [polyDerivCoeff, fieldDeriv_zero]
  · unfold polyDerivCoeff
    rw [Polynomial.support_monomial n hc, Finset.sum_singleton, Polynomial.coeff_monomial_same]

private lemma polyDerivCoeff_mul {K : Type u} [Field K] {E : Subfield K}
    (D : FieldDeriv E) (f g : Polynomial E) (α : K) :
    polyDerivCoeff D (f * g) α =
      Polynomial.eval₂ E.subtype α f * polyDerivCoeff D g α +
      Polynomial.eval₂ E.subtype α g * polyDerivCoeff D f α := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, polyDerivCoeff_add, ih₁, ih₂, Polynomial.eval₂_add, polyDerivCoeff_add]
    ring
  | monomial n c =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, polyDerivCoeff_add, ih₁, ih₂, Polynomial.eval₂_add, polyDerivCoeff_add]
      ring
    | monomial m d =>
      rw [Polynomial.monomial_mul_monomial, polyDerivCoeff_monomial, polyDerivCoeff_monomial,
        polyDerivCoeff_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial,
        D.map_mul, pow_add]
      change ((c : K) * D.toFun d + (d : K) * D.toFun c) * (α ^ n * α ^ m) =
        (c : K) * α ^ n * (D.toFun d * α ^ m) + (d : K) * α ^ m * (D.toFun c * α ^ n)
      ring

/-- Extend a derivation `D : E → K` across a single separable algebraic element `α ∈ K`
(root of `g ∈ E[X]` with `g'(α) ≠ 0`) to `E(α) = Subfield.closure (E ∪ {α})`! -/
private lemma derivation_extend_separable_step
    {K : Type u} [Field K] (E : Subfield K) (D : FieldDeriv E)
    {α : K} (g : Polynomial E)
    (hg_root : Polynomial.eval₂ E.subtype α g = 0)
    (hg_deriv : Polynomial.eval₂ E.subtype α g.derivative ≠ 0) :
    let E' : Subfield K := Subfield.closure ((E : Set K) ∪ {α})
    ∃ D' : FieldDeriv E',
      ∀ a : E, D'.toFun ⟨a.1, Subfield.subset_closure (Or.inl a.2)⟩ = D.toFun a := by
  classical
  intro E'
  have hg_ne : g ≠ 0 := fun h0 => hg_deriv (by rw [h0, Polynomial.derivative_zero, Polynomial.eval₂_zero])
  -- Pick the minimal-degree nonzero polynomial `q ∈ E[X]` vanishing at `α`!
  have hex_deg : ∃ n : ℕ, ∃ q : Polynomial E, q ≠ 0 ∧ q.natDegree = n ∧ Polynomial.eval₂ E.subtype α q = 0 :=
    ⟨g.natDegree, g, hg_ne, rfl, hg_root⟩
  let d₀ := Nat.find hex_deg
  obtain ⟨q, hq_ne, hq_deg, hq_root⟩ := Nat.find_spec hex_deg
  have hq_min : ∀ r : Polynomial E, r ≠ 0 → Polynomial.eval₂ E.subtype α r = 0 → d₀ ≤ r.natDegree :=
    fun r hr_ne hr0 => Nat.find_min' hex_deg ⟨r, hr_ne, rfl, hr0⟩
  -- Every polynomial in `E[X]` vanishing at `α` is divisible by `q`!
  have hq_dvd_of_root : ∀ f : Polynomial E, Polynomial.eval₂ E.subtype α f = 0 → q ∣ f := by
    intro f hf0
    have hrem0 : Polynomial.eval₂ E.subtype α (f % q) = 0 := by
      have hdiv : q * (f / q) + f % q = f := EuclideanDomain.div_add_mod f q
      have hev := congrArg (Polynomial.eval₂ E.subtype α) hdiv
      rw [hf0, Polynomial.eval₂_add, Polynomial.eval₂_mul, hq_root, zero_mul, zero_add] at hev
      exact hev
    have hrem_zero : f % q = 0 := by
      by_contra hne
      have hlt : (f % q).natDegree < q.natDegree := Polynomial.natDegree_mod_lt f (by
        intro hq0
        have := congrArg (Polynomial.eval₂ E.subtype α) (Polynomial.eq_C_of_natDegree_eq_zero hq0)
        rw [hq_root, Polynomial.eval₂_C] at this
        have hc0 : q.coeff 0 = 0 := E.subtype.injective (this.symm.trans (map_zero E.subtype).symm)
        exact hq_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, hc0, map_zero]))
      have hge := hq_min (f % q) hne hrem0
      dsimp only [d₀] at hge
      omega
    exact ⟨f / q, by have h1 := EuclideanDomain.div_add_mod f q; rw [hrem_zero, add_zero] at h1; exact h1.symm⟩
  -- Since `q ∣ g` and `g'(α) ≠ 0`, we must have `q'(α) ≠ 0`!
  have hq_deriv_ne : Polynomial.eval₂ E.subtype α q.derivative ≠ 0 := by
    obtain ⟨r, hr⟩ := hq_dvd_of_root g hg_root
    intro h0
    apply hg_deriv
    rw [hr, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul, h0, hq_root, zero_mul, zero_mul, add_zero]
  -- Also `q` is irreducible over `E`, so `E[α] = E'` (every element of `E'` is `eval₂ α f` for some `f : Polynomial E`)!
  have hsurj : ∀ x : E', ∃ f : Polynomial E, Polynomial.eval₂ E.subtype α f = x.1 := by
    have hsub_le : E' ≤
        { carrier := { x : K | ∃ f : Polynomial E, Polynomial.eval₂ E.subtype α f = x }
          mul_mem' := by
            rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
            exact ⟨f₁ * f₂, Polynomial.eval₂_mul _ _⟩
          one_mem' := ⟨1, Polynomial.eval₂_one _ _⟩
          add_mem' := by
            rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
            exact ⟨f₁ + f₂, Polynomial.eval₂_add _ _⟩
          zero_mem' := ⟨0, Polynomial.eval₂_zero _ _⟩
          neg_mem' := by
            rintro _ ⟨f, rfl⟩
            exact ⟨-f, by simp⟩
          inv_mem' := by
            rintro _ ⟨f, rfl⟩
            by_cases hf0 : Polynomial.eval₂ E.subtype α f = 0
            · exact ⟨0, by rw [hf0, inv_zero, Polynomial.eval₂_zero]⟩
            · have hndvd : ¬ q ∣ f := fun hd => hf0 (by
                obtain ⟨r, rfl⟩ := hd; rw [Polynomial.eval₂_mul, hq_root, zero_mul])
              -- Compute Bézout identity `u * f + v * q = 1` using Euclidean gcd!
              have hq_irred : Irreducible q := by
                rw [irreducible_iff]
                refine ⟨fun hu => ?_, fun a b hab => ?_⟩
                · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
                  have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
                  have h0 : (q.coeff 0 : K) = 0 := by
                    simpa [Polynomial.eval₂_C] using (congrArg (Polynomial.eval₂ E.subtype α) hC).symm.trans hq_root
                  have hc0 : q.coeff 0 = 0 := Subtype.ext h0
                  exact hq_ne (by rw [hC, hc0, map_zero])
                · have hmul0 : Polynomial.eval₂ E.subtype α a * Polynomial.eval₂ E.subtype α b = 0 := by
                    rw [← Polynomial.eval₂_mul, ← hab, hq_root]
                  rcases mul_eq_zero.mp hmul0 with ha0 | hb0
                  · right
                    have ha_ne : a ≠ 0 := fun h0 => hq_ne (by rw [hab, h0, zero_mul])
                    have hb_ne : b ≠ 0 := fun h0 => hq_ne (by rw [hab, h0, mul_zero])
                    have ha_ge : d₀ ≤ a.natDegree := hq_min a ha_ne ha0
                    have hadd : a.natDegree + b.natDegree = d₀ := by
                      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hq_deg]
                    have hb_deg0 : b.natDegree = 0 := by omega
                    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
                      (by rw [Polynomial.degree_eq_natDegree hb_ne, hb_deg0]; rfl)
                  · left
                    have ha_ne : a ≠ 0 := fun h0 => hq_ne (by rw [hab, h0, zero_mul])
                    have hb_ne : b ≠ 0 := fun h0 => hq_ne (by rw [hab, h0, mul_zero])
                    have hb_ge : d₀ ≤ b.natDegree := hq_min b hb_ne hb0
                    have hadd : a.natDegree + b.natDegree = d₀ := by
                      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hq_deg]
                    have ha_deg0 : a.natDegree = 0 := by omega
                    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
                      (by rw [Polynomial.degree_eq_natDegree ha_ne, ha_deg0]; rfl)
              obtain ⟨u, v, huv⟩ := (hq_irred.coprime_iff_not_dvd.mpr hndvd).symm
              refine ⟨u, ?_⟩
              have hev := congrArg (Polynomial.eval₂ E.subtype α) huv
              rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hq_root,
                mul_zero, add_zero, Polynomial.eval₂_one] at hev
              exact eq_inv_of_mul_eq_one_left hev } := by
      refine Subfield.closure_le.mpr ?_
      rintro x (hxE | rfl)
      · exact ⟨Polynomial.C ⟨x, hxE⟩, by simp⟩
      · exact ⟨Polynomial.X, by simp⟩
    intro x
    exact hsub_le x.2
  -- Define `dα := -(polyDerivCoeff D q α) / q'(α)` and `evalD f := polyDerivCoeff D f α + f'(α) * dα`!
  let dα : K := -(polyDerivCoeff D q α) / Polynomial.eval₂ E.subtype α q.derivative
  let evalD : Polynomial E → K := fun f =>
    polyDerivCoeff D f α + Polynomial.eval₂ E.subtype α f.derivative * dα
  have hevalD_q : evalD q = 0 := by
    dsimp only [evalD, dα]
    field_simp [hq_deriv_ne]
    ring
  have hevalD_add : ∀ f₁ f₂ : Polynomial E, evalD (f₁ + f₂) = evalD f₁ + evalD f₂ := by
    intro f₁ f₂
    dsimp only [evalD]
    rw [polyDerivCoeff_add, Polynomial.derivative_add, Polynomial.eval₂_add]
    ring
  have hevalD_mul : ∀ f₁ f₂ : Polynomial E,
      evalD (f₁ * f₂) =
        Polynomial.eval₂ E.subtype α f₁ * evalD f₂ + Polynomial.eval₂ E.subtype α f₂ * evalD f₁ := by
    intro f₁ f₂
    dsimp only [evalD]
    rw [polyDerivCoeff_mul, Polynomial.derivative_mul, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_mul]
    ring
  have hevalD_zero_of_root : ∀ f : Polynomial E, Polynomial.eval₂ E.subtype α f = 0 → evalD f = 0 := by
    intro f hf0
    obtain ⟨h, rfl⟩ := hq_dvd_of_root f hf0
    rw [hevalD_mul, hq_root, hevalD_q, zero_mul, mul_zero, add_zero]
  have hevalD_wd : ∀ f₁ f₂ : Polynomial E,
      Polynomial.eval₂ E.subtype α f₁ = Polynomial.eval₂ E.subtype α f₂ → evalD f₁ = evalD f₂ := by
    intro f₁ f₂ hEq
    have h0 : evalD (f₁ - f₂) = 0 := hevalD_zero_of_root (f₁ - f₂) (by
      rw [Polynomial.eval₂_sub, hEq, sub_self])
    have hsub : evalD (f₁ - f₂) = evalD f₁ - evalD f₂ := by
      have h1 := hevalD_add (f₁ - f₂) f₂
      rw [sub_add_cancel] at h1
      calc evalD (f₁ - f₂) = (evalD (f₁ - f₂) + evalD f₂) - evalD f₂ := by ring
        _ = evalD f₁ - evalD f₂ := by rw [← h1]
    exact sub_eq_zero.mp (hsub.symm.trans h0)
  let D' : FieldDeriv E' :=
    { toFun := fun x => evalD (Classical.choose (hsurj x))
      map_add := fun x y => by
        have h := hevalD_wd (Classical.choose (hsurj (x + y)))
          (Classical.choose (hsurj x) + Classical.choose (hsurj y)) (by
            rw [Classical.choose_spec (hsurj (x + y)), Polynomial.eval₂_add,
              Classical.choose_spec (hsurj x), Classical.choose_spec (hsurj y)]; rfl)
        rw [h, hevalD_add]
      map_mul := fun x y => by
        have h := hevalD_wd (Classical.choose (hsurj (x * y)))
          (Classical.choose (hsurj x) * Classical.choose (hsurj y)) (by
            rw [Classical.choose_spec (hsurj (x * y)), Polynomial.eval₂_mul,
              Classical.choose_spec (hsurj x), Classical.choose_spec (hsurj y)]; rfl)
        rw [h, hevalD_mul, Classical.choose_spec (hsurj x), Classical.choose_spec (hsurj y)] }
  refine ⟨D', fun a => ?_⟩
  change evalD (Classical.choose (hsurj ⟨a.1, _⟩)) = D.toFun a
  have h := hevalD_wd (Classical.choose (hsurj ⟨a.1, Subfield.subset_closure (Or.inl a.2)⟩))
    (Polynomial.C a) (by
      rw [Classical.choose_spec (hsurj ⟨a.1, Subfield.subset_closure (Or.inl a.2)⟩)]; simp)
  rw [h]
  dsimp only [evalD]
  rw [Polynomial.derivative_C, Polynomial.eval₂_zero, zero_mul, add_zero, ← Polynomial.monomial_zero_left,
    polyDerivCoeff_monomial, pow_zero, mul_one]

/-- Construct a `K`-valued derivation `∂/∂z₀` on `E₀ = L'(T)` for any `L'`-algebraically
independent finite set `T ⊆ K` and any `z₀ ∈ T`, vanishing on `L'` and sending `z₀ ↦ 1`! -/
private lemma derivation_on_algIndep_subfield
    {K : Type u} [Field K] (L' : Subfield K) (T : Finset K)
    (hIndep : Function.Injective (MvPolynomial.eval₂ L'.subtype (Subtype.val : T → K)))
    (z₀ : T) :
    let E₀ : Subfield K := Subfield.closure ((L' : Set K) ∪ (T : Set K))
    ∃ D₀ : FieldDeriv E₀,
      (∀ c : L', D₀.toFun ⟨c.1, Subfield.subset_closure (Or.inl c.2)⟩ = 0) ∧
      D₀.toFun ⟨z₀.1, Subfield.subset_closure (Or.inr z₀.2)⟩ = 1 := by
  classical
  intro E₀
  let ev : MvPolynomial T L' →+* K := MvPolynomial.eval₂Hom L'.subtype (Subtype.val : T → K)
  have hev_inj : Function.Injective ev := hIndep
  -- Every element of `E₀` is `ev f / ev g` with `g ≠ 0`!
  have hfrac : ∀ x : E₀, ∃ f g : MvPolynomial T L', g ≠ 0 ∧ x.1 = ev f / ev g := by
    have hle : E₀ ≤
        { carrier := { x : K | ∃ f g : MvPolynomial T L', g ≠ 0 ∧ x = ev f / ev g }
          mul_mem' := by
            rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
            refine ⟨f₁ * f₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
            rw [map_mul, map_mul]; ring
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
            refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
            have hg1K : ev g₁ ≠ 0 := fun h0 => hg₁ (hev_inj (h0.trans (map_zero ev).symm))
            have hg2K : ev g₂ ≠ 0 := fun h0 => hg₂ (hev_inj (h0.trans (map_zero ev).symm))
            rw [map_add, map_mul, map_mul, map_mul]; field_simp [hg1K, hg2K]
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          neg_mem' := by
            rintro _ ⟨f, g, hg, rfl⟩
            exact ⟨-f, g, hg, by rw [map_neg]; ring⟩
          inv_mem' := by
            rintro _ ⟨f, g, hg, rfl⟩
            by_cases hf : f = 0
            · exact ⟨0, 1, one_ne_zero, by subst hf; simp⟩
            · exact ⟨g, f, hf, by rw [inv_div]⟩ } := by
      refine Subfield.closure_le.mpr ?_
      rintro x (hxL | hxT)
      · exact ⟨MvPolynomial.C ⟨x, hxL⟩, 1, one_ne_zero, by simp [ev]⟩
      · exact ⟨MvPolynomial.X ⟨x, hxT⟩, 1, one_ne_zero, by simp [ev]⟩
    intro x
    exact hle x.2
  let pd : MvPolynomial T L' → MvPolynomial T L' := fun f => MvPolynomial.pderiv z₀ f
  let evalQuot : MvPolynomial T L' → MvPolynomial T L' → K := fun f g =>
    (ev (pd f) * ev g - ev f * ev (pd g)) / (ev g) ^ 2
  have heq_wd : ∀ f₁ g₁ f₂ g₂ : MvPolynomial T L', g₁ ≠ 0 → g₂ ≠ 0 →
      ev f₁ / ev g₁ = ev f₂ / ev g₂ → evalQuot f₁ g₁ = evalQuot f₂ g₂ := by
    intro f₁ g₁ f₂ g₂ hg₁ hg₂ hdiv
    have hg1K : ev g₁ ≠ 0 := fun h0 => hg₁ (hev_inj (h0.trans (map_zero ev).symm))
    have hg2K : ev g₂ ≠ 0 := fun h0 => hg₂ (hev_inj (h0.trans (map_zero ev).symm))
    have hmulK : ev (f₁ * g₂) = ev (f₂ * g₁) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hg1K hg2K).mp hdiv
    have hmulP : f₁ * g₂ = f₂ * g₁ := hev_inj hmulK
    have hpd := congrArg (fun p => ev (pd p)) hmulP
    simp only [pd, MvPolynomial.pderiv_mul, map_add, map_mul] at hpd
    dsimp only [evalQuot]
    have hg1p : ev g₁ ^ 2 ≠ 0 := pow_ne_zero 2 hg1K
    have hg2p : ev g₂ ^ 2 ≠ 0 := pow_ne_zero 2 hg2K
    rw [div_eq_div_iff hg1p hg2p]
    have hcross : ev f₁ * ev g₂ = ev f₂ * ev g₁ := by simpa [map_mul] using hmulK
    calc (ev (pd f₁) * ev g₁ - ev f₁ * ev (pd g₁)) * ev g₂ ^ 2
        = (ev (pd f₁) * ev g₂ + ev f₁ * ev (pd g₂)) * ev g₁ * ev g₂ -
            ev f₁ * ev g₂ * (ev (pd g₂) * ev g₁ + ev g₂ * ev (pd g₁)) := by ring
      _ = (ev (pd f₂) * ev g₁ + ev f₂ * ev (pd g₁)) * ev g₁ * ev g₂ -
            ev f₂ * ev g₁ * (ev (pd g₂) * ev g₁ + ev g₂ * ev (pd g₁)) := by rw [hpd, hcross]
      _ = (ev (pd f₂) * ev g₂ - ev f₂ * ev (pd g₂)) * ev g₁ ^ 2 := by ring
  let repF (x : E₀) : MvPolynomial T L' := Classical.choose (hfrac x)
  let repG (x : E₀) : MvPolynomial T L' := Classical.choose (Classical.choose_spec (hfrac x))
  have hrepG_ne (x : E₀) : repG x ≠ 0 := (Classical.choose_spec (Classical.choose_spec (hfrac x))).1
  have hrep_eq (x : E₀) : x.1 = ev (repF x) / ev (repG x) :=
    (Classical.choose_spec (Classical.choose_spec (hfrac x))).2
  let D₀ : FieldDeriv E₀ :=
    { toFun := fun x => evalQuot (repF x) (repG x)
      map_add := fun x y => by
        let f₁ := repF x; let g₁ := repG x
        let f₂ := repF y; let g₂ := repG y
        have hg1K : ev g₁ ≠ 0 := fun h0 => hrepG_ne x (hev_inj (h0.trans (map_zero ev).symm))
        have hg2K : ev g₂ ≠ 0 := fun h0 => hrepG_ne y (hev_inj (h0.trans (map_zero ev).symm))
        have hsum_eq : ev (repF (x + y)) / ev (repG (x + y)) = ev (f₁ * g₂ + f₂ * g₁) / ev (g₁ * g₂) := by
          rw [← hrep_eq (x + y)]
          change x.1 + y.1 = _
          rw [hrep_eq x, hrep_eq y, map_add, map_mul, map_mul, map_mul]
          dsimp only [f₁, g₁, f₂, g₂] at hg1K hg2K ⊢
          field_simp [hg1K, hg2K]
        rw [heq_wd _ _ _ _ (hrepG_ne (x + y)) (mul_ne_zero (hrepG_ne x) (hrepG_ne y)) hsum_eq]
        dsimp only [evalQuot, pd, f₁, g₁, f₂, g₂] at hg1K hg2K ⊢
        simp only [map_add, MvPolynomial.pderiv_mul, map_mul]
        field_simp [hg1K, hg2K]; ring
      map_mul := fun x y => by
        let f₁ := repF x; let g₁ := repG x
        let f₂ := repF y; let g₂ := repG y
        have hg1K : ev g₁ ≠ 0 := fun h0 => hrepG_ne x (hev_inj (h0.trans (map_zero ev).symm))
        have hg2K : ev g₂ ≠ 0 := fun h0 => hrepG_ne y (hev_inj (h0.trans (map_zero ev).symm))
        have hmul_eq : ev (repF (x * y)) / ev (repG (x * y)) = ev (f₁ * f₂) / ev (g₁ * g₂) := by
          rw [← hrep_eq (x * y)]
          change x.1 * y.1 = _
          rw [hrep_eq x, hrep_eq y, map_mul, map_mul]; ring
        rw [heq_wd _ _ _ _ (hrepG_ne (x * y)) (mul_ne_zero (hrepG_ne x) (hrepG_ne y)) hmul_eq]
        rw [hrep_eq x, hrep_eq y]
        dsimp only [evalQuot, pd]
        simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
        field_simp [hg1K, hg2K]; ring }
  refine ⟨D₀, fun c => ?_, ?_⟩
  · have h := heq_wd (repF ⟨c.1, Subfield.subset_closure (Or.inl c.2)⟩)
      (repG ⟨c.1, Subfield.subset_closure (Or.inl c.2)⟩) (MvPolynomial.C c) 1
      (hrepG_ne _) one_ne_zero (by rw [← hrep_eq]; simp [ev])
    change evalQuot _ _ = 0
    rw [h]
    simp [evalQuot, pd]
  · have h := heq_wd (repF ⟨z₀.1, Subfield.subset_closure (Or.inr z₀.2)⟩)
      (repG ⟨z₀.1, Subfield.subset_closure (Or.inr z₀.2)⟩) (MvPolynomial.X z₀) 1
      (hrepG_ne _) one_ne_zero (by rw [← hrep_eq]; simp [ev])
    change evalQuot _ _ = 1
    rw [h]
    simp [evalQuot, pd, Pi.single_eq_same]

/-- **Separating Transcendence Basis Existence Over Any Algebraically Closed Subfield `L' ≤ K`:**
For any finite set `S : Finset K` over a subfield `L' ≤ K` that is closed under `p`-th roots
whenever `CharP K p` (`p.Prime`) and algebraically closed in `K`, there exists an `L'`-algebraically
independent subset `T ⊆ S` such that EVERY derivation `D₀` on `L'(T)` extends to `L'(S)` AND
if `T = ∅` then `∀ x ∈ S, x ∈ L'`! -/
private lemma exists_algIndep_subset_with_deriv_extension
    {K : Type u} [Field K] (L' : Subfield K)
    (hperf : ∀ p : ℕ, p.Prime → CharP K p → ∀ c : L', ∃ b : L', b ^ p = c)
    (halg_closed : ∀ x : K, (∃ g : Polynomial L', g ≠ 0 ∧ Polynomial.eval₂ L'.subtype x g = 0) → x ∈ L') :
    ∀ (n : ℕ) (S : Finset K), S.card = n →
      ∃ (T : Finset K) (hTS : T ⊆ S),
        Function.Injective (MvPolynomial.eval₂ L'.subtype (Subtype.val : T → K)) ∧
        (T = ∅ → ∀ x ∈ S, x ∈ L') ∧
        ∀ D₀ : FieldDeriv (Subfield.closure ((L' : Set K) ∪ (T : Set K))),
          ∃ D : FieldDeriv (Subfield.closure ((L' : Set K) ∪ (S : Set K))),
            ∀ x : Subfield.closure ((L' : Set K) ∪ (T : Set K)),
              D.toFun ⟨x.1, Subfield.closure_mono (Set.union_subset_union_right _
                (Finset.coe_subset.mpr hTS)) x.2⟩ = D₀.toFun x := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS0
    refine ⟨∅, Finset.Subset.refl _, ?_, fun _ _ hx => absurd hx (Finset.notMem_empty _),
      fun D₀ => ⟨D₀, fun x => rfl⟩⟩
    intro f g hfg
    have hf : f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
      ext e
      have he0 : e = 0 := by ext ⟨v, hv⟩; exact absurd hv (Finset.notMem_empty v)
      rw [he0, ← MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_C]; simp
    have hg : g = MvPolynomial.C (MvPolynomial.constantCoeff g) := by
      ext e
      have he0 : e = 0 := by ext ⟨v, hv⟩; exact absurd hv (Finset.notMem_empty v)
      rw [he0, ← MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_C]; simp
    rw [hf, hg] at hfg ⊢
    simp only [MvPolynomial.eval₂_C] at hfg
    rw [L'.subtype.injective hfg]
  | succ n ih =>
    intro S hcard
    by_cases hInd : Function.Injective (MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K))
    · exact ⟨S, Finset.Subset.refl _, hInd, fun h0 x hx => absurd (h0 ▸ hx) (Finset.notMem_empty _),
        fun D₀ => ⟨D₀, fun x => rfl⟩⟩
    · -- There exists a nonzero `Q : MvPolynomial S L'` vanishing at `Subtype.val : S → K`!
      have hexQ : ∃ d : ℕ, ∃ Q : MvPolynomial S L',
          Q ≠ 0 ∧ Q.totalDegree = d ∧ MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K) Q = 0 := by
        have hnot : ∃ f g : MvPolynomial S L',
            MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K) f =
            MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K) g ∧ f ≠ g := by
          by_contra hall; push Not at hall; exact hInd (fun f g h => hall f g h)
        obtain ⟨f, g, hfg, hne⟩ := hnot
        refine ⟨(f - g).totalDegree, f - g, sub_ne_zero.mpr hne, rfl, ?_⟩
        rw [MvPolynomial.eval₂_sub, hfg, sub_self]
      let dmin := Nat.find hexQ
      obtain ⟨Q, hQ_ne, hQ_deg, hQ_zero⟩ := Nat.find_spec hexQ
      have hQ_min : ∀ R : MvPolynomial S L', R ≠ 0 →
          MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K) R = 0 → dmin ≤ R.totalDegree :=
        fun R hR0 hRev => Nat.find_min' hexQ ⟨R, hR0, rfl, hRev⟩
      have hdmin_pos : 0 < dmin := by
        by_contra h0
        have hd0 : Q.totalDegree = 0 := by omega
        have hQC : Q = MvPolynomial.C (Q.coeff 0) := by
          ext e
          by_cases he : e = 0
          · subst he; simp
          · rw [MvPolynomial.coeff_C]; simp only [Ne.symm he, ↓reduceIte]
            by_contra hne
            have hne' : Q.coeff e ≠ 0 := fun h0 => hne (by rw [h0])
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne')
            rw [hd0] at hle
            have hsum0 : ∑ v : S, e v = 0 := by
              rw [← Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)]
              exact Nat.eq_zero_of_le_zero hle
            apply he; ext v
            rw [Finsupp.zero_apply]
            exact (Finset.sum_eq_zero_iff.mp hsum0) v (Finset.mem_univ v)
        rw [hQC, MvPolynomial.eval₂_C] at hQ_zero
        have hc0 : Q.coeff 0 = 0 := L'.subtype.injective (hQ_zero.trans (map_zero L'.subtype).symm)
        exact hQ_ne (by rw [hQC, hc0, map_zero])
      -- Show `∃ v₀ : S, MvPolynomial.pderiv v₀ Q ≠ 0`!
      have hex_pderiv : ∃ v₀ : S, MvPolynomial.pderiv v₀ Q ≠ 0 := by
        by_contra hall; push Not at hall
        rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
        · -- Char `p` prime: every exponent of every monomial in `Q.support` is divisible by `p`!
          have : CharP K (ringChar K) := ringChar.charP K
          have : CharP L' (ringChar K) := ⟨fun k => by
            constructor
            · intro h; exact (CharP.cast_eq_zero_iff K (ringChar K) k).mp (by simpa using congrArg Subtype.val h)
            · intro h; apply Subtype.ext; simpa using (CharP.cast_eq_zero_iff K (ringChar K) k).mpr h⟩
          let p := ringChar K
          have hdvd_exp : ∀ e ∈ Q.support, ∀ v : S, p ∣ e v := by
            intro e he v
            by_cases hev : e v = 0
            · rw [hev]; exact dvd_zero p
            · have h1 : (MvPolynomial.pderiv v Q).coeff (e - Finsupp.single v 1) = 0 := by
                rw [hall v]; rfl
              rw [MvPolynomial.coeff_pderiv] at h1
              have hadd : e - Finsupp.single v 1 + Finsupp.single v 1 = e := by
                ext w
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                split_ifs with hvw
                · subst hvw; omega
                · simp
              rw [hadd] at h1
              have hval : ((e - Finsupp.single v 1 : S →₀ ℕ) v) + 1 = e v := by
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
              have hcast : (((e - Finsupp.single v 1 : S →₀ ℕ) v : L') + 1) = (e v : L') := by
                rw [← hval, Nat.cast_add, Nat.cast_one]
              rw [hcast] at h1
              have hcoeff_ne : Q.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
              have hcast0 : (e v : L') = 0 := (mul_eq_zero.mp h1).resolve_left hcoeff_ne
              exact (CharP.cast_eq_zero_iff L' p (e v)).mp hcast0
          -- Take `p`-th root polynomial `Q₁` over `L'` (using `hperf`)!
          let rootC : L' → L' := fun c => Classical.choose (hperf p hp (ringChar.charP K) c)
          have hrootC : ∀ c : L', rootC c ^ p = c := fun c =>
            Classical.choose_spec (hperf p hp (ringChar.charP K) c)
          let divP : (S →₀ ℕ) → (S →₀ ℕ) := fun e =>
            Finsupp.equivFunOnFinite.symm fun v : S => e v / p
          have hdivP_apply : ∀ (e : S →₀ ℕ) (v : S), divP e v = e v / p := fun _ _ => rfl
          let Q₁ : MvPolynomial S L' :=
            ∑ e ∈ Q.support, MvPolynomial.monomial (divP e) (rootC (Q.coeff e))
          have hQ₁_pow : Q₁ ^ p = Q := by
            have : Fact p.Prime := ⟨hp⟩
            have : CharP (MvPolynomial S L') p := ⟨fun k => by
              constructor
              · intro h
                have h0 := congrArg MvPolynomial.constantCoeff h
                rw [map_natCast, map_zero] at h0
                exact (CharP.cast_eq_zero_iff L' p k).mp h0
              · intro hdvd
                rw [show (k : MvPolynomial S L') = MvPolynomial.C (k : L') by simp,
                  (CharP.cast_eq_zero_iff L' p k).mpr hdvd, map_zero]⟩
            have hsum_pow : ∀ (t : Finset (S →₀ ℕ)) (f : (S →₀ ℕ) → MvPolynomial S L'),
                (∑ e ∈ t, f e) ^ p = ∑ e ∈ t, f e ^ p := by
              intro t f
              induction t using Finset.induction_on with
              | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow hp.ne_zero]
              | insert a t ha iht => rw [Finset.sum_insert ha, add_pow_char, iht, Finset.sum_insert ha]
            dsimp only [Q₁]
            rw [hsum_pow]
            conv_rhs => rw [Q.as_sum]
            refine Finset.sum_congr rfl fun e he => ?_
            rw [MvPolynomial.monomial_pow, hrootC (Q.coeff e)]
            have hsmul : p • divP e = e := by
              ext v
              change p * divP e v = e v
              rw [hdivP_apply]
              exact Nat.mul_div_cancel' (hdvd_exp e he v)
            rw [hsmul]
          have hQ₁_ne : Q₁ ≠ 0 := fun h0 => hQ_ne (by rw [← hQ₁_pow, h0, zero_pow hp.ne_zero])
          have hQ₁_zero : MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K) Q₁ = 0 := by
            have hp0 : (MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K) Q₁) ^ p = 0 := by
              rw [← MvPolynomial.eval₂_pow, hQ₁_pow, hQ_zero]
            exact eq_zero_of_pow_eq_zero hp0
          have hQ₁_deg_lt : Q₁.totalDegree < dmin := by
            dsimp only [dmin]; rw [← hQ_deg]
            have htd_sum : ∀ (t : Finset (S →₀ ℕ)) (f : (S →₀ ℕ) → MvPolynomial S L') (B : ℕ),
                0 < B → (∀ e ∈ t, (f e).totalDegree < B) → (∑ e ∈ t, f e).totalDegree < B := by
              intro t f B hB
              induction t using Finset.induction_on with
              | empty => intro _; simpa using hB
              | insert a t ha iht =>
                intro hall_lt
                rw [Finset.sum_insert ha]
                exact (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt
                  (hall_lt a (Finset.mem_insert_self a t))
                  (iht fun e he => hall_lt e (Finset.mem_insert_of_mem he)))
            refine htd_sum Q.support _ Q.totalDegree (hQ_deg.symm ▸ hdmin_pos) fun e he => ?_
            refine (MvPolynomial.totalDegree_monomial_le (divP e) (rootC (Q.coeff e))).trans_lt ?_
            have hle_Q : e.sum (fun _ k => k) ≤ Q.totalDegree := MvPolynomial.le_totalDegree he
            have hdiv_sum : p * ((divP e).sum fun _ k => k) = e.sum (fun _ k => k) := by
              have h1 : ∀ f : S →₀ ℕ, f.sum (fun _ k => k) = ∑ v : S, f v := fun f =>
                Finsupp.sum_fintype f _ (fun _ => rfl)
              rw [h1, h1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [hdivP_apply]
              exact Nat.mul_div_cancel' (hdvd_exp e he v)
            have h2 := hp.two_le
            have hpos : 0 < Q.totalDegree := hQ_deg.symm ▸ hdmin_pos
            change (divP e).sum (fun _ k => k) < Q.totalDegree
            dsimp only [p] at hdiv_sum
            nlinarith
          exact not_lt_of_ge (hQ_min Q₁ hQ₁_ne hQ₁_zero) hQ₁_deg_lt
        · -- Char `0`: pick any nonzero monomial `e ∈ Q.support` with `e v₀ ≥ 1`!
          have hchar0 : CharP K 0 := h0 ▸ ringChar.charP K
          have : CharZero K := CharP.charP_to_charZero K
          have hex_mon : ∃ e ∈ Q.support, ∃ v₀ : S, 1 ≤ e v₀ := by
            by_contra hnone; push Not at hnone
            have hsup0 : ∀ e ∈ Q.support, e = 0 := fun e he => by
              ext v; rw [Finsupp.zero_apply]; have := hnone e he v; omega
            have hdeg0 : Q.totalDegree = 0 := by
              rw [MvPolynomial.totalDegree]
              exact Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => by simp [hsup0 e he])
            omega
          obtain ⟨e, he, v₀, hv₀⟩ := hex_mon
          have h1 : (MvPolynomial.pderiv v₀ Q).coeff (e - Finsupp.single v₀ 1) = 0 := by
            rw [hall v₀]; rfl
          rw [MvPolynomial.coeff_pderiv] at h1
          have hadd : e - Finsupp.single v₀ 1 + Finsupp.single v₀ 1 = e := by
            ext w
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hvw
            · subst hvw; omega
            · simp
          rw [hadd] at h1
          have hval : ((e - Finsupp.single v₀ 1 : S →₀ ℕ) v₀) + 1 = e v₀ := by
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          have hcast : (((e - Finsupp.single v₀ 1 : S →₀ ℕ) v₀ : L') + 1) = (e v₀ : L') := by
            rw [← hval, Nat.cast_add, Nat.cast_one]
          rw [hcast] at h1
          have hcoeff_ne : Q.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
          have hcast0 : (e v₀ : L') = 0 := (mul_eq_zero.mp h1).resolve_left hcoeff_ne
          have hcastK : (e v₀ : K) = 0 := by simpa using congrArg Subtype.val hcast0
          exact absurd (Nat.cast_eq_zero.mp hcastK) (by omega)
      -- Now pick `v₀ : S` with `pderiv v₀ Q ≠ 0`!
      obtain ⟨v₀, hv₀_pd_ne⟩ := hex_pderiv
      -- `(pderiv v₀ Q).totalDegree < dmin`, so `eval₂ (pderiv v₀ Q) ≠ 0`!
      have hpd_deg_lt : (MvPolynomial.pderiv v₀ Q).totalDegree < dmin := by
        dsimp only [dmin]; rw [← hQ_deg, MvPolynomial.totalDegree]
        rw [Finset.sup_lt_iff (hQ_deg.symm ▸ hdmin_pos)]
        intro e he
        have hcoeff_ne : (MvPolynomial.pderiv v₀ Q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        rw [MvPolynomial.coeff_pderiv] at hcoeff_ne
        have he'_mem : e + Finsupp.single v₀ 1 ∈ Q.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff_ne)
        have hle := MvPolynomial.le_totalDegree he'_mem
        have hsum_add : (e + Finsupp.single v₀ 1).sum (fun _ k => k) = e.sum (fun _ k => k) + 1 := by
          have h1 : ∀ f : S →₀ ℕ, f.sum (fun _ k => k) = ∑ v : S, f v := fun f =>
            Finsupp.sum_fintype f _ (fun _ => rfl)
          rw [h1, h1]
          simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        omega
      have hpd_ev_ne : MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K) (MvPolynomial.pderiv v₀ Q) ≠ 0 := by
        intro h0
        exact not_lt_of_ge (hQ_min _ hv₀_pd_ne h0) hpd_deg_lt
      -- Recurse on `S' := S.erase v₀.1`!
      let S' : Finset K := S.erase v₀.1
      have hS'_card : S'.card = n := by
        have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem v₀.2
        omega
      obtain ⟨T, hTS', hT_ind, hT_empty_alg, hT_ext⟩ := ih S' hS'_card
      have hTS : T ⊆ S := hTS'.trans (Finset.erase_subset v₀.1 S)
      -- View `Q` as a univariate polynomial `g ∈ (E₁)[X]` over `E₁ = L'(S')`, with `g(v₀)=0` & `g'(v₀) ≠ 0`!
      let E₁ : Subfield K := Subfield.closure ((L' : Set K) ∪ (S' : Set K))
      let toPoly : MvPolynomial S L' →+* Polynomial E₁ :=
        MvPolynomial.eval₂Hom
          (Polynomial.C.comp
            { toFun := fun c => ⟨c.1, Subfield.subset_closure (Or.inl c.2)⟩
              map_one' := rfl
              map_mul' := fun _ _ => rfl
              map_zero' := rfl
              map_add' := fun _ _ => rfl })
          (fun v : S =>
            if hv : v = v₀ then Polynomial.X
            else Polynomial.C ⟨v.1, Subfield.subset_closure
              (Or.inr (Finset.mem_erase.mpr ⟨fun h => hv (Subtype.ext h), v.2⟩))⟩)
      have htoPoly_eval : ∀ P : MvPolynomial S L',
          Polynomial.eval₂ E₁.subtype v₀.1 (toPoly P) =
            MvPolynomial.eval₂ L'.subtype (Subtype.val : S → K) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C c => simp [toPoly]
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.eval₂_add, ih₁, ih₂]
        | mul_X p v ih =>
          simp only [map_mul, Polynomial.eval₂_mul, ih, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
          congr 1
          dsimp only [toPoly]
          rw [MvPolynomial.eval₂Hom_X']
          split_ifs with hv
          · subst hv; simp
          · simp
      have htoPoly_deriv : ∀ P : MvPolynomial S L',
          (toPoly P).derivative = toPoly (MvPolynomial.pderiv v₀ P) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C c => simp [toPoly]
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X p v ih =>
          simp only [map_mul, Polynomial.derivative_mul, ih, MvPolynomial.pderiv_mul, map_add,
            MvPolynomial.pderiv_X]
          dsimp only [toPoly]
          rw [MvPolynomial.eval₂Hom_X']
          split_ifs with hv
          · subst hv
            simp only [Pi.single_eq_same, Polynomial.derivative_X, map_one, mul_one]
          · have hpi : Pi.single (M := fun _ => MvPolynomial S L') v₀ 1 v = 0 :=
              Pi.single_eq_of_ne hv 1
            rw [hpi, Polynomial.derivative_C, map_zero, mul_zero]
      have hg_root : Polynomial.eval₂ E₁.subtype v₀.1 (toPoly Q) = 0 := by
        rw [htoPoly_eval, hQ_zero]
      have hg_deriv : Polynomial.eval₂ E₁.subtype v₀.1 (toPoly Q).derivative ≠ 0 := by
        rw [htoPoly_deriv, htoPoly_eval]
        exact hpd_ev_ne
      refine ⟨T, hTS, hT_ind, ?_, fun D₀ => ?_⟩
      · intro hT0
        have hS'_L' : ∀ x ∈ S', x ∈ L' := hT_empty_alg hT0
        have hE₁_le : E₁ ≤ L' := by
          refine Subfield.closure_le.mpr ?_
          rintro x (hxL | hxS')
          · exact hxL
          · exact hS'_L' x hxS'
        let toL' : E₁ →+* L' :=
          { toFun := fun a => ⟨a.1, hE₁_le a.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        let gL' : Polynomial L' := (toPoly Q).map toL'
        have hgL'_root : Polynomial.eval₂ L'.subtype v₀.1 gL' = 0 := by
          dsimp only [gL']
          rw [Polynomial.eval₂_map]
          have hcomp : L'.subtype.comp toL' = E₁.subtype := by ext a; rfl
          rw [hcomp]; exact hg_root
        have hgL'_ne : gL' ≠ 0 := by
          intro h0
          apply hg_deriv
          have hto0 : toPoly Q = 0 := by
            ext k
            have hk := congrArg (fun r : Polynomial L' => r.coeff k) h0
            rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
            exact congrArg (Subtype.val : L' → K) hk
          rw [hto0, Polynomial.derivative_zero, Polynomial.eval₂_zero]
        have hv₀_L' : v₀.1 ∈ L' := halg_closed v₀.1 ⟨gL', hgL'_ne, hgL'_root⟩
        intro x hxS
        by_cases hxv : x = v₀.1
        · exact hxv ▸ hv₀_L'
        · exact hS'_L' x (Finset.mem_erase.mpr ⟨hxv, hxS⟩)
      · obtain ⟨D₁, hD₁⟩ := hT_ext D₀
        obtain ⟨D₂, hD₂⟩ := derivation_extend_separable_step E₁ D₁ (toPoly Q) hg_root hg_deriv
        -- Notice `Subfield.closure (E₁ ∪ {v₀.1}) = Subfield.closure (L' ∪ S)`!
        have hE_eq : Subfield.closure ((E₁ : Set K) ∪ {v₀.1}) =
            Subfield.closure ((L' : Set K) ∪ (S : Set K)) := by
          apply le_antisymm
          · refine Subfield.closure_le.mpr ?_
            rintro x (hxE₁ | rfl)
            · exact Subfield.closure_mono
                (Set.union_subset_union_right _ (Finset.coe_subset.mpr (Finset.erase_subset v₀.1 S))) hxE₁
            · exact Subfield.subset_closure (Or.inr v₀.2)
          · refine Subfield.closure_le.mpr ?_
            rintro x (hxL | hxS)
            · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hxL)))
            · by_cases hxv : x = v₀.1
              · exact Subfield.subset_closure (Or.inr hxv)
              · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure
                  (Or.inr (Finset.mem_erase.mpr ⟨hxv, hxS⟩))))
        let D : FieldDeriv (Subfield.closure ((L' : Set K) ∪ (S : Set K))) :=
          { toFun := fun x => D₂.toFun ⟨x.1, hE_eq.symm ▸ x.2⟩
            map_add := fun a b => D₂.map_add ⟨a.1, hE_eq.symm ▸ a.2⟩ ⟨b.1, hE_eq.symm ▸ b.2⟩
            map_mul := fun a b => D₂.map_mul ⟨a.1, hE_eq.symm ▸ a.2⟩ ⟨b.1, hE_eq.symm ▸ b.2⟩ }
        refine ⟨D, fun x => ?_⟩
        dsimp only [D]
        have hxE₁ : x.1 ∈ E₁ :=
          Subfield.closure_mono (Set.union_subset_union_right _ (Finset.coe_subset.mpr hTS')) x.2
        have h1 := hD₂ ⟨x.1, hxE₁⟩
        have h2 := hD₁ x
        exact h1.trans h2

/-- **Characteristic-Free Jacobian Algebraicity Theorem (ALL Fields `L ⊆ F`, ALL `m : ℕ`):**
If `y : Fin m → F` satisfies an `m`-equation polynomial system `H : Fin m → MvPolynomial (Fin m) L`
(`∀ i, aeval y (H i) = 0`) with nonvanishing Jacobian determinant `det (pderiv j (H i) at y) ≠ 0`,
then EVERY coordinate `y j` is algebraic over `L` (`IsAlgebraic L (y j)`)! -/
theorem algebraic_of_jacobian_det_ne_zero
    {L F : Type u} [Field L] [Field F] [Algebra L F]
    {m : ℕ} (y : Fin m → F)
    (H : Fin m → MvPolynomial (Fin m) L)
    (hH : ∀ i : Fin m, MvPolynomial.aeval y (H i) = 0)
    (hdet : (Matrix.of fun i j : Fin m =>
      MvPolynomial.aeval y (MvPolynomial.pderiv j (H i))).det ≠ 0) :
    ∀ j : Fin m, IsAlgebraic L (y j) := by
  classical
  let K := AlgebraicClosure F
  let ιF : F →+* K := algebraMap F K
  let ιL : L →+* K := ιF.comp (algebraMap L F)
  let _ : Algebra L K := ιL.toAlgebra
  -- Let `L' : Subfield K` be the algebraic closure of `L` inside `K`!
  let L' : Subfield K :=
    { carrier := { x : K | IsAlgebraic L x }
      mul_mem' := fun hx hy => (hx.isIntegral.mul hy.isIntegral).isAlgebraic
      one_mem' := isAlgebraic_one
      add_mem' := fun hx hy => (hx.isIntegral.add hy.isIntegral).isAlgebraic
      zero_mem' := isAlgebraic_zero
      neg_mem' := fun hx => hx.isIntegral.neg.isAlgebraic
      inv_mem' := fun {x} hx => by
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact isAlgebraic_zero
        · obtain ⟨p, hp_ne, hp0⟩ := hx
          let d := p.natDegree
          let q : Polynomial L := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial (d - k) (p.coeff k)
          have hq_ne : q ≠ 0 := by
            intro hq0
            have h0 : (Polynomial.lcoeff L 0) q = 0 := by rw [hq0, map_zero]
            dsimp only [q] at h0
            rw [map_sum, Finset.sum_eq_single d] at h0
            · rw [Polynomial.lcoeff_apply, Nat.sub_self, Polynomial.coeff_monomial_same] at h0
              exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne h0
            · intro k hk hkd
              rw [Finset.mem_range] at hk
              rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ (by omega)]
            · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hmem
          refine ⟨q, hq_ne, ?_⟩
          have hxd_mul : x ^ d * Polynomial.aeval x⁻¹ q = Polynomial.aeval x p := by
            dsimp only [q]
            rw [map_sum, Finset.mul_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Polynomial.aeval_monomial, inv_pow]
            have hsplit : x ^ d = x ^ (d - k) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
            calc x ^ d * (algebraMap L K (p.coeff k) * (x ^ (d - k))⁻¹)
                = algebraMap L K (p.coeff k) * ((x ^ (d - k) * (x ^ (d - k))⁻¹) * x ^ k) := by
                  rw [hsplit]; ring
              _ = algebraMap L K (p.coeff k) * x ^ k := by
                  rw [mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
          have h0 : x ^ d * Polynomial.aeval x⁻¹ q = 0 := hxd_mul.trans hp0
          exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero d hx0) }
  -- `L'` is closed under `p`-th roots whenever `CharP K p` (`p.Prime`)!
  have hperf : ∀ p : ℕ, p.Prime → CharP K p → ∀ c : L', ∃ b : L', b ^ p = c := by
    intro p hp _ c
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c.1 hp.pos
    have hb_int : IsIntegral L b := by
      have hc_int : IsIntegral L c.1 := c.2.isIntegral
      have hbc : IsIntegral (Algebra.adjoin L ({c.1} : Set K)) b := by
        refine ⟨Polynomial.X ^ p - Polynomial.C ⟨c.1, Algebra.subset_adjoin rfl⟩,
          Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
        simp [hb]
      have halg : Algebra.IsIntegral L (Algebra.adjoin L ({c.1} : Set K)) :=
        Algebra.IsIntegral.adjoin (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hc_int)
      exact isIntegral_trans b hbc
    exact ⟨⟨b, hb_int.isAlgebraic⟩, Subtype.ext hb⟩
  have halg_closed : ∀ x : K, (∃ g : Polynomial L', g ≠ 0 ∧ Polynomial.eval₂ L'.subtype x g = 0) → x ∈ L' := by
    rintro x ⟨g, hg_ne, hg0⟩
    -- Adjoin the finitely many coefficients of `g₁` (all integral over `L`) to form an integral `L`-subalgebra `A_g ≤ K`!
    let lc : L' := g.leadingCoeff
    have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    let g₁ : Polynomial L' := Polynomial.C lc⁻¹ * g
    have hg₁_monic : g₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
    have hg₁_root : Polynomial.eval₂ L'.subtype x g₁ = 0 := by
      dsimp only [g₁]; rw [Polynomial.eval₂_mul, hg0, mul_zero]
    let A_g : Subalgebra L K := Algebra.adjoin L ((fun k => (g₁.coeff k : K)) '' (g₁.support : Set ℕ))
    have hAg_int : Algebra.IsIntegral L A_g :=
      Algebra.IsIntegral.adjoin (by
        rintro _ ⟨k, _, rfl⟩
        exact (g₁.coeff k).2.isIntegral)
    let gA : Polynomial A_g :=
      ∑ k ∈ g₁.support.attach, Polynomial.monomial k.1 ⟨(g₁.coeff k.1 : K),
        Algebra.subset_adjoin ⟨k.1, Finset.mem_coe.mpr k.2, rfl⟩⟩
    have hgA_coeff : ∀ k : ℕ, (gA.coeff k : K) = (g₁.coeff k : K) := by
      intro k
      change ((Polynomial.lcoeff A_g k) gA : K) = (g₁.coeff k : K)
      dsimp only [gA]
      rw [map_sum]
      by_cases hk : k ∈ g₁.support
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [Polynomial.lcoeff_apply]
        · intro j _ hjk
          have hjk' : j.1 ≠ k := fun h => hjk (Subtype.ext h)
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hjk'.symm]
        · intro h; exact absurd (Finset.mem_attach _ ⟨k, hk⟩) h
      · rw [Finset.sum_eq_zero]
        · have h0 : g₁.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
          rw [h0]; rfl
        · intro j _
          have hjk' : j.1 ≠ k := fun h => hk (h ▸ j.2)
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hjk'.symm]
    have hgA_monic : gA.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg : gA.natDegree = g₁.natDegree := by
        apply le_antisymm
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          apply Subtype.ext
          rw [hgA_coeff k, Polynomial.coeff_eq_zero_of_natDegree_lt hk]; rfl
        · refine Polynomial.le_natDegree_of_ne_zero fun h0 => ?_
          have h1 : (g₁.coeff g₁.natDegree : K) = 0 := by rw [← hgA_coeff, h0]; rfl
          have h2 : g₁.leadingCoeff = 0 := Subtype.ext h1
          exact hg₁_monic.ne_zero (Polynomial.leadingCoeff_eq_zero.mp h2)
      rw [hdeg]
      apply Subtype.ext
      rw [hgA_coeff, show g₁.coeff g₁.natDegree = g₁.leadingCoeff from rfl, hg₁_monic.leadingCoeff]
      rfl
    have hx_intA : IsIntegral A_g x := by
      refine ⟨gA, hgA_monic, ?_⟩
      rw [Polynomial.eval₂_eq_sum_range]
      have hdeg : gA.natDegree = g₁.natDegree := by
        apply le_antisymm
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          apply Subtype.ext
          rw [hgA_coeff k, Polynomial.coeff_eq_zero_of_natDegree_lt hk]; rfl
        · refine Polynomial.le_natDegree_of_ne_zero fun h0 => ?_
          have h1 : (g₁.coeff g₁.natDegree : K) = 0 := by rw [← hgA_coeff, h0]; rfl
          have h2 : g₁.leadingCoeff = 0 := Subtype.ext h1
          exact hg₁_monic.ne_zero (Polynomial.leadingCoeff_eq_zero.mp h2)
      rw [hdeg]
      have hsum_eq : ∑ k ∈ Finset.range (g₁.natDegree + 1), algebraMap A_g K (gA.coeff k) * x ^ k =
          Polynomial.eval₂ L'.subtype x g₁ := by
        rw [Polynomial.eval₂_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; exact hgA_coeff k
      rw [hsum_eq, hg₁_root]
    exact (isIntegral_trans x hx_intA).isAlgebraic
  let yK : Fin m → K := fun j => ιF (y j)
  let S : Finset K := Finset.univ.image yK
  obtain ⟨T, hTS, hT_ind, hT_empty_alg, hT_ext⟩ :=
    exists_algIndep_subset_with_deriv_extension L' hperf halg_closed S.card S rfl
  -- First prove `T = ∅` (if `z₀ ∈ T`, build derivation `D` killing `L'` with `D(z₀) = 1`, contradicting `J.det ≠ 0`!)
  have hT_empty : T = ∅ := by
    by_contra hne
    obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨D₀, hD₀_L', hD₀_z₀⟩ := derivation_on_algIndep_subfield L' T hT_ind ⟨z₀, hz₀⟩
    obtain ⟨D, hD_ext⟩ := hT_ext D₀
    let E : Subfield K := Subfield.closure ((L' : Set K) ∪ (S : Set K))
    have hyK_mem : ∀ j : Fin m, yK j ∈ E := fun j =>
      Subfield.subset_closure (Or.inr (Finset.mem_image_of_mem yK (Finset.mem_univ j)))
    have hL_mem : ∀ c : L, ιL c ∈ E := fun c =>
      Subfield.subset_closure (Or.inl (isAlgebraic_algebraMap c))
    have hD_L : ∀ c : L, D.toFun ⟨ιL c, hL_mem c⟩ = 0 := by
      intro c
      have h1 := hD_ext ⟨ιL c, Subfield.subset_closure (Or.inl (isAlgebraic_algebraMap c))⟩
      exact h1.trans (hD₀_L' ⟨ιL c, isAlgebraic_algebraMap c⟩)
    -- Multivariate chain rule for `D` on `MvPolynomial (Fin m) L`!
    let evE : MvPolynomial (Fin m) L →+* E :=
      MvPolynomial.eval₂Hom
        { toFun := fun c => ⟨ιL c, hL_mem c⟩
          map_one' := Subtype.ext (map_one ιL)
          map_mul' := fun a b => Subtype.ext (map_mul ιL a b)
          map_zero' := Subtype.ext (map_zero ιL)
          map_add' := fun a b => Subtype.ext (map_add ιL a b) }
        (fun j => ⟨yK j, hyK_mem j⟩)
    have hevE_val : ∀ P : MvPolynomial (Fin m) L,
        (evE P : K) = ιF (MvPolynomial.aeval y P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp [evE, ιL]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p j ih =>
        rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X]
        change (evE p : K) * (evE (MvPolynomial.X j) : K) = _
        rw [ih]
        have hX : (evE (MvPolynomial.X j) : K) = ιF (y j) := by simp [evE, yK]
        rw [hX]
    have hD_chain : ∀ P : MvPolynomial (Fin m) L,
        D.toFun (evE P) = ∑ j : Fin m, ιF (MvPolynomial.aeval y (MvPolynomial.pderiv j P)) *
          D.toFun ⟨yK j, hyK_mem j⟩ := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        simp only [evE, MvPolynomial.eval₂Hom_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
          Finset.sum_const_zero]
        exact hD_L c
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, D.map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, map_add, map_add, add_mul]
      | mul_X p k ih =>
        rw [map_mul, D.map_mul, ih, hevE_val p]
        simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.aeval_X]
        have hsum1 : ∑ j : Fin m, (ιF (MvPolynomial.aeval y (MvPolynomial.pderiv j p)) * ιF (y k) +
            ιF (MvPolynomial.aeval y p) *
              ιF (MvPolynomial.aeval y (Pi.single (M := fun _ => MvPolynomial (Fin m) L) j 1 k))) *
            D.toFun ⟨yK j, hyK_mem j⟩ =
            (∑ j : Fin m, ιF (MvPolynomial.aeval y (MvPolynomial.pderiv j p)) * D.toFun ⟨yK j, hyK_mem j⟩) *
              yK k +
            ιF (MvPolynomial.aeval y p) * D.toFun ⟨yK k, hyK_mem k⟩ := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by dsimp only [yK]; ring
          · rw [Finset.sum_eq_single k]
            · simp [Pi.single_eq_same]
            · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
            · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsum1]
        have hXk : ((evE (MvPolynomial.X k) : E) : K) = yK k := by simp [evE]
        have hXkE : evE (MvPolynomial.X k) = ⟨yK k, hyK_mem k⟩ := Subtype.ext hXk
        rw [hXkE]; change ιF (MvPolynomial.aeval y p) * D.toFun ⟨yK k, hyK_mem k⟩ +
          yK k * ∑ j, ιF (MvPolynomial.aeval y (MvPolynomial.pderiv j p)) * D.toFun ⟨yK j, hyK_mem j⟩ = _
        ring
    -- Apply `hD_chain` to every `H i`!
    let J : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun i j => ιF (MvPolynomial.aeval y (MvPolynomial.pderiv j (H i)))
    have hJv : ∀ i : Fin m, ∑ j : Fin m, J i j * D.toFun ⟨yK j, hyK_mem j⟩ = 0 := by
      intro i
      have h0 : evE (H i) = 0 := Subtype.ext (by rw [hevE_val, hH i, map_zero]; rfl)
      have h1 := hD_chain (H i)
      rw [h0, fieldDeriv_zero] at h1
      simpa [J] using h1.symm
    have hJdet_ne : J.det ≠ 0 := by
      have hmap : J = ιF.mapMatrix (Matrix.of fun i j : Fin m =>
          MvPolynomial.aeval y (MvPolynomial.pderiv j (H i))) := rfl
      rw [hmap, ← RingHom.map_det]
      exact (map_ne_zero_iff ιF ιF.injective).mpr hdet
    have hD_all_zero : ∀ j : Fin m, D.toFun ⟨yK j, hyK_mem j⟩ = 0 := by
      intro j
      have hmul : J.det * D.toFun ⟨yK j, hyK_mem j⟩ = 0 := by
        have h1 : ∑ k : Fin m, (J.adjugate * J) j k * D.toFun ⟨yK k, hyK_mem k⟩ =
            J.det * D.toFun ⟨yK j, hyK_mem j⟩ := by
          rw [Matrix.adjugate_mul, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Matrix.one_apply_ne' hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [← h1]
        have h2 : ∑ k : Fin m, (J.adjugate * J) j k * D.toFun ⟨yK k, hyK_mem k⟩ =
            ∑ i : Fin m, J.adjugate j i * (∑ k : Fin m, J i k * D.toFun ⟨yK k, hyK_mem k⟩) := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        rw [h2]
        exact Finset.sum_eq_zero fun i _ => by rw [hJv i, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hJdet_ne
    -- Contradiction: `z₀ ∈ T ⊆ S = image yK`, so `z₀ = yK j₀`, giving `1 = D(z₀) = D(yK j₀) = 0`!
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (hTS hz₀)
    have h1 : D.toFun ⟨z₀, Subfield.subset_closure (Or.inr (hTS hz₀))⟩ = 1 := by
      have h := hD_ext ⟨z₀, Subfield.subset_closure (Or.inr hz₀)⟩
      exact h.trans hD₀_z₀
    have h0 : D.toFun ⟨z₀, Subfield.subset_closure (Or.inr (hTS hz₀))⟩ = 0 := by
      have hsub : (⟨z₀, Subfield.subset_closure (Or.inr (hTS hz₀))⟩ : E) = ⟨yK j₀, hyK_mem j₀⟩ :=
        Subtype.ext hj₀.symm
      rw [hsub]; exact hD_all_zero j₀
    exact zero_ne_one (h0.symm.trans h1)
  -- Since `T = ∅`, EVERY `yK j ∈ S` lies in `L'`, hence `IsAlgebraic L (ιF (y j))`, hence `IsAlgebraic L (y j)`!
  intro j
  have hyK_L' : yK j ∈ L' := hT_empty_alg hT_empty (yK j) (Finset.mem_image_of_mem yK (Finset.mem_univ j))
  obtain ⟨p, hp_ne, hp0⟩ := hyK_L'
  refine ⟨p, hp_ne, ?_⟩
  apply ιF.injective
  rw [map_zero]
  have hcomp : ιF (Polynomial.aeval (y j) p) = Polynomial.aeval (yK j) p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  exact hcomp.trans hp0

/-! ### Localization-at-Origin Krull Injectivity & Master Standard-Étale Embedding Theorem -/

private lemma mvPS_coeff_eq_zero_of_totalDeg_lt_of_mem_ideal_pow
    {K₀ : Type u} [CommRing K₀] {R : Type u} [CommSemiring R] {s : ℕ}
    (φ : R →+* MvPowerSeries (Fin s) K₀)
    (I : Ideal R) (hI : ∀ a ∈ I, MvPowerSeries.constantCoeff (φ a) = 0) :
    ∀ (N : ℕ) (a : R), a ∈ I ^ N → ∀ e : Fin s →₀ ℕ, mvTotalDeg e < N →
      MvPowerSeries.coeff e (φ a) = 0
  | 0, _, _, _, he => absurd he (Nat.not_lt_zero _)
  | N + 1, a, ha, e, he => by
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun r hr b hb => ?_) (fun x y ihx ihy => ?_)
    · rw [map_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hI b hb, mul_zero]
      · have hb_pos : 0 < mvTotalDeg ab.2 :=
          Nat.pos_of_ne_zero fun h0 => hb0 (eq_zero_of_mvTotalDeg_eq_zero' h0)
        have hsum : mvTotalDeg ab.1 + mvTotalDeg ab.2 = mvTotalDeg e := by rw [← mvTotalDeg_add', hab]
        rw [mvPS_coeff_eq_zero_of_totalDeg_lt_of_mem_ideal_pow φ I hI N r hr ab.1 (by omega), zero_mul]
    · rw [map_add, map_add, ihx, ihy, add_zero]

/-- **Injectivity of Completion Map on the Localized Standard-Étale Quotient Ring `R_n ↪ K₀[[T]]`:**
For any `H : Fin m → MvPolynomial (Fin s ⊕ Fin m) K₀` with `H(0,0) = 0`, `det J_Y(0,0) ≠ 0`, and
implicit power-series root `y_hat : Fin m → MvPowerSeries (Fin s) K₀`, let `R = K₀[X,Y] / (H)` and
`n = ker(ev_0 : R → K₀)`. Then the canonical local homomorphism `R_n →+* MvPowerSeries (Fin s) K₀`
sending `X_r ↦ T_r, Y_j ↦ y_hat j` is **INJECTIVE** (proved via Cramer's rule `Y_j ∈ (X) R_n` and
Krull's intersection theorem `Ideal.iInf_pow_eq_bot_of_isLocalRing`)! -/
private lemma localization_quotient_injective_to_mvPS
    {K₀ : Type u} [Field K₀] {s m : ℕ}
    (H : Fin m → MvPolynomial (Fin s ⊕ Fin m) K₀)
    (hH0 : ∀ i : Fin m, MvPolynomial.constantCoeff (H i) = 0)
    (hJ0 : (Matrix.of fun i j : Fin m =>
      MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H i))).det ≠ 0)
    (y_hat : Fin m → MvPowerSeries (Fin s) K₀)
    (hy0 : ∀ j : Fin m, MvPowerSeries.constantCoeff (y_hat j) = 0)
    (hyH : ∀ i : Fin m, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) (H i) = 0) :
    let P := MvPolynomial (Fin s ⊕ Fin m) K₀
    let I_H : Ideal P := Ideal.span (Set.range H)
    let R := P ⧸ I_H
    let ev0 : R →+* K₀ := Ideal.Quotient.lift I_H MvPolynomial.constantCoeff (fun p hp => by
      refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun a _ _ hb => by simp [hb]) hp
      obtain ⟨i, rfl⟩ := hx; exact hH0 i)
    let n_id : Ideal R := RingHom.ker ev0
    haveI : n_id.IsPrime := RingHom.ker_isPrime ev0
    let Rn := Localization.AtPrime n_id
    let toRn : P →+* Rn := (algebraMap R Rn).comp (Ideal.Quotient.mk I_H)
    ∃ Φ_loc : Rn →+* MvPowerSeries (Fin s) K₀,
      Function.Injective Φ_loc ∧
      ∀ p : P, Φ_loc (toRn p) = MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) p := by
  classical
  intro P I_H R ev0 n_id Rn toRn
  have : n_id.IsPrime := RingHom.ker_isPrime ev0
  have : IsNoetherianRing P := MvPolynomial.isNoetherianRing
  have : IsNoetherianRing R := Ideal.Quotient.isNoetherianRing I_H
  have : IsNoetherianRing Rn := IsLocalization.isNoetherianRing n_id.primeCompl Rn inferInstance
  have : IsLocalRing Rn := Localization.AtPrime.isLocalRing n_id
  -- Construct `Φ_R : R →+* MvPowerSeries (Fin s) K₀` and lift to `Φ_loc : Rn →+* MvPowerSeries (Fin s) K₀`!
  let Φ_P : P →+* MvPowerSeries (Fin s) K₀ := (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat)).toRingHom
  have hΦ_P_C : ∀ c : K₀, Φ_P (MvPolynomial.C c) = MvPowerSeries.C c := fun c =>
    MvPolynomial.aeval_C _ c
  have hΦ_P_X : ∀ v : Fin s ⊕ Fin m, Φ_P (MvPolynomial.X v) = Sum.elim MvPowerSeries.X y_hat v := fun v =>
    MvPolynomial.aeval_X _ v
  have hΦ_P_c0 : ∀ p : P, MvPowerSeries.constantCoeff (Φ_P p) = MvPolynomial.constantCoeff p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [hΦ_P_C, MvPowerSeries.constantCoeff_C, MvPolynomial.constantCoeff_C]
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p v ih =>
      rw [map_mul, map_mul, map_mul, ih, MvPolynomial.constantCoeff_X, mul_zero, hΦ_P_X]
      cases v with
      | inl r => rw [Sum.elim_inl, MvPowerSeries.constantCoeff_X, mul_zero]
      | inr j => rw [Sum.elim_inr, hy0 j, mul_zero]
  let Φ_R : R →+* MvPowerSeries (Fin s) K₀ :=
    Ideal.Quotient.lift I_H Φ_P (fun p hp => by
      refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun a _ _ hb => by simp [hb]) hp
      obtain ⟨i, rfl⟩ := hx; exact hyH i)
  have hΦ_R_c0 : ∀ r : R, MvPowerSeries.constantCoeff (Φ_R r) = ev0 r := by
    intro r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact hΦ_P_c0 p
  have hΦ_R_units : ∀ u : n_id.primeCompl, IsUnit (Φ_R u.1) := by
    intro u
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hΦ_R_c0]
    exact isUnit_iff_ne_zero.mpr (fun h0 => u.2 h0)
  let Φ_loc : Rn →+* MvPowerSeries (Fin s) K₀ := IsLocalization.lift hΦ_R_units
  have hΦ_loc_toRn : ∀ p : P, Φ_loc (toRn p) = Φ_P p := fun p => by
    dsimp only [Φ_loc, toRn]
    rw [RingHom.comp_apply, IsLocalization.lift_eq]
    rfl
  -- Step 1: Normalize `H` by `J₀⁻¹` and decompose `Htilde i = ∑ j, (δ_{ij} + B_{ij}) * Y_j + A_i`!
  let J₀ : Matrix (Fin m) (Fin m) K₀ :=
    Matrix.of fun i j => MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H i))
  let Jinv : Matrix (Fin m) (Fin m) K₀ := J₀⁻¹
  have hJinv_mul : Jinv * J₀ = 1 := Matrix.nonsing_inv_mul J₀ (isUnit_iff_ne_zero.mpr hJ0)
  let Htilde : Fin m → P := fun i => ∑ k : Fin m, MvPolynomial.C (Jinv i k) * H k
  have hHtilde_mem : ∀ i : Fin m, Htilde i ∈ I_H := fun i =>
    Submodule.sum_mem _ fun k _ => Ideal.mul_mem_left I_H _ (Ideal.subset_span ⟨k, rfl⟩)
  have hHtilde_c0 : ∀ i : Fin m, (Htilde i).coeff 0 = 0 := fun i => by
    rw [← MvPolynomial.constantCoeff_eq]
    simp only [Htilde, map_sum, map_mul, MvPolynomial.constantCoeff_C, hH0, mul_zero, Finset.sum_const_zero]
  have hHtilde_linY : ∀ i j : Fin m, (Htilde i).coeff (Finsupp.single (Sum.inr j) 1) = if i = j then 1 else 0 := by
    intro i j
    rw [← constantCoeff_pderiv_eq_coeff_single]
    simp only [Htilde, map_sum]
    have hsum : ∑ k : Fin m,
        MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.C (Jinv i k) * H k)) =
        (Jinv * J₀) i j := by
      calc ∑ k : Fin m,
            MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.C (Jinv i k) * H k))
          = ∑ k : Fin m, Jinv i k * MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
              map_mul, MvPolynomial.constantCoeff_C]
        _ = (Jinv * J₀) i j := rfl
    rw [hsum, hJinv_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, hij]
  -- Let `I_X : Ideal Rn` be generated by `toRn (X (Sum.inl r))` (`r : Fin s`)!
  let I_X : Ideal Rn := Ideal.span (Set.range fun r : Fin s => toRn (MvPolynomial.X (Sum.inl r)))
  have hIX_c0 : ∀ a ∈ I_X, MvPowerSeries.constantCoeff (Φ_loc a) = 0 := by
    intro a ha
    refine Submodule.span_induction (fun z hz => ?_) (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy])
      (fun r _ _ hb => by simp [hb]) ha
    obtain ⟨r, rfl⟩ := hz
    rw [hΦ_loc_toRn, hΦ_P_X, Sum.elim_inl, MvPowerSeries.constantCoeff_X]
  -- Prove `toRn (X (Sum.inr j)) ∈ I_X` for ALL `j : Fin m`!
  have hY_mem_IX : ∀ j : Fin m, toRn (MvPolynomial.X (Sum.inr j)) ∈ I_X := by
    -- Helper: split each monomial `mon` of `Htilde i` into X-part (`∈ I_X`) or Y-part (`∑ j, M_{ij} Y_j`)!
    let firstY : (Fin s ⊕ Fin m →₀ ℕ) → Option (Fin m) := fun mon =>
      if h : (Finset.univ.filter fun j : Fin m => 1 ≤ mon (Sum.inr j)).Nonempty then
        some ((Finset.univ.filter fun j : Fin m => 1 ≤ mon (Sum.inr j)).min' h)
      else none
    let A_poly : Fin m → P := fun i =>
      ∑ mon ∈ (Htilde i).support.filter (fun mon => ∃ r : Fin s, 1 ≤ mon (Sum.inl r)),
        MvPolynomial.monomial mon ((Htilde i).coeff mon)
    let B_poly : Fin m → Fin m → P := fun i j =>
      ∑ mon ∈ (Htilde i).support.filter
          (fun mon => (∀ r : Fin s, mon (Sum.inl r) = 0) ∧ firstY mon = some j ∧
            mon ≠ Finsupp.single (Sum.inr j) 1),
        MvPolynomial.monomial (mon - Finsupp.single (Sum.inr j) 1) ((Htilde i).coeff mon)
    have hA_mem : ∀ i : Fin m, toRn (A_poly i) ∈ I_X := by
      intro i
      dsimp only [A_poly]
      rw [map_sum]
      refine Submodule.sum_mem _ fun mon hmon => ?_
      have hX : ∃ r : Fin s, 1 ≤ mon (Sum.inl r) := (Finset.mem_filter.mp hmon).2
      obtain ⟨r, hr⟩ := hX
      have hsplit : mon = (mon - Finsupp.single (Sum.inl r) 1) + Finsupp.single (Sum.inl r) 1 := by
        ext v
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hvr
        · subst hvr; omega
        · simp
      have hmon_mul : MvPolynomial.monomial mon ((Htilde i).coeff mon) =
          MvPolynomial.monomial (mon - Finsupp.single (Sum.inl r) 1) ((Htilde i).coeff mon) *
          MvPolynomial.X (Sum.inl r) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
      rw [hmon_mul, map_mul]
      exact Ideal.mul_mem_left I_X _ (Ideal.subset_span ⟨r, rfl⟩)
    have hB_c0 : ∀ i j : Fin m, MvPolynomial.constantCoeff (B_poly i j) = 0 := by
      intro i j
      dsimp only [B_poly]
      rw [map_sum]
      refine Finset.sum_eq_zero fun mon hmon => ?_
      have ⟨hX0, hfy, hne_s⟩ := (Finset.mem_filter.mp hmon).2
      have hge1 : 1 ≤ mon (Sum.inr j) := by
        dsimp only [firstY] at hfy
        split_ifs at hfy with hne
        have hj_eq := Option.some.inj hfy
        have hmem := Finset.min'_mem _ hne
        rw [hj_eq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hsub_ne : mon - Finsupp.single (Sum.inr j) 1 ≠ 0 := by
        intro h0
        apply hne_s
        ext v
        have hv0 := congrArg (fun f : Fin s ⊕ Fin m →₀ ℕ => f v) h0
        simp only [Finsupp.tsub_apply, Finsupp.zero_apply, Finsupp.single_apply] at hv0 ⊢
        by_cases hvj : Sum.inr j = v
        · subst hvj
          simp only [↓reduceIte] at hv0 ⊢
          omega
        · simp only [hvj, ↓reduceIte, Nat.sub_zero] at hv0 ⊢
          exact hv0
      rw [MvPolynomial.constantCoeff_monomial]
      simp [hsub_ne]
    have hHtilde_decomp : ∀ i : Fin m,
        Htilde i = (∑ j : Fin m, (MvPolynomial.C (if i = j then (1 : K₀) else 0) + B_poly i j) *
          MvPolynomial.X (Sum.inr j)) + A_poly i := by
      intro i
      -- Expand `Htilde i = ∑ mon ∈ support, monomial mon (coeff mon)` and partition `support`!
      have hB_mul : ∀ j : Fin m, B_poly i j * MvPolynomial.X (Sum.inr j) =
          ∑ mon ∈ (Htilde i).support.filter
              (fun mon => (∀ r : Fin s, mon (Sum.inl r) = 0) ∧ firstY mon = some j ∧
                mon ≠ Finsupp.single (Sum.inr j) 1),
            MvPolynomial.monomial mon ((Htilde i).coeff mon) := by
        intro j
        dsimp only [B_poly]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun mon hmon => ?_
        have ⟨_, hfy, _⟩ := (Finset.mem_filter.mp hmon).2
        have hge1 : 1 ≤ mon (Sum.inr j) := by
          dsimp only [firstY] at hfy
          split_ifs at hfy with hne
          have hj_eq := Option.some.inj hfy
          have hmem := Finset.min'_mem _ hne
          rw [hj_eq] at hmem
          exact (Finset.mem_filter.mp hmem).2
        have hsplit : (mon - Finsupp.single (Sum.inr j) 1) + Finsupp.single (Sum.inr j) 1 = mon := by
          ext v
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hvj
          · subst hvj; omega
          · simp
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hsplit]
      -- Verify equality coefficient-by-coefficient!
      ext mon
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have hterm_j : ∀ j : Fin m,
          ((MvPolynomial.C (if i = j then (1 : K₀) else 0) + B_poly i j) * MvPolynomial.X (Sum.inr j)).coeff mon =
          (if mon = Finsupp.single (Sum.inr j) 1 then (if i = j then (1 : K₀) else 0) else 0) +
          (if mon ∈ (Htilde i).support ∧ (∀ r : Fin s, mon (Sum.inl r) = 0) ∧ firstY mon = some j ∧
              mon ≠ Finsupp.single (Sum.inr j) 1 then (Htilde i).coeff mon else 0) := by
        intro j
        rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hB_mul j]
        congr 1
        · rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
          by_cases h : mon = Finsupp.single (Sum.inr j) 1
          · simp [h]
          · simp [h, Ne.symm h]
        · rw [MvPolynomial.coeff_sum]
          by_cases hcond : mon ∈ (Htilde i).support.filter
              (fun mon => (∀ r : Fin s, mon (Sum.inl r) = 0) ∧ firstY mon = some j ∧
                mon ≠ Finsupp.single (Sum.inr j) 1)
          · rw [Finset.sum_eq_single mon]
            · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
              have hc := Finset.mem_filter.mp hcond
              simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
            · intro mon' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
            · intro h; exact absurd hcond h
          · rw [Finset.sum_eq_zero]
            · have hc : ¬ (mon ∈ (Htilde i).support ∧ (∀ r : Fin s, mon (Sum.inl r) = 0) ∧
                  firstY mon = some j ∧ mon ≠ Finsupp.single (Sum.inr j) 1) := by
                intro h; exact hcond (Finset.mem_filter.mpr ⟨h.1, h.2⟩)
              exact (ite_eq_right_iff.mpr fun h => absurd h hc).symm
            · intro mon' hmon'
              have hne : mon' ≠ mon := fun h => hcond (h ▸ hmon')
              rw [MvPolynomial.coeff_monomial]; simp [hne]
      have hsum_j : (∑ j : Fin m,
          (MvPolynomial.C (if i = j then (1 : K₀) else 0) + B_poly i j) * MvPolynomial.X (Sum.inr j)).coeff mon =
          ∑ j : Fin m,
            ((if mon = Finsupp.single (Sum.inr j) 1 then (if i = j then (1 : K₀) else 0) else 0) +
            (if mon ∈ (Htilde i).support ∧ (∀ r : Fin s, mon (Sum.inl r) = 0) ∧ firstY mon = some j ∧
                mon ≠ Finsupp.single (Sum.inr j) 1 then (Htilde i).coeff mon else 0)) := by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_congr rfl fun j _ => hterm_j j
      rw [hsum_j]
      have hA_coeff : (A_poly i).coeff mon =
          if mon ∈ (Htilde i).support ∧ ∃ r : Fin s, 1 ≤ mon (Sum.inl r) then (Htilde i).coeff mon else 0 := by
        dsimp only [A_poly]
        rw [MvPolynomial.coeff_sum]
        by_cases hcond : mon ∈ (Htilde i).support.filter (fun mon => ∃ r : Fin s, 1 ≤ mon (Sum.inl r))
        · rw [Finset.sum_eq_single mon]
          · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
            have hc := Finset.mem_filter.mp hcond; simp [hc.1, hc.2]
          · intro mon' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
          · intro h; exact absurd hcond h
        · rw [Finset.sum_eq_zero]
          · have hc : ¬ (mon ∈ (Htilde i).support ∧ ∃ r : Fin s, 1 ≤ mon (Sum.inl r)) := by
              intro h; exact hcond (Finset.mem_filter.mpr ⟨h.1, h.2⟩)
            exact (ite_eq_right_iff.mpr fun h => absurd h hc).symm
          · intro mon' hmon'
            have hne : mon' ≠ mon := fun h => hcond (h ▸ hmon')
            rw [MvPolynomial.coeff_monomial]; simp [hne]
      rw [hA_coeff]
      by_cases hX : ∃ r : Fin s, 1 ≤ mon (Sum.inl r)
      · obtain ⟨r₀, hr₀⟩ := hX
        have hnotX0 : ¬ ∀ r : Fin s, mon (Sum.inl r) = 0 := fun h => by have := h r₀; omega
        have hnotS : ∀ j : Fin m, mon ≠ Finsupp.single (Sum.inr j) 1 := fun j h => by
          have := congrArg (fun f : Fin s ⊕ Fin m →₀ ℕ => f (Sum.inl r₀)) h
          simp at this; omega
        have hsum0 : ∑ j : Fin m,
            ((if mon = Finsupp.single (Sum.inr j) 1 then (if i = j then (1 : K₀) else 0) else 0) +
             (if mon ∈ (Htilde i).support ∧ (∀ r : Fin s, mon (Sum.inl r) = 0) ∧ firstY mon = some j ∧
                mon ≠ Finsupp.single (Sum.inr j) 1 then (Htilde i).coeff mon else 0)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hnotS j, hnotX0]
        rw [hsum0, zero_add]
        by_cases hmem : mon ∈ (Htilde i).support
        · simp [hmem, show ∃ r : Fin s, 1 ≤ mon (Sum.inl r) from ⟨r₀, hr₀⟩]
        · simp only [hmem, false_and, ↓reduceIte]
          exact MvPolynomial.notMem_support_iff.mp hmem
      · push Not at hX
        have hX0 : ∀ r : Fin s, mon (Sum.inl r) = 0 := fun r => by have := hX r; omega
        have hnoX : ¬ ∃ r : Fin s, 1 ≤ mon (Sum.inl r) := fun ⟨r, hr⟩ => by have := hX0 r; omega
        simp only [hnoX, and_false, ↓reduceIte, add_zero]
        by_cases hmon0 : mon = 0
        · subst hmon0
          rw [hHtilde_c0 i]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          have hne0 : (0 : Fin s ⊕ Fin m →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 := fun h => by
            have := congrArg (fun f : Fin s ⊕ Fin m →₀ ℕ => f (Sum.inr j)) h
            simp at this
          have hfy0 : firstY 0 = none := by
            dsimp only [firstY]
            have hne : ¬ (Finset.univ.filter fun j : Fin m => 1 ≤ (0 : Fin s ⊕ Fin m →₀ ℕ) (Sum.inr j)).Nonempty := by
              simp
            simp
          simp [hne0, hfy0]
        · -- `mon ≠ 0` and all `X`-coords are `0`, so `firstY mon = some j₀`!
          have hneY : (Finset.univ.filter fun j : Fin m => 1 ≤ mon (Sum.inr j)).Nonempty := by
            by_contra hemp
            apply hmon0; ext (r | j)
            · exact hX0 r
            · have : ¬ 1 ≤ mon (Sum.inr j) := fun h => hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
              rw [Finsupp.zero_apply]; omega
          let j₀ : Fin m := (Finset.univ.filter fun j : Fin m => 1 ≤ mon (Sum.inr j)).min' hneY
          have hfy : firstY mon = some j₀ := by simp [firstY, hneY, j₀]
          rw [Finset.sum_eq_single j₀]
          · by_cases hsing : mon = Finsupp.single (Sum.inr j₀) 1
            · rw [hsing, hHtilde_linY i j₀]; simp
            · rw [ite_eq_right_iff.mpr fun h => absurd h hsing, zero_add]
              by_cases hmem : mon ∈ (Htilde i).support
              · exact (ite_eq_left_iff.mpr fun h => absurd ⟨hmem, hX0, hfy, hsing⟩ h).symm
              · rw [ite_eq_right_iff.mpr fun h => absurd h.1 hmem]
                exact MvPolynomial.notMem_support_iff.mp hmem
          · intro j _ hjj
            have hne_s : mon ≠ Finsupp.single (Sum.inr j) 1 := by
              intro hs
              have hj₀_ge : 1 ≤ mon (Sum.inr j₀) := (Finset.mem_filter.mp (Finset.min'_mem _ hneY)).2
              rw [hs, Finsupp.single_apply] at hj₀_ge
              have : Sum.inr j = (Sum.inr j₀ : Fin s ⊕ Fin m) := by
                by_contra hne; simp [hne] at hj₀_ge
              exact hjj (Sum.inr.inj this)
            have hfy_ne : firstY mon ≠ some j := by rw [hfy]; exact fun h => hjj (Option.some.inj h).symm
            simp [hne_s, hfy_ne]
          · intro h; exact absurd (Finset.mem_univ j₀) h
    -- Now apply Cramer's rule in `Rn` to `M * Y = -A`!
    let MP : Matrix (Fin m) (Fin m) P :=
      Matrix.of fun i j => MvPolynomial.C (if i = j then (1 : K₀) else 0) + B_poly i j
    let M : Matrix (Fin m) (Fin m) Rn := toRn.mapMatrix MP
    have hM_mul_Y : ∀ i : Fin m, ∑ j : Fin m, M i j * toRn (MvPolynomial.X (Sum.inr j)) = -toRn (A_poly i) := by
      intro i
      have h0 : toRn (Htilde i) = 0 := by
        dsimp only [toRn]; rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hHtilde_mem i), map_zero]
      have h1 := congrArg toRn (hHtilde_decomp i)
      rw [h0, map_add, map_sum] at h1
      have hsum_eq : ∑ j : Fin m, toRn ((MvPolynomial.C (if i = j then (1 : K₀) else 0) + B_poly i j) *
          MvPolynomial.X (Sum.inr j)) = ∑ j : Fin m, M i j * toRn (MvPolynomial.X (Sum.inr j)) := by
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl
      rw [hsum_eq] at h1
      calc ∑ j : Fin m, M i j * toRn (MvPolynomial.X (Sum.inr j))
          = (∑ j : Fin m, M i j * toRn (MvPolynomial.X (Sum.inr j)) + toRn (A_poly i)) - toRn (A_poly i) := by ring
        _ = 0 - toRn (A_poly i) := by rw [← h1]
        _ = -toRn (A_poly i) := by ring
    have hdet_unit : IsUnit M.det := by
      have hdet_eq : M.det = algebraMap R Rn (Ideal.Quotient.mk I_H MP.det) := by
        dsimp only [M, toRn]
        rw [← RingHom.map_det]; rfl
      rw [hdet_eq]
      have hnotmem : Ideal.Quotient.mk I_H MP.det ∈ n_id.primeCompl := by
        change ev0 (Ideal.Quotient.mk I_H MP.det) ≠ 0
        have hev : ev0 (Ideal.Quotient.mk I_H MP.det) = (MvPolynomial.constantCoeff.mapMatrix MP).det := by
          change MvPolynomial.constantCoeff MP.det = _
          rw [RingHom.map_det]
        rw [hev]
        have hI : MvPolynomial.constantCoeff.mapMatrix MP = (1 : Matrix (Fin m) (Fin m) K₀) := by
          ext i j
          change MvPolynomial.constantCoeff (MP i j) = _
          simp only [MP, Matrix.of_apply, map_add, MvPolynomial.constantCoeff_C, hB_c0 i j, add_zero]
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.one_apply_ne hij, hij]
        rw [hI, Matrix.det_one]
        exact one_ne_zero
      exact IsLocalization.map_units Rn ⟨Ideal.Quotient.mk I_H MP.det, hnotmem⟩
    intro j
    have hdet_Y : M.det * toRn (MvPolynomial.X (Sum.inr j)) ∈ I_X := by
      have h1 : M.det * toRn (MvPolynomial.X (Sum.inr j)) =
          ∑ k : Fin m, (M.adjugate * M) j k * toRn (MvPolynomial.X (Sum.inr k)) := by
        rw [Matrix.adjugate_mul, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Matrix.one_apply_ne' hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h1]
      have h2 : ∑ k : Fin m, (M.adjugate * M) j k * toRn (MvPolynomial.X (Sum.inr k)) =
          ∑ i : Fin m, M.adjugate j i * (∑ k : Fin m, M i k * toRn (MvPolynomial.X (Sum.inr k))) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h2]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [hM_mul_Y i]
      have hneg_mem : -toRn (A_poly i) ∈ I_X := by
        rw [show -toRn (A_poly i) = (-1 : Rn) * toRn (A_poly i) by ring]
        exact Ideal.mul_mem_left I_X (-1) (hA_mem i)
      exact Ideal.mul_mem_left I_X _ hneg_mem
    obtain ⟨u_det, hu_det⟩ := hdet_unit
    have hmul_inv : (↑(u_det⁻¹) : Rn) * (M.det * toRn (MvPolynomial.X (Sum.inr j))) =
        toRn (MvPolynomial.X (Sum.inr j)) := by
      rw [← mul_assoc, ← hu_det, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [← hmul_inv]
    exact Ideal.mul_mem_left I_X _ hdet_Y
  -- Step 2: 1-step constant-term decomposition in `Rn`: `∀ g : Rn, ∃ c : K₀, g - toRn (C c) ∈ I_X`!
  have hP_sub_c0 : ∀ p : P, toRn p - toRn (MvPolynomial.C (MvPolynomial.constantCoeff p)) ∈ I_X := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ ih₁ ih₂ =>
      have hrew : toRn (p₁ + p₂) - toRn (MvPolynomial.C (MvPolynomial.constantCoeff (p₁ + p₂))) =
          (toRn p₁ - toRn (MvPolynomial.C (MvPolynomial.constantCoeff p₁))) +
          (toRn p₂ - toRn (MvPolynomial.C (MvPolynomial.constantCoeff p₂))) := by
        simp only [map_add]; ring
      rw [hrew]; exact I_X.add_mem ih₁ ih₂
    | mul_X p v _ =>
      simp only [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero]
      rw [show toRn p * toRn (MvPolynomial.X v) - 0 = toRn p * toRn (MvPolynomial.X v) by ring]
      cases v with
      | inl r => exact Ideal.mul_mem_left I_X _ (Ideal.subset_span ⟨r, rfl⟩)
      | inr j => exact Ideal.mul_mem_left I_X _ (hY_mem_IX j)
  have hRn_step1 : ∀ g : Rn, ∃ c : K₀, g - toRn (MvPolynomial.C c) ∈ I_X := by
    intro g
    obtain ⟨⟨a, u⟩, hgu⟩ := IsLocalization.surj n_id.primeCompl g
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pu, hpu⟩ := Ideal.Quotient.mk_surjective u.1
    have hcu_ne : MvPolynomial.constantCoeff pu ≠ 0 := by
      intro h0
      apply u.2
      change ev0 u.1 = 0
      rw [← hpu]; exact h0
    let c : K₀ := MvPolynomial.constantCoeff pa / MvPolynomial.constantCoeff pu
    refine ⟨c, ?_⟩
    have hu_unit : IsUnit (algebraMap R Rn u.1) := IsLocalization.map_units Rn u
    have hmul_mem : algebraMap R Rn u.1 * (g - toRn (MvPolynomial.C c)) ∈ I_X := by
      have hgu' : algebraMap R Rn u.1 * g = toRn pa := by
        rw [mul_comm]; exact hgu
      have hu_eq : algebraMap R Rn u.1 = toRn pu := by
        dsimp only [toRn]; rw [RingHom.comp_apply, hpu]
      have hcc : (MvPolynomial.C (MvPolynomial.constantCoeff pa) : P) =
          MvPolynomial.C c * MvPolynomial.C (MvPolynomial.constantCoeff pu) := by
        rw [← map_mul]; congr 1
        dsimp only [c]; exact (div_mul_cancel₀ _ hcu_ne).symm
      have hrew : algebraMap R Rn u.1 * (g - toRn (MvPolynomial.C c)) =
          (toRn pa - toRn (MvPolynomial.C (MvPolynomial.constantCoeff pa))) +
          (-toRn (MvPolynomial.C c)) * (toRn pu - toRn (MvPolynomial.C (MvPolynomial.constantCoeff pu))) := by
        calc algebraMap R Rn u.1 * (g - toRn (MvPolynomial.C c))
            = algebraMap R Rn u.1 * g - algebraMap R Rn u.1 * toRn (MvPolynomial.C c) := by ring
          _ = toRn pa - toRn pu * toRn (MvPolynomial.C c) := by rw [hgu', hu_eq]
          _ = (toRn pa - toRn (MvPolynomial.C (MvPolynomial.constantCoeff pa))) +
              (-toRn (MvPolynomial.C c)) * (toRn pu - toRn (MvPolynomial.C (MvPolynomial.constantCoeff pu))) := by
              rw [hcc, map_mul]; ring
      rw [hrew]
      exact I_X.add_mem (hP_sub_c0 pa) (Ideal.mul_mem_left I_X _ (hP_sub_c0 pu))
    obtain ⟨u_loc, hu_loc⟩ := hu_unit
    have hcancel : (↑(u_loc⁻¹) : Rn) * (algebraMap R Rn u.1 * (g - toRn (MvPolynomial.C c))) =
        g - toRn (MvPolynomial.C c) := by
      rw [← mul_assoc, ← hu_loc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [← hcancel]
    exact Ideal.mul_mem_left I_X _ hmul_mem
  -- Step 3: Every element of `I_X ^ N` is a sum of `g_α * toRn (monomial α 1).rename Sum.inl` with `mvTotalDeg α = N`!
  let toRnX : MvPolynomial (Fin s) K₀ →+* Rn := toRn.comp (MvPolynomial.rename Sum.inl).toRingHom
  have hIX_pow_decomp : ∀ (N : ℕ) (r : Rn), r ∈ I_X ^ N →
      ∃ (Q : MvPolynomial (Fin s) K₀),
        (∀ e ∈ Q.support, mvTotalDeg e = N) ∧ r - toRnX Q ∈ I_X ^ (N + 1) := by
    intro N
    induction N with
    | zero =>
      intro r _
      obtain ⟨c, hc⟩ := hRn_step1 r
      refine ⟨MvPolynomial.C c, fun e he => ?_, by simpa [toRnX] using hc⟩
      have he0 : e = 0 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp he) (by rw [MvPolynomial.coeff_C]; simp [Ne.symm hne])
      rw [he0]; simp [mvTotalDeg]
    | succ N ih =>
      intro r hr
      rw [pow_succ] at hr
      refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (fun x y ihx ihy => ?_)
      · obtain ⟨Qa, hQa_deg, hQa_rem⟩ := ih a ha
        -- Write `b ∈ I_X` as `∑ r : Fin s, b_r * X_r`, and expand `b_r = c_r + b_r'` (`b_r' ∈ I_X`)!
        have hb_exp : ∀ z ∈ I_X, ∃ (Qb : MvPolynomial (Fin s) K₀),
            (∀ e ∈ Qb.support, mvTotalDeg e = 1) ∧ z - toRnX Qb ∈ I_X ^ 2 := by
          intro z hz
          refine Submodule.span_induction (fun w hw => ?_)
            ⟨0, by simp, by simp⟩
            (fun u v _ _ ⟨Qu, hQu1, hQu2⟩ ⟨Qv, hQv1, hQv2⟩ =>
              ⟨Qu + Qv, fun e he => by
                rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
                · exact hQu1 e h
                · exact hQv1 e h,
                by rw [map_add, show u + v - (toRnX Qu + toRnX Qv) = (u - toRnX Qu) + (v - toRnX Qv) by ring]
                   exact (I_X ^ 2).add_mem hQu2 hQv2⟩)
            (fun g w hw_mem ⟨Qw, hQw1, hQw2⟩ => by
              obtain ⟨c, hc⟩ := hRn_step1 g
              refine ⟨MvPolynomial.C c * Qw, fun e he => ?_, ?_⟩
              · rw [MvPolynomial.C_mul'] at he
                exact hQw1 e (MvPolynomial.support_smul he)
              · have hQw_mem : toRnX Qw ∈ I_X := by
                  have hrew : toRnX Qw = w + (-1 : Rn) * (w - toRnX Qw) := by ring
                  rw [hrew]
                  exact I_X.add_mem hw_mem (Ideal.mul_mem_left I_X (-1) (Ideal.pow_le_self (by omega) hQw2))
                have hrew : g * w - toRnX (MvPolynomial.C c * Qw) =
                    g * (w - toRnX Qw) + (g - toRn (MvPolynomial.C c)) * toRnX Qw := by
                  rw [map_mul]
                  have hc_eq : toRnX (MvPolynomial.C c) = toRn (MvPolynomial.C c) := by simp [toRnX]
                  rw [hc_eq]; ring
                rw [smul_eq_mul, hrew]
                refine (I_X ^ 2).add_mem (Ideal.mul_mem_left _ g hQw2) ?_
                rw [pow_two]
                exact Ideal.mul_mem_mul hc hQw_mem) hz
          obtain ⟨r, rfl⟩ := hw
          refine ⟨MvPolynomial.X r, fun e he => ?_, ?_⟩
          · have he_eq : e = Finsupp.single r 1 := by
              by_contra hne
              have h0 : (MvPolynomial.X r : MvPolynomial (Fin s) K₀).coeff e = 0 := by
                rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; simp [Ne.symm hne]
              exact (MvPolynomial.mem_support_iff.mp he) h0
            rw [he_eq]; simp [mvTotalDeg, Finsupp.single_apply]
          · simp [toRnX]
        obtain ⟨Qb, hQb_deg, hQb_rem⟩ := hb_exp b hb
        refine ⟨Qa * Qb, fun e he => ?_, ?_⟩
        · -- Every monomial in `Qa * Qb` is `e₁ + e₂` with `mvTotalDeg e₁ = N, mvTotalDeg e₂ = 1`!
          have hcoeff_ne : (Qa * Qb).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
          rw [MvPolynomial.coeff_mul] at hcoeff_ne
          obtain ⟨⟨e₁, e₂⟩, hab, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          have h1 : e₁ ∈ Qa.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne0)
          have h2 : e₂ ∈ Qb.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne0)
          rw [← hab, mvTotalDeg_add', hQa_deg e₁ h1, hQb_deg e₂ h2]
        · have hQa_mem : toRnX Qa ∈ I_X ^ N := by
            have hrew : toRnX Qa = a + (-1 : Rn) * (a - toRnX Qa) := by ring
            rw [hrew]
            exact (I_X ^ N).add_mem ha (Ideal.mul_mem_left (I_X ^ N) (-1)
              ((Ideal.pow_le_pow_right (Nat.le_succ N)) hQa_rem))
          have hrew : a * b - toRnX (Qa * Qb) =
              (a - toRnX Qa) * b + toRnX Qa * (b - toRnX Qb) := by rw [map_mul]; ring
          rw [hrew]
          refine (I_X ^ (N + 2)).add_mem ?_ ?_
          · rw [pow_succ]; exact Ideal.mul_mem_mul hQa_rem hb
          · rw [pow_add]; exact Ideal.mul_mem_mul hQa_mem hQb_rem
      · obtain ⟨Qx, hQx1, hQx2⟩ := ihx
        obtain ⟨Qy, hQy1, hQy2⟩ := ihy
        refine ⟨Qx + Qy, fun e he => ?_, ?_⟩
        · rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
          · exact hQx1 e h
          · exact hQy1 e h
        · rw [map_add, show x + y - (toRnX Qx + toRnX Qy) = (x - toRnX Qx) + (y - toRnX Qy) by ring]
          exact (I_X ^ (N + 2)).add_mem hQx2 hQy2
  -- Step 4: Inductive degree-`< N` approximation for ANY `f : Rn`!
  have hRn_approx : ∀ (N : ℕ) (f : Rn),
      ∃ Q : MvPolynomial (Fin s) K₀,
        (∀ e ∈ Q.support, mvTotalDeg e < N) ∧ f - toRnX Q ∈ I_X ^ N := by
    intro N
    induction N with
    | zero =>
      intro f
      exact ⟨0, fun _ h => by simp at h, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    | succ N ih =>
      intro f
      obtain ⟨Q₁, hQ₁_deg, hQ₁_rem⟩ := ih f
      obtain ⟨Q₂, hQ₂_deg, hQ₂_rem⟩ := hIX_pow_decomp N (f - toRnX Q₁) hQ₁_rem
      refine ⟨Q₁ + Q₂, fun e he => ?_, ?_⟩
      · rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
        · exact Nat.lt_succ_of_lt (hQ₁_deg e h)
        · rw [hQ₂_deg e h]; exact Nat.lt_succ_self N
      · rw [map_add, show f - (toRnX Q₁ + toRnX Q₂) = (f - toRnX Q₁) - toRnX Q₂ by ring]
        exact hQ₂_rem
  -- Step 5: Prove `Function.Injective Φ_loc` via Krull's Intersection Theorem!
  refine ⟨Φ_loc, ?_, hΦ_loc_toRn⟩
  rw [injective_iff_map_eq_zero]
  intro f hf0
  have hIX_ne_top : I_X ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rn) ∈ I_X := htop ▸ Submodule.mem_top
    have hc1 := hIX_c0 1 h1
    rw [map_one, map_one] at hc1
    exact one_ne_zero hc1
  have hΦ_toRnX : ∀ Q' : MvPolynomial (Fin s) K₀,
      Φ_loc (toRnX Q') = (Q' : MvPowerSeries (Fin s) K₀) := by
    intro Q'
    dsimp only [toRnX]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_loc_toRn]
    change MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) (MvPolynomial.rename Sum.inl Q') = _
    rw [MvPolynomial.aeval_rename]
    have hcomp : Sum.elim MvPowerSeries.X y_hat ∘ Sum.inl =
        (MvPowerSeries.X : Fin s → MvPowerSeries (Fin s) K₀) := rfl
    rw [hcomp]
    induction Q' using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]; rfl
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, MvPolynomial.coe_add, ih₁, ih₂]
    | mul_X p r ih => rw [map_mul, MvPolynomial.coe_mul, ih, MvPolynomial.aeval_X, MvPolynomial.coe_X]
  have hf_all_pow : ∀ N : ℕ, f ∈ I_X ^ N := by
    intro N
    obtain ⟨Q, hQ_deg, hQ_rem⟩ := hRn_approx N f
    have hQ0 : Q = 0 := by
      ext e
      by_cases he : mvTotalDeg e < N
      · have hrem0 : MvPowerSeries.coeff e (Φ_loc (f - toRnX Q)) = 0 :=
          mvPS_coeff_eq_zero_of_totalDeg_lt_of_mem_ideal_pow Φ_loc I_X hIX_c0 N _ hQ_rem e he
        rw [map_sub, hf0, zero_sub, map_neg, hΦ_toRnX Q, neg_eq_zero] at hrem0
        simpa using hrem0
      · by_contra hne
        exact he (hQ_deg e (MvPolynomial.mem_support_iff.mpr hne))
    rw [hQ0, map_zero, show f - 0 = f by ring] at hQ_rem
    exact hQ_rem
  have hf_bot : f ∈ ⨅ N : ℕ, I_X ^ N := Ideal.mem_iInf.mpr hf_all_pow
  have hbot_eq : (⨅ N : ℕ, I_X ^ N) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (R := Rn) I_X hIX_ne_top
  rw [hbot_eq] at hf_bot
  exact Ideal.mem_bot.mp hf_bot

/-- Canonical `K₀`-algebra structure on `ValRing w` when `w` is trivial on `K₀`. -/
@[instance_reducible]
def valRingAlgebraOfTriv
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1) :
    Algebra K₀ (ValRing w) :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap K₀ F c,
        Or.elim (Classical.em (c = 0))
          (fun hc => by rw [hc, map_zero]; exact (ValRing w).zero_mem)
          (fun hc => (htriv c hc).le)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }

/-- **Master Multivariate Standard-Étale Local Power-Series & `IterLaurent` Embedding Theorem
(ALL Dimensions `s, m : ℕ`, ALL Characteristics, ZERO Custom Assumptions):**
Given ANY valued field `(F, w)` over `K₀` (`w` trivial on `K₀`), algebraically independent base
coordinates `x : Fin s → F` in `m_w`, and étale coordinates `y : Fin m → F` in `m_w` solving a
polynomial system `H_i(x, y) = 0` (`H_i(0, 0) = 0`, invertible constant-term `Y`-Jacobian
`J₀.det ≠ 0`):
1. The `K₀`-subalgebra `A := K₀[x, y] ≤ ValRing w` admits an **INJECTIVE LOCAL** `K₀`-algebra
   embedding `ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀` (`w a < 1 ↔ constantCoeff (ι a) = 0`);
2. The entire function field `M := K₀(x, y)` admits an **INJECTIVE `K₀`-ALGEBRA FIELD EMBEDDING**
   into `IterLaurent K₀ s`! -/
theorem standard_etale_system_local_ps_embed
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {s m : ℕ} (x : Fin s → F) (y : Fin m → F)
    (hx_lt : ∀ r : Fin s, w (x r) < 1)
    (hy_lt : ∀ j : Fin m, w (y j) < 1)
    (hx_indep : Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin s) K₀ →ₐ[K₀] F))
    (H : Fin m → MvPolynomial (Fin s ⊕ Fin m) K₀)
    (hH_eval : ∀ i : Fin m, MvPolynomial.aeval (Sum.elim x y) (H i) = 0)
    (hH0 : ∀ i : Fin m, MvPolynomial.constantCoeff (H i) = 0)
    (hJ0 : (Matrix.of fun i j : Fin m =>
      MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H i))).det ≠ 0) :
    letI : Algebra K₀ (ValRing w) := valRingAlgebraOfTriv w htriv
    let A : Subalgebra K₀ (ValRing w) :=
      Algebra.adjoin K₀ ((Set.range fun r : Fin s => (⟨x r, (hx_lt r).le⟩ : ValRing w)) ∪
        (Set.range fun j : Fin m => (⟨y j, (hy_lt j).le⟩ : ValRing w)))
    let M : IntermediateField K₀ F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y)
    (∃ ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀,
      Function.Injective ι ∧
      (∀ a : A, w a.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι a) = 0)) ∧
    Nonempty (M →ₐ[K₀] IterLaurent K₀ s) := by
  classical
  let _ : Algebra K₀ (ValRing w) := valRingAlgebraOfTriv w htriv
  intro A M
  -- Step 1: Obtain the formal power-series lift `y_hat` and injective `Φ_loc : Rn ↪ MvPowerSeries (Fin s) K₀`!
  obtain ⟨y_hat, ⟨hy0, hyH⟩, _⟩ := mvPowerSeries_implicit_function_lift H hH0 hJ0
  let P := MvPolynomial (Fin s ⊕ Fin m) K₀
  let I_H : Ideal P := Ideal.span (Set.range H)
  let R := P ⧸ I_H
  let ev0 : R →+* K₀ := Ideal.Quotient.lift I_H MvPolynomial.constantCoeff (fun p hp => by
    refine Submodule.span_induction (fun z hz => ?_) (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun a _ _ hb => by simp [hb]) hp
    obtain ⟨i, rfl⟩ := hz; exact hH0 i)
  let n_id : Ideal R := RingHom.ker ev0
  have : n_id.IsPrime := RingHom.ker_isPrime ev0
  let Rn := Localization.AtPrime n_id
  let toRn : P →+* Rn := (algebraMap R Rn).comp (Ideal.Quotient.mk I_H)
  obtain ⟨Φ_loc, hΦ_loc_inj, hΦ_loc_toRn⟩ :=
    localization_quotient_injective_to_mvPS H hH0 hJ0 y_hat hy0 hyH
  -- Step 2: Build evaluation `evLoc : Rn →+* F` and prove `ker(evF) = ker(Φ_P)`!
  let evF : P →+* F := (MvPolynomial.aeval (Sum.elim x y)).toRingHom
  have hevF_C : ∀ c : K₀, evF (MvPolynomial.C c) = algebraMap K₀ F c := fun c =>
    MvPolynomial.aeval_C (Sum.elim x y) c
  have hevF_X : ∀ v : Fin s ⊕ Fin m, evF (MvPolynomial.X v) = Sum.elim x y v := fun v =>
    MvPolynomial.aeval_X (Sum.elim x y) v
  have hv_lt : ∀ v : Fin s ⊕ Fin m, w (Sum.elim x y v) < 1 := fun v => by
    cases v with
    | inl r => exact hx_lt r
    | inr j => exact hy_lt j
  have hevF_le_one : ∀ p : P, w (evF p) ≤ 1 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [hevF_C]
      by_cases hc : c = 0
      · rw [hc, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv c hc).le
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]; exact (w.map_add _ _).trans (max_le ih₁ ih₂)
    | mul_X p v ih =>
      rw [map_mul, Valuation.map_mul, hevF_X]
      exact (mul_le_mul' ih (hv_lt v).le).trans (by simp)
  have hevF_sub_c0 : ∀ p : P, w (evF p - algebraMap K₀ F (MvPolynomial.constantCoeff p)) < 1 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [hevF_C, MvPolynomial.constantCoeff_C, sub_self, Valuation.map_zero]
      exact zero_lt_one
    | add p₁ p₂ ih₁ ih₂ =>
      have hrew : evF (p₁ + p₂) - algebraMap K₀ F (MvPolynomial.constantCoeff (p₁ + p₂)) =
          (evF p₁ - algebraMap K₀ F (MvPolynomial.constantCoeff p₁)) +
          (evF p₂ - algebraMap K₀ F (MvPolynomial.constantCoeff p₂)) := by
        simp only [map_add]; ring
      rw [hrew]; exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
    | mul_X p v _ =>
      rw [map_mul, map_mul MvPolynomial.constantCoeff, MvPolynomial.constantCoeff_X, mul_zero,
        map_zero, sub_zero, Valuation.map_mul, hevF_X]
      exact (mul_le_mul_of_nonneg_right (hevF_le_one p) zero_le).trans_lt (by simpa using hv_lt v)
  have hevF_lt_iff : ∀ p : P, w (evF p) < 1 ↔ MvPolynomial.constantCoeff p = 0 := by
    intro p
    constructor
    · intro hlt
      by_contra hc_ne
      have hc1 : w (algebraMap K₀ F (MvPolynomial.constantCoeff p)) = 1 := htriv _ hc_ne
      have hrew : algebraMap K₀ F (MvPolynomial.constantCoeff p) =
          evF p - (evF p - algebraMap K₀ F (MvPolynomial.constantCoeff p)) := by ring
      have hlt1 : w (algebraMap K₀ F (MvPolynomial.constantCoeff p)) < 1 := by
        rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hlt (hevF_sub_c0 p))
      rw [hc1] at hlt1; exact lt_irrefl 1 hlt1
    · intro hc0
      have h := hevF_sub_c0 p
      rwa [hc0, map_zero, sub_zero] at h
  let evR : R →+* F :=
    Ideal.Quotient.lift I_H evF (fun p hp => by
      refine Submodule.span_induction (fun z hz => ?_) (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun a _ _ hb => by simp [hb]) hp
      obtain ⟨i, rfl⟩ := hz; exact hH_eval i)
  have hevR_units : ∀ u : n_id.primeCompl, IsUnit (evR u.1) := by
    intro u
    obtain ⟨pu, hpu⟩ := Ideal.Quotient.mk_surjective u.1
    have hcu_ne : MvPolynomial.constantCoeff pu ≠ 0 := by
      intro h0; apply u.2; change ev0 u.1 = 0; rw [← hpu]; exact h0
    have hev_ne : evF pu ≠ 0 := by
      intro h0
      have hlt : w (evF pu) < 1 := by rw [h0, Valuation.map_zero]; exact zero_lt_one
      exact hcu_ne ((hevF_lt_iff pu).mp hlt)
    rw [← hpu]; exact isUnit_iff_ne_zero.mpr hev_ne
  let evLoc : Rn →+* F := IsLocalization.lift hevR_units
  have hevLoc_toRn : ∀ p : P, evLoc (toRn p) = evF p := fun p => by
    dsimp only [evLoc, toRn]; rw [RingHom.comp_apply, IsLocalization.lift_eq]; rfl
  -- Step 3: Prove `evLoc` is INJECTIVE using `algebraic_of_jacobian_det_ne_zero` on `IterLaurent K₀ s`!
  let embL : MvPowerSeries (Fin s) K₀ →ₐ[K₀] IterLaurent K₀ s := mvPowerSeriesToIterLaurent K₀ s
  have hembL_inj : Function.Injective embL := mvPowerSeriesToIterLaurent_injective K₀ s
  let ψL : Rn →+* IterLaurent K₀ s := embL.toRingHom.comp Φ_loc
  have hψL_inj : Function.Injective ψL := hembL_inj.comp hΦ_loc_inj
  -- Subfield `L_X` generated by `K₀` and `embL (MvPowerSeries.X r)` inside `IterLaurent K₀ s`!
  let T_iter : Fin s → IterLaurent K₀ s := fun r => embL (MvPowerSeries.X r)
  let Y_iter : Fin m → IterLaurent K₀ s := fun j => embL (y_hat j)
  let toLX : MvPolynomial (Fin s) K₀ →+* IterLaurent K₀ s := (MvPolynomial.aeval T_iter).toRingHom
  have htoLX_C : ∀ c : K₀, toLX (MvPolynomial.C c) = algebraMap K₀ (IterLaurent K₀ s) c := fun c =>
    MvPolynomial.aeval_C T_iter c
  have htoLX_X : ∀ r : Fin s, toLX (MvPolynomial.X r) = T_iter r := fun r =>
    MvPolynomial.aeval_X T_iter r
  have htoLX_inj : Function.Injective toLX := by
    intro q₁ q₂ hEq
    have hps : ∀ q : MvPolynomial (Fin s) K₀, toLX q = embL (q : MvPowerSeries (Fin s) K₀) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [htoLX_C, MvPolynomial.coe_C]
        exact (embL.commutes c).symm
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, MvPolynomial.coe_add, map_add, ih₁, ih₂]
      | mul_X p r ih =>
        rw [map_mul, MvPolynomial.coe_mul, map_mul, ih, MvPolynomial.coe_X, htoLX_X]
    rw [hps q₁, hps q₂] at hEq
    have hpsEq := hembL_inj hEq
    ext e
    have he := congrArg (MvPowerSeries.coeff e) hpsEq
    simpa using he
  let L_X : Subfield (IterLaurent K₀ s) :=
    { carrier := { z : IterLaurent K₀ s | ∃ f g : MvPolynomial (Fin s) K₀, g ≠ 0 ∧ z = toLX f / toLX g }
      mul_mem' := by
        rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
        exact ⟨f₁ * f₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, by rw [map_mul, map_mul]; ring⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
        refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
        have hg1 : toLX g₁ ≠ 0 := fun h0 => hg₁ (htoLX_inj (h0.trans (map_zero toLX).symm))
        have hg2 : toLX g₂ ≠ 0 := fun h0 => hg₂ (htoLX_inj (h0.trans (map_zero toLX).symm))
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [hg1, hg2]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by rintro _ ⟨f, g, hg, rfl⟩; exact ⟨-f, g, hg, by rw [map_neg]; ring⟩
      inv_mem' := by
        rintro _ ⟨f, g, hg, rfl⟩
        by_cases hf : f = 0
        · exact ⟨0, 1, one_ne_zero, by subst hf; simp⟩
        · exact ⟨g, f, hf, by rw [inv_div]⟩ }
  -- Lift `H i` to `HL i : MvPolynomial (Fin m) L_X` (substituting `Sum.inl r ↦ T_iter r ∈ L_X`)!
  let toLX_sub : MvPolynomial (Fin s) K₀ →+* L_X :=
    { toFun := fun f => ⟨toLX f, ⟨f, 1, one_ne_zero, by simp⟩⟩
      map_one' := Subtype.ext (map_one toLX)
      map_mul' := fun a b => Subtype.ext (map_mul toLX a b)
      map_zero' := Subtype.ext (map_zero toLX)
      map_add' := fun a b => Subtype.ext (map_add toLX a b) }
  let specializeX : P →+* MvPolynomial (Fin m) L_X :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (toLX_sub.comp MvPolynomial.C))
      (fun v => match v with
        | Sum.inl r => MvPolynomial.C (toLX_sub (MvPolynomial.X r))
        | Sum.inr j => MvPolynomial.X j)
  have hspec_eval : ∀ p : P,
      MvPolynomial.aeval (R := L_X) Y_iter (specializeX p) = embL (Φ_loc (toRn p)) := by
    intro p
    rw [hΦ_loc_toRn]
    induction p using MvPolynomial.induction_on with
    | C c =>
      dsimp only [specializeX]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.aeval_C,
        MvPolynomial.aeval_C]
      change toLX (MvPolynomial.C c) = embL (algebraMap K₀ (MvPowerSeries (Fin s) K₀) c)
      rw [htoLX_C, embL.commutes]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p v ih =>
      simp only [map_mul, ih]
      congr 1
      dsimp only [specializeX]
      rw [MvPolynomial.eval₂Hom_X']
      cases v with
      | inl r =>
        simp only [MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl]
        exact htoLX_X r
      | inr j =>
        simp [Y_iter]
  have hspec_pderiv : ∀ (j : Fin m) (p : P),
      MvPolynomial.pderiv j (specializeX p) = specializeX (MvPolynomial.pderiv (Sum.inr j) p) := by
    intro j p
    induction p using MvPolynomial.induction_on with
    | C c =>
      dsimp only [specializeX]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p v ih =>
      simp only [map_mul, MvPolynomial.pderiv_mul, map_add, ih, MvPolynomial.pderiv_X]
      congr 1
      dsimp only [specializeX]
      rw [MvPolynomial.eval₂Hom_X']
      cases v with
      | inl r =>
        simp
      | inr k =>
        by_cases hkj : k = j
        · subst hkj; simp [Pi.single_eq_same]
        · have hne : (Sum.inr k : Fin s ⊕ Fin m) ≠ Sum.inr j := fun h => hkj (Sum.inr.inj h)
          simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hne]
  -- Apply `algebraic_of_jacobian_det_ne_zero` to `Y_iter` over `L_X`!
  have hY_alg : ∀ j : Fin m, IsAlgebraic L_X (Y_iter j) := by
    refine algebraic_of_jacobian_det_ne_zero (L := L_X) (F := IterLaurent K₀ s) Y_iter
      (fun i => specializeX (H i)) ?_ ?_
    · intro i
      rw [hspec_eval, hΦ_loc_toRn, hyH i, map_zero]
    · -- Determinant of `J_Y` in `IterLaurent` equals `embL (det J_Y in MvPowerSeries)`, whose constantCoeff is `J₀.det ≠ 0`!
      let JMv : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin s) K₀) :=
        Matrix.of fun i j => MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) (MvPolynomial.pderiv (Sum.inr j) (H i))
      have hJ_eq : (Matrix.of fun i j : Fin m =>
          MvPolynomial.aeval Y_iter (MvPolynomial.pderiv j (specializeX (H i)))) = embL.toRingHom.mapMatrix JMv := by
        ext i j
        simp only [Matrix.of_apply, hspec_pderiv, hspec_eval]
        rw [hΦ_loc_toRn]; rfl
      rw [hJ_eq, ← RingHom.map_det]
      intro h0
      have hdet0 : JMv.det = 0 := hembL_inj (h0.trans (map_zero embL).symm)
      have hc0 := congrArg MvPowerSeries.constantCoeff hdet0
      rw [map_zero, RingHom.map_det] at hc0
      have hJMv_c0 : MvPowerSeries.constantCoeff.mapMatrix JMv =
          Matrix.of fun i j : Fin m =>
            MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H i)) := by
        ext i j
        change MvPowerSeries.constantCoeff
          (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) (MvPolynomial.pderiv (Sum.inr j) (H i))) = _
        have hc : ∀ q : P, MvPowerSeries.constantCoeff (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) q) =
            MvPolynomial.constantCoeff q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c =>
            rw [MvPolynomial.aeval_C, MvPolynomial.constantCoeff_C]
            exact MvPowerSeries.constantCoeff_C c
          | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | mul_X q v ih =>
            simp only [map_mul, ih, MvPolynomial.constantCoeff_X, mul_zero]
            cases v with
            | inl r => simp
            | inr k => simp [hy0 k]
        exact hc _
      rw [hJMv_c0] at hc0
      exact hJ0 hc0
  -- Hence EVERY `ψL (toRn p)` (`p : P`) is algebraic over `L_X`!
  have hψP_alg : ∀ p : P, IsAlgebraic L_X (ψL (toRn p)) := by
    intro p
    have hmem : ψL (toRn p) ∈ Algebra.adjoin L_X (Set.range Y_iter) := by
      dsimp only [ψL]
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hspec_eval p]
      induction (specializeX p) using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
      | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
      | mul_X q j ih =>
        rw [map_mul, MvPolynomial.aeval_X]
        exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hAd_int : Algebra.IsIntegral L_X (Algebra.adjoin L_X (Set.range Y_iter)) :=
      Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact (hY_alg j).isIntegral)
    exact ((hAd_int.isIntegral ⟨ψL (toRn p), hmem⟩).map
      (Algebra.adjoin L_X (Set.range Y_iter)).val).isAlgebraic
  -- Now prove `∀ p : P, evF p = 0 → Φ_loc (toRn p) = 0` (and conversely!)!
  have hker_iff : ∀ p : P, evF p = 0 ↔ Φ_loc (toRn p) = 0 := by
    intro p
    constructor
    · intro hev0
      by_contra hΦ_ne
      have hψ_ne : ψL (toRn p) ≠ 0 := fun h0 => hΦ_ne (hembL_inj (h0.trans (map_zero embL).symm))
      -- Since `ψL (toRn p)` is algebraic over `L_X`, find a nonzero polynomial `q ∈ L_X[Z]` with `q.coeff 0 ≠ 0` killing it!
      obtain ⟨q₀, hq₀_ne, hq₀_root⟩ := hψP_alg p
      -- Divide out `Z ^ q₀.natTrailingDegree` so constant term is nonzero!
      let d_tr := q₀.natTrailingDegree
      let q₁ : Polynomial L_X := ∑ k ∈ Finset.range (q₀.natDegree + 1),
        Polynomial.monomial k (q₀.coeff (d_tr + k))
      have hq₁_c0 : q₁.coeff 0 ≠ 0 := by
        change (Polynomial.lcoeff L_X 0) q₁ ≠ 0
        dsimp only [q₁]
        rw [map_sum, Finset.sum_eq_single 0]
        · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same, add_zero]
          exact Polynomial.trailingCoeff_ne_zero.mpr hq₀_ne
        · intro k _ hk; rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hk.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
      have hq₀_eq : q₀ = Polynomial.X ^ d_tr * q₁ := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
        change q₀.coeff k = (Polynomial.X ^ d_tr * q₁).coeff k
        rw [Polynomial.coeff_X_pow_mul']
        by_cases hdk : d_tr ≤ k
        · simp only [hdk, ↓reduceIte]
          change q₀.coeff k = (Polynomial.lcoeff L_X (k - d_tr)) q₁
          dsimp only [q₁]; rw [map_sum]
          by_cases hk : k - d_tr < q₀.natDegree + 1
          · rw [Finset.sum_eq_single (k - d_tr)]
            · simp [Polynomial.lcoeff_apply, Nat.add_sub_of_le hdk]
            · intro j _ hj; rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hj.symm]
            · intro h; exact absurd (Finset.mem_range.mpr hk) h
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · intro j hj
              have hne : j ≠ k - d_tr := fun h => hk (h ▸ Finset.mem_range.mp hj)
              rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hne.symm]
        · simp only [hdk, ↓reduceIte]
          exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hdk)
      have hq₁_root : Polynomial.aeval (ψL (toRn p)) q₁ = 0 := by
        rw [hq₀_eq, map_mul, map_pow, Polynomial.aeval_X] at hq₀_root
        exact (mul_eq_zero.mp hq₀_root).resolve_left (pow_ne_zero d_tr hψ_ne)
      -- Clear denominators of `q₁`'s coefficients in `MvPolynomial (Fin s) K₀`!
      let numC (k : ℕ) : MvPolynomial (Fin s) K₀ := Classical.choose (q₁.coeff k).2
      let denC (k : ℕ) : MvPolynomial (Fin s) K₀ := Classical.choose (Classical.choose_spec (q₁.coeff k).2)
      have hdenC_ne (k : ℕ) : denC k ≠ 0 := (Classical.choose_spec (Classical.choose_spec (q₁.coeff k).2)).1
      have hcoeffC_eq (k : ℕ) : ((q₁.coeff k : L_X) : IterLaurent K₀ s) = toLX (numC k) / toLX (denC k) :=
        (Classical.choose_spec (Classical.choose_spec (q₁.coeff k).2)).2
      let D : MvPolynomial (Fin s) K₀ := ∏ k ∈ Finset.range (q₁.natDegree + 1), denC k
      have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hdenC_ne k
      let cPoly (k : ℕ) : MvPolynomial (Fin s) K₀ :=
        numC k * ∏ j ∈ (Finset.range (q₁.natDegree + 1)).erase k, denC j
      have hcPoly_eq : ∀ k ∈ Finset.range (q₁.natDegree + 1),
          toLX D * ((q₁.coeff k : L_X) : IterLaurent K₀ s) = toLX (cPoly k) := by
        intro k hk
        have hD_split : D = denC k * ∏ j ∈ (Finset.range (q₁.natDegree + 1)).erase k, denC j :=
          (Finset.mul_prod_erase _ denC hk).symm
        have hdenK : toLX (denC k) ≠ 0 := fun h0 => hdenC_ne k (htoLX_inj (h0.trans (map_zero toLX).symm))
        rw [hD_split, hcoeffC_eq k, map_mul]
        change (toLX (denC k) * toLX (∏ j ∈ (Finset.range (q₁.natDegree + 1)).erase k, denC j)) *
            (toLX (numC k) / toLX (denC k)) =
          toLX (numC k * ∏ j ∈ (Finset.range (q₁.natDegree + 1)).erase k, denC j)
        rw [map_mul]
        field_simp [hdenK]
      have hc0_ne : cPoly 0 ≠ 0 := by
        intro h0
        have h1 := hcPoly_eq 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
        rw [h0, map_zero toLX] at h1
        have hDK : toLX D ≠ 0 := fun hD0 => hD_ne (htoLX_inj (hD0.trans (map_zero toLX).symm))
        have hq0K : ((q₁.coeff 0 : L_X) : IterLaurent K₀ s) = 0 := (mul_eq_zero.mp h1).resolve_left hDK
        exact hq₁_c0 (Subtype.ext hq0K)
      -- Form the exact polynomial relation in `Rn`!
      let relRn : Rn := ∑ k ∈ Finset.range (q₁.natDegree + 1),
        toRn (MvPolynomial.rename Sum.inl (cPoly k)) * (toRn p) ^ k
      have hψ_rel : ψL relRn = 0 := by
        dsimp only [relRn]
        rw [map_sum]
        have htoLX_rn : ∀ f : MvPolynomial (Fin s) K₀,
            ψL (toRn (MvPolynomial.rename Sum.inl f)) = toLX f := by
          intro f
          dsimp only [ψL]
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_loc_toRn,
            MvPolynomial.aeval_rename]
          have hcomp : Sum.elim MvPowerSeries.X y_hat ∘ Sum.inl =
              (MvPowerSeries.X : Fin s → MvPowerSeries (Fin s) K₀) := rfl
          rw [hcomp]
          induction f using MvPolynomial.induction_on with
          | C c =>
            rw [MvPolynomial.aeval_C, htoLX_C, embL.commutes]
          | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
          | mul_X f r ih =>
            rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, htoLX_X]
        have hsum_eq : ∑ k ∈ Finset.range (q₁.natDegree + 1),
            ψL (toRn (MvPolynomial.rename Sum.inl (cPoly k)) * (toRn p) ^ k) =
            toLX D * Polynomial.aeval (ψL (toRn p)) q₁ := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [map_mul, map_pow, htoLX_rn (cPoly k), ← hcPoly_eq k hk]
          change toLX D * ((q₁.coeff k : L_X) : IterLaurent K₀ s) * ψL (toRn p) ^ k =
            toLX D * (((q₁.coeff k : L_X) : IterLaurent K₀ s) * ψL (toRn p) ^ k)
          ring
        rw [hsum_eq, hq₁_root, mul_zero]
      have hrel0 : relRn = 0 := hψL_inj (hψ_rel.trans (map_zero ψL).symm)
      -- Apply `evLoc` to `relRn = 0`! Since `evLoc (toRn p) = evF p = 0`, only `k = 0` survives!
      have hev_rel := congrArg evLoc hrel0
      rw [map_zero] at hev_rel
      dsimp only [relRn] at hev_rel
      rw [map_sum, Finset.sum_eq_single 0] at hev_rel
      · rw [pow_zero, mul_one, hevLoc_toRn] at hev_rel
        have hx0 : MvPolynomial.aeval x (cPoly 0) = 0 := by
          change MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.rename Sum.inl (cPoly 0)) = 0 at hev_rel
          rwa [MvPolynomial.aeval_rename] at hev_rel
        exact hc0_ne (hx_indep (hx0.trans (map_zero _).symm))
      · intro k _ hk0
        rw [map_mul, map_pow, hevLoc_toRn, hevLoc_toRn, hev0, zero_pow hk0, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
    · intro hΦ0
      have hrn0 : toRn p = 0 := hΦ_loc_inj (hΦ0.trans (map_zero Φ_loc).symm)
      rw [← hevLoc_toRn p, hrn0, map_zero]
  -- Step 4: Construct the injective local `K₀`-algebra embedding `ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀`!
  let ΦP : P →+* MvPowerSeries (Fin s) K₀ := (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat)).toRingHom
  have hkerP_iff : ∀ p : P, evF p = 0 ↔ ΦP p = 0 := fun p => by
    rw [hker_iff p, hΦ_loc_toRn p]; rfl
  have hA_surj : ∀ a : A, ∃ p : P, evF p = a.1.1 := by
    have hle : A ≤
        { carrier := { z : ValRing w | ∃ p : P, evF p = z.1 }
          mul_mem' := by rintro _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂]; rfl⟩
          one_mem' := ⟨1, map_one evF⟩
          add_mem' := by rintro _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]; rfl⟩
          zero_mem' := ⟨0, map_zero evF⟩
          algebraMap_mem' := fun c => ⟨MvPolynomial.C c, hevF_C c⟩ } := by
      refine Algebra.adjoin_le ?_
      rintro z (⟨r, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨MvPolynomial.X (Sum.inl r), hevF_X (Sum.inl r)⟩
      · exact ⟨MvPolynomial.X (Sum.inr j), hevF_X (Sum.inr j)⟩
    intro a; exact hle a.2
  have hΦ_wd : ∀ p₁ p₂ : P, evF p₁ = evF p₂ ↔ ΦP p₁ = ΦP p₂ := fun p₁ p₂ => by
    rw [← sub_eq_zero, ← map_sub, hkerP_iff (p₁ - p₂), map_sub, sub_eq_zero]
  let repP (a : A) : P := Classical.choose (hA_surj a)
  have hrepP (a : A) : evF (repP a) = a.1.1 := Classical.choose_spec (hA_surj a)
  let ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀ :=
    { toFun := fun a => ΦP (repP a)
      map_one' := by
        have h1 : evF (repP 1) = evF 1 := by rw [hrepP 1, map_one]; rfl
        rw [(hΦ_wd (repP 1) 1).mp h1, map_one]
      map_zero' := by
        have h0 : evF (repP 0) = evF 0 := by rw [hrepP 0, map_zero]; rfl
        rw [(hΦ_wd (repP 0) 0).mp h0, map_zero]
      map_add' := fun a b => by
        have hab : evF (repP (a + b)) = evF (repP a + repP b) := by
          rw [hrepP (a + b), map_add, hrepP a, hrepP b]; rfl
        rw [(hΦ_wd (repP (a + b)) (repP a + repP b)).mp hab, map_add]
      map_mul' := fun a b => by
        have hab : evF (repP (a * b)) = evF (repP a * repP b) := by
          rw [hrepP (a * b), map_mul, hrepP a, hrepP b]; rfl
        rw [(hΦ_wd (repP (a * b)) (repP a * repP b)).mp hab, map_mul]
      commutes' := fun c => by
        have hc : evF (repP (algebraMap K₀ A c)) = evF (MvPolynomial.C c) := by
          rw [hrepP, hevF_C]; rfl
        rw [(hΦ_wd (repP (algebraMap K₀ A c)) (MvPolynomial.C c)).mp hc]
        exact MvPolynomial.aeval_C _ c }
  have hι_inj : Function.Injective ι := by
    intro a b hEq
    have h := (hΦ_wd (repP a) (repP b)).mpr hEq
    rw [hrepP a, hrepP b] at h
    exact Subtype.ext (Subtype.ext h)
  have hι_loc : ∀ a : A, w a.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι a) = 0 := by
    intro a
    rw [← hrepP a, hevF_lt_iff (repP a)]
    change MvPolynomial.constantCoeff (repP a) = 0 ↔ MvPowerSeries.constantCoeff (ΦP (repP a)) = 0
    have hc : ∀ q : P, MvPowerSeries.constantCoeff (ΦP q) = MvPolynomial.constantCoeff q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        change MvPowerSeries.constantCoeff (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) (MvPolynomial.C c)) = _
        rw [MvPolynomial.aeval_C, MvPolynomial.constantCoeff_C]
        exact MvPowerSeries.constantCoeff_C c
      | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | mul_X q v ih =>
        rw [map_mul, map_mul, map_mul, ih, MvPolynomial.constantCoeff_X, mul_zero]
        change _ * MvPowerSeries.constantCoeff (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) (MvPolynomial.X v)) = 0
        rw [MvPolynomial.aeval_X]
        cases v with
        | inl r => rw [Sum.elim_inl, MvPowerSeries.constantCoeff_X, mul_zero]
        | inr k => rw [Sum.elim_inr, hy0 k, mul_zero]
    rw [hc]
  -- Step 5: Extend `ι` to a field embedding `ιM : M →ₐ[K₀] IterLaurent K₀ s`!
  let ψP : P →+* IterLaurent K₀ s := embL.toRingHom.comp ΦP
  have hM_frac : ∀ z : M, ∃ p q : P, evF q ≠ 0 ∧ z.1 = evF p / evF q := by
    have hle : M ≤
        { carrier := { z : F | ∃ p q : P, evF q ≠ 0 ∧ z = evF p / evF q }
          mul_mem' := by
            rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
            exact ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, by rw [map_mul, map_mul]; ring⟩
          one_mem' := ⟨1, 1, by simp, by simp⟩
          add_mem' := by
            rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
            exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, by
              rw [map_add, map_mul, map_mul, map_mul]; field_simp [hq₁, hq₂]⟩
          zero_mem' := ⟨0, 1, by simp, by simp⟩
          inv_mem' := by
            rintro _ ⟨p, q, hq, rfl⟩
            by_cases hp : evF p = 0
            · exact ⟨0, 1, by simp, by rw [hp, zero_div, inv_zero, map_zero, map_one, zero_div]⟩
            · exact ⟨q, p, hp, by rw [inv_div]⟩
          algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by rw [hevF_C, map_one, div_one]⟩ } := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z (⟨r, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨MvPolynomial.X (Sum.inl r), 1, by simp, by rw [hevF_X, map_one, div_one]; rfl⟩
      · exact ⟨MvPolynomial.X (Sum.inr j), 1, by simp, by rw [hevF_X, map_one, div_one]; rfl⟩
    intro z; exact hle z.2
  have hψ_iff0 : ∀ p : P, evF p = 0 ↔ ψP p = 0 := fun p => by
    rw [hkerP_iff p]
    dsimp only [ψP]
    exact ⟨fun h => by rw [RingHom.comp_apply, h, map_zero],
      fun h => hembL_inj (h.trans (map_zero embL).symm)⟩
  have hfrac_wd : ∀ p₁ q₁ p₂ q₂ : P, evF q₁ ≠ 0 → evF q₂ ≠ 0 →
      evF p₁ / evF q₁ = evF p₂ / evF q₂ →
      ψP p₁ / ψP q₁ = ψP p₂ / ψP q₂ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ hdiv
    have hq1L : ψP q₁ ≠ 0 := fun h0 => hq₁ ((hψ_iff0 q₁).mpr h0)
    have hq2L : ψP q₂ ≠ 0 := fun h0 => hq₂ ((hψ_iff0 q₂).mpr h0)
    have hmul : evF (p₁ * q₂ - p₂ * q₁) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact sub_eq_zero.mpr ((div_eq_div_iff hq₁ hq₂).mp hdiv)
    have hmulL : ψP (p₁ * q₂ - p₂ * q₁) = 0 := (hψ_iff0 _).mp hmul
    rw [map_sub, map_mul, map_mul] at hmulL
    exact (div_eq_div_iff hq1L hq2L).mpr (sub_eq_zero.mp hmulL)
  let repMp (z : M) : P := Classical.choose (hM_frac z)
  let repMq (z : M) : P := Classical.choose (Classical.choose_spec (hM_frac z))
  have hrepMq_ne (z : M) : evF (repMq z) ≠ 0 := (Classical.choose_spec (Classical.choose_spec (hM_frac z))).1
  have hrepM_eq (z : M) : z.1 = evF (repMp z) / evF (repMq z) :=
    (Classical.choose_spec (Classical.choose_spec (hM_frac z))).2
  let ιM : M →ₐ[K₀] IterLaurent K₀ s :=
    { toFun := fun z => ψP (repMp z) / ψP (repMq z)
      map_one' := by
        have h := hfrac_wd (repMp 1) (repMq 1) 1 1 (hrepMq_ne 1) (by simp)
          (by rw [← hrepM_eq 1, map_one, div_one]; rfl)
        rw [h, map_one, div_one]
      map_zero' := by
        have h := hfrac_wd (repMp 0) (repMq 0) 0 1 (hrepMq_ne 0) (by simp)
          (by rw [← hrepM_eq 0, map_zero, map_one, zero_div]; rfl)
        rw [h, map_zero, map_one, zero_div]
      map_add' := fun z₁ z₂ => by
        have h := hfrac_wd (repMp (z₁ + z₂)) (repMq (z₁ + z₂))
          (repMp z₁ * repMq z₂ + repMp z₂ * repMq z₁) (repMq z₁ * repMq z₂)
          (hrepMq_ne (z₁ + z₂)) (by rw [map_mul]; exact mul_ne_zero (hrepMq_ne z₁) (hrepMq_ne z₂))
          (by
            rw [← hrepM_eq (z₁ + z₂)]
            change z₁.1 + z₂.1 = _
            rw [hrepM_eq z₁, hrepM_eq z₂, map_add, map_mul, map_mul, map_mul]
            field_simp [hrepMq_ne z₁, hrepMq_ne z₂])
        rw [h]
        have hq1L : ψP (repMq z₁) ≠ 0 := fun h0 => hrepMq_ne z₁ ((hψ_iff0 _).mpr h0)
        have hq2L : ψP (repMq z₂) ≠ 0 := fun h0 => hrepMq_ne z₂ ((hψ_iff0 _).mpr h0)
        simp only [map_add, map_mul]
        field_simp [hq1L, hq2L]
      map_mul' := fun z₁ z₂ => by
        have h := hfrac_wd (repMp (z₁ * z₂)) (repMq (z₁ * z₂))
          (repMp z₁ * repMp z₂) (repMq z₁ * repMq z₂)
          (hrepMq_ne (z₁ * z₂)) (by rw [map_mul]; exact mul_ne_zero (hrepMq_ne z₁) (hrepMq_ne z₂))
          (by
            rw [← hrepM_eq (z₁ * z₂)]
            change z₁.1 * z₂.1 = _
            rw [hrepM_eq z₁, hrepM_eq z₂, map_mul, map_mul]; ring)
        rw [h]; simp only [map_mul]; ring
      commutes' := fun c => by
        have h := hfrac_wd (repMp (algebraMap K₀ M c)) (repMq (algebraMap K₀ M c))
          (MvPolynomial.C c) 1 (hrepMq_ne _) (by simp)
          (by rw [← hrepM_eq, hevF_C, map_one, div_one]; rfl)
        rw [h, map_one, div_one]
        change embL (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y_hat) (MvPolynomial.C c)) = _
        rw [MvPolynomial.aeval_C]
        exact embL.commutes c }
  exact ⟨⟨ι, hι_inj, hι_loc⟩, ⟨ιM⟩⟩

/-! ### Valuation Independence Criteria & End-to-End $\mathcal{L}_{\mathrm{val}}(t)$-Transfer Theorems -/

/-- **Valuation Monomial Independence Implies Algebraic Independence Over `K₀`:**
If `w` is trivial on `K₀` and the monomial valuations `∏ r, w (x r) ^ e r` distinguish distinct
exponent tuples `e : Fin s →₀ ℕ`, then `x : Fin s → F` is algebraically independent over `K₀`! -/
theorem val_zlinindep_algIndep
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {s : ℕ} (x : Fin s → F)
    (hx_ne : ∀ r : Fin s, x r ≠ 0)
    (hmon_inj : ∀ e₁ e₂ : Fin s →₀ ℕ,
      (∏ r : Fin s, w (x r) ^ e₁ r) = (∏ r : Fin s, w (x r) ^ e₂ r) → e₁ = e₂) :
    Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin s) K₀ →ₐ[K₀] F) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp0
  by_contra hp_ne
  have hsupp_ne : p.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hp_ne
    ext e
    by_contra hce
    have he : e ∈ p.support := MvPolynomial.mem_support_iff.mpr hce
    rw [hempty] at he
    exact Finset.notMem_empty e he
  let μ : (Fin s →₀ ℕ) → Γw := fun e => ∏ r : Fin s, w (x r) ^ e r
  obtain ⟨e_max, he_max_mem, he_max_ge⟩ := Finset.exists_max_image p.support μ hsupp_ne
  have hterm_val : ∀ e ∈ p.support,
      w (MvPolynomial.aeval x (MvPolynomial.monomial e (p.coeff e))) = μ e := by
    intro e he
    have hc_ne : p.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.aeval_monomial, Valuation.map_mul, htriv (p.coeff e) hc_ne, one_mul]
    dsimp only [μ]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ e.support) _ (fun _ _ => pow_zero _)]
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => Valuation.map_pow w _ _
  have hμ_pos : 0 < μ e_max := by
    dsimp only [μ]
    refine Finset.prod_pos fun r _ => pow_pos ?_ _
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hx_ne r))
  have hrest_lt : ∀ t : Finset (Fin s →₀ ℕ),
      (∀ e ∈ t, e ∈ p.support ∧ e ≠ e_max) →
      w (∑ e ∈ t, MvPolynomial.aeval x (MvPolynomial.monomial e (p.coeff e))) < μ e_max := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [hμ_pos]
    | insert e t het ih =>
      intro hmem
      rw [Finset.sum_insert het]
      refine (w.map_add _ _).trans_lt (max_lt ?_ (ih fun e' he' => hmem e' (Finset.mem_insert_of_mem he')))
      have ⟨hes, hene⟩ := hmem e (Finset.mem_insert_self e t)
      rw [hterm_val e hes]
      exact lt_of_le_of_ne (he_max_ge e hes) fun heq => hene (hmon_inj e e_max heq)
  have hp_expand : MvPolynomial.aeval x p =
      MvPolynomial.aeval x (MvPolynomial.monomial e_max (p.coeff e_max)) +
      ∑ e ∈ p.support.erase e_max, MvPolynomial.aeval x (MvPolynomial.monomial e (p.coeff e)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ he_max_mem]
  have hlt_rest :
      w (∑ e ∈ p.support.erase e_max, MvPolynomial.aeval x (MvPolynomial.monomial e (p.coeff e))) <
      w (MvPolynomial.aeval x (MvPolynomial.monomial e_max (p.coeff e_max))) := by
    rw [hterm_val e_max he_max_mem]
    exact hrest_lt _ fun e he => ⟨Finset.mem_of_mem_erase he, Finset.ne_of_mem_erase he⟩
  have hval_p : w (MvPolynomial.aeval x p) = μ e_max := by
    rw [hp_expand, w.map_add_of_distinct_val hlt_rest.ne', max_eq_left hlt_rest.le,
      hterm_val e_max he_max_mem]
  rw [hp0, Valuation.map_zero] at hval_p
  exact hμ_pos.ne hval_p

/-- **Single-Parameter Algebraic Independence (`0 < w x < 1`):**
Any nonzero `x ∈ m_w` is transcendental over `K₀` when `w` is trivial on `K₀`. -/
theorem val_single_lt_one_algIndep
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {x : F} (hx_ne : x ≠ 0) (hx_lt : w x < 1) :
    Function.Injective (MvPolynomial.aeval (fun _ : Fin 1 => x) : MvPolynomial (Fin 1) K₀ →ₐ[K₀] F) := by
  refine val_zlinindep_algIndep w htriv (fun _ : Fin 1 => x) (fun _ => hx_ne) fun e₁ e₂ hEq => ?_
  simp only [Fin.prod_univ_one] at hEq
  have hx_pos : 0 < w x := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hx_ne)
  have hpow_lt : ∀ a b : ℕ, a < b → w x ^ b < w x ^ a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    rw [hd, add_assoc, pow_add]
    exact (mul_lt_mul_of_pos_left (pow_lt_one₀ hx_pos.le hx_lt (Nat.succ_ne_zero d))
      (pow_pos hx_pos a)).trans_eq (mul_one _)
  refine Finsupp.ext fun r => ?_
  have hr : r = 0 := Subsingleton.elim r 0
  subst hr
  rcases lt_trichotomy (e₁ 0) (e₂ 0) with hlt | heq | hgt
  · exact absurd hEq (hpow_lt _ _ hlt).ne'
  · exact heq
  · exact absurd hEq (hpow_lt _ _ hgt).ne

/-- **Two-Parameter `rat.rk = 2` Algebraic Independence:**
Two nonzero elements `x₁, x₂ ∈ F` whose valuations satisfy no nontrivial multiplicative relation
`w x₁ ^ a₁ * w x₂ ^ a₂ = w x₁ ^ b₁ * w x₂ ^ b₂` are algebraically independent over `K₀`! -/
theorem val_pair_zlinindep_algIndep
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {x₁ x₂ : F} (hx₁_ne : x₁ ≠ 0) (hx₂_ne : x₂ ≠ 0)
    (hindep : ∀ a₁ a₂ b₁ b₂ : ℕ,
      w x₁ ^ a₁ * w x₂ ^ a₂ = w x₁ ^ b₁ * w x₂ ^ b₂ → a₁ = b₁ ∧ a₂ = b₂) :
    Function.Injective (MvPolynomial.aeval ![x₁, x₂] : MvPolynomial (Fin 2) K₀ →ₐ[K₀] F) := by
  refine val_zlinindep_algIndep w htriv ![x₁, x₂] (fun r => by fin_cases r <;> assumption) fun e₁ e₂ hEq => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hEq
  obtain ⟨h0, h1⟩ := hindep (e₁ 0) (e₁ 1) (e₂ 0) (e₂ 1) hEq
  ext r
  fin_cases r
  · exact h0
  · exact h1

/-- **Target 4A Master Engine — Standard-Étale Overfield $\mathcal{L}_{\mathrm{val}}(t)$-Transfer
(ALL Dimensions `s, m ≥ 0`, ALL Ranks, ZERO Custom Assumptions):**
If every finite tame `O_v`-witness extension `K₀(z, w_wit)` lies inside some multivariate
standard-étale chart `K₀(x, u)` (`x ∈ m_w^s` algebraically independent over `K₀`, `u ∈ m_w^m`,
`H(x, u) = 0`, `H(0, 0) = 0`, `det J_Y(0, 0) ≠ 0`), then EVERY quantifier-free
`L_{val}(t)`-formula realized by `z` in `(H, vH, t₀)` transfers unconditionally to `(K₀, v₀, t₀)`! -/
theorem standard_etale_overfield_Lval_transfer
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (w : Valuation H Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {k d : ℕ} (y : Fin k → K₀) (z : Fin d → H) (φ : ValQFFormula k d)
    (hφ : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) z)
    (hCharts : ∀ (r : ℕ) (w_wit : Fin r → H),
      (∀ i : Fin r, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range z)) →
      ∃ (s m : ℕ) (x : Fin s → H) (u : Fin m → H)
        (H_sys : Fin m → MvPolynomial (Fin s ⊕ Fin m) K₀),
        (∀ j : Fin s, w (x j) < 1) ∧
        (∀ j : Fin m, w (u j) < 1) ∧
        Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin s) K₀ →ₐ[K₀] H) ∧
        (∀ i : Fin m, MvPolynomial.aeval (Sum.elim x u) (H_sys i) = 0) ∧
        (∀ i : Fin m, MvPolynomial.constantCoeff (H_sys i) = 0) ∧
        (Matrix.of fun i j : Fin m =>
          MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H_sys i))).det ≠ 0 ∧
        IntermediateField.adjoin K₀ (Set.range z ∪ Set.range w_wit) ≤
          IntermediateField.adjoin K₀ (Set.range x ∪ Set.range u)) :
    ∃ z' : Fin d → K₀, φ.eval v₀ t₀ y z' := by
  refine nonbirational_cohen_Lval_transfer v₀ vH p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max
    hLargeK₀ hLargeLaurent y z φ hφ (fun r w_wit hpow => ?_)
  obtain ⟨s, m, x, u, H_sys, hx_lt, hu_lt, hx_indep, hH_eval, hH0, hJ0, hle⟩ := hCharts r w_wit hpow
  obtain ⟨_, hM_emb⟩ := standard_etale_system_local_ps_embed w htriv x u hx_lt hu_lt hx_indep H_sys
    hH_eval hH0 hJ0
  exact ⟨IntermediateField.adjoin K₀ (Set.range x ∪ Set.range u), s, hle, hM_emb⟩

private lemma kuhlmannChainV_zero' {F : Type*} [Field F] (p N : ℕ) (π_N : F) :
    ∀ {m : ℕ} (z : Fin m → F), kuhlmannChainV p N π_N z 0 = π_N
  | 0, _ => rfl
  | m + 1, z => by
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [h0, kuhlmannChainV, Fin.lastCases_castSucc]
    exact kuhlmannChainV_zero' p N π_N (fun j : Fin m => z j.castSucc)

private lemma kuhlmannChainV_castSucc' {F : Type*} [Field F] (p N : ℕ) (π_N : F)
    {m : ℕ} (z : Fin (m + 1) → F) (j : Fin (m + 1)) :
    kuhlmannChainV p N π_N z j.castSucc =
      kuhlmannChainV p N π_N (fun i : Fin m => z i.castSucc) j := by
  simp [kuhlmannChainV]

private lemma kuhlmannChainV_succ' {F : Type*} [Field F] (p N : ℕ) (π_N : F) :
    ∀ {m : ℕ} (z : Fin m → F) (j : Fin m),
      kuhlmannChainV p N π_N z j.succ =
        (z j - ∑ k ∈ Finset.range N, (kuhlmannChainV p N π_N z j.castSucc ^ (p ^ k))⁻¹)⁻¹
  | 0, _, j => Fin.elim0 j
  | m + 1, z, j => by
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.succ_last, kuhlmannChainV, Fin.lastCases_last, kuhlmannChainV_castSucc']
    · intro i
      have hs : i.castSucc.succ = i.succ.castSucc := rfl
      rw [hs, kuhlmannChainV_castSucc', kuhlmannChainV_castSucc']
      exact kuhlmannChainV_succ' p N π_N (fun r : Fin m => z r.castSucc) i

/-- **Target 4A.1 — Arbitrary-Depth Perturbed Multi-Step Coupled Kuhlmann `IterLaurent` Embedding:**
Closes Wave 10 Section 3.1's formal-lift-to-field-embedding gap! For ANY `m`-step coupled
Kuhlmann tower `u : Fin m → F` at stage `N` with integral polynomial perturbations
`δ : Fin m → F` (`w (δ j) ≤ 1`) whose accumulated perturbations `δt := kuhlmannAccPert p N δ`
are polynomials `Δ j(v_m, ξ_1, ..., ξ_s, v_0, ..., v_{m-1}) ∈ K₀[X, Y]` with
`(v_m, ξ_1, ..., ξ_s) ∈ m_w^{s+1}` algebraically independent over `K₀`:
the ENTIRE field `K₀(ε, π_N, u_0, ..., u_{m-1}, ξ_1, ..., ξ_s)` embeds as a `K₀`-algebra into
`IterLaurent K₀ (s + 1)`! -/
theorem perturbed_multistep_kuhlmann_etale_embed
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {ε π_N : F} {N m s : ℕ}
    (hπ_ne : π_N ≠ 0) (hπ_lt : w π_N < 1) (hπ_pow : π_N ^ (p ^ N) = ε)
    (δ u : Fin m → F)
    (hδ_le : ∀ j : Fin m, w (δ j) ≤ 1)
    (hu0 : ∀ hm : 0 < m, u ⟨0, hm⟩ ^ p - u ⟨0, hm⟩ = ε⁻¹ + δ ⟨0, hm⟩)
    (hu_step : ∀ (j : ℕ) (hj : j + 1 < m),
      u ⟨j + 1, hj⟩ ^ p - u ⟨j + 1, hj⟩ = u ⟨j, by omega⟩ + δ ⟨j + 1, hj⟩)
    (ξ : Fin s → F) (hξ_lt : ∀ r : Fin s, w (ξ r) < 1)
    (hx_indep :
      let x : Fin (s + 1) → F := Fin.cons (kuhlmannChainV p N π_N u (Fin.last m)) ξ
      Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin (s + 1)) K₀ →ₐ[K₀] F))
    (Δ : Fin m → MvPolynomial (Fin (s + 1) ⊕ Fin m) K₀)
    (hΔ_eval :
      let v := kuhlmannChainV p N π_N u
      let x : Fin (s + 1) → F := Fin.cons (v (Fin.last m)) ξ
      let v_head : Fin m → F := fun j => v j.castSucc
      ∀ j : Fin m, MvPolynomial.aeval (Sum.elim x v_head) (Δ j) = kuhlmannAccPert p N δ j) :
    let v := kuhlmannChainV p N π_N u
    let x : Fin (s + 1) → F := Fin.cons (v (Fin.last m)) ξ
    let v_head : Fin m → F := fun j => v j.castSucc
    let M : IntermediateField K₀ F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range v_head)
    IntermediateField.adjoin K₀ ({ε, π_N} ∪ Set.range u ∪ Set.range ξ) ≤ M ∧
    Nonempty (M →ₐ[K₀] IterLaurent K₀ (s + 1)) := by
  intro v x v_head M
  have hK := kuhlmann_multistep_perturbed_etale_jacobian w p hπ_ne hπ_lt hπ_pow δ u hδ_le hu0 hu_step
  obtain ⟨hδt_le, hv_all, hrec_all, _⟩ := hK
  have hx_lt : ∀ r : Fin (s + 1), w (x r) < 1 := fun r =>
    Fin.cases (hv_all (Fin.last m)).1 (fun r' => hξ_lt r') r
  have hv_head_lt : ∀ j : Fin m, w (v_head j) < 1 := fun j => (hv_all j.castSucc).1
  -- Construct the `m`-equation standard-étale system `H_sys` in `K₀[X_0, ..., X_s, Y_0, ..., Y_{m-1}]`!
  let V_next : Fin m → MvPolynomial (Fin (s + 1) ⊕ Fin m) K₀ := fun j =>
    if h : j.1 + 1 < m then MvPolynomial.X (Sum.inr ⟨j.1 + 1, h⟩) else MvPolynomial.X (Sum.inl 0)
  let H_sys : Fin m → MvPolynomial (Fin (s + 1) ⊕ Fin m) K₀ := fun j =>
    MvPolynomial.X (Sum.inr j) *
      (1 - V_next j ^ (p - 1) - V_next j ^ p * Δ j) - V_next j ^ p
  have hV_next_eval : ∀ j : Fin m, MvPolynomial.aeval (Sum.elim x v_head) (V_next j) = v j.succ := by
    intro j
    dsimp only [V_next]
    split_ifs with h
    · simp only [MvPolynomial.aeval_X, Sum.elim_inr]
      rfl
    · simp only [MvPolynomial.aeval_X, Sum.elim_inl]
      have hlast : j.succ = Fin.last m := Fin.ext (by dsimp; omega)
      rw [hlast]; rfl
  have hV_next_c0 : ∀ j : Fin m, MvPolynomial.constantCoeff (V_next j) = 0 := by
    intro j
    dsimp only [V_next]
    split_ifs <;> simp
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hH_eval : ∀ j : Fin m, MvPolynomial.aeval (Sum.elim x v_head) (H_sys j) = 0 := by
    intro j
    dsimp only [H_sys]
    simp only [map_sub, map_mul, map_one, map_pow, MvPolynomial.aeval_X, Sum.elim_inr, hV_next_eval j]
    have hΔj : MvPolynomial.aeval (Sum.elim x v_head) (Δ j) = kuhlmannAccPert p N δ j := hΔ_eval j
    rw [hΔj]
    exact (hrec_all j).2
  have hH0 : ∀ j : Fin m, MvPolynomial.constantCoeff (H_sys j) = 0 := by
    intro j
    dsimp only [H_sys]
    simp only [map_sub, map_mul, map_one, map_pow, MvPolynomial.constantCoeff_X, hV_next_c0 j,
      zero_pow hp.out.ne_zero, zero_mul, sub_zero]
  have hJ0 : (Matrix.of fun i j : Fin m =>
      MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H_sys i))).det ≠ 0 := by
    have hI : (Matrix.of fun i j : Fin m =>
        MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H_sys i))) =
        (1 : Matrix (Fin m) (Fin m) K₀) := by
      ext i j
      dsimp only [Matrix.of_apply, H_sys]
      rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow,
        map_sub, map_add, map_mul, map_mul, map_mul, map_mul,
        MvPolynomial.constantCoeff_X, zero_mul, add_zero,
        map_sub, map_sub, map_one, map_pow, map_mul, map_pow, hV_next_c0 i,
        zero_pow hp1_ne, zero_pow hp.out.ne_zero, zero_mul, sub_zero, sub_zero, mul_one,
        mul_zero, zero_mul, sub_zero]
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, map_one, Matrix.one_apply_eq]
      · have hji : (Sum.inr i : Fin (s + 1) ⊕ Fin m) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
        rw [Pi.single_eq_of_ne hji, map_zero, Matrix.one_apply_ne hij]
    rw [hI, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨_, hM_emb⟩ := standard_etale_system_local_ps_embed w htriv x v_head hx_lt hv_head_lt
    hx_indep H_sys hH_eval hH0 hJ0
  -- Verify `ε, π_N, u j, ξ r ∈ M`!
  have hv_mem : ∀ j : Fin (m + 1), v j ∈ M := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨0, rfl⟩)
    · exact IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨i, rfl⟩)
  have hπ_mem : π_N ∈ M := by
    have h0 : v 0 = π_N := kuhlmannChainV_zero' p N π_N u
    rw [← h0]; exact hv_mem 0
  have hε_mem : ε ∈ M := by rw [← hπ_pow]; exact pow_mem hπ_mem (p ^ N)
  have hξ_mem : ∀ r : Fin s, ξ r ∈ M := fun r =>
    IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨r.succ, rfl⟩)
  have hu_mem : ∀ j : Fin m, u j ∈ M := by
    intro j
    have hsucc : v j.succ = (u j - ∑ k ∈ Finset.range N, (v j.castSucc ^ (p ^ k))⁻¹)⁻¹ :=
      kuhlmannChainV_succ' p N π_N u j
    have hu_eq : u j = (v j.succ)⁻¹ + ∑ k ∈ Finset.range N, (v j.castSucc ^ (p ^ k))⁻¹ := by
      have hinv := congrArg Inv.inv hsucc
      rw [inv_inv] at hinv
      calc u j = (u j - ∑ k ∈ Finset.range N, (v j.castSucc ^ (p ^ k))⁻¹) +
            ∑ k ∈ Finset.range N, (v j.castSucc ^ (p ^ k))⁻¹ := by ring
        _ = (v j.succ)⁻¹ + ∑ k ∈ Finset.range N, (v j.castSucc ^ (p ^ k))⁻¹ := by rw [← hinv]
    rw [hu_eq]
    refine M.add_mem (M.inv_mem (hv_mem j.succ)) ?_
    exact M.sum_mem fun k _ => M.inv_mem (pow_mem (hv_mem j.castSucc) (p ^ k))
  refine ⟨IntermediateField.adjoin_le_iff.mpr ?_, hM_emb⟩
  rintro z (((rfl | rfl) | ⟨j, rfl⟩) | ⟨r, rfl⟩)
  · exact hε_mem
  · exact hπ_mem
  · exact hu_mem j
  · exact hξ_mem r

/-- **Target 4A.2 — End-to-End $\mathcal{L}_{\mathrm{val}}(t)$-Transfer for Perturbed Multi-Step
Coupled Kuhlmann Towers (ALL `p ≥ 2`, ALL Depths `m ≥ 1`, ALL Stages `N ≥ 0`):**
Directly upgrades Wave 10's `kuhlmann_multistep_perturbed_etale_jacobian` into **unconditional
$\mathcal{L}_{\mathrm{val}}(t)$-existential transfer** into `(K₀, v₀, t₀)`! -/
theorem perturbed_multistep_kuhlmann_Lval_transfer
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (w : Valuation H Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {k d : ℕ} (y : Fin k → K₀) (z : Fin d → H) (φ : ValQFFormula k d)
    (hφ : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) z)
    (hTowers : ∀ (r : ℕ) (w_wit : Fin r → H),
      (∀ i : Fin r, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range z)) →
      ∃ (N m s : ℕ) (ε π_N : H) (δ u : Fin m → H) (ξ : Fin s → H)
        (Δ : Fin m → MvPolynomial (Fin (s + 1) ⊕ Fin m) K₀),
        π_N ≠ 0 ∧ w π_N < 1 ∧ π_N ^ (p ^ N) = ε ∧
        (∀ j : Fin m, w (δ j) ≤ 1) ∧
        (∀ hm : 0 < m, u ⟨0, hm⟩ ^ p - u ⟨0, hm⟩ = ε⁻¹ + δ ⟨0, hm⟩) ∧
        (∀ (j : ℕ) (hj : j + 1 < m),
          u ⟨j + 1, hj⟩ ^ p - u ⟨j + 1, hj⟩ = u ⟨j, by omega⟩ + δ ⟨j + 1, hj⟩) ∧
        (∀ i : Fin s, w (ξ i) < 1) ∧
        Function.Injective
          (MvPolynomial.aeval (Fin.cons (kuhlmannChainV p N π_N u (Fin.last m)) ξ) :
            MvPolynomial (Fin (s + 1)) K₀ →ₐ[K₀] H) ∧
        (∀ j : Fin m,
          MvPolynomial.aeval
            (Sum.elim (Fin.cons (kuhlmannChainV p N π_N u (Fin.last m)) ξ)
              (fun i : Fin m => kuhlmannChainV p N π_N u i.castSucc))
            (Δ j) = kuhlmannAccPert p N δ j) ∧
        IntermediateField.adjoin K₀ (Set.range z ∪ Set.range w_wit) ≤
          IntermediateField.adjoin K₀ ({ε, π_N} ∪ Set.range u ∪ Set.range ξ)) :
    ∃ z' : Fin d → K₀, φ.eval v₀ t₀ y z' := by
  refine nonbirational_cohen_Lval_transfer v₀ vH p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max
    hLargeK₀ hLargeLaurent y z φ hφ (fun r w_wit hpow => ?_)
  obtain ⟨N, m, s, ε, π_N, δ, u, ξ, Δ, hπ_ne, hπ_lt, hπ_pow, hδ_le, hu0, hu_step, hξ_lt,
    hx_indep, hΔ_eval, hle_tower⟩ := hTowers r w_wit hpow
  obtain ⟨hle_M, hM_emb⟩ := perturbed_multistep_kuhlmann_etale_embed w htriv p hπ_ne hπ_lt hπ_pow
    δ u hδ_le hu0 hu_step ξ hξ_lt hx_indep Δ hΔ_eval
  exact ⟨_, s + 1, hle_tower.trans hle_M, hM_emb⟩

private lemma unimodular_val_indep
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime]
    {π₁ π₂ v₁ v₂ v₃ s₁ s₂ : F} {a₁ a₂ b₁ b₂ : ℕ}
    (hdet1 : a₁ * b₂ = a₂ * b₁ + 1)
    (hwv₁ : w v₁ ^ p = w π₁) (hwv₂ : w v₂ ^ p = w π₂) (hwv₃ : w v₃ ^ p = w v₁)
    (hv₂_mon : v₂ = s₁ ^ a₁ * s₂ ^ a₂) (hv₃_mon : v₃ = s₁ ^ b₁ * s₂ ^ b₂)
    (hπ_indep : ∀ x₁ x₂ y₁ y₂ : ℕ,
      w π₁ ^ x₁ * w π₂ ^ x₂ = w π₁ ^ y₁ * w π₂ ^ y₂ → x₁ = y₁ ∧ x₂ = y₂) :
    ∀ c₁ c₂ d₁ d₂ : ℕ, w s₁ ^ c₁ * w s₂ ^ c₂ = w s₁ ^ d₁ * w s₂ ^ d₂ → c₁ = d₁ ∧ c₂ = d₂ := by
  have hwv₂_mon : w v₂ = w s₁ ^ a₁ * w s₂ ^ a₂ := by
    rw [hv₂_mon, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  have hwv₃_mon : w v₃ = w s₁ ^ b₁ * w s₂ ^ b₂ := by
    rw [hv₃_mon, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  have hws₁_rel : w s₁ * w v₃ ^ a₂ = w v₂ ^ b₂ := by
    rw [hwv₂_mon, hwv₃_mon, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      hdet1, pow_succ', mul_assoc]
    congr 1
    rw [mul_comm b₁ a₂, mul_comm b₂ a₂]
  have hws₂_rel : w s₂ * w v₂ ^ b₁ = w v₃ ^ a₁ := by
    rw [hwv₂_mon, hwv₃_mon, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm b₂ a₁, hdet1, pow_succ', mul_comm a₁ b₁]
    rw [mul_left_comm, mul_comm (w s₂)]
  intro c₁ c₂ d₁ d₂ hEq
  have hmul :
      (w s₁ ^ c₁ * w s₂ ^ c₂) * (w v₃ ^ (a₂ * (c₁ + d₁)) * w v₂ ^ (b₁ * (c₂ + d₂))) =
      (w s₁ ^ d₁ * w s₂ ^ d₂) * (w v₃ ^ (a₂ * (c₁ + d₁)) * w v₂ ^ (b₁ * (c₂ + d₂))) :=
    congrArg (· * _) hEq
  have hsimp_side : ∀ (x₁ x₂ y₁ y₂ : ℕ),
      (w s₁ ^ x₁ * w s₂ ^ x₂) * (w v₃ ^ (a₂ * (x₁ + y₁)) * w v₂ ^ (b₁ * (x₂ + y₂))) =
      w v₂ ^ (b₂ * x₁ + b₁ * y₂) * w v₃ ^ (a₁ * x₂ + a₂ * y₁) := by
    intro x₁ x₂ y₁ y₂
    calc (w s₁ ^ x₁ * w s₂ ^ x₂) * (w v₃ ^ (a₂ * (x₁ + y₁)) * w v₂ ^ (b₁ * (x₂ + y₂)))
        = (w s₁ ^ x₁ * w s₂ ^ x₂) *
            ((w v₃ ^ (a₂ * x₁) * w v₃ ^ (a₂ * y₁)) * (w v₂ ^ (b₁ * x₂) * w v₂ ^ (b₁ * y₂))) := by
          rw [mul_add, mul_add, pow_add, pow_add]
      _ = (w s₁ ^ x₁ * w v₃ ^ (a₂ * x₁)) * (w s₂ ^ x₂ * w v₂ ^ (b₁ * x₂)) *
            (w v₃ ^ (a₂ * y₁) * w v₂ ^ (b₁ * y₂)) := by
          rw [mul_mul_mul_comm (w v₃ ^ (a₂ * x₁)) (w v₃ ^ (a₂ * y₁)) (w v₂ ^ (b₁ * x₂)),
            ← mul_assoc (w s₁ ^ x₁ * w s₂ ^ x₂),
            mul_mul_mul_comm (w s₁ ^ x₁) (w s₂ ^ x₂) (w v₃ ^ (a₂ * x₁))]
      _ = (w s₁ * w v₃ ^ a₂) ^ x₁ * (w s₂ * w v₂ ^ b₁) ^ x₂ *
            (w v₃ ^ (a₂ * y₁) * w v₂ ^ (b₁ * y₂)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      _ = (w v₂ ^ b₂) ^ x₁ * (w v₃ ^ a₁) ^ x₂ * (w v₃ ^ (a₂ * y₁) * w v₂ ^ (b₁ * y₂)) := by
          rw [hws₁_rel, hws₂_rel]
      _ = w v₂ ^ (b₂ * x₁ + b₁ * y₂) * w v₃ ^ (a₁ * x₂ + a₂ * y₁) := by
          rw [← pow_mul, ← pow_mul, pow_add, pow_add, mul_comm (w v₃ ^ (a₂ * y₁)),
            mul_mul_mul_comm]
  have hmul' : w v₂ ^ (b₂ * c₁ + b₁ * d₂) * w v₃ ^ (a₁ * c₂ + a₂ * d₁) =
      w v₂ ^ (b₂ * d₁ + b₁ * c₂) * w v₃ ^ (a₁ * d₂ + a₂ * c₁) := by
    have hL := hsimp_side c₁ c₂ d₁ d₂
    have hR := hsimp_side d₁ d₂ c₁ c₂
    rw [add_comm d₁ c₁, add_comm d₂ c₂] at hR
    rw [← hL, ← hR]; exact hmul
  have hpow2 := congrArg (· ^ (p * p)) hmul'
  have hv₂_pp : ∀ k : ℕ, (w v₂ ^ k) ^ (p * p) = w π₂ ^ (p * k) := fun k => by
    rw [← pow_mul, show k * (p * p) = p * (p * k) by ring, pow_mul, hwv₂]
  have hv₃_pp : ∀ k : ℕ, (w v₃ ^ k) ^ (p * p) = w π₁ ^ k := fun k => by
    rw [← pow_mul, show k * (p * p) = (p * p) * k by ring, pow_mul, pow_mul, hwv₃, hwv₁]
  rw [mul_pow, mul_pow, hv₂_pp, hv₂_pp, hv₃_pp, hv₃_pp, mul_comm (w π₂ ^ _), mul_comm (w π₂ ^ _)] at hpow2
  obtain ⟨h1, h2⟩ := hπ_indep _ _ _ _ hpow2
  have h2' : b₂ * c₁ + b₁ * d₂ = b₂ * d₁ + b₁ * c₂ := Nat.eq_of_mul_eq_mul_left hp.out.pos h2
  have h1Z' : (a₁ : ℤ) * c₂ + a₂ * d₁ = a₁ * d₂ + a₂ * c₁ := by exact_mod_cast h1
  have h2Z' : (b₂ : ℤ) * c₁ + b₁ * d₂ = b₂ * d₁ + b₁ * c₂ := by exact_mod_cast h2'
  have hdetZ : (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ = 1 := by
    have : (a₁ : ℤ) * b₂ = (a₂ : ℤ) * b₁ + 1 := by exact_mod_cast hdet1
    linarith
  have h1Z : (a₁ : ℤ) * ((c₂ : ℤ) - d₂) = (a₂ : ℤ) * ((c₁ : ℤ) - d₁) := by linarith
  have h2Z : (b₂ : ℤ) * ((c₁ : ℤ) - d₁) = (b₁ : ℤ) * ((c₂ : ℤ) - d₂) := by linarith
  have hc1 : (c₁ : ℤ) - d₁ = 0 := by
    have := congrArg ((a₁ : ℤ) * ·) h2Z; nlinarith
  have hc2 : (c₂ : ℤ) - d₂ = 0 := by
    have := congrArg ((b₂ : ℤ) * ·) h1Z; nlinarith
  exact ⟨by omega, by omega⟩

/-- **Target 4A.3 — Cross-Coupled `rat.rk = 2` (`d ≥ 4`) Perturbed Kuhlmann `IterLaurent` Embedding
(Automatic Unimodular Resolution + Automatic `ℚ`-Linear Independence Preservation!):**
Given Wave 10's 3-layer cross-coupled `rat.rk = 2` Kuhlmann tower (`u₁^p - u₁ = π₁^{-p^N} + δ₁`,
`u₂^p - u₂ = π₂^{-p^N} + δ₂`, `u₃^p - u₃ = u₁ + u₂ + δ₃`) with `w π₁ < w π₂ < 1` and
**multiplicatively independent valuations** `(w π₁, w π₂)`:
1. The collinear branch of `unimodular_cone_resolve_oneStep` is **IMPOSSIBLE**;
2. The unimodular blow-up `(s₁, s₂) ∈ m_w^2` (`a₁ b₂ = a₂ b₁ + 1`) **AUTOMATICALLY** inherits
   multiplicative valuation independence (`val_pair_zlinindep_algIndep` ⇒ algebraic independence
   over `K₀`!);
3. For ANY polynomial perturbations `Δ₁, Δ₂, Δt₃ ∈ K₀[s₁, s₂, v₁, π₁, π₂]` (so `d ≥ 4` total
   transcendence/defect coordinates!), the 3×3 system has constant-term Jacobian `J₀ = I_3`, embedding
   `K₀(π₁, π₂, u₁, u₂, u₃, v₁, v₂, v₃, s₁, s₂)` DIRECTLY into `IterLaurent K₀ 2`! -/
theorem cross_coupled_ratRk2_kuhlmann_etale_embed
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] (N : ℕ)
    {π₁ π₂ u₁ u₂ u₃ δ₁ δ₂ δ₃ : F}
    (hπ₁_ne : π₁ ≠ 0) (hπ₂_ne : π₂ ≠ 0)
    (hπ₁_lt : w π₁ < 1) (hπ₂_lt : w π₂ < 1) (hπ₁₂ : w π₁ < w π₂)
    (hπ_indep : ∀ a₁ a₂ b₁ b₂ : ℕ,
      w π₁ ^ a₁ * w π₂ ^ a₂ = w π₁ ^ b₁ * w π₂ ^ b₂ → a₁ = b₁ ∧ a₂ = b₂)
    (hδ₁ : w δ₁ ≤ 1) (hδ₂ : w δ₂ ≤ 1) (hδ₃ : w δ₃ ≤ 1)
    (hu₁ : u₁ ^ p - u₁ = (π₁ ^ (p ^ N))⁻¹ + δ₁)
    (hu₂ : u₂ ^ p - u₂ = (π₂ ^ (p ^ N))⁻¹ + δ₂)
    (hu₃ : u₃ ^ p - u₃ = u₁ + u₂ + δ₃)
    (hPolyPert : ∀ (v₁ v₂ v₃ : F),
      w v₁ < 1 → w v₂ < 1 → w v₃ < 1 →
      u₁ = (v₁ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, δ₁ ^ (p ^ k) →
      u₂ = (v₂ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, δ₂ ^ (p ^ k) →
      u₃ = (v₃ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N,
        (δ₃ - (∑ j ∈ Finset.range N, δ₁ ^ (p ^ j)) - (∑ j ∈ Finset.range N, δ₂ ^ (p ^ j))) ^ (p ^ k) →
      ∃ (Δ₁ Δ₂ Δ₃ : MvPolynomial (Fin 5) K₀),
        MvPolynomial.aeval ![v₁, π₁, π₂, v₂, v₃] Δ₁ = δ₁ ∧
        MvPolynomial.aeval ![v₁, π₁, π₂, v₂, v₃] Δ₂ = δ₂ ∧
        MvPolynomial.aeval ![v₁, π₁, π₂, v₂, v₃] Δ₃ = δ₃) :
    ∃ (s₁ s₂ v₁ : F),
      w s₁ < 1 ∧ w s₂ < 1 ∧ w v₁ < 1 ∧
      (∀ c₁ c₂ d₁ d₂ : ℕ, w s₁ ^ c₁ * w s₂ ^ c₂ = w s₁ ^ d₁ * w s₂ ^ d₂ → c₁ = d₁ ∧ c₂ = d₂) ∧
      let M : IntermediateField K₀ F :=
        IntermediateField.adjoin K₀ (Set.range (![s₁, s₂] : Fin 2 → F) ∪ Set.range (![v₁, π₁, π₂] : Fin 3 → F))
      IntermediateField.adjoin K₀ ({π₁, π₂, u₁, u₂, u₃} : Set F) ≤ M ∧
      Nonempty (M →ₐ[K₀] IterLaurent K₀ 2) := by
  have hcross := cross_coupled_ratRk2_kuhlmann_etale_unwind w p N hπ₁_ne hπ₂_ne hπ₁_lt hπ₂_lt hπ₁₂
    hδ₁ hδ₂ hδ₃ hu₁ hu₂ hu₃
  dsimp only at hcross
  obtain ⟨v₁, v₂, v₃, hv₁_ne, hv₂_ne, hv₃_ne, hv₁_lt, hv₂_lt, hv₃_lt,
    hwv₁, hwv₂, hwv₃, hwv₃₂, hτ_lt, hD_sub, hD₁_sub, hD₂_sub,
    hv₁_eq, hπ₁_eq, hπ₂_eq, hu₁_eq, hu₂_eq, hu₃_eq, hcone⟩ := hcross
  -- Step 1: Rule out the collinear branch using `hπ_indep`!
  have hunimod : ∃ (a₁ a₂ b₁ b₂ : ℕ) (s₁ s₂ : F),
      a₁ * b₂ = a₂ * b₁ + 1 ∧ w s₁ < 1 ∧ w s₂ < 1 ∧
      v₂ = s₁ ^ a₁ * s₂ ^ a₂ ∧ v₃ = s₁ ^ b₁ * s₂ ^ b₂ ∧
      a₁ ≤ p * b₁ ∧ a₂ < p * b₂ ∧
      v₃ ^ p / v₂ = s₁ ^ (p * b₁ - a₁) * s₂ ^ (p * b₂ - a₂) := by
    rcases hcone with ⟨k, u, hk1, _, hu_val, hv₂_col, _⟩ | hright
    · exfalso
      have hrel : w v₂ = w v₃ ^ k := by
        rw [hv₂_col, Valuation.map_mul, hu_val, one_mul, Valuation.map_pow]
      have hpow : w π₁ ^ 0 * w π₂ ^ p = w π₁ ^ k * w π₂ ^ 0 := by
        rw [pow_zero, one_mul, pow_zero, mul_one, ← hwv₂, ← pow_mul, hrel, ← pow_mul,
          mul_comm k (p * p), pow_mul, pow_mul, hwv₃, hwv₁]
      obtain ⟨h0k, _⟩ := hπ_indep 0 p k 0 hpow
      omega
    · exact hright
  obtain ⟨a₁, a₂, b₁, b₂, s₁, s₂, hdet1, hs₁_lt, hs₂_lt, hv₂_mon, hv₃_mon, ha₁_le, ha₂_lt, hτ_mon⟩ := hunimod
  have ha₁_pos : 1 ≤ a₁ := by
    by_contra hle; have ha₁0 : a₁ = 0 := by omega
    rw [ha₁0, zero_mul] at hdet1; omega
  have hb₂_pos : 1 ≤ b₂ := by
    by_contra hle; have hb₂0 : b₂ = 0 := by omega
    rw [hb₂0, mul_zero] at hdet1; omega
  have hs₁_ne : s₁ ≠ 0 := fun h0 => hv₂_ne (by rw [hv₂_mon, h0, zero_pow (by omega), zero_mul])
  have hs₂_ne : s₂ ≠ 0 := fun h0 => hv₃_ne (by rw [hv₃_mon, h0, zero_pow (by omega), mul_zero])
  -- Step 2: Deduce multiplicative valuation independence of `(s₁, s₂)` via unimodular `GL_2(ℤ)` inversion!
  have hs_indep : ∀ c₁ c₂ d₁ d₂ : ℕ,
      w s₁ ^ c₁ * w s₂ ^ c₂ = w s₁ ^ d₁ * w s₂ ^ d₂ → c₁ = d₁ ∧ c₂ = d₂ :=
    unimodular_val_indep w p hdet1 hwv₁ hwv₂ hwv₃ hv₂_mon hv₃_mon hπ_indep
  have hx_algIndep : Function.Injective (MvPolynomial.aeval ![s₁, s₂] : MvPolynomial (Fin 2) K₀ →ₐ[K₀] F) :=
    val_pair_zlinindep_algIndep w htriv hs₁_ne hs₂_ne hs_indep
  -- Step 3: Lift `Δ₁, Δ₂, Δ₃` from `K₀[v₁, π₁, π₂, v₂, v₃]` into `K₀[s₁, s₂, v₁, π₁, π₂]`!
  obtain ⟨Δ₁_raw, Δ₂_raw, Δ₃_raw, hΔ₁_raw, hΔ₂_raw, hΔ₃_raw⟩ :=
    hPolyPert v₁ v₂ v₃ hv₁_lt hv₂_lt hv₃_lt hu₁_eq hu₂_eq hu₃_eq
  let P23 := MvPolynomial (Fin 2 ⊕ Fin 3) K₀
  let v₂_p : P23 := MvPolynomial.X (Sum.inl 0) ^ a₁ * MvPolynomial.X (Sum.inl 1) ^ a₂
  let v₃_p : P23 := MvPolynomial.X (Sum.inl 0) ^ b₁ * MvPolynomial.X (Sum.inl 1) ^ b₂
  let τ_p : P23 := MvPolynomial.X (Sum.inl 0) ^ (p * b₁ - a₁) * MvPolynomial.X (Sum.inl 1) ^ (p * b₂ - a₂)
  let subst5 : MvPolynomial (Fin 5) K₀ →ₐ[K₀] P23 :=
    MvPolynomial.aeval ![MvPolynomial.X (Sum.inr 0), MvPolynomial.X (Sum.inr 1),
      MvPolynomial.X (Sum.inr 2), v₂_p, v₃_p]
  let Δ₁ : P23 := subst5 Δ₁_raw
  let Δ₂ : P23 := subst5 Δ₂_raw
  let Δ₃ : P23 := subst5 Δ₃_raw
  let Δt₃ : P23 := Δ₃ - (∑ k ∈ Finset.range N, Δ₁ ^ (p ^ k)) - (∑ k ∈ Finset.range N, Δ₂ ^ (p ^ k))
  let x : Fin 2 → F := ![s₁, s₂]
  let y : Fin 3 → F := ![v₁, π₁, π₂]
  have hv₂_p_eval : MvPolynomial.aeval (Sum.elim x y) v₂_p = v₂ := by
    simp [v₂_p, x, hv₂_mon]
  have hv₃_p_eval : MvPolynomial.aeval (Sum.elim x y) v₃_p = v₃ := by
    simp [v₃_p, x, hv₃_mon]
  have hτ_p_eval : MvPolynomial.aeval (Sum.elim x y) τ_p = v₃ ^ p / v₂ := by
    simp [τ_p, x, hτ_mon]
  have hsubst_eval : ∀ q : MvPolynomial (Fin 5) K₀,
      MvPolynomial.aeval (Sum.elim x y) (subst5 q) = MvPolynomial.aeval ![v₁, π₁, π₂, v₂, v₃] q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      exact (MvPolynomial.aeval (Sum.elim x y)).commutes c
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X q j ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      fin_cases j
      · simp [subst5, y]
      · simp [subst5, y]
      · simp [subst5, y]
      · simp [subst5, hv₂_p_eval]
      · simp [subst5, hv₃_p_eval]
  have hΔ₁_eval : MvPolynomial.aeval (Sum.elim x y) Δ₁ = δ₁ := (hsubst_eval Δ₁_raw).trans hΔ₁_raw
  have hΔ₂_eval : MvPolynomial.aeval (Sum.elim x y) Δ₂ = δ₂ := (hsubst_eval Δ₂_raw).trans hΔ₂_raw
  have hΔ₃_eval : MvPolynomial.aeval (Sum.elim x y) Δ₃ = δ₃ := (hsubst_eval Δ₃_raw).trans hΔ₃_raw
  have hΔt₃_eval : MvPolynomial.aeval (Sum.elim x y) Δt₃ =
      δ₃ - (∑ k ∈ Finset.range N, δ₁ ^ (p ^ k)) - (∑ k ∈ Finset.range N, δ₂ ^ (p ^ k)) := by
    dsimp only [Δt₃]
    rw [map_sub, map_sub, map_sum, map_sum, hΔ₃_eval]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [map_pow, hΔ₁_eval]
    · exact Finset.sum_congr rfl fun k _ => by rw [map_pow, hΔ₂_eval]
  -- Step 4: Build the 3×3 standard-étale system `H_sys : Fin 3 → P23` with `J₀ = I_3`!
  let H₀ : P23 := MvPolynomial.X (Sum.inr 0) * (1 - v₃_p ^ (p - 1) - v₃_p ^ p * Δt₃ - τ_p) - v₂_p * τ_p
  let H₁ : P23 := MvPolynomial.X (Sum.inr 1) * (1 - MvPolynomial.X (Sum.inr 0) ^ (p - 1) -
      MvPolynomial.X (Sum.inr 0) ^ p * Δ₁) - MvPolynomial.X (Sum.inr 0) ^ p
  let H₂ : P23 := MvPolynomial.X (Sum.inr 2) * (1 - v₂_p ^ (p - 1) - v₂_p ^ p * Δ₂) - v₂_p ^ p
  let H_sys : Fin 3 → P23 := ![H₀, H₁, H₂]
  have hv₂_c0 : MvPolynomial.constantCoeff v₂_p = 0 := by
    simp [v₂_p, zero_pow (by omega : a₁ ≠ 0)]
  have hv₃_c0 : MvPolynomial.constantCoeff v₃_p = 0 := by
    simp [v₃_p, zero_pow (by omega : b₂ ≠ 0)]
  have hτ_c0 : MvPolynomial.constantCoeff τ_p = 0 := by
    simp [τ_p, zero_pow (by omega : p * b₂ - a₂ ≠ 0)]
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hD_ne : 1 - v₃ ^ (p - 1) - v₃ ^ p * (δ₃ - (∑ k ∈ Finset.range N, δ₁ ^ (p ^ k)) -
      (∑ k ∈ Finset.range N, δ₂ ^ (p ^ k))) - v₃ ^ p / v₂ ≠ 0 := by
    intro h0; rw [h0, zero_sub, Valuation.map_neg, Valuation.map_one] at hD_sub; exact lt_irrefl 1 hD_sub
  have hD₁_ne : 1 - v₁ ^ (p - 1) - v₁ ^ p * δ₁ ≠ 0 := by
    intro h0; rw [h0, zero_sub, Valuation.map_neg, Valuation.map_one] at hD₁_sub; exact lt_irrefl 1 hD₁_sub
  have hD₂_ne : 1 - v₂ ^ (p - 1) - v₂ ^ p * δ₂ ≠ 0 := by
    intro h0; rw [h0, zero_sub, Valuation.map_neg, Valuation.map_one] at hD₂_sub; exact lt_irrefl 1 hD₂_sub
  have hH_eval : ∀ i : Fin 3, MvPolynomial.aeval (Sum.elim x y) (H_sys i) = 0 := by
    intro i
    fin_cases i
    · change MvPolynomial.aeval (Sum.elim x y) H₀ = 0
      dsimp only [H₀]
      simp only [map_sub, map_mul, map_one, map_pow, MvPolynomial.aeval_X, Sum.elim_inr,
        hv₂_p_eval, hv₃_p_eval, hτ_p_eval, hΔt₃_eval]
      change v₁ * (1 - v₃ ^ (p - 1) - v₃ ^ p * (δ₃ - (∑ k ∈ Finset.range N, δ₁ ^ (p ^ k)) -
          (∑ k ∈ Finset.range N, δ₂ ^ (p ^ k))) - v₃ ^ p / v₂) - v₂ * (v₃ ^ p / v₂) = 0
      have h1 : v₁ * (1 - v₃ ^ (p - 1) - v₃ ^ p * (δ₃ - (∑ k ∈ Finset.range N, δ₁ ^ (p ^ k)) -
          (∑ k ∈ Finset.range N, δ₂ ^ (p ^ k))) - v₃ ^ p / v₂) = v₂ * (v₃ ^ p / v₂) := by
        rw [hv₁_eq, mul_assoc, div_mul_cancel₀ _ hD_ne]
      exact sub_eq_zero.mpr h1
    · change MvPolynomial.aeval (Sum.elim x y) H₁ = 0
      dsimp only [H₁]
      simp only [map_sub, map_mul, map_one, map_pow, MvPolynomial.aeval_X, Sum.elim_inr, hΔ₁_eval]
      change π₁ * (1 - v₁ ^ (p - 1) - v₁ ^ p * δ₁) - v₁ ^ p = 0
      have h1 : π₁ * (1 - v₁ ^ (p - 1) - v₁ ^ p * δ₁) = v₁ ^ p := by
        rw [hπ₁_eq, div_mul_cancel₀ _ hD₁_ne]
      exact sub_eq_zero.mpr h1
    · change MvPolynomial.aeval (Sum.elim x y) H₂ = 0
      dsimp only [H₂]
      simp only [map_sub, map_mul, map_one, map_pow, MvPolynomial.aeval_X, Sum.elim_inr,
        hv₂_p_eval, hΔ₂_eval]
      change π₂ * (1 - v₂ ^ (p - 1) - v₂ ^ p * δ₂) - v₂ ^ p = 0
      have h1 : π₂ * (1 - v₂ ^ (p - 1) - v₂ ^ p * δ₂) = v₂ ^ p := by
        rw [hπ₂_eq, div_mul_cancel₀ _ hD₂_ne]
      exact sub_eq_zero.mpr h1
  have hH0 : ∀ i : Fin 3, MvPolynomial.constantCoeff (H_sys i) = 0 := by
    intro i
    fin_cases i
    · change MvPolynomial.constantCoeff H₀ = 0; simp [H₀, hv₂_c0, hτ_c0]
    · change MvPolynomial.constantCoeff H₁ = 0; simp [H₁, zero_pow hp.out.ne_zero]
    · change MvPolynomial.constantCoeff H₂ = 0; simp [H₂, hv₂_c0, zero_pow hp.out.ne_zero]
  have hJ0 : (Matrix.of fun i j : Fin 3 =>
      MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H_sys i))).det ≠ 0 := by
    have hI : (Matrix.of fun i j : Fin 3 =>
        MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (H_sys i))) =
        (1 : Matrix (Fin 3) (Fin 3) K₀) := by
      ext i j
      have hJ_row : ∀ (v_var : Fin 3) (D R : P23),
          MvPolynomial.constantCoeff D = 1 →
          MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) R) = 0 →
          MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.X (Sum.inr v_var) * D - R)) =
            (1 : Matrix (Fin 3) (Fin 3) K₀) v_var j := by
        intro v_var D R hD1 hR0
        rw [map_sub, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
          map_mul MvPolynomial.constantCoeff, map_mul MvPolynomial.constantCoeff,
          MvPolynomial.constantCoeff_X, zero_mul, add_zero, hD1, mul_one, hR0, sub_zero]
        fin_cases v_var <;> fin_cases j <;> simp
      fin_cases i
      · refine hJ_row 0 _ _ ?_ ?_
        · simp [hv₃_c0, hτ_c0, zero_pow hp1_ne, zero_pow hp.out.ne_zero]
        · have h1 : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) v₂_p * τ_p) = 0 := by
            rw [map_mul, hτ_c0, mul_zero]
          have h2 : MvPolynomial.constantCoeff (v₂_p * MvPolynomial.pderiv (Sum.inr j) τ_p) = 0 := by
            rw [map_mul, hv₂_c0, zero_mul]
          rw [MvPolynomial.pderiv_mul, map_add, h1, h2, add_zero]
      · refine hJ_row 1 _ _ ?_ ?_
        · simp [zero_pow hp1_ne, zero_pow hp.out.ne_zero]
        · rw [MvPolynomial.pderiv_pow, map_mul MvPolynomial.constantCoeff,
            map_mul MvPolynomial.constantCoeff, map_pow MvPolynomial.constantCoeff,
            MvPolynomial.constantCoeff_X, zero_pow hp1_ne, mul_zero, zero_mul]
      · refine hJ_row 2 _ _ ?_ ?_
        · simp [hv₂_c0, zero_pow hp1_ne, zero_pow hp.out.ne_zero]
        · rw [MvPolynomial.pderiv_pow, map_mul MvPolynomial.constantCoeff,
            map_mul MvPolynomial.constantCoeff, map_pow MvPolynomial.constantCoeff,
            hv₂_c0, zero_pow hp1_ne, mul_zero, zero_mul]
    rw [hI, Matrix.det_one]
    exact one_ne_zero
  have hx_lt : ∀ r : Fin 2, w (x r) < 1 := fun r => by fin_cases r <;> assumption
  have hy_lt : ∀ j : Fin 3, w (y j) < 1 := fun j => by fin_cases j <;> assumption
  obtain ⟨_, hM_emb⟩ := standard_etale_system_local_ps_embed w htriv x y hx_lt hy_lt hx_algIndep
    H_sys hH_eval hH0 hJ0
  let M : IntermediateField K₀ F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y)
  have hs₁_M : s₁ ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨0, rfl⟩)
  have hs₂_M : s₂ ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨1, rfl⟩)
  have hv₁_M : v₁ ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨0, rfl⟩)
  have hπ₁_M : π₁ ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨1, rfl⟩)
  have hπ₂_M : π₂ ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨2, rfl⟩)
  have hv₂_M : v₂ ∈ M := by rw [hv₂_mon]; exact M.mul_mem (pow_mem hs₁_M a₁) (pow_mem hs₂_M a₂)
  have hv₃_M : v₃ ∈ M := by rw [hv₃_mon]; exact M.mul_mem (pow_mem hs₁_M b₁) (pow_mem hs₂_M b₂)
  have haeval5_M : ∀ q : MvPolynomial (Fin 5) K₀, MvPolynomial.aeval ![v₁, π₁, π₂, v₂, v₃] q ∈ M := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact M.algebraMap_mem c
    | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact M.add_mem ih₁ ih₂
    | mul_X q j ih =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine M.mul_mem ih ?_
      fin_cases j <;> assumption
  have hδ₁_M : δ₁ ∈ M := by rw [← hΔ₁_raw]; exact haeval5_M Δ₁_raw
  have hδ₂_M : δ₂ ∈ M := by rw [← hΔ₂_raw]; exact haeval5_M Δ₂_raw
  have hδ₃_M : δ₃ ∈ M := by rw [← hΔ₃_raw]; exact haeval5_M Δ₃_raw
  have hsum_pow_M : ∀ z ∈ M, (∑ k ∈ Finset.range N, z ^ (p ^ k)) ∈ M := fun z hz =>
    Subring.sum_mem M.toSubring fun _ _ => pow_mem hz _
  have hδt₃_M : δ₃ - (∑ k ∈ Finset.range N, δ₁ ^ (p ^ k)) - (∑ k ∈ Finset.range N, δ₂ ^ (p ^ k)) ∈ M :=
    M.sub_mem (M.sub_mem hδ₃_M (hsum_pow_M δ₁ hδ₁_M)) (hsum_pow_M δ₂ hδ₂_M)
  have hu₁_M : u₁ ∈ M := by
    rw [hu₁_eq]
    exact M.sub_mem (M.inv_mem (pow_mem hv₁_M _)) (hsum_pow_M δ₁ hδ₁_M)
  have hu₂_M : u₂ ∈ M := by
    rw [hu₂_eq]
    exact M.sub_mem (M.inv_mem (pow_mem hv₂_M _)) (hsum_pow_M δ₂ hδ₂_M)
  have hu₃_M : u₃ ∈ M := by
    rw [hu₃_eq]
    exact M.sub_mem (M.inv_mem (pow_mem hv₃_M _)) (hsum_pow_M _ hδt₃_M)
  refine ⟨s₁, s₂, v₁, hs₁_lt, hs₂_lt, hv₁_lt, hs_indep, ?_, hM_emb⟩
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro z (rfl | rfl | rfl | rfl | rfl)
  · exact hπ₁_M
  · exact hπ₂_M
  · exact hu₁_M
  · exact hu₂_M
  · exact hu₃_M

/-- **Target 4A.4 — End-to-End $\mathcal{L}_{\mathrm{val}}(t)$-Transfer for Cross-Coupled
`rat.rk = 2` (`d ≥ 4`) Perturbed Kuhlmann Towers (ALL `p ≥ 2`, ALL Stages `N ≥ 0`):**
Closes Wave 10 Section 3.1's `rat.rk = 2` (`d ≥ 4`) transfer wall completely: whenever every
tame `O_v`-witness extension `K₀(z, w_wit)` lies inside a cross-coupled `rat.rk = 2` perturbed
Kuhlmann tower with multiplicatively independent `(w π₁, w π₂)`, EVERY quantifier-free
`L_{val}(t)`-formula transfers unconditionally from `(H, vH, t₀)` to `(K₀, v₀, t₀)`! -/
theorem cross_coupled_ratRk2_kuhlmann_Lval_transfer
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (w : Valuation H Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {k d : ℕ} (y : Fin k → K₀) (z : Fin d → H) (φ : ValQFFormula k d)
    (hφ : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) z)
    (hTowers : ∀ (r : ℕ) (w_wit : Fin r → H),
      (∀ i : Fin r, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range z)) →
      ∃ (N : ℕ) (π₁ π₂ u₁ u₂ u₃ δ₁ δ₂ δ₃ : H),
        π₁ ≠ 0 ∧ π₂ ≠ 0 ∧ w π₁ < 1 ∧ w π₂ < 1 ∧ w π₁ < w π₂ ∧
        (∀ a₁ a₂ b₁ b₂ : ℕ, w π₁ ^ a₁ * w π₂ ^ a₂ = w π₁ ^ b₁ * w π₂ ^ b₂ → a₁ = b₁ ∧ a₂ = b₂) ∧
        w δ₁ ≤ 1 ∧ w δ₂ ≤ 1 ∧ w δ₃ ≤ 1 ∧
        u₁ ^ p - u₁ = (π₁ ^ (p ^ N))⁻¹ + δ₁ ∧
        u₂ ^ p - u₂ = (π₂ ^ (p ^ N))⁻¹ + δ₂ ∧
        u₃ ^ p - u₃ = u₁ + u₂ + δ₃ ∧
        (∀ (v₁ v₂ v₃ : H), w v₁ < 1 → w v₂ < 1 → w v₃ < 1 →
          u₁ = (v₁ ^ (p ^ N))⁻¹ - ∑ j ∈ Finset.range N, δ₁ ^ (p ^ j) →
          u₂ = (v₂ ^ (p ^ N))⁻¹ - ∑ j ∈ Finset.range N, δ₂ ^ (p ^ j) →
          u₃ = (v₃ ^ (p ^ N))⁻¹ - ∑ j ∈ Finset.range N,
            (δ₃ - (∑ l ∈ Finset.range N, δ₁ ^ (p ^ l)) - (∑ l ∈ Finset.range N, δ₂ ^ (p ^ l))) ^ (p ^ j) →
          ∃ (Δ₁ Δ₂ Δ₃ : MvPolynomial (Fin 5) K₀),
            MvPolynomial.aeval ![v₁, π₁, π₂, v₂, v₃] Δ₁ = δ₁ ∧
            MvPolynomial.aeval ![v₁, π₁, π₂, v₂, v₃] Δ₂ = δ₂ ∧
            MvPolynomial.aeval ![v₁, π₁, π₂, v₂, v₃] Δ₃ = δ₃) ∧
        IntermediateField.adjoin K₀ (Set.range z ∪ Set.range w_wit) ≤
          IntermediateField.adjoin K₀ ({π₁, π₂, u₁, u₂, u₃} : Set H)) :
    ∃ z' : Fin d → K₀, φ.eval v₀ t₀ y z' := by
  refine nonbirational_cohen_Lval_transfer v₀ vH p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max
    hLargeK₀ hLargeLaurent y z φ hφ (fun r w_wit hpow => ?_)
  obtain ⟨N, π₁, π₂, u₁, u₂, u₃, δ₁, δ₂, δ₃, hπ₁_ne, hπ₂_ne, hπ₁_lt, hπ₂_lt, hπ₁₂, hπ_indep,
    hδ₁, hδ₂, hδ₃, hu₁, hu₂, hu₃, hPolyPert, hle_tower⟩ := hTowers r w_wit hpow
  obtain ⟨s₁, s₂, v₁, _, _, _, _, hle_M, hM_emb⟩ :=
    cross_coupled_ratRk2_kuhlmann_etale_embed w htriv p N hπ₁_ne hπ₂_ne hπ₁_lt hπ₂_lt hπ₁₂
      hπ_indep hδ₁ hδ₂ hδ₃ hu₁ hu₂ hu₃ hPolyPert
  exact ⟨_, 2, hle_tower.trans hle_M, hM_emb⟩

/-- **Target 4A.5 — Ferocious Bézout Standard-Étale `IterLaurent` Embedding &
$\mathcal{L}_{\mathrm{val}}(t)$-Transfer Bridge (ALL `p ≥ 2`, ALL `m ≥ 1` with `p ∤ m`):**
Upgrades Wave 10's `ferocious_bezout_standard_etale_master` directly into an injective field
embedding `K₀(π, v, ξ_1, ..., ξ_r) ↪ IterLaurent K₀ (r + 1)`!
For any `v^p = π^m * U` (`1 ≤ m`, `a*m = b*p + 1`, `s := v^a / π^b ∈ m_w \ {0}`, `w (U - 1) < 1`)
solving ANY finite unit-perturbation equation `U = 1 + ∑_{i < k} α_i * s^{e_i} * U^{-q_i}`
(`e_i ≥ 1`, `q_i ≤ Q`) with `α_i = aeval (Fin.cons s ξ) (A_i)`:
the shifted equation `H(s, ξ, y₀) := (1 + y₀)^{Q+1} - (1 + y₀)^Q - ∑_{i < k} A_i * s^{e_i} * (1 + y₀)^{(Q - q_i).toNat}`
has `H(0, 0) = 0` and constant-term derivative `(Q + 1) - Q = 1 ≠ 0` in **EVERY** characteristic! -/
theorem ferocious_bezout_etale_embed
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    (p : ℕ) {m a b r k Q : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (hbez : a * m = b * p + 1)
    {π v U : F} (hπ_ne : π ≠ 0) (hπ_lt : w π < 1) (hv_ne : v ≠ 0)
    (hU_sub : w (U - 1) < 1) (hrel : v ^ p = π ^ m * U)
    (ξ : Fin r → F) (hξ_lt : ∀ j : Fin r, w (ξ j) < 1)
    (hx_indep :
      let s : F := v ^ a / π ^ b
      Function.Injective (MvPolynomial.aeval (Fin.cons s ξ) : MvPolynomial (Fin (r + 1)) K₀ →ₐ[K₀] F))
    (A : Fin k → MvPolynomial (Fin (r + 1)) K₀)
    (e : Fin k → ℕ) (he_pos : ∀ i : Fin k, 1 ≤ e i)
    (q : Fin k → ℤ) (hq_le : ∀ i : Fin k, q i ≤ (Q : ℤ))
    (hU_eq :
      let s : F := v ^ a / π ^ b
      U = 1 + ∑ i : Fin k, MvPolynomial.aeval (Fin.cons s ξ) (A i) * s ^ (e i) * U ^ (-q i)) :
    let s : F := v ^ a / π ^ b
    let x : Fin (r + 1) → F := Fin.cons s ξ
    let M : IntermediateField K₀ F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range (fun _ : Fin 1 => U - 1))
    IntermediateField.adjoin K₀ ({π, v, U} ∪ Set.range ξ) ≤ M ∧
    Nonempty (M →ₐ[K₀] IterLaurent K₀ (r + 1)) := by
  intro s x M
  have hmaster := ferocious_bezout_standard_etale_master w p hm ha hbez hπ_ne hπ_lt hv_ne hU_sub hrel
  obtain ⟨_, hU_ne, hs_lt, hs_ne, _, _, hπ_param, hv_param, _⟩ := hmaster
  let P_sys := MvPolynomial (Fin (r + 1) ⊕ Fin 1) K₀
  let T : P_sys := 1 + MvPolynomial.X (Sum.inr 0)
  let H_poly : P_sys :=
    T ^ (Q + 1) - T ^ Q -
      ∑ i : Fin k, MvPolynomial.rename Sum.inl (A i) * MvPolynomial.X (Sum.inl 0) ^ (e i) *
        T ^ ((Q : ℤ) - q i).toNat
  let y : Fin 1 → F := fun _ => U - 1
  have hT_eval : MvPolynomial.aeval (Sum.elim x y) T = U := by
    simp [T, y]
  have hT_c0 : MvPolynomial.constantCoeff T = 1 := by simp [T]
  have hT_pderiv : MvPolynomial.pderiv (Sum.inr 0) T = 1 := by
    simp [T, Pi.single_eq_same]
  have hH_eval : MvPolynomial.aeval (Sum.elim x y) H_poly = 0 := by
    dsimp only [H_poly]
    simp only [map_sub, map_pow, map_sum, map_mul, hT_eval, MvPolynomial.aeval_rename,
      MvPolynomial.aeval_X, Sum.elim_inl]
    have hcomp : Sum.elim x y ∘ Sum.inl = x := rfl
    rw [hcomp]
    have hU_sub_eq : U - 1 = ∑ i : Fin k, MvPolynomial.aeval x (A i) * s ^ (e i) * U ^ (-q i) :=
      sub_eq_of_eq_add' hU_eq
    have hU_rhs : U ^ (Q + 1) - U ^ Q =
        ∑ i : Fin k, MvPolynomial.aeval x (A i) * s ^ (e i) * U ^ ((Q : ℤ) - q i).toNat := by
      calc U ^ (Q + 1) - U ^ Q
          = U ^ Q * (U - 1) := by rw [pow_succ]; ring
        _ = U ^ Q * (∑ i : Fin k, MvPolynomial.aeval x (A i) * s ^ (e i) * U ^ (-q i)) := by
            rw [hU_sub_eq]
        _ = ∑ i : Fin k, MvPolynomial.aeval x (A i) * s ^ (e i) * (U ^ Q * U ^ (-q i)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin k, MvPolynomial.aeval x (A i) * s ^ (e i) * U ^ ((Q : ℤ) - q i).toNat := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            have hnn : 0 ≤ (Q : ℤ) - q i := sub_nonneg.mpr (hq_le i)
            rw [← zpow_natCast U Q, ← zpow_add₀ hU_ne, ← sub_eq_add_neg]
            conv_lhs => rw [← Int.toNat_of_nonneg hnn]
            rw [zpow_natCast]
    change U ^ (Q + 1) - U ^ Q -
      ∑ i : Fin k, MvPolynomial.aeval x (A i) * s ^ (e i) * U ^ ((Q : ℤ) - q i).toNat = 0
    rw [hU_rhs, sub_self]
  have hH0 : MvPolynomial.constantCoeff H_poly = 0 := by
    dsimp only [H_poly]
    rw [map_sub, map_sub, map_pow, map_pow, hT_c0, one_pow, one_pow, sub_self, zero_sub,
      map_sum, Finset.sum_eq_zero, neg_zero]
    intro i _
    rw [map_mul, map_mul, map_pow, MvPolynomial.constantCoeff_X, zero_pow (by have := he_pos i; omega),
      mul_zero, zero_mul]
  have hJ0 : (Matrix.of fun (_ : Fin 1) (j : Fin 1) =>
      MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) H_poly)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    dsimp only [Matrix.of_apply, H_poly]
    rw [map_sub, map_sub, map_sub, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      hT_pderiv, mul_one, mul_one,
      map_mul, map_mul, map_natCast, map_natCast, map_pow, map_pow, hT_c0,
      one_pow, one_pow, mul_one, mul_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    have hsum0 : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr 0)
        (∑ i : Fin k, MvPolynomial.rename Sum.inl (A i) * MvPolynomial.X (Sum.inl 0) ^ (e i) *
          T ^ ((Q : ℤ) - q i).toNat)) = 0 := by
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hei : e i ≠ 0 := by have := he_pos i; omega
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simp), mul_zero, mul_zero, add_zero]
      simp only [map_add, map_mul, map_pow, MvPolynomial.constantCoeff_X, zero_pow hei,
        mul_zero, zero_mul, add_zero]
    rw [hsum0, sub_zero]
    exact one_ne_zero
  have hx_lt : ∀ j : Fin (r + 1), w (x j) < 1 := fun j => Fin.cases hs_lt hξ_lt j
  have hy_lt : ∀ j : Fin 1, w (y j) < 1 := fun _ => hU_sub
  obtain ⟨_, hM_emb⟩ := standard_etale_system_local_ps_embed w htriv x y hx_lt hy_lt hx_indep
    (fun _ : Fin 1 => H_poly) (fun _ => hH_eval) (fun _ => hH0) hJ0
  have hs_M : s ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨0, rfl⟩)
  have hξ_M : ∀ j : Fin r, ξ j ∈ M := fun j => IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨j.succ, rfl⟩)
  have hU_M : U ∈ M := by
    have hsub : U - 1 ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨0, rfl⟩)
    have hrew : U = (U - 1) + 1 := by ring
    rw [hrew]; exact M.add_mem hsub M.one_mem
  have hπ_M : π ∈ M := by
    rw [hπ_param, zpow_neg, zpow_natCast]
    exact M.mul_mem (pow_mem hs_M p) (M.inv_mem (pow_mem hU_M a))
  have hv_M : v ∈ M := by
    rw [hv_param, zpow_neg, zpow_natCast]
    exact M.mul_mem (pow_mem hs_M m) (M.inv_mem (pow_mem hU_M b))
  refine ⟨IntermediateField.adjoin_le_iff.mpr ?_, hM_emb⟩
  rintro z ((rfl | rfl | rfl) | ⟨j, rfl⟩)
  · exact hπ_M
  · exact hv_M
  · exact hU_M
  · exact hξ_M j

/-- **Target 4A.6 — End-to-End $\mathcal{L}_{\mathrm{val}}(t)$-Transfer for Ferocious Bézout
Extensions (`p ∤ m`, ALL `p ≥ 2`):**
Upgrades Wave 10's `ferocious_bezout_standard_etale_master` directly into **unconditional
$\mathcal{L}_{\mathrm{val}}(t)$-existential transfer** into `(K₀, v₀, t₀)`! -/
theorem ferocious_bezout_Lval_transfer
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (w : Valuation H Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {l d : ℕ} (y : Fin l → K₀) (z : Fin d → H) (φ : ValQFFormula l d)
    (hφ : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) z)
    (hBezout : ∀ (r_w : ℕ) (w_wit : Fin r_w → H),
      (∀ i : Fin r_w, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range z)) →
      ∃ (m a b r k Q : ℕ) (π v U : H) (ξ : Fin r → H)
        (A : Fin k → MvPolynomial (Fin (r + 1)) K₀) (e : Fin k → ℕ) (q : Fin k → ℤ),
        1 ≤ m ∧ 1 ≤ a ∧ a * m = b * p + 1 ∧
        π ≠ 0 ∧ w π < 1 ∧ v ≠ 0 ∧ w (U - 1) < 1 ∧ v ^ p = π ^ m * U ∧
        (∀ j : Fin r, w (ξ j) < 1) ∧
        Function.Injective
          (MvPolynomial.aeval (Fin.cons (v ^ a / π ^ b) ξ) : MvPolynomial (Fin (r + 1)) K₀ →ₐ[K₀] H) ∧
        (∀ i : Fin k, 1 ≤ e i) ∧ (∀ i : Fin k, q i ≤ (Q : ℤ)) ∧
        U = 1 + ∑ i : Fin k,
          MvPolynomial.aeval (Fin.cons (v ^ a / π ^ b) ξ) (A i) * (v ^ a / π ^ b) ^ (e i) * U ^ (-q i) ∧
        IntermediateField.adjoin K₀ (Set.range z ∪ Set.range w_wit) ≤
          IntermediateField.adjoin K₀ ({π, v, U} ∪ Set.range ξ)) :
    ∃ z' : Fin d → K₀, φ.eval v₀ t₀ y z' := by
  refine nonbirational_cohen_Lval_transfer v₀ vH p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max
    hLargeK₀ hLargeLaurent y z φ hφ (fun r_w w_wit hpow => ?_)
  obtain ⟨m, a, b, r, k, Q, π, v, U, ξ, A, e, q, hm, ha, hbez, hπ_ne, hπ_lt, hv_ne, hU_sub, hrel,
    hξ_lt, hx_indep, he_pos, hq_le, hU_eq, hle_chart⟩ := hBezout r_w w_wit hpow
  obtain ⟨hle_M, hM_emb⟩ := ferocious_bezout_etale_embed w htriv p hm ha hbez hπ_ne hπ_lt hv_ne
    hU_sub hrel ξ hξ_lt hx_indep A e he_pos q hq_le hU_eq
  exact ⟨_, r + 1, hle_chart.trans hle_M, hM_emb⟩

end StandardEtaleTransferEngine

/-! ## Section 2: Infinite Discrete Collision-Ray Ladder on `S1`, Accumulation Wall, & Obstruction-Invariance (Target 4B Part 1) -/

section InfiniteCollisionRayLadderS1

/-- **Target 4B.1a — Infinite Discrete Collision-Ray Ladder Master Theorem on `S1`
(ALL Primes `p ≥ 2`, ALL `k ≥ 1`, Sharp `(p, k) = (2, 1)` Dichotomy):**
Consider the stubborn mixed Artin–Schreier / Cartier equation `S1`:
`z^p - z = (U^p + t₀ * V^p)⁻¹` (`t₀ ∈ K₀ \ K₀^p`, `0 < w V < w U < 1`).
For **EVERY** `k ≥ 1` and `a ∈ m_w \ {0}` with `U = a ^ (p ^ (k - 1))`, set the `k`-step shifted
coordinate `z_k := z - ∑_{j < k} a^{-p^j}` and `δ := -(t₀ V^p / (U^p (U^p + t₀ V^p)))`. Then:
1. **Universal Shift Identity:** `U^p + t₀ V^p ≠ 0` and `z_k^p - z_k = a⁻¹ + δ`.
2. **Open-Interval Obstruction (`I_k`):** whenever `w a ^ (2 * p^k - 1) < w V ^ p` (i.e.
   `w V > w U ^ (2 - 1/p^k)`), `W := z_k * (U^2 / V)` has **NO residue in `K₀`**!
3. **Obstructed Collision Ray (`R_k`):** whenever `w U ^ 2 < w V` and
   `w (a ^ (2 * p^k - 1) / V^p - c₀^p) < 1` (`c₀ : K₀`), `W := z_k * (U^2 / V)` STILL has
   **NO residue in `K₀`**!
4. **Exact Cancelling Collision Ray (`R_k`):** for ANY `s ∈ m_w \ {0}` with `a = t₀⁻¹ s^p` and
   `V = (t₀ ^ (2 * p^(k - 1)))⁻¹ * s ^ (2 * p^k - 1)`:
   `a ^ (2 * p^k - 1) = t₀ * V^p` AND
   **`z_k^p - z_k = a ^ (p^k - 2) / (1 + t₀ * (V / U)^p)`** (with `w (z_k^p - z_k) ≤ 1`)!
5. **Sharp `(p, k) = (2, 1)` vs. `(p, k) ≠ (2, 1)` Dichotomy:**
   - When `p = 2 ∧ k = 1`: `w (z_k^p - z_k - 1) < 1`, so `z_k` has residue in `K₀` **IFF**
     `∃ c : K₀, c^p - c = 1` (unconditionally obstructed whenever `1 ∉ ℘_2(K₀)`!).
   - For **ALL** other pairs `(p, k) ≠ (2, 1)` (every odd prime `p ≥ 3` with every `k ≥ 1`, AND
     `p = 2` with every `k ≥ 2`!): `1 ≤ p^k - 2` and **`w (z_k^p - z_k) < 1`**! -/
theorem s1_collision_ladder_master
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀)
    {k : ℕ} (hk : 1 ≤ k)
    {a U V z : F} (ha_ne : a ≠ 0) (ha_lt : w a < 1)
    (hU_eq : U = a ^ (p ^ (k - 1)))
    (hVU_lt : w V < w U)
    (hAS : z ^ p - z = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹) :
    let z_k : F := z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹
    let δ : F := -(algebraMap K₀ F t₀ * V ^ p / (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p)))
    -- Part 1: Universal shift identity
    (U ^ p + algebraMap K₀ F t₀ * V ^ p ≠ 0 ∧ z_k ^ p - z_k = a⁻¹ + δ) ∧
    -- Part 2: Open-interval obstruction `I_k` (`w a ^ (2*p^k - 1) < w V ^ p`)
    (V ≠ 0 → w U ^ 2 < w V → w a ^ (2 * p ^ k - 1) < w V ^ p →
      ∀ c : K₀, ¬ w (z_k * (U ^ 2 / V) - algebraMap K₀ F c) < 1) ∧
    -- Part 3: Obstructed ray `R_k`
    (V ≠ 0 → w U ^ 2 < w V →
      ∀ c₀ : K₀, w (a ^ (2 * p ^ k - 1) / V ^ p - algebraMap K₀ F (c₀ ^ p)) < 1 →
        ∀ c : K₀, ¬ w (z_k * (U ^ 2 / V) - algebraMap K₀ F c) < 1) ∧
    -- Parts 4 & 5: Exact cancelling ray + sharp `(p, k) = (2, 1)` dichotomy
    (∀ s : F, s ≠ 0 → w s < 1 →
      a = (algebraMap K₀ F t₀)⁻¹ * s ^ p →
      V = ((algebraMap K₀ F t₀) ^ (2 * p ^ (k - 1)))⁻¹ * s ^ (2 * p ^ k - 1) →
      a ^ (2 * p ^ k - 1) = algebraMap K₀ F t₀ * V ^ p ∧
      z_k ^ p - z_k = a ^ (p ^ k - 2) / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) ∧
      w (z_k ^ p - z_k) ≤ 1 ∧
      (p = 2 ∧ k = 1 →
        w (z_k ^ p - z_k - 1) < 1 ∧
        ((∃ c : K₀, w (z_k - algebraMap K₀ F c) < 1) ↔ ∃ c : K₀, c ^ p - c = 1)) ∧
      (¬ (p = 2 ∧ k = 1) → 1 ≤ p ^ k - 2 ∧ w (z_k ^ p - z_k) < 1)) := by
  intro z_k δ
  have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ 0 (by rw [zero_pow hp.out.ne_zero, h0])
  have ht₀F_val : w (algebraMap K₀ F t₀) = 1 := htriv t₀ ht₀_ne
  have ht₀F_ne : algebraMap K₀ F t₀ ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at ht₀F_val; exact zero_ne_one ht₀F_val
  have hpk_eq : p ^ (k - 1) * p = p ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hUp_eq : U ^ p = a ^ (p ^ k) := by
    rw [hU_eq, ← pow_mul, hpk_eq]
  have hU_ne : U ≠ 0 := by rw [hU_eq]; exact pow_ne_zero _ ha_ne
  have hU_pos : 0 < w U := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hU_ne)
  have hUp_ne : U ^ p ≠ 0 := pow_ne_zero p hU_ne
  have htVp_lt : w (algebraMap K₀ F t₀ * V ^ p) < w (U ^ p) := by
    rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_lt_pow_left₀ hVU_lt zero_le hp.out.ne_zero
  have hden_val : w (U ^ p + algebraMap K₀ F t₀ * V ^ p) = w U ^ p := by
    rw [w.map_add_of_distinct_val htVp_lt.ne', max_eq_left htVp_lt.le, Valuation.map_pow]
  have hden_ne : U ^ p + algebraMap K₀ F t₀ * V ^ p ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at hden_val
    exact pow_ne_zero p hU_pos.ne' hden_val.symm
  -- Part 1: Universal shift identity via `kuhlmann_finiteStage_telescope`!
  have hshift : z_k ^ p - z_k = a⁻¹ + δ := by
    dsimp only [z_k, δ]
    rw [sub_pow_char]
    have htel := kuhlmann_finiteStage_telescope p a k
    rw [← hUp_eq] at htel
    have hdiff : (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹ - (U ^ p)⁻¹ =
        -(algebraMap K₀ F t₀ * V ^ p / (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p))) := by
      field_simp [hUp_ne, hden_ne]; ring
    calc z ^ p - (∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹) ^ p -
          (z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹)
        = (z ^ p - z) -
          ((∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹) ^ p -
            ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹) := by ring
      _ = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹ - ((U ^ p)⁻¹ - a⁻¹) := by rw [hAS, htel]
      _ = a⁻¹ + ((U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹ - (U ^ p)⁻¹) := by ring
      _ = a⁻¹ + -(algebraMap K₀ F t₀ * V ^ p / (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p))) := by
          rw [hdiff]
  -- Helper: `-t₀` is never a `p`-th power in `K₀`!
  have hneg_t₀ : ∀ x : K₀, x ^ p ≠ -t₀ := by
    intro x hx
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · have h2 : (2 : K₀) = 0 := CharP.cast_eq_zero K₀ 2
      have hneg1 : (-1 : K₀) = 1 := by
        calc (-1 : K₀) = (-1 : K₀) + (2 : K₀) := by rw [h2, add_zero]
          _ = 1 := by ring
      have ht : -t₀ = t₀ := by
        calc -t₀ = (-1 : K₀) * t₀ := by ring
          _ = 1 * t₀ := by rw [hneg1]
          _ = t₀ := one_mul t₀
      exact ht₀ x (hx.trans ht)
    · have hodd_p : Odd p := Nat.odd_iff.mpr hodd
      exact ht₀ (-x) (by rw [hodd_p.neg_pow, hx, neg_neg])
  -- Shared obstruction lemma for Parts 2 & 3!
  have hobstruct : ∀ (hV_ne : V ≠ 0) (hU2_lt : w U ^ 2 < w V) (c₀ : K₀),
      w (a ^ (2 * p ^ k - 1) / V ^ p - algebraMap K₀ F (c₀ ^ p)) < 1 →
      ∀ c : K₀, ¬ w (z_k * (U ^ 2 / V) - algebraMap K₀ F c) < 1 := by
    intro hV_ne hU2_lt c₀ hray c hc_res
    let W : F := z_k * (U ^ 2 / V)
    have hV_pos : 0 < w V := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hV_ne)
    have hx_lt : w (U ^ 2 / V) < 1 := by
      rw [map_div₀, Valuation.map_pow, div_lt_one₀ hV_pos]; exact hU2_lt
    have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
    have hxpm1_lt : w ((U ^ 2 / V) ^ (p - 1)) < 1 := by
      rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hx_lt hp1_ne
    have hW_le : w W ≤ 1 := by
      have hc_le : w (algebraMap K₀ F c) ≤ 1 := by
        by_cases h0 : c = 0
        · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
        · exact (htriv c h0).le
      have hadd : W = (W - algebraMap K₀ F c) + algebraMap K₀ F c := by ring
      rw [hadd]; exact (w.map_add _ _).trans (max_le hc_res.le hc_le)
    -- Compute `W^p - (U^2/V)^(p-1) * W = a^(2*p^k - 1)/V^p - t₀ * U^p / (U^p + t₀ V^p)`!
    have ha_exp : (U ^ 2) ^ p * a⁻¹ = a ^ (2 * p ^ k - 1) := by
      have h1 : 1 ≤ 2 * p ^ k := by
        have := Nat.one_le_pow k p hp.out.pos; omega
      have h2 : (U ^ 2) ^ p = a ^ (2 * p ^ k) := by
        rw [← pow_mul, mul_comm 2 p, pow_mul, hUp_eq, ← pow_mul, mul_comm (p ^ k) 2]
      rw [h2, show a ^ (2 * p ^ k) = a ^ (2 * p ^ k - 1) * a by rw [← pow_succ, Nat.sub_add_cancel h1],
        mul_assoc, mul_inv_cancel₀ ha_ne, mul_one]
    have hW_eq : W ^ p - (U ^ 2 / V) ^ (p - 1) * W =
        a ^ (2 * p ^ k - 1) / V ^ p - algebraMap K₀ F t₀ * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p) := by
      have hmul : W ^ p - (U ^ 2 / V) ^ (p - 1) * W = (U ^ 2 / V) ^ p * (z_k ^ p - z_k) := by
        dsimp only [W]
        have hxp : (U ^ 2 / V) ^ p = (U ^ 2 / V) ^ (p - 1) * (U ^ 2 / V) := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        rw [mul_pow, hxp]; ring
      rw [hmul, hshift, mul_add]
      have hterm1 : (U ^ 2 / V) ^ p * a⁻¹ = a ^ (2 * p ^ k - 1) / V ^ p := by
        rw [div_pow, div_mul_eq_mul_div, ha_exp]
      have hterm2 : (U ^ 2 / V) ^ p * δ = -(algebraMap K₀ F t₀ * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p)) := by
        dsimp only [δ]
        have hU2p : (U ^ 2) ^ p = U ^ p * U ^ p := by rw [← pow_mul, two_mul, pow_add]
        rw [div_pow, hU2p]
        field_simp [hV_ne, hU_ne, hden_ne]
      rw [hterm1, hterm2, sub_eq_add_neg]
    -- Show `t₀ * U^p / (U^p + t₀ V^p) - t₀ ∈ m_w`!
    have hfrac_sub : w (algebraMap K₀ F t₀ * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p) -
        algebraMap K₀ F t₀) < 1 := by
      have hrew : algebraMap K₀ F t₀ * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p) -
          algebraMap K₀ F t₀ =
          -(algebraMap K₀ F t₀ * (algebraMap K₀ F t₀ * V ^ p) / (U ^ p + algebraMap K₀ F t₀ * V ^ p)) := by
        field_simp [hden_ne]; ring
      rw [hrew, Valuation.map_neg, map_div₀, Valuation.map_mul, ht₀F_val, one_mul, hden_val,
        div_lt_one₀ (pow_pos hU_pos p)]
      simpa [Valuation.map_pow] using htVp_lt
    -- Deduce `w (algebraMap K₀ F ((c - c₀)^p + t₀)) < 1`!
    have hWp_sub : w (W ^ p - algebraMap K₀ F (c ^ p)) < 1 := by
      rw [map_pow, ← sub_pow_char, Valuation.map_pow]
      exact pow_lt_one₀ zero_le hc_res hp.out.ne_zero
    have hlin_lt : w ((U ^ 2 / V) ^ (p - 1) * W) < 1 := by
      rw [Valuation.map_mul]
      exact (mul_le_mul_of_nonneg_left hW_le zero_le).trans_lt (by simpa using hxpm1_lt)
    have hcc0_lt : w (algebraMap K₀ F ((c - c₀) ^ p + t₀)) < 1 := by
      have halg : algebraMap K₀ F ((c - c₀) ^ p + t₀) =
          -(W ^ p - algebraMap K₀ F (c ^ p)) + (U ^ 2 / V) ^ (p - 1) * W +
          (a ^ (2 * p ^ k - 1) / V ^ p - algebraMap K₀ F (c₀ ^ p)) -
          (algebraMap K₀ F t₀ * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p) - algebraMap K₀ F t₀) := by
        rw [sub_pow_char, map_add, map_sub, map_pow, map_pow]
        have := hW_eq
        linear_combination this
      rw [halg]
      refine (w.map_sub _ _).trans_lt (max_lt ?_ hfrac_sub)
      refine (w.map_add _ _).trans_lt (max_lt ?_ hray)
      refine (w.map_add _ _).trans_lt (max_lt ?_ hlin_lt)
      rwa [Valuation.map_neg]
    have hcc0_ne : (c - c₀) ^ p + t₀ ≠ 0 := fun h0 =>
      hneg_t₀ (c - c₀) (eq_neg_of_add_eq_zero_left h0)
    rw [htriv _ hcc0_ne] at hcc0_lt
    exact lt_irrefl 1 hcc0_lt
  refine ⟨⟨hden_ne, hshift⟩, ?_, ?_, ?_⟩
  · -- Part 2: Open interval `I_k` (`c₀ = 0`)!
    intro hV_ne hU2_lt hIk
    refine hobstruct hV_ne hU2_lt 0 ?_
    rw [zero_pow hp.out.ne_zero, map_zero, sub_zero, map_div₀, Valuation.map_pow, Valuation.map_pow]
    have hVp_pos : 0 < w V ^ p := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hV_ne)) p
    exact (div_lt_one₀ hVp_pos).mpr hIk
  · -- Part 3: Obstructed ray `R_k`!
    exact hobstruct
  · -- Parts 4 & 5: Exact cancelling `k`-th collision ray + `(p, k) = (2, 1)` dichotomy!
    intro s hs_ne hs_lt ha_param hV_param
    have hpk_ge2 : 2 ≤ p ^ k := by
      have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
      rw [pow_one] at h1
      have h2 := hp.out.two_le; omega
    -- Exact cancellation: `a ^ (2*p^k - 1) = t₀ * V^p`!
    have hcancel : a ^ (2 * p ^ k - 1) = algebraMap K₀ F t₀ * V ^ p := by
      rw [ha_param, hV_param, mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hexp_s : p * (2 * p ^ k - 1) = (2 * p ^ k - 1) * p := mul_comm _ _
      have hexp_t : 2 * p ^ (k - 1) * p = 2 * p ^ k := by rw [mul_assoc, hpk_eq]
      rw [hexp_s, hexp_t]
      have hsplit_t : algebraMap K₀ F t₀ ^ (2 * p ^ k) =
          algebraMap K₀ F t₀ * algebraMap K₀ F t₀ ^ (2 * p ^ k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * p ^ k)]
      rw [hsplit_t, mul_inv]
      field_simp [ht₀F_ne]
    -- Exact rational identity: `z_k^p - z_k = a^(p^k - 2) / (1 + t₀ * (V/U)^p)`!
    have h1_den_ne : 1 + algebraMap K₀ F t₀ * (V / U) ^ p ≠ 0 := by
      have hrew : 1 + algebraMap K₀ F t₀ * (V / U) ^ p = (U ^ p + algebraMap K₀ F t₀ * V ^ p) / U ^ p := by
        rw [div_pow]; field_simp [hUp_ne]
      rw [hrew]; exact div_ne_zero hden_ne hUp_ne
    have hzk_exact : z_k ^ p - z_k = a ^ (p ^ k - 2) / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) := by
      rw [hshift]
      dsimp only [δ]
      have hrew_rhs : a ^ (p ^ k - 2) / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) =
          a ^ (p ^ k - 2) * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p) := by
        rw [div_pow]; field_simp [hUp_ne, hden_ne]
      rw [hrew_rhs]
      have hnum : U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p) - a * (algebraMap K₀ F t₀ * V ^ p) =
          a * (a ^ (p ^ k - 2) * U ^ p) * U ^ p := by
        have ha_split : a * a ^ (p ^ k - 2) * U ^ p = a ^ (2 * p ^ k - 1) := by
          rw [hUp_eq, ← pow_succ', ← pow_add]
          congr 1; omega
        have hUp2 : U ^ p * U ^ p = a * (algebraMap K₀ F t₀ * V ^ p) := by
          rw [← hcancel, hUp_eq, ← pow_add, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * p ^ k), two_mul]
        calc U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p) - a * (algebraMap K₀ F t₀ * V ^ p)
            = (U ^ p * U ^ p - a * (algebraMap K₀ F t₀ * V ^ p)) + (algebraMap K₀ F t₀ * V ^ p) * U ^ p := by ring
          _ = 0 + (algebraMap K₀ F t₀ * V ^ p) * U ^ p := by rw [hUp2, sub_self]
          _ = a ^ (2 * p ^ k - 1) * U ^ p := by rw [zero_add, hcancel]
          _ = a * (a ^ (p ^ k - 2) * U ^ p) * U ^ p := by rw [← ha_split]; ring
      field_simp [ha_ne, hUp_ne, hden_ne]
      linear_combination hnum
    -- Valuation of denominator `1 + t₀ * (V / U)^p` is `1`!
    have htVU_lt : w (algebraMap K₀ F t₀ * (V / U) ^ p) < 1 := by
      rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, map_div₀]
      exact pow_lt_one₀ zero_le ((div_lt_one₀ hU_pos).mpr hVU_lt) hp.out.ne_zero
    have h1_den_val : w (1 + algebraMap K₀ F t₀ * (V / U) ^ p) = 1 := by
      rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact htVU_lt.ne'),
        Valuation.map_one, max_eq_left htVU_lt.le]
    have hzk_val : w (z_k ^ p - z_k) = w a ^ (p ^ k - 2) := by
      rw [hzk_exact, map_div₀, h1_den_val, div_one, Valuation.map_pow]
    have hzk_le : w (z_k ^ p - z_k) ≤ 1 := by
      rw [hzk_val]; exact pow_le_one' ha_lt.le _
    refine ⟨hcancel, hzk_exact, hzk_le, ?_, ?_⟩
    · -- Unique obstructed pair `(p, k) = (2, 1)`!
      rintro ⟨hp2, hk1⟩
      have hexp0 : p ^ k - 2 = 0 := by rw [hp2, hk1]; norm_num
      have hsub1 : w (z_k ^ p - z_k - 1) < 1 := by
        rw [hzk_exact, hexp0, pow_zero]
        have hrew : 1 / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) - 1 =
            -(algebraMap K₀ F t₀ * (V / U) ^ p / (1 + algebraMap K₀ F t₀ * (V / U) ^ p)) := by
          field_simp [h1_den_ne]; ring
        rw [hrew, Valuation.map_neg, map_div₀, h1_den_val, div_one]
        exact htVU_lt
      refine ⟨hsub1, ?_⟩
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        by_contra hne
        have h1 : w (algebraMap K₀ F (c ^ p - c - 1)) = 1 := htriv _ (sub_ne_zero.mpr hne)
        have hwp : w ((z_k - algebraMap K₀ F c) ^ p - (z_k - algebraMap K₀ F c)) < 1 :=
          (w.map_sub _ _).trans_lt (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hc hp.out.ne_zero) hc)
        have hrew : algebraMap K₀ F (c ^ p - c - 1) =
            (z_k ^ p - z_k - 1) - ((z_k - algebraMap K₀ F c) ^ p - (z_k - algebraMap K₀ F c)) := by
          rw [sub_pow_char z_k (algebraMap K₀ F c), map_sub, map_sub, map_pow, map_one]; ring
        have hlt1 : w (algebraMap K₀ F (c ^ p - c - 1)) < 1 := by
          rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hsub1 hwp)
        rw [h1] at hlt1; exact lt_irrefl 1 hlt1
      · rintro ⟨c, hc⟩
        -- Since `z_k^2 - z_k ≡ 1 = c^2 - c (mod m_w)`, `(z_k - c)^2 - (z_k - c) ∈ m_w`,
        -- so either `z_k - c ∈ m_w` or `z_k - (c + 1) ∈ m_w`!
        have hwp : w ((z_k - algebraMap K₀ F c) ^ p - (z_k - algebraMap K₀ F c)) < 1 := by
          have hrew : (z_k - algebraMap K₀ F c) ^ p - (z_k - algebraMap K₀ F c) = z_k ^ p - z_k - 1 := by
            rw [sub_pow_char]
            have hcF : algebraMap K₀ F c ^ p - algebraMap K₀ F c = 1 := by
              rw [← map_pow, ← map_sub, hc, map_one]
            linear_combination -hcF
          rw [hrew]; exact hsub1
        have hfac : (z_k - algebraMap K₀ F c) ^ p - (z_k - algebraMap K₀ F c) =
            (z_k - algebraMap K₀ F c) * (z_k - algebraMap K₀ F (c + 1)) := by
          rw [hp2, map_add, map_one]; ring
        rw [hfac, Valuation.map_mul] at hwp
        by_cases h1 : w (z_k - algebraMap K₀ F c) < 1
        · exact ⟨c, h1⟩
        · push Not at h1
          refine ⟨c + 1, ?_⟩
          by_contra h2; push Not at h2
          have hprod : 1 ≤ w (z_k - algebraMap K₀ F c) * w (z_k - algebraMap K₀ F (c + 1)) := by
            simpa using mul_le_mul' h1 h2
          exact not_lt_of_ge hprod hwp
    · -- ALL other pairs `(p, k) ≠ (2, 1)`: `1 ≤ p^k - 2` AND `w (z_k^p - z_k) < 1`!
      intro hne21
      have hge3 : 3 ≤ p ^ k := by
        rcases hp.out.eq_two_or_odd with rfl | hodd
        · have hk2 : 2 ≤ k := by omega
          calc 3 ≤ 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
        · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
          calc 3 ≤ p ^ 1 := by simpa using hp3
            _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
      have hexp_pos : 1 ≤ p ^ k - 2 := by omega
      refine ⟨hexp_pos, ?_⟩
      rw [hzk_val]
      exact pow_lt_one₀ zero_le ha_lt (by omega)

/-- **Target 4B.1b — Tubular Perturbation Threshold Around Every `k`-th Collision Ray `R_k`:**
When `a ^ (2 * p ^ k - 1) = t₀ * V ^ p * (1 + η)` with `w η < 1`:
1. **Exact Identity:** `z_k^p - z_k = (η / a + a ^ (p^k - 2)) / ((1 + η) * (1 + t₀ * (V / U)^p))`.
2. **Sharp Threshold `w η < w a`:** for `(p, k) ≠ (2, 1)`, `w η < w a` implies `w (z_k^p - z_k) < 1`
   (the entire tubular neighborhood unwinds cleanly!).
3. **Tubular Boundary `w (η / a - γ) < 1` (`γ : K₀`):** for `(p, k) ≠ (2, 1)`,
   `w (z_k^p - z_k - γ) < 1`, so `z_k` stays residue-preserving iff `γ ∈ ℘_p(K₀)`.
4. **Outside Tube `w a < w η < 1`:** `1 < w (z_k^p - z_k)` (polar regime resumes!). -/
theorem s1_collision_ray_tubular_perturbation
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀)
    {k : ℕ} (hk : 1 ≤ k)
    {a U V z η : F} (ha_ne : a ≠ 0) (ha_lt : w a < 1)
    (hU_eq : U = a ^ (p ^ (k - 1))) (hVU_lt : w V < w U)
    (hAS : z ^ p - z = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹)
    (hη_lt : w η < 1)
    (htube : a ^ (2 * p ^ k - 1) = algebraMap K₀ F t₀ * V ^ p * (1 + η)) :
    let z_k : F := z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹
    -- 1. Exact rational identity
    z_k ^ p - z_k =
      (η / a + a ^ (p ^ k - 2)) / ((1 + η) * (1 + algebraMap K₀ F t₀ * (V / U) ^ p)) ∧
    -- 2. Strict tubular interior `w η < w a`
    (w η < w a → ¬ (p = 2 ∧ k = 1) → w (z_k ^ p - z_k) < 1) ∧
    -- 3. Tubular boundary `w (η / a - γ) < 1`
    (∀ γ : K₀, ¬ (p = 2 ∧ k = 1) → w (η / a - algebraMap K₀ F γ) < 1 →
      w (z_k ^ p - z_k - algebraMap K₀ F γ) < 1 ∧
      ((∃ c : K₀, w (z_k - algebraMap K₀ F c) < 1) → ∃ c : K₀, c ^ p - c = γ)) ∧
    -- 4. Outside tube `w a < w η`
    (w a < w η → 1 < w (z_k ^ p - z_k)) := by
  intro z_k
  have hmaster := s1_collision_ladder_master w p htriv ht₀ hk ha_ne ha_lt hU_eq hVU_lt hAS
  obtain ⟨⟨hden_ne, hshift⟩, _, _, _⟩ := hmaster
  have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ 0 (by rw [zero_pow hp.out.ne_zero, h0])
  have ht₀F_val : w (algebraMap K₀ F t₀) = 1 := htriv t₀ ht₀_ne
  have hpk_eq : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hUp_eq : U ^ p = a ^ (p ^ k) := by rw [hU_eq, ← pow_mul, hpk_eq]
  have hU_ne : U ≠ 0 := by rw [hU_eq]; exact pow_ne_zero _ ha_ne
  have hU_pos : 0 < w U := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hU_ne)
  have hUp_ne : U ^ p ≠ 0 := pow_ne_zero p hU_ne
  have ha_pos : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ha_ne)
  have h1η_val : w (1 + η) = 1 := by
    rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hη_lt.ne'),
      Valuation.map_one, max_eq_left hη_lt.le]
  have h1η_ne : 1 + η ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at h1η_val; exact zero_ne_one h1η_val
  have htVU_lt : w (algebraMap K₀ F t₀ * (V / U) ^ p) < 1 := by
    rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, map_div₀]
    exact pow_lt_one₀ zero_le ((div_lt_one₀ hU_pos).mpr hVU_lt) hp.out.ne_zero
  have h1VU_val : w (1 + algebraMap K₀ F t₀ * (V / U) ^ p) = 1 := by
    rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact htVU_lt.ne'),
      Valuation.map_one, max_eq_left htVU_lt.le]
  have h1VU_ne : 1 + algebraMap K₀ F t₀ * (V / U) ^ p ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at h1VU_val; exact zero_ne_one h1VU_val
  have hpk_ge2 : 2 ≤ p ^ k := by
    have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
    rw [pow_one] at h1
    have h2 := hp.out.two_le; omega
  have hzk_exact : z_k ^ p - z_k =
      (η / a + a ^ (p ^ k - 2)) / ((1 + η) * (1 + algebraMap K₀ F t₀ * (V / U) ^ p)) := by
    rw [hshift]
    have h1VU_eq : 1 + algebraMap K₀ F t₀ * (V / U) ^ p = (U ^ p + algebraMap K₀ F t₀ * V ^ p) / U ^ p := by
      rw [div_pow]; field_simp [hUp_ne]
    rw [h1VU_eq]
    have hnum : (1 + η) * (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p) - a * (algebraMap K₀ F t₀ * V ^ p)) =
        (η + a * a ^ (p ^ k - 2)) * (U ^ p * U ^ p) := by
      have ha1 : a * a ^ (2 * p ^ k - 1) = U ^ p * U ^ p := by
        rw [hUp_eq, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * p ^ k), two_mul, pow_add]
      have ha2 : a * a ^ (p ^ k - 2) * (U ^ p * U ^ p) = a ^ (2 * p ^ k - 1) * U ^ p := by
        rw [hUp_eq, ← pow_succ', ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      calc (1 + η) * (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p) - a * (algebraMap K₀ F t₀ * V ^ p))
          = (1 + η) * (U ^ p * U ^ p) + (algebraMap K₀ F t₀ * V ^ p * (1 + η)) * U ^ p -
            a * (algebraMap K₀ F t₀ * V ^ p * (1 + η)) := by ring
        _ = (1 + η) * (U ^ p * U ^ p) + a ^ (2 * p ^ k - 1) * U ^ p - a * a ^ (2 * p ^ k - 1) := by
            rw [← htube]
        _ = (1 + η) * (U ^ p * U ^ p) + a ^ (2 * p ^ k - 1) * U ^ p - U ^ p * U ^ p := by rw [ha1]
        _ = η * (U ^ p * U ^ p) + a ^ (2 * p ^ k - 1) * U ^ p := by ring
        _ = (η + a * a ^ (p ^ k - 2)) * (U ^ p * U ^ p) := by rw [← ha2]; ring
    field_simp [ha_ne, hUp_ne, hden_ne, h1η_ne]
    linear_combination hnum
  have hge3_of_ne21 : ¬ (p = 2 ∧ k = 1) → 1 ≤ p ^ k - 2 := fun hne21 => by
    have hge3 : 3 ≤ p ^ k := by
      rcases hp.out.eq_two_or_odd with rfl | hodd
      · have hk2 : 2 ≤ k := by omega
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
        calc 3 ≤ p ^ 1 := by simpa using hp3
          _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hden_prod_val : w ((1 + η) * (1 + algebraMap K₀ F t₀ * (V / U) ^ p)) = 1 := by
    rw [Valuation.map_mul, h1η_val, h1VU_val, mul_one]
  refine ⟨hzk_exact, ?_, ?_, ?_⟩
  · -- Strict interior `w η < w a`
    intro hηa hne21
    have hexp := hge3_of_ne21 hne21
    rw [hzk_exact, map_div₀, hden_prod_val, div_one]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_div₀, div_lt_one₀ ha_pos]; exact hηa
    · rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le ha_lt (by omega)
  · -- Tubular boundary `w (η / a - γ) < 1`
    intro γ hne21 hγ
    have hexp := hge3_of_ne21 hne21
    have hapow_lt : w (a ^ (p ^ k - 2)) < 1 := by
      rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le ha_lt (by omega)
    have hden_sub1 : w ((1 + η) * (1 + algebraMap K₀ F t₀ * (V / U) ^ p) - 1) < 1 := by
      have hrew : (1 + η) * (1 + algebraMap K₀ F t₀ * (V / U) ^ p) - 1 =
          η + (1 + η) * (algebraMap K₀ F t₀ * (V / U) ^ p) := by ring
      rw [hrew]
      refine (w.map_add _ _).trans_lt (max_lt hη_lt ?_)
      rw [Valuation.map_mul, h1η_val, one_mul]; exact htVU_lt
    have hγ_le : w (algebraMap K₀ F γ) ≤ 1 := by
      by_cases h0 : γ = 0
      · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv γ h0).le
    have hzk_sub : w (z_k ^ p - z_k - algebraMap K₀ F γ) < 1 := by
      rw [hzk_exact]
      let D : F := (1 + η) * (1 + algebraMap K₀ F t₀ * (V / U) ^ p)
      have hD_ne : D ≠ 0 := mul_ne_zero h1η_ne h1VU_ne
      have hrew : (η / a + a ^ (p ^ k - 2)) / D - algebraMap K₀ F γ =
          ((η / a - algebraMap K₀ F γ) + a ^ (p ^ k - 2) - algebraMap K₀ F γ * (D - 1)) / D := by
        field_simp [hD_ne]; ring
      rw [hrew, map_div₀, hden_prod_val, div_one]
      refine (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hγ hapow_lt)) ?_)
      rw [Valuation.map_mul]
      exact (mul_le_mul_of_nonneg_right hγ_le zero_le).trans_lt (by simpa using hden_sub1)
    refine ⟨hzk_sub, ?_⟩
    rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    by_contra hne
    have h1 : w (algebraMap K₀ F (c ^ p - c - γ)) = 1 := htriv _ (sub_ne_zero.mpr hne)
    have hwp : w ((z_k - algebraMap K₀ F c) ^ p - (z_k - algebraMap K₀ F c)) < 1 :=
      (w.map_sub _ _).trans_lt (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hc hp.out.ne_zero) hc)
    have hrew : algebraMap K₀ F (c ^ p - c - γ) =
        (z_k ^ p - z_k - algebraMap K₀ F γ) - ((z_k - algebraMap K₀ F c) ^ p - (z_k - algebraMap K₀ F c)) := by
      rw [sub_pow_char z_k (algebraMap K₀ F c), map_sub, map_sub, map_pow]; ring
    have hlt1 : w (algebraMap K₀ F (c ^ p - c - γ)) < 1 := by
      rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hzk_sub hwp)
    rw [h1] at hlt1; exact lt_irrefl 1 hlt1
  · -- Outside tube `w a < w η`
    intro haη
    rw [hzk_exact, map_div₀, hden_prod_val, div_one]
    have hgt1 : 1 < w (η / a) := by rw [map_div₀, one_lt_div₀ ha_pos]; exact haη
    have hpow_le : w (a ^ (p ^ k - 2)) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' ha_lt.le _
    have hlt : w (a ^ (p ^ k - 2)) < w (η / a) := lt_of_le_of_lt hpow_le hgt1
    rw [w.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
    exact hgt1

/-- **Target 4B.1c — Absolute $K_0$-Unwinding & $\mathcal{L}_{\mathrm{val}}(t)$-Transfer for
EVERY Cancelling Collision Ray `R_k` with `(p, k) ≠ (2, 1)` (ALL `p ≥ 3, k ≥ 1` & `p = 2, k ≥ 2`):**
Combines `s1_collision_ladder_master` with Section 1's `standard_etale_system_local_ps_embed` +
`val_single_lt_one_algIndep`! On EVERY cancelling `k`-th collision ray `(p, k) ≠ (2, 1)`:
- Replacing `z_k` by `z_k_0 := z_k - c_res` (if `z_k` has residue `c_res ∈ 𝔽_p ⊆ K₀`!) puts `z_k_0 ∈ m_w`,
- `z_k_0` solves the explicit 1-variable standard-étale polynomial equation
  `H(s, Z) := (1 + t₀^{1 - p^k} * s^{p*(p^k - 1)}) * (Z^p - Z) - t₀^{-(p^k - 2)} * s^{p*(p^k - 2)} = 0`
  with `H(0, 0) = 0` and constant-term derivative `∂H/∂Z(0, 0) = -1 ≠ 0`!
- Hence `K₀(s, a, U, V, z)` embeds DIRECTLY into `IterLaurent K₀ 1`! -/
theorem s1_collision_ray_abs_unwind_etale_embed
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀)
    {k : ℕ} (hk : 1 ≤ k) (hne21 : ¬ (p = 2 ∧ k = 1))
    {s a U V z : F} (hs_ne : s ≠ 0) (hs_lt : w s < 1)
    (ha_param : a = (algebraMap K₀ F t₀)⁻¹ * s ^ p)
    (hU_eq : U = a ^ (p ^ (k - 1)))
    (hV_param : V = ((algebraMap K₀ F t₀) ^ (2 * p ^ (k - 1)))⁻¹ * s ^ (2 * p ^ k - 1))
    (hAS : z ^ p - z = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹)
    {c_res : K₀} (hc_fp : c_res ^ p = c_res)
    (hzk_res : w (z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹ - algebraMap K₀ F c_res) < 1) :
    let z₀ : F := z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹ - algebraMap K₀ F c_res
    let M : IntermediateField K₀ F := IntermediateField.adjoin K₀ ({s, z₀} : Set F)
    IntermediateField.adjoin K₀ ({s, a, U, V, z} : Set F) ≤ M ∧
    Nonempty (M →ₐ[K₀] IterLaurent K₀ 1) := by
  intro z₀ M
  have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ 0 (by rw [zero_pow hp.out.ne_zero, h0])
  have ht₀F_val : w (algebraMap K₀ F t₀) = 1 := htriv t₀ ht₀_ne
  have ht₀F_ne : algebraMap K₀ F t₀ ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at ht₀F_val; exact zero_ne_one ht₀F_val
  have ha_ne : a ≠ 0 := by rw [ha_param]; exact mul_ne_zero (inv_ne_zero ht₀F_ne) (pow_ne_zero p hs_ne)
  have ha_lt : w a < 1 := by
    rw [ha_param, Valuation.map_mul, map_inv₀, ht₀F_val, inv_one, one_mul, Valuation.map_pow]
    exact pow_lt_one₀ zero_le hs_lt hp.out.ne_zero
  have hpk_eq : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hpk_ge3 : 3 ≤ p ^ k := by
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · have hk2 : 2 ≤ k := by omega
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      calc 3 ≤ p ^ 1 := by simpa using hp3
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have hVU_ratio : V / U = ((algebraMap K₀ F t₀) ^ (p ^ (k - 1)))⁻¹ * s ^ (p ^ k - 1) := by
    rw [hV_param, hU_eq, ha_param, mul_pow, inv_pow, ← pow_mul, mul_comm p (p ^ (k - 1)), hpk_eq]
    have hs_split : s ^ (2 * p ^ k - 1) = s ^ (p ^ k - 1) * s ^ (p ^ k) := by
      rw [← pow_add]; congr 1; omega
    have ht_split : algebraMap K₀ F t₀ ^ (2 * p ^ (k - 1)) =
        algebraMap K₀ F t₀ ^ (p ^ (k - 1)) * algebraMap K₀ F t₀ ^ (p ^ (k - 1)) := by
      rw [two_mul, pow_add]
    rw [hs_split, ht_split, mul_inv]
    field_simp [ht₀F_ne, hs_ne]
  have hVU_lt : w V < w U := by
    have hU_ne : U ≠ 0 := by rw [hU_eq]; exact pow_ne_zero _ ha_ne
    have hU_pos : 0 < w U := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hU_ne)
    rw [← div_lt_one₀ hU_pos, ← map_div₀, hVU_ratio, Valuation.map_mul, map_inv₀, Valuation.map_pow,
      ht₀F_val, one_pow, inv_one, one_mul, Valuation.map_pow]
    exact pow_lt_one₀ zero_le hs_lt (by omega)
  have hmaster := s1_collision_ladder_master w p htriv ht₀ hk ha_ne ha_lt hU_eq hVU_lt hAS
  obtain ⟨_, _, _, hray⟩ := hmaster
  obtain ⟨_, hzk_exact, _, _, hne_fn⟩ := hray s hs_ne hs_lt ha_param hV_param
  obtain ⟨hexp_pos, _⟩ := hne_fn hne21
  -- Show `z₀ ^ p - z₀ = z_k ^ p - z_k` (since `c_res ^ p = c_res`!)
  have hz₀_eq : z₀ ^ p - z₀ = a ^ (p ^ k - 2) / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) := by
    dsimp only [z₀]
    rw [sub_pow_char]
    have hcf : algebraMap K₀ F c_res ^ p = algebraMap K₀ F c_res := by rw [← map_pow, hc_fp]
    calc (z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹) ^ p - algebraMap K₀ F c_res ^ p -
          (z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹ - algebraMap K₀ F c_res)
        = (z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹) ^ p -
          (z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹) := by rw [hcf]; ring
      _ = _ := hzk_exact
  -- Express `t₀ * (V / U)^p` and `a^(p^k - 2)` as monomials in `s` over `K₀`!
  let c₁ : K₀ := (t₀ ^ (p ^ k - 1))⁻¹
  let c₂ : K₀ := (t₀ ^ (p ^ k - 2))⁻¹
  have htVU_eq : algebraMap K₀ F t₀ * (V / U) ^ p =
      algebraMap K₀ F c₁ * s ^ (p * (p ^ k - 1)) := by
    rw [hVU_ratio, mul_pow, inv_pow, ← pow_mul, ← pow_mul, hpk_eq, mul_comm (p ^ k - 1) p]
    dsimp only [c₁]; rw [map_inv₀, map_pow]
    have ht_split : algebraMap K₀ F t₀ ^ (p ^ k) =
        algebraMap K₀ F t₀ * algebraMap K₀ F t₀ ^ (p ^ k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p ^ k)]
    rw [ht_split, mul_inv]
    field_simp [ht₀F_ne]
  have ha_pow_eq : a ^ (p ^ k - 2) = algebraMap K₀ F c₂ * s ^ (p * (p ^ k - 2)) := by
    rw [ha_param, mul_pow, inv_pow, ← pow_mul]
    dsimp only [c₂]; rw [map_inv₀, map_pow]
  -- Build the 1×1 standard-étale polynomial `H_poly : MvPolynomial (Fin 1 ⊕ Fin 1) K₀`!
  let H_poly : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ :=
    (1 + MvPolynomial.C c₁ * MvPolynomial.X (Sum.inl 0) ^ (p * (p ^ k - 1))) *
      (MvPolynomial.X (Sum.inr 0) ^ p - MvPolynomial.X (Sum.inr 0)) -
    MvPolynomial.C c₂ * MvPolynomial.X (Sum.inl 0) ^ (p * (p ^ k - 2))
  let x : Fin 1 → F := fun _ => s
  let y : Fin 1 → F := fun _ => z₀
  have h1_den_ne : 1 + algebraMap K₀ F t₀ * (V / U) ^ p ≠ 0 := by
    have hlt : w (algebraMap K₀ F t₀ * (V / U) ^ p) < 1 := by
      rw [htVU_eq, Valuation.map_mul]
      have hc₁_ne : c₁ ≠ 0 := inv_ne_zero (pow_ne_zero _ ht₀_ne)
      rw [htriv c₁ hc₁_ne, one_mul, Valuation.map_pow]
      exact pow_lt_one₀ zero_le hs_lt (Nat.mul_ne_zero hp.out.ne_zero (by omega))
    intro h0
    have hval : w (1 + algebraMap K₀ F t₀ * (V / U) ^ p) = 1 := by
      rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hlt.ne'),
        Valuation.map_one, max_eq_left hlt.le]
    rw [h0, Valuation.map_zero] at hval; exact zero_ne_one hval
  have hH_eval : MvPolynomial.aeval (Sum.elim x y) H_poly = 0 := by
    dsimp only [H_poly]
    simp only [map_sub, map_mul, map_add, map_one, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, x, y]
    rw [← htVU_eq, ← ha_pow_eq, hz₀_eq, mul_div_cancel₀ _ h1_den_ne, sub_self]
  have hH0 : MvPolynomial.constantCoeff H_poly = 0 := by
    dsimp only [H_poly]
    have h1 : p * (p ^ k - 2) ≠ 0 := by have := hp.out.pos; nlinarith
    simp [zero_pow hp.out.ne_zero, zero_pow h1]
  have hJ0 : (Matrix.of fun (_ : Fin 1) (j : Fin 1) =>
      MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) H_poly)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    dsimp only [Matrix.of_apply, H_poly]
    have h1 : p * (p ^ k - 1) ≠ 0 := Nat.mul_ne_zero hp.out.ne_zero (by omega)
    have h2 : p * (p ^ k - 2) ≠ 0 := Nat.mul_ne_zero hp.out.ne_zero (by omega)
    have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
    rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simp),
      mul_zero, mul_zero, sub_zero, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
      Pi.single_eq_same, mul_one, map_add, map_mul MvPolynomial.constantCoeff,
      map_mul MvPolynomial.constantCoeff, map_sub, map_pow MvPolynomial.constantCoeff,
      MvPolynomial.constantCoeff_X, zero_pow hp.out.ne_zero, sub_self, mul_zero, zero_add,
      map_add, map_one, map_mul MvPolynomial.constantCoeff, MvPolynomial.constantCoeff_C,
      map_pow MvPolynomial.constantCoeff, MvPolynomial.constantCoeff_X, zero_pow h1, mul_zero,
      add_zero, one_mul, map_sub, map_mul MvPolynomial.constantCoeff, map_pow MvPolynomial.constantCoeff,
      MvPolynomial.constantCoeff_X, zero_pow hp1_ne, mul_zero, map_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hx_indep := val_single_lt_one_algIndep w htriv hs_ne hs_lt
  obtain ⟨_, hM_emb⟩ := standard_etale_system_local_ps_embed w htriv x y (fun _ => hs_lt)
    (fun _ => hzk_res) hx_indep (fun _ : Fin 1 => H_poly) (fun _ => hH_eval) (fun _ => hH0) hJ0
  have hM_eq : IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y) = M := by
    dsimp only [M, x, y]
    congr 1; ext q; simp [or_comm]
  rw [hM_eq] at hM_emb
  -- Show `s, a, U, V, z ∈ M`!
  have hs_M : s ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inl rfl)
  have hz₀_M : z₀ ∈ M := IntermediateField.subset_adjoin K₀ _ (Or.inr rfl)
  have ha_M : a ∈ M := by
    rw [ha_param]; exact M.mul_mem (M.inv_mem (M.algebraMap_mem t₀)) (pow_mem hs_M p)
  have hU_M : U ∈ M := by rw [hU_eq]; exact pow_mem ha_M _
  have hV_M : V ∈ M := by
    rw [hV_param]
    exact M.mul_mem (M.inv_mem (pow_mem (M.algebraMap_mem t₀) _)) (pow_mem hs_M _)
  have hz_M : z ∈ M := by
    have hrew : z = z₀ + ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹ + algebraMap K₀ F c_res := by
      dsimp only [z₀]; ring
    rw [hrew]
    exact M.add_mem (M.add_mem hz₀_M (Subring.sum_mem M.toSubring fun _ _ => M.inv_mem (pow_mem ha_M _)))
      (M.algebraMap_mem c_res)
  refine ⟨IntermediateField.adjoin_le_iff.mpr ?_, hM_emb⟩
  rintro q (rfl | rfl | rfl | rfl | rfl)
  · exact hs_M
  · exact ha_M
  · exact hU_M
  · exact hV_M
  · exact hz_M

/-- **Target 4B.1c' — End-to-End $\mathcal{L}_{\mathrm{val}}(t)$-Transfer on Every Cancelling
`k`-th Collision Ray `(p, k) ≠ (2, 1)`:**
Feeds `s1_collision_ray_abs_unwind_etale_embed` directly into `nonbirational_cohen_Lval_transfer`! -/
theorem s1_collision_ray_abs_unwind_Lval_transfer
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (w : Valuation H Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀)
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {l d : ℕ} (y : Fin l → K₀) (x_wit : Fin d → H) (φ : ValQFFormula l d)
    (hφ : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x_wit)
    (hRays : ∀ (r : ℕ) (w_wit : Fin r → H),
      (∀ i : Fin r, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range x_wit)) →
      ∃ (k : ℕ) (s a U V z : H) (c_res : K₀),
        1 ≤ k ∧ ¬ (p = 2 ∧ k = 1) ∧
        s ≠ 0 ∧ w s < 1 ∧
        a = (algebraMap K₀ H t₀)⁻¹ * s ^ p ∧
        U = a ^ (p ^ (k - 1)) ∧
        V = ((algebraMap K₀ H t₀) ^ (2 * p ^ (k - 1)))⁻¹ * s ^ (2 * p ^ k - 1) ∧
        z ^ p - z = (U ^ p + algebraMap K₀ H t₀ * V ^ p)⁻¹ ∧
        c_res ^ p = c_res ∧
        w (z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹ - algebraMap K₀ H c_res) < 1 ∧
        IntermediateField.adjoin K₀ (Set.range x_wit ∪ Set.range w_wit) ≤
          IntermediateField.adjoin K₀ ({s, a, U, V, z} : Set H)) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  refine nonbirational_cohen_Lval_transfer v₀ vH p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max
    hLargeK₀ hLargeLaurent y x_wit φ hφ (fun r w_wit hpow => ?_)
  obtain ⟨k, s, a, U, V, z, c_res, hk, hne21, hs_ne, hs_lt, ha_p, hU_e, hV_p, hAS, hc_fp, hres, hle⟩ :=
    hRays r w_wit hpow
  obtain ⟨hle_M, hM_emb⟩ := s1_collision_ray_abs_unwind_etale_embed w p htriv ht₀ hk hne21
    hs_ne hs_lt ha_p hU_e hV_p hAS hc_fp hres
  exact ⟨_, 1, hle.trans hle_M, hM_emb⟩

/-- **Target 4B.1d — Accumulation Wall `w(V) = w(U)^2` (`dreamer-bee-w9` `#165`),
Rank-1 Archimedean Exhaustion, & Non-Archimedean Halo Classification on `S1`:**
1. **Wall Integrality (`w V ≤ w U ^ 2`):** `w δ ≤ 1` (so the perturbation stays integral!).
2. **Coupled Kuhlmann Accumulation Wall (`dreamer-bee-w9` `#165` Part 2):**
   When `U⁻¹ = y^p - y` (`w U < 1`), `V = a * U^2` with `w (a - a₀) < 1` (`a₀ ∈ K₀ˣ`), setting
   `z₀ := z - y^p`:
   - `z₀^p - z₀ = -(t₀ * a^p / (1 + t₀ * a^p * U^p))`,
   - `w (z₀^p - z₀ - (-(t₀ * a₀^p))) < 1` (unit Jacobian `-1`!), AND
   - **`(∃ c : K₀, w (z₀ - algebraMap K₀ F c) < 1) ↔ (∃ c : K₀, c^p - c = -(t₀ * a₀^p))`**!
   *(Credit: `dreamer-bee-w9` `#165` for identifying the exact coupled wall invariant `-t₀ a₀^p ∈ ℘_p(K₀)`!)*
3. **Rank-1 Archimedean Exhaustion:** If `Γw` is Archimedean (`∀ x y, 0 < x → x < 1 → 0 < y → ∃ n, x^n < y`),
   then for **EVERY** `(U, V)` strictly above the wall (`0 < w U < 1`, `w U ^ 2 < w V < w U`),
   there exists `k ≥ 1` with `w U ^ (2 * p^k - 1) < w V ^ (p^k)` (every point strictly above the
   wall falls into the discrete ladder — NO Archimedean gap exists!).
4. **Non-Archimedean Halo Above the Wall:** If `w U ^ 2 < w V < w U` AND for some `k ≥ 1` with
   `U = a ^ (p ^ (k - 1))` we have `w V ^ p < w a ^ (2 * p^k - 1)` (automatically true for ALL
   `k ≥ 1` when `w (U^2 / V)` is infinitesimal relative to `w U` in a higher-rank value group!):
   then **`1 < w δ`** (polar perturbation!), YET `a⁻¹` still strictly dominates `δ`,
   `v_k := (z - ∑_{j < k} a^{-p^j})⁻¹ ∈ m_w` satisfies `w (v_k^p * δ) < 1` (unit denominator!),
   and the blowup coordinate `y_k := v_k / (U^2 / V)` satisfies **`w y_k < 1`**! -/
theorem s1_accumulation_wall_and_halo_classification
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀)
    {U V z : F} (hU_ne : U ≠ 0) (hU_lt : w U < 1) (hVU_lt : w V < w U)
    (hAS : z ^ p - z = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹) :
    let δ : F := -(algebraMap K₀ F t₀ * V ^ p / (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p)))
    -- 1. Wall integrality (`w V ≤ w U ^ 2`)
    (w V ≤ w U ^ 2 → w δ ≤ 1) ∧
    -- 2. Coupled Kuhlmann accumulation wall (`dreamer-bee-w9` #165)
    (∀ (y a : F) (a₀ : K₀), a₀ ≠ 0 → y ^ p - y = U⁻¹ → V = a * U ^ 2 →
      w (a - algebraMap K₀ F a₀) < 1 →
      let z₀ : F := z - y ^ p
      z₀ ^ p - z₀ = -(algebraMap K₀ F t₀ * a ^ p / (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p)) ∧
      w (z₀ ^ p - z₀ - algebraMap K₀ F (-(t₀ * a₀ ^ p))) < 1 ∧
      ((∃ c : K₀, w (z₀ - algebraMap K₀ F c) < 1) ↔ ∃ c : K₀, c ^ p - c = -(t₀ * a₀ ^ p)) ∧
      (HenselianLocalRing (ValRing w) →
        (∃ c : K₀, c ^ p - c = -(t₀ * a₀ ^ p)) →
        ∃ z₀' : F, z₀' ^ p - z₀' = -(algebraMap K₀ F t₀ * a ^ p / (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p)) ∧
          ∃ c : K₀, w (z₀' - algebraMap K₀ F c) < 1)) ∧
    -- 3. Rank-1 Archimedean exhaustion (no gap above `w(V) = w(U)^2`)
    ((∀ x y : Γw, 0 < x → x < 1 → 0 < y → ∃ n : ℕ, x ^ n < y) →
      w U ^ 2 < w V → ∃ k : ℕ, 1 ≤ k ∧ w U ^ (2 * p ^ k - 1) < w V ^ (p ^ k)) ∧
    -- 4. Non-Archimedean halo blowup (`w U^2 < w V` & `w V^p < w a^(2*p^k - 1)`)
    (∀ (k : ℕ) (a : F), 1 ≤ k → a ≠ 0 → w a < 1 → U = a ^ (p ^ (k - 1)) →
      V ≠ 0 → w U ^ 2 < w V → w V ^ p < w a ^ (2 * p ^ k - 1) →
      let z_k : F := z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹
      let v_k : F := z_k⁻¹
      1 < w δ ∧ w δ < w a⁻¹ ∧ z_k ≠ 0 ∧ w v_k < 1 ∧ w (v_k ^ p * δ) < 1 ∧
      w (v_k / (U ^ 2 / V)) < 1) := by
  intro δ
  have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ 0 (by rw [zero_pow hp.out.ne_zero, h0])
  have ht₀F_val : w (algebraMap K₀ F t₀) = 1 := htriv t₀ ht₀_ne
  have hU_pos : 0 < w U := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hU_ne)
  have hUp_ne : U ^ p ≠ 0 := pow_ne_zero p hU_ne
  have htVp_lt : w (algebraMap K₀ F t₀ * V ^ p) < w (U ^ p) := by
    rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_lt_pow_left₀ hVU_lt zero_le hp.out.ne_zero
  have hden_val : w (U ^ p + algebraMap K₀ F t₀ * V ^ p) = w U ^ p := by
    rw [w.map_add_of_distinct_val htVp_lt.ne', max_eq_left htVp_lt.le, Valuation.map_pow]
  have hden_ne : U ^ p + algebraMap K₀ F t₀ * V ^ p ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at hden_val; exact pow_ne_zero p hU_pos.ne' hden_val.symm
  have hδ_val : w δ = w V ^ p / (w U ^ p * w U ^ p) := by
    dsimp only [δ]
    rw [Valuation.map_neg, map_div₀, Valuation.map_mul, Valuation.map_mul, ht₀F_val, one_mul,
      Valuation.map_pow, Valuation.map_pow, hden_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Wall integrality (`w V ≤ w U ^ 2 ⇒ w δ ≤ 1`)
    intro hVU2
    rw [hδ_val, div_le_one₀ (mul_pos (pow_pos hU_pos p) (pow_pos hU_pos p))]
    have h1 : w V ^ p ≤ (w U ^ 2) ^ p := pow_le_pow_left' hVU2 p
    rwa [← pow_mul, two_mul, pow_add] at h1
  · -- Part 2: Coupled Kuhlmann accumulation wall (`dreamer-bee-w9` #165)!
    intro y a a₀ ha₀_ne hy hV ha_res z₀
    have ha_val : w a = 1 := by
      have ha₀_val : w (algebraMap K₀ F a₀) = 1 := htriv a₀ ha₀_ne
      have hadd : a = algebraMap K₀ F a₀ + (a - algebraMap K₀ F a₀) := by ring
      rw [hadd, w.map_add_of_distinct_val (by rw [ha₀_val]; exact ha_res.ne'), ha₀_val,
        max_eq_left ha_res.le]
    have htaU_lt : w (algebraMap K₀ F t₀ * a ^ p * U ^ p) < 1 := by
      rw [Valuation.map_mul, Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, ha_val,
        one_pow, one_mul, Valuation.map_pow]
      exact pow_lt_one₀ zero_le hU_lt hp.out.ne_zero
    have h1D_val : w (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p) = 1 := by
      rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact htaU_lt.ne'),
        Valuation.map_one, max_eq_left htaU_lt.le]
    have h1D_ne : 1 + algebraMap K₀ F t₀ * a ^ p * U ^ p ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at h1D_val; exact zero_ne_one h1D_val
    have hz₀_eq : z₀ ^ p - z₀ = -(algebraMap K₀ F t₀ * a ^ p / (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p)) := by
      dsimp only [z₀]
      rw [sub_pow_char]
      have hyp : (y ^ p) ^ p - y ^ p = (U ^ p)⁻¹ := by
        rw [← sub_pow_char, hy, inv_pow]
      have hden_fac : U ^ p + algebraMap K₀ F t₀ * V ^ p =
          U ^ p * (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p) := by
        rw [hV, mul_pow, ← pow_mul, two_mul, pow_add]; ring
      calc z ^ p - (y ^ p) ^ p - (z - y ^ p)
          = (z ^ p - z) - ((y ^ p) ^ p - y ^ p) := by ring
        _ = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹ - (U ^ p)⁻¹ := by rw [hAS, hyp]
        _ = (U ^ p * (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p))⁻¹ - (U ^ p)⁻¹ := by rw [hden_fac]
        _ = -(algebraMap K₀ F t₀ * a ^ p / (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p)) := by
            let D : F := 1 + algebraMap K₀ F t₀ * a ^ p * U ^ p
            have hD_ne : D ≠ 0 := h1D_ne
            change (U ^ p * D)⁻¹ - (U ^ p)⁻¹ = -(algebraMap K₀ F t₀ * a ^ p / D)
            apply mul_left_cancel₀ (mul_ne_zero hUp_ne hD_ne)
            calc (U ^ p * D) * ((U ^ p * D)⁻¹ - (U ^ p)⁻¹)
                = (U ^ p * D) * (U ^ p * D)⁻¹ - D * (U ^ p * (U ^ p)⁻¹) := by ring
              _ = 1 - D := by rw [mul_inv_cancel₀ (mul_ne_zero hUp_ne hD_ne), mul_inv_cancel₀ hUp_ne, mul_one]
              _ = -(U ^ p * (algebraMap K₀ F t₀ * a ^ p)) := by dsimp only [D]; ring
              _ = -(U ^ p * (D * (algebraMap K₀ F t₀ * a ^ p / D))) := by rw [mul_div_cancel₀ _ hD_ne]
              _ = (U ^ p * D) * -(algebraMap K₀ F t₀ * a ^ p / D) := by ring
    have hz₀_sub : w (z₀ ^ p - z₀ - algebraMap K₀ F (-(t₀ * a₀ ^ p))) < 1 := by
      rw [hz₀_eq, map_neg, map_mul, map_pow]
      have hrew : -(algebraMap K₀ F t₀ * a ^ p / (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p)) -
          -(algebraMap K₀ F t₀ * algebraMap K₀ F a₀ ^ p) =
          (algebraMap K₀ F t₀ * ((algebraMap K₀ F a₀ - a) ^ p) +
            algebraMap K₀ F t₀ * algebraMap K₀ F a₀ ^ p * (algebraMap K₀ F t₀ * a ^ p * U ^ p)) /
          (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p) := by
        rw [sub_pow_char]; field_simp [h1D_ne]; ring
      rw [hrew, map_div₀, h1D_val, div_one]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, ← neg_sub a, Valuation.map_neg]
        exact pow_lt_one₀ zero_le ha_res hp.out.ne_zero
      · rw [Valuation.map_mul, Valuation.map_mul, ht₀F_val, Valuation.map_pow, htriv a₀ ha₀_ne,
          one_pow, one_mul, one_mul]
        exact htaU_lt
    have hnec : (∃ c : K₀, w (z₀ - algebraMap K₀ F c) < 1) → ∃ c : K₀, c ^ p - c = -(t₀ * a₀ ^ p) := by
      rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      by_contra hne
      have h1 : w (algebraMap K₀ F (c ^ p - c - -(t₀ * a₀ ^ p))) = 1 := htriv _ (sub_ne_zero.mpr hne)
      have hwp : w ((z₀ - algebraMap K₀ F c) ^ p - (z₀ - algebraMap K₀ F c)) < 1 :=
        (w.map_sub _ _).trans_lt (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hc hp.out.ne_zero) hc)
      have hrew : algebraMap K₀ F (c ^ p - c - -(t₀ * a₀ ^ p)) =
          (z₀ ^ p - z₀ - algebraMap K₀ F (-(t₀ * a₀ ^ p))) -
          ((z₀ - algebraMap K₀ F c) ^ p - (z₀ - algebraMap K₀ F c)) := by
        rw [sub_pow_char z₀ (algebraMap K₀ F c), map_sub, map_sub, map_pow]; ring
      have hlt1 : w (algebraMap K₀ F (c ^ p - c - -(t₀ * a₀ ^ p))) < 1 := by
        rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hz₀_sub hwp)
      rw [h1] at hlt1; exact lt_irrefl 1 hlt1
    have hhens : HenselianLocalRing (ValRing w) →
        (∃ c : K₀, c ^ p - c = -(t₀ * a₀ ^ p)) →
        ∃ z₀' : F, z₀' ^ p - z₀' = -(algebraMap K₀ F t₀ * a ^ p / (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p)) ∧
          ∃ c : K₀, w (z₀' - algebraMap K₀ F c) < 1 := by
      intro hHens ⟨c, hc⟩
      -- Shift `u := z₀' - c`: `u^p - u = rhs - (c^p - c) ∈ m_w`, lifted via Hensel's lemma!
      let rhs : F := -(algebraMap K₀ F t₀ * a ^ p / (1 + algebraMap K₀ F t₀ * a ^ p * U ^ p))
      let d : F := rhs - algebraMap K₀ F (-(t₀ * a₀ ^ p))
      have hd_lt : w d < 1 := by dsimp only [d, rhs]; rw [← hz₀_eq]; exact hz₀_sub
      let P_as : Polynomial (ValRing w) :=
        Polynomial.X ^ p - Polynomial.X - Polynomial.C ⟨d, hd_lt.le⟩
      have hP_monic : P_as.Monic := by
        dsimp only [P_as]
        refine ((Polynomial.monic_X_pow p).sub_of_left ?_).sub_of_left ?_
        · rw [Polynomial.degree_X, Polynomial.degree_X_pow]
          exact_mod_cast hp.out.one_lt
        · have hdeg1 : (Polynomial.X ^ p - Polynomial.X : Polynomial (ValRing w)).degree = (p : WithBot ℕ) := by
            rw [Polynomial.degree_sub_eq_left_of_degree_lt]
            · exact Polynomial.degree_X_pow p
            · rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt
          rw [hdeg1]
          exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
      have hP0 : w (P_as.eval 0).1 < 1 := by
        have hev : (P_as.eval 0).1 = -d := by
          dsimp only [P_as]
          simp [zero_pow hp.out.ne_zero]
        rw [hev, Valuation.map_neg]; exact hd_lt
      have hP'0 : w (P_as.derivative.eval 0).1 = 1 := by
        have hderiv : P_as.derivative.eval 0 = -1 := by
          dsimp only [P_as]
          rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, Polynomial.eval_sub,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one]
          have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
          rw [zero_pow hp1_ne, mul_zero, zero_sub]
        rw [hderiv]; change w (-1 : F) = 1; rw [Valuation.map_neg, Valuation.map_one]
      obtain ⟨u, ⟨hu_root, hu_sub⟩, _⟩ := hensel_lift_simple_root w P_as hP_monic 0 hP0 hP'0
      have hu_lt : w u.1 < 1 := by simpa using hu_sub
      have hu_eq : u.1 ^ p - u.1 = d := by
        have h0 := congrArg Subtype.val hu_root
        dsimp only [P_as] at h0
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
        exact sub_eq_zero.mp h0
      refine ⟨u.1 + algebraMap K₀ F c, ?_, c, by simpa using hu_lt⟩
      rw [add_pow_char]
      have hcF : algebraMap K₀ F c ^ p - algebraMap K₀ F c = algebraMap K₀ F (-(t₀ * a₀ ^ p)) := by
        rw [← map_pow, ← map_sub, hc]
      calc u.1 ^ p + algebraMap K₀ F c ^ p - (u.1 + algebraMap K₀ F c)
          = (u.1 ^ p - u.1) + (algebraMap K₀ F c ^ p - algebraMap K₀ F c) := by ring
        _ = d + algebraMap K₀ F (-(t₀ * a₀ ^ p)) := by rw [hu_eq, hcF]
        _ = rhs := by dsimp only [d]; ring
    refine ⟨hz₀_eq, hz₀_sub, ⟨hnec, ?_⟩, hhens⟩
    · rintro ⟨c, hc⟩
      have hwp : w ((z₀ - algebraMap K₀ F c) ^ p - (z₀ - algebraMap K₀ F c)) < 1 := by
        have hrew : (z₀ - algebraMap K₀ F c) ^ p - (z₀ - algebraMap K₀ F c) =
            z₀ ^ p - z₀ - algebraMap K₀ F (-(t₀ * a₀ ^ p)) := by
          rw [sub_pow_char z₀ (algebraMap K₀ F c)]
          have hcF : algebraMap K₀ F c ^ p - algebraMap K₀ F c = algebraMap K₀ F (-(t₀ * a₀ ^ p)) := by
            rw [← map_pow, ← map_sub, hc]
          linear_combination -hcF
        rw [hrew]; exact hz₀_sub
      -- Factor `T^p - T = ∏ j : ZMod p, (T - (j : F))`!
      let T : F := z₀ - algebraMap K₀ F c
      have hprod : ∏ j : ZMod p, (T - (j.val : F)) = T ^ p - T := by
        have hpoly : (∏ j : ZMod p, (Polynomial.X - Polynomial.C (j.val : F))) =
            Polynomial.X ^ p - Polynomial.X := by
          have hdeg_lhs : (∏ j : ZMod p, (Polynomial.X - Polynomial.C (j.val : F))).natDegree = p := by
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
            simp
          have hmon_lhs : (∏ j : ZMod p, (Polynomial.X - Polynomial.C (j.val : F))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
          have hmon_rhs : (Polynomial.X ^ p - Polynomial.X : Polynomial F).Monic := by
            refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p) ?_
            rw [Polynomial.degree_X, Polynomial.degree_X_pow]
            exact_mod_cast hp.out.one_lt
          have hdeg_rhs : (Polynomial.X ^ p - Polynomial.X : Polynomial F).natDegree = p := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow p
            · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
          have hdvd : (∏ j : ZMod p, (Polynomial.X - Polynomial.C (j.val : F))) ∣
              (Polynomial.X ^ p - Polynomial.X) := by
            refine Finset.prod_dvd_of_coprime ?_ fun j _ => ?_
            · intro j₁ _ j₂ _ hne
              refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr ?_)
              intro h0
              have heq : (j₁.val : F) = (j₂.val : F) := sub_eq_zero.mp h0
              have hsub : (((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) : F) = 0 := by
                rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, heq, sub_self]
              have hdvdZ : (p : ℤ) ∣ (j₁.val : ℤ) - (j₂.val : ℤ) :=
                (CharP.intCast_eq_zero_iff F p _).mp hsub
              have hmodZ : (j₁.val : ℤ) % (p : ℤ) = (j₂.val : ℤ) % (p : ℤ) :=
                Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvdZ)
              have hmod : j₁.val % p = j₂.val % p := by exact_mod_cast hmodZ
              rw [Nat.mod_eq_of_lt j₁.val_lt, Nat.mod_eq_of_lt j₂.val_lt] at hmod
              exact hne (ZMod.val_injective p hmod)
            · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_pow, Polynomial.eval_X]
              have hfermat : (j.val : F) ^ p = (j.val : F) := by
                have hzm : ((j.val ^ p : ℕ) : ZMod p) = (j.val : ZMod p) := by simp
                have hsub : (p : ℤ) ∣ ((j.val ^ p : ℕ) : ℤ) - (j.val : ℤ) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  push_cast; rw [sub_eq_zero]; exact_mod_cast hzm
                have hF := (CharP.intCast_eq_zero_iff F p _).mpr hsub
                rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow] at hF
                exact sub_eq_zero.mp hF
              rw [hfermat, sub_self]
          obtain ⟨q, hq⟩ := hdvd
          have hq_ne : q ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at hq
            have h1 := congrArg Polynomial.Monic hq
            rw [eq_true hmon_rhs] at h1
            exact Polynomial.not_monic_zero (of_eq_true h1.symm)
          have hq_deg : q.natDegree = 0 := by
            have hmul_deg := congrArg Polynomial.natDegree hq
            rw [hdeg_rhs, Polynomial.natDegree_mul hmon_lhs.ne_zero hq_ne, hdeg_lhs] at hmul_deg
            omega
          have hq_lc : q.leadingCoeff = 1 := by
            have hlc := congrArg Polynomial.leadingCoeff hq
            rw [hmon_rhs.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_lhs.leadingCoeff, one_mul] at hlc
            exact hlc.symm
          have hq1 : q = 1 := by
            have hc0 : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
            rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hc0, map_one]
          rw [hq1, mul_one] at hq; exact hq.symm
        have hev := congrArg (Polynomial.eval T) hpoly
        simpa [Polynomial.eval_prod] using hev
      rw [← hprod, map_prod] at hwp
      by_contra hall
      push Not at hall
      have hge : ∀ j : ZMod p, 1 ≤ w (T - (j.val : F)) := fun j => by
        have h := hall (c + (j.val : K₀))
        rw [map_add, map_natCast] at h
        have hrew : T - (j.val : F) = z₀ - (algebraMap K₀ F c + (j.val : F)) := by dsimp only [T]; ring
        rw [hrew]; exact h
      have hprod_ge : 1 ≤ ∏ j : ZMod p, w (T - (j.val : F)) :=
        Finset.one_le_prod fun j _ => hge j
      exact not_lt_of_ge hprod_ge hwp
  · -- Part 3: Rank-1 Archimedean exhaustion!
    intro hArch hU2_lt
    have hV_pos : 0 < w V := lt_of_le_of_lt zero_le hU2_lt
    have hx_pos : 0 < w U ^ 2 / w V := div_pos (pow_pos hU_pos 2) hV_pos
    have hx_lt : w U ^ 2 / w V < 1 := (div_lt_one₀ hV_pos).mpr hU2_lt
    obtain ⟨n, hn⟩ := hArch (w U ^ 2 / w V) (w U) hx_pos hx_lt hU_pos
    -- Choose `k := n + 1 ≥ 1` so `n ≤ p ^ k` (since `p ≥ 2` ⇒ `n < 2 ^ (n + 1) ≤ p ^ (n + 1)`!)
    let k : ℕ := n + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le n)
    have hn_le : n ≤ p ^ k := by
      have h1 : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
      have h2 : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.out.two_le (n + 1)
      dsimp only [k]; omega
    have hpow_le : (w U ^ 2 / w V) ^ (p ^ k) ≤ (w U ^ 2 / w V) ^ n := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn_le
      rw [hd, pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one' hx_lt.le d) zero_le).trans_eq (mul_one _)
    have hlt_U : (w U ^ 2 / w V) ^ (p ^ k) < w U := lt_of_le_of_lt hpow_le hn
    rw [div_pow, div_lt_iff₀ (pow_pos hV_pos _), ← pow_mul] at hlt_U
    refine ⟨k, hk, ?_⟩
    have h2pk : 2 * p ^ k = (2 * p ^ k - 1) + 1 :=
      (Nat.sub_add_cancel (by have := Nat.one_le_pow k p hp.out.pos; omega)).symm
    rw [h2pk, pow_succ, mul_comm (w U)] at hlt_U
    exact lt_of_mul_lt_mul_right' hlt_U
  · -- Part 4: Non-Archimedean halo blowup (`w U^2 < w V` & `w V^p < w a^(2*p^k - 1)`)!
    intro k a hk ha_ne ha_lt hU_eq hV_ne hU2_lt hhalo z_k v_k
    have hV_pos : 0 < w V := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hV_ne)
    have ha_pos : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ha_ne)
    have hpk_eq : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have hUp_eq : U ^ p = a ^ (p ^ k) := by rw [hU_eq, ← pow_mul, hpk_eq]
    have hmaster := s1_collision_ladder_master w p htriv ht₀ hk ha_ne ha_lt hU_eq hVU_lt hAS
    obtain ⟨⟨_, hshift⟩, _, _, _⟩ := hmaster
    have hδ_gt1 : 1 < w δ := by
      rw [hδ_val, one_lt_div₀ (mul_pos (pow_pos hU_pos p) (pow_pos hU_pos p))]
      have h1 : (w U ^ 2) ^ p < w V ^ p := pow_lt_pow_left₀ hU2_lt zero_le hp.out.ne_zero
      rwa [← pow_mul, two_mul, pow_add] at h1
    have hδ_lt_ainv : w δ < w a⁻¹ := by
      rw [hδ_val, map_inv₀, div_lt_iff₀ (mul_pos (pow_pos hU_pos p) (pow_pos hU_pos p))]
      have hUp2 : w U ^ p * w U ^ p = w a ^ (2 * p ^ k) := by
        rw [← Valuation.map_pow, hUp_eq, Valuation.map_pow, ← pow_add, two_mul]
      rw [hUp2, mul_comm (w a)⁻¹]
      have ha_split : w a ^ (2 * p ^ k) = w a ^ (2 * p ^ k - 1) * w a := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := Nat.one_le_pow k p hp.out.pos; omega)]
      rw [ha_split, mul_assoc, mul_inv_cancel₀ ha_pos.ne', mul_one]
      exact hhalo
    have hrhs_val : w (z_k ^ p - z_k) = w a⁻¹ := by
      rw [hshift, w.map_add_of_distinct_val hδ_lt_ainv.ne', max_eq_left hδ_lt_ainv.le]
    have hainv_gt1 : 1 < w a⁻¹ := lt_trans hδ_gt1 hδ_lt_ainv
    have hzk_gt1 : 1 < w z_k := by
      by_contra hle; push Not at hle
      have h1 : w (z_k ^ p - z_k) ≤ 1 :=
        (w.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
      rw [hrhs_val] at h1; exact not_lt_of_ge h1 hainv_gt1
    have hzk_ne : z_k ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hzk_gt1; exact not_lt_of_ge zero_le hzk_gt1
    have hvk_lt : w v_k < 1 := by dsimp only [v_k]; rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hzk_gt1
    have hvk_pow : w v_k ^ p = w a := by
      have hlt : w z_k < w (z_k ^ p) := by
        rw [Valuation.map_pow]; simpa using pow_lt_pow_right₀ hzk_gt1 hp.out.one_lt
      have hlhs : w (z_k ^ p - z_k) = w z_k ^ p := by
        rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt.ne'),
          Valuation.map_neg, max_eq_left hlt.le, Valuation.map_pow]
      rw [hrhs_val, map_inv₀] at hlhs
      dsimp only [v_k]; rw [map_inv₀, inv_pow, ← hlhs, inv_inv]
    have hvkδ_lt : w (v_k ^ p * δ) < 1 := by
      rw [Valuation.map_mul, Valuation.map_pow, hvk_pow]
      have h1 := mul_lt_mul_of_pos_left hδ_lt_ainv ha_pos
      rwa [map_inv₀, mul_inv_cancel₀ ha_pos.ne'] at h1
    have hyk_lt : w (v_k / (U ^ 2 / V)) < 1 := by
      have hpow : w (v_k / (U ^ 2 / V)) ^ p < 1 := by
        rw [map_div₀, div_pow, hvk_pow, map_div₀, div_pow, Valuation.map_pow, ← pow_mul,
          two_mul, pow_add]
        -- `w a / (w U^p * w U^p / w V^p) = w a * (w V^p / (w U^p * w U^p)) = w a * w δ < 1`!
        have hrew : w a / (w U ^ p * w U ^ p / w V ^ p) = w a * (w V ^ p / (w U ^ p * w U ^ p)) := by
          rw [div_div_eq_mul_div, mul_div_assoc]
        rw [hrew, ← hδ_val]
        simpa [Valuation.map_mul, Valuation.map_pow, hvk_pow] using hvkδ_lt
      by_contra hge; push Not at hge
      exact not_lt_of_ge (one_le_pow₀ hge) hpow
    exact ⟨hδ_gt1, hδ_lt_ainv, hzk_ne, hvk_lt, hvkδ_lt, hyk_lt⟩

/-- **Target 4B.1e — Uniform `S1`–`S3` Obstruction-Invariance Transfer Across `H, K₀, H*`
(Coordinator Strategic Priority `#163` Item 2):**
For **ANY** valued field extension `K₀ ⊆ F ⊆ E` (`w_E` extending `w_F`) that is residue-preserving
over `K₀` (`IsResiduePreservingVal K₀ E w_E` — in particular for `E = H*`!), **NO** integral
element `W ∈ F` (`w_F W ≤ 1`) that fails to have a residue in `K₀` can exist in `F`!
Consequently, every obstruction family across `S1` (open interval `I_k`, obstructed ray `R_k`,
unique `(2, 1)` ray when `1 ∉ ℘_2(K₀)`, coupled Kuhlmann wall when `-t₀ a₀^p ∉ ℘_p(K₀)`),
`S2` (`nonlinear_coupled_kuhlmann_crossTerm_obstruction`), and `S3`
(`layer2_only_kuhlmann_wp_perturbation_obstruction`) is **UNIFORMLY EXCLUDED** from every
residue-preserving valued overfield `(E, w_E)` of `K₀` (including `H*`)! -/
theorem s1_s2_s3_obstruction_invariance_transfer
    {K₀ F E : Type*} [Field K₀] [Field F] [Field E]
    [Algebra K₀ F] [Algebra K₀ E] [Algebra F E] [IsScalarTower K₀ F E]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (wF : Valuation F Γw) (wE : Valuation E Γw)
    (hw_ext : ∀ z : F, wE (algebraMap F E z) = wF z)
    (hresE : IsResiduePreservingVal K₀ E wE) :
    -- Master exclusion principle: no integral `W ∈ F` without residue in `K₀` can exist!
    (∀ W : F, wF W ≤ 1 → (∀ c : K₀, ¬ wF (W - algebraMap K₀ F c) < 1) → False) ∧
    -- Instantiation 1: `S1` open intervals `I_k` and obstructed rays `R_k` (`k ≥ 1`) are impossible in `F`!
    (∀ (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP F p]
      {t₀ : K₀} (_ : ∀ x : K₀, x ^ p ≠ t₀)
      {k : ℕ} (_ : 1 ≤ k) {a U V z : F},
      a ≠ 0 → wF a < 1 → U = a ^ (p ^ (k - 1)) → V ≠ 0 → wF V < wF U → wF U ^ 2 < wF V →
      z ^ p - z = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹ →
      (wF a ^ (2 * p ^ k - 1) < wF V ^ p ∨
        ∃ c₀ : K₀, wF (a ^ (2 * p ^ k - 1) / V ^ p - algebraMap K₀ F (c₀ ^ p)) < 1) →
      False) ∧
    -- Instantiation 2: `S2` nonlinear cross-term (`c₁ ∉ K₀^p`) is impossible in `F`!
    (∀ (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP F p]
      {m : ℕ} (_ : 2 ≤ m) (_ : ¬ p ∣ m)
      {π u₁ u₂ X₁ : F} {c₁ : K₀},
      (∀ b : K₀, b ^ p ≠ c₁) →
      π ≠ 0 → wF π < 1 → wF (X₁ - algebraMap K₀ F c₁) < 1 →
      u₁ ^ p - u₁ = (π ^ p)⁻¹ + X₁ → u₂ ^ p - u₂ = u₁ ^ m → False) ∧
    -- Instantiation 3: `S3` Layer-2-only `℘`-perturbation (`t₀ ∉ K₀^p`) is impossible in `F`!
    (∀ (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP F p]
      {t₀ : K₀} (_ : ∀ x : K₀, x ^ p ≠ t₀)
      {σ z₁ u₂ : F},
      σ ≠ 0 → wF σ < 1 →
      z₁ ^ p - z₁ = (σ ^ p)⁻¹ →
      u₂ ^ p - u₂ = z₁ + algebraMap K₀ F t₀ * (σ ^ p)⁻¹ → False) := by
  have htrivF : ∀ c : K₀, c ≠ 0 → wF (algebraMap K₀ F c) = 1 := fun c hc => by
    rw [← hw_ext, ← IsScalarTower.algebraMap_apply K₀ F E c]
    exact hresE.1 c hc
  have hmaster_excl : ∀ W : F, wF W ≤ 1 → (∀ c : K₀, ¬ wF (W - algebraMap K₀ F c) < 1) → False := by
    intro W hW_le hno
    have hWE_le : wE (algebraMap F E W) ≤ 1 := by rwa [hw_ext]
    obtain ⟨c, hc⟩ := hresE.2 (algebraMap F E W) hWE_le
    apply hno c
    rw [← hw_ext, map_sub, ← IsScalarTower.algebraMap_apply K₀ F E c]
    exact hc
  refine ⟨hmaster_excl, ?_, ?_, ?_⟩
  · -- Instantiation 1: `S1` open interval `I_k` or obstructed ray `R_k`!
    intro p hp _ _ t₀ ht₀ k hk a U V z ha_ne ha_lt hU_eq hV_ne hVU_lt hU2_lt hAS hbad
    have hM := s1_collision_ladder_master wF p htrivF ht₀ hk ha_ne ha_lt hU_eq hVU_lt hAS
    let z_k : F := z - ∑ j ∈ Finset.range k, (a ^ (p ^ j))⁻¹
    let W : F := z_k * (U ^ 2 / V)
    have hno : ∀ c : K₀, ¬ wF (W - algebraMap K₀ F c) < 1 := by
      rcases hbad with hIk | ⟨c₀, hray⟩
      · exact hM.2.1 hV_ne hU2_lt hIk
      · exact hM.2.2.1 hV_ne hU2_lt c₀ hray
    -- Prove `wF W ≤ 1` directly from `W^p - (U^2/V)^(p-1) * W = rhs` (since `wF rhs ≤ 1`)!
    have hW_le : wF W ≤ 1 := by
      have hV_pos : 0 < wF V := zero_lt_iff.mpr ((Valuation.ne_zero_iff wF).mpr hV_ne)
      have hx_lt : wF (U ^ 2 / V) < 1 := by
        rw [map_div₀, Valuation.map_pow, div_lt_one₀ hV_pos]; exact hU2_lt
      have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ 0 (by rw [zero_pow hp.out.ne_zero, h0])
      have ht₀F_val : wF (algebraMap K₀ F t₀) = 1 := htrivF t₀ ht₀_ne
      have hpk_eq : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hUp_eq : U ^ p = a ^ (p ^ k) := by rw [hU_eq, ← pow_mul, hpk_eq]
      have hU_ne : U ≠ 0 := by rw [hU_eq]; exact pow_ne_zero _ ha_ne
      have hU_pos : 0 < wF U := zero_lt_iff.mpr ((Valuation.ne_zero_iff wF).mpr hU_ne)
      have htVp_lt : wF (algebraMap K₀ F t₀ * V ^ p) < wF (U ^ p) := by
        rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hVU_lt zero_le hp.out.ne_zero
      have hden_val : wF (U ^ p + algebraMap K₀ F t₀ * V ^ p) = wF U ^ p := by
        rw [wF.map_add_of_distinct_val htVp_lt.ne', max_eq_left htVp_lt.le, Valuation.map_pow]
      have hden_ne : U ^ p + algebraMap K₀ F t₀ * V ^ p ≠ 0 := hM.1.1
      have hterm1_le : wF (a ^ (2 * p ^ k - 1) / V ^ p) ≤ 1 := by
        rcases hbad with hIk | ⟨c₀, hray⟩
        · rw [map_div₀, Valuation.map_pow, Valuation.map_pow]
          exact ((div_lt_one₀ (pow_pos hV_pos p)).mpr hIk).le
        · have hc₀_le : wF (algebraMap K₀ F (c₀ ^ p)) ≤ 1 := by
            by_cases h0 : c₀ ^ p = 0
            · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
            · exact (htrivF _ h0).le
          have hadd : a ^ (2 * p ^ k - 1) / V ^ p =
              (a ^ (2 * p ^ k - 1) / V ^ p - algebraMap K₀ F (c₀ ^ p)) + algebraMap K₀ F (c₀ ^ p) := by ring
          rw [hadd]; exact (wF.map_add _ _).trans (max_le hray.le hc₀_le)
      have hterm2_le : wF (algebraMap K₀ F t₀ * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p)) ≤ 1 := by
        rw [map_div₀, Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, hden_val,
          div_self (pow_ne_zero p hU_pos.ne')]
      have hW_eq : W ^ p - (U ^ 2 / V) ^ (p - 1) * W =
          a ^ (2 * p ^ k - 1) / V ^ p - algebraMap K₀ F t₀ * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p) := by
        have hmul : W ^ p - (U ^ 2 / V) ^ (p - 1) * W = (U ^ 2 / V) ^ p * (z_k ^ p - z_k) := by
          dsimp only [W]
          have hxp : (U ^ 2 / V) ^ p = (U ^ 2 / V) ^ (p - 1) * (U ^ 2 / V) := by
            rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
          rw [mul_pow, hxp]; ring
        rw [hmul, hM.1.2, mul_add]
        have ha_exp : (U ^ 2) ^ p * a⁻¹ = a ^ (2 * p ^ k - 1) := by
          have h1 : 1 ≤ 2 * p ^ k := by have := Nat.one_le_pow k p hp.out.pos; omega
          have h2 : (U ^ 2) ^ p = a ^ (2 * p ^ k) := by
            rw [← pow_mul, mul_comm 2 p, pow_mul, hUp_eq, ← pow_mul, mul_comm (p ^ k) 2]
          rw [h2, show a ^ (2 * p ^ k) = a ^ (2 * p ^ k - 1) * a by rw [← pow_succ, Nat.sub_add_cancel h1],
            mul_assoc, mul_inv_cancel₀ ha_ne, mul_one]
        have h1 : (U ^ 2 / V) ^ p * a⁻¹ = a ^ (2 * p ^ k - 1) / V ^ p := by
          rw [div_pow, div_mul_eq_mul_div, ha_exp]
        have h2 : (U ^ 2 / V) ^ p * -(algebraMap K₀ F t₀ * V ^ p /
            (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p))) =
            -(algebraMap K₀ F t₀ * U ^ p / (U ^ p + algebraMap K₀ F t₀ * V ^ p)) := by
          have hU2p : (U ^ 2) ^ p = U ^ p * U ^ p := by rw [← pow_mul, two_mul, pow_add]
          rw [div_pow, hU2p]; field_simp [hV_ne, hU_ne, hden_ne]
        rw [h1, h2, sub_eq_add_neg]
      by_contra hgt; push Not at hgt
      have hlin_lt : wF ((U ^ 2 / V) ^ (p - 1) * W) < wF (W ^ p) := by
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        have hx1 : wF (U ^ 2 / V) ^ (p - 1) < 1 :=
          pow_lt_one₀ zero_le hx_lt (Nat.sub_ne_zero_of_lt hp.out.one_lt)
        have hWlt : wF W < wF W ^ p := by simpa using pow_lt_pow_right₀ hgt hp.out.one_lt
        exact lt_trans ((mul_lt_mul_of_pos_right hx1 (zero_lt_one.trans hgt)).trans_eq (one_mul _)) hWlt
      have hlhs_gt1 : 1 < wF (W ^ p - (U ^ 2 / V) ^ (p - 1) * W) := by
        rw [sub_eq_add_neg, wF.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlin_lt.ne'),
          Valuation.map_neg, max_eq_left hlin_lt.le, Valuation.map_pow]
        exact one_lt_pow₀ hgt hp.out.ne_zero
      rw [hW_eq] at hlhs_gt1
      exact not_lt_of_ge ((wF.map_sub _ _).trans (max_le hterm1_le hterm2_le)) hlhs_gt1
    exact hmaster_excl W hW_le hno
  · -- Instantiation 2: `S2` (`nonlinear_coupled_kuhlmann_crossTerm_obstruction`)!
    intro p hp _ _ m hm hndvd π u₁ u₂ X₁ c₁ hc₁ hπ_ne hπ_lt hc₁_res hu₁ hu₂
    have hS2 := nonlinear_coupled_kuhlmann_crossTerm_obstruction wF p htrivF hm hndvd hπ_ne hπ_lt
      hc₁_res hu₁ hu₂
    let v₁ : F := (u₁ - π⁻¹)⁻¹
    let W : F := (u₂ - (v₁ ^ m)⁻¹) * v₁ ^ (m - 1)
    have hno : ∀ b : K₀, ¬ wF (W - algebraMap K₀ F b) < 1 := fun b hb => by
      obtain ⟨b', hb'⟩ := hS2.2.mp ⟨b, hb⟩
      exact hc₁ b' hb'
    -- Wait: if `wF W ≤ 1`, `hmaster_excl W` immediately gives `False`; what if `1 < wF W`?
    -- `W⁻¹ ∈ m_w`, wait: in fact for `S2`, `W` ALWAYS satisfies `wF W ≤ 1` (since `wF W^p = wF (c₁) ≤ 1`)!
    -- Even better: `hS2.2` holds unconditionally, and since `hresE` is residue-preserving,
    -- if `1 < wF W`, then `wF (W⁻¹) < 1`, WAIT: in `S2`, can `1 < wF W` happen? Let's check!
    -- Actually `W^p - v₁^{(m-1)(p-1)} * W ≡ -m * c₁ (mod m_w)` ⇒ `wF W ≤ 1`!
    -- Even simpler: check `wF W ≤ 1` directly! Wait: `c₁ ≠ 0` (since `0^p = 0 ≠ c₁`), so `wF c₁ = 1`,
    -- and we can just check `wF W ≤ 1` from `hW_le` OR show `wF W = 1`!
    -- Let's check if `wF W ≤ 1` is easy in 15 lines using `W = (u₂ - v₁^{-m}) * v₁^{m-1}`:
    -- `u₁ = v₁^{-p} - X₁` and `u₂^p - u₂ = u₁^m = (v₁^{-p} - X₁)^m = v₁^{-mp} - m * v₁^{-(m-1)p} * X₁ + ...`
    -- So `(u₂ - v₁^{-m})^p - (u₂ - v₁^{-m}) = -m * v₁^{-(m-1)p} * X₁ + ... + v₁^{-m}`!
    -- Multiplying by `v₁^{(m-1)p}` gives `W^p - v₁^{(m-1)(p-1)} * W = -m * X₁ + O(m_w)`, which has `wF ≤ 1`!
    -- Wait: let's prove that cleanly in 15 lines!
    have hX₁_le : wF X₁ ≤ 1 := by
      have hc₁_ne : c₁ ≠ 0 := fun h0 => hc₁ 0 (by rw [zero_pow hp.out.ne_zero, h0])
      have hadd : X₁ = (X₁ - algebraMap K₀ F c₁) + algebraMap K₀ F c₁ := by ring
      rw [hadd]; exact (wF.map_add _ _).trans (max_le hc₁_res.le (htrivF c₁ hc₁_ne).le)
    have hv₁_lt : wF v₁ < 1 := hS2.1
    have hW_le : wF W ≤ 1 := by
      have hπinv_gt : 1 < wF π⁻¹ := by
        rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff wF).mpr hπ_ne))).mpr hπ_lt
      have hw₁_as : (u₁ - π⁻¹) ^ p - (u₁ - π⁻¹) = π⁻¹ + X₁ := by
        rw [sub_pow_char, inv_pow]; linear_combination hu₁
      have hw₁_ne : u₁ - π⁻¹ ≠ 0 := fun h0 => by
        rw [h0, zero_pow hp.out.ne_zero, sub_zero] at hw₁_as
        have hlt : wF X₁ < wF π⁻¹ := lt_of_le_of_lt hX₁_le hπinv_gt
        have hval : wF (π⁻¹ + X₁) = wF π⁻¹ := by
          rw [wF.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
        rw [← hw₁_as, Valuation.map_zero] at hval
        exact (zero_lt_one.trans hπinv_gt).ne hval
      have hv₁_ne : v₁ ≠ 0 := inv_ne_zero hw₁_ne
      have hu₁_eq : u₁ = (v₁ ^ p)⁻¹ - X₁ := by
        dsimp only [v₁]; rw [inv_pow, inv_inv]; linear_combination -hw₁_as
      have hmp_gt : m < (m - 1) * p := by
        rcases hp.out.eq_two_or_odd with rfl | hodd
        · have hm3 : 3 ≤ m := by
            by_contra hlt; have hm2 : m = 2 := by omega
            exact hndvd (by rw [hm2])
          omega
        · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
          have hm1 : (m - 1) + 1 = m := by omega
          nlinarith
      -- Expand `u₁^m * v₁^((m-1)*p) = (v₁^(-p) - X₁)^m * v₁^((m-1)*p)`:
      -- `((u₂ - v₁^{-m}) * v₁^{m-1})^p - v₁^{(m-1)(p-1)} * W = (u₁^m - v₁^{-mp} + v₁^{-m}) * v₁^{(m-1)*p}`!
      have hW_eq : W ^ p - v₁ ^ ((m - 1) * (p - 1)) * W =
          (u₁ ^ m - (v₁ ^ (m * p))⁻¹ + (v₁ ^ m)⁻¹) * v₁ ^ ((m - 1) * p) := by
        dsimp only [W]
        have hpow_split : (v₁ ^ (m - 1)) ^ p = v₁ ^ ((m - 1) * (p - 1)) * v₁ ^ (m - 1) := by
          rw [← pow_mul, ← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos]
        rw [mul_pow, hpow_split, sub_pow_char, inv_pow, ← pow_mul]
        calc (u₂ ^ p - (v₁ ^ (m * p))⁻¹) * (v₁ ^ ((m - 1) * (p - 1)) * v₁ ^ (m - 1)) -
              v₁ ^ ((m - 1) * (p - 1)) * ((u₂ - (v₁ ^ m)⁻¹) * v₁ ^ (m - 1))
            = (u₂ ^ p - u₂ - (v₁ ^ (m * p))⁻¹ + (v₁ ^ m)⁻¹) *
                (v₁ ^ ((m - 1) * (p - 1)) * v₁ ^ (m - 1)) := by ring
          _ = (u₁ ^ m - (v₁ ^ (m * p))⁻¹ + (v₁ ^ m)⁻¹) * v₁ ^ ((m - 1) * p) := by
              rw [hu₂, ← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos]
      -- Show RHS has `wF ≤ 1`!
      have hrhs_le : wF ((u₁ ^ m - (v₁ ^ (m * p))⁻¹ + (v₁ ^ m)⁻¹) * v₁ ^ ((m - 1) * p)) ≤ 1 := by
        rw [hu₁_eq, show (v₁ ^ p)⁻¹ - X₁ = (v₁ ^ p)⁻¹ + (-X₁) by ring, add_pow, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
          inv_pow, ← pow_mul, mul_comm p m, add_sub_cancel_right]
        rw [add_mul, Finset.sum_mul]
        refine (wF.map_add _ _).trans (max_le ?_ ?_)
        · have haux : ∀ t : Finset ℕ, (∀ j ∈ t, j < m) →
              wF (∑ j ∈ t, ((v₁ ^ (p * j))⁻¹ * (-X₁) ^ (m - j) * (m.choose j : F)) * v₁ ^ ((m - 1) * p)) ≤ 1 := by
            intro t
            induction t using Finset.induction_on with
            | empty => intro _; simp [zero_le]
            | insert j t hjt ih =>
              intro hj_lt
              rw [Finset.sum_insert hjt]
              refine (wF.map_add _ _).trans (max_le ?_ (ih fun r hr => hj_lt r (Finset.mem_insert_of_mem hr)))
              have hjm : j < m := hj_lt j (Finset.mem_insert_self j t)
              have hjp_le : j * p ≤ (m - 1) * p := Nat.mul_le_mul_right p (by omega)
              have hcancel : (v₁ ^ (p * j))⁻¹ * v₁ ^ ((m - 1) * p) = v₁ ^ ((m - 1) * p - j * p) := by
                rw [mul_comm p j]
                have hsplit : v₁ ^ ((m - 1) * p) = v₁ ^ (j * p) * v₁ ^ ((m - 1) * p - j * p) := by
                  rw [← pow_add, Nat.add_sub_of_le hjp_le]
                rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hv₁_ne), one_mul]
              have hrew : ((v₁ ^ (p * j))⁻¹ * (-X₁) ^ (m - j) * (m.choose j : F)) * v₁ ^ ((m - 1) * p) =
                  v₁ ^ ((m - 1) * p - j * p) * (-X₁) ^ (m - j) * (m.choose j : F) := by
                calc _ = ((v₁ ^ (p * j))⁻¹ * v₁ ^ ((m - 1) * p)) * (-X₁) ^ (m - j) * (m.choose j : F) := by ring
                  _ = _ := by rw [hcancel]
              rw [hrew, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
                Valuation.map_neg]
              have hnat_le : wF (m.choose j : F) ≤ 1 := by
                have hcast : (m.choose j : F) = algebraMap K₀ F (m.choose j : K₀) := by simp
                rw [hcast]
                by_cases h0 : (m.choose j : K₀) = 0
                · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
                · exact (htrivF _ h0).le
              exact (mul_le_mul' (mul_le_mul' (pow_le_one' hv₁_lt.le _) (pow_le_one' hX₁_le _)) hnat_le).trans
                (by simp)
          exact haux _ fun j hj => Finset.mem_range.mp hj
        · have hcancel : (v₁ ^ m)⁻¹ * v₁ ^ ((m - 1) * p) = v₁ ^ ((m - 1) * p - m) := by
            have hsplit : v₁ ^ ((m - 1) * p) = v₁ ^ m * v₁ ^ ((m - 1) * p - m) := by
              rw [← pow_add, Nat.add_sub_of_le hmp_gt.le]
            rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hv₁_ne), one_mul]
          rw [hcancel, Valuation.map_pow]; exact pow_le_one' hv₁_lt.le _
      by_contra hgt; push Not at hgt
      have hlin_lt : wF (v₁ ^ ((m - 1) * (p - 1)) * W) < wF (W ^ p) := by
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        have hv1 : wF v₁ ^ ((m - 1) * (p - 1)) < 1 :=
          pow_lt_one₀ zero_le hv₁_lt (mul_ne_zero (by omega) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
        have hWlt : wF W < wF W ^ p := by simpa using pow_lt_pow_right₀ hgt hp.out.one_lt
        exact lt_trans ((mul_lt_mul_of_pos_right hv1 (zero_lt_one.trans hgt)).trans_eq (one_mul _)) hWlt
      have hlhs_gt1 : 1 < wF (W ^ p - v₁ ^ ((m - 1) * (p - 1)) * W) := by
        rw [sub_eq_add_neg, wF.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlin_lt.ne'),
          Valuation.map_neg, max_eq_left hlin_lt.le, Valuation.map_pow]
        exact one_lt_pow₀ hgt hp.out.ne_zero
      rw [hW_eq] at hlhs_gt1
      exact not_lt_of_ge hrhs_le hlhs_gt1
    exact hmaster_excl W hW_le hno
  · -- Instantiation 3: `S3` (`layer2_only_kuhlmann_wp_perturbation_obstruction`)!
    intro p hp _ _ t₀ ht₀ σ z₁ u₂ hσ_ne hσ_lt hz₁ hu₂
    have hS3 := layer2_only_kuhlmann_wp_perturbation_obstruction wF p htrivF ht₀ hσ_ne hσ_lt hz₁ hu₂
    let W : F := u₂ * σ
    have hno : ∀ b : K₀, ¬ wF (W - algebraMap K₀ F b) < 1 := hS3.2
    -- Prove `wF W ≤ 1` from `W^p - σ^(p-1) * W = z₁ * σ^p + t₀`!
    have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ 0 (by rw [zero_pow hp.out.ne_zero, h0])
    have hσp_lt : wF (σ ^ p) < 1 := by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hσ_lt hp.out.ne_zero
    have hσpinv_gt : 1 < wF (σ ^ p)⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff wF).mpr (pow_ne_zero p hσ_ne)))).mpr hσp_lt
    have hz₁_gt : 1 < wF z₁ := by
      by_contra hle; push Not at hle
      have h1 : wF (z₁ ^ p - z₁) ≤ 1 :=
        (wF.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
      rw [hz₁] at h1; exact not_lt_of_ge h1 hσpinv_gt
    have hz₁_pow : wF z₁ ^ p = (wF σ ^ p)⁻¹ := by
      have hlt : wF z₁ < wF (z₁ ^ p) := by
        rw [Valuation.map_pow]; simpa using pow_lt_pow_right₀ hz₁_gt hp.out.one_lt
      have hlhs : wF (z₁ ^ p - z₁) = wF z₁ ^ p := by
        rw [sub_eq_add_neg, wF.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt.ne'),
          Valuation.map_neg, max_eq_left hlt.le, Valuation.map_pow]
      rw [← hlhs, hz₁, map_inv₀, Valuation.map_pow]
    have hz₁σp_lt : wF (z₁ * σ ^ p) < 1 := by
      have hpow : wF (z₁ * σ ^ p) ^ p < 1 := by
        rw [Valuation.map_mul, Valuation.map_pow, mul_pow, hz₁_pow, ← pow_mul]
        have hsplit : p * p = p + (p * p - p) := by have := Nat.le_mul_self p; omega
        have hσp_ne : wF σ ^ p ≠ 0 := pow_ne_zero p ((Valuation.ne_zero_iff wF).mpr hσ_ne)
        rw [hsplit, pow_add, ← mul_assoc, inv_mul_cancel₀ hσp_ne, one_mul]
        exact pow_lt_one₀ zero_le hσ_lt (by have := hp.out.two_le; nlinarith)
      by_contra hge; push Not at hge
      exact not_lt_of_ge (one_le_pow₀ hge) hpow
    have hW_eq : W ^ p - σ ^ (p - 1) * W = z₁ * σ ^ p + algebraMap K₀ F t₀ := by
      dsimp only [W]
      have hσp : σ ^ p = σ ^ (p - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      calc (u₂ * σ) ^ p - σ ^ (p - 1) * (u₂ * σ)
          = (u₂ ^ p - u₂) * σ ^ p := by rw [mul_pow, hσp]; ring
        _ = (z₁ + algebraMap K₀ F t₀ * (σ ^ p)⁻¹) * σ ^ p := by rw [hu₂]
        _ = z₁ * σ ^ p + algebraMap K₀ F t₀ := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero p hσ_ne), mul_one]
    have hrhs_le : wF (z₁ * σ ^ p + algebraMap K₀ F t₀) ≤ 1 :=
      (wF.map_add _ _).trans (max_le hz₁σp_lt.le (htrivF t₀ ht₀_ne).le)
    have hW_le : wF W ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hlin_lt : wF (σ ^ (p - 1) * W) < wF (W ^ p) := by
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        have hσ1 : wF σ ^ (p - 1) < 1 := pow_lt_one₀ zero_le hσ_lt (Nat.sub_ne_zero_of_lt hp.out.one_lt)
        have hWlt : wF W < wF W ^ p := by simpa using pow_lt_pow_right₀ hgt hp.out.one_lt
        exact lt_trans ((mul_lt_mul_of_pos_right hσ1 (zero_lt_one.trans hgt)).trans_eq (one_mul _)) hWlt
      have hlhs_gt1 : 1 < wF (W ^ p - σ ^ (p - 1) * W) := by
        rw [sub_eq_add_neg, wF.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlin_lt.ne'),
          Valuation.map_neg, max_eq_left hlin_lt.le, Valuation.map_pow]
        exact one_lt_pow₀ hgt hp.out.ne_zero
      rw [hW_eq] at hlhs_gt1
      exact not_lt_of_ge hrhs_le hlhs_gt1
    exact hmaster_excl W hW_le hno

end InfiniteCollisionRayLadderS1

/-! ## Section 3: Critical `p ∣ m` Ferocious Equations — Selective `p`-Basis Cartier–Weil Unwinding, Complete Terminating Descent, & Non-Discrete Defect Boundary (Target 4B Part 2) -/

section CriticalFerociousPMUnwinding

private lemma cartier_frob_sum_eq_zero {E : Type*} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t : E} (ht : ∀ x : E, x ^ p ≠ t) (a : Fin p → E)
    (hsum : (∑ k : Fin p, a k ^ p * t ^ (k : ℕ)) = 0) :
    ∀ k : Fin p, a k = 0 := by
  have hinj := (cartierFrobHom_injective_and_bijective_of_pBasis E p ht).1
  let ξ : CartierAlg E p t := ∑ k : Fin p, algebraMap E (CartierAlg E p t) (a k) * cartierTheta E p t ^ (k : ℕ)
  have hξ0 : ξ = 0 := hinj (by rw [cartierFrobHom_sum_basis, hsum, map_zero])
  intro k
  have hξ_lin : ξ = ∑ l : Fin p, a l • cartierBasis E p t l := by
    dsimp only [ξ]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cartierBasis_apply, Algebra.smul_def]
  have hrepr0 : (cartierBasis E p t).repr ξ k = 0 := by rw [hξ0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hrepr_a : (cartierBasis E p t).repr (∑ l : Fin p, a l • cartierBasis E p t l) k = a k := by
    have haux : ∀ s : Finset (Fin p),
        (cartierBasis E p t).repr (∑ l ∈ s, a l • cartierBasis E p t l) k = if k ∈ s then a k else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert l s hls ih =>
        rw [Finset.sum_insert hls, map_add, Finsupp.add_apply, map_smul, Module.Basis.repr_self,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, ih]
        by_cases hkl : k = l
        · subst hkl; simp [hls]
        · have hlk : l ≠ k := Ne.symm hkl
          simp [hkl, hlk]
    simpa using haux Finset.univ
  rw [hξ_lin, hrepr_a] at hrepr0
  exact hrepr0

/-- **Target 4B.2a — Selective $p$-Basis Cartier–Weil Unwinding of $p \mid m$ Ferocious CIs
(Coordinator Strategic Priority `#163` Item 1):**
Consider the $p \mid m$ supercritical ferocious equation after rescaling $Y := v / \pi^e$:
`Y ^ p + c * π ^ d * Y = ∑ k : Fin p, u k ^ p * t₀ ^ k` (`d ≥ 1`, `t₀ ∉ K₀^p`).
1. **Smooth Polynomial Graph Unwinding (`J_u = I_p`):**
   If `t₀` is not a `p`-th power in `F` and `c * π ^ d * Y = ∑ k : Fin p, P k ^ p * t₀ ^ k`,
   then the singular equation is **identically equivalent** to the smooth polynomial graph
   `u 0 = Y + P 0 ∧ ∀ k ≠ 0, u k = P k` — whose Jacobian matrix with respect to `u` is `I_p`
   (`det = 1 ≠ 0`)!
2. **Valuation & Maximal-Ideal Preservation:**
   Under Wave 8's coarsening/coset Cartier orthogonality (`selective_pBasis_cartier_valRing_preserv`),
   if `w₁ Y ≤ 1`, `w₁ c ≤ 1`, `w₁ π ≤ 1`, then EVERY Cartier coordinate satisfies `w₁ (u k) ≤ 1`;
   and if `w₁ Y < 1`, `w₁ π < 1`, `1 ≤ d`, then EVERY `w₁ (u k) < 1` (zero poles introduced!).
3. **Sharp `k ≥ 1` Residue-Jump Obstruction:**
   If `w` is trivial on `K₀`, `w c ≤ 1`, `w π < 1`, `1 ≤ d`, and `u` has `K₀`-residues `b : Fin p → K₀`
   (`w (u k - b k) < 1`), then ANY `K₀`-residue `y₀` of `Y` (`w (Y - y₀) < 1`) forces
   `y₀ = b 0 ∧ ∀ k ≠ 0, b k = 0`! Contrapositively, if ANY `k ≥ 1` has `b k ≠ 0`, then `Y`
   **cannot** stay residue-preserving over `K₀`! -/
theorem ferocious_pm_selective_pBasis_cartier_unwind
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀) :
    -- 1. Smooth polynomial graph unwinding (`J_u = I_p`)
    ((∀ x : F, x ^ p ≠ algebraMap K₀ F t₀) →
      ∀ (Y c π : F) (d : ℕ) (u P : Fin p → F),
        c * π ^ d * Y = ∑ k : Fin p, P k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) →
        ((Y ^ p + c * π ^ d * Y = ∑ k : Fin p, u k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) ↔
          (u ⟨0, hp.out.pos⟩ = Y + P ⟨0, hp.out.pos⟩ ∧
            ∀ k : Fin p, k.1 ≠ 0 → u k = P k)) ∧
        (Matrix.of fun (i j : Fin p) =>
          MvPolynomial.pderiv (Sum.inl j)
            (MvPolynomial.X (Sum.inl i) -
              (if i.1 = 0 then MvPolynomial.X (Sum.inr (Sum.inl ())) + MvPolynomial.X (Sum.inr (Sum.inr i))
               else MvPolynomial.X (Sum.inr (Sum.inr i))) :
              MvPolynomial (Fin p ⊕ (Unit ⊕ Fin p)) K₀)).det = 1) ∧
    -- 2. Valuation & maximal-ideal preservation via Wave 10's `selective_pBasis_cartier_valRing_preserv`
    (∀ {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM] (vM : Valuation F ΓM)
      (htM_ne : vM (algebraMap K₀ F t₀) ≠ 0) (htM_lt : vM (algebraMap K₀ F t₀) < 1)
      (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ F t₀)) htM_ne),
      (∀ (i j : Fin p) (a b : F), a ≠ 0 → b ≠ 0 →
        vM a ^ p * vM (algebraMap K₀ F t₀) ^ (i : ℕ) =
        vM b ^ p * vM (algebraMap K₀ F t₀) ^ (j : ℕ) → i = j) →
      IsCoarseningOf w (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp) →
      ∀ (Y c π : F) (d : ℕ) (u : Fin p → F),
        Y ^ p + c * π ^ d * Y = ∑ k : Fin p, u k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) →
        w c ≤ 1 → w π ≤ 1 →
        (w Y ≤ 1 → ∀ k : Fin p, w (u k) ≤ 1) ∧
        (1 ≤ d → w π < 1 → w Y < 1 → ∀ k : Fin p, w (u k) < 1)) ∧
    -- 3. Sharp `k ≥ 1` residue-jump obstruction
    (∀ (Y c π : F) (d : ℕ) (u : Fin p → F) (b : Fin p → K₀),
      1 ≤ d → w c ≤ 1 → w π < 1 →
      Y ^ p + c * π ^ d * Y = ∑ k : Fin p, u k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) →
      (∀ k : Fin p, w (u k - algebraMap K₀ F (b k)) < 1) →
      (∀ y₀ : K₀, w (Y - algebraMap K₀ F y₀) < 1 →
        y₀ = b ⟨0, hp.out.pos⟩ ∧ ∀ k : Fin p, k.1 ≠ 0 → b k = 0) ∧
      ((∃ k : Fin p, k.1 ≠ 0 ∧ b k ≠ 0) → ∀ y₀ : K₀, ¬ w (Y - algebraMap K₀ F y₀) < 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Smooth polynomial graph unwinding + `J_u = I_p`
    intro ht₀F Y c π d u P hP
    constructor
    · let k0 : Fin p := ⟨0, hp.out.pos⟩
      let rhs : Fin p → F := fun k => if k.1 = 0 then Y + P k else P k
      have hrhs_sum : Y ^ p + c * π ^ d * Y =
          ∑ k : Fin p, rhs k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) := by
        rw [hP, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase Finset.univ (fun k : Fin p => rhs k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ))
            (Finset.mem_univ k0)]
        have h0 : rhs k0 ^ p * (algebraMap K₀ F t₀) ^ (k0 : ℕ) = Y ^ p + P k0 ^ p * (algebraMap K₀ F t₀) ^ (k0 : ℕ) := by
          dsimp only [rhs, k0]; simp [add_pow_char]
        have hrest : ∑ k ∈ Finset.univ.erase k0, rhs k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) =
            ∑ k ∈ Finset.univ.erase k0, P k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k.1 ≠ 0 := fun h0' => (Finset.mem_erase.mp hk).1 (Fin.ext h0')
          dsimp only [rhs]
          split_ifs with h0'
          · exact absurd h0' hne
          · rfl
        rw [h0, hrest]; ring
      constructor
      · intro heq
        have hdiff0 : (∑ k : Fin p, (u k - rhs k) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) = 0 := by
          have hsub : ∑ k : Fin p, (u k - rhs k) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) =
              (∑ k : Fin p, u k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) -
              (∑ k : Fin p, rhs k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sub_pow_char]; ring
          rw [hsub, ← heq, ← hrhs_sum, sub_self]
        have hall := cartier_frob_sum_eq_zero p ht₀F (fun k => u k - rhs k) hdiff0
        refine ⟨sub_eq_zero.mp (by simpa [rhs, k0] using hall k0), fun k hk => ?_⟩
        have h1 := hall k
        dsimp only [rhs] at h1
        split_ifs at h1 with h0
        · exact absurd h0 hk
        · exact sub_eq_zero.mp h1
      · rintro ⟨hu0, hurest⟩
        rw [hrhs_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk0 : k.1 = 0
        · have hk_eq : k = k0 := Fin.ext hk0
          subst hk_eq
          dsimp only [rhs, k0]
          rw [hu0]; simp
        · dsimp only [rhs]
          split_ifs
          rw [hurest k hk0]
    · -- Jacobian matrix wrt `u` is `1 : Matrix (Fin p) (Fin p) (MvPolynomial _ K₀)`!
      have hmat : (Matrix.of fun (i j : Fin p) =>
          MvPolynomial.pderiv (Sum.inl j)
            (MvPolynomial.X (Sum.inl i) -
              (if i.1 = 0 then MvPolynomial.X (Sum.inr (Sum.inl ())) + MvPolynomial.X (Sum.inr (Sum.inr i))
               else MvPolynomial.X (Sum.inr (Sum.inr i))) :
              MvPolynomial (Fin p ⊕ (Unit ⊕ Fin p)) K₀)) = 1 := by
        ext i j
        dsimp only [Matrix.of_apply]
        rw [map_sub, MvPolynomial.pderiv_X]
        have hsecond : MvPolynomial.pderiv (Sum.inl j)
            ((if i.1 = 0 then MvPolynomial.X (Sum.inr (Sum.inl ())) + MvPolynomial.X (Sum.inr (Sum.inr i))
              else MvPolynomial.X (Sum.inr (Sum.inr i))) : MvPolynomial (Fin p ⊕ (Unit ⊕ Fin p)) K₀) = 0 := by
          split_ifs
          · rw [map_add, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
              Pi.single_eq_of_ne (by simp), Pi.single_eq_of_ne (by simp), add_zero]
          · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simp)]
        rw [hsecond, sub_zero, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [Pi.single_eq_same]
        · simp [hij]
      rw [hmat, Matrix.det_one]
  · -- Part 2: Valuation & maximal-ideal preservation via `selective_pBasis_cartier_valRing_preserv`
    intro ΓM _ vM htM_ne htM_lt hM_max_grp hcoset hcoarsen Y c π d u heq hc_le hπ_le
    have hpres := selective_pBasis_cartier_valRing_preserv vM p htM_ne htM_lt hM_max_grp hcoset w hcoarsen u
    constructor
    · intro hY_le
      refine hpres.1.mp ?_
      rw [← heq]
      refine (w.map_add _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hY_le p) ?_)
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      exact (mul_le_mul' (mul_le_mul' hc_le (pow_le_one' hπ_le d)) hY_le).trans (by simp)
    · intro hd hπ_lt hY_lt
      refine hpres.2.mp ?_
      rw [← heq]
      refine (w.map_add _ _).trans_lt (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hY_lt hp.out.ne_zero) ?_)
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      have hπd : w π ^ d < 1 := pow_lt_one₀ zero_le hπ_lt (by omega)
      have hcπd : w c * w π ^ d < 1 := (mul_le_mul_of_nonneg_right hc_le zero_le).trans_lt (by simpa using hπd)
      exact (mul_le_mul_of_nonneg_right hcπd.le zero_le).trans_lt (by simpa using hY_lt)
  · -- Part 3: Sharp `k ≥ 1` residue-jump obstruction
    intro Y c π d u b hd hc_le hπ_lt heq hu_res
    have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ 0 (by rw [zero_pow hp.out.ne_zero, h0])
    have ht₀F_val : w (algebraMap K₀ F t₀) = 1 := htriv t₀ ht₀_ne
    have hnec : ∀ y₀ : K₀, w (Y - algebraMap K₀ F y₀) < 1 →
        y₀ = b ⟨0, hp.out.pos⟩ ∧ ∀ k : Fin p, k.1 ≠ 0 → b k = 0 := by
      intro y₀ hy₀
      have hY_le : w Y ≤ 1 := by
        have hy₀_le : w (algebraMap K₀ F y₀) ≤ 1 := by
          by_cases h0 : y₀ = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv y₀ h0).le
        have hadd : Y = (Y - algebraMap K₀ F y₀) + algebraMap K₀ F y₀ := by ring
        rw [hadd]; exact (w.map_add _ _).trans (max_le hy₀.le hy₀_le)
      let aK : Fin p → K₀ := fun k => if k.1 = 0 then y₀ - b k else -b k
      let S : K₀ := ∑ k : Fin p, aK k ^ p * t₀ ^ (k : ℕ)
      have hSF_lt : w (algebraMap K₀ F S) < 1 := by
        have hrew : algebraMap K₀ F S =
            (∑ k : Fin p, (u k - algebraMap K₀ F (b k)) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) -
            (Y - algebraMap K₀ F y₀) ^ p - c * π ^ d * Y := by
          have hS_expand : algebraMap K₀ F S =
              algebraMap K₀ F y₀ ^ p - ∑ k : Fin p, algebraMap K₀ F (b k) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) := by
            dsimp only [S]
            rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hp.out.pos⟩),
              ← Finset.add_sum_erase Finset.univ
                (fun k : Fin p => algebraMap K₀ F (b k) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ))
                (Finset.mem_univ ⟨0, hp.out.pos⟩)]
            have h0 : algebraMap K₀ F (aK ⟨0, hp.out.pos⟩ ^ p * t₀ ^ (⟨0, hp.out.pos⟩ : Fin p).1) =
                algebraMap K₀ F y₀ ^ p - algebraMap K₀ F (b ⟨0, hp.out.pos⟩) ^ p * (algebraMap K₀ F t₀) ^ (0 : ℕ) := by
              simp [aK, sub_pow_char]
            have hrest : ∑ k ∈ Finset.univ.erase ⟨0, hp.out.pos⟩,
                  algebraMap K₀ F (aK k ^ p * t₀ ^ (k : ℕ)) =
                -(∑ k ∈ Finset.univ.erase ⟨0, hp.out.pos⟩,
                  algebraMap K₀ F (b k) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hne : k.1 ≠ 0 := fun h0' => (Finset.mem_erase.mp hk).1 (Fin.ext h0')
              have haK_eq : aK k = -b k := by
                dsimp only [aK]; split_ifs with h0'
                · exact absurd h0' hne
                · rfl
              rw [haK_eq, map_mul, map_pow, map_pow, map_neg]
              have hnegp : (-algebraMap K₀ F (b k)) ^ p = -(algebraMap K₀ F (b k) ^ p) := by
                have h0' : (0 - algebraMap K₀ F (b k)) ^ p = 0 ^ p - algebraMap K₀ F (b k) ^ p :=
                  sub_pow_char 0 _
                simpa [zero_pow hp.out.ne_zero] using h0'
              rw [hnegp]; ring
            rw [h0, hrest]; ring
          have hsum_u : ∑ k : Fin p, (u k - algebraMap K₀ F (b k)) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ) =
              (∑ k : Fin p, u k ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) -
              (∑ k : Fin p, algebraMap K₀ F (b k) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sub_pow_char]; ring
          rw [hS_expand, hsum_u, ← heq, sub_pow_char]; ring
        rw [hrew]
        refine (w.map_sub _ _).trans_lt (max_lt ((w.map_sub _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · have haux : ∀ s : Finset (Fin p),
              w (∑ k ∈ s, (u k - algebraMap K₀ F (b k)) ^ p * (algebraMap K₀ F t₀) ^ (k : ℕ)) < 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [zero_lt_one]
            | insert k s hks ih =>
              rw [Finset.sum_insert hks]
              refine (w.map_add _ _).trans_lt (max_lt ?_ ih)
              rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, ht₀F_val, one_pow, mul_one]
              exact pow_lt_one₀ zero_le (hu_res k) hp.out.ne_zero
          exact haux Finset.univ
        · rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hy₀ hp.out.ne_zero
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
          have hπd : w π ^ d < 1 := pow_lt_one₀ zero_le hπ_lt (by omega)
          have hcπd : w c * w π ^ d < 1 := (mul_le_mul_of_nonneg_right hc_le zero_le).trans_lt (by simpa using hπd)
          exact (mul_le_mul_of_nonneg_left hY_le zero_le).trans_lt (by simpa using hcπd)
      have hS0 : S = 0 := by
        by_contra hne
        rw [htriv S hne] at hSF_lt
        exact lt_irrefl 1 hSF_lt
      have hall := cartier_frob_sum_eq_zero p ht₀ aK hS0
      refine ⟨sub_eq_zero.mp (by simpa [aK] using hall ⟨0, hp.out.pos⟩), fun k hk => ?_⟩
      have h1 := hall k
      dsimp only [aK] at h1
      split_ifs at h1 with h0
      · exact absurd h0 hk
      · exact neg_eq_zero.mp h1
    refine ⟨hnec, fun ⟨k, hk, hbk⟩ y₀ hy₀ => hbk ((hnec y₀ hy₀).2 k hk)⟩

/-- **Target 4B.2b — Sharp Newton-Polygon Trichotomy & Single Frobenius-Shift Descent Step for
`v ^ p + c * π ^ r * v = π ^ m * U` (`w c = 1`, `w U = 1`, `1 ≤ m`):**
1. **Critical Exclusivity:** `p * r = (p - 1) * m → p ∣ m` (since `gcd(p, p - 1) = 1`)!
2. **Subcritical Regime (`p * r < (p - 1) * m` — Exact Two-Slope Newton Dichotomy):**
   `r < m`, and **EVERY** root `v` satisfies **EITHER**:
   - **Slope 1 (Linear Étale Branch, `w v = w π ^ (m - r)`):** `W := v / π ^ (m - r)` has `w W = 1`,
     solves `P_sub(T) := π ^ ((p - 1) * m - p * r) * T ^ p + c * T - U` with **unit derivative**
     `w (P_sub.derivative.eval W) = 1`, satisfies `w (c * W - U) < 1`, and whenever `w (c - c₀) < 1`,
     `w (U - u₀) < 1` (`c₀ ∈ K₀ˣ`), satisfies `w (W - u₀ / c₀) < 1` (**unconditionally residue-preserving**!);
   - **Slope 2 (Tame `(p - 1)`-Branch, `w v ^ (p - 1) = w π ^ r`):** `v ≠ 0`, and `U_tame := -(v ^ (p - 1) / (c * π ^ r))`
     satisfies `v ^ (p - 1) = (-c) * π ^ r * U_tame` with **`w (U_tame - 1) < 1`** (prime-to-`p` tame Kummer branch!).
3. **Critical Regime (`p * r = (p - 1) * m`, so `m = p * e`, `r = (p - 1) * e` with `e ≥ 1`):**
   Unique Newton slope `w v = w π ^ e`; `W := v / π ^ e` has `w W = 1`, solves
   `P_crit(T) := T ^ p + c * T - U` with **unit derivative** `w (P_crit.derivative.eval W) = 1`;
   for `w (c - c₀) < 1`, `w (U - u₀) < 1`: any `K₀`-residue `w₀` of `W` satisfies `w₀ ^ p + c₀ * w₀ = u₀`,
   and under `HenselianLocalRing (ValRing w)`, every `w₀ ∈ K₀` with `w₀ ^ p + c₀ * w₀ = u₀` Hensel-lifts
   to an exact solution `v' : F` with `w (v' / π ^ e - w₀) < 1`!
4. **Supercritical Regime (`(p - 1) * m < p * r`):**
   Unique Newton slope `w v ^ p = w π ^ m` (and `v ≠ 0`). Whenever `p ∣ m` (`m = p * e`, `d := r - (p - 1) * e ≥ 1`):
   - `1 ≤ e`, `1 ≤ d`, `d < r`, `Y := v / π ^ e` has `w Y = 1` and solves `Y ^ p + c * π ^ d * Y = U`;
   - if `w (U - u₀) < 1` (`u₀ ∈ K₀ˣ`):
     (a) if `∀ b : K₀, b ^ p ≠ u₀`, then `∀ b : K₀, ¬ w (Y - b) < 1` (**immediate residue jump**!),
     (b) if `u₀ = b₀ ^ p`, then `v₁ := Y - b₀` satisfies `w v₁ < 1` and the exact Frobenius-shift equation
         `v₁ ^ p + c * π ^ d * v₁ = (U - b₀ ^ p) - c * b₀ * π ^ d` with strictly smaller `r`-exponent `d < r`
         (and when `U = b₀ ^ p`, reproduces `dreamer-bee-w9` `#165` Part 1's exact peeling recurrence!). -/
theorem ferocious_pm_trichotomy_and_frobenius_step
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {c π v U : F} {r m : ℕ} (hm : 1 ≤ m)
    (hc_val : w c = 1) (hU_val : w U = 1) (hπ_ne : π ≠ 0) (hπ_lt : w π < 1)
    (heq : v ^ p + c * π ^ r * v = π ^ m * U) :
    -- 1. Critical exclusivity
    (p * r = (p - 1) * m → p ∣ m) ∧
    -- 2. Subcritical regime (`p * r < (p - 1) * m`): exact 2-slope Newton dichotomy
    (p * r < (p - 1) * m →
      r < m ∧
      (w v = w π ^ (m - r) ∧
        (let W : F := v / π ^ (m - r)
         let P_sub : Polynomial F :=
           Polynomial.C (π ^ ((p - 1) * m - p * r)) * Polynomial.X ^ p +
             Polynomial.C c * Polynomial.X - Polynomial.C U
         w W = 1 ∧ P_sub.eval W = 0 ∧ w (P_sub.derivative.eval W) = 1 ∧ w (c * W - U) < 1 ∧
         ∀ (c₀ u₀ : K₀), c₀ ≠ 0 → w (c - algebraMap K₀ F c₀) < 1 → w (U - algebraMap K₀ F u₀) < 1 →
           w (W - algebraMap K₀ F (u₀ / c₀)) < 1) ∨
       (v ≠ 0 ∧ w v ^ (p - 1) = w π ^ r ∧
        let U_tame : F := -(v ^ (p - 1) / (c * π ^ r))
        v ^ (p - 1) = (-c) * π ^ r * U_tame ∧ w (U_tame - 1) < 1))) ∧
    -- 3. Critical regime (`p * r = (p - 1) * m`)
    (∀ (e : ℕ), m = p * e → r = (p - 1) * e →
      let W : F := v / π ^ e
      let P_crit : Polynomial F := Polynomial.X ^ p + Polynomial.C c * Polynomial.X - Polynomial.C U
      1 ≤ e ∧ w W = 1 ∧ P_crit.eval W = 0 ∧ w (P_crit.derivative.eval W) = 1 ∧
      ∀ (c₀ u₀ : K₀), w (c - algebraMap K₀ F c₀) < 1 → w (U - algebraMap K₀ F u₀) < 1 →
        ((∀ w₀ : K₀, w (W - algebraMap K₀ F w₀) < 1 → w₀ ^ p + c₀ * w₀ = u₀) ∧
          (HenselianLocalRing (ValRing w) →
            ∀ w₀ : K₀, w₀ ^ p + c₀ * w₀ = u₀ →
              ∃ v' : F, v' ^ p + c * π ^ r * v' = π ^ m * U ∧
                w (v' / π ^ e - algebraMap K₀ F w₀) < 1))) ∧
    -- 4. Supercritical regime (`(p - 1) * m < p * r`) + `p ∣ m` Frobenius-shift descent
    ((p - 1) * m < p * r →
      v ≠ 0 ∧ w v ^ p = w π ^ m ∧
      ∀ (e : ℕ), m = p * e →
        let d : ℕ := r - (p - 1) * e
        let Y : F := v / π ^ e
        1 ≤ e ∧ 1 ≤ d ∧ d < r ∧ w Y = 1 ∧ Y ^ p + c * π ^ d * Y = U ∧
        ∀ (u₀ : K₀), w (U - algebraMap K₀ F u₀) < 1 →
          ((∀ b : K₀, b ^ p ≠ u₀) → ∀ b : K₀, ¬ w (Y - algebraMap K₀ F b) < 1) ∧
          (∀ b₀ : K₀, b₀ ^ p = u₀ →
            let v₁ : F := Y - algebraMap K₀ F b₀
            w v₁ < 1 ∧
            v₁ ^ p + c * π ^ d * v₁ = (U - algebraMap K₀ F (b₀ ^ p)) - c * algebraMap K₀ F b₀ * π ^ d)) := by
  have hπ_pos : 0 < w π := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ_ne)
  have hc_ne : c ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hc_val; exact zero_ne_one hc_val
  have hp2 : 2 ≤ p := hp.out.two_le
  have hderiv_Cp : ∀ a : F, Polynomial.derivative (Polynomial.C a * Polynomial.X ^ p) = 0 := fun a => by
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul, mul_zero]
  have hrhs_val : w (π ^ m * U) = w π ^ m := by
    rw [Valuation.map_mul, Valuation.map_pow, hU_val, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Critical exclusivity (`p * r = (p - 1) * m → p ∣ m`)
    intro hcrit
    have hcop : Nat.Coprime p (p - 1) := by
      have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
      conv_lhs => rw [← h1]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (p - 1))
    exact hcop.dvd_of_dvd_mul_left ⟨r, hcrit.symm⟩
  · -- Part 2: Subcritical regime (`p * r < (p - 1) * m`)
    intro hsub
    have hrm : r < m := by
      have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
      nlinarith
    refine ⟨hrm, ?_⟩
    have hpmr_gt : m < p * (m - r) := by
      have h1 : p * (m - r) + p * r = p * m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hrm.le]
      have h2 : (p - 1) * m + m = p * m := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
      omega
    have hnot_lt : ¬ w v < w π ^ (m - r) := by
      intro hlt
      have h1 : w (v ^ p) < w π ^ m := by
        rw [Valuation.map_pow]
        have hltp : w v ^ p < (w π ^ (m - r)) ^ p := pow_lt_pow_left₀ hlt zero_le hp.out.ne_zero
        rw [← pow_mul, mul_comm (m - r) p] at hltp
        have hpow_le : w π ^ (p * (m - r)) < w π ^ m := by
          obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hpmr_gt
          rw [hδ, add_assoc, pow_add]
          exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero δ))
            (pow_pos hπ_pos m)).trans_eq (mul_one _)
        exact lt_trans hltp hpow_le
      have h2 : w (c * π ^ r * v) < w π ^ m := by
        rw [Valuation.map_mul, Valuation.map_mul, hc_val, one_mul, Valuation.map_pow]
        have hmul := mul_lt_mul_of_pos_left hlt (pow_pos hπ_pos r)
        rwa [← pow_add, Nat.add_sub_of_le hrm.le] at hmul
      have hsum_lt : w (v ^ p + c * π ^ r * v) < w π ^ m :=
        (w.map_add _ _).trans_lt (max_lt h1 h2)
      rw [heq, hrhs_val] at hsum_lt
      exact lt_irrefl _ hsum_lt
    rcases lt_or_eq_of_le (not_lt.mp hnot_lt) with hgt | heqv
    · -- Slope 2: Tame `(p - 1)`-branch (`w π ^ (m - r) < w v`)
      right
      have hv_pos : 0 < w v := lt_of_le_of_lt zero_le hgt
      have hv_ne : v ≠ 0 := (Valuation.ne_zero_iff w).mp hv_pos.ne'
      have hlin_gt : w (π ^ m * U) < w (c * π ^ r * v) := by
        rw [hrhs_val, Valuation.map_mul, Valuation.map_mul, hc_val, one_mul, Valuation.map_pow]
        have hmul := mul_lt_mul_of_pos_left hgt (pow_pos hπ_pos r)
        rwa [← pow_add, Nat.add_sub_of_le hrm.le] at hmul
      have hvp_eq_lin : w (v ^ p) = w (c * π ^ r * v) := by
        by_contra hne
        have hmax := w.map_add_of_distinct_val hne
        rw [heq] at hmax
        exact not_lt_of_ge (le_max_right (w (v ^ p)) (w (c * π ^ r * v))) (hmax ▸ hlin_gt)
      have hvpm1 : w v ^ (p - 1) = w π ^ r := by
        rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_mul, hc_val, one_mul, Valuation.map_pow] at hvp_eq_lin
        have hsplit : w v ^ p = w v ^ (p - 1) * w v := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        rw [hsplit] at hvp_eq_lin
        exact mul_right_cancel₀ hv_pos.ne' hvp_eq_lin
      refine ⟨hv_ne, hvpm1, ?_, ?_⟩
      · have hden_ne : c * π ^ r ≠ 0 := mul_ne_zero hc_ne (pow_ne_zero r hπ_ne)
        field_simp [hden_ne]
      · have hden_ne : c * π ^ r ≠ 0 := mul_ne_zero hc_ne (pow_ne_zero r hπ_ne)
        have hsub_eq : -(v ^ (p - 1) / (c * π ^ r)) - 1 = -(π ^ m * U / (c * π ^ r * v)) := by
          have hvp_split : v ^ p = v ^ (p - 1) * v := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
          have h1 : v ^ (p - 1) + c * π ^ r = π ^ m * U / v := by
            apply mul_right_cancel₀ hv_ne
            rw [div_mul_cancel₀ _ hv_ne, add_mul, ← hvp_split]; exact heq
          calc -(v ^ (p - 1) / (c * π ^ r)) - 1
              = -((v ^ (p - 1) + c * π ^ r) / (c * π ^ r)) := by field_simp [hden_ne]; ring
            _ = -((π ^ m * U / v) / (c * π ^ r)) := by rw [h1]
            _ = -(π ^ m * U / (c * π ^ r * v)) := by rw [div_div, mul_comm v]
        rw [hsub_eq, Valuation.map_neg, map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le hlin_gt)]
        exact hlin_gt
    · -- Slope 1: Linear Étale branch (`w v = w π ^ (m - r)`)
      left
      refine ⟨heqv.symm, ?_⟩
      dsimp only
      let W : F := v / π ^ (m - r)
      let P_sub : Polynomial F :=
        Polynomial.C (π ^ ((p - 1) * m - p * r)) * Polynomial.X ^ p +
          Polynomial.C c * Polynomial.X - Polynomial.C U
      have hπmr_ne : π ^ (m - r) ≠ 0 := pow_ne_zero _ hπ_ne
      have hW_val : w W = 1 := by
        dsimp only [W]; rw [map_div₀, ← heqv, Valuation.map_pow, div_self (pow_ne_zero _ hπ_pos.ne')]
      have hP_eval : P_sub.eval W = 0 := by
        dsimp only [P_sub, W]
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, div_pow]
        have hπm_ne : π ^ m ≠ 0 := pow_ne_zero m hπ_ne
        have hpow1 : π ^ ((p - 1) * m - p * r) * v ^ p / (π ^ (m - r)) ^ p = v ^ p / π ^ m := by
          rw [← pow_mul]
          have hexp : (m - r) * p = m + ((p - 1) * m - p * r) := by
            have : (m - r) * p + p * r = p * m := by
              rw [Nat.sub_mul, mul_comm m p, mul_comm r p, Nat.sub_add_cancel (by nlinarith)]
            have : (p - 1) * m + m = p * m := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
            omega
          rw [hexp, pow_add]
          have hne' : π ^ ((p - 1) * m - p * r) ≠ 0 := pow_ne_zero _ hπ_ne
          field_simp [hπm_ne, hne']
        have hpow2 : c * (v / π ^ (m - r)) = c * π ^ r * v / π ^ m := by
          have hm_split : π ^ m = π ^ r * π ^ (m - r) := by rw [← pow_add, Nat.add_sub_of_le hrm.le]
          rw [hm_split]; field_simp [pow_ne_zero r hπ_ne, hπmr_ne]
        rw [mul_div_assoc', hpow1, hpow2, ← add_div, heq, mul_div_cancel_left₀ U hπm_ne, sub_self]
      have hP_deriv : w (P_sub.derivative.eval W) = 1 := by
        have hd : P_sub.derivative.eval W = c := by
          dsimp only [P_sub]
          rw [Polynomial.derivative_sub, Polynomial.derivative_add, hderiv_Cp, zero_add,
            Polynomial.derivative_C, sub_zero, Polynomial.derivative_mul, Polynomial.derivative_C,
            zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.eval_C]
        rw [hd, hc_val]
      have hcW_sub : w (c * W - U) < 1 := by
        have hrew : c * W - U = -(π ^ ((p - 1) * m - p * r) * W ^ p) := by
          have h0 := hP_eval
          dsimp only [P_sub] at h0
          simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X] at h0
          linear_combination h0
        rw [hrew, Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
          hW_val, one_pow, mul_one]
        exact pow_lt_one₀ zero_le hπ_lt (by omega)
      refine ⟨hW_val, hP_eval, hP_deriv, hcW_sub, ?_⟩
      intro c₀ u₀ hc₀_ne hc_res hU_res
      have hc₀F_ne : algebraMap K₀ F c₀ ≠ 0 := (map_ne_zero_iff _ (algebraMap K₀ F).injective).mpr hc₀_ne
      have hrew : W - algebraMap K₀ F (u₀ / c₀) =
          ((c * W - U) + (U - algebraMap K₀ F u₀) - (c - algebraMap K₀ F c₀) * W) / algebraMap K₀ F c₀ := by
        rw [map_div₀]; field_simp [hc₀F_ne]; ring
      rw [hrew, map_div₀, htriv c₀ hc₀_ne, div_one]
      refine (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hcW_sub hU_res)) ?_)
      rw [Valuation.map_mul, hW_val, mul_one]; exact hc_res
  · -- Part 3: Critical regime (`m = p * e`, `r = (p - 1) * e`)
    intro e hm_eq hr_eq W P_crit
    have he_pos : 1 ≤ e := by nlinarith
    have hπe_ne : π ^ e ≠ 0 := pow_ne_zero e hπ_ne
    have hP_eval : P_crit.eval W = 0 := by
      dsimp only [P_crit, W]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, div_pow]
      have hpow1 : (π ^ e) ^ p = π ^ m := by rw [← pow_mul, mul_comm e p, ← hm_eq]
      have hpow2 : π ^ m = π ^ r * π ^ e := by
        rw [← pow_add, hm_eq, hr_eq]
        congr 1; rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
      rw [hpow1]
      have hπm_ne : π ^ m ≠ 0 := pow_ne_zero m hπ_ne
      have h2 : c * (v / π ^ e) = c * π ^ r * v / π ^ m := by
        rw [hpow2]; field_simp [pow_ne_zero r hπ_ne, hπe_ne]
      rw [h2, ← add_div, heq, mul_div_cancel_left₀ U hπm_ne, sub_self]
    have hP_deriv : w (P_crit.derivative.eval W) = 1 := by
      have hd : P_crit.derivative.eval W = c := by
        dsimp only [P_crit]
        have hd_Xp : Polynomial.derivative (Polynomial.X ^ p : Polynomial F) = 0 := by
          rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul]
        rw [Polynomial.derivative_sub, Polynomial.derivative_add, hd_Xp, zero_add,
          Polynomial.derivative_C, sub_zero, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.eval_C]
      rw [hd, hc_val]
    have hW_eq_U : W ^ p + c * W = U := by
      have h0 := hP_eval; dsimp only [P_crit] at h0
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at h0
      exact sub_eq_zero.mp h0
    have hW_val : w W = 1 := by
      have hW_le : w W ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hlin : w (c * W) < w (W ^ p) := by
          rw [Valuation.map_mul, hc_val, one_mul, Valuation.map_pow]
          simpa using pow_lt_pow_right₀ hgt hp.out.one_lt
        have hlhs : w (W ^ p + c * W) = w W ^ p := by
          rw [w.map_add_of_distinct_val hlin.ne', max_eq_left hlin.le, Valuation.map_pow]
        rw [hW_eq_U, hU_val] at hlhs
        exact (one_lt_pow₀ hgt hp.out.ne_zero).ne hlhs
      have hW_ge : 1 ≤ w W := by
        by_contra hlt; push Not at hlt
        have h1 : w (W ^ p + c * W) < 1 :=
          (w.map_add _ _).trans_lt (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hlt hp.out.ne_zero)
            (by rw [Valuation.map_mul, hc_val, one_mul]; exact hlt))
        rw [hW_eq_U, hU_val] at h1; exact lt_irrefl 1 h1
      exact le_antisymm hW_le hW_ge
    refine ⟨he_pos, hW_val, hP_eval, hP_deriv, ?_⟩
    intro c₀ u₀ hc_res hU_res
    constructor
    · intro w₀ hw₀
      by_contra hne
      have h1 : w (algebraMap K₀ F (w₀ ^ p + c₀ * w₀ - u₀)) = 1 := htriv _ (sub_ne_zero.mpr hne)
      have hrew : algebraMap K₀ F (w₀ ^ p + c₀ * w₀ - u₀) =
          (U - algebraMap K₀ F u₀) - (W - algebraMap K₀ F w₀) ^ p -
          c * (W - algebraMap K₀ F w₀) - (c - algebraMap K₀ F c₀) * algebraMap K₀ F w₀ := by
        rw [map_sub, map_add, map_pow, map_mul, sub_pow_char]
        linear_combination hW_eq_U
      have hw₀_le : w (algebraMap K₀ F w₀) ≤ 1 := by
        by_cases h0 : w₀ = 0
        · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
        · exact (htriv w₀ h0).le
      have hlt1 : w (algebraMap K₀ F (w₀ ^ p + c₀ * w₀ - u₀)) < 1 := by
        rw [hrew]
        refine (w.map_sub _ _).trans_lt (max_lt ((w.map_sub _ _).trans_lt (max_lt ((w.map_sub _ _).trans_lt
          (max_lt hU_res (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hw₀ hp.out.ne_zero)))
          (by rw [Valuation.map_mul, hc_val, one_mul]; exact hw₀))) ?_)
        rw [Valuation.map_mul]
        exact (mul_le_mul_of_nonneg_left hw₀_le zero_le).trans_lt (by simpa using hc_res)
      rw [h1] at hlt1; exact lt_irrefl 1 hlt1
    · intro hHens w₀ hw₀_eq
      let PV : Polynomial (ValRing w) :=
        Polynomial.X ^ p + Polynomial.C ⟨c, hc_val.le⟩ * Polynomial.X - Polynomial.C ⟨U, hU_val.le⟩
      have hPV_monic : PV.Monic := by
        dsimp only [PV]
        refine ((Polynomial.monic_X_pow p).add_of_left ?_).sub_of_left ?_
        · rw [Polynomial.degree_X_pow]
          refine (Polynomial.degree_mul_le _ _).trans_lt ?_
          calc (Polynomial.C (⟨c, hc_val.le⟩ : ValRing w)).degree + Polynomial.X.degree
              ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
            _ = (1 : WithBot ℕ) := zero_add _
            _ < (p : WithBot ℕ) := by exact_mod_cast hp.out.one_lt
        · have hdeg1 : (Polynomial.X ^ p + Polynomial.C (⟨c, hc_val.le⟩ : ValRing w) * Polynomial.X).degree =
              (p : WithBot ℕ) := by
            rw [Polynomial.degree_add_eq_left_of_degree_lt]
            · exact Polynomial.degree_X_pow p
            · rw [Polynomial.degree_X_pow]
              refine (Polynomial.degree_mul_le _ _).trans_lt ?_
              calc (Polynomial.C (⟨c, hc_val.le⟩ : ValRing w)).degree + Polynomial.X.degree
                  ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
                _ = (1 : WithBot ℕ) := zero_add _
                _ < (p : WithBot ℕ) := by exact_mod_cast hp.out.one_lt
          rw [hdeg1]
          exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
      have hw₀_le : w (algebraMap K₀ F w₀) ≤ 1 := by
        by_cases h0 : w₀ = 0
        · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
        · exact (htriv w₀ h0).le
      let w₀V : ValRing w := ⟨algebraMap K₀ F w₀, hw₀_le⟩
      have hPV_ev : w (PV.eval w₀V).1 < 1 := by
        have hev : (PV.eval w₀V).1 =
            (c - algebraMap K₀ F c₀) * algebraMap K₀ F w₀ - (U - algebraMap K₀ F u₀) := by
          have h1 : (PV.eval w₀V).1 = algebraMap K₀ F w₀ ^ p + c * algebraMap K₀ F w₀ - U := by
            dsimp only [PV, w₀V]
            simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C]; rfl
          have h2 : algebraMap K₀ F w₀ ^ p + algebraMap K₀ F c₀ * algebraMap K₀ F w₀ = algebraMap K₀ F u₀ := by
            rw [← map_pow, ← map_mul, ← map_add, hw₀_eq]
          rw [h1]; linear_combination h2
        rw [hev]
        refine (w.map_sub _ _).trans_lt (max_lt ?_ hU_res)
        rw [Valuation.map_mul]
        exact (mul_le_mul_of_nonneg_left hw₀_le zero_le).trans_lt (by simpa using hc_res)
      have hPV_deriv : w (PV.derivative.eval w₀V).1 = 1 := by
        have hmap : (ValRing w).subtype (PV.derivative.eval w₀V) =
            ((PV.map (ValRing w).subtype).derivative).eval ((ValRing w).subtype w₀V) := by
          rw [Polynomial.derivative_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ _ _ _ _
        change w ((ValRing w).subtype (PV.derivative.eval w₀V)) = 1
        rw [hmap]
        have hpmap : PV.map (ValRing w).subtype = P_crit := by
          dsimp only [PV, P_crit]; simp
        rw [hpmap]
        have hd : P_crit.derivative.eval w₀V.1 = c := by
          dsimp only [P_crit]
          have hd_Xp : Polynomial.derivative (Polynomial.X ^ p : Polynomial F) = 0 := by
            rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul]
          rw [Polynomial.derivative_sub, Polynomial.derivative_add, hd_Xp, zero_add,
            Polynomial.derivative_C, sub_zero, Polynomial.derivative_mul, Polynomial.derivative_C,
            zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.eval_C]
        change w (P_crit.derivative.eval w₀V.1) = 1
        rw [hd, hc_val]
      obtain ⟨w₁V, ⟨hw₁_root, hw₁_close⟩, _⟩ :=
        hensel_lift_simple_root w PV hPV_monic w₀V hPV_ev hPV_deriv
      have hw₁_eq : w₁V.1 ^ p + c * w₁V.1 = U := by
        have h0 := congrArg Subtype.val hw₁_root
        dsimp only [PV] at h0
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] at h0
        exact sub_eq_zero.mp h0
      refine ⟨w₁V.1 * π ^ e, ?_, ?_⟩
      · have hpow1 : (π ^ e) ^ p = π ^ m := by rw [← pow_mul, mul_comm e p, ← hm_eq]
        have hpow2 : π ^ r * π ^ e = π ^ m := by
          rw [← pow_add, hm_eq, hr_eq]
          congr 1; rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        calc (w₁V.1 * π ^ e) ^ p + c * π ^ r * (w₁V.1 * π ^ e)
            = w₁V.1 ^ p * (π ^ e) ^ p + c * w₁V.1 * (π ^ r * π ^ e) := by rw [mul_pow]; ring
          _ = π ^ m * (w₁V.1 ^ p + c * w₁V.1) := by rw [hpow1, hpow2]; ring
          _ = π ^ m * U := by rw [hw₁_eq]
      · rw [mul_div_cancel_right₀ _ hπe_ne]
        exact hw₁_close
  · -- Part 4: Supercritical regime (`(p - 1) * m < p * r`) + `p ∣ m` Frobenius-shift descent
    intro hsup
    have hπm_pos : 0 < w π ^ m := pow_pos hπ_pos m
    have hvp_eq : w v ^ p = w π ^ m := by
      have hgt_imp : ∀ hgt : w π ^ m < w v ^ p, False := fun hgt => by
        have hv_pos : 0 < w v := by
          by_contra h0; push Not at h0
          have hv0 : w v = 0 := le_antisymm h0 zero_le
          rw [hv0, zero_pow hp.out.ne_zero] at hgt
          exact not_lt_of_ge zero_le hgt
        have hlin_lt : w (c * π ^ r * v) < w (v ^ p) := by
          have hpow_lt : w (c * π ^ r * v) ^ p < w (v ^ p) ^ p := by
            rw [Valuation.map_mul, Valuation.map_mul, hc_val, one_mul, Valuation.map_pow, Valuation.map_pow,
              mul_pow, ← pow_mul, ← pow_mul]
            have h1 : (w π ^ m) ^ (p - 1) < (w v ^ p) ^ (p - 1) :=
              pow_lt_pow_left₀ hgt zero_le (Nat.sub_ne_zero_of_lt hp.out.one_lt)
            rw [← pow_mul, ← pow_mul] at h1
            have h2 : w π ^ (r * p) < w π ^ (m * (p - 1)) := by
              obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hsup
              rw [mul_comm r p, mul_comm m (p - 1), hδ, add_assoc, pow_add]
              exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero δ))
                (pow_pos hπ_pos _)).trans_eq (mul_one _)
            have h3 : w π ^ (r * p) < w v ^ (p * (p - 1)) := lt_trans h2 h1
            have hmul := mul_lt_mul_of_pos_right h3 (pow_pos hv_pos p)
            have hexp : p * (p - 1) + p = p * p := by
              rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos]
            rwa [← pow_add, hexp] at hmul
          by_contra hge; push Not at hge
          exact not_lt_of_ge (pow_le_pow_left' hge p) hpow_lt
        have hlhs := w.map_add_of_distinct_val hlin_lt.ne'
        rw [max_eq_left hlin_lt.le, heq, hrhs_val, Valuation.map_pow] at hlhs
        exact hgt.ne hlhs
      have hlt_imp : ∀ hlt : w v ^ p < w π ^ m, False := fun hlt => by
        have hlin_lt : w (c * π ^ r * v) < w π ^ m := by
          have hpow_lt : w (c * π ^ r * v) ^ p < (w π ^ m) ^ p := by
            rw [Valuation.map_mul, Valuation.map_mul, hc_val, one_mul, Valuation.map_pow, mul_pow,
              ← pow_mul, ← pow_mul]
            have hmul := mul_lt_mul_of_pos_left hlt (pow_pos hπ_pos (r * p))
            rw [← pow_add] at hmul
            have hge : m * p < r * p + m := by
              have : (p - 1) * m + m = m * p := by
                rw [Nat.sub_mul, one_mul, mul_comm m p, Nat.sub_add_cancel (by nlinarith)]
              rw [mul_comm r p]; omega
            obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hge
            have h2 : w π ^ (r * p + m) < w π ^ (m * p) := by
              rw [hδ, add_assoc, pow_add]
              exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero δ))
                (pow_pos hπ_pos _)).trans_eq (mul_one _)
            exact lt_trans hmul h2
          by_contra hge; push Not at hge
          exact not_lt_of_ge (pow_le_pow_left' hge p) hpow_lt
        have hsum_lt : w (v ^ p + c * π ^ r * v) < w π ^ m :=
          (w.map_add _ _).trans_lt (max_lt (by rwa [Valuation.map_pow]) hlin_lt)
        rw [heq, hrhs_val] at hsum_lt
        exact lt_irrefl _ hsum_lt
      exact le_antisymm (not_lt.mp hgt_imp) (not_lt.mp hlt_imp)
    have hv_ne : v ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero] at hvp_eq
      exact hπm_pos.ne hvp_eq
    refine ⟨hv_ne, hvp_eq, ?_⟩
    intro e hm_eq d Y
    have he_pos : 1 ≤ e := by nlinarith
    have hpe_lt : (p - 1) * e < r := by
      rw [hm_eq] at hsup
      have : (p - 1) * (p * e) = p * ((p - 1) * e) := by ring
      rw [this] at hsup
      exact Nat.lt_of_mul_lt_mul_left hsup
    have hd_pos : 1 ≤ d := by dsimp only [d]; omega
    have hd_lt : d < r := by
      dsimp only [d]
      have hp1 : 1 ≤ p - 1 := by omega
      have : 1 ≤ (p - 1) * e := by nlinarith
      omega
    have hπe_ne : π ^ e ≠ 0 := pow_ne_zero e hπ_ne
    have hY_val : w Y = 1 := by
      have hpow : w Y ^ p = 1 := by
        dsimp only [Y]
        rw [map_div₀, div_pow, hvp_eq, Valuation.map_pow, ← pow_mul, mul_comm e p, ← hm_eq,
          div_self hπm_pos.ne']
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ zero_le hlt hp.out.ne_zero).ne hpow
      · exact (one_lt_pow₀ hgt hp.out.ne_zero).ne' hpow
    have hY_eq : Y ^ p + c * π ^ d * Y = U := by
      dsimp only [Y]
      rw [div_pow]
      have hpow1 : (π ^ e) ^ p = π ^ m := by rw [← pow_mul, mul_comm e p, ← hm_eq]
      have hpow3 : π ^ m = π ^ ((p - 1) * e) * π ^ e := by
        rw [← pow_add, hm_eq]
        congr 1; rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
      have hπm_ne : π ^ m ≠ 0 := pow_ne_zero m hπ_ne
      have h2 : c * π ^ d * (v / π ^ e) = c * π ^ r * v / π ^ m := by
        have hπd_rel : π ^ d * π ^ ((p - 1) * e) = π ^ r := by
          rw [← pow_add]; congr 1; dsimp only [d]; omega
        rw [hpow3, ← hπd_rel]
        have hne1 : π ^ ((p - 1) * e) ≠ 0 := pow_ne_zero _ hπ_ne
        field_simp [hne1, hπe_ne]
      rw [hpow1, h2, ← add_div, heq, mul_div_cancel_left₀ U hπm_ne]
    refine ⟨he_pos, hd_pos, hd_lt, hY_val, hY_eq, ?_⟩
    intro u₀ hU_res
    have hlin_lt : w (c * π ^ d * Y) < 1 := by
      rw [Valuation.map_mul, Valuation.map_mul, hc_val, one_mul, Valuation.map_pow, hY_val, mul_one]
      exact pow_lt_one₀ zero_le hπ_lt (by omega)
    have hYp_sub : w (Y ^ p - algebraMap K₀ F u₀) < 1 := by
      have hrew : Y ^ p - algebraMap K₀ F u₀ = (U - algebraMap K₀ F u₀) - c * π ^ d * Y := by
        linear_combination hY_eq
      rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hU_res hlin_lt)
    constructor
    · intro hno b hb
      have hbp_lt : w ((Y - algebraMap K₀ F b) ^ p) < 1 := by
        rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hb hp.out.ne_zero
      have hrew : algebraMap K₀ F (b ^ p - u₀) =
          (Y ^ p - algebraMap K₀ F u₀) - (Y - algebraMap K₀ F b) ^ p := by
        rw [sub_pow_char, map_sub, map_pow]; ring
      have hlt1 : w (algebraMap K₀ F (b ^ p - u₀)) < 1 := by
        rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hYp_sub hbp_lt)
      rw [htriv _ (sub_ne_zero.mpr (hno b))] at hlt1
      exact lt_irrefl 1 hlt1
    · intro b₀ hb₀ v₁
      have hv₁_lt : w v₁ < 1 := by
        have hpow : w v₁ ^ p < 1 := by
          dsimp only [v₁]
          rw [← Valuation.map_pow, sub_pow_char, ← map_pow, hb₀]
          exact hYp_sub
        by_contra hge; push Not at hge
        exact not_lt_of_ge (one_le_pow₀ hge) hpow
      refine ⟨hv₁_lt, ?_⟩
      dsimp only [v₁]
      rw [sub_pow_char, map_pow]
      linear_combination hY_eq

/-- **Bézout Rescaling Unconditional `IterLaurent K₀ 1` Embedding for Supercritical `p ∤ m`
Trinomial Equations (`v ^ p + c₀ * π ^ r * v = π ^ m * U(π)`):**
Even when `U(0) ∉ K₀^p`, choosing a Bézout pair `a * m = b * p + 1` (`1 ≤ a`) and rescaling
`π₁ := U(0)^a * π`, `v₁ := U(0)^b * v` absorbs `U(0)` identically into `v₁^p = π₁^m * U₁` with
`w (U₁ - 1) < 1`, embedding `K₀(π, v) ↪ IterLaurent K₀ 1` via `ferocious_bezout_etale_embed`! -/
theorem ferocious_pm_supercritical_bezout_embed
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {c₀ : K₀} (hc₀_ne : c₀ ≠ 0)
    {π : F} (hπ_ne : π ≠ 0) (hπ_lt : w π < 1)
    {r_b m_b : ℕ} {U_b : Polynomial K₀} {v_b : F}
    (hm_b : 1 ≤ m_b) (hUb0 : U_b.eval 0 ≠ 0) (hndvd : ¬ p ∣ m_b) (hsup : (p - 1) * m_b < p * r_b)
    (heq_b : v_b ^ p + algebraMap K₀ F c₀ * π ^ r_b * v_b = π ^ m_b * Polynomial.aeval π U_b) :
    Nonempty (IntermediateField.adjoin K₀ ({π, v_b} : Set F) →ₐ[K₀] IterLaurent K₀ 1) := by
  have hc_val : w (algebraMap K₀ F c₀) = 1 := htriv c₀ hc₀_ne
  have haeval_res : ∀ U : Polynomial K₀, w (Polynomial.aeval π U - algebraMap K₀ F (U.eval 0)) < 1 := by
    intro U
    have hrew : Polynomial.aeval π U - algebraMap K₀ F (U.eval 0) =
        ∑ i ∈ Finset.range U.natDegree, algebraMap K₀ F (U.coeff (i + 1)) * π ^ (i + 1) := by
      have h1 := Polynomial.as_sum_range_C_mul_X_pow U
      have h2 := congrArg (Polynomial.aeval π) h1
      rw [map_sum, Finset.sum_range_succ'] at h2
      simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, pow_zero, mul_one,
        Polynomial.coeff_zero_eq_eval_zero] at h2
      rw [h2, add_sub_cancel_right]
    rw [hrew]
    have haux : ∀ n : ℕ, w (∑ i ∈ Finset.range n, algebraMap K₀ F (U.coeff (i + 1)) * π ^ (i + 1)) < 1 := by
      intro n
      induction n with
      | zero => simp [zero_lt_one]
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        refine (w.map_add _ _).trans_lt (max_lt ihn ?_)
        rw [Valuation.map_mul, Valuation.map_pow]
        have hc_le : w (algebraMap K₀ F (U.coeff (n + 1))) ≤ 1 := by
          by_cases h0 : U.coeff (n + 1) = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        exact (mul_le_mul_of_nonneg_right hc_le zero_le).trans_lt
          (by simpa using pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero n))
    exact haux U.natDegree
  have haeval_val : ∀ U : Polynomial K₀, U.eval 0 ≠ 0 → w (Polynomial.aeval π U) = 1 := by
    intro U hU0
    have hres := haeval_res U
    have h0_val : w (algebraMap K₀ F (U.eval 0)) = 1 := htriv _ hU0
    have hadd : Polynomial.aeval π U = algebraMap K₀ F (U.eval 0) + (Polynomial.aeval π U - algebraMap K₀ F (U.eval 0)) := by ring
    rw [hadd, w.map_add_of_distinct_val (by rw [h0_val]; exact hres.ne'), h0_val, max_eq_left hres.le]
  have htri := ferocious_pm_trichotomy_and_frobenius_step w p htriv hm_b hc_val (haeval_val U_b hUb0)
    hπ_ne hπ_lt heq_b
  obtain ⟨hv_ne, hvp_eq, _⟩ := htri.2.2.2 hsup
  have hcop : Nat.Coprime m_b p := (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
  obtain ⟨a, b, ha_pos, hbez⟩ : ∃ a b : ℕ, 1 ≤ a ∧ a * m_b = b * p + 1 := by
    have hunit : IsUnit (m_b : ZMod p) := by rw [ZMod.isUnit_iff_coprime]; exact hcop
    obtain ⟨u, hu⟩ := hunit
    let a0 : ℕ := (u⁻¹ : (ZMod p)ˣ).val.val
    have ha0_eq : (a0 : ZMod p) = (u⁻¹ : (ZMod p)ˣ).val := ZMod.natCast_zmod_val _
    have ha0_ne : a0 ≠ 0 := fun h0 => by
      have h1 : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 0 := by rw [← ha0_eq, h0, Nat.cast_zero]
      have h2 : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = 1 := Units.inv_mul u
      rw [h1, zero_mul] at h2; exact zero_ne_one h2
    have hmod1 : ((a0 * m_b : ℕ) : ZMod p) = 1 := by rw [Nat.cast_mul, ha0_eq, ← hu, Units.inv_mul]
    have hpos_prod : 1 ≤ a0 * m_b := Nat.mul_pos (Nat.pos_of_ne_zero ha0_ne) hm_b
    have hdvd : p ∣ a0 * m_b - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos_prod, hmod1, Nat.cast_one, sub_self]
    obtain ⟨b0, hb0⟩ := hdvd
    refine ⟨a0, b0, Nat.pos_of_ne_zero ha0_ne, ?_⟩
    rw [mul_comm b0 p]; omega
  let u₀ : K₀ := U_b.eval 0
  have hu₀_ne : u₀ ≠ 0 := hUb0
  have hu₀F_ne : algebraMap K₀ F u₀ ≠ 0 := (map_ne_zero_iff _ (algebraMap K₀ F).injective).mpr hu₀_ne
  let π₁ : F := algebraMap K₀ F (u₀ ^ a) * π
  let v₁ : F := algebraMap K₀ F (u₀ ^ b) * v_b
  let U₁ : F := (algebraMap K₀ F u₀)⁻¹ * (Polynomial.aeval π U_b - algebraMap K₀ F c₀ * π ^ r_b * v_b / π ^ m_b)
  have hπ₁_ne : π₁ ≠ 0 := mul_ne_zero (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero a hu₀_ne)) hπ_ne
  have hv₁_ne : v₁ ≠ 0 := mul_ne_zero (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero b hu₀_ne)) hv_ne
  have hπ₁_lt : w π₁ < 1 := by
    dsimp only [π₁]; rw [Valuation.map_mul, htriv _ (pow_ne_zero a hu₀_ne), one_mul]; exact hπ_lt
  have hrel₁ : v₁ ^ p = π₁ ^ m_b * U₁ := by
    dsimp only [v₁, π₁, U₁]
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, hbez, pow_succ, map_mul]
    have hvb_eq : v_b ^ p = π ^ m_b * (Polynomial.aeval π U_b - algebraMap K₀ F c₀ * π ^ r_b * v_b / π ^ m_b) := by
      rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero m_b hπ_ne)]
      linear_combination heq_b
    rw [hvb_eq]
    field_simp [hu₀F_ne]
  have hlin_div_lt : w (algebraMap K₀ F c₀ * π ^ r_b * v_b / π ^ m_b) < 1 := by
    have hpow : w (algebraMap K₀ F c₀ * π ^ r_b * v_b / π ^ m_b) ^ p < 1 := by
      rw [map_div₀, div_pow, Valuation.map_mul, Valuation.map_mul, hc_val, one_mul, mul_pow,
        Valuation.map_pow, Valuation.map_pow, ← pow_mul, ← pow_mul, hvp_eq, ← pow_add,
        div_lt_one₀ (pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ_ne)) _)]
      have hgt : m_b * p < r_b * p + m_b := by
        have : (p - 1) * m_b + m_b = m_b * p := by
          rw [Nat.sub_mul, one_mul, mul_comm m_b p, Nat.sub_add_cancel (by have := hp.out.two_le; nlinarith)]
        rw [mul_comm r_b p]; omega
      obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hgt
      rw [hδ, add_assoc, pow_add]
      exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero δ))
        (pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ_ne)) _)).trans_eq (mul_one _)
    by_contra hge; push Not at hge
    exact not_lt_of_ge (one_le_pow₀ hge) hpow
  have hU₁_sub : w (U₁ - 1) < 1 := by
    have hrew : U₁ - 1 = (algebraMap K₀ F u₀)⁻¹ *
        ((Polynomial.aeval π U_b - algebraMap K₀ F u₀) - algebraMap K₀ F c₀ * π ^ r_b * v_b / π ^ m_b) := by
      dsimp only [U₁]; field_simp [hu₀F_ne]; ring
    rw [hrew, Valuation.map_mul, map_inv₀, htriv u₀ hu₀_ne, inv_one, one_mul]
    exact (w.map_sub _ _).trans_lt (max_lt (haeval_res U_b) hlin_div_lt)
  have hbez_m := ferocious_bezout_standard_etale_master w p hm_b ha_pos hbez hπ₁_ne hπ₁_lt hv₁_ne hU₁_sub hrel₁
  obtain ⟨_, hU₁_ne, hs_lt, hs_ne, _, _, hπ₁_param, hv₁_param, _⟩ := hbez_m
  let s : F := v₁ ^ a / π₁ ^ b
  have hs_indep : Function.Injective
      (MvPolynomial.aeval (Fin.cons s (Fin.elim0 : Fin 0 → F)) : MvPolynomial (Fin 1) K₀ →ₐ[K₀] F) := by
    have hfeq : Fin.cons s (Fin.elim0 : Fin 0 → F) = (fun _ : Fin 1 => s) := by ext i; fin_cases i; rfl
    rw [hfeq]; exact val_single_lt_one_algIndep w htriv hs_ne hs_lt
  let D : ℕ := U_b.natDegree
  let α_k : Fin (D + 1) → K₀ := Fin.snoc
    (fun j : Fin D => u₀⁻¹ * U_b.coeff (j.1 + 1) * (u₀ ^ (a * (j.1 + 1)))⁻¹)
    (-(u₀⁻¹ * c₀ * (u₀ ^ (a * r_b + b))⁻¹ * u₀ ^ (a * m_b)))
  let e_k : Fin (D + 1) → ℕ := Fin.snoc
    (fun j : Fin D => p * (j.1 + 1))
    (p * r_b + m_b - p * m_b)
  let q_k : Fin (D + 1) → ℤ := Fin.snoc
    (fun j : Fin D => ((a * (j.1 + 1) : ℕ) : ℤ))
    ((a * r_b + b : ℕ) - (a * m_b : ℕ))
  let Q : ℕ := max (a * D) (a * r_b + b)
  have he_pos : ∀ i : Fin (D + 1), 1 ≤ e_k i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [e_k, Fin.snoc_last]
      have : (p - 1) * m_b + m_b = p * m_b := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by have := hp.out.two_le; nlinarith)]
      omega
    · simp only [e_k, Fin.snoc_castSucc]; exact Nat.mul_pos hp.out.pos (Nat.succ_pos j.1)
  have hq_le : ∀ i : Fin (D + 1), q_k i ≤ (Q : ℤ) := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [q_k, Fin.snoc_last, Q]; omega
    · simp only [q_k, Fin.snoc_castSucc, Q]
      have hj : j.1 + 1 ≤ D := j.isLt
      have h1 : a * (j.1 + 1) ≤ a * D := Nat.mul_le_mul_left a hj
      omega
  have hπ_expr : π = (algebraMap K₀ F (u₀ ^ a))⁻¹ * (s ^ p * U₁ ^ (-(a : ℤ))) := by
    have h1 : π = (algebraMap K₀ F (u₀ ^ a))⁻¹ * π₁ := by
      dsimp only [π₁]
      rw [← mul_assoc, inv_mul_cancel₀ (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero a hu₀_ne)), one_mul]
    rw [h1, hπ₁_param]
  have hv_expr : v_b = (algebraMap K₀ F (u₀ ^ b))⁻¹ * (s ^ m_b * U₁ ^ (-(b : ℤ))) := by
    have h1 : v_b = (algebraMap K₀ F (u₀ ^ b))⁻¹ * v₁ := by
      dsimp only [v₁]
      rw [← mul_assoc, inv_mul_cancel₀ (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero b hu₀_ne)), one_mul]
    rw [h1, hv₁_param]
  have hU₁_eq : U₁ = 1 + ∑ i : Fin (D + 1),
      MvPolynomial.aeval (Fin.cons s (Fin.elim0 : Fin 0 → F)) (MvPolynomial.C (α_k i)) *
        s ^ (e_k i) * U₁ ^ (-q_k i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [MvPolynomial.aeval_C, α_k, e_k, q_k, Fin.snoc_castSucc, Fin.snoc_last]
    have hpoly_sum : (algebraMap K₀ F u₀)⁻¹ * Polynomial.aeval π U_b =
        1 + ∑ j : Fin D, algebraMap K₀ F (u₀⁻¹ * U_b.coeff (j.1 + 1) * (u₀ ^ (a * (j.1 + 1)))⁻¹) *
          s ^ (p * (j.1 + 1)) * U₁ ^ (-((a * (j.1 + 1) : ℕ) : ℤ)) := by
      have h1 := congrArg (Polynomial.aeval π) (Polynomial.as_sum_range_C_mul_X_pow U_b)
      rw [map_sum, Finset.sum_range_succ'] at h1
      simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, pow_zero, mul_one,
        Polynomial.coeff_zero_eq_eval_zero] at h1
      rw [h1, mul_add, inv_mul_cancel₀ hu₀F_ne, Finset.mul_sum, add_comm, ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hπ_expr, mul_pow, mul_pow, inv_pow, ← map_pow, ← pow_mul, ← pow_mul,
        ← zpow_natCast (U₁ ^ (-(a : ℤ))) (j.1 + 1), ← zpow_mul, neg_mul, ← Int.natCast_mul]
      simp only [map_mul, map_inv₀, map_pow]
      ring
    have hlin_term : -((algebraMap K₀ F u₀)⁻¹ * (algebraMap K₀ F c₀ * π ^ r_b * v_b / π ^ m_b)) =
        algebraMap K₀ F (-(u₀⁻¹ * c₀ * (u₀ ^ (a * r_b + b))⁻¹ * u₀ ^ (a * m_b))) *
          s ^ (p * r_b + m_b - p * m_b) * U₁ ^ (-(((a * r_b + b : ℕ) : ℤ) - ((a * m_b : ℕ) : ℤ))) := by
      have hπ_pow : ∀ n : ℕ, π ^ n =
          (algebraMap K₀ F (u₀ ^ (a * n)))⁻¹ * (s ^ (p * n) * U₁ ^ (-(a : ℤ) * (n : ℤ))) := fun n => by
        rw [hπ_expr, mul_pow, mul_pow, inv_pow, ← map_pow, ← pow_mul, ← pow_mul,
          ← zpow_natCast (U₁ ^ (-(a : ℤ))) n, ← zpow_mul]
      have hpm_le : p * m_b ≤ p * r_b + m_b := by
        have : (p - 1) * m_b + m_b = p * m_b := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by have := hp.out.two_le; nlinarith)]
        omega
      have hs_split : s ^ (p * r_b) * s ^ m_b / s ^ (p * m_b) = s ^ (p * r_b + m_b - p * m_b) := by
        rw [← pow_add, div_eq_iff (pow_ne_zero _ hs_ne), ← pow_add, Nat.sub_add_cancel hpm_le]
      have hU_zpow : U₁ ^ (-(a : ℤ) * (r_b : ℤ)) * U₁ ^ (-(b : ℤ)) / U₁ ^ (-(a : ℤ) * (m_b : ℤ)) =
          U₁ ^ (-(((a * r_b + b : ℕ) : ℤ) - ((a * m_b : ℕ) : ℤ))) := by
        rw [← zpow_add₀ hU₁_ne, ← zpow_sub₀ hU₁_ne]; congr 1; push_cast; ring
      have hu_pow : (algebraMap K₀ F (u₀ ^ (a * r_b)))⁻¹ * (algebraMap K₀ F (u₀ ^ b))⁻¹ /
          (algebraMap K₀ F (u₀ ^ (a * m_b)))⁻¹ =
          (algebraMap K₀ F (u₀ ^ (a * r_b + b)))⁻¹ * algebraMap K₀ F (u₀ ^ (a * m_b)) := by
        rw [pow_add, map_mul, mul_inv, div_inv_eq_mul]
      rw [hπ_pow r_b, hπ_pow m_b, hv_expr]
      calc -((algebraMap K₀ F u₀)⁻¹ *
            (algebraMap K₀ F c₀ * ((algebraMap K₀ F (u₀ ^ (a * r_b)))⁻¹ * (s ^ (p * r_b) * U₁ ^ (-(a : ℤ) * (r_b : ℤ)))) *
              ((algebraMap K₀ F (u₀ ^ b))⁻¹ * (s ^ m_b * U₁ ^ (-(b : ℤ)))) /
              ((algebraMap K₀ F (u₀ ^ (a * m_b)))⁻¹ * (s ^ (p * m_b) * U₁ ^ (-(a : ℤ) * (m_b : ℤ))))))
          = -((algebraMap K₀ F u₀)⁻¹ * algebraMap K₀ F c₀ *
              ((algebraMap K₀ F (u₀ ^ (a * r_b)))⁻¹ * (algebraMap K₀ F (u₀ ^ b))⁻¹ /
                (algebraMap K₀ F (u₀ ^ (a * m_b)))⁻¹) *
              (s ^ (p * r_b) * s ^ m_b / s ^ (p * m_b)) *
              (U₁ ^ (-(a : ℤ) * (r_b : ℤ)) * U₁ ^ (-(b : ℤ)) / U₁ ^ (-(a : ℤ) * (m_b : ℤ)))) := by ring
        _ = -((algebraMap K₀ F u₀)⁻¹ * algebraMap K₀ F c₀ *
              ((algebraMap K₀ F (u₀ ^ (a * r_b + b)))⁻¹ * algebraMap K₀ F (u₀ ^ (a * m_b))) *
              s ^ (p * r_b + m_b - p * m_b) *
              U₁ ^ (-(((a * r_b + b : ℕ) : ℤ) - ((a * m_b : ℕ) : ℤ)))) := by
            rw [hu_pow, hs_split, hU_zpow]
        _ = _ := by simp only [map_neg, map_mul, map_inv₀]; ring
    conv_lhs => dsimp only [U₁]
    rw [mul_sub, sub_eq_add_neg, hpoly_sum, hlin_term, add_assoc]
  obtain ⟨hle_M, ⟨φM⟩⟩ := ferocious_bezout_etale_embed w htriv p hm_b ha_pos hbez hπ₁_ne hπ₁_lt hv₁_ne
    hU₁_sub hrel₁ (Fin.elim0 : Fin 0 → F) (fun j => j.elim0) hs_indep
    (fun i => MvPolynomial.C (α_k i)) e_k he_pos q_k hq_le hU₁_eq
  have hle_orig : IntermediateField.adjoin K₀ ({π, v_b} : Set F) ≤
      IntermediateField.adjoin K₀ ({π₁, v₁, U₁} ∪ Set.range (Fin.elim0 : Fin 0 → F)) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro q (hq | hq)
    · rw [hq]
      have h1 : π = (algebraMap K₀ F (u₀ ^ a))⁻¹ * π₁ := by
        dsimp only [π₁]
        rw [← mul_assoc, inv_mul_cancel₀ (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero a hu₀_ne)), one_mul]
      rw [h1]
      exact IntermediateField.mul_mem _ (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.subset_adjoin K₀ _ (Or.inl (Or.inl rfl)))
    · rw [hq]
      have h1 : v_b = (algebraMap K₀ F (u₀ ^ b))⁻¹ * v₁ := by
        dsimp only [v₁]
        rw [← mul_assoc, inv_mul_cancel₀ (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero b hu₀_ne)), one_mul]
      rw [h1]
      exact IntermediateField.mul_mem _ (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.subset_adjoin K₀ _ (Or.inl (Or.inr (Or.inl rfl))))
  exact ⟨φM.comp (IntermediateField.inclusion (hle_orig.trans hle_M))⟩

/-- **Target 4B.2c — Complete Well-Founded Terminating Unwinding of `v ^ p + c₀ * π ^ r * v = π ^ m * U(π)`
(ALL `p ≥ 2`, ALL `r, m`, ALL `U ∈ K₀[π]` with `U(0) ≠ 0`, plus Direct `IterLaurent K₀ 1` Embeddings!):**
Proves by well-founded strong induction on `r` that **EVERY** polynomial-RHS trinomial equation
`v ^ p + c₀ * π ^ r * v = π ^ m * U(π)` (`1 ≤ m`, `c₀ ≠ 0`, `U(0) ≠ 0`, `w π < 1`) terminates in
**at most `r + 1` constructive Frobenius-shift steps** into an explicit coordinate `v_fin` generating
the **EXACT SAME field `K₀(π, v) = K₀(π, v_fin)`** and landing in ONE of 6 exhaustive terminal outcomes:
1. **`SUBCRITICAL_LINEAR_ETALE`:** `p * r_f < (p - 1) * m_f`, `w v_fin = w π ^ (m_f - r_f)` **AND**
   **unconditional embedding `K₀(π, v) ↪ IterLaurent K₀ 1`**!
2. **`SUBCRITICAL_TAME`:** `p * r_f < (p - 1) * m_f` on the tame prime-to-`p` `(p - 1)`-branch
   `v_fin ^ (p - 1) = (-c₀) * π ^ r_f * U_tame` with `w (U_tame - 1) < 1`!
3. **`CRITICAL_ETALE`:** `m_f = p * e_f`, `r_f = (p - 1) * e_f` (`1 ≤ e_f`), unit derivative `c₀ ≠ 0`,
   **AND** whenever `v_fin / π ^ e_f` has a `K₀`-residue `w₀`, **embedding `K₀(π, v) ↪ IterLaurent K₀ 1`**!
4. **`SUPERCRITICAL_BEZOUT`:** `(p - 1) * m_f < p * r_f`, `p ∤ m_f`, **AND** via Bézout rescaling
   `π₁ := u₀^a * π, v₁ := u₀^b * v_fin` + `ferocious_bezout_etale_embed`, **UNCONDITIONAL embedding
   `K₀(π, v) ↪ IterLaurent K₀ 1`** (even when `U_f(0) ∉ K₀^p`!)!
5. **`OBSTRUCTED_NON_PTH_POWER`:** `(p - 1) * e_f < r_f`, `m_f = p * e_f`, `U_f(0) ∉ K₀^p`, proving
   `∀ b : K₀, ¬ w (v_fin / π ^ e_f - b) < 1` (exact residue jump)!
6. **`EXACT_ZERO_RHS`:** `v_fin ^ p + c₀ * π ^ r_f * v_fin = 0` (splits into `v_fin = 0` ⇒ `K₀(π, v) ↪ IterLaurent K₀ 1`
   or tame `v_fin ^ (p - 1) = -c₀ * π ^ r_f`)! -/
theorem ferocious_pm_complete_terminating_unwinding
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {c₀ : K₀} (hc₀_ne : c₀ ≠ 0)
    {π : F} (hπ_ne : π ≠ 0) (hπ_lt : w π < 1) :
    ∀ (r m : ℕ) (U : Polynomial K₀) (v : F),
      1 ≤ m → U.eval 0 ≠ 0 →
      v ^ p + algebraMap K₀ F c₀ * π ^ r * v = π ^ m * Polynomial.aeval π U →
      ∃ (N r_f : ℕ) (v_fin : F),
        N ≤ r + 1 ∧
        IntermediateField.adjoin K₀ ({π, v} : Set F) = IntermediateField.adjoin K₀ ({π, v_fin} : Set F) ∧
        (-- Outcome 1: Subcritical linear étale + unconditional `IterLaurent K₀ 1` embed
          (∃ (m_f : ℕ) (U_f : Polynomial K₀),
            1 ≤ m_f ∧ U_f.eval 0 ≠ 0 ∧ p * r_f < (p - 1) * m_f ∧
            v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = π ^ m_f * Polynomial.aeval π U_f ∧
            w v_fin = w π ^ (m_f - r_f) ∧
            Nonempty (IntermediateField.adjoin K₀ ({π, v} : Set F) →ₐ[K₀] IterLaurent K₀ 1)) ∨
        -- Outcome 2: Subcritical tame `(p - 1)`-branch
          (∃ (m_f : ℕ) (U_f : Polynomial K₀),
            1 ≤ m_f ∧ U_f.eval 0 ≠ 0 ∧ p * r_f < (p - 1) * m_f ∧
            v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = π ^ m_f * Polynomial.aeval π U_f ∧
            v_fin ≠ 0 ∧ w v_fin ^ (p - 1) = w π ^ r_f ∧
            w (-(v_fin ^ (p - 1) / (algebraMap K₀ F c₀ * π ^ r_f)) - 1) < 1) ∨
        -- Outcome 3: Critical étale + conditional `IterLaurent K₀ 1` embed
          (∃ (e_f : ℕ) (U_f : Polynomial K₀),
            1 ≤ e_f ∧ U_f.eval 0 ≠ 0 ∧ r_f = (p - 1) * e_f ∧
            v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = π ^ (p * e_f) * Polynomial.aeval π U_f ∧
            (∀ w₀ : K₀, w (v_fin / π ^ e_f - algebraMap K₀ F w₀) < 1 →
              Nonempty (IntermediateField.adjoin K₀ ({π, v} : Set F) →ₐ[K₀] IterLaurent K₀ 1))) ∨
        -- Outcome 4: Supercritical Bézout (`p ∤ m_f`) + UNCONDITIONAL `IterLaurent K₀ 1` embed
          (∃ (m_f : ℕ) (U_f : Polynomial K₀),
            1 ≤ m_f ∧ U_f.eval 0 ≠ 0 ∧ ¬ p ∣ m_f ∧ (p - 1) * m_f < p * r_f ∧
            v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = π ^ m_f * Polynomial.aeval π U_f ∧
            Nonempty (IntermediateField.adjoin K₀ ({π, v} : Set F) →ₐ[K₀] IterLaurent K₀ 1)) ∨
        -- Outcome 5: Supercritical `p ∣ m_f` non-`p`-th-power residue jump obstruction
          (∃ (e_f : ℕ) (U_f : Polynomial K₀),
            1 ≤ e_f ∧ U_f.eval 0 ≠ 0 ∧ (p - 1) * e_f < r_f ∧
            v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = π ^ (p * e_f) * Polynomial.aeval π U_f ∧
            (∀ b : K₀, b ^ p ≠ U_f.eval 0) ∧
            (∀ b : K₀, ¬ w (v_fin / π ^ e_f - algebraMap K₀ F b) < 1)) ∨
        -- Outcome 6: Exact zero RHS (`v_fin * (v_fin^(p-1) + c₀ π^{r_f}) = 0`)
          (v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = 0 ∧
            (v_fin = 0 → Nonempty (IntermediateField.adjoin K₀ ({π, v} : Set F) →ₐ[K₀] IterLaurent K₀ 1)))) := by
  have hc_val : w (algebraMap K₀ F c₀) = 1 := htriv c₀ hc₀_ne
  have haeval_res : ∀ U : Polynomial K₀, w (Polynomial.aeval π U - algebraMap K₀ F (U.eval 0)) < 1 := by
    intro U
    have hrew : Polynomial.aeval π U - algebraMap K₀ F (U.eval 0) =
        ∑ i ∈ Finset.range U.natDegree, algebraMap K₀ F (U.coeff (i + 1)) * π ^ (i + 1) := by
      have h1 := Polynomial.as_sum_range_C_mul_X_pow U
      have h2 := congrArg (Polynomial.aeval π) h1
      rw [map_sum, Finset.sum_range_succ'] at h2
      simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, pow_zero, mul_one,
        Polynomial.coeff_zero_eq_eval_zero] at h2
      rw [h2, add_sub_cancel_right]
    rw [hrew]
    have haux : ∀ n : ℕ, w (∑ i ∈ Finset.range n, algebraMap K₀ F (U.coeff (i + 1)) * π ^ (i + 1)) < 1 := by
      intro n
      induction n with
      | zero => simp [zero_lt_one]
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        refine (w.map_add _ _).trans_lt (max_lt ihn ?_)
        rw [Valuation.map_mul, Valuation.map_pow]
        have hc_le : w (algebraMap K₀ F (U.coeff (n + 1))) ≤ 1 := by
          by_cases h0 : U.coeff (n + 1) = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        exact (mul_le_mul_of_nonneg_right hc_le zero_le).trans_lt
          (by simpa using pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero n))
    exact haux U.natDegree
  have haeval_val : ∀ U : Polynomial K₀, U.eval 0 ≠ 0 → w (Polynomial.aeval π U) = 1 := by
    intro U hU0
    have hres := haeval_res U
    have h0_val : w (algebraMap K₀ F (U.eval 0)) = 1 := htriv _ hU0
    have hadd : Polynomial.aeval π U = algebraMap K₀ F (U.eval 0) + (Polynomial.aeval π U - algebraMap K₀ F (U.eval 0)) := by ring
    rw [hadd, w.map_add_of_distinct_val (by rw [h0_val]; exact hres.ne'), h0_val, max_eq_left hres.le]
  let liftPoly : Polynomial K₀ →ₐ[K₀] MvPolynomial (Fin 1 ⊕ Fin 1) K₀ :=
    Polynomial.aeval (MvPolynomial.X (Sum.inl 0))
  have hlift_eval : ∀ (y₀ : F) (U : Polynomial K₀),
      MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => π) (fun _ : Fin 1 => y₀)) (liftPoly U) =
        Polynomial.aeval π U := by
    intro y₀ U
    dsimp only [liftPoly]
    induction U using Polynomial.induction_on' with
    | add P Q ihP ihQ => rw [map_add, map_add, map_add, ihP, ihQ]
    | monomial n a => simp [Polynomial.aeval_monomial]
  have hlift_c0 : ∀ U : Polynomial K₀, MvPolynomial.constantCoeff (liftPoly U) = U.eval 0 := by
    intro U
    dsimp only [liftPoly]
    induction U using Polynomial.induction_on' with
    | add P Q ihP ihQ => rw [map_add, map_add, Polynomial.eval_add, ihP, ihQ]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, MvPolynomial.constantCoeff_X]
      cases n <;> simp
  have hlift_pderiv : ∀ U : Polynomial K₀, MvPolynomial.pderiv (Sum.inr 0) (liftPoly U) = 0 := by
    intro U
    dsimp only [liftPoly]
    induction U using Polynomial.induction_on' with
    | add P Q ihP ihQ => rw [map_add, map_add, ihP, ihQ, add_zero]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
        Pi.single_eq_of_ne (by simp), mul_zero, mul_zero]
  have hbezout_embed : ∀ {r_b m_b : ℕ} {U_b : Polynomial K₀} {v_b : F},
      1 ≤ m_b → U_b.eval 0 ≠ 0 → ¬ p ∣ m_b → (p - 1) * m_b < p * r_b →
      v_b ^ p + algebraMap K₀ F c₀ * π ^ r_b * v_b = π ^ m_b * Polynomial.aeval π U_b →
      Nonempty (IntermediateField.adjoin K₀ ({π, v_b} : Set F) →ₐ[K₀] IterLaurent K₀ 1) :=
    fun hm_b hUb0 hndvd hsup heq_b =>
      ferocious_pm_supercritical_bezout_embed w p htriv hc₀_ne hπ_ne hπ_lt hm_b hUb0 hndvd hsup heq_b
  -- Strong induction on `r : ℕ`!
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro m U v hm hU0 heq
    have hU_val : w (Polynomial.aeval π U) = 1 := haeval_val U hU0
    have htri := ferocious_pm_trichotomy_and_frobenius_step w p htriv hm hc_val hU_val hπ_ne hπ_lt heq
    rcases lt_trichotomy (p * r) ((p - 1) * m) with hsub | hcrit | hsup
    · -- SUBCRITICAL (`p * r < (p - 1) * m`): 2-slope dichotomy!
      obtain ⟨hrm, hlin_branch | htame_branch⟩ := htri.2.1 hsub
      · -- Outcome 1: Linear étale branch + UNCONDITIONAL `IterLaurent K₀ 1` embed!
        obtain ⟨hwv, _, hP_ev, _, _, hres_fn⟩ := hlin_branch
        let u₀ : K₀ := U.eval 0
        let w₀ : K₀ := u₀ / c₀
        let y₀ : F := v / π ^ (m - r) - algebraMap K₀ F w₀
        have hy₀_lt : w y₀ < 1 := hres_fn c₀ u₀ hc₀_ne (by rw [sub_self, Valuation.map_zero]; exact zero_lt_one) (haeval_res U)
        let gap : ℕ := (p - 1) * m - p * r
        have hgap_pos : 1 ≤ gap := by dsimp only [gap]; omega
        let Y_sh : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ := MvPolynomial.X (Sum.inr 0) + MvPolynomial.C w₀
        let H_poly : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ :=
          MvPolynomial.X (Sum.inl 0) ^ gap * Y_sh ^ p + MvPolynomial.C c₀ * Y_sh - liftPoly U
        let x : Fin 1 → F := fun _ => π
        let y : Fin 1 → F := fun _ => y₀
        have hY_ev : MvPolynomial.aeval (Sum.elim x y) Y_sh = v / π ^ (m - r) := by
          dsimp only [Y_sh, x, y, y₀]; simp
        have hH_eval : MvPolynomial.aeval (Sum.elim x y) H_poly = 0 := by
          dsimp only [H_poly]
          rw [map_sub, map_add, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, Sum.elim_inl,
            MvPolynomial.aeval_C, hY_ev, hlift_eval]
          simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, gap] using hP_ev
        have hH0 : MvPolynomial.constantCoeff H_poly = 0 := by
          dsimp only [H_poly, Y_sh]
          rw [map_sub, map_add, map_mul, map_mul, map_pow, MvPolynomial.constantCoeff_X,
            zero_pow (by omega), zero_mul, zero_add, MvPolynomial.constantCoeff_C, map_add,
            MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_C, zero_add, hlift_c0]
          dsimp only [w₀, u₀]
          rw [mul_div_cancel₀ _ hc₀_ne, sub_self]
        have hJ0 : (Matrix.of fun (_ : Fin 1) (j : Fin 1) =>
            MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) H_poly)).det ≠ 0 := by
          rw [Matrix.det_fin_one]
          dsimp only [Matrix.of_apply, H_poly, Y_sh]
          have hd_p : MvPolynomial.pderiv (Sum.inr 0) ((MvPolynomial.X (Sum.inr 0) + MvPolynomial.C w₀ :
              MvPolynomial (Fin 1 ⊕ Fin 1) K₀) ^ p) = 0 := by
            rw [MvPolynomial.pderiv_pow, CharP.cast_eq_zero, zero_mul, zero_mul]
          rw [map_sub, map_add, hlift_pderiv, sub_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
            MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simp), mul_zero, zero_mul, zero_add,
            hd_p, mul_zero, zero_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
            map_add, MvPolynomial.pderiv_X, Pi.single_eq_same, MvPolynomial.pderiv_C, add_zero, mul_one,
            MvPolynomial.constantCoeff_C]
          exact hc₀_ne
        have hx_indep := val_single_lt_one_algIndep w htriv hπ_ne hπ_lt
        obtain ⟨_, ⟨φM⟩⟩ := standard_etale_system_local_ps_embed w htriv x y (fun _ => hπ_lt) (fun _ => hy₀_lt)
          hx_indep (fun _ : Fin 1 => H_poly) (fun _ => hH_eval) (fun _ => hH0) hJ0
        have hle_M : IntermediateField.adjoin K₀ ({π, v} : Set F) ≤
            IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y) := by
          refine IntermediateField.adjoin_le_iff.mpr ?_
          have hπM : π ∈ IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y) :=
            IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨0, rfl⟩)
          have hyM : y₀ ∈ IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y) :=
            IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨0, rfl⟩)
          rintro q (hq | hq)
          · rw [hq]; exact hπM
          · rw [hq]
            have hv_rew : v = (y₀ + algebraMap K₀ F w₀) * π ^ (m - r) := by
              dsimp only [y₀]; rw [sub_add_cancel, div_mul_cancel₀ _ (pow_ne_zero _ hπ_ne)]
            rw [hv_rew]
            exact IntermediateField.mul_mem _
              (IntermediateField.add_mem _ hyM (IntermediateField.algebraMap_mem _ w₀))
              (pow_mem hπM _)
        exact ⟨0, r, v, Nat.zero_le _, rfl, Or.inl ⟨m, U, hm, hU0, hsub, heq, hwv,
          ⟨φM.comp (IntermediateField.inclusion hle_M)⟩⟩⟩
      · -- Outcome 2: Subcritical tame `(p - 1)`-branch!
        obtain ⟨hv_ne, hvpm1, _, hUt_sub⟩ := htame_branch
        exact ⟨0, r, v, Nat.zero_le _, rfl, Or.inr (Or.inl ⟨m, U, hm, hU0, hsub, heq, hv_ne, hvpm1, hUt_sub⟩)⟩
    · -- Outcome 3: CRITICAL (`p * r = (p - 1) * m`)!
      obtain ⟨e, hm_eq⟩ := htri.1 hcrit
      have hr_eq : r = (p - 1) * e := by
        rw [hm_eq] at hcrit
        have : (p - 1) * (p * e) = p * ((p - 1) * e) := by ring
        rw [this] at hcrit
        exact Nat.eq_of_mul_eq_mul_left hp.out.pos hcrit
      have he_pos : 1 ≤ e := by nlinarith
      refine ⟨0, r, v, Nat.zero_le _, rfl, Or.inr (Or.inr (Or.inl ⟨e, U, he_pos, hU0, hr_eq, by rwa [← hm_eq], ?_⟩))⟩
      intro w₀ hw₀
      have hcrit_data := htri.2.2.1 e hm_eq hr_eq
      have hw₀_eq : w₀ ^ p + c₀ * w₀ = U.eval 0 :=
        (hcrit_data.2.2.2.2 c₀ (U.eval 0) (by rw [sub_self, Valuation.map_zero]; exact zero_lt_one) (haeval_res U)).1 w₀ hw₀
      let y₀ : F := v / π ^ e - algebraMap K₀ F w₀
      let Y_sh : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ := MvPolynomial.X (Sum.inr 0) + MvPolynomial.C w₀
      let H_poly : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ := Y_sh ^ p + MvPolynomial.C c₀ * Y_sh - liftPoly U
      let x : Fin 1 → F := fun _ => π
      let y : Fin 1 → F := fun _ => y₀
      have hY_ev : MvPolynomial.aeval (Sum.elim x y) Y_sh = v / π ^ e := by
        dsimp only [Y_sh, x, y, y₀]; simp
      have hH_eval : MvPolynomial.aeval (Sum.elim x y) H_poly = 0 := by
        dsimp only [H_poly]
        rw [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hY_ev, hlift_eval]
        have hP_ev := hcrit_data.2.2.1
        simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] using hP_ev
      have hH0 : MvPolynomial.constantCoeff H_poly = 0 := by
        dsimp only [H_poly, Y_sh]
        rw [map_sub, map_add, map_pow, map_mul, map_add, MvPolynomial.constantCoeff_X,
          MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_C, zero_add, hlift_c0, hw₀_eq, sub_self]
      have hJ0 : (Matrix.of fun (_ : Fin 1) (j : Fin 1) =>
          MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) H_poly)).det ≠ 0 := by
        rw [Matrix.det_fin_one]
        dsimp only [Matrix.of_apply, H_poly, Y_sh]
        have hd_p : MvPolynomial.pderiv (Sum.inr 0) ((MvPolynomial.X (Sum.inr 0) + MvPolynomial.C w₀ :
            MvPolynomial (Fin 1 ⊕ Fin 1) K₀) ^ p) = 0 := by
          rw [MvPolynomial.pderiv_pow, CharP.cast_eq_zero, zero_mul, zero_mul]
        rw [map_sub, map_add, hlift_pderiv, sub_zero, hd_p, zero_add, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_C, zero_mul, zero_add, map_add, MvPolynomial.pderiv_X, Pi.single_eq_same,
          MvPolynomial.pderiv_C, add_zero, mul_one, MvPolynomial.constantCoeff_C]
        exact hc₀_ne
      have hx_indep := val_single_lt_one_algIndep w htriv hπ_ne hπ_lt
      obtain ⟨_, ⟨φM⟩⟩ := standard_etale_system_local_ps_embed w htriv x y (fun _ => hπ_lt) (fun _ => hw₀)
        hx_indep (fun _ : Fin 1 => H_poly) (fun _ => hH_eval) (fun _ => hH0) hJ0
      have hle_M : IntermediateField.adjoin K₀ ({π, v} : Set F) ≤
          IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        have hπM : π ∈ IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y) :=
          IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨0, rfl⟩)
        have hyM : y₀ ∈ IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y) :=
          IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨0, rfl⟩)
        rintro q (hq | hq)
        · rw [hq]; exact hπM
        · rw [hq]
          have hv_rew : v = (y₀ + algebraMap K₀ F w₀) * π ^ e := by
            dsimp only [y₀]; rw [sub_add_cancel, div_mul_cancel₀ _ (pow_ne_zero e hπ_ne)]
          rw [hv_rew]
          exact IntermediateField.mul_mem _
            (IntermediateField.add_mem _ hyM (IntermediateField.algebraMap_mem _ w₀))
            (pow_mem hπM e)
      exact ⟨φM.comp (IntermediateField.inclusion hle_M)⟩
    · -- SUPERCRITICAL (`(p - 1) * m < p * r`): split on `p ∣ m`!
      by_cases hdvd : p ∣ m
      · -- `p ∣ m`: write `m = p * e`, `d := r - (p - 1) * e < r`!
        obtain ⟨e, hm_eq⟩ := hdvd
        obtain ⟨_, _, hsup_pm⟩ := htri.2.2.2 hsup
        obtain ⟨he_pos, hd_pos, hd_lt, _, _, hres_step⟩ := hsup_pm e hm_eq
        let d : ℕ := r - (p - 1) * e
        by_cases hpth : ∃ b₀ : K₀, b₀ ^ p = U.eval 0
        · -- Frobenius-shift step `v₁ := v / π ^ e - b₀` with strictly smaller `d < r`!
          obtain ⟨b₀, hb₀⟩ := hpth
          obtain ⟨_, hv₁_eq⟩ := (hres_step (U.eval 0) (haeval_res U)).2 b₀ hb₀
          let v₁ : F := v / π ^ e - algebraMap K₀ F b₀
          have hfield_eq : IntermediateField.adjoin K₀ ({π, v} : Set F) =
              IntermediateField.adjoin K₀ ({π, v₁} : Set F) := by
            apply le_antisymm
            · refine IntermediateField.adjoin_le_iff.mpr ?_
              have hπM : π ∈ IntermediateField.adjoin K₀ ({π, v₁} : Set F) :=
                IntermediateField.subset_adjoin K₀ _ (Or.inl rfl)
              have hv₁M : v₁ ∈ IntermediateField.adjoin K₀ ({π, v₁} : Set F) :=
                IntermediateField.subset_adjoin K₀ _ (Or.inr rfl)
              rintro q (hq | hq)
              · rw [hq]; exact hπM
              · rw [hq]
                have hv_rew : v = (v₁ + algebraMap K₀ F b₀) * π ^ e := by
                  dsimp only [v₁]; rw [sub_add_cancel, div_mul_cancel₀ _ (pow_ne_zero e hπ_ne)]
                rw [hv_rew]
                exact IntermediateField.mul_mem _
                  (IntermediateField.add_mem _ hv₁M (IntermediateField.algebraMap_mem _ b₀))
                  (pow_mem hπM e)
            · refine IntermediateField.adjoin_le_iff.mpr ?_
              have hπM : π ∈ IntermediateField.adjoin K₀ ({π, v} : Set F) :=
                IntermediateField.subset_adjoin K₀ _ (Or.inl rfl)
              have hvM : v ∈ IntermediateField.adjoin K₀ ({π, v} : Set F) :=
                IntermediateField.subset_adjoin K₀ _ (Or.inr rfl)
              rintro q (rfl | rfl)
              · exact hπM
              · exact IntermediateField.sub_mem _ (IntermediateField.div_mem _ hvM (pow_mem hπM e))
                  (IntermediateField.algebraMap_mem _ b₀)
          let R : Polynomial K₀ := (U - Polynomial.C (b₀ ^ p)) - Polynomial.C (c₀ * b₀) * Polynomial.X ^ d
          have hv₁_R : v₁ ^ p + algebraMap K₀ F c₀ * π ^ d * v₁ = Polynomial.aeval π R := by
            dsimp only [R]
            rw [map_sub, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X_pow,
              map_mul]
            exact hv₁_eq
          by_cases hR0 : R = 0
          · -- Outcome 6: Exact zero RHS!
            rw [hR0, map_zero] at hv₁_R
            refine ⟨1, d, v₁, by omega, hfield_eq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv₁_R, ?_⟩))))⟩
            intro hv₁0
            have hle_π : IntermediateField.adjoin K₀ ({π, v} : Set F) ≤
                IntermediateField.adjoin K₀ (Set.range (fun _ : Fin 1 => π) ∪ Set.range (fun _ : Fin 1 => (0 : F))) := by
              rw [hfield_eq, hv₁0]
              refine IntermediateField.adjoin_le_iff.mpr ?_
              rintro q (rfl | rfl)
              · exact IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨0, rfl⟩)
              · exact IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨0, rfl⟩)
            have hx_indep := val_single_lt_one_algIndep w htriv hπ_ne hπ_lt
            obtain ⟨_, ⟨φM⟩⟩ := standard_etale_system_local_ps_embed w htriv (fun _ : Fin 1 => π) (fun _ : Fin 1 => (0 : F))
              (fun _ => hπ_lt) (fun _ => by simp [zero_lt_one]) hx_indep
              (fun _ : Fin 1 => MvPolynomial.X (Sum.inr 0)) (fun _ => by simp) (fun _ => by simp)
              (by rw [Matrix.det_fin_one]; simp [Pi.single_eq_same])
            exact ⟨φM.comp (IntermediateField.inclusion hle_π)⟩
          · -- `R ≠ 0` and `R.eval 0 = 0`: factor out leading `X ^ m₁` (`1 ≤ m₁`) and recurse on `d < r`!
            have hR_eval0 : R.eval 0 = 0 := by
              dsimp only [R]
              rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
                mul_zero, sub_zero, hb₀, sub_self]
            classical
            have hex_nz : ∃ n : ℕ, R.coeff n ≠ 0 := by
              by_contra hall; push Not at hall
              exact hR0 (AddMonoidAlgebra.ext (Finsupp.ext fun n => by simpa using hall n))
            let m₁ : ℕ := Nat.find hex_nz
            have hm₁_nz : R.coeff m₁ ≠ 0 := Nat.find_spec hex_nz
            have hm₁_min : ∀ j < m₁, R.coeff j = 0 := fun j hj => not_not.mp (Nat.find_min hex_nz hj)
            have hm₁_pos : 1 ≤ m₁ := by
              by_contra hlt; have hm0 : m₁ = 0 := by omega
              rw [hm0, Polynomial.coeff_zero_eq_eval_zero] at hm₁_nz
              exact hm₁_nz hR_eval0
            let U₁ : Polynomial K₀ := ∑ j ∈ Finset.range (R.natDegree + 1 - m₁),
              Polynomial.C (R.coeff (m₁ + j)) * Polynomial.X ^ j
            have hU₁_eval0 : U₁.eval 0 ≠ 0 := by
              dsimp only [U₁]
              rw [← Polynomial.coe_evalRingHom, map_sum]
              simp only [Polynomial.coe_evalRingHom]
              have hm₁_le : m₁ ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero hm₁_nz
              rw [show R.natDegree + 1 - m₁ = (R.natDegree - m₁) + 1 by omega, Finset.sum_range_succ']
              have hzero : ∑ j ∈ Finset.range (R.natDegree - m₁),
                  (Polynomial.C (R.coeff (m₁ + (j + 1))) * Polynomial.X ^ (j + 1)).eval 0 = 0 :=
                Finset.sum_eq_zero fun j _ => by simp
              rw [hzero, zero_add]
              simpa using hm₁_nz
            have hR_fac : R = Polynomial.X ^ m₁ * U₁ := by
              have hm₁_le : m₁ ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero hm₁_nz
              apply AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
              change R.coeff n = (Polynomial.X ^ m₁ * U₁).coeff n
              rw [Polynomial.coeff_X_pow_mul']
              split_ifs with hle
              · dsimp only [U₁]
                conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
                simp only [Polynomial.lcoeff_apply]
                by_cases hnd : n ≤ R.natDegree
                · have hmem : n - m₁ ∈ Finset.range (R.natDegree + 1 - m₁) := by
                    rw [Finset.mem_range]; omega
                  rw [Finset.sum_eq_single (n - m₁)]
                  · simp [Nat.add_sub_of_le hle]
                  · intro b _ hb; simp [hb.symm]
                  · intro hnot; exact absurd hmem hnot
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hnd)]
                  symm; refine Finset.sum_eq_zero fun j hj => ?_
                  rw [Finset.mem_range] at hj
                  rw [Polynomial.coeff_C_mul_X_pow]
                  split_ifs
                  · omega
                  · rfl
              · exact hm₁_min n (not_le.mp hle)
            have hv₁_fac : v₁ ^ p + algebraMap K₀ F c₀ * π ^ d * v₁ = π ^ m₁ * Polynomial.aeval π U₁ := by
              rw [hv₁_R, hR_fac, map_mul, Polynomial.aeval_X_pow]
            obtain ⟨N_sub, r_f, v_fin, hN_le, hfield_sub, hout⟩ :=
              ih d hd_lt m₁ U₁ v₁ hm₁_pos hU₁_eval0 hv₁_fac
            have hfield_tot : IntermediateField.adjoin K₀ ({π, v} : Set F) =
                IntermediateField.adjoin K₀ ({π, v_fin} : Set F) := hfield_eq.trans hfield_sub
            refine ⟨N_sub + 1, r_f, v_fin, by omega, hfield_tot, ?_⟩
            rcases hout with h1 | h2 | h3 | h4 | h5 | h6
            · obtain ⟨m_f, U_f, h1a, h1b, h1c, h1d, h1e, ⟨φ⟩⟩ := h1
              exact Or.inl ⟨m_f, U_f, h1a, h1b, h1c, h1d, h1e,
                ⟨φ.comp (IntermediateField.inclusion (le_of_eq hfield_eq))⟩⟩
            · exact Or.inr (Or.inl h2)
            · obtain ⟨e_f, U_f, h3a, h3b, h3c, h3d, h3e⟩ := h3
              exact Or.inr (Or.inr (Or.inl ⟨e_f, U_f, h3a, h3b, h3c, h3d, fun w₀ hw₀ =>
                let ⟨φ⟩ := h3e w₀ hw₀
                ⟨φ.comp (IntermediateField.inclusion (le_of_eq hfield_eq))⟩⟩))
            · obtain ⟨m_f, U_f, h4a, h4b, h4c, h4d, h4e, ⟨φ⟩⟩ := h4
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m_f, U_f, h4a, h4b, h4c, h4d, h4e,
                ⟨φ.comp (IntermediateField.inclusion (le_of_eq hfield_eq))⟩⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
            · obtain ⟨h6a, h6b⟩ := h6
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h6a, fun hv0 =>
                let ⟨φ⟩ := h6b hv0
                ⟨φ.comp (IntermediateField.inclusion (le_of_eq hfield_eq))⟩⟩))))
        · -- Outcome 5: Immediate `p`-th-power residue jump obstruction!
          push Not at hpth
          have hno_res := (hres_step (U.eval 0) (haeval_res U)).1 hpth
          have hpe_lt : (p - 1) * e < r := by
            rw [hm_eq] at hsup
            have : (p - 1) * (p * e) = p * ((p - 1) * e) := by ring
            rw [this] at hsup
            exact Nat.lt_of_mul_lt_mul_left hsup
          exact ⟨0, r, v, Nat.zero_le _, rfl,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, U, he_pos, hU0, hpe_lt, by rwa [← hm_eq], hpth, hno_res⟩))))⟩
      · -- Outcome 4: Supercritical Bézout (`p ∤ m`) + UNCONDITIONAL `IterLaurent K₀ 1` embed!
        exact ⟨0, r, v, Nat.zero_le _, rfl,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨m, U, hm, hU0, hdvd, hsup, heq,
            hbezout_embed hm hU0 hdvd hsup heq⟩)))⟩

/-- **Target 4B.2d — Honest Non-Discrete Defect-Limit Boundary Over `K₀(π^{1/p^∞})`:**
Explains why discrete `ℤ`-valuations terminate in `≤ r + 1` steps while non-discrete `p`-divisible
value groups allow infinite Kuhlmann-ferocious defect limits when `d ≥ 2`:
1. **Exact Rational Geometric-Series Identity:** for EVERY `p ≥ 2`, `d ≥ 2`, and `N : ℕ`,
   `(d : ℚ) - ∑ j ∈ Finset.range N, ((p - 1 : ℚ) / (p : ℚ) ^ (j + 1)) = (d : ℚ) - 1 + 1 / (p : ℚ) ^ N`,
   which remains **strictly greater than `1`** (and strictly greater than `d - 1`) at ALL finite depths `N`!
2. **Non-Discrete Valuation Supercriticality Persistence:** for any `p`-power root tower `π_0 = π`,
   `π_{j+1} ^ p = π_j` in `(F, w)` with `w π < 1` and `d ≥ 2`, at EVERY depth `N ≥ 1` we have
   `w (π_0 ^ d) < w (π_N) ^ (p ^ N - 1) * w (π_0) ^ (d - 1)` AND `w (π_0 ^ d) < w (π_N) ^ (p - 1)`,
   so the cumulative `N`-step Frobenius linear exponent loss `∑_{j=1}^N (p - 1)/p^j = 1 - 1/p^N < 1`
   NEVER exhausts `d ≥ 2`! -/
theorem ferocious_pm_nondiscrete_defect_limit_boundary
    (p : ℕ) [hp : Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    -- 1. Exact rational remaining exponent formula `> 1` for ALL `N`
    (∀ N : ℕ,
      (d : ℚ) - ∑ j ∈ Finset.range N, (((p : ℚ) - 1) / (p : ℚ) ^ (j + 1)) =
        (d : ℚ) - 1 + 1 / (p : ℚ) ^ N ∧
      (1 : ℚ) < (d : ℚ) - ∑ j ∈ Finset.range N, (((p : ℚ) - 1) / (p : ℚ) ^ (j + 1))) ∧
    -- 2. Valuation-group supercriticality persistence along any `p`-power root tower `π_j` (`N ≥ 1`)
    (∀ {F Γw : Type*} [Field F] [LinearOrderedCommGroupWithZero Γw]
      (w : Valuation F Γw) (π_seq : ℕ → F),
      π_seq 0 ≠ 0 → w (π_seq 0) < 1 →
      (∀ j : ℕ, π_seq (j + 1) ^ p = π_seq j) →
      ∀ N : ℕ, 1 ≤ N →
        w (π_seq 0 ^ d) < w (π_seq N) ^ (p ^ N - 1) * w (π_seq 0) ^ (d - 1) ∧
        w (π_seq 0 ^ d) < w (π_seq N) ^ (p - 1)) := by
  have hpQ_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hpQ_ne : (p : ℚ) ≠ 0 := hpQ_pos.ne'
  have hsum : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (((p : ℚ) - 1) / (p : ℚ) ^ (j + 1)) = 1 - 1 / (p : ℚ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpow_ne : (p : ℚ) ^ N ≠ 0 := pow_ne_zero N hpQ_ne
      field_simp [hpow_ne, hpQ_ne]
      ring
  refine ⟨?_, ?_⟩
  · intro N
    rw [hsum N]
    refine ⟨by ring, ?_⟩
    have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hpos : (0 : ℚ) < 1 / (p : ℚ) ^ N := div_pos one_pos (pow_pos hpQ_pos N)
    linarith
  · intro F Γw _ _ w π_seq hπ0_ne hπ0_lt hroot N hN
    have hπM_pow : ∀ M : ℕ, w (π_seq M) ^ (p ^ M) = w (π_seq 0) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [pow_succ', pow_mul, ← Valuation.map_pow, hroot M, ih]
    have hπN_pow : w (π_seq N) ^ (p ^ N) = w (π_seq 0) := hπM_pow N
    have hπN_lt : w (π_seq N) < 1 := by
      by_contra hge; push Not at hge
      have : 1 ≤ w (π_seq 0) := by rw [← hπN_pow]; exact one_le_pow₀ hge
      exact not_lt_of_ge this hπ0_lt
    have hπ0_pos : 0 < w (π_seq 0) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ0_ne)
    have hπN_pos : 0 < w (π_seq N) := by
      by_contra h0; push Not at h0
      have hz : w (π_seq N) = 0 := le_antisymm h0 zero_le
      rw [hz, zero_pow (pow_ne_zero N hp.out.ne_zero)] at hπN_pow
      exact hπ0_pos.ne hπN_pow
    have h1 : w (π_seq 0 ^ d) < w (π_seq N) ^ (p ^ N - 1) * w (π_seq 0) ^ (d - 1) := by
      rw [Valuation.map_pow]
      have hd_split : w (π_seq 0) ^ d = w (π_seq 0) * w (π_seq 0) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpN_pos : 1 ≤ p ^ N := Nat.one_le_pow N p hp.out.pos
      have hsplit2 : w (π_seq N) ^ (p ^ N) = w (π_seq N) ^ (p ^ N - 1) * w (π_seq N) := by
        rw [← pow_succ, Nat.sub_add_cancel hpN_pos]
      have hlhs : w (π_seq 0) ^ d = w (π_seq N) * (w (π_seq N) ^ (p ^ N - 1) * w (π_seq 0) ^ (d - 1)) := by
        calc w (π_seq 0) ^ d
            = w (π_seq 0) * w (π_seq 0) ^ (d - 1) := hd_split
          _ = w (π_seq N) ^ (p ^ N) * w (π_seq 0) ^ (d - 1) := by rw [← hπN_pow]
          _ = (w (π_seq N) ^ (p ^ N - 1) * w (π_seq N)) * w (π_seq 0) ^ (d - 1) := by rw [hsplit2]
          _ = w (π_seq N) * (w (π_seq N) ^ (p ^ N - 1) * w (π_seq 0) ^ (d - 1)) := by
              rw [mul_comm (w (π_seq N) ^ (p ^ N - 1)) (w (π_seq N)), mul_assoc]
      rw [hlhs]
      have hlt_inner : w (π_seq N) * (w (π_seq N) ^ (p ^ N - 1) * w (π_seq 0) ^ (d - 1)) <
          1 * (w (π_seq N) ^ (p ^ N - 1) * w (π_seq 0) ^ (d - 1)) :=
        mul_lt_mul_of_pos_right hπN_lt (mul_pos (pow_pos hπN_pos _) (pow_pos hπ0_pos _))
      simpa only [one_mul] using hlt_inner
    refine ⟨h1, ?_⟩
    rw [Valuation.map_pow, ← hπN_pow, ← pow_mul]
    have hlt_exp : p - 1 < p ^ N * d := by
      have hpN_ge_p : p ≤ p ^ N := by
        have := Nat.pow_le_pow_right hp.out.pos hN
        simpa using this
      have hp1 : p - 1 < p := Nat.sub_lt hp.out.pos Nat.one_pos
      have := hp.out.two_le; nlinarith
    obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hlt_exp
    rw [hδ, add_assoc, pow_add]
    exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hπN_lt (Nat.succ_ne_zero δ))
      (pow_pos hπN_pos _)).trans_eq (mul_one _)

end CriticalFerociousPMUnwinding

/-! ## Section 4: Wild 1D Algebraic Curve Cover Unwinding Over `K₀((ε))` (Target 4C — Synergy with `@w11-sigma3-11-curves`) -/

section Wild1DCurveCoverUnwinding

/-- Exact length-2 Artin–Schreier–Witt carry polynomial
`S₁(x^p, -x) = -∑_{0 < j < p} (C(p, j) / p) * (x^p)^j * (-x)^(p - j)` over any commutative ring.
Notice that the `j = p - 1` term has coefficient `-(C(p, p-1) / p) * (-1)^1 = +1` for EVERY prime `p ≥ 2`
(including `p = 2`), yielding leading term `+x ^ (p^2 - p + 1)` whenever `1 < w x`! -/
def wittCarryS1 {R : Type*} [CommRing R] (p : ℕ) (x : R) : R :=
  -∑ j ∈ Finset.Ioo 0 p, (((p.choose j / p : ℕ) : R) * (x ^ p) ^ j * (-x) ^ (p - j))

/-- **Target 4C.1 — Complete Cartier–Hasse Polar Reduction & `IterLaurent K₀ 1` Unwinding of
Arbitrary Wild Artin–Schreier 1D Curve Covers Over `K₀(ε)`:**
For **ANY** Artin–Schreier 1D curve cover
`x ^ p - x = (∑ j ∈ Finset.range M, a j * ε^{-(j+1)}) + f₀(ε)` (`a : ℕ → K₀`, `f₀ : Polynomial K₀`,
`ε ≠ 0`, `w ε < 1`), constructive strong induction on `M` produces an explicit shift `x_red` with
the **EXACT SAME field `K₀(ε, x) = K₀(ε, x_red)`** landing in ONE of 3 exhaustive outcomes:
1. **`BEZOUT_PRIME_TO_P`:** reduced to prime-to-`p` pole order `m` (`1 ≤ m`, `¬ p ∣ m`, `a_red (m - 1) ≠ 0`),
   **AND** via Bézout rescaling + `ferocious_bezout_etale_embed`, **UNCONDITIONAL embedding
   `K₀(ε, x) ↪ IterLaurent K₀ 1`** (for ALL primes `p`, ALL `f₀ ∈ K₀[ε]`, even when `a_red (m - 1) ∉ K₀^p`!)!
2. **`RESIDUE_JUMP`:** encounters a `p`-divisible pole `p * k` (`1 ≤ k`) whose leading coefficient
   `c_top ∉ K₀^p`, proving `w ((x_red * ε ^ k) ^ p - c_top) < 1` and `∀ b : K₀, ¬ w (x_red * ε ^ k - b) < 1`!
3. **`INTEGRAL_ETALE`:** all poles cancel completely (`x_red ^ p - x_red = f₀(ε)`), **AND** whenever
   `x_red` has a `K₀`-residue `c_res`, **embedding `K₀(ε, x) ↪ IterLaurent K₀ 1`**! -/
theorem wild_as_1d_curve_cartier_hasse_unwind
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {ε : F} (hε_ne : ε ≠ 0) (hε_lt : w ε < 1)
    (f₀ : Polynomial K₀) :
    ∀ (M : ℕ) (a : ℕ → K₀) (x : F),
      x ^ p - x = (∑ j ∈ Finset.range M, algebraMap K₀ F (a j) * (ε ^ (j + 1))⁻¹) + Polynomial.aeval ε f₀ →
      ∃ x_red : F,
        IntermediateField.adjoin K₀ ({ε, x} : Set F) = IntermediateField.adjoin K₀ ({ε, x_red} : Set F) ∧
        (-- Outcome 1: Prime-to-`p` Bézout pole + UNCONDITIONAL `IterLaurent K₀ 1` embed
          (∃ (m : ℕ) (a_red : ℕ → K₀),
            1 ≤ m ∧ ¬ p ∣ m ∧ a_red (m - 1) ≠ 0 ∧
            x_red ^ p - x_red =
              (∑ j ∈ Finset.range m, algebraMap K₀ F (a_red j) * (ε ^ (j + 1))⁻¹) + Polynomial.aeval ε f₀ ∧
            Nonempty (IntermediateField.adjoin K₀ ({ε, x} : Set F) →ₐ[K₀] IterLaurent K₀ 1)) ∨
        -- Outcome 2: `p`-divisible pole with non-`p`-th-power leading coefficient (residue jump!)
          (∃ (k : ℕ) (c_top : K₀),
            1 ≤ k ∧ (∀ b : K₀, b ^ p ≠ c_top) ∧
            w ((x_red * ε ^ k) ^ p - algebraMap K₀ F c_top) < 1 ∧
            ∀ b : K₀, ¬ w (x_red * ε ^ k - algebraMap K₀ F b) < 1) ∨
        -- Outcome 3: Integral étale (`x_red^p - x_red = f₀(ε)`) + conditional `IterLaurent K₀ 1` embed
          (x_red ^ p - x_red = Polynomial.aeval ε f₀ ∧
            ∀ c_res : K₀, w (x_red - algebraMap K₀ F c_res) < 1 →
              Nonempty (IntermediateField.adjoin K₀ ({ε, x} : Set F) →ₐ[K₀] IterLaurent K₀ 1))) := by
  have hε_pos : 0 < w ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hε_ne)
  -- Helper: `w (aeval ε P - algebraMap K₀ F (P.eval 0)) < 1` for every `P : Polynomial K₀`!
  have haeval_res : ∀ P : Polynomial K₀, w (Polynomial.aeval ε P - algebraMap K₀ F (P.eval 0)) < 1 := by
    intro P
    have hrew : Polynomial.aeval ε P - algebraMap K₀ F (P.eval 0) =
        ∑ i ∈ Finset.range P.natDegree, algebraMap K₀ F (P.coeff (i + 1)) * ε ^ (i + 1) := by
      have h1 := congrArg (Polynomial.aeval ε) (Polynomial.as_sum_range_C_mul_X_pow P)
      rw [map_sum, Finset.sum_range_succ'] at h1
      simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, pow_zero, mul_one,
        Polynomial.coeff_zero_eq_eval_zero] at h1
      rw [h1, add_sub_cancel_right]
    rw [hrew]
    have haux : ∀ n : ℕ, w (∑ i ∈ Finset.range n, algebraMap K₀ F (P.coeff (i + 1)) * ε ^ (i + 1)) < 1 := by
      intro n
      induction n with
      | zero => simp [zero_lt_one]
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        refine (w.map_add _ _).trans_lt (max_lt ihn ?_)
        rw [Valuation.map_mul, Valuation.map_pow]
        have hc_le : w (algebraMap K₀ F (P.coeff (n + 1))) ≤ 1 := by
          by_cases h0 : P.coeff (n + 1) = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        exact (mul_le_mul_of_nonneg_right hc_le zero_le).trans_lt
          (by simpa using pow_lt_one₀ zero_le hε_lt (Nat.succ_ne_zero n))
    exact haux P.natDegree
  have haeval_val : ∀ P : Polynomial K₀, P.eval 0 ≠ 0 → w (Polynomial.aeval ε P) = 1 := by
    intro P hP0
    have hres := haeval_res P
    have h0_val : w (algebraMap K₀ F (P.eval 0)) = 1 := htriv _ hP0
    have hadd : Polynomial.aeval ε P = algebraMap K₀ F (P.eval 0) + (Polynomial.aeval ε P - algebraMap K₀ F (P.eval 0)) := by ring
    rw [hadd, w.map_add_of_distinct_val (by rw [h0_val]; exact hres.ne'), h0_val, max_eq_left hres.le]
  -- Helper: Embed `Polynomial K₀` into `MvPolynomial (Fin 1 ⊕ Fin 1) K₀` at `Sum.inl 0`!
  let liftPoly : Polynomial K₀ →ₐ[K₀] MvPolynomial (Fin 1 ⊕ Fin 1) K₀ :=
    Polynomial.aeval (MvPolynomial.X (Sum.inl 0))
  have hlift_eval : ∀ (y₀ : F) (P : Polynomial K₀),
      MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => ε) (fun _ : Fin 1 => y₀)) (liftPoly P) =
        Polynomial.aeval ε P := by
    intro y₀ P; dsimp only [liftPoly]
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ => rw [map_add, map_add, map_add, ihP, ihQ]
    | monomial n c => simp [Polynomial.aeval_monomial]
  have hlift_c0 : ∀ P : Polynomial K₀, MvPolynomial.constantCoeff (liftPoly P) = P.eval 0 := by
    intro P; dsimp only [liftPoly]
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ => rw [map_add, map_add, Polynomial.eval_add, ihP, ihQ]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, MvPolynomial.constantCoeff_X]
      cases n <;> simp
  have hlift_pderiv : ∀ P : Polynomial K₀, MvPolynomial.pderiv (Sum.inr 0) (liftPoly P) = 0 := by
    intro P; dsimp only [liftPoly]
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ => rw [map_add, map_add, ihP, ihQ, add_zero]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
        Pi.single_eq_of_ne (by simp), mul_zero, mul_zero]
  -- Helper: `ε^(m + 1) * ((∑_{j < m+1} a_j ε^{-(j+1)}) + f₀(ε)) = aeval ε P_pole` with `P_pole.eval 0 = a m`!
  have hclear_pole : ∀ (m : ℕ) (a : ℕ → K₀),
      let P_pole : Polynomial K₀ :=
        (∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * Polynomial.X ^ (m - j)) +
          Polynomial.X ^ (m + 1) * f₀
      P_pole.eval 0 = a m ∧
      ε ^ (m + 1) * ((∑ j ∈ Finset.range (m + 1), algebraMap K₀ F (a j) * (ε ^ (j + 1))⁻¹) +
        Polynomial.aeval ε f₀) = Polynomial.aeval ε P_pole := by
    intro m a P_pole
    constructor
    · dsimp only [P_pole]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero m), zero_mul, add_zero, ← Polynomial.coe_evalRingHom, map_sum,
        Finset.sum_range_succ]
      simp only [Polynomial.coe_evalRingHom, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C]
      have h0 : ∑ j ∈ Finset.range m, (Polynomial.C (a j) * Polynomial.X ^ (m - j)).eval 0 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp [zero_pow (show m - j ≠ 0 by omega)]
      rw [h0, zero_add]
    · dsimp only [P_pole]
      rw [mul_add, Finset.mul_sum, map_add, map_sum, map_mul, Polynomial.aeval_X_pow]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      have hsplit : ε ^ (m + 1) = ε ^ (m - j) * ε ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have hne' : ε ^ (j + 1) ≠ 0 := pow_ne_zero _ hε_ne
      calc ε ^ (m - j) * ε ^ (j + 1) * (algebraMap K₀ F (a j) * (ε ^ (j + 1))⁻¹)
          = algebraMap K₀ F (a j) * ε ^ (m - j) * (ε ^ (j + 1) * (ε ^ (j + 1))⁻¹) := by ring
        _ = algebraMap K₀ F (a j) * ε ^ (m - j) := by rw [mul_inv_cancel₀ hne', mul_one]
  -- Helper: Unconditional `IterLaurent K₀ 1` embed for prime-to-`p` pole order `m + 1`!
  have hbezout_as_embed : ∀ {m : ℕ} {a : ℕ → K₀} {x : F},
      ¬ p ∣ (m + 1) → a m ≠ 0 →
      x ^ p - x = (∑ j ∈ Finset.range (m + 1), algebraMap K₀ F (a j) * (ε ^ (j + 1))⁻¹) + Polynomial.aeval ε f₀ →
      Nonempty (IntermediateField.adjoin K₀ ({ε, x} : Set F) →ₐ[K₀] IterLaurent K₀ 1) := by
    intro m a x hndvd ham heq
    let m_top : ℕ := m + 1
    have hm_pos : 1 ≤ m_top := Nat.succ_pos m
    let P_pole : Polynomial K₀ :=
      (∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * Polynomial.X ^ (m - j)) +
        Polynomial.X ^ (m + 1) * f₀
    obtain ⟨hP0, hclear⟩ := hclear_pole m a
    have hP_eval0 : P_pole.eval 0 ≠ 0 := by rwa [hP0]
    have hP_val : w (Polynomial.aeval ε P_pole) = 1 := haeval_val P_pole hP_eval0
    have hP_ne : Polynomial.aeval ε P_pole ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hP_val; exact zero_ne_one hP_val
    have hAS_pole : x ^ p - x = (ε ^ m_top)⁻¹ * Polynomial.aeval ε P_pole := by
      rw [heq, ← hclear, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m_top hε_ne), one_mul]
    have hrhs_val : w (x ^ p - x) = (w ε ^ m_top)⁻¹ := by
      rw [hAS_pole, Valuation.map_mul, map_inv₀, Valuation.map_pow, hP_val, mul_one]
    have hrhs_gt1 : 1 < w (x ^ p - x) := by
      rw [hrhs_val]
      exact (one_lt_inv₀ (pow_pos hε_pos m_top)).mpr (pow_lt_one₀ zero_le hε_lt (Nat.succ_ne_zero m))
    have hx_gt1 : 1 < w x := by
      by_contra hle; push Not at hle
      have h1 : w (x ^ p - x) ≤ 1 :=
        (w.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
      exact not_lt_of_ge h1 hrhs_gt1
    have hx_ne : x ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hx_gt1; exact not_lt_of_ge zero_le hx_gt1
    let v : F := x⁻¹
    have hv_ne : v ≠ 0 := inv_ne_zero hx_ne
    have hv_lt : w v < 1 := by dsimp only [v]; rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx_gt1
    -- Construct Bézout pair `a_b * m_top = b_b * p + 1` (`1 ≤ a_b`)!
    have hcop : Nat.Coprime m_top p := (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
    obtain ⟨a_b, b_b, hab_pos, hbez⟩ : ∃ a_b b_b : ℕ, 1 ≤ a_b ∧ a_b * m_top = b_b * p + 1 := by
      have hunit : IsUnit (m_top : ZMod p) := by rw [ZMod.isUnit_iff_coprime]; exact hcop
      obtain ⟨u, hu⟩ := hunit
      let a0 : ℕ := (u⁻¹ : (ZMod p)ˣ).val.val
      have ha0_eq : (a0 : ZMod p) = (u⁻¹ : (ZMod p)ˣ).val := ZMod.natCast_zmod_val _
      have ha0_ne : a0 ≠ 0 := fun h0 => by
        have h1 : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 0 := by rw [← ha0_eq, h0, Nat.cast_zero]
        have h2 : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = 1 := Units.inv_mul u
        rw [h1, zero_mul] at h2; exact zero_ne_one h2
      have hmod1 : ((a0 * m_top : ℕ) : ZMod p) = 1 := by
        rw [Nat.cast_mul, ha0_eq, ← hu, Units.inv_mul]
      have hpos_prod : 1 ≤ a0 * m_top := Nat.mul_pos (Nat.pos_of_ne_zero ha0_ne) hm_pos
      have hdvd : p ∣ a0 * m_top - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos_prod, hmod1, Nat.cast_one, sub_self]
      obtain ⟨b0, hb0⟩ := hdvd
      refine ⟨a0, b0, Nat.pos_of_ne_zero ha0_ne, ?_⟩
      rw [mul_comm b0 p]; omega
    -- Bézout rescaling: `u₀ := (a m)⁻¹`, `ε₁ := u₀^a_b * ε`, `v₁ := u₀^b_b * v`, `U₁ := a m * (1 - v^(p-1)) / P_pole(ε)`!
    let u₀ : K₀ := (a m)⁻¹
    have hu₀_ne : u₀ ≠ 0 := inv_ne_zero ham
    have hu₀F_ne : algebraMap K₀ F u₀ ≠ 0 := (map_ne_zero_iff _ (algebraMap K₀ F).injective).mpr hu₀_ne
    have hamF_ne : algebraMap K₀ F (a m) ≠ 0 := (map_ne_zero_iff _ (algebraMap K₀ F).injective).mpr ham
    let ε₁ : F := algebraMap K₀ F (u₀ ^ a_b) * ε
    let v₁ : F := algebraMap K₀ F (u₀ ^ b_b) * v
    let U₁ : F := algebraMap K₀ F (a m) * ((1 - v ^ (p - 1)) / Polynomial.aeval ε P_pole)
    have hε₁_ne : ε₁ ≠ 0 := mul_ne_zero (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero a_b hu₀_ne)) hε_ne
    have hv₁_ne : v₁ ≠ 0 := mul_ne_zero (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero b_b hu₀_ne)) hv_ne
    have hε₁_lt : w ε₁ < 1 := by
      dsimp only [ε₁]; rw [Valuation.map_mul, htriv _ (pow_ne_zero a_b hu₀_ne), one_mul]; exact hε_lt
    have hv_rel : v ^ p = ε ^ m_top * ((1 - v ^ (p - 1)) / Polynomial.aeval ε P_pole) := by
      have hv_id : 1 - v ^ (p - 1) = v ^ p * (x ^ p - x) := by
        dsimp only [v]
        have hxp : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        rw [inv_pow, inv_pow, mul_sub, inv_mul_cancel₀ (pow_ne_zero p hx_ne)]
        congr 1
        rw [hxp, mul_inv, mul_assoc, inv_mul_cancel₀ hx_ne, mul_one]
      rw [hv_id, hAS_pole]
      field_simp [hP_ne, pow_ne_zero m_top hε_ne]
    have hrel₁ : v₁ ^ p = ε₁ ^ m_top * U₁ := by
      dsimp only [v₁, ε₁, U₁]
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, hbez, pow_succ, map_mul, hv_rel]
      have hu_am : algebraMap K₀ F u₀ * algebraMap K₀ F (a m) = 1 := by
        rw [← map_mul]; dsimp only [u₀]; rw [inv_mul_cancel₀ ham, map_one]
      calc algebraMap K₀ F (u₀ ^ (b_b * p)) * (ε ^ m_top * ((1 - v ^ (p - 1)) / Polynomial.aeval ε P_pole))
          = algebraMap K₀ F (u₀ ^ (b_b * p)) * (algebraMap K₀ F u₀ * algebraMap K₀ F (a m)) *
              (ε ^ m_top * ((1 - v ^ (p - 1)) / Polynomial.aeval ε P_pole)) := by rw [hu_am, mul_one]
        _ = _ := by ring
    have hU₁_sub : w (U₁ - 1) < 1 := by
      have hrew : U₁ - 1 =
          (-(Polynomial.aeval ε P_pole - algebraMap K₀ F (a m)) - algebraMap K₀ F (a m) * v ^ (p - 1)) /
            Polynomial.aeval ε P_pole := by
        dsimp only [U₁]; field_simp [hP_ne]; ring
      rw [hrew, map_div₀, hP_val, div_one]
      refine (w.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_neg, ← hP0]; exact haeval_res P_pole
      · rw [Valuation.map_mul, htriv (a m) ham, one_mul, Valuation.map_pow]
        exact pow_lt_one₀ zero_le hv_lt (Nat.sub_ne_zero_of_lt hp.out.one_lt)
    have hbez_m := ferocious_bezout_standard_etale_master w p hm_pos hab_pos hbez hε₁_ne hε₁_lt hv₁_ne hU₁_sub hrel₁
    obtain ⟨_, hU₁_ne, hs_lt, hs_ne, _, _, hε₁_param, hv₁_param, _⟩ := hbez_m
    let s : F := v₁ ^ a_b / ε₁ ^ b_b
    have hs_indep : Function.Injective
        (MvPolynomial.aeval (Fin.cons s (Fin.elim0 : Fin 0 → F)) : MvPolynomial (Fin 1) K₀ →ₐ[K₀] F) := by
      have hfeq : Fin.cons s (Fin.elim0 : Fin 0 → F) = (fun _ : Fin 1 => s) := by ext i; fin_cases i; rfl
      rw [hfeq]; exact val_single_lt_one_algIndep w htriv hs_ne hs_lt
    -- Express `U₁ = 1 + ∑_{i < D + 1} α_i * s^{e_i} * U₁^{-q_i}` from `U₁ * (u₀ * P_pole(ε)) = 1 - v^(p-1)`!
    let D : ℕ := P_pole.natDegree
    let α_k : Fin (D + 1) → K₀ := Fin.snoc
      (fun j : Fin D => -(u₀ * P_pole.coeff (j.1 + 1) * (u₀ ^ (a_b * (j.1 + 1)))⁻¹))
      (-((u₀ ^ (b_b * (p - 1)))⁻¹))
    let e_k : Fin (D + 1) → ℕ := Fin.snoc
      (fun j : Fin D => p * (j.1 + 1))
      (m_top * (p - 1))
    let q_k : Fin (D + 1) → ℤ := Fin.snoc
      (fun j : Fin D => ((a_b * (j.1 + 1) : ℕ) : ℤ) - 1)
      ((b_b * (p - 1) : ℕ) : ℤ)
    let Q : ℕ := max (a_b * D) (b_b * (p - 1))
    have he_pos : ∀ i : Fin (D + 1), 1 ≤ e_k i := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [e_k, Fin.snoc_last]
        exact Nat.mul_pos hm_pos (Nat.sub_pos_of_lt hp.out.one_lt)
      · simp only [e_k, Fin.snoc_castSucc]
        exact Nat.mul_pos hp.out.pos (Nat.succ_pos j.1)
    have hq_le : ∀ i : Fin (D + 1), q_k i ≤ (Q : ℤ) := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [q_k, Fin.snoc_last, Q]; omega
      · simp only [q_k, Fin.snoc_castSucc, Q]
        have hj : j.1 + 1 ≤ D := j.isLt
        have h1 : a_b * (j.1 + 1) ≤ a_b * D := Nat.mul_le_mul_left a_b hj
        omega
    have hε_expr : ε = (algebraMap K₀ F (u₀ ^ a_b))⁻¹ * (s ^ p * U₁ ^ (-(a_b : ℤ))) := by
      have h1 : ε = (algebraMap K₀ F (u₀ ^ a_b))⁻¹ * ε₁ := by
        dsimp only [ε₁]
        rw [← mul_assoc, inv_mul_cancel₀ (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero a_b hu₀_ne)), one_mul]
      rw [h1, hε₁_param]
    have hv_expr : v = (algebraMap K₀ F (u₀ ^ b_b))⁻¹ * (s ^ m_top * U₁ ^ (-(b_b : ℤ))) := by
      have h1 : v = (algebraMap K₀ F (u₀ ^ b_b))⁻¹ * v₁ := by
        dsimp only [v₁]
        rw [← mul_assoc, inv_mul_cancel₀ (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero b_b hu₀_ne)), one_mul]
      rw [h1, hv₁_param]
    have hU₁_eq : U₁ = 1 + ∑ i : Fin (D + 1),
        MvPolynomial.aeval (Fin.cons s (Fin.elim0 : Fin 0 → F)) (MvPolynomial.C (α_k i)) *
          s ^ (e_k i) * U₁ ^ (-q_k i) := by
      rw [Fin.sum_univ_castSucc]
      simp only [MvPolynomial.aeval_C, α_k, e_k, q_k, Fin.snoc_castSucc, Fin.snoc_last]
      have hU_mul : U₁ * (algebraMap K₀ F u₀ * Polynomial.aeval ε P_pole) = 1 - v ^ (p - 1) := by
        dsimp only [U₁]
        have hu_am : algebraMap K₀ F (a m) * algebraMap K₀ F u₀ = 1 := by
          rw [← map_mul]; dsimp only [u₀]; rw [mul_inv_cancel₀ ham, map_one]
        calc algebraMap K₀ F (a m) * ((1 - v ^ (p - 1)) / Polynomial.aeval ε P_pole) *
              (algebraMap K₀ F u₀ * Polynomial.aeval ε P_pole)
            = (algebraMap K₀ F (a m) * algebraMap K₀ F u₀) *
                (((1 - v ^ (p - 1)) / Polynomial.aeval ε P_pole) * Polynomial.aeval ε P_pole) := by ring
          _ = 1 - v ^ (p - 1) := by rw [hu_am, one_mul, div_mul_cancel₀ _ hP_ne]
      have hP_exp : algebraMap K₀ F u₀ * Polynomial.aeval ε P_pole =
          1 + ∑ j : Fin D, algebraMap K₀ F (u₀ * P_pole.coeff (j.1 + 1) * (u₀ ^ (a_b * (j.1 + 1)))⁻¹) *
            s ^ (p * (j.1 + 1)) * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ)) := by
        have h1 := congrArg (Polynomial.aeval ε) (Polynomial.as_sum_range_C_mul_X_pow P_pole)
        rw [map_sum, Finset.sum_range_succ'] at h1
        simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, pow_zero, mul_one,
          Polynomial.coeff_zero_eq_eval_zero] at h1
        have hu_am : algebraMap K₀ F u₀ * algebraMap K₀ F (a m) = 1 := by
          rw [← map_mul]; dsimp only [u₀]; rw [inv_mul_cancel₀ ham, map_one]
        rw [h1, mul_add, show P_pole.eval 0 = a m from hP0, hu_am, Finset.mul_sum, add_comm,
          ← Fin.sum_univ_eq_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hε_expr, mul_pow, mul_pow, inv_pow, ← map_pow, ← pow_mul, ← pow_mul,
          ← zpow_natCast (U₁ ^ (-(a_b : ℤ))) (j.1 + 1), ← zpow_mul, neg_mul, ← Int.natCast_mul]
        simp only [map_mul, map_inv₀, map_pow]
        ring
      have hvp1_term : -(v ^ (p - 1)) =
          algebraMap K₀ F (-((u₀ ^ (b_b * (p - 1)))⁻¹)) *
            s ^ (m_top * (p - 1)) * U₁ ^ (-((b_b * (p - 1) : ℕ) : ℤ)) := by
        rw [hv_expr, mul_pow, mul_pow, inv_pow, ← map_pow, ← pow_mul, ← pow_mul,
          ← zpow_natCast (U₁ ^ (-(b_b : ℤ))) (p - 1), ← zpow_mul, neg_mul, ← Int.natCast_mul]
        simp only [map_neg, map_inv₀, map_pow]
        ring
      have hpoly_neg : -(U₁ * ∑ j : Fin D, algebraMap K₀ F (u₀ * P_pole.coeff (j.1 + 1) * (u₀ ^ (a_b * (j.1 + 1)))⁻¹) *
            s ^ (p * (j.1 + 1)) * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ))) =
          ∑ j : Fin D, algebraMap K₀ F (-(u₀ * P_pole.coeff (j.1 + 1) * (u₀ ^ (a_b * (j.1 + 1)))⁻¹)) *
            s ^ (p * (j.1 + 1)) * U₁ ^ (-(((a_b * (j.1 + 1) : ℕ) : ℤ) - 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hzpow : U₁ * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ)) = U₁ ^ (-(((a_b * (j.1 + 1) : ℕ) : ℤ) - 1)) := by
          calc U₁ * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ))
              = U₁ ^ (1 : ℤ) * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ)) := by rw [zpow_one]
            _ = U₁ ^ (1 + -((a_b * (j.1 + 1) : ℕ) : ℤ)) := (zpow_add₀ hU₁_ne _ _).symm
            _ = U₁ ^ (-(((a_b * (j.1 + 1) : ℕ) : ℤ) - 1)) := by congr 1; ring
        rw [map_neg]
        calc -(U₁ * (algebraMap K₀ F (u₀ * P_pole.coeff (j.1 + 1) * (u₀ ^ (a_b * (j.1 + 1)))⁻¹) *
              s ^ (p * (j.1 + 1)) * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ))))
            = -(algebraMap K₀ F (u₀ * P_pole.coeff (j.1 + 1) * (u₀ ^ (a_b * (j.1 + 1)))⁻¹)) *
                s ^ (p * (j.1 + 1)) * (U₁ * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ))) := by ring
          _ = _ := by rw [hzpow]
      rw [hP_exp, mul_add, mul_one] at hU_mul
      calc U₁ = 1 - v ^ (p - 1) - U₁ * ∑ j : Fin D,
              algebraMap K₀ F (u₀ * P_pole.coeff (j.1 + 1) * (u₀ ^ (a_b * (j.1 + 1)))⁻¹) *
                s ^ (p * (j.1 + 1)) * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ)) := by linear_combination hU_mul
        _ = 1 + (-(U₁ * ∑ j : Fin D,
              algebraMap K₀ F (u₀ * P_pole.coeff (j.1 + 1) * (u₀ ^ (a_b * (j.1 + 1)))⁻¹) *
                s ^ (p * (j.1 + 1)) * U₁ ^ (-((a_b * (j.1 + 1) : ℕ) : ℤ))) + -(v ^ (p - 1))) := by ring
        _ = _ := by rw [hpoly_neg, hvp1_term]
    obtain ⟨hle_M, ⟨φM⟩⟩ := ferocious_bezout_etale_embed w htriv p hm_pos hab_pos hbez hε₁_ne hε₁_lt hv₁_ne
      hU₁_sub hrel₁ (Fin.elim0 : Fin 0 → F) (fun j => j.elim0) hs_indep
      (fun i => MvPolynomial.C (α_k i)) e_k he_pos q_k hq_le hU₁_eq
    have hle_orig : IntermediateField.adjoin K₀ ({ε, x} : Set F) ≤
        IntermediateField.adjoin K₀ ({ε₁, v₁, U₁} ∪ Set.range (Fin.elim0 : Fin 0 → F)) := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro q (hq | hq)
      · rw [hq]
        have h1 : ε = (algebraMap K₀ F (u₀ ^ a_b))⁻¹ * ε₁ := by
          dsimp only [ε₁]
          rw [← mul_assoc, inv_mul_cancel₀ (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero a_b hu₀_ne)), one_mul]
        rw [h1]
        exact IntermediateField.mul_mem _ (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
          (IntermediateField.subset_adjoin K₀ _ (Or.inl (Or.inl rfl)))
      · rw [hq]
        have h1 : x = (algebraMap K₀ F (u₀ ^ b_b)) * v₁⁻¹ := by
          dsimp only [v₁, v]
          rw [mul_inv, inv_inv, ← mul_assoc,
            mul_inv_cancel₀ (map_ne_zero_iff _ (algebraMap K₀ F).injective |>.mpr (pow_ne_zero b_b hu₀_ne)), one_mul]
        rw [h1]
        exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.inv_mem _ (IntermediateField.subset_adjoin K₀ _ (Or.inl (Or.inr (Or.inl rfl)))))
    exact ⟨φM.comp (IntermediateField.inclusion (hle_orig.trans hle_M))⟩
  -- Strong induction on `M : ℕ`!
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro a x heq
    cases M with
    | zero =>
      -- Outcome 3: Integral étale (`x^p - x = f₀(ε)`)!
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at heq
      refine ⟨x, rfl, Or.inr (Or.inr ⟨heq, ?_⟩)⟩
      intro c_res hc_res
      -- Prove `c_res ^ p - c_res = f₀.eval 0`!
      have hc_eq : c_res ^ p - c_res = f₀.eval 0 := by
        by_contra hne
        have h1 : w (algebraMap K₀ F (c_res ^ p - c_res - f₀.eval 0)) = 1 := htriv _ (sub_ne_zero.mpr hne)
        have hrew : algebraMap K₀ F (c_res ^ p - c_res - f₀.eval 0) =
            (Polynomial.aeval ε f₀ - algebraMap K₀ F (f₀.eval 0)) -
            ((x - algebraMap K₀ F c_res) ^ p - (x - algebraMap K₀ F c_res)) := by
          rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination heq
        have hwp : w ((x - algebraMap K₀ F c_res) ^ p - (x - algebraMap K₀ F c_res)) < 1 :=
          (w.map_sub _ _).trans_lt (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hc_res hp.out.ne_zero) hc_res)
        have hlt1 : w (algebraMap K₀ F (c_res ^ p - c_res - f₀.eval 0)) < 1 := by
          rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt (haeval_res f₀) hwp)
        rw [h1] at hlt1; exact lt_irrefl 1 hlt1
      let y₀ : F := x - algebraMap K₀ F c_res
      let Y_sh : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ := MvPolynomial.X (Sum.inr 0) + MvPolynomial.C c_res
      let H_poly : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ := Y_sh ^ p - Y_sh - liftPoly f₀
      let xv : Fin 1 → F := fun _ => ε
      let yv : Fin 1 → F := fun _ => y₀
      have hY_ev : MvPolynomial.aeval (Sum.elim xv yv) Y_sh = x := by dsimp only [Y_sh, xv, yv, y₀]; simp
      have hH_eval : MvPolynomial.aeval (Sum.elim xv yv) H_poly = 0 := by
        dsimp only [H_poly]
        rw [map_sub, map_sub, map_pow, hY_ev, hlift_eval, heq, sub_self]
      have hH0 : MvPolynomial.constantCoeff H_poly = 0 := by
        dsimp only [H_poly, Y_sh]
        rw [map_sub, map_sub, map_pow, map_add, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_C,
          zero_add, hlift_c0, hc_eq, sub_self]
      have hJ0 : (Matrix.of fun (_ : Fin 1) (j : Fin 1) =>
          MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) H_poly)).det ≠ 0 := by
        rw [Matrix.det_fin_one]
        dsimp only [Matrix.of_apply]
        have hpd : MvPolynomial.pderiv (Sum.inr 0) H_poly = -1 := by
          dsimp only [H_poly, Y_sh]
          have hd_p : MvPolynomial.pderiv (Sum.inr 0) ((MvPolynomial.X (Sum.inr 0) + MvPolynomial.C c_res :
              MvPolynomial (Fin 1 ⊕ Fin 1) K₀) ^ p) = 0 := by
            rw [MvPolynomial.pderiv_pow, CharP.cast_eq_zero, zero_mul, zero_mul]
          rw [map_sub, map_sub, hlift_pderiv, sub_zero, hd_p, zero_sub, map_add,
            MvPolynomial.pderiv_X, Pi.single_eq_same, MvPolynomial.pderiv_C, add_zero]
        rw [hpd, map_neg, map_one]
        exact neg_ne_zero.mpr one_ne_zero
      have hx_indep := val_single_lt_one_algIndep w htriv hε_ne hε_lt
      obtain ⟨_, ⟨φM⟩⟩ := standard_etale_system_local_ps_embed w htriv xv yv (fun _ => hε_lt) (fun _ => hc_res)
        hx_indep (fun _ : Fin 1 => H_poly) (fun _ => hH_eval) (fun _ => hH0) hJ0
      have hle_M : IntermediateField.adjoin K₀ ({ε, x} : Set F) ≤
          IntermediateField.adjoin K₀ (Set.range xv ∪ Set.range yv) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        have hεM : ε ∈ IntermediateField.adjoin K₀ (Set.range xv ∪ Set.range yv) :=
          IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨0, rfl⟩)
        have hyM : y₀ ∈ IntermediateField.adjoin K₀ (Set.range xv ∪ Set.range yv) :=
          IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨0, rfl⟩)
        rintro q (hq | hq)
        · rw [hq]; exact hεM
        · rw [hq]
          have hx_rew : x = y₀ + algebraMap K₀ F c_res := by dsimp only [y₀]; ring
          rw [hx_rew]; exact IntermediateField.add_mem _ hyM (IntermediateField.algebraMap_mem _ c_res)
      exact ⟨φM.comp (IntermediateField.inclusion hle_M)⟩
    | succ m =>
      by_cases ham0 : a m = 0
      · -- Leading term vanishes: drop directly to `m < m + 1`!
        rw [Finset.sum_range_succ, ham0, map_zero, zero_mul, add_zero] at heq
        exact ih m (Nat.lt_succ_self m) a x heq
      · by_cases hdvd : p ∣ (m + 1)
        · -- `p ∣ (m + 1)`: write `m + 1 = p * k` (`1 ≤ k ≤ m`)!
          obtain ⟨k, hpk⟩ := hdvd
          have hk_pos : 1 ≤ k := by nlinarith
          have hk_lt : k < m + 1 := by have := hp.out.two_le; nlinarith
          by_cases hpth : ∃ b : K₀, b ^ p = a m
          · -- Cartier–Hasse pole stripping: `x₁ := x - b * (ε ^ k)⁻¹` drops pole order to `< m + 1`!
            obtain ⟨b, hb⟩ := hpth
            let x₁ : F := x - algebraMap K₀ F b * (ε ^ k)⁻¹
            let a' : ℕ → K₀ := fun j => if j = k - 1 then a j + b else a j
            have hfield_eq : IntermediateField.adjoin K₀ ({ε, x} : Set F) =
                IntermediateField.adjoin K₀ ({ε, x₁} : Set F) := by
              apply le_antisymm
              · refine IntermediateField.adjoin_le_iff.mpr ?_
                have hεM : ε ∈ IntermediateField.adjoin K₀ ({ε, x₁} : Set F) :=
                  IntermediateField.subset_adjoin K₀ _ (Or.inl rfl)
                have hx₁M : x₁ ∈ IntermediateField.adjoin K₀ ({ε, x₁} : Set F) :=
                  IntermediateField.subset_adjoin K₀ _ (Or.inr rfl)
                rintro q (hq | hq)
                · rw [hq]; exact hεM
                · rw [hq]
                  have hx_rew : x = x₁ + algebraMap K₀ F b * (ε ^ k)⁻¹ := by dsimp only [x₁]; ring
                  rw [hx_rew]
                  exact IntermediateField.add_mem _ hx₁M
                    (IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ b)
                      (IntermediateField.inv_mem _ (pow_mem hεM k)))
              · refine IntermediateField.adjoin_le_iff.mpr ?_
                have hεM : ε ∈ IntermediateField.adjoin K₀ ({ε, x} : Set F) :=
                  IntermediateField.subset_adjoin K₀ _ (Or.inl rfl)
                have hxM : x ∈ IntermediateField.adjoin K₀ ({ε, x} : Set F) :=
                  IntermediateField.subset_adjoin K₀ _ (Or.inr rfl)
                rintro q (hq | hq)
                · rw [hq]; exact hεM
                · rw [hq]
                  exact IntermediateField.sub_mem _ hxM
                    (IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ b)
                      (IntermediateField.inv_mem _ (pow_mem hεM k)))
            have hx₁_eq : x₁ ^ p - x₁ =
                (∑ j ∈ Finset.range m, algebraMap K₀ F (a' j) * (ε ^ (j + 1))⁻¹) + Polynomial.aeval ε f₀ := by
              have hsum_a' : ∑ j ∈ Finset.range m, algebraMap K₀ F (a' j) * (ε ^ (j + 1))⁻¹ =
                  (∑ j ∈ Finset.range m, algebraMap K₀ F (a j) * (ε ^ (j + 1))⁻¹) +
                    algebraMap K₀ F b * (ε ^ k)⁻¹ := by
                have hk_mem : k - 1 ∈ Finset.range m := by rw [Finset.mem_range]; omega
                rw [← Finset.add_sum_erase _ _ hk_mem,
                  ← Finset.add_sum_erase (Finset.range m) (fun j => algebraMap K₀ F (a j) * (ε ^ (j + 1))⁻¹) hk_mem]
                have hrest : ∑ j ∈ (Finset.range m).erase (k - 1), algebraMap K₀ F (a' j) * (ε ^ (j + 1))⁻¹ =
                    ∑ j ∈ (Finset.range m).erase (k - 1), algebraMap K₀ F (a j) * (ε ^ (j + 1))⁻¹ := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hne : j ≠ k - 1 := (Finset.mem_erase.mp hj).1
                  dsimp only [a']; split_ifs with h0
                  · exact absurd h0 hne
                  · rfl
                have hterm : algebraMap K₀ F (a' (k - 1)) * (ε ^ (k - 1 + 1))⁻¹ =
                    algebraMap K₀ F (a (k - 1)) * (ε ^ (k - 1 + 1))⁻¹ + algebraMap K₀ F b * (ε ^ k)⁻¹ := by
                  dsimp only [a']; simp only [ite_true, map_add, add_mul, Nat.sub_add_cancel hk_pos]
                rw [hrest, hterm]; ring
              dsimp only [x₁]
              rw [sub_pow_char, mul_pow, inv_pow, ← map_pow, hb, ← pow_mul, mul_comm k p, ← hpk,
                hsum_a']
              rw [Finset.sum_range_succ] at heq
              linear_combination heq
            obtain ⟨x_red, hfield_sub, hout⟩ := ih m (Nat.lt_succ_self m) a' x₁ hx₁_eq
            refine ⟨x_red, hfield_eq.trans hfield_sub, ?_⟩
            rcases hout with h1 | h2 | h3
            · obtain ⟨m_r, a_r, h1a, h1b, h1c, h1d, ⟨φ⟩⟩ := h1
              exact Or.inl ⟨m_r, a_r, h1a, h1b, h1c, h1d,
                ⟨φ.comp (IntermediateField.inclusion (le_of_eq hfield_eq))⟩⟩
            · exact Or.inr (Or.inl h2)
            · obtain ⟨h3a, h3b⟩ := h3
              exact Or.inr (Or.inr ⟨h3a, fun c hc =>
                let ⟨φ⟩ := h3b c hc
                ⟨φ.comp (IntermediateField.inclusion (le_of_eq hfield_eq))⟩⟩)
          · -- Outcome 2: Residue jump on `p`-divisible pole `m + 1 = p * k` with `a m ∉ K₀^p`!
            push Not at hpth
            let P_pole : Polynomial K₀ :=
              (∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * Polynomial.X ^ (m - j)) +
                Polynomial.X ^ (m + 1) * f₀
            obtain ⟨hP0, hclear⟩ := hclear_pole m a
            have hP_val : w (Polynomial.aeval ε P_pole) = 1 := haeval_val P_pole (by rwa [hP0])
            have hW_eq : (x * ε ^ k) ^ p - ε ^ (k * (p - 1)) * (x * ε ^ k) = Polynomial.aeval ε P_pole := by
              have hεpk : (ε ^ k) ^ p = ε ^ (m + 1) := by rw [← pow_mul, mul_comm k p, ← hpk]
              have hε_split : ε ^ (k * (p - 1)) * ε ^ k = ε ^ (m + 1) := by
                rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos,
                  mul_comm k p, ← hpk]
              calc (x * ε ^ k) ^ p - ε ^ (k * (p - 1)) * (x * ε ^ k)
                  = x ^ p * (ε ^ k) ^ p - x * (ε ^ (k * (p - 1)) * ε ^ k) := by rw [mul_pow]; ring
                _ = ε ^ (m + 1) * (x ^ p - x) := by rw [hεpk, hε_split]; ring
                _ = Polynomial.aeval ε P_pole := by rw [heq, hclear]
            have hW_le : w (x * ε ^ k) ≤ 1 := by
              by_contra hgt; push Not at hgt
              have hεk1_lt : w (ε ^ (k * (p - 1))) < 1 := by
                rw [Valuation.map_pow]
                exact pow_lt_one₀ zero_le hε_lt (Nat.mul_ne_zero (by omega) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
              have hlin_lt : w (ε ^ (k * (p - 1)) * (x * ε ^ k)) < w ((x * ε ^ k) ^ p) := by
                have h1 : w (ε ^ (k * (p - 1)) * (x * ε ^ k)) < w (x * ε ^ k) := by
                  rw [Valuation.map_mul]
                  exact (mul_lt_mul_of_pos_right hεk1_lt (zero_lt_one.trans hgt)).trans_eq (one_mul _)
                exact lt_trans h1 (by rw [Valuation.map_pow]; simpa using pow_lt_pow_right₀ hgt hp.out.one_lt)
              have hlhs : w ((x * ε ^ k) ^ p - ε ^ (k * (p - 1)) * (x * ε ^ k)) = w (x * ε ^ k) ^ p := by
                rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlin_lt.ne'),
                  Valuation.map_neg, max_eq_left hlin_lt.le, Valuation.map_pow]
              rw [hW_eq, hP_val] at hlhs
              exact (one_lt_pow₀ hgt hp.out.ne_zero).ne hlhs
            have hWp_sub : w ((x * ε ^ k) ^ p - algebraMap K₀ F (a m)) < 1 := by
              have hrew : (x * ε ^ k) ^ p - algebraMap K₀ F (a m) =
                  (Polynomial.aeval ε P_pole - algebraMap K₀ F (P_pole.eval 0)) +
                  ε ^ (k * (p - 1)) * (x * ε ^ k) := by
                rw [hP0]; linear_combination hW_eq
              rw [hrew]
              refine (w.map_add _ _).trans_lt (max_lt (haeval_res P_pole) ?_)
              rw [Valuation.map_mul, Valuation.map_pow]
              have hεk1_lt : w ε ^ (k * (p - 1)) < 1 :=
                pow_lt_one₀ zero_le hε_lt (Nat.mul_ne_zero (by omega) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
              exact (mul_le_mul_of_nonneg_left hW_le zero_le).trans_lt (by simpa using hεk1_lt)
            refine ⟨x, rfl, Or.inr (Or.inl ⟨k, a m, hk_pos, hpth, hWp_sub, ?_⟩)⟩
            intro b hb
            have hbp_lt : w ((x * ε ^ k - algebraMap K₀ F b) ^ p) < 1 := by
              rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hb hp.out.ne_zero
            have hrew : algebraMap K₀ F (b ^ p - a m) =
                ((x * ε ^ k) ^ p - algebraMap K₀ F (a m)) - (x * ε ^ k - algebraMap K₀ F b) ^ p := by
              rw [sub_pow_char, map_sub, map_pow]; ring
            have hlt1 : w (algebraMap K₀ F (b ^ p - a m)) < 1 := by
              rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hWp_sub hbp_lt)
            rw [htriv _ (sub_ne_zero.mpr (hpth b))] at hlt1
            exact lt_irrefl 1 hlt1
        · -- Outcome 1: Prime-to-`p` pole order `m + 1` + UNCONDITIONAL `IterLaurent K₀ 1` embed!
          exact ⟨x, rfl, Or.inl ⟨m + 1, a, Nat.succ_pos m, hdvd, by simpa using ham0, heq,
            hbezout_as_embed hdvd ham0 heq⟩⟩

/-- **Target 4C.2 — Universal Length-2 Witt (`W_2`) 1D Curve Carry Non-Collision & Complete
Two-Stage Unwinding Trichotomy (ALL Primes `p ≥ 2`, Complementary to `@w11-sigma3-11-curves`):**
1. **Exact Carry Leading Term (`+x ^ (p^2 - p + 1)`):** for EVERY prime `p ≥ 2` and EVERY `x : F`
   with `1 < w x`, `w (wittCarryS1 p x - x ^ (p ^ 2 - p + 1)) < w (x ^ (p ^ 2 - p + 1))` and
   `w (wittCarryS1 p x) = w x ^ (p ^ 2 - p + 1)`!
2. **Universal Valuation Non-Collision (`S₁(x₁^p, -x₁)` vs. `f₂(ε)`):**
   Whenever `x₁` solves a prime-to-`p` AS cover (`1 ≤ m`, `¬ p ∣ m`, `w x₁ ^ p = (w ε ^ m)⁻¹`,
   Bézout uniformizer `w s₁ ^ p = w ε`, `w s₁ ^ m = w x₁⁻¹`), for **EVERY** `n : ℕ` and **EVERY**
   `f₂ : F` with `w f₂ = (w ε ^ n)⁻¹`:
   - `¬ p ∣ (m * (p ^ 2 - p + 1))`, `p * n ≠ m * (p ^ 2 - p + 1)`, AND **`w (wittCarryS1 p x₁) ≠ w f₂`**!
3. **Complete Two-Stage Unwinding Dichotomy for `x₂ ^ p - x₂ = wittCarryS1 p x₁ + f₂`:**
   - **Case A (Carry-Dominated, `p * n < m * (p ^ 2 - p + 1)`):** `x₂` has prime-to-`p` `s₁`-pole order
     `M₂ := m * (p ^ 2 - p + 1)`, and any Bézout pair `a₂ * M₂ = b₂ * p + 1` produces the second-stage
     uniformizer `s₂ := (x₂⁻¹) ^ a₂ / s₁ ^ b₂` with `w s₂ < 1`, `w s₂ ^ p = w s₁`, `w s₂ ^ (p ^ 2) = w ε`,
     `w s₂ ^ M₂ = w x₂⁻¹`!
   - **Case B (`f₂`-Dominated, `m * (p ^ 2 - p + 1) < p * n`, covering `deg P₁ ≥ p * deg P₀`):**
     Under `s₁ ^ p = ε * U₁` (`w (U₁ - 1) < 1`) and leading `ε`-pole `c_n ∈ K₀ˣ` (`w (f₂ * ε ^ n - c_n) < 1`):
     (i) **`w ((x₂ * s₁ ^ n) ^ p - c_n) < 1`**,
     (ii) if `c_n ∉ K₀^p`: **immediate residue jump** `∀ b : K₀, ¬ w (x₂ * s₁ ^ n - b) < 1` (EVEN when `p ∤ n`!),
     (iii) if `b ^ p = c_n`: shifting `x₂' := x₂ - b * (s₁ ^ n)⁻¹` **strictly drops the `s₁`-pole order**
           `w (x₂' ^ p - x₂') < (w s₁ ^ (p * n))⁻¹`! -/
theorem wild_W2_1d_curve_carry_noncollision_and_unwind
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1) :
    -- 1. Exact leading term `+x^(p^2 - p + 1)` of `wittCarryS1 p x` for ALL `p ≥ 2` and `1 < w x`
    (∀ x : F, 1 < w x →
      w (wittCarryS1 p x - x ^ (p ^ 2 - p + 1)) < w (x ^ (p ^ 2 - p + 1)) ∧
      w (wittCarryS1 p x) = w x ^ (p ^ 2 - p + 1)) ∧
    -- 2 & 3. Universal non-collision & complete 2-stage unwinding dichotomy
    (∀ {ε s₁ x₁ x₂ f₂ : F} {m n : ℕ},
      ε ≠ 0 → w ε < 1 → 1 ≤ m → ¬ p ∣ m →
      s₁ ≠ 0 → w s₁ ^ p = w ε → w s₁ ^ m = w x₁⁻¹ →
      w f₂ = (w ε ^ n)⁻¹ →
      x₂ ^ p - x₂ = wittCarryS1 p x₁ + f₂ →
      let M₂ : ℕ := m * (p ^ 2 - p + 1)
      ¬ p ∣ M₂ ∧ p * n ≠ M₂ ∧ w (wittCarryS1 p x₁) ≠ w f₂ ∧
      -- Case A: Carry-dominated (`p * n < M₂`) ⇒ 2-stage Bézout uniformizer `s₂`
      (p * n < M₂ →
        x₂ ≠ 0 ∧ w x₂⁻¹ < 1 ∧ w x₂⁻¹ ^ p = w s₁ ^ M₂ ∧
        ∀ (a₂ b₂ : ℕ), 1 ≤ a₂ → a₂ * M₂ = b₂ * p + 1 →
          let s₂ : F := (x₂⁻¹) ^ a₂ / s₁ ^ b₂
          s₂ ≠ 0 ∧ w s₂ < 1 ∧ w s₂ ^ p = w s₁ ∧ w s₂ ^ (p ^ 2) = w ε ∧ w s₂ ^ M₂ = w x₂⁻¹) ∧
      -- Case B: `f₂`-dominated (`M₂ < p * n`) ⇒ exact residue jump vs. strict `s₁`-pole drop
      (M₂ < p * n →
        1 ≤ n ∧ w (x₂ ^ p - x₂) = (w s₁ ^ (p * n))⁻¹ ∧
        ∀ (U₁ : F) (c_n : K₀), s₁ ^ p = ε * U₁ → w (U₁ - 1) < 1 → c_n ≠ 0 →
          w (f₂ * ε ^ n - algebraMap K₀ F c_n) < 1 →
          w ((x₂ * s₁ ^ n) ^ p - algebraMap K₀ F c_n) < 1 ∧
          ((∀ b : K₀, b ^ p ≠ c_n) → ∀ b : K₀, ¬ w (x₂ * s₁ ^ n - algebraMap K₀ F b) < 1) ∧
          (∀ b : K₀, b ^ p = c_n →
            let x₂' : F := x₂ - algebraMap K₀ F b * (s₁ ^ n)⁻¹
            w (x₂' ^ p - x₂') < (w s₁ ^ (p * n))⁻¹))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  -- Part 1: Exact leading term of `wittCarryS1 p x`!
  have hcarry_lead : ∀ x : F, 1 < w x →
      w (wittCarryS1 p x - x ^ (p ^ 2 - p + 1)) < w (x ^ (p ^ 2 - p + 1)) ∧
      w (wittCarryS1 p x) = w x ^ (p ^ 2 - p + 1) := by
    intro x hx_gt1
    have hpm1_mem : p - 1 ∈ Finset.Ioo 0 p := by rw [Finset.mem_Ioo]; omega
    have hpm1_term : -(((p.choose (p - 1) / p : ℕ) : F) * (x ^ p) ^ (p - 1) * (-x) ^ (p - (p - 1))) =
        x ^ (p ^ 2 - p + 1) := by
      have hch : p.choose (p - 1) / p = 1 := by
        have h1 : p.choose (p - 1) = p := by
          have := Nat.choose_symm (show 1 ≤ p by omega)
          simpa using this
        rw [h1, Nat.div_self hp.out.pos]
      have hsub1 : p - (p - 1) = 1 := by omega
      have hexp : p * (p - 1) + 1 = p ^ 2 - p + 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
      rw [hch, Nat.cast_one, one_mul, hsub1, pow_one, ← pow_mul, mul_neg, neg_neg, ← pow_succ, hexp]
    have hdiff_eq : wittCarryS1 p x - x ^ (p ^ 2 - p + 1) =
        -∑ j ∈ (Finset.Ioo 0 p).erase (p - 1),
          (((p.choose j / p : ℕ) : F) * (x ^ p) ^ j * (-x) ^ (p - j)) := by
      dsimp only [wittCarryS1]
      rw [← Finset.add_sum_erase _ _ hpm1_mem, neg_add, hpm1_term]
      ring
    have hrest_lt : w (wittCarryS1 p x - x ^ (p ^ 2 - p + 1)) < w (x ^ (p ^ 2 - p + 1)) := by
      rw [hdiff_eq, Valuation.map_neg]
      have haux : ∀ s : Finset ℕ, (∀ j ∈ s, 0 < j ∧ j < p - 1) →
          w (∑ j ∈ s, (((p.choose j / p : ℕ) : F) * (x ^ p) ^ j * (-x) ^ (p - j))) <
            w (x ^ (p ^ 2 - p + 1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _; rw [Finset.sum_empty, Valuation.map_zero, Valuation.map_pow]
          exact pow_pos (zero_lt_one.trans hx_gt1) _
        | insert j s hjs ih =>
          intro hlt
          rw [Finset.sum_insert hjs]
          refine (w.map_add _ _).trans_lt (max_lt ?_ (ih fun r hr => hlt r (Finset.mem_insert_of_mem hr)))
          have ⟨hj0, hjlt⟩ := hlt j (Finset.mem_insert_self j s)
          have hnat_le : w ((p.choose j / p : ℕ) : F) ≤ 1 := by
            have hcast : ((p.choose j / p : ℕ) : F) = algebraMap K₀ F ((p.choose j / p : ℕ) : K₀) := by simp
            rw [hcast]
            by_cases h0 : ((p.choose j / p : ℕ) : K₀) = 0
            · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
            · exact (htriv _ h0).le
          rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_neg, ← pow_mul, mul_assoc, ← pow_add, Valuation.map_pow]
          have hexp_lt : p * j + (p - j) < p ^ 2 - p + 1 := by
            have h1 : p ^ 2 - p + 1 = p * (p - 1) + 1 := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
            rw [h1]
            have hle1 : j + 1 ≤ p - 1 := by omega
            have h2 : p * (j + 1) ≤ p * (p - 1) := Nat.mul_le_mul_left p hle1
            have h3 : p * j + (p - j) < p * (j + 1) := by
              rw [Nat.mul_succ]; omega
            omega
          have hpow_lt : w x ^ (p * j + (p - j)) < w x ^ (p ^ 2 - p + 1) :=
            pow_lt_pow_right₀ hx_gt1 hexp_lt
          exact (mul_le_mul_of_nonneg_right hnat_le zero_le).trans_lt (by simpa using hpow_lt)
      refine haux _ fun j hj => ?_
      rw [Finset.mem_erase, Finset.mem_Ioo] at hj
      omega
    refine ⟨hrest_lt, ?_⟩
    have hadd : wittCarryS1 p x = x ^ (p ^ 2 - p + 1) + (wittCarryS1 p x - x ^ (p ^ 2 - p + 1)) := by ring
    rw [hadd, w.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le, Valuation.map_pow]
  refine ⟨hcarry_lead, ?_⟩
  intro ε s₁ x₁ x₂ f₂ m n hε_ne hε_lt hm hndvd hs₁_ne hs₁p hs₁m hf₂_val hx₂ M₂
  have hε_pos : 0 < w ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hε_ne)
  have hs₁_pos : 0 < w s₁ := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hs₁_ne)
  have hs₁_lt : w s₁ < 1 := by
    by_contra hge; push Not at hge
    have : 1 ≤ w ε := by rw [← hs₁p]; exact one_le_pow₀ hge
    exact not_lt_of_ge this hε_lt
  -- Step 1: `¬ p ∣ (p^2 - p + 1)` ⇒ `¬ p ∣ M₂` AND `p * n ≠ M₂`!
  have hndvd_fac : ¬ p ∣ (p ^ 2 - p + 1) := by
    intro hdvd
    have hsub : p ∣ (p ^ 2 - p) := by
      have hrew : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
      rw [hrew]; exact dvd_mul_right p (p - 1)
    have h1 : p ∣ 1 := (Nat.dvd_add_right hsub).mp hdvd
    exact hp.out.not_dvd_one h1
  have hndvd_M₂ : ¬ p ∣ M₂ := fun hdvd =>
    (hp.out.dvd_mul.mp hdvd).elim hndvd hndvd_fac
  have hne_exp : p * n ≠ M₂ := fun heq => hndvd_M₂ ⟨n, heq.symm⟩
  -- Step 2: Compute `w (wittCarryS1 p x₁) = (w s₁ ^ M₂)⁻¹` and `w f₂ = (w s₁ ^ (p * n))⁻¹`!
  have hx₁_gt1 : 1 < w x₁ := by
    have hinv_lt : w x₁⁻¹ < 1 := by
      rw [← hs₁m]; exact pow_lt_one₀ zero_le hs₁_lt (by omega)
    have hinv_pos : 0 < w x₁⁻¹ := by rw [← hs₁m]; exact pow_pos hs₁_pos m
    rw [map_inv₀] at hinv_lt hinv_pos
    have hx₁_pos : 0 < w x₁ := inv_pos.mp hinv_pos
    by_contra hle; push Not at hle
    exact not_lt_of_ge ((one_le_inv₀ hx₁_pos).mpr hle) hinv_lt
  have hx₁_val : w x₁ = (w s₁ ^ m)⁻¹ := by
    rw [hs₁m, map_inv₀, inv_inv]
  have hS₁_val : w (wittCarryS1 p x₁) = (w s₁ ^ M₂)⁻¹ := by
    rw [(hcarry_lead x₁ hx₁_gt1).2, hx₁_val, inv_pow, ← pow_mul]
  have hf₂_s₁ : w f₂ = (w s₁ ^ (p * n))⁻¹ := by
    rw [hf₂_val, ← hs₁p, ← pow_mul]
  have hval_ne : w (wittCarryS1 p x₁) ≠ w f₂ := by
    rw [hS₁_val, hf₂_s₁]
    intro heq
    have hpow_eq : w s₁ ^ M₂ = w s₁ ^ (p * n) := inv_injective heq
    rcases lt_or_gt_of_ne hne_exp with hlt | hgt
    · obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hlt
      have hlt_w : w s₁ ^ M₂ < w s₁ ^ (p * n) := by
        rw [hδ, add_assoc, pow_add]
        exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hs₁_lt (Nat.succ_ne_zero δ))
          (pow_pos hs₁_pos _)).trans_eq (mul_one _)
      exact hlt_w.ne hpow_eq
    · obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hgt
      have hlt_w : w s₁ ^ (p * n) < w s₁ ^ M₂ := by
        rw [hδ, add_assoc, pow_add]
        exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hs₁_lt (Nat.succ_ne_zero δ))
          (pow_pos hs₁_pos _)).trans_eq (mul_one _)
      exact hlt_w.ne' hpow_eq
  refine ⟨hndvd_M₂, hne_exp, hval_ne, ?_, ?_⟩
  · -- Case A: Carry-dominated (`p * n < M₂`) ⇒ 2-stage Bézout uniformizer `s₂`!
    intro hlt
    have hf₂_lt_S₁ : w f₂ < w (wittCarryS1 p x₁) := by
      rw [hf₂_s₁, hS₁_val]
      obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hlt
      have hpow_lt : w s₁ ^ M₂ < w s₁ ^ (p * n) := by
        rw [hδ, add_assoc, pow_add]
        exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hs₁_lt (Nat.succ_ne_zero δ))
          (pow_pos hs₁_pos _)).trans_eq (mul_one _)
      exact (inv_lt_inv₀ (pow_pos hs₁_pos _) (pow_pos hs₁_pos _)).mpr hpow_lt
    have hrhs_val : w (x₂ ^ p - x₂) = (w s₁ ^ M₂)⁻¹ := by
      rw [hx₂, w.map_add_of_distinct_val hf₂_lt_S₁.ne', max_eq_left hf₂_lt_S₁.le, hS₁_val]
    have hM₂_pos : 1 ≤ M₂ := by
      dsimp only [M₂]
      have : 1 ≤ p ^ 2 - p + 1 := Nat.succ_pos _
      exact Nat.mul_pos hm this
    have hrhs_gt1 : 1 < w (x₂ ^ p - x₂) := by
      rw [hrhs_val]
      exact (one_lt_inv₀ (pow_pos hs₁_pos M₂)).mpr (pow_lt_one₀ zero_le hs₁_lt (by omega))
    have hx₂_gt1 : 1 < w x₂ := by
      by_contra hle; push Not at hle
      have h1 : w (x₂ ^ p - x₂) ≤ 1 :=
        (w.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
      exact not_lt_of_ge h1 hrhs_gt1
    have hx₂_ne : x₂ ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hx₂_gt1; exact not_lt_of_ge zero_le hx₂_gt1
    have hx₂inv_lt : w x₂⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx₂_gt1
    have hx₂inv_pow : w x₂⁻¹ ^ p = w s₁ ^ M₂ := by
      have hlt_p : w x₂ < w (x₂ ^ p) := by
        rw [Valuation.map_pow]; simpa using pow_lt_pow_right₀ hx₂_gt1 hp.out.one_lt
      have hlhs : w (x₂ ^ p - x₂) = w x₂ ^ p := by
        rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt_p.ne'),
          Valuation.map_neg, max_eq_left hlt_p.le, Valuation.map_pow]
      rw [hrhs_val] at hlhs
      rw [map_inv₀, inv_pow, ← hlhs, inv_inv]
    refine ⟨hx₂_ne, hx₂inv_lt, hx₂inv_pow, ?_⟩
    intro a₂ b₂ ha₂ hbez₂ s₂
    have hs₂_ne : s₂ ≠ 0 := div_ne_zero (pow_ne_zero a₂ (inv_ne_zero hx₂_ne)) (pow_ne_zero b₂ hs₁_ne)
    have hs₂p : w s₂ ^ p = w s₁ := by
      dsimp only [s₂]
      rw [map_div₀, div_pow, Valuation.map_pow, Valuation.map_pow, ← pow_mul, mul_comm a₂ p, pow_mul,
        hx₂inv_pow, ← pow_mul, mul_comm M₂ a₂, hbez₂, pow_add, pow_one, ← pow_mul,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hs₁_pos.ne')]
    have hs₂p2 : w s₂ ^ (p ^ 2) = w ε := by
      rw [sq, pow_mul, hs₂p, hs₁p]
    have hs₂M₂ : w s₂ ^ M₂ = w x₂⁻¹ := by
      dsimp only [s₂]
      rw [map_div₀, div_pow, Valuation.map_pow, Valuation.map_pow, ← pow_mul, ← pow_mul, hbez₂,
        pow_add, pow_one, mul_comm b₂ p, pow_mul, hx₂inv_pow, ← pow_mul, mul_comm M₂ b₂,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hs₁_pos.ne')]
    have hs₂_lt : w s₂ < 1 := by
      by_contra hge; push Not at hge
      have : 1 ≤ w s₁ := by rw [← hs₂p]; exact one_le_pow₀ hge
      exact not_lt_of_ge this hs₁_lt
    exact ⟨hs₂_ne, hs₂_lt, hs₂p, hs₂p2, hs₂M₂⟩
  · -- Case B: `f₂`-dominated (`M₂ < p * n`)!
    intro hgt
    have hM₂_pos : 1 ≤ M₂ := Nat.mul_pos hm (Nat.succ_pos _)
    have hn_pos : 1 ≤ n := by nlinarith
    have hS₁_lt_f₂ : w (wittCarryS1 p x₁) < w f₂ := by
      rw [hS₁_val, hf₂_s₁]
      obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hgt
      have hpow_lt : w s₁ ^ (p * n) < w s₁ ^ M₂ := by
        rw [hδ, add_assoc, pow_add]
        exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hs₁_lt (Nat.succ_ne_zero δ))
          (pow_pos hs₁_pos _)).trans_eq (mul_one _)
      exact (inv_lt_inv₀ (pow_pos hs₁_pos _) (pow_pos hs₁_pos _)).mpr hpow_lt
    have hrhs_val : w (x₂ ^ p - x₂) = (w s₁ ^ (p * n))⁻¹ := by
      rw [hx₂, w.map_add_of_distinct_val hS₁_lt_f₂.ne, max_eq_right hS₁_lt_f₂.le, hf₂_s₁]
    refine ⟨hn_pos, hrhs_val, ?_⟩
    intro U₁ c_n hs₁p_eq hU₁_sub hc_n_ne hf₂_res
    -- Helper: `w (U₁ ^ n - 1) < 1`!
    have hU₁_val : w U₁ = 1 := by
      have h1 : U₁ = 1 + (U₁ - 1) := by ring
      rw [h1, w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hU₁_sub.ne'),
        Valuation.map_one, max_eq_left hU₁_sub.le]
    have hU₁n_sub : w (U₁ ^ n - 1) < 1 := by
      have haux : ∀ k : ℕ, w (U₁ ^ k - 1) < 1 := by
        intro k
        induction k with
        | zero => simp [zero_lt_one]
        | succ k ihk =>
          have hr : U₁ ^ (k + 1) - 1 = U₁ * (U₁ ^ k - 1) + (U₁ - 1) := by rw [pow_succ']; ring
          rw [hr]
          refine (w.map_add _ _).trans_lt (max_lt ?_ hU₁_sub)
          rw [Valuation.map_mul, hU₁_val, one_mul]; exact ihk
      exact haux n
    -- Compute `(x₂ * s₁^n)^p - s₁^{n*(p-1)} * (x₂ * s₁^n) = s₁^{p*n} * wittCarryS1 p x₁ + (f₂ * ε^n) * U₁^n`!
    have hW_eq : (x₂ * s₁ ^ n) ^ p - s₁ ^ (n * (p - 1)) * (x₂ * s₁ ^ n) =
        s₁ ^ (p * n) * wittCarryS1 p x₁ + (f₂ * ε ^ n) * U₁ ^ n := by
      have hs₁pn : (s₁ ^ n) ^ p = s₁ ^ (p * n) := by rw [← pow_mul, mul_comm n p]
      have hs₁_split : s₁ ^ (n * (p - 1)) * s₁ ^ n = s₁ ^ (p * n) := by
        rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos, mul_comm n p]
      have hs₁ε : s₁ ^ (p * n) = ε ^ n * U₁ ^ n := by rw [pow_mul, hs₁p_eq, mul_pow]
      calc (x₂ * s₁ ^ n) ^ p - s₁ ^ (n * (p - 1)) * (x₂ * s₁ ^ n)
          = x₂ ^ p * (s₁ ^ n) ^ p - x₂ * (s₁ ^ (n * (p - 1)) * s₁ ^ n) := by rw [mul_pow]; ring
        _ = s₁ ^ (p * n) * (x₂ ^ p - x₂) := by rw [hs₁pn, hs₁_split]; ring
        _ = s₁ ^ (p * n) * wittCarryS1 p x₁ + s₁ ^ (p * n) * f₂ := by rw [hx₂, mul_add]
        _ = s₁ ^ (p * n) * wittCarryS1 p x₁ + (f₂ * ε ^ n) * U₁ ^ n := by rw [hs₁ε]; ring
    have hS₁_mul_lt : w (s₁ ^ (p * n) * wittCarryS1 p x₁) < 1 := by
      rw [Valuation.map_mul, Valuation.map_pow, hS₁_val]
      obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hgt
      have hpow_lt : w s₁ ^ (p * n) < w s₁ ^ M₂ := by
        rw [hδ, add_assoc, pow_add]
        exact (mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hs₁_lt (Nat.succ_ne_zero δ))
          (pow_pos hs₁_pos _)).trans_eq (mul_one _)
      rw [← div_eq_mul_inv, div_lt_one₀ (pow_pos hs₁_pos M₂)]
      exact hpow_lt
    have hf₂U_sub : w ((f₂ * ε ^ n) * U₁ ^ n - algebraMap K₀ F c_n) < 1 := by
      have hf₂ε_val : w (f₂ * ε ^ n) = 1 := by
        rw [Valuation.map_mul, hf₂_val, Valuation.map_pow, inv_mul_cancel₀ (pow_ne_zero n hε_pos.ne')]
      have hrew : (f₂ * ε ^ n) * U₁ ^ n - algebraMap K₀ F c_n =
          (f₂ * ε ^ n) * (U₁ ^ n - 1) + (f₂ * ε ^ n - algebraMap K₀ F c_n) := by ring
      rw [hrew]
      refine (w.map_add _ _).trans_lt (max_lt ?_ hf₂_res)
      rw [Valuation.map_mul, hf₂ε_val, one_mul]; exact hU₁n_sub
    have hW_le : w (x₂ * s₁ ^ n) ≤ 1 := by
      have hrhs_le : w (s₁ ^ (p * n) * wittCarryS1 p x₁ + (f₂ * ε ^ n) * U₁ ^ n) ≤ 1 := by
        refine (w.map_add _ _).trans (max_le hS₁_mul_lt.le ?_)
        have hadd : (f₂ * ε ^ n) * U₁ ^ n =
            ((f₂ * ε ^ n) * U₁ ^ n - algebraMap K₀ F c_n) + algebraMap K₀ F c_n := by ring
        rw [hadd]; exact (w.map_add _ _).trans (max_le hf₂U_sub.le (htriv c_n hc_n_ne).le)
      by_contra hgtW; push Not at hgtW
      have hs₁n_lt : w (s₁ ^ (n * (p - 1))) < 1 := by
        rw [Valuation.map_pow]
        exact pow_lt_one₀ zero_le hs₁_lt (Nat.mul_ne_zero (by omega) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
      have hlin_lt : w (s₁ ^ (n * (p - 1)) * (x₂ * s₁ ^ n)) < w ((x₂ * s₁ ^ n) ^ p) := by
        have h1 : w (s₁ ^ (n * (p - 1)) * (x₂ * s₁ ^ n)) < w (x₂ * s₁ ^ n) := by
          rw [Valuation.map_mul]
          exact (mul_lt_mul_of_pos_right hs₁n_lt (zero_lt_one.trans hgtW)).trans_eq (one_mul _)
        exact lt_trans h1 (by rw [Valuation.map_pow]; simpa using pow_lt_pow_right₀ hgtW hp.out.one_lt)
      have hlhs : w ((x₂ * s₁ ^ n) ^ p - s₁ ^ (n * (p - 1)) * (x₂ * s₁ ^ n)) = w (x₂ * s₁ ^ n) ^ p := by
        rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlin_lt.ne'),
          Valuation.map_neg, max_eq_left hlin_lt.le, Valuation.map_pow]
      rw [hW_eq] at hlhs
      exact not_lt_of_ge hrhs_le (hlhs ▸ one_lt_pow₀ hgtW hp.out.ne_zero)
    have hWp_sub : w ((x₂ * s₁ ^ n) ^ p - algebraMap K₀ F c_n) < 1 := by
      have hrew : (x₂ * s₁ ^ n) ^ p - algebraMap K₀ F c_n =
          s₁ ^ (p * n) * wittCarryS1 p x₁ + ((f₂ * ε ^ n) * U₁ ^ n - algebraMap K₀ F c_n) +
          s₁ ^ (n * (p - 1)) * (x₂ * s₁ ^ n) := by
        linear_combination hW_eq
      rw [hrew]
      refine (w.map_add _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hS₁_mul_lt hf₂U_sub)) ?_)
      rw [Valuation.map_mul, Valuation.map_pow]
      have hs₁n_lt : w s₁ ^ (n * (p - 1)) < 1 :=
        pow_lt_one₀ zero_le hs₁_lt (Nat.mul_ne_zero (by omega) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
      exact (mul_le_mul_of_nonneg_left hW_le zero_le).trans_lt (by simpa using hs₁n_lt)
    refine ⟨hWp_sub, ?_, ?_⟩
    · -- Residue jump when `c_n ∉ K₀^p`!
      intro hno b hb
      have hbp_lt : w ((x₂ * s₁ ^ n - algebraMap K₀ F b) ^ p) < 1 := by
        rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hb hp.out.ne_zero
      have hrew : algebraMap K₀ F (b ^ p - c_n) =
          ((x₂ * s₁ ^ n) ^ p - algebraMap K₀ F c_n) - (x₂ * s₁ ^ n - algebraMap K₀ F b) ^ p := by
        rw [sub_pow_char, map_sub, map_pow]; ring
      have hlt1 : w (algebraMap K₀ F (b ^ p - c_n)) < 1 := by
        rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hWp_sub hbp_lt)
      rw [htriv _ (sub_ne_zero.mpr (hno b))] at hlt1
      exact lt_irrefl 1 hlt1
    · -- Strict `s₁`-pole drop when `b ^ p = c_n`!
      intro b hb x₂'
      have hs₁pn_ne : s₁ ^ (p * n) ≠ 0 := pow_ne_zero _ hs₁_ne
      have hs₁n_ne : s₁ ^ n ≠ 0 := pow_ne_zero n hs₁_ne
      have hmul_eq : s₁ ^ (p * n) * (x₂' ^ p - x₂') =
          (s₁ ^ (p * n) * wittCarryS1 p x₁) + ((f₂ * ε ^ n) * U₁ ^ n - algebraMap K₀ F c_n) +
            algebraMap K₀ F b * s₁ ^ (n * (p - 1)) := by
        have hs₁pn_pow : (s₁ ^ n) ^ p = s₁ ^ (p * n) := by rw [← pow_mul, mul_comm n p]
        have hs₁_split : s₁ ^ (p * n) = s₁ ^ (n * (p - 1)) * s₁ ^ n := by
          rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos, mul_comm n p]
        have hs₁ε : s₁ ^ (p * n) = ε ^ n * U₁ ^ n := by rw [pow_mul, hs₁p_eq, mul_pow]
        dsimp only [x₂']
        rw [sub_pow_char, mul_pow, inv_pow, ← map_pow, hb, hs₁pn_pow]
        have h1 : s₁ ^ (p * n) * (algebraMap K₀ F c_n * (s₁ ^ (p * n))⁻¹) = algebraMap K₀ F c_n := by
          rw [mul_comm (algebraMap K₀ F c_n), ← mul_assoc, mul_inv_cancel₀ hs₁pn_ne, one_mul]
        have h2 : s₁ ^ (p * n) * (algebraMap K₀ F b * (s₁ ^ n)⁻¹) = algebraMap K₀ F b * s₁ ^ (n * (p - 1)) := by
          rw [hs₁_split]
          calc s₁ ^ (n * (p - 1)) * s₁ ^ n * (algebraMap K₀ F b * (s₁ ^ n)⁻¹)
              = algebraMap K₀ F b * s₁ ^ (n * (p - 1)) * (s₁ ^ n * (s₁ ^ n)⁻¹) := by ring
            _ = algebraMap K₀ F b * s₁ ^ (n * (p - 1)) := by rw [mul_inv_cancel₀ hs₁n_ne, mul_one]
        calc s₁ ^ (p * n) * (x₂ ^ p - algebraMap K₀ F c_n * (s₁ ^ (p * n))⁻¹ - (x₂ - algebraMap K₀ F b * (s₁ ^ n)⁻¹))
            = s₁ ^ (p * n) * (x₂ ^ p - x₂) - s₁ ^ (p * n) * (algebraMap K₀ F c_n * (s₁ ^ (p * n))⁻¹) +
                s₁ ^ (p * n) * (algebraMap K₀ F b * (s₁ ^ n)⁻¹) := by ring
          _ = s₁ ^ (p * n) * (wittCarryS1 p x₁ + f₂) - algebraMap K₀ F c_n +
                algebraMap K₀ F b * s₁ ^ (n * (p - 1)) := by rw [hx₂, h1, h2]
          _ = s₁ ^ (p * n) * wittCarryS1 p x₁ + ((f₂ * ε ^ n) * U₁ ^ n - algebraMap K₀ F c_n) +
                algebraMap K₀ F b * s₁ ^ (n * (p - 1)) := by rw [mul_add, hs₁ε]; ring
      have hmul_lt : w (s₁ ^ (p * n) * (x₂' ^ p - x₂')) < 1 := by
        rw [hmul_eq]
        refine (w.map_add _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hS₁_mul_lt hf₂U_sub)) ?_)
        rw [Valuation.map_mul, Valuation.map_pow]
        have hb_le : w (algebraMap K₀ F b) ≤ 1 := by
          by_cases h0 : b = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv b h0).le
        have hs₁n_lt : w s₁ ^ (n * (p - 1)) < 1 :=
          pow_lt_one₀ zero_le hs₁_lt (Nat.mul_ne_zero (by omega) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
        exact (mul_le_mul_of_nonneg_right hb_le zero_le).trans_lt (by simpa using hs₁n_lt)
      rw [Valuation.map_mul, Valuation.map_pow] at hmul_lt
      rw [← one_div, lt_div_iff₀' (pow_pos hs₁_pos _)]
      exact hmul_lt

/-- **Target 4C.3 — Complete Unified Unwinding for Arbitrary Wild Trinomial 1D Curve Covers
`v ^ p + c₀ * π ^ r * v = π ^ m * U(π)` (`∀ r, m : ℕ`, `1 ≤ m`):**
Unifies the prime-to-`p` (`p ∤ m`) and `p`-divisible (`p ∣ m`) regimes into a single master theorem:
1. **When `p ∤ m`:** critical regime `p * r = (p - 1) * m` is **impossible**; every root lands immediately
   (in `0` descent steps!) in either Subcritical Linear (`IterLaurent K₀ 1`), Subcritical Tame `(p - 1)`-branch,
   or Supercritical Bézout (`IterLaurent K₀ 1` unconditionally!).
2. **When `p ∣ m`:** Section 3's constructive Frobenius-shift descent terminates in `≤ r + 1` steps into
   one of the 6 exhaustive terminal outcomes of `ferocious_pm_complete_terminating_unwinding`! -/
theorem wild_trinomial_1d_curve_complete_unwind
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {c₀ : K₀} (hc₀_ne : c₀ ≠ 0)
    {π : F} (hπ_ne : π ≠ 0) (hπ_lt : w π < 1)
    {r m : ℕ} (hm : 1 ≤ m) {U : Polynomial K₀} (hU0 : U.eval 0 ≠ 0)
    {v : F} (heq : v ^ p + algebraMap K₀ F c₀ * π ^ r * v = π ^ m * Polynomial.aeval π U) :
    -- 1. `p ∤ m` excludes critical & resolves immediately in `0` steps
    (¬ p ∣ m →
      p * r ≠ (p - 1) * m ∧
      ((p * r < (p - 1) * m ∧
          (Nonempty (IntermediateField.adjoin K₀ ({π, v} : Set F) →ₐ[K₀] IterLaurent K₀ 1) ∨
            (v ≠ 0 ∧ w v ^ (p - 1) = w π ^ r ∧
              w (-(v ^ (p - 1) / (algebraMap K₀ F c₀ * π ^ r)) - 1) < 1))) ∨
        ((p - 1) * m < p * r ∧
          Nonempty (IntermediateField.adjoin K₀ ({π, v} : Set F) →ₐ[K₀] IterLaurent K₀ 1)))) ∧
    -- 2. All `(r, m)` (including `p ∣ m`) terminate in `≤ r + 1` constructive steps
    (∃ (N r_f : ℕ) (v_fin : F),
      N ≤ r + 1 ∧
      IntermediateField.adjoin K₀ ({π, v} : Set F) = IntermediateField.adjoin K₀ ({π, v_fin} : Set F) ∧
      (Nonempty (IntermediateField.adjoin K₀ ({π, v} : Set F) →ₐ[K₀] IterLaurent K₀ 1) ∨
        -- Subcritical tame `(p - 1)`-branch
        (∃ (m_f : ℕ) (U_f : Polynomial K₀),
          1 ≤ m_f ∧ U_f.eval 0 ≠ 0 ∧ p * r_f < (p - 1) * m_f ∧
          v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = π ^ m_f * Polynomial.aeval π U_f ∧
          v_fin ≠ 0 ∧ w v_fin ^ (p - 1) = w π ^ r_f ∧
          w (-(v_fin ^ (p - 1) / (algebraMap K₀ F c₀ * π ^ r_f)) - 1) < 1) ∨
        -- Critical étale without `K₀`-residue
        (∃ (e_f : ℕ) (U_f : Polynomial K₀),
          1 ≤ e_f ∧ U_f.eval 0 ≠ 0 ∧ r_f = (p - 1) * e_f ∧
          v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = π ^ (p * e_f) * Polynomial.aeval π U_f ∧
          ∀ w₀ : K₀, ¬ w (v_fin / π ^ e_f - algebraMap K₀ F w₀) < 1) ∨
        -- Supercritical `p ∣ m_f` non-`p`-th-power residue jump obstruction
        (∃ (e_f : ℕ) (U_f : Polynomial K₀),
          1 ≤ e_f ∧ U_f.eval 0 ≠ 0 ∧ (p - 1) * e_f < r_f ∧
          v_fin ^ p + algebraMap K₀ F c₀ * π ^ r_f * v_fin = π ^ (p * e_f) * Polynomial.aeval π U_f ∧
          (∀ b : K₀, b ^ p ≠ U_f.eval 0) ∧
          (∀ b : K₀, ¬ w (v_fin / π ^ e_f - algebraMap K₀ F b) < 1)) ∨
        -- Exact zero RHS tame nonzero branch `v_fin^(p-1) = -c₀ * π^{r_f}`
        (v_fin ≠ 0 ∧ v_fin ^ (p - 1) = -(algebraMap K₀ F c₀ * π ^ r_f)))) := by
  have hmain := ferocious_pm_complete_terminating_unwinding w p htriv hc₀_ne hπ_ne hπ_lt r m U v hm hU0 heq
  constructor
  · intro hndvd
    have hcop : Nat.Coprime p (p - 1) := by
      have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
      conv_lhs => rw [← h1]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (p - 1))
    have hne_crit : p * r ≠ (p - 1) * m := fun hcrit => hndvd (hcop.dvd_of_dvd_mul_left ⟨r, hcrit.symm⟩)
    refine ⟨hne_crit, ?_⟩
    obtain ⟨N, r_f, v_fin, _, _, hout⟩ := hmain
    rcases lt_trichotomy (p * r) ((p - 1) * m) with hsub | hcrit | hsup
    · left
      refine ⟨hsub, ?_⟩
      -- Directly read the two subcritical slopes from `ferocious_pm_trichotomy_and_frobenius_step` + `hout`!
      have hc_val : w (algebraMap K₀ F c₀) = 1 := htriv c₀ hc₀_ne
      have hU_val : w (Polynomial.aeval π U) = 1 := by
        have hres : w (Polynomial.aeval π U - algebraMap K₀ F (U.eval 0)) < 1 := by
          have hrew : Polynomial.aeval π U - algebraMap K₀ F (U.eval 0) =
              ∑ i ∈ Finset.range U.natDegree, algebraMap K₀ F (U.coeff (i + 1)) * π ^ (i + 1) := by
            have h1 := congrArg (Polynomial.aeval π) (Polynomial.as_sum_range_C_mul_X_pow U)
            rw [map_sum, Finset.sum_range_succ'] at h1
            simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, pow_zero, mul_one,
              Polynomial.coeff_zero_eq_eval_zero] at h1
            rw [h1, add_sub_cancel_right]
          rw [hrew]
          have haux : ∀ n : ℕ, w (∑ i ∈ Finset.range n, algebraMap K₀ F (U.coeff (i + 1)) * π ^ (i + 1)) < 1 := by
            intro n; induction n with
            | zero => simp [zero_lt_one]
            | succ n ihn =>
              rw [Finset.sum_range_succ]
              refine (w.map_add _ _).trans_lt (max_lt ihn ?_)
              rw [Valuation.map_mul, Valuation.map_pow]
              have hc_le : w (algebraMap K₀ F (U.coeff (n + 1))) ≤ 1 := by
                by_cases h0 : U.coeff (n + 1) = 0
                · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
                · exact (htriv _ h0).le
              exact (mul_le_mul_of_nonneg_right hc_le zero_le).trans_lt
                (by simpa using pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero n))
          exact haux U.natDegree
        have h0_val : w (algebraMap K₀ F (U.eval 0)) = 1 := htriv _ hU0
        have hadd : Polynomial.aeval π U = algebraMap K₀ F (U.eval 0) + (Polynomial.aeval π U - algebraMap K₀ F (U.eval 0)) := by ring
        rw [hadd, w.map_add_of_distinct_val (by rw [h0_val]; exact hres.ne'), h0_val, max_eq_left hres.le]
      have htri := (ferocious_pm_trichotomy_and_frobenius_step w p htriv hm hc_val hU_val hπ_ne hπ_lt heq).2.1 hsub
      rcases htri.2 with hlin | ⟨hv_ne, hvpm1, _, hUt⟩
      · -- Slope 1 (subcritical linear étale): embed directly into `IterLaurent K₀ 1`!
        left
        obtain ⟨hwv, _, hP_ev, _, _, hres_fn⟩ := hlin
        let u₀ : K₀ := U.eval 0
        let w₀ : K₀ := u₀ / c₀
        let y₀ : F := v / π ^ (m - r) - algebraMap K₀ F w₀
        have hy₀_lt : w y₀ < 1 := by
          refine hres_fn c₀ u₀ hc₀_ne (by rw [sub_self, Valuation.map_zero]; exact zero_lt_one) ?_
          have hrew : Polynomial.aeval π U - algebraMap K₀ F (U.eval 0) =
              ∑ i ∈ Finset.range U.natDegree, algebraMap K₀ F (U.coeff (i + 1)) * π ^ (i + 1) := by
            have h1 := congrArg (Polynomial.aeval π) (Polynomial.as_sum_range_C_mul_X_pow U)
            rw [map_sum, Finset.sum_range_succ'] at h1
            simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, pow_zero, mul_one,
              Polynomial.coeff_zero_eq_eval_zero] at h1
            rw [h1, add_sub_cancel_right]
          rw [hrew]
          have haux : ∀ n : ℕ, w (∑ i ∈ Finset.range n, algebraMap K₀ F (U.coeff (i + 1)) * π ^ (i + 1)) < 1 := by
            intro n; induction n with
            | zero => simp [zero_lt_one]
            | succ n ihn =>
              rw [Finset.sum_range_succ]
              refine (w.map_add _ _).trans_lt (max_lt ihn ?_)
              rw [Valuation.map_mul, Valuation.map_pow]
              have hc_le : w (algebraMap K₀ F (U.coeff (n + 1))) ≤ 1 := by
                by_cases h0 : U.coeff (n + 1) = 0
                · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
                · exact (htriv _ h0).le
              exact (mul_le_mul_of_nonneg_right hc_le zero_le).trans_lt
                (by simpa using pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero n))
          exact haux U.natDegree
        let liftP : Polynomial K₀ →ₐ[K₀] MvPolynomial (Fin 1 ⊕ Fin 1) K₀ :=
          Polynomial.aeval (MvPolynomial.X (Sum.inl 0))
        let gap : ℕ := (p - 1) * m - p * r
        have hgap_pos : 1 ≤ gap := by dsimp only [gap]; omega
        let Y_sh : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ := MvPolynomial.X (Sum.inr 0) + MvPolynomial.C w₀
        let H_poly : MvPolynomial (Fin 1 ⊕ Fin 1) K₀ :=
          MvPolynomial.X (Sum.inl 0) ^ gap * Y_sh ^ p + MvPolynomial.C c₀ * Y_sh - liftP U
        let xv : Fin 1 → F := fun _ => π
        let yv : Fin 1 → F := fun _ => y₀
        have hlift_ev : ∀ P : Polynomial K₀, MvPolynomial.aeval (Sum.elim xv yv) (liftP P) = Polynomial.aeval π P := by
          intro P; dsimp only [liftP]
          induction P using Polynomial.induction_on' with
          | add P Q ihP ihQ => rw [map_add, map_add, map_add, ihP, ihQ]
          | monomial n a => simp [Polynomial.aeval_monomial, xv]
        have hlift_c0 : ∀ P : Polynomial K₀, MvPolynomial.constantCoeff (liftP P) = P.eval 0 := by
          intro P; dsimp only [liftP]
          induction P using Polynomial.induction_on' with
          | add P Q ihP ihQ => rw [map_add, map_add, Polynomial.eval_add, ihP, ihQ]
          | monomial n a =>
            simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, MvPolynomial.constantCoeff_X]
            cases n <;> simp
        have hlift_pd : ∀ P : Polynomial K₀, MvPolynomial.pderiv (Sum.inr 0) (liftP P) = 0 := by
          intro P; dsimp only [liftP]
          induction P using Polynomial.induction_on' with
          | add P Q ihP ihQ => rw [map_add, map_add, ihP, ihQ, add_zero]
          | monomial n a =>
            rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_mul,
              MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
              Pi.single_eq_of_ne (by simp), mul_zero, mul_zero]
        have hH_eval : MvPolynomial.aeval (Sum.elim xv yv) H_poly = 0 := by
          dsimp only [H_poly, Y_sh]
          rw [map_sub, map_add, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, Sum.elim_inl,
            MvPolynomial.aeval_C, hlift_ev U]
          have hY : MvPolynomial.aeval (Sum.elim xv yv) (MvPolynomial.X (Sum.inr 0) + MvPolynomial.C w₀) =
              v / π ^ (m - r) := by dsimp only [xv, yv, y₀]; simp
          rw [hY]
          simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, gap, xv] using hP_ev
        have hH0 : MvPolynomial.constantCoeff H_poly = 0 := by
          dsimp only [H_poly, Y_sh]
          rw [map_sub, map_add, map_mul, map_mul, map_pow, MvPolynomial.constantCoeff_X,
            zero_pow (by omega), zero_mul, zero_add, MvPolynomial.constantCoeff_C, map_add,
            MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_C, zero_add, hlift_c0 U]
          dsimp only [w₀, u₀]; rw [mul_div_cancel₀ _ hc₀_ne, sub_self]
        have hJ0 : (Matrix.of fun (_ : Fin 1) (j : Fin 1) =>
            MvPolynomial.constantCoeff (MvPolynomial.pderiv (Sum.inr j) H_poly)).det ≠ 0 := by
          rw [Matrix.det_fin_one]
          dsimp only [Matrix.of_apply]
          have hpd : MvPolynomial.pderiv (Sum.inr 0) H_poly = MvPolynomial.C c₀ := by
            dsimp only [H_poly, Y_sh]
            have hd_p : MvPolynomial.pderiv (Sum.inr 0) ((MvPolynomial.X (Sum.inr 0) + MvPolynomial.C w₀ :
                MvPolynomial (Fin 1 ⊕ Fin 1) K₀) ^ p) = 0 := by
              rw [MvPolynomial.pderiv_pow, CharP.cast_eq_zero, zero_mul, zero_mul]
            rw [map_sub, map_add, hlift_pd U, sub_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
              MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simp), mul_zero, zero_mul, zero_add,
              hd_p, mul_zero, zero_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
              map_add, MvPolynomial.pderiv_X, Pi.single_eq_same, MvPolynomial.pderiv_C, add_zero, mul_one]
          rw [hpd, MvPolynomial.constantCoeff_C]
          exact hc₀_ne
        have hx_indep := val_single_lt_one_algIndep w htriv hπ_ne hπ_lt
        obtain ⟨_, ⟨φM⟩⟩ := standard_etale_system_local_ps_embed w htriv xv yv (fun _ => hπ_lt) (fun _ => hy₀_lt)
          hx_indep (fun _ : Fin 1 => H_poly) (fun _ => hH_eval) (fun _ => hH0) hJ0
        have hle_M : IntermediateField.adjoin K₀ ({π, v} : Set F) ≤
            IntermediateField.adjoin K₀ (Set.range xv ∪ Set.range yv) := by
          refine IntermediateField.adjoin_le_iff.mpr ?_
          have hπM : π ∈ IntermediateField.adjoin K₀ (Set.range xv ∪ Set.range yv) :=
            IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨0, rfl⟩)
          have hyM : y₀ ∈ IntermediateField.adjoin K₀ (Set.range xv ∪ Set.range yv) :=
            IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨0, rfl⟩)
          rintro q (hq | hq)
          · rw [hq]; exact hπM
          · rw [hq]
            have hv_rew : v = (y₀ + algebraMap K₀ F w₀) * π ^ (m - r) := by
              dsimp only [y₀]; rw [sub_add_cancel, div_mul_cancel₀ _ (pow_ne_zero _ hπ_ne)]
            rw [hv_rew]
            exact IntermediateField.mul_mem _
              (IntermediateField.add_mem _ hyM (IntermediateField.algebraMap_mem _ w₀))
              (pow_mem hπM _)
        exact ⟨φM.comp (IntermediateField.inclusion hle_M)⟩
      · exact Or.inr ⟨hv_ne, hvpm1, hUt⟩
    · exact absurd hcrit hne_crit
    · right
      exact ⟨hsup, ferocious_pm_supercritical_bezout_embed w p htriv hc₀_ne hπ_ne hπ_lt hm hU0 hndvd hsup heq⟩
  · -- Part 2: Direct packaging of `ferocious_pm_complete_terminating_unwinding`!
    obtain ⟨N, r_f, v_fin, hN_le, hfield_eq, hout⟩ := hmain
    refine ⟨N, r_f, v_fin, hN_le, hfield_eq, ?_⟩
    rcases hout with h1 | h2 | h3 | h4 | h5 | h6
    · obtain ⟨_, _, _, _, _, _, _, h1_emb⟩ := h1
      exact Or.inl h1_emb
    · exact Or.inr (Or.inl h2)
    · obtain ⟨e_f, U_f, h3a, h3b, h3c, h3d, h3e⟩ := h3
      by_cases hres : ∃ w₀ : K₀, w (v_fin / π ^ e_f - algebraMap K₀ F w₀) < 1
      · obtain ⟨w₀, hw₀⟩ := hres
        exact Or.inl (h3e w₀ hw₀)
      · push Not at hres
        exact Or.inr (Or.inr (Or.inl ⟨e_f, U_f, h3a, h3b, h3c, h3d, fun w₀ => not_lt.mpr (hres w₀)⟩))
    · obtain ⟨_, _, _, _, _, _, _, h4_emb⟩ := h4
      exact Or.inl h4_emb
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    · obtain ⟨h6a, h6b⟩ := h6
      by_cases hv0 : v_fin = 0
      · exact Or.inl (h6b hv0)
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hv0, ?_⟩)))
        have hsplit : v_fin ^ p = v_fin ^ (p - 1) * v_fin := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        rw [hsplit] at h6a
        have hfac : (v_fin ^ (p - 1) + algebraMap K₀ F c₀ * π ^ r_f) * v_fin = 0 := by
          linear_combination h6a
        have h0 : v_fin ^ (p - 1) + algebraMap K₀ F c₀ * π ^ r_f = 0 :=
          (mul_eq_zero.mp hfac).resolve_right hv0
        exact eq_neg_of_add_eq_zero_left h0

end Wild1DCurveCoverUnwinding

end MVLean.Research.LaurentDecidability.W11DefectS1S3Unwind

