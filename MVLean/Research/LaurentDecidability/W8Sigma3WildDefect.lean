import MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
import MVLean.Research.LaurentDecidability.FerociousAKE
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.LaurentSeries

/-!
# Wave 8 Pod 2 (`w8-sig3-wild-defect`, XHigh): Generalized Katz–Gabber `(W-Disj)` Rigidity,
Arbitrary-Depth $W_n$ / Solvable Towers vs. Non-Solvable $A_5$ Obstruction, and
Higher Hasse–Schmidt $\partial^{[p^k]}$ / Kato `rsw` Defect Dichotomy

This module formalizes Targets 2A and 2B of Wave 8 at full XHigh depth, building on
`W7Sigma3Abhyankar.lean`, `FerociousAKE.lean`, and `Mathlib.GroupTheory.SpecificGroups.Alternating.Simple`.

## Contents
- **Section 1 (`GeneralizedWildDisjunction` — Target 2A.1):**
  - `SeparableAdditiveOp`: monic separable $p$-linearized / Katz–Gabber / Moore operators
    $L(X) = X^{p^r} + \sum_{j < r} c_j X^{p^j}$ ($r \ge 1, c_0 \neq 0$).
  - `henselian_additive_ball_invariance`: Henselian open-ball invariance of $L(K_0)$ for all
    separable additive operators $L$ (via `HigherRV.newton_hensel_lift_with_val`).
  - `not_mem_additive_of_neg_val_ndvd`: high-pole valuation obstruction $p^r \nmid m \implies y \notin L(K_0)$.
  - `cartier_pow_decomp` & `polar_cartier_reduction_additive`: iterated $p^r$-Cartier reduction.
  - `additive_disj_polar_rigidity` & `additive_disj_poly_noncompact_transfer`:
    **Master Generalized Katz–Gabber Separable Additive Multi-Branch Disjunction Rigidity
    (all primes $p \ge 2$, mixed ranks $r_i \ge 1$, arbitrary nonlinear polar polynomials)**
    via a single universal Lucas-shifted witness $u = t^{-M} + t^{-(M-s)}$ ($M = p^R K_1$, $p \nmid s$).
  - `artinSchreier_disj_laurentPoly_forall_small_implies_exists_in_wp`,
    `artinSchreier_disj_poly_noncompact_transfer`, and
    `artinSchreier_disj_fullLaurent_stdCoarsen_transfer`: unconditional `(W-Disj)` rigidity and
    global transfer of arbitrary finite disjunctions of full Laurent polynomials $P_i \in K_0[y, y^{-1}]$
    to ALL of $(H^*)^\times$ via `stdCoarsen` trichotomy.
  - **Sharp Boundary Counterexamples:** `finite_index_bounded_disj_covers_ball` (proving `#15`:
    $t^{-N} y + c_i \in \wp(K_0)$ covers $B^\times(0, t^N)$ with no single covering branch) and
    `global_laurent_disj_covers_without_single_branch` ($\{y^{-1}, y, y+c\}$ covers $K_0^\times$
    with no single branch globally in $\wp$).
- **Section 2 (`WildTowersAndNonSolvableBoundary` — Target 2A.2):**
  - `roots_as_eq_fin_cast`, `coupled_as_tower_noncompact_transfer` ($W_2$), and
    `solvable_as_tower_noncompact_transfer`: **Arbitrary-Depth $n \in \mathbb{N}$ Solvable
    Artin–Schreier / $W_n$ Tower Transfer** via finite-tree `(W-Disj)` pruning.
  - **Non-Solvable Wild Disjunction Boundary ($A_5$ Katz–Gabber Obstruction + Pro-Solvable Transfer):**
    `A5_not_isSolvable`, `A5_every_proper_subgroup_in_three_maximals`,
    `A5_every_solvable_subgroup_in_three_maximals`, and `no_single_proper_subgroup_covers_cyclic`
    (Jordan's theorem on finite groups, zero `native_decide`).
- **Section 3 (`HigherHasseSchmidtAndKatoDefect` — Target 2B):**
  - `HasseSchmidtDeriv`, `hsToPowerSeries`, master Frobenius identity `hs_deriv_pow_prime_iff`,
    iterated $p^k$-power filtration (`hs_deriv_pow_prime_pow_zero`, `hs_deriv_pow_prime_pow_eq`),
    and **Standard-Order No-Go Theorem** `hs_deriv_vanishes_on_pInf_tower`.
  - Non-vacuous explicit `laurentHS p : HasseSchmidtDeriv (LaurentSeries (ZMod p))` with
    `laurentHS_d1_t` + **Exact Finite-Level Separation of Wave 3's Ferocious Defect-Disappearance
    Triple $(a_{1,n}, a_{2,n}, a_{3,n})$** (`wave3_defect_triple_hs_separation`:
    $\nu_{\mathrm{HS}}(a_{3,n}) = m < \nu_{\mathrm{HS}}(a_{1,n}) = n < \nu_{\mathrm{HS}}(a_{2,n}) = n+1$).
  - **Kato's Logarithmic Refined Swan Conductor vs. Kuhlmann Defect (All Dimensions $d \ge 1$):**
    `kato_log_rsw_vanishes_of_as_reducible`,
    `kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy`,
    `kato_rsw_as_leading_pole_ne_zero`, `ferocious_hs_higher_recurrence`,
    `purely_ramified_hs_exponential_blowup`, `unramified_hs_deriv_preserves_valRing`, and
    `ferocious_hs_deriv_coarse_blowup`.
-/

namespace MVLean.Research.LaurentDecidability.W8Sigma3WildDefect

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
open Polynomial

universe u v

/-! ## Section 1: Target 2A.1 — Generalized Katz–Gabber Additive `(W-Disj)` & Sharp Boundaries -/

section GeneralizedWildDisjunction

variable {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- A monic separable additive ($p$-linearized / Katz–Gabber / Moore) operator of rank `r ≥ 1`
over `K₀`: `L(X) = X^(p^r) + ∑_{j < r} coeff j * X^(p^j)` with `coeff 0 ≠ 0`. -/
structure SeparableAdditiveOp (K₀ : Type u) [Field K₀] where
  rank : ℕ
  rank_pos : 0 < rank
  coeff : Fin rank → K₀
  coeff_zero_ne : coeff ⟨0, rank_pos⟩ ≠ 0

namespace SeparableAdditiveOp

/-- Evaluate `L` on an element `x : K₀`: `x^(p^r) + ∑_{j < r} coeff j * x^(p^j)`. -/
def eval (L : SeparableAdditiveOp K₀) (p : ℕ) (x : K₀) : K₀ :=
  x ^ (p ^ L.rank) + ∑ j : Fin L.rank, L.coeff j * x ^ (p ^ (j : ℕ))

/-- Evaluate `L` on a polynomial `Q : Polynomial K₀`. -/
noncomputable def evalPoly (L : SeparableAdditiveOp K₀) (p : ℕ) (Q : Polynomial K₀) :
    Polynomial K₀ :=
  Q ^ (p ^ L.rank) + ∑ j : Fin L.rank, Polynomial.C (L.coeff j) * Q ^ (p ^ (j : ℕ))

/-- Map coefficients of `L` along a ring homomorphism `σ : K₀ →+* M`. -/
def map {M : Type*} [Field M] (σ : K₀ →+* M) (L : SeparableAdditiveOp K₀) :
    SeparableAdditiveOp M where
  rank := L.rank
  rank_pos := L.rank_pos
  coeff := fun j => σ (L.coeff j)
  coeff_zero_ne := fun h => L.coeff_zero_ne (σ.injective (by simpa using h))

/-- The standard Artin–Schreier operator `X^p - X` (`rank = 1`, `coeff 0 = -1`). -/
def asOp (K₀ : Type u) [Field K₀] : SeparableAdditiveOp K₀ where
  rank := 1
  rank_pos := Nat.one_pos
  coeff := fun _ => -1
  coeff_zero_ne := neg_ne_zero.mpr one_ne_zero

theorem asOp_eval (p : ℕ) (x : K₀) : (asOp K₀).eval p x = x ^ p - x := by
  unfold asOp eval
  rw [Fin.sum_univ_one]
  simp
  ring

theorem asOp_evalPoly (p : ℕ) (Q : Polynomial K₀) :
    (asOp K₀).evalPoly p Q = Q ^ p - Q := by
  unfold asOp evalPoly
  rw [Fin.sum_univ_one]
  simp
  ring

theorem eval_add (L : SeparableAdditiveOp K₀) (p : ℕ) [Fact p.Prime] [CharP K₀ p] (x y : K₀) :
    L.eval p (x + y) = L.eval p x + L.eval p y := by
  simp only [eval, add_pow_char_pow]
  have hsum : ∑ j : Fin L.rank, L.coeff j * (x ^ p ^ (j : ℕ) + y ^ p ^ (j : ℕ)) =
      ∑ j : Fin L.rank, (L.coeff j * x ^ p ^ (j : ℕ) + L.coeff j * y ^ p ^ (j : ℕ)) :=
    Finset.sum_congr rfl fun j _ => mul_add _ _ _
  rw [hsum, Finset.sum_add_distrib]
  ring

theorem eval_sub (L : SeparableAdditiveOp K₀) (p : ℕ) [Fact p.Prime] [CharP K₀ p] (x y : K₀) :
    L.eval p (x - y) = L.eval p x - L.eval p y := by
  have h := L.eval_add p (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem eval_zero (L : SeparableAdditiveOp K₀) (p : ℕ) [hp : Fact p.Prime] :
    L.eval p 0 = 0 := by
  simp only [eval, zero_pow (pow_ne_zero L.rank hp.out.ne_zero), zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zero_pow (pow_ne_zero (j : ℕ) hp.out.ne_zero), mul_zero]

theorem evalPoly_add (L : SeparableAdditiveOp K₀) (p : ℕ) [Fact p.Prime] [CharP K₀ p]
    (Q₁ Q₂ : Polynomial K₀) :
    L.evalPoly p (Q₁ + Q₂) = L.evalPoly p Q₁ + L.evalPoly p Q₂ := by
  simp only [evalPoly, add_pow_char_pow]
  have hsum : ∑ j : Fin L.rank, Polynomial.C (L.coeff j) * (Q₁ ^ p ^ (j : ℕ) + Q₂ ^ p ^ (j : ℕ)) =
      ∑ j : Fin L.rank, (Polynomial.C (L.coeff j) * Q₁ ^ p ^ (j : ℕ) +
        Polynomial.C (L.coeff j) * Q₂ ^ p ^ (j : ℕ)) :=
    Finset.sum_congr rfl fun j _ => mul_add _ _ _
  rw [hsum, Finset.sum_add_distrib]
  ring

theorem evalPoly_eval (L : SeparableAdditiveOp K₀) (p : ℕ) (Q : Polynomial K₀) (x : K₀) :
    (L.evalPoly p Q).eval x = L.eval p (Q.eval x) := by
  simp only [evalPoly, eval, Polynomial.eval_add, Polynomial.eval_pow]
  congr 1
  change Polynomial.evalRingHom x (∑ j : Fin L.rank, Polynomial.C (L.coeff j) * Q ^ p ^ (j : ℕ)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => by simp

theorem evalPoly_map {M : Type*} [Field M] (σ : K₀ →+* M) (L : SeparableAdditiveOp K₀)
    (p : ℕ) (Q : Polynomial K₀) :
    (L.evalPoly p Q).map σ = (L.map σ).evalPoly p (Q.map σ) := by
  simp only [evalPoly, map, Polynomial.map_add, Polynomial.map_pow]
  congr 1
  change Polynomial.mapRingHom σ (∑ j : Fin L.rank, Polynomial.C (L.coeff j) * Q ^ p ^ (j : ℕ)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => by simp

theorem evalPoly_coeff_zero (L : SeparableAdditiveOp K₀) (p : ℕ) [hp : Fact p.Prime]
    {Q : Polynomial K₀} (hQ0 : Q.coeff 0 = 0) :
    (L.evalPoly p Q).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, evalPoly_eval, ← Polynomial.coeff_zero_eq_eval_zero,
    hQ0, eval_zero L p]

end SeparableAdditiveOp

private lemma zpow_val_lt_w8 (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    {a b : ℤ} (hab : a < b) :
    (((Units.mk0 (v t) ht0) ^ b : ValGroup Γ₀) : Γ₀) <
      (((Units.mk0 (v t) ht0) ^ a : ValGroup Γ₀) : Γ₀) := by
  have ht_lt : Units.mk0 (v t) ht0 < 1 := by
    change ((Units.mk0 (v t) ht0 : ValGroup Γ₀) : Γ₀) < (1 : Γ₀)
    simpa using ht1
  have hd : 0 < b - a := sub_pos.mpr hab
  lift (b - a) to ℕ using hd.le with k hk
  have hk_ne : k ≠ 0 := by omega
  have hpow_lt : (Units.mk0 (v t) ht0) ^ k < 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    clear hk_ne hk hd
    induction j with
    | zero => simpa using ht_lt
    | succ j ih =>
      rw [pow_succ]
      calc (Units.mk0 (v t) ht0) ^ (j + 1) * Units.mk0 (v t) ht0
          < 1 * Units.mk0 (v t) ht0 := mul_lt_mul_left ih _
        _ = Units.mk0 (v t) ht0 := one_mul _
        _ < 1 := ht_lt
  have hmul : (Units.mk0 (v t) ht0) ^ b < (Units.mk0 (v t) ht0) ^ a := by
    have h1 : (Units.mk0 (v t) ht0) ^ b * ((Units.mk0 (v t) ht0) ^ a)⁻¹ < 1 := by
      rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg, ← hk, zpow_natCast]
      exact hpow_lt
    have h2 := mul_lt_mul_left h1 ((Units.mk0 (v t) ht0) ^ a)
    simpa [mul_assoc] using h2
  exact hmul

private lemma zpow_val_injective_w8 (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    {a b : ℤ}
    (heq : (((Units.mk0 (v t) ht0) ^ a : ValGroup Γ₀) : Γ₀) =
      (((Units.mk0 (v t) ht0) ^ b : ValGroup Γ₀) : Γ₀)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (zpow_val_lt_w8 v ht0 ht1 hlt).ne' heq
  · exact (zpow_val_lt_w8 v ht0 ht1 hgt).ne heq

private lemma val_inv_pow_eq_zpow_w8 (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (M d : ℕ) :
    ((v t ^ M)⁻¹) ^ d = (((Units.mk0 (v t) ht0) ^ (-((d : ℤ) * (M : ℤ))) : ValGroup Γ₀) : Γ₀) := by
  have h1 : ((Units.mk0 (v t) ht0) ^ (-((d : ℤ) * (M : ℤ))) : ValGroup Γ₀) =
      (((Units.mk0 (v t) ht0) ^ M)⁻¹) ^ d := by
    rw [← zpow_natCast _ M, ← zpow_neg, ← zpow_natCast _ d, ← zpow_mul, mul_comm (-(M : ℤ)) (d : ℤ)]
    ring_nf
  rw [h1]
  simp [Units.val_pow_eq_pow_val]

private lemma exists_common_val_bound {ι : Type*} (v : Valuation K₀ Γ₀) {t : K₀}
    (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (S : Finset ι) (f : ι → K₀) :
    ∃ B : ℤ, B ≤ 0 ∧ ∀ i ∈ S, v (f i) ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨B, hB0, hBS⟩ := ih
    by_cases hfa : f a = 0
    · refine ⟨B, hB0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hmem
      · rw [hfa, Valuation.map_zero]; exact zero_le
      · exact hBS i hmem
    · obtain ⟨ea, hea⟩ := hgen (f a) hfa
      refine ⟨min B ea, (min_le_left _ _).trans hB0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hmem
      · rw [hea]
        rcases eq_or_lt_of_le (min_le_right B ea) with h | h
        · rw [h]
        · exact (zpow_val_lt_w8 v ht0 ht1 h).le
      · refine (hBS i hmem).trans ?_
        rcases eq_or_lt_of_le (min_le_left B ea) with h | h
        · rw [h]
        · exact (zpow_val_lt_w8 v ht0 ht1 h).le

/-- **Henselian Open-Ball Invariance for Arbitrary Separable Additive Operators `L(X)`:**
Over any Henselian char-`p` valued field `(K₀, v, t)` (`0 < v t < 1`) with value group generated by
`v t`, for EVERY `L : SeparableAdditiveOp K₀` (`L(X) = X^(p^r) + ∑_{j<r} c_j X^(p^j)`, `c_0 ≠ 0`),
there exists `γ > 0` such that `v (y' - y) < γ → (y' ∈ L(K₀) ↔ y ∈ L(K₀))`!
Hence `L(K₀)` is valuation-clopen in `K₀` for every separable additive/Katz–Gabber operator `L`. -/
theorem henselian_additive_ball_invariance
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (L : SeparableAdditiveOp K₀) :
    ∃ γ : Γ₀, 0 < γ ∧ ∀ y y' : K₀, v (y' - y) < γ →
      ((∃ x : K₀, L.eval p x = y') ↔ (∃ x : K₀, L.eval p x = y)) := by
  let c₀ : K₀ := L.coeff ⟨0, L.rank_pos⟩
  have hc₀ : c₀ ≠ 0 := L.coeff_zero_ne
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_common_val_bound v ht0 ht1 hgen Finset.univ
    (fun j : Fin L.rank => L.coeff j * c₀⁻¹)
  obtain ⟨e₀, he₀⟩ := hgen c₀⁻¹ (inv_ne_zero hc₀)
  let B : ℤ := min B₁ e₀
  have hB0 : B ≤ 0 := (min_le_left _ _).trans hB₁0
  let k : ℕ := (-B).toNat + 1
  let s : K₀ := t ^ k
  have hs0 : v s ≠ 0 := by rw [show s = t ^ k from rfl, Valuation.map_pow]; exact pow_ne_zero k ht0
  have hvs_lt : v s < 1 := by
    have hk_pos : 0 < k := by omega
    have h1 := zpow_val_lt_w8 v ht0 ht1 (show (0 : ℤ) < (k : ℤ) by omega)
    simpa [s, zpow_natCast, Units.val_pow_eq_pow_val] using h1
  have hvs_le_invB : (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) * v s ≤ 1 := by
    have h1 : (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) * v s =
        (((Units.mk0 (v t) ht0) ^ (B + (k : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      have hpow : ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) * (Units.mk0 (v t) ht0) ^ k =
          (Units.mk0 (v t) ht0) ^ (B + (k : ℤ)) := by
        rw [← zpow_natCast _ k, ← zpow_add]
      simpa [s, Units.val_pow_eq_pow_val] using congrArg Units.val hpow
    rw [h1]
    have hBk : (0 : ℤ) < B + (k : ℤ) := by dsimp only [k]; omega
    have hlt := zpow_val_lt_w8 v ht0 ht1 hBk
    simpa using hlt.le
  have hinv_le : v c₀⁻¹ ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := by
    rw [he₀]
    dsimp only [B]
    rcases eq_or_lt_of_le (min_le_right B₁ e₀) with h | h
    · rw [h]
    · exact (zpow_val_lt_w8 v ht0 ht1 h).le
  have hcj_le : ∀ j : Fin L.rank,
      v (L.coeff j * c₀⁻¹) ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := fun j => by
    refine (hB₁ j (Finset.mem_univ j)).trans ?_
    dsimp only [B]
    rcases eq_or_lt_of_le (min_le_left B₁ e₀) with h | h
    · rw [h]
    · exact (zpow_val_lt_w8 v ht0 ht1 h).le
  -- Prove that every d with v d < v (c₀ * s) lies in L(K₀) via `newton_hensel_lift_with_val`!
  have hlift : ∀ d : K₀, v d < v (c₀ * s) → ∃ x : K₀, L.eval p x = d := by
    intro d hd
    -- Construct h(U) = c₀⁻¹ * s^(p^r - 1) * U^(p^r) + ∑_{j>0} c_j c₀⁻¹ s^(p^j - 1) U^(p^j) + U - (c₀ s)⁻¹ d
    have ha_top : c₀⁻¹ * s ^ (p ^ L.rank - 1) ∈ ValRing v := by
      rw [mem_valRing_iff, Valuation.map_mul, Valuation.map_pow]
      have hge1 : 1 ≤ p ^ L.rank - 1 := by
        have hp2 : 2 ≤ p := hp.out.two_le
        have hpr : p ≤ p ^ L.rank := Nat.le_self_pow L.rank_pos.ne' p
        omega
      have hsp : v s ^ (p ^ L.rank - 1) ≤ v s := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge1
        rw [hm, pow_add, pow_one]
        simpa using mul_le_mul_of_nonneg_left (pow_le_one' hvs_lt.le m) (zero_le : (0 : Γ₀) ≤ v s)
      exact (mul_le_mul hinv_le hsp zero_le zero_le).trans hvs_le_invB
    have ha_j : ∀ j : Fin L.rank, (L.coeff j * c₀⁻¹) * s ^ (p ^ (j : ℕ) - 1) ∈ ValRing v := by
      intro j
      by_cases hj0 : (j : ℕ) = 0
      · have hj_eq : j = ⟨0, L.rank_pos⟩ := Fin.ext hj0
        subst hj_eq
        rw [mem_valRing_iff]
        simp [c₀, mul_inv_cancel₀ hc₀]
      · rw [mem_valRing_iff, Valuation.map_mul, Valuation.map_pow]
        have hge1 : 1 ≤ p ^ (j : ℕ) - 1 := by
          have hp2 : 2 ≤ p := hp.out.two_le
          have hpj : p ≤ p ^ (j : ℕ) := Nat.le_self_pow hj0 p
          omega
        have hsp : v s ^ (p ^ (j : ℕ) - 1) ≤ v s := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge1
          rw [hm, pow_add, pow_one]
          simpa using mul_le_mul_of_nonneg_left (pow_le_one' hvs_lt.le m) (zero_le : (0 : Γ₀) ≤ v s)
        exact (mul_le_mul (hcj_le j) hsp zero_le zero_le).trans hvs_le_invB
    have hd_lt1 : v ((c₀ * s)⁻¹ * d) < 1 := by
      rw [Valuation.map_mul, map_inv₀]
      have hpos : 0 < v (c₀ * s) :=
        zero_lt_iff.mpr (by rw [Valuation.map_mul]; exact mul_ne_zero ((Valuation.ne_zero_iff v).mpr hc₀) hs0)
      have hmul := mul_lt_mul_of_pos_left hd (inv_pos.mpr hpos)
      rwa [inv_mul_cancel₀ hpos.ne'] at hmul
    let dO : ValRing v := ⟨(c₀ * s)⁻¹ * d, hd_lt1.le⟩
    let aTop : ValRing v := ⟨c₀⁻¹ * s ^ (p ^ L.rank - 1), ha_top⟩
    let aJ : Fin L.rank → ValRing v := fun j => ⟨(L.coeff j * c₀⁻¹) * s ^ (p ^ (j : ℕ) - 1), ha_j j⟩
    let f : Polynomial (ValRing v) :=
      Polynomial.C aTop * Polynomial.X ^ (p ^ L.rank) +
      (∑ j : Fin L.rank, Polynomial.C (aJ j) * Polynomial.X ^ (p ^ (j : ℕ))) -
      Polynomial.C dO
    have hf0 : v ((f.eval 0 : ValRing v) : K₀) < 1 := by
      have hev : ((f.eval 0 : ValRing v) : K₀) = -((c₀ * s)⁻¹ * d) := by
        have hsum0 : (∑ j : Fin L.rank, Polynomial.C (aJ j) * Polynomial.X ^ (p ^ (j : ℕ))).eval 0 = 0 := by
          change Polynomial.evalRingHom 0 _ = 0
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [zero_pow (pow_ne_zero (j : ℕ) hp.out.ne_zero)]
        have hf0' : f.eval 0 = -dO := by
          simp only [f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            zero_pow (pow_ne_zero L.rank hp.out.ne_zero), mul_zero, zero_add, hsum0, zero_sub]
        rw [hf0']; rfl
      rw [hev, Valuation.map_neg]
      exact hd_lt1
    have hf'0 : f.derivative.eval 0 = 1 := by
      have hp0 : (p : ValRing v) = 0 := by
        apply Subtype.ext; change (p : K₀) = 0; exact CharP.cast_eq_zero K₀ p
      have hpow_deriv : ∀ m : ℕ, 0 < m → (Polynomial.X ^ (p ^ m) : Polynomial (ValRing v)).derivative = 0 := by
        intro m hm
        rw [Polynomial.derivative_X_pow]
        have hcast : ((p ^ m : ℕ) : ValRing v) = 0 := by rw [Nat.cast_pow, hp0, zero_pow hm.ne']
        rw [hcast, map_zero, zero_mul]
      have hdf : f.derivative =
          ∑ j : Fin L.rank, (Polynomial.C (aJ j) * Polynomial.X ^ (p ^ (j : ℕ))).derivative := by
        simp only [f, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C,
          sub_zero, Polynomial.derivative_C_mul, hpow_deriv L.rank L.rank_pos, mul_zero, zero_add,
          Polynomial.derivative_sum]
      rw [hdf]
      change Polynomial.evalRingHom 0 _ = 1
      rw [map_sum, Finset.sum_eq_single ⟨0, L.rank_pos⟩]
      · simp only [pow_zero, pow_one, Polynomial.derivative_C_mul,
          Polynomial.derivative_X, mul_one, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        apply Subtype.ext
        change (L.coeff ⟨0, L.rank_pos⟩ * c₀⁻¹) * s ^ (1 - 1) = 1
        simp [c₀, mul_inv_cancel₀ hc₀]
      · intro j _ hjne
        have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 => hjne (Fin.ext h0)
        simp [hpow_deriv (j : ℕ) hj_pos]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hf'_ne : f.derivative.eval 0 ≠ 0 := by rw [hf'0]; exact one_ne_zero
    have hlt_sq : v ((f.eval 0 : ValRing v) : K₀) < v ((f.derivative.eval 0 : ValRing v) : K₀) ^ 2 := by
      rw [hf'0]
      simpa using hf0
    obtain ⟨u, hu_root, _, _, _⟩ := newton_hensel_lift_with_val v f 0 hf'_ne hlt_sq
    refine ⟨s * (u : K₀), ?_⟩
    have hrootK : ((f.eval u : ValRing v) : K₀) = 0 := by
      change ((f.eval u : ValRing v) : K₀) = ((0 : ValRing v) : K₀)
      exact congrArg Subtype.val hu_root
    have hsum_val : (((∑ j : Fin L.rank, Polynomial.C (aJ j) * Polynomial.X ^ (p ^ (j : ℕ))).eval u : ValRing v) : K₀) =
        ∑ j : Fin L.rank, (L.coeff j * c₀⁻¹) * s ^ (p ^ (j : ℕ) - 1) * (u : K₀) ^ (p ^ (j : ℕ)) := by
      have h1 : (∑ j : Fin L.rank, Polynomial.C (aJ j) * Polynomial.X ^ (p ^ (j : ℕ))).eval u =
          ∑ j : Fin L.rank, aJ j * u ^ (p ^ (j : ℕ)) := by
        change Polynomial.evalRingHom u _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [h1]
      change (algebraMap (ValRing v) K₀) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => rfl
    have heq0 : c₀⁻¹ * s ^ (p ^ L.rank - 1) * (u : K₀) ^ (p ^ L.rank) +
        (∑ j : Fin L.rank, (L.coeff j * c₀⁻¹) * s ^ (p ^ (j : ℕ) - 1) * (u : K₀) ^ (p ^ (j : ℕ))) -
        (c₀ * s)⁻¹ * d = 0 := by
      have hf_ev : ((f.eval u : ValRing v) : K₀) =
          c₀⁻¹ * s ^ (p ^ L.rank - 1) * (u : K₀) ^ (p ^ L.rank) +
          (((∑ j : Fin L.rank, Polynomial.C (aJ j) * Polynomial.X ^ (p ^ (j : ℕ))).eval u : ValRing v) : K₀) -
          (c₀ * s)⁻¹ * d := by
        simp only [f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rfl
      rwa [hf_ev, hsum_val] at hrootK
    have hcs_ne : c₀ * s ≠ 0 := mul_ne_zero hc₀ ((Valuation.ne_zero_iff v).mp hs0)
    have hmul_cs := congrArg (fun z => (c₀ * s) * z) heq0
    have hcancel_d : c₀ * s * ((c₀ * s)⁻¹ * d) = d := by rw [← mul_assoc, mul_inv_cancel₀ hcs_ne, one_mul]
    rw [mul_zero, mul_sub, mul_add, hcancel_d, Finset.mul_sum] at hmul_cs
    have htop_eq : c₀ * s * (c₀⁻¹ * s ^ (p ^ L.rank - 1) * (u : K₀) ^ (p ^ L.rank)) =
        (s * (u : K₀)) ^ (p ^ L.rank) := by
      have hpr1 : 1 ≤ p ^ L.rank := Nat.one_le_pow L.rank p hp.out.pos
      have hs_pow : s * s ^ (p ^ L.rank - 1) = s ^ (p ^ L.rank) := by
        rw [← pow_succ', Nat.sub_add_cancel hpr1]
      rw [mul_pow, ← hs_pow]
      calc c₀ * s * (c₀⁻¹ * s ^ (p ^ L.rank - 1) * (u : K₀) ^ (p ^ L.rank))
          = (c₀ * c₀⁻¹) * (s * s ^ (p ^ L.rank - 1)) * (u : K₀) ^ (p ^ L.rank) := by ring
        _ = 1 * (s * s ^ (p ^ L.rank - 1)) * (u : K₀) ^ (p ^ L.rank) := by rw [mul_inv_cancel₀ hc₀]
        _ = s * s ^ (p ^ L.rank - 1) * (u : K₀) ^ (p ^ L.rank) := by ring
    have hsum_eq : ∑ j : Fin L.rank, c₀ * s * ((L.coeff j * c₀⁻¹) * s ^ (p ^ (j : ℕ) - 1) * (u : K₀) ^ (p ^ (j : ℕ))) =
        ∑ j : Fin L.rank, L.coeff j * (s * (u : K₀)) ^ (p ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpj1 : 1 ≤ p ^ (j : ℕ) := Nat.one_le_pow (j : ℕ) p hp.out.pos
      have hs_pow : s * s ^ (p ^ (j : ℕ) - 1) = s ^ (p ^ (j : ℕ)) := by
        rw [← pow_succ', Nat.sub_add_cancel hpj1]
      rw [mul_pow, ← hs_pow]
      calc c₀ * s * (L.coeff j * c₀⁻¹ * s ^ (p ^ (j : ℕ) - 1) * (u : K₀) ^ (p ^ (j : ℕ)))
          = (c₀ * c₀⁻¹) * L.coeff j * (s * s ^ (p ^ (j : ℕ) - 1)) * (u : K₀) ^ (p ^ (j : ℕ)) := by ring
        _ = 1 * L.coeff j * (s * s ^ (p ^ (j : ℕ) - 1)) * (u : K₀) ^ (p ^ (j : ℕ)) := by
            rw [mul_inv_cancel₀ hc₀]
        _ = L.coeff j * (s * s ^ (p ^ (j : ℕ) - 1) * (u : K₀) ^ (p ^ (j : ℕ))) := by ring
    rw [htop_eq, hsum_eq] at hmul_cs
    exact sub_eq_zero.mp hmul_cs
  refine ⟨v (c₀ * s), zero_lt_iff.mpr (by
    rw [Valuation.map_mul]; exact mul_ne_zero ((Valuation.ne_zero_iff v).mpr hc₀) hs0),
    fun y y' hclose => ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := hlift (y' - y) hclose
    refine ⟨x - u, ?_⟩
    rw [L.eval_sub p, hx, hu]; ring
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := hlift (y' - y) hclose
    refine ⟨x + u, ?_⟩
    rw [L.eval_add p, hx, hu]; ring

/-- **High-Pole Valuation Obstruction for Arbitrary Separable Additive Operators `L(X)`:**
For any `L : SeparableAdditiveOp K₀`, there exists a threshold `M_L ≥ 0` such that if
`v y = v(t)^(-m)` with `M_L < m` and `¬ (p ^ L.rank : ℤ) ∣ m`, then `y ∉ L(K₀)`! -/
theorem not_mem_additive_of_neg_val_ndvd
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (L : SeparableAdditiveOp K₀) :
    ∃ M_L : ℤ, 0 ≤ M_L ∧ ∀ {y : K₀} {m : ℤ}, M_L < m → ¬ (p ^ L.rank : ℤ) ∣ m →
      v y = ((Units.mk0 (v t) ht0) ^ (-m) : ValGroup Γ₀) →
      ∀ x : K₀, L.eval p x ≠ y := by
  obtain ⟨B, hB0, hB⟩ := exists_common_val_bound v ht0 ht1 hgen Finset.univ L.coeff
  refine ⟨(-B) * ((p ^ L.rank : ℤ) + 1), mul_nonneg (neg_nonneg.mpr hB0) (by positivity),
    fun {y} {m} hm hndvd hvy x hx => ?_⟩
  let γB : Γ₀ := (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀)
  have hγB_ge1 : (1 : Γ₀) ≤ γB := by
    rcases eq_or_lt_of_le hB0 with h0 | hlt
    · simp [γB, h0]
    · have h1 := zpow_val_lt_w8 v ht0 ht1 hlt
      simpa [γB] using h1.le
  -- First show `γB < v x`
  have hγB_lt_vx : γB < v x := by
    by_contra hle
    push Not at hle
    have hsum_le : v (∑ j : Fin L.rank, L.coeff j * x ^ (p ^ (j : ℕ))) ≤ γB ^ (p ^ L.rank + 1) := by
      have hS : ∀ (S : Finset (Fin L.rank)),
          v (∑ j ∈ S, L.coeff j * x ^ (p ^ (j : ℕ))) ≤ γB ^ (p ^ L.rank + 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          refine (v.map_add _ _).trans (max_le ?_ ih)
          rw [Valuation.map_mul, Valuation.map_pow]
          have h1 : v (L.coeff a) * v x ^ (p ^ (a : ℕ)) ≤ γB * γB ^ (p ^ (a : ℕ)) :=
            mul_le_mul (hB a (Finset.mem_univ a)) (pow_le_pow_left' hle _) zero_le zero_le
          refine h1.trans ?_
          rw [← pow_succ']
          have hle_exp : p ^ (a : ℕ) + 1 ≤ p ^ L.rank + 1 := by
            have := Nat.pow_le_pow_right hp.out.pos a.2.le
            omega
          exact pow_le_pow_right₀ hγB_ge1 hle_exp
      exact hS Finset.univ
    have htop_le : v (x ^ (p ^ L.rank)) ≤ γB ^ (p ^ L.rank + 1) := by
      rw [Valuation.map_pow]
      exact (pow_le_pow_left' hle _).trans (pow_le_pow_right₀ hγB_ge1 (Nat.le_succ _))
    have hvy_le : v y ≤ γB ^ (p ^ L.rank + 1) := by
      rw [← hx, SeparableAdditiveOp.eval]
      exact (v.map_add _ _).trans (max_le htop_le hsum_le)
    have hγB_pow : γB ^ (p ^ L.rank + 1) =
        (((Units.mk0 (v t) ht0) ^ (B * ((p ^ L.rank : ℤ) + 1)) : ValGroup Γ₀) : Γ₀) := by
      have h1 : ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) ^ (p ^ L.rank + 1) =
          (Units.mk0 (v t) ht0) ^ (B * ((p ^ L.rank : ℤ) + 1)) := by
        rw [← zpow_natCast _ (p ^ L.rank + 1), ← zpow_mul]
        congr 1
      simpa [γB, Units.val_pow_eq_pow_val] using congrArg Units.val h1
    rw [hvy, hγB_pow] at hvy_le
    have hlt_exp : -m < B * ((p ^ L.rank : ℤ) + 1) := by linarith
    exact not_lt_of_ge hvy_le (zpow_val_lt_w8 v ht0 ht1 hlt_exp)
  -- Since `γB < v x`, `x^(p^r)` strictly dominates every lower term `L.coeff j * x^(p^j)`!
  have hvx_gt1 : 1 < v x := lt_of_le_of_lt hγB_ge1 hγB_lt_vx
  have hpos_top : 0 < v (x ^ (p ^ L.rank)) := by
    rw [Valuation.map_pow]; exact pow_pos (zero_lt_one.trans hvx_gt1) _
  have hsum_lt : v (∑ j : Fin L.rank, L.coeff j * x ^ (p ^ (j : ℕ))) < v (x ^ (p ^ L.rank)) := by
    have hS : ∀ (S : Finset (Fin L.rank)),
        v (∑ j ∈ S, L.coeff j * x ^ (p ^ (j : ℕ))) < v (x ^ (p ^ L.rank)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using hpos_top
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        have hpos_pj : 0 < v x ^ (p ^ (a : ℕ)) := pow_pos (zero_lt_one.trans hvx_gt1) _
        have h1 : v (L.coeff a) * v x ^ (p ^ (a : ℕ)) < v x * v x ^ (p ^ (a : ℕ)) :=
          mul_lt_mul_of_pos_right ((hB a (Finset.mem_univ a)).trans_lt hγB_lt_vx) hpos_pj
        refine h1.trans_le ?_
        rw [← pow_succ']
        have hle_exp : p ^ (a : ℕ) + 1 ≤ p ^ L.rank := by
          have hp2 : 2 ≤ p := hp.out.two_le
          have h1' : p ^ (a : ℕ) * p ≤ p ^ L.rank := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right hp.out.pos a.2
          have hpos_pa : 1 ≤ p ^ (a : ℕ) := Nat.one_le_pow _ p hp.out.pos
          nlinarith
        exact pow_le_pow_right₀ hvx_gt1.le hle_exp
    exact hS Finset.univ
  have hvy_eq : v y = v x ^ (p ^ L.rank) := by
    rw [← hx, SeparableAdditiveOp.eval, v.map_add_of_distinct_val hsum_lt.ne',
      max_eq_left hsum_lt.le, Valuation.map_pow]
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff v).mp (zero_lt_one.trans hvx_gt1).ne'
  obtain ⟨k, hk⟩ := hgen x hx0
  have hpow : v y = (((Units.mk0 (v t) ht0) ^ ((p ^ L.rank : ℤ) * k) : ValGroup Γ₀) : Γ₀) := by
    rw [hvy_eq, hk]
    have h1 : ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀) ^ (p ^ L.rank) =
        (Units.mk0 (v t) ht0) ^ ((p ^ L.rank : ℤ) * k) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]; push_cast; rfl
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
  have heq : -m = (p ^ L.rank : ℤ) * k := zpow_val_injective_w8 v ht0 ht1 (hvy.symm.trans hpow)
  exact hndvd ⟨-k, by linarith⟩

/-- **Iterated $p^r$-Cartier Decomposition:**
From 1-step $p$-Cartier decomposition `a = ∑_{i < p} c_i^p t^i`, every `a : K₀` admits a
`p^r`-Cartier decomposition `a = ∑_{i < p^r} c_i^(p^r) t^i` for every `r : ℕ`. -/
theorem cartier_pow_decomp
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] (t : K₀)
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) :
    ∀ (r : ℕ) (a : K₀), ∃ c : Fin (p ^ r) → K₀,
      a = ∑ i : Fin (p ^ r), c i ^ (p ^ r) * t ^ (i : ℕ) := by
  intro r
  induction r with
  | zero =>
    intro a
    refine ⟨fun _ => a, ?_⟩
    rw [pow_zero, Fin.sum_univ_one]
    simp
  | succ r ih =>
    intro a
    obtain ⟨d, hd⟩ := ih a
    have hstep : ∀ i : Fin (p ^ r), ∃ e : Fin p → K₀, d i = ∑ j : Fin p, e j ^ p * t ^ (j : ℕ) :=
      fun i => hcartier (d i)
    choose e he using hstep
    have hsum_pow : ∀ (S : Finset (Fin p)) (f : Fin p → K₀),
        (∑ j ∈ S, f j) ^ (p ^ r) = ∑ j ∈ S, f j ^ (p ^ r) := by
      intro S f
      classical
      induction S using Finset.induction_on with
      | empty => simp [zero_pow (pow_ne_zero r hp.out.ne_zero)]
      | insert a S ha ihS => rw [Finset.sum_insert ha, add_pow_char_pow, ihS, Finset.sum_insert ha]
    have hpr_pos : 0 < p ^ r := pow_pos hp.out.pos r
    let c : Fin (p ^ (r + 1)) → K₀ := fun m =>
      e ⟨m.1 % p ^ r, Nat.mod_lt m.1 hpr_pos⟩
        ⟨m.1 / p ^ r, (Nat.div_lt_iff_lt_mul hpr_pos).mpr (by rw [mul_comm, ← pow_succ]; exact m.2)⟩
    refine ⟨c, ?_⟩
    rw [hd]
    have hrewrite : ∑ i : Fin (p ^ r), d i ^ p ^ r * t ^ (i : ℕ) =
        ∑ i : Fin (p ^ r), ∑ j : Fin p, e i j ^ (p ^ (r + 1)) * t ^ ((i : ℕ) + p ^ r * (j : ℕ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i, hsum_pow Finset.univ (fun j => e i j ^ p * t ^ (j : ℕ)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ', pow_add]
      ring
    rw [hrewrite, ← Finset.sum_product']
    refine Finset.sum_bij (fun (ij : Fin (p ^ r) × Fin p) _ =>
        ⟨ij.1.1 + p ^ r * ij.2.1, by
          have h1 : ij.1.1 < p ^ r := ij.1.2
          have h2 : ij.2.1 + 1 ≤ p := ij.2.2
          rw [pow_succ]
          nlinarith⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ heq => by
        have hval : a₁.1.1 + p ^ r * a₁.2.1 = a₂.1.1 + p ^ r * a₂.2.1 := congrArg Fin.val heq
        have h1 : a₁.1.1 = a₂.1.1 := by
          have hm1 : (a₁.1.1 + p ^ r * a₁.2.1) % p ^ r = a₁.1.1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a₁.1.2]
          have hm2 : (a₂.1.1 + p ^ r * a₂.2.1) % p ^ r = a₂.1.1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a₂.1.2]
          rw [← hm1, ← hm2, hval]
        have h2 : a₁.2.1 = a₂.2.1 := by
          have : p ^ r * a₁.2.1 = p ^ r * a₂.2.1 := by omega
          exact Nat.eq_of_mul_eq_mul_left hpr_pos this
        exact Prod.ext (Fin.ext h1) (Fin.ext h2))
      (fun m _ => by
        refine ⟨(⟨m.1 % p ^ r, Nat.mod_lt m.1 hpr_pos⟩,
          ⟨m.1 / p ^ r, (Nat.div_lt_iff_lt_mul hpr_pos).mpr (by rw [mul_comm, ← pow_succ]; exact m.2)⟩),
          Finset.mem_univ _, Fin.ext ?_⟩
        exact Nat.mod_add_div m.1 (p ^ r))
      (fun ij _ => by
        dsimp only [c]
        have hmod : (ij.1.1 + p ^ r * ij.2.1) % p ^ r = ij.1.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ij.1.2]
        have hdiv : (ij.1.1 + p ^ r * ij.2.1) / p ^ r = ij.2.1 := by
          rw [Nat.add_mul_div_left _ _ hpr_pos, Nat.div_eq_of_lt ij.1.2, zero_add]
        have hlt_prod : ij.1.1 + ij.2.1 * p ^ r < p * p ^ r := by
          have h1 := ij.1.2; have h2 := ij.2.2; nlinarith
        have he_eq : e ij.1 ij.2 =
            e ⟨(ij.1.1 + p ^ r * ij.2.1) % p ^ r, Nat.mod_lt _ hpr_pos⟩
              ⟨(ij.1.1 + p ^ r * ij.2.1) / p ^ r, (Nat.div_lt_iff_lt_mul hpr_pos).mpr (by
                rw [mul_comm (p ^ r) ij.2.1]; exact hlt_prod)⟩ := by
          congr 1 <;> exact (Fin.ext (by assumption)).symm
        rw [he_eq])

private lemma val_ndvd_of_cartier_pow_zero_const
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    {r : ℕ} (c : Fin (p ^ r) → K₀) (hc0 : c ⟨0, pow_pos hp.out.pos r⟩ = 0)
    (hne : (∑ i : Fin (p ^ r), c i ^ (p ^ r) * t ^ (i : ℕ)) ≠ 0) :
    ∃ e : ℤ, v (∑ i : Fin (p ^ r), c i ^ (p ^ r) * t ^ (i : ℕ)) = ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) ∧
      ¬ (p ^ r : ℤ) ∣ e := by
  have hterm : ∀ i : Fin (p ^ r),
      v (c i ^ (p ^ r) * t ^ (i : ℕ)) = v (c i) ^ (p ^ r) * v t ^ (i : ℕ) := fun i => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  have huniq : ∀ i j : Fin (p ^ r), i ≠ j → c i ≠ 0 → c j ≠ 0 →
      v (c i ^ (p ^ r) * t ^ (i : ℕ)) ≠ v (c j ^ (p ^ r) * t ^ (j : ℕ)) := fun i j hij hci hcj heq => by
    rw [hterm, hterm] at heq
    obtain ⟨mi, hmi⟩ := hgen (c i) hci
    obtain ⟨mj, hmj⟩ := hgen (c j) hcj
    rw [hmi, hmj] at heq
    have h1 : (((Units.mk0 (v t) ht0) ^ mi : ValGroup Γ₀) : Γ₀) ^ (p ^ r) * v t ^ (i : ℕ) =
        (((Units.mk0 (v t) ht0) ^ ((p ^ r : ℤ) * mi + (i : ℕ)) : ValGroup Γ₀) : Γ₀) := by
      have hp1 : ((Units.mk0 (v t) ht0) ^ mi : ValGroup Γ₀) ^ (p ^ r) * (Units.mk0 (v t) ht0) ^ (i : ℕ) =
          (Units.mk0 (v t) ht0) ^ ((p ^ r : ℤ) * mi + (i : ℕ)) := by
        rw [← zpow_natCast _ (p ^ r), ← zpow_mul, mul_comm mi _, ← zpow_natCast _ (i : ℕ), ← zpow_add]
        push_cast; rfl
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hp1
    have h2 : (((Units.mk0 (v t) ht0) ^ mj : ValGroup Γ₀) : Γ₀) ^ (p ^ r) * v t ^ (j : ℕ) =
        (((Units.mk0 (v t) ht0) ^ ((p ^ r : ℤ) * mj + (j : ℕ)) : ValGroup Γ₀) : Γ₀) := by
      have hp2 : ((Units.mk0 (v t) ht0) ^ mj : ValGroup Γ₀) ^ (p ^ r) * (Units.mk0 (v t) ht0) ^ (j : ℕ) =
          (Units.mk0 (v t) ht0) ^ ((p ^ r : ℤ) * mj + (j : ℕ)) := by
        rw [← zpow_natCast _ (p ^ r), ← zpow_mul, mul_comm mj _, ← zpow_natCast _ (j : ℕ), ← zpow_add]
        push_cast; rfl
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hp2
    rw [h1, h2] at heq
    have hexp := zpow_val_injective_w8 v ht0 ht1 heq
    have hdiv : ((p ^ r : ℕ) : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) :=
      ⟨mj - mi, by push_cast; linarith⟩
    apply hij
    apply Fin.ext
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · have hdiv' : p ^ r ∣ (j.1 - i.1) := by
        obtain ⟨q, hq⟩ := hdiv
        have hq' : ((j.1 - i.1 : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) * (-q) := by
          rw [Nat.cast_sub hlt.le]; linarith
        exact Int.natCast_dvd_natCast.mp ⟨-q, hq'⟩
      exact absurd hdiv' (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    · have hdiv' : p ^ r ∣ (i.1 - j.1) := by
        obtain ⟨q, hq⟩ := hdiv
        have hq' : ((i.1 - j.1 : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) * q := by
          rw [Nat.cast_sub hgt.le]; linarith
        exact Int.natCast_dvd_natCast.mp ⟨q, hq'⟩
      exact absurd hdiv' (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hne_fin : (Finset.univ : Finset (Fin (p ^ r))).Nonempty :=
    ⟨⟨0, pow_pos hp.out.pos r⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (p ^ r)))
    (fun i => v (c i ^ (p ^ r) * t ^ (i : ℕ))) hne_fin
  have hmax_ne : c imax ≠ 0 := by
    intro h0
    apply hne
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle := himax i (Finset.mem_univ i)
    rw [h0, zero_pow (pow_ne_zero r hp.out.ne_zero), zero_mul, Valuation.map_zero] at hle
    exact (Valuation.zero_iff v).mp (le_zero_iff.mp hle)
  have hmax_pos : 0 < v (c imax ^ (p ^ r) * t ^ (imax : ℕ)) := by
    rw [hterm]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hmax_ne))
      (pow_ne_zero _ ht0))
  have hval_eq : v (∑ i : Fin (p ^ r), c i ^ (p ^ r) * t ^ (i : ℕ)) =
      v (c imax ^ (p ^ r) * t ^ (imax : ℕ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ imax)]
    have hrest_lt : v (∑ i ∈ Finset.univ.erase imax, c i ^ (p ^ r) * t ^ (i : ℕ)) <
        v (c imax ^ (p ^ r) * t ^ (imax : ℕ)) := by
      have hsum : ∀ (s : Finset (Fin (p ^ r))),
          (∀ i ∈ s, v (c i ^ (p ^ r) * t ^ (i : ℕ)) < v (c imax ^ (p ^ r) * t ^ (imax : ℕ))) →
          v (∑ i ∈ s, c i ^ (p ^ r) * t ^ (i : ℕ)) < v (c imax ^ (p ^ r) * t ^ (imax : ℕ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simpa using hmax_pos
        | insert a s ha ih =>
          intro hall
          rw [Finset.sum_insert ha]
          exact (v.map_add _ _).trans_lt (max_lt
            (hall a (Finset.mem_insert_self a s))
            (ih fun i hi => hall i (Finset.mem_insert_of_mem hi)))
      refine hsum _ fun i hi => ?_
      have hi_ne : i ≠ imax := (Finset.mem_erase.mp hi).1
      by_cases hci : c i = 0
      · rw [hci, zero_pow (pow_ne_zero r hp.out.ne_zero), zero_mul, Valuation.map_zero]; exact hmax_pos
      · exact lt_of_le_of_ne (himax i (Finset.mem_univ i)) (huniq i imax hi_ne hci hmax_ne)
    rw [v.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le]
  have himax_pos : 0 < (imax : ℕ) := by
    by_contra h0
    have hzero : imax = ⟨0, pow_pos hp.out.pos r⟩ := Fin.ext (show imax.1 = 0 by omega)
    rw [hzero] at hmax_ne
    exact hmax_ne hc0
  obtain ⟨m, hm⟩ := hgen (c imax) hmax_ne
  refine ⟨(p ^ r : ℤ) * m + (imax : ℕ), ?_, ?_⟩
  · rw [hval_eq, hterm, hm]
    have hpow : ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀) ^ (p ^ r) * (Units.mk0 (v t) ht0) ^ (imax : ℕ) =
        (Units.mk0 (v t) ht0) ^ ((p ^ r : ℤ) * m + (imax : ℕ)) := by
      rw [← zpow_natCast _ (p ^ r), ← zpow_mul, mul_comm m _, ← zpow_natCast _ (imax : ℕ), ← zpow_add]
      push_cast; rfl
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow
  · rintro ⟨q, hq⟩
    have hdvd_nat : p ^ r ∣ (imax : ℕ) := by
      have hdvd_int : (p ^ r : ℤ) ∣ ((imax : ℕ) : ℤ) := ⟨q - m, by linarith⟩
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_int)
    exact Nat.not_dvd_of_pos_of_lt himax_pos imax.2 hdvd_nat

/-- **$p^r$-Cartier Reduction of Polar Polynomials Modulo Any Separable Additive Operator `L`:**
Every `P : Polynomial K₀` with `P.coeff 0 = 0` decomposes as `P = L.evalPoly p Q + R` with
`Q.coeff 0 = 0`, `R.coeff 0 = 0`, `R.natDegree ≤ degBound`, and if `R ≠ 0`, then
`v (R.coeff R.natDegree) = v(t)^e` with `p^L.rank ∣ R.natDegree → ¬ (p^L.rank : ℤ) ∣ e`. -/
theorem polar_cartier_reduction_additive
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (L : SeparableAdditiveOp K₀) :
    ∀ (degBound : ℕ) (P : Polynomial K₀), P.natDegree ≤ degBound → P.coeff 0 = 0 →
      ∃ Q R : Polynomial K₀,
        Q.coeff 0 = 0 ∧ R.coeff 0 = 0 ∧ R.natDegree ≤ degBound ∧ P = L.evalPoly p Q + R ∧
        (R ≠ 0 → ∃ e : ℤ,
          v (R.coeff R.natDegree) = ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) ∧
          (p ^ L.rank ∣ R.natDegree → ¬ (p ^ L.rank : ℤ) ∣ e)) := by
  let r := L.rank
  have hpr_ge2 : 2 ≤ p ^ r := by
    have hp2 : 2 ≤ p := hp.out.two_le
    exact hp2.trans (Nat.le_self_pow L.rank_pos.ne' p)
  intro degBound
  induction degBound with
  | zero =>
    intro P hdeg hP0
    have hPzero : P = 0 := by
      ext k
      cases k with
      | zero => exact hP0
      | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨0, 0, by simp, by simp, by simp, ?_, fun h => absurd rfl h⟩
    have hL0 : L.evalPoly p 0 = 0 := by
      rw [SeparableAdditiveOp.evalPoly, zero_pow (pow_ne_zero L.rank hp.out.ne_zero), zero_add]
      refine Finset.sum_eq_zero fun j _ => by rw [zero_pow (pow_ne_zero (j : ℕ) hp.out.ne_zero), mul_zero]
    rw [hPzero, hL0, add_zero]
  | succ D ih =>
    intro P hdeg hP0
    by_cases hlt : P.natDegree ≤ D
    · obtain ⟨Q, R, hQ0, hR0, hRdeg, hPeq, hRred⟩ := ih P hlt hP0
      exact ⟨Q, R, hQ0, hR0, hRdeg.trans (Nat.le_succ D), hPeq, hRred⟩
    · have hDeq : P.natDegree = D + 1 := by omega
      by_cases hprD : p ^ r ∣ (D + 1)
      · obtain ⟨k, hk⟩ := hprD
        have hk_pos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        obtain ⟨c, hc⟩ := cartier_pow_decomp p t hcartier r (P.coeff (D + 1))
        let c₀ : K₀ := c ⟨0, pow_pos hp.out.pos r⟩
        let Q₁ : Polynomial K₀ := Polynomial.monomial k c₀
        have hQ₁_0 : Q₁.coeff 0 = 0 := by
          simp [Q₁, Polynomial.coeff_monomial, hk_pos.ne']
        let c' : Fin (p ^ r) → K₀ := fun i => if i.1 = 0 then 0 else c i
        let r_lead : K₀ := ∑ i : Fin (p ^ r), c' i ^ (p ^ r) * t ^ (i : ℕ)
        have hlead_eq : P.coeff (D + 1) - c₀ ^ (p ^ r) = r_lead := by
          rw [hc]
          have hsingle : c₀ ^ (p ^ r) =
              ∑ i : Fin (p ^ r), (if i.1 = 0 then c i ^ (p ^ r) * t ^ (i : ℕ) else 0) := by
            rw [Finset.sum_eq_single ⟨0, pow_pos hp.out.pos r⟩]
            · simp [c₀]
            · intro i _ hi
              have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hsingle, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [c']
          split_ifs with hi
          · simp [zero_pow (pow_ne_zero r hp.out.ne_zero)]
          · simp
        let P_lo : Polynomial K₀ := P - L.evalPoly p Q₁ - Polynomial.monomial (D + 1) r_lead
        have hQ₁_pow : Q₁ ^ (p ^ r) = Polynomial.monomial (D + 1) (c₀ ^ (p ^ r)) := by
          dsimp only [Q₁]
          rw [Polynomial.monomial_pow, mul_comm k (p ^ r), ← hk]
        have hPlo_0 : P_lo.coeff 0 = 0 := by
          simp [P_lo, hP0, L.evalPoly_coeff_zero p hQ₁_0, Polynomial.coeff_monomial]
        have hlower_coeff : ∀ (m : ℕ), D < m →
            (∑ j : Fin L.rank, Polynomial.C (L.coeff j) * Q₁ ^ (p ^ (j : ℕ))).coeff m = 0 := by
          intro m hm
          change (Polynomial.lcoeff K₀ m) _ = 0
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          dsimp only [Q₁]
          rw [Polynomial.monomial_pow, Polynomial.C_mul_monomial]
          change (Polynomial.monomial (k * p ^ (j : ℕ)) (L.coeff j * c₀ ^ p ^ (j : ℕ))).coeff m = 0
          rw [Polynomial.coeff_monomial]
          have hdeg_lt : k * p ^ (j : ℕ) < D + 1 := by
            have hj_lt : p ^ (j : ℕ) < p ^ r := Nat.pow_lt_pow_right hp.out.one_lt j.2
            have h1 : k * p ^ (j : ℕ) < k * p ^ r := Nat.mul_lt_mul_of_pos_left hj_lt hk_pos
            have h2 : k * p ^ r = D + 1 := by rw [hk, mul_comm]
            omega
          exact Finsupp.single_eq_of_ne (by omega)
        have hPlo_deg : P_lo.natDegree ≤ D := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          dsimp only [P_lo]
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, SeparableAdditiveOp.evalPoly,
            Polynomial.coeff_add, hQ₁_pow, hlower_coeff m hm, add_zero]
          by_cases hmD : m = D + 1
          · subst hmD
            simp [Polynomial.coeff_monomial, hlead_eq]
          · have hm_gt : P.natDegree < m := by omega
            simp [Polynomial.coeff_monomial, Ne.symm hmD,
              Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt]
        obtain ⟨Q_lo, R_lo, hQlo0, hRlo0, hRlo_deg, hPlo_eq, hRlo_red⟩ := ih P_lo hPlo_deg hPlo_0
        by_cases hr0 : r_lead = 0
        · refine ⟨Q₁ + Q_lo, R_lo, by simp [hQ₁_0, hQlo0], hRlo0, hRlo_deg.trans (Nat.le_succ D), ?_, hRlo_red⟩
          rw [L.evalPoly_add p]
          have hP_rec : P = L.evalPoly p Q₁ + P_lo := by
            dsimp only [P_lo]; rw [hr0, Polynomial.monomial_zero_right, sub_zero]; ring
          rw [hP_rec, hPlo_eq]; ring
        · let R := Polynomial.monomial (D + 1) r_lead + R_lo
          have hR_deg : R.natDegree = D + 1 := by
            apply le_antisymm
            · exact (Polynomial.natDegree_add_le _ _).trans
                (max_le (Polynomial.natDegree_monomial_le r_lead) (hRlo_deg.trans (Nat.le_succ D)))
            · apply Polynomial.le_natDegree_of_ne_zero
              have hRlo_D1 : R_lo.coeff (D + 1) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [R, Polynomial.coeff_monomial, hRlo_D1, hr0]
          have hR_coeff : R.coeff (D + 1) = r_lead := by
            have hRlo_D1 : R_lo.coeff (D + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [R, Polynomial.coeff_monomial, hRlo_D1]
          refine ⟨Q₁ + Q_lo, R, by simp [hQ₁_0, hQlo0], by simp [R, hRlo0, Polynomial.coeff_monomial],
            hR_deg.le, ?_, fun _ => ?_⟩
          · rw [L.evalPoly_add p]
            have hP_rec : P = L.evalPoly p Q₁ + Polynomial.monomial (D + 1) r_lead + P_lo := by
              dsimp only [P_lo]; ring
            rw [hP_rec, hPlo_eq]; dsimp only [R]; ring
          · rw [hR_deg, hR_coeff]
            obtain ⟨e, hve, hndvd⟩ :=
              val_ndvd_of_cartier_pow_zero_const v p ht0 ht1 hgen c' (by simp [c']) hr0
            exact ⟨e, hve, fun _ => hndvd⟩
      · let P_lo : Polynomial K₀ := P - Polynomial.monomial (D + 1) (P.coeff (D + 1))
        have hPlo_0 : P_lo.coeff 0 = 0 := by simp [P_lo, hP0, Polynomial.coeff_monomial]
        have hPlo_deg : P_lo.natDegree ≤ D := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          by_cases hmD : m = D + 1
          · subst hmD; simp [P_lo, Polynomial.coeff_monomial]
          · have hm_gt : P.natDegree < m := by omega
            simp [P_lo, Polynomial.coeff_monomial, Ne.symm hmD,
              Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt]
        obtain ⟨Q_lo, R_lo, hQlo0, hRlo0, hRlo_deg, hPlo_eq, _⟩ := ih P_lo hPlo_deg hPlo_0
        have hlead_ne : P.coeff (D + 1) ≠ 0 := by
          rw [← hDeq]
          refine Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => ?_)
          rw [h0, Polynomial.natDegree_zero] at hDeq
          omega
        let R := Polynomial.monomial (D + 1) (P.coeff (D + 1)) + R_lo
        have hR_deg : R.natDegree = D + 1 := by
          apply le_antisymm
          · exact (Polynomial.natDegree_add_le _ _).trans
              (max_le (Polynomial.natDegree_monomial_le _) (hRlo_deg.trans (Nat.le_succ D)))
          · apply Polynomial.le_natDegree_of_ne_zero
            have hRlo_D1 : R_lo.coeff (D + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [R, Polynomial.coeff_monomial, hRlo_D1, hlead_ne]
        have hR_coeff : R.coeff (D + 1) = P.coeff (D + 1) := by
          have hRlo_D1 : R_lo.coeff (D + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [R, Polynomial.coeff_monomial, hRlo_D1]
        refine ⟨Q_lo, R, hQlo0, by simp [R, hRlo0, Polynomial.coeff_monomial], hR_deg.le, ?_, fun _ => ?_⟩
        · have hP_rec : P = Polynomial.monomial (D + 1) (P.coeff (D + 1)) + P_lo := by
            dsimp only [P_lo]; ring
          rw [hP_rec, hPlo_eq]; dsimp only [R]; ring
        · rw [hR_deg, hR_coeff]
          obtain ⟨e, hve⟩ := hgen (P.coeff (D + 1)) hlead_ne
          exact ⟨e, hve, fun hdvd => absurd hdvd hprD⟩

/-- Standard Artin–Schreier specialization of `polar_cartier_reduction_additive`. -/
theorem polar_cartier_reduction_pub
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) :
    ∀ (degBound : ℕ) (P : Polynomial K₀), P.natDegree ≤ degBound → P.coeff 0 = 0 →
      ∃ Q R : Polynomial K₀,
        Q.coeff 0 = 0 ∧ R.coeff 0 = 0 ∧ R.natDegree ≤ degBound ∧ P = Q ^ p - Q + R ∧
        (R ≠ 0 → ∃ e : ℤ,
          v (R.coeff R.natDegree) = ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) ∧
          (p ∣ R.natDegree → ¬ (p : ℤ) ∣ e)) := by
  intro degBound P hdeg hP0
  obtain ⟨Q, R, hQ0, hR0, hRdeg, hPeq, hRred⟩ :=
    polar_cartier_reduction_additive v p ht0 ht1 hgen hcartier (SeparableAdditiveOp.asOp K₀)
      degBound P hdeg hP0
  rw [SeparableAdditiveOp.asOp_evalPoly] at hPeq
  refine ⟨Q, R, hQ0, hR0, hRdeg, hPeq, fun hR => ?_⟩
  simpa [SeparableAdditiveOp.asOp] using hRred hR

/-- Factor out the exact `p`-power part of a positive natural number `D`:
`D = p^a * D'` with `¬ p ∣ D'` and `0 < D'`. -/
private lemma exists_p_part_factor (p : ℕ) [hp : Fact p.Prime] :
    ∀ D : ℕ, 0 < D → ∃ a D' : ℕ, 0 < D' ∧ ¬ p ∣ D' ∧ D = p ^ a * D' := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD
    by_cases hpD : p ∣ D
    · obtain ⟨k, hk⟩ := hpD
      have hk_pos : 0 < k := by
        by_contra h0; have : k = 0 := by omega
        subst this; omega
      have hk_lt : k < D := by
        have hp2 : 2 ≤ p := hp.out.two_le
        nlinarith
      obtain ⟨a, D', hD'pos, hndvd, hkeq⟩ := ih k hk_lt hk_pos
      refine ⟨a + 1, D', hD'pos, hndvd, ?_⟩
      rw [hk, hkeq, pow_succ']; ring
    · exact ⟨0, D, hD, hpD, by simp⟩

set_option maxHeartbeats 1200000 in
/-- Core single-branch avoidance lemma for arbitrary separable additive operator `L` of rank `r ≤ R`:
for ANY nonzero `p^r`-Cartier-reduced polar polynomial `R_poly`, there exists `s₀` such that for
ANY `s ≥ s₀` with `p ∤ s`, there exists `K₁₀` such that for ALL `K₁ ≥ K₁₀`, setting `M = p^R * K₁`
and `u = (t^M)⁻¹ + (t^(M - s))⁻¹`, `R_poly.eval u + b₀ + g_val ∉ L(K₀)` whenever `v g_val < 1`! -/
private theorem single_reduced_additive_branch_avoided
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (L : SeparableAdditiveOp K₀) (Rmax : ℕ) (hRle : L.rank ≤ Rmax)
    (R_poly : Polynomial K₀) (hR0 : R_poly.coeff 0 = 0) (hRne : R_poly ≠ 0)
    (e : ℤ) (hve : v (R_poly.coeff R_poly.natDegree) = ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀))
    (hndvd_prD : p ^ L.rank ∣ R_poly.natDegree → ¬ (p ^ L.rank : ℤ) ∣ e)
    (b₀ : K₀) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ¬ p ∣ s →
      ∃ K₁₀ : ℕ, ∀ K₁ : ℕ, K₁₀ ≤ K₁ →
        let M := p ^ Rmax * K₁
        s < M ∧
        ∀ g_val : K₀, v g_val < 1 →
          ¬ ∃ x : K₀, L.eval p x = R_poly.eval ((t ^ M)⁻¹ + (t ^ (M - s))⁻¹) + b₀ + g_val := by
  classical
  let r := L.rank
  let pr := p ^ r
  let pR := p ^ Rmax
  have hpr_pos : 0 < pr := pow_pos hp.out.pos r
  have hpr_dvd_pR : pr ∣ pR := Nat.pow_dvd_pow p hRle
  obtain ⟨qR, hqR⟩ := hpr_dvd_pR
  have hqR_pos : 0 < qR := by
    by_contra h0; have : qR = 0 := by omega
    rw [this, mul_zero] at hqR
    exact (pow_pos hp.out.pos Rmax).ne' hqR
  obtain ⟨M_L, hM_L0, hobs_L⟩ := not_mem_additive_of_neg_val_ndvd v p ht0 ht1 hgen L
  obtain ⟨B_L, hBL0, hBL⟩ := exists_common_val_bound v ht0 ht1 hgen Finset.univ L.coeff
  let D := R_poly.natDegree
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    apply hRne; ext k
    cases k with
    | zero => exact hR0
    | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_common_val_bound v ht0 ht1 hgen (R_poly.support.erase D) R_poly.coeff
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_common_val_bound v ht0 ht1 hgen ({()} : Finset Unit) (fun _ => b₀)
  let B : ℤ := min B₁ B₂
  have hB0 : B ≤ 0 := (min_le_left _ _).trans hB₁0
  have hBb : v b₀ ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := by
    refine (hB₂ () (Finset.mem_singleton_self ())).trans ?_
    dsimp only [B]
    rcases eq_or_lt_of_le (min_le_right B₁ B₂) with h | h
    · rw [h]
    · exact (zpow_val_lt_w8 v ht0 ht1 h).le
  have hBs : ∀ i ∈ R_poly.support.erase D, v (R_poly.coeff i) ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) :=
    fun i hi => by
      refine (hB₁ i hi).trans ?_
      dsimp only [B]
      rcases eq_or_lt_of_le (min_le_left B₁ B₂) with h | h
      · rw [h]
      · exact (zpow_val_lt_w8 v ht0 ht1 h).le
  have hval_u : ∀ (s M : ℕ), 0 < s → s < M →
      v ((t ^ M)⁻¹ + (t ^ (M - s))⁻¹) = (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
    intro s M hs hlt
    have h1 : v ((t ^ M)⁻¹) = (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [map_inv₀, Valuation.map_pow]
      have h := val_inv_pow_eq_zpow_w8 v ht0 M 1
      simp only [pow_one, Nat.cast_one, one_mul] at h; exact h
    have h2 : v ((t ^ (M - s))⁻¹) = (((Units.mk0 (v t) ht0) ^ (-((M - s : ℕ) : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [map_inv₀, Valuation.map_pow]
      have h := val_inv_pow_eq_zpow_w8 v ht0 (M - s) 1
      simp only [pow_one, Nat.cast_one, one_mul] at h; exact h
    have hlt2 : v ((t ^ (M - s))⁻¹) < v ((t ^ M)⁻¹) := by
      rw [h1, h2]; exact zpow_val_lt_w8 v ht0 ht1 (by omega)
    rw [v.map_add_of_distinct_val hlt2.ne', max_eq_left hlt2.le, h1]
  by_cases hpre : (pr : ℤ) ∣ e
  · -- Case 2: `p^r ∣ e`, so by `p^r`-Cartier reduction `¬ p^r ∣ D`!
    have hndvd_D : ¬ pr ∣ D := fun hd => hndvd_prD hd (by exact_mod_cast hpre)
    -- Factor `D = p^a * D'` with `¬ p ∣ D'` and `a < r`!
    obtain ⟨a, D', hD'pos, hndvd_D', hDeq_fact⟩ := exists_p_part_factor p D hD_pos
    have ha_lt_r : a < r := by
      by_contra hge
      have hle : r ≤ a := Nat.le_of_not_lt hge
      apply hndvd_D
      exact (Nat.pow_dvd_pow p hle).trans ⟨D', hDeq_fact⟩
    obtain ⟨c, hc⟩ := cartier_pow_decomp p t hcartier r (R_poly.coeff D)
    let c₀ : K₀ := c ⟨0, hpr_pos⟩
    let c' : Fin pr → K₀ := fun i => if i.1 = 0 then 0 else c i
    let δ : K₀ := ∑ i : Fin pr, c' i ^ pr * t ^ (i : ℕ)
    have hc_split : R_poly.coeff D = c₀ ^ pr + δ := by
      rw [hc]
      have hsingle : c₀ ^ pr = ∑ i : Fin pr, (if i.1 = 0 then c i ^ pr * t ^ (i : ℕ) else 0) := by
        rw [Finset.sum_eq_single ⟨0, hpr_pos⟩]
        · simp [c₀]
        · intro i _ hi
          have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c', pr]
      split_ifs with hi
      · rw [zero_pow (pow_ne_zero r hp.out.ne_zero), zero_mul, add_zero]
      · simp
    -- Valuation bound on `c₀`: `v c₀ ≤ v(t)^(e / p^r)`
    have hvc₀ : v c₀ ≤ (((Units.mk0 (v t) ht0) ^ (e / (pr : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      by_cases hc₀0 : c₀ = 0
      · rw [hc₀0, Valuation.map_zero]; exact zero_le
      · obtain ⟨mc₀, hmc₀⟩ := hgen c₀ hc₀0
        have hvc₀p : v (c₀ ^ pr) ≤ v (R_poly.coeff D) := by
          by_cases hδ0 : δ = 0
          · rw [hc_split, hδ0, add_zero]
          · obtain ⟨e', hve', hndvd_e'⟩ :=
              val_ndvd_of_cartier_pow_zero_const v p ht0 ht1 hgen c' (by simp [c']) hδ0
            have hne_val : v (c₀ ^ pr) ≠ v δ := by
              rw [Valuation.map_pow, hmc₀, hve']
              intro heq
              have h1 : (((Units.mk0 (v t) ht0) ^ mc₀ : ValGroup Γ₀) : Γ₀) ^ pr =
                  (((Units.mk0 (v t) ht0) ^ ((pr : ℤ) * mc₀) : ValGroup Γ₀) : Γ₀) := by
                have : ((Units.mk0 (v t) ht0) ^ mc₀ : ValGroup Γ₀) ^ pr =
                    (Units.mk0 (v t) ht0) ^ ((pr : ℤ) * mc₀) := by
                  rw [← zpow_natCast _ pr, ← zpow_mul, mul_comm mc₀ _]
                simpa [Units.val_pow_eq_pow_val] using congrArg Units.val this
              rw [h1] at heq
              have hexp := zpow_val_injective_w8 v ht0 ht1 heq
              exact hndvd_e' ⟨mc₀, by exact_mod_cast hexp.symm⟩
            rw [hc_split, v.map_add_of_distinct_val hne_val]
            exact le_max_left _ _
        rw [Valuation.map_pow, hmc₀, hve] at hvc₀p
        have h1 : (((Units.mk0 (v t) ht0) ^ mc₀ : ValGroup Γ₀) : Γ₀) ^ pr =
            (((Units.mk0 (v t) ht0) ^ ((pr : ℤ) * mc₀) : ValGroup Γ₀) : Γ₀) := by
          have : ((Units.mk0 (v t) ht0) ^ mc₀ : ValGroup Γ₀) ^ pr =
              (Units.mk0 (v t) ht0) ^ ((pr : ℤ) * mc₀) := by
            rw [← zpow_natCast _ pr, ← zpow_mul, mul_comm mc₀ _]
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val this
        rw [h1] at hvc₀p
        have he_le : e ≤ (pr : ℤ) * mc₀ := by
          by_contra hlt; push Not at hlt
          exact not_lt_of_ge hvc₀p (zpow_val_lt_w8 v ht0 ht1 hlt)
        have hmc₀_ge : e / (pr : ℤ) ≤ mc₀ := by
          obtain ⟨q, hq⟩ := hpre
          have hprZ : (0 : ℤ) < (pr : ℤ) := by exact_mod_cast hpr_pos
          rw [hq, Int.mul_ediv_cancel_left q hprZ.ne']
          rw [hq] at he_le; nlinarith
        rw [hmc₀]
        rcases eq_or_lt_of_le hmc₀_ge with h | h
        · rw [h]
        · exact (zpow_val_lt_w8 v ht0 ht1 h).le
    -- Determine `s₀` based on whether `δ = 0` or `δ ≠ 0`
    have hex_s0 : ∃ s₀ : ℕ, 1 ≤ s₀ ∧
        (δ ≠ 0 → ∃ e' : ℤ, v δ = ((Units.mk0 (v t) ht0) ^ e' : ValGroup Γ₀) ∧
          ¬ (p ^ r : ℤ) ∣ e' ∧ e' < e + (s₀ : ℤ)) := by
      by_cases hδ0 : δ = 0
      · exact ⟨1, le_rfl, fun h => absurd hδ0 h⟩
      · obtain ⟨e', hve', hndvd_e'⟩ :=
          val_ndvd_of_cartier_pow_zero_const v p ht0 ht1 hgen c' (by simp [c']) hδ0
        refine ⟨max 1 ((e' - e).toNat + 1), le_max_left _ _, fun _ => ⟨e', hve', hndvd_e', ?_⟩⟩
        have h1 : ((e' - e).toNat : ℤ) + 1 ≤ (max 1 ((e' - e).toNat + 1) : ℕ) := by
          exact_mod_cast le_max_right 1 ((e' - e).toNat + 1)
        omega
    obtain ⟨s₀, hs₀1, hs₀_prop⟩ := hex_s0
    refine ⟨s₀, fun s hs hndvd_s => ?_⟩
    have hs_pos : 0 < s := by omega
    let shift : ℕ := p ^ a * s
    have hshift_ge_s : s ≤ shift := by
      have hpa1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.out.pos
      dsimp only [shift]; nlinarith
    have hndvd_shift : ¬ pr ∣ shift := by
      rintro ⟨q, hq⟩
      have hdiv : p ^ (r - a) ∣ s := by
        have hr_eq : r = a + (r - a) := by omega
        have hpr_eq : pr = p ^ a * p ^ (r - a) := by dsimp only [pr]; rw [← pow_add, ← hr_eq]
        rw [hpr_eq] at hq
        have hcancel : s = p ^ (r - a) * q := by
          have : p ^ a * s = p ^ a * (p ^ (r - a) * q) := by dsimp only [shift] at hq; linarith
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos a) this
        exact ⟨q, hcancel⟩
      have hp_dvd_pra : p ∣ p ^ (r - a) := dvd_pow_self p (by omega)
      exact hndvd_s (hp_dvd_pra.trans hdiv)
    let c₀_neg : ℕ := (-(e / (pr : ℤ))).toNat
    let K₁₀ : ℕ := shift + (e - B).toNat + e.toNat + pr * c₀_neg + (-B_L).toNat + M_L.toNat + 10
    refine ⟨K₁₀, fun K₁ hK₁ => ?_⟩
    let M := pR * K₁
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpR_ge2 : 2 ≤ pR := hp2.trans (Nat.le_self_pow (Nat.lt_of_lt_of_le L.rank_pos hRle).ne' p)
    have hK1_gt_shift : shift < K₁ := by dsimp only [K₁₀] at hK₁; omega
    have hM_gt_s : s < M := by dsimp only [M]; nlinarith
    refine ⟨hM_gt_s, fun g_val hg_lt ⟨x, hx⟩ => ?_⟩
    let u : K₀ := (t ^ M)⁻¹ + (t ^ (M - s))⁻¹
    have hvu : v u = (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) :=
      hval_u s M hs_pos hM_gt_s
    -- Subtract `L(w)` where `w = c₀ * (t ^ (D * qR * K₁))⁻¹` so `w^(p^r) = c₀^(p^r) * ((t^M)⁻¹)^D`!
    let w : K₀ := c₀ * (t ^ (D * qR * K₁))⁻¹
    have hwp_eq : w ^ pr = c₀ ^ pr * ((t ^ M)⁻¹) ^ D := by
      dsimp only [w, M]
      rw [mul_pow, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, hqR]
      congr 2; ring
    have hshifted : L.eval p (x - w) = R_poly.eval u + b₀ + g_val - L.eval p w := by
      rw [L.eval_sub p, hx]
    -- Lucas/Frobenius binomial expansion of `u^D = ((t^M)⁻¹ + (t^(M-s))⁻¹)^(p^a * D')`!
    let A : K₀ := ((t ^ M)⁻¹) ^ (p ^ a)
    let C : K₀ := ((t ^ (M - s))⁻¹) ^ (p ^ a)
    have hu_pow : u ^ D = ((t ^ M)⁻¹) ^ D + (D' : K₀) * A ^ (D' - 1) * C +
        ∑ j ∈ Finset.Ico 2 (D' + 1), (D'.choose j : K₀) * A ^ (D' - j) * C ^ j := by
      have hu_pa : u ^ (p ^ a) = C + A := by
        dsimp only [u, A, C]; rw [add_pow_char_pow, add_comm]
      have hAD' : A ^ D' = ((t ^ M)⁻¹) ^ D := by
        dsimp only [A]; rw [← pow_mul, hDeq_fact]
      rw [hDeq_fact, pow_mul, hu_pa, add_pow]
      have h0 : 0 ∈ Finset.range (D' + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0]
      have h1 : 1 ∈ (Finset.range (D' + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h1]
      have hset : ((Finset.range (D' + 1)).erase 0).erase 1 = Finset.Ico 2 (D' + 1) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset]
      have ht0_eq : C ^ 0 * A ^ (D' - 0) * (D'.choose 0 : K₀) = ((t ^ M)⁻¹) ^ D := by
        simp [hAD']
      have ht1_eq : C ^ 1 * A ^ (D' - 1) * (D'.choose 1 : K₀) = (D' : K₀) * A ^ (D' - 1) * C := by
        simp only [pow_one, Nat.choose_one_right]; ring
      have hsum_eq : ∑ j ∈ Finset.Ico 2 (D' + 1), C ^ j * A ^ (D' - j) * (D'.choose j : K₀) =
          ∑ j ∈ Finset.Ico 2 (D' + 1), (D'.choose j : K₀) * A ^ (D' - j) * C ^ j :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [ht0_eq, ht1_eq, hsum_eq, ← hDeq_fact]
      exact (add_assoc _ _ _).symm
    let T_delta : K₀ := δ * ((t ^ M)⁻¹) ^ D
    let T_lin : K₀ := R_poly.coeff D * ((D' : K₀) * A ^ (D' - 1) * C)
    let T_higher : K₀ := R_poly.coeff D *
      ∑ j ∈ Finset.Ico 2 (D' + 1), (D'.choose j : K₀) * A ^ (D' - j) * C ^ j
    let T_wlo : K₀ := -(∑ j : Fin L.rank, L.coeff j * w ^ (p ^ (j : ℕ)))
    let T_rest : K₀ := (∑ i ∈ R_poly.support.erase D, R_poly.coeff i * u ^ i) + b₀ + g_val + T_wlo
    have hsplit_all : R_poly.eval u + b₀ + g_val - L.eval p w = T_delta + T_lin + (T_higher + T_rest) := by
      have hD_mem : D ∈ R_poly.support :=
        Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hRne)
      have hR_eval : R_poly.eval u = R_poly.coeff D * u ^ D + ∑ i ∈ R_poly.support.erase D, R_poly.coeff i * u ^ i := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ hD_mem]
      rw [hR_eval, hu_pow, SeparableAdditiveOp.eval, hwp_eq]
      dsimp only [T_delta, T_lin, T_higher, T_wlo, T_rest]
      rw [hc_split]; ring
    have hvA : ∀ k : ℕ, v (A ^ k) =
        (((Units.mk0 (v t) ht0) ^ (-((k : ℤ) * (p ^ a : ℤ) * (M : ℤ))) : ValGroup Γ₀) : Γ₀) := fun k => by
      dsimp only [A]
      rw [← pow_mul, Valuation.map_pow, map_inv₀, Valuation.map_pow, val_inv_pow_eq_zpow_w8 v ht0 M (p ^ a * k)]
      congr 2; push_cast; ring
    have hvC : ∀ k : ℕ, v (C ^ k) =
        (((Units.mk0 (v t) ht0) ^ (-((k : ℤ) * (p ^ a : ℤ) * ((M - s : ℕ) : ℤ))) : ValGroup Γ₀) : Γ₀) := fun k => by
      dsimp only [C]
      rw [← pow_mul, Valuation.map_pow, map_inv₀, Valuation.map_pow,
        val_inv_pow_eq_zpow_w8 v ht0 (M - s) (p ^ a * k)]
      congr 2; push_cast; ring
    -- Valuation of `T_lin = v(t)^(e + shift - D * M)`
    have hv_Tlin : v T_lin = (((Units.mk0 (v t) ht0) ^ (e + (shift : ℤ) - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      dsimp only [T_lin]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hve,
        val_natCast_eq_one_of_charP v p hndvd_D', one_mul, hvA (D' - 1),
        show v C = (((Units.mk0 (v t) ht0) ^ (-((1 : ℤ) * (p ^ a : ℤ) * ((M - s : ℕ) : ℤ))) : ValGroup Γ₀) : Γ₀) by
          simpa [pow_one] using hvC 1]
      have h3 : ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) *
          ((Units.mk0 (v t) ht0) ^ (-(((D' - 1 : ℕ) : ℤ) * (p ^ a : ℤ) * (M : ℤ))) *
           (Units.mk0 (v t) ht0) ^ (-((1 : ℤ) * (p ^ a : ℤ) * ((M - s : ℕ) : ℤ)))) =
          (Units.mk0 (v t) ht0) ^ (e + (shift : ℤ) - (D : ℤ) * (M : ℤ)) := by
        rw [← zpow_add, ← zpow_add]
        congr 1
        have hD'1 : ((D' - 1 : ℕ) : ℤ) = (D' : ℤ) - 1 := by omega
        have hMs : ((M - s : ℕ) : ℤ) = (M : ℤ) - (s : ℤ) := by omega
        have hDZ : (D : ℤ) = (p ^ a : ℤ) * (D' : ℤ) := by exact_mod_cast hDeq_fact
        have hshZ : (shift : ℤ) = (p ^ a : ℤ) * (s : ℤ) := by exact_mod_cast rfl
        rw [hD'1, hMs, hDZ, hshZ]; ring
      exact_mod_cast h3
    have hpos_Tlin : 0 < v T_lin := by
      rw [hv_Tlin]
      exact zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ (e + (shift : ℤ) - (D : ℤ) * (M : ℤ))).ne_zero
    -- Bound `T_higher < v T_lin`
    have hv_Thigher : v T_higher < v T_lin := by
      dsimp only [T_higher]
      rw [Valuation.map_mul, hve]
      have hinner : v (∑ j ∈ Finset.Ico 2 (D' + 1), (D'.choose j : K₀) * A ^ (D' - j) * C ^ j) <
          (((Units.mk0 (v t) ht0) ^ ((shift : ℤ) - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
        have hsum_lt : ∀ (S : Finset ℕ), (∀ j ∈ S, 2 ≤ j ∧ j ≤ D') →
            v (∑ j ∈ S, (D'.choose j : K₀) * A ^ (D' - j) * C ^ j) <
              (((Units.mk0 (v t) ht0) ^ ((shift : ℤ) - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            simp only [Finset.sum_empty, Valuation.map_zero]
            exact zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ ((shift : ℤ) - (D : ℤ) * (M : ℤ))).ne_zero
          | insert j S hj ih =>
            intro hmem
            rw [Finset.sum_insert hj]
            have ⟨hj2, hjD'⟩ := hmem j (Finset.mem_insert_self j S)
            refine (v.map_add _ _).trans_lt (max_lt ?_ (ih fun k hk => hmem k (Finset.mem_insert_of_mem hk)))
            rw [Valuation.map_mul, Valuation.map_mul, hvA (D' - j), hvC j]
            have hnat : v (D'.choose j : K₀) ≤ 1 := by
              by_cases hdvd : p ∣ D'.choose j
              · obtain ⟨q, hq⟩ := hdvd
                have : (D'.choose j : K₀) = 0 := by rw [hq, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
                rw [this, Valuation.map_zero]; exact zero_le
              · rw [val_natCast_eq_one_of_charP v p hdvd]
            have hle1 : v (D'.choose j : K₀) *
                (((Units.mk0 (v t) ht0) ^ (-(((D' - j : ℕ) : ℤ) * (p ^ a : ℤ) * (M : ℤ))) : ValGroup Γ₀) : Γ₀) ≤
                (((Units.mk0 (v t) ht0) ^ (-(((D' - j : ℕ) : ℤ) * (p ^ a : ℤ) * (M : ℤ))) : ValGroup Γ₀) : Γ₀) := by
              simpa using mul_le_mul_of_nonneg_right hnat (zero_le : (0 : Γ₀) ≤ _)
            have hle2 := mul_le_mul_of_nonneg_right hle1
              (zero_le : (0 : Γ₀) ≤ (((Units.mk0 (v t) ht0) ^ (-((j : ℤ) * (p ^ a : ℤ) * ((M - s : ℕ) : ℤ))) : ValGroup Γ₀) : Γ₀))
            have hprod : v (D'.choose j : K₀) *
                (((Units.mk0 (v t) ht0) ^ (-(((D' - j : ℕ) : ℤ) * (p ^ a : ℤ) * (M : ℤ))) : ValGroup Γ₀) : Γ₀) *
                (((Units.mk0 (v t) ht0) ^ (-((j : ℤ) * (p ^ a : ℤ) * ((M - s : ℕ) : ℤ))) : ValGroup Γ₀) : Γ₀) ≤
                (((Units.mk0 (v t) ht0) ^ ((j : ℤ) * (shift : ℤ) - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
              refine hle2.trans_eq ?_
              have h3 : ((Units.mk0 (v t) ht0) ^ (-(((D' - j : ℕ) : ℤ) * (p ^ a : ℤ) * (M : ℤ))) : ValGroup Γ₀) *
                  (Units.mk0 (v t) ht0) ^ (-((j : ℤ) * (p ^ a : ℤ) * ((M - s : ℕ) : ℤ))) =
                  (Units.mk0 (v t) ht0) ^ ((j : ℤ) * (shift : ℤ) - (D : ℤ) * (M : ℤ)) := by
                rw [← zpow_add]; congr 1
                have hDj : ((D' - j : ℕ) : ℤ) = (D' : ℤ) - (j : ℤ) := by omega
                have hMs : ((M - s : ℕ) : ℤ) = (M : ℤ) - (s : ℤ) := by omega
                have hDZ : (D : ℤ) = (p ^ a : ℤ) * (D' : ℤ) := by exact_mod_cast hDeq_fact
                have hshZ : (shift : ℤ) = (p ^ a : ℤ) * (s : ℤ) := by exact_mod_cast rfl
                rw [hDj, hMs, hDZ, hshZ]; ring
              exact_mod_cast h3
            refine hprod.trans_lt (zpow_val_lt_w8 v ht0 ht1 ?_)
            have hj2Z : (2 : ℤ) ≤ (j : ℤ) := by omega
            have hsh1Z : (1 : ℤ) ≤ (shift : ℤ) := by omega
            nlinarith
        exact hsum_lt _ fun j hj => by have := Finset.mem_Ico.mp hj; omega
      have hpos_e : (0 : Γ₀) < (((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) : Γ₀) :=
        zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ e).ne_zero
      rw [hv_Tlin]
      have hmul := mul_lt_mul_of_pos_left hinner hpos_e
      refine hmul.trans_eq ?_
      have h3 : ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) *
          (Units.mk0 (v t) ht0) ^ ((shift : ℤ) - (D : ℤ) * (M : ℤ)) =
          (Units.mk0 (v t) ht0) ^ (e + (shift : ℤ) - (D : ℤ) * (M : ℤ)) := by
        rw [← zpow_add]; ring_nf
      exact_mod_cast h3
    -- Bound `T_rest < v T_lin`
    have hK1_big : (shift : ℤ) + ((e - B).toNat : ℤ) + (e.toNat : ℤ) + (pr : ℤ) * (c₀_neg : ℤ) +
        ((-B_L).toNat : ℤ) + (M_L.toNat : ℤ) + 10 ≤ (K₁ : ℤ) := by
      exact_mod_cast hK₁
    have hM_eq : (M : ℤ) = (pR : ℤ) * (K₁ : ℤ) := by exact_mod_cast rfl
    have hD1Z : (1 : ℤ) ≤ (D : ℤ) := by omega
    have hpR2Z : (2 : ℤ) ≤ (pR : ℤ) := by exact_mod_cast hpR_ge2
    have hK1_nn : (0 : ℤ) ≤ (K₁ : ℤ) := Int.natCast_nonneg K₁
    have hv_Trest : v T_rest < v T_lin := by
      dsimp only [T_rest]
      refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
      · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
          · -- Lower terms of R_poly
            have hsum_lt : ∀ (S : Finset ℕ), (∀ i ∈ S, v (R_poly.coeff i * u ^ i) < v T_lin) →
                v (∑ i ∈ S, R_poly.coeff i * u ^ i) < v T_lin := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro _; simpa using hpos_Tlin
              | insert a S ha ih =>
                intro hall; rw [Finset.sum_insert ha]
                exact (v.map_add _ _).trans_lt (max_lt
                  (hall a (Finset.mem_insert_self a S))
                  (ih fun i hi => hall i (Finset.mem_insert_of_mem hi)))
            refine hsum_lt _ fun i hi => ?_
            have hi_ne : i ≠ D := (Finset.mem_erase.mp hi).1
            have hi_lt : i < D := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)) hi_ne
            rw [hv_Tlin, Valuation.map_mul, Valuation.map_pow, hvu]
            have hle1 : v (R_poly.coeff i) * (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) ^ i ≤
                (((Units.mk0 (v t) ht0) ^ (B - (i : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
              have hmul := mul_le_mul_of_nonneg_right (hBs i hi)
                (zero_le : (0 : Γ₀) ≤ (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) ^ i)
              refine hmul.trans_eq ?_
              have h3 : ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) * ((Units.mk0 (v t) ht0) ^ (-(M : ℤ))) ^ i =
                  (Units.mk0 (v t) ht0) ^ (B - (i : ℤ) * (M : ℤ)) := by
                rw [← zpow_natCast _ i, ← zpow_mul, ← zpow_add]; ring_nf
              exact_mod_cast h3
            refine hle1.trans_lt (zpow_val_lt_w8 v ht0 ht1 ?_)
            have hiZ : (i : ℤ) + 1 ≤ (D : ℤ) := by omega
            have heB : e - B ≤ ((e - B).toNat : ℤ) := Int.self_le_toNat _
            have hM_ge_K1 : (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith
            nlinarith
          · -- b₀
            rw [hv_Tlin]
            refine hBb.trans_lt (zpow_val_lt_w8 v ht0 ht1 ?_)
            have heB : e - B ≤ ((e - B).toNat : ℤ) := Int.self_le_toNat _
            have hM_ge_K1 : (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith
            nlinarith
        · -- g_val
          rw [hv_Tlin]
          refine hg_lt.trans (by
            have h1 : (1 : Γ₀) = (((Units.mk0 (v t) ht0) ^ (0 : ℤ) : ValGroup Γ₀) : Γ₀) := by simp
            rw [h1]
            exact zpow_val_lt_w8 v ht0 ht1 (by
              have he : e ≤ (e.toNat : ℤ) := Int.self_le_toNat _
              have hM_ge_K1 : (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith
              nlinarith))
      · -- T_wlo = -(∑_{j < r} L.coeff j * w^(p^j))
        dsimp only [T_wlo]
        rw [Valuation.map_neg]
        have hS : ∀ (S : Finset (Fin L.rank)),
            v (∑ j ∈ S, L.coeff j * w ^ (p ^ (j : ℕ))) < v T_lin := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using hpos_Tlin
          | insert j S hj ih =>
            rw [Finset.sum_insert hj]
            refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
            dsimp only [w]
            rw [hv_Tlin, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, map_inv₀,
              Valuation.map_pow, mul_pow, val_inv_pow_eq_zpow_w8 v ht0 (D * qR * K₁) (p ^ (j : ℕ))]
            have hvw_le : v c₀ ^ (p ^ (j : ℕ)) ≤
                (((Units.mk0 (v t) ht0) ^ ((p ^ (j : ℕ) : ℤ) * (e / (pr : ℤ))) : ValGroup Γ₀) : Γ₀) := by
              refine (pow_le_pow_left' hvc₀ (p ^ (j : ℕ))).trans_eq ?_
              have h3 : ((Units.mk0 (v t) ht0) ^ (e / (pr : ℤ)) : ValGroup Γ₀) ^ (p ^ (j : ℕ)) =
                  (Units.mk0 (v t) ht0) ^ ((p ^ (j : ℕ) : ℤ) * (e / (pr : ℤ))) := by
                rw [← zpow_natCast, ← zpow_mul, mul_comm]; push_cast; rfl
              simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h3
            have hmul1 := mul_le_mul (hBL j (Finset.mem_univ j))
              (mul_le_mul_of_nonneg_right hvw_le
                (zero_le : (0 : Γ₀) ≤ (((Units.mk0 (v t) ht0) ^ (-((p ^ (j : ℕ) : ℤ) * ((D * qR * K₁ : ℕ) : ℤ))) : ValGroup Γ₀) : Γ₀)))
              zero_le zero_le
            have hcombine : (((Units.mk0 (v t) ht0) ^ B_L : ValGroup Γ₀) : Γ₀) *
                ((((Units.mk0 (v t) ht0) ^ ((p ^ (j : ℕ) : ℤ) * (e / (pr : ℤ))) : ValGroup Γ₀) : Γ₀) *
                 (((Units.mk0 (v t) ht0) ^ (-((p ^ (j : ℕ) : ℤ) * ((D * qR * K₁ : ℕ) : ℤ))) : ValGroup Γ₀) : Γ₀)) =
                (((Units.mk0 (v t) ht0) ^ (B_L + (p ^ (j : ℕ) : ℤ) * (e / (pr : ℤ)) -
                  (p ^ (j : ℕ) : ℤ) * ((D : ℤ) * (qR : ℤ) * (K₁ : ℤ))) : ValGroup Γ₀) : Γ₀) := by
              have h3 : ((Units.mk0 (v t) ht0) ^ B_L : ValGroup Γ₀) *
                  ((Units.mk0 (v t) ht0) ^ ((p ^ (j : ℕ) : ℤ) * (e / (pr : ℤ))) *
                   (Units.mk0 (v t) ht0) ^ (-((p ^ (j : ℕ) : ℤ) * ((D * qR * K₁ : ℕ) : ℤ)))) =
                  (Units.mk0 (v t) ht0) ^ (B_L + (p ^ (j : ℕ) : ℤ) * (e / (pr : ℤ)) -
                    (p ^ (j : ℕ) : ℤ) * ((D : ℤ) * (qR : ℤ) * (K₁ : ℤ))) := by
                rw [← zpow_add, ← zpow_add]; congr 1; push_cast; ring
              exact_mod_cast h3
            rw [hcombine] at hmul1
            refine hmul1.trans_lt (zpow_val_lt_w8 v ht0 ht1 ?_)
            -- Key exponent inequality: `p^j * D * qR * K₁ ≤ (1/2) * p^r * D * qR * K₁ = (1/2) * D * M`!
            have hpj_le : 2 * (p ^ (j : ℕ) : ℤ) ≤ (pr : ℤ) := by
              have h1 : p ^ (j : ℕ) * p ≤ p ^ r := by
                rw [← pow_succ]; exact Nat.pow_le_pow_right hp.out.pos j.2
              have h1Z : (p ^ (j : ℕ) : ℤ) * (p : ℤ) ≤ (pr : ℤ) := by exact_mod_cast h1
              have hp2Z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
              have hpj_nn : (0 : ℤ) ≤ (p ^ (j : ℕ) : ℤ) := Int.natCast_nonneg _
              nlinarith
            have hM_pr : (M : ℤ) = (pr : ℤ) * (qR : ℤ) * (K₁ : ℤ) := by
              have : M = pr * qR * K₁ := by dsimp only [M]; rw [hqR]
              exact_mod_cast this
            have hqR_ge1 : (1 : ℤ) ≤ (qR : ℤ) := by exact_mod_cast hqR_pos
            have hDq1 : (1 : ℤ) ≤ (D : ℤ) * (qR : ℤ) := by nlinarith only [hD1Z, hqR_ge1]
            have hDqK_ge : (K₁ : ℤ) ≤ (D : ℤ) * (qR : ℤ) * (K₁ : ℤ) := by nlinarith only [hDq1, hK1_nn]
            have hgap : (p ^ (j : ℕ) : ℤ) * ((D : ℤ) * (qR : ℤ) * (K₁ : ℤ)) + (K₁ : ℤ) ≤ (D : ℤ) * (M : ℤ) := by
              have hDM : (D : ℤ) * (M : ℤ) = (pr : ℤ) * ((D : ℤ) * (qR : ℤ) * (K₁ : ℤ)) := by rw [hM_pr]; ring
              rw [hDM]
              have hpj1 : (1 : ℤ) ≤ (p ^ (j : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow (j : ℕ) p hp.out.pos
              nlinarith only [hpj_le, hDqK_ge, hpj1, hK1_nn]
            have he : e ≤ (e.toNat : ℤ) := Int.self_le_toNat _
            have hBL_bound : -B_L ≤ ((-B_L).toNat : ℤ) := Int.self_le_toNat _
            have hc0_bound : -(e / (pr : ℤ)) ≤ (c₀_neg : ℤ) := Int.self_le_toNat _
            have hpj_le_pr : (p ^ (j : ℕ) : ℤ) ≤ (pr : ℤ) := by linarith only [hpj_le, Int.natCast_nonneg (p ^ (j : ℕ))]
            have hpj_nn : (0 : ℤ) ≤ (p ^ (j : ℕ) : ℤ) := Int.natCast_nonneg _
            have hprod_c0 : (p ^ (j : ℕ) : ℤ) * (-(e / (pr : ℤ))) ≤ (pr : ℤ) * (c₀_neg : ℤ) := by
              have h1 : (p ^ (j : ℕ) : ℤ) * (-(e / (pr : ℤ))) ≤ (p ^ (j : ℕ) : ℤ) * (c₀_neg : ℤ) :=
                mul_le_mul_of_nonneg_left hc0_bound hpj_nn
              have h2 : (p ^ (j : ℕ) : ℤ) * (c₀_neg : ℤ) ≤ (pr : ℤ) * (c₀_neg : ℤ) :=
                mul_le_mul_of_nonneg_right hpj_le_pr (Int.natCast_nonneg _)
              exact h1.trans h2
            have heB_nn : (0 : ℤ) ≤ ((e - B).toNat : ℤ) := Int.natCast_nonneg _
            have hML_nn : (0 : ℤ) ≤ (M_L.toNat : ℤ) := Int.natCast_nonneg _
            linarith only [hgap, hK1_big, he, hBL_bound, hprod_c0, heB_nn, hML_nn]
        exact hS Finset.univ
    have hv_tail : v (T_higher + T_rest) < v T_lin :=
      (v.map_add _ _).trans_lt (max_lt hv_Thigher hv_Trest)
    -- Split on `δ = 0` vs `δ ≠ 0`!
    by_cases hδ0 : δ = 0
    · have hTdelta0 : T_delta = 0 := by simp [T_delta, hδ0]
      have hval_tot : v (R_poly.eval u + b₀ + g_val - L.eval p w) =
          (((Units.mk0 (v t) ht0) ^ (-((D : ℤ) * (M : ℤ) - e - (shift : ℤ))) : ValGroup Γ₀) : Γ₀) := by
        rw [hsplit_all, hTdelta0, zero_add, v.map_add_of_distinct_val hv_tail.ne',
          max_eq_left hv_tail.le, hv_Tlin]
        congr 2; ring
      have hbig_exp : M_L < (D : ℤ) * (M : ℤ) - e - (shift : ℤ) := by
        have he : e ≤ (e.toNat : ℤ) := Int.self_le_toNat _
        have hML : M_L ≤ (M_L.toNat : ℤ) := Int.self_le_toNat _
        have hM_ge : 2 * (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith
        nlinarith
      have hndvd_exp : ¬ (p ^ L.rank : ℤ) ∣ ((D : ℤ) * (M : ℤ) - e - (shift : ℤ)) := by
        rintro ⟨q, hq⟩
        obtain ⟨qe, hqe⟩ := hpre
        have hM_pr : (M : ℤ) = (pr : ℤ) * ((qR : ℤ) * (K₁ : ℤ)) := by
          have : M = pr * (qR * K₁) := by dsimp only [M]; rw [hqR]; ring
          exact_mod_cast this
        have hpr_eqZ : (p ^ L.rank : ℤ) = (pr : ℤ) := by dsimp only [pr, r]; push_cast; rfl
        rw [hpr_eqZ] at hq
        have hdiv_sh : (pr : ℤ) ∣ (shift : ℤ) := ⟨(D : ℤ) * ((qR : ℤ) * (K₁ : ℤ)) - qe - q, by
          rw [hM_pr, hqe] at hq; linarith⟩
        exact hndvd_shift (Int.natCast_dvd_natCast.mp hdiv_sh)
      exact hobs_L hbig_exp hndvd_exp hval_tot (x - w) hshifted
    · obtain ⟨e', hve', hndvd_e', he'_lt⟩ := hs₀_prop hδ0
      have hv_Tdelta : v T_delta =
          (((Units.mk0 (v t) ht0) ^ (e' - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
        dsimp only [T_delta]
        rw [Valuation.map_mul, Valuation.map_pow, map_inv₀, Valuation.map_pow, hve',
          val_inv_pow_eq_zpow_w8 v ht0 M D]
        have h3 : ((Units.mk0 (v t) ht0) ^ e' : ValGroup Γ₀) *
            (Units.mk0 (v t) ht0) ^ (-((D : ℤ) * (M : ℤ))) =
            (Units.mk0 (v t) ht0) ^ (e' - (D : ℤ) * (M : ℤ)) := by
          rw [← zpow_add, sub_eq_add_neg]
        exact_mod_cast h3
      have hTlin_lt_Tdelta : v T_lin < v T_delta := by
        rw [hv_Tlin, hv_Tdelta]
        exact zpow_val_lt_w8 v ht0 ht1 (by omega)
      have hrest_lt_Tdelta : v (T_lin + (T_higher + T_rest)) < v T_delta :=
        (v.map_add _ _).trans_lt (max_lt hTlin_lt_Tdelta (hv_tail.trans hTlin_lt_Tdelta))
      have hval_tot : v (R_poly.eval u + b₀ + g_val - L.eval p w) =
          (((Units.mk0 (v t) ht0) ^ (-((D : ℤ) * (M : ℤ) - e')) : ValGroup Γ₀) : Γ₀) := by
        rw [hsplit_all, add_assoc, v.map_add_of_distinct_val hrest_lt_Tdelta.ne',
          max_eq_left hrest_lt_Tdelta.le, hv_Tdelta]
        congr 2; ring
      have hbig_exp : M_L < (D : ℤ) * (M : ℤ) - e' := by
        have he : e ≤ (e.toNat : ℤ) := Int.self_le_toNat _
        have hML : M_L ≤ (M_L.toNat : ℤ) := Int.self_le_toNat _
        have hM_ge : 2 * (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith
        nlinarith
      have hndvd_exp : ¬ (p ^ L.rank : ℤ) ∣ ((D : ℤ) * (M : ℤ) - e') := by
        rintro ⟨q, hq⟩
        have hM_pr : (M : ℤ) = (pr : ℤ) * ((qR : ℤ) * (K₁ : ℤ)) := by
          have : M = pr * (qR * K₁) := by dsimp only [M]; rw [hqR]; ring
          exact_mod_cast this
        have hpr_eqZ : (p ^ L.rank : ℤ) = (pr : ℤ) := by dsimp only [pr, r]; push_cast; rfl
        rw [hpr_eqZ] at hq
        exact hndvd_e' ⟨(D : ℤ) * ((qR : ℤ) * (K₁ : ℤ)) - q, by
          have h1 : e' = (pr : ℤ) * ((D : ℤ) * ((qR : ℤ) * (K₁ : ℤ)) - q) := by rw [hM_pr] at hq; linarith
          rwa [← hpr_eqZ] at h1⟩
      exact hobs_L hbig_exp hndvd_exp hval_tot (x - w) hshifted
  · -- Case 1: `¬ p^r ∣ e`, so leading term ALREADY has pole order `D * M - e ≢ 0 (mod p^r)`!
    refine ⟨1, fun s hs _ => ?_⟩
    have hs_pos : 0 < s := by omega
    let K₁₀ : ℕ := s + (e - B).toNat + e.toNat + M_L.toNat + 5
    refine ⟨K₁₀, fun K₁ hK₁ => ?_⟩
    let M := pR * K₁
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpR_ge2 : 2 ≤ pR := hp2.trans (Nat.le_self_pow (Nat.lt_of_lt_of_le L.rank_pos hRle).ne' p)
    have hK1_gt_s : s < K₁ := by dsimp only [K₁₀] at hK₁; omega
    have hM_gt_s : s < M := by dsimp only [M]; nlinarith
    refine ⟨hM_gt_s, fun g_val hg_lt ⟨x, hx⟩ => ?_⟩
    let u : K₀ := (t ^ M)⁻¹ + (t ^ (M - s))⁻¹
    have hvu : v u = (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) :=
      hval_u s M hs_pos hM_gt_s
    have hlead_val : v (R_poly.coeff D * u ^ D) =
        (((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [Valuation.map_mul, Valuation.map_pow, hve, hvu]
      have h3 : ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) *
          ((Units.mk0 (v t) ht0) ^ (-(M : ℤ))) ^ D =
          (Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) := by
        rw [← zpow_natCast _ D, ← zpow_mul, ← zpow_add]; ring_nf
      exact_mod_cast h3
    have hpos_lead : 0 < v (R_poly.coeff D * u ^ D) := by
      rw [hlead_val]; exact zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ))).ne_zero
    have hK1_big : (s : ℤ) + ((e - B).toNat : ℤ) + (e.toNat : ℤ) + (M_L.toNat : ℤ) + 5 ≤ (K₁ : ℤ) := by
      exact_mod_cast hK₁
    have hM_eq : (M : ℤ) = (pR : ℤ) * (K₁ : ℤ) := by exact_mod_cast rfl
    have hD1Z : (1 : ℤ) ≤ (D : ℤ) := by omega
    have hpR2Z : (2 : ℤ) ≤ (pR : ℤ) := by exact_mod_cast hpR_ge2
    have hK1_nn : (0 : ℤ) ≤ (K₁ : ℤ) := Int.natCast_nonneg K₁
    have hrest_lt : v ((∑ i ∈ R_poly.support.erase D, R_poly.coeff i * u ^ i) + b₀ + g_val) <
        v (R_poly.coeff D * u ^ D) := by
      refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
      · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
        · have hsum_lt : ∀ (S : Finset ℕ), (∀ i ∈ S, v (R_poly.coeff i * u ^ i) < v (R_poly.coeff D * u ^ D)) →
              v (∑ i ∈ S, R_poly.coeff i * u ^ i) < v (R_poly.coeff D * u ^ D) := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simpa using hpos_lead
            | insert a S ha ih =>
              intro hall; rw [Finset.sum_insert ha]
              exact (v.map_add _ _).trans_lt (max_lt
                (hall a (Finset.mem_insert_self a S))
                (ih fun i hi => hall i (Finset.mem_insert_of_mem hi)))
          refine hsum_lt _ fun i hi => ?_
          have hi_ne : i ≠ D := (Finset.mem_erase.mp hi).1
          have hi_lt : i < D := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)) hi_ne
          rw [hlead_val, Valuation.map_mul, Valuation.map_pow, hvu]
          have hle1 : v (R_poly.coeff i) * (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) ^ i ≤
              (((Units.mk0 (v t) ht0) ^ (B - (i : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
            have hmul := mul_le_mul_of_nonneg_right (hBs i hi)
              (zero_le : (0 : Γ₀) ≤ (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) ^ i)
            refine hmul.trans_eq ?_
            have h3 : ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) * ((Units.mk0 (v t) ht0) ^ (-(M : ℤ))) ^ i =
                (Units.mk0 (v t) ht0) ^ (B - (i : ℤ) * (M : ℤ)) := by
              rw [← zpow_natCast _ i, ← zpow_mul, ← zpow_add]; ring_nf
            exact_mod_cast h3
          refine hle1.trans_lt (zpow_val_lt_w8 v ht0 ht1 ?_)
          have hiZ : (i : ℤ) + 1 ≤ (D : ℤ) := by omega
          have heB : e - B ≤ ((e - B).toNat : ℤ) := Int.self_le_toNat _
          have hM_ge_K1 : (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith only [hpR2Z, hK1_nn]
          have hs_nn : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg _
          have he_nn : (0 : ℤ) ≤ (e.toNat : ℤ) := Int.natCast_nonneg _
          have hML_nn : (0 : ℤ) ≤ (M_L.toNat : ℤ) := Int.natCast_nonneg _
          nlinarith only [hiZ, heB, hM_ge_K1, hK1_big, hs_nn, he_nn, hML_nn, hK1_nn]
        · rw [hlead_val]
          refine hBb.trans_lt (zpow_val_lt_w8 v ht0 ht1 ?_)
          have heB : e - B ≤ ((e - B).toNat : ℤ) := Int.self_le_toNat _
          have hM_ge_K1 : (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith only [hpR2Z, hK1_nn]
          have hs_nn : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg _
          have he_nn : (0 : ℤ) ≤ (e.toNat : ℤ) := Int.natCast_nonneg _
          have hML_nn : (0 : ℤ) ≤ (M_L.toNat : ℤ) := Int.natCast_nonneg _
          nlinarith only [hD1Z, heB, hM_ge_K1, hK1_big, hs_nn, he_nn, hML_nn, hK1_nn]
      · rw [hlead_val]
        refine hg_lt.trans (by
          have h1 : (1 : Γ₀) = (((Units.mk0 (v t) ht0) ^ (0 : ℤ) : ValGroup Γ₀) : Γ₀) := by simp
          rw [h1]
          exact zpow_val_lt_w8 v ht0 ht1 (by
            have he : e ≤ (e.toNat : ℤ) := Int.self_le_toNat _
            have hM_ge_K1 : (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith only [hpR2Z, hK1_nn]
            have hs_nn : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg _
            have heB_nn : (0 : ℤ) ≤ ((e - B).toNat : ℤ) := Int.natCast_nonneg _
            have hML_nn : (0 : ℤ) ≤ (M_L.toNat : ℤ) := Int.natCast_nonneg _
            nlinarith only [hD1Z, he, hM_ge_K1, hK1_big, hs_nn, heB_nn, hML_nn, hK1_nn]))
    have hval_tot : v (R_poly.eval u + b₀ + g_val) =
        (((Units.mk0 (v t) ht0) ^ (-((D : ℤ) * (M : ℤ) - e)) : ValGroup Γ₀) : Γ₀) := by
      have hD_mem : D ∈ R_poly.support :=
        Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hRne)
      have hR_split : R_poly.eval u + b₀ + g_val =
          R_poly.coeff D * u ^ D + ((∑ i ∈ R_poly.support.erase D, R_poly.coeff i * u ^ i) + b₀ + g_val) := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ hD_mem]; ring
      rw [hR_split, v.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le, hlead_val]
      congr 2; ring
    have hbig_exp : M_L < (D : ℤ) * (M : ℤ) - e := by
      have he : e ≤ (e.toNat : ℤ) := Int.self_le_toNat _
      have hML : M_L ≤ (M_L.toNat : ℤ) := Int.self_le_toNat _
      have hM_ge : 2 * (K₁ : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; nlinarith only [hpR2Z, hK1_nn]
      have hs_nn : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg _
      have heB_nn : (0 : ℤ) ≤ ((e - B).toNat : ℤ) := Int.natCast_nonneg _
      nlinarith only [hD1Z, he, hML, hM_ge, hK1_big, hs_nn, heB_nn, hK1_nn]
    have hndvd_exp : ¬ (p ^ L.rank : ℤ) ∣ ((D : ℤ) * (M : ℤ) - e) := by
      rintro ⟨q, hq⟩
      have hM_pr : (M : ℤ) = (pr : ℤ) * ((qR : ℤ) * (K₁ : ℤ)) := by
        have : M = pr * (qR * K₁) := by dsimp only [M]; rw [hqR]; ring
        exact_mod_cast this
      have hpr_eqZ : (p ^ L.rank : ℤ) = (pr : ℤ) := by dsimp only [pr, r]; push_cast; rfl
      rw [hpr_eqZ] at hq
      exact hpre ⟨(D : ℤ) * ((qR : ℤ) * (K₁ : ℤ)) - q, by rw [hM_pr] at hq; linarith⟩
    exact hobs_L hbig_exp hndvd_exp hval_tot x hx

/-- **Master Generalized Katz–Gabber Separable Additive Multi-Branch Disjunction Rigidity
`(W-Disj-Additive)` (All Primes $p \ge 2$, Mixed Ranks $r_i \ge 1$):**
Over any char-`p` Henselian rank-1 valued field `(K₀, v, t)` with `p`-Cartier decomposition:
For ANY finite family of separable additive / Katz–Gabber / Moore operators `L : Fin k → SeparableAdditiveOp K₀`,
polar polynomials `P : Fin k → Polynomial K₀` (`(P i).coeff 0 = 0`), constants `b : Fin k → K₀`,
and convergent tails `g : Fin k → K₀ → K₀` tending to `0` as `y → 0`:
If `∀ y ∈ B×(0, t^N), ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (P i).eval y⁻¹ + b i + g i y`,
then SOME single branch `i : Fin k` has:
1. `∃ Q : Polynomial K₀, Q.coeff 0 = 0 ∧ P i = (L i).evalPoly p Q`, AND
2. `∃ α : K₀, (L i).eval p α = b i`! -/
theorem additive_disj_polar_rigidity
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀)
    (P : Fin k → Polynomial K₀) (hP0 : ∀ i, (P i).coeff 0 = 0)
    (b : Fin k → K₀) (g : Fin k → K₀ → K₀) (N : ℕ)
    (hg_tend : ∀ i : Fin k, ∀ γ : Γ₀, 0 < γ → ∃ N' : ℕ, ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N' → v (g i y) < γ)
    (hdisj : ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N →
      ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (P i).eval y⁻¹ + b i + g i y) :
    ∃ i : Fin k,
      (∃ Q : Polynomial K₀, Q.coeff 0 = 0 ∧ P i = (L i).evalPoly p Q) ∧
      (∃ α : K₀, (L i).eval p α = b i) := by
  classical
  by_contra hnone
  push Not at hnone
  let Rmax : ℕ := max 1 (Finset.univ.sup (fun i : Fin k => (L i).rank))
  have hRle : ∀ i : Fin k, (L i).rank ≤ Rmax := fun i =>
    (Finset.le_sup (f := fun i : Fin k => (L i).rank) (Finset.mem_univ i)).trans (le_max_right _ _)
  -- Reduce every branch modulo `L i`
  have hred : ∀ i : Fin k, ∃ Q R : Polynomial K₀,
      Q.coeff 0 = 0 ∧ R.coeff 0 = 0 ∧ P i = (L i).evalPoly p Q + R ∧
      (R ≠ 0 → ∃ e : ℤ,
        v (R.coeff R.natDegree) = ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) ∧
        (p ^ (L i).rank ∣ R.natDegree → ¬ (p ^ (L i).rank : ℤ) ∣ e)) := fun i => by
    obtain ⟨Q, R, hQ0, hR0, _, hPeq, hRred⟩ :=
      polar_cartier_reduction_additive v p ht0 ht1 hgen hcartier (L i) (P i).natDegree (P i) le_rfl (hP0 i)
    exact ⟨Q, R, hQ0, hR0, hPeq, hRred⟩
  choose Q R hQ0 hR0 hPeq hRred using hred
  -- For each branch `i`, get ball-invariance radius `γ i > 0` and tail threshold `N_g i`
  have hball : ∀ i : Fin k, ∃ γ : Γ₀, 0 < γ ∧ γ ≤ 1 ∧ ∀ y y' : K₀, v (y' - y) < γ →
      ((∃ x : K₀, (L i).eval p x = y') ↔ (∃ x : K₀, (L i).eval p x = y)) := fun i => by
    obtain ⟨γ₀, hγ₀, hinv⟩ := henselian_additive_ball_invariance v p ht0 ht1 hgen (L i)
    exact ⟨min γ₀ 1, lt_min hγ₀ zero_lt_one, min_le_right _ _,
      fun y y' h => hinv y y' (h.trans_le (min_le_left _ _))⟩
  choose γ hγ_pos hγ_le1 hγ_inv using hball
  have hNg : ∀ i : Fin k, ∃ N' : ℕ, ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N' → v (g i y) < γ i :=
    fun i => hg_tend i (γ i) (hγ_pos i)
  choose N_g hN_g using hNg
  -- For each branch `i`, get avoidance threshold `(s₀ i, K₁₀ i)`
  have hbranch : ∀ i : Fin k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ¬ p ∣ s →
      ∃ K₁₀ : ℕ, ∀ K₁ : ℕ, K₁₀ ≤ K₁ →
        let M := p ^ Rmax * K₁
        s < M ∧
        ∀ g_val : K₀, v g_val < γ i →
          ¬ ∃ x : K₀, (L i).eval p x = (R i).eval ((t ^ M)⁻¹ + (t ^ (M - s))⁻¹) + b i + g_val := by
    intro i
    by_cases hRi : R i = 0
    · refine ⟨1, fun s hs _ => ⟨s + 1, fun K₁ hK₁ => ?_⟩⟩
      have hpR2 : 2 ≤ p ^ Rmax := hp.out.two_le.trans (Nat.le_self_pow (by dsimp only [Rmax]; omega) p)
      refine ⟨by nlinarith, fun g_val hg_lt ⟨x, hx⟩ => ?_⟩
      rw [hRi, Polynomial.eval_zero, zero_add] at hx
      have hbi : ∃ α : K₀, (L i).eval p α = b i := by
        have hdiff : v ((b i + g_val) - b i) < γ i := by simpa using hg_lt
        exact (hγ_inv i (b i) (b i + g_val) hdiff).mp ⟨x, hx⟩
      obtain ⟨α, hα⟩ := hbi
      exact hnone i ⟨Q i, hQ0 i, by rw [hPeq i, hRi, add_zero]⟩ α hα
    · obtain ⟨e, hve, hndvd⟩ := hRred i hRi
      obtain ⟨s₀, hs₀⟩ := single_reduced_additive_branch_avoided v p ht0 ht1 hgen hcartier
        (L i) Rmax (hRle i) (R i) (hR0 i) hRi e hve hndvd (b i)
      refine ⟨s₀, fun s hs hndvd_s => ?_⟩
      obtain ⟨K₁₀, hK₁₀⟩ := hs₀ s hs hndvd_s
      exact ⟨K₁₀, fun K₁ hK₁ => ⟨(hK₁₀ K₁ hK₁).1, fun g_val hg_lt =>
        (hK₁₀ K₁ hK₁).2 g_val (hg_lt.trans_le (hγ_le1 i))⟩⟩
  choose s₀ hs₀ using hbranch
  let sMax : ℕ := Finset.univ.sup s₀
  let s : ℕ := p * sMax + 1
  have hs_ge : ∀ i : Fin k, s₀ i ≤ s := fun i => by
    have hle : s₀ i ≤ sMax := Finset.le_sup (Finset.mem_univ i)
    have hp1 : 1 ≤ p := hp.out.one_le
    dsimp only [s]; nlinarith
  have hndvd_s : ¬ p ∣ s := by
    rintro ⟨q, hq⟩
    have hq_ge : sMax ≤ q := by dsimp only [s] at hq; nlinarith [hp.out.pos]
    exact hp.out.not_dvd_one ⟨q - sMax, by rw [Nat.mul_sub_left_distrib]; dsimp only [s] at hq; omega⟩
  have hK10 : ∀ i : Fin k, ∃ K₁₀ : ℕ, ∀ K₁ : ℕ, K₁₀ ≤ K₁ →
      let M := p ^ Rmax * K₁
      s < M ∧
      ∀ g_val : K₀, v g_val < γ i →
        ¬ ∃ x : K₀, (L i).eval p x = (R i).eval ((t ^ M)⁻¹ + (t ^ (M - s))⁻¹) + b i + g_val :=
    fun i => hs₀ i s (hs_ge i) hndvd_s
  choose K₁₀ hK₁₀ using hK10
  let Nall : ℕ := max N (Finset.univ.sup N_g)
  let K₁ : ℕ := max (Nall + s + 1) (Finset.univ.sup K₁₀)
  let M : ℕ := p ^ Rmax * K₁
  have hpR2 : 2 ≤ p ^ Rmax := hp.out.two_le.trans (Nat.le_self_pow (by dsimp only [Rmax]; omega) p)
  have hs_pos : 0 < s := by dsimp only [s]; omega
  have hM_gt_s : s < M := by
    have hlt : s < K₁ := by dsimp only [K₁]; exact (show s < Nall + s + 1 by omega).trans_le (le_max_left _ _)
    dsimp only [M]; nlinarith
  have hM_ge_Nall : Nall ≤ M := by
    have hle : Nall ≤ K₁ := by dsimp only [K₁]; exact (show Nall ≤ Nall + s + 1 by omega).trans (le_max_left _ _)
    dsimp only [M]; nlinarith
  let u : K₀ := (t ^ M)⁻¹ + (t ^ (M - s))⁻¹
  have hvu : v u = (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
    have h1 : v ((t ^ M)⁻¹) = (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [map_inv₀, Valuation.map_pow]
      have h := val_inv_pow_eq_zpow_w8 v ht0 M 1
      simp only [pow_one, Nat.cast_one, one_mul] at h; exact h
    have h2 : v ((t ^ (M - s))⁻¹) = (((Units.mk0 (v t) ht0) ^ (-((M - s : ℕ) : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [map_inv₀, Valuation.map_pow]
      have h := val_inv_pow_eq_zpow_w8 v ht0 (M - s) 1
      simp only [pow_one, Nat.cast_one, one_mul] at h; exact h
    have hlt2 : v ((t ^ (M - s))⁻¹) < v ((t ^ M)⁻¹) := by
      rw [h1, h2]; exact zpow_val_lt_w8 v ht0 ht1 (by omega)
    rw [v.map_add_of_distinct_val hlt2.ne', max_eq_left hlt2.le, h1]
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, Valuation.map_zero] at hvu
    exact ((Units.mk0 (v t) ht0) ^ (-(M : ℤ))).ne_zero hvu.symm
  let y : K₀ := u⁻¹
  have hy_ne : y ≠ 0 := inv_ne_zero hu_ne
  have hvy : v y = v t ^ M := by
    dsimp only [y]; rw [map_inv₀, hvu]
    have hinv : (((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀) : Γ₀)⁻¹ =
        (((Units.mk0 (v t) ht0) ^ (M : ℤ) : ValGroup Γ₀) : Γ₀) := by
      have : ((Units.mk0 (v t) ht0) ^ (-(M : ℤ)) : ValGroup Γ₀)⁻¹ = (Units.mk0 (v t) ht0) ^ (M : ℤ) := by
        rw [← zpow_neg, neg_neg]
      exact_mod_cast this
    rw [hinv, zpow_natCast]; simp [Units.val_pow_eq_pow_val]
  have hvy_le_of : ∀ N' : ℕ, N' ≤ M → v y ≤ v t ^ N' := fun N' hle => by
    rw [hvy]
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq]
    · have h1 := zpow_val_lt_w8 v ht0 ht1 (Int.ofNat_lt.mpr hlt)
      simpa [zpow_natCast, Units.val_pow_eq_pow_val] using h1.le
  obtain ⟨i, x, hx⟩ := hdisj y hy_ne (hvy_le_of N ((le_max_left _ _).trans hM_ge_Nall))
  rw [inv_inv u] at hx
  have hRx : (L i).eval p (x - (Q i).eval u) = (R i).eval u + b i + g i y := by
    rw [(L i).eval_sub p, hx, hPeq i, Polynomial.eval_add, (L i).evalPoly_eval p]
    ring
  have hK1_ge : K₁₀ i ≤ K₁ := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  have hgi_lt : v (g i y) < γ i :=
    hN_g i y hy_ne (hvy_le_of (N_g i) (((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)).trans hM_ge_Nall))
  exact (hK₁₀ i K₁ hK1_ge).2 (g i y) hgi_lt ⟨x - (Q i).eval u, hRx⟩

/-- **Corollary — Unconditional Non-Compact Transfer of Generalized Katz–Gabber Separable
Additive Multi-Branch Polynomial Disjunctions (All Primes $p \ge 2$):**
If `∀ y : K₀, ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (P i).eval y`, then SOME branch `i : Fin k`
admits a global polynomial section `P i = (L i).evalPoly p Q`, transferring unconditionally to
EVERY field extension `σ : K₀ →+* M`! -/
theorem additive_disj_poly_noncompact_transfer
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀) (P : Fin k → Polynomial K₀)
    (hdisj : ∀ y : K₀, ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (P i).eval y) :
    (∃ i : Fin k, ∃ Q : Polynomial K₀, P i = (L i).evalPoly p Q) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M),
      ∃ i : Fin k, ∃ x : M, ((L i).map σ).eval p x = ((P i).map σ).eval y := by
  let P₀ : Fin k → Polynomial K₀ := fun i => P i - Polynomial.C ((P i).coeff 0)
  have hP₀_0 : ∀ i, (P₀ i).coeff 0 = 0 := fun i => by simp [P₀]
  have hsmall : ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ 0 →
      ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (P₀ i).eval y⁻¹ + (P i).coeff 0 + 0 := by
    intro y _ _
    obtain ⟨i, x, hx⟩ := hdisj y⁻¹
    exact ⟨i, x, by rw [hx]; simp [P₀]⟩
  obtain ⟨i, ⟨Q₀, _, hQ₀⟩, ⟨α₀, hα₀⟩⟩ :=
    additive_disj_polar_rigidity v p ht0 ht1 hgen hcartier L P₀ hP₀_0
      (fun i => (P i).coeff 0) (fun _ _ => 0) 0 (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
  let Q : Polynomial K₀ := Q₀ + Polynomial.C α₀
  have hPQ : P i = (L i).evalPoly p Q := by
    have hC : (L i).evalPoly p (Polynomial.C α₀) = Polynomial.C ((L i).eval p α₀) := by
      simp only [SeparableAdditiveOp.evalPoly, SeparableAdditiveOp.eval, map_add]
      rw [← Polynomial.C_pow]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, Polynomial.C_pow]
    rw [show Q = Q₀ + Polynomial.C α₀ from rfl, (L i).evalPoly_add p, hC, hα₀, ← hQ₀]
    dsimp only [P₀]; ring
  refine ⟨⟨i, Q, hPQ⟩, fun {M} _ σ y => ?_⟩
  refine ⟨i, (Q.map σ).eval y, ?_⟩
  rw [hPQ, (L i).evalPoly_map σ p Q, ((L i).map σ).evalPoly_eval p]

/-- **Artin–Schreier Multi-Branch Wild Disjunction Rigidity `(W-Disj)` with Sharp `v(g_i(y)) < 1` Bound:**
Specialization of `(W-Disj-Additive)` to `X^p - X`, where Henselian ball invariance holds on the
full open unit ball `v(g_i(y)) < 1` (exact sharp boundary vs. `#15` bounded-valuation coverings!). -/
theorem artinSchreier_disj_laurentPoly_forall_small_implies_exists_in_wp
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    {k : ℕ} (P : Fin k → Polynomial K₀) (hP0 : ∀ i, (P i).coeff 0 = 0)
    (b : Fin k → K₀) (g : Fin k → K₀ → K₀) (N : ℕ)
    (hg_lt : ∀ i y, y ≠ 0 → v y ≤ v t ^ N → v (g i y) < 1)
    (hdisj : ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N →
      ∃ i : Fin k, ∃ x : K₀, x ^ p - x = (P i).eval y⁻¹ + b i + g i y) :
    ∃ i : Fin k,
      (∃ Q : Polynomial K₀, Q.coeff 0 = 0 ∧ P i = Q ^ p - Q) ∧
      (∃ α : K₀, α ^ p - α = b i) := by
  -- Since `v (g i y) < 1`, by `henselian_artin_schreier_ball_invariance` we can replace `g i` by `0`!
  have hdisj0 : ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N →
      ∃ i : Fin k, ∃ x : K₀, (SeparableAdditiveOp.asOp K₀).eval p x = (P i).eval y⁻¹ + b i + 0 := by
    intro y hy hvy
    obtain ⟨i, x, hx⟩ := hdisj y hy hvy
    have hclose : v (((P i).eval y⁻¹ + b i + g i y) - ((P i).eval y⁻¹ + b i)) < 1 := by
      simpa using hg_lt i y hy hvy
    obtain ⟨x', hx'⟩ := (henselian_artin_schreier_ball_invariance v p hclose).mp ⟨x, hx⟩
    exact ⟨i, x', by rw [SeparableAdditiveOp.asOp_eval, hx', add_zero]⟩
  obtain ⟨i, ⟨Q, hQ0, hPQ⟩, ⟨α, hα⟩⟩ :=
    additive_disj_polar_rigidity v p ht0 ht1 hgen hcartier
      (fun _ => SeparableAdditiveOp.asOp K₀) P hP0 b (fun _ _ => 0) N
      (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hdisj0
  rw [SeparableAdditiveOp.asOp_evalPoly] at hPQ
  rw [SeparableAdditiveOp.asOp_eval] at hα
  exact ⟨i, ⟨Q, hQ0, hPQ⟩, ⟨α, hα⟩⟩

/-- **Corollary — Unconditional Non-Compact Transfer of Multi-Branch Polynomial Artin–Schreier
Disjunctions `(W-Disj)` (All Primes $p \ge 2$).** -/
theorem artinSchreier_disj_poly_noncompact_transfer
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    {k : ℕ} (P : Fin k → Polynomial K₀)
    (hdisj : ∀ y : K₀, ∃ i : Fin k, ∃ x : K₀, x ^ p - x = (P i).eval y) :
    (∃ i : Fin k, ∃ Q : Polynomial K₀, P i = Q ^ p - Q) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M),
      ∃ i : Fin k, ∃ x : M, x ^ p - x = ((P i).map σ).eval y := by
  have h1 := additive_disj_poly_noncompact_transfer v p ht0 ht1 hgen hcartier
    (fun _ => SeparableAdditiveOp.asOp K₀) P
    (fun y => by obtain ⟨i, x, hx⟩ := hdisj y; exact ⟨i, x, by rw [SeparableAdditiveOp.asOp_eval]; exact hx⟩)
  refine ⟨?_, ?_⟩
  · obtain ⟨i, Q, hPQ⟩ := h1.1
    rw [SeparableAdditiveOp.asOp_evalPoly] at hPQ
    exact ⟨i, Q, hPQ⟩
  · intro M _ σ y
    obtain ⟨i, x, hx⟩ := h1.2 σ y
    have hmap_as : ((SeparableAdditiveOp.asOp K₀).map σ).eval p x = x ^ p - x := by
      unfold SeparableAdditiveOp.asOp SeparableAdditiveOp.map SeparableAdditiveOp.eval
      rw [Fin.sum_univ_one]
      simp
      ring
    rw [hmap_as] at hx
    exact ⟨i, x, hx⟩

/-- **Unconditional Global Transfer of Arbitrary Finite Disjunctions of Full Laurent Polynomials
`P_i(y) = P_pole_i(y⁻¹) + b_i + P_reg_i(y) ∈ K₀[y, y⁻¹]` to ALL of `(H*)×` (All Primes `p ≥ 2`):**
Even though NO single branch needs to cover `K₀×` globally (see `global_laurent_disj_covers_without_single_branch`),
applying `(W-Disj)` at `0` AND at `∞` plus Henselian ball invariance at all standard centers `c ∈ K₀×`
transfers EVERY true `K₀×`-disjunction unconditionally to ALL of `(H*)×` via `stdCoarsen` trichotomy! -/
theorem artinSchreier_disj_fullLaurent_stdCoarsen_transfer
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * tK ^ (i : ℕ))
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hres : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {k : ℕ} (P_pole P_reg : Fin k → Polynomial K₀)
    (hPole0 : ∀ i, (P_pole i).coeff 0 = 0) (hReg0 : ∀ i, (P_reg i).coeff 0 = 0)
    (b : Fin k → K₀)
    (hK : ∀ y : K₀, y ≠ 0 → ∃ i : Fin k, ∃ x : K₀,
      x ^ p - x = (P_pole i).eval y⁻¹ + b i + (P_reg i).eval y) :
    ∀ y : Hs, y ≠ 0 → ∃ i : Fin k, ∃ x : Hs,
      x ^ p - x = ((P_pole i).map σ).eval y⁻¹ + σ (b i) + ((P_reg i).map σ).eval y := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  -- Helper: any polynomial `q` with `q.coeff 0 = 0` tends to 0 in `vK` as `y → 0`
  have hpoly_tend : ∀ (q : Polynomial K₀), q.coeff 0 = 0 →
      ∃ Nq : ℕ, ∀ y : K₀, y ≠ 0 → vK y ≤ vK tK ^ Nq → vK (q.eval y) < 1 := by
    intro q hq0
    obtain ⟨Bq, hBq0, hBq⟩ := exists_common_val_bound vK htK0 htK1 hgen q.support q.coeff
    refine ⟨(-Bq).toNat + 1, fun y _ hvy => ?_⟩
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hS : ∀ (S : Finset ℕ), (∀ j ∈ S, j ∈ q.support) → vK (∑ j ∈ S, q.coeff j * y ^ j) < 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert j S hj ih =>
        intro hmem
        rw [Finset.sum_insert hj]
        refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih fun m hm => hmem m (Finset.mem_insert_of_mem hm)))
        have hj_supp := hmem j (Finset.mem_insert_self j S)
        have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by
          subst h0; exact Polynomial.mem_support_iff.mp hj_supp hq0
        rw [Valuation.map_mul, Valuation.map_pow]
        have hvy_lt1 : vK y < 1 := by
          let nB : ℕ := (-Bq).toNat + 1
          have h1 := zpow_val_lt_w8 vK htK0 htK1 (show (0 : ℤ) < (nB : ℤ) by dsimp only [nB]; omega)
          have h2 : vK tK ^ nB < 1 := by simpa [zpow_natCast, Units.val_pow_eq_pow_val] using h1
          exact hvy.trans_lt h2
        have hpow_le : vK y ^ j ≤ vK tK ^ ((-Bq).toNat + 1) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj_pos
          rw [hm, pow_add, pow_one]
          have hmul1 : vK y * vK y ^ m ≤ vK y := by
            simpa using mul_le_mul_of_nonneg_left (pow_le_one' hvy_lt1.le m) (zero_le : (0 : Γ₀) ≤ vK y)
          exact hmul1.trans hvy
        have hmul := mul_le_mul (hBq j hj_supp) hpow_le zero_le zero_le
        refine hmul.trans_lt ?_
        have hcomb : (((Units.mk0 (vK tK) htK0) ^ Bq : ValGroup Γ₀) : Γ₀) * vK tK ^ ((-Bq).toNat + 1) =
            (((Units.mk0 (vK tK) htK0) ^ (Bq + (((-Bq).toNat + 1 : ℕ) : ℤ)) : ValGroup Γ₀) : Γ₀) := by
          have h1 : ((Units.mk0 (vK tK) htK0) ^ Bq : ValGroup Γ₀) *
              (Units.mk0 (vK tK) htK0) ^ ((-Bq).toNat + 1) =
              (Units.mk0 (vK tK) htK0) ^ (Bq + (((-Bq).toNat + 1 : ℕ) : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add]
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
        rw [hcomb]
        simpa using zpow_val_lt_w8 vK htK0 htK1 (show (0 : ℤ) < Bq + (((-Bq).toNat + 1 : ℕ) : ℤ) by omega)
    exact hS q.support fun _ h => h
  -- Helper: any `q : Polynomial K₀` with `q.coeff 0 = 0` maps `ε ∈ 𝔪_w` into `𝔪_w` (hence `vHs < 1`!)
  have hpoly_mw : ∀ (q : Polynomial K₀) (ε : Hs), q.coeff 0 = 0 → w ε < 1 →
      w ((q.map σ).eval ε) < 1 := by
    intro q ε hq0 hε1
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hS : ∀ (S : Finset ℕ), (∀ j ∈ S, j ∈ (q.map σ).support) →
        w (∑ j ∈ S, (q.map σ).coeff j * ε ^ j) < 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert j S hj ih =>
        intro hmem
        rw [Finset.sum_insert hj]
        refine (w.map_add _ _).trans_lt (max_lt ?_ (ih fun m hm => hmem m (Finset.mem_insert_of_mem hm)))
        have hj_supp := hmem j (Finset.mem_insert_self j S)
        have hj_ne : q.coeff j ≠ 0 := by
          intro h0; apply Polynomial.mem_support_iff.mp hj_supp; rw [Polynomial.coeff_map, h0, map_zero]
        have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hj_ne hq0
        rw [Valuation.map_mul, Polynomial.coeff_map, htriv _ hj_ne, one_mul, Valuation.map_pow]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj_pos
        rw [hm, pow_add, pow_one]
        calc w ε * w ε ^ m ≤ w ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hε1.le m) zero_le
          _ = w ε := mul_one _
          _ < 1 := hε1
    exact hS _ fun _ h => h
  -- Helper: `w a < 1 → vHs a < 1`
  have hw_lt_vHs : ∀ a : Hs, w a < 1 → vHs a < 1 := fun a hwa => by
    have hmem : (⟨a, hwa.le⟩ : ValRing w) ∈ MaxIdeal w := (mem_maxIdeal_iff w _).mpr hwa
    have h1 : vHs a ≤ vHs tHs ^ 1 :=
      (mem_stdCoarsen_maxIdeal_iff vHs htHs0 htHs_lt hγ_max ⟨a, hwa.le⟩).mp hmem 1
    rw [pow_one] at h1
    exact h1.trans_lt htHs_lt
  -- Step 1: Apply `(W-Disj)` at `0` to get branch `i₀`
  have hN0 : ∀ i : Fin k, ∃ N' : ℕ, ∀ y : K₀, y ≠ 0 → vK y ≤ vK tK ^ N' → vK ((P_reg i).eval y) < 1 :=
    fun i => hpoly_tend (P_reg i) (hReg0 i)
  choose N0_each hN0_each using hN0
  let N0 : ℕ := Finset.univ.sup N0_each
  obtain ⟨i₀, ⟨Q₀, _, hQ₀⟩, ⟨α₀, hα₀⟩⟩ :=
    artinSchreier_disj_laurentPoly_forall_small_implies_exists_in_wp vK p htK0 htK1 hgen hcartier
      P_pole hPole0 b (fun i y => (P_reg i).eval y) N0
      (fun i y hy hvy => hN0_each i y hy (hvy.trans (by
        have hle : N0_each i ≤ N0 := Finset.le_sup (Finset.mem_univ i)
        rcases eq_or_lt_of_le hle with h | h
        · rw [h]
        · have := zpow_val_lt_w8 vK htK0 htK1 (Int.ofNat_lt.mpr h)
          simpa [zpow_natCast, Units.val_pow_eq_pow_val] using this.le)))
      (fun y hy _ => hK y hy)
  -- Step 2: Apply `(W-Disj)` at `∞` (swapping `P_pole` and `P_reg` via `y ↦ y⁻¹`) to get branch `i_inf`
  have hNinf : ∀ i : Fin k, ∃ N' : ℕ, ∀ y : K₀, y ≠ 0 → vK y ≤ vK tK ^ N' → vK ((P_pole i).eval y) < 1 :=
    fun i => hpoly_tend (P_pole i) (hPole0 i)
  choose Ninf_each hNinf_each using hNinf
  let Ninf : ℕ := Finset.univ.sup Ninf_each
  obtain ⟨i_inf, ⟨Q_inf, _, hQ_inf⟩, ⟨α_inf, hα_inf⟩⟩ :=
    artinSchreier_disj_laurentPoly_forall_small_implies_exists_in_wp vK p htK0 htK1 hgen hcartier
      P_reg hReg0 b (fun i y => (P_pole i).eval y) Ninf
      (fun i y hy hvy => hNinf_each i y hy (hvy.trans (by
        have hle : Ninf_each i ≤ Ninf := Finset.le_sup (Finset.mem_univ i)
        rcases eq_or_lt_of_le hle with h | h
        · rw [h]
        · have := zpow_val_lt_w8 vK htK0 htK1 (Int.ofNat_lt.mpr h)
          simpa [zpow_natCast, Units.val_pow_eq_pow_val] using this.le)))
      (fun y hy _ => by
        obtain ⟨i, x, hx⟩ := hK y⁻¹ (inv_ne_zero hy)
        rw [inv_inv] at hx
        exact ⟨i, x, by rw [hx]; ring⟩)
  -- Step 3: Dispatch EVERY `y ∈ (Hs)×` via `coarse_elem_trichotomy`!
  intro y hy_ne
  rcases coarse_elem_trichotomy w σ hres y with ⟨c, rfl⟩ | ⟨c, ε, hε0, hε1, rfl⟩ | ⟨ε, hε0, hε1, rfl⟩
  · -- Standard `y = σ c` (`c ≠ 0`)
    have hc_ne : c ≠ 0 := fun h0 => hy_ne (by rw [h0, map_zero])
    obtain ⟨i, x, hx⟩ := hK c hc_ne
    refine ⟨i, σ x, ?_⟩
    have hmap := congrArg σ hx
    rw [← map_inv₀ σ c]
    simp only [map_sub, map_pow, map_add, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hmap ⊢
    exact hmap
  · -- Type I `y = σ c + ε` (`0 < w ε < 1`)
    by_cases hc0 : c = 0
    · -- Center `c = 0`: `y = ε`, use branch `i₀`!
      subst hc0
      rw [map_zero, zero_add]
      have hreg_lt : vHs (((P_reg i₀).map σ).eval ε) < 1 :=
        hw_lt_vHs _ (hpoly_mw (P_reg i₀) ε (hReg0 i₀) hε1)
      have hbase : ∃ x : Hs, x ^ p - x = ((P_pole i₀).map σ).eval ε⁻¹ + σ (b i₀) := by
        refine ⟨((Q₀.map σ).eval ε⁻¹) + σ α₀, ?_⟩
        rw [add_pow_char, hQ₀, ← hα₀, map_sub, map_pow, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.eval_sub, Polynomial.eval_pow]
        ring
      have hclose : vHs ((((P_pole i₀).map σ).eval ε⁻¹ + σ (b i₀) + ((P_reg i₀).map σ).eval ε) -
          (((P_pole i₀).map σ).eval ε⁻¹ + σ (b i₀))) < 1 := by simpa using hreg_lt
      exact ⟨i₀, (henselian_artin_schreier_ball_invariance vHs p hclose).mpr hbase⟩
    · -- Center `c ≠ 0`: pick branch `i` working at `c`, lift via Henselian ball invariance!
      obtain ⟨i, x, hx⟩ := hK c hc0
      have hbase : ∃ z : Hs, z ^ p - z = ((P_pole i).map σ).eval (σ c)⁻¹ + σ (b i) + ((P_reg i).map σ).eval (σ c) := by
        refine ⟨σ x, ?_⟩
        have hmap := congrArg σ hx
        rw [← map_inv₀ σ c]
        simp only [map_sub, map_pow, map_add, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hmap ⊢
        exact hmap
      -- Show `w (q(σ c + ε) - q(σ c)) < 1` for any `q : Polynomial K₀`
      have hlip : ∀ (q : Polynomial K₀) (z₁ z₂ : Hs), w z₁ ≤ 1 → w z₂ ≤ 1 → w (z₁ - z₂) < 1 →
          w ((q.map σ).eval z₁ - (q.map σ).eval z₂) < 1 := by
        intro q z₁ z₂ hz₁ hz₂ hdiff
        have hqO : ∀ j : ℕ, w ((q.map σ).coeff j) ≤ 1 := fun j => by
          rw [Polynomial.coeff_map]
          by_cases h0 : q.coeff j = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        let qO : Polynomial (ValRing w) :=
          ∑ j ∈ (q.map σ).support, Polynomial.monomial j ⟨(q.map σ).coeff j, hqO j⟩
        have hqO_eval : ∀ z : ValRing w, ((qO.eval z : ValRing w) : Hs) = (q.map σ).eval (z : Hs) := fun z => by
          dsimp only [qO]
          have h1 : (∑ j ∈ (q.map σ).support, Polynomial.monomial j ⟨(q.map σ).coeff j, hqO j⟩).eval z =
              ∑ j ∈ (q.map σ).support, ⟨(q.map σ).coeff j, hqO j⟩ * z ^ j := by
            change Polynomial.evalRingHom z _ = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => by simp
          rw [h1]
          change (algebraMap (ValRing w) Hs) _ = _
          rw [map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
          rfl
        obtain ⟨rO, hrO⟩ := Polynomial.sub_dvd_eval_sub ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ qO
        have hcoe : (q.map σ).eval z₁ - (q.map σ).eval z₂ = (z₁ - z₂) * (rO : Hs) := by
          rw [← hqO_eval ⟨z₁, hz₁⟩, ← hqO_eval ⟨z₂, hz₂⟩]
          have := congrArg (fun a : ValRing w => (a : Hs)) hrO
          simpa using this
        rw [hcoe, Valuation.map_mul]
        calc w (z₁ - z₂) * w (rO : Hs) ≤ w (z₁ - z₂) * 1 := mul_le_mul_of_nonneg_left rO.2 zero_le
          _ = w (z₁ - z₂) := mul_one _
          _ < 1 := hdiff
      have hwσc : w (σ c) = 1 := htriv c hc0
      have hwy_eq1 : w (σ c + ε) = 1 := by
        rw [w.map_add_of_distinct_val (hε1.trans_eq hwσc.symm).ne', max_eq_left (hε1.trans_eq hwσc.symm).le, hwσc]
      have hinv_diff : w ((σ c + ε)⁻¹ - (σ c)⁻¹) < 1 := by
        have hσc_ne : σ c ≠ 0 := fun h0 => hc0 (σ.injective (by simpa using h0))
        have heq_sub : (σ c + ε)⁻¹ - (σ c)⁻¹ = -ε * (σ c + ε)⁻¹ * (σ c)⁻¹ := by
          field_simp [hy_ne, hσc_ne]; ring
        rw [heq_sub, Valuation.map_mul, Valuation.map_mul, Valuation.map_neg, map_inv₀, map_inv₀,
          hwy_eq1, hwσc, inv_one, mul_one, mul_one]
        exact hε1
      have hw_diff_tot : w ((((P_pole i).map σ).eval (σ c + ε)⁻¹ + σ (b i) + ((P_reg i).map σ).eval (σ c + ε)) -
          (((P_pole i).map σ).eval (σ c)⁻¹ + σ (b i) + ((P_reg i).map σ).eval (σ c))) < 1 := by
        have hsp : (((P_pole i).map σ).eval (σ c + ε)⁻¹ + σ (b i) + ((P_reg i).map σ).eval (σ c + ε)) -
            (((P_pole i).map σ).eval (σ c)⁻¹ + σ (b i) + ((P_reg i).map σ).eval (σ c)) =
            (((P_pole i).map σ).eval (σ c + ε)⁻¹ - ((P_pole i).map σ).eval (σ c)⁻¹) +
            (((P_reg i).map σ).eval (σ c + ε) - ((P_reg i).map σ).eval (σ c)) := by ring
        rw [hsp]
        refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
        · exact hlip (P_pole i) (σ c + ε)⁻¹ (σ c)⁻¹ (by rw [map_inv₀, hwy_eq1, inv_one])
            (by rw [map_inv₀, hwσc, inv_one]) hinv_diff
        · exact hlip (P_reg i) (σ c + ε) (σ c) hwy_eq1.le hwσc.le (by simpa using hε1)
      exact ⟨i, (henselian_artin_schreier_ball_invariance vHs p (hw_lt_vHs _ hw_diff_tot)).mpr hbase⟩
  · -- Type II `y = ε⁻¹` (`0 < w ε < 1`), use branch `i_inf`!
    rw [inv_inv ε]
    have hpole_lt : vHs (((P_pole i_inf).map σ).eval ε) < 1 :=
      hw_lt_vHs _ (hpoly_mw (P_pole i_inf) ε (hPole0 i_inf) hε1)
    have hbase : ∃ x : Hs, x ^ p - x = σ (b i_inf) + ((P_reg i_inf).map σ).eval ε⁻¹ := by
      refine ⟨((Q_inf.map σ).eval ε⁻¹) + σ α_inf, ?_⟩
      rw [add_pow_char, hQ_inf, ← hα_inf, map_sub, map_pow, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.eval_sub, Polynomial.eval_pow]
      ring
    have hclose : vHs ((((P_pole i_inf).map σ).eval ε + σ (b i_inf) + ((P_reg i_inf).map σ).eval ε⁻¹) -
        (σ (b i_inf) + ((P_reg i_inf).map σ).eval ε⁻¹)) < 1 := by
      have : (((P_pole i_inf).map σ).eval ε + σ (b i_inf) + ((P_reg i_inf).map σ).eval ε⁻¹) -
          (σ (b i_inf) + ((P_reg i_inf).map σ).eval ε⁻¹) = ((P_pole i_inf).map σ).eval ε := by ring
      rw [this]; exact hpole_lt
    exact ⟨i_inf, (henselian_artin_schreier_ball_invariance vHs p hclose).mpr hbase⟩

/-- **Sharp Boundary Counterexample 1 (`#15` — Finite-Index Bounded-Valuation Covering on `B×(0, t^N)`):**
Over any Henselian char-`p` valued field `(K₀, v, t)` with residue field `F_p` (`0 < v t < 1`):
For ANY `N : ℕ`, the `p` bounded-valuation linear branches `t^(-N) * y + (i : K₀) ∈ ℘(K₀)` (`i : Fin p`):
1. **Cover ALL of `B×(0, t^N)`:** `∀ y ∈ B×(0, t^N), ∃ i : Fin p, ∃ x : K₀, x^p - x = (t^N)⁻¹ * y + i`;
2. **NO single branch covers `B×(0, t^N)`:** `∀ i : Fin p, ∃ y ∈ B×(0, t^N), ∀ x : K₀, x^p - x ≠ (t^N)⁻¹ * y + i`;
3. **Shrunk-ball dominance:** on `B×(0, t^(N+1))`, the single branch `i = 0` covers everything!
This proves sharpness of the polar / `v (g i y) < 1` hypothesis in `(W-Disj)`. -/
theorem finite_index_bounded_disj_covers_ball
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hres_Fp : ∀ u : K₀, v u ≤ 1 → ∃ c : Fin p, v (u - (c : K₀)) < 1)
    (N : ℕ) :
    (∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N → ∃ i : Fin p, ∃ x : K₀, x ^ p - x = (t ^ N)⁻¹ * y + (i : K₀)) ∧
    (∀ i : Fin p, ∃ y : K₀, y ≠ 0 ∧ v y ≤ v t ^ N ∧ ∀ x : K₀, x ^ p - x ≠ (t ^ N)⁻¹ * y + (i : K₀)) ∧
    (∀ y : K₀, y ≠ 0 → v y ≤ v t ^ (N + 1) → ∃ x : K₀, x ^ p - x = (t ^ N)⁻¹ * y) := by
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have htn_ne : t ^ N ≠ 0 := pow_ne_zero N ht_ne
  -- Helper: a nonzero prime-field element `(c : K₀)` with `0 < c < p` is NOT in `℘(K₀)`!
  have hnot_wp_fin : ∀ c : Fin p, 0 < (c : ℕ) → ∀ x : K₀, x ^ p - x ≠ (c : K₀) := by
    intro c hc x hx
    have hvc : v (c : K₀) = 1 :=
      val_natCast_eq_one_of_charP v p (Nat.not_dvd_of_pos_of_lt hc c.2)
    have hvx_le1 : v x ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hlt_xp : v x < v (x ^ p) := by
        rw [Valuation.map_pow]
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hp.out.two_le
        rw [hj, pow_add, pow_two, mul_assoc]
        have hpos : 0 < v x := zero_lt_one.trans hgt
        have h1 : 1 < v x * v x ^ j :=
          hgt.trans_le (by simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hgt.le) zero_le)
        simpa using mul_lt_mul_of_pos_left h1 hpos
      have hv_eq : v (c : K₀) = v (x ^ p) := by
        rw [← hx, sub_eq_add_neg,
          v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt_xp.ne'),
          max_eq_left (by rw [Valuation.map_neg]; exact hlt_xp.le)]
      rw [hvc] at hv_eq
      exact (lt_trans hgt hlt_xp).ne hv_eq
    obtain ⟨d, hd⟩ := hres_Fp x hvx_le1
    have hferm : ((d : ℕ) : K₀) ^ p = ((d : ℕ) : K₀) := by
      induction (d : ℕ) with
      | zero => simp [zero_pow hp.out.ne_zero]
      | succ n ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
    have hsub_lt : v (x ^ p - x) < 1 := by
      have heq : x ^ p - x = (x - (d : K₀)) ^ p - (x - (d : K₀)) := by
        rw [sub_pow_char, hferm]; ring
      rw [heq]
      refine (v.map_sub _ _).trans_lt (max_lt ?_ hd)
      rw [Valuation.map_pow]
      exact pow_lt_one₀ zero_le hd hp.out.ne_zero
    rw [hx, hvc] at hsub_lt
    exact lt_irrefl 1 hsub_lt
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Total covering of `B×(0, t^N)`
    intro y _ hvy
    have hu_le : v ((t ^ N)⁻¹ * y) ≤ 1 := by
      rw [Valuation.map_mul, map_inv₀, Valuation.map_pow]
      have hpos : 0 < v t ^ N := zero_lt_iff.mpr (pow_ne_zero N ht0)
      have hmul := mul_le_mul_of_nonneg_left hvy (inv_pos.mpr hpos).le
      rwa [inv_mul_cancel₀ hpos.ne'] at hmul
    obtain ⟨c, hc⟩ := hres_Fp (-((t ^ N)⁻¹ * y)) (by rwa [Valuation.map_neg])
    have hclose : v (((t ^ N)⁻¹ * y + (c : K₀)) - 0) < 1 := by
      rw [sub_zero, show (t ^ N)⁻¹ * y + (c : K₀) = -(-((t ^ N)⁻¹ * y) - (c : K₀)) by ring,
        Valuation.map_neg]
      exact hc
    exact ⟨c, (henselian_artin_schreier_ball_invariance v p hclose).mpr ⟨0, by simp [zero_pow hp.out.ne_zero]⟩⟩
  · -- 2. No single branch covers `B×(0, t^N)`
    intro i
    by_cases hi0 : (i : ℕ) = 0
    · refine ⟨t ^ N, htn_ne, by rw [Valuation.map_pow], fun x hx => ?_⟩
      rw [inv_mul_cancel₀ htn_ne, hi0, Nat.cast_zero, add_zero] at hx
      exact hnot_wp_fin ⟨1, hp.out.one_lt⟩ Nat.one_pos x (by simpa using hx)
    · refine ⟨t ^ (N + 1), pow_ne_zero (N + 1) ht_ne, ?_, fun x hx => ?_⟩
      · rw [Valuation.map_pow, pow_succ]
        simpa using mul_le_mul_of_nonneg_left ht1.le (zero_le : (0 : Γ₀) ≤ v t ^ N)
      · have hsimp : (t ^ N)⁻¹ * t ^ (N + 1) = t := by
          rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ htn_ne, one_mul]
        rw [hsimp] at hx
        have hclose : v ((t + (i : K₀)) - (i : K₀)) < 1 := by simpa using ht1
        obtain ⟨x', hx'⟩ := (henselian_artin_schreier_ball_invariance v p hclose).mp ⟨x, hx⟩
        exact hnot_wp_fin i (Nat.pos_of_ne_zero hi0) x' hx'
  · -- 3. Shrunk ball `B×(0, t^(N+1))` is covered by `i = 0` alone
    intro y _ hvy
    have hlt1 : v ((t ^ N)⁻¹ * y) < 1 := by
      rw [Valuation.map_mul, map_inv₀, Valuation.map_pow]
      have hpos : 0 < v t ^ N := zero_lt_iff.mpr (pow_ne_zero N ht0)
      have hmul := mul_le_mul_of_nonneg_left hvy (inv_pos.mpr hpos).le
      rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
      exact hmul.trans_lt ht1
    have hclose : v (((t ^ N)⁻¹ * y) - 0) < 1 := by rwa [sub_zero]
    exact (henselian_artin_schreier_ball_invariance v p hclose).mpr
      ⟨0, by simp [zero_pow hp.out.ne_zero]⟩

/-- **Sharp Boundary Counterexample 2 (Global 2-Pole Laurent Covering Without Any Single Global Branch):**
Over any Henselian char-`p` valued field `(K₀, v, t)` with residue field `F_p` (`0 < v t < 1`):
The `p + 1` Laurent polynomials `{y⁻¹, y, y + c (c ∈ F_p×)}`:
1. **Cover ALL of `K₀×`** modulo `℘(K₀)`;
2. **NO single branch is globally in `℘(K₀)` on `K₀×`**!
This demonstrates why `artinSchreier_disj_fullLaurent_stdCoarsen_transfer` genuinely requires
two separate `(W-Disj)` extractions (at `0` and at `∞`) plus compact gluing! -/
theorem global_laurent_disj_covers_without_single_branch
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hres_Fp : ∀ u : K₀, v u ≤ 1 → ∃ c : Fin p, v (u - (c : K₀)) < 1) :
    (∀ y : K₀, y ≠ 0 →
      (∃ x : K₀, x ^ p - x = y⁻¹) ∨ (∃ c : Fin p, ∃ x : K₀, x ^ p - x = y + (c : K₀))) ∧
    (∃ y : K₀, y ≠ 0 ∧ ∀ x : K₀, x ^ p - x ≠ y⁻¹) ∧
    (∀ c : Fin p, ∃ y : K₀, y ≠ 0 ∧ ∀ x : K₀, x ^ p - x ≠ y + (c : K₀)) := by
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have hndvd_one : ¬ (p : ℤ) ∣ (1 : ℤ) := fun h =>
    hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by exact_mod_cast h))
  have htinv_not_wp : ∀ x : K₀, x ^ p - x ≠ t⁻¹ := by
    have hval : v t⁻¹ = (((Units.mk0 (v t) ht0) ^ (-(1 : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [map_inv₀]; simp
    exact not_mem_wp_of_neg_val_ndvd v p ht0 ht1 hgen one_pos hndvd_one hval
  refine ⟨?_, ⟨t, ht_ne, htinv_not_wp⟩, ?_⟩
  · intro y hy
    rcases lt_trichotomy (v y) 1 with hlt | heq | hgt
    · have hclose : v ((y + ((⟨0, hp.out.pos⟩ : Fin p) : K₀)) - 0) < 1 := by simpa using hlt
      exact Or.inr ⟨⟨0, hp.out.pos⟩, (henselian_artin_schreier_ball_invariance v p hclose).mpr
        ⟨0, by simp [zero_pow hp.out.ne_zero]⟩⟩
    · obtain ⟨c, hc⟩ := hres_Fp (-y) (by rw [Valuation.map_neg, heq])
      have hclose : v ((y + (c : K₀)) - 0) < 1 := by
        rw [sub_zero, show y + (c : K₀) = -(-y - (c : K₀)) by ring, Valuation.map_neg]; exact hc
      exact Or.inr ⟨c, (henselian_artin_schreier_ball_invariance v p hclose).mpr
        ⟨0, by simp [zero_pow hp.out.ne_zero]⟩⟩
    · have hinv_lt : v y⁻¹ < 1 := by
        rw [map_inv₀]
        have hpos : 0 < v y := zero_lt_one.trans hgt
        have hmul := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hpos)
        rwa [inv_mul_cancel₀ hpos.ne', mul_one] at hmul
      have hclose : v (y⁻¹ - 0) < 1 := by rwa [sub_zero]
      exact Or.inl ((henselian_artin_schreier_ball_invariance v p hclose).mpr
        ⟨0, by simp [zero_pow hp.out.ne_zero]⟩)
  · intro c
    refine ⟨t⁻¹, inv_ne_zero ht_ne, fun x hx => ?_⟩
    have hvc : v (c : K₀) ≤ 1 := by
      by_cases hc0 : (c : ℕ) = 0
      · simp [hc0]
      · exact (val_natCast_eq_one_of_charP v p (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hc0) c.2)).le
    have htinv_gt1 : 1 < v t⁻¹ := by
      rw [map_inv₀]
      have hpos : 0 < v t := zero_lt_iff.mpr ht0
      have hmul := mul_lt_mul_of_pos_left ht1 (inv_pos.mpr hpos)
      rwa [inv_mul_cancel₀ hpos.ne', mul_one] at hmul
    have hlt_c : v (c : K₀) < v t⁻¹ := lt_of_le_of_lt hvc htinv_gt1
    have hval : v (t⁻¹ + (c : K₀)) = (((Units.mk0 (v t) ht0) ^ (-(1 : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [v.map_add_of_distinct_val hlt_c.ne', max_eq_left hlt_c.le, map_inv₀]; simp
    exact not_mem_wp_of_neg_val_ndvd v p ht0 ht1 hgen one_pos hndvd_one hval x hx

end GeneralizedWildDisjunction

/-! ## Section 2: Target 2A.2 — Arbitrary-Depth $W_n$ / Solvable Wild Towers & Non-Solvable $A_5$ Boundary -/

section WildTowersAndNonSolvableBoundary

open scoped Pointwise

variable {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- In any field `K` of characteristic `p`, the roots of `z^p - z = 0` are precisely
the prime-field elements `(c : K)` for `c : Fin p`. -/
theorem roots_as_eq_fin_cast {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (z : K) : z ^ p - z = 0 ↔ ∃ c : Fin p, z = (c : K) := by
  classical
  have hferm : ∀ n : ℕ, ((n : K)) ^ p = (n : K) := by
    intro n
    induction n with
    | zero => simp [zero_pow hp.out.ne_zero]
    | succ n ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
  constructor
  · intro hz
    let f : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hf_ne : f ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 1) h0
      have hp1 : 1 ≠ p := hp.out.one_lt.ne
      simp [f, Polynomial.coeff_X_pow, hp1] at h1
    have hcard_le : f.roots.card ≤ p := by
      have hdeg : f.natDegree ≤ p :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le p) (Polynomial.natDegree_X_le.trans hp.out.one_le))
      exact (Polynomial.card_roots' f).trans hdeg
    let S : Finset K := Finset.univ.image (fun c : Fin p => (c.1 : K))
    have hS_inj : Function.Injective (fun c : Fin p => (c.1 : K)) := by
      intro a b hab
      dsimp only at hab
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hsub : ((b.1 - a.1 : ℕ) : K) = 0 := by rw [Nat.cast_sub hlt.le, hab, sub_self]
        have hdvd : p ∣ (b.1 - a.1) := (CharP.cast_eq_zero_iff K p _).mp hsub
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
      · have hsub : ((a.1 - b.1 : ℕ) : K) = 0 := by rw [Nat.cast_sub hlt.le, hab, sub_self]
        have hdvd : p ∣ (a.1 - b.1) := (CharP.cast_eq_zero_iff K p _).mp hsub
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
    have hS_sub : S.val ⊆ f.roots := by
      intro a ha
      rw [Finset.mem_val] at ha
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
      rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
      simp [f, hferm c.1]
    have hsub_le : S.val ≤ f.roots := (Multiset.le_iff_subset S.nodup).mpr hS_sub
    have heq_multiset : S.val = f.roots :=
      Multiset.eq_of_le_of_card_le hsub_le (by rw [Finset.card_val, hS_card]; exact hcard_le)
    have hz_mem : z ∈ f.roots := by
      rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
      simpa [f] using hz
    rw [← heq_multiset, Finset.mem_val] at hz_mem
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz_mem
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [hferm c.1, sub_self]

/-- **Unconditional Non-Compact Transfer of 2-Step Coupled Artin–Schreier / $W_2$ Polynomial Systems
(All Primes $p \ge 2$).** -/
theorem coupled_as_tower_noncompact_transfer
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (P₀ : Polynomial K₀) (F : Polynomial (Polynomial K₀))
    (hall : ∀ y : K₀, ∃ x₀ x₁ : K₀,
      x₀ ^ p - x₀ = P₀.eval y ∧
      x₁ ^ p - x₁ = (F.map (Polynomial.evalRingHom y)).eval x₀) :
    (∃ Q₀ Q₁ : Polynomial K₀, P₀ = Q₀ ^ p - Q₀ ∧ F.eval Q₀ = Q₁ ^ p - Q₁) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M),
      ∃ x₀ x₁ : M,
        x₀ ^ p - x₀ = (P₀.map σ).eval y ∧
        x₁ ^ p - x₁ = ((F.map (Polynomial.mapRingHom σ)).map (Polynomial.evalRingHom y)).eval x₀ := by
  have hP0_all : ∀ y : K₀, ∃ i : Fin 1, ∃ x₀ : K₀, x₀ ^ p - x₀ = ((fun _ : Fin 1 => P₀) i).eval y :=
    fun y => by obtain ⟨x₀, _, hx₀, _⟩ := hall y; exact ⟨0, x₀, hx₀⟩
  obtain ⟨⟨_, Q₀_base, hQ₀_base⟩, _⟩ :=
    artinSchreier_disj_poly_noncompact_transfer.{u, v, u} v p ht0 ht1 hgen hcartier
      (fun _ : Fin 1 => P₀) hP0_all
  let P_branch : Fin p → Polynomial K₀ := fun c => F.eval (Q₀_base + Polynomial.C (c : K₀))
  have hdisj : ∀ y : K₀, ∃ c : Fin p, ∃ x₁ : K₀, x₁ ^ p - x₁ = (P_branch c).eval y := by
    intro y
    obtain ⟨x₀, x₁, hx₀, hx₁⟩ := hall y
    have hdiff : (x₀ - Q₀_base.eval y) ^ p - (x₀ - Q₀_base.eval y) = 0 := by
      rw [sub_pow_char]
      have hQeval : P₀.eval y = (Q₀_base.eval y) ^ p - Q₀_base.eval y := by rw [hQ₀_base]; simp
      rw [hQeval] at hx₀
      calc x₀ ^ p - Q₀_base.eval y ^ p - (x₀ - Q₀_base.eval y)
          = (x₀ ^ p - x₀) - (Q₀_base.eval y ^ p - Q₀_base.eval y) := by ring
        _ = 0 := by rw [hx₀, sub_self]
    obtain ⟨c, hc⟩ := (roots_as_eq_fin_cast p (x₀ - Q₀_base.eval y)).mp hdiff
    have hx₀_eq : x₀ = Q₀_base.eval y + (c : K₀) := eq_add_of_sub_eq' hc
    refine ⟨c, x₁, ?_⟩
    rw [hx₁, hx₀_eq]
    dsimp only [P_branch]
    have hhom := Polynomial.hom_eval₂ F (RingHom.id (Polynomial K₀)) (Polynomial.evalRingHom y)
      (Q₀_base + Polynomial.C (c : K₀))
    change _ = (Polynomial.evalRingHom y) (F.eval₂ (RingHom.id _) (Q₀_base + Polynomial.C (c : K₀)))
    rw [hhom, Polynomial.eval_map]; simp
  obtain ⟨⟨c, Q₁, hQ₁⟩, _⟩ :=
    artinSchreier_disj_poly_noncompact_transfer.{u, v, u} v p ht0 ht1 hgen hcartier P_branch hdisj
  let Q₀ : Polynomial K₀ := Q₀_base + Polynomial.C (c : K₀)
  have hQ₀ : P₀ = Q₀ ^ p - Q₀ := by
    have hc_as : (c : K₀) ^ p - (c : K₀) = 0 := (roots_as_eq_fin_cast p (c : K₀)).mpr ⟨c, rfl⟩
    have h1 : Q₀ ^ p - Q₀ = (Q₀_base ^ p - Q₀_base) + Polynomial.C ((c : K₀) ^ p - (c : K₀)) := by
      dsimp only [Q₀]; rw [add_pow_char, ← Polynomial.C_pow, map_sub]; ring
    rw [h1, hc_as, map_zero, add_zero, hQ₀_base]
  refine ⟨⟨Q₀, Q₁, hQ₀, hQ₁⟩, fun {M} _ σ y => ?_⟩
  refine ⟨(Q₀.map σ).eval y, (Q₁.map σ).eval y, ?_, ?_⟩
  · rw [hQ₀, Polynomial.map_sub, Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_pow]
  · have hmap : (F.eval Q₀).map σ = (F.map (Polynomial.mapRingHom σ)).eval (Q₀.map σ) := by
      have hhom := Polynomial.hom_eval₂ F (RingHom.id (Polynomial K₀)) (Polynomial.mapRingHom σ) Q₀
      change (Polynomial.mapRingHom σ) (F.eval₂ (RingHom.id _) Q₀) = _
      rw [hhom, Polynomial.eval_map]; simp
    have heval_M : ((F.map (Polynomial.mapRingHom σ)).eval (Q₀.map σ)).eval y =
        ((F.map (Polynomial.mapRingHom σ)).map (Polynomial.evalRingHom y)).eval ((Q₀.map σ).eval y) := by
      have hhom := Polynomial.hom_eval₂ (F.map (Polynomial.mapRingHom σ))
        (RingHom.id (Polynomial M)) (Polynomial.evalRingHom y) (Q₀.map σ)
      change (Polynomial.evalRingHom y) ((F.map (Polynomial.mapRingHom σ)).eval₂ (RingHom.id _) (Q₀.map σ)) = _
      rw [hhom, Polynomial.eval_map]; simp
    have hFQ₀ : F.eval Q₀ = Q₁ ^ p - Q₁ := hQ₁
    rw [← heval_M, ← hmap, hFQ₀, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.eval_sub, Polynomial.eval_pow]

/-- **Arbitrary-Depth $n \in \mathbb{N}$ Solvable Artin–Schreier / $W_n$ Tower Transfer
(All Primes $p \ge 2$, All Depths $n \ge 0$):**
For ANY depth `n : ℕ` and ANY tower of polynomial couplings
`F : ∀ j : Fin n, MvPolynomial (Fin j) (Polynomial K₀)` (which includes EVERY Witt-vector $W_n$
Artin–Schreier–Witt polynomial system `x_j^p - x_j = P_j(y) + S_j(x_0, ..., x_{j-1}, P_0(y), ...)`
and every nonlinear solvable wild AS tower!):
If `∀ y : K₀, ∃ x : Fin n → K₀, ∀ j : Fin n, (x j)^p - x j = F_j(y; x_0, ..., x_{j-1})`,
then **finite-tree `(W-Disj)` pruning** produces a **global polynomial section**
`Q : Fin n → Polynomial K₀` solving all `n` stages identically, transferring unconditionally to
**EVERY** field extension `σ : K₀ →+* M` (including `H*`)! -/
theorem solvable_as_tower_noncompact_transfer
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (n : ℕ) (F : ∀ j : Fin n, MvPolynomial (Fin j) (Polynomial K₀))
    (hall : ∀ y : K₀, ∃ x : Fin n → K₀, ∀ j : Fin n,
      x j ^ p - x j = MvPolynomial.eval₂ (Polynomial.evalRingHom y)
        (fun i : Fin j => x ⟨i.1, i.2.trans j.2⟩) (F j)) :
    (∃ Q : Fin n → Polynomial K₀, ∀ j : Fin n,
      Q j ^ p - Q j = MvPolynomial.eval (fun i : Fin j => Q ⟨i.1, i.2.trans j.2⟩) (F j)) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M),
      ∃ x : Fin n → M, ∀ j : Fin n,
        x j ^ p - x j = MvPolynomial.eval₂ ((Polynomial.evalRingHom y).comp (Polynomial.mapRingHom σ))
          (fun i : Fin j => x ⟨i.1, i.2.trans j.2⟩) (F j) := by
  classical
  -- Finite-tree pruning induction on `k ≤ n`:
  -- Build `(Good : List (Fin k → Polynomial K₀))` and `(Bad : List (Polynomial K₀))`
  -- such that every `Q ∈ Good` is a valid partial section, every `P ∈ Bad` is NOT in `℘(K₀[Y])`,
  -- and every `(y, x)` solution either hits some `P ∈ Bad` or matches some `Q ∈ Good` on `Fin k`!
  have htree : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (Good : List (Fin k → Polynomial K₀)) (Bad : List (Polynomial K₀)),
        (∀ Q ∈ Good, ∀ j : Fin k,
          Q j ^ p - Q j = MvPolynomial.eval (fun i : Fin j => Q ⟨i.1, i.2.trans j.2⟩)
            (F ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) ∧
        (∀ P ∈ Bad, ∀ q : Polynomial K₀, P ≠ q ^ p - q) ∧
        (∀ (y : K₀) (x : Fin n → K₀),
          (∀ j : Fin n, x j ^ p - x j = MvPolynomial.eval₂ (Polynomial.evalRingHom y)
            (fun i : Fin j => x ⟨i.1, i.2.trans j.2⟩) (F j)) →
          (∃ P ∈ Bad, ∃ z : K₀, z ^ p - z = P.eval y) ∨
          (∃ Q ∈ Good, ∀ j : Fin k, x ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = (Q j).eval y)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[Fin.elim0], [], ?_, ?_, ?_⟩
      · intro _ _ j; exact Fin.elim0 j
      · intro _ h; cases h
      · intro _ _ _; exact Or.inr ⟨Fin.elim0, by simp, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro hk
      have hkn : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨Good_k, Bad_k, hGood_k, hBad_k, hcov_k⟩ := ih hkn
      -- Expand each `Q ∈ Good_k` along stage `k`: either `P_Q := eval Q (F k)` is in `℘(K₀[Y])`
      -- (yielding `p` children `Q` extended by `q₀ + C c`) or `P_Q ∉ ℘(K₀[Y])` (added to `Bad`).
      let P_of (Q : Fin k → Polynomial K₀) : Polynomial K₀ :=
        MvPolynomial.eval Q (F ⟨k, hk⟩)
      let extSec (Q : Fin k → Polynomial K₀) (q : Polynomial K₀) : Fin (k + 1) → Polynomial K₀ :=
        fun j => if h : j.1 < k then Q ⟨j.1, h⟩ else q
      let expandGood (Q : Fin k → Polynomial K₀) : List (Fin (k + 1) → Polynomial K₀) :=
        if h : ∃ q : Polynomial K₀, P_of Q = q ^ p - q then
          let q₀ := Classical.choose h
          (List.finRange p).map (fun c : Fin p => extSec Q (q₀ + Polynomial.C (c : K₀)))
        else []
      let expandBad (Q : Fin k → Polynomial K₀) : List (Polynomial K₀) :=
        if ∃ q : Polynomial K₀, P_of Q = q ^ p - q then [] else [P_of Q]
      let Good_next : List (Fin (k + 1) → Polynomial K₀) := Good_k.flatMap expandGood
      let Bad_next : List (Polynomial K₀) := Bad_k ++ Good_k.flatMap expandBad
      refine ⟨Good_next, Bad_next, ?_, ?_, ?_⟩
      · -- Validity of every `Q' ∈ Good_next`
        intro Q' hQ' ⟨jv, hjv⟩
        rw [List.mem_flatMap] at hQ'
        obtain ⟨Q, hQ_mem, hQ'_in⟩ := hQ'
        dsimp only [expandGood] at hQ'_in
        split_ifs at hQ'_in with hex
        · rw [List.mem_map] at hQ'_in
          obtain ⟨c, _, rfl⟩ := hQ'_in
          let q₀ := Classical.choose hex
          have hq₀ : P_of Q = q₀ ^ p - q₀ := Classical.choose_spec hex
          by_cases hjk : jv < k
          · have h1 : extSec Q (q₀ + Polynomial.C (c : K₀)) ⟨jv, hjv⟩ = Q ⟨jv, hjk⟩ := by
              simp [extSec, hjk]
            have h2 : (fun i : Fin jv => extSec Q (q₀ + Polynomial.C (c : K₀)) ⟨i.1, i.2.trans hjv⟩) =
                (fun i : Fin jv => Q ⟨i.1, i.2.trans hjk⟩) := by
              funext i; simp [extSec, i.2.trans hjk]
            rw [h1, h2]
            exact hGood_k Q hQ_mem ⟨jv, hjk⟩
          · have hjeq : jv = k := by omega
            subst hjeq
            have h1 : extSec Q (q₀ + Polynomial.C (c : K₀)) ⟨jv, hjv⟩ = q₀ + Polynomial.C (c : K₀) := by
              simp [extSec]
            have h2 : MvPolynomial.eval
                (fun i : Fin jv => extSec Q (q₀ + Polynomial.C (c : K₀)) ⟨i.1, i.2.trans hjv⟩)
                (F ⟨jv, lt_of_lt_of_le hjv hk⟩) = P_of Q := by
              dsimp only [P_of]
              congr 1; congr 1
              funext i; simp [extSec, i.2]
            rw [h1, h2, hq₀]
            have hc_as : (c : K₀) ^ p - (c : K₀) = 0 := (roots_as_eq_fin_cast p (c : K₀)).mpr ⟨c, rfl⟩
            rw [add_pow_char, ← Polynomial.C_pow]
            calc q₀ ^ p + Polynomial.C ((c : K₀) ^ p) - (q₀ + Polynomial.C (c : K₀))
                = (q₀ ^ p - q₀) + Polynomial.C ((c : K₀) ^ p - (c : K₀)) := by rw [map_sub]; ring
              _ = q₀ ^ p - q₀ := by rw [hc_as, map_zero, add_zero]
        · cases hQ'_in
      · -- Every `P ∈ Bad_next` is NOT in `℘(K₀[Y])`
        intro P hP q
        rw [List.mem_append] at hP
        rcases hP with hP_old | hP_new
        · exact hBad_k P hP_old q
        · rw [List.mem_flatMap] at hP_new
          obtain ⟨Q, _, hP_in⟩ := hP_new
          dsimp only [expandBad] at hP_in
          split_ifs at hP_in with hex
          · cases hP_in
          · simp only [List.mem_singleton] at hP_in
            subst hP_in
            intro heq
            exact hex ⟨q, heq⟩
      · -- Coverage of every `(y, x)` solution
        intro y x hx
        rcases hcov_k y x hx with ⟨P, hP_mem, z, hz⟩ | ⟨Q, hQ_mem, hQ_match⟩
        · exact Or.inl ⟨P, List.mem_append_left _ hP_mem, z, hz⟩
        · have hxk := hx ⟨k, hk⟩
          have heval_match : MvPolynomial.eval₂ (Polynomial.evalRingHom y)
              (fun i : Fin k => x ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) (F ⟨k, hk⟩) = (P_of Q).eval y := by
            dsimp only [P_of]
            change MvPolynomial.eval₂ (Polynomial.evalRingHom y)
              (fun i : Fin k => x ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) (F ⟨k, hk⟩) =
              (Polynomial.evalRingHom y) (MvPolynomial.eval₂ (RingHom.id _) Q (F ⟨k, hk⟩))
            rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
            congr 1
            funext i
            exact hQ_match i
          rw [heval_match] at hxk
          by_cases hex : ∃ q : Polynomial K₀, P_of Q = q ^ p - q
          · let q₀ := Classical.choose hex
            have hq₀ : P_of Q = q₀ ^ p - q₀ := Classical.choose_spec hex
            have hdiff : (x ⟨k, hk⟩ - q₀.eval y) ^ p - (x ⟨k, hk⟩ - q₀.eval y) = 0 := by
              rw [sub_pow_char]
              have hPev : (P_of Q).eval y = (q₀.eval y) ^ p - q₀.eval y := by rw [hq₀]; simp
              rw [hPev] at hxk
              calc x ⟨k, hk⟩ ^ p - q₀.eval y ^ p - (x ⟨k, hk⟩ - q₀.eval y)
                  = (x ⟨k, hk⟩ ^ p - x ⟨k, hk⟩) - (q₀.eval y ^ p - q₀.eval y) := by ring
                _ = 0 := by rw [hxk, sub_self]
            obtain ⟨c, hc⟩ := (roots_as_eq_fin_cast p (x ⟨k, hk⟩ - q₀.eval y)).mp hdiff
            have hxk_eq : x ⟨k, hk⟩ = (q₀ + Polynomial.C (c : K₀)).eval y := by
              simp [eq_add_of_sub_eq' hc]
            refine Or.inr ⟨extSec Q (q₀ + Polynomial.C (c : K₀)), ?_, ?_⟩
            · rw [List.mem_flatMap]
              refine ⟨Q, hQ_mem, ?_⟩
              dsimp only [expandGood]
              simp only [hex, ↓reduceDIte, List.mem_map]
              exact ⟨c, List.mem_finRange c, rfl⟩
            · intro j
              by_cases hjk : j.1 < k
              · simp only [extSec, hjk, ↓reduceDIte]
                exact hQ_match ⟨j.1, hjk⟩
              · have hjeq : j.1 = k := by omega
                simp only [extSec, hjk, ↓reduceDIte]
                have hfin : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hjeq
                rw [hfin, hxk_eq]
          · refine Or.inl ⟨P_of Q, List.mem_append_right _ ?_, x ⟨k, hk⟩, hxk⟩
            rw [List.mem_flatMap]
            refine ⟨Q, hQ_mem, ?_⟩
            dsimp only [expandBad]
            simp only [hex, ↓reduceIte]
            exact List.mem_singleton_self _
  -- Apply `htree n le_rfl`: `Good` MUST be nonempty by `(W-Disj)`!
  obtain ⟨Good, Bad, hGood, hBad, hcov⟩ := htree n le_rfl
  have hGood_ne : Good ≠ [] := by
    intro hEmpty
    have hdisj : ∀ y : K₀, ∃ i : Fin Bad.length, ∃ z : K₀, z ^ p - z = (Bad.get i).eval y := by
      intro y
      obtain ⟨x, hx⟩ := hall y
      rcases hcov y x hx with ⟨P, hP_mem, z, hz⟩ | ⟨Q, hQ_mem, _⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hP_mem
        exact ⟨i, z, by rw [hi]; exact hz⟩
      · rw [hEmpty] at hQ_mem; cases hQ_mem
    obtain ⟨⟨i, q, hq⟩, _⟩ :=
      artinSchreier_disj_poly_noncompact_transfer.{u, v, u} v p ht0 ht1 hgen hcartier
        (fun i : Fin Bad.length => Bad.get i) hdisj
    exact hBad (Bad.get i) (List.get_mem Bad i) q hq
  obtain ⟨Q, tl, hGeq⟩ := List.exists_cons_of_ne_nil hGood_ne
  have hQ_valid : ∀ j : Fin n,
      Q j ^ p - Q j = MvPolynomial.eval (fun i : Fin j => Q ⟨i.1, i.2.trans j.2⟩) (F j) :=
    hGood Q (by rw [hGeq]; exact List.mem_cons_self)
  refine ⟨⟨Q, hQ_valid⟩, fun {M} _ σ y => ?_⟩
  refine ⟨fun j => ((Q j).map σ).eval y, fun j => ?_⟩
  let φ : Polynomial K₀ →+* M := (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom σ)
  have hQ_j := congrArg φ (hQ_valid j)
  have hphi_Q : ∀ i : Fin n, φ (Q i) = ((Q i).map σ).eval y := fun i => rfl
  rw [map_sub, map_pow, hphi_Q j] at hQ_j
  rw [hQ_j]
  change φ (MvPolynomial.eval₂ (RingHom.id _) (fun i : Fin j => Q ⟨i.1, i.2.trans j.2⟩) (F j)) = _
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
  rfl

/-! ### Non-Solvable Wild Disjunction Boundary ($A_5$ Katz–Gabber Obstruction & Jordan's Theorem) -/

/-- **Jordan's Theorem (1872) for Finite Groups:**
In ANY finite group `G`, NO single proper subgroup `H < ⊤` can contain a conjugate of every
cyclic subgroup `Subgroup.zpowers g` (equivalently, `⋃_{x ∈ G} x H x⁻¹ ≠ G`).
This explains why non-solvable Galois covers can break `(W-Disj)` section rigidity ONLY for
multi-branch disjunctions (like 3-branch `A_5`), never for a single proper subgroup! -/
theorem no_single_proper_subgroup_covers_cyclic {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ g : G, ∀ x : G, ¬ (Subgroup.zpowers g ≤ Subgroup.map (MulAut.conj x).toMonoidHom H) := by
  classical
  -- If `H` covered every cyclic subgroup, every `g : G` would lie in some `x H x⁻¹`.
  -- Count `|(⋃ x, x H x⁻¹)|`: `1` belongs to all conjugates, and distinct conjugates are indexed by
  -- `G ⧸ H` (at most `H.index` conjugates, each contributing at most `|H| - 1` non-identity elements),
  -- giving `|⋃| ≤ 1 + H.index * (|H| - 1) = |G| - H.index + 1 < |G|` since `H.index ≥ 2`!
  by_contra hall
  push Not at hall
  have hcover : ∀ g : G, ∃ q : G ⧸ H, g ∈ Subgroup.map (MulAut.conj q.out).toMonoidHom H := by
    intro g
    obtain ⟨x, hx⟩ := hall g
    have hg_in : g ∈ Subgroup.map (MulAut.conj x).toMonoidHom H := hx (Subgroup.mem_zpowers g)
    refine ⟨QuotientGroup.mk x, ?_⟩
    -- `x⁻¹ * (QuotientGroup.mk x).out ∈ H`, so conjugating `H` by `x` equals conjugating by `q.out`!
    have hrel : (QuotientGroup.mk x : G ⧸ H).out⁻¹ * x ∈ H := by
      have hmk : QuotientGroup.mk (QuotientGroup.mk x : G ⧸ H).out = (QuotientGroup.mk x : G ⧸ H) :=
        Quotient.out_eq _
      exact (QuotientGroup.eq.mp hmk)
    rw [Subgroup.mem_map] at hg_in ⊢
    obtain ⟨h, hh, rfl⟩ := hg_in
    let d := (QuotientGroup.mk x : G ⧸ H).out⁻¹ * x
    refine ⟨d * h * d⁻¹, H.mul_mem (H.mul_mem hrel hh) (H.inv_mem hrel), ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, d]
    group
  let U : Finset G := Finset.univ.biUnion fun q : G ⧸ H =>
    (Finset.univ.filter (fun g : G => g ∈ Subgroup.map (MulAut.conj q.out).toMonoidHom H)).erase 1
  have huniv_sub : (Finset.univ : Finset G) ⊆ insert 1 U := by
    intro g _
    by_cases hg1 : g = 1
    · subst hg1; exact Finset.mem_insert_self 1 U
    · refine Finset.mem_insert_of_mem ?_
      obtain ⟨q, hq⟩ := hcover g
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
        Finset.mem_erase.mpr ⟨hg1, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hq⟩⟩⟩
  have hcard_conj : ∀ q : G ⧸ H,
      ((Finset.univ.filter (fun g : G => g ∈ Subgroup.map (MulAut.conj q.out).toMonoidHom H)).erase 1).card =
        Fintype.card H - 1 := by
    intro q
    have h1_mem : (1 : G) ∈ Finset.univ.filter (fun g : G => g ∈ Subgroup.map (MulAut.conj q.out).toMonoidHom H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (Subgroup.map (MulAut.conj q.out).toMonoidHom H).one_mem⟩
    rw [Finset.card_erase_of_mem h1_mem]
    congr 1
    have hbij : (Finset.univ.filter (fun g : G => g ∈ Subgroup.map (MulAut.conj q.out).toMonoidHom H)).card =
        Fintype.card (Subgroup.map (MulAut.conj q.out).toMonoidHom H) := by
      rw [Fintype.card_subtype]
    rw [hbij]
    exact Fintype.card_congr (Subgroup.equivMapOfInjective H (MulAut.conj q.out).toMonoidHom
      (MulAut.conj q.out).injective).toEquiv.symm
  have hcard_U : U.card ≤ Fintype.card (G ⧸ H) * (Fintype.card H - 1) := by
    calc U.card ≤ ∑ q : G ⧸ H, ((Finset.univ.filter
            (fun g : G => g ∈ Subgroup.map (MulAut.conj q.out).toMonoidHom H)).erase 1).card :=
          Finset.card_biUnion_le
      _ = ∑ _q : G ⧸ H, (Fintype.card H - 1) := Finset.sum_congr rfl fun q _ => hcard_conj q
      _ = Fintype.card (G ⧸ H) * (Fintype.card H - 1) := by simp
  have hcard_le : Fintype.card G ≤ 1 + Fintype.card (G ⧸ H) * (Fintype.card H - 1) := by
    calc Fintype.card G = (Finset.univ : Finset G).card := rfl
      _ ≤ (insert 1 U).card := Finset.card_le_card huniv_sub
      _ ≤ 1 + U.card := by
        have := Finset.card_insert_le (1 : G) U; omega
      _ ≤ 1 + Fintype.card (G ⧸ H) * (Fintype.card H - 1) := Nat.add_le_add_left hcard_U 1
  have hlag : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    simpa [Nat.card_eq_fintype_card] using this
  have hH_pos : 1 ≤ Fintype.card H := Fintype.card_pos
  have hidx_ge2 : 2 ≤ Fintype.card (G ⧸ H) := by
    by_contra hlt
    have hq_le1 : Fintype.card (G ⧸ H) ≤ 1 := by omega
    have hq_eq1 : Fintype.card (G ⧸ H) = 1 := le_antisymm hq_le1 Fintype.card_pos
    have hcard_eq : Fintype.card H = Fintype.card G := by rw [hlag, hq_eq1, one_mul]
    have htop : H = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      simpa [Nat.card_eq_fintype_card] using hcard_eq
    exact hH htop
  have hmul_sub : Fintype.card (G ⧸ H) * (Fintype.card H - 1) + Fintype.card (G ⧸ H) = Fintype.card G := by
    rw [hlag, Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_right _ hH_pos
  omega

/-- Maximal subgroup `M₁ ≅ A₄` (index 5) of `A₅`: stabilizer of `0 : Fin 5`. -/
def A5_M1 : Subgroup (alternatingGroup (Fin 5)) :=
  MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)

/-- Explicit 5-cycle `(0, 1, 2, 3, 4)` inside `A₅`. -/
def A5_fiveCycle : alternatingGroup (Fin 5) :=
  ⟨Equiv.addRight (1 : Fin 5), by
    rw [Equiv.Perm.mem_alternatingGroup]
    have h5 : Equiv.addRight (1 : Fin 5) =
        Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 := by
      ext i; fin_cases i <;> rfl
    rw [h5, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
    decide⟩

/-- Maximal subgroup `M₂ ≅ D₁₀` (index 6) of `A₅`: normalizer of `⟨(0,1,2,3,4)⟩`. -/
def A5_M2 : Subgroup (alternatingGroup (Fin 5)) :=
  Subgroup.normalizer (Subgroup.zpowers A5_fiveCycle : Set (alternatingGroup (Fin 5)))

/-- Maximal subgroup `M₃ ≅ S₃` (index 10) of `A₅`: stabilizer of `{0, 1} : Set (Fin 5)`. -/
def A5_M3 : Subgroup (alternatingGroup (Fin 5)) :=
  MulAction.stabilizer (alternatingGroup (Fin 5)) ({0, 1} : Set (Fin 5))

/-- `A₅ = alternatingGroup (Fin 5)` is NOT solvable! -/
theorem A5_not_isSolvable : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have h5 : 5 ≤ Nat.card (Fin 5) := by simp
  have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup h5
  have hcomm : commutator (alternatingGroup (Fin 5)) = ⊤ := by
    rcases hsimp.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin 5))) with hbot | htop
    · exfalso
      let g₂ : alternatingGroup (Fin 5) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul,
          Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
          Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
        decide⟩
      have hmem := Subgroup.commutator_mem_commutator
        (Subgroup.mem_top A5_fiveCycle) (Subgroup.mem_top g₂)
      change _ ∈ commutator (alternatingGroup (Fin 5)) at hmem
      rw [hbot, Subgroup.mem_bot] at hmem
      have hcomm_eq : A5_fiveCycle * g₂ = g₂ * A5_fiveCycle := by
        rw [commutatorElement_def] at hmem
        calc A5_fiveCycle * g₂
            = (A5_fiveCycle * g₂ * A5_fiveCycle⁻¹ * g₂⁻¹) * (g₂ * A5_fiveCycle) := by group
          _ = 1 * (g₂ * A5_fiveCycle) := by rw [hmem]
          _ = g₂ * A5_fiveCycle := one_mul _
      have h0 := congrArg (fun g : alternatingGroup (Fin 5) => g • (0 : Fin 5)) hcomm_eq
      exact absurd h0 (by decide)
    · exact htop
  have hder : ∀ n : ℕ, Subgroup.derivedSeries (alternatingGroup (Fin 5)) n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ, ih]
      exact hcomm
  obtain ⟨n, hn⟩ := hsolv.solvable
  rw [hder n] at hn
  have : Nontrivial (alternatingGroup (Fin 5)) :=
    ⟨⟨A5_fiveCycle, 1, fun h =>
      absurd (congrArg (fun g : alternatingGroup (Fin 5) => g • (0 : Fin 5)) h) (by decide)⟩⟩
  exact bot_ne_top hn.symm

/-- **Non-Solvable Wild Disjunction Boundary (`A₅` Maximal Covering Theorem, ZERO `native_decide`):**
Every proper subgroup `H < A₅` is contained in a conjugate of one of the THREE maximal subgroups
`A5_M1` (`≅ A₄`, index 5), `A5_M2` (`≅ D₁₀`, index 6), or `A5_M3` (`≅ S₃`, index 10)!
Moreover, `A5_M1, A5_M2, A5_M3` are all strictly proper (`≠ ⊤`). -/
theorem A5_every_proper_subgroup_in_three_maximals :
    (A5_M1 ≠ ⊤ ∧ A5_M2 ≠ ⊤ ∧ A5_M3 ≠ ⊤) ∧
    ∀ H : Subgroup (alternatingGroup (Fin 5)), H ≠ ⊤ →
      ∃ g : alternatingGroup (Fin 5),
        H ≤ Subgroup.map (MulAut.conj g).toMonoidHom A5_M1 ∨
        H ≤ Subgroup.map (MulAut.conj g).toMonoidHom A5_M2 ∨
        H ≤ Subgroup.map (MulAut.conj g).toMonoidHom A5_M3 := by
  classical
  have hnat_A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have hcard_A5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    rw [← Nat.card_eq_fintype_card]; exact hnat_A5
  have h5 : 5 ≤ Nat.card (Fin 5) := by simp
  have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup h5
  have hpow5 : ∀ k : ℕ, (A5_fiveCycle ^ k) • (0 : Fin 5) = ⟨k % 5, Nat.mod_lt k (by decide)⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_smul, ih]
      apply Fin.ext
      change (k % 5 + 1) % 5 = (k + 1) % 5
      omega
  -- Properness of `M₁, M₂, M₃`
  have hM1_ne : A5_M1 ≠ ⊤ := by
    intro htop
    have hmem : A5_fiveCycle ∈ A5_M1 := by rw [htop]; trivial
    have h0 : A5_fiveCycle • (0 : Fin 5) = 0 := hmem
    have hne : A5_fiveCycle • (0 : Fin 5) ≠ 0 := by decide
    exact hne h0
  have hM3_ne : A5_M3 ≠ ⊤ := by
    intro htop
    have hmem : A5_fiveCycle ∈ A5_M3 := by rw [htop]; trivial
    have h1 : (A5_fiveCycle • (1 : Fin 5)) ∈ ({0, 1} : Set (Fin 5)) := by
      have hset : A5_fiveCycle • ({0, 1} : Set (Fin 5)) = {0, 1} := hmem
      rw [← hset]
      exact Set.smul_mem_smul_set (by simp)
    have hval : A5_fiveCycle • (1 : Fin 5) = 2 := by decide
    rw [hval] at h1
    rcases h1 with h20 | h21
    · exact absurd h20 (by decide)
    · exact absurd h21 (by decide)
  have hM2_ne : A5_M2 ≠ ⊤ := by
    intro htop
    -- If `normalizer P5 = ⊤`, then `P5` is normal in `A₅`, contradicting simplicity (order 5 ≠ 1, 60)!
    have : (Subgroup.zpowers A5_fiveCycle).Normal :=
      ⟨fun n hn g => by
        have hg : g ∈ A5_M2 := by rw [htop]; trivial
        exact (Subgroup.mem_normalizer_iff.mp hg n).mp hn⟩
    rcases hsimp.eq_bot_or_eq_top_of_normal (Subgroup.zpowers A5_fiveCycle) with hbot | htop5
    · have hmem : A5_fiveCycle ∈ (⊥ : Subgroup (alternatingGroup (Fin 5))) := by
        rw [← hbot]; exact Subgroup.mem_zpowers _
      rw [Subgroup.mem_bot] at hmem
      have hne : A5_fiveCycle ≠ 1 := by
        intro h1
        have := congrArg (fun g : alternatingGroup (Fin 5) => g • (0 : Fin 5)) h1
        exact absurd this (by decide)
      exact hne hmem
    · have hord5 : orderOf A5_fiveCycle = 5 := by
        rw [orderOf_eq_iff (by omega)]
        refine ⟨?_, fun m hm hpos => ?_⟩
        · apply Subtype.ext; ext i; fin_cases i <;> rfl
        · intro hm1
          have := congrArg (fun g : alternatingGroup (Fin 5) => g • (0 : Fin 5)) hm1
          rw [hpow5 m] at this
          have h0 : m % 5 = 0 := congrArg Fin.val this
          omega
      have hcard5 : Nat.card (Subgroup.zpowers A5_fiveCycle) = 5 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hord5]
      have hcard_top : Nat.card (Subgroup.zpowers A5_fiveCycle) = 60 := by
        rw [htop5, Subgroup.card_top, hnat_A5]
      omega
  -- Helper: `A₅` acts transitively on `Fin 5` and on 2-element subsets of `Fin 5`
  have htrans1 : ∀ i : Fin 5, ∃ g : alternatingGroup (Fin 5), g • (0 : Fin 5) = i := by
    intro i
    refine ⟨A5_fiveCycle ^ i.1, ?_⟩
    rw [hpow5 i.1]
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.2
  have htrans2 : ∀ (a b : Fin 5), a ≠ b →
      ∃ g : alternatingGroup (Fin 5), g • ({0, 1} : Set (Fin 5)) = {a, b} := by
    intro a b hab
    -- Pick a permutation `σ : Equiv.Perm (Fin 5)` with `σ 0 = a, σ 1 = b`; if `sign σ = -1`,
    -- precompose with `swap 2 3` (which fixes `0` and `1` and flips the sign to `+1`!).
    have hex_perm : ∃ σ : Equiv.Perm (Fin 5), σ 0 = a ∧ σ 1 = b := by
      let σ₁ := Equiv.swap (0 : Fin 5) a
      have h1_ne : σ₁ 1 ≠ a := by
        intro h0
        have := σ₁.injective (h0.trans (Equiv.swap_apply_left (0 : Fin 5) a).symm)
        exact absurd this (by decide)
      let σ₂ := Equiv.swap (σ₁ 1) b
      refine ⟨σ₂ * σ₁, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left, σ₂]
        exact Equiv.swap_apply_of_ne_of_ne h1_ne.symm hab
      · simp only [Equiv.Perm.mul_apply, σ₂, Equiv.swap_apply_left]
    obtain ⟨σ, hσ0, hσ1⟩ := hex_perm
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
    · refine ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hpos⟩, ?_⟩
      ext x; simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl hσ0
        · exact Or.inr hσ1
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, hσ0⟩
        · exact ⟨1, Or.inr rfl, hσ1⟩
    · let τ : Equiv.Perm (Fin 5) := σ * Equiv.swap 2 3
      have hτ_sign : Equiv.Perm.sign τ = 1 := by
        rw [map_mul, hneg, Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]; decide
      have hτ0 : τ 0 = a := by
        simp only [τ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3), hσ0]
      have hτ1 : τ 1 = b := by
        simp only [τ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 3), hσ1]
      refine ⟨⟨τ, Equiv.Perm.mem_alternatingGroup.mpr hτ_sign⟩, ?_⟩
      ext x; simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl hτ0
        · exact Or.inr hτ1
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, hτ0⟩
        · exact ⟨1, Or.inr rfl, hτ1⟩
  refine ⟨⟨hM1_ne, hM2_ne, hM3_ne⟩, fun H hH => ?_⟩
  -- Step 1: Index `|A₅ : H|` cannot be `1, 2, 3, 4` by simplicity of `A₅`!
  have hlag : Fintype.card (alternatingGroup (Fin 5) ⧸ H) * Fintype.card H = 60 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_A5] at this
    exact this.symm
  have hidx_ge5 : 5 ≤ Fintype.card (alternatingGroup (Fin 5) ⧸ H) := by
    by_contra hlt
    have hidx_le4 : Fintype.card (alternatingGroup (Fin 5) ⧸ H) ≤ 4 := by omega
    -- Left multiplication action gives a homomorphism `φ : A₅ →* Equiv.Perm (A₅ ⧸ H)`
    let φ : alternatingGroup (Fin 5) →* Equiv.Perm (alternatingGroup (Fin 5) ⧸ H) :=
      MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ H)
    -- `ker φ` is normal in `A₅`, so `ker φ = ⊥` or `ker φ = ⊤`!
    rcases hsimp.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
    · -- If `ker φ = ⊥`, then `φ` is injective, so `60 ≤ (|A₅ ⧸ H|)! ≤ 4! = 24`, contradiction!
      have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
      have hcard_le : 60 ≤ Fintype.card (Equiv.Perm (alternatingGroup (Fin 5) ⧸ H)) := by
        rw [← hcard_A5]; exact Fintype.card_le_of_injective φ hinj
      rw [Fintype.card_perm] at hcard_le
      have hfac : (Fintype.card (alternatingGroup (Fin 5) ⧸ H)).factorial ≤ 24 :=
        Nat.factorial_le hidx_le4
      omega
    · -- If `ker φ = ⊤`, then every `g ∈ A₅` fixes `1 * H`, so `g ∈ H`, hence `H = ⊤`, contradiction!
      apply hH
      rw [eq_top_iff]
      intro g _
      have hg_ker : g ∈ φ.ker := by rw [htop]; trivial
      have hfix : g • (QuotientGroup.mk (1 : alternatingGroup (Fin 5)) : alternatingGroup (Fin 5) ⧸ H) =
          QuotientGroup.mk 1 := by
        have := congrArg (fun σ => σ (QuotientGroup.mk 1)) hg_ker
        simpa [φ] using this
      have hq : QuotientGroup.mk g = (QuotientGroup.mk 1 : alternatingGroup (Fin 5) ⧸ H) := by
        change QuotientGroup.mk (g * 1) = QuotientGroup.mk 1 at hfix
        simpa using hfix
      have hmem := QuotientGroup.eq.mp hq
      simpa using H.inv_mem hmem
  have hH_le12 : Fintype.card H ≤ 12 := by nlinarith
  -- Step 2: Case split on whether `5 ∣ Fintype.card H`!
  by_cases h5H : 5 ∣ Fintype.card H
  · -- `|H| ∈ {5, 10}`: `H` has a unique (hence normal!) Sylow 5-subgroup `P`!
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P_H : Sylow 5 H := default
    have hcard_PH : Fintype.card P_H = 5 := by
      have hcard := P_H.card_eq_multiplicity
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
      -- Since `5 ∣ |H|` and `|H| ≤ 12`, `padicValNat 5 |H| = 1`!
      have hH_cases : Fintype.card H = 5 ∨ Fintype.card H = 10 := by
        obtain ⟨q, hq⟩ := h5H
        have hq_pos : 0 < q := by
          have : 0 < Fintype.card H := Fintype.card_pos; omega
        have hq_le2 : q ≤ 2 := by omega
        rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl <;> omega
      rcases hH_cases with h5eq | h10eq
      · rw [h5eq] at hcard
        simpa [Nat.Prime.factorization_self (by decide : Nat.Prime 5)] using hcard
      · rw [h10eq] at hcard
        have hfac10 : (10 : ℕ).factorization 5 = 1 := by
          rw [show (10 : ℕ) = 2 * 5 by norm_num,
            Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            Nat.Prime.factorization_self (by decide : Nat.Prime 5)]
          have h25 : (2 : ℕ).factorization 5 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by decide)
          omega
        simpa [hfac10] using hcard
    have huniq_PH : Nat.card (Sylow 5 H) = 1 := by
      have hmod : Nat.card (Sylow 5 H) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 H
      have hdvd : Nat.card (Sylow 5 H) ∣ P_H.toSubgroup.index := Sylow.card_dvd_index P_H
      have hmul_idx := Subgroup.index_mul_card P_H.toSubgroup
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_PH] at hmul_idx
      have hH_pos : 0 < Fintype.card H := Fintype.card_pos
      have hidx_PH : P_H.toSubgroup.index ≤ 2 := by omega
      have hidx_pos : 0 < P_H.toSubgroup.index := by omega
      have hpos : 0 < Nat.card (Sylow 5 H) := Nat.card_pos
      have hle2 : Nat.card (Sylow 5 H) ≤ 2 := (Nat.le_of_dvd hidx_pos hdvd).trans hidx_PH
      rw [Nat.ModEq] at hmod
      omega
    have : Subsingleton (Sylow 5 H) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hP_norm : P_H.toSubgroup.Normal := Sylow.normal_of_subsingleton P_H
    -- Embed `P_H` as a Sylow 5-subgroup `P` of `A₅`, and compare with `P₅ = zpowers A5_fiveCycle`!
    let P_sub : Subgroup (alternatingGroup (Fin 5)) := P_H.toSubgroup.map H.subtype
    have hcard_Psub : Nat.card P_sub = 5 := by
      rw [Nat.card_eq_fintype_card]
      have := Fintype.card_congr (Subgroup.equivMapOfInjective P_H.toSubgroup H.subtype Subtype.val_injective).toEquiv
      rw [← this, hcard_PH]
    have hcard_P5 : Nat.card (Subgroup.zpowers A5_fiveCycle) = 5 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
      rw [orderOf_eq_iff (by omega)]
      refine ⟨by apply Subtype.ext; ext i; fin_cases i <;> rfl, fun m hm hpos hm1 => ?_⟩
      have := congrArg (fun g : alternatingGroup (Fin 5) => g • (0 : Fin 5)) hm1
      rw [hpow5 m] at this
      have h0 : m % 5 = 0 := congrArg Fin.val this
      omega
    have hfac60 : (60 : ℕ).factorization 5 = 1 := by
      rw [show (60 : ℕ) = 12 * 5 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 5)]
      have h12 : (12 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      omega
    let S1 : Sylow 5 (alternatingGroup (Fin 5)) :=
      Sylow.ofCard P_sub (by rw [hnat_A5, hfac60, pow_one]; exact hcard_Psub)
    let S2 : Sylow 5 (alternatingGroup (Fin 5)) :=
      Sylow.ofCard (Subgroup.zpowers A5_fiveCycle)
        (by rw [hnat_A5, hfac60, pow_one]; exact hcard_P5)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin 5)) S2 S1
    -- `g • S2 = S1`, so `H ≤ normalizer S1 = conj g (normalizer S2) = conj g M₂`!
    refine ⟨g, Or.inr (Or.inl ?_)⟩
    intro x hx
    have hx_norm : x ∈ Subgroup.normalizer (S1 : Set (alternatingGroup (Fin 5))) := by
      rw [Subgroup.mem_set_normalizer_iff]
      intro y
      have hS1_eq : (S1 : Subgroup (alternatingGroup (Fin 5))) = P_sub := Sylow.coe_ofCard _ _
      change y ∈ (S1 : Subgroup _) ↔ x * y * x⁻¹ ∈ (S1 : Subgroup _)
      rw [hS1_eq]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hconj : ⟨x, hx⟩ * a * ⟨x, hx⟩⁻¹ ∈ P_H.toSubgroup :=
          hP_norm.conj_mem a ha ⟨x, hx⟩
        exact ⟨⟨x, hx⟩ * a * ⟨x, hx⟩⁻¹, hconj, rfl⟩
      · intro hxy
        rcases hxy with ⟨b, hb, hbeq⟩
        have hconj : ⟨x, hx⟩⁻¹ * b * ⟨x, hx⟩ ∈ P_H.toSubgroup := by
          have := hP_norm.conj_mem b hb ⟨x, hx⟩⁻¹
          simpa using this
        refine ⟨⟨x, hx⟩⁻¹ * b * ⟨x, hx⟩, hconj, ?_⟩
        change (b : alternatingGroup (Fin 5)) = x * y * x⁻¹ at hbeq
        change x⁻¹ * (b : alternatingGroup (Fin 5)) * x = y
        rw [hbeq]; group
    rw [Subgroup.mem_map]
    refine ⟨g⁻¹ * x * g, ?_, by simp [MulAut.conj_apply]; group⟩
    have hxS1 : x • S1 = S1 := Sylow.smul_eq_iff_mem_normalizer.mpr hx_norm
    have hconjS2 : (g⁻¹ * x * g) • S2 = S2 := by
      rw [mul_smul, mul_smul, hg, hxS1, ← hg, inv_smul_smul]
    have hmem_norm2 : g⁻¹ * x * g ∈ Subgroup.normalizer (S2 : Set (alternatingGroup (Fin 5))) :=
      Sylow.smul_eq_iff_mem_normalizer.mp hconjS2
    have hS2_eq : (S2 : Set (alternatingGroup (Fin 5))) = (Subgroup.zpowers A5_fiveCycle : Set _) := by
      ext z
      change z ∈ (S2 : Subgroup _) ↔ z ∈ Subgroup.zpowers A5_fiveCycle
      rw [Sylow.coe_ofCard]
    rw [hS2_eq] at hmem_norm2
    exact hmem_norm2
  · -- `¬ 5 ∣ |H|`: Every orbit of `H` on `Fin 5` has size `≤ 4`, so `∑ |orbit| = 5` forces
    -- an orbit of size `1` (giving `H ≤ conj g M₁`) OR an orbit of size `2` (giving `H ≤ conj g M₃`)!
    have horb_ne5 : ∀ x : Fin 5, Fintype.card (MulAction.orbit H x) ≠ 5 := by
      intro x heq
      have heq_card : Fintype.card (MulAction.orbit H x) = Fintype.card (H ⧸ MulAction.stabilizer H x) :=
        Fintype.card_congr (MulAction.orbitEquivQuotientStabilizer H x)
      have hlag_H := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer H x)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← heq_card, heq] at hlag_H
      exact h5H ⟨Fintype.card (MulAction.stabilizer H x), hlag_H⟩
    -- Show there exists `x : Fin 5` with `Fintype.card (MulAction.orbit H x) ≤ 2`!
    have hex_small : ∃ x : Fin 5, Fintype.card (MulAction.orbit H x) ≤ 2 := by
      by_contra hall_ge3
      push Not at hall_ge3
      -- Pick `x₀ = 0`: its orbit has size `3` or `4` (since `≠ 5` and `≤ 5`), so there exists `x₁` outside `orbit H 0`!
      have hcard0_lt5 : Fintype.card (MulAction.orbit H (0 : Fin 5)) < 5 := by
        have hle5 : Fintype.card (MulAction.orbit H (0 : Fin 5)) ≤ 5 := by
          simpa using Fintype.card_subtype_le (fun y : Fin 5 => y ∈ MulAction.orbit H (0 : Fin 5))
        exact lt_of_le_of_ne hle5 (horb_ne5 0)
      have hex_out : ∃ x₁ : Fin 5, x₁ ∉ MulAction.orbit H (0 : Fin 5) := by
        by_contra hall_in
        push Not at hall_in
        have h5eq : Fintype.card (MulAction.orbit H (0 : Fin 5)) = 5 := by
          have : (Finset.univ.filter (fun y : Fin 5 => y ∈ MulAction.orbit H (0 : Fin 5))) = Finset.univ := by
            ext y; simp [hall_in y]
          rw [Fintype.card_subtype, this]; decide
        omega
      obtain ⟨x₁, hx₁⟩ := hex_out
      -- `orbit H 0` and `orbit H x₁` are disjoint subsets of `Fin 5`, each of size `≥ 3`, giving `≥ 6 > 5`!
      let S₀ : Finset (Fin 5) := Finset.univ.filter (fun y => y ∈ MulAction.orbit H (0 : Fin 5))
      let S₁ : Finset (Fin 5) := Finset.univ.filter (fun y => y ∈ MulAction.orbit H x₁)
      have hdisj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro y hy0 hy1
        rw [Finset.mem_filter] at hy0 hy1
        have heq_orb := MulAction.orbit_eq_iff.mpr hy0.2
        have hmem_x1 : x₁ ∈ MulAction.orbit H (0 : Fin 5) := by
          rw [← heq_orb]
          exact MulAction.mem_orbit_symm.mp hy1.2
        exact hx₁ hmem_x1
      have hsum_le5 : S₀.card + S₁.card ≤ 5 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by simp)
      have hS0 : 3 ≤ S₀.card := by
        have := hall_ge3 0
        change 3 ≤ (Finset.univ.filter (fun y : Fin 5 => y ∈ MulAction.orbit H (0 : Fin 5))).card
        rw [← Fintype.card_subtype]; exact this
      have hS1 : 3 ≤ S₁.card := by
        have := hall_ge3 x₁
        change 3 ≤ (Finset.univ.filter (fun y : Fin 5 => y ∈ MulAction.orbit H x₁)).card
        rw [← Fintype.card_subtype]; exact this
      omega
    obtain ⟨x, hx_le2⟩ := hex_small
    have hx_pos : 1 ≤ Fintype.card (MulAction.orbit H x) := by
      have : Nonempty (MulAction.orbit H x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
      exact Fintype.card_pos
    rcases (show Fintype.card (MulAction.orbit H x) = 1 ∨ Fintype.card (MulAction.orbit H x) = 2 by omega)
      with h1 | h2
    · -- Orbit of size 1: `H` fixes `x`! Conjugate `0` to `x` via `htrans1`!
      obtain ⟨g, hg⟩ := htrans1 x
      refine ⟨g, Or.inl ?_⟩
      intro h hh
      rw [Subgroup.mem_map]
      refine ⟨g⁻¹ * h * g, ?_, by simp [MulAut.conj_apply]; group⟩
      change (g⁻¹ * h * g) • (0 : Fin 5) = 0
      rw [mul_smul, mul_smul, hg]
      have hfix : h • x = x := by
        have hmem1 : (⟨h • x, ⟨⟨h, hh⟩, rfl⟩⟩ : MulAction.orbit H x) = ⟨x, MulAction.mem_orbit_self x⟩ :=
          (Fintype.card_le_one_iff.mp h1.le) _ _
        exact congrArg Subtype.val hmem1
      rw [hfix, ← hg, inv_smul_smul]
    · -- Orbit of size 2: `orbit H x = {x, y}` (`x ≠ y`) is `H`-invariant! Conjugate `{0, 1}` to `{x, y}`!
      let Sx : Finset (Fin 5) := Finset.univ.filter (fun z => z ∈ MulAction.orbit H x)
      have hSx_card : Sx.card = 2 := by rw [← Fintype.card_subtype]; exact h2
      have hx_in : x ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ x, MulAction.mem_orbit_self x⟩
      obtain ⟨y, hy_in, hyx⟩ : ∃ y ∈ Sx, y ≠ x := by
        have hne : (Sx.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx_in, hSx_card]; omega)
        obtain ⟨y, hy⟩ := hne
        exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
      have hSx_eq : (MulAction.orbit H x : Set (Fin 5)) = {x, y} := by
        have hsub : ({x, y} : Finset (Fin 5)) ⊆ Sx := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard_pair : ({x, y} : Finset (Fin 5)).card = 2 := Finset.card_pair hyx.symm
        have hfin_eq : ({x, y} : Finset (Fin 5)) = Sx :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        ext z
        have : z ∈ Sx ↔ z ∈ ({x, y} : Finset (Fin 5)) := by rw [hfin_eq]
        simpa [Sx] using this
      obtain ⟨g, hg⟩ := htrans2 x y hyx.symm
      refine ⟨g, Or.inr (Or.inr ?_)⟩
      intro h hh
      rw [Subgroup.mem_map]
      refine ⟨g⁻¹ * h * g, ?_, by simp [MulAut.conj_apply]; group⟩
      change (g⁻¹ * h * g) • ({0, 1} : Set (Fin 5)) = {0, 1}
      rw [mul_smul, mul_smul, hg, ← hSx_eq]
      have hstab : h • (MulAction.orbit H x : Set (Fin 5)) = MulAction.orbit H x := by
        ext z
        simp only [Set.mem_smul_set]
        constructor
        · rintro ⟨w, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
          exact ⟨⟨h * k, H.mul_mem hh hk⟩, by simp [mul_smul]⟩
        · rintro ⟨⟨k, hk⟩, rfl⟩
          exact ⟨(h⁻¹ * k) • x, ⟨⟨h⁻¹ * k, H.mul_mem (H.inv_mem hh) hk⟩, rfl⟩, by simp [mul_smul]⟩
      rw [hstab, hSx_eq, ← hg, inv_smul_smul]

/-- **Corollary (`A₅` Solvable Subgroup Covering):**
Since `A₅` is non-solvable, EVERY solvable subgroup `S ≤ A₅` is proper, hence contained in a
conjugate of one of the three maximal subgroups `(A5_M1, A5_M2, A5_M3)` of indices `(5, 6, 10)`. -/
theorem A5_every_solvable_subgroup_in_three_maximals
    (S : Subgroup (alternatingGroup (Fin 5))) [Group.IsSolvable S] :
    ∃ g : alternatingGroup (Fin 5),
      S ≤ Subgroup.map (MulAut.conj g).toMonoidHom A5_M1 ∨
      S ≤ Subgroup.map (MulAut.conj g).toMonoidHom A5_M2 ∨
      S ≤ Subgroup.map (MulAut.conj g).toMonoidHom A5_M3 := by
  have hS_ne : S ≠ ⊤ := by
    intro htop
    apply A5_not_isSolvable
    have e : S ≃* alternatingGroup (Fin 5) :=
      (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  exact A5_every_proper_subgroup_in_three_maximals.2 S hS_ne

end WildTowersAndNonSolvableBoundary

/-! ## Section 3: Target 2B — Higher Hasse–Schmidt $\partial^{[p^k]}$ & Kato's Logarithmic `rsw` vs. Kuhlmann Defect -/

section HigherHasseSchmidtAndKatoDefect

/-- **Hasse–Schmidt Iterative Derivation** $\partial = (\partial^{[n]})_{n \ge 0}$ on a
commutative ring `R` (characteristic-free; essential in characteristic `p > 0` where ordinary
iterated derivations vanish on $p$-th powers while $\partial^{[p^k]}(a^{p^k}) = (\partial^{[1]} a)^{p^k}$). -/
structure HasseSchmidtDeriv (R : Type*) [CommRing R] where
  /-- The `n`-th divided-power derivation $\partial^{[n]} : R \to_+ R$. -/
  d : ℕ → R →+ R
  /-- Normalization $\partial^{[0]} = \mathrm{id}$. -/
  d_zero : ∀ a : R, d 0 a = a
  /-- Higher Leibniz rule: $\partial^{[n]}(ab) = \sum_{k=0}^n \partial^{[k]}(a)\,\partial^{[n-k]}(b)$. -/
  leibniz : ∀ (n : ℕ) (a b : R),
    d n (a * b) = ∑ k ∈ Finset.range (n + 1), d k a * d (n - k) b
  /-- Iterativity (divided-power composition law):
  $\partial^{[m]}(\partial^{[n]}(a)) = \binom{m+n}{m} \partial^{[m+n]}(a)$. -/
  iterative : ∀ (m n : ℕ) (a : R),
    d m (d n a) = ((m + n).choose m : R) * d (m + n) a

/-- First-order Leibniz rule for `D.d 1`. -/
theorem hs_deriv_one_mul {R : Type*} [CommRing R] (D : HasseSchmidtDeriv R) (a b : R) :
    D.d 1 (a * b) = a * D.d 1 b + D.d 1 a * b := by
  rw [D.leibniz 1 a b, Finset.sum_range_succ, Finset.sum_range_one]
  simp [D.d_zero]

/-- Power rule for `D.d 1`: $\partial^{[1]}(a^k) = k a^{k-1} \partial^{[1]}(a)$. -/
theorem hs_deriv_one_pow {R : Type*} [CommRing R] (D : HasseSchmidtDeriv R) (a : R) :
    ∀ k : ℕ, D.d 1 (a ^ k) = (k : R) * a ^ (k - 1) * D.d 1 a
  | 0 => by
    have h1 := hs_deriv_one_mul D 1 1
    simp only [mul_one, one_mul] at h1
    have hd1 : D.d 1 1 = 0 := by
      have : D.d 1 1 + 0 = D.d 1 1 + D.d 1 1 := by rw [add_zero]; exact h1
      exact (add_left_cancel this).symm
    simpa using hd1
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, hs_deriv_one_mul, hs_deriv_one_pow D a (k + 1)]
    have hk : k + 2 - 1 = k + 1 := rfl
    have hk1 : k + 1 - 1 = k := rfl
    rw [hk, hk1]
    push_cast
    rw [pow_succ a k]
    ring

/-- In characteristic `p`, `D.d 1` kills all `p`-th powers: $\partial^{[1]}(a^p) = 0$. -/
theorem hs_deriv_one_pow_prime {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (D : HasseSchmidtDeriv R) (a : R) :
    D.d 1 (a ^ p) = 0 := by
  rw [hs_deriv_one_pow, CharP.cast_eq_zero R p, zero_mul, zero_mul]

/-- In characteristic `p`, `D.d 1` acts as $-\partial^{[1]}$ on Artin–Schreier images:
$\partial^{[1]}(a^p - a) = -\partial^{[1]}(a)$. -/
theorem hs_deriv_one_as_eq {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (D : HasseSchmidtDeriv R) (a : R) :
    D.d 1 (a ^ p - a) = -D.d 1 a := by
  rw [map_sub, hs_deriv_one_pow_prime p D a, zero_sub]

/-- Every positive-order Hasse–Schmidt derivation kills `1`: $\partial^{[n]}(1) = 0$ for all `n ≥ 1`. -/
theorem hs_deriv_n_one {R : Type*} [CommRing R] (D : HasseSchmidtDeriv R) :
    ∀ n : ℕ, 1 ≤ n → D.d n 1 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hleib := D.leibniz n 1 1
    rw [one_mul] at hleib
    -- Split off `k = n` and `k = 0` from `Finset.range (n + 1)`
    rw [Finset.sum_range_succ, Nat.sub_self, D.d_zero, mul_one] at hleib
    have hsum0 : ∑ k ∈ Finset.range n, D.d k 1 * D.d (n - k) 1 = D.d n 1 := by
      have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
      rw [← Finset.add_sum_erase _ _ h0mem, D.d_zero, Nat.sub_zero, one_mul]
      have hrest : ∑ k ∈ (Finset.range n).erase 0, D.d k 1 * D.d (n - k) 1 = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hkn : k < n := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
        rw [ih k hkn (Nat.pos_of_ne_zero hk0), zero_mul]
      rw [hrest, add_zero]
    rw [hsum0] at hleib
    have h0 : D.d n 1 + 0 = D.d n 1 + D.d n 1 := by rw [add_zero]; exact hleib
    exact (add_left_cancel h0).symm

/-- First-order reciprocal rule in a field: $\partial^{[1]}(a^{-1}) = -a^{-2}\,\partial^{[1]}(a)$. -/
theorem hs_deriv_one_inv {K : Type*} [Field K] (D : HasseSchmidtDeriv K) {a : K} (ha : a ≠ 0) :
    D.d 1 a⁻¹ = -(a⁻¹ ^ 2) * D.d 1 a := by
  have h1 : D.d 1 (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ ha]; exact hs_deriv_n_one D 1 le_rfl
  rw [hs_deriv_one_mul] at h1
  have h2 : a * D.d 1 a⁻¹ = -(D.d 1 a * a⁻¹) := eq_neg_of_add_eq_zero_left h1
  calc D.d 1 a⁻¹ = a⁻¹ * (a * D.d 1 a⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ * -(D.d 1 a * a⁻¹) := by rw [h2]
    _ = -(a⁻¹ ^ 2) * D.d 1 a := by ring

/-- Chain rule for polynomial evaluation under `D.d 1` when coefficients are `D.d 1`-constants. -/
theorem hs_deriv_one_eval {R : Type*} [CommRing R] (D : HasseSchmidtDeriv R)
    (P : Polynomial R) (hPconst : ∀ i : ℕ, D.d 1 (P.coeff i) = 0) (a : R) :
    D.d 1 (P.eval a) = P.derivative.eval a * D.d 1 a := by
  rw [Polynomial.eval_eq_sum_range, map_sum]
  have hderiv : P.derivative.eval a =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((i : R) * a ^ (i - 1)) := by
    rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
      (Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)))]
    by_cases hdeg : P.natDegree = 0
    · simp only [hdeg, zero_add, Finset.sum_range_one, Polynomial.coeff_derivative,
        Nat.cast_zero, zero_mul, mul_zero, pow_zero, mul_one]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · have hsum_shift :
          ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((i : R) * a ^ (i - 1)) =
            ∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) * (((i + 1 : ℕ) : R) * a ^ i) := by
        rw [Finset.sum_range_succ']
        simp
      rw [hsum_shift]
      have htop : P.derivative.coeff P.natDegree = 0 := by
        rw [Polynomial.coeff_derivative]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul]
      rw [Finset.sum_range_succ, htop, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_derivative]
      push_cast
      ring
  rw [hderiv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs_deriv_one_mul, hPconst i, zero_mul, add_zero, hs_deriv_one_pow]
  ring

/-- The **Taylor / Hasse–Schmidt Ring Homomorphism**
$\Phi_D : R \to R\llbracket X \rrbracket$, $a \mapsto \sum_{n=0}^{\infty} \partial^{[n]}(a)\,X^n$. -/
noncomputable def hsToPowerSeries {R : Type*} [CommRing R] (D : HasseSchmidtDeriv R) :
    R →+* PowerSeries R where
  toFun a := PowerSeries.mk fun n => D.d n a
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; exact D.d_zero 1
    · exact hs_deriv_n_one D n (Nat.pos_of_ne_zero hn)
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, D.leibniz,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [PowerSeries.coeff_mk]
  map_zero' := by
    ext n; simp [PowerSeries.coeff_mk]
  map_add' a b := by
    ext n; simp [PowerSeries.coeff_mk]

private theorem powerSeries_coeff_pow_prime {R : Type*} [CommRing R]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) = if p ∣ n then (PowerSeries.coeff (n / p) f) ^ p else 0 := by
  classical
  have hC_inj : Function.Injective (PowerSeries.C : R →+* PowerSeries R) :=
    fun a b h => by simpa using congrArg (PowerSeries.coeff 0) h
  have hcharPS : CharP (PowerSeries R) p :=
    ⟨fun k => by
      rw [← map_natCast (PowerSeries.C : R →+* PowerSeries R),
        map_eq_zero_iff PowerSeries.C hC_inj, CharP.cast_eq_zero_iff R p]⟩
  let S : PowerSeries R :=
    ∑ i ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i
  let r : PowerSeries R := f - S
  have hS_coeff : ∀ k : ℕ, k ≤ n → PowerSeries.coeff k S = PowerSeries.coeff k f := by
    intro k hk
    dsimp only [S]
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        PowerSeries.coeff k (PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i) =
          if i = k then PowerSeries.coeff k f else 0 := by
      intro i _
      rw [PowerSeries.coeff_C_mul_X_pow]
      by_cases h : k = i
      · subst h; simp
      · have h' : i ≠ k := fun heq => h heq.symm
        simp [h, h']
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Nat.lt_succ_of_le hk]
  have hr_zero : ∀ k : ℕ, k ≤ n → PowerSeries.coeff k r = 0 := by
    intro k hk
    simp only [r, map_sub, hS_coeff k hk, sub_self]
  have hr_pow_zero : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k ≤ n → PowerSeries.coeff k (r ^ m) = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro k hk
      by_cases hm0 : m = 0
      · subst hm0; simpa using hr_zero k hk
      · rw [pow_succ, PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        intro ij hij
        have hj_le : ij.2 ≤ k := by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
        rw [hr_zero ij.2 (hj_le.trans hk), mul_zero]
  have hfp : f ^ p = S ^ p + r ^ p := by
    have hsplit : f = S + r := by simp [r]
    rw [hsplit, add_pow_char]
  rw [hfp, map_add, hr_pow_zero p hp.out.one_le n le_rfl, add_zero]
  -- Expand `S ^ p` by Frobenius additivity over `Finset.range (n + 1)`
  have hsum_pow : ∀ (s : Finset ℕ) (g : ℕ → PowerSeries R),
      (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [zero_pow hp.out.ne_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
  have hSp : S ^ p =
      ∑ i ∈ Finset.range (n + 1),
        PowerSeries.C ((PowerSeries.coeff i f) ^ p) * PowerSeries.X ^ (i * p) := by
    dsimp only [S]
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hSp, map_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff n (PowerSeries.C ((PowerSeries.coeff i f) ^ p) * PowerSeries.X ^ (i * p)) =
        if i * p = n then (PowerSeries.coeff i f) ^ p else 0 := by
    intro i _
    rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases h : n = i * p
    · subst h; simp
    · have h' : i * p ≠ n := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hdvd
  · have hmem : n / p ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n p))
    rw [← Finset.add_sum_erase _ _ hmem]
    have hhit : n / p * p = n := Nat.div_mul_cancel hdvd
    simp only [hhit, ↓reduceIte]
    have hrest : ∑ i ∈ (Finset.range (n + 1)).erase (n / p),
        (if i * p = n then (PowerSeries.coeff i f) ^ p else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ n / p := (Finset.mem_erase.mp hi).1
      have hmul_ne : i * p ≠ n := by
        intro heq
        apply hne
        rw [← heq, Nat.mul_div_cancel i hp.out.pos]
      simp [hmul_ne]
    rw [hrest, add_zero]
  · apply Finset.sum_eq_zero
    intro i _
    have hmul_ne : i * p ≠ n := fun heq => hdvd ⟨i, by linarith⟩
    simp [hmul_ne]

/-- **Master Frobenius Identity for Hasse–Schmidt Derivations (Characteristic `p`):**
For every prime `p`, every `[CharP R p]` ring `R`, every `D : HasseSchmidtDeriv R`, and every
`n : ℕ` and `a : R`:
$$\partial^{[n]}(a^p) = \begin{cases} (\partial^{[n/p]}(a))^p & \text{if } p \mid n, \\ 0 & \text{if } p \nmid n. \end{cases}$$ -/
theorem hs_deriv_pow_prime_iff {R : Type*} [CommRing R]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (D : HasseSchmidtDeriv R) (n : ℕ) (a : R) :
    D.d n (a ^ p) = if p ∣ n then (D.d (n / p) a) ^ p else 0 := by
  have h1 : D.d n (a ^ p) = PowerSeries.coeff n (hsToPowerSeries D (a ^ p)) := by
    simp [hsToPowerSeries, PowerSeries.coeff_mk]
  rw [h1, map_pow, powerSeries_coeff_pow_prime p (hsToPowerSeries D a) n]
  simp only [hsToPowerSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]

/-- **$p^k$-Power Kernel Theorem:** If $p^k \nmid n$, then $\partial^{[n]}(a^{p^k}) = 0$. -/
theorem hs_deriv_pow_prime_pow_zero {R : Type*} [CommRing R]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (D : HasseSchmidtDeriv R) :
    ∀ (k n : ℕ) (a : R), ¬ (p ^ k ∣ n) → D.d n (a ^ (p ^ k)) = 0
  | 0, n, _, hndvd => absurd (one_dvd n) hndvd
  | k + 1, n, a, hndvd => by
    have hpow : a ^ (p ^ (k + 1)) = (a ^ (p ^ k)) ^ p := by rw [pow_succ, pow_mul]
    rw [hpow, hs_deriv_pow_prime_iff p D n (a ^ (p ^ k))]
    split_ifs with hpn
    · have hndvd' : ¬ (p ^ k ∣ n / p) := by
        intro hd
        apply hndvd
        obtain ⟨q, hq⟩ := hd
        refine ⟨q, ?_⟩
        calc n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
          _ = p * (p ^ k * q) := by rw [hq]
          _ = p ^ (k + 1) * q := by rw [pow_succ']; ring
      rw [hs_deriv_pow_prime_pow_zero p D k (n / p) a hndvd', zero_pow hp.out.ne_zero]
    · rfl

/-- **$p^k$-Power Frobenius Scaling Theorem:**
$\partial^{[p^k m]}(a^{p^k}) = (\partial^{[m]}(a))^{p^k}$ for all `k, m : ℕ`. -/
theorem hs_deriv_pow_prime_pow_eq {R : Type*} [CommRing R]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (D : HasseSchmidtDeriv R) :
    ∀ (k m : ℕ) (a : R), D.d (p ^ k * m) (a ^ (p ^ k)) = (D.d m a) ^ (p ^ k)
  | 0, m, a => by simp
  | k + 1, m, a => by
    have hpow : a ^ (p ^ (k + 1)) = (a ^ (p ^ k)) ^ p := by rw [pow_succ, pow_mul]
    have hidx : p ^ (k + 1) * m = (p ^ k * m) * p := by rw [pow_succ]; ring
    rw [hpow, hidx, hs_deriv_pow_prime_iff p D ((p ^ k * m) * p) (a ^ (p ^ k))]
    have hdvd : p ∣ (p ^ k * m) * p := dvd_mul_left p _
    simp only [hdvd, ↓reduceIte, Nat.mul_div_cancel _ hp.out.pos]
    rw [hs_deriv_pow_prime_pow_eq p D k m a, ← pow_mul, ← pow_succ]

/-- **Standard-Order No-Go Theorem on $p^\infty$-Divisible / Ultrapower Defect Towers:**
If an element `x : R` admits $p^k$-th roots for every standard `k : ℕ`
(as holds for EVERY element of the coarsened residue tower $\bigcap_{k \ge 1} F^{p^k}$
containing Wave 3's ferocious defect-disappearance triple $(a_1^*, a_2^*, a_3^*)$ in the
nonstandard ultrapower $N = \mathbb{F}_p((t))_{\mathcal{U}}$!), then EVERY standard-order
Hasse–Schmidt derivation $\partial^{[n]}$ (`n ≥ 1`) vanishes identically on `x`:
$$\forall n \ge 1, \quad \partial^{[n]}(x) = 0.$$
Therefore, separating $(a_1^*, a_2^*, a_3^*)$ via Hasse–Schmidt derivations strictly requires
**nonstandard/internal** orders $n^* \in {}^*\mathbb{N}$ (matching the finite-level separation
`wave3_defect_triple_hs_separation` below). -/
theorem hs_deriv_vanishes_on_pInf_tower {R : Type*} [CommRing R]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (D : HasseSchmidtDeriv R) {x : R}
    (hpInf : ∀ k : ℕ, ∃ r : R, r ^ (p ^ k) = x) :
    ∀ n : ℕ, 1 ≤ n → D.d n x = 0 := by
  intro n hn
  obtain ⟨r, hr⟩ := hpInf n
  rw [← hr]
  have hlt : n < p ^ n := by
    have h2 : 2 ≤ p := hp.out.two_le
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ p ^ n := Nat.pow_le_pow_left h2 n
  have hndvd : ¬ (p ^ n ∣ n) := Nat.not_dvd_of_pos_of_lt hn hlt
  exact hs_deriv_pow_prime_pow_zero p D n n r hndvd

/-! ### Explicit Non-Vacuous Hasse–Schmidt Derivation on `LaurentSeries R` ($\mathbb{F}_p((t))$) -/

private theorem laurentSeries_coeff_mul_eq_sum_Icc {R : Type*} [CommRing R]
    (f g : LaurentSeries R) (m A B : ℤ)
    (hA : ∀ i : ℤ, i < A → f.coeff i = 0)
    (hB : ∀ j : ℤ, j < B → g.coeff j = 0) :
    (f * g).coeff m = ∑ i ∈ Finset.Icc A (m - B), f.coeff i * g.coeff (m - i) := by
  classical
  rw [HahnSeries.coeff_mul]
  let T : Finset ℤ :=
    (Finset.Icc A (m - B)).filter (fun i => f.coeff i ≠ 0 ∧ g.coeff (m - i) ≠ 0)
  have hT_eq :
      ∑ i ∈ Finset.Icc A (m - B), f.coeff i * g.coeff (m - i) =
        ∑ i ∈ T, f.coeff i * g.coeff (m - i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    simp only [T, Finset.mem_filter, hi, true_and, not_and_or, not_not] at hnot
    rcases hnot with hf0 | hg0
    · rw [hf0, zero_mul]
    · rw [hg0, mul_zero]
  rw [hT_eq]
  refine Finset.sum_bij' (fun ij _ => ij.1) (fun i _ => (i, m - i)) ?_ ?_ ?_ ?_ ?_
  · intro ij hij
    have hmem := Finset.mem_antidiagonal.mp hij
    have hfi : f.coeff ij.1 ≠ 0 := hmem.1
    have hgj : g.coeff ij.2 ≠ 0 := hmem.2.1
    have hsum : ij.1 + ij.2 = m := hmem.2.2
    have hj_eq : ij.2 = m - ij.1 := by omega
    have hiA : A ≤ ij.1 := by
      by_contra hlt
      exact hfi (hA ij.1 (not_le.mp hlt))
    have hjB : B ≤ ij.2 := by
      by_contra hlt
      exact hgj (hB ij.2 (not_le.mp hlt))
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hiA, by omega⟩, hfi, ?_⟩
    rwa [← hj_eq]
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact Finset.mem_antidiagonal.mpr ⟨hi'.2.1, hi'.2.2, by omega⟩
  · intro ij hij
    have hsum : ij.1 + ij.2 = m := (Finset.mem_antidiagonal.mp hij).2.2
    exact Prod.ext rfl (by omega)
  · intro i _; rfl
  · intro ij hij
    have hsum : ij.1 + ij.2 = m := (Finset.mem_antidiagonal.mp hij).2.2
    congr 1; congr 1; omega

/-- **Explicit Non-Vacuous Hasse–Schmidt Iterative Derivation on Formal Laurent Series `R⸨X⸩`:**
Constructed directly from Mathlib's `LaurentSeries.hasseDeriv` and proven to satisfy the
full divided-power Leibniz rule (via the Chu–Vandermonde identity `Ring.add_choose_eq`) and
iterativity law (`LaurentSeries.hasseDeriv_comp`) over ANY commutative ring `R` (in particular
over `ZMod p`, giving $\mathbb{F}_p((t))$!). -/
noncomputable def laurentHS (R : Type*) [CommRing R] : HasseSchmidtDeriv (LaurentSeries R) where
  d n := (LaurentSeries.hasseDeriv R n).toAddMonoidHom
  d_zero a := by simp [LaurentSeries.hasseDeriv_zero]
  iterative m n a := by
    change LaurentSeries.hasseDeriv R m (LaurentSeries.hasseDeriv R n a) =
      ((m + n).choose m : LaurentSeries R) * LaurentSeries.hasseDeriv R (m + n) a
    rw [LaurentSeries.hasseDeriv_comp, nsmul_eq_mul]
  leibniz n a b := by
    change LaurentSeries.hasseDeriv R n (a * b) =
      ∑ r ∈ Finset.range (n + 1), LaurentSeries.hasseDeriv R r a * LaurentSeries.hasseDeriv R (n - r) b
    ext k
    rw [LaurentSeries.hasseDeriv_coeff]
    have hA : ∀ i : ℤ, i < a.order → a.coeff i = 0 :=
      fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi
    have hB : ∀ j : ℤ, j < b.order → b.coeff j = 0 :=
      fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj
    rw [laurentSeries_coeff_mul_eq_sum_Icc a b (k + n) a.order b.order hA hB, Finset.smul_sum]
    have hterm : ∀ i ∈ Finset.Icc a.order (k + n - b.order),
        Ring.choose (k + (n : ℤ)) n • (a.coeff i * b.coeff (k + (n : ℤ) - i)) =
          ∑ r ∈ Finset.range (n + 1),
            (Ring.choose i r • a.coeff i) * (Ring.choose (k + (n : ℤ) - i) (n - r) • b.coeff (k + (n : ℤ) - i)) := by
      intro i _
      have hsplit : k + (n : ℤ) = i + (k + (n : ℤ) - i) := by ring
      nth_rw 1 [hsplit]
      rw [Ring.add_choose_eq n (Commute.all i (k + (n : ℤ) - i)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (smul_mul_smul_comm _ _ _ _).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    -- Re-express RHS `(∑ r, hasseDeriv r a * hasseDeriv (n - r) b).coeff k`
    have hsum_coeff : ∀ (s : Finset ℕ) (F : ℕ → LaurentSeries R),
        (∑ r ∈ s, F r).coeff k = ∑ r ∈ s, (F r).coeff k := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [Finset.sum_insert hx, ih]
    rw [hsum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hAr : ∀ i : ℤ, i < a.order - (r : ℤ) → (LaurentSeries.hasseDeriv R r a).coeff i = 0 := by
      intro i hi
      rw [LaurentSeries.hasseDeriv_coeff, hA (i + r) (by omega), smul_zero]
    have hBr : ∀ j : ℤ, j < b.order - ((n - r : ℕ) : ℤ) →
        (LaurentSeries.hasseDeriv R (n - r) b).coeff j = 0 := by
      intro j hj
      rw [LaurentSeries.hasseDeriv_coeff, hB (j + (n - r : ℕ)) (by omega), smul_zero]
    rw [laurentSeries_coeff_mul_eq_sum_Icc _ _ k (a.order - (r : ℤ)) (b.order - ((n - r : ℕ) : ℤ)) hAr hBr]
    have hr_cast : (r : ℤ) + ((n - r : ℕ) : ℤ) = (n : ℤ) := by omega
    refine Finset.sum_bij' (fun i _ => i - (r : ℤ)) (fun i' _ => i' + (r : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i' hi'
      rw [Finset.mem_Icc] at hi' ⊢; omega
    · intro i _; omega
    · intro i' _; omega
    · intro i _
      simp only [LaurentSeries.hasseDeriv_coeff]
      have h1 : i - (r : ℤ) + (r : ℤ) = i := by omega
      have h2 : k - (i - (r : ℤ)) + ((n - r : ℕ) : ℤ) = k + (n : ℤ) - i := by omega
      rw [h1, h2]

/-- Normalization of `laurentHS R` on the uniformizer `t = HahnSeries.single 1 1`: $\partial^{[1]}(t) = 1$. -/
theorem laurentHS_d1_t (R : Type*) [CommRing R] :
    (laurentHS R).d 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
  change LaurentSeries.hasseDeriv R 1 (HahnSeries.single 1 (1 : R)) = 1
  rw [LaurentSeries.hasseDeriv_single, Nat.cast_one, sub_self, Ring.choose_one_right, one_smul]
  ext k
  simp [HahnSeries.coeff_one]

/-- Higher Hasse–Schmidt derivatives of the linear uniformizer `t = HahnSeries.single 1 1`
vanish for all orders `j ≥ 2`: $\partial^{[j]}(t) = 0$. -/
theorem laurentHS_dn_t_eq_zero (R : Type*) [CommRing R] (j : ℕ) (hj : 2 ≤ j) :
    (laurentHS R).d j (HahnSeries.single (1 : ℤ) (1 : R)) = 0 := by
  change LaurentSeries.hasseDeriv R j (HahnSeries.single 1 (1 : R)) = 0
  rw [LaurentSeries.hasseDeriv_single]
  have hchoose : Ring.choose (1 : ℤ) j = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show (1 : ℤ) = 0 + 1 by norm_num, show 2 + m = (m + 1) + 1 by omega,
      Ring.choose_succ_succ, Ring.choose_zero_pos ℤ (by omega),
      Ring.choose_zero_pos ℤ (by omega), add_zero]
  rw [hchoose, zero_smul, map_zero]

/-! ### Exact Finite-Level Separation of Wave 3's Ferocious Defect-Disappearance Triple $(a_{1,n}, a_{2,n}, a_{3,n})$ -/

/-- **Exact Finite-Level / Internal Hasse–Schmidt Separation of Wave 3's Ferocious Defect-Disappearance Triple:**
For ANY characteristic-`p` field `K`, ANY Hasse–Schmidt derivation `D` normalized by `D.d 1 t = 1`
(`t ≠ 0`), and ANY `1 ≤ m < n`, Wave 3's explicit triple (`laurent_decidability_update_v2.typ` L295):
- $a_{1,n} = (t^{-p} - t^{-1})^{p^n}$ (splitting branch),
- $a_{2,n} = t^{-p^{n+1}}$ ($w$-unramified branch),
- $a_{3,n} = t^{-p^{n+1}} + (t^{-1 - p^m})^{p^m}$ ($w$-ferocious defect-disappearance branch),
is STRICTLY separated by the minimal Hasse–Schmidt non-vanishing index
$\nu_{\mathrm{HS}}(x) := \min \{ k \ge 0 \mid \partial^{[p^k]}(x) \neq 0 \}$:
$$\nu_{\mathrm{HS}}(a_{3,n}) = m < \nu_{\mathrm{HS}}(a_{1,n}) = n < \nu_{\mathrm{HS}}(a_{2,n}) = n + 1,$$
with exact nonzero values:
- $\partial^{[p^n]}(a_{1,n}) = t^{-2 p^n} \neq 0$,
- $\partial^{[p^{n+1}]}(a_{2,n}) = -t^{-2 p^{n+1}} \neq 0$,
- $\partial^{[p^m]}(a_{3,n}) = -t^{-2 p^m - p^{2m}} \neq 0$. -/
theorem wave3_defect_triple_hs_separation {K : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (D : HasseSchmidtDeriv K) {t : K} (ht : t ≠ 0) (hdt : D.d 1 t = 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    let a₁ : K := (t⁻¹ ^ p - t⁻¹) ^ (p ^ n)
    let a₂ : K := t⁻¹ ^ (p ^ (n + 1))
    let a₃ : K := t⁻¹ ^ (p ^ (n + 1)) + (t⁻¹ * t⁻¹ ^ (p ^ m)) ^ (p ^ m)
    ((∀ j : ℕ, 0 < j → j < p ^ n → D.d j a₁ = 0) ∧
      D.d (p ^ n) a₁ = t⁻¹ ^ (2 * p ^ n) ∧ D.d (p ^ n) a₁ ≠ 0) ∧
    ((∀ j : ℕ, 0 < j → j < p ^ (n + 1) → D.d j a₂ = 0) ∧
      D.d (p ^ (n + 1)) a₂ = -(t⁻¹ ^ (2 * p ^ (n + 1))) ∧ D.d (p ^ (n + 1)) a₂ ≠ 0) ∧
    ((∀ j : ℕ, 0 < j → j < p ^ m → D.d j a₃ = 0) ∧
      D.d (p ^ m) a₃ = -(t⁻¹ ^ (2 * p ^ m + p ^ (2 * m))) ∧ D.d (p ^ m) a₃ ≠ 0) := by
  have htinv_ne : t⁻¹ ≠ 0 := inv_ne_zero ht
  have hd_tinv : D.d 1 t⁻¹ = -(t⁻¹ ^ 2) := by
    rw [hs_deriv_one_inv D ht, hdt, mul_one]
  have hneg_pow : ∀ (x : K) (k : ℕ), (-x) ^ (p ^ k) = -(x ^ (p ^ k)) := by
    intro x k
    apply eq_neg_of_add_eq_zero_left
    rw [← add_pow_char_pow, neg_add_cancel, zero_pow (pow_ne_zero k hp.out.ne_zero)]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- `a₁`: vanishes for `0 < j < p^n`
    intro j hjpos hjlt
    exact hs_deriv_pow_prime_pow_zero p D n j _ (Nat.not_dvd_of_pos_of_lt hjpos hjlt)
  · -- `a₁`: `D.d (p^n) a₁ = t⁻¹ ^ (2 * p^n)`
    have hpow := hs_deriv_pow_prime_pow_eq p D n 1 (t⁻¹ ^ p - t⁻¹)
    rw [mul_one] at hpow
    rw [hpow, hs_deriv_one_as_eq p D t⁻¹, hd_tinv, neg_neg, ← pow_mul]
  · -- `a₁`: nonzero
    have hpow := hs_deriv_pow_prime_pow_eq p D n 1 (t⁻¹ ^ p - t⁻¹)
    rw [mul_one] at hpow
    rw [hpow, hs_deriv_one_as_eq p D t⁻¹, hd_tinv, neg_neg]
    exact pow_ne_zero _ (pow_ne_zero _ htinv_ne)
  · -- `a₂`: vanishes for `0 < j < p^(n+1)`
    intro j hjpos hjlt
    exact hs_deriv_pow_prime_pow_zero p D (n + 1) j _ (Nat.not_dvd_of_pos_of_lt hjpos hjlt)
  · -- `a₂`: `D.d (p^(n+1)) a₂ = -(t⁻¹ ^ (2 * p^(n+1)))`
    have hpow := hs_deriv_pow_prime_pow_eq p D (n + 1) 1 t⁻¹
    rw [mul_one] at hpow
    rw [hpow, hd_tinv, hneg_pow, ← pow_mul]
  · -- `a₂`: nonzero
    have hpow := hs_deriv_pow_prime_pow_eq p D (n + 1) 1 t⁻¹
    rw [mul_one] at hpow
    rw [hpow, hd_tinv, hneg_pow]
    exact neg_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ htinv_ne))
  · -- `a₃`: vanishes for `0 < j < p^m`
    intro j hjpos hjlt
    rw [map_add]
    have hlt2 : j < p ^ (n + 1) :=
      hjlt.trans (Nat.pow_lt_pow_right hp.out.one_lt (by omega))
    rw [hs_deriv_pow_prime_pow_zero p D (n + 1) j _ (Nat.not_dvd_of_pos_of_lt hjpos hlt2),
      hs_deriv_pow_prime_pow_zero p D m j _ (Nat.not_dvd_of_pos_of_lt hjpos hjlt), add_zero]
  · -- `a₃`: `D.d (p^m) a₃ = -(t⁻¹ ^ (2 * p^m + p^(2*m)))`
    rw [map_add]
    have hpm_pos : 0 < p ^ m := pow_pos hp.out.pos m
    have hpm_lt : p ^ m < p ^ (n + 1) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    rw [hs_deriv_pow_prime_pow_zero p D (n + 1) (p ^ m) _ (Nat.not_dvd_of_pos_of_lt hpm_pos hpm_lt),
      zero_add]
    have hpow := hs_deriv_pow_prime_pow_eq p D m 1 (t⁻¹ * t⁻¹ ^ (p ^ m))
    rw [mul_one] at hpow
    rw [hpow]
    have hd_pm : D.d 1 (t⁻¹ ^ (p ^ m)) = 0 := by
      have h1lt : 1 < p ^ m := by
        calc 1 < p := hp.out.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm
      exact hs_deriv_pow_prime_pow_zero p D m 1 t⁻¹ (Nat.not_dvd_of_pos_of_lt Nat.one_pos h1lt)
    rw [hs_deriv_one_mul, hd_pm, mul_zero, zero_add, hd_tinv, neg_mul, hneg_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; congr 1
    rw [← pow_add, show m + m = 2 * m by omega]
  · -- `a₃`: nonzero
    rw [map_add]
    have hpm_pos : 0 < p ^ m := pow_pos hp.out.pos m
    have hpm_lt : p ^ m < p ^ (n + 1) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    rw [hs_deriv_pow_prime_pow_zero p D (n + 1) (p ^ m) _ (Nat.not_dvd_of_pos_of_lt hpm_pos hpm_lt),
      zero_add]
    have hpow := hs_deriv_pow_prime_pow_eq p D m 1 (t⁻¹ * t⁻¹ ^ (p ^ m))
    rw [mul_one] at hpow
    rw [hpow]
    have hd_pm : D.d 1 (t⁻¹ ^ (p ^ m)) = 0 := by
      have h1lt : 1 < p ^ m := by
        calc 1 < p := hp.out.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm
      exact hs_deriv_pow_prime_pow_zero p D m 1 t⁻¹ (Nat.not_dvd_of_pos_of_lt Nat.one_pos h1lt)
    rw [hs_deriv_one_mul, hd_pm, mul_zero, zero_add, hd_tinv, neg_mul, hneg_pow]
    exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ htinv_ne) (pow_ne_zero _ htinv_ne)))

/-- **Concrete Non-Vacuous Instantiation on `LaurentSeries (ZMod p)` ($\mathbb{F}_p((t))$):**
Demonstrates that `wave3_defect_triple_hs_separation` is instantiated concretely by `laurentHS (ZMod p)`
on the actual formal Laurent series field $\mathbb{F}_p((t))$ with uniformizer `t = HahnSeries.single 1 1`. -/
theorem wave3_defect_triple_laurentSeries_separation
    (p : ℕ) [hp : Fact p.Prime] {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    let t : LaurentSeries (ZMod p) := HahnSeries.single 1 1
    let a₁ : LaurentSeries (ZMod p) := (t⁻¹ ^ p - t⁻¹) ^ (p ^ n)
    let a₂ : LaurentSeries (ZMod p) := t⁻¹ ^ (p ^ (n + 1))
    let a₃ : LaurentSeries (ZMod p) := t⁻¹ ^ (p ^ (n + 1)) + (t⁻¹ * t⁻¹ ^ (p ^ m)) ^ (p ^ m)
    ((∀ j : ℕ, 0 < j → j < p ^ n → (laurentHS (ZMod p)).d j a₁ = 0) ∧
      (laurentHS (ZMod p)).d (p ^ n) a₁ = t⁻¹ ^ (2 * p ^ n) ∧
      (laurentHS (ZMod p)).d (p ^ n) a₁ ≠ 0) ∧
    ((∀ j : ℕ, 0 < j → j < p ^ (n + 1) → (laurentHS (ZMod p)).d j a₂ = 0) ∧
      (laurentHS (ZMod p)).d (p ^ (n + 1)) a₂ = -(t⁻¹ ^ (2 * p ^ (n + 1))) ∧
      (laurentHS (ZMod p)).d (p ^ (n + 1)) a₂ ≠ 0) ∧
    ((∀ j : ℕ, 0 < j → j < p ^ m → (laurentHS (ZMod p)).d j a₃ = 0) ∧
      (laurentHS (ZMod p)).d (p ^ m) a₃ = -(t⁻¹ ^ (2 * p ^ m + p ^ (2 * m))) ∧
      (laurentHS (ZMod p)).d (p ^ m) a₃ ≠ 0) := by
  have hC_inj : Function.Injective (HahnSeries.C : ZMod p →+* LaurentSeries (ZMod p)) :=
    fun a b h => by simpa using congrArg (fun f : LaurentSeries (ZMod p) => f.coeff 0) h
  have hchar : CharP (LaurentSeries (ZMod p)) p :=
    ⟨fun k => by
      rw [← map_natCast (HahnSeries.C : ZMod p →+* LaurentSeries (ZMod p)),
        map_eq_zero_iff HahnSeries.C hC_inj, CharP.cast_eq_zero_iff (ZMod p) p]⟩
  have ht_ne : (HahnSeries.single (1 : ℤ) (1 : ZMod p) : LaurentSeries (ZMod p)) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : LaurentSeries (ZMod p) => f.coeff 1) h0
    simp at h1
  exact wave3_defect_triple_hs_separation p (laurentHS (ZMod p)) ht_ne (laurentHS_d1_t (ZMod p)) hm hmn

/-! ### Higher Residue Hasse–Schmidt Recurrence & Exponential Blowup (`dreamer-bee` `#37`) -/

/-- **Higher Residue Hasse–Schmidt Recurrence (Char `p`):**
For ANY degree-`p` linearized equation $\theta^p + a_1 \theta = c$ where $a_1 \neq 0$ is
$\partial^{[n]}$-constant for all $n \ge 1$ (e.g., an infinitesimal scalar $a_1 \in \mathfrak{m}_w \setminus \{0\}$
from the coarse valuation ring):
- Base ($k = 0$): $\partial^{[1]}(\theta) = a_1^{-1}\,\partial^{[1]}(c)$,
- Step ($\forall k \ge 0$): $\partial^{[p^{k+1}]}(\theta) = a_1^{-1}\bigl(\partial^{[p^{k+1}]}(c) - (\partial^{[p^k]}(\theta))^p\bigr)$.
Setting $c \in \ker(\partial^{[\ge 1]})$ gives $\partial^{[p^k]}(\theta) = 0$ identically (showing
Hasse–Schmidt blowup is NOT necessary for defect). -/
theorem ferocious_hs_higher_recurrence {K : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (D : HasseSchmidtDeriv K) {a₁ c θ : K} (ha₁ : a₁ ≠ 0)
    (hconst : ∀ n : ℕ, 1 ≤ n → D.d n a₁ = 0)
    (hrel : θ ^ p + a₁ * θ = c) :
    D.d 1 θ = a₁⁻¹ * D.d 1 c ∧
    ∀ k : ℕ, D.d (p ^ (k + 1)) θ = a₁⁻¹ * (D.d (p ^ (k + 1)) c - (D.d (p ^ k) θ) ^ p) := by
  have hmul_const : ∀ n : ℕ, D.d n (a₁ * θ) = a₁ * D.d n θ := by
    intro n
    rw [D.leibniz]
    have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    rw [← Finset.add_sum_erase _ _ h0mem, D.d_zero, Nat.sub_zero]
    have hrest : ∑ k ∈ (Finset.range (n + 1)).erase 0, D.d k a₁ * D.d (n - k) θ = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hconst k (Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1), zero_mul]
    rw [hrest, add_zero]
  constructor
  · have h1 := congrArg (D.d 1) hrel
    rw [map_add, hs_deriv_one_pow_prime p D θ, zero_add, hmul_const 1] at h1
    calc D.d 1 θ = a₁⁻¹ * (a₁ * D.d 1 θ) := by rw [← mul_assoc, inv_mul_cancel₀ ha₁, one_mul]
      _ = a₁⁻¹ * D.d 1 c := by rw [h1]
  · intro k
    have hk := congrArg (D.d (p ^ (k + 1))) hrel
    rw [map_add, hmul_const (p ^ (k + 1)), hs_deriv_pow_prime_iff p D (p ^ (k + 1)) θ] at hk
    have hdvd : p ∣ p ^ (k + 1) := by rw [pow_succ]; exact dvd_mul_left p _
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ]; exact Nat.mul_div_cancel _ hp.out.pos
    simp only [hdvd, ↓reduceIte, hdiv] at hk
    have hsol : a₁ * D.d (p ^ (k + 1)) θ = D.d (p ^ (k + 1)) c - (D.d (p ^ k) θ) ^ p :=
      eq_sub_of_add_eq' hk
    calc D.d (p ^ (k + 1)) θ = a₁⁻¹ * (a₁ * D.d (p ^ (k + 1)) θ) := by
          rw [← mul_assoc, inv_mul_cancel₀ ha₁, one_mul]
      _ = a₁⁻¹ * (D.d (p ^ (k + 1)) c - (D.d (p ^ k) θ) ^ p) := by rw [hsol]

/-- **Purely Ramified Exponential Blowup Obstruction (`dreamer-bee` `#37`):**
For $\theta^p + a_1 \theta = t^{p^2}$ with $0 < w(a_1) < 1$ ($a_1 \in \mathfrak{m}_w \setminus \{0\}$
$\partial$-constant) and $\partial^{[1]}(t) = 1$, $\partial^{[j]}(t) = 0$ ($j \ge 2$):
even though this equation is defectless ($e = p, f = 1$, no inseparable residue jump when
$t \in \mathcal{O}_w^\times$), the higher Hasse–Schmidt derivatives vanish for $k = 0, 1$ and then
**blow up super-exponentially** for all $j \ge 0$:
$$\partial^{[1]}(\theta) = \partial^{[p]}(\theta) = 0, \quad
  \partial^{[p^2]}(\theta) = a_1^{-1}, \quad
  w\bigl(\partial^{[p^{2+j+1}]}(\theta)\bigr) = w(a_1^{-1}) \cdot w\bigl(\partial^{[p^{2+j}]}(\theta)\bigr)^p > 1.$$
Hence Hasse–Schmidt blowup is NOT sufficient for an inseparable residue jump ($f = p$). -/
theorem purely_ramified_hs_exponential_blowup {K : Type*} [Field K]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (D : HasseSchmidtDeriv K) {a₁ t θ : K}
    (ha₁ : a₁ ≠ 0) (hwa₁ : w a₁ < 1)
    (hconst : ∀ n : ℕ, 1 ≤ n → D.d n a₁ = 0)
    (hdt1 : D.d 1 t = 1) (hdt_hi : ∀ j : ℕ, 2 ≤ j → D.d j t = 0)
    (hrel : θ ^ p + a₁ * θ = t ^ (p ^ 2)) :
    D.d 1 θ = 0 ∧ D.d p θ = 0 ∧ D.d (p ^ 2) θ = a₁⁻¹ ∧
    (∀ j : ℕ, 1 < w (D.d (p ^ (2 + j)) θ) ∧
      w (D.d (p ^ (2 + (j + 1))) θ) = w a₁⁻¹ * (w (D.d (p ^ (2 + j)) θ)) ^ p) := by
  obtain ⟨hbase, hstep⟩ := ferocious_hs_higher_recurrence p D ha₁ hconst hrel
  have hc1 : D.d 1 (t ^ (p ^ 2)) = 0 := by
    have h1lt : 1 < p ^ 2 := by
      calc 1 < p := hp.out.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ < p ^ 2 := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    exact hs_deriv_pow_prime_pow_zero p D 2 1 t (Nat.not_dvd_of_pos_of_lt Nat.one_pos h1lt)
  have hcp : D.d p (t ^ (p ^ 2)) = 0 := by
    have hplt : p < p ^ 2 := by
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ 2 := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    exact hs_deriv_pow_prime_pow_zero p D 2 p t (Nat.not_dvd_of_pos_of_lt hp.out.pos hplt)
  have hcp2 : D.d (p ^ 2) (t ^ (p ^ 2)) = 1 := by
    have hpow := hs_deriv_pow_prime_pow_eq p D 2 1 t
    rw [mul_one] at hpow
    rw [hpow, hdt1, one_pow]
  have hcp_hi : ∀ j : ℕ, D.d (p ^ (2 + (j + 1))) (t ^ (p ^ 2)) = 0 := by
    intro j
    rw [pow_add, hs_deriv_pow_prime_pow_eq p D 2 (p ^ (j + 1)) t]
    have hge2 : 2 ≤ p ^ (j + 1) := by
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
    rw [hdt_hi (p ^ (j + 1)) hge2, zero_pow (pow_ne_zero 2 hp.out.ne_zero)]
  have hd0 : D.d 1 θ = 0 := by rw [hbase, hc1, mul_zero]
  have hd1 : D.d p θ = 0 := by
    have h := hstep 0
    rw [zero_add, pow_one, pow_zero] at h
    rw [h, hcp, hd0, zero_pow hp.out.ne_zero, sub_self, mul_zero]
  have hd2 : D.d (p ^ 2) θ = a₁⁻¹ := by
    have h := hstep 1
    simp only [pow_one] at h
    rw [h, hcp2, hd1, zero_pow hp.out.ne_zero, sub_zero, mul_one]
  have hwa₁_pos : 0 < w a₁ := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ha₁)
  have hwa₁_inv_gt1 : 1 < w a₁⁻¹ := by
    rw [Valuation.map_inv]
    exact one_lt_inv₀ hwa₁_pos |>.mpr hwa₁
  refine ⟨hd0, hd1, hd2, ?_⟩
  have hrec_val : ∀ j : ℕ,
      w (D.d (p ^ (2 + (j + 1))) θ) = w a₁⁻¹ * (w (D.d (p ^ (2 + j)) θ)) ^ p := by
    intro j
    have h := hstep (2 + j)
    rw [show 2 + j + 1 = 2 + (j + 1) by omega] at h
    rw [h, hcp_hi j, zero_sub, mul_neg, Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
  have hgt1 : ∀ j : ℕ, 1 < w (D.d (p ^ (2 + j)) θ) := by
    intro j
    induction j with
    | zero => simpa [hd2] using hwa₁_inv_gt1
    | succ j ih =>
      rw [hrec_val j]
      have hpow_ge1 : (1 : Γ) ≤ (w (D.d (p ^ (2 + j)) θ)) ^ p := one_le_pow₀ ih.le
      calc (1 : Γ) < w a₁⁻¹ := hwa₁_inv_gt1
        _ = w a₁⁻¹ * 1 := (mul_one _).symm
        _ ≤ w a₁⁻¹ * (w (D.d (p ^ (2 + j)) θ)) ^ p :=
          mul_le_mul_of_nonneg_left hpow_ge1 zero_le
  exact fun j => ⟨hgt1 j, hrec_val j⟩

/-! ### Kato's Logarithmic Refined Swan Conductor vs. Kuhlmann Defect (All Dimensions $d \ge 1$) -/

/-- **Kato's Logarithmic `rsw` Vanishes on Every Artin–Schreier Reduction Step (Any Rank, Any Dimension $d \ge 1$):**
Let `(F, w)` be ANY characteristic-`p` valued field and `D : HasseSchmidtDeriv F` ANY
logarithmically bounded derivation (`∀ z, w (D.d 1 z) ≤ w z`, e.g., $t \frac{d}{dt}$ on
$\mathbb{F}_p((t))$ or any logarithmic derivation on a multi-dimensional field).
If `1 < w a` and `a` admits ANY Artin–Schreier reduction step `w (a - (u^p - u)) < w a`
(which occurs at EVERY step of a Kuhlmann defect-creating Artin–Schreier chain!), then
Kato's logarithmic refined Swan conductor vanishes:
$$w\bigl(\partial^{[1]}(a)\bigr) < w(a).$$ -/
theorem kato_log_rsw_vanishes_of_as_reducible {F : Type*} [Field F]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation F Γ) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (D : HasseSchmidtDeriv F) (hlog : ∀ z : F, w (D.d 1 z) ≤ w z)
    {a : F} (hwa : 1 < w a)
    (hred : ∃ u : F, w (a - (u ^ p - u)) < w a) :
    w (D.d 1 a) < w a := by
  obtain ⟨u, hu⟩ := hred
  let r : F := a - (u ^ p - u)
  have har : a = (u ^ p - u) + r := by dsimp only [r]; ring
  have hwu_gt1 : 1 < w u := by
    by_contra hle
    push Not at hle
    have hwp : w (u ^ p) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one₀ zero_le hle
    have hw_as : w (u ^ p - u) ≤ 1 := (Valuation.map_sub w (u ^ p) u).trans (max_le hwp hle)
    have hwa_le : w a ≤ max (w (u ^ p - u)) (w r) := by
      rw [har]; exact Valuation.map_add w (u ^ p - u) r
    have hmax_lt : max (w (u ^ p - u)) (w r) < w a := max_lt (hw_as.trans_lt hwa) hu
    exact not_lt_of_ge hwa_le hmax_lt
  have hwu_lt_pow : w u < w (u ^ p) := by
    rw [Valuation.map_pow]
    have hpm1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    have hge : 1 < w u ^ (p - 1) := one_lt_pow₀ hwu_gt1 (by omega)
    have hmul : w u * 1 < w u * w u ^ (p - 1) :=
      mul_lt_mul_of_pos_left hge (lt_trans zero_lt_one hwu_gt1)
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_le] at hmul
    exact hmul
  have hw_as_eq : w (u ^ p - u) = w (u ^ p) := by
    have hsub : u ^ p - u = u ^ p + (-u) := sub_eq_add_neg _ _
    rw [hsub, Valuation.map_add_eq_of_lt_left]
    simpa [Valuation.map_neg] using hwu_lt_pow
  have hw_as_eq_a : w (u ^ p - u) = w a := by
    have hsub : u ^ p - u = a + (-r) := by dsimp only [r]; ring
    rw [hsub, Valuation.map_add_eq_of_lt_left]
    simpa [Valuation.map_neg] using hu
  have hwu_lt_a : w u < w a := by rw [← hw_as_eq_a, hw_as_eq]; exact hwu_lt_pow
  have hd_a : D.d 1 a = -D.d 1 u + D.d 1 r := by
    rw [har, map_add, hs_deriv_one_as_eq p D u]
  calc w (D.d 1 a) = w (-D.d 1 u + D.d 1 r) := by rw [hd_a]
    _ ≤ max (w (-D.d 1 u)) (w (D.d 1 r)) := Valuation.map_add w _ _
    _ = max (w (D.d 1 u)) (w (D.d 1 r)) := by rw [Valuation.map_neg]
    _ ≤ max (w u) (w r) := max_le_max (hlog u) (hlog r)
    _ < w a := max_lt hwu_lt_a hu

/-- **Kato's Logarithmic `rsw` Non-Vanishing Forces AS-Minimality & Exact Defectless Dichotomy ($d = 1$):**
Under the same completely general hypotheses (`(F, w)` char-`p` valued field of ANY dimension $d \ge 1$
and ANY rank, `D : HasseSchmidtDeriv F` with `∀ z, w (D.d 1 z) ≤ w z`, and `1 < w a`):
If Kato's logarithmic refined Swan conductor is NONZERO (`w (D.d 1 a) = w a`), then:
1. **`a` is strictly AS-minimal** ($\forall u \in F,\; w(a) \le w(a - (u^p - u))$), so NO Kuhlmann
   defect reduction chain can exist;
2. **`a ∉ ℘(F)`** ($\forall u \in F,\; u^p - u \neq a$), so $X^p - X - a$ is irreducible of degree $p$;
3. **Exact Defectless Dichotomy ($d = 1$):**
   - **Either $e = p$ (ramified, residue-preserving):** $w(a) \notin \Gamma_F^p$ ($\forall b \in F,\; w(b)^p \neq w(a)$),
   - **Or $f = p$ (ferocious / inseparable residue jump, directly matching Pod 1 `#33`):**
     $\exists b \in F^\times,\; w(b)^p = w(a)$ such that $c := a / b^p \in \mathcal{O}_w^\times$
     satisfies $\forall d \in \mathcal{O}_w,\; w(c - d^p) = 1$, i.e., $\bar c \notin k_w^p$. -/
theorem kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy {F : Type*} [Field F]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation F Γ) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (D : HasseSchmidtDeriv F) (hlog : ∀ z : F, w (D.d 1 z) ≤ w z)
    {a : F} (hwa : 1 < w a) (hrsw : w (D.d 1 a) = w a) :
    (∀ u : F, w a ≤ w (a - (u ^ p - u))) ∧
    (∀ u : F, u ^ p - u ≠ a) ∧
    ((∀ b : F, w b ^ p ≠ w a) ∨
      ∃ b : F, b ≠ 0 ∧ w b ^ p = w a ∧ w (a / b ^ p) = 1 ∧
        ∀ d : F, w d ≤ 1 → w (a / b ^ p - d ^ p) = 1) := by
  have hmin : ∀ u : F, w a ≤ w (a - (u ^ p - u)) := by
    intro u
    by_contra hlt
    push Not at hlt
    have hvan := kato_log_rsw_vanishes_of_as_reducible w p D hlog hwa ⟨u, hlt⟩
    rw [hrsw] at hvan
    exact lt_irrefl _ hvan
  have hnot_wp : ∀ u : F, u ^ p - u ≠ a := by
    intro u hu
    have hge := hmin u
    rw [hu, sub_self, Valuation.map_zero] at hge
    exact not_lt_of_ge hge (lt_trans zero_lt_one hwa)
  refine ⟨hmin, hnot_wp, ?_⟩
  by_cases hex : ∃ b : F, w b ^ p = w a
  · right
    obtain ⟨b, hb⟩ := hex
    have hwa_ne0 : w a ≠ 0 := ne_of_gt (lt_trans zero_lt_one hwa)
    have hb_ne0 : b ≠ 0 := by
      intro h0
      rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero] at hb
      exact hwa_ne0 hb.symm
    let c : F := a / b ^ p
    have hbp_ne0 : b ^ p ≠ 0 := pow_ne_zero p hb_ne0
    have hwc : w c = 1 := by
      dsimp only [c]
      rw [Valuation.map_div, Valuation.map_pow, hb, div_self hwa_ne0]
    have ha_eq : a = c * b ^ p := (div_mul_cancel₀ a hbp_ne0).symm
    have hd_a : D.d 1 a = D.d 1 c * b ^ p := by
      rw [ha_eq, hs_deriv_one_mul, hs_deriv_one_pow_prime p D b, mul_zero, zero_add]
    have hw_dc : w (D.d 1 c) = 1 := by
      have h1 : w (D.d 1 c) * w a = 1 * w a := by
        calc w (D.d 1 c) * w a = w (D.d 1 c) * w b ^ p := by rw [hb]
          _ = w (D.d 1 c * b ^ p) := by rw [Valuation.map_mul, Valuation.map_pow]
          _ = w (D.d 1 a) := by rw [← hd_a]
          _ = 1 * w a := by rw [hrsw, one_mul]
      exact mul_right_cancel₀ hwa_ne0 h1
    refine ⟨b, hb_ne0, hb, hwc, fun d hd => ?_⟩
    have hle1 : w (c - d ^ p) ≤ 1 := by
      have hdp : w (d ^ p) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one₀ zero_le hd
      exact (Valuation.map_sub w c (d ^ p)).trans (max_le hwc.le hdp)
    have hge1 : 1 ≤ w (c - d ^ p) := by
      have hd_sub : D.d 1 (c - d ^ p) = D.d 1 c := by
        rw [map_sub, hs_deriv_one_pow_prime p D d, sub_zero]
      calc (1 : Γ) = w (D.d 1 c) := hw_dc.symm
        _ = w (D.d 1 (c - d ^ p)) := by rw [hd_sub]
        _ ≤ w (c - d ^ p) := hlog (c - d ^ p)
    exact le_antisymm hle1 hge1
  · left
    push Not at hex
    exact hex

/-- **Kato's Refined Swan Conductor Leading-Pole Non-Vanishing:**
For `a = c * t⁻¹^m` with `c` a `D.d 1`-constant (`D.d 1 c = 0`, `c ≠ 0`), `t ≠ 0`, `D.d 1 t ≠ 0`,
and `p ∤ m`, we have $\partial^{[1]}(a) = -m\,c\,t^{-(m+1)}\,\partial^{[1]}(t) \neq 0$. -/
theorem kato_rsw_as_leading_pole_ne_zero {K : Type*} [Field K]
    (p : ℕ) [CharP K p] (D : HasseSchmidtDeriv K)
    {c t : K} (hc : c ≠ 0) (hdc : D.d 1 c = 0) (ht : t ≠ 0) (hdt : D.d 1 t ≠ 0)
    {m : ℕ} (hndvd : ¬ (p ∣ m)) :
    D.d 1 (c * t⁻¹ ^ m) ≠ 0 := by
  have hm_ne : (m : K) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff K p m).mp h0)
  have hd_tinv : D.d 1 t⁻¹ = -(t⁻¹ ^ 2) * D.d 1 t := hs_deriv_one_inv D ht
  rw [hs_deriv_one_mul, hdc, zero_mul, add_zero, hs_deriv_one_pow, hd_tinv]
  have htinv_ne : t⁻¹ ≠ 0 := inv_ne_zero ht
  have hne : c * ((m : K) * t⁻¹ ^ (m - 1) * (-(t⁻¹ ^ 2) * D.d 1 t)) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero (mul_ne_zero hm_ne (pow_ne_zero _ htinv_ne))
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ htinv_ne)) hdt))
  exact hne

/-- **Unramified Hasse–Schmidt Stability:**
If `P ∈ O_w[X]` has `D.d 1`-constant coefficients, `α ∈ O_w` satisfies `P(α) = 0`,
and `P'(α) ∈ O_w^\times` (i.e., `α` is $w$-unramified), then $\partial^{[1]}(\alpha) = 0 \in \mathcal{O}_w$. -/
theorem unramified_hs_deriv_preserves_valRing {K : Type*} [Field K]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (D : HasseSchmidtDeriv K)
    (P : Polynomial K) (hPconst : ∀ i : ℕ, D.d 1 (P.coeff i) = 0)
    {α : K} (hroot : P.eval α = 0) (hunram : w (P.derivative.eval α) = 1) :
    w (D.d 1 α) ≤ 1 := by
  have hd0 : D.d 1 (P.eval α) = 0 := by rw [hroot, map_zero]
  rw [hs_deriv_one_eval D P hPconst α] at hd0
  have hP'_ne : P.derivative.eval α ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hunram
    exact zero_ne_one hunram
  have hd_alpha : D.d 1 α = 0 := (mul_eq_zero.mp hd0).resolve_left hP'_ne
  rw [hd_alpha, Valuation.map_zero]
  exact zero_le_one

/-- **Ferocious Defect Hasse–Schmidt Coarse Blowup (First-Order Case of `#37`):**
For $\alpha^p + a_1 \alpha = c$ with $0 < w(a_1) < 1$ ($a_1$ a $\partial^{[1]}$-constant)
and $w(\partial^{[1]}(c)) = 1$, we have $w(\partial^{[1]}(\alpha)) = w(a_1)^{-1} > 1$:
first-order Hasse–Schmidt derivation escapes the coarse valuation ring $\mathcal{O}_w$. -/
theorem ferocious_hs_deriv_coarse_blowup {K : Type*} [Field K]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (p : ℕ) [CharP K p] (D : HasseSchmidtDeriv K)
    {a₁ c α : K} (hwa₁ : w a₁ < 1)
    (hda₁ : D.d 1 a₁ = 0) (hrel : α ^ p + a₁ * α = c)
    (hdc : w (D.d 1 c) = 1) :
    1 < w (D.d 1 α) := by
  have hd := congrArg (D.d 1) hrel
  rw [map_add, hs_deriv_one_pow_prime p D α, zero_add, hs_deriv_one_mul, hda₁, zero_mul, add_zero] at hd
  have hw_eq : w a₁ * w (D.d 1 α) = 1 := by
    rw [← Valuation.map_mul, hd, hdc]
  by_contra hle
  push Not at hle
  have hlt1 : w a₁ * w (D.d 1 α) < 1 := by
    calc w a₁ * w (D.d 1 α) ≤ w a₁ * 1 := mul_le_mul_of_nonneg_left hle zero_le
      _ = w a₁ := mul_one _
      _ < 1 := hwa₁
  rw [hw_eq] at hlt1
  exact lt_irrefl 1 hlt1

end HigherHasseSchmidtAndKatoDefect

end MVLean.Research.LaurentDecidability.W8Sigma3WildDefect
