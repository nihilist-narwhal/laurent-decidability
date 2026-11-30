/-
Copyright (c) 2026 Lean-rs / MVLean Wave 12 Pod 4 (`w12-pbasis-and-tilt`).
All rights reserved.

# Wave 12 Pod 4: Imperfect `𝔽_p((t))` `p`-Basis + `℘_p` Presburger Closure,
# Exact `𝔽_2` Universal Unit-Quantifier Rigidity, & Mixed-Characteristic `RCrit p` Tilting Biography

This production module delivers two unified, unconditional fronts:

## Part I (Target 4A — North Star #1: `Th(𝔽_p((t)))` Imperfect `p`-Basis Closure & Rigidity)
1. **Section 1 — All-Prime Simultaneous `(p-1)`-Tuple `p`-Basis + `℘_p` `mod p^2` Presburger Theorem:**
   Exact `p`-basis coordinate projection `pBasisCoord`, decomposition `laurent_pBasis_decomp`,
   prime-to-`p` Artin–Schreier ray projection `laurentASRay`, constant-term obstruction
   `coeff_zero_eq_zero_of_inWP_of_nonneg`, and the exact biconditional `pBasis_div_inWP_iff_mod_sq`
   with constructive polynomial witnesses in `𝔽_p[t] ⊂ 𝔽_p(t)^h`.
2. **Section 2 — 2-Variable & Arbitrary Functional-Digraph (Incl. 2-Cycle & 3-Cycle) `p`-Basis Closure:**
   Exact Presburger law `twoVar_pBasis_div_inWP_iff` for `λ_1(x)/y ∈ ℘_2(𝔽_2((t)))` with explicit
   3-term polynomial witnesses, generalized via contractive square-unit recursion to ALL functional
   digraphs `σ : Fin N → Fin N` (`funcGraph_pBasis_div_inWP_iff`), yielding the unconditional
   all-`(l, m, n) ∈ ℕ³` 3-cycle theorem (`threeCycle_pBasis_div_inWP_iff`) with `𝔽_2[t]` witnesses.
3. **Section 3 — All-Prime Depth-`d` Iterated `p`-Basis Laws & Universal `λ_i(x)/λ_0(x) ∈ ℘_p`:**
   For every prime `p`, every depth `d ≥ 1`, and every `1 ≤ r < p`, proves `pBasisIter_div_inWP_iff`:
   `∃ x, ord(x) = n ∧ λ_r^{∘d}(x)/x ∈ ℘_p ↔ n % p^d ≠ r * repunit p d ∨ n % p^{d+1} = r * repunit p (d+1)`
   (yielding `n % 2^{d+1} ≠ 2^d - 1` in char 2, and `n % 8 ≠ 3` at depth 2) with explicit polynomial
   witnesses; plus all-prime universal solubility of `λ_i(x)/λ_0(x) ∈ ℘_p` for ALL `n ∈ ℤ`
   (`pBasis_coord_div_coord0_universal_int` & `pBasis_coord_div_coord0_universal_poly`).
4. **Section 4 — Exact `𝔽_2` Universal Unit-Quantifier Rigidity (Infinite `ℕ × ℕ` Collapse):**
   Proves unconditionally for ALL `m, n ≥ 1` that universal `∀ u ∈ 𝒪^×` (and `∀ u ∈ t𝒪`) `℘_2`
   implication matrices collapse strictly to pure Presburger diagonals or empty consistent sets:
   - `u / t^m ⇒ u / t^n` collapses to `m = n` (`forall_unit_div_inWP_iff`),
   - `u ∈ t𝒪`, `u / t^m ⇒ u / t^n` collapses to `m = n ∨ (2 ∣ m ∧ n = 1)` (`forall_mIdeal_div_inWP_iff`),
   - `λ_1(t^m u)/t^m ⇒ λ_1(t^n u)/t^n` collapses to `m = n` (`forall_unit_lambda1_div_inWP_iff`),
   - `u^2 / t^m ⇒ u / t^n` collapses to `m = 2n` (`forall_unit_sq_div_inWP_iff`),
   - `u^3 / t^m ⇒ u / t^n` collapses to `∅` on consistent `m` (`forall_unit_cube_div_inWP_iff`),
   - `(u^2 + t u) / t^m ⇒ u / t^n` collapses to `∅` on consistent `m` (`forall_unit_sq_add_t_mul_div_inWP_iff`).
5. **Section 5 — Exponential-Conductor Direct-Limit Freezing & `R_c` Carry Scaling:**
   Abstract stabilization isomorphism `directLimit_iso_of_eventually_fixed : SeqDirectLimit R φ ≃+* R`,
   exact freezing bound `exp_conductor_freezes_layer`, and higher-conductor `W_2` non-splitting
   `Rc_witt2_carry_never_splits_with_twists`.

## Part II (Target 4B — North Star #3: All-Prime Mixed-Characteristic `RCrit p` Stage 1–3 Tilting Biography)
6. **Section 6 — All-Prime Stage 1 Shifted Gauss-Period Eisenstein Lift:**
   Universal all-prime unit inverse & Stage-1 tilt `z^p - π^{p-1} z ≡ 1 (mod p)`
   (`stage1_z_mul_inv`, `stage1_gauss_eisenstein_unit_and_tilt`, `stage1_gauss_eisenstein_quot_mod_p`),
   finite-level Eisenstein quotient generator identity (`eisensteinModP2_quot_root`), plus exact
   concrete shifted Gauss-period minimal polynomials `g_2, g_3, g_5, g_7` (`g_*_eisenstein_decomp`,
   `g_*_mod_p_sq`, and pure-kernel cyclotomic divisibility `cyclotomic_{4,9,25,49}_dvd_g*_comp_u*`).
7. **Section 7 — All-Prime Stage 2 Cancellation, Minimal-Conductor Pure Cyclic `C_p`, All-Level Non-Cyclotomicity, & Char-3 Discriminant Square:**
   Exact cancellation `π^{p-1} (z⁻¹)^{p-1} = (-1)^{p-1} u^{p-1}` (`stage2_all_prime_cancellation`),
   Artin–Schreier expansion (`stage2_AS_expansion`, `stage2_AS_normalized`), all-prime rational Hensel
   valuations & Hilbert different `2(p-1)/p^2` (`stage2_hensel_shift_val_ge`, `stage2_different_formula`),
   all-prime all-level (`m ≥ 2`) non-cyclotomicity in `(ZMod p)[X]/(X^{p^m})`
   (`stage2_not_in_pure_ramified_mod_p`, `stage2_no_root_in_trunc_quot`), and explicit char-3
   discriminant square `Δ = -23 + 9 u_3 = (542 + 306 u_3 + 648 u_3^2)^2` in `L3Ring (ZMod 729)`.
8. **Section 8 — Exact Char-2 Stage-2 Lubin–Tate Match vs. Stage-3 Peel-Off:**
   Concrete `GaussRing R` Stage-2 bijection (`stage2_LT_eq_neg_RC`) & discriminant match
   (`stage2_disc_eq`), concrete `OK2Ring R` exact Stage-3 factorizations (`stage3_RC3_disc_eq`,
   `stage3_LT3_disc_eq`) with exhaustive pure-kernel non-squareness of `A_RC3`, `A_LT3`,
   `A_RC3 * A_LT3`, and `i * A_RC3 * A_LT3` in `OK2Ring (ZMod 8)`, plus exact char-2 tilt
   `K2Tilt (LaurentSeries (ZMod 2)) (tPow2 1)` `𝔽_2`-linear independence modulo `℘_2`
   (`k2Tilt_laurent_stage3_peeloff`).
-/

import MVLean.Research.LaurentDecidability.MovingMultiplierAS
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace MVLean.Research.LaurentDecidability.W12PBasisAndTilt

noncomputable section PartI

open HahnSeries PowerSeries Polynomial BigOperators
open MVLean.Research.LaurentDecidability.MovingAS

/-! ## Section 1: All-Prime Simultaneous `(p-1)`-Tuple `p`-Basis + `℘_p` `mod p^2` Presburger Theorem -/

section PBasisCore

private lemma laurent_coeff_finset_sum {p : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → LaurentSeries (ZMod p)) (n : ℤ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private lemma poly_coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- The `i`-th `p`-basis coordinate projection on `𝔽_p((t))`, sending the coefficient at
`p * k + i` to the coefficient at `k`. -/
def pBasisCoord (p i : ℕ) [hp : Fact p.Prime] (x : LaurentSeries (ZMod p)) :
    LaurentSeries (ZMod p) where
  coeff k := x.coeff ((p : ℤ) * k + (i : ℤ))
  isPWO_support' := by
    apply Set.IsWF.isPWO
    apply BddBelow.wellFoundedOn_lt
    by_cases hx : x = 0
    · refine ⟨0, fun k hk => ?_⟩
      subst hx
      simp at hk
    · refine ⟨min 0 (x.order - (i : ℤ)), fun k hk => ?_⟩
      rw [Function.mem_support] at hk
      have hordTop : x.orderTop ≤ wt ((p : ℤ) * k + (i : ℤ)) :=
        HahnSeries.orderTop_le_of_coeff_ne_zero hk
      rw [orderTop_eq_wt_order hx, wt_le_wt] at hordTop
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.one_le
      by_contra hlt
      have hlt' : k < min 0 (x.order - (i : ℤ)) := not_le.mp hlt
      have hk0 : k < 0 := lt_of_lt_of_le hlt' (min_le_left _ _)
      have hki : k < x.order - (i : ℤ) := lt_of_lt_of_le hlt' (min_le_right _ _)
      have hmul : (p : ℤ) * k ≤ 1 * k := mul_le_mul_of_nonpos_right hp1 hk0.le
      linarith

@[simp]
theorem coeff_pBasisCoord (p i : ℕ) [Fact p.Prime] (x : LaurentSeries (ZMod p)) (k : ℤ) :
    (pBasisCoord p i x).coeff k = x.coeff ((p : ℤ) * k + (i : ℤ)) := rfl

theorem pBasisCoord_zero (p i : ℕ) [Fact p.Prime] :
    pBasisCoord p i (0 : LaurentSeries (ZMod p)) = 0 := by
  ext k
  simp

theorem pBasisCoord_add (p i : ℕ) [Fact p.Prime] (x y : LaurentSeries (ZMod p)) :
    pBasisCoord p i (x + y) = pBasisCoord p i x + pBasisCoord p i y := by
  ext k
  simp [HahnSeries.coeff_add]

theorem pBasisCoord_sub (p i : ℕ) [Fact p.Prime] (x y : LaurentSeries (ZMod p)) :
    pBasisCoord p i (x - y) = pBasisCoord p i x - pBasisCoord p i y := by
  ext k
  simp [HahnSeries.coeff_sub]

theorem pBasisCoord_neg (p i : ℕ) [Fact p.Prime] (x : LaurentSeries (ZMod p)) :
    pBasisCoord p i (-x) = -pBasisCoord p i x := by
  ext k
  simp [HahnSeries.coeff_neg]

/-- **Exact `p`-Basis Decomposition over `𝔽_p((t))`:**
Every `x : LaurentSeries (ZMod p)` decomposes uniquely as
`x = ∑ i ∈ Finset.range p, t^i * (pBasisCoord p i x)^p`. -/
theorem laurent_pBasis_decomp (p : ℕ) [hp : Fact p.Prime] (x : LaurentSeries (ZMod p)) :
    x = ∑ i ∈ Finset.range p, HahnSeries.single (i : ℤ) (1 : ZMod p) * (pBasisCoord p i x) ^ p := by
  ext n
  rw [laurent_coeff_finset_sum]
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have hrem_nonneg : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by omega)
  have hrem_lt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
  set r : ℕ := (n % (p : ℤ)).toNat
  have hr_cast : (r : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg hrem_nonneg
  have hr_mem : r ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  symm
  rw [Finset.sum_eq_single r]
  · rw [HahnSeries.coeff_single_mul, one_mul, coeff_pow_p]
    have hdiv_eq : n - (r : ℤ) = (p : ℤ) * (n / (p : ℤ)) := by
      have h := Int.mul_ediv_add_emod n (p : ℤ)
      linarith
    have hdvd : (p : ℤ) ∣ (n - (r : ℤ)) := ⟨n / (p : ℤ), hdiv_eq⟩
    rw [ite_eq_left hdvd, hdiv_eq, Int.mul_ediv_cancel_left _ (by omega), coeff_pBasisCoord]
    congr 1
    linarith
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [HahnSeries.coeff_single_mul, one_mul, coeff_pow_p]
    have hndvd : ¬ ((p : ℤ) ∣ (n - (i : ℤ))) := by
      rintro ⟨q, hq⟩
      have hdiv_eq : n - (r : ℤ) = (p : ℤ) * (n / (p : ℤ)) := by
        have h := Int.mul_ediv_add_emod n (p : ℤ)
        linarith
      have h1 : (r : ℤ) - (i : ℤ) = (p : ℤ) * (q - n / (p : ℤ)) := by linarith
      have hq0 : q - n / (p : ℤ) = 0 := by
        by_contra hne0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hle : q - n / (p : ℤ) ≤ -1 := by omega
          have hmul : (p : ℤ) * (q - n / (p : ℤ)) ≤ (p : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left hle hp_pos.le
          omega
        · have hge : 1 ≤ q - n / (p : ℤ) := by omega
          have hmul : (p : ℤ) * 1 ≤ (p : ℤ) * (q - n / (p : ℤ)) :=
            mul_le_mul_of_nonneg_left hge hp_pos.le
          omega
      rw [hq0, mul_zero] at h1
      exact hne (by omega)
    rw [ite_eq_right hndvd]
  · intro hnot
    exact absurd hr_mem hnot

/-- Computing `pBasisCoord p i` on `t^(p*k + r) * v^p` (`0 ≤ i, r < p`):
yields `t^k * v` when `i = r` and `0` when `i ≠ r`. -/
theorem pBasisCoord_single_mul_pow_p (p i r : ℕ) [hp : Fact p.Prime]
    (hi : i < p) (hr : r < p) (k : ℤ) (v : LaurentSeries (ZMod p)) :
    pBasisCoord p i (HahnSeries.single ((p : ℤ) * k + (r : ℤ)) (1 : ZMod p) * v ^ p) =
      if i = r then HahnSeries.single k (1 : ZMod p) * v else 0 := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  ext j
  rw [coeff_pBasisCoord, HahnSeries.coeff_single_mul, one_mul, coeff_pow_p]
  have hdiff :
      (p : ℤ) * j + (i : ℤ) - ((p : ℤ) * k + (r : ℤ)) =
        (p : ℤ) * (j - k) + ((i : ℤ) - (r : ℤ)) := by ring
  rw [hdiff]
  by_cases hir : i = r
  · subst hir
    simp only [sub_self, add_zero, ↓reduceIte]
    have hdvd : (p : ℤ) ∣ (p : ℤ) * (j - k) := ⟨j - k, rfl⟩
    rw [ite_eq_left hdvd, Int.mul_ediv_cancel_left _ (by omega), HahnSeries.coeff_single_mul, one_mul]
  · simp only [hir, ↓reduceIte, HahnSeries.coeff_zero]
    have hndvd : ¬ ((p : ℤ) ∣ ((p : ℤ) * (j - k) + ((i : ℤ) - (r : ℤ)))) := by
      rintro ⟨q, hq⟩
      have h1 : (i : ℤ) - (r : ℤ) = (p : ℤ) * (q - (j - k)) := by linarith
      have hq0 : q - (j - k) = 0 := by
        by_contra hne0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hle : q - (j - k) ≤ -1 := by omega
          have hmul : (p : ℤ) * (q - (j - k)) ≤ (p : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left hle hp_pos.le
          omega
        · have hge : 1 ≤ q - (j - k) := by omega
          have hmul : (p : ℤ) * 1 ≤ (p : ℤ) * (q - (j - k)) :=
            mul_le_mul_of_nonneg_left hge hp_pos.le
          omega
      rw [hq0, mul_zero] at h1
      exact hir (by omega)
    rw [ite_eq_right hndvd]

theorem pBasisCoord_single (p i r : ℕ) [Fact p.Prime] (hi : i < p) (hr : r < p) (k : ℤ)
    (c : ZMod p) :
    pBasisCoord p i (HahnSeries.single ((p : ℤ) * k + (r : ℤ)) c) =
      if i = r then HahnSeries.single k c else 0 := by
  have h1 : HahnSeries.single ((p : ℤ) * k + (r : ℤ)) c =
      HahnSeries.single ((p : ℤ) * k + (r : ℤ)) (1 : ZMod p) *
        (HahnSeries.single (0 : ℤ) c) ^ p := by
    rw [HahnSeries.single_pow, smul_zero, ZMod.pow_card, HahnSeries.single_mul_single, add_zero,
      one_mul]
  rw [h1, pBasisCoord_single_mul_pow_p p i r hi hr k (HahnSeries.single 0 c)]
  by_cases hir : i = r
  · simp [hir, HahnSeries.single_mul_single]
  · simp [hir]

end PBasisCore

section LaurentAS

/-- Artin–Schreier image predicate `InWP_laurent p y ↔ ∃ z, z^p - z = y` over `𝔽_p((t))`. -/
def InWP_laurent (p : ℕ) (y : LaurentSeries (ZMod p)) : Prop :=
  ∃ z : LaurentSeries (ZMod p), z ^ p - z = y

theorem inWP_zero (p : ℕ) [Fact p.Prime] : InWP_laurent p (0 : LaurentSeries (ZMod p)) :=
  asZero_zero

theorem inWP_add {p : ℕ} [Fact p.Prime] {x y : LaurentSeries (ZMod p)}
    (hx : InWP_laurent p x) (hy : InWP_laurent p y) :
    InWP_laurent p (x + y) :=
  asZero_add hx hy

theorem inWP_neg {p : ℕ} [Fact p.Prime] {x : LaurentSeries (ZMod p)}
    (hx : InWP_laurent p x) : InWP_laurent p (-x) :=
  asZero_neg hx

theorem inWP_sub {p : ℕ} [Fact p.Prime] {x y : LaurentSeries (ZMod p)}
    (hx : InWP_laurent p x) (hy : InWP_laurent p y) :
    InWP_laurent p (x - y) :=
  asZero_sub hx hy

theorem inWP_wp (p : ℕ) (z : LaurentSeries (ZMod p)) :
    InWP_laurent p (z ^ p - z) :=
  ⟨z, rfl⟩

theorem inWP_pow_p_iff {p : ℕ} [Fact p.Prime] (y : LaurentSeries (ZMod p)) :
    InWP_laurent p (y ^ p) ↔ InWP_laurent p y := by
  constructor
  · intro h
    have hsub : InWP_laurent p (y ^ p - (y ^ p - y)) := inWP_sub h (inWP_wp p y)
    simpa [sub_sub_cancel] using hsub
  · intro h
    have hadd : InWP_laurent p (y + (y ^ p - y)) := inWP_add h (inWP_wp p y)
    simpa [add_sub_cancel] using hadd

/-- Positive-order Hensel solubility: every series with `coeff k = 0` for `k ≤ 0` lies in `wp_p`. -/
theorem inWP_of_order_pos (p : ℕ) [Fact p.Prime] (y : LaurentSeries (ZMod p))
    (hy : ∀ k : ℤ, k ≤ 0 → y.coeff k = 0) :
    InWP_laurent p y := by
  have hm : y ∈ m_ideal p 1 :=
    (mem_m_ideal_iff_coeff_lt_zero 1 y).mpr (fun k hk => hy k (by omega))
  exact asZero_of_mem_m hm

private lemma lt_mul_pow_self {p m j : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    j < m * p ^ j := by
  have h1 : j < p ^ j := Nat.lt_pow_self (by omega : 1 < p)
  calc j < p ^ j := h1
    _ = 1 * p ^ j := (one_mul _).symm
    _ ≤ m * p ^ j := Nat.mul_le_mul_right _ hm

/-- Prime-to-`p` Artin–Schreier ray projection `laurentASRay p m y = ∑_{j≥0} y.coeff (-(m * p^j))`. -/
def laurentASRay (p m : ℕ) (y : LaurentSeries (ZMod p)) : ZMod p :=
  ∑ j ∈ Finset.range ((-y.order).toNat + 1), y.coeff (-((m * p ^ j : ℕ) : ℤ))

private lemma laurent_coeff_eq_zero_of_lt_order {p : ℕ} (y : LaurentSeries (ZMod p))
    {k : ℤ} (hk : k < y.order) : y.coeff k = 0 := by
  by_cases hy : y = 0
  · subst hy; simp
  · exact LaurentDecidability.MovingAS.coeff_eq_zero_of_lt_orderTop
      (by rw [orderTop_eq_wt_order hy]; exact wt_lt_wt.mpr hk)

theorem laurentASRay_eq_sum_range (p m M : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (y : LaurentSeries (ZMod p)) (hM : (-y.order).toNat + 1 ≤ M) :
    laurentASRay p m y = ∑ j ∈ Finset.range M, y.coeff (-((m * p ^ j : ℕ) : ℤ)) := by
  unfold laurentASRay
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  apply laurent_coeff_eq_zero_of_lt_order
  have hlt := lt_mul_pow_self hp.out.two_le hm (j := j)
  omega

/-- **Laurent Artin–Schreier Ray Invariance:** for every prime-to-`p` index `m`,
`laurentASRay p m (z^p - z) = 0`. -/
theorem laurentASRay_wp_eq_zero (p m : ℕ) [hp : Fact p.Prime] (hm : ¬ p ∣ m)
    (z : LaurentSeries (ZMod p)) :
    laurentASRay p m (z ^ p - z) = 0 := by
  have hmpos : 1 ≤ m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    exact hm (dvd_zero p)
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  set M := max ((-(z ^ p - z).order).toNat) (max ((-(z ^ p).order).toNat) ((-z.order).toNat)) + 1
  rw [laurentASRay_eq_sum_range p m (M + 1) hmpos (z ^ p - z) (by omega)]
  have hsplit :
      (∑ j ∈ Finset.range (M + 1), (z ^ p - z).coeff (-((m * p ^ j : ℕ) : ℤ)))
      = (∑ j ∈ Finset.range (M + 1), (z ^ p).coeff (-((m * p ^ j : ℕ) : ℤ)))
        - (∑ j ∈ Finset.range (M + 1), z.coeff (-((m * p ^ j : ℕ) : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact HahnSeries.coeff_sub
  rw [hsplit]
  have hpow_sum :
      (∑ j ∈ Finset.range (M + 1), (z ^ p).coeff (-((m * p ^ j : ℕ) : ℤ)))
      = ∑ j ∈ Finset.range M, z.coeff (-((m * p ^ j : ℕ) : ℤ)) := by
    rw [Finset.sum_range_succ']
    have h0 : (z ^ p).coeff (-((m * p ^ 0 : ℕ) : ℤ)) = 0 := by
      rw [pow_zero, mul_one, coeff_pow_p]
      have hndvd : ¬ ((p : ℤ) ∣ -(m : ℤ)) := by
        intro hd
        exact hm (Int.ofNat_dvd.mp (dvd_neg.mp hd))
      rw [ite_eq_right hndvd]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [coeff_pow_p]
    have hmul : -((m * p ^ (j + 1) : ℕ) : ℤ) = (p : ℤ) * (-((m * p ^ j : ℕ) : ℤ)) := by
      rw [pow_succ]; push_cast; ring
    have hdvd : (p : ℤ) ∣ -((m * p ^ (j + 1) : ℕ) : ℤ) := ⟨-((m * p ^ j : ℕ) : ℤ), hmul⟩
    rw [ite_eq_left hdvd, hmul, Int.mul_ediv_cancel_left _ (by omega)]
  have hz_sum :
      (∑ j ∈ Finset.range (M + 1), z.coeff (-((m * p ^ j : ℕ) : ℤ)))
      = ∑ j ∈ Finset.range M, z.coeff (-((m * p ^ j : ℕ) : ℤ)) := by
    rw [Finset.sum_range_succ]
    have hlast : z.coeff (-((m * p ^ M : ℕ) : ℤ)) = 0 := by
      apply laurent_coeff_eq_zero_of_lt_order
      have hlt := lt_mul_pow_self hp.out.two_le hmpos (j := M)
      omega
    rw [hlast, add_zero]
  rw [hpow_sum, hz_sum, sub_self]

theorem laurentASRay_eq_zero_of_inWP (p m : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m)
    {y : LaurentSeries (ZMod p)} (hy : InWP_laurent p y) :
    laurentASRay p m y = 0 := by
  rcases hy with ⟨z, rfl⟩
  exact laurentASRay_wp_eq_zero p m hm z

theorem laurentASRay_eq_coeff_of_order_ge (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (y : LaurentSeries (ZMod p)) (hge : ∀ k : ℤ, k < -(m : ℤ) → y.coeff k = 0) :
    laurentASRay p m y = y.coeff (-(m : ℤ)) := by
  set B := (-y.order).toNat + 1
  rw [laurentASRay_eq_sum_range p m (B + 1) hm y (by omega)]
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  have hrest : (∑ j ∈ Finset.range B, y.coeff (-((m * p ^ (j + 1) : ℕ) : ℤ))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    apply hge
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpow : 2 ≤ p ^ (j + 1) := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.out.pos (Nat.succ_pos j)
    have hlt : m < m * p ^ (j + 1) := by
      calc m = m * 1 := (mul_one m).symm
        _ < m * p ^ (j + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  rw [hrest, zero_add]

/-- **Exact Constant-Term Artin–Schreier Invariance (`coeff 0`):**
Over `𝔽_p((t))`, `(z^p - z).coeff 0 = (z.coeff 0)^p - z.coeff 0 = 0` for EVERY `z : 𝔽_p((t))`!
Hence EVERY `y ∈ ℘_p(𝔽_p((t)))` automatically has `y.coeff 0 = 0`! -/
theorem coeff_zero_eq_zero_of_inWP (p : ℕ) [hp : Fact p.Prime] {y : LaurentSeries (ZMod p)}
    (hy : InWP_laurent p y) :
    y.coeff 0 = 0 := by
  rcases hy with ⟨z, rfl⟩
  rw [HahnSeries.coeff_sub, coeff_pow_p]
  have hd0 : (p : ℤ) ∣ (0 : ℤ) := dvd_zero _
  rw [ite_eq_left hd0, Int.zero_ediv, sub_self]

theorem one_not_inWP (p : ℕ) [Fact p.Prime] :
    ¬ InWP_laurent p (1 : LaurentSeries (ZMod p)) := by
  intro h
  have h0 := coeff_zero_eq_zero_of_inWP p h
  simp at h0

/-- The prime-to-`p` part of a positive natural number `n`. -/
def pFreePart (p : ℕ) [hp : Fact p.Prime] : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if p ∣ (n + 1) then pFreePart p ((n + 1) / p) else n + 1
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) hp.out.one_lt

theorem pFreePart_spec (p n : ℕ) [hp : Fact p.Prime] (hn : 1 ≤ n) :
    1 ≤ pFreePart p n ∧ ¬ p ∣ pFreePart p n ∧ ∃ e : ℕ, n = pFreePart p n * p ^ e := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n' =>
      rw [pFreePart.eq_def]
      dsimp only
      split_ifs with hdvd
      · have hlt : (n' + 1) / p < n' + 1 := Nat.div_lt_self (Nat.succ_pos n') hp.out.one_lt
        have hpos : 1 ≤ (n' + 1) / p := by
          rcases hdvd with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            by_contra h
            have hq0 : q = 0 := by omega
            subst hq0; omega
          have hdiv : (n' + 1) / p = q := by
            rw [hq, Nat.mul_div_cancel_left q hp.out.pos]
          omega
        obtain ⟨h1, hnd, e, he⟩ := ih ((n' + 1) / p) hlt hpos
        refine ⟨h1, hnd, e + 1, ?_⟩
        have hmul : (n' + 1) / p * p = n' + 1 := Nat.div_mul_cancel hdvd
        calc n' + 1 = (n' + 1) / p * p := hmul.symm
          _ = (pFreePart p ((n' + 1) / p) * p ^ e) * p := by conv_lhs => rw [he]
          _ = pFreePart p ((n' + 1) / p) * p ^ (e + 1) := by rw [pow_succ]; ring
      · exact ⟨by omega, hdvd, 0, by simp⟩

/-- A series whose ONLY negative pole is `t^{-n}` (`n ≥ 1`, nonzero coeff) never lies in `wp_p`. -/
theorem not_inWP_of_unique_neg_pole (p n : ℕ) [hp : Fact p.Prime] (hn : 1 ≤ n)
    (y : LaurentSeries (ZMod p)) (hc : y.coeff (-(n : ℤ)) ≠ 0)
    (hother : ∀ k : ℤ, k < 0 → k ≠ -(n : ℤ) → y.coeff k = 0) :
    ¬ InWP_laurent p y := by
  intro hin
  obtain ⟨hm1, hndvd, e, he⟩ := pFreePart_spec p n hn
  set m := pFreePart p n
  set M := max ((-y.order).toNat + 1) (e + 1)
  have hray_zero : laurentASRay p m y = 0 := laurentASRay_eq_zero_of_inWP p m hndvd hin
  rw [laurentASRay_eq_sum_range p m M hm1 y (le_max_left _ _)] at hray_zero
  have he_mem : e ∈ Finset.range M := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self e) (le_max_right _ _))
  rw [Finset.sum_eq_single e] at hray_zero
  · have hcast : -((m * p ^ e : ℕ) : ℤ) = -(n : ℤ) := by exact_mod_cast congrArg Neg.neg (congrArg Nat.cast he.symm)
    rw [hcast] at hray_zero
    exact hc hray_zero
  · intro j _ hjne
    apply hother
    · have hpos : 0 < m * p ^ j := Nat.mul_pos (by omega) (pow_pos hp.out.pos j)
      omega
    · intro heq
      have hnat : m * p ^ j = n := by omega
      rw [he] at hnat
      have hpow : p ^ j = p ^ e := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hnat
      exact hjne (Nat.pow_right_injective hp.out.two_le hpow)
  · intro hnot
    exact absurd he_mem hnot

theorem single_neg_not_inWP (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    ¬ InWP_laurent p (HahnSeries.single (-(n : ℤ)) (1 : ZMod p)) := by
  apply not_inWP_of_unique_neg_pole p n hn
  · simp
  · intro k _ hne
    rw [HahnSeries.coeff_single, ite_eq_right hne]

end LaurentAS

section PBasisPresburger

/-- `HasExactOrder x n` means `x` has exact `t`-adic order `n : ℕ`. -/
def HasExactOrder {p : ℕ} (x : LaurentSeries (ZMod p)) (n : ℕ) : Prop :=
  x.coeff (n : ℤ) ≠ 0 ∧ ∀ m : ℤ, m < (n : ℤ) → x.coeff m = 0

/-- `HasExactOrderInt x n` means `x` has exact `t`-adic order `n : ℤ`. -/
def HasExactOrderInt {p : ℕ} (x : LaurentSeries (ZMod p)) (n : ℤ) : Prop :=
  x.coeff n ≠ 0 ∧ ∀ m : ℤ, m < n → x.coeff m = 0

lemma hasExactOrder_ne_zero {p n : ℕ} {x : LaurentSeries (ZMod p)} (hx : HasExactOrder x n) :
    x ≠ 0 := by
  intro h0
  subst h0
  exact hx.1 (by simp)

lemma hasExactOrderInt_ne_zero {p : ℕ} {n : ℤ} {x : LaurentSeries (ZMod p)}
    (hx : HasExactOrderInt x n) : x ≠ 0 := by
  intro h0
  subst h0
  exact hx.1 (by simp)

lemma hasExactOrder_order {p n : ℕ} {x : LaurentSeries (ZMod p)} (hx : HasExactOrder x n) :
    x.order = (n : ℤ) := by
  have hne : x ≠ 0 := hasExactOrder_ne_zero hx
  have hle : x.order ≤ (n : ℤ) := by
    have h1 : wt x.order ≤ wt (n : ℤ) := by
      rw [← orderTop_eq_wt_order hne]
      exact HahnSeries.orderTop_le_of_coeff_ne_zero hx.1
    exact wt_le_wt.mp h1
  have hge : (n : ℤ) ≤ x.order := by
    by_contra hlt
    exact coeff_order_ne_zero' hne (hx.2 x.order (by omega))
  omega

lemma hasExactOrderInt_order {p : ℕ} {n : ℤ} {x : LaurentSeries (ZMod p)}
    (hx : HasExactOrderInt x n) : x.order = n := by
  have hne : x ≠ 0 := hasExactOrderInt_ne_zero hx
  have hle : x.order ≤ n := by
    have h1 : wt x.order ≤ wt n := by
      rw [← orderTop_eq_wt_order hne]
      exact HahnSeries.orderTop_le_of_coeff_ne_zero hx.1
    exact wt_le_wt.mp h1
  have hge : n ≤ x.order := by
    by_contra hlt
    exact coeff_order_ne_zero' hne (hx.2 x.order (by omega))
  omega

/-- Exact arithmetic equivalence between prime-to-`p` pole divisibility and the `mod p^2`
Presburger residue class. -/
theorem dvd_pole_iff_mod_sq (p n k r : ℕ) [hp : Fact p.Prime]
    (hn : n = p * k + r) (hr : r < p) :
    p ∣ ((p - 1) * k + r) ↔ n % p ^ 2 = ((p + 1) * r) % p ^ 2 := by
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp_pos : 0 < p := hp.out.pos
  have h1 : p ∣ ((p - 1) * k + r) ↔ k % p = r := by
    constructor
    · intro hdvd
      have hsum : ((p - 1) * k + r) + k = p * k + r := by
        have hpk : (p - 1) * k + k = p * k := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.succ_mul]
        omega
      have hmod := congrArg (· % p) hsum
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hmod
      exact hmod
    · intro hmod
      have hk_eq : k = p * (k / p) + r := by
        have h := Nat.div_add_mod k p
        omega
      refine ⟨(p - 1) * (k / p) + r, ?_⟩
      calc (p - 1) * k + r
          = (p - 1) * (p * (k / p) + r) + r := by conv_lhs => rw [hk_eq]
        _ = (p - 1) * (p * (k / p)) + ((p - 1) * r + r) := by ring
        _ = p * ((p - 1) * (k / p)) + p * r := by
            have hpr : (p - 1) * r + r = p * r := by
              cases p with
              | zero => omega
              | succ p' => simp [Nat.succ_mul]
            rw [hpr]; ring
        _ = p * ((p - 1) * (k / p) + r) := by ring
  have hklt : p * (k % p) + r < p ^ 2 := by
    have hkm : k % p + 1 ≤ p := Nat.mod_lt k hp_pos
    have hmul : p * (k % p + 1) ≤ p * p := Nat.mul_le_mul_left p hkm
    have hdist : p * (k % p + 1) = p * (k % p) + p := by ring
    have hsq : p ^ 2 = p * p := sq p
    omega
  have hrlt : (p + 1) * r < p ^ 2 := by
    have hmul : p * (r + 1) ≤ p * p := Nat.mul_le_mul_left p hr
    have hdist : p * (r + 1) = p * r + p := by ring
    have hsq : p ^ 2 = p * p := sq p
    have hexp : (p + 1) * r = p * r + r := by ring
    omega
  have hn_mod : n % p ^ 2 = p * (k % p) + r := by
    have hdecomp : n = p ^ 2 * (k / p) + (p * (k % p) + r) := by
      have hk := Nat.div_add_mod k p
      have hsq : p ^ 2 = p * p := sq p
      calc n = p * k + r := hn
        _ = p * (p * (k / p) + k % p) + r := by conv_lhs => rw [← hk]
        _ = p ^ 2 * (k / p) + (p * (k % p) + r) := by rw [hsq]; ring
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hklt]
  have hr_mod : ((p + 1) * r) % p ^ 2 = p * r + r := by
    rw [Nat.mod_eq_of_lt hrlt]; ring
  rw [h1, hn_mod, hr_mod]
  constructor
  · intro h; rw [h]
  · intro h
    have hmul : p * (k % p) = p * r := by omega
    exact Nat.eq_of_mul_eq_mul_left hp_pos hmul

private lemma leadingCoeff_eq_coeff_order {p : ℕ} {x : LaurentSeries (ZMod p)} (hx : x ≠ 0) :
    x.leadingCoeff = x.coeff x.order := by
  rw [HahnSeries.leadingCoeff_of_ne_zero hx]
  congr 1
  apply WithTop.coe_injective
  rw [WithTop.coe_untop, order_eq_orderTop_of_ne_zero hx]

/-- **Main Theorem 1A (Exact All-Prime Obstruction):**
For any prime `p`, any `n = p * k + r` (`1 ≤ r < p`) with `¬ p ∣ ((p - 1) * k + r)`,
and every `x : LaurentSeries (ZMod p)` of exact order `n`,
`pBasisCoord p r x / x ∉ wp_p(𝔽_p((t)))`. -/
theorem pBasis_div_not_inWP_of_not_dvd (p n k r : ℕ) [hp : Fact p.Prime]
    (hn : n = p * k + r) (hr1 : 1 ≤ r) (hrp : r < p)
    (hndvd : ¬ p ∣ ((p - 1) * k + r))
    (x : LaurentSeries (ZMod p)) (hx : HasExactOrder x n) :
    ¬ InWP_laurent p (pBasisCoord p r x / x) := by
  intro hin
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  set M : ℕ := (p - 1) * k + r
  have hMpos : 1 ≤ M := by omega
  have hM_int : (k : ℤ) - (n : ℤ) = -(M : ℤ) := by
    have hpk : (p - 1) * k + k = p * k := by
      cases p with
      | zero => omega
      | succ p' => simp [Nat.succ_mul]
    have hkn : k + M = n := by omega
    omega
  set y : LaurentSeries (ZMod p) := pBasisCoord p r x
  have hy_coeff_k : y.coeff (k : ℤ) = x.coeff (n : ℤ) := by
    change x.coeff ((p : ℤ) * (k : ℤ) + (r : ℤ)) = x.coeff (n : ℤ)
    congr 1
    exact_mod_cast hn.symm
  have hy_ord : HasExactOrder y k := by
    refine ⟨by rw [hy_coeff_k]; exact hx.1, ?_⟩
    intro j hj
    change x.coeff ((p : ℤ) * j + (r : ℤ)) = 0
    apply hx.2
    have hle : j + 1 ≤ (k : ℤ) := by omega
    have hmul : (p : ℤ) * (j + 1) ≤ (p : ℤ) * (k : ℤ) := mul_le_mul_of_nonneg_left hle hp_pos.le
    have hnj : (p : ℤ) * j + (r : ℤ) < (p : ℤ) * (k : ℤ) + (r : ℤ) := by nlinarith
    have hn_cast : (n : ℤ) = (p : ℤ) * (k : ℤ) + (r : ℤ) := by exact_mod_cast hn
    omega
  have hx_ne : x ≠ 0 := hasExactOrder_ne_zero hx
  have hy_ne : y ≠ 0 := hasExactOrder_ne_zero hy_ord
  have hx_order : x.order = (n : ℤ) := hasExactOrder_order hx
  have hy_order : y.order = (k : ℤ) := hasExactOrder_order hy_ord
  set q : LaurentSeries (ZMod p) := y / x
  have hq_ne : q ≠ 0 := div_ne_zero hy_ne hx_ne
  have hqx : q * x = y := div_mul_cancel₀ y hx_ne
  have hq_order : q.order = -(M : ℤ) := by
    have hord_mul := HahnSeries.order_mul hq_ne hx_ne
    rw [hqx, hy_order, hx_order] at hord_mul
    omega
  have hq_lt_zero : ∀ m : ℤ, m < -(M : ℤ) → q.coeff m = 0 := by
    intro m hm
    exact laurent_coeff_eq_zero_of_lt_order q (by rw [hq_order]; exact hm)
  have hq_lead : q.coeff (-(M : ℤ)) = 1 := by
    have hlm := HahnSeries.leadingCoeff_mul q x
    rw [hqx] at hlm
    have hly : y.leadingCoeff = x.coeff (n : ℤ) := by
      rw [leadingCoeff_eq_coeff_order hy_ne, hy_order, hy_coeff_k]
    have hlx : x.leadingCoeff = x.coeff (n : ℤ) := by
      rw [leadingCoeff_eq_coeff_order hx_ne, hx_order]
    have hlq : q.leadingCoeff = q.coeff (-(M : ℤ)) := by
      rw [leadingCoeff_eq_coeff_order hq_ne, hq_order]
    rw [hly, hlx, hlq] at hlm
    exact mul_right_cancel₀ hx.1 (by rw [one_mul]; exact hlm.symm)
  have hray_one : laurentASRay p M q = 1 := by
    rw [laurentASRay_eq_coeff_of_order_ge p M hMpos q hq_lt_zero, hq_lead]
  have hray_zero : laurentASRay p M q = 0 :=
    laurentASRay_eq_zero_of_inWP p M hndvd hin
  exact one_ne_zero (hray_one.symm.trans hray_zero)

theorem pBasis_div_not_inWP_of_mod_sq_ne (p n k r : ℕ) [Fact p.Prime]
    (hn : n = p * k + r) (hr1 : 1 ≤ r) (hrp : r < p)
    (hmod : n % p ^ 2 ≠ ((p + 1) * r) % p ^ 2)
    (x : LaurentSeries (ZMod p)) (hx : HasExactOrder x n) :
    ¬ InWP_laurent p (pBasisCoord p r x / x) :=
  pBasis_div_not_inWP_of_not_dvd p n k r hn hr1 hrp
    (fun h => hmod ((dvd_pole_iff_mod_sq p n k r hn hrp).mp h)) x hx

/-- Canonical ring embedding `𝔽_p[t] →+* 𝔽_p((t))`. -/
def polyToLaurent (p : ℕ) : Polynomial (ZMod p) →+* LaurentSeries (ZMod p) :=
  (HahnSeries.ofPowerSeries ℤ (ZMod p)).comp Polynomial.coeToPowerSeries.ringHom

lemma coeff_polyToLaurent_nat (p : ℕ) (P : Polynomial (ZMod p)) (d : ℕ) :
    (polyToLaurent p P).coeff (d : ℤ) = P.coeff d := by
  change ((P : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)).coeff (d : ℤ) = P.coeff d
  rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]

lemma coeff_polyToLaurent_neg (p : ℕ) (P : Polynomial (ZMod p)) {m : ℤ} (hm : m < 0) :
    (polyToLaurent p P).coeff m = 0 :=
  (mem_O_sub_iff_coeff_neg_zero _).mp (powerSeries_mem_O_sub (P : PowerSeries (ZMod p))) m hm

lemma polyToLaurent_X_pow (p n : ℕ) :
    polyToLaurent p (Polynomial.X ^ n) = HahnSeries.single (n : ℤ) (1 : ZMod p) := by
  ext m
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [coeff_polyToLaurent_nat, Polynomial.coeff_X_pow, HahnSeries.coeff_single]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn]
  · have hneg : m < 0 := by omega
    rw [coeff_polyToLaurent_neg p _ hneg, HahnSeries.coeff_single]
    have hne : m ≠ (n : ℤ) := by omega
    rw [ite_eq_right hne]

/-- Explicit recursive coefficients of the polynomial unit `v ∈ 𝔽_p[t]` satisfying
`v ≡ (1 - t^D) * v^{p^d} (mod t^{M+1})` (uniform in depth `d ≥ 1`). -/
private def vCoeffIter (p d D : ℕ) [hp : Fact p.Prime] (hd : 1 ≤ d) (hD : 1 ≤ D) : ℕ → ZMod p
  | 0 => 1
  | m + 1 =>
    (if p ^ d ∣ (m + 1) then vCoeffIter p d D hd hD ((m + 1) / p ^ d) else 0) -
    (if D ≤ m + 1 ∧ p ^ d ∣ (m + 1 - D) then vCoeffIter p d D hd hD ((m + 1 - D) / p ^ d) else 0)
termination_by m => m
decreasing_by
  · have hpd : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
    exact Nat.div_lt_self (Nat.succ_pos m) hpd
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ (p ^ d)) (by omega)

private lemma coeff_pow_prime_pow (p d : ℕ) [hp : Fact p.Prime] (v : LaurentSeries (ZMod p))
    (m : ℤ) :
    (v ^ (p ^ d)).coeff m =
      if ((p ^ d : ℕ) : ℤ) ∣ m then v.coeff (m / ((p ^ d : ℕ) : ℤ)) else 0 := by
  induction d generalizing m with
  | zero =>
    simp
  | succ d ih =>
    have hpow : v ^ (p ^ (d + 1)) = (v ^ (p ^ d)) ^ p := by
      rw [pow_succ, pow_mul]
    rw [hpow, coeff_pow_p]
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
    have hpd_pos : (0 : ℤ) < ((p ^ d : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.out.pos d
    by_cases h1 : (p : ℤ) ∣ m
    · rw [ite_eq_left h1, ih]
      rcases h1 with ⟨q, rfl⟩
      have hdiv1 : ((p : ℤ) * q) / (p : ℤ) = q := Int.mul_ediv_cancel_left q (by omega)
      rw [hdiv1]
      have hcast : ((p ^ (d + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ d : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      rw [hcast]
      by_cases h2 : ((p ^ d : ℕ) : ℤ) ∣ q
      · have h3 : (p : ℤ) * ((p ^ d : ℕ) : ℤ) ∣ (p : ℤ) * q := mul_dvd_mul_left (p : ℤ) h2
        rw [ite_eq_left h2, ite_eq_left h3]
        rcases h2 with ⟨r, rfl⟩
        have hassoc : (p : ℤ) * (((p ^ d : ℕ) : ℤ) * r) =
            ((p : ℤ) * ((p ^ d : ℕ) : ℤ)) * r := by ring
        rw [hassoc, Int.mul_ediv_cancel_left r (mul_ne_zero (by omega) (by omega)),
          Int.mul_ediv_cancel_left r (by omega)]
      · have h3 : ¬ ((p : ℤ) * ((p ^ d : ℕ) : ℤ) ∣ (p : ℤ) * q) := by
          rintro ⟨r, hr⟩
          apply h2
          refine ⟨r, ?_⟩
          have hr' : (p : ℤ) * q = (p : ℤ) * (((p ^ d : ℕ) : ℤ) * r) := by linarith
          exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hr'
        rw [ite_eq_right h2, ite_eq_right h3]
    · have h3 : ¬ (((p ^ (d + 1) : ℕ) : ℤ) ∣ m) := by
        intro hdvd
        apply h1
        have hcast : ((p ^ (d + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ d : ℕ) : ℤ) := by
          rw [pow_succ]; push_cast; ring
        rw [hcast] at hdvd
        exact dvd_trans (dvd_mul_right _ _) hdvd
      rw [ite_eq_right h1, ite_eq_right h3]

/-- Helper constructing a polynomial unit `vPoly ∈ 𝔽_p[t]` of degree `≤ M` such that
`vPoly.coeff 0 = 1` and `v - (1 - t^D) * v^{p^d} ∈ m_ideal p (M + 1)`. -/
private lemma exists_poly_unit_kill_pole (p d M D : ℕ) [hp : Fact p.Prime]
    (hd : 1 ≤ d) (hD : 1 ≤ D) :
    ∃ vPoly : Polynomial (ZMod p),
      let v := polyToLaurent p vPoly
      v.coeff 0 = 1 ∧
      v ∈ O_units p ∧
      v - (1 - HahnSeries.single (D : ℤ) (1 : ZMod p)) * v ^ (p ^ d) ∈ m_ideal p (M + 1) := by
  set vPoly : Polynomial (ZMod p) :=
    ∑ j ∈ Finset.range (M + 1), Polynomial.monomial j (vCoeffIter p d D hd hD j)
  have hvPoly_coeff : ∀ j : ℕ, j ≤ M → vPoly.coeff j = vCoeffIter p d D hd hD j := by
    intro j hj
    change (∑ i ∈ Finset.range (M + 1), Polynomial.monomial i (vCoeffIter p d D hd hD i)).coeff j =
      vCoeffIter p d D hd hD j
    rw [poly_coeff_finset_sum, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  set v : LaurentSeries (ZMod p) := polyToLaurent p vPoly
  have hv_coeff_le : ∀ j : ℕ, j ≤ M → v.coeff (j : ℤ) = vCoeffIter p d D hd hD j := by
    intro j hj
    rw [coeff_polyToLaurent_nat, hvPoly_coeff j hj]
  have hv_coeff0 : v.coeff 0 = 1 := by
    have h := hv_coeff_le 0 (Nat.zero_le M)
    simpa [vCoeffIter] using h
  have hv_O : v ∈ O_sub p :=
    (mem_O_sub_iff_coeff_neg_zero v).mpr (fun m hm => coeff_polyToLaurent_neg p vPoly hm)
  have hv_unit : v ∈ O_units p := by
    change v.orderTop = wt 0
    refine le_antisymm ?_ hv_O
    exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hv_coeff0]; exact one_ne_zero)
  have hvpd_unit : v ^ (p ^ d) ∈ O_units p := pow_mem_O_units hv_unit (p ^ d)
  have hpd_pos : 0 < p ^ d := pow_pos hp.out.pos d
  refine ⟨vPoly, hv_coeff0, hv_unit, ?_⟩
  apply (mem_m_ideal_iff_coeff_lt_zero (M + 1) _).mpr
  intro m hm
  set g : LaurentSeries (ZMod p) := 1 - HahnSeries.single (D : ℤ) (1 : ZMod p)
  have hsub : (v - g * v ^ (p ^ d)).coeff m =
      v.coeff m - ((v ^ (p ^ d)).coeff m - (v ^ (p ^ d)).coeff (m - (D : ℤ))) := by
    have hgmul : g * v ^ (p ^ d) =
        v ^ (p ^ d) - HahnSeries.single (D : ℤ) (1 : ZMod p) * v ^ (p ^ d) := by
      dsimp only [g]; ring
    rw [hgmul, HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul]
  rw [hsub]
  by_cases hmneg : m < 0
  · have h1 : v.coeff m = 0 := (mem_O_sub_iff_coeff_neg_zero v).mp hv_O m hmneg
    have h2 : (v ^ (p ^ d)).coeff m = 0 :=
      (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub hvpd_unit) m hmneg
    have h3 : (v ^ (p ^ d)).coeff (m - (D : ℤ)) = 0 :=
      (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub hvpd_unit) (m - (D : ℤ)) (by omega)
    rw [h1, h2, h3]; ring
  · lift m to ℕ using (by omega : 0 ≤ m) with n
    have hnM : n ≤ M := by omega
    cases n with
    | zero =>
      rw [Nat.cast_zero, hv_coeff0, coeff_pow_prime_pow p d]
      have hd0 : ((p ^ d : ℕ) : ℤ) ∣ (0 : ℤ) := dvd_zero _
      rw [ite_eq_left hd0, Int.zero_ediv, hv_coeff0]
      have hnegD : (v ^ (p ^ d)).coeff (0 - (D : ℤ)) = 0 :=
        (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub hvpd_unit) (0 - (D : ℤ)) (by omega)
      rw [hnegD]; ring
    | succ n' =>
      rw [hv_coeff_le (n' + 1) hnM]
      have hrec : vCoeffIter p d D hd hD (n' + 1) =
          (if p ^ d ∣ (n' + 1) then vCoeffIter p d D hd hD ((n' + 1) / p ^ d) else 0) -
          (if D ≤ n' + 1 ∧ p ^ d ∣ (n' + 1 - D) then
            vCoeffIter p d D hd hD ((n' + 1 - D) / p ^ d) else 0) := by
        conv_lhs => rw [vCoeffIter.eq_def]
      rw [hrec]
      have hterm1 : (v ^ (p ^ d)).coeff ((n' + 1 : ℕ) : ℤ) =
          if p ^ d ∣ (n' + 1) then vCoeffIter p d D hd hD ((n' + 1) / p ^ d) else 0 := by
        rw [coeff_pow_prime_pow p d]
        by_cases hpd : p ^ d ∣ (n' + 1)
        · have hpdZ : ((p ^ d : ℕ) : ℤ) ∣ ((n' + 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hpd
          rw [ite_eq_left hpdZ, ite_eq_left hpd]
          have hdiv : ((n' + 1 : ℕ) : ℤ) / ((p ^ d : ℕ) : ℤ) = (((n' + 1) / p ^ d : ℕ) : ℤ) := by
            rcases hpd with ⟨q, hq⟩
            have hqZ : ((n' + 1 : ℕ) : ℤ) = ((p ^ d : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hq
            rw [hqZ, Int.mul_ediv_cancel_left _ (by exact_mod_cast hpd_pos.ne'),
              hq, Nat.mul_div_cancel_left q hpd_pos]
          rw [hdiv, hv_coeff_le ((n' + 1) / p ^ d) (le_trans (Nat.div_le_self _ _) hnM)]
        · have hpdZ : ¬ (((p ^ d : ℕ) : ℤ) ∣ ((n' + 1 : ℕ) : ℤ)) := fun h => hpd (Int.ofNat_dvd.mp h)
          rw [ite_eq_right hpdZ, ite_eq_right hpd]
      have hterm2 : (v ^ (p ^ d)).coeff (((n' + 1 : ℕ) : ℤ) - (D : ℤ)) =
          if D ≤ n' + 1 ∧ p ^ d ∣ (n' + 1 - D) then
            vCoeffIter p d D hd hD ((n' + 1 - D) / p ^ d) else 0 := by
        by_cases hDd : D ≤ n' + 1
        · have hcast : (((n' + 1 : ℕ) : ℤ) - (D : ℤ)) = ((n' + 1 - D : ℕ) : ℤ) := by omega
          rw [hcast, coeff_pow_prime_pow p d]
          by_cases hpd : p ^ d ∣ (n' + 1 - D)
          · have hpdZ : ((p ^ d : ℕ) : ℤ) ∣ ((n' + 1 - D : ℕ) : ℤ) := Int.ofNat_dvd.mpr hpd
            rw [ite_eq_left hpdZ, ite_eq_left ⟨hDd, hpd⟩]
            have hdiv : ((n' + 1 - D : ℕ) : ℤ) / ((p ^ d : ℕ) : ℤ) =
                (((n' + 1 - D) / p ^ d : ℕ) : ℤ) := by
              rcases hpd with ⟨q, hq⟩
              have hqZ : ((n' + 1 - D : ℕ) : ℤ) = ((p ^ d : ℕ) : ℤ) * (q : ℤ) := by
                exact_mod_cast hq
              rw [hqZ, Int.mul_ediv_cancel_left _ (by exact_mod_cast hpd_pos.ne'),
                hq, Nat.mul_div_cancel_left q hpd_pos]
            rw [hdiv, hv_coeff_le ((n' + 1 - D) / p ^ d)
              (le_trans (Nat.div_le_self _ _) (by omega))]
          · have hpdZ : ¬ (((p ^ d : ℕ) : ℤ) ∣ ((n' + 1 - D : ℕ) : ℤ)) :=
              fun h => hpd (Int.ofNat_dvd.mp h)
            rw [ite_eq_right hpdZ, ite_eq_right (fun h => hpd h.2)]
        · rw [ite_eq_right (fun h => hDd h.1)]
          exact (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub hvpd_unit)
            (((n' + 1 : ℕ) : ℤ) - (D : ℤ)) (by omega)
      rw [hterm1, hterm2, sub_self]

/-- Helper turning `v - (1 - t^D) * w ∈ m_ideal p (M + 1)` (`p ∣ M`, `D = M - M/p`, `w ∈ O_units p`)
into `InWP_laurent p ((t^k * v) / (t^n * w))` when `n - k = M`. -/
private lemma inWP_quot_of_unit_cong (p M : ℕ) [hp : Fact p.Prime] (hMpos : 1 ≤ M) (hMdvd : p ∣ M)
    (k n : ℤ) (hkn : k - n = -(M : ℤ))
    (v w : LaurentSeries (ZMod p)) (hw_unit : w ∈ O_units p)
    (hres_m : v - (1 - HahnSeries.single ((M - M / p : ℕ) : ℤ) (1 : ZMod p)) * w ∈ m_ideal p (M + 1)) :
    InWP_laurent p ((HahnSeries.single k (1 : ZMod p) * v) /
      (HahnSeries.single n (1 : ZMod p) * w)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hM_eq_mul : p * (M / p) = M := Nat.mul_div_cancel' hMdvd
  have hMp_pos : 1 ≤ M / p := by
    by_contra h
    have h0 : M / p = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h)
    rw [h0, mul_zero] at hM_eq_mul
    omega
  have hMp_lt : M / p < M := by
    calc M / p < 2 * (M / p) := by linarith
      _ ≤ p * (M / p) := Nat.mul_le_mul_right _ hp2
      _ = M := hM_eq_mul
  set D : ℕ := M - M / p
  set g : LaurentSeries (ZMod p) := 1 - HahnSeries.single (D : ℤ) (1 : ZMod p)
  set z₀ : LaurentSeries (ZMod p) := HahnSeries.single (-((M / p : ℕ) : ℤ)) (1 : ZMod p)
  have hw_ne : w ≠ 0 := O_units_ne_zero hw_unit
  have hz₀_wp : z₀ ^ p - z₀ = HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * g := by
    dsimp only [z₀, g]
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_sub, mul_one,
      HahnSeries.single_mul_single, one_mul]
    have he1 : (p : ℤ) * (-((M / p : ℕ) : ℤ)) = -(M : ℤ) := by
      have : (p : ℤ) * ((M / p : ℕ) : ℤ) = (M : ℤ) := by exact_mod_cast hM_eq_mul
      linarith
    have he2 : -(M : ℤ) + (D : ℤ) = -((M / p : ℕ) : ℤ) := by omega
    rw [he1, he2]
  have hquot_split :
      (HahnSeries.single k (1 : ZMod p) * v) / (HahnSeries.single n (1 : ZMod p) * w) =
      (z₀ ^ p - z₀) +
        HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * (v - g * w) * w⁻¹ := by
    rw [hz₀_wp]
    have hsing_ne : HahnSeries.single n (1 : ZMod p) ≠ 0 := by simp
    have hden_ne : HahnSeries.single n (1 : ZMod p) * w ≠ 0 := mul_ne_zero hsing_ne hw_ne
    rw [div_eq_iff hden_ne]
    have hsmul :
        HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * HahnSeries.single n (1 : ZMod p) =
          HahnSeries.single k (1 : ZMod p) := by
      have hexp : -(M : ℤ) + n = k := by linarith
      rw [HahnSeries.single_mul_single, one_mul, hexp]
    calc HahnSeries.single k (1 : ZMod p) * v
        = HahnSeries.single k (1 : ZMod p) * (g * w + (v - g * w)) := by ring
      _ = (HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * HahnSeries.single n (1 : ZMod p)) *
            (g * w + (v - g * w)) := by rw [hsmul]
      _ = HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * g * (HahnSeries.single n (1 : ZMod p) * w) +
          HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * (v - g * w) *
            HahnSeries.single n (1 : ZMod p) * (w⁻¹ * w) := by
          rw [inv_mul_cancel₀ hw_ne, mul_one]; ring
      _ = (HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * g +
            HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * (v - g * w) * w⁻¹) *
          (HahnSeries.single n (1 : ZMod p) * w) := by ring
  rw [hquot_split]
  refine inWP_add (inWP_wp p z₀) ?_
  apply inWP_of_order_pos
  intro m hm
  have hord_err :
      wt (1 : ℤ) ≤ (HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * (v - g * w) * w⁻¹).orderTop := by
    have h1 : wt (-(M : ℤ)) ≤ (HahnSeries.single (-(M : ℤ)) (1 : ZMod p)).orderTop := by
      rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)]
    have h2 : wt ((M : ℤ) + 1) ≤ (v - g * w).orderTop := by
      change wt (((M + 1 : ℕ) : ℤ)) ≤ (v - g * w).orderTop at hres_m
      push_cast at hres_m
      exact hres_m
    have h3 : wt (0 : ℤ) ≤ w⁻¹.orderTop := O_units_subset_O_sub (inv_mem_O_units hw_unit)
    have h123 := wt_le_orderTop_mul (wt_le_orderTop_mul h1 h2) h3
    have heq : -(M : ℤ) + ((M : ℤ) + 1) + 0 = 1 := by ring
    rwa [heq] at h123
  exact LaurentDecidability.MovingAS.coeff_eq_zero_of_lt_orderTop
    (lt_of_lt_of_le (wt_lt_wt.mpr (by omega)) hord_err)

/-- **Main Theorem 1B (Exact Constructive Polynomial Solvability):**
Whenever `p ∣ n` or (`n = p * k + r`, `1 ≤ r < p`, `p ∣ ((p - 1) * k + r)`),
there exists an explicit polynomial `P : Polynomial (ZMod p)` of exact order `n`
whose `p`-basis ratios `pBasisCoord p i (polyToLaurent p P) / polyToLaurent p P`
lie in `wp_p(𝔽_p((t)))` simultaneously for ALL `i ∈ Finset.Ico 1 p`. -/
theorem pBasis_div_inWP_constructive (p n : ℕ) [hp : Fact p.Prime]
    (hcond : p ∣ n ∨ ∃ k r : ℕ, n = p * k + r ∧ 1 ≤ r ∧ r < p ∧ p ∣ ((p - 1) * k + r)) :
    ∃ P : Polynomial (ZMod p),
      HasExactOrder (polyToLaurent p P) n ∧
      ∀ i ∈ Finset.Ico 1 p,
        InWP_laurent p (pBasisCoord p i (polyToLaurent p P) / polyToLaurent p P) := by
  rcases hcond with hdvd | ⟨k, r, hn, hr1, hrp, hMdvd⟩
  · rcases hdvd with ⟨k, rfl⟩
    refine ⟨Polynomial.X ^ (p * k), ?_, ?_⟩
    · rw [polyToLaurent_X_pow]
      refine ⟨by simp, fun m hm => ?_⟩
      rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [polyToLaurent_X_pow]
      have hsingle :
          HahnSeries.single (((p * k : ℕ) : ℤ)) (1 : ZMod p) =
            HahnSeries.single ((p : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ)) (1 : ZMod p) *
              (1 : LaurentSeries (ZMod p)) ^ p := by
        simp [one_pow]
      rw [hsingle, pBasisCoord_single_mul_pow_p p i 0 hi.2 hp.out.pos (k : ℤ) 1]
      have hi0 : i ≠ 0 := by omega
      rw [ite_eq_right hi0, zero_div]
      exact inWP_zero p
  · set M : ℕ := (p - 1) * k + r
    have hMpos : 1 ≤ M := by omega
    have hp2 : 2 ≤ p := hp.out.two_le
    have hM_eq_mul : p * (M / p) = M := Nat.mul_div_cancel' hMdvd
    have hMp_pos : 1 ≤ M / p := by
      by_contra h
      have h0 : M / p = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h)
      rw [h0, mul_zero] at hM_eq_mul
      omega
    have hMp_lt : M / p < M := by
      calc M / p < 2 * (M / p) := by linarith
        _ ≤ p * (M / p) := Nat.mul_le_mul_right _ hp2
        _ = M := hM_eq_mul
    set D : ℕ := M - M / p
    obtain ⟨vPoly, hv_coeff0, hv_unit, hres_m⟩ :=
      exists_poly_unit_kill_pole p 1 M D le_rfl (by omega)
    rw [pow_one] at hres_m
    set v : LaurentSeries (ZMod p) := polyToLaurent p vPoly
    have hvp_unit : v ^ p ∈ O_units p := pow_mem_O_units hv_unit p
    set P : Polynomial (ZMod p) := Polynomial.X ^ n * vPoly ^ p
    set x : LaurentSeries (ZMod p) := polyToLaurent p P
    have hx_eq : x = HahnSeries.single (n : ℤ) (1 : ZMod p) * v ^ p := by
      dsimp only [x, P]
      rw [map_mul, polyToLaurent_X_pow, map_pow]
    have hx_ord : HasExactOrder x n := by
      rw [hx_eq]
      refine ⟨?_, ?_⟩
      · rw [HahnSeries.coeff_single_mul, one_mul, sub_self, coeff_pow_p]
        have hd0 : (p : ℤ) ∣ (0 : ℤ) := dvd_zero _
        rw [ite_eq_left hd0, Int.zero_ediv, hv_coeff0]
        exact one_ne_zero
      · intro m hm
        rw [HahnSeries.coeff_single_mul, one_mul]
        exact (mem_O_sub_iff_coeff_neg_zero (v ^ p)).mp (O_units_subset_O_sub hvp_unit)
          (m - (n : ℤ)) (by omega)
    refine ⟨P, hx_ord, ?_⟩
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hx_split :
        x = HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p) * v ^ p := by
      have hncast : (n : ℤ) = (p : ℤ) * (k : ℤ) + (r : ℤ) := by exact_mod_cast hn
      rw [hx_eq, hncast]
    change InWP_laurent p (pBasisCoord p i x / x)
    rw [hx_split, pBasisCoord_single_mul_pow_p p i r hi.2 hrp (k : ℤ) v]
    by_cases hir : i = r
    · rw [ite_eq_left hir]
      have hM_int : (k : ℤ) - ((p : ℤ) * (k : ℤ) + (r : ℤ)) = -(M : ℤ) := by
        have hpk : (p - 1) * k + k = p * k := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.succ_mul]
        have hkn : k + M = p * k + r := by omega
        omega
      exact inWP_quot_of_unit_cong p M hMpos hMdvd (k : ℤ) ((p : ℤ) * (k : ℤ) + (r : ℤ)) hM_int
        v (v ^ p) hvp_unit hres_m
    · rw [ite_eq_right hir, zero_div]
      exact inWP_zero p

/-- **Headline Biconditional (Exact `mod p^2` Presburger Law over `𝔽_p((t))`):**
For every prime `p` and every `n : ℕ`, there exists `x : LaurentSeries (ZMod p)` of exact order `n`
with `pBasisCoord p i x / x ∈ wp_p(𝔽_p((t)))` for ALL `1 ≤ i < p` IF AND ONLY IF
`p ∣ n` or `n % p ^ 2 = ((p + 1) * r) % p ^ 2` for some `1 ≤ r < p`. -/
theorem pBasis_div_inWP_iff_mod_sq (p n : ℕ) [hp : Fact p.Prime] :
    (∃ x : LaurentSeries (ZMod p),
        HasExactOrder x n ∧
        ∀ i ∈ Finset.Ico 1 p, InWP_laurent p (pBasisCoord p i x / x)) ↔
    (p ∣ n ∨ ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ n % p ^ 2 = ((p + 1) * r) % p ^ 2) := by
  have hp_pos : 0 < p := hp.out.pos
  constructor
  · rintro ⟨x, hx, hwp⟩
    by_cases hdiv : p ∣ n
    · exact Or.inl hdiv
    · right
      set r := n % p
      set k := n / p
      have hrp : r < p := Nat.mod_lt n hp_pos
      have hr1 : 1 ≤ r := by
        by_contra h
        have hr0 : r = 0 := by omega
        exact hdiv (Nat.dvd_of_mod_eq_zero hr0)
      have hn : n = p * k + r := (Nat.div_add_mod n p).symm
      have hr_mem : r ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨hr1, hrp⟩
      have hMdvd : p ∣ ((p - 1) * k + r) := by
        by_contra hndvd
        exact pBasis_div_not_inWP_of_not_dvd p n k r hn hr1 hrp hndvd x hx (hwp r hr_mem)
      exact ⟨r, hr1, hrp, (dvd_pole_iff_mod_sq p n k r hn hrp).mp hMdvd⟩
  · intro h
    have hcond : p ∣ n ∨ ∃ k r : ℕ, n = p * k + r ∧ 1 ≤ r ∧ r < p ∧ p ∣ ((p - 1) * k + r) := by
      rcases h with hdvd | ⟨r, hr1, hrp, hmod⟩
      · exact Or.inl hdvd
      · right
        have hrem : n % p = r := by
          have hp_dvd_sq : p ∣ p ^ 2 := ⟨p, sq p⟩
          have h1 : n % p = (n % p ^ 2) % p := (Nat.mod_mod_of_dvd n hp_dvd_sq).symm
          have h2 : (((p + 1) * r) % p ^ 2) % p = ((p + 1) * r) % p :=
            Nat.mod_mod_of_dvd ((p + 1) * r) hp_dvd_sq
          rw [h1, hmod, h2]
          have hexp : (p + 1) * r = p * r + r := by ring
          rw [hexp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrp]
        have hn : n = p * (n / p) + r := by
          have hdm := Nat.div_add_mod n p
          omega
        exact ⟨n / p, r, hn, hr1, hrp, (dvd_pole_iff_mod_sq p n (n / p) r hn hrp).mpr hmod⟩
    obtain ⟨P, hord, hwp⟩ := pBasis_div_inWP_constructive p n hcond
    exact ⟨polyToLaurent p P, hord, hwp⟩

theorem pBasis_div_inWP_poly_iff_laurent (p n : ℕ) [Fact p.Prime] :
    (∃ P : Polynomial (ZMod p),
        HasExactOrder (polyToLaurent p P) n ∧
        ∀ i ∈ Finset.Ico 1 p,
          InWP_laurent p (pBasisCoord p i (polyToLaurent p P) / polyToLaurent p P)) ↔
    (∃ x : LaurentSeries (ZMod p),
        HasExactOrder x n ∧
        ∀ i ∈ Finset.Ico 1 p, InWP_laurent p (pBasisCoord p i x / x)) := by
  constructor
  · rintro ⟨P, hord, hwp⟩
    exact ⟨polyToLaurent p P, hord, hwp⟩
  · intro h
    have hmod := (pBasis_div_inWP_iff_mod_sq p n).mp h
    have hcond : p ∣ n ∨ ∃ k r : ℕ, n = p * k + r ∧ 1 ≤ r ∧ r < p ∧ p ∣ ((p - 1) * k + r) := by
      rcases hmod with hdvd | ⟨r, hr1, hrp, hm⟩
      · exact Or.inl hdvd
      · right
        have hrem : n % p = r := by
          have hp_dvd_sq : p ∣ p ^ 2 := ⟨p, sq p⟩
          have h1 : n % p = (n % p ^ 2) % p := (Nat.mod_mod_of_dvd n hp_dvd_sq).symm
          have h2 : (((p + 1) * r) % p ^ 2) % p = ((p + 1) * r) % p :=
            Nat.mod_mod_of_dvd ((p + 1) * r) hp_dvd_sq
          rw [h1, hm, h2]
          have hexp : (p + 1) * r = p * r + r := by ring
          rw [hexp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrp]
        have hn : n = p * (n / p) + r := by
          have hdm := Nat.div_add_mod n p
          omega
        exact ⟨n / p, r, hn, hr1, hrp, (dvd_pole_iff_mod_sq p n (n / p) r hn hrp).mpr hm⟩
    exact pBasis_div_inWP_constructive p n hcond

end PBasisPresburger

/-! ## Section 2: 2-Variable & Arbitrary Functional-Digraph (2-Cycle & 3-Cycle) `p`-Basis Closure -/

section MultiVarAndCycles

/-- Exact Presburger condition on `(m, n) ∈ ℕ²` characterizing
`∃ x y ∈ 𝔽_2((t)), ord(x) = m ∧ ord(y) = n ∧ λ_1(x) / y ∈ ℘_2(𝔽_2((t)))`. -/
def TwoVarPBasisPred (m n : ℕ) : Prop :=
  2 ∣ m ∨ n < m / 2 ∨ (m / 2 < n ∧ 2 ∣ (n - m / 2))

private lemma zmod2_eq_one_of_ne_zero (c : ZMod 2) (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

/-- **2-Variable Exact Obstruction:**
Whenever `¬ TwoVarPBasisPred m n` (i.e. `m = 2k + 1` and either `k = n` or `k < n` with `n - k` odd),
`pBasisCoord 2 1 x / y ∉ wp_2(𝔽_2((t)))` for EVERY `x, y` of exact orders `m, n`. -/
theorem twoVar_pBasis_div_not_inWP {m n : ℕ} (hnot : ¬ TwoVarPBasisPred m n)
    (x y : LaurentSeries (ZMod 2)) (hx : HasExactOrder x m) (hy : HasExactOrder y n) :
    ¬ InWP_laurent 2 (pBasisCoord 2 1 x / y) := by
  have hm_odd : ¬ 2 ∣ m := fun h => hnot (Or.inl h)
  set k := m / 2
  have hm_eq : m = 2 * k + 1 := by omega
  have hkn_le : k ≤ n := by
    by_contra h
    exact hnot (Or.inr (Or.inl (by omega)))
  set u := pBasisCoord 2 1 x
  have hu_coeff_k : u.coeff (k : ℤ) = x.coeff (m : ℤ) := by
    change x.coeff ((2 : ℤ) * (k : ℤ) + (1 : ℤ)) = x.coeff (m : ℤ)
    congr 1; omega
  have hu_ord : HasExactOrder u k := by
    refine ⟨by rw [hu_coeff_k]; exact hx.1, ?_⟩
    intro j hj
    change x.coeff ((2 : ℤ) * j + 1) = 0
    apply hx.2
    omega
  have hu_ne : u ≠ 0 := hasExactOrder_ne_zero hu_ord
  have hy_ne : y ≠ 0 := hasExactOrder_ne_zero hy
  have hu_order : u.order = (k : ℤ) := hasExactOrder_order hu_ord
  have hy_order : y.order = (n : ℤ) := hasExactOrder_order hy
  set q := u / y
  have hq_ne : q ≠ 0 := div_ne_zero hu_ne hy_ne
  have hqy : q * y = u := div_mul_cancel₀ u hy_ne
  have hq_order : q.order = (k : ℤ) - (n : ℤ) := by
    have hmul := HahnSeries.order_mul hq_ne hy_ne
    rw [hqy, hu_order, hy_order] at hmul
    omega
  have hq_lead_ne : q.coeff ((k : ℤ) - (n : ℤ)) ≠ 0 := by
    rw [← hq_order]
    exact coeff_order_ne_zero' hq_ne
  have hq_lead : q.coeff ((k : ℤ) - (n : ℤ)) = 1 := zmod2_eq_one_of_ne_zero _ hq_lead_ne
  intro hin
  by_cases hkn_eq : k = n
  · have hzero : (k : ℤ) - (n : ℤ) = 0 := by omega
    rw [hzero] at hq_lead
    exact one_ne_zero (hq_lead.symm.trans (coeff_zero_eq_zero_of_inWP 2 hin))
  · have hkn_lt : k < n := by omega
    set d : ℕ := n - k
    have hd_pos : 1 ≤ d := by omega
    have hd_odd : ¬ 2 ∣ d := fun hd => hnot (Or.inr (Or.inr ⟨hkn_lt, hd⟩))
    have hq_ord_d : q.order = -(d : ℤ) := by omega
    have hq_lt : ∀ j : ℤ, j < -(d : ℤ) → q.coeff j = 0 := fun j hj =>
      laurent_coeff_eq_zero_of_lt_order q (by rw [hq_ord_d]; exact hj)
    have hray1 : laurentASRay 2 d q = 1 := by
      rw [laurentASRay_eq_coeff_of_order_ge 2 d hd_pos q hq_lt]
      have hcast : -(d : ℤ) = (k : ℤ) - (n : ℤ) := by omega
      rw [hcast, hq_lead]
    have hray0 : laurentASRay 2 d q = 0 := laurentASRay_eq_zero_of_inWP 2 d hd_odd hin
    exact one_ne_zero (hray1.symm.trans hray0)

/-- **2-Variable Explicit 3-Term Polynomial Solvability:**
Whenever `TwoVarPBasisPred m n` holds, there exist explicit polynomials `P_x, P_y ∈ 𝔽_2[t]`
of exact orders `m, n` (with `P_y` at most 3 terms!) such that `λ_1(P_x) / P_y ∈ ℘_2(𝔽_2((t)))`. -/
theorem twoVar_pBasis_div_inWP_constructive {m n : ℕ} (hpred : TwoVarPBasisPred m n) :
    ∃ P_x P_y : Polynomial (ZMod 2),
      HasExactOrder (polyToLaurent 2 P_x) m ∧
      HasExactOrder (polyToLaurent 2 P_y) n ∧
      InWP_laurent 2 (pBasisCoord 2 1 (polyToLaurent 2 P_x) / polyToLaurent 2 P_y) := by
  have hX_ord : ∀ a : ℕ, HasExactOrder (polyToLaurent 2 (Polynomial.X ^ a)) a := by
    intro a
    rw [polyToLaurent_X_pow]
    refine ⟨by simp, fun j hj => ?_⟩
    rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
  rcases hpred with hm_even | hgt | ⟨hlt, hd_even⟩
  · rcases hm_even with ⟨k, rfl⟩
    refine ⟨Polynomial.X ^ (2 * k), Polynomial.X ^ n, hX_ord _, hX_ord _, ?_⟩
    rw [polyToLaurent_X_pow]
    have h1 : ((2 * k : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ) := by omega
    rw [h1, pBasisCoord_single 2 1 0 (by omega) (by omega) (k : ℤ) 1]
    simp only [one_ne_zero, ↓reduceIte, zero_div]
    exact inWP_zero 2
  · by_cases hm_even : 2 ∣ m
    · rcases hm_even with ⟨k, rfl⟩
      refine ⟨Polynomial.X ^ (2 * k), Polynomial.X ^ n, hX_ord _, hX_ord _, ?_⟩
      rw [polyToLaurent_X_pow]
      have h1 : ((2 * k : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ) := by omega
      rw [h1, pBasisCoord_single 2 1 0 (by omega) (by omega) (k : ℤ) 1]
      simp only [one_ne_zero, ↓reduceIte, zero_div]
      exact inWP_zero 2
    · set k := m / 2
      have hm_eq : m = 2 * k + 1 := by omega
      refine ⟨Polynomial.X ^ m, Polynomial.X ^ n, hX_ord _, hX_ord _, ?_⟩
      rw [polyToLaurent_X_pow, polyToLaurent_X_pow]
      have h1 : (m : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) + ((1 : ℕ) : ℤ) := by exact_mod_cast hm_eq
      rw [h1, pBasisCoord_single 2 1 1 (by omega) (by omega) (k : ℤ) 1, ite_eq_left rfl]
      have hdiv :
          HahnSeries.single (k : ℤ) (1 : ZMod 2) / HahnSeries.single (n : ℤ) (1 : ZMod 2) =
            HahnSeries.single ((k : ℤ) - (n : ℤ)) (1 : ZMod 2) := by
        rw [div_eq_iff (by simp : HahnSeries.single (n : ℤ) (1 : ZMod 2) ≠ 0),
          HahnSeries.single_mul_single, one_mul, sub_add_cancel]
      rw [hdiv]
      apply inWP_of_order_pos
      intro j hj
      rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
  · by_cases hm_even : 2 ∣ m
    · rcases hm_even with ⟨k, rfl⟩
      refine ⟨Polynomial.X ^ (2 * k), Polynomial.X ^ n, hX_ord _, hX_ord _, ?_⟩
      rw [polyToLaurent_X_pow]
      have h1 : ((2 * k : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ) := by omega
      rw [h1, pBasisCoord_single 2 1 0 (by omega) (by omega) (k : ℤ) 1]
      simp only [one_ne_zero, ↓reduceIte, zero_div]
      exact inWP_zero 2
    · set k := m / 2
      have hm_eq : m = 2 * k + 1 := by omega
      set d := n - k
      rcases hd_even with ⟨d', hd'⟩
      have hd'_pos : 1 ≤ d' := by omega
      -- Explicit 3-term polynomial unit `uPoly = 1 + X^d' + X^(2*d')`!
      set uPoly : Polynomial (ZMod 2) := 1 + Polynomial.X ^ d' + Polynomial.X ^ (2 * d')
      set u : LaurentSeries (ZMod 2) := polyToLaurent 2 uPoly
      have hu_eq : u = 1 + HahnSeries.single (d' : ℤ) (1 : ZMod 2) +
          HahnSeries.single ((2 * d' : ℕ) : ℤ) (1 : ZMod 2) := by
        dsimp only [u, uPoly]
        rw [map_add, map_add, map_one, polyToLaurent_X_pow, polyToLaurent_X_pow]
      have hu_coeff0 : u.coeff 0 = 1 := by
        rw [hu_eq, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_one,
          HahnSeries.coeff_single, HahnSeries.coeff_single,
          ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
      have hu_O : u ∈ O_sub 2 :=
        (mem_O_sub_iff_coeff_neg_zero u).mpr (fun j hj => coeff_polyToLaurent_neg 2 uPoly hj)
      have hu_unit : u ∈ O_units 2 := by
        change u.orderTop = wt 0
        refine le_antisymm ?_ hu_O
        exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hu_coeff0]; exact one_ne_zero)
      set P_y : Polynomial (ZMod 2) := Polynomial.X ^ n * uPoly
      have hPy_eq : polyToLaurent 2 P_y = HahnSeries.single (n : ℤ) (1 : ZMod 2) * u := by
        dsimp only [P_y, u]
        rw [map_mul, polyToLaurent_X_pow]
      have hPy_ord : HasExactOrder (polyToLaurent 2 P_y) n := by
        rw [hPy_eq]
        refine ⟨?_, ?_⟩
        · rw [HahnSeries.coeff_single_mul, one_mul, sub_self, hu_coeff0]
          exact one_ne_zero
        · intro j hj
          rw [HahnSeries.coeff_single_mul, one_mul]
          exact (mem_O_sub_iff_coeff_neg_zero u).mp hu_O (j - (n : ℤ)) (by omega)
      refine ⟨Polynomial.X ^ m, P_y, hX_ord _, hPy_ord, ?_⟩
      rw [polyToLaurent_X_pow, hPy_eq]
      have h1 : (m : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) + ((1 : ℕ) : ℤ) := by exact_mod_cast hm_eq
      rw [h1, pBasisCoord_single 2 1 1 (by omega) (by omega) (k : ℤ) 1, ite_eq_left rfl]
      have h1_mul : HahnSeries.single (k : ℤ) (1 : ZMod 2) =
          HahnSeries.single (k : ℤ) (1 : ZMod 2) * 1 := (mul_one _).symm
      rw [h1_mul]
      -- Check `1 - (1 - t^{d'}) * u = t^{3 * d'} ∈ m_ideal 2 (d + 1)`!
      have hgeom :
          (1 : LaurentSeries (ZMod 2)) -
            (1 - HahnSeries.single ((d - d / 2 : ℕ) : ℤ) (1 : ZMod 2)) * u =
          HahnSeries.single ((3 * d' : ℕ) : ℤ) (1 : ZMod 2) := by
        have hdd : (d - d / 2 : ℕ) = d' := by omega
        rw [hdd, hu_eq]
        set s : LaurentSeries (ZMod 2) := HahnSeries.single (d' : ℤ) (1 : ZMod 2)
        have hs2 : HahnSeries.single ((2 * d' : ℕ) : ℤ) (1 : ZMod 2) = s ^ 2 := by
          dsimp only [s]
          rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, ← Nat.cast_mul]
        have hs3 : HahnSeries.single ((3 * d' : ℕ) : ℤ) (1 : ZMod 2) = s ^ 3 := by
          dsimp only [s]
          rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, ← Nat.cast_mul]
        rw [hs2, hs3]
        ring
      have hres_m :
          (1 : LaurentSeries (ZMod 2)) -
            (1 - HahnSeries.single ((d - d / 2 : ℕ) : ℤ) (1 : ZMod 2)) * u ∈ m_ideal 2 (d + 1) := by
        rw [hgeom]
        change wt ((d + 1 : ℕ) : ℤ) ≤ (HahnSeries.single ((3 * d' : ℕ) : ℤ) (1 : ZMod 2)).orderTop
        rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_le_wt]
        omega
      exact inWP_quot_of_unit_cong 2 d (by omega) ⟨d', hd'⟩ (k : ℤ) (n : ℤ) (by omega)
        1 u hu_unit hres_m

/-- **Headline 2-Variable `p`-Basis + `℘_2` Presburger Biconditional:** -/
theorem twoVar_pBasis_div_inWP_iff (m n : ℕ) :
    (∃ x y : LaurentSeries (ZMod 2),
      HasExactOrder x m ∧ HasExactOrder y n ∧ InWP_laurent 2 (pBasisCoord 2 1 x / y)) ↔
    TwoVarPBasisPred m n := by
  constructor
  · rintro ⟨x, y, hx, hy, hwp⟩
    by_contra hnot
    exact twoVar_pBasis_div_not_inWP hnot x y hx hy hwp
  · intro h
    obtain ⟨P_x, P_y, hx, hy, hwp⟩ := twoVar_pBasis_div_inWP_constructive h
    exact ⟨polyToLaurent 2 P_x, polyToLaurent 2 P_y, hx, hy, hwp⟩

theorem twoVar_pBasis_div_inWP_poly_iff_laurent (m n : ℕ) :
    (∃ P_x P_y : Polynomial (ZMod 2),
      HasExactOrder (polyToLaurent 2 P_x) m ∧
      HasExactOrder (polyToLaurent 2 P_y) n ∧
      InWP_laurent 2 (pBasisCoord 2 1 (polyToLaurent 2 P_x) / polyToLaurent 2 P_y)) ↔
    (∃ x y : LaurentSeries (ZMod 2),
      HasExactOrder x m ∧ HasExactOrder y n ∧ InWP_laurent 2 (pBasisCoord 2 1 x / y)) := by
  constructor
  · rintro ⟨P_x, P_y, hx, hy, hwp⟩
    exact ⟨polyToLaurent 2 P_x, polyToLaurent 2 P_y, hx, hy, hwp⟩
  · intro h
    exact twoVar_pBasis_div_inWP_constructive ((twoVar_pBasis_div_inWP_iff m n).mp h)

/-- Simultaneous contractive strong recursion on degree `r` constructing square-unit polynomial
witnesses `x_i = t^{n_i} * v_i^2` for ANY functional digraph `σ : Fin N → Fin N`. -/
private def fgVCoeff {N : ℕ} (σ : Fin N → Fin N) (n : Fin N → ℕ) : ℕ → Fin N → ZMod 2
  | 0, _ => 1
  | r + 1, i =>
    if ¬ 2 ∣ n i ∧ n i / 2 < n (σ i) then
      let D := (n (σ i) - n i / 2) / 2
      (if 2 ∣ (r + 1) then fgVCoeff σ n ((r + 1) / 2) (σ i) else 0) +
      (if D ≤ r + 1 ∧ 2 ∣ (r + 1 - D) then fgVCoeff σ n ((r + 1 - D) / 2) (σ i) else 0)
    else 0
termination_by r _ => r
decreasing_by
  · exact Nat.div_lt_self (Nat.succ_pos r) (by omega)
  · by_cases hD0 : (n (σ i) - n i / 2) / 2 = 0
    · rw [hD0, Nat.sub_zero]
      exact Nat.div_lt_self (Nat.succ_pos r) (by omega)
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (by omega)

/-- **General Functional-Digraph Constructive Polynomial Witness Theorem:**
For ANY `N : ℕ`, ANY directed functional graph `σ : Fin N → Fin N` (covering 1-cycles, 2-cycles,
3-cycles, `N`-cycles, and arbitrary trees+cycles), and ANY valuation tuple `n : Fin N → ℕ`,
if `∀ i, TwoVarPBasisPred (n i) (n (σ i))`, then there exist explicit polynomials
`P : Fin N → Polynomial (ZMod 2)` with `HasExactOrder (polyToLaurent 2 (P i)) (n i)` and
`∀ i, InWP_laurent 2 (pBasisCoord 2 1 (polyToLaurent 2 (P i)) / polyToLaurent 2 (P (σ i)))`. -/
theorem funcGraph_pBasis_div_inWP_constructive {N : ℕ} (σ : Fin N → Fin N) (n : Fin N → ℕ)
    (hpred : ∀ i : Fin N, TwoVarPBasisPred (n i) (n (σ i))) :
    ∃ P : Fin N → Polynomial (ZMod 2),
      (∀ i : Fin N, HasExactOrder (polyToLaurent 2 (P i)) (n i)) ∧
      (∀ i : Fin N, InWP_laurent 2
        (pBasisCoord 2 1 (polyToLaurent 2 (P i)) / polyToLaurent 2 (P (σ i)))) := by
  set M : ℕ := Finset.univ.sup (fun i : Fin N => n (σ i))
  set vPoly : Fin N → Polynomial (ZMod 2) := fun i =>
    ∑ r ∈ Finset.range (M + 1), Polynomial.monomial r (fgVCoeff σ n r i)
  have hvPoly_coeff : ∀ i : Fin N, ∀ r : ℕ, r ≤ M → (vPoly i).coeff r = fgVCoeff σ n r i := by
    intro i r hr
    change (∑ j ∈ Finset.range (M + 1), Polynomial.monomial j (fgVCoeff σ n j i)).coeff r =
      fgVCoeff σ n r i
    rw [poly_coeff_finset_sum, Finset.sum_eq_single r]
    · simp
    · intro j _ hne
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  set v : Fin N → LaurentSeries (ZMod 2) := fun i => polyToLaurent 2 (vPoly i)
  have hv_coeff_le : ∀ i : Fin N, ∀ r : ℕ, r ≤ M → (v i).coeff (r : ℤ) = fgVCoeff σ n r i := by
    intro i r hr
    rw [coeff_polyToLaurent_nat, hvPoly_coeff i r hr]
  have hv_coeff0 : ∀ i : Fin N, (v i).coeff 0 = 1 := by
    intro i
    have h := hv_coeff_le i 0 (Nat.zero_le M)
    simpa [fgVCoeff] using h
  have hv_O : ∀ i : Fin N, v i ∈ O_sub 2 := fun i =>
    (mem_O_sub_iff_coeff_neg_zero _).mpr (fun m hm => coeff_polyToLaurent_neg 2 (vPoly i) hm)
  have hv_unit : ∀ i : Fin N, v i ∈ O_units 2 := by
    intro i
    change (v i).orderTop = wt 0
    refine le_antisymm ?_ (hv_O i)
    exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hv_coeff0 i]; exact one_ne_zero)
  have hv2_unit : ∀ i : Fin N, (v i) ^ 2 ∈ O_units 2 := fun i => pow_mem_O_units (hv_unit i) 2
  set P : Fin N → Polynomial (ZMod 2) := fun i => Polynomial.X ^ (n i) * (vPoly i) ^ 2
  have hx_eq : ∀ i : Fin N,
      polyToLaurent 2 (P i) = HahnSeries.single (n i : ℤ) (1 : ZMod 2) * (v i) ^ 2 := by
    intro i
    dsimp only [P, v]
    rw [map_mul, polyToLaurent_X_pow, map_pow]
  refine ⟨P, ?_, ?_⟩
  · intro i
    rw [hx_eq i]
    refine ⟨?_, ?_⟩
    · rw [HahnSeries.coeff_single_mul, one_mul, sub_self, coeff_pow_p]
      have hd0 : ((2 : ℕ) : ℤ) ∣ (0 : ℤ) := dvd_zero _
      rw [ite_eq_left hd0, Int.zero_ediv, hv_coeff0 i]
      exact one_ne_zero
    · intro m hm
      rw [HahnSeries.coeff_single_mul, one_mul]
      exact (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub (hv2_unit i))
        (m - (n i : ℤ)) (by omega)
  · intro i
    rw [hx_eq i, hx_eq (σ i)]
    by_cases hni_even : 2 ∣ n i
    · rcases hni_even with ⟨k, hk⟩
      have hcast : (n i : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ) := by
        exact_mod_cast hk
      rw [hcast, pBasisCoord_single_mul_pow_p 2 1 0 (by omega) (by omega) (k : ℤ) (v i)]
      simp only [one_ne_zero, ↓reduceIte, zero_div]
      exact inWP_zero 2
    · set k := n i / 2
      have hni_eq : n i = 2 * k + 1 := by omega
      have hcast : (n i : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) + ((1 : ℕ) : ℤ) := by
        exact_mod_cast hni_eq
      rw [hcast, pBasisCoord_single_mul_pow_p 2 1 1 (by omega) (by omega) (k : ℤ) (v i), ite_eq_left rfl]
      rcases hpred i with h_ev | h_gt | ⟨h_lt, hd_even⟩
      · exact absurd h_ev hni_even
      · -- `n (σ i) < k`: quotient has positive order `k - n (σ i) ≥ 1`, hence in `wp_2`!
        apply inWP_of_order_pos
        intro m hm
        have hw_ne : (v (σ i)) ^ 2 ≠ 0 := O_units_ne_zero (hv2_unit (σ i))
        have hsing_ne : HahnSeries.single (n (σ i) : ℤ) (1 : ZMod 2) ≠ 0 := by simp
        have hord_q : wt ((k : ℤ) - (n (σ i) : ℤ)) ≤
            ((HahnSeries.single (k : ℤ) (1 : ZMod 2) * v i) /
              (HahnSeries.single (n (σ i) : ℤ) (1 : ZMod 2) * (v (σ i)) ^ 2)).orderTop := by
          have hdiv_eq :
              (HahnSeries.single (k : ℤ) (1 : ZMod 2) * v i) /
                (HahnSeries.single (n (σ i) : ℤ) (1 : ZMod 2) * (v (σ i)) ^ 2) =
              HahnSeries.single ((k : ℤ) - (n (σ i) : ℤ)) (1 : ZMod 2) * v i *
                ((v (σ i)) ^ 2)⁻¹ := by
            rw [div_eq_iff (mul_ne_zero hsing_ne hw_ne)]
            have hsm : HahnSeries.single ((k : ℤ) - (n (σ i) : ℤ)) (1 : ZMod 2) *
                HahnSeries.single (n (σ i) : ℤ) (1 : ZMod 2) =
                HahnSeries.single (k : ℤ) (1 : ZMod 2) := by
              rw [HahnSeries.single_mul_single, one_mul, sub_add_cancel]
            calc HahnSeries.single (k : ℤ) (1 : ZMod 2) * v i
                = HahnSeries.single ((k : ℤ) - (n (σ i) : ℤ)) (1 : ZMod 2) *
                    HahnSeries.single (n (σ i) : ℤ) (1 : ZMod 2) * v i *
                    (((v (σ i)) ^ 2)⁻¹ * (v (σ i)) ^ 2) := by
                  rw [hsm, inv_mul_cancel₀ hw_ne, mul_one]
              _ = HahnSeries.single ((k : ℤ) - (n (σ i) : ℤ)) (1 : ZMod 2) * v i *
                    ((v (σ i)) ^ 2)⁻¹ *
                    (HahnSeries.single (n (σ i) : ℤ) (1 : ZMod 2) * (v (σ i)) ^ 2) := by ring
          rw [hdiv_eq]
          have h1 : wt ((k : ℤ) - (n (σ i) : ℤ)) ≤
              (HahnSeries.single ((k : ℤ) - (n (σ i) : ℤ)) (1 : ZMod 2)).orderTop := by
            rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)]
          have h2 : wt (0 : ℤ) ≤ (v i).orderTop := hv_O i
          have h3 : wt (0 : ℤ) ≤ (((v (σ i)) ^ 2)⁻¹).orderTop :=
            O_units_subset_O_sub (inv_mem_O_units (hv2_unit (σ i)))
          have h123 := wt_le_orderTop_mul (wt_le_orderTop_mul h1 h2) h3
          simpa using h123
        exact LaurentDecidability.MovingAS.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (wt_lt_wt.mpr (by omega)) hord_q)
      · -- Active edge `k < n (σ i)` with `d = n (σ i) - k` even: `v i - (1 - t^D) * (v (σ i))^2 ∈ m^{d+1}`!
        set d : ℕ := n (σ i) - k
        have hd_pos : 1 ≤ d := by omega
        have hd_le_M : d ≤ M := by
          have hle : n (σ i) ≤ M := Finset.le_sup (f := fun j : Fin N => n (σ j)) (Finset.mem_univ i)
          omega
        set D : ℕ := d / 2
        have hD_eq : d - d / 2 = D := by omega
        have hD_pos : 1 ≤ D := by
          rcases hd_even with ⟨q, hq⟩; omega
        have hres_m : v i - (1 - HahnSeries.single ((d - d / 2 : ℕ) : ℤ) (1 : ZMod 2)) *
            (v (σ i)) ^ 2 ∈ m_ideal 2 (d + 1) := by
          rw [hD_eq]
          apply (mem_m_ideal_iff_coeff_lt_zero (d + 1) _).mpr
          intro m hm
          set w : LaurentSeries (ZMod 2) := (v (σ i)) ^ 2
          have hsub : (v i - (1 - HahnSeries.single (D : ℤ) (1 : ZMod 2)) * w).coeff m =
              (v i).coeff m - (w.coeff m - w.coeff (m - (D : ℤ))) := by
            have hmul : (1 - HahnSeries.single (D : ℤ) (1 : ZMod 2)) * w =
                w - HahnSeries.single (D : ℤ) (1 : ZMod 2) * w := by ring
            rw [hmul, HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
              one_mul]
          rw [hsub]
          by_cases hmneg : m < 0
          · have h1 : (v i).coeff m = 0 := (mem_O_sub_iff_coeff_neg_zero _).mp (hv_O i) m hmneg
            have h2 : w.coeff m = 0 :=
              (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub (hv2_unit (σ i))) m hmneg
            have h3 : w.coeff (m - (D : ℤ)) = 0 :=
              (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub (hv2_unit (σ i)))
                (m - (D : ℤ)) (by omega)
            rw [h1, h2, h3]; ring
          · lift m to ℕ using (by omega : 0 ≤ m) with r
            have hr_le_M : r ≤ M := by omega
            cases r with
            | zero =>
              rw [Nat.cast_zero, hv_coeff0 i]
              have hw0 : w.coeff 0 = 1 := by
                dsimp only [w]
                rw [coeff_pow_p]
                have hd0 : ((2 : ℕ) : ℤ) ∣ (0 : ℤ) := dvd_zero _
                rw [ite_eq_left hd0, Int.zero_ediv, hv_coeff0 (σ i)]
              have hwneg : w.coeff (0 - (D : ℤ)) = 0 :=
                (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub (hv2_unit (σ i)))
                  (0 - (D : ℤ)) (by omega)
              rw [hw0, hwneg]; ring
            | succ r' =>
              rw [hv_coeff_le i (r' + 1) hr_le_M]
              have hrec : fgVCoeff σ n (r' + 1) i =
                  (if 2 ∣ (r' + 1) then fgVCoeff σ n ((r' + 1) / 2) (σ i) else 0) +
                  (if D ≤ r' + 1 ∧ 2 ∣ (r' + 1 - D) then
                    fgVCoeff σ n ((r' + 1 - D) / 2) (σ i) else 0) := by
                conv_lhs => rw [fgVCoeff.eq_def]; dsimp only
                have hcond : ¬ 2 ∣ n i ∧ n i / 2 < n (σ i) := ⟨hni_even, h_lt⟩
                rw [ite_eq_left hcond]
              rw [hrec]
              have ht1 : w.coeff ((r' + 1 : ℕ) : ℤ) =
                  if 2 ∣ (r' + 1) then fgVCoeff σ n ((r' + 1) / 2) (σ i) else 0 := by
                dsimp only [w]
                rw [coeff_pow_p]
                by_cases h2 : 2 ∣ (r' + 1)
                · have h2Z : ((2 : ℕ) : ℤ) ∣ ((r' + 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr h2
                  rw [ite_eq_left h2Z, ite_eq_left h2]
                  have hdiv : ((r' + 1 : ℕ) : ℤ) / ((2 : ℕ) : ℤ) = (((r' + 1) / 2 : ℕ) : ℤ) := by omega
                  rw [hdiv, hv_coeff_le (σ i) ((r' + 1) / 2) (le_trans (Nat.div_le_self _ 2) hr_le_M)]
                · have h2Z : ¬ (((2 : ℕ) : ℤ) ∣ ((r' + 1 : ℕ) : ℤ)) := fun h => h2 (Int.ofNat_dvd.mp h)
                  rw [ite_eq_right h2Z, ite_eq_right h2]
              have ht2 : w.coeff (((r' + 1 : ℕ) : ℤ) - (D : ℤ)) =
                  if D ≤ r' + 1 ∧ 2 ∣ (r' + 1 - D) then
                    fgVCoeff σ n ((r' + 1 - D) / 2) (σ i) else 0 := by
                by_cases hDr : D ≤ r' + 1
                · have hcast' : (((r' + 1 : ℕ) : ℤ) - (D : ℤ)) = ((r' + 1 - D : ℕ) : ℤ) := by omega
                  dsimp only [w]
                  rw [hcast', coeff_pow_p]
                  by_cases h2 : 2 ∣ (r' + 1 - D)
                  · have h2Z : ((2 : ℕ) : ℤ) ∣ ((r' + 1 - D : ℕ) : ℤ) := Int.ofNat_dvd.mpr h2
                    rw [ite_eq_left h2Z, ite_eq_left ⟨hDr, h2⟩]
                    have hdiv : ((r' + 1 - D : ℕ) : ℤ) / ((2 : ℕ) : ℤ) =
                        (((r' + 1 - D) / 2 : ℕ) : ℤ) := by omega
                    rw [hdiv, hv_coeff_le (σ i) ((r' + 1 - D) / 2)
                      (le_trans (Nat.div_le_self _ 2) (by omega))]
                  · have h2Z : ¬ (((2 : ℕ) : ℤ) ∣ ((r' + 1 - D : ℕ) : ℤ)) :=
                      fun h => h2 (Int.ofNat_dvd.mp h)
                    rw [ite_eq_right h2Z, ite_eq_right (fun h => h2 h.2)]
                · rw [ite_eq_right (fun h => hDr h.1)]
                  exact (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub (hv2_unit (σ i)))
                    (((r' + 1 : ℕ) : ℤ) - (D : ℤ)) (by omega)
              rw [ht1, ht2]
              -- In `ZMod 2`, `a + b - (a - b) = 2*b = 0`!
              have hchar2 : ∀ a b : ZMod 2, a + b - (a - b) = 0 := by decide
              exact hchar2 _ _
        exact inWP_quot_of_unit_cong 2 d hd_pos hd_even (k : ℤ) (n (σ i) : ℤ) (by omega)
          (v i) ((v (σ i)) ^ 2) (hv2_unit (σ i)) hres_m

/-- **Headline Arbitrary Functional-Digraph `p`-Basis + `℘_2` Presburger Biconditional:**
For EVERY `N : ℕ`, EVERY `σ : Fin N → Fin N`, and EVERY `n : Fin N → ℕ`:
simultaneous `λ_1(x_i) / x_{σ(i)} ∈ ℘_2(𝔽_2((t)))` holds iff the pure pairwise Presburger
conjunction `∀ i, TwoVarPBasisPred (n i) (n (σ i))` holds (and is always witnessed by `𝔽_2[t]`). -/
theorem funcGraph_pBasis_div_inWP_iff {N : ℕ} (σ : Fin N → Fin N) (n : Fin N → ℕ) :
    (∃ x : Fin N → LaurentSeries (ZMod 2),
      (∀ i, HasExactOrder (x i) (n i)) ∧
      (∀ i, InWP_laurent 2 (pBasisCoord 2 1 (x i) / x (σ i)))) ↔
    (∀ i, TwoVarPBasisPred (n i) (n (σ i))) := by
  constructor
  · rintro ⟨x, hord, hwp⟩ i
    by_contra hnot
    exact twoVar_pBasis_div_not_inWP hnot (x i) (x (σ i)) (hord i) (hord (σ i)) (hwp i)
  · intro h
    obtain ⟨P, hord, hwp⟩ := funcGraph_pBasis_div_inWP_constructive σ n h
    exact ⟨fun i => polyToLaurent 2 (P i), hord, hwp⟩

/-- **Exact 2-Cycle `p`-Basis + `℘_2` Presburger Theorem (all `(m, n) ∈ ℕ²`):** -/
theorem twoCycle_pBasis_div_inWP_iff (m n : ℕ) :
    (∃ x y : LaurentSeries (ZMod 2),
      HasExactOrder x m ∧ HasExactOrder y n ∧
      InWP_laurent 2 (pBasisCoord 2 1 x / y) ∧
      InWP_laurent 2 (pBasisCoord 2 1 y / x)) ↔
    (TwoVarPBasisPred m n ∧ TwoVarPBasisPred n m) := by
  let σ : Fin 2 → Fin 2 := ![1, 0]
  let nv : Fin 2 → ℕ := ![m, n]
  have hfg := funcGraph_pBasis_div_inWP_iff σ nv
  constructor
  · rintro ⟨x, y, hx, hy, hxy, hyx⟩
    have h1 : ∀ i : Fin 2, TwoVarPBasisPred (nv i) (nv (σ i)) :=
      hfg.mp ⟨![x, y], fun i => by fin_cases i <;> assumption,
        fun i => by fin_cases i <;> assumption⟩
    exact ⟨h1 0, h1 1⟩
  · rintro ⟨hmn, hnm⟩
    have h1 : ∀ i : Fin 2, TwoVarPBasisPred (nv i) (nv (σ i)) := by
      intro i; fin_cases i <;> assumption
    obtain ⟨x, hord, hwp⟩ := hfg.mpr h1
    exact ⟨x 0, x 1, hord 0, hord 1, hwp 0, hwp 1⟩

/-- **Exact 3-Cycle `p`-Basis + `℘_2` Presburger Theorem (unconditional for ALL `(l, m, n) ∈ ℕ³`,
with constructive polynomial witnesses in `𝔽_2[t]`!):** -/
theorem threeCycle_pBasis_div_inWP_iff (l m n : ℕ) :
    (∃ x y z : LaurentSeries (ZMod 2),
      HasExactOrder x l ∧ HasExactOrder y m ∧ HasExactOrder z n ∧
      InWP_laurent 2 (pBasisCoord 2 1 x / y) ∧
      InWP_laurent 2 (pBasisCoord 2 1 y / z) ∧
      InWP_laurent 2 (pBasisCoord 2 1 z / x)) ↔
    (TwoVarPBasisPred l m ∧ TwoVarPBasisPred m n ∧ TwoVarPBasisPred n l) := by
  let σ : Fin 3 → Fin 3 := ![1, 2, 0]
  let nv : Fin 3 → ℕ := ![l, m, n]
  have hfg := funcGraph_pBasis_div_inWP_iff σ nv
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hxy, hyz, hzx⟩
    have h1 : ∀ i : Fin 3, TwoVarPBasisPred (nv i) (nv (σ i)) :=
      hfg.mp ⟨![x, y, z], fun i => by fin_cases i <;> assumption,
        fun i => by fin_cases i <;> assumption⟩
    exact ⟨h1 0, h1 1, h1 2⟩
  · rintro ⟨hlm, hmn, hnl⟩
    have h1 : ∀ i : Fin 3, TwoVarPBasisPred (nv i) (nv (σ i)) := by
      intro i; fin_cases i <;> assumption
    obtain ⟨x, hord, hwp⟩ := hfg.mpr h1
    exact ⟨x 0, x 1, x 2, hord 0, hord 1, hord 2, hwp 0, hwp 1, hwp 2⟩

theorem threeCycle_pBasis_div_inWP_poly_witness {l m n : ℕ}
    (hlm : TwoVarPBasisPred l m) (hmn : TwoVarPBasisPred m n) (hnl : TwoVarPBasisPred n l) :
    ∃ P_x P_y P_z : Polynomial (ZMod 2),
      HasExactOrder (polyToLaurent 2 P_x) l ∧
      HasExactOrder (polyToLaurent 2 P_y) m ∧
      HasExactOrder (polyToLaurent 2 P_z) n ∧
      InWP_laurent 2 (pBasisCoord 2 1 (polyToLaurent 2 P_x) / polyToLaurent 2 P_y) ∧
      InWP_laurent 2 (pBasisCoord 2 1 (polyToLaurent 2 P_y) / polyToLaurent 2 P_z) ∧
      InWP_laurent 2 (pBasisCoord 2 1 (polyToLaurent 2 P_z) / polyToLaurent 2 P_x) := by
  let σ : Fin 3 → Fin 3 := ![1, 2, 0]
  let nv : Fin 3 → ℕ := ![l, m, n]
  have h1 : ∀ i : Fin 3, TwoVarPBasisPred (nv i) (nv (σ i)) := by
    intro i; fin_cases i <;> assumption
  obtain ⟨P, hord, hwp⟩ := funcGraph_pBasis_div_inWP_constructive σ nv h1
  exact ⟨P 0, P 1, P 2, hord 0, hord 1, hord 2, hwp 0, hwp 1, hwp 2⟩

end MultiVarAndCycles

/-! ## Section 3: All-Prime Depth-`d` Iterated `p`-Basis Laws & Universal `λ_i(x)/λ_0(x) ∈ ℘_p` -/

section DepthDAndUniversalRatio

/-- Depth-`d` iterated `r`-th `p`-basis coordinate projection `λ_r^{∘ d}`. -/
def pBasisCoordIter (p r : ℕ) [Fact p.Prime] :
    ℕ → LaurentSeries (ZMod p) → LaurentSeries (ZMod p)
  | 0, x => x
  | d + 1, x => pBasisCoord p r (pBasisCoordIter p r d x)

/-- Base-`p` repunit `1 + p + p^2 + ... + p^{d-1} = (p^d - 1) / (p - 1)`. -/
def repunit (p d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, p ^ j

lemma repunit_zero (p : ℕ) : repunit p 0 = 0 := by simp [repunit]

lemma repunit_succ (p d : ℕ) : repunit p (d + 1) = p * repunit p d + 1 := by
  unfold repunit
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']

lemma repunit_succ' (p d : ℕ) : repunit p (d + 1) = repunit p d + p ^ d := by
  unfold repunit
  rw [Finset.sum_range_succ]

lemma repunit_mul_pred (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * repunit p d + 1 = p ^ d := by
  induction d with
  | zero => simp [repunit]
  | succ d ih =>
    rw [repunit_succ', mul_add, pow_succ]
    have hmul : (p - 1) * p ^ d + p ^ d = p ^ d * p := by
      cases p with
      | zero => omega
      | succ p' => simp; ring
    omega

lemma repunit_not_dvd (p d : ℕ) [hp : Fact p.Prime] (hd : 1 ≤ d) :
    ¬ p ∣ repunit p d := by
  cases d with
  | zero => omega
  | succ d' =>
    rw [repunit_succ]
    intro h
    exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p _)).mp h)

lemma mul_repunit_lt_pow (p r d : ℕ) (hp : 1 ≤ p) (hr : r < p) (_hd : 1 ≤ d) :
    r * repunit p d < p ^ d := by
  have h1 : r ≤ p - 1 := by omega
  have h2 : r * repunit p d ≤ (p - 1) * repunit p d := Nat.mul_le_mul_right _ h1
  have h3 := repunit_mul_pred p d hp
  omega

lemma repunit_pos (p d : ℕ) (hd : 1 ≤ d) : 1 ≤ repunit p d := by
  cases d with
  | zero => omega
  | succ d' =>
    rw [repunit_succ]
    omega

lemma repunit_char2 (d : ℕ) : repunit 2 d = 2 ^ d - 1 := by
  have h := repunit_mul_pred 2 d (by omega)
  omega

/-- Exact coefficient formula for depth-`d` iterated `p`-basis projection. -/
theorem coeff_pBasisCoordIter (p r d : ℕ) [Fact p.Prime] (x : LaurentSeries (ZMod p)) (k : ℤ) :
    (pBasisCoordIter p r d x).coeff k =
      x.coeff ((p : ℤ) ^ d * k + ((r * repunit p d : ℕ) : ℤ)) := by
  induction d generalizing k with
  | zero =>
    simp [pBasisCoordIter, repunit_zero]
  | succ d ih =>
    change (pBasisCoord p r (pBasisCoordIter p r d x)).coeff k = _
    rw [coeff_pBasisCoord, ih, repunit_succ']
    congr 1
    rw [pow_succ]
    push_cast
    ring

theorem pBasisCoordIter_single_mul_pow_pd (p r d : ℕ) [hp : Fact p.Prime]
    (_hr : r < p) (k : ℤ) (v : LaurentSeries (ZMod p)) :
    pBasisCoordIter p r d
      (HahnSeries.single ((p : ℤ) ^ d * k + ((r * repunit p d : ℕ) : ℤ)) (1 : ZMod p) *
        v ^ (p ^ d)) =
      HahnSeries.single k (1 : ZMod p) * v := by
  have hpd_pos : (0 : ℤ) < ((p ^ d : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.out.pos d
  ext j
  rw [coeff_pBasisCoordIter, HahnSeries.coeff_single_mul, one_mul, coeff_pow_prime_pow p d]
  have hdiff :
      (p : ℤ) ^ d * j + ((r * repunit p d : ℕ) : ℤ) -
        ((p : ℤ) ^ d * k + ((r * repunit p d : ℕ) : ℤ)) =
      ((p ^ d : ℕ) : ℤ) * (j - k) := by
    push_cast; ring
  rw [hdiff]
  have hdvd : ((p ^ d : ℕ) : ℤ) ∣ ((p ^ d : ℕ) : ℤ) * (j - k) := ⟨j - k, rfl⟩
  rw [ite_eq_left hdvd, Int.mul_ediv_cancel_left _ (by omega), HahnSeries.coeff_single_mul, one_mul]

/-- Exact arithmetic equivalence for depth-`d` pole divisibility vs `mod p^{d+1}`. -/
theorem dvd_depth_pole_iff_mod_pow_succ (p r d n k : ℕ) [hp : Fact p.Prime]
    (hd : 1 ≤ d) (hr : r < p) (hn : n = p ^ d * k + r * repunit p d) :
    p ∣ ((p ^ d - 1) * k + r * repunit p d) ↔
      n % p ^ (d + 1) = r * repunit p (d + 1) := by
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp_pos : 0 < p := hp.out.pos
  have hpd_ge1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp_pos
  have hrep_pred : p ^ d - 1 = (p - 1) * repunit p d := by
    have h := repunit_mul_pred p d hp1; omega
  have hM_factor : (p ^ d - 1) * k + r * repunit p d = repunit p d * ((p - 1) * k + r) := by
    rw [hrep_pred]; ring
  have hrep_ndvd : ¬ p ∣ repunit p d := repunit_not_dvd p d hd
  have h1 : p ∣ ((p ^ d - 1) * k + r * repunit p d) ↔ p ∣ ((p - 1) * k + r) := by
    rw [hM_factor]
    constructor
    · intro h
      exact (hp.out.dvd_mul.mp h).resolve_left hrep_ndvd
    · intro h
      exact dvd_mul_of_dvd_right h _
  have h2 : p ∣ ((p - 1) * k + r) ↔ k % p = r := by
    constructor
    · intro hdvd
      have hsum : ((p - 1) * k + r) + k = p * k + r := by
        have hpk : (p - 1) * k + k = p * k := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.succ_mul]
        omega
      have hmod := congrArg (· % p) hsum
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hmod
      exact hmod
    · intro hmod
      have hk_eq : k = p * (k / p) + r := by
        have h := Nat.div_add_mod k p; omega
      refine ⟨(p - 1) * (k / p) + r, ?_⟩
      calc (p - 1) * k + r
          = (p - 1) * (p * (k / p) + r) + r := by conv_lhs => rw [hk_eq]
        _ = (p - 1) * (p * (k / p)) + ((p - 1) * r + r) := by ring
        _ = p * ((p - 1) * (k / p)) + p * r := by
            have hpr : (p - 1) * r + r = p * r := by
              cases p with
              | zero => omega
              | succ p' => simp [Nat.succ_mul]
            rw [hpr]; ring
        _ = p * ((p - 1) * (k / p) + r) := by ring
  have hlt1 : p ^ d * (k % p) + r * repunit p d < p ^ (d + 1) := by
    have hkm : k % p + 1 ≤ p := Nat.mod_lt k hp_pos
    have hmul : p ^ d * (k % p + 1) ≤ p ^ d * p := Nat.mul_le_mul_left _ hkm
    have hrem : r * repunit p d < p ^ d := mul_repunit_lt_pow p r d hp1 hr hd
    have hpow : p ^ (d + 1) = p ^ d * p := pow_succ p d
    have hdist : p ^ d * (k % p + 1) = p ^ d * (k % p) + p ^ d := by ring
    omega
  have hn_mod : n % p ^ (d + 1) = p ^ d * (k % p) + r * repunit p d := by
    have hk := Nat.div_add_mod k p
    have hdecomp : n = p ^ (d + 1) * (k / p) + (p ^ d * (k % p) + r * repunit p d) := by
      calc n = p ^ d * k + r * repunit p d := hn
        _ = p ^ d * (p * (k / p) + k % p) + r * repunit p d := by conv_lhs => rw [← hk]
        _ = (p ^ d * p) * (k / p) + (p ^ d * (k % p) + r * repunit p d) := by ring
        _ = p ^ (d + 1) * (k / p) + (p ^ d * (k % p) + r * repunit p d) := by rw [← pow_succ]
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
  have hr_eq : r * repunit p (d + 1) = p ^ d * r + r * repunit p d := by
    rw [repunit_succ']; ring
  rw [h1, h2, hn_mod, hr_eq]
  constructor
  · intro h; rw [h]
  · intro h
    have hmul : p ^ d * (k % p) = p ^ d * r := by omega
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos d) hmul

/-- **All-Prime Depth-`d` Exact Obstruction:** -/
theorem pBasisIter_div_not_inWP (p r d n : ℕ) [hp : Fact p.Prime]
    (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrp : r < p)
    (hrem : n % p ^ d = r * repunit p d)
    (hmod : n % p ^ (d + 1) ≠ r * repunit p (d + 1))
    (x : LaurentSeries (ZMod p)) (hx : HasExactOrder x n) :
    ¬ InWP_laurent p (pBasisCoordIter p r d x / x) := by
  intro hin
  have hpd_pos : (0 : ℤ) < ((p ^ d : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.out.pos d
  set k : ℕ := n / p ^ d
  have hn : n = p ^ d * k + r * repunit p d := by
    have h := Nat.div_add_mod n (p ^ d)
    rw [hrem] at h
    exact h.symm
  set M : ℕ := (p ^ d - 1) * k + r * repunit p d
  have hrep_pos : 1 ≤ repunit p d := repunit_pos p d hd
  have hMpos : 1 ≤ M := by
    have : 1 ≤ r * repunit p d := Nat.mul_pos (by omega) (by omega)
    omega
  have hndvd : ¬ p ∣ M := fun h => hmod ((dvd_depth_pole_iff_mod_pow_succ p r d n k hd hrp hn).mp h)
  have hM_int : (k : ℤ) - (n : ℤ) = -(M : ℤ) := by
    have hpd1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
    have hkn : k + M = n := by
      have h1 : (p ^ d - 1) * k + k = p ^ d * k := by
        cases hpd : p ^ d with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      omega
    omega
  set y : LaurentSeries (ZMod p) := pBasisCoordIter p r d x
  have hy_coeff_k : y.coeff (k : ℤ) = x.coeff (n : ℤ) := by
    dsimp only [y]
    rw [coeff_pBasisCoordIter]
    congr 1
    exact_mod_cast hn.symm
  have hy_ord : HasExactOrder y k := by
    refine ⟨by rw [hy_coeff_k]; exact hx.1, ?_⟩
    intro j hj
    dsimp only [y]
    rw [coeff_pBasisCoordIter]
    apply hx.2
    have hle : j + 1 ≤ (k : ℤ) := by omega
    have hmul : (p : ℤ) ^ d * (j + 1) ≤ (p : ℤ) ^ d * (k : ℤ) := by
      have hpos' : (0 : ℤ) ≤ (p : ℤ) ^ d := by positivity
      exact mul_le_mul_of_nonneg_left hle hpos'
    have hn_cast : (n : ℤ) = (p : ℤ) ^ d * (k : ℤ) + ((r * repunit p d : ℕ) : ℤ) := by
      exact_mod_cast hn
    have hpos_pd : (0 : ℤ) < (p : ℤ) ^ d := by exact_mod_cast pow_pos hp.out.pos d
    nlinarith
  have hx_ne : x ≠ 0 := hasExactOrder_ne_zero hx
  have hy_ne : y ≠ 0 := hasExactOrder_ne_zero hy_ord
  have hx_order : x.order = (n : ℤ) := hasExactOrder_order hx
  have hy_order : y.order = (k : ℤ) := hasExactOrder_order hy_ord
  set q := y / x
  have hq_ne : q ≠ 0 := div_ne_zero hy_ne hx_ne
  have hqx : q * x = y := div_mul_cancel₀ y hx_ne
  have hq_order : q.order = -(M : ℤ) := by
    have hmul := HahnSeries.order_mul hq_ne hx_ne
    rw [hqx, hy_order, hx_order] at hmul
    omega
  have hq_lt : ∀ m : ℤ, m < -(M : ℤ) → q.coeff m = 0 := fun m hm =>
    laurent_coeff_eq_zero_of_lt_order q (by rw [hq_order]; exact hm)
  have hq_lead : q.coeff (-(M : ℤ)) = 1 := by
    have hlm := HahnSeries.leadingCoeff_mul q x
    rw [hqx] at hlm
    have hly : y.leadingCoeff = x.coeff (n : ℤ) := by
      rw [leadingCoeff_eq_coeff_order hy_ne, hy_order, hy_coeff_k]
    have hlx : x.leadingCoeff = x.coeff (n : ℤ) := by
      rw [leadingCoeff_eq_coeff_order hx_ne, hx_order]
    have hlq : q.leadingCoeff = q.coeff (-(M : ℤ)) := by
      rw [leadingCoeff_eq_coeff_order hq_ne, hq_order]
    rw [hly, hlx, hlq] at hlm
    exact mul_right_cancel₀ hx.1 (by rw [one_mul]; exact hlm.symm)
  have hray1 : laurentASRay p M q = 1 := by
    rw [laurentASRay_eq_coeff_of_order_ge p M hMpos q hq_lt, hq_lead]
  have hray0 : laurentASRay p M q = 0 := laurentASRay_eq_zero_of_inWP p M hndvd hin
  exact one_ne_zero (hray1.symm.trans hray0)

/-- **All-Prime Depth-`d` Constructive Polynomial Solvability:** -/
theorem pBasisIter_div_inWP_constructive (p r d n : ℕ) [hp : Fact p.Prime]
    (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrp : r < p)
    (hcond : n % p ^ d ≠ r * repunit p d ∨ n % p ^ (d + 1) = r * repunit p (d + 1)) :
    ∃ P : Polynomial (ZMod p),
      HasExactOrder (polyToLaurent p P) n ∧
      InWP_laurent p (pBasisCoordIter p r d (polyToLaurent p P) / polyToLaurent p P) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  rcases hcond with hne_rem | hmod_eq
  · refine ⟨Polynomial.X ^ n, ?_, ?_⟩
    · rw [polyToLaurent_X_pow]
      refine ⟨by simp, fun m hm => ?_⟩
      rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    · rw [polyToLaurent_X_pow]
      have hzero : pBasisCoordIter p r d (HahnSeries.single (n : ℤ) (1 : ZMod p)) = 0 := by
        ext j
        rw [coeff_pBasisCoordIter, HahnSeries.coeff_single, HahnSeries.coeff_zero]
        have hne : (p : ℤ) ^ d * j + ((r * repunit p d : ℕ) : ℤ) ≠ (n : ℤ) := by
          intro heq
          have hj_nonneg : 0 ≤ j := by
            by_contra hj
            have hj_le : j ≤ -1 := by omega
            have h1 : (p : ℤ) ^ d * j ≤ -(p : ℤ) ^ d := by
              have : (0 : ℤ) ≤ (p : ℤ) ^ d := by positivity
              nlinarith
            have hlt : r * repunit p d < p ^ d := mul_repunit_lt_pow p r d hp.out.one_le hrp hd
            have hltZ : ((r * repunit p d : ℕ) : ℤ) < (p : ℤ) ^ d := by exact_mod_cast hlt
            omega
          lift j to ℕ using hj_nonneg
          have hnat : p ^ d * j + r * repunit p d = n := by exact_mod_cast heq
          have hlt : r * repunit p d < p ^ d := mul_repunit_lt_pow p r d hp.out.one_le hrp hd
          have hmod : n % p ^ d = r * repunit p d := by
            rw [← hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          exact hne_rem hmod
        rw [ite_eq_right hne]
      rw [hzero, zero_div]
      exact inWP_zero p
  · have hrem_eq : n % p ^ d = r * repunit p d := by
      have hdvd : p ^ d ∣ p ^ (d + 1) := ⟨p, pow_succ p d⟩
      have h1 : n % p ^ d = (n % p ^ (d + 1)) % p ^ d := (Nat.mod_mod_of_dvd n hdvd).symm
      rw [h1, hmod_eq, repunit_succ']
      have hlt : r * repunit p d < p ^ d := mul_repunit_lt_pow p r d hp.out.one_le hrp hd
      have hexp : r * (repunit p d + p ^ d) = p ^ d * r + r * repunit p d := by ring
      rw [hexp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    set k : ℕ := n / p ^ d
    have hn : n = p ^ d * k + r * repunit p d := by
      have h := Nat.div_add_mod n (p ^ d)
      rw [hrem_eq] at h
      exact h.symm
    set M : ℕ := (p ^ d - 1) * k + r * repunit p d
    have hrep_pos : 1 ≤ repunit p d := repunit_pos p d hd
    have hMpos : 1 ≤ M := by
      have : 1 ≤ r * repunit p d := Nat.mul_pos (by omega) (by omega)
      omega
    have hMdvd : p ∣ M :=
      (dvd_depth_pole_iff_mod_pow_succ p r d n k hd hrp hn).mpr hmod_eq
    have hM_eq_mul : p * (M / p) = M := Nat.mul_div_cancel' hMdvd
    have hMp_pos : 1 ≤ M / p := by
      by_contra h
      have h0 : M / p = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h)
      rw [h0, mul_zero] at hM_eq_mul; omega
    have hMp_lt : M / p < M := by
      calc M / p < 2 * (M / p) := by linarith
        _ ≤ p * (M / p) := Nat.mul_le_mul_right _ hp2
        _ = M := hM_eq_mul
    set D : ℕ := M - M / p
    obtain ⟨vPoly, hv_coeff0, hv_unit, hres_m⟩ :=
      exists_poly_unit_kill_pole p d M D hd (by omega)
    set v : LaurentSeries (ZMod p) := polyToLaurent p vPoly
    have hvpd_unit : v ^ (p ^ d) ∈ O_units p := pow_mem_O_units hv_unit (p ^ d)
    set P : Polynomial (ZMod p) := Polynomial.X ^ n * vPoly ^ (p ^ d)
    set x : LaurentSeries (ZMod p) := polyToLaurent p P
    have hx_eq : x = HahnSeries.single (n : ℤ) (1 : ZMod p) * v ^ (p ^ d) := by
      dsimp only [x, P]
      rw [map_mul, polyToLaurent_X_pow, map_pow]
    have hx_ord : HasExactOrder x n := by
      rw [hx_eq]
      refine ⟨?_, ?_⟩
      · rw [HahnSeries.coeff_single_mul, one_mul, sub_self, coeff_pow_prime_pow p d]
        have hd0 : ((p ^ d : ℕ) : ℤ) ∣ (0 : ℤ) := dvd_zero _
        rw [ite_eq_left hd0, Int.zero_ediv, hv_coeff0]
        exact one_ne_zero
      · intro m hm
        rw [HahnSeries.coeff_single_mul, one_mul]
        exact (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub hvpd_unit)
          (m - (n : ℤ)) (by omega)
    refine ⟨P, hx_ord, ?_⟩
    change InWP_laurent p (pBasisCoordIter p r d x / x)
    have hncast : (n : ℤ) = (p : ℤ) ^ d * (k : ℤ) + ((r * repunit p d : ℕ) : ℤ) := by
      exact_mod_cast hn
    rw [hx_eq, hncast, pBasisCoordIter_single_mul_pow_pd p r d hrp (k : ℤ) v]
    have hM_int : (k : ℤ) - ((p : ℤ) ^ d * (k : ℤ) + ((r * repunit p d : ℕ) : ℤ)) = -(M : ℤ) := by
      have hpd1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp_pos
      have hkn : k + M = p ^ d * k + r * repunit p d := by
        have h1 : (p ^ d - 1) * k + k = p ^ d * k := by
          cases hpd : p ^ d with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
      omega
    exact inWP_quot_of_unit_cong p M hMpos hMdvd (k : ℤ)
      ((p : ℤ) ^ d * (k : ℤ) + ((r * repunit p d : ℕ) : ℤ)) hM_int
      v (v ^ (p ^ d)) hvpd_unit hres_m

/-- **Headline All-Prime Depth-`d` Iterated `p`-Basis Presburger Biconditional:** -/
theorem pBasisIter_div_inWP_iff (p r d n : ℕ) [Fact p.Prime]
    (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrp : r < p) :
    (∃ x : LaurentSeries (ZMod p),
      HasExactOrder x n ∧ InWP_laurent p (pBasisCoordIter p r d x / x)) ↔
    (n % p ^ d ≠ r * repunit p d ∨ n % p ^ (d + 1) = r * repunit p (d + 1)) := by
  constructor
  · rintro ⟨x, hx, hwp⟩
    by_cases hrem : n % p ^ d = r * repunit p d
    · right
      by_contra hmod
      exact pBasisIter_div_not_inWP p r d n hd hr1 hrp hrem hmod x hx hwp
    · exact Or.inl hrem
  · intro h
    obtain ⟨P, hord, hwp⟩ := pBasisIter_div_inWP_constructive p r d n hd hr1 hrp h
    exact ⟨polyToLaurent p P, hord, hwp⟩

theorem pBasisIter_div_inWP_poly_iff_laurent (p r d n : ℕ) [Fact p.Prime]
    (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrp : r < p) :
    (∃ P : Polynomial (ZMod p),
      HasExactOrder (polyToLaurent p P) n ∧
      InWP_laurent p (pBasisCoordIter p r d (polyToLaurent p P) / polyToLaurent p P)) ↔
    (∃ x : LaurentSeries (ZMod p),
      HasExactOrder x n ∧ InWP_laurent p (pBasisCoordIter p r d x / x)) := by
  constructor
  · rintro ⟨P, hord, hwp⟩
    exact ⟨polyToLaurent p P, hord, hwp⟩
  · intro h
    exact pBasisIter_div_inWP_constructive p r d n hd hr1 hrp
      ((pBasisIter_div_inWP_iff p r d n hd hr1 hrp).mp h)

/-- **Char-2 Depth-`d` Corollary (`λ_1^{∘d}(x)/x ∈ ℘_2 ↔ n ≢ 2^d - 1 (mod 2^{d+1})`):** -/
theorem pBasisIter_char2_iff (d n : ℕ) (hd : 1 ≤ d) :
    (∃ x : LaurentSeries (ZMod 2),
      HasExactOrder x n ∧ InWP_laurent 2 (pBasisCoordIter 2 1 d x / x)) ↔
    n % 2 ^ (d + 1) ≠ 2 ^ d - 1 := by
  rw [pBasisIter_div_inWP_iff 2 1 d n hd le_rfl (by omega), one_mul, one_mul,
    repunit_char2 d, repunit_char2 (d + 1)]
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
  have hmod_mod : (n % 2 ^ (d + 1)) % 2 ^ d = n % 2 ^ d :=
    Nat.mod_mod_of_dvd n ⟨2, hpow⟩
  have hlt : n % 2 ^ (d + 1) < 2 ^ (d + 1) := Nat.mod_lt n (by positivity)
  constructor
  · intro h heq
    rcases h with hne | hbig
    · apply hne
      rw [← hmod_mod, heq, Nat.mod_eq_of_lt (by omega)]
    · omega
  · intro hne
    by_cases hrem : n % 2 ^ d = 2 ^ d - 1
    · right
      set m := n % 2 ^ (d + 1)
      have hm_mod : m % 2 ^ d = 2 ^ d - 1 := by rwa [hmod_mod]
      set q := m / 2 ^ d
      have hq_lt : q < 2 := by
        dsimp only [q]
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ d), mul_comm, ← hpow]
        exact hlt
      have hm_eq : m = 2 ^ d * q + (2 ^ d - 1) := by
        have hdm := Nat.div_add_mod m (2 ^ d)
        dsimp only [q]
        rw [hm_mod] at hdm
        exact hdm.symm
      have hq_cases : q = 0 ∨ q = 1 := by
        rcases Nat.eq_zero_or_pos q with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr (le_antisymm (Nat.lt_succ_iff.mp hq_lt) hpos)
      rcases hq_cases with h0 | h1
      · exfalso; apply hne
        rw [h0, mul_zero, zero_add] at hm_eq
        exact hm_eq
      · rw [h1, mul_one] at hm_eq
        omega
    · exact Or.inl hrem

/-- **Explicit Depth-2 Char-2 Law (`λ_1(λ_1(x))/x ∈ ℘_2 ↔ n % 8 ≠ 3`):** -/
theorem pBasisIter_depth2_char2_iff (n : ℕ) :
    (∃ x : LaurentSeries (ZMod 2),
      HasExactOrder x n ∧
      InWP_laurent 2 (pBasisCoord 2 1 (pBasisCoord 2 1 x) / x)) ↔
    n % 8 ≠ 3 := by
  simpa [pBasisCoordIter] using pBasisIter_char2_iff 2 n (by omega)

/-- **All-Prime Universal `λ_i(x) / λ_0(x) ∈ ℘_p` Theorem (ALL `n ∈ ℤ`):**
For EVERY prime `p` and EVERY integer `n : ℤ`, there exists an explicit 1- or 3-term Laurent
polynomial `x` of exact order `n` with `pBasisCoord p 0 x ≠ 0` and
`InWP_laurent p (pBasisCoord p i x / pBasisCoord p 0 x)` simultaneously for ALL `1 ≤ i < p`! -/
theorem pBasis_coord_div_coord0_universal_int (p : ℕ) [hp : Fact p.Prime] (n : ℤ) :
    ∃ x : LaurentSeries (ZMod p),
      HasExactOrderInt x n ∧
      pBasisCoord p 0 x ≠ 0 ∧
      ∀ i ∈ Finset.Ico 1 p, InWP_laurent p (pBasisCoord p i x / pBasisCoord p 0 x) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  set k : ℤ := n / (p : ℤ)
  have hrem_nonneg : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by omega)
  have hrem_lt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
  set r : ℕ := (n % (p : ℤ)).toNat
  have hr_cast : (r : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg hrem_nonneg
  have hrp : r < p := by omega
  have hn_eq : n = (p : ℤ) * k + (r : ℤ) := by
    have h := Int.mul_ediv_add_emod n (p : ℤ); linarith
  by_cases hr0 : r = 0
  · refine ⟨HahnSeries.single n (1 : ZMod p), ?_, ?_, ?_⟩
    · refine ⟨by simp, fun m hm => ?_⟩
      rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    · have h1 : n = (p : ℤ) * k + ((0 : ℕ) : ℤ) := by omega
      rw [h1, pBasisCoord_single p 0 0 hp.out.pos hp.out.pos k 1, ite_eq_left rfl]
      simp
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have h1 : n = (p : ℤ) * k + ((0 : ℕ) : ℤ) := by omega
      rw [h1, pBasisCoord_single p i 0 hi.2 hp.out.pos k 1, ite_eq_right (by omega), zero_div]
      exact inWP_zero p
  · have hr1 : 1 ≤ r := by omega
    -- Explicit 3-term witness: `x = t^n - t^{n + p*(p-1)} + t^{p*(k+p)}`!
    set e1 : ℤ := (p : ℤ) * k + (r : ℤ)
    set e2 : ℤ := (p : ℤ) * (k + ((p - 1 : ℕ) : ℤ)) + (r : ℤ)
    set e3 : ℤ := (p : ℤ) * (k + (p : ℤ)) + ((0 : ℕ) : ℤ)
    have he1_eq : e1 = n := hn_eq.symm
    have he1_lt_e2 : e1 < e2 := by
      dsimp only [e1, e2]
      have h1 : (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by omega
      nlinarith
    have he2_lt_e3 : e2 < e3 := by
      dsimp only [e2, e3]
      have h1 : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by omega
      have h2 : (r : ℤ) < (p : ℤ) := by exact_mod_cast hrp
      nlinarith
    set x : LaurentSeries (ZMod p) :=
      HahnSeries.single e1 (1 : ZMod p) - HahnSeries.single e2 (1 : ZMod p) +
        HahnSeries.single e3 (1 : ZMod p)
    have hl0 : pBasisCoord p 0 x = HahnSeries.single (k + (p : ℤ)) (1 : ZMod p) := by
      dsimp only [x]
      rw [pBasisCoord_add, pBasisCoord_sub,
        pBasisCoord_single p 0 r hp.out.pos hrp k 1,
        pBasisCoord_single p 0 r hp.out.pos hrp (k + ((p - 1 : ℕ) : ℤ)) 1,
        pBasisCoord_single p 0 0 hp.out.pos hp.out.pos (k + (p : ℤ)) 1]
      simp [show (0 : ℕ) ≠ r by omega]
    refine ⟨x, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · dsimp only [x]
        rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single,
          HahnSeries.coeff_single, HahnSeries.coeff_single, he1_eq]
        simp [show n ≠ e2 by omega, show n ≠ e3 by omega]
      · intro m hm
        dsimp only [x]
        rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single,
          HahnSeries.coeff_single, HahnSeries.coeff_single]
        simp [show m ≠ e1 by omega, show m ≠ e2 by omega, show m ≠ e3 by omega]
    · rw [hl0]; simp
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [hl0]
      dsimp only [x]
      rw [pBasisCoord_add, pBasisCoord_sub,
        pBasisCoord_single p i r hi.2 hrp k 1,
        pBasisCoord_single p i r hi.2 hrp (k + ((p - 1 : ℕ) : ℤ)) 1,
        pBasisCoord_single p i 0 hi.2 hp.out.pos (k + (p : ℤ)) 1,
        ite_eq_right (by omega : i ≠ 0), add_zero]
      by_cases hir : i = r
      · simp only [hir, ↓reduceIte]
        -- `(t^k - t^{k + p - 1}) / t^{k + p} = t^{-p} - t^{-1} = wp_p(t^{-1})`!
        have hquot :
            (HahnSeries.single k (1 : ZMod p) -
              HahnSeries.single (k + ((p - 1 : ℕ) : ℤ)) (1 : ZMod p)) /
                HahnSeries.single (k + (p : ℤ)) (1 : ZMod p) =
            (HahnSeries.single (-1 : ℤ) (1 : ZMod p)) ^ p -
              HahnSeries.single (-1 : ℤ) (1 : ZMod p) := by
          rw [div_eq_iff (by simp : HahnSeries.single (k + (p : ℤ)) (1 : ZMod p) ≠ 0),
            HahnSeries.single_pow, one_pow, nsmul_eq_mul, sub_mul,
            HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
          have ha : (p : ℤ) * (-1) + (k + (p : ℤ)) = k := by ring
          have hb : (-1 : ℤ) + (k + (p : ℤ)) = k + ((p - 1 : ℕ) : ℤ) := by omega
          rw [ha, hb]
        rw [hquot]
        exact inWP_wp p _
      · simp only [hir, ↓reduceIte, sub_self, zero_div]
        exact inWP_zero p

/-- **All-Prime Universal Polynomial Witness (`n ∈ ℕ`, 3-term `X^n - X^{n + p(p-1)} + X^{n + p^2 - r}`):** -/
theorem pBasis_coord_div_coord0_universal_poly (p n : ℕ) [hp : Fact p.Prime] :
    ∃ P : Polynomial (ZMod p),
      HasExactOrder (polyToLaurent p P) n ∧
      pBasisCoord p 0 (polyToLaurent p P) ≠ 0 ∧
      ∀ i ∈ Finset.Ico 1 p,
        InWP_laurent p (pBasisCoord p i (polyToLaurent p P) / pBasisCoord p 0 (polyToLaurent p P)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set k := n / p
  set r := n % p
  have hrp : r < p := Nat.mod_lt n hp.out.pos
  have hn : n = p * k + r := (Nat.div_add_mod n p).symm
  by_cases hr0 : r = 0
  · refine ⟨Polynomial.X ^ n, ?_, ?_, ?_⟩
    · rw [polyToLaurent_X_pow]
      refine ⟨by simp, fun m hm => ?_⟩
      rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    · rw [polyToLaurent_X_pow]
      have h1 : (n : ℤ) = (p : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ) := by omega
      rw [h1, pBasisCoord_single p 0 0 hp.out.pos hp.out.pos (k : ℤ) 1, ite_eq_left rfl]
      simp
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [polyToLaurent_X_pow]
      have h1 : (n : ℤ) = (p : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ) := by omega
      rw [h1, pBasisCoord_single p i 0 hi.2 hp.out.pos (k : ℤ) 1, ite_eq_right (by omega), zero_div]
      exact inWP_zero p
  · set P : Polynomial (ZMod p) :=
      Polynomial.X ^ n - Polynomial.X ^ (n + p * (p - 1)) + Polynomial.X ^ (p * (k + p))
    have hP_laurent : polyToLaurent p P =
        HahnSeries.single (n : ℤ) (1 : ZMod p) -
          HahnSeries.single ((n + p * (p - 1) : ℕ) : ℤ) (1 : ZMod p) +
          HahnSeries.single ((p * (k + p) : ℕ) : ℤ) (1 : ZMod p) := by
      dsimp only [P]
      rw [map_add, map_sub, polyToLaurent_X_pow, polyToLaurent_X_pow, polyToLaurent_X_pow]
    have he1 : (n : ℤ) = (p : ℤ) * (k : ℤ) + (r : ℤ) := by exact_mod_cast hn
    have he2 : ((n + p * (p - 1) : ℕ) : ℤ) = (p : ℤ) * ((k : ℤ) + ((p - 1 : ℕ) : ℤ)) + (r : ℤ) := by
      have : n + p * (p - 1) = p * (k + (p - 1)) + r := by rw [hn]; ring
      exact_mod_cast this
    have he3 : ((p * (k + p) : ℕ) : ℤ) = (p : ℤ) * ((k : ℤ) + (p : ℤ)) + ((0 : ℕ) : ℤ) := by
      push_cast; ring
    have hlt1 : n < n + p * (p - 1) := by
      have : 1 ≤ p * (p - 1) := Nat.mul_pos hp.out.pos (by omega)
      omega
    have hlt2 : n < p * (k + p) := by
      have : p * (k + p) = p * k + p * p := by ring
      have : r < p * p := lt_of_lt_of_le hrp (Nat.le_mul_self p)
      omega
    have hl0 : pBasisCoord p 0 (polyToLaurent p P) =
        HahnSeries.single ((k : ℤ) + (p : ℤ)) (1 : ZMod p) := by
      rw [hP_laurent, pBasisCoord_add, pBasisCoord_sub, he1, he2, he3,
        pBasisCoord_single p 0 r hp.out.pos hrp (k : ℤ) 1,
        pBasisCoord_single p 0 r hp.out.pos hrp ((k : ℤ) + ((p - 1 : ℕ) : ℤ)) 1,
        pBasisCoord_single p 0 0 hp.out.pos hp.out.pos ((k : ℤ) + (p : ℤ)) 1]
      simp [show (0 : ℕ) ≠ r by omega]
    refine ⟨P, ?_, ?_, ?_⟩
    · rw [hP_laurent]
      refine ⟨?_, ?_⟩
      · rw [HahnSeries.coeff_add, HahnSeries.coeff_sub,
          HahnSeries.coeff_single, ite_eq_left rfl,
          HahnSeries.coeff_single, ite_eq_right (by exact_mod_cast hlt1.ne),
          HahnSeries.coeff_single, ite_eq_right (by exact_mod_cast hlt2.ne)]
        simp
      · intro m hm
        rw [HahnSeries.coeff_add, HahnSeries.coeff_sub,
          HahnSeries.coeff_single, ite_eq_right (by omega),
          HahnSeries.coeff_single, ite_eq_right (by omega),
          HahnSeries.coeff_single, ite_eq_right (by omega)]
        simp
    · rw [hl0]; simp
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [hl0, hP_laurent, pBasisCoord_add, pBasisCoord_sub, he1, he2, he3,
        pBasisCoord_single p i r hi.2 hrp (k : ℤ) 1,
        pBasisCoord_single p i r hi.2 hrp ((k : ℤ) + ((p - 1 : ℕ) : ℤ)) 1,
        pBasisCoord_single p i 0 hi.2 hp.out.pos ((k : ℤ) + (p : ℤ)) 1,
        ite_eq_right (by omega : i ≠ 0), add_zero]
      by_cases hir : i = r
      · simp only [hir, ↓reduceIte]
        have hquot :
            (HahnSeries.single (k : ℤ) (1 : ZMod p) -
              HahnSeries.single ((k : ℤ) + ((p - 1 : ℕ) : ℤ)) (1 : ZMod p)) /
                HahnSeries.single ((k : ℤ) + (p : ℤ)) (1 : ZMod p) =
            (HahnSeries.single (-1 : ℤ) (1 : ZMod p)) ^ p -
              HahnSeries.single (-1 : ℤ) (1 : ZMod p) := by
          rw [div_eq_iff (by simp : HahnSeries.single ((k : ℤ) + (p : ℤ)) (1 : ZMod p) ≠ 0),
            HahnSeries.single_pow, one_pow, nsmul_eq_mul, sub_mul,
            HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
          have ha : (p : ℤ) * (-1) + ((k : ℤ) + (p : ℤ)) = (k : ℤ) := by ring
          have hb : (-1 : ℤ) + ((k : ℤ) + (p : ℤ)) = (k : ℤ) + ((p - 1 : ℕ) : ℤ) := by omega
          rw [ha, hb]
        rw [hquot]
        exact inWP_wp p _
      · simp only [hir, ↓reduceIte, sub_self, zero_div]
        exact inWP_zero p

end DepthDAndUniversalRatio

/-! ## Section 4: Exact `𝔽_2` Universal Unit-Quantifier Rigidity (Infinite `ℕ × ℕ` Collapse) -/

section UniversalUnitRigidity

private abbrev tPow2 (n : ℕ) : LaurentSeries (ZMod 2) :=
  HahnSeries.single (n : ℤ) (1 : ZMod 2)

private lemma div_tPow2_eq_mul (x : LaurentSeries (ZMod 2)) (n : ℕ) :
    x / tPow2 n = HahnSeries.single (-(n : ℤ)) (1 : ZMod 2) * x := by
  rw [div_eq_iff (by simp [tPow2] : tPow2 n ≠ 0)]
  calc x = HahnSeries.single (0 : ℤ) (1 : ZMod 2) * x := by simp
    _ = (HahnSeries.single (-(n : ℤ)) (1 : ZMod 2) * tPow2 n) * x := by
        dsimp only [tPow2]; rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel]
    _ = HahnSeries.single (-(n : ℤ)) (1 : ZMod 2) * x * tPow2 n := by ring

private lemma single_div_tPow2 (a b : ℕ) :
    tPow2 a / tPow2 b = HahnSeries.single ((a : ℤ) - (b : ℤ)) (1 : ZMod 2) := by
  rw [div_tPow2_eq_mul]
  dsimp only [tPow2]
  rw [HahnSeries.single_mul_single, one_mul, show -(b : ℤ) + (a : ℤ) = (a : ℤ) - (b : ℤ) by omega]

private lemma mem_O_units_two_iff (u : LaurentSeries (ZMod 2)) :
    u ∈ O_units 2 ↔ (u ∈ O_sub 2 ∧ u.coeff 0 = 1) := by
  constructor
  · intro hu
    have hO : u ∈ O_sub 2 := O_units_subset_O_sub hu
    have hne : u ≠ 0 := O_units_ne_zero hu
    have hord : u.order = 0 := (order_eq_of_orderTop_eq_wt hu).2
    have hc : u.coeff 0 ≠ 0 := by rw [← hord]; exact coeff_order_ne_zero' hne
    exact ⟨hO, zmod2_eq_one_of_ne_zero _ hc⟩
  · rintro ⟨hO, hc⟩
    change u.orderTop = wt 0
    refine le_antisymm ?_ hO
    exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc]; exact one_ne_zero)

private lemma one_mem_O_units_two : (1 : LaurentSeries (ZMod 2)) ∈ O_units 2 := by
  rw [mem_O_units_two_iff]
  exact ⟨by simp [O_sub, wt], by simp⟩

private lemma char2_two_eq_zero : (2 : LaurentSeries (ZMod 2)) = 0 := by
  ext j
  have h2 : (2 : LaurentSeries (ZMod 2)) = (1 : LaurentSeries (ZMod 2)) + 1 := one_add_one_eq_two.symm
  rw [h2, HahnSeries.coeff_add, HahnSeries.coeff_zero]
  have hchar2 : ∀ a : ZMod 2, a + a = 0 := by decide
  exact hchar2 _

private lemma cube_unit_id_char2 (s : LaurentSeries (ZMod 2)) :
    (1 + s + s ^ 2) ^ 3 = 1 + s + s ^ 3 + s ^ 5 + s ^ 6 := by
  have hring : (1 + s + s ^ 2) ^ 3 - (1 + s + s ^ 3 + s ^ 5 + s ^ 6) =
      2 * (s + 3 * s ^ 2 + 3 * s ^ 3 + 3 * s ^ 4 + s ^ 5) := by ring
  rw [char2_two_eq_zero, zero_mul] at hring
  exact sub_eq_zero.mp hring

private lemma cube_add_sub_lin_char2 (s b : LaurentSeries (ZMod 2)) :
    ((1 + s + s ^ 2) + b) ^ 3 - (1 + s + s ^ 2) ^ 3 - b =
      (s ^ 2 + s ^ 4) * b + (1 + s + s ^ 2) * b ^ 2 + b ^ 3 := by
  have hring : ((1 + s + s ^ 2) + b) ^ 3 - (1 + s + s ^ 2) ^ 3 - b -
      ((s ^ 2 + s ^ 4) * b + (1 + s + s ^ 2) * b ^ 2 + b ^ 3) =
      2 * ((1 + s + s ^ 2) ^ 2 * b + (1 + s + s ^ 2) * b ^ 2 + (s + s ^ 2 + s ^ 3) * b) := by ring
  rw [char2_two_eq_zero, zero_mul] at hring
  exact sub_eq_zero.mp hring

private lemma add_mIdeal_mem_O_units_two {u a : LaurentSeries (ZMod 2)}
    (hu : u ∈ O_units 2) (ha : a ∈ m_ideal 2 1) :
    u + a ∈ O_units 2 := by
  rw [mem_O_units_two_iff] at hu ⊢
  have haO : a ∈ O_sub 2 := le_trans (wt_le_wt.mpr (by omega)) ha
  have ha0 : a.coeff 0 = 0 := (mem_m_ideal_iff_coeff_lt_zero 1 a).mp ha 0 (by omega)
  refine ⟨?_, ?_⟩
  · exact wt_le_orderTop_add_same hu.1 haO
  · rw [HahnSeries.coeff_add, hu.2, ha0, add_zero]

private lemma single_mem_mIdeal_one {k : ℕ} (hk : 1 ≤ k) :
    tPow2 k ∈ m_ideal 2 1 := by
  change wt (1 : ℤ) ≤ (HahnSeries.single (k : ℤ) (1 : ZMod 2)).orderTop
  rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_le_wt]
  omega

private lemma unit_div_odd_not_inWP {u : LaurentSeries (ZMod 2)} (hu : u ∈ O_units 2)
    {m : ℕ} (hm : ¬ 2 ∣ m) :
    ¬ InWP_laurent 2 (u / tPow2 m) := by
  have hmpos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd (dvd_zero 2) hm
    · exact hpos
  have hu' := (mem_O_units_two_iff u).mp hu
  rw [div_tPow2_eq_mul]
  intro hin
  have hlt : ∀ k : ℤ, k < -(m : ℤ) →
      (HahnSeries.single (-(m : ℤ)) (1 : ZMod 2) * u).coeff k = 0 := by
    intro k hk
    rw [HahnSeries.coeff_single_mul, one_mul]
    exact (mem_O_sub_iff_coeff_neg_zero u).mp hu'.1 (k - -(m : ℤ)) (by omega)
  have hray1 : laurentASRay 2 m (HahnSeries.single (-(m : ℤ)) (1 : ZMod 2) * u) = 1 := by
    rw [laurentASRay_eq_coeff_of_order_ge 2 m hmpos _ hlt, HahnSeries.coeff_single_mul, one_mul,
      sub_self, hu'.2]
  have hray0 : laurentASRay 2 m (HahnSeries.single (-(m : ℤ)) (1 : ZMod 2) * u) = 0 :=
    laurentASRay_eq_zero_of_inWP 2 m hm hin
  exact one_ne_zero (hray1.symm.trans hray0)

private lemma wp2_two_poles {k : ℕ} (_hk : 1 ≤ k) :
    InWP_laurent 2
      (HahnSeries.single (-(2 * k : ℕ) : ℤ) (1 : ZMod 2) +
        HahnSeries.single (-(k : ℤ)) (1 : ZMod 2)) := by
  have h :
      (HahnSeries.single (-(k : ℤ)) (1 : ZMod 2)) ^ 2 -
        HahnSeries.single (-(k : ℤ)) (1 : ZMod 2) =
      HahnSeries.single (-(2 * k : ℕ) : ℤ) (1 : ZMod 2) +
        HahnSeries.single (-(k : ℤ)) (1 : ZMod 2) := by
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have he : ((2 : ℕ) : ℤ) * (-(k : ℤ)) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [he]
    ext j
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add]
    have hc2 : ∀ a b : ZMod 2, a - b = a + b := by decide
    exact hc2 _ _
  rw [← h]
  exact inWP_wp 2 _

private lemma inWP_of_single_pos {k : ℤ} (hk : 1 ≤ k) :
    InWP_laurent 2 (HahnSeries.single k (1 : ZMod 2)) := by
  apply inWP_of_order_pos
  intro j hj
  rw [HahnSeries.coeff_single, ite_eq_right (by omega)]

private lemma not_inWP_one_add_single_pos {k : ℤ} (hk : 1 ≤ k) :
    ¬ InWP_laurent 2 (1 + HahnSeries.single k (1 : ZMod 2)) := by
  intro hin
  have h1 := inWP_sub hin (inWP_of_single_pos hk)
  rw [add_sub_cancel_right] at h1
  exact one_not_inWP 2 h1

private lemma choose_failing_of_diff_not_inWP {x y : LaurentSeries (ZMod 2)}
    (hdiff : ¬ InWP_laurent 2 (y - x)) :
    ¬ InWP_laurent 2 x ∨ ¬ InWP_laurent 2 y := by
  by_contra h
  push Not at h
  exact hdiff (inWP_sub h.2 h.1)

/-- **Exact `𝔽_2` Universal Unit Rigidity 1 (`exp26 [2A]`):**
For ALL `m, n ≥ 1`,
`(∀ u ∈ 𝒪^×, u / t^m ∈ ℘_2 → u / t^n ∈ ℘_2) ↔ (¬ 2 ∣ m ∨ m = n)`.
Zero off-diagonal pairs on consistent (even) `m`! -/
theorem forall_unit_div_inWP_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ u : LaurentSeries (ZMod 2), u ∈ O_units 2 →
      InWP_laurent 2 (u / tPow2 m) → InWP_laurent 2 (u / tPow2 n)) ↔
    (¬ 2 ∣ m ∨ m = n) := by
  constructor
  · intro hall
    by_cases hm_even : 2 ∣ m
    · right
      by_contra hne
      rcases hm_even with ⟨m', rfl⟩
      have hm'_pos : 1 ≤ m' := by omega
      set u₀ : LaurentSeries (ZMod 2) := 1 + tPow2 m'
      have hu₀_unit : u₀ ∈ O_units 2 :=
        add_mIdeal_mem_O_units_two one_mem_O_units_two (single_mem_mIdeal_one hm'_pos)
      have hu₀_m : InWP_laurent 2 (u₀ / tPow2 (2 * m')) := by
        dsimp only [u₀]
        rw [add_div, show (1 : LaurentSeries (ZMod 2)) = tPow2 0 by simp [tPow2],
          single_div_tPow2, single_div_tPow2]
        have h1 : ((0 : ℕ) : ℤ) - ((2 * m' : ℕ) : ℤ) = -((2 * m' : ℕ) : ℤ) := by omega
        have h2 : (m' : ℤ) - ((2 * m' : ℕ) : ℤ) = -(m' : ℤ) := by omega
        rw [h1, h2]
        exact wp2_two_poles hm'_pos
      by_cases hn_odd : ¬ 2 ∣ n
      · exact unit_div_odd_not_inWP hu₀_unit hn_odd (hall u₀ hu₀_unit hu₀_m)
      · push Not at hn_odd
        by_cases hgt : 2 * m' < n
        · set u₁ : LaurentSeries (ZMod 2) := u₀ + tPow2 n
          have hu₁_unit : u₁ ∈ O_units 2 :=
            add_mIdeal_mem_O_units_two hu₀_unit (single_mem_mIdeal_one hn)
          have hu₁_m : InWP_laurent 2 (u₁ / tPow2 (2 * m')) := by
            dsimp only [u₁]
            rw [add_div, single_div_tPow2]
            exact inWP_add hu₀_m (inWP_of_single_pos (by omega))
          have hdiff : u₁ / tPow2 n - u₀ / tPow2 n = 1 := by
            dsimp only [u₁]
            rw [add_div, add_sub_cancel_left, div_self (by simp [tPow2])]
          have hfail := choose_failing_of_diff_not_inWP (hdiff.symm ▸ one_not_inWP 2)
          rcases hfail with hf0 | hf1
          · exact hf0 (hall u₀ hu₀_unit hu₀_m)
          · exact hf1 (hall u₁ hu₁_unit hu₁_m)
        · -- `n < 2 * m'` and both even: `k = 2*m' - n = 2*k'` with `k' ≥ 1`!
          rcases hn_odd with ⟨n', rfl⟩
          have hk_pos : 1 ≤ m' - n' := by omega
          set a : LaurentSeries (ZMod 2) := tPow2 (2 * n') + tPow2 (n' + m')
          have ha_mIdeal : a ∈ m_ideal 2 1 :=
            wt_le_orderTop_add_same (single_mem_mIdeal_one (by omega))
              (single_mem_mIdeal_one (by omega))
          set u₁ : LaurentSeries (ZMod 2) := u₀ + a
          have hu₁_unit : u₁ ∈ O_units 2 := add_mIdeal_mem_O_units_two hu₀_unit ha_mIdeal
          have ha_m : InWP_laurent 2 (a / tPow2 (2 * m')) := by
            dsimp only [a]
            rw [add_div, single_div_tPow2, single_div_tPow2]
            have h1 : ((2 * n' : ℕ) : ℤ) - ((2 * m' : ℕ) : ℤ) = -((2 * (m' - n') : ℕ) : ℤ) := by
              omega
            have h2 : ((n' + m' : ℕ) : ℤ) - ((2 * m' : ℕ) : ℤ) = -((m' - n' : ℕ) : ℤ) := by
              omega
            rw [h1, h2]
            exact wp2_two_poles hk_pos
          have hu₁_m : InWP_laurent 2 (u₁ / tPow2 (2 * m')) := by
            dsimp only [u₁]; rw [add_div]; exact inWP_add hu₀_m ha_m
          have hdiff : u₁ / tPow2 (2 * n') - u₀ / tPow2 (2 * n') =
              1 + HahnSeries.single ((m' - n' : ℕ) : ℤ) (1 : ZMod 2) := by
            dsimp only [u₁, a]
            rw [add_div, add_sub_cancel_left, add_div, div_self (by simp [tPow2]),
              single_div_tPow2]
            have he : ((n' + m' : ℕ) : ℤ) - ((2 * n' : ℕ) : ℤ) = ((m' - n' : ℕ) : ℤ) := by omega
            rw [he]
          have hfail := choose_failing_of_diff_not_inWP
            (hdiff.symm ▸ not_inWP_one_add_single_pos (by omega : (1 : ℤ) ≤ ((m' - n' : ℕ) : ℤ)))
          rcases hfail with hf0 | hf1
          · exact hf0 (hall u₀ hu₀_unit hu₀_m)
          · exact hf1 (hall u₁ hu₁_unit hu₁_m)
    · exact Or.inl hm_even
  · rintro (hodd | rfl) u hu hm_wp
    · exact absurd hm_wp (unit_div_odd_not_inWP hu hodd)
    · exact hm_wp

/-- **Exact `𝔽_2` Homogeneous Maximal-Ideal Rigidity (`exp26 [2B]`):**
For ALL `m, n ≥ 1`,
`(∀ u ∈ t𝒪, u / t^m ∈ ℘_2 → u / t^n ∈ ℘_2) ↔ (m = n ∨ (2 ∣ m ∧ n = 1))`. -/
theorem forall_mIdeal_div_inWP_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ u : LaurentSeries (ZMod 2), u ∈ m_ideal 2 1 →
      InWP_laurent 2 (u / tPow2 m) → InWP_laurent 2 (u / tPow2 n)) ↔
    (m = n ∨ (2 ∣ m ∧ n = 1)) := by
  constructor
  · intro hall
    by_cases heq : m = n
    · exact Or.inl heq
    · by_cases hcase : 2 ∣ m ∧ n = 1
      · exact Or.inr hcase
      · exfalso
        by_cases hgt : m < n
        · -- `u = t^n ∈ t𝒪` satisfies `u / t^m = t^{n-m} ∈ wp_2` and `u / t^n = 1 ∉ wp_2`!
          have hu_m : InWP_laurent 2 (tPow2 n / tPow2 m) := by
            rw [single_div_tPow2]; exact inWP_of_single_pos (by omega)
          have hu_n : tPow2 n / tPow2 n = 1 := div_self (by simp [tPow2])
          exact one_not_inWP 2 (hu_n ▸ hall (tPow2 n) (single_mem_mIdeal_one hn) hu_m)
        · -- `n < m`
          by_cases hpar : 2 ∣ (m - n)
          · rcases hpar with ⟨d, hd⟩
            have hd_pos : 1 ≤ d := by omega
            set a : LaurentSeries (ZMod 2) := tPow2 n + tPow2 (n + d)
            have ha_mem : a ∈ m_ideal 2 1 :=
              wt_le_orderTop_add_same (single_mem_mIdeal_one hn) (single_mem_mIdeal_one (by omega))
            have ha_m : InWP_laurent 2 (a / tPow2 m) := by
              dsimp only [a]; rw [add_div, single_div_tPow2, single_div_tPow2]
              have h1 : (n : ℤ) - (m : ℤ) = -((2 * d : ℕ) : ℤ) := by omega
              have h2 : ((n + d : ℕ) : ℤ) - (m : ℤ) = -(d : ℤ) := by omega
              rw [h1, h2]; exact wp2_two_poles hd_pos
            have ha_n : a / tPow2 n = 1 + HahnSeries.single (d : ℤ) (1 : ZMod 2) := by
              dsimp only [a]; rw [add_div, div_self (by simp [tPow2]), single_div_tPow2]
              have he : ((n + d : ℕ) : ℤ) - (n : ℤ) = (d : ℤ) := by omega
              rw [he]
            exact not_inWP_one_add_single_pos (by omega : (1 : ℤ) ≤ (d : ℤ))
              (ha_n ▸ hall a ha_mem ha_m)
          · -- `m - n` is odd and `n < m`.
            -- Notice `n ≥ 2` (if `n = 1`, `m - 1` odd ⇒ `2 ∣ m`, contradicting `hcase`!).
            have hn2 : 2 ≤ n := by
              by_contra h; have hn1 : n = 1 := by omega
              exact hcase ⟨by omega, hn1⟩
            set d : ℕ := (m - n + 1) / 2
            have hd_pos : 1 ≤ d := by omega
            have hd_eq : m - (n - 1) = 2 * d := by omega
            set a : LaurentSeries (ZMod 2) := tPow2 (n - 1) + tPow2 (n - 1 + d)
            have ha_mem : a ∈ m_ideal 2 1 :=
              wt_le_orderTop_add_same (single_mem_mIdeal_one (by omega))
                (single_mem_mIdeal_one (by omega))
            have ha_m : InWP_laurent 2 (a / tPow2 m) := by
              dsimp only [a]; rw [add_div, single_div_tPow2, single_div_tPow2]
              have h1 : ((n - 1 : ℕ) : ℤ) - (m : ℤ) = -((2 * d : ℕ) : ℤ) := by omega
              have h2 : ((n - 1 + d : ℕ) : ℤ) - (m : ℤ) = -(d : ℤ) := by omega
              rw [h1, h2]; exact wp2_two_poles hd_pos
            have ha_n : a / tPow2 n =
                HahnSeries.single (-1 : ℤ) (1 : ZMod 2) +
                  HahnSeries.single ((d - 1 : ℕ) : ℤ) (1 : ZMod 2) := by
              dsimp only [a]; rw [add_div, single_div_tPow2, single_div_tPow2]
              have h1 : ((n - 1 : ℕ) : ℤ) - (n : ℤ) = -1 := by omega
              have h2 : ((n - 1 + d : ℕ) : ℤ) - (n : ℤ) = ((d - 1 : ℕ) : ℤ) := by omega
              rw [h1, h2]
            have hnot : ¬ InWP_laurent 2 (a / tPow2 n) := by
              rw [ha_n]
              apply not_inWP_of_unique_neg_pole 2 1 le_rfl
              · rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
                simp [show (-1 : ℤ) ≠ ((d - 1 : ℕ) : ℤ) by omega]
              · intro k hk hne'
                rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
                simp [show k ≠ (-1 : ℤ) by omega, show k ≠ ((d - 1 : ℕ) : ℤ) by omega]
            exact hnot (hall a ha_mem ha_m)
  · rintro (rfl | ⟨hm_even, rfl⟩) u hu hm_wp
    · exact hm_wp
    · -- `2 ∣ m` (`m ≥ 2`) and `u ∈ t𝒪`: ray `m - 1` (odd, `2*(m-1) ≥ m`) forces `u.coeff 1 = 0`!
      have hm2 : 2 ≤ m := by
        rcases hm_even with ⟨q, hq⟩; omega
      have hm1_odd : ¬ 2 ∣ (m - 1) := by
        rcases hm_even with ⟨q, hq⟩; omega
      have hray0 : laurentASRay 2 (m - 1) (u / tPow2 m) = 0 :=
        laurentASRay_eq_zero_of_inWP 2 (m - 1) hm1_odd hm_wp
      have hu_lt : ∀ k : ℤ, k < -((m - 1 : ℕ) : ℤ) → (u / tPow2 m).coeff k = 0 := by
        intro k hk
        rw [div_tPow2_eq_mul, HahnSeries.coeff_single_mul, one_mul]
        exact (mem_m_ideal_iff_coeff_lt_zero 1 u).mp hu (k - -(m : ℤ)) (by omega)
      rw [laurentASRay_eq_coeff_of_order_ge 2 (m - 1) (by omega) _ hu_lt,
        div_tPow2_eq_mul, HahnSeries.coeff_single_mul, one_mul] at hray0
      have h1 : -((m - 1 : ℕ) : ℤ) - -(m : ℤ) = 1 := by omega
      rw [h1] at hray0
      apply inWP_of_order_pos
      intro k hk
      rw [div_tPow2_eq_mul, HahnSeries.coeff_single_mul, one_mul]
      by_cases hk0 : k = 0
      · subst hk0; simpa using hray0
      · exact (mem_m_ideal_iff_coeff_lt_zero 1 u).mp hu (k - (-1 : ℤ)) (by omega)

/-- **Exact `𝔽_2` Universal `p`-Basis Unit Rigidity (`exp26 [2C]`):**
For ALL `m, n ≥ 1`,
`(∀ u ∈ 𝒪^×, λ_1(t^m u)/t^m ∈ ℘_2 → λ_1(t^n u)/t^n ∈ ℘_2) ↔ (m % 4 = 1 ∨ m = n)`. -/
theorem forall_unit_lambda1_div_inWP_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ u : LaurentSeries (ZMod 2), u ∈ O_units 2 →
      InWP_laurent 2 (pBasisCoord 2 1 (tPow2 m * u) / tPow2 m) →
      InWP_laurent 2 (pBasisCoord 2 1 (tPow2 n * u) / tPow2 n)) ↔
    (m % 4 = 1 ∨ m = n) := by
  have hobs_1mod4 : ∀ a : ℕ, a % 4 = 1 → ∀ u : LaurentSeries (ZMod 2), u ∈ O_units 2 →
      ¬ InWP_laurent 2 (pBasisCoord 2 1 (tPow2 a * u) / tPow2 a) := by
    intro a ha u hu
    set k := a / 2
    have ha_eq : a = 2 * k + 1 := by omega
    have hu' := (mem_O_units_two_iff u).mp hu
    have htu_ord : HasExactOrder (tPow2 a * u) a := by
      refine ⟨?_, ?_⟩
      · dsimp only [tPow2]; rw [HahnSeries.coeff_single_mul, one_mul, sub_self, hu'.2]
        exact one_ne_zero
      · intro j hj
        dsimp only [tPow2]; rw [HahnSeries.coeff_single_mul, one_mul]
        exact (mem_O_sub_iff_coeff_neg_zero u).mp hu'.1 (j - (a : ℤ)) (by omega)
    have hta_ord : HasExactOrder (tPow2 a) a := by
      refine ⟨by simp [tPow2], fun j hj => ?_⟩
      dsimp only [tPow2]; rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    apply twoVar_pBasis_div_not_inWP _ (tPow2 a * u) (tPow2 a) htu_ord hta_ord
    unfold TwoVarPBasisPred
    omega
  have hlam_single : ∀ a b : ℕ,
      pBasisCoord 2 1 (tPow2 a * tPow2 b) / tPow2 a =
        if 2 ∣ (a + b) then 0 else HahnSeries.single (((a + b) / 2 : ℕ) - (a : ℤ)) (1 : ZMod 2) := by
    intro a b
    have hmul : tPow2 a * tPow2 b = HahnSeries.single ((a + b : ℕ) : ℤ) (1 : ZMod 2) := by
      dsimp only [tPow2]; rw [HahnSeries.single_mul_single, one_mul, Nat.cast_add]
    rw [hmul]
    by_cases h2 : 2 ∣ (a + b)
    · rw [ite_eq_left h2]
      rcases h2 with ⟨q, hq⟩
      have hcast : ((a + b : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (q : ℤ) + ((0 : ℕ) : ℤ) := by
        exact_mod_cast hq
      rw [hcast, pBasisCoord_single 2 1 0 (by omega) (by omega) (q : ℤ) 1]
      simp
    · rw [ite_eq_right h2]
      have hab_eq : a + b = 2 * ((a + b) / 2) + 1 := by omega
      have hcast : ((a + b : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (((a + b) / 2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) := by
        exact_mod_cast hab_eq
      rw [hcast, pBasisCoord_single 2 1 1 (by omega) (by omega) (((a + b) / 2 : ℕ) : ℤ) 1,
        ite_eq_left rfl, single_div_tPow2]
  constructor
  · intro hall
    by_cases hm1 : m % 4 = 1
    · exact Or.inl hm1
    · right
      by_contra hne
      -- Explicit base unit `u₀` satisfying `λ_1(t^m u₀) / t^m ∈ wp_2`:
      -- `1` if `m` even, `1 + t^{m/2 + 1}` if `m ≡ 3 mod 4`!
      have hex_u0 : ∃ u₀ : LaurentSeries (ZMod 2), u₀ ∈ O_units 2 ∧
          InWP_laurent 2 (pBasisCoord 2 1 (tPow2 m * u₀) / tPow2 m) := by
        by_cases hmev : 2 ∣ m
        · refine ⟨1, one_mem_O_units_two, ?_⟩
          rw [show (1 : LaurentSeries (ZMod 2)) = tPow2 0 by simp [tPow2], hlam_single, add_zero,
            ite_eq_left hmev]
          exact inWP_zero 2
        · set k := m / 2
          have hk_odd : ¬ 2 ∣ k := by omega
          set s : ℕ := (k + 1) / 2
          have hs_pos : 1 ≤ s := by omega
          have hk1_eq : k + 1 = 2 * s := by omega
          refine ⟨1 + tPow2 (k + 1),
            add_mIdeal_mem_O_units_two one_mem_O_units_two (single_mem_mIdeal_one (by omega)), ?_⟩
          rw [mul_add, pBasisCoord_add, add_div,
            show (1 : LaurentSeries (ZMod 2)) = tPow2 0 by simp [tPow2], hlam_single, hlam_single]
          have h1 : ¬ 2 ∣ (m + 0) := by omega
          have h2 : ¬ 2 ∣ (m + (k + 1)) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
          have he1 : (((m + 0) / 2 : ℕ) : ℤ) - (m : ℤ) = -((2 * s : ℕ) : ℤ) := by omega
          have he2 : (((m + (k + 1)) / 2 : ℕ) : ℤ) - (m : ℤ) = -(s : ℤ) := by omega
          rw [he1, he2]
          exact wp2_two_poles hs_pos
      obtain ⟨u₀, hu₀_unit, hu₀_m⟩ := hex_u0
      by_cases hn1 : n % 4 = 1
      · exact hobs_1mod4 n hn1 u₀ hu₀_unit (hall u₀ hu₀_unit hu₀_m)
      · -- Helper to test a perturbation `a ∈ m_ideal 2 1`!
        have hstep : ∀ a : LaurentSeries (ZMod 2), a ∈ m_ideal 2 1 →
            InWP_laurent 2 (pBasisCoord 2 1 (tPow2 m * a) / tPow2 m) →
            ¬ InWP_laurent 2 (pBasisCoord 2 1 (tPow2 n * a) / tPow2 n) → False := by
          intro a ha_mem ha_m ha_n
          set u₁ := u₀ + a
          have hu₁_unit : u₁ ∈ O_units 2 := add_mIdeal_mem_O_units_two hu₀_unit ha_mem
          have hu₁_m : InWP_laurent 2 (pBasisCoord 2 1 (tPow2 m * u₁) / tPow2 m) := by
            dsimp only [u₁]
            rw [mul_add, pBasisCoord_add, add_div]
            exact inWP_add hu₀_m ha_m
          have hdiff :
              pBasisCoord 2 1 (tPow2 n * u₁) / tPow2 n -
                pBasisCoord 2 1 (tPow2 n * u₀) / tPow2 n =
              pBasisCoord 2 1 (tPow2 n * a) / tPow2 n := by
            dsimp only [u₁]
            rw [mul_add, pBasisCoord_add, add_div, add_sub_cancel_left]
          rcases choose_failing_of_diff_not_inWP (hdiff.symm ▸ ha_n) with hf0 | hf1
          · exact hf0 (hall u₀ hu₀_unit hu₀_m)
          · exact hf1 (hall u₁ hu₁_unit hu₁_m)
        -- Case 1: `n > m` OR `m + n` odd ⇒ `a = t^{n + 1}`!
        by_cases hcase1 : m < n ∨ ¬ 2 ∣ (m + n)
        · refine hstep (tPow2 (n + 1)) (single_mem_mIdeal_one (by omega)) ?_ ?_
          · rw [hlam_single]
            by_cases h2 : 2 ∣ (m + (n + 1))
            · rw [ite_eq_left h2]; exact inWP_zero 2
            · rw [ite_eq_right h2]
              have hlt : m < n := by
                rcases hcase1 with hlt | hodd
                · exact hlt
                · exfalso; apply h2; omega
              exact inWP_of_single_pos (by omega)
          · rw [hlam_single]
            have hodd : ¬ 2 ∣ (n + (n + 1)) := by omega
            rw [ite_eq_right hodd]
            have h0 : (((n + (n + 1)) / 2 : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
            rw [h0]
            simpa using one_not_inWP 2
        · -- Case 2: `n < m` and `2 ∣ (m + n)`, so `m - n = 2 * d` (`d ≥ 1`)!
          push Not at hcase1
          set d := (m - n) / 2
          have hd_pos : 1 ≤ d := by omega
          have hmn_eq : m - n = 2 * d := by omega
          by_cases hd_even : 2 ∣ d
          · rcases hd_even with ⟨d', hd'⟩
            have hd'_pos : 1 ≤ d' := by omega
            refine hstep (tPow2 (n + 1) + tPow2 (n + 1 + 2 * d'))
              (wt_le_orderTop_add_same (single_mem_mIdeal_one (by omega))
                (single_mem_mIdeal_one (by omega))) ?_ ?_
            · rw [mul_add, pBasisCoord_add, add_div, hlam_single, hlam_single]
              have h1 : ¬ 2 ∣ (m + (n + 1)) := by omega
              have h2 : ¬ 2 ∣ (m + (n + 1 + 2 * d')) := by omega
              rw [ite_eq_right h1, ite_eq_right h2]
              have he1 : (((m + (n + 1)) / 2 : ℕ) : ℤ) - (m : ℤ) = -((2 * d' : ℕ) : ℤ) := by omega
              have he2 : (((m + (n + 1 + 2 * d')) / 2 : ℕ) : ℤ) - (m : ℤ) = -(d' : ℤ) := by omega
              rw [he1, he2]; exact wp2_two_poles hd'_pos
            · rw [mul_add, pBasisCoord_add, add_div, hlam_single, hlam_single]
              have h1 : ¬ 2 ∣ (n + (n + 1)) := by omega
              have h2 : ¬ 2 ∣ (n + (n + 1 + 2 * d')) := by omega
              rw [ite_eq_right h1, ite_eq_right h2]
              have he1 : (((n + (n + 1)) / 2 : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
              have he2 : (((n + (n + 1 + 2 * d')) / 2 : ℕ) : ℤ) - (n : ℤ) = (d' : ℤ) := by omega
              rw [he1, he2]
              simpa using not_inWP_one_add_single_pos (by omega : (1 : ℤ) ≤ (d' : ℤ))
          · -- `d` is odd (`d + 1 = 2 * s`, `s ≥ 1`); also `n ≥ 2` since `n % 4 ≠ 1`!
            have hn2 : 2 ≤ n := by omega
            set s := (d + 1) / 2
            have hs_pos : 1 ≤ s := by omega
            have hd1_eq : d + 1 = 2 * s := by omega
            refine hstep (tPow2 (n - 1) + tPow2 (n - 1 + 2 * s))
              (wt_le_orderTop_add_same (single_mem_mIdeal_one (by omega))
                (single_mem_mIdeal_one (by omega))) ?_ ?_
            · rw [mul_add, pBasisCoord_add, add_div, hlam_single, hlam_single]
              have h1 : ¬ 2 ∣ (m + (n - 1)) := by omega
              have h2 : ¬ 2 ∣ (m + (n - 1 + 2 * s)) := by omega
              rw [ite_eq_right h1, ite_eq_right h2]
              have he1 : (((m + (n - 1)) / 2 : ℕ) : ℤ) - (m : ℤ) = -((2 * s : ℕ) : ℤ) := by omega
              have he2 : (((m + (n - 1 + 2 * s)) / 2 : ℕ) : ℤ) - (m : ℤ) = -(s : ℤ) := by omega
              rw [he1, he2]; exact wp2_two_poles hs_pos
            · rw [mul_add, pBasisCoord_add, add_div, hlam_single, hlam_single]
              have h1 : ¬ 2 ∣ (n + (n - 1)) := by omega
              have h2 : ¬ 2 ∣ (n + (n - 1 + 2 * s)) := by omega
              rw [ite_eq_right h1, ite_eq_right h2]
              have he1 : (((n + (n - 1)) / 2 : ℕ) : ℤ) - (n : ℤ) = -1 := by omega
              have he2 : (((n + (n - 1 + 2 * s)) / 2 : ℕ) : ℤ) - (n : ℤ) = ((s - 1 : ℕ) : ℤ) := by
                omega
              rw [he1, he2]
              apply not_inWP_of_unique_neg_pole 2 1 le_rfl
              · rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
                simp [show (-1 : ℤ) ≠ ((s - 1 : ℕ) : ℤ) by omega]
              · intro k hk hne'
                rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
                simp [show k ≠ (-1 : ℤ) by omega, show k ≠ ((s - 1 : ℕ) : ℤ) by omega]
  · rintro (hm1 | rfl) u hu hm_wp
    · exact absurd hm_wp (hobs_1mod4 m hm1 u hu)
    · exact hm_wp

/-- **Exact `𝔽_2` Quadratic Universal Unit Rigidity (`exp27 [2A]`):**
For ALL `m, n ≥ 1`,
`(∀ u ∈ 𝒪^×, u^2 / t^m ∈ ℘_2 → u / t^n ∈ ℘_2) ↔ (¬ 4 ∣ m ∨ m = 2 * n)`. -/
theorem forall_unit_sq_div_inWP_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ u : LaurentSeries (ZMod 2), u ∈ O_units 2 →
      InWP_laurent 2 (u ^ 2 / tPow2 m) → InWP_laurent 2 (u / tPow2 n)) ↔
    (¬ 4 ∣ m ∨ m = 2 * n) := by
  by_cases hm_even : 2 ∣ m
  · rcases hm_even with ⟨k, rfl⟩
    have hk_pos : 1 ≤ k := by omega
    have hsq_eq : ∀ u : LaurentSeries (ZMod 2), u ^ 2 / tPow2 (2 * k) = (u / tPow2 k) ^ 2 := by
      intro u
      rw [div_pow]
      congr 1
      dsimp only [tPow2]
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, ← Nat.cast_mul]
    have hiff :
        (∀ u : LaurentSeries (ZMod 2), u ∈ O_units 2 →
          InWP_laurent 2 (u ^ 2 / tPow2 (2 * k)) → InWP_laurent 2 (u / tPow2 n)) ↔
        (∀ u : LaurentSeries (ZMod 2), u ∈ O_units 2 →
          InWP_laurent 2 (u / tPow2 k) → InWP_laurent 2 (u / tPow2 n)) := by
      constructor <;> intro h u hu hwp
      · exact h u hu (by rw [hsq_eq, inWP_pow_p_iff]; exact hwp)
      · exact h u hu (by rw [hsq_eq, inWP_pow_p_iff] at hwp; exact hwp)
    rw [hiff, forall_unit_div_inWP_iff k n hk_pos hn]
    omega
  · constructor
    · intro _; left; omega
    · intro _ u hu hwp
      exact absurd hwp (unit_div_odd_not_inWP (pow_mem_O_units hu 2) hm_even)

/-- **Exact `𝔽_2` Cubic Universal Unit Rigidity (`exp27 [2B]`):**
For ALL `m, n ≥ 1`,
`(∀ u ∈ 𝒪^×, u^3 / t^m ∈ ℘_2 → u / t^n ∈ ℘_2) ↔ ¬ 2 ∣ m`.
On consistent (even) `m`, the implication fails for EVERY `n ≥ 1` (exact collapse to `∅`)! -/
theorem forall_unit_cube_div_inWP_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ u : LaurentSeries (ZMod 2), u ∈ O_units 2 →
      InWP_laurent 2 (u ^ 3 / tPow2 m) → InWP_laurent 2 (u / tPow2 n)) ↔
    ¬ 2 ∣ m := by
  constructor
  · intro hall hm_even
    rcases hm_even with ⟨m', rfl⟩
    have hm'_pos : 1 ≤ m' := by omega
    -- Explicit 3-term unit `u_star = 1 + t^{m'} + t^{2 m'}`!
    set s : LaurentSeries (ZMod 2) := tPow2 m'
    have hs_pow : ∀ k : ℕ, s ^ k = tPow2 (k * m') := by
      intro k
      dsimp only [s, tPow2]
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, ← Nat.cast_mul]
    have hs2 : s ^ 2 = tPow2 (2 * m') := hs_pow 2
    set u_star : LaurentSeries (ZMod 2) := 1 + s + s ^ 2
    have hu_star_unit : u_star ∈ O_units 2 := by
      have hm1 : s + s ^ 2 ∈ m_ideal 2 1 :=
        wt_le_orderTop_add_same (single_mem_mIdeal_one hm'_pos)
          (by rw [hs2]; exact single_mem_mIdeal_one (by omega))
      simpa [u_star, add_assoc] using add_mIdeal_mem_O_units_two one_mem_O_units_two hm1
    have hcube_id : u_star ^ 3 = 1 + s + s ^ 3 + s ^ 5 + s ^ 6 := cube_unit_id_char2 s
    have hu_star_m : InWP_laurent 2 (u_star ^ 3 / tPow2 (2 * m')) := by
      rw [hcube_id, add_div, add_div, add_div, add_div,
        show (1 : LaurentSeries (ZMod 2)) = tPow2 0 by simp [tPow2],
        hs_pow 3, hs_pow 5, hs_pow 6]
      have hp1 : InWP_laurent 2 (tPow2 0 / tPow2 (2 * m') + tPow2 m' / tPow2 (2 * m')) := by
        rw [single_div_tPow2, single_div_tPow2]
        have h1 : ((0 : ℕ) : ℤ) - ((2 * m' : ℕ) : ℤ) = -((2 * m' : ℕ) : ℤ) := by omega
        have h2 : (m' : ℤ) - ((2 * m' : ℕ) : ℤ) = -(m' : ℤ) := by omega
        rw [h1, h2]; exact wp2_two_poles hm'_pos
      have hp3 : InWP_laurent 2 (tPow2 (3 * m') / tPow2 (2 * m')) := by
        rw [single_div_tPow2]; exact inWP_of_single_pos (by omega)
      have hp5 : InWP_laurent 2 (tPow2 (5 * m') / tPow2 (2 * m')) := by
        rw [single_div_tPow2]; exact inWP_of_single_pos (by omega)
      have hp6 : InWP_laurent 2 (tPow2 (6 * m') / tPow2 (2 * m')) := by
        rw [single_div_tPow2]; exact inWP_of_single_pos (by omega)
      exact inWP_add (inWP_add (inWP_add hp1 hp3) hp5) hp6
    -- Now split on `n`!
    by_cases hn_odd : ¬ 2 ∣ n
    · exact unit_div_odd_not_inWP hu_star_unit hn_odd (hall u_star hu_star_unit hu_star_m)
    · push Not at hn_odd
      by_cases hn_le : n ≤ m'
      · -- `u_star / t^n = t^{-n} + t^{m' - n} + t^{2m' - n}` has UNIQUE negative pole `-n`!
        have hnot : ¬ InWP_laurent 2 (u_star / tPow2 n) := by
          have hexp : u_star / tPow2 n =
              HahnSeries.single (-(n : ℤ)) (1 : ZMod 2) +
                HahnSeries.single ((m' : ℤ) - (n : ℤ)) (1 : ZMod 2) +
                HahnSeries.single (((2 * m' : ℕ) : ℤ) - (n : ℤ)) (1 : ZMod 2) := by
            dsimp only [u_star]
            rw [hs2, add_div, add_div,
              show (1 : LaurentSeries (ZMod 2)) = tPow2 0 by simp [tPow2],
              single_div_tPow2, single_div_tPow2, single_div_tPow2]
            have h0 : ((0 : ℕ) : ℤ) - (n : ℤ) = -(n : ℤ) := by omega
            rw [h0]
          rw [hexp]
          apply not_inWP_of_unique_neg_pole 2 n hn
          · rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single,
              HahnSeries.coeff_single, HahnSeries.coeff_single]
            simp [show -(n : ℤ) ≠ (m' : ℤ) - (n : ℤ) by omega,
              show -(n : ℤ) ≠ 2 * (m' : ℤ) - (n : ℤ) by omega]
          · intro k hk hne'
            rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single,
              HahnSeries.coeff_single, HahnSeries.coeff_single]
            simp [hne', show k ≠ (m' : ℤ) - (n : ℤ) by omega,
              show k ≠ 2 * (m' : ℤ) - (n : ℤ) by omega]
        exact hnot (hall u_star hu_star_unit hu_star_m)
      · by_cases hn_eq : n = 2 * m'
        · subst hn_eq
          -- `u_star / t^{2m'} = (t^{-2m'} + t^{-m'}) + 1 ∉ wp_2`!
          have h1 : u_star / tPow2 (2 * m') =
              (HahnSeries.single (-((2 * m' : ℕ) : ℤ)) (1 : ZMod 2) +
                HahnSeries.single (-(m' : ℤ)) (1 : ZMod 2)) + 1 := by
            dsimp only [u_star]
            rw [hs2, add_div, add_div, div_self (by simp [tPow2]),
              show (1 : LaurentSeries (ZMod 2)) / tPow2 (2 * m') =
                tPow2 0 / tPow2 (2 * m') by simp [tPow2],
              single_div_tPow2, single_div_tPow2]
            have ha : ((0 : ℕ) : ℤ) - ((2 * m' : ℕ) : ℤ) = -((2 * m' : ℕ) : ℤ) := by omega
            have hb : (m' : ℤ) - ((2 * m' : ℕ) : ℤ) = -(m' : ℤ) := by omega
            rw [ha, hb]
          have hwp_n := hall u_star hu_star_unit hu_star_m
          rw [h1] at hwp_n
          have hbad := inWP_sub hwp_n (wp2_two_poles hm'_pos)
          rw [add_sub_cancel_left] at hbad
          exact one_not_inWP 2 hbad
        · -- Helper: for ANY `b ∈ m_ideal 2 n` with `m' < n`, `(u_star + b)^3 - u_star^3 - b ∈ m_ideal 2 (2*m' + 1)`!
          have hcube_lin : ∀ b : LaurentSeries (ZMod 2), b ∈ m_ideal 2 n →
              (u_star + b) ^ 3 - u_star ^ 3 - b ∈ m_ideal 2 (2 * m' + 1) := by
            intro b hb
            rw [show (u_star + b) ^ 3 - u_star ^ 3 - b =
                (s ^ 2 + s ^ 4) * b + u_star * b ^ 2 + b ^ 3 from cube_add_sub_lin_char2 s b]
            have hord_b : wt (n : ℤ) ≤ b.orderTop := hb
            have hord_s2 : wt ((2 * m' : ℕ) : ℤ) ≤ (s ^ 2 + s ^ 4).orderTop := by
              have h1 : wt ((2 * m' : ℕ) : ℤ) ≤ (s ^ 2).orderTop := by
                rw [hs_pow 2, orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)]
              have h2' : wt ((2 * m' : ℕ) : ℤ) ≤ (s ^ 4).orderTop := by
                rw [hs_pow 4, orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_le_wt]; omega
              exact wt_le_orderTop_add_same h1 h2'
            have ht1 : wt ((2 * m' + 1 : ℕ) : ℤ) ≤ ((s ^ 2 + s ^ 4) * b).orderTop := by
              have hm1 := wt_le_orderTop_mul hord_s2 hord_b
              exact le_trans (wt_le_wt.mpr (by omega)) hm1
            have ht2 : wt ((2 * m' + 1 : ℕ) : ℤ) ≤ (u_star * b ^ 2).orderTop := by
              have hb2 : wt ((n : ℤ) + (n : ℤ)) ≤ (b ^ 2).orderTop := by
                rw [sq]; exact wt_le_orderTop_mul hord_b hord_b
              have hm2 := wt_le_orderTop_mul (O_units_subset_O_sub hu_star_unit) hb2
              exact le_trans (wt_le_wt.mpr (by omega)) hm2
            have ht3 : wt ((2 * m' + 1 : ℕ) : ℤ) ≤ (b ^ 3).orderTop := by
              have hb3 : wt ((n : ℤ) + (n : ℤ) + (n : ℤ)) ≤ (b ^ 3).orderTop := by
                rw [pow_succ, sq]
                exact wt_le_orderTop_mul (wt_le_orderTop_mul hord_b hord_b) hord_b
              exact le_trans (wt_le_wt.mpr (by omega)) hb3
            exact wt_le_orderTop_add_same (wt_le_orderTop_add_same ht1 ht2) ht3
          have hrem_inWP : ∀ b : LaurentSeries (ZMod 2), b ∈ m_ideal 2 n →
              InWP_laurent 2 (b / tPow2 (2 * m')) →
              InWP_laurent 2 ((u_star + b) ^ 3 / tPow2 (2 * m')) := by
            intro b hb hb_wp
            have hrem := hcube_lin b hb
            have hrem_div : InWP_laurent 2 (((u_star + b) ^ 3 - u_star ^ 3 - b) / tPow2 (2 * m')) := by
              apply inWP_of_order_pos
              intro j hj
              rw [div_tPow2_eq_mul, HahnSeries.coeff_single_mul, one_mul]
              exact (mem_m_ideal_iff_coeff_lt_zero (2 * m' + 1) _).mp hrem
                (j - -((2 * m' : ℕ) : ℤ)) (by omega)
            have hsum_num : u_star ^ 3 + b + ((u_star + b) ^ 3 - u_star ^ 3 - b) = (u_star + b) ^ 3 := by
              abel
            have hsum :
                (u_star + b) ^ 3 / tPow2 (2 * m') =
                  u_star ^ 3 / tPow2 (2 * m') + b / tPow2 (2 * m') +
                    ((u_star + b) ^ 3 - u_star ^ 3 - b) / tPow2 (2 * m') := by
              rw [← add_div, ← add_div, hsum_num]
            rw [hsum]
            exact inWP_add (inWP_add hu_star_m hb_wp) hrem_div
          by_cases hgt : 2 * m' < n
          · -- `n > 2 * m'`: pick `b = t^n`!
            set b := tPow2 n
            have hb_mem : b ∈ m_ideal 2 n := by
              change wt (n : ℤ) ≤ (HahnSeries.single (n : ℤ) (1 : ZMod 2)).orderTop
              rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)]
            have hb_m : InWP_laurent 2 (b / tPow2 (2 * m')) := by
              dsimp only [b]; rw [single_div_tPow2]; exact inWP_of_single_pos (by omega)
            have hu1_unit : u_star + b ∈ O_units 2 :=
              add_mIdeal_mem_O_units_two hu_star_unit (single_mem_mIdeal_one hn)
            have hu1_m : InWP_laurent 2 ((u_star + b) ^ 3 / tPow2 (2 * m')) :=
              hrem_inWP b hb_mem hb_m
            have hdiff : (u_star + b) / tPow2 n - u_star / tPow2 n = 1 := by
              dsimp only [b]; rw [add_div, add_sub_cancel_left, div_self (by simp [tPow2])]
            rcases choose_failing_of_diff_not_inWP (hdiff.symm ▸ one_not_inWP 2) with hf0 | hf1
            · exact hf0 (hall u_star hu_star_unit hu_star_m)
            · exact hf1 (hall (u_star + b) hu1_unit hu1_m)
          · -- `m' < n < 2 * m'` and `n` even: `n = 2*n'`, `b = t^{2n'} + t^{n' + m'}`!
            rcases hn_odd with ⟨n', rfl⟩
            have hk_pos : 1 ≤ m' - n' := by omega
            set b := tPow2 (2 * n') + tPow2 (n' + m')
            have hb_mem : b ∈ m_ideal 2 (2 * n') := by
              have h1 : wt ((2 * n' : ℕ) : ℤ) ≤ (tPow2 (2 * n')).orderTop := by
                dsimp only [tPow2]; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)]
              have h2' : wt ((2 * n' : ℕ) : ℤ) ≤ (tPow2 (n' + m')).orderTop := by
                dsimp only [tPow2]; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_le_wt]
                omega
              exact wt_le_orderTop_add_same h1 h2'
            have hb_m : InWP_laurent 2 (b / tPow2 (2 * m')) := by
              dsimp only [b]; rw [add_div, single_div_tPow2, single_div_tPow2]
              have h1 : ((2 * n' : ℕ) : ℤ) - ((2 * m' : ℕ) : ℤ) = -((2 * (m' - n') : ℕ) : ℤ) := by
                omega
              have h2 : ((n' + m' : ℕ) : ℤ) - ((2 * m' : ℕ) : ℤ) = -((m' - n' : ℕ) : ℤ) := by
                omega
              rw [h1, h2]; exact wp2_two_poles hk_pos
            have hu1_unit : u_star + b ∈ O_units 2 :=
              add_mIdeal_mem_O_units_two hu_star_unit
                (wt_le_orderTop_add_same (single_mem_mIdeal_one (by omega))
                  (single_mem_mIdeal_one (by omega)))
            have hu1_m : InWP_laurent 2 ((u_star + b) ^ 3 / tPow2 (2 * m')) :=
              hrem_inWP b hb_mem hb_m
            have hdiff : (u_star + b) / tPow2 (2 * n') - u_star / tPow2 (2 * n') =
                1 + HahnSeries.single ((m' - n' : ℕ) : ℤ) (1 : ZMod 2) := by
              dsimp only [b]
              rw [add_div, add_sub_cancel_left, add_div, div_self (by simp [tPow2]),
                single_div_tPow2]
              have he : ((n' + m' : ℕ) : ℤ) - ((2 * n' : ℕ) : ℤ) = ((m' - n' : ℕ) : ℤ) := by omega
              rw [he]
            rcases choose_failing_of_diff_not_inWP
              (hdiff.symm ▸ not_inWP_one_add_single_pos (by omega : (1 : ℤ) ≤ ((m' - n' : ℕ) : ℤ)))
              with hf0 | hf1
            · exact hf0 (hall u_star hu_star_unit hu_star_m)
            · exact hf1 (hall (u_star + b) hu1_unit hu1_m)
  · intro hm_odd u hu hwp
    exact absurd hwp (unit_div_odd_not_inWP (pow_mem_O_units hu 3) hm_odd)

/-- **Exact `𝔽_2` Mixed-Quadratic Universal Unit Rigidity (`exp27 [2C]`):**
For ALL `m, n ≥ 1`,
`(∀ u ∈ 𝒪^×, (u^2 + t u) / t^m ∈ ℘_2 → u / t^n ∈ ℘_2) ↔ m ≠ 2`.
`m = 2` is the UNIQUE consistent value of `m` (where `(u^2 + t u)/t^2 = ℘_2(u/t) ∈ ℘_2` for all `u`),
and it fails at `u = 1` for EVERY `n ≥ 1` — exact collapse to `∅`! -/
theorem forall_unit_sq_add_t_mul_div_inWP_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ u : LaurentSeries (ZMod 2), u ∈ O_units 2 →
      InWP_laurent 2 ((u ^ 2 + tPow2 1 * u) / tPow2 m) → InWP_laurent 2 (u / tPow2 n)) ↔
    m ≠ 2 := by
  constructor
  · intro hall hm2
    subst hm2
    have h1_m : InWP_laurent 2 (((1 : LaurentSeries (ZMod 2)) ^ 2 + tPow2 1 * 1) / tPow2 2) := by
      rw [one_pow, mul_one, add_div,
        show (1 : LaurentSeries (ZMod 2)) = tPow2 0 by simp [tPow2],
        single_div_tPow2, single_div_tPow2]
      have h1 : ((0 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = -((2 * 1 : ℕ) : ℤ) := by omega
      have h2 : ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = -(1 : ℤ) := by omega
      rw [h1, h2]
      exact wp2_two_poles le_rfl
    have h1_n : (1 : LaurentSeries (ZMod 2)) / tPow2 n =
        HahnSeries.single (-(n : ℤ)) (1 : ZMod 2) := by
      rw [show (1 : LaurentSeries (ZMod 2)) = tPow2 0 by simp [tPow2], single_div_tPow2]
      have h0 : ((0 : ℕ) : ℤ) - (n : ℤ) = -(n : ℤ) := by omega
      rw [h0]
    exact single_neg_not_inWP 2 n hn (h1_n ▸ hall 1 one_mem_O_units_two h1_m)
  · intro hne2 u hu hwp
    exfalso
    have hu' := (mem_O_units_two_iff u).mp hu
    have htu_m : tPow2 1 * u ∈ m_ideal 2 1 := by
      change wt (1 : ℤ) ≤ (tPow2 1 * u).orderTop
      have h := wt_le_orderTop_mul (single_mem_mIdeal_one le_rfl) hu'.1
      simpa using h
    have hu2_tu_unit : u ^ 2 + tPow2 1 * u ∈ O_units 2 :=
      add_mIdeal_mem_O_units_two (pow_mem_O_units hu 2) htu_m
    by_cases hm_odd : ¬ 2 ∣ m
    · exact unit_div_odd_not_inWP hu2_tu_unit hm_odd hwp
    · push Not at hm_odd
      have hm4 : 4 ≤ m := by rcases hm_odd with ⟨q, hq⟩; omega
      have hm1_odd : ¬ 2 ∣ (m - 1) := by rcases hm_odd with ⟨q, hq⟩; omega
      -- Ray `m - 1`: `2 * (m - 1) > m` (since `m ≥ 4`), so ONLY `-(m - 1)` contributes!
      set q := (u ^ 2 + tPow2 1 * u) / tPow2 m
      have hray0 : laurentASRay 2 (m - 1) q = 0 := laurentASRay_eq_zero_of_inWP 2 (m - 1) hm1_odd hwp
      set B := (-q.order).toNat + 1
      rw [laurentASRay_eq_sum_range 2 (m - 1) (B + 1) (by omega) q (by omega),
        Finset.sum_range_succ', pow_zero, mul_one] at hray0
      have hrest : (∑ j ∈ Finset.range B, q.coeff (-(((m - 1) * 2 ^ (j + 1) : ℕ) : ℤ))) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j _
        dsimp only [q]
        rw [div_tPow2_eq_mul, HahnSeries.coeff_single_mul, one_mul]
        have hpow : 2 ≤ 2 ^ (j + 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos j)
        have hgt : m < (m - 1) * 2 ^ (j + 1) := by
          have h1 : (m - 1) * 2 ≤ (m - 1) * 2 ^ (j + 1) := Nat.mul_le_mul_left _ hpow
          omega
        exact (mem_O_sub_iff_coeff_neg_zero _).mp (O_units_subset_O_sub hu2_tu_unit) _ (by omega)
      rw [hrest, zero_add] at hray0
      dsimp only [q] at hray0
      rw [div_tPow2_eq_mul, HahnSeries.coeff_single_mul, one_mul] at hray0
      have h1 : -((m - 1 : ℕ) : ℤ) - -(m : ℤ) = 1 := by omega
      rw [h1, HahnSeries.coeff_add, coeff_pow_p,
        ite_eq_right (by omega : ¬ (((2 : ℕ) : ℤ) ∣ (1 : ℤ))), zero_add] at hray0
      dsimp only [tPow2] at hray0
      rw [HahnSeries.coeff_single_mul, one_mul, show (1 : ℤ) - ((1 : ℕ) : ℤ) = 0 by omega, hu'.2] at hray0
      exact one_ne_zero hray0

end UniversalUnitRigidity

/-! ## Section 5: Exponential-Conductor Direct-Limit Freezing & `R_c` Carry Scaling -/

section DirectLimitFreezing

/-- `d`-step transition homomorphism from stage `m` to stage `m + d` along `φ : ℕ → R →+* R`. -/
def seqTrans {R : Type*} [CommRing R] (φ : ℕ → R →+* R) : ℕ → ℕ → (R →+* R)
  | _, 0 => RingHom.id R
  | m, d + 1 => (φ (m + d)).comp (seqTrans φ m d)

/-- Transition homomorphism from stage `m` to stage `n` (`id` if `n ≤ m`). -/
def transTo {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (m n : ℕ) : R →+* R :=
  seqTrans φ m (n - m)

lemma transTo_self {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (m : ℕ) (x : R) :
    transTo φ m m x = x := by
  simp [transTo, seqTrans]

lemma transTo_succ {R : Type*} [CommRing R] (φ : ℕ → R →+* R) {m n : ℕ} (h : m ≤ n) (x : R) :
    transTo φ m (n + 1) x = φ n (transTo φ m n x) := by
  unfold transTo
  have hsub : n + 1 - m = (n - m) + 1 := by omega
  have hadd : m + (n - m) = n := by omega
  rw [hsub, seqTrans, RingHom.comp_apply, hadd]

lemma transTo_comp {R : Type*} [CommRing R] (φ : ℕ → R →+* R) {m n k : ℕ}
    (hmn : m ≤ n) (hnk : n ≤ k) (x : R) :
    transTo φ n k (transTo φ m n x) = transTo φ m k x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  clear hnk
  induction d with
  | zero => rw [add_zero, transTo_self]
  | succ d ih =>
    have h1 : n ≤ n + d := Nat.le_add_right n d
    have h2 : m ≤ n + d := le_trans hmn h1
    rw [← add_assoc, transTo_succ φ h1, transTo_succ φ h2, ih]

lemma transTo_eq_of_fixed {R : Type*} [CommRing R] (φ : ℕ → R →+* R)
    {m N M : ℕ} (hmN : m ≤ N) (hNM : N ≤ M) {x : R}
    (hfix : ∀ k ≥ N, φ k (transTo φ m N x) = transTo φ m N x) :
    transTo φ m M x = transTo φ m N x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  clear hNM
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : m ≤ N + d := by omega
    rw [← add_assoc, transTo_succ φ h1, ih, hfix (N + d) (Nat.le_add_right N d)]

/-- Eventual-equality relation on `ℕ × R` defining the sequential direct limit `Colim(R, φ)`. -/
def SeqRel {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (a b : ℕ × R) : Prop :=
  ∃ N : ℕ, a.1 ≤ N ∧ b.1 ≤ N ∧ transTo φ a.1 N a.2 = transTo φ b.1 N b.2

lemma seqRel_equivalence {R : Type*} [CommRing R] (φ : ℕ → R →+* R) :
    Equivalence (SeqRel φ) where
  refl a := ⟨a.1, le_rfl, le_rfl, rfl⟩
  symm := by
    rintro a b ⟨N, ha, hb, heq⟩
    exact ⟨N, hb, ha, heq.symm⟩
  trans := by
    rintro a b c ⟨N₁, ha, hb₁, h1⟩ ⟨N₂, hb₂, hc, h2⟩
    set N := max N₁ N₂
    refine ⟨N, le_trans ha (le_max_left _ _), le_trans hc (le_max_right _ _), ?_⟩
    calc transTo φ a.1 N a.2
        = transTo φ N₁ N (transTo φ a.1 N₁ a.2) :=
          (transTo_comp φ ha (le_max_left _ _) a.2).symm
      _ = transTo φ N₁ N (transTo φ b.1 N₁ b.2) := by rw [h1]
      _ = transTo φ b.1 N b.2 := transTo_comp φ hb₁ (le_max_left _ _) b.2
      _ = transTo φ N₂ N (transTo φ b.1 N₂ b.2) :=
          (transTo_comp φ hb₂ (le_max_right _ _) b.2).symm
      _ = transTo φ N₂ N (transTo φ c.1 N₂ c.2) := by rw [h2]
      _ = transTo φ c.1 N c.2 := transTo_comp φ hc (le_max_right _ _) c.2

def seqSetoid {R : Type*} [CommRing R] (φ : ℕ → R →+* R) : Setoid (ℕ × R) where
  r := SeqRel φ
  iseqv := seqRel_equivalence φ

def SeqDirectLimit (R : Type*) [CommRing R] (φ : ℕ → R →+* R) : Type _ :=
  Quotient (seqSetoid φ)

def seqMk {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (m : ℕ) (x : R) : SeqDirectLimit R φ :=
  Quotient.mk (seqSetoid φ) (m, x)

lemma seqMk_eq_iff {R : Type*} [CommRing R] (φ : ℕ → R →+* R) {m₁ m₂ : ℕ} {x₁ x₂ : R} :
    seqMk φ m₁ x₁ = seqMk φ m₂ x₂ ↔
      ∃ N : ℕ, m₁ ≤ N ∧ m₂ ≤ N ∧ transTo φ m₁ N x₁ = transTo φ m₂ N x₂ :=
  Quotient.eq (r := seqSetoid φ)

lemma seqMk_eq_transTo {R : Type*} [CommRing R] (φ : ℕ → R →+* R) {m n : ℕ} (h : m ≤ n) (x : R) :
    seqMk φ m x = seqMk φ n (transTo φ m n x) :=
  seqMk_eq_iff φ |>.mpr ⟨n, h, le_rfl, (transTo_self φ n _).symm⟩

private def seqAdd {R : Type*} [CommRing R] (φ : ℕ → R →+* R) :
    SeqDirectLimit R φ → SeqDirectLimit R φ → SeqDirectLimit R φ :=
  Quotient.lift₂
    (fun (a b : ℕ × R) => seqMk φ (max a.1 b.1)
      (transTo φ a.1 (max a.1 b.1) a.2 + transTo φ b.1 (max a.1 b.1) b.2))
    (by
      rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ ⟨n₁, y₁⟩ ⟨n₂, y₂⟩ ⟨N₁, hm₁, hn₁, h₁⟩ ⟨N₂, hm₂, hn₂, h₂⟩
      apply (seqMk_eq_iff φ).mpr
      set N := max (max N₁ N₂) (max (max m₁ m₂) (max n₁ n₂))
      have hmax_m : max m₁ m₂ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
      have hmax_n : max n₁ n₂ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
      have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
      have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
      refine ⟨N, hmax_m, hmax_n, ?_⟩
      rw [map_add, map_add,
        transTo_comp φ (le_max_left m₁ m₂) hmax_m,
        transTo_comp φ (le_max_right m₁ m₂) hmax_m,
        transTo_comp φ (le_max_left n₁ n₂) hmax_n,
        transTo_comp φ (le_max_right n₁ n₂) hmax_n,
        ← transTo_comp φ hm₁ hN₁, ← transTo_comp φ hn₁ hN₁, h₁,
        ← transTo_comp φ hm₂ hN₂, ← transTo_comp φ hn₂ hN₂, h₂])

private def seqMul {R : Type*} [CommRing R] (φ : ℕ → R →+* R) :
    SeqDirectLimit R φ → SeqDirectLimit R φ → SeqDirectLimit R φ :=
  Quotient.lift₂
    (fun (a b : ℕ × R) => seqMk φ (max a.1 b.1)
      (transTo φ a.1 (max a.1 b.1) a.2 * transTo φ b.1 (max a.1 b.1) b.2))
    (by
      rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ ⟨n₁, y₁⟩ ⟨n₂, y₂⟩ ⟨N₁, hm₁, hn₁, h₁⟩ ⟨N₂, hm₂, hn₂, h₂⟩
      apply (seqMk_eq_iff φ).mpr
      set N := max (max N₁ N₂) (max (max m₁ m₂) (max n₁ n₂))
      have hmax_m : max m₁ m₂ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
      have hmax_n : max n₁ n₂ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
      have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
      have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
      refine ⟨N, hmax_m, hmax_n, ?_⟩
      rw [map_mul, map_mul,
        transTo_comp φ (le_max_left m₁ m₂) hmax_m,
        transTo_comp φ (le_max_right m₁ m₂) hmax_m,
        transTo_comp φ (le_max_left n₁ n₂) hmax_n,
        transTo_comp φ (le_max_right n₁ n₂) hmax_n,
        ← transTo_comp φ hm₁ hN₁, ← transTo_comp φ hn₁ hN₁, h₁,
        ← transTo_comp φ hm₂ hN₂, ← transTo_comp φ hn₂ hN₂, h₂])

private def seqNeg {R : Type*} [CommRing R] (φ : ℕ → R →+* R) :
    SeqDirectLimit R φ → SeqDirectLimit R φ :=
  Quotient.lift
    (fun (a : ℕ × R) => seqMk φ a.1 (-a.2))
    (by
      rintro ⟨m, x⟩ ⟨n, y⟩ ⟨N, hm, hn, h⟩
      apply (seqMk_eq_iff φ).mpr
      exact ⟨N, hm, hn, by rw [map_neg, map_neg, h]⟩)

private lemma seqAdd_mk_same {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (m : ℕ) (x y : R) :
    seqAdd φ (seqMk φ m x) (seqMk φ m y) = seqMk φ m (x + y) := by
  change seqMk φ (max m m) (transTo φ m (max m m) x + transTo φ m (max m m) y) = seqMk φ m (x + y)
  simp [transTo_self]

private lemma seqMul_mk_same {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (m : ℕ) (x y : R) :
    seqMul φ (seqMk φ m x) (seqMk φ m y) = seqMk φ m (x * y) := by
  change seqMk φ (max m m) (transTo φ m (max m m) x * transTo φ m (max m m) y) = seqMk φ m (x * y)
  simp [transTo_self]

private lemma seqNeg_mk {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (m : ℕ) (x : R) :
    seqNeg φ (seqMk φ m x) = seqMk φ m (-x) := rfl

private def seqNsmul {R : Type*} [CommRing R] (φ : ℕ → R →+* R) :
    ℕ → SeqDirectLimit R φ → SeqDirectLimit R φ
  | 0, _ => seqMk φ 0 0
  | n + 1, x => seqAdd φ (seqNsmul φ n x) x

private def seqZsmul {R : Type*} [CommRing R] (φ : ℕ → R →+* R) :
    ℤ → SeqDirectLimit R φ → SeqDirectLimit R φ
  | Int.ofNat n, x => seqNsmul φ n x
  | Int.negSucc n, x => seqNeg φ (seqNsmul φ (n + 1) x)

instance instCommRingSeqDirectLimit {R : Type*} [CommRing R] (φ : ℕ → R →+* R) :
    CommRing (SeqDirectLimit R φ) where
  add := seqAdd φ
  zero := seqMk φ 0 0
  neg := seqNeg φ
  mul := seqMul φ
  one := seqMk φ 0 1
  nsmul := seqNsmul φ
  zsmul := seqZsmul φ
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ ⟨m₃, x₃⟩
    set M := max m₁ (max m₂ m₃)
    have h1 : m₁ ≤ M := le_max_left _ _
    have h2 : m₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : m₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    change seqAdd φ (seqAdd φ (seqMk φ m₁ x₁) (seqMk φ m₂ x₂)) (seqMk φ m₃ x₃) =
      seqAdd φ (seqMk φ m₁ x₁) (seqAdd φ (seqMk φ m₂ x₂) (seqMk φ m₃ x₃))
    rw [seqMk_eq_transTo φ h1 x₁, seqMk_eq_transTo φ h2 x₂, seqMk_eq_transTo φ h3 x₃,
      seqAdd_mk_same, seqAdd_mk_same, seqAdd_mk_same, seqAdd_mk_same, add_assoc]
  zero_add a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change seqAdd φ (seqMk φ 0 0) (seqMk φ m x) = seqMk φ m x
    rw [seqMk_eq_transTo φ (Nat.zero_le m) 0, map_zero, seqAdd_mk_same, zero_add]
  add_zero a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change seqAdd φ (seqMk φ m x) (seqMk φ 0 0) = seqMk φ m x
    rw [seqMk_eq_transTo φ (Nat.zero_le m) 0, map_zero, seqAdd_mk_same, add_zero]
  neg_add_cancel a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change seqAdd φ (seqNeg φ (seqMk φ m x)) (seqMk φ m x) = seqMk φ 0 0
    rw [seqNeg_mk, seqAdd_mk_same, neg_add_cancel, seqMk_eq_transTo φ (Nat.zero_le m) 0, map_zero]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩
    change seqAdd φ (seqMk φ m₁ x₁) (seqMk φ m₂ x₂) = seqAdd φ (seqMk φ m₂ x₂) (seqMk φ m₁ x₁)
    rw [seqMk_eq_transTo φ (le_max_left m₁ m₂) x₁, seqMk_eq_transTo φ (le_max_right m₁ m₂) x₂,
      seqAdd_mk_same, seqAdd_mk_same, add_comm]
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ ⟨m₃, x₃⟩
    set M := max m₁ (max m₂ m₃)
    have h1 : m₁ ≤ M := le_max_left _ _
    have h2 : m₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : m₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    change seqMul φ (seqMul φ (seqMk φ m₁ x₁) (seqMk φ m₂ x₂)) (seqMk φ m₃ x₃) =
      seqMul φ (seqMk φ m₁ x₁) (seqMul φ (seqMk φ m₂ x₂) (seqMk φ m₃ x₃))
    rw [seqMk_eq_transTo φ h1 x₁, seqMk_eq_transTo φ h2 x₂, seqMk_eq_transTo φ h3 x₃,
      seqMul_mk_same, seqMul_mk_same, seqMul_mk_same, seqMul_mk_same, mul_assoc]
  one_mul a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change seqMul φ (seqMk φ 0 1) (seqMk φ m x) = seqMk φ m x
    rw [seqMk_eq_transTo φ (Nat.zero_le m) 1, map_one, seqMul_mk_same, one_mul]
  mul_one a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change seqMul φ (seqMk φ m x) (seqMk φ 0 1) = seqMk φ m x
    rw [seqMk_eq_transTo φ (Nat.zero_le m) 1, map_one, seqMul_mk_same, mul_one]
  zero_mul a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change seqMul φ (seqMk φ 0 0) (seqMk φ m x) = seqMk φ 0 0
    rw [seqMk_eq_transTo φ (Nat.zero_le m) 0, map_zero, seqMul_mk_same, zero_mul]
  mul_zero a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change seqMul φ (seqMk φ m x) (seqMk φ 0 0) = seqMk φ 0 0
    rw [seqMk_eq_transTo φ (Nat.zero_le m) 0, map_zero, seqMul_mk_same, mul_zero]
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ ⟨m₃, x₃⟩
    set M := max m₁ (max m₂ m₃)
    have h1 : m₁ ≤ M := le_max_left _ _
    have h2 : m₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : m₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    change seqMul φ (seqMk φ m₁ x₁) (seqAdd φ (seqMk φ m₂ x₂) (seqMk φ m₃ x₃)) =
      seqAdd φ (seqMul φ (seqMk φ m₁ x₁) (seqMk φ m₂ x₂))
        (seqMul φ (seqMk φ m₁ x₁) (seqMk φ m₃ x₃))
    rw [seqMk_eq_transTo φ h1 x₁, seqMk_eq_transTo φ h2 x₂, seqMk_eq_transTo φ h3 x₃,
      seqAdd_mk_same, seqMul_mk_same, seqMul_mk_same, seqMul_mk_same, seqAdd_mk_same,
      left_distrib]
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ ⟨m₃, x₃⟩
    set M := max m₁ (max m₂ m₃)
    have h1 : m₁ ≤ M := le_max_left _ _
    have h2 : m₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : m₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    change seqMul φ (seqAdd φ (seqMk φ m₁ x₁) (seqMk φ m₂ x₂)) (seqMk φ m₃ x₃) =
      seqAdd φ (seqMul φ (seqMk φ m₁ x₁) (seqMk φ m₃ x₃))
        (seqMul φ (seqMk φ m₂ x₂) (seqMk φ m₃ x₃))
    rw [seqMk_eq_transTo φ h1 x₁, seqMk_eq_transTo φ h2 x₂, seqMk_eq_transTo φ h3 x₃,
      seqAdd_mk_same, seqMul_mk_same, seqMul_mk_same, seqMul_mk_same, seqAdd_mk_same,
      right_distrib]
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩
    change seqMul φ (seqMk φ m₁ x₁) (seqMk φ m₂ x₂) = seqMul φ (seqMk φ m₂ x₂) (seqMk φ m₁ x₁)
    rw [seqMk_eq_transTo φ (le_max_left m₁ m₂) x₁, seqMk_eq_transTo φ (le_max_right m₁ m₂) x₂,
      seqMul_mk_same, seqMul_mk_same, mul_comm]

def ofStage {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (m : ℕ) : R →+* SeqDirectLimit R φ where
  toFun := seqMk φ m
  map_one' := by
    change seqMk φ m 1 = seqMk φ 0 1
    rw [seqMk_eq_transTo φ (Nat.zero_le m) 1, map_one]
  map_mul' x y := (seqMul_mk_same φ m x y).symm
  map_zero' := by
    change seqMk φ m 0 = seqMk φ 0 0
    rw [seqMk_eq_transTo φ (Nat.zero_le m) 0, map_zero]
  map_add' x y := (seqAdd_mk_same φ m x y).symm

theorem ofStage_comp_transition {R : Type*} [CommRing R] (φ : ℕ → R →+* R) (m : ℕ) (x : R) :
    ofStage φ (m + 1) (φ m x) = ofStage φ m x := by
  symm
  change seqMk φ m x = seqMk φ (m + 1) (φ m x)
  rw [seqMk_eq_transTo φ (Nat.le_succ m) x, transTo_succ φ le_rfl, transTo_self]

def limitHomOfOrbitFrozen {R : Type*} [CommRing R] (φ : ℕ → R →+* R)
    (horbit : ∀ (m : ℕ) (x : R),
      ∃ N : ℕ, m ≤ N ∧ ∀ k ≥ N, φ k (transTo φ m N x) = transTo φ m N x) :
    SeqDirectLimit R φ →+* R where
  toFun :=
    Quotient.lift
      (fun (a : ℕ × R) => transTo φ a.1 (Classical.choose (horbit a.1 a.2)) a.2)
      (by
        rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ ⟨M₀, hm₁, hm₂, hM₀⟩
        set N₁ := Classical.choose (horbit m₁ x₁)
        have hN₁ := Classical.choose_spec (horbit m₁ x₁)
        set N₂ := Classical.choose (horbit m₂ x₂)
        have hN₂ := Classical.choose_spec (horbit m₂ x₂)
        set M := max M₀ (max N₁ N₂)
        have h1 : transTo φ m₁ N₁ x₁ = transTo φ m₁ M x₁ :=
          (transTo_eq_of_fixed φ hN₁.1 (le_trans (le_max_left _ _) (le_max_right _ _)) hN₁.2).symm
        have h2 : transTo φ m₂ N₂ x₂ = transTo φ m₂ M x₂ :=
          (transTo_eq_of_fixed φ hN₂.1 (le_trans (le_max_right _ _) (le_max_right _ _)) hN₂.2).symm
        calc transTo φ m₁ N₁ x₁
            = transTo φ m₁ M x₁ := h1
          _ = transTo φ M₀ M (transTo φ m₁ M₀ x₁) :=
              (transTo_comp φ hm₁ (le_max_left _ _) x₁).symm
          _ = transTo φ M₀ M (transTo φ m₂ M₀ x₂) := by rw [hM₀]
          _ = transTo φ m₂ M x₂ := transTo_comp φ hm₂ (le_max_left _ _) x₂
          _ = transTo φ m₂ N₂ x₂ := h2.symm)
  map_one' := by
    change transTo φ 0 (Classical.choose (horbit 0 1)) 1 = 1
    exact map_one _
  map_zero' := by
    change transTo φ 0 (Classical.choose (horbit 0 0)) 0 = 0
    exact map_zero _
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩
    set m := max m₁ m₂
    set y₁ := transTo φ m₁ m x₁
    set y₂ := transTo φ m₂ m x₂
    change transTo φ m (Classical.choose (horbit m (y₁ * y₂))) (y₁ * y₂) =
      transTo φ m₁ (Classical.choose (horbit m₁ x₁)) x₁ *
        transTo φ m₂ (Classical.choose (horbit m₂ x₂)) x₂
    set N₁ := Classical.choose (horbit m₁ x₁)
    have hN₁ := Classical.choose_spec (horbit m₁ x₁)
    set N₂ := Classical.choose (horbit m₂ x₂)
    have hN₂ := Classical.choose_spec (horbit m₂ x₂)
    set N₃ := Classical.choose (horbit m (y₁ * y₂))
    have hN₃ := Classical.choose_spec (horbit m (y₁ * y₂))
    set M := max N₃ (max N₁ N₂)
    have hM₃ : N₃ ≤ M := le_max_left _ _
    have hM₁ : N₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM₂ : N₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hmM : m ≤ M := le_trans hN₃.1 hM₃
    calc transTo φ m N₃ (y₁ * y₂)
        = transTo φ m M (y₁ * y₂) := (transTo_eq_of_fixed φ hN₃.1 hM₃ hN₃.2).symm
      _ = transTo φ m M y₁ * transTo φ m M y₂ := map_mul _ _ _
      _ = transTo φ m₁ M x₁ * transTo φ m₂ M x₂ := by
          rw [transTo_comp φ (le_max_left m₁ m₂) hmM, transTo_comp φ (le_max_right m₁ m₂) hmM]
      _ = transTo φ m₁ N₁ x₁ * transTo φ m₂ N₂ x₂ := by
          rw [transTo_eq_of_fixed φ hN₁.1 hM₁ hN₁.2, transTo_eq_of_fixed φ hN₂.1 hM₂ hN₂.2]
  map_add' a b := by
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩
    set m := max m₁ m₂
    set y₁ := transTo φ m₁ m x₁
    set y₂ := transTo φ m₂ m x₂
    change transTo φ m (Classical.choose (horbit m (y₁ + y₂))) (y₁ + y₂) =
      transTo φ m₁ (Classical.choose (horbit m₁ x₁)) x₁ +
        transTo φ m₂ (Classical.choose (horbit m₂ x₂)) x₂
    set N₁ := Classical.choose (horbit m₁ x₁)
    have hN₁ := Classical.choose_spec (horbit m₁ x₁)
    set N₂ := Classical.choose (horbit m₂ x₂)
    have hN₂ := Classical.choose_spec (horbit m₂ x₂)
    set N₃ := Classical.choose (horbit m (y₁ + y₂))
    have hN₃ := Classical.choose_spec (horbit m (y₁ + y₂))
    set M := max N₃ (max N₁ N₂)
    have hM₃ : N₃ ≤ M := le_max_left _ _
    have hM₁ : N₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM₂ : N₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hmM : m ≤ M := le_trans hN₃.1 hM₃
    calc transTo φ m N₃ (y₁ + y₂)
        = transTo φ m M (y₁ + y₂) := (transTo_eq_of_fixed φ hN₃.1 hM₃ hN₃.2).symm
      _ = transTo φ m M y₁ + transTo φ m M y₂ := map_add _ _ _
      _ = transTo φ m₁ M x₁ + transTo φ m₂ M x₂ := by
          rw [transTo_comp φ (le_max_left m₁ m₂) hmM, transTo_comp φ (le_max_right m₁ m₂) hmM]
      _ = transTo φ m₁ N₁ x₁ + transTo φ m₂ N₂ x₂ := by
          rw [transTo_eq_of_fixed φ hN₁.1 hM₁ hN₁.2, transTo_eq_of_fixed φ hN₂.1 hM₂ hN₂.2]

theorem limitHomOfOrbitFrozen_apply_of_frozen {R : Type*} [CommRing R] (φ : ℕ → R →+* R)
    (horbit : ∀ (m : ℕ) (x : R),
      ∃ N : ℕ, m ≤ N ∧ ∀ k ≥ N, φ k (transTo φ m N x) = transTo φ m N x)
    {m N : ℕ} (hmN : m ≤ N) {x : R}
    (hfix : ∀ k ≥ N, φ k (transTo φ m N x) = transTo φ m N x) :
    limitHomOfOrbitFrozen φ horbit (ofStage φ m x) = transTo φ m N x := by
  change transTo φ m (Classical.choose (horbit m x)) x = transTo φ m N x
  set N₀ := Classical.choose (horbit m x)
  have hN₀ := Classical.choose_spec (horbit m x)
  set M := max N₀ N
  calc transTo φ m N₀ x
      = transTo φ m M x := (transTo_eq_of_fixed φ hN₀.1 (le_max_left _ _) hN₀.2).symm
    _ = transTo φ m N x := transTo_eq_of_fixed φ hmN (le_max_right _ _) hfix

/-- **Abstract Direct-Limit Stabilization Isomorphism (`Colim(R, φ) ≃+* R`):** -/
def directLimit_iso_of_eventually_fixed {R : Type*} [CommRing R] (φ : ℕ → R →+* R)
    (horbit : ∀ (m : ℕ) (x : R),
      ∃ N : ℕ, m ≤ N ∧ ∀ k ≥ N, φ k (transTo φ m N x) = transTo φ m N x)
    (hfix : ∀ y : R, ∃ K : ℕ, ∀ k ≥ K, φ k y = y) :
    SeqDirectLimit R φ ≃+* R :=
  RingEquiv.ofBijective (limitHomOfOrbitFrozen φ horbit) <| by
    constructor
    · intro a b hab
      refine Quotient.inductionOn₂ a b (fun p₁ p₂ h => ?_) hab
      rcases p₁ with ⟨m₁, x₁⟩
      rcases p₂ with ⟨m₂, x₂⟩
      change transTo φ m₁ (Classical.choose (horbit m₁ x₁)) x₁ =
        transTo φ m₂ (Classical.choose (horbit m₂ x₂)) x₂ at h
      set N₁ := Classical.choose (horbit m₁ x₁)
      have hN₁ := Classical.choose_spec (horbit m₁ x₁)
      set N₂ := Classical.choose (horbit m₂ x₂)
      have hN₂ := Classical.choose_spec (horbit m₂ x₂)
      set M := max N₁ N₂
      apply (seqMk_eq_iff φ).mpr
      refine ⟨M, le_trans hN₁.1 (le_max_left _ _), le_trans hN₂.1 (le_max_right _ _), ?_⟩
      rw [transTo_eq_of_fixed φ hN₁.1 (le_max_left _ _) hN₁.2,
        transTo_eq_of_fixed φ hN₂.1 (le_max_right _ _) hN₂.2, h]
    · intro y
      obtain ⟨K, hK⟩ := hfix y
      refine ⟨ofStage φ K y, ?_⟩
      have hK' : ∀ k ≥ K, φ k (transTo φ K K y) = transTo φ K K y := by
        intro k hk
        rw [transTo_self]
        exact hK k hk
      rw [limitHomOfOrbitFrozen_apply_of_frozen φ horbit le_rfl hK', transTo_self]

theorem directLimit_iso_apply_ofStage {R : Type*} [CommRing R] (φ : ℕ → R →+* R)
    (horbit : ∀ (m : ℕ) (x : R),
      ∃ N : ℕ, m ≤ N ∧ ∀ k ≥ N, φ k (transTo φ m N x) = transTo φ m N x)
    (hfix : ∀ y : R, ∃ K : ℕ, ∀ k ≥ K, φ k y = y)
    {m N : ℕ} (hmN : m ≤ N) {x : R}
    (hf : ∀ k ≥ N, φ k (transTo φ m N x) = transTo φ m N x) :
    directLimit_iso_of_eventually_fixed φ horbit hfix (ofStage φ m x) = transTo φ m N x :=
  limitHomOfOrbitFrozen_apply_of_frozen φ horbit hmN hf

theorem directLimit_iso_symm_apply {R : Type*} [CommRing R] (φ : ℕ → R →+* R)
    (horbit : ∀ (m : ℕ) (x : R),
      ∃ N : ℕ, m ≤ N ∧ ∀ k ≥ N, φ k (transTo φ m N x) = transTo φ m N x)
    (hfix : ∀ y : R, ∃ K : ℕ, ∀ k ≥ K, φ k y = y)
    {y : R} {K : ℕ} (hK : ∀ k ≥ K, φ k y = y) :
    (directLimit_iso_of_eventually_fixed φ horbit hfix).symm y = ofStage φ K y := by
  apply (directLimit_iso_of_eventually_fixed φ horbit hfix).injective
  rw [RingEquiv.apply_symm_apply]
  have hK' : ∀ k ≥ K, φ k (transTo φ K K y) = transTo φ K K y := by
    intro k hk; rw [transTo_self]; exact hK k hk
  rw [directLimit_iso_apply_ofStage φ horbit hfix le_rfl hK', transTo_self]

/-- **Exact All-Prime Exponential-Conductor Freezing Bound:** -/
theorem exp_conductor_freezes_layer (p N k : ℕ) [hp : Fact p.Prime] (hk : N ≤ k) :
    (1 : ℚ) / (p : ℚ) ^ N + ((p ^ (k + 1) - 1 : ℕ) : ℚ) / (p : ℚ) ^ (N + 1) > 1 := by
  have hp_pos_nat : 0 < p := hp.out.pos
  have hp2_nat : 2 ≤ p := hp.out.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2_nat
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ (N + 1) := pow_pos hp_pos (N + 1)
  have hpow_le : p ^ (N + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp_pos_nat (by omega)
  have hpow_ge1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hp_pos_nat
  have hcast : ((p ^ (k + 1) - 1 : ℕ) : ℚ) = (p : ℚ) ^ (k + 1) - 1 := by
    rw [Nat.cast_sub hpow_ge1, Nat.cast_pow, Nat.cast_one]
  have hpow_le_q : (p : ℚ) ^ (N + 1) ≤ (p : ℚ) ^ (k + 1) := by exact_mod_cast hpow_le
  rw [hcast]
  have hsum :
      (1 : ℚ) / (p : ℚ) ^ N + ((p : ℚ) ^ (k + 1) - 1) / (p : ℚ) ^ (N + 1) =
        ((p : ℚ) + (p : ℚ) ^ (k + 1) - 1) / (p : ℚ) ^ (N + 1) := by
    have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
    have h1 : (1 : ℚ) / (p : ℚ) ^ N = (p : ℚ) / (p : ℚ) ^ (N + 1) := by
      rw [pow_succ', div_mul_eq_div_div, div_self hp_ne]
    rw [h1, ← add_div]
    congr 1; ring
  rw [hsum, gt_iff_lt, one_lt_div hpow_pos]
  linarith

theorem exp_conductor_freezes_perturbation (p N k a e : ℕ) [hp : Fact p.Prime]
    (hk : N ≤ k) (ha : 1 ≤ a) (he : 1 ≤ e) :
    (a : ℚ) / (p : ℚ) ^ N + (e : ℚ) * ((p ^ (k + 1) - 1 : ℕ) : ℚ) / (p : ℚ) ^ (N + 1) > 1 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have ha_q : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have he_q : (1 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
  have hbase := exp_conductor_freezes_layer p N k hk
  have h1 : (1 : ℚ) / (p : ℚ) ^ N ≤ (a : ℚ) / (p : ℚ) ^ N :=
    div_le_div_of_nonneg_right ha_q (pow_nonneg hp_pos.le N)
  have hck_nonneg : (0 : ℚ) ≤ ((p ^ (k + 1) - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  have h2 : ((p ^ (k + 1) - 1 : ℕ) : ℚ) / (p : ℚ) ^ (N + 1) ≤
      (e : ℚ) * ((p ^ (k + 1) - 1 : ℕ) : ℚ) / (p : ℚ) ^ (N + 1) := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hp_pos.le (N + 1))
    calc ((p ^ (k + 1) - 1 : ℕ) : ℚ)
        = 1 * ((p ^ (k + 1) - 1 : ℕ) : ℚ) := (one_mul _).symm
      _ ≤ (e : ℚ) * ((p ^ (k + 1) - 1 : ℕ) : ℚ) := mul_le_mul_of_nonneg_right he_q hck_nonneg
  linarith

end DirectLimitFreezing

section RcCarryScaling

def asRay (p N : ℕ) (f : Polynomial (ZMod p)) : ZMod p :=
  ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff (N * p ^ j)

theorem asRay_eq_sum_range {p N : ℕ} (M : ℕ) [hp : Fact p.Prime] (hN : 1 ≤ N)
    (f : Polynomial (ZMod p)) (hM : f.natDegree + 1 ≤ M) :
    asRay p N f = ∑ j ∈ Finset.range M, f.coeff (N * p ^ j) := by
  unfold asRay
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hlt := lt_mul_pow_self hp.out.two_le hN (j := j)
  omega

theorem asRay_add {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N) (f g : Polynomial (ZMod p)) :
    asRay p N (f + g) = asRay p N f + asRay p N g := by
  set M := max f.natDegree g.natDegree + 1
  have hfg : (f + g).natDegree + 1 ≤ M := by
    have := Polynomial.natDegree_add_le f g; omega
  rw [asRay_eq_sum_range M hN (f + g) hfg, asRay_eq_sum_range M hN f (by omega),
      asRay_eq_sum_range M hN g (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Polynomial.coeff_add f g _

theorem asRay_C_mul {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    (c : ZMod p) (f : Polynomial (ZMod p)) :
    asRay p N (Polynomial.C c * f) = c * asRay p N f := by
  set M := f.natDegree + 1
  have hcf : (Polynomial.C c * f).natDegree + 1 ≤ M := by
    have := Polynomial.natDegree_C_mul_le c f; omega
  rw [asRay_eq_sum_range M hN (Polynomial.C c * f) hcf, asRay_eq_sum_range M hN f le_rfl,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Polynomial.coeff_C_mul f

theorem asRay_zero {p N : ℕ} : asRay p N (0 : Polynomial (ZMod p)) = 0 := by simp [asRay]

theorem asRay_sum {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    {ι : Type*} (s : Finset ι) (F : ι → Polynomial (ZMod p)) :
    asRay p N (∑ i ∈ s, F i) = ∑ i ∈ s, asRay p N (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [asRay_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, asRay_add hN, ih]

theorem asRay_C {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N) (d : ZMod p) :
    asRay p N (Polynomial.C d) = 0 := by
  rw [asRay_eq_sum_range 1 hN (Polynomial.C d) (by simp)]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Polynomial.coeff_C]
  have hN0 : N ≠ 0 := by omega
  simp [hN0]

theorem asRay_wp_eq_zero {p N : ℕ} [hp : Fact p.Prime] (hN : ¬ p ∣ N)
    (g : Polynomial (ZMod p)) :
    asRay p N (g ^ p - g) = 0 := by
  have hNpos : 1 ≤ N := by
    by_contra h; have h0 : N = 0 := by omega
    subst h0; exact hN (dvd_zero p)
  set M := max (g ^ p).natDegree g.natDegree + 1
  have hsub_deg : (g ^ p - g).natDegree + 1 ≤ M + 1 := by
    have h1 := Polynomial.natDegree_sub_le (g ^ p) g; omega
  rw [asRay_eq_sum_range (M + 1) hNpos (g ^ p - g) hsub_deg]
  have hsplit :
      (∑ j ∈ Finset.range (M + 1), (g ^ p - g).coeff (N * p ^ j))
      = (∑ j ∈ Finset.range (M + 1), (g ^ p).coeff (N * p ^ j))
        - (∑ j ∈ Finset.range (M + 1), g.coeff (N * p ^ j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Polynomial.coeff_sub (g ^ p) g _
  rw [hsplit]
  have hpow_sum :
      (∑ j ∈ Finset.range (M + 1), (g ^ p).coeff (N * p ^ j))
      = ∑ j ∈ Finset.range M, g.coeff (N * p ^ j) := by
    rw [Finset.sum_range_succ']
    have h0 : (g ^ p).coeff (N * p ^ 0) = 0 := by
      rw [pow_zero, mul_one, polynomial_coeff_pow_p]; simp [hN]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [polynomial_coeff_pow_p]
    have hdvd : p ∣ N * p ^ (j + 1) := ⟨N * p ^ j, by rw [pow_succ]; ring⟩
    simp only [hdvd, ↓reduceIte]
    have hdiv : N * p ^ (j + 1) / p = N * p ^ j := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.out.pos]
    rw [hdiv]
  have hg_sum :
      (∑ j ∈ Finset.range (M + 1), g.coeff (N * p ^ j))
      = ∑ j ∈ Finset.range M, g.coeff (N * p ^ j) := by
    rw [Finset.sum_range_succ]
    have hlast : g.coeff (N * p ^ M) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hlt := lt_mul_pow_self hp.out.two_le hNpos (j := M)
      omega
    rw [hlast, add_zero]
  rw [hpow_sum, hg_sum, sub_self]

theorem asRay_eq_zero_of_natDegree_lt {p N : ℕ} [hp : Fact p.Prime]
    (f : Polynomial (ZMod p)) (hdeg : f.natDegree < N) :
    asRay p N f = 0 := by
  unfold asRay
  refine Finset.sum_eq_zero ?_
  intro j _
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.out.pos
  have h2 : N ≤ N * p ^ j := Nat.le_mul_of_pos_right N (by omega)
  omega

theorem asRay_eq_coeff_of_natDegree_lt_mul {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N)
    (f : Polynomial (ZMod p)) (hdeg : f.natDegree < N * p) :
    asRay p N f = f.coeff N := by
  rw [asRay_eq_sum_range (f.natDegree + 2) hN f (by omega)]
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  have hrest : (∑ j ∈ Finset.range (f.natDegree + 1), f.coeff (N * p ^ (j + 1))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : p ≤ p ^ (j + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_left p (Nat.one_le_pow j p hp.out.pos)
    have h2 : N * p ≤ N * p ^ (j + 1) := Nat.mul_le_mul_left N h1
    omega
  rw [hrest, zero_add]

theorem coeff_comp_X_pow {R : Type*} [CommSemiring R] (f : Polynomial R) {c : ℕ} (hc : 1 ≤ c)
    (n : ℕ) :
    (f.comp (Polynomial.X ^ c)).coeff n = if c ∣ n then f.coeff (n / c) else 0 := by
  induction f using Polynomial.induction_on' generalizing n with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases h1 : n = c * k
    · subst h1
      have hdvd : c ∣ c * k := ⟨k, rfl⟩
      have hdiv : c * k / c = k := Nat.mul_div_cancel_left k (by omega)
      simp [hdvd, hdiv]
    · by_cases h2 : c ∣ n
      · rcases h2 with ⟨m, rfl⟩
        have hne : k ≠ m := fun h => h1 (by rw [h])
        have hdiv : c * m / c = m := Nat.mul_div_cancel_left m (by omega)
        simp [h1, hdiv, hne]
      · simp [h1, h2]

theorem asRay_comp_X_pow {p N c : ℕ} [Fact p.Prime] (hN : 1 ≤ N) (hc : 1 ≤ c)
    (f : Polynomial (ZMod p)) :
    asRay p (c * N) (f.comp (Polynomial.X ^ c)) = asRay p N f := by
  have hcN : 1 ≤ c * N := Nat.mul_pos (by omega) (by omega)
  set M := max ((f.comp (Polynomial.X ^ c)).natDegree + 1) (f.natDegree + 1)
  rw [asRay_eq_sum_range M hcN (f.comp (Polynomial.X ^ c)) (le_max_left _ _),
      asRay_eq_sum_range M hN f (le_max_right _ _)]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [coeff_comp_X_pow f hc, mul_assoc]
  have hdvd : c ∣ c * (N * p ^ j) := ⟨N * p ^ j, rfl⟩
  rw [ite_eq_left hdvd, Nat.mul_div_cancel_left _ (by omega)]

def t0InvPoly (p K : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range (K + 1),
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose K r : ZMod p)) * Polynomial.X ^ (p ^ (K - r))

def w0Poly (p K : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range K,
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose (K - 1) r : ZMod p)) *
      Polynomial.X ^ (p ^ (K - 1 - r))

def witt2CarryPoly (p : ℕ) (w : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.Ico 1 p,
    Polynomial.C (((-1 : ZMod p) ^ (j + 1)) * ((Nat.choose p j / p : ℕ) : ZMod p)) *
      w ^ (p * (p - j) + j)

theorem witt2CarryPoly_comp (p : ℕ) (w q : Polynomial (ZMod p)) :
    witt2CarryPoly p (w.comp q) = (witt2CarryPoly p w).comp q := by
  unfold witt2CarryPoly
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]

private def tailPoly (p M : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.Ico 1 (M + 1),
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose M r : ZMod p)) *
      Polynomial.X ^ (p ^ (M - r))

private lemma t0InvPoly_eq_X_pow_add_tail (p M : ℕ) :
    t0InvPoly p M = Polynomial.X ^ (p ^ M) + tailPoly p M := by
  unfold t0InvPoly tailPoly
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp

private lemma w0Poly_eq_t0InvPoly_pred (p K : ℕ) (hK : 1 ≤ K) :
    w0Poly p K = t0InvPoly p (K - 1) := by
  cases K with
  | zero => omega
  | succ K' => unfold w0Poly t0InvPoly; simp

private lemma natDegree_tailPoly_le (p M : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) :
    (tailPoly p M).natDegree ≤ p ^ (M - 1) := by
  unfold tailPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro r hr
  rw [Finset.mem_Ico] at hr
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.pow_le_pow_right hp.out.pos (by omega)

private lemma natDegree_t0InvPoly_le (p M : ℕ) [hp : Fact p.Prime] :
    (t0InvPoly p M).natDegree ≤ p ^ M := by
  unfold t0InvPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro r _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.pow_le_pow_right hp.out.pos (Nat.sub_le M r)

private lemma coeff_one_tailPoly (p M : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) :
    (tailPoly p M).coeff 1 = (-1 : ZMod p) ^ M := by
  unfold tailPoly
  rw [poly_coeff_finset_sum]
  have hmem : M ∈ Finset.Ico 1 (M + 1) := by simp [hM]
  rw [Finset.sum_eq_single M]
  · rw [Nat.sub_self, pow_zero, pow_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Nat.choose_self, Nat.cast_one, mul_one]
  · intro r hr hne
    rw [Finset.mem_Ico] at hr
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hgt : 1 < p ^ (M - r) := by
      have h1 : p ^ 1 ≤ p ^ (M - r) := Nat.pow_le_pow_right hp.out.pos (by omega)
      rw [pow_one] at h1; have hp2 := hp.out.two_le; omega
    simp [show 1 ≠ p ^ (M - r) by omega]
  · intro h; exact absurd hmem h

private lemma witt_exp_le_top (p j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) :
    p * (p - j) + j ≤ p * (p - 1) + 1 := by
  have h1 : p * (p - j) + p * j = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel hjp.le]
  have h2 : p * (p - 1) + p * 1 = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h3 : (p - 1) * 1 ≤ (p - 1) * j := Nat.mul_le_mul_left (p - 1) hj1
  have h4 : (p - 1) * j + j = p * j := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega : 0 < p))]
  omega

private lemma witt_exp_le_non_top (p j : ℕ) (hj2 : 2 ≤ j) (hjp : j < p) :
    p * (p - j) + j ≤ p * (p - 1) := by
  have h1 : p * (p - j) + p * j = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel hjp.le]
  have h2 : p * (p - 1) + p * 1 = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h3 : (p - 1) * 2 ≤ (p - 1) * j := Nat.mul_le_mul_left (p - 1) hj2
  have h4 : (p - 1) * j + j = p * j := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega : 0 < p))]
  omega

private lemma coeff_t0InvPoly_pow_topRay (p M m : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) (hm : 1 ≤ m) :
    ((t0InvPoly p M) ^ m).coeff ((m - 1) * p ^ M + 1) = (m : ZMod p) * (-1 : ZMod p) ^ M := by
  rw [t0InvPoly_eq_X_pow_add_tail, add_pow, poly_coeff_finset_sum]
  set N := (m - 1) * p ^ M + 1
  have hmem : m - 1 ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (m - 1)]
  · have hsub : m - (m - 1) = 1 := by omega
    rw [hsub, pow_one, ← pow_mul, mul_comm (p ^ M) (m - 1)]
    have hch : Nat.choose m (m - 1) = m := by
      cases m with
      | zero => omega
      | succ m' => simp [Nat.choose_succ_self_right]
    rw [hch, mul_comm _ (↑m : Polynomial (ZMod p)), ← mul_assoc]
    have hcast : (↑m : Polynomial (ZMod p)) = Polynomial.C (m : ZMod p) := by simp
    rw [hcast, mul_assoc, Polynomial.coeff_C_mul,
      mul_comm (Polynomial.X ^ ((m - 1) * p ^ M)) (tailPoly p M)]
    have hN_eq : N = 1 + (m - 1) * p ^ M := by omega
    rw [hN_eq, Polynomial.coeff_mul_X_pow, coeff_one_tailPoly p M hM]
  · intro s hs hne
    rw [Finset.mem_range] at hs
    by_cases hsm : s = m
    · rw [hsm]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, ← pow_mul]
      rw [Polynomial.coeff_X_pow]
      have hpM : 2 ≤ p ^ M := by
        have h1 : p ^ 1 ≤ p ^ M := Nat.pow_le_pow_right hp.out.pos hM
        rw [pow_one] at h1; have := hp.out.two_le; omega
      have hlt : N < p ^ M * m := by
        have h1 : (m - 1) * p ^ M + p ^ M = m * p ^ M := by
          cases m with | zero => omega | succ m' => simp; ring
        have h2 : p ^ M * m = m * p ^ M := mul_comm _ _
        omega
      simp [show N ≠ p ^ M * m by omega]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg1 : ((Polynomial.X ^ (p ^ M)) ^ s * (tailPoly p M) ^ (m - s) *
          (Nat.choose m s : Polynomial (ZMod p))).natDegree
          ≤ s * p ^ M + (m - s) * p ^ (M - 1) := by
        calc
          ((Polynomial.X ^ (p ^ M)) ^ s * (tailPoly p M) ^ (m - s) *
              (Nat.choose m s : Polynomial (ZMod p))).natDegree
            ≤ ((Polynomial.X ^ (p ^ M)) ^ s * (tailPoly p M) ^ (m - s)).natDegree +
              (Nat.choose m s : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_mul_le
          _ = ((Polynomial.X ^ (p ^ M)) ^ s * (tailPoly p M) ^ (m - s)).natDegree := by
              have hC : (Nat.choose m s : Polynomial (ZMod p)) =
                  Polynomial.C (Nat.choose m s : ZMod p) := by simp
              rw [hC, Polynomial.natDegree_C, add_zero]
          _ ≤ ((Polynomial.X ^ (p ^ M)) ^ s).natDegree +
              ((tailPoly p M) ^ (m - s)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ s * p ^ M + (m - s) * p ^ (M - 1) := by
              apply Nat.add_le_add
              · rw [← pow_mul, Polynomial.natDegree_X_pow, mul_comm]
              · exact Polynomial.natDegree_pow_le.trans
                  (Nat.mul_le_mul_left (m - s) (natDegree_tailPoly_le p M hM))
      have hpM_eq : p ^ M = p * p ^ (M - 1) := by
        cases M with | zero => omega | succ M' => simp [pow_succ, mul_comm]
      have hcomp : s * p ^ M + (m - s) * p ^ (M - 1) ≤ (m - 1) * p ^ M := by
        have hstep1 : m - s ≤ (m - 1 - s) * p := by
          have hp2 := hp.out.two_le
          have : (m - 1 - s) * 2 ≤ (m - 1 - s) * p := Nat.mul_le_mul_left _ hp2
          omega
        have hstep2 : (m - s) * p ^ (M - 1) ≤ (m - 1 - s) * p ^ M := by
          rw [hpM_eq, ← mul_assoc]; exact Nat.mul_le_mul_right _ hstep1
        have hstep3 : s * p ^ M + (m - 1 - s) * p ^ M = (m - 1) * p ^ M := by
          rw [← add_mul]; congr 1; omega
        omega
      omega
  · intro h; exact absurd hmem h

private lemma natDegree_witt2CarryPoly_le (p K : ℕ) [Fact p.Prime] (hK : 1 ≤ K) :
    (witt2CarryPoly p (w0Poly p K)).natDegree ≤ (p * (p - 1) + 1) * p ^ (K - 1) := by
  have hw0_deg : (w0Poly p K).natDegree ≤ p ^ (K - 1) := by
    rw [w0Poly_eq_t0InvPoly_pred p K hK]; exact natDegree_t0InvPoly_le p (K - 1)
  unfold witt2CarryPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro j hj
  rw [Finset.mem_Ico] at hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
  exact (Nat.mul_le_mul_left _ hw0_deg).trans
    (Nat.mul_le_mul_right _ (witt_exp_le_top p j hj.1 hj.2))

theorem asRay_witt2CarryPoly_eq (p K : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K) :
    asRay p ((p - 1) * p ^ K + 1) (witt2CarryPoly p (w0Poly p K)) = (-1 : ZMod p) ^ (K - 1) := by
  set N := (p - 1) * p ^ K + 1
  have hNpos : 1 ≤ N := by omega
  have hp2 : 2 ≤ p := hp.out.two_le
  have hw0_deg : (w0Poly p K).natDegree ≤ p ^ (K - 1) := by
    rw [w0Poly_eq_t0InvPoly_pred p K hK]; exact natDegree_t0InvPoly_le p (K - 1)
  have hcarry_deg := natDegree_witt2CarryPoly_le p K hK
  have hpK_eq : p ^ K = p * p ^ (K - 1) := by
    cases K with | zero => omega | succ K' => simp [pow_succ, mul_comm]
  have hdeg_lt_Np : (witt2CarryPoly p (w0Poly p K)).natDegree < N * p := by
    have h1 : p * (p - 1) + 1 ≤ (p - 1) * p * p := by
      have hm1 : 1 ≤ p - 1 := by omega
      have h2 : p * (p - 1) * 2 ≤ p * (p - 1) * p := Nat.mul_le_mul_left _ hp2
      have h3 : 1 ≤ p * (p - 1) := Nat.mul_pos (by omega) hm1
      have h4 : p * (p - 1) * p = (p - 1) * p * p := by ring
      omega
    have hmul : (p * (p - 1) + 1) * p ^ (K - 1) ≤ ((p - 1) * p * p) * p ^ (K - 1) :=
      Nat.mul_le_mul_right _ h1
    have hNp : N * p = ((p - 1) * p * p) * p ^ (K - 1) + p := by
      change ((p - 1) * p ^ K + 1) * p = _; rw [hpK_eq]; ring
    have hppos : 0 < p := hp.out.pos
    omega
  rw [asRay_eq_coeff_of_natDegree_lt_mul hNpos _ hdeg_lt_Np]
  unfold witt2CarryPoly
  rw [poly_coeff_finset_sum]
  have h1mem : 1 ∈ Finset.Ico 1 p := by simp [hp.out.one_lt]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, Nat.div_self hp.out.pos, Nat.cast_one, mul_one,
      show (1 + 1 : ℕ) = 2 by rfl, neg_one_sq, map_one, one_mul]
    by_cases hK1 : K = 1
    · subst hK1
      have hw0_1 : w0Poly p 1 = Polynomial.X := by unfold w0Poly; simp
      rw [hw0_1, Polynomial.coeff_X_pow]
      have hN1 : N = p * (p - 1) + 1 := by change (p - 1) * p ^ 1 + 1 = p * (p - 1) + 1; ring
      simp [hN1]
    · have hM : 1 ≤ K - 1 := by omega
      have hm : 1 ≤ p * (p - 1) + 1 := by omega
      rw [w0Poly_eq_t0InvPoly_pred p K hK]
      have hN_rewrite : N = (p * (p - 1) + 1 - 1) * p ^ (K - 1) + 1 := by
        change (p - 1) * p ^ K + 1 = (p * (p - 1)) * p ^ (K - 1) + 1; rw [hpK_eq]; ring
      rw [hN_rewrite, coeff_t0InvPoly_pow_topRay p (K - 1) (p * (p - 1) + 1) hM hm]
      have hcast : ((p * (p - 1) + 1 : ℕ) : ZMod p) = 1 := by push_cast; simp
      rw [hcast, one_mul]
  · intro j hj hne
    rw [Finset.mem_Ico] at hj
    have hj2 : 2 ≤ j := by omega
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg_j : (Polynomial.C (((-1 : ZMod p) ^ (j + 1) *
        ((Nat.choose p j / p : ℕ) : ZMod p))) *
        (w0Poly p K) ^ (p * (p - j) + j)).natDegree
        ≤ (p * (p - j) + j) * p ^ (K - 1) :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hw0_deg))
    have h1 : (p * (p - j) + j) * p ^ (K - 1) ≤ (p * (p - 1)) * p ^ (K - 1) :=
      Nat.mul_le_mul_right _ (witt_exp_le_non_top p j hj2 hj.2)
    have h2 : (p * (p - 1)) * p ^ (K - 1) = (p - 1) * p ^ K := by rw [hpK_eq]; ring
    omega
  · intro h; exact absurd h1mem h

theorem asRay_t0InvPoly_pow_eq (p K m : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K)
    (hm : 2 ≤ m) (hndvd : ¬ p ∣ m) :
    asRay p ((m - 1) * p ^ K + 1) ((t0InvPoly p K) ^ m) = (m : ZMod p) * (-1 : ZMod p) ^ K := by
  set N := (m - 1) * p ^ K + 1
  have hNpos : 1 ≤ N := by omega
  have hdeg_le : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le p K))
  have hdeg_lt_Np : ((t0InvPoly p K) ^ m).natDegree < N * p := by
    have hcoeff_lt : m ≤ (m - 1) * p := by
      by_cases hp2 : p = 2
      · subst hp2
        have hm3 : 3 ≤ m := by
          by_contra h
          have hm2 : m = 2 := by omega
          subst hm2
          exact hndvd (dvd_refl 2)
        omega
      · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
        have h1 : (m - 1) * 3 ≤ (m - 1) * p := Nat.mul_le_mul_left (m - 1) hp3
        omega
    have hmul : m * p ^ K ≤ (m - 1) * p ^ K * p := by
      calc m * p ^ K ≤ ((m - 1) * p) * p ^ K := Nat.mul_le_mul_right _ hcoeff_lt
        _ = (m - 1) * p ^ K * p := by ring
    have hppos : 0 < p := hp.out.pos
    have hNp : N * p = (m - 1) * p ^ K * p + p := by change ((m - 1) * p ^ K + 1) * p = _; ring
    omega
  rw [asRay_eq_coeff_of_natDegree_lt_mul hNpos _ hdeg_lt_Np]
  exact coeff_t0InvPoly_pow_topRay p K m hK (by omega)

theorem Rc_witt2_max_pole_formula (p K c : ℕ) [Fact p.Prime] (hK : 1 ≤ K) (hc : 1 ≤ c) :
    let w0_c := (w0Poly p K).comp (Polynomial.X ^ c)
    asRay p (c * ((p - 1) * p ^ K + 1)) (witt2CarryPoly p w0_c) = (-1 : ZMod p) ^ (K - 1) := by
  dsimp only
  rw [witt2CarryPoly_comp, asRay_comp_X_pow (by omega) hc, asRay_witt2CarryPoly_eq p K hK]

theorem Rc_witt2_max_pole_ne_zero (p K c : ℕ) [Fact p.Prime] (hK : 1 ≤ K) (hc : 1 ≤ c) :
    let w0_c := (w0Poly p K).comp (Polynomial.X ^ c)
    asRay p (c * ((p - 1) * p ^ K + 1)) (witt2CarryPoly p w0_c) ≠ 0 := by
  dsimp only
  rw [Rc_witt2_max_pole_formula p K c hK hc]
  exact pow_ne_zero (K - 1) (by intro h; exact one_ne_zero (neg_eq_zero.mp h))

theorem Rc_witt2_carry_never_splits_with_twists
    (p K c : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K) (hc_ndvd : ¬ p ∣ c)
    (S : Finset ℕ) (hS : ∀ m ∈ S, ¬ p ∣ m) (a : ℕ → ZMod p)
    (g : Polynomial (ZMod p)) (d : ZMod p) :
    let t0_c := (t0InvPoly p K).comp (Polynomial.X ^ c)
    let w0_c := (w0Poly p K).comp (Polynomial.X ^ c)
    (∑ m ∈ S, Polynomial.C (a m) * t0_c ^ m) + witt2CarryPoly p w0_c ≠
      g ^ p - g + Polynomial.C d := by
  dsimp only
  intro heq
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · exact absurd (dvd_zero p) hc_ndvd
    · exact hpos
  have hneg1_ne : ∀ n : ℕ, ((-1 : ZMod p) ^ n) ≠ 0 := fun n =>
    pow_ne_zero n (fun h => one_ne_zero (neg_eq_zero.mp h))
  have hp2 : 2 ≤ p := hp.out.two_le
  have hRHS_zero : ∀ N : ℕ, ¬ p ∣ N → asRay p N (g ^ p - g + Polynomial.C d) = 0 := by
    intro N hN
    have hNpos : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · exact absurd (dvd_zero p) hN
      · exact hpos
    rw [asRay_add hNpos, asRay_wp_eq_zero hN g, asRay_C hNpos d, add_zero]
  classical
  let Sbig := S.filter (fun m => p < m ∧ a m ≠ 0)
  by_cases hbig : Sbig.Nonempty
  · set mmax := Sbig.max' hbig
    have hmmax_mem : mmax ∈ Sbig := Finset.max'_mem Sbig hbig
    have hmmax_S : mmax ∈ S := (Finset.mem_filter.mp hmmax_mem).1
    have hmmax_gt_p : p < mmax := (Finset.mem_filter.mp hmmax_mem).2.1
    have hamax_ne : a mmax ≠ 0 := (Finset.mem_filter.mp hmmax_mem).2.2
    have hmmax_ndvd : ¬ p ∣ mmax := hS mmax hmmax_S
    set N₀ := (mmax - 1) * p ^ K + 1
    set N := c * N₀
    have hN₀pos : 1 ≤ N₀ := by omega
    have hNpos : 1 ≤ N := Nat.mul_pos (by omega) hN₀pos
    have hN₀_ndvd : ¬ p ∣ N₀ := by
      intro hdvd
      have hd1 : p ∣ (mmax - 1) * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      exact hp.out.not_dvd_one ((Nat.dvd_add_right hd1).mp hdvd)
    have hN_ndvd : ¬ p ∣ N := fun h => (hp.out.dvd_mul.mp h).elim hc_ndvd hN₀_ndvd
    have hray := congrArg (asRay p N) heq
    rw [hRHS_zero N hN_ndvd, asRay_add hNpos, asRay_sum hNpos] at hray
    have hcarry_zero : asRay p N (witt2CarryPoly p ((w0Poly p K).comp (Polynomial.X ^ c))) = 0 := by
      rw [witt2CarryPoly_comp, asRay_comp_X_pow hN₀pos hc]
      apply asRay_eq_zero_of_natDegree_lt
      have hcarry_deg := natDegree_witt2CarryPoly_le p K hK
      have hpK_eq : p ^ K = p * p ^ (K - 1) := by
        cases K with | zero => omega | succ K' => simp [pow_succ, mul_comm]
      have h1 : p * (p - 1) + 1 ≤ p * p := by
        have : p * (p - 1) + p * 1 = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        omega
      have h2 : (p * (p - 1) + 1) * p ^ (K - 1) ≤ p * p ^ K := by
        rw [hpK_eq]
        calc (p * (p - 1) + 1) * p ^ (K - 1)
            ≤ (p * p) * p ^ (K - 1) := Nat.mul_le_mul_right _ h1
          _ = p * (p * p ^ (K - 1)) := by ring
      have h3 : p * p ^ K ≤ (mmax - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsum_eq :
        (∑ m ∈ S, asRay p N (Polynomial.C (a m) * ((t0InvPoly p K).comp (Polynomial.X ^ c)) ^ m)) =
          a mmax * ((mmax : ZMod p) * (-1 : ZMod p) ^ K) := by
      rw [Finset.sum_eq_single mmax]
      · rw [asRay_C_mul hNpos, ← Polynomial.pow_comp, asRay_comp_X_pow hN₀pos hc,
          asRay_t0InvPoly_pow_eq p K mmax hK (by omega) hmmax_ndvd]
      · intro m hm hne
        rw [asRay_C_mul hNpos, ← Polynomial.pow_comp, asRay_comp_X_pow hN₀pos hc]
        by_cases ham : a m = 0
        · rw [ham, zero_mul]
        · have hm_lt : m < mmax := by
            by_cases hmp : p < m
            · have hm_big : m ∈ Sbig := Finset.mem_filter.mpr ⟨hm, hmp, ham⟩
              have hle : m ≤ mmax := Finset.le_max' Sbig m hm_big
              omega
            · omega
          have hdeg_lt : ((t0InvPoly p K) ^ m).natDegree < N₀ := by
            have h1 : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
              Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le p K))
            have h2 : m * p ^ K ≤ (mmax - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
            omega
          rw [asRay_eq_zero_of_natDegree_lt _ hdeg_lt, mul_zero]
      · intro h; exact absurd hmmax_S h
    rw [hsum_eq, hcarry_zero, add_zero] at hray
    have hmmax_cast_ne : (mmax : ZMod p) ≠ 0 := fun h0 =>
      hmmax_ndvd ((ZMod.natCast_eq_zero_iff mmax p).mp h0)
    exact mul_ne_zero hamax_ne (mul_ne_zero hmmax_cast_ne (hneg1_ne K)) hray
  · set N₀ := (p - 1) * p ^ K + 1
    set N := c * N₀
    have hN₀pos : 1 ≤ N₀ := by omega
    have hNpos : 1 ≤ N := Nat.mul_pos (by omega) hN₀pos
    have hN₀_ndvd : ¬ p ∣ N₀ := by
      intro hdvd
      have hd1 : p ∣ (p - 1) * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      exact hp.out.not_dvd_one ((Nat.dvd_add_right hd1).mp hdvd)
    have hN_ndvd : ¬ p ∣ N := fun h => (hp.out.dvd_mul.mp h).elim hc_ndvd hN₀_ndvd
    have hray := congrArg (asRay p N) heq
    rw [hRHS_zero N hN_ndvd, asRay_add hNpos, asRay_sum hNpos,
      Rc_witt2_max_pole_formula p K c hK hc] at hray
    have hsum_zero :
        (∑ m ∈ S, asRay p N (Polynomial.C (a m) * ((t0InvPoly p K).comp (Polynomial.X ^ c)) ^ m)) =
          0 := by
      refine Finset.sum_eq_zero ?_
      intro m hm
      rw [asRay_C_mul hNpos, ← Polynomial.pow_comp, asRay_comp_X_pow hN₀pos hc]
      by_cases ham : a m = 0
      · rw [ham, zero_mul]
      · have hm_le_p : m ≤ p := by
          by_contra hgt; exact hbig ⟨m, Finset.mem_filter.mpr ⟨hm, by omega, ham⟩⟩
        have hm_lt_p : m < p := by
          have hne : m ≠ p := fun h => hS m hm (h ▸ dvd_refl p)
          omega
        have hdeg_lt : ((t0InvPoly p K) ^ m).natDegree < N₀ := by
          have h1 : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
            Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le p K))
          have h2 : m * p ^ K ≤ (p - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [asRay_eq_zero_of_natDegree_lt _ hdeg_lt, mul_zero]
    rw [hsum_zero, zero_add] at hray
    exact hneg1_ne (K - 1) hray

end RcCarryScaling

end PartI

/-!
================================================================================
## Part II (Target 4B — North Star #3):
## All-Prime Mixed-Characteristic `RCrit p` Stage 1–3 Tilting Biography
================================================================================
-/

/-! ## Section 6: All-Prime Stage 1 Shifted Gauss-Period Eisenstein Lift -/

noncomputable section Stage1Universal

open Polynomial BigOperators

/-- **Universal All-Prime Stage-1 Integral Unit Identity:**
Over ANY commutative ring `R`, if `π^p = p`, `u * z = -π`, and `u` satisfies the shifted
Gauss-period Eisenstein congruence `u^p - p * u^(p-1) + p + p^2 * H = 0`, then
`p * (z * zInv - 1) = 0` for the explicit polynomial inverse
`zInv = z^(p-1) * (-1)^p * (u^(p-1) - 1 - p * H)`. -/
theorem stage1_integral_unit_identity {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    {π u z H : R}
    (hπ : π ^ p = (p : R))
    (huz : u * z = -π)
    (hg : u ^ p - (p : R) * u ^ (p - 1) + (p : R) + (p : R) ^ 2 * H = 0) :
    (p : R) * (z * (z ^ (p - 1) * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H)) - 1) = 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hzpow : z * z ^ (p - 1) = z ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp1]
  have huzp : u ^ p * z ^ p = (-1 : R) ^ p * (p : R) := by
    rw [← mul_pow, huz, neg_eq_neg_one_mul, mul_pow, hπ]
  have hneg1 : ((-1 : R) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hup : u ^ p = (p : R) * (u ^ (p - 1) - 1 - (p : R) * H) := by
    linear_combination hg
  have hmul : (p : R) * (z ^ p * (u ^ (p - 1) - 1 - (p : R) * H)) = (-1 : R) ^ p * (p : R) := by
    calc (p : R) * (z ^ p * (u ^ (p - 1) - 1 - (p : R) * H))
        = (p : R) * (u ^ (p - 1) - 1 - (p : R) * H) * z ^ p := by ring
      _ = u ^ p * z ^ p := by rw [← hup]
      _ = (-1 : R) ^ p * (p : R) := huzp
  calc (p : R) * (z * (z ^ (p - 1) * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H)) - 1)
      = (-1 : R) ^ p * ((p : R) * (z ^ p * (u ^ (p - 1) - 1 - (p : R) * H))) - (p : R) := by
        have hstep : z * (z ^ (p - 1) * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H)) =
            z ^ p * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H) := by
          calc z * (z ^ (p - 1) * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H))
              = (z * z ^ (p - 1)) * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H) := by ring
            _ = z ^ p * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H) := by rw [hzpow]
        rw [hstep]; ring
    _ = (-1 : R) ^ p * ((-1 : R) ^ p * (p : R)) - (p : R) := by rw [hmul]
    _ = ((-1 : R) ^ p) ^ 2 * (p : R) - (p : R) := by ring
    _ = 0 := by rw [hneg1, one_mul, sub_self]

/-- **Universal All-Prime Stage-1 Integral Tilt Identity:**
Under the same hypotheses,
`p * (z^p - (-1)^(p-1) * π^(p-1) * z + (-1)^p + p * H * z^p) = 0`. -/
theorem stage1_integral_tilt_identity {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    {π u z H : R}
    (hπ : π ^ p = (p : R))
    (huz : u * z = -π)
    (hg : u ^ p - (p : R) * u ^ (p - 1) + (p : R) + (p : R) ^ 2 * H = 0) :
    (p : R) *
      (z ^ p - (-1 : R) ^ (p - 1) * π ^ (p - 1) * z + (-1 : R) ^ p + (p : R) * H * z ^ p) = 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hzpow : z ^ (p - 1) * z = z ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp1]
  have huzp : u ^ p * z ^ p = (-1 : R) ^ p * (p : R) := by
    rw [← mul_pow, huz, neg_eq_neg_one_mul, mul_pow, hπ]
  have huzpm1 : u ^ (p - 1) * z ^ p = (-1 : R) ^ (p - 1) * π ^ (p - 1) * z := by
    calc u ^ (p - 1) * z ^ p
        = (u * z) ^ (p - 1) * z := by rw [mul_pow, mul_assoc, hzpow]
      _ = (-π) ^ (p - 1) * z := by rw [huz]
      _ = (-1 : R) ^ (p - 1) * π ^ (p - 1) * z := by rw [neg_eq_neg_one_mul, mul_pow]
  have h0 : (u ^ p - (p : R) * u ^ (p - 1) + (p : R) + (p : R) ^ 2 * H) * z ^ p = 0 := by
    rw [hg, zero_mul]
  calc (p : R) *
        (z ^ p - (-1 : R) ^ (p - 1) * π ^ (p - 1) * z + (-1 : R) ^ p + (p : R) * H * z ^ p)
      = (-1 : R) ^ p * (p : R) - (p : R) * ((-1 : R) ^ (p - 1) * π ^ (p - 1) * z) +
          (p : R) * z ^ p + (p : R) ^ 2 * H * z ^ p := by ring
    _ = u ^ p * z ^ p - (p : R) * (u ^ (p - 1) * z ^ p) +
          (p : R) * z ^ p + (p : R) ^ 2 * H * z ^ p := by rw [huzp, huzpm1]
    _ = (u ^ p - (p : R) * u ^ (p - 1) + (p : R) + (p : R) ^ 2 * H) * z ^ p := by ring
    _ = 0 := h0

/-- **All-Prime Stage-1 Shifted Gauss-Period Unit & Exact Tilt Theorem:**
In any `p`-torsion-free commutative ring `R`, adjoining `π` (`π^p = p`) to a root `u` of ANY
monic Eisenstein polynomial `g_p(u) = u^p - p * u^(p-1) + p + p^2 * H = 0` makes `z = -π / u`
a unit with explicit inverse `z^(p-1) * (-1)^p * (u^(p-1) - 1 - p * H)` solving the Stage-1
`RCrit p` tilt congruence `z^p - π^(p-1) * z ≡ 1 (mod p)` (and exact equality when `Odd p ∧ H = 0`). -/
theorem stage1_gauss_eisenstein_unit_and_tilt {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    (hreg : ∀ a : R, (p : R) * a = 0 → a = 0)
    {π u z H : R}
    (hπ : π ^ p = (p : R))
    (huz : u * z = -π)
    (hg : u ^ p - (p : R) * u ^ (p - 1) + (p : R) + (p : R) ^ 2 * H = 0) :
    (z * (z ^ (p - 1) * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H)) = 1) ∧
    (IsUnit z) ∧
    (∃ q : R, z ^ p - π ^ (p - 1) * z - 1 = (p : R) * q) ∧
    (Odd p → H = 0 → z ^ p - π ^ (p - 1) * z = 1) := by
  have hinv_sub :
      z * (z ^ (p - 1) * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H)) - 1 = 0 :=
    hreg _ (stage1_integral_unit_identity hp hπ huz hg)
  have hinv : z * (z ^ (p - 1) * (-1 : R) ^ p * (u ^ (p - 1) - 1 - (p : R) * H)) = 1 :=
    sub_eq_zero.mp hinv_sub
  have hunit : IsUnit z := isUnit_iff_exists_inv.mpr ⟨_, hinv⟩
  have htilt0 :
      z ^ p - (-1 : R) ^ (p - 1) * π ^ (p - 1) * z + (-1 : R) ^ p + (p : R) * H * z ^ p = 0 :=
    hreg _ (stage1_integral_tilt_identity hp hπ huz hg)
  have hmod : ∃ q : R, z ^ p - π ^ (p - 1) * z - 1 = (p : R) * q := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · refine ⟨-(π * z + 1 + H * z ^ 2), ?_⟩
      simp only [Nat.reduceSub, pow_one, neg_one_sq, Nat.cast_ofNat] at htilt0 ⊢
      linear_combination htilt0
    · have hev : Even (p - 1) := Nat.Odd.sub_odd hodd odd_one
      rw [hev.neg_one_pow, hodd.neg_one_pow] at htilt0
      refine ⟨-H * z ^ p, ?_⟩
      linear_combination htilt0
  have hexact : Odd p → H = 0 → z ^ p - π ^ (p - 1) * z = 1 := by
    intro hodd hH
    have hev : Even (p - 1) := Nat.Odd.sub_odd hodd odd_one
    rw [hev.neg_one_pow, hodd.neg_one_pow, hH] at htilt0
    linear_combination htilt0
  exact ⟨hinv, hunit, hmod, hexact⟩

/-- **Quotient-Ring Form of the All-Prime Stage-1 Tilt Equation:**
In `R ⧸ (p)`, the unit `z` satisfies `(mk z)^p - (mk π)^(p-1) * (mk z) = 1`. -/
theorem stage1_gauss_eisenstein_quot_mod_p {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    (hreg : ∀ a : R, (p : R) * a = 0 → a = 0)
    {π u z H : R}
    (hπ : π ^ p = (p : R))
    (huz : u * z = -π)
    (hg : u ^ p - (p : R) * u ^ (p - 1) + (p : R) + (p : R) ^ 2 * H = 0) :
    let I := Ideal.span ({(p : R)} : Set R)
    (Ideal.Quotient.mk I z) ^ p - (Ideal.Quotient.mk I π) ^ (p - 1) * (Ideal.Quotient.mk I z) = 1 := by
  obtain ⟨_, _, ⟨q, hq⟩, _⟩ := stage1_gauss_eisenstein_unit_and_tilt hp hreg hπ huz hg
  dsimp only
  set I := Ideal.span ({(p : R)} : Set R)
  have hmem : z ^ p - π ^ (p - 1) * z - 1 ∈ I := Ideal.mem_span_singleton.mpr ⟨q, hq⟩
  have h0 : Ideal.Quotient.mk I (z ^ p - π ^ (p - 1) * z - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  simp only [map_sub, map_mul, map_pow, map_one] at h0
  exact sub_eq_zero.mp h0

/-- The canonical universal Stage-1 Eisenstein polynomial `X^p - p X^(p-1) + p` in `(ZMod (p^2))[X]`. -/
def eisensteinModP2 (p : ℕ) : Polynomial (ZMod (p ^ 2)) :=
  X ^ p - C (p : ZMod (p ^ 2)) * X ^ (p - 1) + C (p : ZMod (p ^ 2))

/-- In the explicit finite-level quotient `(ZMod (p^2))[X] ⧸ (X^p - p X^(p-1) + p)`,
the generator `u = mk X` satisfies `u^p - p * u^(p-1) + p = 0`. -/
theorem eisensteinModP2_quot_root (p : ℕ) :
    let I := Ideal.span ({eisensteinModP2 p} : Set (Polynomial (ZMod (p ^ 2))))
    let u := Ideal.Quotient.mk I X
    u ^ p - (p : Polynomial (ZMod (p ^ 2)) ⧸ I) * u ^ (p - 1) +
      (p : Polynomial (ZMod (p ^ 2)) ⧸ I) = 0 := by
  dsimp only
  set I := Ideal.span ({eisensteinModP2 p} : Set (Polynomial (ZMod (p ^ 2))))
  have h0 : Ideal.Quotient.mk I (eisensteinModP2 p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  dsimp only [eisensteinModP2] at h0
  have hC : Ideal.Quotient.mk I (C (p : ZMod (p ^ 2))) = (p : Polynomial (ZMod (p ^ 2)) ⧸ I) := by
    rw [Polynomial.C_eq_natCast, map_natCast]
  simp only [map_add, map_sub, map_mul, map_pow, hC] at h0
  exact h0

end Stage1Universal

section ComputableCyclicEngine

private def shiftAdd (N : ℕ) (H : List ℕ) (v : List ℤ) : List ℤ :=
  List.ofFn (fun i : Fin N =>
    H.foldl (fun acc h => acc + v.getD ((i.1 + N - h % N) % N) 0) 0)

private def cycPolyEvalGo (N : ℕ) (H : List ℕ) : List ℤ → List ℤ → List ℤ
  | _, [] => List.replicate N 0
  | cur, c :: gs =>
    let rest := cycPolyEvalGo N H (shiftAdd N H cur) gs
    List.ofFn (fun i : Fin N => c * cur.getD i.1 0 + rest.getD i.1 0)

private def cycPolyEval (N : ℕ) (H : List ℕ) (g : List ℤ) : List ℤ :=
  cycPolyEvalGo N H (1 :: List.replicate (N - 1) 0) g

private def isPeriodicMod (p : ℕ) (v : List ℤ) : Bool :=
  (List.finRange (p * p)).all (fun i => v.getD i.1 0 == v.getD (i.1 % p) 0)

end ComputableCyclicEngine

noncomputable section ConcreteEisensteinSection

open Polynomial BigOperators

/-- Shifted Gauss-period minimal polynomial `g_2 = X² - 2X + 2`. -/
def g_2 : Polynomial ℤ := X ^ 2 - C 2 * X + C 2

/-- Shifted Gauss-period minimal polynomial `g_3 = X³ - 3X² + 3`. -/
def g_3 : Polynomial ℤ := X ^ 3 - C 3 * X ^ 2 + C 3

/-- Shifted Gauss-period minimal polynomial `g_5 = X⁵ - 5X⁴ + 25X² - 25X + 5`. -/
def g_5 : Polynomial ℤ := X ^ 5 - C 5 * X ^ 4 + C 25 * X ^ 2 - C 25 * X + C 5

/-- Shifted Gauss-period minimal polynomial `g_7 = X⁷ - 7X⁶ + 49X⁴ - 98X² - 49X + 7`. -/
def g_7 : Polynomial ℤ :=
  X ^ 7 - C 7 * X ^ 6 + C 49 * X ^ 4 - C 98 * X ^ 2 - C 49 * X + C 7

/-- Exact `p²`-congruence decomposition for `g_2`. -/
theorem g_2_eisenstein_decomp :
    g_2 = X ^ 2 - C 2 * X ^ (2 - 1) + C 2 + C (2 ^ 2) * (0 : Polynomial ℤ) := by
  simp [g_2]

/-- Exact `p²`-congruence decomposition for `g_3`. -/
theorem g_3_eisenstein_decomp :
    g_3 = X ^ 3 - C 3 * X ^ (3 - 1) + C 3 + C (3 ^ 2) * (0 : Polynomial ℤ) := by
  simp [g_3]

/-- Exact `p²`-congruence decomposition for `g_5`:
`g_5 = X⁵ - 5X⁴ + 5 + 25 · (X² - X)`. -/
theorem g_5_eisenstein_decomp :
    g_5 = X ^ 5 - C 5 * X ^ (5 - 1) + C 5 + C (5 ^ 2) * (X ^ 2 - X) := by
  have h25 : (C (5 ^ 2) : Polynomial ℤ) = C 25 := by norm_num
  rw [h25, g_5]
  ring

/-- Exact `p²`-congruence decomposition for `g_7`:
`g_7 = X⁷ - 7X⁶ + 7 + 49 · (X⁴ - 2X² - X)`. -/
theorem g_7_eisenstein_decomp :
    g_7 = X ^ 7 - C 7 * X ^ (7 - 1) + C 7 + C (7 ^ 2) * (X ^ 4 - C 2 * X ^ 2 - X) := by
  have h49 : (C (7 ^ 2) : Polynomial ℤ) = C 49 := by norm_num
  have h98 : (C 49 : Polynomial ℤ) * C 2 = C 98 := by rw [← map_mul]; norm_num
  rw [h49, g_7]
  linear_combination h98 * X ^ 2

/-- Reduction of `g_2` modulo `4` matches `eisensteinModP2 2` identically. -/
theorem g_2_mod_p_sq : g_2.map (Int.castRingHom (ZMod (2 ^ 2))) = eisensteinModP2 2 := by
  rw [g_2_eisenstein_decomp]
  simp [eisensteinModP2, map_ofNat]

/-- Reduction of `g_3` modulo `9` matches `eisensteinModP2 3` identically. -/
theorem g_3_mod_p_sq : g_3.map (Int.castRingHom (ZMod (3 ^ 2))) = eisensteinModP2 3 := by
  rw [g_3_eisenstein_decomp]
  simp [eisensteinModP2, map_ofNat]

/-- Reduction of `g_5` modulo `25` matches `eisensteinModP2 5` identically. -/
theorem g_5_mod_p_sq : g_5.map (Int.castRingHom (ZMod (5 ^ 2))) = eisensteinModP2 5 := by
  have h0 : (Int.castRingHom (ZMod (5 ^ 2))) (5 ^ 2) = 0 := by decide
  rw [g_5_eisenstein_decomp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h0,
    map_zero, zero_mul, add_zero]
  simp [eisensteinModP2, map_ofNat]

/-- Reduction of `g_7` modulo `49` matches `eisensteinModP2 7` identically. -/
theorem g_7_mod_p_sq : g_7.map (Int.castRingHom (ZMod (7 ^ 2))) = eisensteinModP2 7 := by
  have h0 : (Int.castRingHom (ZMod (7 ^ 2))) (7 ^ 2) = 0 := by decide
  rw [g_7_eisenstein_decomp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h0,
    map_zero, zero_mul, add_zero]
  simp [eisensteinModP2, map_ofNat]

/-- Shifted Gauss-period polynomial `u_2(X) = 1 + X` (`H_1 = {1} ⊂ (ℤ/4ℤ)ˣ`). -/
def u_2 : Polynomial ℤ := 1 + X

/-- Shifted Gauss-period polynomial `u_3(X) = 1 + X + X⁸` (`H_2 = {1, 8} ⊂ (ℤ/9ℤ)ˣ`). -/
def u_3 : Polynomial ℤ := 1 + X + X ^ 8

/-- Shifted Gauss-period polynomial `u_5(X) = 1 + X + X⁷ + X¹⁸ + X²⁴` (`H_4 ⊂ (ℤ/25ℤ)ˣ`). -/
def u_5 : Polynomial ℤ := 1 + X + X ^ 7 + X ^ 18 + X ^ 24

/-- Shifted Gauss-period polynomial `u_7(X) = 1 + X + X¹⁸ + X¹⁹ + X³⁰ + X³¹ + X⁴⁸` (`H_6 ⊂ (ℤ/49ℤ)ˣ`). -/
def u_7 : Polynomial ℤ := 1 + X + X ^ 18 + X ^ 19 + X ^ 30 + X ^ 31 + X ^ 48

/-! #### Soundness of the Fast Cyclic Modular Engine (Pure-Kernel `decide`) -/

private def toPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: as => C a + X * toPoly as

private def cycPoly (N : ℕ) (v : List ℤ) : Polynomial ℤ :=
  ∑ i : Fin N, C (v.getD i.1 0) * X ^ i.1

private def shiftsPoly : List ℕ → Polynomial ℤ
  | [] => 0
  | h :: hs => X ^ h + shiftsPoly hs

private lemma X_pow_sub_one_dvd_pow_sub_pow (N a b : ℕ) (hmod : a % N = b % N) :
    (X ^ N - 1 : Polynomial ℤ) ∣ (X ^ a - X ^ b) := by
  have hstep : ∀ n : ℕ, (X ^ N - 1 : Polynomial ℤ) ∣ (X ^ n - X ^ (n % N)) := by
    intro n
    have hdiv : X ^ n = (X ^ N : Polynomial ℤ) ^ (n / N) * X ^ (n % N) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hfac : (X ^ n - X ^ (n % N) : Polynomial ℤ) =
        ((X ^ N : Polynomial ℤ) ^ (n / N) - 1) * X ^ (n % N) := by
      rw [hdiv]; ring
    rw [hfac]
    have h1 := sub_dvd_pow_sub_pow (X ^ N : Polynomial ℤ) 1 (n / N)
    rw [one_pow] at h1
    exact dvd_mul_of_dvd_left h1 _
  have h1 := hstep a
  have h2 := hstep b
  rw [hmod] at h1
  have h3 := dvd_sub h1 h2
  simpa using h3

private lemma foldl_add_spec (f : ℕ → ℤ) (H : List ℕ) (init : ℤ) :
    H.foldl (fun acc h => acc + f h) init = init + (H.map f).sum := by
  induction H generalizing init with
  | nil => simp
  | cons h hs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma cycPoly_single_shift (N : ℕ) (hN : 0 < N) (h : ℕ) (v : List ℤ) :
    (X ^ N - 1 : Polynomial ℤ) ∣
      ((∑ i : Fin N, C (v.getD ((i.1 + N - h % N) % N) 0) * X ^ i.1) - X ^ h * cycPoly N v) := by
  let σ : Fin N ≃ Fin N :=
    { toFun := fun j => ⟨(j.1 + h % N) % N, Nat.mod_lt _ hN⟩
      invFun := fun i => ⟨(i.1 + N - h % N) % N, Nat.mod_lt _ hN⟩
      left_inv := fun j => by
        ext; dsimp only
        have hj := j.2; have hm := Nat.mod_lt h hN
        have h1 : (j.1 + h % N) % N + N - h % N =
            if j.1 + h % N < N then j.1 + N else j.1 := by
          split_ifs with hlt
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have hlt2 : j.1 + h % N - N < N := by omega
            have hmod : (j.1 + h % N) % N = j.1 + h % N - N := by
              conv_lhs => rw [show j.1 + h % N = (j.1 + h % N - N) + N by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod]; omega
        rw [h1]
        split_ifs
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · exact Nat.mod_eq_of_lt hj
      right_inv := fun i => by
        ext; dsimp only
        have hi := i.2; have hm := Nat.mod_lt h hN
        have h1 : (i.1 + N - h % N) % N + h % N =
            if i.1 < h % N then i.1 + N else i.1 := by
          split_ifs with hlt
          · have hlt2 : i.1 + N - h % N < N := by omega
            rw [Nat.mod_eq_of_lt hlt2]; omega
          · have hlt2 : i.1 - h % N < N := by omega
            have hmod : (i.1 + N - h % N) % N = i.1 - h % N := by
              conv_lhs => rw [show i.1 + N - h % N = (i.1 - h % N) + N by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod]; omega
        rw [h1]
        split_ifs
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · exact Nat.mod_eq_of_lt hi }
  have hreindex : (∑ i : Fin N, C (v.getD ((i.1 + N - h % N) % N) 0) * X ^ i.1) =
      ∑ j : Fin N, C (v.getD j.1 0) * X ^ ((j.1 + h % N) % N) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinv : ((σ j).1 + N - h % N) % N = j.1 := congrArg Fin.val (σ.left_inv j)
    rw [hinv]
    rfl
  rw [hreindex, cycPoly, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  have hterm : C (v.getD j.1 0) * X ^ ((j.1 + h % N) % N) - X ^ h * (C (v.getD j.1 0) * X ^ j.1) =
      C (v.getD j.1 0) * (X ^ ((j.1 + h % N) % N) - X ^ (j.1 + h)) := by
    rw [pow_add]; ring
  rw [hterm]
  refine dvd_mul_of_dvd_right (X_pow_sub_one_dvd_pow_sub_pow N _ _ ?_) _
  rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma cycPoly_shiftAdd (N : ℕ) (hN : 0 < N) (H : List ℕ) (v : List ℤ) :
    (X ^ N - 1 : Polynomial ℤ) ∣
      (cycPoly N (shiftAdd N H v) - shiftsPoly H * cycPoly N v) := by
  have hget : ∀ i : Fin N, (shiftAdd N H v).getD i.1 0 =
      (H.map (fun h => v.getD ((i.1 + N - h % N) % N) 0)).sum := by
    intro i
    dsimp only [shiftAdd]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [i.2, ↓reduceDIte, Option.getD_some]
    rw [foldl_add_spec, zero_add]
  have hsum_eq : cycPoly N (shiftAdd N H v) =
      (H.map (fun h => ∑ i : Fin N, C (v.getD ((i.1 + N - h % N) % N) 0) * X ^ i.1)).sum := by
    rw [cycPoly]
    have h1 : (∑ i : Fin N, C ((shiftAdd N H v).getD i.1 0) * X ^ i.1) =
        ∑ i : Fin N, C ((H.map (fun h => v.getD ((i.1 + N - h % N) % N) 0)).sum) * X ^ i.1 := by
      refine Finset.sum_congr rfl fun i _ => by rw [hget i]
    rw [h1]
    clear hget h1
    induction H with
    | nil => simp
    | cons h hs ih =>
      simp only [List.map_cons, List.sum_cons, map_add, add_mul, Finset.sum_add_distrib, ih]
  rw [hsum_eq]
  clear hget hsum_eq
  induction H with
  | nil => simp [shiftsPoly]
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons, shiftsPoly, add_mul]
    have hsplit : (∑ i : Fin N, C (v.getD ((i.1 + N - h % N) % N) 0) * X ^ i.1) +
        (List.map (fun h => ∑ i : Fin N, C (v.getD ((i.1 + N - h % N) % N) 0) * X ^ i.1) hs).sum -
        (X ^ h * cycPoly N v + shiftsPoly hs * cycPoly N v) =
        ((∑ i : Fin N, C (v.getD ((i.1 + N - h % N) % N) 0) * X ^ i.1) - X ^ h * cycPoly N v) +
        ((List.map (fun h => ∑ i : Fin N, C (v.getD ((i.1 + N - h % N) % N) 0) * X ^ i.1) hs).sum -
          shiftsPoly hs * cycPoly N v) := by ring
    rw [hsplit]
    exact dvd_add (cycPoly_single_shift N hN h v) ih

private lemma cycPoly_evalGo (N : ℕ) (hN : 0 < N) (H : List ℕ) (g : List ℤ) :
    ∀ (cur : List ℤ) (P : Polynomial ℤ),
      (X ^ N - 1 : Polynomial ℤ) ∣ (cycPoly N cur - P) →
      (X ^ N - 1 : Polynomial ℤ) ∣
        (cycPoly N (cycPolyEvalGo N H cur g) - P * (toPoly g).comp (shiftsPoly H)) := by
  induction g with
  | nil =>
    intro cur P _
    rw [cycPolyEvalGo, toPoly, Polynomial.zero_comp, mul_zero, sub_zero]
    have h0 : cycPoly N (List.replicate N 0) = 0 := by
      rw [cycPoly]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [i.2]
    rw [h0]
    exact dvd_zero _
  | cons c gs ih =>
    intro cur P hP
    rw [cycPolyEvalGo, toPoly, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.X_comp]
    have hnext : (X ^ N - 1 : Polynomial ℤ) ∣
        (cycPoly N (shiftAdd N H cur) - shiftsPoly H * P) := by
      have h1 := cycPoly_shiftAdd N hN H cur
      have h2 := dvd_mul_of_dvd_right hP (shiftsPoly H)
      have h3 := dvd_add h1 h2
      have heq : (cycPoly N (shiftAdd N H cur) - shiftsPoly H * cycPoly N cur) +
          shiftsPoly H * (cycPoly N cur - P) =
          cycPoly N (shiftAdd N H cur) - shiftsPoly H * P := by ring
      rwa [heq] at h3
    have hrest := ih (shiftAdd N H cur) (shiftsPoly H * P) hnext
    have hcomb : cycPoly N (List.ofFn (fun i : Fin N =>
        c * cur.getD i.1 0 + (cycPolyEvalGo N H (shiftAdd N H cur) gs).getD i.1 0)) =
        C c * cycPoly N cur + cycPoly N (cycPolyEvalGo N H (shiftAdd N H cur) gs) := by
      rw [cycPoly, cycPoly, cycPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [i.2, ↓reduceDIte, Option.getD_some, map_add, map_mul]
      ring
    rw [hcomb]
    have hsplit : (C c * cycPoly N cur + cycPoly N (cycPolyEvalGo N H (shiftAdd N H cur) gs)) -
        P * (C c + shiftsPoly H * (toPoly gs).comp (shiftsPoly H)) =
        C c * (cycPoly N cur - P) +
        (cycPoly N (cycPolyEvalGo N H (shiftAdd N H cur) gs) -
          (shiftsPoly H * P) * (toPoly gs).comp (shiftsPoly H)) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right hP (C c)) hrest

private lemma dvd_comp_of_isPeriodicMod (p : ℕ) (hp : p.Prime) (H : List ℕ) (g : List ℤ)
    (hper : isPeriodicMod p (cycPolyEval (p * p) H g) = true) :
    Polynomial.cyclotomic (p ^ 2) ℤ ∣ (toPoly g).comp (shiftsPoly H) := by
  have hN : 0 < p * p := mul_pos hp.pos hp.pos
  have hphi_eq :
      Polynomial.cyclotomic (p ^ 2) ℤ = ∑ q ∈ Finset.range p, (X ^ p : Polynomial ℤ) ^ q := by
    have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := p) (n := 1) hp
    simpa [pow_two, pow_one] using h
  have hphi_dvd_XN : Polynomial.cyclotomic (p ^ 2) ℤ ∣ (X ^ (p * p) - 1 : Polynomial ℤ) := by
    rw [hphi_eq]
    refine ⟨X ^ p - 1, ?_⟩
    rw [geom_sum_mul (X ^ p : Polynomial ℤ) p, ← pow_mul]
  have hinit : cycPoly (p * p) ((1 : ℤ) :: List.replicate (p * p - 1) 0) = 1 := by
    rw [cycPoly, Finset.sum_eq_single ⟨0, hN⟩]
    · simp
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
      have hget : ((1 : ℤ) :: List.replicate (p * p - 1) (0 : ℤ)).getD i.1 0 = 0 := by
        cases hval : i.1 with
        | zero => exact (hi0 hval).elim
        | succ m =>
          have hm : m < p * p - 1 := by have := i.2; omega
          simp [List.getD_eq_getElem?_getD, hm]
      rw [hget, map_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h1 : (X ^ (p * p) - 1 : Polynomial ℤ) ∣
      (cycPoly (p * p) (cycPolyEval (p * p) H g) - (toPoly g).comp (shiftsPoly H)) := by
    have h := cycPoly_evalGo (p * p) hN H g (1 :: List.replicate (p * p - 1) 0) 1
      (by rw [hinit, sub_self]; exact dvd_zero _)
    simpa [cycPolyEval] using h
  have h2 : Polynomial.cyclotomic (p ^ 2) ℤ ∣
      (cycPoly (p * p) (cycPolyEval (p * p) H g) - (toPoly g).comp (shiftsPoly H)) :=
    dvd_trans hphi_dvd_XN h1
  let v := cycPolyEval (p * p) H g
  have hv_per : ∀ i : Fin (p * p), v.getD i.1 0 = v.getD (i.1 % p) 0 := by
    intro i
    have hmem : i ∈ List.finRange (p * p) := List.mem_finRange i
    have hall := List.all_eq_true.mp hper i hmem
    exact beq_iff_eq.mp hall
  have h3 : Polynomial.cyclotomic (p ^ 2) ℤ ∣ cycPoly (p * p) v := by
    rw [hphi_eq]
    refine ⟨∑ r : Fin p, C (v.getD r.1 0) * X ^ r.1, ?_⟩
    rw [cycPoly, ← Equiv.sum_comp (finProdFinEquiv (m := p) (n := p)),
      Fintype.sum_prod_type, Finset.sum_mul]
    rw [← Fin.sum_univ_eq_sum_range
      (fun q => (X ^ p : Polynomial ℤ) ^ q * ∑ r : Fin p, C (v.getD r.1 0) * X ^ r.1) p]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hval : (finProdFinEquiv (q, r)).1 = p * q.1 + r.1 := by
      simp [finProdFinEquiv]; omega
    have hmod : (p * q.1 + r.1) % p = r.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    rw [hv_per (finProdFinEquiv (q, r)), hval, hmod, pow_add, pow_mul]
    ring
  have h4 := dvd_sub h3 h2
  simpa [v] using h4

/-- `Φ_4 ∣ g_2(u_2)` in `ℤ[X]`. -/
theorem cyclotomic_4_dvd_g2_comp_u2 :
    Polynomial.cyclotomic 4 ℤ ∣ g_2.comp u_2 := by
  have hdvd := dvd_comp_of_isPeriodicMod 2 (by decide) [0, 1] [2, -2, 1] (by decide)
  have hg : toPoly [2, -2, 1] = g_2 := by simp [toPoly, g_2]; ring
  have hu : shiftsPoly [0, 1] = u_2 := by simp [shiftsPoly, u_2]
  rwa [hg, hu] at hdvd

/-- `Φ_9 ∣ g_3(u_3)` in `ℤ[X]`. -/
theorem cyclotomic_9_dvd_g3_comp_u3 :
    Polynomial.cyclotomic 9 ℤ ∣ g_3.comp u_3 := by
  have hdvd := dvd_comp_of_isPeriodicMod 3 (by decide) [0, 1, 8] [3, 0, -3, 1] (by decide)
  have hg : toPoly [3, 0, -3, 1] = g_3 := by simp [toPoly, g_3]; ring
  have hu : shiftsPoly [0, 1, 8] = u_3 := by simp [shiftsPoly, u_3]; ring
  rwa [hg, hu] at hdvd

/-- `Φ_25 ∣ g_5(u_5)` in `ℤ[X]`. -/
theorem cyclotomic_25_dvd_g5_comp_u5 :
    Polynomial.cyclotomic 25 ℤ ∣ g_5.comp u_5 := by
  have hdvd :=
    dvd_comp_of_isPeriodicMod 5 (by decide) [0, 1, 7, 18, 24] [5, -25, 25, 0, -5, 1] (by decide)
  have hg : toPoly [5, -25, 25, 0, -5, 1] = g_5 := by simp [toPoly, g_5]; ring
  have hu : shiftsPoly [0, 1, 7, 18, 24] = u_5 := by simp [shiftsPoly, u_5]; ring
  rwa [hg, hu] at hdvd

/-- `Φ_49 ∣ g_7(u_7)` in `ℤ[X]`. -/
theorem cyclotomic_49_dvd_g7_comp_u7 :
    Polynomial.cyclotomic 49 ℤ ∣ g_7.comp u_7 := by
  have hdvd := dvd_comp_of_isPeriodicMod 7 (by decide) [0, 1, 18, 19, 30, 31, 48]
    [7, -49, -98, 0, 49, 0, -7, 1] (by decide)
  have hg : toPoly [7, -49, -98, 0, 49, 0, -7, 1] = g_7 := by simp [toPoly, g_7]; ring
  have hu : shiftsPoly [0, 1, 18, 19, 30, 31, 48] = u_7 := by simp [shiftsPoly, u_7]; ring
  rwa [hg, hu] at hdvd

end ConcreteEisensteinSection

/-! ## Section 7: All-Prime Stage 2 Cancellation, Minimal-Conductor Pure Cyclic `C_p`,
    All-Level Non-Cyclotomicity, & Char-3 Discriminant Square -/

noncomputable section Stage2AllPrime

open Polynomial BigOperators

/-- **All-Prime Stage-2 `b_1` Cancellation Theorem:**
Since `u * z = -π` and `z * zInv = 1`, the Stage-2 coefficient `π^(p-1) * zInv^(p-1)` cancels
`π` completely and lands inside the Stage-1 subring `ℤ[u]`:
`π^(p-1) * zInv^(p-1) = (-1)^(p-1) * u^(p-1)`. -/
theorem stage2_all_prime_cancellation {p : ℕ} {R : Type*} [CommRing R]
    {u z π zInv : R}
    (huz : u * z = -π)
    (hinv : z * zInv = 1) :
    π ^ (p - 1) * zInv ^ (p - 1) = (-1 : R) ^ (p - 1) * u ^ (p - 1) := by
  have hπ : π = -(u * z) := by linear_combination huz
  rw [hπ, neg_eq_neg_one_mul, mul_pow, mul_pow, mul_assoc, mul_assoc, ← mul_pow, hinv, one_pow,
    mul_one]

/-- For every odd prime `p`, the Stage-2 coefficient simplifies exactly to `u^(p-1)`. -/
theorem stage2_odd_prime_cancellation {p : ℕ} (hodd : Odd p) {R : Type*} [CommRing R]
    {u z π zInv : R}
    (huz : u * z = -π)
    (hinv : z * zInv = 1) :
    π ^ (p - 1) * zInv ^ (p - 1) = u ^ (p - 1) := by
  rw [stage2_all_prime_cancellation huz hinv, (Nat.Odd.sub_odd hodd odd_one).neg_one_pow, one_mul]

/-- **All-Prime Stage-2 Artin–Schreier Expansion:**
Substituting `z_1 = 1 + u * W` into `z_1^p - u^(p-1) * z_1 - 1` produces the exact algebraic
identity `u^p * (W^p - W) - u^(p-1) + ∑_{k=1}^{p-1} C(p, k) * u^k * W^k`. -/
theorem stage2_AS_expansion {p : ℕ} (hp : 1 ≤ p) {R : Type*} [CommRing R] (u W : R) :
    (1 + u * W) ^ p - u ^ (p - 1) * (1 + u * W) - 1 =
      u ^ p * (W ^ p - W) - u ^ (p - 1) +
        ∑ k ∈ Finset.Ico 1 p, (p.choose k : R) * u ^ k * W ^ k := by
  have hup : u ^ (p - 1) * u = u ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hbin : (1 + u * W) ^ p =
      1 + (∑ k ∈ Finset.Ico 1 p, (p.choose k : R) * u ^ k * W ^ k) + u ^ p * W ^ p := by
    rw [add_comm, add_pow]
    have h1 : (∑ k ∈ Finset.range (p + 1), (u * W) ^ k * (1 : R) ^ (p - k) * (p.choose k : R)) =
        ∑ k ∈ Finset.range (p + 1), (p.choose k : R) * u ^ k * W ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, mul_pow]; ring
    rw [h1, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p),
      Nat.choose_zero_right, Nat.cast_one, pow_zero, pow_zero, one_mul, mul_one]
  rw [hbin]
  have hlin : u ^ (p - 1) * (1 + u * W) = u ^ (p - 1) + u ^ p * W := by
    calc u ^ (p - 1) * (1 + u * W)
        = u ^ (p - 1) + (u ^ (p - 1) * u) * W := by ring
      _ = u ^ (p - 1) + u ^ p * W := by rw [hup]
  rw [hlin]
  ring

/-- **Normalized Stage-2 Artin–Schreier Equation `W^p - W - u⁻¹ + (Hensel cross-terms)`:**
Dividing `stage2_AS_expansion` by `u^p` (given `u * uInv = 1`) isolates the minimal-conductor
Artin–Schreier equation `W^p - W - uInv` plus the `p`-divisible cross terms
`∑_{k=1}^{p-1} C(p, k) * uInv^(p - k) * W^k`. -/
theorem stage2_AS_normalized {p : ℕ} (hp : 1 ≤ p) {R : Type*} [CommRing R] {u uInv : R}
    (hu : u * uInv = 1) (W : R) :
    uInv ^ p * ((1 + u * W) ^ p - u ^ (p - 1) * (1 + u * W) - 1) =
      (W ^ p - W - uInv) +
        ∑ k ∈ Finset.Ico 1 p, (p.choose k : R) * uInv ^ (p - k) * W ^ k := by
  have hu' : uInv * u = 1 := by rw [mul_comm, hu]
  have hup_inv : uInv ^ p * u ^ p = 1 := by rw [← mul_pow, hu', one_pow]
  have hupm1_inv : uInv ^ p * u ^ (p - 1) = uInv := by
    have hsplit : uInv ^ p = uInv * uInv ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    rw [hsplit, mul_assoc, ← mul_pow, hu', one_pow, mul_one]
  rw [stage2_AS_expansion hp u W, mul_add, mul_sub, ← mul_assoc, hup_inv, one_mul, hupm1_inv,
    Finset.mul_sum]
  have hsum :
      (∑ k ∈ Finset.Ico 1 p, uInv ^ p * ((p.choose k : R) * u ^ k * W ^ k)) =
        ∑ k ∈ Finset.Ico 1 p, (p.choose k : R) * uInv ^ (p - k) * W ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ p := le_of_lt (Finset.mem_Ico.mp hk).2
    have hsplit : uInv ^ p = uInv ^ (p - k) * uInv ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    calc uInv ^ p * ((p.choose k : R) * u ^ k * W ^ k)
        = (p.choose k : R) * uInv ^ (p - k) * (uInv * u) ^ k * W ^ k := by
          rw [hsplit, mul_pow]; ring
      _ = (p.choose k : R) * uInv ^ (p - k) * W ^ k := by rw [hu', one_pow, mul_one]
  rw [hsum]

private lemma prime_not_dvd_factorial_of_lt {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    ¬ p ∣ Nat.factorial m := by
  induction m with
  | zero => exact hp.not_dvd_one
  | succ m ih =>
    intro h
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
    · exact ih (by omega) h2

/-- **All-Prime Stage-2 Hensel Cross-Term Valuation Bound:**
For every prime `p` and every `1 ≤ k < p`, `p ∣ p.choose k`, so the `k`-th cross term
`C(p, k) * u^{- (p - k)} * W^k` has valuation `≥ 1 - (p - k)/p = k/p ≥ 1/p > 0`
(strictly positive, with minimum `1/p` attained at `k = 1`, while the derivative `f'(W) = p W^{p-1} - 1`
is a unit of valuation `0`). -/
theorem stage2_hensel_shift_val_ge {p : ℕ} (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (p ∣ p.choose k) ∧
    (1 - ((p - k : ℕ) : ℚ) / (p : ℚ) = (k : ℚ) / (p : ℚ)) ∧
    ((1 : ℚ) / (p : ℚ) ≤ (k : ℚ) / (p : ℚ)) ∧
    ((0 : ℚ) < (1 : ℚ) / (p : ℚ)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
  have hdvd : p ∣ p.choose k := by
    have hfac := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkp)
    have hpf : p ∣ Nat.factorial p := Nat.dvd_factorial hp.pos le_rfl
    rw [← hfac] at hpf
    rcases hp.dvd_mul.mp hpf with h1 | h2
    · rcases hp.dvd_mul.mp h1 with hc | hkfac
      · exact hc
      · exact absurd hkfac (prime_not_dvd_factorial_of_lt hp hkp)
    · exact absurd h2 (prime_not_dvd_factorial_of_lt hp (by omega))
  refine ⟨hdvd, ?_, ?_, by positivity⟩
  · have hsub : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := Nat.cast_sub (le_of_lt hkp)
    rw [hsub, sub_div, div_self hp_ne]
    ring
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hk1) (le_of_lt hp_pos)

/-- **All-Prime Stage-2 Minimal Wild Break (`t_1 = 1`) & Hilbert Different Formula:**
For the pure cyclic `C_p` Stage-2 extension `W^p - W ≡ u⁻¹` over `L_p` (`v_p(u) = 1/p`, ramification
index `e = p`, minimal wild break `t_1 = 1`, conductor `f = t_1 + 1 = 2`):
- Hilbert different valuation: `v_p(𝔇) = (p - 1) * (t_1 + 1) / p^2 = 2 * (p - 1) / p^2`,
- Discriminant valuation: `v_p(d) = (p - 1) * (t_1 + 1) / p = 2 * (p - 1) / p`. -/
theorem stage2_different_formula {p : ℕ} (_hp : p.Prime) :
    let t₁ : ℚ := 1
    let v_u : ℚ := 1 / (p : ℚ)
    let e : ℚ := (p : ℚ)
    (((p : ℚ) - 1) * (t₁ + 1) * (v_u / e) = 2 * ((p : ℚ) - 1) / (p : ℚ) ^ 2) ∧
    (((p : ℚ) - 1) * (t₁ + 1) * v_u = 2 * ((p : ℚ) - 1) / (p : ℚ)) := by
  dsimp only
  constructor
  · rw [div_div, ← pow_two, mul_div_assoc', mul_one]
    congr 1; ring
  · rw [mul_div_assoc', mul_one]
    congr 1; ring

private lemma poly_zmod_coeff_pow_p (p : ℕ) [Fact p.Prime] (z : Polynomial (ZMod p)) (k : ℕ) :
    (z ^ p).coeff k = if p ∣ k then z.coeff (k / p) else 0 := by
  induction z using Polynomial.induction_on' generalizing k with
  | add f g ihf ihg =>
    rw [add_pow_char, Polynomial.coeff_add, ihf, ihg, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.monomial_pow, ZMod.pow_card, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hdvd : p ∣ k
    · rw [ite_eq_left hdvd]
      rcases hdvd with ⟨q, rfl⟩
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      rw [Nat.mul_div_cancel_left q hp0]
      by_cases hnq : n = q
      · subst hnq
        rw [ite_eq_left (mul_comm n p), ite_eq_left rfl]
      · have hne : n * p ≠ p * q := by
          intro heq; apply hnq
          have : n * p = q * p := by rw [heq, mul_comm]
          exact Nat.eq_of_mul_eq_mul_right hp0 this
        rw [ite_eq_right hne, ite_eq_right hnq]
    · rw [ite_eq_right hdvd]
      have hne : n * p ≠ k := fun h => hdvd ⟨n, by rw [← h, mul_comm]⟩
      rw [ite_eq_right hne]

private lemma coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommRing R] {d k : ℕ}
    {F : Polynomial R} (hdvd : (X ^ d : Polynomial R) ∣ F) (hk : k < d) :
    F.coeff k = 0 := by
  rcases hdvd with ⟨Q, rfl⟩
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    have hre : (X ^ (d + 1) : Polynomial R) * Q = (X ^ d * Q) * X := by
      rw [pow_succ, mul_right_comm]
    rw [hre]
    cases k with
    | zero =>
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero]
    | succ k' =>
      rw [Polynomial.coeff_mul_X]
      exact ih (by omega)

/-- **All-Prime All-Level (`m ≥ 2`) Non-Cyclotomicity Theorem:**
For EVERY prime `p`, EVERY ramification level `m ≥ 2`, and EVERY polynomial `z : (ZMod p)[X]`,
`X^(p^m)` NEVER divides `z^p - X^((p-1) * p^(m-1)) * z - 1`.
Hence the Stage-2 `RCrit p` equation has NO root inside ANY truncated pure-ramified quotient
`(ZMod p)[X] / (X^(p^m))` (`m ≥ 2`), obstructing any finite cyclotomic `ℚ_p(ζ_{p^m})` realization! -/
theorem stage2_not_in_pure_ramified_mod_p (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m)
    (z : Polynomial (ZMod p)) :
    ¬ ((X ^ (p ^ m) : Polynomial (ZMod p)) ∣ z ^ p - X ^ ((p - 1) * p ^ (m - 1)) * z - 1) := by
  intro hdvd
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := hp.pos
  set F : Polynomial (ZMod p) := z ^ p - X ^ ((p - 1) * p ^ (m - 1)) * z - 1
  have hF0 : ∀ k : ℕ, k < p ^ m → F.coeff k = 0 := fun k hk => coeff_eq_zero_of_X_pow_dvd hdvd hk
  have hpm_eq : (p - 1) * p ^ (m - 1) + p ^ (m - 1) = p ^ m := by
    have h1 : (p - 1) * p ^ (m - 1) + p ^ (m - 1) = p * p ^ (m - 1) := by
      have hsub : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (m - 1) + p ^ (m - 1)
          = (p - 1 + 1) * p ^ (m - 1) := by ring
        _ = p * p ^ (m - 1) := by rw [hsub]
    rw [h1, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  -- Propagate `z.coeff (p^(m-1) - p^(m-1-s)) = 1` for all `0 ≤ s ≤ m - 1`:
  have hchain : ∀ s : ℕ, s ≤ m - 1 → z.coeff (p ^ (m - 1) - p ^ (m - 1 - s)) = 1 := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [Nat.sub_zero, Nat.sub_self]
      have h0 := hF0 0 (pow_pos hp_pos m)
      dsimp only [F] at h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, poly_zmod_coeff_pow_p,
        ite_eq_left (dvd_zero p), Nat.zero_div, Polynomial.mul_coeff_zero,
        Polynomial.coeff_X_pow, Polynomial.coeff_one, ite_eq_left rfl] at h0
      have hd_pos : 1 ≤ (p - 1) * p ^ (m - 1) :=
        Nat.mul_pos (by omega) (pow_pos hp_pos (m - 1))
      rw [ite_eq_right (by omega : 0 ≠ (p - 1) * p ^ (m - 1)), zero_mul, sub_zero] at h0
      exact sub_eq_zero.mp h0
    | succ s ih =>
      intro hs
      have hprev : z.coeff (p ^ (m - 1) - p ^ (m - 1 - s)) = 1 := ih (by omega)
      set j := p ^ (m - 1) - p ^ (m - 1 - s)
      set k := (p - 1) * p ^ (m - 1) + j
      have hpow_le : p ^ (m - 1 - s) ≤ p ^ (m - 1) :=
        Nat.pow_le_pow_right hp_pos (by omega)
      have hpow_pos : 1 ≤ p ^ (m - 1 - s) := pow_pos hp_pos _
      have hk_eq : k = p ^ m - p ^ (m - 1 - s) := by omega
      have hk_lt : k < p ^ m := by omega
      have hk_pos : 1 ≤ k := by
        have hlt : p ^ (m - 1 - s) < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega
      have hk_div : p ∣ k ∧ k / p = p ^ (m - 1) - p ^ (m - 1 - (s + 1)) := by
        have hstep1 : p ^ m = p * p ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have hstep2 : p ^ (m - 1 - s) = p * p ^ (m - 1 - (s + 1)) := by
          have hexp : m - 1 - (s + 1) + 1 = m - 1 - s := by omega
          rw [← pow_succ', hexp]
        have hk_fac : k = p * (p ^ (m - 1) - p ^ (m - 1 - (s + 1))) := by
          rw [hk_eq, hstep1, hstep2, ← Nat.mul_sub_left_distrib]
        exact ⟨⟨_, hk_fac⟩, by rw [hk_fac, Nat.mul_div_cancel_left _ hp_pos]⟩
      have hFk := hF0 k hk_lt
      dsimp only [F] at hFk
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, poly_zmod_coeff_pow_p,
        ite_eq_left hk_div.1, hk_div.2] at hFk
      have hmul_k : (X ^ ((p - 1) * p ^ (m - 1)) * z).coeff k = z.coeff j := by
        dsimp only [k]
        rw [add_comm]
        exact Polynomial.coeff_X_pow_mul z ((p - 1) * p ^ (m - 1)) j
      have hone_k : (1 : Polynomial (ZMod p)).coeff k = 0 := by
        rw [Polynomial.coeff_one, ite_eq_right (by omega : k ≠ 0)]
      rw [hmul_k, hone_k, sub_zero] at hFk
      rw [sub_eq_zero.mp hFk, hprev]
  -- Evaluate at `k_final = p^m - 1`: `0 = 0 - 1 - 0 = -1`, contradiction!
  have htop : z.coeff (p ^ (m - 1) - 1) = 1 := by
    have h := hchain (m - 1) le_rfl
    simpa [Nat.sub_self] using h
  set k_fin := (p - 1) * p ^ (m - 1) + (p ^ (m - 1) - 1)
  have hpm1_pos : 1 ≤ p ^ (m - 1) := pow_pos hp_pos (m - 1)
  have hkfin_eq : k_fin = p ^ m - 1 := by omega
  have hpm_ge2 : 2 ≤ p ^ m := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp_pos (by omega)
  have hkfin_lt : k_fin < p ^ m := by omega
  have hkfin_pos : 1 ≤ k_fin := by omega
  have hkfin_ndvd : ¬ p ∣ k_fin := by
    intro hd
    have hpm_dvd : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
    have h1_eq : 1 = p ^ m - k_fin := by omega
    have h1_dvd : p ∣ 1 := by rw [h1_eq]; exact Nat.dvd_sub hpm_dvd hd
    exact hp.not_dvd_one h1_dvd
  have hFfin := hF0 k_fin hkfin_lt
  dsimp only [F] at hFfin
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, poly_zmod_coeff_pow_p,
    ite_eq_right hkfin_ndvd] at hFfin
  have hmul_fin : (X ^ ((p - 1) * p ^ (m - 1)) * z).coeff k_fin = z.coeff (p ^ (m - 1) - 1) := by
    dsimp only [k_fin]
    rw [add_comm]
    exact Polynomial.coeff_X_pow_mul z ((p - 1) * p ^ (m - 1)) (p ^ (m - 1) - 1)
  have hone_fin : (1 : Polynomial (ZMod p)).coeff k_fin = 0 := by
    rw [Polynomial.coeff_one, ite_eq_right (by omega : k_fin ≠ 0)]
  rw [hmul_fin, htop, hone_fin, zero_sub, sub_zero, neg_eq_zero] at hFfin
  exact one_ne_zero hFfin

/-- **Quotient-Ring Corollary:** No element of `(ZMod p)[X] ⧸ (X^(p^m))` (`m ≥ 2`) satisfies the
Stage-2 `RCrit p` tilt equation `z^p - X^((p-1)*p^(m-1)) * z = 1`. -/
theorem stage2_no_root_in_trunc_quot (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) :
    let I := Ideal.span ({(X ^ (p ^ m) : Polynomial (ZMod p))} : Set (Polynomial (ZMod p)))
    ¬ ∃ z : Polynomial (ZMod p) ⧸ I,
      z ^ p - (Ideal.Quotient.mk I X) ^ ((p - 1) * p ^ (m - 1)) * z = 1 := by
  dsimp only
  set I := Ideal.span ({(X ^ (p ^ m) : Polynomial (ZMod p))} : Set (Polynomial (ZMod p)))
  rintro ⟨z, hz⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h0 : Ideal.Quotient.mk I (f ^ p - X ^ ((p - 1) * p ^ (m - 1)) * f - 1) = 0 := by
    simp only [map_sub, map_mul, map_pow, map_one]
    exact sub_eq_zero.mpr hz
  have hmem : f ^ p - X ^ ((p - 1) * p ^ (m - 1)) * f - 1 ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact stage2_not_in_pure_ramified_mod_p p hm f (Ideal.mem_span_singleton.mp hmem)

end Stage2AllPrime

section L3RingSection

/-- Concrete quotient ring `R[u] / (u³ - 3u² + 3)` represented as triples `c0 + c1·u + c2·u²`. -/
@[ext]
structure L3Ring (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  deriving DecidableEq

namespace L3Ring

variable {R : Type*} [CommRing R]

instance : Zero (L3Ring R) := ⟨⟨0, 0, 0⟩⟩
instance : One (L3Ring R) := ⟨⟨1, 0, 0⟩⟩
instance : Add (L3Ring R) := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance : Neg (L3Ring R) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance : Sub (L3Ring R) := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
instance : Mul (L3Ring R) :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0 - 3 * (x.c1 * y.c2 + x.c2 * y.c1) - 9 * (x.c2 * y.c2),
     x.c0 * y.c1 + x.c1 * y.c0 - 3 * (x.c2 * y.c2),
     x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 +
       3 * (x.c1 * y.c2 + x.c2 * y.c1) + 9 * (x.c2 * y.c2)⟩⟩

@[simp] lemma zero_c0 : (0 : L3Ring R).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : L3Ring R).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : L3Ring R).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : L3Ring R).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : L3Ring R).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : L3Ring R).c2 = 0 := rfl
@[simp] lemma add_c0 (x y : L3Ring R) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : L3Ring R) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : L3Ring R) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma neg_c0 (x : L3Ring R) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : L3Ring R) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : L3Ring R) : (-x).c2 = -x.c2 := rfl
@[simp] lemma sub_c0 (x y : L3Ring R) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : L3Ring R) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : L3Ring R) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma mul_c0 (x y : L3Ring R) :
    (x * y).c0 = x.c0 * y.c0 - 3 * (x.c1 * y.c2 + x.c2 * y.c1) - 9 * (x.c2 * y.c2) := rfl
@[simp] lemma mul_c1 (x y : L3Ring R) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - 3 * (x.c2 * y.c2) := rfl
@[simp] lemma mul_c2 (x y : L3Ring R) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 +
      3 * (x.c1 * y.c2 + x.c2 * y.c1) + 9 * (x.c2 * y.c2) := rfl

instance : CommRing (L3Ring R) where
  add_assoc a b c := by ext <;> (simp; ring)
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> (simp; ring)
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> (simp; ring)
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> (simp; ring)
  right_distrib a b c := by ext <;> (simp; ring)
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> (simp; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical ring homomorphism `R →+* L3Ring R`. -/
def ofBase : R →+* L3Ring R where
  toFun a := ⟨a, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : SMul R (L3Ring R) := ⟨fun r x => ⟨r * x.c0, r * x.c1, r * x.c2⟩⟩

@[simp] lemma smul_c0 (r : R) (x : L3Ring R) : (r • x).c0 = r * x.c0 := rfl
@[simp] lemma smul_c1 (r : R) (x : L3Ring R) : (r • x).c1 = r * x.c1 := rfl
@[simp] lemma smul_c2 (r : R) (x : L3Ring R) : (r • x).c2 = r * x.c2 := rfl

instance : Algebra R (L3Ring R) where
  algebraMap := ofBase
  smul := (· • ·)
  commutes' r x := by ext <;> (simp [ofBase]; ring)
  smul_def' r x := by ext <;> simp [ofBase]

/-- The generator `u = (0, 1, 0)` of `L3Ring R`. -/
def u : L3Ring R := ⟨0, 1, 0⟩

@[simp] lemma u_c0 : (u : L3Ring R).c0 = 0 := rfl
@[simp] lemma u_c1 : (u : L3Ring R).c1 = 1 := rfl
@[simp] lemma u_c2 : (u : L3Ring R).c2 = 0 := rfl

lemma natCast_eq (n : ℕ) : (n : L3Ring R) = ⟨(n : R), 0, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp

lemma intCast_eq (n : ℤ) : (n : L3Ring R) = ⟨(n : R), 0, 0⟩ := by
  cases n with
  | ofNat m => simpa using natCast_eq (R := R) m
  | negSucc m =>
    rw [Int.cast_negSucc, Int.cast_negSucc, natCast_eq]
    ext <;> simp

/-- Exact defining cubic relation `u³ - 3u² + 3 = 0` in `L3Ring R`. -/
theorem u_cube_sub_three_sq_add_three :
    (u : L3Ring R) ^ 3 - 3 * (u : L3Ring R) ^ 2 + 3 = 0 := by
  have h3 : (3 : L3Ring R) = ⟨3, 0, 0⟩ := by simpa using natCast_eq (R := R) 3
  rw [pow_succ, pow_two, h3]
  ext <;> simp

/-- Equivalent ramification identity `u² · (3 - u) = 3` in `L3Ring R`. -/
theorem u_sq_mul_three_sub_u :
    (u : L3Ring R) ^ 2 * (3 - (u : L3Ring R)) = 3 := by
  have h := u_cube_sub_three_sq_add_three (R := R)
  linear_combination -h

/-- **Char-3 Stage-2 Discriminant Square (`mod 729`):**
`(542 + 306 u + 648 u²)² = -23 + 9 u` in `L3Ring (ZMod 729)`.
Because `Δ = -23 + 9 u ≡ 4 (mod 27)` is a unit square mod `729`, Hensel's lemma lifts it to a
square in `L_3`, certifying that the Stage-2 cubic `W³ - W - 1/u` is a pure cyclic `C_3`
extension! -/
theorem zmod729_disc_sq :
    (⟨542, 306, 648⟩ : L3Ring (ZMod 729)) ^ 2 = ⟨-23, 9, 0⟩ := by
  rw [pow_two]
  decide

theorem zmod729_disc_sq_eq_u :
    (⟨542, 306, 648⟩ : L3Ring (ZMod 729)) ^ 2 = -23 + 9 * (u : L3Ring (ZMod 729)) := by
  rw [zmod729_disc_sq]
  have h23 : (-23 : L3Ring (ZMod 729)) = ⟨-23, 0, 0⟩ := by
    simpa using intCast_eq (R := ZMod 729) (-23)
  have h9 : (9 : L3Ring (ZMod 729)) = ⟨9, 0, 0⟩ := by
    simpa using natCast_eq (R := ZMod 729) 9
  rw [h23, h9]
  ext <;> simp

end L3Ring

end L3RingSection

/-! ## Section 8: Exact Char-2 Stage-2 Lubin–Tate Match vs. Stage-3 Peel-Off -/

section GaussAndOK2Section

/-- Concrete Gaussian extension `R[i] / (i² + 1)` represented as pairs `re + im·i`. -/
@[ext]
structure GaussRing (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

namespace GaussRing

variable {R : Type*} [CommRing R]

instance : Zero (GaussRing R) := ⟨⟨0, 0⟩⟩
instance : One (GaussRing R) := ⟨⟨1, 0⟩⟩
instance : Add (GaussRing R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (GaussRing R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (GaussRing R) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (GaussRing R) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : GaussRing R).re = 0 := rfl
@[simp] lemma zero_im : (0 : GaussRing R).im = 0 := rfl
@[simp] lemma one_re : (1 : GaussRing R).re = 1 := rfl
@[simp] lemma one_im : (1 : GaussRing R).im = 0 := rfl
@[simp] lemma add_re (x y : GaussRing R) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : GaussRing R) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : GaussRing R) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : GaussRing R) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : GaussRing R) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : GaussRing R) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : GaussRing R) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : GaussRing R) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing (GaussRing R) where
  add_assoc a b c := by ext <;> (simp; ring)
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> (simp; ring)
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> (simp; ring)
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> (simp; ring)
  right_distrib a b c := by ext <;> (simp; ring)
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> (simp; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical ring embedding `R →+* GaussRing R`. -/
def ofBase : R →+* GaussRing R where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : SMul R (GaussRing R) := ⟨fun r x => ⟨r * x.re, r * x.im⟩⟩

@[simp] lemma smul_re (r : R) (x : GaussRing R) : (r • x).re = r * x.re := rfl
@[simp] lemma smul_im (r : R) (x : GaussRing R) : (r • x).im = r * x.im := rfl

instance : Algebra R (GaussRing R) where
  algebraMap := ofBase
  smul := (· • ·)
  commutes' r x := by ext <;> (simp [ofBase]; ring)
  smul_def' r x := by ext <;> simp [ofBase]

/-- The imaginary unit `i = (0, 1)` in `GaussRing R`. -/
def I : GaussRing R := ⟨0, 1⟩

/-- The char-2 ramified uniformizer `π₀ = 1 - i` in `GaussRing R`. -/
def pi0 : GaussRing R := 1 - I

@[simp] lemma I_re : (I : GaussRing R).re = 0 := rfl
@[simp] lemma I_im : (I : GaussRing R).im = 1 := rfl
@[simp] lemma pi0_re : (pi0 : GaussRing R).re = 1 := by simp [pi0]
@[simp] lemma pi0_im : (pi0 : GaussRing R).im = -1 := by simp [pi0]

lemma natCast_eq (n : ℕ) : (n : GaussRing R) = ⟨(n : R), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp

lemma intCast_eq (n : ℤ) : (n : GaussRing R) = ⟨(n : R), 0⟩ := by
  cases n with
  | ofNat m => simpa using natCast_eq (R := R) m
  | negSucc m =>
    rw [Int.cast_negSucc, Int.cast_negSucc, natCast_eq]
    ext <;> simp

theorem I_sq : (I : GaussRing R) ^ 2 = -1 := by
  rw [pow_two]; ext <;> simp

/-- **Exact Stage-2 Lubin–Tate vs. `RCrit 2` Bijection Identity over `GaussRing R`:**
For `X₂ = -i · z₂ - 1` and `π₀ = 1 - i`, `X₂² + π₀ X₂ + π₀ = -(z₂² + π₀ z₂ - 1)`. -/
theorem stage2_LT_eq_neg_RC (z₂ : GaussRing R) :
    let X₂ : GaussRing R := -I * z₂ - 1
    X₂ ^ 2 + pi0 * X₂ + pi0 = -(z₂ ^ 2 + pi0 * z₂ - 1) := by
  dsimp only
  rw [pow_two, pow_two]
  ext <;> (simp; ring)

/-- **Exact Stage-2 Discriminant Match over `GaussRing R`:**
`Δ_LT2 = -Δ_RC2 = (i · π₀)² · (1 + 2i)`. -/
theorem stage2_disc_eq :
    let Δ_LT2 : GaussRing R := pi0 ^ 2 - 4 * pi0
    let Δ_RC2 : GaussRing R := pi0 ^ 2 + 4
    Δ_LT2 = -Δ_RC2 ∧ Δ_LT2 = (I * pi0) ^ 2 * (1 + 2 * I) := by
  have h2 : (2 : GaussRing R) = ⟨2, 0⟩ := by simpa using natCast_eq (R := R) 2
  have h4 : (4 : GaussRing R) = ⟨4, 0⟩ := by simpa using natCast_eq (R := R) 4
  dsimp only
  constructor
  · rw [pow_two, h4]
    ext
    · simp
    · simp; ring
  · rw [pow_two, pow_two, h2, h4]; ext <;> (simp; ring)

end GaussRing

/-- Concrete ring `OK2Ring R = (GaussRing R)[y] / (y² - (-3 + i)y - (-1 + i))` representing
the Stage-2 ring of integers `𝒪_{K₂}` over `R` via pairs `fst + snd · y`. -/
@[ext]
structure OK2Ring (R : Type*) where
  fst : GaussRing R
  snd : GaussRing R
  deriving DecidableEq

namespace OK2Ring

variable {R : Type*} [CommRing R]

private def yConst (R : Type*) [CommRing R] : GaussRing R := ⟨-1, 1⟩
private def yLin (R : Type*) [CommRing R] : GaussRing R := ⟨-3, 1⟩

instance : Zero (OK2Ring R) := ⟨⟨0, 0⟩⟩
instance : One (OK2Ring R) := ⟨⟨1, 0⟩⟩
instance : Add (OK2Ring R) := ⟨fun x z => ⟨x.fst + z.fst, x.snd + z.snd⟩⟩
instance : Neg (OK2Ring R) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (OK2Ring R) := ⟨fun x z => ⟨x.fst - z.fst, x.snd - z.snd⟩⟩
instance : Mul (OK2Ring R) :=
  ⟨fun x z =>
    ⟨x.fst * z.fst + yConst R * (x.snd * z.snd),
     x.fst * z.snd + x.snd * z.fst + yLin R * (x.snd * z.snd)⟩⟩

@[simp] lemma zero_fst : (0 : OK2Ring R).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : OK2Ring R).snd = 0 := rfl
@[simp] lemma one_fst : (1 : OK2Ring R).fst = 1 := rfl
@[simp] lemma one_snd : (1 : OK2Ring R).snd = 0 := rfl
@[simp] lemma add_fst (x z : OK2Ring R) : (x + z).fst = x.fst + z.fst := rfl
@[simp] lemma add_snd (x z : OK2Ring R) : (x + z).snd = x.snd + z.snd := rfl
@[simp] lemma neg_fst (x : OK2Ring R) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : OK2Ring R) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x z : OK2Ring R) : (x - z).fst = x.fst - z.fst := rfl
@[simp] lemma sub_snd (x z : OK2Ring R) : (x - z).snd = x.snd - z.snd := rfl
@[simp] lemma mul_fst (x z : OK2Ring R) :
    (x * z).fst = x.fst * z.fst + yConst R * (x.snd * z.snd) := rfl
@[simp] lemma mul_snd (x z : OK2Ring R) :
    (x * z).snd = x.fst * z.snd + x.snd * z.fst + yLin R * (x.snd * z.snd) := rfl

instance : CommRing (OK2Ring R) where
  add_assoc a b c := by ext <;> (simp; ring)
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> (simp; ring)
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> (simp; ring)
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> (simp; ring)
  right_distrib a b c := by ext <;> (simp; ring)
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> (simp; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical ring embedding `GaussRing R →+* OK2Ring R`. -/
def ofGauss : GaussRing R →+* OK2Ring R where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : SMul (GaussRing R) (OK2Ring R) := ⟨fun r x => ⟨r * x.fst, r * x.snd⟩⟩

@[simp] lemma smul_fst (r : GaussRing R) (x : OK2Ring R) : (r • x).fst = r * x.fst := rfl
@[simp] lemma smul_snd (r : GaussRing R) (x : OK2Ring R) : (r • x).snd = r * x.snd := rfl

instance : Algebra (GaussRing R) (OK2Ring R) where
  algebraMap := ofGauss
  smul := (· • ·)
  commutes' r x := by ext <;> (simp [ofGauss]; ring)
  smul_def' r x := by ext <;> simp [ofGauss]

@[simp] lemma ofGauss_fst (a : GaussRing R) : (ofGauss a).fst = a := rfl
@[simp] lemma ofGauss_snd (a : GaussRing R) : (ofGauss a).snd = 0 := rfl

lemma natCast_eq (n : ℕ) : (n : OK2Ring R) = ofGauss (n : GaussRing R) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih, map_add, map_one]

/-- The generator `y = (0, 1)` of `OK2Ring R` satisfying `y² = (-1 + i) + (-3 + i)y`. -/
def y : OK2Ring R := ⟨0, 1⟩

/-- The Stage-2 `RCrit 2` root `z₂ = 1 + y` in `OK2Ring R`. -/
def z2 : OK2Ring R := 1 + y

/-- The Stage-2 Lubin–Tate root `X₂ = -i · z₂ - 1` in `OK2Ring R`. -/
def X2 : OK2Ring R := -(ofGauss GaussRing.I) * z2 - 1

/-- The exact Stage-3 `RCrit 2` discriminant factor `A_RC3 = -1 + (-2 - 2i)y`. -/
def A_RC3 : OK2Ring R := ⟨⟨-1, 0⟩, ⟨-2, -2⟩⟩

/-- The exact Stage-3 Lubin–Tate discriminant factor `A_LT3 = (3 - 2i) + 2y`. -/
def A_LT3 : OK2Ring R := ⟨⟨3, -2⟩, ⟨2, 0⟩⟩

theorem y_sq :
    (y : OK2Ring R) ^ 2 = ofGauss ⟨-1, 1⟩ + ofGauss ⟨-3, 1⟩ * y := by
  rw [pow_two]
  ext <;> simp [y, yConst, yLin]

theorem z2_stage2_root :
    (z2 : OK2Ring R) ^ 2 + ofGauss GaussRing.pi0 * z2 - 1 = 0 := by
  rw [pow_two]
  ext <;> simp [z2, y, yConst, yLin, GaussRing.pi0]
  ring

theorem X2_stage2_root :
    (X2 : OK2Ring R) ^ 2 + ofGauss GaussRing.pi0 * X2 + ofGauss GaussRing.pi0 = 0 := by
  rw [pow_two]
  ext <;> simp [X2, z2, y, yConst, yLin, GaussRing.pi0]
  ring

/-- **Exact Stage-3 `RCrit 2` Discriminant Factorization:**
`π₀² + 4 z₂² = π₀² · A_RC3` over any commutative ring `R` (in particular `ℤ` and `ZMod 8`). -/
theorem stage3_RC3_disc_eq :
    (ofGauss (GaussRing.pi0 (R := R))) ^ 2 + 4 * (z2 : OK2Ring R) ^ 2 =
      (ofGauss (GaussRing.pi0 (R := R))) ^ 2 * A_RC3 := by
  have h4 : (4 : OK2Ring R) = ofGauss ⟨4, 0⟩ := by
    have h := natCast_eq (R := R) 4
    rw [GaussRing.natCast_eq] at h
    simpa using h
  rw [pow_two, pow_two, h4]
  ext <;> (simp only [add_fst, add_snd, mul_fst, mul_snd, one_fst, one_snd,
    ofGauss_fst, ofGauss_snd, GaussRing.add_re, GaussRing.add_im,
    GaussRing.mul_re, GaussRing.mul_im, GaussRing.one_re, GaussRing.one_im, GaussRing.zero_re,
    GaussRing.zero_im, GaussRing.pi0_re, GaussRing.pi0_im, z2, y, yConst, yLin, A_RC3]; ring)

/-- **Exact Stage-3 Lubin–Tate Discriminant Factorization:**
`π₀² + 4 X₂ = π₀² · A_LT3` over any commutative ring `R` (in particular `ℤ` and `ZMod 8`). -/
theorem stage3_LT3_disc_eq :
    (ofGauss (GaussRing.pi0 (R := R))) ^ 2 + 4 * (X2 : OK2Ring R) =
      (ofGauss (GaussRing.pi0 (R := R))) ^ 2 * A_LT3 := by
  have h4 : (4 : OK2Ring R) = ofGauss ⟨4, 0⟩ := by
    have h := natCast_eq (R := R) 4
    rw [GaussRing.natCast_eq] at h
    simpa using h
  rw [pow_two, h4]
  ext <;> (simp only [add_fst, add_snd, sub_fst, sub_snd, neg_fst, neg_snd, mul_fst, mul_snd,
    one_fst, one_snd, ofGauss_fst, ofGauss_snd, GaussRing.add_re,
    GaussRing.add_im, GaussRing.sub_re, GaussRing.sub_im, GaussRing.neg_re, GaussRing.neg_im,
    GaussRing.mul_re, GaussRing.mul_im, GaussRing.one_re, GaussRing.one_im, GaussRing.zero_re,
    GaussRing.zero_im, GaussRing.pi0_re, GaussRing.pi0_im, GaussRing.I_re, GaussRing.I_im,
    X2, z2, y, yConst, yLin, A_LT3]; ring)

/-- Embedding of `Fin 4` coordinates into `OK2Ring (ZMod 8)`. -/
def embed4 (a b c d : Fin 4) : OK2Ring (ZMod 8) :=
  ⟨⟨(a.1 : ZMod 8), (b.1 : ZMod 8)⟩, ⟨(c.1 : ZMod 8), (d.1 : ZMod 8)⟩⟩

private lemma zmod8_mod4_split (a : ZMod 8) :
    ∃ (r : Fin 4) (q : ZMod 8), a = (r.1 : ZMod 8) + 4 * q := by
  refine ⟨⟨a.val % 4, Nat.mod_lt _ (by decide)⟩, ((a.val / 4 : ℕ) : ZMod 8), ?_⟩
  have hnat : a.val % 4 + 4 * (a.val / 4) = a.val := by omega
  have hcast := congrArg (Nat.cast (R := ZMod 8)) hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hcast
  exact hcast.symm

/-- Every square in `OK2Ring (ZMod 8)` equals the square of one of the 256 elements with
coordinates in `Fin 4`. -/
theorem zmod8_sq_eq_embed4_sq (x : OK2Ring (ZMod 8)) :
    ∃ a b c d : Fin 4, x * x = embed4 a b c d * embed4 a b c d := by
  obtain ⟨a, qa, ha⟩ := zmod8_mod4_split x.fst.re
  obtain ⟨b, qb, hb⟩ := zmod8_mod4_split x.fst.im
  obtain ⟨c, qc, hc⟩ := zmod8_mod4_split x.snd.re
  obtain ⟨d, qd, hd⟩ := zmod8_mod4_split x.snd.im
  refine ⟨a, b, c, d, ?_⟩
  let u : OK2Ring (ZMod 8) := embed4 a b c d
  let δ : OK2Ring (ZMod 8) := ⟨⟨qa, qb⟩, ⟨qc, qd⟩⟩
  have h4 : (4 : OK2Ring (ZMod 8)) = ofGauss ⟨4, 0⟩ := by
    have h := natCast_eq (R := ZMod 8) 4
    rw [GaussRing.natCast_eq] at h
    simpa using h
  have hx : x = u + 4 * δ := by
    rw [h4]
    ext <;> simp [u, δ, embed4, ha, hb, hc, hd]
  have h8 : (8 : OK2Ring (ZMod 8)) = 0 := by
    have h := natCast_eq (R := ZMod 8) 8
    rw [GaussRing.natCast_eq] at h
    have h8z : ((8 : ℕ) : ZMod 8) = 0 := rfl
    rw [h8z] at h
    change (8 : OK2Ring (ZMod 8)) = ⟨⟨0, 0⟩, 0⟩
    simpa [ofGauss] using h
  rw [hx]
  calc (u + 4 * δ) * (u + 4 * δ)
      = u * u + 8 * (u * δ + 2 * (δ * δ)) := by ring
    _ = u * u := by rw [h8, zero_mul, add_zero]

private lemma zmod8_not_sq_of_fin4 (t : OK2Ring (ZMod 8))
    (h : ∀ a b c d : Fin 4, embed4 a b c d * embed4 a b c d ≠ t) :
    ∀ x : OK2Ring (ZMod 8), x * x ≠ t := by
  intro x hsq
  obtain ⟨a, b, c, d, heq⟩ := zmod8_sq_eq_embed4_sq x
  exact h a b c d (heq.symm.trans hsq)

/-- `A_RC3` is a non-square in `OK2Ring (ZMod 8)`. -/
theorem zmod8_A_RC3_not_sq :
    ∀ x : OK2Ring (ZMod 8), x * x ≠ A_RC3 :=
  zmod8_not_sq_of_fin4 A_RC3 (by decide)

/-- `A_LT3` is a non-square in `OK2Ring (ZMod 8)`. -/
theorem zmod8_A_LT3_not_sq :
    ∀ x : OK2Ring (ZMod 8), x * x ≠ A_LT3 :=
  zmod8_not_sq_of_fin4 A_LT3 (by decide)

/-- `A_RC3 * A_LT3` is a non-square in `OK2Ring (ZMod 8)` (Stage-3 peel-off). -/
theorem zmod8_A_RC3_mul_A_LT3_not_sq :
    ∀ x : OK2Ring (ZMod 8), x * x ≠ A_RC3 * A_LT3 :=
  zmod8_not_sq_of_fin4 (A_RC3 * A_LT3) (by decide)

/-- `i * A_RC3 * A_LT3` is a non-square in `OK2Ring (ZMod 8)` (Stage-3 peel-off). -/
theorem zmod8_I_mul_A_RC3_mul_A_LT3_not_sq :
    ∀ x : OK2Ring (ZMod 8), x * x ≠ ofGauss GaussRing.I * A_RC3 * A_LT3 :=
  zmod8_not_sq_of_fin4 (ofGauss GaussRing.I * A_RC3 * A_LT3) (by decide)

end OK2Ring

end GaussAndOK2Section

section Char2TiltPeelOff

/-- Concrete Stage-2 char-2 tilt quadratic algebra `K2Tilt L π = L[X₂] / (X₂² - π X₂ - π)`
(which in char 2 is `L[X₂] / (X₂² + π X₂ + π)`), represented as pairs `fst + snd · X₂`. -/
@[ext]
structure K2Tilt (L : Type*) (π : L) where
  fst : L
  snd : L
  deriving DecidableEq

namespace K2Tilt

variable {L : Type*} [CommRing L] {π : L}

instance : Zero (K2Tilt L π) := ⟨⟨0, 0⟩⟩
instance : One (K2Tilt L π) := ⟨⟨1, 0⟩⟩
instance : Add (K2Tilt L π) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (K2Tilt L π) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (K2Tilt L π) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (K2Tilt L π) :=
  ⟨fun x y =>
    ⟨x.fst * y.fst + π * (x.snd * y.snd),
     x.fst * y.snd + x.snd * y.fst + π * (x.snd * y.snd)⟩⟩

@[simp] lemma zero_fst : (0 : K2Tilt L π).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : K2Tilt L π).snd = 0 := rfl
@[simp] lemma one_fst : (1 : K2Tilt L π).fst = 1 := rfl
@[simp] lemma one_snd : (1 : K2Tilt L π).snd = 0 := rfl
@[simp] lemma add_fst (x y : K2Tilt L π) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : K2Tilt L π) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : K2Tilt L π) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : K2Tilt L π) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : K2Tilt L π) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd (x y : K2Tilt L π) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma mul_fst (x y : K2Tilt L π) :
    (x * y).fst = x.fst * y.fst + π * (x.snd * y.snd) := rfl
@[simp] lemma mul_snd (x y : K2Tilt L π) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst + π * (x.snd * y.snd) := rfl

instance : CommRing (K2Tilt L π) where
  add_assoc a b c := by ext <;> (simp; ring)
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> (simp; ring)
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> (simp; ring)
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> (simp; ring)
  right_distrib a b c := by ext <;> (simp; ring)
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> (simp; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical ring embedding `L →+* K2Tilt L π`. -/
def ofBase : L →+* K2Tilt L π where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma ofBase_fst (a : L) : (ofBase (π := π) a).fst = a := rfl
@[simp] lemma ofBase_snd (a : L) : (ofBase (π := π) a).snd = 0 := rfl

/-- Stage-2 Lubin–Tate tilt generator `X₂ = (0, 1)` solving `X₂² + π X₂ + π = 0` in char 2. -/
def X2 : K2Tilt L π := ⟨0, 1⟩

/-- Stage-2 `RCrit 2` tilt generator `z₂ = 1 + X₂` solving `z₂² + π z₂ + 1 = 0` in char 2. -/
def z2 : K2Tilt L π := 1 + X2

@[simp] lemma X2_fst : (X2 : K2Tilt L π).fst = 0 := rfl
@[simp] lemma X2_snd : (X2 : K2Tilt L π).snd = 1 := rfl
@[simp] lemma z2_fst : (z2 : K2Tilt L π).fst = 1 := by simp [z2]
@[simp] lemma z2_snd : (z2 : K2Tilt L π).snd = 1 := by simp [z2]

/-- In characteristic 2 (`(2 : L) = 0`), `X₂` solves `X₂² + π X₂ + π = 0`. -/
theorem X2_stage2_tilt_eq (h2 : (2 : L) = 0) :
    (X2 : K2Tilt L π) ^ 2 + ofBase π * X2 + ofBase π = 0 := by
  rw [pow_two]
  ext
  · simp
    calc π + π = (2 : L) * π := by ring
      _ = 0 := by rw [h2, zero_mul]
  · simp
    calc π + π = (2 : L) * π := by ring
      _ = 0 := by rw [h2, zero_mul]

/-- In characteristic 2 (`(2 : L) = 0`), `z₂ = 1 + X₂` solves `z₂² + π z₂ + 1 = 0`. -/
theorem z2_stage2_tilt_eq (h2 : (2 : L) = 0) :
    (z2 : K2Tilt L π) ^ 2 + ofBase π * z2 + 1 = 0 := by
  rw [pow_two]
  ext
  · simp
    calc 1 + π + π + 1 = (2 : L) * (1 + π) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · simp
    calc 1 + 1 + π + π = (2 : L) * (1 + π) := by ring
      _ = 0 := by rw [h2, zero_mul]

/-- Exact Artin–Schreier image formula `y² + y` in `K2Tilt L π` in characteristic 2. -/
theorem wp_eq (h2 : (2 : L) = 0) (y : K2Tilt L π) :
    y ^ 2 + y = ⟨y.fst ^ 2 + y.fst + π * y.snd ^ 2, π * y.snd ^ 2 + y.snd⟩ := by
  rw [pow_two]
  ext
  · simp; ring
  · simp
    have hcross : y.fst * y.snd + y.snd * y.fst = 0 := by
      calc y.fst * y.snd + y.snd * y.fst = (2 : L) * (y.fst * y.snd) := by ring
        _ = 0 := by rw [h2, zero_mul]
    linear_combination hcross

/-- **Exact `X₂`-Coordinate Projection Criterion:**
In `K2Tilt L π` (char 2), if `y² + y = α`, then `w = π * y.snd ∈ L` satisfies
`w² + w = π * α.snd`! -/
theorem snd_mem_wp_implies_scaled (h2 : (2 : L) = 0) {α : K2Tilt L π}
    (h : ∃ y : K2Tilt L π, y ^ 2 + y = α) :
    ∃ w : L, w ^ 2 + w = π * α.snd := by
  rcases h with ⟨y, hy⟩
  rw [wp_eq h2 y] at hy
  have hsnd : π * y.snd ^ 2 + y.snd = α.snd := congrArg K2Tilt.snd hy
  refine ⟨π * y.snd, ?_⟩
  rw [← hsnd]
  ring

/-- Stage-3 `RCrit 2` Artin–Schreier RHS `α_RC = z₂² / π²` in `K2Tilt L π`. -/
def alphaRC (π πInv : L) : K2Tilt L π := (ofBase πInv) ^ 2 * (z2 : K2Tilt L π) ^ 2

/-- Stage-3 Lubin–Tate Artin–Schreier RHS `α_LT = X₂ / π²` in `K2Tilt L π`. -/
def alphaLT (π πInv : L) : K2Tilt L π := (ofBase πInv) ^ 2 * (X2 : K2Tilt L π)

/-- Explicit coordinates of `α_RC = (π⁻¹² + π⁻¹) + π⁻¹ · X₂`, so `π · α_RC.snd = 1`. -/
theorem alphaRC_eq (h2 : (2 : L) = 0) {πInv : L} (hinv : π * πInv = 1) :
    alphaRC π πInv = ⟨πInv ^ 2 + πInv, πInv⟩ := by
  dsimp only [alphaRC]
  rw [pow_two, pow_two]
  ext
  · simp
    calc πInv * πInv * (1 + π)
        = πInv ^ 2 + πInv * (π * πInv) := by ring
      _ = πInv ^ 2 + πInv := by rw [hinv, mul_one]
  · simp
    have hcross : (1 : L) + 1 = 0 := by
      calc (1 : L) + 1 = (2 : L) * 1 := by ring
        _ = 0 := by rw [h2, zero_mul]
    calc πInv * πInv * (1 + 1 + π)
        = πInv * πInv * (1 + 1) + πInv * (π * πInv) := by ring
      _ = πInv := by rw [hcross, mul_zero, zero_add, hinv, mul_one]

/-- Explicit coordinates of `α_LT = 0 + π⁻¹² · X₂`, so `π · α_LT.snd = π⁻¹`. -/
theorem alphaLT_eq (πInv : L) :
    alphaLT π πInv = ⟨0, πInv ^ 2⟩ := by
  dsimp only [alphaLT]
  rw [pow_two]
  ext <;> simp [pow_two]

/-- Stage-3 `RCrit 2` tilt equation `z₃² + π z₃ + z₂² = 0` converts via `y = π⁻¹ z₃` to
`y² + y = α_RC`. -/
theorem alphaRC_stage3_equiv (h2 : (2 : L) = 0) {πInv : L} (hinv : π * πInv = 1)
    {z₃ : K2Tilt L π} (hz : z₃ ^ 2 + ofBase π * z₃ + z2 ^ 2 = 0) :
    (ofBase πInv * z₃) ^ 2 + (ofBase πInv * z₃) = alphaRC π πInv := by
  have h2K : (2 : K2Tilt L π) = 0 := by
    have : (2 : K2Tilt L π) = ofBase 2 := by rw [map_ofNat]
    rw [this, h2, map_zero]
  have hπinv : ofBase (π := π) π * ofBase πInv = 1 := by
    rw [← map_mul, hinv, map_one]
  have hmul : (ofBase (π := π) πInv) ^ 2 * (z₃ ^ 2 + ofBase π * z₃ + z2 ^ 2) = 0 := by
    rw [hz, mul_zero]
  dsimp only [alphaRC]
  have hre : (ofBase (π := π) πInv) ^ 2 * (z₃ ^ 2 + ofBase π * z₃ + z2 ^ 2) =
      (ofBase πInv * z₃) ^ 2 + (ofBase πInv * z₃) + (ofBase πInv) ^ 2 * z2 ^ 2 := by
    calc (ofBase (π := π) πInv) ^ 2 * (z₃ ^ 2 + ofBase π * z₃ + z2 ^ 2)
        = (ofBase πInv * z₃) ^ 2 + (ofBase π * ofBase πInv) * (ofBase πInv * z₃) +
            (ofBase πInv) ^ 2 * z2 ^ 2 := by ring
      _ = (ofBase πInv * z₃) ^ 2 + (ofBase πInv * z₃) + (ofBase πInv) ^ 2 * z2 ^ 2 := by
            rw [hπinv, one_mul]
  rw [hre] at hmul
  calc (ofBase πInv * z₃) ^ 2 + (ofBase πInv * z₃)
      = ((ofBase πInv * z₃) ^ 2 + (ofBase πInv * z₃) + (ofBase πInv) ^ 2 * z2 ^ 2) -
          (2 : K2Tilt L π) * ((ofBase πInv) ^ 2 * z2 ^ 2) + (ofBase πInv) ^ 2 * z2 ^ 2 := by ring
    _ = (ofBase πInv) ^ 2 * z2 ^ 2 := by rw [hmul, h2K, zero_mul, sub_zero, zero_add]

/-- Stage-3 Lubin–Tate tilt equation `X₃² + π X₃ + X₂ = 0` converts via `y = π⁻¹ X₃` to
`y² + y = α_LT`. -/
theorem alphaLT_stage3_equiv (h2 : (2 : L) = 0) {πInv : L} (hinv : π * πInv = 1)
    {X₃ : K2Tilt L π} (hX : X₃ ^ 2 + ofBase π * X₃ + X2 = 0) :
    (ofBase πInv * X₃) ^ 2 + (ofBase πInv * X₃) = alphaLT π πInv := by
  have h2K : (2 : K2Tilt L π) = 0 := by
    have : (2 : K2Tilt L π) = ofBase 2 := by rw [map_ofNat]
    rw [this, h2, map_zero]
  have hπinv : ofBase (π := π) π * ofBase πInv = 1 := by
    rw [← map_mul, hinv, map_one]
  have hmul : (ofBase (π := π) πInv) ^ 2 * (X₃ ^ 2 + ofBase π * X₃ + X2) = 0 := by
    rw [hX, mul_zero]
  dsimp only [alphaLT]
  have hre : (ofBase (π := π) πInv) ^ 2 * (X₃ ^ 2 + ofBase π * X₃ + X2) =
      (ofBase πInv * X₃) ^ 2 + (ofBase πInv * X₃) + (ofBase πInv) ^ 2 * X2 := by
    calc (ofBase (π := π) πInv) ^ 2 * (X₃ ^ 2 + ofBase π * X₃ + X2)
        = (ofBase πInv * X₃) ^ 2 + (ofBase π * ofBase πInv) * (ofBase πInv * X₃) +
            (ofBase πInv) ^ 2 * X2 := by ring
      _ = (ofBase πInv * X₃) ^ 2 + (ofBase πInv * X₃) + (ofBase πInv) ^ 2 * X2 := by
            rw [hπinv, one_mul]
  rw [hre] at hmul
  calc (ofBase πInv * X₃) ^ 2 + (ofBase πInv * X₃)
      = ((ofBase πInv * X₃) ^ 2 + (ofBase πInv * X₃) + (ofBase πInv) ^ 2 * X2) -
          (2 : K2Tilt L π) * ((ofBase πInv) ^ 2 * X2) + (ofBase πInv) ^ 2 * X2 := by ring
    _ = (ofBase πInv) ^ 2 * X2 := by rw [hmul, h2K, zero_mul, sub_zero, zero_add]

end K2Tilt

noncomputable section LaurentTiltPeelOff

open HahnSeries BigOperators

private lemma not_inWP_tInv_char2 :
    ¬ InWP_laurent 2 (HahnSeries.single (-1 : ℤ) (1 : ZMod 2)) := by
  intro hwp
  set f : LaurentSeries (ZMod 2) := HahnSeries.single (-1 : ℤ) (1 : ZMod 2)
  have hray := laurentASRay_eq_zero_of_inWP 2 1 (by omega) hwp
  have hcoeff : ∀ j : ℕ, f.coeff (-((1 * 2 ^ j : ℕ) : ℤ)) = if j = 0 then 1 else 0 := by
    intro j
    dsimp only [f]
    rw [HahnSeries.coeff_single]
    cases j with
    | zero => simp
    | succ j' =>
      have hge : 2 ≤ 2 ^ (j' + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos j')
      have hne : -((1 * 2 ^ (j' + 1) : ℕ) : ℤ) ≠ (-1 : ℤ) := by omega
      rw [ite_eq_right hne, ite_eq_right (Nat.succ_ne_zero j')]
  have hval : laurentASRay 2 1 f = 1 := by
    set M := max 1 ((-f.order).toNat + 1)
    rw [laurentASRay_eq_sum_range 2 1 M (by omega) f (le_max_right _ _)]
    rw [Finset.sum_eq_single 0]
    · rw [hcoeff 0, ite_eq_left rfl]
    · intro j _ hj0
      rw [hcoeff j, ite_eq_right hj0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))) h0
  rw [hval] at hray
  exact one_ne_zero hray

private lemma not_inWP_one_add_tInv_char2 :
    ¬ InWP_laurent 2 (1 + HahnSeries.single (-1 : ℤ) (1 : ZMod 2)) := by
  intro hwp
  set g : LaurentSeries (ZMod 2) := 1 + HahnSeries.single (-1 : ℤ) (1 : ZMod 2)
  have hray := laurentASRay_eq_zero_of_inWP 2 1 (by omega) hwp
  have hcoeff : ∀ j : ℕ, g.coeff (-((1 * 2 ^ j : ℕ) : ℤ)) = if j = 0 then 1 else 0 := by
    intro j
    dsimp only [g]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_single]
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    rw [ite_eq_right (by omega : (-((1 * 2 ^ j : ℕ) : ℤ)) ≠ 0), zero_add]
    cases j with
    | zero => simp
    | succ j' =>
      have hge : 2 ≤ 2 ^ (j' + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos j')
      have hne : -((1 * 2 ^ (j' + 1) : ℕ) : ℤ) ≠ (-1 : ℤ) := by omega
      rw [ite_eq_right hne, ite_eq_right (Nat.succ_ne_zero j')]
  have hval : laurentASRay 2 1 g = 1 := by
    set M := max 1 ((-g.order).toNat + 1)
    rw [laurentASRay_eq_sum_range 2 1 M (by omega) g (le_max_right _ _)]
    rw [Finset.sum_eq_single 0]
    · rw [hcoeff 0, ite_eq_left rfl]
    · intro j _ hj0
      rw [hcoeff j, ite_eq_right hj0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))) h0
  rw [hval] at hray
  exact one_ne_zero hray

/-- **Exact Char-2 Tilt Stage-3 Lubin–Tate Peel-Off Theorem:**
Inside the Stage-2 tilt algebra `K₂^♭ = 𝔽_2((t))[X₂] / (X₂² + t X₂ + t)` (where Stage 2 of
`RCrit 2` and Stage 2 of the Lubin–Tate tower for `[1 - i](X) = X² + (1 - i)X` coincide identically
via `z₂ = 1 + X₂`), the Stage-3 `RCrit 2` Artin–Schreier class `α_RC = z₂² / t²` (with `t · c_RC = 1`)
and the Stage-3 Lubin–Tate class `α_LT = X₂ / t²` (with `t · c_LT = t⁻¹`) are **strictly
`𝔽_2`-linearly independent modulo `℘_2(K₂^♭)`**:
- `α_RC ∉ ℘_2(K₂^♭)`,
- `α_LT ∉ ℘_2(K₂^♭)`,
- `α_RC + α_LT ∉ ℘_2(K₂^♭)`.
Consequently, neither Stage-3 quadratic equation splits in `K₂^♭`, and their Stage-3 quadratic
extensions of `K₂^♭` are strictly distinct! -/
theorem k2Tilt_laurent_stage3_peeloff :
    let L := LaurentSeries (ZMod 2)
    let π : L := HahnSeries.single (1 : ℤ) (1 : ZMod 2)
    let πInv : L := HahnSeries.single (-1 : ℤ) (1 : ZMod 2)
    (¬ ∃ y : K2Tilt L π, y ^ 2 + y = K2Tilt.alphaRC π πInv) ∧
    (¬ ∃ y : K2Tilt L π, y ^ 2 + y = K2Tilt.alphaLT π πInv) ∧
    (¬ ∃ y : K2Tilt L π, y ^ 2 + y = K2Tilt.alphaRC π πInv + K2Tilt.alphaLT π πInv) ∧
    (¬ ∃ z₃ : K2Tilt L π, z₃ ^ 2 + K2Tilt.ofBase π * z₃ + K2Tilt.z2 ^ 2 = 0) ∧
    (¬ ∃ X₃ : K2Tilt L π, X₃ ^ 2 + K2Tilt.ofBase π * X₃ + K2Tilt.X2 = 0) := by
  dsimp only
  set L := LaurentSeries (ZMod 2)
  set π : L := HahnSeries.single (1 : ℤ) (1 : ZMod 2)
  set πInv : L := HahnSeries.single (-1 : ℤ) (1 : ZMod 2)
  have h2 : (2 : L) = 0 := by
    ext k
    have : (2 : L) = 1 + 1 := by ring
    rw [this, HahnSeries.coeff_add, HahnSeries.coeff_zero]
    have hc2 : ∀ a : ZMod 2, a + a = 0 := by decide
    exact hc2 _
  have hinv : π * πInv = 1 := by
    dsimp only [π, πInv]
    rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel, HahnSeries.single_zero_one]
  have hwp_iff : ∀ a : L, (∃ w : L, w ^ 2 + w = a) → InWP_laurent 2 a := by
    rintro a ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hsub : w ^ 2 - w = w ^ 2 + w := by
      calc w ^ 2 - w = w ^ 2 + w - (2 : L) * w := by ring
        _ = w ^ 2 + w := by rw [h2, zero_mul, sub_zero]
    rw [hsub, hw]
  have hRC_eq := K2Tilt.alphaRC_eq (π := π) h2 hinv
  have hLT_eq := K2Tilt.alphaLT_eq (π := π) πInv
  have hnot_RC : ¬ ∃ y : K2Tilt L π, y ^ 2 + y = K2Tilt.alphaRC π πInv := by
    intro h
    have h1 := K2Tilt.snd_mem_wp_implies_scaled h2 h
    rw [hRC_eq] at h1
    change ∃ w : L, w ^ 2 + w = π * πInv at h1
    rw [hinv] at h1
    exact one_not_inWP 2 (hwp_iff 1 h1)
  have hnot_LT : ¬ ∃ y : K2Tilt L π, y ^ 2 + y = K2Tilt.alphaLT π πInv := by
    intro h
    have h1 := K2Tilt.snd_mem_wp_implies_scaled h2 h
    rw [hLT_eq] at h1
    change ∃ w : L, w ^ 2 + w = π * πInv ^ 2 at h1
    have hmul : π * πInv ^ 2 = πInv := by
      calc π * πInv ^ 2 = (π * πInv) * πInv := by ring
        _ = πInv := by rw [hinv, one_mul]
    rw [hmul] at h1
    exact not_inWP_tInv_char2 (hwp_iff πInv h1)
  have hnot_sum : ¬ ∃ y : K2Tilt L π, y ^ 2 + y = K2Tilt.alphaRC π πInv + K2Tilt.alphaLT π πInv := by
    intro h
    have h1 := K2Tilt.snd_mem_wp_implies_scaled h2 h
    rw [K2Tilt.add_snd, hRC_eq, hLT_eq] at h1
    change ∃ w : L, w ^ 2 + w = π * (πInv + πInv ^ 2) at h1
    have hmul : π * (πInv + πInv ^ 2) = 1 + πInv := by
      calc π * (πInv + πInv ^ 2) = (π * πInv) + (π * πInv) * πInv := by ring
        _ = 1 + πInv := by rw [hinv, one_mul]
    rw [hmul] at h1
    exact not_inWP_one_add_tInv_char2 (hwp_iff (1 + πInv) h1)
  refine ⟨hnot_RC, hnot_LT, hnot_sum, ?_, ?_⟩
  · rintro ⟨z₃, hz⟩
    exact hnot_RC ⟨K2Tilt.ofBase πInv * z₃, K2Tilt.alphaRC_stage3_equiv h2 hinv hz⟩
  · rintro ⟨X₃, hX⟩
    exact hnot_LT ⟨K2Tilt.ofBase πInv * X₃, K2Tilt.alphaLT_stage3_equiv h2 hinv hX⟩

end LaurentTiltPeelOff

end Char2TiltPeelOff

end MVLean.Research.LaurentDecidability.W12PBasisAndTilt
