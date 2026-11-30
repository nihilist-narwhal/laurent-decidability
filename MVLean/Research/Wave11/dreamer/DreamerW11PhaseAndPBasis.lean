/-
Copyright (c) 2026 Lean-rs / MVLean Wave 11 Weird Ideas Lab (`dreamer-bee-w9` / `dreamer-lean`).
All rights reserved.

Standalone Lean 4.36.0 formalization of two Wave 11 discoveries (`exp08`–`exp10`):

1. **Section 1 — All-Prime Simultaneous `p`-Basis + Artin–Schreier `mod p^2` Presburger Theorem
   over `𝔽_p((t))` (`LaurentSeries (ZMod p)`):**
   - Exact `p`-basis coordinate projection `pBasisCoord p i` and exact decomposition
     `laurent_pBasis_decomp`:
       `x = ∑ i ∈ Finset.range p, HahnSeries.single (i : ℤ) 1 * (pBasisCoord p i x) ^ p`.
   - Prime-to-`p` Laurent Artin–Schreier ray functional `laurentASRay p m`, invariance
     `laurentASRay_wp_eq_zero`, and positive-order Hensel solubility `inWP_of_order_pos`.
   - **Main Theorem 1A (`pBasis_div_not_inWP_of_not_dvd` / `pBasis_div_not_inWP_of_mod_sq_ne`):**
     For every prime `p`, every `n = p * k + r` (`1 ≤ r < p`) with `¬ p ∣ ((p - 1) * k + r)`
     (equivalently `n % p ^ 2 ≠ ((p + 1) * r) % p ^ 2`), and every `x : LaurentSeries (ZMod p)`
     of exact order `n`, `¬ InWP_laurent p (pBasisCoord p r x / x)`.
   - **Main Theorem 1B (`pBasis_div_inWP_constructive`):**
     Conversely, whenever `p ∣ n` or (`n = p * k + r`, `1 ≤ r < p`, `p ∣ ((p - 1) * k + r)`),
     there exists an explicit polynomial `P : Polynomial (ZMod p)` (hence inside `𝔽_p[t]`)
     of exact order `n` such that `InWP_laurent p (pBasisCoord p i (polyToLaurent p P) / polyToLaurent p P)`
     holds simultaneously for ALL `i ∈ Finset.Ico 1 p`.
   - **Headline Biconditional (`pBasis_div_inWP_iff_mod_sq`):**
     Exact `mod p^2` Presburger characterization of simultaneous `p`-basis Artin–Schreier
     solvability over `𝔽_p((t))` (and exact equivalence with polynomial witnesses in `𝔽_p[t]`).

2. **Section 2 — Exponential-Conductor Direct-Limit Freezing Theorem (`R_diag ≃+* R1Quot p`)
   & `R_c` Higher-Conductor `W_2` Carry Max-Pole Scaling:**
   - **Abstract Direct-Limit Stabilization Isomorphism (`directLimit_iso_of_eventually_fixed`):**
     For any commutative ring `R` and sequence of ring endomorphisms `φ : ℕ → R →+* R`
     whose forward orbits freeze at finite stages and which eventually fix every element of `R`,
     constructs the explicit ring isomorphism `SeqDirectLimit R φ ≃+* R`.
   - **Exact All-Prime Conductor Freezing Bound (`exp_conductor_freezes_layer`):**
     For every prime `p`, every `N : ℕ`, and every `k ≥ N`,
     `1 / (p : ℚ) ^ N + ((p ^ (k + 1) - 1 : ℕ) : ℚ) / (p : ℚ) ^ (N + 1) > 1`.
   - **Exact `R_c` Higher-Conductor `W_2` Carry Max-Pole Scaling (`Rc_witt2_max_pole_formula` &
     `Rc_witt2_carry_never_splits_with_twists`):**
     Scaling `X ↦ X ^ c` multiplies every `asRay` index by `c`: for `w0_c := (w0Poly p K).comp (X ^ c)`,
     `asRay p (c * ((p - 1) * p ^ K + 1)) (witt2CarryPoly p w0_c) = (-1 : ZMod p) ^ (K - 1) ≠ 0`,
     and for every prime-to-`p` conductor `c`, the `R_c` length-2 Witt carry never splits in `(ZMod p)[X]`,
     even modulo arbitrary prime-to-`p` stage-0 twists.
-/

import MVLean.Research.LaurentDecidability.MovingMultiplierAS

noncomputable section

namespace MVLean.Research.Wave11.Dreamer.PhaseAndPBasis

open HahnSeries PowerSeries Polynomial BigOperators
open MVLean.Research.LaurentDecidability.MovingAS

/-! ## Section 1: All-Prime Simultaneous `p`-Basis + Artin–Schreier `mod p^2` Presburger Theorem -/

section PBasisCore

private lemma laurent_coeff_finset_sum {p : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → LaurentSeries (ZMod p)) (n : ℤ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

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

theorem inWP_wp (p : ℕ) (z : LaurentSeries (ZMod p)) :
    InWP_laurent p (z ^ p - z) :=
  ⟨z, rfl⟩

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

end LaurentAS

section PBasisPresburger

/-- `HasExactOrder x n` means `x` has exact `t`-adic order `n : ℕ`. -/
def HasExactOrder {p : ℕ} (x : LaurentSeries (ZMod p)) (n : ℕ) : Prop :=
  x.coeff (n : ℤ) ≠ 0 ∧ ∀ m : ℤ, m < (n : ℤ) → x.coeff m = 0

lemma hasExactOrder_ne_zero {p n : ℕ} {x : LaurentSeries (ZMod p)} (hx : HasExactOrder x n) :
    x ≠ 0 := by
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

/-- Corollary of Theorem 1A in `mod p^2` Presburger form. -/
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

private lemma poly_coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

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
`v ≡ (1 - t^D) * v^p (mod t^{M+1})`. -/
private def vCoeff (p D : ℕ) [Fact p.Prime] (hD : 1 ≤ D) : ℕ → ZMod p
  | 0 => 1
  | d + 1 =>
    (if p ∣ (d + 1) then vCoeff p D hD ((d + 1) / p) else 0) -
    (if D ≤ d + 1 ∧ p ∣ (d + 1 - D) then vCoeff p D hD ((d + 1 - D) / p) else 0)
termination_by d => d
decreasing_by
  · exact Nat.div_lt_self (Nat.succ_pos d) (Fact.out : p.Prime).one_lt
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ p) (by omega)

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
    have hD : 1 ≤ D := by omega
    set vPoly : Polynomial (ZMod p) :=
      ∑ d ∈ Finset.range (M + 1), Polynomial.monomial d (vCoeff p D hD d)
    have hvPoly_coeff : ∀ d : ℕ, d ≤ M → vPoly.coeff d = vCoeff p D hD d := by
      intro d hd
      change (∑ j ∈ Finset.range (M + 1), Polynomial.monomial j (vCoeff p D hD j)).coeff d =
        vCoeff p D hD d
      rw [poly_coeff_finset_sum, Finset.sum_eq_single d]
      · simp
      · intro j _ hne
        rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    set v : LaurentSeries (ZMod p) := polyToLaurent p vPoly
    have hv_coeff_le : ∀ d : ℕ, d ≤ M → v.coeff (d : ℤ) = vCoeff p D hD d := by
      intro d hd
      rw [coeff_polyToLaurent_nat, hvPoly_coeff d hd]
    have hv_coeff0 : v.coeff 0 = 1 := by
      have h := hv_coeff_le 0 (Nat.zero_le M)
      simpa [vCoeff] using h
    have hv_O : v ∈ O_sub p :=
      (mem_O_sub_iff_coeff_neg_zero v).mpr (fun m hm => coeff_polyToLaurent_neg p vPoly hm)
    have hv_unit : v ∈ O_units p := by
      change v.orderTop = wt 0
      refine le_antisymm ?_ hv_O
      exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hv_coeff0]; exact one_ne_zero)
    have hvp_unit : v ^ p ∈ O_units p := pow_mem_O_units hv_unit p
    have hvp_ne : v ^ p ≠ 0 := O_units_ne_zero hvp_unit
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
      set g : LaurentSeries (ZMod p) := 1 - HahnSeries.single (D : ℤ) (1 : ZMod p)
      have hres_zero : ∀ m : ℤ, m ≤ (M : ℤ) → (v - g * v ^ p).coeff m = 0 := by
        intro m hm
        have hsub : (v - g * v ^ p).coeff m =
            v.coeff m - ((v ^ p).coeff m - (v ^ p).coeff (m - (D : ℤ))) := by
          have hgmul : g * v ^ p = v ^ p - HahnSeries.single (D : ℤ) (1 : ZMod p) * v ^ p := by
            dsimp only [g]; ring
          rw [hgmul, HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
            one_mul]
        rw [hsub]
        by_cases hmneg : m < 0
        · have h1 : v.coeff m = 0 := (mem_O_sub_iff_coeff_neg_zero v).mp hv_O m hmneg
          have h2 : (v ^ p).coeff m = 0 :=
            (mem_O_sub_iff_coeff_neg_zero (v ^ p)).mp (O_units_subset_O_sub hvp_unit) m hmneg
          have h3 : (v ^ p).coeff (m - (D : ℤ)) = 0 :=
            (mem_O_sub_iff_coeff_neg_zero (v ^ p)).mp (O_units_subset_O_sub hvp_unit)
              (m - (D : ℤ)) (by omega)
          rw [h1, h2, h3]; ring
        · lift m to ℕ using (by omega : 0 ≤ m) with d
          have hdM : d ≤ M := by omega
          cases d with
          | zero =>
            rw [Nat.cast_zero, hv_coeff0, coeff_pow_p]
            have hd0 : (p : ℤ) ∣ (0 : ℤ) := dvd_zero _
            rw [ite_eq_left hd0, Int.zero_ediv, hv_coeff0]
            have hnegD : (v ^ p).coeff (0 - (D : ℤ)) = 0 :=
              (mem_O_sub_iff_coeff_neg_zero (v ^ p)).mp (O_units_subset_O_sub hvp_unit)
                (0 - (D : ℤ)) (by omega)
            rw [hnegD]; ring
          | succ d' =>
            rw [hv_coeff_le (d' + 1) hdM]
            have hrec : vCoeff p D hD (d' + 1) =
                (if p ∣ (d' + 1) then vCoeff p D hD ((d' + 1) / p) else 0) -
                (if D ≤ d' + 1 ∧ p ∣ (d' + 1 - D) then vCoeff p D hD ((d' + 1 - D) / p) else 0) := by
              conv_lhs => rw [vCoeff.eq_def]
            rw [hrec]
            have hterm1 : (v ^ p).coeff ((d' + 1 : ℕ) : ℤ) =
                if p ∣ (d' + 1) then vCoeff p D hD ((d' + 1) / p) else 0 := by
              rw [coeff_pow_p]
              by_cases hpd : p ∣ (d' + 1)
              · have hpdZ : (p : ℤ) ∣ ((d' + 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hpd
                rw [ite_eq_left hpdZ, ite_eq_left hpd]
                have hdiv : ((d' + 1 : ℕ) : ℤ) / (p : ℤ) = (((d' + 1) / p : ℕ) : ℤ) := by
                  rcases hpd with ⟨q, hq⟩
                  have hqZ : ((d' + 1 : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
                  rw [hqZ, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.out.ne_zero),
                    hq, Nat.mul_div_cancel_left q hp.out.pos]
                rw [hdiv, hv_coeff_le ((d' + 1) / p) (le_trans (Nat.div_le_self _ p) hdM)]
              · have hpdZ : ¬ ((p : ℤ) ∣ ((d' + 1 : ℕ) : ℤ)) := fun h => hpd (Int.ofNat_dvd.mp h)
                rw [ite_eq_right hpdZ, ite_eq_right hpd]
            have hterm2 : (v ^ p).coeff (((d' + 1 : ℕ) : ℤ) - (D : ℤ)) =
                if D ≤ d' + 1 ∧ p ∣ (d' + 1 - D) then vCoeff p D hD ((d' + 1 - D) / p) else 0 := by
              by_cases hDd : D ≤ d' + 1
              · have hcast : (((d' + 1 : ℕ) : ℤ) - (D : ℤ)) = ((d' + 1 - D : ℕ) : ℤ) := by omega
                rw [hcast, coeff_pow_p]
                by_cases hpd : p ∣ (d' + 1 - D)
                · have hpdZ : (p : ℤ) ∣ ((d' + 1 - D : ℕ) : ℤ) := Int.ofNat_dvd.mpr hpd
                  rw [ite_eq_left hpdZ, ite_eq_left ⟨hDd, hpd⟩]
                  have hdiv : ((d' + 1 - D : ℕ) : ℤ) / (p : ℤ) =
                      (((d' + 1 - D) / p : ℕ) : ℤ) := by
                    rcases hpd with ⟨q, hq⟩
                    have hqZ : ((d' + 1 - D : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
                    rw [hqZ, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.out.ne_zero),
                      hq, Nat.mul_div_cancel_left q hp.out.pos]
                  rw [hdiv, hv_coeff_le ((d' + 1 - D) / p)
                    (le_trans (Nat.div_le_self _ p) (by omega))]
                · have hpdZ : ¬ ((p : ℤ) ∣ ((d' + 1 - D : ℕ) : ℤ)) :=
                    fun h => hpd (Int.ofNat_dvd.mp h)
                  rw [ite_eq_right hpdZ, ite_eq_right (fun h => hpd h.2)]
              · rw [ite_eq_right (fun h => hDd h.1)]
                exact (mem_O_sub_iff_coeff_neg_zero (v ^ p)).mp (O_units_subset_O_sub hvp_unit)
                  (((d' + 1 : ℕ) : ℤ) - (D : ℤ)) (by omega)
            rw [hterm1, hterm2, sub_self]
      have hres_m : v - g * v ^ p ∈ m_ideal p (M + 1) :=
        (mem_m_ideal_iff_coeff_lt_zero (M + 1) _).mpr (fun m hm => hres_zero m (by omega))
      set z₀ : LaurentSeries (ZMod p) := HahnSeries.single (-((M / p : ℕ) : ℤ)) (1 : ZMod p)
      have hz₀_wp : z₀ ^ p - z₀ = HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * g := by
        dsimp only [z₀, g]
        rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_sub, mul_one,
          HahnSeries.single_mul_single, one_mul]
        have he1 : (p : ℤ) * (-((M / p : ℕ) : ℤ)) = -(M : ℤ) := by
          have : (p : ℤ) * ((M / p : ℕ) : ℤ) = (M : ℤ) := by exact_mod_cast hM_eq_mul
          linarith
        have he2 : -(M : ℤ) + (D : ℤ) = -((M / p : ℕ) : ℤ) := by omega
        rw [he1, he2]
      have hM_int : (k : ℤ) - ((p : ℤ) * (k : ℤ) + (r : ℤ)) = -(M : ℤ) := by
        have hpk : (p - 1) * k + k = p * k := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.succ_mul]
        have hkn : k + M = p * k + r := by omega
        omega
      have hquot_split :
          (HahnSeries.single (k : ℤ) (1 : ZMod p) * v) /
            (HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p) * v ^ p) =
          (z₀ ^ p - z₀) +
            HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * (v - g * v ^ p) * (v ^ p)⁻¹ := by
        rw [hz₀_wp]
        have hsing_ne : HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p) ≠ 0 := by
          simp
        have hden_ne :
            HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p) * v ^ p ≠ 0 :=
          mul_ne_zero hsing_ne hvp_ne
        rw [div_eq_iff hden_ne]
        have hsmul :
            HahnSeries.single (-(M : ℤ)) (1 : ZMod p) *
              HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p) =
            HahnSeries.single (k : ℤ) (1 : ZMod p) := by
          have hexp : -(M : ℤ) + ((p : ℤ) * (k : ℤ) + (r : ℤ)) = (k : ℤ) := by linarith [hM_int]
          rw [HahnSeries.single_mul_single, one_mul, hexp]
        calc HahnSeries.single (k : ℤ) (1 : ZMod p) * v
            = HahnSeries.single (k : ℤ) (1 : ZMod p) * (g * v ^ p + (v - g * v ^ p)) := by ring
          _ = (HahnSeries.single (-(M : ℤ)) (1 : ZMod p) *
                HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p)) *
                (g * v ^ p + (v - g * v ^ p)) := by rw [hsmul]
          _ = HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * g *
                (HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p) * v ^ p) +
              HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * (v - g * v ^ p) *
                HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p) *
                ((v ^ p)⁻¹ * v ^ p) := by
              rw [inv_mul_cancel₀ hvp_ne, mul_one]; ring
          _ = (HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * g +
                HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * (v - g * v ^ p) * (v ^ p)⁻¹) *
              (HahnSeries.single ((p : ℤ) * (k : ℤ) + (r : ℤ)) (1 : ZMod p) * v ^ p) := by ring
      rw [hquot_split]
      refine inWP_add (inWP_wp p z₀) ?_
      apply inWP_of_order_pos
      intro m hm
      have hord_err :
          wt (1 : ℤ) ≤
            (HahnSeries.single (-(M : ℤ)) (1 : ZMod p) * (v - g * v ^ p) * (v ^ p)⁻¹).orderTop := by
        have h1 : wt (-(M : ℤ)) ≤ (HahnSeries.single (-(M : ℤ)) (1 : ZMod p)).orderTop := by
          rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)]
        have h2 : wt ((M : ℤ) + 1) ≤ (v - g * v ^ p).orderTop := by
          change wt (((M + 1 : ℕ) : ℤ)) ≤ (v - g * v ^ p).orderTop at hres_m
          push_cast at hres_m
          exact hres_m
        have h3 : wt (0 : ℤ) ≤ ((v ^ p)⁻¹).orderTop :=
          O_units_subset_O_sub (inv_mem_O_units hvp_unit)
        have h12 := wt_le_orderTop_mul h1 h2
        have h123 := wt_le_orderTop_mul h12 h3
        have heq : -(M : ℤ) + ((M : ℤ) + 1) + 0 = 1 := by ring
        rwa [heq] at h123
      exact LaurentDecidability.MovingAS.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (wt_lt_wt.mpr (by omega)) hord_err)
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

/-- Corollary: simultaneous `p`-basis Artin–Schreier solvability over `𝔽_p((t))` at order `n`
is equivalent to solvability by an explicit polynomial in `𝔽_p[t]`. -/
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

/-! ## Section 2: Exponential-Conductor Direct-Limit Freezing & `R_c` Carry Scaling -/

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
  | zero =>
    rw [add_zero, transTo_self]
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

/-- Setoid on `ℕ × R` for the sequential direct limit along `φ`. -/
def seqSetoid {R : Type*} [CommRing R] (φ : ℕ → R →+* R) : Setoid (ℕ × R) where
  r := SeqRel φ
  iseqv := seqRel_equivalence φ

/-- Explicit sequential direct limit `Colim(R, φ)` of a sequence of ring endomorphisms
`φ : ℕ → R →+* R`. -/
def SeqDirectLimit (R : Type*) [CommRing R] (φ : ℕ → R →+* R) : Type _ :=
  Quotient (seqSetoid φ)

/-- Stage representative constructor `(m, x) ↦ ⟦(m, x)⟧`. -/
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

/-- Canonical stage-`m` ring homomorphism `R →+* SeqDirectLimit R φ`. -/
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

/-- The stabilization limit homomorphism `φ_∞ : SeqDirectLimit R φ →+* R` when every forward
orbit freezes at a finite stage. -/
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

/-- **Abstract Direct-Limit Stabilization Isomorphism (`Colim(R, φ) ≃+* R`):**
If every forward orbit of `φ : ℕ → R →+* R` freezes at a finite stage AND every `y : R`
is fixed by `φ k` for all sufficiently large `k`, then `φ_∞ : SeqDirectLimit R φ ≃+* R`
is a ring isomorphism! -/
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

/-- **Exact All-Prime Conductor Freezing Bound:**
For any prime `p`, conductor `c_k = p^(k+1) - 1`, and layer `1 / p^N`,
for every `k ≥ N` we have `1 / p^N + c_k / p^(N+1) > 1`. -/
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
    rw [pow_succ (p : ℚ) N]
    field_simp
    ring
  rw [hsum, gt_iff_lt, one_lt_div hpow_pos]
  linarith

/-- Generalized freezing bound: every multiple `a / p^N + e * c_k / p^(N+1)` (`a ≥ 1`, `e ≥ 1`)
strictly exceeds `1` for all `k ≥ N`. -/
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

/-- Polynomial Artin–Schreier ray functional `asRay p N f = ∑_{j=0}^{deg f} f.coeff (N * p^j)`. -/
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

theorem asRay_add {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    (f g : Polynomial (ZMod p)) :
    asRay p N (f + g) = asRay p N f + asRay p N g := by
  set M := max f.natDegree g.natDegree + 1
  have hfg : (f + g).natDegree + 1 ≤ M := by
    have := Polynomial.natDegree_add_le f g
    omega
  rw [asRay_eq_sum_range M hN (f + g) hfg,
      asRay_eq_sum_range M hN f (by omega),
      asRay_eq_sum_range M hN g (by omega),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact Polynomial.coeff_add f g _

theorem asRay_C_mul {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    (c : ZMod p) (f : Polynomial (ZMod p)) :
    asRay p N (Polynomial.C c * f) = c * asRay p N f := by
  set M := f.natDegree + 1
  have hcf : (Polynomial.C c * f).natDegree + 1 ≤ M := by
    have := Polynomial.natDegree_C_mul_le c f
    omega
  rw [asRay_eq_sum_range M hN (Polynomial.C c * f) hcf,
      asRay_eq_sum_range M hN f le_rfl,
      Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact Polynomial.coeff_C_mul f

theorem asRay_zero {p N : ℕ} : asRay p N (0 : Polynomial (ZMod p)) = 0 := by
  simp [asRay]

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
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    exact hN (dvd_zero p)
  set M := max (g ^ p).natDegree g.natDegree + 1
  have hsub_deg : (g ^ p - g).natDegree + 1 ≤ M + 1 := by
    have h1 := Polynomial.natDegree_sub_le (g ^ p) g
    omega
  rw [asRay_eq_sum_range (M + 1) hNpos (g ^ p - g) hsub_deg]
  have hsplit :
      (∑ j ∈ Finset.range (M + 1), (g ^ p - g).coeff (N * p ^ j))
      = (∑ j ∈ Finset.range (M + 1), (g ^ p).coeff (N * p ^ j))
        - (∑ j ∈ Finset.range (M + 1), g.coeff (N * p ^ j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact Polynomial.coeff_sub (g ^ p) g _
  rw [hsplit]
  have hpow_sum :
      (∑ j ∈ Finset.range (M + 1), (g ^ p).coeff (N * p ^ j))
      = ∑ j ∈ Finset.range M, g.coeff (N * p ^ j) := by
    rw [Finset.sum_range_succ']
    have h0 : (g ^ p).coeff (N * p ^ 0) = 0 := by
      rw [pow_zero, mul_one, polynomial_coeff_pow_p]
      simp [hN]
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
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left p (Nat.one_le_pow j p hp.out.pos)
    have h2 : N * p ≤ N * p ^ (j + 1) := Nat.mul_le_mul_left N h1
    omega
  rw [hrest, zero_add]

/-- Exact coefficient formula for substituting `X ↦ X ^ c` (`1 ≤ c`) in any polynomial. -/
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

/-- **Exact `asRay` Scaling Law under `X ↦ X ^ c`:**
For every `N ≥ 1`, `c ≥ 1`, and `f : Polynomial (ZMod p)`,
`asRay p (c * N) (f.comp (X ^ c)) = asRay p N f`. -/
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

/-- Stage-`K` polynomial representation of `t_0^{-1}` in `L_K = 𝔽_p((t_K))^{perf}` (`X = t_K^{-1/p^K}`). -/
def t0InvPoly (p K : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range (K + 1),
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose K r : ZMod p)) * Polynomial.X ^ (p ^ (K - r))

/-- Stage-`K` Artin–Schreier root `w_0` of `w_0^p - w_0 = t_0^{-1}` in `(ZMod p)[X]` (`K ≥ 1`). -/
def w0Poly (p K : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range K,
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose (K - 1) r : ZMod p)) *
      Polynomial.X ^ (p ^ (K - 1 - r))

/-- Length-2 Witt (`W_2 / C_{p^2}`) carry `S_1(w^p, -w)` in characteristic `p`. -/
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
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

private lemma w0Poly_eq_t0InvPoly_pred (p K : ℕ) (hK : 1 ≤ K) :
    w0Poly p K = t0InvPoly p (K - 1) := by
  cases K with
  | zero => omega
  | succ K' =>
    unfold w0Poly t0InvPoly
    simp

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
      have hpos : 1 ≤ M - r := by omega
      have h1 : p ^ 1 ≤ p ^ (M - r) := Nat.pow_le_pow_right hp.out.pos hpos
      rw [pow_one] at h1
      have hp2 := hp.out.two_le
      omega
    have hneq : 1 ≠ p ^ (M - r) := by omega
    simp [hneq]
  · intro h; exact absurd hmem h

private lemma witt_exp_le_top (p j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) :
    p * (p - j) + j ≤ p * (p - 1) + 1 := by
  have h1 : p * (p - j) + p * j = p * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjp.le]
  have h2 : p * (p - 1) + p * 1 = p * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h3 : (p - 1) * 1 ≤ (p - 1) * j := Nat.mul_le_mul_left (p - 1) hj1
  have h4 : (p - 1) * j + j = p * j := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega : 0 < p))]
  omega

private lemma witt_exp_le_non_top (p j : ℕ) (hj2 : 2 ≤ j) (hjp : j < p) :
    p * (p - j) + j ≤ p * (p - 1) := by
  have h1 : p * (p - j) + p * j = p * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjp.le]
  have h2 : p * (p - 1) + p = p * p := by
    have : p * (p - 1) + p * 1 = p * p := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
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
    rw [hch]
    rw [mul_comm _ (↑m : Polynomial (ZMod p)), ← mul_assoc]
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
        rw [pow_one] at h1
        have := hp.out.two_le
        omega
      have hlt : N < p ^ M * m := by
        have h1 : (m - 1) * p ^ M + p ^ M = m * p ^ M := by
          cases m with
          | zero => omega
          | succ m' => simp; ring
        have h2 : p ^ M * m = m * p ^ M := mul_comm _ _
        omega
      have hneN : N ≠ p ^ M * m := by omega
      simp [hneN]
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
        cases M with
        | zero => omega
        | succ M' => simp [pow_succ, mul_comm]
      have hcomp : s * p ^ M + (m - s) * p ^ (M - 1) ≤ (m - 1) * p ^ M := by
        have hstep1 : m - s ≤ (m - 1 - s) * p := by
          have hp2 := hp.out.two_le
          have : (m - 1 - s) * 2 ≤ (m - 1 - s) * p := Nat.mul_le_mul_left _ hp2
          omega
        have hstep2 : (m - s) * p ^ (M - 1) ≤ (m - 1 - s) * p ^ M := by
          rw [hpM_eq, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hstep1
        have hstep3 : s * p ^ M + (m - 1 - s) * p ^ M = (m - 1) * p ^ M := by
          rw [← add_mul]
          congr 1
          omega
        omega
      omega
  · intro h; exact absurd hmem h

private lemma natDegree_witt2CarryPoly_le (p K : ℕ) [Fact p.Prime] (hK : 1 ≤ K) :
    (witt2CarryPoly p (w0Poly p K)).natDegree ≤ (p * (p - 1) + 1) * p ^ (K - 1) := by
  have hw0_deg : (w0Poly p K).natDegree ≤ p ^ (K - 1) := by
    rw [w0Poly_eq_t0InvPoly_pred p K hK]
    exact natDegree_t0InvPoly_le p (K - 1)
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
    rw [w0Poly_eq_t0InvPoly_pred p K hK]
    exact natDegree_t0InvPoly_le p (K - 1)
  have hcarry_deg := natDegree_witt2CarryPoly_le p K hK
  have hpK_eq : p ^ K = p * p ^ (K - 1) := by
    cases K with
    | zero => omega
    | succ K' => simp [pow_succ, mul_comm]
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
      change ((p - 1) * p ^ K + 1) * p = _
      rw [hpK_eq]; ring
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
      have hw0_1 : w0Poly p 1 = Polynomial.X := by
        unfold w0Poly
        simp
      rw [hw0_1, Polynomial.coeff_X_pow]
      have hN1 : N = p * (p - 1) + 1 := by
        change (p - 1) * p ^ 1 + 1 = p * (p - 1) + 1
        ring
      simp [hN1]
    · have hM : 1 ≤ K - 1 := by omega
      have hm : 1 ≤ p * (p - 1) + 1 := by omega
      rw [w0Poly_eq_t0InvPoly_pred p K hK]
      have hN_rewrite : N = (p * (p - 1) + 1 - 1) * p ^ (K - 1) + 1 := by
        change (p - 1) * p ^ K + 1 = (p * (p - 1)) * p ^ (K - 1) + 1
        rw [hpK_eq]; ring
      rw [hN_rewrite, coeff_t0InvPoly_pow_topRay p (K - 1) (p * (p - 1) + 1) hM hm]
      have hcast : ((p * (p - 1) + 1 : ℕ) : ZMod p) = 1 := by
        push_cast
        simp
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
    have h2 : (p * (p - 1)) * p ^ (K - 1) = (p - 1) * p ^ K := by
      rw [hpK_eq]; ring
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
          have : m = 2 := by omega
          subst this; exact hndvd (dvd_refl 2)
        omega
      · have hp3 : 3 ≤ p := by
          have := hp.out.two_le; omega
        have h1 : (m - 1) * 3 ≤ (m - 1) * p := Nat.mul_le_mul_left (m - 1) hp3
        omega
    have hmul : m * p ^ K ≤ (m - 1) * p ^ K * p := by
      calc m * p ^ K ≤ ((m - 1) * p) * p ^ K := Nat.mul_le_mul_right _ hcoeff_lt
        _ = (m - 1) * p ^ K * p := by ring
    have hppos : 0 < p := hp.out.pos
    have hNp : N * p = (m - 1) * p ^ K * p + p := by
      change ((m - 1) * p ^ K + 1) * p = _; ring
    omega
  rw [asRay_eq_coeff_of_natDegree_lt_mul hNpos _ hdeg_lt_Np]
  exact coeff_t0InvPoly_pow_topRay p K m hK (by omega)

/-- **Exact `R_c` Higher-Conductor `W_2` Carry Max-Pole Formula:**
For EVERY prime `p`, EVERY stage `K ≥ 1`, and EVERY conductor `c ≥ 1`,
letting `w0_c := (w0Poly p K).comp (X ^ c)`:
  `asRay p (c * ((p - 1) * p ^ K + 1)) (witt2CarryPoly p w0_c) = (-1 : ZMod p) ^ (K - 1)`. -/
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

/-- **All-Prime `R_c` Length-2 Witt Non-Splitting Theorem (with arbitrary prime-to-`p` twists):**
For EVERY prime `p`, EVERY stage `K ≥ 1`, EVERY prime-to-`p` conductor `c`,
EVERY finite set `S` of prime-to-`p` pole orders, EVERY `a : ℕ → ZMod p`,
EVERY `g : (ZMod p)[X]`, and EVERY `d : ZMod p`:
  `∑ m ∈ S, C (a m) * ((t0InvPoly p K).comp (X ^ c)) ^ m + witt2CarryPoly p ((w0Poly p K).comp (X ^ c)) ≠ g ^ p - g + C d`. -/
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
    by_contra h
    have h0 : c = 0 := by omega
    subst h0
    exact hc_ndvd (dvd_zero p)
  have hneg1_ne : ∀ n : ℕ, ((-1 : ZMod p) ^ n) ≠ 0 := fun n =>
    pow_ne_zero n (fun h => one_ne_zero (neg_eq_zero.mp h))
  have hp2 : 2 ≤ p := hp.out.two_le
  have hRHS_zero : ∀ N : ℕ, ¬ p ∣ N → asRay p N (g ^ p - g + Polynomial.C d) = 0 := by
    intro N hN
    have hNpos : 1 ≤ N := by
      by_contra h
      have h0 : N = 0 := by omega
      subst h0
      exact hN (dvd_zero p)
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
    have hN_ndvd : ¬ p ∣ N := fun h =>
      (hp.out.dvd_mul.mp h).elim hc_ndvd hN₀_ndvd
    have hray := congrArg (asRay p N) heq
    rw [hRHS_zero N hN_ndvd, asRay_add hNpos, asRay_sum hNpos] at hray
    have hcarry_zero : asRay p N (witt2CarryPoly p ((w0Poly p K).comp (Polynomial.X ^ c))) = 0 := by
      rw [witt2CarryPoly_comp, asRay_comp_X_pow hN₀pos hc]
      apply asRay_eq_zero_of_natDegree_lt
      have hcarry_deg := natDegree_witt2CarryPoly_le p K hK
      have hpK_eq : p ^ K = p * p ^ (K - 1) := by
        cases K with
        | zero => omega
        | succ K' => simp [pow_succ, mul_comm]
      have h1 : p * (p - 1) + 1 ≤ p * p := by
        have : p * (p - 1) + p * 1 = p * p := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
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
    have hmmax_cast_ne : (mmax : ZMod p) ≠ 0 := by
      intro h0
      exact hmmax_ndvd ((ZMod.natCast_eq_zero_iff mmax p).mp h0)
    exact mul_ne_zero hamax_ne (mul_ne_zero hmmax_cast_ne (hneg1_ne K)) hray
  · set N₀ := (p - 1) * p ^ K + 1
    set N := c * N₀
    have hN₀pos : 1 ≤ N₀ := by omega
    have hNpos : 1 ≤ N := Nat.mul_pos (by omega) hN₀pos
    have hN₀_ndvd : ¬ p ∣ N₀ := by
      intro hdvd
      have hd1 : p ∣ (p - 1) * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      exact hp.out.not_dvd_one ((Nat.dvd_add_right hd1).mp hdvd)
    have hN_ndvd : ¬ p ∣ N := fun h =>
      (hp.out.dvd_mul.mp h).elim hc_ndvd hN₀_ndvd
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
          by_contra hgt
          exact hbig ⟨m, Finset.mem_filter.mpr ⟨hm, by omega, ham⟩⟩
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

end MVLean.Research.Wave11.Dreamer.PhaseAndPBasis
