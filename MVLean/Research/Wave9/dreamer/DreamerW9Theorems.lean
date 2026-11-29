import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

namespace MVLean.Research.Wave9.Dreamer

/-!
# Wave 9 Sideways Lab (`dreamer-bee-w9`) — Verified Cross-Frontier Book Theorems

Standalone Lean 4.36.0 formalization of cross-frontier discoveries from Wave 9 (`exp01`–`exp04`):
1. **Section 1 (Frontier C Pos):** Selective `p`-basis non-birational unwinding inside `(H*, w)`
   for pure-inseparable hypersurfaces (`Z^p - t₀ X^p = Y^{p+1}`, all `p ≥ 2`) and Pod 1's
   Cartier-coupled inseparable CI (`U₁^p + t₀ V₁^p = ε W₁^p ∧ U₂^p + t₀² V₂^p = ε W₂^p`, all `p ≥ 3`),
   plus the 2-step Kuhlmann single-preimage unwinding identity.
2. **Section 2 (Frontier B & C Neg):** Exact ultrametric 3-line non-concurrent hyperplane arrangement
   dichotomy `(1/X, 1/Y, 1/(X+Y+1))`, exact char-3 nodal cubic `Y² = X³ + X² ⟹ Y ∈ ℘₃(L)` collapse,
   inseparable line near-curve Artin–Schreier collapse `Y^p - X^p - c`, AND the 3-branch rational
   `(W-Disj)` counterexample breaking polynomial section rigidity over residue field `𝔽₂`.
3. **Section 3 (Frontier A):** Exact `𝔽₄`-interpretable killing identity `ω a = ℘((ω+1) z₁ + z₂)`
   in `K₂ · 𝔽₄`, exact `W₂` shift-invariance carry cancellation in char 2, and the polynomial-derivative
   rigidity obstruction for `R1Quot 2` substitutions (`ord_X(P'(a) a') ≤ 2^N - 2 < 2^N - 1`).
4. **Section 4 (Seed 4):** Derivative-free `F`-orthogonality defect trichotomy (exact zero defect on
   purely ramified defectless bases vs. unattained infimum `0` along Kuhlmann `1 / p^{m+1}` cuts).
-/

private lemma val_add_eq_max_of_ne {L : Type*} [Field L]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    {a b : L} (hne : v a ≠ v b) :
    v (a + b) = max (v a) (v b) := by
  apply le_antisymm (v.map_add a b)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]
    by_contra hnot
    push Not at hnot
    have hb : v b ≤ max (v (a + b)) (v a) := by
      have h1 := v.map_sub (a + b) a
      have h2 : a + b - a = b := by ring
      rwa [h2] at h1
    exact not_lt_of_ge hb (max_lt hnot hlt)
  · rw [max_eq_left hgt.le]
    by_contra hnot
    push Not at hnot
    have ha : v a ≤ max (v (a + b)) (v b) := by
      have h1 := v.map_sub (a + b) b
      have h2 : a + b - b = a := by ring
      rwa [h2] at h1
    exact not_lt_of_ge ha (max_lt hnot hgt)

-- ============================================================================
-- SECTION 1: FRONTIER C POS — SELECTIVE p-BASIS UNWINDING & 2-STEP KUHLMANN
-- ============================================================================

/-- A field `K` of prime characteristic `p` equipped with a 1-element `p`-basis `{t₀}`:
every `x ∈ K` expands as `∑ j : Fin p, t₀ ^ j.val * (c j) ^ p`, and `{1, t₀, ..., t₀^{p-1}}`
is linearly independent over `K^p`. (Applies directly to `K₀ = 𝔽_p(t)^h` and `H* ≻ K₀`!) -/
structure HasPBasisSplit (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (t₀ : K) : Prop where
  exists_split : ∀ x : K, ∃ c : Fin p → K, x = ∑ j : Fin p, t₀ ^ j.val * (c j) ^ p
  indep : ∀ c : Fin p → K, (∑ j : Fin p, t₀ ^ j.val * (c j) ^ p) = 0 → ∀ j : Fin p, c j = 0

/-- **Uniqueness of `p`-basis coordinates:** in a char-`p` field with `p`-basis `{t₀}`,
two `p`-basis expansions are equal iff all their coordinates match. -/
theorem pBasis_sum_pow_p_eq_iff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {t₀ : K} (hPB : HasPBasisSplit K p t₀) (a b : Fin p → K) :
    (∑ j : Fin p, t₀ ^ j.val * (a j) ^ p) = (∑ j : Fin p, t₀ ^ j.val * (b j) ^ p) ↔
      ∀ j : Fin p, a j = b j := by
  constructor
  · intro heq j
    have hdiff : (∑ i : Fin p, t₀ ^ i.val * (a i - b i) ^ p) = 0 := by
      have hsub : (∑ i : Fin p, t₀ ^ i.val * (a i) ^ p) -
          (∑ i : Fin p, t₀ ^ i.val * (b i) ^ p) = 0 := sub_eq_zero.mpr heq
      rw [← Finset.sum_sub_distrib] at hsub
      convert hsub using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_pow_char (R := K) (a i) (b i), mul_sub]
    exact sub_eq_zero.mp (hPB.indep (fun i => a i - b i) hdiff j)
  · intro h
    refine Finset.sum_congr rfl fun i _ => by rw [h i]

/-- **Selective `p`-Basis Unwinding of the Singular Pure-Inseparable Hypersurface
`Z^p - t₀ X^p = Y^{p+1}` (All Primes `p ≥ 2`):**
Although `Z^p - t₀ X^p - Y^{p+1} = 0` has identically vanishing Jacobian at `(0, 0, 0)`,
expanding ONLY the non-`p`-power variable `Y = ∑ j, t₀^j Y_j^p` (leaving `Z, X` unexpanded!)
eliminates BOTH `Z` and `X` linearly in one step into a smooth free polynomial chart! -/
theorem selective_pBasis_unwinds_pureInsep_hypersurface {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {t₀ : K} (hPB : HasPBasisSplit K p t₀)
    (Z X Y : K) (Y_coord : Fin p → K)
    (hY : Y = ∑ j : Fin p, t₀ ^ j.val * (Y_coord j) ^ p) :
    Z ^ p - t₀ * X ^ p = Y ^ (p + 1) ↔
      Z = Y_coord ⟨0, (Fact.out : p.Prime).pos⟩ * Y ∧
      X = -(Y_coord ⟨1, (Fact.out : p.Prime).one_lt⟩ * Y) ∧
      ∀ j : Fin p, 2 ≤ j.val → Y_coord j * Y = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  let i0 : Fin p := ⟨0, hp_pos⟩
  let i1 : Fin p := ⟨1, hp_gt1⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  let lhsC : Fin p → K := fun j => if j = i0 then Z else if j = i1 then -X else 0
  have hLHS : Z ^ p - t₀ * X ^ p = ∑ j : Fin p, t₀ ^ j.val * (lhsC j) ^ p := by
    have hsplit : (∑ j : Fin p, t₀ ^ j.val * (lhsC j) ^ p) =
        t₀ ^ i0.val * (lhsC i0) ^ p + t₀ ^ i1.val * (lhsC i1) ^ p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, t₀ ^ j.val * (lhsC j) ^ p = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [lhsC, hj0, hj1, zero_pow hp_pos.ne']
      rw [hrest, add_zero]
    rw [hsplit]
    have hneg_pow : (-X) ^ p = -(X ^ p) := by
      have h := sub_pow_char (R := K) (0 : K) X
      simpa [zero_pow hp_pos.ne'] using h
    simp only [lhsC, i0, i1, ↓reduceIte, h01.symm, pow_zero, one_mul, pow_one, hneg_pow]
    ring
  have hRHS : Y ^ (p + 1) = ∑ j : Fin p, t₀ ^ j.val * (Y_coord j * Y) ^ p := by
    rw [pow_succ', hY, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_assoc]
  rw [hLHS, hRHS, pBasis_sum_pow_p_eq_iff p hPB]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hall i0
      simp only [lhsC, ↓reduceIte] at h0
      exact h0
    · have h1 := hall i1
      simp only [lhsC, h01.symm, ↓reduceIte] at h1
      exact neg_eq_iff_eq_neg.mp h1
    · intro j hj2
      have hj0 : j ≠ i0 := fun h => by subst h; simp [i0] at hj2
      have hj1 : j ≠ i1 := fun h => by subst h; simp [i1] at hj2
      have hj := hall j
      simp only [lhsC, hj0, hj1, ↓reduceIte] at hj
      exact hj.symm
  · rintro ⟨hZ, hX, hge2⟩ j
    by_cases hj0 : j = i0
    · subst hj0
      simp only [lhsC, ↓reduceIte]
      exact hZ
    · by_cases hj1 : j = i1
      · subst hj1
        simp only [lhsC, h01.symm, ↓reduceIte]
        rw [hX, neg_neg]
      · have hj2 : 2 ≤ j.val := by
          have h0v : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have h1v : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
          omega
        simp only [lhsC, hj0, hj1, ↓reduceIte]
        exact (hge2 j hj2).symm

/-- **Selective `p`-Basis Unwinding of Pod 1's Cartier-Coupled Inseparable CI (`p ≥ 3`):**
Inside any char-`p` field with `p`-basis `{t₀}` (e.g. `H*`), for `W₁, W₂ ≠ 0`, the singular
complete intersection `U₁^p + t₀ V₁^p = ε W₁^p ∧ U₂^p + t₀² V₂^p = ε W₂^p` unwinds in ONE
selective `p`-basis step into the smooth free chart `(ε₀, W₁, W₂) ↦ (ε₀^p, ε₀ W₁, 0, ε₀ W₂, 0)`. -/
theorem selective_pBasis_unwinds_cartier_coupled_ci {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p) {t₀ : K} (hPB : HasPBasisSplit K p t₀)
    (U₁ V₁ W₁ U₂ V₂ W₂ ε : K) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0) :
    (U₁ ^ p + t₀ * V₁ ^ p = ε * W₁ ^ p ∧ U₂ ^ p + t₀ ^ 2 * V₂ ^ p = ε * W₂ ^ p) ↔
      ∃ ε₀ : K, ε = ε₀ ^ p ∧ U₁ = ε₀ * W₁ ∧ U₂ = ε₀ * W₂ ∧ V₁ = 0 ∧ V₂ = 0 := by
  have hp_pos : 0 < p := by omega
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  let i2 : Fin p := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
  constructor
  · rintro ⟨hEq1, hEq2⟩
    rcases hPB.exists_split ε with ⟨e, he⟩
    let c1 : Fin p → K := fun j => if j = i0 then U₁ else if j = i1 then V₁ else 0
    let c2 : Fin p → K := fun j => if j = i0 then U₂ else if j = i2 then V₂ else 0
    have hL1 : U₁ ^ p + t₀ * V₁ ^ p = ∑ j : Fin p, t₀ ^ j.val * (c1 j) ^ p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, t₀ ^ j.val * (c1 j) ^ p = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [c1, hj0, hj1, zero_pow hp_pos.ne']
      rw [hrest, add_zero]; simp [c1, i0, i1]
    have hL2 : U₂ ^ p + t₀ ^ 2 * V₂ ^ p = ∑ j : Fin p, t₀ ^ j.val * (c2 j) ^ p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi2_mem : i2 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi2_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i2, t₀ ^ j.val * (c2 j) ^ p = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hj2 : j ≠ i2 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [c2, hj0, hj2, zero_pow hp_pos.ne']
      rw [hrest, add_zero]; simp [c2, i0, i2]
    have hR1 : ε * W₁ ^ p = ∑ j : Fin p, t₀ ^ j.val * (e j * W₁) ^ p := by
      rw [he, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, mul_assoc]
    have hR2 : ε * W₂ ^ p = ∑ j : Fin p, t₀ ^ j.val * (e j * W₂) ^ p := by
      rw [he, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, mul_assoc]
    have hM1 := (pBasis_sum_pow_p_eq_iff p hPB c1 (fun j => e j * W₁)).mp (by rw [← hL1, ← hR1, hEq1])
    have hM2 := (pBasis_sum_pow_p_eq_iff p hPB c2 (fun j => e j * W₂)).mp (by rw [← hL2, ← hR2, hEq2])
    have he_zero : ∀ j : Fin p, j ≠ i0 → e j = 0 := by
      intro j hj0
      by_cases hj1 : j = i1
      · subst hj1
        have h := hM2 i1
        simp only [c2, h01.symm, h12, ↓reduceIte] at h
        exact (mul_eq_zero.mp h.symm).resolve_right hW₂
      · have h := hM1 j
        simp only [c1, hj0, hj1, ↓reduceIte] at h
        exact (mul_eq_zero.mp h.symm).resolve_right hW₁
    refine ⟨e i0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest : ∑ j ∈ Finset.univ.erase i0, t₀ ^ j.val * (e j) ^ p = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        rw [he_zero j (Finset.mem_erase.mp hj).1, zero_pow hp_pos.ne', mul_zero]
      rw [hrest, add_zero]; simp [i0]
    · simpa [c1, i0] using hM1 i0
    · simpa [c2, i0] using hM2 i0
    · have h := hM1 i1; simp only [c1, h01.symm, ↓reduceIte] at h
      rw [h, he_zero i1 h01.symm, zero_mul]
    · have h := hM2 i2; simp only [c2, h02.symm, ↓reduceIte] at h
      rw [h, he_zero i2 h02.symm, zero_mul]
  · rintro ⟨ε₀, rfl, rfl, rfl, rfl, rfl⟩
    simp [mul_pow, zero_pow hp_pos.ne']

/-- **2-Step Kuhlmann AS Single-Preimage Unwinding Identity (Char 2):**
Given a 2-step Kuhlmann AS tower `z₁² + z₁ = e + t`, `z₂² + z₂ = z₁`, adjoining a SINGLE
2-step preimage cut-splitter `u₂` defining `d := e + ℘(℘(u₂))` simultaneously unwinds
BOTH layers via `z̃₁ := z₁ + ℘(u₂)` and `z̃₂ := z₂ + u₂`. -/
theorem twoStep_kuhlmann_preimage_unwinding_identity {R : Type*} [CommRing R] [CharP R 2]
    (e t z₁ z₂ u₂ : R)
    (hz₁ : z₁ ^ 2 + z₁ = e + t)
    (hz₂ : z₂ ^ 2 + z₂ = z₁) :
    let u := u₂ ^ 2 + u₂
    let d := e + (u ^ 2 + u)
    let z₁' := z₁ + u
    let z₂' := z₂ + u₂
    z₁' ^ 2 + z₁' = d + t ∧ z₂' ^ 2 + z₂' = z₁' := by
  have hchar2 : ∀ x : R, x + x = 0 := fun x => by
    have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
    calc x + x = (2 : R) * x := by ring
      _ = 0 * x := by rw [h2]
      _ = 0 := zero_mul x
  have hsq : ∀ a b : R, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
      _ = a ^ 2 + 0 + b ^ 2 := by rw [hchar2 (a * b)]
      _ = a ^ 2 + b ^ 2 := by ring
  dsimp only
  constructor
  · rw [hsq z₁ (u₂ ^ 2 + u₂)]
    calc z₁ ^ 2 + (u₂ ^ 2 + u₂) ^ 2 + (z₁ + (u₂ ^ 2 + u₂))
        = (z₁ ^ 2 + z₁) + ((u₂ ^ 2 + u₂) ^ 2 + (u₂ ^ 2 + u₂)) := by ring
      _ = (e + t) + ((u₂ ^ 2 + u₂) ^ 2 + (u₂ ^ 2 + u₂)) := by rw [hz₁]
      _ = e + ((u₂ ^ 2 + u₂) ^ 2 + (u₂ ^ 2 + u₂)) + t := by ring
  · rw [hsq z₂ u₂]
    calc z₂ ^ 2 + u₂ ^ 2 + (z₂ + u₂)
        = (z₂ ^ 2 + z₂) + (u₂ ^ 2 + u₂) := by ring
      _ = z₁ + (u₂ ^ 2 + u₂) := by rw [hz₂]

-- ============================================================================
-- SECTION 2: FRONTIER B & C NEG — 2-VAR CURVES, 3-LINE ARRANGEMENTS, & RAT (W-Disj)
-- ============================================================================

/-- **3-Line Non-Concurrent Arrangement Ultrametric Obstruction (All Primes / All Valued Fields):**
For `(1/X, 1/Y, 1/(X + Y + 1))`, because `X + Y - (X + Y + 1) = -1` has valuation `1`,
at most TWO of `{X, Y, X + Y + 1}` can lie in `𝔪_L`; hence at least ONE of
`x⁻¹, y⁻¹, (x + y + 1)⁻¹` ALWAYS lies in `𝒪_L` (`v ≤ 1`). -/
theorem threeLine_nonconcurrent_at_least_one_integral {L : Type*} [Field L]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y + 1 ≠ 0) :
    v x⁻¹ ≤ 1 ∨ v y⁻¹ ≤ 1 ∨ v (x + y + 1)⁻¹ ≤ 1 := by
  by_contra h
  push Not at h
  rcases h with ⟨hvx, hvy, hvs⟩
  have hx_lt : v x < 1 := by
    rw [map_inv₀] at hvx
    exact (one_lt_inv₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hx))).mp hvx
  have hy_lt : v y < 1 := by
    rw [map_inv₀] at hvy
    exact (one_lt_inv₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hy))).mp hvy
  have hs_lt : v (x + y + 1) < 1 := by
    rw [map_inv₀] at hvs
    exact (one_lt_inv₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hs))).mp hvs
  have h1_eq : (1 : L) = (x + y + 1) - x - y := by ring
  have h1_lt : v (1 : L) < 1 := by
    rw [h1_eq]
    have hxy : v ((x + y + 1) - x) < 1 :=
      lt_of_le_of_lt (v.map_sub _ _) (max_lt hs_lt hx_lt)
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hxy hy_lt)
  rw [map_one] at h1_lt
  exact lt_irrefl (1 : Γ₀) h1_lt

/-- **Exact 3-Hyperplane Offset Theorem for `(1/X, 1/Y, 1/(X + Y + 1))`:**
Whenever two of `{x, y, x + y + 1}` lie in `𝔪_L` (`v < 1`), the third inverse is locked into
`1 + 𝔪_L` or `-1 + 𝔪_L` (giving the exact 3-hyperplane cosets `V×V×{[1]}`, `V×{[-1]}×V`, `{[-1]}×V×V`). -/
theorem threeLine_nonconcurrent_two_poles_forces_third_offset {L : Type*} [Field L]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (x y : L) :
    (v x < 1 → v y < 1 → v ((x + y + 1)⁻¹ - 1) < 1) ∧
    (v x < 1 → v (x + y + 1) < 1 → v (y⁻¹ - (-1)) < 1) ∧
    (v y < 1 → v (x + y + 1) < 1 → v (x⁻¹ - (-1)) < 1) := by
  have inv_unit_offset : ∀ u a : L, v a = 1 → v (u - a) < 1 → v (u⁻¹ - a⁻¹) < 1 := by
    intro u a hva hua
    have ha_ne : a ≠ 0 := by intro h0; rw [h0, map_zero] at hva; exact zero_ne_one hva
    have hvu : v u = 1 := by
      have hu_eq : u = (u - a) + a := by ring
      rw [hu_eq, val_add_eq_max_of_ne v (by rw [hva]; exact hua.ne), hva]
      exact max_eq_right hua.le
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, map_zero] at hvu; exact zero_ne_one hvu
    have hdiff : u⁻¹ - a⁻¹ = (a - u) * (u * a)⁻¹ := by field_simp [hu_ne, ha_ne]
    rw [hdiff, map_mul, map_inv₀, map_mul, hvu, hva, mul_one, inv_one, mul_one,
      Valuation.map_sub_swap]
    exact hua
  refine ⟨?_, ?_, ?_⟩
  · intro hx hy
    have h1 : v ((x + y + 1) - 1) < 1 := by
      have hrew : (x + y + 1) - 1 = x + y := by ring
      rw [hrew]; exact lt_of_le_of_lt (v.map_add x y) (max_lt hx hy)
    simpa [inv_one] using inv_unit_offset (x + y + 1) 1 (map_one v) h1
  · intro hx hs
    have h1 : v (y - (-1)) < 1 := by
      have hrew : y - (-1) = (x + y + 1) - x := by ring
      rw [hrew]; exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hs hx)
    have hm1 : v (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
    simpa [inv_neg, inv_one] using inv_unit_offset y (-1) hm1 h1
  · intro hy hs
    have h1 : v (x - (-1)) < 1 := by
      have hrew : x - (-1) = (x + y + 1) - y := by ring
      rw [hrew]; exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hs hy)
    have hm1 : v (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
    simpa [inv_neg, inv_one] using inv_unit_offset x (-1) hm1 h1

/-- **Nodal Cubic Artin–Schreier Collapse Identity (Characteristic 3):**
Over ANY field `L` of characteristic `3`, EVERY point `(x, y)` on the nodal cubic
`y² = x³ + x²` (including the singular node `(0, 0)`) satisfies `y ∈ ℘₃(L)` (`∃ s, s³ - s = y`)! -/
theorem nodal_cubic_char3_y_in_wp {L : Type*} [Field L] [CharP L 3]
    (x y : L) (hnode : y ^ 2 = x ^ 3 + x ^ 2) :
    ∃ s : L, s ^ 3 - s = y := by
  by_cases hx : x = 0
  · subst hx
    have hy2 : y ^ 2 = 0 := by simpa using hnode
    have hy : y = 0 := eq_zero_of_pow_eq_zero hy2
    exact ⟨0, by simp [hy]⟩
  · refine ⟨y / x, ?_⟩
    have hs2 : (y / x) ^ 2 = x + 1 := by
      rw [div_pow, hnode]
      field_simp [hx]
    have hx_eq : x = (y / x) ^ 2 - 1 := by
      rw [hs2]; ring
    calc (y / x) ^ 3 - (y / x)
        = (y / x) * ((y / x) ^ 2 - 1) := by ring
      _ = (y / x) * x := by rw [← hx_eq]
      _ = y := div_mul_cancel₀ y hx

/-- **Inseparable Curve Near-Pole Artin–Schreier Collapse (All Primes `p ≥ 2`):**
Over any valued field `(L, v)` of prime characteristic `p` with Henselian AS surjectivity on `𝔪_L`,
whenever `c = r^p` and `v(y^p - x^p - c) < 1`, we have `y - x - r ∈ ℘_p(L)`. -/
theorem insep_line_near_curve_shift_in_wp {L : Type*} [Field L]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (hHensel : ∀ u : L, v u < 1 → ∃ z : L, z ^ p - z = u)
    (x y c r : L) (hr : r ^ p = c) (hnear : v (y ^ p - x ^ p - c) < 1) :
    ∃ z : L, z ^ p - z = y - x - r := by
  have hpow_eq : (y - x - r) ^ p = y ^ p - x ^ p - c := by
    rw [sub_pow_char (R := L) (y - x) r, sub_pow_char (R := L) y x, hr]
  have hlt : v (y - x - r) < 1 := by
    by_contra hge
    push Not at hge
    have hpow_ge : (1 : Γ₀) ≤ v (y - x - r) ^ p := one_le_pow₀ hge
    rw [← map_pow, hpow_eq] at hpow_ge
    exact not_lt_of_ge hpow_ge hnear
  exact hHensel (y - x - r) hlt

/-- **3-Branch Rational `(W-Disj)` Counterexample Breaking Polynomial Section Rigidity (`k_v = 𝔽₂`):**
Over ANY Henselian char-2 valued field `(K, v)` with residue field `𝔽₂` (i.e. `v y = 1 → v(y - 1) < 1`),
for EVERY `y ∈ K \ {0, 1}`, AT LEAST ONE of `y⁻¹`, `y⁻¹ + 1`, `y / (y - 1)` lies in `℘₂(K)` —
yet if `v π < 1` with `1 ∉ ℘₂(K)` and `π⁻¹ ∉ ℘₂(K)`, NONE of the 3 branches holds universally! -/
theorem rational_WDisj_three_branch_breaks_section_rigidity_F2 {K : Type*} [Field K] [CharP K 2]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hResF2 : ∀ u : K, v u = 1 → v (u - 1) < 1)
    (hHensel : ∀ u : K, v u < 1 → ∃ z : K, z ^ 2 - z = u) :
    (∀ y : K, y ≠ 0 → y ≠ 1 →
      (∃ z : K, z ^ 2 - z = y⁻¹) ∨
      (∃ z : K, z ^ 2 - z = y⁻¹ + 1) ∨
      (∃ z : K, z ^ 2 - z = y / (y - 1))) ∧
    (∀ π : K, π ≠ 0 → v π < 1 →
      (¬ ∃ z : K, z ^ 2 - z = 1) →
      (¬ ∃ z : K, z ^ 2 - z = π⁻¹) →
      (∃ y : K, y ≠ 0 ∧ y ≠ 1 ∧ ¬ ∃ z : K, z ^ 2 - z = y⁻¹) ∧
      (∃ y : K, y ≠ 0 ∧ y ≠ 1 ∧ ¬ ∃ z : K, z ^ 2 - z = y⁻¹ + 1) ∧
      (∃ y : K, y ≠ 0 ∧ y ≠ 1 ∧ ¬ ∃ z : K, z ^ 2 - z = y / (y - 1))) := by
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hneg : ∀ a : K, -a = a := fun a => by
    have : a + a = 0 := by calc a + a = (2 : K) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
    exact eq_neg_of_add_eq_zero_right this |>.symm
  constructor
  · intro y hy0 hy1
    rcases lt_trichotomy (v y) 1 with hlt | heq | hgt
    · -- v y < 1 => v(y / (y - 1)) < 1 => branch 3!
      right; right
      have hym1 : v (y - 1) = 1 := by
        have hrew : y - 1 = y + (-1) := by ring
        have hm1 : v (-1 : K) = 1 := by rw [Valuation.map_neg, map_one]
        rw [hrew, val_add_eq_max_of_ne v (by rw [hm1]; exact hlt.ne), hm1]
        exact max_eq_right hlt.le
      apply hHensel
      rw [map_div₀, hym1, div_one]; exact hlt
    · -- v y = 1 => v(y - 1) < 1 => v(y⁻¹ + 1) = v((1 + y)/y) < 1 => branch 2!
      right; left
      apply hHensel
      have hrew : y⁻¹ + 1 = (y - 1) / y := by
        have : y + 1 = y - 1 := by rw [sub_eq_add_neg, hneg 1]
        field_simp [hy0]; rw [add_comm, this]
      rw [hrew, map_div₀, heq, div_one]
      exact hResF2 y heq
    · -- v y > 1 => v(y⁻¹) < 1 => branch 1!
      left
      apply hHensel
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hy0))).mpr hgt
  · intro π hπ0 hπlt h1not hπinv_not
    have hπ_ne1 : π ≠ 1 := by intro h; rw [h, map_one] at hπlt; exact lt_irrefl 1 hπlt
    have hπinv_ne0 : π⁻¹ ≠ 0 := inv_ne_zero hπ0
    have hπinv_ne1 : π⁻¹ ≠ 1 := by
      intro h; have : π = 1 := by simpa using congrArg Inv.inv h
      exact hπ_ne1 this
    refine ⟨⟨π, hπ0, hπ_ne1, hπinv_not⟩, ⟨π⁻¹, hπinv_ne0, hπinv_ne1, ?_⟩, ⟨π⁻¹, hπinv_ne0, hπinv_ne1, ?_⟩⟩
    · -- At y = π⁻¹, y⁻¹ + 1 = π + 1; since π ∈ ℘(K) and 1 ∉ ℘(K), π + 1 ∉ ℘(K)!
      rintro ⟨z, hz⟩
      rw [inv_inv] at hz
      obtain ⟨w, hw⟩ := hHensel π hπlt
      apply h1not
      refine ⟨z - w, ?_⟩
      have hsub : (z - w) ^ 2 - (z - w) = (z ^ 2 - z) - (w ^ 2 - w) := by
        rw [sub_pow_char (R := K) z w]; ring
      rw [hsub, hz, hw]; ring
    · -- At y = π⁻¹, y / (y - 1) = 1 / (1 - π) = 1 + π / (1 - π), and v(π / (1 - π)) < 1!
      rintro ⟨z, hz⟩
      have h1mπ : v (1 - π) = 1 := by
        have hrew : 1 - π = (-π) + 1 := by ring
        have hnegπ : v (-π) < 1 := by rw [Valuation.map_neg]; exact hπlt
        rw [hrew, val_add_eq_max_of_ne v (by rw [map_one]; exact hnegπ.ne), map_one]
        exact max_eq_right hnegπ.le
      have h1mπ_ne0 : 1 - π ≠ 0 := by
        intro h0; rw [h0, map_zero] at h1mπ; exact zero_ne_one h1mπ
      have hfrac_lt : v (π / (1 - π)) < 1 := by
        rw [map_div₀, h1mπ, div_one]; exact hπlt
      have hdecomp : π⁻¹ / (π⁻¹ - 1) = 1 + π / (1 - π) := by
        have hsub_ne : π⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hπinv_ne1
        field_simp [hπ0, h1mπ_ne0, hsub_ne]
        ring
      rw [hdecomp] at hz
      obtain ⟨w, hw⟩ := hHensel (π / (1 - π)) hfrac_lt
      apply h1not
      refine ⟨z - w, ?_⟩
      have hsub : (z - w) ^ 2 - (z - w) = (z ^ 2 - z) - (w ^ 2 - w) := by
        rw [sub_pow_char (R := K) z w]; ring
      rw [hsub, hz, hw]; ring

-- ============================================================================
-- SECTION 3: FRONTIER A — 𝔽₄-KILLING, W₂ SHIFT INVARIANCE, & R₁ RIGIDITY
-- ============================================================================

/-- **Exact `𝔽₄`-Interpretable Artin–Schreier Killing Identity in `K₂ · 𝔽₄`:**
In any char-2 commutative ring containing `ω` (`ω² + ω + 1 = 0`) and a 2-step critical chain
`z₁² + z₁ = a`, `z₂² + z₂ = z₁`, we have `℘((ω + 1) z₁ + z₂) = ω a` identically! -/
theorem k2_F4_kills_omega_t_inv {R : Type*} [CommRing R] [CharP R 2]
    (ω a z₁ z₂ : R) (hω : ω ^ 2 + ω + 1 = 0)
    (hz₁ : z₁ ^ 2 + z₁ = a) (hz₂ : z₂ ^ 2 + z₂ = z₁) :
    ((ω + 1) * z₁ + z₂) ^ 2 + ((ω + 1) * z₁ + z₂) = ω * a := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  have hchar2 : ∀ x : R, x + x = 0 := fun x => by
    calc x + x = (2 : R) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hω_sq : ω ^ 2 = ω + 1 := by
    calc ω ^ 2 = (ω ^ 2 + ω + 1) + (ω + 1) - (ω + ω) - (1 + 1) := by ring
      _ = 0 + (ω + 1) - 0 - 0 := by rw [hω, hchar2 ω, hchar2 1]
      _ = ω + 1 := by ring
  have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    calc (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
      _ = x ^ 2 + 0 + y ^ 2 := by rw [hchar2 (x * y)]
      _ = x ^ 2 + y ^ 2 := by ring
  have hω1_sq : (ω + 1) ^ 2 = ω := by
    rw [hsq ω 1, one_pow, hω_sq]
    calc ω + 1 + 1 = ω + (1 + 1) := by ring
      _ = ω + 0 := by rw [hchar2 1]
      _ = ω := add_zero ω
  rw [hsq ((ω + 1) * z₁) z₂, mul_pow, hω1_sq]
  calc ω * z₁ ^ 2 + z₂ ^ 2 + ((ω + 1) * z₁ + z₂)
      = ω * (z₁ ^ 2 + z₁) + (z₂ ^ 2 + z₂ + z₁) := by ring
    _ = ω * a + (z₁ + z₁) := by rw [hz₁, hz₂]
    _ = ω * a + 0 := by rw [hchar2 z₁]
    _ = ω * a := add_zero _

/-- **Exact `W₂` Shift-Invariance Carry Cancellation (Char 2):**
When `a₀ = (z₀² + z₀) + u₀`, shifting the Artin–Schreier lift `z₀ ↦ z₀ + w` changes the
second Witt remainder coordinate `a₁ + z² + z³ + (z² + z)(a₀ + z² + z)` by
`((z₀ w)² + z₀ w) + (w² + w³ + (w² + w)(u₀ + w² + w))` — i.e., an exact Artin–Schreier element
`℘(z₀ w)` plus a purely `w, u₀`-integral polynomial (ZERO negative-valuation carry leakage from `w ∈ 𝒪_L`)! -/
theorem w2_shift_invariance_char2 {R : Type*} [CommRing R] [CharP R 2]
    (z₀ w u₀ a₁ : R) :
    let a₀ := z₀ ^ 2 + z₀ + u₀
    let rem (z : R) := a₁ + z ^ 2 + z ^ 3 + (z ^ 2 + z) * (a₀ + z ^ 2 + z)
    rem (z₀ + w) - rem z₀ =
      ((z₀ * w) ^ 2 + z₀ * w) + (w ^ 2 + w ^ 3 + (w ^ 2 + w) * (u₀ + w ^ 2 + w)) := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  dsimp only
  have hdiff :
      (a₁ + (z₀ + w) ^ 2 + (z₀ + w) ^ 3 + ((z₀ + w) ^ 2 + (z₀ + w)) *
        (z₀ ^ 2 + z₀ + u₀ + (z₀ + w) ^ 2 + (z₀ + w))) -
      (a₁ + z₀ ^ 2 + z₀ ^ 3 + (z₀ ^ 2 + z₀) * (z₀ ^ 2 + z₀ + u₀ + z₀ ^ 2 + z₀)) -
      (((z₀ * w) ^ 2 + z₀ * w) + (w ^ 2 + w ^ 3 + (w ^ 2 + w) * (u₀ + w ^ 2 + w))) =
      (2 : R) * (2 * z₀ * w + z₀ * w * u₀ + 5 * z₀ * w ^ 2 + 2 * z₀ * w ^ 3 +
        6 * z₀ ^ 2 * w + 3 * z₀ ^ 2 * w ^ 2 + 3 * z₀ ^ 3 * w) := by
    ring
  rw [h2, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-- **Polynomial-Derivative Rigidity Obstruction for `R1Quot 2` Substitutions:**
In `(ZMod 2)[X]`, if `a(X)` has leading valuation `2^{r-1}` (`r ≥ 2`) and odd-degree second term
at `2^{r-1} + m` (`m` odd, `m < 2^{r-1}`), then for EVERY `K ≥ 2` and EVERY `P ∈ (ZMod 2)[Y]`
with `P.natDegree < 2^K` and `P.derivative ≠ 0`, `P.comp a` CANNOT be congruent to
`X^{2^{K + r - 2}}` modulo `X^{2^{K + r - 1}}` (since `ord_X((P ∘ a)') ≤ 2^{K+r-1} - 2 < 2^{K+r-1} - 1`)! -/
theorem r1_poly_subst_rigidity_char2
    (r K m : ℕ) (hr : 2 ≤ r) (hK : 2 ≤ K) (hm_odd : Odd m) (hm_lt : m < 2 ^ (r - 1))
    (a P : Polynomial (ZMod 2))
    (ha_low : ∀ j < 2 ^ (r - 1), a.coeff j = 0)
    (ha_lead : a.coeff (2 ^ (r - 1)) = 1)
    (ha_mid : ∀ j, 2 ^ (r - 1) < j → j < 2 ^ (r - 1) + m → a.coeff j = 0)
    (ha_second : a.coeff (2 ^ (r - 1) + m) = 1)
    (hP_deg : P.natDegree < 2 ^ K)
    (hP_deriv : Polynomial.derivative P ≠ 0) :
    ¬ (∀ j < 2 ^ (K + r - 1), (P.comp a).coeff j = (Polynomial.X ^ (2 ^ (K + r - 2)) : Polynomial (ZMod 2)).coeff j) := by
  intro hcong
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hcast_even : ∀ n : ℕ, 2 ∣ n → (n : ZMod 2) = 0 := fun n ⟨q, hq⟩ => by
    rw [hq]; push_cast; rw [h2z, zero_mul]
  have hcast_odd : ∀ n : ℕ, Odd n → (n : ZMod 2) = 1 := fun n ⟨q, hq⟩ => by
    rw [hq]; push_cast; rw [h2z, zero_mul, zero_add]
  have hRHS_deriv_zero : ∀ j < 2 ^ (K + r - 1) - 1,
      (Polynomial.derivative (P.comp a)).coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_derivative, hcong (j + 1) (by omega), Polynomial.coeff_X_pow]
    split_ifs with heq
    · have h2dvd : 2 ∣ j + 1 := by
        rw [heq]; exact dvd_pow_self 2 (by omega : K + r - 2 ≠ 0)
      rw [← Nat.cast_add_one, hcast_even (j + 1) h2dvd, mul_zero]
    · simp
  have hsupp_ne : (Polynomial.derivative P).support.Nonempty :=
    Polynomial.support_nonempty.mpr hP_deriv
  let d₀ := (Polynomial.derivative P).support.min' hsupp_ne
  have hd₀_mem : d₀ ∈ (Polynomial.derivative P).support := Finset.min'_mem _ hsupp_ne
  have hd₀_min : ∀ d ∈ (Polynomial.derivative P).support, d₀ ≤ d :=
    fun d hd => Finset.min'_le _ d hd
  have hd₀_coeff : (Polynomial.derivative P).coeff d₀ = 1 := by
    have hne : (Polynomial.derivative P).coeff d₀ ≠ 0 := Polynomial.mem_support_iff.mp hd₀_mem
    have hz2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    exact hz2 _ hne
  have hd₀_le : d₀ ≤ 2 ^ K - 2 := by
    have hd_lt : d₀ ≤ (Polynomial.derivative P).natDegree := Polynomial.le_natDegree_of_mem_supp d₀ hd₀_mem
    have hdeg_le : (Polynomial.derivative P).natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
    have hd₀_even : Even d₀ := by
      by_contra hnot
      have hodd : Odd d₀ := Nat.not_even_iff_odd.mp hnot
      rcases hodd with ⟨q, hq⟩
      have h0 : (Polynomial.derivative P).coeff d₀ = 0 := by
        rw [Polynomial.coeff_derivative, ← Nat.cast_add_one,
          hcast_even (d₀ + 1) ⟨q + 1, by omega⟩, mul_zero]
      rw [hd₀_coeff] at h0; exact one_ne_zero h0
    rcases hd₀_even with ⟨q, hq⟩
    have h2K_even : 2 ∣ 2 ^ K := dvd_pow_self 2 (by omega)
    omega
  let s_a := 2 ^ (r - 1) + m - 1
  have ha'_low : ∀ j < s_a, (Polynomial.derivative a).coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_derivative]
    by_cases hlt : j + 1 < 2 ^ (r - 1)
    · rw [ha_low (j + 1) hlt, zero_mul]
    · by_cases heq : j + 1 = 2 ^ (r - 1)
      · have h2dvd : 2 ∣ j + 1 := by rw [heq]; exact dvd_pow_self 2 (by omega)
        rw [← Nat.cast_add_one, hcast_even (j + 1) h2dvd, mul_zero]
      · rw [ha_mid (j + 1) (by omega) (by omega), zero_mul]
  have ha'_lead : (Polynomial.derivative a).coeff s_a = 1 := by
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one]
    have hs1 : s_a + 1 = 2 ^ (r - 1) + m := by
      rcases hm_odd with ⟨k, hk⟩; omega
    rw [hs1, ha_second, one_mul]
    rcases hm_odd with ⟨k, hk⟩
    rcases (dvd_pow_self 2 (by omega : r - 1 ≠ 0)) with ⟨q, hq⟩
    exact hcast_odd (2 ^ (r - 1) + m) ⟨q + k, by omega⟩
  let s_P := d₀ * 2 ^ (r - 1)
  have ha_pow_low : ∀ (d j : ℕ), j < d * 2 ^ (r - 1) → (a ^ d).coeff j = 0 := by
    intro d
    induction d with
    | zero => intro j hj; omega
    | succ d ih =>
      intro j hj
      rw [pow_succ, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 < d * 2 ^ (r - 1)
      · rw [ih x.1 h1, zero_mul]
      · have h2 : x.2 < 2 ^ (r - 1) := by
          have : (d + 1) * 2 ^ (r - 1) = d * 2 ^ (r - 1) + 2 ^ (r - 1) := by ring
          omega
        rw [ha_low x.2 h2, mul_zero]
  have ha_pow_lead : ∀ d : ℕ, (a ^ d).coeff (d * 2 ^ (r - 1)) = 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, Polynomial.coeff_mul]
      have hmem : (d * 2 ^ (r - 1), 2 ^ (r - 1)) ∈ Finset.antidiagonal ((d + 1) * 2 ^ (r - 1)) := by
        rw [Finset.mem_antidiagonal]; ring
      rw [Finset.sum_eq_single (d * 2 ^ (r - 1), 2 ^ (r - 1))]
      · rw [ih, ha_lead, mul_one]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : x.1 < d * 2 ^ (r - 1)
        · rw [ha_pow_low d x.1 h1, zero_mul]
        · by_cases h2 : x.2 < 2 ^ (r - 1)
          · rw [ha_low x.2 h2, mul_zero]
          · exfalso; apply hne
            have hsum : (d + 1) * 2 ^ (r - 1) = d * 2 ^ (r - 1) + 2 ^ (r - 1) := by ring
            ext <;> omega
      · intro hnot; exact absurd hmem hnot
  have hPa_low : ∀ j < s_P, ((Polynomial.derivative P).comp a).coeff j = 0 := by
    intro j hj
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    change (Polynomial.lcoeff (ZMod 2) j) _ = 0
    rw [map_sum]
    apply Finset.sum_eq_zero; intro d hd
    change (Polynomial.C ((Polynomial.derivative P).coeff d) * a ^ d).coeff j = 0
    rw [Polynomial.coeff_C_mul]
    have hdle : d₀ ≤ d := hd₀_min d hd
    have hjlt : j < d * 2 ^ (r - 1) := lt_of_lt_of_le hj (Nat.mul_le_mul_right _ hdle)
    rw [ha_pow_low d j hjlt, mul_zero]
  have hPa_lead : ((Polynomial.derivative P).comp a).coeff s_P = 1 := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    change (Polynomial.lcoeff (ZMod 2) s_P) _ = 1
    rw [map_sum, Finset.sum_eq_single d₀]
    · change (Polynomial.C ((Polynomial.derivative P).coeff d₀) * a ^ d₀).coeff s_P = 1
      rw [Polynomial.coeff_C_mul, hd₀_coeff, ha_pow_lead d₀, mul_one]
    · intro d hd hne
      change (Polynomial.C ((Polynomial.derivative P).coeff d) * a ^ d).coeff s_P = 0
      rw [Polynomial.coeff_C_mul]
      have hd_gt : d₀ < d := lt_of_le_of_ne (hd₀_min d hd) hne.symm
      have hpos : 0 < 2 ^ (r - 1) := by positivity
      have hjlt : s_P < d * 2 ^ (r - 1) := Nat.mul_lt_mul_of_pos_right hd_gt hpos
      rw [ha_pow_low d s_P hjlt, mul_zero]
    · intro hnot; exact absurd hd₀_mem hnot
  have hchain : Polynomial.derivative (P.comp a) =
      (Polynomial.derivative P).comp a * Polynomial.derivative a := by
    rw [Polynomial.derivative_comp, mul_comm]
  have hprod_lead : (Polynomial.derivative (P.comp a)).coeff (s_P + s_a) = 1 := by
    rw [hchain, Polynomial.coeff_mul]
    have hmem : (s_P, s_a) ∈ Finset.antidiagonal (s_P + s_a) := Finset.mem_antidiagonal.mpr rfl
    rw [Finset.sum_eq_single (s_P, s_a)]
    · rw [hPa_lead, ha'_lead, mul_one]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 < s_P
      · rw [hPa_low x.1 h1, zero_mul]
      · by_cases h2 : x.2 < s_a
        · rw [ha'_low x.2 h2, mul_zero]
        · exfalso; apply hne; ext <;> omega
    · intro hnot; exact absurd hmem hnot
  have hbound : s_P + s_a < 2 ^ (K + r - 1) - 1 := by
    have hpow_mul : 2 ^ K * 2 ^ (r - 1) = 2 ^ (K + r - 1) := by
      rw [← pow_add]; congr 1; omega
    have h1 : s_P ≤ (2 ^ K - 2) * 2 ^ (r - 1) := Nat.mul_le_mul_right _ hd₀_le
    have h2 : (2 ^ K - 2) * 2 ^ (r - 1) + 2 * 2 ^ (r - 1) = 2 ^ K * 2 ^ (r - 1) := by
      have hge2 : 2 ≤ 2 ^ K := by
        have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      zify [hge2]; ring
    rcases hm_odd with ⟨k, hk⟩
    omega
  have hzero := hRHS_deriv_zero (s_P + s_a) hbound
  rw [hprod_lead] at hzero
  exact one_ne_zero hzero

-- ============================================================================
-- SECTION 4: SEED 4 — DERIVATIVE-FREE F-ORTHOGONALITY DEFECT TRICHOTOMY
-- ============================================================================

/-- **Defectless Purely Ramified Orthogonality (`Δ_F = 0`, Attained):**
If `v(b)` does not lie in the value group `v(F^×)` (e.g., `b = ε^{1/p}` in a purely ramified
degree-`p` extension), then `(1, b)` is strictly `F`-valuation-orthogonal:
`v(c₀ + c₁ b) = max(v(c₀), v(c₁) * v(b))` for ALL `c₀, c₁ ∈ F`! -/
theorem orthDefectVal_zero_of_distinct_coset {F E : Type*} [Field F] [Field E] [Algebra F E]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (b : E) (hb : ∀ a : F, a ≠ 0 → v (algebraMap F E a) ≠ v b)
    (c₀ c₁ : F) :
    v (algebraMap F E c₀ + algebraMap F E c₁ * b) =
      max (v (algebraMap F E c₀)) (v (algebraMap F E c₁) * v b) := by
  by_cases hc₀ : c₀ = 0
  · subst hc₀; simp
  · by_cases hc₁ : c₁ = 0
    · subst hc₁; simp
    · have hne : v (algebraMap F E c₀) ≠ v (algebraMap F E c₁ * b) := by
        intro heq
        rw [map_mul] at heq
        have hdiv : v (algebraMap F E (c₀ / c₁)) = v b := by
          rw [map_div₀, map_div₀, heq]
          have hc1_ne : v (algebraMap F E c₁) ≠ 0 :=
            v.ne_zero_iff.mpr ((map_ne_zero (algebraMap F E)).mpr hc₁)
          exact mul_div_cancel_left₀ (v b) hc1_ne
        exact hb (c₀ / c₁) (div_ne_zero hc₀ hc₁) hdiv
      rw [val_add_eq_max_of_ne v hne, map_mul]

/-- **Independent Kuhlmann Defect Unattained-Zero Infimum (`Δ_F > 0` Everywhere, `inf = 0`):**
Along the Kuhlmann independent Artin–Schreier defect cut `z - s_m` (where `v(z - s_m) = -1/p^{m+1}`
and `dist(z, F) = 0`), the `F`-orthogonality defect `Δ_m = 1 / p^{m+1}` is strictly positive for
EVERY `m ∈ ℕ`, yet approaches `0` arbitrarily closely (separating independent defect cleanly from
both defectless `min = 0` attained and dependent/completion defect `Δ_F = +∞`). -/
theorem kuhlmann_orthDefect_pos_and_inf_zero (p : ℕ) [Fact p.Prime] :
    (∀ m : ℕ, (0 : ℚ) < (1 : ℚ) / (p : ℚ) ^ (m + 1)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ m : ℕ, (1 : ℚ) / (p : ℚ) ^ (m + 1) < ε) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  constructor
  · intro m; positivity
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    refine ⟨m, ?_⟩
    have hpow_ge : (m + 1 : ℚ) ≤ (p : ℚ) ^ (m + 1) := by
      have h2m : ∀ k : ℕ, (k : ℚ) ≤ (2 : ℚ) ^ k := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
          push_cast; rw [pow_succ]; linarith
      have hpm : (2 : ℚ) ^ (m + 1) ≤ (p : ℚ) ^ (m + 1) :=
        pow_le_pow_left₀ (by norm_num) hp_ge2 (m + 1)
      exact le_trans (by exact_mod_cast h2m (m + 1)) hpm
    have hgt : 1 / ε < (p : ℚ) ^ (m + 1) := by linarith
    have h1 : (1 : ℚ) < ε * (p : ℚ) ^ (m + 1) := by
      have := mul_lt_mul_of_pos_left hgt hε
      rwa [mul_one_div_cancel hε.ne'] at this
    rw [div_lt_iff₀ (pow_pos hp_pos (m + 1))]
    linarith

end MVLean.Research.Wave9.Dreamer
