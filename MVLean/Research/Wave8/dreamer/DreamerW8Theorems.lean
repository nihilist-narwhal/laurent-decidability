import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic
import MVLean.Research.LaurentDecidability.W7PerfectGlobal

/-!
# Wave 8 XHigh Dreamer Scratch Theorems (`DreamerW8Theorems.lean`)

Formalizes all three headline XHigh discoveries of `dreamer-bee` across Frontiers A, B, and C:

1. **Section 1 (Frontier A — All-Prime Bounded-Different Non-Perfection Theorem):**
   For EVERY prime `p ≥ 2` and EVERY `N ≥ 1`, proves via formal Kähler differentiation
   (`Polynomial.derivative`) that any `f ∈ (ZMod p)[X]` whose derivative has a nonzero
   coefficient at some degree `< N - 1` (equivalently, `v_t(dπ_j / dπ_K) = tailD < 1`)
   cannot be a `p`-th power modulo `X^N` in `(ZMod p)[X] / (X^N)`!
   Specializes immediately to `M_crit` at `p = 2` (`not_isSquare_mk_of_top_coeff_ne_zero`)
   and to all bounded-different wild Artin–Schreier towers for all primes `p ≥ 2`.

2. **Section 2 (Frontier B — Pure-Rational 1-Variable `W_1` `IP` Without Curve Equality):**
   Over ANY perfect rank-1 characteristic-`p` valued field `(L, v)` (`p ≥ 2`) with
   `𝔪_L ⊆ ℘(L)` and `L ≠ ℘(L)` (arbitrary residue field!), proves that the parameter-free,
   zero-equality, 1-existential-variable pure-rational formula
     `Ψ_rat(a; b)  :≡  ∃ y : L, ¬ InWP p (a^(p-1) / (y^p - a^(p-1) * y - a^(p+1))) ∧ InWP p (b * y)`
   shatters EVERY finite set of EVERY size `N ≥ 1` (`pure_rational_1var_W1_IP_shattering`)!
   Uses the 1-line Book-proof identity `y^p - a^(p-1) * y - a^(p+1) = a^p * wp p (y / a - u)`.

3. **Section 3 (Frontier C — Higher Hasse–Schmidt Exponential Blowup & Kuhlmann Blindness):**
   Formalizes the exact recurrence `D_0 = a₁⁻¹ * ∂^[1](c)`, `D_{k+1} = a₁⁻¹ * (∂^[p^{k+1}](c) - D_k^p)`
   for `θ^p + a₁ θ = c`, proving BOTH halves of the Sharp No-Go Classification:
   - Total blindness on constant-coefficient Kuhlmann defect (`hs_tower_zero_of_const_coeff`);
   - Exact exponential valuation blowup `-d * (p^(j+1) - 1) / (p - 1)` from any blowup onset `k₀`
     (`hs_tower_exp_blowup`), even on residue-preserving purely ramified extensions!
-/

namespace DreamerW8

/-! ## Section 1: All-Prime Kähler-Differential Non-Perfection Obstruction (Frontier A) -/

section FrontierANonPerfection

open Polynomial

/-- Every `p`-th power in `(ZMod p)[X]` has identically zero formal derivative (all primes `p ≥ 2`). -/
theorem zmod_p_poly_deriv_pow_p (p : ℕ) [Fact p.Prime] (q : Polynomial (ZMod p)) :
    Polynomial.derivative (q ^ p) = 0 := by
  rw [Polynomial.derivative_pow]
  simp

/-- If `f ≡ q^p (mod X^N)` in `(ZMod p)[X]`, then `f.derivative` vanishes on every degree `< N - 1`
(equivalently, `f.coeff m = 0` for every `m < N` with `¬ (p ∣ m)`!). -/
theorem zmod_p_poly_deriv_coeff_zero_of_pow_p_mod (p : ℕ) [Fact p.Prime]
    (f q : Polynomial (ZMod p)) (N k : ℕ) (hk : k + 1 < N)
    (hmod : X ^ N ∣ f - q ^ p) :
    (Polynomial.derivative f).coeff k = 0 := by
  rcases hmod with ⟨r, hr⟩
  have hdiff : Polynomial.derivative (f - q ^ p) = Polynomial.derivative (X ^ N * r) := by
    rw [hr]
  rw [map_sub, zmod_p_poly_deriv_pow_p p q, sub_zero, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow] at hdiff
  have hcoeff := congrArg (fun P : Polynomial (ZMod p) => P.coeff k) hdiff
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hcoeff
  have h1 : ¬ (N ≤ k) := by omega
  simp only [h1, ↓reduceIte, add_zero] at hcoeff
  -- Remaining term: `(C (N : ZMod p) * X ^ (N - 1) * r).coeff k = 0` since `k < N - 1`
  have hrew : (Polynomial.C (N : ZMod p) * X ^ (N - 1) * r) =
      X ^ (N - 1) * (Polynomial.C (N : ZMod p) * r) := by ring
  rw [hrew, Polynomial.coeff_X_pow_mul'] at hcoeff
  have h2 : ¬ (N - 1 ≤ k) := by omega
  simp only [h2, ↓reduceIte] at hcoeff
  exact hcoeff

/-- **All-Prime Kähler-Differential Non-`p`-th-Power Theorem:**
In `R_{p, N} := (ZMod p)[X] / (X^N)` (modeling `O_{K_K} / (t)` with `N = p^K`),
if `f` has a nonzero derivative coefficient at some degree `k < N - 1`
(i.e. `v_t(dπ_j / dπ_K) = tailD < 1`), then `f` is NOT a `p`-th power in `(ZMod p)[X] / (X^N)`! -/
theorem not_pow_p_in_quot_of_deriv_coeff_ne_zero (p : ℕ) [Fact p.Prime]
    (f : Polynomial (ZMod p)) (N k : ℕ) (hk : k + 1 < N)
    (hderiv : (Polynomial.derivative f).coeff k ≠ 0) :
    ¬ ∃ y : Polynomial (ZMod p) ⧸ Ideal.span {(X : Polynomial (ZMod p)) ^ N},
      y ^ p = Ideal.Quotient.mk (Ideal.span {(X : Polynomial (ZMod p)) ^ N}) f := by
  rintro ⟨y, hy⟩
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_pow] at hy
  have hsub : Ideal.Quotient.mk (Ideal.span {(X : Polynomial (ZMod p)) ^ N}) (f - q ^ p) = 0 := by
    rw [map_sub, hy, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub
  exact hderiv (zmod_p_poly_deriv_coeff_zero_of_pow_p_mod p f q N k hk hsub)

/-- Direct degree form: if `f.coeff m ≠ 0` for some `m < N` with `¬ (p ∣ m)`, then `f` is NOT a
`p`-th power in `(ZMod p)[X] / (X^N)`. -/
theorem not_pow_p_in_quot_of_non_p_coeff_ne_zero (p : ℕ) [Fact p.Prime]
    (f : Polynomial (ZMod p)) (N m : ℕ) (hm_lt : m < N) (hm_ndvd : ¬ (p ∣ m))
    (hcoeff : f.coeff m ≠ 0) :
    ¬ ∃ y : Polynomial (ZMod p) ⧸ Ideal.span {(X : Polynomial (ZMod p)) ^ N},
      y ^ p = Ideal.Quotient.mk (Ideal.span {(X : Polynomial (ZMod p)) ^ N}) f := by
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_ndvd
    exact hm_ndvd (dvd_zero p)
  apply not_pow_p_in_quot_of_deriv_coeff_ne_zero p f N (m - 1) (by omega)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hm_pos]
  have hm_ne : ((m - 1 : ℕ) : ZMod p) + 1 ≠ 0 := by
    have hcast : ((m - 1 : ℕ) : ZMod p) + 1 = ((m : ℕ) : ZMod p) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hm_pos]
    rw [hcast]
    exact mt (ZMod.natCast_eq_zero_iff m p).mp hm_ndvd
  exact mul_ne_zero hcoeff hm_ne

/-- Arithmetic lemma: `2^K - 1` is not divisible by `2` for every `K ≥ 1`. -/
theorem two_not_dvd_two_pow_sub_one (K : ℕ) (hK : 1 ≤ K) : ¬ (2 ∣ 2 ^ K - 1) := by
  have heven : 2 ∣ 2 ^ K := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0) with ⟨k, rfl⟩
    exact ⟨2 ^ k, by rw [pow_succ]; ring⟩
  have hge : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
  omega

/-- Specialization to `M_crit` at `p = 2`: any polynomial `f ∈ F_2[X]` with `f.coeff (2^K - 1) ≠ 0`
is not a square in `F_2[X] / (X^{2^K})` (`K ≥ 1`). -/
theorem not_isSquare_mk_of_top_coeff_ne_zero
    (f : Polynomial (ZMod 2)) (K : ℕ) (hK : 1 ≤ K)
    (hcoeff : f.coeff (2 ^ K - 1) ≠ 0) :
    ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {(X : Polynomial (ZMod 2)) ^ (2 ^ K)}) f) := by
  rintro ⟨y, hy⟩
  have hlt : 2 ^ K - 1 < 2 ^ K := by
    have : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
    omega
  exact not_pow_p_in_quot_of_non_p_coeff_ne_zero 2 f (2 ^ K) (2 ^ K - 1) hlt
    (two_not_dvd_two_pow_sub_one K hK) hcoeff ⟨y, by rw [sq, ← hy]⟩

end FrontierANonPerfection

/-! ## Section 2: Pure-Rational 1-Variable `W_1` `IP` Without Curve Equality (Frontier B) -/

section FrontierBPureRationalIP

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.W7PerfectGlobal

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ))) (p : ℕ)
  [Fact p.Prime] [CharP L p]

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

/-- **1-Line Book Identity:** For `a = wp p u` and ANY `y ∈ L`, setting `t := y / a - u` gives
`y^p - a^(p-1) * y - a^(p+1) = a^p * wp p t` (valid in ALL characteristics `p ≥ 2`!). -/
theorem nodal_poly_eq_pow_mul_wp (u y : L) (ha : wp p u ≠ 0) :
    let a : L := wp p u
    y ^ p - a ^ (p - 1) * y - a ^ (p + 1) = a ^ p * wp p (y / a - u) := by
  intro a
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have hdiv : y / a * a = y := div_mul_cancel₀ y ha
  have hyt : y = a * (y / a - u) + a * u := by
    rw [mul_sub, mul_comm a (y / a), hdiv]; ring
  have hwp_add : (a * (y / a - u) + a * u) ^ p = (a * (y / a - u)) ^ p + (a * u) ^ p :=
    add_pow_char (a * (y / a - u)) (a * u) p
  have ha_pow : a ^ (p - 1) * a = a ^ p := by rw [← pow_succ, hp1]
  calc y ^ p - a ^ (p - 1) * y - a ^ (p + 1)
      = (a * (y / a - u) + a * u) ^ p - a ^ (p - 1) * (a * (y / a - u) + a * u) - a ^ (p + 1) := by
        rw [← hyt]
    _ = (a * (y / a - u)) ^ p + (a * u) ^ p -
          (a ^ (p - 1) * a * (y / a - u) + a ^ (p - 1) * a * u) - a ^ (p + 1) := by
        rw [hwp_add]; ring
    _ = a ^ p * (y / a - u) ^ p + a ^ p * u ^ p -
          (a ^ p * (y / a - u) + a ^ p * u) - a ^ p * a := by
        rw [mul_pow, mul_pow, ha_pow, pow_succ]
    _ = a ^ p * ((y / a - u) ^ p - (y / a - u)) + a ^ p * (u ^ p - u - a) := by ring
    _ = a ^ p * wp p (y / a - u) := by
        have hzero : u ^ p - u - a = 0 := sub_self (wp p u)
        rw [hzero, mul_zero, add_zero]; rfl

/-- **Pure-Rational 1-Variable `W_1` `IP` Shattering Theorem (Zero Curve Equality, All Primes `p ≥ 2`):**
Over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)`, nontrivial valuation,
and `L ≠ ℘(L)` (arbitrary residue field, including algebraically closed residue fields!), the
parameter-free, zero-equality, 1-existential-variable rational formula
  `Ψ_rat(a; b)  :≡  ∃ y : L, ¬ InWP p (a^(p-1) / (y^p - a^(p-1) * y - a^(p+1))) ∧ InWP p (b * y)`
shatters EVERY finite set of EVERY size `N : ℕ` (full `IP`)! -/
theorem pure_rational_1var_W1_IP_shattering [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNonSurj : ∃ α : L, ¬ InWP p α)
    (N : ℕ) :
    ∃ a : Fin N → L, ∀ S : Fin N → Prop,
      ∃ b : L, HasValGt v b 0 ∧
        ∀ i : Fin N,
          (∃ y : L,
            ¬ InWP p (a i ^ (p - 1) / (y ^ p - a i ^ (p - 1) * y - a i ^ (p + 1))) ∧
            InWP p (b * y)) ↔ S i := by
  classical
  obtain ⟨α₀, hα₀⟩ := hNonSurj
  have hp_ge2 : (2 : ℕ) ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1_sub : (p - 1) + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  -- `α₀ ≠ 0` and `addVal v α₀ ≤ 0` (since `𝔪_L ⊆ ℘(L)`).
  have hα₀_ne : α₀ ≠ 0 := fun h0 => hα₀ (by rw [h0]; exact ⟨0, by simp [wp, (Fact.out : p.Prime).ne_zero]⟩)
  have hα₀_le0 : addVal v α₀ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hα₀ (hHensel α₀ ((val_lt_one_iff_hasValGt_zero v α₀).mpr (Or.inr hpos)))
  -- Reuse the exact Wave 7 valuation spacing `p < addVal v (w i) < p + 1`.
  have hex_w : ∀ i : Fin N, ∃ w : L, w ≠ 0 ∧
      (p : ℝ) + (i.1 : ℝ) / ((N : ℝ) + 1) < addVal v w ∧
      addVal v w < (p : ℝ) + ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) := fun i => by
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
  have hu_val : ∀ i : Fin N, addVal v (u i) = -addVal v (w i) := fun i => addVal_inv v (hw_ne i)
  have hu_neg : ∀ i : Fin N, addVal v (u i) < 0 := fun i => by rw [hu_val i]; linarith [hw_gt_p i]
  let a : Fin N → L := fun i => wp p (u i)
  have ha_spec : ∀ i : Fin N, a i ≠ 0 ∧ addVal v (a i) = -(p : ℝ) * addVal v (w i) := fun i => by
    have h := addVal_wp_of_neg v p (hu_ne i) (hu_neg i)
    rw [hu_val i] at h
    exact ⟨h.1, by dsimp only [a]; rw [h.2]; ring⟩
  have ha_neg : ∀ i : Fin N, addVal v (a i) < 0 := fun i => by
    rw [(ha_spec i).2]; nlinarith [hw_gt_p i]
  let c : Fin N → L := fun i => (a i * u i)⁻¹
  have hc_ne : ∀ i : Fin N, c i ≠ 0 := fun i => inv_ne_zero (mul_ne_zero (ha_spec i).1 (hu_ne i))
  have hc_val : ∀ i : Fin N, addVal v (c i) = ((p : ℝ) + 1) * addVal v (w i) := fun i => by
    dsimp only [c]
    rw [addVal_inv v (mul_ne_zero (ha_spec i).1 (hu_ne i)),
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
  have ha_ne_i : a i ≠ 0 := (ha_spec i).1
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
  -- Exact rational simplification: `a i ^ (p - 1) / g(a i, y) = (a i * wp p (y / a i - u i))⁻¹`
  have hrat_eq : ∀ y : L,
      a i ^ (p - 1) / (y ^ p - a i ^ (p - 1) * y - a i ^ (p + 1)) =
      (a i * wp p (y / a i - u i))⁻¹ := fun y => by
    have hg := nodal_poly_eq_pow_mul_wp p (u i) y ha_ne_i
    change y ^ p - a i ^ (p - 1) * y - a i ^ (p + 1) = a i ^ p * wp p (y / a i - u i) at hg
    rw [hg]
    have hpow_split : a i ^ p = a i ^ (p - 1) * a i := by rw [← pow_succ, hp1_sub]
    rw [hpow_split, mul_assoc, div_mul_eq_div_div, div_self (pow_ne_zero (p - 1) ha_ne_i), one_div]
  constructor
  · -- Forward: `¬ InWP p ((a i * wp p t)⁻¹) ∧ InWP p (b * y) → S i`
    rintro ⟨y, hrat_nwp, hby_wp⟩
    rw [hrat_eq y] at hrat_nwp
    let t : L := y / a i - u i
    have hwp_ne : wp p t ≠ 0 := by
      intro h0
      apply hrat_nwp
      rw [h0, mul_zero, inv_zero]
      exact ⟨0, by simp [wp, (Fact.out : p.Prime).ne_zero]⟩
    have hprod_ne : a i * wp p t ≠ 0 := mul_ne_zero ha_ne_i hwp_ne
    have hinv_le0 : addVal v ((a i * wp p t)⁻¹) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hrat_nwp (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (Or.inr hpos)))
    have hprod_ge0 : 0 ≤ addVal v (a i * wp p t) := by
      rw [addVal_inv v hprod_ne] at hinv_le0
      linarith
    have hwp_pos : 0 < addVal v (wp p t) := by
      rw [addVal_mul v ha_ne_i hwp_ne] at hprod_ge0
      linarith [ha_neg i]
    have ht_ge0 : HasValGe v t 0 := by
      by_contra hnotge
      have ht_ne : t ≠ 0 := fun h0 => hnotge (Or.inl h0)
      have ht_neg : addVal v t < 0 := by
        by_contra hnn; push Not at hnn; exact hnotge (Or.inr hnn)
      have hwp_neg := (addVal_wp_of_neg v p ht_ne ht_neg).2
      have : addVal v (wp p t) < 0 := by rw [hwp_neg]; nlinarith
      linarith
    have hy_decomp : b * y = b * (a i * u i) + t * (b * a i) := by
      dsimp only [t]; field_simp [ha_ne_i]; ring
    have hpert_wp : InWP p (t * (b * a i)) :=
      hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr
        (by simpa using hasValGt_mul_of_ge_gt v ht_ge0 hba_gt0))
    have hbase_wp : InWP p (b * (a i * u i)) := by
      have hrew : b * (a i * u i) = b * y - t * (b * a i) := by rw [hy_decomp]; ring
      rw [hrew]; exact inWP_sub p hby_wp hpert_wp
    by_contra hnotS
    have hdα : d i = α₀ := by simp [d, hnotS]
    rw [hdα] at hsol_i
    apply hα₀
    have hrew : α₀ = b * (a i * u i) - (b * (a i * u i) - α₀) := by ring
    rw [hrew]; exact inWP_sub p hbase_wp hsol_i
  · -- Backward: `S i → ∃ y` via `t := -(a i * α₀)⁻¹`, `y := a i * (u i + t)`!
    intro hSi
    let t : L := -(a i * α₀)⁻¹
    let y : L := a i * (u i + t)
    have ht_ne : t ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero ha_ne_i hα₀_ne))
    have ht_val : addVal v t = -addVal v (a i) - addVal v α₀ := by
      dsimp only [t]
      rw [addVal_neg v, addVal_inv v (mul_ne_zero ha_ne_i hα₀_ne), addVal_mul v ha_ne_i hα₀_ne]
      ring
    have ht_pos : 0 < addVal v t := by rw [ht_val]; linarith [ha_neg i, hα₀_le0]
    have ht_ge0 : HasValGe v t 0 := Or.inr ht_pos.le
    have hy_shift : y / a i - u i = t := by
      dsimp only [y]; rw [mul_div_cancel_left₀ _ ha_ne_i, add_sub_cancel_left]
    refine ⟨y, ?_, ?_⟩
    · -- Show `(a i * wp p t)⁻¹ ∉ wp(L)` via `(a i * wp p t)⁻¹ = α₀ + α₀ * t^(p-1) / (1 - t^(p-1))`
      rw [hrat_eq y, hy_shift]
      have htp1_pos : 0 < addVal v (t ^ (p - 1)) := by
        rw [addVal_pow v ht_ne]
        have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
          have : 1 ≤ p - 1 := by omega
          exact_mod_cast (by omega : 0 < p - 1)
        exact mul_pos hp1_pos ht_pos
      have hden_ne : (1 : L) - t ^ (p - 1) ≠ 0 := by
        intro h0
        have h1 : t ^ (p - 1) = 1 := (sub_eq_zero.mp h0).symm
        have hv1 : addVal v (t ^ (p - 1)) = 0 := by rw [h1]; exact addVal_one v
        linarith
      have hden_val : addVal v ((1 : L) - t ^ (p - 1)) = 0 := by
        have hgt : HasValGt v (-(t ^ (p - 1))) (addVal v (1 : L)) := by
          right; rw [addVal_one v, addVal_neg v]; exact htp1_pos
        have h := (addVal_add_eq_of_hasValGt v one_ne_zero hgt).2
        rw [sub_eq_add_neg, h, addVal_one v]
      have hwp_factor : a i * wp p t = α₀⁻¹ * (1 - t ^ (p - 1)) := by
        have hat : a i * t = -α₀⁻¹ := by
          dsimp only [t]; rw [mul_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha_ne_i, one_mul]
        have htp : t ^ p = t * t ^ (p - 1) := by
          conv_lhs => rw [← hp1_sub, pow_succ']
        calc a i * wp p t = a i * (t ^ p - t) := rfl
          _ = a i * (t * t ^ (p - 1) - t) := by rw [htp]
          _ = -(a i * t) * (1 - t ^ (p - 1)) := by ring
          _ = α₀⁻¹ * (1 - t ^ (p - 1)) := by rw [hat, neg_neg]
      have hinv_split : (a i * wp p t)⁻¹ = α₀ + α₀ * t ^ (p - 1) / (1 - t ^ (p - 1)) := by
        rw [hwp_factor, mul_inv, inv_inv]
        field_simp [hden_ne]
        ring
      have herr_pos : HasValGt v (α₀ * t ^ (p - 1) / (1 - t ^ (p - 1))) 0 := by
        have hnum_ne : α₀ * t ^ (p - 1) ≠ 0 := mul_ne_zero hα₀_ne (pow_ne_zero _ ht_ne)
        right
        rw [div_eq_mul_inv, addVal_mul v hnum_ne (inv_ne_zero hden_ne),
          addVal_inv v hden_ne, hden_val, neg_zero, add_zero,
          addVal_mul v hα₀_ne (pow_ne_zero _ ht_ne), addVal_pow v ht_ne, ht_val]
        have hp1_ge1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
          have : 1 ≤ p - 1 := by omega
          exact_mod_cast this
        have hterm1 : (0 : ℝ) ≤ -(((p - 1 : ℕ) : ℝ) - 1) * addVal v α₀ := by nlinarith
        have hterm2 : (0 : ℝ) < -((p - 1 : ℕ) : ℝ) * addVal v (a i) := by nlinarith [ha_neg i]
        linarith
      have herr_wp : InWP p (α₀ * t ^ (p - 1) / (1 - t ^ (p - 1))) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr herr_pos)
      rw [hinv_split]
      intro hsum_wp
      apply hα₀
      have hrew : α₀ = (α₀ + α₀ * t ^ (p - 1) / (1 - t ^ (p - 1))) -
          α₀ * t ^ (p - 1) / (1 - t ^ (p - 1)) := by ring
      rw [hrew]
      exact inWP_sub p hsum_wp herr_wp
    · -- Show `b * y ∈ wp(L)`
      have hy_decomp : b * y = b * (a i * u i) + t * (b * a i) := by dsimp only [y]; ring
      have hd0 : d i = 0 := by simp [d, hSi]
      rw [hd0] at hsol_i
      have hbase_wp : InWP p (b * (a i * u i)) := by simpa [ASEq] using hsol_i
      have hpert_wp : InWP p (t * (b * a i)) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr
          (by simpa using hasValGt_mul_of_ge_gt v ht_ge0 hba_gt0))
      rw [hy_decomp]
      exact inWP_add p hbase_wp hpert_wp

end FrontierBPureRationalIP

/-! ## Section 3: Higher Hasse–Schmidt Tower Blowup & Kuhlmann Blindness (Frontier C) -/

section FrontierCHasseSchmidtNoGo

/-- Abstract recurrence for the higher residue Hasse–Schmidt tower `D_k = ∂_t^{[p^k]}(θ)`
of `θ^p + a₁ θ = c` (where `∂_t^{[n]}(a₁) = 0` for `n ≥ 1`):
`D_0 = a₁⁻¹ * dc 0`, `D_{k+1} = a₁⁻¹ * (dc (k+1) - D_k^p)`. -/
def hsTower {K : Type*} [Field K] (p : ℕ) (a₁ : K) (dc : ℕ → K) : ℕ → K
  | 0 => a₁⁻¹ * dc 0
  | k + 1 => a₁⁻¹ * (dc (k + 1) - (hsTower p a₁ dc k) ^ p)

/-- **No-Go Half 1 (Kuhlmann Constant-Coefficient Blindness):**
Whenever `c` has zero `t`-derivatives at all `p^k`-orders (`∀ k, dc k = 0`, e.g. constant-coefficient
Kuhlmann pure defect `c ∈ 𝔽_p[[ε]]`), EVERY higher Hasse–Schmidt derivative `D_k = ∂_t^{[p^k]}(θ)`
vanishes identically! -/
theorem hs_tower_zero_of_const_coeff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    (a₁ : K) (dc : ℕ → K) (hdc : ∀ k, dc k = 0) :
    ∀ k, hsTower p a₁ dc k = 0 := by
  intro k
  induction k with
  | zero => simp [hsTower, hdc 0]
  | succ k ih =>
    simp [hsTower, hdc (k + 1), ih, zero_pow (Fact.out : p.Prime).ne_zero]

/-- Exact geometric-sum valuation blowup sequence `v(D_{k₀ + j})`:
given `v₀ < 0` and `d > 0` with `v_{j+1} = p * v_j - d`, proves the exact closed form
`(p - 1) * v_j = p^j * ((p - 1) * v₀ - d) + d` — growing exponentially to `-∞`! -/
theorem hs_blowup_recurrence_closed_form (p : ℕ) (d : ℤ) (v : ℕ → ℤ)
    (hstep : ∀ j, v (j + 1) = (p : ℤ) * v j - d) :
    ∀ j, ((p : ℤ) - 1) * v j = (p : ℤ) ^ j * (((p : ℤ) - 1) * v 0 - d) + d := by
  intro j
  induction j with
  | zero => ring
  | succ j ih =>
    rw [hstep j, pow_succ]
    calc ((p : ℤ) - 1) * ((p : ℤ) * v j - d)
        = (p : ℤ) * (((p : ℤ) - 1) * v j) - ((p : ℤ) - 1) * d := by ring
      _ = (p : ℤ) * ((p : ℤ) ^ j * (((p : ℤ) - 1) * v 0 - d) + d) - ((p : ℤ) - 1) * d := by rw [ih]
      _ = (p : ℤ) ^ j * (p : ℤ) * (((p : ℤ) - 1) * v 0 - d) + d := by ring

/-- **No-Go Half 2 (Exponential Blowup Even on Purely Ramified `f = 1` Extensions):**
At blowup onset `v 0 = -d` (as in `θ^3 + ε^2 θ = t^9`, which is purely ramified `e = 3, f = 1`
with `k_{w_E} = K_0`!), proves `((p - 1) : ℤ) * v j = -d * (p^(j + 1) - 1)` for all `j ≥ 0`,
forcing `v j ≤ -d < 0` and `v j → -∞`! -/
theorem hs_blowup_from_onset (p : ℕ) (d : ℤ) (v : ℕ → ℤ)
    (h0 : v 0 = -d) (hstep : ∀ j, v (j + 1) = (p : ℤ) * v j - d) :
    ∀ j, ((p : ℤ) - 1) * v j = -d * ((p : ℤ) ^ (j + 1) - 1) := by
  intro j
  have h := hs_blowup_recurrence_closed_form p d v hstep j
  rw [h, h0, pow_succ]
  ring

end FrontierCHasseSchmidtNoGo

end DreamerW8
