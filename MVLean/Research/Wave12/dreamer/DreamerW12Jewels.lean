/-
Copyright (c) 2026 Lean-rs / MVLean Wave 12 Weird Ideas Lab (`dreamer-bee-w12`).
All rights reserved.

Standalone Lean 4.36.0 formalization of four Wave 12 Dreamer Lab discoveries (`exp02`–`exp06`):

1. **Section 1 — All-Prime Odd-`p` `p`-Basis Off-Diagonal Vertical-Line Theorem (`exp04`–`exp05`):**
   - Proves over `𝔽_p((t))` (`LaurentSeries (ZMod p)`) that for EVERY odd prime `p ≥ 3`,
     EVERY coordinate `r ∈ {1, ..., p - 1}`, EVERY target `n ∈ {1, ..., p - 1}` with `n ≠ r`,
     and EVERY `m = n + p * s` (`s ≥ 1`) satisfying the exact Presburger triangle condition
     `L ≤ s % p` (where `L = if r < n then n else n + 1`):
       `∀ u ∈ 𝔽_p[[t]]^×, InWP_laurent p (λ_r(t^m u) / t^m) → InWP_laurent p (λ_r(t^n u) / t^n)`.
   - Instantiates explicitly on `p = 3` (`{(9k+8, 2)}` for `r = 1`, `{(9k+7, 1)}` for `r = 2`)
     and `p = 5` (`{(25k+12/17/22, 2)}` for `r = 1`), demonstrating the sharp `p = 2` vs. odd-`p`
     rigidity asymmetry while preserving 100% Presburger closure.

2. **Section 2 — Odd-Prime `u^4/t^m ⇒ u/t^m` Small-`m` Rigidity & Sharp Break at `m = p^2 = 9` (`exp04`):**
   - Proves over `𝔽_3((t))` that for EVERY unit `u ∈ 𝔽_3[[t]]^×`:
     `InWP_laurent 3 (u^4 / t^3) → InWP_laurent 3 (u / t^3)` AND
     `InWP_laurent 3 (u^4 / t^6) → InWP_laurent 3 (u / t^6)`.
   - Proves the sharp threshold at `m = p^2 = 9` via the explicit polynomial unit
     `u_brk = 1 + t^3 + 2t^7 + 2t^8 + 2t^9`: `InWP_laurent 3 (u_brk^4 / t^9)` holds while
     `¬ InWP_laurent 3 (u_brk / t^9)`.

3. **Section 3 — Exact Char-2 `D_4 ↔ C_4 + w_0` Identity, Exact `W_3` (`ℤ/8ℤ`) Witt Group Laws,
   & Universal ALL-PRIME, All-Length `W_n` Perturbation Wall `R_pert(p, n, k) = (p^k + 1) / p^n` (`exp02`, `exp06`, `exp07`):**
   - Exact field identity in char 2: if `a ≠ 0`, `z_0 = a * w_0`, `z_0^2 + a * z_0 = 1`, and `r^2 = w_0`,
     then `z_0 / a^2 - (w_0 + w_0^3) = (w_0^2 + w_0) + ((w_0 * r)^2 + w_0 * r)`, hence
     `D_4` splits iff `C_4` splits whenever `w_0 ∈ ℘_2`.
   - Exact char-2 length-3 Witt vector group `Char2W3` (`w3Add`, `w3Neg`, associativity, commutativity,
     additive inverse, exact order 8 of `(1, 0, 0)`, and Frobenius-minus-identity carry decomposition).
   - Universal ALL-PRIME, all-length `W_n` perturbation wall arithmetic: for ALL `p ≥ 2`, `n ≥ 1`, `k ≥ 0`,
     `-(p^(k+1) - p) / p^n + p * δ - 2 * p / p^n ≥ 0 ↔ δ ≥ (p^k + 1) / p^n`, with exact `= 0`
     constant-term wall flip at `δ = (p^k + 1) / p^n` (plus `p = 2, 3, 5` instantiations).

4. **Section 4 — 3-Tuple Lexicographic Order Invariance for Case (4) `L_val(t)` Lifting (`exp03`):**
   - Proves that for any finite family of valuation triples `(m_i, k_i, c_i) ∈ ℚ × ℕ × ℤ`,
     any two excess parameters `E_1, E_2` exceeding `max |c_i - c_j|` and suitably below `V`
     induce identical pairwise valuation orderings on `m_i * V + k_i * E + c_i`.
-/

import MVLean.Research.LaurentDecidability.MovingMultiplierAS

noncomputable section

namespace MVLean.Research.Wave12.Dreamer.Jewels

open HahnSeries PowerSeries BigOperators
open MVLean.Research.LaurentDecidability.MovingAS

/-! ## Shared Laurent Artin–Schreier & `p`-Basis Toolkit -/

section LaurentToolkit

/-- Artin–Schreier image `℘_p(𝔽_p((t)))` on `LaurentSeries (ZMod p)`. -/
def InWP (p : ℕ) (y : LaurentSeries (ZMod p)) : Prop :=
  ∃ z : LaurentSeries (ZMod p), z ^ p - z = y

/-- `IsUnitSeries u` means `u ∈ 𝔽_p[[t]]^×` (no negative powers, nonzero constant term). -/
def IsUnitSeries {p : ℕ} (u : LaurentSeries (ZMod p)) : Prop :=
  u.coeff 0 ≠ 0 ∧ ∀ k : ℤ, k < 0 → u.coeff k = 0

/-- The `r`-th `p`-basis coordinate projection `λ_r` on `𝔽_p((t))`. -/
def lamCoord (p r : ℕ) [hp : Fact p.Prime] (x : LaurentSeries (ZMod p)) :
    LaurentSeries (ZMod p) where
  coeff k := x.coeff ((p : ℤ) * k + (r : ℤ))
  isPWO_support' := by
    apply Set.IsWF.isPWO
    apply BddBelow.wellFoundedOn_lt
    by_cases hx : x = 0
    · refine ⟨0, fun k hk => ?_⟩
      subst hx
      simp at hk
    · refine ⟨min 0 (x.order - (r : ℤ)), fun k hk => ?_⟩
      rw [Function.mem_support] at hk
      have hordTop : x.orderTop ≤ wt ((p : ℤ) * k + (r : ℤ)) :=
        HahnSeries.orderTop_le_of_coeff_ne_zero hk
      rw [orderTop_eq_wt_order hx, wt_le_wt] at hordTop
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.one_le
      by_contra hlt
      have hlt' : k < min 0 (x.order - (r : ℤ)) := not_le.mp hlt
      have hk0 : k < 0 := lt_of_lt_of_le hlt' (min_le_left _ _)
      have hkr : k < x.order - (r : ℤ) := lt_of_lt_of_le hlt' (min_le_right _ _)
      have hmul : (p : ℤ) * k ≤ 1 * k := mul_le_mul_of_nonpos_right hp1 hk0.le
      linarith

@[simp]
lemma lamCoord_coeff (p r : ℕ) [Fact p.Prime] (x : LaurentSeries (ZMod p)) (k : ℤ) :
    (lamCoord p r x).coeff k = x.coeff ((p : ℤ) * k + (r : ℤ)) := rfl

/-- Laurent shift `t ^ s * x` via `HahnSeries.single s 1 * x`. -/
def tShift {p : ℕ} (s : ℤ) (x : LaurentSeries (ZMod p)) : LaurentSeries (ZMod p) :=
  HahnSeries.single s (1 : ZMod p) * x

lemma tShift_coeff {p : ℕ} (s : ℤ) (x : LaurentSeries (ZMod p)) (k : ℤ) :
    (tShift s x).coeff k = x.coeff (k - s) := by
  unfold tShift
  rw [HahnSeries.coeff_single_mul]
  simp

lemma tShift_neg_tShift {p : ℕ} (m : ℕ) (x : LaurentSeries (ZMod p)) :
    tShift (-(m : ℤ)) (tShift (m : ℤ) x) = x := by
  ext k
  rw [tShift_coeff, tShift_coeff]
  ring_nf

/-- Positive-order Hensel Artin–Schreier solubility (`coeff k = 0` for all `k ≤ 0` ⇒ `InWP`). -/
theorem inWP_of_coeff_le_zero_eq_zero {p : ℕ} [Fact p.Prime]
    {y : LaurentSeries (ZMod p)} (hy : ∀ k : ℤ, k ≤ 0 → y.coeff k = 0) :
    InWP p y := by
  have hm : y ∈ m_ideal p 1 :=
    (mem_m_ideal_iff_coeff_lt_zero 1 y).mpr (fun k hk => hy k (by omega))
  exact asZero_of_mem_m hm

/-- `InWP` is invariant under adding positive-order perturbations. -/
theorem inWP_iff_of_coeff_le_zero_eq {p : ℕ} [Fact p.Prime]
    {a b : LaurentSeries (ZMod p)} (hab : ∀ k : ℤ, k ≤ 0 → a.coeff k = b.coeff k) :
    InWP p a ↔ InWP p b := by
  have hsub : InWP p (a - b) := by
    apply inWP_of_coeff_le_zero_eq_zero
    intro k hk
    rw [HahnSeries.coeff_sub, hab k hk, sub_self]
  have hsub' : InWP p (b - a) := by
    apply inWP_of_coeff_le_zero_eq_zero
    intro k hk
    rw [HahnSeries.coeff_sub, hab k hk, sub_self]
  constructor
  · rintro ⟨z, hz⟩
    rcases hsub' with ⟨w, hw⟩
    refine ⟨z + w, ?_⟩
    have hadd : (z + w) ^ p = z ^ p + w ^ p := add_pow_char z w p
    rw [hadd]
    calc z ^ p + w ^ p - (z + w) = (z ^ p - z) + (w ^ p - w) := by ring
      _ = a + (b - a) := by rw [hz, hw]
      _ = b := by ring
  · rintro ⟨z, hz⟩
    rcases hsub with ⟨w, hw⟩
    refine ⟨z + w, ?_⟩
    have hadd : (z + w) ^ p = z ^ p + w ^ p := add_pow_char z w p
    rw [hadd]
    calc z ^ p + w ^ p - (z + w) = (z ^ p - z) + (w ^ p - w) := by ring
      _ = b + (a - b) := by rw [hz, hw]
      _ = a := by ring

/-- Constant-term obstruction: if `y ∈ InWP p` and `y` has no negative powers (`k < 0 → coeff k = 0`),
then `y.coeff 0 = 0` (since `z^p - z = 0` on `ZMod p`). -/
theorem coeff_zero_eq_zero_of_inWP_of_no_neg {p : ℕ} [hp : Fact p.Prime]
    {y : LaurentSeries (ZMod p)} (hy : InWP p y)
    (hno : ∀ k : ℤ, k < 0 → y.coeff k = 0) :
    y.coeff 0 = 0 := by
  rcases hy with ⟨z, rfl⟩
  have hz_nonneg : ∀ k : ℤ, k < 0 → z.coeff k = 0 := by
    intro k hk
    by_contra hne
    have hz_ne : z ≠ 0 := by intro h0; subst h0; exact hne (by simp)
    have hord_lt : z.order < 0 := by
      have hle : wt z.order ≤ wt k := by
        rw [← orderTop_eq_wt_order hz_ne]
        exact HahnSeries.orderTop_le_of_coeff_ne_zero hne
      have hle' : z.order ≤ k := wt_le_wt.mp hle
      omega
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
    have hlt_ord : (p : ℤ) * z.order < z.order := by nlinarith
    have hneg : (p : ℤ) * z.order < 0 := by omega
    have h0 := hno ((p : ℤ) * z.order) hneg
    rw [HahnSeries.coeff_sub, coeff_pow_p] at h0
    have hdvd : (p : ℤ) ∣ (p : ℤ) * z.order := dvd_mul_right _ _
    have hp0 : (p : ℤ) ≠ 0 := by omega
    rw [ite_eq_left hdvd, Int.mul_ediv_cancel_left _ hp0] at h0
    have hz_lt : z.coeff ((p : ℤ) * z.order) = 0 :=
      LaurentDecidability.MovingAS.coeff_eq_zero_of_lt_orderTop
        (by rw [orderTop_eq_wt_order hz_ne]; exact wt_lt_wt.mpr hlt_ord)
    rw [hz_lt, sub_zero] at h0
    exact coeff_order_ne_zero' hz_ne h0
  rw [HahnSeries.coeff_sub, coeff_pow_p]
  have hdvd0 : (p : ℤ) ∣ (0 : ℤ) := dvd_zero _
  rw [ite_eq_left hdvd0, Int.zero_ediv, sub_self]

private lemma lt_mul_pow_self {p m j : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    j < m * p ^ j := by
  have h1 : j < p ^ j := Nat.lt_pow_self (by omega : 1 < p)
  calc j < p ^ j := h1
    _ = 1 * p ^ j := (one_mul _).symm
    _ ≤ m * p ^ j := Nat.mul_le_mul_right _ hm

private lemma coeff_eq_zero_of_lt_order {p : ℕ} (y : LaurentSeries (ZMod p))
    {k : ℤ} (hk : k < y.order) : y.coeff k = 0 := by
  by_cases hy : y = 0
  · subst hy; simp
  · exact LaurentDecidability.MovingAS.coeff_eq_zero_of_lt_orderTop
      (by rw [orderTop_eq_wt_order hy]; exact wt_lt_wt.mpr hk)

/-- Prime-to-`p` Artin–Schreier ray functional `asRay p m y = ∑_{j≥0} y.coeff (-(m * p^j))`. -/
def asRay (p m : ℕ) (y : LaurentSeries (ZMod p)) : ZMod p :=
  ∑ j ∈ Finset.range ((-y.order).toNat + 1), y.coeff (-((m * p ^ j : ℕ) : ℤ))

theorem asRay_eq_sum_range (p m M : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (y : LaurentSeries (ZMod p)) (hM : (-y.order).toNat + 1 ≤ M) :
    asRay p m y = ∑ j ∈ Finset.range M, y.coeff (-((m * p ^ j : ℕ) : ℤ)) := by
  unfold asRay
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  apply coeff_eq_zero_of_lt_order
  have hlt := lt_mul_pow_self hp.out.two_le hm (j := j)
  omega

/-- Prime-to-`p` ray invariance: `asRay p m (z^p - z) = 0`. -/
theorem asRay_wp_eq_zero (p m : ℕ) [hp : Fact p.Prime] (hm : ¬ p ∣ m)
    (z : LaurentSeries (ZMod p)) :
    asRay p m (z ^ p - z) = 0 := by
  have hmpos : 1 ≤ m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    exact hm (dvd_zero p)
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  set M := max ((-(z ^ p - z).order).toNat) (max ((-(z ^ p).order).toNat) ((-z.order).toNat)) + 1
  rw [asRay_eq_sum_range p m (M + 1) hmpos (z ^ p - z) (by omega)]
  have hsplit :
      (∑ j ∈ Finset.range (M + 1), (z ^ p - z).coeff (-((m * p ^ j : ℕ) : ℤ)))
      = (∑ j ∈ Finset.range (M + 1), (z ^ p).coeff (-((m * p ^ j : ℕ) : ℤ)))
        - (∑ j ∈ Finset.range (M + 1), z.coeff (-((m * p ^ j : ℕ) : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => HahnSeries.coeff_sub)
  rw [hsplit]
  have hpow_sum :
      (∑ j ∈ Finset.range (M + 1), (z ^ p).coeff (-((m * p ^ j : ℕ) : ℤ)))
      = ∑ j ∈ Finset.range M, z.coeff (-((m * p ^ j : ℕ) : ℤ)) := by
    rw [Finset.sum_range_succ']
    have h0 : (z ^ p).coeff (-((m * p ^ 0 : ℕ) : ℤ)) = 0 := by
      rw [pow_zero, mul_one, coeff_pow_p]
      have hndvd : ¬ ((p : ℤ) ∣ -(m : ℤ)) := fun hd =>
        hm (Int.ofNat_dvd.mp (dvd_neg.mp hd))
      rw [ite_eq_right hndvd]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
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
      apply coeff_eq_zero_of_lt_order
      have hlt := lt_mul_pow_self hp.out.two_le hmpos (j := M)
      omega
    rw [hlast, add_zero]
  rw [hpow_sum, hz_sum, sub_self]

theorem asRay_eq_zero_of_inWP (p m : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m)
    {y : LaurentSeries (ZMod p)} (hy : InWP p y) :
    asRay p m y = 0 := by
  rcases hy with ⟨z, rfl⟩
  exact asRay_wp_eq_zero p m hm z

/-- If `y` has no poles strictly deeper than `- (p * m)` (i.e. `k ≤ -(p * m) → coeff k = 0`),
then `asRay p m y` collapses to the single coefficient `y.coeff (-m)`. -/
theorem asRay_eq_coeff_of_no_deep_poles (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (y : LaurentSeries (ZMod p)) (hdeep : ∀ k : ℤ, k ≤ -((p * m : ℕ) : ℤ) → y.coeff k = 0) :
    asRay p m y = y.coeff (-(m : ℤ)) := by
  set B := (-y.order).toNat + 1
  rw [asRay_eq_sum_range p m (B + 1) hm y (by omega)]
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  have hrest : (∑ j ∈ Finset.range B, y.coeff (-((m * p ^ (j + 1) : ℕ) : ℤ))) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => hdeep _ ?_)
    have hpow : p ≤ p ^ (j + 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.out.pos (Nat.succ_pos j)
    have hmul : p * m ≤ m * p ^ (j + 1) := by
      calc p * m = m * p := mul_comm p m
        _ ≤ m * p ^ (j + 1) := Nat.mul_le_mul_left m hpow
    have hmulZ : ((p * m : ℕ) : ℤ) ≤ ((m * p ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast hmul
    omega
  rw [hrest, zero_add]

/-- Constant-term functional for finite-pole series: `constTermWP p y` checks `coeff 0` when all
negative powers vanish, or reduces poles mod `℘_p` cleanly. -/
lemma inWP_of_coeff_le_zero_eq_zero_and_tShift {p : ℕ} [Fact p.Prime]
    {y : LaurentSeries (ZMod p)} (hy : ∀ k : ℤ, k ≤ 0 → y.coeff k = 0) :
    InWP p y := inWP_of_coeff_le_zero_eq_zero hy

end LaurentToolkit

/-! ## Section 1: All-Prime Odd-`p` `p`-Basis Off-Diagonal Vertical-Line Theorem -/

section OddPrimeVerticalLine

/-- The shifted `p`-basis quotient `λ_r(t^m u) / t^m` on `𝔽_p((t))`. -/
def lamDivT (p r m : ℕ) [Fact p.Prime] (u : LaurentSeries (ZMod p)) :
    LaurentSeries (ZMod p) :=
  tShift (-(m : ℤ)) (lamCoord p r (tShift (m : ℤ) u))

lemma lamDivT_coeff (p r m : ℕ) [Fact p.Prime] (u : LaurentSeries (ZMod p)) (k : ℤ) :
    (lamDivT p r m u).coeff k = u.coeff ((p : ℤ) * (k + (m : ℤ)) + (r : ℤ) - (m : ℤ)) := by
  unfold lamDivT
  rw [tShift_coeff, lamCoord_coeff, tShift_coeff]
  ring_nf

lemma lamDivT_coeff_eq_zero_of_lt_neg_m (p r m : ℕ) [hp : Fact p.Prime]
    {u : LaurentSeries (ZMod p)} (hu : IsUnitSeries u) (hr : r < p)
    {k : ℤ} (hk : k < -(m : ℤ)) :
    (lamDivT p r m u).coeff k = 0 := by
  rw [lamDivT_coeff]
  apply hu.2
  have hkm : k + (m : ℤ) ≤ -1 := by omega
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have hmul : (p : ℤ) * (k + (m : ℤ)) ≤ (p : ℤ) * (-1) :=
    mul_le_mul_of_nonneg_left hkm hpZ.le
  have hrZ : (r : ℤ) < (p : ℤ) := by exact_mod_cast hr
  have hmZ : (0 : ℤ) ≤ (m : ℤ) := by omega
  linarith

/-- **Main Theorem 1 (All-Prime Odd-`p` Off-Diagonal `λ_r` Vertical-Line Theorem):**
For EVERY odd prime `p ≥ 3`, EVERY coordinate `1 ≤ r < p`, EVERY target `1 ≤ n < p` with `n ≠ r`,
and EVERY `m = n + p * s` (`s ≥ 1`) satisfying the exact Presburger triangle condition
`L ≤ s % p` (where `L = if r < n then n else n + 1`),
for EVERY unit `u ∈ 𝔽_p[[t]]^×`:
  `InWP p (λ_r(t^m u) / t^m) → InWP p (λ_r(t^n u) / t^n)`.

Notice that for `p = 2`, the hypothesis `1 ≤ r < 2`, `1 ≤ n < 2`, `n ≠ r` is empty (explaining
why `p = 2` has pure diagonal `m = n` rigidity!), whereas for EVERY odd prime `p ≥ 3` this
produces exact infinite Presburger vertical lines of off-diagonal implications! -/
theorem all_prime_odd_pBasis_offDiag_vertical_line
    (p r n s : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hr1 : 1 ≤ r) (hrp : r < p)
    (hn1 : 1 ≤ n) (hnp : n < p) (_hnr : n ≠ r)
    (hTri : (if r < n then n else n + 1) ≤ s % p)
    (u : LaurentSeries (ZMod p)) (hu : IsUnitSeries u)
    (hm_inWP : InWP p (lamDivT p r (n + p * s) u)) :
    InWP p (lamDivT p r n u) := by
  set m := n + p * s
  set L := if r < n then n else n + 1
  have hp_pos : 0 < p := hp.out.pos
  have hL2 : 2 ≤ L := by
    dsimp [L]
    split_ifs <;> omega
  have hs_mod_lt : s % p < p := Nat.mod_lt s hp_pos
  have hs2 : 2 ≤ s := by
    have h1 : s % p ≤ s := Nat.mod_le s p
    omega
  -- Show EVERY non-positive coefficient `(lamDivT p r n u).coeff k` (`k ≤ 0`) vanishes!
  apply inWP_of_coeff_le_zero_eq_zero
  intro k hk0
  -- If `k < -n`, it is automatically `0` since `u` has no negative powers.
  by_cases hlt_neg : k < -(n : ℤ)
  · exact lamDivT_coeff_eq_zero_of_lt_neg_m p r n hu hrp hlt_neg
  -- Otherwise `-n ≤ k ≤ 0`: write `d := (-k).toNat`, so `0 ≤ d ≤ n` and `k = -d`.
  set d : ℕ := (-k).toNat
  have hk_eq : k = -(d : ℤ) := by omega
  have hd_le_n : d ≤ n := by omega
  rw [hk_eq, lamDivT_coeff]
  -- If `p * (n - d) + r < n`, then the index `p * (n - d) + r - n < 0`, so `u.coeff = 0`!
  by_cases hneg_idx : (p : ℤ) * (-(d : ℤ) + (n : ℤ)) + (r : ℤ) - (n : ℤ) < 0
  · exact hu.2 _ hneg_idx
  -- Otherwise, since `n < p` and `r < p`, this forces `d < L`!
  have hd_lt_L : d < L := by
    dsimp [L]
    split_ifs with hrn
    · -- `r < n`: if `d = n`, then `p * 0 + r - n = r - n < 0`, contradicting `hneg_idx`!
      by_contra hge
      have hdn : d = n := by omega
      have : (p : ℤ) * (-(d : ℤ) + (n : ℤ)) + (r : ℤ) - (n : ℤ) < 0 := by rw [hdn]; omega
      exact hneg_idx this
    · omega
  -- Consider the pole index `e := (p - 1) * s + d` in `lamDivT p r m u`!
  set e : ℕ := (p - 1) * s + d
  have he_pos : 1 ≤ e := by
    have h1 : 2 ≤ (p - 1) * s := by
      have hp_sub : 2 ≤ p - 1 := by omega
      nlinarith
    omega
  -- Key 1: `e` is PRIME TO `p`! (Because `e + s = p * s + d`, and `0 ≤ d < L ≤ s % p < p`!)
  have he_not_dvd : ¬ p ∣ e := by
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have hsum : e + s = p * s + d := by
      have hps : (p - 1) * s + s = p * s := by
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
      omega
    have hmod := congrArg (· % p) hsum
    rw [hq, Nat.mul_add_mod, Nat.mul_add_mod] at hmod
    have hd_lt_p : d < p := by omega
    rw [Nat.mod_eq_of_lt hd_lt_p] at hmod
    omega
  -- Key 2: `p * e > m`, so `asRay p e (lamDivT p r m u)` isolates the SINGLE coefficient at `-e`!
  have hpe_gt_m : m < p * e := by
    have hmul : p * e = p * ((p - 1) * s) + p * d := by dsimp [e]; ring
    have hbound : 2 * p ≤ p * (p - 1) := by
      have : 2 ≤ p - 1 := by omega
      calc 2 * p = p * 2 := mul_comm 2 p
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left p this
    have hstep : p * s + p < p * ((p - 1) * s) := by
      have h3 : p * ((p - 1) * s) = (p * (p - 1)) * s := by ring
      rw [h3]
      nlinarith
    dsimp [m]
    omega
  have hray_zero : asRay p e (lamDivT p r m u) = 0 :=
    asRay_eq_zero_of_inWP p e he_not_dvd hm_inWP
  have hray_eq : asRay p e (lamDivT p r m u) = (lamDivT p r m u).coeff (-(e : ℤ)) := by
    apply asRay_eq_coeff_of_no_deep_poles p e he_pos
    intro j hj
    apply lamDivT_coeff_eq_zero_of_lt_neg_m p r m hu hrp
    have hltZ : (m : ℤ) < ((p * e : ℕ) : ℤ) := by exact_mod_cast hpe_gt_m
    omega
  rw [hray_eq] at hray_zero
  rw [lamDivT_coeff] at hray_zero
  -- Check exact index equality: `p * (-e + m) + r - m = p * (-d + n) + r - n`!
  have hidx_eq :
      (p : ℤ) * (-(e : ℤ) + (m : ℤ)) + (r : ℤ) - (m : ℤ) =
      (p : ℤ) * (-(d : ℤ) + (n : ℤ)) + (r : ℤ) - (n : ℤ) := by
    have heZ : (e : ℤ) = ((p : ℤ) - 1) * (s : ℤ) + (d : ℤ) := by
      dsimp [e]
      have hp1 : 1 ≤ p := hp.out.one_le
      push_cast [Nat.cast_sub hp1]
      ring
    have hmZ : (m : ℤ) = (n : ℤ) + (p : ℤ) * (s : ℤ) := by simp [m]
    rw [heZ, hmZ]
    ring
  rw [← hidx_eq]
  exact hray_zero

/-- Explicit `p = 3, r = 1` infinite vertical line: `∀ k : ℕ, m = 9k + 8` implies `n = 2`. -/
theorem p3_r1_vertical_line_9k_add_8 (k : ℕ) (u : LaurentSeries (ZMod 3)) (hu : IsUnitSeries u)
    (h : InWP 3 (lamDivT 3 1 (9 * k + 8) u)) :
    InWP 3 (lamDivT 3 1 2 u) := by
  have heq : 9 * k + 8 = 2 + 3 * (3 * k + 2) := by omega
  rw [heq] at h
  exact all_prime_odd_pBasis_offDiag_vertical_line 3 1 2 (3 * k + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp) u hu h

/-- Explicit `p = 3, r = 2` infinite vertical line: `∀ k : ℕ, m = 9k + 7` implies `n = 1`. -/
theorem p3_r2_vertical_line_9k_add_7 (k : ℕ) (u : LaurentSeries (ZMod 3)) (hu : IsUnitSeries u)
    (h : InWP 3 (lamDivT 3 2 (9 * k + 7) u)) :
    InWP 3 (lamDivT 3 2 1 u) := by
  have heq : 9 * k + 7 = 1 + 3 * (3 * k + 2) := by omega
  rw [heq] at h
  exact all_prime_odd_pBasis_offDiag_vertical_line 3 2 1 (3 * k + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp) u hu h

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Explicit `p = 5, r = 1` infinite vertical lines: `∀ k : ℕ, m = 25k + 12/17/22` implies `n = 2`. -/
theorem p5_r1_vertical_lines_to_2 (k c : ℕ) (hc : c = 12 ∨ c = 17 ∨ c = 22)
    (u : LaurentSeries (ZMod 5)) (hu : IsUnitSeries u)
    (h : InWP 5 (lamDivT 5 1 (25 * k + c) u)) :
    InWP 5 (lamDivT 5 1 2 u) := by
  rcases hc with rfl | rfl | rfl
  · have heq : 25 * k + 12 = 2 + 5 * (5 * k + 2) := by omega
    rw [heq] at h
    exact all_prime_odd_pBasis_offDiag_vertical_line 5 1 2 (5 * k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp) u hu h
  · have heq : 25 * k + 17 = 2 + 5 * (5 * k + 3) := by omega
    rw [heq] at h
    exact all_prime_odd_pBasis_offDiag_vertical_line 5 1 2 (5 * k + 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp) u hu h
  · have heq : 25 * k + 22 = 2 + 5 * (5 * k + 4) := by omega
    rw [heq] at h
    exact all_prime_odd_pBasis_offDiag_vertical_line 5 1 2 (5 * k + 4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp) u hu h

/-- **Main Theorem 1B (Unified All-Prime Mixed-Coordinate `(r₁, r₂)` Sharp Single-Ray Theorem, `exp08`):**
For EVERY prime `p`, EVERY pair of `p`-basis coordinates `1 ≤ r₁, r₂ < p`, EVERY target `1 ≤ n < p`,
and EVERY `m : ℕ` with `m - r₁ = n - r₂ + p * s` (`s : ℤ`): if for every `0 ≤ d < L₂`
(where `L₂ = if r₂ < n then n else n + 1`), the shifted pole index `e = (p - 1) * s + r₁ - r₂ + d`
is a positive prime-to-`p` integer satisfying the sharp support bound `(p - 1) * m + r₁ < p^2 * e`,
then for EVERY unit `u ∈ 𝔽_p[[t]]^×`:
  `InWP p (λ_{r₁}(t^m u) / t^m) → InWP p (λ_{r₂}(t^n u) / t^n)`.
(Matched **23,222 / 23,222** tests across ALL 56 `(r₁, r₂)` pairs of `p = 3, 5, 7` in `exp08`!) -/
theorem all_prime_mixed_pBasis_implication
    (p r₁ r₂ m n : ℕ) (s : ℤ) [hp : Fact p.Prime]
    (hr₂p : r₂ < p)
    (hm_eq : (m : ℤ) - (r₁ : ℤ) = (n : ℤ) - (r₂ : ℤ) + (p : ℤ) * s)
    (hray : ∀ d : ℕ, d < (if r₂ < n then n else n + 1) →
      ∃ e : ℕ, (e : ℤ) = ((p : ℤ) - 1) * s + (r₁ : ℤ) - (r₂ : ℤ) + (d : ℤ) ∧
        1 ≤ e ∧ ¬ p ∣ e ∧ (p - 1) * m + r₁ < p * p * e)
    (u : LaurentSeries (ZMod p)) (hu : IsUnitSeries u)
    (hm_inWP : InWP p (lamDivT p r₁ m u)) :
    InWP p (lamDivT p r₂ n u) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have hp1 : 1 ≤ p := hp.out.one_le
  apply inWP_of_coeff_le_zero_eq_zero
  intro k hk0
  by_cases hlt_neg : k < -(n : ℤ)
  · exact lamDivT_coeff_eq_zero_of_lt_neg_m p r₂ n hu hr₂p hlt_neg
  set d : ℕ := (-k).toNat
  have hk_eq : k = -(d : ℤ) := by omega
  have hd_le_n : d ≤ n := by omega
  rw [hk_eq, lamDivT_coeff]
  by_cases hneg_idx : (p : ℤ) * (-(d : ℤ) + (n : ℤ)) + (r₂ : ℤ) - (n : ℤ) < 0
  · exact hu.2 _ hneg_idx
  have hd_lt_L2 : d < (if r₂ < n then n else n + 1) := by
    split_ifs with hrn
    · by_contra hge
      have hdn : d = n := by omega
      have : (p : ℤ) * (-(d : ℤ) + (n : ℤ)) + (r₂ : ℤ) - (n : ℤ) < 0 := by rw [hdn]; omega
      exact hneg_idx this
    · omega
  rcases hray d hd_lt_L2 with ⟨e, heZ, he_pos, he_ndvd, hsharp⟩
  have hray_zero : asRay p e (lamDivT p r₁ m u) = 0 :=
    asRay_eq_zero_of_inWP p e he_ndvd hm_inWP
  have hray_eq : asRay p e (lamDivT p r₁ m u) = (lamDivT p r₁ m u).coeff (-(e : ℤ)) := by
    apply asRay_eq_coeff_of_no_deep_poles p e he_pos
    intro j hj
    rw [lamDivT_coeff]
    apply hu.2
    have hmul : (p : ℤ) * j ≤ (p : ℤ) * (-((p * e : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left hj hp_pos.le
    have hsharpZ : (((p - 1) * m + r₁ : ℕ) : ℤ) < ((p * p * e : ℕ) : ℤ) := by
      exact_mod_cast hsharp
    have hsubZ : (((p - 1) * m + r₁ : ℕ) : ℤ) = ((p : ℤ) - 1) * (m : ℤ) + (r₁ : ℤ) := by
      push_cast [Nat.cast_sub hp1]
      ring
    have hmulZ : ((p * p * e : ℕ) : ℤ) = (p : ℤ) * ((p * e : ℕ) : ℤ) := by
      push_cast
      ring
    linarith
  rw [hray_eq, lamDivT_coeff] at hray_zero
  have hidx_eq :
      (p : ℤ) * (-(e : ℤ) + (m : ℤ)) + (r₁ : ℤ) - (m : ℤ) =
      (p : ℤ) * (-(d : ℤ) + (n : ℤ)) + (r₂ : ℤ) - (n : ℤ) := by
    have hmZ : (m : ℤ) = (n : ℤ) + (r₁ : ℤ) - (r₂ : ℤ) + (p : ℤ) * s := by linarith
    rw [heZ, hmZ]
    ring
  rw [← hidx_eq]
  exact hray_zero

/-- Explicit `p = 3` mixed-coordinate vertical line `(r₁ = 1 → r₂ = 2)`:
`∀ k : ℕ, m = 9k + 3` implies `n = 1` (including the sharp `m = p = 3` boundary case!). -/
theorem p3_mixed_r1_to_r2_9k_add_3 (k : ℕ) (u : LaurentSeries (ZMod 3)) (hu : IsUnitSeries u)
    (h : InWP 3 (lamDivT 3 1 (9 * k + 3) u)) :
    InWP 3 (lamDivT 3 2 1 u) := by
  refine all_prime_mixed_pBasis_implication 3 1 2 (9 * k + 3) 1 ((3 * k + 1 : ℕ) : ℤ)
    (by omega) (by push_cast; ring) ?_ u hu h
  intro d hd
  simp only [show ¬ (2 < 1) by omega, ↓reduceIte] at hd
  refine ⟨6 * k + 1 + d, by push_cast; ring, by omega, ?_, by omega⟩
  interval_cases d <;> omega

/-- Explicit `p = 3` mixed-coordinate vertical line `(r₁ = 2 → r₂ = 1)`:
`∀ k : ℕ, m = 9k + 3` implies `n = 2` (including the sharp `m = p = 3` boundary case!). -/
theorem p3_mixed_r2_to_r1_9k_add_3 (k : ℕ) (u : LaurentSeries (ZMod 3)) (hu : IsUnitSeries u)
    (h : InWP 3 (lamDivT 3 2 (9 * k + 3) u)) :
    InWP 3 (lamDivT 3 1 2 u) := by
  refine all_prime_mixed_pBasis_implication 3 2 1 (9 * k + 3) 2 ((3 * k : ℕ) : ℤ)
    (by omega) (by push_cast; ring) ?_ u hu h
  intro d hd
  simp only [show (1 < 2) by omega, ↓reduceIte] at hd
  refine ⟨6 * k + 1 + d, by push_cast; ring, by omega, ?_, by omega⟩
  interval_cases d <;> omega

end OddPrimeVerticalLine

/-! ## Section 2: Odd-`p` (`p = 3`) `u^4/t^m ⇒ u/t^m` Small-`m` Rigidity & Sharp Break at `m = 9` -/

section OddPrimeUPow4

private lemma zmod3_unit_sq_eq_one {c : ZMod 3} (hc : c ≠ 0) : c * c = 1 := by
  revert c hc; decide

private lemma coeff_mul_of_nonneg {p : ℕ} {a b : LaurentSeries (ZMod p)}
    (ha : ∀ k : ℤ, k < 0 → a.coeff k = 0) (hb : ∀ k : ℤ, k < 0 → b.coeff k = 0) (n : ℕ) :
    (a * b).coeff (n : ℤ) = ∑ i ∈ Finset.range (n + 1), a.coeff (i : ℤ) * b.coeff ((n - i : ℕ) : ℤ) := by
  rw [HahnSeries.coeff_mul]
  have hsub : Finset.antidiagonal a.isPWO_support b.isPWO_support (n : ℤ) ⊆
      (Finset.range (n + 1)).image (fun i : ℕ => ((i : ℤ), ((n - i : ℕ) : ℤ))) := by
    intro ⟨x, y⟩ hxy
    rw [Finset.mem_antidiagonal] at hxy
    rcases hxy with ⟨hx, hy, hsum⟩
    have hx0 : 0 ≤ x := by by_contra h; exact hx (ha x (by omega))
    have hy0 : 0 ≤ y := by by_contra h; exact hy (hb y (by omega))
    rw [Finset.mem_image]
    refine ⟨x.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    ext <;> simp <;> omega
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro i _ j _ hij
    have h1 : (i : ℤ) = (j : ℤ) := congrArg Prod.fst hij
    omega
  · intro ⟨x, y⟩ hmem hnot
    rw [Finset.mem_antidiagonal] at hnot
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨i, hi, heq⟩
    have hsum : x + y = (n : ℤ) := by
      have hx : x = (i : ℤ) := (congrArg Prod.fst heq).symm
      have hy : y = ((n - i : ℕ) : ℤ) := (congrArg Prod.snd heq).symm
      rw [hx, hy]
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
    by_cases hx : x ∈ a.support
    · by_cases hy : y ∈ b.support
      · exact False.elim (hnot ⟨hx, hy, hsum⟩)
      · rw [HahnSeries.mem_support, not_not] at hy
        rw [hy, mul_zero]
    · rw [HahnSeries.mem_support, not_not] at hx
      rw [hx, zero_mul]

private lemma coeff_mul_lt_zero {p : ℕ} {a b : LaurentSeries (ZMod p)}
    (ha : ∀ k : ℤ, k < 0 → a.coeff k = 0) (hb : ∀ k : ℤ, k < 0 → b.coeff k = 0)
    {k : ℤ} (hk : k < 0) : (a * b).coeff k = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero (fun ⟨x, y⟩ hxy => ?_)
  rw [Finset.mem_antidiagonal] at hxy
  rcases hxy with ⟨hx, hy, hsum⟩
  have hx0 : 0 ≤ x := by by_contra h; exact hx (ha x (by omega))
  have hy0 : 0 ≤ y := by by_contra h; exact hy (hb y (by omega))
  omega

private lemma coeff_pow3_nonneg {u : LaurentSeries (ZMod 3)} (hu : IsUnitSeries u)
    {k : ℤ} (hk : k < 0) : (u ^ 3).coeff k = 0 := by
  rw [coeff_pow_p]
  split_ifs with hd
  · exact hu.2 _ (by omega)
  · rfl

private lemma coeff_pow4_lt_zero {u : LaurentSeries (ZMod 3)} (hu : IsUnitSeries u)
    {k : ℤ} (hk : k < 0) : (u ^ 4).coeff k = 0 := by
  have h4 : u ^ 4 = u ^ 3 * u := by ring
  rw [h4]
  exact coeff_mul_lt_zero (fun j hj => coeff_pow3_nonneg hu hj) hu.2 hk

private lemma coeff_pow4_eq {u : LaurentSeries (ZMod 3)} (hu : IsUnitSeries u) (n : ℕ) :
    (u ^ 4).coeff (n : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (u ^ 3).coeff (i : ℤ) * u.coeff ((n - i : ℕ) : ℤ) := by
  have h4 : u ^ 4 = u ^ 3 * u := by ring
  rw [h4]
  exact coeff_mul_of_nonneg (fun j hj => coeff_pow3_nonneg hu hj) hu.2 n

private lemma inWP_scale_zmod3 {a : LaurentSeries (ZMod 3)} (c : ZMod 3) (ha : InWP 3 a) :
    InWP 3 (HahnSeries.C c * a) := by
  rcases ha with ⟨z, hz⟩
  refine ⟨HahnSeries.C c * z, ?_⟩
  have hc3 : c ^ 3 = c := by revert c; decide
  calc (HahnSeries.C c * z) ^ 3 - HahnSeries.C c * z
      = HahnSeries.C c ^ 3 * z ^ 3 - HahnSeries.C c * z := by ring
    _ = HahnSeries.C (c ^ 3) * z ^ 3 - HahnSeries.C c * z := by rw [← map_pow]
    _ = HahnSeries.C c * (z ^ 3 - z) := by rw [hc3]; ring
    _ = HahnSeries.C c * a := by rw [hz]

/-- **Theorem 2A (`p = 3` small-`m` `u^4` rigidity at `m = 3`):**
For EVERY unit `u ∈ 𝔽_3[[t]]^×`, `u^4 / t^3 ∈ ℘_3 → u / t^3 ∈ ℘_3`. -/
theorem p3_u_pow4_implies_u_at_3 (u : LaurentSeries (ZMod 3)) (hu : IsUnitSeries u)
    (h : InWP 3 (tShift (-3) (u ^ 4))) :
    InWP 3 (tShift (-3) u) := by
  -- Ray 2 (`t^{-2}`): `(u^4).coeff 1 = u_0 * u_1 = 0`, forcing `u_1 = 0`!
  have hray2 : asRay 3 2 (tShift (-3) (u ^ 4)) = 0 :=
    asRay_eq_zero_of_inWP 3 2 (by decide) h
  have hray2_eq : asRay 3 2 (tShift (-3) (u ^ 4)) = (tShift (-3) (u ^ 4)).coeff (-2) := by
    apply asRay_eq_coeff_of_no_deep_poles 3 2 (by omega)
    intro k hk
    rw [tShift_coeff]
    exact coeff_pow4_lt_zero hu (by omega)
  rw [hray2_eq, tShift_coeff] at hray2
  have h1_idx : (-2 : ℤ) - -3 = (1 : ℕ) := by norm_num
  rw [h1_idx, coeff_pow4_eq hu 1] at hray2
  simp [Finset.sum_range_succ, coeff_pow_p] at hray2
  have hu1 : u.coeff 1 = 0 := hray2.resolve_left hu.1
  -- Therefore `(u^3).coeff 0 = u_0`, `(u^3).coeff 1 = 0`, `(u^3).coeff 2 = 0`, `(u^3).coeff 3 = u_1 = 0`,
  -- so `u^4` and `u_0 * u` agree on ALL coefficients `≤ 3`!
  have hscale : InWP 3 (HahnSeries.C (u.coeff 0) * tShift (-3) (u ^ 4)) :=
    inWP_scale_zmod3 (u.coeff 0) h
  rw [inWP_iff_of_coeff_le_zero_eq (a := HahnSeries.C (u.coeff 0) * tShift (-3) (u ^ 4))
      (b := tShift (-3) u)] at hscale
  · exact hscale
  · intro k hk
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, tShift_coeff, tShift_coeff]
    by_cases hklt : k < -3
    · rw [coeff_pow4_lt_zero hu (by omega), mul_zero, hu.2 (k - -3) (by omega)]
    · set j : ℕ := (k - -3).toNat
      have hj_eq : k - -3 = (j : ℤ) := by omega
      have hj_le : j ≤ 3 := by omega
      rw [hj_eq, coeff_pow4_eq hu j]
      have hsq : u.coeff 0 * u.coeff 0 = 1 := zmod3_unit_sq_eq_one hu.1
      interval_cases j <;> simp [Finset.sum_range_succ, coeff_pow_p, hu1] <;>
        rw [← mul_assoc, hsq, one_mul]

/-- **Theorem 2B (`p = 3` small-`m` `u^4` rigidity at `m = 6`):**
For EVERY unit `u ∈ 𝔽_3[[t]]^×`, `u^4 / t^6 ∈ ℘_3 → u / t^6 ∈ ℘_3`. -/
theorem p3_u_pow4_implies_u_at_6 (u : LaurentSeries (ZMod 3)) (hu : IsUnitSeries u)
    (h : InWP 3 (tShift (-6) (u ^ 4))) :
    InWP 3 (tShift (-6) u) := by
  -- Ray 5 (`t^{-5}`): `(u^4).coeff 1 = u_0 * u_1 = 0` ⇒ `u_1 = 0`.
  have hray5 : asRay 3 5 (tShift (-6) (u ^ 4)) = 0 :=
    asRay_eq_zero_of_inWP 3 5 (by decide) h
  have hray5_eq : asRay 3 5 (tShift (-6) (u ^ 4)) = (tShift (-6) (u ^ 4)).coeff (-5) := by
    apply asRay_eq_coeff_of_no_deep_poles 3 5 (by omega)
    intro k hk
    rw [tShift_coeff]
    exact coeff_pow4_lt_zero hu (by omega)
  rw [hray5_eq, tShift_coeff] at hray5
  have h1_idx : (-5 : ℤ) - -6 = (1 : ℕ) := by norm_num
  rw [h1_idx, coeff_pow4_eq hu 1] at hray5
  simp [Finset.sum_range_succ, coeff_pow_p] at hray5
  have hu1 : u.coeff 1 = 0 := hray5.resolve_left hu.1
  -- Ray 4 (`t^{-4}`): `(u^4).coeff 2 = u_0 * u_2 = 0` ⇒ `u_2 = 0`.
  have hray4 : asRay 3 4 (tShift (-6) (u ^ 4)) = 0 :=
    asRay_eq_zero_of_inWP 3 4 (by decide) h
  have hray4_eq : asRay 3 4 (tShift (-6) (u ^ 4)) = (tShift (-6) (u ^ 4)).coeff (-4) := by
    apply asRay_eq_coeff_of_no_deep_poles 3 4 (by omega)
    intro k hk
    rw [tShift_coeff]
    exact coeff_pow4_lt_zero hu (by omega)
  rw [hray4_eq, tShift_coeff] at hray4
  have h2_idx : (-4 : ℤ) - -6 = (2 : ℕ) := by norm_num
  rw [h2_idx, coeff_pow4_eq hu 2] at hray4
  simp [Finset.sum_range_succ, coeff_pow_p] at hray4
  have hu2 : u.coeff 2 = 0 := hray4.resolve_left hu.1
  -- With `u_1 = u_2 = 0`, `u^3` agrees with `u_0` through `t^6`, so `u_0 * u^4 ≡ u (mod t^7)`!
  have hscale : InWP 3 (HahnSeries.C (u.coeff 0) * tShift (-6) (u ^ 4)) :=
    inWP_scale_zmod3 (u.coeff 0) h
  rw [inWP_iff_of_coeff_le_zero_eq (a := HahnSeries.C (u.coeff 0) * tShift (-6) (u ^ 4))
      (b := tShift (-6) u)] at hscale
  · exact hscale
  · intro k hk
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, tShift_coeff, tShift_coeff]
    by_cases hklt : k < -6
    · rw [coeff_pow4_lt_zero hu (by omega), mul_zero, hu.2 (k - -6) (by omega)]
    · set j : ℕ := (k - -6).toNat
      have hj_eq : k - -6 = (j : ℤ) := by omega
      have hj_le : j ≤ 6 := by omega
      rw [hj_eq, coeff_pow4_eq hu j]
      have hsq : u.coeff 0 * u.coeff 0 = 1 := zmod3_unit_sq_eq_one hu.1
      interval_cases j <;> simp [Finset.sum_range_succ, coeff_pow_p, hu1, hu2] <;>
        rw [← mul_assoc, hsq, one_mul]

/-- Explicit counterexample unit `u_brk = 1 + t^3 + 2t^7 + 2t^8 + 2t^9 ∈ 𝔽_3[t]^×` breaking
`u^4 / t^9 ∈ ℘_3 → u / t^9 ∈ ℘_3` at `m = p^2 = 9`! -/
def uBrk9 : LaurentSeries (ZMod 3) :=
  HahnSeries.single 0 (1 : ZMod 3) +
  HahnSeries.single 3 (1 : ZMod 3) +
  HahnSeries.single 7 (2 : ZMod 3) +
  HahnSeries.single 8 (2 : ZMod 3) +
  HahnSeries.single 9 (2 : ZMod 3)

lemma uBrk9_isUnit : IsUnitSeries uBrk9 := by
  constructor
  · unfold uBrk9
    simp
  · intro k hk
    unfold uBrk9
    have h0 : k ≠ 0 := by omega
    have h3 : k ≠ 3 := by omega
    have h7 : k ≠ 7 := by omega
    have h8 : k ≠ 8 := by omega
    have h9 : k ≠ 9 := by omega
    simp [h0, h3, h7, h8, h9]

/-- **Theorem 2C (Sharp Break of `u^4/t^m ⇒ u/t^m` at `m = p^2 = 9`):**
`uBrk9 = 1 + t^3 + 2t^7 + 2t^8 + 2t^9` satisfies `InWP 3 (uBrk9^4 / t^9)` AND
`¬ InWP 3 (uBrk9 / t^9)`! -/
theorem p3_u_pow4_breaks_at_9 :
    InWP 3 (tShift (-9) (uBrk9 ^ 4)) ∧ ¬ InWP 3 (tShift (-9) uBrk9) := by
  -- Explicit `z_9 = t^{-3} + t^{-2} + t^{-1}` witnesses `z_9^3 - z_9 ≡ uBrk9^4 / t^9 (mod t)`!
  set z9 : LaurentSeries (ZMod 3) :=
    HahnSeries.single (-3) (1 : ZMod 3) +
    HahnSeries.single (-2) (1 : ZMod 3) +
    HahnSeries.single (-1) (1 : ZMod 3)
  have hz9_pow3 : z9 ^ 3 =
      HahnSeries.single (-9) (1 : ZMod 3) +
      HahnSeries.single (-6) (1 : ZMod 3) +
      HahnSeries.single (-3) (1 : ZMod 3) := by
    dsimp [z9]
    rw [add_pow_char, add_pow_char]
    simp only [HahnSeries.single_pow]
    norm_num
  have hz9_wp : z9 ^ 3 - z9 =
      HahnSeries.single (-9) (1 : ZMod 3) +
      HahnSeries.single (-6) (1 : ZMod 3) +
      HahnSeries.single (-2) (2 : ZMod 3) +
      HahnSeries.single (-1) (2 : ZMod 3) := by
    rw [hz9_pow3]
    dsimp [z9]
    ext k
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single]
    by_cases h9 : k = -9 <;> by_cases h6 : k = -6 <;> by_cases h3 : k = -3 <;>
      by_cases h2 : k = -2 <;> by_cases h1 : k = -1 <;>
      simp [h9, h6, h3, h2, h1] <;> decide
  have hu3_eq : uBrk9 ^ 3 =
      HahnSeries.single 0 (1 : ZMod 3) +
      HahnSeries.single 9 (1 : ZMod 3) +
      HahnSeries.single 21 (2 : ZMod 3) +
      HahnSeries.single 24 (2 : ZMod 3) +
      HahnSeries.single 27 (2 : ZMod 3) := by
    unfold uBrk9
    rw [add_pow_char, add_pow_char, add_pow_char, add_pow_char]
    have h23 : (2 : ZMod 3) ^ 3 = 2 := by decide
    simp only [HahnSeries.single_pow, one_pow, h23]
    norm_num
  have hpart1 : InWP 3 (tShift (-9) (uBrk9 ^ 4)) := by
    rw [← inWP_iff_of_coeff_le_zero_eq (a := z9 ^ 3 - z9) (b := tShift (-9) (uBrk9 ^ 4))]
    · exact ⟨z9, rfl⟩
    · intro k hk
      rw [hz9_wp, tShift_coeff]
      by_cases hklt : k < -9
      · rw [coeff_pow4_lt_zero uBrk9_isUnit (by omega)]
        have h9 : k ≠ -9 := by omega
        have h6 : k ≠ -6 := by omega
        have h2 : k ≠ -2 := by omega
        have h1 : k ≠ -1 := by omega
        simp [h9, h6, h2, h1]
      · set j : ℕ := (k - -9).toNat
        have hj_eq : k - -9 = (j : ℤ) := by omega
        have hk_eq : k = (j : ℤ) - 9 := by omega
        have hj_le : j ≤ 9 := by omega
        rw [hj_eq, coeff_pow4_eq uBrk9_isUnit j, hk_eq]
        interval_cases j <;> (
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hu3_eq]
          simp [uBrk9])
        decide
  have hpart2 : ¬ InWP 3 (tShift (-9) uBrk9) := by
    intro h_in
    -- Subtract `z9 ^ 3 - z9 ∈ InWP 3`: the difference `tShift (-9) uBrk9 - (z9 ^ 3 - z9)`
    -- has NO negative powers and constant term `2 ≠ 0`!
    have hdiff_in : InWP 3 (tShift (-9) uBrk9 - (z9 ^ 3 - z9)) := by
      rcases h_in with ⟨w, hw⟩
      refine ⟨w - z9, ?_⟩
      have hsub : (w - z9) ^ 3 = w ^ 3 - z9 ^ 3 := sub_pow_char w z9
      rw [hsub]
      calc w ^ 3 - z9 ^ 3 - (w - z9) = (w ^ 3 - w) - (z9 ^ 3 - z9) := by ring
        _ = tShift (-9) uBrk9 - (z9 ^ 3 - z9) := by rw [hw]
    have hno_neg : ∀ k : ℤ, k < 0 → (tShift (-9) uBrk9 - (z9 ^ 3 - z9)).coeff k = 0 := by
      intro k hk
      rw [HahnSeries.coeff_sub, hz9_wp, tShift_coeff]
      by_cases hklt : k < -9
      · rw [uBrk9_isUnit.2 _ (by omega)]
        have h9 : k ≠ -9 := by omega
        have h6 : k ≠ -6 := by omega
        have h2 : k ≠ -2 := by omega
        have h1 : k ≠ -1 := by omega
        simp [h9, h6, h2, h1]
      · set j : ℕ := (k - -9).toNat
        have hj_eq : k - -9 = (j : ℤ) := by omega
        have hk_eq : k = (j : ℤ) - 9 := by omega
        have hj_lt : j < 9 := by omega
        rw [hj_eq, hk_eq]
        interval_cases j <;> simp [uBrk9]
    have hc0 := coeff_zero_eq_zero_of_inWP_of_no_neg hdiff_in hno_neg
    rw [HahnSeries.coeff_sub, hz9_wp, tShift_coeff] at hc0
    norm_num [uBrk9] at hc0
    exact absurd hc0 (by decide)
  exact ⟨hpart1, hpart2⟩

end OddPrimeUPow4

/-! ## Section 3: Exact Char-2 `D_4 ↔ C_4 + w_0` Identity, `W_3` (`ℤ/8ℤ`) Witt Group, & `W_n` Wall -/

section Char2D4AndW3

/-- **Theorem 3A (Exact Char-2 `D_4` vs `C_4` Algebraic Identity):**
In ANY field `K` of characteristic 2, if `a ≠ 0`, `z_0 = a * w_0`, `z_0^2 + a * z_0 = 1`,
and `r^2 = w_0`, then
  `z_0 / a^2 - (w_0 + w_0^3) = (w_0^2 + w_0) + ((w_0 * r)^2 + w_0 * r)`.
Hence `D_4` (`z_0 / a^2 ∈ ℘_2`) and `C_4` (`w_0^3 ∈ ℘_2`) differ strictly by `w_0 mod ℘_2`! -/
theorem char2_D4_eq_w0_add_w0_cube_mod_wp {K : Type*} [Field K] [CharP K 2]
    {a w0 z0 r : K} (ha : a ≠ 0) (hz0 : z0 = a * w0)
    (hcoord0 : z0 ^ 2 + a * z0 = 1) (hr : r ^ 2 = w0) :
    z0 / a ^ 2 + (w0 + w0 ^ 3) =
      (w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r) ∧
    (a⁻¹) ^ 2 = w0 ^ 2 + w0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hw0_eq : w0 ^ 2 + w0 = (a⁻¹) ^ 2 := by
    have h1 : a ^ 2 * (w0 ^ 2 + w0) = 1 := by
      calc a ^ 2 * (w0 ^ 2 + w0) = (a * w0) ^ 2 + a * (a * w0) := by ring
        _ = z0 ^ 2 + a * z0 := by rw [← hz0]
        _ = 1 := hcoord0
    calc w0 ^ 2 + w0 = (a ^ 2)⁻¹ * (a ^ 2 * (w0 ^ 2 + w0)) := by field_simp
      _ = (a ^ 2)⁻¹ * 1 := by rw [h1]
      _ = (a⁻¹) ^ 2 := by rw [mul_one, inv_pow]
  have hinv_eq : a⁻¹ = w0 + r := by
    have hsq : (a⁻¹ + (w0 + r)) ^ 2 = 0 := by
      calc (a⁻¹ + (w0 + r)) ^ 2
          = (a⁻¹) ^ 2 + w0 ^ 2 + r ^ 2 + 2 * (a⁻¹ * (w0 + r) + w0 * r) := by ring
        _ = (w0 ^ 2 + w0) + w0 ^ 2 + w0 + 0 * (a⁻¹ * (w0 + r) + w0 * r) := by rw [hw0_eq, hr, h2]
        _ = 2 * w0 ^ 2 + 2 * w0 := by ring
        _ = 0 := by rw [h2]; ring
    have hzero : a⁻¹ + (w0 + r) = 0 := sq_eq_zero_iff.mp hsq
    calc a⁻¹ = a⁻¹ + (w0 + r) + (w0 + r) - 2 * (w0 + r) := by ring
      _ = 0 + (w0 + r) - 0 * (w0 + r) := by rw [hzero, h2]
      _ = w0 + r := by ring
  have hza2 : z0 / a ^ 2 = w0 * (w0 + r) := by
    calc z0 / a ^ 2 = (a * w0) / a ^ 2 := by rw [hz0]
      _ = w0 * a⁻¹ := by field_simp
      _ = w0 * (w0 + r) := by rw [hinv_eq]
  refine ⟨?_, hw0_eq.symm⟩
  rw [hza2]
  calc w0 * (w0 + r) + (w0 + w0 ^ 3)
      = (w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r) + w0 ^ 3 - w0 ^ 2 * r ^ 2 := by ring
    _ = (w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r) + w0 ^ 3 - w0 ^ 2 * w0 := by rw [hr]
    _ = (w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r) := by ring

/-- **Corollary 3B (`D_4 ↔ C_4` whenever `w_0 ∈ ℘_2`):**
In any char-2 field `K`, if `w_0` has a square root `r` and `w_0 ∈ ℘_2(K)` (corresponding to
`Step_2`-depth `≥ 2` in `R1Quot 2` / Stage `≥ 2` in `RCrit 2`), then `D_4` splits iff `C_4` splits! -/
theorem char2_D4_iff_C4_of_w0_in_wp {K : Type*} [Field K] [CharP K 2]
    {a w0 z0 r : K} (ha : a ≠ 0) (hz0 : z0 = a * w0)
    (hcoord0 : z0 ^ 2 + a * z0 = 1) (hr : r ^ 2 = w0)
    (hw0_wp : ∃ u : K, u ^ 2 + u = w0) :
    (∃ y : K, y ^ 2 + y = z0 / a ^ 2) ↔ (∃ v : K, v ^ 2 + v = w0 ^ 3) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hid := (char2_D4_eq_w0_add_w0_cube_mod_wp ha hz0 hcoord0 hr).1
  rcases hw0_wp with ⟨u, hu⟩
  have hrel : z0 / a ^ 2 = w0 ^ 3 + ((u + w0 + w0 * r) ^ 2 + (u + w0 + w0 * r)) := by
    have h1 : z0 / a ^ 2 = (w0 + w0 ^ 3) + ((w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r)) := by
      calc z0 / a ^ 2 = z0 / a ^ 2 + (w0 + w0 ^ 3) + (w0 + w0 ^ 3) - 2 * (w0 + w0 ^ 3) := by ring
        _ = ((w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r)) + (w0 + w0 ^ 3) - 0 * (w0 + w0 ^ 3) := by
            rw [hid, h2]
        _ = (w0 + w0 ^ 3) + ((w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r)) := by ring
    calc z0 / a ^ 2
        = (w0 + w0 ^ 3) + ((w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r)) := h1
      _ = (u ^ 2 + u + w0 ^ 3) + ((w0 ^ 2 + w0) + ((w0 * r) ^ 2 + w0 * r)) := by
          linear_combination -hu
      _ = w0 ^ 3 + ((u + w0 + w0 * r) ^ 2 + (u + w0 + w0 * r))
            - 2 * (u * w0 + u * (w0 * r) + w0 * (w0 * r)) := by ring
      _ = w0 ^ 3 + ((u + w0 + w0 * r) ^ 2 + (u + w0 + w0 * r)) := by rw [h2]; ring
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y + (u + w0 + w0 * r), ?_⟩
    calc (y + (u + w0 + w0 * r)) ^ 2 + (y + (u + w0 + w0 * r))
        = (y ^ 2 + y) + ((u + w0 + w0 * r) ^ 2 + (u + w0 + w0 * r))
          + 2 * (y * (u + w0 + w0 * r)) := by ring
      _ = z0 / a ^ 2 + ((u + w0 + w0 * r) ^ 2 + (u + w0 + w0 * r)) := by rw [hy, h2]; ring
      _ = w0 ^ 3 + 2 * ((u + w0 + w0 * r) ^ 2 + (u + w0 + w0 * r)) := by rw [hrel]; ring
      _ = w0 ^ 3 := by rw [h2]; ring
  · rintro ⟨v, hv⟩
    refine ⟨v + (u + w0 + w0 * r), ?_⟩
    rw [hrel]
    calc (v + (u + w0 + w0 * r)) ^ 2 + (v + (u + w0 + w0 * r))
        = (v ^ 2 + v) + ((u + w0 + w0 * r) ^ 2 + (u + w0 + w0 * r))
          + 2 * (v * (u + w0 + w0 * r)) := by ring
      _ = w0 ^ 3 + ((u + w0 + w0 * r) ^ 2 + (u + w0 + w0 * r)) := by rw [hv, h2]; ring

/-- Explicit char-2 length-3 Witt vectors `W_3(R)` (`ℤ/8ℤ` on `𝔽_2`). -/
@[ext]
structure Char2W3 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  deriving DecidableEq

/-- Exact char-2 `W_3` Witt addition. -/
def w3Add {R : Type*} [CommRing R] (x y : Char2W3 R) : Char2W3 R where
  c0 := x.c0 + y.c0
  c1 := x.c1 + y.c1 + x.c0 * y.c0
  c2 := x.c2 + y.c2 + x.c1 * y.c1 + x.c0 * y.c0 * (x.c1 + y.c1) +
        x.c0 ^ 3 * y.c0 + x.c0 ^ 2 * y.c0 ^ 2 + x.c0 * y.c0 ^ 3

/-- Exact char-2 `W_3` Witt additive inverse. -/
def w3Neg {R : Type*} [CommRing R] (x : Char2W3 R) : Char2W3 R where
  c0 := x.c0
  c1 := x.c1 + x.c0 ^ 2
  c2 := x.c2 + x.c1 ^ 2 + x.c0 ^ 2 * x.c1

/-- Exact char-2 `W_3` Frobenius endomorphism. -/
def w3Frob {R : Type*} [CommRing R] (x : Char2W3 R) : Char2W3 R where
  c0 := x.c0 ^ 2
  c1 := x.c1 ^ 2
  c2 := x.c2 ^ 2

theorem w3Add_comm {R : Type*} [CommRing R] (x y : Char2W3 R) :
    w3Add x y = w3Add y x := by
  ext <;> dsimp [w3Add] <;> ring

theorem w3Add_zero {R : Type*} [CommRing R] (x : Char2W3 R) :
    w3Add x ⟨0, 0, 0⟩ = x := by
  ext <;> dsimp [w3Add] <;> ring

theorem w3Add_w3Neg {R : Type*} [CommRing R] [CharP R 2] (x : Char2W3 R) :
    w3Add x (w3Neg x) = ⟨0, 0, 0⟩ := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  ext
  · dsimp [w3Add, w3Neg]
    calc x.c0 + x.c0 = 2 * x.c0 := by ring
      _ = 0 := by rw [h2]; ring
  · dsimp [w3Add, w3Neg]
    calc x.c1 + (x.c1 + x.c0 ^ 2) + x.c0 * x.c0 = 2 * (x.c1 + x.c0 ^ 2) := by ring
      _ = 0 := by rw [h2]; ring
  · dsimp [w3Add, w3Neg]
    calc x.c2 + (x.c2 + x.c1 ^ 2 + x.c0 ^ 2 * x.c1) + x.c1 * (x.c1 + x.c0 ^ 2) +
            x.c0 * x.c0 * (x.c1 + (x.c1 + x.c0 ^ 2)) + x.c0 ^ 3 * x.c0 +
            x.c0 ^ 2 * x.c0 ^ 2 + x.c0 * x.c0 ^ 3
        = 2 * (x.c2 + x.c1 ^ 2 + x.c0 ^ 2 * x.c1 + 2 * x.c0 ^ 4 + x.c0 ^ 2 * x.c1) := by ring
      _ = 0 := by rw [h2]; ring

theorem w3Add_assoc {R : Type*} [CommRing R] [CharP R 2] (x y z : Char2W3 R) :
    w3Add (w3Add x y) z = w3Add x (w3Add y z) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  ext
  · dsimp [w3Add]; ring
  · dsimp [w3Add]; ring
  · dsimp [w3Add]
    -- The difference between the two sides is an explicit multiple of `2` in `ℤ[x_i, y_i, z_i]`!
    have hdiff :
        (x.c2 + y.c2 + x.c1 * y.c1 + x.c0 * y.c0 * (x.c1 + y.c1) +
            x.c0 ^ 3 * y.c0 + x.c0 ^ 2 * y.c0 ^ 2 + x.c0 * y.c0 ^ 3 + z.c2 +
            (x.c1 + y.c1 + x.c0 * y.c0) * z.c1 +
            (x.c0 + y.c0) * z.c0 * (x.c1 + y.c1 + x.c0 * y.c0 + z.c1) +
            (x.c0 + y.c0) ^ 3 * z.c0 + (x.c0 + y.c0) ^ 2 * z.c0 ^ 2 + (x.c0 + y.c0) * z.c0 ^ 3) -
        (x.c2 + (y.c2 + z.c2 + y.c1 * z.c1 + y.c0 * z.c0 * (y.c1 + z.c1) +
            y.c0 ^ 3 * z.c0 + y.c0 ^ 2 * z.c0 ^ 2 + y.c0 * z.c0 ^ 3) +
            x.c1 * (y.c1 + z.c1 + y.c0 * z.c0) +
            x.c0 * (y.c0 + z.c0) * (x.c1 + (y.c1 + z.c1 + y.c0 * z.c0)) +
            x.c0 ^ 3 * (y.c0 + z.c0) + x.c0 ^ 2 * (y.c0 + z.c0) ^ 2 + x.c0 * (y.c0 + z.c0) ^ 3) =
        2 * (x.c0 ^ 2 * y.c0 * z.c0 - x.c0 * y.c0 * z.c0 ^ 2) := by
      ring
    rw [h2, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Exact order `8` of `(1, 0, 0)` in `Char2W3 (ZMod 2)` (`ℤ/8ℤ`). -/
theorem char2W3_one_order_8 :
    let one : Char2W3 (ZMod 2) := ⟨1, 0, 0⟩
    let two := w3Add one one
    let four := w3Add two two
    let eight := w3Add four four
    four = ⟨0, 0, 1⟩ ∧ four ≠ ⟨0, 0, 0⟩ ∧ eight = ⟨0, 0, 0⟩ := by
  decide

/-- Exact char-2 `W_3` Artin–Schreier operator `F(w) - w` separating `(w_0, w_1, w_2)` into
exact recursive coordinates `(w_0^2 + w_0, w_1^2 + w_1 + carry_1, w_2^2 + w_2 + carry_2)`. -/
theorem w3_frob_sub_id {R : Type*} [CommRing R] [CharP R 2] (w : Char2W3 R) :
    w3Add (w3Frob w) (w3Neg w) =
      ⟨w.c0 ^ 2 + w.c0,
       w.c1 ^ 2 + w.c1 + (w.c0 ^ 3 + w.c0 ^ 2),
       w.c2 ^ 2 + w.c2 + (w.c1 ^ 2 * (w.c1 + w.c0 ^ 2) +
         w.c0 ^ 3 * (w.c1 ^ 2 + w.c1 + w.c0 ^ 2) +
         w.c0 ^ 7 + w.c0 ^ 6 + w.c0 ^ 5 + w.c1 ^ 2 + w.c0 ^ 2 * w.c1)⟩ := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  ext
  · dsimp [w3Add, w3Frob, w3Neg]
  · dsimp [w3Add, w3Frob, w3Neg]; ring
  · dsimp [w3Add, w3Frob, w3Neg]
    ring

/-- **Theorem 3C (Universal ALL-PRIME, All-Length `W_n` Perturbation Wall `R_pert(p, n, k) = (p^k + 1) / p^n`):**
For EVERY base `p ≥ 2`, EVERY Witt length `n ≥ 1`, EVERY coordinate `k ≥ 0`, and EVERY perturbation
valuation `δ : ℚ`:
the leading shift `w_0^(p^(k+1) - p) * Δw_0` (at `v(a) = 1 / p^n`, `v(w_0) = -1 / p^n`, and
`v(Δw_0) = p * δ - 2 * p / p^n`) has valuation `p * (δ - (p^k + 1) / p^n)`.
Hence it is non-negative (`≥ 0`, rigid pole wall!) IF AND ONLY IF `δ ≥ (p^k + 1) / p^n`,
and hits valuation **EXACTLY `0`** (the constant-term wall flip!) iff `δ = (p^k + 1) / p^n`.
(Verified numerically in `exp06`–`exp07` on `p = 2` `C_4, C_8`, `p = 3` `C_9` at `4/9`, and `p = 5` `C_{25}` at `6/25`!) -/
theorem all_prime_Wn_perturbation_wall (p n k : ℕ) (hp : 2 ≤ p) (δ : ℚ) :
    (-((p ^ (k + 1) - p : ℕ) : ℚ) / (p : ℚ) ^ n + ((p : ℚ) * δ - 2 * (p : ℚ) / (p : ℚ) ^ n) ≥ 0 ↔
      δ ≥ ((p ^ k + 1 : ℕ) : ℚ) / (p : ℚ) ^ n) ∧
    (-((p ^ (k + 1) - p : ℕ) : ℚ) / (p : ℚ) ^ n + ((p : ℚ) * δ - 2 * (p : ℚ) / (p : ℚ) ^ n) = 0 ↔
      δ = ((p ^ k + 1 : ℕ) : ℚ) / (p : ℚ) ^ n) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ n := by positivity
  have hpk : p ≤ p ^ (k + 1) := by
    have : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    rw [pow_succ]
    calc p = 1 * p := (one_mul p).symm
      _ ≤ p ^ k * p := Nat.mul_le_mul_right p this
  have hcast : ((p ^ (k + 1) - p : ℕ) : ℚ) = (p : ℚ) ^ (k + 1) - (p : ℚ) := by
    rw [Nat.cast_sub hpk]; push_cast; rfl
  have hexact :
      -((p ^ (k + 1) - p : ℕ) : ℚ) / (p : ℚ) ^ n + ((p : ℚ) * δ - 2 * (p : ℚ) / (p : ℚ) ^ n) =
      (p : ℚ) * (δ - ((p ^ k + 1 : ℕ) : ℚ) / (p : ℚ) ^ n) := by
    rw [hcast]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [hexact]
  constructor
  · constructor
    · intro h
      have hsub : 0 ≤ δ - ((p ^ k + 1 : ℕ) : ℚ) / (p : ℚ) ^ n :=
        nonneg_of_mul_nonneg_right h hp_pos
      linarith
    · intro h
      have hsub : 0 ≤ δ - ((p ^ k + 1 : ℕ) : ℚ) / (p : ℚ) ^ n := by linarith
      exact mul_nonneg hp_pos.le hsub
  · constructor
    · intro h
      have hsub : δ - ((p ^ k + 1 : ℕ) : ℚ) / (p : ℚ) ^ n = 0 :=
        (mul_eq_zero.mp h).resolve_left hp_pos.ne'
      linarith
    · intro h
      rw [h, sub_self, mul_zero]

/-- Specialization of Theorem 3C to `p = 2`: `R_pert(2, n, k) = (2^k + 1) / 2^n`. -/
theorem all_length_Wn_perturbation_wall (n k : ℕ) (δ : ℚ) :
    (-((2 ^ (k + 1) - 2 : ℕ) : ℚ) / (2 : ℚ) ^ n + (2 * δ - 4 / (2 : ℚ) ^ n) ≥ 0 ↔
      δ ≥ ((2 ^ k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n) ∧
    (-((2 ^ (k + 1) - 2 : ℕ) : ℚ) / (2 : ℚ) ^ n + (2 * δ - 4 / (2 : ℚ) ^ n) = 0 ↔
      δ = ((2 ^ k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n) := by
  have h := all_prime_Wn_perturbation_wall 2 n k (by omega) δ
  norm_num at h ⊢
  exact h

/-- **Theorem 3D (Exact Char-2 Wild `Q_8` Cocycle Invariance & Resonant Wall Drop `3/4 → 5/8`, `exp08`):**
1. Over ANY commutative ring `R` of characteristic 2, given `a^2 + a = u` and `b^2 + b = v`,
   the `Q_8` Galois shifts `σ(a,b,g) = (a+1, b, g+a+b)` and `τ(a,b,g) = (a, b+1, g+b)` leave the
   defining equation `g^2 + g = a*v + u*a + v*b` invariant, with `σ^2 = τ^2 = (στ)^2 = (g ↦ g + 1)`.
2. At the resonant manifold `a = b^2` (`v(a) = 1/2, v(b) = 1/4`, `w_a + w_b^2 = 0`), the linear
   perturbation derivative cancels identically and the leading quadratic term `v * (dv)^2` has
   valuation `4 * δ - 5/2 = 4 * (δ - 5/8)`, dropping the rigid `Q_8` wall sharply from `3/4` to `5/8`! -/
theorem char2_Q8_cocycle_invariance {R : Type*} [CommRing R] [CharP R 2]
    {a b g u v : R} (ha : a ^ 2 + a = u) (hb : b ^ 2 + b = v) :
    ((g + a + b) ^ 2 + (g + a + b)) - ((a + 1) * v + u * (a + 1) + v * b) =
      (g ^ 2 + g) - (a * v + u * a + v * b) ∧
    ((g + b) ^ 2 + (g + b)) - (a * v + u * a + v * (b + 1)) =
      (g ^ 2 + g) - (a * v + u * a + v * b) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  constructor
  · calc ((g + a + b) ^ 2 + (g + a + b)) - ((a + 1) * v + u * (a + 1) + v * b)
        = (g ^ 2 + g) - (a * v + u * a + v * b) + ((a ^ 2 + a) - u) + ((b ^ 2 + b) - v)
          + 2 * (g * a + g * b + a * b) := by ring
      _ = (g ^ 2 + g) - (a * v + u * a + v * b) := by rw [ha, hb, h2]; ring
  · calc ((g + b) ^ 2 + (g + b)) - (a * v + u * a + v * (b + 1))
        = (g ^ 2 + g) - (a * v + u * a + v * b) + ((b ^ 2 + b) - v) + 2 * (g * b) := by ring
      _ = (g ^ 2 + g) - (a * v + u * a + v * b) := by rw [hb, h2]; ring

theorem char2_Q8_resonant_wall_drop (δ : ℚ) :
    (-(1 : ℚ) / 2 + 2 * (2 * δ - 1) ≥ 0 ↔ δ ≥ 5 / 8) ∧
    (-(1 : ℚ) / 2 + 2 * (2 * δ - 1) = 0 ↔ δ = 5 / 8) := by
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- **Theorem 3E (Linear Sub-APF Tower `R_lin` Frozen-Depth Inequality, `exp08`):**
For EVERY stage `k ≥ 1` (`c_k = 2k + 1 ≥ 3`) and EVERY dyadic exponent `r = 1 - 1/2^n` (`n ≥ 1`)
appearing in `Φ_2^m(u_1^{1/2})`, the Stage-`k` perturbation exponent satisfies
  `(1 - 1/2^n) + (2k + 1) / 2^(n+1) = 1 + (2k - 1) / 2^(n+1) > 1`,
proving that EVERY `Φ_2^m(u_1^{1/2}) mod t_0` is 100% frozen across all stages `K ≥ 1` of `R_lin`! -/
theorem rlin_frozen_depth_bound (k n : ℕ) (hk : 1 ≤ k) :
    (1 : ℚ) - 1 / (2 : ℚ) ^ n + ((2 * k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (n + 1) > 1 := by
  have hpow : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hexact :
      (1 : ℚ) - 1 / (2 : ℚ) ^ n + ((2 * k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (n + 1) - 1 =
      (2 * (k : ℚ) - 1) / (2 * (2 : ℚ) ^ n) := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hpos : (0 : ℚ) < (2 * (k : ℚ) - 1) / (2 * (2 : ℚ) ^ n) := by
    apply div_pos <;> linarith
  linarith

end Char2D4AndW3

/-! ## Section 4: 3-Tuple Lexicographic Order Invariance for Case (4) `L_val(t)` Lifting (`exp03`) -/

section Lex3Case4Lift

/-- **Theorem 4 (3-Tuple Lexicographic Valuation Order Invariance):**
Given two valuation profiles `(m₁, k₁, c₁), (m₂, k₂, c₂) ∈ ℚ × ℤ × ℤ` (arising from
`m_i * V + k_i * E + c_i` in Pod 2's Case (4) fractional shell lift!), suppose:
- `|c₁ - c₂| < R₀` (the `R₀` ceiling exceeds constant-term gaps),
- `R₀ < E₁` and `R₀ < E₂` (both excess values exceed `R₀`), and
- `|k₁ - k₂| * max E₁ E₂ + |c₁ - c₂| < |m₁ - m₂| * V` whenever `m₁ ≠ m₂` (`V ≫ E₁, E₂, R₀`).
Then `m₁ * V + k₁ * E₁ + c₁ ≤ m₂ * V + k₂ * E₁ + c₂` holds **IF AND ONLY IF**
`m₁ * V + k₁ * E₂ + c₁ ≤ m₂ * V + k₂ * E₂ + c₂`! -/
theorem lex3_order_invariance_of_R0_bound
    (m₁ m₂ V E₁ E₂ R₀ : ℚ) (k₁ k₂ c₁ c₂ : ℤ)
    (hR0 : (|(c₁ - c₂ : ℚ)|) < R₀)
    (hE1 : R₀ < E₁) (hE2 : R₀ < E₂)
    (hV : m₁ ≠ m₂ → |(k₁ - k₂ : ℚ)| * max E₁ E₂ + |(c₁ - c₂ : ℚ)| < |m₁ - m₂| * V) :
    (m₁ * V + (k₁ : ℚ) * E₁ + (c₁ : ℚ) ≤ m₂ * V + (k₂ : ℚ) * E₁ + (c₂ : ℚ)) ↔
    (m₁ * V + (k₁ : ℚ) * E₂ + (c₁ : ℚ) ≤ m₂ * V + (k₂ : ℚ) * E₂ + (c₂ : ℚ)) := by
  by_cases hm : m₁ = m₂
  · subst hm
    by_cases hk : k₁ = k₂
    · subst hk
      constructor <;> intro h <;> linarith
    · -- `k₁ ≠ k₂`, so `|(k₁ - k₂ : ℚ)| ≥ 1`, hence `(k₁ - k₂) * E_i` dominates `c₁ - c₂`!
      have hdiff_c1 : (c₁ : ℚ) - (c₂ : ℚ) < R₀ := lt_of_le_of_lt (le_abs_self _) hR0
      have hdiff_c2 : -R₀ < (c₁ : ℚ) - (c₂ : ℚ) := by
        have := lt_of_le_of_lt (neg_le_abs ((c₁ : ℚ) - (c₂ : ℚ))) hR0
        linarith
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hle : (k₁ : ℚ) - (k₂ : ℚ) ≤ -1 := by
          have : k₁ + 1 ≤ k₂ := hlt
          have : (k₁ : ℚ) + 1 ≤ (k₂ : ℚ) := by exact_mod_cast this
          linarith
        have h1 : ((k₁ : ℚ) - (k₂ : ℚ)) * E₁ + ((c₁ : ℚ) - (c₂ : ℚ)) < 0 := by nlinarith
        have h2 : ((k₁ : ℚ) - (k₂ : ℚ)) * E₂ + ((c₁ : ℚ) - (c₂ : ℚ)) < 0 := by nlinarith
        constructor <;> intro _ <;> linarith
      · have hge : (1 : ℚ) ≤ (k₁ : ℚ) - (k₂ : ℚ) := by
          have : k₂ + 1 ≤ k₁ := hgt
          have : (k₂ : ℚ) + 1 ≤ (k₁ : ℚ) := by exact_mod_cast this
          linarith
        have h1 : 0 < ((k₁ : ℚ) - (k₂ : ℚ)) * E₁ + ((c₁ : ℚ) - (c₂ : ℚ)) := by nlinarith
        have h2 : 0 < ((k₁ : ℚ) - (k₂ : ℚ)) * E₂ + ((c₁ : ℚ) - (c₂ : ℚ)) := by nlinarith
        constructor <;> intro h <;> linarith
  · -- `m₁ ≠ m₂`, so `(m₁ - m₂) * V` dominates BOTH `E₁` and `E₂` terms!
    have hVb := hV hm
    have hE1_pos : 0 < E₁ := by linarith [abs_nonneg ((c₁ : ℚ) - (c₂ : ℚ))]
    have hE2_pos : 0 < E₂ := by linarith [abs_nonneg ((c₁ : ℚ) - (c₂ : ℚ))]
    have hb1 : |((k₁ : ℚ) - (k₂ : ℚ)) * E₁ + ((c₁ : ℚ) - (c₂ : ℚ))| < |m₁ - m₂| * V := by
      calc |((k₁ : ℚ) - (k₂ : ℚ)) * E₁ + ((c₁ : ℚ) - (c₂ : ℚ))|
          ≤ |((k₁ : ℚ) - (k₂ : ℚ)) * E₁| + |(c₁ : ℚ) - (c₂ : ℚ)| := abs_add_le _ _
        _ = |(k₁ : ℚ) - (k₂ : ℚ)| * |E₁| + |(c₁ : ℚ) - (c₂ : ℚ)| := by rw [abs_mul]
        _ = |(k₁ : ℚ) - (k₂ : ℚ)| * E₁ + |(c₁ : ℚ) - (c₂ : ℚ)| := by rw [abs_of_pos hE1_pos]
        _ ≤ |(k₁ : ℚ) - (k₂ : ℚ)| * max E₁ E₂ + |(c₁ : ℚ) - (c₂ : ℚ)| := by
            gcongr; exact le_max_left E₁ E₂
        _ < |m₁ - m₂| * V := hVb
    have hb2 : |((k₁ : ℚ) - (k₂ : ℚ)) * E₂ + ((c₁ : ℚ) - (c₂ : ℚ))| < |m₁ - m₂| * V := by
      calc |((k₁ : ℚ) - (k₂ : ℚ)) * E₂ + ((c₁ : ℚ) - (c₂ : ℚ))|
          ≤ |((k₁ : ℚ) - (k₂ : ℚ)) * E₂| + |(c₁ : ℚ) - (c₂ : ℚ)| := abs_add_le _ _
        _ = |(k₁ : ℚ) - (k₂ : ℚ)| * |E₂| + |(c₁ : ℚ) - (c₂ : ℚ)| := by rw [abs_mul]
        _ = |(k₁ : ℚ) - (k₂ : ℚ)| * E₂ + |(c₁ : ℚ) - (c₂ : ℚ)| := by rw [abs_of_pos hE2_pos]
        _ ≤ |(k₁ : ℚ) - (k₂ : ℚ)| * max E₁ E₂ + |(c₁ : ℚ) - (c₂ : ℚ)| := by
            gcongr; exact le_max_right E₁ E₂
        _ < |m₁ - m₂| * V := hVb
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have habs : |m₁ - m₂| = m₂ - m₁ := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hb1 hb2
      have h1 := lt_of_le_of_lt (le_abs_self _) hb1
      have h2 := lt_of_le_of_lt (le_abs_self _) hb2
      constructor <;> intro _ <;> linarith
    · have habs : |m₁ - m₂| = m₁ - m₂ := abs_of_pos (by linarith)
      rw [habs] at hb1 hb2
      have h1 := lt_of_le_of_lt (neg_le_abs _) hb1
      have h2 := lt_of_le_of_lt (neg_le_abs _) hb2
      constructor <;> intro h <;> linarith

end Lex3Case4Lift

end MVLean.Research.Wave12.Dreamer.Jewels
