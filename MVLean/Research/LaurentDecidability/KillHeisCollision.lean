import MVLean.Research.LaurentDecidability.HeisenbergImperfectAS
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Wave 6 Pod 3 (`Kill-Heis-II + Collision`): Complete Sealing of Imperfect `𝔽_p((t))` Heisenberg, Depth-`D` Towers, & Collision/Moving-Depth Probes

This module formalizes the four Wave-6 Frontier C Negative targets over `K p = 𝔽_p((t))`
(`LaurentSeries (ZMod p)`):

1. **Section 1 — Target 3A (Exact `ZHeis` / Stabilizer Theory, All-`k` Odd-`p` `H` vs. `S_4`
   Dichotomy, Inter-Scale Transporters, & Characteristic-2 Proper `S_4` Benchmark):**
   - `RHeis1_eq_inv_mul_wp_ZHeis`, `RHeis1_eq_inter_m`, `Stab_RHeis1_eq_Stab_wp_ZHeis`:
     exact `R_y^{(Heis,1)} = y⁻¹ · ℘(Z_y)` and `Stab(R_y^{(Heis,1)}) = Stab(℘(Z_y))` identities.
   - `inv_frobSum_mem_Stab_RHeis1` & `inv_frobSum_mem_Stab_RHeis1_Kp`: universal Frobenius-sum
     stabilizer theorem proving `h_y := (∑_{j=0}^{m} y₀^{p^j})⁻¹ ∈ Stab(RHeis1 p (y₀^{p^m}))`
     for all primes `p ≥ 2` and all `y₀` of depth `p²` (covering `H`, `S_4`, and char-2 `S_4^{(2)}`).
   - **All-odd-`p` `k = 1` & `k = 2` exact collisions** (`RHeis1_spoof4_k1_all_odd_p`,
     `Stab_RHeis1_spoof4_k1_all_odd_p`, `TranspHeis_spoof4_k1_all_odd_p`,
     `RHeis1_spoof4_k2_agree_above`, `Stab_RHeis1_spoof4_k2_all_odd_p`):
     unconditionally upgrading Wave 4's `d = 3, 9` checks to ALL odd primes `p ≥ 3`.
   - **Sharp All-`k ≥ 3` Break of Literal Stabilizer Equality** (`Stab_RHeis1_spoof4_ne_ge3`):
     proving that Wave 4's `k = 1, 2` literal equality FAILS for every odd prime `p ≥ 3` and
     every `k ≥ 3` (`h_H(p, k) ∈ Stab(RHeis1(t^{-p^k})) \ Stab(RHeis1(t^{-p^k} + t^{-p^{k-1}}))`),
     even though `S_4` obeys the exact same universal Frobenius-sum stabilizer law!
   - **Characteristic-2 benchmark** (`char2_naive_S4_mem_wp`, `char2_S4_4_1_mem_wp`,
     `char2_proper_S4_not_mem_wp`, `RHeis1_char2_proper_S4_k2`,
     `Stab_RHeis1_char2_proper_S4_ne_ge3`): proving `(t⁻² + t⁻¹)^{2^k}, (t⁻⁴ + t⁻¹)^{2^k} ∈ ℘(K)`,
     defining the proper non-`℘` spoof `S_4^{(2)}(k) = t^{-2^k} + t^{-2^{k-1}} + t^{-2^{k-2}}`,
     proving exact collision at `k = 2`, and proving the matching literal break at ALL `k ≥ 3`.

2. **Section 2 — Target 3B (5-Equation Cross-Coupled Heisenberg Decoupling on `K^{p^{11}} \ 𝒪`):**
   - `heis_twoscale_5eq_Kp11` & `heis_twoscale_5eq_spoof_indistinguishability`:
     universal scale `α = 1 + 1/p + 1/p² ∈ (1 + 1/p, (p+1)/(p-1))` and 4-perturbation
     Frobenius-lifting witness solving ALL FIVE coupled non-abelian equations simultaneously
     for all primes `p ≥ 2` on `K^{p^{11}} \ 𝒪` (and all 4 spoof families).

3. **Section 3 — Target 3C (Arbitrary Depth-`D` Nilpotent Wild Tower Decoupling):**
   - `triPolyTower_frob_pow_iff`: exact simultaneous Frobenius invariance for arbitrary
     strictly-triangular polynomial Artin–Schreier towers of any depth `D` and nonlinearity.
   - `nilpChain_small_fst_linearize` & `nilpChain_small_collapse`: iterated small-first-slot
     linearization for arbitrary depth-`D` nilpotent chains.
   - `triNilpTower_twoscale_decoupling` & `nilpChain_twoscale_decoupling`: moving-multiplier
     decoupling for arbitrary depth-`D` cross-coupled upper-triangular `UT_{D+1}` towers and
     linear chains on `K^{p^{2 D + 3}} \ 𝒪` (plus simultaneous both-sides depth-`D` decoupling).

4. **Section 4 — Probe 3D Lean-Formalized Kills & Moving-Depth Valuation-Trapping Wall:**
   - `heis_cross_unbounded_surjective`: universal constructive Hensel kill of
     `Heis p (w * y) (w⁻¹ * y) c` for ALL `p ≥ 2`, ALL `y ≠ 0`, and ALL `c : K p` (including `c = t * y`).
   - `heis_mul_target_iff_shift`: exact coset translate identity `{u ∈ 𝔪 | Heis p (u*y) y (t*y)} = -y⁻¹ wp(t) + RHeis1 p y`.
   - `not_heis_inv_ty_of_deep_w` & `heis_ty_pair_trapped`: sharp valuation-trapping wall showing
     `Heis p (w*y) y (t*y) ∧ Heis p (w⁻¹*y) y (t*y)` traps `-(d+1) ≤ w.order ≤ d+1` on `K^p \ 𝒪`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.KillHeisCollision

open MVLean.Research.LaurentDecidability.MovingAS
open MVLean.Research.LaurentDecidability.WittLengthTwoAS
open MVLean.Research.LaurentDecidability.HeisenbergImperfectAS

/-! ## Section 1: Target 3A — `ZHeis`, All-`k` Odd-`p` Dichotomy for `H` vs. `S_4`, Transporters, & Char-2 Benchmark -/

section Target3A

variable {p : ℕ} [Fact p.Prime]

/-- Local helper: Frobenius `x ↦ x ^ (p ^ n)` preserves `add`, `sub`, `wp`, and `Finset.sum`. -/
lemma frob_pow_add (a b : K p) (n : ℕ) : (a + b) ^ (p ^ n) = a ^ (p ^ n) + b ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

lemma frob_pow_sub (a b : K p) (n : ℕ) : (a - b) ^ (p ^ n) = a ^ (p ^ n) - b ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

lemma frob_pow_neg (a : K p) (n : ℕ) : (-a) ^ (p ^ n) = -(a ^ (p ^ n)) := by
  have h := frob_pow_sub (p := p) 0 a n
  rw [zero_sub, zero_pow (Nat.pow_pos (prime_pos (p := p))).ne', zero_sub] at h
  exact h

lemma wp_frob_pow (x : K p) (n : ℕ) : wp p (x ^ (p ^ n)) = (wp p x) ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, wp_pow_p, ih, ← pow_mul, ← pow_succ]

lemma frob_pow_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K p) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ n) = ∑ i ∈ s, (f i) ^ (p ^ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Nat.pow_pos (prime_pos (p := p))).ne']
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, frob_pow_add, ih]

lemma asZero_frob_pow {x : K p} (hx : ASZero p x) (n : ℕ) : ASZero p (x ^ (p ^ n)) := by
  rcases hx with ⟨z, rfl⟩
  exact ⟨z ^ (p ^ n), wp_frob_pow z n⟩

lemma asZero_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K p)
    (hf : ∀ i ∈ s, ASZero p (f i)) : ASZero p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using asZero_zero (p := p)
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact asZero_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma wp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K p) :
    wp p (∑ i ∈ s, f i) = ∑ i ∈ s, wp p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wp_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, wp_add, ih]

/-- Local helper: `C c * single a d = single a (c * d)`. -/
private lemma C_mul_single' (c d : ZMod p) (a : ℤ) :
    (HahnSeries.C c : K p) * HahnSeries.single a d = HahnSeries.single a (c * d) := by
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]

/-- Local helper: `single a 1 * single b 1 = single (a + b) 1`. -/
private lemma single_one_mul (a b : ℤ) :
    (HahnSeries.single a (1 : ZMod p) : K p) * HahnSeries.single b 1 = HahnSeries.single (a + b) 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

/-- Local helper: `wp p (single a c) = single (p * a) c - single a c`. -/
private lemma wp_single_eq (a : ℤ) (c : ZMod p) :
    wp p (HahnSeries.single a c : K p) = HahnSeries.single ((p : ℤ) * a) c - HahnSeries.single a c := by
  dsimp [wp]
  have h := single_pow_p_pow (p := p) a c 1
  simp only [pow_one] at h
  rw [h]

/-- Exact finite iteration identity for `wp p z = a`:
`z = z ^ (p ^ m) - ∑ r ∈ Finset.range m, a ^ (p ^ r)`. -/
theorem wp_root_iter_sub {z a : K p} (hz : wp p z = a) (m : ℕ) :
    z = z ^ (p ^ m) - ∑ r ∈ Finset.range m, a ^ (p ^ r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : z ^ (p ^ m) = z ^ (p ^ (m + 1)) - a ^ (p ^ m) := by
      have h1 : wp p (z ^ (p ^ m)) = a ^ (p ^ m) := by rw [wp_frob_pow, hz]
      dsimp [wp] at h1
      rw [← pow_mul, ← pow_succ] at h1
      linear_combination -h1
    linear_combination ih + hstep

/-! ### 1.1 Exact `ZHeis` Characterization of `RHeis1` and `Stab(RHeis1)` -/

/-- The bounded Heisenberg root space `Z_y := {z₁ ∈ K | y⁻¹ * ℘(z₁) ∈ 𝔪 ∧ z₁ * y ∈ ℘(K)}`. -/
def ZHeis (p : ℕ) [Fact p.Prime] (y : K p) : Set (K p) :=
  { z₁ | y⁻¹ * wp p z₁ ∈ m_ideal p 1 ∧ ASZero p (z₁ * y) }

/-- The inter-scale Heisenberg transporter `T(y) := {h ∈ 𝒪 | h * R_y^{(Heis,1)} ⊆ R_{y^p}^{(Heis,1)}}`. -/
def TranspHeis (p : ℕ) (y : K p) : Set (K p) :=
  { h | h ∈ O_sub p ∧ ∀ u ∈ RHeis1 p y, h * u ∈ RHeis1 p (y ^ p) }

/-- **Exact Characterization of `RHeis1 p y` via `ZHeis` (`RHeis1_eq_inv_mul_wp_ZHeis`):**
For every `y ≠ 0`, `R_y^{(Heis,1)} = y⁻¹ · ℘(Z_y)`. -/
theorem RHeis1_eq_inv_mul_wp_ZHeis {y : K p} (hy : y ≠ 0) :
    RHeis1 p y = (fun z₁ => y⁻¹ * wp p z₁) '' ZHeis p y := by
  ext u; constructor
  · rintro ⟨hu_m, z₁, z₂, hz₁, hz₂⟩
    have hu_eq : y⁻¹ * wp p z₁ = u := by rw [hz₁, mul_comm u y, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
    refine ⟨z₁, ⟨hu_eq.symm ▸ hu_m, ⟨z₂, by simpa using hz₂⟩⟩, hu_eq⟩
  · rintro ⟨z₁, ⟨hz₁_m, ⟨z₂, hz₂⟩⟩, rfl⟩
    refine ⟨hz₁_m, z₁, z₂, ?_, by simpa using hz₂⟩
    dsimp only; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]

/-- Equivalent intersection form: `R_y^{(Heis,1)} = (y⁻¹ · ℘({z₁ : z₁ y ∈ ℘(K)})) ∩ 𝔪`. -/
theorem RHeis1_eq_inter_m {y : K p} (hy : y ≠ 0) :
    RHeis1 p y = { u | u ∈ m_ideal p 1 ∧ ∃ z₁ : K p, ASZero p (z₁ * y) ∧ u = y⁻¹ * wp p z₁ } := by
  rw [RHeis1_eq_inv_mul_wp_ZHeis hy]
  ext u; constructor
  · rintro ⟨z₁, ⟨hm, has⟩, rfl⟩; exact ⟨hm, z₁, has, rfl⟩
  · rintro ⟨hm, z₁, has, rfl⟩; exact ⟨z₁, ⟨hm, has⟩, rfl⟩

/-- **Exact Stabilizer Transport (`Stab_RHeis1_eq_Stab_wp_ZHeis`):**
For every `y ≠ 0`, `Stab(R_y^{(Heis,1)}) = Stab(℘(Z_y))`. -/
theorem Stab_RHeis1_eq_Stab_wp_ZHeis {y : K p} (hy : y ≠ 0) :
    Stab p (RHeis1 p y) = Stab p (wp p '' ZHeis p y) := by
  have hyinv : y⁻¹ ≠ 0 := inv_ne_zero hy
  ext h
  change (h ∈ O_sub p ∧ ∀ u ∈ RHeis1 p y, h * u ∈ RHeis1 p y) ↔
    (h ∈ O_sub p ∧ ∀ v ∈ wp p '' ZHeis p y, h * v ∈ wp p '' ZHeis p y)
  rw [RHeis1_eq_inv_mul_wp_ZHeis hy]
  constructor
  · rintro ⟨hhO, hstab⟩
    refine ⟨hhO, ?_⟩
    rintro v ⟨z₁, hz₁, rfl⟩
    obtain ⟨z₂, hz₂, heq⟩ := hstab (y⁻¹ * wp p z₁) ⟨z₁, hz₁, rfl⟩
    dsimp only at heq
    have hmul : y⁻¹ * wp p z₂ = y⁻¹ * (h * wp p z₁) := by rw [heq]; ring
    exact ⟨z₂, hz₂, mul_left_cancel₀ hyinv hmul⟩
  · rintro ⟨hhO, hstab⟩
    refine ⟨hhO, ?_⟩
    rintro u ⟨z₁, hz₁, rfl⟩
    obtain ⟨z₂, hz₂, heq⟩ := hstab (wp p z₁) ⟨z₁, hz₁, rfl⟩
    exact ⟨z₂, hz₂, by dsimp only; rw [heq]; ring⟩

/-! ### 1.2 Universal Frobenius-Sum Stabilizer Law (`H`, `S_4`, and All `K^{p^{k-2}}` Poles of Depth `p^k`) -/

/-- The Frobenius-sum polynomial `Q(y₀, m) = ∑_{j=0}^m y₀^{p^j}`. -/
def frobSumPow (p : ℕ) (y₀ : K p) (m : ℕ) : K p :=
  ∑ j ∈ Finset.range (m + 1), y₀ ^ (p ^ j)

/-- Exact valuation of `frobSumPow p y₀ m`: if `y₀ ≠ 0` has pole depth `d₀ ≥ 1`, then
`(frobSumPow p y₀ m).orderTop = wt (-p^m * d₀)`. -/
theorem orderTop_frobSumPow {y₀ : K p} {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(d₀ : ℤ)) (m : ℕ) :
    (frobSumPow p y₀ m).orderTop = wt (-(((p ^ m : ℕ) : ℤ) * (d₀ : ℤ))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  dsimp only [frobSumPow]
  rw [Finset.sum_range_succ, add_comm]
  have hlead : (y₀ ^ (p ^ m)).orderTop = wt (-(((p ^ m : ℕ) : ℤ) * (d₀ : ℤ))) := by
    rw [orderTop_pow_of_ne_zero hy₀ (p ^ m), hord]; congr 1; ring
  apply orderTop_add_eq_wt_of_lt hlead
  apply wt_le_orderTop_finset_sum
  intro j hj
  rw [Finset.mem_range] at hj
  rw [orderTop_pow_of_ne_zero hy₀ (p ^ j), hord, wt_le_wt]
  have hlt : p ^ j < p ^ m := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj
  have hltz : ((p ^ j : ℕ) : ℤ) + 1 ≤ ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀
  nlinarith

/-- Leading coefficient of `(frobSumPow p y₀ m)⁻¹` at `p^m * d₀` when `y₀.coeff (-d₀) = 1`. -/
lemma inv_frobSumPow_mem_O_sub {y₀ : K p} {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(d₀ : ℤ)) (m : ℕ) :
    (frobSumPow p y₀ m)⁻¹ ∈ O_sub p := by
  have hQ := orderTop_frobSumPow hd₀ hy₀ hord m
  obtain ⟨hQ_ne, hQ_ord⟩ := order_eq_of_orderTop_eq_wt hQ
  change wt 0 ≤ ((frobSumPow p y₀ m)⁻¹).orderTop
  rw [orderTop_inv_eq hQ_ne, hQ_ord, neg_neg, wt_le_wt]
  positivity

/-- **Universal `t^{-p^k}` Frobenius-Sum Stabilizer Theorem (`inv_frobSum_mem_Stab_RHeis1`):**
For EVERY prime `p ≥ 2` and EVERY `k ≥ 1`, let `y_H := t^{-p^k}` and
`h_H := (∑_{j=0}^k t^{-p^j})⁻¹`. Then `h_H * R p y_H ⊆ RHeis1 p y_H`, and in particular
`h_H ∈ Stab p (RHeis1 p y_H)`! -/
theorem inv_frobSum_maps_R_to_RHeis1 (k : ℕ) :
    let y₀ : K p := HahnSeries.single (-1) 1
    let y : K p := HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1
    let h_H : K p := (frobSumPow p y₀ k)⁻¹
    h_H ∈ O_sub p ∧ ∀ u ∈ R p y, h_H * u ∈ RHeis1 p y := by
  dsimp only
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set y₀ : K p := HahnSeries.single (-1) 1
  set y : K p := HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1
  set Q : K p := frobSumPow p y₀ k
  set h_H : K p := Q⁻¹
  have hy₀_o : y₀.orderTop = wt (-1) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
  obtain ⟨hy₀_ne, hy₀_ord⟩ := order_eq_of_orderTop_eq_wt hy₀_o
  have hy_eq : y = y₀ ^ (p ^ k) := by
    dsimp only [y, y₀]; rw [single_pow_p_pow]
    exact congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod p)) (by ring)
  have hQ_o : Q.orderTop = wt (-((p ^ k : ℕ) : ℤ)) := by
    simpa using orderTop_frobSumPow (d₀ := 1) le_rfl hy₀_ne hy₀_ord k
  obtain ⟨hQ_ne, hQ_ord⟩ := order_eq_of_orderTop_eq_wt hQ_o
  have hh_o : h_H.orderTop = wt ((p ^ k : ℕ) : ℤ) := by
    dsimp only [h_H]; rw [orderTop_inv_eq hQ_ne, hQ_ord, neg_neg]
  have hhO : h_H ∈ O_sub p := inv_frobSumPow_mem_O_sub (d₀ := 1) le_rfl hy₀_ne hy₀_ord k
  refine ⟨hhO, fun u hu => ?_⟩
  refine ⟨mul_O_mem_m_ideal hhO hu.1, ?_⟩
  obtain ⟨z₁, hz₁⟩ := hu.2
  have hy_o : y.orderTop = wt (-((p ^ k : ℕ) : ℤ)) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
  have ha_m1 : h_H * u * y ∈ m_ideal p 1 := by
    change wt 1 ≤ (h_H * u * y).orderTop
    have h1 := wt_le_orderTop_mul hh_o.ge hu.1
    have h2 := wt_le_orderTop_mul h1 hy_o.ge
    exact (wt_le_wt.mpr (by omega)).trans h2
  obtain ⟨z₁', hz₁'_wp, hz₁'_m1⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl ha_m1
  set a : K p := h_H * u * y
  have hz_iter := wp_root_iter_sub hz₁'_wp (k + 1)
  have htail_m1 : z₁' ^ (p ^ (k + 1)) * y ∈ m_ideal p 1 := by
    change wt 1 ≤ (z₁' ^ (p ^ (k + 1)) * y).orderTop
    have hpow := wt_le_orderTop_pow (p ^ (k + 1)) hz₁'_m1
    have hmul := wt_le_orderTop_mul hpow hy_o.ge
    refine (wt_le_wt.mpr ?_).trans hmul
    have hpk_pos : (1 : ℤ) ≤ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow k p (prime_pos (p := p))
    have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
    have hrew : ((p ^ (k + 1) : ℕ) : ℤ) * 1 + -((p ^ k : ℕ) : ℤ) = ((p : ℤ) - 1) * ((p ^ k : ℕ) : ℤ) := by
      push_cast [pow_succ]; ring
    simp only [Nat.cast_one]
    nlinarith
  have hsum_as : ASZero p ((∑ r ∈ Finset.range (k + 1), a ^ (p ^ r)) * y - a * Q) := by
    rw [Finset.sum_mul]
    have hQ_rew : Q = ∑ r ∈ Finset.range (k + 1), y₀ ^ (p ^ (k - r)) := by
      dsimp only [Q, frobSumPow]
      refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr; rw [Finset.mem_range] at hr; exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_range] at hj; congr 2; omega
    rw [hQ_rew, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply asZero_finset_sum
    intro r hr
    rw [Finset.mem_range] at hr
    have hterm : a ^ (p ^ r) * y = (a * y₀ ^ (p ^ (k - r))) ^ (p ^ r) := by
      rw [mul_pow a (y₀ ^ (p ^ (k - r))) (p ^ r), ← pow_mul, ← pow_add, show (k - r) + r = k by omega, ← hy_eq]
    rw [hterm]
    exact asZero_pow_p_pow_sub (a * y₀ ^ (p ^ (k - r))) r
  have haQ_wp : ASZero p (a * Q) := by
    have haQ_eq : a * Q = wp p z₁ := by
      dsimp only [a, h_H]
      have : Q⁻¹ * u * y * Q = (Q⁻¹ * Q) * (u * y) := by ring
      rw [this, inv_mul_cancel₀ hQ_ne, one_mul, hz₁]
    rw [haQ_eq]; exact ⟨z₁, rfl⟩
  have hsec_as : ASZero p (z₁' * y) := by
    have hrew : z₁' * y = z₁' ^ (p ^ (k + 1)) * y - ((∑ r ∈ Finset.range (k + 1), a ^ (p ^ r)) * y - a * Q) - a * Q := by
      conv_lhs => rw [hz_iter]
      ring
    rw [hrew]
    exact asZero_sub (asZero_sub (asZero_of_mem_m htail_m1) hsum_as) haQ_wp
  obtain ⟨z₂, hz₂⟩ := hsec_as
  exact ⟨z₁', z₂, hz₁'_wp, by simpa using hz₂⟩

theorem inv_frobSum_mem_Stab_RHeis1 (k : ℕ) :
    (frobSumPow p (HahnSeries.single (-1) 1) k)⁻¹ ∈
      Stab p (RHeis1 p (HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1)) := by
  obtain ⟨hO, hmap⟩ := inv_frobSum_maps_R_to_RHeis1 (p := p) k
  exact ⟨hO, fun u hu => hmap u (RHeis1_subset_R _ hu)⟩

/-- **Universal `p²`-Minimum Valuation Lemma (`RHeis1_subset_m_p_sq`):**
For EVERY prime `p ≥ 2`, EVERY `m : ℕ`, and EVERY `y : K p` of pole depth `p^(m + 2)`,
every `u ∈ RHeis1 p y` lies in `𝔪^{p²}`! -/
theorem RHeis1_subset_m_p_sq {y : K p} {m : ℕ} (hy : y ≠ 0)
    (hord : y.order = -((p ^ (m + 2) : ℕ) : ℤ)) :
    RHeis1 p y ⊆ m_ideal p (p ^ 2) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hy_o : y.orderTop = wt (-((p ^ (m + 2) : ℕ) : ℤ)) := by rw [orderTop_eq_wt_order hy, hord]
  intro u hu
  by_contra hnot
  have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
  have hu_ge1 : 1 ≤ u.order := by
    have h1 : wt 1 ≤ u.orderTop := hu.1
    rwa [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
  have hu_lt : u.order < ((p ^ 2 : ℕ) : ℤ) := by
    change ¬ wt ((p ^ 2 : ℕ) : ℤ) ≤ u.orderTop at hnot
    rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
  lift u.order to ℕ using (by omega) with r hr_eq
  have hr_ge1 : 1 ≤ r := by omega
  have hr_lt : r < p ^ 2 := by exact_mod_cast hu_lt
  have hp2_le : p ^ 2 ≤ p ^ (m + 2) := Nat.pow_le_pow_right hp (by omega)
  have huy_o : (u * y).orderTop = wt ((r : ℤ) - ((p ^ (m + 2) : ℕ) : ℤ)) := by
    rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, ← hr_eq, hy_o, ← wt_add]; rfl
  obtain ⟨huy_ne, huy_ord⟩ := order_eq_of_orderTop_eq_wt huy_o
  obtain ⟨z₁, z₂, hz₁, hz₂⟩ := hu.2
  have hpdvd_uy : (p : ℤ) ∣ (u * y).order := by
    by_contra hnd
    exact not_asZero_of_order_neg_not_dvd huy_ne (by rw [huy_ord]; omega) hnd ⟨z₁, hz₁⟩
  have hpdvd_r : p ∣ r := by
    rw [huy_ord] at hpdvd_uy
    have hpm : (p : ℤ) ∣ ((p ^ (m + 2) : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : m + 2 ≠ 0)
    have hr_dvd : (p : ℤ) ∣ (r : ℤ) := by
      have : (r : ℤ) = ((r : ℤ) - ((p ^ (m + 2) : ℕ) : ℤ)) + ((p ^ (m + 2) : ℕ) : ℤ) := by ring
      rw [this]; exact dvd_add hpdvd_uy hpm
    exact Int.ofNat_dvd.mp hr_dvd
  obtain ⟨q, hq⟩ := hpdvd_r
  have hq_ge1 : 1 ≤ q := by
    by_contra h0; have : q = 0 := by omega
    subst this; simp at hq; omega
  have hq_lt : q < p := by
    have : p * q < p * p := by rw [← hq, ← sq]; exact hr_lt
    exact Nat.lt_of_mul_lt_mul_left this
  have hq_ndvd : ¬ p ∣ q := fun hd => absurd (Nat.le_of_dvd hq_ge1 hd) (by omega)
  have hz₁_ne : z₁ ≠ 0 := by intro hz; rw [hz, wp_zero] at hz₁; exact huy_ne hz₁.symm
  have hz₁_neg : z₁.order < 0 := by
    by_contra hnn; push Not at hnn
    have hzO : z₁ ∈ O_sub p := by change wt 0 ≤ _; rw [orderTop_eq_wt_order hz₁_ne, wt_le_wt]; exact hnn
    have hwpO : wp p z₁ ∈ O_sub p := sub_mem_O_sub (pow_p_mem_O_sub hzO) hzO
    rw [hz₁] at hwpO; change wt 0 ≤ (u * y).orderTop at hwpO
    rw [huy_o, wt_le_wt] at hwpO; omega
  have hlt_zp : (z₁ ^ p).orderTop < z₁.orderTop := by
    rw [orderTop_pow_of_ne_zero hz₁_ne p, orderTop_eq_wt_order hz₁_ne, wt_lt_wt]; nlinarith
  have hwp_o : (wp p z₁).orderTop = (z₁ ^ p).orderTop := by
    rw [wp, sub_eq_add_neg]; exact HahnSeries.orderTop_add_eq_left (by simpa [HahnSeries.orderTop_neg] using hlt_zp)
  rw [hz₁, huy_o, orderTop_pow_of_ne_zero hz₁_ne p, wt_eq_wt] at hwp_o
  have hz₁_ord : z₁.order = (q : ℤ) - ((p ^ (m + 1) : ℕ) : ℤ) := by
    have hmul : (p : ℤ) * z₁.order = (p : ℤ) * ((q : ℤ) - ((p ^ (m + 1) : ℕ) : ℤ)) := by
      rw [← hwp_o, hq]; push_cast [pow_succ]; ring
    exact mul_left_cancel₀ (by exact_mod_cast prime_ne_zero (p := p)) hmul
  have hz1y_o : (z₁ * y).orderTop = wt ((q : ℤ) - ((p ^ (m + 1) : ℕ) : ℤ) - ((p ^ (m + 2) : ℕ) : ℤ)) := by
    rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hz₁_ne, hz₁_ord, hy_o, ← wt_add]; rfl
  obtain ⟨hz1y_ne, hz1y_ord⟩ := order_eq_of_orderTop_eq_wt hz1y_o
  have hpm1_ge : p ≤ p ^ (m + 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp (by omega)
  have hz1y_neg : (z₁ * y).order < 0 := by rw [hz1y_ord]; omega
  have hz1y_ndvd : ¬ (p : ℤ) ∣ (z₁ * y).order := by
    rw [hz1y_ord]
    intro hd
    have hd1 : (p : ℤ) ∣ ((p ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : m + 1 ≠ 0)
    have hd2 : (p : ℤ) ∣ ((p ^ (m + 2) : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : m + 2 ≠ 0)
    have hq_dvd : (p : ℤ) ∣ (q : ℤ) := by
      have : (q : ℤ) = ((q : ℤ) - ((p ^ (m + 1) : ℕ) : ℤ) - ((p ^ (m + 2) : ℕ) : ℤ)) +
          ((p ^ (m + 1) : ℕ) : ℤ) + ((p ^ (m + 2) : ℕ) : ℤ) := by ring
      rw [this]; exact dvd_add (dvd_add hd hd1) hd2
    exact hq_ndvd (Int.ofNat_dvd.mp hq_dvd)
  exact not_asZero_of_order_neg_not_dvd hz1y_ne hz1y_neg hz1y_ndvd ⟨z₂, by simpa using hz₂⟩

/-- **Universal `K^{p^{k-2}}` Frobenius-Sum Stabilizer Law (`inv_frobSum_mem_Stab_RHeis1_Kp`):**
For EVERY prime `p ≥ 2`, EVERY `m : ℕ` (depth `p^(m + 2)`), and EVERY `y₀ ≠ 0` of pole depth `p²`
(simultaneously covering `H = t^{-p^k}`, odd-`p` `S_4 = t^{-p^k} + t^{-p^{k-1}}`, AND
char-2 `S_4^{(2)} = t^{-2^k} + t^{-2^{k-1}} + t^{-2^{k-2}}` for all `k = m + 2 ≥ 2`!):
`(∑_{j=0}^m y₀^{p^j})⁻¹ ∈ Stab p (RHeis1 p (y₀ ^ (p ^ m)))`! -/
theorem inv_frobSum_mem_Stab_RHeis1_Kp {y₀ : K p} (hy₀ : y₀ ≠ 0)
    (hord₀ : y₀.order = -((p ^ 2 : ℕ) : ℤ)) (m : ℕ) :
    (frobSumPow p y₀ m)⁻¹ ∈ Stab p (RHeis1 p (y₀ ^ (p ^ m))) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set y : K p := y₀ ^ (p ^ m)
  set Q : K p := frobSumPow p y₀ m
  set h : K p := Q⁻¹
  have hp2_ge1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp
  have hy_ne : y ≠ 0 := pow_ne_zero _ hy₀
  have hy_ord : y.order = -((p ^ (m + 2) : ℕ) : ℤ) := by
    dsimp only [y]; rw [order_pow_eq, hord₀]; push_cast [pow_add]; ring
  have hy_o : y.orderTop = wt (-((p ^ (m + 2) : ℕ) : ℤ)) := by rw [orderTop_eq_wt_order hy_ne, hy_ord]
  have hQ_o : Q.orderTop = wt (-((p ^ (m + 2) : ℕ) : ℤ)) := by
    have h1 := orderTop_frobSumPow hp2_ge1 hy₀ hord₀ m
    simpa [pow_add, Nat.cast_mul, mul_comm] using h1
  obtain ⟨hQ_ne, hQ_ord⟩ := order_eq_of_orderTop_eq_wt hQ_o
  have hh_o : h.orderTop = wt ((p ^ (m + 2) : ℕ) : ℤ) := by
    dsimp only [h]; rw [orderTop_inv_eq hQ_ne, hQ_ord, neg_neg]
  have hhO : h ∈ O_sub p := inv_frobSumPow_mem_O_sub hp2_ge1 hy₀ hord₀ m
  refine ⟨hhO, fun u hu => ?_⟩
  have hu_p2 : u ∈ m_ideal p (p ^ 2) := RHeis1_subset_m_p_sq hy_ne hy_ord hu
  refine ⟨mul_O_mem_m_ideal hhO hu.1, ?_⟩
  obtain ⟨z₁, _, hz₁, _⟩ := hu.2
  have ha_p2 : h * u * y ∈ m_ideal p (p ^ 2) := by
    change wt ((p ^ 2 : ℕ) : ℤ) ≤ (h * u * y).orderTop
    have h1 := wt_le_orderTop_mul hh_o.ge hu_p2
    have h2 := wt_le_orderTop_mul h1 hy_o.ge
    exact (wt_le_wt.mpr (by omega)).trans h2
  obtain ⟨z₁', hz₁'_wp, hz₁'_p2⟩ := exists_wp_root_of_mem_m hp2_ge1 ha_p2
  set a : K p := h * u * y
  have hz_iter := wp_root_iter_sub hz₁'_wp (m + 1)
  have htail_m1 : z₁' ^ (p ^ (m + 1)) * y ∈ m_ideal p 1 := by
    change wt 1 ≤ (z₁' ^ (p ^ (m + 1)) * y).orderTop
    have hpow := wt_le_orderTop_pow (p ^ (m + 1)) hz₁'_p2
    have hmul := wt_le_orderTop_mul hpow hy_o.ge
    refine (wt_le_wt.mpr ?_).trans hmul
    have hpm2_ge1 : (1 : ℤ) ≤ ((p ^ (m + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow (m + 2) p hp
    have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
    have hrew : ((p ^ (m + 1) : ℕ) : ℤ) * ((p ^ 2 : ℕ) : ℤ) + -((p ^ (m + 2) : ℕ) : ℤ) =
        ((p : ℤ) - 1) * ((p ^ (m + 2) : ℕ) : ℤ) := by
      push_cast [pow_add, pow_succ, sq]; ring
    nlinarith
  have hsum_as : ASZero p ((∑ r ∈ Finset.range (m + 1), a ^ (p ^ r)) * y - a * Q) := by
    rw [Finset.sum_mul]
    have hQ_rew : Q = ∑ r ∈ Finset.range (m + 1), y₀ ^ (p ^ (m - r)) := by
      dsimp only [Q, frobSumPow]
      refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr; rw [Finset.mem_range] at hr; exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_range] at hj; congr 2; omega
    rw [hQ_rew, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply asZero_finset_sum
    intro r hr
    rw [Finset.mem_range] at hr
    have hterm : a ^ (p ^ r) * y = (a * y₀ ^ (p ^ (m - r))) ^ (p ^ r) := by
      rw [mul_pow a (y₀ ^ (p ^ (m - r))) (p ^ r), ← pow_mul, ← pow_add, show (m - r) + r = m by omega]
    rw [hterm]
    exact asZero_pow_p_pow_sub (a * y₀ ^ (p ^ (m - r))) r
  have haQ_wp : ASZero p (a * Q) := by
    have haQ_eq : a * Q = wp p z₁ := by
      dsimp only [a, h]
      have : Q⁻¹ * u * y * Q = (Q⁻¹ * Q) * (u * y) := by ring
      rw [this, inv_mul_cancel₀ hQ_ne, one_mul, hz₁]
    rw [haQ_eq]; exact ⟨z₁, rfl⟩
  have hsec_as : ASZero p (z₁' * y) := by
    have hrew : z₁' * y = z₁' ^ (p ^ (m + 1)) * y - ((∑ r ∈ Finset.range (m + 1), a ^ (p ^ r)) * y - a * Q) - a * Q := by
      conv_lhs => rw [hz_iter]
      ring
    rw [hrew]
    exact asZero_sub (asZero_sub (asZero_of_mem_m htail_m1) hsum_as) haQ_wp
  obtain ⟨z₂, hz₂⟩ := hsec_as
  exact ⟨z₁', z₂, hz₁'_wp, by simpa using hz₂⟩

/-! ### 1.3 All-Odd-`p` `k = 1` Exact Kernel, Stabilizer, & Inter-Scale Transporter Collision -/

/-- Exact characterization of `RHeis1 p y` at depth `p` for odd primes `p ≥ 3` whenever
`y ≡ a · t⁻¹ (mod ℘)` (`a ≠ 0`) and `t^{2p-1} ∈ RHeis1 p y`: `RHeis1 p y = 𝔽_p · t^{2p-1} + 𝔪^{2p+1}`. -/
private lemma RHeis1_depth_p_char (hp3 : 3 ≤ p) {y : K p} {a : ZMod p} (ha : a ≠ 0)
    (hyo : y.orderTop = wt (-(p : ℤ)))
    (hy_as : ASEq p y (HahnSeries.C a * HahnSeries.single (-1) 1))
    (ht_mem : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1 ∈ RHeis1 p y) :
    ∀ u : K p, u ∈ RHeis1 p y ↔
      ∃ c : ZMod p, u - HahnSeries.C c * HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1 ∈ m_ideal p (2 * p + 1) := by
  have hy_ne : y ≠ 0 := (order_eq_of_orderTop_eq_wt hyo).1
  have hy_ord : y.order = -(p : ℤ) := (order_eq_of_orderTop_eq_wt hyo).2
  intro u; constructor
  · intro hu
    have hu_mp1 : u ∈ m_ideal p (p + 1) := by
      have huR : u ∈ R p y := RHeis1_subset_R y hu
      by_contra hnot
      have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
      have hu_ge1 : 1 ≤ u.order := by
        have h1 : wt 1 ≤ u.orderTop := hu.1; rwa [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
      have hu_le : u.order ≤ (p : ℤ) := by
        change ¬ wt ((p + 1 : ℕ) : ℤ) ≤ u.orderTop at hnot
        rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
      have huy_o : (u * y).orderTop = wt (u.order - (p : ℤ)) := by
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hyo, ← wt_add]; rfl
      obtain ⟨huy_ne, huy_ord⟩ := order_eq_of_orderTop_eq_wt huy_o
      by_cases hup : u.order = (p : ℤ)
      · have huyO : u * y ∈ O_sub p := by change wt 0 ≤ _; rw [huy_o, hup, sub_self]
        have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O huyO huR.2
        rw [show (0 : ℤ) = (u * y).order by rw [huy_ord, hup]; omega] at h0
        exact coeff_order_ne_zero' huy_ne h0
      · have hneg : (u * y).order < 0 := by rw [huy_ord]; omega
        have hndvd : ¬ (p : ℤ) ∣ (u * y).order := by
          rw [huy_ord]
          intro hd
          have h1 : (p : ℤ) ∣ u.order := by
            have : u.order = (u.order - (p : ℤ)) + (p : ℤ) := by ring
            rw [this]; exact dvd_add hd (dvd_refl _)
          obtain ⟨q, hq⟩ := h1
          have hq_pos : 1 ≤ q := by nlinarith
          nlinarith
        exact not_asZero_of_order_neg_not_dvd huy_ne hneg hndvd huR.2
    have hu_m2p1 : u ∈ m_ideal p (2 * p - 1) := by
      by_contra hnot
      have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
      have hu_ge : ((p + 1 : ℕ) : ℤ) ≤ u.order := by
        have h1 : wt ((p + 1 : ℕ) : ℤ) ≤ u.orderTop := hu_mp1
        rwa [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
      have hu_lt : u.order < ((2 * p - 1 : ℕ) : ℤ) := by
        change ¬ wt ((2 * p - 1 : ℕ) : ℤ) ≤ u.orderTop at hnot
        rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
      have huy_m1 : u * y ∈ m_ideal p 1 := by
        change wt 1 ≤ (u * y).orderTop
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu_mp1 hyo.ge)
      obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy_m1
      have hz_id : z₁ = z₁ ^ p - u * y := by have h := hz₁; dsimp [wp] at h; linear_combination -h
      have hz1py_O : z₁ ^ p * y ∈ O_sub p := by
        change wt 0 ≤ (z₁ ^ p * y).orderTop
        have hp_o : wt (p : ℤ) ≤ (z₁ ^ p).orderTop := by simpa using wt_le_orderTop_pow p (show wt 1 ≤ z₁.orderTop from hz₁m)
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hp_o hyo.ge)
      have huy2_o : (-(u * y) * y).orderTop = wt (u.order - 2 * (p : ℤ)) := by
        rw [neg_mul, HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
          orderTop_eq_wt_order hu_ne, hyo, ← wt_add, ← wt_add]; congr 1; ring
      obtain ⟨k, hk⟩ := (heis_iff_exists_zmod hz₁).mp hu.2
      have hk' : ASZero p (-(u * y) * y + (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1)) := by
        have hrew : -(u * y) * y + (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1) =
            ((z₁ + HahnSeries.C k) * y + 0) - HahnSeries.C k * (y - HahnSeries.C a * HahnSeries.single (-1) 1) := by
          rw [map_mul]; linear_combination -y * hz_id
        rw [hrew]; exact asZero_sub hk (asZero_C_mul k hy_as)
      have hrest_ge : wt (-1) ≤ (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1).orderTop := by
        have h1 : wt (-1) ≤ (HahnSeries.single (-1) (1 : ZMod p)).orderTop := by
          rw [orderTop_single_wt one_ne_zero]
        exact wt_le_orderTop_add_same ((wt_le_wt.mpr (by omega)).trans hz1py_O)
          ((wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub _) h1))
      have htot_o : (-(u * y) * y + (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1)).orderTop =
          wt (u.order - 2 * (p : ℤ)) :=
        orderTop_add_eq_wt_of_lt huy2_o ((wt_le_wt.mpr (by omega)).trans hrest_ge)
      obtain ⟨htot_ne, htot_ord⟩ := order_eq_of_orderTop_eq_wt htot_o
      have hneg : (-(u * y) * y + (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1)).order < 0 := by
        rw [htot_ord]; omega
      have hndvd : ¬ (p : ℤ) ∣ (-(u * y) * y + (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1)).order := by
        rw [htot_ord]
        intro hd
        have h1 : (p : ℤ) ∣ u.order := by
          have : u.order = (u.order - 2 * (p : ℤ)) + 2 * (p : ℤ) := by ring
          rw [this]; exact dvd_add hd ⟨2, by ring⟩
        obtain ⟨q, hq⟩ := h1
        have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
        have hu_ge' : (p : ℤ) + 1 ≤ u.order := by exact_mod_cast hu_ge
        have hu_lt' : u.order < 2 * (p : ℤ) - 1 := by omega
        have hq2 : 2 ≤ q := by nlinarith
        nlinarith
      exact not_asZero_of_order_neg_not_dvd htot_ne hneg hndvd hk'
    refine ⟨u.coeff ((2 * p - 1 : ℕ) : ℤ), ?_⟩
    set v : K p := u - HahnSeries.C (u.coeff ((2 * p - 1 : ℕ) : ℤ)) * HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1
    have hv_in : v ∈ RHeis1 p y := sub_mem_RHeis1 hu (C_mul_mem_RHeis1 _ ht_mem)
    have hv_m2p : v ∈ m_ideal p (2 * p) := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hn' : n < ((2 * p - 1 : ℕ) : ℤ) ∨ n = ((2 * p - 1 : ℕ) : ℤ) := by omega
      rcases hn' with hlt | rfl
      · dsimp only [v]
        rw [HahnSeries.coeff_sub, (mem_m_ideal_iff_coeff_lt_zero (2 * p - 1) u).mp hu_m2p1 n hlt,
          C_mul_single', HahnSeries.coeff_single]
        simp [ne_of_lt hlt]
      · dsimp only [v]
        rw [HahnSeries.coeff_sub, C_mul_single', HahnSeries.coeff_single]; simp
    by_contra hnot
    have hv_ne : v ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
    have hv_ord : v.order = ((2 * p : ℕ) : ℤ) := by
      have h1 : wt ((2 * p : ℕ) : ℤ) ≤ v.orderTop := hv_m2p
      rw [orderTop_eq_wt_order hv_ne, wt_le_wt] at h1
      change ¬ wt ((2 * p + 1 : ℕ) : ℤ) ≤ v.orderTop at hnot
      rw [orderTop_eq_wt_order hv_ne, wt_le_wt] at hnot; omega
    have hvy_mp : v * y ∈ m_ideal p p := by
      change wt (p : ℤ) ≤ (v * y).orderTop
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hv_m2p hyo.ge)
    have hlin_margin : (1 : ℤ) ≤ (p : ℤ) * (p : ℤ) - (p : ℤ) := by nlinarith
    obtain ⟨k, hk⟩ := (heis_small_fst_linearize (A := p) (D := p) (by omega) hvy_mp hyo.ge hlin_margin).mp hv_in.2
    have hk' : ASZero p (-(v * y) * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1) := by
      have hrew : -(v * y) * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1 =
          (-(v * y) * y + 0 + HahnSeries.C k * y) - HahnSeries.C k * (y - HahnSeries.C a * HahnSeries.single (-1) 1) := by
        rw [map_mul]; ring
      rw [hrew]; exact asZero_sub hk (asZero_C_mul k hy_as)
    have hvy2_o : (-(v * y) * y).orderTop = wt 0 := by
      rw [neg_mul, HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
        orderTop_eq_wt_order hv_ne, hv_ord, hyo, ← wt_add, ← wt_add]; congr 1; push_cast; ring
    by_cases hk0 : k = 0
    · subst hk0; simp only [zero_mul, map_zero, add_zero] at hk'
      have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (by change wt 0 ≤ _; rw [hvy2_o]) hk'
      obtain ⟨hne0, ho0⟩ := order_eq_of_orderTop_eq_wt hvy2_o
      rw [← ho0] at h0; exact coeff_order_ne_zero' hne0 h0
    · have hka_ne : k * a ≠ 0 := mul_ne_zero hk0 ha
      have hterm_o : (HahnSeries.C (k * a) * HahnSeries.single (-1) 1).orderTop = wt (-1) := by
        rw [C_mul_single', mul_one]; exact orderTop_single_wt hka_ne
      have htot_o : (-(v * y) * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1).orderTop = wt (-1) := by
        rw [add_comm]; exact orderTop_add_eq_wt_of_lt hterm_o (by rw [hvy2_o, wt_le_wt]; omega)
      obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt htot_o
      exact not_asZero_of_order_neg_not_dvd hne (by rw [ho]; omega)
        (by rw [ho, dvd_neg]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hk'
  · rintro ⟨c, hrem⟩
    have hrew : u = HahnSeries.C c * HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1 +
        (u - HahnSeries.C c * HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1) := by ring
    rw [hrew]
    exact add_mem_RHeis1 (C_mul_mem_RHeis1 c ht_mem) (m_pow_subset_RHeis1 hy_ne hy_ord hrem)

/-- **All-Odd-`p` `k = 1` Exact Kernel Collision (`RHeis1_spoof4_k1_all_odd_p`):**
For EVERY odd prime `p ≥ 3`, `RHeis1 p (t^{-p} + t^{-1}) = RHeis1 p (t^{-p})`! -/
theorem RHeis1_spoof4_k1_all_odd_p (hp3 : 3 ≤ p) :
    RHeis1 p (HahnSeries.single (-(p : ℤ)) 1 + HahnSeries.single (-1) 1) =
    RHeis1 p (HahnSeries.single (-(p : ℤ)) 1) := by
  set y₁ : K p := HahnSeries.single (-(p : ℤ)) 1
  set y₄ : K p := HahnSeries.single (-(p : ℤ)) 1 + HahnSeries.single (-1) 1
  have hy₁_o : y₁.orderTop = wt (-(p : ℤ)) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hy₄_o : y₄.orderTop = wt (-(p : ℤ)) :=
    orderTop_add_eq_wt_of_lt hy₁_o (by rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), wt_le_wt]; omega)
  have hwp_t1 : wp p (HahnSeries.single (-1) (1 : ZMod p)) =
      HahnSeries.single (-(p : ℤ)) 1 - HahnSeries.single (-1) 1 := by
    rw [wp_single_eq]
    exact congrArg (fun x => x - HahnSeries.single (-1) 1)
      (congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod p)) (by ring))
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hy₁_as : ASEq p y₁ (HahnSeries.C 1 * HahnSeries.single (-1) 1) :=
    ⟨HahnSeries.single (-1) 1, by rw [hwp_t1, HahnSeries.C.map_one, one_mul]⟩
  have hy₄_as : ASEq p y₄ (HahnSeries.C 2 * HahnSeries.single (-1) 1) := by
    refine ⟨HahnSeries.single (-1) 1, ?_⟩
    rw [hwp_t1]
    have hC2 : (HahnSeries.C (2 : ZMod p) : K p) = 2 := by
      have : (2 : ZMod p) = 1 + 1 := by norm_num
      rw [this, map_add, HahnSeries.C.map_one]; ring
    rw [hC2]; dsimp only [y₄]; ring
  have ht_in_y1 : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1 ∈ RHeis1 p y₁ := by
    refine ⟨by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega, ?_⟩
    have huy : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) (1 : ZMod p) * y₁ =
        HahnSeries.single ((p - 1 : ℕ) : ℤ) 1 := by
      dsimp only [y₁]; rw [single_one_mul, show ((2 * p - 1 : ℕ) : ℤ) + -(p : ℤ) = ((p - 1 : ℕ) : ℤ) by omega]
    have huy_m : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) (1 : ZMod p) * y₁ ∈ m_ideal p (p - 1) := by
      rw [huy]; change wt ((p - 1 : ℕ) : ℤ) ≤ _; rw [orderTop_single_wt one_ne_zero]
    have hmargin : (1 : ℤ) ≤ (p : ℤ) * ((p - 1 : ℕ) : ℤ) - (p : ℤ) := by
      have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [h1]; nlinarith
    rw [heis_small_fst_linearize (A := p - 1) (D := p) (by omega) huy_m hy₁_o.ge hmargin]
    refine ⟨1, ?_⟩
    rw [huy, HahnSeries.C.map_one, add_zero, neg_mul, one_mul]
    have hm : HahnSeries.single ((p - 1 : ℕ) : ℤ) (1 : ZMod p) * y₁ = HahnSeries.single (-1) 1 := by
      dsimp only [y₁]; rw [single_one_mul, show ((p - 1 : ℕ) : ℤ) + -(p : ℤ) = -1 by omega]
    rw [hm]; exact ⟨HahnSeries.single (-1) 1, by rw [hwp_t1]; dsimp only [y₁]; ring⟩
  have ht_in_y4 : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1 ∈ RHeis1 p y₄ := by
    refine ⟨by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega, ?_⟩
    have huy : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) (1 : ZMod p) * y₄ =
        HahnSeries.single ((p - 1 : ℕ) : ℤ) 1 + HahnSeries.single ((2 * p - 2 : ℕ) : ℤ) 1 := by
      dsimp only [y₄]; rw [mul_add, single_one_mul, single_one_mul,
        show ((2 * p - 1 : ℕ) : ℤ) + -(p : ℤ) = ((p - 1 : ℕ) : ℤ) by omega,
        show ((2 * p - 1 : ℕ) : ℤ) + -1 = ((2 * p - 2 : ℕ) : ℤ) by omega]
    have huy_m : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) (1 : ZMod p) * y₄ ∈ m_ideal p (p - 1) := by
      rw [huy]; exact add_mem_m_ideal
        (by change wt ((p - 1 : ℕ) : ℤ) ≤ _; rw [orderTop_single_wt one_ne_zero])
        (by change wt ((p - 1 : ℕ) : ℤ) ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    have hmargin : (1 : ℤ) ≤ (p : ℤ) * ((p - 1 : ℕ) : ℤ) - (p : ℤ) := by
      have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [h1]; nlinarith
    rw [heis_small_fst_linearize (A := p - 1) (D := p) (by omega) huy_m hy₄_o.ge hmargin]
    refine ⟨(2 : ZMod p)⁻¹, ?_⟩
    rw [huy, add_zero, neg_mul]
    have hprod : (HahnSeries.single ((p - 1 : ℕ) : ℤ) (1 : ZMod p) +
        HahnSeries.single ((2 * p - 2 : ℕ) : ℤ) 1) * y₄ =
        HahnSeries.single (-1) 1 + (HahnSeries.single ((p - 2 : ℕ) : ℤ) 1 +
          HahnSeries.single ((p - 2 : ℕ) : ℤ) 1 + HahnSeries.single ((2 * p - 3 : ℕ) : ℤ) 1) := by
      dsimp only [y₄]
      rw [add_mul, mul_add, mul_add, single_one_mul, single_one_mul, single_one_mul, single_one_mul]
      have e1 : ((p - 1 : ℕ) : ℤ) + -(p : ℤ) = -1 := by omega
      have e2 : ((p - 1 : ℕ) : ℤ) + -1 = ((p - 2 : ℕ) : ℤ) := by omega
      have e3 : ((2 * p - 2 : ℕ) : ℤ) + -(p : ℤ) = ((p - 2 : ℕ) : ℤ) := by omega
      have e4 : ((2 * p - 2 : ℕ) : ℤ) + -1 = ((2 * p - 3 : ℕ) : ℤ) := by omega
      rw [e1, e2, e3, e4]; ring
    have htail_m1 : -(HahnSeries.single ((p - 2 : ℕ) : ℤ) (1 : ZMod p) +
        HahnSeries.single ((p - 2 : ℕ) : ℤ) 1 + HahnSeries.single ((2 * p - 3 : ℕ) : ℤ) 1) ∈ m_ideal p 1 := by
      refine neg_mem_m_ideal (add_mem_m_ideal (add_mem_m_ideal ?_ ?_) ?_)
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
    have hC2inv : (HahnSeries.C (2 : ZMod p)⁻¹ : K p) * 2 = 1 := by
      have h2 : (2 : K p) = HahnSeries.C (2 : ZMod p) := by
        have : (2 : ZMod p) = 1 + 1 := by norm_num
        rw [this, map_add, HahnSeries.C.map_one]; ring
      rw [h2, ← map_mul, inv_mul_cancel₀ h2ne, HahnSeries.C.map_one]
    have hrew : -((HahnSeries.single ((p - 1 : ℕ) : ℤ) (1 : ZMod p) +
          HahnSeries.single ((2 * p - 2 : ℕ) : ℤ) 1) * y₄) + HahnSeries.C (2 : ZMod p)⁻¹ * y₄ =
        HahnSeries.C (2 : ZMod p)⁻¹ * wp p (HahnSeries.single (-1) 1) +
        (-(HahnSeries.single ((p - 2 : ℕ) : ℤ) 1 + HahnSeries.single ((p - 2 : ℕ) : ℤ) 1 +
          HahnSeries.single ((2 * p - 3 : ℕ) : ℤ) 1)) := by
      rw [hprod, hwp_t1]; dsimp only [y₄]
      linear_combination HahnSeries.single (-1) (1 : ZMod p) * hC2inv
    rw [hrew]; exact asZero_add (asZero_C_mul _ ⟨_, rfl⟩) (asZero_of_mem_m htail_m1)
  ext u
  rw [RHeis1_depth_p_char hp3 h2ne hy₄_o hy₄_as ht_in_y4 u,
    RHeis1_depth_p_char hp3 one_ne_zero hy₁_o hy₁_as ht_in_y1 u]

/-- **All-Odd-`p` `k = 1` Exact Stabilizer Collision (`Stab_RHeis1_spoof4_k1_all_odd_p`):** -/
theorem Stab_RHeis1_spoof4_k1_all_odd_p (hp3 : 3 ≤ p) :
    Stab p (RHeis1 p (HahnSeries.single (-(p : ℤ)) 1 + HahnSeries.single (-1) 1)) =
    Stab p (RHeis1 p (HahnSeries.single (-(p : ℤ)) 1)) := by
  rw [RHeis1_spoof4_k1_all_odd_p hp3]

/-! ### 1.4 All-Odd-`p` `k = 2` Exact Stabilizer Collision & `k = 1` Inter-Scale Transporter Collision -/

/-- Helper for `k = 2`: both `y₁ = t^{-p²}` and `y₄ = t^{-p²} + t^{-p}` satisfy
`RHeis1 p y ⊆ 𝔪^{p² + p}` for every odd prime `p ≥ 3`. -/
private lemma RHeis1_k2_subset_m_p2_add_p (hp3 : 3 ≤ p) {y : K p} {a : ZMod p}
    (hyo : y.orderTop = wt (-((p ^ 2 : ℕ) : ℤ)))
    (hy_as : ASEq p y (HahnSeries.C a * HahnSeries.single (-1) 1)) :
    RHeis1 p y ⊆ m_ideal p (p ^ 2 + p) := by
  obtain ⟨hy_ne, hy_ord⟩ := order_eq_of_orderTop_eq_wt hyo
  intro u hu
  have hu_p2 : u ∈ m_ideal p (p ^ 2) := RHeis1_subset_m_p_sq (m := 0) hy_ne (by simpa using hy_ord) hu
  have hu_p2_1 : u ∈ m_ideal p (p ^ 2 + 1) := by
    by_contra hnot
    have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
    have hu_ord : u.order = ((p ^ 2 : ℕ) : ℤ) := by
      have h1 : wt ((p ^ 2 : ℕ) : ℤ) ≤ u.orderTop := hu_p2
      rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
      change ¬ wt ((p ^ 2 + 1 : ℕ) : ℤ) ≤ u.orderTop at hnot
      rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
    have huy_o : (u * y).orderTop = wt 0 := by
      rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hu_ord, hyo, ← wt_add, add_neg_cancel]
    obtain ⟨huy_ne, huy_ord⟩ := order_eq_of_orderTop_eq_wt huy_o
    have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (by change wt 0 ≤ _; rw [huy_o]) (RHeis1_subset_R y hu).2
    rw [← huy_ord] at h0; exact coeff_order_ne_zero' huy_ne h0
  by_contra hnot
  have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
  have hu_ge : ((p ^ 2 + 1 : ℕ) : ℤ) ≤ u.order := by
    have h1 : wt ((p ^ 2 + 1 : ℕ) : ℤ) ≤ u.orderTop := hu_p2_1
    rwa [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
  have hu_lt : u.order < ((p ^ 2 + p : ℕ) : ℤ) := by
    change ¬ wt ((p ^ 2 + p : ℕ) : ℤ) ≤ u.orderTop at hnot
    rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
  set r : ℕ := (u.order - ((p ^ 2 : ℕ) : ℤ)).toNat
  have hr_eq : (r : ℤ) = u.order - ((p ^ 2 : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
  have hr_ge1 : 1 ≤ r := by omega
  have hr_lt : r < p := by omega
  have huy_m : u * y ∈ m_ideal p r := by
    change wt (r : ℤ) ≤ (u * y).orderTop
    rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hyo, ← wt_add, wt_le_wt]; omega
  obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m hr_ge1 huy_m
  have hz_id : z₁ = z₁ ^ p - u * y := by have h := hz₁; dsimp [wp] at h; linear_combination -h
  have hz1py_ge : wt ((p : ℤ) * (r : ℤ) - ((p ^ 2 : ℕ) : ℤ)) ≤ (z₁ ^ p * y).orderTop := by
    have hp_o := wt_le_orderTop_pow p hz₁m
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hp_o hyo.ge)
  have huy2_o : (-(u * y) * y).orderTop = wt ((r : ℤ) - ((p ^ 2 : ℕ) : ℤ)) := by
    rw [neg_mul, HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
      orderTop_eq_wt_order hu_ne, hyo, ← wt_add, ← wt_add]; congr 1; omega
  obtain ⟨k, hk⟩ := (heis_iff_exists_zmod hz₁).mp hu.2
  have hk' : ASZero p (-(u * y) * y + (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1)) := by
    have hrew : -(u * y) * y + (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1) =
        ((z₁ + HahnSeries.C k) * y + 0) - HahnSeries.C k * (y - HahnSeries.C a * HahnSeries.single (-1) 1) := by
      rw [map_mul]; linear_combination -y * hz_id
    rw [hrew]; exact asZero_sub hk (asZero_C_mul k hy_as)
  have hgap1 : (r : ℤ) - ((p ^ 2 : ℕ) : ℤ) + 1 ≤ (p : ℤ) * (r : ℤ) - ((p ^ 2 : ℕ) : ℤ) := by
    have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    have hrz : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr_ge1
    nlinarith
  have hgap2 : (r : ℤ) - ((p ^ 2 : ℕ) : ℤ) + 1 ≤ -1 := by
    have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    have hrz : (r : ℤ) ≤ (p : ℤ) - 1 := by omega
    have hsq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by push_cast [sq]; rfl
    nlinarith
  have hrest_ge : wt ((r : ℤ) - ((p ^ 2 : ℕ) : ℤ) + 1) ≤
      (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1).orderTop := by
    have h1 : wt (-1) ≤ (HahnSeries.single (-1) (1 : ZMod p)).orderTop := by
      rw [orderTop_single_wt one_ne_zero]
    exact wt_le_orderTop_add_same ((wt_le_wt.mpr hgap1).trans hz1py_ge)
      ((wt_le_wt.mpr hgap2).trans (by
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub _) h1)))
  have htot_o : (-(u * y) * y + (z₁ ^ p * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1)).orderTop =
      wt ((r : ℤ) - ((p ^ 2 : ℕ) : ℤ)) :=
    orderTop_add_eq_wt_of_lt huy2_o hrest_ge
  obtain ⟨htot_ne, htot_ord⟩ := order_eq_of_orderTop_eq_wt htot_o
  have hndvd : ¬ (p : ℤ) ∣ ((r : ℤ) - ((p ^ 2 : ℕ) : ℤ)) := by
    intro hd
    have hpm : (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : 2 ≠ 0)
    have hr_dvd : p ∣ r := Int.ofNat_dvd.mp (by
      have : (r : ℤ) = ((r : ℤ) - ((p ^ 2 : ℕ) : ℤ)) + ((p ^ 2 : ℕ) : ℤ) := by ring
      rw [this]; exact dvd_add hd hpm)
    exact absurd (Nat.le_of_dvd hr_ge1 hr_dvd) (by omega)
  exact not_asZero_of_order_neg_not_dvd htot_ne (by rw [htot_ord]; omega) (by rwa [htot_ord]) hk'

/-- **Exact Agreement Above `p² + p` at `k = 2` (`RHeis1_spoof4_k2_agree_above`):**
For every odd prime `p ≥ 3` and every `u ∈ 𝔪^{p² + p + 1}`,
`u ∈ RHeis1 p (t^{-p²} + t^{-p}) ↔ u ∈ RHeis1 p (t^{-p²})`! -/
theorem RHeis1_spoof4_k2_agree_above (hp3 : 3 ≤ p) {u : K p} (hu : u ∈ m_ideal p (p ^ 2 + p + 1)) :
    u ∈ RHeis1 p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1 + HahnSeries.single (-(p : ℤ)) 1) ↔
    u ∈ RHeis1 p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1) := by
  set y₁ : K p := HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1
  set y₄ : K p := HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1 + HahnSeries.single (-(p : ℤ)) 1
  have hy₁_o : y₁.orderTop = wt (-((p ^ 2 : ℕ) : ℤ)) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hy₄_o : y₄.orderTop = wt (-((p ^ 2 : ℕ) : ℤ)) :=
    orderTop_add_eq_wt_of_lt hy₁_o (by
      rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), wt_le_wt]
      have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      have : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by push_cast [sq]; rfl
      nlinarith)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hC2 : (HahnSeries.C (2 : ZMod p) : K p) = 2 := by
    have : (2 : ZMod p) = 1 + 1 := by norm_num
    rw [this, map_add, HahnSeries.C.map_one]; ring
  have hy₁_as : ASEq p y₁ (HahnSeries.single (-1) 1) := by
    have h := asEq_pow_p_pow (HahnSeries.single (-1) (1 : ZMod p) : K p) 2
    rw [single_pow_p_pow] at h
    simpa [y₁] using h
  have hy₄_as : ASEq p y₄ (HahnSeries.C 2 * HahnSeries.single (-1) 1) := by
    have h1 := hy₁_as
    have h2 : ASEq p (HahnSeries.single (-(p : ℤ)) (1 : ZMod p)) (HahnSeries.single (-1) 1) := by
      have h := asEq_pow_p_pow (HahnSeries.single (-1) (1 : ZMod p) : K p) 1
      rw [single_pow_p_pow] at h; simpa using h
    have hsum := asEq_add h1 h2
    have hrhs : HahnSeries.single (-1) (1 : ZMod p) + HahnSeries.single (-1) 1 =
        HahnSeries.C 2 * HahnSeries.single (-1) 1 := by rw [hC2]; ring
    rwa [hrhs] at hsum
  have huy₁_m : u * y₁ ∈ m_ideal p (p + 1) := by
    change wt ((p + 1 : ℕ) : ℤ) ≤ (u * y₁).orderTop
    exact (wt_le_wt.mpr (by push_cast; ring_nf; omega)).trans (wt_le_orderTop_mul hu hy₁_o.ge)
  have huy₄_m : u * y₄ ∈ m_ideal p (p + 1) := by
    change wt ((p + 1 : ℕ) : ℤ) ≤ (u * y₄).orderTop
    exact (wt_le_wt.mpr (by push_cast; ring_nf; omega)).trans (wt_le_orderTop_mul hu hy₄_o.ge)
  have hmargin : (1 : ℤ) ≤ (p : ℤ) * ((p + 1 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) := by
    push_cast [sq]; nlinarith
  have hdiff_m1 : -(u * y₄) * y₄ - (-(u * y₁) * y₁) ∈ m_ideal p 1 := by
    have heq : -(u * y₄) * y₄ - (-(u * y₁) * y₁) =
        -(u * (HahnSeries.single (-((p ^ 2 + p : ℕ) : ℤ)) 1 + HahnSeries.single (-((p ^ 2 + p : ℕ) : ℤ)) 1 +
          HahnSeries.single (-((2 * p : ℕ) : ℤ)) 1)) := by
      dsimp only [y₁, y₄]
      have h1 : HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) (1 : ZMod p) * HahnSeries.single (-(p : ℤ)) 1 =
          HahnSeries.single (-((p ^ 2 + p : ℕ) : ℤ)) 1 := by
        rw [single_one_mul]; exact congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod p)) (by push_cast; ring)
      have h2 : HahnSeries.single (-(p : ℤ)) (1 : ZMod p) * HahnSeries.single (-(p : ℤ)) 1 =
          HahnSeries.single (-((2 * p : ℕ) : ℤ)) 1 := by
        rw [single_one_mul]; exact congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod p)) (by push_cast; ring)
      linear_combination -2 * u * h1 - u * h2
    rw [heq]; apply neg_mem_m_ideal
    change wt 1 ≤ _
    have hsum_ge : wt (-((p ^ 2 + p : ℕ) : ℤ)) ≤
        (HahnSeries.single (-((p ^ 2 + p : ℕ) : ℤ)) (1 : ZMod p) +
          HahnSeries.single (-((p ^ 2 + p : ℕ) : ℤ)) 1 + HahnSeries.single (-((2 * p : ℕ) : ℤ)) 1).orderTop := by
      refine wt_le_orderTop_add_same (wt_le_orderTop_add_same ?_ ?_) ?_
      · rw [orderTop_single_wt one_ne_zero]
      · rw [orderTop_single_wt one_ne_zero]
      · rw [orderTop_single_wt one_ne_zero, wt_le_wt]
        have : p ≤ p ^ 2 := by nlinarith
        omega
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu hsum_ge)
  have hu_m1 : u ∈ m_ideal p 1 := m_ideal_mono (by omega) hu
  change (u ∈ m_ideal p 1 ∧ Heis p (u * y₄) y₄ 0) ↔ (u ∈ m_ideal p 1 ∧ Heis p (u * y₁) y₁ 0)
  rw [heis_small_fst_linearize (A := p + 1) (D := p ^ 2) (by omega) huy₄_m hy₄_o.ge hmargin,
      heis_small_fst_linearize (A := p + 1) (D := p ^ 2) (by omega) huy₁_m hy₁_o.ge hmargin]
  constructor
  · rintro ⟨_, k, hk⟩
    refine ⟨hu_m1, 2 * k, ?_⟩
    have hrew : -(u * y₁) * y₁ + 0 + HahnSeries.C (2 * k) * y₁ =
        (-(u * y₄) * y₄ + 0 + HahnSeries.C k * y₄) - (-(u * y₄) * y₄ - -(u * y₁) * y₁)
        - HahnSeries.C k * (y₄ - HahnSeries.C 2 * HahnSeries.single (-1) 1)
        + HahnSeries.C (2 * k) * (y₁ - HahnSeries.single (-1) 1) := by
      rw [map_mul]; ring
    rw [hrew]
    exact asZero_add (asZero_sub (asZero_sub hk (asZero_of_mem_m hdiff_m1)) (asZero_C_mul k hy₄_as))
      (asZero_C_mul (2 * k) hy₁_as)
  · rintro ⟨_, k, hk⟩
    refine ⟨hu_m1, (2 : ZMod p)⁻¹ * k, ?_⟩
    have h2inv : (2 : ZMod p) * ((2 : ZMod p)⁻¹ * k) = k := by
      rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    have hrew : -(u * y₄) * y₄ + 0 + HahnSeries.C ((2 : ZMod p)⁻¹ * k) * y₄ =
        (-(u * y₁) * y₁ + 0 + HahnSeries.C k * y₁) + (-(u * y₄) * y₄ - -(u * y₁) * y₁)
        + HahnSeries.C ((2 : ZMod p)⁻¹ * k) * (y₄ - HahnSeries.C 2 * HahnSeries.single (-1) 1)
        - HahnSeries.C k * (y₁ - HahnSeries.single (-1) 1) := by
      have hmul : (HahnSeries.C ((2 : ZMod p)⁻¹ * k) : K p) * HahnSeries.C (2 : ZMod p) = HahnSeries.C k := by
        rw [← map_mul, mul_comm, h2inv]
      linear_combination HahnSeries.single (-1) (1 : ZMod p) * hmul
    rw [hrew]
    exact asZero_sub (asZero_add (asZero_add hk (asZero_of_mem_m hdiff_m1)) (asZero_C_mul _ hy₄_as))
      (asZero_C_mul k hy₁_as)

/-- **All-Odd-`p` `k = 2` Exact Stabilizer Collision (`Stab_RHeis1_spoof4_k2_all_odd_p`):**
Upgrades Wave 4's `d = 9` `[paper + comp.]` check to an unconditional ALL-odd-`p` Lean theorem:
for EVERY odd prime `p ≥ 3`,
`Stab p (RHeis1 p (t^{-p²} + t^{-p})) = Stab p (RHeis1 p (t^{-p²}))`! -/
theorem Stab_RHeis1_spoof4_k2_all_odd_p (hp3 : 3 ≤ p) :
    Stab p (RHeis1 p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1 + HahnSeries.single (-(p : ℤ)) 1)) =
    Stab p (RHeis1 p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1)) := by
  set y₁ : K p := HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1
  set y₄ : K p := HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1 + HahnSeries.single (-(p : ℤ)) 1
  have hy₁_o : y₁.orderTop = wt (-((p ^ 2 : ℕ) : ℤ)) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hy₄_o : y₄.orderTop = wt (-((p ^ 2 : ℕ) : ℤ)) :=
    orderTop_add_eq_wt_of_lt hy₁_o (by
      rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), wt_le_wt]
      have : p + 1 ≤ p ^ 2 := by nlinarith
      omega)
  obtain ⟨hy₁_ne, hy₁_ord⟩ := order_eq_of_orderTop_eq_wt hy₁_o
  obtain ⟨hy₄_ne, hy₄_ord⟩ := order_eq_of_orderTop_eq_wt hy₄_o
  have hC2 : (HahnSeries.C (2 : ZMod p) : K p) = 2 := by
    have : (2 : ZMod p) = 1 + 1 := by norm_num
    rw [this, map_add, HahnSeries.C.map_one]; ring
  have hy₁_as : ASEq p y₁ (HahnSeries.C 1 * HahnSeries.single (-1) 1) := by
    rw [HahnSeries.C.map_one, one_mul]
    have h := asEq_pow_p_pow (HahnSeries.single (-1) (1 : ZMod p) : K p) 2
    rw [single_pow_p_pow] at h; simpa [y₁] using h
  have hy₄_as : ASEq p y₄ (HahnSeries.C 2 * HahnSeries.single (-1) 1) := by
    have h1 : ASEq p y₁ (HahnSeries.single (-1) 1) := by simpa [HahnSeries.C.map_one] using hy₁_as
    have h2 : ASEq p (HahnSeries.single (-(p : ℤ)) (1 : ZMod p)) (HahnSeries.single (-1) 1) := by
      have h := asEq_pow_p_pow (HahnSeries.single (-1) (1 : ZMod p) : K p) 1
      rw [single_pow_p_pow] at h; simpa using h
    have hsum := asEq_add h1 h2
    rwa [show HahnSeries.single (-1) (1 : ZMod p) + HahnSeries.single (-1) 1 =
      HahnSeries.C 2 * HahnSeries.single (-1) 1 by rw [hC2]; ring] at hsum
  -- Explicit `t^{p^2 + p}` generators `g₁ ∈ RHeis1 p y₁` and `g₄ ∈ RHeis1 p y₄` with `g₁ - g₄ ∈ 𝔪^{2p²}`!
  set z₁ : K p := -HahnSeries.single (p : ℤ) 1 + HahnSeries.single ((p ^ 2 - p + 1 : ℕ) : ℤ) 1
  set z₄ : K p := z₁ + HahnSeries.single ((p ^ 2 : ℕ) : ℤ) 1
  set g₁ : K p := y₁⁻¹ * wp p z₁
  set g₄ : K p := y₄⁻¹ * wp p z₄
  have hz₁_wp : wp p z₁ = HahnSeries.single (p : ℤ) 1 - HahnSeries.single ((p ^ 2 - p + 1 : ℕ) : ℤ) 1 -
      HahnSeries.single ((p ^ 2 : ℕ) : ℤ) 1 + HahnSeries.single ((p ^ 3 - p ^ 2 + p : ℕ) : ℤ) 1 := by
    dsimp only [z₁]
    rw [wp_add, wp_neg, wp_single_eq, wp_single_eq]
    have e1 : (p : ℤ) * (p : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by push_cast [sq]; rfl
    have e2 : (p : ℤ) * ((p ^ 2 - p + 1 : ℕ) : ℤ) = ((p ^ 3 - p ^ 2 + p : ℕ) : ℤ) := by
      have hle : p ≤ p ^ 2 := by nlinarith
      have hle2 : p ^ 2 ≤ p ^ 3 := by nlinarith
      zify [hle, hle2]; ring
    rw [e1, e2]; ring
  have hwpz₁_ge : wt (p : ℤ) ≤ (wp p z₁).orderTop := by
    rw [hz₁_wp]
    refine wt_le_orderTop_add_same (wt_le_orderTop_sub_same (wt_le_orderTop_sub_same ?_ ?_) ?_) ?_
    · rw [orderTop_single_wt one_ne_zero]
    · rw [orderTop_single_wt one_ne_zero, wt_le_wt]
      exact_mod_cast (show p ≤ p ^ 2 - p + 1 by have : 2 * p ≤ p ^ 2 := (by nlinarith); omega)
    · rw [orderTop_single_wt one_ne_zero, wt_le_wt]
      exact_mod_cast (show p ≤ p ^ 2 by nlinarith)
    · rw [orderTop_single_wt one_ne_zero, wt_le_wt]
      exact_mod_cast (show p ≤ p ^ 3 - p ^ 2 + p by have : p ^ 2 ≤ p ^ 3 := (by nlinarith); omega)
  have hwpz₄_ge : wt (p : ℤ) ≤ (wp p z₄).orderTop := by
    dsimp only [z₄]; rw [wp_add, wp_single_eq]
    refine wt_le_orderTop_add_same hwpz₁_ge (wt_le_orderTop_sub_same ?_ ?_)
    · rw [orderTop_single_wt one_ne_zero, wt_le_wt]
      have h1 : (p : ℤ) * ((p ^ 2 : ℕ) : ℤ) = ((p ^ 3 : ℕ) : ℤ) := by push_cast [pow_succ, sq]; ring
      rw [h1]
      exact_mod_cast (show p ≤ p ^ 3 by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    · rw [orderTop_single_wt one_ne_zero, wt_le_wt]
      exact_mod_cast (show p ≤ p ^ 2 by nlinarith)
  have hg₁_in : g₁ ∈ RHeis1 p y₁ := by
    rw [RHeis1_eq_inv_mul_wp_ZHeis hy₁_ne]
    refine ⟨z₁, ⟨?_, ?_⟩, rfl⟩
    · change wt 1 ≤ (y₁⁻¹ * wp p z₁).orderTop
      have hyinv : wt ((p ^ 2 : ℕ) : ℤ) ≤ y₁⁻¹.orderTop := by rw [orderTop_inv_eq hy₁_ne, hy₁_ord, neg_neg]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv hwpz₁_ge)
    · have hprod : z₁ * y₁ = -wp p (HahnSeries.single (-((p - 1 : ℕ) : ℤ)) 1) := by
        dsimp only [z₁, y₁]
        rw [add_mul, neg_mul, single_one_mul, single_one_mul, wp_single_eq]
        have e1 : (p : ℤ) + -((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * -((p - 1 : ℕ) : ℤ) := by
          have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          rw [this]; push_cast [sq]; ring
        have e2 : ((p ^ 2 - p + 1 : ℕ) : ℤ) + -((p ^ 2 : ℕ) : ℤ) = -((p - 1 : ℕ) : ℤ) := by
          have : p ≤ p ^ 2 := by nlinarith
          omega
        rw [e1, e2]; ring
      rw [hprod]; exact asZero_neg ⟨_, rfl⟩
  have hg₄_in : g₄ ∈ RHeis1 p y₄ := by
    rw [RHeis1_eq_inv_mul_wp_ZHeis hy₄_ne]
    refine ⟨z₄, ⟨?_, ?_⟩, rfl⟩
    · change wt 1 ≤ (y₄⁻¹ * wp p z₄).orderTop
      have hyinv : wt ((p ^ 2 : ℕ) : ℤ) ≤ y₄⁻¹.orderTop := by rw [orderTop_inv_eq hy₄_ne, hy₄_ord, neg_neg]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv hwpz₄_ge)
    · have hprod : z₄ * y₄ = -wp p (HahnSeries.single (-((p - 1 : ℕ) : ℤ)) 1) +
          (HahnSeries.single ((p ^ 2 - 2 * p + 1 : ℕ) : ℤ) 1 + HahnSeries.single ((p ^ 2 - p : ℕ) : ℤ) 1) := by
        dsimp only [z₄, z₁, y₄]
        rw [add_mul, add_mul, neg_mul, mul_add, mul_add, mul_add,
          single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul,
          wp_single_eq]
        have e1 : (p : ℤ) + -((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * -((p - 1 : ℕ) : ℤ) := by
          have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          rw [this]; push_cast [sq]; ring
        have e2 : (p : ℤ) + -(p : ℤ) = 0 := by omega
        have e3 : ((p ^ 2 - p + 1 : ℕ) : ℤ) + -((p ^ 2 : ℕ) : ℤ) = -((p - 1 : ℕ) : ℤ) := by
          have : p ≤ p ^ 2 := by nlinarith
          omega
        have e4 : ((p ^ 2 - p + 1 : ℕ) : ℤ) + -(p : ℤ) = ((p ^ 2 - 2 * p + 1 : ℕ) : ℤ) := by
          have : 2 * p ≤ p ^ 2 := by nlinarith
          omega
        have e5 : ((p ^ 2 : ℕ) : ℤ) + -((p ^ 2 : ℕ) : ℤ) = 0 := by omega
        have e6 : ((p ^ 2 : ℕ) : ℤ) + -(p : ℤ) = ((p ^ 2 - p : ℕ) : ℤ) := by
          have : p ≤ p ^ 2 := by nlinarith
          omega
        rw [e1, e2, e3, e4, e5, e6]; ring
      rw [hprod]
      refine asZero_add (asZero_neg ⟨_, rfl⟩) (asZero_of_mem_m (add_mem_m_ideal ?_ ?_))
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]
        have : 2 * p ≤ p ^ 2 := by nlinarith
        omega
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]
        have : p + 1 ≤ p ^ 2 := by nlinarith
        omega
  -- Check `g₁.coeff (p^2 + p) = 1`, `g₄.coeff (p^2 + p) = 1`, and `g₁ - g₄ ∈ 𝔪^{2p²}`!
  have hg₁_m : g₁ ∈ m_ideal p (p ^ 2 + p) := RHeis1_k2_subset_m_p2_add_p hp3 hy₁_o hy₁_as hg₁_in
  have hg₄_m : g₄ ∈ m_ideal p (p ^ 2 + p) := RHeis1_k2_subset_m_p2_add_p hp3 hy₄_o hy₄_as hg₄_in
  have hg₁_diff_g₄ : g₁ - g₄ ∈ m_ideal p (2 * p ^ 2) := by
    have heq : g₁ - g₄ = y₁⁻¹ * y₄⁻¹ * ((y₄ - y₁) * wp p z₁ - y₁ * (wp p z₄ - wp p z₁)) := by
      dsimp only [g₁, g₄]; field_simp [hy₁_ne, hy₄_ne]; ring
    rw [heq]
    change wt ((2 * p ^ 2 : ℕ) : ℤ) ≤ _
    have hy1inv : wt ((p ^ 2 : ℕ) : ℤ) ≤ y₁⁻¹.orderTop := by rw [orderTop_inv_eq hy₁_ne, hy₁_ord, neg_neg]
    have hy4inv : wt ((p ^ 2 : ℕ) : ℤ) ≤ y₄⁻¹.orderTop := by rw [orderTop_inv_eq hy₄_ne, hy₄_ord, neg_neg]
    have hdiff_y : wt (-(p : ℤ)) ≤ (y₄ - y₁).orderTop := by
      have : y₄ - y₁ = HahnSeries.single (-(p : ℤ)) 1 := by dsimp only [y₁, y₄]; ring
      rw [this, orderTop_single_wt one_ne_zero]
    have hterm1 : wt 0 ≤ ((y₄ - y₁) * wp p z₁).orderTop :=
      (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hdiff_y hwpz₁_ge)
    have hdiff_wp : wt ((p ^ 2 : ℕ) : ℤ) ≤ (wp p z₄ - wp p z₁).orderTop := by
      have : wp p z₄ - wp p z₁ = wp p (HahnSeries.single ((p ^ 2 : ℕ) : ℤ) 1) := by
        dsimp only [z₄]; rw [wp_add]; ring
      rw [this, wp_single_eq]
      refine wt_le_orderTop_sub_same ?_ (by rw [orderTop_single_wt one_ne_zero])
      rw [orderTop_single_wt one_ne_zero, wt_le_wt]; nlinarith
    have hterm2 : wt 0 ≤ (y₁ * (wp p z₄ - wp p z₁)).orderTop :=
      (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hy₁_o.ge hdiff_wp)
    have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul hy1inv hy4inv) (wt_le_orderTop_sub_same hterm1 hterm2)
    exact (wt_le_wt.mpr (by push_cast; ring_nf; omega)).trans hmul
  have hg₁_lead : g₁.coeff ((p ^ 2 + p : ℕ) : ℤ) = 1 := by
    have hy1inv_eq : y₁⁻¹ = HahnSeries.single ((p ^ 2 : ℕ) : ℤ) 1 := by
      apply inv_eq_of_mul_eq_one_right
      dsimp only [y₁]; rw [single_one_mul, neg_add_cancel]; rfl
    dsimp only [g₁]; rw [hy1inv_eq, hz₁_wp]
    rw [HahnSeries.coeff_single_mul, one_mul]
    have e0 : ((p ^ 2 + p : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) := by push_cast; ring
    rw [e0, HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
      HahnSeries.coeff_single, HahnSeries.coeff_single, HahnSeries.coeff_single, HahnSeries.coeff_single]
    have hne1 : ((p ^ 2 - p + 1 : ℕ) : ℤ) ≠ (p : ℤ) := by
      have : 2 * p ≤ p ^ 2 := by nlinarith
      omega
    have hne2 : ((p ^ 2 : ℕ) : ℤ) ≠ (p : ℤ) := by
      have : p + 1 ≤ p ^ 2 := by nlinarith
      omega
    have hne3 : ((p ^ 3 - p ^ 2 + p : ℕ) : ℤ) ≠ (p : ℤ) := by
      have : p ^ 2 + 1 ≤ p ^ 3 := by nlinarith
      omega
    rw [ite_eq_left rfl, ite_eq_right hne1.symm, ite_eq_right hne2.symm, ite_eq_right hne3.symm]; ring
  have hg₄_lead : g₄.coeff ((p ^ 2 + p : ℕ) : ℤ) = 1 := by
    have h0 := (mem_m_ideal_iff_coeff_lt_zero (2 * p ^ 2) (g₁ - g₄)).mp hg₁_diff_g₄ ((p ^ 2 + p : ℕ) : ℤ)
      (by exact_mod_cast (show p ^ 2 + p < 2 * p ^ 2 by nlinarith))
    rw [HahnSeries.coeff_sub, hg₁_lead] at h0
    exact (sub_eq_zero.mp h0).symm
  -- Helper: reducing stabilizer membership to `h' = h - C(h.coeff 0) ∈ 𝔪^1`
  have hstab_iff_shift : ∀ (y : K p) (h : K p), h ∈ Stab p (RHeis1 p y) ↔
      h ∈ O_sub p ∧ (h - HahnSeries.C (h.coeff 0)) ∈ Stab p (RHeis1 p y) := by
    intro y h; constructor
    · intro hh
      refine ⟨hh.1, sub_mem_O_sub hh.1 (C_mem_O_sub _), fun u hu => ?_⟩
      rw [sub_mul]; exact sub_mem_RHeis1 (hh.2 u hu) (C_mul_mem_RHeis1 _ hu)
    · rintro ⟨hhO, h'stab⟩
      refine ⟨hhO, fun u hu => ?_⟩
      have hrew : h * u = (h - HahnSeries.C (h.coeff 0)) * u + HahnSeries.C (h.coeff 0) * u := by ring
      rw [hrew]; exact add_mem_RHeis1 (h'stab.2 u hu) (C_mul_mem_RHeis1 _ hu)
  have hshift_m1 : ∀ (h : K p), h ∈ O_sub p → h - HahnSeries.C (h.coeff 0) ∈ m_ideal p 1 := by
    intro h hhO
    rw [mem_m_ideal_iff_coeff_lt_zero]
    intro n hn
    have hn' : n < 0 ∨ n = 0 := by omega
    rcases hn' with hlt | rfl
    · rw [HahnSeries.coeff_sub, (mem_O_sub_iff_coeff_neg_zero h).mp hhO n hlt,
        HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_right (ne_of_lt hlt), sub_zero]
    · rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single]; simp
  ext h
  rw [hstab_iff_shift y₄ h, hstab_iff_shift y₁ h]
  apply and_congr_right
  intro hhO
  set h' : K p := h - HahnSeries.C (h.coeff 0)
  have hh'_m1 : h' ∈ m_ideal p 1 := hshift_m1 h hhO
  have hh'_O : h' ∈ O_sub p := m_ideal_subset_O_sub 1 hh'_m1
  change (h' ∈ O_sub p ∧ ∀ u ∈ RHeis1 p y₄, h' * u ∈ RHeis1 p y₄) ↔
    (h' ∈ O_sub p ∧ ∀ u ∈ RHeis1 p y₁, h' * u ∈ RHeis1 p y₁)
  apply and_congr_right; intro _
  constructor
  · intro hstab u hu
    have hu_m := RHeis1_k2_subset_m_p2_add_p hp3 hy₁_o hy₁_as hu
    set c : ZMod p := u.coeff ((p ^ 2 + p : ℕ) : ℤ)
    have hrem_m : u - HahnSeries.C c * g₁ ∈ m_ideal p (p ^ 2 + p + 1) := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hn' : n < ((p ^ 2 + p : ℕ) : ℤ) ∨ n = ((p ^ 2 + p : ℕ) : ℤ) := by omega
      rcases hn' with hlt | rfl
      · rw [HahnSeries.coeff_sub, (mem_m_ideal_iff_coeff_lt_zero _ u).mp hu_m n hlt,
          HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
          (mem_m_ideal_iff_coeff_lt_zero _ g₁).mp hg₁_m n hlt, mul_zero, sub_self]
      · rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
          hg₁_lead, mul_one, sub_self]
    have hrem_y4 : u - HahnSeries.C c * g₁ ∈ RHeis1 p y₄ :=
      (RHeis1_spoof4_k2_agree_above hp3 hrem_m).mpr (sub_mem_RHeis1 hu (C_mul_mem_RHeis1 c hg₁_in))
    set u₄ : K p := HahnSeries.C c * g₄ + (u - HahnSeries.C c * g₁)
    have hu₄_in : u₄ ∈ RHeis1 p y₄ := add_mem_RHeis1 (C_mul_mem_RHeis1 c hg₄_in) hrem_y4
    have hhu₄_in : h' * u₄ ∈ RHeis1 p y₄ := hstab u₄ hu₄_in
    have hhu₄_m : h' * u₄ ∈ m_ideal p (p ^ 2 + p + 1) := by
      have hu₄_m := RHeis1_k2_subset_m_p2_add_p hp3 hy₄_o hy₄_as hu₄_in
      have := mul_mem_m_ideal hh'_m1 hu₄_m
      rwa [add_comm 1 (p ^ 2 + p)] at this
    have hhu₄_y1 : h' * u₄ ∈ RHeis1 p y₁ := (RHeis1_spoof4_k2_agree_above hp3 hhu₄_m).mp hhu₄_in
    have hdiff_y1 : h' * (u - u₄) ∈ RHeis1 p y₁ := by
      have hrew : u - u₄ = HahnSeries.C c * (g₁ - g₄) := by dsimp only [u₄]; ring
      rw [hrew]
      have hm := mul_mem_m_ideal hh'_m1 (mul_O_mem_m_ideal (C_mem_O_sub c) hg₁_diff_g₄)
      rw [add_comm 1 (2 * p ^ 2)] at hm
      exact m_pow_subset_RHeis1 hy₁_ne hy₁_ord hm
    have hrew : h' * u = h' * u₄ + h' * (u - u₄) := by ring
    rw [hrew]; exact add_mem_RHeis1 hhu₄_y1 hdiff_y1
  · intro hstab u hu
    have hu_m := RHeis1_k2_subset_m_p2_add_p hp3 hy₄_o hy₄_as hu
    set c : ZMod p := u.coeff ((p ^ 2 + p : ℕ) : ℤ)
    have hrem_m : u - HahnSeries.C c * g₄ ∈ m_ideal p (p ^ 2 + p + 1) := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hn' : n < ((p ^ 2 + p : ℕ) : ℤ) ∨ n = ((p ^ 2 + p : ℕ) : ℤ) := by omega
      rcases hn' with hlt | rfl
      · rw [HahnSeries.coeff_sub, (mem_m_ideal_iff_coeff_lt_zero _ u).mp hu_m n hlt,
          HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
          (mem_m_ideal_iff_coeff_lt_zero _ g₄).mp hg₄_m n hlt, mul_zero, sub_self]
      · rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
          hg₄_lead, mul_one, sub_self]
    have hrem_y1 : u - HahnSeries.C c * g₄ ∈ RHeis1 p y₁ :=
      (RHeis1_spoof4_k2_agree_above hp3 hrem_m).mp (sub_mem_RHeis1 hu (C_mul_mem_RHeis1 c hg₄_in))
    set u₁ : K p := HahnSeries.C c * g₁ + (u - HahnSeries.C c * g₄)
    have hu₁_in : u₁ ∈ RHeis1 p y₁ := add_mem_RHeis1 (C_mul_mem_RHeis1 c hg₁_in) hrem_y1
    have hhu₁_in : h' * u₁ ∈ RHeis1 p y₁ := hstab u₁ hu₁_in
    have hhu₁_m : h' * u₁ ∈ m_ideal p (p ^ 2 + p + 1) := by
      have hu₁_m := RHeis1_k2_subset_m_p2_add_p hp3 hy₁_o hy₁_as hu₁_in
      have := mul_mem_m_ideal hh'_m1 hu₁_m
      rwa [add_comm 1 (p ^ 2 + p)] at this
    have hhu₁_y4 : h' * u₁ ∈ RHeis1 p y₄ := (RHeis1_spoof4_k2_agree_above hp3 hhu₁_m).mpr hhu₁_in
    have hdiff_y4 : h' * (u - u₁) ∈ RHeis1 p y₄ := by
      have hrew : u - u₁ = -(HahnSeries.C c * (g₁ - g₄)) := by dsimp only [u₁]; ring
      rw [hrew]
      have hm := mul_mem_m_ideal hh'_m1 (neg_mem_m_ideal (mul_O_mem_m_ideal (C_mem_O_sub c) hg₁_diff_g₄))
      rw [add_comm 1 (2 * p ^ 2)] at hm
      exact m_pow_subset_RHeis1 hy₄_ne hy₄_ord hm
    have hrew : h' * u = h' * u₁ + h' * (u - u₁) := by ring
    rw [hrew]; exact add_mem_RHeis1 hhu₁_y4 hdiff_y4

/-- **All-Odd-`p` `k = 1` Inter-Scale Transporter Collision (`TranspHeis_spoof4_k1_all_odd_p`):**
For EVERY odd prime `p ≥ 3`,
`TranspHeis p (t^{-p} + t^{-1}) = TranspHeis p (t^{-p})`! -/
theorem TranspHeis_spoof4_k1_all_odd_p (hp3 : 3 ≤ p) :
    TranspHeis p (HahnSeries.single (-(p : ℤ)) 1 + HahnSeries.single (-1) 1) =
    TranspHeis p (HahnSeries.single (-(p : ℤ)) 1) := by
  set y₁ : K p := HahnSeries.single (-(p : ℤ)) 1
  set y₄ : K p := HahnSeries.single (-(p : ℤ)) 1 + HahnSeries.single (-1) 1
  have hy₁p : y₁ ^ p = HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1 := by
    dsimp only [y₁]
    have h := single_pow_p_pow (p := p) (-(p : ℤ)) 1 1
    simp only [pow_one] at h; rw [h]
    exact congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod p)) (by push_cast [sq]; ring)
  have hy₄p : y₄ ^ p = HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1 + HahnSeries.single (-(p : ℤ)) 1 := by
    dsimp only [y₄]; rw [add_pow_char]
    have h1 := single_pow_p_pow (p := p) (-(p : ℤ)) 1 1
    have h2 := single_pow_p_pow (p := p) (-1) 1 1
    simp only [pow_one] at h1 h2; rw [h1, h2]
    congr 1 <;> exact congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod p)) (by push_cast [sq]; ring)
  have hR_eq : RHeis1 p y₄ = RHeis1 p y₁ := RHeis1_spoof4_k1_all_odd_p hp3
  have hy₁_o : y₁.orderTop = wt (-(p : ℤ)) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
  obtain ⟨hy₁_ne, hy₁_ord⟩ := order_eq_of_orderTop_eq_wt hy₁_o
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)); omega
  have hnot_m2p2 : ∀ (Y : K p) (a : ZMod p), a ≠ 0 → Y.orderTop = wt (-((p ^ 2 : ℕ) : ℤ)) →
      ASEq p Y (HahnSeries.C a * HahnSeries.single (-1) 1) → ¬ (m_ideal p (2 * p ^ 2) ⊆ RHeis1 p Y) := by
    intro Y a ha hYo hYas hsub
    obtain ⟨hY_ne, hY_ord⟩ := order_eq_of_orderTop_eq_wt hYo
    obtain ⟨c, _, hYc⟩ := (m_pow_2d_subset_RHeis1_iff (d := p ^ 2) (by nlinarith) hY_ne hY_ord).mp hsub
    have has0 : ASZero p (HahnSeries.C a * HahnSeries.single (-1) 1 - HahnSeries.C c) := by
      have hrew : HahnSeries.C a * HahnSeries.single (-1) 1 - HahnSeries.C c =
          (Y - HahnSeries.C c) - (Y - HahnSeries.C a * HahnSeries.single (-1) 1) := by ring
      rw [hrew]; exact asZero_sub hYc hYas
    have hterm_o : (HahnSeries.C a * HahnSeries.single (-1) 1).orderTop = wt (-1) := by
      rw [C_mul_single', mul_one]; exact orderTop_single_wt ha
    have htot_o : (HahnSeries.C a * HahnSeries.single (-1) 1 - HahnSeries.C c).orderTop = wt (-1) :=
      orderTop_sub_eq_wt_of_lt hterm_o (C_mem_O_sub c)
    obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt htot_o
    exact not_asZero_of_order_neg_not_dvd hne (by rw [ho]; omega)
      (by rw [ho, dvd_neg]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one) has0
  have hC2 : (HahnSeries.C (2 : ZMod p) : K p) = 2 := by
    have : (2 : ZMod p) = 1 + 1 := by norm_num
    rw [this, map_add, HahnSeries.C.map_one]; ring
  have hy₁p_o : (y₁ ^ p).orderTop = wt (-((p ^ 2 : ℕ) : ℤ)) := by rw [hy₁p]; exact orderTop_single_wt one_ne_zero
  have hy₄p_o : (y₄ ^ p).orderTop = wt (-((p ^ 2 : ℕ) : ℤ)) := by
    rw [hy₄p]; exact orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
      (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; have : p + 1 ≤ p ^ 2 := (by nlinarith); omega)
  have hy₁p_as : ASEq p (y₁ ^ p) (HahnSeries.C 1 * HahnSeries.single (-1) 1) := by
    rw [hy₁p, HahnSeries.C.map_one, one_mul]
    have h := asEq_pow_p_pow (HahnSeries.single (-1) (1 : ZMod p) : K p) 2
    rw [single_pow_p_pow] at h; simpa using h
  have hy₄p_as : ASEq p (y₄ ^ p) (HahnSeries.C 2 * HahnSeries.single (-1) 1) := by
    rw [hy₄p]
    have h1 : ASEq p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) (1 : ZMod p)) (HahnSeries.single (-1) 1) := by
      simpa [hy₁p, HahnSeries.C.map_one] using hy₁p_as
    have h2 : ASEq p (HahnSeries.single (-(p : ℤ)) (1 : ZMod p)) (HahnSeries.single (-1) 1) := by
      have h := asEq_pow_p_pow (HahnSeries.single (-1) (1 : ZMod p) : K p) 1
      rw [single_pow_p_pow] at h; simpa using h
    have hsum := asEq_add h1 h2
    rwa [show HahnSeries.single (-1) (1 : ZMod p) + HahnSeries.single (-1) 1 =
      HahnSeries.C 2 * HahnSeries.single (-1) 1 by rw [hC2]; ring] at hsum
  have hval_bound : ∀ (Y : K p) (a : ZMod p), a ≠ 0 → Y.orderTop = wt (-((p ^ 2 : ℕ) : ℤ)) →
      ASEq p Y (HahnSeries.C a * HahnSeries.single (-1) 1) →
      ∀ h ∈ O_sub p, (∀ u ∈ RHeis1 p y₁, h * u ∈ RHeis1 p Y) → h ∈ m_ideal p (2 * p ^ 2 - 2 * p) := by
    intro Y a ha hYo hYas h hhO hmap
    by_contra hnot
    have hh_ne : h ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
    have hh_ge0 : 0 ≤ h.order := by
      have h0 : wt 0 ≤ h.orderTop := hhO; rwa [orderTop_eq_wt_order hh_ne, wt_le_wt] at h0
    have hh_lt : h.order < ((2 * p ^ 2 - 2 * p : ℕ) : ℤ) := by
      change ¬ wt ((2 * p ^ 2 - 2 * p : ℕ) : ℤ) ≤ h.orderTop at hnot
      rw [orderTop_eq_wt_order hh_ne, wt_le_wt] at hnot; omega
    apply hnot_m2p2 Y a ha hYo hYas
    intro w hw
    have hu_m : h⁻¹ * w ∈ m_ideal p (2 * p + 1) := by
      change wt ((2 * p + 1 : ℕ) : ℤ) ≤ (h⁻¹ * w).orderTop
      have hinv : wt (-h.order) ≤ h⁻¹.orderTop := by rw [orderTop_inv_eq hh_ne]
      have hmul := wt_le_orderTop_mul hinv hw
      have h2p_le : 2 * p ≤ 2 * p ^ 2 := by nlinarith
      exact (wt_le_wt.mpr (by omega)).trans hmul
    have hu_in : h⁻¹ * w ∈ RHeis1 p y₁ := m_pow_subset_RHeis1 hy₁_ne hy₁_ord hu_m
    have hres := hmap (h⁻¹ * w) hu_in
    rwa [← mul_assoc, mul_inv_cancel₀ hh_ne, one_mul] at hres
  -- Also every `u ∈ RHeis1 p y₁` has `u ∈ 𝔪^{2p - 1}`!
  have hR1_sub : RHeis1 p y₁ ⊆ m_ideal p (2 * p - 1) := by
    intro u hu
    have hwp_t1 : wp p (HahnSeries.single (-1) (1 : ZMod p)) = y₁ - HahnSeries.single (-1) 1 := by
      rw [wp_single_eq]; dsimp only [y₁]
      exact congrArg (fun x => x - HahnSeries.single (-1) 1)
        (congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod p)) (by ring))
    have hy₁_as' : ASEq p y₁ (HahnSeries.C 1 * HahnSeries.single (-1) 1) :=
      ⟨HahnSeries.single (-1) 1, by rw [hwp_t1, HahnSeries.C.map_one, one_mul]⟩
    have ht_in : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1 ∈ RHeis1 p y₁ := by
      refine ⟨by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega, ?_⟩
      have huy : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) (1 : ZMod p) * y₁ =
          HahnSeries.single ((p - 1 : ℕ) : ℤ) 1 := by
        dsimp only [y₁]; rw [single_one_mul, show ((2 * p - 1 : ℕ) : ℤ) + -(p : ℤ) = ((p - 1 : ℕ) : ℤ) by omega]
      have huy_m : HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) (1 : ZMod p) * y₁ ∈ m_ideal p (p - 1) := by
        rw [huy]; change wt ((p - 1 : ℕ) : ℤ) ≤ _; rw [orderTop_single_wt one_ne_zero]
      have hmargin : (1 : ℤ) ≤ (p : ℤ) * ((p - 1 : ℕ) : ℤ) - (p : ℤ) := by
        have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [h1]; nlinarith
      rw [heis_small_fst_linearize (A := p - 1) (D := p) (by omega) huy_m hy₁_o.ge hmargin]
      refine ⟨1, ?_⟩
      rw [huy, HahnSeries.C.map_one, add_zero, neg_mul, one_mul]
      have hm : HahnSeries.single ((p - 1 : ℕ) : ℤ) (1 : ZMod p) * y₁ = HahnSeries.single (-1) 1 := by
        dsimp only [y₁]; rw [single_one_mul, show ((p - 1 : ℕ) : ℤ) + -(p : ℤ) = -1 by omega]
      rw [hm]; exact ⟨HahnSeries.single (-1) 1, by rw [hwp_t1]; ring⟩
    obtain ⟨c, hrem⟩ := (RHeis1_depth_p_char hp3 one_ne_zero hy₁_o hy₁_as' ht_in u).mp hu
    have hrew : u = HahnSeries.C c * HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1 +
        (u - HahnSeries.C c * HahnSeries.single ((2 * p - 1 : ℕ) : ℤ) 1) := by ring
    rw [hrew]
    refine add_mem_m_ideal ?_ (m_ideal_mono (by omega) hrem)
    exact mul_O_mem_m_ideal (C_mem_O_sub c) (by change wt ((2 * p - 1 : ℕ) : ℤ) ≤ _; rw [orderTop_single_wt one_ne_zero])
  ext h
  change (h ∈ O_sub p ∧ ∀ u ∈ RHeis1 p y₄, h * u ∈ RHeis1 p (y₄ ^ p)) ↔
    (h ∈ O_sub p ∧ ∀ u ∈ RHeis1 p y₁, h * u ∈ RHeis1 p (y₁ ^ p))
  rw [hR_eq]
  apply and_congr_right; intro hhO
  constructor
  · intro hmap
    have hh_m := hval_bound (y₄ ^ p) 2 h2ne hy₄p_o hy₄p_as h hhO hmap
    intro u hu
    have hhu_m : h * u ∈ m_ideal p (p ^ 2 + p + 1) := by
      have h1 := mul_mem_m_ideal hh_m (hR1_sub hu)
      refine m_ideal_mono ?_ h1
      have : 2 * p ≤ 2 * p ^ 2 := by nlinarith
      have : p + 2 ≤ p ^ 2 := by nlinarith
      omega
    have hres := hmap u hu
    rw [hy₄p] at hres; rw [hy₁p]
    exact (RHeis1_spoof4_k2_agree_above hp3 hhu_m).mp hres
  · intro hmap
    have hh_m := hval_bound (y₁ ^ p) 1 one_ne_zero hy₁p_o hy₁p_as h hhO hmap
    intro u hu
    have hhu_m : h * u ∈ m_ideal p (p ^ 2 + p + 1) := by
      have h1 := mul_mem_m_ideal hh_m (hR1_sub hu)
      refine m_ideal_mono ?_ h1
      have : 2 * p ≤ 2 * p ^ 2 := by nlinarith
      have : p + 2 ≤ p ^ 2 := by nlinarith
      omega
    have hres := hmap u hu
    rw [hy₁p] at hres; rw [hy₄p]
    exact (RHeis1_spoof4_k2_agree_above hp3 hhu_m).mpr hres

/-! ### 1.5 All-Odd-`p`, All-`k ≥ 3` Sharp Break of Literal Stabilizer Equality (`H` vs. `S_4`) -/

/-- Helper: leading coefficient `1` of `(frobSumPow p (single (-1) 1) k)⁻¹` at exponent `p^k`. -/
private lemma coeff_inv_frobSumPow_H (k : ℕ) :
    ((frobSumPow p (HahnSeries.single (-1) 1) k)⁻¹).coeff ((p ^ k : ℕ) : ℤ) = 1 := by
  set y₀ : K p := HahnSeries.single (-1) 1
  set Q : K p := frobSumPow p y₀ k
  have hy₀_o : y₀.orderTop = wt (-1) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
  obtain ⟨hy₀_ne, hy₀_ord⟩ := order_eq_of_orderTop_eq_wt hy₀_o
  have hQ_o : Q.orderTop = wt (-((p ^ k : ℕ) : ℤ)) := by
    simpa using orderTop_frobSumPow (d₀ := 1) le_rfl hy₀_ne hy₀_ord k
  obtain ⟨hQ_ne, hQ_ord⟩ := order_eq_of_orderTop_eq_wt hQ_o
  have hQinv_o : Q⁻¹.orderTop = wt ((p ^ k : ℕ) : ℤ) := by rw [orderTop_inv_eq hQ_ne, hQ_ord, neg_neg]
  have hQ_lead : Q.coeff (-((p ^ k : ℕ) : ℤ)) = 1 := by
    dsimp only [Q, frobSumPow]
    rw [Finset.sum_range_succ, HahnSeries.coeff_add]
    have hlead : (y₀ ^ (p ^ k)).coeff (-((p ^ k : ℕ) : ℤ)) = 1 := by
      dsimp only [y₀]; rw [single_pow_p_pow, HahnSeries.coeff_single]; simp
    have hrest : (∑ j ∈ Finset.range k, y₀ ^ (p ^ j)).coeff (-((p ^ k : ℕ) : ℤ)) = 0 := by
      apply coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le (wt_lt_wt.mpr (by omega : -((p ^ k : ℕ) : ℤ) < -((p ^ k : ℕ) : ℤ) + 1)) ?_
      apply wt_le_orderTop_finset_sum
      intro j hj; rw [Finset.mem_range] at hj
      rw [orderTop_pow_of_ne_zero hy₀_ne (p ^ j), hy₀_ord, wt_le_wt]
      have hlt : p ^ j < p ^ k := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj
      omega
    rw [hrest, hlead, zero_add]
  have hmul_c0 : (Q * Q⁻¹).coeff 0 = Q.coeff (-((p ^ k : ℕ) : ℤ)) * Q⁻¹.coeff ((p ^ k : ℕ) : ℤ) := by
    -- Split `Q = single (-p^k) 1 + Q_hi` and `Q⁻¹ = single (p^k) c + R_hi`
    set c : ZMod p := Q⁻¹.coeff ((p ^ k : ℕ) : ℤ)
    set Q_hi : K p := Q - HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1
    set R_hi : K p := Q⁻¹ - HahnSeries.single ((p ^ k : ℕ) : ℤ) c
    have hQhi : wt (-((p ^ k : ℕ) : ℤ) + 1) ≤ Q_hi.orderTop := by
      by_contra hnot
      have hne : Q_hi ≠ 0 := fun hz => hnot (by rw [hz, HahnSeries.orderTop_zero]; exact le_top)
      have hle : Q_hi.order ≤ -((p ^ k : ℕ) : ℤ) := by
        rw [orderTop_eq_wt_order hne, wt_le_wt] at hnot; omega
      have hge : -((p ^ k : ℕ) : ℤ) ≤ Q_hi.order := by
        have h1 : wt (-((p ^ k : ℕ) : ℤ)) ≤ Q_hi.orderTop :=
          wt_le_orderTop_sub_same hQ_o.ge (by rw [orderTop_single_wt one_ne_zero])
        rwa [orderTop_eq_wt_order hne, wt_le_wt] at h1
      have heq : Q_hi.order = -((p ^ k : ℕ) : ℤ) := by omega
      have h0 : Q_hi.coeff Q_hi.order = 0 := by
        rw [heq]; dsimp only [Q_hi]; rw [HahnSeries.coeff_sub, hQ_lead, HahnSeries.coeff_single]; simp
      exact coeff_order_ne_zero' hne h0
    have hRhi : wt (((p ^ k : ℕ) : ℤ) + 1) ≤ R_hi.orderTop := by
      by_contra hnot
      have hne : R_hi ≠ 0 := fun hz => hnot (by rw [hz, HahnSeries.orderTop_zero]; exact le_top)
      have hle : R_hi.order ≤ ((p ^ k : ℕ) : ℤ) := by
        rw [orderTop_eq_wt_order hne, wt_le_wt] at hnot; omega
      have hge : ((p ^ k : ℕ) : ℤ) ≤ R_hi.order := by
        have h1 : wt ((p ^ k : ℕ) : ℤ) ≤ R_hi.orderTop := by
          refine wt_le_orderTop_sub_same hQinv_o.ge ?_
          by_cases hc : c = 0
          · rw [hc, map_zero, HahnSeries.orderTop_zero]; exact le_top
          · rw [orderTop_single_wt hc]
        rwa [orderTop_eq_wt_order hne, wt_le_wt] at h1
      have heq : R_hi.order = ((p ^ k : ℕ) : ℤ) := by omega
      have h0 : R_hi.coeff R_hi.order = 0 := by
        rw [heq]; dsimp only [R_hi]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]; simp [c]
      exact coeff_order_ne_zero' hne h0
    have hexp : Q * Q⁻¹ = HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 * HahnSeries.single ((p ^ k : ℕ) : ℤ) c +
        (HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 * R_hi + Q_hi * Q⁻¹) := by
      have h1 : Q = HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 + Q_hi := by dsimp only [Q_hi]; ring
      have h2 : Q⁻¹ = HahnSeries.single ((p ^ k : ℕ) : ℤ) c + R_hi := by dsimp only [R_hi]; ring
      linear_combination Q⁻¹ * h1 + HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 * h2
    have hrem_m1 : HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 * R_hi + Q_hi * Q⁻¹ ∈ m_ideal p 1 := by
      refine add_mem_m_ideal ?_ ?_
      · change wt 1 ≤ _
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (orderTop_single_wt one_ne_zero).ge hRhi)
      · change wt 1 ≤ _
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hQhi hQinv_o.ge)
    rw [hexp, HahnSeries.coeff_add, (mem_m_ideal_iff_coeff_lt_zero 1 _).mp hrem_m1 0 (by omega), add_zero,
      HahnSeries.single_mul_single, neg_add_cancel, HahnSeries.coeff_single, ite_eq_left rfl, hQ_lead]
  rw [mul_inv_cancel₀ hQ_ne, hQ_lead, one_mul] at hmul_c0
  change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = _ at hmul_c0
  simpa using hmul_c0.symm

set_option maxHeartbeats 400000 in
/-- **All-Odd-`p`, All-`k ≥ 3` Sharp Break of Literal Stabilizer Equality (`Stab_RHeis1_spoof4_ne_ge3`):**
For EVERY odd prime `p ≥ 3` and EVERY `k ≥ 3`,
`h_H(p, k) ∈ Stab p (RHeis1 p (t^{-p^k}))` YET `h_H(p, k) ∉ Stab p (RHeis1 p (t^{-p^k} + t^{-p^{k-1}}))`,
proving `Stab p (RHeis1 p (t^{-p^k} + t^{-p^{k-1}})) ≠ Stab p (RHeis1 p (t^{-p^k}))`! -/
theorem Stab_RHeis1_spoof4_ne_ge3 (hp3 : 3 ≤ p) {k : ℕ} (hk : 3 ≤ k) :
    let y_H : K p := HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1
    let y_S4 : K p := HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 + HahnSeries.single (-((p ^ (k - 1) : ℕ) : ℤ)) 1
    let h_H : K p := (frobSumPow p (HahnSeries.single (-1) 1) k)⁻¹
    h_H ∈ Stab p (RHeis1 p y_H) ∧ h_H ∉ Stab p (RHeis1 p y_S4) ∧
      Stab p (RHeis1 p y_S4) ≠ Stab p (RHeis1 p y_H) := by
  dsimp only
  have hp : 0 < p := prime_pos (p := p)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set y₀ : K p := HahnSeries.single (-1) 1
  set y_H : K p := HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1
  set y_S4 : K p := HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 + HahnSeries.single (-((p ^ (k - 1) : ℕ) : ℤ)) 1
  set Q : K p := frobSumPow p y₀ k
  set h_H : K p := Q⁻¹
  have hh_in_H : h_H ∈ Stab p (RHeis1 p y_H) := inv_frobSum_mem_Stab_RHeis1 k
  suffices hnot : h_H ∉ Stab p (RHeis1 p y_S4) by
    exact ⟨hh_in_H, hnot, fun heq => hnot (heq.symm ▸ hh_in_H)⟩
  -- Construct explicit witness `u₄ = y_S4⁻¹ * wp p z₁ ∈ RHeis1 p y_S4` with `s = (p - 1) * p^{k - 2}`!
  set d : ℕ := p ^ k
  set dm1 : ℕ := p ^ (k - 1)
  set dm2 : ℕ := p ^ (k - 2)
  set s : ℕ := (p - 1) * dm2
  set r₁ : ℕ := p ^ 2 + p - 1
  set r₂ : ℕ := 2 * p - 1
  have hd_eq : d = p * dm1 := by dsimp only [d, dm1]; rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hdm1_eq : dm1 = p * dm2 := by dsimp only [dm1, dm2]; rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hdm2_ge : p ≤ dm2 := by
    dsimp only [dm2]
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (k - 2) := Nat.pow_le_pow_right hp (by omega)
  have hdm1_pos : 1 ≤ dm1 := Nat.one_le_pow (k - 1) p hp
  have hd_sub : d - dm1 = (p - 1) * dm1 := by
    have hdm1_le : dm1 ≤ p * dm1 := by nlinarith
    rw [hd_eq]; zify [hdm1_le, (show 1 ≤ p by omega)]; ring
  have hps_eq : p * s = (p - 1) * dm1 := by dsimp only [s]; rw [hdm1_eq]; ring
  have hgap_r1 : r₁ + 1 ≤ (p - 1) * dm1 := by
    have h1 : p ^ 2 ≤ dm1 := by rw [hdm1_eq]; nlinarith
    have hpm1 : 2 ≤ p - 1 := by omega
    have h2 : 2 * p ^ 2 ≤ (p - 1) * dm1 := by nlinarith
    have h3 : p ≤ p ^ 2 := by nlinarith
    dsimp only [r₁]; omega
  have hgap_r2 : r₂ + 1 ≤ (p - 1) * dm1 := by
    have hr2_le : r₂ ≤ r₁ := by
      have : p ≤ p ^ 2 := by nlinarith
      dsimp only [r₁, r₂]; omega
    omega
  have hr1_lt_d : r₁ < d := by omega
  have hr2_lt_d : r₂ < d := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)); omega
  have hC2 : (HahnSeries.C (2 : ZMod p) : K p) = 2 := by
    have : (2 : ZMod p) = 1 + 1 := by norm_num
    rw [this, map_add, HahnSeries.C.map_one]; ring
  set z₁ : K p := HahnSeries.single (-(s : ℤ)) 1 -
      HahnSeries.single (((d - r₁ : ℕ) : ℤ)) 1 - HahnSeries.single (((d - r₂ : ℕ) : ℤ)) 1
  have hyS4_o : y_S4.orderTop = wt (-(d : ℤ)) :=
    orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
      (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; have : dm1 + 1 ≤ d := (by rw [hd_eq]; nlinarith); omega)
  obtain ⟨hyS4_ne, hyS4_ord⟩ := order_eq_of_orderTop_eq_wt hyS4_o
  -- Step 1: `z₁ * y_S4 ∈ ℘(K)`!
  have hz1_yS4_as : ASZero p (z₁ * y_S4) := by
    have hpow1 : (HahnSeries.single (-(r₁ : ℤ)) (1 : ZMod p) : K p) ^ (p ^ (k - 2)) =
        HahnSeries.single (-((d + s : ℕ) : ℤ)) 1 := by
      rw [single_pow_p_pow]; congr 1
      have h1 : dm2 * r₁ = d + s := by
        dsimp only [r₁, s]; rw [hd_eq, hdm1_eq]
        zify [(show 1 ≤ p ^ 2 + p by nlinarith), (show 1 ≤ p by omega)]; ring
      have h1z : ((dm2 : ℕ) : ℤ) * (r₁ : ℤ) = ((d + s : ℕ) : ℤ) := by exact_mod_cast h1
      dsimp only [dm2] at h1z; rw [mul_neg, h1z]
    have hpow2 : (HahnSeries.single (-(r₂ : ℤ)) (1 : ZMod p) : K p) ^ (p ^ (k - 2)) =
        HahnSeries.single (-((dm1 + s : ℕ) : ℤ)) 1 := by
      rw [single_pow_p_pow]; congr 1
      have h2 : dm2 * r₂ = dm1 + s := by
        dsimp only [r₂, s]; rw [hdm1_eq]
        zify [(show 1 ≤ 2 * p by omega), (show 1 ≤ p by omega)]; ring
      have h2z : ((dm2 : ℕ) : ℤ) * (r₂ : ℤ) = ((dm1 + s : ℕ) : ℤ) := by exact_mod_cast h2
      dsimp only [dm2] at h2z; rw [mul_neg, h2z]
    have hexp : z₁ * y_S4 =
        (HahnSeries.single (-((d + s : ℕ) : ℤ)) 1 - HahnSeries.single (-(r₁ : ℤ)) 1) +
        (HahnSeries.single (-((dm1 + s : ℕ) : ℤ)) 1 - HahnSeries.single (-(r₂ : ℤ)) 1) -
        (HahnSeries.single (((d - r₁ - dm1 : ℕ) : ℤ)) 1 + HahnSeries.single (((d - r₂ - dm1 : ℕ) : ℤ)) 1) := by
      dsimp only [z₁, y_S4]
      rw [sub_mul, sub_mul, mul_add, mul_add, mul_add,
        single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul]
      have e1 : -(s : ℤ) + -(d : ℤ) = -((d + s : ℕ) : ℤ) := by push_cast; ring
      have e2 : -(s : ℤ) + -(dm1 : ℤ) = -((dm1 + s : ℕ) : ℤ) := by push_cast; ring
      have e3 : ((d - r₁ : ℕ) : ℤ) + -(d : ℤ) = -(r₁ : ℤ) := by omega
      have e4 : ((d - r₁ : ℕ) : ℤ) + -(dm1 : ℤ) = ((d - r₁ - dm1 : ℕ) : ℤ) := by omega
      have e5 : ((d - r₂ : ℕ) : ℤ) + -(d : ℤ) = -(r₂ : ℤ) := by omega
      have e6 : ((d - r₂ : ℕ) : ℤ) + -(dm1 : ℤ) = ((d - r₂ - dm1 : ℕ) : ℤ) := by omega
      rw [e1, e2, e3, e4, e5, e6]; ring
    rw [hexp]
    have has1 : ASZero p (HahnSeries.single (-((d + s : ℕ) : ℤ)) 1 - HahnSeries.single (-(r₁ : ℤ)) 1) := by
      rw [← hpow1]; exact asZero_pow_p_pow_sub _ (k - 2)
    have has2 : ASZero p (HahnSeries.single (-((dm1 + s : ℕ) : ℤ)) 1 - HahnSeries.single (-(r₂ : ℤ)) 1) := by
      rw [← hpow2]; exact asZero_pow_p_pow_sub _ (k - 2)
    have htail : HahnSeries.single (((d - r₁ - dm1 : ℕ) : ℤ)) (1 : ZMod p) +
        HahnSeries.single (((d - r₂ - dm1 : ℕ) : ℤ)) 1 ∈ m_ideal p 1 := by
      refine add_mem_m_ideal ?_ ?_
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
    exact asZero_sub (asZero_add has1 has2) (asZero_of_mem_m htail)
  -- Step 2: `wp p z₁` has exact order `-p * s = -(p - 1) * dm1` with leading term `single (-ps) 1`!
  have hwpz1_eq : wp p z₁ = HahnSeries.single (-((p * s : ℕ) : ℤ)) 1 +
      (-HahnSeries.single (-(s : ℤ)) 1 - wp p (HahnSeries.single (((d - r₁ : ℕ) : ℤ)) 1) -
        wp p (HahnSeries.single (((d - r₂ : ℕ) : ℤ)) 1)) := by
    dsimp only [z₁]; rw [wp_sub, wp_sub, wp_single_eq]
    have e1 : (p : ℤ) * -(s : ℤ) = -((p * s : ℕ) : ℤ) := by push_cast; ring
    rw [e1]; ring
  have hwpz1_rest_ge : wt (-((p * s : ℕ) : ℤ) + 1) ≤
      (-HahnSeries.single (-(s : ℤ)) (1 : ZMod p) - wp p (HahnSeries.single (((d - r₁ : ℕ) : ℤ)) 1) -
        wp p (HahnSeries.single (((d - r₂ : ℕ) : ℤ)) 1)).orderTop := by
    have hs_pos : 1 ≤ s := by dsimp only [s]; nlinarith
    have hps_gt : s + 1 ≤ p * s := by nlinarith
    have h1 : wt (-((p * s : ℕ) : ℤ) + 1) ≤ (-HahnSeries.single (-(s : ℤ)) (1 : ZMod p)).orderTop := by
      rw [HahnSeries.orderTop_neg, orderTop_single_wt one_ne_zero, wt_le_wt]; omega
    have h2 : wt (-((p * s : ℕ) : ℤ) + 1) ≤ (wp p (HahnSeries.single (((d - r₁ : ℕ) : ℤ)) 1)).orderTop := by
      rw [wp_single_eq]
      refine wt_le_orderTop_sub_same ?_ ?_
      · rw [orderTop_single_wt one_ne_zero, wt_le_wt]
        have hnn : (0 : ℤ) ≤ (p : ℤ) * ((d - r₁ : ℕ) : ℤ) := by positivity
        omega
      · rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
    have h3 : wt (-((p * s : ℕ) : ℤ) + 1) ≤ (wp p (HahnSeries.single (((d - r₂ : ℕ) : ℤ)) 1)).orderTop := by
      rw [wp_single_eq]
      refine wt_le_orderTop_sub_same ?_ ?_
      · rw [orderTop_single_wt one_ne_zero, wt_le_wt]
        have hnn : (0 : ℤ) ≤ (p : ℤ) * ((d - r₂ : ℕ) : ℤ) := by positivity
        omega
      · rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
    exact wt_le_orderTop_sub_same (wt_le_orderTop_sub_same h1 h2) h3
  have hwpz1_o : (wp p z₁).orderTop = wt (-((p * s : ℕ) : ℤ)) := by
    rw [hwpz1_eq]; exact orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero) hwpz1_rest_ge
  set u₄ : K p := y_S4⁻¹ * wp p z₁
  have hu₄_in : u₄ ∈ RHeis1 p y_S4 := by
    rw [RHeis1_eq_inv_mul_wp_ZHeis hyS4_ne]
    refine ⟨z₁, ⟨?_, hz1_yS4_as⟩, rfl⟩
    change wt 1 ≤ (y_S4⁻¹ * wp p z₁).orderTop
    have hyinv : wt (d : ℤ) ≤ y_S4⁻¹.orderTop := by rw [orderTop_inv_eq hyS4_ne, hyS4_ord, neg_neg]
    have hdm1_pos : 1 ≤ dm1 := Nat.one_le_pow (k - 1) p hp
    have hps_lt_d : p * s + 1 ≤ d := by
      have : p * s + dm1 = d := by rw [hps_eq, ← hd_sub]; have : dm1 ≤ d := (by rw [hd_eq]; nlinarith); omega
      omega
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv hwpz1_o.ge)
  -- Step 3: Suppose `h_H ∈ Stab p (RHeis1 p y_S4)`, so `h_H * u₄ ∈ RHeis1 p y_S4`!
  intro hstab
  have hhu₄_in : h_H * u₄ ∈ RHeis1 p y_S4 := hstab.2 u₄ hu₄_in
  have hy₀_o : y₀.orderTop = wt (-1) := orderTop_single_wt one_ne_zero
  obtain ⟨hy₀_ne, hy₀_ord⟩ := order_eq_of_orderTop_eq_wt hy₀_o
  have hQ_o : Q.orderTop = wt (-(d : ℤ)) := by
    simpa [d] using orderTop_frobSumPow (d₀ := 1) le_rfl hy₀_ne hy₀_ord k
  obtain ⟨hQ_ne, hQ_ord⟩ := order_eq_of_orderTop_eq_wt hQ_o
  have hh_o : h_H.orderTop = wt (d : ℤ) := by dsimp only [h_H]; rw [orderTop_inv_eq hQ_ne, hQ_ord, neg_neg]
  have ha_eq : h_H * u₄ * y_S4 = h_H * wp p z₁ := by
    dsimp only [u₄]; field_simp [hyS4_ne]
  set a : K p := h_H * wp p z₁
  have ha_o : a.orderTop = wt (dm1 : ℤ) := by
    dsimp only [a]; rw [HahnSeries.orderTop_mul, hh_o, hwpz1_o, ← wt_add]
    congr 1; rw [hps_eq, hd_eq]; zify [(show 1 ≤ p by omega)]; ring
  have hdm1_ge1 : 1 ≤ dm1 := Nat.one_le_pow (k - 1) p hp
  have ha_m : a ∈ m_ideal p dm1 := by change wt (dm1 : ℤ) ≤ a.orderTop; rw [ha_o]
  obtain ⟨z₁', hz₁'_wp, hz₁'_m⟩ := exists_wp_root_of_mem_m hdm1_ge1 ha_m
  -- Exact identity: `z₁' * y_H ∈ ℘(K)` (by the same Frobenius-sum proof!)
  have hz1'_yH_as : ASZero p (z₁' * y_H) := by
    have hz_iter := wp_root_iter_sub hz₁'_wp (k + 1)
    have hyH_o : y_H.orderTop = wt (-(d : ℤ)) := orderTop_single_wt one_ne_zero
    have hyH_eq : y_H = y₀ ^ (p ^ k) := by
      dsimp only [y_H, y₀]; rw [single_pow_p_pow]
      exact congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod p)) (by ring)
    have htail_m1 : z₁' ^ (p ^ (k + 1)) * y_H ∈ m_ideal p 1 := by
      change wt 1 ≤ (z₁' ^ (p ^ (k + 1)) * y_H).orderTop
      have hpow := wt_le_orderTop_pow (p ^ (k + 1)) (m_ideal_mono hdm1_ge1 hz₁'_m)
      have hmul := wt_le_orderTop_mul hpow hyH_o.ge
      refine (wt_le_wt.mpr ?_).trans hmul
      have hd_pos : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.one_le_pow k p hp
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
      have hrew : ((p ^ (k + 1) : ℕ) : ℤ) * 1 + -(d : ℤ) = ((p : ℤ) - 1) * (d : ℤ) := by
        dsimp only [d]; push_cast [pow_succ]; ring
      simp only [Nat.cast_one]; nlinarith
    have hsum_as : ASZero p ((∑ r ∈ Finset.range (k + 1), a ^ (p ^ r)) * y_H - a * Q) := by
      rw [Finset.sum_mul]
      have hQ_rew : Q = ∑ r ∈ Finset.range (k + 1), y₀ ^ (p ^ (k - r)) := by
        dsimp only [Q, frobSumPow]
        refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro r hr; rw [Finset.mem_range] at hr; exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range] at hj; congr 2; omega
      rw [hQ_rew, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply asZero_finset_sum
      intro r hr; rw [Finset.mem_range] at hr
      have hterm : a ^ (p ^ r) * y_H = (a * y₀ ^ (p ^ (k - r))) ^ (p ^ r) := by
        rw [mul_pow a (y₀ ^ (p ^ (k - r))) (p ^ r), ← pow_mul, ← pow_add, show (k - r) + r = k by omega, ← hyH_eq]
      rw [hterm]; exact asZero_pow_p_pow_sub _ r
    have haQ_wp : ASZero p (a * Q) := by
      have : a * Q = wp p z₁ := by dsimp only [a, h_H]; rw [mul_comm Q⁻¹, mul_assoc, inv_mul_cancel₀ hQ_ne, mul_one]
      rw [this]; exact ⟨z₁, rfl⟩
    have hrew : z₁' * y_H = z₁' ^ (p ^ (k + 1)) * y_H - ((∑ r ∈ Finset.range (k + 1), a ^ (p ^ r)) * y_H - a * Q) - a * Q := by
      conv_lhs => rw [hz_iter]
      ring
    rw [hrew]; exact asZero_sub (asZero_sub (asZero_of_mem_m htail_m1) hsum_as) haQ_wp
  -- Step 4: Compute `z₁' * t^{-dm1} ≡ -1 (mod 𝔪)`!
  have hz1'_id : z₁' = z₁' ^ p - a := by have h := hz₁'_wp; dsimp [wp] at h; linear_combination -h
  have hz1p_m1 : z₁' ^ p * HahnSeries.single (-(dm1 : ℤ)) 1 ∈ m_ideal p 1 := by
    change wt 1 ≤ _
    have hpow := wt_le_orderTop_pow p hz₁'_m
    have hmul := wt_le_orderTop_mul hpow (orderTop_single_wt (a := -(dm1 : ℤ)) (one_ne_zero : (1 : ZMod p) ≠ 0)).ge
    refine (wt_le_wt.mpr ?_).trans hmul
    have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    have hdm1z : (1 : ℤ) ≤ (dm1 : ℤ) := by exact_mod_cast hdm1_ge1
    nlinarith
  have ha_coeff : a.coeff (dm1 : ℤ) = 1 := by
    have hh_lead : h_H.coeff (d : ℤ) = 1 := coeff_inv_frobSumPow_H k
    set h_rem : K p := h_H - HahnSeries.single (d : ℤ) 1
    have hh_rem : wt ((d : ℤ) + 1) ≤ h_rem.orderTop := by
      by_contra hnot
      have hne : h_rem ≠ 0 := fun hz => hnot (by rw [hz, HahnSeries.orderTop_zero]; exact le_top)
      have hle : h_rem.order ≤ (d : ℤ) := by rw [orderTop_eq_wt_order hne, wt_le_wt] at hnot; omega
      have hge : (d : ℤ) ≤ h_rem.order := by
        have h1 : wt (d : ℤ) ≤ h_rem.orderTop := wt_le_orderTop_sub_same hh_o.ge (by rw [orderTop_single_wt one_ne_zero])
        rwa [orderTop_eq_wt_order hne, wt_le_wt] at h1
      have heq : h_rem.order = (d : ℤ) := by omega
      have h0 : h_rem.coeff h_rem.order = 0 := by
        rw [heq]; dsimp only [h_rem]; rw [HahnSeries.coeff_sub, hh_lead, HahnSeries.coeff_single]; simp
      exact coeff_order_ne_zero' hne h0
    set w_rem : K p := wp p z₁ - HahnSeries.single (-((p * s : ℕ) : ℤ)) 1
    have hw_rem : wt (-((p * s : ℕ) : ℤ) + 1) ≤ w_rem.orderTop := by
      have : w_rem = -HahnSeries.single (-(s : ℤ)) 1 - wp p (HahnSeries.single (((d - r₁ : ℕ) : ℤ)) 1) -
          wp p (HahnSeries.single (((d - r₂ : ℕ) : ℤ)) 1) := by dsimp only [w_rem]; rw [hwpz1_eq]; ring
      rw [this]; exact hwpz1_rest_ge
    have hexp : a = HahnSeries.single (d : ℤ) 1 * HahnSeries.single (-((p * s : ℕ) : ℤ)) 1 +
        (HahnSeries.single (d : ℤ) 1 * w_rem + h_rem * wp p z₁) := by
      dsimp only [a]
      have h1 : h_H = HahnSeries.single (d : ℤ) 1 + h_rem := by dsimp only [h_rem]; ring
      have h2 : wp p z₁ = HahnSeries.single (-((p * s : ℕ) : ℤ)) 1 + w_rem := by dsimp only [w_rem]; ring
      linear_combination wp p z₁ * h1 + HahnSeries.single (d : ℤ) 1 * h2
    have htail_hi : wt ((dm1 : ℤ) + 1) ≤ (HahnSeries.single (d : ℤ) 1 * w_rem + h_rem * wp p z₁).orderTop := by
      have heq_exp : (d : ℤ) + -((p * s : ℕ) : ℤ) = (dm1 : ℤ) := by
        rw [hps_eq, hd_eq]; zify [(show 1 ≤ p by omega)]; ring
      refine wt_le_orderTop_add_same ?_ ?_
      · exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (orderTop_single_wt one_ne_zero).ge hw_rem)
      · exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hh_rem hwpz1_o.ge)
    rw [hexp, HahnSeries.coeff_add, coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr (by omega)) htail_hi),
      add_zero, single_one_mul, HahnSeries.coeff_single]
    have heq_exp : (d : ℤ) + -((p * s : ℕ) : ℤ) = (dm1 : ℤ) := by
      rw [hps_eq, hd_eq]; zify [(show 1 ≤ p by omega)]; ring
    rw [heq_exp]; simp
  have ha_t_m1 : -(a * HahnSeries.single (-(dm1 : ℤ)) 1) - (-1) ∈ m_ideal p 1 := by
    rw [mem_m_ideal_iff_coeff_lt_zero]
    intro n hn
    have hO : a * HahnSeries.single (-(dm1 : ℤ)) 1 ∈ O_sub p := by
      change wt 0 ≤ _
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul ha_o.ge (orderTop_single_wt one_ne_zero).ge)
    have hn' : n < 0 ∨ n = 0 := by omega
    rcases hn' with hlt | rfl
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_neg, HahnSeries.coeff_neg,
        (mem_O_sub_iff_coeff_neg_zero _).mp hO n hlt]
      change -0 - -(HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff n = 0
      rw [HahnSeries.coeff_single, ite_eq_right (ne_of_lt hlt)]; simp
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_neg, HahnSeries.coeff_neg,
        mul_comm, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg, ha_coeff]
      change -1 - -(HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = 0
      rw [HahnSeries.coeff_single]; simp
  -- Step 5: Contradict `Heis p a y_S4 0`!
  have hheis : Heis p a y_S4 0 := by rw [← ha_eq]; exact hhu₄_in.2
  obtain ⟨c, hc⟩ := (heis_iff_exists_zmod hz₁'_wp).mp hheis
  have hyS4_as : ASEq p y_S4 (HahnSeries.C 2 * HahnSeries.single (-1) 1) := by
    have h1 : ASEq p (HahnSeries.single (-(d : ℤ)) (1 : ZMod p)) (HahnSeries.single (-1) 1) := by
      have h := asEq_pow_p_pow (HahnSeries.single (-1) (1 : ZMod p) : K p) k
      rw [single_pow_p_pow] at h; simpa [d] using h
    have h2 : ASEq p (HahnSeries.single (-(dm1 : ℤ)) (1 : ZMod p)) (HahnSeries.single (-1) 1) := by
      have h := asEq_pow_p_pow (HahnSeries.single (-1) (1 : ZMod p) : K p) (k - 1)
      rw [single_pow_p_pow] at h; simpa [dm1] using h
    have hsum := asEq_add h1 h2
    rwa [show HahnSeries.single (-1) (1 : ZMod p) + HahnSeries.single (-1) 1 =
      HahnSeries.C 2 * HahnSeries.single (-1) 1 by rw [hC2]; ring] at hsum
  have hfinal_as : ASZero p (HahnSeries.C (c * 2) * HahnSeries.single (-1) 1 - 1) := by
    have hrew : HahnSeries.C (c * 2) * HahnSeries.single (-1) 1 - 1 =
        ((z₁' + HahnSeries.C c) * y_S4 + 0) - z₁' * y_H - z₁' ^ p * HahnSeries.single (-(dm1 : ℤ)) 1
        - (-(a * HahnSeries.single (-(dm1 : ℤ)) 1) - (-1))
        - HahnSeries.C c * (y_S4 - HahnSeries.C 2 * HahnSeries.single (-1) 1) := by
      rw [map_mul]
      have hy_split : y_S4 = y_H + HahnSeries.single (-(dm1 : ℤ)) 1 := rfl
      linear_combination -HahnSeries.single (-(dm1 : ℤ)) (1 : ZMod p) * hz1'_id - z₁' * hy_split
    rw [hrew]
    exact asZero_sub (asZero_sub (asZero_sub (asZero_sub hc hz1'_yH_as) (asZero_of_mem_m hz1p_m1))
      (asZero_of_mem_m ha_t_m1)) (asZero_C_mul c hyS4_as)
  by_cases hc0 : c = 0
  · subst hc0; simp only [zero_mul, map_zero, zero_sub] at hfinal_as
    have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (by
      change wt 0 ≤ (-1 : K p).orderTop; rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_one]; exact le_rfl) hfinal_as
    change -(HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = 0 at h0
    rw [HahnSeries.coeff_single, ite_eq_left rfl, neg_eq_zero] at h0
    exact one_ne_zero h0
  · have hc2 : c * 2 ≠ 0 := mul_ne_zero hc0 h2ne
    have hterm_o : (HahnSeries.C (c * 2) * HahnSeries.single (-1) 1).orderTop = wt (-1) := by
      rw [C_mul_single', mul_one]; exact orderTop_single_wt hc2
    have htot_o : (HahnSeries.C (c * 2) * HahnSeries.single (-1) 1 - 1).orderTop = wt (-1) :=
      orderTop_sub_eq_wt_of_lt hterm_o (by rw [HahnSeries.orderTop_one]; exact le_rfl)
    obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt htot_o
    exact not_asZero_of_order_neg_not_dvd hne (by rw [ho]; omega)
      (by rw [ho, dvd_neg]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hfinal_as

/-! ### 1.6 Characteristic-2 Proper `S_4` Benchmark (`p = 2`) -/

/-- In characteristic 2, naive `S_4 = (t⁻² + t⁻¹)^{2^k}` lies in `℘(K 2)` for ALL `k : ℕ`. -/
theorem char2_naive_S4_mem_wp (k : ℕ) :
    ASZero 2 ((HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1) ^ (2 ^ k)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  have hbase : ASZero 2 (HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1) := by
    refine ⟨HahnSeries.single (-1) 1, ?_⟩
    rw [wp_single_eq]; norm_num
    linear_combination -HahnSeries.single (-1) (1 : ZMod 2) * h2
  exact asZero_frob_pow hbase k

/-- In characteristic 2, `(t⁻⁴ + t⁻¹)^{2^k}` ALSO lies in `℘(K 2)` for ALL `k : ℕ`! -/
theorem char2_S4_4_1_mem_wp (k : ℕ) :
    ASZero 2 ((HahnSeries.single (-4) 1 + HahnSeries.single (-1) 1) ^ (2 ^ k)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  have hbase : ASZero 2 (HahnSeries.single (-4) 1 + HahnSeries.single (-1) 1) := by
    refine ⟨HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1, ?_⟩
    rw [wp_add, wp_single_eq, wp_single_eq]; norm_num
    linear_combination -HahnSeries.single (-1) (1 : ZMod 2) * h2
  exact asZero_frob_pow hbase k

/-- The proper characteristic-2 `S_4` spoof:
`char2ProperS4 k := t^{-2^k} + t^{-2^{k-1}} + t^{-2^{k-2}} = (t⁻⁴ + t⁻² + t⁻¹)^{2^{k-2}}` (`k ≥ 2`). -/
def char2ProperS4 (k : ℕ) : K 2 :=
  HahnSeries.single (-((2 ^ k : ℕ) : ℤ)) 1 +
  HahnSeries.single (-((2 ^ (k - 1) : ℕ) : ℤ)) 1 +
  HahnSeries.single (-((2 ^ (k - 2) : ℕ) : ℤ)) 1

/-- `char2ProperS4 k` is AS-equivalent to `t⁻¹` (hence NOT in `℘(K 2)`) for ALL `k ≥ 2`! -/
theorem char2_proper_S4_asEq (k : ℕ) :
    ASEq 2 (char2ProperS4 k) (HahnSeries.single (-1) 1) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  have hpow : ∀ n : ℕ, ASEq 2 (HahnSeries.single (-((2 ^ n : ℕ) : ℤ)) (1 : ZMod 2)) (HahnSeries.single (-1) 1) := by
    intro n
    have h := asEq_pow_p_pow (p := 2) (HahnSeries.single (-1) (1 : ZMod 2) : K 2) n
    rw [single_pow_p_pow] at h; simpa using h
  have hsum := asEq_add (asEq_add (hpow k) (hpow (k - 1))) (hpow (k - 2))
  have hrhs : HahnSeries.single (-1) (1 : ZMod 2) + HahnSeries.single (-1) 1 + HahnSeries.single (-1) 1 =
      HahnSeries.single (-1) 1 := by linear_combination HahnSeries.single (-1) (1 : ZMod 2) * h2
  rwa [hrhs] at hsum

theorem char2_proper_S4_not_mem_wp (k : ℕ) : ¬ ASZero 2 (char2ProperS4 k) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro has
  have ht1 : ASZero 2 (HahnSeries.single (-1) (1 : ZMod 2)) := by
    have h := asZero_sub has (char2_proper_S4_asEq k)
    simpa using h
  have ho : (HahnSeries.single (-1) (1 : ZMod 2) : K 2).orderTop = wt (-1) := orderTop_single_wt one_ne_zero
  obtain ⟨hne, hor⟩ := order_eq_of_orderTop_eq_wt ho
  exact not_asZero_of_order_neg_not_dvd hne (by rw [hor]; omega) (by rw [hor]; decide) ht1

/-- **Characteristic-2 `k = 2` Exact Kernel & Stabilizer Collision (`RHeis1_char2_proper_S4_k2`):**
At `p = 2, k = 2` (`d = 4`), `RHeis1 2 (t⁻⁴ + t⁻² + t⁻¹) = RHeis1 2 (t⁻⁴)` (hence identical stabilizers!). -/
theorem RHeis1_char2_proper_S4_k2 :
    RHeis1 2 (char2ProperS4 2) = RHeis1 2 (HahnSeries.single (-4) 1) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  have hneg2 : ∀ x : K 2, -x = x := fun x => by linear_combination -x * h2
  set y₁ : K 2 := HahnSeries.single (-4) 1
  set y₄ : K 2 := char2ProperS4 2
  have hy₄_exp : y₄ = HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1 := by
    dsimp only [y₄, char2ProperS4]; norm_num
  have hy₁_o : y₁.orderTop = wt (-4) := orderTop_single_wt one_ne_zero
  have hy₄_o : y₄.orderTop = wt (-4) := by
    rw [hy₄_exp, add_assoc]
    exact orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
      (wt_le_orderTop_add_same (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
        (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega))
  obtain ⟨hy₁_ne, hy₁_ord⟩ := order_eq_of_orderTop_eq_wt hy₁_o
  obtain ⟨hy₄_ne, hy₄_ord⟩ := order_eq_of_orderTop_eq_wt hy₄_o
  -- Common basis modulo `𝔪^9`: `t^6 + t^8` and `t^7`!
  -- First show `RHeis1 2 y ⊆ 𝔪^6` for both `y₁` and `y₄` (via `RHeis1_subset_m_p_sq` + ruling out orders 4 and 5)!
  have hsub6 : ∀ y : K 2, y.orderTop = wt (-4) → ASEq 2 y (HahnSeries.single (-1) 1) →
      RHeis1 2 y ⊆ m_ideal 2 6 := by
    intro y hyo hy_as u hu
    obtain ⟨hy_ne, hy_ord⟩ := order_eq_of_orderTop_eq_wt hyo
    have hu4 : u ∈ m_ideal 2 4 := RHeis1_subset_m_p_sq (m := 0) hy_ne (by simpa using hy_ord) hu
    have hu5 : u ∈ m_ideal 2 5 := by
      by_contra hnot
      have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
      have hu_ord : u.order = 4 := by
        have h1 : wt 4 ≤ u.orderTop := hu4; rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
        change ¬ wt 5 ≤ u.orderTop at hnot; rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
      have huy_o : (u * y).orderTop = wt 0 := by
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hu_ord, hyo, ← wt_add, add_neg_cancel]
      obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt huy_o
      have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (by change wt 0 ≤ _; rw [huy_o]) (RHeis1_subset_R y hu).2
      rw [← ho] at h0; exact coeff_order_ne_zero' hne h0
    by_contra hnot
    have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
    have hu_ord : u.order = 5 := by
      have h1 : wt 5 ≤ u.orderTop := hu5; rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
      change ¬ wt 6 ≤ u.orderTop at hnot; rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
    have huy_m1 : u * y ∈ m_ideal 2 1 := by
      change wt 1 ≤ _; exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu5 hyo.ge)
    obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy_m1
    have hz_id : z₁ = z₁ ^ 2 + u * y := by have h := hz₁; dsimp [wp] at h; linear_combination -h - (u * y) * h2
    obtain ⟨k, hk⟩ := (heis_iff_exists_zmod hz₁).mp hu.2
    have hk' : ASZero 2 (u * y * y + (z₁ ^ 2 * y + HahnSeries.C k * HahnSeries.single (-1) 1)) := by
      have hrew : u * y * y + (z₁ ^ 2 * y + HahnSeries.C k * HahnSeries.single (-1) 1) =
          ((z₁ + HahnSeries.C k) * y + 0) - HahnSeries.C k * (y - HahnSeries.single (-1) 1) := by
        linear_combination -y * hz_id
      rw [hrew]; exact asZero_sub hk (asZero_C_mul k hy_as)
    have huy2_o : (u * y * y).orderTop = wt (-3) := by
      rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hu_ord,
        hyo, ← wt_add, ← wt_add]; rfl
    have hrest : wt (-2) ≤ (z₁ ^ 2 * y + HahnSeries.C k * HahnSeries.single (-1) 1).orderTop := by
      refine wt_le_orderTop_add_same ?_ ?_
      · have h2z : wt 2 ≤ (z₁ ^ 2).orderTop := by simpa using wt_le_orderTop_pow 2 (show wt 1 ≤ z₁.orderTop from hz₁m)
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h2z hyo.ge)
      · exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub k) (orderTop_single_wt one_ne_zero).ge)
    have htot_o : (u * y * y + (z₁ ^ 2 * y + HahnSeries.C k * HahnSeries.single (-1) 1)).orderTop = wt (-3) :=
      orderTop_add_eq_wt_of_lt huy2_o ((wt_le_wt.mpr (by omega)).trans hrest)
    obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt htot_o
    exact not_asZero_of_order_neg_not_dvd hne (by rw [ho]; omega) (by rw [ho]; decide) hk'
  -- For EVERY `u ∈ 𝔪^6`, `u * y₁` and `u * y₄` lie in `𝔪^2`, and `z₁ = u*y + (u*y)^2 + (u*y)^4 + ...`!
  -- Wait: `u * y ∈ 𝔪^2` has `2 * 2 - 4 = 0`! Expand `z₁ = z₁^4 + (u*y)^2 + u*y` (since `z₁^4 * y ∈ 𝔪^4 ⊆ 𝔪`!)
  -- Look at `((u*y)^2 + u*y) * y`:
  --   - For `y₁ = t⁻⁴`: `u = c6 t^6 + c7 t^7 + c8 t^8 + ...`, `(u*y₁)^2 * y₁ = c6 t^4 * t⁻⁴ = c6` (const term!)
  --     and `(u*y₁) * y₁ = c6 t⁻² + c7 t⁻¹ + c8`.
  --     So `z₁ * y₁ ≡ c6 (t⁻² + 1) + c7 t⁻¹ + c8 ≡ (c6 + c7) t⁻¹ + (c6 + c8) (mod wp)`!
  --     Can add `k * y₁ ≡ k t⁻¹`: so solvable iff `c6 + c8 = 0` (i.e. `c8 = c6`)!
  --   - For `y₄ = t⁻⁴ + t⁻² + t⁻¹`:
  --     `u * y₄ = c6 t^2 + c7 t^3 + (c6 + c8) t^4 + ...`
  --     `(u * y₄)^2 * y₄ = c6 t^4 * t⁻⁴ = c6 (mod 𝔪)`!
  --     `(u * y₄) * y₄ = c6 t⁻² + c7 t⁻¹ + (c6 + c8 + c6) * 1 (mod 𝔪) = c6 t⁻² + c7 t⁻¹ + c8 (mod 𝔪)`!!
  --     THE TWO `c6` TERMS CANCELLED IN CHAR 2 (`c6 + c6 = 0`)!!
  --     So `z₁ * y₄ ≡ (c6 + c7) t⁻¹ + (c6 + c8) (mod wp)` — LITERALLY IDENTICAL CONDITION `c6 + c8 = 0`!!
  have hchar6 : ∀ (y : K 2), y.orderTop = wt (-4) → ASEq 2 y (HahnSeries.single (-1) 1) →
      (∀ u ∈ m_ideal 2 6, (u * y * y + (u * y) ^ 2 * y).coeff 0 = u.coeff 6 + u.coeff 8) →
      ∀ u ∈ m_ideal 2 6, u ∈ RHeis1 2 y ↔ u.coeff 6 = u.coeff 8 := by
    intro y hyo hy_as hcoeff u hu6
    have hu1 : u ∈ m_ideal 2 1 := m_ideal_mono (by omega) hu6
    have huy2 : u * y ∈ m_ideal 2 2 := by
      change wt 2 ≤ _; exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu6 hyo.ge)
    obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 2) (by omega) huy2
    have hz_id : z₁ = z₁ ^ 4 + (u * y) ^ 2 + u * y := by
      have h1 : z₁ = z₁ ^ 2 + u * y := by have h := hz₁; dsimp [wp] at h; linear_combination -h - (u * y) * h2
      have hsq : z₁ ^ 2 = z₁ ^ 4 + (u * y) ^ 2 := by
        conv_lhs => rw [h1]
        rw [add_pow_char, ← pow_mul]
      linear_combination h1 + hsq
    have hz14y_m1 : z₁ ^ 4 * y ∈ m_ideal 2 1 := by
      change wt 1 ≤ _
      have h4 : wt 8 ≤ (z₁ ^ 4).orderTop := by simpa using wt_le_orderTop_pow 4 hz₁m
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h4 hyo.ge)
    -- Reduce `u * y * y` to its primitive ray `-1` and coeff `0`!
    -- Since `u ∈ 𝔪^6`, `u * y * y` has order `≥ -2`!
    have huy2_ge : wt (-2) ≤ (u * y * y).orderTop :=
      (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul huy2 hyo.ge)
    have hsq_O : (u * y) ^ 2 * y ∈ O_sub 2 := by
      change wt 0 ≤ _
      have h4 : wt 4 ≤ ((u * y) ^ 2).orderTop := by simpa using wt_le_orderTop_pow 2 huy2
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h4 hyo.ge)
    set S : K 2 := u * y * y + (u * y) ^ 2 * y
    have hS_ge : wt (-2) ≤ S.orderTop := wt_le_orderTop_add_same huy2_ge ((wt_le_wt.mpr (by omega)).trans hsq_O)
    set c2 : ZMod 2 := S.coeff (-2)
    set c1 : ZMod 2 := S.coeff (-1)
    set c0 : ZMod 2 := S.coeff 0
    have hS_m1 : S - (HahnSeries.single (-2) c2 + HahnSeries.single (-1) c1 + HahnSeries.C c0) ∈ m_ideal 2 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hcases : n < -2 ∨ n = -2 ∨ n = -1 ∨ n = 0 := by omega
      rcases hcases with hlt | rfl | rfl | rfl
      · rw [HahnSeries.coeff_sub, coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr hlt) hS_ge),
          HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.C_apply,
          HahnSeries.coeff_single, HahnSeries.coeff_single, HahnSeries.coeff_single]
        simp [show n ≠ -2 by omega, show n ≠ -1 by omega, show n ≠ 0 by omega]
      · simp [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.C_apply, c2]
      · simp [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.C_apply, c1]
      · simp [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.C_apply, c0]
    have hwp_c2 : wp 2 (HahnSeries.single (-1) c2) = HahnSeries.single (-2) c2 + HahnSeries.single (-1) c2 := by
      rw [wp_single_eq]; norm_num; linear_combination -HahnSeries.single (-1) c2 * h2
    have hS_as_iff : ∀ k : ZMod 2, ASZero 2 ((z₁ + HahnSeries.C k) * y + 0) ↔
        ASZero 2 (HahnSeries.single (-1) (c2 + c1 + k) + HahnSeries.C c0) := by
      intro k
      have hdiff : ((z₁ + HahnSeries.C k) * y + 0) - (HahnSeries.single (-1) (c2 + c1 + k) + HahnSeries.C c0) =
          z₁ ^ 4 * y + (S - (HahnSeries.single (-2) c2 + HahnSeries.single (-1) c1 + HahnSeries.C c0)) +
          wp 2 (HahnSeries.single (-1) c2) + HahnSeries.C k * (y - HahnSeries.single (-1) 1) := by
        rw [hwp_c2]
        have hadd1 : HahnSeries.single (-1) (c2 + c1 + k) =
            HahnSeries.single (-1) c2 + HahnSeries.single (-1) c1 + HahnSeries.C k * HahnSeries.single (-1) 1 := by
          rw [HahnSeries.single_add, HahnSeries.single_add, C_mul_single', mul_one]
        rw [hadd1]; dsimp only [S]
        linear_combination y * hz_id - HahnSeries.single (-1) c2 * h2
      have hdiff_as : ASZero 2 (((z₁ + HahnSeries.C k) * y + 0) - (HahnSeries.single (-1) (c2 + c1 + k) + HahnSeries.C c0)) := by
        rw [hdiff]
        exact asZero_add (asZero_add (asZero_add (asZero_of_mem_m hz14y_m1) (asZero_of_mem_m hS_m1))
          ⟨_, rfl⟩) (asZero_C_mul k hy_as)
      constructor
      · intro h; have := asZero_sub h hdiff_as; simpa using this
      · intro h; have := asZero_add h hdiff_as; simpa using this
    change (u ∈ m_ideal 2 1 ∧ Heis 2 (u * y) y 0) ↔ u.coeff 6 = u.coeff 8
    rw [heis_iff_exists_zmod hz₁]
    simp_rw [hS_as_iff]
    constructor
    · rintro ⟨_, k, hk⟩
      by_cases h1 : c2 + c1 + k = 0
      · rw [h1, map_zero, zero_add] at hk
        have hc0_0 := coeff_zero_eq_zero_of_asZero_of_mem_O (C_mem_O_sub c0) hk
        rw [HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl] at hc0_0
        have hce : c0 = u.coeff 6 + u.coeff 8 := hcoeff u hu6
        rw [hce] at hc0_0
        have h2z : (2 : ZMod 2) = 0 := rfl
        linear_combination hc0_0 - u.coeff 8 * h2z
      · have htot_o : (HahnSeries.single (-1) (c2 + c1 + k) + HahnSeries.C c0).orderTop = wt (-1) :=
          orderTop_add_eq_wt_of_lt (orderTop_single_wt h1) (C_mem_O_sub c0)
        obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt htot_o
        exact absurd hk (not_asZero_of_order_neg_not_dvd hne (by rw [ho]; omega) (by rw [ho]; decide))
    · intro heq
      refine ⟨hu1, c2 + c1, ?_⟩
      have hsum0 : c2 + c1 + (c2 + c1) = 0 := by
        have h2z : (2 : ZMod 2) = 0 := rfl
        linear_combination (c2 + c1) * h2z
      have hc0_0 : c0 = 0 := by
        change (u * y * y + (u * y) ^ 2 * y).coeff 0 = 0
        rw [hcoeff u hu6, heq]
        have h2z : (2 : ZMod 2) = 0 := rfl
        linear_combination u.coeff 8 * h2z
      rw [hsum0, hc0_0, map_zero, map_zero, add_zero]
      exact asZero_zero
  -- Check the 0-th coefficient formula for BOTH `y₁` and `y₄`!
  have hcoeff_y1 : ∀ u ∈ m_ideal 2 6, (u * y₁ * y₁ + (u * y₁) ^ 2 * y₁).coeff 0 = u.coeff 6 + u.coeff 8 := by
    intro u hu6
    have hy1_sq : y₁ * y₁ = HahnSeries.single (-8) 1 := by dsimp only [y₁]; rw [single_one_mul]; rfl
    have h1 : (u * y₁ * y₁).coeff 0 = u.coeff 8 := by
      rw [mul_assoc, hy1_sq, mul_comm, HahnSeries.coeff_single_mul, one_mul]; simp
    have h2 : ((u * y₁) ^ 2 * y₁).coeff 0 = u.coeff 6 := by
      rw [mul_pow, sq y₁, hy1_sq, mul_assoc, mul_comm (u ^ 2)]
      have hy1_3 : HahnSeries.single (-8) (1 : ZMod 2) * y₁ = HahnSeries.single (-12) 1 := by
        dsimp only [y₁]; rw [single_one_mul]; rfl
      rw [hy1_3, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg, coeff_pow_p]
      simp [show (2 : ℤ) ∣ 12 by decide]
    rw [HahnSeries.coeff_add, h1, h2, add_comm]
  have hcoeff_y4 : ∀ u ∈ m_ideal 2 6, (u * y₄ * y₄ + (u * y₄) ^ 2 * y₄).coeff 0 = u.coeff 6 + u.coeff 8 := by
    intro u hu6
    have hy4_sq : y₄ * y₄ = HahnSeries.single (-8) 1 + HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1 := by
      rw [hy₄_exp, ← sq, add_pow_char, add_pow_char]
      have hsq : ∀ a : ℤ, (HahnSeries.single a (1 : ZMod 2) : K 2) ^ 2 = HahnSeries.single (2 * a) 1 := fun a => by
        rw [sq, single_one_mul]; exact congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod 2)) (by ring)
      rw [hsq, hsq, hsq]; norm_num
    have h1 : (u * y₄ * y₄).coeff 0 = u.coeff 8 := by
      rw [mul_assoc, hy4_sq, mul_add, mul_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
        mul_comm u, HahnSeries.coeff_single_mul, one_mul,
        mul_comm u, HahnSeries.coeff_single_mul, one_mul,
        mul_comm u, HahnSeries.coeff_single_mul, one_mul]
      have h4 : u.coeff (0 - -4) = 0 := (mem_m_ideal_iff_coeff_lt_zero 6 u).mp hu6 4 (by omega)
      have h2' : u.coeff (0 - -2) = 0 := (mem_m_ideal_iff_coeff_lt_zero 6 u).mp hu6 2 (by omega)
      rw [h4, h2']; simp
    have h2' : ((u * y₄) ^ 2 * y₄).coeff 0 = u.coeff 6 := by
      rw [mul_pow, sq y₄, hy4_sq]
      set R_y4 : K 2 := HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1
      have hsplit : (HahnSeries.single (-8) 1 + HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1) * y₄ =
          HahnSeries.single (-12) 1 + ((HahnSeries.single (-8) 1) * R_y4 +
            (HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1) * y₄) := by
        have hy4_s : y₄ = HahnSeries.single (-4) 1 + R_y4 := by rw [hy₄_exp]; dsimp only [R_y4]; ring
        have hm : HahnSeries.single (-8) (1 : ZMod 2) * HahnSeries.single (-4) 1 = HahnSeries.single (-12) 1 := by
          rw [single_one_mul]; rfl
        linear_combination HahnSeries.single (-8) (1 : ZMod 2) * hy4_s + hm
      rw [mul_assoc, hsplit, mul_add, HahnSeries.coeff_add]
      have hrem_m1 : u ^ 2 * (HahnSeries.single (-8) 1 * R_y4 +
          (HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1) * y₄) ∈ m_ideal 2 1 := by
        change wt 1 ≤ _
        have hu2 : wt 12 ≤ (u ^ 2).orderTop := by simpa using wt_le_orderTop_pow 2 hu6
        have hR : wt (-2) ≤ R_y4.orderTop := wt_le_orderTop_add_same
          (by rw [orderTop_single_wt one_ne_zero]) (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
        have h10 : wt (-10) ≤ (HahnSeries.single (-8) 1 * R_y4 +
            (HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1) * y₄).orderTop := by
          refine wt_le_orderTop_add_same ?_ ?_
          · exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (orderTop_single_wt one_ne_zero).ge hR)
          · have h42 : wt (-4) ≤ (HahnSeries.single (-4) (1 : ZMod 2) + HahnSeries.single (-2) 1).orderTop :=
              wt_le_orderTop_add_same (by rw [orderTop_single_wt one_ne_zero])
                (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
            exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h42 hy₄_o.ge)
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu2 h10)
      rw [(mem_m_ideal_iff_coeff_lt_zero 1 _).mp hrem_m1 0 (by omega), add_zero,
        mul_comm, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg, coeff_pow_p]
      simp [show (2 : ℤ) ∣ 12 by decide]
    rw [HahnSeries.coeff_add, h1, h2', add_comm]
  have hy₁_as : ASEq 2 y₁ (HahnSeries.single (-1) 1) := by
    have h := asEq_pow_p_pow (p := 2) (HahnSeries.single (-1) (1 : ZMod 2) : K 2) 2
    rw [single_pow_p_pow] at h; simpa [y₁] using h
  ext u; constructor
  · intro hu
    have hu6 := hsub6 y₄ hy₄_o (char2_proper_S4_asEq 2) hu
    exact (hchar6 y₁ hy₁_o hy₁_as hcoeff_y1 u hu6).mpr ((hchar6 y₄ hy₄_o (char2_proper_S4_asEq 2) hcoeff_y4 u hu6).mp hu)
  · intro hu
    have hu6 := hsub6 y₁ hy₁_o hy₁_as hu
    exact (hchar6 y₄ hy₄_o (char2_proper_S4_asEq 2) hcoeff_y4 u hu6).mpr ((hchar6 y₁ hy₁_o hy₁_as hcoeff_y1 u hu6).mp hu)

/-- **Characteristic-2 All-`k ≥ 3` Sharp Break of Literal Stabilizer Equality (`Stab_RHeis1_char2_proper_S4_ne_ge3`):**
For EVERY `k ≥ 3`, `h_H(2, k) ∈ Stab 2 (RHeis1 2 (t^{-2^k}))` YET `h_H(2, k) ∉ Stab 2 (RHeis1 2 (char2ProperS4 k))`,
proving `Stab 2 (RHeis1 2 (char2ProperS4 k)) ≠ Stab 2 (RHeis1 2 (t^{-2^k}))`! -/
theorem Stab_RHeis1_char2_proper_S4_ne_ge3 {k : ℕ} (hk : 3 ≤ k) :
    let y_H : K 2 := HahnSeries.single (-((2 ^ k : ℕ) : ℤ)) 1
    let y_S4 : K 2 := char2ProperS4 k
    let h_H : K 2 := (frobSumPow 2 (HahnSeries.single (-1) 1) k)⁻¹
    h_H ∈ Stab 2 (RHeis1 2 y_H) ∧ h_H ∉ Stab 2 (RHeis1 2 y_S4) ∧
      Stab 2 (RHeis1 2 y_S4) ≠ Stab 2 (RHeis1 2 y_H) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  dsimp only
  set y₀ : K 2 := HahnSeries.single (-1) 1
  set y_H : K 2 := HahnSeries.single (-((2 ^ k : ℕ) : ℤ)) 1
  set y_S4 : K 2 := char2ProperS4 k
  set Q : K 2 := frobSumPow 2 y₀ k
  set h_H : K 2 := Q⁻¹
  have hh_in_H : h_H ∈ Stab 2 (RHeis1 2 y_H) := inv_frobSum_mem_Stab_RHeis1 k
  suffices hnot : h_H ∉ Stab 2 (RHeis1 2 y_S4) by
    exact ⟨hh_in_H, hnot, fun heq => hnot (heq.symm ▸ hh_in_H)⟩
  set d : ℕ := 2 ^ k
  set dm1 : ℕ := 2 ^ (k - 1)
  set dm2 : ℕ := 2 ^ (k - 2)
  have hd_eq : d = 2 * dm1 := by dsimp only [d, dm1]; rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hdm1_eq : dm1 = 2 * dm2 := by dsimp only [dm1, dm2]; rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hdm2_ge2 : 2 ≤ dm2 := by
    dsimp only [dm2]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hyS4_o : y_S4.orderTop = wt (-(d : ℤ)) := by
    dsimp only [y_S4, char2ProperS4]; rw [add_assoc]
    exact orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
      (wt_le_orderTop_add_same
        (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
        (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega))
  obtain ⟨hyS4_ne, hyS4_ord⟩ := order_eq_of_orderTop_eq_wt hyS4_o
  -- Witness `z₁` of order `-dm2` with `z₁ * y_S4 ∈ ℘(K 2)`:
  -- At `k = 3` (`d = 8`): `z₁ = t⁻² + t³ + t⁵` (`t³ * (t⁻⁸+t⁻⁴+t⁻²) = t⁻⁵ + t⁻¹ + t¹`, cancelling `-1` too!).
  -- At `k ≥ 4` (`d ≥ 16`): `z₁ = t^{-dm2} + t^{d-5} + t^{d-3} + t^{d-1}` (since `d - 5 - dm1 ≥ 3 > 0`!).
  set z₁ : K 2 :=
    if k = 3 then HahnSeries.single (-(dm2 : ℤ)) 1 + HahnSeries.single (((d - 5 : ℕ) : ℤ)) 1 +
      HahnSeries.single (((d - 3 : ℕ) : ℤ)) 1
    else HahnSeries.single (-(dm2 : ℤ)) 1 + HahnSeries.single (((d - 5 : ℕ) : ℤ)) 1 +
      HahnSeries.single (((d - 3 : ℕ) : ℤ)) 1 + HahnSeries.single (((d - 1 : ℕ) : ℤ)) 1
  have hz1_yS4_as : ASZero 2 (z₁ * y_S4) := by
    have hpow5 : (HahnSeries.single (-5) (1 : ZMod 2) : K 2) ^ (2 ^ (k - 2)) =
        HahnSeries.single (-((d + dm2 : ℕ) : ℤ)) 1 := by
      rw [single_pow_p_pow]; congr 1
      have h1 : dm2 * 5 = d + dm2 := by rw [hd_eq, hdm1_eq]; ring
      have h1z : ((dm2 : ℕ) : ℤ) * 5 = ((d + dm2 : ℕ) : ℤ) := by exact_mod_cast h1
      dsimp only [dm2] at h1z; rw [mul_neg, h1z]
    have hpow3 : (HahnSeries.single (-3) (1 : ZMod 2) : K 2) ^ (2 ^ (k - 2)) =
        HahnSeries.single (-((dm1 + dm2 : ℕ) : ℤ)) 1 := by
      rw [single_pow_p_pow]; congr 1
      have h2 : dm2 * 3 = dm1 + dm2 := by rw [hdm1_eq]; ring
      have h2z : ((dm2 : ℕ) : ℤ) * 3 = ((dm1 + dm2 : ℕ) : ℤ) := by exact_mod_cast h2
      dsimp only [dm2] at h2z; rw [mul_neg, h2z]
    have hpow1 : (HahnSeries.single (-1) (1 : ZMod 2) : K 2) ^ (2 ^ (k - 1)) =
        HahnSeries.single (-((dm2 + dm2 : ℕ) : ℤ)) 1 := by
      rw [single_pow_p_pow]; congr 1
      have h3 : dm1 * 1 = dm2 + dm2 := by rw [hdm1_eq]; ring
      have h3z : ((dm1 : ℕ) : ℤ) * 1 = ((dm2 + dm2 : ℕ) : ℤ) := by exact_mod_cast h3
      dsimp only [dm1] at h3z; rw [mul_neg, h3z]
    by_cases hk3 : k = 3
    · subst hk3
      have hexp : z₁ * y_S4 =
          (HahnSeries.single (-10) 1 - HahnSeries.single (-5) 1) +
          (HahnSeries.single (-6) 1 - HahnSeries.single (-3) 1) +
          (HahnSeries.single (-4) 1 - HahnSeries.single (-1) 1) +
          (HahnSeries.single 1 1 + HahnSeries.single 1 1 + HahnSeries.single 3 1) := by
        dsimp only [z₁, y_S4, char2ProperS4, d, dm1, dm2]
        simp only [↓reduceIte]; norm_num
        rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
          single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul,
          single_one_mul, single_one_mul, single_one_mul, single_one_mul]
        norm_num
        linear_combination (HahnSeries.single (-5) (1 : ZMod 2) + HahnSeries.single (-3) 1 +
          HahnSeries.single (-1) 1) * h2
      rw [hexp]
      have h1 : ASZero 2 (HahnSeries.single (-10) 1 - HahnSeries.single (-5) 1) := by
        have h := asZero_pow_p_pow_sub (p := 2) (HahnSeries.single (-5) (1 : ZMod 2)) 1
        rw [single_pow_p_pow] at h; simpa using h
      have h2' : ASZero 2 (HahnSeries.single (-6) 1 - HahnSeries.single (-3) 1) := by
        have h := asZero_pow_p_pow_sub (p := 2) (HahnSeries.single (-3) (1 : ZMod 2)) 1
        rw [single_pow_p_pow] at h; simpa using h
      have h3 : ASZero 2 (HahnSeries.single (-4) 1 - HahnSeries.single (-1) 1) := by
        have h := asZero_pow_p_pow_sub (p := 2) (HahnSeries.single (-1) (1 : ZMod 2)) 2
        rw [single_pow_p_pow] at h; simpa using h
      have hm1 : HahnSeries.single 1 (1 : ZMod 2) + HahnSeries.single 1 1 + HahnSeries.single 3 1 ∈ m_ideal 2 1 :=
        add_mem_m_ideal (add_mem_m_ideal (by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero])
          (by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero]))
          (by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
      exact asZero_add (asZero_add (asZero_add h1 h2') h3) (asZero_of_mem_m hm1)
    · have hk4 : 4 ≤ k := by omega
      have hdm1_ge8 : 8 ≤ dm1 := by
        dsimp only [dm1]; calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hdm2_ge4 : 4 ≤ dm2 := by omega
      have hexp : z₁ * y_S4 =
          (HahnSeries.single (-((d + dm2 : ℕ) : ℤ)) 1 - HahnSeries.single (-5) 1) +
          (HahnSeries.single (-((dm1 + dm2 : ℕ) : ℤ)) 1 - HahnSeries.single (-3) 1) +
          (HahnSeries.single (-((dm2 + dm2 : ℕ) : ℤ)) 1 - HahnSeries.single (-1) 1) +
          (HahnSeries.single (((d - 5 - dm1 : ℕ) : ℤ)) 1 + HahnSeries.single (((d - 5 - dm2 : ℕ) : ℤ)) 1 +
           HahnSeries.single (((d - 3 - dm1 : ℕ) : ℤ)) 1 + HahnSeries.single (((d - 3 - dm2 : ℕ) : ℤ)) 1 +
           HahnSeries.single (((d - 1 - dm1 : ℕ) : ℤ)) 1 + HahnSeries.single (((d - 1 - dm2 : ℕ) : ℤ)) 1) := by
        dsimp only [z₁, y_S4, char2ProperS4]; rw [ite_eq_right hk3]
        change (HahnSeries.single (-(dm2 : ℤ)) 1 + HahnSeries.single (((d - 5 : ℕ) : ℤ)) 1 +
          HahnSeries.single (((d - 3 : ℕ) : ℤ)) 1 + HahnSeries.single (((d - 1 : ℕ) : ℤ)) 1) *
          (HahnSeries.single (-(d : ℤ)) 1 + HahnSeries.single (-(dm1 : ℤ)) 1 + HahnSeries.single (-(dm2 : ℤ)) 1) = _
        rw [add_mul, add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
          single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul,
          single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul, single_one_mul]
        have e1 : -(dm2 : ℤ) + -(d : ℤ) = -((d + dm2 : ℕ) : ℤ) := by push_cast; ring
        have e2 : -(dm2 : ℤ) + -(dm1 : ℤ) = -((dm1 + dm2 : ℕ) : ℤ) := by push_cast; ring
        have e3 : -(dm2 : ℤ) + -(dm2 : ℤ) = -((dm2 + dm2 : ℕ) : ℤ) := by push_cast; ring
        have e4 : ((d - 5 : ℕ) : ℤ) + -(d : ℤ) = -5 := by omega
        have e5 : ((d - 5 : ℕ) : ℤ) + -(dm1 : ℤ) = ((d - 5 - dm1 : ℕ) : ℤ) := by omega
        have e6 : ((d - 5 : ℕ) : ℤ) + -(dm2 : ℤ) = ((d - 5 - dm2 : ℕ) : ℤ) := by omega
        have e7 : ((d - 3 : ℕ) : ℤ) + -(d : ℤ) = -3 := by omega
        have e8 : ((d - 3 : ℕ) : ℤ) + -(dm1 : ℤ) = ((d - 3 - dm1 : ℕ) : ℤ) := by omega
        have e9 : ((d - 3 : ℕ) : ℤ) + -(dm2 : ℤ) = ((d - 3 - dm2 : ℕ) : ℤ) := by omega
        have e10 : ((d - 1 : ℕ) : ℤ) + -(d : ℤ) = -1 := by omega
        have e11 : ((d - 1 : ℕ) : ℤ) + -(dm1 : ℤ) = ((d - 1 - dm1 : ℕ) : ℤ) := by omega
        have e12 : ((d - 1 : ℕ) : ℤ) + -(dm2 : ℤ) = ((d - 1 - dm2 : ℕ) : ℤ) := by omega
        rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
        linear_combination (HahnSeries.single (-5) (1 : ZMod 2) + HahnSeries.single (-3) 1 +
          HahnSeries.single (-1) 1) * h2
      rw [hexp]
      have h1 : ASZero 2 (HahnSeries.single (-((d + dm2 : ℕ) : ℤ)) 1 - HahnSeries.single (-5) 1) := by
        rw [← hpow5]; exact asZero_pow_p_pow_sub _ (k - 2)
      have h2' : ASZero 2 (HahnSeries.single (-((dm1 + dm2 : ℕ) : ℤ)) 1 - HahnSeries.single (-3) 1) := by
        rw [← hpow3]; exact asZero_pow_p_pow_sub _ (k - 2)
      have h3 : ASZero 2 (HahnSeries.single (-((dm2 + dm2 : ℕ) : ℤ)) 1 - HahnSeries.single (-1) 1) := by
        rw [← hpow1]; exact asZero_pow_p_pow_sub _ (k - 1)
      have hm1 : HahnSeries.single (((d - 5 - dm1 : ℕ) : ℤ)) (1 : ZMod 2) +
          HahnSeries.single (((d - 5 - dm2 : ℕ) : ℤ)) 1 + HahnSeries.single (((d - 3 - dm1 : ℕ) : ℤ)) 1 +
          HahnSeries.single (((d - 3 - dm2 : ℕ) : ℤ)) 1 + HahnSeries.single (((d - 1 - dm1 : ℕ) : ℤ)) 1 +
          HahnSeries.single (((d - 1 - dm2 : ℕ) : ℤ)) 1 ∈ m_ideal 2 1 := by
        refine add_mem_m_ideal (add_mem_m_ideal (add_mem_m_ideal (add_mem_m_ideal (add_mem_m_ideal ?_ ?_) ?_) ?_) ?_) ?_ <;>
          (change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
      exact asZero_add (asZero_add (asZero_add h1 h2') h3) (asZero_of_mem_m hm1)
  -- Leading term of `wp 2 z₁` is `single (-dm1) 1`, rest has order `≥ -dm1 + 1`!
  have hwpz1_decomp : ∃ R : K 2, wp 2 z₁ = HahnSeries.single (-(dm1 : ℤ)) 1 + R ∧
      wt (-(dm1 : ℤ) + 1) ≤ R.orderTop := by
    have hwp_dm2 : wp 2 (HahnSeries.single (-(dm2 : ℤ)) (1 : ZMod 2)) =
        HahnSeries.single (-(dm1 : ℤ)) 1 - HahnSeries.single (-(dm2 : ℤ)) 1 := by
      rw [wp_single_eq, show ((2 : ℕ) : ℤ) * -(dm2 : ℤ) = -(dm1 : ℤ) by omega]
    have hwp_pos_ge : ∀ m : ℕ, wt (-(dm1 : ℤ) + 1) ≤ (wp 2 (HahnSeries.single (m : ℤ) (1 : ZMod 2))).orderTop := fun m => by
      rw [wp_single_eq]
      exact wt_le_orderTop_sub_same (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
        (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    by_cases hk3 : k = 3
    · refine ⟨-HahnSeries.single (-(dm2 : ℤ)) 1 + wp 2 (HahnSeries.single (((d - 5 : ℕ) : ℤ)) 1) +
        wp 2 (HahnSeries.single (((d - 3 : ℕ) : ℤ)) 1), ?_, ?_⟩
      · dsimp only [z₁]; rw [ite_eq_left hk3, wp_add, wp_add, hwp_dm2]; ring
      · exact wt_le_orderTop_add_same (wt_le_orderTop_add_same
          (by rw [HahnSeries.orderTop_neg, orderTop_single_wt one_ne_zero, wt_le_wt]; omega) (hwp_pos_ge _)) (hwp_pos_ge _)
    · refine ⟨-HahnSeries.single (-(dm2 : ℤ)) 1 + wp 2 (HahnSeries.single (((d - 5 : ℕ) : ℤ)) 1) +
        wp 2 (HahnSeries.single (((d - 3 : ℕ) : ℤ)) 1) + wp 2 (HahnSeries.single (((d - 1 : ℕ) : ℤ)) 1), ?_, ?_⟩
      · dsimp only [z₁]; rw [ite_eq_right hk3, wp_add, wp_add, wp_add, hwp_dm2]; ring
      · exact wt_le_orderTop_add_same (wt_le_orderTop_add_same (wt_le_orderTop_add_same
          (by rw [HahnSeries.orderTop_neg, orderTop_single_wt one_ne_zero, wt_le_wt]; omega) (hwp_pos_ge _))
          (hwp_pos_ge _)) (hwp_pos_ge _)
  obtain ⟨R, hwpz1_eq, hR_ge⟩ := hwpz1_decomp
  have hwpz1_o : (wp 2 z₁).orderTop = wt (-(dm1 : ℤ)) := by
    rw [hwpz1_eq]; exact orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero) hR_ge
  set u₄ : K 2 := y_S4⁻¹ * wp 2 z₁
  have hu₄_in : u₄ ∈ RHeis1 2 y_S4 := by
    rw [RHeis1_eq_inv_mul_wp_ZHeis hyS4_ne]
    refine ⟨z₁, ⟨?_, hz1_yS4_as⟩, rfl⟩
    change wt 1 ≤ (y_S4⁻¹ * wp 2 z₁).orderTop
    have hyinv : wt (d : ℤ) ≤ y_S4⁻¹.orderTop := by rw [orderTop_inv_eq hyS4_ne, hyS4_ord, neg_neg]
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv hwpz1_o.ge)
  intro hstab
  have hhu₄_in : h_H * u₄ ∈ RHeis1 2 y_S4 := hstab.2 u₄ hu₄_in
  have hy₀_o : y₀.orderTop = wt (-1) := orderTop_single_wt one_ne_zero
  obtain ⟨hy₀_ne, hy₀_ord⟩ := order_eq_of_orderTop_eq_wt hy₀_o
  have hQ_o : Q.orderTop = wt (-(d : ℤ)) := by
    simpa [d] using orderTop_frobSumPow (p := 2) (d₀ := 1) le_rfl hy₀_ne hy₀_ord k
  obtain ⟨hQ_ne, hQ_ord⟩ := order_eq_of_orderTop_eq_wt hQ_o
  have hh_o : h_H.orderTop = wt (d : ℤ) := by dsimp only [h_H]; rw [orderTop_inv_eq hQ_ne, hQ_ord, neg_neg]
  have ha_eq : h_H * u₄ * y_S4 = h_H * wp 2 z₁ := by dsimp only [u₄]; field_simp [hyS4_ne]
  set a : K 2 := h_H * wp 2 z₁
  have ha_o : a.orderTop = wt (dm1 : ℤ) := by
    dsimp only [a]; rw [HahnSeries.orderTop_mul, hh_o, hwpz1_o, ← wt_add]; congr 1; omega
  have hdm1_ge1 : 1 ≤ dm1 := by omega
  have ha_m : a ∈ m_ideal 2 dm1 := by change wt (dm1 : ℤ) ≤ a.orderTop; rw [ha_o]
  obtain ⟨z₁', hz₁'_wp, hz₁'_m⟩ := exists_wp_root_of_mem_m hdm1_ge1 ha_m
  -- `z₁' * y_H ∈ ℘(K 2)`
  have hz1'_yH_as : ASZero 2 (z₁' * y_H) := by
    have hz_iter := wp_root_iter_sub hz₁'_wp (k + 1)
    have hyH_o : y_H.orderTop = wt (-(d : ℤ)) := orderTop_single_wt one_ne_zero
    have hyH_eq : y_H = y₀ ^ (2 ^ k) := by
      dsimp only [y_H, y₀]; rw [single_pow_p_pow]
      exact congrArg (fun e : ℤ => HahnSeries.single e (1 : ZMod 2)) (by ring)
    have htail_m1 : z₁' ^ (2 ^ (k + 1)) * y_H ∈ m_ideal 2 1 := by
      change wt 1 ≤ _
      have hpow := wt_le_orderTop_pow (2 ^ (k + 1)) (m_ideal_mono hdm1_ge1 hz₁'_m)
      have hmul := wt_le_orderTop_mul hpow hyH_o.ge
      refine (wt_le_wt.mpr ?_).trans hmul
      have hrew : ((2 ^ (k + 1) : ℕ) : ℤ) * 1 + -(d : ℤ) = (d : ℤ) := by dsimp only [d]; push_cast [pow_succ]; ring
      omega
    have hsum_as : ASZero 2 ((∑ r ∈ Finset.range (k + 1), a ^ (2 ^ r)) * y_H - a * Q) := by
      rw [Finset.sum_mul]
      have hQ_rew : Q = ∑ r ∈ Finset.range (k + 1), y₀ ^ (2 ^ (k - r)) := by
        dsimp only [Q, frobSumPow]
        refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro r hr; rw [Finset.mem_range] at hr; exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range] at hj; congr 2; omega
      rw [hQ_rew, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply asZero_finset_sum
      intro r hr; rw [Finset.mem_range] at hr
      have hterm : a ^ (2 ^ r) * y_H = (a * y₀ ^ (2 ^ (k - r))) ^ (2 ^ r) := by
        rw [mul_pow a (y₀ ^ (2 ^ (k - r))) (2 ^ r), ← pow_mul, ← pow_add, show (k - r) + r = k by omega, ← hyH_eq]
      rw [hterm]; exact asZero_pow_p_pow_sub _ r
    have haQ_wp : ASZero 2 (a * Q) := by
      have : a * Q = wp 2 z₁ := by dsimp only [a, h_H]; rw [mul_comm Q⁻¹, mul_assoc, inv_mul_cancel₀ hQ_ne, mul_one]
      rw [this]; exact ⟨z₁, rfl⟩
    have hrew : z₁' * y_H = z₁' ^ (2 ^ (k + 1)) * y_H - ((∑ r ∈ Finset.range (k + 1), a ^ (2 ^ r)) * y_H - a * Q) - a * Q := by
      conv_lhs => rw [hz_iter]
      ring
    rw [hrew]; exact asZero_sub (asZero_sub (asZero_of_mem_m htail_m1) hsum_as) haQ_wp
  -- `z₁' * t^{-dm2} ∈ 𝔪` and `z₁'^2 * t^{-dm1} ∈ 𝔪`!
  have hz1'_dm2_m1 : z₁' * HahnSeries.single (-(dm2 : ℤ)) 1 ∈ m_ideal 2 1 := by
    change wt 1 ≤ _
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hz₁'_m (orderTop_single_wt one_ne_zero).ge)
  have hz1'_sq_dm1_m1 : z₁' ^ 2 * HahnSeries.single (-(dm1 : ℤ)) 1 ∈ m_ideal 2 1 := by
    change wt 1 ≤ _
    have h2z := wt_le_orderTop_pow 2 hz₁'_m
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h2z (orderTop_single_wt one_ne_zero).ge)
  -- `a.coeff dm1 = 1`, so `-(a * t^{-dm1}) - (-1) ∈ 𝔪`!
  have ha_coeff : a.coeff (dm1 : ℤ) = 1 := by
    have hh_lead : h_H.coeff (d : ℤ) = 1 := coeff_inv_frobSumPow_H (p := 2) k
    set h_rem : K 2 := h_H - HahnSeries.single (d : ℤ) 1
    have hh_rem : wt ((d : ℤ) + 1) ≤ h_rem.orderTop := by
      by_contra hnot
      have hne : h_rem ≠ 0 := fun hz => hnot (by rw [hz, HahnSeries.orderTop_zero]; exact le_top)
      have hle : h_rem.order ≤ (d : ℤ) := by rw [orderTop_eq_wt_order hne, wt_le_wt] at hnot; omega
      have hge : (d : ℤ) ≤ h_rem.order := by
        have h1 : wt (d : ℤ) ≤ h_rem.orderTop := wt_le_orderTop_sub_same hh_o.ge (by rw [orderTop_single_wt one_ne_zero])
        rwa [orderTop_eq_wt_order hne, wt_le_wt] at h1
      have heq : h_rem.order = (d : ℤ) := by omega
      have h0 : h_rem.coeff h_rem.order = 0 := by
        rw [heq]; dsimp only [h_rem]; rw [HahnSeries.coeff_sub, hh_lead, HahnSeries.coeff_single]; simp
      exact coeff_order_ne_zero' hne h0
    have hexp : a = HahnSeries.single (d : ℤ) 1 * HahnSeries.single (-(dm1 : ℤ)) 1 +
        (HahnSeries.single (d : ℤ) 1 * R + h_rem * wp 2 z₁) := by
      dsimp only [a]
      have h1 : h_H = HahnSeries.single (d : ℤ) 1 + h_rem := by dsimp only [h_rem]; ring
      linear_combination wp 2 z₁ * h1 + HahnSeries.single (d : ℤ) 1 * hwpz1_eq
    have htail_hi : wt ((dm1 : ℤ) + 1) ≤ (HahnSeries.single (d : ℤ) 1 * R + h_rem * wp 2 z₁).orderTop := by
      refine wt_le_orderTop_add_same ?_ ?_
      · exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (orderTop_single_wt one_ne_zero).ge hR_ge)
      · exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hh_rem hwpz1_o.ge)
    rw [hexp, HahnSeries.coeff_add, coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr (by omega)) htail_hi),
      add_zero, single_one_mul, HahnSeries.coeff_single]
    rw [show (d : ℤ) + -(dm1 : ℤ) = (dm1 : ℤ) by omega]; simp
  have ha_t_m1 : -(a * HahnSeries.single (-(dm1 : ℤ)) 1) - (-1) ∈ m_ideal 2 1 := by
    rw [mem_m_ideal_iff_coeff_lt_zero]
    intro n hn
    have hO : a * HahnSeries.single (-(dm1 : ℤ)) 1 ∈ O_sub 2 := by
      change wt 0 ≤ _
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul ha_o.ge (orderTop_single_wt one_ne_zero).ge)
    have hn' : n < 0 ∨ n = 0 := by omega
    rcases hn' with hlt | rfl
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_neg, HahnSeries.coeff_neg,
        (mem_O_sub_iff_coeff_neg_zero _).mp hO n hlt]
      change -0 - -(HahnSeries.single (0 : ℤ) (1 : ZMod 2)).coeff n = 0
      rw [HahnSeries.coeff_single, ite_eq_right (ne_of_lt hlt)]; simp
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_neg, HahnSeries.coeff_neg,
        mul_comm, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg, ha_coeff]
      change -1 - -(HahnSeries.single (0 : ℤ) (1 : ZMod 2)).coeff 0 = 0
      rw [HahnSeries.coeff_single]; simp
  -- Contradict `Heis 2 a y_S4 0`!
  have hz1'_id : z₁' = z₁' ^ 2 - a := by have h := hz₁'_wp; dsimp [wp] at h; linear_combination -h
  have hheis : Heis 2 a y_S4 0 := by rw [← ha_eq]; exact hhu₄_in.2
  obtain ⟨c, hc⟩ := (heis_iff_exists_zmod hz₁'_wp).mp hheis
  have hfinal_as : ASZero 2 (HahnSeries.C c * HahnSeries.single (-1) 1 - 1) := by
    have hrew : HahnSeries.C c * HahnSeries.single (-1) 1 - 1 =
        ((z₁' + HahnSeries.C c) * y_S4 + 0) - z₁' * y_H - z₁' ^ 2 * HahnSeries.single (-(dm1 : ℤ)) 1
        - (-(a * HahnSeries.single (-(dm1 : ℤ)) 1) - (-1)) - z₁' * HahnSeries.single (-(dm2 : ℤ)) 1
        - HahnSeries.C c * (y_S4 - HahnSeries.single (-1) 1) := by
      have hy_split : y_S4 = y_H + HahnSeries.single (-(dm1 : ℤ)) 1 + HahnSeries.single (-(dm2 : ℤ)) 1 := rfl
      linear_combination -HahnSeries.single (-(dm1 : ℤ)) (1 : ZMod 2) * hz1'_id - z₁' * hy_split
    rw [hrew]
    exact asZero_sub (asZero_sub (asZero_sub (asZero_sub (asZero_sub hc hz1'_yH_as)
      (asZero_of_mem_m hz1'_sq_dm1_m1)) (asZero_of_mem_m ha_t_m1))
      (asZero_of_mem_m hz1'_dm2_m1)) (asZero_C_mul c (char2_proper_S4_asEq k))
  fin_cases c
  · change ASZero 2 (HahnSeries.C (0 : ZMod 2) * HahnSeries.single (-1) 1 - 1) at hfinal_as
    simp only [map_zero, zero_mul, zero_sub] at hfinal_as
    have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (by
      change wt 0 ≤ (-1 : K 2).orderTop; rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_one]; exact le_rfl) hfinal_as
    change -(HahnSeries.single (0 : ℤ) (1 : ZMod 2)).coeff 0 = 0 at h0
    rw [HahnSeries.coeff_single, ite_eq_left rfl, neg_eq_zero] at h0
    exact one_ne_zero h0
  · change ASZero 2 (HahnSeries.C (1 : ZMod 2) * HahnSeries.single (-1) 1 - 1) at hfinal_as
    rw [HahnSeries.C.map_one, one_mul] at hfinal_as
    have htot_o : (HahnSeries.single (-1) (1 : ZMod 2) - 1 : K 2).orderTop = wt (-1) :=
      orderTop_sub_eq_wt_of_lt (orderTop_single_wt one_ne_zero) (by rw [HahnSeries.orderTop_one]; exact le_rfl)
    obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt htot_o
    exact not_asZero_of_order_neg_not_dvd hne (by rw [ho]; omega) (by rw [ho]; decide) hfinal_as

end Target3A

/-! ## Section 2: Target 3B — 5-Equation Cross-Coupled Heisenberg Decoupling on `K^{p^{11}} \ 𝒪` -/

section Target3B

variable {p : ℕ} [Fact p.Prime]

/-- Valuation lower bound for `wp p x` when `v(x) ≥ -K` (`K ≥ 0`): `v(wp p x) ≥ -p * K`. -/
lemma wt_le_orderTop_wp_of_neg {x : K p} {K : ℤ} (hK : 0 ≤ K) (hx : wt (-K) ≤ x.orderTop) :
    wt (-((p : ℤ) * K)) ≤ (wp p x).orderTop := by
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  dsimp [wp]
  refine wt_le_orderTop_sub_same ?_ ((wt_le_wt.mpr (by nlinarith)).trans hx)
  exact (wt_le_wt.mpr (by ring_nf; rfl)).trans (wt_le_orderTop_pow p hx)

/-- Valuation lower bound for `wp p x` when `v(x) ≥ A ≥ 0`: `v(wp p x) ≥ A`. -/
lemma wt_le_orderTop_wp_of_nonneg {x : K p} {A : ℤ} (hA : 0 ≤ A) (hx : wt A ≤ x.orderTop) :
    wt A ≤ (wp p x).orderTop := by
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  dsimp [wp]
  refine wt_le_orderTop_sub_same ?_ hx
  exact (wt_le_wt.mpr (by nlinarith)).trans (wt_le_orderTop_pow p hx)

/-! Pure integer polynomial margin helpers for `N = 11`, `α = 1 + 1/p + 1/p²` (all `p ≥ 2`, `d₀ ≥ 1`). -/

private lemma pow_int_ge_one' {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : (1 : ℤ) ≤ (p : ℤ) ^ k :=
  one_le_pow₀ (by omega)

private lemma poly3B_p_le_p3_m_p2_m_p {p : ℕ} (hp : 2 ≤ p) :
    (p : ℤ) ≤ (p : ℤ) ^ 3 - (p : ℤ) ^ 2 - (p : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have h1 : (0 : ℤ) ≤ (p : ℤ) ^ 2 + (p : ℤ) := by positivity
  have heq : (p : ℤ) ^ 3 - (p : ℤ) ^ 2 - (p : ℤ) = ((p : ℤ) - 2) * ((p : ℤ) ^ 2 + (p : ℤ)) + (p : ℤ) := by ring
  rw [heq]; nlinarith

private lemma poly3B_eta1_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (((p ^ 5 : ℕ) : ℤ) - 2 * ((p ^ 3 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hfac : (0 : ℤ) ≤ (p : ℤ) ^ 3 + 2 * (p : ℤ) ^ 2 + 2 * (p : ℤ) + 3 := by positivity
  have hinner : (5 : ℤ) ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ 3 + 2 * (p : ℤ) ^ 2 + 2 * (p : ℤ) + 3) + 5 := by nlinarith
  have hprod : (10 : ℤ) ≤ (p : ℤ) * (((p : ℤ) - 2) * ((p : ℤ) ^ 3 + 2 * (p : ℤ) ^ 2 + 2 * (p : ℤ) + 3) + 5) := by nlinarith
  have heq : ((p ^ 5 : ℕ) : ℤ) - 2 * ((p ^ 3 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) - (p : ℤ) =
      (p : ℤ) * (((p : ℤ) - 2) * ((p : ℤ) ^ 3 + 2 * (p : ℤ) ^ 2 + 2 * (p : ℤ) + 3) + 5) := by push_cast; ring
  rw [heq]; nlinarith

private lemma poly3B_eq5_self_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ) - ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hp3 : (1 : ℤ) ≤ (p : ℤ) ^ 3 := pow_int_ge_one' hp 3
  have hfac : (0 : ℤ) ≤ (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + 2 * (p : ℤ) + 3 := by positivity
  have hinner : (5 : ℤ) ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 + 2 * (p : ℤ) + 3) + 5 := by nlinarith
  have hprod : (5 : ℤ) ≤ (p : ℤ) ^ 3 * (((p : ℤ) - 2) * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 + 2 * (p : ℤ) + 3) + 5) := by nlinarith
  have heq : ((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ) - ((p ^ 3 : ℕ) : ℤ) =
      (p : ℤ) ^ 3 * (((p : ℤ) - 2) * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 + 2 * (p : ℤ) + 3) + 5) := by push_cast; ring
  rw [heq]; nlinarith

private lemma poly3B_delta1_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (((p ^ 9 : ℕ) : ℤ) - ((p ^ 7 : ℕ) : ℤ) - 2 * ((p ^ 6 : ℕ) : ℤ) -
      ((p ^ 5 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hp4 : (1 : ℤ) ≤ (p : ℤ) ^ 4 := pow_int_ge_one' hp 4
  have hfac : (0 : ℤ) ≤ (p : ℤ) ^ 4 + 2 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 7 := by positivity
  have hinner : (13 : ℤ) ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ 4 + 2 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 7) + 13 := by nlinarith
  have hprod : (13 : ℤ) ≤ (p : ℤ) ^ 4 * (((p : ℤ) - 2) * ((p : ℤ) ^ 4 + 2 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 7) + 13) := by nlinarith
  have heq : ((p ^ 9 : ℕ) : ℤ) - ((p ^ 7 : ℕ) : ℤ) - 2 * ((p ^ 6 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ) =
      (p : ℤ) ^ 4 * (((p : ℤ) - 2) * ((p : ℤ) ^ 4 + 2 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 7) + 13) := by push_cast; ring
  rw [heq]; nlinarith

private lemma poly3B_delta3_u3_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (2 * ((p ^ 11 : ℕ) : ℤ) - ((p ^ 10 : ℕ) : ℤ) - 2 * ((p ^ 9 : ℕ) : ℤ) -
      4 * ((p ^ 8 : ℕ) : ℤ) - 2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hp6 : (1 : ℤ) ≤ (p : ℤ) ^ 6 := pow_int_ge_one' hp 6
  have hfac : (0 : ℤ) ≤ 2 * (p : ℤ) ^ 4 + 3 * (p : ℤ) ^ 3 + 4 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 6 := by positivity
  have hinner : (11 : ℤ) ≤ ((p : ℤ) - 2) * (2 * (p : ℤ) ^ 4 + 3 * (p : ℤ) ^ 3 + 4 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 6) + 11 := by nlinarith
  have hprod : (11 : ℤ) ≤ (p : ℤ) ^ 6 * (((p : ℤ) - 2) * (2 * (p : ℤ) ^ 4 + 3 * (p : ℤ) ^ 3 + 4 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 6) + 11) := by nlinarith
  have heq : 2 * ((p ^ 11 : ℕ) : ℤ) - ((p ^ 10 : ℕ) : ℤ) - 2 * ((p ^ 9 : ℕ) : ℤ) -
      4 * ((p ^ 8 : ℕ) : ℤ) - 2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ) =
      (p : ℤ) ^ 6 * (((p : ℤ) - 2) * (2 * (p : ℤ) ^ 4 + 3 * (p : ℤ) ^ 3 + 4 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 6) + 11) := by push_cast; ring
  rw [heq]; nlinarith

private lemma poly3B_delta3_y_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) - ((p ^ 9 : ℕ) : ℤ) - 3 * ((p ^ 8 : ℕ) : ℤ) -
      2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hp6 : (1 : ℤ) ≤ (p : ℤ) ^ 6 := pow_int_ge_one' hp 6
  have hfac : (0 : ℤ) ≤ (p : ℤ) ^ 4 + 3 * (p : ℤ) ^ 3 + 5 * (p : ℤ) ^ 2 + 7 * (p : ℤ) + 12 := by positivity
  have hinner : (23 : ℤ) ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ 4 + 3 * (p : ℤ) ^ 3 + 5 * (p : ℤ) ^ 2 + 7 * (p : ℤ) + 12) + 23 := by nlinarith
  have hprod : (23 : ℤ) ≤ (p : ℤ) ^ 6 * (((p : ℤ) - 2) * ((p : ℤ) ^ 4 + 3 * (p : ℤ) ^ 3 + 5 * (p : ℤ) ^ 2 + 7 * (p : ℤ) + 12) + 23) := by nlinarith
  have heq : ((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) - ((p ^ 9 : ℕ) : ℤ) - 3 * ((p ^ 8 : ℕ) : ℤ) - 2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ) =
      (p : ℤ) ^ 6 * (((p : ℤ) - 2) * ((p : ℤ) ^ 4 + 3 * (p : ℤ) ^ 3 + 5 * (p : ℤ) ^ 2 + 7 * (p : ℤ) + 12) + 23) := by push_cast; ring
  rw [heq]; nlinarith

private lemma poly3B_eq2_shift_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) - ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hp7 : (1 : ℤ) ≤ (p : ℤ) ^ 7 := pow_int_ge_one' hp 7
  have hinner : (11 : ℤ) ≤ (p : ℤ) ^ 3 + (p : ℤ) ^ 2 - 1 := by
    have h2 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
    have h3 : (8 : ℤ) ≤ (p : ℤ) ^ 3 := by nlinarith
    nlinarith
  have hprod : (11 : ℤ) ≤ (p : ℤ) ^ 7 * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 - 1) := by nlinarith
  have heq : ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) - ((p ^ 7 : ℕ) : ℤ) =
      (p : ℤ) ^ 7 * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 - 1) := by push_cast; ring
  rw [heq]; nlinarith

set_option maxHeartbeats 800000 in
/-- **Flagship 5-Equation Cross-Coupled Heisenberg Decoupling on `K^{p^{11}} \ 𝒪` (`heis_twoscale_5eq_Kp11`):**
Seals Caveat (i) of Theorem 4.2 unconditionally for **ALL primes `p ≥ 2`**, **ALL `y = y₀ ^ (p ^ 11) ∈ K^{p^{11}} \ 𝒪`**
(`y₀.order = -d₀`, `d₀ ≥ 1`), and **ALL quadruples of arbitrary targets `c₁, c₂, c₃, c₅ : K p`** of pole
depth `≤ B < p * d₀`:
using the universal scale `α = 1 + 1/p + 1/p² ∈ (1 + 1/p, (p + 1)/(p - 1))` and a 4-stage
`p²`-Frobenius-lifted perturbation `w = w₀ + η₁ + η₅ + η₁' + η₃`, a **SINGLE** witness `w ≠ 0`
simultaneously solves **ALL FIVE** coupled non-abelian Heisenberg equations:
1. `Heis p (w * y) y c₁` (linear),
2. `Heis p (w⁻¹ * y) y c₂` (reciprocal),
3. `Heis p (w * y) (w * y) c₃` (linear self-coupled),
4. `Heis p (w⁻¹ * y) (w⁻¹ * y) 0` (reciprocal self-coupled),
5. `Heis p (w * y) (w⁻¹ * y) c₅` (cross-coupled `(w y, w⁻¹ y)`!)! -/
theorem heis_twoscale_5eq_Kp11 {y₀ : K p} {d₀ B : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0)
    (hord₀ : y₀.order = -(d₀ : ℤ))
    {c₁ c₂ c₃ c₅ : K p} (hB : B < p * d₀)
    (hc₁ : wt (-(B : ℤ)) ≤ c₁.orderTop) (hc₂ : wt (-(B : ℤ)) ≤ c₂.orderTop)
    (hc₃ : wt (-(B : ℤ)) ≤ c₃.orderTop) (hc₅ : wt (-(B : ℤ)) ≤ c₅.orderTop) :
    let y : K p := y₀ ^ (p ^ 11)
    ∃ w : K p, w ≠ 0 ∧
      Heis p (w * y) y c₁ ∧
      Heis p (w⁻¹ * y) y c₂ ∧
      Heis p (w * y) (w * y) c₃ ∧
      Heis p (w⁻¹ * y) (w⁻¹ * y) 0 ∧
      Heis p (w * y) (w⁻¹ * y) c₅ := by
  dsimp only
  have hp : 0 < p := prime_pos (p := p)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀
  have hBz : (B : ℤ) < (p : ℤ) * (d₀ : ℤ) := by exact_mod_cast hB
  -- Frobenius ladder `r = 3, q = 5, L5 = 7, L1 = 9, N = 11` (uniform `p²` lift per stage)
  set y_r : K p := y₀ ^ (p ^ 3)
  set y_q : K p := y₀ ^ (p ^ 5)
  set y_L5 : K p := y₀ ^ (p ^ 7)
  set y_L1 : K p := y₀ ^ (p ^ 9)
  set y : K p := y₀ ^ (p ^ 11)
  have hy_r_ne : y_r ≠ 0 := pow_ne_zero _ hy₀
  have hy_q_ne : y_q ≠ 0 := pow_ne_zero _ hy₀
  have hy_L5_ne : y_L5 ≠ 0 := pow_ne_zero _ hy₀
  have hy_L1_ne : y_L1 ≠ 0 := pow_ne_zero _ hy₀
  have hy_ne : y ≠ 0 := pow_ne_zero _ hy₀
  have hy_q_from_r : y_q = y_r ^ (p ^ 2) := by dsimp only [y_q, y_r]; rw [← pow_mul, ← pow_add]
  have hy_L5_from_q : y_L5 = y_q ^ (p ^ 2) := by dsimp only [y_L5, y_q]; rw [← pow_mul, ← pow_add]
  have hy_L1_from_L5 : y_L1 = y_L5 ^ (p ^ 2) := by dsimp only [y_L1, y_L5]; rw [← pow_mul, ← pow_add]
  have hy_from_L1 : y = y_L1 ^ (p ^ 2) := by dsimp only [y, y_L1]; rw [← pow_mul, ← pow_add]
  have hy_from_r : y = y_r ^ (p ^ 8) := by dsimp only [y, y_r]; rw [← pow_mul, ← pow_add]
  have hy_r_o : y_r.orderTop = wt (-(((p ^ 3 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_r]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hy_q_o : y_q.orderTop = wt (-(((p ^ 5 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_q]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hy_L5_o : y_L5.orderTop = wt (-(((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_L5]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hy_L1_o : y_L1.orderTop = wt (-(((p ^ 9 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_L1]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hy_o : y.orderTop = wt (-(((p ^ 11 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hyL5_inv_o : y_L5⁻¹.orderTop = wt (((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ)) := by
    rw [orderTop_inv_eq hy_L5_ne, (order_eq_of_orderTop_eq_wt hy_L5_o).2, neg_neg]
  have hyL1_inv_o : y_L1⁻¹.orderTop = wt (((p ^ 9 : ℕ) : ℤ) * (d₀ : ℤ)) := by
    rw [orderTop_inv_eq hy_L1_ne, (order_eq_of_orderTop_eq_wt hy_L1_o).2, neg_neg]
  have hy_inv_o : y⁻¹.orderTop = wt (((p ^ 11 : ℕ) : ℤ) * (d₀ : ℤ)) := by
    rw [orderTop_inv_eq hy_ne, (order_eq_of_orderTop_eq_wt hy_o).2, neg_neg]
  -- **Base (`r = 3`): scale `α = 1 + 1/p + 1/p²` via `M_r = (p² - p - 1) * d₀`**
  set M_r : ℕ := (p ^ 2 - p - 1) * d₀
  have hp2_ge_p : p ≤ p ^ 2 := by nlinarith
  have hp2_sub1 : 1 ≤ p ^ 2 - p := by
    have : p + 1 ≤ p ^ 2 := by nlinarith
    omega
  have hMr_cast : (M_r : ℤ) = (((p ^ 2 : ℕ) : ℤ) - (p : ℤ) - 1) * (d₀ : ℤ) := by
    dsimp only [M_r]; zify [hp2_sub1, hp2_ge_p]
  have hMr_ge1 : (1 : ℤ) ≤ (M_r : ℤ) := by
    rw [hMr_cast]
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 - (p : ℤ) - 1 := by nlinarith
    push_cast; nlinarith
  set S_r : K p := wp p (HahnSeries.single (-(M_r : ℤ)) 1) + c₂
  have hwp_Mr_o : (wp p (HahnSeries.single (-(M_r : ℤ)) (1 : ZMod p))).orderTop =
      wt (-((((p ^ 3 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))) := by
    rw [wp_single_eq]
    have h1 : (p : ℤ) * -(M_r : ℤ) = -((((p ^ 3 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ)) := by
      rw [hMr_cast]; push_cast [pow_succ, sq]; ring
    rw [h1]
    apply orderTop_sub_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
    rw [orderTop_single_wt one_ne_zero, wt_le_wt, hMr_cast]
    have hgap : (1 : ℤ) ≤ ((p : ℤ) - 1) * (M_r : ℤ) := by nlinarith
    rw [hMr_cast] at hgap; push_cast [pow_succ, sq] at hgap ⊢; linarith
  have hSr_o : S_r.orderTop = wt (-((((p ^ 3 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))) := by
    apply orderTop_add_eq_wt_of_lt hwp_Mr_o
    refine (wt_le_wt.mpr ?_).trans hc₂
    have h1 := poly3B_p_le_p3_m_p2_m_p hp2
    have h2 : (p : ℤ) * (d₀ : ℤ) ≤ ((p : ℤ) ^ 3 - (p : ℤ) ^ 2 - (p : ℤ)) * (d₀ : ℤ) := by nlinarith
    push_cast; linarith
  have hSr_ne : S_r ≠ 0 := (order_eq_of_orderTop_eq_wt hSr_o).1
  set w₀_r : K p := y_r ^ 2 * S_r⁻¹
  set w₀_q : K p := w₀_r ^ (p ^ 2)
  set w₀ : K p := w₀_r ^ (p ^ 8)
  have hw₀r_ne : w₀_r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy_r_ne) (inv_ne_zero hSr_ne)
  have hw₀r_o : w₀_r.orderTop = wt (-((((p ^ 3 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ) + (p : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀_r]
    rw [HahnSeries.orderTop_mul, orderTop_pow_of_ne_zero hy_r_ne 2, (order_eq_of_orderTop_eq_wt hy_r_o).2,
      orderTop_inv_eq hSr_ne, (order_eq_of_orderTop_eq_wt hSr_o).2, ← wt_add]
    congr 1; ring
  have hw₀q_o : w₀_q.orderTop = wt (-((((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀_q]; rw [orderTop_pow_of_ne_zero hw₀r_ne _, (order_eq_of_orderTop_eq_wt hw₀r_o).2]
    congr 1; push_cast; ring
  have hw₀_o : w₀.orderTop = wt (-((((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀]; rw [orderTop_pow_of_ne_zero hw₀r_ne _, (order_eq_of_orderTop_eq_wt hw₀r_o).2]
    congr 1; push_cast; ring
  set A_r : K p := w₀_r * y_r
  have hAr_ne : A_r ≠ 0 := mul_ne_zero hw₀r_ne hy_r_ne
  have hAr_o : A_r.orderTop = wt (-((2 * ((p ^ 3 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ) + (p : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [A_r]; rw [HahnSeries.orderTop_mul, hw₀r_o, hy_r_o, ← wt_add]; congr 1; ring
  -- **Stage 1 (`q = 5`): Telescope `w₁_q * y_q = wp p u₁_q`**
  set η₁_q : K p := -(y_q⁻¹ * A_r)
  have hη₁q_o : η₁_q.orderTop =
      wt ((((p ^ 5 : ℕ) : ℤ) - 2 * ((p ^ 3 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ)) := by
    dsimp only [η₁_q]
    rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, orderTop_inv_eq hy_q_ne,
      (order_eq_of_orderTop_eq_wt hy_q_o).2, hAr_o, ← wt_add]
    congr 1; ring
  have hη₁q_m1 : η₁_q ∈ m_ideal p 1 := (wt_le_wt.mpr (poly3B_eta1_pos hp2 hd₀)).trans hη₁q_o.ge
  set w₁_q : K p := w₀_q + η₁_q
  have hw₁q_o : w₁_q.orderTop = wt (-((((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₁_q]; apply orderTop_add_eq_wt_of_lt hw₀q_o
    refine (wt_le_wt.mpr ?_).trans hη₁q_m1
    have hnn : (0 : ℤ) ≤ (((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ) := by positivity
    simp only [Nat.cast_one]; linarith
  have hw₁q_ne : w₁_q ≠ 0 := (order_eq_of_orderTop_eq_wt hw₁q_o).1
  set u₁_q : K p := A_r ^ p + A_r
  have hu₁q_wp : wp p u₁_q = w₁_q * y_q := by
    dsimp only [u₁_q, w₁_q, w₀_q, η₁_q]
    rw [wp_telescoping_two, add_mul, neg_mul, mul_comm y_q⁻¹, mul_assoc, inv_mul_cancel₀ hy_q_ne,
      mul_one, hy_q_from_r, ← mul_pow]
    dsimp only [A_r]; rw [sub_eq_add_neg]
  have hu₁q_o : u₁_q.orderTop = wt (-((2 * ((p ^ 4 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₁_q]
    have h1 : (A_r ^ p).orderTop = wt (-((2 * ((p ^ 4 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
      rw [orderTop_pow_of_ne_zero hAr_ne p, (order_eq_of_orderTop_eq_wt hAr_o).2]; congr 1; push_cast; ring
    apply orderTop_add_eq_wt_of_lt h1
    rw [hAr_o, wt_le_wt]
    have hpos : (1 : ℤ) ≤ ((p : ℤ) - 1) * (2 * (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ)) * (d₀ : ℤ) := by
      have h1' : (1 : ℤ) ≤ 2 * (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ) := by
        have : (1 : ℤ) ≤ (p : ℤ) ^ 3 := pow_int_ge_one' hp2 3
        have : (0 : ℤ) ≤ (p : ℤ) ^ 2 := by positivity
        nlinarith
      have h2' : (1 : ℤ) ≤ ((p : ℤ) - 1) * (2 * (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ)) := by nlinarith
      nlinarith
    push_cast; linarith
  have hu₁q_ne : u₁_q ≠ 0 := (order_eq_of_orderTop_eq_wt hu₁q_o).1
  -- **Stage 2 (`L5 = 7`): Clear cross-coupled Eq 5 `Heis p (w y) (w⁻¹ y) c₅`**
  set w₁_L5 : K p := w₁_q ^ (p ^ 2)
  set u₁_L5 : K p := u₁_q ^ (p ^ 2)
  have hw₁L5_ne : w₁_L5 ≠ 0 := pow_ne_zero _ hw₁q_ne
  have hw₁L5_o : w₁_L5.orderTop = wt (-((((p ^ 7 : ℕ) : ℤ) + ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₁_L5]; rw [orderTop_pow_of_ne_zero hw₁q_ne _, (order_eq_of_orderTop_eq_wt hw₁q_o).2]
    congr 1; push_cast; ring
  have hu₁L5_o : u₁_L5.orderTop = wt (-((2 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₁_L5]; rw [orderTop_pow_of_ne_zero hu₁q_ne _, (order_eq_of_orderTop_eq_wt hu₁q_o).2]
    congr 1; push_cast; ring
  have hu₁L5_wp : wp p u₁_L5 = w₁_L5 * y_L5 := by
    dsimp only [u₁_L5, w₁_L5]; rw [wp_frob_pow, hu₁q_wp, hy_L5_from_q, mul_pow]
  set R₅_q : K p := u₁_q * (w₁_q⁻¹ * y_q)
  have hR₅q_o : R₅_q.orderTop = wt (-((((p ^ 4 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [R₅_q]
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hu₁q_o, orderTop_inv_eq hw₁q_ne,
      (order_eq_of_orderTop_eq_wt hw₁q_o).2, hy_q_o, ← wt_add, ← wt_add]
    congr 1; ring
  have hc₅_ge_R₅ : wt (-((((p ^ 4 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤ c₅.orderTop := by
    refine (wt_le_wt.mpr ?_).trans hc₅
    have h1 : (p : ℤ) ≤ (p : ℤ) ^ 4 + (p : ℤ) ^ 2 := by
      have : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      have : (0 : ℤ) ≤ (p : ℤ) ^ 4 := by positivity
      nlinarith
    have h2 : (p : ℤ) * (d₀ : ℤ) ≤ ((p : ℤ) ^ 4 + (p : ℤ) ^ 2) * (d₀ : ℤ) := by nlinarith
    push_cast; linarith
  set δ₅ : K p := -(w₁_L5 * y_L5⁻¹ * (R₅_q + c₅))
  have hδ₅_ge : wt (-((((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤
      δ₅.orderTop := by
    dsimp only [δ₅]; rw [HahnSeries.orderTop_neg]
    have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul hw₁L5_o.ge hyL5_inv_o.ge)
      (wt_le_orderTop_add_same hR₅q_o.ge hc₅_ge_R₅)
    exact (wt_le_wt.mpr (le_of_eq (by ring))).trans hmul
  have hwpδ₅_ge : wt (-((((p ^ 7 : ℕ) : ℤ) + ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤
      (wp p δ₅).orderTop := by
    have hK_nn : (0 : ℤ) ≤ (((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ) := by
      positivity
    have hwp := wt_le_orderTop_wp_of_neg hK_nn hδ₅_ge
    exact (wt_le_wt.mpr (le_of_eq (by push_cast; ring))).trans hwp
  set η₅_L5 : K p := y_L5⁻¹ * wp p δ₅
  have hη₅L5_ge : wt (-((((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤ η₅_L5.orderTop := by
    dsimp only [η₅_L5]
    exact (wt_le_wt.mpr (le_of_eq (by ring))).trans (wt_le_orderTop_mul hyL5_inv_o.ge hwpδ₅_ge)
  set w₂_L5 : K p := w₁_L5 + η₅_L5
  set u₂_L5 : K p := u₁_L5 + δ₅
  have hlt_w₁_η₅ : -((((p ^ 7 : ℕ) : ℤ) + ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ)) <
      -((((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ)) := by
    have hp3 : (1 : ℤ) ≤ (p : ℤ) ^ 3 := pow_int_ge_one' hp2 3
    have hp4 : (16 : ℤ) ≤ (p : ℤ) ^ 4 := by
      have h2 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith only [hpz]
      have h3 : (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * (p : ℤ) ^ 2 := by ring
      nlinarith only [h2, h3]
    have h1 : (1 : ℤ) ≤ ((p : ℤ) ^ 7 - (p : ℤ) ^ 3) * (d₀ : ℤ) := by
      have hfac : (p : ℤ) ^ 7 - (p : ℤ) ^ 3 = (p : ℤ) ^ 3 * ((p : ℤ) ^ 4 - 1) := by ring
      have h2 : (15 : ℤ) ≤ (p : ℤ) ^ 3 * ((p : ℤ) ^ 4 - 1) := by nlinarith only [hp3, hp4]
      rw [hfac]; nlinarith only [h2, hdz]
    push_cast; linarith only [h1]
  obtain ⟨hw₂L5_ne, hw₂L5_o, hw₂L5_inv_diff⟩ := orderTop_inv_sub_inv hw₁L5_o hη₅L5_ge hlt_w₁_η₅
  change w₂_L5 ≠ 0 at hw₂L5_ne
  change w₂_L5.orderTop = _ at hw₂L5_o
  change _ ≤ (w₂_L5⁻¹ - w₁_L5⁻¹).orderTop at hw₂L5_inv_diff
  have hu₂L5_o : u₂_L5.orderTop = wt (-((2 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₂_L5]; apply orderTop_add_eq_wt_of_lt hu₁L5_o
    refine (wt_le_wt.mpr ?_).trans hδ₅_ge
    have hp2' : (1 : ℤ) ≤ (p : ℤ) ^ 2 := pow_int_ge_one' hp2 2
    have hp4 : (16 : ℤ) ≤ (p : ℤ) ^ 4 := by
      have h2 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith only [hpz]
      have h3 : (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * (p : ℤ) ^ 2 := by ring
      nlinarith only [h2, h3]
    have h1 : (1 : ℤ) ≤ ((p : ℤ) ^ 6 - (p : ℤ) ^ 2) * (d₀ : ℤ) := by
      have hfac : (p : ℤ) ^ 6 - (p : ℤ) ^ 2 = (p : ℤ) ^ 2 * ((p : ℤ) ^ 4 - 1) := by ring
      have h2 : (15 : ℤ) ≤ (p : ℤ) ^ 2 * ((p : ℤ) ^ 4 - 1) := by nlinarith only [hp2', hp4]
      rw [hfac]; nlinarith only [h2, hdz]
    push_cast; linarith only [h1]
  have hu₂L5_ne : u₂_L5 ≠ 0 := (order_eq_of_orderTop_eq_wt hu₂L5_o).1
  have hu₂L5_wp : wp p u₂_L5 = w₂_L5 * y_L5 := by
    dsimp only [u₂_L5, w₂_L5, η₅_L5]
    rw [wp_add, hu₁L5_wp, add_mul, mul_comm y_L5⁻¹, mul_assoc, inv_mul_cancel₀ hy_L5_ne, mul_one]
  -- Eq 5 ALREADY holds at level `L5`!
  have heq5_L5 : ASZero p (u₂_L5 * (w₂_L5⁻¹ * y_L5) + c₅) := by
    have hself_m1 : u₂_L5 * ((w₂_L5⁻¹ - w₁_L5⁻¹) * y_L5) ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hmul := wt_le_orderTop_mul hu₂L5_o.ge (wt_le_orderTop_mul hw₂L5_inv_diff hy_L5_o.ge)
      have hpos := poly3B_eq5_self_pos hp2 hd₀
      exact (wt_le_wt.mpr (by linarith only [hpos])).trans hmul
    have hbase : u₂_L5 * (w₁_L5⁻¹ * y_L5) + c₅ = R₅_q ^ (p ^ 2) - R₅_q := by
      dsimp only [u₂_L5, u₁_L5, w₁_L5, δ₅, R₅_q]
      have h1 : u₁_q ^ (p ^ 2) * ((w₁_q ^ (p ^ 2))⁻¹ * y_L5) = (u₁_q * (w₁_q⁻¹ * y_q)) ^ (p ^ 2) := by
        rw [hy_L5_from_q, ← inv_pow, ← mul_pow, ← mul_pow]
      have h2 : -(w₁_q ^ (p ^ 2) * y_L5⁻¹ * (u₁_q * (w₁_q⁻¹ * y_q) + c₅)) * ((w₁_q ^ (p ^ 2))⁻¹ * y_L5) =
          -(u₁_q * (w₁_q⁻¹ * y_q) + c₅) := by
        have hw1p : w₁_q ^ (p ^ 2) ≠ 0 := pow_ne_zero _ hw₁q_ne
        field_simp [hw1p, hy_L5_ne]
      rw [add_mul, h1, h2]; ring
    have hrew : u₂_L5 * (w₂_L5⁻¹ * y_L5) + c₅ =
        (R₅_q ^ (p ^ 2) - R₅_q) + u₂_L5 * ((w₂_L5⁻¹ - w₁_L5⁻¹) * y_L5) := by
      rw [← hbase]; ring
    rw [hrew]; exact asZero_add (asZero_pow_p_pow_sub R₅_q 2) (asZero_of_mem_m hself_m1)
  -- **Stage 3 (`L1 = 9`): Clear linear Eq 1 `Heis p (w y) y c₁` while preserving Eq 5**
  set w₂_L1 : K p := w₂_L5 ^ (p ^ 2)
  set u₂_L1 : K p := u₂_L5 ^ (p ^ 2)
  have hw₂L1_ne : w₂_L1 ≠ 0 := pow_ne_zero _ hw₂L5_ne
  have hw₂L1_o : w₂_L1.orderTop = wt (-((((p ^ 9 : ℕ) : ℤ) + ((p ^ 8 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₂_L1]; rw [orderTop_pow_of_ne_zero hw₂L5_ne _, (order_eq_of_orderTop_eq_wt hw₂L5_o).2]
    congr 1; push_cast; ring
  have hu₂L1_o : u₂_L1.orderTop = wt (-((2 * ((p ^ 8 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ) + ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₂_L1]; rw [orderTop_pow_of_ne_zero hu₂L5_ne _, (order_eq_of_orderTop_eq_wt hu₂L5_o).2]
    congr 1; push_cast; ring
  have hu₂L1_wp : wp p u₂_L1 = w₂_L1 * y_L1 := by
    dsimp only [u₂_L1, w₂_L1]; rw [wp_frob_pow, hu₂L5_wp, hy_L1_from_L5, mul_pow]
  set R₁_L5 : K p := u₂_L5 * y_L5
  have hR₁L5_o : R₁_L5.orderTop =
      wt (-((((p ^ 7 : ℕ) : ℤ) + 2 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [R₁_L5]; rw [HahnSeries.orderTop_mul, hu₂L5_o, hy_L5_o, ← wt_add]; congr 1; ring
  have hc₁_ge_R₁ : wt (-((((p ^ 7 : ℕ) : ℤ) + 2 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤
      c₁.orderTop := by
    refine (wt_le_wt.mpr ?_).trans hc₁
    have h1 : (p : ℤ) ≤ (p : ℤ) ^ 7 + 2 * (p : ℤ) ^ 6 + (p : ℤ) ^ 5 + (p : ℤ) ^ 4 := by
      have hp4 : (p : ℤ) ≤ (p : ℤ) ^ 4 := by
        have h2 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith only [hpz]
        have h3 : (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * (p : ℤ) ^ 2 := by ring
        nlinarith only [h2, h3, hpz]
      have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 7 + 2 * (p : ℤ) ^ 6 + (p : ℤ) ^ 5 := by positivity
      linarith only [hp4, hnn]
    have h2 : (p : ℤ) * (d₀ : ℤ) ≤ ((p : ℤ) ^ 7 + 2 * (p : ℤ) ^ 6 + (p : ℤ) ^ 5 + (p : ℤ) ^ 4) * (d₀ : ℤ) := by
      nlinarith only [h1, hdz]
    push_cast; linarith only [h2, hBz]
  set δ₁ : K p := -(y_L1⁻¹ * (R₁_L5 + c₁))
  have hδ₁_ge : wt ((((p ^ 9 : ℕ) : ℤ) - ((p ^ 7 : ℕ) : ℤ) - 2 * ((p ^ 6 : ℕ) : ℤ) -
      ((p ^ 5 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ)) ≤ δ₁.orderTop := by
    dsimp only [δ₁]; rw [HahnSeries.orderTop_neg]
    have hmul := wt_le_orderTop_mul hyL1_inv_o.ge (wt_le_orderTop_add_same hR₁L5_o.ge hc₁_ge_R₁)
    exact (wt_le_wt.mpr (le_of_eq (by ring))).trans hmul
  have hδ₁_m1 : δ₁ ∈ m_ideal p 1 := (wt_le_wt.mpr (poly3B_delta1_pos hp2 hd₀)).trans hδ₁_ge
  have hwpδ₁_m1 : wp p δ₁ ∈ m_ideal p 1 := wt_le_orderTop_wp_of_nonneg (by omega) hδ₁_m1
  set η₁_L1 : K p := y_L1⁻¹ * wp p δ₁
  have hη₁L1_m1 : η₁_L1 ∈ m_ideal p 1 := by
    dsimp only [η₁_L1]; change wt 1 ≤ _
    have hnn : (0 : ℤ) ≤ ((p ^ 9 : ℕ) : ℤ) * (d₀ : ℤ) := by positivity
    exact (wt_le_wt.mpr (by simp only [Nat.cast_one]; linarith only [hnn])).trans (wt_le_orderTop_mul hyL1_inv_o.ge hwpδ₁_m1)
  set w₃_L1 : K p := w₂_L1 + η₁_L1
  set u₃_L1 : K p := u₂_L1 + δ₁
  have hlt_w₂_η₁ : -((((p ^ 9 : ℕ) : ℤ) + ((p ^ 8 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ)) < 1 := by
    have hnn : (0 : ℤ) ≤ (((p ^ 9 : ℕ) : ℤ) + ((p ^ 8 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ) := by positivity
    linarith only [hnn]
  obtain ⟨hw₃L1_ne, hw₃L1_o, hw₃L1_inv_diff⟩ := orderTop_inv_sub_inv hw₂L1_o hη₁L1_m1 hlt_w₂_η₁
  change w₃_L1 ≠ 0 at hw₃L1_ne
  change w₃_L1.orderTop = _ at hw₃L1_o
  change _ ≤ (w₃_L1⁻¹ - w₂_L1⁻¹).orderTop at hw₃L1_inv_diff
  have hu₃L1_o : u₃_L1.orderTop = wt (-((2 * ((p ^ 8 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ) + ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₃_L1]; apply orderTop_add_eq_wt_of_lt hu₂L1_o
    refine (wt_le_wt.mpr ?_).trans hδ₁_m1
    have hnn : (0 : ℤ) ≤ (2 * ((p ^ 8 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ) + ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ) := by positivity
    simp only [Nat.cast_one]; linarith only [hnn]
  have hu₃L1_ne : u₃_L1 ≠ 0 := (order_eq_of_orderTop_eq_wt hu₃L1_o).1
  have hu₃L1_wp : wp p u₃_L1 = w₃_L1 * y_L1 := by
    dsimp only [u₃_L1, w₃_L1, η₁_L1]
    rw [wp_add, hu₂L1_wp, add_mul, mul_comm y_L1⁻¹, mul_assoc, inv_mul_cancel₀ hy_L1_ne, mul_one]
  -- Eq 1 holds at level `L1`:
  have heq1_L1 : ASZero p (u₃_L1 * y_L1 + c₁) := by
    have hrew : u₃_L1 * y_L1 + c₁ = R₁_L5 ^ (p ^ 2) - R₁_L5 := by
      dsimp only [u₃_L1, u₂_L1, δ₁, R₁_L5]
      rw [add_mul, neg_mul, mul_comm y_L1⁻¹, mul_assoc, inv_mul_cancel₀ hy_L1_ne, mul_one,
        hy_L1_from_L5, ← mul_pow]; ring
    rw [hrew]; exact asZero_pow_p_pow_sub R₁_L5 2
  -- Eq 5 is preserved at level `L1`:
  have heq5_L1 : ASZero p (u₃_L1 * (w₃_L1⁻¹ * y_L1) + c₅) := by
    have hlift : ASZero p (u₂_L1 * (w₂_L1⁻¹ * y_L1) + c₅ ^ (p ^ 2)) := by
      have h1 := asZero_frob_pow heq5_L5 2
      have heq : (u₂_L5 * (w₂_L5⁻¹ * y_L5) + c₅) ^ (p ^ 2) = u₂_L1 * (w₂_L1⁻¹ * y_L1) + c₅ ^ (p ^ 2) := by
        dsimp only [u₂_L1, w₂_L1]; rw [frob_pow_add, mul_pow, mul_pow, inv_pow, ← hy_L1_from_L5]
      rwa [heq] at h1
    have hδ₁_term : δ₁ * (w₂_L1⁻¹ * y_L1) ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hw₂inv_y : wt 0 ≤ (w₂_L1⁻¹ * y_L1).orderTop := by
        rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw₂L1_ne, (order_eq_of_orderTop_eq_wt hw₂L1_o).2,
          hy_L1_o, ← wt_add, wt_le_wt]
        have hnn : (0 : ℤ) ≤ (((p ^ 8 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ) := by positivity
        linarith only [hnn]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hδ₁_m1 hw₂inv_y)
    have hshift_term : u₃_L1 * ((w₃_L1⁻¹ - w₂_L1⁻¹) * y_L1) ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hmul := wt_le_orderTop_mul hu₃L1_o.ge (wt_le_orderTop_mul hw₃L1_inv_diff hy_L1_o.ge)
      refine (wt_le_wt.mpr ?_).trans hmul
      have hle : ((p ^ 6 : ℕ) : ℤ) ≤ ((p ^ 7 : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right hp (by omega : 6 ≤ 7)
      have hnn1 : (0 : ℤ) ≤ ((p ^ 9 : ℕ) : ℤ) * (d₀ : ℤ) := by positivity
      have hnn2 : (0 : ℤ) ≤ (((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ) :=
        mul_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg d₀)
      simp only [Nat.cast_one]; linarith only [hnn1, hnn2]
    have hrew : u₃_L1 * (w₃_L1⁻¹ * y_L1) + c₅ =
        (u₂_L1 * (w₂_L1⁻¹ * y_L1) + c₅ ^ (p ^ 2)) - (c₅ ^ (p ^ 2) - c₅) +
        δ₁ * (w₂_L1⁻¹ * y_L1) + u₃_L1 * ((w₃_L1⁻¹ - w₂_L1⁻¹) * y_L1) := by
      dsimp only [u₃_L1]; ring
    rw [hrew]
    exact asZero_add (asZero_add (asZero_sub hlift (asZero_pow_p_pow_sub c₅ 2))
      (asZero_of_mem_m hδ₁_term)) (asZero_of_mem_m hshift_term)
  -- **Stage 4 (`N = 11`): Clear linear self-coupled Eq 3 `Heis p (w y) (w y) c₃` while preserving Eq 1, Eq 2, Eq 4, Eq 5!**
  set w₃ : K p := w₃_L1 ^ (p ^ 2)
  set u₃ : K p := u₃_L1 ^ (p ^ 2)
  have hw₃_ne : w₃ ≠ 0 := pow_ne_zero _ hw₃L1_ne
  have hw₃_o : w₃.orderTop = wt (-((((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₃]; rw [orderTop_pow_of_ne_zero hw₃L1_ne _, (order_eq_of_orderTop_eq_wt hw₃L1_o).2]
    congr 1; push_cast; ring
  have hu₃_o : u₃.orderTop = wt (-((2 * ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) + ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₃]; rw [orderTop_pow_of_ne_zero hu₃L1_ne _, (order_eq_of_orderTop_eq_wt hu₃L1_o).2]
    congr 1; push_cast; ring
  have hu₃_wp : wp p u₃ = w₃ * y := by
    dsimp only [u₃, w₃]; rw [wp_frob_pow, hu₃L1_wp, hy_from_L1, mul_pow]
  have hw₃y_ne : w₃ * y ≠ 0 := mul_ne_zero hw₃_ne hy_ne
  have hw₃y_o : (w₃ * y).orderTop = wt (-((2 * ((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    rw [HahnSeries.orderTop_mul, hw₃_o, hy_o, ← wt_add]; congr 1; ring
  have hw₃y_inv_o : (w₃ * y)⁻¹.orderTop = wt ((2 * ((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ)) := by
    rw [orderTop_inv_eq hw₃y_ne, (order_eq_of_orderTop_eq_wt hw₃y_o).2, neg_neg]
  set R₃_L1 : K p := u₃_L1 * (w₃_L1 * y_L1)
  have hR₃L1_o : R₃_L1.orderTop =
      wt (-((2 * ((p ^ 9 : ℕ) : ℤ) + 3 * ((p ^ 8 : ℕ) : ℤ) + 2 * ((p ^ 7 : ℕ) : ℤ) + ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [R₃_L1]
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hu₃L1_o, hw₃L1_o, hy_L1_o, ← wt_add, ← wt_add]
    congr 1; ring
  have hc₃_ge_R₃ : wt (-((2 * ((p ^ 9 : ℕ) : ℤ) + 3 * ((p ^ 8 : ℕ) : ℤ) + 2 * ((p ^ 7 : ℕ) : ℤ) + ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤
      c₃.orderTop := by
    refine (wt_le_wt.mpr ?_).trans hc₃
    have h1 : (p : ℤ) ≤ 2 * (p : ℤ) ^ 9 + 3 * (p : ℤ) ^ 8 + 2 * (p : ℤ) ^ 7 + (p : ℤ) ^ 6 := by
      have hp6 : (p : ℤ) ≤ (p : ℤ) ^ 6 := by
        exact_mod_cast (calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ 6 := Nat.pow_le_pow_right hp (by omega))
      have hnn : (0 : ℤ) ≤ 2 * (p : ℤ) ^ 9 + 3 * (p : ℤ) ^ 8 + 2 * (p : ℤ) ^ 7 := by positivity
      linarith only [hp6, hnn]
    have h2 : (p : ℤ) * (d₀ : ℤ) ≤ (2 * (p : ℤ) ^ 9 + 3 * (p : ℤ) ^ 8 + 2 * (p : ℤ) ^ 7 + (p : ℤ) ^ 6) * (d₀ : ℤ) := by
      nlinarith only [h1, hdz]
    push_cast; linarith only [h2, hBz]
  set δ₃ : K p := -((w₃ * y)⁻¹ * (R₃_L1 + c₃))
  have hδ₃_ge : wt ((2 * ((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) - ((p ^ 9 : ℕ) : ℤ) - 3 * ((p ^ 8 : ℕ) : ℤ) -
      2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ)) ≤ δ₃.orderTop := by
    dsimp only [δ₃]; rw [HahnSeries.orderTop_neg]
    have hmul := wt_le_orderTop_mul hw₃y_inv_o.ge (wt_le_orderTop_add_same hR₃L1_o.ge hc₃_ge_R₃)
    exact (wt_le_wt.mpr (le_of_eq (by ring))).trans hmul
  have hδ₃_pos : (1 : ℤ) ≤ (2 * ((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) - ((p ^ 9 : ℕ) : ℤ) - 3 * ((p ^ 8 : ℕ) : ℤ) -
      2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ) := by
    have h1 := poly3B_delta3_y_pos hp2 hd₀
    have hnn : (0 : ℤ) ≤ ((p ^ 11 : ℕ) : ℤ) * (d₀ : ℤ) := by positivity
    linarith only [h1, hnn]
  have hδ₃_m1 : δ₃ ∈ m_ideal p 1 := (wt_le_wt.mpr hδ₃_pos).trans hδ₃_ge
  have hwpδ₃_ge : wt ((2 * ((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) - ((p ^ 9 : ℕ) : ℤ) - 3 * ((p ^ 8 : ℕ) : ℤ) -
      2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 6 : ℕ) : ℤ)) * (d₀ : ℤ)) ≤ (wp p δ₃).orderTop :=
    wt_le_orderTop_wp_of_nonneg (by linarith only [hδ₃_pos]) hδ₃_ge
  have hwpδ₃_m1 : wp p δ₃ ∈ m_ideal p 1 := (wt_le_wt.mpr hδ₃_pos).trans hwpδ₃_ge
  set η₃ : K p := y⁻¹ * wp p δ₃
  have hη₃_m1 : η₃ ∈ m_ideal p 1 := by
    dsimp only [η₃]; change wt 1 ≤ _
    have hnn : (0 : ℤ) ≤ ((p ^ 11 : ℕ) : ℤ) * (d₀ : ℤ) := by positivity
    exact (wt_le_wt.mpr (by simp only [Nat.cast_one]; linarith only [hnn])).trans (wt_le_orderTop_mul hy_inv_o.ge hwpδ₃_m1)
  set w : K p := w₃ + η₃
  set u : K p := u₃ + δ₃
  have hlt_w₃_η₃ : -((((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ)) < 1 := by
    have hnn : (0 : ℤ) ≤ (((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ) := by positivity
    linarith only [hnn]
  obtain ⟨hw_ne, hw_o, hw_inv_diff3⟩ := orderTop_inv_sub_inv hw₃_o hη₃_m1 hlt_w₃_η₃
  change w ≠ 0 at hw_ne
  change w.orderTop = _ at hw_o
  change _ ≤ (w⁻¹ - w₃⁻¹).orderTop at hw_inv_diff3
  have hu_ge : wt (-((2 * ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) + ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤ u.orderTop := by
    dsimp only [u]; refine wt_le_orderTop_add_same hu₃_o.ge ?_
    refine (wt_le_wt.mpr ?_).trans hδ₃_m1
    have hnn : (0 : ℤ) ≤ (2 * ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) + ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ) := by positivity
    simp only [Nat.cast_one]; linarith only [hnn]
  have hwy_wp : wp p u = w * y := by
    dsimp only [u, w, η₃]
    rw [wp_add, hu₃_wp, add_mul, mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one]
  refine ⟨w, hw_ne, ?_, ?_, ?_, ?_, ?_⟩
  · -- **(Eq1) `Heis p (w * y) y c₁`:**
    have hlift : ASZero p (u₃ * y + c₁ ^ (p ^ 2)) := by
      have h1 := asZero_frob_pow heq1_L1 2
      have heq : (u₃_L1 * y_L1 + c₁) ^ (p ^ 2) = u₃ * y + c₁ ^ (p ^ 2) := by
        dsimp only [u₃]; rw [frob_pow_add, mul_pow, ← hy_from_L1]
      rwa [heq] at h1
    have hδ₃y_m1 : δ₃ * y ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hpos := poly3B_delta3_y_pos hp2 hd₀
      exact (wt_le_wt.mpr (by linarith only [hpos])).trans (wt_le_orderTop_mul hδ₃_ge hy_o.ge)
    have hrew : u * y + c₁ = (u₃ * y + c₁ ^ (p ^ 2)) - (c₁ ^ (p ^ 2) - c₁) + δ₃ * y := by
      dsimp only [u]; ring
    obtain ⟨z₂, hz₂⟩ := asZero_add (asZero_sub hlift (asZero_pow_p_pow_sub c₁ 2)) (asZero_of_mem_m hδ₃y_m1)
    exact ⟨u, z₂, hwy_wp, by rw [hrew]; exact hz₂⟩
  · -- **(Eq2) `Heis p (w⁻¹ * y) y c₂`:**
    set A : ℕ := (p ^ 10 + p ^ 9) * d₀
    have hA_ge1 : 1 ≤ A := Nat.mul_pos (by have : 1 ≤ p ^ 10 := Nat.one_le_pow 10 p hp; omega) hd₀
    have hA_cast : (A : ℤ) = (((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ) := by
      dsimp only [A]; push_cast; ring
    have hwinvy_m : w⁻¹ * y ∈ m_ideal p A := by
      change wt (A : ℤ) ≤ (w⁻¹ * y).orderTop
      rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw_ne, (order_eq_of_orderTop_eq_wt hw_o).2, hy_o, ← wt_add, hA_cast]
      exact wt_le_wt.mpr (le_of_eq (by ring))
    have hmargin : 1 ≤ (p : ℤ) * (A : ℤ) - (((p ^ 11 : ℕ) : ℤ) * (d₀ : ℤ)) := by
      rw [hA_cast]
      have heq : (p : ℤ) * ((((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ)) - ((p ^ 11 : ℕ) : ℤ) * (d₀ : ℤ) =
          ((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ) := by push_cast; ring
      rw [heq]
      have hp10 : (1 : ℤ) ≤ ((p ^ 10 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow 10 p hp
      nlinarith only [hp10, hdz]
    rw [heis_small_fst_linearize hA_ge1 hwinvy_m hy_o.ge hmargin]
    refine ⟨0, ?_⟩
    simp only [map_zero, zero_mul, add_zero]
    -- Total perturbation `w = w₀ + η_tot` with `v(η_tot) ≥ -(p^10 + p^9 + p^7) d₀`
    set η_tot : K p := ((η₁_q ^ (p ^ 6) + η₅_L5 ^ (p ^ 4)) + η₁_L1 ^ (p ^ 2)) + η₃
    have hw_eq_w0 : w = w₀ + η_tot := by
      have h1 : w₂_L5 = w₀_r ^ (p ^ 4) + (η₁_q ^ (p ^ 2) + η₅_L5) := by
        dsimp only [w₂_L5, w₁_L5, w₁_q, w₀_q]; rw [frob_pow_add, ← pow_mul, ← pow_add]; ring
      have h2 : w₃_L1 = w₀_r ^ (p ^ 6) + (η₁_q ^ (p ^ 4) + η₅_L5 ^ (p ^ 2) + η₁_L1) := by
        dsimp only [w₃_L1, w₂_L1]; rw [h1, frob_pow_add, frob_pow_add, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; ring
      dsimp only [w, w₃, w₀, η_tot]
      rw [h2, frob_pow_add, frob_pow_add, frob_pow_add, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
      ring
    have hηtot_ge : wt (-((((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤ η_tot.orderTop := by
      have hnn : (0 : ℤ) ≤ (((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ) := by positivity
      have hm1_to : ∀ x : K p, x ∈ m_ideal p 1 →
          wt (-((((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤ x.orderTop :=
        fun x hx => (wt_le_wt.mpr (by simp only [Nat.cast_one]; linarith only [hnn])).trans hx
      have h1 : η₁_q ^ (p ^ 6) ∈ m_ideal p 1 := by
        change wt 1 ≤ _; have hp6 : (1 : ℤ) ≤ ((p ^ 6 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow 6 p hp
        exact (wt_le_wt.mpr (by simp only [Nat.cast_one, mul_one]; linarith only [hp6])).trans (wt_le_orderTop_pow (p ^ 6) hη₁q_m1)
      have h2 : wt (-((((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤
          (η₅_L5 ^ (p ^ 4)).orderTop :=
        (wt_le_wt.mpr (le_of_eq (by push_cast; ring))).trans (wt_le_orderTop_pow (p ^ 4) hη₅L5_ge)
      have h3 : η₁_L1 ^ (p ^ 2) ∈ m_ideal p 1 := by
        change wt 1 ≤ _; have hp2' : (1 : ℤ) ≤ ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow 2 p hp
        exact (wt_le_wt.mpr (by simp only [Nat.cast_one, mul_one]; linarith only [hp2'])).trans (wt_le_orderTop_pow (p ^ 2) hη₁L1_m1)
      exact wt_le_orderTop_add_same (wt_le_orderTop_add_same (wt_le_orderTop_add_same (hm1_to _ h1) h2) (hm1_to _ h3))
        (hm1_to _ hη₃_m1)
    have hlt_w0_tot : -((((p ^ 11 : ℕ) : ℤ) + ((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ)) <
        -((((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ) + ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ)) := by
      have hp7 : (1 : ℤ) ≤ (p : ℤ) ^ 7 := pow_int_ge_one' hp2 7
      have hp4 : (16 : ℤ) ≤ (p : ℤ) ^ 4 := by
        have h2 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith only [hpz]
        have h3 : (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * (p : ℤ) ^ 2 := by ring
        nlinarith only [h2, h3]
      have h1 : (1 : ℤ) ≤ ((p : ℤ) ^ 11 - (p : ℤ) ^ 7) * (d₀ : ℤ) := by
        have hfac : (p : ℤ) ^ 11 - (p : ℤ) ^ 7 = (p : ℤ) ^ 7 * ((p : ℤ) ^ 4 - 1) := by ring
        have h2 : (15 : ℤ) ≤ (p : ℤ) ^ 7 * ((p : ℤ) ^ 4 - 1) := by nlinarith only [hp7, hp4]
        rw [hfac]; nlinarith only [h2, hdz]
      push_cast; linarith only [h1]
    obtain ⟨_, _, hinv_diff0⟩ := orderTop_inv_sub_inv hw₀_o hηtot_ge hlt_w0_tot
    rw [← hw_eq_w0] at hinv_diff0
    have hdiff_m1 : (w⁻¹ - w₀⁻¹) * y ^ 2 ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hy2_o : (y ^ 2).orderTop = wt (-(2 * ((p ^ 11 : ℕ) : ℤ) * (d₀ : ℤ))) := by
        rw [orderTop_pow_of_ne_zero hy_ne 2, (order_eq_of_orderTop_eq_wt hy_o).2]; congr 1; ring
      have hpos := poly3B_eq2_shift_pos hp2 hd₀
      exact (wt_le_wt.mpr (by linarith only [hpos])).trans (wt_le_orderTop_mul hinv_diff0 hy2_o.ge)
    have hw₀inv_y2 : w₀⁻¹ * y ^ 2 = S_r ^ (p ^ 8) := by
      calc w₀⁻¹ * y ^ 2
          = (w₀_r ^ (p ^ 8))⁻¹ * (y_r ^ (p ^ 8)) ^ 2 := by rw [hy_from_r]
        _ = (w₀_r⁻¹ * y_r ^ 2) ^ (p ^ 8) := by
            symm; rw [mul_pow, inv_pow, ← pow_mul, mul_comm 2 (p ^ 8), pow_mul]
        _ = S_r ^ (p ^ 8) := by
            congr 1; dsimp only [w₀_r]
            rw [mul_inv, inv_inv, mul_comm (y_r ^ 2)⁻¹, mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero 2 hy_r_ne), mul_one]
    have hS_sub_c2 : ASZero p (S_r ^ (p ^ 8) - c₂) := by
      dsimp only [S_r]; rw [frob_pow_add, ← wp_frob_pow, add_sub_assoc]
      exact asZero_add ⟨_, rfl⟩ (asZero_pow_p_pow_sub c₂ 8)
    have hrew : -(w⁻¹ * y) * y + c₂ = -((w⁻¹ - w₀⁻¹) * y ^ 2) - (S_r ^ (p ^ 8) - c₂) := by
      rw [← hw₀inv_y2]; ring
    rw [hrew]; exact asZero_sub (asZero_neg (asZero_of_mem_m hdiff_m1)) hS_sub_c2
  · -- **(Eq3) `Heis p (w * y) (w * y) c₃`:**
    have hu₃_wpδ₃_m1 : u₃ * wp p δ₃ ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hpos := poly3B_delta3_u3_pos hp2 hd₀
      exact (wt_le_wt.mpr (by linarith only [hpos])).trans (wt_le_orderTop_mul hu₃_o.ge hwpδ₃_ge)
    have hδ₃_wpδ₃_m1 : δ₃ * wp p δ₃ ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hδ₃_m1 hwpδ₃_m1)
    have hrew : u * (w * y) + c₃ = (R₃_L1 ^ (p ^ 2) - R₃_L1) + u₃ * wp p δ₃ + δ₃ * wp p δ₃ := by
      have h1 : u₃ * (w₃ * y) = R₃_L1 ^ (p ^ 2) := by
        dsimp only [u₃, w₃, R₃_L1]; rw [hy_from_L1, ← mul_pow, ← mul_pow]
      have h2 : δ₃ * (w₃ * y) = -(R₃_L1 + c₃) := by
        dsimp only [δ₃]; rw [neg_mul, mul_comm (w₃ * y)⁻¹, mul_assoc, inv_mul_cancel₀ hw₃y_ne, mul_one]
      have h3 : η₃ * y = wp p δ₃ := by
        dsimp only [η₃]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one]
      dsimp only [u, w]
      linear_combination h1 + h2 + (u₃ + δ₃) * h3
    obtain ⟨z₂, hz₂⟩ := asZero_add (asZero_add (asZero_pow_p_pow_sub R₃_L1 2)
      (asZero_of_mem_m hu₃_wpδ₃_m1)) (asZero_of_mem_m hδ₃_wpδ₃_m1)
    exact ⟨u, z₂, hwy_wp, by rw [hrew]; exact hz₂⟩
  · -- **(Eq4) `Heis p (w⁻¹ * y) (w⁻¹ * y) 0`:**
    have hwinvy_m1 : w⁻¹ * y ∈ m_ideal p 1 := by
      change wt 1 ≤ (w⁻¹ * y).orderTop
      rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw_ne, (order_eq_of_orderTop_eq_wt hw_o).2, hy_o, ← wt_add, wt_le_wt]
      have h1 : (1 : ℤ) ≤ (((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ) := by
        have hp10 : (1 : ℤ) ≤ ((p ^ 10 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow 10 p hp
        have hp9 : (0 : ℤ) ≤ ((p ^ 9 : ℕ) : ℤ) := by positivity
        nlinarith only [hp10, hp9, hdz]
      linarith only [h1]
    rw [heis_of_mem_m (A := 1) (vb := 1) le_rfl hwinvy_m1 hwinvy_m1 (by omega)]
    exact ⟨0, by simp [asZero_zero]⟩
  · -- **(Eq5) `Heis p (w * y) (w⁻¹ * y) c₅`:**
    have hlift : ASZero p (u₃ * (w₃⁻¹ * y) + c₅ ^ (p ^ 2)) := by
      have h1 := asZero_frob_pow heq5_L1 2
      have heq : (u₃_L1 * (w₃_L1⁻¹ * y_L1) + c₅) ^ (p ^ 2) = u₃ * (w₃⁻¹ * y) + c₅ ^ (p ^ 2) := by
        dsimp only [u₃, w₃]; rw [frob_pow_add, mul_pow, mul_pow, inv_pow, ← hy_from_L1]
      rwa [heq] at h1
    have hδ₃_term : δ₃ * (w₃⁻¹ * y) ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hw₃inv_y : wt 0 ≤ (w₃⁻¹ * y).orderTop := by
        rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw₃_ne, (order_eq_of_orderTop_eq_wt hw₃_o).2, hy_o, ← wt_add, wt_le_wt]
        have hnn : (0 : ℤ) ≤ (((p ^ 10 : ℕ) : ℤ) + ((p ^ 9 : ℕ) : ℤ)) * (d₀ : ℤ) := by positivity
        linarith only [hnn]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hδ₃_m1 hw₃inv_y)
    have hshift_term : u * ((w⁻¹ - w₃⁻¹) * y) ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hmul := wt_le_orderTop_mul hu_ge (wt_le_orderTop_mul hw_inv_diff3 hy_o.ge)
      refine (wt_le_wt.mpr ?_).trans hmul
      have hle : ((p ^ 8 : ℕ) : ℤ) ≤ ((p ^ 9 : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right hp (by omega : 8 ≤ 9)
      have hnn1 : (0 : ℤ) ≤ ((p ^ 11 : ℕ) : ℤ) * (d₀ : ℤ) := by positivity
      have hnn2 : (0 : ℤ) ≤ (((p ^ 9 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ) :=
        mul_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg d₀)
      simp only [Nat.cast_one]; linarith only [hnn1, hnn2]
    have hrew : u * (w⁻¹ * y) + c₅ =
        (u₃ * (w₃⁻¹ * y) + c₅ ^ (p ^ 2)) - (c₅ ^ (p ^ 2) - c₅) +
        δ₃ * (w₃⁻¹ * y) + u * ((w⁻¹ - w₃⁻¹) * y) := by
      dsimp only [u]; ring
    obtain ⟨z₂, hz₂⟩ := asZero_add (asZero_add (asZero_sub hlift (asZero_pow_p_pow_sub c₅ 2))
      (asZero_of_mem_m hδ₃_term)) (asZero_of_mem_m hshift_term)
    exact ⟨u, z₂, hwy_wp, by rw [hrew]; exact hz₂⟩

/-- **Universal 5-Equation Spoof Indistinguishability (`heis_twoscale_5eq_spoof_indistinguishability`):**
ALL FOUR Referee §5A spoof families (`S_1` non-`p`-power, `S_2` mixed-pole, `S_3` unit-perturbed,
`S_4` odd-`p` multi-pole AND proper char-2 `char2ProperS4`) inside `K^{p^{11}} \ 𝒪` satisfy the exact
same 5-equation cross-coupled Heisenberg decoupling theorem as `H = t^{-p^k}`! -/
theorem heis_twoscale_5eq_spoof_indistinguishability
    {y₀ : K p} {d₀ B : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0) (hord₀ : y₀.order = -(d₀ : ℤ))
    {c₁ c₂ c₃ c₅ : K p} (hB : B < p * d₀)
    (hc₁ : wt (-(B : ℤ)) ≤ c₁.orderTop) (hc₂ : wt (-(B : ℤ)) ≤ c₂.orderTop)
    (hc₃ : wt (-(B : ℤ)) ≤ c₃.orderTop) (hc₅ : wt (-(B : ℤ)) ≤ c₅.orderTop) :
    ∃ w : K p, w ≠ 0 ∧
      Heis p (w * y₀ ^ (p ^ 11)) (y₀ ^ (p ^ 11)) c₁ ∧
      Heis p (w⁻¹ * y₀ ^ (p ^ 11)) (y₀ ^ (p ^ 11)) c₂ ∧
      Heis p (w * y₀ ^ (p ^ 11)) (w * y₀ ^ (p ^ 11)) c₃ ∧
      Heis p (w⁻¹ * y₀ ^ (p ^ 11)) (w⁻¹ * y₀ ^ (p ^ 11)) 0 ∧
      Heis p (w * y₀ ^ (p ^ 11)) (w⁻¹ * y₀ ^ (p ^ 11)) c₅ :=
  heis_twoscale_5eq_Kp11 hd₀ hy₀ hord₀ hB hc₁ hc₂ hc₃ hc₅

end Target3B

/-! ## Section 3: Target 3C — Arbitrary Depth-`D` Nilpotent Wild Tower Decoupling -/

section Target3C

variable {p : ℕ} [Fact p.Prime]

/-! ### 3.1 Arbitrary Strictly-Triangular Nonlinear Polynomial Towers & Simultaneous Frobenius Invariance -/

/-- The Frobenius ring homomorphism `x ↦ x ^ p` on `K p = 𝔽_p((t))`. -/
def frobRingHom (p : ℕ) [Fact p.Prime] : K p →+* K p where
  toFun x := x ^ p
  map_one' := one_pow p
  map_mul' x y := mul_pow x y p
  map_zero' := zero_pow (prime_ne_zero (p := p))
  map_add' x y := by simpa using frob_pow_add x y 1

/-- The `n`-fold iterated Frobenius ring homomorphism `x ↦ x ^ (p ^ n)` on `K p`. -/
def frobPowRingHom (p : ℕ) [Fact p.Prime] (n : ℕ) : K p →+* K p where
  toFun x := x ^ (p ^ n)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (Nat.pow_pos (prime_pos (p := p))).ne'
  map_add' x y := frob_pow_add x y n

lemma eval_map_frobRingHom {σ : Type*} (u : σ → K p) (P : MvPolynomial σ (K p)) :
    MvPolynomial.eval (fun j => (u j) ^ p) (MvPolynomial.map (frobRingHom p) P) =
    (MvPolynomial.eval u P) ^ p := by
  rw [MvPolynomial.eval_map]
  have h := MvPolynomial.hom_eval₂ P (RingHom.id (K p)) (frobRingHom p) u
  rw [RingHom.comp_id] at h
  exact h.symm

lemma eval_map_frobPowRingHom {σ : Type*} (n : ℕ) (u : σ → K p) (P : MvPolynomial σ (K p)) :
    MvPolynomial.eval (fun j => (u j) ^ (p ^ n)) (MvPolynomial.map (frobPowRingHom p n) P) =
    (MvPolynomial.eval u P) ^ (p ^ n) := by
  rw [MvPolynomial.eval_map]
  have h := MvPolynomial.hom_eval₂ P (RingHom.id (K p)) (frobPowRingHom p n) u
  rw [RingHom.comp_id] at h
  exact h.symm

/-- An arbitrary strictly-triangular (potentially nonlinear!) depth-`D` Artin–Schreier polynomial tower
over `K p = 𝔽_p((t))`:
`∃ z : Fin D → K p, ∀ i : Fin D, ℘(z_i) = F_i(z_0, ..., z_{i-1})`. -/
def TriPolyTower (p : ℕ) (D : ℕ) (F : (i : Fin D) → MvPolynomial (Fin i.val) (K p)) : Prop :=
  ∃ z : Fin D → K p, ∀ i : Fin D,
    wp p (z i) = MvPolynomial.eval (fun j : Fin i.val => z ⟨j.val, lt_trans j.isLt i.isLt⟩) (F i)

/-- **Exact Simultaneous Frobenius Invariance for Arbitrary Depth-`D` Nonlinear Polynomial Towers (`triPolyTower_frob_iff`):** -/
theorem triPolyTower_frob_iff (D : ℕ) (F : (i : Fin D) → MvPolynomial (Fin i.val) (K p)) :
    TriPolyTower p D (fun i => MvPolynomial.map (frobRingHom p) (F i)) ↔ TriPolyTower p D F := by
  constructor
  · rintro ⟨z, hz⟩
    suffices h : ∀ k : ℕ, k ≤ D → ∃ u : Fin D → K p, ∀ i : Fin D, i.val < k →
        (u i) ^ p = z i ∧
        wp p (u i) = MvPolynomial.eval (fun j : Fin i.val => u ⟨j.val, lt_trans j.isLt i.isLt⟩) (F i) by
      obtain ⟨u, hu⟩ := h D le_rfl
      exact ⟨u, fun i => (hu i i.isLt).2⟩
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkD
      obtain ⟨u, hu⟩ := ih (Nat.le_of_succ_le hkD)
      set i₀ : Fin D := ⟨k, hkD⟩
      set rhs : K p := MvPolynomial.eval (fun j : Fin i₀.val => u ⟨j.val, lt_trans j.isLt i₀.isLt⟩) (F i₀)
      have hrhs_pow : rhs ^ p = wp p (z i₀) := by
        dsimp only [rhs]
        rw [← eval_map_frobRingHom, hz i₀]
        congr 2; funext j
        exact (hu ⟨j.val, lt_trans j.isLt i₀.isLt⟩ j.isLt).1
      set val : K p := z i₀ - rhs
      have hval_pow : val ^ p = z i₀ := by
        dsimp only [val]; rw [sub_pow_char, hrhs_pow]; dsimp [wp]; ring
      have hval_wp : wp p val = rhs := by
        apply frob_injective (p := p)
        rw [← wp_pow_p, hval_pow, hrhs_pow]
      set u' : Fin D → K p := fun i => if i = i₀ then val else u i
      refine ⟨u', fun i hi => ?_⟩
      by_cases heq : i = i₀
      · subst heq
        refine ⟨by simp [u', hval_pow], ?_⟩
        have harg : (fun j : Fin i₀.val => u' ⟨j.val, lt_trans j.isLt i₀.isLt⟩) =
            (fun j : Fin i₀.val => u ⟨j.val, lt_trans j.isLt i₀.isLt⟩) := by
          funext j; dsimp only [u']
          rw [ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega)]
        rw [harg]; simpa [u'] using hval_wp
      · have hilt : i.val < k := by
          have : i.val ≠ k := fun h => heq (Fin.ext h)
          omega
        refine ⟨by simpa [u', heq] using (hu i hilt).1, ?_⟩
        have harg : (fun j : Fin i.val => u' ⟨j.val, lt_trans j.isLt i.isLt⟩) =
            (fun j : Fin i.val => u ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
          funext j; dsimp only [u']
          rw [ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega)]
        rw [harg]; simpa [u', heq] using (hu i hilt).2
  · rintro ⟨z, hz⟩
    refine ⟨fun i => (z i) ^ p, fun i => ?_⟩
    rw [wp_pow_p, hz i, eval_map_frobRingHom]

/-- **Iterated Simultaneous Frobenius Invariance (`triPolyTower_frob_pow_iff`):**
For ALL depths `D`, ALL `n : ℕ`, ALL primes `p ≥ 2`, and ALL strictly-triangular polynomial towers `F`:
`TriPolyTower p D (F ^ (p ^ n)) ↔ TriPolyTower p D F`! -/
theorem triPolyTower_frob_pow_iff (D : ℕ) (n : ℕ)
    (F : (i : Fin D) → MvPolynomial (Fin i.val) (K p)) :
    TriPolyTower p D (fun i => MvPolynomial.map (frobPowRingHom p n) (F i)) ↔ TriPolyTower p D F := by
  induction n with
  | zero =>
    have hid : frobPowRingHom p 0 = RingHom.id (K p) := by ext x; simp [frobPowRingHom]
    simp [hid, MvPolynomial.map_id]
  | succ n ih =>
    have hcomp : frobPowRingHom p (n + 1) = (frobRingHom p).comp (frobPowRingHom p n) := by
      ext x; simp [frobPowRingHom, frobRingHom, pow_succ, pow_mul]
    have hmap : (fun i => MvPolynomial.map (frobPowRingHom p (n + 1)) (F i)) =
        (fun i => MvPolynomial.map (frobRingHom p) (MvPolynomial.map (frobPowRingHom p n) (F i))) := by
      funext i; rw [hcomp, ← MvPolynomial.map_map]
    rw [hmap, triPolyTower_frob_iff, ih]

/-! ### 3.2 Linear Nilpotent Chains (`NilpChain`) & Cross-Coupled Upper-Triangular Towers (`TriNilpTower`) -/

/-- Depth-`D` linear nilpotent wild chain:
`℘(z_0) = a_0`, `℘(z_{i+1}) = z_i * a_{i+1} + c_{i+1}`. -/
def NilpChain (p : ℕ) (D : ℕ) (a c : Fin D → K p) : Prop :=
  ∃ z : Fin D → K p,
    (∀ (h0 : 0 < D), wp p (z ⟨0, h0⟩) = a ⟨0, h0⟩) ∧
    (∀ (i : ℕ) (hi : i + 1 < D), wp p (z ⟨i + 1, hi⟩) = z ⟨i, Nat.lt_of_succ_lt hi⟩ * a ⟨i + 1, hi⟩ + c ⟨i + 1, hi⟩)

/-- Depth-`D` cross-coupled upper-triangular `UT_{D+1}` nilpotent wild tower:
`℘(z_0) = a_0`, `℘(z_i) = ∑_{j < i} z_j * A_{i,j} + c_i` (`i > 0`). -/
def TriNilpTower (p : ℕ) (D : ℕ) (a0 : K p)
    (A : (i : Fin D) → Fin i.val → K p) (c : Fin D → K p) : Prop :=
  ∃ z : Fin D → K p,
    (∀ (h0 : 0 < D), wp p (z ⟨0, h0⟩) = a0) ∧
    (∀ (i : Fin D), 0 < i.val →
      wp p (z i) = (∑ j : Fin i.val, z ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) + c i)

omit [Fact p.Prime] in
/-- At depth `D = 2`, `NilpChain` coincides identically with `Heis`. -/
theorem nilpChain_two_iff_heis (a b c : K p) :
    NilpChain p 2 ![a, b] ![0, c] ↔ Heis p a b c := by
  constructor
  · rintro ⟨z, hz0, hz1⟩
    exact ⟨z 0, z 1, by simpa using hz0 (by omega), by simpa using hz1 0 (by omega)⟩
  · rintro ⟨z₁, z₂, hz₁, hz₂⟩
    refine ⟨![z₁, z₂], fun _ => by simpa using hz₁, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this; simpa using hz₂

/-- Every `NilpChain` is an exact specialization of `TriNilpTower` with super-diagonal `A`. -/
theorem nilpChain_iff_triNilpTower {D : ℕ} (hD : 0 < D) (a c : Fin D → K p) :
    NilpChain p D a c ↔
    TriNilpTower p D (a ⟨0, hD⟩) (fun i j => if j.val + 1 = i.val then a i else 0) c := by
  constructor
  · rintro ⟨z, hz0, hzs⟩
    refine ⟨z, hz0, fun i hi => ?_⟩
    have hsum : (∑ j : Fin i.val, z ⟨j.val, lt_trans j.isLt i.isLt⟩ *
        (if j.val + 1 = i.val then a i else 0)) = z ⟨i.val - 1, by omega⟩ * a i := by
      rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · simp [show i.val - 1 + 1 = i.val by omega]
      · intro j _ hne
        have : j.val + 1 ≠ i.val := fun h => hne (Fin.ext (by dsimp only; omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hstep := hzs (i.val - 1) (by omega)
    have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin D) = i := Fin.ext (by dsimp only; omega)
    simpa [hi_eq] using hstep
  · rintro ⟨z, hz0, hzs⟩
    refine ⟨z, hz0, fun i hi => ?_⟩
    have hstep := hzs ⟨i + 1, hi⟩ (Nat.succ_pos i)
    dsimp only at hstep
    have hsum : (∑ j : Fin (i + 1), z ⟨j.val, lt_trans j.isLt hi⟩ *
        (if j.val + 1 = i + 1 then a ⟨i + 1, hi⟩ else 0)) = z ⟨i, Nat.lt_of_succ_lt hi⟩ * a ⟨i + 1, hi⟩ := by
      rw [Finset.sum_eq_single ⟨i, by omega⟩]
      · simp
      · intro j _ hne
        have : j.val ≠ i := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hstep
    exact hstep

/-- Every `TriNilpTower` is an affine-linear instance of `TriPolyTower`. -/
def triNilpToPoly (D : ℕ) (a0 : K p) (A : (i : Fin D) → Fin i.val → K p) (c : Fin D → K p) :
    (i : Fin D) → MvPolynomial (Fin i.val) (K p) :=
  fun i => if i.val = 0 then MvPolynomial.C a0
    else (∑ j : Fin i.val, MvPolynomial.C (A i j) * MvPolynomial.X j) + MvPolynomial.C (c i)

theorem triNilpTower_iff_triPolyTower (D : ℕ) (a0 : K p)
    (A : (i : Fin D) → Fin i.val → K p) (c : Fin D → K p) :
    TriNilpTower p D a0 A c ↔ TriPolyTower p D (triNilpToPoly D a0 A c) := by
  constructor
  · rintro ⟨z, hz0, hzs⟩
    refine ⟨z, fun i => ?_⟩
    dsimp only [triNilpToPoly]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, MvPolynomial.eval_C]
      have : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [this]; exact hz0 (by omega)
    · rw [ite_eq_right h0, map_add, map_sum, MvPolynomial.eval_C, hzs i (by omega)]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
  · rintro ⟨z, hz⟩
    refine ⟨z, fun h0 => ?_, fun i hi => ?_⟩
    · have h := hz ⟨0, h0⟩
      simpa [triNilpToPoly] using h
    · have h := hz i
      dsimp only [triNilpToPoly] at h
      rw [ite_eq_right (by omega : i.val ≠ 0), map_add, map_sum, MvPolynomial.eval_C] at h
      rw [h]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]

/-- **Simultaneous Frobenius Invariance for Arbitrary Depth-`D` `UT_{D+1}` Towers (`triNilpTower_frob_pow_iff`):** -/
theorem triNilpTower_frob_pow_iff (D n : ℕ) (a0 : K p)
    (A : (i : Fin D) → Fin i.val → K p) (c : Fin D → K p) :
    TriNilpTower p D (a0 ^ (p ^ n)) (fun i j => (A i j) ^ (p ^ n)) (fun i => (c i) ^ (p ^ n)) ↔
    TriNilpTower p D a0 A c := by
  rw [triNilpTower_iff_triPolyTower, triNilpTower_iff_triPolyTower]
  have hmap : triNilpToPoly D (a0 ^ (p ^ n)) (fun i j => (A i j) ^ (p ^ n)) (fun i => (c i) ^ (p ^ n)) =
      fun i => MvPolynomial.map (frobPowRingHom p n) (triNilpToPoly D a0 A c i) := by
    funext i; dsimp only [triNilpToPoly]
    by_cases h0 : i.val = 0
    · simp [h0, frobPowRingHom]
    · simp [h0, map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, frobPowRingHom]
  rw [hmap]
  exact triPolyTower_frob_pow_iff D n _

/-- **Simultaneous Frobenius Invariance for Arbitrary Depth-`D` Linear Nilpotent Chains (`nilpChain_frob_pow_iff`):** -/
theorem nilpChain_frob_pow_iff (D n : ℕ) (a c : Fin D → K p) :
    NilpChain p D (fun i => (a i) ^ (p ^ n)) (fun i => (c i) ^ (p ^ n)) ↔ NilpChain p D a c := by
  cases D with
  | zero =>
    constructor <;> (rintro ⟨z, _, _⟩; exact ⟨z, fun h => by omega, fun i hi => by omega⟩)
  | succ D' =>
    rw [nilpChain_iff_triNilpTower (Nat.succ_pos D'), nilpChain_iff_triNilpTower (Nat.succ_pos D')]
    have hA : (fun (i : Fin (D' + 1)) (j : Fin i.val) =>
        if j.val + 1 = i.val then (a i) ^ (p ^ n) else 0) =
        fun (i : Fin (D' + 1)) (j : Fin i.val) =>
          (if j.val + 1 = i.val then a i else 0) ^ (p ^ n) := by
      funext i j; split_ifs
      · rfl
      · exact (zero_pow (Nat.pow_pos (prime_pos (p := p))).ne').symm
    rw [hA]
    exact triNilpTower_frob_pow_iff (D' + 1) n _ _ _

/-! ### 3.3 Iterated Small-First-Slot Linearization & Collapse for Arbitrary Depth-`D` Chains -/

/-- Recursive prefix product `a_0 * a_1 * ... * a_k` on `Fin D`. -/
def finPrefixProd {D : ℕ} (a : Fin D → K p) : (k : ℕ) → k < D → K p
  | 0, h => a ⟨0, h⟩
  | k + 1, h => finPrefixProd a k (Nat.lt_of_succ_lt h) * a ⟨k + 1, h⟩

omit [Fact p.Prime] in
lemma finPrefixProd_congr {D : ℕ} (a : Fin D → K p) {n m : ℕ} (hn : n < D) (hm : m < D) (h : n = m) :
    finPrefixProd a n hn = finPrefixProd a m hm := by
  subst h; rfl

omit [Fact p.Prime] in
lemma finPrefixProd_last {D : ℕ} (hD : 0 < D) (a : Fin D → K p) :
    finPrefixProd a (D - 1) (by omega) = ∏ i : Fin D, a i := by
  suffices h : ∀ k (hk : k < D),
      finPrefixProd a k hk = ∏ j ∈ Finset.univ.filter (fun i : Fin D => i.val ≤ k), a j by
    rw [h (D - 1) (by omega)]
    congr 1; ext i; simp [Nat.le_sub_one_of_lt i.isLt]
  intro k
  induction k with
  | zero =>
    intro h0
    dsimp [finPrefixProd]
    rw [Finset.prod_eq_single ⟨0, h0⟩]
    · intro b hb hne; rw [Finset.mem_filter] at hb; exact absurd (Fin.ext (by dsimp only; omega)) hne
    · intro hnot
      have hmem : (⟨0, h0⟩ : Fin D) ∈ Finset.univ.filter (fun i : Fin D => i.val ≤ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      exact absurd hmem hnot
  | succ k ih =>
    intro hk
    dsimp [finPrefixProd]
    rw [ih (Nat.lt_of_succ_lt hk)]
    have hsplit : Finset.univ.filter (fun i : Fin D => i.val ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin D => i.val ≤ k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k + 1, hk⟩ : Fin D) ∉ Finset.univ.filter (fun i : Fin D => i.val ≤ k) := by
      simp
    rw [hsplit, Finset.prod_insert hnotmem, mul_comm]

/-- **Iterated Small-First-Slot Linearization for Arbitrary Depth `D ≥ 2` (`nilpChain_small_fst_linearize`):**
Whenever `a_0 ∈ 𝔪^{A_0}`, `v(a_i) ≥ -D_i` (`i ≥ 1`), intermediate cumulative valuations satisfy
`A_{i+1} ≤ A_i - D_{i+1}` with `A_i ≥ 1` (`0 ≤ i ≤ D - 2`), intermediate targets vanish
(`c_1 = ... = c_{D-2} = 0`), and the final linearization margin `p * A_{D-2} - D_{D-1} ≥ 1` holds:
the entire depth-`D` nilpotent chain linearizes inductively with self-maintaining error invariant
`e_i ∈ 𝔪^{p * A_i}` into the single Artin–Schreier condition
`ASZero p ((-1)^(D - 1) * (∏ i, a i) + c_{D-1})`! -/
theorem nilpChain_small_fst_linearize {D : ℕ} (hD : 2 ≤ D)
    {a c : Fin D → K p} {D_val : Fin D → ℕ} {A : ℕ → ℕ}
    (ha0 : a ⟨0, by omega⟩ ∈ m_ideal p (A 0))
    (ha_ord : ∀ i : Fin D, 0 < i.val → wt (-(D_val i : ℤ)) ≤ (a i).orderTop)
    (hA_pos : ∀ i : ℕ, i + 1 < D → 1 ≤ A i)
    (hA_step : ∀ (i : ℕ) (hi : i + 1 < D - 1),
      ((A (i + 1) : ℕ) : ℤ) ≤ ((A i : ℕ) : ℤ) - (D_val ⟨i + 1, by omega⟩ : ℤ))
    (hmargin : 1 ≤ (p : ℤ) * (A (D - 2) : ℤ) - (D_val ⟨D - 1, by omega⟩ : ℤ))
    (hc_mid : ∀ i : Fin D, 0 < i.val → i.val + 1 < D → c i = 0)
    (hfinal : ASZero p ((-1 : K p) ^ (D - 1) * (∏ i : Fin D, a i) + c ⟨D - 1, by omega⟩)) :
    NilpChain p D a c := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- Build `(z_0, ..., z_{D-2})` with self-maintaining error invariant `e_i ∈ 𝔪^{p * A_i}`
  have hbuild : ∀ (k : ℕ) (hk : k ≤ D - 2), ∃ z e : Fin D → K p,
      wp p (z ⟨0, by omega⟩) = a ⟨0, by omega⟩ ∧
      (∀ (i : ℕ) (hi : i < k),
        wp p (z ⟨i + 1, by omega⟩) = z ⟨i, by omega⟩ * a ⟨i + 1, by omega⟩) ∧
      (∀ (i : ℕ) (hi : i ≤ k),
        z ⟨i, by omega⟩ = (-1 : K p) ^ (i + 1) * finPrefixProd a i (by omega) + e ⟨i, by omega⟩ ∧
        e ⟨i, by omega⟩ ∈ m_ideal p (p * A i) ∧
        finPrefixProd a i (by omega) ∈ m_ideal p (A i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨z₀, hz₀_wp, hz₀_m⟩ := exists_wp_root_of_mem_m (hA_pos 0 (by omega)) ha0
      have hz₀_id : z₀ = (-1 : K p) ^ 1 * finPrefixProd a 0 (by omega) + z₀ ^ p := by
        dsimp [finPrefixProd]; have h := hz₀_wp; dsimp [wp] at h; linear_combination -h
      have he₀_m : z₀ ^ p ∈ m_ideal p (p * A 0) := by
        change wt ((p * A 0 : ℕ) : ℤ) ≤ (z₀ ^ p).orderTop
        exact (wt_le_wt.mpr (by push_cast; rfl)).trans (wt_le_orderTop_pow p hz₀_m)
      refine ⟨fun _ => z₀, fun _ => z₀ ^ p, hz₀_wp, fun i hi => by omega, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨hz₀_id, he₀_m, ha0⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, e, hz0, hzs, hinv⟩ := ih (by omega)
      obtain ⟨hz_k, he_k, hprod_k⟩ := hinv k le_rfl
      have hprod_succ : finPrefixProd a (k + 1) (by omega) ∈ m_ideal p (A (k + 1)) := by
        dsimp [finPrefixProd]; change wt ((A (k + 1) : ℕ) : ℤ) ≤ _
        have hstep := hA_step k (by omega)
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hprod_k (ha_ord ⟨k + 1, by omega⟩ (Nat.succ_pos k)))
      have hek_mul : e ⟨k, by omega⟩ * a ⟨k + 1, by omega⟩ ∈ m_ideal p (p * A (k + 1)) := by
        change wt ((p * A (k + 1) : ℕ) : ℤ) ≤ _
        have hstep := hA_step k (by omega)
        have hmul := wt_le_orderTop_mul he_k (ha_ord ⟨k + 1, by omega⟩ (Nat.succ_pos k))
        refine (wt_le_wt.mpr ?_).trans hmul
        have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
        have hDz : (0 : ℤ) ≤ (D_val ⟨k + 1, by omega⟩ : ℤ) := by positivity
        push_cast; nlinarith
      have hzk_mul_m : z ⟨k, by omega⟩ * a ⟨k + 1, by omega⟩ ∈ m_ideal p (A (k + 1)) := by
        have hrew : z ⟨k, by omega⟩ * a ⟨k + 1, by omega⟩ =
            (-1 : K p) ^ (k + 1) * finPrefixProd a (k + 1) (by omega) + e ⟨k, by omega⟩ * a ⟨k + 1, by omega⟩ := by
          dsimp [finPrefixProd]; rw [hz_k]; ring
        rw [hrew]
        refine add_mem_m_ideal ?_ (m_ideal_mono (by nlinarith) hek_mul)
        change wt ((A (k + 1) : ℕ) : ℤ) ≤ _
        have hsign : wt 0 ≤ ((-1 : K p) ^ (k + 1)).orderTop := by
          have h1 : ((-1 : K p) ^ (k + 1)) = 1 ∨ ((-1 : K p) ^ (k + 1)) = -1 := by
            rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
            · left; rw [hr, ← two_mul, pow_mul]; norm_num
            · right; rw [hr, pow_succ, pow_mul]; norm_num
          rcases h1 with h1 | h1
          · rw [h1, HahnSeries.orderTop_one]; exact le_rfl
          · rw [h1, HahnSeries.orderTop_neg, HahnSeries.orderTop_one]; exact le_rfl
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hsign hprod_succ)
      obtain ⟨zk1, hzk1_wp, hzk1_m⟩ := exists_wp_root_of_mem_m (hA_pos (k + 1) (by omega)) hzk_mul_m
      set ek1 : K p := zk1 ^ p - e ⟨k, by omega⟩ * a ⟨k + 1, by omega⟩
      have hek1_m : ek1 ∈ m_ideal p (p * A (k + 1)) := by
        dsimp only [ek1]
        refine sub_mem_m_ideal ?_ hek_mul
        change wt ((p * A (k + 1) : ℕ) : ℤ) ≤ (zk1 ^ p).orderTop
        exact (wt_le_wt.mpr (by push_cast; rfl)).trans (wt_le_orderTop_pow p hzk1_m)
      have hzk1_eq : zk1 = (-1 : K p) ^ (k + 2) * finPrefixProd a (k + 1) (by omega) + ek1 := by
        dsimp only [ek1, finPrefixProd]
        have h1 : zk1 ^ p - zk1 = z ⟨k, by omega⟩ * a ⟨k + 1, by omega⟩ := hzk1_wp
        rw [hz_k] at h1
        rw [pow_succ (-1 : K p) (k + 1)]
        linear_combination -h1
      set idx : Fin D := ⟨k + 1, by omega⟩
      set z' : Fin D → K p := fun j => if j = idx then zk1 else z j
      set e' : Fin D → K p := fun j => if j = idx then ek1 else e j
      refine ⟨z', e', ?_, ?_, ?_⟩
      · have hne0 : (⟨0, by omega⟩ : Fin D) ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
        simpa [z', hne0] using hz0
      · intro i hi
        by_cases hik : i = k
        · subst i
          have hne : (⟨k, by omega⟩ : Fin D) ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          simpa [z', idx, hne] using hzk1_wp
        · have hilt : i < k := by omega
          have hne1 : (⟨i + 1, by omega⟩ : Fin D) ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          have hne2 : (⟨i, by omega⟩ : Fin D) ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          simpa [z', hne1, hne2] using hzs i hilt
      · intro i hi
        by_cases hik : i = k + 1
        · subst i
          simpa [z', e', idx] using ⟨hzk1_eq, hek1_m, hprod_succ⟩
        · have hne : (⟨i, by omega⟩ : Fin D) ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          simpa [z', e', hne] using hinv i (by omega)
  obtain ⟨z, e, hz0, hzs, hinv⟩ := hbuild (D - 2) le_rfl
  obtain ⟨hz_last, he_last, _⟩ := hinv (D - 2) le_rfl
  -- Final error term `e_{D-2} * a_{D-1} ∈ 𝔪^1 ⊆ ℘(K)`!
  have herr_m1 : e ⟨D - 2, by omega⟩ * a ⟨D - 1, by omega⟩ ∈ m_ideal p 1 := by
    change wt 1 ≤ _
    have hmul := wt_le_orderTop_mul he_last (ha_ord ⟨D - 1, by omega⟩ (show 0 < D - 1 by omega))
    exact (wt_le_wt.mpr (by push_cast; linarith)).trans hmul
  have hlast_as : ASZero p (z ⟨D - 2, by omega⟩ * a ⟨D - 1, by omega⟩ + c ⟨D - 1, by omega⟩) := by
    have hprod_eq : finPrefixProd a (D - 2) (by omega) * a ⟨D - 1, by omega⟩ = ∏ i : Fin D, a i := by
      have h1 := finPrefixProd_last (by omega : 0 < D) a
      rw [← h1, finPrefixProd_congr a (by omega : D - 1 < D) (by omega : D - 2 + 1 < D) (by omega)]
      dsimp [finPrefixProd]
      congr 2; exact Fin.ext (by dsimp only; omega)
    have hrew : z ⟨D - 2, by omega⟩ * a ⟨D - 1, by omega⟩ + c ⟨D - 1, by omega⟩ =
        ((-1 : K p) ^ (D - 1) * (∏ i : Fin D, a i) + c ⟨D - 1, by omega⟩) +
        e ⟨D - 2, by omega⟩ * a ⟨D - 1, by omega⟩ := by
      rw [hz_last, show D - 2 + 1 = D - 1 by omega, add_mul, mul_assoc, hprod_eq]; ring
    rw [hrew]; exact asZero_add hfinal (asZero_of_mem_m herr_m1)
  obtain ⟨z_fin, hz_fin⟩ := hlast_as
  set idx_last : Fin D := ⟨D - 1, by omega⟩
  refine ⟨fun j => if j = idx_last then z_fin else z j, fun _ => ?_, fun i hi => ?_⟩
  · have hne : (⟨0, by omega⟩ : Fin D) ≠ idx_last := fun h => by have := congrArg Fin.val h; dsimp [idx_last] at this; omega
    simpa [hne] using hz0
  · dsimp only
    by_cases hil : i + 1 = D - 1
    · have hi_eq : i = D - 2 := by omega
      subst hi_eq
      have hne : (⟨D - 2, by omega⟩ : Fin D) ≠ idx_last := fun h => by have := congrArg Fin.val h; dsimp [idx_last] at this; omega
      have heq_idx : (⟨D - 2 + 1, hi⟩ : Fin D) = idx_last := Fin.ext (by dsimp [idx_last]; omega)
      rw [ite_eq_left heq_idx, ite_eq_right hne, heq_idx]
      exact hz_fin
    · have hilt : i < D - 2 := by omega
      have hne1 : (⟨i + 1, hi⟩ : Fin D) ≠ idx_last := fun h => by have := congrArg Fin.val h; dsimp [idx_last] at this; omega
      have hne2 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin D) ≠ idx_last := fun h => by have := congrArg Fin.val h; dsimp [idx_last] at this; omega
      rw [ite_eq_right hne1, ite_eq_right hne2, hc_mid ⟨i + 1, hi⟩ (Nat.succ_pos i) (by dsimp only; omega), add_zero]
      exact hzs i hilt

/-- **Arbitrary-Depth Small-Product Collapse (`nilpChain_small_collapse`):**
If `a_0 ∈ 𝔪^{A_0}` and all slots satisfy `A_i ≥ 1` (`i < D - 1`) and `A_{D-2} - D_{D-1} ≥ 1`
(in particular whenever EVERY slot `a_i ∈ 𝔪^1`), then the entire product collapses into `𝔪^1 ⊆ ℘(K)`,
so `ASZero p (c ⟨D-1, _⟩) → NilpChain p D a c`! -/
theorem nilpChain_small_collapse {D : ℕ} (hD : 2 ≤ D)
    {a c : Fin D → K p} {D_val : Fin D → ℕ} {A : ℕ → ℕ}
    (ha0 : a ⟨0, by omega⟩ ∈ m_ideal p (A 0))
    (ha_ord : ∀ i : Fin D, 0 < i.val → wt (-(D_val i : ℤ)) ≤ (a i).orderTop)
    (hA_pos : ∀ i : ℕ, i + 1 < D → 1 ≤ A i)
    (hA_step : ∀ (i : ℕ) (hi : i + 1 < D - 1),
      ((A (i + 1) : ℕ) : ℤ) ≤ ((A i : ℕ) : ℤ) - (D_val ⟨i + 1, by omega⟩ : ℤ))
    (hcollapse : 1 ≤ (A (D - 2) : ℤ) - (D_val ⟨D - 1, by omega⟩ : ℤ))
    (hc_mid : ∀ i : Fin D, 0 < i.val → i.val + 1 < D → c i = 0)
    (hc_last : ASZero p (c ⟨D - 1, by omega⟩)) :
    NilpChain p D a c := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmargin : 1 ≤ (p : ℤ) * (A (D - 2) : ℤ) - (D_val ⟨D - 1, by omega⟩ : ℤ) := by
    have hA_ge : (1 : ℤ) ≤ (A (D - 2) : ℤ) := by exact_mod_cast hA_pos (D - 2) (by omega)
    have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
    nlinarith
  apply nilpChain_small_fst_linearize hD ha0 ha_ord hA_pos hA_step hmargin hc_mid
  -- Show `finPrefixProd a (D - 2) ∈ 𝔪^{A (D - 2)}` so `∏ a i ∈ 𝔪^1`
  have hpref : ∀ k (hk : k ≤ D - 2), finPrefixProd a k (by omega) ∈ m_ideal p (A k) := by
    intro k; induction k with
    | zero => intro _; exact ha0
    | succ k ih =>
      intro hk; dsimp [finPrefixProd]; change wt ((A (k + 1) : ℕ) : ℤ) ≤ _
      have hstep := hA_step k (by omega)
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (ih (by omega)) (ha_ord ⟨k + 1, by omega⟩ (Nat.succ_pos k)))
  have hprod_m1 : ∏ i : Fin D, a i ∈ m_ideal p 1 := by
    rw [← finPrefixProd_last (by omega : 0 < D),
      finPrefixProd_congr a (by omega : D - 1 < D) (by omega : D - 2 + 1 < D) (by omega)]
    dsimp [finPrefixProd]
    have hidx : (⟨D - 2 + 1, by omega⟩ : Fin D) = ⟨D - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]; change wt 1 ≤ _
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (hpref (D - 2) le_rfl) (ha_ord ⟨D - 1, by omega⟩ (show 0 < D - 1 by omega)))
  have hsign_m1 : (-1 : K p) ^ (D - 1) * (∏ i : Fin D, a i) ∈ m_ideal p 1 := by
    have hsignO : (-1 : K p) ^ (D - 1) ∈ O_sub p := by
      rcases Nat.even_or_odd (D - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, ← two_mul, pow_mul]; norm_num; change wt 0 ≤ _; rw [HahnSeries.orderTop_one]; exact le_rfl
      · rw [hr, pow_succ, pow_mul]; norm_num
        change wt 0 ≤ _; rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_one]; exact le_rfl
    exact mul_O_mem_m_ideal hsignO hprod_m1
  exact asZero_add (asZero_of_mem_m hsign_m1) hc_last

/-! ### 3.4 Master Perturbation Lemma & Arbitrary Depth-`D` `UT_{D+1}` Moving-Multiplier Decoupling on `K^{p^{2 D + 3}} \ 𝒪` -/

/-- Exact lower-triangular linear solver with `+d` valuation gain on `UT_{D+1}` super-diagonal `y`. -/
private lemma exists_solveLower {D : ℕ} {y : K p} {d : ℕ} (hy : y ≠ 0)
    (hyo : y.orderTop = wt (-(d : ℤ)))
    {A : (i : Fin D) → Fin i.val → K p}
    (hA_diag : ∀ (i : Fin D) (hi : 0 < i.val), A i ⟨i.val - 1, by omega⟩ = y)
    (hA_ord : ∀ (i : Fin D) (j : Fin i.val), wt (-(d : ℤ)) ≤ (A i j).orderTop)
    (rhs : Fin D → K p) {V : ℤ}
    (hrhs : ∀ i : Fin D, 0 < i.val → wt V ≤ (rhs i).orderTop) :
    ∃ u : Fin D → K p,
      (∀ j : Fin D, wt (V + (d : ℤ)) ≤ (u j).orderTop) ∧
      ∀ i : Fin D, 0 < i.val →
        (∑ j : Fin i.val, u ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) = rhs i := by
  have hyinv : y⁻¹.orderTop = wt (d : ℤ) := by
    rw [orderTop_inv_eq hy, (order_eq_of_orderTop_eq_wt hyo).2, neg_neg]
  suffices h : ∀ k : ℕ, k ≤ D → ∃ u : Fin D → K p,
      (∀ j : Fin D, wt (V + (d : ℤ)) ≤ (u j).orderTop) ∧
      ∀ i : Fin D, 0 < i.val → i.val ≤ k →
        (∑ j : Fin i.val, u ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) = rhs i by
    obtain ⟨u, hu_o, hu_eq⟩ := h D le_rfl
    exact ⟨u, hu_o, fun i hi => hu_eq i hi (Nat.le_of_lt i.isLt)⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ => 0, fun _ => by rw [HahnSeries.orderTop_zero]; exact le_top, fun i hi hle => by omega⟩
  | succ k ih =>
    intro hkD
    obtain ⟨u, hu_o, hu_eq⟩ := ih (Nat.le_of_succ_le hkD)
    by_cases hk0 : k = 0
    · subst hk0
      by_cases hD1 : 1 < D
      · set i₁ : Fin D := ⟨1, hD1⟩
        have hi₁_pos : 0 < i₁.val := by dsimp only [i₁]; omega
        set val : K p := y⁻¹ * rhs i₁
        have hval_o : wt (V + (d : ℤ)) ≤ val.orderTop := by
          dsimp only [val]
          exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv.ge (hrhs i₁ hi₁_pos))
        set u' : Fin D → K p := fun j => if j = ⟨0, by omega⟩ then val else u j
        refine ⟨u', fun j => ?_, fun i hi hle => ?_⟩
        · dsimp only [u']; split_ifs; exact hval_o; exact hu_o j
        · have hi1 : i = i₁ := Fin.ext (by dsimp only [i₁]; omega)
          subst hi1
          rw [Finset.sum_eq_single ⟨0, hi₁_pos⟩]
          · have hdiag := hA_diag i₁ hi₁_pos
            dsimp only [i₁] at hdiag ⊢
            simp only [u', ↓reduceIte, val, hdiag]
            rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
          · intro j _ hne; exact absurd (Fin.ext (by have := j.isLt; dsimp only [i₁] at this; omega)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
      · exact ⟨u, hu_o, fun i hi hle => by omega⟩
    · by_cases hk1D : k + 1 < D
      · set i_cur : Fin D := ⟨k + 1, hk1D⟩
        have hi_cur_pos : 0 < i_cur.val := by dsimp only [i_cur]; omega
        have hk_lt_icur : k < i_cur.val := by dsimp only [i_cur]; omega
        set j_cur : Fin D := ⟨k, by omega⟩
        set prev_sum : K p := ∑ j ∈ Finset.univ.filter (fun j : Fin i_cur.val => j.val < k),
            u ⟨j.val, lt_trans j.isLt i_cur.isLt⟩ * A i_cur j
        have hprev_o : wt V ≤ prev_sum.orderTop := by
          apply wt_le_orderTop_finset_sum
          intro j _
          exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (hu_o _) (hA_ord i_cur j))
        set val : K p := y⁻¹ * (rhs i_cur - prev_sum)
        have hval_o : wt (V + (d : ℤ)) ≤ val.orderTop := by
          dsimp only [val]
          exact (wt_le_wt.mpr (by omega)).trans
            (wt_le_orderTop_mul hyinv.ge (wt_le_orderTop_sub_same (hrhs i_cur hi_cur_pos) hprev_o))
        set u' : Fin D → K p := fun j => if j = j_cur then val else u j
        refine ⟨u', fun j => ?_, fun i hi hle => ?_⟩
        · dsimp only [u']; split_ifs; exact hval_o; exact hu_o j
        · by_cases hicur : i.val = k + 1
          · have heq_i : i = i_cur := Fin.ext hicur
            subst heq_i
            have hsplit : (Finset.univ : Finset (Fin i_cur.val)) =
                insert ⟨k, hk_lt_icur⟩ (Finset.univ.filter (fun j : Fin i_cur.val => j.val < k)) := by
              ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
              rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with h | h
              · exact Or.inr h
              · exact Or.inl h
            have hnotmem : (⟨k, hk_lt_icur⟩ : Fin i_cur.val) ∉
                Finset.univ.filter (fun j : Fin i_cur.val => j.val < k) := by simp
            rw [hsplit, Finset.sum_insert hnotmem]
            have hrest : (∑ j ∈ Finset.univ.filter (fun j : Fin i_cur.val => j.val < k),
                u' ⟨j.val, lt_trans j.isLt i_cur.isLt⟩ * A i_cur j) = prev_sum := by
              apply Finset.sum_congr rfl; intro j hj
              rw [Finset.mem_filter] at hj
              have hne : (⟨j.val, lt_trans j.isLt i_cur.isLt⟩ : Fin D) ≠ j_cur :=
                fun h => by have := congrArg Fin.val h; dsimp [j_cur] at this; omega
              simp [u', hne]
            have hdiag : A i_cur ⟨k, hk_lt_icur⟩ = y := by
              have h1 := hA_diag i_cur hi_cur_pos
              simpa [i_cur] using h1
            have hhead : u' ⟨k, lt_trans hk_lt_icur i_cur.isLt⟩ * A i_cur ⟨k, hk_lt_icur⟩ =
                rhs i_cur - prev_sum := by
              have hjeq : (⟨k, lt_trans hk_lt_icur i_cur.isLt⟩ : Fin D) = j_cur := rfl
              rw [hjeq, hdiag]; simp only [u', ↓reduceIte, val]
              rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
            rw [hrest, hhead]; ring
          · have hsum_eq : (∑ j : Fin i.val, u' ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) =
                (∑ j : Fin i.val, u ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) := by
              apply Finset.sum_congr rfl; intro j _
              have hne : (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin D) ≠ j_cur :=
                fun h => by have := congrArg Fin.val h; dsimp [j_cur] at this; have := j.isLt; omega
              simp [u', hne]
            rw [hsum_eq]; exact hu_eq i hi (by omega)
      · exact ⟨u, hu_o, fun i hi hle => hu_eq i hi (by omega)⟩

/-- **Master Finite-Step Target-Perturbation Theorem for Arbitrary `UT_{D+1}` Towers (`triNilpTower_perturb_targets`):**
Given ANY solution `(w_0, Z)` to `TriNilpTower p D (w_0 * y) A c_0` (super-diagonal `y` of depth `d`,
all entries of depth `≤ d`), and ANY target perturbation `Δc` of pole depth `B < d` (`1 ≤ d - B`):
there exist `η ∈ 𝔪^1` (with `v(η) ≥ 2 d - B`) and `Δz : Fin D → K p` (with `v(Δz_i) ≥ d - B ≥ 1`)
such that `(w_0 + η, Z + Δz)` solves `TriNilpTower p D ((w_0 + η) * y) A (c_0 + Δc)`! -/
theorem triNilpTower_perturb_targets {D : ℕ} (hD : 1 ≤ D)
    {y w_0 : K p} {d B : ℕ} (hy : y ≠ 0) (hyo : y.orderTop = wt (-(d : ℤ)))
    (hBd : B < d)
    {A : (i : Fin D) → Fin i.val → K p}
    (hA_diag : ∀ (i : Fin D) (hi : 0 < i.val), A i ⟨i.val - 1, by omega⟩ = y)
    (hA_ord : ∀ (i : Fin D) (j : Fin i.val), wt (-(d : ℤ)) ≤ (A i j).orderTop)
    {c_0 Δc : Fin D → K p}
    (hΔc : ∀ i : Fin D, 0 < i.val → wt (-(B : ℤ)) ≤ (Δc i).orderTop)
    {Z : Fin D → K p}
    (hZ0 : wp p (Z ⟨0, by omega⟩) = w_0 * y)
    (hZs : ∀ i : Fin D, 0 < i.val →
      wp p (Z i) = (∑ j : Fin i.val, Z ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) + c_0 i) :
    ∃ (η : K p) (Δz : Fin D → K p),
      wt (2 * (d : ℤ) - (B : ℤ)) ≤ η.orderTop ∧
      (∀ i : Fin D, wt ((d : ℤ) - (B : ℤ)) ≤ (Δz i).orderTop) ∧
      wp p (Z ⟨0, by omega⟩ + Δz ⟨0, by omega⟩) = (w_0 + η) * y ∧
      ∀ i : Fin D, 0 < i.val →
        wp p (Z i + Δz i) =
          (∑ j : Fin i.val, (Z ⟨j.val, lt_trans j.isLt i.isLt⟩ + Δz ⟨j.val, lt_trans j.isLt i.isLt⟩) * A i j) +
          (c_0 i + Δc i) := by
  have hyinv : y⁻¹.orderTop = wt (d : ℤ) := by
    rw [orderTop_inv_eq hy, (order_eq_of_orderTop_eq_wt hyo).2, neg_neg]
  -- Step 1: Finite `(D - 1)`-step additive fixed-point iteration `(δ, e)`
  have hiter : ∀ m : ℕ, ∃ δ e : Fin D → K p,
      (∀ j : Fin D, wt ((d : ℤ) - (B : ℤ)) ≤ (δ j).orderTop) ∧
      (∀ j : Fin D, wt (((m + 1 : ℕ) : ℤ) * (d : ℤ) - (B : ℤ)) ≤ (e j).orderTop) ∧
      ∀ i : Fin D, 0 < i.val →
        (∑ j : Fin i.val, δ ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) + Δc i = wp p (δ i) - wp p (e i) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨u, hu_o, hu_eq⟩ := exists_solveLower hy hyo hA_diag hA_ord (fun i => -Δc i)
        (V := -(B : ℤ)) (fun i hi => by rw [HahnSeries.orderTop_neg]; exact hΔc i hi)
      refine ⟨u, u, ?_, ?_, fun i hi => ?_⟩
      · intro j; exact (wt_le_wt.mpr (by omega)).trans (hu_o j)
      · intro j; exact (wt_le_wt.mpr (by push_cast; omega)).trans (hu_o j)
      · rw [hu_eq i hi]; ring
    | succ m ih =>
      obtain ⟨δ, e, hδ_o, he_o, hrel⟩ := ih
      have hV_nn : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * (d : ℤ) - (B : ℤ) := by
        have h1 : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos m
        have hd_ge : (B : ℤ) + 1 ≤ (d : ℤ) := by omega
        nlinarith
      obtain ⟨e', he'_o, he'_eq⟩ := exists_solveLower hy hyo hA_diag hA_ord (fun i => wp p (e i))
        (V := ((m + 1 : ℕ) : ℤ) * (d : ℤ) - (B : ℤ))
        (fun i _ => wt_le_orderTop_wp_of_nonneg hV_nn (he_o i))
      refine ⟨fun j => δ j + e' j, e', ?_, ?_, fun i hi => ?_⟩
      · intro j
        refine wt_le_orderTop_add_same (hδ_o j) ?_
        exact (wt_le_wt.mpr (by linarith)).trans (he'_o j)
      · intro j
        exact (wt_le_wt.mpr (by push_cast; ring_nf; omega)).trans (he'_o j)
      · have hsum : (∑ j : Fin i.val, (δ ⟨j.val, lt_trans j.isLt i.isLt⟩ + e' ⟨j.val, lt_trans j.isLt i.isLt⟩) * A i j) =
            (∑ j : Fin i.val, δ ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) +
            (∑ j : Fin i.val, e' ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hsum, add_right_comm, hrel i hi, he'_eq i hi, wp_add]; ring
  obtain ⟨δ, e, hδ_o, he_o, hrel⟩ := hiter (D - 1)
  have hD_cast : (((D - 1 + 1 : ℕ) : ℤ) * (d : ℤ) - (B : ℤ)) = (D : ℤ) * (d : ℤ) - (B : ℤ) := by
    rw [show D - 1 + 1 = D by omega]
  have he_D : ∀ j : Fin D, wt ((D : ℤ) * (d : ℤ) - (B : ℤ)) ≤ (e j).orderTop := by
    intro j; rw [← hD_cast]; exact he_o j
  have hwpe_D : ∀ j : Fin D, wt ((D : ℤ) * (d : ℤ) - (B : ℤ)) ≤ (wp p (e j)).orderTop := by
    intro j
    have hnn : (0 : ℤ) ≤ (D : ℤ) * (d : ℤ) - (B : ℤ) := by
      have hDz : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
      have hdz : (B : ℤ) + 1 ≤ (d : ℤ) := by omega
      nlinarith
    exact wt_le_orderTop_wp_of_nonneg hnn (he_D j)
  -- Step 2: Forward `𝔪`-root correction `ρ` with `ρ 0 = 0` and `v(ρ i) ≥ (D - i) * d - B ≥ d - B ≥ 1`
  have hrho : ∀ k : ℕ, k ≤ D → ∃ ρ : Fin D → K p,
      ρ ⟨0, by omega⟩ = 0 ∧
      (∀ i : Fin D, i.val < k → wt (((D - i.val : ℕ) : ℤ) * (d : ℤ) - (B : ℤ)) ≤ (ρ i).orderTop) ∧
      (∀ i : Fin D, 0 < i.val → i.val < k →
        wp p (ρ i) = -wp p (e i) + ∑ j : Fin i.val, ρ ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => 0, rfl, fun i hi => by omega, fun i _ hi => by omega⟩
    | succ k ih =>
      intro hkD
      obtain ⟨ρ, hρ0, hρ_o, hρ_eq⟩ := ih (Nat.le_of_succ_le hkD)
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨ρ, hρ0, fun i hi => ?_, fun i hi hlt => by omega⟩
        have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this, hρ0, HahnSeries.orderTop_zero]; exact le_top
      · set i_cur : Fin D := ⟨k, hkD⟩
        set M : ℕ := (D - k) * d - B
        have hM_ge1 : 1 ≤ M := by
          have h1 : 1 ≤ D - k := by omega
          have h2 : d ≤ (D - k) * d := Nat.le_mul_of_pos_left d h1
          dsimp only [M]; omega
        have hM_cast : (M : ℤ) = ((D - k : ℕ) : ℤ) * (d : ℤ) - (B : ℤ) := by
          have h1 : 1 ≤ D - k := by omega
          have h2 : B ≤ (D - k) * d := by
            have : d ≤ (D - k) * d := Nat.le_mul_of_pos_left d h1
            omega
          dsimp only [M]; zify [h2]
        set r_cur : K p := -wp p (e i_cur) +
            ∑ j : Fin i_cur.val, ρ ⟨j.val, lt_trans j.isLt i_cur.isLt⟩ * A i_cur j
        have hr_m : r_cur ∈ m_ideal p M := by
          change wt (M : ℤ) ≤ r_cur.orderTop; rw [hM_cast]
          refine wt_le_orderTop_add_same ?_ ?_
          · rw [HahnSeries.orderTop_neg]
            have hle : ((D - k : ℕ) : ℤ) * (d : ℤ) ≤ (D : ℤ) * (d : ℤ) := by
              have : (D - k : ℕ) ≤ D := Nat.sub_le D k
              exact_mod_cast Nat.mul_le_mul_right d this
            exact (wt_le_wt.mpr (by omega)).trans (hwpe_D i_cur)
          · apply wt_le_orderTop_finset_sum
            intro j _
            have hjlt : j.val < k := j.isLt
            have h1 := wt_le_orderTop_mul (hρ_o ⟨j.val, lt_trans j.isLt i_cur.isLt⟩ hjlt) (hA_ord i_cur j)
            refine (wt_le_wt.mpr ?_).trans h1
            have hle : (D - k) + 1 ≤ D - j.val := by omega
            have hmul_le : ((D - k : ℕ) : ℤ) * (d : ℤ) + (d : ℤ) ≤ ((D - j.val : ℕ) : ℤ) * (d : ℤ) := by
              have : ((D - k) + 1) * d ≤ (D - j.val) * d := Nat.mul_le_mul_right d hle
              push_cast [Nat.add_mul, one_mul] at this; exact_mod_cast this
            linarith
        obtain ⟨val, hval_wp, hval_m⟩ := exists_wp_root_of_mem_m hM_ge1 hr_m
        set ρ' : Fin D → K p := fun i => if i = i_cur then val else ρ i
        refine ⟨ρ', ?_, fun i hi => ?_, fun i hi hlt => ?_⟩
        · have hne0 : (⟨0, by omega⟩ : Fin D) ≠ i_cur := fun h => by have := congrArg Fin.val h; dsimp [i_cur] at this; omega
          simpa [ρ', hne0] using hρ0
        · by_cases heq : i = i_cur
          · subst heq
            change wt (M : ℤ) ≤ val.orderTop at hval_m
            rw [hM_cast] at hval_m
            simpa [ρ', i_cur] using hval_m
          · have : i.val < k := by have : i.val ≠ k := fun h => heq (Fin.ext h); omega
            simpa [ρ', heq] using hρ_o i this
        · by_cases heq : i = i_cur
          · subst heq
            have hsum_eq : (∑ j : Fin i_cur.val, ρ' ⟨j.val, lt_trans j.isLt i_cur.isLt⟩ * A i_cur j) =
                (∑ j : Fin i_cur.val, ρ ⟨j.val, lt_trans j.isLt i_cur.isLt⟩ * A i_cur j) := by
              apply Finset.sum_congr rfl; intro j _
              have hne : (⟨j.val, lt_trans j.isLt i_cur.isLt⟩ : Fin D) ≠ i_cur :=
                fun h => by have := congrArg Fin.val h; dsimp [i_cur] at this; have := j.isLt; omega
              simp [ρ', hne]
            rw [hsum_eq]; simpa [ρ'] using hval_wp
          · have hilt : i.val < k := by have : i.val ≠ k := fun h => heq (Fin.ext h); omega
            have hsum_eq : (∑ j : Fin i.val, ρ' ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) =
                (∑ j : Fin i.val, ρ ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) := by
              apply Finset.sum_congr rfl; intro j _
              have hne : (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin D) ≠ i_cur :=
                fun h => by have := congrArg Fin.val h; dsimp [i_cur] at this; have := j.isLt; omega
              simp [ρ', hne]
            rw [hsum_eq]; simpa [ρ', heq] using hρ_eq i hi hilt
  obtain ⟨ρ, hρ0, hρ_o, hρ_eq⟩ := hrho D le_rfl
  set η : K p := y⁻¹ * wp p (δ ⟨0, by omega⟩)
  set Δz : Fin D → K p := fun i => δ i + ρ i
  refine ⟨η, Δz, ?_, ?_, ?_, ?_⟩
  · dsimp only [η]
    have hwp0 := wt_le_orderTop_wp_of_nonneg (by omega : (0 : ℤ) ≤ (d : ℤ) - (B : ℤ)) (hδ_o ⟨0, by omega⟩)
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv.ge hwp0)
  · intro i
    refine wt_le_orderTop_add_same (hδ_o i) ?_
    have h1 := hρ_o i i.isLt
    have hle : (d : ℤ) ≤ ((D - i.val : ℕ) : ℤ) * (d : ℤ) := by
      have : 1 ≤ D - i.val := by omega
      exact_mod_cast Nat.le_mul_of_pos_left d this
    exact (wt_le_wt.mpr (by omega)).trans h1
  · dsimp only [Δz, η]; rw [hρ0, add_zero, wp_add, hZ0, add_mul, mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  · intro i hi
    dsimp only [Δz]
    rw [wp_add, wp_add, hZs i hi, hρ_eq i hi i.isLt]
    have hsum : (∑ j : Fin i.val, (Z ⟨j.val, lt_trans j.isLt i.isLt⟩ +
        (δ ⟨j.val, lt_trans j.isLt i.isLt⟩ + ρ ⟨j.val, lt_trans j.isLt i.isLt⟩)) * A i j) =
        (∑ j : Fin i.val, Z ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) +
        (∑ j : Fin i.val, δ ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) +
        (∑ j : Fin i.val, ρ ⟨j.val, lt_trans j.isLt i.isLt⟩ * A i j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum]
    have hr := hrel i hi
    linear_combination -hr

/-- **Unified Parametric `UT_{D+1}` Homogeneous Tower Builder:**
Builds a homogeneous depth-`D` `UT_{D+1}` solution `(w_D, Z)` at level `L = 3 + D * s` from ANY base
`w_base` at level `3` satisfying `v(w_base) = -(r_rec - 1/p²) d_base` whenever `r_rec + 1 ≤ M`
and `M + 1 < p ^ s` (`2 ≤ M`), keeping total perturbation from `w_base ^ (p ^ (D * s))` inside `𝔪^1`! -/
private lemma triNilpTower_homogeneous_builder {D r_rec M s : ℕ}
    (hr : 2 ≤ r_rec) (hM_ge : r_rec ≤ M) (hMs : M + 1 < p ^ s)
    {y₀ w_base : K p} {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0) (hord₀ : y₀.order = -(d₀ : ℤ))
    (hw_base_o : w_base.orderTop = wt (-(((r_rec : ℤ) * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))))
    (A₀ : (i : Fin D) → Fin i.val → K p)
    (hA₀_diag : ∀ (i : Fin D) (hi : 0 < i.val), A₀ i ⟨i.val - 1, by omega⟩ = y₀)
    (hA₀_ord : ∀ (i : Fin D) (j : Fin i.val), wt (-(d₀ : ℤ)) ≤ (A₀ i j).orderTop) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D),
      let L : ℕ := 3 + k * s
      let y_k : K p := y₀ ^ (p ^ L)
      let d_k : ℕ := p ^ L * d₀
      ∃ (w_k : K p) (η_tot : K p) (Z : Fin k → K p),
        w_k = w_base ^ (p ^ (k * s)) + η_tot ∧
        η_tot ∈ m_ideal p 1 ∧
        (∀ j : Fin k, wt (-((M : ℤ) * (d_k : ℤ))) ≤ (Z j).orderTop) ∧
        wp p (Z ⟨0, by omega⟩) = w_k * y_k ∧
        ∀ i : Fin k, 0 < i.val →
          wp p (Z i) = ∑ j : Fin i.val,
            Z ⟨j.val, lt_trans j.isLt i.isLt⟩ * (A₀ ⟨i.val, lt_of_lt_of_le i.isLt hkD⟩ j) ^ (p ^ L) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀
  have hs_pos : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    subst this; simp at hMs
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k ih =>
    intro hk1 hkD
    by_cases hk0 : k = 0
    · subst hk0
      dsimp only; simp only [zero_add, one_mul]
      set y_r : K p := y₀ ^ (p ^ 3)
      set y_1 : K p := y₀ ^ (p ^ (3 + s))
      have hy_r_ne : y_r ≠ 0 := pow_ne_zero _ hy₀
      have hy_1_ne : y_1 ≠ 0 := pow_ne_zero _ hy₀
      have hy_1_from_r : y_1 = y_r ^ (p ^ s) := by dsimp only [y_1, y_r]; rw [← pow_mul, ← pow_add]
      have hy_r_o : y_r.orderTop = wt (-(((p ^ 3 : ℕ) : ℤ) * (d₀ : ℤ))) := by
        dsimp only [y_r]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
      have hy_1_o : y_1.orderTop = wt (-(((p ^ (3 + s) : ℕ) : ℤ) * (d₀ : ℤ))) := by
        dsimp only [y_1]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
      set A_r : K p := w_base * y_r
      have hAr_o : A_r.orderTop = wt (-((((r_rec : ℤ) + 1) * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))) := by
        dsimp only [A_r]; rw [HahnSeries.orderTop_mul, hw_base_o, hy_r_o, ← wt_add]; congr 1; ring
      set η₁ : K p := -(y_1⁻¹ * A_r)
      have hη₁_m1 : η₁ ∈ m_ideal p 1 := by
        change wt 1 ≤ η₁.orderTop; dsimp only [η₁]; rw [HahnSeries.orderTop_neg]
        have hy1_inv : y_1⁻¹.orderTop = wt (((p ^ (3 + s) : ℕ) : ℤ) * (d₀ : ℤ)) := by
          rw [orderTop_inv_eq hy_1_ne, (order_eq_of_orderTop_eq_wt hy_1_o).2, neg_neg]
        have hmul := wt_le_orderTop_mul hy1_inv.ge hAr_o.ge
        refine (wt_le_wt.mpr ?_).trans hmul
        have h1 : (r_rec : ℤ) + 1 ≤ ((p ^ s : ℕ) : ℤ) - 1 := by omega
        have hp3 : (1 : ℤ) ≤ ((p ^ 3 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow 3 p hp
        have hmul1 : ((p ^ 3 : ℕ) : ℤ) ≤ (((p ^ s : ℕ) : ℤ) - ((r_rec : ℤ) + 1)) * ((p ^ 3 : ℕ) : ℤ) := by nlinarith
        have heq : ((p ^ (3 + s) : ℕ) : ℤ) * (d₀ : ℤ) + -((((r_rec : ℤ) + 1) * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ)) =
            ((((p ^ s : ℕ) : ℤ) - ((r_rec : ℤ) + 1)) * ((p ^ 3 : ℕ) : ℤ) + (p : ℤ)) * (d₀ : ℤ) := by
          push_cast [pow_add]; ring
        rw [heq]; nlinarith
      set w₁ : K p := w_base ^ (p ^ s) + η₁
      set z₀ : K p := ∑ j ∈ Finset.range s, A_r ^ (p ^ j)
      have hz₀_wp : wp p z₀ = w₁ * y_1 := by
        dsimp only [z₀, w₁, η₁]
        rw [wp_telescoping_pow, add_mul, neg_mul, mul_comm y_1⁻¹, mul_assoc, inv_mul_cancel₀ hy_1_ne,
          mul_one, hy_1_from_r, ← mul_pow]
        dsimp only [A_r]; rw [sub_eq_add_neg]
      have hz₀_o : wt (-((M : ℤ) * ((p ^ (3 + s) * d₀ : ℕ) : ℤ))) ≤ z₀.orderTop := by
        apply wt_le_orderTop_finset_sum
        intro j hj; rw [Finset.mem_range] at hj
        have hpow := wt_le_orderTop_pow (p ^ j) hAr_o.ge
        refine (wt_le_wt.mpr ?_).trans hpow
        have hle1 : ((p ^ j : ℕ) : ℤ) ≤ ((p ^ (s - 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_right hp (by omega)
        have hAr_pos : (0 : ℤ) ≤ ((r_rec : ℤ) + 1) * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ) := by
          have : (p : ℤ) ≤ ((p ^ 3 : ℕ) : ℤ) := by
            exact_mod_cast (calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ 3 := Nat.pow_le_pow_right hp (by omega))
          nlinarith
        have hps_eq : ((p ^ (3 + s) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (s - 1) : ℕ) : ℤ) * ((p ^ 3 : ℕ) : ℤ) := by
          have : 3 + s = (s - 1 + 1) + 3 := by omega
          rw [this, pow_add, pow_succ]; push_cast; ring
        have hstep1 : ((p ^ j : ℕ) : ℤ) * (((r_rec : ℤ) + 1) * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) ≤
            ((p ^ (s - 1) : ℕ) : ℤ) * (((r_rec : ℤ) + 1) * ((p ^ 3 : ℕ) : ℤ)) := by
          have hnn : (0 : ℤ) ≤ ((p ^ (s - 1) : ℕ) : ℤ) := by positivity
          have hnn2 : (0 : ℤ) ≤ ((p ^ j : ℕ) : ℤ) := by positivity
          nlinarith
        have hstep2 : ((p ^ (s - 1) : ℕ) : ℤ) * (((r_rec : ℤ) + 1) * ((p ^ 3 : ℕ) : ℤ)) ≤
            (M : ℤ) * ((p : ℤ) * ((p ^ (s - 1) : ℕ) : ℤ) * ((p ^ 3 : ℕ) : ℤ)) := by
          have h1 : (r_rec : ℤ) + 1 ≤ (M : ℤ) * (p : ℤ) := by nlinarith
          have hnn : (0 : ℤ) ≤ ((p ^ (s - 1) : ℕ) : ℤ) * ((p ^ 3 : ℕ) : ℤ) := by positivity
          nlinarith
        have hstep3 : ((p ^ j : ℕ) : ℤ) * (((r_rec : ℤ) + 1) * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) ≤
            (M : ℤ) * ((p : ℤ) * ((p ^ (s - 1) : ℕ) : ℤ) * ((p ^ 3 : ℕ) : ℤ)) :=
          le_trans hstep1 hstep2
        rw [Nat.cast_mul, hps_eq]; nlinarith only [hstep3, hdz]
      exact ⟨w₁, η₁, fun _ => z₀, rfl, hη₁_m1, fun _ => hz₀_o, hz₀_wp, fun i hi => by omega⟩
    · -- Inductive step `k → k + 1` (`1 ≤ k`)
      obtain ⟨w_k, η_k, Z_k, hw_k_eq, hη_k_m1, hZk_o, hZk0, hZks⟩ := ih (by omega) (by omega)
      dsimp only at hw_k_eq hZk_o hZk0 hZks ⊢
      set L : ℕ := 3 + k * s
      set L' : ℕ := 3 + (k + 1) * s
      have hL'_eq : L' = L + s := by dsimp only [L, L']; ring
      set y_k : K p := y₀ ^ (p ^ L)
      set y_k' : K p := y₀ ^ (p ^ L')
      set d_k : ℕ := p ^ L * d₀
      set d_k' : ℕ := p ^ L' * d₀
      have hy_k'_ne : y_k' ≠ 0 := pow_ne_zero _ hy₀
      have hy_k'_from_k : y_k' = y_k ^ (p ^ s) := by dsimp only [y_k', y_k]; rw [hL'_eq, pow_add, pow_mul]
      have hy_k'_o : y_k'.orderTop = wt (-(d_k' : ℤ)) := by
        dsimp only [y_k', d_k']; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; push_cast; congr 1; ring
      have hd_k'_eq : d_k' = p ^ s * d_k := by
        dsimp only [d_k', d_k]; rw [hL'_eq, pow_add]; ring
      -- Remainder `R_k` of new row `k` at level `L`
      set R_k : K p := ∑ j : Fin k, Z_k j * (A₀ ⟨k, by omega⟩ j) ^ (p ^ L)
      have hRk_o : wt (-(((M + 1 : ℕ) : ℤ) * (d_k : ℤ))) ≤ R_k.orderTop := by
        apply wt_le_orderTop_finset_sum
        intro j _
        have hA_o : wt (-(d_k : ℤ)) ≤ ((A₀ ⟨k, by omega⟩ j) ^ (p ^ L)).orderTop := by
          have h1 := wt_le_orderTop_pow (p ^ L) (hA₀_ord ⟨k, by omega⟩ j)
          exact (wt_le_wt.mpr (by dsimp only [d_k]; push_cast; ring_nf; rfl)).trans h1
        exact (wt_le_wt.mpr (by push_cast; ring_nf; rfl)).trans (wt_le_orderTop_mul (hZk_o j) hA_o)
      -- Lifted `(k + 1)`-layer solution with initial target `c_0 = (0, ..., 0, -R_k)`!
      set Z_lift : Fin (k + 1) → K p := fun i =>
        if hi : i.val < k then (Z_k ⟨i.val, hi⟩) ^ (p ^ s) else ∑ j ∈ Finset.range s, R_k ^ (p ^ j)
      set c_0 : Fin (k + 1) → K p := fun i => if i.val = k then -R_k else 0
      set Δc : Fin (k + 1) → K p := fun i => if i.val = k then R_k else 0
      set A_k' : (i : Fin (k + 1)) → Fin i.val → K p :=
        fun i j => (A₀ ⟨i.val, lt_of_lt_of_le i.isLt hkD⟩ j) ^ (p ^ L')
      have hA_diag' : ∀ (i : Fin (k + 1)) (hi : 0 < i.val), A_k' i ⟨i.val - 1, by omega⟩ = y_k' := by
        intro i hi; dsimp only [A_k', y_k']; rw [hA₀_diag ⟨i.val, lt_of_lt_of_le i.isLt hkD⟩ hi]
      have hA_ord' : ∀ (i : Fin (k + 1)) (j : Fin i.val), wt (-(d_k' : ℤ)) ≤ (A_k' i j).orderTop := by
        intro i j; dsimp only [A_k', d_k']
        exact (wt_le_wt.mpr (le_of_eq (by push_cast; ring))).trans
          (wt_le_orderTop_pow (p ^ L') (hA₀_ord ⟨i.val, lt_of_lt_of_le i.isLt hkD⟩ j))
      have hZlift0 : wp p (Z_lift ⟨0, by omega⟩) = w_k ^ (p ^ s) * y_k' := by
        dsimp only [Z_lift]; rw [dite_eq_left (by omega : 0 < k), wp_frob_pow, hZk0, hy_k'_from_k, mul_pow]
      have hZlifts : ∀ i : Fin (k + 1), 0 < i.val →
          wp p (Z_lift i) = (∑ j : Fin i.val, Z_lift ⟨j.val, lt_trans j.isLt i.isLt⟩ * A_k' i j) + c_0 i := by
        intro i hi
        by_cases hik : i.val < k
        · dsimp only [Z_lift, c_0]
          rw [dite_eq_left hik, ite_eq_right (by omega : i.val ≠ k), add_zero, wp_frob_pow, hZks ⟨i.val, hik⟩ hi,
            frob_pow_finset_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [dite_eq_left (lt_trans j.isLt hik), mul_pow]; dsimp only [A_k']
          rw [← pow_mul, ← pow_add, ← hL'_eq]
        · rcases i with ⟨iv, hiv⟩
          dsimp only at hik
          have hik_eq : iv = k := by omega
          subst iv
          dsimp only [Z_lift, c_0]
          rw [dite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl, wp_telescoping_pow]
          have hsum_eq : (∑ j : Fin k,
              (if h : j.val < k then Z_k ⟨j.val, h⟩ ^ p ^ s else ∑ r ∈ Finset.range s, R_k ^ p ^ r) *
                A_k' ⟨k, hiv⟩ j) = R_k ^ (p ^ s) := by
            dsimp only [R_k]; rw [frob_pow_finset_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [dite_eq_left j.isLt, mul_pow]; dsimp only [A_k']
            rw [← pow_mul, ← pow_add, ← hL'_eq]
          rw [hsum_eq, sub_eq_add_neg]
      set B_k : ℕ := (M + 1) * d_k
      have hBk_lt : B_k < d_k' := by
        rw [hd_k'_eq]; dsimp only [B_k]
        exact Nat.mul_lt_mul_of_pos_right hMs (Nat.mul_pos (Nat.pow_pos hp) hd₀)
      have hΔc_o : ∀ i : Fin (k + 1), 0 < i.val → wt (-(B_k : ℤ)) ≤ (Δc i).orderTop := by
        intro i _; dsimp only [Δc]
        split_ifs
        · simpa [B_k] using hRk_o
        · rw [HahnSeries.orderTop_zero]; exact le_top
      obtain ⟨η_step, Δz, hη_step_o, hΔz_o, hnew0, hnews⟩ :=
        triNilpTower_perturb_targets (by omega : 1 ≤ k + 1) hy_k'_ne hy_k'_o hBk_lt
          hA_diag' hA_ord' hΔc_o hZlift0 hZlifts
      have hη_step_m1 : η_step ∈ m_ideal p 1 := by
        change wt 1 ≤ η_step.orderTop
        exact (wt_le_wt.mpr (by omega)).trans hη_step_o
      have hΔz_m1 : ∀ i : Fin (k + 1), Δz i ∈ m_ideal p 1 := fun i =>
        (wt_le_wt.mpr (by omega)).trans (hΔz_o i)
      set η_tot' : K p := η_k ^ (p ^ s) + η_step
      have hη_tot'_m1 : η_tot' ∈ m_ideal p 1 := by
        refine add_mem_m_ideal ?_ hη_step_m1
        change wt 1 ≤ (η_k ^ (p ^ s)).orderTop
        have hps1 : (1 : ℤ) ≤ ((p ^ s : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow s p hp
        exact (wt_le_wt.mpr (by simp only [Nat.cast_one, mul_one]; linarith)).trans (wt_le_orderTop_pow (p ^ s) hη_k_m1)
      refine ⟨w_k ^ (p ^ s) + η_step, η_tot', fun i => Z_lift i + Δz i, ?_, hη_tot'_m1, ?_, hnew0, ?_⟩
      · rw [hw_k_eq, frob_pow_add, ← pow_mul, ← pow_add, show k * s + s = (k + 1) * s by ring]; dsimp only [η_tot']; ring
      · intro i
        refine wt_le_orderTop_add_same ?_ ((wt_le_wt.mpr (by
          have hnn : (0 : ℤ) ≤ (M : ℤ) * (d_k' : ℤ) := by positivity
          simp only [Nat.cast_one]; linarith)).trans (hΔz_m1 i))
        dsimp only [Z_lift]
        split_ifs with hik
        · have h1 := wt_le_orderTop_pow (p ^ s) (hZk_o ⟨i.val, hik⟩)
          exact (wt_le_wt.mpr (by rw [hd_k'_eq]; push_cast; ring_nf; rfl)).trans h1
        · apply wt_le_orderTop_finset_sum
          intro j hj; rw [Finset.mem_range] at hj
          have h1 := wt_le_orderTop_pow (p ^ j) hRk_o
          refine (wt_le_wt.mpr ?_).trans h1
          have hle1 : ((p ^ j : ℕ) : ℤ) ≤ ((p ^ (s - 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_right hp (by omega)
          have hps_eq : ((p ^ s : ℕ) : ℤ) = (p : ℤ) * ((p ^ (s - 1) : ℕ) : ℤ) := by
            have : s = s - 1 + 1 := by omega
            conv_lhs => rw [this, pow_succ]
            push_cast; ring
          have hstep1 : ((p ^ j : ℕ) : ℤ) * ((M + 1 : ℕ) : ℤ) ≤ ((p ^ (s - 1) : ℕ) : ℤ) * ((M + 1 : ℕ) : ℤ) := by
            have : (0 : ℤ) ≤ ((M + 1 : ℕ) : ℤ) := by positivity
            nlinarith
          have hstep2 : ((M + 1 : ℕ) : ℤ) ≤ (M : ℤ) * (p : ℤ) := by
            have : (2 : ℤ) ≤ (M : ℤ) := by omega
            push_cast; nlinarith
          have hdk_nn : (0 : ℤ) ≤ (d_k : ℤ) := by positivity
          have hps1_nn : (0 : ℤ) ≤ ((p ^ (s - 1) : ℕ) : ℤ) := by positivity
          have hstep3 : ((p ^ j : ℕ) : ℤ) * ((M + 1 : ℕ) : ℤ) ≤ (M : ℤ) * (p : ℤ) * ((p ^ (s - 1) : ℕ) : ℤ) := by
            nlinarith only [hstep1, hstep2, hps1_nn]
          rw [hd_k'_eq, Nat.cast_mul, hps_eq]; nlinarith only [hstep3, hdk_nn]
      · intro i hi
        have hstep := hnews i hi
        have hc_cancel : c_0 i + Δc i = 0 := by dsimp only [c_0, Δc]; split_ifs <;> ring
        rw [hc_cancel, add_zero] at hstep
        exact hstep

/-- **Flagship Arbitrary Depth-`D` `UT_{D+1}` Moving-Multiplier Decoupling on `K^{p^{2 D + 3}} \ 𝒪` (`triNilpTower_twoscale_decoupling`):**
Seals Caveat (ii) of Theorem 4.2 unconditionally for **ALL primes `p ≥ 2`**, **ALL depths `D ≥ 1`**,
**ALL `y = y₀ ^ (p ^ (2 * D + 3)) ∈ K^{p^{2 D + 3}} \ 𝒪`** (`y₀.order = -d₀`, `d₀ ≥ 1`),
**ALL Frobenius-lifted upper-triangular matrices `A₀` with super-diagonal `y₀` and entries of depth `≤ d₀`**,
and **ALL arbitrary targets `c : Fin D → K p`, `c_rec : K p`** of pole depth `≤ B < p * d₀`:
a **SINGLE** witness `w ≠ 0` simultaneously solves:
1. The FULL depth-`D` cross-coupled `UT_{D+1}` tower `TriNilpTower p D (w * y) (A₀ ^ (p ^ (2 * D + 3))) c`,
2. The reciprocal Heisenberg equation `Heis p (w⁻¹ * y) y c_rec`,
3. The reciprocal self-coupled Heisenberg equation `Heis p (w⁻¹ * y) (w⁻¹ * y) 0` (and for `D ≥ 2`, the full
   depth-`D` reciprocal self-coupled chain `NilpChain p D (fun _ => w⁻¹ * y) (fun _ => 0)`)! -/
theorem triNilpTower_twoscale_decoupling {D : ℕ} (hD : 1 ≤ D)
    {y₀ : K p} {d₀ B : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0) (hord₀ : y₀.order = -(d₀ : ℤ))
    (A₀ : (i : Fin D) → Fin i.val → K p)
    (hA₀_diag : ∀ (i : Fin D) (hi : 0 < i.val), A₀ i ⟨i.val - 1, by omega⟩ = y₀)
    (hA₀_ord : ∀ (i : Fin D) (j : Fin i.val), wt (-(d₀ : ℤ)) ≤ (A₀ i j).orderTop)
    {c : Fin D → K p} {c_rec : K p} (hB : B < p * d₀)
    (hc : ∀ i : Fin D, 0 < i.val → wt (-(B : ℤ)) ≤ (c i).orderTop)
    (hc_rec : wt (-(B : ℤ)) ≤ c_rec.orderTop) :
    let N : ℕ := 2 * D + 3
    let y : K p := y₀ ^ (p ^ N)
    ∃ w : K p, w ≠ 0 ∧
      TriNilpTower p D (w * y) (fun i j => (A₀ i j) ^ (p ^ N)) c ∧
      Heis p (w⁻¹ * y) y c_rec ∧
      Heis p (w⁻¹ * y) (w⁻¹ * y) 0 := by
  dsimp only
  have hp : 0 < p := prime_pos (p := p)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀
  have hBz : (B : ℤ) < (p : ℤ) * (d₀ : ℤ) := by exact_mod_cast hB
  set N : ℕ := 2 * D + 3
  have hN_eq : 3 + D * 2 = N := by dsimp only [N]; ring
  set y_r : K p := y₀ ^ (p ^ 3)
  set y : K p := y₀ ^ (p ^ N)
  have hy_r_ne : y_r ≠ 0 := pow_ne_zero _ hy₀
  have hy_ne : y ≠ 0 := pow_ne_zero _ hy₀
  have hy_from_r : y = y_r ^ (p ^ (2 * D)) := by
    dsimp only [y, y_r, N]; rw [← pow_mul, ← pow_add, show 3 + 2 * D = 2 * D + 3 by omega]
  have hy_r_o : y_r.orderTop = wt (-(((p ^ 3 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_r]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hy_o : y.orderTop = wt (-(((p ^ N : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  -- Base reciprocal witness at `r = 3`: `w_base = y_r^2 * S_r⁻¹` (`α = 2 - 1/p²`)
  set S_r : K p := wp p (HahnSeries.single (-(d₀ : ℤ)) 1) + c_rec
  have hwp_d0_o : (wp p (HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p))).orderTop = wt (-((p : ℤ) * (d₀ : ℤ))) := by
    rw [wp_single_eq, mul_neg]
    apply orderTop_sub_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
    rw [orderTop_single_wt one_ne_zero, wt_le_wt]; nlinarith
  have hSr_o : S_r.orderTop = wt (-((p : ℤ) * (d₀ : ℤ))) :=
    orderTop_add_eq_wt_of_lt hwp_d0_o ((wt_le_wt.mpr (by omega)).trans hc_rec)
  have hSr_ne : S_r ≠ 0 := (order_eq_of_orderTop_eq_wt hSr_o).1
  set w_base : K p := y_r ^ 2 * S_r⁻¹
  have hw_base_ne : w_base ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy_r_ne) (inv_ne_zero hSr_ne)
  have hw_base_o : w_base.orderTop = wt (-(((2 : ℤ) * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w_base]
    rw [HahnSeries.orderTop_mul, orderTop_pow_of_ne_zero hy_r_ne 2, (order_eq_of_orderTop_eq_wt hy_r_o).2,
      orderTop_inv_eq hSr_ne, (order_eq_of_orderTop_eq_wt hSr_o).2, ← wt_add]
    congr 1; ring
  -- Homogeneous `UT_{D+1}` solution at level `N = 2 * D + 3` (`r_rec = 2, M = 2, s = 2`, since `M + 1 = 3 < p^2` for all `p ≥ 2`)
  have hps2 : 3 < p ^ 2 := by nlinarith
  obtain ⟨w_hom, η_hom, Z_hom, hw_hom_eq, hη_hom_m1, _, hZhom0, hZhoms⟩ :=
    triNilpTower_homogeneous_builder (r_rec := 2) (M := 2) (s := 2) le_rfl (by omega) hps2
      hd₀ hy₀ hord₀ hw_base_o A₀ hA₀_diag hA₀_ord D hD le_rfl
  rw [hN_eq] at hZhom0 hZhoms
  -- Hit arbitrary targets `c` at the SAME level `N = 2 * D + 3` via `triNilpTower_perturb_targets`!
  set d : ℕ := p ^ N * d₀
  have hBd : B < d := by
    have h1 : p ≤ p ^ N := calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ N := Nat.pow_le_pow_right hp (by dsimp only [N]; omega)
    have h2 : p * d₀ ≤ p ^ N * d₀ := Nat.mul_le_mul_right d₀ h1
    dsimp only [d]; omega
  set A_N : (i : Fin D) → Fin i.val → K p := fun i j => (A₀ i j) ^ (p ^ N)
  have hA_diagN : ∀ (i : Fin D) (hi : 0 < i.val), A_N i ⟨i.val - 1, by omega⟩ = y := by
    intro i hi; dsimp only [A_N, y]; rw [hA₀_diag i hi]
  have hA_ordN : ∀ (i : Fin D) (j : Fin i.val), wt (-(d : ℤ)) ≤ (A_N i j).orderTop := by
    intro i j; dsimp only [A_N, d]
    exact (wt_le_wt.mpr (by push_cast; ring_nf; rfl)).trans (wt_le_orderTop_pow (p ^ N) (hA₀_ord i j))
  have hy_o' : y.orderTop = wt (-(d : ℤ)) := by dsimp only [d]; push_cast; exact hy_o
  obtain ⟨η_c, Δz, hη_c_o, _, hfin0, hfins⟩ :=
    triNilpTower_perturb_targets hD hy_ne hy_o' hBd hA_diagN hA_ordN (c_0 := fun _ => 0) hc
      hZhom0 (fun i hi => by simpa [A_N] using hZhoms i hi)
  have hη_c_m1 : η_c ∈ m_ideal p 1 := (wt_le_wt.mpr (by omega)).trans hη_c_o
  set w : K p := w_hom + η_c
  set w₀ : K p := w_base ^ (p ^ (2 * D))
  set η_tot : K p := η_hom + η_c
  have hw_eq : w = w₀ + η_tot := by
    dsimp only [w, w₀, η_tot]; rw [hw_hom_eq, mul_comm D 2]; ring
  have hη_tot_m1 : η_tot ∈ m_ideal p 1 := add_mem_m_ideal hη_hom_m1 hη_c_m1
  have hw₀_o : w₀.orderTop = wt (-((2 * ((p ^ N : ℕ) : ℤ) - ((p ^ (2 * D + 1) : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀]; rw [orderTop_pow_of_ne_zero hw_base_ne _, (order_eq_of_orderTop_eq_wt hw_base_o).2]
    congr 1; dsimp only [N]; push_cast [pow_add, pow_succ]; ring
  have hlt_w0 : -((2 * ((p ^ N : ℕ) : ℤ) - ((p ^ (2 * D + 1) : ℕ) : ℤ)) * (d₀ : ℤ)) < 1 := by
    have h1 : ((p ^ (2 * D + 1) : ℕ) : ℤ) ≤ ((p ^ N : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right hp (by dsimp only [N]; omega)
    have h2 : (1 : ℤ) ≤ ((p ^ N : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow N p hp
    nlinarith
  obtain ⟨hw_ne, hw_o, hinv_diff⟩ := orderTop_inv_sub_inv hw₀_o hη_tot_m1 hlt_w0
  rw [← hw_eq] at hw_ne hw_o hinv_diff
  refine ⟨w, hw_ne, ?_, ?_, ?_⟩
  · -- **(1) Full depth-`D` `UT_{D+1}` tower:**
    exact ⟨fun i => Z_hom i + Δz i, fun _ => hfin0, fun i hi => by simpa [A_N] using hfins i hi⟩
  · -- **(2) Reciprocal Heisenberg `Heis p (w⁻¹ * y) y c_rec`:**
    set A_val : ℕ := (p ^ N - p ^ (2 * D + 1)) * d₀
    have hp_sub_ge : 1 ≤ p ^ N - p ^ (2 * D + 1) := by
      have h1 : p ^ (2 * D + 1) * 4 ≤ p ^ (2 * D + 1) * p ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      have h2 : p ^ N = p ^ (2 * D + 1) * p ^ 2 := by dsimp only [N]; rw [← pow_add]
      have h3 : 1 ≤ p ^ (2 * D + 1) := Nat.one_le_pow _ p hp
      omega
    have hA_ge1 : 1 ≤ A_val := Nat.mul_pos hp_sub_ge hd₀
    have hA_cast : (A_val : ℤ) = (((p ^ N : ℕ) : ℤ) - ((p ^ (2 * D + 1) : ℕ) : ℤ)) * (d₀ : ℤ) := by
      have hle : p ^ (2 * D + 1) ≤ p ^ N := Nat.pow_le_pow_right hp (by dsimp only [N]; omega)
      dsimp only [A_val]; zify [hle]
    have hwinvy_m : w⁻¹ * y ∈ m_ideal p A_val := by
      change wt (A_val : ℤ) ≤ (w⁻¹ * y).orderTop
      rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw_ne, (order_eq_of_orderTop_eq_wt hw_o).2, hy_o, ← wt_add, hA_cast]
      exact wt_le_wt.mpr (by ring_nf; rfl)
    have hmargin : 1 ≤ (p : ℤ) * (A_val : ℤ) - (((p ^ N : ℕ) : ℤ) * (d₀ : ℤ)) := by
      rw [hA_cast]
      have heq : (p : ℤ) * ((((p ^ N : ℕ) : ℤ) - ((p ^ (2 * D + 1) : ℕ) : ℤ)) * (d₀ : ℤ)) - ((p ^ N : ℕ) : ℤ) * (d₀ : ℤ) =
          ((p : ℤ) ^ 2 - (p : ℤ) - 1) * ((p ^ (2 * D + 2) : ℕ) : ℤ) * (d₀ : ℤ) := by
        dsimp only [N]; push_cast [pow_add, pow_succ, sq]; ring
      rw [heq]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 - (p : ℤ) - 1 := by nlinarith
      have h2 : (1 : ℤ) ≤ ((p ^ (2 * D + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ p hp
      have h3 : (1 : ℤ) ≤ ((p : ℤ) ^ 2 - (p : ℤ) - 1) * ((p ^ (2 * D + 2) : ℕ) : ℤ) := by nlinarith
      nlinarith
    rw [heis_small_fst_linearize hA_ge1 hwinvy_m hy_o.ge hmargin]
    refine ⟨0, ?_⟩
    simp only [map_zero, zero_mul, add_zero]
    have hdiff_m1 : (w⁻¹ - w₀⁻¹) * y ^ 2 ∈ m_ideal p 1 := by
      change wt 1 ≤ _
      have hy2_o : (y ^ 2).orderTop = wt (-(2 * ((p ^ N : ℕ) : ℤ) * (d₀ : ℤ))) := by
        rw [orderTop_pow_of_ne_zero hy_ne 2, (order_eq_of_orderTop_eq_wt hy_o).2]; congr 1; ring
      have hmul := wt_le_orderTop_mul hinv_diff hy2_o.ge
      refine (wt_le_wt.mpr ?_).trans hmul
      have h1 : ((p ^ (2 * D + 1) : ℕ) : ℤ) ≤ ((p ^ N : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right hp (by dsimp only [N]; omega)
      have h2 : (0 : ℤ) ≤ (((p ^ N : ℕ) : ℤ) - ((p ^ (2 * D + 1) : ℕ) : ℤ)) * (d₀ : ℤ) := by nlinarith
      simp only [Nat.cast_one]; linarith
    have hw0inv_y2 : w₀⁻¹ * y ^ 2 = S_r ^ (p ^ (2 * D)) := by
      calc w₀⁻¹ * y ^ 2
          = (w_base ^ (p ^ (2 * D)))⁻¹ * (y_r ^ (p ^ (2 * D))) ^ 2 := by rw [hy_from_r]
        _ = (w_base⁻¹ * y_r ^ 2) ^ (p ^ (2 * D)) := by
            symm; rw [mul_pow, inv_pow]; congr 1
            calc (y_r ^ 2) ^ (p ^ (2 * D)) = y_r ^ (2 * p ^ (2 * D)) := (pow_mul y_r 2 _).symm
              _ = y_r ^ (p ^ (2 * D) * 2) := by rw [mul_comm]
              _ = (y_r ^ (p ^ (2 * D))) ^ 2 := pow_mul y_r _ 2
        _ = S_r ^ (p ^ (2 * D)) := by
            congr 1; dsimp only [w_base]
            rw [mul_inv, inv_inv, mul_comm (y_r ^ 2)⁻¹, mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero 2 hy_r_ne), mul_one]
    have hS_sub : ASZero p (S_r ^ (p ^ (2 * D)) - c_rec) := by
      dsimp only [S_r]; rw [frob_pow_add, ← wp_frob_pow, add_sub_assoc]
      exact asZero_add ⟨_, rfl⟩ (asZero_pow_p_pow_sub c_rec (2 * D))
    have hrew : -(w⁻¹ * y) * y + c_rec = -((w⁻¹ - w₀⁻¹) * y ^ 2) - (S_r ^ (p ^ (2 * D)) - c_rec) := by
      rw [← hw0inv_y2]; ring
    rw [hrew]; exact asZero_sub (asZero_neg (asZero_of_mem_m hdiff_m1)) hS_sub
  · -- **(3) Reciprocal self-coupled `Heis p (w⁻¹ * y) (w⁻¹ * y) 0`:**
    have hwinvy_m1 : w⁻¹ * y ∈ m_ideal p 1 := by
      change wt 1 ≤ (w⁻¹ * y).orderTop
      rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw_ne, (order_eq_of_orderTop_eq_wt hw_o).2, hy_o, ← wt_add, wt_le_wt]
      have h1 : (1 : ℤ) ≤ (((p ^ N : ℕ) : ℤ) - ((p ^ (2 * D + 1) : ℕ) : ℤ)) * (d₀ : ℤ) := by
        have hlt : p ^ (2 * D + 1) < p ^ N := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by dsimp only [N]; omega)
        have : (1 : ℤ) ≤ ((p ^ N : ℕ) : ℤ) - ((p ^ (2 * D + 1) : ℕ) : ℤ) := by omega
        nlinarith
      linarith
    rw [heis_of_mem_m (A := 1) (vb := 1) le_rfl hwinvy_m1 hwinvy_m1 (by omega)]
    exact ⟨0, by simp [asZero_zero]⟩

/-- **Arbitrary Depth-`D` Linear Nilpotent Chain Decoupling on `K^{p^{2 D + 3}} \ 𝒪` (`nilpChain_twoscale_decoupling`):**
Direct corollary specializing `triNilpTower_twoscale_decoupling` to linear depth-`D` chains
`℘(z_0) = w y`, `℘(z_{i+1}) = z_i y + c_{i+1}`, simultaneously with `Heis p (w⁻¹ * y) y c_rec` and
`Heis p (w⁻¹ * y) (w⁻¹ * y) 0`! -/
theorem nilpChain_twoscale_decoupling {D : ℕ} (hD : 1 ≤ D)
    {y₀ : K p} {d₀ B : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0) (hord₀ : y₀.order = -(d₀ : ℤ))
    {c : Fin D → K p} {c_rec : K p} (hB : B < p * d₀)
    (hc : ∀ i : Fin D, 0 < i.val → wt (-(B : ℤ)) ≤ (c i).orderTop)
    (hc_rec : wt (-(B : ℤ)) ≤ c_rec.orderTop) :
    let N : ℕ := 2 * D + 3
    let y : K p := y₀ ^ (p ^ N)
    ∃ w : K p, w ≠ 0 ∧
      NilpChain p D (fun i => if i.val = 0 then w * y else y) c ∧
      Heis p (w⁻¹ * y) y c_rec ∧
      Heis p (w⁻¹ * y) (w⁻¹ * y) 0 := by
  dsimp only
  set N : ℕ := 2 * D + 3
  set y : K p := y₀ ^ (p ^ N)
  set A₀ : (i : Fin D) → Fin i.val → K p := fun i j => if j.val + 1 = i.val then y₀ else 0
  have hA₀_diag : ∀ (i : Fin D) (hi : 0 < i.val), A₀ i ⟨i.val - 1, by omega⟩ = y₀ := fun i hi => by
    dsimp only [A₀]; simp [show i.val - 1 + 1 = i.val by omega]
  have hA₀_ord : ∀ (i : Fin D) (j : Fin i.val), wt (-(d₀ : ℤ)) ≤ (A₀ i j).orderTop := fun i j => by
    dsimp only [A₀]; split_ifs
    · rw [orderTop_eq_wt_order hy₀, hord₀]
    · rw [HahnSeries.orderTop_zero]; exact le_top
  obtain ⟨w, hw_ne, htri, hrec, hself⟩ :=
    triNilpTower_twoscale_decoupling hD hd₀ hy₀ hord₀ A₀ hA₀_diag hA₀_ord hB hc hc_rec
  refine ⟨w, hw_ne, ?_, hrec, hself⟩
  rw [nilpChain_iff_triNilpTower (by omega : 0 < D)]
  have hA_eq : (fun (i : Fin D) (j : Fin i.val) =>
      if j.val + 1 = i.val then (if i.val = 0 then w * y else y) else 0) =
      fun (i : Fin D) (j : Fin i.val) => (A₀ i j) ^ (p ^ N) := by
    funext i j; dsimp only [A₀]
    split_ifs with h1 h2
    · omega
    · rfl
    · exact (zero_pow (Nat.pow_pos (prime_pos (p := p))).ne').symm
  simpa [hA_eq] using htri

end Target3C

/-! ## Section 4: Probe 3D — Lean-Formalized Kills & Moving-Depth Valuation-Trapping Wall -/

section Probe3D

variable {p : ℕ} [Fact p.Prime]

/-- **Constructive Finite Newton/Hensel `(p - 1)`-th Root Approximation (`exists_approx_pm1_root`):**
For EVERY prime `p ≥ 2`, EVERY `B ∈ 𝔪^1`, and EVERY precision `N ≥ 1`, iterating `x ↦ x + (x^{p-1} - (1 + B))`
produces `x ∈ 1 + 𝔪^1` with `x ^ (p - 1) - (1 + B) ∈ 𝔪^N` (using only `(x + ε)^p = x^p + ε^p`!). -/
theorem exists_approx_pm1_root {B : K p} (hB : B ∈ m_ideal p 1) :
    ∀ N : ℕ, 1 ≤ N → ∃ x : K p, x - 1 ∈ m_ideal p 1 ∧ x ^ (p - 1) - (1 + B) ∈ m_ideal p N := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨1, by rw [sub_self]; exact zero_mem_m_ideal 1, ?_⟩
      rw [one_pow, show (1 : K p) - (1 + B) = -B by ring]
      exact neg_mem_m_ideal hB
    · obtain ⟨x, hx1, hε⟩ := ih (by omega)
      set ε : K p := x ^ (p - 1) - (1 + B)
      set x' : K p := x + ε
      have hε_m1 : ε ∈ m_ideal p 1 := m_ideal_mono (by omega) hε
      have hx'1 : x' - 1 ∈ m_ideal p 1 := by
        have : x' - 1 = (x - 1) + ε := by dsimp only [x']; ring
        rw [this]; exact add_mem_m_ideal hx1 hε_m1
      have hx'_o : x'.orderTop = wt 0 := by
        have hrew : x' = 1 + (x' - 1) := by ring
        rw [hrew]
        exact orderTop_add_eq_wt_of_lt (by rw [HahnSeries.orderTop_one]; rfl) hx'1
      obtain ⟨hx'_ne, hx'_ord⟩ := order_eq_of_orderTop_eq_wt hx'_o
      have hx'_inv_O : x'⁻¹ ∈ O_sub p := by
        change wt 0 ≤ x'⁻¹.orderTop; rw [orderTop_inv_eq hx'_ne, hx'_ord, neg_zero]
      have hkey : x' * (x' ^ (p - 1) - (1 + B)) = (x - 1) * ε + ε ^ p - B * ε := by
        have hpow1 : x' * x' ^ (p - 1) = x' ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
        have hpow2 : x * x ^ (p - 1) = x ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
        have hxp : x' ^ p = x ^ p + ε ^ p := by dsimp only [x']; simpa using frob_pow_add x ε 1
        calc x' * (x' ^ (p - 1) - (1 + B))
            = x' ^ p - (1 + B) * (x + ε) := by rw [mul_sub, hpow1]; dsimp only [x']; ring
          _ = x * x ^ (p - 1) + ε ^ p - (1 + B) * (x + ε) := by rw [hxp, ← hpow2]
          _ = x * (x ^ (p - 1) - (1 + B)) + ε ^ p - (1 + B) * ε := by ring
          _ = (x - 1) * ε + ε ^ p - B * ε := by dsimp only [ε]; ring
      have hrhs_m : (x - 1) * ε + ε ^ p - B * ε ∈ m_ideal p (N + 1) := by
        have h1 : (x - 1) * ε ∈ m_ideal p (N + 1) := by
          have := mul_mem_m_ideal hx1 hε; rwa [add_comm 1 N] at this
        have h2 : ε ^ p ∈ m_ideal p (N + 1) := by
          have hN1 : 1 ≤ N := by omega
          have hpN : N + 1 ≤ p * N := by nlinarith
          have hpow : wt (((p * N : ℕ) : ℤ)) ≤ (ε ^ p).orderTop := by
            simpa [Nat.cast_mul] using wt_le_orderTop_pow p hε
          change wt ((N + 1 : ℕ) : ℤ) ≤ (ε ^ p).orderTop
          exact (wt_le_wt.mpr (by exact_mod_cast hpN)).trans hpow
        have h3 : B * ε ∈ m_ideal p (N + 1) := by
          have := mul_mem_m_ideal hB hε; rwa [add_comm 1 N] at this
        exact sub_mem_m_ideal (add_mem_m_ideal h1 h2) h3
      have hres : x' ^ (p - 1) - (1 + B) ∈ m_ideal p (N + 1) := by
        have hrew : x' ^ (p - 1) - (1 + B) = x'⁻¹ * ((x - 1) * ε + ε ^ p - B * ε) := by
          rw [← hkey, ← mul_assoc, inv_mul_cancel₀ hx'_ne, one_mul]
        rw [hrew]; exact mul_O_mem_m_ideal hx'_inv_O hrhs_m
      exact ⟨x', hx'1, hres⟩

/-- **Unconditional Kill of Moving-Depth Cross-Coupled Heisenberg (`heis_cross_unbounded_surjective`):**
For EVERY prime `p ≥ 2`, EVERY `y ≠ 0`, and EVERY arbitrary target `c : K p` (with ZERO bound on `c` —
explicitly destroying moving-depth `c = t * y`, `c = t * y^2`, etc. across ALL poles `H, S_1, S_2, S_3, S_4`!):
there exists `w ≠ 0` solving `Heis p (w * y) (w⁻¹ * y) c`! -/
theorem heis_cross_unbounded_surjective {y : K p} (hy : y ≠ 0) (c : K p) :
    ∃ w : K p, w ≠ 0 ∧ Heis p (w * y) (w⁻¹ * y) c := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  obtain ⟨Bc, hBc⟩ := exists_order_bound c
  obtain ⟨By, hBy⟩ := exists_order_bound y
  -- Shift `c` by `wp p (single (-M) 1)` so `c' = c + wp(t^{-M})` has deep negative order `-p * M`
  -- making `B := -y^2 / c'` lie in `𝔪^1`!
  set M : ℕ := Bc + 2 * By + 2
  have hMz : (1 : ℤ) ≤ (M : ℤ) := by dsimp only [M]; omega
  set c' : K p := c + wp p (HahnSeries.single (-(M : ℤ)) 1)
  have hwpM_o : (wp p (HahnSeries.single (-(M : ℤ)) (1 : ZMod p))).orderTop = wt (-((p : ℤ) * (M : ℤ))) := by
    rw [wp_single_eq, mul_neg]
    apply orderTop_sub_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
    rw [orderTop_single_wt one_ne_zero, wt_le_wt]; nlinarith
  have hc'_o : c'.orderTop = wt (-((p : ℤ) * (M : ℤ))) := by
    dsimp only [c']; rw [add_comm]
    apply orderTop_add_eq_wt_of_lt hwpM_o
    refine (wt_le_wt.mpr ?_).trans hBc
    have : (2 : ℤ) * (M : ℤ) ≤ (p : ℤ) * (M : ℤ) := by nlinarith
    dsimp only [M] at this ⊢; omega
  obtain ⟨hc'_ne, hc'_ord⟩ := order_eq_of_orderTop_eq_wt hc'_o
  set B : K p := -(y ^ 2 * c'⁻¹)
  have hB_ne : B ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hy) (inv_ne_zero hc'_ne))
  have hB_o : B.orderTop = wt (2 * y.order + (p : ℤ) * (M : ℤ)) := by
    dsimp only [B]
    rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, orderTop_pow_of_ne_zero hy 2,
      orderTop_inv_eq hc'_ne, hc'_ord, neg_neg, ← wt_add]
    congr 1
  obtain ⟨_, hB_ord⟩ := order_eq_of_orderTop_eq_wt hB_o
  have hy_ge_By : -(By : ℤ) ≤ y.order := by
    have h1 := hBy; rwa [orderTop_eq_wt_order hy, wt_le_wt] at h1
  have hB_ge1 : 1 ≤ B.order := by
    rw [hB_ord]; have : (2 : ℤ) * (M : ℤ) ≤ (p : ℤ) * (M : ℤ) := by nlinarith
    dsimp only [M] at this ⊢; omega
  have hB_m1 : B ∈ m_ideal p 1 := by
    change wt 1 ≤ B.orderTop; rw [orderTop_eq_wt_order hB_ne, wt_le_wt]; exact hB_ge1
  -- Choose finite precision `K` so that `-y^2 * E / (B * (B + E)) ∈ 𝔪^1`!
  set vB : ℕ := B.order.toNat
  have hvB_eq : (vB : ℤ) = B.order := Int.toNat_of_nonneg (by omega)
  set K_prec : ℕ := 2 * vB + 2 * By + 2
  obtain ⟨z₁, hz₁_1, hE_m⟩ := exists_approx_pm1_root hB_m1 K_prec (by omega)
  set E : K p := z₁ ^ (p - 1) - (1 + B)
  have hz₁_o : z₁.orderTop = wt 0 := by
    have hrew : z₁ = 1 + (z₁ - 1) := by ring
    rw [hrew]; exact orderTop_add_eq_wt_of_lt (by rw [HahnSeries.orderTop_one]; rfl) hz₁_1
  have hz₁_ne : z₁ ≠ 0 := (order_eq_of_orderTop_eq_wt hz₁_o).1
  have hBE_o : (B + E).orderTop = wt (vB : ℤ) := by
    apply orderTop_add_eq_wt_of_lt (by rw [orderTop_eq_wt_order hB_ne, hvB_eq])
    exact (wt_le_wt.mpr (by dsimp only [K_prec]; omega)).trans hE_m
  obtain ⟨hBE_ne, hBE_ord⟩ := order_eq_of_orderTop_eq_wt hBE_o
  have hwpz1_eq : wp p z₁ = z₁ * (B + E) := by
    dsimp only [wp, E]
    have h1 : z₁ * z₁ ^ (p - 1) = z₁ ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
    linear_combination -h1
  have hwpz1_ne : wp p z₁ ≠ 0 := by rw [hwpz1_eq]; exact mul_ne_zero hz₁_ne hBE_ne
  set w : K p := y⁻¹ * wp p z₁
  have hw_ne : w ≠ 0 := mul_ne_zero (inv_ne_zero hy) hwpz1_ne
  refine ⟨w, hw_ne, ?_⟩
  -- Check `z₁ * (w⁻¹ * y) + c' = -(y^2 * E * B⁻¹ * (B + E)⁻¹) ∈ 𝔪^1`!
  have herr_eq : z₁ * (w⁻¹ * y) + c' = -(y ^ 2 * E * B⁻¹ * (B + E)⁻¹) := by
    have hc'_eq : c' = -(y ^ 2 * B⁻¹) := by
      dsimp only [B]; field_simp [hc'_ne, hy]
    have hwy : z₁ * (w⁻¹ * y) = y ^ 2 * (B + E)⁻¹ := by
      dsimp only [w]; rw [hwpz1_eq]; field_simp [hy, hz₁_ne, hBE_ne]
    rw [hwy, hc'_eq]; field_simp [hB_ne, hBE_ne]; ring
  have herr_m1 : z₁ * (w⁻¹ * y) + c' ∈ m_ideal p 1 := by
    rw [herr_eq]; apply neg_mem_m_ideal; change wt 1 ≤ _
    have hy2 : wt (-(2 * (By : ℤ))) ≤ (y ^ 2).orderTop :=
      (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_pow 2 hBy)
    have hBinv : wt (-(vB : ℤ)) ≤ B⁻¹.orderTop := by rw [orderTop_inv_eq hB_ne, ← hvB_eq]
    have hBEinv : wt (-(vB : ℤ)) ≤ (B + E)⁻¹.orderTop := by rw [orderTop_inv_eq hBE_ne, hBE_ord]
    have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul (wt_le_orderTop_mul hy2 hE_m) hBinv) hBEinv
    exact (wt_le_wt.mpr (by dsimp only [K_prec]; omega)).trans hmul
  obtain ⟨z₂', hz₂'⟩ := asZero_of_mem_m herr_m1
  refine ⟨z₁, z₂' - HahnSeries.single (-(M : ℤ)) 1, ?_, ?_⟩
  · dsimp only [w]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  · rw [wp_sub, hz₂']; dsimp only [c']; ring

/-- Explicit specialization to the non-Frobenius-homogeneous moving-depth target `c = t * y`. -/
theorem heis_cross_ty_surjective {y : K p} (hy : y ≠ 0) :
    ∃ w : K p, w ≠ 0 ∧ Heis p (w * y) (w⁻¹ * y) (HahnSeries.single 1 1 * y) :=
  heis_cross_unbounded_surjective hy (HahnSeries.single 1 1 * y)

/-- **Exact Coset-Translate Identity for Linear Moving-Depth Targets (`heis_mul_target_iff_shift`):**
For EVERY `y ≠ 0` and EVERY `u, f : K p` (in particular `f = t`),
`Heis p (u * y) y (f * y) ↔ Heis p ((u + y⁻¹ * wp p f) * y) y 0`!
Thus `{u ∈ 𝔪 | Heis p (u * y) y (t * y)}` is literally an affine coset translate of `RHeis1 p y`! -/
theorem heis_mul_target_iff_shift {y : K p} (hy : y ≠ 0) (u f : K p) :
    Heis p (u * y) y (f * y) ↔ Heis p ((u + y⁻¹ * wp p f) * y) y 0 := by
  have hshift : (u + y⁻¹ * wp p f) * y = u * y + wp p f := by
    rw [add_mul, mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  constructor
  · rintro ⟨z₁, z₂, hz₁, hz₂⟩
    refine ⟨z₁ + f, z₂, ?_, ?_⟩
    · rw [wp_add, hz₁, hshift]
    · rw [hz₂]; ring
  · rintro ⟨z₁, z₂, hz₁, hz₂⟩
    refine ⟨z₁ - f, z₂, ?_, ?_⟩
    · rw [wp_sub, hz₁, hshift]; ring
    · rw [hz₂]; ring

/-- **Sharp Moving-Depth Valuation-Trapping Wall (`not_heis_inv_ty_of_deep_w`):**
Unlike every Frobenius-homogeneous target `c` of fixed depth `B`, the non-Frobenius-homogeneous
moving-depth target `c = t * y` genuinely blocks all deep witnesses `w.order ≤ -(d + 2)` on `K^p \ 𝒪`
whenever `d = p * d₀ ≥ 3` (i.e. all odd `p ≥ 3` with `d₀ ≥ 1`, and `p = 2` with `d₀ ≥ 2`; sharp since
`p = 2, d₀ = 1` has `t * t⁻² = t⁻¹ ≡ t⁻² mod ℘`!). -/
theorem not_heis_inv_ty_of_deep_w {y₀ : K p} {d₀ : ℕ} (hy₀ : y₀ ≠ 0)
    (hord₀ : y₀.order = -(d₀ : ℤ)) (hd3 : 3 ≤ p * d₀)
    {w : K p} (hw : w ≠ 0) (hw_deep : w.order ≤ -(((p * d₀ + 2 : ℕ) : ℤ))) :
    ¬ Heis p (w⁻¹ * y₀ ^ p) (y₀ ^ p) (HahnSeries.single 1 1 * y₀ ^ p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set y : K p := y₀ ^ p
  set d : ℕ := p * d₀
  have hy_ne : y ≠ 0 := pow_ne_zero p hy₀
  have hy_o : y.orderTop = wt (-(d : ℤ)) := by
    dsimp only [y, d]; rw [orderTop_pow_of_ne_zero hy₀ p, hord₀]; push_cast; congr 1; ring
  have hy₀_o : y₀.orderTop = wt (-(d₀ : ℤ)) := by rw [orderTop_eq_wt_order hy₀, hord₀]
  have hwinvy_m2 : w⁻¹ * y ∈ m_ideal p 2 := by
    change wt 2 ≤ (w⁻¹ * y).orderTop
    have hinv : w⁻¹.orderTop = wt (-w.order) := orderTop_inv_eq hw
    have hmul := wt_le_orderTop_mul hinv.ge hy_o.ge
    exact (wt_le_wt.mpr (by dsimp only [d]; push_cast at hw_deep ⊢; omega)).trans hmul
  intro hheis
  obtain ⟨z₁, hz₁_wp, hz₁_m2⟩ := exists_wp_root_of_mem_m (n := 2) (by omega) hwinvy_m2
  obtain ⟨k, hk⟩ := (heis_iff_exists_zmod hz₁_wp).mp hheis
  -- Subtract `wp p (C k * y₀) = C k * y - C k * y₀`!
  have hwp_ky0 : wp p (HahnSeries.C k * y₀) = HahnSeries.C k * y - HahnSeries.C k * y₀ := by
    dsimp [wp, y]; rw [mul_pow, ← map_pow, ZMod.pow_card]
  have hred : ASZero p (HahnSeries.single 1 1 * y + (z₁ * y + HahnSeries.C k * y₀)) := by
    have hrew : HahnSeries.single 1 1 * y + (z₁ * y + HahnSeries.C k * y₀) =
        ((z₁ + HahnSeries.C k) * y + HahnSeries.single 1 1 * y) - wp p (HahnSeries.C k * y₀) := by
      rw [hwp_ky0]; ring
    rw [hrew]; exact asZero_sub hk ⟨_, rfl⟩
  have hty_o : (HahnSeries.single 1 (1 : ZMod p) * y).orderTop = wt (1 - (d : ℤ)) := by
    rw [HahnSeries.orderTop_mul, orderTop_single_wt one_ne_zero, hy_o, ← wt_add]; rfl
  have hd0_le : (d₀ : ℤ) + 2 ≤ (d : ℤ) := by
    dsimp only [d]
    have h1 : (p : ℕ) * d₀ ≥ 3 := hd3
    by_cases hp_eq2 : p = 2
    · subst hp_eq2; omega
    · have hp3 : 3 ≤ p := by omega
      have : 3 * d₀ ≤ p * d₀ := Nat.mul_le_mul_right d₀ hp3
      omega
  have hrest_ge : wt (1 - (d : ℤ) + 1) ≤ (z₁ * y + HahnSeries.C k * y₀).orderTop := by
    refine wt_le_orderTop_add_same ?_ ?_
    · exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hz₁_m2 hy_o.ge)
    · exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub k) hy₀_o.ge)
  have htot_o : (HahnSeries.single 1 1 * y + (z₁ * y + HahnSeries.C k * y₀)).orderTop = wt (1 - (d : ℤ)) :=
    orderTop_add_eq_wt_of_lt hty_o hrest_ge
  obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt htot_o
  have hndvd : ¬ (p : ℤ) ∣ (1 - (d : ℤ)) := by
    intro hdvd
    have hpd : (p : ℤ) ∣ (d : ℤ) := by dsimp only [d]; exact ⟨(d₀ : ℤ), by push_cast; ring⟩
    have h1 : (p : ℤ) ∣ (1 : ℤ) := by
      have : (1 : ℤ) = (1 - (d : ℤ)) + (d : ℤ) := by ring
      rw [this]; exact dvd_add hdvd hpd
    exact (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp h1)
  exact not_asZero_of_order_neg_not_dvd hne (by rw [ho]; omega) (by rwa [ho]) hred

/-- **Symmetric Trapping Band (`heis_ty_pair_trapped`):**
For EVERY prime `p ≥ 2` and EVERY `y = y₀ ^ p` with pole depth `d = p * d₀ ≥ 3`,
ANY nonzero solution `w` of the coupled moving-depth pair
`Heis p (w * y) y (t * y) ∧ Heis p (w⁻¹ * y) y (t * y)` is strictly trapped inside the bounded
valuation band `-(d + 1) ≤ w.order ≤ d + 1` (killing ALL deep two-scale witnesses `|v(w)| > d + 1`)! -/
theorem heis_ty_pair_trapped {y₀ : K p} {d₀ : ℕ} (hy₀ : y₀ ≠ 0)
    (hord₀ : y₀.order = -(d₀ : ℤ)) (hd3 : 3 ≤ p * d₀)
    {w : K p} (hw : w ≠ 0)
    (h1 : Heis p (w * y₀ ^ p) (y₀ ^ p) (HahnSeries.single 1 1 * y₀ ^ p))
    (h2 : Heis p (w⁻¹ * y₀ ^ p) (y₀ ^ p) (HahnSeries.single 1 1 * y₀ ^ p)) :
    -(((p * d₀ + 1 : ℕ) : ℤ)) ≤ w.order ∧ w.order ≤ ((p * d₀ + 1 : ℕ) : ℤ) := by
  constructor
  · by_contra hlt
    exact not_heis_inv_ty_of_deep_w hy₀ hord₀ hd3 hw (by push_cast at hlt ⊢; omega) h2
  · by_contra hgt
    have hwinv_ord : w⁻¹.order = -w.order :=
      (order_eq_of_orderTop_eq_wt (orderTop_inv_eq hw)).2
    have hdeep : w⁻¹.order ≤ -(((p * d₀ + 2 : ℕ) : ℤ)) := by
      rw [hwinv_ord]; push_cast at hgt ⊢; omega
    have h1' : Heis p ((w⁻¹)⁻¹ * y₀ ^ p) (y₀ ^ p) (HahnSeries.single 1 1 * y₀ ^ p) := by
      rwa [inv_inv]
    exact not_heis_inv_ty_of_deep_w hy₀ hord₀ hd3 (inv_ne_zero hw) hdeep h1'

end Probe3D

end MVLean.Research.LaurentDecidability.KillHeisCollision
