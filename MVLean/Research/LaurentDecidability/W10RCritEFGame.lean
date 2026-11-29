import MVLean.Research.LaurentDecidability.W9RCritAcidTest

/-!
# Wave 10 (`w9-rcrit-acid-test` -> Round X Pod 1 — Frontier A): Concrete `CritStep2Rel` Dynamics, Galois Involution `tau2` & All-`n` `E_n` Orthogonality, Zero `W_2` Splitting, Odd-`p` `2/p`-Ball Asymmetry, & Power-of-`p` Ultrapower `u_0` / 2-Tuple EF Matching

This module pairs zero-overlap with `dreamer-bee-w9`'s standalone abstract theorems
(`Wave9/dreamer/DreamerW9RCritDeep.lean`) and `w10-r1-multiop-crt`'s multi-operator CRT module
(`W10R1MultiOpCRT.lean`), attacking the exact acid test `RCrit p ≡? R1Quot p` through five
concrete ring/ultrapower sections:

1. **Section 1 — Strict `CritStep2Rel` (`T`) Depth Jump & Infinite-`T`-Depth Dichotomy (`R1Quot 2` vs `RCrit 2`):**
   - `critStep2`, `critStep2_minLayer_strict_growth` (`minLayer(T(b)) = minLayer(b) + 1`),
     `R1_no_infinite_critStep2_chain`, `dyadicFixedPt`, `asExtEmbed_dyadicFixedPt_eq_critStep2`,
     `dyadicFixedPt_injective`, and `RCrit_infinitely_many_disjoint_critStep2_Z_chains`
     (countably infinitely many pairwise-disjoint `ℤ`-indexed `CritStep2Rel`-chains in `RCrit 2`,
     vs. zero in `R1Quot 2`).
2. **Section 2 — Galois Involution `tau2` & All-`n` Tame-Eigenspace Orthogonality (`E_n`):**
   - `tau2` (order-2 ring automorphism of `R1Quot 2` fixing `im(asExtEmbed 2)` pointwise),
     `tau2_involutive`, `tau2_comp_asExtEmbed`, `tau2_fix_mod_half_eq_asExtEmbed_mod_quarter`,
     `EnRel`, `En_asExtEmbed_iff`, and `En_RCrit_iff_R1` (all `n ≥ 2`, all `a ∈ IsInvPElem 2`).
3. **Section 3 — Unconditional Zero `W_2` (`C_4`) Splitting in `RCrit 2`:**
   - `RCrit_t14_splits_first_layer` and `RCrit_W2_carry_never_splits`:
     for `b = toRCrit 2 0 (t^{1/4})`, `z_0^2 + b*z_0 = 1` splits in `RCrit 2`, yet for EVERY
     solution `z_0` of `z_0^2 + b*z_0 = 1`, the ring-level `W_2` carry `z_1^2 + b^2*z_1 = z_0*b`
     has NO solution in `RCrit 2`.
4. **Section 4 — Odd-Prime `p ≥ 3` (`2/p < 1`) Valuation-Gap Asymmetry & Same-`β` `Σ_1`-Split (Lead 1):**
   - `isInvPElem_pow_sub_one_ball_invariance`, `isInvPElem_E1_ball_invariant`,
     `isInvPElem_sq_nontrivial_iff_odd_prime`, `odd_prime_T3_multivalued_on_IsInvPElem`,
     and `R1_odd_prime_same_beta_ball_sigma1_split` (all odd primes `p ≥ 3`).
5. **Section 5 — Power-of-`p` Pascal Law, Ultrapower Embedding `u_0 = t/(1 + t/δ)`, Finite-Precision `I_∞` Pullback, & 2-Tuple EF Back-and-Forth Matching (`RCritUltra 2` vs `R1Ultra 2`) (Lead 3):**
   - `pascalPN_prime_pow` (all primes `p`), `asExtIter_two_pow_two_t12`,
     `rcritToUltraPow2`, `rcritToUltraPow2_injective`, `rcritToUltraPow2_existentially_closed`,
     `rcritToUltraPow2_u0_ring_formula`, `rcritToUltraPow2_t12_diff_mem_IInfUltra`,
     `r1_not_EnRel2_of_t12_pert`, `RCrit_finite_precision_IInf_pullback_seq`,
     `RCritUltra_matches_R1Ultra_IInf_2tuple_type`, and `RCritUltra_R1Ultra_isInv2_type_spectrum_match`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W10RCritEFGame

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open MVLean.Research.LaurentDecidability.W7R1Completeness
open MVLean.Research.LaurentDecidability.W8R1NonAPF
open MVLean.Research.LaurentDecidability.W9RCritAcidTest

/-! ## Common Private Utilities -/

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem asExtIter_one (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    asExtIter p 1 x = asExtEmbed p x := rfl

private theorem one_not_inH_w10 (p : ℕ) [Fact p.Prime] : ¬ InH p 1 := by
  rintro ⟨z, hz⟩
  apply one_not_inHUltra p
  refine ⟨((fun _ : ℕ => z) : R1Ultra p), ?_⟩
  change (((fun _ : ℕ => z ^ p - betaR1 p * z) : R1Ultra p)) = ((fun _ : ℕ => (1 : R1Quot p)) : R1Ultra p)
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => hz)

private theorem zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  revert hc; revert c; decide

private theorem r1Coeff_congr (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ} (hq1 : q₁ < 1) (hq2 : q₂ < 1)
    (heq : q₁ = q₂) (x : R1Quot p) : r1Coeff p q₁ hq1 x = r1Coeff p q₂ hq2 x := by
  subst heq; rfl

private theorem isZInvP_inv_pow_w10 (p n : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) ^ n) := ⟨1, n, by simp⟩

private theorem invOneAddMonom_mul_two (M : ℕ) :
    invOneAddMonom 2 M *
      (1 + monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)) = 1 := by
  have h := invOneAddMonom_mul 2 M
  have hm : monomR1 2 (1 / ((2 : ℕ) : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M) =
      monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M) := by
    unfold monomR1; rw [mkR1_eq_iff]; simp only [Nat.cast_ofNat]; exact truncEq_refl _
  simpa only [hm] using h

private theorem asExtIter_invPow_mul_pascalPN_two (N K : ℕ) :
    asExtIter 2 K (monomR1 2 (1 / (2 : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w10 2 N)) *
      pascalPN 2 N K =
      monomR1 2 (1 / (2 : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w10 2 N) := by
  have h := asExtIter_invPow_mul_pascalPN 2 N K
  have hm : monomR1 2 (1 / ((2 : ℕ) : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w10 2 N) =
      monomR1 2 (1 / (2 : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w10 2 N) := by
    unfold monomR1; rw [mkR1_eq_iff]; simp only [Nat.cast_ofNat]; exact truncEq_refl _
  simpa only [hm] using h

private theorem asExtMonom_eq_two (a n : ℕ) :
    asExtMonom 2 ((a : ℚ) / (2 : ℚ) ^ n) = asExtGen 2 n ^ a := by
  simpa only [Nat.cast_ofNat] using asExtMonom_eq 2 a n

private theorem pascalPN_two_one (N : ℕ) :
    pascalPN 2 N 1 =
      1 + monomR1 2 (1 / (2 : ℚ) ^ (N + 1)) (by positivity) (isZInvP_inv_pow_w10 2 (N + 1)) := by
  change mkR1 2 (pascalPNH 2 N 1) (pascalPNH_inR1 2 N 1) =
    mkR1 2 1 (inR1_one 2) + mkR1 2 (tQ 2 (1 / (2 : ℚ) ^ (N + 1))) _
  rw [← mkR1_add, mkR1_eq_iff]
  intro q _
  unfold pascalPNH
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, mul_one, sub_self,
    zero_div, div_one, Nat.cast_ofNat]
  have hneg1 : (-1 : ZMod 2) = 1 := rfl
  rw [hneg1, HahnSeries.coeff_add, HahnSeries.coeff_add, tQ]
  have heq : (1 - 1 / (2 : ℚ)) / (2 : ℚ) ^ N = 1 / (2 : ℚ) ^ (N + 1) := by
    rw [pow_succ (2 : ℚ) N]; field_simp; ring
  rw [heq]; rfl

private theorem exists_nat_div_pow_two {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q) :
    ∃ a n : ℕ, q = (a : ℚ) / (2 : ℚ) ^ n := by
  obtain ⟨a, n, h⟩ := exists_nat_div_pow_of_nonneg_isZInvP 2 hq0 hqp
  exact ⟨a, n, by simpa only [Nat.cast_ofNat] using h⟩

private theorem inR1Layer_two_elim {M : ℕ} {x : R1Quot 2} (hM : InR1Layer 2 M x)
    {q : ℚ} (hq1 : q < 1) (hne : r1Coeff 2 q hq1 x ≠ 0) :
    ∃ r : ℕ, q = (r : ℚ) / (2 : ℚ) ^ M := by
  obtain ⟨r, hr⟩ := hM q hq1 hne
  exact ⟨r, by simpa only [Nat.cast_ofNat] using hr⟩

private theorem r1_char2_add_self (x : R1Quot 2) : x + x = 0 := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  exact CharTwo.add_self_eq_zero x

private theorem r1_char2_neg (x : R1Quot 2) : -x = x :=
  (eq_neg_of_add_eq_zero_left (r1_char2_add_self x)).symm

private theorem r1_char2_sub (x y : R1Quot 2) : x - y = x + y := by
  rw [sub_eq_add_neg, r1_char2_neg]

private theorem r1_char2_sq_add (x y : R1Quot 2) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h1 : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [h1, r1_char2_add_self, add_zero]

private theorem rcrit_char2_add_self (x : RCrit 2) : x + x = 0 := by
  obtain ⟨n, u, rfl⟩ := exists_toRCrit 2 x
  rw [← map_add, r1_char2_add_self, map_zero]

private theorem rcrit_char2_sub (x y : RCrit 2) : x - y = x + y := by
  rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left (rcrit_char2_add_self y)).symm]

private theorem r1Quot_ext_coeff_w10 (p : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (h : ∀ q (hq : q < 1), r1Coeff p q hq x = r1Coeff p q hq y) : x = y := by
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
  obtain ⟨fy, hfy⟩ := Quotient.exists_rep y
  have hfx_in : InR1 p fx.1 := fx.2
  have hfy_in : InR1 p fy.1 := fy.2
  have hx_mk : x = mkR1 p fx.1 hfx_in := hfx.symm
  have hy_mk : y = mkR1 p fy.1 hfy_in := hfy.symm
  rw [hx_mk, hy_mk, mkR1_eq_iff]
  intro q hq
  have hq' := h q hq
  rwa [hx_mk, hy_mk, r1Coeff_mkR1, r1Coeff_mkR1] at hq'

private theorem r1Coeff_add_w10 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1) (x y : R1Quot p) :
    r1Coeff p q hq (x + y) = r1Coeff p q hq x + r1Coeff p q hq y := by
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
  obtain ⟨fy, hfy⟩ := Quotient.exists_rep y
  have hfx_in : InR1 p fx.1 := fx.2
  have hfy_in : InR1 p fy.1 := fy.2
  have hx_mk : x = mkR1 p fx.1 hfx_in := hfx.symm
  have hy_mk : y = mkR1 p fy.1 hfy_in := hfy.symm
  rw [hx_mk, hy_mk, ← mkR1_add, r1Coeff_mkR1, r1Coeff_mkR1, r1Coeff_mkR1, HahnSeries.coeff_add]

private theorem r1Coeff_sum_w10 {ι : Type*} (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1)
    (s : Finset ι) (g : ι → R1Quot p) :
    r1Coeff p q hq (∑ i ∈ s, g i) = ∑ i ∈ s, r1Coeff p q hq (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change r1Coeff p q hq (mkR1 p 0 (inR1_zero p)) = 0
    rw [r1Coeff_mkR1]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, r1Coeff_add_w10, ih]

private theorem r1Coeff_mkScalar_mul_w10 (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (q : ℚ) (hq : q < 1) (x : R1Quot p) :
    r1Coeff p q hq (mkScalar p c * x) = c * r1Coeff p q hq x := by
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
  have hfx_in : InR1 p fx.1 := fx.2
  have hx_mk : x = mkR1 p fx.1 hfx_in := hfx.symm
  rw [hx_mk]
  unfold mkScalar
  rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, HahnSeries.coeff_single_mul, sub_zero]

private theorem monomR1_pow_w10 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP p q)
    (k : ℕ) :
    monomR1 p q hq0 hqp ^ k =
      monomR1 p ((k : ℚ) * q) (mul_nonneg (Nat.cast_nonneg k) hq0)
        (isZInvP_mul (isZInvP_intCast p k) hqp) := by
  induction k with
  | zero =>
    rw [pow_zero]; unfold monomR1
    change mkR1 p 1 (inR1_one p) = mkR1 p (tQ p (((0 : ℕ) : ℚ) * q)) _
    rw [mkR1_eq_iff]; intro r _; simp only [Nat.cast_zero, zero_mul]; unfold tQ; rfl
  | succ k ih =>
    rw [pow_succ, ih]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]
    intro r _; unfold tQ; rw [HahnSeries.single_mul_single, one_mul]
    have heq : (k : ℚ) * q + q = ((k + 1 : ℕ) : ℚ) * q := by push_cast; ring
    rw [heq]

private theorem r1ValGe_of_monom (p : ℕ) [Fact p.Prime] (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP p q) :
    R1ValGe p q (monomR1 p q hq0 hqp) := fun r _ hr => by
  unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]

private theorem r1ValGe_sum_w10 {ι : Type*} (p : ℕ) [Fact p.Prime] (a : ℚ) (s : Finset ι)
    (g : ι → R1Quot p) (hg : ∀ i ∈ s, R1ValGe p a (g i)) :
    R1ValGe p a (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact r1ValGe_zero p a
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact r1ValGe_add p (hg x (Finset.mem_insert_self x s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem r1ValGe_pow_w10 (p : ℕ) [Fact p.Prime] {a : ℚ} {x : R1Quot p}
    (hx : R1ValGe p a x) (k : ℕ) : R1ValGe p ((k : ℚ) * a) (x ^ k) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact r1ValGe_zero_all p 1
  | succ k ih =>
    rw [pow_succ]
    have h := r1ValGe_mul p ih hx
    have heq : (k : ℚ) * a + a = ((k + 1 : ℕ) : ℚ) * a := by push_cast; ring
    rwa [heq] at h

private theorem r1_eq_zero_of_valGe_ge_one (p : ℕ) [Fact p.Prime] {a : ℚ} (ha : 1 ≤ a) {x : R1Quot p}
    (hx : R1ValGe p a x) : x = 0 :=
  (r1ValGe_one_iff_eq_zero p).mp (r1ValGe_mono p ha hx)

private theorem r1ValGe_char2_sq_iff (x : R1Quot 2) (a : ℚ) (ha : a ≤ 1 / 2) :
    R1ValGe 2 (2 * a) (x ^ 2) ↔ R1ValGe 2 a x := by
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
  have hfx_in : InR1 2 fx.1 := fx.2
  have hx_mk : x = mkR1 2 fx.1 hfx_in := hfx.symm
  constructor
  · intro h2 q hq1 hqlt
    have h2q_lt1 : 2 * q < 1 := by linarith
    have h := h2 (2 * q) h2q_lt1 (by linarith)
    rw [hx_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime 2 fx.1 (2 * q)] at h
    have hdiv : (2 : ℚ) * q / ((2 : ℕ) : ℚ) = q := by norm_num
    rw [hdiv] at h
    rw [hx_mk, r1Coeff_mkR1]; exact h
  · intro h1
    have h := r1ValGe_pow_w10 2 h1 2
    simpa [Nat.cast_ofNat] using h

private theorem r1Coeff_sq_char2 (x : R1Quot 2) (q : ℚ) (hq : q < 1) :
    r1Coeff 2 q hq (x ^ 2) = r1Coeff 2 (q / 2) (by linarith) x := by
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
  have hfx_in : InR1 2 fx.1 := fx.2
  have hx_mk : x = mkR1 2 fx.1 hfx_in := hfx.symm
  rw [hx_mk, ← mkR1_pow, r1Coeff_mkR1, r1Coeff_mkR1, hahn_coeff_pow_prime 2 fx.1 q]
  norm_num

private theorem inR1Layer_sum_w10 {ι : Type*} (p M : ℕ) [Fact p.Prime] (s : Finset ι)
    (g : ι → R1Quot p) (hg : ∀ i ∈ s, InR1Layer p M (g i)) :
    InR1Layer p M (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact inR1Layer_zero p M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inR1Layer_add p M (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem r1_valGe_half_of_isInv2 {b : R1Quot 2}
    (hb : IsInvPElem 2 (R1Quot 2) b) :
    R1ValGe 2 ((1 : ℚ) / 2) b := by
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit 2 hb
  rw [hu]
  have h1 : R1ValGe 2 ((1 : ℚ) / 2)
      (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)) := by
    have := r1ValGe_of_monom 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
    simpa [pow_one] using this
  have h2 := r1ValGe_mul 2 h1 (r1ValGe_zero_all 2 (u : R1Quot 2))
  rwa [add_zero] at h2

private theorem r1_coeff_half_eq_one_of_isInv2 {b : R1Quot 2}
    (hb : IsInvPElem 2 (R1Quot 2) b) :
    r1Coeff 2 ((1 : ℚ) / 2) (by norm_num) b = 1 := by
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit 2 hb
  have hu0_ne : r1Coeff 2 0 one_pos (u : R1Quot 2) ≠ 0 := by
    intro h0
    obtain ⟨fu, hfu⟩ := Quotient.exists_rep (u : R1Quot 2)
    obtain ⟨fv, hfv⟩ := Quotient.exists_rep ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2)
    have hmul : (u : R1Quot 2) * ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = 1 := Units.mul_inv u
    have hfu_in : InR1 2 fu.1 := fu.2
    have hfv_in : InR1 2 fv.1 := fv.2
    have hu_mk : (u : R1Quot 2) = mkR1 2 fu.1 hfu_in := hfu.symm
    have hv_mk : ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = mkR1 2 fv.1 hfv_in := hfv.symm
    rw [hu_mk, hv_mk, ← mkR1_mul] at hmul
    have hc := congrArg (r1Coeff 2 0 one_pos) hmul
    rw [r1Coeff_mkR1, HahnSeries.coeff_mul] at hc
    have hfu0 : fu.1.coeff 0 = 0 := by rwa [hu_mk, r1Coeff_mkR1] at h0
    have hsum0 : ∑ t ∈ Finset.antidiagonal fu.1.isPWO_support fv.1.isPWO_support 0,
        fu.1.coeff t.1 * fv.1.coeff t.2 = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      rw [Finset.mem_antidiagonal] at ht
      have ht1 : 0 ≤ t.1 := (hfu_in.1 t.1 ht.1).1
      have ht2 : 0 ≤ t.2 := (hfv_in.1 t.2 ht.2.1).1
      have ht10 : t.1 = 0 := by linarith [ht.2.2]
      rw [ht10, hfu0, zero_mul]
    rw [hsum0] at hc
    change (0 : ZMod 2) = r1Coeff 2 0 one_pos (mkR1 2 1 (inR1_one 2)) at hc
    rw [r1Coeff_mkR1] at hc; simp at hc
  have hu0_one : r1Coeff 2 0 one_pos (u : R1Quot 2) = 1 := by
    have hcard : ∀ c : ZMod 2, c ≠ 0 → c = 1 := fun _ hc => zmod2_eq_one_of_ne_zero hc
    exact hcard _ hu0_ne
  obtain ⟨fu, hfu⟩ := Quotient.exists_rep (u : R1Quot 2)
  have hfu_in : InR1 2 fu.1 := fu.2
  have hu_mk : (u : R1Quot 2) = mkR1 2 fu.1 hfu_in := hfu.symm
  rw [hu, hu_mk]; unfold monomR1
  rw [← mkR1_mul, r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul, one_mul]; norm_num
  rwa [hu_mk, r1Coeff_mkR1] at hu0_one

/-! ## Section 1: Strict `CritStep2Rel` (`T`) Depth Jump & Infinite-`T`-Depth Dichotomy (`R1Quot 2` vs `RCrit 2`) -/

section CritStep2Dynamics

/-- Canonical `CritStep2Rel` map `T(b) = b * (1 + s)` on `R1Quot 2` (for any `s` with `s^2 = b`;
well-defined for every `b ∈ IsInvPElem 2 (R1Quot 2)` by `isInv2Elem_critStep_bijection_R1_and_RCrit`). -/
def critStep2 (b : R1Quot 2) : R1Quot 2 :=
  b * (1 + Classical.choose (R1_frobenius_surjective 2 b))

theorem critStep2_eq_of_sq {b s : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b) (hs : s ^ 2 = b) :
    critStep2 b = b * (1 + s) := by
  have hbij := (isInv2Elem_critStep_bijection_R1_and_RCrit.1.1 b hb).1
  obtain ⟨a, ha, huniq⟩ := hbij
  have h1 : CritStep2Rel (R1Quot 2) b (critStep2 b) :=
    ⟨Classical.choose (R1_frobenius_surjective 2 b),
      Classical.choose_spec (R1_frobenius_surjective 2 b), rfl⟩
  have h2 : CritStep2Rel (R1Quot 2) b (b * (1 + s)) := ⟨s, hs, rfl⟩
  rw [huniq _ h1, huniq _ h2]

theorem critStep2_iff_rel {b a : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b) :
    CritStep2Rel (R1Quot 2) b a ↔ a = critStep2 b := by
  constructor
  · rintro ⟨s, hs, rfl⟩; exact (critStep2_eq_of_sq hb hs).symm
  · rintro rfl
    exact ⟨Classical.choose (R1_frobenius_surjective 2 b),
      Classical.choose_spec (R1_frobenius_surjective 2 b), rfl⟩

theorem critStep2_isInv2 {b : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b) :
    IsInvPElem 2 (R1Quot 2) (critStep2 b) :=
  ((isInv2Elem_critStep_bijection_R1_and_RCrit.1.1 b hb).2 (critStep2 b)
    ((critStep2_iff_rel hb).mpr rfl)).1

theorem critStep2_split {b : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b) :
    SplitIsInv2 (R1Quot 2) (critStep2 b) :=
  (isInv2Elem_critStep_bijection_R1_and_RCrit.1.1 b hb).2 (critStep2 b)
    ((critStep2_iff_rel hb).mpr rfl)

theorem asExtEmbed_preserves_isInv2 {b : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b) :
    IsInvPElem 2 (R1Quot 2) (asExtEmbed 2 b) := by
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit 2 hb
  have hu' : IsUnit (asExtEmbed 2 (u : R1Quot 2)) := (Units.isUnit u).map (asExtEmbed 2)
  have hP_unit : IsUnit (pascalPN 2 1 1) := pascalPN_isUnit 2 1 1
  have hfac : asExtEmbed 2 b =
      monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) *
        ((hP_unit.unit⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) * asExtEmbed 2 (u : R1Quot 2) := by
    rw [hu, map_mul]
    have hP := asExtIter_invPow_mul_pascalPN_two 1 1
    simp only [asExtIter_one] at hP
    calc asExtEmbed 2 (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)) *
          asExtEmbed 2 (u : R1Quot 2)
        = (asExtEmbed 2 (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)) *
            pascalPN 2 1 1) * ((hP_unit.unit⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) *
            asExtEmbed 2 (u : R1Quot 2) := by
            rw [mul_assoc (asExtEmbed 2 _), show pascalPN 2 1 1 * ((hP_unit.unit⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = 1 from
              hP_unit.mul_val_inv, mul_one]
      _ = _ := by rw [hP]
  let v : (R1Quot 2)ˣ := hP_unit.unit⁻¹ * hu'.unit
  have hv_eq : asExtEmbed 2 b =
      monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) * (v : R1Quot 2) := by
    rw [hfac]; dsimp only [v]; rw [Units.val_mul, mul_assoc]; rfl
  rw [hv_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (· * ((v⁻¹ : (R1Quot 2)ˣ) : R1Quot 2)) h0
    rw [zero_mul, mul_assoc, Units.mul_inv, mul_one] at h1
    have hc := congrArg (r1Coeff 2 (1 / 2) (by norm_num)) h1
    rw [r1Coeff_zero] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  · rw [mul_pow, monomR1_pow_w10]
    have ht0 : monomR1 2 ((2 : ℕ) * (1 / (2 : ℚ) ^ 1)) (by positivity)
        (isZInvP_mul (isZInvP_intCast 2 2) (isZInvP_inv_pow_w10 2 1)) = 0 := by
      apply r1_eq_zero_of_valGe_ge_one 2 (a := 1) le_rfl
      have h := r1ValGe_of_monom 2 ((2 : ℕ) * (1 / (2 : ℚ) ^ 1)) (by positivity)
        (isZInvP_mul (isZInvP_intCast 2 2) (isZInvP_inv_pow_w10 2 1))
      simpa [show ((2 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ 1) = 1 by norm_num] using h
    rw [ht0, zero_mul]
  · intro y hy
    have hy_ge : R1ValGe 2 (1 / 2) y := (r1ValGe_char2_sq_iff y (1 / 2) le_rfl).mp (by
      rw [show 2 * ((1 : ℚ) / 2) = 1 by norm_num, hy]; exact r1ValGe_zero 2 1)
    have hdiv_t : monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) ∣ y := by
      rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => ?_, fun a ha1 halead => ?_⟩
      · have hc := congrArg (r1Coeff 2 (1 / 2) (by norm_num)) h0
        rw [r1Coeff_zero] at hc; unfold monomR1 at hc
        rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single_same] at hc
        exact (one_ne_zero hc).elim
      · have hlead : HasLeadingVal 2 (1 / 2) (by norm_num)
            (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)) :=
          ⟨by unfold monomR1; rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single_same]; exact one_ne_zero,
           fun r hr => by unfold monomR1; rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
        rw [leadingVal_unique 2 halead hlead]; exact hy_ge
    obtain ⟨r, hr⟩ := hdiv_t
    refine ⟨((v⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) * r, ?_⟩
    calc y = monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) * 1 * r := by
          rw [mul_one, hr]
      _ = monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) *
            ((v : R1Quot 2) * ((v⁻¹ : (R1Quot 2)ˣ) : R1Quot 2)) * r := by rw [Units.mul_inv]
      _ = _ := by ring

theorem asExtEmbed_critStep2 {b : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b) :
    asExtEmbed 2 (critStep2 b) = critStep2 (asExtEmbed 2 b) := by
  let s := Classical.choose (R1_frobenius_surjective 2 b)
  have hs : s ^ 2 = b := Classical.choose_spec (R1_frobenius_surjective 2 b)
  have h1 : critStep2 b = b * (1 + s) := critStep2_eq_of_sq hb hs
  have h2 : (asExtEmbed 2 s) ^ 2 = asExtEmbed 2 b := by rw [← map_pow, hs]
  rw [h1, map_mul, map_add, map_one, critStep2_eq_of_sq (asExtEmbed_preserves_isInv2 hb) h2]

/-- **HEADLINE THEOREM 1A (Exact `minLayer` Strict Jump Under `CritStep2Rel` in `R1Quot 2`):**
For EVERY `b ∈ IsInvPElem 2 (R1Quot 2)` with exact minimal layer `M ≥ 1`
(`InR1Layer 2 M b ∧ ¬ InR1Layer 2 (M - 1) b`), `critStep2 b = b * (1 + √b)` lies in layer `M + 1`
and NOT in layer `M` (`minLayer(T(b)) = minLayer(b) + 1`)! -/
theorem critStep2_minLayer_strict_growth (M : ℕ) (hM : 1 ≤ M) {b : R1Quot 2}
    (hb : IsInvPElem 2 (R1Quot 2) b)
    (hb_in : InR1Layer 2 M b) (hb_not : ¬ InR1Layer 2 (M - 1) b) :
    InR1Layer 2 (M + 1) (critStep2 b) ∧ ¬ InR1Layer 2 M (critStep2 b) := by
  let s0 := Classical.choose (R1_frobenius_surjective 2 b)
  have hs0 : s0 ^ 2 = b := Classical.choose_spec (R1_frobenius_surjective 2 b)
  -- Replace `s0` by its truncation `s` strictly below `1/2` (same square `b`, AND `InR1Layer 2 (M+1) s`!):
  obtain ⟨fb, hfb⟩ := Quotient.exists_rep b
  have hfb_in : InR1 2 fb.1 := fb.2
  have hb_mk : b = mkR1 2 fb.1 hfb_in := hfb.symm
  -- Build exact square root `s` from coefficients of `b` at `r / 2^M` (`r < 2^M`)!
  let s : R1Quot 2 := ∑ r : Fin (2 ^ M),
    mkScalar 2 (r1Coeff 2 ((r.1 : ℚ) / (2 : ℚ) ^ M)
      (by rw [div_lt_one (by positivity)]; exact_mod_cast r.isLt) b) *
      monomR1 2 ((r.1 : ℚ) / (2 : ℚ) ^ (M + 1)) (by positivity) ⟨r.1, M + 1, by simp⟩
  have hs_in : InR1Layer 2 (M + 1) s := by
    apply inR1Layer_sum_w10 2 (M + 1)
    intro r _
    apply inR1Layer_mul 2 (M + 1)
    · intro q hq1 hne
      unfold mkScalar at hne; rw [r1Coeff_mkR1, HahnSeries.coeff_single] at hne
      split_ifs at hne with hq0
      · exact ⟨0, by rw [hq0]; simp⟩
      · exact (hne rfl).elim
    · intro q hq1 hne
      unfold monomR1 at hne; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
      split_ifs at hne with hqr
      · exact ⟨r.1, hqr⟩
      · exact (hne rfl).elim
  have hs_coeff : ∀ q (hq1 : q < 1),
      r1Coeff 2 q hq1 s = if h : 2 * q < 1 then r1Coeff 2 (2 * q) h b else 0 := by
    intro q hq1
    dsimp only [s]; rw [r1Coeff_sum_w10]
    by_cases h2q : 2 * q < 1
    · rw [dite_eq_left h2q]
      by_cases h2qM : ∃ r : Fin (2 ^ M), (r.1 : ℚ) / (2 : ℚ) ^ M = 2 * q
      · obtain ⟨r₀, hr₀⟩ := h2qM
        rw [Finset.sum_eq_single r₀]
        · rw [r1Coeff_mkScalar_mul_w10]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
          have hq_eq : q = (r₀.1 : ℚ) / (2 : ℚ) ^ (M + 1) := by
            rw [pow_succ (2 : ℚ) M, ← div_div]; linarith [hr₀]
          rw [ite_eq_left hq_eq, mul_one]
          congr 1
        · intro r _ hr_ne
          rw [r1Coeff_mkScalar_mul_w10]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
          have hq_ne : q ≠ (r.1 : ℚ) / (2 : ℚ) ^ (M + 1) := by
            intro hEq
            apply hr_ne; apply Fin.ext
            have h1 : (r.1 : ℚ) / (2 : ℚ) ^ M = 2 * q := by rw [hEq, pow_succ (2 : ℚ) M]; ring
            have h2 : (r.1 : ℚ) / (2 : ℚ) ^ M = (r₀.1 : ℚ) / (2 : ℚ) ^ M := h1.trans hr₀.symm
            have h3 : (r.1 : ℚ) = (r₀.1 : ℚ) := by
              have hm := congrArg (· * (2 : ℚ) ^ M) h2
              rwa [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hm
            exact_mod_cast h3
          rw [ite_eq_right hq_ne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
      · have hb0 : r1Coeff 2 (2 * q) h2q b = 0 := by
          by_contra hne
          obtain ⟨r, hr⟩ := inR1Layer_two_elim hb_in h2q hne
          have hr_lt : r < 2 ^ M := by
            have : (r : ℚ) < (2 : ℚ) ^ M := by
              have h1 : (r : ℚ) / (2 : ℚ) ^ M < 1 := hr ▸ h2q
              rwa [div_lt_one (by positivity)] at h1
            exact_mod_cast this
          exact h2qM ⟨⟨r, hr_lt⟩, hr.symm⟩
        rw [hb0]
        apply Finset.sum_eq_zero; intro r _
        rw [r1Coeff_mkScalar_mul_w10]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        have hq_ne : q ≠ (r.1 : ℚ) / (2 : ℚ) ^ (M + 1) := by
          intro hEq; apply h2qM; refine ⟨r, ?_⟩; rw [hEq, pow_succ (2 : ℚ) M]; ring
        rw [ite_eq_right hq_ne, mul_zero]
    · rw [dite_eq_right h2q]
      apply Finset.sum_eq_zero; intro r _
      rw [r1Coeff_mkScalar_mul_w10]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
      have hq_ne : q ≠ (r.1 : ℚ) / (2 : ℚ) ^ (M + 1) := by
        intro hEq
        have hlt : (r.1 : ℚ) / (2 : ℚ) ^ M < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast r.isLt
        have : 2 * q = (r.1 : ℚ) / (2 : ℚ) ^ M := by rw [hEq, pow_succ (2 : ℚ) M]; ring
        linarith
      rw [ite_eq_right hq_ne, mul_zero]
  have hs_sq : s ^ 2 = b := by
    apply r1Quot_ext_coeff_w10 2
    intro q hq1
    rw [r1Coeff_sq_char2, hs_coeff]
    have h2 : 2 * (q / 2) < 1 := by linarith
    rw [dite_eq_left h2]
    congr 1; ring
  have hT_eq : critStep2 b = b + b * s := by
    rw [critStep2_eq_of_sq hb hs_sq, mul_add, mul_one]
  constructor
  · rw [hT_eq]
    exact inR1Layer_add 2 (M + 1) (inR1Layer_mono 2 (Nat.le_succ M) hb_in)
      (inR1Layer_mul 2 (M + 1) (inR1Layer_mono 2 (Nat.le_succ M) hb_in) hs_in)
  · intro hlayerM
    -- Pick the SMALLEST odd `r₀ < 2^M` with `r1Coeff 2 (r₀ / 2^M) b ≠ 0`!
    classical
    let S : Finset ℕ := (Finset.range (2 ^ M)).filter fun r =>
      ¬ (2 ∣ r) ∧ ∃ (hr : r < 2 ^ M),
        r1Coeff 2 ((r : ℚ) / (2 : ℚ) ^ M)
          (by rw [div_lt_one (by positivity)]; exact_mod_cast hr) b ≠ 0
    have hSne : S.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      apply hb_not
      intro q hq1 hne
      obtain ⟨r, hr⟩ := inR1Layer_two_elim hb_in hq1 hne
      have hr_lt : r < 2 ^ M := by
        have : (r : ℚ) < (2 : ℚ) ^ M := by
          have h1 : (r : ℚ) / (2 : ℚ) ^ M < 1 := hr ▸ hq1
          rwa [div_lt_one (by positivity)] at h1
        exact_mod_cast this
      by_cases hdiv : 2 ∣ r
      · obtain ⟨k, hk⟩ := hdiv
        refine ⟨k, ?_⟩
        have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel hM]
        rw [hr, hk, Nat.cast_mul, Nat.cast_ofNat, hpow]; field_simp
      · have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hdiv, hr_lt, by
          rwa [r1Coeff_congr 2 _ hq1 hr.symm]⟩
        rw [hEmp] at hmem; exact (Finset.notMem_empty r hmem).elim
    let r₀ := S.min' hSne
    have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hSne
    have hr₀_lt : r₀ < 2 ^ M := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
    have hr₀_odd : ¬ (2 ∣ r₀) := (Finset.mem_filter.mp hr₀_mem).2.1
    have hr₀_ne : r1Coeff 2 ((r₀ : ℚ) / (2 : ℚ) ^ M)
        (by rw [div_lt_one (by positivity)]; exact_mod_cast hr₀_lt) b ≠ 0 :=
      (Finset.mem_filter.mp hr₀_mem).2.2.choose_spec
    -- Target exponent `qStar = 1/2 + r₀ / 2^(M+1) = (2^M + r₀) / 2^(M+1) < 1`!
    let qStar : ℚ := (1 : ℚ) / 2 + (r₀ : ℚ) / (2 : ℚ) ^ (M + 1)
    have hqStar_lt1 : qStar < 1 := by
      dsimp only [qStar]
      have hlt : (r₀ : ℚ) / (2 : ℚ) ^ M < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hr₀_lt
      rw [pow_succ (2 : ℚ) M, ← div_div]; linarith
    have hqStar_notM : ¬ ∃ k : ℕ, qStar = (k : ℚ) / (2 : ℚ) ^ M := by
      rintro ⟨k, hk⟩
      have hcross : (2 : ℚ) ^ M + (r₀ : ℚ) = (k : ℚ) * 2 := by
        dsimp only [qStar] at hk
        have hm := congrArg (· * (2 : ℚ) ^ (M + 1)) hk
        rw [add_mul, pow_succ (2 : ℚ) M, div_mul_cancel₀ _ (by positivity)] at hm
        have h1 : (1 : ℚ) / 2 * ((2 : ℚ) ^ M * 2) = (2 : ℚ) ^ M := by ring
        have h2 : (k : ℚ) / (2 : ℚ) ^ M * ((2 : ℚ) ^ M * 2) = (k : ℚ) * 2 := by
          rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
        rw [h1, h2] at hm; exact hm
      have hnat : 2 ^ M + r₀ = k * 2 := by exact_mod_cast hcross
      have h2pow : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
      have hdvd : 2 ∣ r₀ := (Nat.dvd_add_right h2pow).mp ⟨k, by linarith⟩
      exact hr₀_odd hdvd
    -- Compute `r1Coeff 2 qStar hqStar_lt1 (critStep2 b) = 1 ≠ 0`!
    have hb_qStar : r1Coeff 2 qStar hqStar_lt1 b = 0 := by
      by_contra hne; exact hqStar_notM (hb_in qStar hqStar_lt1 hne)
    obtain ⟨fs, hfs⟩ := Quotient.exists_rep s
    have hfs_in : InR1 2 fs.1 := fs.2
    have hs_mk : s = mkR1 2 fs.1 hfs_in := hfs.symm
    have hbs_coeff : r1Coeff 2 qStar hqStar_lt1 (b * s) = 1 := by
      rw [hb_mk, hs_mk, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul]
      have hb_half : fb.1.coeff (1 / 2) = 1 := by
        have := r1_coeff_half_eq_one_of_isInv2 hb; rwa [hb_mk, r1Coeff_mkR1] at this
      have hs_r0 : fs.1.coeff ((r₀ : ℚ) / (2 : ℚ) ^ (M + 1)) = 1 := by
        have hlt_r0 : (r₀ : ℚ) / (2 : ℚ) ^ (M + 1) < 1 := by
          have : (r₀ : ℚ) / (2 : ℚ) ^ M < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hr₀_lt
          rw [pow_succ (2 : ℚ) M, ← div_div]; linarith
        have h1 := hs_coeff ((r₀ : ℚ) / (2 : ℚ) ^ (M + 1)) hlt_r0
        have h2lt : 2 * ((r₀ : ℚ) / (2 : ℚ) ^ (M + 1)) < 1 := by
          have : (r₀ : ℚ) / (2 : ℚ) ^ M < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hr₀_lt
          rw [pow_succ (2 : ℚ) M, ← div_div]; linarith
        rw [dite_eq_left h2lt] at h1
        have heq2 : 2 * ((r₀ : ℚ) / (2 : ℚ) ^ (M + 1)) = (r₀ : ℚ) / (2 : ℚ) ^ M := by
          rw [pow_succ (2 : ℚ) M]; ring
        have hne : r1Coeff 2 ((r₀ : ℚ) / (2 : ℚ) ^ (M + 1)) hlt_r0 s ≠ 0 := by
          rw [h1, r1Coeff_congr 2 h2lt _ heq2]; exact hr₀_ne
        have hcard : ∀ c : ZMod 2, c ≠ 0 → c = 1 := fun _ hc => zmod2_eq_one_of_ne_zero hc
        have h1s := hcard _ hne
        rwa [hs_mk, r1Coeff_mkR1] at h1s
      have hmem : ((1 : ℚ) / 2, (r₀ : ℚ) / (2 : ℚ) ^ (M + 1)) ∈
          Finset.antidiagonal fb.1.isPWO_support fs.1.isPWO_support qStar := by
        rw [Finset.mem_antidiagonal]
        exact ⟨(HahnSeries.mem_support _ _).mpr (by rw [hb_half]; exact one_ne_zero),
          (HahnSeries.mem_support _ _).mpr (by rw [hs_r0]; exact one_ne_zero), rfl⟩
      rw [Finset.sum_eq_single ((1 : ℚ) / 2, (r₀ : ℚ) / (2 : ℚ) ^ (M + 1))]
      · rw [hb_half, hs_r0, mul_one]
      · intro t ht hne
        rw [Finset.mem_antidiagonal] at ht
        have ht1_nn : 0 ≤ t.1 := (hfb_in.1 t.1 ht.1).1
        have ht2_nn : 0 ≤ t.2 := (hfs_in.1 t.2 ht.2.1).1
        have ht1_lt1 : t.1 < 1 := by linarith [ht.2.2]
        have ht2_lt1 : t.2 < 1 := by linarith [ht.2.2]
        have ht1_ge : (1 : ℚ) / 2 ≤ t.1 := by
          by_contra hlt; push Not at hlt
          have h0 := r1_valGe_half_of_isInv2 hb t.1 ht1_lt1 hlt
          rw [hb_mk, r1Coeff_mkR1] at h0
          exact ((HahnSeries.mem_support _ _).mp ht.1) h0
        have ht2_le : t.2 ≤ (r₀ : ℚ) / (2 : ℚ) ^ (M + 1) := by dsimp only [qStar] at ht; linarith [ht.2.2]
        -- Since `t.1 ∈ Layer M` and `t.1 + t.2 = qStar ∉ Layer M`, `t.2` MUST have odd numerator over `2^(M+1)`!
        have ht1_M : ∃ k₁ : ℕ, t.1 = (k₁ : ℚ) / (2 : ℚ) ^ M :=
          inR1Layer_two_elim hb_in ht1_lt1 (by rw [hb_mk, r1Coeff_mkR1]; exact (HahnSeries.mem_support _ _).mp ht.1)
        have ht2_M1 : ∃ k₂ : ℕ, t.2 = (k₂ : ℚ) / (2 : ℚ) ^ (M + 1) :=
          inR1Layer_two_elim hs_in ht2_lt1 (by rw [hs_mk, r1Coeff_mkR1]; exact (HahnSeries.mem_support _ _).mp ht.2.1)
        obtain ⟨k₁, hk₁⟩ := ht1_M
        obtain ⟨k₂, hk₂⟩ := ht2_M1
        have hk2_odd : ¬ (2 ∣ k₂) := by
          rintro ⟨m₂, hm₂⟩
          apply hqStar_notM
          refine ⟨k₁ + m₂, ?_⟩
          rw [← ht.2.2, hk₁, hk₂, hm₂, Nat.cast_mul, Nat.cast_ofNat, pow_succ (2 : ℚ) M, Nat.cast_add]
          field_simp
        have hk2_lt_pow : k₂ < 2 ^ M := by
          have h1 : (k₂ : ℚ) / (2 : ℚ) ^ (M + 1) ≤ (r₀ : ℚ) / (2 : ℚ) ^ (M + 1) := hk₂ ▸ ht2_le
          have h2 : (k₂ : ℚ) ≤ (r₀ : ℚ) := (div_le_div_iff_of_pos_right (by positivity)).mp h1
          have hk2_le : k₂ ≤ r₀ := by exact_mod_cast h2
          omega
        -- Check `k₂ ∈ S`!
        have h2t2_lt1 : 2 * t.2 < 1 := by
          rw [hk₂, pow_succ (2 : ℚ) M, ← div_div]; have : (k₂ : ℚ) / (2 : ℚ) ^ M < 1 := by
            rw [div_lt_one (by positivity)]; exact_mod_cast hk2_lt_pow
          linarith
        have hcoeff_s : r1Coeff 2 t.2 ht2_lt1 s ≠ 0 := by
          rw [hs_mk, r1Coeff_mkR1]; exact (HahnSeries.mem_support _ _).mp ht.2.1
        rw [hs_coeff t.2 ht2_lt1, dite_eq_left h2t2_lt1] at hcoeff_s
        have h2t2_eq : 2 * t.2 = (k₂ : ℚ) / (2 : ℚ) ^ M := by rw [hk₂, pow_succ (2 : ℚ) M]; ring
        have hk2_mem : k₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2_lt_pow, hk2_odd, hk2_lt_pow, by
          rwa [r1Coeff_congr 2 _ h2t2_lt1 h2t2_eq.symm]⟩
        have hr0_le : r₀ ≤ k₂ := Finset.min'_le S k₂ hk2_mem
        have hk2_eq : k₂ = r₀ := by
          have : (k₂ : ℚ) ≤ (r₀ : ℚ) := (div_le_div_iff_of_pos_right (by positivity)).mp (hk₂ ▸ ht2_le)
          have : k₂ ≤ r₀ := by exact_mod_cast this
          omega
        exfalso; apply hne; ext
        · dsimp only [qStar] at ht; rw [hk₂, hk2_eq] at ht; linarith [ht.2.2]
        · rw [hk₂, hk2_eq]
      · intro hnot; exact absurd hmem hnot
    have hcoeff_T : r1Coeff 2 qStar hqStar_lt1 (critStep2 b) ≠ 0 := by
      rw [hT_eq, r1Coeff_add_w10, hb_qStar, zero_add, hbs_coeff]; exact one_ne_zero
    exact hqStar_notM (hlayerM qStar hqStar_lt1 hcoeff_T)

/-- **HEADLINE THEOREM 1B (Zero Infinite Backward `CritStep2Rel`-Chains in `R1Quot 2`):**
Because `minLayer(T(b)) = minLayer(b) + 1` strictly increases by `1` at every `CritStep2Rel` step,
`R1Quot 2` has **ZERO** infinite backward `CritStep2Rel`-chains! -/
theorem R1_no_infinite_critStep2_chain :
    ¬ ∃ f : ℕ → R1Quot 2,
        (∀ n, IsInvPElem 2 (R1Quot 2) (f n)) ∧
        (∀ n, CritStep2Rel (R1Quot 2) (f (n + 1)) (f n)) := by
  classical
  rintro ⟨f, hinv, hstep⟩
  -- For every `n`, let `L n := Nat.find (exists_inR1Layer 2 (f n))`!
  let L : ℕ → ℕ := fun n => Nat.find (exists_inR1Layer 2 (f n))
  have hL_pos : ∀ n, 1 ≤ L n := by
    intro n
    by_contra h0
    have hL0 : L n = 0 := by omega
    have hlay := Nat.find_spec (exists_inR1Layer 2 (f n))
    rw [show Nat.find (exists_inR1Layer 2 (f n)) = 0 from hL0] at hlay
    have hc := r1_coeff_half_eq_one_of_isInv2 (hinv n)
    obtain ⟨r, hr⟩ := hlay (1 / 2) (by norm_num) (by rw [hc]; exact one_ne_zero)
    rw [pow_zero, div_one] at hr
    have h1 : (1 : ℚ) = 2 * (r : ℚ) := by linarith
    have h2 : 1 = 2 * r := by exact_mod_cast h1
    omega
  have hL_drop : ∀ n, L (n + 1) + 1 = L n := by
    intro n
    have hf_eq : f n = critStep2 (f (n + 1)) := (critStep2_iff_rel (hinv (n + 1))).mp (hstep n)
    have hlay_next : InR1Layer 2 (L (n + 1)) (f (n + 1)) := Nat.find_spec (exists_inR1Layer 2 (f (n + 1)))
    have hnot_next : ¬ InR1Layer 2 (L (n + 1) - 1) (f (n + 1)) :=
      Nat.find_min (exists_inR1Layer 2 (f (n + 1))) (by
        have hpos := hL_pos (n + 1); dsimp only [L] at hpos ⊢; omega)
    have hgrow := critStep2_minLayer_strict_growth (L (n + 1)) (hL_pos (n + 1))
      (hinv (n + 1)) hlay_next hnot_next
    rw [← hf_eq] at hgrow
    have hle : L n ≤ L (n + 1) + 1 := Nat.find_min' (exists_inR1Layer 2 (f n)) hgrow.1
    have hgt : L (n + 1) < L n := by
      by_contra hle2; push Not at hle2
      exact hgrow.2 (inR1Layer_mono 2 hle2 (Nat.find_spec (exists_inR1Layer 2 (f n))))
    omega
  have hL_bound : ∀ k, L k + k = L 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => have := hL_drop k; omega
  have hbad := hL_bound (L 0 + 1)
  omega

/-- Pure-dyadic perturbation `w_J = ∑_{r ∈ J} (t^{1/2 - 1/2^r} + t^{1/2 - 1/2^{r+1}})` in `R1Quot 2`
for any finite subset `J ⊂ {r ∈ ℕ | r ≥ 2}`. -/
def dyadicW (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r) : R1Quot 2 :=
  ∑ r ∈ J.attach,
    (monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r.1)
        (by
          have hr : 2 ≤ r.1 := hJ r.1 r.2
          have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ r.1 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
          have hdiv : (1 : ℚ) / (2 : ℚ) ^ r.1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
          linarith)
        (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 r.1)) +
     monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ (r.1 + 1))
        (by
          have hr : 2 ≤ r.1 := hJ r.1 r.2
          have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ (r.1 + 1) := le_trans (by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
          have hdiv : (1 : ℚ) / (2 : ℚ) ^ (r.1 + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
          linarith)
        (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 (r.1 + 1))))

private theorem dyadicW_valGe_quarter (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r) :
    R1ValGe 2 ((1 : ℚ) / 4) (dyadicW J hJ) := by
  unfold dyadicW
  apply r1ValGe_sum_w10 2 (1 / 4)
  intro r _
  have hr : 2 ≤ r.1 := hJ r.1 r.2
  have h1 : (1 : ℚ) / 4 ≤ 1 / 2 - 1 / (2 : ℚ) ^ r.1 := by
    have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ r.1 := by
      have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ r.1 := pow_le_pow_right₀ (by norm_num) hr
      norm_num at this; exact this
    have : (1 : ℚ) / (2 : ℚ) ^ r.1 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have h2 : (1 : ℚ) / 4 ≤ 1 / 2 - 1 / (2 : ℚ) ^ (r.1 + 1) := by
    have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (r.1 + 1) := by
      have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (r.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have : (1 : ℚ) / (2 : ℚ) ^ (r.1 + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  exact r1ValGe_add 2 (r1ValGe_mono 2 h1 (r1ValGe_of_monom 2 _ _ _))
    (r1ValGe_mono 2 h2 (r1ValGe_of_monom 2 _ _ _))

private theorem dyadicW_pow_four (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r) :
    (dyadicW J hJ) ^ 4 = 0 := by
  apply r1_eq_zero_of_valGe_ge_one 2 (a := (4 : ℕ) * ((1 : ℚ) / 4)) (by norm_num)
  exact r1ValGe_pow_w10 2 (dyadicW_valGe_quarter J hJ) 4

/-- Explicit 4-term pure-dyadic fixed point `b_J = t^{1/2} * (1 + w_J + w_J^2 + w_J^3) ∈ R1Quot 2`
satisfying `b_J * (1 + w_J) = t^{1/2}` and `asExtEmbed 2 b_J = critStep2 b_J`! -/
def dyadicFixedPt (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r) : R1Quot 2 :=
  let w := dyadicW J hJ
  monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) *
    (1 + w + w ^ 2 + w ^ 3)

theorem dyadicFixedPt_mul_one_add_w (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r) :
    dyadicFixedPt J hJ * (1 + dyadicW J hJ) =
      monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) := by
  unfold dyadicFixedPt; dsimp only
  set w := dyadicW J hJ
  have hinv : (1 + w + w ^ 2 + w ^ 3) * (1 + w) = 1 := by
    have h1 : (1 + w + w ^ 2 + w ^ 3) * (1 + w) =
        1 + (w + w) + (w ^ 2 + w ^ 2) + (w ^ 3 + w ^ 3) + w ^ 4 := by ring
    rw [h1, r1_char2_add_self, r1_char2_add_self, r1_char2_add_self, dyadicW_pow_four,
      add_zero, add_zero, add_zero, add_zero]
  rw [mul_assoc, hinv, mul_one]

theorem dyadicFixedPt_isInv2 (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r) :
    IsInvPElem 2 (R1Quot 2) (dyadicFixedPt J hJ) := by
  set w := dyadicW J hJ
  have hunit : (1 + w + w ^ 2 + w ^ 3) * (1 + w) = 1 := by
    have h1 : (1 + w + w ^ 2 + w ^ 3) * (1 + w) =
        1 + (w + w) + (w ^ 2 + w ^ 2) + (w ^ 3 + w ^ 3) + w ^ 4 := by ring
    rw [h1, r1_char2_add_self, r1_char2_add_self, r1_char2_add_self, dyadicW_pow_four,
      add_zero, add_zero, add_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (· * (1 + w)) h0
    rw [zero_mul, dyadicFixedPt_mul_one_add_w] at h1
    have hc := congrArg (r1Coeff 2 (1 / 2) (by norm_num)) h1
    rw [r1Coeff_zero] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  · unfold dyadicFixedPt; dsimp only
    rw [mul_pow, monomR1_pow_w10]
    have ht0 : monomR1 2 ((2 : ℕ) * (1 / (2 : ℚ) ^ 1)) (by positivity)
        (isZInvP_mul (isZInvP_intCast 2 2) (isZInvP_inv_pow_w10 2 1)) = 0 := by
      apply r1_eq_zero_of_valGe_ge_one 2 (a := 1) le_rfl
      have h := r1ValGe_of_monom 2 ((2 : ℕ) * (1 / (2 : ℚ) ^ 1)) (by positivity)
        (isZInvP_mul (isZInvP_intCast 2 2) (isZInvP_inv_pow_w10 2 1))
      simpa [show ((2 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ 1) = 1 by norm_num] using h
    rw [ht0, zero_mul]
  · intro y hy
    have hy_ge : R1ValGe 2 (1 / 2) y := (r1ValGe_char2_sq_iff y (1 / 2) le_rfl).mp (by
      rw [show 2 * ((1 : ℚ) / 2) = 1 by norm_num, hy]; exact r1ValGe_zero 2 1)
    have hdiv_t : monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) ∣ y := by
      rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => ?_, fun a ha1 halead => ?_⟩
      · have hc := congrArg (r1Coeff 2 (1 / 2) (by norm_num)) h0
        rw [r1Coeff_zero] at hc; unfold monomR1 at hc
        rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single_same] at hc
        exact (one_ne_zero hc).elim
      · have hlead : HasLeadingVal 2 (1 / 2) (by norm_num)
            (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)) :=
          ⟨by unfold monomR1; rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single_same]; exact one_ne_zero,
           fun r hr => by unfold monomR1; rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
        rw [leadingVal_unique 2 halead hlead]; exact hy_ge
    obtain ⟨r, hr⟩ := hdiv_t
    refine ⟨(1 + w) * r, ?_⟩
    rw [← mul_assoc, dyadicFixedPt_mul_one_add_w, hr]

theorem dyadicFixedPt_not_split (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r) :
    ¬ SplitIsInv2 (R1Quot 2) (dyadicFixedPt J hJ) := by
  rintro ⟨_, z, hz⟩
  rw [r1_char2_sub] at hz
  set w := dyadicW J hJ
  have hunit : (1 + w + w ^ 2 + w ^ 3) * (1 + w) = 1 := by
    have h1 : (1 + w + w ^ 2 + w ^ 3) * (1 + w) =
        1 + (w + w) + (w ^ 2 + w ^ 2) + (w ^ 3 + w ^ 3) + w ^ 4 := by ring
    rw [h1, r1_char2_add_self, r1_char2_add_self, r1_char2_add_self, dyadicW_pow_four,
      add_zero, add_zero, add_zero, add_zero]
  -- Multiply `z^2 + b_J * z = 1` by `(1 + w)^2`: `(z*(1+w))^2 + t^{1/2}*(z*(1+w)) = (1 + w)^2 = 1 + w^2`!
  have h1 : (z * (1 + w)) ^ 2 - betaR1 2 * (z * (1 + w)) = 1 + w ^ 2 := by
    have hβ : betaR1 2 = monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) := by
      unfold betaR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    rw [r1_char2_sub, hβ, mul_pow, ← dyadicFixedPt_mul_one_add_w J hJ]
    calc z ^ 2 * (1 + w) ^ 2 + dyadicFixedPt J hJ * (1 + w) * (z * (1 + w))
        = (z ^ 2 + dyadicFixedPt J hJ * z) * (1 + w) ^ 2 := by ring
      _ = 1 * (1 + w) ^ 2 := by rw [hz]
      _ = 1 + w ^ 2 := by rw [one_mul, r1_char2_sq_add, one_pow]
  -- Notice `w^2 = ∑_{r ∈ J} (t^{1 - 1/2^{r-1}} + t^{1 - 1/2^r}) ∈ InH 2`!
  have hw2_inH : InH 2 (w ^ 2) := by
    have hterm : ∀ r : ℕ, 2 ≤ r →
        ∃ y : R1Quot 2, y ^ 2 - betaR1 2 * y =
          monomR1 2 (1 - 1 / (2 : ℚ) ^ (r - 1))
            (by
              have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (r - 1) := one_le_pow₀ (by norm_num)
              have : (1 : ℚ) / (2 : ℚ) ^ (r - 1) ≤ 1 := (div_le_one (by positivity)).mpr h2
              linarith)
            (isZInvP_sub (isZInvP_one 2) (isZInvP_inv_pow_w10 2 (r - 1))) +
          monomR1 2 (1 - 1 / (2 : ℚ) ^ r)
            (by
              have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ r := one_le_pow₀ (by norm_num)
              have : (1 : ℚ) / (2 : ℚ) ^ r ≤ 1 := (div_le_one (by positivity)).mpr h2
              linarith)
            (isZInvP_sub (isZInvP_one 2) (isZInvP_inv_pow_w10 2 r)) := by
      intro r hr
      refine ⟨monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r)
        (by
          have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ r := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
          have : (1 : ℚ) / (2 : ℚ) ^ r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
          linarith)
        (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 r)), ?_⟩
      rw [r1_char2_sub, monomR1_pow_w10]
      unfold betaR1 monomR1
      rw [← mkR1_mul, ← mkR1_add, ← mkR1_add, mkR1_eq_iff]
      intro q _
      rw [tQ, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
      have he1 : ((2 : ℕ) : ℚ) * (1 / 2 - 1 / (2 : ℚ) ^ r) = 1 - 1 / (2 : ℚ) ^ (r - 1) := by
        have hpow : (2 : ℚ) ^ r = (2 : ℚ) ^ (r - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow]; push_cast; field_simp
      have he2 : (1 - 1 / ((2 : ℕ) : ℚ)) + (1 / 2 - 1 / (2 : ℚ) ^ r) = 1 - 1 / (2 : ℚ) ^ r := by norm_num; ring
      rw [he1, he2]
    have hw2_eq : w ^ 2 = ∑ r ∈ J.attach,
        (monomR1 2 (1 - 1 / (2 : ℚ) ^ (r.1 - 1))
            (by
              have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (r.1 - 1) := one_le_pow₀ (by norm_num)
              have : (1 : ℚ) / (2 : ℚ) ^ (r.1 - 1) ≤ 1 := (div_le_one (by positivity)).mpr h2
              linarith)
            (isZInvP_sub (isZInvP_one 2) (isZInvP_inv_pow_w10 2 (r.1 - 1))) +
         monomR1 2 (1 - 1 / (2 : ℚ) ^ r.1)
            (by
              have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ r.1 := one_le_pow₀ (by norm_num)
              have : (1 : ℚ) / (2 : ℚ) ^ r.1 ≤ 1 := (div_le_one (by positivity)).mpr h2
              linarith)
            (isZInvP_sub (isZInvP_one 2) (isZInvP_inv_pow_w10 2 r.1))) := by
      have hsum_sq : ∀ {ι : Type} (s : Finset ι) (g : ι → R1Quot 2),
          (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := by
        classical
        intro ι s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r1_char2_sq_add, ih]
      dsimp only [w]; unfold dyadicW; rw [hsum_sq]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : 2 ≤ r.1 := hJ r.1 r.2
      rw [r1_char2_sq_add, monomR1_pow_w10, monomR1_pow_w10]
      congr 1 <;> (unfold monomR1; rw [mkR1_eq_iff]; intro q _; unfold tQ)
      · have he1 : ((2 : ℕ) : ℚ) * (1 / 2 - 1 / (2 : ℚ) ^ r.1) = 1 - 1 / (2 : ℚ) ^ (r.1 - 1) := by
          have hpow : (2 : ℚ) ^ r.1 = (2 : ℚ) ^ (r.1 - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow]; push_cast; field_simp
        rw [he1]
      · have he2 : ((2 : ℕ) : ℚ) * (1 / 2 - 1 / (2 : ℚ) ^ (r.1 + 1)) = 1 - 1 / (2 : ℚ) ^ r.1 := by
          rw [pow_succ (2 : ℚ) r.1]; push_cast; field_simp
        rw [he2]
    rw [hw2_eq]
    have hsum_inH : ∀ {ι : Type} (s : Finset ι) (g : ι → R1Quot 2),
        (∀ i ∈ s, InH 2 (g i)) → InH 2 (∑ i ∈ s, g i) := by
      classical
      intro ι s g hg; induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        obtain ⟨y₁, hy₁⟩ := hg a (Finset.mem_insert_self a s)
        obtain ⟨y₂, hy₂⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
        refine ⟨y₁ + y₂, ?_⟩
        rw [r1_char2_sub, r1_char2_sq_add, mul_add]
        rw [r1_char2_sub] at hy₁ hy₂
        linear_combination hy₁ + hy₂
    exact hsum_inH J.attach _ fun r _ => hterm r.1 (hJ r.1 r.2)
  -- Subtract `hw2_inH` from `h1` to get `1 ∈ InH 2`, contradicting `one_not_inH_w10 2`!
  obtain ⟨y, hy⟩ := hw2_inH
  apply one_not_inH_w10 2
  refine ⟨z * (1 + w) + y, ?_⟩
  rw [r1_char2_sub] at h1 hy ⊢
  rw [r1_char2_sq_add, mul_add]
  have h0 : w ^ 2 + w ^ 2 = 0 := r1_char2_add_self (w ^ 2)
  linear_combination h1 + hy + h0

private theorem asExtEmbed_dyadic_term_mod_half (r : ℕ) (hr : 2 ≤ r) :
    R1ValGe 2 ((1 : ℚ) / 2)
      (asExtEmbed 2
        (monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r)
            (by
              have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ r := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
              have : (1 : ℚ) / (2 : ℚ) ^ r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
              linarith)
            (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 r))) +
       monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r)
            (by
              have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ r := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
              have : (1 : ℚ) / (2 : ℚ) ^ r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
              linarith)
            (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 r)) +
       monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ (r + 1))
            (by
              have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ (r + 1) := le_trans (by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
              have : (1 : ℚ) / (2 : ℚ) ^ (r + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
              linarith)
            (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 (r + 1)))) := by
  -- Write `1/2 - 1/2^r = (2^(r-1) - 1) / 2^r` (note `2^(r-1) - 1` is ODD!).
  let k : ℕ := 2 ^ (r - 1) - 1
  have hk_odd : (k : ZMod 2) = 1 := by
    have hpow_even : 2 ∣ 2 ^ (r - 1) := dvd_pow_self 2 (by omega)
    have hpow_pos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
    have hk_mod : k % 2 = 1 := by dsimp only [k]; omega
    rw [← Nat.div_add_mod k 2, hk_mod]; push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  have heq_e : (1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r = (k : ℚ) / (2 : ℚ) ^ r := by
    dsimp only [k]
    have h1le : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hpow : (2 : ℚ) ^ r = (2 : ℚ) ^ (r - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]; field_simp
  -- Compute `asExtEmbed 2 (monomR1 (k / 2^r)) = (asExtGen 2 r) ^ k`!
  have himg : asExtEmbed 2
      (monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r)
        (by
          have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ r := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
          have : (1 : ℚ) / (2 : ℚ) ^ r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
          linarith)
        (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 r))) =
      (asExtGen 2 r) ^ k := by
    have hmon : monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r)
        (by
          have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ r := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
          have : (1 : ℚ) / (2 : ℚ) ^ r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
          linarith)
        (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 r)) =
        (monomR1 2 (1 / (2 : ℚ) ^ r) (by positivity) (isZInvP_inv_pow_w10 2 r)) ^ k := by
      rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
      have : (k : ℚ) * (1 / (2 : ℚ) ^ r) = (1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r := by rw [heq_e]; ring
      rw [this]; exact truncEq_refl _
    rw [hmon, map_pow]
    congr 1
    have h := asExtEmbed_monom 2 (q := 1 / (2 : ℚ) ^ r) (by positivity) (isZInvP_inv_pow_w10 2 r)
    rw [h, show (1 : ℚ) / (2 : ℚ) ^ r = ((1 : ℕ) : ℚ) / (2 : ℚ) ^ r by simp, asExtMonom_eq_two, pow_one]
  -- Expand `(asExtUnitInv 2 r) ^ k = 1 + k * t^{1/2^(r+1)} + rem` with `R1ValGe (2 / 2^(r+1)) rem`!
  let δ : ℚ := 1 / (2 : ℚ) ^ (r + 1)
  let x : R1Quot 2 := monomR1 2 δ (by positivity) (isZInvP_inv_pow_w10 2 (r + 1))
  have hx_ge : R1ValGe 2 δ x := r1ValGe_of_monom 2 _ _ _
  have hunit_exp : ∀ m : ℕ, ∃ rem : R1Quot 2,
      (asExtUnitInv 2 r) ^ m = 1 + mkScalar 2 (m : ZMod 2) * x + rem ∧ R1ValGe 2 (2 * δ) rem := by
    have hbase : ∃ rem1 : R1Quot 2, asExtUnitInv 2 r = 1 + x + rem1 ∧ R1ValGe 2 (2 * δ) rem1 := by
      let rem1 : R1Quot 2 := ∑ j ∈ (Finset.range (2 ^ (r + 1))).filter (2 ≤ ·), x ^ j
      have h2le : 2 ≤ 2 ^ (r + 1) := le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero r) 2)
      refine ⟨rem1, ?_, ?_⟩
      · unfold asExtUnitInv
        have hδ_eq : (((2 : ℕ) : ℚ) - 1) / ((2 : ℕ) : ℚ) ^ (r + 1) = δ := by dsimp only [δ]; norm_num
        have hgen_eq : ∀ j : ℕ,
            monomR1 2 ((((2 : ℕ) : ℚ) - 1) / ((2 : ℕ) : ℚ) ^ (r + 1)) (by positivity)
              (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast 2 2) (isZInvP_one 2)) (r + 1)) ^ j = x ^ j := by
          intro j; congr 1; unfold x monomR1; rw [mkR1_eq_iff, hδ_eq]; exact truncEq_refl _
        have hsum_eq : (∑ j ∈ Finset.range (2 ^ (r + 1)),
            monomR1 2 ((((2 : ℕ) : ℚ) - 1) / ((2 : ℕ) : ℚ) ^ (r + 1)) (by positivity)
              (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast 2 2) (isZInvP_one 2)) (r + 1)) ^ j) =
            ∑ j ∈ Finset.range (2 ^ (r + 1)), x ^ j := Finset.sum_congr rfl fun j _ => hgen_eq j
        rw [hsum_eq]
        have h0 : 0 ∈ Finset.range (2 ^ (r + 1)) := Finset.mem_range.mpr (by omega)
        have h1 : 1 ∈ (Finset.range (2 ^ (r + 1))).erase 0 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1, pow_zero, pow_one, ← add_assoc]
        congr 1; dsimp only [rem1]
        apply Finset.sum_congr
        · ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
        · intro _ _; rfl
      · apply r1ValGe_sum_w10 2 (2 * δ)
        intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
        have hle : 2 * δ ≤ (j : ℚ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) (by dsimp only [δ]; positivity)
        exact r1ValGe_mono 2 hle (r1ValGe_pow_w10 2 hx_ge j)
    obtain ⟨rem1, hrem1_eq, hrem1_ge⟩ := hbase
    intro m; induction m with
    | zero => refine ⟨0, by simp [mkScalar_zero], r1ValGe_zero 2 _⟩
    | succ m ih =>
      obtain ⟨rem, hrem_eq, hrem_ge⟩ := ih
      let rem' := rem1 + mkScalar 2 (m : ZMod 2) * (x * x) + mkScalar 2 (m : ZMod 2) * (x * rem1) +
        rem + rem * x + rem * rem1
      refine ⟨rem', ?_, ?_⟩
      · have hsc : mkScalar 2 ((m + 1 : ℕ) : ZMod 2) = mkScalar 2 (m : ZMod 2) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, mkScalar_add, mkScalar_one]
        rw [pow_succ, hrem_eq, hrem1_eq, hsc]; dsimp only [rem']; ring
      · have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
        have hxx : R1ValGe 2 (2 * δ) (x * x) := by
          have := r1ValGe_mul 2 hx_ge hx_ge; rwa [show δ + δ = 2 * δ by ring] at this
        have h1 : R1ValGe 2 (2 * δ) (mkScalar 2 (m : ZMod 2) * (x * x)) := by
          have := r1ValGe_mul 2 (r1ValGe_zero_all 2 (mkScalar 2 (m : ZMod 2))) hxx; rwa [zero_add] at this
        have h2 : R1ValGe 2 (2 * δ) (mkScalar 2 (m : ZMod 2) * (x * rem1)) :=
          r1ValGe_mono 2 (by linarith) (r1ValGe_mul 2 (r1ValGe_zero_all 2 (mkScalar 2 (m : ZMod 2)))
            (r1ValGe_mul 2 hx_ge hrem1_ge))
        have h3 : R1ValGe 2 (2 * δ) (rem * x) := r1ValGe_mono 2 (by linarith) (r1ValGe_mul 2 hrem_ge hx_ge)
        have h4 : R1ValGe 2 (2 * δ) (rem * rem1) := r1ValGe_mono 2 (by linarith) (r1ValGe_mul 2 hrem_ge hrem1_ge)
        exact r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2 hrem1_ge h1) h2) hrem_ge) h3) h4
  obtain ⟨rem, hrem_eq, hrem_ge⟩ := hunit_exp k
  rw [himg]; unfold asExtGen; rw [mul_pow, hrem_eq, hk_odd, mkScalar_one, one_mul, monomR1_pow_w10]
  set m1 := monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r)
    (by
      have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ r := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
      have : (1 : ℚ) / (2 : ℚ) ^ r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
      linarith)
    (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 r))
  set m2 := monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ (r + 1))
    (by
      have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ (r + 1) := le_trans (by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
      have : (1 : ℚ) / (2 : ℚ) ^ (r + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
      linarith)
    (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 (r + 1)))
  have hmk_eq : monomR1 2 ((k : ℚ) * (1 / ((2 : ℕ) : ℚ) ^ r)) (by positivity)
      (isZInvP_mul (isZInvP_intCast 2 k) (isZInvP_inv_pow_w10 2 r)) = m1 := by
    dsimp only [m1]; unfold monomR1; rw [mkR1_eq_iff]
    have : (k : ℚ) * (1 / ((2 : ℕ) : ℚ) ^ r) = 1 / 2 - 1 / (2 : ℚ) ^ r := by simp only [Nat.cast_ofNat]; rw [heq_e]; ring
    rw [this]; exact truncEq_refl _
  have hm1x : m1 * x = m2 := by
    dsimp only [m1, m2, x, δ]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]
    intro q _; unfold tQ; rw [HahnSeries.single_mul_single, one_mul]
    have heq : (1 / 2 - 1 / (2 : ℚ) ^ r) + 1 / (2 : ℚ) ^ (r + 1) = 1 / 2 - 1 / (2 : ℚ) ^ (r + 1) := by
      rw [pow_succ (2 : ℚ) r]; field_simp; ring
    rw [heq]
  rw [hmk_eq]
  have hcancel : m1 * (1 + x + rem) + m1 + m2 = m1 * rem := by
    calc m1 * (1 + x + rem) + m1 + m2 = (m1 + m1) + (m1 * x + m2) + m1 * rem := by ring
      _ = m1 * rem := by rw [hm1x, r1_char2_add_self, r1_char2_add_self, zero_add, zero_add]
  rw [hcancel]
  have hm1_ge : R1ValGe 2 (1 / 2 - 1 / (2 : ℚ) ^ r) m1 := r1ValGe_of_monom 2 _ _ _
  have hprod := r1ValGe_mul 2 hm1_ge hrem_ge
  have hsum_eq : (1 / 2 - 1 / (2 : ℚ) ^ r) + 2 * δ = 1 / 2 := by
    dsimp only [δ]; rw [pow_succ (2 : ℚ) r]; field_simp; ring
  rwa [hsum_eq] at hprod

/-- **HEADLINE THEOREM 1C (Exact Dyadic Fixed-Point Law `asExtEmbed 2 b_J = critStep2 b_J`):**
For EVERY finite subset `J ⊂ {r ∈ ℕ | r ≥ 2}`, the 4-term element `dyadicFixedPt J hJ` satisfies
`asExtEmbed 2 (dyadicFixedPt J hJ) = critStep2 (dyadicFixedPt J hJ)` identically in `R1Quot 2`! -/
theorem asExtEmbed_dyadicFixedPt_eq_critStep2 (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r) :
    asExtEmbed 2 (dyadicFixedPt J hJ) = critStep2 (dyadicFixedPt J hJ) := by
  set w := dyadicW J hJ
  set b := dyadicFixedPt J hJ
  set t12 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  set t14 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 2 2)
  -- Explicit square root `sW` of `w` (`sW^2 = w`):
  let sW : R1Quot 2 := ∑ r ∈ J.attach,
    (monomR1 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (r.1 + 1))
        (by
          have hr : 2 ≤ r.1 := hJ r.1 r.2
          have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (r.1 + 1) := le_trans (by norm_num : (4 : ℚ) ≤ (2 : ℚ) ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega))
          have : (1 : ℚ) / (2 : ℚ) ^ (r.1 + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
          linarith)
        (isZInvP_sub ⟨1, 2, by norm_num⟩ (isZInvP_inv_pow_w10 2 (r.1 + 1))) +
     monomR1 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (r.1 + 2))
        (by
          have hr : 2 ≤ r.1 := hJ r.1 r.2
          have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (r.1 + 2) := le_trans (by norm_num : (4 : ℚ) ≤ (2 : ℚ) ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega))
          have : (1 : ℚ) / (2 : ℚ) ^ (r.1 + 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
          linarith)
        (isZInvP_sub ⟨1, 2, by norm_num⟩ (isZInvP_inv_pow_w10 2 (r.1 + 2))))
  have hsW_sq : sW ^ 2 = w := by
    have hsum_sq : ∀ {ι : Type} (s : Finset ι) (g : ι → R1Quot 2),
        (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := by
      classical
      intro ι s g; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r1_char2_sq_add, ih]
    dsimp only [sW, w]; unfold dyadicW; rw [hsum_sq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [r1_char2_sq_add, monomR1_pow_w10, monomR1_pow_w10]
    congr 1 <;> (unfold monomR1; rw [mkR1_eq_iff]; intro q _; unfold tQ)
    · have : ((2 : ℕ) : ℚ) * (1 / 4 - 1 / (2 : ℚ) ^ (r.1 + 1)) = 1 / 2 - 1 / (2 : ℚ) ^ r.1 := by
        rw [pow_succ (2 : ℚ) r.1]; push_cast; field_simp; ring
      rw [this]
    · have : ((2 : ℕ) : ℚ) * (1 / 4 - 1 / (2 : ℚ) ^ (r.1 + 2)) = 1 / 2 - 1 / (2 : ℚ) ^ (r.1 + 1) := by
        rw [pow_succ (2 : ℚ) (r.1 + 1)]; push_cast; field_simp; ring
      rw [this]
  have hsW_ge : R1ValGe 2 (1 / 8) sW :=
    (r1ValGe_char2_sq_iff sW (1 / 8) (by norm_num)).mp (by
      rw [show 2 * ((1 : ℚ) / 8) = 1 / 4 by norm_num, hsW_sq]; exact dyadicW_valGe_quarter J hJ)
  -- Explicit square root `s` of `b`: `s = t^{1/4} * (1 + sW + sW^2 + ... + sW^7)` (since `sW^8 = 0`!):
  have hsW8 : sW ^ 8 = 0 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hsW_sq, dyadicW_pow_four]
  let invSW : R1Quot 2 := ∑ k ∈ Finset.range 8, sW ^ k
  have hinvSW_sq : invSW ^ 2 = 1 + w + w ^ 2 + w ^ 3 := by
    have hsum_sq : ∀ (n : ℕ), (∑ k ∈ Finset.range n, sW ^ k) ^ 2 = ∑ k ∈ Finset.range n, w ^ k := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, r1_char2_sq_add, ih, ← pow_mul,
          mul_comm n 2, pow_mul, hsW_sq]
    dsimp only [invSW]; rw [hsum_sq 8]
    have h0 : ∀ k, 4 ≤ k → w ^ k = 0 := by
      intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, dyadicW_pow_four, zero_mul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      h0 4 (by omega), h0 5 (by omega), h0 6 (by omega), h0 7 (by omega), add_zero]
  let s : R1Quot 2 := t14 * invSW
  have ht14_sq : t14 ^ 2 = t12 := by
    dsimp only [t14, t12]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
    norm_num; exact truncEq_refl _
  have hs_sq : s ^ 2 = b := by
    dsimp only [s, b, dyadicFixedPt]; rw [mul_pow, ht14_sq, hinvSW_sq]
  -- Key Step 1: `R1ValGe 2 (1/2) (s + t14 + t14 * sW)`!
  have hs_approx : R1ValGe 2 (1 / 2) (s + t14 + t14 * sW) := by
    have hrem : s + t14 + t14 * sW = t14 * (∑ k ∈ (Finset.range 8).filter (2 ≤ ·), sW ^ k) := by
      dsimp only [s, invSW]
      have hsplit : ∑ k ∈ Finset.range 8, sW ^ k =
          1 + sW + ∑ k ∈ (Finset.range 8).filter (2 ≤ ·), sW ^ k := by
        have h0 : 0 ∈ Finset.range 8 := Finset.mem_range.mpr (by omega)
        have h1 : 1 ∈ (Finset.range 8).erase 0 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1, pow_zero, pow_one, ← add_assoc]
        apply congrArg (1 + sW + ·)
        apply Finset.sum_congr
        · ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
        · intro _ _; rfl
      rw [hsplit]
      calc t14 * (1 + sW + ∑ k ∈ (Finset.range 8).filter (2 ≤ ·), sW ^ k) + t14 + t14 * sW
          = (t14 + t14) + (t14 * sW + t14 * sW) +
              t14 * (∑ k ∈ (Finset.range 8).filter (2 ≤ ·), sW ^ k) := by ring
        _ = _ := by rw [r1_char2_add_self, r1_char2_add_self, zero_add, zero_add]
    rw [hrem]
    have ht14_ge : R1ValGe 2 (1 / 4) t14 := by
      have := r1ValGe_of_monom 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 2 2)
      norm_num at this; exact this
    have hsum_ge : R1ValGe 2 (1 / 4) (∑ k ∈ (Finset.range 8).filter (2 ≤ ·), sW ^ k) := by
      apply r1ValGe_sum_w10 2 (1 / 4)
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have hle : (1 : ℚ) / 4 ≤ (k : ℚ) * (1 / 8) := by
        have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
        linarith
      exact r1ValGe_mono 2 hle (r1ValGe_pow_w10 2 hsW_ge k)
    have hmul := r1ValGe_mul 2 ht14_ge hsum_ge
    rwa [show (1 : ℚ) / 4 + 1 / 4 = 1 / 2 by norm_num] at hmul
  -- Key Step 2: `R1ValGe 2 (1/2) (asExtEmbed 2 w + w + t14 * sW)`!
  have hphiw_approx : R1ValGe 2 (1 / 2) (asExtEmbed 2 w + w + t14 * sW) := by
    dsimp only [w, sW]; unfold dyadicW
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply r1ValGe_sum_w10 2 (1 / 2)
    intro r _
    have hr : 2 ≤ r.1 := hJ r.1 r.2
    rw [map_add]
    set a1 := monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r.1)
      (by
        have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ r.1 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
        have : (1 : ℚ) / (2 : ℚ) ^ r.1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
        linarith)
      (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 r.1))
    set a2 := monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ (r.1 + 1))
      (by
        have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ (r.1 + 1) := le_trans (by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
        have : (1 : ℚ) / (2 : ℚ) ^ (r.1 + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
        linarith)
      (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 (r.1 + 1)))
    set a3 := monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ (r.1 + 2))
      (by
        have h4 : (2 : ℚ) ≤ (2 : ℚ) ^ (r.1 + 2) := le_trans (by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
        have : (1 : ℚ) / (2 : ℚ) ^ (r.1 + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
        linarith)
      (isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_inv_pow_w10 2 (r.1 + 2)))
    have ht14_mul : ∀ (h10 : 0 ≤ (1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (r.1 + 1))
        (h1p : IsZInvP 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (r.1 + 1)))
        (h20 : 0 ≤ (1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (r.1 + 2))
        (h2p : IsZInvP 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (r.1 + 2))),
        t14 *
          (monomR1 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (r.1 + 1)) h10 h1p +
           monomR1 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (r.1 + 2)) h20 h2p) = a2 + a3 := by
      intro h10 h1p h20 h2p
      rw [mul_add]; congr 1
      · dsimp only [t14, a2]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]
        intro q _; unfold tQ; rw [HahnSeries.single_mul_single, one_mul]; ring_nf
      · dsimp only [t14, a3]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]
        intro q _; unfold tQ; rw [HahnSeries.single_mul_single, one_mul]; ring_nf
    rw [ht14_mul]
    have h1 := asExtEmbed_dyadic_term_mod_half r.1 hr
    have h2 := asExtEmbed_dyadic_term_mod_half (r.1 + 1) (by omega)
    have hsum := r1ValGe_add 2 h1 h2
    have hrearr : (asExtEmbed 2 a1 + a1 + a2) + (asExtEmbed 2 a2 + a2 + a3) =
        asExtEmbed 2 a1 + asExtEmbed 2 a2 + (a1 + a2) + (a2 + a3) := by ring
    rwa [hrearr] at hsum
  -- Key Step 3: `asExtEmbed 2 (t12) = t12 * (1 + t14)`!
  have hphi_t12 : asExtEmbed 2 t12 = t12 * (1 + t14) := by
    have hP : asExtEmbed 2 t12 * (1 + t14) = t12 := by
      have h := asExtIter_invPow_mul_pascalPN_two 1 1
      rw [asExtIter_one, pascalPN_two_one 1] at h
      exact h
    have h14_sq : (1 + t14) * (1 + t14) = 1 + t12 := by
      rw [← sq, r1_char2_sq_add, one_pow, ht14_sq]
    calc asExtEmbed 2 t12 = asExtEmbed 2 t12 * (1 + t12) := by
            rw [mul_add, mul_one]
            have hb_ge : R1ValGe 2 (1 / 2) (asExtEmbed 2 t12) :=
              r1_valGe_half_of_isInv2 (asExtEmbed_preserves_isInv2 (by
                have h := dyadicFixedPt_isInv2 ∅ (fun _ h => (Finset.notMem_empty _ h).elim)
                have h0 : dyadicW ∅ (fun _ h => (Finset.notMem_empty _ h).elim) = 0 := by
                  unfold dyadicW; simp
                have hbe : dyadicFixedPt ∅ (fun _ h => (Finset.notMem_empty _ h).elim) = t12 := by
                  unfold dyadicFixedPt; dsimp only; rw [h0]; simp [t12]
                rwa [hbe] at h))
            have ht_ge : R1ValGe 2 (1 / 2) t12 :=
              r1ValGe_mono 2 (by norm_num) (r1ValGe_of_monom 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1))
            have hm0 : asExtEmbed 2 t12 * t12 = 0 :=
              r1_eq_zero_of_valGe_ge_one 2 (a := 1 / 2 + 1 / 2) (by norm_num) (r1ValGe_mul 2 hb_ge ht_ge)
            rw [hm0, add_zero]
      _ = (asExtEmbed 2 t12 * (1 + t14)) * (1 + t14) := by rw [mul_assoc, h14_sq]
      _ = t12 * (1 + t14) := by rw [hP]
  have hbw_eq : b * (1 + w) = t12 := dyadicFixedPt_mul_one_add_w J hJ
  -- Key Step 4: Combine everything! `1 + asExtEmbed 2 w` is a unit, and
  -- `b * (1 + s) * (1 + asExtEmbed 2 w) = t12 * (1 + t14) = asExtEmbed 2 b * (1 + asExtEmbed 2 w)`!
  have hphi_eq : asExtEmbed 2 b * (1 + asExtEmbed 2 w) = t12 * (1 + t14) := by
    calc asExtEmbed 2 b * (1 + asExtEmbed 2 w) = asExtEmbed 2 (b * (1 + w)) := by rw [map_mul, map_add, map_one]
      _ = asExtEmbed 2 t12 := by rw [hbw_eq]
      _ = t12 * (1 + t14) := hphi_t12
  have hunit_phi : (1 + asExtEmbed 2 w + (asExtEmbed 2 w) ^ 2 + (asExtEmbed 2 w) ^ 3) *
      (1 + asExtEmbed 2 w) = 1 := by
    have h1 : (1 + asExtEmbed 2 w + (asExtEmbed 2 w) ^ 2 + (asExtEmbed 2 w) ^ 3) *
        (1 + asExtEmbed 2 w) =
        1 + (asExtEmbed 2 w + asExtEmbed 2 w) +
          ((asExtEmbed 2 w) ^ 2 + (asExtEmbed 2 w) ^ 2) +
          ((asExtEmbed 2 w) ^ 3 + (asExtEmbed 2 w) ^ 3) + (asExtEmbed 2 w) ^ 4 := by ring
    rw [h1, r1_char2_add_self, r1_char2_add_self, r1_char2_add_self, ← map_pow, dyadicW_pow_four,
      map_zero, add_zero, add_zero, add_zero, add_zero]
  have hdiff_ge : R1ValGe 2 (1 / 2) ((1 + s) * (1 + asExtEmbed 2 w) + (1 + w) * (1 + t14)) := by
    have hs_ge : R1ValGe 2 (1 / 4) s :=
      (r1ValGe_char2_sq_iff s (1 / 4) (by norm_num)).mp (by
        rw [show 2 * ((1 : ℚ) / 4) = 1 / 2 by norm_num, hs_sq]
        exact r1_valGe_half_of_isInv2 (dyadicFixedPt_isInv2 J hJ))
    have hw_ge : R1ValGe 2 (1 / 4) w := dyadicW_valGe_quarter J hJ
    have hphiw_ge : R1ValGe 2 (1 / 4) (asExtEmbed 2 w) := by
      have h4 : (asExtEmbed 2 w) ^ 4 = 0 := by rw [← map_pow, dyadicW_pow_four, map_zero]
      have h2 : R1ValGe 2 (1 / 2) ((asExtEmbed 2 w) ^ 2) :=
        (r1ValGe_char2_sq_iff ((asExtEmbed 2 w) ^ 2) (1 / 2) le_rfl).mp (by
          rw [show 2 * ((1 : ℚ) / 2) = 1 by norm_num, ← pow_mul, h4]; exact r1ValGe_zero 2 1)
      exact (r1ValGe_char2_sq_iff (asExtEmbed 2 w) (1 / 4) (by norm_num)).mp (by
        rwa [show 2 * ((1 : ℚ) / 4) = 1 / 2 by norm_num])
    have ht14_ge : R1ValGe 2 (1 / 4) t14 := by
      have := r1ValGe_of_monom 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 2 2)
      norm_num at this; exact this
    have hmul1 : R1ValGe 2 (1 / 2) (s * asExtEmbed 2 w) := by
      have := r1ValGe_mul 2 hs_ge hphiw_ge; rwa [show (1 : ℚ) / 4 + 1 / 4 = 1 / 2 by norm_num] at this
    have hmul2 : R1ValGe 2 (1 / 2) (w * t14) := by
      have := r1ValGe_mul 2 hw_ge ht14_ge; rwa [show (1 : ℚ) / 4 + 1 / 4 = 1 / 2 by norm_num] at this
    have hlin : R1ValGe 2 (1 / 2) ((s + t14 + t14 * sW) + (asExtEmbed 2 w + w + t14 * sW)) :=
      r1ValGe_add 2 hs_approx hphiw_approx
    have htot := r1ValGe_add 2 (r1ValGe_add 2 hlin hmul1) hmul2
    have hident : (s + t14 + t14 * sW) + (asExtEmbed 2 w + w + t14 * sW) + s * asExtEmbed 2 w + w * t14 =
        (1 + s) * (1 + asExtEmbed 2 w) + (1 + w) * (1 + t14) := by
      have h0a : (1 : R1Quot 2) + 1 = 0 := r1_char2_add_self 1
      have h0b : t14 * sW + t14 * sW = 0 := r1_char2_add_self (t14 * sW)
      linear_combination h0b - h0a
    rwa [hident] at htot
  have hb_diff0 : b * ((1 + s) * (1 + asExtEmbed 2 w) + (1 + w) * (1 + t14)) = 0 :=
    r1_eq_zero_of_valGe_ge_one 2 (a := 1 / 2 + 1 / 2) (by norm_num)
      (r1ValGe_mul 2 (r1_valGe_half_of_isInv2 (dyadicFixedPt_isInv2 J hJ)) hdiff_ge)
  have hb_eq : b * (1 + s) * (1 + asExtEmbed 2 w) = asExtEmbed 2 b * (1 + asExtEmbed 2 w) := by
    rw [hphi_eq, ← hbw_eq]
    have h0 : b * (1 + w) * (1 + t14) + b * (1 + w) * (1 + t14) = 0 := r1_char2_add_self _
    linear_combination hb_diff0 - h0
  rw [critStep2_eq_of_sq (dyadicFixedPt_isInv2 J hJ) hs_sq]
  have hcancel := congrArg (· * (1 + asExtEmbed 2 w + (asExtEmbed 2 w) ^ 2 + (asExtEmbed 2 w) ^ 3)) hb_eq.symm
  simpa [mul_assoc, mul_comm (1 + asExtEmbed 2 w), hunit_phi] using hcancel

theorem dyadicFixedPt_injective {J₁ J₂ : Finset ℕ}
    (hJ₁ : ∀ r ∈ J₁, 2 ≤ r) (hJ₂ : ∀ r ∈ J₂, 2 ≤ r)
    (heq : dyadicFixedPt J₁ hJ₁ = dyadicFixedPt J₂ hJ₂) : J₁ = J₂ := by
  -- `b_{J₁} = b_{J₂} → (1 + w_{J₁}) * t^{1/2} = (1 + w_{J₂}) * t^{1/2} → R1ValGe (1/2) (w_{J₁} + w_{J₂})`!
  have hw_diff : R1ValGe 2 (1 / 2) (dyadicW J₁ hJ₁ + dyadicW J₂ hJ₂) := by
    have h1 := dyadicFixedPt_mul_one_add_w J₁ hJ₁
    have h2 := dyadicFixedPt_mul_one_add_w J₂ hJ₂
    rw [heq] at h1
    have hmul : dyadicFixedPt J₂ hJ₂ * (dyadicW J₁ hJ₁ + dyadicW J₂ hJ₂) = 0 := by
      have h0 : (1 : R1Quot 2) + 1 = 0 := r1_char2_add_self 1
      have h0t : monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) +
          monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) = 0 := r1_char2_add_self _
      linear_combination h1 + h2 - dyadicFixedPt J₂ hJ₂ * h0 + h0t
    have hinv := dyadicFixedPt_isInv2 J₂ hJ₂
    have hdiv := hinv.2.2 (dyadicW J₁ hJ₁ + dyadicW J₂ hJ₂) (by
      have hsq0 : (dyadicFixedPt J₂ hJ₂ * (dyadicW J₁ hJ₁ + dyadicW J₂ hJ₂)) = 0 := hmul
      -- Actually `b * x = 0 → R1ValGe (1/2) x` directly via leading val!
      by_contra hne
      have hx_ne : dyadicW J₁ hJ₁ + dyadicW J₂ hJ₂ ≠ 0 := fun h0 => hne (by rw [h0]; simp)
      obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero 2 hx_ne
      have hq_lt : q < 1 / 2 := by
        by_contra hge; push Not at hge
        have hx_ge : R1ValGe 2 (1 / 2) (dyadicW J₁ hJ₁ + dyadicW J₂ hJ₂) := fun r _ hr => hlead.2 r (by linarith)
        have hsq := r1ValGe_pow_w10 2 hx_ge 2
        exact hne (r1_eq_zero_of_valGe_ge_one 2 (a := (2 : ℕ) * ((1 : ℚ) / 2)) (by norm_num) hsq)
      -- Leading term of `b * x` is at `1/2 + q < 1` with coeff `1 * lead(x) ≠ 0`, contradicting `hmul`!
      have hlt1 : 1 / 2 + q < 1 := by linarith
      obtain ⟨fb, hfb⟩ := Quotient.exists_rep (dyadicFixedPt J₂ hJ₂)
      obtain ⟨fx, hfx⟩ := Quotient.exists_rep (dyadicW J₁ hJ₁ + dyadicW J₂ hJ₂)
      have hfb_in : InR1 2 fb.1 := fb.2; have hfx_in : InR1 2 fx.1 := fx.2
      have hb_mk : dyadicFixedPt J₂ hJ₂ = mkR1 2 fb.1 hfb_in := hfb.symm
      have hx_mk : dyadicW J₁ hJ₁ + dyadicW J₂ hJ₂ = mkR1 2 fx.1 hfx_in := hfx.symm
      have hc := congrArg (r1Coeff 2 (1 / 2 + q) hlt1) hmul
      rw [r1Coeff_zero, hb_mk, hx_mk, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at hc
      have hb_half : fb.1.coeff (1 / 2) = 1 := by
        have := r1_coeff_half_eq_one_of_isInv2 hinv; rwa [hb_mk, r1Coeff_mkR1] at this
      have hfx_q : fx.1.coeff q ≠ 0 := by have := hlead.1; rwa [hx_mk, r1Coeff_mkR1] at this
      have hmem : ((1 : ℚ) / 2, q) ∈ Finset.antidiagonal fb.1.isPWO_support fx.1.isPWO_support (1 / 2 + q) := by
        rw [Finset.mem_antidiagonal]
        exact ⟨(HahnSeries.mem_support _ _).mpr (by rw [hb_half]; exact one_ne_zero),
          (HahnSeries.mem_support _ _).mpr hfx_q, rfl⟩
      rw [Finset.sum_eq_single ((1 : ℚ) / 2, q)] at hc
      · rw [hb_half, one_mul] at hc; exact hfx_q hc
      · intro t ht hne_t; rw [Finset.mem_antidiagonal] at ht
        have ht1_ge : (1 : ℚ) / 2 ≤ t.1 := by
          by_contra hlt; push Not at hlt
          have h0 := r1_valGe_half_of_isInv2 hinv t.1 (by linarith [(hfx_in.1 t.2 ht.2.1).1, ht.2.2]) hlt
          rw [hb_mk, r1Coeff_mkR1] at h0; exact ((HahnSeries.mem_support _ _).mp ht.1) h0
        have ht2_ge : q ≤ t.2 := by
          by_contra hlt; push Not at hlt
          have h0 := hlead.2 t.2 hlt; rw [hx_mk, r1Coeff_mkR1] at h0
          exact ((HahnSeries.mem_support _ _).mp ht.2.1) h0
        exfalso; apply hne_t; ext <;> linarith [ht.2.2]
      · intro hnot; exact absurd hmem hnot)
    obtain ⟨u, hu⟩ := hdiv
    rw [hu]
    have h := r1ValGe_mul 2 (r1_valGe_half_of_isInv2 hinv) (r1ValGe_zero_all 2 u)
    rwa [add_zero] at h
  -- Now compare coefficients at `1/2 - 1/2^r < 1/2` by strong induction on `r` (symmetric difference is empty)!
  by_contra hne
  let D : Finset ℕ := (J₁ \ J₂) ∪ (J₂ \ J₁)
  have hDne : D.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hne; ext r
    have h1 : r ∉ J₁ \ J₂ := fun h => by have : r ∈ D := Finset.mem_union_left _ h; rw [hEmp] at this; exact Finset.notMem_empty _ this
    have h2 : r ∉ J₂ \ J₁ := fun h => by have : r ∈ D := Finset.mem_union_right _ h; rw [hEmp] at this; exact Finset.notMem_empty _ this
    simp only [Finset.mem_sdiff, not_and, not_not] at h1 h2
    exact ⟨h1, h2⟩
  let r₀ := D.min' hDne
  have hr₀_mem : r₀ ∈ D := Finset.min'_mem D hDne
  have hr₀_ge2 : 2 ≤ r₀ := by
    rcases Finset.mem_union.mp hr₀_mem with h | h
    · exact hJ₁ r₀ (Finset.mem_sdiff.mp h).1
    · exact hJ₂ r₀ (Finset.mem_sdiff.mp h).1
  -- Evaluate `r1Coeff 2 (1/2 - 1/2^r₀)` on `dyadicW J₁ + dyadicW J₂`!
  -- Every term `1/2 - 1/2^r` or `1/2 - 1/2^(r+1)` equals `1/2 - 1/2^r₀` iff `r = r₀` or `r + 1 = r₀`!
  -- For `r = r₀ - 1`: `r ∉ D` (by minimality of `r₀`), so `r₀ - 1 ∈ J₁ ↔ r₀ - 1 ∈ J₂`, hence its two contributions CANCEL!
  -- Meanwhile `r₀ ∈ D` means `r₀` is in EXACTLY ONE of `J₁, J₂`, giving coefficient `1 ≠ 0`!
  let q₀ : ℚ := 1 / 2 - 1 / (2 : ℚ) ^ r₀
  have hq₀_lt_half : q₀ < 1 / 2 := by dsimp only [q₀]; linarith [div_pos (one_pos : (0 : ℚ) < 1) (pow_pos (by norm_num : (0 : ℚ) < 2) r₀)]
  have hq₀_lt1 : q₀ < 1 := by linarith
  have hzero := hw_diff q₀ hq₀_lt1 hq₀_lt_half
  have hcoeff_W : ∀ (J : Finset ℕ) (hJ : ∀ r ∈ J, 2 ≤ r),
      r1Coeff 2 q₀ hq₀_lt1 (dyadicW J hJ) =
        (if r₀ ∈ J then (1 : ZMod 2) else 0) + (if r₀ - 1 ∈ J ∧ 2 ≤ r₀ - 1 then (1 : ZMod 2) else 0) := by
    intro J hJ
    unfold dyadicW; rw [r1Coeff_sum_w10]
    have hsplit : ∀ (r : {x // x ∈ J})
        (h10 : 0 ≤ (1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r.1)
        (h1p : IsZInvP 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r.1))
        (h20 : 0 ≤ (1 : ℚ) / 2 - 1 / (2 : ℚ) ^ (r.1 + 1))
        (h2p : IsZInvP 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ (r.1 + 1))),
        r1Coeff 2 q₀ hq₀_lt1 (monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ r.1) h10 h1p +
          monomR1 2 ((1 : ℚ) / 2 - 1 / (2 : ℚ) ^ (r.1 + 1)) h20 h2p) =
        (if r.1 = r₀ then (1 : ZMod 2) else 0) + (if r.1 + 1 = r₀ then (1 : ZMod 2) else 0) := by
      intro r _ _ _ _
      rw [r1Coeff_add_w10]; congr 1
      · unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        have hiff : q₀ = 1 / 2 - 1 / (2 : ℚ) ^ r.1 ↔ r.1 = r₀ := by
          dsimp only [q₀]; constructor
          · intro hEq
            have h1 : (1 : ℚ) / (2 : ℚ) ^ r₀ = 1 / (2 : ℚ) ^ r.1 := by linarith
            have h2 : (2 : ℚ) ^ r₀ = (2 : ℚ) ^ r.1 := by simpa [one_div] using h1
            exact (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) h2).symm
          · intro h; rw [h]
        by_cases h : r.1 = r₀
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
      · unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        have hiff : q₀ = 1 / 2 - 1 / (2 : ℚ) ^ (r.1 + 1) ↔ r.1 + 1 = r₀ := by
          dsimp only [q₀]; constructor
          · intro hEq
            have h1 : (1 : ℚ) / (2 : ℚ) ^ r₀ = 1 / (2 : ℚ) ^ (r.1 + 1) := by linarith
            have h2 : (2 : ℚ) ^ r₀ = (2 : ℚ) ^ (r.1 + 1) := by simpa [one_div] using h1
            exact (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) h2).symm
          · intro h; rw [h]
        by_cases h : r.1 + 1 = r₀
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
    rw [Finset.sum_congr rfl fun r _ => hsplit r _ _ _ _, Finset.sum_add_distrib]
    congr 1
    · by_cases hmem : r₀ ∈ J
      · rw [ite_eq_left hmem, Finset.sum_eq_single ⟨r₀, hmem⟩]
        · simp
        · intro r _ hr; rw [ite_eq_right (fun h => hr (Subtype.ext h))]
        · intro hnot; exact absurd (Finset.mem_attach J ⟨r₀, hmem⟩) hnot
      · rw [ite_eq_right hmem]; apply Finset.sum_eq_zero; intro r _
        rw [ite_eq_right (fun (h : r.1 = r₀) => hmem (h ▸ r.2))]
    · by_cases hmem : r₀ - 1 ∈ J ∧ 2 ≤ r₀ - 1
      · rw [ite_eq_left hmem, Finset.sum_eq_single ⟨r₀ - 1, hmem.1⟩]
        · rw [ite_eq_left (by change (r₀ - 1) + 1 = r₀; omega)]
        · intro r _ hr; rw [ite_eq_right (fun (h : r.1 + 1 = r₀) => hr (Subtype.ext (by change r.1 = r₀ - 1; omega)))]
        · intro hnot; exact absurd (Finset.mem_attach J ⟨r₀ - 1, hmem.1⟩) hnot
      · rw [ite_eq_right hmem]; apply Finset.sum_eq_zero; intro r _
        rw [ite_eq_right]; intro h
        have hr1 : r.1 = r₀ - 1 := by omega
        exact hmem ⟨hr1 ▸ r.2, hr1 ▸ hJ r.1 r.2⟩
  rw [r1Coeff_add_w10, hcoeff_W J₁ hJ₁, hcoeff_W J₂ hJ₂] at hzero
  -- `r₀ - 1 ∉ D`, so `r₀ - 1 ∈ J₁ ↔ r₀ - 1 ∈ J₂`!
  have hprev_iff : (r₀ - 1 ∈ J₁ ∧ 2 ≤ r₀ - 1) ↔ (r₀ - 1 ∈ J₂ ∧ 2 ≤ r₀ - 1) := by
    have hnotD : r₀ - 1 ∉ D := fun hm => by have := Finset.min'_le D (r₀ - 1) hm; omega
    constructor <;> rintro ⟨hm, h2⟩ <;> refine ⟨?_, h2⟩
    · by_contra hnot; exact hnotD (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, hnot⟩))
    · by_contra hnot; exact hnotD (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm, hnot⟩))
  have hprev_eq : (if r₀ - 1 ∈ J₁ ∧ 2 ≤ r₀ - 1 then (1 : ZMod 2) else 0) =
      (if r₀ - 1 ∈ J₂ ∧ 2 ≤ r₀ - 1 then (1 : ZMod 2) else 0) := by
    by_cases h : r₀ - 1 ∈ J₁ ∧ 2 ≤ r₀ - 1
    · rw [ite_eq_left h, ite_eq_left (hprev_iff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h2 => h (hprev_iff.mpr h2))]
  rw [hprev_eq] at hzero
  have h2z : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  have hsimp : (if r₀ ∈ J₁ then (1 : ZMod 2) else 0) + (if r₀ ∈ J₂ then (1 : ZMod 2) else 0) = 0 := by
    have h := h2z (if r₀ - 1 ∈ J₂ ∧ 2 ≤ r₀ - 1 then (1 : ZMod 2) else 0)
    linear_combination hzero - h
  rcases Finset.mem_union.mp hr₀_mem with h12 | h21
  · rw [Finset.mem_sdiff] at h12
    rw [ite_eq_left h12.1, ite_eq_right h12.2, add_zero] at hsimp
    exact one_ne_zero hsimp
  · rw [Finset.mem_sdiff] at h21
    rw [ite_eq_right h21.2, ite_eq_left h21.1, zero_add] at hsimp
    exact one_ne_zero hsimp

/-- **HEADLINE THEOREM 1D (Infinitely Many Pairwise-Disjoint `ℤ`-Indexed `CritStep2Rel`-Chains in `RCrit 2`):**
In sharp contrast to `R1_no_infinite_critStep2_chain` (ZERO infinite chains in `R1Quot 2`),
`RCrit 2` contains an explicit family `chain : ℕ → ℤ → RCrit 2` of **infinitely many
pairwise-disjoint** `ℤ`-indexed `CritStep2Rel`-chains (generated by the singletons `J_r = {r + 2}`
in `V_dyad`)! -/
theorem RCrit_infinitely_many_disjoint_critStep2_Z_chains :
    ∃ chain : ℕ → ℤ → RCrit 2,
      (∀ r m, IsInvPElem 2 (RCrit 2) (chain r m)) ∧
      (∀ r m, CritStep2Rel (RCrit 2) (chain r m) (chain r (m + 1))) ∧
      (∀ r₁ r₂ m₁ m₂, chain r₁ m₁ = chain r₂ m₂ → r₁ = r₂ ∧ m₁ = m₂) := by
  let b (r : ℕ) : R1Quot 2 := dyadicFixedPt {r + 2} (fun x hx => by
    rw [Finset.mem_singleton] at hx; omega)
  have hb_inv : ∀ r, IsInvPElem 2 (R1Quot 2) (b r) := fun r => dyadicFixedPt_isInv2 _ _
  have hb_notsplit : ∀ r, ¬ SplitIsInv2 (R1Quot 2) (b r) := fun r => dyadicFixedPt_not_split _ _
  have hb_fix : ∀ r, asExtEmbed 2 (b r) = critStep2 (b r) := fun r =>
    asExtEmbed_dyadicFixedPt_eq_critStep2 _ _
  have hb_iter : ∀ r k, asExtIter 2 k (b r) = (critStep2)^[k] (b r) := by
    intro r k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [asExtIter_succ, Function.iterate_succ_apply', ← ih]
      have hinv_k : IsInvPElem 2 (R1Quot 2) (asExtIter 2 k (b r)) := by
        clear ih
        induction k with
        | zero => exact hb_inv r
        | succ j ihj => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ihj
      -- Since `asExtEmbed 2` commutes with `critStep2` and `asExtEmbed 2 (b r) = critStep2 (b r)`,
      -- `asExtEmbed 2 (asExtIter 2 k (b r)) = critStep2 (asExtIter 2 k (b r))`!
      clear ih hinv_k
      induction k with
      | zero => exact hb_fix r
      | succ j ihj =>
        have hinv_j : IsInvPElem 2 (R1Quot 2) (asExtIter 2 j (b r)) := by
          clear ihj; induction j with
          | zero => exact hb_inv r
          | succ i ihi => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ihi
        rw [asExtIter_succ, ihj, asExtEmbed_critStep2 hinv_j, ← ihj]
  -- Define `chain r m`: for `m ≥ 0` it is `toRCrit 2 0 (asExtIter 2 m.toNat (b r))`,
  -- for `m < 0` it is `toRCrit 2 (-m).toNat (b r)`!
  -- Notice: `toRCrit 2 n (b r)` has `toRCrit 2 (n+1) (b r)` as its `T`-preimage!
  let chain (r : ℕ) (m : ℤ) : RCrit 2 :=
    if 0 ≤ m then toRCrit 2 0 (asExtIter 2 m.toNat (b r))
    else toRCrit 2 (-m).toNat (b r)
  have hchain_shift : ∀ r (m : ℤ) (N : ℕ), (-m ≤ (N : ℤ)) →
      chain r m = toRCrit 2 N (asExtIter 2 (N + m).toNat (b r)) := by
    intro r m N hN
    dsimp only [chain]
    split_ifs with hm
    · change mkRCrit 2 0 _ = mkRCrit 2 N _
      rw [mkRCrit_eq_iff]
      refine ⟨N, Nat.zero_le N, le_rfl, ?_⟩
      simp only [Nat.sub_zero, Nat.sub_self, asExtIter_zero]
      rw [← asExtIter_add]; exact congrArg (fun k => asExtIter 2 k (b r)) (by omega)
    · change mkRCrit 2 (-m).toNat _ = mkRCrit 2 N _
      rw [mkRCrit_eq_iff]
      refine ⟨N, by omega, le_rfl, ?_⟩
      simp only [Nat.sub_self, asExtIter_zero]
      exact congrArg (fun k => asExtIter 2 k (b r)) (by omega)
  have hinv_iter : ∀ r k, IsInvPElem 2 (R1Quot 2) (asExtIter 2 k (b r)) := by
    intro r k; induction k with
    | zero => exact hb_inv r
    | succ k ih => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ih
  have htoRCrit_inv : ∀ n u, IsInvPElem 2 (R1Quot 2) u → IsInvPElem 2 (RCrit 2) (toRCrit 2 n u) := by
    intro n u hu
    refine ⟨fun h0 => hu.1 (toRCrit_injective 2 n (by rw [map_zero]; exact h0)),
      by rw [← map_pow, hu.2.1, map_zero], ?_⟩
    intro y hy
    obtain ⟨m, v, rfl⟩ := exists_toRCrit 2 y
    let K := max n m
    have h1 : toRCrit 2 n u = toRCrit 2 K (asExtIter 2 (K - n) u) := by
      change mkRCrit 2 n u = mkRCrit 2 K _
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have h2 : toRCrit 2 m v = toRCrit 2 K (asExtIter 2 (K - m) v) := by
      change mkRCrit 2 m v = mkRCrit 2 K _
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [h2] at hy; rw [h1, h2]
    rw [toRCrit_preserves_dvd]
    have hv0 : (asExtIter 2 (K - m) v) ^ 2 = 0 :=
      toRCrit_injective 2 K (by rw [map_pow, hy, map_zero])
    have huK : IsInvPElem 2 (R1Quot 2) (asExtIter 2 (K - n) u) := by
      generalize K - n = d; induction d with
      | zero => exact hu
      | succ d ih => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ih
    exact huK.2.2 _ hv0
  refine ⟨chain, ?_, ?_, ?_⟩
  · intro r m
    let N := m.natAbs
    rw [hchain_shift r m N (by omega)]
    exact htoRCrit_inv N _ (hinv_iter r _)
  · intro r m
    let N := m.natAbs + 1
    rw [hchain_shift r m N (by omega), hchain_shift r (m + 1) N (by omega)]
    have hidx : (N + (m + 1)).toNat = (N + m).toNat + 1 := by omega
    rw [hidx, asExtIter_succ]
    have hstep_r1 : asExtEmbed 2 (asExtIter 2 (N + m).toNat (b r)) =
        critStep2 (asExtIter 2 (N + m).toNat (b r)) := by
      rw [← asExtIter_succ, hb_iter, hb_iter, Function.iterate_succ_apply']
    rw [hstep_r1]
    obtain ⟨s, hs, hT⟩ := (critStep2_iff_rel (hinv_iter r _)).mpr rfl
    refine ⟨toRCrit 2 N s, by rw [← map_pow, hs], by rw [← map_one (toRCrit 2 N), ← map_add, ← map_mul, hT]⟩
  · intro r₁ r₂ m₁ m₂ hEq
    let N := max m₁.natAbs m₂.natAbs
    rw [hchain_shift r₁ m₁ N (by omega), hchain_shift r₂ m₂ N (by omega)] at hEq
    have hR1 := toRCrit_injective 2 N hEq
    set k₁ := (N + m₁).toNat
    set k₂ := (N + m₂).toNat
    have hsplit_pos : ∀ r k, 1 ≤ k → SplitIsInv2 (R1Quot 2) (asExtIter 2 k (b r)) := by
      intro r k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [hb_iter, Function.iterate_succ_apply', ← hb_iter]
      exact critStep2_split (hinv_iter r j)
    have hkeq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq_k | hgt
      · exfalso
        have hsub : asExtIter 2 k₂ (b r₂) = asExtIter 2 k₁ (asExtIter 2 (k₂ - k₁) (b r₂)) := by
          rw [← asExtIter_add]; exact congrArg (fun k => asExtIter 2 k (b r₂)) (by omega)
        rw [hsub] at hR1
        have hinj : ∀ d, Function.Injective (asExtIter 2 d) := by
          intro d; induction d with
          | zero => exact Function.injective_id
          | succ d ih =>
            intro x y h; exact ih (asExtEmbed_injective 2 h)
        have hb_eq := hinj k₁ hR1
        exact hb_notsplit r₁ (hb_eq ▸ hsplit_pos r₂ (k₂ - k₁) (by omega))
      · exact heq_k
      · exfalso
        have hsub : asExtIter 2 k₁ (b r₁) = asExtIter 2 k₂ (asExtIter 2 (k₁ - k₂) (b r₁)) := by
          rw [← asExtIter_add]; exact congrArg (fun k => asExtIter 2 k (b r₁)) (by omega)
        rw [hsub] at hR1
        have hinj : ∀ d, Function.Injective (asExtIter 2 d) := by
          intro d; induction d with
          | zero => exact Function.injective_id
          | succ d ih =>
            intro x y h; exact ih (asExtEmbed_injective 2 h)
        have hb_eq := hinj k₂ hR1.symm
        exact hb_notsplit r₂ (hb_eq ▸ hsplit_pos r₁ (k₁ - k₂) (by omega))
    have hm_eq : m₁ = m₂ := by omega
    rw [hkeq] at hR1
    have hinj : ∀ d, Function.Injective (asExtIter 2 d) := by
      intro d; induction d with
      | zero => exact Function.injective_id
      | succ d ih => intro x y h; exact ih (asExtEmbed_injective 2 h)
    have hb_eq : b r₁ = b r₂ := hinj k₂ hR1
    have hset : ({r₁ + 2} : Finset ℕ) = {r₂ + 2} := dyadicFixedPt_injective _ _ hb_eq
    have hr_eq : r₁ = r₂ := by
      have : r₁ + 2 ∈ ({r₂ + 2} : Finset ℕ) := hset ▸ Finset.mem_singleton_self _
      rw [Finset.mem_singleton] at this; omega
    exact ⟨hr_eq, hm_eq⟩

end CritStep2Dynamics

/-! ## Section 2: Galois Involution `tau2` & All-`n` Tame-Eigenspace Orthogonality (`E_n`) -/

section GaloisInvolutionAndEn

/-- Generator `tauGen n = t^{1/2^n} * (1 + t^{1/2^n})^{-1}` of the Galois involution `tau2` on `R1Quot 2`. -/
def tauGen (n : ℕ) : R1Quot 2 :=
  monomR1 2 (1 / (2 : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w10 2 n) * invOneAddMonom 2 n

private theorem tauGen_zero : tauGen 0 = 0 := by
  unfold tauGen
  have ht0 : monomR1 2 (1 / (2 : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow_w10 2 0) = 0 := by
    apply r1_eq_zero_of_valGe_ge_one 2 (a := 1) le_rfl
    have := r1ValGe_of_monom 2 (1 / (2 : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow_w10 2 0)
    simpa [pow_zero, div_one] using this
  rw [ht0, zero_mul]

private theorem tauGen_sq (n : ℕ) : tauGen (n + 1) ^ 2 = tauGen n := by
  unfold tauGen; rw [mul_pow, monomR1_pow_w10]
  have hm : monomR1 2 ((2 : ℕ) * (1 / (2 : ℚ) ^ (n + 1))) (by positivity)
      (isZInvP_mul (isZInvP_intCast 2 2) (isZInvP_inv_pow_w10 2 (n + 1))) =
      monomR1 2 (1 / (2 : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w10 2 n) := by
    unfold monomR1; rw [mkR1_eq_iff]
    have : ((2 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ (n + 1)) = 1 / (2 : ℚ) ^ n := by
      rw [pow_succ (2 : ℚ) n]; push_cast; field_simp
    rw [this]; exact truncEq_refl _
  have hinv_sq : invOneAddMonom 2 (n + 1) ^ 2 = invOneAddMonom 2 n := by
    have h1 := congrArg (· ^ 2) (invOneAddMonom_mul_two (n + 1))
    rw [mul_pow, one_pow, r1_char2_sq_add, one_pow, monomR1_pow_w10] at h1
    rw [hm] at h1
    calc invOneAddMonom 2 (n + 1) ^ 2
        = invOneAddMonom 2 (n + 1) ^ 2 *
            ((1 + monomR1 2 (1 / (2 : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w10 2 n)) *
              invOneAddMonom 2 n) := by rw [mul_comm (1 + _), invOneAddMonom_mul_two n, mul_one]
      _ = (invOneAddMonom 2 (n + 1) ^ 2 *
            (1 + monomR1 2 (1 / (2 : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w10 2 n))) *
            invOneAddMonom 2 n := by ring
      _ = invOneAddMonom 2 n := by rw [h1, one_mul]
  rw [hm, hinv_sq]

private theorem tauGen_pow_iter (n k : ℕ) : tauGen (n + k) ^ (2 ^ k) = tauGen n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, show n + (k + 1) = (n + k) + 1 by omega,
      show ((tauGen ((n + k) + 1)) ^ (2 ^ k)) ^ 2 = ((tauGen ((n + k) + 1)) ^ 2) ^ (2 ^ k) by
        rw [← pow_mul, ← pow_mul, mul_comm], tauGen_sq, ih]

private theorem tauGen_pow_wellDef {a₁ n₁ a₂ n₂ : ℕ}
    (heq : (a₁ : ℚ) / (2 : ℚ) ^ n₁ = (a₂ : ℚ) / (2 : ℚ) ^ n₂) :
    tauGen n₁ ^ a₁ = tauGen n₂ ^ a₂ := by
  have hle_case : ∀ a b n m : ℕ, n ≤ m → (a : ℚ) / (2 : ℚ) ^ n = (b : ℚ) / (2 : ℚ) ^ m →
      tauGen n ^ a = tauGen m ^ b := by
    intro a b n m hnm hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hb : b = a * 2 ^ k := by
      have h1 : (a : ℚ) * (2 : ℚ) ^ k = (b : ℚ) := by
        have hm := congrArg (· * (2 : ℚ) ^ (n + k)) hq
        rw [div_mul_cancel₀ _ (by positivity), pow_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hm
        exact hm
      exact_mod_cast h1.symm
    rw [hb, mul_comm, pow_mul, tauGen_pow_iter]
  rcases le_total n₁ n₂ with h | h
  · exact hle_case a₁ a₂ n₁ n₂ h heq
  · exact (hle_case a₂ a₁ n₂ n₁ h heq.symm).symm

private def tauMonom (q : ℚ) : R1Quot 2 := by
  classical
  exact if h : ∃ an : ℕ × ℕ, q = (an.1 : ℚ) / (2 : ℚ) ^ an.2 then
    tauGen (Classical.choose h).2 ^ (Classical.choose h).1
  else 0

private theorem tauMonom_eq (a n : ℕ) : tauMonom ((a : ℚ) / (2 : ℚ) ^ n) = tauGen n ^ a := by
  classical
  have hex : ∃ an : ℕ × ℕ, (a : ℚ) / (2 : ℚ) ^ n = (an.1 : ℚ) / (2 : ℚ) ^ an.2 := ⟨(a, n), rfl⟩
  unfold tauMonom; simp only [hex, ↓reduceDIte]
  exact tauGen_pow_wellDef (Classical.choose_spec hex).symm

private theorem tauMonom_zero : tauMonom 0 = 1 := by
  have h := tauMonom_eq 0 0; simpa using h

private theorem tauMonom_ge_one {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q) (hq1 : 1 ≤ q) :
    tauMonom q = 0 := by
  obtain ⟨a, n, rfl⟩ := exists_nat_div_pow_two hq0 hqp
  rw [tauMonom_eq]
  have hge : 2 ^ n ≤ a := by
    have : (2 : ℚ) ^ n ≤ (a : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right hq1 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ n)
      rwa [one_mul, div_mul_cancel₀ _ (by positivity)] at hm
    exact_mod_cast this
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [pow_add, show tauGen n ^ 2 ^ n = tauGen 0 from by
    have := tauGen_pow_iter 0 n; simpa using this, tauGen_zero, zero_mul]

private theorem tauMonom_add {q₁ q₂ : ℚ} (h10 : 0 ≤ q₁) (h1p : IsZInvP 2 q₁)
    (h20 : 0 ≤ q₂) (h2p : IsZInvP 2 q₂) :
    tauMonom (q₁ + q₂) = tauMonom q₁ * tauMonom q₂ := by
  obtain ⟨a₁, n₁, rfl⟩ := exists_nat_div_pow_two h10 h1p
  obtain ⟨a₂, n₂, rfl⟩ := exists_nat_div_pow_two h20 h2p
  let N := max n₁ n₂
  have hq1 : (a₁ : ℚ) / (2 : ℚ) ^ n₁ = ((a₁ * 2 ^ (N - n₁) : ℕ) : ℚ) / (2 : ℚ) ^ N := by
    have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ n₁ * (2 : ℚ) ^ (N - n₁) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
    push_cast; rw [hpow]; field_simp
  have hq2 : (a₂ : ℚ) / (2 : ℚ) ^ n₂ = ((a₂ * 2 ^ (N - n₂) : ℕ) : ℚ) / (2 : ℚ) ^ N := by
    have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ n₂ * (2 : ℚ) ^ (N - n₂) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
    push_cast; rw [hpow]; field_simp
  rw [hq1, hq2, ← add_div, ← Nat.cast_add, tauMonom_eq, tauMonom_eq, tauMonom_eq, pow_add]

private def tauEval (f : HSeries 2) (hf : InR1 2 f) : R1Quot 2 := by
  exact ∑ q ∈ hf.2.toFinset, mkScalar 2 (f.coeff q) * tauMonom q

private theorem tauEval_eq_of_truncEq {f g : HSeries 2} (hf : InR1 2 f) (hg : InR1 2 g)
    (h : TruncEq f g) : tauEval f hf = tauEval g hg := by
  classical
  let U := hf.2.toFinset ∪ hg.2.toFinset
  have hU : ∀ (h0 : HSeries 2) (hh : InR1 2 h0), hh.2.toFinset ⊆ U →
      tauEval h0 hh = ∑ q ∈ U, mkScalar 2 (h0.coeff q) * tauMonom q := by
    intro h0 hh hsub
    unfold tauEval
    apply Finset.sum_subset hsub
    intro q _ hnot
    have hc : h0.coeff q = 0 := by
      by_contra hne; exact hnot (hh.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr hne))
    rw [hc, mkScalar_zero, zero_mul]
  rw [hU f hf Finset.subset_union_left, hU g hg Finset.subset_union_right]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hq1 : q < 1
  · rw [h q hq1]
  · push Not at hq1
    rcases Finset.mem_union.mp hq with hqf | hqg
    · have := hf.1 q (hf.2.mem_toFinset.mp hqf)
      rw [tauMonom_ge_one this.1 this.2 hq1, mul_zero, mul_zero]
    · have := hg.1 q (hg.2.mem_toFinset.mp hqg)
      rw [tauMonom_ge_one this.1 this.2 hq1, mul_zero, mul_zero]

private theorem tauEval_add {f g : HSeries 2} (hf : InR1 2 f) (hg : InR1 2 g) :
    tauEval (f + g) (inR1_add hf hg) = tauEval f hf + tauEval g hg := by
  classical
  let U := hf.2.toFinset ∪ hg.2.toFinset
  have hsub_add : (inR1_add hf hg).2.toFinset ⊆ U := by
    intro q hq
    have hmem := (inR1_add hf hg).2.mem_toFinset.mp hq
    rw [HahnSeries.mem_support, HahnSeries.coeff_add] at hmem
    by_cases hf0 : f.coeff q = 0
    · exact Finset.mem_union_right _ (hg.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr (by simpa [hf0] using hmem)))
    · exact Finset.mem_union_left _ (hf.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr hf0))
  have hU : ∀ (h0 : HSeries 2) (hh : InR1 2 h0), hh.2.toFinset ⊆ U →
      tauEval h0 hh = ∑ q ∈ U, mkScalar 2 (h0.coeff q) * tauMonom q := by
    intro h0 hh hsub; unfold tauEval; apply Finset.sum_subset hsub; intro q _ hnot
    have hc : h0.coeff q = 0 := by
      by_contra hne; exact hnot (hh.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr hne))
    rw [hc, mkScalar_zero, zero_mul]
  rw [hU _ _ hsub_add, hU f hf Finset.subset_union_left, hU g hg Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [HahnSeries.coeff_add, mkScalar_add, add_mul]

private theorem tauEval_mul {f g : HSeries 2} (hf : InR1 2 f) (hg : InR1 2 g) :
    tauEval (f * g) (inR1_mul hf hg) = tauEval f hf * tauEval g hg := by
  classical
  -- Show `tauEval (single q c) = mkScalar c * tauMonom q` and expand both `f` and `g` as finite sums of singles!
  have hsingle : ∀ (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q) (c : ZMod 2),
      tauEval (HahnSeries.single q c) (inR1_single hq0 hqp c) = mkScalar 2 c * tauMonom q := by
    intro q hq0 hqp c
    by_cases hc : c = 0
    · subst hc; unfold tauEval
      have hemp : (inR1_single hq0 hqp (0 : ZMod 2)).2.toFinset = ∅ := by
        ext r; simp
      rw [hemp, Finset.sum_empty, mkScalar_zero, zero_mul]
    · unfold tauEval
      have hset : (inR1_single hq0 hqp c).2.toFinset = {q} := by
        ext r; simp only [Set.Finite.mem_toFinset, HahnSeries.mem_support, HahnSeries.coeff_single,
          Finset.mem_singleton]
        by_cases hr : r = q
        · simp [hr, hc]
        · simp [hr]
      rw [hset, Finset.sum_singleton, HahnSeries.coeff_single_same]
  have hsum_eval : ∀ {ι : Type} (s : Finset ι) (u : ι → HSeries 2) (hu : ∀ i ∈ s, InR1 2 (u i)),
      tauEval (∑ i ∈ s, u i) (inR1_sum s u hu) = ∑ i ∈ s.attach, tauEval (u i.1) (hu i.1 i.2) := by
    intro ι s u hu
    induction s using Finset.induction_on with
    | empty =>
      unfold tauEval
      have hemp : (inR1_sum ∅ u hu).2.toFinset = ∅ := by ext r; simp
      rw [hemp, Finset.sum_empty, Finset.attach_empty, Finset.sum_empty]
    | insert a s ha ih =>
      have heq_f : ∑ i ∈ insert a s, u i = u a + ∑ i ∈ s, u i := Finset.sum_insert ha
      have hu_s : ∀ i ∈ s, InR1 2 (u i) := fun i hi => hu i (Finset.mem_insert_of_mem hi)
      have h1 := tauEval_eq_of_truncEq (inR1_sum (insert a s) u hu)
        (inR1_add (hu a (Finset.mem_insert_self a s)) (inR1_sum s u hu_s))
        (by rw [heq_f]; exact truncEq_refl _)
      rw [h1, tauEval_add, ih hu_s, Finset.attach_insert, Finset.sum_insert (by simp [ha]),
        Finset.sum_image (by intro x _ y _ hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy))]
      exact inR1_sum s u hu_s
  have hrep : ∀ (h0 : HSeries 2) (hh : InR1 2 h0),
      h0 = ∑ q ∈ hh.2.toFinset.attach, HahnSeries.single q.1 (h0.coeff q.1) := by
    intro h0 hh; ext r
    rw [HahnSeries.coeff_sum]
    by_cases hr : r ∈ hh.2.toFinset
    · rw [Finset.sum_eq_single ⟨r, hr⟩]
      · exact (HahnSeries.coeff_single_same r _).symm
      · intro q _ hne; rw [HahnSeries.coeff_single, ite_eq_right (fun h => hne (Subtype.ext h.symm))]
      · intro hnot; exact absurd (Finset.mem_attach _ ⟨r, hr⟩) hnot
    · have hc0 : h0.coeff r = 0 := by
        by_contra hne; exact hr (hh.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr hne))
      rw [hc0]; symm; apply Finset.sum_eq_zero; intro q _
      rw [HahnSeries.coeff_single, ite_eq_right (fun (h : r = q.1) => hr (h ▸ q.2))]
  have hfg : f * g = ∑ p ∈ hf.2.toFinset.attach ×ˢ hg.2.toFinset.attach,
      HahnSeries.single (p.1.1 + p.2.1) (f.coeff p.1.1 * g.coeff p.2.1) := by
    conv_lhs => rw [hrep f hf, hrep g hg]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => HahnSeries.single_mul_single
  have hmem_in : ∀ p ∈ hf.2.toFinset.attach ×ˢ hg.2.toFinset.attach,
      InR1 2 (HahnSeries.single (p.1.1 + p.2.1) (f.coeff p.1.1 * g.coeff p.2.1)) := by
    intro p _
    have h1 := hf.1 p.1.1 (hf.2.mem_toFinset.mp p.1.2)
    have h2 := hg.1 p.2.1 (hg.2.mem_toFinset.mp p.2.2)
    exact inR1_single (add_nonneg h1.1 h2.1) (isZInvP_add h1.2 h2.2) _
  rw [tauEval_eq_of_truncEq (inR1_mul hf hg) (inR1_sum _ _ hmem_in) (by rw [hfg]; exact truncEq_refl _)]
  rw [hsum_eval (hf.2.toFinset.attach ×ˢ hg.2.toFinset.attach) _ hmem_in]
  have hrhs : tauEval f hf * tauEval g hg =
      ∑ p ∈ (hf.2.toFinset.attach ×ˢ hg.2.toFinset.attach).attach,
        (mkScalar 2 (f.coeff p.1.1.1) * tauMonom p.1.1.1) * (mkScalar 2 (g.coeff p.1.2.1) * tauMonom p.1.2.1) := by
    unfold tauEval
    rw [← Finset.sum_attach (s := hf.2.toFinset), ← Finset.sum_attach (s := hg.2.toFinset)]
    rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_attach]
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := hf.1 p.1.1.1 (hf.2.mem_toFinset.mp p.1.1.2)
  have h2 := hg.1 p.1.2.1 (hg.2.mem_toFinset.mp p.1.2.2)
  rw [hsingle _ (add_nonneg h1.1 h2.1) (isZInvP_add h1.2 h2.2) _, tauMonom_add h1.1 h1.2 h2.1 h2.2,
    mkScalar_mul]
  ring

/-- **Galois Involution `tau2 : R1Quot 2 →+* R1Quot 2`:**
The ring-level descent of the order-2 field automorphism `u^{-1/2} ↦ u^{-1/2} + 1` of
`Gal(L / φ(L))`, sending `t^{1/2^n} ↦ t^{1/2^n} * (1 + t^{1/2^n})^{-1}`! -/
def tau2 : R1Quot 2 →+* R1Quot 2 where
  toFun x := Quotient.liftOn' x (fun f => tauEval f.1 f.2) (fun f g h =>
    tauEval_eq_of_truncEq f.2 g.2 ((mkR1_eq_iff (p := 2) f.2 g.2).mp (Quotient.sound h)))
  map_one' := by
    change tauEval 1 (inR1_one 2) = 1
    unfold tauEval
    have hset : (inR1_one 2).2.toFinset = {0} := by
      ext r; simp only [Set.Finite.mem_toFinset, HahnSeries.mem_support, Finset.mem_singleton]
      change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff r ≠ 0 ↔ r = 0
      rw [HahnSeries.coeff_single]
      by_cases hr : r = 0
      · simp [hr]
      · simp [hr]
    rw [hset, Finset.sum_singleton]
    have hc1 : (1 : HSeries 2).coeff 0 = 1 := HahnSeries.coeff_single_same 0 1
    rw [hc1, mkScalar_one, tauMonom_zero, mul_one]
  map_mul' x y := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    exact tauEval_mul f.2 g.2
  map_zero' := by
    change tauEval 0 (inR1_zero 2) = 0
    unfold tauEval
    have hemp : (inR1_zero 2).2.toFinset = ∅ := by ext r; simp
    rw [hemp, Finset.sum_empty]
  map_add' x y := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    exact tauEval_add f.2 g.2

theorem tau2_monomR1 (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q) :
    tau2 (monomR1 2 q hq0 hqp) = tauMonom q := by
  change tauEval (tQ 2 q) (inR1_single hq0 hqp 1) = tauMonom q
  unfold tauEval tQ
  have hset : (inR1_single hq0 hqp (1 : ZMod 2)).2.toFinset = {q} := by
    ext r; simp only [Set.Finite.mem_toFinset, HahnSeries.mem_support, HahnSeries.coeff_single,
      Finset.mem_singleton]
    by_cases hr : r = q <;> simp [hr]
  rw [hset, Finset.sum_singleton, HahnSeries.coeff_single_same, mkScalar_one, one_mul]

theorem tau2_inv_pow (n : ℕ) :
    tau2 (monomR1 2 (1 / (2 : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w10 2 n)) = tauGen n := by
  rw [tau2_monomR1, show (1 : ℚ) / (2 : ℚ) ^ n = ((1 : ℕ) : ℚ) / (2 : ℚ) ^ n by simp,
    tauMonom_eq, pow_one]

theorem tau2_mkScalar (c : ZMod 2) :
    tau2 (mkScalar 2 c) = mkScalar 2 c := by
  have hc : mkScalar 2 c = ((c.val : ℕ) : R1Quot 2) := by
    have hnat : ∀ m : ℕ, (m : R1Quot 2) = mkScalar 2 (m : ZMod 2) := by
      intro m; induction m with
      | zero => simp [mkScalar_zero]
      | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
    rw [hnat, ZMod.natCast_zmod_val]
  rw [hc, map_natCast]

theorem tau2_involutive (x : R1Quot 2) : tau2 (tau2 x) = x := by
  obtain ⟨M, hM⟩ := exists_inR1Layer 2 x
  have hexp : x = ∑ r : Fin (2 ^ M),
      mkScalar 2 (r1Coeff 2 ((r.1 : ℚ) / (2 : ℚ) ^ M)
        (by rw [div_lt_one (by positivity)]; exact_mod_cast r.isLt) x) *
        (monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)) ^ r.1 := by
    apply r1Quot_ext_coeff_w10 2; intro q hq1
    rw [r1Coeff_sum_w10]
    by_cases hqM : ∃ r : Fin (2 ^ M), (r.1 : ℚ) / (2 : ℚ) ^ M = q
    · obtain ⟨r₀, hr₀⟩ := hqM
      rw [Finset.sum_eq_single r₀]
      · rw [r1Coeff_mkScalar_mul_w10, monomR1_pow_w10]; unfold monomR1
        rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_left (by rw [← hr₀]; ring), mul_one]
        congr 1; exact hr₀.symm
      · intro r _ hne
        rw [r1Coeff_mkScalar_mul_w10, monomR1_pow_w10]; unfold monomR1
        rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        have hqne : q ≠ (r.1 : ℚ) * (1 / (2 : ℚ) ^ M) := by
          intro hEq; apply hne; apply Fin.ext
          have h1 : (r.1 : ℚ) / (2 : ℚ) ^ M = (r₀.1 : ℚ) / (2 : ℚ) ^ M := by rw [hr₀, hEq]; ring
          have h2 : (r.1 : ℚ) = (r₀.1 : ℚ) := by
            have hm := congrArg (· * (2 : ℚ) ^ M) h1
            rwa [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hm
          exact_mod_cast h2
        rw [ite_eq_right hqne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    · have hx0 : r1Coeff 2 q hq1 x = 0 := by
        by_contra hne; obtain ⟨r, hr⟩ := inR1Layer_two_elim hM hq1 hne
        have hrlt : r < 2 ^ M := by
          have : (r : ℚ) < (2 : ℚ) ^ M := by rwa [← div_lt_one (by positivity), ← hr]
          exact_mod_cast this
        exact hqM ⟨⟨r, hrlt⟩, hr.symm⟩
      rw [hx0]; symm; apply Finset.sum_eq_zero; intro r _
      rw [r1Coeff_mkScalar_mul_w10, monomR1_pow_w10]; unfold monomR1
      rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
      have hqne : q ≠ (r.1 : ℚ) * (1 / (2 : ℚ) ^ M) := fun hEq => hqM ⟨r, by rw [hEq]; ring⟩
      rw [ite_eq_right hqne, mul_zero]
  have hgen : tau2 (tauGen M) = monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M) := by
    set g := monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)
    have hmul : tauGen M * (1 + g) = g := by
      unfold tauGen; rw [mul_assoc, invOneAddMonom_mul_two M, mul_one]
    have h1 := congrArg tau2 hmul
    rw [map_mul, map_add, map_one, tau2_inv_pow] at h1
    -- `tau2 (tauGen M) * (1 + tauGen M) = tauGen M`! Multiply by `1 + g`:
    -- `(1 + tauGen M) * (1 + g) = 1 + g + g = 1`!
    have hprod : (1 + tauGen M) * (1 + g) = 1 := by
      calc (1 + tauGen M) * (1 + g) = 1 + g + tauGen M * (1 + g) := by ring
        _ = 1 + (g + g) := by rw [hmul]; ring
        _ = 1 := by rw [r1_char2_add_self, add_zero]
    have h2 := congrArg (· * (1 + g)) h1
    rw [mul_assoc, hprod, mul_one, hmul] at h2
    exact h2
  conv_lhs => rw [hexp]
  rw [map_sum, map_sum]
  conv_rhs => rw [hexp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_mul, tau2_mkScalar, tau2_mkScalar, map_pow, map_pow, tau2_inv_pow, hgen]

theorem tau2_comp_asExtEmbed (x : R1Quot 2) :
    tau2 (asExtEmbed 2 x) = asExtEmbed 2 x := by
  obtain ⟨M, hM⟩ := exists_inR1Layer 2 x
  have hexp : x = ∑ r : Fin (2 ^ M),
      mkScalar 2 (r1Coeff 2 ((r.1 : ℚ) / (2 : ℚ) ^ M)
        (by rw [div_lt_one (by positivity)]; exact_mod_cast r.isLt) x) *
        (monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)) ^ r.1 := by
    apply r1Quot_ext_coeff_w10 2; intro q hq1
    rw [r1Coeff_sum_w10]
    by_cases hqM : ∃ r : Fin (2 ^ M), (r.1 : ℚ) / (2 : ℚ) ^ M = q
    · obtain ⟨r₀, hr₀⟩ := hqM
      rw [Finset.sum_eq_single r₀]
      · rw [r1Coeff_mkScalar_mul_w10, monomR1_pow_w10]; unfold monomR1
        rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_left (by rw [← hr₀]; ring), mul_one]
        congr 1; exact hr₀.symm
      · intro r _ hne
        rw [r1Coeff_mkScalar_mul_w10, monomR1_pow_w10]; unfold monomR1
        rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        have hqne : q ≠ (r.1 : ℚ) * (1 / (2 : ℚ) ^ M) := by
          intro hEq; apply hne; apply Fin.ext
          have h1 : (r.1 : ℚ) / (2 : ℚ) ^ M = (r₀.1 : ℚ) / (2 : ℚ) ^ M := by rw [hr₀, hEq]; ring
          have h2 : (r.1 : ℚ) = (r₀.1 : ℚ) := by
            have hm := congrArg (· * (2 : ℚ) ^ M) h1
            rwa [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hm
          exact_mod_cast h2
        rw [ite_eq_right hqne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    · have hx0 : r1Coeff 2 q hq1 x = 0 := by
        by_contra hne; obtain ⟨r, hr⟩ := inR1Layer_two_elim hM hq1 hne
        have hrlt : r < 2 ^ M := by
          have : (r : ℚ) < (2 : ℚ) ^ M := by rwa [← div_lt_one (by positivity), ← hr]
          exact_mod_cast this
        exact hqM ⟨⟨r, hrlt⟩, hr.symm⟩
      rw [hx0]; symm; apply Finset.sum_eq_zero; intro r _
      rw [r1Coeff_mkScalar_mul_w10, monomR1_pow_w10]; unfold monomR1
      rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
      have hqne : q ≠ (r.1 : ℚ) * (1 / (2 : ℚ) ^ M) := fun hEq => hqM ⟨r, by rw [hEq]; ring⟩
      rw [ite_eq_right hqne, mul_zero]
  have hgen : tau2 (asExtGen 2 M) = asExtGen 2 M := by
    set gM := monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)
    set gM1 := monomR1 2 (1 / (2 : ℚ) ^ (M + 1)) (by positivity) (isZInvP_inv_pow_w10 2 (M + 1))
    have hgM1_sq : gM1 ^ 2 = gM := by
      dsimp only [gM1, gM]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
      have : ((2 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ (M + 1)) = 1 / (2 : ℚ) ^ M := by
        rw [pow_succ (2 : ℚ) M]; push_cast; field_simp
      rw [this]; exact truncEq_refl _
    have hasExt_mul : asExtGen 2 M * (1 + gM1) = gM := by
      have hP := asExtIter_invPow_mul_pascalPN_two M 1
      rw [asExtIter_one, pascalPN_two_one M] at hP
      have himg : asExtEmbed 2 gM = asExtGen 2 M := by
        have h := asExtEmbed_monom 2 (q := 1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)
        rw [h, show (1 : ℚ) / (2 : ℚ) ^ M = ((1 : ℕ) : ℚ) / (2 : ℚ) ^ M by simp, asExtMonom_eq_two, pow_one]
      rw [← himg]; exact hP
    -- Apply `tau2` to `asExtGen 2 M * (1 + gM1) = gM`:
    have h1 := congrArg tau2 hasExt_mul
    rw [map_mul, map_add, map_one, tau2_inv_pow M, tau2_inv_pow (M + 1)] at h1
    -- Check `(1 + tauGen (M+1)) * (1 + gM1) = 1` AND `tauGen M * (1 + gM1)^2 = gM`!
    have hprod1 : (1 + tauGen (M + 1)) * (1 + gM1) = 1 := by
      have hm : tauGen (M + 1) * (1 + gM1) = gM1 := by
        unfold tauGen; rw [mul_assoc, invOneAddMonom_mul_two (M + 1), mul_one]
      calc (1 + tauGen (M + 1)) * (1 + gM1) = 1 + gM1 + tauGen (M + 1) * (1 + gM1) := by ring
        _ = 1 + (gM1 + gM1) := by rw [hm]; ring
        _ = 1 := by rw [r1_char2_add_self, add_zero]
    have hprod2 : tauGen M * (1 + gM1) ^ 2 = gM := by
      rw [r1_char2_sq_add, one_pow, hgM1_sq]; unfold tauGen
      rw [mul_assoc, invOneAddMonom_mul_two M, mul_one]
    -- Multiply `h1` by `(1 + gM1) ^ 2`: `tau2 (asExtGen 2 M) * (1 + gM1) = gM = asExtGen 2 M * (1 + gM1)`!
    have h2 := congrArg (· * (1 + gM1) ^ 2) h1
    have h2' : tau2 (asExtGen 2 M) * (1 + gM1) = asExtGen 2 M * (1 + gM1) := by
      calc tau2 (asExtGen 2 M) * (1 + gM1)
          = tau2 (asExtGen 2 M) * ((1 + tauGen (M + 1)) * (1 + gM1)) * (1 + gM1) := by
              rw [hprod1, mul_one]
        _ = tau2 (asExtGen 2 M) * (1 + tauGen (M + 1)) * (1 + gM1) ^ 2 := by ring
        _ = tauGen M * (1 + gM1) ^ 2 := h2
        _ = gM := hprod2
        _ = asExtGen 2 M * (1 + gM1) := hasExt_mul.symm
    have h3 := congrArg (· * invOneAddMonom 2 (M + 1)) h2'
    dsimp only [gM1] at h3
    rwa [mul_assoc, mul_assoc, mul_comm (1 + monomR1 2 (1 / (2 : ℚ) ^ (M + 1)) (by positivity) (isZInvP_inv_pow_w10 2 (M + 1))),
      invOneAddMonom_mul_two (M + 1), mul_one, mul_one] at h3
  have hasExt_sc : ∀ c : ZMod 2, asExtEmbed 2 (mkScalar 2 c) = mkScalar 2 c := by
    intro c
    have hc : mkScalar 2 c = ((c.val : ℕ) : R1Quot 2) := by
      have hnat : ∀ m : ℕ, (m : R1Quot 2) = mkScalar 2 (m : ZMod 2) := by
        intro m; induction m with
        | zero => simp [mkScalar_zero]
        | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
      rw [hnat, ZMod.natCast_zmod_val]
    rw [hc, map_natCast]
  rw [hexp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have himg : asExtEmbed 2 (monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)) = asExtGen 2 M := by
    have h := asExtEmbed_monom 2 (q := 1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)
    rw [h, show (1 : ℚ) / (2 : ℚ) ^ M = ((1 : ℕ) : ℚ) / (2 : ℚ) ^ M by simp, asExtMonom_eq_two, pow_one]
  rw [map_mul, map_mul, hasExt_sc, tau2_mkScalar, map_pow, map_pow, himg, hgen]

private theorem tauGen_pow_sub_monom_expand (M r : ℕ) :
    let g := monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)
    ∃ rem : R1Quot 2,
      tauGen M ^ r = g ^ r + mkScalar 2 (r : ZMod 2) * g ^ (r + 1) + rem ∧
      R1ValGe 2 (((r + 2 : ℕ) : ℚ) / (2 : ℚ) ^ M) rem := by
  dsimp only
  let g := monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)
  let δ : ℚ := 1 / (2 : ℚ) ^ M
  have hg_ge : R1ValGe 2 δ g := r1ValGe_of_monom 2 _ _ _
  have hinv_exp : ∀ m : ℕ, ∃ rem : R1Quot 2,
      invOneAddMonom 2 M ^ m = 1 + mkScalar 2 (m : ZMod 2) * g + rem ∧ R1ValGe 2 (2 * δ) rem := by
    have hbase : ∃ rem1 : R1Quot 2, invOneAddMonom 2 M = 1 + g + rem1 ∧ R1ValGe 2 (2 * δ) rem1 := by
      -- Note: for `M = 0`, `g = 0` so `invOneAddMonom 2 0 = 1` (`rem1 = 0`).
      by_cases hM0 : M = 0
      · subst hM0
        have hg0 : g = 0 := by
          apply r1_eq_zero_of_valGe_ge_one 2 (a := 1) le_rfl
          simpa [δ] using hg_ge
        refine ⟨0, ?_, r1ValGe_zero 2 _⟩
        rw [hg0, add_zero, add_zero]
        have h1 := invOneAddMonom_mul 2 0
        have hg0' : monomR1 2 (1 / ((2 : ℕ) : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow_w10 2 0) = 0 := hg0
        rw [hg0', add_zero, mul_one] at h1; exact h1
      · have h2le : 2 ≤ 2 ^ M := le_trans (by omega) (Nat.le_self_pow hM0 2)
        let rem1 : R1Quot 2 := ∑ j ∈ (Finset.range (2 ^ M)).filter (2 ≤ ·), g ^ j
        refine ⟨rem1, ?_, ?_⟩
        · unfold invOneAddMonom
          have hsum_eq : (∑ j ∈ Finset.range (2 ^ M),
              (-monomR1 2 (1 / ((2 : ℕ) : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩) ^ j) =
              ∑ j ∈ Finset.range (2 ^ M), g ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [r1_char2_neg]; congr 1
          rw [hsum_eq]
          have h0 : 0 ∈ Finset.range (2 ^ M) := Finset.mem_range.mpr (by omega)
          have h1 : 1 ∈ (Finset.range (2 ^ M)).erase 0 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1, pow_zero, pow_one, ← add_assoc]
          congr 1; dsimp only [rem1]; apply Finset.sum_congr
          · ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
          · intro _ _; rfl
        · apply r1ValGe_sum_w10 2 (2 * δ)
          intro j hj
          have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
          have hle : 2 * δ ≤ (j : ℚ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) (by dsimp only [δ]; positivity)
          exact r1ValGe_mono 2 hle (r1ValGe_pow_w10 2 hg_ge j)
    obtain ⟨rem1, hrem1_eq, hrem1_ge⟩ := hbase
    intro m; induction m with
    | zero => refine ⟨0, by simp [mkScalar_zero], r1ValGe_zero 2 _⟩
    | succ m ih =>
      obtain ⟨rem, hrem_eq, hrem_ge⟩ := ih
      let rem' := rem1 + mkScalar 2 (m : ZMod 2) * (g * g) + mkScalar 2 (m : ZMod 2) * (g * rem1) +
        rem + rem * g + rem * rem1
      refine ⟨rem', ?_, ?_⟩
      · have hsc : mkScalar 2 ((m + 1 : ℕ) : ZMod 2) = mkScalar 2 (m : ZMod 2) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, mkScalar_add, mkScalar_one]
        rw [pow_succ, hrem_eq, hrem1_eq, hsc]; dsimp only [rem']; ring
      · have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
        have hgg : R1ValGe 2 (2 * δ) (g * g) := by
          have := r1ValGe_mul 2 hg_ge hg_ge; rwa [show δ + δ = 2 * δ by ring] at this
        have h1 : R1ValGe 2 (2 * δ) (mkScalar 2 (m : ZMod 2) * (g * g)) := by
          have := r1ValGe_mul 2 (r1ValGe_zero_all 2 (mkScalar 2 (m : ZMod 2))) hgg; rwa [zero_add] at this
        have h2 : R1ValGe 2 (2 * δ) (mkScalar 2 (m : ZMod 2) * (g * rem1)) :=
          r1ValGe_mono 2 (by linarith) (r1ValGe_mul 2 (r1ValGe_zero_all 2 (mkScalar 2 (m : ZMod 2)))
            (r1ValGe_mul 2 hg_ge hrem1_ge))
        have h3 : R1ValGe 2 (2 * δ) (rem * g) := r1ValGe_mono 2 (by linarith) (r1ValGe_mul 2 hrem_ge hg_ge)
        have h4 : R1ValGe 2 (2 * δ) (rem * rem1) := r1ValGe_mono 2 (by linarith) (r1ValGe_mul 2 hrem_ge hrem1_ge)
        exact r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2 hrem1_ge h1) h2) hrem_ge) h3) h4
  obtain ⟨rem0, hrem0_eq, hrem0_ge⟩ := hinv_exp r
  refine ⟨g ^ r * rem0, ?_, ?_⟩
  · unfold tauGen; rw [mul_pow, hrem0_eq]; dsimp only [g]; rw [pow_succ]; ring
  · have hmul := r1ValGe_mul 2 (r1ValGe_pow_w10 2 hg_ge r) hrem0_ge
    have heq : (r : ℚ) * δ + 2 * δ = ((r + 2 : ℕ) : ℚ) / (2 : ℚ) ^ M := by
      dsimp only [δ]; push_cast; ring
    rwa [heq] at hmul

/-- **Exact Fixed-Mod-`t^{1/2}` Descent Lemma:**
If `x ∈ R1Quot 2` satisfies `R1ValGe 2 (1 / 2) (tau2 x + x)`, then there exists `y ∈ R1Quot 2`
such that `R1ValGe 2 (1 / 4) (x + asExtEmbed 2 y)`! -/
theorem tau2_fix_mod_half_eq_asExtEmbed_mod_quarter {x : R1Quot 2}
    (hfix : R1ValGe 2 ((1 : ℚ) / 2) (tau2 x + x)) :
    ∃ y : R1Quot 2, R1ValGe 2 ((1 : ℚ) / 4) (x + asExtEmbed 2 y) := by
  obtain ⟨M, hM⟩ := exists_inR1Layer 2 x
  -- Step 1: By greedy elimination inside `InR1Layer 2 M` (using `asExtEmbed 2 (t^{s/2^{M-1}}) ∈ Layer M`
  -- with exact leading term `t^{2s/2^M}`!), find `y ∈ R1Quot 2` such that `z := x + asExtEmbed 2 y`
  -- lies in `InR1Layer 2 M` AND has zero even-numerator coefficients strictly below `1/4`!
  by_cases hM_le2 : M ≤ 2
  · -- For `M ≤ 2`, the only exponents `< 1/4` in layer `M` is `0` (scalar)!
    let c0 := r1Coeff 2 0 one_pos x
    refine ⟨mkScalar 2 c0, ?_⟩
    have hasExt_sc : asExtEmbed 2 (mkScalar 2 c0) = mkScalar 2 c0 := by
      have hc : mkScalar 2 c0 = ((c0.val : ℕ) : R1Quot 2) := by
        have hnat : ∀ m : ℕ, (m : R1Quot 2) = mkScalar 2 (m : ZMod 2) := by
          intro m; induction m with
          | zero => simp [mkScalar_zero]
          | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
        rw [hnat, ZMod.natCast_zmod_val]
      rw [hc, map_natCast]
    rw [hasExt_sc]
    intro q hq1 hqlt
    rw [r1Coeff_add_w10]
    by_cases hq0 : q = 0
    · subst hq0; unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single_same]
      have h2z : ∀ c : ZMod 2, c + c = 0 := CharTwo.add_self_eq_zero
      exact h2z c0
    · unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single, ite_eq_right hq0, add_zero]
      by_contra hne
      obtain ⟨r, hr⟩ := inR1Layer_mono 2 hM_le2 hM q hq1 hne
      cases r with
      | zero => exact hq0 (by simpa using hr)
      | succ r' =>
        have hge : (1 : ℚ) / 4 ≤ ((r' + 1 : ℕ) : ℚ) / (2 : ℚ) ^ 2 := by
          have : (1 : ℚ) ≤ ((r' + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos r'
          norm_num; linarith
        linarith
  · -- `M ≥ 3`: let `K := 2 ^ (M - 3)` so `s < K ↔ (2 * s) / 2^M < 1/4`!
    have hM3 : 3 ≤ M := by omega
    have hK_pow : 4 * (2 ^ (M - 3)) = 2 ^ (M - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
    have hK_powM : 8 * (2 ^ (M - 3)) = 2 ^ M := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
    -- Induction on `j ≤ 2 ^ (M - 3)`: find `y` such that `z = x + asExtEmbed 2 y` lies in `Layer M`
    -- and has `r1Coeff 2 ((2*s)/2^M) z = 0` for all `s < j`!
    have h_elim : ∀ j ≤ 2 ^ (M - 3), ∃ y : R1Quot 2,
        InR1Layer 2 M (x + asExtEmbed 2 y) ∧
        ∀ s < j, ∀ (hs : ((2 * s : ℕ) : ℚ) / (2 : ℚ) ^ M < 1),
          r1Coeff 2 (((2 * s : ℕ) : ℚ) / (2 : ℚ) ^ M) hs (x + asExtEmbed 2 y) = 0 := by
      intro j; induction j with
      | zero => intro _; exact ⟨0, by simpa using hM, fun s hs => (Nat.not_lt_zero s hs).elim⟩
      | succ j ih =>
        intro hj
        obtain ⟨y, hy_lay, hy_zero⟩ := ih (by omega)
        have hj_lt : ((2 * j : ℕ) : ℚ) / (2 : ℚ) ^ M < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast (show 2 * j < 2 ^ M by omega)
        let cj := r1Coeff 2 (((2 * j : ℕ) : ℚ) / (2 : ℚ) ^ M) hj_lt (x + asExtEmbed 2 y)
        let term : R1Quot 2 := mkScalar 2 cj *
          monomR1 2 ((j : ℚ) / (2 : ℚ) ^ (M - 1)) (by positivity) ⟨j, M - 1, by simp⟩
        have hterm_val : ((j : ℚ) / (2 : ℚ) ^ (M - 1)) = ((2 * j : ℕ) : ℚ) / (2 : ℚ) ^ M := by
          have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow]; push_cast; field_simp
        have hphi_term_lay : InR1Layer 2 M (asExtEmbed 2 term) := by
          dsimp only [term]; rw [map_mul]
          have hasExt_sc : asExtEmbed 2 (mkScalar 2 cj) = mkScalar 2 cj := by
            have hc : mkScalar 2 cj = ((cj.val : ℕ) : R1Quot 2) := by
              have hnat : ∀ m : ℕ, (m : R1Quot 2) = mkScalar 2 (m : ZMod 2) := by
                intro m; induction m with
                | zero => simp [mkScalar_zero]
                | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
              rw [hnat, ZMod.natCast_zmod_val]
            rw [hc, map_natCast]
          rw [hasExt_sc]
          apply inR1Layer_mul 2 M
          · intro q hq1 hne; unfold mkScalar at hne; rw [r1Coeff_mkR1, HahnSeries.coeff_single] at hne
            split_ifs at hne with hq0
            · exact ⟨0, by rw [hq0]; simp⟩
            · exact (hne rfl).elim
          · rw [asExtEmbed_monom 2 (by positivity) ⟨j, M - 1, by simp⟩, asExtMonom_eq_two]
            apply inR1Layer_pow 2 M
            unfold asExtGen
            apply inR1Layer_mul 2 M
            · intro q hq1 hne; unfold monomR1 at hne; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
              split_ifs at hne with heq
              · refine ⟨2, ?_⟩; simp only [Nat.cast_ofNat] at heq ⊢
                rw [heq, show (2 : ℚ) ^ M = (2 : ℚ) ^ (M - 1) * 2 by
                  rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; field_simp
              · exact (hne rfl).elim
            · unfold asExtUnitInv; apply inR1Layer_sum_w10 2 M; intro k _
              apply inR1Layer_pow 2 M; intro q hq1 hne
              unfold monomR1 at hne; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
              split_ifs at hne with heq
              · refine ⟨1, ?_⟩; rw [heq, Nat.sub_add_cancel (by omega)]; norm_num
              · exact (hne rfl).elim
        refine ⟨y + term, ?_, ?_⟩
        · rw [map_add, ← add_assoc]; exact inR1Layer_add 2 M hy_lay hphi_term_lay
        · intro s hs hslt
          rw [map_add, ← add_assoc, r1Coeff_add_w10]
          have hlead := asExtMonom_leadingVal 2 (q := (j : ℚ) / (2 : ℚ) ^ (M - 1))
            (by positivity) (by rwa [hterm_val]) ⟨j, M - 1, by simp⟩
          have hphi_t : asExtEmbed 2 term = mkScalar 2 cj * asExtMonom 2 ((j : ℚ) / (2 : ℚ) ^ (M - 1)) := by
            dsimp only [term]; rw [map_mul, asExtEmbed_monom 2 (by positivity) ⟨j, M - 1, by simp⟩]
            congr 1
            have hc : mkScalar 2 cj = ((cj.val : ℕ) : R1Quot 2) := by
              have hnat : ∀ m : ℕ, (m : R1Quot 2) = mkScalar 2 (m : ZMod 2) := by
                intro m; induction m with
                | zero => simp [mkScalar_zero]
                | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
              rw [hnat, ZMod.natCast_zmod_val]
            rw [hc, map_natCast]
          rw [hphi_t, r1Coeff_mkScalar_mul_w10]
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hs_lt | hs_eq
          · rw [hy_zero s hs_lt hslt, zero_add]
            have hlt_q : ((2 * s : ℕ) : ℚ) / (2 : ℚ) ^ M < (j : ℚ) / (2 : ℚ) ^ (M - 1) := by
              rw [hterm_val]; apply div_lt_div_of_pos_right _ (by positivity)
              exact_mod_cast (show 2 * s < 2 * j by omega)
            rw [hlead.2 _ hlt_q, mul_zero]
          · subst hs_eq
            have h1 := hlead.1
            have h2 : r1Coeff 2 (((2 * s : ℕ) : ℚ) / (2 : ℚ) ^ M) hslt
                (asExtMonom 2 ((s : ℚ) / (2 : ℚ) ^ (M - 1))) = 1 := by
              rw [r1Coeff_congr 2 hslt _ hterm_val.symm]; exact h1
            rw [h2, mul_one]
            have h2z : ∀ c : ZMod 2, c + c = 0 := CharTwo.add_self_eq_zero
            exact h2z cj
    obtain ⟨y, hz_lay, hz_even⟩ := h_elim (2 ^ (M - 3)) le_rfl
    refine ⟨y, ?_⟩
    set z := x + asExtEmbed 2 y
    have hz_fix : R1ValGe 2 (1 / 2) (tau2 z + z) := by
      dsimp only [z]
      rw [map_add, tau2_comp_asExtEmbed]
      have hrearr : tau2 x + asExtEmbed 2 y + (x + asExtEmbed 2 y) = tau2 x + x := by
        have h0 := r1_char2_add_self (asExtEmbed 2 y)
        linear_combination h0
      rw [hrearr]; exact hfix
    -- Suppose for contradiction `¬ R1ValGe 2 (1/4) z`!
    by_contra hnot
    -- Find the smallest `r₀ < 2^(M-2)` with `r1Coeff 2 (r₀ / 2^M) z ≠ 0`!
    let S : Finset ℕ := (Finset.range (2 ^ (M - 2))).filter fun r =>
      ∃ (hr : r < 2 ^ M), r1Coeff 2 ((r : ℚ) / (2 : ℚ) ^ M)
        (by rw [div_lt_one (by positivity)]; exact_mod_cast hr) z ≠ 0
    have hSne : S.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      apply hnot; intro q hq1 hqlt
      by_contra hne
      obtain ⟨r, hr⟩ := inR1Layer_two_elim hz_lay hq1 hne
      have hr_lt : r < 2 ^ (M - 2) := by
        have h1 : (r : ℚ) / (2 : ℚ) ^ M < 1 / 4 := hr ▸ hqlt
        have hpow : (2 : ℚ) ^ M = 4 * (2 : ℚ) ^ (M - 2) := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]; congr 1; omega
        rw [hpow, div_lt_iff₀ (by positivity)] at h1
        have h2 : (r : ℚ) < (2 : ℚ) ^ (M - 2) := by linarith
        exact_mod_cast h2
      have hr_ltM : r < 2 ^ M := lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) (by omega))
      have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_ltM, by
        rwa [r1Coeff_congr 2 _ hq1 hr.symm]⟩
      rw [hEmp] at hmem; exact (Finset.notMem_empty r hmem).elim
    let r₀ := S.min' hSne
    have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hSne
    have hr₀_lt_q : r₀ < 2 ^ (M - 2) := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
    have hr₀_ltM : r₀ < 2 ^ M := (Finset.mem_filter.mp hr₀_mem).2.1
    have hr₀_ne : r1Coeff 2 ((r₀ : ℚ) / (2 : ℚ) ^ M)
        (by rw [div_lt_one (by positivity)]; exact_mod_cast hr₀_ltM) z ≠ 0 :=
      (Finset.mem_filter.mp hr₀_mem).2.2
    -- Every `r < 2^(M-2)` with nonzero coeff in `z` must be ODD (since all even `< 1/4` were killed)!
    have hr_odd : ∀ (r : ℕ), r < 2 ^ (M - 2) → ∀ (hr : r < 2 ^ M),
        r1Coeff 2 ((r : ℚ) / (2 : ℚ) ^ M) (by rw [div_lt_one (by positivity)]; exact_mod_cast hr) z ≠ 0 →
        ¬ (2 ∣ r) := by
      intro r hr_q hrM hne ⟨s, hs⟩
      have hs_lt : s < 2 ^ (M - 3) := by
        have h2p : 2 * 2 ^ (M - 3) = 2 ^ (M - 2) := by rw [← pow_succ']; congr 1; omega
        omega
      have h0 := hz_even s hs_lt (by rw [div_lt_one (by positivity)]; exact_mod_cast (show 2 * s < 2 ^ M by omega))
      exact hne (by rw [r1Coeff_congr 2 _ _ (show (r : ℚ) / (2 : ℚ) ^ M = ((2 * s : ℕ) : ℚ) / (2 : ℚ) ^ M by rw [hs])]; exact h0)
    have hr₀_odd : ¬ (2 ∣ r₀) := hr_odd r₀ hr₀_lt_q hr₀_ltM hr₀_ne
    -- Target exponent `qStar = (r₀ + 1) / 2^M ≤ 1/4 < 1/2`!
    let qStar : ℚ := ((r₀ + 1 : ℕ) : ℚ) / (2 : ℚ) ^ M
    have hqStar_lt_half : qStar < 1 / 2 := by
      dsimp only [qStar]
      have hpow : (2 : ℚ) ^ M = 4 * (2 : ℚ) ^ (M - 2) := by
        rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]; congr 1; omega
      have hle : ((r₀ + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ (M - 2) := by exact_mod_cast (show r₀ + 1 ≤ 2 ^ (M - 2) by omega)
      rw [hpow]; rw [div_lt_iff₀ (by positivity)]; linarith [pow_pos (by norm_num : (0 : ℚ) < 2) (M - 2)]
    have hqStar_lt1 : qStar < 1 := by linarith
    -- Expand `z = ∑ r : Fin (2^M), c_r * g^r` and compute `r1Coeff 2 qStar (tau2 z + z) = 1 ≠ 0`!
    let g := monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)
    have hz_exp : z = ∑ r : Fin (2 ^ M),
        mkScalar 2 (r1Coeff 2 ((r.1 : ℚ) / (2 : ℚ) ^ M)
          (by rw [div_lt_one (by positivity)]; exact_mod_cast r.isLt) z) * g ^ r.1 := by
      apply r1Quot_ext_coeff_w10 2; intro q hq1; rw [r1Coeff_sum_w10]
      by_cases hqM : ∃ r : Fin (2 ^ M), (r.1 : ℚ) / (2 : ℚ) ^ M = q
      · obtain ⟨r1, hr1⟩ := hqM
        rw [Finset.sum_eq_single r1]
        · rw [r1Coeff_mkScalar_mul_w10]; dsimp only [g]; rw [monomR1_pow_w10]; unfold monomR1
          rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_left (by rw [← hr1]; ring), mul_one]
          congr 1; exact hr1.symm
        · intro r _ hne; rw [r1Coeff_mkScalar_mul_w10]; dsimp only [g]; rw [monomR1_pow_w10]; unfold monomR1
          rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
          have hqne : q ≠ (r.1 : ℚ) * (1 / (2 : ℚ) ^ M) := by
            intro hEq; apply hne; apply Fin.ext
            have h1 : (r.1 : ℚ) / (2 : ℚ) ^ M = (r1.1 : ℚ) / (2 : ℚ) ^ M := by rw [hr1, hEq]; ring
            have h2 : (r.1 : ℚ) = (r1.1 : ℚ) := by
              have hm := congrArg (· * (2 : ℚ) ^ M) h1
              rwa [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hm
            exact_mod_cast h2
          rw [ite_eq_right hqne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ r1) hnot
      · have hz0 : r1Coeff 2 q hq1 z = 0 := by
          by_contra hne; obtain ⟨r, hr⟩ := inR1Layer_two_elim hz_lay hq1 hne
          have hrlt : r < 2 ^ M := by
            have : (r : ℚ) < (2 : ℚ) ^ M := by rwa [← div_lt_one (by positivity), ← hr]
            exact_mod_cast this
          exact hqM ⟨⟨r, hrlt⟩, hr.symm⟩
        rw [hz0]; symm; apply Finset.sum_eq_zero; intro r _
        rw [r1Coeff_mkScalar_mul_w10]; dsimp only [g]; rw [monomR1_pow_w10]; unfold monomR1
        rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        have hqne : q ≠ (r.1 : ℚ) * (1 / (2 : ℚ) ^ M) := fun hEq => hqM ⟨r, by rw [hEq]; ring⟩
        rw [ite_eq_right hqne, mul_zero]
    have htau_plus : tau2 z + z = ∑ r : Fin (2 ^ M),
        mkScalar 2 (r1Coeff 2 ((r.1 : ℚ) / (2 : ℚ) ^ M)
          (by rw [div_lt_one (by positivity)]; exact_mod_cast r.isLt) z) * (tauGen M ^ r.1 + g ^ r.1) := by
      conv_lhs => rw [hz_exp]
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, tau2_mkScalar, map_pow, tau2_inv_pow, mul_add]
    have hcoeff_ne : r1Coeff 2 qStar hqStar_lt1 (tau2 z + z) ≠ 0 := by
      rw [htau_plus, r1Coeff_sum_w10]
      rw [Finset.sum_eq_single (⟨r₀, hr₀_ltM⟩ : Fin (2 ^ M))]
      · rw [r1Coeff_mkScalar_mul_w10]
        obtain ⟨rem, hrem_eq, hrem_ge⟩ := tauGen_pow_sub_monom_expand M r₀
        have hsum_r0 : tauGen M ^ r₀ + g ^ r₀ = mkScalar 2 (r₀ : ZMod 2) * g ^ (r₀ + 1) + rem := by
          rw [hrem_eq]
          have h0 := r1_char2_add_self (g ^ r₀)
          linear_combination h0
        rw [hsum_r0, r1Coeff_add_w10 2 qStar hqStar_lt1 (mkScalar 2 (r₀ : ZMod 2) * g ^ (r₀ + 1)) rem, r1Coeff_mkScalar_mul_w10]
        have hrem0 : r1Coeff 2 qStar hqStar_lt1 rem = 0 := by
          apply hrem_ge qStar hqStar_lt1
          dsimp only [qStar]; apply div_lt_div_of_pos_right _ (by positivity); exact_mod_cast (by omega : r₀ + 1 < r₀ + 2)
        have hg_coeff : r1Coeff 2 qStar hqStar_lt1 (g ^ (r₀ + 1)) = 1 := by
          dsimp only [g, qStar]; rw [monomR1_pow_w10]; unfold monomR1
          rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_left (by ring)]
        have hr0_zmod : (r₀ : ZMod 2) = 1 := by
          have hne0 : (r₀ : ZMod 2) ≠ 0 := fun h0 => hr₀_odd ((ZMod.natCast_eq_zero_iff r₀ 2).mp h0)
          have hcard : ∀ c : ZMod 2, c ≠ 0 → c = 1 := fun _ hc => zmod2_eq_one_of_ne_zero hc
          exact hcard _ hne0
        rw [hrem0, add_zero, hg_coeff, hr0_zmod, mul_one, mul_one]
        exact hr₀_ne
      · intro r _ hne
        rw [r1Coeff_mkScalar_mul_w10]
        by_cases hc0 : r1Coeff 2 ((r.1 : ℚ) / (2 : ℚ) ^ M)
            (by rw [div_lt_one (by positivity)]; exact_mod_cast r.isLt) z = 0
        · rw [hc0, zero_mul]
        · -- `r.1 ≠ r₀` and `c_r ≠ 0`!
          have hr_gt : r₀ + 1 < r.1 + 1 := by
            by_cases hr_q : r.1 < 2 ^ (M - 2)
            · have hmem : r.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_q, r.2, hc0⟩
              have hle : r₀ ≤ r.1 := Finset.min'_le S r.1 hmem
              have hne_nat : r.1 ≠ r₀ := fun h => hne (Fin.ext h)
              omega
            · omega
          -- Since `r.1 > r₀` AND `r₀ + 1 < r.1 + 1`: wait, we need `r₀ + 1 < r.1` (if `r.1 < 2^(M-2)` then both are odd so `r.1 ≥ r₀ + 2`; if `r.1 ≥ 2^(M-2)` then `r.1 ≥ r₀ + 1`, so `r.1 + 1 ≥ r₀ + 2`!).
          -- Check: `tauGen M ^ r.1 + g ^ r.1` has `R1ValGe ((r.1 + 1) / 2^M)` ALWAYS, and `(r.1 + 1) > r₀ + 1`!!
          obtain ⟨rem, hrem_eq, hrem_ge⟩ := tauGen_pow_sub_monom_expand M r.1
          have hsum_r : tauGen M ^ r.1 + g ^ r.1 = mkScalar 2 (r.1 : ZMod 2) * g ^ (r.1 + 1) + rem := by
            rw [hrem_eq]
            have h0 := r1_char2_add_self (g ^ r.1)
            linear_combination h0
          have hval_r : R1ValGe 2 (((r.1 + 1 : ℕ) : ℚ) / (2 : ℚ) ^ M) (tauGen M ^ r.1 + g ^ r.1) := by
            rw [hsum_r]
            apply r1ValGe_add 2
            · have h1 := r1ValGe_mul 2 (r1ValGe_zero_all 2 (mkScalar 2 (r.1 : ZMod 2)))
                (r1ValGe_pow_w10 2 (r1ValGe_of_monom 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w10 2 M)) (r.1 + 1))
              have heq : 0 + ((r.1 + 1 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ M) = ((r.1 + 1 : ℕ) : ℚ) / (2 : ℚ) ^ M := by ring
              rwa [heq] at h1
            · apply r1ValGe_mono 2 _ hrem_ge
              apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast (by omega : r.1 + 1 ≤ r.1 + 2)
          have h0_coeff : r1Coeff 2 qStar hqStar_lt1 (tauGen M ^ r.1 + g ^ r.1) = 0 := by
            apply hval_r qStar hqStar_lt1
            dsimp only [qStar]; apply div_lt_div_of_pos_right _ (by positivity); exact_mod_cast hr_gt
          rw [h0_coeff, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ (⟨r₀, hr₀_ltM⟩ : Fin (2 ^ M))) hnot
    exact hcoeff_ne (hz_fix qStar hqStar_lt1 hqStar_lt_half)

/-- Higher-degree tame-wild $\Sigma_1$ predicate `EnRel n R a := ∃ U : R, U^(2^n) = a * (1 + U)`. -/
def EnRel (n : ℕ) (R : Type*) [CommRing R] (a : R) : Prop :=
  ∃ U : R, U ^ (2 ^ n) = a * (1 + U)

/-- **HEADLINE THEOREM 2A (All-`n` Tame-Eigenspace Orthogonality `E_n(asExtEmbed 2 a) ↔ E_n(a)`):**
For EVERY `n ≥ 2` and EVERY `a ∈ IsInvPElem 2 (R1Quot 2)`, `asExtEmbed 2` preserves AND reflects
`EnRel n` identically: `EnRel n (R1Quot 2) (asExtEmbed 2 a) ↔ EnRel n (R1Quot 2) a`!
(Proved purely inside `R1Quot 2` via `tau2` + `tau2_fix_mod_half_eq_asExtEmbed_mod_quarter` + 1-step quartic correction!) -/
theorem En_asExtEmbed_iff (n : ℕ) (hn : 2 ≤ n) {a : R1Quot 2} (ha : IsInvPElem 2 (R1Quot 2) a) :
    EnRel n (R1Quot 2) (asExtEmbed 2 a) ↔ EnRel n (R1Quot 2) a := by
  constructor
  · rintro ⟨U, hU⟩
    -- Step 1: Apply `tau2` to `U^(2^n) = phi(a) * (1 + U)` -> `D := tau2 U + U` satisfies `D^(2^n) = phi(a) * D`!
    have hpow_add : ∀ k (x y : R1Quot 2), (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
      intro k x y; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, r1_char2_sq_add, ← pow_mul, ← pow_mul, ← pow_succ]
    have htauU : (tau2 U) ^ (2 ^ n) = asExtEmbed 2 a * (1 + tau2 U) := by
      have h := congrArg tau2 hU
      rwa [map_pow, map_mul, map_add, map_one, tau2_comp_asExtEmbed] at h
    set D := tau2 U + U
    have hD_eq : D ^ (2 ^ n) = asExtEmbed 2 a * D := by
      dsimp only [D]; rw [hpow_add, htauU, hU]
      have h0 := r1_char2_add_self (asExtEmbed 2 a)
      linear_combination h0
    -- Step 2: Prove `R1ValGe 2 (1/2) D` (since `1 / (2 * (2^n - 1)) ∉ ℤ[1/2]` for `n ≥ 2`!)!
    have hD_ge : R1ValGe 2 (1 / 2) D := by
      by_contra hnot
      have hD_ne : D ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 _)
      obtain ⟨q, hq1, hq0, hq_zp, hlead⟩ := exists_leadingVal_of_ne_zero 2 hD_ne
      have hq_lt_half : q < 1 / 2 := by
        by_contra hge; push Not at hge
        exact hnot fun r _ hr => hlead.2 r (by linarith)
      have hphi_a_ge : R1ValGe 2 (1 / 2) (asExtEmbed 2 a) :=
        r1_valGe_half_of_isInv2 (asExtEmbed_preserves_isInv2 ha)
      have hD_q_ge : R1ValGe 2 q D := fun r _ hr => hlead.2 r hr
      -- If `2^n * q ≥ 1`, then `D^(2^n) = 0`, so `phi(a) * D = 0`, contradicting leading term at `1/2 + q < 1`!
      by_cases h2nq : (2 : ℚ) ^ n * q < 1
      · -- Leading term of `D^(2^n)` is at `2^n * q < 1`!
        have hpow_ne : r1Coeff 2 ((2 : ℚ) ^ n * q) h2nq (D ^ (2 ^ n)) ≠ 0 := by
          obtain ⟨fD, hfD⟩ := Quotient.exists_rep D
          have hfD_in : InR1 2 fD.1 := fD.2
          have hD_mk : D = mkR1 2 fD.1 hfD_in := hfD.symm
          have hiter : ∀ k (r : ℚ), (fD.1 ^ (2 ^ k)).coeff r = fD.1.coeff (r / (2 : ℚ) ^ k) := by
            intro k; induction k with
            | zero => intro r; simp
            | succ k ih =>
              intro r; rw [pow_succ, pow_mul, hahn_coeff_pow_prime 2 (fD.1 ^ (2 ^ k)) r, ih, div_div]
              congr 1; rw [pow_succ (2 : ℚ) k]; ring
          rw [hD_mk, ← mkR1_pow, r1Coeff_mkR1, hiter n, mul_div_cancel_left₀ _ (by positivity)]
          have := hlead.1; rwa [hD_mk, r1Coeff_mkR1] at this
        -- Meanwhile `phi(a) * D` has `R1ValGe (1/2 + q)` AND exact leading coeff `≠ 0` at `1/2 + q < 1`!
        have hmul_ge : R1ValGe 2 (1 / 2 + q) (asExtEmbed 2 a * D) := r1ValGe_mul 2 hphi_a_ge hD_q_ge
        have hlt_eq : (2 : ℚ) ^ n * q = 1 / 2 + q := by
          rcases lt_trichotomy ((2 : ℚ) ^ n * q) (1 / 2 + q) with hlt | heq | hgt
          · exfalso; rw [hD_eq] at hpow_ne; exact hpow_ne (hmul_ge _ h2nq hlt)
          · exact heq
          · exfalso
            -- `1/2 + q < 2^n * q < 1`, so `r1Coeff (1/2 + q) (D^(2^n)) = 0`, yet `r1Coeff (1/2 + q) (phi(a) * D) ≠ 0`!
            have hDpow_ge : R1ValGe 2 ((2 : ℚ) ^ n * q) (D ^ (2 ^ n)) := by
              have h := r1ValGe_pow_w10 2 hD_q_ge (2 ^ n); simpa using h
            have h0 := hDpow_ge (1 / 2 + q) (by linarith) hgt
            rw [hD_eq] at h0
            obtain ⟨fa, hfa⟩ := Quotient.exists_rep (asExtEmbed 2 a)
            obtain ⟨fD, hfD⟩ := Quotient.exists_rep D
            have hfa_in : InR1 2 fa.1 := fa.2; have hfD_in : InR1 2 fD.1 := fD.2
            have ha_mk : asExtEmbed 2 a = mkR1 2 fa.1 hfa_in := hfa.symm
            have hD_mk : D = mkR1 2 fD.1 hfD_in := hfD.symm
            rw [ha_mk, hD_mk, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at h0
            have ha_half : fa.1.coeff (1 / 2) = 1 := by
              have := r1_coeff_half_eq_one_of_isInv2 (asExtEmbed_preserves_isInv2 ha); rwa [ha_mk, r1Coeff_mkR1] at this
            have hfD_q : fD.1.coeff q ≠ 0 := by have := hlead.1; rwa [hD_mk, r1Coeff_mkR1] at this
            have hmem : ((1 : ℚ) / 2, q) ∈ Finset.antidiagonal fa.1.isPWO_support fD.1.isPWO_support (1 / 2 + q) := by
              rw [Finset.mem_antidiagonal]
              exact ⟨(HahnSeries.mem_support _ _).mpr (by rw [ha_half]; exact one_ne_zero),
                (HahnSeries.mem_support _ _).mpr hfD_q, rfl⟩
            rw [Finset.sum_eq_single ((1 : ℚ) / 2, q)] at h0
            · rw [ha_half, one_mul] at h0; exact hfD_q h0
            · intro t ht hne_t; rw [Finset.mem_antidiagonal] at ht
              have ht1_ge : (1 : ℚ) / 2 ≤ t.1 := by
                by_contra hlt; push Not at hlt
                have h := hphi_a_ge t.1 (by linarith [(hfD_in.1 t.2 ht.2.1).1, ht.2.2]) hlt
                rw [ha_mk, r1Coeff_mkR1] at h; exact ((HahnSeries.mem_support _ _).mp ht.1) h
              have ht2_ge : q ≤ t.2 := by
                by_contra hlt; push Not at hlt
                have h := hlead.2 t.2 hlt; rw [hD_mk, r1Coeff_mkR1] at h
                exact ((HahnSeries.mem_support _ _).mp ht.2.1) h
              exfalso; apply hne_t; ext <;> linarith [ht.2.2]
            · intro hnot; exact absurd hmem hnot
        -- Now `(2^n - 1) * q = 1/2` with `q = a_nat / 2^k` (`IsZInvP 2 q`), forcing odd `2^n - 1 ≥ 3` to divide `2^k`!
        obtain ⟨num, k, hq_eq⟩ := exists_nat_div_pow_two hq0 hq_zp
        rw [hq_eq] at hlt_eq
        have hcross : ((2 ^ n - 1 : ℕ) : ℚ) * (num : ℚ) * 2 = (2 : ℚ) ^ k := by
          have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
          rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          have hm := congrArg (· * ((2 : ℚ) ^ k * 2)) hlt_eq
          have hpos : (2 : ℚ) ^ k ≠ 0 := by positivity
          have hl : (2 : ℚ) ^ n * ((num : ℚ) / (2 : ℚ) ^ k) * ((2 : ℚ) ^ k * 2) = (2 : ℚ) ^ n * (num : ℚ) * 2 := by
            field_simp
          have hr : (1 / 2 + (num : ℚ) / (2 : ℚ) ^ k) * ((2 : ℚ) ^ k * 2) = (2 : ℚ) ^ k + (num : ℚ) * 2 := by
            field_simp
          rw [hl, hr] at hm
          linarith
        have hnat : (2 ^ n - 1) * num * 2 = 2 ^ k := by exact_mod_cast hcross
        have hdvd : (2 ^ n - 1) ∣ 2 ^ k := ⟨num * 2, by linarith⟩
        have hcop : Nat.Coprime (2 ^ n - 1) 2 := by
          have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
          have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
          have hodd : Odd (2 ^ n - 1) := by
            obtain ⟨m, hm⟩ := h2dvd
            refine ⟨m - 1, ?_⟩; omega
          exact hodd.coprime_two_right
        have hcop_pow : Nat.Coprime (2 ^ n - 1) (2 ^ k) := hcop.pow_right k
        have h1_eq : 2 ^ n - 1 = 1 := Nat.eq_one_of_dvd_coprimes hcop_pow dvd_rfl hdvd
        have hge4 : 4 ≤ 2 ^ n := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
          omega
        omega
      · push Not at h2nq
        -- `D^(2^n) = 0`, so `phi(a) * D = 0`, yet `1/2 + q < 1` has nonzero coeff in `phi(a) * D`!
        have hDpow0 : D ^ (2 ^ n) = 0 := by
          apply r1_eq_zero_of_valGe_ge_one 2 (a := (2 : ℚ) ^ n * q) h2nq
          have h := r1ValGe_pow_w10 2 hD_q_ge (2 ^ n); simpa using h
        rw [hDpow0] at hD_eq
        obtain ⟨fa, hfa⟩ := Quotient.exists_rep (asExtEmbed 2 a)
        obtain ⟨fD, hfD⟩ := Quotient.exists_rep D
        have hfa_in : InR1 2 fa.1 := fa.2; have hfD_in : InR1 2 fD.1 := fD.2
        have ha_mk : asExtEmbed 2 a = mkR1 2 fa.1 hfa_in := hfa.symm
        have hD_mk : D = mkR1 2 fD.1 hfD_in := hfD.symm
        have h0 := congrArg (r1Coeff 2 (1 / 2 + q) (by linarith)) hD_eq.symm
        rw [r1Coeff_zero, ha_mk, hD_mk, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at h0
        have ha_half : fa.1.coeff (1 / 2) = 1 := by
          have := r1_coeff_half_eq_one_of_isInv2 (asExtEmbed_preserves_isInv2 ha); rwa [ha_mk, r1Coeff_mkR1] at this
        have hfD_q : fD.1.coeff q ≠ 0 := by have := hlead.1; rwa [hD_mk, r1Coeff_mkR1] at this
        have hmem : ((1 : ℚ) / 2, q) ∈ Finset.antidiagonal fa.1.isPWO_support fD.1.isPWO_support (1 / 2 + q) := by
          rw [Finset.mem_antidiagonal]
          exact ⟨(HahnSeries.mem_support _ _).mpr (by rw [ha_half]; exact one_ne_zero),
            (HahnSeries.mem_support _ _).mpr hfD_q, rfl⟩
        rw [Finset.sum_eq_single ((1 : ℚ) / 2, q)] at h0
        · rw [ha_half, one_mul] at h0; exact hfD_q h0
        · intro t ht hne_t; rw [Finset.mem_antidiagonal] at ht
          have ht1_ge : (1 : ℚ) / 2 ≤ t.1 := by
            by_contra hlt; push Not at hlt
            have h := hphi_a_ge t.1 (by linarith [(hfD_in.1 t.2 ht.2.1).1, ht.2.2]) hlt
            rw [ha_mk, r1Coeff_mkR1] at h; exact ((HahnSeries.mem_support _ _).mp ht.1) h
          have ht2_ge : q ≤ t.2 := by
            by_contra hlt; push Not at hlt
            have h := hlead.2 t.2 hlt; rw [hD_mk, r1Coeff_mkR1] at h
            exact ((HahnSeries.mem_support _ _).mp ht.2.1) h
          exfalso; apply hne_t; ext <;> linarith [ht.2.2]
        · intro hnot; exact absurd hmem hnot
    -- Step 3: Apply `tau2_fix_mod_half_eq_asExtEmbed_mod_quarter` to get `y` with `R1ValGe 2 (1/4) (U + phi(y))`!
    obtain ⟨y, hy_ge⟩ := tau2_fix_mod_half_eq_asExtEmbed_mod_quarter hD_ge
    set R := U + asExtEmbed 2 y
    have hR_pow0 : R ^ (2 ^ n) = 0 := by
      have hge4 : (4 : ℚ) ≤ (2 : ℚ) ^ n := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
        exact_mod_cast (show 4 ≤ 2 ^ n by omega)
      apply r1_eq_zero_of_valGe_ge_one 2 (a := (2 : ℚ) ^ n * ((1 : ℚ) / 4)) (by linarith)
      have h := r1ValGe_pow_w10 2 hy_ge (2 ^ n); simpa using h
    have hphi_rem : asExtEmbed 2 (y ^ (2 ^ n) + a * (1 + y)) = asExtEmbed 2 a * R := by
      rw [map_add, map_pow, map_mul, map_add, map_one]
      have hR_def : U = asExtEmbed 2 y + R := by
        dsimp only [R]; have h0 := r1_char2_add_self (asExtEmbed 2 y); linear_combination -h0
      have hU2 : (asExtEmbed 2 y) ^ (2 ^ n) = asExtEmbed 2 a * (1 + asExtEmbed 2 y) + asExtEmbed 2 a * R := by
        have h1 := hU
        rw [hR_def, hpow_add, hR_pow0, add_zero] at h1
        rw [h1]; ring
      have h0 := r1_char2_add_self (asExtEmbed 2 a * (1 + asExtEmbed 2 y))
      linear_combination hU2 + h0
    -- Step 4: Since `phi(r) = phi(a) * R` has `R1ValGe 2 (3/4)`, `r := y^(2^n) + a*(1+y)` has `R1ValGe 2 (3/4)`!
    set r := y ^ (2 ^ n) + a * (1 + y)
    have hr_ge : R1ValGe 2 (3 / 4) r := by
      have hphi_r_ge : R1ValGe 2 (3 / 4) (asExtEmbed 2 r) := by
        rw [hphi_rem]
        have h := r1ValGe_mul 2 (r1_valGe_half_of_isInv2 (asExtEmbed_preserves_isInv2 ha)) hy_ge
        rwa [show (1 : ℚ) / 2 + 1 / 4 = 3 / 4 by norm_num] at h
      by_contra hnot
      have hr_ne : r ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 _)
      obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero 2 hr_ne
      have hq_lt : q < 3 / 4 := by
        by_contra hge; push Not at hge
        exact hnot fun s _ hs => hlead.2 s (by linarith)
      have hlead_phi := (asExtEmbed_preserves_leadingVal 2 r).mpr hlead
      exact hlead_phi.1 (hphi_r_ge q hq1 hq_lt)
    -- Step 5: Write `r = a * w` with `R1ValGe 2 (1/4) w`, set `U₀ := y + w` -> `U₀^(2^n) = a * (1 + U₀)`!
    have hr_dvd : a ∣ r := ha.2.2 r (by
      apply r1_eq_zero_of_valGe_ge_one 2 (a := (2 : ℕ) * ((3 : ℚ) / 4)) (by norm_num)
      exact r1ValGe_pow_w10 2 hr_ge 2)
    obtain ⟨w, hw⟩ := hr_dvd
    have hw_ge : R1ValGe 2 (1 / 4) w := by
      by_contra hnot
      have hw_ne : w ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 _)
      obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero 2 hw_ne
      have hq_lt : q < 1 / 4 := by
        by_contra hge; push Not at hge
        exact hnot fun s _ hs => hlead.2 s (by linarith)
      have h0 := hr_ge (1 / 2 + q) (by linarith) (by linarith)
      rw [hw] at h0
      obtain ⟨fa, hfa⟩ := Quotient.exists_rep a
      obtain ⟨fw, hfw⟩ := Quotient.exists_rep w
      have hfa_in : InR1 2 fa.1 := fa.2; have hfw_in : InR1 2 fw.1 := fw.2
      have ha_mk : a = mkR1 2 fa.1 hfa_in := hfa.symm
      have hw_mk : w = mkR1 2 fw.1 hfw_in := hfw.symm
      rw [ha_mk, hw_mk, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at h0
      have ha_half : fa.1.coeff (1 / 2) = 1 := by
        have := r1_coeff_half_eq_one_of_isInv2 ha; rwa [ha_mk, r1Coeff_mkR1] at this
      have hfw_q : fw.1.coeff q ≠ 0 := by have := hlead.1; rwa [hw_mk, r1Coeff_mkR1] at this
      have hmem : ((1 : ℚ) / 2, q) ∈ Finset.antidiagonal fa.1.isPWO_support fw.1.isPWO_support (1 / 2 + q) := by
        rw [Finset.mem_antidiagonal]
        exact ⟨(HahnSeries.mem_support _ _).mpr (by rw [ha_half]; exact one_ne_zero),
          (HahnSeries.mem_support _ _).mpr hfw_q, rfl⟩
      rw [Finset.sum_eq_single ((1 : ℚ) / 2, q)] at h0
      · rw [ha_half, one_mul] at h0; exact hfw_q h0
      · intro t ht hne_t; rw [Finset.mem_antidiagonal] at ht
        have ht1_ge : (1 : ℚ) / 2 ≤ t.1 := by
          by_contra hlt; push Not at hlt
          have h := r1_valGe_half_of_isInv2 ha t.1 (by linarith [(hfw_in.1 t.2 ht.2.1).1, ht.2.2]) hlt
          rw [ha_mk, r1Coeff_mkR1] at h; exact ((HahnSeries.mem_support _ _).mp ht.1) h
        have ht2_ge : q ≤ t.2 := by
          by_contra hlt; push Not at hlt
          have h := hlead.2 t.2 hlt; rw [hw_mk, r1Coeff_mkR1] at h
          exact ((HahnSeries.mem_support _ _).mp ht.2.1) h
        exfalso; apply hne_t; ext <;> linarith [ht.2.2]
      · intro hnot; exact absurd hmem hnot
    have hw_pow0 : w ^ (2 ^ n) = 0 := by
      have hge4 : (4 : ℚ) ≤ (2 : ℚ) ^ n := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
        exact_mod_cast (show 4 ≤ 2 ^ n by omega)
      apply r1_eq_zero_of_valGe_ge_one 2 (a := (2 : ℚ) ^ n * ((1 : ℚ) / 4)) (by linarith)
      have h := r1ValGe_pow_w10 2 hw_ge (2 ^ n); simpa using h
    refine ⟨y + w, ?_⟩
    rw [hpow_add, hw_pow0, add_zero]
    have h0 := r1_char2_add_self (a * (1 + y))
    have hr_eq : y ^ (2 ^ n) + a * (1 + y) = a * w := hw
    linear_combination hr_eq - h0
  · rintro ⟨U, hU⟩
    refine ⟨asExtEmbed 2 U, ?_⟩
    rw [← map_pow, hU, map_mul, map_add, map_one]

/-- **HEADLINE THEOREM 2B (All-`n` `E_n` Orthogonality Between `RCrit 2` and `R1Quot 2`):**
For EVERY `n ≥ 2` and EVERY `a ∈ IsInvPElem 2 (R1Quot 2)`:
`EnRel n (RCrit 2) (toRCrit 2 0 a) ↔ EnRel n (R1Quot 2) a`!
In particular, `toRCrit 2 0 (t^{1/2})` STILL fails `EnRel n` in `RCrit 2` for ALL `n ≥ 2`! -/
theorem En_RCrit_iff_R1 (n : ℕ) (hn : 2 ≤ n) {a : R1Quot 2} (ha : IsInvPElem 2 (R1Quot 2) a) :
    EnRel n (RCrit 2) (toRCrit 2 0 a) ↔ EnRel n (R1Quot 2) a := by
  have hiter_iff : ∀ K : ℕ, EnRel n (R1Quot 2) (asExtIter 2 K a) ↔ EnRel n (R1Quot 2) a := by
    intro K; induction K with
    | zero => rfl
    | succ K ih =>
      have haK : IsInvPElem 2 (R1Quot 2) (asExtIter 2 K a) := by
        clear ih; induction K with
        | zero => exact ha
        | succ j ihj => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ihj
      rw [asExtIter_succ, En_asExtEmbed_iff n hn haK, ih]
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨K, u, rfl⟩ := exists_toRCrit 2 U
    have hlift : toRCrit 2 0 a = toRCrit 2 K (asExtIter 2 K a) := by
      change mkRCrit 2 0 a = mkRCrit 2 K (asExtIter 2 K a)
      rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
    rw [hlift, ← map_pow, ← map_one (toRCrit 2 K), ← map_add, ← map_mul] at hU
    exact (hiter_iff K).mp ⟨u, toRCrit_injective 2 K hU⟩
  · rintro ⟨U, hU⟩
    refine ⟨toRCrit 2 0 U, ?_⟩
    rw [← map_pow, hU, map_mul, map_add, map_one]

end GaloisInvolutionAndEn

/-! ## Section 3: Unconditional Zero `W_2` (`C_4`) Splitting in `RCrit 2` -/

section ZeroW2Splitting

/-- At stage `K = 1`, `b = toRCrit 2 0 (t^{1/4})` DOES split its first Artin–Schreier equation
`z_0^2 + b * z_0 = 1` in `RCrit 2`, via the explicit stage-1 witness `z_0 = toRCrit 2 1 ((1 + t^{1/8})^{-1})`! -/
theorem RCrit_t14_splits_first_layer :
    let b : RCrit 2 := toRCrit 2 0 (monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 2 2))
    ∃ z₀ : RCrit 2, z₀ ^ 2 + b * z₀ = 1 := by
  dsimp only
  set t14 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 2 2)
  set t18 := monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w10 2 3)
  have hlift : toRCrit 2 0 t14 = toRCrit 2 1 (asExtEmbed 2 t14) := by
    change mkRCrit 2 0 t14 = mkRCrit 2 1 (asExtEmbed 2 t14)
    rw [mkRCrit_eq_iff]; exact ⟨1, Nat.zero_le 1, le_rfl, by simp [asExtIter_zero, asExtIter_one]⟩
  have hphi_t14 : asExtEmbed 2 t14 = t14 * invOneAddMonom 2 3 := by
    have hP : asExtEmbed 2 t14 * (1 + t18) = t14 := by
      have h := asExtIter_invPow_mul_pascalPN_two 2 1
      rw [asExtIter_one, pascalPN_two_one 2] at h; exact h
    have hmul := congrArg (· * invOneAddMonom 2 3) hP
    dsimp only [t18] at hmul
    rwa [mul_assoc, mul_comm (1 + monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w10 2 3)),
      invOneAddMonom_mul_two 3, mul_one] at hmul
  refine ⟨toRCrit 2 1 (invOneAddMonom 2 3), ?_⟩
  rw [hlift, hphi_t14, ← map_pow, ← map_mul, ← map_add, ← map_one (toRCrit 2 1)]
  congr 1
  have ht18_sq : t18 ^ 2 = t14 := by
    dsimp only [t18, t14]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
    norm_num; exact truncEq_refl _
  have hsq : (1 + t18) ^ 2 = 1 + t14 := by rw [r1_char2_sq_add, one_pow, ht18_sq]
  have hinv_sq : invOneAddMonom 2 3 ^ 2 * (1 + t14) = 1 := by
    rw [← hsq, ← mul_pow, invOneAddMonom_mul_two 3, one_pow]
  calc invOneAddMonom 2 3 ^ 2 + t14 * invOneAddMonom 2 3 * invOneAddMonom 2 3
      = invOneAddMonom 2 3 ^ 2 * (1 + t14) := by ring
    _ = 1 := hinv_sq

/-- **HEADLINE THEOREM 3 (Unconditional Zero `W_2` / `C_4` Splitting in `RCrit 2`):**
Let `b := toRCrit 2 0 (t^{1/4}) ∈ RCrit 2`. Although `z₀^2 + b * z₀ = 1` splits in `RCrit 2`
(`RCrit_t14_splits_first_layer`), for **EVERY** solution `z₀ ∈ RCrit 2` of `z₀^2 + b * z₀ = 1`,
there is **NO** `z₁ ∈ RCrit 2` solving the exact ring-level `W_2` (`C_4`) carry equation
`z₁^2 + b^2 * z₁ = z₀ * b`! -/
theorem RCrit_W2_carry_never_splits :
    let b : RCrit 2 := toRCrit 2 0 (monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 2 2))
    ∀ z₀ : RCrit 2, z₀ ^ 2 + b * z₀ = 1 → ¬ ∃ z₁ : RCrit 2, z₁ ^ 2 + b ^ 2 * z₁ = z₀ * b := by
  dsimp only
  set t14 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 2 2)
  set t18 := monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w10 2 3)
  set t12 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  set b : RCrit 2 := toRCrit 2 0 t14
  -- Step 1: Canonical solution `z₀Star = toRCrit 2 1 (invOneAddMonom 2 3)`!
  have hlift : b = toRCrit 2 1 (asExtEmbed 2 t14) := by
    dsimp only [b]; change mkRCrit 2 0 t14 = mkRCrit 2 1 (asExtEmbed 2 t14)
    rw [mkRCrit_eq_iff]; exact ⟨1, Nat.zero_le 1, le_rfl, by simp [asExtIter_zero, asExtIter_one]⟩
  have hphi_t14 : asExtEmbed 2 t14 = t14 * invOneAddMonom 2 3 := by
    have hP : asExtEmbed 2 t14 * (1 + t18) = t14 := by
      have h := asExtIter_invPow_mul_pascalPN_two 2 1
      rw [asExtIter_one, pascalPN_two_one 2] at h; exact h
    have hmul := congrArg (· * invOneAddMonom 2 3) hP
    dsimp only [t18] at hmul
    rwa [mul_assoc, mul_comm (1 + monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w10 2 3)),
      invOneAddMonom_mul_two 3, mul_one] at hmul
  have ht18_sq : t18 ^ 2 = t14 := by
    dsimp only [t18, t14]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
    norm_num; exact truncEq_refl _
  have ht14_sq : t14 ^ 2 = t12 := by
    dsimp only [t14, t12]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
    norm_num; exact truncEq_refl _
  have hinv3_sq : invOneAddMonom 2 3 ^ 2 = invOneAddMonom 2 2 := by
    have h1 := congrArg (· ^ 2) (invOneAddMonom_mul_two 3)
    rw [mul_pow, one_pow, r1_char2_sq_add, one_pow, ht18_sq] at h1
    calc invOneAddMonom 2 3 ^ 2 = invOneAddMonom 2 3 ^ 2 * ((1 + t14) * invOneAddMonom 2 2) := by
            rw [mul_comm (1 + t14), invOneAddMonom_mul_two 2, mul_one]
      _ = (invOneAddMonom 2 3 ^ 2 * (1 + t14)) * invOneAddMonom 2 2 := by ring
      _ = invOneAddMonom 2 2 := by rw [h1, one_mul]
  let z₀Star : RCrit 2 := toRCrit 2 1 (invOneAddMonom 2 3)
  have hz₀Star_eq : z₀Star ^ 2 + b * z₀Star = 1 := by
    dsimp only [z₀Star]; rw [hlift, hphi_t14, ← map_pow, ← map_mul, ← map_add, ← map_one (toRCrit 2 1)]
    congr 1
    calc invOneAddMonom 2 3 ^ 2 + t14 * invOneAddMonom 2 3 * invOneAddMonom 2 3
        = invOneAddMonom 2 3 ^ 2 * (1 + t14) := by ring
      _ = invOneAddMonom 2 2 * (1 + t14) := by rw [hinv3_sq]
      _ = 1 := invOneAddMonom_mul_two 2
  -- Step 2: For ANY `z₀` with `z₀^2 + b * z₀ = 1`, show `z₀ * b - z₀Star * b ∈ {0, b^2}`!
  intro z₀ hz₀
  set d := z₀ + z₀Star
  have hd_eq : d ^ 2 = b * d := by
    dsimp only [d]; rw [rcrit_add_pow_prime 2]
    have h0a := rcrit_char2_add_self (1 : RCrit 2)
    have h0b := rcrit_char2_add_self (b * (z₀ + z₀Star))
    linear_combination hz₀ + hz₀Star_eq + h0a - h0b
  -- Lift `d` to stage `K ≥ 0` in `R1Quot 2` and show `d * b = 0 ∨ d * b = b^2`!
  have hdb_cases : d * b = 0 ∨ d * b = b ^ 2 := by
    obtain ⟨K, u, hu⟩ := exists_toRCrit 2 d
    have hbK : b = toRCrit 2 K (asExtIter 2 K t14) := by
      dsimp only [b]; change mkRCrit 2 0 t14 = mkRCrit 2 K _
      rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
    rw [← hu, hbK] at hd_eq ⊢
    have hu_eq : u ^ 2 = asExtIter 2 K t14 * u :=
      toRCrit_injective 2 K (by simpa only [map_pow, map_mul] using hd_eq)
    set bK := asExtIter 2 K t14
    -- `bK` has exact leading valuation `1/4` (with coeff `1`)!
    have hbK_lead : HasLeadingVal 2 (1 / 4) (by norm_num) bK := by
      have h0 : HasLeadingVal 2 (1 / 4) (by norm_num) t14 :=
        ⟨by unfold t14 monomR1; rw [r1Coeff_mkR1, tQ]; norm_num,
         fun r hr => by unfold t14 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right]; norm_num; linarith⟩
      have hiter : ∀ k, HasLeadingVal 2 (1 / 4) (by norm_num) (asExtIter 2 k t14) := by
        intro k; induction k with
        | zero => exact h0
        | succ k ih => rw [asExtIter_succ]; exact (asExtEmbed_preserves_leadingVal 2 _).mpr ih
      exact hiter K
    have hbK_ge : R1ValGe 2 (1 / 4) bK := fun r _ hr => hbK_lead.2 r hr
    -- Check `u * bK = 0` vs `(u + bK) * bK = 0`!
    -- For ANY `x` solving `x^2 = bK * x`: if `x ≠ 0` has leading val `q < 3/4`,
    -- then `q < 1/2` forces `2*q = 1/4 + q → q = 1/4`!
    have hval_dich : ∀ x : R1Quot 2, x ^ 2 = bK * x →
        R1ValGe 2 (3 / 4) x ∨ HasLeadingVal 2 (1 / 4) (by norm_num) x := by
      intro x hx
      by_cases hge : R1ValGe 2 (3 / 4) x
      · exact Or.inl hge
      · right
        have hx_ne : x ≠ 0 := fun h0 => hge (h0 ▸ r1ValGe_zero 2 _)
        obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero 2 hx_ne
        have hq_lt34 : q < 3 / 4 := by
          by_contra h; push Not at h; exact hge fun r _ hr => hlead.2 r (by linarith)
        have hx_ge : R1ValGe 2 q x := fun r _ hr => hlead.2 r hr
        have hq_eq : q = 1 / 4 := by
          by_cases h2q : 2 * q < 1
          · have hsq_ne : r1Coeff 2 (2 * q) h2q (x ^ 2) ≠ 0 := by
              rw [r1Coeff_sq_char2, r1Coeff_congr 2 _ hq1 (by ring) x]
              exact hlead.1
            have hmul_ge : R1ValGe 2 (1 / 4 + q) (bK * x) := r1ValGe_mul 2 hbK_ge hx_ge
            rcases lt_trichotomy (2 * q) (1 / 4 + q) with hlt | heq | hgt
            · exfalso; rw [hx] at hsq_ne; exact hsq_ne (hmul_ge _ h2q hlt)
            · linarith
            · exfalso
              have hsq_ge : R1ValGe 2 (2 * q) (x ^ 2) := (r1ValGe_char2_sq_iff x q (by linarith)).mpr hx_ge
              have h0 := hsq_ge (1 / 4 + q) (by linarith) hgt
              rw [hx] at h0
              obtain ⟨fb, hfb⟩ := Quotient.exists_rep bK
              obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
              have hfb_in : InR1 2 fb.1 := fb.2; have hfx_in : InR1 2 fx.1 := fx.2
              have hb_mk : bK = mkR1 2 fb.1 hfb_in := hfb.symm
              have hx_mk : x = mkR1 2 fx.1 hfx_in := hfx.symm
              rw [hb_mk, hx_mk, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at h0
              have hb_14 : fb.1.coeff (1 / 4) ≠ 0 := by have := hbK_lead.1; rwa [hb_mk, r1Coeff_mkR1] at this
              have hx_q : fx.1.coeff q ≠ 0 := by have := hlead.1; rwa [hx_mk, r1Coeff_mkR1] at this
              have hmem : ((1 : ℚ) / 4, q) ∈ Finset.antidiagonal fb.1.isPWO_support fx.1.isPWO_support (1 / 4 + q) := by
                rw [Finset.mem_antidiagonal]
                exact ⟨(HahnSeries.mem_support _ _).mpr hb_14, (HahnSeries.mem_support _ _).mpr hx_q, rfl⟩
              rw [Finset.sum_eq_single ((1 : ℚ) / 4, q)] at h0
              · exact mul_ne_zero hb_14 hx_q h0
              · intro t ht hne_t; rw [Finset.mem_antidiagonal] at ht
                have ht1 : (1 : ℚ) / 4 ≤ t.1 := by
                  by_contra hlt; push Not at hlt
                  have h := hbK_ge t.1 (by linarith [(hfx_in.1 t.2 ht.2.1).1, ht.2.2]) hlt
                  rw [hb_mk, r1Coeff_mkR1] at h; exact ((HahnSeries.mem_support _ _).mp ht.1) h
                have ht2 : q ≤ t.2 := by
                  by_contra hlt; push Not at hlt
                  have h := hlead.2 t.2 hlt; rw [hx_mk, r1Coeff_mkR1] at h
                  exact ((HahnSeries.mem_support _ _).mp ht.2.1) h
                exfalso; apply hne_t; ext <;> linarith [ht.2.2]
              · intro hnot; exact absurd hmem hnot
          · push Not at h2q
            have hx20 : x ^ 2 = 0 :=
              r1_eq_zero_of_valGe_ge_one 2 (a := (2 : ℕ) * q) (by push_cast; linarith) (r1ValGe_pow_w10 2 hx_ge 2)
            rw [hx20] at hx
            obtain ⟨fb, hfb⟩ := Quotient.exists_rep bK
            obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
            have hfb_in : InR1 2 fb.1 := fb.2; have hfx_in : InR1 2 fx.1 := fx.2
            have hb_mk : bK = mkR1 2 fb.1 hfb_in := hfb.symm
            have hx_mk : x = mkR1 2 fx.1 hfx_in := hfx.symm
            have h0 := congrArg (r1Coeff 2 (1 / 4 + q) (by linarith)) hx.symm
            rw [r1Coeff_zero, hb_mk, hx_mk, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at h0
            have hb_14 : fb.1.coeff (1 / 4) ≠ 0 := by have := hbK_lead.1; rwa [hb_mk, r1Coeff_mkR1] at this
            have hx_q : fx.1.coeff q ≠ 0 := by have := hlead.1; rwa [hx_mk, r1Coeff_mkR1] at this
            have hmem : ((1 : ℚ) / 4, q) ∈ Finset.antidiagonal fb.1.isPWO_support fx.1.isPWO_support (1 / 4 + q) := by
              rw [Finset.mem_antidiagonal]
              exact ⟨(HahnSeries.mem_support _ _).mpr hb_14, (HahnSeries.mem_support _ _).mpr hx_q, rfl⟩
            rw [Finset.sum_eq_single ((1 : ℚ) / 4, q)] at h0
            · exact (mul_ne_zero hb_14 hx_q h0).elim
            · intro t ht hne_t; rw [Finset.mem_antidiagonal] at ht
              have ht1 : (1 : ℚ) / 4 ≤ t.1 := by
                by_contra hlt; push Not at hlt
                have h := hbK_ge t.1 (by linarith [(hfx_in.1 t.2 ht.2.1).1, ht.2.2]) hlt
                rw [hb_mk, r1Coeff_mkR1] at h; exact ((HahnSeries.mem_support _ _).mp ht.1) h
              have ht2 : q ≤ t.2 := by
                by_contra hlt; push Not at hlt
                have h := hlead.2 t.2 hlt; rw [hx_mk, r1Coeff_mkR1] at h
                exact ((HahnSeries.mem_support _ _).mp ht.2.1) h
              exfalso; apply hne_t; ext <;> linarith [ht.2.2]
            · intro hnot; exact absurd hmem hnot
        subst hq_eq; exact hlead
    rcases hval_dich u hu_eq with hu_ge34 | hu_lead14
    · left
      rw [← map_mul, r1_eq_zero_of_valGe_ge_one 2 (a := 3 / 4 + 1 / 4) (by norm_num)
        (r1ValGe_mul 2 hu_ge34 hbK_ge), map_zero]
    · right
      -- `u + bK` ALSO solves `(u + bK)^2 = bK * (u + bK)` AND has coeff `0` at `1/4` (since in `ZMod 2`, `1 + 1 = 0`!)!
      have hub_eq : (u + bK) ^ 2 = bK * (u + bK) := by
        rw [r1_char2_sq_add, hu_eq, mul_add, sq]
      have hub_ge34 : R1ValGe 2 (3 / 4) (u + bK) := by
        rcases hval_dich (u + bK) hub_eq with h34 | h14
        · exact h34
        · exfalso
          have hcard : ∀ c : ZMod 2, c ≠ 0 → c = 1 := fun _ hc => zmod2_eq_one_of_ne_zero hc
          have hc1 : r1Coeff 2 (1 / 4) (by norm_num) u = 1 := hcard _ hu_lead14.1
          have hc2 : r1Coeff 2 (1 / 4) (by norm_num) bK = 1 := hcard _ hbK_lead.1
          have hc3 := h14.1
          rw [r1Coeff_add_w10, hc1, hc2] at hc3
          exact hc3 rfl
      have hmul0 : (u + bK) * bK = 0 :=
        r1_eq_zero_of_valGe_ge_one 2 (a := 3 / 4 + 1 / 4) (by norm_num) (r1ValGe_mul 2 hub_ge34 hbK_ge)
      have h_eq : u * bK = bK ^ 2 := by
        have h0 := r1_char2_add_self (bK ^ 2)
        linear_combination hmul0 - h0
      rw [← map_mul, ← map_pow, h_eq]
  -- Step 3: Reduce `∃ z₁, z₁^2 + b^2 * z₁ = z₀ * b` to `∃ z₁, z₁^2 + b^2 * z₁ = z₀Star * b`!
  rintro ⟨z₁, hz₁⟩
  have hstar_sol : ∃ w₁ : RCrit 2, w₁ ^ 2 - b ^ 2 * w₁ = z₀Star * b := by
    have hz0_eq : z₀ * b = z₀Star * b + d * b := by
      dsimp only [d]; have h0 := rcrit_char2_add_self (z₀Star * b); linear_combination -h0
    rcases hdb_cases with hdb0 | hdbb2
    · refine ⟨z₁, ?_⟩; rw [rcrit_char2_sub, hz₁, hz0_eq, hdb0, add_zero]
    · -- Note `(z₀Star * b)^2 + b^2 * (z₀Star * b) = b^2 * (z₀Star^2 + b * z₀Star) = b^2`!
      refine ⟨z₁ + z₀Star * b, ?_⟩
      rw [rcrit_char2_sub, rcrit_add_pow_prime 2, mul_add]
      have hb2_eq : (z₀Star * b) ^ 2 + b ^ 2 * (z₀Star * b) = b ^ 2 := by
        calc (z₀Star * b) ^ 2 + b ^ 2 * (z₀Star * b) = b ^ 2 * (z₀Star ^ 2 + b * z₀Star) := by ring
          _ = b ^ 2 * 1 := by rw [hz₀Star_eq]
          _ = b ^ 2 := mul_one _
      have h0 := rcrit_char2_add_self (b ^ 2)
      linear_combination hz₁ + hz0_eq + hdbb2 + hb2_eq + h0
  -- Step 4: At stage 1, `b^2 = toRCrit 2 1 (t12 * invOneAddMonom 2 2)` and `z₀Star * b = toRCrit 2 1 (t14 * invOneAddMonom 2 2)`!
  -- Apply `rcrit_AS_kernel_at_stage_unit`!
  have hb2_st1 : b ^ 2 = toRCrit 2 1 (t12 * invOneAddMonom 2 2) := by
    rw [hlift, hphi_t14, ← map_pow, mul_pow, ht14_sq, hinv3_sq]
  have hzb_st1 : z₀Star * b = toRCrit 2 1 (t14 * invOneAddMonom 2 2) := by
    dsimp only [z₀Star]; rw [hlift, hphi_t14, ← map_mul]
    congr 1; calc invOneAddMonom 2 3 * (t14 * invOneAddMonom 2 3) = t14 * invOneAddMonom 2 3 ^ 2 := by ring
      _ = t14 * invOneAddMonom 2 2 := by rw [hinv3_sq]
  let u2 : (R1Quot 2)ˣ := (isUnit_iff_exists_inv.mpr ⟨1 + t14, invOneAddMonom_mul_two 2⟩).unit
  have hu2_val : (u2 : R1Quot 2) = invOneAddMonom 2 2 := rfl
  have hu2_inv : ((u2⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = 1 + t14 := by
    apply Units.inv_eq_of_mul_eq_one_right
    exact invOneAddMonom_mul_two 2
  have hker := (rcrit_AS_kernel_at_stage_unit 2 1 u2 (t14 * invOneAddMonom 2 2)).mp (by
    unfold InHRCrit; simp only [Nat.cast_ofNat]; rw [pow_one, hu2_val, ← hb2_st1, ← hzb_st1]; exact hstar_sol)
  obtain ⟨lam, hlam⟩ := hker
  -- Compute `(u2⁻¹)^2 * (t14 * u2) = (1 + t14)^2 * (t14 * invOneAddMonom 2 2) = (1 + t14) * t14 = t14 + t12`!
  have hsimp : ((u2⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) ^ 2 * (t14 * invOneAddMonom 2 2) = t14 + t12 := by
    rw [hu2_inv, sq]
    calc (1 + t14) * (1 + t14) * (t14 * invOneAddMonom 2 2)
        = (1 + t14) * t14 * (invOneAddMonom 2 2 * (1 + t14)) := by ring
      _ = (1 + t14) * t14 * 1 := by rw [invOneAddMonom_mul_two 2]
      _ = t14 + t14 ^ 2 := by ring
      _ = t14 + t12 := by rw [ht14_sq]
  rw [hsimp] at hlam
  -- Step 5: Apply `asOp_telescoping_ray_sum` along ray `δ₀ = 3 / 4 ∈ (1/2, 1]` to `t14 + t12 - mkScalar 2 lam ∈ InH 2`!
  obtain ⟨w, hw⟩ := hlam
  obtain ⟨fw, hfw⟩ := Quotient.exists_rep w
  have hfw_in : InR1 2 fw.1 := fw.2
  have hw_mk : w = mkR1 2 fw.1 hfw_in := hfw.symm
  let cH : HSeries 2 := tQ 2 (1 / 4) + tQ 2 (1 / 2) + HahnSeries.single 0 lam
  have hcH_in : InR1 2 cH := inR1_add (inR1_add (inR1_single (by norm_num) ⟨1, 2, by norm_num⟩ 1)
    (inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1)) (inR1_single le_rfl (isZInvP_zero 2) lam)
  have htrunc : TruncEq (asOp 2 (tQ 2 (1 - 1 / ((2 : ℕ) : ℚ))) fw.1) cH := by
    have hβ_in : InR1 2 (tQ 2 (1 - 1 / ((2 : ℕ) : ℚ))) := inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1
    have hβ_mk : betaR1 2 = mkR1 2 (tQ 2 (1 - 1 / ((2 : ℕ) : ℚ))) hβ_in := rfl
    have hc_mk : t14 + t12 - mkScalar 2 lam = mkR1 2 cH hcH_in := by
      rw [r1_char2_sub]
      dsimp only [t14, t12, cH]; unfold monomR1 mkScalar
      rw [← mkR1_add, ← mkR1_add, mkR1_eq_iff]; norm_num; exact truncEq_refl _
    have hneg_eq : mkR1 2 (fw.1 ^ 2 - tQ 2 (1 - 1 / ((2 : ℕ) : ℚ)) * fw.1)
        (inR1_sub (inR1_pow hfw_in 2) (inR1_mul hβ_in hfw_in)) = w ^ 2 - betaR1 2 * w := by
      rw [hw_mk, hβ_mk, ← mkR1_pow, ← mkR1_mul]
      rw [r1_char2_sub, ← mkR1_add, mkR1_eq_iff]
      intro q _
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_add]
      have h2z : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
        rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero b)).symm]
      exact h2z _ _
    rw [← hneg_eq, hc_mk, mkR1_eq_iff] at hw
    exact hw
  obtain ⟨M₀, hM₀⟩ := asOp_telescoping_ray_sum 2 hfw_in htrunc (δ0 := (3 : ℚ) / 4) (by norm_num)
  have hsum0 := hM₀ (M₀ + 1) (Nat.le_succ M₀)
  -- Compute `cH.coeff (1 - (3/4) / 2^k)`: `1` at `k = 0` (`1 - 3/4 = 1/4`), and `0` for all `k ≥ 1`!
  have hcoeff_k : ∀ k : ℕ, cH.coeff (1 - ((3 : ℚ) / 4) / ((2 : ℕ) : ℚ) ^ k) = if k = 0 then 1 else 0 := by
    intro k
    simp only [Nat.cast_ofNat]
    dsimp only [cH]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, tQ, tQ, HahnSeries.coeff_single,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    have hne_half : (1 : ℚ) - (3 / 4) / (2 : ℚ) ^ k ≠ 1 / 2 := by
      intro hEq
      have h1 : (3 : ℚ) / 4 / (2 : ℚ) ^ k = 1 / 2 := by linarith
      have h2 : (3 : ℚ) = 2 * (2 : ℚ) ^ k := by field_simp at h1; linarith
      have h3 : 3 = 2 * 2 ^ k := by exact_mod_cast h2
      omega
    have hne_zero : (1 : ℚ) - (3 / 4) / (2 : ℚ) ^ k ≠ 0 := by
      have h1le : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
      have hle : (3 : ℚ) / 4 / (2 : ℚ) ^ k ≤ 3 / 4 := div_le_self (by norm_num) h1le
      linarith
    rw [ite_eq_right hne_half, ite_eq_right hne_zero, add_zero, add_zero]
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · rw [ite_eq_right hk0, ite_eq_right]
      intro hEq
      have h1 : (3 : ℚ) / 4 / (2 : ℚ) ^ k = 3 / 4 := by linarith
      have h2 : (2 : ℚ) ^ k = 1 := by field_simp at h1; linarith
      have h3 : 2 ^ k = 1 := by exact_mod_cast h2
      have h2le : 2 ≤ 2 ^ k := le_trans (by omega) (Nat.le_self_pow hk0 2)
      omega
  rw [Finset.sum_congr rfl fun k _ => hcoeff_k k] at hsum0
  rw [Finset.sum_eq_single 0] at hsum0
  · simp at hsum0
  · intro k _ hk0; rw [ite_eq_right hk0]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M₀)) hnot

end ZeroW2Splitting

/-! ## Section 4: Odd-Prime `p ≥ 3` (`2/p < 1`) Valuation-Gap Asymmetry & Same-`β` `Σ_1`-Split (Lead 1) -/

section OddPrimeBallAsymmetry

/-- **THEOREM 4A (All-Prime `2/p`-Ball Invariance of `α ↦ α^{p-1}`):**
For EVERY prime `p`, EVERY commutative ring `R`, EVERY `α ∈ IsInvPElem p R`, and EVERY `y : R`:
`(α + α^2 * y)^(p - 1) = α^(p - 1)` identically!
At `p = 2` this ball is a single point (`α^2 = 0`); at every odd prime `p ≥ 3` (`2/p < 1`),
this ball is a nontrivial `t^{2/p}`-neighborhood in `R1Quot p`! -/
theorem isInvPElem_pow_sub_one_ball_invariance (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    {α : R} (hα : IsInvPElem p R α) (y : R) :
    (α + α ^ 2 * y) ^ (p - 1) = α ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  rw [add_pow]
  have hrange : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  rw [hrange, Finset.sum_eq_single (p - 1)]
  · simp [Nat.choose_self]
  · intro k hk hkne
    have hk_lt : k < p := Finset.mem_range.mp hk
    have hge_p : p ≤ k + 2 * (p - 1 - k) := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge_p
    have hpow_zero : α ^ k * (α ^ 2 * y) ^ (p - 1 - k) = 0 := by
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, hd, pow_add, hα.2.1, zero_mul, zero_mul]
    rw [hpow_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **THEOREM 4B (All-Prime Universal `2/p`-Ball Invariance of `∃ w, w^p = α * (1 + w)`):**
For EVERY prime `p`, EVERY characteristic-`p` commutative ring `R`, EVERY `α ∈ IsInvPElem p R`,
and EVERY `y : R`, shifting `α` within its `2/p`-ball `α ↦ α + α^2 * y` preserves and reflects
the nonlinear Artin–Schreier equation `∃ w : R, w^p = α * (1 + w)` identically! -/
theorem isInvPElem_E1_ball_invariant (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    {α : R} (hα : IsInvPElem p R α) (y : R) :
    (∃ w : R, w ^ p = α * (1 + w)) ↔ (∃ w : R, w ^ p = (α + α ^ 2 * y) * (1 + w)) := by
  have hdir : ∀ {a : R}, IsInvPElem p R a → ∀ z : R,
      (∃ w : R, w ^ p = a * (1 + w)) → (∃ w : R, w ^ p = (a + a ^ 2 * z) * (1 + w)) := by
    intro a ha z ⟨w₀, hw₀⟩
    have hp : p.Prime := Fact.out
    have hazp : (a * z) ^ p = 0 := by rw [mul_pow, ha.2.1, zero_mul]
    let v : R := ∑ k ∈ Finset.range p, (-a * z) ^ k
    have hv_mul : (1 + a * z) * v = 1 := by
      have hgeom := geom_sum_mul (-a * z) p
      have hnegp : (-a * z) ^ p = 0 := by
        rw [show (-a * z : R) = (-1) * (a * z) by ring, mul_pow, hazp, mul_zero]
      have hdiff : (-a * z) - 1 = -(1 + a * z) := by ring
      rw [hnegp, zero_sub, hdiff] at hgeom
      have hmul : (-(1 + a * z)) * v = -1 := by
        dsimp only [v]; rw [mul_comm]; exact hgeom
      linear_combination -hmul
    let d : R := -a * z * v * (1 + w₀)
    have hdp : d ^ p = 0 := by
      dsimp only [d]
      rw [show (-a * z * v * (1 + w₀) : R) = a * (-z * v * (1 + w₀)) by ring,
        mul_pow, ha.2.1, zero_mul]
    have hstep : (a + a ^ 2 * z) * d = -(a ^ 2 * z * (1 + w₀)) := by
      dsimp only [d]
      calc (a + a ^ 2 * z) * (-a * z * v * (1 + w₀))
          = -a ^ 2 * z * ((1 + a * z) * v) * (1 + w₀) := by ring
        _ = -a ^ 2 * z * 1 * (1 + w₀) := by rw [hv_mul]
        _ = -(a ^ 2 * z * (1 + w₀)) := by ring
    refine ⟨w₀ + d, ?_⟩
    rw [add_pow_char, hw₀, hdp, add_zero]
    linear_combination -hstep
  constructor
  · exact hdir hα y
  · intro h2
    have hα_unit : ∃ v : R, (1 + α * y) * v = 1 := by
      let v : R := ∑ k ∈ Finset.range p, (-α * y) ^ k
      refine ⟨v, ?_⟩
      have hgeom := geom_sum_mul (-α * y) p
      have hnegp : (-α * y) ^ p = 0 := by
        rw [show (-α * y : R) = (-1) * (α * y) by ring, mul_pow, mul_pow, hα.2.1, zero_mul, mul_zero]
      have hdiff : (-α * y) - 1 = -(1 + α * y) := by ring
      rw [hnegp, zero_sub, hdiff] at hgeom
      have hmul : (-(1 + α * y)) * v = -1 := by dsimp only [v]; rw [mul_comm]; exact hgeom
      linear_combination -hmul
    obtain ⟨v, hv⟩ := hα_unit
    have hα'_eq : α + α ^ 2 * y = α * (1 + α * y) := by ring
    have hα'_inv : IsInvPElem p R (α + α ^ 2 * y) := by
      rw [hα'_eq]
      refine ⟨fun h0 => hα.1 (by
        have h1 := congrArg (· * v) h0
        rwa [zero_mul, mul_assoc, hv, mul_one] at h1),
        by rw [mul_pow, hα.2.1, zero_mul],
        fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := hα.2.2 x hx
      refine ⟨v * r, ?_⟩
      calc x = α * 1 * r := by rw [mul_one, hr]
        _ = α * ((1 + α * y) * v) * r := by rw [hv]
        _ = α * (1 + α * y) * (v * r) := by ring
    have hback : (α + α ^ 2 * y) + (α + α ^ 2 * y) ^ 2 * (-v ^ 2 * y) = α := by
      have h1 : (α + α ^ 2 * y) ^ 2 * (-v ^ 2 * y) = -α ^ 2 * y * ((1 + α * y) * v) ^ 2 := by ring
      rw [h1, hv, one_pow, mul_one]; ring
    have h := hdir hα'_inv (-v ^ 2 * y) h2
    rwa [hback] at h

private theorem r1_isInvPElem_mul_unit (p : ℕ) [Fact p.Prime] {a u : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) (hu : IsUnit u) :
    IsInvPElem p (R1Quot p) (a * u) := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨fun h0 => ha.1 (by
    have h1 := congrArg (· * v) h0
    rwa [zero_mul, mul_assoc, hv, mul_one] at h1),
    by rw [mul_pow, ha.2.1, zero_mul],
    fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := ha.2.2 x hx
  refine ⟨v * r, ?_⟩
  calc x = a * 1 * r := by rw [mul_one, hr]
    _ = a * (u * v) * r := by rw [hv]
    _ = a * u * (v * r) := by ring

private theorem isZInvP_invP_w10 (p : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ)) := ⟨1, 1, by simp⟩

private theorem isZInvP_invP2_w10 (p : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) ^ 2) := ⟨1, 2, by simp⟩

private theorem isZInvP_inv9_w10 :
    IsZInvP 3 ((1 : ℚ) / 9) := ⟨1, 2, by norm_num⟩

private theorem zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

private theorem monomR1_invP_isInvPElem (p : ℕ) [Fact p.Prime] :
    IsInvPElem p (R1Quot p)
      (monomR1 p ((1 : ℚ) / (p : ℚ)) (by positivity) (isZInvP_invP_w10 p)) := by
  have hp : p.Prime := Fact.out
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hlt1 : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one (by positivity)).mpr hp_gt1
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hc := congrArg (r1Coeff p (1 / (p : ℚ)) hlt1) h0
    rw [r1Coeff_zero] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  · rw [monomR1_pow_w10]
    apply r1_eq_zero_of_valGe_ge_one p (a := (p : ℚ) * (1 / (p : ℚ)))
      (by rw [mul_div_cancel₀ _ (by positivity)])
    exact r1ValGe_of_monom p _ _ _
  · intro y hy
    have hy_ge : R1ValGe p (1 / (p : ℚ)) y := by
      intro q hq1 hqlt
      have hpq_lt1 : (p : ℚ) * q < 1 := by
        have hm := mul_lt_mul_of_pos_left hqlt (by positivity : (0 : ℚ) < (p : ℚ))
        rwa [mul_div_cancel₀ _ (by positivity)] at hm
      obtain ⟨fy, hfy⟩ := Quotient.exists_rep y
      have hfy_in : InR1 p fy.1 := fy.2
      have hy_mk : y = mkR1 p fy.1 hfy_in := hfy.symm
      have hc := congrArg (r1Coeff p ((p : ℚ) * q) hpq_lt1) hy
      rw [r1Coeff_zero, hy_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime p fy.1 ((p : ℚ) * q),
        mul_div_cancel_left₀ _ (by positivity)] at hc
      rw [hy_mk, r1Coeff_mkR1]; exact hc
    rw [R1_dvd_iff_valGe]
    refine ⟨fun h0 => ?_, fun a ha1 halead => ?_⟩
    · have hc := congrArg (r1Coeff p (1 / (p : ℚ)) hlt1) h0
      rw [r1Coeff_zero] at hc; unfold monomR1 at hc
      rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
      exact (one_ne_zero hc).elim
    · have hlead : HasLeadingVal p (1 / (p : ℚ)) hlt1
          (monomR1 p (1 / (p : ℚ)) (by positivity) (isZInvP_invP_w10 p)) :=
        ⟨by unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
         fun r hr => by unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
      rw [leadingVal_unique p halead hlead]; exact hy_ge

/-- **THEOREM 4C (Sharp `p = 2` vs `p ≥ 3` `2/p`-Ball Nontriviality Dichotomy):**
In `R1Quot p`, `IsInvPElem p` has nontrivial `2/p`-balls (`α^2 ≠ 0`) if and only if `p ≥ 3`! -/
theorem isInvPElem_sq_nontrivial_iff_odd_prime (p : ℕ) [Fact p.Prime] :
    (∃ α : R1Quot p, IsInvPElem p (R1Quot p) α ∧ α ^ 2 ≠ 0) ↔ 3 ≤ p := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨α, hα, hne⟩
    by_contra hlt
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2; exact hne hα.2.1
  · intro hp3
    refine ⟨monomR1 p (1 / (p : ℚ)) (by positivity) (isZInvP_invP_w10 p),
      monomR1_invP_isInvPElem p, ?_⟩
    intro h0
    have hlt1 : (2 : ℚ) / (p : ℚ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 2 < p)
    have hc := congrArg (r1Coeff p (2 / (p : ℚ)) hlt1) h0
    rw [r1Coeff_zero, monomR1_pow_w10] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single,
      ite_eq_left (by push_cast; ring)] at hc
    exact one_ne_zero hc

/-- **HEADLINE THEOREM 4D (Explicit Multi-Valuedness of `T_3` on `IsInvPElem 3` vs Unique `a^2`):**
At `p = 3`, in sharp contrast to `p = 2` (`isInv2Elem_critStep_bijection_R1_and_RCrit`), the critical
step relation `∃ s, s^3 = b ∧ a * (1 - s^2) = b` IS **MULTI-VALUED** on `IsInvPElem 3 (R1Quot 3)`
(at `b = t^{1/3}`, two distinct outputs `a₁ ≠ a₂` differ at valuation `7/9 < 1`), YET their squares
`a₁^2 = a₂^2` agree identically in `R1Quot 3`! -/
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem odd_prime_T3_multivalued_on_IsInvPElem :
    ∃ b a₁ a₂ s₁ s₂ : R1Quot 3,
      IsInvPElem 3 (R1Quot 3) b ∧
      IsInvPElem 3 (R1Quot 3) a₁ ∧
      IsInvPElem 3 (R1Quot 3) a₂ ∧
      s₁ ^ 3 = b ∧ a₁ * (1 - s₁ ^ 2) = b ∧
      s₂ ^ 3 = b ∧ a₂ * (1 - s₂ ^ 2) = b ∧
      a₁ ≠ a₂ ∧ a₁ ^ 2 = a₂ ^ 2 := by
  have _ : CharP (R1Quot 3) 3 := R1Quot_charP 3
  let b : R1Quot 3 := monomR1 3 (1 / ((3 : ℕ) : ℚ)) (by positivity) (isZInvP_invP_w10 3)
  let s₁ : R1Quot 3 := monomR1 3 (1 / (9 : ℚ)) (by positivity) isZInvP_inv9_w10
  let s₂ : R1Quot 3 := s₁ + b
  let a₁ : R1Quot 3 := b * (1 + s₁ ^ 2 + s₁ ^ 4)
  let a₂ : R1Quot 3 := b * (1 + s₂ ^ 2 + s₂ ^ 4)
  have hb_inv : IsInvPElem 3 (R1Quot 3) b := monomR1_invP_isInvPElem 3
  have hs₁_cube : s₁ ^ 3 = b := by
    dsimp only [s₁, b]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
    norm_num; exact truncEq_refl _
  have hs₂_cube : s₂ ^ 3 = b := by
    dsimp only [s₂]; rw [add_pow_char, hs₁_cube, hb_inv.2.1, add_zero]
  have hunit_of_cube : ∀ s : R1Quot 3, s ^ 3 = b → IsUnit (1 + s ^ 2 + s ^ 4) := by
    intro s hs
    refine isUnit_iff_exists_inv.mpr ⟨(1 - s ^ 2) * (1 + s ^ 6), ?_⟩
    have hs12 : s ^ 12 = 0 := by
      rw [show (12 : ℕ) = 3 * 4 by rfl, pow_mul, hs,
        show (4 : ℕ) = 3 + 1 by rfl, pow_add, hb_inv.2.1, zero_mul]
    calc (1 + s ^ 2 + s ^ 4) * ((1 - s ^ 2) * (1 + s ^ 6))
        = 1 - s ^ 12 := by ring
      _ = 1 := by rw [hs12, sub_zero]
  have hstep_of_cube : ∀ s : R1Quot 3, s ^ 3 = b → b * (1 + s ^ 2 + s ^ 4) * (1 - s ^ 2) = b := by
    intro s hs
    have hs6 : s ^ 6 = b ^ 2 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hs]
    calc b * (1 + s ^ 2 + s ^ 4) * (1 - s ^ 2)
        = b - b * s ^ 6 := by ring
      _ = b - b ^ 3 := by rw [hs6]; ring
      _ = b := by rw [hb_inv.2.1, sub_zero]
  have hb_ge : R1ValGe 3 (1 / 3) b := by
    dsimp only [b]; have := r1ValGe_of_monom 3 (1 / ((3 : ℕ) : ℚ)) (by positivity) (isZInvP_invP_w10 3)
    norm_num at this; exact this
  have hs₁_ge : R1ValGe 3 (1 / 9) s₁ := r1ValGe_of_monom 3 _ _ _
  have hs₂_ge : R1ValGe 3 (1 / 9) s₂ :=
    r1ValGe_add 3 hs₁_ge (r1ValGe_mono 3 (by norm_num) hb_ge)
  -- Exact difference `a₂ - a₁ = 2 * b^2 * s₁ = mkScalar 3 2 * monomR1 3 (7/9) ...`!
  have hdiff : a₂ - a₁ = mkScalar 3 2 * monomR1 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩ := by
    have h4zero : b * (s₂ ^ 4 - s₁ ^ 4) = 0 := by
      have hs21 : s₂ ^ 2 - s₁ ^ 2 = 2 * s₁ * b + b ^ 2 := by dsimp only [s₂]; ring
      have hge1 : R1ValGe 3 (4 / 9) (s₂ ^ 2 - s₁ ^ 2) := by
        rw [hs21]
        have h1 : R1ValGe 3 (4 / 9) (2 * s₁ * b) := by
          have := r1ValGe_mul 3 (r1ValGe_mul 3 (r1ValGe_zero_all 3 (2 : R1Quot 3)) hs₁_ge) hb_ge
          norm_num at this; exact this
        have h2 : R1ValGe 3 (4 / 9) (b ^ 2) :=
          r1ValGe_mono 3 (by norm_num) (r1ValGe_pow_w10 3 hb_ge 2)
        exact r1ValGe_add 3 h1 h2
      have hge2 : R1ValGe 3 (2 / 9) (s₂ ^ 2 + s₁ ^ 2) := by
        have h1 := r1ValGe_pow_w10 3 hs₂_ge 2
        have h2 := r1ValGe_pow_w10 3 hs₁_ge 2
        norm_num at h1 h2; exact r1ValGe_add 3 h1 h2
      have hfac : b * (s₂ ^ 4 - s₁ ^ 4) = b * ((s₂ ^ 2 - s₁ ^ 2) * (s₂ ^ 2 + s₁ ^ 2)) := by ring
      rw [hfac]
      apply r1_eq_zero_of_valGe_ge_one 3 (a := 1 / 3 + (4 / 9 + 2 / 9)) (by norm_num)
      exact r1ValGe_mul 3 hb_ge (r1ValGe_mul 3 hge1 hge2)
    have h2term : b * (s₂ ^ 2 - s₁ ^ 2) = 2 * b ^ 2 * s₁ := by
      have hs21 : s₂ ^ 2 - s₁ ^ 2 = 2 * s₁ * b + b ^ 2 := by dsimp only [s₂]; ring
      calc b * (s₂ ^ 2 - s₁ ^ 2) = 2 * b ^ 2 * s₁ + b ^ 3 := by rw [hs21]; ring
        _ = 2 * b ^ 2 * s₁ := by rw [hb_inv.2.1, add_zero]
    have hmain : a₂ - a₁ = 2 * b ^ 2 * s₁ := by
      dsimp only [a₁, a₂]
      calc b * (1 + s₂ ^ 2 + s₂ ^ 4) - b * (1 + s₁ ^ 2 + s₁ ^ 4)
          = b * (s₂ ^ 2 - s₁ ^ 2) + b * (s₂ ^ 4 - s₁ ^ 4) := by ring
        _ = 2 * b ^ 2 * s₁ := by rw [h2term, h4zero, add_zero]
    rw [hmain]
    have h2sc : (2 : R1Quot 3) = mkScalar 3 2 := by
      have : (2 : R1Quot 3) = 1 + 1 := by norm_num
      rw [this, ← mkScalar_one, ← mkScalar_add]; rfl
    have hb2s1 : b ^ 2 * s₁ = monomR1 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩ := by
      dsimp only [b, s₁]; rw [monomR1_pow_w10]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]
      intro q _; unfold tQ; rw [HahnSeries.single_mul_single, one_mul]; norm_num
    rw [mul_assoc, hb2s1, h2sc]
  have hne : a₁ ≠ a₂ := by
    intro heq
    have h0 : a₂ - a₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hdiff] at h0
    have hc := congrArg (r1Coeff 3 (7 / 9) (by norm_num)) h0
    rw [r1Coeff_zero, r1Coeff_mkScalar_mul_w10] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same, mul_one] at hc
    exact zmod3_two_ne_zero hc
  have hsq : a₁ ^ 2 = a₂ ^ 2 := by
    have ha₂_eq : a₂ = a₁ + mkScalar 3 2 * monomR1 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩ := by
      linear_combination hdiff
    have ha₁_ge : R1ValGe 3 (1 / 3) a₁ := by
      have := r1ValGe_mul 3 hb_ge (r1ValGe_zero_all 3 (1 + s₁ ^ 2 + s₁ ^ 4))
      rwa [add_zero] at this
    have hd_ge : R1ValGe 3 (7 / 9) (mkScalar 3 2 * monomR1 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩) := by
      have := r1ValGe_mul 3 (r1ValGe_zero_all 3 (mkScalar 3 2))
        (r1ValGe_of_monom 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩)
      rwa [zero_add] at this
    have hcross : a₁ * (mkScalar 3 2 * monomR1 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩) = 0 :=
      r1_eq_zero_of_valGe_ge_one 3 (a := 1 / 3 + 7 / 9) (by norm_num) (r1ValGe_mul 3 ha₁_ge hd_ge)
    have hdsq : (mkScalar 3 2 * monomR1 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩) ^ 2 = 0 :=
      r1_eq_zero_of_valGe_ge_one 3 (a := (2 : ℕ) * (7 / 9)) (by norm_num) (r1ValGe_pow_w10 3 hd_ge 2)
    rw [ha₂_eq]
    calc a₁ ^ 2 = a₁ ^ 2 + 2 * 0 + 0 := by ring
      _ = a₁ ^ 2 + 2 * (a₁ * (mkScalar 3 2 * monomR1 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩)) +
            (mkScalar 3 2 * monomR1 3 (7 / 9) (by norm_num) ⟨7, 2, by norm_num⟩) ^ 2 := by
            rw [hcross, hdsq]
      _ = _ := by ring
  exact ⟨b, a₁, a₂, s₁, s₂, hb_inv,
    r1_isInvPElem_mul_unit 3 hb_inv (hunit_of_cube s₁ hs₁_cube),
    r1_isInvPElem_mul_unit 3 hb_inv (hunit_of_cube s₂ hs₂_cube),
    hs₁_cube, hstep_of_cube s₁ hs₁_cube,
    hs₂_cube, hstep_of_cube s₂ hs₂_cube, hne, hsq⟩

/-- **HEADLINE THEOREM 4E (All-Odd-Prime Pure-Ring `Σ_1` Split Inside a Single `2/p`-Ball of Constant `α^{p-1} = β`):**
For EVERY odd prime `p ≥ 3`, there exist `a₁ ≠ a₂ ∈ IsInvPElem p (R1Quot p)` with IDENTICAL
`(p - 1)`-th power `a₁^(p - 1) = a₂^(p - 1)` (`= betaR1 p`, inside the SAME `2/p`-ball!)
separated by the pure-ring `Σ_1` predicate `∃ z, z^p - a^(p - 1) * z = a`:
- `a₁ = t^{1/p} - β * t^{1/p^2}` satisfies `∃ z, z^p - a₁^(p - 1) * z = a₁` (via `z = t^{1/p^2}`);
- `a₂ = a₁ + β` FAILS `∃ z, z^p - a₂^(p - 1) * z = a₂` (reducing in 3 lines to `1 ∈ InH p`, impossible!).
(At `p = 2` this split is impossible because `2/p = 1`, collapsing the `2/p`-ball to a point!) -/
theorem R1_odd_prime_same_beta_ball_sigma1_split (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ a₁ a₂ : R1Quot p,
      IsInvPElem p (R1Quot p) a₁ ∧
      IsInvPElem p (R1Quot p) a₂ ∧
      a₁ ≠ a₂ ∧
      a₁ ^ (p - 1) = a₂ ^ (p - 1) ∧
      (∃ z : R1Quot p, z ^ p - a₁ ^ (p - 1) * z = a₁) ∧
      ¬ (∃ z : R1Quot p, z ^ p - a₂ ^ (p - 1) * z = a₂) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp_ge3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  let t1p : R1Quot p := monomR1 p (1 / (p : ℚ)) (by positivity) (isZInvP_invP_w10 p)
  let t1p2 : R1Quot p := monomR1 p (1 / (p : ℚ) ^ 2) (by positivity) (isZInvP_invP2_w10 p)
  let β : R1Quot p := betaR1 p
  let a₁ : R1Quot p := t1p - β * t1p2
  let a₂ : R1Quot p := a₁ + β
  have ht1p_inv : IsInvPElem p (R1Quot p) t1p := monomR1_invP_isInvPElem p
  have ht1p2_pow : t1p2 ^ p = t1p := by
    dsimp only [t1p2, t1p]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
    have : (p : ℚ) * (1 / (p : ℚ) ^ 2) = 1 / (p : ℚ) := by rw [sq]; field_simp
    rw [this]; exact truncEq_refl _
  -- Express `β = t1p^2 * m_β` (since `1 - 1/p ≥ 2/p` for `p ≥ 3`!)
  have h1sub3p_nn : 0 ≤ (1 : ℚ) - 3 / (p : ℚ) := by
    have : (3 : ℚ) / (p : ℚ) ≤ 1 := (div_le_one hp_pos).mpr hp_ge3
    linarith
  have h1sub3p_zp : IsZInvP p ((1 : ℚ) - 3 / (p : ℚ)) :=
    isZInvP_sub (isZInvP_one p) ⟨3, 1, by simp⟩
  let mβ : R1Quot p := monomR1 p (1 - 3 / (p : ℚ)) h1sub3p_nn h1sub3p_zp
  have hβ_fac : β = t1p ^ 2 * mβ := by
    dsimp only [β, t1p, mβ]; rw [monomR1_pow_w10]; unfold betaR1 monomR1
    rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul]
    have heq : ((2 : ℕ) : ℚ) * (1 / (p : ℚ)) + (1 - 3 / (p : ℚ)) = 1 - 1 / (p : ℚ) := by
      push_cast; field_simp; ring
    rw [heq]
  -- Hence `a₁ = t1p + t1p^2 * (-mβ * t1p2)` and `a₂ = t1p + t1p^2 * (mβ * (1 - t1p2))`!
  have ha₁_ball : a₁ = t1p + t1p ^ 2 * (-mβ * t1p2) := by
    dsimp only [a₁]; rw [hβ_fac]; ring
  have ha₂_ball : a₂ = t1p + t1p ^ 2 * (mβ * (1 - t1p2)) := by
    dsimp only [a₂, a₁]; rw [hβ_fac]; ring
  -- Helper: `t1p + t1p^2 * y = t1p * (1 + t1p * y)` is ALWAYS `IsInvPElem p`!
  have hball_inv : ∀ y : R1Quot p, IsInvPElem p (R1Quot p) (t1p + t1p ^ 2 * y) := by
    intro y
    rw [show t1p + t1p ^ 2 * y = t1p * (1 + t1p * y) by ring]
    apply r1_isInvPElem_mul_unit p ht1p_inv
    refine isUnit_iff_exists_inv.mpr ⟨∑ k ∈ Finset.range p, (-t1p * y) ^ k, ?_⟩
    have hgeom := geom_sum_mul (-t1p * y) p
    have hnegp : (-t1p * y) ^ p = 0 := by
      rw [show (-t1p * y : R1Quot p) = (-1) * (t1p * y) by ring, mul_pow, mul_pow, ht1p_inv.2.1,
        zero_mul, mul_zero]
    have hdiff : (-t1p * y) - 1 = -(1 + t1p * y) := by ring
    rw [hnegp, zero_sub, hdiff] at hgeom
    have hmul : (-(1 + t1p * y)) * (∑ k ∈ Finset.range p, (-t1p * y) ^ k) = -1 := by
      rw [mul_comm]; exact hgeom
    linear_combination -hmul
  -- Both `a₁^(p-1)` and `a₂^(p-1)` equal `t1p^(p-1) = β`!
  have ht1p_pow_sub1 : t1p ^ (p - 1) = β := by
    dsimp only [t1p, β]; rw [monomR1_pow_w10]; unfold betaR1 monomR1; rw [mkR1_eq_iff]
    intro q _; unfold tQ
    have hp1 : 1 ≤ p := hp.one_le
    have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ)) = 1 - 1 / (p : ℚ) := by
      rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp
    rw [heq]
  have ha₁_pow : a₁ ^ (p - 1) = β := by
    rw [ha₁_ball, isInvPElem_pow_sub_one_ball_invariance p ht1p_inv, ht1p_pow_sub1]
  have ha₂_pow : a₂ ^ (p - 1) = β := by
    rw [ha₂_ball, isInvPElem_pow_sub_one_ball_invariance p ht1p_inv, ht1p_pow_sub1]
  have hne : a₁ ≠ a₂ := by
    intro heq
    have hβ0 : β = 0 := by dsimp only [a₂] at heq; linear_combination -heq
    have hlt1 : 1 - 1 / (p : ℚ) < 1 := by linarith [div_pos (one_pos : (0 : ℚ) < 1) hp_pos]
    have hc := congrArg (r1Coeff p (1 - 1 / (p : ℚ)) hlt1) hβ0
    rw [r1Coeff_zero] at hc; dsimp only [β] at hc; unfold betaR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  refine ⟨a₁, a₂, ha₁_ball ▸ hball_inv _, ha₂_ball ▸ hball_inv _, hne, ha₁_pow.trans ha₂_pow.symm, ?_, ?_⟩
  · refine ⟨t1p2, ?_⟩
    rw [ha₁_pow, ht1p2_pow]
  · rintro ⟨z, hz⟩
    rw [ha₂_pow] at hz
    apply one_not_inH_w10 p
    refine ⟨z - t1p2 + 1, ?_⟩
    have hsub : (z - t1p2 + 1) ^ p = z ^ p - t1p2 ^ p + 1 := by
      rw [add_pow_char, one_pow, sub_pow_char]
    rw [hsub, ht1p2_pow]
    dsimp only [β, a₂, a₁] at hz ⊢
    linear_combination hz

end OddPrimeBallAsymmetry

/-! ## Section 5: Power-of-`p` Pascal Law, Ultrapower Embedding `u_0 = t/(1 + t/δ)`, Finite-Precision `I_∞` Pullback, & 2-Tuple EF Back-and-Forth Matching (Lead 3) -/

section PowerOfPUltraAndEFMatch

-- Verified prime-power binomial helpers from `@helper-bee` (board #117):
private theorem zmod_choose_prime_pow_eq_zero_w10 (p m j : ℕ) [Fact p.Prime]
    (hj0 : 0 < j) (hjl : j < p ^ m) :
    (((p ^ m).choose j : ℕ) : ZMod p) = 0 := by
  have hpoly : ((Polynomial.X : Polynomial (ZMod p)) + 1) ^ (p ^ m) =
      Polynomial.X ^ (p ^ m) + 1 := by
    rw [add_pow_char_pow, one_pow]
  have hbinom : ((Polynomial.X : Polynomial (ZMod p)) + 1) ^ (p ^ m) =
      ∑ k ∈ Finset.range (p ^ m + 1),
        Polynomial.X ^ k * ((p ^ m).choose k : Polynomial (ZMod p)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff j) (hbinom.symm.trans hpoly)
  have hrhs : (Polynomial.X ^ (p ^ m) + (1 : Polynomial (ZMod p))).coeff j = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have h1 : j ≠ p ^ m := Nat.ne_of_lt hjl
    have h2 : j ≠ 0 := Nat.ne_of_gt hj0
    simp [h1, h2]
  have hlhs : (∑ k ∈ Finset.range (p ^ m + 1),
      Polynomial.X ^ k * ((p ^ m).choose k : Polynomial (ZMod p))).coeff j =
      (((p ^ m).choose j : ℕ) : ZMod p) := by
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
    · rw [Polynomial.lcoeff_apply, show (((p ^ m).choose j : ℕ) : Polynomial (ZMod p)) =
          Polynomial.C (((p ^ m).choose j : ℕ) : ZMod p) from (Polynomial.C_eq_natCast _).symm,
        Polynomial.coeff_X_pow_mul']
      simp
    · intro k _ hkj
      rw [Polynomial.lcoeff_apply, show (((p ^ m).choose k : ℕ) : Polynomial (ZMod p)) =
          Polynomial.C (((p ^ m).choose k : ℕ) : ZMod p) from (Polynomial.C_eq_natCast _).symm,
        mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : j ≠ k := Ne.symm hkj
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_lt hjl)) hnot
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

private theorem zmod_neg_one_pow_prime_pow_w10 (p m : ℕ) [Fact p.Prime] :
    (-1 : ZMod p) ^ (p ^ m) = -1 := by
  have hp : p.Prime := Fact.out
  have hsum : (-1 : ZMod p) ^ (p ^ m) + 1 = 0 := by
    calc (-1 : ZMod p) ^ (p ^ m) + 1
        = (-1 : ZMod p) ^ (p ^ m) + (1 : ZMod p) ^ (p ^ m) := by rw [one_pow]
      _ = ((-1 : ZMod p) + 1) ^ (p ^ m) := (add_pow_char_pow (-1 : ZMod p) 1 p m).symm
      _ = (0 : ZMod p) ^ (p ^ m) := by rw [neg_add_cancel]
      _ = 0 := zero_pow (pow_ne_zero m hp.ne_zero)
  exact eq_neg_of_add_eq_zero_left hsum

private theorem pascalExp_nonneg_w10 (p N j : ℕ) [Fact p.Prime] :
    0 ≤ ((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N := by
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ j := one_le_pow₀ hp1
  have hle : (1 : ℚ) / (p : ℚ) ^ j ≤ 1 := (div_le_one (by positivity)).mpr hpow
  exact div_nonneg (by linarith) (by positivity)

private theorem pascalExp_isZInvP_w10 (p N j : ℕ) [Fact p.Prime] :
    IsZInvP p (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N) := by
  have h1 : IsZInvP p ((1 : ℚ) - 1 / (p : ℚ) ^ j) :=
    isZInvP_sub (isZInvP_one p) (isZInvP_inv_pow_w10 p j)
  have h2 := isZInvP_mul h1 (isZInvP_inv_pow_w10 p N)
  simpa [div_eq_mul_inv] using h2

/-- **THEOREM 5A (All-Prime Power-of-`p` Pascal Collapse Law):**
For EVERY prime `p` and ALL `N, m : ℕ`:
`pascalPN p N (p ^ m) = 1 - monomR1 p ((1 - 1 / p^(p^m)) / p^N)` identically in `R1Quot p`! -/
theorem pascalPN_prime_pow (p N m : ℕ) [Fact p.Prime] :
    pascalPN p N (p ^ m) =
      1 - monomR1 p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N)
            (pascalExp_nonneg_w10 p N (p ^ m)) (pascalExp_isZInvP_w10 p N (p ^ m)) := by
  have hp : p.Prime := Fact.out
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hrhs_mk : (1 : R1Quot p) -
      monomR1 p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N)
        (pascalExp_nonneg_w10 p N (p ^ m)) (pascalExp_isZInvP_w10 p N (p ^ m)) =
      mkR1 p (HahnSeries.single (0 : ℚ) (1 : ZMod p) +
          HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N) (-1 : ZMod p))
        (inR1_add (inR1_single le_rfl (isZInvP_zero p) 1)
          (inR1_single (pascalExp_nonneg_w10 p N (p ^ m)) (pascalExp_isZInvP_w10 p N (p ^ m)) (-1))) := by
    have hneg : -monomR1 p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N)
          (pascalExp_nonneg_w10 p N (p ^ m)) (pascalExp_isZInvP_w10 p N (p ^ m)) =
        mkR1 p (HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N) (-1 : ZMod p))
          (inR1_single (pascalExp_nonneg_w10 p N (p ^ m)) (pascalExp_isZInvP_w10 p N (p ^ m)) (-1)) := by
      apply neg_eq_of_add_eq_zero_right
      unfold monomR1
      rw [← mkR1_add, ← mkR1_zero, mkR1_eq_iff]; intro q _
      rw [HahnSeries.coeff_add, HahnSeries.coeff_zero, tQ, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp
    rw [sub_eq_add_neg, hneg]
    change mkR1 p (HahnSeries.single (0 : ℚ) (1 : ZMod p)) (inR1_single le_rfl (isZInvP_zero p) 1) + _ = _
    rw [← mkR1_add]
  rw [hrhs_mk]
  change mkR1 p (pascalPNH p N (p ^ m)) (pascalPNH_inR1 p N (p ^ m)) = _
  rw [mkR1_eq_iff]
  intro q _
  unfold pascalPNH
  rw [HahnSeries.coeff_sum, HahnSeries.coeff_add]
  have h0_mem : 0 ∈ Finset.range (p ^ m + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hpm_mem : p ^ m ∈ (Finset.range (p ^ m + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨hpm_pos.ne', Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hpm_mem]
  have hrest : ∑ j ∈ ((Finset.range (p ^ m + 1)).erase 0).erase (p ^ m),
      (HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N)
        ((-1 : ZMod p) ^ j * ((p ^ m).choose j : ZMod p))).coeff q = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hj_ne_pm : j ≠ p ^ m := (Finset.mem_erase.mp hj).1
    have hj_ne_0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj_lt : j < p ^ m + 1 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
    rw [zmod_choose_prime_pow_eq_zero_w10 p m j (Nat.pos_of_ne_zero hj_ne_0) (by omega),
      mul_zero, HahnSeries.coeff_single, ite_self]
  rw [hrest, add_zero]
  simp only [pow_zero, div_one, sub_self, zero_div, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, mul_one, zmod_neg_one_pow_prime_pow_w10]

/-- **COROLLARY 5B (Exact `p = 2` Power-of-2 Shift Formula on `t^{1/2}`):**
For every `m : ℕ`, `asExtIter 2 (2 ^ m) (t^{1/2}) = t^{1/2} + topEndR1 2 (2 ^ m + 1)` identically! -/
theorem asExtIter_two_pow_two_t12 (m : ℕ) :
    asExtIter 2 (2 ^ m) (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)) =
      monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) +
        topEndR1 2 (2 ^ m + 1) := by
  set t12 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  set em := monomR1 2 (((1 : ℚ) - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m)) / ((2 : ℕ) : ℚ) ^ 1)
    (pascalExp_nonneg_w10 2 1 (2 ^ m)) (pascalExp_isZInvP_w10 2 1 (2 ^ m))
  have hP := asExtIter_invPow_mul_pascalPN_two 1 (2 ^ m)
  rw [pascalPN_prime_pow 2 1 m, r1_char2_sub] at hP
  have hmul := congrArg (· * (1 + em)) hP
  have hem_val : R1ValGe 2 (1 / 4) em := by
    have hle : (1 : ℚ) / 4 ≤ ((1 : ℚ) - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m)) / ((2 : ℕ) : ℚ) ^ 1 := by
      have h2le : (2 : ℚ) ≤ (2 : ℚ) ^ (2 ^ m) :=
        le_trans (by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 1)
          (pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by omega)))
      have hdiv : (1 : ℚ) / (2 : ℚ) ^ (2 ^ m) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2le
      simp only [Nat.cast_ofNat, pow_one]; linarith
    exact r1ValGe_mono 2 hle (r1ValGe_of_monom 2 _ _ _)
  have hem_sq_ge : R1ValGe 2 (1 / 2) (em ^ 2) := by
    have := r1ValGe_pow_w10 2 hem_val 2; norm_num at this; exact this
  have hiter_ge : R1ValGe 2 (1 / 2) (asExtIter 2 (2 ^ m) t12) := by
    have hinv : ∀ k, IsInvPElem 2 (R1Quot 2) (asExtIter 2 k t12) := by
      intro k; induction k with
      | zero =>
        have h := monomR1_invP_isInvPElem 2
        have heq : monomR1 2 (1 / ((2 : ℕ) : ℚ)) (by positivity) (isZInvP_invP_w10 2) = t12 := by
          dsimp only [t12]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
        rwa [heq] at h
      | succ k ih => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ih
    exact r1_valGe_half_of_isInv2 (hinv (2 ^ m))
  have hkill : asExtIter 2 (2 ^ m) t12 * em ^ 2 = 0 :=
    r1_eq_zero_of_valGe_ge_one 2 (a := 1 / 2 + 1 / 2) (by norm_num) (r1ValGe_mul 2 hiter_ge hem_sq_ge)
  have hlhs : asExtIter 2 (2 ^ m) t12 * (1 + em) * (1 + em) = asExtIter 2 (2 ^ m) t12 := by
    have hsq : (1 + em) * (1 + em) = 1 + em ^ 2 := by rw [← sq, r1_char2_sq_add, one_pow]
    rw [mul_assoc, hsq, mul_add, mul_one, hkill, add_zero]
  have ht12_em : t12 * em = topEndR1 2 (2 ^ m + 1) := by
    dsimp only [t12, em]; unfold monomR1 topEndR1
    rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul]
    have heq : (1 : ℚ) / (2 : ℚ) ^ 1 + ((1 : ℚ) - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m)) / ((2 : ℕ) : ℚ) ^ 1 =
        1 - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m + 1) := by
      simp only [Nat.cast_ofNat, pow_one, pow_succ (2 : ℚ) (2 ^ m)]; field_simp; ring
    rw [heq]
  rw [hlhs, mul_add, mul_one, ht12_em] at hmul
  exact hmul

private theorem exists_common_stage_two_w10 (a b : RCrit 2) :
    ∃ (n : ℕ) (x y : R1Quot 2), a = mkRCrit 2 n x ∧ b = mkRCrit 2 n y := by
  obtain ⟨n₁, x₁, rfl⟩ := exists_toRCrit 2 a
  obtain ⟨n₂, x₂, rfl⟩ := exists_toRCrit 2 b
  let n := max n₁ n₂
  refine ⟨n, asExtIter 2 (n - n₁) x₁, asExtIter 2 (n - n₂) x₂, ?_, ?_⟩
  · change mkRCrit 2 n₁ x₁ = mkRCrit 2 n _; rw [mkRCrit_eq_iff]
    exact ⟨n, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
  · change mkRCrit 2 n₂ x₂ = mkRCrit 2 n _; rw [mkRCrit_eq_iff]
    exact ⟨n, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩

private theorem exists_common_stage_fin_w10 {m : ℕ} (a : Fin m → RCrit 2) :
    ∃ (n : ℕ) (u : Fin m → R1Quot 2), ∀ i, a i = toRCrit 2 n (u i) := by
  choose ni xi hxi using fun i => exists_toRCrit 2 (a i)
  let N := Finset.univ.sup ni
  refine ⟨N, fun i => asExtIter 2 (N - ni i) (xi i), fun i => ?_⟩
  rw [← hxi i]
  change mkRCrit 2 (ni i) (xi i) = mkRCrit 2 N _
  rw [mkRCrit_eq_iff]
  exact ⟨N, Finset.le_sup (f := ni) (Finset.mem_univ i), le_rfl, by simp [asExtIter_zero]⟩

/-- **Power-of-2 Ultrapower Embedding `rcritToUltraPow2 : RCrit 2 →+* R1Ultra 2`:**
Sends `[n, x] ∈ RCrit 2` to `[m ↦ if n ≤ 2^m then asExtIter 2 (2^m - n) x else 0] ∈ R1Ultra 2`!
Along this power-of-2 cofinal subsequence, `pascalPN 2 N (2^m)` collapses to a single binomial
`1 + t^{(1 - 1/2^{2^m})/2^N}`, realizing `u_0 = t / (1 + t / δ)` explicitly inside `R1Ultra 2`! -/
def rcritToUltraPow2 : RCrit 2 →+* R1Ultra 2 where
  toFun := Quotient.lift
    (fun a => (fun m => if a.1 ≤ 2 ^ m then asExtIter 2 (2 ^ m - a.1) a.2 else 0 : R1Ultra 2)) (by
    intro a b hab
    rcases hab with ⟨k₀, ha, hb, heq⟩
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra k₀] with m hm
    have hpow : k₀ ≤ 2 ^ m := le_trans hm (Nat.le_of_lt Nat.lt_two_pow_self)
    have ham : a.1 ≤ 2 ^ m := le_trans ha hpow
    have hbm : b.1 ≤ 2 ^ m := le_trans hb hpow
    simp only [ham, hbm, ite_true]
    have e1 : 2 ^ m - a.1 = (2 ^ m - k₀) + (k₀ - a.1) := by omega
    have e2 : 2 ^ m - b.1 = (2 ^ m - k₀) + (k₀ - b.1) := by omega
    rw [e1, e2, asExtIter_add, asExtIter_add, heq])
  map_one' := by
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra 0] with m _
    simp
  map_mul' a b := by
    rcases exists_common_stage_two_w10 a b with ⟨n, x, y, rfl, rfl⟩
    rw [mkRCrit_mul_same]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra n] with m hm
    have hnm : n ≤ 2 ^ m := le_trans hm (Nat.le_of_lt Nat.lt_two_pow_self)
    simp only [hnm, ite_true, map_mul]
  map_zero' := by
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra 0] with m _
    simp
  map_add' a b := by
    rcases exists_common_stage_two_w10 a b with ⟨n, x, y, rfl, rfl⟩
    rw [mkRCrit_add_same]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra n] with m hm
    have hnm : n ≤ 2 ^ m := le_trans hm (Nat.le_of_lt Nat.lt_two_pow_self)
    simp only [hnm, ite_true, map_add]

theorem rcritToUltraPow2_toRCrit (n : ℕ) (x : R1Quot 2) :
    rcritToUltraPow2 (toRCrit 2 n x) =
      (fun m => if n ≤ 2 ^ m then asExtIter 2 (2 ^ m - n) x else 0 : R1Ultra 2) := rfl

theorem rcritToUltraPow2_injective : Function.Injective rcritToUltraPow2 := by
  intro a b hab
  rcases exists_common_stage_two_w10 a b with ⟨n, x, y, rfl, rfl⟩
  have hev := Filter.Germ.coe_eq.mp hab
  obtain ⟨m, hmn, heq⟩ := ((eventually_ge_omegaUltra n).and hev).exists
  have hpow : n ≤ 2 ^ m := le_trans hmn (Nat.le_of_lt Nat.lt_two_pow_self)
  simp only [hpow, ite_true] at heq
  rw [mkRCrit_eq_iff]
  exact ⟨2 ^ m, hpow, hpow, heq⟩

/-- `RCrit 2 ⪯_∃ R1Ultra 2` ALSO holds along the power-of-2 ultrapower embedding `rcritToUltraPow2`! -/
theorem rcritToUltraPow2_existentially_closed {m d : ℕ}
    (Q : ∀ (R : Type) [CommRing R], (Fin m → R) → (Fin d → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ (u : Fin m → R) (v : Fin d → R),
      Q R u v ↔ Q S (f ∘ u) (f ∘ v))
    (hLos : ∀ (u : ℕ → Fin m → R1Quot 2) (v : ℕ → Fin d → R1Quot 2),
      Q (R1Ultra 2) (fun i => (fun k => u k i : R1Ultra 2)) (fun j => (fun k => v k j : R1Ultra 2)) →
      ∀ᶠ k in (omegaUltra : Filter ℕ), Q (R1Quot 2) (u k) (v k))
    (a : Fin m → RCrit 2) :
    (∃ b : Fin d → R1Ultra 2, Q (R1Ultra 2) (rcritToUltraPow2 ∘ a) b) ↔
    (∃ b : Fin d → RCrit 2, Q (RCrit 2) a b) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨n, u0, hu0⟩ := exists_common_stage_fin_w10 a
    choose vb hvb using fun j : Fin d => Quotient.exists_rep (b j)
    let uSeq : ℕ → Fin m → R1Quot 2 := fun k i =>
      if n ≤ 2 ^ k then asExtIter 2 (2 ^ k - n) (u0 i) else 0
    have ha_eq : rcritToUltraPow2 ∘ a = fun i => (fun k => uSeq k i : R1Ultra 2) := by
      ext i; simp only [Function.comp_apply, hu0]; rfl
    have hb_eq : b = fun j => (fun k => vb j k : R1Ultra 2) := by
      ext j; exact (hvb j).symm
    rw [ha_eq, hb_eq] at hb
    have hev := hLos uSeq (fun k j => vb j k) hb
    obtain ⟨k, hk_ge, hkQ⟩ := ((eventually_ge_omegaUltra n).and hev).exists
    have hpow : n ≤ 2 ^ k := le_trans hk_ge (Nat.le_of_lt Nat.lt_two_pow_self)
    refine ⟨fun j => toRCrit 2 (2 ^ k) (vb j k), ?_⟩
    have ha_stage : a = toRCrit 2 (2 ^ k) ∘ uSeq k := by
      ext i; simp only [Function.comp_apply, uSeq, hpow, ite_true, hu0]
      change mkRCrit 2 n (u0 i) = mkRCrit 2 (2 ^ k) (asExtIter 2 (2 ^ k - n) (u0 i))
      rw [mkRCrit_eq_iff]; exact ⟨2 ^ k, hpow, le_rfl, by simp [asExtIter_zero]⟩
    rw [ha_stage]
    exact (hPres (toRCrit 2 (2 ^ k)) (toRCrit_injective 2 (2 ^ k)) (uSeq k) (fun j => vb j k)).mp hkQ
  · rintro ⟨b, hb⟩
    exact ⟨rcritToUltraPow2 ∘ b, (hPres rcritToUltraPow2 rcritToUltraPow2_injective a b).mp hb⟩

/-- **HEADLINE THEOREM 5C (Denominator-Free `u_0 = t / (1 + t / δ)` Ultrapower Law & `IInfUltra 2` Gap):**
Inside `R1Ultra 2`:
1. For every `N : ℕ`, letting `u_N := rcritToUltraPow2 (toRCrit 2 0 (t^{1/2^N}))` and
   `δ_N := [m ↦ t^{1 / 2^{N + 2^m}}]`, we have the exact denominator-free ring identity
   `u_N * (δ_N + diag(t^{1/2^N})) = diag(t^{1/2^N}) * δ_N` (`u_0^{1/2^N} = t^{1/2^N}/(1 + t^{1/2^N}/δ_N)`)!
2. At `N = 1`, `u_1 - diag(t^{1/2}) ∈ IInfUltra 2` AND `u_1 ≠ diag(t^{1/2})`! -/
theorem rcritToUltraPow2_u0_ring_formula (N : ℕ) :
    let tN : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w10 2 N)
    let uN : R1Ultra 2 := rcritToUltraPow2 (toRCrit 2 0 tN)
    let deltaN : R1Ultra 2 := (fun m : ℕ =>
      monomR1 2 (1 / (2 : ℚ) ^ (N + 2 ^ m)) (by positivity) (isZInvP_inv_pow_w10 2 (N + 2 ^ m)) : R1Ultra 2)
    uN * (deltaN + diagUltra 2 tN) = diagUltra 2 tN * deltaN := by
  dsimp only
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with m _
  simp only [Nat.zero_le, ite_true, Nat.sub_zero]
  set tN := monomR1 2 (1 / (2 : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w10 2 N)
  set dN := monomR1 2 (1 / (2 : ℚ) ^ (N + 2 ^ m)) (by positivity) (isZInvP_inv_pow_w10 2 (N + 2 ^ m))
  have hP := asExtIter_invPow_mul_pascalPN_two N (2 ^ m)
  rw [pascalPN_prime_pow 2 N m, r1_char2_sub] at hP
  have hprod : dN * (1 + monomR1 2 (((1 : ℚ) - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m)) / ((2 : ℕ) : ℚ) ^ N)
      (pascalExp_nonneg_w10 2 N (2 ^ m)) (pascalExp_isZInvP_w10 2 N (2 ^ m))) = dN + tN := by
    rw [mul_add, mul_one]; congr 1
    dsimp only [dN, tN]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul]
    have heq : 1 / (2 : ℚ) ^ (N + 2 ^ m) +
        ((1 : ℚ) - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m)) / ((2 : ℕ) : ℚ) ^ N = 1 / (2 : ℚ) ^ N := by
      simp only [Nat.cast_ofNat, pow_add]; field_simp; ring
    rw [heq]
  calc asExtIter 2 (2 ^ m) tN * (dN + tN)
      = asExtIter 2 (2 ^ m) tN * (dN * (1 + monomR1 2 (((1 : ℚ) - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m)) / ((2 : ℕ) : ℚ) ^ N)
          (pascalExp_nonneg_w10 2 N (2 ^ m)) (pascalExp_isZInvP_w10 2 N (2 ^ m)))) := by rw [hprod]
    _ = (asExtIter 2 (2 ^ m) tN * (1 + monomR1 2 (((1 : ℚ) - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m)) / ((2 : ℕ) : ℚ) ^ N)
          (pascalExp_nonneg_w10 2 N (2 ^ m)) (pascalExp_isZInvP_w10 2 N (2 ^ m)))) * dN := by ring
    _ = tN * dN := by rw [hP]

theorem rcritToUltraPow2_t12_diff_mem_IInfUltra :
    let t12 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
    rcritToUltraPow2 (toRCrit 2 0 t12) - diagUltra 2 t12 ∈ IInfUltra 2 ∧
      rcritToUltraPow2 (toRCrit 2 0 t12) ≠ diagUltra 2 t12 := by
  dsimp only
  set t12 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  have hdiff_eq : rcritToUltraPow2 (toRCrit 2 0 t12) - diagUltra 2 t12 =
      ((fun m : ℕ => topEndR1 2 (2 ^ m + 1)) : R1Ultra 2) := by
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with m _
    simp only [Nat.zero_le, ite_true, Nat.sub_zero]
    dsimp only [t12]
    rw [asExtIter_two_pow_two_t12 m, r1_char2_sub]
    have h0 := r1_char2_add_self (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1))
    linear_combination h0
  rw [hdiff_eq]
  constructor
  · intro n
    let qSeq : ℕ → R1Quot 2 := fun m =>
      if h : n + 1 ≤ 2 ^ m + 1 then
        monomR1 2 (1 / (2 : ℚ) ^ (n + 1) - 1 / (2 : ℚ) ^ (2 ^ m + 1))
          (by
            have hpow : (2 : ℚ) ^ (n + 1) ≤ (2 : ℚ) ^ (2 ^ m + 1) := pow_le_pow_right₀ (by norm_num) h
            have := one_div_le_one_div_of_le (by positivity) hpow
            linarith)
          (isZInvP_sub (isZInvP_inv_pow_w10 2 (n + 1)) (isZInvP_inv_pow_w10 2 (2 ^ m + 1)))
      else 0
    refine ⟨(qSeq : R1Ultra 2), ?_⟩
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra n] with m hm
    have hle : n + 1 ≤ 2 ^ m + 1 := by
      have := Nat.le_of_lt (Nat.lt_two_pow_self (n := m)); omega
    dsimp only [qSeq]; rw [dite_eq_left hle]
    unfold topEndR1 monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul]
    simp only [Nat.cast_ofNat]; ring_nf
  · intro h0
    have hdiff0 : ((fun m : ℕ => topEndR1 2 (2 ^ m + 1)) : R1Ultra 2) = 0 := by
      rw [← hdiff_eq]; exact sub_eq_zero.mpr h0
    have hev := Filter.Germ.coe_eq.mp hdiff0
    obtain ⟨m, hm0⟩ := hev.exists
    have hlt1 : (1 : ℚ) - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m + 1) < 1 := by
      linarith [div_pos (one_pos : (0 : ℚ) < 1) (pow_pos (by norm_num : (0 : ℚ) < ((2 : ℕ) : ℚ)) (2 ^ m + 1))]
    have hc := congrArg (r1Coeff 2 (1 - 1 / ((2 : ℕ) : ℚ) ^ (2 ^ m + 1)) hlt1) hm0
    rw [r1Coeff_zero] at hc; unfold topEndR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc

private def en2Ray : ℕ → ℚ
  | 0 => (1 : ℚ) / 8
  | k + 1 => (1 / 2 + en2Ray k) / 4

/-- **Infinite-Support Non-`EnRel 2` Criterion in `R1Quot 2`:**
For EVERY perturbation `r ∈ R1Quot 2` with `R1ValGe 2 (2 / 3) r`, the element `t^{1/2} + r`
FAILS `EnRel 2 (R1Quot 2)` (`¬ ∃ U, U^4 = (t^{1/2} + r) * (1 + U)`)!
(Proof: any solution `U` must have coefficient `1` on the strictly increasing infinite sequence
`e_0 = 1/8, e_{k+1} = (1/2 + e_k)/4 < 1/6`, contradicting finite support of `U`!) -/
theorem r1_not_EnRel2_of_t12_pert {r : R1Quot 2} (hr : R1ValGe 2 ((2 : ℚ) / 3) r) :
    ¬ EnRel 2 (R1Quot 2)
        (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) + r) := by
  set t12 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  rintro ⟨U, hU⟩
  rw [show (2 : ℕ) ^ 2 = 4 by rfl] at hU
  obtain ⟨fU, hfU⟩ := Quotient.exists_rep U
  have hfU_in : InR1 2 fU.1 := fU.2
  have hU_mk : U = mkR1 2 fU.1 hfU_in := hfU.symm
  -- Sequence `en2Ray 0 = 1/8, en2Ray (k+1) = (1/2 + en2Ray k)/4` strictly increasing in `(0, 1/6)`:
  have he_bounds : ∀ k, 0 < en2Ray k ∧ en2Ray k < 1 / 6 := by
    intro k; induction k with
    | zero => simp only [en2Ray]; constructor <;> norm_num
    | succ k ih =>
      simp only [en2Ray]
      constructor <;> linarith
  have he_strict : StrictMono en2Ray := strictMono_nat_of_lt_succ fun k => by
    simp only [en2Ray]; linarith [(he_bounds k).2]
  have hr1_t12_mul : ∀ (q : ℚ) (hq1 : q < 1) (hq2 : 1 / 2 + q < 1),
      r1Coeff 2 (1 / 2 + q) hq2 (t12 * U) = r1Coeff 2 q hq1 U := by
    intro q hq1 hq2
    rw [hU_mk]; dsimp only [t12]; unfold monomR1
    rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul, one_mul]
    congr 1; ring
  have hr1_pow4 : ∀ (q : ℚ) (hq : 4 * q < 1),
      r1Coeff 2 (4 * q) hq (U ^ 4) = r1Coeff 2 q (by linarith) U := by
    intro q hq
    rw [show U ^ 4 = (U ^ 2) ^ 2 by ring, r1Coeff_sq_char2, r1Coeff_sq_char2]
    exact r1Coeff_congr 2 _ _ (by ring) U
  have hU_ge18 : R1ValGe 2 (1 / 8) U := by
    have ha_ge : R1ValGe 2 (1 / 2) (t12 + r) :=
      r1ValGe_add 2
        (r1ValGe_mono 2 (by norm_num) (r1ValGe_of_monom 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)))
        (r1ValGe_mono 2 (by norm_num) hr)
    have h4_ge : R1ValGe 2 (1 / 2) (U ^ 4) := by
      rw [hU]; have := r1ValGe_mul 2 ha_ge (r1ValGe_zero_all 2 (1 + U)); rwa [add_zero] at this
    have h2_ge : R1ValGe 2 (1 / 4) (U ^ 2) :=
      (r1ValGe_char2_sq_iff (U ^ 2) (1 / 4) (by norm_num)).mp (by
        rw [show 2 * ((1 : ℚ) / 4) = 1 / 2 by norm_num, ← pow_mul]; exact h4_ge)
    exact (r1ValGe_char2_sq_iff U (1 / 8) (by norm_num)).mp (by
      rwa [show 2 * ((1 : ℚ) / 8) = 1 / 4 by norm_num])
  have he_coeff : ∀ k : ℕ, r1Coeff 2 (en2Ray k) (by linarith [(he_bounds k).2]) U = 1 := by
    intro k; induction k with
    | zero =>
      have h4 : 4 * en2Ray 0 = 1 / 2 := by simp only [en2Ray]; norm_num
      have h4_lt : 4 * en2Ray 0 < 1 := by rw [h4]; norm_num
      have hc := congrArg (r1Coeff 2 (1 / 2) (by norm_num)) hU
      have hl : r1Coeff 2 (1 / 2) (by norm_num) (U ^ 4) = r1Coeff 2 (en2Ray 0) (by linarith [(he_bounds 0).2]) U := by
        rw [← r1Coeff_congr 2 h4_lt (by norm_num) h4 (U ^ 4), hr1_pow4 (en2Ray 0) h4_lt]
      rw [hl] at hc
      have hdecomp : (t12 + r) * (1 + U) = t12 + t12 * U + r * (1 + U) := by ring
      rw [hdecomp, r1Coeff_add_w10, r1Coeff_add_w10] at hc
      have hc_t12 : r1Coeff 2 (1 / 2) (by norm_num) t12 = 1 := by
        dsimp only [t12]; unfold monomR1; rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single_same]
      have hc_tU : r1Coeff 2 (1 / 2) (by norm_num) (t12 * U) = 0 := by
        have ht_ge : R1ValGe 2 (1 / 2) t12 :=
          r1ValGe_mono 2 (by norm_num) (r1ValGe_of_monom 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1))
        exact (r1ValGe_mul 2 ht_ge hU_ge18) (1 / 2) (by norm_num) (by norm_num)
      have hc_r : r1Coeff 2 (1 / 2) (by norm_num) (r * (1 + U)) = 0 := by
        have hrg := r1ValGe_mul 2 hr (r1ValGe_zero_all 2 (1 + U))
        rw [add_zero] at hrg; exact hrg (1 / 2) (by norm_num) (by norm_num)
      rw [hc_t12, hc_tU, hc_r] at hc
      exact hc.trans (by simp)
    | succ k ih =>
      have h4eq : 4 * en2Ray (k + 1) = 1 / 2 + en2Ray k := by simp only [en2Ray]; ring
      have hlt23 : 1 / 2 + en2Ray k < 2 / 3 := by linarith [(he_bounds k).2]
      have hlt1 : 1 / 2 + en2Ray k < 1 := by linarith
      have h4lt : 4 * en2Ray (k + 1) < 1 := by rw [h4eq]; exact hlt1
      have hc := congrArg (r1Coeff 2 (1 / 2 + en2Ray k) hlt1) hU
      have hl : r1Coeff 2 (1 / 2 + en2Ray k) hlt1 (U ^ 4) =
          r1Coeff 2 (en2Ray (k + 1)) (by linarith [(he_bounds (k + 1)).2]) U := by
        rw [← r1Coeff_congr 2 h4lt hlt1 h4eq (U ^ 4), hr1_pow4 (en2Ray (k + 1)) h4lt]
      rw [hl] at hc
      have hdecomp : (t12 + r) * (1 + U) = t12 + t12 * U + r * (1 + U) := by ring
      rw [hdecomp, r1Coeff_add_w10, r1Coeff_add_w10] at hc
      have hc_t12 : r1Coeff 2 (1 / 2 + en2Ray k) hlt1 t12 = 0 := by
        dsimp only [t12]; unfold monomR1; rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single,
          ite_eq_right (by linarith [(he_bounds k).1])]
      have hc_tU : r1Coeff 2 (1 / 2 + en2Ray k) hlt1 (t12 * U) = 1 := by
        rw [hr1_t12_mul (en2Ray k) (by linarith [(he_bounds k).2]) hlt1, ih]
      have hc_r : r1Coeff 2 (1 / 2 + en2Ray k) hlt1 (r * (1 + U)) = 0 := by
        have hrg := r1ValGe_mul 2 hr (r1ValGe_zero_all 2 (1 + U))
        rw [add_zero] at hrg; exact hrg (1 / 2 + en2Ray k) hlt1 hlt23
      rw [hc_t12, hc_tU, hc_r] at hc
      exact hc.trans (by simp)
  -- `Set.range en2Ray ⊆ fU.1.support` contradicts `fU.2.2 : fU.1.support.Finite`!
  have hsub : Set.range en2Ray ⊆ fU.1.support := by
    rintro _ ⟨k, rfl⟩
    rw [HahnSeries.mem_support]
    have h1 := he_coeff k
    rw [hU_mk, r1Coeff_mkR1] at h1
    rw [h1]; exact one_ne_zero
  exact Set.infinite_range_of_injective he_strict.injective (hfU_in.2.subset hsub)

/-- Finite-precision `I_∞`-pullback sequence in `R1Quot 2`: `x_N = t^{1/2} + t^{1 - 3/2^{N+2}}`. -/
def pullbackSeqR1 (N : ℕ) : R1Quot 2 :=
  monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1) +
    monomR1 2 (1 - 3 / (2 : ℚ) ^ (N + 2))
      (by
        have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (N + 2) :=
          le_trans (by norm_num : (4 : ℚ) ≤ (2 : ℚ) ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega))
        have hdiv : (3 : ℚ) / (2 : ℚ) ^ (N + 2) ≤ 3 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith)
      (isZInvP_sub (isZInvP_one 2) ⟨3, N + 2, by simp⟩)

/-- Finite-precision `I_∞`-pullback sequence in `RCrit 2`: `toRCrit 2 0 (t^{1/2} + t^{1 - 3/2^{N+2}})`. -/
def pullbackSeqRCrit (N : ℕ) : RCrit 2 :=
  toRCrit 2 0 (pullbackSeqR1 N)

/-- **THEOREM 5D (Explicit Finite-Precision `I_∞` Pullback Sequence Inside `RCrit 2`):**
For EVERY `N ≥ 2`, `x_N := pullbackSeqRCrit N = toRCrit 2 0 (t^{1/2} + t^{1 - 3/2^{N+2}}) ∈ RCrit 2` satisfies:
1. `IsInvPElem 2 (RCrit 2) x_N`;
2. `topEndRCrit 2 N ∣ (x_N - toRCrit 2 0 t^{1/2})` and `x_N ≠ toRCrit 2 0 t^{1/2}`;
3. `¬ SplitIsInv2 (RCrit 2) x_N`;
4. `¬ EnRel 2 (RCrit 2) x_N`! -/
theorem RCrit_finite_precision_IInf_pullback_seq (N : ℕ) (hN : 2 ≤ N) :
    let t12 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
    IsInvPElem 2 (RCrit 2) (pullbackSeqRCrit N) ∧
    topEndRCrit 2 N ∣ (pullbackSeqRCrit N - toRCrit 2 0 t12) ∧
    pullbackSeqRCrit N ≠ toRCrit 2 0 t12 ∧
    ¬ SplitIsInv2 (RCrit 2) (pullbackSeqRCrit N) ∧
    ¬ EnRel 2 (RCrit 2) (pullbackSeqRCrit N) := by
  dsimp only
  set t12 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  have hpow16 : (16 : ℚ) ≤ (2 : ℚ) ^ (N + 2) :=
    le_trans (by norm_num : (16 : ℚ) ≤ (2 : ℚ) ^ 4) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h12_sub_nn : 0 ≤ (1 : ℚ) / 2 - 3 / (2 : ℚ) ^ (N + 2) := by
    have : (3 : ℚ) / (2 : ℚ) ^ (N + 2) ≤ 3 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h12_sub_zp : IsZInvP 2 ((1 : ℚ) / 2 - 3 / (2 : ℚ) ^ (N + 2)) :=
    isZInvP_sub ⟨1, 1, by simp⟩ ⟨3, N + 2, by simp⟩
  let eps : R1Quot 2 := monomR1 2 (1 / 2 - 3 / (2 : ℚ) ^ (N + 2)) h12_sub_nn h12_sub_zp
  have heps_val : R1ValGe 2 (5 / 16) eps := by
    have hle : (5 : ℚ) / 16 ≤ 1 / 2 - 3 / (2 : ℚ) ^ (N + 2) := by
      have : (3 : ℚ) / (2 : ℚ) ^ (N + 2) ≤ 3 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    exact r1ValGe_mono 2 hle (r1ValGe_of_monom 2 _ _ _)
  have heps4 : eps ^ 4 = 0 :=
    r1_eq_zero_of_valGe_ge_one 2 (a := (4 : ℕ) * (5 / 16)) (by norm_num) (r1ValGe_pow_w10 2 heps_val 4)
  have hu_inv : (1 + eps) * (1 + eps + eps ^ 2 + eps ^ 3) = 1 := by
    have h1 : (1 + eps) * (1 + eps + eps ^ 2 + eps ^ 3) =
        1 + (eps + eps) + (eps ^ 2 + eps ^ 2) + (eps ^ 3 + eps ^ 3) + eps ^ 4 := by ring
    rw [h1, r1_char2_add_self, r1_char2_add_self, r1_char2_add_self, heps4,
      add_zero, add_zero, add_zero, add_zero]
  let uN : (R1Quot 2)ˣ := (isUnit_iff_exists_inv.mpr ⟨1 + eps + eps ^ 2 + eps ^ 3, hu_inv⟩).unit
  have huN_val : (uN : R1Quot 2) = 1 + eps := rfl
  have huN_inv : ((uN⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = 1 + eps + eps ^ 2 + eps ^ 3 :=
    Units.inv_eq_of_mul_eq_one_right hu_inv
  have hfac_r1 : pullbackSeqR1 N = t12 * (uN : R1Quot 2) := by
    rw [huN_val, mul_add, mul_one]; unfold pullbackSeqR1; congr 1
    dsimp only [t12, eps]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul]; ring_nf
  have ht12_inv : IsInvPElem 2 (R1Quot 2) t12 := by
    have h := monomR1_invP_isInvPElem 2
    have heq : monomR1 2 (1 / ((2 : ℕ) : ℚ)) (by positivity) (isZInvP_invP_w10 2) = t12 := by
      dsimp only [t12]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    rwa [heq] at h
  have hpb_r1_inv : IsInvPElem 2 (R1Quot 2) (pullbackSeqR1 N) :=
    hfac_r1 ▸ r1_isInvPElem_mul_unit 2 ht12_inv (Units.isUnit uN)
  have hpb_rcrit_inv : IsInvPElem 2 (RCrit 2) (pullbackSeqRCrit N) := by
    unfold pullbackSeqRCrit
    refine ⟨fun h0 => hpb_r1_inv.1 (toRCrit_injective 2 0 (by rw [map_zero]; exact h0)),
      by rw [← map_pow, hpb_r1_inv.2.1, map_zero], ?_⟩
    intro y hy
    obtain ⟨m, v, rfl⟩ := exists_toRCrit 2 y
    have h1 : toRCrit 2 0 (pullbackSeqR1 N) = toRCrit 2 m (asExtIter 2 m (pullbackSeqR1 N)) := by
      change mkRCrit 2 0 _ = mkRCrit 2 m _
      rw [mkRCrit_eq_iff]; exact ⟨m, Nat.zero_le m, le_rfl, by simp [asExtIter_zero]⟩
    rw [h1, toRCrit_preserves_dvd]
    have hv0 : v ^ 2 = 0 := toRCrit_injective 2 m (by rw [map_pow, hy, map_zero])
    have huK : IsInvPElem 2 (R1Quot 2) (asExtIter 2 m (pullbackSeqR1 N)) := by
      clear hy hv0 h1; induction m with
      | zero => exact hpb_r1_inv
      | succ d ih => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ih
    exact huK.2.2 v hv0
  -- Clause 2: `topEndRCrit 2 N ∣ (pullbackSeqRCrit N - toRCrit 2 0 t12)`!
  have hdvd : topEndRCrit 2 N ∣ (pullbackSeqRCrit N - toRCrit 2 0 t12) := by
    unfold topEndRCrit pullbackSeqRCrit
    rw [← map_sub, toRCrit_preserves_dvd]
    have hsub_eq : pullbackSeqR1 N - t12 =
        monomR1 2 (1 - 3 / (2 : ℚ) ^ (N + 2))
          (by
            have hdiv : (3 : ℚ) / (2 : ℚ) ^ (N + 2) ≤ 3 / 16 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith)
          (isZInvP_sub (isZInvP_one 2) ⟨3, N + 2, by simp⟩) := by
      rw [r1_char2_sub]; unfold pullbackSeqR1
      have h0 := r1_char2_add_self t12
      linear_combination h0
    rw [hsub_eq]
    refine ⟨monomR1 2 (1 / (2 : ℚ) ^ (N + 2)) (by positivity) (isZInvP_inv_pow_w10 2 (N + 2)), ?_⟩
    unfold topEndR1 monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul]
    have heq : (1 - 1 / ((2 : ℕ) : ℚ) ^ N) + 1 / (2 : ℚ) ^ (N + 2) = 1 - 3 / (2 : ℚ) ^ (N + 2) := by
      simp only [Nat.cast_ofNat, pow_add]; field_simp; ring
    rw [heq]
  -- Clause 3: `pullbackSeqRCrit N ≠ toRCrit 2 0 t12`!
  have hne : pullbackSeqRCrit N ≠ toRCrit 2 0 t12 := by
    intro heq
    have hr1 := toRCrit_injective 2 0 heq
    have h0 : monomR1 2 (1 - 3 / (2 : ℚ) ^ (N + 2))
        (by
          have hdiv : (3 : ℚ) / (2 : ℚ) ^ (N + 2) ≤ 3 / 16 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith)
        (isZInvP_sub (isZInvP_one 2) ⟨3, N + 2, by simp⟩) = 0 := by
      unfold pullbackSeqR1 at hr1
      linear_combination hr1
    have hlt1 : 1 - 3 / (2 : ℚ) ^ (N + 2) < 1 := by
      linarith [div_pos (by norm_num : (0 : ℚ) < 3) (pow_pos (by norm_num : (0 : ℚ) < 2) (N + 2))]
    have hc := congrArg (r1Coeff 2 (1 - 3 / (2 : ℚ) ^ (N + 2)) hlt1) h0
    rw [r1Coeff_zero] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  -- Clause 4: `¬ SplitIsInv2 (RCrit 2) (pullbackSeqRCrit N)` via `rcrit_AS_kernel_at_stage_unit 2 0` + `asOp_telescoping_ray_sum`!
  have hnotsplit : ¬ SplitIsInv2 (RCrit 2) (pullbackSeqRCrit N) := by
    rintro ⟨_, z, hz⟩
    have hker := (rcrit_AS_kernel_at_stage_unit 2 0 uN 1).mp (by
      unfold InHRCrit; simp only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, pow_one, map_one]
      have hpb : toRCrit 2 0 (monomR1 2 (1 / (2 : ℚ)) (by positivity) ⟨1, 1, by simp⟩ * (uN : R1Quot 2)) =
          pullbackSeqRCrit N := by
        unfold pullbackSeqRCrit; rw [hfac_r1]; congr 2
      rw [hpb]; exact ⟨z, hz⟩)
    obtain ⟨lam, hlam⟩ := hker
    -- Compute `(uN⁻¹)^2 * 1 = 1 + eps^2 = 1 + t^{1 - 3/2^{N+1}}`!
    have hmSq_nn : 0 ≤ (1 : ℚ) - 3 / (2 : ℚ) ^ (N + 1) := by
      have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ (N + 1) :=
        le_trans (by norm_num : (8 : ℚ) ≤ (2 : ℚ) ^ 3) (pow_le_pow_right₀ (by norm_num) (by omega))
      have : (3 : ℚ) / (2 : ℚ) ^ (N + 1) ≤ 3 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hmSq_zp : IsZInvP 2 ((1 : ℚ) - 3 / (2 : ℚ) ^ (N + 1)) :=
      isZInvP_sub (isZInvP_one 2) ⟨3, N + 1, by simp⟩
    let mSq : R1Quot 2 := monomR1 2 (1 - 3 / (2 : ℚ) ^ (N + 1)) hmSq_nn hmSq_zp
    have heps2_sq : eps ^ 2 = mSq := by
      dsimp only [eps, mSq]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]
      have heq : ((2 : ℕ) : ℚ) * (1 / 2 - 3 / (2 : ℚ) ^ (N + 2)) = 1 - 3 / (2 : ℚ) ^ (N + 1) := by
        rw [pow_succ (2 : ℚ) (N + 1)]; push_cast; field_simp
      rw [heq]; exact truncEq_refl _
    have huinv_sq : ((uN⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) ^ 2 * 1 = 1 + eps ^ 2 := by
      rw [mul_one, huN_inv, r1_char2_sq_add, r1_char2_sq_add, r1_char2_sq_add, one_pow,
        ← pow_mul, ← pow_mul, heps4, add_zero]
      have he6 : eps ^ (3 * 2) = 0 := by rw [show 3 * 2 = 4 + 2 by rfl, pow_add, heps4, zero_mul]
      rw [he6, add_zero]
    rw [huinv_sq, heps2_sq] at hlam
    obtain ⟨w, hw⟩ := hlam
    obtain ⟨fw, hfw⟩ := Quotient.exists_rep w
    have hfw_in : InR1 2 fw.1 := fw.2
    have hw_mk : w = mkR1 2 fw.1 hfw_in := hfw.symm
    let cH : HSeries 2 := HahnSeries.single 0 (1 + lam) + tQ 2 (1 - 3 / (2 : ℚ) ^ (N + 1))
    have hcH_in : InR1 2 cH := inR1_add (inR1_single le_rfl (isZInvP_zero 2) (1 + lam))
      (inR1_single hmSq_nn hmSq_zp 1)
    have htrunc : TruncEq (asOp 2 (tQ 2 (1 - 1 / ((2 : ℕ) : ℚ))) fw.1) cH := by
      have hβ_in : InR1 2 (tQ 2 (1 - 1 / ((2 : ℕ) : ℚ))) := inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1
      have hβ_mk : betaR1 2 = mkR1 2 (tQ 2 (1 - 1 / ((2 : ℕ) : ℚ))) hβ_in := rfl
      have hc_mk : 1 + mSq - mkScalar 2 lam = mkR1 2 cH hcH_in := by
        rw [r1_char2_sub]
        have hsc : (1 : R1Quot 2) + mkScalar 2 lam = mkScalar 2 (1 + lam) := by
          rw [mkScalar_add, mkScalar_one]
        have hrearr : (1 : R1Quot 2) + mSq + mkScalar 2 lam = mkScalar 2 (1 + lam) + mSq := by
          rw [← hsc]; ring
        rw [hrearr]; dsimp only [mSq]; unfold mkScalar monomR1; rw [← mkR1_add]
      have hneg_eq : mkR1 2 (fw.1 ^ 2 - tQ 2 (1 - 1 / ((2 : ℕ) : ℚ)) * fw.1)
          (inR1_sub (inR1_pow hfw_in 2) (inR1_mul hβ_in hfw_in)) = w ^ 2 - betaR1 2 * w := by
        rw [hw_mk, hβ_mk, ← mkR1_pow, ← mkR1_mul, r1_char2_sub, ← mkR1_add, mkR1_eq_iff]
        intro q _
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_add]
        have h2z : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
          rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero b)).symm]
        exact h2z _ _
      rw [← hneg_eq, hc_mk, mkR1_eq_iff] at hw
      exact hw
    obtain ⟨M₀, hM₀⟩ := asOp_telescoping_ray_sum 2 hfw_in htrunc (δ0 := (3 : ℚ) / 4) (by norm_num)
    have hsum0 := hM₀ (max M₀ N) (le_max_left _ _)
    have hcoeff_k : ∀ k : ℕ, cH.coeff (1 - ((3 : ℚ) / 4) / ((2 : ℕ) : ℚ) ^ k) =
        if k = N - 1 then 1 else 0 := by
      intro k
      simp only [Nat.cast_ofNat]
      dsimp only [cH]
      rw [HahnSeries.coeff_add, tQ, HahnSeries.coeff_single, HahnSeries.coeff_single]
      have hne0 : (1 : ℚ) - (3 / 4) / (2 : ℚ) ^ k ≠ 0 := by
        have h1le : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
        have hle : (3 : ℚ) / 4 / (2 : ℚ) ^ k ≤ 3 / 4 := div_le_self (by norm_num) h1le
        linarith
      rw [ite_eq_right hne0, zero_add]
      have hiff : (1 : ℚ) - (3 / 4) / (2 : ℚ) ^ k = 1 - 3 / (2 : ℚ) ^ (N + 1) ↔ k = N - 1 := by
        have hpow_lhs : (3 : ℚ) / 4 / (2 : ℚ) ^ k = 3 / (2 : ℚ) ^ (k + 2) := by
          rw [pow_add]; norm_num; ring
        rw [hpow_lhs]; constructor
        · intro hEq
          have h1 : (3 : ℚ) / (2 : ℚ) ^ (k + 2) = 3 / (2 : ℚ) ^ (N + 1) := by linarith
          have h2 : (2 : ℚ) ^ (k + 2) = (2 : ℚ) ^ (N + 1) := by field_simp at h1; linarith
          have h3 := pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) h2
          omega
        · intro hk; rw [show k + 2 = N + 1 by omega]
      by_cases hk : k = N - 1
      · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
      · rw [ite_eq_right (fun hc => hk (hiff.mp hc)), ite_eq_right hk]
    rw [Finset.sum_congr rfl fun k _ => hcoeff_k k] at hsum0
    rw [Finset.sum_eq_single (N - 1)] at hsum0
    · simp at hsum0
    · intro k _ hk; rw [ite_eq_right hk]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by omega : N - 1 < N) (le_max_right M₀ N))) hnot
  -- Clause 5: `¬ EnRel 2 (RCrit 2) (pullbackSeqRCrit N)` via `En_RCrit_iff_R1` + `r1_not_EnRel2_of_t12_pert`!
  have hnotEn : ¬ EnRel 2 (RCrit 2) (pullbackSeqRCrit N) := by
    unfold pullbackSeqRCrit
    rw [En_RCrit_iff_R1 2 le_rfl hpb_r1_inv]
    unfold pullbackSeqR1
    apply r1_not_EnRel2_of_t12_pert
    have hle : (2 : ℚ) / 3 ≤ 1 - 3 / (2 : ℚ) ^ (N + 2) := by
      have : (3 : ℚ) / (2 : ℚ) ^ (N + 2) ≤ 3 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    exact r1ValGe_mono 2 hle (r1ValGe_of_monom 2 _ _ _)
  exact ⟨hpb_rcrit_inv, hdvd, hne, hnotsplit, hnotEn⟩

/-- **HEADLINE THEOREM 5E (Explicit 2-Tuple EF Back-and-Forth Matching Between `RCritUltra 2` and `R1Ultra 2`):**
The explicit 2-tuple `(uPow2 1, diagUltra 2 (t^{1/2})) ∈ (R1Ultra 2)^2` (whose first coordinate is a
split `ℤ`-chain element `u_0^{1/2}` and whose second coordinate is an `IInf`-close non-split neighbor)
realizes the **EXACT SAME** 2-tuple algebraic/model-theoretic type as the explicit 2-tuple
`(diagRCritUltra 2 (toRCrit 2 0 t^{1/2}), [N ↦ pullbackSeqRCrit (N + 2)]) ∈ (RCritUltra 2)^2`:
1. Both coordinates are `IsInvPElem 2`;
2. First coordinate lies on a full `ℤ`-indexed `CritStep2Rel`-chain;
3. Second coordinate is non-split (`¬ SplitIsInv2`);
4. Their difference lies in `IInf \ {0}` (`IInfUltra 2` vs `IInfRCritUltra 2`);
5. Both coordinates fail `EnRel 2`! -/
theorem RCritUltra_matches_R1Ultra_IInf_2tuple_type :
    let t12 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
    let aR : R1Ultra 2 := rcritToUltraPow2 (toRCrit 2 0 t12)
    let bR : R1Ultra 2 := diagUltra 2 t12
    let aC : RCritUltra 2 := diagRCritUltra 2 (toRCrit 2 0 t12)
    let bC : RCritUltra 2 := (fun N : ℕ => pullbackSeqRCrit (N + 2) : RCritUltra 2)
    -- (A) R1Ultra 2 realization:
    (IsInvPElem 2 (R1Ultra 2) aR ∧ IsInvPElem 2 (R1Ultra 2) bR ∧
     (∃ ch : ℤ → R1Ultra 2, ch 0 = aR ∧
        (∀ m, IsInvPElem 2 (R1Ultra 2) (ch m)) ∧
        (∀ m, CritStep2Rel (R1Ultra 2) (ch m) (ch (m + 1)))) ∧
     ¬ SplitIsInv2 (R1Ultra 2) bR ∧
     aR - bR ∈ IInfUltra 2 ∧ aR ≠ bR ∧
     ¬ EnRel 2 (R1Ultra 2) aR ∧ ¬ EnRel 2 (R1Ultra 2) bR) ∧
    -- (B) RCritUltra 2 exact matching realization:
    (IsInvPElem 2 (RCritUltra 2) aC ∧ IsInvPElem 2 (RCritUltra 2) bC ∧
     (∃ ch : ℤ → RCritUltra 2, ch 0 = aC ∧
        (∀ m, IsInvPElem 2 (RCritUltra 2) (ch m)) ∧
        (∀ m, CritStep2Rel (RCritUltra 2) (ch m) (ch (m + 1)))) ∧
     ¬ SplitIsInv2 (RCritUltra 2) bC ∧
     aC - bC ∈ IInfRCritUltra 2 ∧ aC ≠ bC ∧
     ¬ EnRel 2 (RCritUltra 2) aC ∧ ¬ EnRel 2 (RCritUltra 2) bC) := by
  dsimp only
  set t12 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  have ht12_eq_empty : dyadicFixedPt ∅ (fun _ h => (Finset.notMem_empty _ h).elim) = t12 := by
    unfold dyadicFixedPt dyadicW; simp [t12]
  have ht12_inv : IsInvPElem 2 (R1Quot 2) t12 := by
    have h := dyadicFixedPt_isInv2 ∅ (fun _ h => (Finset.notMem_empty _ h).elim)
    rwa [ht12_eq_empty] at h
  have ht12_notsplit : ¬ SplitIsInv2 (R1Quot 2) t12 := by
    have h := dyadicFixedPt_not_split ∅ (fun _ h => (Finset.notMem_empty _ h).elim)
    rwa [ht12_eq_empty] at h
  have ht12_fix : asExtEmbed 2 t12 = critStep2 t12 := by
    have h := asExtEmbed_dyadicFixedPt_eq_critStep2 ∅ (fun _ h => (Finset.notMem_empty _ h).elim)
    rwa [ht12_eq_empty] at h
  have ht12_iter_inv : ∀ k, IsInvPElem 2 (R1Quot 2) (asExtIter 2 k t12) := by
    intro k; induction k with
    | zero => exact ht12_inv
    | succ k ih => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ih
  have ht12_notEn : ¬ EnRel 2 (R1Quot 2) t12 := by
    have h := r1_not_EnRel2_of_t12_pert (r := 0) (r1ValGe_zero 2 _)
    simpa only [add_zero] using h
  have ht12_iter_notEn : ∀ k, ¬ EnRel 2 (R1Quot 2) (asExtIter 2 k t12) := by
    intro k; induction k with
    | zero => exact ht12_notEn
    | succ k ih => rw [asExtIter_succ, En_asExtEmbed_iff 2 le_rfl (ht12_iter_inv k)]; exact ih
  -- Helper: `IsInvPElem 2` on `R1Ultra 2` / `RCritUltra 2` from coordinatewise `IsInvPElem 2`!
  have hultra_r1_inv : ∀ f : ℕ → R1Quot 2, (∀ n, IsInvPElem 2 (R1Quot 2) (f n)) →
      IsInvPElem 2 (R1Ultra 2) (f : R1Ultra 2) := by
    intro f hf
    refine ⟨fun h0 => ?_, Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => (hf n).2.1), ?_⟩
    · obtain ⟨n, hn⟩ := (Filter.Germ.coe_eq.mp h0).exists; exact (hf n).1 hn
    · intro y hy
      obtain ⟨fy, rfl⟩ := Quotient.exists_rep y
      have hev := Filter.Germ.coe_eq.mp hy
      have hdiv : ∀ n, (fy n) ^ 2 = 0 → ∃ q, fy n = f n * q := fun n h => (hf n).2.2 (fy n) h
      classical
      let qSeq : ℕ → R1Quot 2 := fun n => if h : (fy n) ^ 2 = 0 then Classical.choose (hdiv n h) else 0
      refine ⟨(qSeq : R1Ultra 2), Filter.Germ.coe_eq.mpr (hev.mono fun n hn => ?_)⟩
      have hn' : (fy n) ^ 2 = 0 := hn
      dsimp only [qSeq]; rw [dite_eq_left hn']; exact Classical.choose_spec (hdiv n hn')
  have hultra_rcrit_inv : ∀ f : ℕ → RCrit 2, (∀ n, IsInvPElem 2 (RCrit 2) (f n)) →
      IsInvPElem 2 (RCritUltra 2) (f : RCritUltra 2) := by
    intro f hf
    refine ⟨fun h0 => ?_, Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => (hf n).2.1), ?_⟩
    · obtain ⟨n, hn⟩ := (Filter.Germ.coe_eq.mp h0).exists; exact (hf n).1 hn
    · intro y hy
      obtain ⟨fy, rfl⟩ := Quotient.exists_rep y
      have hev := Filter.Germ.coe_eq.mp hy
      have hdiv : ∀ n, (fy n) ^ 2 = 0 → ∃ q, fy n = f n * q := fun n h => (hf n).2.2 (fy n) h
      classical
      let qSeq : ℕ → RCrit 2 := fun n => if h : (fy n) ^ 2 = 0 then Classical.choose (hdiv n h) else 0
      refine ⟨(qSeq : RCritUltra 2), Filter.Germ.coe_eq.mpr (hev.mono fun n hn => ?_)⟩
      have hn' : (fy n) ^ 2 = 0 := hn
      dsimp only [qSeq]; rw [dite_eq_left hn']; exact Classical.choose_spec (hdiv n hn')
  -- Build the `ℤ`-chain of `toRCrit 2 0 t12` inside `RCrit 2`:
  let ch0 (m : ℤ) : RCrit 2 :=
    if 0 ≤ m then toRCrit 2 0 (asExtIter 2 m.toNat t12) else toRCrit 2 (-m).toNat t12
  have hch0_shift : ∀ (m : ℤ) (N : ℕ), (-m ≤ (N : ℤ)) →
      ch0 m = toRCrit 2 N (asExtIter 2 (N + m).toNat t12) := by
    intro m N hN; dsimp only [ch0]; split_ifs with hm
    · change mkRCrit 2 0 _ = mkRCrit 2 N _; rw [mkRCrit_eq_iff]
      refine ⟨N, Nat.zero_le N, le_rfl, ?_⟩
      simp only [Nat.sub_zero, Nat.sub_self, asExtIter_zero]
      rw [← asExtIter_add]; exact congrArg (fun k => asExtIter 2 k t12) (by omega)
    · change mkRCrit 2 (-m).toNat _ = mkRCrit 2 N _; rw [mkRCrit_eq_iff]
      refine ⟨N, by omega, le_rfl, ?_⟩
      simp only [Nat.sub_self, asExtIter_zero]
      exact congrArg (fun k => asExtIter 2 k t12) (by omega)
  have hch0_inv : ∀ m : ℤ, IsInvPElem 2 (RCrit 2) (ch0 m) := by
    intro m
    let N := m.natAbs
    rw [hch0_shift m N (by omega)]
    have hu := ht12_iter_inv (N + m).toNat
    refine ⟨fun h0 => hu.1 (toRCrit_injective 2 N (by rw [map_zero]; exact h0)),
      by rw [← map_pow, hu.2.1, map_zero], ?_⟩
    intro y hy
    obtain ⟨n, v, rfl⟩ := exists_toRCrit 2 y
    let K := max N n
    have h1 : toRCrit 2 N (asExtIter 2 (N + m).toNat t12) = toRCrit 2 K (asExtIter 2 (K - N) (asExtIter 2 (N + m).toNat t12)) := by
      change mkRCrit 2 N _ = mkRCrit 2 K _; rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have h2 : toRCrit 2 n v = toRCrit 2 K (asExtIter 2 (K - n) v) := by
      change mkRCrit 2 n _ = mkRCrit 2 K _; rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [h2] at hy; rw [h1, h2, toRCrit_preserves_dvd]
    have hv0 : (asExtIter 2 (K - n) v) ^ 2 = 0 := toRCrit_injective 2 K (by rw [map_pow, hy, map_zero])
    rw [← asExtIter_add]; exact (ht12_iter_inv _).2.2 _ hv0
  have hch0_step : ∀ m : ℤ, CritStep2Rel (RCrit 2) (ch0 m) (ch0 (m + 1)) := by
    intro m
    let N := m.natAbs + 1
    rw [hch0_shift m N (by omega), hch0_shift (m + 1) N (by omega)]
    have hidx : (N + (m + 1)).toNat = (N + m).toNat + 1 := by omega
    rw [hidx, asExtIter_succ]
    have hcomm : ∀ k, asExtEmbed 2 (asExtIter 2 k t12) = critStep2 (asExtIter 2 k t12) := by
      intro k; induction k with
      | zero => exact ht12_fix
      | succ j ih => rw [asExtIter_succ, ih, asExtEmbed_critStep2 (ht12_iter_inv j), ← ih]
    rw [hcomm]
    obtain ⟨s, hs, hT⟩ := (critStep2_iff_rel (ht12_iter_inv _)).mpr rfl
    exact ⟨toRCrit 2 N s, by rw [← map_pow, hs], by rw [← map_one (toRCrit 2 N), ← map_add, ← map_mul, hT]⟩
  constructor
  · -- Part (A): R1Ultra 2
    refine ⟨?_, ?_, ?_, ?_, (rcritToUltraPow2_t12_diff_mem_IInfUltra).1, (rcritToUltraPow2_t12_diff_mem_IInfUltra).2, ?_, ?_⟩
    · exact hultra_r1_inv _ fun m => by simp only [Nat.zero_le, ite_true, Nat.sub_zero]; exact ht12_iter_inv (2 ^ m)
    · exact hultra_r1_inv _ fun _ => ht12_inv
    · refine ⟨fun m => rcritToUltraPow2 (ch0 m), by dsimp only [ch0]; simp [asExtIter_zero], ?_, ?_⟩
      · intro m; dsimp only
        let N := m.natAbs
        rw [hch0_shift m N (by omega), rcritToUltraPow2_toRCrit]
        have hch_eq : ((fun k => if N ≤ 2 ^ k then asExtIter 2 (2 ^ k - N) (asExtIter 2 (N + m).toNat t12) else 0) : R1Ultra 2) =
            ((fun k => asExtIter 2 (2 ^ k - N + (N + m).toNat) t12) : R1Ultra 2) := by
          apply Filter.Germ.coe_eq.mpr
          filter_upwards [eventually_ge_omegaUltra N] with k hk
          have hpow : N ≤ 2 ^ k := le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self)
          simp only [hpow, ite_true, ← asExtIter_add]
        rw [hch_eq]
        exact hultra_r1_inv _ fun k => ht12_iter_inv _
      · intro m; dsimp only
        obtain ⟨s, hs, hT⟩ := hch0_step m
        exact ⟨rcritToUltraPow2 s, by rw [← map_pow, hs],
          by rw [← map_one rcritToUltraPow2, ← map_add, ← map_mul, hT]⟩
    · rintro ⟨_, z, hz⟩
      obtain ⟨fz, rfl⟩ := Quotient.exists_rep z
      obtain ⟨k, hk⟩ := (Filter.Germ.coe_eq.mp hz).exists
      exact ht12_notsplit ⟨ht12_inv, fz k, hk⟩
    · rintro ⟨U, hU⟩
      obtain ⟨fU, rfl⟩ := Quotient.exists_rep U
      obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp hU).exists
      simp only [Nat.zero_le, ite_true, Nat.sub_zero] at hm
      exact ht12_iter_notEn (2 ^ m) ⟨fU m, hm⟩
    · rintro ⟨U, hU⟩
      obtain ⟨fU, rfl⟩ := Quotient.exists_rep U
      obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp hU).exists
      exact ht12_notEn ⟨fU m, hm⟩
  · -- Part (B): RCritUltra 2
    have hseq := fun N : ℕ => RCrit_finite_precision_IInf_pullback_seq (N + 2) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hultra_rcrit_inv _ fun _ => by simpa [ch0, asExtIter_zero] using hch0_inv 0
    · exact hultra_rcrit_inv _ fun N => (hseq N).1
    · refine ⟨fun m => diagRCritUltra 2 (ch0 m), by dsimp only [ch0]; simp [asExtIter_zero], ?_, ?_⟩
      · intro m; exact hultra_rcrit_inv _ fun _ => hch0_inv m
      · intro m; dsimp only
        obtain ⟨s, hs, hT⟩ := hch0_step m
        exact ⟨diagRCritUltra 2 s, by rw [← map_pow, hs],
          by rw [← map_one (diagRCritUltra 2), ← map_add, ← map_mul, hT]⟩
    · rintro ⟨_, z, hz⟩
      obtain ⟨fz, rfl⟩ := Quotient.exists_rep z
      obtain ⟨N, hN⟩ := (Filter.Germ.coe_eq.mp hz).exists
      exact (hseq N).2.2.2.1 ⟨(hseq N).1, fz N, hN⟩
    · -- `aC - bC ∈ IInfRCritUltra 2`!
      intro n
      have hdvd_N : ∀ N : ℕ, n ≤ N → topEndRCrit 2 (n + 1) ∣ (toRCrit 2 0 t12 - pullbackSeqRCrit (N + 2)) := by
        intro N hNn
        have h1 : topEndRCrit 2 (N + 2) ∣ (pullbackSeqRCrit (N + 2) - toRCrit 2 0 t12) := (hseq N).2.1
        have hstep : topEndRCrit 2 (n + 1) ∣ topEndRCrit 2 (N + 2) := by
          unfold topEndRCrit; rw [toRCrit_preserves_dvd]
          refine ⟨monomR1 2 (1 / (2 : ℚ) ^ (n + 1) - 1 / (2 : ℚ) ^ (N + 2))
            (by
              have hpow : (2 : ℚ) ^ (n + 1) ≤ (2 : ℚ) ^ (N + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
              have := one_div_le_one_div_of_le (by positivity) hpow; linarith)
            (isZInvP_sub (isZInvP_inv_pow_w10 2 (n + 1)) (isZInvP_inv_pow_w10 2 (N + 2))), ?_⟩
          unfold topEndR1 monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
          rw [HahnSeries.single_mul_single, one_mul]; simp only [Nat.cast_ofNat]; ring_nf
        have hsym : toRCrit 2 0 t12 - pullbackSeqRCrit (N + 2) = pullbackSeqRCrit (N + 2) - toRCrit 2 0 t12 := by
          rw [rcrit_char2_sub, rcrit_char2_sub, add_comm]
        rw [hsym]; exact dvd_trans hstep h1
      classical
      let qSeq : ℕ → RCrit 2 := fun N => if h : n ≤ N then Classical.choose (hdvd_N N h) else 0
      refine ⟨(qSeq : RCritUltra 2), Filter.Germ.coe_eq.mpr ((eventually_ge_omegaUltra n).mono fun N hNn => ?_)⟩
      dsimp only [qSeq]; rw [dite_eq_left hNn]; exact Classical.choose_spec (hdvd_N N hNn)
    · intro hEq
      obtain ⟨N, hN⟩ := (Filter.Germ.coe_eq.mp hEq).exists
      exact (hseq N).2.2.1 hN.symm
    · rintro ⟨U, hU⟩
      obtain ⟨fU, rfl⟩ := Quotient.exists_rep U
      obtain ⟨N, hN⟩ := (Filter.Germ.coe_eq.mp hU).exists
      exact ht12_notEn ((En_RCrit_iff_R1 2 le_rfl ht12_inv).mp ⟨fU N, hN⟩)
    · rintro ⟨U, hU⟩
      obtain ⟨fU, rfl⟩ := Quotient.exists_rep U
      obtain ⟨N, hN⟩ := (Filter.Germ.coe_eq.mp hU).exists
      exact (hseq N).2.2.2.2 ⟨fU N, hN⟩

/-- Exact finite `CritStep2Rel`-depth `d` predicate on a commutative ring `R`:
`x` is the endpoint of a `d`-step `CritStep2Rel`-chain starting at a non-split `IsInvPElem 2` element. -/
def ExactCritDepth2 (R : Type*) [CommRing R] (d : ℕ) (x : R) : Prop :=
  ∃ ch : Fin (d + 1) → R,
    ch (Fin.last d) = x ∧
    ¬ SplitIsInv2 R (ch 0) ∧
    (∀ i, IsInvPElem 2 R (ch i)) ∧
    (∀ (i : ℕ) (hi : i < d), CritStep2Rel R (ch ⟨i, by omega⟩) (ch ⟨i + 1, by omega⟩))

/-- **HEADLINE THEOREM 5F (1-Tuple `(T-depth, E_2)` Type-Spectrum Match Between `RCritUltra 2` and `R1Ultra 2`):**
BOTH `R1Ultra 2` AND `RCritUltra 2` realize:
1. Every finite `CritStep2Rel`-depth `d : ℕ` (`ExactCritDepth2 _ d`);
2. Both `(ExactCritDepth2 _ 0 ∧ EnRel 2)` (via `alpha0R1 2`) AND `(ExactCritDepth2 _ 0 ∧ ¬ EnRel 2)` (via `pullbackSeqR1 2`);
3. Full `ℤ`-indexed `CritStep2Rel`-chains with `¬ EnRel 2`! -/
theorem RCritUltra_R1Ultra_isInv2_type_spectrum_match :
    -- (1) Every finite T-depth d ∈ ℕ realized in BOTH ultrapowers:
    (∀ d : ℕ, (∃ x : R1Ultra 2, ExactCritDepth2 (R1Ultra 2) d x) ∧
              (∃ x : RCritUltra 2, ExactCritDepth2 (RCritUltra 2) d x)) ∧
    -- (2) Depth-0 paired with BOTH `EnRel 2` AND `¬ EnRel 2` in BOTH ultrapowers:
    ((∃ x : R1Ultra 2, ExactCritDepth2 (R1Ultra 2) 0 x ∧ EnRel 2 (R1Ultra 2) x) ∧
     (∃ x : R1Ultra 2, ExactCritDepth2 (R1Ultra 2) 0 x ∧ ¬ EnRel 2 (R1Ultra 2) x) ∧
     (∃ x : RCritUltra 2, ExactCritDepth2 (RCritUltra 2) 0 x ∧ EnRel 2 (RCritUltra 2) x) ∧
     (∃ x : RCritUltra 2, ExactCritDepth2 (RCritUltra 2) 0 x ∧ ¬ EnRel 2 (RCritUltra 2) x)) ∧
    -- (3) Infinite ℤ-chain depth paired with `¬ EnRel 2` in BOTH ultrapowers:
    ((∃ ch : ℤ → R1Ultra 2, (∀ m, IsInvPElem 2 (R1Ultra 2) (ch m)) ∧
        (∀ m, CritStep2Rel (R1Ultra 2) (ch m) (ch (m + 1))) ∧ ¬ EnRel 2 (R1Ultra 2) (ch 0)) ∧
     (∃ ch : ℤ → RCritUltra 2, (∀ m, IsInvPElem 2 (RCritUltra 2) (ch m)) ∧
        (∀ m, CritStep2Rel (RCritUltra 2) (ch m) (ch (m + 1))) ∧ ¬ EnRel 2 (RCritUltra 2) (ch 0))) := by
  -- Pre-verify `alpha0R1 2` is `IsInvPElem 2`, `¬ SplitIsInv2` in `RCrit 2` (hence `R1Quot 2`), AND `EnRel 2`!
  set α0 : R1Quot 2 := alpha0R1 2
  set t12 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  set t18 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w10 2 3)
  have hα0_eq : α0 = t12 * invOneAddMonom 2 3 := by
    dsimp only [α0, t12]; unfold alpha0R1 phiNWitnessR1; congr 1
  have ht12_inv : IsInvPElem 2 (R1Quot 2) t12 := by
    have h := monomR1_invP_isInvPElem 2
    have heq : monomR1 2 (1 / ((2 : ℕ) : ℚ)) (by positivity) (isZInvP_invP_w10 2) = t12 := by
      dsimp only [t12]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    rwa [heq] at h
  have hα0_inv_r1 : IsInvPElem 2 (R1Quot 2) α0 :=
    hα0_eq ▸ r1_isInvPElem_mul_unit 2 ht12_inv (isUnit_iff_exists_inv.mpr ⟨1 + t18, invOneAddMonom_mul_two 3⟩)
  have hα0_notsplit_rcrit : ¬ SplitIsInv2 (RCrit 2) (toRCrit 2 0 α0) := by
    rintro ⟨_, z, hz⟩
    exact RCrit_alpha0_not_split 2 ⟨z, by simpa [pow_one] using hz⟩
  have hα0_notsplit_r1 : ¬ SplitIsInv2 (R1Quot 2) α0 := by
    rintro ⟨_, z, hz⟩
    exact hα0_notsplit_rcrit ⟨⟨fun h0 => hα0_inv_r1.1 (toRCrit_injective 2 0 (by rw [map_zero]; exact h0)),
        by rw [← map_pow, hα0_inv_r1.2.1, map_zero], fun y hy => by
          obtain ⟨m, v, rfl⟩ := exists_toRCrit 2 y
          have h1 : toRCrit 2 0 α0 = toRCrit 2 m (asExtIter 2 m α0) := by
            change mkRCrit 2 0 _ = mkRCrit 2 m _; rw [mkRCrit_eq_iff]; exact ⟨m, Nat.zero_le m, le_rfl, by simp [asExtIter_zero]⟩
          rw [h1, toRCrit_preserves_dvd]
          have hv0 : v ^ 2 = 0 := toRCrit_injective 2 m (by rw [map_pow, hy, map_zero])
          have hinvK : IsInvPElem 2 (R1Quot 2) (asExtIter 2 m α0) := by
            clear hy hv0 h1; induction m with
            | zero => exact hα0_inv_r1
            | succ k ih => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ih
          exact hinvK.2.2 v hv0⟩,
      toRCrit 2 0 z, by rw [← map_pow, ← map_mul, ← map_sub, hz, map_one]⟩
  have hα0_En_r1 : EnRel 2 (R1Quot 2) α0 := by
    refine ⟨t18, ?_⟩
    rw [show (2 : ℕ) ^ 2 = 4 by rfl]
    have ht18_4 : t18 ^ 4 = t12 := by
      dsimp only [t18, t12]; rw [monomR1_pow_w10]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    rw [ht18_4, hα0_eq, mul_assoc, invOneAddMonom_mul_two 3, mul_one]
  -- Helper: lift any `IsInvPElem 2` from `R1Quot 2` to `RCrit 2` and to ultrapowers!
  have htoRCrit_inv : ∀ u : R1Quot 2, IsInvPElem 2 (R1Quot 2) u → IsInvPElem 2 (RCrit 2) (toRCrit 2 0 u) := by
    intro u hu
    refine ⟨fun h0 => hu.1 (toRCrit_injective 2 0 (by rw [map_zero]; exact h0)),
      by rw [← map_pow, hu.2.1, map_zero], fun y hy => ?_⟩
    obtain ⟨m, v, rfl⟩ := exists_toRCrit 2 y
    have h1 : toRCrit 2 0 u = toRCrit 2 m (asExtIter 2 m u) := by
      change mkRCrit 2 0 _ = mkRCrit 2 m _; rw [mkRCrit_eq_iff]; exact ⟨m, Nat.zero_le m, le_rfl, by simp [asExtIter_zero]⟩
    rw [h1, toRCrit_preserves_dvd]
    have hv0 : v ^ 2 = 0 := toRCrit_injective 2 m (by rw [map_pow, hy, map_zero])
    have hinvK : IsInvPElem 2 (R1Quot 2) (asExtIter 2 m u) := by
      clear hy hv0 h1; induction m with
      | zero => exact hu
      | succ k ih => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ih
    exact hinvK.2.2 v hv0
  have hdiagR_inv : ∀ u : R1Quot 2, IsInvPElem 2 (R1Quot 2) u → IsInvPElem 2 (R1Ultra 2) (diagUltra 2 u) := by
    intro u hu
    refine ⟨fun h0 => hu.1 (by obtain ⟨_, h⟩ := (Filter.Germ.coe_eq.mp h0).exists; exact h),
      by rw [← map_pow, hu.2.1, map_zero], fun y hy => ?_⟩
    obtain ⟨fy, rfl⟩ := Quotient.exists_rep y
    have hev := Filter.Germ.coe_eq.mp hy
    classical
    let qSeq : ℕ → R1Quot 2 := fun n => if h : (fy n) ^ 2 = 0 then Classical.choose (hu.2.2 (fy n) h) else 0
    refine ⟨(qSeq : R1Ultra 2), Filter.Germ.coe_eq.mpr (hev.mono fun n hn => ?_)⟩
    have hn' : (fy n) ^ 2 = 0 := hn
    dsimp only [qSeq]; rw [dite_eq_left hn']; exact Classical.choose_spec (hu.2.2 (fy n) hn')
  have hdiagC_inv : ∀ u : RCrit 2, IsInvPElem 2 (RCrit 2) u → IsInvPElem 2 (RCritUltra 2) (diagRCritUltra 2 u) := by
    intro u hu
    refine ⟨fun h0 => hu.1 (by obtain ⟨_, h⟩ := (Filter.Germ.coe_eq.mp h0).exists; exact h),
      by rw [← map_pow, hu.2.1, map_zero], fun y hy => ?_⟩
    obtain ⟨fy, rfl⟩ := Quotient.exists_rep y
    have hev := Filter.Germ.coe_eq.mp hy
    classical
    let qSeq : ℕ → RCrit 2 := fun n => if h : (fy n) ^ 2 = 0 then Classical.choose (hu.2.2 (fy n) h) else 0
    refine ⟨(qSeq : RCritUltra 2), Filter.Germ.coe_eq.mpr (hev.mono fun n hn => ?_)⟩
    have hn' : (fy n) ^ 2 = 0 := hn
    dsimp only [qSeq]; rw [dite_eq_left hn']; exact Classical.choose_spec (hu.2.2 (fy n) hn')
  have hcrit_iter_inv : ∀ k, IsInvPElem 2 (R1Quot 2) ((critStep2)^[k] α0) := by
    intro k; induction k with
    | zero => exact hα0_inv_r1
    | succ k ih => rw [Function.iterate_succ_apply']; exact critStep2_isInv2 ih
  have hcrit_iter_step : ∀ k, CritStep2Rel (R1Quot 2) ((critStep2)^[k] α0) ((critStep2)^[k + 1] α0) := by
    intro k; rw [Function.iterate_succ_apply']; exact (critStep2_iff_rel (hcrit_iter_inv k)).mpr rfl
  have hα0_notsplit_r1U : ¬ SplitIsInv2 (R1Ultra 2) (diagUltra 2 α0) := by
    rintro ⟨_, z, hz⟩; obtain ⟨fz, rfl⟩ := Quotient.exists_rep z
    obtain ⟨n, hn⟩ := (Filter.Germ.coe_eq.mp hz).exists; exact hα0_notsplit_r1 ⟨hα0_inv_r1, fz n, hn⟩
  have hα0_notsplit_rcU : ¬ SplitIsInv2 (RCritUltra 2) (diagRCritUltra 2 (toRCrit 2 0 α0)) := by
    rintro ⟨_, z, hz⟩; obtain ⟨fz, rfl⟩ := Quotient.exists_rep z
    obtain ⟨n, hn⟩ := (Filter.Germ.coe_eq.mp hz).exists
    exact hα0_notsplit_rcrit ⟨htoRCrit_inv α0 hα0_inv_r1, fz n, hn⟩
  obtain ⟨⟨_, hbR_inv, ⟨chR, hchR0, hchR_inv, hchR_step⟩, hbR_ns, _, _, haR_nEn, hbR_nEn⟩,
          ⟨_, hbC_inv, ⟨chC, hchC0, hchC_inv, hchC_step⟩, hbC_ns, _, _, haC_nEn, hbC_nEn⟩⟩ :=
    RCritUltra_matches_R1Ultra_IInf_2tuple_type
  refine ⟨?_, ?_, ?_⟩
  · intro d; constructor
    · refine ⟨diagUltra 2 ((critStep2)^[d] α0),
        fun i => diagUltra 2 ((critStep2)^[i.1] α0), rfl, hα0_notsplit_r1U,
        fun i => hdiagR_inv _ (hcrit_iter_inv i.1), fun i _ => ?_⟩
      obtain ⟨s, hs, hT⟩ := hcrit_iter_step i
      refine ⟨diagUltra 2 s, ?_, ?_⟩
      · dsimp only; rw [← map_pow, hs]
      · dsimp only; rw [← map_one (diagUltra 2), ← map_add, ← map_mul, hT]
    · refine ⟨diagRCritUltra 2 (toRCrit 2 0 ((critStep2)^[d] α0)),
        fun i => diagRCritUltra 2 (toRCrit 2 0 ((critStep2)^[i.1] α0)), rfl, hα0_notsplit_rcU,
        fun i => hdiagC_inv _ (htoRCrit_inv _ (hcrit_iter_inv i.1)), fun i _ => ?_⟩
      obtain ⟨s, hs, hT⟩ := hcrit_iter_step i
      refine ⟨diagRCritUltra 2 (toRCrit 2 0 s), ?_, ?_⟩
      · dsimp only; rw [← map_pow, ← map_pow, hs]
      · dsimp only; rw [← map_one (diagRCritUltra 2), ← map_add, ← map_mul,
          ← map_one (toRCrit 2 0), ← map_add, ← map_mul, hT]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨diagUltra 2 α0, ⟨fun _ => diagUltra 2 α0, rfl, hα0_notsplit_r1U,
        fun _ => hdiagR_inv α0 hα0_inv_r1, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, ?_⟩
      obtain ⟨U, hU⟩ := hα0_En_r1
      exact ⟨diagUltra 2 U, by rw [← map_pow, hU, map_mul, map_add, map_one]⟩
    · exact ⟨diagUltra 2 t12, ⟨fun _ => diagUltra 2 t12, rfl, hbR_ns,
        fun _ => hbR_inv, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, hbR_nEn⟩
    · refine ⟨diagRCritUltra 2 (toRCrit 2 0 α0), ⟨fun _ => diagRCritUltra 2 (toRCrit 2 0 α0), rfl,
        hα0_notsplit_rcU, fun _ => hdiagC_inv _ (htoRCrit_inv α0 hα0_inv_r1),
        fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, ?_⟩
      obtain ⟨U, hU⟩ := hα0_En_r1
      exact ⟨diagRCritUltra 2 (toRCrit 2 0 U),
        by rw [← map_pow, ← map_pow, hU]; simp only [map_mul, map_add, map_one]⟩
    · exact ⟨(fun N : ℕ => pullbackSeqRCrit (N + 2) : RCritUltra 2),
        ⟨fun _ => (fun N : ℕ => pullbackSeqRCrit (N + 2) : RCritUltra 2), rfl, hbC_ns,
        fun _ => hbC_inv, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, hbC_nEn⟩
  · exact ⟨⟨chR, hchR_inv, hchR_step, hchR0.symm ▸ haR_nEn⟩,
           ⟨chC, hchC_inv, hchC_step, hchC0.symm ▸ haC_nEn⟩⟩

end PowerOfPUltraAndEFMatch

end MVLean.Research.LaurentDecidability.W10RCritEFGame
