import MVLean.Research.LaurentDecidability.W10RCritEFGame
import MVLean.Research.LaurentDecidability.W10R1MultiOpCRT

/-!
# Wave 11 Pod 3 (`w11-rcrit-equiv-attack` — Mini-North-Star 3 / Frontier A):
# All-Prime `tauP` Galois Descent & Global `TameEnPred` Reflection, Reverse `L_wild`-Embedding
# `psiUltra p : R1Quot p ↪ RCritUltra p`, All-Prime `Σ_1(L_wild)` (= `Σ_2`/`Π_2`) Equivalence,
# Complete `E_{3,5}` / `W_2` / `p = 3` Bilinear & Critical `U^9 = a^2(1+U^4)` Analysis,
# All-Prime Vertical Tower Match, Arbitrary-`α` `H_α + I_∞ = R*`, & `R* / I_∞` Self-Similarity

This module attacks Mini-North-Star 3 (`RCrit p ≡? R1Quot p`) across ALL primes `p ≥ 2` in 4 sections:

1. **Section 1 — All-Prime Order-`p` Galois Automorphism `tauP p` & Global `TameEnPred` Reflection:**
   - Universal endomorphism constructor `mkR1Endo` from any compatible `p^n`-th root tower in `R1Quot p`.
   - `tauP p : R1Quot p →+* R1Quot p` (`t^{1/p^n} ↦ t^{1/p^n}(1 + t^{1/p^n})^{-1}`), exact order `p`
     (`tauP_iterate_prime`, `tauPEquiv p : R1Quot p ≃+* R1Quot p`), `tauP_comp_asExtEmbed`.
   - Sharp `p = 2` vs. odd-`p` Galois asymmetry (`tauP_tInvP_asymmetry`).
   - Parameterized All-Prime Descent Theorem (`tauP_fix_mod_pow_descent`): for ALL primes `p ≥ 2`
     and ALL `d ≥ 1`, `R1ValGe p (1 / p ^ d) (tauP p x - x) → ∃ y, R1ValGe p (1 / p ^ (d + 1)) (x - asExtEmbed p y)`.
   - **Global All-Prime, All-`n ≥ 2`, Arbitrary-`a` `TameEnPred` Reflection** (`TameEnPred_asExtEmbed_iff`,
     `TameEnPred_RCrit_iff_R1`), simultaneously closing the explicit open remainders of BOTH
     `W10RCritEFGame` and `W10R1MultiOpCRT`.

2. **Section 2 — All-Prime Reverse `L_wild`-Embedding `psiUltra p : R1Quot p →+* RCritUltra p` &
   All-Prime `Σ_1(L_wild)` / `Π_1(L_wild)` (`Σ_2`–`Π_2`) Equivalence:**
   - Herbrand-window perturbation `psiMap p m : R1Quot p →+* R1Quot p` sending
     `t^{1/p^N} ↦ t^{1/p^N}(1 + t^{(1 - (p*(m+1)+1)/p^{m+3})/p^N})`.
   - Exact valuation & divisibility preservation (`psiMap_preserves_leadingVal`, `psiMap_injective`,
     `psiMap_preserves_dvd`) and exact ray-separation binary Artin–Schreier reflection
     (`psiUltra_inH_iff` & `psiUltra_preserves_LWildQF`).
   - Combined with `rcritToUltraPow p` (`rcritToUltraPow_preserves_LWildQF`), yields unconditional
     all-prime `Σ_1(L_wild)` / `Π_1(L_wild)` (= nonlinear-parameter `Σ_2`/`Π_2`) equivalence
     `RCrit_equiv_R1_Sigma1_Pi1_LWild` and `psiUltra_depth2_and_not_tameEn_tInvP`.

3. **Section 3 — Complete `E_{3,5}` Dynamics, Arbitrary-`b` `W_2` Carry Solution-Independence,
   `p = 3` Bilinear-Wild Collapse, & `p = 3` Critical `U^9 = a^2(1 + U^4)` Survival:**
   - Exact 1-step `tauP 2` mod `1/4` descent reflection `E35_asExtEmbed_iff` & `E35_RCrit_iff_R1`,
     universal period-2 `E35_critStep2_sq_iff`, and full 4-state Boolean realization
     `E35_critStep2_all_four_states` (`{(T,F), (F,T), (T,T), (F,F)}`) in both `R1Quot 2` and `RCrit 2`.
   - Universal solution-independence (`W2_layer1_split_b_sq_in_H_pureRing`,
     `W2_layer1_split_solution_indep_R1`, `W2_layer1_split_solution_indep_RCrit`) + explicit both
     `W_2`-split and `W_2`-nonsplit witnesses in both rings (`W2_both_split_and_nonsplit_R1_and_RCrit`).
   - `p = 3` bilinear-wild product collapse (`p3_asOp_ker_eq_dvd_R1/RCrit`,
     `p3_bilinear_AS_collapse_R1/RCrit`) and unconditional survival of the `p = 3` critical (`τ = 1`)
     twisted `𝔽_9`-AS equation `U^9 = a^2(1 + U^4)` across all stages of `RCrit 3`
     (`RCrit3_crit_U9_a2_U4_never_splits`).

4. **Section 4 — All-Prime Infinite Vertical `p^N`-Root Tower Match, Arbitrary-`α` `H_α + I_∞ = R*`,
   Square-Zero `R* / I_∞` Frobenius Self-Similarity, & Non-Isomorphism vs. Ultrapower Realization:**
   - All-prime, all-`N ≥ 1` Layer-1 splitting of `toRCrit p 0 (t^{1/p^N})` (`RCrit_tInvPN_layer1_split`),
     `psiUltra p` infinitesimal `(p-1)`-th power law & sharp `p = 2` vs. odd-`p` dichotomy
     (`psiUltra_tInvP_pow_pred_and_IInf_dichotomy`), and 6-invariant all-prime vertical tower match
     (`RCritUltra_R1Ultra_vertical_tower_match_all_prime`).
   - All-prime arbitrary-`α` density `R1Ultra_H_alpha_add_IInf_eq_univ` and
     `RCritUltra_H_alpha_add_IInf_eq_univ`.
   - All-prime exact Frobenius self-similarity (`R1_RCrit_and_ultrapower_quot_IInf_frob_self_similar`)
     and non-isomorphism vs. bidirectional ultrapower realization summary
     (`R1_RCrit_nonIso_and_ultrapower_realization_summary`).
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W11RCritEquivAttack

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open MVLean.Research.LaurentDecidability.W7R1Completeness
open MVLean.Research.LaurentDecidability.W8R1NonAPF
open MVLean.Research.LaurentDecidability.W9RCritAcidTest
open MVLean.Research.LaurentDecidability.W10RCritEFGame
open MVLean.Research.LaurentDecidability.W10R1MultiOpCRT

/-! ## Section 0: Shared Utilities & Universal Endomorphism Builder `mkR1Endo` -/

section SharedUtilitiesAndEndo

private theorem isZInvP_inv_pow_w11 (p n : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) ^ n) := ⟨1, n, by simp⟩

private theorem mkScalar_natCast_w11 (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (m : R1Quot p) = mkScalar p (m : ZMod p) := by
  induction m with
  | zero => simp [mkScalar_zero]
  | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]

private theorem mkScalar_neg_w11 (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    mkScalar p (-c) = -mkScalar p c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]

private theorem mkScalar_sub_w11 (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    mkScalar p (a - b) = mkScalar p a - mkScalar p b := by
  rw [sub_eq_add_neg, mkScalar_add, mkScalar_neg_w11, sub_eq_add_neg]

private theorem ringHom_mkScalar_w11 (p : ℕ) [Fact p.Prime] (f : R1Quot p →+* R1Quot p) (c : ZMod p) :
    f (mkScalar p c) = mkScalar p c := by
  have hc : mkScalar p c = ((c.val : ℕ) : R1Quot p) := by
    rw [mkScalar_natCast_w11, ZMod.natCast_zmod_val]
  rw [hc, map_natCast]

private theorem monomR1_pow_w11 (p : ℕ) [Fact p.Prime] {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q)
    (m : ℕ) :
    monomR1 p q hq0 hqp ^ m =
      monomR1 p ((m : ℚ) * q) (by positivity) (isZInvP_mul (isZInvP_intCast p m) hqp) := by
  unfold monomR1
  rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  exact truncEq_refl _

private theorem monomR1_mul_w11 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    monomR1 p q₁ h10 h1p * monomR1 p q₂ h20 h2p =
      monomR1 p (q₁ + q₂) (by linarith) (isZInvP_add h1p h2p) := by
  unfold monomR1
  rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
  exact truncEq_refl _

private theorem monomR1_eq_zero_of_ge_one_w11 (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (hq1 : 1 ≤ q) :
    monomR1 p q hq0 hqp = 0 := by
  unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff]
  intro r hr
  rw [HahnSeries.coeff_zero, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]

private theorem mkR1_sub_w11 (p : ℕ) [Fact p.Prime] {f g : HSeries p} (hf : InR1 p f) (hg : InR1 p g) :
    mkR1 p f hf - mkR1 p g hg = mkR1 p (f - g) (inR1_sub hf hg) := by
  unfold mkR1
  exact (map_sub (Ideal.Quotient.mk (R1TruncIdeal p)) ⟨f, hf⟩ ⟨g, hg⟩).symm

private theorem germ_coe_pow_w11 {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    ((f : Filter.Germ (omegaUltra : Filter ℕ) R) ^ n) =
    ((fun k => (f k) ^ n) : Filter.Germ (omegaUltra : Filter ℕ) R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rw [pow_succ]

private theorem r1_add_pow_prime_pow_w11 (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : R1Quot p) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

private theorem r1_sub_pow_prime_pow_w11 (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : R1Quot p) :
    (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

private theorem r1ValGe_pow_w11 (p : ℕ) [Fact p.Prime] {r : ℚ} {x : R1Quot p}
    (hx : R1ValGe p r x) (k : ℕ) : R1ValGe p ((k : ℚ) * r) (x ^ k) := by
  induction k with
  | zero => simp [r1ValGe_zero_all]
  | succ k ih =>
    rw [pow_succ]
    have h := r1ValGe_mul p ih hx
    have heq : (k : ℚ) * r + r = ((k + 1 : ℕ) : ℚ) * r := by push_cast; ring
    rwa [heq] at h

private theorem r1ValGe_of_monom_w11 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP p q) :
    R1ValGe p q (monomR1 p q hq0 hqp) := by
  intro r hr1 hrq
  unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (ne_of_lt hrq)]

private theorem r1ValGe_sum_w11 (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (r : ℚ)
    (g : ι → R1Quot p) (hg : ∀ i ∈ s, R1ValGe p r (g i)) :
    R1ValGe p r (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r1ValGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact r1ValGe_add p (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem r1ValGe_neg_w11 (p : ℕ) [Fact p.Prime] {r : ℚ} {x : R1Quot p}
    (hx : R1ValGe p r x) : R1ValGe p r (-x) := by
  simpa using r1ValGe_sub p (r1ValGe_zero p r) hx

private theorem r1Coeff_sum_w11 (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (q : ℚ) (hq1 : q < 1) (g : ι → R1Quot p) :
    r1Coeff p q hq1 (∑ i ∈ s, g i) = ∑ i ∈ s, r1Coeff p q hq1 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r1Coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r1Coeff_add, ih]

private theorem r1Coeff_mkScalar_mul_w11 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq1 : q < 1)
    (c : ZMod p) (x : R1Quot p) :
    r1Coeff p q hq1 (mkScalar p c * x) = c * r1Coeff p q hq1 x := by
  induction x using Quotient.inductionOn' with
  | h f =>
    have hf_in : InR1 p f.1 := f.2
    have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
    rw [hmk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1,
      HahnSeries.coeff_single_mul, sub_zero]

private theorem r1Coeff_congr_w11 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : q₁ < 1) (h2 : q₂ < 1) (heq : q₁ = q₂) (x : R1Quot p) :
    r1Coeff p q₁ h1 x = r1Coeff p q₂ h2 x := by subst heq; rfl

private theorem r1Quot_ext_coeff_w11 (p : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (h : ∀ q : ℚ, (hq1 : q < 1) → r1Coeff p q hq1 x = r1Coeff p q hq1 y) : x = y := by
  induction x using Quotient.inductionOn' with
  | h fx =>
    induction y using Quotient.inductionOn' with
    | h fy =>
      have hfx_in : InR1 p fx.1 := fx.2
      have hfy_in : InR1 p fy.1 := fy.2
      have h1 : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
      have h2 : Quotient.mk'' fy = mkR1 p fy.1 hfy_in := rfl
      rw [h1, h2, mkR1_eq_iff]
      intro q hq
      have := h q hq
      rwa [h1, h2, r1Coeff_mkR1, r1Coeff_mkR1] at this

private theorem exists_nat_div_pow_p_w11 (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hqp : IsZInvP p q) : ∃ a n : ℕ, q = (a : ℚ) / (p : ℚ) ^ n := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨m, k, rfl⟩ := hqp
  have hm0 : 0 ≤ m := by
    have : (0 : ℚ) ≤ (m : ℚ) := by
      have hm := mul_nonneg hq0 (pow_pos hp_pos k).le
      rwa [div_mul_cancel₀ _ (pow_pos hp_pos k).ne'] at hm
    exact_mod_cast this
  exact ⟨m.toNat, k, by congr 1; exact_mod_cast (Int.toNat_of_nonneg hm0).symm⟩

private theorem inR1Layer_sum_w11 (p M : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (g : ι → R1Quot p) (hg : ∀ i ∈ s, InR1Layer p M (g i)) :
    InR1Layer p M (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inR1Layer_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inR1Layer_add p M (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem inR1Layer_sub_w11 (p M : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (hx : InR1Layer p M x) (hy : InR1Layer p M y) : InR1Layer p M (x - y) := by
  intro q hq1 hne
  rw [r1Coeff_sub] at hne
  by_cases h1 : r1Coeff p q hq1 x = 0
  · exact hy q hq1 fun h2 => hne (by rw [h1, h2, sub_self])
  · exact hx q hq1 h1

private theorem r1Quot_ringHom_ext (p : ℕ) [Fact p.Prime] (f₁ f₂ : R1Quot p →+* R1Quot p)
    (hgen : ∀ n : ℕ,
      f₁ (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)) =
      f₂ (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n))) :
    f₁ = f₂ := by
  apply RingHom.ext; intro x
  obtain ⟨M, hM⟩ := exists_inR1Layer p x
  rw [eq_sum_of_inR1Layer p M hM, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_mul, ringHom_mkScalar_w11 p f₁, ringHom_mkScalar_w11 p f₂, map_pow, map_pow]
  have heq : monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩ =
      monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w11 p M) := rfl
  rw [heq, hgen M]

/-- Helper: iterated `p`-th power along a compatible root tower `g (n + 1) ^ p = g n`. -/
private theorem rootTower_pow_iter (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hgp : ∀ n, g (n + 1) ^ p = g n) (n k : ℕ) :
    g (n + k) ^ (p ^ k) = g n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, show n + (k + 1) = (n + k) + 1 by omega,
      show (g ((n + k) + 1) ^ (p ^ k)) ^ p = (g ((n + k) + 1) ^ p) ^ (p ^ k) by
        rw [← pow_mul, ← pow_mul, mul_comm], hgp, ih]

private theorem rootTower_pow_wellDef (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hgp : ∀ n, g (n + 1) ^ p = g n) {a₁ n₁ a₂ n₂ : ℕ}
    (heq : (a₁ : ℚ) / (p : ℚ) ^ n₁ = (a₂ : ℚ) / (p : ℚ) ^ n₂) :
    g n₁ ^ a₁ = g n₂ ^ a₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hle_case : ∀ a b n m : ℕ, n ≤ m → (a : ℚ) / (p : ℚ) ^ n = (b : ℚ) / (p : ℚ) ^ m →
      g n ^ a = g m ^ b := by
    intro a b n m hnm hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hb : b = a * p ^ k := by
      have h1 : (a : ℚ) * (p : ℚ) ^ k = (b : ℚ) := by
        have hm := congrArg (· * (p : ℚ) ^ (n + k)) hq
        rw [div_mul_cancel₀ _ (pow_pos hp_pos (n + k)).ne', pow_add, ← mul_assoc,
          div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hm
        exact hm
      exact_mod_cast h1.symm
    rw [hb, mul_comm, pow_mul, rootTower_pow_iter p g hgp]
  rcases le_total n₁ n₂ with h | h
  · exact hle_case a₁ a₂ n₁ n₂ h heq
  · exact (hle_case a₂ a₁ n₂ n₁ h heq.symm).symm

private def endoMonom (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p) (q : ℚ) : R1Quot p := by
  classical
  exact if h : ∃ an : ℕ × ℕ, q = (an.1 : ℚ) / (p : ℚ) ^ an.2 then
    g (Classical.choose h).2 ^ (Classical.choose h).1
  else 0

private theorem endoMonom_eq (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hgp : ∀ n, g (n + 1) ^ p = g n) (a n : ℕ) :
    endoMonom p g ((a : ℚ) / (p : ℚ) ^ n) = g n ^ a := by
  classical
  have hex : ∃ an : ℕ × ℕ, (a : ℚ) / (p : ℚ) ^ n = (an.1 : ℚ) / (p : ℚ) ^ an.2 := ⟨(a, n), rfl⟩
  unfold endoMonom; simp only [hex, ↓reduceDIte]
  exact rootTower_pow_wellDef p g hgp (Classical.choose_spec hex).symm

private theorem endoMonom_zero (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hgp : ∀ n, g (n + 1) ^ p = g n) : endoMonom p g 0 = 1 := by
  have h := endoMonom_eq p g hgp 0 0; simpa using h

private theorem endoMonom_ge_one (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hg0 : g 0 = 0) (hgp : ∀ n, g (n + 1) ^ p = g n)
    {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (hq1 : 1 ≤ q) :
    endoMonom p g q = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a, n, rfl⟩ := exists_nat_div_pow_p_w11 p hq0 hqp
  rw [endoMonom_eq p g hgp]
  have hge : p ^ n ≤ a := by
    have : (p : ℚ) ^ n ≤ (a : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right hq1 (pow_pos hp_pos n).le
      rwa [one_mul, div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hm
    exact_mod_cast this
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [pow_add, show g n ^ p ^ n = g 0 from by
    have := rootTower_pow_iter p g hgp 0 n; simpa using this, hg0, zero_mul]

private theorem endoMonom_add (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hgp : ∀ n, g (n + 1) ^ p = g n)
    {q₁ q₂ : ℚ} (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    endoMonom p g (q₁ + q₂) = endoMonom p g q₁ * endoMonom p g q₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a₁, n₁, rfl⟩ := exists_nat_div_pow_p_w11 p h10 h1p
  obtain ⟨a₂, n₂, rfl⟩ := exists_nat_div_pow_p_w11 p h20 h2p
  let N := max n₁ n₂
  have hq1 : (a₁ : ℚ) / (p : ℚ) ^ n₁ = ((a₁ * p ^ (N - n₁) : ℕ) : ℚ) / (p : ℚ) ^ N := by
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n₁ * (p : ℚ) ^ (N - n₁) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
    push_cast; rw [hpow]; field_simp [(pow_pos hp_pos n₁).ne', (pow_pos hp_pos (N - n₁)).ne']
  have hq2 : (a₂ : ℚ) / (p : ℚ) ^ n₂ = ((a₂ * p ^ (N - n₂) : ℕ) : ℚ) / (p : ℚ) ^ N := by
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n₂ * (p : ℚ) ^ (N - n₂) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
    push_cast; rw [hpow]; field_simp [(pow_pos hp_pos n₂).ne', (pow_pos hp_pos (N - n₂)).ne']
  rw [hq1, hq2, ← add_div, ← Nat.cast_add, endoMonom_eq p g hgp, endoMonom_eq p g hgp,
    endoMonom_eq p g hgp, pow_add]

private def endoEval (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (f : HSeries p) (hf : InR1 p f) : R1Quot p :=
  ∑ q ∈ hf.2.toFinset, mkScalar p (f.coeff q) * endoMonom p g q

private theorem endoEval_eq_of_truncEq (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hg0 : g 0 = 0) (hgp : ∀ n, g (n + 1) ^ p = g n)
    {f₁ f₂ : HSeries p} (hf₁ : InR1 p f₁) (hf₂ : InR1 p f₂) (h : TruncEq f₁ f₂) :
    endoEval p g f₁ hf₁ = endoEval p g f₂ hf₂ := by
  classical
  let U := hf₁.2.toFinset ∪ hf₂.2.toFinset
  have hU : ∀ (h0 : HSeries p) (hh : InR1 p h0), hh.2.toFinset ⊆ U →
      endoEval p g h0 hh = ∑ q ∈ U, mkScalar p (h0.coeff q) * endoMonom p g q := by
    intro h0 hh hsub; unfold endoEval; apply Finset.sum_subset hsub; intro q _ hnot
    have hc : h0.coeff q = 0 := by
      by_contra hne; exact hnot (hh.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr hne))
    rw [hc, mkScalar_zero, zero_mul]
  rw [hU f₁ hf₁ Finset.subset_union_left, hU f₂ hf₂ Finset.subset_union_right]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hq1 : q < 1
  · rw [h q hq1]
  · push Not at hq1
    rcases Finset.mem_union.mp hq with hq1' | hq2'
    · have := hf₁.1 q (hf₁.2.mem_toFinset.mp hq1')
      rw [endoMonom_ge_one p g hg0 hgp this.1 this.2 hq1, mul_zero, mul_zero]
    · have := hf₂.1 q (hf₂.2.mem_toFinset.mp hq2')
      rw [endoMonom_ge_one p g hg0 hgp this.1 this.2 hq1, mul_zero, mul_zero]

private theorem endoEval_add (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    {f₁ f₂ : HSeries p} (hf₁ : InR1 p f₁) (hf₂ : InR1 p f₂) :
    endoEval p g (f₁ + f₂) (inR1_add hf₁ hf₂) = endoEval p g f₁ hf₁ + endoEval p g f₂ hf₂ := by
  classical
  let U := hf₁.2.toFinset ∪ hf₂.2.toFinset
  have hsub_add : (inR1_add hf₁ hf₂).2.toFinset ⊆ U := by
    intro q hq
    have hmem := (inR1_add hf₁ hf₂).2.mem_toFinset.mp hq
    rw [HahnSeries.mem_support, HahnSeries.coeff_add] at hmem
    by_cases hf0 : f₁.coeff q = 0
    · exact Finset.mem_union_right _ (hf₂.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr (by simpa [hf0] using hmem)))
    · exact Finset.mem_union_left _ (hf₁.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr hf0))
  have hU : ∀ (h0 : HSeries p) (hh : InR1 p h0), hh.2.toFinset ⊆ U →
      endoEval p g h0 hh = ∑ q ∈ U, mkScalar p (h0.coeff q) * endoMonom p g q := by
    intro h0 hh hsub; unfold endoEval; apply Finset.sum_subset hsub; intro q _ hnot
    have hc : h0.coeff q = 0 := by
      by_contra hne; exact hnot (hh.2.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr hne))
    rw [hc, mkScalar_zero, zero_mul]
  rw [hU _ _ hsub_add, hU f₁ hf₁ Finset.subset_union_left, hU f₂ hf₂ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [HahnSeries.coeff_add, mkScalar_add, add_mul]

private theorem endoEval_mul (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hg0 : g 0 = 0) (hgp : ∀ n, g (n + 1) ^ p = g n)
    {f₁ f₂ : HSeries p} (hf₁ : InR1 p f₁) (hf₂ : InR1 p f₂) :
    endoEval p g (f₁ * f₂) (inR1_mul hf₁ hf₂) = endoEval p g f₁ hf₁ * endoEval p g f₂ hf₂ := by
  classical
  have hsingle : ∀ (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (c : ZMod p),
      endoEval p g (HahnSeries.single q c) (inR1_single hq0 hqp c) = mkScalar p c * endoMonom p g q := by
    intro q hq0 hqp c
    by_cases hc : c = 0
    · subst hc; unfold endoEval
      have hemp : (inR1_single hq0 hqp (0 : ZMod p)).2.toFinset = ∅ := by ext r; simp
      rw [hemp, Finset.sum_empty, mkScalar_zero, zero_mul]
    · unfold endoEval
      have hset : (inR1_single hq0 hqp c).2.toFinset = {q} := by
        ext r; simp only [Set.Finite.mem_toFinset, HahnSeries.mem_support, HahnSeries.coeff_single,
          Finset.mem_singleton]
        by_cases hr : r = q <;> simp [hr, hc]
      rw [hset, Finset.sum_singleton, HahnSeries.coeff_single_same]
  have hsum_eval : ∀ {ι : Type} (s : Finset ι) (u : ι → HSeries p) (hu : ∀ i ∈ s, InR1 p (u i)),
      endoEval p g (∑ i ∈ s, u i) (inR1_sum s u hu) = ∑ i ∈ s.attach, endoEval p g (u i.1) (hu i.1 i.2) := by
    intro ι s u hu
    induction s using Finset.induction_on with
    | empty =>
      unfold endoEval
      have hemp : (inR1_sum ∅ u hu).2.toFinset = ∅ := by ext r; simp
      rw [hemp, Finset.sum_empty, Finset.attach_empty, Finset.sum_empty]
    | insert a s ha ih =>
      have heq_f : ∑ i ∈ insert a s, u i = u a + ∑ i ∈ s, u i := Finset.sum_insert ha
      have hu_s : ∀ i ∈ s, InR1 p (u i) := fun i hi => hu i (Finset.mem_insert_of_mem hi)
      have h1 := endoEval_eq_of_truncEq p g hg0 hgp (inR1_sum (insert a s) u hu)
        (inR1_add (hu a (Finset.mem_insert_self a s)) (inR1_sum s u hu_s))
        (by rw [heq_f]; exact truncEq_refl _)
      rw [h1, endoEval_add, ih hu_s, Finset.attach_insert, Finset.sum_insert (by simp [ha]),
        Finset.sum_image (by intro x _ y _ hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy))]
      exact inR1_sum s u hu_s
  have hrep : ∀ (h0 : HSeries p) (hh : InR1 p h0),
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
  have hfg : f₁ * f₂ = ∑ pr ∈ hf₁.2.toFinset.attach ×ˢ hf₂.2.toFinset.attach,
      HahnSeries.single (pr.1.1 + pr.2.1) (f₁.coeff pr.1.1 * f₂.coeff pr.2.1) := by
    conv_lhs => rw [hrep f₁ hf₁, hrep f₂ hf₂]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun pr _ => HahnSeries.single_mul_single
  have hmem_in : ∀ pr ∈ hf₁.2.toFinset.attach ×ˢ hf₂.2.toFinset.attach,
      InR1 p (HahnSeries.single (pr.1.1 + pr.2.1) (f₁.coeff pr.1.1 * f₂.coeff pr.2.1)) := by
    intro pr _
    have h1 := hf₁.1 pr.1.1 (hf₁.2.mem_toFinset.mp pr.1.2)
    have h2 := hf₂.1 pr.2.1 (hf₂.2.mem_toFinset.mp pr.2.2)
    exact inR1_single (add_nonneg h1.1 h2.1) (isZInvP_add h1.2 h2.2) _
  rw [endoEval_eq_of_truncEq p g hg0 hgp (inR1_mul hf₁ hf₂) (inR1_sum _ _ hmem_in) (by rw [hfg]; exact truncEq_refl _)]
  rw [hsum_eval (hf₁.2.toFinset.attach ×ˢ hf₂.2.toFinset.attach) _ hmem_in]
  have hrhs : endoEval p g f₁ hf₁ * endoEval p g f₂ hf₂ =
      ∑ pr ∈ (hf₁.2.toFinset.attach ×ˢ hf₂.2.toFinset.attach).attach,
        (mkScalar p (f₁.coeff pr.1.1.1) * endoMonom p g pr.1.1.1) *
        (mkScalar p (f₂.coeff pr.1.2.1) * endoMonom p g pr.1.2.1) := by
    unfold endoEval
    rw [← Finset.sum_attach (s := hf₁.2.toFinset), ← Finset.sum_attach (s := hf₂.2.toFinset)]
    rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_attach]
  rw [hrhs]
  refine Finset.sum_congr rfl fun pr _ => ?_
  have h1 := hf₁.1 pr.1.1.1 (hf₁.2.mem_toFinset.mp pr.1.1.2)
  have h2 := hf₂.1 pr.1.2.1 (hf₂.2.mem_toFinset.mp pr.1.2.2)
  rw [hsingle _ (add_nonneg h1.1 h2.1) (isZInvP_add h1.2 h2.2) _, endoMonom_add p g hgp h1.1 h1.2 h2.1 h2.2,
    mkScalar_mul]
  ring

/-- **Universal `R1Quot p` Endomorphism Constructor (`mkR1Endo`):**
Given any compatible `p^n`-th root tower `g : ℕ → R1Quot p` with `g 0 = 0` and `(g (n + 1)) ^ p = g n`,
constructs the unique ring homomorphism `R1Quot p →+* R1Quot p` sending `t^{1/p^n} ↦ g n`. -/
def mkR1Endo (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hg0 : g 0 = 0) (hgp : ∀ n, g (n + 1) ^ p = g n) : R1Quot p →+* R1Quot p where
  toFun x := Quotient.liftOn' x (fun f => endoEval p g f.1 f.2) (fun f₁ f₂ h =>
    endoEval_eq_of_truncEq p g hg0 hgp f₁.2 f₂.2 ((mkR1_eq_iff (p := p) f₁.2 f₂.2).mp (Quotient.sound h)))
  map_one' := by
    change endoEval p g 1 (inR1_one p) = 1
    unfold endoEval
    have hset : (inR1_one p).2.toFinset = {0} := by
      ext r; simp only [Set.Finite.mem_toFinset, HahnSeries.mem_support, Finset.mem_singleton]
      change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff r ≠ 0 ↔ r = 0
      rw [HahnSeries.coeff_single]; by_cases hr : r = 0 <;> simp [hr]
    rw [hset, Finset.sum_singleton]
    have hc1 : (1 : HSeries p).coeff 0 = 1 := HahnSeries.coeff_single_same 0 1
    rw [hc1, mkScalar_one, endoMonom_zero p g hgp, mul_one]
  map_mul' x y := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    obtain ⟨h, rfl⟩ := Quotient.exists_rep y
    exact endoEval_mul p g hg0 hgp f.2 h.2
  map_zero' := by
    change endoEval p g 0 (inR1_zero p) = 0
    unfold endoEval
    have hemp : (inR1_zero p).2.toFinset = ∅ := by ext r; simp
    rw [hemp, Finset.sum_empty]
  map_add' x y := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    obtain ⟨h, rfl⟩ := Quotient.exists_rep y
    exact endoEval_add p g f.2 h.2

theorem mkR1Endo_monomR1 (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hg0 : g 0 = 0) (hgp : ∀ n, g (n + 1) ^ p = g n)
    (a n : ℕ) (hnn : 0 ≤ (a : ℚ) / (p : ℚ) ^ n) (hzp : IsZInvP p ((a : ℚ) / (p : ℚ) ^ n)) :
    mkR1Endo p g hg0 hgp (monomR1 p ((a : ℚ) / (p : ℚ) ^ n) hnn hzp) = g n ^ a := by
  change endoEval p g (tQ p ((a : ℚ) / (p : ℚ) ^ n)) (inR1_single hnn hzp 1) = g n ^ a
  unfold endoEval tQ
  have hset : (inR1_single hnn hzp (1 : ZMod p)).2.toFinset = {(a : ℚ) / (p : ℚ) ^ n} := by
    ext r; simp only [Set.Finite.mem_toFinset, HahnSeries.mem_support, HahnSeries.coeff_single,
      Finset.mem_singleton]
    by_cases hr : r = (a : ℚ) / (p : ℚ) ^ n <;> simp [hr]
  rw [hset, Finset.sum_singleton, HahnSeries.coeff_single_same, mkScalar_one, one_mul,
    endoMonom_eq p g hgp]

theorem mkR1Endo_inv_pow (p : ℕ) [Fact p.Prime] (g : ℕ → R1Quot p)
    (hg0 : g 0 = 0) (hgp : ∀ n, g (n + 1) ^ p = g n) (n : ℕ) :
    mkR1Endo p g hg0 hgp (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)) = g n := by
  have h := mkR1Endo_monomR1 p g hg0 hgp 1 n (by positivity) (isZInvP_inv_pow_w11 p n)
  simpa using h

end SharedUtilitiesAndEndo

/-! ## Section 1: All-Prime Order-`p` Galois Automorphism `tauP p` & Global `TameEnPred` Reflection -/

section AllPrimeGaloisAndTameEn

/-- Generator `tauPGen p n = t^{1/p^n} * (1 + t^{1/p^n})^{-1}` of the order-`p` Galois automorphism `tauP p`. -/
def tauPGen (p : ℕ) [Fact p.Prime] (n : ℕ) : R1Quot p :=
  monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n) * invOneAddMonom p n

private theorem tauPGen_mul_one_add (p : ℕ) [Fact p.Prime] (n : ℕ) :
    tauPGen p n * (1 + monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)) =
    monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n) := by
  unfold tauPGen; rw [mul_assoc, invOneAddMonom_mul p n, mul_one]

private theorem tauPGen_zero (p : ℕ) [Fact p.Prime] : tauPGen p 0 = 0 := by
  unfold tauPGen
  have ht0 : monomR1 p (1 / (p : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow_w11 p 0) = 0 :=
    monomR1_eq_zero_of_ge_one_w11 p _ _ (by simp)
  rw [ht0, zero_mul]

private theorem monomR1_inv_pow_succ_pow (p n : ℕ) [Fact p.Prime] :
    monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow_w11 p (n + 1)) ^ p =
    monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
  have heq : (p : ℚ) * (1 / (p : ℚ) ^ (n + 1)) = 1 / (p : ℚ) ^ n := by
    rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos n).ne']
  rw [heq]; exact truncEq_refl _

private theorem tauPGen_pow (p : ℕ) [Fact p.Prime] (n : ℕ) : tauPGen p (n + 1) ^ p = tauPGen p n := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  unfold tauPGen; rw [mul_pow, monomR1_inv_pow_succ_pow]
  have h1 := congrArg (· ^ p) (invOneAddMonom_mul p (n + 1))
  rw [mul_pow, one_pow, add_pow_char, one_pow, monomR1_inv_pow_succ_pow] at h1
  have hinv : invOneAddMonom p (n + 1) ^ p = invOneAddMonom p n := by
    calc invOneAddMonom p (n + 1) ^ p
        = invOneAddMonom p (n + 1) ^ p *
            ((1 + monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)) *
              invOneAddMonom p n) := by rw [mul_comm (1 + _), invOneAddMonom_mul p n, mul_one]
      _ = (invOneAddMonom p (n + 1) ^ p *
            (1 + monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n))) *
            invOneAddMonom p n := by ring
      _ = invOneAddMonom p n := by rw [h1, one_mul]
  rw [hinv]

/-- **All-Prime Order-`p` Galois Automorphism `tauP p : R1Quot p →+* R1Quot p`:**
The ring-level descent of the order-`p` Artin–Schreier Galois automorphism `x_1 ↦ x_1 + 1`
of `Gal(L_1 / L_0)` for EVERY prime `p ≥ 2`, sending `t^{1/p^n} ↦ t^{1/p^n}(1 + t^{1/p^n})^{-1}`! -/
def tauP (p : ℕ) [Fact p.Prime] : R1Quot p →+* R1Quot p :=
  mkR1Endo p (tauPGen p) (tauPGen_zero p) (tauPGen_pow p)

theorem tauP_inv_pow (p n : ℕ) [Fact p.Prime] :
    tauP p (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)) = tauPGen p n :=
  mkR1Endo_inv_pow p (tauPGen p) (tauPGen_zero p) (tauPGen_pow p) n

theorem tauP_mkScalar (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    tauP p (mkScalar p c) = mkScalar p c :=
  ringHom_mkScalar_w11 p (tauP p) c

/-- Iterated `tauP p` as a ring homomorphism `R1Quot p →+* R1Quot p`. -/
private def tauPIter (p : ℕ) [Fact p.Prime] : ℕ → (R1Quot p →+* R1Quot p)
  | 0 => RingHom.id (R1Quot p)
  | k + 1 => (tauP p).comp (tauPIter p k)

private theorem tauPIter_apply (p : ℕ) [Fact p.Prime] (k : ℕ) (x : R1Quot p) :
    tauPIter p k x = (tauP p)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg (tauP p) ih

/-- **THEOREM 1A (Exact Order `p` of `tauP p`, All Primes `p ≥ 2`):**
For EVERY prime `p ≥ 2` and EVERY `x : R1Quot p`, `(tauP p)^[p] x = x`! -/
theorem tauP_iterate_prime (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    (tauP p)^[p] x = x := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hkey : ∀ n k : ℕ,
      (1 + (k : R1Quot p) * monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)) *
        tauPIter p k (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)) =
      monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n) := by
    intro n k; induction k with
    | zero => simp [tauPIter]
    | succ k ih =>
      set g := monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)
      have h1 := congrArg (tauP p) ih
      simp only [map_mul, map_add, map_one, map_natCast] at h1
      have htau_g : tauP p g = tauPGen p n := tauP_inv_pow p n
      rw [htau_g] at h1
      have h2 := congrArg (· * (1 + g)) h1
      have hmul : tauPGen p n * (1 + g) = g := tauPGen_mul_one_add p n
      change (1 + ((k + 1 : ℕ) : R1Quot p) * g) * tauP p (tauPIter p k g) = g
      have hlhs : (1 + (k : R1Quot p) * tauPGen p n) * tauP p (tauPIter p k g) * (1 + g) =
          (1 + ((k + 1 : ℕ) : R1Quot p) * g) * tauP p (tauPIter p k g) := by
        rw [Nat.cast_succ]
        calc (1 + (k : R1Quot p) * tauPGen p n) * tauP p (tauPIter p k g) * (1 + g)
            = ((1 + g) + (k : R1Quot p) * (tauPGen p n * (1 + g))) * tauP p (tauPIter p k g) := by ring
          _ = ((1 + g) + (k : R1Quot p) * g) * tauP p (tauPIter p k g) := by rw [hmul]
          _ = (1 + ((k : R1Quot p) + 1) * g) * tauP p (tauPIter p k g) := by ring
      rw [hlhs, hmul] at h2
      exact h2
  have heq_hom : tauPIter p p = RingHom.id (R1Quot p) := by
    apply r1Quot_ringHom_ext p; intro n
    have h := hkey n p
    rw [CharP.cast_eq_zero (R1Quot p) p, zero_mul, add_zero, one_mul] at h
    exact h
  rw [← tauPIter_apply p p x, heq_hom]; rfl

/-- `tauP p` packaged as a ring automorphism `tauPEquiv p : R1Quot p ≃+* R1Quot p`. -/
def tauPEquiv (p : ℕ) [Fact p.Prime] : R1Quot p ≃+* R1Quot p where
  toFun := tauP p
  invFun := tauPIter p (p - 1)
  left_inv x := by
    have hsucc : (p - 1).succ = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
    rw [tauPIter_apply, ← Function.iterate_succ_apply (tauP p) (p - 1) x, hsucc]
    exact tauP_iterate_prime p x
  right_inv x := by
    have hsucc : (p - 1).succ = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
    rw [tauPIter_apply, ← Function.iterate_succ_apply' (tauP p) (p - 1) x, hsucc]
    exact tauP_iterate_prime p x
  map_mul' := map_mul (tauP p)
  map_add' := map_add (tauP p)

/-- **THEOREM 1B (`tauP p` Fixes `asExtEmbed p` Pointwise, All Primes `p ≥ 2`):**
`tauP p (asExtEmbed p x) = asExtEmbed p x` for EVERY prime `p ≥ 2` and EVERY `x : R1Quot p`! -/
theorem tauP_comp_asExtEmbed (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    tauP p (asExtEmbed p x) = asExtEmbed p x := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have heq : (tauP p).comp (asExtEmbed p) = asExtEmbed p := by
    apply r1Quot_ringHom_ext p; intro n
    simp only [RingHom.comp_apply]
    set g := monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)
    set g1 := monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow_w11 p (n + 1))
    set u := monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)) (by positivity)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 1))
    have hu_eq : g1 ^ (p - 1) = u := by
      dsimp only [g1, u]; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
      have hq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ (n + 1)) = ((p : ℚ) - 1) / (p : ℚ) ^ (n + 1) := by
        rw [Nat.cast_sub hp1, Nat.cast_one]; ring
      rw [hq]; exact truncEq_refl _
    have hunit : asExtUnitInv p n * (1 - u) = 1 := by
      -- Reuse `asExtIter_invPow_mul_pascalPN` at `K = 1` or direct geom sum!
      have hgeom : (∑ k ∈ Finset.range (p ^ (n + 1)), u ^ k) * (1 - u) = 1 - u ^ (p ^ (n + 1)) := by
        have h := geom_sum_mul u (p ^ (n + 1))
        calc (∑ k ∈ Finset.range (p ^ (n + 1)), u ^ k) * (1 - u)
            = -((∑ k ∈ Finset.range (p ^ (n + 1)), u ^ k) * (u - 1)) := by ring
          _ = -(u ^ (p ^ (n + 1)) - 1) := by rw [h]
          _ = 1 - u ^ (p ^ (n + 1)) := by ring
      have hup0 : u ^ (p ^ (n + 1)) = 0 := by
        dsimp only [u]; rw [monomR1_pow_w11]
        apply monomR1_eq_zero_of_ge_one_w11
        have hmul : ((p ^ (n + 1) : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)) = (p : ℚ) - 1 := by
          push_cast; field_simp [(pow_pos hp_pos (n + 1)).ne']
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        linarith
      change (∑ k ∈ Finset.range (p ^ (n + 1)), u ^ k) * (1 - u) = 1
      rw [hgeom, hup0, sub_zero]
    have hphi_mul : asExtEmbed p g * (1 - g1 ^ (p - 1)) = g := by
      rw [hu_eq]
      dsimp only [g]
      rw [asExtEmbed_monom p (by positivity) (isZInvP_inv_pow_w11 p n)]
      have hm : asExtMonom p (1 / (p : ℚ) ^ n) = asExtMonom p (((1 : ℕ) : ℚ) / (p : ℚ) ^ n) := by simp
      rw [hm, asExtMonom_eq, pow_one]
      unfold asExtGen; rw [mul_assoc, hunit, mul_one]
    have h1 := congrArg (tauP p) hphi_mul
    rw [map_mul, map_sub, map_one, map_pow, tauP_inv_pow, tauP_inv_pow] at h1
    have h2 := congrArg (· * (1 + g1) ^ p) h1
    have h1g_pow : (1 + g1) ^ p = 1 + g := by
      rw [add_pow_char, one_pow, monomR1_inv_pow_succ_pow]
    have hrhs : tauPGen p n * (1 + g1) ^ p = g := by
      rw [h1g_pow]; exact tauPGen_mul_one_add p n
    have hlhs_fac : (1 - tauPGen p (n + 1) ^ (p - 1)) * (1 + g1) ^ p = 1 - g1 ^ (p - 1) := by
      have hsplit : (1 + g1) ^ p = (1 + g1) ^ (p - 1) * (1 + g1) := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      have hmul1 : tauPGen p (n + 1) * (1 + g1) = g1 := tauPGen_mul_one_add p (n + 1)
      calc (1 - tauPGen p (n + 1) ^ (p - 1)) * (1 + g1) ^ p
          = (1 + g1) ^ p - (tauPGen p (n + 1) * (1 + g1)) ^ (p - 1) * (1 + g1) := by
              rw [sub_mul, one_mul, hsplit, ← mul_assoc, ← mul_pow]
        _ = (1 + g1 ^ p) - g1 ^ (p - 1) * (1 + g1) := by rw [add_pow_char, one_pow, hmul1]
        _ = 1 + g1 ^ p - g1 ^ (p - 1) - g1 ^ (p - 1) * g1 := by ring
        _ = 1 + g1 ^ p - g1 ^ (p - 1) - g1 ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp1]
        _ = 1 - g1 ^ (p - 1) := by ring
    rw [mul_assoc, hlhs_fac, hrhs] at h2
    have h3 : tauP p (asExtEmbed p g) * (1 - u) = asExtEmbed p g * (1 - u) := by
      rw [← hu_eq, h2, hphi_mul]
    have h4 := congrArg (asExtUnitInv p n * ·) h3
    calc tauP p (asExtEmbed p g)
        = (asExtUnitInv p n * (1 - u)) * tauP p (asExtEmbed p g) := by rw [hunit, one_mul]
      _ = asExtUnitInv p n * (tauP p (asExtEmbed p g) * (1 - u)) := by ring
      _ = asExtUnitInv p n * (asExtEmbed p g * (1 - u)) := h4
      _ = (asExtUnitInv p n * (1 - u)) * asExtEmbed p g := by ring
      _ = asExtEmbed p g := by rw [hunit, one_mul]
  exact congrArg (fun f => f x) heq

/-- **THEOREM 1C (Sharp `p = 2` vs. Odd-`p` Galois Asymmetry on `t^{1/p}` vs `t^{(p-1)/p}`):**
For EVERY prime `p ≥ 2`:
1. `tauP p (tInvPR1 p) = tInvPR1 p ↔ p = 2` (fixed ONLY at `p = 2`, moved at valuation `2/p` for `p ≥ 3`!);
2. `tauP p (tInvPR1 p ^ (p - 1)) = tInvPR1 p ^ (p - 1)` holds for ALL primes `p ≥ 2`! -/
theorem tauP_tInvP_asymmetry (p : ℕ) [Fact p.Prime] :
    (tauP p (tInvPR1 p) = tInvPR1 p ↔ p = 2) ∧
    tauP p (tInvPR1 p ^ (p - 1)) = tInvPR1 p ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp2 : 2 ≤ p := hp_prime.two_le
  set t1 := tInvPR1 p
  have ht1_eq : t1 = monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w11 p 1) := rfl
  have htau_mul : tauP p t1 * (1 + t1) = t1 := by
    rw [ht1_eq, tauP_inv_pow]; exact tauPGen_mul_one_add p 1
  have ht1_pow_p : t1 ^ p = 0 := (tInvPR1_isInvPElem p).2.1
  constructor
  · constructor
    · intro hfix
      rw [hfix] at htau_mul
      have ht1_sq : t1 ^ 2 = 0 := by
        have h1 : t1 + t1 ^ 2 = t1 := by linear_combination htau_mul
        linear_combination h1
      by_contra hne2
      have hp3 : 3 ≤ p := by omega
      have h2p_lt1 : (2 : ℚ) / (p : ℚ) < 1 := by
        rw [div_lt_one hp_pos]; exact_mod_cast (show 2 < p by omega)
      have hc := congrArg (r1Coeff p (2 / (p : ℚ)) h2p_lt1) ht1_sq
      rw [r1Coeff_zero] at hc
      have hsq_eq : t1 ^ 2 = monomR1 p (2 / (p : ℚ)) (by positivity) ⟨2, 1, by simp⟩ := by
        dsimp only [t1]; unfold tInvPR1; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
        have : ((2 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 1) = 2 / (p : ℚ) := by rw [pow_one]; push_cast; ring
        rw [this]; exact truncEq_refl _
      rw [hsq_eq] at hc; unfold monomR1 at hc
      rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
      exact one_ne_zero hc
    · rintro rfl
      have hsq : t1 ^ 2 = 0 := ht1_pow_p
      have hmul : (tauP 2 t1 - t1) * (1 + t1) = 0 := by
        calc (tauP 2 t1 - t1) * (1 + t1) = tauP 2 t1 * (1 + t1) - t1 - t1 ^ 2 := by ring
          _ = t1 - t1 - 0 := by rw [htau_mul, hsq]
          _ = 0 := by ring
      have hinv : invOneAddMonom 2 1 * (1 + t1) = 1 := by
        rw [ht1_eq]; exact invOneAddMonom_mul 2 1
      have h0 : tauP 2 t1 - t1 = 0 := by
        calc tauP 2 t1 - t1 = (tauP 2 t1 - t1) * ((1 + t1) * invOneAddMonom 2 1) := by
              rw [mul_comm (1 + t1), hinv, mul_one]
          _ = ((tauP 2 t1 - t1) * (1 + t1)) * invOneAddMonom 2 1 := by ring
          _ = 0 := by rw [hmul, zero_mul]
      exact sub_eq_zero.mp h0
  · rw [map_pow]
    have h1 : (tauP p t1) ^ (p - 1) * (1 + t1) ^ (p - 1) = t1 ^ (p - 1) := by
      rw [← mul_pow, htau_mul]
    have hkill : ∀ k : ℕ, t1 ^ (p - 1) * (1 + t1) ^ k = t1 ^ (p - 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel hp_prime.one_le,
          ht1_pow_p, add_zero]
    have hdiff : ((tauP p t1) ^ (p - 1) - t1 ^ (p - 1)) * (1 + t1) ^ (p - 1) = 0 := by
      rw [sub_mul, h1, hkill (p - 1), sub_self]
    have hinv : invOneAddMonom p 1 ^ (p - 1) * (1 + t1) ^ (p - 1) = 1 := by
      rw [← mul_pow, ht1_eq, invOneAddMonom_mul p 1, one_pow]
    have h0 : (tauP p t1) ^ (p - 1) - t1 ^ (p - 1) = 0 := by
      calc (tauP p t1) ^ (p - 1) - t1 ^ (p - 1)
          = ((tauP p t1) ^ (p - 1) - t1 ^ (p - 1)) * ((1 + t1) ^ (p - 1) * invOneAddMonom p 1 ^ (p - 1)) := by
              rw [mul_comm ((1 + t1) ^ _), hinv, mul_one]
        _ = (((tauP p t1) ^ (p - 1) - t1 ^ (p - 1)) * (1 + t1) ^ (p - 1)) * invOneAddMonom p 1 ^ (p - 1) := by ring
        _ = 0 := by rw [hdiff, zero_mul]
    exact sub_eq_zero.mp h0

private theorem tauPGen_pow_sub_monom_expand (p M r : ℕ) [Fact p.Prime] :
    let g := monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w11 p M)
    ∃ rem : R1Quot p,
      tauPGen p M ^ r - g ^ r = mkScalar p (-(r : ZMod p)) * g ^ (r + 1) + rem ∧
      R1ValGe p (((r + 2 : ℕ) : ℚ) / (p : ℚ) ^ M) rem := by
  dsimp only
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  let g := monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w11 p M)
  let δ : ℚ := 1 / (p : ℚ) ^ M
  have hg_ge : R1ValGe p δ g := r1ValGe_of_monom_w11 p _ _ _
  have hinv_exp : ∀ m : ℕ, ∃ rem : R1Quot p,
      invOneAddMonom p M ^ m = 1 - mkScalar p (m : ZMod p) * g + rem ∧ R1ValGe p (2 * δ) rem := by
    have hbase : ∃ rem1 : R1Quot p, invOneAddMonom p M = 1 - g + rem1 ∧ R1ValGe p (2 * δ) rem1 := by
      by_cases hM0 : M = 0
      · subst hM0
        have hg0 : g = 0 := monomR1_eq_zero_of_ge_one_w11 p _ _ (by simp)
        refine ⟨0, ?_, r1ValGe_zero p _⟩
        rw [hg0, sub_zero, add_zero]
        have h1 := invOneAddMonom_mul p 0
        have hg0' : monomR1 p (1 / (p : ℚ) ^ 0) (by positivity) ⟨1, 0, by simp⟩ = 0 := hg0
        rw [hg0', add_zero, mul_one] at h1; exact h1
      · have h2le : 2 ≤ p ^ M := le_trans hp2 (Nat.le_self_pow hM0 p)
        let rem1 : R1Quot p := ∑ j ∈ (Finset.range (p ^ M)).filter (2 ≤ ·), (-g) ^ j
        refine ⟨rem1, ?_, ?_⟩
        · unfold invOneAddMonom
          have h0 : 0 ∈ Finset.range (p ^ M) := Finset.mem_range.mpr (by omega)
          have h1 : 1 ∈ (Finset.range (p ^ M)).erase 0 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
          change (∑ j ∈ Finset.range (p ^ M), (-g) ^ j) = 1 - g + rem1
          rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1, pow_zero, pow_one,
            ← add_assoc, ← sub_eq_add_neg]
          congr 1; dsimp only [rem1]; apply Finset.sum_congr
          · ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
          · intro _ _; rfl
        · apply r1ValGe_sum_w11 p _ (2 * δ)
          intro j hj
          have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
          have hle : 2 * δ ≤ (j : ℚ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) (by dsimp only [δ]; positivity)
          exact r1ValGe_mono p hle (r1ValGe_pow_w11 p (r1ValGe_neg_w11 p hg_ge) j)
    obtain ⟨rem1, hrem1_eq, hrem1_ge⟩ := hbase
    intro m; induction m with
    | zero => refine ⟨0, by simp [mkScalar_zero], r1ValGe_zero p _⟩
    | succ m ih =>
      obtain ⟨rem, hrem_eq, hrem_ge⟩ := ih
      let rem' := rem1 + mkScalar p (m : ZMod p) * (g * g) - mkScalar p (m : ZMod p) * (g * rem1) +
        rem - rem * g + rem * rem1
      refine ⟨rem', ?_, ?_⟩
      · have hsc : mkScalar p ((m + 1 : ℕ) : ZMod p) = mkScalar p (m : ZMod p) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, mkScalar_add, mkScalar_one]
        rw [pow_succ, hrem_eq, hrem1_eq, hsc]; dsimp only [rem']; ring
      · have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
        have hgg : R1ValGe p (2 * δ) (g * g) := by
          have := r1ValGe_mul p hg_ge hg_ge; rwa [show δ + δ = 2 * δ by ring] at this
        have h1 : R1ValGe p (2 * δ) (mkScalar p (m : ZMod p) * (g * g)) := by
          have := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (m : ZMod p))) hgg; rwa [zero_add] at this
        have h2 : R1ValGe p (2 * δ) (mkScalar p (m : ZMod p) * (g * rem1)) :=
          r1ValGe_mono p (by linarith) (r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (m : ZMod p)))
            (r1ValGe_mul p hg_ge hrem1_ge))
        have h3 : R1ValGe p (2 * δ) (rem * g) := r1ValGe_mono p (by linarith) (r1ValGe_mul p hrem_ge hg_ge)
        have h4 : R1ValGe p (2 * δ) (rem * rem1) := r1ValGe_mono p (by linarith) (r1ValGe_mul p hrem_ge hrem1_ge)
        exact r1ValGe_add p (r1ValGe_sub p (r1ValGe_add p (r1ValGe_sub p (r1ValGe_add p hrem1_ge h1) h2) hrem_ge) h3) h4
  obtain ⟨rem0, hrem0_eq, hrem0_ge⟩ := hinv_exp r
  refine ⟨g ^ r * rem0, ?_, ?_⟩
  · unfold tauPGen; rw [mul_pow, hrem0_eq, mkScalar_neg_w11]; dsimp only [g]; rw [pow_succ]; ring
  · have hmul := r1ValGe_mul p (r1ValGe_pow_w11 p hg_ge r) hrem0_ge
    have heq : (r : ℚ) * δ + 2 * δ = ((r + 2 : ℕ) : ℚ) / (p : ℚ) ^ M := by
      dsimp only [δ]; push_cast; ring
    rwa [heq] at hmul

/-- **THEOREM 1D (All-Prime Parameterized Galois Descent `tauP_fix_mod_pow_descent`):**
For EVERY prime `p ≥ 2`, EVERY `d ≥ 1`, and EVERY `x : R1Quot p`:
if `R1ValGe p (1 / p ^ d) (tauP p x - x)`, then there exists `y : R1Quot p` such that
`R1ValGe p (1 / p ^ (d + 1)) (x - asExtEmbed p y)`!
- At `d = 1`: `v(tauP p x - x) ≥ 1/p ⟹ ∃ y, v(x - asExtEmbed p y) ≥ 1/p²` (all-prime `TameEnPred` reflection!);
- At `p = 2, d = 2`: `v(tau2 x - x) ≥ 1/4 ⟹ ∃ y, v(x - asExtEmbed 2 y) ≥ 1/8` (1-step `E_{3,5}` reflection!). -/
theorem tauP_fix_mod_pow_descent (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) {x : R1Quot p}
    (hfix : R1ValGe p (1 / (p : ℚ) ^ d) (tauP p x - x)) :
    ∃ y : R1Quot p, R1ValGe p (1 / (p : ℚ) ^ (d + 1)) (x - asExtEmbed p y) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  obtain ⟨M, hM⟩ := exists_inR1Layer p x
  by_cases hM_le : M ≤ d + 1
  · let c0 := r1Coeff p 0 one_pos x
    refine ⟨mkScalar p c0, ?_⟩
    rw [ringHom_mkScalar_w11 p (asExtEmbed p) c0]
    intro q hq1 hqlt
    rw [r1Coeff_sub]
    by_cases hq0 : q = 0
    · subst hq0; unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single_same, sub_self]
    · unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single, ite_eq_right hq0, sub_zero]
      by_contra hne
      obtain ⟨r, hr⟩ := inR1Layer_mono p hM_le hM q hq1 hne
      cases r with
      | zero => exact hq0 (by simpa using hr)
      | succ r' =>
        have hge : 1 / (p : ℚ) ^ (d + 1) ≤ ((r' + 1 : ℕ) : ℚ) / (p : ℚ) ^ (d + 1) := by
          apply div_le_div_of_nonneg_right _ (pow_pos hp_pos (d + 1)).le
          exact_mod_cast Nat.succ_pos r'
        linarith
  · have hM_ge : d + 2 ≤ M := by omega
    have hK_pow1 : p * p ^ (M - (d + 2)) = p ^ (M - (d + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hK_powM : p ^ (d + 1) * p ^ (M - (d + 1)) = p ^ M := by
      rw [← pow_add]; congr 1; omega
    have h_elim : ∀ j ≤ p ^ (M - (d + 2)), ∃ y : R1Quot p,
        InR1Layer p M (x - asExtEmbed p y) ∧
        ∀ s < j, ∀ (hs : ((p * s : ℕ) : ℚ) / (p : ℚ) ^ M < 1),
          r1Coeff p (((p * s : ℕ) : ℚ) / (p : ℚ) ^ M) hs (x - asExtEmbed p y) = 0 := by
      intro j; induction j with
      | zero => intro _; exact ⟨0, by simpa using hM, fun s hs => (Nat.not_lt_zero s hs).elim⟩
      | succ j ih =>
        intro hj
        obtain ⟨y, hy_lay, hy_zero⟩ := ih (by omega)
        have hlt_pM : p * j < p ^ M := by
          have h1 : p * j < p ^ (M - (d + 1)) := by
            have : p * j < p * p ^ (M - (d + 2)) := Nat.mul_lt_mul_of_pos_left (by omega) hp_pos_nat
            omega
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hp_pos_nat (by omega))
        have hj_lt : ((p * j : ℕ) : ℚ) / (p : ℚ) ^ M < 1 := by
          rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast hlt_pM
        let cj := r1Coeff p (((p * j : ℕ) : ℚ) / (p : ℚ) ^ M) hj_lt (x - asExtEmbed p y)
        let term : R1Quot p := mkScalar p cj *
          monomR1 p ((j : ℚ) / (p : ℚ) ^ (M - 1)) (by positivity) ⟨j, M - 1, by simp⟩
        have hterm_val : ((j : ℚ) / (p : ℚ) ^ (M - 1)) = ((p * j : ℕ) : ℚ) / (p : ℚ) ^ M := by
          have hpow : (p : ℚ) ^ M = (p : ℚ) ^ (M - 1) * (p : ℚ) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow]; push_cast; field_simp [(pow_pos hp_pos (M - 1)).ne', hp_pos.ne']
        have hphi_term_lay : InR1Layer p M (asExtEmbed p term) := by
          dsimp only [term]; rw [map_mul, ringHom_mkScalar_w11 p (asExtEmbed p)]
          apply inR1Layer_mul p M
          · intro q hq1 hne; unfold mkScalar at hne; rw [r1Coeff_mkR1, HahnSeries.coeff_single] at hne
            split_ifs at hne with hq0
            · exact ⟨0, by rw [hq0]; simp⟩
            · exact (hne rfl).elim
          · rw [asExtEmbed_monom p (by positivity) ⟨j, M - 1, by simp⟩, asExtMonom_eq]
            apply inR1Layer_pow p M
            unfold asExtGen
            apply inR1Layer_mul p M
            · intro q hq1 hne; unfold monomR1 at hne; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
              split_ifs at hne with heq
              · refine ⟨p, ?_⟩
                rw [heq, show (p : ℚ) ^ M = (p : ℚ) ^ (M - 1) * (p : ℚ) by
                  rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
                field_simp [(pow_pos hp_pos (M - 1)).ne', hp_pos.ne']
              · exact (hne rfl).elim
            · unfold asExtUnitInv; apply inR1Layer_sum_w11 p M; intro k _
              apply inR1Layer_pow p M; intro q hq1 hne
              unfold monomR1 at hne; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
              split_ifs at hne with heq
              · refine ⟨p - 1, ?_⟩
                rw [heq, Nat.sub_add_cancel (by omega), Nat.cast_sub hp_prime.one_le, Nat.cast_one]
              · exact (hne rfl).elim
        refine ⟨y + term, ?_, ?_⟩
        · rw [map_add, ← sub_sub]; exact inR1Layer_sub_w11 p M hy_lay hphi_term_lay
        · intro s hs hslt
          rw [map_add, ← sub_sub, r1Coeff_sub]
          have hlead := asExtMonom_leadingVal p (q := (j : ℚ) / (p : ℚ) ^ (M - 1))
            (by positivity) (by rwa [hterm_val]) ⟨j, M - 1, by simp⟩
          have hphi_t : asExtEmbed p term = mkScalar p cj * asExtMonom p ((j : ℚ) / (p : ℚ) ^ (M - 1)) := by
            dsimp only [term]; rw [map_mul, ringHom_mkScalar_w11 p (asExtEmbed p),
              asExtEmbed_monom p (by positivity) ⟨j, M - 1, by simp⟩]
          rw [hphi_t, r1Coeff_mkScalar_mul_w11]
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hs_lt | hs_eq
          · rw [hy_zero s hs_lt hslt, zero_sub]
            have hlt_q : ((p * s : ℕ) : ℚ) / (p : ℚ) ^ M < (j : ℚ) / (p : ℚ) ^ (M - 1) := by
              rw [hterm_val]; apply div_lt_div_of_pos_right _ (pow_pos hp_pos M)
              exact_mod_cast Nat.mul_lt_mul_of_pos_left hs_lt hp_pos_nat
            rw [hlead.2 _ hlt_q, mul_zero, neg_zero]
          · subst hs_eq
            have h2 : r1Coeff p (((p * s : ℕ) : ℚ) / (p : ℚ) ^ M) hslt
                (asExtMonom p ((s : ℚ) / (p : ℚ) ^ (M - 1))) = 1 := by
              rw [r1Coeff_congr_w11 p hslt _ hterm_val.symm]; exact hlead.1
            rw [h2, mul_one, sub_self]
    obtain ⟨y, hz_lay, hz_multp⟩ := h_elim (p ^ (M - (d + 2))) le_rfl
    refine ⟨y, ?_⟩
    set z := x - asExtEmbed p y
    have hz_fix : R1ValGe p (1 / (p : ℚ) ^ d) (tauP p z - z) := by
      dsimp only [z]
      rw [map_sub, tauP_comp_asExtEmbed]
      have hrearr : tauP p x - asExtEmbed p y - (x - asExtEmbed p y) = tauP p x - x := by ring
      rw [hrearr]; exact hfix
    by_contra hnot
    classical
    let S : Finset ℕ := (Finset.range (p ^ (M - (d + 1)))).filter fun r =>
      ∃ (hr : r < p ^ M), r1Coeff p ((r : ℚ) / (p : ℚ) ^ M)
        (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast hr) z ≠ 0
    have hSne : S.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      apply hnot; intro q hq1 hqlt
      by_contra hne
      obtain ⟨r, hr⟩ := hz_lay q hq1 hne
      have hr_lt : r < p ^ (M - (d + 1)) := by
        have h1 : (r : ℚ) / (p : ℚ) ^ M < 1 / (p : ℚ) ^ (d + 1) := hr ▸ hqlt
        have hpow : (p : ℚ) ^ M = (p : ℚ) ^ (d + 1) * (p : ℚ) ^ (M - (d + 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, div_lt_div_iff₀ (mul_pos (pow_pos hp_pos (d + 1)) (pow_pos hp_pos (M - (d + 1))))
          (pow_pos hp_pos (d + 1)), one_mul] at h1
        have h2 : (r : ℚ) < (p : ℚ) ^ (M - (d + 1)) := by
          have := lt_of_mul_lt_mul_right (by simpa [mul_comm] using h1 :
            (r : ℚ) * (p : ℚ) ^ (d + 1) < (p : ℚ) ^ (M - (d + 1)) * (p : ℚ) ^ (d + 1))
            (pow_pos hp_pos (d + 1)).le
          exact this
        exact_mod_cast h2
      have hr_ltM : r < p ^ M := lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right hp_pos_nat (by omega))
      have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_ltM, by
        rwa [r1Coeff_congr_w11 p _ hq1 hr.symm]⟩
      rw [hEmp] at hmem; exact (Finset.notMem_empty r hmem).elim
    let r₀ := S.min' hSne
    have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hSne
    have hr₀_lt_q : r₀ < p ^ (M - (d + 1)) := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
    have hr₀_ltM : r₀ < p ^ M := (Finset.mem_filter.mp hr₀_mem).2.1
    have hr₀_ne : r1Coeff p ((r₀ : ℚ) / (p : ℚ) ^ M)
        (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast hr₀_ltM) z ≠ 0 :=
      (Finset.mem_filter.mp hr₀_mem).2.2
    have hr₀_ndvd : ¬ (p ∣ r₀) := by
      rintro ⟨s, hs⟩
      have hs_lt : s < p ^ (M - (d + 2)) := by
        have hlt : p * s < p * p ^ (M - (d + 2)) := by omega
        exact Nat.lt_of_mul_lt_mul_left hlt
      have h0 := hz_multp s hs_lt (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast (show p * s < p ^ M by omega))
      exact hr₀_ne (by
        rw [r1Coeff_congr_w11 p _ _ (show (r₀ : ℚ) / (p : ℚ) ^ M = ((p * s : ℕ) : ℚ) / (p : ℚ) ^ M by rw [hs])]
        exact h0)
    let qStar : ℚ := ((r₀ + 1 : ℕ) : ℚ) / (p : ℚ) ^ M
    have hqStar_lt : qStar < 1 / (p : ℚ) ^ d := by
      dsimp only [qStar]
      have hle : ((r₀ + 1 : ℕ) : ℚ) / (p : ℚ) ^ M ≤ 1 / (p : ℚ) ^ (d + 1) := by
        have hpow : (p : ℚ) ^ M = (p : ℚ) ^ (d + 1) * (p : ℚ) ^ (M - (d + 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, div_le_div_iff₀ (mul_pos (pow_pos hp_pos (d + 1)) (pow_pos hp_pos (M - (d + 1))))
          (pow_pos hp_pos (d + 1)), one_mul]
        have hr1 : ((r₀ + 1 : ℕ) : ℚ) ≤ (p : ℚ) ^ (M - (d + 1)) := by exact_mod_cast (show r₀ + 1 ≤ p ^ (M - (d + 1)) by omega)
        nlinarith [pow_pos hp_pos (d + 1)]
      have hstrict : (1 : ℚ) / (p : ℚ) ^ (d + 1) < 1 / (p : ℚ) ^ d := by
        rw [div_lt_div_iff₀ (pow_pos hp_pos (d + 1)) (pow_pos hp_pos d), one_mul, one_mul, pow_succ]
        nlinarith [pow_pos hp_pos d]
      linarith
    have hqStar_lt1 : qStar < 1 := by
      have h1 : (1 : ℚ) / (p : ℚ) ^ d < 1 := by
        rw [div_lt_one (pow_pos hp_pos d)]; exact one_lt_pow₀ hp_gt1 (by omega)
      linarith
    let g := monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w11 p M)
    have hz_exp : z = ∑ r : Fin (p ^ M),
        mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M)
          (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt) z) * g ^ r.1 :=
      eq_sum_of_inR1Layer p M hz_lay
    have htau_sub : tauP p z - z = ∑ r : Fin (p ^ M),
        mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M)
          (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt) z) * (tauPGen p M ^ r.1 - g ^ r.1) := by
      conv_lhs => rw [hz_exp]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, tauP_mkScalar, map_pow, tauP_inv_pow, mul_sub]
    have hcoeff_ne : r1Coeff p qStar hqStar_lt1 (tauP p z - z) ≠ 0 := by
      rw [htau_sub, r1Coeff_sum_w11]
      rw [Finset.sum_eq_single (⟨r₀, hr₀_ltM⟩ : Fin (p ^ M))]
      · rw [r1Coeff_mkScalar_mul_w11]
        obtain ⟨rem, hrem_eq, hrem_ge⟩ := tauPGen_pow_sub_monom_expand p M r₀
        rw [hrem_eq, r1Coeff_add, r1Coeff_mkScalar_mul_w11]
        have hrem0 : r1Coeff p qStar hqStar_lt1 rem = 0 := by
          apply hrem_ge qStar hqStar_lt1
          dsimp only [qStar]; apply div_lt_div_of_pos_right _ (pow_pos hp_pos M)
          exact_mod_cast (by omega : r₀ + 1 < r₀ + 2)
        have hg_coeff : r1Coeff p qStar hqStar_lt1 (g ^ (r₀ + 1)) = 1 := by
          dsimp only [g, qStar]; rw [monomR1_pow_w11]; unfold monomR1
          rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_left (by ring)]
        rw [hrem0, add_zero, hg_coeff, mul_one]
        have hr0_zmod_ne : -(r₀ : ZMod p) ≠ 0 := by
          intro h0; exact hr₀_ndvd ((ZMod.natCast_eq_zero_iff r₀ p).mp (neg_eq_zero.mp h0))
        exact mul_ne_zero hr₀_ne hr0_zmod_ne
      · intro r _ hne
        rw [r1Coeff_mkScalar_mul_w11]
        by_cases hc0 : r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M)
            (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt) z = 0
        · rw [hc0, zero_mul]
        · have hr_gt : r₀ + 1 < r.1 + 1 := by
            by_cases hr_q : r.1 < p ^ (M - (d + 1))
            · have hmem : r.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_q, r.2, hc0⟩
              have hle : r₀ ≤ r.1 := Finset.min'_le S r.1 hmem
              have hne_nat : r.1 ≠ r₀ := fun h => hne (Fin.ext h)
              omega
            · omega
          obtain ⟨rem, hrem_eq, hrem_ge⟩ := tauPGen_pow_sub_monom_expand p M r.1
          have hval_r : R1ValGe p (((r.1 + 1 : ℕ) : ℚ) / (p : ℚ) ^ M) (tauPGen p M ^ r.1 - g ^ r.1) := by
            rw [hrem_eq]
            apply r1ValGe_add p
            · have h1 := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (-(r.1 : ZMod p))))
                (r1ValGe_pow_w11 p (r1ValGe_of_monom_w11 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w11 p M)) (r.1 + 1))
              have heq : 0 + ((r.1 + 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ M) = ((r.1 + 1 : ℕ) : ℚ) / (p : ℚ) ^ M := by ring
              rwa [heq] at h1
            · apply r1ValGe_mono p _ hrem_ge
              apply div_le_div_of_nonneg_right _ (pow_pos hp_pos M).le
              exact_mod_cast (by omega : r.1 + 1 ≤ r.1 + 2)
          rw [hval_r qStar hqStar_lt1 (by
            dsimp only [qStar]; apply div_lt_div_of_pos_right _ (pow_pos hp_pos M); exact_mod_cast hr_gt), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ (⟨r₀, hr₀_ltM⟩ : Fin (p ^ M))) hnot
    exact hcoeff_ne (hz_fix qStar hqStar_lt1 hqStar_lt)

private theorem hahn_coeff_pow_prime_iter_w11 (p n : ℕ) [Fact p.Prime] (f : HSeries p) (q : ℚ) :
    (f ^ (p ^ n)).coeff q = f.coeff (q / (p : ℚ) ^ n) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, hahn_coeff_pow_prime p (f ^ (p ^ n)) q, ih, div_div, ← pow_succ']

/-- Helper: leading valuation `1/p` of any `a ∈ IsInvPElem p (R1Quot p)`. -/
private theorem isInvPElem_R1_hasLeadingVal_w11 (p : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) :
    HasLeadingVal p (1 / (p : ℚ)) (by
      have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
      rw [div_lt_one hp_pos]; exact hp_gt1) a := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact hp_gt1
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p ha
  change a = tInvPR1 p * (u : R1Quot p) at hu
  have hu0 : r1Coeff p 0 one_pos (u : R1Quot p) ≠ 0 := by
    intro h0
    have h1 : r1Coeff p 0 one_pos ((u : R1Quot p) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) = 1 := by
      rw [Units.mul_inv]; change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
    rw [r1Coeff_zero_mul, h0, zero_mul] at h1; exact zero_ne_one h1
  have ht_ge : R1ValGe p (1 / (p : ℚ)) (tInvPR1 p) := by
    have ht_eq : tInvPR1 p = monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w11 p 1) := rfl
    rw [ht_eq]
    exact r1ValGe_mono p (by rw [pow_one]) (r1ValGe_of_monom_w11 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w11 p 1))
  have ht_c : r1Coeff p (1 / (p : ℚ)) h1p_lt1 (tInvPR1 p) = 1 := by
    unfold tInvPR1 monomR1; rw [r1Coeff_mkR1, tQ, pow_one, HahnSeries.coeff_single_same]
  refine ⟨?_, fun q hq => ?_⟩
  · rw [hu]
    have hm := r1Coeff_mul_leading p (a := 1 / (p : ℚ)) (b := 0) (ha1 := h1p_lt1) (hb1 := one_pos)
      (by linarith) ht_ge (r1ValGe_zero_all p (u : R1Quot p))
    simp only [add_zero, ht_c, one_mul] at hm
    rw [hm]; exact hu0
  · rw [hu]
    have hmul_ge : R1ValGe p (1 / (p : ℚ)) (tInvPR1 p * (u : R1Quot p)) := by
      simpa [add_zero] using r1ValGe_mul p ht_ge (r1ValGe_zero_all p (u : R1Quot p))
    exact hmul_ge q (lt_trans hq h1p_lt1) hq

/-- **HEADLINE THEOREM 1E (All-Prime, All-`n ≥ 2`, Arbitrary-`a` Global `TameEnPred` Reflection!):**
For EVERY prime `p ≥ 2`, EVERY `n ≥ 2`, and EVERY `a ∈ IsInvPElem p (R1Quot p)`:
`TameEnPred p n (R1Quot p) (asExtEmbed p a) ↔ TameEnPred p n (R1Quot p) a`!
(Simultaneously closes the explicit odd-prime remainder of `W10RCritEFGame` and the explicit
arbitrary-`a` global reflection remainder of `W10R1MultiOpCRT`, via `tauP p` + `tauP_fix_mod_pow_descent`
at `d = 1` + `R1_tame_En_hensel_solve` since `1/p + 1/p² > tameCutoff p n` for all `p ≥ 2, n ≥ 2`!) -/
theorem TameEnPred_asExtEmbed_iff (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    {a : R1Quot p} (ha : IsInvPElem p (R1Quot p) a) :
    TameEnPred p n (R1Quot p) (asExtEmbed p a) ↔ TameEnPred p n (R1Quot p) a := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp2_nat : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2_nat
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
  constructor
  · rintro ⟨U, hU⟩
    -- Step 1: `D := tauP p U - U` satisfies `D ^ (p ^ n) = asExtEmbed p a * D`!
    have htauU : (tauP p U) ^ (p ^ n) = asExtEmbed p a * (1 + tauP p U) := by
      have h := congrArg (tauP p) hU
      rwa [map_pow, map_mul, map_add, map_one, tauP_comp_asExtEmbed] at h
    set D := tauP p U - U
    have hD_eq : D ^ (p ^ n) = asExtEmbed p a * D := by
      dsimp only [D]; rw [r1_sub_pow_prime_pow_w11, htauU, hU]; ring
    -- Step 2: Prove `R1ValGe p (1/p) D` (since `1 / (p*(p^n - 1)) ∉ ℤ[1/p]` for all `p ≥ 2, n ≥ 2`!)
    have hphi_a_inv : IsInvPElem p (R1Quot p) (asExtEmbed p a) := by
      have h := asExtIter_isInvPElem p 1 ha; simpa [asExtIter_succ, asExtIter_zero] using h
    have hphi_a_lead := isInvPElem_R1_hasLeadingVal_w11 p hphi_a_inv
    have hphi_a_ge : R1ValGe p (1 / (p : ℚ)) (asExtEmbed p a) := fun r _ hr => hphi_a_lead.2 r hr
    have hD_ge : R1ValGe p (1 / (p : ℚ)) D := by
      by_contra hnot
      have hD_ne : D ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p _)
      obtain ⟨q, hq1, hq0, hq_zp, hlead⟩ := exists_leadingVal_of_ne_zero p hD_ne
      have hq_lt_1p : q < 1 / (p : ℚ) := by
        by_contra hge; push Not at hge
        exact hnot fun r _ hr => hlead.2 r (by linarith)
      have hD_q_ge : R1ValGe p q D := fun r _ hr => hlead.2 r hr
      have hsum_lt1 : 1 / (p : ℚ) + q < 1 := by
        have h1p_le : (1 : ℚ) / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have hmul_lead : r1Coeff p (1 / (p : ℚ) + q) hsum_lt1 (asExtEmbed p a * D) ≠ 0 := by
        rw [r1Coeff_mul_leading p (ha1 := h1p_lt1) (hb1 := hq1) hsum_lt1 hphi_a_ge hD_q_ge]
        exact mul_ne_zero hphi_a_lead.1 hlead.1
      by_cases hpnq : (p : ℚ) ^ n * q < 1
      · have hpow_ne : r1Coeff p ((p : ℚ) ^ n * q) hpnq (D ^ (p ^ n)) ≠ 0 := by
          obtain ⟨fD, hfD⟩ := Quotient.exists_rep D
          have hfD_in : InR1 p fD.1 := fD.2
          have hD_mk : D = mkR1 p fD.1 hfD_in := hfD.symm
          rw [hD_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime_iter_w11 p n fD.1,
            mul_div_cancel_left₀ _ (pow_pos hp_pos n).ne']
          have := hlead.1; rwa [hD_mk, r1Coeff_mkR1] at this
        have hmul_ge : R1ValGe p (1 / (p : ℚ) + q) (asExtEmbed p a * D) := r1ValGe_mul p hphi_a_ge hD_q_ge
        have hlt_eq : (p : ℚ) ^ n * q = 1 / (p : ℚ) + q := by
          rcases lt_trichotomy ((p : ℚ) ^ n * q) (1 / (p : ℚ) + q) with hlt | heq | hgt
          · exfalso; rw [hD_eq] at hpow_ne; exact hpow_ne (hmul_ge _ hpnq hlt)
          · exact heq
          · exfalso
            have hDpow_ge : R1ValGe p ((p : ℚ) ^ n * q) (D ^ (p ^ n)) := by
              have h := r1ValGe_pow_w11 p hD_q_ge (p ^ n); simpa using h
            have h0 := hDpow_ge (1 / (p : ℚ) + q) hsum_lt1 hgt
            rw [hD_eq] at h0; exact hmul_lead h0
        -- `(p^n - 1) * q = 1 / p` with `q = num / p^k` forces `(p^n - 1) ∣ p^k`, impossible!
        obtain ⟨num, k, hq_eq⟩ := exists_nat_div_pow_p_w11 p hq0 hq_zp
        rw [hq_eq] at hlt_eq
        have hcross : ((p ^ n - 1 : ℕ) : ℚ) * (num : ℚ) * (p : ℚ) = (p : ℚ) ^ k := by
          have h1le : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp_pos_nat
          rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one]
          have hm := congrArg (· * ((p : ℚ) ^ k * (p : ℚ))) hlt_eq
          have hl : (p : ℚ) ^ n * ((num : ℚ) / (p : ℚ) ^ k) * ((p : ℚ) ^ k * (p : ℚ)) =
              (p : ℚ) ^ n * (num : ℚ) * (p : ℚ) := by
            field_simp [(pow_pos hp_pos k).ne', hp_pos.ne']
          have hr : (1 / (p : ℚ) + (num : ℚ) / (p : ℚ) ^ k) * ((p : ℚ) ^ k * (p : ℚ)) =
              (p : ℚ) ^ k + (num : ℚ) * (p : ℚ) := by
            field_simp [(pow_pos hp_pos k).ne', hp_pos.ne']
          rw [hl, hr] at hm; linarith
        have hnat : (p ^ n - 1) * num * p = p ^ k := by exact_mod_cast hcross
        have hdvd : (p ^ n - 1) ∣ p ^ k := ⟨num * p, by linarith⟩
        have hcop : Nat.Coprime (p ^ n - 1) p := by
          have h1le : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp_pos_nat
          have hpdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
          rw [Nat.coprime_comm]
          exact hp_prime.coprime_iff_not_dvd.mpr fun hdiv =>
            hp_prime.not_dvd_one ((Nat.dvd_add_right hdiv).mp (by rwa [Nat.sub_add_cancel h1le]))
        have h1_eq : p ^ n - 1 = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right k) dvd_rfl hdvd
        have hge4 : 4 ≤ p ^ n := le_trans (by norm_num : 4 ≤ 2 ^ 2)
          (le_trans (Nat.pow_le_pow_left hp2_nat 2) (Nat.pow_le_pow_right hp_pos_nat hn))
        omega
      · push Not at hpnq
        have hDpow0 : D ^ (p ^ n) = 0 :=
          (r1ValGe_one_iff_eq_zero p).mp (r1ValGe_mono p hpnq (by simpa using r1ValGe_pow_w11 p hD_q_ge (p ^ n)))
        rw [hDpow0] at hD_eq
        exact hmul_lead (hD_eq ▸ r1Coeff_zero p _ hsum_lt1)
    -- Step 3: Apply `tauP_fix_mod_pow_descent p 1` to get `y` with `R1ValGe p (1/p²) (U - asExtEmbed p y)`!
    have hD_ge1 : R1ValGe p (1 / (p : ℚ) ^ 1) D := by simpa [pow_one] using hD_ge
    obtain ⟨y, hy_ge⟩ := tauP_fix_mod_pow_descent p 1 le_rfl hD_ge1
    set R := U - asExtEmbed p y
    have hR_pow0 : R ^ (p ^ n) = 0 := by
      have hge1 : (1 : ℚ) ≤ ((p ^ n : ℕ) : ℚ) * (1 / (p : ℚ) ^ (1 + 1)) := by
        have hpn_ge : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n := pow_le_pow_right₀ (by linarith) hn
        push_cast
        rw [mul_one_div, le_div_iff₀ (pow_pos hp_pos 2)]; linarith
      exact (r1ValGe_one_iff_eq_zero p).mp (r1ValGe_mono p hge1 (r1ValGe_pow_w11 p hy_ge (p ^ n)))
    -- Step 4: `r := a * (1 + y) - y ^ (p^n)` has `asExtEmbed p r = -(asExtEmbed p a * R)` -> `R1ValGe p (1/p + 1/p²) r`!
    set r := a * (1 + y) - y ^ (p ^ n)
    have hphi_r : asExtEmbed p r = -(asExtEmbed p a * R) := by
      dsimp only [r, R]
      rw [map_sub, map_mul, map_add, map_one, map_pow]
      have hU_eq : U = asExtEmbed p y + R := by dsimp only [R]; ring
      have hU2 : (asExtEmbed p y) ^ (p ^ n) = asExtEmbed p a * (1 + asExtEmbed p y) + asExtEmbed p a * R := by
        have h1 := hU
        rw [hU_eq, r1_add_pow_prime_pow_w11, hR_pow0, add_zero] at h1
        rw [h1]; ring
      linear_combination -hU2
    have hphi_r_ge : R1ValGe p (1 / (p : ℚ) + 1 / (p : ℚ) ^ 2) (asExtEmbed p r) := by
      rw [hphi_r]; exact r1ValGe_neg_w11 p (r1ValGe_mul p hphi_a_ge (by simpa using hy_ge))
    have hr_ge : R1ValGe p (1 / (p : ℚ) + 1 / (p : ℚ) ^ 2) r := by
      by_contra hnot
      have hr_ne : r ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p _)
      obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero p hr_ne
      have hq_lt : q < 1 / (p : ℚ) + 1 / (p : ℚ) ^ 2 := by
        by_contra hge; push Not at hge
        exact hnot fun s _ hs => hlead.2 s (by linarith)
      have hlead_phi := (asExtEmbed_preserves_leadingVal p r).mpr hlead
      exact hlead_phi.1 (hphi_r_ge q hq1 hq_lt)
    -- Step 5: Since `1/p + 1/p² > tameCutoff p n`, apply `R1_tame_En_hensel_solve` in ONE step!
    have hgap : tameCutoff p n < 1 / (p : ℚ) + 1 / (p : ℚ) ^ 2 := by
      have hpn_ge : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n := pow_le_pow_right₀ (by linarith) hn
      have hpn_gt1 : (1 : ℚ) < (p : ℚ) ^ n := by nlinarith
      have hden : (0 : ℚ) < (p : ℚ) * ((p : ℚ) ^ n - 1) := mul_pos hp_pos (by linarith)
      have hsub : tameCutoff p n - 1 / (p : ℚ) = 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) := by
        unfold tameCutoff; field_simp [hp_pos.ne', (show (p : ℚ) ^ n - 1 ≠ 0 by linarith)]; ring
      have hfrac : 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) < 1 / (p : ℚ) ^ 2 := by
        rw [div_lt_div_iff₀ hden (pow_pos hp_pos 2), one_mul, one_mul]
        nlinarith
      linarith
    have hε : 0 < (1 / (p : ℚ) + 1 / (p : ℚ) ^ 2) - tameCutoff p n := by linarith
    have hr_ge' : R1ValGe p (tameCutoff p n + ((1 / (p : ℚ) + 1 / (p : ℚ) ^ 2) - tameCutoff p n)) r := by
      simpa using hr_ge
    obtain ⟨η, hη⟩ := R1_tame_En_hensel_solve p n hn ha hε hr_ge'
    refine ⟨y + η, ?_⟩
    rw [r1_add_pow_prime_pow_w11]
    dsimp only [r] at hη
    linear_combination hη
  · rintro ⟨U, hU⟩
    refine ⟨asExtEmbed p U, ?_⟩
    rw [← map_pow, hU, map_mul, map_add, map_one]

/-- **HEADLINE THEOREM 1F (All-Prime, All-`n ≥ 2`, Arbitrary-`a` Global `TameEnPred` Equivalence Between `RCrit p` and `R1Quot p`):**
For EVERY prime `p ≥ 2`, EVERY `n ≥ 2`, and EVERY `a ∈ IsInvPElem p (R1Quot p)`:
`TameEnPred p n (RCrit p) (toRCrit p 0 a) ↔ TameEnPred p n (R1Quot p) a`! -/
theorem TameEnPred_RCrit_iff_R1 (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    {a : R1Quot p} (ha : IsInvPElem p (R1Quot p) a) :
    TameEnPred p n (RCrit p) (toRCrit p 0 a) ↔ TameEnPred p n (R1Quot p) a := by
  have hiter_iff : ∀ K : ℕ, TameEnPred p n (R1Quot p) (asExtIter p K a) ↔ TameEnPred p n (R1Quot p) a := by
    intro K; induction K with
    | zero => rfl
    | succ K ih =>
      rw [asExtIter_succ, TameEnPred_asExtEmbed_iff p n hn (asExtIter_isInvPElem p K ha), ih]
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨K, u, rfl⟩ := exists_toRCrit p U
    have hlift : toRCrit p 0 a = toRCrit p K (asExtIter p K a) := by
      change mkRCrit p 0 a = mkRCrit p K (asExtIter p K a)
      rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
    rw [hlift, ← map_pow, ← map_one (toRCrit p K), ← map_add, ← map_mul] at hU
    exact (hiter_iff K).mp ⟨u, toRCrit_injective p K hU⟩
  · rintro ⟨U, hU⟩
    refine ⟨toRCrit p 0 U, ?_⟩
    rw [← map_pow, hU, map_mul, map_add, map_one]

end AllPrimeGaloisAndTameEn

/-! ## Section 2: All-Prime Reverse `L_wild`-Embedding `psiUltra p : R1Quot p →+* RCritUltra p` & All-Prime `Σ_1(L_wild)` / `Π_1(L_wild)` (`Σ_2`–`Π_2`) Equivalence -/

section AllPrimePsiUltraAndLWildEquiv

/-- All-prime growing non-`p`-divisible ray numerator `psiQ p m := p * (m + 1) + 1 ≥ 3`. -/
def psiQ (p m : ℕ) : ℕ := p * (m + 1) + 1

private theorem psiQ_ndvd (p m : ℕ) [Fact p.Prime] : ¬ (p ∣ psiQ p m) := by
  intro hdiv
  have hp_prime : p.Prime := Fact.out
  exact hp_prime.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p (m + 1))).mp hdiv)

private theorem psiQ_ge_three (p m : ℕ) [Fact p.Prime] : 3 ≤ psiQ p m := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold psiQ; nlinarith

private theorem psiQ_two_mul_le_pow (p m : ℕ) [Fact p.Prime] :
    2 * psiQ p m ≤ p ^ (m + 3) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction m with
  | zero =>
    unfold psiQ
    have h1 : p ^ 3 = p * p * p := by ring
    rw [h1]; nlinarith
  | succ m ih =>
    unfold psiQ at ih ⊢
    have hpow : p ^ (m + 1 + 3) = p * p ^ (m + 3) := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ, mul_comm]
    have h2p : 2 * p ≤ p ^ (m + 3) := by
      have h1 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
      have h2 : p * p = p ^ 2 := by ring
      have h3 : p ^ 2 ≤ p ^ (m + 3) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      omega
    rw [hpow]; nlinarith

/-- Perturbation exponent `psiEpsExp p m = 1 - (p*(m+1) + 1) / p^(m+3) ∈ [1/2, 1)`. -/
def psiEpsExp (p m : ℕ) : ℚ :=
  1 - (psiQ p m : ℚ) / (p : ℚ) ^ (m + 3)

private theorem psiEpsExp_ge_half (p m : ℕ) [Fact p.Prime] :
    (1 : ℚ) / 2 ≤ psiEpsExp p m := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold psiEpsExp
  have hle : (2 : ℚ) * (psiQ p m : ℚ) ≤ (p : ℚ) ^ (m + 3) := by
    exact_mod_cast psiQ_two_mul_le_pow p m
  have hdiv : (psiQ p m : ℚ) / (p : ℚ) ^ (m + 3) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (pow_pos hp_pos (m + 3)) (by norm_num)]; linarith
  linarith

private theorem psiEpsExp_pos (p m : ℕ) [Fact p.Prime] : 0 < psiEpsExp p m := by
  linarith [psiEpsExp_ge_half p m]

private theorem psiEpsExp_lt_one (p m : ℕ) [Fact p.Prime] : psiEpsExp p m < 1 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq_pos : (0 : ℚ) < (psiQ p m : ℚ) := by
    have := psiQ_ge_three p m; exact_mod_cast (by omega : 0 < psiQ p m)
  unfold psiEpsExp
  linarith [div_pos hq_pos (pow_pos hp_pos (m + 3))]

private theorem psiEpsExp_isZInvP (p m : ℕ) [Fact p.Prime] : IsZInvP p (psiEpsExp p m) :=
  isZInvP_sub (isZInvP_one p) ⟨psiQ p m, m + 3, by simp⟩

/-- Infinitesimal-limit square-zero perturbation monomial `ε_m = t^{1 - (p*(m+1)+1)/p^{m+3}} ∈ R1Quot p`. -/
def psiEpsR1 (p m : ℕ) [Fact p.Prime] : R1Quot p :=
  monomR1 p (psiEpsExp p m) (psiEpsExp_pos p m).le (psiEpsExp_isZInvP p m)

theorem psiEpsR1_sq (p m : ℕ) [Fact p.Prime] : psiEpsR1 p m ^ 2 = 0 := by
  unfold psiEpsR1; rw [monomR1_pow_w11]
  apply monomR1_eq_zero_of_ge_one_w11
  have := psiEpsExp_ge_half p m
  push_cast; linarith

/-- Generator `psiGen p m n = t^{1/p^n} * (1 + t^{psiEpsExp p m / p^n})` of `psiMap p m`. -/
def psiGen (p m : ℕ) [Fact p.Prime] (n : ℕ) : R1Quot p :=
  monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n) *
    (1 + monomR1 p (psiEpsExp p m / (p : ℚ) ^ n)
      (by have := (psiEpsExp_pos p m).le; positivity)
      (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) n))

private theorem psiGen_zero (p m : ℕ) [Fact p.Prime] : psiGen p m 0 = 0 := by
  unfold psiGen
  have ht0 : monomR1 p (1 / (p : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow_w11 p 0) = 0 :=
    monomR1_eq_zero_of_ge_one_w11 p _ _ (by simp)
  rw [ht0, zero_mul]

private theorem psiGen_pow (p m : ℕ) [Fact p.Prime] (n : ℕ) :
    psiGen p m (n + 1) ^ p = psiGen p m n := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold psiGen
  rw [mul_pow, monomR1_inv_pow_succ_pow, add_pow_char, one_pow, monomR1_pow_w11]
  congr 2; unfold monomR1; rw [mkR1_eq_iff]
  have heq : (p : ℚ) * (psiEpsExp p m / (p : ℚ) ^ (n + 1)) = psiEpsExp p m / (p : ℚ) ^ n := by
    rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos n).ne']
  rw [heq]; exact truncEq_refl _

/-- **All-Prime Herbrand-Window Ring Endomorphism `psiMap p m : R1Quot p →+* R1Quot p`:**
Sends `t^{1/p^n} ↦ t^{1/p^n} * (1 + t^{(1 - (p*(m+1)+1)/p^{m+3})/p^n})` for every prime `p ≥ 2` and `m : ℕ`! -/
def psiMap (p m : ℕ) [Fact p.Prime] : R1Quot p →+* R1Quot p :=
  mkR1Endo p (psiGen p m) (psiGen_zero p m) (psiGen_pow p m)

theorem psiMap_inv_pow (p m n : ℕ) [Fact p.Prime] :
    psiMap p m (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)) =
    psiGen p m n :=
  mkR1Endo_inv_pow p (psiGen p m) (psiGen_zero p m) (psiGen_pow p m) n

theorem psiMap_monomR1 (p m a n : ℕ) [Fact p.Prime]
    (hnn : 0 ≤ (a : ℚ) / (p : ℚ) ^ n) (hzp : IsZInvP p ((a : ℚ) / (p : ℚ) ^ n)) :
    psiMap p m (monomR1 p ((a : ℚ) / (p : ℚ) ^ n) hnn hzp) = psiGen p m n ^ a :=
  mkR1Endo_monomR1 p (psiGen p m) (psiGen_zero p m) (psiGen_pow p m) a n hnn hzp

theorem psiMap_mkScalar (p m : ℕ) [Fact p.Prime] (c : ZMod p) :
    psiMap p m (mkScalar p c) = mkScalar p c :=
  ringHom_mkScalar_w11 p (psiMap p m) c

private theorem psiGen_pow_leading (p m n a : ℕ) [Fact p.Prime]
    (hlt : (a : ℚ) / (p : ℚ) ^ n < 1) :
    HasLeadingVal p ((a : ℚ) / (p : ℚ) ^ n) hlt (psiGen p m n ^ a) ∧
    r1Coeff p ((a : ℚ) / (p : ℚ) ^ n) hlt (psiGen p m n ^ a) = 1 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have heps_pos : 0 < psiEpsExp p m / (p : ℚ) ^ n := div_pos (psiEpsExp_pos p m) (pow_pos hp_pos n)
  let g := monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w11 p n)
  let e := monomR1 p (psiEpsExp p m / (p : ℚ) ^ n) heps_pos.le (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) n)
  have hga : g ^ a = monomR1 p ((a : ℚ) / (p : ℚ) ^ n) (by positivity) ⟨a, n, by simp⟩ := by
    dsimp only [g]; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
    have : (a : ℚ) * (1 / (p : ℚ) ^ n) = (a : ℚ) / (p : ℚ) ^ n := by ring
    rw [this]; exact truncEq_refl _
  have h1e : ∀ k : ℕ, ∃ rem : R1Quot p, (1 + e) ^ k = 1 + rem ∧ R1ValGe p (psiEpsExp p m / (p : ℚ) ^ n) rem := by
    have he_ge : R1ValGe p (psiEpsExp p m / (p : ℚ) ^ n) e := r1ValGe_of_monom_w11 p _ _ _
    intro k
    induction k with
    | zero => exact ⟨0, by simp, r1ValGe_zero p _⟩
    | succ k ih =>
      obtain ⟨rem, hrem_eq, hrem_ge⟩ := ih
      refine ⟨rem + e + rem * e, ?_, ?_⟩
      · rw [pow_succ, hrem_eq]; ring
      · exact r1ValGe_add p (r1ValGe_add p hrem_ge he_ge)
          (r1ValGe_mono p (by linarith) (r1ValGe_mul p hrem_ge he_ge))
  obtain ⟨rem, hrem_eq, hrem_ge⟩ := h1e a
  have hdecomp : psiGen p m n ^ a = g ^ a + g ^ a * rem := by
    unfold psiGen; rw [mul_pow]; change g ^ a * (1 + e) ^ a = g ^ a + g ^ a * rem
    rw [hrem_eq]; ring
  have hga_ge : R1ValGe p ((a : ℚ) / (p : ℚ) ^ n) (g ^ a) := by
    rw [hga]; exact r1ValGe_of_monom_w11 p _ _ _
  have htail_ge : R1ValGe p ((a : ℚ) / (p : ℚ) ^ n + psiEpsExp p m / (p : ℚ) ^ n) (g ^ a * rem) :=
    r1ValGe_mul p hga_ge hrem_ge
  have hcoeff_ga : r1Coeff p ((a : ℚ) / (p : ℚ) ^ n) hlt (g ^ a) = 1 := by
    rw [hga]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
  have hcoeff : r1Coeff p ((a : ℚ) / (p : ℚ) ^ n) hlt (psiGen p m n ^ a) = 1 := by
    rw [hdecomp, r1Coeff_add, hcoeff_ga, htail_ge _ hlt (by linarith), add_zero]
  refine ⟨⟨by rw [hcoeff]; exact one_ne_zero, fun q hq => ?_⟩, hcoeff⟩
  rw [hdecomp, r1Coeff_add, hga_ge q (lt_trans hq hlt) hq,
    htail_ge q (lt_trans hq hlt) (by linarith), add_zero]

/-- **THEOREM 2A (`psiMap p m` Preserves Leading Valuation & Coefficient Exactly):**
For EVERY prime `p ≥ 2`, `m : ℕ`, and `x : R1Quot p`, `psiMap p m` preserves leading valuation
and leading coefficient identically! -/
theorem psiMap_preserves_leadingVal (p m : ℕ) [Fact p.Prime] {q : ℚ} {hq1 : q < 1} {x : R1Quot p}
    (hx : HasLeadingVal p q hq1 x) :
    HasLeadingVal p q hq1 (psiMap p m x) ∧ r1Coeff p q hq1 (psiMap p m x) = r1Coeff p q hq1 x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨M, hM⟩ := exists_inR1Layer p x
  obtain ⟨r₀, hr₀_eq⟩ := hM q hq1 hx.1
  have hr₀_lt : r₀ < p ^ M := by
    have : (r₀ : ℚ) < (p : ℚ) ^ M := by rwa [← div_lt_one (pow_pos hp_pos M), ← hr₀_eq]
    exact_mod_cast this
  have hx_exp := eq_sum_of_inR1Layer p M hM
  have hpsi_exp : psiMap p m x = ∑ r : Fin (p ^ M),
      mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M)
        (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt) x) * psiGen p m M ^ r.1 := by
    conv_lhs => rw [hx_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, psiMap_mkScalar, map_pow]
    have hg : monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩ =
        monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w11 p M) := rfl
    rw [hg, psiMap_inv_pow]
  have hcoeff_at : r1Coeff p q hq1 (psiMap p m x) = r1Coeff p q hq1 x := by
    rw [hpsi_exp, r1Coeff_sum_w11]
    rw [Finset.sum_eq_single (⟨r₀, hr₀_lt⟩ : Fin (p ^ M))]
    · rw [r1Coeff_mkScalar_mul_w11]
      have hr₀_lt1 : (r₀ : ℚ) / (p : ℚ) ^ M < 1 := by rw [← hr₀_eq]; exact hq1
      have h1 := (psiGen_pow_leading p m M r₀ hr₀_lt1).2
      rw [r1Coeff_congr_w11 p hq1 hr₀_lt1 hr₀_eq, h1, mul_one]
      exact r1Coeff_congr_w11 p hr₀_lt1 hq1 hr₀_eq.symm x
    · intro r _ hne
      rw [r1Coeff_mkScalar_mul_w11]
      have hne_nat : r.1 ≠ r₀ := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hlt_q : (r.1 : ℚ) / (p : ℚ) ^ M < q := by
          rw [hr₀_eq]; apply div_lt_div_of_pos_right _ (pow_pos hp_pos M); exact_mod_cast hlt
        rw [hx.2 _ hlt_q, zero_mul]
      · have hgt_q : q < (r.1 : ℚ) / (p : ℚ) ^ M := by
          rw [hr₀_eq]; apply div_lt_div_of_pos_right _ (pow_pos hp_pos M); exact_mod_cast hgt
        have hlt1 : (r.1 : ℚ) / (p : ℚ) ^ M < 1 := by
          rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt
        rw [(psiGen_pow_leading p m M r.1 hlt1).1.2 q hgt_q, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ (⟨r₀, hr₀_lt⟩ : Fin (p ^ M))) hnot
  refine ⟨⟨by rw [hcoeff_at]; exact hx.1, fun s hs => ?_⟩, hcoeff_at⟩
  rw [hpsi_exp, r1Coeff_sum_w11]
  apply Finset.sum_eq_zero; intro r _
  rw [r1Coeff_mkScalar_mul_w11]
  by_cases hlt : (r.1 : ℚ) / (p : ℚ) ^ M < q
  · rw [hx.2 _ hlt, zero_mul]
  · have hlt1 : (r.1 : ℚ) / (p : ℚ) ^ M < 1 := by
      rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt
    rw [(psiGen_pow_leading p m M r.1 hlt1).1.2 s (lt_of_lt_of_le hs (not_lt.mp hlt)), mul_zero]

theorem psiMap_injective (p m : ℕ) [Fact p.Prime] : Function.Injective (psiMap p m) := by
  intro x y hxy
  by_contra hne
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero p hsub_ne
  have hlead_psi := (psiMap_preserves_leadingVal p m hlead).1
  have h0 : psiMap p m (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact hlead_psi.1 (h0 ▸ r1Coeff_zero p q hq1)

theorem psiMap_preserves_dvd (p m : ℕ) [Fact p.Prime] (x y : R1Quot p) :
    psiMap p m x ∣ psiMap p m y ↔ x ∣ y := by
  constructor
  · intro hdvd
    by_cases hx0 : x = 0
    · subst hx0; rw [map_zero, zero_dvd_iff] at hdvd
      have hy0 : y = 0 := psiMap_injective p m (by rw [hdvd, map_zero])
      rw [hy0]
    · by_cases hy0 : y = 0
      · rw [hy0]; exact dvd_zero x
      · obtain ⟨qx, hqx1, _, _, hlx⟩ := exists_leadingVal_of_ne_zero p hx0
        obtain ⟨qy, hqy1, _, _, hly⟩ := exists_leadingVal_of_ne_zero p hy0
        have hlx' := (psiMap_preserves_leadingVal p m hlx).1
        have hly' := (psiMap_preserves_leadingVal p m hly).1
        have hle : qx ≤ qy := by
          rw [R1_dvd_iff_valGe] at hdvd
          have hge := hdvd.2 qx hqx1 hlx'
          by_contra hlt; exact hly'.1 (hge qy hqy1 (not_le.mp hlt))
        rw [R1_dvd_iff_valGe]
        refine ⟨fun h => (hx0 h).elim, fun a ha1 halead => ?_⟩
        rw [leadingVal_unique p halead hlx]
        intro r _ hr; exact hly.2 r (lt_of_lt_of_le hr hle)
  · rintro ⟨w, rfl⟩; exact ⟨psiMap p m w, map_mul _ _ _⟩

theorem psiMap_preserves_isInvPElem (p m : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) : IsInvPElem p (R1Quot p) (psiMap p m a) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact hp_gt1
  have hlead := (psiMap_preserves_leadingVal p m (isInvPElem_R1_hasLeadingVal_w11 p ha)).1
  refine ⟨fun h0 => hlead.1 (h0 ▸ r1Coeff_zero p _ h1p_lt1),
    by rw [← map_pow, ha.2.1, map_zero], fun y hy => ?_⟩
  rw [R1_dvd_iff_valGe]
  refine ⟨fun h0 => (hlead.1 (h0 ▸ r1Coeff_zero p _ h1p_lt1)).elim, fun b hb1 hblead => ?_⟩
  rw [leadingVal_unique p hblead hlead]
  have hy_ge : R1ValGe p (1 / (p : ℚ)) y := by
    have hpow := (r1ValGe_one_iff_eq_zero p).mpr hy
    have hmul : R1ValGe p ((p : ℚ) * (1 / (p : ℚ))) (y ^ p) := by
      rwa [mul_one_div_cancel hp_pos.ne']
    exact r1ValGe_of_pow_prime_valGe p le_rfl hmul
  exact hy_ge

/-- **All-Prime Reverse Ultrapower Embedding `psiUltra p : R1Quot p →+* RCritUltra p`:**
Sends `x ∈ R1Quot p` to `[m ↦ toRCrit p 0 (psiMap p m x)] ∈ RCritUltra p`! -/
def psiUltra (p : ℕ) [Fact p.Prime] : R1Quot p →+* RCritUltra p where
  toFun x := ((fun m => toRCrit p 0 (psiMap p m x)) : RCritUltra p)
  map_one' := by
    apply Filter.Germ.coe_eq.mpr; filter_upwards with m; simp
  map_mul' x y := by
    apply Filter.Germ.coe_eq.mpr; filter_upwards with m; simp
  map_zero' := by
    apply Filter.Germ.coe_eq.mpr; filter_upwards with m; simp
  map_add' x y := by
    apply Filter.Germ.coe_eq.mpr; filter_upwards with m; simp

theorem psiUltra_injective (p : ℕ) [Fact p.Prime] : Function.Injective (psiUltra p) := by
  intro x y hxy
  obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp hxy).exists
  exact psiMap_injective p m (toRCrit_injective p 0 hm)

theorem psiUltra_preserves_dvd (p : ℕ) [Fact p.Prime] (x y : R1Quot p) :
    psiUltra p x ∣ psiUltra p y ↔ x ∣ y := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨fw, rfl⟩ := Quotient.exists_rep w
    obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp hw).exists
    have hdvd_rc : toRCrit p 0 (psiMap p m x) ∣ toRCrit p 0 (psiMap p m y) := ⟨fw m, hm⟩
    exact (psiMap_preserves_dvd p m x y).mp ((toRCrit_preserves_dvd p 0 _ _).mp hdvd_rc)
  · rintro ⟨w, rfl⟩; exact ⟨psiUltra p w, map_mul _ _ _⟩

private theorem toRCrit0_isInvPElem_w11 (p : ℕ) [Fact p.Prime] {u : R1Quot p}
    (hu : IsInvPElem p (R1Quot p) u) : IsInvPElem p (RCrit p) (toRCrit p 0 u) := by
  refine ⟨fun h0 => hu.1 (toRCrit_injective p 0 (by rw [map_zero]; exact h0)),
    by rw [← map_pow, hu.2.1, map_zero], fun y hy => ?_⟩
  obtain ⟨m, v, rfl⟩ := exists_toRCrit p y
  have h1 : toRCrit p 0 u = toRCrit p m (asExtIter p m u) := by
    change mkRCrit p 0 _ = mkRCrit p m _; rw [mkRCrit_eq_iff]
    exact ⟨m, Nat.zero_le m, le_rfl, by simp [asExtIter_zero]⟩
  rw [h1, toRCrit_preserves_dvd]
  have hv0 : v ^ p = 0 := toRCrit_injective p m (by rw [map_pow, hy, map_zero])
  exact (asExtIter_isInvPElem p m hu).2.2 v hv0

theorem psiUltra_preserves_isInvPElem_iff (p : ℕ) [Fact p.Prime] (a : R1Quot p) :
    IsInvPElem p (RCritUltra p) (psiUltra p a) ↔ IsInvPElem p (R1Quot p) a := by
  constructor
  · intro h
    refine ⟨fun h0 => h.1 (by rw [h0, map_zero]),
      psiUltra_injective p (by rw [map_pow, map_zero]; exact h.2.1), fun y hy => ?_⟩
    rw [← psiUltra_preserves_dvd p a y]
    exact h.2.2 (psiUltra p y) (by rw [← map_pow, hy, map_zero])
  · intro ha
    have hcoord : ∀ m, IsInvPElem p (RCrit p) (toRCrit p 0 (psiMap p m a)) :=
      fun m => toRCrit0_isInvPElem_w11 p (psiMap_preserves_isInvPElem p m ha)
    refine ⟨fun h0 => ?_, Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun m => (hcoord m).2.1), ?_⟩
    · obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp h0).exists; exact (hcoord m).1 hm
    · intro y hy
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        have hev : ∀ᶠ m in (omegaUltra : Filter ℕ), (fy m) ^ p = 0 := by
          rw [germ_coe_pow_w11] at hy; exact Filter.Germ.coe_eq.mp hy
        classical
        have hdiv : ∀ m, (fy m) ^ p = 0 → ∃ q, fy m = toRCrit p 0 (psiMap p m a) * q :=
          fun m hm => (hcoord m).2.2 (fy m) hm
        let qSeq : ℕ → RCrit p := fun m => if h : (fy m) ^ p = 0 then Classical.choose (hdiv m h) else 0
        refine ⟨(qSeq : RCritUltra p), Filter.Germ.coe_eq.mpr (hev.mono fun m hm => ?_)⟩
        dsimp only [qSeq]; rw [dite_eq_left hm]; exact Classical.choose_spec (hdiv m hm)

/-! ### Part 2A: All-Prime Ray-Separation & Exact Binary Artin–Schreier Reflection (`psiUltra_inH_iff`) -/

private def poleMonomW11 (p N m : ℕ) [Fact p.Prime] : R1Quot p :=
  if h : m ≤ p ^ N then
    monomR1 p (1 - (m : ℚ) / (p : ℚ) ^ N)
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hle : (m : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast h
        linarith [(div_le_one (pow_pos hp_pos N)).mpr hle])
      (isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩)
  else 0

private theorem poleMonomW11_eq (p N m : ℕ) [Fact p.Prime] (hm : m ≤ p ^ N) :
    poleMonomW11 p N m =
      monomR1 p (1 - (m : ℚ) / (p : ℚ) ^ N)
        (by
          have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
          have hle : (m : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast hm
          linarith [(div_le_one (pow_pos hp_pos N)).mpr hle])
        (isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩) :=
  dite_eq_left hm

private theorem r1_layer_monom_reduce_mod_H_w11 (p N : ℕ) [Fact p.Prime] (hN : 1 ≤ N) :
    ∀ s : ℕ, 1 ≤ s → s ≤ p ^ N →
      ∃ m : ℕ, 1 ≤ m ∧ m < p ^ N ∧ ¬ (p ∣ m) ∧
        InH p (poleMonomW11 p N s - poleMonomW11 p N m) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs1 hspN
    by_cases htop : s = p ^ N
    · subst htop
      have h1lt : 1 < p ^ N := one_lt_pow₀ hp_prime.one_lt (by omega)
      refine ⟨1, le_rfl, h1lt, hp_prime.not_dvd_one, ?_⟩
      have hshift := R1_finite_ray_shift p N
      have h1eq : poleMonomW11 p N (p ^ N) = 1 := by
        rw [poleMonomW11_eq p N (p ^ N) le_rfl]; unfold monomR1
        rw [show (1 : R1Quot p) = mkR1 p 1 (inR1_one p) from rfl, mkR1_eq_iff]
        push_cast; rw [div_self (pow_pos hp_pos N).ne', sub_self]; exact truncEq_refl _
      have htop_eq : poleMonomW11 p N 1 = topEndR1 p N := by
        rw [poleMonomW11_eq p N 1 h1lt.le]; unfold monomR1 topEndR1; rw [mkR1_eq_iff]; simp; exact truncEq_refl _
      rw [h1eq, htop_eq]; exact ⟨_, hshift⟩
    · have hs_lt : s < p ^ N := lt_of_le_of_ne hspN htop
      by_cases hdiv : p ∣ s
      · rcases hdiv with ⟨s', hs'⟩
        have hs'_pos : 1 ≤ s' := by
          by_contra h0; push Not at h0
          have : s' = 0 := by omega
          rw [this, mul_zero] at hs'; omega
        have hs'_lt : s' < s := by have : 2 ≤ p := hp_prime.two_le; nlinarith
        obtain ⟨m, hm1, hmlt, hmnd, hmH⟩ := ih s' hs'_lt hs'_pos (le_trans hs'_lt.le hspN)
        refine ⟨m, hm1, hmlt, hmnd, ?_⟩
        have hstep_nn : 0 ≤ (1 : ℚ) / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N := by
          have hps' : (p : ℚ) * (s' : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast (show p * s' ≤ p ^ N by omega)
          have h1 : (s' : ℚ) / (p : ℚ) ^ N ≤ 1 / (p : ℚ) := by
            rw [div_le_div_iff₀ (pow_pos hp_pos N) hp_pos, one_mul, mul_comm]; exact hps'
          linarith
        let z := monomR1 p ((1 : ℚ) / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N) hstep_nn
          (isZInvP_sub ⟨1, 1, by simp⟩ ⟨s', N, by simp⟩)
        have hz_eq : z ^ p - betaR1 p * z = poleMonomW11 p N s - poleMonomW11 p N s' := by
          have hzp : z ^ p = poleMonomW11 p N s := by
            rw [poleMonomW11_eq p N s hspN]; dsimp only [z]; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
            have heq : (p : ℚ) * (1 / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N) = 1 - (s : ℚ) / (p : ℚ) ^ N := by
              have hscast : (s : ℚ) = (p : ℚ) * (s' : ℚ) := by exact_mod_cast hs'
              rw [hscast]; field_simp [hp_pos.ne', (pow_pos hp_pos N).ne']
            rw [heq]; exact truncEq_refl _
          have hβz : betaR1 p * z = poleMonomW11 p N s' := by
            rw [poleMonomW11_eq p N s' (le_trans hs'_lt.le hspN)]; dsimp only [z]; unfold betaR1 monomR1
            rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
            have heq : 1 - (1 : ℚ) / (p : ℚ) + ((1 : ℚ) / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N) =
                1 - (s' : ℚ) / (p : ℚ) ^ N := by ring
            rw [heq]; exact truncEq_refl _
          rw [hzp, hβz]
        have hsum := inH_add p ⟨z, hz_eq⟩ hmH
        rwa [sub_add_sub_cancel] at hsum
      · exact ⟨s, hs1, hs_lt, hdiv, by rw [sub_self]; exact inH_zero p⟩

private theorem r1_reduce_mod_H_and_scalar_w11 (p : ℕ) [Fact p.Prime] (c : R1Quot p) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (lam : ZMod p) (a : ℕ → ZMod p),
      InH p ((c - mkScalar p lam) -
        ∑ m ∈ (Finset.range (p ^ N)).filter (fun m => 2 ≤ m ∧ ¬ (p ∣ m)),
          mkScalar p (a m) * poleMonomW11 p N m) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  obtain ⟨M, hM⟩ := exists_inR1Layer p c
  let N := max M 1
  have hN1 : 1 ≤ N := le_max_right M 1
  have hcN : InR1Layer p N c := inR1Layer_mono p (le_max_left M 1) hM
  have hred : ∀ r : Fin (p ^ N), ∃ m : ℕ, 1 ≤ m ∧ m < p ^ N ∧ ¬ (p ∣ m) ∧
      InH p (monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w11 p N) ^ (r : ℕ) - poleMonomW11 p N m) := by
    intro r
    let s := p ^ N - r.1
    obtain ⟨m, hm1, hmlt, hmnd, hmH⟩ := r1_layer_monom_reduce_mod_H_w11 p N hN1 s (by omega) (Nat.sub_le _ _)
    refine ⟨m, hm1, hmlt, hmnd, ?_⟩
    have hpow_eq : monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w11 p N) ^ (r : ℕ) =
        poleMonomW11 p N s := by
      rw [poleMonomW11_eq p N s (Nat.sub_le _ _), monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
      have hsc : (s : ℚ) = (p : ℚ) ^ N - (r.1 : ℚ) := by
        dsimp only [s]; rw [Nat.cast_sub r.2.le]; push_cast; rfl
      have heq : (r.1 : ℚ) * (1 / (p : ℚ) ^ N) = 1 - (s : ℚ) / (p : ℚ) ^ N := by
        rw [hsc]; field_simp [(pow_pos hp_pos N).ne']; ring
      rw [heq]; exact truncEq_refl _
    rwa [hpow_eq]
  choose mOf hm1 hmlt hmnd hmH using hred
  let coeffOf (r : Fin (p ^ N)) : ZMod p :=
    r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ N)
      (by rw [div_lt_one (pow_pos hp_pos N)]; exact_mod_cast r.2) c
  let b (m : ℕ) : ZMod p := ∑ r ∈ Finset.univ.filter (fun r : Fin (p ^ N) => mOf r = m), coeffOf r
  have hsum_red : InH p (c - ∑ m ∈ (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m)),
      mkScalar p (b m) * poleMonomW11 p N m) := by
    have h1 : InH p (∑ r : Fin (p ^ N),
        mkScalar p (coeffOf r) *
          (monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w11 p N) ^ (r : ℕ) - poleMonomW11 p N (mOf r))) :=
      inH_sum p _ _ fun r _ => inH_smul p (coeffOf r) (hmH r)
    have hsplit : (∑ r : Fin (p ^ N),
        mkScalar p (coeffOf r) *
          (monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w11 p N) ^ (r : ℕ) - poleMonomW11 p N (mOf r))) =
        c - ∑ r : Fin (p ^ N), mkScalar p (coeffOf r) * poleMonomW11 p N (mOf r) := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; congr 1
      exact (eq_sum_of_inR1Layer p N hcN).symm
    rw [hsplit] at h1
    have hgroup : (∑ r : Fin (p ^ N), mkScalar p (coeffOf r) * poleMonomW11 p N (mOf r)) =
        ∑ m ∈ (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m)),
          mkScalar p (b m) * poleMonomW11 p N m := by
      have hmaps : ∀ r ∈ (Finset.univ : Finset (Fin (p ^ N))),
          mOf r ∈ (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m)) := fun r _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hmlt r), hm1 r, hmnd r⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun r => mkScalar p (coeffOf r) * poleMonomW11 p N (mOf r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsc_sum : ∀ s : Finset (Fin (p ^ N)),
          mkScalar p (∑ r ∈ s, coeffOf r) = ∑ r ∈ s, mkScalar p (coeffOf r) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [mkScalar_zero]
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mkScalar_add, ih]
      dsimp only [b]; rw [hsc_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rwa [hgroup] at h1
  let S1 := (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m))
  let S2 := (Finset.range (p ^ N)).filter (fun m => 2 ≤ m ∧ ¬ (p ∣ m))
  have h1lt : 1 < p ^ N := one_lt_pow₀ hp_prime.one_lt (by omega)
  have hS1_eq : S1 = insert 1 S2 := by
    ext m; simp only [S1, S2, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, h1, hnd⟩
      by_cases hm1' : m = 1
      · exact Or.inl hm1'
      · exact Or.inr ⟨hlt, by omega, hnd⟩
    · rintro (rfl | ⟨hlt, h2, hnd⟩)
      · exact ⟨h1lt, le_rfl, hp_prime.not_dvd_one⟩
      · exact ⟨hlt, by omega, hnd⟩
  have hE1_H : InH p (poleMonomW11 p N 1 - 1) := by
    rw [poleMonomW11_eq p N 1 h1lt.le]
    have htop_eq : monomR1 p (1 - ((1 : ℕ) : ℚ) / (p : ℚ) ^ N)
        (by have hle : (1 : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast h1lt.le
            linarith [(div_le_one (pow_pos hp_pos N)).mpr hle])
        (isZInvP_sub (isZInvP_one p) ⟨1, N, by simp⟩) = topEndR1 p N := by
      unfold monomR1 topEndR1; rw [mkR1_eq_iff]; simp; exact truncEq_refl _
    rw [htop_eq]
    simpa [neg_sub] using inH_neg p (⟨_, R1_finite_ray_shift p N⟩ : InH p (1 - topEndR1 p N))
  refine ⟨N, hN1, b 1, b, ?_⟩
  have hcomb := inH_add p hsum_red (inH_smul p (b 1) hE1_H)
  have hS1_split : ∑ m ∈ S1, mkScalar p (b m) * poleMonomW11 p N m =
      mkScalar p (b 1) * poleMonomW11 p N 1 + ∑ m ∈ S2, mkScalar p (b m) * poleMonomW11 p N m := by
    rw [hS1_eq, Finset.sum_insert (by simp [S2])]
  change InH p (c - ∑ m ∈ S1, mkScalar p (b m) * poleMonomW11 p N m + mkScalar p (b 1) * (poleMonomW11 p N 1 - 1)) at hcomb
  rw [hS1_split] at hcomb
  have hrew : c - (mkScalar p (b 1) * poleMonomW11 p N 1 + ∑ m ∈ S2, mkScalar p (b m) * poleMonomW11 p N m) +
      mkScalar p (b 1) * (poleMonomW11 p N 1 - 1) =
      (c - mkScalar p (b 1)) - ∑ m ∈ S2, mkScalar p (b m) * poleMonomW11 p N m := by ring
  rwa [hrew] at hcomb

private theorem lin_le_two_pow_half (m : ℕ) : m + 2 ≤ 2 ^ (m / 2 + 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · interval_cases m <;> norm_num
    · have hlt : m - 2 < m := by omega
      have hprev := ih (m - 2) hlt
      have hdiv : (m - 2) / 2 + 1 = m / 2 := by omega
      have hpow : 2 ^ (m / 2 + 2) = 2 * 2 ^ ((m - 2) / 2 + 2) := by
        rw [← pow_succ']; congr 1; omega
      have h2 : 2 ≤ 2 ^ ((m - 2) / 2 + 2) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ (m - 2) / 2 + 2))
      omega

/-- Helper: `asOp_telescoping_ray_sum` lifted cleanly to `InH p (mkR1 p cH hcH)`. -/
private theorem inH_ray_sum_eq_zero (p : ℕ) [Fact p.Prime] {cH : HSeries p} (hcH : InR1 p cH)
    (hInH : InH p (mkR1 p cH hcH)) {δ0 : ℚ} (hlo : (1 : ℚ) / (p : ℚ) < δ0) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∑ n ∈ Finset.range M, cH.coeff (1 - δ0 / (p : ℚ) ^ n) = 0 := by
  obtain ⟨z, hz⟩ := hInH
  obtain ⟨fz, hfz⟩ := Quotient.exists_rep z
  have hfz_in : InR1 p fz.1 := fz.2
  have hz_mk : z = mkR1 p fz.1 hfz_in := hfz.symm
  have hβ_in : InR1 p (tQ p (1 - 1 / (p : ℚ))) :=
    inR1_single (by
      have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
      linarith [(div_lt_one hp_pos).mpr hp_gt1]) (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1
  have hβ_mk : betaR1 p = mkR1 p (tQ p (1 - 1 / (p : ℚ))) hβ_in := rfl
  rw [hz_mk, hβ_mk, ← mkR1_pow, ← mkR1_mul, mkR1_sub_w11, mkR1_eq_iff] at hz
  exact asOp_telescoping_ray_sum p hfz_in hz hlo

/-- Helper: `p`-adic valuation cancellation for exact ray collision equations `A / p^a = B / p^b`. -/
private theorem nat_div_pow_eq_of_ndvd (p a b A B : ℕ) [Fact p.Prime]
    (hA : ¬ (p ∣ A)) (hB : ¬ (p ∣ B))
    (heq : (A : ℚ) / (p : ℚ) ^ a = (B : ℚ) / (p : ℚ) ^ b) :
    A = B ∧ a = b := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hcross : (A : ℚ) * (p : ℚ) ^ b = (B : ℚ) * (p : ℚ) ^ a := by
    rwa [div_eq_div_iff (pow_pos hp_pos a).ne' (pow_pos hp_pos b).ne'] at heq
  have hnat : A * p ^ b = B * p ^ a := by exact_mod_cast hcross
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      have hpow : p ^ b = p ^ a * p ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hpow, ← mul_assoc] at hnat
      have hcancel := Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos a)
        (by linarith [mul_comm (A * p ^ a) (p ^ (b - a)), mul_comm A (p ^ a)] :
          (A * p ^ (b - a)) * p ^ a = B * p ^ a)
      have hp_dvd_B : p ∣ B := hcancel ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) A
      exact hB hp_dvd_B
    · rfl
    · exfalso
      have hpow : p ^ a = p ^ b * p ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [hpow] at hnat
      have hcancel := Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos b)
        (by linarith [mul_comm (B * p ^ b) (p ^ (a - b)), mul_comm B (p ^ b)] :
          A * p ^ b = (B * p ^ (a - b)) * p ^ b)
      have hp_dvd_A : p ∣ A := hcancel.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) B
      exact hA hp_dvd_A
  subst hab
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos a) hnat, rfl⟩

/-- Helper: exact ray-separation arithmetic for Case 2 of `psiMap_as_reflection_eventually`.
No binomial term `j ≥ 1` of `psiMap p m (t^{1 - r/p^N})` can ever land on the ray `1 - rStar / p^n`. -/
private theorem psiMap_ray_collision_impossible (p N m r rStar j n : ℕ) [Fact p.Prime]
    (hr_lt : r < p ^ N) (hr_ndvd : ¬ (p ∣ r))
    (hrStar_lt : rStar < p ^ N) (hrStar_ge2 : 2 ≤ rStar) (hrStar_ndvd : ¬ (p ∣ rStar))
    (hm_2N : 2 * N + 2 ≤ m) (hq_gt_pN : p ^ N < psiQ p m)
    (hq_mul_pN_le : psiQ p m * p ^ N ≤ p ^ (m + 3))
    (hj_le : j ≤ p ^ N - r) (hj0 : j ≠ 0) :
    (1 : ℚ) - (rStar : ℚ) / (p : ℚ) ^ n ≠
      ((p ^ N - r : ℕ) : ℚ) / (p : ℚ) ^ N + (j : ℚ) * (psiEpsExp p m / (p : ℚ) ^ N) := by
  intro hEq
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hexp_sub : 1 - ((((p ^ N - r : ℕ) : ℚ) / (p : ℚ) ^ N) + (j : ℚ) * (psiEpsExp p m / (p : ℚ) ^ N)) =
      ((r : ℚ) - (j : ℚ)) / (p : ℚ) ^ N + (j : ℚ) * (psiQ p m : ℚ) / (p : ℚ) ^ (N + (m + 3)) := by
    unfold psiEpsExp
    rw [Nat.cast_sub hr_lt.le, Nat.cast_pow, pow_add]
    field_simp [(pow_pos hp_pos N).ne', (pow_pos hp_pos (m + 3)).ne']; ring
  have hpos_rhs : (rStar : ℚ) / (p : ℚ) ^ n =
      ((r : ℚ) - (j : ℚ)) / (p : ℚ) ^ N + (j : ℚ) * (psiQ p m : ℚ) / (p : ℚ) ^ (N + (m + 3)) := by
    linarith [hexp_sub, hEq]
  have hj_le_r : j ≤ r := by
    by_contra hgt_r
    have h1 : (j : ℚ) * (psiQ p m : ℚ) ≤ (p : ℚ) ^ (m + 3) := by
      have hjn : j * psiQ p m ≤ p ^ N * psiQ p m := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast le_trans hjn (by rwa [mul_comm])
    have h2 : (r : ℚ) - (j : ℚ) ≤ -1 := by
      have : r + 1 ≤ j := by omega
      have : (r : ℚ) + 1 ≤ (j : ℚ) := by exact_mod_cast this
      linarith
    have hnum_le : ((r : ℚ) - (j : ℚ)) * (p : ℚ) ^ (m + 3) + (j : ℚ) * (psiQ p m : ℚ) ≤ 0 := by
      nlinarith [pow_pos hp_pos (m + 3)]
    have hcomb_eq : ((r : ℚ) - (j : ℚ)) / (p : ℚ) ^ N + (j : ℚ) * (psiQ p m : ℚ) / (p : ℚ) ^ (N + (m + 3)) =
        (((r : ℚ) - (j : ℚ)) * (p : ℚ) ^ (m + 3) + (j : ℚ) * (psiQ p m : ℚ)) / (p : ℚ) ^ (N + (m + 3)) := by
      rw [pow_add]; field_simp [(pow_pos hp_pos N).ne', (pow_pos hp_pos (m + 3)).ne']
    have hle0 : (rStar : ℚ) / (p : ℚ) ^ n ≤ 0 := by
      rw [hpos_rhs, hcomb_eq]; exact div_nonpos_of_nonpos_of_nonneg hnum_le (pow_pos hp_pos _).le
    have hgt0 : (0 : ℚ) < (rStar : ℚ) / (p : ℚ) ^ n :=
      div_pos (by exact_mod_cast (by omega : 0 < rStar)) (pow_pos hp_pos n)
    linarith
  let Nj : ℕ := (r - j) * p ^ (m + 3) + j * psiQ p m
  have hNj_eq : (rStar : ℚ) / (p : ℚ) ^ n = (Nj : ℚ) / (p : ℚ) ^ (N + (m + 3)) := by
    rw [hpos_rhs]; dsimp only [Nj]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hj_le_r, Nat.cast_pow, pow_add]
    field_simp [(pow_pos hp_pos N).ne', (pow_pos hp_pos (m + 3)).ne']
  by_cases hjr : j = r
  · have hNj_val : Nj = r * psiQ p m := by dsimp only [Nj]; rw [hjr, Nat.sub_self, zero_mul, zero_add]
    have hNj_ndvd : ¬ (p ∣ Nj) := by
      rw [hNj_val]; exact hp_prime.not_dvd_mul hr_ndvd (psiQ_ndvd p m)
    have hA := (nat_div_pow_eq_of_ndvd p n (N + (m + 3)) rStar Nj hrStar_ndvd hNj_ndvd hNj_eq).1
    rw [hNj_val] at hA
    have hr_pos : 1 ≤ r := by omega
    have hbig : rStar < r * psiQ p m := by nlinarith
    omega
  · have hj_lt_r : j < r := lt_of_le_of_ne hj_le_r hjr
    have hfac_j : ∃ v j' : ℕ, j = p ^ v * j' ∧ ¬ (p ∣ j') := by
      refine ⟨j.factorization p, j / p ^ (j.factorization p),
        (Nat.mul_div_cancel' (Nat.ordProj_dvd j p)).symm, Nat.not_dvd_ordCompl hp_prime hj0⟩
    obtain ⟨v, j', hj_eq, hj'_ndvd⟩ := hfac_j
    have hj'_pos : 1 ≤ j' := by
      by_contra h0; have : j' = 0 := by omega
      rw [this, mul_zero] at hj_eq; exact hj0 hj_eq
    have hv_lt_N : v < N := by
      by_contra hge
      have h1 : p ^ N ≤ p ^ v := Nat.pow_le_pow_right hp_pos_nat (not_lt.mp hge)
      have h2 : p ^ v ≤ j := by rw [hj_eq]; exact Nat.le_mul_of_pos_right _ hj'_pos
      omega
    let Bj : ℕ := (r - j) * p ^ (m + 3 - v) + j' * psiQ p m
    have hNj_fac : Nj = p ^ v * Bj := by
      dsimp only [Nj, Bj]
      rw [mul_add, ← mul_assoc, mul_comm (p ^ v) (r - j), mul_assoc, ← pow_add,
        Nat.add_sub_cancel' (by omega : v ≤ m + 3), ← mul_assoc, ← hj_eq]
    have hBj_ndvd : ¬ (p ∣ Bj) := by
      dsimp only [Bj]; intro hdiv
      have hterm : p ∣ (r - j) * p ^ (m + 3 - v) :=
        dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      exact hp_prime.not_dvd_mul hj'_ndvd (psiQ_ndvd p m) ((Nat.dvd_add_right hterm).mp hdiv)
    have hBj_eq : (rStar : ℚ) / (p : ℚ) ^ n = (Bj : ℚ) / (p : ℚ) ^ (N + (m + 3) - v) := by
      rw [hNj_eq, hNj_fac, Nat.cast_mul, Nat.cast_pow]
      have hpow : (p : ℚ) ^ (N + (m + 3)) = (p : ℚ) ^ v * (p : ℚ) ^ (N + (m + 3) - v) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow]; field_simp [(pow_pos hp_pos v).ne', (pow_pos hp_pos (N + (m + 3) - v)).ne']
    have hA := (nat_div_pow_eq_of_ndvd p n (N + (m + 3) - v) rStar Bj hrStar_ndvd hBj_ndvd hBj_eq).1
    have hBj_big : p ^ N < Bj := by
      have h1 : p ^ N < p ^ (m + 3 - v) := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
      have h2 : p ^ (m + 3 - v) ≤ (r - j) * p ^ (m + 3 - v) :=
        Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [Bj]; omega
    omega

/-- **HEADLINE THEOREM 2B (All-Prime Exact Ray-Separation & Binary Artin–Schreier Reflection Along `psiMap p m`):**
For EVERY prime `p ≥ 2`, EVERY `a ∈ IsInvPElem p (R1Quot p)`, and EVERY `c ∈ R1Quot p`:
if `¬ InHR1 p a c`, then for all sufficiently large `m`, `toRCrit p 0 (psiMap p m c)` does NOT
lie in `H_{toRCrit p 0 (psiMap p m a)}` inside `RCrit p`! -/
theorem psiMap_as_reflection_eventually (p : ℕ) [Fact p.Prime] {a c : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) (hnot : ¬ InHR1 p a c) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ¬ InHRCrit p (toRCrit p 0 (psiMap p m a)) (toRCrit p 0 (psiMap p m c)) := by
  classical
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp2_nat : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p ha
  change a = tInvPR1 p * (u : R1Quot p) at hu
  let d : R1Quot p := ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p * c
  have hd_notH : ¬ InH p d := by
    intro hH; apply hnot
    change ∃ z, z ^ p - a ^ (p - 1) * z = c
    rw [as_unit_rescale_iff p u hu c]
    rwa [tInvPR1_pow_pred_eq_betaR1]
  -- Helper: unit `v_m = 1 + t^{psiEpsExp p m / p}` satisfies `v_m ^ p = 1 + psiEpsR1 p m`
  -- and `(v_m⁻¹) ^ p = 1 - psiEpsR1 p m`!
  have hunit_eps : ∀ m : ℕ, ∃ v : (R1Quot p)ˣ,
      (v : R1Quot p) = 1 + monomR1 p (psiEpsExp p m / (p : ℚ) ^ 1)
        (by have := (psiEpsExp_pos p m).le; positivity)
        (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1) ∧
      ((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p = 1 - psiEpsR1 p m := by
    intro m
    let e1 := monomR1 p (psiEpsExp p m / (p : ℚ) ^ 1)
      (by have := (psiEpsExp_pos p m).le; positivity)
      (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1)
    have he1_p : e1 ^ p = psiEpsR1 p m := by
      dsimp only [e1]; unfold psiEpsR1; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
      have : (p : ℚ) * (psiEpsExp p m / (p : ℚ) ^ 1) = psiEpsExp p m := by rw [pow_one]; field_simp [hp_pos.ne']
      rw [this]; exact truncEq_refl _
    have h1e_p : (1 + e1) ^ p = 1 + psiEpsR1 p m := by rw [add_pow_char, one_pow, he1_p]
    have hmul1 : (1 + e1) * ((1 + e1) ^ (p - 1) * (1 - psiEpsR1 p m)) = 1 := by
      calc (1 + e1) * ((1 + e1) ^ (p - 1) * (1 - psiEpsR1 p m))
          = (1 + e1) ^ p * (1 - psiEpsR1 p m) := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp_prime.one_le]
        _ = (1 + psiEpsR1 p m) * (1 - psiEpsR1 p m) := by rw [h1e_p]
        _ = 1 - psiEpsR1 p m ^ 2 := by ring
        _ = 1 := by rw [psiEpsR1_sq, sub_zero]
    let v : (R1Quot p)ˣ := (isUnit_iff_exists_inv.mpr ⟨_, hmul1⟩).unit
    refine ⟨v, rfl, ?_⟩
    have hv_val : (v : R1Quot p) = 1 + e1 := rfl
    have hvp : (v : R1Quot p) ^ p * ((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hv_val, h1e_p] at hvp
    calc ((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p
        = (1 - psiEpsR1 p m) * ((1 + psiEpsR1 p m) * ((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p) := by
            rw [← mul_assoc, show (1 - psiEpsR1 p m) * (1 + psiEpsR1 p m) = 1 - psiEpsR1 p m ^ 2 by ring,
              psiEpsR1_sq, sub_zero, one_mul]
      _ = 1 - psiEpsR1 p m := by rw [hvp, mul_one]
  -- Reduce `InHRCrit p (toRCrit 0 (psiMap a)) (toRCrit 0 (psiMap c))` to
  -- `∃ mu : ZMod p, InH p ((1 - psiEpsR1 p m) * psiMap p m d - mkScalar p mu)`!
  have hrcrit_to_inH : ∀ m : ℕ,
      InHRCrit p (toRCrit p 0 (psiMap p m a)) (toRCrit p 0 (psiMap p m c)) →
      ∃ mu : ZMod p, InH p ((1 - psiEpsR1 p m) * psiMap p m d - mkScalar p mu) := by
    intro m hrc
    obtain ⟨v, hv_val, hv_invp⟩ := hunit_eps m
    let uPsi : (R1Quot p)ˣ := Units.map (psiMap p m).toMonoidHom u
    let wU : (RCrit p)ˣ := Units.map (toRCrit p 0).toMonoidHom (v * uPsi)
    have hfac : toRCrit p 0 (psiMap p m a) = toRCrit p 0 (tInvPR1 p) * (wU : RCrit p) := by
      rw [hu, map_mul, map_mul]
      have ht : psiMap p m (tInvPR1 p) = tInvPR1 p * (v : R1Quot p) := by
        unfold tInvPR1; rw [psiMap_inv_pow, psiGen, hv_val]
      rw [ht, map_mul, mul_assoc, ← map_mul]; rfl
    have hres := (as_unit_rescale_iff p wU hfac (toRCrit p 0 (psiMap p m c))).mp hrc
    have hβ_eq : toRCrit p 0 (tInvPR1 p) ^ (p - 1) = toRCrit p 0 (betaR1 p) := by
      rw [← map_pow, tInvPR1_pow_pred_eq_betaR1]
    have hrhs_eq : ((wU⁻¹ : (RCrit p)ˣ) : RCrit p) ^ p * toRCrit p 0 (psiMap p m c) =
        toRCrit p 0 ((1 - psiEpsR1 p m) * psiMap p m d) := by
      have hw_inv : ((wU⁻¹ : (RCrit p)ˣ) : RCrit p) =
          toRCrit p 0 (((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) * psiMap p m ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) := by
        change toRCrit p 0 (((v * uPsi)⁻¹ : (R1Quot p)ˣ) : R1Quot p) = _
        rw [mul_inv_rev, Units.val_mul, mul_comm]; rfl
      rw [hw_inv, ← map_pow, ← map_mul, mul_pow, hv_invp, ← map_pow]
      congr 1; dsimp only [d]; rw [map_mul]; ring
    rw [hβ_eq, hrhs_eq] at hres
    exact (rcrit_AS_kernel_iff p _).mp hres
  -- Also `InH p x` transfers to `InH p ((1 - psiEpsR1 p m) * psiMap p m x)`!
  have hinH_transfer : ∀ (m : ℕ) {x : R1Quot p}, InH p x →
      InH p ((1 - psiEpsR1 p m) * psiMap p m x) := by
    intro m x ⟨z, hz⟩
    obtain ⟨v, hv_val, hv_invp⟩ := hunit_eps m
    have hfac : psiMap p m (tInvPR1 p) = tInvPR1 p * (v : R1Quot p) := by
      unfold tInvPR1; rw [psiMap_inv_pow, psiGen, hv_val]
    have h1 : InHR1 p (psiMap p m (tInvPR1 p)) (psiMap p m x) := by
      refine ⟨psiMap p m z, ?_⟩
      rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, tInvPR1_pow_pred_eq_betaR1, hz]
    have h2 := (as_unit_rescale_iff p v hfac (psiMap p m x)).mp h1
    rwa [tInvPR1_pow_pred_eq_betaR1, hv_invp] at h2
  -- Reduce `d` mod `H` and scalar!
  obtain ⟨N, hN1, lam, coeff, hredH⟩ := r1_reduce_mod_H_and_scalar_w11 p d
  let S2 := (Finset.range (p ^ N)).filter (fun r => 2 ≤ r ∧ ¬ (p ∣ r))
  let dSum : R1Quot p := ∑ r ∈ S2, mkScalar p (coeff r) * poleMonomW11 p N r
  let dRed : R1Quot p := mkScalar p lam + dSum
  have hd_diff_H : InH p (d - dRed) := by
    have hrew : d - dRed = (d - mkScalar p lam) - dSum := by dsimp only [dRed]; ring
    rw [hrew]; exact hredH
  have hred_implies : ∀ (m : ℕ) (mu : ZMod p),
      InH p ((1 - psiEpsR1 p m) * psiMap p m d - mkScalar p mu) →
      InH p ((1 - psiEpsR1 p m) * psiMap p m dRed - mkScalar p mu) := by
    intro m mu h1
    have h2 := hinH_transfer m hd_diff_H
    have hsub := inH_sub p h1 h2
    have hrew : ((1 - psiEpsR1 p m) * psiMap p m d - mkScalar p mu) -
        (1 - psiEpsR1 p m) * psiMap p m (d - dRed) =
        (1 - psiEpsR1 p m) * psiMap p m dRed - mkScalar p mu := by
      rw [map_sub]; ring
    rwa [hrew] at hsub
  -- Split: Case 1 (all `coeff r = 0` on `S2`, so `lam ≠ 0`); Case 2 (`∃ r* ∈ S2, coeff r* ≠ 0`)!
  by_cases hall0 : ∀ r ∈ S2, coeff r = 0
  · -- Case 1: `dSum = 0`, `dRed = mkScalar p lam`, and `lam ≠ 0`!
    have hdSum0 : dSum = 0 := by
      dsimp only [dSum]; apply Finset.sum_eq_zero; intro r hr; rw [hall0 r hr, mkScalar_zero, zero_mul]
    have hlam_ne : lam ≠ 0 := by
      intro h0; apply hd_notH
      have hdRed0 : dRed = 0 := by dsimp only [dRed]; rw [h0, mkScalar_zero, hdSum0, add_zero]
      rwa [hdRed0, sub_zero] at hd_diff_H
    refine ⟨0, fun m _ hrc => ?_⟩
    obtain ⟨mu, hmu⟩ := hrcrit_to_inH m hrc
    have hInH := hred_implies m mu hmu
    have hexpr : (1 - psiEpsR1 p m) * psiMap p m dRed - mkScalar p mu =
        mkScalar p (lam - mu) - mkScalar p lam * psiEpsR1 p m := by
      dsimp only [dRed]; rw [hdSum0, add_zero, psiMap_mkScalar, mkScalar_sub_w11]; ring
    rw [hexpr] at hInH
    let cH : HSeries p :=
      HahnSeries.single 0 (lam - mu) + HahnSeries.single (psiEpsExp p m) (-lam)
    have hcH_in : InR1 p cH :=
      inR1_add (inR1_single le_rfl (isZInvP_zero p) _)
        (inR1_single (psiEpsExp_pos p m).le (psiEpsExp_isZInvP p m) _)
    have hcH_mk : mkScalar p (lam - mu) - mkScalar p lam * psiEpsR1 p m = mkR1 p cH hcH_in := by
      unfold mkScalar psiEpsR1 monomR1
      rw [← mkR1_mul, mkR1_sub_w11, mkR1_eq_iff]; intro q _
      dsimp only [cH]; rw [tQ, HahnSeries.single_mul_single, zero_add, mul_one,
        HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single,
        HahnSeries.coeff_single]
      split_ifs <;> ring
    rw [hcH_mk] at hInH
    have hδ_gt : (1 : ℚ) / (p : ℚ) < (psiQ p m : ℚ) := by
      have h1 : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one hp_pos).mpr hp_gt1
      have h3 : (3 : ℚ) ≤ (psiQ p m : ℚ) := by exact_mod_cast psiQ_ge_three p m
      linarith
    obtain ⟨M₀, hM₀⟩ := inH_ray_sum_eq_zero p hcH_in hInH hδ_gt
    have hsum0 := hM₀ (max M₀ (m + 4)) (le_max_left _ _)
    have hcoeff_k : ∀ n : ℕ, cH.coeff (1 - (psiQ p m : ℚ) / (p : ℚ) ^ n) =
        if n = m + 3 then -lam else 0 := by
      intro n; dsimp only [cH]
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
      have hne0 : (1 : ℚ) - (psiQ p m : ℚ) / (p : ℚ) ^ n ≠ 0 := by
        intro hEq
        have h1 : (psiQ p m : ℚ) = (p : ℚ) ^ n := by
          have hmul := congrArg (· * (p : ℚ) ^ n) (sub_eq_zero.mp hEq)
          rw [one_mul, div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hmul
          exact hmul.symm
        have hnat : psiQ p m = p ^ n := by exact_mod_cast h1
        cases n with
        | zero => have := psiQ_ge_three p m; simp at hnat; omega
        | succ n' => exact psiQ_ndvd p m (hnat ▸ dvd_pow_self p (Nat.succ_ne_zero n'))
      rw [ite_eq_right hne0, zero_add]
      have hiff : 1 - (psiQ p m : ℚ) / (p : ℚ) ^ n = psiEpsExp p m ↔ n = m + 3 := by
        unfold psiEpsExp; constructor
        · intro hEq
          have h1 : (psiQ p m : ℚ) / (p : ℚ) ^ n = (psiQ p m : ℚ) / (p : ℚ) ^ (m + 3) := by linarith
          exact (nat_div_pow_eq_of_ndvd p n (m + 3) (psiQ p m) (psiQ p m)
            (psiQ_ndvd p m) (psiQ_ndvd p m) h1).2
        · rintro rfl; rfl
      by_cases hn : n = m + 3
      · rw [ite_eq_left (hiff.mpr hn), ite_eq_left hn]
      · rw [ite_eq_right (fun hc => hn (hiff.mp hc)), ite_eq_right hn]
    rw [Finset.sum_congr rfl fun n _ => hcoeff_k n] at hsum0
    rw [Finset.sum_eq_single (m + 3)] at hsum0
    · simp only [↓reduceIte] at hsum0; exact neg_ne_zero.mpr hlam_ne hsum0
    · intro n _ hne; rw [ite_eq_right hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by omega : m + 3 < m + 4) (le_max_right _ _))) hnot
  · -- Case 2: `∃ rStar ∈ S2, coeff rStar ≠ 0`!
    push Not at hall0
    obtain ⟨rStar, hrStar_S2, hrStar_ne⟩ := hall0
    have hrStar_lt : rStar < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hrStar_S2).1
    have hrStar_ge2 : 2 ≤ rStar := (Finset.mem_filter.mp hrStar_S2).2.1
    have hrStar_ndvd : ¬ (p ∣ rStar) := (Finset.mem_filter.mp hrStar_S2).2.2
    refine ⟨max (p ^ N) (2 * N + 2), fun m hm hrc => ?_⟩
    have hm_pN : p ^ N ≤ m := le_trans (le_max_left _ _) hm
    have hm_2N : 2 * N + 2 ≤ m := le_trans (le_max_right _ _) hm
    have hq_gt_pN : p ^ N < psiQ p m := by unfold psiQ; nlinarith
    have hq_mul_pN_le : psiQ p m * p ^ N ≤ p ^ (m + 3) := by
      have h1 : m + 2 ≤ 2 ^ (m / 2 + 2) := lin_le_two_pow_half m
      have h2 : 2 ^ (m / 2 + 2) ≤ p ^ (m / 2 + 2) := Nat.pow_le_pow_left hp2_nat _
      have h3 : p ^ (m / 2 + 2) ≤ p ^ (m + 2 - N) := Nat.pow_le_pow_right hp_pos_nat (by omega)
      have h4 : psiQ p m ≤ p * (m + 2) := by unfold psiQ; nlinarith
      have h5 : psiQ p m ≤ p ^ (m + 3 - N) := by
        calc psiQ p m ≤ p * (m + 2) := h4
          _ ≤ p * p ^ (m + 2 - N) := Nat.mul_le_mul_left p (le_trans h1 (le_trans h2 h3))
          _ = p ^ (m + 3 - N) := by rw [← pow_succ', show (m + 2 - N) + 1 = m + 3 - N by omega]
      calc psiQ p m * p ^ N ≤ p ^ (m + 3 - N) * p ^ N := Nat.mul_le_mul_right _ h5
        _ = p ^ (m + 3) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    obtain ⟨mu, hmu⟩ := hrcrit_to_inH m hrc
    have hInH := hred_implies m mu hmu
    -- On every `r ∈ S2`, `psiEpsR1 p m * psiMap p m (poleMonomW11 p N r) = 0`!
    have heps_kill_pole : ∀ r ∈ S2, psiEpsR1 p m * psiMap p m (poleMonomW11 p N r) = 0 := by
      intro r hr
      have hr_lt : r < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr_ge2 : 2 ≤ r := (Finset.mem_filter.mp hr).2.1
      rw [poleMonomW11_eq p N r hr_lt.le]
      let k := p ^ N - r
      have hk1 : 1 ≤ k := by omega
      have hq_eq : 1 - (r : ℚ) / (p : ℚ) ^ N = (k : ℚ) / (p : ℚ) ^ N := by
        dsimp only [k]; rw [Nat.cast_sub hr_lt.le, Nat.cast_pow]
        field_simp [(pow_pos hp_pos N).ne']
      have hlt1 : (k : ℚ) / (p : ℚ) ^ N < 1 := by
        rw [div_lt_one (pow_pos hp_pos N)]; exact_mod_cast (show k < p ^ N by omega)
      have hzp_k : IsZInvP p ((k : ℚ) / (p : ℚ) ^ N) := ⟨(k : ℤ), N, by simp⟩
      have hpm_eq : monomR1 p (1 - (r : ℚ) / (p : ℚ) ^ N)
          (by have hle : (r : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast hr_lt.le
              linarith [(div_le_one (pow_pos hp_pos N)).mpr hle])
          (isZInvP_sub (isZInvP_one p) ⟨r, N, by simp⟩) =
          monomR1 p ((k : ℚ) / (p : ℚ) ^ N) (by positivity) hzp_k := by
        unfold monomR1; rw [mkR1_eq_iff, hq_eq]; exact truncEq_refl _
      rw [hpm_eq, psiMap_monomR1 p m k N (by positivity) hzp_k]
      have hge_k : R1ValGe p ((k : ℚ) / (p : ℚ) ^ N) (psiGen p m N ^ k) :=
        fun q _ hq => (psiGen_pow_leading p m N k hlt1).1.2 q hq
      have hge_eps : R1ValGe p (psiEpsExp p m) (psiEpsR1 p m) :=
        r1ValGe_of_monom_w11 p _ _ _
      apply (r1ValGe_one_iff_eq_zero p).mp
      apply r1ValGe_mono p _ (r1ValGe_mul p hge_eps hge_k)
      unfold psiEpsExp
      have h1 : (psiQ p m : ℚ) / (p : ℚ) ^ (m + 3) ≤ 1 / (p : ℚ) ^ N := by
        rw [div_le_div_iff₀ (pow_pos hp_pos (m + 3)) (pow_pos hp_pos N), one_mul]
        exact_mod_cast hq_mul_pN_le
      have h2 : (1 : ℚ) / (p : ℚ) ^ N ≤ (k : ℚ) / (p : ℚ) ^ N :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk1) (pow_pos hp_pos N).le
      linarith
    -- Build explicit `HSeries p` representative `cH` for `(1 - psiEpsR1 p m) * psiMap p m dRed - mkScalar p mu`!
    let termH (r : ℕ) : HSeries p :=
      if hr : r < p ^ N then
        ∑ j ∈ Finset.range (p ^ N - r + 1),
          HahnSeries.single
            (((p ^ N - r : ℕ) : ℚ) / (p : ℚ) ^ N + (j : ℚ) * (psiEpsExp p m / (p : ℚ) ^ N))
            (coeff r * (((p ^ N - r).choose j : ℕ) : ZMod p))
      else 0
    have htermH_in : ∀ r ∈ S2, InR1 p (termH r) := by
      intro r hr
      have hr_lt : r < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      dsimp only [termH]; rw [dite_eq_left hr_lt]
      apply inR1_sum; intro j _
      have heps_nn := (psiEpsExp_pos p m).le
      exact inR1_single (by positivity)
        (isZInvP_add ⟨((p ^ N - r : ℕ) : ℤ), N, by simp⟩
          (isZInvP_mul (isZInvP_intCast p j) (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) N))) _
    have htermH_mk : ∀ r (hr : r ∈ S2), mkScalar p (coeff r) * psiMap p m (poleMonomW11 p N r) =
        mkR1 p (termH r) (htermH_in r hr) := by
      intro r hr
      have hr_lt : r < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      let k := p ^ N - r
      rw [poleMonomW11_eq p N r hr_lt.le]
      have hq_eq : 1 - (r : ℚ) / (p : ℚ) ^ N = (k : ℚ) / (p : ℚ) ^ N := by
        dsimp only [k]; rw [Nat.cast_sub hr_lt.le, Nat.cast_pow]; field_simp [(pow_pos hp_pos N).ne']
      have hzp_k : IsZInvP p ((k : ℚ) / (p : ℚ) ^ N) := ⟨(k : ℤ), N, by simp⟩
      have hpm_eq : monomR1 p (1 - (r : ℚ) / (p : ℚ) ^ N)
          (by have hle : (r : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast hr_lt.le
              linarith [(div_le_one (pow_pos hp_pos N)).mpr hle])
          (isZInvP_sub (isZInvP_one p) ⟨r, N, by simp⟩) =
          monomR1 p ((k : ℚ) / (p : ℚ) ^ N) (by positivity) hzp_k := by
        unfold monomR1; rw [mkR1_eq_iff, hq_eq]; exact truncEq_refl _
      rw [hpm_eq, psiMap_monomR1 p m k N (by positivity) hzp_k]
      unfold psiGen; rw [mul_pow, add_comm 1 _, add_pow, Finset.mul_sum, Finset.mul_sum]
      have hsum_mk : ∀ s : Finset ℕ,
          (∑ j ∈ s, mkScalar p (coeff r) *
            (monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w11 p N) ^ k *
              (monomR1 p (psiEpsExp p m / (p : ℚ) ^ N)
                (by have := (psiEpsExp_pos p m).le; positivity)
                (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) N) ^ j * 1 ^ (k - j) * (k.choose j : R1Quot p)))) =
          mkR1 p (∑ j ∈ s, HahnSeries.single
            ((k : ℚ) / (p : ℚ) ^ N + (j : ℚ) * (psiEpsExp p m / (p : ℚ) ^ N))
            (coeff r * ((k.choose j : ℕ) : ZMod p)))
            (inR1_sum s _ fun j _ => inR1_single (by have := (psiEpsExp_pos p m).le; positivity)
              (isZInvP_add ⟨k, N, by simp⟩ (isZInvP_mul (isZInvP_intCast p j) (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) N))) _) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [mkR1_zero]
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, ih, one_pow, mul_one, mkScalar_natCast_w11]
          rw [monomR1_pow_w11, monomR1_pow_w11]; unfold mkScalar monomR1
          rw [← mkR1_mul, ← mkR1_mul, ← mkR1_mul, ← mkR1_add, mkR1_eq_iff, Finset.sum_insert hj]
          intro q _
          rw [HahnSeries.coeff_add, HahnSeries.coeff_add, tQ, tQ,
            HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
            zero_add, add_zero, one_mul, one_mul]
          have h1 : (k : ℚ) * (1 / (p : ℚ) ^ N) = (k : ℚ) / (p : ℚ) ^ N := by ring
          rw [h1]
      rw [hsum_mk (Finset.range (k + 1))]
      rw [mkR1_eq_iff]; intro q _; dsimp only [termH]; rw [dite_eq_left hr_lt]
    let cH : HSeries p :=
      HahnSeries.single 0 (lam - mu) + HahnSeries.single (psiEpsExp p m) (-lam) + ∑ r ∈ S2, termH r
    have hcH_in : InR1 p cH :=
      inR1_add (inR1_add (inR1_single le_rfl (isZInvP_zero p) _)
        (inR1_single (psiEpsExp_pos p m).le (psiEpsExp_isZInvP p m) _)) (inR1_sum S2 _ htermH_in)
    have hcH_mk : (1 - psiEpsR1 p m) * psiMap p m dRed - mkScalar p mu = mkR1 p cH hcH_in := by
      have h1 : (1 - psiEpsR1 p m) * psiMap p m dRed - mkScalar p mu =
          (mkScalar p (lam - mu) - mkScalar p lam * psiEpsR1 p m) +
          ∑ r ∈ S2, mkScalar p (coeff r) * psiMap p m (poleMonomW11 p N r) := by
        dsimp only [dRed, dSum]
        rw [map_add, psiMap_mkScalar, map_sum, mul_add, Finset.mul_sum]
        have hsum_eq : ∑ r ∈ S2, (1 - psiEpsR1 p m) * psiMap p m (mkScalar p (coeff r) * poleMonomW11 p N r) =
            ∑ r ∈ S2, mkScalar p (coeff r) * psiMap p m (poleMonomW11 p N r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [map_mul, psiMap_mkScalar, sub_mul, one_mul]
          have hk : psiEpsR1 p m * (mkScalar p (coeff r) * psiMap p m (poleMonomW11 p N r)) = 0 := by
            rw [← mul_assoc, mul_comm (psiEpsR1 p m), mul_assoc, heps_kill_pole r hr, mul_zero]
          rw [hk, sub_zero]
        rw [hsum_eq, mkScalar_sub_w11]; ring
      rw [h1]
      have hsum_mk2 : ∀ s : Finset ℕ, (hs : s ⊆ S2) →
          (∑ r ∈ s, mkScalar p (coeff r) * psiMap p m (poleMonomW11 p N r)) =
          mkR1 p (∑ r ∈ s, termH r) (inR1_sum s _ fun r hr => htermH_in r (hs hr)) := by
        intro s hs; induction s using Finset.induction_on with
        | empty => simp [mkR1_zero]
        | insert r s hr ih =>
          rw [Finset.sum_insert hr, htermH_mk r (hs (Finset.mem_insert_self r s)),
            ih (fun x hx => hs (Finset.mem_insert_of_mem hx)), ← mkR1_add, mkR1_eq_iff, Finset.sum_insert hr]
          exact truncEq_refl _
      rw [hsum_mk2 S2 (Finset.Subset.refl S2)]
      have hhead_mk : mkScalar p (lam - mu) - mkScalar p lam * psiEpsR1 p m =
          mkR1 p (HahnSeries.single 0 (lam - mu) + HahnSeries.single (psiEpsExp p m) (-lam))
            (inR1_add (inR1_single le_rfl (isZInvP_zero p) _)
              (inR1_single (psiEpsExp_pos p m).le (psiEpsExp_isZInvP p m) _)) := by
        unfold mkScalar psiEpsR1 monomR1
        rw [← mkR1_mul, mkR1_sub_w11, mkR1_eq_iff]; intro q _
        rw [tQ, HahnSeries.single_mul_single, zero_add, mul_one,
          HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single,
          HahnSeries.coeff_single]
        split_ifs <;> ring
      rw [hhead_mk, ← mkR1_add]
    rw [hcH_mk] at hInH
    -- Apply `inH_ray_sum_eq_zero` along ray `δ0 = rStar ≥ 2 > 1/p`!
    have hδ_gt : (1 : ℚ) / (p : ℚ) < (rStar : ℚ) := by
      have h1 : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one hp_pos).mpr hp_gt1
      have h2 : (2 : ℚ) ≤ (rStar : ℚ) := by exact_mod_cast hrStar_ge2
      linarith
    obtain ⟨M₀, hM₀⟩ := inH_ray_sum_eq_zero p hcH_in hInH hδ_gt
    have hsum0 := hM₀ (max M₀ (N + 1)) (le_max_left _ _)
    -- Key ray-collision analysis: on `q = 1 - rStar / p^n`, ONLY `r = rStar, j = 0, n = N` hits!
    have hcoeff_cH : ∀ n : ℕ, cH.coeff (1 - (rStar : ℚ) / (p : ℚ) ^ n) =
        if n = N then coeff rStar else 0 := by
      intro n
      dsimp only [cH]
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single,
        HahnSeries.coeff_sum]
      have hne0 : 1 - (rStar : ℚ) / (p : ℚ) ^ n ≠ 0 := by
        intro hEq
        have h1 : (rStar : ℚ) = (p : ℚ) ^ n := by
          have hmul := congrArg (· * (p : ℚ) ^ n) (sub_eq_zero.mp hEq)
          rw [one_mul, div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hmul
          exact hmul.symm
        have hnat : rStar = p ^ n := by exact_mod_cast h1
        cases n with
        | zero => simp at hnat; omega
        | succ n' => exact hrStar_ndvd (hnat ▸ dvd_pow_self p (Nat.succ_ne_zero n'))
      have hne_eps : 1 - (rStar : ℚ) / (p : ℚ) ^ n ≠ psiEpsExp p m := by
        unfold psiEpsExp; intro hEq
        have h1 : (rStar : ℚ) / (p : ℚ) ^ n = (psiQ p m : ℚ) / (p : ℚ) ^ (m + 3) := by linarith
        have h2 := (nat_div_pow_eq_of_ndvd p n (m + 3) rStar (psiQ p m) hrStar_ndvd (psiQ_ndvd p m) h1).1
        omega
      rw [ite_eq_right hne0, ite_eq_right hne_eps, add_zero, zero_add]
      -- Compute `(termH r).coeff (1 - rStar / p^n)` for every `r ∈ S2`:
      have hterm_val : ∀ r ∈ S2, (termH r).coeff (1 - (rStar : ℚ) / (p : ℚ) ^ n) =
          if r = rStar ∧ n = N then coeff rStar else 0 := by
        intro r hr
        have hr_lt : r < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hr_ndvd : ¬ (p ∣ r) := (Finset.mem_filter.mp hr).2.2
        dsimp only [termH]; rw [dite_eq_left hr_lt, HahnSeries.coeff_sum]
        rw [Finset.sum_eq_single 0]
        · simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            HahnSeries.coeff_single]
          have hq_eq : ((p ^ N - r : ℕ) : ℚ) / (p : ℚ) ^ N = 1 - (r : ℚ) / (p : ℚ) ^ N := by
            rw [Nat.cast_sub hr_lt.le, Nat.cast_pow]; field_simp [(pow_pos hp_pos N).ne']
          rw [hq_eq]
          have hiff : 1 - (rStar : ℚ) / (p : ℚ) ^ n = 1 - (r : ℚ) / (p : ℚ) ^ N ↔ r = rStar ∧ n = N := by
            constructor
            · intro hEq
              have h1 : (rStar : ℚ) / (p : ℚ) ^ n = (r : ℚ) / (p : ℚ) ^ N := by linarith
              have h2 := nat_div_pow_eq_of_ndvd p n N rStar r hrStar_ndvd hr_ndvd h1
              exact ⟨h2.1.symm, h2.2⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases hcond : r = rStar ∧ n = N
          · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, hcond.1]
          · rw [ite_eq_right (fun hc => hcond (hiff.mp hc)), ite_eq_right hcond]
        · intro j hj hj0
          rw [HahnSeries.coeff_single, ite_eq_right]
          exact psiMap_ray_collision_impossible p N m r rStar j n hr_lt hr_ndvd
            hrStar_lt hrStar_ge2 hrStar_ndvd hm_2N hq_gt_pN hq_mul_pN_le
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hj0
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
      rw [Finset.sum_congr rfl hterm_val]
      by_cases hn : n = N
      · subst hn
        rw [Finset.sum_eq_single rStar]
        · simp
        · intro r _ hne; simp [hne]
        · intro hnot; exact absurd hrStar_S2 hnot
      · rw [ite_eq_right hn]; apply Finset.sum_eq_zero; intro r _; simp [hn]
    rw [Finset.sum_congr rfl fun n _ => hcoeff_cH n] at hsum0
    rw [Finset.sum_eq_single N] at hsum0
    · simp only [↓reduceIte] at hsum0; exact hrStar_ne hsum0
    · intro n _ hne; rw [ite_eq_right hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _))) hnot

/-- **HEADLINE THEOREM 2C (All-Prime Exact Binary Artin–Schreier Preservation & Reflection Along `psiUltra p`):**
For EVERY prime `p ≥ 2`, EVERY `a ∈ IsInvPElem p (R1Quot p)`, and EVERY `c ∈ R1Quot p`:
`(∃ z : RCritUltra p, z ^ p - (psiUltra p a) ^ (p - 1) * z = psiUltra p c) ↔ InHR1 p a c`! -/
theorem psiUltra_inH_iff (p : ℕ) [Fact p.Prime] {a : R1Quot p} (ha : IsInvPElem p (R1Quot p) a)
    (c : R1Quot p) :
    (∃ z : RCritUltra p, z ^ p - (psiUltra p a) ^ (p - 1) * z = psiUltra p c) ↔ InHR1 p a c := by
  constructor
  · rintro ⟨z, hz⟩
    by_contra hnot
    obtain ⟨M₀, hM₀⟩ := psiMap_as_reflection_eventually p ha hnot
    induction z using Filter.Germ.inductionOn with
    | h fz =>
      have hlhs : ((fz : RCritUltra p) ^ p - (psiUltra p a) ^ (p - 1) * (fz : RCritUltra p)) =
          ((fun m => (fz m) ^ p - (toRCrit p 0 (psiMap p m a)) ^ (p - 1) * fz m) : RCritUltra p) := by
        change ((fz : RCritUltra p) ^ p - ((fun m => toRCrit p 0 (psiMap p m a)) : RCritUltra p) ^ (p - 1) * (fz : RCritUltra p)) = _
        rw [germ_coe_pow_w11, germ_coe_pow_w11]
        apply Filter.Germ.coe_eq.mpr; filter_upwards with m; rfl
      rw [hlhs] at hz
      have hev := (Filter.Germ.coe_eq.mp hz).and (eventually_ge_omegaUltra M₀)
      obtain ⟨m, hm_eq, hm_ge⟩ := hev.exists
      exact hM₀ m hm_ge ⟨fz m, hm_eq⟩
  · rintro ⟨z, hz⟩
    refine ⟨psiUltra p z, ?_⟩
    rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]

/-! ### Part 2B: Quantifier-Free `L_wild` Formulas (`LWildQF`) & All-Prime `Σ_1(L_wild)` / `Π_1(L_wild)` (= `Σ_2`/`Π_2`) Equivalence -/

/-- Quantifier-free formulas in `L_wild(p) = L_ring ∪ {∣, P_AS}` in `m` free variables,
where `inH f g` denotes `IsInvPElem p R (eval f) ∧ ∃ z, z^p - (eval f)^(p-1) * z = eval g`.
Every negation `not (inH f g)` is a `Π_1` formula of pure `L_ring`, so `∃ v, φ.eval R v` is a
genuine `Σ_2` sentence (and `∀ v, φ.eval R v` a genuine `Π_2` sentence) of pure `L_ring` with
arbitrary nonlinear polynomial couplings! -/
inductive LWildQF (p m : ℕ) : Type
  | eq  (f g : MvPolynomial (Fin m) ℤ) : LWildQF p m
  | dvd (f g : MvPolynomial (Fin m) ℤ) : LWildQF p m
  | inH (f g : MvPolynomial (Fin m) ℤ) : LWildQF p m
  | not (φ : LWildQF p m) : LWildQF p m
  | and (φ ψ : LWildQF p m) : LWildQF p m

/-- Evaluation of a quantifier-free `L_wild(p)` formula in any commutative ring `R`. -/
def LWildQF.eval {p m : ℕ} (R : Type*) [CommRing R] (v : Fin m → R) : LWildQF p m → Prop
  | .eq f g  => MvPolynomial.eval₂ (Int.castRingHom R) v f = MvPolynomial.eval₂ (Int.castRingHom R) v g
  | .dvd f g => MvPolynomial.eval₂ (Int.castRingHom R) v f ∣ MvPolynomial.eval₂ (Int.castRingHom R) v g
  | .inH f g =>
      IsInvPElem p R (MvPolynomial.eval₂ (Int.castRingHom R) v f) ∧
      ∃ z : R, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom R) v f) ^ (p - 1) * z =
        MvPolynomial.eval₂ (Int.castRingHom R) v g
  | .not φ   => ¬ φ.eval R v
  | .and φ ψ => φ.eval R v ∧ ψ.eval R v

private theorem eval₂_intCast_comp {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    {m : ℕ} (v : Fin m → R) (f : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom S) (h ∘ v) f =
    h (MvPolynomial.eval₂ (Int.castRingHom R) v f) := by
  have hcomp : h.comp (Int.castRingHom R) = Int.castRingHom S := by
    ext; simp
  rw [← hcomp]
  exact (MvPolynomial.hom_eval₂ f (Int.castRingHom R) h v).symm

/-- **THEOREM 2D (All-Prime Exact `L_wild`-Preservation & Reflection Along `psiUltra p`):**
For EVERY prime `p ≥ 2`, EVERY `m : ℕ`, EVERY `φ : LWildQF p m`, and EVERY `m`-tuple `v : Fin m → R1Quot p`:
`φ.eval (RCritUltra p) (psiUltra p ∘ v) ↔ φ.eval (R1Quot p) v`!
(Simultaneously matches the COMPLETE quantifier-free `L_wild`-type — including all nonlinear ring
equations, divisibilities, and positive + negative binary Artin–Schreier predicates — of EVERY finite
`m`-tuple of `R1Quot p` inside `RCritUltra p`!) -/
theorem psiUltra_preserves_LWildQF (p : ℕ) [Fact p.Prime] {m : ℕ} (φ : LWildQF p m)
    (v : Fin m → R1Quot p) :
    φ.eval (RCritUltra p) (psiUltra p ∘ v) ↔ φ.eval (R1Quot p) v := by
  induction φ with
  | eq f g =>
    simp only [LWildQF.eval, eval₂_intCast_comp]
    exact (psiUltra_injective p).eq_iff
  | dvd f g =>
    simp only [LWildQF.eval, eval₂_intCast_comp]
    exact psiUltra_preserves_dvd p _ _
  | inH f g =>
    simp only [LWildQF.eval, eval₂_intCast_comp]
    constructor
    · rintro ⟨hinv, hAS⟩
      have hinv' := (psiUltra_preserves_isInvPElem_iff p _).mp hinv
      exact ⟨hinv', (psiUltra_inH_iff p hinv' _).mp hAS⟩
    · rintro ⟨hinv, hAS⟩
      exact ⟨(psiUltra_preserves_isInvPElem_iff p _).mpr hinv, (psiUltra_inH_iff p hinv _).mpr hAS⟩
  | not φ ih => simp only [LWildQF.eval, ih]
  | and φ ψ ih1 ih2 => simp only [LWildQF.eval, ih1, ih2]

/-- Helper: Łoś's theorem for `IsInvPElem p` on any ultrapower `Filter.Germ omegaUltra R`. -/
private theorem isInvPElem_germ_iff {R : Type} [CommRing R] (p : ℕ) (f : ℕ → R) :
    IsInvPElem p (Filter.Germ (omegaUltra : Filter ℕ) R) (f : Filter.Germ (omegaUltra : Filter ℕ) R) ↔
    ∀ᶠ k in (omegaUltra : Filter ℕ), IsInvPElem p R (f k) := by
  have hpow_g : ∀ (g : ℕ → R) (n : ℕ),
      ((g : Filter.Germ (omegaUltra : Filter ℕ) R) ^ n) =
      ((fun k => (g k) ^ n) : Filter.Germ (omegaUltra : Filter ℕ) R) := by
    intro g n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ih]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rw [pow_succ]
  constructor
  · rintro ⟨hne0, hpow0, hdiv⟩
    have hev_ne0 : ∀ᶠ k in (omegaUltra : Filter ℕ), f k ≠ 0 := by
      rcases omegaUltra.mem_or_compl_mem {k | f k ≠ 0} with h | h
      · exact h
      · exfalso; apply hne0; apply Filter.Germ.coe_eq.mpr
        exact Filter.mem_of_superset h fun k hk => by simpa using hk
    have hev_pow0 : ∀ᶠ k in (omegaUltra : Filter ℕ), (f k) ^ p = 0 := by
      rw [hpow_g] at hpow0; exact Filter.Germ.coe_eq.mp hpow0
    have hev_div : ∀ᶠ k in (omegaUltra : Filter ℕ), ∀ y : R, y ^ p = 0 → f k ∣ y := by
      rcases omegaUltra.mem_or_compl_mem {k | ∀ y : R, y ^ p = 0 → f k ∣ y} with h | h
      · exact h
      · exfalso
        classical
        have h' : ∀ᶠ k in (omegaUltra : Filter ℕ), ¬ (∀ y : R, y ^ p = 0 → f k ∣ y) := h
        have hbad : ∀ k, ¬ (∀ y : R, y ^ p = 0 → f k ∣ y) →
            ∃ y : R, y ^ p = 0 ∧ ¬ (f k ∣ y) := fun k hk => by
          push Not at hk; exact hk
        let ySeq : ℕ → R := fun k =>
          if hk : ¬ (∀ y : R, y ^ p = 0 → f k ∣ y) then Classical.choose (hbad k hk) else 0
        have hy_pow : (ySeq : Filter.Germ (omegaUltra : Filter ℕ) R) ^ p = 0 := by
          rw [germ_coe_pow_w11]; apply Filter.Germ.coe_eq.mpr
          exact h'.mono fun k hk => by
            dsimp only [ySeq]; rw [dite_eq_left hk]; exact (Classical.choose_spec (hbad k hk)).1
        obtain ⟨q, hq⟩ := hdiv (ySeq : Filter.Germ (omegaUltra : Filter ℕ) R) hy_pow
        induction q using Filter.Germ.inductionOn with
        | h fq =>
          have hev_q := Filter.Germ.coe_eq.mp hq
          obtain ⟨k, hk_bad, hk_eq⟩ := (h'.and hev_q).exists
          have hspec := (Classical.choose_spec (hbad k hk_bad)).2
          have hyeq : ySeq k = Classical.choose (hbad k hk_bad) := dite_eq_left hk_bad
          exact hspec ⟨fq k, hyeq ▸ hk_eq⟩
    filter_upwards [hev_ne0, hev_pow0, hev_div] with k h1 h2 h3 using ⟨h1, h2, h3⟩
  · intro hev
    refine ⟨fun h0 => ?_, ?_, ?_⟩
    · obtain ⟨k, hk_inv, hk0⟩ := (hev.and (Filter.Germ.coe_eq.mp h0)).exists
      exact hk_inv.1 hk0
    · rw [germ_coe_pow_w11]; apply Filter.Germ.coe_eq.mpr
      exact hev.mono fun k hk => hk.2.1
    · intro y hy
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        rw [germ_coe_pow_w11] at hy
        have hev_y := (Filter.Germ.coe_eq.mp hy).and hev
        classical
        have hex : ∀ k, (fy k) ^ p = 0 ∧ IsInvPElem p R (f k) → ∃ q, fy k = f k * q :=
          fun k hk => hk.2.2.2 (fy k) hk.1
        let qSeq : ℕ → R := fun k =>
          if h : (fy k) ^ p = 0 ∧ IsInvPElem p R (f k) then Classical.choose (hex k h) else 0
        refine ⟨(qSeq : Filter.Germ (omegaUltra : Filter ℕ) R), Filter.Germ.coe_eq.mpr (hev_y.mono fun k hk => ?_)⟩
        dsimp only [qSeq]; rw [dite_eq_left hk]; exact Classical.choose_spec (hex k hk)

/-- Helper: Łoś's theorem for `LWildQF p m` on any ultrapower `Filter.Germ omegaUltra R`. -/
theorem LWildQF_germ_iff {R : Type} [CommRing R] (p : ℕ) {m : ℕ} (φ : LWildQF p m)
    (v : ℕ → Fin m → R) :
    φ.eval (Filter.Germ (omegaUltra : Filter ℕ) R) (fun i => (fun k => v k i : Filter.Germ (omegaUltra : Filter ℕ) R)) ↔
    ∀ᶠ k in (omegaUltra : Filter ℕ), φ.eval R (v k) := by
  have heval_germ : ∀ f : MvPolynomial (Fin m) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom (Filter.Germ (omegaUltra : Filter ℕ) R))
        (fun i => (fun k => v k i : Filter.Germ (omegaUltra : Filter ℕ) R)) f =
      ((fun k => MvPolynomial.eval₂ (Int.castRingHom R) (v k) f) : Filter.Germ (omegaUltra : Filter ℕ) R) := by
    intro f; induction f using MvPolynomial.induction_on with
    | C a =>
      have hcast : ∀ z : ℤ, (z : Filter.Germ (omegaUltra : Filter ℕ) R) =
          ((fun _ : ℕ => (z : R)) : Filter.Germ (omegaUltra : Filter ℕ) R) := fun z => by
        have hnat : ∀ r : ℕ, (r : Filter.Germ (omegaUltra : Filter ℕ) R) =
            ((fun _ : ℕ => (r : R)) : Filter.Germ (omegaUltra : Filter ℕ) R) := fun r => by
          induction r with
          | zero => rfl
          | succ r ihr => rw [Nat.cast_succ, ihr]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; simp
        cases z with
        | ofNat n =>
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          exact hnat n
        | negSucc n =>
          simp only [Int.cast_negSucc]
          rw [hnat (n + 1)]; rfl
      rw [MvPolynomial.eval₂_C]
      have hconst : (fun k => MvPolynomial.eval₂ (Int.castRingHom R) (v k) (MvPolynomial.C a)) =
          (fun _ : ℕ => (a : R)) := funext fun _ => by rw [MvPolynomial.eval₂_C]; rfl
      rw [hconst]
      exact hcast a
    | add f₁ f₂ ih1 ih2 =>
      rw [MvPolynomial.eval₂_add, ih1, ih2]
      apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rw [MvPolynomial.eval₂_add]
    | mul_X f i ih =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ih]
      apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
  induction φ with
  | eq f g =>
    simp only [LWildQF.eval, heval_germ]
    exact Filter.Germ.coe_eq
  | dvd f g =>
    simp only [LWildQF.eval, heval_germ]
    constructor
    · rintro ⟨q, hq⟩
      induction q using Filter.Germ.inductionOn with
      | h fq => exact (Filter.Germ.coe_eq.mp hq).mono fun k hk => ⟨fq k, hk⟩
    · intro hev; classical
      let qSeq : ℕ → R := fun k =>
        if h : MvPolynomial.eval₂ (Int.castRingHom R) (v k) f ∣ MvPolynomial.eval₂ (Int.castRingHom R) (v k) g
        then Classical.choose h else 0
      refine ⟨(qSeq : Filter.Germ (omegaUltra : Filter ℕ) R), Filter.Germ.coe_eq.mpr (hev.mono fun k hk => ?_)⟩
      dsimp only [qSeq]; rw [dite_eq_left hk]; exact Classical.choose_spec hk
  | inH f g =>
    simp only [LWildQF.eval, heval_germ]
    rw [isInvPElem_germ_iff]
    have hAS : (∃ z : Filter.Germ (omegaUltra : Filter ℕ) R,
        z ^ p - ((fun k => MvPolynomial.eval₂ (Int.castRingHom R) (v k) f) : Filter.Germ (omegaUltra : Filter ℕ) R) ^ (p - 1) * z =
          ((fun k => MvPolynomial.eval₂ (Int.castRingHom R) (v k) g) : Filter.Germ (omegaUltra : Filter ℕ) R)) ↔
        ∀ᶠ k in (omegaUltra : Filter ℕ), ∃ z : R,
          z ^ p - (MvPolynomial.eval₂ (Int.castRingHom R) (v k) f) ^ (p - 1) * z =
            MvPolynomial.eval₂ (Int.castRingHom R) (v k) g := by
      constructor
      · rintro ⟨z, hz⟩
        induction z using Filter.Germ.inductionOn with
        | h fz =>
          rw [germ_coe_pow_w11, germ_coe_pow_w11] at hz
          exact (Filter.Germ.coe_eq.mp hz).mono fun k hk => ⟨fz k, hk⟩
      · intro hev; classical
        let zSeq : ℕ → R := fun k =>
          if h : ∃ z : R, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom R) (v k) f) ^ (p - 1) * z =
              MvPolynomial.eval₂ (Int.castRingHom R) (v k) g
          then Classical.choose h else 0
        refine ⟨(zSeq : Filter.Germ (omegaUltra : Filter ℕ) R), ?_⟩
        rw [germ_coe_pow_w11, germ_coe_pow_w11]
        exact Filter.Germ.coe_eq.mpr (hev.mono fun k hk => by
          dsimp only [zSeq]; rw [dite_eq_left hk]; exact Classical.choose_spec hk)
    rw [hAS]
    exact ⟨fun ⟨h1, h2⟩ => h1.and h2, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩
  | not φ ih =>
    simp only [LWildQF.eval, ih]
    constructor
    · intro hnot
      rcases omegaUltra.mem_or_compl_mem {k | φ.eval R (v k)} with h | h
      · exact (hnot h).elim
      · exact h
    · intro hneg hpos
      obtain ⟨k, hk1, hk2⟩ := (hpos.and hneg).exists
      exact hk2 hk1
  | and φ ψ ih1 ih2 =>
    simp only [LWildQF.eval, ih1, ih2]
    exact ⟨fun ⟨h1, h2⟩ => h1.and h2, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩

/-- **THEOREM 2E (All-Prime Exact `L_wild`-Preservation & Reflection Along `rcritToUltraPow p`):**
For EVERY prime `p ≥ 2`, EVERY `m : ℕ`, EVERY `φ : LWildQF p m`, and EVERY `m`-tuple `v : Fin m → RCrit p`:
`φ.eval (R1Ultra p) (rcritToUltraPow p ∘ v) ↔ φ.eval (RCrit p) v`! -/
theorem rcritToUltraPow_preserves_LWildQF (p : ℕ) [Fact p.Prime] {m : ℕ} (φ : LWildQF p m)
    (v : Fin m → RCrit p) :
    φ.eval (R1Ultra p) (rcritToUltraPow p ∘ v) ↔ φ.eval (RCrit p) v := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow_g : ∀ (g : ℕ → R1Quot p) (n : ℕ),
      ((g : R1Ultra p) ^ n) = ((fun k => (g k) ^ n) : R1Ultra p) := by
    intro g n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ih]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rw [pow_succ]
  have hdvd_iff : ∀ a b : RCrit p, rcritToUltraPow p a ∣ rcritToUltraPow p b ↔ a ∣ b := by
    intro a b
    have hEC := rcritToUltraPow_existentially_closed p (m := 2) (d := 1)
      (fun R _ u w => u 1 = u 0 * w 0)
      (fun f hf u w => by simp [← map_mul, hf.eq_iff])
      (fun u w h => Filter.Germ.coe_eq.mp h) ![a, b]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨wC, hwC⟩ := hEC.mp ⟨![w], hw⟩
      exact ⟨wC 0, hwC⟩
    · rintro ⟨w, rfl⟩; exact ⟨rcritToUltraPow p w, map_mul _ _ _⟩
  have hinv_iff : ∀ a : RCrit p, IsInvPElem p (R1Ultra p) (rcritToUltraPow p a) ↔ IsInvPElem p (RCrit p) a := by
    intro a
    obtain ⟨n, x, rfl⟩ := exists_toRCrit p a
    have hseq : rcritToUltraPow p (toRCrit p n x) =
        ((fun k => if n ≤ p ^ k then asExtIter p (p ^ k - n) x else 0) : R1Ultra p) := rfl
    rw [hseq, isInvPElem_germ_iff]
    constructor
    · intro hev
      obtain ⟨k, hk_inv, hk_n⟩ := (hev.and (eventually_ge_omegaUltra n)).exists
      have hpk : n ≤ p ^ k := le_trans hk_n (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 k))
      simp only [hpk, ite_true] at hk_inv
      have hlift : toRCrit p n x = toRCrit p (p ^ k) (asExtIter p (p ^ k - n) x) := by
        change mkRCrit p n x = mkRCrit p (p ^ k) _
        rw [mkRCrit_eq_iff]; exact ⟨p ^ k, hpk, le_rfl, by simp [asExtIter_zero]⟩
      rw [hlift]
      refine ⟨fun h0 => hk_inv.1 (toRCrit_injective p (p ^ k) (by rw [map_zero]; exact h0)),
        by rw [← map_pow, hk_inv.2.1, map_zero], fun y hy => ?_⟩
      obtain ⟨my, uy, rfl⟩ := exists_toRCrit p y
      let K := max (p ^ k) my
      have h1 : toRCrit p (p ^ k) (asExtIter p (p ^ k - n) x) =
          toRCrit p K (asExtIter p (K - p ^ k) (asExtIter p (p ^ k - n) x)) := by
        change mkRCrit p (p ^ k) _ = mkRCrit p K _
        rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
      have h2 : toRCrit p my uy = toRCrit p K (asExtIter p (K - my) uy) := by
        change mkRCrit p my _ = mkRCrit p K _
        rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
      rw [h1, h2, toRCrit_preserves_dvd]
      have huy0 : (asExtIter p (K - my) uy) ^ p = 0 :=
        toRCrit_injective p K (by rw [map_pow, ← h2, hy, map_zero])
      exact (asExtIter_isInvPElem p (K - p ^ k) hk_inv).2.2 _ huy0
    · intro hinv
      have hx_inv : IsInvPElem p (R1Quot p) x :=
        ⟨fun h0 => hinv.1 (by rw [h0, map_zero]),
         toRCrit_injective p n (by rw [map_pow, hinv.2.1, map_zero]),
         fun y hy => (toRCrit_preserves_dvd p n x y).mp (hinv.2.2 (toRCrit p n y) (by rw [← map_pow, hy, map_zero]))⟩
      refine (eventually_ge_omegaUltra n).mono fun k hk => ?_
      have hpk : n ≤ p ^ k := le_trans hk (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 k))
      simp only [hpk, ite_true]
      exact asExtIter_isInvPElem p (p ^ k - n) hx_inv
  have hAS_iff : ∀ a c : RCrit p,
      (∃ z : R1Ultra p, z ^ p - (rcritToUltraPow p a) ^ (p - 1) * z = rcritToUltraPow p c) ↔
      (∃ z : RCrit p, z ^ p - a ^ (p - 1) * z = c) := by
    intro a c
    have hEC := rcritToUltraPow_existentially_closed p (m := 2) (d := 1)
      (fun R _ u w => (w 0) ^ p - (u 0) ^ (p - 1) * (w 0) = u 1)
      (fun f hf u w => by simp [← map_pow, ← map_mul, ← map_sub, hf.eq_iff])
      (fun u w h => by
        have hl : ((fun k => w k 0 : R1Ultra p) ^ p - (fun k => u k 0 : R1Ultra p) ^ (p - 1) * (fun k => w k 0 : R1Ultra p)) =
            ((fun k => (w k 0) ^ p - (u k 0) ^ (p - 1) * w k 0) : R1Ultra p) := by
          rw [hpow_g, hpow_g]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rfl
        rw [hl] at h; exact Filter.Germ.coe_eq.mp h) ![a, c]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨zC, hzC⟩ := hEC.mp ⟨![z], hz⟩
      exact ⟨zC 0, hzC⟩
    · rintro ⟨z, hz⟩
      refine ⟨rcritToUltraPow p z, ?_⟩
      rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]
  induction φ with
  | eq f g =>
    simp only [LWildQF.eval, eval₂_intCast_comp]
    exact (rcritToUltraPow_injective p).eq_iff
  | dvd f g =>
    simp only [LWildQF.eval, eval₂_intCast_comp]
    exact hdvd_iff _ _
  | inH f g =>
    simp only [LWildQF.eval, eval₂_intCast_comp]
    rw [hinv_iff, hAS_iff]
  | not φ ih => simp only [LWildQF.eval, ih]
  | and φ ψ ih1 ih2 => simp only [LWildQF.eval, ih1, ih2]

/-- **HEADLINE THEOREM 2F (All-Prime Bidirectional `Σ_1(L_wild)` & `Π_1(L_wild)` = Nonlinear-Parameter `Σ_2`/`Π_2` Equivalence Between `RCrit p` and `R1Quot p`!):**
For EVERY prime `p ≥ 2`, EVERY arity `m : ℕ`, and EVERY quantifier-free `L_wild(p)` formula `φ : LWildQF p m`
(arbitrary Boolean combinations of multivariable nonlinear polynomial equations/inequations, divisibilities,
`IsInvPElem p`, and positive + negative binary Artin–Schreier predicates `P_AS(f(v), g(v))`):
1. `(∃ v : Fin m → RCrit p, φ.eval (RCrit p) v) ↔ (∃ v : Fin m → R1Quot p, φ.eval (R1Quot p) v)`!
2. `(∀ v : Fin m → RCrit p, φ.eval (RCrit p) v) ↔ (∀ v : Fin m → R1Quot p, φ.eval (R1Quot p) v)`! -/
theorem RCrit_equiv_R1_Sigma1_Pi1_LWild (p : ℕ) [Fact p.Prime] {m : ℕ} (φ : LWildQF p m) :
    ((∃ v : Fin m → RCrit p, φ.eval (RCrit p) v) ↔
     (∃ v : Fin m → R1Quot p, φ.eval (R1Quot p) v)) ∧
    ((∀ v : Fin m → RCrit p, φ.eval (RCrit p) v) ↔
     (∀ v : Fin m → R1Quot p, φ.eval (R1Quot p) v)) := by
  have hEx : ∀ ψ : LWildQF p m,
      (∃ v : Fin m → RCrit p, ψ.eval (RCrit p) v) ↔
      (∃ v : Fin m → R1Quot p, ψ.eval (R1Quot p) v) := by
    intro ψ; constructor
    · rintro ⟨v, hv⟩
      have hU : ψ.eval (R1Ultra p) (rcritToUltraPow p ∘ v) :=
        (rcritToUltraPow_preserves_LWildQF p ψ v).mpr hv
      choose f hf using fun i : Fin m => Quotient.exists_rep (rcritToUltraPow p (v i))
      have hcomp : rcritToUltraPow p ∘ v = fun i => (fun k => f i k : R1Ultra p) :=
        funext fun i => (hf i).symm
      rw [hcomp, LWildQF_germ_iff] at hU
      obtain ⟨k, hk⟩ := hU.exists
      exact ⟨fun i => f i k, hk⟩
    · rintro ⟨v, hv⟩
      have hU : ψ.eval (RCritUltra p) (psiUltra p ∘ v) :=
        (psiUltra_preserves_LWildQF p ψ v).mpr hv
      have hcomp : psiUltra p ∘ v = fun i => (fun k => toRCrit p 0 (psiMap p k (v i)) : RCritUltra p) := rfl
      rw [hcomp, LWildQF_germ_iff] at hU
      obtain ⟨k, hk⟩ := hU.exists
      exact ⟨fun i => toRCrit p 0 (psiMap p k (v i)), hk⟩
  refine ⟨hEx φ, ?_⟩
  have hneg := hEx (.not φ)
  simp only [LWildQF.eval] at hneg
  constructor
  · intro hC v; by_contra hnot; obtain ⟨vC, hvC⟩ := hneg.mpr ⟨v, hnot⟩; exact hvC (hC vC)
  · intro hR v; by_contra hnot; obtain ⟨vR, hvR⟩ := hneg.mp ⟨v, hnot⟩; exact hvR (hR vR)

/-- **COROLLARY 2G (`psiUltra 2` Preserves `ExactCritDepth2` & `TameEnPred` Refutation at `t^{1/p}`):**
1. At `p = 2`, for EVERY `d : ℕ` and EVERY `x : R1Quot 2`, `ExactCritDepth2 (R1Quot 2) d x → ExactCritDepth2 (RCritUltra 2) d (psiUltra 2 x)`;
2. For EVERY prime `p ≥ 2` and EVERY `n ≥ 2`, `¬ TameEnPred p n (RCritUltra p) (psiUltra p (tInvPR1 p))`! -/
theorem psiUltra_depth2_and_not_tameEn_tInvP :
    (∀ [Fact (Nat.Prime 2)] (d : ℕ) (x : R1Quot 2),
        ExactCritDepth2 (R1Quot 2) d x → ExactCritDepth2 (RCritUltra 2) d (psiUltra 2 x)) ∧
    (∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n →
      ¬ TameEnPred p n (RCritUltra p) (psiUltra p (tInvPR1 p))) := by
  constructor
  · intro _ d x ⟨ch, hch_end, hch_ns, hch_inv, hch_step⟩
    refine ⟨fun i => psiUltra 2 (ch i), by dsimp only; rw [hch_end], ?_,
      fun i => (psiUltra_preserves_isInvPElem_iff 2 (ch i)).mpr (hch_inv i), fun i hi => ?_⟩
    · rintro ⟨_, z, hz⟩
      have h1 : ∃ z : RCritUltra 2, z ^ 2 - (psiUltra 2 (ch 0)) ^ (2 - 1) * z = psiUltra 2 1 := by
        simpa [pow_one, map_one] using (⟨z, hz⟩ : ∃ z : RCritUltra 2, z ^ 2 - psiUltra 2 (ch 0) * z = 1)
      obtain ⟨z0, hz0⟩ := (psiUltra_inH_iff 2 (hch_inv 0) 1).mp h1
      exact hch_ns ⟨hch_inv 0, z0, by simpa [pow_one] using hz0⟩
    · obtain ⟨s, hs, hT⟩ := hch_step i hi
      refine ⟨psiUltra 2 s, by dsimp only; rw [← map_pow, hs],
        by dsimp only; rw [← map_one (psiUltra 2), ← map_add, ← map_mul, hT]⟩
  · intro p n _ hn ⟨U, hU⟩
    have hp_prime : p.Prime := Fact.out
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    induction U using Filter.Germ.inductionOn with
    | h fU =>
      rw [germ_coe_pow_w11] at hU
      have hev : ∀ᶠ m in (omegaUltra : Filter ℕ),
          TameEnPred p n (RCrit p) (toRCrit p 0 (psiMap p m (tInvPR1 p))) :=
        (Filter.Germ.coe_eq.mp hU).mono fun m hm => ⟨fU m, hm⟩
      obtain ⟨m, hm_tame, _⟩ := (hev.and (eventually_ge_omegaUltra n)).exists
      have hR1 : TameEnPred p n (R1Quot p) (psiMap p m (tInvPR1 p)) :=
        (TameEnPred_RCrit_iff_R1 p n hn (psiMap_preserves_isInvPElem p m (tInvPR1_isInvPElem p))).mp hm_tame
      have hdiff_eq : psiMap p m (tInvPR1 p) =
          tInvPR1 p + tInvPR1 p * monomR1 p (psiEpsExp p m / (p : ℚ) ^ 1)
            (by have := (psiEpsExp_pos p m).le; positivity)
            (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1) := by
        unfold tInvPR1; rw [psiMap_inv_pow, psiGen, mul_add, mul_one]
      have hδ_gt : R1ValGt p (tameCutoff p n)
          (tInvPR1 p * monomR1 p (psiEpsExp p m / (p : ℚ) ^ 1)
            (by have := (psiEpsExp_pos p m).le; positivity)
            (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1)) := by
        have ht_ge : R1ValGe p (1 / (p : ℚ)) (tInvPR1 p) :=
          fun q _ hq => (isInvPElem_R1_hasLeadingVal_w11 p (tInvPR1_isInvPElem p)).2 q hq
        have he_ge : R1ValGe p (psiEpsExp p m / (p : ℚ))
            (monomR1 p (psiEpsExp p m / (p : ℚ) ^ 1)
              (by have := (psiEpsExp_pos p m).le; positivity)
              (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1)) := by
          have h := r1ValGe_of_monom_w11 p (psiEpsExp p m / (p : ℚ) ^ 1)
            (by have := (psiEpsExp_pos p m).le; positivity) (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1)
          exact r1ValGe_mono p (by rw [pow_one]) h
        have hmul_ge := r1ValGe_mul p ht_ge he_ge
        have hcut_lt : tameCutoff p n < 1 / (p : ℚ) + psiEpsExp p m / (p : ℚ) := by
          have hpn_ge : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n := pow_le_pow_right₀ (by linarith) hn
          have hpn_gt1 : (1 : ℚ) < (p : ℚ) ^ n := by nlinarith
          have hden : (0 : ℚ) < (p : ℚ) * ((p : ℚ) ^ n - 1) := mul_pos hp_pos (by linarith)
          have hsub : tameCutoff p n - 1 / (p : ℚ) = 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) := by
            unfold tameCutoff; field_simp [hp_pos.ne', (show (p : ℚ) ^ n - 1 ≠ 0 by linarith)]; ring
          have h1 : 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) < (1 / 2) / (p : ℚ) := by
            have hpn3 : (3 : ℚ) ≤ (p : ℚ) ^ n - 1 := by nlinarith
            rw [div_lt_div_iff₀ hden hp_pos]; nlinarith
          have h2 : (1 / 2) / (p : ℚ) ≤ psiEpsExp p m / (p : ℚ) :=
            div_le_div_of_nonneg_right (psiEpsExp_ge_half p m) hp_pos.le
          linarith
        intro q hq1 hqle
        exact hmul_ge q hq1 (lt_of_le_of_lt hqle hcut_lt)
      rw [hdiff_eq] at hR1
      exact R1_tInvPR1_not_tameEn p n hn
        ((R1_tame_En_hensel_invariance p n hn (tInvPR1_isInvPElem p) hδ_gt).2.mp hR1)

end AllPrimePsiUltraAndLWildEquiv

/-! ## Section 3: Complete `E_{3,5}` Dynamics, Arbitrary-`b` `W_2` Carry Solution-Independence, `p = 3` Bilinear-Wild Collapse, & `p = 3` Critical `U^9 = a^2(1 + U^4)` Survival -/

section Section3NonlinearAndP3

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem isZInvP_div_w11 (p : ℕ) (a : ℤ) (k : ℕ) {q : ℚ} (h : q = (a : ℚ) / (p : ℚ) ^ k) :
    IsZInvP p q := ⟨a, k, h⟩

private theorem rcrit_charP_w11 (p : ℕ) [Fact p.Prime] : CharP (RCrit p) p := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have h0 : (n : R1Quot p) = 0 :=
      toRCrit_injective p 0 (by rw [map_natCast, map_zero]; exact hn)
    exact (CharP.cast_eq_zero_iff (R1Quot p) p n).mp h0
  · intro hdvd
    have h0 : (n : R1Quot p) = 0 := (CharP.cast_eq_zero_iff (R1Quot p) p n).mpr hdvd
    rw [← map_natCast (toRCrit p 0), h0, map_zero]

private theorem r1_frob_surj_w11 (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    ∃ s : R1Quot p, s ^ p = x := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨M, hM⟩ := exists_inR1Layer p x
  have hx := eq_sum_of_inR1Layer p M hM
  let s : R1Quot p := ∑ r : Fin (p ^ M),
    mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M)
      (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt) x) *
    monomR1 p (1 / (p : ℚ) ^ (M + 1)) (by positivity) (isZInvP_inv_pow_w11 p (M + 1)) ^ r.1
  refine ⟨s, ?_⟩
  have hsum_pow : ∀ (I : Finset (Fin (p ^ M))) (f : Fin (p ^ M) → R1Quot p),
      (∑ i ∈ I, f i) ^ p = ∑ i ∈ I, (f i) ^ p := by
    intro I f; induction I using Finset.induction_on with
    | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_pow_char, ih]
  rw [hx]; dsimp only [s]; rw [hsum_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm r.1 p, pow_mul, monomR1_inv_pow_succ_pow]
  have hcp : ∀ c : ZMod p, mkScalar p c ^ p = mkScalar p c := fun c => by
    have hc : mkScalar p c = ((c.val : ℕ) : R1Quot p) := by
      rw [mkScalar_natCast_w11, ZMod.natCast_zmod_val]
    have hzp : c ^ p = c := ZMod.pow_card c
    calc mkScalar p c ^ p = ((c.val : ℕ) : R1Quot p) ^ p := by rw [hc]
      _ = ((c.val ^ p : ℕ) : R1Quot p) := by rw [Nat.cast_pow]
      _ = mkScalar p ((c.val ^ p : ℕ) : ZMod p) := (mkScalar_natCast_w11 p _).symm
      _ = mkScalar p (c ^ p) := by rw [Nat.cast_pow, ZMod.natCast_zmod_val]
      _ = mkScalar p c := by rw [hzp]
  rw [hcp]

private theorem r1_char2_two_eq_zero : (2 : R1Quot 2) = 0 := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  exact CharP.cast_eq_zero (R1Quot 2) 2

private theorem r1_char2_add_self (x : R1Quot 2) : x + x = 0 := by
  linear_combination x * r1_char2_two_eq_zero

private theorem r1_char2_sub_eq_add (x y : R1Quot 2) : x - y = x + y := by
  linear_combination -y * r1_char2_two_eq_zero

private theorem r1_char2_sq_add_w11 (x y : R1Quot 2) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  exact add_pow_char x y 2

private theorem r1_char2_pow4_add (x y : R1Quot 2) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  simpa using r1_add_pow_prime_pow_w11 2 2 x y

private theorem r1_char2_pow8_add (x y : R1Quot 2) : (x + y) ^ 8 = x ^ 8 + y ^ 8 := by
  simpa using r1_add_pow_prime_pow_w11 2 3 x y

private theorem r1_char2_pow5_add (x y : R1Quot 2) :
    (x + y) ^ 5 = x ^ 5 + x ^ 4 * y + x * y ^ 4 + y ^ 5 := by
  have h4 := r1_char2_pow4_add x y
  calc (x + y) ^ 5 = (x + y) ^ 4 * (x + y) := by ring
    _ = (x ^ 4 + y ^ 4) * (x + y) := by rw [h4]
    _ = x ^ 5 + x ^ 4 * y + x * y ^ 4 + y ^ 5 := by ring

private theorem hasLeadingVal_pow_prime_pow_w11 (p n : ℕ) [Fact p.Prime] {q : ℚ}
    {hq1 : q < 1} {hpnq1 : (p : ℚ) ^ n * q < 1} {x : R1Quot p}
    (hx : HasLeadingVal p q hq1 x) :
    HasLeadingVal p ((p : ℚ) ^ n * q) hpnq1 (x ^ (p ^ n)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hpn_pos : (0 : ℚ) < (p : ℚ) ^ n := pow_pos hp_pos n
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
  have hfx_in : InR1 p fx.1 := fx.2
  have hx_mk : x = mkR1 p fx.1 hfx_in := hfx.symm
  have hpow_mk : x ^ (p ^ n) = mkR1 p (fx.1 ^ (p ^ n)) (inR1_pow hfx_in _) := by
    rw [hx_mk, ← mkR1_pow]
  have hq_div : ((p : ℚ) ^ n * q) / (p : ℚ) ^ n = q := by field_simp [hpn_pos.ne']
  constructor
  · rw [hpow_mk, r1Coeff_mkR1, hahn_coeff_pow_prime_iter_w11, hq_div]
    have hc : fx.1.coeff q ≠ 0 := by rw [← r1Coeff_mkR1 p q hq1 hfx_in, ← hx_mk]; exact hx.1
    exact hc
  · intro r hr
    have hr1 : r < 1 := lt_trans hr hpnq1
    rw [hpow_mk, r1Coeff_mkR1, hahn_coeff_pow_prime_iter_w11]
    have hdiv_lt : r / (p : ℚ) ^ n < q := (div_lt_iff₀ hpn_pos).mpr (by linarith)
    have hdiv_lt1 : r / (p : ℚ) ^ n < 1 := lt_trans hdiv_lt hq1
    have h0 : fx.1.coeff (r / (p : ℚ) ^ n) = 0 := by
      rw [← r1Coeff_mkR1 p _ hdiv_lt1 hfx_in, ← hx_mk]; exact hx.2 _ hdiv_lt
    exact h0

private theorem hasLeadingVal_congr_w11 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    {h1 : q₁ < 1} {h2 : q₂ < 1} {x : R1Quot p}
    (hq : q₁ = q₂) (hx : HasLeadingVal p q₁ h1 x) : HasLeadingVal p q₂ h2 x := by
  subst hq; exact hx

private theorem hasLeadingVal_mul_w11 (p : ℕ) [Fact p.Prime] {a b : ℚ}
    {ha1 : a < 1} {hb1 : b < 1} {hab1 : a + b < 1} {x y : R1Quot p}
    (hx : HasLeadingVal p a ha1 x) (hy : HasLeadingVal p b hb1 y) :
    HasLeadingVal p (a + b) hab1 (x * y) := by
  refine ⟨?_, ?_⟩
  · rw [r1Coeff_mul_leading p (ha1 := ha1) (hb1 := hb1) (hab1 := hab1)
      (fun r _ hr => hx.2 r hr) (fun r _ hr => hy.2 r hr)]
    exact mul_ne_zero hx.1 hy.1
  · intro q hq
    have hge := r1ValGe_mul p (fun r _ hr => hx.2 r hr) (fun r _ hr => hy.2 r hr)
    exact hge q (lt_trans hq hab1) hq

private theorem r1ValGe_of_asExtEmbed_w11 (p : ℕ) [Fact p.Prime] {r : ℚ} {x : R1Quot p}
    (h : R1ValGe p r (asExtEmbed p x)) : R1ValGe p r x := by
  by_contra hnot
  have hx_ne : x ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p _)
  obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero p hx_ne
  have hq_lt : q < r := by
    by_contra hge; push Not at hge
    exact hnot fun s _ hs => hlead.2 s (by linarith)
  have hlead_phi := (asExtEmbed_preserves_leadingVal p x).mpr hlead
  exact hlead_phi.1 (h q hq1 hq_lt)

private theorem hasLeadingVal_add_of_gt_w11 (p : ℕ) [Fact p.Prime] {q : ℚ} {hq1 : q < 1}
    {x y : R1Quot p} (hx : HasLeadingVal p q hq1 x) (hy : R1ValGt p q y) :
    HasLeadingVal p q hq1 (x + y) := by
  refine ⟨?_, ?_⟩
  · rw [r1Coeff_add, hy q hq1 le_rfl, add_zero]; exact hx.1
  · intro r hr
    rw [r1Coeff_add, hx.2 r hr, hy r (lt_trans hr hq1) hr.le, add_zero]

/-! ### Part 3A: Complete `E_{3,5}` Theory (`p = 2`) -/

/-- Nonlinear subcritical predicate `E_{3,5}(R, a) := ∃ U : R, U ^ 8 = a * (1 + U ^ 5)` (`τ = 6/7`). -/
def E35Pred (R : Type*) [CommRing R] (a : R) : Prop :=
  ∃ U : R, U ^ 8 = a * (1 + U ^ 5)

/-- Any solution `U^8 = a * (1 + U^5)` with `a ∈ IsInvPElem 2 (R1Quot 2)` has exact leading
valuation `1/16`. -/
private theorem E35_sol_hasLeadingVal_1_16 {a U : R1Quot 2}
    (ha : IsInvPElem 2 (R1Quot 2) a) (hU : U ^ 8 = a * (1 + U ^ 5)) :
    HasLeadingVal 2 (1 / 16 : ℚ) (by norm_num) U := by
  have ha_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) a := by
    simpa using isInvPElem_R1_hasLeadingVal_w11 2 ha
  have hU_ne : U ≠ 0 := by
    intro h0; rw [h0] at hU; simp only [zero_pow (by norm_num : 8 ≠ 0),
      zero_pow (by norm_num : 5 ≠ 0), add_zero, mul_one] at hU
    exact ha.1 hU.symm
  obtain ⟨q, hq1, hq0, _, hq_lead⟩ := exists_leadingVal_of_ne_zero 2 hU_ne
  have hq_pos : 0 < q := by
    by_contra hle; have hq_eq0 : q = 0 := le_antisymm (not_lt.mp hle) hq0
    subst hq_eq0
    have hU8_c0 : r1Coeff 2 0 (by norm_num) (U ^ 8) ≠ 0 := by
      rw [r1Coeff_zero_pow]; exact pow_ne_zero 8 hq_lead.1
    have hrhs_c0 : r1Coeff 2 0 (by norm_num) (a * (1 + U ^ 5)) = 0 :=
      (r1ValGe_mul 2 (fun r _ hr => ha_lead.2 r hr) (r1ValGe_zero_all 2 _)) 0 (by norm_num) (by norm_num)
    exact hU8_c0 (hU ▸ hrhs_c0)
  have h1_lead : HasLeadingVal 2 (0 : ℚ) (by norm_num) (1 : R1Quot 2) := by
    have h1 : (1 : R1Quot 2) = mkScalar 2 1 := (mkScalar_one (p := 2)).symm
    refine ⟨?_, fun r hr => ?_⟩
    · rw [h1]; unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single_same]; exact one_ne_zero
    · rw [h1]; unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single, ite_eq_right hr.ne]
  have hU5_gt0 : R1ValGt 2 0 (U ^ 5) := by
    have hge := r1ValGe_pow_w11 2 (fun r _ hr => hq_lead.2 r hr) 5
    intro r hr1 hrle; exact hge r hr1 (by push_cast; linarith)
  have hunit_lead : HasLeadingVal 2 (0 : ℚ) (by norm_num) (1 + U ^ 5) :=
    hasLeadingVal_add_of_gt_w11 2 h1_lead hU5_gt0
  have hrhs_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) (a * (1 + U ^ 5)) :=
    hasLeadingVal_congr_w11 2 (by norm_num) (hasLeadingVal_mul_w11 2 (hab1 := by norm_num) ha_lead hunit_lead)
  have h8q_lt1 : (2 : ℚ) ^ 3 * q < 1 := by
    by_contra hge; push Not at hge
    have hU8_0 : U ^ 8 = 0 :=
      (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by push_cast; linarith) (r1ValGe_pow_w11 2 (fun r _ hr => hq_lead.2 r hr) 8))
    rw [hU8_0] at hU
    exact hrhs_lead.1 (hU ▸ r1Coeff_zero 2 _ (by norm_num))
  have hU8_lead : HasLeadingVal 2 ((2 : ℚ) ^ 3 * q) h8q_lt1 (U ^ 8) :=
    hasLeadingVal_pow_prime_pow_w11 2 3 (hpnq1 := h8q_lt1) hq_lead
  rw [hU] at hU8_lead
  have heq := leadingVal_unique 2 hU8_lead hrhs_lead
  have hq_eq : q = 1 / 16 := by linarith
  subst hq_eq; exact hq_lead

/-- **One-Step Exact Linear Solver for `E_{3,5}` in `R1Quot 2`:**
If `a ∈ IsInvPElem 2 (R1Quot 2)`, `U₀` has leading valuation `1/16`, and the residual
`U₀ ^ 8 + a * (1 + U₀ ^ 5)` has valuation `≥ 7/8`, then a single linear correction `U = U₀ + d`
(`v(d) ≥ 1/8`) solves `U ^ 8 = a * (1 + U ^ 5)` identically! -/
theorem R1_E35_solve_of_approx {a U₀ : R1Quot 2}
    (ha : IsInvPElem 2 (R1Quot 2) a)
    (hU₀ : HasLeadingVal 2 (1 / 16 : ℚ) (by norm_num) U₀)
    (hrem : R1ValGe 2 (7 / 8 : ℚ) (U₀ ^ 8 + a * (1 + U₀ ^ 5))) :
    E35Pred (R1Quot 2) a := by
  have ha_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) a := by
    simpa using isInvPElem_R1_hasLeadingVal_w11 2 ha
  have hU₀4_lead : HasLeadingVal 2 (1 / 4 : ℚ) (by norm_num) (U₀ ^ 4) :=
    hasLeadingVal_congr_w11 2 (by norm_num) (hasLeadingVal_pow_prime_pow_w11 2 2 (hpnq1 := by norm_num) hU₀)
  have haU4_lead : HasLeadingVal 2 (3 / 4 : ℚ) (by norm_num) (a * U₀ ^ 4) :=
    hasLeadingVal_congr_w11 2 (by norm_num) (hasLeadingVal_mul_w11 2 (hab1 := by norm_num) ha_lead hU₀4_lead)
  set rem := U₀ ^ 8 + a * (1 + U₀ ^ 5)
  have hdvd : a * U₀ ^ 4 ∣ rem := by
    rw [R1_dvd_iff_valGe]
    refine ⟨fun h0 => (haU4_lead.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num))).elim, fun b hb1 hblead => ?_⟩
    rw [leadingVal_unique 2 hblead haU4_lead]
    exact r1ValGe_mono 2 (by norm_num) hrem
  obtain ⟨d, hd_eq⟩ := hdvd
  have hd_ge : R1ValGe 2 (1 / 8 : ℚ) d := by
    by_contra hnot
    have hd_ne : d ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 _)
    obtain ⟨qd, hqd1, _, _, hqd_lead⟩ := exists_leadingVal_of_ne_zero 2 hd_ne
    have hqd_lt : qd < 1 / 8 := by
      by_contra hge; push Not at hge
      exact hnot fun r _ hr => hqd_lead.2 r (by linarith)
    have hsum_lt1 : (3 / 4 : ℚ) + qd < 1 := by linarith
    have hmul_lead := hasLeadingVal_mul_w11 2 (hab1 := hsum_lt1) haU4_lead hqd_lead
    rw [← hd_eq] at hmul_lead
    exact hmul_lead.1 (hrem _ hsum_lt1 (by linarith))
  have hd8_0 : d ^ 8 = 0 :=
    (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hd_ge 8))
  have ha_ge : R1ValGe 2 (1 / 2 : ℚ) a := fun r _ hr => ha_lead.2 r hr
  have hU₀_ge : R1ValGe 2 (1 / 16 : ℚ) U₀ := fun r _ hr => hU₀.2 r hr
  have haUd4_0 : a * (U₀ * d ^ 4) = 0 := by
    apply (r1ValGe_one_iff_eq_zero 2).mp
    apply r1ValGe_mono 2 (by push_cast; norm_num : (1 : ℚ) ≤ 1 / 2 + (1 / 16 + (4 : ℕ) * (1 / 8)))
    exact r1ValGe_mul 2 ha_ge (r1ValGe_mul 2 hU₀_ge (r1ValGe_pow_w11 2 hd_ge 4))
  have had5_0 : a * d ^ 5 = 0 := by
    apply (r1ValGe_one_iff_eq_zero 2).mp
    apply r1ValGe_mono 2 (by push_cast; norm_num : (1 : ℚ) ≤ 1 / 2 + (5 : ℕ) * (1 / 8))
    exact r1ValGe_mul 2 ha_ge (r1ValGe_pow_w11 2 hd_ge 5)
  refine ⟨U₀ + d, ?_⟩
  rw [r1_char2_pow8_add, hd8_0, add_zero, r1_char2_pow5_add]
  have hrew : a * (1 + (U₀ ^ 5 + U₀ ^ 4 * d + U₀ * d ^ 4 + d ^ 5)) =
      a * (1 + U₀ ^ 5) + a * U₀ ^ 4 * d + a * (U₀ * d ^ 4) + a * d ^ 5 := by ring
  rw [hrew, haUd4_0, had5_0, add_zero, add_zero, ← hd_eq]
  dsimp only [rem]
  linear_combination -(a * (1 + U₀ ^ 5)) * r1_char2_two_eq_zero

/-- **THEOREM 3A (`7/8`-Ball Hensel Invariance of `E_{3,5}` in `R1Quot 2`):**
For any `a, b ∈ IsInvPElem 2 (R1Quot 2)` with `R1ValGe 2 (7/8) (b - a)`:
`E35Pred (R1Quot 2) b ↔ E35Pred (R1Quot 2) a`! -/
theorem R1_E35_hensel_invariance {a b : R1Quot 2}
    (ha : IsInvPElem 2 (R1Quot 2) a) (hb : IsInvPElem 2 (R1Quot 2) b)
    (hdiff : R1ValGe 2 (7 / 8 : ℚ) (b - a)) :
    E35Pred (R1Quot 2) b ↔ E35Pred (R1Quot 2) a := by
  have hdir : ∀ {x y : R1Quot 2}, IsInvPElem 2 (R1Quot 2) x → IsInvPElem 2 (R1Quot 2) y →
      R1ValGe 2 (7 / 8 : ℚ) (y - x) → E35Pred (R1Quot 2) x → E35Pred (R1Quot 2) y := by
    intro x y hx hy hxy ⟨U, hU⟩
    have hU_lead := E35_sol_hasLeadingVal_1_16 hx hU
    apply R1_E35_solve_of_approx hy hU_lead
    have hrew : U ^ 8 + y * (1 + U ^ 5) = (y - x) * (1 + U ^ 5) := by
      rw [hU]; linear_combination (x * (1 + U ^ 5)) * r1_char2_two_eq_zero
    rw [hrew]
    simpa [add_zero] using r1ValGe_mul 2 hxy (r1ValGe_zero_all 2 (1 + U ^ 5))
  refine ⟨hdir hb ha ?_, hdir ha hb hdiff⟩
  have : a - b = -(b - a) := by ring
  rw [this]; exact r1ValGe_neg_w11 2 hdiff

/-- **HEADLINE THEOREM 3B (Global `E_{3,5}` Reflection Under `asExtEmbed 2` via `tauP 2` Mod-`1/4` Descent):**
For EVERY `a ∈ IsInvPElem 2 (R1Quot 2)`:
`E35Pred (R1Quot 2) (asExtEmbed 2 a) ↔ E35Pred (R1Quot 2) a`! -/
theorem E35_asExtEmbed_iff {a : R1Quot 2} (ha : IsInvPElem 2 (R1Quot 2) a) :
    E35Pred (R1Quot 2) (asExtEmbed 2 a) ↔ E35Pred (R1Quot 2) a := by
  constructor
  · rintro ⟨U, hU⟩
    have ha_phi : IsInvPElem 2 (R1Quot 2) (asExtEmbed 2 a) := asExtEmbed_isInvPElem 2 ha
    have ha_phi_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) (asExtEmbed 2 a) := by
      simpa using isInvPElem_R1_hasLeadingVal_w11 2 ha_phi
    have hU_lead := E35_sol_hasLeadingVal_1_16 ha_phi hU
    have hU4_lead : HasLeadingVal 2 (1 / 4 : ℚ) (by norm_num) (U ^ 4) :=
      hasLeadingVal_congr_w11 2 (by norm_num) (hasLeadingVal_pow_prime_pow_w11 2 2 (hpnq1 := by norm_num) hU_lead)
    have haU4_lead : HasLeadingVal 2 (3 / 4 : ℚ) (by norm_num) (asExtEmbed 2 a * U ^ 4) :=
      hasLeadingVal_congr_w11 2 (by norm_num) (hasLeadingVal_mul_w11 2 (hab1 := by norm_num) ha_phi_lead hU4_lead)
    -- Step 1: Apply `tauP 2` (which fixes `asExtEmbed 2 a`) and set `D := tauP 2 U - U = tauP 2 U + U`!
    set D := tauP 2 U - U
    have htauU : tauP 2 U = U + D := by dsimp only [D]; ring
    have htau_eq : (tauP 2 U) ^ 8 = asExtEmbed 2 a * (1 + (tauP 2 U) ^ 5) := by
      have h := congrArg (tauP 2) hU
      rw [map_pow, map_mul, map_add, map_one, map_pow, tauP_comp_asExtEmbed] at h
      exact h
    have hD_eq : D ^ 8 + asExtEmbed 2 a * U ^ 4 * D + asExtEmbed 2 a * U * D ^ 4 + asExtEmbed 2 a * D ^ 5 = 0 := by
      rw [htauU, r1_char2_pow8_add, r1_char2_pow5_add] at htau_eq
      have hchar := r1_char2_add_self (U ^ 8)
      have hchar2 := r1_char2_add_self (asExtEmbed 2 a * (1 + U ^ 5))
      have h1 : (U ^ 8 + D ^ 8) + (asExtEmbed 2 a * (1 + U ^ 5) + asExtEmbed 2 a * U ^ 4 * D +
          asExtEmbed 2 a * U * D ^ 4 + asExtEmbed 2 a * D ^ 5) = 0 := by
        have h2 : asExtEmbed 2 a * (1 + (U ^ 5 + U ^ 4 * D + U * D ^ 4 + D ^ 5)) =
            asExtEmbed 2 a * (1 + U ^ 5) + asExtEmbed 2 a * U ^ 4 * D +
            asExtEmbed 2 a * U * D ^ 4 + asExtEmbed 2 a * D ^ 5 := by ring
        rw [h2] at htau_eq
        have hself := r1_char2_add_self (U ^ 8 + D ^ 8)
        rw [← htau_eq]; exact hself
      rw [hU] at h1
      linear_combination h1 - hchar2
    -- Step 2: Prove `R1ValGe 2 (1/4) D` (because `3/28 ∉ ℤ[1/2]` blocks the valuation crossover!)
    have hD_ge_quarter : R1ValGe 2 (1 / (2 : ℚ) ^ 2) D := by
      by_contra hnot
      have hD_ne : D ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 _)
      obtain ⟨q, hq1, hq0, hqp, hq_lead⟩ := exists_leadingVal_of_ne_zero 2 hD_ne
      have hq_lt : q < 1 / 4 := by
        by_contra hge; push Not at hge
        exact hnot fun r _ hr => hq_lead.2 r (by norm_num at hr; linarith)
      have ha_ge : R1ValGe 2 (1 / 2 : ℚ) (asExtEmbed 2 a) := fun r _ hr => ha_phi_lead.2 r hr
      have hU_ge : R1ValGe 2 (1 / 16 : ℚ) U := fun r _ hr => hU_lead.2 r hr
      have hD_ge : R1ValGe 2 q D := fun r _ hr => hq_lead.2 r hr
      have h328_ne : q ≠ 3 / 28 := by
        intro hEq
        obtain ⟨num, k, hnk⟩ := exists_nat_div_pow_p_w11 2 hq0 hqp
        rw [hEq] at hnk
        have hcross : 3 * (2 : ℚ) ^ k = 28 * (num : ℚ) := by
          have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
          have hm := congrArg (· * (28 * (2 : ℚ) ^ k)) hnk
          field_simp [hpos.ne'] at hm; push_cast at hm; linarith
        have hnat : 3 * 2 ^ k = 28 * num := by exact_mod_cast hcross
        have hdvd7 : 7 ∣ 3 * 2 ^ k := ⟨4 * num, by omega⟩
        have h7p : Nat.Prime 7 := by decide
        rcases h7p.dvd_mul.mp hdvd7 with h73 | h72
        · omega
        · have : 7 ∣ 2 := h7p.dvd_of_dvd_pow h72
          omega
      rcases lt_or_gt_of_ne h328_ne with hlt | hgt
      · -- Case `q < 3/28`: `8q < 6/7 < 1` is the unique minimum among `{8q, 3/4 + q, 9/16 + 4q, 1/2 + 5q}`!
        have h8q_lt1 : (2 : ℚ) ^ 3 * q < 1 := by linarith
        have hD8_lead : HasLeadingVal 2 ((2 : ℚ) ^ 3 * q) h8q_lt1 (D ^ 8) :=
          hasLeadingVal_pow_prime_pow_w11 2 3 (hpnq1 := h8q_lt1) hq_lead
        have hc1 : r1Coeff 2 ((2 : ℚ) ^ 3 * q) h8q_lt1 (asExtEmbed 2 a * U ^ 4 * D) = 0 :=
          (r1ValGe_mul 2 (fun r _ hr => haU4_lead.2 r hr) hD_ge) _ h8q_lt1 (by linarith)
        have hc2 : r1Coeff 2 ((2 : ℚ) ^ 3 * q) h8q_lt1 (asExtEmbed 2 a * U * D ^ 4) = 0 :=
          (r1ValGe_mul 2 (r1ValGe_mul 2 ha_ge hU_ge) (r1ValGe_pow_w11 2 hD_ge 4)) _ h8q_lt1 (by push_cast; linarith)
        have hc3 : r1Coeff 2 ((2 : ℚ) ^ 3 * q) h8q_lt1 (asExtEmbed 2 a * D ^ 5) = 0 :=
          (r1ValGe_mul 2 ha_ge (r1ValGe_pow_w11 2 hD_ge 5)) _ h8q_lt1 (by push_cast; linarith)
        have h0 := congrArg (r1Coeff 2 ((2 : ℚ) ^ 3 * q) h8q_lt1) hD_eq
        rw [r1Coeff_add, r1Coeff_add, r1Coeff_add, hc1, hc2, hc3, r1Coeff_zero,
          add_zero, add_zero, add_zero] at h0
        exact hD8_lead.1 h0
      · -- Case `3/28 < q < 1/4`: `3/4 + q < 1` is the unique minimum among `{8q, 3/4 + q, 9/16 + 4q, 1/2 + 5q}`!
        have hsum_lt1 : (3 / 4 : ℚ) + q < 1 := by linarith
        have hlin_lead : HasLeadingVal 2 ((3 / 4 : ℚ) + q) hsum_lt1 (asExtEmbed 2 a * U ^ 4 * D) :=
          hasLeadingVal_mul_w11 2 (hab1 := hsum_lt1) haU4_lead hq_lead
        have hc0 : r1Coeff 2 ((3 / 4 : ℚ) + q) hsum_lt1 (D ^ 8) = 0 :=
          (r1ValGe_pow_w11 2 hD_ge 8) _ hsum_lt1 (by push_cast; linarith)
        have hc2 : r1Coeff 2 ((3 / 4 : ℚ) + q) hsum_lt1 (asExtEmbed 2 a * U * D ^ 4) = 0 :=
          (r1ValGe_mul 2 (r1ValGe_mul 2 ha_ge hU_ge) (r1ValGe_pow_w11 2 hD_ge 4)) _ hsum_lt1 (by push_cast; linarith)
        have hc3 : r1Coeff 2 ((3 / 4 : ℚ) + q) hsum_lt1 (asExtEmbed 2 a * D ^ 5) = 0 :=
          (r1ValGe_mul 2 ha_ge (r1ValGe_pow_w11 2 hD_ge 5)) _ hsum_lt1 (by push_cast; linarith)
        have h0 := congrArg (r1Coeff 2 ((3 / 4 : ℚ) + q) hsum_lt1) hD_eq
        rw [r1Coeff_add, r1Coeff_add, r1Coeff_add, hc0, hc2, hc3, r1Coeff_zero,
          zero_add, add_zero, add_zero] at h0
        exact hlin_lead.1 h0
    -- Step 3: Apply `tauP_fix_mod_pow_descent 2 2` to get `y` with `R1ValGe 2 (1/8) (U - asExtEmbed 2 y)`!
    obtain ⟨y, hy_ge⟩ := tauP_fix_mod_pow_descent 2 2 (by norm_num) hD_ge_quarter
    set δ := U - asExtEmbed 2 y
    have hδ_ge : R1ValGe 2 (1 / 8 : ℚ) δ := r1ValGe_mono 2 (by norm_num) hy_ge
    have hU_eq : U = asExtEmbed 2 y + δ := by dsimp only [δ]; ring
    have hφy_eq : asExtEmbed 2 y = U + δ := by
      dsimp only [δ]; rw [r1_char2_sub_eq_add]; have h := r1_char2_add_self U; linear_combination -h
    have hδ_gt16 : R1ValGt 2 (1 / 16 : ℚ) δ := fun r hr1 hrle => hδ_ge r hr1 (by linarith)
    have hφy_lead : HasLeadingVal 2 (1 / 16 : ℚ) (by norm_num) (asExtEmbed 2 y) := by
      rw [hφy_eq]; exact hasLeadingVal_add_of_gt_w11 2 hU_lead hδ_gt16
    have hy_lead : HasLeadingVal 2 (1 / 16 : ℚ) (by norm_num) y :=
      (asExtEmbed_preserves_leadingVal 2 y).mp hφy_lead
    -- Step 4: Show `asExtEmbed 2 (y ^ 8 + a * (1 + y ^ 5))` has valuation `≥ 7/8`, pull back to `y`!
    have hδ8_0 : δ ^ 8 = 0 :=
      (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by norm_num) (r1ValGe_pow_w11 2 hδ_ge 8))
    have ha_ge : R1ValGe 2 (1 / 2 : ℚ) (asExtEmbed 2 a) := fun r _ hr => ha_phi_lead.2 r hr
    have hU_ge : R1ValGe 2 (1 / 16 : ℚ) U := fun r _ hr => hU_lead.2 r hr
    have hphi_res_eq : asExtEmbed 2 (y ^ 8 + a * (1 + y ^ 5)) =
        asExtEmbed 2 a * U ^ 4 * δ + asExtEmbed 2 a * U * δ ^ 4 + asExtEmbed 2 a * δ ^ 5 := by
      rw [map_add, map_pow, map_mul, map_add, map_one, map_pow, hφy_eq,
        r1_char2_pow8_add, hδ8_0, add_zero, r1_char2_pow5_add, hU]
      have hchar := r1_char2_add_self (asExtEmbed 2 a * (1 + U ^ 5))
      linear_combination hchar
    have hphi_res_ge : R1ValGe 2 (7 / 8 : ℚ) (asExtEmbed 2 (y ^ 8 + a * (1 + y ^ 5))) := by
      rw [hphi_res_eq]
      have h1 : R1ValGe 2 (7 / 8 : ℚ) (asExtEmbed 2 a * U ^ 4 * δ) := by
        have h := r1ValGe_mul 2 (fun r _ hr => haU4_lead.2 r hr) hδ_ge
        exact r1ValGe_mono 2 (by norm_num) h
      have h2 : R1ValGe 2 (7 / 8 : ℚ) (asExtEmbed 2 a * U * δ ^ 4) := by
        have h := r1ValGe_mul 2 (r1ValGe_mul 2 ha_ge hU_ge) (r1ValGe_pow_w11 2 hδ_ge 4)
        exact r1ValGe_mono 2 (by push_cast; norm_num) h
      have h3 : R1ValGe 2 (7 / 8 : ℚ) (asExtEmbed 2 a * δ ^ 5) := by
        have h := r1ValGe_mul 2 ha_ge (r1ValGe_pow_w11 2 hδ_ge 5)
        exact r1ValGe_mono 2 (by push_cast; norm_num) h
      exact r1ValGe_add 2 (r1ValGe_add 2 h1 h2) h3
    exact R1_E35_solve_of_approx ha hy_lead (r1ValGe_of_asExtEmbed_w11 2 hphi_res_ge)
  · rintro ⟨U, hU⟩
    refine ⟨asExtEmbed 2 U, ?_⟩
    rw [← map_pow, hU, map_mul, map_add, map_one, map_pow]

/-- **COROLLARY 3C (Global `E_{3,5}` Equivalence Between `RCrit 2` and `R1Quot 2`):**
For EVERY `a ∈ IsInvPElem 2 (R1Quot 2)`:
`E35Pred (RCrit 2) (toRCrit 2 0 a) ↔ E35Pred (R1Quot 2) a`! -/
theorem E35_RCrit_iff_R1 {a : R1Quot 2} (ha : IsInvPElem 2 (R1Quot 2) a) :
    E35Pred (RCrit 2) (toRCrit 2 0 a) ↔ E35Pred (R1Quot 2) a := by
  have hiter : ∀ k : ℕ, E35Pred (R1Quot 2) (asExtIter 2 k a) ↔ E35Pred (R1Quot 2) a := by
    intro k; induction k with
    | zero => rw [asExtIter_zero]
    | succ k ih =>
      rw [asExtIter_succ, E35_asExtEmbed_iff (asExtIter_isInvPElem 2 k ha), ih]
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨k, u, rfl⟩ := exists_toRCrit 2 U
    have hlift : toRCrit 2 0 a = toRCrit 2 k (asExtIter 2 k a) := by
      change mkRCrit 2 0 a = mkRCrit 2 k _; rw [mkRCrit_eq_iff]
      exact ⟨k, Nat.zero_le k, le_rfl, by simp [asExtIter_zero]⟩
    rw [hlift, ← map_pow, ← map_pow, ← map_one (toRCrit 2 k), ← map_add, ← map_mul] at hU
    exact (hiter k).mp ⟨u, toRCrit_injective 2 k hU⟩
  · rintro ⟨U, hU⟩
    refine ⟨toRCrit 2 0 U, ?_⟩
    rw [← map_pow, hU, map_mul, map_add, map_one, map_pow]

/-- **THEOREM 3D (Universal Period-2 Invariance of `E_{3,5}` Under `critStep2 ∘ critStep2`):**
For EVERY `b ∈ IsInvPElem 2 (R1Quot 2)`:
`E35Pred (R1Quot 2) (critStep2 (critStep2 b)) ↔ E35Pred (R1Quot 2) b`! -/
theorem E35_critStep2_sq_iff {b : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b) :
    E35Pred (R1Quot 2) (critStep2 (critStep2 b)) ↔ E35Pred (R1Quot 2) b := by
  have hT_inv : IsInvPElem 2 (R1Quot 2) (critStep2 b) := critStep2_isInv2 hb
  have hT2_inv : IsInvPElem 2 (R1Quot 2) (critStep2 (critStep2 b)) := critStep2_isInv2 hT_inv
  obtain ⟨s, hs⟩ := r1_frob_surj_w11 2 b
  obtain ⟨r, hr⟩ := r1_frob_surj_w11 2 s
  have hs_sq : s ^ 2 = b := hs
  have hr_sq : r ^ 2 = s := hr
  have hT1 : critStep2 b = b * (1 + s) := critStep2_eq_of_sq hb hs_sq
  have hs1_sq : (s * (1 + r)) ^ 2 = critStep2 b := by
    rw [mul_pow, r1_char2_sq_add_w11, one_pow, hs_sq, hr_sq, hT1]
  have hT2 : critStep2 (critStep2 b) = b * (1 + r ^ 3) := by
    rw [critStep2_eq_of_sq hT_inv hs1_sq, hT1]
    have hb2 : b ^ 2 = 0 := hb.2.1
    have hr3 : r ^ 3 = s * r := by rw [pow_succ, pow_two, ← pow_two, hr_sq]
    have hchar := r1_char2_add_self s
    calc b * (1 + s) * (1 + s * (1 + r))
        = b + b * (s + s) + b * s ^ 2 + b * (s * r) + b * s ^ 2 * r := by ring
      _ = b + b * 0 + b * b + b * r ^ 3 + b * b * r := by rw [hchar, hs_sq, ← hr3]
      _ = b + b ^ 2 + b * r ^ 3 + b ^ 2 * r := by ring
      _ = b * (1 + r ^ 3) := by rw [hb2]; ring
  have hb_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) b := by
    simpa using isInvPElem_R1_hasLeadingVal_w11 2 hb
  have hs_ge : R1ValGe 2 (1 / 4 : ℚ) s := by
    have hb_ge : R1ValGe 2 ((2 : ℚ) * (1 / 4 : ℚ)) (s ^ 2) := by
      rw [hs_sq]; exact fun q _ hq => hb_lead.2 q (by linarith)
    exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) hb_ge
  have hr_ge : R1ValGe 2 (1 / 8 : ℚ) r := by
    have hs_ge' : R1ValGe 2 ((2 : ℚ) * (1 / 8 : ℚ)) (r ^ 2) := by
      rw [hr_sq]; exact r1ValGe_mono 2 (by norm_num) hs_ge
    exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) hs_ge'
  have hdiff : R1ValGe 2 (7 / 8 : ℚ) (critStep2 (critStep2 b) - b) := by
    rw [hT2, r1_char2_sub_eq_add]
    have hrew : b * (1 + r ^ 3) + b = b * r ^ 3 := by
      have h := r1_char2_add_self b; linear_combination h
    rw [hrew]
    exact r1ValGe_mono 2 (by push_cast; norm_num)
      (r1ValGe_mul 2 (fun q _ hq => hb_lead.2 q hq) (r1ValGe_pow_w11 2 hr_ge 3))
  exact R1_E35_hensel_invariance hb hT2_inv hdiff

/-- Telescoping ray helper for `D ^ 8 + t^{3/4} * D = R` in `R1Quot 2` along the strictly increasing
dyadic ray `ray8 q₀ k` (`ray8 q₀ 0 = q₀`, `ray8 q₀ (k + 1) = 3/4 + ray8 q₀ k / 8 < 6/7`). -/
private def ray8 (q₀ : ℚ) : ℕ → ℚ
  | 0 => q₀
  | k + 1 => 3 / 4 + ray8 q₀ k / 8

private theorem ray8_lt_six_sevenths {q₀ : ℚ} (hq₀ : q₀ < 6 / 7) (k : ℕ) :
    ray8 q₀ k < 6 / 7 := by
  induction k with
  | zero => exact hq₀
  | succ k ih => unfold ray8; linarith

private theorem ray8_strictMono {q₀ : ℚ} (hq₀ : q₀ < 6 / 7) :
    StrictMono (ray8 q₀) := by
  apply strictMono_nat_of_lt_succ; intro k
  have hk := ray8_lt_six_sevenths hq₀ k
  change ray8 q₀ k < 3 / 4 + ray8 q₀ k / 8; linarith

private theorem ray8_ge_init {q₀ : ℚ} (hq₀ : q₀ < 6 / 7) (k : ℕ) :
    q₀ ≤ ray8 q₀ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact le_rfl
  · exact (ray8_strictMono hq₀ hpos).le

private theorem telescoping_ray_deg8_t34 {D R : R1Quot 2} {q₀ : ℚ}
    (hq₀_lo : 3 / 4 ≤ q₀) (hq₀_hi : q₀ < 6 / 7)
    (heq : D ^ 8 + monomR1 2 (3 / 4 : ℚ) (by norm_num) (isZInvP_div_w11 2 3 2 (by norm_num)) * D = R)
    (hD_init : r1Coeff 2 (q₀ - 3 / 4) (by linarith) D = 0) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∑ k ∈ Finset.range M, r1Coeff 2 (ray8 q₀ k) (by linarith [ray8_lt_six_sevenths hq₀_hi k]) R = 0 := by
  obtain ⟨L, hL⟩ := exists_inR1Layer 2 D
  -- The strictly increasing sequence `k ↦ ray8 q₀ k / 8` cannot stay inside the finite layer `2^L`!
  have hex_zero : ∃ M : ℕ, 1 ≤ M ∧
      r1Coeff 2 (ray8 q₀ (M - 1) / 8) (by linarith [ray8_lt_six_sevenths hq₀_hi (M - 1)]) D = 0 := by
    by_contra hall
    push Not at hall
    have hall' : ∀ k : ℕ, r1Coeff 2 (ray8 q₀ k / 8) (by linarith [ray8_lt_six_sevenths hq₀_hi k]) D ≠ 0 := by
      intro k; simpa using hall (k + 1) (Nat.succ_pos k)
    let f : Fin (2 ^ L + 1) → Fin (2 ^ L) := fun i =>
      let r := Classical.choose (hL _ (by linarith [ray8_lt_six_sevenths hq₀_hi i.1]) (hall' i.1))
      have hr_eq : ray8 q₀ i.1 / 8 = (r : ℚ) / (2 : ℚ) ^ L :=
        Classical.choose_spec (hL _ (by linarith [ray8_lt_six_sevenths hq₀_hi i.1]) (hall' i.1))
      have hr_lt : r < 2 ^ L := by
        have hlt1 : ray8 q₀ i.1 / 8 < 1 := by linarith [ray8_lt_six_sevenths hq₀_hi i.1]
        rw [hr_eq, div_lt_one (by positivity : (0 : ℚ) < (2 : ℚ) ^ L)] at hlt1
        exact_mod_cast hlt1
      ⟨r, hr_lt⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : (f i).1 = (f j).1 := congrArg Fin.val hij
      have hi_eq := Classical.choose_spec (hL _ (by linarith [ray8_lt_six_sevenths hq₀_hi i.1]) (hall' i.1))
      have hj_eq := Classical.choose_spec (hL _ (by linarith [ray8_lt_six_sevenths hq₀_hi j.1]) (hall' j.1))
      have hq_eq : ray8 q₀ i.1 / 8 = ray8 q₀ j.1 / 8 := by
        rw [hi_eq, hj_eq]; change ((f i).1 : ℚ) / (2 : ℚ) ^ L = ((f j).1 : ℚ) / (2 : ℚ) ^ L
        rw [hval]
      have hr_eq : ray8 q₀ i.1 = ray8 q₀ j.1 := by linarith
      exact Fin.ext ((ray8_strictMono hq₀_hi).injective hr_eq)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp at hcard
  obtain ⟨M, hM1, hDM⟩ := hex_zero
  refine ⟨M, hM1, ?_⟩
  -- Compute `(D ^ 8).coeff q = D.coeff (q / 8)` and `(t^{3/4} * D).coeff q = D.coeff (q - 3/4)`!
  obtain ⟨fD, hfD⟩ := Quotient.exists_rep D
  have hfD_in : InR1 2 fD.1 := fD.2
  have hD_mk : D = mkR1 2 fD.1 hfD_in := hfD.symm
  have hD8_coeff : ∀ (q : ℚ) (hq1 : q < 1),
      r1Coeff 2 q hq1 (D ^ 8) = r1Coeff 2 (q / 8) (by linarith) D := by
    intro q hq1
    have hpow : D ^ 8 = mkR1 2 (fD.1 ^ (2 ^ 3)) (inR1_pow hfD_in _) := by
      rw [hD_mk, show (8 : ℕ) = 2 ^ 3 by rfl, ← mkR1_pow]
    rw [hpow, r1Coeff_mkR1, hahn_coeff_pow_prime_iter_w11]
    have hq_div : q / ((2 : ℕ) : ℚ) ^ 3 = q / 8 := by norm_num
    rw [hq_div, hD_mk, r1Coeff_mkR1]
  have ht34_coeff : ∀ (q : ℚ) (hq1 : q < 1), 3 / 4 ≤ q →
      r1Coeff 2 q hq1 (monomR1 2 (3 / 4 : ℚ) (by norm_num) (isZInvP_div_w11 2 3 2 (by norm_num)) * D) =
        r1Coeff 2 (q - 3 / 4) (by linarith) D := by
    intro q hq1 _
    unfold monomR1
    rw [hD_mk, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul, one_mul]
  -- Now prove the exact telescoping sum for ALL `m ≥ 1`:
  have htele : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range m, r1Coeff 2 (ray8 q₀ k) (by linarith [ray8_lt_six_sevenths hq₀_hi k]) R =
        r1Coeff 2 (q₀ - 3 / 4) (by linarith) D +
        r1Coeff 2 (ray8 q₀ (m - 1) / 8) (by linarith [ray8_lt_six_sevenths hq₀_hi (m - 1)]) D := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Finset.sum_range_one]
        simp only [Nat.add_sub_cancel]
        rw [← heq, r1Coeff_add, hD8_coeff, ht34_coeff (ray8 q₀ 0) _ (by simpa [ray8] using hq₀_lo)]
        rw [r1Coeff_congr_w11 2 _ (by linarith) (show ray8 q₀ 0 - 3 / 4 = q₀ - 3 / 4 by rfl)]
        ring
      · rw [Finset.sum_range_succ, ih hm_pos, ← heq, r1Coeff_add, hD8_coeff,
          ht34_coeff _ _ (le_trans hq₀_lo (ray8_ge_init hq₀_hi m))]
        have hstep : ray8 q₀ m - 3 / 4 = ray8 q₀ (m - 1) / 8 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, ray8]
          ring
        have hcongr := r1Coeff_congr_w11 2 (by linarith [ray8_lt_six_sevenths hq₀_hi m])
          (by linarith [ray8_lt_six_sevenths hq₀_hi (m - 1)]) hstep D
        rw [hcongr]
        have hchar : ∀ c : ZMod 2, c + c = 0 := by decide
        have hc := hchar (r1Coeff 2 (ray8 q₀ (m - 1) / 8) (by linarith [ray8_lt_six_sevenths hq₀_hi (m - 1)]) D)
        simp only [Nat.add_sub_cancel]
        linear_combination hc
  rw [htele M hM1, hD_init, hDM, add_zero]

private noncomputable def t116R1 : R1Quot 2 :=
  monomR1 2 (1 / 16 : ℚ) (by norm_num) (isZInvP_div_w11 2 1 4 (by norm_num))

private noncomputable def t14R1 : R1Quot 2 :=
  monomR1 2 (1 / 4 : ℚ) (by norm_num) (isZInvP_div_w11 2 1 2 (by norm_num))

private noncomputable def t12R1 : R1Quot 2 :=
  monomR1 2 (1 / 2 : ℚ) (by norm_num) (isZInvP_div_w11 2 1 1 (by norm_num))

private noncomputable def t34R1 : R1Quot 2 :=
  monomR1 2 (3 / 4 : ℚ) (by norm_num) (isZInvP_div_w11 2 3 2 (by norm_num))

private noncomputable def t1316R1 : R1Quot 2 :=
  monomR1 2 (13 / 16 : ℚ) (by norm_num) (isZInvP_div_w11 2 13 4 (by norm_num))

private theorem t116R1_pow (k : ℕ) :
    t116R1 ^ k = monomR1 2 ((k : ℚ) / 16) (by positivity) (isZInvP_div_w11 2 k 4 (by norm_num)) := by
  unfold t116R1; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
  have : (k : ℚ) * (1 / 16 : ℚ) = (k : ℚ) / 16 := by ring
  rw [this]; exact truncEq_refl _

private theorem t116R1_pow4 : t116R1 ^ 4 = t14R1 := by
  rw [t116R1_pow]; unfold t14R1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _

private theorem t116R1_pow8 : t116R1 ^ 8 = t12R1 := by
  rw [t116R1_pow]; unfold t12R1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _

private theorem t116R1_pow12 : t116R1 ^ 12 = t34R1 := by
  rw [t116R1_pow]; unfold t34R1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _

private theorem t116R1_pow13 : t116R1 ^ 13 = t1316R1 := by
  rw [t116R1_pow]; unfold t1316R1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _

private theorem t12R1_eq_tInvPR1 : t12R1 = tInvPR1 2 := by
  unfold t12R1 tInvPR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _

private theorem t12R1_isInv2 : IsInvPElem 2 (R1Quot 2) t12R1 :=
  t12R1_eq_tInvPR1 ▸ tInvPR1_isInvPElem 2

private theorem t12R1_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) t12R1 :=
  hasLeadingVal_congr_w11 2 (by norm_num) (isInvPElem_R1_hasLeadingVal_w11 2 t12R1_isInv2)

private theorem t116R1_lead : HasLeadingVal 2 (1 / 16 : ℚ) (by norm_num) t116R1 :=
  ⟨by unfold t116R1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
   fun r hr => by unfold t116R1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩

private theorem isInv2_of_t12_add_gt {e : R1Quot 2} (he : R1ValGt 2 (1 / 2 : ℚ) e) :
    IsInvPElem 2 (R1Quot 2) (t12R1 + e) := by
  have hlead := hasLeadingVal_add_of_gt_w11 2 t12R1_lead he
  have he_ge : R1ValGe 2 (1 / 2 : ℚ) e := fun q hq1 hq => he q hq1 hq.le
  refine ⟨fun h0 => hlead.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num)), ?_, fun y hy => ?_⟩
  · rw [r1_char2_sq_add_w11, t12R1_isInv2.2.1, zero_add]
    exact (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by norm_num) (r1ValGe_pow_w11 2 he_ge 2))
  · rw [R1_dvd_iff_valGe]
    refine ⟨fun h0 => (hlead.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num))).elim, fun q hq1 hqlead => ?_⟩
    rw [leadingVal_unique 2 hqlead hlead]
    exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) (r1ValGe_mono 2 (by norm_num) ((r1ValGe_one_iff_eq_zero 2).mpr hy))

private theorem E35_D_ge_3_32_of_ge34 {b U : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b)
    (hbt : R1ValGe 2 (3 / 4 : ℚ) (b + t12R1)) (hU : U ^ 8 = b * (1 + U ^ 5)) :
    R1ValGe 2 (3 / 32 : ℚ) (U + t116R1) := by
  have hU_lead := E35_sol_hasLeadingVal_1_16 hb hU
  have hD_pow8 : (U + t116R1) ^ 8 = (b + t12R1) + b * U ^ 5 := by
    rw [r1_char2_pow8_add, t116R1_pow8, hU]; ring
  have hb_ge : R1ValGe 2 (1 / 2 : ℚ) b := fun q _ hq => (isInvPElem_R1_hasLeadingVal_w11 2 hb).2 q (by simpa using hq)
  have hU_ge : R1ValGe 2 (1 / 16 : ℚ) U := fun q _ hq => hU_lead.2 q hq
  have hD8_ge : R1ValGe 2 (3 / 4 : ℚ) ((U + t116R1) ^ 8) := by
    rw [hD_pow8]
    exact r1ValGe_add 2 hbt (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 hb_ge (r1ValGe_pow_w11 2 hU_ge 5)))
  have h4 : R1ValGe 2 (3 / 8 : ℚ) ((U + t116R1) ^ 4) := by
    have h : R1ValGe 2 ((2 : ℚ) * (3 / 8 : ℚ)) (((U + t116R1) ^ 4) ^ 2) := by
      rw [← pow_mul]; exact r1ValGe_mono 2 (by norm_num) hD8_ge
    exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) h
  have h2 : R1ValGe 2 (3 / 16 : ℚ) ((U + t116R1) ^ 2) := by
    have h : R1ValGe 2 ((2 : ℚ) * (3 / 16 : ℚ)) (((U + t116R1) ^ 2) ^ 2) := by
      rw [← pow_mul]; exact r1ValGe_mono 2 (by norm_num) h4
    exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) h
  exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) (r1ValGe_mono 2 (by norm_num) h2)

private theorem E35_state_TF_R1 :
    ∃ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) b ∧
      E35Pred (R1Quot 2) b ∧ ¬ E35Pred (R1Quot 2) (critStep2 b) := by
  let b₀ : R1Quot 2 := t12R1 + t1316R1
  have hb₀_inv : IsInvPElem 2 (R1Quot 2) b₀ :=
    isInv2_of_t12_add_gt (fun q hq1 hq => (r1ValGe_of_monom_w11 2 (13 / 16 : ℚ) (by norm_num) _) q hq1 (by linarith))
  have hb₀_T : E35Pred (R1Quot 2) b₀ := by
    refine ⟨t116R1, ?_⟩
    have h13_5 : t1316R1 * t116R1 ^ 5 = 0 := by
      apply (r1ValGe_one_iff_eq_zero 2).mp
      apply r1ValGe_mono 2 (by push_cast; norm_num : (1 : ℚ) ≤ 13 / 16 + (5 : ℕ) * (1 / 16))
      exact r1ValGe_mul 2 (r1ValGe_of_monom_w11 2 _ _ _) (r1ValGe_pow_w11 2 (fun q _ hq => t116R1_lead.2 q hq) 5)
    have h12_5 : t12R1 * t116R1 ^ 5 = t1316R1 := by rw [← t116R1_pow8, ← pow_add, t116R1_pow13]
    dsimp only [b₀]
    rw [t116R1_pow8, mul_add, mul_one, add_mul, h12_5, h13_5, add_zero]
    have hchar := r1_char2_add_self t1316R1; linear_combination -hchar
  let t1332 : R1Quot 2 := monomR1 2 (13 / 32 : ℚ) (by norm_num) (isZInvP_div_w11 2 13 5 (by norm_num))
  have ht14_sq : t14R1 ^ 2 = t12R1 := by rw [← t116R1_pow4, ← pow_mul, t116R1_pow8]
  have ht12_t14 : t12R1 * t14R1 = t34R1 := by rw [← t116R1_pow8, ← t116R1_pow4, ← pow_add, t116R1_pow12]
  have hTb₀_eq : critStep2 b₀ = t12R1 + t34R1 + t1316R1 + t12R1 * t1332 := by
    have hs_sq : (t14R1 + t1332) ^ 2 = b₀ := by
      rw [r1_char2_sq_add_w11, ht14_sq]
      congr 1; dsimp only [t1332]; unfold t1316R1; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
      norm_num; exact truncEq_refl _
    rw [critStep2_eq_of_sq hb₀_inv hs_sq]
    have h1316_14 : t1316R1 * t14R1 = 0 :=
      (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by norm_num)
        (r1ValGe_mul 2 (r1ValGe_of_monom_w11 2 _ _ _) (r1ValGe_of_monom_w11 2 _ _ _)))
    have h1316_1332 : t1316R1 * t1332 = 0 :=
      (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by norm_num)
        (r1ValGe_mul 2 (r1ValGe_of_monom_w11 2 _ _ _) (r1ValGe_of_monom_w11 2 _ _ _)))
    dsimp only [b₀]; rw [mul_add, mul_one, add_mul, mul_add, mul_add, ht12_t14, h1316_14, h1316_1332]; ring
  have hTb₀_F : ¬ E35Pred (R1Quot 2) (critStep2 b₀) := by
    rintro ⟨U, hU⟩
    have hTb₀_inv := critStep2_isInv2 hb₀_inv
    set D := U + t116R1
    have hU_eq : U = t116R1 + D := by dsimp only [D]; linear_combination -t116R1 * r1_char2_two_eq_zero
    have hbt34 : R1ValGe 2 (3 / 4 : ℚ) (critStep2 b₀ + t12R1) := by
      rw [hTb₀_eq]
      have hrew : t12R1 + t34R1 + t1316R1 + t12R1 * t1332 + t12R1 = t34R1 + t1316R1 + t12R1 * t1332 := by
        linear_combination t12R1 * r1_char2_two_eq_zero
      rw [hrew]
      exact r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_of_monom_w11 2 _ _ _)
        (r1ValGe_mono 2 (by norm_num) (r1ValGe_of_monom_w11 2 _ _ _)))
        (r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 (fun q _ hq => t12R1_lead.2 q hq) (r1ValGe_of_monom_w11 2 _ _ _)))
    have hD_ge : R1ValGe 2 (3 / 32 : ℚ) D := E35_D_ge_3_32_of_ge34 hTb₀_inv hbt34 hU
    set err : R1Quot 2 := t12R1 * t1332 +
      (t34R1 + t1316R1 + t12R1 * t1332) * (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5) +
      t12R1 * (t116R1 * D ^ 4 + D ^ 5)
    have htele_eq : D ^ 8 + t34R1 * D = t34R1 + err := by
      have h12_5 : t12R1 * t116R1 ^ 5 = t1316R1 := by rw [← t116R1_pow8, ← pow_add, t116R1_pow13]
      have h12_4 : t12R1 * t116R1 ^ 4 = t34R1 := by rw [← t116R1_pow8, ← pow_add, t116R1_pow12]
      rw [hU_eq, r1_char2_pow8_add, t116R1_pow8, r1_char2_pow5_add, hTb₀_eq] at hU
      have h1 : t12R1 + D ^ 8 = (t12R1 + (t34R1 + t1316R1 + t12R1 * t1332)) *
          (1 + (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5)) := by rw [hU]; ring
      have h2 : t12R1 + D ^ 8 = t12R1 + t34R1 + t1316R1 + t12R1 * t1332 +
          t12R1 * t116R1 ^ 5 + t12R1 * t116R1 ^ 4 * D + t12R1 * (t116R1 * D ^ 4 + D ^ 5) +
          (t34R1 + t1316R1 + t12R1 * t1332) *
            (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5) := by rw [h1]; ring
      rw [h12_5, h12_4] at h2
      dsimp only [err]; linear_combination h2 + (t34R1 * D + t1316R1) * r1_char2_two_eq_zero
    have herr_ge : R1ValGe 2 (7 / 8 : ℚ) err := by
      have ht12_ge : R1ValGe 2 (1 / 2 : ℚ) t12R1 := fun q _ hq => t12R1_lead.2 q hq
      have ht116_ge : R1ValGe 2 (1 / 16 : ℚ) t116R1 := fun q _ hq => t116R1_lead.2 q hq
      have he1 : R1ValGe 2 (7 / 8 : ℚ) (t12R1 * t1332) :=
        r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 ht12_ge (r1ValGe_of_monom_w11 2 _ _ _))
      have he2a : R1ValGe 2 (3 / 4 : ℚ) (t34R1 + t1316R1 + t12R1 * t1332) :=
        r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_of_monom_w11 2 _ _ _)
          (r1ValGe_mono 2 (by norm_num) (r1ValGe_of_monom_w11 2 _ _ _)))
          (r1ValGe_mono 2 (by norm_num) he1)
      have he2b : R1ValGe 2 (5 / 16 : ℚ) (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5) :=
        r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 ht116_ge 5))
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 (r1ValGe_pow_w11 2 ht116_ge 4) hD_ge)))
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 ht116_ge (r1ValGe_pow_w11 2 hD_ge 4))))
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hD_ge 5))
      have he2 : R1ValGe 2 (7 / 8 : ℚ) ((t34R1 + t1316R1 + t12R1 * t1332) *
          (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5)) :=
        r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 he2a he2b)
      have he3b : R1ValGe 2 (3 / 8 : ℚ) (t116R1 * D ^ 4 + D ^ 5) :=
        r1ValGe_add 2
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 ht116_ge (r1ValGe_pow_w11 2 hD_ge 4)))
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hD_ge 5))
      have he3 : R1ValGe 2 (7 / 8 : ℚ) (t12R1 * (t116R1 * D ^ 4 + D ^ 5)) :=
        r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 ht12_ge he3b)
      exact r1ValGe_add 2 (r1ValGe_add 2 he1 he2) he3
    have hD0 : r1Coeff 2 ((3 / 4 : ℚ) - 3 / 4) (by norm_num) D = 0 := hD_ge _ (by norm_num) (by norm_num)
    obtain ⟨M, hM1, hsum0⟩ := telescoping_ray_deg8_t34 (q₀ := 3 / 4) (by norm_num) (by norm_num) htele_eq hD0
    rw [Finset.sum_eq_single 0] at hsum0
    · rw [r1Coeff_add] at hsum0
      have hc_t34 : r1Coeff 2 (ray8 (3 / 4) 0) (by norm_num [ray8]) t34R1 = 1 := by
        rw [r1Coeff_congr_w11 2 _ (by norm_num) (show ray8 (3 / 4) 0 = 3 / 4 by rfl)]
        unfold t34R1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
      have hc_err : r1Coeff 2 (ray8 (3 / 4) 0) (by norm_num [ray8]) err = 0 :=
        herr_ge _ (by norm_num [ray8]) (by norm_num [ray8])
      rw [hc_t34, hc_err, add_zero] at hsum0; exact one_ne_zero hsum0
    · intro k _ hk0
      rw [r1Coeff_add]
      have hgt : (3 / 4 : ℚ) < ray8 (3 / 4) k := ray8_strictMono (by norm_num) (Nat.pos_of_ne_zero hk0)
      have hlt : ray8 (3 / 4) k < 7 / 8 := lt_trans (ray8_lt_six_sevenths (by norm_num) k) (by norm_num)
      have hc1 : r1Coeff 2 (ray8 (3 / 4) k) (by linarith) t34R1 = 0 := by
        unfold t34R1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hgt.ne']
      have hc2 : r1Coeff 2 (ray8 (3 / 4) k) (by linarith) err = 0 := herr_ge _ (by linarith) hlt
      rw [hc1, hc2, add_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hM1) hnot
  exact ⟨b₀, hb₀_inv, hb₀_T, hTb₀_F⟩

private theorem E35_state_TT_R1 :
    ∃ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) b ∧
      E35Pred (R1Quot 2) b ∧ E35Pred (R1Quot 2) (critStep2 b) := by
  let e128 : R1Quot 2 := monomR1 2 (3 / 128 : ℚ) (by norm_num) (isZInvP_div_w11 2 3 7 (by norm_num))
  let e32 : R1Quot 2 := monomR1 2 (3 / 32 : ℚ) (by norm_num) (isZInvP_div_w11 2 3 5 (by norm_num))
  let U₁ : R1Quot 2 := t116R1 * (1 + e128)
  let b₁ : R1Quot 2 := U₁ ^ 8 * (1 + U₁ ^ 5)
  have hU₁_lead : HasLeadingVal 2 (1 / 16 : ℚ) (by norm_num) U₁ := by
    have hrew : U₁ = t116R1 + t116R1 * e128 := by dsimp only [U₁]; ring
    rw [hrew]
    apply hasLeadingVal_add_of_gt_w11 2 t116R1_lead
    intro q hq1 hqle
    exact (r1ValGe_mul 2 (fun r _ hr => t116R1_lead.2 r hr) (r1ValGe_of_monom_w11 2 _ _ _)) q hq1 (by linarith)
  have hU₁_ge : R1ValGe 2 (1 / 16 : ℚ) U₁ := fun q _ hq => hU₁_lead.2 q hq
  have hb₁_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) b₁ := by
    have hU₁8_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) (U₁ ^ 8) :=
      hasLeadingVal_congr_w11 2 (by norm_num)
        (hasLeadingVal_pow_prime_pow_w11 2 3 (hpnq1 := by norm_num) hU₁_lead)
    have hrew : b₁ = U₁ ^ 8 + U₁ ^ 13 := by dsimp only [b₁]; ring
    rw [hrew]
    apply hasLeadingVal_add_of_gt_w11 2 hU₁8_lead
    intro q hq1 hqle
    exact (r1ValGe_pow_w11 2 hU₁_ge 13) q hq1 (by push_cast; linarith)
  have hb₁_inv : IsInvPElem 2 (R1Quot 2) b₁ := by
    have hb₁_ge : R1ValGe 2 (1 / 2 : ℚ) b₁ := fun q _ hq => hb₁_lead.2 q hq
    refine ⟨fun h0 => hb₁_lead.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num)),
      (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by norm_num) (r1ValGe_pow_w11 2 hb₁_ge 2)), fun y hy => ?_⟩
    rw [R1_dvd_iff_valGe]
    refine ⟨fun h0 => (hb₁_lead.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num))).elim, fun q hq1 hqlead => ?_⟩
    rw [leadingVal_unique 2 hqlead hb₁_lead]
    exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) (r1ValGe_mono 2 (by norm_num) ((r1ValGe_one_iff_eq_zero 2).mpr hy))
  have hb₁_eq : U₁ ^ 8 = b₁ * (1 + U₁ ^ 5) := by
    have hU₁18 : U₁ ^ 18 = 0 :=
      (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hU₁_ge 18))
    have hchar := r1_char2_add_self (U₁ ^ 13)
    dsimp only [b₁]
    calc U₁ ^ 8 = U₁ ^ 8 + (U₁ ^ 13 + U₁ ^ 13) + U₁ ^ 18 := by rw [hchar, hU₁18]; ring
      _ = U₁ ^ 8 * (1 + U₁ ^ 5) * (1 + U₁ ^ 5) := by ring
  have hTb₁_T : E35Pred (R1Quot 2) (critStep2 b₁) := by
    have hTb₁_inv := critStep2_isInv2 hb₁_inv
    obtain ⟨s₁, hs₁⟩ := r1_frob_surj_w11 2 b₁
    have hT1_eq : critStep2 b₁ = b₁ * (1 + s₁) := critStep2_eq_of_sq hb₁_inv hs₁
    have hs₁_diff_ge : R1ValGe 2 (13 / 32 : ℚ) (s₁ + U₁ ^ 4) := by
      have hsq : (s₁ + U₁ ^ 4) ^ 2 = U₁ ^ 13 := by
        rw [r1_char2_sq_add_w11, hs₁]; dsimp only [b₁]
        have h := r1_char2_add_self (U₁ ^ 8); linear_combination h
      have hge : R1ValGe 2 ((2 : ℚ) * (13 / 32 : ℚ)) ((s₁ + U₁ ^ 4) ^ 2) := by
        rw [hsq]; exact r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hU₁_ge 13)
      exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) hge
    have hrem1_ge : R1ValGe 2 (7 / 8 : ℚ) (b₁ * (s₁ + U₁ ^ 4)) :=
      r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 (fun q _ hq => hb₁_lead.2 q hq) hs₁_diff_ge)
    have hb₁U4 : b₁ * U₁ ^ 4 = U₁ ^ 12 := by
      have h17 : U₁ ^ 17 = 0 :=
        (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hU₁_ge 17))
      dsimp only [b₁]; calc U₁ ^ 8 * (1 + U₁ ^ 5) * U₁ ^ 4 = U₁ ^ 12 + U₁ ^ 17 := by ring
        _ = U₁ ^ 12 := by rw [h17, add_zero]
    have hT1_decomp : critStep2 b₁ = b₁ + U₁ ^ 12 + b₁ * (s₁ + U₁ ^ 4) := by
      rw [hT1_eq, ← hb₁U4]
      have h := r1_char2_add_self (b₁ * U₁ ^ 4); linear_combination -h
    let V₀ : R1Quot 2 := U₁ + e32
    have hV₀_lead : HasLeadingVal 2 (1 / 16 : ℚ) (by norm_num) V₀ :=
      hasLeadingVal_add_of_gt_w11 2 hU₁_lead (fun q hq1 hq => (r1ValGe_of_monom_w11 2 _ _ _) q hq1 (by linarith))
    apply R1_E35_solve_of_approx hTb₁_inv hV₀_lead
    have he128_4 : e128 ^ 4 = e32 := by
      dsimp only [e128, e32]; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    have he32_8 : e32 ^ 8 = t34R1 := by
      dsimp only [e32]; unfold t34R1; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    have hU₁4_eq : U₁ ^ 4 = t14R1 * (1 + e32) := by
      dsimp only [U₁]; rw [mul_pow, t116R1_pow4, r1_char2_pow4_add, one_pow, he128_4]
    have hU₁12_eq : U₁ ^ 12 = t34R1 + t34R1 * e32 + t34R1 * e32 ^ 2 + t34R1 * e32 ^ 3 := by
      have h14_3 : t14R1 ^ 3 = t34R1 := by rw [← t116R1_pow4, ← pow_mul, t116R1_pow12]
      have h1e_3 : (1 + e32) ^ 3 = 1 + e32 + e32 ^ 2 + e32 ^ 3 := by
        have h := r1_char2_add_self (e32 + e32 ^ 2); linear_combination h
      calc U₁ ^ 12 = (U₁ ^ 4) ^ 3 := by ring
        _ = t14R1 ^ 3 * (1 + e32) ^ 3 := by rw [hU₁4_eq, mul_pow]
        _ = t34R1 * (1 + e32 + e32 ^ 2 + e32 ^ 3) := by rw [h14_3, h1e_3]
        _ = t34R1 + t34R1 * e32 + t34R1 * e32 ^ 2 + t34R1 * e32 ^ 3 := by ring
    have hmain_ge : R1ValGe 2 (7 / 8 : ℚ) (e32 ^ 8 + U₁ ^ 12 + U₁ ^ 12 * e32) := by
      rw [he32_8, hU₁12_eq]
      have hrew : t34R1 + (t34R1 + t34R1 * e32 + t34R1 * e32 ^ 2 + t34R1 * e32 ^ 3) +
          (t34R1 + t34R1 * e32 + t34R1 * e32 ^ 2 + t34R1 * e32 ^ 3) * e32 = t34R1 * e32 ^ 4 := by
        have h1 := r1_char2_add_self t34R1
        have h2 := r1_char2_add_self (t34R1 * e32)
        have h3 := r1_char2_add_self (t34R1 * e32 ^ 2)
        have h4 := r1_char2_add_self (t34R1 * e32 ^ 3)
        linear_combination h1 + h2 + h3 + h4
      rw [hrew]
      exact r1ValGe_mono 2 (by push_cast; norm_num)
        (r1ValGe_mul 2 (r1ValGe_of_monom_w11 2 _ _ _) (r1ValGe_pow_w11 2 (r1ValGe_of_monom_w11 2 _ _ _) 4))
    have hV₀_res : V₀ ^ 8 + critStep2 b₁ * (1 + V₀ ^ 5) =
        (e32 ^ 8 + U₁ ^ 12 + U₁ ^ 12 * e32) +
        (b₁ * U₁ * e32 ^ 4 + b₁ * e32 ^ 5 +
         U₁ ^ 12 * (U₁ ^ 5 + U₁ ^ 4 * e32 + U₁ * e32 ^ 4 + e32 ^ 5) +
         b₁ * (s₁ + U₁ ^ 4) * (1 + V₀ ^ 5)) := by
      have h1 : V₀ ^ 8 + critStep2 b₁ * (1 + V₀ ^ 5) =
          (U₁ ^ 8 + e32 ^ 8) + (b₁ + U₁ ^ 12) * (1 + (U₁ ^ 5 + U₁ ^ 4 * e32 + U₁ * e32 ^ 4 + e32 ^ 5)) +
          b₁ * (s₁ + U₁ ^ 4) * (1 + V₀ ^ 5) := by
        dsimp only [V₀]; rw [r1_char2_pow8_add, hT1_decomp]
        have hV5 : (U₁ + e32) ^ 5 = U₁ ^ 5 + U₁ ^ 4 * e32 + U₁ * e32 ^ 4 + e32 ^ 5 := r1_char2_pow5_add U₁ e32
        rw [add_mul, add_mul, hV5]; ring
      rw [h1, hb₁_eq, ← hb₁U4]
      have hchar := r1_char2_add_self (b₁ * (1 + U₁ ^ 5))
      linear_combination hchar
    rw [hV₀_res]
    have hb₁_ge : R1ValGe 2 (1 / 2 : ℚ) b₁ := fun q _ hq => hb₁_lead.2 q hq
    have he32_ge : R1ValGe 2 (3 / 32 : ℚ) e32 := r1ValGe_of_monom_w11 2 _ _ _
    have hU₁12_ge : R1ValGe 2 (3 / 4 : ℚ) (U₁ ^ 12) :=
      r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hU₁_ge 12)
    have hVsum_ge : R1ValGe 2 (5 / 16 : ℚ) (U₁ ^ 5 + U₁ ^ 4 * e32 + U₁ * e32 ^ 4 + e32 ^ 5) :=
      r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2
        (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hU₁_ge 5))
        (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 (r1ValGe_pow_w11 2 hU₁_ge 4) he32_ge)))
        (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 hU₁_ge (r1ValGe_pow_w11 2 he32_ge 4))))
        (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 he32_ge 5))
    exact r1ValGe_add 2 hmain_ge (r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2
      (r1ValGe_mono 2 (by push_cast; norm_num)
        (r1ValGe_mul 2 (r1ValGe_mul 2 hb₁_ge hU₁_ge) (r1ValGe_pow_w11 2 he32_ge 4)))
      (r1ValGe_mono 2 (by push_cast; norm_num)
        (r1ValGe_mul 2 hb₁_ge (r1ValGe_pow_w11 2 he32_ge 5))))
      (r1ValGe_mono 2 (by norm_num : (7 / 8 : ℚ) ≤ 3 / 4 + 5 / 16) (r1ValGe_mul 2 hU₁12_ge hVsum_ge)))
      (r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 hrem1_ge (r1ValGe_zero_all 2 _))))
  exact ⟨b₁, hb₁_inv, ⟨U₁, hb₁_eq⟩, hTb₁_T⟩

private theorem E35_state_FF_R1 :
    ¬ E35Pred (R1Quot 2) t12R1 ∧ ¬ E35Pred (R1Quot 2) (critStep2 t12R1) := by
  have hF_t12_or_Tt12 : ∀ (c : ZMod 2), ¬ E35Pred (R1Quot 2) (t12R1 + mkScalar 2 c * t34R1) := by
    intro c ⟨U, hU⟩
    let b := t12R1 + mkScalar 2 c * t34R1
    have hb_inv : IsInvPElem 2 (R1Quot 2) b :=
      isInv2_of_t12_add_gt (fun q hq1 hq =>
        (r1ValGe_mul 2 (r1ValGe_zero_all 2 _) (r1ValGe_of_monom_w11 2 _ _ _)) q hq1 (by linarith))
    have hbt34 : R1ValGe 2 (3 / 4 : ℚ) (b + t12R1) := by
      dsimp only [b]
      have hrew : t12R1 + mkScalar 2 c * t34R1 + t12R1 = mkScalar 2 c * t34R1 := by
        have h := r1_char2_add_self t12R1; linear_combination h
      rw [hrew]
      exact r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 (r1ValGe_zero_all 2 _) (r1ValGe_of_monom_w11 2 _ _ _))
    set D := U + t116R1
    have hU_eq : U = t116R1 + D := by dsimp only [D]; linear_combination -t116R1 * r1_char2_two_eq_zero
    have hD_ge : R1ValGe 2 (3 / 32 : ℚ) D := E35_D_ge_3_32_of_ge34 hb_inv hbt34 hU
    set err : R1Quot 2 :=
      mkScalar 2 c * t34R1 * (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5) +
      t12R1 * (t116R1 * D ^ 4 + D ^ 5)
    have htele_eq : D ^ 8 + t34R1 * D = mkScalar 2 c * t34R1 + t1316R1 + err := by
      have h12_5 : t12R1 * t116R1 ^ 5 = t1316R1 := by rw [← t116R1_pow8, ← pow_add, t116R1_pow13]
      have h12_4 : t12R1 * t116R1 ^ 4 = t34R1 := by rw [← t116R1_pow8, ← pow_add, t116R1_pow12]
      rw [hU_eq, r1_char2_pow8_add, t116R1_pow8, r1_char2_pow5_add] at hU
      have h1 : t12R1 + D ^ 8 = t12R1 + mkScalar 2 c * t34R1 + t12R1 * t116R1 ^ 5 + t12R1 * t116R1 ^ 4 * D +
          t12R1 * (t116R1 * D ^ 4 + D ^ 5) +
          mkScalar 2 c * t34R1 * (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5) := by
        rw [hU]; ring
      rw [h12_5, h12_4] at h1
      dsimp only [err]; linear_combination h1 + (t34R1 * D) * r1_char2_two_eq_zero
    have herr_ge : R1ValGe 2 (7 / 8 : ℚ) err := by
      have ht12_ge : R1ValGe 2 (1 / 2 : ℚ) t12R1 := fun q _ hq => t12R1_lead.2 q hq
      have ht116_ge : R1ValGe 2 (1 / 16 : ℚ) t116R1 := fun q _ hq => t116R1_lead.2 q hq
      have he1a : R1ValGe 2 (3 / 4 : ℚ) (mkScalar 2 c * t34R1) :=
        r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 (r1ValGe_zero_all 2 _) (r1ValGe_of_monom_w11 2 _ _ _))
      have he1b : R1ValGe 2 (5 / 16 : ℚ) (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5) :=
        r1ValGe_add 2 (r1ValGe_add 2 (r1ValGe_add 2
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 ht116_ge 5))
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 (r1ValGe_pow_w11 2 ht116_ge 4) hD_ge)))
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 ht116_ge (r1ValGe_pow_w11 2 hD_ge 4))))
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hD_ge 5))
      have he1 : R1ValGe 2 (7 / 8 : ℚ) (mkScalar 2 c * t34R1 *
          (t116R1 ^ 5 + t116R1 ^ 4 * D + t116R1 * D ^ 4 + D ^ 5)) :=
        r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 he1a he1b)
      have he2b : R1ValGe 2 (3 / 8 : ℚ) (t116R1 * D ^ 4 + D ^ 5) :=
        r1ValGe_add 2
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_mul 2 ht116_ge (r1ValGe_pow_w11 2 hD_ge 4)))
          (r1ValGe_mono 2 (by push_cast; norm_num) (r1ValGe_pow_w11 2 hD_ge 5))
      have he2 : R1ValGe 2 (7 / 8 : ℚ) (t12R1 * (t116R1 * D ^ 4 + D ^ 5)) :=
        r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 ht12_ge he2b)
      exact r1ValGe_add 2 he1 he2
    have hD_init : r1Coeff 2 ((13 / 16 : ℚ) - 3 / 4) (by norm_num) D = 0 := hD_ge _ (by norm_num) (by norm_num)
    obtain ⟨M, hM1, hsum0⟩ := telescoping_ray_deg8_t34 (q₀ := 13 / 16) (by norm_num) (by norm_num) htele_eq hD_init
    rw [Finset.sum_eq_single 0] at hsum0
    · rw [r1Coeff_add, r1Coeff_add, r1Coeff_mkScalar_mul_w11] at hsum0
      have hc1 : r1Coeff 2 (ray8 (13 / 16) 0) (by norm_num [ray8]) t34R1 = 0 := by
        rw [r1Coeff_congr_w11 2 _ (by norm_num) (show ray8 (13 / 16) 0 = 13 / 16 by rfl)]
        unfold t34R1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by norm_num)]
      have hc2 : r1Coeff 2 (ray8 (13 / 16) 0) (by norm_num [ray8]) t1316R1 = 1 := by
        rw [r1Coeff_congr_w11 2 _ (by norm_num) (show ray8 (13 / 16) 0 = 13 / 16 by rfl)]
        unfold t1316R1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
      have hc3 : r1Coeff 2 (ray8 (13 / 16) 0) (by norm_num [ray8]) err = 0 :=
        herr_ge _ (by norm_num [ray8]) (by norm_num [ray8])
      rw [hc1, hc2, hc3, mul_zero, zero_add, add_zero] at hsum0; exact one_ne_zero hsum0
    · intro k _ hk0
      rw [r1Coeff_add, r1Coeff_add, r1Coeff_mkScalar_mul_w11]
      have hgt13 : (13 / 16 : ℚ) < ray8 (13 / 16) k := ray8_strictMono (by norm_num) (Nat.pos_of_ne_zero hk0)
      have hlt : ray8 (13 / 16) k < 7 / 8 := lt_trans (ray8_lt_six_sevenths (by norm_num) k) (by norm_num)
      have hc1 : r1Coeff 2 (ray8 (13 / 16) k) (by linarith) t34R1 = 0 := by
        unfold t34R1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
      have hc2 : r1Coeff 2 (ray8 (13 / 16) k) (by linarith) t1316R1 = 0 := by
        unfold t1316R1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hgt13.ne']
      have hc3 : r1Coeff 2 (ray8 (13 / 16) k) (by linarith) err = 0 := herr_ge _ (by linarith) hlt
      rw [hc1, hc2, hc3, mul_zero, zero_add, add_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hM1) hnot
  refine ⟨?_, ?_⟩
  · have h := hF_t12_or_Tt12 0; simpa [mkScalar_zero] using h
  · have ht14_sq : t14R1 ^ 2 = t12R1 := by rw [← t116R1_pow4, ← pow_mul, t116R1_pow8]
    have ht12_t14 : t12R1 * t14R1 = t34R1 := by rw [← t116R1_pow8, ← t116R1_pow4, ← pow_add, t116R1_pow12]
    have hEq : critStep2 t12R1 = t12R1 + mkScalar 2 1 * t34R1 := by
      rw [critStep2_eq_of_sq t12R1_isInv2 ht14_sq, mkScalar_one, one_mul, mul_add, mul_one, ht12_t14]
    rw [hEq]; exact hF_t12_or_Tt12 1

/-- **HEADLINE THEOREM 3E (Complete 4-State `(E_{3,5}(b), E_{3,5}(critStep2 b))` Realization in `R1Quot 2` and `RCrit 2`):**
Unlike `EnRel n` (which is universally invariant under `critStep2`), `E_{3,5}` realizes **ALL FOUR**
Boolean truth-table combinations `(E_{3,5}(b), E_{3,5}(critStep2 b)) ∈ {(T, F), (F, T), (T, T), (F, F)}`
on `IsInvPElem 2` in `R1Quot 2` — and by `E35_RCrit_iff_R1`, the exact same 4 witnesses lift
verbatim to `RCrit 2`! -/
theorem E35_critStep2_all_four_states :
    (∃ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) b ∧
      E35Pred (R1Quot 2) b ∧ ¬ E35Pred (R1Quot 2) (critStep2 b) ∧
      E35Pred (RCrit 2) (toRCrit 2 0 b) ∧ ¬ E35Pred (RCrit 2) (toRCrit 2 0 (critStep2 b))) ∧
    (∃ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) b ∧
      ¬ E35Pred (R1Quot 2) b ∧ E35Pred (R1Quot 2) (critStep2 b) ∧
      ¬ E35Pred (RCrit 2) (toRCrit 2 0 b) ∧ E35Pred (RCrit 2) (toRCrit 2 0 (critStep2 b))) ∧
    (∃ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) b ∧
      E35Pred (R1Quot 2) b ∧ E35Pred (R1Quot 2) (critStep2 b) ∧
      E35Pred (RCrit 2) (toRCrit 2 0 b) ∧ E35Pred (RCrit 2) (toRCrit 2 0 (critStep2 b))) ∧
    (∃ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) b ∧
      ¬ E35Pred (R1Quot 2) b ∧ ¬ E35Pred (R1Quot 2) (critStep2 b) ∧
      ¬ E35Pred (RCrit 2) (toRCrit 2 0 b) ∧ ¬ E35Pred (RCrit 2) (toRCrit 2 0 (critStep2 b))) := by
  obtain ⟨b₀, hb₀_inv, hb₀_T, hTb₀_F⟩ := E35_state_TF_R1
  have hT2b₀_T : E35Pred (R1Quot 2) (critStep2 (critStep2 b₀)) :=
    (E35_critStep2_sq_iff hb₀_inv).mpr hb₀_T
  obtain ⟨b₁, hb₁_inv, hb₁_T, hTb₁_T⟩ := E35_state_TT_R1
  obtain ⟨ht12_F, hTt12_F⟩ := E35_state_FF_R1
  refine ⟨⟨b₀, hb₀_inv, hb₀_T, hTb₀_F,
      (E35_RCrit_iff_R1 hb₀_inv).mpr hb₀_T, mt (E35_RCrit_iff_R1 (critStep2_isInv2 hb₀_inv)).mp hTb₀_F⟩,
    ⟨critStep2 b₀, critStep2_isInv2 hb₀_inv, hTb₀_F, hT2b₀_T,
      mt (E35_RCrit_iff_R1 (critStep2_isInv2 hb₀_inv)).mp hTb₀_F,
      (E35_RCrit_iff_R1 (critStep2_isInv2 (critStep2_isInv2 hb₀_inv))).mpr hT2b₀_T⟩,
    ⟨b₁, hb₁_inv, hb₁_T, hTb₁_T,
      (E35_RCrit_iff_R1 hb₁_inv).mpr hb₁_T,
      (E35_RCrit_iff_R1 (critStep2_isInv2 hb₁_inv)).mpr hTb₁_T⟩,
    ⟨t12R1, t12R1_isInv2, ht12_F, hTt12_F,
      mt (E35_RCrit_iff_R1 t12R1_isInv2).mp ht12_F,
      mt (E35_RCrit_iff_R1 (critStep2_isInv2 t12R1_isInv2)).mp hTt12_F⟩⟩

/-! ### Part 3B: Arbitrary-`b` `W_2` (`C_4`) Carry Solution-Independence & Both Split/Nonsplit Witnesses (`p = 2`) -/

/-- **THEOREM 3F (Pure-Ring `W_2` Carry Kernel Inclusion `b^2 ∈ H_{b^2}`):**
In ANY characteristic-2 commutative ring `R`, if `z₀ ^ 2 + b * z₀ = 1`, then
`(z₀ * b) ^ 2 + b ^ 2 * (z₀ * b) = b ^ 2` identically! -/
theorem W2_layer1_split_b_sq_in_H_pureRing {R : Type*} [CommRing R] {b z₀ : R}
    (hz₀ : z₀ ^ 2 + b * z₀ = 1) :
    (z₀ * b) ^ 2 + b ^ 2 * (z₀ * b) = b ^ 2 := by
  calc (z₀ * b) ^ 2 + b ^ 2 * (z₀ * b) = (z₀ ^ 2 + b * z₀) * b ^ 2 := by ring
    _ = 1 * b ^ 2 := by rw [hz₀]
    _ = b ^ 2 := one_mul _

/-- Helper: for any `b : R1Quot 2` with `IsInvPElem 2 (R1Quot 2) (b ^ 2)`, any `d : R1Quot 2`
solving `d ^ 2 + b * d = 0` satisfies `b * d = 0 ∨ b * d = b ^ 2`! -/
private theorem r1_W2_layer1_ker_dichotomy {b d : R1Quot 2}
    (hb2 : IsInvPElem 2 (R1Quot 2) (b ^ 2)) (hd : d ^ 2 + b * d = 0) :
    b * d = 0 ∨ b * d = b ^ 2 := by
  have hb2_lead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) (b ^ 2) := by
    simpa using isInvPElem_R1_hasLeadingVal_w11 2 hb2
  have hb_ne : b ≠ 0 := fun h0 => hb2.1 (by rw [h0]; ring)
  obtain ⟨qb, hqb1, hqb0, _, hqb_lead⟩ := exists_leadingVal_of_ne_zero 2 hb_ne
  have h2qb_lt1 : (2 : ℚ) ^ 1 * qb < 1 := by
    by_contra hge; push Not at hge
    have hb2_0 : b ^ 2 = 0 :=
      (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 (by push_cast; linarith) (r1ValGe_pow_w11 2 (fun r _ hr => hqb_lead.2 r hr) 2))
    exact hb2.1 hb2_0
  have hb2_lead' : HasLeadingVal 2 ((2 : ℚ) ^ 1 * qb) h2qb_lt1 (b ^ 2) :=
    hasLeadingVal_pow_prime_pow_w11 2 1 (hpnq1 := h2qb_lt1) hqb_lead
  have hqb_eq : qb = 1 / 4 := by have := leadingVal_unique 2 hb2_lead' hb2_lead; linarith
  subst hqb_eq
  -- First helper: any `x` with `x^2 + b * x = 0` and `R1ValGt 2 (1/4) x` has `R1ValGe 2 (3/4) x`, hence `b * x = 0`!
  have hgt_quarter_kill : ∀ x : R1Quot 2, x ^ 2 + b * x = 0 → R1ValGt 2 (1 / 4 : ℚ) x → b * x = 0 := by
    intro x hx hgt
    have hx_ge34 : R1ValGe 2 (3 / 4 : ℚ) x := by
      by_contra hnot
      have hx_ne : x ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 _)
      obtain ⟨qx, hqx1, _, _, hqx_lead⟩ := exists_leadingVal_of_ne_zero 2 hx_ne
      have hqx_lt : qx < 3 / 4 := by
        by_contra hge; push Not at hge
        exact hnot fun r _ hr => hqx_lead.2 r (by linarith)
      have hqx_gt : 1 / 4 < qx := by
        by_contra hle; exact hqx_lead.1 (hgt qx hqx1 (not_lt.mp hle))
      have hsum_lt1 : (1 / 4 : ℚ) + qx < 1 := by linarith
      have hbx_lead := hasLeadingVal_mul_w11 2 (hab1 := hsum_lt1) hqb_lead hqx_lead
      have hx2_c0 : r1Coeff 2 ((1 / 4 : ℚ) + qx) hsum_lt1 (x ^ 2) = 0 :=
        (r1ValGe_pow_w11 2 (fun r _ hr => hqx_lead.2 r hr) 2) _ hsum_lt1 (by push_cast; linarith)
      have h0 := congrArg (r1Coeff 2 ((1 / 4 : ℚ) + qx) hsum_lt1) hx
      rw [r1Coeff_add, hx2_c0, zero_add, r1Coeff_zero] at h0
      exact hbx_lead.1 h0
    exact (r1ValGe_one_iff_eq_zero 2).mp
      (r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 (fun r _ hr => hqb_lead.2 r hr) hx_ge34))
  -- Now prove `R1ValGe 2 (1/4) d`:
  have hd_ge14 : R1ValGe 2 (1 / 4 : ℚ) d := by
    by_contra hnot
    have hd_ne : d ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 _)
    obtain ⟨qd, hqd1, _, _, hqd_lead⟩ := exists_leadingVal_of_ne_zero 2 hd_ne
    have hqd_lt : qd < 1 / 4 := by
      by_contra hge; push Not at hge
      exact hnot fun r _ hr => hqd_lead.2 r (by linarith)
    have h2qd_lt1 : (2 : ℚ) ^ 1 * qd < 1 := by linarith
    have hd2_lead : HasLeadingVal 2 ((2 : ℚ) ^ 1 * qd) h2qd_lt1 (d ^ 2) :=
      hasLeadingVal_pow_prime_pow_w11 2 1 (hpnq1 := h2qd_lt1) hqd_lead
    have hbd_c0 : r1Coeff 2 ((2 : ℚ) ^ 1 * qd) h2qd_lt1 (b * d) = 0 :=
      (r1ValGe_mul 2 (fun r _ hr => hqb_lead.2 r hr) (fun r _ hr => hqd_lead.2 r hr)) _ h2qd_lt1 (by linarith)
    have h0 := congrArg (r1Coeff 2 ((2 : ℚ) ^ 1 * qd) h2qd_lt1) hd
    rw [r1Coeff_add, hbd_c0, add_zero, r1Coeff_zero] at h0
    exact hd2_lead.1 h0
  -- Case split on `r1Coeff 2 (1/4) _ d ∈ ZMod 2 = {0, 1}`!
  have hz2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz2_cases (r1Coeff 2 (1 / 4 : ℚ) (by norm_num) d) with hc0 | hc1
  · left
    apply hgt_quarter_kill d hd
    intro q hq1 hqle
    rcases lt_or_eq_of_le hqle with hlt | rfl
    · exact hd_ge14 q hq1 hlt
    · exact hc0
  · right
    have hb_c1 : r1Coeff 2 (1 / 4 : ℚ) (by norm_num) b = 1 := by
      have hz := hz2_cases (r1Coeff 2 (1 / 4 : ℚ) (by norm_num) b)
      rcases hz with h0 | h1
      · exact absurd h0 hqb_lead.1
      · exact h1
    have hdb_eq : (d + b) ^ 2 + b * (d + b) = 0 := by
      rw [r1_char2_sq_add_w11, mul_add]
      have hchar := r1_char2_add_self (b ^ 2)
      linear_combination hd + hchar
    have hdb_gt : R1ValGt 2 (1 / 4 : ℚ) (d + b) := by
      intro q hq1 hqle
      rcases lt_or_eq_of_le hqle with hlt | rfl
      · rw [r1Coeff_add, hd_ge14 q hq1 hlt, hqb_lead.2 q hlt, add_zero]
      · rw [r1Coeff_add, hc1, hb_c1]; decide
    have hkill := hgt_quarter_kill (d + b) hdb_eq hdb_gt
    have hchar := r1_char2_add_self (b ^ 2)
    linear_combination hkill - hchar

/-- **HEADLINE THEOREM 3G (Universal Arbitrary-`b` `W_2` Carry Solution-Independence in `R1Quot 2` and `RCrit 2`):**
For EVERY `b` in `R1Quot 2` (resp. `RCrit 2`) with `IsInvPElem 2 _ (b ^ 2)`, and EVERY pair of
Layer-1 solutions `z₀, z₀'` (`z₀ ^ 2 + b * z₀ = 1`, `z₀' ^ 2 + b * z₀' = 1`):
`(∃ z₁, z₁ ^ 2 + b ^ 2 * z₁ = z₀' * b) ↔ (∃ z₁, z₁ ^ 2 + b ^ 2 * z₁ = z₀ * b)`! -/
theorem W2_layer1_split_solution_indep_R1 {b z₀ z₀' : R1Quot 2}
    (hb2 : IsInvPElem 2 (R1Quot 2) (b ^ 2))
    (hz₀ : z₀ ^ 2 + b * z₀ = 1) (hz₀' : z₀' ^ 2 + b * z₀' = 1) :
    (∃ z₁ : R1Quot 2, z₁ ^ 2 + b ^ 2 * z₁ = z₀' * b) ↔
    (∃ z₁ : R1Quot 2, z₁ ^ 2 + b ^ 2 * z₁ = z₀ * b) := by
  have hdir : ∀ {u v : R1Quot 2}, u ^ 2 + b * u = 1 → v ^ 2 + b * v = 1 →
      (∃ z₁ : R1Quot 2, z₁ ^ 2 + b ^ 2 * z₁ = u * b) →
      (∃ z₁ : R1Quot 2, z₁ ^ 2 + b ^ 2 * z₁ = v * b) := by
    intro u v hu hv ⟨z₁, hz₁⟩
    have hd : (v + u) ^ 2 + b * (v + u) = 0 := by
      rw [r1_char2_sq_add_w11, mul_add]
      have h1 := r1_char2_add_self (1 : R1Quot 2)
      linear_combination hv + hu + h1
    rcases r1_W2_layer1_ker_dichotomy hb2 hd with h0 | hb2_eq
    · refine ⟨z₁, ?_⟩
      linear_combination hz₁ + h0 - (v * b) * r1_char2_two_eq_zero
    · refine ⟨z₁ + u * b, ?_⟩
      rw [r1_char2_sq_add_w11, mul_add]
      have hb2_inH := W2_layer1_split_b_sq_in_H_pureRing hu
      linear_combination hz₁ + hb2_inH + hb2_eq + (b ^ 2 - v * b) * r1_char2_two_eq_zero
  exact ⟨hdir hz₀' hz₀, hdir hz₀ hz₀'⟩

theorem W2_layer1_split_solution_indep_RCrit {b z₀ z₀' : RCrit 2}
    (hb2 : IsInvPElem 2 (RCrit 2) (b ^ 2))
    (hz₀ : z₀ ^ 2 + b * z₀ = 1) (hz₀' : z₀' ^ 2 + b * z₀' = 1) :
    (∃ z₁ : RCrit 2, z₁ ^ 2 + b ^ 2 * z₁ = z₀' * b) ↔
    (∃ z₁ : RCrit 2, z₁ ^ 2 + b ^ 2 * z₁ = z₀ * b) := by
  have _ : CharP (RCrit 2) 2 := rcrit_charP_w11 2
  have h2_rc : (2 : RCrit 2) = 0 := CharP.cast_eq_zero (RCrit 2) 2
  have hsq_rc : ∀ x y : RCrit 2, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => add_pow_char x y 2
  have hdir : ∀ {u v : RCrit 2}, u ^ 2 + b * u = 1 → v ^ 2 + b * v = 1 →
      (∃ z₁ : RCrit 2, z₁ ^ 2 + b ^ 2 * z₁ = u * b) →
      (∃ z₁ : RCrit 2, z₁ ^ 2 + b ^ 2 * z₁ = v * b) := by
    intro u v hu hv ⟨z₁, hz₁⟩
    obtain ⟨kb, xb, rfl⟩ := exists_toRCrit 2 b
    obtain ⟨ku, xu, rfl⟩ := exists_toRCrit 2 u
    obtain ⟨kv, xv, rfl⟩ := exists_toRCrit 2 v
    let K := max kb (max ku kv)
    have hlift : ∀ (k : ℕ) (x : R1Quot 2), k ≤ K →
        toRCrit 2 k x = toRCrit 2 K (asExtIter 2 (K - k) x) := fun k x hk => by
      change mkRCrit 2 k x = mkRCrit 2 K _; rw [mkRCrit_eq_iff]
      exact ⟨K, hk, le_rfl, by simp [asExtIter_zero]⟩
    set bK := asExtIter 2 (K - kb) xb
    set uK := asExtIter 2 (K - ku) xu
    set vK := asExtIter 2 (K - kv) xv
    have hbK : toRCrit 2 kb xb = toRCrit 2 K bK := hlift kb xb (le_max_left _ _)
    have huK : toRCrit 2 ku xu = toRCrit 2 K uK := hlift ku xu (le_trans (le_max_left _ _) (le_max_right _ _))
    have hvK : toRCrit 2 kv xv = toRCrit 2 K vK := hlift kv xv (le_trans (le_max_right _ _) (le_max_right _ _))
    have hbK2_inv : IsInvPElem 2 (R1Quot 2) (bK ^ 2) := by
      rw [hbK, ← map_pow] at hb2
      exact isInvPElem_R1_of_toRCrit 2 K hb2
    have hdK : (vK + uK) ^ 2 + bK * (vK + uK) = 0 := by
      apply toRCrit_injective 2 K
      rw [map_add, map_pow, map_add, map_mul, map_add, map_zero, ← hbK, ← huK, ← hvK, hsq_rc, mul_add]
      linear_combination hv + hu + h2_rc
    rcases r1_W2_layer1_ker_dichotomy hbK2_inv hdK with h0 | hb2_eq
    · refine ⟨z₁, ?_⟩
      have h0_rc : toRCrit 2 kb xb * (toRCrit 2 kv xv + toRCrit 2 ku xu) = 0 := by
        rw [hbK, huK, hvK, ← map_add, ← map_mul, h0, map_zero]
      linear_combination hz₁ + h0_rc - (toRCrit 2 kv xv * toRCrit 2 kb xb) * h2_rc
    · refine ⟨z₁ + toRCrit 2 ku xu * toRCrit 2 kb xb, ?_⟩
      rw [hsq_rc, mul_add]
      have hb2_rc : toRCrit 2 kb xb * (toRCrit 2 kv xv + toRCrit 2 ku xu) = toRCrit 2 kb xb ^ 2 := by
        rw [hbK, huK, hvK, ← map_add, ← map_mul, hb2_eq, map_pow]
      have hb2_inH := W2_layer1_split_b_sq_in_H_pureRing hu
      linear_combination hz₁ + hb2_inH + hb2_rc + (toRCrit 2 kb xb ^ 2 - toRCrit 2 kv xv * toRCrit 2 kb xb) * h2_rc
  exact ⟨hdir hz₀' hz₀, hdir hz₀ hz₀'⟩

/-- **THEOREM 3H (Both `W_2`-Split AND `W_2`-Nonsplit Layer-1-Split Witnesses Exist in BOTH `R1Quot 2` and `RCrit 2`):**
1. Explicit 6-term `x = t^{1/16}` witness `b₁ = x^4 + x^6 + x^8 + x^9 + x^{11} + x^{14}` splits BOTH
   Layer 1 (`z₀^2 + b₁ * z₀ = 1`) AND the `W_2` carry (`z₁^2 + b₁^2 * z₁ = z₀ * b₁`) in `R1Quot 2`
   and in `RCrit 2`;
2. `b₂ = asExtEmbed 2 (t^{1/4})` (in `R1Quot 2`) and `toRCrit 2 0 (t^{1/4})` (in `RCrit 2`) BOTH
   split Layer 1 while failing the `W_2` carry for EVERY `z₀`! -/
theorem W2_both_split_and_nonsplit_R1_and_RCrit :
    -- (A) R1Quot 2 has BOTH a W_2-split witness AND a W_2-nonsplit witness:
    (∃ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) (b ^ 2) ∧
      ∃ z₀ z₁ : R1Quot 2, z₀ ^ 2 + b * z₀ = 1 ∧ z₁ ^ 2 + b ^ 2 * z₁ = z₀ * b) ∧
    (∃ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) (b ^ 2) ∧
      (∃ z₀ : R1Quot 2, z₀ ^ 2 + b * z₀ = 1) ∧
      (∀ z₀ : R1Quot 2, z₀ ^ 2 + b * z₀ = 1 → ¬ ∃ z₁ : R1Quot 2, z₁ ^ 2 + b ^ 2 * z₁ = z₀ * b)) ∧
    -- (B) RCrit 2 has BOTH a W_2-split witness AND a W_2-nonsplit witness:
    (∃ b : RCrit 2, IsInvPElem 2 (RCrit 2) (b ^ 2) ∧
      ∃ z₀ z₁ : RCrit 2, z₀ ^ 2 + b * z₀ = 1 ∧ z₁ ^ 2 + b ^ 2 * z₁ = z₀ * b) ∧
    (∃ b : RCrit 2, IsInvPElem 2 (RCrit 2) (b ^ 2) ∧
      (∃ z₀ : RCrit 2, z₀ ^ 2 + b * z₀ = 1) ∧
      (∀ z₀ : RCrit 2, z₀ ^ 2 + b * z₀ = 1 → ¬ ∃ z₁ : RCrit 2, z₁ ^ 2 + b ^ 2 * z₁ = z₀ * b)) := by
  -- Part 1: Explicit 6-term `W_2`-split witness in `R1Quot 2` (and hence in `RCrit 2` via `toRCrit 2 0`)!
  let x : R1Quot 2 := monomR1 2 (1 / 16 : ℚ) (by norm_num) (isZInvP_div_w11 2 1 4 (by norm_num))
  have hx_pow : ∀ k : ℕ, x ^ k = monomR1 2 ((k : ℚ) / 16) (by positivity) (isZInvP_div_w11 2 k 4 (by norm_num)) := by
    intro k; dsimp only [x]; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
    have : (k : ℚ) * (1 / 16 : ℚ) = (k : ℚ) / 16 := by ring
    rw [this]; exact truncEq_refl _
  have hx16 : x ^ 16 = 0 := by rw [hx_pow]; exact monomR1_eq_zero_of_ge_one_w11 2 _ _ (by norm_num)
  have hx8_eq : x ^ 8 = tInvPR1 2 := by
    rw [hx_pow]; unfold tInvPR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  let b₁ : R1Quot 2 := x ^ 4 + x ^ 6 + x ^ 8 + x ^ 9 + x ^ 11 + x ^ 14
  let z₀₁ : R1Quot 2 := 1 + x ^ 2 + b₁ * x
  let z₁₁ : R1Quot 2 := x ^ 2
  have hb₁_sq : b₁ ^ 2 = x ^ 8 + x ^ 12 := by
    dsimp only [b₁]
    repeat rw [r1_char2_sq_add_w11]
    have h18 : (x ^ 9) ^ 2 = 0 := by rw [← pow_mul, show 9 * 2 = 16 + 2 by rfl, pow_add, hx16, zero_mul]
    have h22 : (x ^ 11) ^ 2 = 0 := by rw [← pow_mul, show 11 * 2 = 16 + 6 by rfl, pow_add, hx16, zero_mul]
    have h28 : (x ^ 14) ^ 2 = 0 := by rw [← pow_mul, show 14 * 2 = 16 + 12 by rfl, pow_add, hx16, zero_mul]
    rw [h18, h22, h28, ← pow_mul, ← pow_mul, ← pow_mul, hx16]; ring
  have hb₁_sq_inv : IsInvPElem 2 (R1Quot 2) (b₁ ^ 2) := by
    rw [hb₁_sq, hx8_eq]
    have hlead : HasLeadingVal 2 (1 / 2 : ℚ) (by norm_num) (tInvPR1 2 + x ^ 12) := by
      apply hasLeadingVal_add_of_gt_w11 2 (by simpa using isInvPElem_R1_hasLeadingVal_w11 2 (tInvPR1_isInvPElem 2))
      rw [hx_pow]; intro q hq1 hq; exact (r1ValGe_of_monom_w11 2 _ _ _) q hq1 (by norm_num at *; linarith)
    refine ⟨fun h0 => hlead.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num)), ?_, fun y hy => ?_⟩
    · rw [r1_char2_sq_add_w11, (tInvPR1_isInvPElem 2).2.1, zero_add, ← pow_mul,
        show 12 * 2 = 16 + 8 by rfl, pow_add, hx16, zero_mul]
    · rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => (hlead.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num))).elim, fun q hq1 hqlead => ?_⟩
      rw [leadingVal_unique 2 hqlead hlead]
      exact r1ValGe_of_pow_prime_valGe 2 (by norm_num) (r1ValGe_mono 2 (by norm_num) ((r1ValGe_one_iff_eq_zero 2).mpr hy))
  have hb₁_mul_1x2 : b₁ * (1 + x ^ 2) = x ^ 4 + x ^ 9 + x ^ 10 + x ^ 13 + x ^ 14 := by
    dsimp only [b₁]
    have h16_1 : x ^ 16 = 0 := hx16
    have hc6 := r1_char2_add_self (x ^ 6)
    have hc8 := r1_char2_add_self (x ^ 8)
    have hc11 := r1_char2_add_self (x ^ 11)
    linear_combination hc6 + hc8 + hc11 + h16_1
  have hb₁_z₀₁ : z₀₁ * b₁ = x ^ 4 + x ^ 10 + x ^ 14 := by
    dsimp only [z₀₁]
    have hrew : (1 + x ^ 2 + b₁ * x) * b₁ = b₁ * (1 + x ^ 2) + b₁ ^ 2 * x := by ring
    rw [hrew, hb₁_mul_1x2, hb₁_sq]
    have hc9 := r1_char2_add_self (x ^ 9)
    have hc13 := r1_char2_add_self (x ^ 13)
    linear_combination hc9 + hc13
  have hlayer1_1 : z₀₁ ^ 2 + b₁ * z₀₁ = 1 := by
    rw [mul_comm b₁ z₀₁, hb₁_z₀₁]
    dsimp only [z₀₁]
    rw [r1_char2_sq_add_w11, r1_char2_sq_add_w11, one_pow, mul_pow, hb₁_sq]
    have hc4 := r1_char2_add_self (x ^ 4)
    have hc10 := r1_char2_add_self (x ^ 10)
    have hc14 := r1_char2_add_self (x ^ 14)
    linear_combination hc4 + hc10 + hc14
  have hlayer2_1 : z₁₁ ^ 2 + b₁ ^ 2 * z₁₁ = z₀₁ * b₁ := by
    rw [hb₁_z₀₁, hb₁_sq]; dsimp only [z₁₁]; ring
  -- Part 2: Nonsplit witness in `RCrit 2` (`b₂C = toRCrit 2 0 t^{1/4}`) and in `R1Quot 2` (`b₂R = asExtEmbed 2 t^{1/4}`)!
  let t14 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w11 2 2)
  let t18 := monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w11 2 3)
  let b₂R : R1Quot 2 := asExtEmbed 2 t14
  let b₂C : RCrit 2 := toRCrit 2 0 t14
  have ht14_sq : t14 ^ 2 = tInvPR1 2 := by
    dsimp only [t14]; rw [monomR1_pow_w11]; unfold tInvPR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  have hb₂R_sq_inv : IsInvPElem 2 (R1Quot 2) (b₂R ^ 2) := by
    dsimp only [b₂R]; rw [← map_pow, ht14_sq]; exact asExtEmbed_isInvPElem 2 (tInvPR1_isInvPElem 2)
  have hb₂C_sq_inv : IsInvPElem 2 (RCrit 2) (b₂C ^ 2) := by
    dsimp only [b₂C]; rw [← map_pow, ht14_sq]; exact toRCrit0_isInvPElem_w11 2 (tInvPR1_isInvPElem 2)
  have hb₂C_eq_b₂R : b₂C = toRCrit 2 1 b₂R := by
    dsimp only [b₂C, b₂R]; change mkRCrit 2 0 t14 = mkRCrit 2 1 (asExtEmbed 2 t14)
    rw [mkRCrit_eq_iff]; exact ⟨1, Nat.zero_le 1, le_rfl, by simp [asExtIter_succ, asExtIter_zero]⟩
  have hb₂R_layer1 : ∃ z₀ : R1Quot 2, z₀ ^ 2 + b₂R * z₀ = 1 := by
    refine ⟨invOneAddMonom 2 3, ?_⟩
    have hinv3_mul : invOneAddMonom 2 3 * (1 + t18) = 1 := by
      dsimp only [t18]; exact invOneAddMonom_mul 2 3
    have hphi_t14 : b₂R = t14 * invOneAddMonom 2 3 := by
      have hP : asExtEmbed 2 t14 * (1 + t18) = t14 := by
        have h := asExtIter_invPow_mul_pascalPN 2 2 1
        rw [asExtIter_succ, asExtIter_zero] at h
        have hpas : pascalPN 2 2 1 = 1 + t18 := by
          have h1_mk : (1 : R1Quot 2) = mkScalar 2 1 := (mkScalar_one (p := 2)).symm
          rw [h1_mk]; unfold pascalPN mkScalar t18 monomR1
          rw [← mkR1_add, mkR1_eq_iff]; intro q _
          unfold pascalPNH
          rw [Finset.sum_range_succ, Finset.sum_range_one, HahnSeries.coeff_add, HahnSeries.coeff_add]
          push_cast
          have h0 : HahnSeries.single (((1 : ℚ) - 1 / (2 : ℚ) ^ 0) / (2 : ℚ) ^ 2)
              ((-1 : ZMod 2) ^ 0 * ((Nat.choose 1 0 : ℕ) : ZMod 2)) = HahnSeries.single 0 1 := by
            congr 1; norm_num
          have h1 : HahnSeries.single (((1 : ℚ) - 1 / (2 : ℚ) ^ 1) / (2 : ℚ) ^ 2)
              ((-1 : ZMod 2) ^ 1 * ((Nat.choose 1 1 : ℕ) : ZMod 2)) = tQ 2 (1 / (2 : ℚ) ^ 3) := by
            unfold tQ; congr 1; norm_num
          rw [h0, h1]
        rw [hpas] at h; exact h
      have hmul := congrArg (· * invOneAddMonom 2 3) hP
      rw [mul_assoc, mul_comm (1 + t18), hinv3_mul, mul_one] at hmul
      exact hmul
    have ht18_sq : t18 ^ 2 = t14 := by
      dsimp only [t18, t14]; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    have hsq : (1 + t18) ^ 2 = 1 + t14 := by rw [r1_char2_sq_add_w11, one_pow, ht18_sq]
    have hinv_sq : invOneAddMonom 2 3 ^ 2 * (1 + t14) = 1 := by
      rw [← hsq, ← mul_pow, hinv3_mul, one_pow]
    rw [hphi_t14]
    calc invOneAddMonom 2 3 ^ 2 + t14 * invOneAddMonom 2 3 * invOneAddMonom 2 3
        = invOneAddMonom 2 3 ^ 2 * (1 + t14) := by ring
      _ = 1 := hinv_sq
  have hb₂R_noW2 : ∀ z₀ : R1Quot 2, z₀ ^ 2 + b₂R * z₀ = 1 →
      ¬ ∃ z₁ : R1Quot 2, z₁ ^ 2 + b₂R ^ 2 * z₁ = z₀ * b₂R := by
    rintro z₀ hz₀ ⟨z₁, hz₁⟩
    apply RCrit_W2_carry_never_splits (toRCrit 2 1 z₀)
    · change toRCrit 2 1 z₀ ^ 2 + b₂C * toRCrit 2 1 z₀ = 1
      rw [hb₂C_eq_b₂R, ← map_pow, ← map_mul, ← map_add, hz₀, map_one]
    · refine ⟨toRCrit 2 1 z₁, ?_⟩
      change toRCrit 2 1 z₁ ^ 2 + b₂C ^ 2 * toRCrit 2 1 z₁ = toRCrit 2 1 z₀ * b₂C
      rw [hb₂C_eq_b₂R, ← map_pow, ← map_pow, ← map_mul, ← map_add, hz₁, map_mul]
  refine ⟨⟨b₁, hb₁_sq_inv, z₀₁, z₁₁, hlayer1_1, hlayer2_1⟩,
    ⟨b₂R, hb₂R_sq_inv, hb₂R_layer1, hb₂R_noW2⟩,
    ⟨toRCrit 2 0 b₁, by rw [← map_pow]; exact toRCrit0_isInvPElem_w11 2 hb₁_sq_inv,
      toRCrit 2 0 z₀₁, toRCrit 2 0 z₁₁,
      by rw [← map_pow, ← map_mul, ← map_add, hlayer1_1, map_one],
      by rw [← map_pow, ← map_pow, ← map_mul, ← map_add, hlayer2_1, map_mul]⟩,
    ⟨b₂C, hb₂C_sq_inv, RCrit_t14_splits_first_layer, RCrit_W2_carry_never_splits⟩⟩

/-! ### Part 3C: `p = 3` Bilinear-Wild Collapse (`R1Quot 3` and `RCrit 3`) -/

/-- **THEOREM 3I (Exact Artin–Schreier Kernel Identification at `p = 3`):**
For EVERY `a ∈ IsInvPElem 3 (R1Quot 3)` and EVERY `z : R1Quot 3`:
`z ^ 3 - a ^ 2 * z = 0 ↔ a ∣ z`! (And identically in `RCrit 3`!) -/
theorem p3_asOp_ker_eq_dvd_R1 {a : R1Quot 3} (ha : IsInvPElem 3 (R1Quot 3) a) (z : R1Quot 3) :
    z ^ 3 - a ^ 2 * z = 0 ↔ a ∣ z := by
  constructor
  · intro hz
    have ha_lead : HasLeadingVal 3 (1 / 3 : ℚ) (by norm_num) a := by
      simpa using isInvPElem_R1_hasLeadingVal_w11 3 ha
    have ha2_lead : HasLeadingVal 3 (2 / 3 : ℚ) (by norm_num) (a ^ 2) := by
      rw [pow_two]; exact hasLeadingVal_congr_w11 3 (by norm_num) (hasLeadingVal_mul_w11 3 (hab1 := by norm_num) ha_lead ha_lead)
    rw [R1_dvd_iff_valGe]
    refine ⟨fun h0 => (ha.1 h0).elim, fun q hq1 hqlead => ?_⟩
    rw [leadingVal_unique 3 hqlead ha_lead]
    by_contra hnot
    have hz_ne : z ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 3 _)
    obtain ⟨qz, hqz1, _, _, hqz_lead⟩ := exists_leadingVal_of_ne_zero 3 hz_ne
    have hqz_lt : qz < 1 / 3 := by
      by_contra hge; push Not at hge
      exact hnot fun r _ hr => hqz_lead.2 r (by linarith)
    have h3qz_lt1 : (3 : ℚ) ^ 1 * qz < 1 := by linarith
    have hz3_lead : HasLeadingVal 3 ((3 : ℚ) ^ 1 * qz) h3qz_lt1 (z ^ 3) :=
      hasLeadingVal_pow_prime_pow_w11 3 1 (hpnq1 := h3qz_lt1) hqz_lead
    have ha2z_c0 : r1Coeff 3 ((3 : ℚ) ^ 1 * qz) h3qz_lt1 (a ^ 2 * z) = 0 :=
      (r1ValGe_mul 3 (fun r _ hr => ha2_lead.2 r hr) (fun r _ hr => hqz_lead.2 r hr)) _ h3qz_lt1 (by linarith)
    have h0 := congrArg (r1Coeff 3 ((3 : ℚ) ^ 1 * qz) h3qz_lt1) hz
    rw [r1Coeff_sub, ha2z_c0, sub_zero, r1Coeff_zero] at h0
    exact hz3_lead.1 h0
  · rintro ⟨w, rfl⟩
    have ha3 : a ^ 3 = 0 := ha.2.1
    calc (a * w) ^ 3 - a ^ 2 * (a * w) = a ^ 3 * (w ^ 3 - w) := by ring
      _ = 0 := by rw [ha3, zero_mul]

theorem p3_asOp_ker_eq_dvd_RCrit {a : RCrit 3} (ha : IsInvPElem 3 (RCrit 3) a) (z : RCrit 3) :
    z ^ 3 - a ^ 2 * z = 0 ↔ a ∣ z := by
  obtain ⟨ka, xa, rfl⟩ := exists_toRCrit 3 a
  obtain ⟨kz, xz, rfl⟩ := exists_toRCrit 3 z
  let K := max ka kz
  have h1 : toRCrit 3 ka xa = toRCrit 3 K (asExtIter 3 (K - ka) xa) := by
    change mkRCrit 3 ka xa = mkRCrit 3 K _; rw [mkRCrit_eq_iff]
    exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
  have h2 : toRCrit 3 kz xz = toRCrit 3 K (asExtIter 3 (K - kz) xz) := by
    change mkRCrit 3 kz xz = mkRCrit 3 K _; rw [mkRCrit_eq_iff]
    exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
  rw [h1] at ha
  rw [h1, h2]
  have haK := isInvPElem_R1_of_toRCrit 3 K ha
  rw [toRCrit_preserves_dvd, ← p3_asOp_ker_eq_dvd_R1 haK]
  rw [← map_pow (toRCrit 3 K), ← map_pow (toRCrit 3 K), ← map_mul (toRCrit 3 K), ← map_sub (toRCrit 3 K)]
  exact ⟨fun h => toRCrit_injective 3 K (by rw [map_zero]; exact h), fun h => by rw [h, map_zero]⟩

/-- **HEADLINE THEOREM 3J (`p = 3` Bilinear-Wild Product Collapse in `R1Quot 3` and `RCrit 3`):**
For ANY `a₁, a₂ ∈ IsInvPElem 3` and ANY split Artin–Schreier equations `z₁₀^3 - a₁^2 * z₁₀ = c₁`,
`z₂₀^3 - a₂^2 * z₂₀ = c₂` with `IsUnit z₁₀`:
`(∃ z₁ z₂, z₁^3 - a₁^2 * z₁ = c₁ ∧ z₂^3 - a₂^2 * z₂ = c₂ ∧ z₁ * z₂ = d) ↔ a₁ ∣ (d - z₁₀ * z₂₀)`!
(Identical valuation-congruence collapse in BOTH `R1Quot 3` AND `RCrit 3`!) -/
private theorem p3_bilinear_AS_collapse_gen {R : Type*} [CommRing R] [CharP R 3]
    (hker : ∀ {a : R}, IsInvPElem 3 R a → ∀ z : R, z ^ 3 - a ^ 2 * z = 0 ↔ a ∣ z)
    {a₁ a₂ c₁ c₂ d z₁₀ z₂₀ : R}
    (ha₁ : IsInvPElem 3 R a₁) (ha₂ : IsInvPElem 3 R a₂)
    (hz₁₀ : z₁₀ ^ 3 - a₁ ^ 2 * z₁₀ = c₁) (hz₂₀ : z₂₀ ^ 3 - a₂ ^ 2 * z₂₀ = c₂)
    (hu₁ : IsUnit z₁₀) :
    (∃ z₁ z₂ : R, z₁ ^ 3 - a₁ ^ 2 * z₁ = c₁ ∧ z₂ ^ 3 - a₂ ^ 2 * z₂ = c₂ ∧ z₁ * z₂ = d) ↔
    a₁ ∣ (d - z₁₀ * z₂₀) := by
  have h12 : a₁ ∣ a₂ := ha₁.2.2 a₂ ha₂.2.1
  have h21 : a₂ ∣ a₁ := ha₂.2.2 a₁ ha₁.2.1
  constructor
  · rintro ⟨z₁, z₂, hz₁, hz₂, hprod⟩
    have he₁ : a₁ ∣ (z₁ - z₁₀) := (hker ha₁ (z₁ - z₁₀)).mp (by
      rw [sub_pow_char]; linear_combination hz₁ - hz₁₀)
    have he₂ : a₂ ∣ (z₂ - z₂₀) := (hker ha₂ (z₂ - z₂₀)).mp (by
      rw [sub_pow_char]; linear_combination hz₂ - hz₂₀)
    have he₂' : a₁ ∣ (z₂ - z₂₀) := dvd_trans h12 he₂
    have hdecomp : d - z₁₀ * z₂₀ = (z₁ - z₁₀) * z₂₀ + z₁₀ * (z₂ - z₂₀) + (z₁ - z₁₀) * (z₂ - z₂₀) := by
      rw [← hprod]; ring
    rw [hdecomp]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left he₁ _) (dvd_mul_of_dvd_right he₂' _)) (dvd_mul_of_dvd_left he₁ _)
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := hu₁
    refine ⟨z₁₀, z₂₀ + a₁ * ((u⁻¹ : Rˣ) * w), hz₁₀, ?_, ?_⟩
    · have hker2 : (a₁ * ((u⁻¹ : Rˣ) * w)) ^ 3 - a₂ ^ 2 * (a₁ * ((u⁻¹ : Rˣ) * w)) = 0 :=
        (hker ha₂ _).mpr (dvd_mul_of_dvd_left h21 _)
      rw [add_pow_char]; linear_combination hz₂₀ + hker2
    · rw [mul_add, ← hu]
      have hmul : (u : R) * (a₁ * ((u⁻¹ : Rˣ) * w)) = a₁ * w := by
        calc (u : R) * (a₁ * ((u⁻¹ : Rˣ) * w)) = ((u : R) * (u⁻¹ : Rˣ)) * (a₁ * w) := by ring
          _ = 1 * (a₁ * w) := by rw [Units.mul_inv]
          _ = a₁ * w := one_mul _
      rw [hmul, ← hw, hu]; ring

theorem p3_bilinear_AS_collapse_R1 {a₁ a₂ c₁ c₂ d z₁₀ z₂₀ : R1Quot 3}
    (ha₁ : IsInvPElem 3 (R1Quot 3) a₁) (ha₂ : IsInvPElem 3 (R1Quot 3) a₂)
    (hz₁₀ : z₁₀ ^ 3 - a₁ ^ 2 * z₁₀ = c₁) (hz₂₀ : z₂₀ ^ 3 - a₂ ^ 2 * z₂₀ = c₂)
    (hu₁ : IsUnit z₁₀) :
    (∃ z₁ z₂ : R1Quot 3, z₁ ^ 3 - a₁ ^ 2 * z₁ = c₁ ∧ z₂ ^ 3 - a₂ ^ 2 * z₂ = c₂ ∧ z₁ * z₂ = d) ↔
    a₁ ∣ (d - z₁₀ * z₂₀) := by
  have _ : CharP (R1Quot 3) 3 := R1Quot_charP 3
  exact p3_bilinear_AS_collapse_gen p3_asOp_ker_eq_dvd_R1 ha₁ ha₂ hz₁₀ hz₂₀ hu₁

theorem p3_bilinear_AS_collapse_RCrit {a₁ a₂ c₁ c₂ d z₁₀ z₂₀ : RCrit 3}
    (ha₁ : IsInvPElem 3 (RCrit 3) a₁) (ha₂ : IsInvPElem 3 (RCrit 3) a₂)
    (hz₁₀ : z₁₀ ^ 3 - a₁ ^ 2 * z₁₀ = c₁) (hz₂₀ : z₂₀ ^ 3 - a₂ ^ 2 * z₂₀ = c₂)
    (hu₁ : IsUnit z₁₀) :
    (∃ z₁ z₂ : RCrit 3, z₁ ^ 3 - a₁ ^ 2 * z₁ = c₁ ∧ z₂ ^ 3 - a₂ ^ 2 * z₂ = c₂ ∧ z₁ * z₂ = d) ↔
    a₁ ∣ (d - z₁₀ * z₂₀) := by
  have _ : CharP (RCrit 3) 3 := rcrit_charP_w11 3
  exact p3_bilinear_AS_collapse_gen p3_asOp_ker_eq_dvd_RCrit ha₁ ha₂ hz₁₀ hz₂₀ hu₁

/-! ### Part 3D: Unconditional Survival of the `p = 3` Critical (`τ = 1`) Twisted `𝔽_9`-AS Equation `U^9 = a^2(1 + U^4)` in `RCrit 3` -/

/-- **HEADLINE THEOREM 3K (`p = 3` Critical `U^9 = a^2(1 + U^4)` Never Splits in `RCrit 3`):**
Let `a := toRCrit 3 0 (t^{1/3}) ∈ RCrit 3`. Although `U^9 = a^2 * (1 + U^4)` is a **nonlinear**
equation with exact **critical** valuation threshold `τ = (2/3)*(12/8) = 1`, it reduces at every
stage `K` of `RCrit 3` to the `𝔽_9`-twisted equation `Z^3 + t^{2/3} * Z = t^{8/9} * pascalPN 3 2 K`,
whose alternating ray-1 sum is `2 ^ K ≠ 0` in `ZMod 3`. Hence `U^9 = a^2 * (1 + U^4)` has **NO**
solution in `RCrit 3`! -/
theorem RCrit3_crit_U9_a2_U4_never_splits :
    let a : RCrit 3 := toRCrit 3 0 (tInvPR1 3)
    ¬ ∃ U : RCrit 3, U ^ 9 = a ^ 2 * (1 + U ^ 4) := by
  dsimp only
  rintro ⟨U, hU⟩
  have _ : CharP (R1Quot 3) 3 := R1Quot_charP 3
  obtain ⟨K, u, rfl⟩ := exists_toRCrit 3 U
  have hlift : toRCrit 3 0 (tInvPR1 3) = toRCrit 3 K (asExtIter 3 K (tInvPR1 3)) := by
    change mkRCrit 3 0 _ = mkRCrit 3 K _; rw [mkRCrit_eq_iff]
    exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
  rw [hlift, ← map_pow (toRCrit 3 K), ← map_pow (toRCrit 3 K), ← map_pow (toRCrit 3 K),
    ← map_one (toRCrit 3 K), ← map_add (toRCrit 3 K), ← map_mul (toRCrit 3 K)] at hU
  have hu_eq : u ^ 9 = (asExtIter 3 K (tInvPR1 3)) ^ 2 * (1 + u ^ 4) := toRCrit_injective 3 K hU
  -- Set `t27 = t^{1/27}`, `t9 = t^{1/9}`, `sK = asExtIter 3 K t27`, `rK = asExtIter 3 K t9`, `aK = asExtIter 3 K t^{1/3}`!
  let t27 : R1Quot 3 := monomR1 3 (1 / (3 : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w11 3 3)
  let t9 : R1Quot 3 := monomR1 3 (1 / (3 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w11 3 2)
  let t89 : R1Quot 3 := monomR1 3 (8 / 9 : ℚ) (by norm_num) (isZInvP_div_w11 3 8 2 (by norm_num))
  let sK : R1Quot 3 := asExtIter 3 K t27
  let rK : R1Quot 3 := asExtIter 3 K t9
  let aK : R1Quot 3 := asExtIter 3 K (tInvPR1 3)
  have ht27_3 : t27 ^ 3 = t9 := by
    dsimp only [t27, t9]; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  have ht9_3 : t9 ^ 3 = tInvPR1 3 := by
    dsimp only [t9]; rw [monomR1_pow_w11]; unfold tInvPR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  have hsK_3 : sK ^ 3 = rK := by dsimp only [sK, rK]; rw [← map_pow, ht27_3]
  have hrK_3 : rK ^ 3 = aK := by dsimp only [rK, aK]; rw [← map_pow, ht9_3]
  have hsK_9 : sK ^ 9 = aK := by calc sK ^ 9 = (sK ^ 3) ^ 3 := by ring
    _ = rK ^ 3 := by rw [hsK_3]
    _ = aK := hrK_3
  have hasExtIter_lead : ∀ (k : ℕ) {q : ℚ} {hq1 : q < 1} {x : R1Quot 3},
      HasLeadingVal 3 q hq1 x → HasLeadingVal 3 q hq1 (asExtIter 3 k x) := by
    intro k; induction k with
    | zero => intro q hq1 x hx; simpa [asExtIter_zero] using hx
    | succ k ih => intro q hq1 x hx; rw [asExtIter_succ]; exact (asExtEmbed_preserves_leadingVal 3 _).mpr (ih hx)
  have ht27_lead : HasLeadingVal 3 (1 / 27 : ℚ) (by norm_num) t27 :=
    ⟨by dsimp only [t27]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]; norm_num,
     fun q hq => by dsimp only [t27]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by norm_num at *; linarith)]⟩
  have hsK_lead : HasLeadingVal 3 (1 / 27 : ℚ) (by norm_num) sK := hasExtIter_lead K ht27_lead
  have hsK2_lead : HasLeadingVal 3 (2 / 27 : ℚ) (by norm_num) (sK ^ 2) := by
    rw [pow_two]; exact hasLeadingVal_congr_w11 3 (by norm_num) (hasLeadingVal_mul_w11 3 (hab1 := by norm_num) hsK_lead hsK_lead)
  have hrK_lead : HasLeadingVal 3 (1 / 9 : ℚ) (by norm_num) rK := by
    rw [← hsK_3]; exact hasLeadingVal_congr_w11 3 (by norm_num) (hasLeadingVal_pow_prime_pow_w11 3 1 (hpnq1 := by norm_num) hsK_lead)
  have haK_lead : HasLeadingVal 3 (1 / 3 : ℚ) (by norm_num) aK := by
    simpa using isInvPElem_R1_hasLeadingVal_w11 3 (asExtIter_isInvPElem 3 K (tInvPR1_isInvPElem 3))
  have haK2_lead : HasLeadingVal 3 (2 / 3 : ℚ) (by norm_num) (aK ^ 2) := by
    rw [pow_two]; exact hasLeadingVal_congr_w11 3 (by norm_num) (hasLeadingVal_mul_w11 3 (hab1 := by norm_num) haK_lead haK_lead)
  have hsK8_lead : HasLeadingVal 3 (8 / 27 : ℚ) (by norm_num) (sK ^ 8) := by
    have h4 : HasLeadingVal 3 (4 / 27 : ℚ) (by norm_num) (sK ^ 4) := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      exact hasLeadingVal_congr_w11 3 (by norm_num) (hasLeadingVal_mul_w11 3 (hab1 := by norm_num) hsK2_lead hsK2_lead)
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]
    exact hasLeadingVal_congr_w11 3 (by norm_num) (hasLeadingVal_mul_w11 3 (hab1 := by norm_num) h4 h4)
  -- Step 1: `u` has valuation `≥ 2/27`, so `sK ^ 2 ∣ u` → write `u = sK ^ 2 * v`!
  have hu_ge : R1ValGe 3 (2 / 27 : ℚ) u := by
    have haK2_ge : R1ValGe 3 (2 / 3 : ℚ) (aK ^ 2) := fun q _ hq => haK2_lead.2 q hq
    have hu9_ge : R1ValGe 3 (2 / 3 : ℚ) (u ^ 9) := by
      rw [hu_eq]; exact r1ValGe_mono 3 (by norm_num) (r1ValGe_mul 3 haK2_ge (r1ValGe_zero_all 3 _))
    have hu3_ge : R1ValGe 3 (2 / 9 : ℚ) (u ^ 3) := by
      have h : R1ValGe 3 ((3 : ℚ) * (2 / 9 : ℚ)) ((u ^ 3) ^ 3) := by
        rw [← pow_mul]; exact r1ValGe_mono 3 (by norm_num) hu9_ge
      exact r1ValGe_of_pow_prime_valGe 3 (by norm_num) h
    have h1 : R1ValGe 3 ((3 : ℚ) * (2 / 27 : ℚ)) (u ^ 3) := r1ValGe_mono 3 (by norm_num) hu3_ge
    exact r1ValGe_of_pow_prime_valGe 3 (by norm_num) h1
  have hsK2_dvd_u : sK ^ 2 ∣ u := by
    rw [R1_dvd_iff_valGe]
    refine ⟨fun h0 => (hsK2_lead.1 (h0 ▸ r1Coeff_zero 3 _ (by norm_num))).elim, fun q hq1 hqlead => ?_⟩
    rw [leadingVal_unique 3 hqlead hsK2_lead]; exact hu_ge
  obtain ⟨v, hv_eq⟩ := hsK2_dvd_u
  -- Step 2: `aK ^ 2 * (v ^ 9 - 1 - sK ^ 8 * v ^ 4) = 0` → `R1ValGe 3 (1/3) (v ^ 9 - 1 - sK ^ 8 * v ^ 4)`!
  have hmul0 : aK ^ 2 * (v ^ 9 - 1 - sK ^ 8 * v ^ 4) = 0 := by
    have h1 : (sK ^ 2 * v) ^ 9 = aK ^ 2 * v ^ 9 := by
      rw [mul_pow, ← pow_mul, show 2 * 9 = 9 * 2 by rfl, pow_mul, hsK_9]
    have h2 : (sK ^ 2 * v) ^ 4 = sK ^ 8 * v ^ 4 := by rw [mul_pow, ← pow_mul]
    rw [hv_eq, h1, h2] at hu_eq
    linear_combination hu_eq
  have hv_mod : R1ValGe 3 (1 / 3 : ℚ) (v ^ 9 - 1 - sK ^ 8 * v ^ 4) := by
    have h := (r1_mul_eq_zero_iff_valGe_of_leadingVal 3 haK2_lead (v ^ 9 - 1 - sK ^ 8 * v ^ 4)).mp hmul0
    exact r1ValGe_mono 3 (by norm_num) h
  -- Step 3: `v.coeff 0 = 1`, set `w := v - 1`, show `R1ValGe 3 (8/243) w` and `R1ValGe 3 (1/3) (w^9 - sK^8 * w - sK^8)`!
  have hv_c0 : r1Coeff 3 0 (by norm_num) v = 1 := by
    have h0 := hv_mod 0 (by norm_num) (by norm_num)
    have h1_c0 : r1Coeff 3 0 (by norm_num) (1 : R1Quot 3) = 1 := by
      have : (1 : R1Quot 3) = mkScalar 3 1 := (mkScalar_one (p := 3)).symm
      rw [this]; unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single_same]
    have hs8_c0 : r1Coeff 3 0 (by norm_num) (sK ^ 8 * v ^ 4) = 0 :=
      (r1ValGe_mul 3 (fun q _ hq => hsK8_lead.2 q hq) (r1ValGe_zero_all 3 _)) 0 (by norm_num) (by norm_num)
    rw [r1Coeff_sub, r1Coeff_sub, r1Coeff_zero_pow, h1_c0, hs8_c0, sub_zero] at h0
    have hz3 : ∀ c : ZMod 3, c ^ 9 - 1 = 0 → c = 1 := by decide
    exact hz3 _ h0
  set w := v - 1
  have hv_1w : v = 1 + w := by dsimp only [w]; ring
  have hw_c0 : r1Coeff 3 0 (by norm_num) w = 0 := by
    dsimp only [w]
    have h1_c0 : r1Coeff 3 0 (by norm_num) (1 : R1Quot 3) = 1 := by
      have : (1 : R1Quot 3) = mkScalar 3 1 := (mkScalar_one (p := 3)).symm
      rw [this]; unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single_same]
    rw [r1Coeff_sub, hv_c0, h1_c0, sub_self]
  have hw_mod : R1ValGe 3 (1 / 3 : ℚ) (w ^ 9 - sK ^ 8 * (1 + w + w ^ 3 + w ^ 4)) := by
    have hv9 : v ^ 9 - 1 = w ^ 9 := by
      rw [hv_1w]; have h := r1_add_pow_prime_pow_w11 3 2 1 w; norm_num at h; rw [h]; ring
    have hv4 : v ^ 4 = 1 + w + w ^ 3 + w ^ 4 := by
      rw [hv_1w]; calc (1 + w) ^ 4 = (1 + w) ^ 3 * (1 + w) := by ring
        _ = (1 + w ^ 3) * (1 + w) := by rw [add_pow_char, one_pow]
        _ = 1 + w + w ^ 3 + w ^ 4 := by ring
    rwa [hv9, hv4] at hv_mod
  have hw_ge : R1ValGe 3 (8 / 243 : ℚ) w := by
    by_contra hnot
    have hw_ne : w ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 3 _)
    obtain ⟨qw, hqw1, hqw0, _, hqw_lead⟩ := exists_leadingVal_of_ne_zero 3 hw_ne
    have hqw_lt : qw < 8 / 243 := by
      by_contra hge; push Not at hge
      exact hnot fun r _ hr => hqw_lead.2 r (by linarith)
    have h9qw_lt1 : (3 : ℚ) ^ 2 * qw < 1 := by linarith
    have hw9_lead : HasLeadingVal 3 ((3 : ℚ) ^ 2 * qw) h9qw_lt1 (w ^ 9) :=
      hasLeadingVal_pow_prime_pow_w11 3 2 (hpnq1 := h9qw_lt1) hqw_lead
    have hs8_c0 : r1Coeff 3 ((3 : ℚ) ^ 2 * qw) h9qw_lt1 (sK ^ 8 * (1 + w + w ^ 3 + w ^ 4)) = 0 :=
      (r1ValGe_mul 3 (fun r _ hr => hsK8_lead.2 r hr) (r1ValGe_zero_all 3 _)) _ h9qw_lt1 (by linarith)
    have h0 := hw_mod _ h9qw_lt1 (by linarith)
    rw [r1Coeff_sub, hs8_c0, sub_zero] at h0
    exact hw9_lead.1 h0
  have hw_lin_mod : R1ValGe 3 (1 / 3 : ℚ) (w ^ 9 - sK ^ 8 * w - sK ^ 8) := by
    have hrew : w ^ 9 - sK ^ 8 * w - sK ^ 8 =
        (w ^ 9 - sK ^ 8 * (1 + w + w ^ 3 + w ^ 4)) + sK ^ 8 * w ^ 3 + sK ^ 8 * w ^ 4 := by ring
    rw [hrew]
    have hsK8_ge : R1ValGe 3 (8 / 27 : ℚ) (sK ^ 8) := fun q _ hq => hsK8_lead.2 q hq
    exact r1ValGe_add 3 (r1ValGe_add 3 hw_mod
      (r1ValGe_mono 3 (by push_cast; norm_num) (r1ValGe_mul 3 hsK8_ge (r1ValGe_pow_w11 3 hw_ge 3))))
      (r1ValGe_mono 3 (by push_cast; norm_num) (r1ValGe_mul 3 hsK8_ge (r1ValGe_pow_w11 3 hw_ge 4)))
  -- Step 4: Cube to kill `R1ValGe 3 (1/3)` → `W^9 - rK^8 * W = rK^8` (`W = w^3`), then set `Y = W^3 - rK^2 * W`!
  set W := w ^ 3
  have hW_eq : W ^ 9 - rK ^ 8 * W = rK ^ 8 := by
    have hcube0 : (w ^ 9 - sK ^ 8 * w - sK ^ 8) ^ 3 = 0 :=
      (r1ValGe_one_iff_eq_zero 3).mp (r1ValGe_mono 3 (by push_cast; norm_num) (r1ValGe_pow_w11 3 hw_lin_mod 3))
    rw [sub_pow_char, sub_pow_char, mul_pow, ← pow_mul, ← pow_mul,
      show 9 * 3 = 3 * 9 by rfl, show 8 * 3 = 3 * 8 by rfl, pow_mul, pow_mul, hsK_3] at hcube0
    exact sub_eq_zero.mp hcube0
  set Y := W ^ 3 - rK ^ 2 * W
  have hY_eq : Y ^ 3 + aK ^ 2 * Y = rK ^ 8 := by
    have hrK6 : (rK ^ 2) ^ 3 = aK ^ 2 := by rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hrK_3]
    have haK2_rK2 : aK ^ 2 * rK ^ 2 = rK ^ 8 := by rw [← hrK_3]; ring
    have hY3 : Y ^ 3 = W ^ 9 - aK ^ 2 * W ^ 3 := by
      dsimp only [Y]; rw [sub_pow_char, mul_pow, hrK6]; ring
    rw [hY3]
    calc W ^ 9 - aK ^ 2 * W ^ 3 + aK ^ 2 * Y
        = W ^ 9 - aK ^ 2 * rK ^ 2 * W := by dsimp only [Y]; ring
      _ = W ^ 9 - rK ^ 8 * W := by rw [haK2_rK2]
      _ = rK ^ 8 := hW_eq
  have hY_ge : R1ValGe 3 (8 / 27 : ℚ) Y := by
    have hW_ge : R1ValGe 3 (8 / 81 : ℚ) W :=
      r1ValGe_mono 3 (by push_cast; norm_num) (r1ValGe_pow_w11 3 hw_ge 3)
    have hrK_ge : R1ValGe 3 (1 / 9 : ℚ) rK := fun q _ hq => hrK_lead.2 q hq
    dsimp only [Y]
    exact r1ValGe_sub 3 (r1ValGe_mono 3 (by push_cast; norm_num) (r1ValGe_pow_w11 3 hW_ge 3))
      (r1ValGe_mono 3 (by push_cast; norm_num) (r1ValGe_mul 3 (r1ValGe_pow_w11 3 hrK_ge 2) hW_ge))
  -- Step 5: Multiply by `pascalPN 3 2 K ^ 9`, set `Z := pascalPN 3 2 K ^ 3 * Y`, get `Z^3 + betaR1 3 * Z = t^{8/9} * pascalPN 3 2 K`!
  set P := pascalPN 3 2 K
  have hrK_P : rK * P = t9 := asExtIter_invPow_mul_pascalPN 3 2 K
  have haK2_P6 : aK ^ 2 * P ^ 6 = betaR1 3 := by
    have h1 : (rK * P) ^ 6 = t9 ^ 6 := congrArg (· ^ 6) hrK_P
    have h2 : (rK * P) ^ 6 = aK ^ 2 * P ^ 6 := by
      rw [mul_pow, show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hrK_3]
    have h3 : t9 ^ 6 = betaR1 3 := by
      dsimp only [t9]; rw [monomR1_pow_w11]; unfold betaR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    rw [← h2, h1, h3]
  have hrK8_P8 : rK ^ 8 * P ^ 8 = t89 := by
    rw [← mul_pow, hrK_P]; dsimp only [t9, t89]; rw [monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
    norm_num; exact truncEq_refl _
  set Z := P ^ 3 * Y
  have hZ_eq : Z ^ 3 + betaR1 3 * Z = t89 * P := by
    have hmul := congrArg (· * P ^ 9) hY_eq
    have hlhs : (Y ^ 3 + aK ^ 2 * Y) * P ^ 9 = Z ^ 3 + betaR1 3 * Z := by
      dsimp only [Z]
      calc (Y ^ 3 + aK ^ 2 * Y) * P ^ 9 = (P ^ 3 * Y) ^ 3 + (aK ^ 2 * P ^ 6) * (P ^ 3 * Y) := by ring
        _ = (P ^ 3 * Y) ^ 3 + betaR1 3 * (P ^ 3 * Y) := by rw [haK2_P6]
    have hrhs : rK ^ 8 * P ^ 9 = t89 * P := by
      calc rK ^ 8 * P ^ 9 = (rK ^ 8 * P ^ 8) * P := by ring
        _ = t89 * P := by rw [hrK8_P8]
    rw [hlhs, hrhs] at hmul; exact hmul
  have hZ_ge : R1ValGe 3 (8 / 27 : ℚ) Z :=
    r1ValGe_mono 3 (by norm_num) (r1ValGe_mul 3 (r1ValGe_zero_all 3 _) hY_ge)
  -- Step 6: Alternating telescoping sum along `q_n = 1 - 1 / 3^n` (`n = 2 .. M - 1`) gives `0 = 2 ^ K` in `ZMod 3`!
  obtain ⟨L, hL⟩ := exists_inR1Layer 3 Z
  let M : ℕ := max (K + 3) (L + 2)
  have hM_ge2 : 2 ≤ M := by omega
  have hlt1_ray : ∀ n : ℕ, (1 : ℚ) - 1 / (3 : ℚ) ^ n < 1 := fun n => by
    linarith [div_pos (one_pos : (0 : ℚ) < 1) (pow_pos (by norm_num : (0 : ℚ) < 3) n)]
  have hlt1_in : ∀ n : ℕ, (1 : ℚ) / 3 - 1 / (3 : ℚ) ^ n < 1 := fun n => by
    linarith [div_pos (one_pos : (0 : ℚ) < 1) (pow_pos (by norm_num : (0 : ℚ) < 3) n)]
  obtain ⟨fZ, hfZ⟩ := Quotient.exists_rep Z
  have hfZ_in : InR1 3 fZ.1 := fZ.2
  have hZ_mk : Z = mkR1 3 fZ.1 hfZ_in := hfZ.symm
  have hZ3_c : ∀ n : ℕ, r1Coeff 3 (1 - 1 / (3 : ℚ) ^ n) (hlt1_ray n) (Z ^ 3) =
      r1Coeff 3 (1 / 3 - 1 / (3 : ℚ) ^ (n + 1)) (hlt1_in (n + 1)) Z := by
    intro n
    have hpow : Z ^ 3 = mkR1 3 (fZ.1 ^ (3 ^ 1)) (inR1_pow hfZ_in _) := by
      rw [hZ_mk, ← mkR1_pow]; rfl
    rw [hpow, r1Coeff_mkR1, hahn_coeff_pow_prime_iter_w11]
    have hq_eq : (1 - 1 / (3 : ℚ) ^ n) / ((3 : ℕ) : ℚ) ^ 1 = 1 / 3 - 1 / (3 : ℚ) ^ (n + 1) := by
      rw [pow_one, pow_succ]; push_cast; field_simp [(pow_pos (by norm_num : (0 : ℚ) < 3) n).ne']
    rw [hq_eq, hZ_mk, r1Coeff_mkR1]
  have hβZ_c : ∀ n : ℕ, 1 ≤ n →
      r1Coeff 3 (1 - 1 / (3 : ℚ) ^ n) (hlt1_ray n) (betaR1 3 * Z) =
      r1Coeff 3 (1 / 3 - 1 / (3 : ℚ) ^ n) (hlt1_in n) Z := by
    intro n _
    have hβ_mk : betaR1 3 = mkR1 3 (tQ 3 (1 - 1 / (3 : ℚ)))
        (inR1_single (by norm_num) (isZInvP_sub (isZInvP_one 3) ⟨1, 1, by simp⟩) 1) := rfl
    rw [hβ_mk, hZ_mk, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul, one_mul]
    congr 1; ring
  have htele : ∀ m : ℕ, 2 ≤ m →
      ∑ n ∈ Finset.Ico 2 m, (-1 : ZMod 3) ^ n * r1Coeff 3 (1 - 1 / (3 : ℚ) ^ n) (hlt1_ray n) (Z ^ 3 + betaR1 3 * Z) =
      (-1 : ZMod 3) ^ (m - 1) * r1Coeff 3 (1 / 3 - 1 / (3 : ℚ) ^ m) (hlt1_in m) Z +
      r1Coeff 3 (1 / 3 - 1 / (3 : ℚ) ^ 2) (hlt1_in 2) Z := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with hEq | hlt
      · have hm1 : m = 1 := by omega
        subst hm1
        simp only [Finset.Ico_self, Finset.sum_empty]
        have h29 : r1Coeff 3 (1 / 3 - 1 / (3 : ℚ) ^ 2) (hlt1_in 2) Z = 0 := hZ_ge _ (hlt1_in 2) (by norm_num)
        rw [h29]; ring
      · have hm2 : 2 ≤ m := by omega
        rw [Finset.sum_Ico_succ_top hm2, ih hm2, r1Coeff_add, hZ3_c m, hβZ_c m (by omega), mul_add]
        have hsign : (-1 : ZMod 3) ^ (m - 1) + (-1 : ZMod 3) ^ m = 0 := by
          rw [show (-1 : ZMod 3) ^ m = (-1 : ZMod 3) ^ (m - 1) * (-1) by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
          ring
        simp only [Nat.add_sub_cancel]
        have hc := congrArg (· * r1Coeff 3 (1 / 3 - 1 / (3 : ℚ) ^ m) (hlt1_in m) Z) hsign
        rw [zero_mul] at hc
        linear_combination hc
  have hZ_29 : r1Coeff 3 (1 / 3 - 1 / (3 : ℚ) ^ 2) (hlt1_in 2) Z = 0 := hZ_ge _ (hlt1_in 2) (by norm_num)
  have hZ_M : r1Coeff 3 (1 / 3 - 1 / (3 : ℚ) ^ M) (hlt1_in M) Z = 0 := by
    by_contra hne
    obtain ⟨r, hr_eq⟩ := hL _ (hlt1_in M) hne
    push_cast at hr_eq
    have hM_gt_L : L < M := by omega
    have hposM : (0 : ℚ) < (3 : ℚ) ^ M := by positivity
    have hposL : (0 : ℚ) < (3 : ℚ) ^ L := by positivity
    have hmul := congrArg (· * (3 : ℚ) ^ M) hr_eq
    have hl : (1 / 3 - 1 / (3 : ℚ) ^ M) * (3 : ℚ) ^ M = (3 : ℚ) ^ (M - 1) - 1 := by
      conv_lhs => rw [sub_mul, show M = (M - 1) + 1 by omega, pow_succ]
      field_simp [hposM.ne']
    have hr : (r : ℚ) / (3 : ℚ) ^ L * (3 : ℚ) ^ M = (r : ℚ) * (3 : ℚ) ^ (M - L) := by
      have hpow : (3 : ℚ) ^ M = (3 : ℚ) ^ L * (3 : ℚ) ^ (M - L) := by
        rw [← pow_add, Nat.add_sub_cancel' hM_gt_L.le]
      rw [hpow]; field_simp [hposL.ne']
    rw [hl, hr] at hmul
    have hnat : 3 ^ (M - 1) = r * 3 ^ (M - L) + 1 := by
      have : (3 : ℚ) ^ (M - 1) = (r : ℚ) * (3 : ℚ) ^ (M - L) + 1 := by linarith
      exact_mod_cast this
    have h3_dvd1 : 3 ∣ 1 := by
      have h1 : 3 ∣ 3 ^ (M - 1) := dvd_pow_self 3 (by omega)
      have h2 : 3 ∣ r * 3 ^ (M - L) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) r
      rw [hnat] at h1
      exact (Nat.dvd_add_right h2).mp h1
    omega
  have hlhs_zero : ∑ n ∈ Finset.Ico 2 M,
      (-1 : ZMod 3) ^ n * r1Coeff 3 (1 - 1 / (3 : ℚ) ^ n) (hlt1_ray n) (t89 * P) = 0 := by
    rw [← hZ_eq, htele M hM_ge2, hZ_M, hZ_29]; ring
  -- Evaluate the RHS `t89 * P` at `1 - 1 / 3^n`!
  have hrhs_coeff : ∀ n : ℕ, n ∈ Finset.Ico 2 M →
      r1Coeff 3 (1 - 1 / (3 : ℚ) ^ n) (hlt1_ray n) (t89 * P) =
      if n - 2 ≤ K then (-1 : ZMod 3) ^ (n - 2) * ((K.choose (n - 2) : ℕ) : ZMod 3) else 0 := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    dsimp only [t89, P]; unfold monomR1 pascalPN
    rw [← mkR1_mul, r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul, one_mul]
    unfold pascalPNH; rw [HahnSeries.coeff_sum]
    push_cast
    have hsub : (1 : ℚ) - 1 / (3 : ℚ) ^ n - 8 / 9 = ((1 : ℚ) - 1 / (3 : ℚ) ^ (n - 2)) / (3 : ℚ) ^ 2 := by
      have hpow : (3 : ℚ) ^ n = (3 : ℚ) ^ 2 * (3 : ℚ) ^ (n - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' hn2]
      rw [hpow]; field_simp [(pow_pos (by norm_num : (0 : ℚ) < 3) (n - 2)).ne']; ring
    rw [hsub]
    have hterm : ∀ j : ℕ,
        (HahnSeries.single (((1 : ℚ) - 1 / (3 : ℚ) ^ j) / (3 : ℚ) ^ 2)
          ((-1 : ZMod 3) ^ j * ((K.choose j : ℕ) : ZMod 3))).coeff (((1 : ℚ) - 1 / (3 : ℚ) ^ (n - 2)) / (3 : ℚ) ^ 2) =
        if j = n - 2 then (-1 : ZMod 3) ^ j * ((K.choose j : ℕ) : ZMod 3) else 0 := by
      intro j; rw [HahnSeries.coeff_single]
      have hiff : ((1 : ℚ) - 1 / (3 : ℚ) ^ (n - 2)) / (3 : ℚ) ^ 2 = ((1 : ℚ) - 1 / (3 : ℚ) ^ j) / (3 : ℚ) ^ 2 ↔
          j = n - 2 := by
        constructor
        · intro hEq
          have hpow_eq : (3 : ℚ) ^ (n - 2) = (3 : ℚ) ^ j := by
            have h1 : (1 : ℚ) / (3 : ℚ) ^ (n - 2) = 1 / (3 : ℚ) ^ j := by linarith
            exact inv_inj.mp (by simpa [one_div] using h1)
          have hnat : 3 ^ (n - 2) = 3 ^ j := by exact_mod_cast hpow_eq
          exact (Nat.pow_right_injective (by norm_num) hnat).symm
        · rintro rfl; rfl
      by_cases hj : j = n - 2
      · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
      · rw [ite_eq_right (fun hc => hj (hiff.mp hc)), ite_eq_right hj]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    by_cases hle : n - 2 ≤ K
    · rw [ite_eq_left hle, Finset.sum_eq_single (n - 2)]
      · simp
      · intro j _ hne; rw [ite_eq_right hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    · rw [ite_eq_right hle]; apply Finset.sum_eq_zero; intro j hj
      have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl fun n hn => by rw [hrhs_coeff n hn]] at hlhs_zero
  -- Now simplify `∑ n ∈ Ico 2 M, (-1)^n * (if n - 2 ≤ K then (-1)^(n-2) * C(K, n-2) else 0)` to `(1 + 1)^K = 2^K`!
  have hsum_val : ∑ n ∈ Finset.Ico 2 M,
      (-1 : ZMod 3) ^ n * (if n - 2 ≤ K then (-1 : ZMod 3) ^ (n - 2) * ((K.choose (n - 2) : ℕ) : ZMod 3) else 0) =
      (2 : ZMod 3) ^ K := by
    have hsplit : Finset.Ico 2 M = Finset.Ico 2 (K + 3) ∪ Finset.Ico (K + 3) M :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico 2 (K + 3)) (Finset.Ico (K + 3) M) :=
      Finset.Ico_disjoint_Ico_consecutive 2 (K + 3) M
    rw [hsplit, Finset.sum_union hdisj]
    have htail0 : ∑ n ∈ Finset.Ico (K + 3) M,
        (-1 : ZMod 3) ^ n * (if n - 2 ≤ K then (-1 : ZMod 3) ^ (n - 2) * ((K.choose (n - 2) : ℕ) : ZMod 3) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro n hn
      have hge : K + 3 ≤ n := (Finset.mem_Ico.mp hn).1
      rw [ite_eq_right (by omega), mul_zero]
    rw [htail0, add_zero, Finset.sum_Ico_eq_sum_range]
    have hK : K + 3 - 2 = K + 1 := by omega
    rw [hK]
    have hterm_eq : ∀ j ∈ Finset.range (K + 1),
        (-1 : ZMod 3) ^ (2 + j) * (if 2 + j - 2 ≤ K then (-1 : ZMod 3) ^ (2 + j - 2) * ((K.choose (2 + j - 2) : ℕ) : ZMod 3) else 0) =
        ((K.choose j : ℕ) : ZMod 3) := by
      intro j hj
      have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : 2 + j - 2 = j := by omega
      rw [hsub, ite_eq_left hj_le, ← mul_assoc]
      have hsign : (-1 : ZMod 3) ^ (2 + j) * (-1 : ZMod 3) ^ j = 1 := by
        rw [pow_add]
        have h1 : (-1 : ZMod 3) ^ 2 = 1 := by decide
        have h2 : (-1 : ZMod 3) ^ j * (-1 : ZMod 3) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        rw [h1, one_mul, h2]
      rw [hsign, one_mul]
    rw [Finset.sum_congr rfl hterm_eq]
    have hbinom := add_pow (1 : ZMod 3) 1 K
    simpa only [one_pow, one_mul, mul_one, show (1 : ZMod 3) + 1 = 2 by rfl] using hbinom.symm
  rw [hsum_val] at hlhs_zero
  exact pow_ne_zero K (by decide : (2 : ZMod 3) ≠ 0) hlhs_zero

end Section3NonlinearAndP3

/-! ## Section 4: All-Prime Infinite Vertical `p^N`-Root Tower Match, Arbitrary-`α` `H_α + I_∞ = R*`, Square-Zero `R* / I_∞` Frobenius Self-Similarity, & Non-Isomorphism vs. Ultrapower Realization -/

section Section4AllPrimeTowerAndStructure

private theorem topEndRCrit_dvd_toRCrit_iff_w11 (p n K : ℕ) [Fact p.Prime] (u : R1Quot p) :
    topEndRCrit p (n + 1) ∣ toRCrit p K u ↔ R1ValGe p (1 - (1 : ℚ) / (p : ℚ) ^ (n + 1)) u := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlt1 : 1 - (1 : ℚ) / (p : ℚ) ^ (n + 1) < 1 := by
    linarith [div_pos one_pos (pow_pos hp_pos (n + 1))]
  have hlead0 : HasLeadingVal p (1 - 1 / (p : ℚ) ^ (n + 1)) hlt1 (topEndR1 p (n + 1)) :=
    ⟨by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
     fun r hr => by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
  have hleadK : HasLeadingVal p (1 - 1 / (p : ℚ) ^ (n + 1)) hlt1 (asExtIter p K (topEndR1 p (n + 1))) := by
    induction K with
    | zero => simpa [asExtIter_zero] using hlead0
    | succ K ih => rw [asExtIter_succ]; exact (asExtEmbed_preserves_leadingVal p _).mpr ih
  have hlift : topEndRCrit p (n + 1) = toRCrit p K (asExtIter p K (topEndR1 p (n + 1))) := by
    change mkRCrit p 0 (topEndR1 p (n + 1)) = mkRCrit p K (asExtIter p K (topEndR1 p (n + 1)))
    rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
  rw [hlift, toRCrit_preserves_dvd, R1_dvd_iff_valGe]
  constructor
  · intro h; exact h.2 _ hlt1 hleadK
  · intro h
    refine ⟨fun h0 => (hleadK.1 (h0 ▸ r1Coeff_zero p _ hlt1)).elim, fun b hb1 hblead => ?_⟩
    rw [leadingVal_unique p hblead hleadK]; exact h

private theorem diagRCritUltra_dvd_iff_w11 (p : ℕ) [Fact p.Prime] (a : RCrit p) (f : ℕ → RCrit p) :
    diagRCritUltra p a ∣ (f : RCritUltra p) ↔ ∀ᶠ k in (omegaUltra : Filter ℕ), a ∣ f k := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Filter.Germ.inductionOn with
    | h g => exact (Filter.Germ.coe_eq.mp hq).mono fun k hk => ⟨g k, hk⟩
  · intro hev
    classical
    let g : ℕ → RCrit p := fun k => if h : a ∣ f k then Classical.choose h else 0
    refine ⟨(g : RCritUltra p), Filter.Germ.coe_eq.mpr (hev.mono fun k hk => ?_)⟩
    change f k = a * g k
    dsimp only [g]; rw [dite_eq_left hk]; exact Classical.choose_spec hk

private theorem diagUltra_dvd_iff_w11 (p : ℕ) [Fact p.Prime] (a : R1Quot p) (f : ℕ → R1Quot p) :
    diagUltra p a ∣ (f : R1Ultra p) ↔ ∀ᶠ k in (omegaUltra : Filter ℕ), a ∣ f k := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Filter.Germ.inductionOn with
    | h g => exact (Filter.Germ.coe_eq.mp hq).mono fun k hk => ⟨g k, hk⟩
  · intro hev
    classical
    let g : ℕ → R1Quot p := fun k => if h : a ∣ f k then Classical.choose h else 0
    refine ⟨(g : R1Ultra p), Filter.Germ.coe_eq.mpr (hev.mono fun k hk => ?_)⟩
    change f k = a * g k
    dsimp only [g]; rw [dite_eq_left hk]; exact Classical.choose_spec hk

private theorem topEndR1_dvd_iff_w11 (p n : ℕ) [Fact p.Prime] (u : R1Quot p) :
    topEndR1 p (n + 1) ∣ u ↔ R1ValGe p (1 - (1 : ℚ) / (p : ℚ) ^ (n + 1)) u := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlt1 : 1 - (1 : ℚ) / (p : ℚ) ^ (n + 1) < 1 := by
    linarith [div_pos one_pos (pow_pos hp_pos (n + 1))]
  have hlead : HasLeadingVal p (1 - 1 / (p : ℚ) ^ (n + 1)) hlt1 (topEndR1 p (n + 1)) :=
    ⟨by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
     fun r hr => by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
  rw [R1_dvd_iff_valGe]
  constructor
  · intro h; exact h.2 _ hlt1 hlead
  · intro h
    refine ⟨fun h0 => (hlead.1 (h0 ▸ r1Coeff_zero p _ hlt1)).elim, fun b hb1 hblead => ?_⟩
    rw [leadingVal_unique p hblead hlead]; exact h

/-- **THEOREM 4A (All-Prime, All-`N ≥ 1` Layer-1 Splitting of `toRCrit p 0 (t^{1/p^N})`):**
For EVERY prime `p ≥ 2` and EVERY `N ≥ 1`, `z₀ = toRCrit p 1 ((pascalPN p N 1)⁻¹)` satisfies
`z₀ ^ p - (toRCrit p 0 (t^{1/p^N})) ^ (p - 1) * z₀ = 1` in `RCrit p`! -/
theorem RCrit_tInvPN_layer1_split (p N : ℕ) [Fact p.Prime] (_hN : 1 ≤ N) :
    ∃ z₀ : RCrit p,
      z₀ ^ p -
        (toRCrit p 0 (monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w11 p N))) ^ (p - 1) * z₀ = 1 := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_lt.le
  let tN : R1Quot p := monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w11 p N)
  have hlift : toRCrit p 0 tN = toRCrit p 1 (asExtEmbed p tN) := by
    change mkRCrit p 0 tN = mkRCrit p 1 (asExtEmbed p tN)
    rw [mkRCrit_eq_iff]; exact ⟨1, Nat.zero_le 1, le_rfl, by simp [asExtIter_succ, asExtIter_zero]⟩
  have hP_mul : asExtEmbed p tN * pascalPN p N 1 = tN := by
    have h := asExtIter_invPow_mul_pascalPN p N 1
    rwa [asExtIter_succ, asExtIter_zero] at h
  have hw_nn : 0 ≤ ((1 : ℚ) - 1 / (p : ℚ)) / (p : ℚ) ^ N := by
    have h1p : (1 : ℚ) / (p : ℚ) ≤ 1 := (div_le_one hp_pos).mpr hp1
    positivity
  have hw_zp : IsZInvP p (((1 : ℚ) - 1 / (p : ℚ)) / (p : ℚ) ^ N) :=
    isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) N
  let w : R1Quot p := monomR1 p (((1 : ℚ) - 1 / (p : ℚ)) / (p : ℚ) ^ N) hw_nn hw_zp
  have hP_eq : pascalPN p N 1 = 1 - w := by
    have h1_mk : (1 : R1Quot p) = mkScalar p 1 := (mkScalar_one (p := p)).symm
    rw [h1_mk]; unfold pascalPN mkScalar w monomR1
    rw [mkR1_sub_w11, mkR1_eq_iff]; intro q _
    unfold pascalPNH
    rw [Finset.sum_range_succ, Finset.sum_range_one, HahnSeries.coeff_add, HahnSeries.coeff_sub]
    have h0 : HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ 0) / (p : ℚ) ^ N)
        ((-1 : ZMod p) ^ 0 * ((Nat.choose 1 0 : ℕ) : ZMod p)) = HahnSeries.single 0 1 := by
      congr 1; · norm_num
      · simp
    have h1 : HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ 1) / (p : ℚ) ^ N)
        ((-1 : ZMod p) ^ 1 * ((Nat.choose 1 1 : ℕ) : ZMod p)) =
        -tQ p (((1 : ℚ) - 1 / (p : ℚ)) / (p : ℚ) ^ N) := by
      unfold tQ; rw [← HahnSeries.single_neg]; congr 1
      · rw [pow_one]
      · simp
    rw [h0, h1, HahnSeries.coeff_neg]; ring
  have hw_pow : w ^ p = tN ^ (p - 1) := by
    dsimp only [w, tN]; rw [monomR1_pow_w11, monomR1_pow_w11]; unfold monomR1; rw [mkR1_eq_iff]
    have hexp : (p : ℚ) * (((1 : ℚ) - 1 / (p : ℚ)) / (p : ℚ) ^ N) =
        ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) := by
      rw [Nat.cast_sub hp_prime.pos, Nat.cast_one]; field_simp [hp_pos.ne']
    rw [hexp]; exact truncEq_refl _
  have hP_pow : pascalPN p N 1 ^ p = 1 - tN ^ (p - 1) := by
    rw [hP_eq, sub_pow_char, one_pow, hw_pow]
  let u : (R1Quot p)ˣ := (pascalPN_isUnit p N 1).unit
  let z₀ : R1Quot p := (u⁻¹ : (R1Quot p)ˣ).val
  have hz_inv : z₀ * pascalPN p N 1 = 1 := Units.inv_mul u
  have hphi : asExtEmbed p tN = tN * z₀ := by
    have hm := congrArg (· * z₀) hP_mul
    rwa [mul_assoc, mul_comm (pascalPN p N 1), hz_inv, mul_one] at hm
  refine ⟨toRCrit p 1 z₀, ?_⟩
  rw [hlift, ← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_one (toRCrit p 1)]
  congr 1
  calc z₀ ^ p - (asExtEmbed p tN) ^ (p - 1) * z₀
      = z₀ ^ p - (tN * z₀) ^ (p - 1) * z₀ := by rw [hphi]
    _ = z₀ ^ p - tN ^ (p - 1) * (z₀ ^ (p - 1) * z₀) := by rw [mul_pow]; ring
    _ = z₀ ^ p - tN ^ (p - 1) * z₀ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp_prime.pos]
    _ = (1 - tN ^ (p - 1)) * z₀ ^ p := by ring
    _ = pascalPN p N 1 ^ p * z₀ ^ p := by rw [hP_pow]
    _ = (pascalPN p N 1 * z₀) ^ p := by rw [← mul_pow]
    _ = 1 ^ p := by rw [mul_comm, hz_inv]
    _ = 1 := one_pow p

/-- Helper: exact evaluation of `(psiMap p m (t^{1/p}))^(p-1) - (t^{1/p})^(p-1)` as
`- monomR1 p (1 - psiQ p m / p^(m+4))` for every prime `p ≥ 2` and every `m : ℕ`. -/
private theorem psiMap_tInvP_pow_pred_sub (p m : ℕ) [Fact p.Prime] :
    psiMap p m (tInvPR1 p) ^ (p - 1) - tInvPR1 p ^ (p - 1) =
    -monomR1 p (1 - (psiQ p m : ℚ) / (p : ℚ) ^ (m + 4))
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have h2q : (2 : ℚ) * (psiQ p m : ℚ) ≤ (p : ℚ) ^ (m + 3) := by exact_mod_cast psiQ_two_mul_le_pow p m
        have hle : (psiQ p m : ℚ) ≤ (p : ℚ) ^ (m + 4) := by
          rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
          nlinarith
        have hdiv : (psiQ p m : ℚ) / (p : ℚ) ^ (m + 4) ≤ 1 := (div_le_one (pow_pos hp_pos _)).mpr hle
        linarith)
      (isZInvP_sub (isZInvP_one p) ⟨psiQ p m, m + 4, by simp⟩) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  let e : R1Quot p := monomR1 p (psiEpsExp p m / (p : ℚ) ^ 1)
    (by have := (psiEpsExp_pos p m).le; positivity)
    (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1)
  have hpsi : psiMap p m (tInvPR1 p) = tInvPR1 p * (1 + e) := by
    unfold tInvPR1; rw [psiMap_inv_pow, psiGen]
  have hβ : tInvPR1 p ^ (p - 1) = betaR1 p := tInvPR1_pow_pred_eq_betaR1 p
  have hβ_ge : R1ValGe p (1 - 1 / (p : ℚ)) (betaR1 p) := by
    intro q _ hq; unfold betaR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]
  have he_ge : R1ValGe p (1 / (2 * (p : ℚ))) e := by
    have h1 := r1ValGe_of_monom_w11 p (psiEpsExp p m / (p : ℚ) ^ 1)
      (by have := (psiEpsExp_pos p m).le; positivity) (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1)
    have hhalf := psiEpsExp_ge_half p m
    have hle : 1 / (2 * (p : ℚ)) ≤ psiEpsExp p m / (p : ℚ) ^ 1 := by
      rw [pow_one, div_le_div_iff₀ (by positivity) hp_pos]; nlinarith
    exact r1ValGe_mono p hle h1
  have hmul_eq : betaR1 p * ((1 + e) ^ (p - 1) - 1) = -(betaR1 p * e) := by
    have hexp : (1 + e) ^ (p - 1) = ∑ k ∈ Finset.range p, e ^ k * ((Nat.choose (p - 1) k : ℕ) : R1Quot p) := by
      rw [add_comm, add_pow, Nat.sub_add_cancel hp_prime.pos]
      apply Finset.sum_congr rfl; intro k _; rw [one_pow, mul_one]
    rw [hexp, mul_sub, mul_one, Finset.mul_sum]
    have h0m : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_prime.pos
    rw [← Finset.add_sum_erase _ _ h0m, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_one,
      add_sub_cancel_left]
    rw [Finset.sum_eq_single 1]
    · rw [pow_one, Nat.choose_one_right]
      have hpm1 : ((p - 1 : ℕ) : R1Quot p) = -1 := by
        have hp0 : (p : R1Quot p) = 0 := CharP.cast_eq_zero (R1Quot p) p
        have hadd : ((p - 1 : ℕ) : R1Quot p) + 1 = (p : R1Quot p) := by
          calc ((p - 1 : ℕ) : R1Quot p) + 1 = ((p - 1 + 1 : ℕ) : R1Quot p) := by rw [Nat.cast_add, Nat.cast_one]
            _ = (p : R1Quot p) := by rw [Nat.sub_add_cancel hp_prime.pos]
        exact eq_neg_of_add_eq_zero_left (hadd.trans hp0)
      rw [hpm1]; ring
    · intro k hk hk1
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hβek : betaR1 p * e ^ k = 0 := by
        apply (r1ValGe_one_iff_eq_zero p).mp
        have hk2q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
        have hge : (1 : ℚ) ≤ (1 - 1 / (p : ℚ)) + (k : ℚ) * (1 / (2 * (p : ℚ))) := by
          have : 1 / (p : ℚ) ≤ (k : ℚ) * (1 / (2 * (p : ℚ))) := by
            have h1 : (2 : ℚ) * (1 / (2 * (p : ℚ))) = 1 / (p : ℚ) := by field_simp [hp_pos.ne']
            nlinarith [div_pos one_pos (show (0 : ℚ) < 2 * (p : ℚ) by positivity)]
          linarith
        exact r1ValGe_mono p hge (r1ValGe_mul p hβ_ge (r1ValGe_pow_w11 p he_ge k))
      calc betaR1 p * (e ^ k * ((Nat.choose (p - 1) k : ℕ) : R1Quot p))
          = (betaR1 p * e ^ k) * ((Nat.choose (p - 1) k : ℕ) : R1Quot p) := by ring
        _ = 0 := by rw [hβek, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr hp_prime.one_lt⟩) hnot
  have hβe : betaR1 p * e =
      monomR1 p (1 - (psiQ p m : ℚ) / (p : ℚ) ^ (m + 4))
        (by
          have h2q : (2 : ℚ) * (psiQ p m : ℚ) ≤ (p : ℚ) ^ (m + 3) := by exact_mod_cast psiQ_two_mul_le_pow p m
          have hle : (psiQ p m : ℚ) ≤ (p : ℚ) ^ (m + 4) := by
            rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
            nlinarith
          linarith [(div_le_one (pow_pos hp_pos _)).mpr hle])
        (isZInvP_sub (isZInvP_one p) ⟨psiQ p m, m + 4, by simp⟩) := by
    dsimp only [e]; unfold betaR1 monomR1; rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
    have hexp : 1 - 1 / (p : ℚ) + psiEpsExp p m / (p : ℚ) ^ 1 = 1 - (psiQ p m : ℚ) / (p : ℚ) ^ (m + 4) := by
      unfold psiEpsExp; rw [pow_one, show m + 4 = (m + 3) + 1 by omega, pow_succ]
      field_simp [hp_pos.ne', (pow_pos hp_pos (m + 3)).ne']; ring
    rw [hexp]; exact truncEq_refl _
  rw [hpsi, mul_pow, hβ, ← mul_sub_one, hmul_eq, hβe]

/-- **THEOREM 4B (All-Prime `psiUltra p` Infinitesimal `(p-1)`-th Power Law & Sharp `p = 2` vs. Odd-`p` Dichotomy):**
Exact mirror image inside `RCritUltra p` of `W10R1MultiOpCRT`'s `rcritToUltraPow_tInvP_pow_pred_sub_mem_IInf`
and `rcritToUltraPow_tInvP_sub_IInf_dichotomy`!
1. For EVERY prime `p ≥ 2`:
   `(psiUltra p (tInvPR1 p)) ^ (p - 1) - (diagRCritUltra p (toRCrit p 0 (tInvPR1 p))) ^ (p - 1) ∈ IInfRCritUltra p \ {0}`;
2. At `p = 2`: `psiUltra 2 (tInvPR1 2) - diagRCritUltra 2 (toRCrit 2 0 (tInvPR1 2)) ∈ IInfRCritUltra 2`;
3. For EVERY odd prime `p ≥ 3`: `psiUltra p (tInvPR1 p) - diagRCritUltra p (toRCrit p 0 (tInvPR1 p)) ∉ IInfRCritUltra p`! -/
theorem psiUltra_tInvP_pow_pred_and_IInf_dichotomy :
    (∀ (p : ℕ) [Fact p.Prime],
      psiUltra p (tInvPR1 p) ^ (p - 1) - diagRCritUltra p (toRCrit p 0 (tInvPR1 p)) ^ (p - 1) ∈ IInfRCritUltra p ∧
      psiUltra p (tInvPR1 p) ^ (p - 1) - diagRCritUltra p (toRCrit p 0 (tInvPR1 p)) ^ (p - 1) ≠ 0) ∧
    (have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩;
      psiUltra 2 (tInvPR1 2) - diagRCritUltra 2 (toRCrit 2 0 (tInvPR1 2)) ∈ IInfRCritUltra 2) ∧
    (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      psiUltra p (tInvPR1 p) - diagRCritUltra p (toRCrit p 0 (tInvPR1 p)) ∉ IInfRCritUltra p) := by
  have hpow_law : ∀ (p : ℕ) [Fact p.Prime],
      psiUltra p (tInvPR1 p) ^ (p - 1) - diagRCritUltra p (toRCrit p 0 (tInvPR1 p)) ^ (p - 1) ∈ IInfRCritUltra p ∧
      psiUltra p (tInvPR1 p) ^ (p - 1) - diagRCritUltra p (toRCrit p 0 (tInvPR1 p)) ^ (p - 1) ≠ 0 := by
    intro p _
    have hp_prime : p.Prime := Fact.out
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hdiff_germ : psiUltra p (tInvPR1 p) ^ (p - 1) - diagRCritUltra p (toRCrit p 0 (tInvPR1 p)) ^ (p - 1) =
        ((fun m : ℕ => toRCrit p 0 (psiMap p m (tInvPR1 p) ^ (p - 1) - tInvPR1 p ^ (p - 1))) : RCritUltra p) := by
      change ((fun m : ℕ => toRCrit p 0 (psiMap p m (tInvPR1 p))) : RCritUltra p) ^ (p - 1) -
          ((fun _ : ℕ => toRCrit p 0 (tInvPR1 p)) : RCritUltra p) ^ (p - 1) = _
      rw [germ_coe_pow_w11, germ_coe_pow_w11]
      apply Filter.Germ.coe_eq.mpr; filter_upwards with m; simp
    constructor
    · intro n
      rw [hdiff_germ, diagRCritUltra_dvd_iff_w11]
      refine (eventually_ge_omegaUltra (2 * n + 3)).mono fun m hm => ?_
      rw [topEndRCrit_dvd_toRCrit_iff_w11, psiMap_tInvP_pow_pred_sub]
      rw [← zero_sub]
      apply r1ValGe_sub p (r1ValGe_zero p _)
      have hbound : psiQ p m * p ^ (n + 1) ≤ p ^ (m + 4) := by
        let k := m - (n + 1)
        have hmk : m = k + n + 1 := by omega
        have hk_ge : n + 2 ≤ k := by omega
        have hlt2 : k + n + 2 < 2 ^ (k + 1) := by
          have h1 : k < 2 ^ k := Nat.lt_two_pow_self
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
          omega
        have hltp : k + n + 2 < p ^ (k + 1) := lt_of_lt_of_le hlt2 (Nat.pow_le_pow_left hp2 (k + 1))
        have hq_le : psiQ p m ≤ p ^ (k + 2) := by
          unfold psiQ
          have hm1 : m + 1 = k + n + 2 := by omega
          rw [hm1, pow_succ, mul_comm (p ^ (k + 1)) p]
          have : p * (k + n + 2) + 1 ≤ p * (p ^ (k + 1)) := by
            have hle : k + n + 2 + 1 ≤ p ^ (k + 1) := hltp
            have hmul : p * (k + n + 2 + 1) ≤ p * p ^ (k + 1) := Nat.mul_le_mul_left p hle
            linarith
          exact this
        have hpow_split : p ^ (m + 4) = p ^ (k + 4) * p ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_split]
        exact Nat.mul_le_mul_right _ (le_trans hq_le (Nat.pow_le_pow_right hp_prime.pos (by omega)))
      have hq_le_q : (psiQ p m : ℚ) / (p : ℚ) ^ (m + 4) ≤ 1 / (p : ℚ) ^ (n + 1) := by
        rw [div_le_div_iff₀ (pow_pos hp_pos (m + 4)) (pow_pos hp_pos (n + 1)), one_mul]
        exact_mod_cast hbound
      exact r1ValGe_mono p (by linarith) (r1ValGe_of_monom_w11 p _ _ _)
    · intro h0
      rw [hdiff_germ] at h0
      obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp h0).exists
      have hr0 : psiMap p m (tInvPR1 p) ^ (p - 1) - tInvPR1 p ^ (p - 1) = 0 :=
        toRCrit_injective p 0 (by rw [map_zero]; exact hm)
      rw [psiMap_tInvP_pow_pred_sub, neg_eq_zero] at hr0
      have hq_pos : (0 : ℚ) < (psiQ p m : ℚ) := by
        have := psiQ_ge_three p m; exact_mod_cast (by omega : 0 < psiQ p m)
      have hlt1 : 1 - (psiQ p m : ℚ) / (p : ℚ) ^ (m + 4) < 1 := by
        linarith [div_pos hq_pos (pow_pos hp_pos (m + 4))]
      have hc := congrArg (r1Coeff p (1 - (psiQ p m : ℚ) / (p : ℚ) ^ (m + 4)) hlt1) hr0
      rw [r1Coeff_zero] at hc; unfold monomR1 at hc
      rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
      exact one_ne_zero hc
  refine ⟨hpow_law, ?_, ?_⟩
  · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa [pow_one] using (hpow_law 2).1
  · intro p _ hp3 hmem
    have hp_prime : p.Prime := Fact.out
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
    have hp3q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    have hdiff_germ : psiUltra p (tInvPR1 p) - diagRCritUltra p (toRCrit p 0 (tInvPR1 p)) =
        ((fun m => toRCrit p 0 (psiMap p m (tInvPR1 p) - tInvPR1 p)) : RCritUltra p) := by
      apply Filter.Germ.coe_eq.mpr; filter_upwards with m; simp
    have hdvd0 := hmem 0
    rw [hdiff_germ, diagRCritUltra_dvd_iff_w11] at hdvd0
    obtain ⟨m, hm⟩ := hdvd0.exists
    rw [topEndRCrit_dvd_toRCrit_iff_w11] at hm
    have hdiff_eq : psiMap p m (tInvPR1 p) - tInvPR1 p =
        monomR1 p (1 / (p : ℚ) + psiEpsExp p m / (p : ℚ))
          (by have := (psiEpsExp_pos p m).le; positivity)
          (isZInvP_add ⟨1, 1, by simp⟩ (by simpa [pow_one] using isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1)) := by
      have h1 : psiMap p m (tInvPR1 p) - tInvPR1 p =
          tInvPR1 p * monomR1 p (psiEpsExp p m / (p : ℚ) ^ 1)
            (by have := (psiEpsExp_pos p m).le; positivity)
            (isZInvP_div_pow_p (psiEpsExp_isZInvP p m) 1) := by
        unfold tInvPR1; rw [psiMap_inv_pow, psiGen]; ring
      rw [h1]; unfold tInvPR1 monomR1; rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul, pow_one]
      exact truncEq_refl _
    have hq_lt : 1 / (p : ℚ) + psiEpsExp p m / (p : ℚ) < 1 - 1 / (p : ℚ) ^ 1 := by
      rw [pow_one]
      have he1 : psiEpsExp p m / (p : ℚ) < 1 / (p : ℚ) := div_lt_div_of_pos_right (psiEpsExp_lt_one p m) hp_pos
      have h3p : (3 : ℚ) / (p : ℚ) ≤ 1 := (div_le_one hp_pos).mpr hp3q
      linarith [show (1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) + 1 / (p : ℚ) = 3 / (p : ℚ) by ring]
    have hq_lt1 : 1 / (p : ℚ) + psiEpsExp p m / (p : ℚ) < 1 := by
      linarith [div_pos one_pos (pow_pos hp_pos 1)]
    have hc0 := hm _ hq_lt1 hq_lt
    rw [hdiff_eq] at hc0; unfold monomR1 at hc0
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc0
    exact one_ne_zero hc0

/-- **HEADLINE THEOREM 4C (All-Prime Infinite Vertical `p^N`-Root Tower Match Between `RCritUltra p` and `R1Ultra p`):**
Generalizes Wave 10's `p = 2` vertical tower match to **EVERY prime `p ≥ 2`**, matching the infinite
vertical `p^N`-root pair `(uN, tN)` inside `R1Ultra p` (`rcritToUltraPow p`, `diagUltra p`) with the
exact mirror pair `(aN, bN)` inside `RCritUltra p` (`diagRCritUltra p`, `psiUltra p`) across ALL SIX
invariants simultaneously:
1. Exact vertical `p`-th root tower `(x (N + 1))^p = x N` for all `N ≥ 1` on all 4 sequences;
2. `N = 1`: both `IsInvPElem p`, first split (`∃ z, z^p - x^(p-1) z = 1`), second nonsplit;
3. All-prime `(p - 1)`-th power `I_∞ \ {0}` separation in BOTH ultrapowers;
4. Sharp `p = 2` vs. odd-`p` `I_∞` dichotomy (`x 1 - y 1 ∈ I_∞ ↔ p = 2`) in BOTH ultrapowers;
5. All-`n ≥ 2` `TameEnPred p n` failure on ALL FOUR `N = 1` elements in BOTH ultrapowers;
6. All-prime, ALL-`N ≥ 1` Layer-1 splitting (`∃ z₀, z₀^p - (x N)^(p-1) z₀ = 1`) in BOTH ultrapowers! -/
theorem RCritUltra_R1Ultra_vertical_tower_match_all_prime (p : ℕ) [Fact p.Prime] :
    ∃ (uN tN : ℕ → R1Ultra p) (aN bN : ℕ → RCritUltra p),
      -- (1) Exact vertical `p`-th root towers for all `N ≥ 1`
      (∀ N : ℕ, 1 ≤ N → uN (N + 1) ^ p = uN N ∧ tN (N + 1) ^ p = tN N ∧
        aN (N + 1) ^ p = aN N ∧ bN (N + 1) ^ p = bN N) ∧
      -- (2) `N = 1`: `IsInvPElem p`, first split, second non-split in BOTH ultrapowers
      (IsInvPElem p (R1Ultra p) (uN 1) ∧ IsInvPElem p (R1Ultra p) (tN 1) ∧
        (∃ z : R1Ultra p, z ^ p - (uN 1) ^ (p - 1) * z = 1) ∧
        (¬ ∃ z : R1Ultra p, z ^ p - (tN 1) ^ (p - 1) * z = 1)) ∧
      (IsInvPElem p (RCritUltra p) (aN 1) ∧ IsInvPElem p (RCritUltra p) (bN 1) ∧
        (∃ z : RCritUltra p, z ^ p - (aN 1) ^ (p - 1) * z = 1) ∧
        (¬ ∃ z : RCritUltra p, z ^ p - (bN 1) ^ (p - 1) * z = 1)) ∧
      -- (3) All-prime `(p - 1)`-th power `I_∞ \ {0}` law in BOTH ultrapowers
      ((uN 1 ^ (p - 1) - tN 1 ^ (p - 1) ∈ IInfUltra p ∧ uN 1 ^ (p - 1) - tN 1 ^ (p - 1) ≠ 0) ∧
       (bN 1 ^ (p - 1) - aN 1 ^ (p - 1) ∈ IInfRCritUltra p ∧ bN 1 ^ (p - 1) - aN 1 ^ (p - 1) ≠ 0)) ∧
      -- (4) Sharp `p = 2` vs. odd-`p` `I_∞` dichotomy in BOTH ultrapowers
      ((uN 1 - tN 1 ∈ IInfUltra p ↔ p = 2) ∧ (bN 1 - aN 1 ∈ IInfRCritUltra p ↔ p = 2)) ∧
      -- (5) All-`n ≥ 2` `TameEnPred` failure on all 4 `N = 1` elements
      (∀ n : ℕ, 2 ≤ n →
        ¬ TameEnPred p n (R1Ultra p) (uN 1) ∧ ¬ TameEnPred p n (R1Ultra p) (tN 1) ∧
        ¬ TameEnPred p n (RCritUltra p) (aN 1) ∧ ¬ TameEnPred p n (RCritUltra p) (bN 1)) ∧
      -- (6) All-prime, all-`N ≥ 1` Layer-1 splitting in BOTH ultrapowers
      (∀ N : ℕ, 1 ≤ N →
        (∃ z₀ : R1Ultra p, z₀ ^ p - (uN N) ^ (p - 1) * z₀ = 1) ∧
        (∃ z₀ : RCritUltra p, z₀ ^ p - (aN N) ^ (p - 1) * z₀ = 1)) := by
  have hp_prime : p.Prime := Fact.out
  let tPow : ℕ → R1Quot p := fun N =>
    monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w11 p N)
  have htPow1 : tPow 1 = tInvPR1 p := rfl
  have htPow_step : ∀ N : ℕ, tPow (N + 1) ^ p = tPow N := fun N => monomR1_inv_pow_succ_pow p N
  let uN : ℕ → R1Ultra p := fun N => rcritToUltraPow p (toRCrit p 0 (tPow N))
  let tN : ℕ → R1Ultra p := fun N => diagUltra p (tPow N)
  let aN : ℕ → RCritUltra p := fun N => diagRCritUltra p (toRCrit p 0 (tPow N))
  let bN : ℕ → RCritUltra p := fun N => psiUltra p (tPow N)
  have hu1_split_RCrit : ∃ z : RCrit p, z ^ p - (toRCrit p 0 (tInvPR1 p)) ^ (p - 1) * z = 1 :=
    RCrit_tInvPN_layer1_split p 1 le_rfl
  refine ⟨uN, tN, aN, bN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N _
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [uN]; rw [← map_pow, ← map_pow, htPow_step]
    · dsimp only [tN]; rw [← map_pow, htPow_step]
    · dsimp only [aN]; rw [← map_pow, ← map_pow, htPow_step]
    · dsimp only [bN]; rw [← map_pow, htPow_step]
  · -- (2a) `R1Ultra p` at `N = 1`
    have hu1_inv : IsInvPElem p (R1Ultra p) (uN 1) := by
      dsimp only [uN]; rw [htPow1]
      have h := rcritToUltraPow_preserves_LWildQF p (m := 1) (.inH (.X 0) (.C 0)) ![toRCrit p 0 (tInvPR1 p)]
      have h0 : LWildQF.eval (RCrit p) ![toRCrit p 0 (tInvPR1 p)] (LWildQF.inH (p := p) (.X 0) (.C 0)) := by
        simp only [LWildQF.eval, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, Matrix.cons_val_zero]
        exact ⟨toRCrit0_isInvPElem_w11 p (tInvPR1_isInvPElem p), ⟨0, by simp [zero_pow hp_prime.ne_zero]⟩⟩
      have h1 := (h.mpr h0).1
      simpa only [MvPolynomial.eval₂_X, Function.comp_apply, Matrix.cons_val_zero] using h1
    have ht1_inv : IsInvPElem p (R1Ultra p) (tN 1) := by
      dsimp only [tN]; rw [htPow1]
      exact (isInvPElem_germ_iff p (fun _ : ℕ => tInvPR1 p)).mpr (Filter.Eventually.of_forall fun _ => tInvPR1_isInvPElem p)
    have hu1_split : ∃ z : R1Ultra p, z ^ p - (uN 1) ^ (p - 1) * z = 1 := by
      obtain ⟨z, hz⟩ := hu1_split_RCrit
      refine ⟨rcritToUltraPow p z, ?_⟩
      dsimp only [uN]; rw [htPow1, ← map_pow, ← map_pow, ← map_mul, ← map_sub, hz, map_one]
    have ht1_ns : ¬ ∃ z : R1Ultra p, z ^ p - (tN 1) ^ (p - 1) * z = 1 := by
      rintro ⟨z, hz⟩
      induction z using Filter.Germ.inductionOn with
      | h fz =>
        dsimp only [tN] at hz; rw [htPow1] at hz
        have hl : ((fz : R1Ultra p) ^ p - (diagUltra p (tInvPR1 p)) ^ (p - 1) * (fz : R1Ultra p)) =
            ((fun k : ℕ => (fz k) ^ p - tInvPR1 p ^ (p - 1) * fz k) : R1Ultra p) := by
          change _ - ((fun _ : ℕ => tInvPR1 p) : R1Ultra p) ^ (p - 1) * _ = _
          rw [germ_coe_pow_w11, germ_coe_pow_w11]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rfl
        rw [hl] at hz
        obtain ⟨k, hk⟩ := (Filter.Germ.coe_eq.mp hz).exists
        rw [tInvPR1_pow_pred_eq_betaR1] at hk
        exact (asExtEmbed_kills_crit_AS p).1 ⟨fz k, hk⟩
    exact ⟨hu1_inv, ht1_inv, hu1_split, ht1_ns⟩
  · -- (2b) `RCritUltra p` at `N = 1`
    have ha1_inv : IsInvPElem p (RCritUltra p) (aN 1) := by
      dsimp only [aN]; rw [htPow1]
      exact (isInvPElem_germ_iff p (fun _ : ℕ => toRCrit p 0 (tInvPR1 p))).mpr
        (Filter.Eventually.of_forall fun _ => toRCrit0_isInvPElem_w11 p (tInvPR1_isInvPElem p))
    have hb1_inv : IsInvPElem p (RCritUltra p) (bN 1) := by
      dsimp only [bN]; rw [htPow1]
      exact (psiUltra_preserves_isInvPElem_iff p (tInvPR1 p)).mpr (tInvPR1_isInvPElem p)
    have ha1_split : ∃ z : RCritUltra p, z ^ p - (aN 1) ^ (p - 1) * z = 1 := by
      obtain ⟨z, hz⟩ := hu1_split_RCrit
      refine ⟨diagRCritUltra p z, ?_⟩
      dsimp only [aN]; rw [htPow1, ← map_pow, ← map_pow, ← map_mul, ← map_sub, hz, map_one]
    have hb1_ns : ¬ ∃ z : RCritUltra p, z ^ p - (bN 1) ^ (p - 1) * z = 1 := by
      rintro ⟨z, hz⟩
      dsimp only [bN] at hz; rw [htPow1] at hz
      have h1 : ∃ z : RCritUltra p, z ^ p - (psiUltra p (tInvPR1 p)) ^ (p - 1) * z = psiUltra p 1 := by
        rw [map_one]; exact ⟨z, hz⟩
      obtain ⟨z0, hz0⟩ := (psiUltra_inH_iff p (tInvPR1_isInvPElem p) 1).mp h1
      rw [tInvPR1_pow_pred_eq_betaR1] at hz0
      exact (asExtEmbed_kills_crit_AS p).1 ⟨z0, hz0⟩
    exact ⟨ha1_inv, hb1_inv, ha1_split, hb1_ns⟩
  · -- (3) All-prime `(p - 1)`-th power `I_∞ \ {0}` law
    dsimp only [uN, tN, aN, bN]; rw [htPow1]
    have hR1 := rcritToUltraPow_tInvP_pow_pred_sub_mem_IInf p
    have hβ : diagUltra p (betaR1 p) = diagUltra p (tInvPR1 p) ^ (p - 1) := by
      rw [← map_pow, tInvPR1_pow_pred_eq_betaR1 p]
    rw [hβ] at hR1
    exact ⟨hR1, psiUltra_tInvP_pow_pred_and_IInf_dichotomy.1 p⟩
  · -- (4) Sharp `p = 2` vs. odd-`p` `I_∞` dichotomy
    dsimp only [uN, tN, aN, bN]; rw [htPow1]
    constructor
    · constructor
      · intro hmem
        by_contra hne2
        have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
        exact rcritToUltraPow_tInvP_sub_IInf_dichotomy.2 p hp3 hmem
      · rintro rfl; exact rcritToUltraPow_tInvP_sub_IInf_dichotomy.1
    · constructor
      · intro hmem
        by_contra hne2
        have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
        exact psiUltra_tInvP_pow_pred_and_IInf_dichotomy.2.2 p hp3 hmem
      · rintro rfl; exact psiUltra_tInvP_pow_pred_and_IInf_dichotomy.2.1
  · -- (5) All-`n ≥ 2` `TameEnPred` failure
    intro n hn
    dsimp only [uN, tN, aN, bN]; rw [htPow1]
    have h_not_u : ¬ TameEnPred p n (R1Ultra p) (rcritToUltraPow p (toRCrit p 0 (tInvPR1 p))) := by
      rintro ⟨U, hU⟩
      induction U using Filter.Germ.inductionOn with
      | h fU =>
        rw [germ_coe_pow_w11] at hU
        have hrc : rcritToUltraPow p (toRCrit p 0 (tInvPR1 p)) =
            ((fun m : ℕ => asExtIter p (p ^ m) (tInvPR1 p)) : R1Ultra p) := by
          apply Filter.Germ.coe_eq.mpr; filter_upwards with m; simp
        rw [hrc] at hU
        obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp hU).exists
        dsimp only at hm
        have hRC : TameEnPred p n (RCrit p) (toRCrit p 0 (tInvPR1 p)) := by
          have hlift : toRCrit p 0 (tInvPR1 p) = toRCrit p (p ^ m) (asExtIter p (p ^ m) (tInvPR1 p)) := by
            change mkRCrit p 0 _ = mkRCrit p (p ^ m) _
            rw [mkRCrit_eq_iff]; exact ⟨p ^ m, Nat.zero_le _, le_rfl, by simp [asExtIter_zero]⟩
          refine ⟨toRCrit p (p ^ m) (fU m), ?_⟩
          rw [hlift, ← map_pow, ← map_one (toRCrit p (p ^ m)), ← map_add, ← map_mul, hm]
        exact R1_tInvPR1_not_tameEn p n hn ((TameEnPred_RCrit_iff_R1 p n hn (tInvPR1_isInvPElem p)).mp hRC)
    have h_not_t : ¬ TameEnPred p n (R1Ultra p) (diagUltra p (tInvPR1 p)) := by
      rintro ⟨U, hU⟩
      induction U using Filter.Germ.inductionOn with
      | h fU =>
        rw [germ_coe_pow_w11] at hU
        obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp hU).exists
        exact R1_tInvPR1_not_tameEn p n hn ⟨fU m, hm⟩
    have h_not_a : ¬ TameEnPred p n (RCritUltra p) (diagRCritUltra p (toRCrit p 0 (tInvPR1 p))) := by
      rintro ⟨U, hU⟩
      induction U using Filter.Germ.inductionOn with
      | h fU =>
        rw [germ_coe_pow_w11] at hU
        obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp hU).exists
        exact R1_tInvPR1_not_tameEn p n hn ((TameEnPred_RCrit_iff_R1 p n hn (tInvPR1_isInvPElem p)).mp ⟨fU m, hm⟩)
    exact ⟨h_not_u, h_not_t, h_not_a, psiUltra_depth2_and_not_tameEn_tInvP.2 p n hn⟩
  · -- (6) All-prime, all-`N ≥ 1` Layer-1 splitting
    intro N hN
    obtain ⟨z₀, hz₀⟩ := RCrit_tInvPN_layer1_split p N hN
    refine ⟨⟨rcritToUltraPow p z₀, ?_⟩, ⟨diagRCritUltra p z₀, ?_⟩⟩
    · dsimp only [uN, tPow]; rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz₀, map_one]
    · dsimp only [aN, tPow]; rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz₀, map_one]

/-- Helper: pointwise all-prime arbitrary-`α` density of `H_α` in `R1Quot p` at every tolerance `1 / p^(k+1)`. -/
private theorem R1_asOp_alpha_dense_w11 (p : ℕ) [Fact p.Prime] {α : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) (r : R1Quot p) (k : ℕ) :
    ∃ z e : R1Quot p, R1ValGe p (1 - (1 : ℚ) / (p : ℚ) ^ (k + 1)) e ∧
      (z ^ p - α ^ (p - 1) * z) + e = r := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_lt.le
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p hα
  change α = tInvPR1 p * (u : R1Quot p) at hu
  let uInv : R1Quot p := ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep (uInv ^ p * r)
  have hfx_in : InR1 p fx.1 := fx.2
  have hfx_mk : uInv ^ p * r = mkR1 p fx.1 hfx_in := hfx.symm
  obtain ⟨zH, wH, hzH_in, hwH_in, hwH_supp, hsol⟩ :=
    R1_asOp_crit_dense p hfx_in (div_pos one_pos (pow_pos hp_pos (k + 1)))
  let z0 : R1Quot p := mkR1 p zH hzH_in
  let m0 : R1Quot p := mkR1 p (-wH) (inR1_neg hwH_in)
  have hm0_ge : R1ValGe p (1 - 1 / (p : ℚ) ^ (k + 1)) m0 := by
    intro q _ hqlt
    dsimp only [m0]; rw [r1Coeff_mkR1, HahnSeries.coeff_neg]
    by_contra hne
    have hmem : q ∈ wH.support := (HahnSeries.mem_support _ _).mpr (fun h0 => hne (by rw [h0, neg_zero]))
    linarith [(hwH_supp q hmem).1]
  have hz0_eq : (z0 ^ p - betaR1 p * z0) + m0 = uInv ^ p * r := by
    rw [hfx_mk]; dsimp only [z0, m0]
    have hβ_in : InR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ))) :=
      inR1_single (by linarith [(div_le_one hp_pos).mpr hp1]) (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1
    have hβ_mk : betaR1 p = mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ))) hβ_in := rfl
    rw [hβ_mk, ← mkR1_pow, ← mkR1_mul, mkR1_sub_w11, ← mkR1_add, mkR1_eq_iff]
    intro q hq
    have hq_as : (zH ^ p - tQ p (1 - (1 : ℚ) / (p : ℚ)) * zH).coeff q = (fx.1 + wH).coeff q := hsol q hq
    rw [HahnSeries.coeff_add, HahnSeries.coeff_neg, hq_as, HahnSeries.coeff_add]; ring
  refine ⟨z0 * (u : R1Quot p), m0 * (u : R1Quot p) ^ p, ?_, ?_⟩
  · have hm := r1ValGe_mul p hm0_ge (r1ValGe_zero_all p ((u : R1Quot p) ^ p))
    rwa [add_zero] at hm
  · have hmul := congrArg (· * (u : R1Quot p) ^ p) hz0_eq
    have hrhs : uInv ^ p * r * (u : R1Quot p) ^ p = r := by
      calc uInv ^ p * r * (u : R1Quot p) ^ p = (uInv * (u : R1Quot p)) ^ p * r := by rw [mul_pow]; ring
        _ = r := by dsimp only [uInv]; rw [Units.inv_mul, one_pow, one_mul]
    rw [hrhs, add_mul, sub_mul] at hmul
    rw [← hmul, hu, mul_pow, mul_pow, tInvPR1_pow_pred_eq_betaR1 p]
    congr 1; congr 1
    calc betaR1 p * (u : R1Quot p) ^ (p - 1) * (z0 * (u : R1Quot p))
        = betaR1 p * z0 * ((u : R1Quot p) ^ (p - 1) * (u : R1Quot p)) := by ring
      _ = betaR1 p * z0 * (u : R1Quot p) ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp_prime.pos]

/-- **HEADLINE THEOREM 4D (All-Prime Arbitrary-`α` `H_α + I_∞ = R*` in BOTH `R1Ultra p` and `RCritUltra p`):**
Upgrades `W9RCritAcidTest`'s `beta`-only density to **ARBITRARY `α ∈ IsInvPElem p`** in BOTH ultrapowers
simultaneously! Thus passing to the square-zero quotient `R* / I_∞` collapses `H_α` to ALL of `R* / I_∞`
for every `α ∈ IsInvPElem p` (matching the Wave 11 structural discovery on `R* / I_∞`). -/
theorem R1Ultra_H_alpha_add_IInf_eq_univ (p : ℕ) [Fact p.Prime] {α : R1Ultra p}
    (hα : IsInvPElem p (R1Ultra p) α) (r : R1Ultra p) :
    ∃ z : R1Ultra p, ∃ e ∈ IInfUltra p, (z ^ p - α ^ (p - 1) * z) + e = r := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  induction α using Filter.Germ.inductionOn with
  | h fα =>
    induction r using Filter.Germ.inductionOn with
    | h fr =>
      have hev : ∀ᶠ k in (omegaUltra : Filter ℕ), IsInvPElem p (R1Quot p) (fα k) :=
        (isInvPElem_germ_iff p fα).mp hα
      have hex : ∀ k, IsInvPElem p (R1Quot p) (fα k) →
          ∃ z e : R1Quot p, R1ValGe p (1 - (1 : ℚ) / (p : ℚ) ^ (k + 1)) e ∧
            (z ^ p - (fα k) ^ (p - 1) * z) + e = fr k :=
        fun k hk => R1_asOp_alpha_dense_w11 p hk (fr k) k
      let gz : ℕ → R1Quot p := fun k => if h : IsInvPElem p (R1Quot p) (fα k) then Classical.choose (hex k h) else 0
      let ge : ℕ → R1Quot p := fun k =>
        if h : IsInvPElem p (R1Quot p) (fα k) then Classical.choose (Classical.choose_spec (hex k h)) else 0
      refine ⟨(gz : R1Ultra p), (ge : R1Ultra p), ?_, ?_⟩
      · intro n
        rw [diagUltra_dvd_iff_w11]
        filter_upwards [hev, eventually_ge_omegaUltra n] with k hk_inv hk_ge
        rw [topEndR1_dvd_iff_w11]
        dsimp only [ge]; rw [dite_eq_left hk_inv]
        have hle : 1 - (1 : ℚ) / (p : ℚ) ^ (n + 1) ≤ 1 - (1 : ℚ) / (p : ℚ) ^ (k + 1) := by
          have := one_div_le_one_div_of_le (pow_pos hp_pos (n + 1)) (pow_le_pow_right₀ hp1 (by omega : n + 1 ≤ k + 1))
          linarith
        exact r1ValGe_mono p hle (Classical.choose_spec (Classical.choose_spec (hex k hk_inv))).1
      · rw [germ_coe_pow_w11, germ_coe_pow_w11]
        apply Filter.Germ.coe_eq.mpr
        refine hev.mono fun k hk_inv => ?_
        dsimp only [gz, ge]; rw [dite_eq_left hk_inv, dite_eq_left hk_inv]
        exact (Classical.choose_spec (Classical.choose_spec (hex k hk_inv))).2

theorem RCritUltra_H_alpha_add_IInf_eq_univ (p : ℕ) [Fact p.Prime] {α : RCritUltra p}
    (hα : IsInvPElem p (RCritUltra p) α) (r : RCritUltra p) :
    ∃ z : RCritUltra p, ∃ e ∈ IInfRCritUltra p, (z ^ p - α ^ (p - 1) * z) + e = r := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpointwise : ∀ (αC rC : RCrit p) (k : ℕ), IsInvPElem p (RCrit p) αC →
      ∃ z e : RCrit p, topEndRCrit p (k + 1) ∣ e ∧ (z ^ p - αC ^ (p - 1) * z) + e = rC := by
    intro αC rC k hαC
    obtain ⟨K₁, a₁, rfl⟩ := exists_toRCrit p αC
    obtain ⟨K₂, r₂, rfl⟩ := exists_toRCrit p rC
    let K := max K₁ K₂
    let aK : R1Quot p := asExtIter p (K - K₁) a₁
    let rK : R1Quot p := asExtIter p (K - K₂) r₂
    have ha_lift : toRCrit p K₁ a₁ = toRCrit p K aK := by
      change mkRCrit p K₁ a₁ = mkRCrit p K aK
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [aK, asExtIter_zero]⟩
    have hr_lift : toRCrit p K₂ r₂ = toRCrit p K rK := by
      change mkRCrit p K₂ r₂ = mkRCrit p K rK
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [rK, asExtIter_zero]⟩
    rw [ha_lift] at hαC
    have haK_inv : IsInvPElem p (R1Quot p) aK :=
      ⟨fun h0 => hαC.1 (by rw [h0, map_zero]),
       toRCrit_injective p K (by rw [map_pow, hαC.2.1, map_zero]),
       fun y hy => (toRCrit_preserves_dvd p K aK y).mp (hαC.2.2 (toRCrit p K y) (by rw [← map_pow, hy, map_zero]))⟩
    obtain ⟨zK, eK, heK_ge, hzK_eq⟩ := R1_asOp_alpha_dense_w11 p haK_inv rK k
    refine ⟨toRCrit p K zK, toRCrit p K eK, (topEndRCrit_dvd_toRCrit_iff_w11 p k K eK).mpr heK_ge, ?_⟩
    rw [ha_lift, hr_lift, ← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_add, hzK_eq]
  induction α using Filter.Germ.inductionOn with
  | h fα =>
    induction r using Filter.Germ.inductionOn with
    | h fr =>
      have hev : ∀ᶠ k in (omegaUltra : Filter ℕ), IsInvPElem p (RCrit p) (fα k) :=
        (isInvPElem_germ_iff p fα).mp hα
      let gz : ℕ → RCrit p := fun k =>
        if h : IsInvPElem p (RCrit p) (fα k) then Classical.choose (hpointwise (fα k) (fr k) k h) else 0
      let ge : ℕ → RCrit p := fun k =>
        if h : IsInvPElem p (RCrit p) (fα k) then Classical.choose (Classical.choose_spec (hpointwise (fα k) (fr k) k h)) else 0
      refine ⟨(gz : RCritUltra p), (ge : RCritUltra p), ?_, ?_⟩
      · intro n
        rw [diagRCritUltra_dvd_iff_w11]
        filter_upwards [hev, eventually_ge_omegaUltra n] with k hk_inv hk_ge
        have hstep : topEndRCrit p (n + 1) ∣ topEndRCrit p (k + 1) := by
          change topEndRCrit p (n + 1) ∣ toRCrit p 0 (topEndR1 p (k + 1))
          rw [topEndRCrit_dvd_toRCrit_iff_w11]
          have hle : (1 : ℚ) / (p : ℚ) ^ (k + 1) ≤ 1 / (p : ℚ) ^ (n + 1) :=
            one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
          intro q _ hqlt; unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
        dsimp only [ge]; rw [dite_eq_left hk_inv]
        exact dvd_trans hstep (Classical.choose_spec (Classical.choose_spec (hpointwise (fα k) (fr k) k hk_inv))).1
      · rw [germ_coe_pow_w11, germ_coe_pow_w11]
        apply Filter.Germ.coe_eq.mpr
        refine hev.mono fun k hk_inv => ?_
        dsimp only [gz, ge]; rw [dite_eq_left hk_inv, dite_eq_left hk_inv]
        exact (Classical.choose_spec (Classical.choose_spec (hpointwise (fα k) (fr k) k hk_inv))).2

/-- Explicit Frobenius ring endomorphism `x ↦ x ^ p` on any characteristic-`p` commutative ring. -/
def frobRingHom (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] : R →+* R where
  toFun x := x ^ p
  map_one' := one_pow p
  map_mul' x y := mul_pow x y p
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' x y := add_pow_char x y p

private theorem germ_charP_w11 {R : Type} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (Filter.Germ (omegaUltra : Filter ℕ) R) p := by
  refine ⟨fun n => ?_⟩
  have hcast : (n : Filter.Germ (omegaUltra : Filter ℕ) R) =
      ((fun _ : ℕ => (n : R)) : Filter.Germ (omegaUltra : Filter ℕ) R) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.cast_succ, ih]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; simp
  rw [hcast]
  constructor
  · intro h0
    obtain ⟨_, hk⟩ := (Filter.Germ.coe_eq.mp h0).exists
    exact (CharP.cast_eq_zero_iff R p n).mp hk
  · intro hdvd
    apply Filter.Germ.coe_eq.mpr; filter_upwards with _
    exact (CharP.cast_eq_zero_iff R p n).mpr hdvd

private theorem quotient_charP_of_one_not_mem_w11 {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (I : Ideal R) (h1 : (1 : R) ∉ I) : CharP (R ⧸ I) p := by
  have hp_prime : p.Prime := Fact.out
  refine ⟨fun n => ?_⟩
  have hcast : (n : R ⧸ I) = Ideal.Quotient.mk I (n : R) := by simp
  rw [hcast, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hmem
    by_contra hndvd
    have hcop : Nat.Coprime n p := (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
    have hbez : (Nat.gcdA n p : ℤ) * (n : ℤ) + (Nat.gcdB n p : ℤ) * (p : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab n p; rw [hcop.gcd_eq_one] at h; push_cast at h; linarith
    have hR : ((Nat.gcdA n p : ℤ) : R) * (n : R) + ((Nat.gcdB n p : ℤ) : R) * (p : R) = 1 := by
      have hc := congrArg (Int.castRingHom R) hbez; simpa using hc
    rw [CharP.cast_eq_zero R p, mul_zero, add_zero] at hR
    exact h1 (hR ▸ I.mul_mem_left _ hmem)
  · intro hdvd; rw [(CharP.cast_eq_zero_iff R p n).mpr hdvd]; exact I.zero_mem

private theorem RCrit_frob_surj_w11 (p : ℕ) [Fact p.Prime] :
    ∀ x : RCrit p, ∃ y : RCrit p, y ^ p = x := by
  intro x
  obtain ⟨K, u, rfl⟩ := exists_toRCrit p x
  obtain ⟨v, hv⟩ := r1_frob_surj_w11 p u
  exact ⟨toRCrit p K v, by rw [← map_pow, hv]⟩

/-- **HEADLINE THEOREM 4E (All-Prime Exact Frobenius Self-Similarity on `R1Quot p`, `RCrit p`, `R1Ultra p / I_∞`, and `RCritUltra p / I_∞`):**
For EVERY prime `p ≥ 2`, the Frobenius endomorphism `x ↦ x ^ p` is surjective on all four rings, giving
canonical ring isomorphisms `S ⧸ ker(Frob) ≃+* S` for ALL FOUR rings
`S ∈ {R1Quot p, RCrit p, R1Ultra p ⧸ IInfUltra p, RCritUltra p ⧸ IInfRCritUltra p}`! -/
theorem R1_RCrit_and_ultrapower_quot_IInf_frob_self_similar (p : ℕ) [Fact p.Prime] :
    let _ : CharP (R1Quot p) p := R1Quot_charP p
    let _ : CharP (RCrit p) p := rcrit_charP_w11 p
    let _ : CharP (R1Ultra p) p := germ_charP_w11 p
    let _ : CharP (RCritUltra p) p := germ_charP_w11 p
    let h1R : (1 : R1Ultra p) ∉ IInfUltra p := fun h => by
      have h0 := IInfUltra_sq_zero p h h; rw [mul_one] at h0
      obtain ⟨_, hk⟩ := (Filter.Germ.coe_eq.mp h0).exists
      have hc := congrArg (r1Coeff p 0 one_pos) hk
      rw [r1Coeff_zero] at hc
      have h1c : r1Coeff p 0 one_pos (1 : R1Quot p) = 1 := by
        change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
      exact one_ne_zero (h1c.symm.trans hc)
    let h1C : (1 : RCritUltra p) ∉ IInfRCritUltra p := fun h => by
      have h0 := IInfRCritUltra_sq_zero p h h; rw [mul_one] at h0
      obtain ⟨_, hk⟩ := (Filter.Germ.coe_eq.mp h0).exists
      have h10 : (1 : R1Quot p) = 0 := toRCrit_injective p 0 (by rw [map_one, map_zero]; exact hk)
      have hc := congrArg (r1Coeff p 0 one_pos) h10
      rw [r1Coeff_zero] at hc
      have h1c : r1Coeff p 0 one_pos (1 : R1Quot p) = 1 := by
        change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
      exact one_ne_zero (h1c.symm.trans hc)
    let _ : CharP (R1Ultra p ⧸ IInfUltra p) p := quotient_charP_of_one_not_mem_w11 p (IInfUltra p) h1R
    let _ : CharP (RCritUltra p ⧸ IInfRCritUltra p) p := quotient_charP_of_one_not_mem_w11 p (IInfRCritUltra p) h1C
    Nonempty ((R1Quot p ⧸ RingHom.ker (frobRingHom (R1Quot p) p)) ≃+* R1Quot p) ∧
    Nonempty ((RCrit p ⧸ RingHom.ker (frobRingHom (RCrit p) p)) ≃+* RCrit p) ∧
    Nonempty (((R1Ultra p ⧸ IInfUltra p) ⧸ RingHom.ker (frobRingHom (R1Ultra p ⧸ IInfUltra p) p)) ≃+*
      (R1Ultra p ⧸ IInfUltra p)) ∧
    Nonempty (((RCritUltra p ⧸ IInfRCritUltra p) ⧸ RingHom.ker (frobRingHom (RCritUltra p ⧸ IInfRCritUltra p) p)) ≃+*
      (RCritUltra p ⧸ IInfRCritUltra p)) := by
  classical
  let _ : CharP (R1Quot p) p := R1Quot_charP p
  let _ : CharP (RCrit p) p := rcrit_charP_w11 p
  let _ : CharP (R1Ultra p) p := germ_charP_w11 p
  let _ : CharP (RCritUltra p) p := germ_charP_w11 p
  have h1R : (1 : R1Ultra p) ∉ IInfUltra p := fun h => by
    have h0 := IInfUltra_sq_zero p h h; rw [mul_one] at h0
    obtain ⟨_, hk⟩ := (Filter.Germ.coe_eq.mp h0).exists
    have hc := congrArg (r1Coeff p 0 one_pos) hk
    rw [r1Coeff_zero] at hc
    have h1c : r1Coeff p 0 one_pos (1 : R1Quot p) = 1 := by
      change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
    exact one_ne_zero (h1c.symm.trans hc)
  have h1C : (1 : RCritUltra p) ∉ IInfRCritUltra p := fun h => by
    have h0 := IInfRCritUltra_sq_zero p h h; rw [mul_one] at h0
    obtain ⟨_, hk⟩ := (Filter.Germ.coe_eq.mp h0).exists
    have h10 : (1 : R1Quot p) = 0 := toRCrit_injective p 0 (by rw [map_one, map_zero]; exact hk)
    have hc := congrArg (r1Coeff p 0 one_pos) h10
    rw [r1Coeff_zero] at hc
    have h1c : r1Coeff p 0 one_pos (1 : R1Quot p) = 1 := by
      change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
    exact one_ne_zero (h1c.symm.trans hc)
  let _ : CharP (R1Ultra p ⧸ IInfUltra p) p := quotient_charP_of_one_not_mem_w11 p (IInfUltra p) h1R
  let _ : CharP (RCritUltra p ⧸ IInfRCritUltra p) p := quotient_charP_of_one_not_mem_w11 p (IInfRCritUltra p) h1C
  have hsurj_R1 : Function.Surjective (frobRingHom (R1Quot p) p) := fun x => r1_frob_surj_w11 p x
  have hsurj_RCrit : Function.Surjective (frobRingHom (RCrit p) p) := fun x => RCrit_frob_surj_w11 p x
  have hsurj_R1U : ∀ x : R1Ultra p, ∃ y : R1Ultra p, y ^ p = x := fun x => by
    induction x using Filter.Germ.inductionOn with
    | h fx =>
      choose fy hfy using fun k => r1_frob_surj_w11 p (fx k)
      exact ⟨(fy : R1Ultra p), by rw [germ_coe_pow_w11]; exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall hfy)⟩
  have hsurj_RCritU : ∀ x : RCritUltra p, ∃ y : RCritUltra p, y ^ p = x := fun x => by
    induction x using Filter.Germ.inductionOn with
    | h fx =>
      choose fy hfy using fun k => RCrit_frob_surj_w11 p (fx k)
      exact ⟨(fy : RCritUltra p), by rw [germ_coe_pow_w11]; exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall hfy)⟩
  have hsurj_Q1 : Function.Surjective (frobRingHom (R1Ultra p ⧸ IInfUltra p) p) := fun x => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hsurj_R1U r
    refine ⟨Ideal.Quotient.mk (IInfUltra p) y, ?_⟩
    dsimp only [frobRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← map_pow, hy]
  have hsurj_QC : Function.Surjective (frobRingHom (RCritUltra p ⧸ IInfRCritUltra p) p) := fun x => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hsurj_RCritU r
    refine ⟨Ideal.Quotient.mk (IInfRCritUltra p) y, ?_⟩
    dsimp only [frobRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← map_pow, hy]
  exact ⟨⟨RingHom.quotientKerEquivOfSurjective hsurj_R1⟩,
    ⟨RingHom.quotientKerEquivOfSurjective hsurj_RCrit⟩,
    ⟨RingHom.quotientKerEquivOfSurjective hsurj_Q1⟩,
    ⟨RingHom.quotientKerEquivOfSurjective hsurj_QC⟩⟩

/-- **HEADLINE THEOREM 4F (Non-Isomorphism of `R1Quot 2` and `RCrit 2` vs. Bidirectional Ultrapower Type Realization):**
Synthesizes the sharp gap between algebraic isomorphism (`R1Quot 2 ≇ RCrit 2`) and ultrapower realization:
1. `¬ Nonempty (R1Quot 2 ≃+* RCrit 2)` (infinite `CritStep2Rel`-chain omitted in `R1Quot 2`, realized in `RCrit 2`);
2. The omitted infinite `CritStep2Rel`-chain IS realized inside `R1Ultra 2` via `rcritToUltraPow 2`;
3. Conversely, the complete `LWildQF` + `ExactCritDepth2 0` + all-`n` `¬ TameEnPred` type of `tInvPR1 2`
   (which `toRCrit 2 0 (tInvPR1 2)` loses by splitting in `RCrit 2`) IS realized inside `RCritUltra 2`
   via `psiUltra 2 (tInvPR1 2)`! -/
theorem R1_RCrit_nonIso_and_ultrapower_realization_summary :
    (have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩;
      (¬ Nonempty (R1Quot 2 ≃+* RCrit 2)) ∧
      (∃ seq : ℕ → R1Ultra 2, (∀ n, IsInvPElem 2 (R1Ultra 2) (seq n)) ∧
        (∀ n, CritStep2Rel (R1Ultra 2) (seq (n + 1)) (seq n))) ∧
      (ExactCritDepth2 (RCritUltra 2) 0 (psiUltra 2 (tInvPR1 2)) ∧
        (∀ n : ℕ, 2 ≤ n → ¬ TameEnPred 2 n (RCritUltra 2) (psiUltra 2 (tInvPR1 2))) ∧
        (∀ (m : ℕ) (φ : LWildQF 2 m) (v : Fin m → R1Quot 2),
          φ.eval (RCritUltra 2) (psiUltra 2 ∘ v) ↔ φ.eval (R1Quot 2) v))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Build an explicit infinite descending `CritStep2Rel` chain in `RCrit 2` via `toRCrit 2 n (tInvPR1 2)`!
  let seqC : ℕ → RCrit 2 := fun n => toRCrit 2 n (tInvPR1 2)
  have hseqC_inv : ∀ n : ℕ, IsInvPElem 2 (RCrit 2) (seqC n) := fun n => by
    dsimp only [seqC]
    have ht := tInvPR1_isInvPElem 2
    refine ⟨fun h0 => ht.1 (toRCrit_injective 2 n (by rw [map_zero]; exact h0)),
      by rw [← map_pow, ht.2.1, map_zero], fun y hy => ?_⟩
    obtain ⟨m, v, rfl⟩ := exists_toRCrit 2 y
    let K := max n m
    have h1 : toRCrit 2 n (tInvPR1 2) = toRCrit 2 K (asExtIter 2 (K - n) (tInvPR1 2)) := by
      change mkRCrit 2 n _ = mkRCrit 2 K _
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have h2 : toRCrit 2 m v = toRCrit 2 K (asExtIter 2 (K - m) v) := by
      change mkRCrit 2 m _ = mkRCrit 2 K _
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [h1, h2, toRCrit_preserves_dvd]
    have hv0 : (asExtIter 2 (K - m) v) ^ 2 = 0 :=
      toRCrit_injective 2 K (by rw [map_pow, ← h2, hy, map_zero])
    exact (asExtIter_isInvPElem 2 (K - n) ht).2.2 _ hv0
  have hseqC_step : ∀ n : ℕ, CritStep2Rel (RCrit 2) (seqC (n + 1)) (seqC n) := fun n => by
    let t14 : R1Quot 2 := monomR1 2 (1 / 4 : ℚ) (by norm_num) (isZInvP_div_w11 2 1 2 (by norm_num))
    have ht14_sq : t14 ^ 2 = tInvPR1 2 := by
      dsimp only [t14]; rw [monomR1_pow_w11]; unfold tInvPR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    have hphi : asExtEmbed 2 (tInvPR1 2) = tInvPR1 2 * (1 + t14) := by
      have h1 := asExtIter_invPow_mul_pascalPN 2 1 1
      rw [asExtIter_succ, asExtIter_zero] at h1
      change asExtEmbed 2 (tInvPR1 2) * pascalPN 2 1 1 = tInvPR1 2 at h1
      have hP : pascalPN 2 1 1 = 1 + t14 := by
        have h1_mk : (1 : R1Quot 2) = mkScalar 2 1 := (mkScalar_one (p := 2)).symm
        rw [h1_mk]; unfold pascalPN mkScalar t14 monomR1
        rw [← mkR1_add, mkR1_eq_iff]; intro q _
        unfold pascalPNH; rw [Finset.sum_range_succ, Finset.sum_range_one, HahnSeries.coeff_add, HahnSeries.coeff_add]
        push_cast
        have h0 : HahnSeries.single (((1 : ℚ) - 1 / (2 : ℚ) ^ 0) / (2 : ℚ) ^ 1)
            ((-1 : ZMod 2) ^ 0 * ((Nat.choose 1 0 : ℕ) : ZMod 2)) = HahnSeries.single 0 1 := by congr 1; norm_num
        have h1' : HahnSeries.single (((1 : ℚ) - 1 / (2 : ℚ) ^ 1) / (2 : ℚ) ^ 1)
            ((-1 : ZMod 2) ^ 1 * ((Nat.choose 1 1 : ℕ) : ZMod 2)) = tQ 2 (1 / 4 : ℚ) := by
          unfold tQ; congr 1; norm_num
        rw [h0, h1']
      rw [hP] at h1
      have hmul := congrArg (· * (1 + t14)) h1
      have hsq : (1 + t14) * (1 + t14) = 1 + tInvPR1 2 := by
        calc (1 + t14) * (1 + t14) = (1 + t14) ^ 2 := by ring
          _ = 1 ^ 2 + t14 ^ 2 := r1_char2_sq_add_w11 1 t14
          _ = 1 + tInvPR1 2 := by rw [one_pow, ht14_sq]
      have ht_kill : asExtEmbed 2 (tInvPR1 2) * tInvPR1 2 = 0 := by
        have hge : R1ValGe 2 (1 : ℚ) (asExtEmbed 2 (tInvPR1 2) * tInvPR1 2) := by
          have h1' : R1ValGe 2 (1 / 2 : ℚ) (asExtEmbed 2 (tInvPR1 2)) := by
            have := isInvPElem_R1_hasLeadingVal_w11 2
              (by simpa [asExtIter_succ, asExtIter_zero] using asExtIter_isInvPElem 2 1 (tInvPR1_isInvPElem 2))
            intro q _ hq; exact this.2 q (by simpa using hq)
          have h2' : R1ValGe 2 (1 / 2 : ℚ) (tInvPR1 2) := by
            intro q _ hq; exact (isInvPElem_R1_hasLeadingVal_w11 2 (tInvPR1_isInvPElem 2)).2 q (by simpa using hq)
          exact r1ValGe_mono 2 (by norm_num) (r1ValGe_mul 2 h1' h2')
        exact (r1ValGe_one_iff_eq_zero 2).mp hge
      rw [mul_assoc, hsq, mul_add, mul_one, ht_kill, add_zero] at hmul
      exact hmul
    have hlift : seqC n = toRCrit 2 (n + 1) (asExtEmbed 2 (tInvPR1 2)) := by
      dsimp only [seqC]; change mkRCrit 2 n _ = mkRCrit 2 (n + 1) _
      rw [mkRCrit_eq_iff]; exact ⟨n + 1, Nat.le_succ n, le_rfl, by simp [asExtIter_succ, asExtIter_zero]⟩
    refine ⟨toRCrit 2 (n + 1) t14, by dsimp only [seqC]; rw [← map_pow, ht14_sq], ?_⟩
    rw [hlift, hphi]; dsimp only [seqC]; rw [← map_one (toRCrit 2 (n + 1)), ← map_add, ← map_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `¬ Nonempty (R1Quot 2 ≃+* RCrit 2)`
    rintro ⟨e⟩
    have hinv_e : ∀ x : RCrit 2, IsInvPElem 2 (RCrit 2) x → IsInvPElem 2 (R1Quot 2) (e.symm x) := fun x hx =>
      ⟨fun h0 => hx.1 (e.symm.injective (by rw [map_zero]; exact h0)),
       by rw [← map_pow, hx.2.1, map_zero],
       fun y hy => by
         obtain ⟨q, hq⟩ := hx.2.2 (e y) (by rw [← map_pow, hy, map_zero])
         refine ⟨e.symm q, ?_⟩
         have := congrArg e.symm hq
         rwa [map_mul, e.symm_apply_apply] at this⟩
    apply R1_no_infinite_critStep2_chain
    refine ⟨fun n => e.symm (seqC n), fun n => hinv_e _ (hseqC_inv n), fun n => ?_⟩
    obtain ⟨s, hs, hT⟩ := hseqC_step n
    exact ⟨e.symm s, by dsimp only; rw [← map_pow, hs],
      by dsimp only; rw [← map_one e.symm, ← map_add, ← map_mul, hT]⟩
  · -- (2) Realized in `R1Ultra 2` via `rcritToUltraPow 2`
    refine ⟨fun n => rcritToUltraPow 2 (seqC n), fun n => ?_, fun n => ?_⟩
    · have h := rcritToUltraPow_preserves_LWildQF 2 (m := 1) (.inH (.X 0) (.C 0)) ![seqC n]
      have h0 : LWildQF.eval (RCrit 2) ![seqC n] (LWildQF.inH (p := 2) (.X 0) (.C 0)) := by
        simp only [LWildQF.eval, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, Matrix.cons_val_zero]
        exact ⟨hseqC_inv n, ⟨0, by simp⟩⟩
      have h1 := (h.mpr h0).1
      simpa only [MvPolynomial.eval₂_X, Function.comp_apply, Matrix.cons_val_zero] using h1
    · obtain ⟨s, hs, hT⟩ := hseqC_step n
      exact ⟨rcritToUltraPow 2 s, by dsimp only; rw [← map_pow, hs],
        by dsimp only; rw [← map_one (rcritToUltraPow 2), ← map_add, ← map_mul, hT]⟩
  · -- (3a) `ExactCritDepth2 0` at `psiUltra 2 (tInvPR1 2)`
    apply psiUltra_depth2_and_not_tameEn_tInvP.1 0 (tInvPR1 2)
    refine ⟨fun _ => tInvPR1 2, rfl, ?_, fun _ => tInvPR1_isInvPElem 2, fun i hi => by omega⟩
    rintro ⟨_, z, hz⟩
    have hβ : betaR1 2 = tInvPR1 2 := by rw [← tInvPR1_pow_pred_eq_betaR1 2]; simp
    exact (asExtEmbed_kills_crit_AS 2).1 ⟨z, hβ.symm ▸ hz⟩
  · -- (3b) All-`n ≥ 2` `¬ TameEnPred`
    exact fun n hn => psiUltra_depth2_and_not_tameEn_tInvP.2 2 n hn
  · -- (3c) Full `LWildQF` preservation
    exact fun _ φ v => psiUltra_preserves_LWildQF 2 φ v

end Section4AllPrimeTowerAndStructure

end MVLean.Research.LaurentDecidability.W11RCritEquivAttack
