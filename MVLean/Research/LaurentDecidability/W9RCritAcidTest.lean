import MVLean.Research.LaurentDecidability.W8R1NonAPF
import Mathlib.Data.Finset.Pi

/-!
# Wave 9 (`w9-rcrit-acid-test` — Frontier A): The Exact Acid Test `RCrit p ≡? R1Quot p`, All-Prime 1-Dim Kernel Engine, All-`N` `PhiN`, All-Degree `ThetaFrob`, Linear `L_wild` QE, `RCritUltra` Spine, & `acl(∅)` / `Σ_2` Rigidity

This module formalizes our Wave 9 Frontier A theorems attacking the exact acid test
`RCrit p ≡? R1Quot p` and completeness of $T_{R_1}^{\mathrm{cand}}$ across ALL primes $p \ge 2$:

1. **Section 1 — All-Prime, All-`N` Exact Pascal Cancellation Engine (`pascalPN p N K`):**
   - `pascalPNH`, `pascalPN`, `asExtIter_invPow_mul_pascalPN`:
     For EVERY prime $p \ge 2$, EVERY $N \ge 1$, and EVERY $K \in \mathbb{N}$,
     `asExtIter p K (t^{1/p^N}) * pascalPN p N K = t^{1/p^N}` identically in `R1Quot p`.
   - `asOp_telescoping_ray_sum`: General all-prime telescoping ray vanishing for
     `asOp p (tQ p (1 - 1/p)) z ≡ c (mod t)` along ANY ray $\delta_0 \in (1/p, 1]$.

2. **Section 2 — All-Prime Exact 1-Dimensional Artin–Schreier Kernel Theorem (`rcrit_AS_kernel_iff`):**
   - Proves unconditionally for EVERY prime $p \ge 2$ and EVERY $c \in \mathrm{R1Quot}\,p$:
     `(∃ z : RCrit p, z ^ p - toRCrit p 0 (betaR1 p) * z = toRCrit p 0 c) ↔ ∃ lam : ZMod p, InH p (c - mkScalar p lam)`.
   - Upgrades Wave 8's $p=2$ finite Python check to an all-prime, all-element, all-stage theorem.

3. **Section 3 — Unconditional All-Prime, All-`N` `PhiN p N`, All-Prime `ThetaAS p`, & All-Prime All-Degree Irreducible Frobenius Survival (`ThetaFrob p f`):**
   - `RCrit_satisfies_PhiN`: `PhiN p N (RCrit p)` for EVERY prime $p \ge 2$ and EVERY $N \ge 1$!
   - `RCrit_satisfies_ThetaAS`: `ThetaAS p (RCrit p)` for EVERY prime $p \ge 2$!
   - `ThetaFrob`, `RCrit_satisfies_ThetaFrob`, `RCrit_satisfies_ThetaFrob_of_deg`:
     For EVERY prime $p \ge 2$ and EVERY monic irreducible $f \in \mathbb{F}_p[X]$ of degree $d \ge 2$,
     `RCrit p` satisfies the degree-$p^d$ irreducible Frobenius-Moore sentence `ThetaFrob p f`!

4. **Section 4 — All-Prime Exact Linear $\mathcal{L}_{\mathrm{wild}}(H_\alpha)$ Quantifier Elimination in `RCrit p`:**
   - `RCrit_Lwild_linear_QE_global`: Exact global positive + negative linear $\mathcal{L}_{\mathrm{wild}}$ QE
     inside `RCrit p` for ANY `IsInvPElem p` parameter $\alpha$, ruling out every linear wild-inertia
     $\Sigma_2 / \Pi_2$ separator between `RCrit p` and `R1Quot p`.

5. **Section 5 — Nonstandard Saturated Spine of `RCritUltra p` vs. `R1Ultra p` (All Primes $p \ge 2$):**
   - `RCritUltra p`, `PStdRCritUltra p`, `IInfRCritUltra p`, exact Double Annihilator Duality
     (`IInfRCritUltra_eq_ann_PStd`, `PStdRCritUltra_eq_ann_IInf`),
     `RCritUltra_satisfies_spineAxioms : R1SaturatedSpineAxioms p (RCritUltra p)`,
     and bi-infinite critical chains in BOTH `RCritUltra p / PStd` and `R1Ultra p / PStd`.

6. **Section 6 — Shift-Orbit `acl(∅)` Rigidity, `IsInvPElem` Dynamics, $\Sigma_1$-Type Splitting, & $\Sigma_2$-Transfer Bridge:**
   - `asExtEmbed_minLayer_strict_growth`, `asExtIter_ne_self_of_nonscalar`,
     `rcritShiftPow_ne_self_of_nonscalar`, `RCrit_no_nonscalar_shift_invariant_finset`.
   - `SplitIsInv2`, `CritStep2Rel`, `isInv2Elem_critStep_bijection_R1_and_RCrit`:
     exact definable bijection `G(b) = b * (1 + √b)` (= `b / (1 + √b)`) on `IsInvPElem 2`.
   - `R1_t12_vs_alpha0_sigma1_split`: `∃ U, U^4 = α₀ * (1 + U)` vs `∀ U, U^4 ≠ t^{1/2} * (1 + U)` in `R1Quot 2`.
   - `rcritToUltra_preserves_Pi1_iff`, `rcritToUltra_preserves_Sigma2`,
     `rcritToUltra_reflects_Pi2`, and `rcritToUltra_Sigma2_elementary_iff`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W9RCritAcidTest

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open MVLean.Research.LaurentDecidability.W7R1Completeness
open MVLean.Research.LaurentDecidability.W8R1NonAPF

/-! ## Section 1: All-Prime, All-`N` Exact Pascal Cancellation Engine (`pascalPN p N K`) -/

section AllPrimePascalEngine

private theorem isZInvP_inv_pow_w9 (p n : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) ^ n) := ⟨1, n, by simp⟩

private theorem pascalPN_exp_nonneg (p N j : ℕ) [Fact p.Prime] :
    0 ≤ (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h1 : (1 : ℚ) ≤ (p : ℚ) ^ j := one_le_pow₀ hp1
  have h2 : (1 : ℚ) / (p : ℚ) ^ j ≤ 1 := by rw [div_le_one (pow_pos hp_pos j)]; exact h1
  exact div_nonneg (by linarith) (pow_pos hp_pos N).le

private theorem pascalPN_exp_isZInvP (p N j : ℕ) [Fact p.Prime] :
    IsZInvP p (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N) :=
  isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) ⟨1, j, by simp⟩) N

/-- All-prime, all-`N` explicit Pascal polynomial in `HSeries p` at stage `K`:
`pascalPNH p N K = ∑ j ∈ range (K + 1), ((-1)^j * C(K, j)) * t^((1 - 1 / p^j) / p^N)`. -/
def pascalPNH (p N K : ℕ) [Fact p.Prime] : HSeries p :=
  ∑ j ∈ Finset.range (K + 1),
    HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N)
      ((-1 : ZMod p) ^ j * ((K.choose j : ℕ) : ZMod p))

theorem pascalPNH_inR1 (p N K : ℕ) [Fact p.Prime] : InR1 p (pascalPNH p N K) := by
  apply inR1_sum
  intro j _
  exact inR1_single (pascalPN_exp_nonneg p N j) (pascalPN_exp_isZInvP p N j) _

/-- All-prime, all-`N` Pascal cancellation factor `pascalPN p N K ∈ R1Quot p`. -/
def pascalPN (p N K : ℕ) [Fact p.Prime] : R1Quot p :=
  mkR1 p (pascalPNH p N K) (pascalPNH_inR1 p N K)

private theorem mkScalar_neg_w9 (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    mkScalar p (-c) = -mkScalar p c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]

private theorem mkScalar_sub_w9 (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    mkScalar p (a - b) = mkScalar p a - mkScalar p b := by
  rw [sub_eq_add_neg, mkScalar_add, mkScalar_neg_w9, sub_eq_add_neg]

private theorem mkScalar_natCast_w9 (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (m : R1Quot p) = mkScalar p (m : ZMod p) := by
  induction m with
  | zero => simp [mkScalar_zero]
  | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]

private theorem asExtEmbed_mkScalar (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    asExtEmbed p (mkScalar p c) = mkScalar p c := by
  have h1 : mkScalar p c = ((c.val : ℕ) : R1Quot p) := by
    rw [mkScalar_natCast_w9, ZMod.natCast_zmod_val]
  rw [h1, map_natCast]

private theorem monomR1_pow_w9 (p : ℕ) [Fact p.Prime] {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q)
    (m : ℕ) :
    monomR1 p q hq0 hqp ^ m =
      monomR1 p ((m : ℚ) * q) (by positivity) (isZInvP_mul (isZInvP_intCast p m) hqp) := by
  unfold monomR1
  rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  exact truncEq_refl _

private theorem monomR1_mul_w9 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    monomR1 p q₁ h10 h1p * monomR1 p q₂ h20 h2p =
      monomR1 p (q₁ + q₂) (by linarith) (isZInvP_add h1p h2p) := by
  unfold monomR1
  rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
  exact truncEq_refl _

private theorem monomR1_eq_zero_of_ge_one_w9 (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (hq1 : 1 ≤ q) :
    monomR1 p q hq0 hqp = 0 := by
  unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff]
  intro r hr
  rw [HahnSeries.coeff_zero, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]

private theorem r1_sub_pow_prime_pow (p : ℕ) [Fact p.Prime] (n : ℕ) (a b : R1Quot p) :
    (a - b) ^ (p ^ n) = a ^ (p ^ n) - b ^ (p ^ n) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

private theorem asExtUnitInv_mul_one_sub (p n : ℕ) [Fact p.Prime] :
    asExtUnitInv p n *
      (1 - monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1))
        (by
          have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
          positivity)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 1))) = 1 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  unfold asExtUnitInv
  dsimp only
  set x := monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)) (by positivity)
    (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 1))
  have hgeom : (∑ k ∈ Finset.range (p ^ (n + 1)), x ^ k) * (1 - x) = 1 - x ^ (p ^ (n + 1)) := by
    have h := geom_sum_mul x (p ^ (n + 1))
    calc (∑ k ∈ Finset.range (p ^ (n + 1)), x ^ k) * (1 - x)
        = -((∑ k ∈ Finset.range (p ^ (n + 1)), x ^ k) * (x - 1)) := by ring
      _ = -(x ^ (p ^ (n + 1)) - 1) := by rw [h]
      _ = 1 - x ^ (p ^ (n + 1)) := by ring
  rw [hgeom]
  have hxp : x ^ (p ^ (n + 1)) = 0 := by
    dsimp only [x]
    rw [monomR1_pow_w9]
    apply monomR1_eq_zero_of_ge_one_w9
    have hmul : ((p ^ (n + 1) : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)) = (p : ℚ) - 1 := by
      push_cast; field_simp [(pow_pos hp_pos (n + 1)).ne']
    linarith
  rw [hxp, sub_zero]

/-- Key single-term step: `asExtEmbed p (t^((1 - 1/p^j)/p^N)) * (1 - t^((p-1)/p^(N+1))) =
`t^((1 - 1/p^j)/p^N) - t^((1 - 1/p^(j+1))/p^N)` for ALL primes `p ≥ 2`, `N ≥ 1`, `j : ℕ`! -/
private theorem asExtEmbed_pascalPN_term (p N j : ℕ) [Fact p.Prime] :
    let uN : R1Quot p :=
      monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (N + 1))
        (by
          have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
          positivity)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (N + 1))
    asExtEmbed p (monomR1 p (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N)
      (pascalPN_exp_nonneg p N j) (pascalPN_exp_isZInvP p N j)) * (1 - uN) =
    monomR1 p (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N)
      (pascalPN_exp_nonneg p N j) (pascalPN_exp_isZInvP p N j) -
    monomR1 p (((1 : ℚ) - 1 / (p : ℚ) ^ (j + 1)) / (p : ℚ) ^ N)
      (pascalPN_exp_nonneg p N (j + 1)) (pascalPN_exp_isZInvP p N (j + 1)) := by
  have hp_pos_nat : 0 < p := (Fact.out : p.Prime).pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  dsimp only
  have hq_j : (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N) =
      ((p ^ j - 1 : ℕ) : ℚ) / (p : ℚ) ^ (j + N) := by
    have hpow : (1 : ℕ) ≤ p ^ j := Nat.one_le_pow j p hp_pos_nat
    rw [Nat.cast_sub hpow, Nat.cast_one, Nat.cast_pow, pow_add]
    field_simp [(pow_pos hp_pos j).ne', (pow_pos hp_pos N).ne']
  let u := monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (j + N + 1)) (by positivity)
    (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (j + N + 1))
  have hu_pow : (1 - u) ^ (p ^ j) =
      1 - monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (N + 1)) (by positivity)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (N + 1)) := by
    rw [r1_sub_pow_prime_pow, one_pow]
    congr 1
    dsimp only [u]; rw [monomR1_pow_w9]
    unfold monomR1; rw [mkR1_eq_iff]
    have hexp : ((p ^ j : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ (j + N + 1)) =
        ((p : ℚ) - 1) / (p : ℚ) ^ (N + 1) := by
      push_cast; rw [show j + N + 1 = j + (N + 1) by omega, pow_add]
      field_simp [(pow_pos hp_pos j).ne', (pow_pos hp_pos (N + 1)).ne']
    rw [hexp]; exact truncEq_refl _
  rw [asExtEmbed_monom p (pascalPN_exp_nonneg p N j) (pascalPN_exp_isZInvP p N j)]
  have hm_eq : asExtMonom p (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N) =
      asExtMonom p (((p ^ j - 1 : ℕ) : ℚ) / (p : ℚ) ^ (j + N)) :=
    congrArg (asExtMonom p) hq_j
  rw [hm_eq, asExtMonom_eq, ← hu_pow]
  unfold asExtGen
  rw [mul_pow, mul_assoc]
  have hpow_cancel : asExtUnitInv p (j + N) ^ (p ^ j - 1) * (1 - u) ^ (p ^ j) = 1 - u := by
    have hsplit : (1 - u) ^ (p ^ j) = (1 - u) ^ (p ^ j - 1) * (1 - u) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow j p hp_pos_nat)]
    rw [hsplit, ← mul_assoc, ← mul_pow, asExtUnitInv_mul_one_sub p (j + N), one_pow, one_mul]
  rw [hpow_cancel, mul_sub, mul_one]
  congr 1
  · rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
    have : ((p ^ j - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ (j + N)) = ((p ^ j - 1 : ℕ) : ℚ) / (p : ℚ) ^ (j + N) := by ring
    rw [this, ← hq_j]; exact truncEq_refl _
  · dsimp only [u]; rw [monomR1_pow_w9, monomR1_mul_w9]; unfold monomR1; rw [mkR1_eq_iff]
    have hsum : ((p ^ j - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ (j + N)) +
        ((p : ℚ) - 1) / (p : ℚ) ^ (j + N + 1) =
        ((1 : ℚ) - 1 / (p : ℚ) ^ (j + 1)) / (p : ℚ) ^ N := by
      have hpow : (1 : ℕ) ≤ p ^ j := Nat.one_le_pow j p hp_pos_nat
      rw [Nat.cast_sub hpow, Nat.cast_one, Nat.cast_pow, pow_add, pow_add, pow_succ]
      field_simp [(pow_pos hp_pos j).ne', (pow_pos hp_pos N).ne', hp_pos.ne']
      ring
    rw [hsum]; exact truncEq_refl _

/-- **HEADLINE ENGINE 1 (All-Prime, All-`N` Exact Pascal Cancellation Identity):**
For EVERY prime $p \ge 2$, EVERY $N \ge 1$, and EVERY stage $K \in \mathbb{N}$:
$$\mathrm{asExtIter}\,p\,K\,(t^{1/p^N}) \cdot \mathrm{pascalPN}\,p\,N\,K = t^{1/p^N}$$
identically inside `R1Quot p`! -/
theorem asExtIter_invPow_mul_pascalPN (p N K : ℕ) [Fact p.Prime] :
    asExtIter p K (monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N)) *
      pascalPN p N K =
    monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let term (j : ℕ) : R1Quot p :=
    monomR1 p (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N)
      (pascalPN_exp_nonneg p N j) (pascalPN_exp_isZInvP p N j)
  let uN : R1Quot p :=
    monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (N + 1)) (by positivity)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (N + 1))
  have hQ_sum : ∀ M : ℕ, pascalPN p N M =
      ∑ j ∈ Finset.range (M + 1),
        mkScalar p ((-1 : ZMod p) ^ j * ((M.choose j : ℕ) : ZMod p)) * term j := by
    intro M
    unfold pascalPN pascalPNH
    have hsum_mk : ∀ s : Finset ℕ,
        (∑ j ∈ s, mkScalar p ((-1 : ZMod p) ^ j * ((M.choose j : ℕ) : ZMod p)) * term j) =
        mkR1 p (∑ j ∈ s, HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N)
          ((-1 : ZMod p) ^ j * ((M.choose j : ℕ) : ZMod p)))
          (inR1_sum _ _ fun j _ => inR1_single (pascalPN_exp_nonneg p N j) (pascalPN_exp_isZInvP p N j) _) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [mkR1_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        dsimp only [term]; unfold mkScalar monomR1
        rw [← mkR1_mul, ← mkR1_add, mkR1_eq_iff, Finset.sum_insert ha, tQ,
          HahnSeries.single_mul_single, zero_add, mul_one]
        exact truncEq_refl _
    exact (hsum_mk _).symm
  have hQ_step : ∀ M : ℕ, asExtEmbed p (pascalPN p N M) * (1 - uN) = pascalPN p N (M + 1) := by
    intro M
    rw [hQ_sum M, hQ_sum (M + 1), map_sum, Finset.sum_mul]
    have hsplit : ∑ j ∈ Finset.range (M + 1),
        asExtEmbed p (mkScalar p ((-1 : ZMod p) ^ j * ((M.choose j : ℕ) : ZMod p)) * term j) * (1 - uN) =
        (∑ j ∈ Finset.range (M + 1), mkScalar p ((-1 : ZMod p) ^ j * ((M.choose j : ℕ) : ZMod p)) * term j) -
        (∑ j ∈ Finset.range (M + 1), mkScalar p ((-1 : ZMod p) ^ j * ((M.choose j : ℕ) : ZMod p)) * term (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, asExtEmbed_mkScalar, mul_assoc]
      dsimp only [term, uN]
      rw [asExtEmbed_pascalPN_term p N j, mul_sub]
    rw [hsplit]
    rw [Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' _ M]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mkScalar_one]
    rw [Finset.sum_range_succ _ M, Finset.sum_range_succ _ M]
    simp only [Nat.choose_self, Nat.cast_one, mul_one]
    have hneg_term : -(mkScalar p ((-1 : ZMod p) ^ M) * term (M + 1)) =
        mkScalar p ((-1 : ZMod p) ^ (M + 1)) * term (M + 1) := by
      rw [pow_succ, mul_neg_one, mkScalar_neg_w9, neg_mul]
    have hcombine :
        (∑ k ∈ Finset.range M, mkScalar p ((-1 : ZMod p) ^ (k + 1) * ((M.choose (k + 1) : ℕ) : ZMod p)) * term (k + 1)) -
        (∑ k ∈ Finset.range M, mkScalar p ((-1 : ZMod p) ^ k * ((M.choose k : ℕ) : ZMod p)) * term (k + 1)) =
        ∑ k ∈ Finset.range M,
          mkScalar p ((-1 : ZMod p) ^ (k + 1) * (((M + 1).choose (k + 1) : ℕ) : ZMod p)) * term (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_mul, ← mkScalar_sub_w9]
      congr 2
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    calc (∑ k ∈ Finset.range M, mkScalar p ((-1 : ZMod p) ^ (k + 1) * ((M.choose (k + 1) : ℕ) : ZMod p)) * term (k + 1)) +
            term 0 -
          ((∑ k ∈ Finset.range M, mkScalar p ((-1 : ZMod p) ^ k * ((M.choose k : ℕ) : ZMod p)) * term (k + 1)) +
            mkScalar p ((-1 : ZMod p) ^ M) * term (M + 1))
        = ((∑ k ∈ Finset.range M, mkScalar p ((-1 : ZMod p) ^ (k + 1) * ((M.choose (k + 1) : ℕ) : ZMod p)) * term (k + 1)) -
            (∑ k ∈ Finset.range M, mkScalar p ((-1 : ZMod p) ^ k * ((M.choose k : ℕ) : ZMod p)) * term (k + 1))) +
          (-(mkScalar p ((-1 : ZMod p) ^ M) * term (M + 1))) + term 0 := by ring
      _ = (∑ k ∈ Finset.range M,
            mkScalar p ((-1 : ZMod p) ^ (k + 1) * (((M + 1).choose (k + 1) : ℕ) : ZMod p)) * term (k + 1)) +
          mkScalar p ((-1 : ZMod p) ^ (M + 1)) * term (M + 1) + term 0 := by rw [hcombine, hneg_term]
  have hbase_step :
      asExtEmbed p (monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N)) * (1 - uN) =
      monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N) := by
    rw [asExtEmbed_monom p (by positivity) (isZInvP_inv_pow_w9 p N)]
    have hm : asExtMonom p (1 / (p : ℚ) ^ N) = asExtMonom p (((1 : ℕ) : ℚ) / (p : ℚ) ^ N) := by simp
    rw [hm, asExtMonom_eq, pow_one]
    unfold asExtGen; rw [mul_assoc]
    dsimp only [uN]
    rw [asExtUnitInv_mul_one_sub p N, mul_one]
  induction K with
  | zero =>
    rw [asExtIter_zero, hQ_sum 0]
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
      mkScalar_one, one_mul]
    have h1 : term 0 = 1 := by
      dsimp only [term]; unfold monomR1
      rw [show (1 : R1Quot p) = mkR1 p 1 (inR1_one p) from rfl, mkR1_eq_iff]
      simp; exact truncEq_refl _
    rw [h1, mul_one]
  | succ K ih =>
    rw [asExtIter_succ, ← hQ_step K, ← mul_assoc, ← map_mul, ih, hbase_step]

/-- **All-Prime Telescoping Ray Vanishing Theorem:**
If `z : HSeries p` (`InR1 p z`) solves `z^p - t^{1 - 1/p} * z ≡ c (mod t)`, then along EVERY
ray `δ0 ∈ (1/p, 1]`, for every sufficiently large `M`, the finite ray sum
`∑ n ∈ Finset.range M, c.coeff (1 - δ0 / p ^ n)` equals `0` in `ZMod p`! -/
theorem asOp_telescoping_ray_sum (p : ℕ) [Fact p.Prime] {z c : HSeries p}
    (hz : InR1 p z) (htr : TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) c)
    {δ0 : ℚ} (hlo : (1 : ℚ) / (p : ℚ) < δ0) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∑ n ∈ Finset.range M, c.coeff (1 - δ0 / (p : ℚ) ^ n) = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hterm : ∀ n : ℕ, c.coeff (1 - δ0 / (p : ℚ) ^ n) =
      z.coeff (1 / (p : ℚ) - δ0 / (p : ℚ) ^ (n + 1)) -
      z.coeff (1 / (p : ℚ) - δ0 / (p : ℚ) ^ n) := by
    intro n
    have hlt1 : 1 - δ0 / (p : ℚ) ^ n < 1 := by
      have : (0 : ℚ) < δ0 / (p : ℚ) ^ n := div_pos (lt_trans (by positivity) hlo) (pow_pos hp_pos n)
      linarith
    rw [← htr _ hlt1]
    unfold asOp
    rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime p z, tQ, HahnSeries.coeff_single_mul, one_mul]
    congr 1
    · congr 1
      rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos n).ne']
    · congr 1; ring
  -- Find `M₀` past all support points of `z` strictly below `1/p`
  classical
  let S := hz.2.toFinset.filter (fun r => r < (1 : ℚ) / (p : ℚ))
  have hexM : ∃ M₀ : ℕ, ∀ n ≥ M₀, z.coeff (1 / (p : ℚ) - δ0 / (p : ℚ) ^ n) = 0 := by
    by_cases hS : S.Nonempty
    · set rmax := S.max' hS
      have hrmax_lt : rmax < (1 : ℚ) / (p : ℚ) := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (δ0 / ((1 : ℚ) / (p : ℚ) - rmax))
      refine ⟨N₀, fun n hn => ?_⟩
      by_contra hne
      have hδ_pos : 0 < δ0 / (p : ℚ) ^ n := div_pos (lt_trans (by positivity) hlo) (pow_pos hp_pos n)
      have hmem : (1 : ℚ) / (p : ℚ) - δ0 / (p : ℚ) ^ n ∈ S :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ((HahnSeries.mem_support _ _).mpr hne), by linarith⟩
      have hle := Finset.le_max' S _ hmem
      have hpow_gt : (n : ℚ) ≤ (p : ℚ) ^ n := by
        exact_mod_cast le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 n)
      have hN_le : (N₀ : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      have hdiv : δ0 / (p : ℚ) ^ n < (1 : ℚ) / (p : ℚ) - rmax := by
        rw [div_lt_iff₀ (pow_pos hp_pos n)]
        have h1 : δ0 < (N₀ : ℚ) * ((1 : ℚ) / (p : ℚ) - rmax) := (div_lt_iff₀ (by linarith)).mp hN₀
        nlinarith
      linarith
    · refine ⟨0, fun n _ => ?_⟩
      by_contra hne
      have hδ_pos : 0 < δ0 / (p : ℚ) ^ n := div_pos (lt_trans (by positivity) hlo) (pow_pos hp_pos n)
      have hmem : (1 : ℚ) / (p : ℚ) - δ0 / (p : ℚ) ^ n ∈ S :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ((HahnSeries.mem_support _ _).mpr hne), by linarith⟩
      exact hS ⟨_, hmem⟩
  rcases hexM with ⟨M₀, hM₀⟩
  refine ⟨M₀, fun M hM => ?_⟩
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun n => z.coeff (1 / (p : ℚ) - δ0 / (p : ℚ) ^ n)) M]
  have h0 : z.coeff (1 / (p : ℚ) - δ0 / (p : ℚ) ^ 0) = 0 := by
    rw [pow_zero, div_one]
    by_contra hne
    have hnn := (hz.1 _ ((HahnSeries.mem_support _ _).mpr hne)).1
    linarith
  rw [hM₀ M hM, h0, sub_self]

end AllPrimePascalEngine

/-! ## Section 2: All-Prime Exact 1-Dimensional Artin–Schreier Kernel Theorem (`rcrit_AS_kernel_iff`) -/

section ExactOneDimKernel

/-- Shorthand for the layer-`N` pole monomial `t^{1 - m / p^N}` in `R1Quot p` (for `m ≤ p^N`). -/
private def poleMonom (p N m : ℕ) [Fact p.Prime] : R1Quot p :=
  if h : m ≤ p ^ N then
    monomR1 p (1 - (m : ℚ) / (p : ℚ) ^ N)
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hle : (m : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast h
        have : (m : ℚ) / (p : ℚ) ^ N ≤ 1 := (div_le_one (pow_pos hp_pos N)).mpr hle
        linarith)
      (isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩)
  else 0

private theorem poleMonom_eq (p N m : ℕ) [Fact p.Prime] (hm : m ≤ p ^ N) :
    poleMonom p N m =
      monomR1 p (1 - (m : ℚ) / (p : ℚ) ^ N)
        (by
          have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
          have hle : (m : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast hm
          have : (m : ℚ) / (p : ℚ) ^ N ≤ 1 := (div_le_one (pow_pos hp_pos N)).mpr hle
          linarith)
        (isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩) :=
  dite_eq_left hm

private theorem r1_layer_monom_reduce_mod_H (p N : ℕ) [Fact p.Prime] (hN : 1 ≤ N) :
    ∀ s : ℕ, 1 ≤ s → s ≤ p ^ N →
      ∃ m : ℕ, 1 ≤ m ∧ m < p ^ N ∧ ¬ (p ∣ m) ∧
        InH p (poleMonom p N s - poleMonom p N m) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs1 hspN
    by_cases htop : s = p ^ N
    · subst htop
      have h1lt : 1 < p ^ N := one_lt_pow₀ hp_prime.one_lt (by omega)
      refine ⟨1, le_rfl, h1lt, hp_prime.not_dvd_one, ?_⟩
      have hshift := R1_finite_ray_shift p N
      have h1eq : poleMonom p N (p ^ N) = 1 := by
        rw [poleMonom_eq p N (p ^ N) le_rfl]; unfold monomR1
        rw [show (1 : R1Quot p) = mkR1 p 1 (inR1_one p) from rfl, mkR1_eq_iff]
        push_cast; rw [div_self (pow_pos hp_pos N).ne', sub_self]
        exact truncEq_refl _
      have htop_eq : poleMonom p N 1 = topEndR1 p N := by
        rw [poleMonom_eq p N 1 h1lt.le]; unfold monomR1 topEndR1; rw [mkR1_eq_iff]; simp; exact truncEq_refl _
      rw [h1eq, htop_eq]
      exact ⟨_, hshift⟩
    · have hs_lt : s < p ^ N := lt_of_le_of_ne hspN htop
      by_cases hdiv : p ∣ s
      · rcases hdiv with ⟨s', hs'⟩
        have hs'_pos : 1 ≤ s' := by
          by_contra h0; push Not at h0
          have : s' = 0 := by omega
          rw [this, mul_zero] at hs'; omega
        have hs'_lt : s' < s := by
          have : 2 ≤ p := hp_prime.two_le
          nlinarith
        have hs'_le : s' ≤ p ^ N := le_trans hs'_lt.le hspN
        obtain ⟨m, hm1, hmlt, hmnd, hmH⟩ := ih s' hs'_lt hs'_pos hs'_le
        refine ⟨m, hm1, hmlt, hmnd, ?_⟩
        have hstep_nn : 0 ≤ (1 : ℚ) / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N := by
          have hps' : (p : ℚ) * (s' : ℚ) ≤ (p : ℚ) ^ N := by
            have : p * s' ≤ p ^ N := by omega
            exact_mod_cast this
          have h1 : (s' : ℚ) / (p : ℚ) ^ N ≤ 1 / (p : ℚ) := by
            rw [div_le_div_iff₀ (pow_pos hp_pos N) hp_pos, one_mul, mul_comm]
            exact hps'
          linarith
        have hstep_zp : IsZInvP p ((1 : ℚ) / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N) :=
          isZInvP_sub ⟨1, 1, by simp⟩ ⟨s', N, by simp⟩
        let z := monomR1 p ((1 : ℚ) / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N) hstep_nn hstep_zp
        have hz_eq : z ^ p - betaR1 p * z = poleMonom p N s - poleMonom p N s' := by
          have hzp : z ^ p = poleMonom p N s := by
            rw [poleMonom_eq p N s hspN]; dsimp only [z]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
            have heq : (p : ℚ) * (1 / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N) = 1 - (s : ℚ) / (p : ℚ) ^ N := by
              have hscast : (s : ℚ) = (p : ℚ) * (s' : ℚ) := by exact_mod_cast hs'
              rw [hscast]; field_simp [hp_pos.ne', (pow_pos hp_pos N).ne']
            rw [heq]; exact truncEq_refl _
          have hβz : betaR1 p * z = poleMonom p N s' := by
            rw [poleMonom_eq p N s' hs'_le]; dsimp only [z]; unfold betaR1 monomR1
            rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
            have heq : 1 - (1 : ℚ) / (p : ℚ) + ((1 : ℚ) / (p : ℚ) - (s' : ℚ) / (p : ℚ) ^ N) =
                1 - (s' : ℚ) / (p : ℚ) ^ N := by ring
            rw [heq]; exact truncEq_refl _
          rw [hzp, hβz]
        have hstepH : InH p (poleMonom p N s - poleMonom p N s') := ⟨z, hz_eq⟩
        have hsum := inH_add p hstepH hmH
        rwa [sub_add_sub_cancel] at hsum
      · refine ⟨s, hs1, hs_lt, hdiv, ?_⟩
        rw [sub_self]; exact inH_zero p

private theorem r1_reduce_mod_H_and_scalar (p : ℕ) [Fact p.Prime] (c : R1Quot p) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (lam : ZMod p) (a : ℕ → ZMod p),
      (∀ m, (m < 2 ∨ p ^ N ≤ m ∨ p ∣ m) → a m = 0) ∧
      InH p ((c - mkScalar p lam) -
        ∑ m ∈ (Finset.range (p ^ N)).filter (fun m => 2 ≤ m ∧ ¬ (p ∣ m)),
          mkScalar p (a m) * poleMonom p N m) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  obtain ⟨M, hM⟩ := exists_inR1Layer p c
  let N := max M 1
  have hN1 : 1 ≤ N := le_max_right M 1
  have hcN : InR1Layer p N c := inR1Layer_mono p (le_max_left M 1) hM
  have hred : ∀ r : Fin (p ^ N), ∃ m : ℕ, 1 ≤ m ∧ m < p ^ N ∧ ¬ (p ∣ m) ∧
      InH p (monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N) ^ (r : ℕ) - poleMonom p N m) := by
    intro r
    let s := p ^ N - r.1
    have hs1 : 1 ≤ s := by omega
    have hspN : s ≤ p ^ N := Nat.sub_le _ _
    obtain ⟨m, hm1, hmlt, hmnd, hmH⟩ := r1_layer_monom_reduce_mod_H p N hN1 s hs1 hspN
    refine ⟨m, hm1, hmlt, hmnd, ?_⟩
    have hpow_eq : monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N) ^ (r : ℕ) =
        poleMonom p N s := by
      rw [poleMonom_eq p N s hspN, monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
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
      mkScalar p (b m) * poleMonom p N m) := by
    have h1 : InH p (∑ r : Fin (p ^ N),
        mkScalar p (coeffOf r) *
          (monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N) ^ (r : ℕ) - poleMonom p N (mOf r))) :=
      inH_sum p _ _ fun r _ => inH_smul p (coeffOf r) (hmH r)
    have hsplit : (∑ r : Fin (p ^ N),
        mkScalar p (coeffOf r) *
          (monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N) ^ (r : ℕ) - poleMonom p N (mOf r))) =
        c - ∑ r : Fin (p ^ N), mkScalar p (coeffOf r) * poleMonom p N (mOf r) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      exact (eq_sum_of_inR1Layer p N hcN).symm
    rw [hsplit] at h1
    have hgroup : (∑ r : Fin (p ^ N), mkScalar p (coeffOf r) * poleMonom p N (mOf r)) =
        ∑ m ∈ (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m)),
          mkScalar p (b m) * poleMonom p N m := by
      have hmaps : ∀ r ∈ (Finset.univ : Finset (Fin (p ^ N))),
          mOf r ∈ (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m)) := fun r _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hmlt r), hm1 r, hmnd r⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun r => mkScalar p (coeffOf r) * poleMonom p N (mOf r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsc_sum : ∀ s : Finset (Fin (p ^ N)),
          mkScalar p (∑ r ∈ s, coeffOf r) = ∑ r ∈ s, mkScalar p (coeffOf r) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [mkScalar_zero]
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mkScalar_add, ih]
      dsimp only [b]
      rw [hsc_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [(Finset.mem_filter.mp hr).2]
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
  have h1_not_S2 : 1 ∉ S2 := by simp [S2]
  have hE1_H : InH p (poleMonom p N 1 - 1) := by
    rw [poleMonom_eq p N 1 h1lt.le]
    have htop_eq : monomR1 p (1 - ((1 : ℕ) : ℚ) / (p : ℚ) ^ N)
        (by
          have hle : (1 : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast h1lt.le
          have : (1 : ℚ) / (p : ℚ) ^ N ≤ 1 := (div_le_one (pow_pos hp_pos N)).mpr hle
          linarith)
        (isZInvP_sub (isZInvP_one p) ⟨1, N, by simp⟩) = topEndR1 p N := by
      unfold monomR1 topEndR1; rw [mkR1_eq_iff]; simp; exact truncEq_refl _
    rw [htop_eq]
    have hneg := inH_neg p (⟨_, R1_finite_ray_shift p N⟩ : InH p (1 - topEndR1 p N))
    simpa [neg_sub] using hneg
  refine ⟨N, hN1, b 1, fun m => if 2 ≤ m ∧ m < p ^ N ∧ ¬ (p ∣ m) then b m else 0, ?_, ?_⟩
  · intro m hm; dsimp only; rw [ite_eq_right]; rintro ⟨h2, hlt, hnd⟩; rcases hm with h | h | h <;> omega
  · have hstep1 : InH p (mkScalar p (b 1) * (poleMonom p N 1 - 1)) := inH_smul p (b 1) hE1_H
    have hcomb := inH_add p hsum_red hstep1
    have hS1_split : ∑ m ∈ S1, mkScalar p (b m) * poleMonom p N m =
        mkScalar p (b 1) * poleMonom p N 1 + ∑ m ∈ S2, mkScalar p (b m) * poleMonom p N m := by
      rw [hS1_eq, Finset.sum_insert h1_not_S2]
    change InH p (c - ∑ m ∈ S1, mkScalar p (b m) * poleMonom p N m + mkScalar p (b 1) * (poleMonom p N 1 - 1)) at hcomb
    rw [hS1_split] at hcomb
    have hrew : c - (mkScalar p (b 1) * poleMonom p N 1 + ∑ m ∈ S2, mkScalar p (b m) * poleMonom p N m) +
        mkScalar p (b 1) * (poleMonom p N 1 - 1) =
        (c - mkScalar p (b 1)) - ∑ m ∈ S2, mkScalar p (b m) * poleMonom p N m := by ring
    rw [hrew] at hcomb
    have hsum_congr : ∑ m ∈ S2, mkScalar p (b m) * poleMonom p N m =
        ∑ m ∈ S2, mkScalar p (if 2 ≤ m ∧ m < p ^ N ∧ ¬ (p ∣ m) then b m else 0) * poleMonom p N m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨hmr, h2, hnd⟩
      rw [ite_eq_left ⟨h2, Finset.mem_range.mp hmr, hnd⟩]
    simpa [S2, hsum_congr] using hcomb

/-- Exact dominant-ray tuple characterization for `K ≥ 1`, `m ≥ 2` (all primes `p ≥ 2`):
`∑ i : Fin m, p ^ (K - f i) = (m - 1) * p ^ K + 1` iff `f` takes value `K` at a unique
coordinate `i₀` and `0` everywhere else! -/
private theorem fin_pow_sum_eq_dom_ray_iff_w9 (p K m : ℕ) [Fact p.Prime] (hK : 1 ≤ K) (hm : 2 ≤ m)
    (f : Fin m → ℕ) (hf : ∀ i, f i ≤ K) :
    (∑ i : Fin m, p ^ (K - f i)) = (m - 1) * p ^ K + 1 ↔
      ∃ i₀ : Fin m, f i₀ = K ∧ ∀ i : Fin m, i ≠ i₀ → f i = 0 := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpK_gt1 : 1 < p ^ K := one_lt_pow₀ hp_prime.one_lt (by omega)
  constructor
  · intro hsum
    let S := Finset.univ.filter (fun i : Fin m => f i = K)
    let T := Finset.univ.filter (fun i : Fin m => f i ≠ K)
    have hsplit : ∑ i : Fin m, p ^ (K - f i) =
        (∑ i ∈ S, p ^ (K - f i)) + (∑ i ∈ T, p ^ (K - f i)) := by
      simpa [S, T] using (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => f i = K)
        (fun i => p ^ (K - f i))).symm
    have hS_val : ∑ i ∈ S, p ^ (K - f i) = S.card := by
      have : ∀ i ∈ S, p ^ (K - f i) = 1 := fun i hi => by
        rw [(Finset.mem_filter.mp hi).2, Nat.sub_self, pow_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hT_dvd : p ∣ ∑ i ∈ T, p ^ (K - f i) := by
      apply Finset.dvd_sum
      intro i hi
      have hne : f i ≠ K := (Finset.mem_filter.mp hi).2
      have hlt : f i < K := lt_of_le_of_ne (hf i) hne
      exact dvd_pow_self p (by omega)
    have hcard_sum : S.card + T.card = m := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
        (fun i : Fin m => f i = K) (fun _ => (1 : ℕ))
      simpa [S, T] using h1
    have hS_pos : 1 ≤ S.card := by
      by_contra h0; push Not at h0
      have hSc0 : S.card = 0 := by omega
      rw [hsplit, hS_val, hSc0, zero_add] at hsum
      have hp_rhs : p ∣ (m - 1) * p ^ K + 1 := hsum ▸ hT_dvd
      have hp_term : p ∣ (m - 1) * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hp_term).mp hp_rhs
      exact hp_prime.not_dvd_one hp1
    have hT_le : ∑ i ∈ T, p ^ (K - f i) ≤ T.card * p ^ K := by
      calc ∑ i ∈ T, p ^ (K - f i) ≤ ∑ _i ∈ T, p ^ K :=
            Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right hp_prime.pos (Nat.sub_le K (f i))
        _ = T.card * p ^ K := by rw [Finset.sum_const, smul_eq_mul]
    have hS_card1 : S.card = 1 := by
      by_contra hne1
      have hS2 : 2 ≤ S.card := by omega
      have hle_tot : (m - 1) * p ^ K + 1 ≤ S.card + T.card * p ^ K := by
        rw [← hsum, hsplit, hS_val]; omega
      have hident : (S.card + T.card * p ^ K) + (S.card - 1) * (p ^ K - 1) = (m - 1) * p ^ K + 1 := by
        zify [show 1 ≤ m by omega, show 1 ≤ S.card by omega, show 1 ≤ p ^ K by omega]
        have hcm : (S.card : ℤ) + (T.card : ℤ) = (m : ℤ) := by exact_mod_cast hcard_sum
        nlinarith
      have hpos_gap : 1 ≤ (S.card - 1) * (p ^ K - 1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    rcases Finset.card_eq_one.mp hS_card1 with ⟨i₀, hi₀⟩
    have hi₀_mem : i₀ ∈ S := hi₀.symm ▸ Finset.mem_singleton_self i₀
    have hi₀_eq : f i₀ = K := (Finset.mem_filter.mp hi₀_mem).2
    have hT_card : T.card = m - 1 := by omega
    have hT_sum_eq : ∑ i ∈ T, p ^ (K - f i) = ∑ _i ∈ T, p ^ K := by
      rw [Finset.sum_const, smul_eq_mul, hT_card]
      rw [hsplit, hS_val, hS_card1] at hsum
      omega
    refine ⟨i₀, hi₀_eq, fun i hi => ?_⟩
    have hi_T : i ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun heq => hi ?_⟩
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
      rw [hi₀] at hmem; exact Finset.mem_singleton.mp hmem
    have hpow_eq : p ^ (K - f i) = p ^ K := by
      by_contra hlt_ne
      have hlt_strict : p ^ (K - f i) < p ^ K :=
        lt_of_le_of_ne (Nat.pow_le_pow_right hp_prime.pos (Nat.sub_le K (f i))) hlt_ne
      have hsum_lt : ∑ j ∈ T, p ^ (K - f j) < ∑ _j ∈ T, p ^ K :=
        Finset.sum_lt_sum (fun j _ => Nat.pow_le_pow_right hp_prime.pos (Nat.sub_le K (f j)))
          ⟨i, hi_T, hlt_strict⟩
      exact hsum_lt.ne hT_sum_eq
    have hsub_eq : K - f i = K := Nat.pow_right_injective hp2 hpow_eq
    have := hf i; omega
  · rintro ⟨i₀, hi₀, hrest⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, Nat.sub_self, pow_zero]
    have hsum_rest : ∑ i ∈ Finset.univ.erase i₀, p ^ (K - f i) = (m - 1) * p ^ K := by
      have h1 : ∀ i ∈ Finset.univ.erase i₀, p ^ (K - f i) = p ^ K := fun i hi => by
        rw [hrest i (Finset.mem_erase.mp hi).1, Nat.sub_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [hsum_rest]; omega

private theorem finset_sum_pow_pi {R : Type*} [CommSemiring R] (s : Finset ℕ) (g : ℕ → R) (m : ℕ) :
    (∑ j ∈ s, g j) ^ m = ∑ f ∈ Fintype.piFinset (fun _ : Fin m => s), ∏ i : Fin m, g (f i) := by
  have h1 : (∑ j ∈ s, g j) ^ m = ∏ _i : Fin m, ∑ j ∈ s, g j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, Finset.prod_univ_sum]

private theorem hahn_prod_single {p : ℕ} {ι : Type*} (s : Finset ι) (e : ι → ℚ) (c : ι → ZMod p) :
    ∏ i ∈ s, HahnSeries.single (e i) (c i) = HahnSeries.single (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, HahnSeries.single_mul_single,
      Finset.sum_insert ha, Finset.prod_insert ha]

/-- `RCrit p` has characteristic `p` additive Frobenius `(u + v) ^ p = u ^ p + v ^ p`. -/
theorem rcrit_add_pow_prime (p : ℕ) [Fact p.Prime] (u v : RCrit p) :
    (u + v) ^ p = u ^ p + v ^ p := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  rcases exists_toRCrit p u with ⟨na, xa, rfl⟩
  rcases exists_toRCrit p v with ⟨nb, xb, rfl⟩
  let K := max na nb
  have ha' : toRCrit p na xa = toRCrit p K (asExtIter p (K - na) xa) := by
    change mkRCrit p na xa = mkRCrit p K (asExtIter p (K - na) xa)
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left na nb, le_rfl, by simp [asExtIter_zero]⟩
  have hb' : toRCrit p nb xb = toRCrit p K (asExtIter p (K - nb) xb) := by
    change mkRCrit p nb xb = mkRCrit p K (asExtIter p (K - nb) xb)
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right na nb, le_rfl, by simp [asExtIter_zero]⟩
  rw [ha', hb', ← map_add, ← map_pow, add_pow_char, map_add, map_pow, map_pow]

theorem rcrit_sub_pow_prime (p : ℕ) [Fact p.Prime] (u v : RCrit p) :
    (u - v) ^ p = u ^ p - v ^ p := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hneg : (-v) ^ p = -(v ^ p) := by
    have h0 : (v + -v) ^ p = 0 := by rw [add_neg_cancel, zero_pow hp_ne]
    rw [rcrit_add_pow_prime] at h0; exact eq_neg_of_add_eq_zero_right h0
  rw [sub_eq_add_neg, rcrit_add_pow_prime, hneg, ← sub_eq_add_neg]

private theorem rcrit_dom_ray_contradiction (p N K : ℕ) [Fact p.Prime]
    (a : ℕ → ZMod p) (Mmax : ℕ)
    (hMmax_lt : Mmax < p ^ N) (hMmax_ge2 : 2 ≤ Mmax) (hMmax_ndvd : ¬ (p ∣ Mmax))
    (hMmax_ne : a Mmax ≠ 0)
    (hmax : ∀ m ∈ (Finset.range (p ^ N)).filter (fun m => 2 ≤ m ∧ ¬ (p ∣ m)), a m ≠ 0 → m ≤ Mmax)
    (hInH : InH p (∑ m ∈ (Finset.range (p ^ N)).filter (fun m => 2 ≤ m ∧ ¬ (p ∣ m)),
      mkScalar p (a m) * (poleMonom p N m * pascalPN p N K ^ m))) : False := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  let S2 := (Finset.range (p ^ N)).filter (fun m => 2 ≤ m ∧ ¬ (p ∣ m))
  have hMmax_S2 : Mmax ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hMmax_lt, hMmax_ge2, hMmax_ndvd⟩
  let cH : HSeries p :=
    ∑ m ∈ S2, HahnSeries.single (1 - (m : ℚ) / (p : ℚ) ^ N) (a m) * (pascalPNH p N K) ^ m
  have hterm_inR1 : ∀ m ∈ S2,
      InR1 p (HahnSeries.single (1 - (m : ℚ) / (p : ℚ) ^ N) (a m) * (pascalPNH p N K) ^ m) := by
    intro m hm
    have hmlt : m < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    refine inR1_mul (inR1_single ?_ (isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩) (a m))
      (inR1_pow (pascalPNH_inR1 p N K) m)
    have hle : (m : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast hmlt.le
    have : (m : ℚ) / (p : ℚ) ^ N ≤ 1 := (div_le_one (pow_pos hp_pos N)).mpr hle
    linarith
  have hcH_in : InR1 p cH := inR1_sum S2 _ hterm_inR1
  have hcH_mk : (∑ m ∈ S2, mkScalar p (a m) * (poleMonom p N m * pascalPN p N K ^ m)) = mkR1 p cH hcH_in := by
    have hsum_mk : ∀ s : Finset ℕ, (hs : s ⊆ S2) →
        (∑ m ∈ s, mkScalar p (a m) * (poleMonom p N m * pascalPN p N K ^ m)) =
        mkR1 p (∑ m ∈ s, HahnSeries.single (1 - (m : ℚ) / (p : ℚ) ^ N) (a m) * (pascalPNH p N K) ^ m)
          (inR1_sum s _ (fun m hm => hterm_inR1 m (hs hm))) := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp [mkR1_zero]
      | insert m s hm ih =>
        rw [Finset.sum_insert hm, ih (fun x hx => hs (Finset.mem_insert_of_mem hx))]
        have hmlt : m < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp (hs (Finset.mem_insert_self m s))).1
        rw [poleMonom_eq p N m hmlt.le]; unfold mkScalar monomR1 pascalPN
        rw [← mkR1_pow, ← mkR1_mul, ← mkR1_mul, ← mkR1_add, mkR1_eq_iff, Finset.sum_insert hm]
        rw [← mul_assoc, tQ, HahnSeries.single_mul_single, zero_add, mul_one]
        exact truncEq_refl _
    exact hsum_mk S2 (Finset.Subset.refl S2)
  have hInH_cH : InH p (mkR1 p cH hcH_in) := by rwa [← hcH_mk]
  obtain ⟨zh, hzh_in, hzh_tr⟩ := (inH_mkR1_iff p hcH_in).mp hInH_cH
  let Rstar : ℕ := (Mmax - 1) * p ^ K + 1
  have hRstar_pos : 1 ≤ Rstar := Nat.succ_le_succ (Nat.zero_le _)
  have hRstar_ndvd : ¬ (p ∣ Rstar) := by
    dsimp only [Rstar]
    cases K with
    | zero => simpa [Nat.sub_add_cancel (show 1 ≤ Mmax by omega)] using hMmax_ndvd
    | succ K' =>
      intro hdvd
      have hp_term : p ∣ (Mmax - 1) * p ^ (K' + 1) :=
        dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero K')) _
      exact hp_prime.not_dvd_one ((Nat.dvd_add_right hp_term).mp hdvd)
  have hδ_gt : (1 : ℚ) / (p : ℚ) < (Rstar : ℚ) := by
    have h1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact hp_gt1
    have h2 : (1 : ℚ) ≤ (Rstar : ℚ) := by exact_mod_cast hRstar_pos
    linarith
  obtain ⟨M₀, hM₀⟩ := asOp_telescoping_ray_sum p hzh_in hzh_tr hδ_gt
  have hsum_zero := hM₀ (max M₀ (N + K + 1)) (le_max_left _ _)
  have hterm_coeff : ∀ (m : ℕ) (n : ℕ),
      (HahnSeries.single (1 - (m : ℚ) / (p : ℚ) ^ N) (a m) * (pascalPNH p N K) ^ m).coeff
        (1 - (Rstar : ℚ) / (p : ℚ) ^ n) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m => Finset.range (K + 1)),
        if Rstar * p ^ (N + K) = (∑ i : Fin m, p ^ (K - f i)) * p ^ n
        then a m * ∏ i : Fin m, ((-1 : ZMod p) ^ (f i) * ((K.choose (f i) : ℕ) : ZMod p))
        else 0 := by
    intro m n
    unfold pascalPNH
    rw [finset_sum_pow_pi, Finset.mul_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [hahn_prod_single, HahnSeries.single_mul_single, HahnSeries.coeff_single]
    have hf_le : ∀ i : Fin m, f i ≤ K := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hf) i))
    have hexp_eq : (1 - (m : ℚ) / (p : ℚ) ^ N) +
        ∑ i : Fin m, ((1 : ℚ) - 1 / (p : ℚ) ^ (f i)) / (p : ℚ) ^ N =
        1 - ((∑ i : Fin m, p ^ (K - f i) : ℕ) : ℚ) / (p : ℚ) ^ (N + K) := by
      have hsum_split : ∑ i : Fin m, ((1 : ℚ) - 1 / (p : ℚ) ^ (f i)) / (p : ℚ) ^ N =
          (m : ℚ) / (p : ℚ) ^ N - (∑ i : Fin m, ((p ^ (K - f i) : ℕ) : ℚ)) / (p : ℚ) ^ (N + K) := by
        have h1 : ∀ i : Fin m, ((1 : ℚ) - 1 / (p : ℚ) ^ (f i)) / (p : ℚ) ^ N =
            (1 : ℚ) / (p : ℚ) ^ N - ((p ^ (K - f i) : ℕ) : ℚ) / (p : ℚ) ^ (N + K) := fun i => by
          rw [sub_div]; congr 1
          have hpk : (p : ℚ) ^ K = (p : ℚ) ^ (f i) * (p : ℚ) ^ (K - f i) := by
            rw [← pow_add, Nat.add_sub_cancel' (hf_le i)]
          push_cast; rw [pow_add, hpk]
          field_simp [(pow_pos hp_pos N).ne', (pow_pos hp_pos (f i)).ne', (pow_pos hp_pos (K - f i)).ne']
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
        congr 1
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [hsum_split]; push_cast; ring
    rw [hexp_eq]
    have hiff : (1 - (Rstar : ℚ) / (p : ℚ) ^ n =
          1 - ((∑ i : Fin m, p ^ (K - f i) : ℕ) : ℚ) / (p : ℚ) ^ (N + K)) ↔
        Rstar * p ^ (N + K) = (∑ i : Fin m, p ^ (K - f i)) * p ^ n := by
      constructor
      · intro h
        have h1 : (Rstar : ℚ) / (p : ℚ) ^ n = ((∑ i : Fin m, p ^ (K - f i) : ℕ) : ℚ) / (p : ℚ) ^ (N + K) := by
          linarith
        have hq : ((Rstar * p ^ (N + K) : ℕ) : ℚ) = (((∑ i : Fin m, p ^ (K - f i)) * p ^ n : ℕ) : ℚ) := by
          have h2 := (div_eq_div_iff (pow_pos hp_pos n).ne' (pow_pos hp_pos (N + K)).ne').mp h1
          simpa only [Nat.cast_mul, Nat.cast_pow] using h2
        exact_mod_cast hq
      · intro hnat
        have hq : (Rstar : ℚ) * (p : ℚ) ^ (N + K) = ((∑ i : Fin m, p ^ (K - f i) : ℕ) : ℚ) * (p : ℚ) ^ n := by
          exact_mod_cast hnat
        have h1 : (Rstar : ℚ) / (p : ℚ) ^ n = ((∑ i : Fin m, p ^ (K - f i) : ℕ) : ℚ) / (p : ℚ) ^ (N + K) := by
          rw [div_eq_div_iff (pow_pos hp_pos n).ne' (pow_pos hp_pos (N + K)).ne']
          exact hq
        linarith
    by_cases hc : Rstar * p ^ (N + K) = (∑ i : Fin m, p ^ (K - f i)) * p ^ n
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
  have hcoeff_ne_NK : ∀ n : ℕ, n ≠ N + K → cH.coeff (1 - (Rstar : ℚ) / (p : ℚ) ^ n) = 0 := by
    intro n hne
    dsimp only [cH]; rw [HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero; intro m hmS2
    by_cases ham : a m = 0
    · rw [ham]; simp
    · have hm_le : m ≤ Mmax := hmax m hmS2 ham
      rw [hterm_coeff m n]
      apply Finset.sum_eq_zero; intro f hf
      rw [ite_eq_right]
      intro hEq
      have hf_le : ∀ i : Fin m, f i ≤ K := fun i =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hf) i))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : p ^ (N + K) = p ^ n * p ^ (N + K - n) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        have hcancel_n : Rstar * p ^ (N + K - n) = ∑ i : Fin m, p ^ (K - f i) :=
          Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos_nat n) (by
            calc Rstar * p ^ (N + K - n) * p ^ n = Rstar * (p ^ n * p ^ (N + K - n)) := by ring
              _ = Rstar * p ^ (N + K) := by rw [← hpow]
              _ = (∑ i : Fin m, p ^ (K - f i)) * p ^ n := hEq)
        have hsum_le : ∑ i : Fin m, p ^ (K - f i) ≤ Mmax * p ^ K := by
          calc ∑ i : Fin m, p ^ (K - f i) ≤ ∑ _i : Fin m, p ^ K :=
                Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right hp_pos_nat (Nat.sub_le K (f i))
            _ = m * p ^ K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ Mmax * p ^ K := Nat.mul_le_mul_right _ hm_le
        have hp_gap : 2 ≤ p ^ (N + K - n) :=
          le_trans hp2 (Nat.le_self_pow (by omega) p)
        have hR_ge : 2 * Rstar ≤ Rstar * p ^ (N + K - n) := by
          rw [mul_comm 2 Rstar]; exact Nat.mul_le_mul_left Rstar hp_gap
        have h2R : Mmax * p ^ K + 2 ≤ 2 * Rstar := by
          dsimp only [Rstar]
          have : Mmax ≤ 2 * (Mmax - 1) := by omega
          nlinarith
        omega
      · have hpow : p ^ n = p ^ (N + K) * p ^ (n - (N + K)) := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        have hcancel_nk : Rstar = (∑ i : Fin m, p ^ (K - f i)) * p ^ (n - (N + K)) :=
          Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos_nat (N + K)) (by
            calc Rstar * p ^ (N + K) = (∑ i : Fin m, p ^ (K - f i)) * p ^ n := hEq
              _ = (∑ i : Fin m, p ^ (K - f i)) * (p ^ (N + K) * p ^ (n - (N + K))) := by rw [hpow]
              _ = (∑ i : Fin m, p ^ (K - f i)) * p ^ (n - (N + K)) * p ^ (N + K) := by ring)
        apply hRstar_ndvd
        rw [hcancel_nk]
        exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hcoeff_NK_ne : cH.coeff (1 - (Rstar : ℚ) / (p : ℚ) ^ (N + K)) ≠ 0 := by
    dsimp only [cH]; rw [HahnSeries.coeff_sum, Finset.sum_eq_single Mmax]
    · rw [hterm_coeff Mmax (N + K)]
      have hEq_simp : ∀ f : Fin Mmax → ℕ,
          (Rstar * p ^ (N + K) = (∑ i : Fin Mmax, p ^ (K - f i)) * p ^ (N + K)) ↔
          (∑ i : Fin Mmax, p ^ (K - f i)) = Rstar := fun f =>
        ⟨fun h => (Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos_nat (N + K)) h).symm,
         fun h => by rw [h]⟩
      simp_rw [hEq_simp]
      cases K with
      | zero =>
        have hsing : Fintype.piFinset (fun _ : Fin Mmax => Finset.range 1) = {fun _ => 0} := by
          ext f; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
          constructor
          · intro hf; funext i; have := hf i; omega
          · rintro rfl i; simp
        rw [hsing, Finset.sum_singleton, ite_eq_left]
        · simp [hMmax_ne]
        · dsimp only [Rstar]; simp; omega
      | succ K' =>
        let ind (i₀ : Fin Mmax) : Fin Mmax → ℕ := fun i => if i = i₀ then K' + 1 else 0
        have hfilt : (Fintype.piFinset (fun _ : Fin Mmax => Finset.range (K' + 2))).filter
            (fun f => (∑ i : Fin Mmax, p ^ (K' + 1 - f i)) = Rstar) =
            Finset.univ.image ind := by
          ext f; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hf_lt, hsum⟩
            have hf_le : ∀ i, f i ≤ K' + 1 := fun i => Nat.lt_succ_iff.mp (hf_lt i)
            obtain ⟨i₀, hi₀, hrest⟩ :=
              (fin_pow_sum_eq_dom_ray_iff_w9 p (K' + 1) Mmax (Nat.succ_pos K') hMmax_ge2 f hf_le).mp hsum
            refine ⟨i₀, ?_⟩
            funext i; dsimp only [ind]; split_ifs with h
            · rw [h, hi₀]
            · exact (hrest i h).symm
          · rintro ⟨i₀, rfl⟩
            refine ⟨fun i => by dsimp only [ind]; split_ifs <;> omega, ?_⟩
            exact (fin_pow_sum_eq_dom_ray_iff_w9 p (K' + 1) Mmax (Nat.succ_pos K') hMmax_ge2 (ind i₀)
              (fun i => by dsimp only [ind]; split_ifs <;> omega)).mpr
              ⟨i₀, by simp [ind], fun i hi => by simp [ind, hi]⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_image (by
          intro i₁ _ i₂ _ heq
          have h := congrFun heq i₁
          dsimp only [ind] at h
          simp only [ite_true] at h
          by_contra hne
          rw [ite_eq_right hne] at h; omega)]
        have hterm_ind : ∀ i₀ : Fin Mmax,
            a Mmax * ∏ i : Fin Mmax,
              ((-1 : ZMod p) ^ (ind i₀ i) * (((K' + 1).choose (ind i₀ i) : ℕ) : ZMod p)) =
            a Mmax * (-1 : ZMod p) ^ (K' + 1) := fun i₀ => by
          congr 1
          rw [Finset.prod_eq_single i₀]
          · simp [ind, Nat.choose_self]
          · intro i _ hi; simp [ind, hi]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [Finset.sum_congr rfl (fun i₀ _ => hterm_ind i₀), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hM_ne : (Mmax : ZMod p) ≠ 0 := by
          intro h0; exact hMmax_ndvd ((ZMod.natCast_eq_zero_iff Mmax p).mp h0)
        have hneg1_ne : (-1 : ZMod p) ^ (K' + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        exact mul_ne_zero hM_ne (mul_ne_zero hMmax_ne hneg1_ne)
    · intro m hmS2 hne
      by_cases ham : a m = 0
      · rw [ham]; simp
      · have hm_lt : m < Mmax := lt_of_le_of_ne (hmax m hmS2 ham) hne
        rw [hterm_coeff m (N + K)]
        apply Finset.sum_eq_zero; intro f hf
        rw [ite_eq_right]
        intro hEq
        have hsum_eq : ∑ i : Fin m, p ^ (K - f i) = Rstar :=
          (Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos_nat (N + K)) hEq).symm
        have hsum_le : ∑ i : Fin m, p ^ (K - f i) ≤ (Mmax - 1) * p ^ K := by
          calc ∑ i : Fin m, p ^ (K - f i) ≤ ∑ _i : Fin m, p ^ K :=
                Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right hp_pos_nat (Nat.sub_le K (f i))
            _ = m * p ^ K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ (Mmax - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
        dsimp only [Rstar] at hsum_eq; omega
    · intro hnot; exact (hnot hMmax_S2).elim
  rw [Finset.sum_eq_single (N + K)] at hsum_zero
  · exact hcoeff_NK_ne hsum_zero
  · intro n _ hne; exact hcoeff_ne_NK n hne
  · intro hnot
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self (N + K)) (le_max_right _ _))) hnot

/-- **HEADLINE THEOREM 2 (All-Prime Exact 1-Dimensional Artin–Schreier Kernel Theorem):**
For EVERY prime $p \ge 2$ and EVERY $c \in \mathrm{R1Quot}\,p$, the critical Artin–Schreier
equation $z^p - \mathrm{toRCrit}\,p\,0\,(\beta) \cdot z = \mathrm{toRCrit}\,p\,0\,c$ is
solvable in `RCrit p` **IF AND ONLY IF** $c \in H(\beta) + \mathbb{F}_p \cdot 1$ in `R1Quot p`! -/
theorem rcrit_AS_kernel_iff (p : ℕ) [Fact p.Prime] (c : R1Quot p) :
    (∃ z : RCrit p, z ^ p - toRCrit p 0 (betaR1 p) * z = toRCrit p 0 c) ↔
    ∃ lam : ZMod p, InH p (c - mkScalar p lam) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hlam_sol : ∀ lam : ZMod p, ∃ z1 : RCrit p,
      z1 ^ p - toRCrit p 0 (betaR1 p) * z1 = toRCrit p 0 (mkScalar p lam) := by
    intro lam
    obtain ⟨z_one, hz_one⟩ := rcrit_kills_critAS_at_stage p 0
    refine ⟨((lam.val : ℕ) : RCrit p) * z_one, ?_⟩
    have hlam_pow : ((lam.val : ℕ) : RCrit p) ^ p = ((lam.val : ℕ) : RCrit p) := by
      rw [← map_natCast (toRCrit p 0), ← map_pow, mkScalar_natCast_w9, ZMod.natCast_zmod_val]
      have hsc : (mkScalar p lam) ^ p = mkScalar p lam := by
        have hpk : ∀ k : ℕ, (mkScalar p lam) ^ k = mkScalar p (lam ^ k) := by
          intro k; induction k with
          | zero => simp [mkScalar_one]
          | succ k ih => rw [pow_succ, pow_succ, ih, ← mkScalar_mul]
        rw [hpk p, ZMod.pow_card]
      rw [hsc]
    have hmul_comm : toRCrit p 0 (betaR1 p) * (((lam.val : ℕ) : RCrit p) * z_one) =
        ((lam.val : ℕ) : RCrit p) * (toRCrit p 0 (betaR1 p) * z_one) := by
      rw [← mul_assoc, mul_comm (toRCrit p 0 (betaR1 p)), mul_assoc]
    rw [mul_pow, hlam_pow, hmul_comm, ← mul_sub, hz_one, mul_one,
      ← map_natCast (toRCrit p 0), mkScalar_natCast_w9, ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨N, hN1, lam, a, _ha_supp, hredH⟩ := r1_reduce_mod_H_and_scalar p c
    let S2 := (Finset.range (p ^ N)).filter (fun m => 2 ≤ m ∧ ¬ (p ∣ m))
    let cTilde : R1Quot p := ∑ m ∈ S2, mkScalar p (a m) * poleMonom p N m
    suffices hall0 : ∀ m ∈ S2, a m = 0 by
      refine ⟨lam, ?_⟩
      have hc0 : cTilde = 0 := by
        dsimp only [cTilde]
        apply Finset.sum_eq_zero; intro m hm
        rw [hall0 m hm, mkScalar_zero, zero_mul]
      have hredH' : InH p ((c - mkScalar p lam) - cTilde) := hredH
      rwa [hc0, sub_zero] at hredH'
    by_contra hnot
    push Not at hnot
    let Snz := S2.filter (fun m => a m ≠ 0)
    have hSnz : Snz.Nonempty := by
      rcases hnot with ⟨m, hmS2, hmne⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨hmS2, hmne⟩⟩
    set Mmax := Snz.max' hSnz
    have hMmax_mem : Mmax ∈ Snz := Finset.max'_mem Snz hSnz
    have hMmax_S2 : Mmax ∈ S2 := (Finset.mem_filter.mp hMmax_mem).1
    have hMmax_ne : a Mmax ≠ 0 := (Finset.mem_filter.mp hMmax_mem).2
    have hMmax_lt : Mmax < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hMmax_S2).1
    have hMmax_ge2 : 2 ≤ Mmax := (Finset.mem_filter.mp hMmax_S2).2.1
    have hMmax_ndvd : ¬ (p ∣ Mmax) := (Finset.mem_filter.mp hMmax_S2).2.2
    obtain ⟨z_red, hz_red⟩ := hredH
    obtain ⟨z1, hz1⟩ := hlam_sol lam
    have h_cTilde_rcrit : ∃ zc : RCrit p, zc ^ p - toRCrit p 0 (betaR1 p) * zc = toRCrit p 0 cTilde := by
      refine ⟨z - z1 - toRCrit p 0 z_red, ?_⟩
      rw [rcrit_sub_pow_prime, rcrit_sub_pow_prime, mul_sub, mul_sub]
      have hred_map : (toRCrit p 0 z_red) ^ p - toRCrit p 0 (betaR1 p) * toRCrit p 0 z_red =
          toRCrit p 0 ((c - mkScalar p lam) - cTilde) := by
        rw [← map_pow, ← map_mul, ← map_sub, hz_red]
      have halg : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : RCrit p,
          (a₁ - a₂ - a₃) - (b₁ - b₂ - b₃) = (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃) :=
        fun _ _ _ _ _ _ => by ring
      rw [halg, hz, hz1, hred_map, map_sub, map_sub]
      ring
    rcases h_cTilde_rcrit with ⟨zc, hzc⟩
    rcases exists_toRCrit p zc with ⟨K, z₀, rfl⟩
    have hlift : ∀ x : R1Quot p, toRCrit p 0 x = toRCrit p K (asExtIter p K x) := fun x => by
      change mkRCrit p 0 x = mkRCrit p K (asExtIter p K x)
      rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
    rw [hlift (betaR1 p), hlift cTilde, ← map_pow, ← map_mul, ← map_sub] at hzc
    have hEq := toRCrit_injective p K hzc
    let P := pascalPN p N K
    let w := z₀ * P ^ (p ^ (N - 1))
    let tN := monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N)
    have hcancel : asExtIter p K tN * P = tN := asExtIter_invPow_mul_pascalPN p N K
    have hβ_pow : betaR1 p = tN ^ (p ^ N - p ^ (N - 1)) := by
      dsimp only [tN]; rw [monomR1_pow_w9]; unfold monomR1 betaR1; rw [mkR1_eq_iff]
      have hle : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right hp_pos_nat (by omega)
      have heq : ((p ^ N - p ^ (N - 1) : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) = 1 - 1 / (p : ℚ) := by
        rw [Nat.cast_sub hle]; push_cast
        have hpow : (p : ℚ) ^ N = (p : ℚ) ^ (N - 1) * (p : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel hN1]
        rw [hpow]; field_simp [(pow_pos hp_pos (N - 1)).ne', hp_pos.ne']
      rw [heq]; exact truncEq_refl _
    have hP_pow : (P ^ (p ^ (N - 1))) ^ p = P ^ (p ^ N) := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hN1]
    have hβ_cancel : asExtIter p K (betaR1 p) * P ^ (p ^ N - p ^ (N - 1)) = betaR1 p := by
      rw [hβ_pow, map_pow, ← mul_pow, hcancel]
    have hE_pow : ∀ m (hm : m < p ^ N), poleMonom p N m = tN ^ (p ^ N - m) := fun m hm => by
      rw [poleMonom_eq p N m hm.le]; dsimp only [tN]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
      have heq : ((p ^ N - m : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) = 1 - (m : ℚ) / (p : ℚ) ^ N := by
        rw [Nat.cast_sub hm.le]; push_cast; field_simp [(pow_pos hp_pos N).ne']
      rw [heq]; exact truncEq_refl _
    have hw_eq : w ^ p - betaR1 p * w =
        ∑ m ∈ S2, mkScalar p (a m) * (poleMonom p N m * P ^ m) := by
      have hmul := congrArg (· * P ^ (p ^ N)) hEq
      have hlhs : (z₀ ^ p - asExtIter p K (betaR1 p) * z₀) * P ^ (p ^ N) = w ^ p - betaR1 p * w := by
        dsimp only [w]
        rw [sub_mul, mul_pow, hP_pow]
        congr 1
        have hsplit : p ^ N = (p ^ N - p ^ (N - 1)) + p ^ (N - 1) := by
          have : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right hp_pos_nat (by omega)
          omega
        calc asExtIter p K (betaR1 p) * z₀ * P ^ (p ^ N)
            = asExtIter p K (betaR1 p) * z₀ * (P ^ (p ^ N - p ^ (N - 1)) * P ^ (p ^ (N - 1))) := by
              conv_lhs => arg 2; rw [hsplit, pow_add]
          _ = (asExtIter p K (betaR1 p) * P ^ (p ^ N - p ^ (N - 1))) * (z₀ * P ^ (p ^ (N - 1))) := by ring
          _ = betaR1 p * (z₀ * P ^ (p ^ (N - 1))) := by rw [hβ_cancel]
      have hrhs : asExtIter p K cTilde * P ^ (p ^ N) =
          ∑ m ∈ S2, mkScalar p (a m) * (poleMonom p N m * P ^ m) := by
        dsimp only [cTilde]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlt : m < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        have hsc_iter : ∀ k : ℕ, asExtIter p k (mkScalar p (a m)) = mkScalar p (a m) := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [asExtIter_succ, ih, asExtEmbed_mkScalar]
        rw [map_mul, hsc_iter K, mul_assoc]
        congr 1
        rw [hE_pow m hmlt, map_pow]
        have hsplit : p ^ N = (p ^ N - m) + m := by omega
        calc asExtIter p K tN ^ (p ^ N - m) * P ^ (p ^ N)
            = asExtIter p K tN ^ (p ^ N - m) * (P ^ (p ^ N - m) * P ^ m) := by
              conv_lhs => arg 2; rw [hsplit, pow_add]
          _ = (asExtIter p K tN * P) ^ (p ^ N - m) * P ^ m := by rw [mul_pow]; ring
          _ = tN ^ (p ^ N - m) * P ^ m := by rw [hcancel]
      rw [hlhs, hrhs] at hmul; exact hmul
    exact rcrit_dom_ray_contradiction p N K a Mmax hMmax_lt hMmax_ge2 hMmax_ndvd hMmax_ne
      (fun m hm ham => Finset.le_max' Snz m (Finset.mem_filter.mpr ⟨hm, ham⟩)) ⟨w, hw_eq⟩
  · rintro ⟨lam, z0, hz0⟩
    obtain ⟨z1, hz1⟩ := hlam_sol lam
    refine ⟨toRCrit p 0 z0 + z1, ?_⟩
    rw [rcrit_add_pow_prime, mul_add]
    have h0 : (toRCrit p 0 z0) ^ p - toRCrit p 0 (betaR1 p) * toRCrit p 0 z0 =
        toRCrit p 0 (c - mkScalar p lam) := by
      rw [← map_pow, ← map_mul, ← map_sub, hz0]
    have hsplit_sub : ∀ a b c d : RCrit p, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ => by ring
    rw [hsplit_sub, h0, hz1, ← map_add, sub_add_cancel]

end ExactOneDimKernel

/-! ## Section 3: Unconditional All-Prime, All-`N` `PhiN p N`, All-Prime `ThetaAS p`, & All-Prime All-Degree Irreducible Frobenius Survival (`ThetaFrob p f`) -/

section AllPrimeSurvival

/-- Explicit inverse of `1 + t^{1/p^M}` inside `R1Quot p`, valid for all primes `p` and `M ≥ 1`:
`invOneAddMonom p M = ∑ j ∈ range (p^M), (-t^{1/p^M})^j`. -/
def invOneAddMonom (p M : ℕ) [Fact p.Prime] : R1Quot p :=
  ∑ j ∈ Finset.range (p ^ M),
    (-monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w9 p M)) ^ j

theorem invOneAddMonom_mul (p M : ℕ) [Fact p.Prime] :
    invOneAddMonom p M *
      (1 + monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w9 p M)) = 1 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let u := monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w9 p M)
  have h1u : (1 + u : R1Quot p) = 1 - (-u) := by ring
  unfold invOneAddMonom
  change (∑ j ∈ Finset.range (p ^ M), (-u) ^ j) * (1 + u) = 1
  rw [h1u, geom_sum_mul_neg (-u) (p ^ M)]
  have hu_pow : (-u) ^ (p ^ M) = 0 := by
    rw [neg_eq_neg_one_mul, mul_pow]
    have hup : u ^ (p ^ M) = 0 := by
      dsimp only [u]; rw [monomR1_pow_w9]; unfold monomR1
      rw [← mkR1_zero, mkR1_eq_iff, tQ]
      intro r hr
      rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
      have h1 : ((p ^ M : ℕ) : ℚ) * (1 / (p : ℚ) ^ M) = 1 := by
        push_cast; field_simp [(pow_pos hp_pos M).ne']
      rw [h1]; linarith
    rw [hup, mul_zero]
  rw [hu_pow, sub_zero]

/-- Universal witness $y_0 = t^{1/p^N} (1 + t^{1/p^{N+2}})^{-1} \in \mathrm{R1Quot}\,p$
for `PhiN p N (RCrit p)` (and at $N = 1$, for `ThetaAS p (RCrit p)`!). -/
def phiNWitnessR1 (p N : ℕ) [Fact p.Prime] : R1Quot p :=
  monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N) *
    invOneAddMonom p (N + 2)

/-- Explicit critical Artin–Schreier witness $\alpha_0 = t^{1/p} (1 + t^{1/p^3})^{-1} \in \mathrm{R1Quot}\,p$. -/
def alpha0R1 (p : ℕ) [Fact p.Prime] : R1Quot p :=
  phiNWitnessR1 p 1

private theorem rcrit_natCast_pow_prime (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((m : RCrit p) ^ p) = (m : RCrit p) := by
  induction m with
  | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | succ m ih => rw [Nat.cast_succ, rcrit_add_pow_prime, ih, one_pow]

private theorem rcrit_sum_pow_prime {ι : Type*} (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (g : ι → RCrit p) :
    (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rcrit_add_pow_prime, ih]

private theorem rcrit_zmodCast_add (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    (((a + b).val : ℕ) : RCrit p) = ((a.val : ℕ) : RCrit p) + ((b.val : ℕ) : RCrit p) := by
  have h1 : (((a + b).val : ℕ) : R1Quot p) = ((a.val : ℕ) : R1Quot p) + ((b.val : ℕ) : R1Quot p) := by
    rw [mkScalar_natCast_w9, mkScalar_natCast_w9, mkScalar_natCast_w9,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mkScalar_add]
  simpa only [map_add, map_natCast] using congrArg (toRCrit p 0) h1

private theorem rcrit_zmodCast_mul (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    (((a * b).val : ℕ) : RCrit p) = ((a.val : ℕ) : RCrit p) * ((b.val : ℕ) : RCrit p) := by
  have h1 : (((a * b).val : ℕ) : R1Quot p) = ((a.val : ℕ) : R1Quot p) * ((b.val : ℕ) : R1Quot p) := by
    rw [mkScalar_natCast_w9, mkScalar_natCast_w9, mkScalar_natCast_w9,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mkScalar_mul]
  simpa only [map_mul, map_natCast] using congrArg (toRCrit p 0) h1

private theorem rcrit_zmodCast_sub (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    (((a - b).val : ℕ) : RCrit p) = ((a.val : ℕ) : RCrit p) - ((b.val : ℕ) : RCrit p) := by
  apply eq_sub_of_add_eq
  rw [← rcrit_zmodCast_add, sub_add_cancel]

/-- Polynomial reduction inside `𝔽_p[y]/(y^{p^N})` modulo `Q ↦ Q^p - y^{p^N - p^{N-1}} Q`:
every monomial `y^{p^N - s}` (`1 ≤ s ≤ p^N`) reduces to a single reduced monomial `y^{p^N - m}`
with `1 ≤ m < p^N` and `¬ (p ∣ m)`! -/
private theorem rcrit_poly_monom_reduce (p N : ℕ) [Fact p.Prime] (hN : 1 ≤ N)
    (y : RCrit p) :
    ∀ s : ℕ, 1 ≤ s → s ≤ p ^ N →
      ∃ (d : Fin (p ^ N) → ZMod p) (m : ℕ), 1 ≤ m ∧ m < p ^ N ∧ ¬ (p ∣ m) ∧
        (∑ k : Fin (p ^ N), ((d k).val : RCrit p) * y ^ (k : ℕ)) ^ p -
          y ^ (p ^ N - p ^ (N - 1)) * (∑ k : Fin (p ^ N), ((d k).val : RCrit p) * y ^ (k : ℕ)) +
          y ^ (p ^ N - m) = y ^ (p ^ N - s) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hpN_eq : p * p ^ (N - 1) = p ^ N := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
  have hpNm1_le : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right hp_pos (by omega)
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs1 hspN
    by_cases hdiv : p ∣ s
    · rcases hdiv with ⟨s', hs'⟩
      have hs'_pos : 1 ≤ s' := by
        by_contra h0; push Not at h0
        have : s' = 0 := by omega
        rw [this, mul_zero] at hs'; omega
      have hs'_lt : s' < s := by nlinarith
      have hs'_le_Nm1 : s' ≤ p ^ (N - 1) := by nlinarith
      have hs'_le_N : s' ≤ p ^ N := le_trans hs'_le_Nm1 hpNm1_le
      obtain ⟨d0, m, hm1, hmlt, hmnd, hd0⟩ := ih s' hs'_lt hs'_pos hs'_le_N
      let j₀ : Fin (p ^ N) := ⟨p ^ (N - 1) - s', by omega⟩
      let d : Fin (p ^ N) → ZMod p := fun k => d0 k + if k = j₀ then 1 else 0
      refine ⟨d, m, hm1, hmlt, hmnd, ?_⟩
      have hQ_eq : (∑ k : Fin (p ^ N), ((d k).val : RCrit p) * y ^ (k : ℕ)) =
          (∑ k : Fin (p ^ N), ((d0 k).val : RCrit p) * y ^ (k : ℕ)) + y ^ (j₀ : ℕ) := by
        have hterm : ∀ k : Fin (p ^ N), ((d k).val : RCrit p) * y ^ (k : ℕ) =
            ((d0 k).val : RCrit p) * y ^ (k : ℕ) +
              (if k = j₀ then y ^ (k : ℕ) else 0) := fun k => by
          dsimp only [d]; rw [rcrit_zmodCast_add, add_mul]
          congr 1; split_ifs with hk
          · rw [ZMod.val_one, Nat.cast_one, one_mul]
          · simp
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro k _ hk; simp [hk]
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      rw [hQ_eq, rcrit_add_pow_prime, mul_add]
      have hj0_p : (y ^ (j₀ : ℕ)) ^ p = y ^ (p ^ N - s) := by
        rw [← pow_mul]; congr 1
        dsimp only [j₀]
        have : (p ^ (N - 1) - s') * p = p ^ (N - 1) * p - s' * p := Nat.sub_mul _ _ _
        rw [this, mul_comm (p ^ (N - 1)) p, hpN_eq, mul_comm s' p, ← hs']
      have hj0_mul : y ^ (p ^ N - p ^ (N - 1)) * y ^ (j₀ : ℕ) = y ^ (p ^ N - s') := by
        rw [← pow_add]; congr 1; dsimp only [j₀]; omega
      rw [hj0_p, hj0_mul]
      linear_combination hd0
    · have hs_lt : s < p ^ N := by
        rcases lt_or_eq_of_le hspN with hlt | heq
        · exact hlt
        · exfalso; apply hdiv; rw [heq]; exact dvd_pow_self p (by omega)
      refine ⟨fun _ => 0, s, hs1, hs_lt, hdiv, ?_⟩
      simp [zero_pow hp_prime.ne_zero]

/-- Stage-0 `R1Quot p` dominant-ray contradiction for `PhiN p N`:
if `a : ℕ → ZMod p` is nonzero on `S₁ := {m < p^N | 1 ≤ m ∧ ¬ p ∣ m}` and `lam : ZMod p`,
then `(∑ m ∈ S₁, a m * t^{1 - m/p^N} * (1 + t^{1/p^{N+2}})^m) - lam` is NEVER in `InH p`! -/
private theorem r1_phiN_ray_contradiction (p N : ℕ) [Fact p.Prime] (_hN : 1 ≤ N)
    (a : ℕ → ZMod p) (lam : ZMod p) (Mmax : ℕ)
    (hMmax_ge1 : 1 ≤ Mmax) (hMmax_lt : Mmax < p ^ N) (hMmax_ndvd : ¬ (p ∣ Mmax))
    (hMmax_ne : a Mmax ≠ 0)
    (hmax : ∀ m ∈ (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m)), a m ≠ 0 → m ≤ Mmax) :
    let S1 := (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m))
    let u := monomR1 p (1 / (p : ℚ) ^ (N + 2)) (by positivity) (isZInvP_inv_pow_w9 p (N + 2))
    ¬ InH p ((∑ m ∈ S1, mkScalar p (a m) * (poleMonom p N m * (1 + u) ^ m)) - mkScalar p lam) := by
  intro S1 u hH
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  have hMmax_S1 : Mmax ∈ S1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hMmax_lt, hMmax_ge1, hMmax_ndvd⟩
  -- Build the explicit `HSeries p` representative `rhsH` of the sum minus `mkScalar p lam`:
  let uH : HSeries p := tQ p (1 / (p : ℚ) ^ (N + 2))
  let termH (m : ℕ) : HSeries p :=
    ∑ r ∈ Finset.range (m + 1),
      HahnSeries.single (1 - (m : ℚ) / (p : ℚ) ^ N + (r : ℚ) / (p : ℚ) ^ (N + 2))
        (a m * ((m.choose r : ℕ) : ZMod p))
  let rhsH : HSeries p := (∑ m ∈ S1, termH m) - HahnSeries.single (0 : ℚ) lam
  have htermH_in : ∀ m ∈ S1, InR1 p (termH m) := by
    intro m hm
    have hmlt : m < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    apply inR1_sum; intro r _
    refine inR1_single ?_ ?_ _
    · have hle : (m : ℚ) / (p : ℚ) ^ N ≤ 1 := by
        rw [div_le_one (pow_pos hp_pos N)]; exact_mod_cast hmlt.le
      have hnn : (0 : ℚ) ≤ (r : ℚ) / (p : ℚ) ^ (N + 2) := by positivity
      linarith
    · exact isZInvP_add (isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩) ⟨r, N + 2, by simp⟩
  have hrhsH_in : InR1 p rhsH :=
    inR1_sub (inR1_sum S1 termH htermH_in) (inR1_single le_rfl (isZInvP_zero p) lam)
  have hrhsH_mk : (∑ m ∈ S1, mkScalar p (a m) * (poleMonom p N m * (1 + u) ^ m)) - mkScalar p lam =
      mkR1 p rhsH hrhsH_in := by
    have hsum_mk : ∀ m, (hm : m ∈ S1) →
        mkScalar p (a m) * (poleMonom p N m * (1 + u) ^ m) =
          mkR1 p (termH m) (htermH_in m hm) := by
      intro m hm
      have hmlt : m < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      rw [poleMonom_eq p N m hmlt.le, add_comm 1 u, add_pow]
      have hpow_u : ∀ r : ℕ, u ^ r * (1 : R1Quot p) ^ (m - r) * (m.choose r : R1Quot p) =
          mkScalar p ((m.choose r : ℕ) : ZMod p) *
            monomR1 p ((r : ℚ) / (p : ℚ) ^ (N + 2)) (by positivity) ⟨r, N + 2, by simp⟩ := fun r => by
        rw [one_pow, mul_one, mul_comm, ← mkScalar_natCast_w9]
        congr 1; dsimp only [u]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
        have heq : (r : ℚ) * (1 / (p : ℚ) ^ (N + 2)) = (r : ℚ) / (p : ℚ) ^ (N + 2) := by ring
        rw [heq]; exact truncEq_refl _
      simp_rw [hpow_u, Finset.mul_sum]
      have hind : ∀ T : Finset ℕ,
          (∑ r ∈ T, mkScalar p (a m) *
            (monomR1 p (1 - (m : ℚ) / (p : ℚ) ^ N)
              (by
                have hle : (m : ℚ) / (p : ℚ) ^ N ≤ 1 := by
                  rw [div_le_one (pow_pos hp_pos N)]; exact_mod_cast hmlt.le
                linarith)
              (isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩) *
            (mkScalar p ((m.choose r : ℕ) : ZMod p) *
              monomR1 p ((r : ℚ) / (p : ℚ) ^ (N + 2)) (by positivity) ⟨r, N + 2, by simp⟩))) =
          mkR1 p (∑ r ∈ T,
            HahnSeries.single (1 - (m : ℚ) / (p : ℚ) ^ N + (r : ℚ) / (p : ℚ) ^ (N + 2))
              (a m * ((m.choose r : ℕ) : ZMod p)))
            (inR1_sum T _ fun r _ => inR1_single (by
              have hle : (m : ℚ) / (p : ℚ) ^ N ≤ 1 := by
                rw [div_le_one (pow_pos hp_pos N)]; exact_mod_cast hmlt.le
              have hnn : (0 : ℚ) ≤ (r : ℚ) / (p : ℚ) ^ (N + 2) := by positivity
              linarith) (isZInvP_add (isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩) ⟨r, N + 2, by simp⟩) _) := by
        intro T; induction T using Finset.induction_on with
        | empty => simp [mkR1_zero]
        | insert r T hr ih =>
          rw [Finset.sum_insert hr, ih]
          have hm_nn : 0 ≤ 1 - (m : ℚ) / (p : ℚ) ^ N := by
            have hle : (m : ℚ) / (p : ℚ) ^ N ≤ 1 := by
              rw [div_le_one (pow_pos hp_pos N)]; exact_mod_cast hmlt.le
            linarith
          have hm_zp : IsZInvP p (1 - (m : ℚ) / (p : ℚ) ^ N) :=
            isZInvP_sub (isZInvP_one p) ⟨m, N, by simp⟩
          have hr_nn : (0 : ℚ) ≤ (r : ℚ) / (p : ℚ) ^ (N + 2) := by positivity
          have hr_zp : IsZInvP p ((r : ℚ) / (p : ℚ) ^ (N + 2)) := ⟨r, N + 2, by simp⟩
          have h1 : mkScalar p (a m) *
              (monomR1 p (1 - (m : ℚ) / (p : ℚ) ^ N) hm_nn hm_zp *
                (mkScalar p ((m.choose r : ℕ) : ZMod p) *
                  monomR1 p ((r : ℚ) / (p : ℚ) ^ (N + 2)) hr_nn hr_zp)) =
              mkR1 p (HahnSeries.single (1 - (m : ℚ) / (p : ℚ) ^ N + (r : ℚ) / (p : ℚ) ^ (N + 2))
                (a m * ((m.choose r : ℕ) : ZMod p)))
                (inR1_single (by linarith) (isZInvP_add hm_zp hr_zp) _) := by
            unfold mkScalar monomR1
            rw [← mkR1_mul, ← mkR1_mul, ← mkR1_mul, mkR1_eq_iff, tQ, tQ,
              HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
            simp only [zero_add, one_mul, mul_one]
            exact truncEq_refl _
          rw [h1, ← mkR1_add, mkR1_eq_iff, Finset.sum_insert hr]; exact truncEq_refl _
      exact hind (Finset.range (m + 1))
    have hsum_all : (∑ m ∈ S1, mkScalar p (a m) * (poleMonom p N m * (1 + u) ^ m)) =
        mkR1 p (∑ m ∈ S1, termH m) (inR1_sum S1 termH htermH_in) := by
      have hind : ∀ T : Finset ℕ, (hT : T ⊆ S1) →
          (∑ m ∈ T, mkScalar p (a m) * (poleMonom p N m * (1 + u) ^ m)) =
            mkR1 p (∑ m ∈ T, termH m) (inR1_sum T termH fun m hm => htermH_in m (hT hm)) := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simp [mkR1_zero]
        | insert m T hm ih =>
          intro hT
          rw [Finset.sum_insert hm, ih (Finset.Subset.trans (Finset.subset_insert m T) hT),
            hsum_mk m (hT (Finset.mem_insert_self m T)), ← mkR1_add, mkR1_eq_iff, Finset.sum_insert hm]
          exact truncEq_refl _
      exact hind S1 (Finset.Subset.refl S1)
    rw [hsum_all]
    unfold mkScalar
    symm
    apply eq_sub_of_add_eq
    rw [← mkR1_add, mkR1_eq_iff]
    dsimp only [rhsH]
    rw [sub_add_cancel]
    exact truncEq_refl _
  rw [hrhsH_mk, inH_mkR1_iff] at hH
  rcases hH with ⟨zH, hzH_in, htr⟩
  -- Pick dominant ray `Rstar := p ^ 2 * Mmax - 1 ≥ 3` (`¬ p ∣ Rstar`)!
  let Rstar : ℕ := p ^ 2 * Mmax - 1
  have hRstar_ge3 : 3 ≤ Rstar := by
    have h4 : 4 ≤ p ^ 2 := by nlinarith
    have : 4 ≤ p ^ 2 * Mmax := by nlinarith
    dsimp only [Rstar]; omega
  have hRstar_ndvd : ¬ (p ∣ Rstar) := by
    intro hdvd
    have hp_dvd : p ∣ p ^ 2 * Mmax := dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) Mmax
    have h1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp_dvd hdvd
      have h4 : 1 ≤ p ^ 2 * Mmax := by nlinarith
      rwa [show p ^ 2 * Mmax - Rstar = 1 by dsimp only [Rstar]; omega] at hsub
    exact hp_prime.not_dvd_one h1
  let δ0 : ℚ := (Rstar : ℚ)
  have hδ0_lo : (1 : ℚ) / (p : ℚ) < δ0 := by
    have h1p : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
    have h3 : (3 : ℚ) ≤ (Rstar : ℚ) := by exact_mod_cast hRstar_ge3
    dsimp only [δ0]; linarith
  obtain ⟨M0, hM0⟩ := asOp_telescoping_ray_sum p hzH_in htr hδ0_lo
  let M := max M0 (N + 3)
  have hsum_zero : ∑ n ∈ Finset.range M, rhsH.coeff (1 - δ0 / (p : ℚ) ^ n) = 0 :=
    hM0 M (le_max_left _ _)
  -- Helper: the `-lam` term contributes ZERO for every `n`!
  have hlam_zero : ∀ n : ℕ, (HahnSeries.single (0 : ℚ) lam).coeff (1 - δ0 / (p : ℚ) ^ n) = 0 := by
    intro n
    rw [HahnSeries.coeff_single, ite_eq_right]
    intro hEq
    have hdiv : (Rstar : ℚ) = (p : ℚ) ^ n := by
      have h1 : δ0 / (p : ℚ) ^ n = 1 := by linarith
      have h2 := (div_eq_one_iff_eq (pow_pos hp_pos n).ne').mp h1
      simpa only [δ0] using h2
    have hnat : Rstar = p ^ n := by exact_mod_cast hdiv
    cases n with
    | zero => simp at hnat; omega
    | succ n' => exact hRstar_ndvd (hnat ▸ dvd_pow_self p (Nat.succ_ne_zero n'))
  -- Exact index-matching equation for `1 - δ0 / p^n = 1 - m / p^N + r / p^(N+2)`!
  have hmatch_iff : ∀ (n m r : ℕ), r ≤ m → m ≤ Mmax →
      ((1 - δ0 / (p : ℚ) ^ n = 1 - (m : ℚ) / (p : ℚ) ^ N + (r : ℚ) / (p : ℚ) ^ (N + 2)) ↔
        (n = N + 2 ∧ m = Mmax ∧ r = 1)) := by
    intro n m r hrm hm_le
    have hrat_iff :
        (1 - δ0 / (p : ℚ) ^ n = 1 - (m : ℚ) / (p : ℚ) ^ N + (r : ℚ) / (p : ℚ) ^ (N + 2)) ↔
          Rstar * p ^ (N + 2) = (p ^ 2 * m - r) * p ^ n := by
      have hrm_p2 : r ≤ p ^ 2 * m := le_trans hrm (Nat.le_mul_of_pos_left m (pow_pos hp_pos_nat 2))
      have hcast : ((p ^ 2 * m - r : ℕ) : ℚ) = (p : ℚ) ^ 2 * (m : ℚ) - (r : ℚ) := by
        rw [Nat.cast_sub hrm_p2]; push_cast; rfl
      have hrhs_eq : (m : ℚ) / (p : ℚ) ^ N - (r : ℚ) / (p : ℚ) ^ (N + 2) =
          ((p ^ 2 * m - r : ℕ) : ℚ) / (p : ℚ) ^ (N + 2) := by
        rw [hcast, pow_add (p : ℚ) N 2]
        field_simp [(pow_pos hp_pos N).ne', (pow_pos hp_pos 2).ne']
      have hstep1 : (1 - δ0 / (p : ℚ) ^ n = 1 - (m : ℚ) / (p : ℚ) ^ N + (r : ℚ) / (p : ℚ) ^ (N + 2)) ↔
          δ0 / (p : ℚ) ^ n = ((p ^ 2 * m - r : ℕ) : ℚ) / (p : ℚ) ^ (N + 2) := by
        constructor <;> intro h <;> linarith
      rw [hstep1, div_eq_div_iff (pow_pos hp_pos n).ne' (pow_pos hp_pos (N + 2)).ne']
      constructor
      · intro h; dsimp only [δ0] at h; exact_mod_cast h
      · intro h
        have hq : ((Rstar * p ^ (N + 2) : ℕ) : ℚ) = (((p ^ 2 * m - r) * p ^ n : ℕ) : ℚ) := by
          exact_mod_cast h
        simpa only [Nat.cast_mul, Nat.cast_pow, δ0] using hq
    rw [hrat_iff]
    constructor
    · intro hEq
      have hn : n = N + 2 := by
        rcases lt_trichotomy n (N + 2) with hlt | rfl | hgt
        · exfalso
          have hsplit : N + 2 = n + (N + 2 - n) := by omega
          rw [hsplit, pow_add, ← mul_assoc] at hEq
          have hcancel : Rstar * p ^ (N + 2 - n) = p ^ 2 * m - r :=
            Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos_nat n) (by linarith)
          have hp_pow : p ≤ p ^ (N + 2 - n) := by
            simpa using Nat.pow_le_pow_right hp_pos_nat (show 1 ≤ N + 2 - n by omega)
          have hbig : Rstar * p ≤ p ^ 2 * m - r :=
            le_trans (Nat.mul_le_mul_left Rstar hp_pow) hcancel.le
          have hupper : p ^ 2 * m - r ≤ p ^ 2 * Mmax :=
            le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left (p ^ 2) hm_le)
          have hp_lt_p2 : p < p ^ 2 := by nlinarith
          have hp_lt_p2M : p < p ^ 2 * Mmax :=
            lt_of_lt_of_le hp_lt_p2 (Nat.le_mul_of_pos_right _ hMmax_ge1)
          have hRmul : p ^ 2 * Mmax < Rstar * p := by
            dsimp only [Rstar]
            have hsub : (p ^ 2 * Mmax - 1) * p = p ^ 2 * Mmax * p - p := by
              simpa [one_mul] using Nat.sub_mul (p ^ 2 * Mmax) 1 p
            have h2le : p ^ 2 * Mmax * 2 ≤ p ^ 2 * Mmax * p := Nat.mul_le_mul_left _ hp_ge2
            rw [hsub]; omega
          omega
        · rfl
        · exfalso
          have hsplit : n = (N + 2) + (n - (N + 2)) := by omega
          have hEq' : Rstar * p ^ (N + 2) = (p ^ 2 * m - r) * p ^ (n - (N + 2)) * p ^ (N + 2) := by
            have hpow : p ^ n = p ^ (N + 2) * p ^ (n - (N + 2)) := by
              conv_lhs => rw [hsplit]
              exact pow_add p (N + 2) (n - (N + 2))
            rw [hEq, hpow]; ring
          have hcancel : Rstar = (p ^ 2 * m - r) * p ^ (n - (N + 2)) :=
            Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos_nat (N + 2)) hEq'
          exact hRstar_ndvd (hcancel ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
      subst hn
      have hval : Rstar = p ^ 2 * m - r :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos_nat (N + 2)) hEq
      have hm_eq : m = Mmax := by
        by_contra hne
        have hlt : m + 1 ≤ Mmax := by omega
        have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
        have h1 : p ^ 2 * m ≤ p ^ 2 * Mmax - p ^ 2 := by
          have : p ^ 2 * m + p ^ 2 ≤ p ^ 2 * Mmax := by nlinarith
          omega
        dsimp only [Rstar] at hval; omega
      subst hm_eq
      refine ⟨rfl, rfl, ?_⟩
      dsimp only [Rstar] at hval
      have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
      have : 4 ≤ p ^ 2 * m := by nlinarith
      omega
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  -- Show `rhsH.coeff (1 - δ0 / p^n) = 0` for all `n ≠ N + 2` and `≠ 0` at `n = N + 2`!
  have hcoeff_ne : ∀ n : ℕ, n ≠ N + 2 → rhsH.coeff (1 - δ0 / (p : ℚ) ^ n) = 0 := by
    intro n hne
    dsimp only [rhsH]
    rw [HahnSeries.coeff_sub, hlam_zero n, sub_zero, HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero; intro m hm
    by_cases ham : a m = 0
    · dsimp only [termH]; rw [HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero; intro r _
      rw [HahnSeries.coeff_single, ham, zero_mul]; split_ifs <;> rfl
    · have hm_le : m ≤ Mmax := hmax m hm ham
      dsimp only [termH]; rw [HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero; intro r hr
      rw [HahnSeries.coeff_single, ite_eq_right]
      intro hEq
      exact hne ((hmatch_iff n m r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hm_le).mp hEq).1
  have hcoeff_hit : rhsH.coeff (1 - δ0 / (p : ℚ) ^ (N + 2)) ≠ 0 := by
    dsimp only [rhsH]
    rw [HahnSeries.coeff_sub, hlam_zero (N + 2), sub_zero, HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single Mmax]
    · dsimp only [termH]; rw [HahnSeries.coeff_sum]
      rw [Finset.sum_eq_single 1]
      · rw [HahnSeries.coeff_single,
          ite_eq_left ((hmatch_iff (N + 2) Mmax 1 hMmax_ge1 le_rfl).mpr ⟨rfl, rfl, rfl⟩),
          Nat.choose_one_right]
        have hM_ne : (Mmax : ZMod p) ≠ 0 := by
          intro h0; exact hMmax_ndvd ((ZMod.natCast_eq_zero_iff Mmax p).mp h0)
        exact mul_ne_zero hMmax_ne hM_ne
      · intro r hr hr1
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro hEq
        exact hr1 ((hmatch_iff (N + 2) Mmax r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) le_rfl).mp hEq).2.2
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro m hm hne
      by_cases ham : a m = 0
      · dsimp only [termH]; rw [HahnSeries.coeff_sum]
        apply Finset.sum_eq_zero; intro r _
        rw [HahnSeries.coeff_single, ham, zero_mul]; split_ifs <;> rfl
      · have hm_le : m ≤ Mmax := hmax m hm ham
        dsimp only [termH]; rw [HahnSeries.coeff_sum]
        apply Finset.sum_eq_zero; intro r hr
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro hEq
        exact hne ((hmatch_iff (N + 2) m r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hm_le).mp hEq).2.1
    · intro hnot; exact (hnot hMmax_S1).elim
  rw [Finset.sum_eq_single (N + 2)] at hsum_zero
  · exact hcoeff_hit hsum_zero
  · intro n _ hne; exact hcoeff_ne n hne
  · intro hnot
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self (N + 2)) (le_max_right _ _))) hnot

/-- **HEADLINE THEOREM 3A (All-Prime, All-`N` Non-Leakage `PhiN p N` in `RCrit p`):**
For EVERY prime $p \ge 2$ and EVERY $N \ge 1$, the perfected non-APF critical tower ring
`RCrit p` satisfies the pure-ring $\exists\forall$ finite-layer non-leakage sentence `PhiN p N`,
witnessed explicitly by `y := toRCrit p 0 (phiNWitnessR1 p N)` $= t^{1/p^N}(1 + t^{1/p^{N+2}})^{-1}$! -/
theorem RCrit_satisfies_PhiN (p N : ℕ) [Fact p.Prime] (hN : 1 ≤ N) :
    PhiN p N (RCrit p) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  let tN : R1Quot p := monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w9 p N)
  let u : R1Quot p := monomR1 p (1 / (p : ℚ) ^ (N + 2)) (by positivity) (isZInvP_inv_pow_w9 p (N + 2))
  let y0 : R1Quot p := phiNWitnessR1 p N
  let y : RCrit p := toRCrit p 0 y0
  have hy0_mul : y0 * (1 + u) = tN := by
    dsimp only [y0, phiNWitnessR1]
    rw [mul_assoc, invOneAddMonom_mul p (N + 2), mul_one]
  have htN_pN : tN ^ (p ^ N) = 0 := by
    dsimp only [tN]; rw [monomR1_pow_w9]; unfold monomR1
    rw [← mkR1_zero, mkR1_eq_iff, tQ]
    intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
    have h1 : ((p ^ N : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) = 1 := by
      push_cast; field_simp [(pow_pos hp_pos N).ne']
    rw [h1]; linarith
  have htN_pred_ne : tN ^ (p ^ N - 1) ≠ 0 := by
    intro h0
    have h1le : 1 ≤ p ^ N := Nat.one_le_pow N p hp_pos_nat
    have hlt1 : ((p ^ N - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) < 1 := by
      rw [Nat.cast_sub h1le, Nat.cast_one, mul_one_div, div_lt_one (pow_pos hp_pos N)]
      push_cast; linarith
    dsimp only [tN] at h0; rw [monomR1_pow_w9] at h0
    have hc := congrArg (r1Coeff p (((p ^ N - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ N)) hlt1) h0
    unfold monomR1 at hc; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same, r1Coeff_zero] at hc
    exact one_ne_zero hc
  refine ⟨y, ?_, ?_, ?_⟩
  · dsimp only [y]; rw [← map_pow]
    have hy0_pN : y0 ^ (p ^ N) = 0 := by
      dsimp only [y0, phiNWitnessR1]; rw [mul_pow, htN_pN, zero_mul]
    rw [hy0_pN, map_zero]
  · intro h0
    dsimp only [y] at h0; rw [← map_pow, ← map_zero (toRCrit p 0)] at h0
    have hy0_0 := toRCrit_injective p 0 h0
    have hmul := congrArg (· * (1 + u) ^ (p ^ N - 1)) hy0_0
    rw [← mul_pow, hy0_mul, zero_mul] at hmul
    exact htN_pred_ne hmul
  · intro c ⟨z, hz⟩
    -- Step 1: Reduce `∑ c_k y^k` mod `Im(Q ↦ Q^p - y^{p^N - p^{N-1}} Q)` into `S1`-monomials!
    let S1 := (Finset.range (p ^ N)).filter (fun m => 1 ≤ m ∧ ¬ (p ∣ m))
    have hred_k : ∀ k : Fin (p ^ N),
        ∃ (dk : Fin (p ^ N) → ZMod p) (mk : ℕ), mk ∈ S1 ∧
          (∑ j : Fin (p ^ N), ((dk j).val : RCrit p) * y ^ (j : ℕ)) ^ p -
            y ^ (p ^ N - p ^ (N - 1)) * (∑ j : Fin (p ^ N), ((dk j).val : RCrit p) * y ^ (j : ℕ)) +
            y ^ (p ^ N - mk) = y ^ (k : ℕ) := by
      intro k
      obtain ⟨dk, mk, hm1, hmlt, hmnd, hdk⟩ :=
        rcrit_poly_monom_reduce p N hN y (p ^ N - (k : ℕ)) (by omega) (by omega)
      have hsub : p ^ N - (p ^ N - (k : ℕ)) = (k : ℕ) := by omega
      rw [hsub] at hdk
      exact ⟨dk, mk, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt, hm1, hmnd⟩, hdk⟩
    choose dk mk hmk_S1 hdk using hred_k
    let d : Fin (p ^ N) → ZMod p := fun j => ∑ k : Fin (p ^ N), c k * dk k j
    let a : ℕ → ZMod p := fun m => ∑ k : Fin (p ^ N), if mk k = m then c k else 0
    let Q : RCrit p := ∑ j : Fin (p ^ N), ((d j).val : RCrit p) * y ^ (j : ℕ)
    let Qk (k : Fin (p ^ N)) : RCrit p := ∑ j : Fin (p ^ N), ((dk k j).val : RCrit p) * y ^ (j : ℕ)
    have hQ_decomp : Q = ∑ k : Fin (p ^ N), ((c k).val : RCrit p) * Qk k := by
      have hcast_sum : ∀ (T : Finset (Fin (p ^ N))) (g : Fin (p ^ N) → ZMod p),
          (((∑ k ∈ T, g k).val : ℕ) : RCrit p) = ∑ k ∈ T, ((g k).val : RCrit p) := by
        intro T g; induction T using Finset.induction_on with
        | empty => simp
        | insert k T hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, rcrit_zmodCast_add, ih]
      dsimp only [Q, d]
      have hstep : ∀ j : Fin (p ^ N),
          (((∑ k : Fin (p ^ N), c k * dk k j).val : ℕ) : RCrit p) * y ^ (j : ℕ) =
            ∑ k : Fin (p ^ N), ((c k).val : RCrit p) * (((dk k j).val : RCrit p) * y ^ (j : ℕ)) := by
        intro j; rw [hcast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [rcrit_zmodCast_mul, mul_assoc]
      simp_rw [hstep]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [Qk]; rw [Finset.mul_sum]
    have hP_decomp : (∑ k : Fin (p ^ N), ((c k).val : RCrit p) * y ^ (k : ℕ)) =
        (Q ^ p - y ^ (p ^ N - p ^ (N - 1)) * Q) +
          ∑ m ∈ S1, ((a m).val : RCrit p) * y ^ (p ^ N - m) := by
      have h1 : Q ^ p - y ^ (p ^ N - p ^ (N - 1)) * Q =
          ∑ k : Fin (p ^ N), ((c k).val : RCrit p) * (Qk k ^ p - y ^ (p ^ N - p ^ (N - 1)) * Qk k) := by
        rw [hQ_decomp, rcrit_sum_pow_prime, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, rcrit_natCast_pow_prime]; ring
      have h2 : (∑ m ∈ S1, ((a m).val : RCrit p) * y ^ (p ^ N - m)) =
          ∑ k : Fin (p ^ N), ((c k).val : RCrit p) * y ^ (p ^ N - mk k) := by
        have hcast_sum : ∀ (T : Finset (Fin (p ^ N))) (g : Fin (p ^ N) → ZMod p),
            (((∑ k ∈ T, g k).val : ℕ) : RCrit p) = ∑ k ∈ T, ((g k).val : RCrit p) := by
          intro T g; induction T using Finset.induction_on with
          | empty => simp
          | insert k T hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, rcrit_zmodCast_add, ih]
        have hterm : ∀ m ∈ S1, ((a m).val : RCrit p) * y ^ (p ^ N - m) =
            ∑ k : Fin (p ^ N), if mk k = m then ((c k).val : RCrit p) * y ^ (p ^ N - m) else 0 := by
          intro m _; dsimp only [a]; rw [hcast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (mk k)]
        · simp
        · intro m _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot (hmk_S1 k)).elim
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_add, hdk k]
    -- Show `∀ m ∈ S1, a m = 0`; then `d` solves `PhiN` immediately!
    suffices hall0 : ∀ m ∈ S1, a m = 0 by
      refine ⟨d, ?_⟩
      have hrem0 : (∑ m ∈ S1, ((a m).val : RCrit p) * y ^ (p ^ N - m)) = 0 := by
        apply Finset.sum_eq_zero; intro m hm; rw [hall0 m hm]; simp
      rw [hP_decomp, hrem0, add_zero]
    -- Suppose some `a m ≠ 0` (`m ∈ S1`): rescale by `(1 + u)^{p^N}`, invoke `rcrit_AS_kernel_iff`, and finish by `r1_phiN_ray_contradiction`!
    by_contra hnot; push Not at hnot
    let Snz := S1.filter (fun m => a m ≠ 0)
    have hSnz : Snz.Nonempty := by
      rcases hnot with ⟨m, hmS1, hmne⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨hmS1, hmne⟩⟩
    set Mmax := Snz.max' hSnz
    have hMmax_mem : Mmax ∈ Snz := Finset.max'_mem Snz hSnz
    have hMmax_S1 : Mmax ∈ S1 := (Finset.mem_filter.mp hMmax_mem).1
    have hMmax_ne : a Mmax ≠ 0 := (Finset.mem_filter.mp hMmax_mem).2
    have hMmax_lt : Mmax < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hMmax_S1).1
    have hMmax_ge1 : 1 ≤ Mmax := (Finset.mem_filter.mp hMmax_S1).2.1
    have hMmax_ndvd : ¬ (p ∣ Mmax) := (Finset.mem_filter.mp hMmax_S1).2.2
    -- Set `z' := z - Q` and `w := z' * toRCrit p 0 ((1 + u) ^ (p ^ (N - 1)))`:
    let z' : RCrit p := z - Q
    have hz' : z' ^ p - y ^ (p ^ N - p ^ (N - 1)) * z' =
        ∑ m ∈ S1, ((a m).val : RCrit p) * y ^ (p ^ N - m) := by
      dsimp only [z']
      rw [rcrit_sub_pow_prime, mul_sub]
      rw [hP_decomp] at hz
      linear_combination hz
    let w : RCrit p := z' * toRCrit p 0 ((1 + u) ^ (p ^ (N - 1)))
    have hβ_eq : tN ^ (p ^ N - p ^ (N - 1)) = betaR1 p := by
      dsimp only [tN]; rw [monomR1_pow_w9]; unfold monomR1 betaR1; rw [mkR1_eq_iff]
      have hle : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right hp_pos_nat (by omega)
      have heq : ((p ^ N - p ^ (N - 1) : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) = 1 - 1 / (p : ℚ) := by
        rw [Nat.cast_sub hle]; push_cast
        have hpow : (p : ℚ) ^ N = (p : ℚ) ^ (N - 1) * (p : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel hN]
        rw [hpow]; field_simp [(pow_pos hp_pos (N - 1)).ne', hp_pos.ne']
      rw [heq]; exact truncEq_refl _
    have hE_eq : ∀ m ∈ S1, tN ^ (p ^ N - m) = poleMonom p N m := fun m hm => by
      have hmlt : m < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      rw [poleMonom_eq p N m hmlt.le]; dsimp only [tN]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
      have heq : ((p ^ N - m : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) = 1 - (m : ℚ) / (p : ℚ) ^ N := by
        rw [Nat.cast_sub hmlt.le]; push_cast; field_simp [(pow_pos hp_pos N).ne']
      rw [heq]; exact truncEq_refl _
    have hw_sol : w ^ p - toRCrit p 0 (betaR1 p) * w =
        toRCrit p 0 (∑ m ∈ S1, mkScalar p (a m) * (poleMonom p N m * (1 + u) ^ m)) := by
      have hmul := congrArg (· * toRCrit p 0 ((1 + u) ^ (p ^ N))) hz'
      have hpN_pow : ((1 + u) ^ (p ^ (N - 1))) ^ p = (1 + u) ^ (p ^ N) := by
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hN]
      have hlhs : (z' ^ p - y ^ (p ^ N - p ^ (N - 1)) * z') * toRCrit p 0 ((1 + u) ^ (p ^ N)) =
          w ^ p - toRCrit p 0 (betaR1 p) * w := by
        dsimp only [w]
        rw [sub_mul, mul_pow, ← map_pow (toRCrit p 0) ((1 + u) ^ (p ^ (N - 1))) p, hpN_pow]
        congr 1
        have hle : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right hp_pos_nat (by omega)
        have hsplit : p ^ N = (p ^ N - p ^ (N - 1)) + p ^ (N - 1) := by omega
        have hfac : y ^ (p ^ N - p ^ (N - 1)) * toRCrit p 0 ((1 + u) ^ (p ^ N - p ^ (N - 1))) =
            toRCrit p 0 (betaR1 p) := by
          dsimp only [y]
          rw [← map_pow, ← map_mul, ← mul_pow, hy0_mul, hβ_eq]
        calc y ^ (p ^ N - p ^ (N - 1)) * z' * toRCrit p 0 ((1 + u) ^ (p ^ N))
            = y ^ (p ^ N - p ^ (N - 1)) * z' *
                (toRCrit p 0 ((1 + u) ^ (p ^ N - p ^ (N - 1))) * toRCrit p 0 ((1 + u) ^ (p ^ (N - 1)))) := by
              rw [← map_mul, ← pow_add, ← hsplit]
          _ = (y ^ (p ^ N - p ^ (N - 1)) * toRCrit p 0 ((1 + u) ^ (p ^ N - p ^ (N - 1)))) *
                (z' * toRCrit p 0 ((1 + u) ^ (p ^ (N - 1)))) := by ring
          _ = toRCrit p 0 (betaR1 p) * (z' * toRCrit p 0 ((1 + u) ^ (p ^ (N - 1)))) := by rw [hfac]
      have hrhs : (∑ m ∈ S1, ((a m).val : RCrit p) * y ^ (p ^ N - m)) * toRCrit p 0 ((1 + u) ^ (p ^ N)) =
          toRCrit p 0 (∑ m ∈ S1, mkScalar p (a m) * (poleMonom p N m * (1 + u) ^ m)) := by
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlt : m < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        have hsplit : p ^ N = (p ^ N - m) + m := by omega
        have hsc : ((a m).val : RCrit p) = toRCrit p 0 (mkScalar p (a m)) := by
          rw [← map_natCast (toRCrit p 0), mkScalar_natCast_w9, ZMod.natCast_zmod_val]
        rw [hsc, map_mul, map_mul, mul_assoc]
        congr 1
        dsimp only [y]
        rw [← map_pow, ← map_mul, ← map_mul]
        congr 1
        calc y0 ^ (p ^ N - m) * (1 + u) ^ (p ^ N)
            = y0 ^ (p ^ N - m) * ((1 + u) ^ (p ^ N - m) * (1 + u) ^ m) := by
              conv_lhs => arg 2; rw [hsplit, pow_add]
          _ = (y0 * (1 + u)) ^ (p ^ N - m) * (1 + u) ^ m := by rw [mul_pow]; ring
          _ = tN ^ (p ^ N - m) * (1 + u) ^ m := by rw [hy0_mul]
          _ = poleMonom p N m * (1 + u) ^ m := by rw [hE_eq m hm]
      rw [hlhs, hrhs] at hmul; exact hmul
    obtain ⟨lam, hlam⟩ := (rcrit_AS_kernel_iff p _).mp ⟨w, hw_sol⟩
    exact r1_phiN_ray_contradiction p N hN a lam Mmax hMmax_ge1 hMmax_lt hMmax_ndvd hMmax_ne
      (fun m hm ham => Finset.le_max' Snz m (Finset.mem_filter.mpr ⟨hm, ham⟩)) hlam

/-- **Explicit Non-Splitting of `alpha0R1 p` in `RCrit p` (All Primes $p \ge 2$):**
At $\alpha_0 = t^{1/p}(1 + t^{1/p^3})^{-1}$, the critical equation
$z^p - \alpha_0^{p-1} z = 1$ has NO solution in `RCrit p`! -/
theorem RCrit_alpha0_not_split (p : ℕ) [Fact p.Prime] :
    ¬ ∃ z : RCrit p, z ^ p - (toRCrit p 0 (alpha0R1 p)) ^ (p - 1) * z = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  rintro ⟨z, hz⟩
  let u := monomR1 p (1 / (p : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w9 p 3)
  let t1 := monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1)
  have hα_mul : alpha0R1 p * (1 + u) = t1 := by
    dsimp only [alpha0R1, phiNWitnessR1]
    rw [mul_assoc, invOneAddMonom_mul p 3, mul_one]
  let w : RCrit p := z * toRCrit p 0 (1 + u)
  have hβ : t1 ^ (p - 1) = betaR1 p := by
    dsimp only [t1]; rw [monomR1_pow_w9]; unfold monomR1 betaR1; rw [mkR1_eq_iff]
    have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 1) = 1 - 1 / (p : ℚ) := by
      rw [pow_one, Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]; field_simp [hp_pos.ne']
    rw [heq]; exact truncEq_refl _
  have hw_sol : w ^ p - toRCrit p 0 (betaR1 p) * w = toRCrit p 0 ((1 + u) ^ p) := by
    have hmul := congrArg (· * toRCrit p 0 ((1 + u) ^ p)) hz
    rw [one_mul, sub_mul] at hmul
    have hlhs : z ^ p * toRCrit p 0 ((1 + u) ^ p) = w ^ p := by
      dsimp only [w]; rw [mul_pow, ← map_pow]
    have hrhs : (toRCrit p 0 (alpha0R1 p)) ^ (p - 1) * z * toRCrit p 0 ((1 + u) ^ p) =
        toRCrit p 0 (betaR1 p) * w := by
      have hsplit : p = (p - 1) + 1 := by have := hp_prime.two_le; omega
      have hfac : (toRCrit p 0 (alpha0R1 p)) ^ (p - 1) * toRCrit p 0 ((1 + u) ^ (p - 1)) =
          toRCrit p 0 (betaR1 p) := by
        rw [← map_pow, ← map_mul, ← mul_pow, hα_mul, hβ]
      calc (toRCrit p 0 (alpha0R1 p)) ^ (p - 1) * z * toRCrit p 0 ((1 + u) ^ p)
          = (toRCrit p 0 (alpha0R1 p)) ^ (p - 1) * z *
              (toRCrit p 0 ((1 + u) ^ (p - 1)) * toRCrit p 0 (1 + u)) := by
            rw [← map_mul, ← pow_succ, Nat.sub_add_cancel hp_prime.one_lt.le]
        _ = ((toRCrit p 0 (alpha0R1 p)) ^ (p - 1) * toRCrit p 0 ((1 + u) ^ (p - 1))) *
              (z * toRCrit p 0 (1 + u)) := by ring
        _ = toRCrit p 0 (betaR1 p) * w := by rw [hfac]
    rwa [hlhs, hrhs] at hmul
  obtain ⟨lam, hlam⟩ := (rcrit_AS_kernel_iff p _).mp ⟨w, hw_sol⟩
  -- Wait: `(1 + u)^p = 1 + u^p = 1 + t^{1/p^2}`, and `1 - topEndR1 p 1 ∈ InH p`!
  -- Actually even simpler: multiply `z^p - α_0^(p-1) z = 1`? Wait: `1 + u^p = 1 + t^{1/p^2} = (1 - beta) + (beta + u^p)`?
  -- No! Use `R1_finite_ray_shift p 1` directly: `1 - betaR1 p ∈ InH p`, and `1 = 1 + 0`, so `(1 + u)^p = 1 + t^{1/p^2}`
  -- has `t^{1/p^2} = poleMonom p 2 (p^2 - 1)` which has ray `δ0 = p^2 - 1 ≥ 3` (`¬ p ∣ (p^2 - 1)`)!!
  have h1up : (1 + u) ^ p = 1 + monomR1 p (1 / (p : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w9 p 2) := by
    have _ : CharP (R1Quot p) p := R1Quot_charP p
    rw [add_pow_char, one_pow]
    congr 1; dsimp only [u]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
    have heq : (p : ℚ) * (1 / (p : ℚ) ^ 3) = 1 / (p : ℚ) ^ 2 := by
      rw [pow_succ (p : ℚ) 2]; field_simp [hp_pos.ne', (pow_pos hp_pos 2).ne']
    rw [heq]; exact truncEq_refl _
  rw [h1up] at hlam
  -- `1 + t^{1/p^2} - mkScalar p lam` is `mkR1` of `HahnSeries.single 0 (1 - lam) + tQ p (1/p^2)`!
  let cH : HSeries p := HahnSeries.single (0 : ℚ) (1 - lam) + tQ p (1 / (p : ℚ) ^ 2)
  have hcH_in : InR1 p cH :=
    inR1_add (inR1_single le_rfl (isZInvP_zero p) (1 - lam))
      (inR1_single (by positivity) (isZInvP_inv_pow_w9 p 2) 1)
  have hcH_mk : 1 + monomR1 p (1 / (p : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w9 p 2) - mkScalar p lam =
      mkR1 p cH hcH_in := by
    have h1sc : (1 : R1Quot p) - mkScalar p lam = mkScalar p (1 - lam) := by
      rw [mkScalar_sub_w9, mkScalar_one]
    have hrew : 1 + monomR1 p (1 / (p : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w9 p 2) - mkScalar p lam =
        mkScalar p (1 - lam) + monomR1 p (1 / (p : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w9 p 2) := by
      rw [← h1sc]; ring
    rw [hrew]; unfold mkScalar monomR1; rw [← mkR1_add]
  rw [hcH_mk, inH_mkR1_iff] at hlam
  rcases hlam with ⟨zH, hzH_in, htr⟩
  -- Evaluate `asOp_telescoping_ray_sum` at `δ0 := ((p^2 - 1 : ℕ) : ℚ)` (note `1 - δ0 / p^2 = 1 / p^2`!)
  let Rstar : ℕ := p ^ 2 - 1
  have hRstar_ge3 : 3 ≤ Rstar := by
    have h4 : 4 ≤ p ^ 2 := by have := hp_prime.two_le; nlinarith
    dsimp only [Rstar]; omega
  have hRstar_ndvd : ¬ (p ∣ Rstar) := by
    intro hdvd
    have hp2 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
    have h1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp2 hdvd
      have : 1 ≤ p ^ 2 := by have := hp_prime.two_le; nlinarith
      rwa [show p ^ 2 - Rstar = 1 by dsimp only [Rstar]; omega] at hsub
    exact hp_prime.not_dvd_one h1
  let δ0 : ℚ := (Rstar : ℚ)
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  have hδ0_lo : (1 : ℚ) / (p : ℚ) < δ0 := by
    have h1p : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
    have h3 : (3 : ℚ) ≤ (Rstar : ℚ) := by exact_mod_cast hRstar_ge3
    dsimp only [δ0]; linarith
  obtain ⟨M0, hM0⟩ := asOp_telescoping_ray_sum p hzH_in htr hδ0_lo
  let M := max M0 3
  have hsum_zero : ∑ n ∈ Finset.range M, cH.coeff (1 - δ0 / (p : ℚ) ^ n) = 0 :=
    hM0 M (le_max_left _ _)
  have h0_ne : ∀ n : ℕ, (0 : ℚ) ≠ 1 - δ0 / (p : ℚ) ^ n := by
    intro n hEq
    have h1 : (Rstar : ℚ) = (p : ℚ) ^ n := by
      have hdiv : δ0 / (p : ℚ) ^ n = 1 := by linarith
      have h2 := (div_eq_one_iff_eq (pow_pos hp_pos n).ne').mp hdiv
      simpa only [δ0] using h2
    have hnat : Rstar = p ^ n := by exact_mod_cast h1
    cases n with
    | zero => simp at hnat; omega
    | succ n' => exact hRstar_ndvd (hnat ▸ dvd_pow_self p (Nat.succ_ne_zero n'))
  have hhit_iff : ∀ n : ℕ, (1 / (p : ℚ) ^ 2 = 1 - δ0 / (p : ℚ) ^ n) ↔ n = 2 := by
    intro n
    have hδeq : δ0 = (p : ℚ) ^ 2 - 1 := by
      dsimp only [δ0, Rstar]
      have : 1 ≤ p ^ 2 := by have := hp_prime.two_le; nlinarith
      rw [Nat.cast_sub this]; push_cast; rfl
    constructor
    · intro hEq
      have h1 : δ0 / (p : ℚ) ^ n = δ0 / (p : ℚ) ^ 2 := by
        rw [hδeq] at hEq ⊢; field_simp [(pow_pos hp_pos 2).ne'] at hEq ⊢; linarith
      have hδpos : (0 : ℚ) < δ0 := by linarith [div_pos one_pos hp_pos]
      have hpow : (p : ℚ) ^ n = (p : ℚ) ^ 2 := by
        have hm := (div_eq_div_iff (pow_pos hp_pos n).ne' (pow_pos hp_pos 2).ne').mp h1
        exact (mul_left_cancel₀ hδpos.ne' hm).symm
      exact pow_right_injective₀ hp_pos hp_gt1.ne' hpow
    · rintro rfl; rw [hδeq]; field_simp [(pow_pos hp_pos 2).ne']; ring
  rw [Finset.sum_eq_single 2] at hsum_zero
  · dsimp only [cH] at hsum_zero
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (h0_ne 2).symm, zero_add,
      tQ, HahnSeries.coeff_single, ite_eq_left ((hhit_iff 2).mpr rfl).symm] at hsum_zero
    exact one_ne_zero hsum_zero
  · intro n _ hn2
    dsimp only [cH]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (h0_ne n).symm, zero_add,
      tQ, HahnSeries.coeff_single, ite_eq_right (fun h => hn2 ((hhit_iff n).mp h.symm))]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by norm_num : 2 < 3) (le_max_right _ _))) hnot

/-- **HEADLINE THEOREM 3B (All-Prime `RCrit p ⊨ ThetaAS p`, Unconditional for ALL Primes $p \ge 2$!):**
Upgrades Wave 8's `RCrit_satisfies_ThetaAS_2` from $p = 2$ to ALL primes $p \ge 2$, witnessed
explicitly by `toRCrit p 0 (alpha0R1 p)` $= t^{1/p}(1 + t^{1/p^3})^{-1}$! -/
theorem RCrit_satisfies_ThetaAS (p : ℕ) [Fact p.Prime] : ThetaAS p (RCrit p) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨toRCrit p 0 (alpha0R1 p), ?_, fun z hz => RCrit_alpha0_not_split p ⟨z, hz⟩⟩
  rw [← map_pow]
  have hαp : (alpha0R1 p) ^ p = 0 := by
    dsimp only [alpha0R1, phiNWitnessR1]
    rw [mul_pow]
    have ht1p : (monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1)) ^ p = 0 := by
      rw [monomR1_pow_w9]; unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff, tQ]
      intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
      have h1 : (p : ℚ) * (1 / (p : ℚ) ^ 1) = 1 := by rw [pow_one]; field_simp [hp_pos.ne']
      rw [h1]; linarith
    rw [ht1p, zero_mul]
  rw [hαp, map_zero]

/-! ### Part 3C: All-Prime, All-Degree Irreducible Frobenius-Moore Survival (`ThetaFrob p f`) -/

/-- Existence of a monic irreducible polynomial over `ZMod p` of EVERY degree `d ≥ 1`
(via primitive generator of `GaloisField p d`; verified helper from `@helper-bee` `#74`). -/
theorem exists_monic_irreducible_zmod_of_deg (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∃ f : Polynomial (ZMod p), f.Monic ∧ Irreducible f ∧ f.natDegree = d := by
  have hd0 : d ≠ 0 := by omega
  let K := GaloisField p d
  have hfinrank : Module.finrank (ZMod p) K = d := GaloisField.finrank p hd0
  have : Finite K := Module.finite_of_finite (ZMod p)
  rcases IsCyclic.exists_generator (α := Kˣ) with ⟨u, hu⟩
  let α : K := u.val
  have hadj : IntermediateField.adjoin (ZMod p) ({α} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    · rcases hu (Units.mk0 x hx) with ⟨k, hk⟩
      have hx_eq : x = α ^ k := by
        have hval := congrArg Units.val hk
        simpa [α] using hval.symm
      rw [hx_eq]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) α) k
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly (ZMod p) α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hadj]
  rw [IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hfinrank]

/-- In `AdjoinRoot f` for any irreducible `f : Polynomial (ZMod p)` of degree `≥ 2`,
`(1 - ω⁻¹)^K ≠ 0` for all `K : ℕ` (verified helper from `@helper-bee` `#74`). -/
theorem adjoinRoot_one_sub_inv_pow_ne_zero (p : ℕ) [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree) (K : ℕ) :
    letI : Fact (Irreducible f) := ⟨hf⟩
    ((1 : AdjoinRoot f) - (AdjoinRoot.root f)⁻¹) ^ K ≠ 0 := by
  have : Fact (Irreducible f) := ⟨hf⟩
  refine pow_ne_zero K ?_
  intro hsub
  have hinv : (AdjoinRoot.root f)⁻¹ = 1 := (sub_eq_zero.mp hsub).symm
  have hroot_ne : AdjoinRoot.root f ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hinv
    exact zero_ne_one hinv
  have hroot_eq : AdjoinRoot.root f = 1 := by
    have := congrArg Inv.inv hinv
    simpa using this
  have hmk0 : AdjoinRoot.mk f (Polynomial.X - Polynomial.C 1) = 0 := by
    rw [map_sub, map_one]
    change AdjoinRoot.root f - 1 = 0
    rw [hroot_eq, sub_self]
  have hdvd : f ∣ Polynomial.X - Polynomial.C 1 := AdjoinRoot.mk_eq_zero.mp hmk0
  have hX1_ne : (Polynomial.X - Polynomial.C 1 : Polynomial (ZMod p)) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero 1
  have hle : f.natDegree ≤ (Polynomial.X - Polynomial.C 1 : Polynomial (ZMod p)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hX1_ne
  rw [Polynomial.natDegree_X_sub_C] at hle
  omega

/-- Pure-ring $\exists\forall$ degree-$p^d$ irreducible Frobenius-Moore sentence `ThetaFrob p f R`:
for $f(X) = \sum_{i=0}^d c_i X^i \in \mathbb{F}_p[X]$ irreducible of degree $d \ge 2$,
asserts $\exists \alpha,\, \alpha^{p^d} = 0 \land \forall z,\, \sum_{i=0}^d c_i \alpha^{p^d - p^i} z^{p^i} \ne 1$.
(At $p = 2, f(X) = X^2 + X + 1$, this is literally `ThetaMoore4`!) -/
def ThetaFrob (p : ℕ) (f : Polynomial (ZMod p)) (R : Type*) [CommRing R] : Prop :=
  ∃ α : R, α ^ (p ^ f.natDegree) = 0 ∧
    ∀ z : R,
      (∑ i ∈ Finset.range (f.natDegree + 1),
        ((f.coeff i).val : R) * α ^ (p ^ f.natDegree - p ^ i) * z ^ (p ^ i)) ≠ 1

private theorem hahn_coeff_pow_prime_iter_w9 (p : ℕ) [Fact p.Prime] (i : ℕ) (g : HSeries p) (q : ℚ) :
    (g ^ (p ^ i)).coeff q = g.coeff (q / (p : ℚ) ^ i) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  induction i generalizing q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, hahn_coeff_pow_prime p (g ^ (p ^ i)) q, ih, div_div, pow_succ]
    congr 1; ring

private theorem hseries_sum_pow_prime_iter_w9 {ι : Type*} (p : ℕ) [Fact p.Prime] (i : ℕ)
    (s : Finset ι) (g : ι → HSeries p) :
    (∑ a ∈ s, g a) ^ (p ^ i) = ∑ a ∈ s, (g a) ^ (p ^ i) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih]
    have hsum_p : ∀ (T : Finset ι) (h : ι → HSeries p), (∑ a ∈ T, h a) ^ p = ∑ a ∈ T, (h a) ^ p := by
      classical
      intro T h; induction T using Finset.induction_on with
      | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
      | insert a T ha ihT => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ihT]
    rw [hsum_p]
    refine Finset.sum_congr rfl fun a _ => by rw [← pow_mul, ← pow_succ]

private theorem zmod_pow_prime_iter_w9 (p : ℕ) [Fact p.Prime] (i : ℕ) (c : ZMod p) :
    c ^ (p ^ i) = c := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- **HEADLINE THEOREM 3C (All-Prime, All-Degree Irreducible Frobenius Survival in `RCrit p`):**
For EVERY prime $p \ge 2$ and EVERY irreducible polynomial $f \in \mathbb{F}_p[X]$ of degree
$d = f.\mathrm{natDegree} \ge 2$, the perfected non-APF critical tower ring `RCrit p` satisfies
`ThetaFrob p f (RCrit p)` (witnessed directly by `toRCrit p 0 (t^{1/p^d})` via `pascalPN p d K`
cancellation and the invertible factor $(1 - \omega^{-1})^K \ne 0$ in `AdjoinRoot f`)! -/
theorem RCrit_satisfies_ThetaFrob (p : ℕ) [Fact p.Prime]
    (f : Polynomial (ZMod p)) (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree) :
    ThetaFrob p f (RCrit p) := by
  classical
  have : Fact (Irreducible f) := ⟨hf⟩
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  set d := f.natDegree
  let td : R1Quot p := monomR1 p (1 / (p : ℚ) ^ d) (by positivity) (isZInvP_inv_pow_w9 p d)
  refine ⟨toRCrit p 0 td, ?_, ?_⟩
  · rw [← map_pow]
    have htd0 : td ^ (p ^ d) = 0 := by
      dsimp only [td]; rw [monomR1_pow_w9]; unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff, tQ]
      intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
      have h1 : ((p ^ d : ℕ) : ℚ) * (1 / (p : ℚ) ^ d) = 1 := by
        push_cast; field_simp [(pow_pos hp_pos d).ne']
      rw [h1]; linarith
    rw [htd0, map_zero]
  · intro z hz
    rcases exists_toRCrit p z with ⟨K, z₀, rfl⟩
    have hαK : toRCrit p 0 td = toRCrit p K (asExtIter p K td) := by
      change mkRCrit p 0 td = mkRCrit p K (asExtIter p K td)
      rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
    have hEq_rcrit : toRCrit p K (∑ i ∈ Finset.range (d + 1),
        mkScalar p (f.coeff i) * (asExtIter p K td) ^ (p ^ d - p ^ i) * z₀ ^ (p ^ i)) =
        toRCrit p K 1 := by
      rw [map_sum, map_one]
      have hterm : ∀ i ∈ Finset.range (d + 1),
          toRCrit p K (mkScalar p (f.coeff i) * (asExtIter p K td) ^ (p ^ d - p ^ i) * z₀ ^ (p ^ i)) =
          ((f.coeff i).val : RCrit p) * (toRCrit p 0 td) ^ (p ^ d - p ^ i) * (toRCrit p K z₀) ^ (p ^ i) := by
        intro i _
        rw [map_mul, map_mul, map_pow, map_pow, ← hαK]
        congr 2
        symm
        rw [← map_natCast (toRCrit p K), mkScalar_natCast_w9, ZMod.natCast_zmod_val]
      rw [Finset.sum_congr rfl hterm]
      exact hz
    have hEq := toRCrit_injective p K hEq_rcrit
    -- Multiply both sides by `(pascalPN p d K) ^ (p ^ d)` and set `w := z₀ * pascalPN p d K`!
    let P : R1Quot p := pascalPN p d K
    let w : R1Quot p := z₀ * P
    have hcancel : asExtIter p K td * P = td := asExtIter_invPow_mul_pascalPN p d K
    have hw_eq : (∑ i ∈ Finset.range (d + 1),
        mkScalar p (f.coeff i) * td ^ (p ^ d - p ^ i) * w ^ (p ^ i)) = P ^ (p ^ d) := by
      have hmul := congrArg (· * P ^ (p ^ d)) hEq
      rw [one_mul, Finset.sum_mul] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpi_le : p ^ i ≤ p ^ d := Nat.pow_le_pow_right hp_pos_nat hi_le
      have hsplit : p ^ d = (p ^ d - p ^ i) + p ^ i := by omega
      dsimp only [w]
      calc mkScalar p (f.coeff i) * td ^ (p ^ d - p ^ i) * (z₀ * P) ^ (p ^ i)
          = mkScalar p (f.coeff i) * (asExtIter p K td * P) ^ (p ^ d - p ^ i) * (z₀ * P) ^ (p ^ i) := by
            rw [hcancel]
        _ = mkScalar p (f.coeff i) * (asExtIter p K td) ^ (p ^ d - p ^ i) * z₀ ^ (p ^ i) *
              (P ^ (p ^ d - p ^ i) * P ^ (p ^ i)) := by rw [mul_pow, mul_pow]; ring
        _ = mkScalar p (f.coeff i) * (asExtIter p K td) ^ (p ^ d - p ^ i) * z₀ ^ (p ^ i) *
              P ^ (p ^ d) := by rw [← pow_add, ← hsplit]
    -- Lift `w` to `HSeries p` representative `fw.1`!
    rcases Quotient.exists_rep w with ⟨fw, hfw⟩
    have hfw_in : InR1 p fw.1 := fw.2
    have hfw_mk : w = mkR1 p fw.1 hfw_in := hfw.symm
    let pK : HSeries p :=
      ∑ j ∈ Finset.range (K + 1),
        HahnSeries.single (1 - (1 : ℚ) / (p : ℚ) ^ j)
          ((-1 : ZMod p) ^ j * ((K.choose j : ℕ) : ZMod p))
    have hpK_eq : (pascalPNH p d K) ^ (p ^ d) = pK := by
      unfold pascalPNH
      rw [hseries_sum_pow_prime_iter_w9 p d]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [HahnSeries.single_pow, nsmul_eq_mul, zmod_pow_prime_iter_w9 p d]
      have hexp : ((p ^ d : ℕ) : ℚ) * (((1 : ℚ) - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ d) =
          1 - 1 / (p : ℚ) ^ j := by
        push_cast; exact mul_div_cancel₀ _ (pow_pos hp_pos d).ne'
      rw [hexp]
    have hpK_in : InR1 p pK := by rw [← hpK_eq]; exact inR1_pow (pascalPNH_inR1 p d K) (p ^ d)
    have htd_pow : ∀ i ∈ Finset.range (d + 1),
        td ^ (p ^ d - p ^ i) =
          mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ) ^ (d - i)))
            (inR1_single (by
              have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (d - i) := one_le_pow₀ hp_gt1.le
              have h2 : (1 : ℚ) / (p : ℚ) ^ (d - i) ≤ 1 := by
                rw [div_le_one (pow_pos hp_pos _)]; exact h1
              linarith) (isZInvP_sub (isZInvP_one p) ⟨1, d - i, by simp⟩) 1) := by
      intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpi_le : p ^ i ≤ p ^ d := Nat.pow_le_pow_right hp_pos_nat hi_le
      dsimp only [td]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
      have heq : ((p ^ d - p ^ i : ℕ) : ℚ) * (1 / (p : ℚ) ^ d) = 1 - 1 / (p : ℚ) ^ (d - i) := by
        rw [Nat.cast_sub hpi_le]; push_cast
        have hpow : (p : ℚ) ^ d = (p : ℚ) ^ i * (p : ℚ) ^ (d - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi_le]
        rw [hpow]; field_simp [(pow_pos hp_pos i).ne', (pow_pos hp_pos (d - i)).ne']
      rw [heq]; exact truncEq_refl _
    let lhsH : HSeries p :=
      ∑ i ∈ Finset.range (d + 1),
        HahnSeries.single (1 - (1 : ℚ) / (p : ℚ) ^ (d - i)) (f.coeff i) * fw.1 ^ (p ^ i)
    have hlhsH_in : InR1 p lhsH := by
      apply inR1_sum; intro i _
      refine inR1_mul (inR1_single ?_ (isZInvP_sub (isZInvP_one p) ⟨1, d - i, by simp⟩) _) (inR1_pow hfw_in _)
      have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (d - i) := one_le_pow₀ hp_gt1.le
      have h2 : (1 : ℚ) / (p : ℚ) ^ (d - i) ≤ 1 := by
        rw [div_le_one (pow_pos hp_pos _)]; exact h1
      linarith
    have htr : TruncEq lhsH pK := by
      have hlhs_mk : (∑ i ∈ Finset.range (d + 1),
          mkScalar p (f.coeff i) * td ^ (p ^ d - p ^ i) * w ^ (p ^ i)) = mkR1 p lhsH hlhsH_in := by
        have hind : ∀ T : Finset ℕ, (hT : T ⊆ Finset.range (d + 1)) →
            (∑ i ∈ T, mkScalar p (f.coeff i) * td ^ (p ^ d - p ^ i) * w ^ (p ^ i)) =
              mkR1 p (∑ i ∈ T, HahnSeries.single (1 - (1 : ℚ) / (p : ℚ) ^ (d - i)) (f.coeff i) * fw.1 ^ (p ^ i))
                (inR1_sum T _ fun i _ => inR1_mul (inR1_single (by
                  have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (d - i) := one_le_pow₀ hp_gt1.le
                  have h2 : (1 : ℚ) / (p : ℚ) ^ (d - i) ≤ 1 := by
                    rw [div_le_one (pow_pos hp_pos _)]; exact h1
                  linarith) (isZInvP_sub (isZInvP_one p) ⟨1, d - i, by simp⟩) _) (inR1_pow hfw_in _)) := by
          intro T; induction T using Finset.induction_on with
          | empty => intro _; simp [mkR1_zero]
          | insert i T hi ih =>
            intro hT
            rw [Finset.sum_insert hi, ih (Finset.Subset.trans (Finset.subset_insert i T) hT)]
            have h1 : mkScalar p (f.coeff i) * td ^ (p ^ d - p ^ i) * w ^ (p ^ i) =
                mkR1 p (HahnSeries.single (1 - (1 : ℚ) / (p : ℚ) ^ (d - i)) (f.coeff i) * fw.1 ^ (p ^ i))
                  (inR1_mul (inR1_single (by
                    have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (d - i) := one_le_pow₀ hp_gt1.le
                    have h2 : (1 : ℚ) / (p : ℚ) ^ (d - i) ≤ 1 := by
                      rw [div_le_one (pow_pos hp_pos _)]; exact h1
                    linarith) (isZInvP_sub (isZInvP_one p) ⟨1, d - i, by simp⟩) _) (inR1_pow hfw_in _)) := by
              rw [htd_pow i (hT (Finset.mem_insert_self i T)), hfw_mk]
              unfold mkScalar
              rw [← mkR1_pow, ← mkR1_mul, ← mkR1_mul, mkR1_eq_iff, tQ, HahnSeries.single_mul_single,
                zero_add, mul_one]
              exact truncEq_refl _
            rw [h1, ← mkR1_add, mkR1_eq_iff, Finset.sum_insert hi]; exact truncEq_refl _
        exact hind (Finset.range (d + 1)) (Finset.Subset.refl _)
      have hrhs_mk : P ^ (p ^ d) = mkR1 p pK hpK_in := by
        dsimp only [P]; unfold pascalPN
        rw [← mkR1_pow, mkR1_eq_iff, hpK_eq]; exact truncEq_refl _
      rw [hlhs_mk, hrhs_mk, mkR1_eq_iff] at hw_eq
      exact hw_eq
    -- Now evaluate the `AdjoinRoot f`-valued ray functional `Φ_f(h) = ∑_{n < M} of(h.coeff (1 - 1/p^n)) * ω⁻¹^n`!
    let ω : AdjoinRoot f := AdjoinRoot.root f
    have hω_ne : ω ≠ 0 := by
      intro h0
      have hmk0 : AdjoinRoot.mk f Polynomial.X = 0 := h0
      have hdvd : f ∣ Polynomial.X := AdjoinRoot.mk_eq_zero.mp hmk0
      have hle : f.natDegree ≤ (Polynomial.X : Polynomial (ZMod p)).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
      rw [Polynomial.natDegree_X] at hle; omega
    -- Choose cutoff `M > K + d` above all `m` with `1/p^d - 1/p^m ∈ fw.1.support`!
    have hex_M : ∃ M0 : ℕ, ∀ m ≥ M0, fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m) = 0 := by
      have hsub_fin : (Set.range (fun m : ℕ => 1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m) ∩ fw.1.support).Finite :=
        hfw_in.2.subset Set.inter_subset_right
      have hinj : Function.Injective (fun m : ℕ => 1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m) := by
        intro m₁ m₂ hEq
        have hdiv : (1 : ℚ) / (p : ℚ) ^ m₁ = 1 / (p : ℚ) ^ m₂ := by linarith
        have hpow : (p : ℚ) ^ m₁ = (p : ℚ) ^ m₂ := by
          simpa [one_div] using hdiv
        exact pow_right_injective₀ hp_pos hp_gt1.ne' hpow
      have hpre_fin : ({m : ℕ | 1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m ∈ fw.1.support}).Finite := by
        refine Set.Finite.preimage (Set.injOn_of_injective hinj) hsub_fin |>.subset ?_
        intro m hm; exact ⟨⟨m, rfl⟩, hm⟩
      refine ⟨(hpre_fin.toFinset.sup id) + 1, fun m hm => ?_⟩
      by_contra hne
      have hmem : m ∈ hpre_fin.toFinset := hpre_fin.mem_toFinset.mpr ((HahnSeries.mem_support _ _).mpr hne)
      have hle : m ≤ hpre_fin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    rcases hex_M with ⟨M0, hM0⟩
    let M := max M0 (K + d + 1)
    -- Equality of the ray functional on `lhsH` and `pK`:
    have hray_eq : (∑ n ∈ Finset.range M, (AdjoinRoot.of f) (lhsH.coeff (1 - 1 / (p : ℚ) ^ n)) * ω⁻¹ ^ n) =
        ∑ n ∈ Finset.range M, (AdjoinRoot.of f) (pK.coeff (1 - 1 / (p : ℚ) ^ n)) * ω⁻¹ ^ n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      have hlt1 : 1 - (1 : ℚ) / (p : ℚ) ^ n < 1 := by
        linarith [div_pos one_pos (pow_pos hp_pos n)]
      rw [htr _ hlt1]
    -- Part 1: LHS ray sum = `aeval ω f * (...) = 0`!
    have hlhs_zero : (∑ n ∈ Finset.range M, (AdjoinRoot.of f) (lhsH.coeff (1 - 1 / (p : ℚ) ^ n)) * ω⁻¹ ^ n) = 0 := by
      have hcoeff_lhs : ∀ n : ℕ, lhsH.coeff (1 - 1 / (p : ℚ) ^ n) =
          ∑ i ∈ Finset.range (d + 1), f.coeff i * fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ (n + i)) := by
        intro n; dsimp only [lhsH]; rw [HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [HahnSeries.coeff_single_mul, hahn_coeff_pow_prime_iter_w9 p i]
        congr 2
        have hpow_d : (p : ℚ) ^ d = (p : ℚ) ^ (d - i) * (p : ℚ) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        rw [pow_add (p : ℚ) n i, hpow_d]
        field_simp [(pow_pos hp_pos (d - i)).ne', (pow_pos hp_pos i).ne', (pow_pos hp_pos n).ne']
        ring
      simp_rw [hcoeff_lhs, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      let B : AdjoinRoot f :=
        ∑ m ∈ Finset.range M, (AdjoinRoot.of f) (fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m)) * ω⁻¹ ^ m
      have hinner : ∀ i ∈ Finset.range (d + 1),
          (∑ n ∈ Finset.range M,
            (AdjoinRoot.of f) (f.coeff i * fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ (n + i))) * ω⁻¹ ^ n) =
          (AdjoinRoot.of f) (f.coeff i) * ω ^ i * B := by
        intro i hi
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hterm_rew : ∀ n : ℕ,
            (AdjoinRoot.of f) (f.coeff i * fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ (n + i))) * ω⁻¹ ^ n =
            (AdjoinRoot.of f) (f.coeff i) * ω ^ i *
              ((AdjoinRoot.of f) (fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ (n + i))) * ω⁻¹ ^ (n + i)) := by
          intro n; rw [map_mul, pow_add ω⁻¹ n i]
          have hω_inv : ω ^ i * ω⁻¹ ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hω_ne, one_pow]
          calc (AdjoinRoot.of f) (f.coeff i) * (AdjoinRoot.of f) (fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ (n + i))) * ω⁻¹ ^ n
              = (AdjoinRoot.of f) (f.coeff i) * (ω ^ i * ω⁻¹ ^ i) *
                  ((AdjoinRoot.of f) (fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ (n + i))) * ω⁻¹ ^ n) := by
                rw [hω_inv, mul_one]; ring
            _ = (AdjoinRoot.of f) (f.coeff i) * ω ^ i *
                  ((AdjoinRoot.of f) (fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ (n + i))) * (ω⁻¹ ^ n * ω⁻¹ ^ i)) := by
                ring
        simp_rw [hterm_rew, ← Finset.mul_sum]
        congr 1
        -- Reindex `m = n + i` on `range (M + i)` and drop `m < i` (negative exponent!) and `m ≥ M` (above `M0`!):
        let g (m : ℕ) : AdjoinRoot f :=
          (AdjoinRoot.of f) (fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m)) * ω⁻¹ ^ m
        have hg_lt_i : ∀ m < i, g m = 0 := by
          intro m hm
          have hmd : m < d := lt_of_lt_of_le hm hi_le
          have hneg : 1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m < 0 := by
            have hpow : (p : ℚ) ^ m < (p : ℚ) ^ d := pow_lt_pow_right₀ hp_gt1 hmd
            have hdiv : 1 / (p : ℚ) ^ d < 1 / (p : ℚ) ^ m :=
              div_lt_div_of_pos_left one_pos (pow_pos hp_pos m) hpow
            linarith
          have hc0 : fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m) = 0 := by
            by_contra hne; linarith [(hfw_in.1 _ ((HahnSeries.mem_support _ _).mpr hne)).1]
          dsimp only [g]; rw [hc0, map_zero, zero_mul]
        have hg_ge_M : ∀ m ≥ M, g m = 0 := by
          intro m hm
          have hc0 : fw.1.coeff (1 / (p : ℚ) ^ d - 1 / (p : ℚ) ^ m) = 0 :=
            hM0 m (le_trans (le_max_left _ _) hm)
          dsimp only [g]; rw [hc0, map_zero, zero_mul]
        have hshift : (∑ n ∈ Finset.range M, g (n + i)) = ∑ m ∈ Finset.range (M + i), g m := by
          have hsplit := Finset.sum_range_add g i M
          rw [add_comm i M] at hsplit
          rw [hsplit]
          have h0 : ∑ m ∈ Finset.range i, g m = 0 :=
            Finset.sum_eq_zero fun m hm => hg_lt_i m (Finset.mem_range.mp hm)
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun n _ => by rw [add_comm]
        have htrunc : (∑ m ∈ Finset.range (M + i), g m) = ∑ m ∈ Finset.range M, g m := by
          symm
          apply Finset.sum_subset (Finset.range_mono (Nat.le_add_right M i))
          intro m _ hnot
          exact hg_ge_M m (not_lt.mp (by simpa [Finset.mem_range] using hnot))
        exact hshift.trans htrunc
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
      have haeval : (∑ i ∈ Finset.range (d + 1), (AdjoinRoot.of f) (f.coeff i) * ω ^ i) = 0 := by
        have h1 : Polynomial.aeval ω f = ∑ i ∈ Finset.range (f.natDegree + 1),
            (AdjoinRoot.of f) (f.coeff i) * ω ^ i := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          rfl
        rw [← h1]
        dsimp only [ω]
        exact AdjoinRoot.aeval_eq f ▸ AdjoinRoot.mk_self
      rw [haeval, zero_mul]
    -- Part 2: RHS ray sum = `(1 - ω⁻¹)^K ≠ 0`!
    have hrhs_eq : (∑ n ∈ Finset.range M, (AdjoinRoot.of f) (pK.coeff (1 - 1 / (p : ℚ) ^ n)) * ω⁻¹ ^ n) =
        ((1 : AdjoinRoot f) - ω⁻¹) ^ K := by
      have hpK_coeff : ∀ n : ℕ, pK.coeff (1 - 1 / (p : ℚ) ^ n) =
          if n < K + 1 then (-1 : ZMod p) ^ n * ((K.choose n : ℕ) : ZMod p) else 0 := by
        intro n; dsimp only [pK]; rw [HahnSeries.coeff_sum]
        split_ifs with hn
        · rw [Finset.sum_eq_single n]
          · simp
          · intro j _ hjn
            rw [HahnSeries.coeff_single, ite_eq_right]
            intro hEq
            have hdiv : (1 : ℚ) / (p : ℚ) ^ j = 1 / (p : ℚ) ^ n := by linarith
            have hpow : (p : ℚ) ^ j = (p : ℚ) ^ n := by simpa [one_div] using hdiv
            exact hjn (pow_right_injective₀ hp_pos hp_gt1.ne' hpow)
          · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
        · apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_range] at hj
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro hEq
          have hdiv : (1 : ℚ) / (p : ℚ) ^ j = 1 / (p : ℚ) ^ n := by linarith
          have hpow : (p : ℚ) ^ j = (p : ℚ) ^ n := by simpa [one_div] using hdiv
          have := pow_right_injective₀ hp_pos hp_gt1.ne' hpow
          omega
      have hK1_le : K + 1 ≤ M := le_trans (by omega) (le_max_right _ _)
      rw [← Finset.sum_subset (Finset.range_mono hK1_le) (fun n _ hnot => by
        rw [hpK_coeff n, ite_eq_right (by simpa [Finset.mem_range] using hnot), map_zero, zero_mul])]
      have hbinom : ((1 : AdjoinRoot f) - ω⁻¹) ^ K =
          ∑ n ∈ Finset.range (K + 1), (-ω⁻¹) ^ n * (1 : AdjoinRoot f) ^ (K - n) * ((K.choose n : ℕ) : AdjoinRoot f) := by
        rw [sub_eq_add_neg, add_comm (1 : AdjoinRoot f) (-ω⁻¹), add_pow]
      rw [hbinom]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hpK_coeff n, ite_eq_left (Finset.mem_range.mp hn), map_mul, map_pow, map_neg, map_one,
        map_natCast, one_pow, mul_one, neg_eq_neg_one_mul ω⁻¹, mul_pow]
      ring
    rw [hlhs_zero, hrhs_eq] at hray_eq
    exact adjoinRoot_one_sub_inv_pow_ne_zero p hf hdeg K hray_eq.symm

/-- **Corollary (All-Prime, All-Degree Irreducible Frobenius Survival Family):**
For EVERY prime $p \ge 2$ and EVERY degree $d \ge 2$, there exists a monic irreducible polynomial
$f \in \mathbb{F}_p[X]$ of degree $d$ such that `RCrit p` satisfies `ThetaFrob p f (RCrit p)`! -/
theorem RCrit_satisfies_ThetaFrob_of_deg (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    ∃ f : Polynomial (ZMod p), f.Monic ∧ Irreducible f ∧ f.natDegree = d ∧ ThetaFrob p f (RCrit p) := by
  obtain ⟨f, hf_monic, hf_irred, hf_deg⟩ := exists_monic_irreducible_zmod_of_deg p d (by omega)
  exact ⟨f, hf_monic, hf_irred, hf_deg, RCrit_satisfies_ThetaFrob p f hf_irred (by omega)⟩

end AllPrimeSurvival

/-! ## Section 4: All-Prime Exact Linear $\mathcal{L}_{\mathrm{wild}}(H_\alpha)$ Quantifier Elimination in `RCrit p` -/

section RCritLinearQE

/-- Critical Artin–Schreier image predicate `InHRCrit p α c := ∃ z : RCrit p, z^p - α^(p-1) * z = c`
for any parameter `α : RCrit p`. -/
def InHRCrit (p : ℕ) [Fact p.Prime] (α c : RCrit p) : Prop :=
  ∃ z : RCrit p, z ^ p - α ^ (p - 1) * z = c

private theorem r1Coeff_mkScalar_mul_w9 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq1 : q < 1)
    (c : ZMod p) (x : R1Quot p) :
    r1Coeff p q hq1 (mkScalar p c * x) = c * r1Coeff p q hq1 x := by
  induction x using Quotient.inductionOn' with
  | h fx =>
    have hfx_in : InR1 p fx.1 := fx.2
    have hmk : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
    rw [hmk]; unfold mkScalar
    rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, HahnSeries.coeff_single_mul, sub_zero]

/-- Every element of `R1Quot p` with nonzero constant term is a unit! -/
theorem r1_isUnit_of_coeff_zero_ne_zero (p : ℕ) [Fact p.Prime] {u : R1Quot p}
    (hu : r1Coeff p 0 one_pos u ≠ 0) : IsUnit u := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let c : ZMod p := r1Coeff p 0 one_pos u
  let m : R1Quot p := 1 - mkScalar p c⁻¹ * u
  have hm0 : r1Coeff p 0 one_pos m = 0 := by
    dsimp only [m]
    rw [r1Coeff_sub, r1Coeff_mkScalar_mul_w9]
    have h1 : r1Coeff p 0 one_pos (1 : R1Quot p) = 1 := by
      change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1
      rw [r1Coeff_mkR1]; simp
    rw [h1, inv_mul_cancel₀ hu, sub_self]
  obtain ⟨M, hM⟩ := exists_inR1Layer p m
  have hm_ge : R1ValGe p (1 / (p : ℚ) ^ M) m := by
    intro q hq1 hqlt
    by_contra hne
    obtain ⟨r, hr⟩ := hM q hq1 hne
    have hr0 : r = 0 := by
      have h1 : (r : ℚ) < 1 := by
        rw [hr] at hqlt
        have := (div_lt_div_iff_of_pos_right (pow_pos hp_pos M)).mp hqlt
        exact this
      have : r < 1 := by exact_mod_cast h1
      omega
    rw [hr0, Nat.cast_zero, zero_div] at hr
    subst hr
    exact hne hm0
  have hm_pow_ge : ∀ k : ℕ, R1ValGe p ((k : ℚ) / (p : ℚ) ^ M) (m ^ k) := by
    intro k; induction k with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_div]
      exact r1ValGe_zero_all p 1
    | succ k ih =>
      rw [pow_succ]
      have hmul := r1ValGe_mul p ih hm_ge
      have hadd : (k : ℚ) / (p : ℚ) ^ M + 1 / (p : ℚ) ^ M = ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ M := by
        push_cast; ring
      rwa [hadd] at hmul
  have hm_nil : m ^ (p ^ M) = 0 := by
    rw [← r1ValGe_one_iff_eq_zero p]
    have h := hm_pow_ge (p ^ M)
    have h1 : ((p ^ M : ℕ) : ℚ) / (p : ℚ) ^ M = 1 := by
      push_cast; exact div_self (pow_pos hp_pos M).ne'
    rwa [h1] at h
  refine isUnit_iff_exists_inv.mpr ⟨mkScalar p c⁻¹ * ∑ j ∈ Finset.range (p ^ M), m ^ j, ?_⟩
  have h1m : 1 - m = mkScalar p c⁻¹ * u := by dsimp only [m]; ring
  calc u * (mkScalar p c⁻¹ * ∑ j ∈ Finset.range (p ^ M), m ^ j)
      = (∑ j ∈ Finset.range (p ^ M), m ^ j) * (1 - m) := by rw [h1m]; ring
    _ = 1 - m ^ (p ^ M) := geom_sum_mul_neg m (p ^ M)
    _ = 1 := by rw [hm_nil, sub_zero]

/-- Every Pascal cancellation factor `pascalPN p N K` is a unit in `R1Quot p`! -/
theorem pascalPN_isUnit (p N K : ℕ) [Fact p.Prime] : IsUnit (pascalPN p N K) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply r1_isUnit_of_coeff_zero_ne_zero p
  unfold pascalPN
  rw [r1Coeff_mkR1]
  unfold pascalPNH
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [HahnSeries.coeff_single, ite_eq_right]
    have h1 : (1 : ℚ) < (p : ℚ) ^ j := one_lt_pow₀ hp_gt1 hj0
    have h2 : (1 : ℚ) / (p : ℚ) ^ j < 1 := (div_lt_one (pow_pos hp_pos j)).mpr h1
    have hpos : (0 : ℚ) < (1 - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ N :=
      div_pos (by linarith) (pow_pos hp_pos N)
    exact ne_of_lt hpos
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) hnot

/-- Exact characterization of `IsInvPElem p (R1Quot p) a`: every element of valuation `1/p`
in `R1Quot p` is a unit multiple `t^{1/p} * u`! -/
theorem isInvPElem_R1_exists_unit (p : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) :
    ∃ u : (R1Quot p)ˣ,
      a = monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1) * (u : R1Quot p) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  let t1 : R1Quot p := monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1)
  have ht1_lt1 : (1 : ℚ) / (p : ℚ) ^ 1 < 1 := by
    rw [pow_one, div_lt_one hp_pos]; exact hp_gt1
  have ht1_p : t1 ^ p = 0 := by
    dsimp only [t1]; rw [monomR1_pow_w9]; unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff, tQ]
    intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
    have h1 : (p : ℚ) * (1 / (p : ℚ) ^ 1) = 1 := by rw [pow_one]; field_simp [hp_pos.ne']
    rw [h1]; linarith
  have ht1_lead : HasLeadingVal p (1 / (p : ℚ) ^ 1) ht1_lt1 t1 := by
    refine ⟨by unfold t1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
      fun r hr => by unfold t1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
  obtain ⟨v, hv⟩ := ha.2.2 t1 ht1_p
  -- Show `R1ValGe p (1 / p^1) a` from `a ^ p = 0`, hence `t1 ∣ a`!
  have ha_ge : R1ValGe p (1 / (p : ℚ) ^ 1) a := by
    intro q hq1 hqlt
    rcases Quotient.exists_rep a with ⟨fa, hfa⟩
    have hfa_in : InR1 p fa.1 := fa.2
    have hmk : a = mkR1 p fa.1 hfa_in := hfa.symm
    have hap : a ^ p = 0 := ha.2.1
    rw [hmk] at hap ⊢
    rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff] at hap
    rw [r1Coeff_mkR1]
    have hpq_lt1 : (p : ℚ) * q < 1 := by
      rw [pow_one] at hqlt
      have h1 := mul_lt_mul_of_pos_left hqlt hp_pos
      rwa [mul_one_div_cancel hp_pos.ne'] at h1
    have h0 := hap ((p : ℚ) * q) hpq_lt1
    rw [hahn_coeff_pow_prime p fa.1 ((p : ℚ) * q), mul_div_cancel_left₀ q hp_pos.ne',
      HahnSeries.coeff_zero] at h0
    exact h0
  have ht1_dvd_a : t1 ∣ a := by
    rw [R1_dvd_iff_valGe]
    refine ⟨fun h0 => (ht1_lead.1 (h0 ▸ r1Coeff_zero p _ ht1_lt1)).elim, fun b hb1 hblead => ?_⟩
    rw [leadingVal_unique p hblead ht1_lead]; exact ha_ge
  obtain ⟨u, hu⟩ := ht1_dvd_a
  -- From `t1 * (u * v) = t1`, read off the `1/p` coefficient: `r1Coeff p 0 (u * v) = 1 ≠ 0`!
  have huv_eq : t1 * (u * v) = t1 := by rw [← mul_assoc, ← hu, ← hv]
  have huv_c0 : r1Coeff p 0 one_pos (u * v) = 1 := by
    rcases Quotient.exists_rep (u * v) with ⟨fw, hfw⟩
    have hfw_in : InR1 p fw.1 := fw.2
    have hmk : u * v = mkR1 p fw.1 hfw_in := hfw.symm
    rw [hmk] at huv_eq ⊢
    have hc := congrArg (r1Coeff p (1 / (p : ℚ) ^ 1) ht1_lt1) huv_eq
    dsimp only [t1] at hc; unfold monomR1 at hc
    rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul,
      HahnSeries.coeff_single_same, sub_self, one_mul] at hc
    rwa [r1Coeff_mkR1]
  have hu_unit : IsUnit u :=
    isUnit_of_mul_isUnit_left (r1_isUnit_of_coeff_zero_ne_zero p (by rw [huv_c0]; exact one_ne_zero))
  exact ⟨hu_unit.unit, hu⟩

/-- Iterated shift ring equivalence `rcritShiftPow p k : RCrit p ≃+* RCrit p`
sending `toRCrit p n x ↦ toRCrit p (n + k) x`. -/
def rcritShiftPow (p : ℕ) [Fact p.Prime] : ℕ → (RCrit p ≃+* RCrit p)
  | 0 => RingEquiv.refl (RCrit p)
  | k + 1 => (rcritShiftPow p k).trans (rcritShift p)

theorem rcritShiftPow_toRCrit (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : R1Quot p) :
    rcritShiftPow p k (toRCrit p n x) = toRCrit p (n + k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change rcritShift p (rcritShiftPow p k (toRCrit p n x)) = toRCrit p (n + (k + 1)) x
    rw [ih]; rfl

theorem rcritShiftPow_symm_toRCrit (p : ℕ) [Fact p.Prime] (K : ℕ) (x : R1Quot p) :
    (rcritShiftPow p K).symm (toRCrit p K x) = toRCrit p 0 x := by
  apply (rcritShiftPow p K).injective
  rw [RingEquiv.apply_symm_apply, rcritShiftPow_toRCrit, zero_add]

/-- **Stage-`K` Unit-Rescaled Exact 1-Dimensional Kernel Theorem:**
For ANY prime $p \ge 2$, ANY stage $K \in \mathbb{N}$, ANY unit $u \in (\mathrm{R1Quot}\,p)^\times$,
and ANY $c \in \mathrm{R1Quot}\,p$, at $\alpha = \mathrm{toRCrit}\,p\,K\,(t^{1/p} u)$:
$$\mathrm{InHRCrit}\,p\,\alpha\,(\mathrm{toRCrit}\,p\,K\,c) \;\iff\; \exists \lambda \in \mathbb{F}_p,\; \mathrm{InH}\,p\,(u^{-p} c - \lambda).$$ -/
theorem rcrit_AS_kernel_at_stage_unit (p K : ℕ) [Fact p.Prime]
    (u : (R1Quot p)ˣ) (c : R1Quot p) :
    let α := toRCrit p K
      (monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1) * (u : R1Quot p))
    InHRCrit p α (toRCrit p K c) ↔
      ∃ lam : ZMod p, InH p (((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p * c - mkScalar p lam) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  let t1 : R1Quot p := monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1)
  have hβ : t1 ^ (p - 1) = betaR1 p := by
    dsimp only [t1]; rw [monomR1_pow_w9]; unfold monomR1 betaR1; rw [mkR1_eq_iff]
    have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 1) = 1 - 1 / (p : ℚ) := by
      rw [pow_one, Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]; field_simp [hp_pos.ne']
    rw [heq]; exact truncEq_refl _
  let e := (rcritShiftPow p K).symm
  let uInv : R1Quot p := ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)
  have hu_mul : (u : R1Quot p) * uInv = 1 := Units.mul_inv u
  have hu_mul' : uInv * (u : R1Quot p) = 1 := Units.inv_mul u
  have hstep1 : InHRCrit p (toRCrit p K (t1 * (u : R1Quot p))) (toRCrit p K c) ↔
      ∃ w : RCrit p, w ^ p - toRCrit p 0 (betaR1 p) * w = toRCrit p 0 (uInv ^ p * c) := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨e z * toRCrit p 0 uInv, ?_⟩
      have hmap := congrArg e hz
      simp only [map_sub, map_pow, map_mul, e, rcritShiftPow_symm_toRCrit] at hmap
      have hmul := congrArg (· * toRCrit p 0 (uInv ^ p)) hmap
      rw [sub_mul, ← map_mul (toRCrit p 0)] at hmul
      have h1 : (e z * toRCrit p 0 uInv) ^ p = e z ^ p * toRCrit p 0 (uInv ^ p) := by
        rw [mul_pow, ← map_pow (toRCrit p 0)]
      have h2 : toRCrit p 0 (betaR1 p) * (e z * toRCrit p 0 uInv) =
          (toRCrit p 0 (t1 * (u : R1Quot p))) ^ (p - 1) * e z * toRCrit p 0 (uInv ^ p) := by
        have hfac : (toRCrit p 0 (t1 * (u : R1Quot p))) ^ (p - 1) * toRCrit p 0 (uInv ^ (p - 1)) =
            toRCrit p 0 (betaR1 p) := by
          rw [← map_pow, ← map_mul, ← mul_pow, mul_assoc, hu_mul, mul_one, hβ]
        calc toRCrit p 0 (betaR1 p) * (e z * toRCrit p 0 uInv)
            = ((toRCrit p 0 (t1 * (u : R1Quot p))) ^ (p - 1) * toRCrit p 0 (uInv ^ (p - 1))) *
                (e z * toRCrit p 0 uInv) := by rw [hfac]
          _ = (toRCrit p 0 (t1 * (u : R1Quot p))) ^ (p - 1) * e z *
                (toRCrit p 0 (uInv ^ (p - 1)) * toRCrit p 0 uInv) := by ring
          _ = (toRCrit p 0 (t1 * (u : R1Quot p))) ^ (p - 1) * e z * toRCrit p 0 (uInv ^ p) := by
            rw [← map_mul, ← pow_succ, Nat.sub_add_cancel hp_prime.one_lt.le]
      rw [h1, h2, hmul, ← map_mul (toRCrit p 0), mul_comm c (uInv ^ p)]
    · rintro ⟨w, hw⟩
      refine ⟨rcritShiftPow p K (w * toRCrit p 0 (u : R1Quot p)), ?_⟩
      have hmul := congrArg (· * toRCrit p 0 ((u : R1Quot p) ^ p)) hw
      rw [sub_mul, ← map_mul (toRCrit p 0)] at hmul
      have hcancel_rhs : uInv ^ p * c * (u : R1Quot p) ^ p = c := by
        calc uInv ^ p * c * (u : R1Quot p) ^ p = (uInv * (u : R1Quot p)) ^ p * c := by rw [mul_pow]; ring
          _ = c := by rw [hu_mul', one_pow, one_mul]
      rw [hcancel_rhs] at hmul
      have h0 : (w * toRCrit p 0 (u : R1Quot p)) ^ p -
          (toRCrit p 0 (t1 * (u : R1Quot p))) ^ (p - 1) * (w * toRCrit p 0 (u : R1Quot p)) =
          toRCrit p 0 c := by
        have h1 : (w * toRCrit p 0 (u : R1Quot p)) ^ p = w ^ p * toRCrit p 0 ((u : R1Quot p) ^ p) := by
          rw [mul_pow, ← map_pow (toRCrit p 0)]
        have h2 : (toRCrit p 0 (t1 * (u : R1Quot p))) ^ (p - 1) * (w * toRCrit p 0 (u : R1Quot p)) =
            toRCrit p 0 (betaR1 p) * w * toRCrit p 0 ((u : R1Quot p) ^ p) := by
          rw [← map_pow, mul_pow, hβ, map_mul]
          calc toRCrit p 0 (betaR1 p) * toRCrit p 0 ((u : R1Quot p) ^ (p - 1)) * (w * toRCrit p 0 (u : R1Quot p))
              = toRCrit p 0 (betaR1 p) * w * (toRCrit p 0 ((u : R1Quot p) ^ (p - 1)) * toRCrit p 0 (u : R1Quot p)) := by
                ring
            _ = toRCrit p 0 (betaR1 p) * w * toRCrit p 0 ((u : R1Quot p) ^ p) := by
              rw [← map_mul, ← pow_succ, Nat.sub_add_cancel hp_prime.one_lt.le]
        rw [h1, h2, hmul]
      have hshift := congrArg (rcritShiftPow p K) h0
      rw [map_sub, map_pow, map_mul (rcritShiftPow p K) ((toRCrit p 0 (t1 * (u : R1Quot p))) ^ (p - 1)),
        map_pow, rcritShiftPow_toRCrit, rcritShiftPow_toRCrit, zero_add] at hshift
      exact hshift
  exact hstep1.trans (rcrit_AS_kernel_iff p (uInv ^ p * c))

/-- **One-Step Scalar-Kernel Elimination Lemma:**
Pushing any `InH p (u⁻¹^p * c - mkScalar p lam)` forward by one `asExtEmbed p` step kills the
1-dimensional scalar kernel completely: `InH p ((asExtEmbed p u⁻¹ * pascalPN p 1 1)^p * asExtEmbed p c)`! -/
theorem rcrit_AS_one_step_kill_scalar (p : ℕ) [Fact p.Prime]
    (uInv c : R1Quot p) (lam : ZMod p) (hH : InH p (uInv ^ p * c - mkScalar p lam)) :
    InH p ((asExtEmbed p uInv * pascalPN p 1 1) ^ p * asExtEmbed p c) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  obtain ⟨z0, hz0⟩ := hH
  obtain ⟨z1, hz1⟩ := (asExtEmbed_kills_crit_AS p).2
  let P1 : R1Quot p := pascalPN p 1 1
  let t1 : R1Quot p := monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1)
  have hcancel : asExtEmbed p t1 * P1 = t1 := asExtIter_invPow_mul_pascalPN p 1 1
  have hβ : t1 ^ (p - 1) = betaR1 p := by
    dsimp only [t1]; rw [monomR1_pow_w9]; unfold monomR1 betaR1; rw [mkR1_eq_iff]
    have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 1) = 1 - 1 / (p : ℚ) := by
      rw [pow_one, Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]; field_simp [hp_pos.ne']
    rw [heq]; exact truncEq_refl _
  have hβ_cancel : asExtEmbed p (betaR1 p) * P1 ^ (p - 1) = betaR1 p := by
    rw [← hβ, map_pow, ← mul_pow, hcancel]
  have hsc_pow : (mkScalar p lam) ^ p = mkScalar p lam := by
    have hpk : ∀ k : ℕ, (mkScalar p lam) ^ k = mkScalar p (lam ^ k) := by
      intro k; induction k with
      | zero => simp [mkScalar_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← mkScalar_mul]
    rw [hpk p, ZMod.pow_card]
  let z2 : R1Quot p := asExtEmbed p z0 + mkScalar p lam * z1
  have hz2 : z2 ^ p - asExtEmbed p (betaR1 p) * z2 = asExtEmbed p (uInv ^ p * c) := by
    dsimp only [z2]
    rw [add_pow_char, mul_pow, hsc_pow, mul_add]
    have h0 : (asExtEmbed p z0) ^ p - asExtEmbed p (betaR1 p) * asExtEmbed p z0 =
        asExtEmbed p (uInv ^ p * c) - mkScalar p lam := by
      rw [← map_pow, ← map_mul, ← map_sub, hz0, map_sub, asExtEmbed_mkScalar]
    have h1 : mkScalar p lam * z1 ^ p - asExtEmbed p (betaR1 p) * (mkScalar p lam * z1) =
        mkScalar p lam := by
      calc mkScalar p lam * z1 ^ p - asExtEmbed p (betaR1 p) * (mkScalar p lam * z1)
          = mkScalar p lam * (z1 ^ p - asExtEmbed p (betaR1 p) * z1) := by ring
        _ = mkScalar p lam := by rw [hz1, mul_one]
    linear_combination h0 + h1
  refine ⟨z2 * P1, ?_⟩
  have hmul := congrArg (· * P1 ^ p) hz2
  rw [sub_mul, map_mul, map_pow] at hmul
  have hlhs : (z2 * P1) ^ p - betaR1 p * (z2 * P1) =
      z2 ^ p * P1 ^ p - asExtEmbed p (betaR1 p) * z2 * P1 ^ p := by
    rw [mul_pow]; congr 1
    calc betaR1 p * (z2 * P1)
        = (asExtEmbed p (betaR1 p) * P1 ^ (p - 1)) * (z2 * P1) := by rw [hβ_cancel]
      _ = asExtEmbed p (betaR1 p) * z2 * (P1 ^ (p - 1) * P1) := by ring
      _ = asExtEmbed p (betaR1 p) * z2 * P1 ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_lt.le]
  rw [hlhs, hmul, mul_pow]; ring

/-- **HEADLINE THEOREM 4 (All-Prime Exact Global Linear $\mathcal{L}_{\mathrm{wild}}(H_\alpha)$-Quantifier Elimination in `RCrit p`):**
For EVERY prime $p \ge 2$, EVERY `IsInvPElem p` parameter $\alpha \in \mathrm{RCrit}\,p$, and ANY
finite positive+negative linear $H_\alpha$-system in `RCrit p`:
$$\exists w \in \mathrm{RCrit}\,p,\;
  \Bigl(\bigwedge_{i < k} H_\alpha(x_i w - c_i)\Bigr) \land \Bigl(\bigwedge_{j < m} \neg H_\alpha(y_j w - d_j)\Bigr)$$
is **EXACTLY EQUIVALENT** to the identical quantifier-free $\mathbb{F}_p$-linear compatibility
conditions as `W7R1Completeness.R1_Lwild_linear_QE_global`!
Hence NO linear positive+negative $\mathcal{L}_{\mathrm{wild}}(H_\alpha)$ formula can separate
`RCrit p` from `R1Quot p`. -/
theorem RCrit_Lwild_linear_QE_global (p : ℕ) [Fact p.Prime] {k m : ℕ}
    (α : RCrit p) (hα : IsInvPElem p (RCrit p) α)
    (x c : Fin k → RCrit p) (y d : Fin m → RCrit p) :
    (∃ w : RCrit p,
      (∀ i : Fin k, InHRCrit p α (x i * w - c i)) ∧
      (∀ j : Fin m, ¬ InHRCrit p α (y j * w - d j))) ↔
    (∀ lam : Fin k → ZMod p,
      (∑ i : Fin k, ((lam i).val : RCrit p) * x i) = 0 →
      InHRCrit p α (∑ i : Fin k, ((lam i).val : RCrit p) * c i)) ∧
    (∀ j : Fin m, ∀ lam : Fin k → ZMod p,
      y j = (∑ i : Fin k, ((lam i).val : RCrit p) * x i) →
      ¬ InHRCrit p α (d j - ∑ i : Fin k, ((lam i).val : RCrit p) * c i)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  -- Helper: `InHRCrit p α` is an `𝔽_p`-subspace of `RCrit p`!
  have hH_zero : InHRCrit p α 0 := ⟨0, by rw [zero_pow hp_prime.ne_zero, mul_zero, sub_self]⟩
  have hH_add : ∀ {a b : RCrit p}, InHRCrit p α a → InHRCrit p α b → InHRCrit p α (a + b) := by
    rintro a b ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, by rw [rcrit_add_pow_prime, mul_add]; linear_combination hz₁ + hz₂⟩
  have hH_sub : ∀ {a b : RCrit p}, InHRCrit p α a → InHRCrit p α b → InHRCrit p α (a - b) := by
    rintro a b ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    exact ⟨z₁ - z₂, by rw [rcrit_sub_pow_prime, mul_sub]; linear_combination hz₁ - hz₂⟩
  have hH_neg : ∀ {a : RCrit p}, InHRCrit p α a → InHRCrit p α (-a) := by
    intro a ha; simpa using hH_sub hH_zero ha
  have hH_smul : ∀ (s : ZMod p) {a : RCrit p}, InHRCrit p α a → InHRCrit p α (((s.val : ℕ) : RCrit p) * a) := by
    rintro s a ⟨z, hz⟩
    refine ⟨((s.val : ℕ) : RCrit p) * z, ?_⟩
    rw [mul_pow, rcrit_natCast_pow_prime]
    calc ((s.val : ℕ) : RCrit p) * z ^ p - α ^ (p - 1) * (((s.val : ℕ) : RCrit p) * z)
        = ((s.val : ℕ) : RCrit p) * (z ^ p - α ^ (p - 1) * z) := by ring
      _ = ((s.val : ℕ) : RCrit p) * a := by rw [hz]
  have hH_sum : ∀ (T : Finset (Fin k)) (g : Fin k → RCrit p),
      (∀ i ∈ T, InHRCrit p α (g i)) → InHRCrit p α (∑ i ∈ T, g i) := by
    intro T g hg; induction T using Finset.induction_on with
    | empty => simpa using hH_zero
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact hH_add (hg a (Finset.mem_insert_self a T)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  constructor
  · -- Forward direction: elementary `𝔽_p`-linearity of `InHRCrit p α`!
    rintro ⟨w, hpos, hneg⟩
    refine ⟨fun lam h0 => ?_, fun j lam heq hbad => ?_⟩
    · have hrew : (∑ i : Fin k, ((lam i).val : RCrit p) * c i) =
          -(∑ i : Fin k, ((lam i).val : RCrit p) * (x i * w - c i)) := by
        have h1 : (∑ i : Fin k, ((lam i).val : RCrit p) * (x i * w)) = 0 := by
          have : (∑ i : Fin k, ((lam i).val : RCrit p) * (x i * w)) =
              (∑ i : Fin k, ((lam i).val : RCrit p) * x i) * w := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, h0, zero_mul]
        have h2 : (∑ i : Fin k, ((lam i).val : RCrit p) * (x i * w - c i)) =
            (∑ i : Fin k, ((lam i).val : RCrit p) * (x i * w)) -
            (∑ i : Fin k, ((lam i).val : RCrit p) * c i) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2, h1, zero_sub, neg_neg]
      rw [hrew]
      exact hH_neg (hH_sum Finset.univ _ fun i _ => hH_smul (lam i) (hpos i))
    · apply hneg j
      have hrew : y j * w - d j =
          (∑ i : Fin k, ((lam i).val : RCrit p) * (x i * w - c i)) -
            (d j - ∑ i : Fin k, ((lam i).val : RCrit p) * c i) := by
        rw [heq, Finset.sum_mul]
        have h1 : (∑ i : Fin k, ((lam i).val : RCrit p) * (x i * w - c i)) =
            (∑ i : Fin k, ((lam i).val : RCrit p) * x i * w) -
            (∑ i : Fin k, ((lam i).val : RCrit p) * c i) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]; ring
      rw [hrew]
      exact hH_sub (hH_sum Finset.univ _ fun i _ => hH_smul (lam i) (hpos i)) hbad
  · -- Backward direction: lift to common stage `K`, push to `K + 1`, and invoke `R1_Lwild_linear_QE_global`!
    rintro ⟨hcomp_pos, hcomp_neg⟩
    obtain ⟨nα, aα, haα⟩ := exists_toRCrit p α
    choose nx ax hax using fun i : Fin k => exists_toRCrit p (x i)
    choose nc ac hac using fun i : Fin k => exists_toRCrit p (c i)
    choose ny ay hay using fun j : Fin m => exists_toRCrit p (y j)
    choose nd ad had using fun j : Fin m => exists_toRCrit p (d j)
    let K := max nα (max (max (Finset.univ.sup nx) (Finset.univ.sup nc))
      (max (Finset.univ.sup ny) (Finset.univ.sup nd)))
    have hlift : ∀ {n : ℕ} (hle : n ≤ K) (r : R1Quot p),
        toRCrit p n r = toRCrit p K (asExtIter p (K - n) r) := fun {n} hle r => by
      change mkRCrit p n r = mkRCrit p K (asExtIter p (K - n) r)
      rw [mkRCrit_eq_iff]; exact ⟨K, hle, le_rfl, by simp [asExtIter_zero]⟩
    let aK : R1Quot p := asExtIter p (K - nα) aα
    let xK : Fin k → R1Quot p := fun i => asExtIter p (K - nx i) (ax i)
    let cK : Fin k → R1Quot p := fun i => asExtIter p (K - nc i) (ac i)
    let yK : Fin m → R1Quot p := fun j => asExtIter p (K - ny j) (ay j)
    let dK : Fin m → R1Quot p := fun j => asExtIter p (K - nd j) (ad j)
    have hαK : α = toRCrit p K aK := by rw [← haα]; exact hlift (le_max_left _ _) aα
    have hxK : ∀ i, x i = toRCrit p K (xK i) := fun i => by
      rw [← hax i]; exact hlift (le_trans (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))) (ax i)
    have hcK : ∀ i, c i = toRCrit p K (cK i) := fun i => by
      rw [← hac i]; exact hlift (le_trans (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))) (ac i)
    have hyK : ∀ j, y j = toRCrit p K (yK j) := fun j => by
      rw [← hay j]; exact hlift (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))) (ay j)
    have hdK : ∀ j, d j = toRCrit p K (dK j) := fun j => by
      rw [← had j]; exact hlift (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))) (ad j)
    -- `aK` satisfies `IsInvPElem p (R1Quot p) aK`!
    have haK_inv : IsInvPElem p (R1Quot p) aK := by
      refine ⟨fun h0 => hα.1 (by rw [hαK, h0, map_zero]),
        toRCrit_injective p K (by rw [map_pow, ← hαK, hα.2.1, map_zero]),
        fun r hr => ?_⟩
      have hdvd : α ∣ toRCrit p K r := hα.2.2 (toRCrit p K r) (by rw [← map_pow, hr, map_zero])
      rw [hαK, toRCrit_preserves_dvd] at hdvd
      exact hdvd
    obtain ⟨uK, huK⟩ := isInvPElem_R1_exists_unit p haK_inv
    let t1 : R1Quot p := monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1)
    let uInvK : R1Quot p := ((uK⁻¹ : (R1Quot p)ˣ) : R1Quot p)
    -- At stage `K + 1`, set unit `uK1` with `asExtEmbed p aK = t1 * uK1` and `uK1⁻¹ = asExtEmbed p uInvK * pascalPN p 1 1`!
    let P1 : R1Quot p := pascalPN p 1 1
    have hP1_unit : IsUnit P1 := pascalPN_isUnit p 1 1
    let vK1 : R1Quot p := asExtEmbed p uInvK * P1
    have hvK1_unit : IsUnit vK1 :=
      IsUnit.mul (uK⁻¹.isUnit.map (asExtEmbed p)) hP1_unit
    let uK1 : (R1Quot p)ˣ := hvK1_unit.unit⁻¹
    have huK1_inv : ((uK1⁻¹ : (R1Quot p)ˣ) : R1Quot p) = vK1 := by
      simp [uK1]
    have haK1_eq : asExtEmbed p aK = t1 * (uK1 : R1Quot p) := by
      have hcancel : asExtEmbed p t1 * P1 = t1 := asExtIter_invPow_mul_pascalPN p 1 1
      have hprod : asExtEmbed p aK * vK1 = t1 := by
        dsimp only [vK1]
        rw [huK, map_mul]
        calc asExtEmbed p t1 * asExtEmbed p (uK : R1Quot p) * (asExtEmbed p uInvK * P1)
            = (asExtEmbed p t1 * P1) * asExtEmbed p ((uK : R1Quot p) * uInvK) := by rw [map_mul]; ring
          _ = t1 := by rw [hcancel, Units.mul_inv uK, map_one, mul_one]
      have h1 : asExtEmbed p aK * (uK1⁻¹ : (R1Quot p)ˣ) = t1 := by rwa [huK1_inv]
      calc asExtEmbed p aK = asExtEmbed p aK * ((uK1⁻¹ : (R1Quot p)ˣ) * (uK1 : R1Quot p)) := by
            rw [Units.inv_mul, mul_one]
        _ = (asExtEmbed p aK * (uK1⁻¹ : (R1Quot p)ˣ)) * (uK1 : R1Quot p) := by ring
        _ = t1 * (uK1 : R1Quot p) := by rw [h1]
    have hαK1 : α = toRCrit p (K + 1) (t1 * (uK1 : R1Quot p)) := by
      rw [hαK, ← toRCrit_asExtEmbed p K aK, haK1_eq]
    -- Build the `R1_Lwild_linear_QE_global` instance at stage `K + 1` with `k` positive & `m * p` negative clauses!
    let X : Fin k → R1Quot p := fun i => vK1 ^ p * asExtEmbed p (xK i)
    let C : Fin k → R1Quot p := fun i => vK1 ^ p * asExtEmbed p (cK i)
    let jOf (idx : Fin (m * p)) : Fin m :=
      ⟨idx.1 / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm m p))⟩
    let muOf (idx : Fin (m * p)) : ZMod p := ((idx.1 % p : ℕ) : ZMod p)
    let Y : Fin (m * p) → R1Quot p := fun idx => vK1 ^ p * asExtEmbed p (yK (jOf idx))
    let D : Fin (m * p) → R1Quot p := fun idx => vK1 ^ p * asExtEmbed p (dK (jOf idx)) + mkScalar p (muOf idx)
    have hvK1p_unit : IsUnit (vK1 ^ p) := hvK1_unit.pow p
    -- Check both compatibility conditions of `R1_Lwild_linear_QE_global`!
    have hR1_sol : ∃ w' : R1Quot p,
        (∀ i : Fin k, InH p (X i * w' - C i)) ∧
        (∀ idx : Fin (m * p), ¬ InH p (Y idx * w' - D idx)) := by
      rw [R1_Lwild_linear_QE_global p X C Y D]
      have hsc_toRCrit : ∀ (n : ℕ) (s : ZMod p),
          ((s.val : ℕ) : RCrit p) = toRCrit p n (mkScalar p s) := fun n s => by
        rw [← map_natCast (toRCrit p n), mkScalar_natCast_w9, ZMod.natCast_zmod_val]
      constructor
      · intro lam hsumX
        have hsum_xK : (∑ i : Fin k, mkScalar p (lam i) * xK i) = 0 := by
          have hfac : vK1 ^ p * asExtEmbed p (∑ i : Fin k, mkScalar p (lam i) * xK i) = 0 := by
            rw [map_sum, Finset.mul_sum]
            have hterm : ∀ i : Fin k, vK1 ^ p * asExtEmbed p (mkScalar p (lam i) * xK i) =
                mkScalar p (lam i) * X i := fun i => by
              rw [map_mul, asExtEmbed_mkScalar]; dsimp only [X]; ring
            simpa only [hterm] using hsumX
          exact asExtEmbed_injective p (by rw [map_zero]; exact hvK1p_unit.mul_right_eq_zero.mp hfac)
        have hsum_x : (∑ i : Fin k, ((lam i).val : RCrit p) * x i) = 0 := by
          have h1 : (∑ i : Fin k, ((lam i).val : RCrit p) * x i) =
              toRCrit p K (∑ i : Fin k, mkScalar p (lam i) * xK i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_mul, hxK i, hsc_toRCrit K]
          rw [h1, hsum_xK, map_zero]
        have hH_c := hcomp_pos lam hsum_x
        have hsum_c : (∑ i : Fin k, ((lam i).val : RCrit p) * c i) =
            toRCrit p K (∑ i : Fin k, mkScalar p (lam i) * cK i) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_mul, hcK i, hsc_toRCrit K]
        rw [hsum_c, hαK, huK] at hH_c
        obtain ⟨μ, hμ⟩ := (rcrit_AS_kernel_at_stage_unit p K uK _).mp hH_c
        have hkill := rcrit_AS_one_step_kill_scalar p uInvK (∑ i : Fin k, mkScalar p (lam i) * cK i) μ hμ
        have hrew : vK1 ^ p * asExtEmbed p (∑ i : Fin k, mkScalar p (lam i) * cK i) =
            ∑ i : Fin k, mkScalar p (lam i) * C i := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [map_mul, asExtEmbed_mkScalar]; dsimp only [C]; ring
        rwa [hrew] at hkill
      · intro idx lam hYeq hbad
        let j := jOf idx
        have hyK_eq : yK j = ∑ i : Fin k, mkScalar p (lam i) * xK i := by
          have hfac : vK1 ^ p * asExtEmbed p (yK j) =
              vK1 ^ p * asExtEmbed p (∑ i : Fin k, mkScalar p (lam i) * xK i) := by
            rw [map_sum, Finset.mul_sum]
            have hterm : ∀ i : Fin k, vK1 ^ p * asExtEmbed p (mkScalar p (lam i) * xK i) =
                mkScalar p (lam i) * X i := fun i => by
              rw [map_mul, asExtEmbed_mkScalar]; dsimp only [X]; ring
            simpa only [hterm] using hYeq
          exact asExtEmbed_injective p (hvK1p_unit.mul_left_cancel hfac)
        have hy_eq : y j = ∑ i : Fin k, ((lam i).val : RCrit p) * x i := by
          rw [hyK j, hyK_eq, map_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [map_mul, hxK i, hsc_toRCrit K]
        apply hcomp_neg j lam hy_eq
        have hdiff_eq : d j - ∑ i : Fin k, ((lam i).val : RCrit p) * c i =
            toRCrit p (K + 1) (asExtEmbed p (dK j - ∑ i : Fin k, mkScalar p (lam i) * cK i)) := by
          rw [toRCrit_asExtEmbed, map_sub, map_sum, hdK j]
          congr 1; refine Finset.sum_congr rfl fun i _ => by rw [map_mul, hcK i, hsc_toRCrit K]
        rw [hdiff_eq, hαK1]
        apply (rcrit_AS_kernel_at_stage_unit p (K + 1) uK1 _).mpr
        refine ⟨-muOf idx, ?_⟩
        rw [huK1_inv, mkScalar_neg_w9, sub_neg_eq_add]
        have hrew : vK1 ^ p * asExtEmbed p (dK j - ∑ i : Fin k, mkScalar p (lam i) * cK i) +
              mkScalar p (muOf idx) = D idx - ∑ i : Fin k, mkScalar p (lam i) * C i := by
          rw [map_sub, map_sum, mul_sub, Finset.mul_sum]
          have hterm : ∀ i : Fin k, vK1 ^ p * asExtEmbed p (mkScalar p (lam i) * cK i) =
              mkScalar p (lam i) * C i := fun i => by
            rw [map_mul, asExtEmbed_mkScalar]; dsimp only [C]; ring
          simp_rw [hterm]; dsimp only [D, j]; ring
        rwa [hrew]
    -- Lift `w'` to `w := toRCrit p (K + 1) w' ∈ RCrit p` and verify all positive & negative clauses!
    obtain ⟨w', hw'_pos, hw'_neg⟩ := hR1_sol
    refine ⟨toRCrit p (K + 1) w', fun i => ?_, fun j hbad => ?_⟩
    · have harg : x i * toRCrit p (K + 1) w' - c i =
          toRCrit p (K + 1) (asExtEmbed p (xK i) * w' - asExtEmbed p (cK i)) := by
        rw [hxK i, hcK i, ← toRCrit_asExtEmbed p K (xK i), ← toRCrit_asExtEmbed p K (cK i),
          ← map_mul, ← map_sub]
      rw [harg, hαK1]
      apply (rcrit_AS_kernel_at_stage_unit p (K + 1) uK1 _).mpr
      refine ⟨0, ?_⟩
      rw [huK1_inv, mkScalar_zero, sub_zero]
      have hrew : vK1 ^ p * (asExtEmbed p (xK i) * w' - asExtEmbed p (cK i)) = X i * w' - C i := by
        dsimp only [X, C]; ring
      rw [hrew]; exact hw'_pos i
    · have harg : y j * toRCrit p (K + 1) w' - d j =
          toRCrit p (K + 1) (asExtEmbed p (yK j) * w' - asExtEmbed p (dK j)) := by
        rw [hyK j, hdK j, ← toRCrit_asExtEmbed p K (yK j), ← toRCrit_asExtEmbed p K (dK j),
          ← map_mul, ← map_sub]
      rw [harg, hαK1] at hbad
      obtain ⟨μ, hμ⟩ := (rcrit_AS_kernel_at_stage_unit p (K + 1) uK1 _).mp hbad
      rw [huK1_inv] at hμ
      let idx : Fin (m * p) := ⟨j.1 * p + μ.val, by
        have h1 : j.1 + 1 ≤ m := j.2
        have h2 : μ.val < p := ZMod.val_lt μ
        nlinarith⟩
      have hj_eq : jOf idx = j := by
        apply Fin.ext; dsimp only [jOf, idx]
        rw [mul_comm j.1 p, Nat.mul_add_div hp_pos_nat, Nat.div_eq_of_lt (ZMod.val_lt μ), add_zero]
      have hmu_eq : muOf idx = μ := by
        dsimp only [muOf, idx]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt μ), ZMod.natCast_zmod_val]
      apply hw'_neg idx
      have hrew : Y idx * w' - D idx =
          vK1 ^ p * (asExtEmbed p (yK j) * w' - asExtEmbed p (dK j)) - mkScalar p μ := by
        dsimp only [Y, D]; rw [hj_eq, hmu_eq]; ring
      rwa [hrew]

end RCritLinearQE

/-! ## Section 5: Nonstandard Saturated Spine of `RCritUltra p` vs. `R1Ultra p` (All Primes $p \ge 2$) -/

section RCritUltraSpine

/-- Genuine nonprincipal ultrapower `RCritUltra p := ∏_𝒰 RCrit p` along `omegaUltra`. -/
abbrev RCritUltra (p : ℕ) [Fact p.Prime] := Filter.Germ (omegaUltra : Filter ℕ) (RCrit p)

/-- Diagonal ring embedding `diagRCritUltra p : RCrit p →+* RCritUltra p`. -/
def diagRCritUltra (p : ℕ) [Fact p.Prime] : RCrit p →+* RCritUltra p where
  toFun x := (fun _ : ℕ => x : RCritUltra p)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Stage-0 monomial `t^{1/p^n}` inside `RCrit p`. -/
def tRCrit (p n : ℕ) [Fact p.Prime] : RCrit p :=
  toRCrit p 0 (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w9 p n))

/-- Stage-0 top-end monomial `t^{1 - 1/p^n}` inside `RCrit p`. -/
def topEndRCrit (p n : ℕ) [Fact p.Prime] : RCrit p :=
  toRCrit p 0 (topEndR1 p n)

/-- Non-splitting critical parameter `β^* = diag((toRCrit p 0 (alpha0R1 p))^(p-1))` in `RCritUltra p`. -/
def betaRCritUltra (p : ℕ) [Fact p.Prime] : RCritUltra p :=
  diagRCritUltra p ((toRCrit p 0 (alpha0R1 p)) ^ (p - 1))

private theorem asExtIter_preserves_leadingVal (p : ℕ) [Fact p.Prime] {a : ℚ} {ha1 : a < 1}
    (k : ℕ) (x : R1Quot p) :
    HasLeadingVal p a ha1 (asExtIter p k x) ↔ HasLeadingVal p a ha1 x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [asExtIter_succ, asExtEmbed_preserves_leadingVal, ih]

private theorem toRCrit_t_inv_pow_dvd_iff (p n K : ℕ) [Fact p.Prime] (u : R1Quot p) :
    tRCrit p (n + 1) ∣ toRCrit p K u ↔ R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) u := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let tq : R1Quot p := monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow_w9 p (n + 1))
  have hlt1 : (1 : ℚ) / (p : ℚ) ^ (n + 1) < 1 := by
    rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero n)
  have hlift : tRCrit p (n + 1) = toRCrit p K (asExtIter p K tq) := by
    change mkRCrit p 0 tq = mkRCrit p K (asExtIter p K tq)
    rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
  have hlead0 : HasLeadingVal p (1 / (p : ℚ) ^ (n + 1)) hlt1 tq := by
    refine ⟨by unfold tq monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
      fun r hr => by unfold tq monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
  have hleadK : HasLeadingVal p (1 / (p : ℚ) ^ (n + 1)) hlt1 (asExtIter p K tq) :=
    (asExtIter_preserves_leadingVal p K tq).mpr hlead0
  rw [hlift, toRCrit_preserves_dvd, R1_dvd_iff_valGe]
  constructor
  · intro h; exact h.2 _ hlt1 hleadK
  · intro h
    refine ⟨fun h0 => (hleadK.1 (h0 ▸ r1Coeff_zero p _ hlt1)).elim, fun b hb1 hblead => ?_⟩
    rw [leadingVal_unique p hblead hleadK]; exact h

private theorem toRCrit_topEnd_dvd_iff (p n K : ℕ) [Fact p.Prime] (u : R1Quot p) :
    topEndRCrit p (n + 1) ∣ toRCrit p K u ↔ R1ValGe p (1 - (1 : ℚ) / (p : ℚ) ^ (n + 1)) u := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlt1 : 1 - (1 : ℚ) / (p : ℚ) ^ (n + 1) < 1 := by
    linarith [div_pos one_pos (pow_pos hp_pos (n + 1))]
  have hlift : topEndRCrit p (n + 1) = toRCrit p K (asExtIter p K (topEndR1 p (n + 1))) := by
    change mkRCrit p 0 (topEndR1 p (n + 1)) = mkRCrit p K (asExtIter p K (topEndR1 p (n + 1)))
    rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
  have hlead0 : HasLeadingVal p (1 - 1 / (p : ℚ) ^ (n + 1)) hlt1 (topEndR1 p (n + 1)) := by
    refine ⟨by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
      fun r hr => by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
  have hleadK : HasLeadingVal p (1 - 1 / (p : ℚ) ^ (n + 1)) hlt1 (asExtIter p K (topEndR1 p (n + 1))) :=
    (asExtIter_preserves_leadingVal p K _).mpr hlead0
  rw [hlift, toRCrit_preserves_dvd, R1_dvd_iff_valGe]
  constructor
  · intro h; exact h.2 _ hlt1 hleadK
  · intro h
    refine ⟨fun h0 => (hleadK.1 (h0 ▸ r1Coeff_zero p _ hlt1)).elim, fun b hb1 hblead => ?_⟩
    rw [leadingVal_unique p hblead hleadK]; exact h

private theorem diagRCritUltra_dvd_iff (p : ℕ) [Fact p.Prime] (a : RCrit p) (f : ℕ → RCrit p) :
    diagRCritUltra p a ∣ (f : RCritUltra p) ↔ ∀ᶠ k in (omegaUltra : Filter ℕ), a ∣ f k := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Filter.Germ.inductionOn with
    | h g =>
      have hev : ∀ᶠ k in (omegaUltra : Filter ℕ), f k = a * g k := Filter.Germ.coe_eq.mp hq
      exact hev.mono fun k hk => ⟨g k, hk⟩
  · intro hev
    classical
    let g : ℕ → RCrit p := fun k => if h : a ∣ f k then Classical.choose h else 0
    refine ⟨(g : RCritUltra p), Filter.Germ.coe_eq.mpr (hev.mono fun k hk => ?_)⟩
    change f k = a * g k
    dsimp only [g]; rw [dite_eq_left hk]
    exact Classical.choose_spec hk

/-- Standard-valuation prime ideal `PStdRCritUltra p = {x | ∃ n, t^{1/p^(n+1)} ∣ x}` inside `RCritUltra p`. -/
def PStdRCritUltra (p : ℕ) [Fact p.Prime] : Ideal (RCritUltra p) where
  carrier := {x | ∃ n : ℕ, diagRCritUltra p (tRCrit p (n + 1)) ∣ x}
  zero_mem' := ⟨0, dvd_zero _⟩
  add_mem' := fun {x y} ⟨n₁, hx⟩ ⟨n₂, hy⟩ => by
    let N := max n₁ n₂
    have hdiv : ∀ m ≤ N, diagRCritUltra p (tRCrit p (N + 1)) ∣ diagRCritUltra p (tRCrit p (m + 1)) := by
      intro m hm
      apply map_dvd (diagRCritUltra p)
      change tRCrit p (N + 1) ∣ toRCrit p 0
        (monomR1 p (1 / (p : ℚ) ^ (m + 1)) (by positivity) (isZInvP_inv_pow_w9 p (m + 1)))
      rw [toRCrit_t_inv_pow_dvd_iff]
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      have hle : (1 : ℚ) / (p : ℚ) ^ (N + 1) ≤ 1 / (p : ℚ) ^ (m + 1) :=
        one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
      intro q hq1 hqlt
      unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
    exact ⟨N, dvd_add (dvd_trans (hdiv n₁ (le_max_left _ _)) hx)
      (dvd_trans (hdiv n₂ (le_max_right _ _)) hy)⟩
  smul_mem' := fun c {_} ⟨n, hx⟩ => ⟨n, dvd_mul_of_dvd_right hx c⟩

/-- Infinitesimal top-end ideal `IInfRCritUltra p = {x | ∀ n, t^{1 - 1/p^(n+1)} ∣ x}` inside `RCritUltra p`. -/
def IInfRCritUltra (p : ℕ) [Fact p.Prime] : Ideal (RCritUltra p) where
  carrier := {x | ∀ n : ℕ, diagRCritUltra p (topEndRCrit p (n + 1)) ∣ x}
  zero_mem' := fun _ => dvd_zero _
  add_mem' := fun hx hy n => dvd_add (hx n) (hy n)
  smul_mem' := fun c {_} hx n => dvd_mul_of_dvd_right (hx n) c

theorem RCritUltra_satisfies_PAD (p : ℕ) [Fact p.Prime] : SatisfiesPAD (RCritUltra p) := by
  classical
  intro x
  induction x using Filter.Germ.inductionOn with
  | h f =>
    choose a ha using fun k => RCrit_satisfies_PAD p (f k)
    refine ⟨(a : RCritUltra p), fun y => ?_⟩
    induction y using Filter.Germ.inductionOn with
    | h g =>
      constructor
      · intro hfg
        have hEv : ∀ᶠ k in (omegaUltra : Filter ℕ), f k * g k = 0 := Filter.Germ.coe_eq.mp hfg
        have hdvd : ∀ᶠ k in (omegaUltra : Filter ℕ), a k ∣ g k := hEv.mono fun k hk => (ha k (g k)).mp hk
        let w : ℕ → RCrit p := fun k => if hd : a k ∣ g k then Classical.choose hd else 0
        refine ⟨(w : RCritUltra p), Filter.Germ.coe_eq.mpr (hdvd.mono fun k hk => ?_)⟩
        dsimp only [w]; rw [dite_eq_left hk]; exact Classical.choose_spec hk
      · rintro ⟨w, hw⟩
        induction w using Filter.Germ.inductionOn with
        | h h =>
          have hEv : ∀ᶠ k in (omegaUltra : Filter ℕ), g k = a k * h k := Filter.Germ.coe_eq.mp hw
          exact Filter.Germ.coe_eq.mpr (hEv.mono fun k hk => (ha k (g k)).mpr ⟨h k, hk⟩)

theorem PStdRCritUltra_isPrime (p : ℕ) [Fact p.Prime] : (PStdRCritUltra p).IsPrime := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    have h1 : (1 : RCritUltra p) ∈ PStdRCritUltra p := htop ▸ Submodule.mem_top
    obtain ⟨n, hdvd⟩ := h1
    have hev := (diagRCritUltra_dvd_iff p _ (fun _ => (1 : RCrit p))).mp hdvd
    obtain ⟨_, h0⟩ := hev.exists
    have hval : R1ValGe p (1 / (p : ℚ) ^ (n + 1)) (1 : R1Quot p) :=
      (toRCrit_t_inv_pow_dvd_iff p n 0 1).mp (by simpa [map_one] using h0)
    have hc := hval 0 one_pos (div_pos one_pos (pow_pos hp_pos (n + 1)))
    change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 0 at hc
    rw [r1Coeff_mkR1] at hc; simp at hc
  · intro x y hxy
    induction x using Filter.Germ.inductionOn with
    | h fx =>
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        obtain ⟨n, hdvd⟩ := hxy
        have hev := (diagRCritUltra_dvd_iff p _ (fun k => fx k * fy k)).mp hdvd
        have hor : ∀ᶠ k in (omegaUltra : Filter ℕ),
            tRCrit p (n + 2) ∣ fx k ∨ tRCrit p (n + 2) ∣ fy k := by
          refine hev.mono fun k hk => ?_
          obtain ⟨mx, ux, hux⟩ := exists_toRCrit p (fx k)
          obtain ⟨my, uy, huy⟩ := exists_toRCrit p (fy k)
          let K := max mx my
          let vx : R1Quot p := asExtIter p (K - mx) ux
          let vy : R1Quot p := asExtIter p (K - my) uy
          have hfxK : fx k = toRCrit p K vx := by
            rw [← hux]; change mkRCrit p mx ux = mkRCrit p K (asExtIter p (K - mx) ux)
            rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
          have hfyK : fy k = toRCrit p K vy := by
            rw [← huy]; change mkRCrit p my uy = mkRCrit p K (asExtIter p (K - my) uy)
            rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
          rw [hfxK, hfyK, ← map_mul, toRCrit_t_inv_pow_dvd_iff] at hk
          rw [hfxK, hfyK, toRCrit_t_inv_pow_dvd_iff, toRCrit_t_inv_pow_dvd_iff]
          by_contra hboth; push Not at hboth
          have hvx_ne : vx ≠ 0 := fun h0 => hboth.1 (h0 ▸ r1ValGe_zero p _)
          have hvy_ne : vy ≠ 0 := fun h0 => hboth.2 (h0 ▸ r1ValGe_zero p _)
          obtain ⟨a, ha1, _, _, ha_lead⟩ := exists_leadingVal_of_ne_zero p hvx_ne
          obtain ⟨b, hb1, _, _, hb_lead⟩ := exists_leadingVal_of_ne_zero p hvy_ne
          have ha_lt : a < 1 / (p : ℚ) ^ (n + 2) := by
            by_contra hge; exact hboth.1 fun q _ hlt => ha_lead.2 q (lt_of_lt_of_le hlt (not_lt.mp hge))
          have hb_lt : b < 1 / (p : ℚ) ^ (n + 2) := by
            by_contra hge; exact hboth.2 fun q _ hlt => hb_lead.2 q (lt_of_lt_of_le hlt (not_lt.mp hge))
          have hab_lt : a + b < 1 / (p : ℚ) ^ (n + 1) := by
            have h2p : (2 : ℚ) / (p : ℚ) ^ (n + 2) ≤ 1 / (p : ℚ) ^ (n + 1) := by
              rw [pow_succ (p : ℚ) (n + 1), div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [pow_pos hp_pos (n + 1)]
            have hsum2 : (1 : ℚ) / (p : ℚ) ^ (n + 2) + 1 / (p : ℚ) ^ (n + 2) = 2 / (p : ℚ) ^ (n + 2) := by ring
            linarith
          have hab_lt1 : a + b < 1 := lt_trans hab_lt
            (by rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ (by linarith) (Nat.succ_ne_zero _))
          obtain ⟨gx, hgx⟩ := Quotient.exists_rep vx
          obtain ⟨gy, hgy⟩ := Quotient.exists_rep vy
          have hgx_in : InR1 p gx.1 := gx.2; have hgy_in : InR1 p gy.1 := gy.2
          have hvx_eq : vx = mkR1 p gx.1 hgx_in := hgx.symm
          have hvy_eq : vy = mkR1 p gy.1 hgy_in := hgy.symm
          have hgx_ne : gx.1.coeff a ≠ 0 := by have h := ha_lead.1; rwa [hvx_eq, r1Coeff_mkR1] at h
          have hgy_ne : gy.1.coeff b ≠ 0 := by have h := hb_lead.1; rwa [hvy_eq, r1Coeff_mkR1] at h
          have hgx_min : ∀ q < a, gx.1.coeff q = 0 := fun q hq => by
            have h := ha_lead.2 q hq; rwa [hvx_eq, r1Coeff_mkR1] at h
          have hgy_min : ∀ q < b, gy.1.coeff q = 0 := fun q hq => by
            have h := hb_lead.2 q hq; rwa [hvy_eq, r1Coeff_mkR1] at h
          have hzero := hk (a + b) hab_lt1 hab_lt
          rw [hvx_eq, hvy_eq, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at hzero
          have hmem : (a, b) ∈ Finset.antidiagonal gx.1.isPWO_support gy.1.isPWO_support (a + b) := by
            rw [Finset.mem_antidiagonal]
            exact ⟨(HahnSeries.mem_support _ _).mpr hgx_ne, (HahnSeries.mem_support _ _).mpr hgy_ne, rfl⟩
          rw [Finset.sum_eq_single (a, b)] at hzero
          · exact mul_ne_zero hgx_ne hgy_ne hzero
          · intro t ht hne; rw [Finset.mem_antidiagonal] at ht
            by_cases h1 : t.1 < a
            · rw [hgx_min t.1 h1, zero_mul]
            · by_cases h2 : t.2 < b
              · rw [hgy_min t.2 h2, mul_zero]
              · exfalso; apply hne; ext <;> linarith [ht.2.2]
          · intro hnot; exact absurd hmem hnot
        rcases Ultrafilter.eventually_or.mp hor with hx_ev | hy_ev
        · left; exact ⟨n + 1, (diagRCritUltra_dvd_iff p _ fx).mpr hx_ev⟩
        · right; exact ⟨n + 1, (diagRCritUltra_dvd_iff p _ fy).mpr hy_ev⟩

theorem IInfRCritUltra_sq_zero (p : ℕ) [Fact p.Prime] {x y : RCritUltra p}
    (hx : x ∈ IInfRCritUltra p) (hy : y ∈ IInfRCritUltra p) : x * y = 0 := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨a, ha⟩ := hx 0
  obtain ⟨b, hb⟩ := hy 0
  rw [ha, hb]
  have hsq0 : topEndR1 p 1 * topEndR1 p 1 = 0 := by
    unfold topEndR1; rw [← mkR1_mul, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_mul_single, one_mul]
    intro q hq; rw [HahnSeries.coeff_single, HahnSeries.coeff_zero]; apply ite_eq_right
    have h1p : (1 : ℚ) / (p : ℚ) ^ 1 ≤ 1 / 2 := by
      rw [pow_one]; exact one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h0 : diagRCritUltra p (topEndRCrit p 1) * diagRCritUltra p (topEndRCrit p 1) = 0 := by
    unfold topEndRCrit; rw [← map_mul, ← map_mul, hsq0, map_zero, map_zero]
  calc diagRCritUltra p (topEndRCrit p 1) * a * (diagRCritUltra p (topEndRCrit p 1) * b)
      = (diagRCritUltra p (topEndRCrit p 1) * diagRCritUltra p (topEndRCrit p 1)) * (a * b) := by ring
    _ = 0 := by rw [h0, zero_mul]

theorem IInfRCritUltra_nontrivial (p : ℕ) [Fact p.Prime] :
    ∃ η : RCritUltra p, η ∈ IInfRCritUltra p ∧ η ≠ 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  let η : RCritUltra p := (fun k : ℕ => topEndRCrit p (k + 1) : RCritUltra p)
  refine ⟨η, fun n => ?_, ?_⟩
  · rw [diagRCritUltra_dvd_iff]
    refine (eventually_ge_omegaUltra n).mono fun k hk => ?_
    change topEndRCrit p (n + 1) ∣ toRCrit p 0 (topEndR1 p (k + 1))
    rw [toRCrit_topEnd_dvd_iff]
    intro q _ hqlt
    have hle : (1 : ℚ) / (p : ℚ) ^ (k + 1) ≤ 1 / (p : ℚ) ^ (n + 1) :=
      one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
    unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
  · intro h0
    have hev : ∀ᶠ k in (omegaUltra : Filter ℕ), topEndRCrit p (k + 1) = 0 := Filter.Germ.coe_eq.mp h0
    obtain ⟨k, hk⟩ := hev.exists
    have h1 : topEndR1 p (k + 1) = 0 := toRCrit_injective p 0 (by rw [map_zero]; exact hk)
    have hlt1 : 1 - (1 : ℚ) / (p : ℚ) ^ (k + 1) < 1 := by linarith [div_pos one_pos (pow_pos hp_pos (k + 1))]
    have hc := congrArg (r1Coeff p (1 - 1 / (p : ℚ) ^ (k + 1)) hlt1) h1
    rw [r1Coeff_zero] at hc; unfold topEndR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc

theorem IInfRCritUltra_eq_ann_PStd (p : ℕ) [Fact p.Prime] (x : RCritUltra p) :
    x ∈ IInfRCritUltra p ↔ ∀ y ∈ PStdRCritUltra p, x * y = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  constructor
  · intro hx y ⟨n, b, hb⟩
    obtain ⟨a, ha⟩ := hx n
    have hkill : topEndR1 p (n + 1) *
        monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow_w9 p (n + 1)) = 0 := by
      unfold topEndR1 monomR1
      rw [← mkR1_mul, ← mkR1_zero, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
      intro q hq; rw [HahnSeries.coeff_single, HahnSeries.coeff_zero]; apply ite_eq_right; linarith
    have h0 : diagRCritUltra p (topEndRCrit p (n + 1)) * diagRCritUltra p (tRCrit p (n + 1)) = 0 := by
      unfold topEndRCrit tRCrit; rw [← map_mul, ← map_mul, hkill, map_zero, map_zero]
    rw [ha, hb]
    calc diagRCritUltra p (topEndRCrit p (n + 1)) * a * (diagRCritUltra p (tRCrit p (n + 1)) * b)
        = (diagRCritUltra p (topEndRCrit p (n + 1)) * diagRCritUltra p (tRCrit p (n + 1))) * (a * b) := by ring
      _ = 0 := by rw [h0, zero_mul]
  · intro hann n
    induction x using Filter.Germ.inductionOn with
    | h fx =>
      have hmemP : diagRCritUltra p (tRCrit p (n + 1)) ∈ PStdRCritUltra p := ⟨n, dvd_rfl⟩
      have hmul0 := hann _ hmemP
      have hev : ∀ᶠ k in (omegaUltra : Filter ℕ), fx k * tRCrit p (n + 1) = 0 :=
        Filter.Germ.coe_eq.mp hmul0
      rw [diagRCritUltra_dvd_iff]
      refine hev.mono fun k hk => ?_
      obtain ⟨K, u, hu_eq⟩ := exists_toRCrit p (fx k)
      rw [← hu_eq] at hk ⊢
      rw [toRCrit_topEnd_dvd_iff]
      -- `toRCrit p K u * tRCrit p (n + 1) = 0` → `u * asExtIter p K t_{n+1} = 0` → `R1ValGe (1 - 1/p^(n+1)) u`!
      let tq := monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow_w9 p (n + 1))
      have hlift : tRCrit p (n + 1) = toRCrit p K (asExtIter p K tq) := by
        change mkRCrit p 0 tq = mkRCrit p K (asExtIter p K tq)
        rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
      rw [hlift, ← map_mul, ← map_zero (toRCrit p K)] at hk
      have hu0 : u * asExtIter p K tq = 0 := toRCrit_injective p K hk
      have hlt1 : (1 : ℚ) / (p : ℚ) ^ (n + 1) < 1 := by
        rw [div_lt_one (pow_pos hp_pos _)]
        exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (Nat.succ_ne_zero n)
      have hlead_tq : HasLeadingVal p (1 / (p : ℚ) ^ (n + 1)) hlt1 (asExtIter p K tq) :=
        (asExtIter_preserves_leadingVal p K tq).mpr
          ⟨by unfold tq monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
           fun r hr => by unfold tq monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
      intro q _ hqlt
      by_contra hne
      have hu_ne : u ≠ 0 := fun h0 => hne (h0 ▸ r1Coeff_zero p q _)
      obtain ⟨a, ha1, _, _, ha_lead⟩ := exists_leadingVal_of_ne_zero p hu_ne
      have ha_le : a ≤ q := by by_contra hgt; exact hne (ha_lead.2 q (not_le.mp hgt))
      have hsum_lt1 : a + 1 / (p : ℚ) ^ (n + 1) < 1 := by linarith
      obtain ⟨gu, hgu⟩ := Quotient.exists_rep u
      obtain ⟨gt, hgt⟩ := Quotient.exists_rep (asExtIter p K tq)
      have hgu_in : InR1 p gu.1 := gu.2; have hgt_in : InR1 p gt.1 := gt.2
      have hu_mk : u = mkR1 p gu.1 hgu_in := hgu.symm
      have ht_mk : asExtIter p K tq = mkR1 p gt.1 hgt_in := hgt.symm
      have hgu_ne : gu.1.coeff a ≠ 0 := by have h := ha_lead.1; rwa [hu_mk, r1Coeff_mkR1] at h
      have hgt_ne : gt.1.coeff (1 / (p : ℚ) ^ (n + 1)) ≠ 0 := by
        have h := hlead_tq.1; rwa [ht_mk, r1Coeff_mkR1] at h
      have hgu_min : ∀ r < a, gu.1.coeff r = 0 := fun r hr => by
        have h := ha_lead.2 r hr; rwa [hu_mk, r1Coeff_mkR1] at h
      have hgt_min : ∀ r < 1 / (p : ℚ) ^ (n + 1), gt.1.coeff r = 0 := fun r hr => by
        have h := hlead_tq.2 r hr; rwa [ht_mk, r1Coeff_mkR1] at h
      have hc := congrArg (r1Coeff p (a + 1 / (p : ℚ) ^ (n + 1)) hsum_lt1) hu0
      rw [hu_mk, ht_mk, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_zero, HahnSeries.coeff_mul] at hc
      have hmem : (a, 1 / (p : ℚ) ^ (n + 1)) ∈
          Finset.antidiagonal gu.1.isPWO_support gt.1.isPWO_support (a + 1 / (p : ℚ) ^ (n + 1)) := by
        rw [Finset.mem_antidiagonal]
        exact ⟨(HahnSeries.mem_support _ _).mpr hgu_ne, (HahnSeries.mem_support _ _).mpr hgt_ne, rfl⟩
      rw [Finset.sum_eq_single (a, 1 / (p : ℚ) ^ (n + 1))] at hc
      · exact mul_ne_zero hgu_ne hgt_ne hc
      · intro t ht hne'; rw [Finset.mem_antidiagonal] at ht
        by_cases h1 : t.1 < a
        · rw [hgu_min t.1 h1, zero_mul]
        · by_cases h2 : t.2 < 1 / (p : ℚ) ^ (n + 1)
          · rw [hgt_min t.2 h2, mul_zero]
          · exfalso; apply hne'; ext <;> linarith [ht.2.2]
      · intro hnot; exact absurd hmem hnot

theorem PStdRCritUltra_eq_ann_IInf (p : ℕ) [Fact p.Prime] (x : RCritUltra p) :
    x ∈ PStdRCritUltra p ↔ ∀ y ∈ IInfRCritUltra p, x * y = 0 := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  constructor
  · intro hx y hy; rw [mul_comm]; exact (IInfRCritUltra_eq_ann_PStd p y).mp hy x hx
  · intro hann
    by_contra hx_not
    induction x using Filter.Germ.inductionOn with
    | h f =>
      have hnot_dvd : ∀ n : ℕ, ∀ᶠ k in (omegaUltra : Filter ℕ), ¬ (tRCrit p (n + 1) ∣ f k) := by
        intro n
        by_contra h
        have hmem : {k : ℕ | tRCrit p (n + 1) ∣ f k} ∈ (omegaUltra : Filter ℕ) := by
          rcases omegaUltra.mem_or_compl_mem {k : ℕ | tRCrit p (n + 1) ∣ f k} with hm | hc
          · exact hm
          · exact (h hc).elim
        exact hx_not ⟨n, (diagRCritUltra_dvd_iff p _ f).mpr hmem⟩
      let m : ℕ → ℕ := fun k =>
        let S := (Finset.range (k + 1)).filter (fun n => ¬ (tRCrit p (n + 1) ∣ f k))
        if hS : S.Nonempty then S.max' hS else 0
      let y : ℕ → RCrit p := fun k => topEndRCrit p (m k + 1)
      have hy_mem : (y : RCritUltra p) ∈ IInfRCritUltra p := by
        intro N
        rw [diagRCritUltra_dvd_iff]
        have hEv := (eventually_ge_omegaUltra N).and (hnot_dvd N)
        refine hEv.mono fun k ⟨hkN, hnd⟩ => ?_
        have hN_in : N ∈ (Finset.range (k + 1)).filter (fun n => ¬ (tRCrit p (n + 1) ∣ f k)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnd⟩
        have hm_ge : N ≤ m k := by
          dsimp only [m]; rw [dite_eq_left ⟨N, hN_in⟩]; exact Finset.le_max' _ N hN_in
        change topEndRCrit p (N + 1) ∣ toRCrit p 0 (topEndR1 p (m k + 1))
        rw [toRCrit_topEnd_dvd_iff]
        intro q _ hqlt
        have hle : (1 : ℚ) / (p : ℚ) ^ (m k + 1) ≤ 1 / (p : ℚ) ^ (N + 1) :=
          one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
        unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
      have hzero : ∀ᶠ k in (omegaUltra : Filter ℕ), f k * y k = 0 :=
        Filter.Germ.coe_eq.mp (hann (y : RCritUltra p) hy_mem)
      rcases (hzero.and (hnot_dvd 0)).exists with ⟨k, hfk_mul, hnd0⟩
      have h0_in : 0 ∈ (Finset.range (k + 1)).filter (fun n => ¬ (tRCrit p (n + 1) ∣ f k)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hnd0⟩
      have hnd_mk : ¬ (tRCrit p (m k + 1) ∣ f k) := by
        have hmeq : m k = ((Finset.range (k + 1)).filter (fun n => ¬ (tRCrit p (n + 1) ∣ f k))).max' ⟨0, h0_in⟩ :=
          dite_eq_left ⟨0, h0_in⟩
        exact hmeq.symm ▸ (Finset.mem_filter.mp (Finset.max'_mem _ ⟨0, h0_in⟩)).2
      obtain ⟨K, u, hu_eq⟩ := exists_toRCrit p (f k)
      rw [← hu_eq] at hfk_mul hnd_mk
      rw [toRCrit_t_inv_pow_dvd_iff] at hnd_mk
      have hu_ne : u ≠ 0 := fun h0 => hnd_mk (h0 ▸ r1ValGe_zero p _)
      obtain ⟨a, ha1, _, _, ha_lead⟩ := exists_leadingVal_of_ne_zero p hu_ne
      have ha_lt : a < 1 / (p : ℚ) ^ (m k + 1) := by
        by_contra hge
        exact hnd_mk fun q _ hlt => ha_lead.2 q (lt_of_lt_of_le hlt (not_lt.mp hge))
      have hlift_y : y k = toRCrit p K (asExtIter p K (topEndR1 p (m k + 1))) := by
        dsimp only [y, topEndRCrit]
        change mkRCrit p 0 _ = mkRCrit p K _
        rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
      rw [hlift_y, ← map_mul, ← map_zero (toRCrit p K)] at hfk_mul
      have hu0 := toRCrit_injective p K hfk_mul
      have hlt_top : 1 - (1 : ℚ) / (p : ℚ) ^ (m k + 1) < 1 := by
        linarith [div_pos one_pos (pow_pos hp_pos (m k + 1))]
      have hlead_top : HasLeadingVal p (1 - 1 / (p : ℚ) ^ (m k + 1)) hlt_top
          (asExtIter p K (topEndR1 p (m k + 1))) :=
        (asExtIter_preserves_leadingVal p K _).mpr
          ⟨by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
           fun r hr => by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
      have hsum_lt1 : a + (1 - 1 / (p : ℚ) ^ (m k + 1)) < 1 := by linarith
      obtain ⟨gu, hgu⟩ := Quotient.exists_rep u
      obtain ⟨gt, hgt⟩ := Quotient.exists_rep (asExtIter p K (topEndR1 p (m k + 1)))
      have hgu_in : InR1 p gu.1 := gu.2; have hgt_in : InR1 p gt.1 := gt.2
      have hu_mk : u = mkR1 p gu.1 hgu_in := hgu.symm
      have ht_mk : asExtIter p K (topEndR1 p (m k + 1)) = mkR1 p gt.1 hgt_in := hgt.symm
      have hgu_ne : gu.1.coeff a ≠ 0 := by have h := ha_lead.1; rwa [hu_mk, r1Coeff_mkR1] at h
      have hgt_ne : gt.1.coeff (1 - 1 / (p : ℚ) ^ (m k + 1)) ≠ 0 := by
        have h := hlead_top.1; rwa [ht_mk, r1Coeff_mkR1] at h
      have hgu_min : ∀ r < a, gu.1.coeff r = 0 := fun r hr => by
        have h := ha_lead.2 r hr; rwa [hu_mk, r1Coeff_mkR1] at h
      have hgt_min : ∀ r < 1 - 1 / (p : ℚ) ^ (m k + 1), gt.1.coeff r = 0 := fun r hr => by
        have h := hlead_top.2 r hr; rwa [ht_mk, r1Coeff_mkR1] at h
      have hc := congrArg (r1Coeff p (a + (1 - 1 / (p : ℚ) ^ (m k + 1))) hsum_lt1) hu0
      rw [hu_mk, ht_mk, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_zero, HahnSeries.coeff_mul] at hc
      have hmem : (a, 1 - 1 / (p : ℚ) ^ (m k + 1)) ∈
          Finset.antidiagonal gu.1.isPWO_support gt.1.isPWO_support (a + (1 - 1 / (p : ℚ) ^ (m k + 1))) := by
        rw [Finset.mem_antidiagonal]
        exact ⟨(HahnSeries.mem_support _ _).mpr hgu_ne, (HahnSeries.mem_support _ _).mpr hgt_ne, rfl⟩
      rw [Finset.sum_eq_single (a, 1 - 1 / (p : ℚ) ^ (m k + 1))] at hc
      · exact mul_ne_zero hgu_ne hgt_ne hc
      · intro t ht hne'; rw [Finset.mem_antidiagonal] at ht
        by_cases h1 : t.1 < a
        · rw [hgu_min t.1 h1, zero_mul]
        · by_cases h2 : t.2 < 1 - 1 / (p : ℚ) ^ (m k + 1)
          · rw [hgt_min t.2 h2, mul_zero]
          · exfalso; apply hne'; ext <;> linarith [ht.2.2]
      · intro hnot; exact absurd hmem hnot

theorem RCritUltra_one_not_H (p : ℕ) [Fact p.Prime] :
    ¬ ∃ z : RCritUltra p, z ^ p - betaRCritUltra p * z = 1 := by
  rintro ⟨z, hz⟩
  induction z using Filter.Germ.inductionOn with
  | h fz =>
    have hev : ∀ᶠ k in (omegaUltra : Filter ℕ),
        fz k ^ p - (toRCrit p 0 (alpha0R1 p)) ^ (p - 1) * fz k = 1 := Filter.Germ.coe_eq.mp hz
    obtain ⟨k, hk⟩ := hev.exists
    exact RCrit_alpha0_not_split p ⟨fz k, hk⟩

theorem RCritUltra_H_add_IInf_eq_univ (p : ℕ) [Fact p.Prime] (r : RCritUltra p) :
    ∃ z : RCritUltra p, ∃ e ∈ IInfRCritUltra p, (z ^ p - betaRCritUltra p * z) + e = r := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_lt.le
  -- First prove pointwise density in `RCrit p` at every tolerance `1 / p^(k + 1)`!
  have hpointwise : ∀ (x : RCrit p) (k : ℕ), ∃ z e : RCrit p,
      topEndRCrit p (k + 1) ∣ e ∧ (z ^ p - (toRCrit p 0 (alpha0R1 p)) ^ (p - 1) * z) + e = x := by
    intro x k
    obtain ⟨K, xK, rfl⟩ := exists_toRCrit p x
    let t1 : R1Quot p := monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 p 1)
    let u0_unit : IsUnit (invOneAddMonom p 3) :=
      isUnit_iff_exists_inv.mpr ⟨1 + monomR1 p (1 / (p : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w9 p 3),
        invOneAddMonom_mul p 3⟩
    let uK_unit : IsUnit (asExtIter p K (invOneAddMonom p 3)) := u0_unit.map (asExtIter p K)
    let PK_unit : IsUnit (pascalPN p 1 K) := pascalPN_isUnit p 1 K
    let vK_unit : IsUnit (uK_unit.unit⁻¹.val * pascalPN p 1 K) :=
      IsUnit.mul uK_unit.unit⁻¹.isUnit PK_unit
    let uK : (R1Quot p)ˣ := vK_unit.unit⁻¹
    have hαK_eq : asExtIter p K (alpha0R1 p) = t1 * (uK : R1Quot p) := by
      have hprod : asExtIter p K (alpha0R1 p) * (uK_unit.unit⁻¹.val * pascalPN p 1 K) = t1 := by
        dsimp only [alpha0R1, phiNWitnessR1]
        rw [map_mul]
        calc asExtIter p K t1 * asExtIter p K (invOneAddMonom p 3) *
              (uK_unit.unit⁻¹.val * pascalPN p 1 K)
            = (asExtIter p K t1 * pascalPN p 1 K) *
              (uK_unit.unit.val * uK_unit.unit⁻¹.val) := by
                change asExtIter p K t1 * uK_unit.unit.val * (uK_unit.unit⁻¹.val * pascalPN p 1 K) = _
                ring
          _ = t1 * 1 := by rw [asExtIter_invPow_mul_pascalPN p 1 K, Units.mul_inv]
          _ = t1 := mul_one t1
      have hinv : (uK⁻¹ : (R1Quot p)ˣ).val = uK_unit.unit⁻¹.val * pascalPN p 1 K := by simp [uK]
      calc asExtIter p K (alpha0R1 p)
          = asExtIter p K (alpha0R1 p) * ((uK⁻¹ : (R1Quot p)ˣ).val * (uK : R1Quot p)) := by
            rw [Units.inv_mul, mul_one]
        _ = (asExtIter p K (alpha0R1 p) * (uK⁻¹ : (R1Quot p)ˣ).val) * (uK : R1Quot p) := by ring
        _ = t1 * (uK : R1Quot p) := by rw [hinv, hprod]
    let uInvK : R1Quot p := (uK⁻¹ : (R1Quot p)ˣ).val
    -- Apply `R1_asOp_crit_dense` to `uInvK ^ p * xK` at `ε = 1 / p^(k + 1)`!
    obtain ⟨fx, hfx⟩ := Quotient.exists_rep (uInvK ^ p * xK)
    have hfx_in : InR1 p fx.1 := fx.2
    have hfx_mk : uInvK ^ p * xK = mkR1 p fx.1 hfx_in := hfx.symm
    obtain ⟨zH, wH, hzH_in, hwH_in, hwH_supp, hsol⟩ :=
      R1_asOp_crit_dense p hfx_in (div_pos one_pos (pow_pos hp_pos (k + 1)))
    let zK : R1Quot p := mkR1 p zH hzH_in
    let mK : R1Quot p := mkR1 p (-wH) (inR1_neg hwH_in)
    have hmK_ge : R1ValGe p (1 - 1 / (p : ℚ) ^ (k + 1)) mK := by
      intro q _ hqlt
      dsimp only [mK]; rw [r1Coeff_mkR1, HahnSeries.coeff_neg]
      by_contra hne
      have hmem : q ∈ wH.support := (HahnSeries.mem_support _ _).mpr (fun h0 => hne (by rw [h0, neg_zero]))
      linarith [(hwH_supp q hmem).1]
    have hzK_eq : (zK ^ p - betaR1 p * zK) + mK = uInvK ^ p * xK := by
      rw [hfx_mk]; dsimp only [zK, mK]
      have hβ_in : InR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ))) :=
        inR1_single (by
          have : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp1
          linarith) (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1
      have hβ_mk : betaR1 p = mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ))) hβ_in := rfl
      rw [hβ_mk, ← mkR1_pow, ← mkR1_mul]
      have hsub : mkR1 p (zH ^ p) (inR1_pow hzH_in p) -
          mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ)) * zH) (inR1_mul hβ_in hzH_in) =
          mkR1 p (zH ^ p - tQ p (1 - (1 : ℚ) / (p : ℚ)) * zH)
            (inR1_sub (inR1_pow hzH_in p) (inR1_mul hβ_in hzH_in)) := rfl
      rw [hsub, ← mkR1_add, mkR1_eq_iff]
      intro q hq
      have hq_as : (zH ^ p - tQ p (1 - (1 : ℚ) / (p : ℚ)) * zH).coeff q = (fx.1 + wH).coeff q := hsol q hq
      rw [HahnSeries.coeff_add, HahnSeries.coeff_neg, hq_as, HahnSeries.coeff_add]; ring
    have hβ : t1 ^ (p - 1) = betaR1 p := by
      dsimp only [t1]; rw [monomR1_pow_w9]; unfold monomR1 betaR1; rw [mkR1_eq_iff]
      have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 1) = 1 - 1 / (p : ℚ) := by
        rw [pow_one, Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]; field_simp [hp_pos.ne']
      rw [heq]; exact truncEq_refl _
    refine ⟨toRCrit p K (zK * (uK : R1Quot p)), toRCrit p K (mK * (uK : R1Quot p) ^ p), ?_, ?_⟩
    · rw [toRCrit_topEnd_dvd_iff]
      have hmul := r1ValGe_mul p hmK_ge (r1ValGe_zero_all p ((uK : R1Quot p) ^ p))
      rwa [add_zero] at hmul
    · have hlift_α : toRCrit p 0 (alpha0R1 p) = toRCrit p K (asExtIter p K (alpha0R1 p)) := by
        change mkRCrit p 0 _ = mkRCrit p K _
        rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
      rw [hlift_α, hαK_eq, ← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_add]
      congr 1
      have hmul := congrArg (· * (uK : R1Quot p) ^ p) hzK_eq
      have hrhs : uInvK ^ p * xK * (uK : R1Quot p) ^ p = xK := by
        calc uInvK ^ p * xK * (uK : R1Quot p) ^ p = (uInvK * (uK : R1Quot p)) ^ p * xK := by
              rw [mul_pow]; ring
          _ = xK := by dsimp only [uInvK]; rw [Units.inv_mul, one_pow, one_mul]
      rw [hrhs, add_mul, sub_mul] at hmul
      rw [← hmul, mul_pow, mul_pow, hβ]
      congr 1; congr 1
      calc betaR1 p * (uK : R1Quot p) ^ (p - 1) * (zK * (uK : R1Quot p))
          = betaR1 p * zK * ((uK : R1Quot p) ^ (p - 1) * (uK : R1Quot p)) := by ring
        _ = betaR1 p * zK * (uK : R1Quot p) ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_lt.le]
  induction r using Filter.Germ.inductionOn with
  | h fr =>
    choose gz ge hspec using fun k => hpointwise (fr k) k
    refine ⟨(gz : RCritUltra p), (ge : RCritUltra p), ?_,
      Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k => (hspec k).2)⟩
    intro n
    rw [diagRCritUltra_dvd_iff]
    refine (eventually_ge_omegaUltra n).mono fun k hk => ?_
    have hdiv_step : topEndRCrit p (n + 1) ∣ topEndRCrit p (k + 1) := by
      change topEndRCrit p (n + 1) ∣ toRCrit p 0 (topEndR1 p (k + 1))
      rw [toRCrit_topEnd_dvd_iff]
      intro q _ hqlt
      have hle : (1 : ℚ) / (p : ℚ) ^ (k + 1) ≤ 1 / (p : ℚ) ^ (n + 1) :=
        one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
      unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
    exact dvd_trans hdiv_step (hspec k).1

private theorem rcrit_pow_prime_iter_add (p : ℕ) [Fact p.Prime] (k : ℕ) (a b : RCrit p) :
    (a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, rcrit_add_pow_prime, ← pow_mul, ← pow_mul, ← pow_succ]

private theorem rcrit_pow_prime_iter_sub (p : ℕ) [Fact p.Prime] (k : ℕ) (a b : RCrit p) :
    (a - b) ^ (p ^ k) = a ^ (p ^ k) - b ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, rcrit_sub_pow_prime, ← pow_mul, ← pow_mul, ← pow_succ]

/-- **HEADLINE THEOREM 5A (Wild Non-Tameness of `RCritUltra p / PStdRCritUltra p`, All Primes $p \ge 2$):**
Via the 5-line Frobenius-$p^{n+1}$-lift trick reducing directly to `RCrit_alpha0_not_split p`,
the coarsened residue domain `RCritUltra p / PStdRCritUltra p` reproduces the exact same
subcritical wild Artin–Schreier obstruction as `R1Ultra p / PStdUltra p`! -/
theorem RCritUltra_mod_PStd_wild_subcrit (p : ℕ) [Fact p.Prime] :
    ∃ ε : RCritUltra p, ε ∉ PStdRCritUltra p ∧
      ¬ ∃ z : RCritUltra p ⧸ PStdRCritUltra p,
        z ^ p - (Ideal.Quotient.mk (PStdRCritUltra p) ε) ^ (p - 1) * z =
          (Ideal.Quotient.mk (PStdRCritUltra p) ε) ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  let fepsR1 (n : ℕ) : R1Quot p :=
    monomR1 p (1 / (p : ℚ) ^ (n + 2)) (by positivity) (isZInvP_inv_pow_w9 p (n + 2)) *
      invOneAddMonom p (n + 4)
  let feps (n : ℕ) : RCrit p := toRCrit p 0 (fepsR1 n)
  let ε : RCritUltra p := (feps : RCritUltra p)
  refine ⟨ε, ?_, ?_⟩
  · -- Part 1: `ε ∉ PStdRCritUltra p`!
    rintro ⟨N, hdvd⟩
    have hev := (diagRCritUltra_dvd_iff p _ feps).mp hdvd
    obtain ⟨n, hn_dvd, hn_ge⟩ := (hev.and (eventually_ge_omegaUltra N)).exists
    have hval := (toRCrit_t_inv_pow_dvd_iff p N 0 (fepsR1 n)).mp hn_dvd
    have hlt : (1 : ℚ) / (p : ℚ) ^ (n + 2) < 1 / (p : ℚ) ^ (N + 1) := by
      rw [div_lt_div_iff₀ (pow_pos hp_pos _) (pow_pos hp_pos _), one_mul, one_mul]
      exact pow_lt_pow_right₀ hp_gt1 (by omega)
    have hlt1 : (1 : ℚ) / (p : ℚ) ^ (n + 2) < 1 := by
      rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (by omega)
    -- Multiply `fepsR1 n` by `1 + t^{1/p^(n+4)}` to get `t^{1/p^(n+2)}`, which still has `R1ValGe (1/p^(N+1))`!
    have hmul_val : R1ValGe p (1 / (p : ℚ) ^ (N + 1))
        (monomR1 p (1 / (p : ℚ) ^ (n + 2)) (by positivity) (isZInvP_inv_pow_w9 p (n + 2))) := by
      have h1 := r1ValGe_mul p hval
        (r1ValGe_zero_all p (1 + monomR1 p (1 / (p : ℚ) ^ (n + 4)) (by positivity) (isZInvP_inv_pow_w9 p (n + 4))))
      rw [add_zero] at h1
      have hcancel : fepsR1 n *
          (1 + monomR1 p (1 / (p : ℚ) ^ (n + 4)) (by positivity) (isZInvP_inv_pow_w9 p (n + 4))) =
          monomR1 p (1 / (p : ℚ) ^ (n + 2)) (by positivity) (isZInvP_inv_pow_w9 p (n + 2)) := by
        dsimp only [fepsR1]; rw [mul_assoc, invOneAddMonom_mul p (n + 4), mul_one]
      rwa [hcancel] at h1
    have hc := hmul_val _ hlt1 hlt
    unfold monomR1 at hc; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  · -- Part 2: Frobenius-`p^(n+1)` lift annihilates the mod-`P_std` error and splits `alpha0R1 p`!
    rintro ⟨zQ, hzQ⟩
    obtain ⟨zU, rfl⟩ := Ideal.Quotient.mk_surjective zQ
    rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq] at hzQ
    obtain ⟨N, hdvd⟩ := hzQ
    induction zU using Filter.Germ.inductionOn with
    | h fz =>
      have hev := (diagRCritUltra_dvd_iff p _
        (fun n => fz n ^ p - feps n ^ (p - 1) * fz n - feps n ^ (p - 1))).mp hdvd
      obtain ⟨n, ⟨r, hr⟩, hn_ge⟩ := (hev.and (eventually_ge_omegaUltra N)).exists
      -- Key 1: `(tRCrit p (N + 1)) ^ (p ^ (n + 1)) = 0`!
      have ht_kill : (tRCrit p (N + 1)) ^ (p ^ (n + 1)) = 0 := by
        dsimp only [tRCrit]; rw [← map_pow]
        have h0 : (monomR1 p (1 / (p : ℚ) ^ (N + 1)) (by positivity) (isZInvP_inv_pow_w9 p (N + 1))) ^ (p ^ (n + 1)) = 0 := by
          rw [monomR1_pow_w9]; unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff, tQ]
          intro q hq; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
          have hge1 : (1 : ℚ) ≤ ((p ^ (n + 1) : ℕ) : ℚ) * (1 / (p : ℚ) ^ (N + 1)) := by
            push_cast; rw [mul_one_div, one_le_div (pow_pos hp_pos _)]
            exact pow_le_pow_right₀ hp_gt1.le (by omega)
          linarith
        rw [h0, map_zero]
      -- Key 2: `(feps n) ^ (p ^ (n + 1)) = toRCrit p 0 (alpha0R1 p)`!
      have hfeps_pow : (feps n) ^ (p ^ (n + 1)) = toRCrit p 0 (alpha0R1 p) := by
        dsimp only [feps]; rw [← map_pow]; congr 1
        dsimp only [fepsR1, alpha0R1, phiNWitnessR1]; rw [mul_pow]
        congr 1
        · rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
          have heq : ((p ^ (n + 1) : ℕ) : ℚ) * (1 / (p : ℚ) ^ (n + 2)) = 1 / (p : ℚ) ^ 1 := by
            push_cast; rw [pow_succ (p : ℚ) (n + 1), pow_one]
            field_simp [hp_pos.ne', (pow_pos hp_pos (n + 1)).ne']
          rw [heq]; exact truncEq_refl _
        · have h1 := congrArg (· ^ (p ^ (n + 1))) (invOneAddMonom_mul p (n + 4))
          rw [mul_pow, one_pow] at h1
          have hadd_p : ∀ k : ℕ, ∀ a b : R1Quot p, (a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k) := by
            have _ : CharP (R1Quot p) p := R1Quot_charP p
            intro k a b; induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
          rw [hadd_p (n + 1), one_pow] at h1
          have hm_pow : (monomR1 p (1 / (p : ℚ) ^ (n + 4)) (by positivity) (isZInvP_inv_pow_w9 p (n + 4))) ^ (p ^ (n + 1)) =
              monomR1 p (1 / (p : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w9 p 3) := by
            rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
            have heq : ((p ^ (n + 1) : ℕ) : ℚ) * (1 / (p : ℚ) ^ (n + 4)) = 1 / (p : ℚ) ^ 3 := by
              push_cast
              have hsplit : (p : ℚ) ^ (n + 4) = (p : ℚ) ^ (n + 1) * (p : ℚ) ^ 3 := by
                rw [← pow_add]
              rw [hsplit]; field_simp [(pow_pos hp_pos (n + 1)).ne', (pow_pos hp_pos 3).ne']
            rw [heq]; exact truncEq_refl _
          rw [hm_pow] at h1
          calc (invOneAddMonom p (n + 4)) ^ (p ^ (n + 1))
              = (invOneAddMonom p (n + 4)) ^ (p ^ (n + 1)) *
                  ((1 + monomR1 p (1 / (p : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w9 p 3)) *
                    invOneAddMonom p 3) := by rw [mul_comm (1 + _), invOneAddMonom_mul p 3, mul_one]
            _ = ((invOneAddMonom p (n + 4)) ^ (p ^ (n + 1)) *
                  (1 + monomR1 p (1 / (p : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w9 p 3))) *
                  invOneAddMonom p 3 := by ring
            _ = invOneAddMonom p 3 := by rw [h1, one_mul]
      -- Raise `hr` to `p ^ (n + 1)` and shift `W := (fz n) ^ (p ^ (n + 1)) + 1`!
      have hpow := congrArg (· ^ (p ^ (n + 1))) hr
      rw [rcrit_pow_prime_iter_sub, rcrit_pow_prime_iter_sub, mul_pow, mul_pow, ht_kill, zero_mul,
        ← pow_mul, mul_comm p (p ^ (n + 1)), pow_mul, ← pow_mul (feps n), mul_comm (p - 1) (p ^ (n + 1)),
        pow_mul, hfeps_pow] at hpow
      apply RCrit_alpha0_not_split p
      refine ⟨(fz n) ^ (p ^ (n + 1)) + 1, ?_⟩
      rw [rcrit_add_pow_prime, one_pow, mul_add, mul_one]
      linear_combination hpow

/-- **HEADLINE THEOREM 5B (`RCritUltra p` Satisfies Full `R1SaturatedSpineAxioms p`, All Primes $p \ge 2$):**
The nonprincipal ultrapower `RCritUltra p` of the perfected non-APF critical tower ring satisfies
the ENTIRE Wave 8 `R1SaturatedSpineAxioms p` bundle (`PAD`, prime `P_std`, nontrivial square-zero
`I_inf`, exact Double Annihilator Duality `I = Ann(P)` & `P = Ann(I)`, `1 ∉ H`, `H + I_inf = univ`,
AND non-tameness of `RCritUltra p / P_std`)! -/
def RCritUltra_satisfies_spineAxioms (p : ℕ) [Fact p.Prime] :
    R1SaturatedSpineAxioms p (RCritUltra p) where
  P := PStdRCritUltra p
  I := IInfRCritUltra p
  β := betaRCritUltra p
  pad := RCritUltra_satisfies_PAD p
  P_prime := PStdRCritUltra_isPrime p
  I_sq_zero := fun _ hx _ hy => IInfRCritUltra_sq_zero p hx hy
  I_nontriv := IInfRCritUltra_nontrivial p
  I_eq_ann_P := IInfRCritUltra_eq_ann_PStd p
  P_eq_ann_I := PStdRCritUltra_eq_ann_IInf p
  one_not_H := RCritUltra_one_not_H p
  H_add_I_univ := RCritUltra_H_add_IInf_eq_univ p
  wild_residue_obstruction := RCritUltra_mod_PStd_wild_subcrit p

private theorem r1_tPow_asExt_step (p j : ℕ) [Fact p.Prime] :
    let tPow := fun m : ℕ => monomR1 p (1 / (p : ℚ) ^ (m + 1)) (by positivity) (isZInvP_inv_pow_w9 p (m + 1))
    (tPow (j + 1)) ^ p = asExtEmbed p (tPow j) * (1 - (tPow (j + 1)) ^ (p - 1)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  dsimp only
  let tPow := fun m : ℕ => monomR1 p (1 / (p : ℚ) ^ (m + 1)) (by positivity) (isZInvP_inv_pow_w9 p (m + 1))
  have hpow : (tPow (j + 1)) ^ p = tPow j := by
    dsimp only [tPow]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
    have heq : (p : ℚ) * (1 / (p : ℚ) ^ (j + 2)) = 1 / (p : ℚ) ^ (j + 1) := by
      rw [pow_succ (p : ℚ) (j + 1)]; field_simp [hp_pos.ne', (pow_pos hp_pos (j + 1)).ne']
    rw [heq]; exact truncEq_refl _
  have hpm1 : (tPow (j + 1)) ^ (p - 1) =
      monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (j + 2))
        (by
          have : (0 : ℚ) ≤ (p : ℚ) - 1 := by
            have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_le
            linarith
          positivity)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (j + 2)) := by
    dsimp only [tPow]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
    have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ (j + 2)) = ((p : ℚ) - 1) / (p : ℚ) ^ (j + 2) := by
      rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]; ring
    rw [heq]; exact truncEq_refl _
  have himg : asExtEmbed p (tPow j) = asExtGen p (j + 1) := by
    dsimp only [tPow]
    rw [asExtEmbed_monom p (by positivity) (isZInvP_inv_pow_w9 p (j + 1))]
    have h1 := asExtMonom_eq p 1 (j + 1)
    simpa only [Nat.cast_one, pow_one] using h1
  have hunit_mul : (1 - monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (j + 2))
        (by
          have : (0 : ℚ) ≤ (p : ℚ) - 1 := by
            have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_le
            linarith
          positivity)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (j + 2))) *
      asExtUnitInv p (j + 1) = 1 := by
    unfold asExtUnitInv; dsimp only; rw [mul_comm, geom_sum_mul_neg]
    have hzero : monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (j + 2))
        (by
          have : (0 : ℚ) ≤ (p : ℚ) - 1 := by
            have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_le
            linarith
          positivity)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (j + 2)) ^ (p ^ (j + 2)) = 0 := by
      rw [monomR1_pow_w9]; unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff, tQ]
      intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
      have hmul : ((p ^ (j + 2) : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ (j + 2)) = (p : ℚ) - 1 := by
        push_cast; field_simp [(pow_pos hp_pos (j + 2)).ne']
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      linarith
    rw [hzero, sub_zero]
  rw [hpow, himg, hpm1]; unfold asExtGen
  rw [mul_assoc, mul_comm (asExtUnitInv p (j + 1)), hunit_mul, mul_one]

/-- **HEADLINE THEOREM 5C (Bi-Infinite Critical Chain in `RCritUltra p / PStdRCritUltra p`):**
The coarsened residue domain `RCritUltra p / PStdRCritUltra p` contains a nonzero $\mathbb{Z}$-indexed
bi-infinite critical Artin–Schreier chain $(\bar{x}_m)_{m \in \mathbb{Z}}$. -/
theorem RCritUltra_quot_PStd_has_biInf_critChain (p : ℕ) [Fact p.Prime] :
    ∃ x : ℤ → RCritUltra p ⧸ PStdRCritUltra p,
      (∀ m : ℤ, x m ≠ 0) ∧
      (∀ m : ℤ, (x (m + 1)) ^ p = x m * (1 - (x (m + 1)) ^ (p - 1))) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let tPow (j : ℕ) : R1Quot p := monomR1 p (1 / (p : ℚ) ^ (j + 1)) (by positivity) (isZInvP_inv_pow_w9 p (j + 1))
  let seq (m : ℤ) (n : ℕ) : RCrit p :=
    if 0 ≤ (n : ℤ) + m then toRCrit p (((n : ℤ) + m).toNat + 1) (tPow ((n : ℤ) + m).toNat) else 0
  refine ⟨fun m => Ideal.Quotient.mk (PStdRCritUltra p) (seq m : RCritUltra p), ?_, ?_⟩
  · intro m h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    obtain ⟨N, hdvd⟩ := h0
    have hev := (diagRCritUltra_dvd_iff p _ (seq m)).mp hdvd
    obtain ⟨n, hn_dvd, hn_big⟩ := (hev.and (eventually_ge_omegaUltra (N + m.natAbs + 2))).exists
    have hnn : 0 ≤ (n : ℤ) + m := by omega
    have hj_ge : N + 1 ≤ ((n : ℤ) + m).toNat := by omega
    dsimp only [seq] at hn_dvd; rw [ite_eq_left hnn] at hn_dvd
    have hval := (toRCrit_t_inv_pow_dvd_iff p N (((n : ℤ) + m).toNat + 1) (tPow ((n : ℤ) + m).toNat)).mp hn_dvd
    have hlt : (1 : ℚ) / (p : ℚ) ^ (((n : ℤ) + m).toNat + 1) < 1 / (p : ℚ) ^ (N + 1) := by
      rw [div_lt_div_iff₀ (pow_pos hp_pos _) (pow_pos hp_pos _), one_mul, one_mul]
      exact pow_lt_pow_right₀ hp_gt1 (by omega)
    have hlt1 : (1 : ℚ) / (p : ℚ) ^ (((n : ℤ) + m).toNat + 1) < 1 := by
      rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero _)
    have hc := hval _ hlt1 hlt
    dsimp only [tPow] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  · intro m
    rw [← map_pow, ← map_pow, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_mul]
    congr 1
    refine Filter.Germ.coe_eq.mpr ((eventually_ge_omegaUltra (m.natAbs + 1)).mono fun n hn => ?_)
    have h1 : 0 ≤ (n : ℤ) + m := by omega
    have h2 : 0 ≤ (n : ℤ) + (m + 1) := by omega
    have hj : ((n : ℤ) + (m + 1)).toNat = ((n : ℤ) + m).toNat + 1 := by omega
    dsimp only [Function.comp_apply, seq]
    rw [ite_eq_left h1, ite_eq_left h2, hj]
    set j := ((n : ℤ) + m).toNat
    rw [← toRCrit_asExtEmbed p (j + 1) (tPow j), ← map_pow, ← map_pow, ← map_one (toRCrit p (j + 2)),
      ← map_sub, ← map_mul]
    congr 1
    exact r1_tPow_asExt_step p j

/-- **HEADLINE THEOREM 5D (Bi-Infinite Critical Chain ALSO in `R1Ultra p / PStdUltra p`!):**
Even the coarsened ultrapower spine `R1Ultra p / PStdUltra p` of the standard ring `R1Quot p`
contains a nonzero $\mathbb{Z}$-indexed bi-infinite critical chain $(\bar{y}_m)_{m \in \mathbb{Z}}$ —
proving that the positive existential $\omega$-type $p_\infty$ separating `RCrit p ≇ R1Quot p`
completely washes out in the $\aleph_1$-saturated coarsened spine `(R^* / P_std, I_inf)`! -/
theorem R1Ultra_quot_PStd_has_biInf_critChain (p : ℕ) [Fact p.Prime] :
    ∃ y : ℤ → R1Ultra p ⧸ PStdUltra p,
      (∀ m : ℤ, y m ≠ 0) ∧
      (∀ m : ℤ, (y (m + 1)) ^ p = y m * (1 - (y (m + 1)) ^ (p - 1))) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let tPow (j : ℕ) : R1Quot p := monomR1 p (1 / (p : ℚ) ^ (j + 1)) (by positivity) (isZInvP_inv_pow_w9 p (j + 1))
  let seq (m : ℤ) (n : ℕ) : R1Quot p :=
    if 0 ≤ (n : ℤ) + m ∧ ((n : ℤ) + m).toNat ≤ 2 * n then
      asExtIter p (2 * n - ((n : ℤ) + m).toNat) (tPow ((n : ℤ) + m).toNat)
    else 0
  refine ⟨fun m => Ideal.Quotient.mk (PStdUltra p) (seq m : R1Ultra p), ?_, ?_⟩
  · intro m h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    obtain ⟨N, ⟨wU, hwU⟩⟩ := h0
    induction wU using Filter.Germ.inductionOn with
    | h fw =>
      have hev : ∀ᶠ n in (omegaUltra : Filter ℕ),
          seq m n = monomR1 p (1 / (p : ℚ) ^ (N + 1)) (by positivity) (isZInvP_inv_pow_w9 p (N + 1)) * fw n :=
        Filter.Germ.coe_eq.mp hwU
      obtain ⟨n, hdiv, hn_big⟩ := (hev.and (eventually_ge_omegaUltra (N + m.natAbs + 2))).exists
      have hcond : 0 ≤ (n : ℤ) + m ∧ ((n : ℤ) + m).toNat ≤ 2 * n := ⟨by omega, by omega⟩
      dsimp only [seq] at hdiv; rw [ite_eq_left hcond] at hdiv
      set j := ((n : ℤ) + m).toNat
      have hj_ge : N + 1 ≤ j := by omega
      have hlt1 : (1 : ℚ) / (p : ℚ) ^ (j + 1) < 1 := by
        rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero j)
      have hlead : HasLeadingVal p (1 / (p : ℚ) ^ (j + 1)) hlt1 (asExtIter p (2 * n - j) (tPow j)) :=
        (asExtIter_preserves_leadingVal p (2 * n - j) (tPow j)).mpr
          ⟨by dsimp only [tPow]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
           fun r hr => by dsimp only [tPow]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
      have hlt : (1 : ℚ) / (p : ℚ) ^ (j + 1) < 1 / (p : ℚ) ^ (N + 1) := by
        rw [div_lt_div_iff₀ (pow_pos hp_pos _) (pow_pos hp_pos _), one_mul, one_mul]
        exact pow_lt_pow_right₀ hp_gt1 (by omega)
      have hval_fw : R1ValGe p (1 / (p : ℚ) ^ (N + 1)) (asExtIter p (2 * n - j) (tPow j)) := by
        rw [hdiv]
        have h1 : R1ValGe p (1 / (p : ℚ) ^ (N + 1))
            (monomR1 p (1 / (p : ℚ) ^ (N + 1)) (by positivity) (isZInvP_inv_pow_w9 p (N + 1))) := by
          intro q _ hqlt; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hqlt.ne]
        have h2 := r1ValGe_mul p h1 (r1ValGe_zero_all p (fw n))
        rwa [add_zero] at h2
      exact hlead.1 (hval_fw _ hlt1 hlt)
  · intro m
    rw [← map_pow, ← map_pow, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_mul]
    congr 1
    refine Filter.Germ.coe_eq.mpr ((eventually_ge_omegaUltra (m.natAbs + 2)).mono fun n hn => ?_)
    have h1 : 0 ≤ (n : ℤ) + m ∧ ((n : ℤ) + m).toNat ≤ 2 * n := ⟨by omega, by omega⟩
    have h2 : 0 ≤ (n : ℤ) + (m + 1) ∧ ((n : ℤ) + (m + 1)).toNat ≤ 2 * n := ⟨by omega, by omega⟩
    have hj : ((n : ℤ) + (m + 1)).toNat = ((n : ℤ) + m).toNat + 1 := by omega
    dsimp only [Function.comp_apply, seq]
    rw [ite_eq_left h1, ite_eq_left h2, hj]
    set j := ((n : ℤ) + m).toNat
    have hj1_le : j + 1 ≤ 2 * n := by omega
    have hstep := congrArg (asExtIter p (2 * n - (j + 1))) (r1_tPow_asExt_step p j)
    simp only [map_pow, map_mul, map_sub, map_one] at hstep
    have hiter : asExtIter p (2 * n - (j + 1)) (asExtEmbed p (tPow j)) =
        asExtIter p (2 * n - j) (tPow j) := by
      rw [asExtIter_comm_embed, ← asExtIter_succ]
      have hsub_eq : 2 * n - (j + 1) + 1 = 2 * n - j := by
        rw [Nat.sub_add_eq]
        exact Nat.sub_add_cancel (Nat.le_sub_of_add_le (by rw [add_comm]; exact hj1_le))
      exact congrArg (fun k => asExtIter p k (tPow j)) hsub_eq
    rwa [hiter] at hstep

end RCritUltraSpine

/-! ## Section 6: Shift-Orbit `acl(∅)` Rigidity, `IsInvPElem` Dynamics, $\Sigma_1$-Type Splitting, & $\Sigma_2$-Transfer Bridge -/

section RigidityAndSigma2Bridge

/-! ### Part 6A: Exact `minLayer` Growth & `acl(∅) = 𝔽_p` Rigidity in `RCrit p` (All Primes $p \ge 2$) -/

private theorem r1Quot_ext_coeff_w9 (p : ℕ) [Fact p.Prime] {x y : R1Quot p}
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

private theorem r1Coeff_add_w9 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1) (x y : R1Quot p) :
    r1Coeff p q hq (x + y) = r1Coeff p q hq x + r1Coeff p q hq y := by
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
  obtain ⟨fy, hfy⟩ := Quotient.exists_rep y
  have hfx_in : InR1 p fx.1 := fx.2
  have hfy_in : InR1 p fy.1 := fy.2
  have hx_mk : x = mkR1 p fx.1 hfx_in := hfx.symm
  have hy_mk : y = mkR1 p fy.1 hfy_in := hfy.symm
  rw [hx_mk, hy_mk, ← mkR1_add, r1Coeff_mkR1, r1Coeff_mkR1, r1Coeff_mkR1, HahnSeries.coeff_add]

private theorem r1Coeff_sum_w9 {ι : Type} (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1)
    (s : Finset ι) (g : ι → R1Quot p) :
    r1Coeff p q hq (∑ i ∈ s, g i) = ∑ i ∈ s, r1Coeff p q hq (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change r1Coeff p q hq (mkR1 p 0 (inR1_zero p)) = 0
    rw [r1Coeff_mkR1]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, r1Coeff_add_w9, ih]

private theorem inR1Layer_zero_iff_scalar (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    InR1Layer p 0 x ↔ ∃ c : ZMod p, x = mkScalar p c := by
  constructor
  · intro hx
    refine ⟨r1Coeff p 0 one_pos x, ?_⟩
    apply r1Quot_ext_coeff_w9 p
    intro q hq1
    unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · rw [ite_eq_right hq0]
      by_contra hne
      obtain ⟨r, hr⟩ := hx q hq1 hne
      rw [pow_zero, div_one] at hr
      cases r with
      | zero => exact hq0 (by simpa using hr)
      | succ r' =>
        have hge : (1 : ℚ) ≤ ((r' + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos r'
        linarith
  · rintro ⟨c, rfl⟩ q hq1 hne
    unfold mkScalar at hne; rw [r1Coeff_mkR1, HahnSeries.coeff_single] at hne
    split_ifs at hne with hq0
    · exact ⟨0, by rw [hq0]; simp⟩
    · exact (hne rfl).elim

private theorem inR1Layer_sum_w9 {ι : Type} (p M : ℕ) [Fact p.Prime] (s : Finset ι)
    (g : ι → R1Quot p) (hg : ∀ i ∈ s, InR1Layer p M (g i)) :
    InR1Layer p M (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inR1Layer_zero p M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inR1Layer_add p M (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem asExtGen_inR1Layer (p M : ℕ) [Fact p.Prime] :
    InR1Layer p (M + 1) (asExtGen p M) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold asExtGen
  apply inR1Layer_mul p (M + 1)
  · intro q hq1 hne
    unfold monomR1 at hne; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
    split_ifs at hne with heq
    · refine ⟨p, ?_⟩
      rw [heq, pow_succ (p : ℚ) M]; field_simp [hp_pos.ne', (pow_pos hp_pos M).ne']
    · exact (hne rfl).elim
  · unfold asExtUnitInv
    apply inR1Layer_sum_w9
    intro k _
    apply inR1Layer_pow p (M + 1)
    intro q hq1 hne
    unfold monomR1 at hne; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
    split_ifs at hne with heq
    · refine ⟨p - 1, ?_⟩
      rw [heq, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    · exact (hne rfl).elim

private theorem asExtUnitInv_expand_order2 (p M : ℕ) [Fact p.Prime] :
    let x := monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (M + 1))
      (by
        have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_le
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        exact div_nonneg (by linarith) (pow_pos hp_pos _).le)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (M + 1))
    ∀ r : ℕ, ∃ rem : R1Quot p,
      asExtUnitInv p M ^ r = 1 + mkScalar p (r : ZMod p) * x + rem ∧
      R1ValGe p (2 * (((p : ℚ) - 1) / (p : ℚ) ^ (M + 1))) rem := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_le
  have hp2 : 2 ≤ p := hp_prime.two_le
  dsimp only
  let δ : ℚ := ((p : ℚ) - 1) / (p : ℚ) ^ (M + 1)
  have hδ_nn : 0 ≤ δ := div_nonneg (by linarith) (pow_pos hp_pos _).le
  let x : R1Quot p := monomR1 p δ hδ_nn
    (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (M + 1))
  have hx_ge : R1ValGe p δ x := fun q _ hqlt => by
    dsimp only [x]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hqlt.ne]
  have hx_pow_ge : ∀ k : ℕ, R1ValGe p ((k : ℚ) * δ) (x ^ k) := by
    intro k; induction k with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact r1ValGe_zero_all p 1
    | succ k ih =>
      rw [pow_succ]; have h := r1ValGe_mul p ih hx_ge
      have heq : (k : ℚ) * δ + δ = ((k + 1 : ℕ) : ℚ) * δ := by push_cast; ring
      rwa [heq] at h
  -- Base split `asExtUnitInv p M = 1 + x + rem1` with `R1ValGe (2 * δ) rem1`:
  have hbase : ∃ rem1 : R1Quot p, asExtUnitInv p M = 1 + x + rem1 ∧ R1ValGe p (2 * δ) rem1 := by
    have h2_le : 2 ≤ p ^ (M + 1) := le_trans hp2 (Nat.le_self_pow (Nat.succ_ne_zero M) p)
    let rem1 : R1Quot p := ∑ k ∈ (Finset.range (p ^ (M + 1))).filter (2 ≤ ·), x ^ k
    refine ⟨rem1, ?_, ?_⟩
    · unfold asExtUnitInv
      change ∑ k ∈ Finset.range (p ^ (M + 1)), x ^ k = 1 + x + rem1
      have h0_mem : 0 ∈ Finset.range (p ^ (M + 1)) := Finset.mem_range.mpr (by omega)
      have h1_mem : 1 ∈ (Finset.range (p ^ (M + 1))).erase 0 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem, pow_zero, pow_one,
        ← add_assoc]
      congr 1; dsimp only [rem1]
      apply Finset.sum_congr
      · ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
      · intro _ _; rfl
    · intro q hq1 hqlt
      dsimp only [rem1]; rw [r1Coeff_sum_w9]
      apply Finset.sum_eq_zero; intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have h2k : 2 * δ ≤ (k : ℚ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) hδ_nn
      exact r1ValGe_mono p h2k (hx_pow_ge k) q hq1 hqlt
  obtain ⟨rem1, hrem1_eq, hrem1_ge⟩ := hbase
  intro r
  induction r with
  | zero =>
    refine ⟨0, by simp [mkScalar_zero], r1ValGe_zero p _⟩
  | succ r ih =>
    obtain ⟨rem, hrem_eq, hrem_ge⟩ := ih
    let rem' : R1Quot p :=
      rem1 + mkScalar p (r : ZMod p) * (x * x) + mkScalar p (r : ZMod p) * (x * rem1) +
        rem + rem * x + rem * rem1
    refine ⟨rem', ?_, ?_⟩
    · have hsc : mkScalar p ((r + 1 : ℕ) : ZMod p) = mkScalar p (r : ZMod p) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, mkScalar_add, mkScalar_one]
      rw [pow_succ, hrem_eq, hrem1_eq, hsc]
      change (1 + mkScalar p (r : ZMod p) * x + rem) * (1 + x + rem1) =
        1 + (mkScalar p (r : ZMod p) + 1) * x + rem'
      dsimp only [rem']; ring
    · have hxx : R1ValGe p (2 * δ) (x * x) := by
        have h := r1ValGe_mul p hx_ge hx_ge
        rwa [show δ + δ = 2 * δ by ring] at h
      have h1 : R1ValGe p (2 * δ) (mkScalar p (r : ZMod p) * (x * x)) := by
        have h := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (r : ZMod p))) hxx; rwa [zero_add] at h
      have h2 : R1ValGe p (2 * δ) (mkScalar p (r : ZMod p) * (x * rem1)) := by
        have h := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (r : ZMod p))) (r1ValGe_mul p hx_ge hrem1_ge)
        exact r1ValGe_mono p (by linarith) h
      have h3 : R1ValGe p (2 * δ) (rem * x) :=
        r1ValGe_mono p (by linarith) (r1ValGe_mul p hrem_ge hx_ge)
      have h4 : R1ValGe p (2 * δ) (rem * rem1) :=
        r1ValGe_mono p (by linarith) (r1ValGe_mul p hrem_ge hrem1_ge)
      exact r1ValGe_add p (r1ValGe_add p (r1ValGe_add p (r1ValGe_add p (r1ValGe_add p hrem1_ge h1) h2) hrem_ge) h3) h4

private theorem asExtGen_pow_coeff_step (p M r : ℕ) [Fact p.Prime] (hr_lt : r < p ^ M) :
    have hlt1 : ((p * r + (p - 1) : ℕ) : ℚ) / (p : ℚ) ^ (M + 1) < 1 := by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      rw [div_lt_one (pow_pos hp_pos (M + 1))]
      have hnat : p * r + (p - 1) < p ^ (M + 1) := by
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
        have hmul : p * (r + 1) ≤ p * p ^ M := Nat.mul_le_mul_left p hr_lt
        rw [Nat.mul_add, mul_one] at hmul
        rw [pow_succ, mul_comm (p ^ M) p]; omega
      exact_mod_cast hnat
    r1Coeff p (((p * r + (p - 1) : ℕ) : ℚ) / (p : ℚ) ^ (M + 1)) hlt1 ((asExtGen p M) ^ r) =
      (r : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_le
  intro hlt1
  let δ : ℚ := ((p : ℚ) - 1) / (p : ℚ) ^ (M + 1)
  have hδ_pos : 0 < δ := div_pos (by
    have h2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    linarith)
    (pow_pos hp_pos (M + 1))
  let tM : R1Quot p := monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w9 p M)
  let x : R1Quot p := monomR1 p δ hδ_pos.le
    (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (M + 1))
  obtain ⟨rem, hrem_eq, hrem_ge⟩ := asExtUnitInv_expand_order2 p M r
  have hgen_pow : (asExtGen p M) ^ r = tM ^ r + mkScalar p (r : ZMod p) * (tM ^ r * x) + tM ^ r * rem := by
    unfold asExtGen; rw [mul_pow, hrem_eq]; ring
  set qStar : ℚ := ((p * r + (p - 1) : ℕ) : ℚ) / (p : ℚ) ^ (M + 1)
  have hqStar_eq : qStar = (r : ℚ) / (p : ℚ) ^ M + δ := by
    dsimp only [qStar, δ]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp_prime.one_le, Nat.cast_one, pow_succ (p : ℚ) M]
    field_simp [hp_pos.ne', (pow_pos hp_pos M).ne']
  have htMr_eq : tM ^ r = monomR1 p ((r : ℚ) / (p : ℚ) ^ M) (by positivity) ⟨r, M, by simp⟩ := by
    dsimp only [tM]; rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
    have : (r : ℚ) * (1 / (p : ℚ) ^ M) = (r : ℚ) / (p : ℚ) ^ M := by ring
    rw [this]; exact truncEq_refl _
  have htMr_ge : R1ValGe p ((r : ℚ) / (p : ℚ) ^ M) (tM ^ r) := fun q _ hqlt => by
    rw [htMr_eq]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hqlt.ne]
  have h1 : r1Coeff p qStar hlt1 (tM ^ r) = 0 := by
    rw [htMr_eq]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right]
    linarith
  have h2 : r1Coeff p qStar hlt1 (mkScalar p (r : ZMod p) * (tM ^ r * x)) = (r : ZMod p) := by
    rw [r1Coeff_mkScalar_mul_w9, htMr_eq]; dsimp only [x]; unfold monomR1
    rw [← mkR1_mul, r1Coeff_mkR1, tQ, tQ, HahnSeries.single_mul_single, one_mul,
      HahnSeries.coeff_single, ite_eq_left hqStar_eq, mul_one]
  have h3 : r1Coeff p qStar hlt1 (tM ^ r * rem) = 0 :=
    r1ValGe_mul p htMr_ge hrem_ge qStar hlt1 (by linarith)
  rw [hgen_pow, r1Coeff_add, r1Coeff_add, h1, h2, h3, zero_add, add_zero]

/-- **HEADLINE THEOREM 6A (Exact Strict Layer-Index Growth Under `asExtEmbed p`, All Primes $p \ge 2$):**
For EVERY prime $p \ge 2$, EVERY $M \ge 1$, and EVERY $a \in \mathrm{R1Quot}\,p$ with minimal layer $M$
(`InR1Layer p M a ∧ ¬ InR1Layer p (M - 1) a`), its image `asExtEmbed p a` has minimal layer
EXACTLY $M + 1$ (`InR1Layer p (M + 1) (asExtEmbed p a) ∧ ¬ InR1Layer p M (asExtEmbed p a)`)! -/
theorem asExtEmbed_minLayer_strict_growth (p M : ℕ) [Fact p.Prime] (hM : 1 ≤ M)
    {a : R1Quot p} (ha_in : InR1Layer p M a) (ha_not : ¬ InR1Layer p (M - 1) a) :
    InR1Layer p (M + 1) (asExtEmbed p a) ∧ ¬ InR1Layer p M (asExtEmbed p a) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos_nat
  have hpowM : p * p ^ (M - 1) = p ^ M := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hM]
  have hexpand : asExtEmbed p a =
      ∑ r : Fin (p ^ M),
        mkScalar p (r1Coeff p ((r : ℚ) / (p : ℚ) ^ M) (by
          rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt) a) *
          (asExtGen p M) ^ (r : ℕ) := by
    conv_lhs => rw [eq_sum_of_inR1Layer p M ha_in]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, asExtEmbed_mkScalar, map_pow, asExtEmbed_monom]
    have h1 := asExtMonom_eq p 1 M
    simp only [Nat.cast_one, pow_one] at h1
    rw [h1]
  constructor
  · -- Part 1: `InR1Layer p (M + 1) (asExtEmbed p a)`!
    rw [hexpand]
    apply inR1Layer_sum_w9
    intro r _
    apply inR1Layer_mul p (M + 1)
    · exact inR1Layer_mono p (Nat.zero_le _) ((inR1Layer_zero_iff_scalar p _).mpr ⟨_, rfl⟩)
    · exact inR1Layer_pow p (M + 1) (asExtGen_inR1Layer p M) r.1
  · -- Part 2: `¬ InR1Layer p M (asExtEmbed p a)` via minimal non-`p`-divisible index `r₀`!
    intro hlayerM
    -- Find nonempty set of `r : Fin (p^M)` with `¬ p ∣ r.1` and nonzero coeff in `a`:
    let S : Finset ℕ := (Finset.range (p ^ M)).filter (fun r =>
      ¬ (p ∣ r) ∧ ∃ hr : r < p ^ M,
        r1Coeff p ((r : ℚ) / (p : ℚ) ^ M) (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast hr) a ≠ 0)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply ha_not
      intro q hq1 hne
      obtain ⟨r, rfl⟩ := ha_in q hq1 hne
      have hr_lt : r < p ^ M := by
        have : (r : ℚ) < (p : ℚ) ^ M := (div_lt_one (pow_pos hp_pos M)).mp hq1
        exact_mod_cast this
      have hdiv : p ∣ r := by
        by_contra hnd
        have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hnd, hr_lt, hne⟩
        rw [hempty] at hmem; exact Finset.notMem_empty r hmem
      rcases hdiv with ⟨s, rfl⟩
      refine ⟨s, ?_⟩
      push_cast
      have hpow : (p : ℚ) ^ M = (p : ℚ) * (p : ℚ) ^ (M - 1) := by exact_mod_cast hpowM.symm
      rw [hpow]; field_simp [hp_pos.ne', (pow_pos hp_pos (M - 1)).ne']
    let r₀ := S.min' hSne
    have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hSne
    have hr₀_lt : r₀ < p ^ M := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
    have hr₀_ndvd : ¬ (p ∣ r₀) := (Finset.mem_filter.mp hr₀_mem).2.1
    have hr₀_ne : r1Coeff p ((r₀ : ℚ) / (p : ℚ) ^ M)
        (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast hr₀_lt) a ≠ 0 :=
      (Finset.mem_filter.mp hr₀_mem).2.2.choose_spec
    let qStar : ℚ := ((p * r₀ + (p - 1) : ℕ) : ℚ) / (p : ℚ) ^ (M + 1)
    have hqStar_lt1 : qStar < 1 := by
      dsimp only [qStar]; rw [div_lt_one (pow_pos hp_pos (M + 1))]
      have hnat : p * r₀ + (p - 1) < p ^ (M + 1) := by
        have hmul : p * (r₀ + 1) ≤ p * p ^ M := Nat.mul_le_mul_left p hr₀_lt
        rw [Nat.mul_add, mul_one] at hmul
        rw [pow_succ, mul_comm (p ^ M) p]; have := hp_prime.one_le; omega
      exact_mod_cast hnat
    have hqStar_notM : ¬ ∃ s : ℕ, qStar = (s : ℚ) / (p : ℚ) ^ M := by
      rintro ⟨s, hs⟩
      have hcross : ((p * r₀ + (p - 1) : ℕ) : ℚ) = (s : ℚ) * (p : ℚ) := by
        dsimp only [qStar] at hs
        rw [pow_succ (p : ℚ) M] at hs
        have hm := congrArg (· * ((p : ℚ) ^ M * (p : ℚ))) hs
        rw [div_mul_cancel₀ _ (mul_ne_zero (pow_pos hp_pos M).ne' hp_pos.ne'),
          ← mul_assoc, div_mul_cancel₀ _ (pow_pos hp_pos M).ne'] at hm
        exact hm
      have hnat : p * r₀ + (p - 1) = s * p := by exact_mod_cast hcross
      have hdvd : p ∣ p - 1 := by
        have h1 : p ∣ p * r₀ + (p - 1) := ⟨s, by linarith⟩
        exact (Nat.dvd_add_right (dvd_mul_right p r₀)).mp h1
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_prime.one_lt) hdvd
      omega
    -- Show `r1Coeff p qStar hqStar_lt1 (asExtEmbed p a) ≠ 0`, contradicting `hlayerM`!
    have hcoeff_ne : r1Coeff p qStar hqStar_lt1 (asExtEmbed p a) ≠ 0 := by
      rw [hexpand, r1Coeff_sum_w9]
      rw [Finset.sum_eq_single (⟨r₀, hr₀_lt⟩ : Fin (p ^ M))]
      · rw [r1Coeff_mkScalar_mul_w9, asExtGen_pow_coeff_step p M r₀ hr₀_lt]
        have hr0_cast_ne : (r₀ : ZMod p) ≠ 0 := fun h0 => hr₀_ndvd ((ZMod.natCast_eq_zero_iff r₀ p).mp h0)
        exact mul_ne_zero hr₀_ne hr0_cast_ne
      · intro r _ hr_ne
        rw [r1Coeff_mkScalar_mul_w9]
        by_cases hdiv : p ∣ r.1
        · rcases hdiv with ⟨s, hs⟩
          have hpow_eq : (asExtGen p M) ^ r.1 = (asExtGen p (M - 1)) ^ s := by
            rw [hs, pow_mul, ← asExtGen_pow_p p (M - 1), Nat.sub_add_cancel hM]
          have hlay : InR1Layer p M ((asExtGen p M) ^ r.1) := by
            rw [hpow_eq]; apply inR1Layer_pow p M
            have := asExtGen_inR1Layer p (M - 1)
            rwa [Nat.sub_add_cancel hM] at this
          have h0 : r1Coeff p qStar hqStar_lt1 ((asExtGen p M) ^ r.1) = 0 := by
            by_contra hne; exact hqStar_notM (hlay qStar hqStar_lt1 hne)
          rw [h0, mul_zero]
        · rcases lt_or_gt_of_ne (fun h => hr_ne (Fin.ext h)) with hlt | hgt
          · have hlt' : r.1 < r₀ := hlt
            have h0 : r1Coeff p ((r : ℚ) / (p : ℚ) ^ M)
                (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt) a = 0 := by
              by_contra hne
              have hmem : r.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.2, hdiv, r.2, hne⟩
              have hle := Finset.min'_le S r.1 hmem
              omega
            rw [h0, zero_mul]
          · -- `r.1 ≥ r₀ + 1`, so `R1ValGe (r.1 / p^M) ((asExtGen p M)^r.1)` kills `qStar < (r₀ + 1)/p^M ≤ r.1/p^M`!
            have hgen_ge : R1ValGe p (1 / (p : ℚ) ^ M) (asExtGen p M) := by
              unfold asExtGen
              have h1 : R1ValGe p (1 / (p : ℚ) ^ M)
                  (monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w9 p M)) := fun q _ hqlt => by
                unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hqlt.ne]
              have h2 := r1ValGe_mul p h1 (r1ValGe_zero_all p (asExtUnitInv p M))
              rwa [add_zero] at h2
            have hpow_ge : ∀ k : ℕ, R1ValGe p ((k : ℚ) / (p : ℚ) ^ M) ((asExtGen p M) ^ k) := by
              intro k; induction k with
              | zero => rw [pow_zero, Nat.cast_zero, zero_div]; exact r1ValGe_zero_all p 1
              | succ k ih =>
                rw [pow_succ]; have hm := r1ValGe_mul p ih hgen_ge
                have heq : (k : ℚ) / (p : ℚ) ^ M + 1 / (p : ℚ) ^ M = ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ M := by
                  push_cast; ring
                rwa [heq] at hm
            have hq_lt : qStar < (r.1 : ℚ) / (p : ℚ) ^ M := by
              dsimp only [qStar]
              rw [pow_succ (p : ℚ) M, div_lt_div_iff₀ (mul_pos (pow_pos hp_pos M) hp_pos) (pow_pos hp_pos M)]
              have hnat : p * r₀ + (p - 1) < r.1 * p := by
                have hgt' : r₀ + 1 ≤ r.1 := hgt
                have hp1 : 1 ≤ p := hp_prime.one_le
                have h1 : p * r₀ + (p - 1) < p * r₀ + p := by omega
                have h2 : p * r₀ + p = p * (r₀ + 1) := by ring
                have h3 : p * (r₀ + 1) ≤ r.1 * p := by rw [mul_comm r.1 p]; exact Nat.mul_le_mul_left p hgt'
                omega
              have hq : ((p * r₀ + (p - 1) : ℕ) : ℚ) < (r.1 : ℚ) * (p : ℚ) := by exact_mod_cast hnat
              nlinarith [pow_pos hp_pos M]
            rw [hpow_ge r.1 qStar hqStar_lt1 hq_lt, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ (⟨r₀, hr₀_lt⟩ : Fin (p ^ M))) hnot
    exact hqStar_notM (hlayerM qStar hqStar_lt1 hcoeff_ne)

/-- Every non-scalar element of `R1Quot p` has strictly non-periodic `asExtIter p` orbit:
`asExtIter p k a ≠ a` for ALL `k ≥ 1`! -/
theorem asExtIter_ne_self_of_nonscalar (p : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : ∀ c : ZMod p, a ≠ mkScalar p c) (k : ℕ) (hk : 1 ≤ k) :
    asExtIter p k a ≠ a := by
  classical
  have hex := exists_inR1Layer p a
  let M := Nat.find hex
  have hM_in : InR1Layer p M a := Nat.find_spec hex
  have hM_pos : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, inR1Layer_zero_iff_scalar] at hM_in
    obtain ⟨c, rfl⟩ := hM_in
    exact ha c rfl
  have hM_not : ¬ InR1Layer p (M - 1) a := Nat.find_min hex (by omega)
  have hgrowth : ∀ n : ℕ,
      InR1Layer p (M + n) (asExtIter p n a) ∧ ¬ InR1Layer p (M + n - 1) (asExtIter p n a) := by
    intro n; induction n with
    | zero => simpa using ⟨hM_in, hM_not⟩
    | succ n ih =>
      rw [asExtIter_succ]
      have h := asExtEmbed_minLayer_strict_growth p (M + n) (by omega) ih.1 ih.2
      simpa [Nat.add_assoc] using h
  intro heq
  have hnot_k := (hgrowth k).2
  rw [heq] at hnot_k
  exact hnot_k (inR1Layer_mono p (by omega) hM_in)

private theorem rcritShiftPow_add (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : RCrit p) :
    rcritShiftPow p (a + b) x = rcritShiftPow p a (rcritShiftPow p b x) := by
  obtain ⟨n, u, rfl⟩ := exists_toRCrit p x
  rw [rcritShiftPow_toRCrit, rcritShiftPow_toRCrit, rcritShiftPow_toRCrit]
  rw [show n + (a + b) = n + b + a by omega]

/-- **HEADLINE THEOREM 6B (Infinite Shift Orbits in `RCrit p`, All Primes $p \ge 2$):**
Every non-scalar element $x \in \mathrm{RCrit}\,p \setminus \mathbb{F}_p$ has an infinite orbit
under the shift automorphism `rcritShift p`: `(rcritShiftPow p k) x ≠ x` for ALL `k ≥ 1`! -/
theorem rcritShiftPow_ne_self_of_nonscalar (p : ℕ) [Fact p.Prime] {x : RCrit p}
    (hx : ∀ c : ZMod p, x ≠ toRCrit p 0 (mkScalar p c)) (k : ℕ) (hk : 1 ≤ k) :
    rcritShiftPow p k x ≠ x := by
  obtain ⟨n, a, rfl⟩ := exists_toRCrit p x
  have ha_ns : ∀ c : ZMod p, a ≠ mkScalar p c := by
    intro c hc
    apply hx c
    rw [hc]
    change mkRCrit p n (mkScalar p c) = mkRCrit p 0 (mkScalar p c)
    rw [mkRCrit_eq_iff]
    refine ⟨n, le_rfl, Nat.zero_le n, ?_⟩
    have hsc : ∀ j : ℕ, asExtIter p j (mkScalar p c) = mkScalar p c := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [asExtIter_succ, ih, asExtEmbed_mkScalar]
    simp [hsc]
  intro heq
  rw [rcritShiftPow_toRCrit] at heq
  have hlift : toRCrit p n a = toRCrit p (n + k) (asExtIter p k a) := by
    change mkRCrit p n a = mkRCrit p (n + k) (asExtIter p k a)
    rw [mkRCrit_eq_iff]; exact ⟨n + k, Nat.le_add_right n k, le_rfl, by simp [asExtIter_zero]⟩
  rw [hlift] at heq
  exact asExtIter_ne_self_of_nonscalar p ha_ns k hk (toRCrit_injective p (n + k) heq).symm

/-- **HEADLINE THEOREM 6C ($\mathrm{acl}_{\mathrm{RCrit}\,p}(\emptyset) = \mathbb{F}_p$ Rigidity, All Primes $p \ge 2$):**
NO non-scalar element of `RCrit p` lies in ANY finite `rcritShift p`-invariant set — in particular,
NO non-scalar element of `RCrit p` is parameter-free algebraically definable (`acl(∅) = 𝔽_p`)! -/
theorem RCrit_no_nonscalar_shift_invariant_finset (p : ℕ) [Fact p.Prime]
    (S : Finset (RCrit p)) (hinv : ∀ x ∈ S, rcritShift p x ∈ S) :
    ∀ x ∈ S, ∃ c : ZMod p, x = toRCrit p 0 (mkScalar p c) := by
  intro x hx
  by_contra hns
  push Not at hns
  have hmem : ∀ k : ℕ, rcritShiftPow p k x ∈ S := by
    intro k; induction k with
    | zero => exact hx
    | succ k ih => exact hinv _ ih
  let f : Fin (S.card + 1) → S := fun j => ⟨rcritShiftPow p j.1 x, hmem j.1⟩
  have hlt : Fintype.card S < Fintype.card (Fin (S.card + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval : rcritShiftPow p i.1 x = rcritShiftPow p j.1 x := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt_ij | hgt_ij
  · have hsplit : j.1 = i.1 + (j.1 - i.1) := by omega
    rw [hsplit, rcritShiftPow_add] at hval
    have hfix := (rcritShiftPow p i.1).injective hval.symm
    exact rcritShiftPow_ne_self_of_nonscalar p hns (j.1 - i.1) (by omega) hfix
  · have hsplit : i.1 = j.1 + (i.1 - j.1) := by omega
    rw [hsplit, rcritShiftPow_add] at hval
    have hfix := (rcritShiftPow p j.1).injective hval
    exact rcritShiftPow_ne_self_of_nonscalar p hns (i.1 - j.1) (by omega) hfix

/-! ### Part 6B: Exact Pure-Ring Definable Bijection `IsInvPElem 2 ≃ SplitIsInv2` in `R1Quot 2` & `RCrit 2` -/

/-- Pure-ring definable predicate of AS-split `IsInvPElem 2` elements:
`IsInvPElem 2 R a ∧ ∃ z : R, z^2 - a * z = 1`. -/
def SplitIsInv2 (R : Type*) [CommRing R] (a : R) : Prop :=
  IsInvPElem 2 R a ∧ ∃ z : R, z ^ 2 - a * z = 1

/-- Pure-ring definable critical-step relation `CritStep2Rel R b a := ∃ s : R, s^2 = b ∧ a = b * (1 + s)`. -/
def CritStep2Rel (R : Type*) [CommRing R] (b a : R) : Prop :=
  ∃ s : R, s ^ 2 = b ∧ a = b * (1 + s)

private theorem critStep2_bijection_of_char2 {R : Type*} [CommRing R]
    (hadd2 : ∀ x : R, x + x = 0)
    (hfrob : ∀ x : R, ∃ s : R, s ^ 2 = x)
    (huniq_step : ∀ a d : R, IsInvPElem 2 R a → d ^ 2 = a * d → d ^ 2 = 0) :
    (∀ b : R, IsInvPElem 2 R b →
      (∃! a : R, CritStep2Rel R b a) ∧ ∀ a : R, CritStep2Rel R b a → SplitIsInv2 R a) ∧
    (∀ a : R, SplitIsInv2 R a →
      ∃! b : R, IsInvPElem 2 R b ∧ CritStep2Rel R b a) := by
  have hneg : ∀ x : R, -x = x := fun x => eq_neg_of_add_eq_zero_left (hadd2 x) |> Eq.symm
  have hsub : ∀ x y : R, x - y = x + y := fun x y => by rw [sub_eq_add_neg, hneg]
  have hsq_add : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    calc (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [hadd2, add_zero]
  constructor
  · intro b hb
    obtain ⟨s₀, hs₀⟩ := hfrob b
    have huniq_a : ∀ a : R, CritStep2Rel R b a → a = b * (1 + s₀) := by
      rintro a ⟨s, hs, rfl⟩
      have hdiff_sq : (s + s₀) ^ 2 = 0 := by rw [hsq_add, hs, hs₀, hadd2]
      obtain ⟨r, hr⟩ := hb.2.2 (s + s₀) hdiff_sq
      have hmul : b * (s + s₀) = 0 := by
        rw [hr, ← mul_assoc, ← sq, hb.2.1, zero_mul]
      have hsum : b * (1 + s) + b * (1 + s₀) = 0 := by
        calc b * (1 + s) + b * (1 + s₀) = (b + b) + b * (s + s₀) := by ring
          _ = 0 := by rw [hadd2, hmul, add_zero]
      have := eq_neg_of_add_eq_zero_left hsum
      rwa [hneg] at this
    refine ⟨⟨b * (1 + s₀), ⟨s₀, hs₀, rfl⟩, huniq_a⟩, fun a ⟨s, hs, ha_eq⟩ => ?_⟩
    have hunit : (1 + s) * (1 + s + s ^ 2 + s ^ 3) = 1 := by
      have hs4 : s ^ 4 = 0 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs, hb.2.1]
      have h1 : (1 + s) * (1 + s + s ^ 2 + s ^ 3) = 1 + (s + s) + (s ^ 2 + s ^ 2) + (s ^ 3 + s ^ 3) + s ^ 4 := by
        ring
      rw [h1, hadd2, hadd2, hadd2, hs4, add_zero, add_zero, add_zero, add_zero]
    have ha_inv : IsInvPElem 2 R a := by
      rw [ha_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro h0; apply hb.1
        have := congrArg (· * (1 + s + s ^ 2 + s ^ 3)) h0
        rw [zero_mul, mul_assoc, hunit, mul_one] at this; exact this
      · rw [mul_pow, hb.2.1, zero_mul]
      · intro y hy; obtain ⟨r, rfl⟩ := hb.2.2 y hy
        refine ⟨(1 + s + s ^ 2 + s ^ 3) * r, ?_⟩
        calc b * r = (b * 1) * r := by rw [mul_one]
          _ = b * ((1 + s) * (1 + s + s ^ 2 + s ^ 3)) * r := by rw [hunit]
          _ = b * (1 + s) * ((1 + s + s ^ 2 + s ^ 3) * r) := by ring
    refine ⟨ha_inv, s + 1, ?_⟩
    rw [hsub, hsq_add, one_pow, hs, ha_eq]
    have hb_mul : b * (1 + s) * (s + 1) = b * (1 + s) ^ 2 := by ring
    rw [hb_mul, hsq_add, one_pow, hs, mul_add, mul_one, ← sq, hb.2.1, add_zero,
      add_comm b 1, add_assoc, hadd2, add_zero]
  · intro a ⟨ha, z₀, hz₀⟩
    let s₀ : R := z₀ + 1
    have hs₀_eq : s₀ ^ 2 = a * (1 + s₀) := by
      dsimp only [s₀]
      rw [hsq_add, one_pow]
      rw [hsub] at hz₀
      have hz' : z₀ ^ 2 = 1 + a * z₀ := by
        have h := congrArg (· + a * z₀) hz₀
        rw [add_assoc, hadd2, add_zero] at h
        exact h
      calc z₀ ^ 2 + 1 = (1 + a * z₀) + 1 := by rw [hz']
        _ = (1 + 1) + a * z₀ := by ring
        _ = a * z₀ := by rw [hadd2, zero_add]
        _ = (a + a) + a * z₀ := by rw [hadd2, zero_add]
        _ = a * (1 + (z₀ + 1)) := by ring
    let b₀ : R := s₀ ^ 2
    have hb₀_unit : (1 + s₀) * (1 + s₀ + s₀ ^ 2 + s₀ ^ 3) = 1 := by
      have hs4 : s₀ ^ 4 = 0 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs₀_eq, mul_pow, ha.2.1, zero_mul]
      have h1 : (1 + s₀) * (1 + s₀ + s₀ ^ 2 + s₀ ^ 3) =
          1 + (s₀ + s₀) + (s₀ ^ 2 + s₀ ^ 2) + (s₀ ^ 3 + s₀ ^ 3) + s₀ ^ 4 := by ring
      rw [h1, hadd2, hadd2, hadd2, hs4, add_zero, add_zero, add_zero, add_zero]
    have hb₀_inv : IsInvPElem 2 R b₀ := by
      dsimp only [b₀]; rw [hs₀_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro h0; apply ha.1
        have := congrArg (· * (1 + s₀ + s₀ ^ 2 + s₀ ^ 3)) h0
        rw [zero_mul, mul_assoc, hb₀_unit, mul_one] at this; exact this
      · rw [mul_pow, ha.2.1, zero_mul]
      · intro y hy; obtain ⟨r, rfl⟩ := ha.2.2 y hy
        refine ⟨(1 + s₀ + s₀ ^ 2 + s₀ ^ 3) * r, ?_⟩
        calc a * r = (a * 1) * r := by rw [mul_one]
          _ = a * ((1 + s₀) * (1 + s₀ + s₀ ^ 2 + s₀ ^ 3)) * r := by rw [hb₀_unit]
          _ = a * (1 + s₀) * ((1 + s₀ + s₀ ^ 2 + s₀ ^ 3) * r) := by ring
    have hb₀_rel : CritStep2Rel R b₀ a := by
      refine ⟨s₀, rfl, ?_⟩
      dsimp only [b₀]
      rw [hs₀_eq, mul_assoc, ← sq, hsq_add, one_pow, hs₀_eq, mul_add, mul_one,
        ← mul_assoc, ← sq, ha.2.1, zero_mul, add_zero]
    refine ⟨b₀, ⟨hb₀_inv, hb₀_rel⟩, ?_⟩
    rintro b ⟨hb_inv, s, hs, ha_eq⟩
    have hs_step : s ^ 2 = a * (1 + s) := by
      rw [hs, ha_eq, mul_assoc, ← sq, hsq_add, one_pow, hs, mul_add, mul_one, ← sq, hb_inv.2.1, add_zero]
    have hdiff_eq : (s + s₀) ^ 2 = a * (s + s₀) := by
      rw [hsq_add, hs_step, hs₀_eq]
      calc a * (1 + s) + a * (1 + s₀) = (a + a) + a * (s + s₀) := by ring
        _ = a * (s + s₀) := by rw [hadd2, zero_add]
    have hdiff0 := huniq_step a (s + s₀) ha hdiff_eq
    rw [hsq_add, hs] at hdiff0
    have := eq_neg_of_add_eq_zero_left hdiff0
    rwa [hneg] at this

private theorem r1_char2_step_sq_zero (a d : R1Quot 2)
    (ha : IsInvPElem 2 (R1Quot 2) a) (hd : d ^ 2 = a * d) : d ^ 2 = 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  by_contra hne
  have hd_ne : d ≠ 0 := fun h0 => hne (by rw [h0]; simp)
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit 2 ha
  obtain ⟨q, hq1, hq0, _, hlead⟩ := exists_leadingVal_of_ne_zero 2 hd_ne
  have h2q_lt1 : 2 * q < 1 := by
    by_contra hge
    have hd_ge : R1ValGe 2 ((1 : ℚ) / 2) d := fun r _ hr => hlead.2 r (by linarith)
    have hsq_ge : R1ValGe 2 1 (d ^ 2) := by
      rw [sq]; have h := r1ValGe_mul 2 hd_ge hd_ge; rwa [show (1 : ℚ) / 2 + 1 / 2 = 1 by norm_num] at h
    exact hne ((r1ValGe_one_iff_eq_zero 2).mp hsq_ge)
  -- `d ^ 2` has nonzero coeff at `2 * q`, while `a * d` has `R1ValGe (1/2 + q)` and `2 * q < 1/2 + q`!
  have ha_ge : R1ValGe 2 ((1 : ℚ) / 2) a := by
    rw [hu]
    have h1 : R1ValGe 2 ((1 : ℚ) / 2)
        (monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 2 1)) := fun r _ hr => by
      unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right]
      rw [pow_one] at *; linarith
    have h2 := r1ValGe_mul 2 h1 (r1ValGe_zero_all 2 (u : R1Quot 2))
    rwa [add_zero] at h2
  have hd_ge : R1ValGe 2 q d := fun r _ hr => hlead.2 r hr
  have had_zero : r1Coeff 2 (2 * q) h2q_lt1 (a * d) = 0 :=
    r1ValGe_mul 2 ha_ge hd_ge (2 * q) h2q_lt1 (by linarith)
  rw [← hd] at had_zero
  obtain ⟨fd, hfd⟩ := Quotient.exists_rep d
  have hfd_in : InR1 2 fd.1 := fd.2
  have hd_mk : d = mkR1 2 fd.1 hfd_in := hfd.symm
  rw [hd_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime 2 fd.1 (2 * q)] at had_zero
  have hdiv : (2 : ℚ) * q / ((2 : ℕ) : ℚ) = q := by norm_num
  rw [hdiv] at had_zero
  exact hlead.1 (by rwa [hd_mk, r1Coeff_mkR1])

/-- **HEADLINE THEOREM 6D (Exact Pure-Ring Definable Bijection `IsInvPElem 2 ≃ SplitIsInv2` in BOTH `R1Quot 2` and `RCrit 2`):**
The pure-ring definable relation `CritStep2Rel R b a := ∃ s, s^2 = b ∧ a = b * (1 + s)` defines
an exact bijection from ALL `IsInvPElem 2` elements onto the AS-split `IsInvPElem 2` elements
in BOTH `R1Quot 2` and `RCrit 2`! -/
theorem isInv2Elem_critStep_bijection_R1_and_RCrit :
    have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    ((∀ b : R1Quot 2, IsInvPElem 2 (R1Quot 2) b →
        (∃! a : R1Quot 2, CritStep2Rel (R1Quot 2) b a) ∧
        ∀ a : R1Quot 2, CritStep2Rel (R1Quot 2) b a → SplitIsInv2 (R1Quot 2) a) ∧
     (∀ a : R1Quot 2, SplitIsInv2 (R1Quot 2) a →
        ∃! b : R1Quot 2, IsInvPElem 2 (R1Quot 2) b ∧ CritStep2Rel (R1Quot 2) b a)) ∧
    ((∀ b : RCrit 2, IsInvPElem 2 (RCrit 2) b →
        (∃! a : RCrit 2, CritStep2Rel (RCrit 2) b a) ∧
        ∀ a : RCrit 2, CritStep2Rel (RCrit 2) b a → SplitIsInv2 (RCrit 2) a) ∧
     (∀ a : RCrit 2, SplitIsInv2 (RCrit 2) a →
        ∃! b : RCrit 2, IsInvPElem 2 (RCrit 2) b ∧ CritStep2Rel (RCrit 2) b a)) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hadd2_R1 : ∀ x : R1Quot 2, x + x = 0 := by
    have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
    exact CharTwo.add_self_eq_zero
  have hadd2_RCrit : ∀ x : RCrit 2, x + x = 0 := by
    intro x; obtain ⟨n, u, rfl⟩ := exists_toRCrit 2 x
    rw [← map_add, hadd2_R1, map_zero]
  refine ⟨critStep2_bijection_of_char2 hadd2_R1 (R1_frobenius_surjective 2) r1_char2_step_sq_zero,
    critStep2_bijection_of_char2 hadd2_RCrit (RCrit_frobenius_surjective 2) ?_⟩
  intro a d ha hd
  obtain ⟨na, ua, rfl⟩ := exists_toRCrit 2 a
  obtain ⟨nd, ud, rfl⟩ := exists_toRCrit 2 d
  let K := max na nd
  let va := asExtIter 2 (K - na) ua
  let vd := asExtIter 2 (K - nd) ud
  have h1 : toRCrit 2 na ua = toRCrit 2 K va := by
    change mkRCrit 2 na ua = mkRCrit 2 K va
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero, va]⟩
  have h2 : toRCrit 2 nd ud = toRCrit 2 K vd := by
    change mkRCrit 2 nd ud = mkRCrit 2 K vd
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero, vd]⟩
  rw [h1] at ha hd
  rw [h2] at hd ⊢
  have hva : IsInvPElem 2 (R1Quot 2) va :=
    ⟨fun h0 => ha.1 (by rw [h0, map_zero]),
     toRCrit_injective 2 K (by rw [map_pow, ha.2.1, map_zero]),
     fun y hy => (toRCrit_preserves_dvd 2 K va y).mp (ha.2.2 (toRCrit 2 K y) (by rw [← map_pow, hy, map_zero]))⟩
  have hvd : vd ^ 2 = va * vd := toRCrit_injective 2 K (by simpa only [map_pow, map_mul] using hd)
  rw [← map_pow, r1_char2_step_sq_zero va vd hva hvd, map_zero]

/-! ### Part 6C: Explicit Pure-Ring $\Sigma_1$-Type Split Between Non-Split `t^{1/2}` and `alpha0R1 2` in `R1Quot 2` -/

/-- **HEADLINE THEOREM 6E (Pure-Ring $\Sigma_1$-Type Split Inside `R1Quot 2`):**
Although BOTH `t^{1/2}` and `alpha0R1 2 = t^{1/2}(1 + t^{1/8})^{-1}` are non-split `IsInvPElem 2`
elements of `R1Quot 2`, they ALREADY have strictly different pure-ring $\Sigma_1$ types:
- `∃ U : R1Quot 2, U ^ 4 = alpha0R1 2 * (1 + U)` HOLDS (witness `U = t^{1/8}`), while
- `∃ U : R1Quot 2, U ^ 4 = t^{1/2} * (1 + U)` FAILS (any solution forces an infinite
  support sequence $e_n = \frac{1}{6}(1 - \frac{1}{4^{n+1}}) < \frac{1}{6} < 1$)! -/
theorem R1_t12_vs_alpha0_sigma1_split :
    have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    (∃ U : R1Quot 2, U ^ 4 = alpha0R1 2 * (1 + U)) ∧
    (¬ ∃ U : R1Quot 2, U ^ 4 =
      monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w9 2 1) * (1 + U)) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  constructor
  · let U : R1Quot 2 := monomR1 2 (1 / ((2 : ℕ) : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow_w9 2 3)
    refine ⟨U, ?_⟩
    dsimp only [alpha0R1, phiNWitnessR1, U]
    rw [show (1 + 2 : ℕ) = 3 by rfl, mul_assoc, invOneAddMonom_mul 2 3, mul_one]
    rw [monomR1_pow_w9]; unfold monomR1; rw [mkR1_eq_iff]
    norm_num; exact truncEq_refl _
  · rintro ⟨U, hU⟩
    obtain ⟨f, hf⟩ := Quotient.exists_rep U
    have hf_in : InR1 2 f.1 := f.2
    have hU_mk : U = mkR1 2 f.1 hf_in := hf.symm
    have h1_mk : (1 : R1Quot 2) = mkR1 2 1 (inR1_one 2) := rfl
    rw [hU_mk, h1_mk] at hU
    unfold monomR1 at hU
    rw [← mkR1_pow, ← mkR1_add, ← mkR1_mul, mkR1_eq_iff] at hU
    have hrec : ∀ q < (1 : ℚ), f.1.coeff (q / 4) =
        (if q = 1 / 2 then (1 : ZMod 2) else 0) + f.1.coeff (q - 1 / 2) := by
      intro q hq1
      have h := hU q hq1
      have h4 : (f.1 ^ 4).coeff q = f.1.coeff (q / 4) := by
        have h' := hahn_coeff_pow_prime_iter_w9 2 2 f.1 q
        norm_num at h'
        exact h'
      rw [h4, mul_add, mul_one, HahnSeries.coeff_add, tQ, HahnSeries.coeff_single,
        HahnSeries.coeff_single_mul, one_mul, pow_one] at h
      by_cases hq : q = 1 / 2
      · rw [ite_eq_left hq] at h ⊢; exact h
      · rw [ite_eq_right hq] at h ⊢; exact h
    have hf0 : f.1.coeff 0 = 0 := by
      have h := hrec 0 one_pos
      have hneg : f.1.coeff (0 - 1 / 2) = 0 := by
        by_contra hne; linarith [(hf_in.1 _ ((HahnSeries.mem_support _ _).mpr hne)).1]
      rw [zero_div, ite_eq_right (by norm_num), zero_add, hneg] at h; exact h
    let e (n : ℕ) : ℚ := (1 : ℚ) / 6 * (1 - 1 / (4 : ℚ) ^ (n + 1))
    have he_val : ∀ n : ℕ, f.1.coeff (e n) = 1 := by
      intro n; induction n with
      | zero =>
        have h := hrec (1 / 2) (by norm_num)
        rw [ite_eq_left rfl, sub_self, hf0, add_zero] at h
        have he0 : e 0 = (1 / 2 : ℚ) / 4 := by dsimp only [e]; norm_num
        rwa [he0]
      | succ n ih =>
        have hpos_4 : (0 : ℚ) < (4 : ℚ) ^ (n + 1) := by positivity
        have he_pos : 0 < e n := by
          dsimp only [e]
          have h4 : (1 : ℚ) < (4 : ℚ) ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
          have hdiv : (1 : ℚ) / (4 : ℚ) ^ (n + 1) < 1 := (div_lt_one hpos_4).mpr h4
          linarith
        have he_lt : e n < 1 / 6 := by
          dsimp only [e]
          have hdiv_pos : (0 : ℚ) < 1 / (4 : ℚ) ^ (n + 1) := by positivity
          linarith
        have h := hrec (1 / 2 + e n) (by linarith)
        rw [ite_eq_right (by linarith), zero_add, add_sub_cancel_left, ih] at h
        have hstep : (1 / 2 + e n) / 4 = e (n + 1) := by
          dsimp only [e]; rw [pow_succ (4 : ℚ) (n + 1)]
          field_simp [hpos_4.ne']; ring
        rwa [hstep] at h
    have hinj : Function.Injective e := by
      intro n₁ n₂ hEq
      dsimp only [e] at hEq
      have hdiv : (1 : ℚ) / (4 : ℚ) ^ (n₁ + 1) = 1 / (4 : ℚ) ^ (n₂ + 1) := by linarith
      have hpow : (4 : ℚ) ^ (n₁ + 1) = (4 : ℚ) ^ (n₂ + 1) := by simpa [one_div] using hdiv
      have hsucc := pow_right_injective₀ (by norm_num : (0 : ℚ) < 4) (by norm_num : (4 : ℚ) ≠ 1) hpow
      omega
    have hinf : Set.Infinite (Set.range e) := Set.infinite_range_of_injective hinj
    have hsub : Set.range e ⊆ f.1.support := by
      rintro _ ⟨n, rfl⟩
      rw [HahnSeries.mem_support, he_val n]; exact one_ne_zero
    exact hinf (hf_in.2.subset hsub)

/-! ### Part 6D: Exact $\Pi_1$-Equivalence, One-Sided $\Sigma_2$ Preservation, & $\Sigma_2$-Elementarity Bridge (`rcritToUltra p`) -/

/-- **HEADLINE THEOREM 6F (Exact Parameterized $\Pi_1$-Equivalence of `rcritToUltra p`, All Primes $p \ge 2$):**
Because `RCrit p ⪯_∃ R1Ultra p` (`rcritToUltra_existentially_closed`), the canonical embedding
`rcritToUltra p : RCrit p ↪ R1Ultra p` preserves AND reflects ALL universal ($\Pi_1$) formulas
with arbitrary parameters `a : Fin m → RCrit p`! -/
theorem rcritToUltra_preserves_Pi1_iff (p : ℕ) [Fact p.Prime] {m d : ℕ}
    (Q : ∀ (R : Type) [CommRing R], (Fin m → R) → (Fin d → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ (u : Fin m → R) (v : Fin d → R),
      Q R u v ↔ Q S (f ∘ u) (f ∘ v))
    (hLosNeg : ∀ (u : ℕ → Fin m → R1Quot p) (v : ℕ → Fin d → R1Quot p),
      ¬ Q (R1Ultra p) (fun i => (fun k => u k i : R1Ultra p)) (fun j => (fun k => v k j : R1Ultra p)) →
      ∀ᶠ k in (omegaUltra : Filter ℕ), ¬ Q (R1Quot p) (u k) (v k))
    (a : Fin m → RCrit p) :
    (∀ b : Fin d → R1Ultra p, Q (R1Ultra p) (rcritToUltra p ∘ a) b) ↔
    (∀ b : Fin d → RCrit p, Q (RCrit p) a b) := by
  have hEC := rcritToUltra_existentially_closed p (fun R _ u v => ¬ Q R u v)
    (fun f hf u v => not_congr (hPres f hf u v)) hLosNeg a
  constructor
  · intro hU b
    by_contra hnot
    obtain ⟨bU, hbU⟩ := hEC.mpr ⟨b, hnot⟩
    exact hbU (hU bU)
  · intro hC bU
    by_contra hnot
    obtain ⟨b, hb⟩ := hEC.mp ⟨bU, hnot⟩
    exact hb (hC b)

/-- **HEADLINE THEOREM 6G (One-Sided $\Sigma_2$ Preservation & $\Pi_2$ Reflection for `rcritToUltra p`, All Primes $p \ge 2$):**
For EVERY quantifier-free $\mathcal{L}_{\mathrm{ring}}$-relation `Q` (with parameters `a` in `RCrit p`):
1. `RCrit p ⊨ ∃ x ∀ y, Q(a, x, y)` $\implies$ `R1Ultra p ⊨ ∃ x ∀ y, Q(ι(a), x, y)` (ALL $\Sigma_2$ formulas transfer UP!);
2. `R1Ultra p ⊨ ∀ x ∃ y, Q(ι(a), x, y)` $\implies$ `RCrit p ⊨ ∀ x ∃ y, Q(a, x, y)` (ALL $\Pi_2$ formulas reflect DOWN!). -/
theorem rcritToUltra_preserves_Sigma2 (p : ℕ) [Fact p.Prime] {m d₁ d₂ : ℕ}
    (Q : ∀ (R : Type) [CommRing R], (Fin m → R) → (Fin d₁ → R) → (Fin d₂ → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ (u : Fin m → R) (x : Fin d₁ → R) (y : Fin d₂ → R),
      Q R u x y ↔ Q S (f ∘ u) (f ∘ x) (f ∘ y))
    (hLosNeg : ∀ (u : ℕ → Fin m → R1Quot p) (x : ℕ → Fin d₁ → R1Quot p) (y : ℕ → Fin d₂ → R1Quot p),
      ¬ Q (R1Ultra p) (fun i => (fun k => u k i : R1Ultra p))
          (fun j => (fun k => x k j : R1Ultra p)) (fun l => (fun k => y k l : R1Ultra p)) →
      ∀ᶠ k in (omegaUltra : Filter ℕ), ¬ Q (R1Quot p) (u k) (x k) (y k))
    (a : Fin m → RCrit p)
    (hC : ∃ x : Fin d₁ → RCrit p, ∀ y : Fin d₂ → RCrit p, Q (RCrit p) a x y) :
    ∃ x : Fin d₁ → R1Ultra p, ∀ y : Fin d₂ → R1Ultra p, Q (R1Ultra p) (rcritToUltra p ∘ a) x y := by
  obtain ⟨x, hx⟩ := hC
  refine ⟨rcritToUltra p ∘ x, ?_⟩
  let Q' : ∀ (R : Type) [CommRing R], (Fin (m + d₁) → R) → (Fin d₂ → R) → Prop :=
    fun R _ ux y => Q R (fun i => ux (Fin.castAdd d₁ i)) (fun j => ux (Fin.natAdd m j)) y
  have hPi1 := rcritToUltra_preserves_Pi1_iff p Q'
    (fun f hf ux y => hPres f hf (fun i => ux (Fin.castAdd d₁ i)) (fun j => ux (Fin.natAdd m j)) y)
    (fun ux y hnot => hLosNeg (fun k i => ux k (Fin.castAdd d₁ i)) (fun k j => ux k (Fin.natAdd m j)) y hnot)
    (Fin.append a x)
  have hcomp : rcritToUltra p ∘ Fin.append a x = Fin.append (rcritToUltra p ∘ a) (rcritToUltra p ∘ x) := by
    funext idx; refine Fin.addCases ?_ ?_ idx <;> intro i <;> simp [Fin.append_left, Fin.append_right]
  have hax : ∀ y : Fin d₂ → RCrit p, Q' (RCrit p) (Fin.append a x) y := fun y => by
    dsimp only [Q']; simp only [Fin.append_left, Fin.append_right]; exact hx y
  intro y
  have hU := hPi1.mpr hax y
  rw [hcomp] at hU
  dsimp only [Q'] at hU; simp only [Fin.append_left, Fin.append_right] at hU
  exact hU

theorem rcritToUltra_reflects_Pi2 (p : ℕ) [Fact p.Prime] {m d₁ d₂ : ℕ}
    (Q : ∀ (R : Type) [CommRing R], (Fin m → R) → (Fin d₁ → R) → (Fin d₂ → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ (u : Fin m → R) (x : Fin d₁ → R) (y : Fin d₂ → R),
      Q R u x y ↔ Q S (f ∘ u) (f ∘ x) (f ∘ y))
    (hLosPos : ∀ (u : ℕ → Fin m → R1Quot p) (x : ℕ → Fin d₁ → R1Quot p) (y : ℕ → Fin d₂ → R1Quot p),
      Q (R1Ultra p) (fun i => (fun k => u k i : R1Ultra p))
          (fun j => (fun k => x k j : R1Ultra p)) (fun l => (fun k => y k l : R1Ultra p)) →
      ∀ᶠ k in (omegaUltra : Filter ℕ), Q (R1Quot p) (u k) (x k) (y k))
    (a : Fin m → RCrit p)
    (hU : ∀ x : Fin d₁ → R1Ultra p, ∃ y : Fin d₂ → R1Ultra p, Q (R1Ultra p) (rcritToUltra p ∘ a) x y) :
    ∀ x : Fin d₁ → RCrit p, ∃ y : Fin d₂ → RCrit p, Q (RCrit p) a x y := by
  intro x
  by_contra hnot
  push Not at hnot
  obtain ⟨xU, hxU⟩ := rcritToUltra_preserves_Sigma2 p (fun R _ u x y => ¬ Q R u x y)
    (fun f hf u x y => not_congr (hPres f hf u x y))
    (fun u x y h => (hLosPos u x y (not_not.mp h)).mono fun _ hq => not_not.mpr hq) a ⟨x, hnot⟩
  obtain ⟨yU, hyU⟩ := hU xU
  exact hxU yU hyU

/-- **HEADLINE THEOREM 6H (Exact Acid-Test $\Sigma_2$-Elementarity Criterion for `RCrit p ⪯_{Σ_2} R1Ultra p`):**
`rcritToUltra p` is $\Sigma_2$-elementary on `Q` over parameters `a` IF AND ONLY IF every
$\Pi_1$-witness `x ∈ R1Ultra p` (`∀ y ∈ R1Ultra p, Q(ι(a), x, y)`) can be replaced by a witness
already in `RCrit p` (`∃ x ∈ RCrit p, ∀ y ∈ RCrit p, Q(a, x, y)`). -/
theorem rcritToUltra_Sigma2_elementary_iff (p : ℕ) [Fact p.Prime] {m d₁ d₂ : ℕ}
    (Q : ∀ (R : Type) [CommRing R], (Fin m → R) → (Fin d₁ → R) → (Fin d₂ → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ (u : Fin m → R) (x : Fin d₁ → R) (y : Fin d₂ → R),
      Q R u x y ↔ Q S (f ∘ u) (f ∘ x) (f ∘ y))
    (hLosNeg : ∀ (u : ℕ → Fin m → R1Quot p) (x : ℕ → Fin d₁ → R1Quot p) (y : ℕ → Fin d₂ → R1Quot p),
      ¬ Q (R1Ultra p) (fun i => (fun k => u k i : R1Ultra p))
          (fun j => (fun k => x k j : R1Ultra p)) (fun l => (fun k => y k l : R1Ultra p)) →
      ∀ᶠ k in (omegaUltra : Filter ℕ), ¬ Q (R1Quot p) (u k) (x k) (y k))
    (a : Fin m → RCrit p) :
    ((∃ x : Fin d₁ → R1Ultra p, ∀ y : Fin d₂ → R1Ultra p, Q (R1Ultra p) (rcritToUltra p ∘ a) x y) ↔
     (∃ x : Fin d₁ → RCrit p, ∀ y : Fin d₂ → RCrit p, Q (RCrit p) a x y)) ↔
    ((∃ x : Fin d₁ → R1Ultra p, ∀ y : Fin d₂ → R1Ultra p, Q (R1Ultra p) (rcritToUltra p ∘ a) x y) →
     (∃ x : Fin d₁ → RCrit p, ∀ y : Fin d₂ → RCrit p, Q (RCrit p) a x y)) :=
  ⟨fun h => h.mp, fun h => ⟨h, rcritToUltra_preserves_Sigma2 p Q hPres hLosNeg a⟩⟩

end RigidityAndSigma2Bridge

end MVLean.Research.LaurentDecidability.W9RCritAcidTest
