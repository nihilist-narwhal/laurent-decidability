import MVLean.Research.LaurentDecidability.W9RCritAcidTest

/-!
# Wave 10 (`w10-r1-multiop-crt` — Frontier A): All-Prime Same-Variable Two-Operator Collapse, Arbitrary-$k$ Multi-Operator CRT & Linear QE, Single-Monomial $(p-1)$-th Power $I_\infty$ Identity, Odd-$p$ $2/p$-Ball Asymmetry, Exact $p = 3$ `CritStep3Rel`, & All-Prime Tame $E_n^{(p)}$ Orthogonality

This module formalizes the three Wave 10 Frontier A all-prime theorems (`#107` / `#110`) for EVERY
prime $p \ge 2$ in BOTH `R1Quot p` and `RCrit p`:

1. **Section 1 — Shared `IsInvPElem p` Valuation & Unit-Ratio Engine (`invPPowScaleR1`, `invPRatioInvPowRCrit`):**
   - `InHR1`, `HSubgroupR1`, `HSubgroupRCrit`: Artin–Schreier image subgroups $H_\alpha = \mathrm{im}(z \mapsto z^p - \alpha^{p-1} z)$ for any `IsInvPElem p` parameter $\alpha$.
   - `invPElem_R1_pow_pred_leadingVal` & `invPElem_R1_pow_pred_sub_leadingVal_gt`:
     By Fermat's Little Theorem ($c_0^{p-1} = 1$ in $\mathbb{F}_p^\times$), every $\alpha \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$ has leading term $t^{(p-1)/p}$ with coefficient $1$, so any nonzero difference $\alpha_1^{p-1} - \alpha_2^{p-1}$ AUTOMATICALLY has leading valuation $\gamma \in (\frac{p-1}{p}, 1)$.
   - `invPPowScaleR1` & `invPPowScaleR1_unique`: canonical unit $u^{-p} \in (\mathrm{R1Quot}\,p)^\times$ modeling $t \cdot \alpha^{-p} \in R_1 \cong t^{-1}\mathcal{O}_L/\mathcal{O}_L$, with exact equivalence `InHR1 p α c ↔ InH p (u⁻ᵖ * c)` and exact `asExtEmbed p` / `asExtIter p K` preservation of $\mathbb{F}_p$-linear dependence mod $\mathcal{O}_L$ (`asExtEmbed_preserves_invPPowScale_linDep_iff`).
   - `invPRatioInvPowRCrit`: pure-ring unique unit ratio $r^{-p} \in (\mathrm{RCrit}\,p)^\times$ between any two `IsInvPElem p (RCrit p)` elements.

2. **Section 2 — Target 1: All-Prime Same-Variable Two-Operator Collapse (`R1Quot p` & `RCrit p`):**
   - `R1_twoOp_valGe_of_asOp_valGe`: via $p(1-\gamma) < \frac{p-1}{p} + (1-\gamma)$, $w^p$ strictly dominates $\alpha_1^{p-1} w$ at $v(w) = 1 - \gamma$, so `R1ValGe p (p * (1 - γ)) (w^p - α₁^(p-1) * w) ↔ R1ValGe p (1 - γ) w`.
   - `R1_sameVar_twoOp_collapse_val` & `R1_sameVar_twoOp_collapse_of_sol`: exact valuation-explicit equivalence reducing `∃ z, z^p - α₁^(p-1)*z = c₁ ∧ z^p - α₂^(p-1)*z = c₂` to `(α₁^(p-1) - α₂^(p-1)) ∣ (c₂ - c₁) ∧ v(c₁ - z₀^p + α₁^(p-1)*z₀) ≥ p(1 - γ) ∧ c₁ ∈ H_{α₁}`.
   - `R1_sameVar_twoOp_collapse_pureRing` & `RCrit_sameVar_twoOp_collapse_pureRing`: zero-case-split pure-ring-intrinsic collapse in BOTH `R1Quot p` and `RCrit p`.

3. **Section 3 — Target 2: All-Prime Arbitrary-$k$ Multi-Operator CRT & Multi-Operator Linear QE Collapse:**
   - `R1_multiOp_CRT` & `R1_multiOp_CRT_surjective`: via ultrametric Gaussian elimination (`R1_fp_echelon_basis`) + disjoint valuation-band back-substitution (`R1_echelon_surj_kfold`) on $\{t \cdot \alpha_i^{-p}\}$, `R1Quot p →+ ∀ i, R1Quot p ⧸ HSubgroupR1 p (α i)` is 100% surjective whenever $\{\alpha_i^{-p}\}$ are $\mathbb{F}_p$-linearly independent mod $\mathcal{O}_L$.
   - `R1_multiOp_CRT_image_iff`, `R1_multiOp_Lwild_linear_QE`, `RCrit_multiOp_Lwild_linear_QE`, `RCrit_multiOp_CRT`, `RCrit_multiOp_CRT_surjective`: full positive + negative multi-operator linear QE and arbitrary-$k$ CRT in BOTH `R1Quot p` and `RCrit p`.
   - `R1_twoOp_sum_eq_univ_iff` & `RCrit_twoOp_sum_eq_univ_iff`: exact 4-way all-prime dichotomy `α₁^(p-1) ≠ α₂^(p-1) ↔ H_{α₁} + H_{α₂} = univ ↔ H_{α₁} ≠ H_{α₂} ↔ FpLinIndep₂`.
   - `p2_k3_dep_mod_wp_still_CRT_surj`: explicit witness where $\sum_{i=1}^3 u_i^{-2} \equiv 1 \pmod{\mathrm{InH}\,2}$ (killed at $K=1$) yet CRT is already 100% surjective in `R1Quot 2`.

4. **Section 4 — Target 3A: All-Prime Single-Monomial $(p-1)$-th Power $I_\infty$ Identity & Odd-$p$ $2/p$-Ball Asymmetry:**
   - `asExtIter_tInvP_pow_pred_eq_mul_pascalPN`, `pascalPN_pow_prime`, `asExtIter_pow_prime_tInvP_pow_pred`:
     exact all-prime identity `(asExtIter p (p^m) (t^{1/p}))^(p-1) = t^{(p-1)/p} - t^{1 - 1/p^(p^m + 1)}`.
   - `asExtIter_pow_prime_tInvP_eq_geom`: exact $p$-term expansion of `asExtIter p (p^m) (t^{1/p})`.
   - `rcritToUltraPow p : RCrit p →+* R1Ultra p` (power-of-$p$ existentially closed embedding):
     proves `(rcritToUltraPow p (toRCrit p 0 (t^{1/p})))^(p-1) - diagUltra p (t^{(p-1)/p}) ∈ IInfUltra p \ {0}` for ALL primes $p \ge 2$, while for EVERY odd prime $p \ge 3$, `rcritToUltraPow p (toRCrit p 0 (t^{1/p})) - diagUltra p (t^{1/p}) ∉ IInfUltra p`!
   - `R1_two_div_p_ball_const_splitting` & `R1_odd_prime_two_div_p_asymmetry`: exact $2/p$-ball constant-splitting invariance (also `asExtEmbed p`-invariant) and odd-prime $p$-th root sensitivity.

5. **Section 5 — Target 3B: Exact $p = 3$ `CritStep3Rel` & All-Prime Tame $E_n^{(p)}$ Orthogonality:**
   - `SplitIsInv3`, `CritStep3Rel`, `critStep3_R1_and_RCrit`, & `R1_p3_split_no_exact_critStep3`:
     exact $p = 3$ critical step $a = b(1 + s^2)$ ($s^3 = b$) solving $z^3 - a^2 z = 1$ via $z = 1 + s^2$, determining $a^2$ uniquely and $a$ uniquely mod the $2/3$-ball, with converse bijection on squares in BOTH `R1Quot 3` and `RCrit 3`, plus sharp counterexample $a = t^{1/3} + t^{5/9} + t^{2/3}$ to literal equality.
   - `R1_tame_En_hensel_invariance` & `R1_and_RCrit_tame_En_split_all_prime`:
     all-prime, all-$n \ge 2$ tame Hensel invariance above $q_{\mathrm{cut}} = \frac{p^n}{p(p^n - 1)}$ (including the $2/p$-ball and all `asExtIter p K` perturbations of $t^{1/p}$) and pure-ring $\Sigma_1$-type split in BOTH `R1Quot p` and `RCrit p`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W10R1MultiOpCRT

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open MVLean.Research.LaurentDecidability.W7R1Completeness
open MVLean.Research.LaurentDecidability.W8R1NonAPF
open MVLean.Research.LaurentDecidability.W9RCritAcidTest

/-! ## Section 1: Shared `IsInvPElem p` Valuation & Unit-Ratio Infrastructure (All Primes $p \ge 2$) -/

section SharedInvPInfra

private theorem isZInvP_inv_pow_w10 (p n : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) ^ n) := ⟨1, n, by simp⟩

/-- Canonical valuation-$1/p$ uniformizer $t^{1/p} \in \mathrm{R1Quot}\,p$. -/
def tInvPR1 (p : ℕ) [Fact p.Prime] : R1Quot p :=
  monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 p 1)

/-- Artin–Schreier image predicate $H_\alpha(c) :\iff \exists z,\; z^p - \alpha^{p-1} z = c$ in `R1Quot p`. -/
def InHR1 (p : ℕ) [Fact p.Prime] (α c : R1Quot p) : Prop :=
  ∃ z : R1Quot p, z ^ p - α ^ (p - 1) * z = c

theorem tInvPR1_pow_pred_eq_betaR1 (p : ℕ) [Fact p.Prime] :
    tInvPR1 p ^ (p - 1) = betaR1 p := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  unfold tInvPR1 monomR1 betaR1
  rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 1) = 1 - 1 / (p : ℚ) := by
    rw [pow_one, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
    field_simp [hp_pos.ne']
  rw [heq]; exact truncEq_refl _

theorem tInvPR1_pow_p_eq_zero (p : ℕ) [Fact p.Prime] :
    tInvPR1 p ^ p = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold tInvPR1 monomR1
  rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  intro q hq
  rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
  have h1 : (p : ℚ) * (1 / (p : ℚ) ^ 1) = 1 := by rw [pow_one]; field_simp [hp_pos.ne']
  rw [h1]; linarith

theorem tInvPR1_leadingVal (p : ℕ) [Fact p.Prime] :
    HasLeadingVal p (1 / (p : ℚ) ^ 1)
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
        rw [pow_one, div_lt_one hp_pos]; exact hp_gt1)
      (tInvPR1 p) := by
  refine ⟨?_, fun q hq => ?_⟩
  · unfold tInvPR1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero
  · unfold tInvPR1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]

theorem tInvPR1_isInvPElem (p : ℕ) [Fact p.Prime] :
    IsInvPElem p (R1Quot p) (tInvPR1 p) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht1_lt1 : (1 : ℚ) / (p : ℚ) ^ 1 < 1 := by rw [pow_one, div_lt_one hp_pos]; exact hp_gt1
  refine ⟨fun h0 => (tInvPR1_leadingVal p).1 (h0 ▸ r1Coeff_zero p _ ht1_lt1),
    tInvPR1_pow_p_eq_zero p, fun y hy => ?_⟩
  rw [R1_dvd_iff_valGe]
  refine ⟨fun h0 => ((tInvPR1_leadingVal p).1 (h0 ▸ r1Coeff_zero p _ ht1_lt1)).elim,
    fun a ha1 halead => ?_⟩
  rw [leadingVal_unique p halead (tInvPR1_leadingVal p)]
  intro q hq1 hqlt
  rcases Quotient.exists_rep y with ⟨fy, hfy⟩
  have hfy_in : InR1 p fy.1 := fy.2
  have hy_mk : y = mkR1 p fy.1 hfy_in := hfy.symm
  rw [hy_mk] at hy ⊢
  rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff] at hy
  rw [r1Coeff_mkR1]
  have hpq_lt1 : (p : ℚ) * q < 1 := by
    rw [pow_one] at hqlt
    have h1 := mul_lt_mul_of_pos_left hqlt hp_pos
    rwa [mul_one_div_cancel hp_pos.ne'] at h1
  have h0 := hy ((p : ℚ) * q) hpq_lt1
  rw [hahn_coeff_pow_prime p fy.1 ((p : ℚ) * q), mul_div_cancel_left₀ q hp_pos.ne',
    HahnSeries.coeff_zero] at h0
  exact h0

theorem inHR1_tInvPR1_iff_inH (p : ℕ) [Fact p.Prime] (c : R1Quot p) :
    InHR1 p (tInvPR1 p) c ↔ InH p c := by
  unfold InHR1 InH
  rw [tInvPR1_pow_pred_eq_betaR1]

theorem inHR1_zero (p : ℕ) [Fact p.Prime] (α : R1Quot p) : InHR1 p α 0 :=
  ⟨0, by rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_self]⟩

theorem inHR1_add (p : ℕ) [Fact p.Prime] {α a b : R1Quot p}
    (ha : InHR1 p α a) (hb : InHR1 p α b) : InHR1 p α (a + b) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  rcases ha with ⟨z₁, hz₁⟩
  rcases hb with ⟨z₂, hz₂⟩
  exact ⟨z₁ + z₂, by rw [add_pow_char, mul_add]; linear_combination hz₁ + hz₂⟩

theorem inHR1_neg (p : ℕ) [Fact p.Prime] {α a : R1Quot p}
    (ha : InHR1 p α a) : InHR1 p α (-a) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  rcases ha with ⟨z, hz⟩
  refine ⟨-z, ?_⟩
  have hneg : (-z) ^ p = -(z ^ p) := by
    have h0 : (z + -z) ^ p = 0 := by rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero]
    rw [add_pow_char] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [hneg, mul_neg]
  linear_combination -hz

theorem inHR1_sub (p : ℕ) [Fact p.Prime] {α a b : R1Quot p}
    (ha : InHR1 p α a) (hb : InHR1 p α b) : InHR1 p α (a - b) := by
  rw [sub_eq_add_neg]; exact inHR1_add p ha (inHR1_neg p hb)

/-- Operator Artin–Schreier image subgroup $H_\alpha \le (\mathrm{R1Quot}\,p, +)$. -/
def HSubgroupR1 (p : ℕ) [Fact p.Prime] (α : R1Quot p) : AddSubgroup (R1Quot p) where
  carrier := {c | InHR1 p α c}
  zero_mem' := inHR1_zero p α
  add_mem' := inHR1_add p
  neg_mem' := inHR1_neg p

theorem inHRCrit_zero (p : ℕ) [Fact p.Prime] (α : RCrit p) : InHRCrit p α 0 :=
  ⟨0, by rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_self]⟩

theorem inHRCrit_add (p : ℕ) [Fact p.Prime] {α a b : RCrit p}
    (ha : InHRCrit p α a) (hb : InHRCrit p α b) : InHRCrit p α (a + b) := by
  rcases ha with ⟨z₁, hz₁⟩
  rcases hb with ⟨z₂, hz₂⟩
  exact ⟨z₁ + z₂, by rw [rcrit_add_pow_prime, mul_add]; linear_combination hz₁ + hz₂⟩

theorem inHRCrit_sub (p : ℕ) [Fact p.Prime] {α a b : RCrit p}
    (ha : InHRCrit p α a) (hb : InHRCrit p α b) : InHRCrit p α (a - b) := by
  rcases ha with ⟨z₁, hz₁⟩
  rcases hb with ⟨z₂, hz₂⟩
  exact ⟨z₁ - z₂, by rw [rcrit_sub_pow_prime, mul_sub]; linear_combination hz₁ - hz₂⟩

theorem inHRCrit_neg (p : ℕ) [Fact p.Prime] {α a : RCrit p}
    (ha : InHRCrit p α a) : InHRCrit p α (-a) := by
  simpa using inHRCrit_sub p (inHRCrit_zero p α) ha

/-- Operator Artin–Schreier image subgroup $H_\alpha \le (\mathrm{RCrit}\,p, +)$. -/
def HSubgroupRCrit (p : ℕ) [Fact p.Prime] (α : RCrit p) : AddSubgroup (RCrit p) where
  carrier := {c | InHRCrit p α c}
  zero_mem' := inHRCrit_zero p α
  add_mem' := inHRCrit_add p
  neg_mem' := inHRCrit_neg p

/-- Universal unit-rescaling law for Artin–Schreier operators in ANY commutative ring:
if $\alpha = \alpha_0 \cdot u$ with $u \in R^\times$, then
$c \in \mathrm{im}(z \mapsto z^p - \alpha^{p-1} z) \iff u^{-p} c \in \mathrm{im}(w \mapsto w^p - \alpha_0^{p-1} w)$. -/
theorem as_unit_rescale_iff {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    {α₀ α : R} (u : Rˣ) (hα : α = α₀ * (u : R)) (c : R) :
    (∃ z : R, z ^ p - α ^ (p - 1) * z = c) ↔
    (∃ w : R, w ^ p - α₀ ^ (p - 1) * w = ((u⁻¹ : Rˣ) : R) ^ p * c) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z * ((u⁻¹ : Rˣ) : R), ?_⟩
    rw [mul_pow]
    have hterm : α₀ ^ (p - 1) * (z * ((u⁻¹ : Rˣ) : R)) = α ^ (p - 1) * z * ((u⁻¹ : Rˣ) : R) ^ p := by
      rw [hα, mul_pow]
      have hpow : ((u⁻¹ : Rˣ) : R) ^ p = ((u⁻¹ : Rˣ) : R) ^ (p - 1) * ((u⁻¹ : Rˣ) : R) := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      rw [hpow]
      calc α₀ ^ (p - 1) * (z * ((u⁻¹ : Rˣ) : R))
          = α₀ ^ (p - 1) * ((u : R) * ((u⁻¹ : Rˣ) : R)) ^ (p - 1) * z * ((u⁻¹ : Rˣ) : R) := by
              rw [Units.mul_inv, one_pow, mul_one]; ring
        _ = α₀ ^ (p - 1) * (u : R) ^ (p - 1) * z * (((u⁻¹ : Rˣ) : R) ^ (p - 1) * ((u⁻¹ : Rˣ) : R)) := by
              rw [mul_pow]; ring
    rw [hterm, ← sub_mul, hz, mul_comm]
  · rintro ⟨w, hw⟩
    refine ⟨w * (u : R), ?_⟩
    rw [mul_pow, hα, mul_pow]
    have hterm : α₀ ^ (p - 1) * (u : R) ^ (p - 1) * (w * (u : R)) =
        α₀ ^ (p - 1) * w * (u : R) ^ p := by
      have hpow : (u : R) ^ p = (u : R) ^ (p - 1) * (u : R) := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      rw [hpow]; ring
    rw [hterm, ← sub_mul, hw]
    calc ((u⁻¹ : Rˣ) : R) ^ p * c * (u : R) ^ p
        = (((u⁻¹ : Rˣ) : R) * (u : R)) ^ p * c := by rw [mul_pow]; ring
      _ = c := by rw [Units.inv_mul, one_pow, one_mul]

/-- Valuation bound for powers in `R1Quot p`: `R1ValGe p r x → R1ValGe p (k * r) (x ^ k)`. -/
theorem r1ValGe_pow (p : ℕ) [Fact p.Prime] {r : ℚ} {x : R1Quot p}
    (hx : R1ValGe p r x) (k : ℕ) : R1ValGe p ((k : ℚ) * r) (x ^ k) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact r1ValGe_zero_all p 1
  | succ k ih =>
    rw [pow_succ]
    have h := r1ValGe_mul p ih hx
    have heq : (k : ℚ) * r + r = ((k + 1 : ℕ) : ℚ) * r := by push_cast; ring
    rwa [heq] at h

/-- Frobenius-power valuation reflection in `R1Quot p`:
if `R1ValGe p (p * r) (x ^ p)` with `r ≤ 1 / p`, then `R1ValGe p r x`! -/
theorem r1ValGe_of_pow_prime_valGe (p : ℕ) [Fact p.Prime] {r : ℚ} {x : R1Quot p}
    (hr : r ≤ 1 / (p : ℚ)) (hxp : R1ValGe p ((p : ℚ) * r) (x ^ p)) :
    R1ValGe p r x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro q hq1 hqr
  have hpq_lt : (p : ℚ) * q < (p : ℚ) * r := mul_lt_mul_of_pos_left hqr hp_pos
  have hpq_lt1 : (p : ℚ) * q < 1 := by
    have hpr_le1 : (p : ℚ) * r ≤ 1 := by
      calc (p : ℚ) * r ≤ (p : ℚ) * (1 / (p : ℚ)) := mul_le_mul_of_nonneg_left hr hp_pos.le
        _ = 1 := mul_one_div_cancel hp_pos.ne'
    linarith
  have h0 := hxp ((p : ℚ) * q) hpq_lt1 hpq_lt
  rcases Quotient.exists_rep x with ⟨fx, hfx⟩
  have hfx_in : InR1 p fx.1 := fx.2
  have hx_mk : x = mkR1 p fx.1 hfx_in := hfx.symm
  rw [hx_mk] at h0 ⊢
  rw [← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime p fx.1 ((p : ℚ) * q),
    mul_div_cancel_left₀ q hp_pos.ne'] at h0
  rwa [r1Coeff_mkR1]

/-- Exact annihilation criterion in `R1Quot p`:
if `HasLeadingVal p γ hγ1 d`, then `d * w = 0 ↔ R1ValGe p (1 - γ) w`! -/
theorem r1_mul_eq_zero_iff_valGe_of_leadingVal (p : ℕ) [Fact p.Prime] {γ : ℚ} {hγ1 : γ < 1}
    {d : R1Quot p} (hd : HasLeadingVal p γ hγ1 d) (w : R1Quot p) :
    d * w = 0 ↔ R1ValGe p (1 - γ) w := by
  constructor
  · intro hdw
    by_contra hnot
    have hw_ne : w ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p _)
    obtain ⟨b, hb1, _, _, hblead⟩ := exists_leadingVal_of_ne_zero p hw_ne
    have hb_lt : b < 1 - γ := by
      by_contra hge
      exact hnot fun q _ hq => hblead.2 q (lt_of_lt_of_le hq (not_lt.mp hge))
    have hsum_lt1 : γ + b < 1 := by linarith
    obtain ⟨gd, hgd⟩ := Quotient.exists_rep d
    obtain ⟨gw, hgw⟩ := Quotient.exists_rep w
    have hgd_in : InR1 p gd.1 := gd.2
    have hgw_in : InR1 p gw.1 := gw.2
    have hd_mk : d = mkR1 p gd.1 hgd_in := hgd.symm
    have hw_mk : w = mkR1 p gw.1 hgw_in := hgw.symm
    have hgd_ne : gd.1.coeff γ ≠ 0 := by have h := hd.1; rwa [hd_mk, r1Coeff_mkR1] at h
    have hgw_ne : gw.1.coeff b ≠ 0 := by have h := hblead.1; rwa [hw_mk, r1Coeff_mkR1] at h
    have hgd_min : ∀ q < γ, gd.1.coeff q = 0 := fun q hq => by
      have h := hd.2 q hq; rwa [hd_mk, r1Coeff_mkR1] at h
    have hgw_min : ∀ q < b, gw.1.coeff q = 0 := fun q hq => by
      have h := hblead.2 q hq; rwa [hw_mk, r1Coeff_mkR1] at h
    have hc := congrArg (r1Coeff p (γ + b) hsum_lt1) hdw
    rw [hd_mk, hw_mk, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_zero, HahnSeries.coeff_mul] at hc
    have hmem : (γ, b) ∈ Finset.antidiagonal gd.1.isPWO_support gw.1.isPWO_support (γ + b) := by
      rw [Finset.mem_antidiagonal]
      exact ⟨(HahnSeries.mem_support _ _).mpr hgd_ne, (HahnSeries.mem_support _ _).mpr hgw_ne, rfl⟩
    rw [Finset.sum_eq_single (γ, b)] at hc
    · exact mul_ne_zero hgd_ne hgw_ne hc
    · intro t ht hne; rw [Finset.mem_antidiagonal] at ht
      by_cases h1 : t.1 < γ
      · rw [hgd_min t.1 h1, zero_mul]
      · by_cases h2 : t.2 < b
        · rw [hgw_min t.2 h2, mul_zero]
        · exfalso; apply hne; ext <;> linarith [ht.2.2]
    · intro hnotm; exact absurd hmem hnotm
  · intro hw
    have hd_ge : R1ValGe p γ d := fun q _ hq => hd.2 q hq
    have hmul := r1ValGe_mul p hd_ge hw
    have h1 : γ + (1 - γ) = 1 := by ring
    rw [h1] at hmul
    exact (r1ValGe_one_iff_eq_zero p).mp hmul

/-- Helper: leading coefficient of a product of two elements with leading valuations `a, b` (`a + b < 1`). -/
theorem r1Coeff_mul_leading (p : ℕ) [Fact p.Prime] {a b : ℚ} {ha1 : a < 1} {hb1 : b < 1}
    (hab1 : a + b < 1) {x y : R1Quot p}
    (hx : R1ValGe p a x) (hy : R1ValGe p b y) :
    r1Coeff p (a + b) hab1 (x * y) = r1Coeff p a ha1 x * r1Coeff p b hb1 y := by
  obtain ⟨fx, hfx⟩ := Quotient.exists_rep x
  obtain ⟨fy, hfy⟩ := Quotient.exists_rep y
  have hfx_in : InR1 p fx.1 := fx.2
  have hfy_in : InR1 p fy.1 := fy.2
  have hx_mk : x = mkR1 p fx.1 hfx_in := hfx.symm
  have hy_mk : y = mkR1 p fy.1 hfy_in := hfy.symm
  rw [hx_mk, hy_mk, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, r1Coeff_mkR1, HahnSeries.coeff_mul]
  by_cases hzero : fx.1.coeff a = 0 ∨ fy.1.coeff b = 0
  · have hrhs : fx.1.coeff a * fy.1.coeff b = 0 := by
      rcases hzero with h | h <;> simp [h]
    rw [hrhs]
    apply Finset.sum_eq_zero; intro t ht
    rw [Finset.mem_antidiagonal] at ht
    by_cases h1 : t.1 < a
    · have h0 := hx t.1 (lt_trans h1 ha1) h1
      rw [hx_mk, r1Coeff_mkR1] at h0; rw [h0, zero_mul]
    · by_cases h2 : t.2 < b
      · have h0 := hy t.2 (lt_trans h2 hb1) h2
        rw [hy_mk, r1Coeff_mkR1] at h0; rw [h0, mul_zero]
      · have he1 : t.1 = a := by linarith [ht.2.2]
        have he2 : t.2 = b := by linarith [ht.2.2]
        rw [he1, he2, hrhs]
  · push Not at hzero
    have hmem : (a, b) ∈ Finset.antidiagonal fx.1.isPWO_support fy.1.isPWO_support (a + b) := by
      rw [Finset.mem_antidiagonal]
      exact ⟨(HahnSeries.mem_support _ _).mpr hzero.1, (HahnSeries.mem_support _ _).mpr hzero.2, rfl⟩
    rw [Finset.sum_eq_single (a, b)]
    · intro t ht hne; rw [Finset.mem_antidiagonal] at ht
      by_cases h1 : t.1 < a
      · have h0 := hx t.1 (lt_trans h1 ha1) h1
        rw [hx_mk, r1Coeff_mkR1] at h0; rw [h0, zero_mul]
      · by_cases h2 : t.2 < b
        · have h0 := hy t.2 (lt_trans h2 hb1) h2
          rw [hy_mk, r1Coeff_mkR1] at h0; rw [h0, mul_zero]
        · exfalso; apply hne; ext <;> linarith [ht.2.2]
    · intro hnot; exact absurd hmem hnot

/-- Constant-term multiplicativity in `R1Quot p`: `r1Coeff p 0 (x * y) = r1Coeff p 0 x * r1Coeff p 0 y`. -/
theorem r1Coeff_zero_mul (p : ℕ) [Fact p.Prime] (x y : R1Quot p) :
    r1Coeff p 0 one_pos (x * y) = r1Coeff p 0 one_pos x * r1Coeff p 0 one_pos y := by
  simpa using r1Coeff_mul_leading p (a := 0) (b := 0) (ha1 := one_pos) (hb1 := one_pos)
    (by norm_num) (r1ValGe_zero_all p x) (r1ValGe_zero_all p y)

theorem r1Coeff_zero_pow (p : ℕ) [Fact p.Prime] (x : R1Quot p) (n : ℕ) :
    r1Coeff p 0 one_pos (x ^ n) = (r1Coeff p 0 one_pos x) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1
    rw [r1Coeff_mkR1]; simp
  | succ n ih =>
    rw [pow_succ, pow_succ, r1Coeff_zero_mul, ih]

/-- **All-Prime Fermat Leading-Term Theorem for `IsInvPElem p`:**
For EVERY prime $p \ge 2$ and EVERY $\alpha \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$,
$\alpha^{p-1}$ has leading valuation $\frac{p-1}{p}$ with leading coefficient **identically $1 \in \mathbb{F}_p$**
(since $u(0)^{p-1} = 1$ in $\mathbb{F}_p^\times$)! -/
theorem invPElem_R1_pow_pred_leadingVal (p : ℕ) [Fact p.Prime] {α : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) :
    let q := ((p : ℚ) - 1) / (p : ℚ)
    have hq1 : q < 1 := by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      rw [div_lt_one hp_pos]; linarith
    R1ValGe p q (α ^ (p - 1)) ∧ r1Coeff p q hq1 (α ^ (p - 1)) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p hα
  have hα_eq : α ^ (p - 1) = betaR1 p * (u : R1Quot p) ^ (p - 1) := by
    rw [hu, mul_pow]
    change (tInvPR1 p) ^ (p - 1) * (u : R1Quot p) ^ (p - 1) = _
    rw [tInvPR1_pow_pred_eq_betaR1]
  have hq_eq : ((p : ℚ) - 1) / (p : ℚ) = 1 - 1 / (p : ℚ) := by field_simp [hp_pos.ne']
  have hβ_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ)) (betaR1 p) := fun r _ hr => by
    unfold betaR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right]
    rw [hq_eq] at hr; exact hr.ne
  have hq1 : ((p : ℚ) - 1) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
  refine ⟨?_, ?_⟩
  · rw [hα_eq]
    simpa [add_zero] using r1ValGe_mul p hβ_ge (r1ValGe_zero_all p ((u : R1Quot p) ^ (p - 1)))
  · rw [hα_eq]
    have hmul := r1Coeff_mul_leading p (a := ((p : ℚ) - 1) / (p : ℚ)) (b := 0)
      (ha1 := hq1) (hb1 := one_pos) (by linarith) hβ_ge (r1ValGe_zero_all p ((u : R1Quot p) ^ (p - 1)))
    have hβc : r1Coeff p (((p : ℚ) - 1) / (p : ℚ)) hq1 (betaR1 p) = 1 := by
      unfold betaR1; rw [r1Coeff_mkR1, tQ, hq_eq, HahnSeries.coeff_single_same]
    have hu0_ne : r1Coeff p 0 one_pos (u : R1Quot p) ≠ 0 := by
      intro h0
      have h1 : r1Coeff p 0 one_pos ((u : R1Quot p) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) = 1 := by
        rw [Units.mul_inv]; change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1
        rw [r1Coeff_mkR1]; simp
      rw [r1Coeff_zero_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hfermat : (r1Coeff p 0 one_pos (u : R1Quot p)) ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one hu0_ne
    simpa [add_zero, hβc, r1Coeff_zero_pow, hfermat] using hmul

/-- **Automatic Valuation-Gap Lower Bound ($\gamma > \frac{p-1}{p}$):**
For EVERY prime $p \ge 2$ and ANY $\alpha_1, \alpha_2 \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$
with $\alpha_1^{p-1} \neq \alpha_2^{p-1}$, the leading valuation $\gamma$ of $\alpha_1^{p-1} - \alpha_2^{p-1}$
AUTOMATICALLY satisfies $\frac{p-1}{p} < \gamma < 1$! -/
theorem invPElem_R1_pow_pred_sub_leadingVal_gt (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : R1Quot p}
    (hα₁ : IsInvPElem p (R1Quot p) α₁) (hα₂ : IsInvPElem p (R1Quot p) α₂)
    (hne : α₁ ^ (p - 1) ≠ α₂ ^ (p - 1)) :
    ∃ (γ : ℚ) (hγ1 : γ < 1),
      ((p : ℚ) - 1) / (p : ℚ) < γ ∧ HasLeadingVal p γ hγ1 (α₁ ^ (p - 1) - α₂ ^ (p - 1)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsub_ne : α₁ ^ (p - 1) - α₂ ^ (p - 1) ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨γ, hγ1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero p hsub_ne
  obtain ⟨hge1, hc1⟩ := invPElem_R1_pow_pred_leadingVal p hα₁
  obtain ⟨hge2, hc2⟩ := invPElem_R1_pow_pred_leadingVal p hα₂
  have hq1 : ((p : ℚ) - 1) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
  have hsub_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ)) (α₁ ^ (p - 1) - α₂ ^ (p - 1)) :=
    r1ValGe_sub p hge1 hge2
  have hγ_ge : ((p : ℚ) - 1) / (p : ℚ) ≤ γ := by
    by_contra hlt
    exact hlead.1 (hsub_ge γ hγ1 (not_le.mp hlt))
  have hγ_ne : γ ≠ ((p : ℚ) - 1) / (p : ℚ) := by
    intro heq
    have h0 : r1Coeff p (((p : ℚ) - 1) / (p : ℚ)) hq1 (α₁ ^ (p - 1) - α₂ ^ (p - 1)) = 0 := by
      rw [r1Coeff_sub, hc1, hc2, sub_self]
    have hne0 := hlead.1
    subst heq
    exact hne0 h0
  exact ⟨γ, hγ1, lt_of_le_of_ne hγ_ge hγ_ne.symm, hlead⟩

/-- **Canonical Inverse-$p$-th-Power Scale in `R1Quot p` (`invPPowScaleR1`):**
For $\alpha = t^{1/p} u \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$, returns the unit $u^{-p} \in (\mathrm{R1Quot}\,p)^\times$,
representing the exact image of $\alpha^{-p} \bmod \mathcal{O}_L$ under $t^{-1}\mathcal{O}_L / \mathcal{O}_L \xrightarrow{\cdot t} \mathrm{R1Quot}\,p$! -/
def invPPowScaleR1 (p : ℕ) [Fact p.Prime] (α : R1Quot p)
    (hα : IsInvPElem p (R1Quot p) α) : (R1Quot p)ˣ :=
  (Classical.choose (isInvPElem_R1_exists_unit p hα))⁻¹ ^ p

/-- **Uniqueness of `invPPowScaleR1`:** for ANY unit $u \in (\mathrm{R1Quot}\,p)^\times$ with
$\alpha = t^{1/p} \cdot u$, we have `invPPowScaleR1 p α hα = u⁻¹ ^ p` (100% independent of choice of $u$!). -/
theorem invPPowScaleR1_unique (p : ℕ) [Fact p.Prime] {α : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) (u : (R1Quot p)ˣ) (hu : α = tInvPR1 p * (u : R1Quot p)) :
    invPPowScaleR1 p α hα = u⁻¹ ^ p := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  set u₀ : (R1Quot p)ˣ := Classical.choose (isInvPElem_R1_exists_unit p hα)
  have hu₀ : α = tInvPR1 p * (u₀ : R1Quot p) := Classical.choose_spec (isInvPElem_R1_exists_unit p hα)
  have hdiff : tInvPR1 p * ((u₀ : R1Quot p) - (u : R1Quot p)) = 0 := by
    rw [mul_sub, ← hu₀, ← hu, sub_self]
  have hval : R1ValGe p (1 - 1 / (p : ℚ) ^ 1) ((u₀ : R1Quot p) - (u : R1Quot p)) :=
    (r1_mul_eq_zero_iff_valGe_of_leadingVal p (tInvPR1_leadingVal p) _).mp hdiff
  have hpow_ge : R1ValGe p ((p : ℚ) * (1 - 1 / (p : ℚ) ^ 1)) (((u₀ : R1Quot p) - (u : R1Quot p)) ^ p) :=
    r1ValGe_pow p hval p
  have hge1 : (1 : ℚ) ≤ (p : ℚ) * (1 - 1 / (p : ℚ) ^ 1) := by
    have heq : (p : ℚ) * (1 - 1 / (p : ℚ) ^ 1) = (p : ℚ) - 1 := by
      rw [pow_one]; field_simp [hp_pos.ne']
    linarith
  have hpow0 : ((u₀ : R1Quot p) - (u : R1Quot p)) ^ p = 0 :=
    (r1ValGe_one_iff_eq_zero p).mp (r1ValGe_mono p hge1 hpow_ge)
  rw [sub_pow_char] at hpow0
  have hu_pow_eq : (u₀ : R1Quot p) ^ p = (u : R1Quot p) ^ p := sub_eq_zero.mp hpow0
  have hu_units_eq : u₀ ^ p = u ^ p := Units.ext (by simpa using hu_pow_eq)
  change u₀⁻¹ ^ p = u⁻¹ ^ p
  rw [inv_pow, inv_pow, hu_units_eq]

/-- Exact equivalence between `InHR1 p α c` and `InH p (invPPowScaleR1 * c)`. -/
theorem inHR1_iff_inH_mul_invPPowScale (p : ℕ) [Fact p.Prime] {α : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) (c : R1Quot p) :
    InHR1 p α c ↔ InH p ((invPPowScaleR1 p α hα : R1Quot p) * c) := by
  set u : (R1Quot p)ˣ := Classical.choose (isInvPElem_R1_exists_unit p hα)
  have hu : α = tInvPR1 p * (u : R1Quot p) := Classical.choose_spec (isInvPElem_R1_exists_unit p hα)
  have hsc : (invPPowScaleR1 p α hα : R1Quot p) = ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p := by
    rw [invPPowScaleR1_unique p hα u hu]; simp
  rw [hsc, ← inHR1_tInvPR1_iff_inH]
  exact as_unit_rescale_iff p u hu c

/-- `asExtEmbed p` preserves `IsInvPElem p (R1Quot p)`. -/
theorem asExtEmbed_isInvPElem (p : ℕ) [Fact p.Prime] {α : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) :
    IsInvPElem p (R1Quot p) (asExtEmbed p α) := by
  refine ⟨fun h0 => hα.1 (asExtEmbed_injective p (by rw [h0, map_zero])),
    by rw [← map_pow, hα.2.1, map_zero], fun y hy => ?_⟩
  -- Since `α = tInvPR1 p * u`, `asExtEmbed p α = tInvPR1 p * unit`, so `tInvPR1 p ∣ asExtEmbed p α` and vice versa!
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p hα
  have hP1_unit : IsUnit (pascalPN p 1 1) := pascalPN_isUnit p 1 1
  have hcancel : asExtEmbed p (tInvPR1 p) * pascalPN p 1 1 = tInvPR1 p :=
    asExtIter_invPow_mul_pascalPN p 1 1
  have hy_dvd : tInvPR1 p ∣ y := (tInvPR1_isInvPElem p).2.2 y hy
  obtain ⟨q, rfl⟩ := hy_dvd
  refine ⟨pascalPN p 1 1 * asExtEmbed p ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) * q, ?_⟩
  rw [hu, map_mul]
  symm
  calc asExtEmbed p (tInvPR1 p) * asExtEmbed p (u : R1Quot p) *
        (pascalPN p 1 1 * asExtEmbed p ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) * q)
      = (asExtEmbed p (tInvPR1 p) * pascalPN p 1 1) *
          asExtEmbed p ((u : R1Quot p) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * q := by
            rw [map_mul]; ring
    _ = tInvPR1 p * q := by rw [hcancel, Units.mul_inv, map_one, mul_one]

/-- Exact transformation law of `invPPowScaleR1` under `asExtEmbed p`:
`invPPowScaleR1 (asExtEmbed p α) = (pascalPN p 1 1)^p * asExtEmbed p (invPPowScaleR1 α)`! -/
theorem invPPowScaleR1_asExtEmbed (p : ℕ) [Fact p.Prime] {α : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) :
    (invPPowScaleR1 p (asExtEmbed p α) (asExtEmbed_isInvPElem p hα) : R1Quot p) =
      (pascalPN p 1 1) ^ p * asExtEmbed p (invPPowScaleR1 p α hα : R1Quot p) := by
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p hα
  have hP1_unit : IsUnit (pascalPN p 1 1) := pascalPN_isUnit p 1 1
  let v_unit : (R1Quot p)ˣ := (u⁻¹.isUnit.map (asExtEmbed p)).unit * hP1_unit.unit
  let u1 : (R1Quot p)ˣ := v_unit⁻¹
  have hcancel : asExtEmbed p (tInvPR1 p) * pascalPN p 1 1 = tInvPR1 p :=
    asExtIter_invPow_mul_pascalPN p 1 1
  have hu1_eq : asExtEmbed p α = tInvPR1 p * (u1 : R1Quot p) := by
    have hprod : asExtEmbed p α * (v_unit : R1Quot p) = tInvPR1 p := by
      rw [hu, map_mul]
      change asExtEmbed p (tInvPR1 p) * asExtEmbed p (u : R1Quot p) *
          (asExtEmbed p ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) * pascalPN p 1 1) = tInvPR1 p
      calc asExtEmbed p (tInvPR1 p) * asExtEmbed p (u : R1Quot p) *
            (asExtEmbed p ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) * pascalPN p 1 1)
          = (asExtEmbed p (tInvPR1 p) * pascalPN p 1 1) *
              asExtEmbed p ((u : R1Quot p) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) := by
                rw [map_mul]; ring
        _ = tInvPR1 p := by rw [hcancel, Units.mul_inv, map_one, mul_one]
    calc asExtEmbed p α
        = asExtEmbed p α * ((v_unit : R1Quot p) * (u1 : R1Quot p)) := by
            dsimp only [u1]; rw [Units.mul_inv, mul_one]
      _ = (asExtEmbed p α * (v_unit : R1Quot p)) * (u1 : R1Quot p) := by ring
      _ = tInvPR1 p * (u1 : R1Quot p) := by rw [hprod]
  rw [invPPowScaleR1_unique p (asExtEmbed_isInvPElem p hα) u1 hu1_eq,
    invPPowScaleR1_unique p hα u hu]
  dsimp only [u1]; rw [inv_inv]
  change ((v_unit : R1Quot p)) ^ p = (pascalPN p 1 1) ^ p * asExtEmbed p (((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p)
  change (asExtEmbed p ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) * pascalPN p 1 1) ^ p = _
  rw [mul_pow, map_pow, mul_comm]

/-- **Exact Preservation of Mod-$\mathcal{O}_L$ Linear Dependence under `asExtEmbed p` (All Primes $p \ge 2$):**
Because `asExtEmbed p` multiplies every `invPPowScaleR1` by the SINGLE common unit `(pascalPN p 1 1)^p`,
any $\mathbb{F}_p$-linear combination of $\{\alpha_i^{-p} \bmod \mathcal{O}_L\}$ vanishes after
`asExtEmbed p` IF AND ONLY IF it already vanished before! -/
theorem asExtEmbed_preserves_invPPowScale_linDep_iff (p : ℕ) [Fact p.Prime] {k : ℕ}
    (α : Fin k → R1Quot p) (hα : ∀ i, IsInvPElem p (R1Quot p) (α i))
    (lam : Fin k → ZMod p) :
    (∑ i : Fin k, mkScalar p (lam i) *
      (invPPowScaleR1 p (asExtEmbed p (α i)) (asExtEmbed_isInvPElem p (hα i)) : R1Quot p)) = 0 ↔
    (∑ i : Fin k, mkScalar p (lam i) * (invPPowScaleR1 p (α i) (hα i) : R1Quot p)) = 0 := by
  have hP1p_unit : IsUnit ((pascalPN p 1 1) ^ p) := (pascalPN_isUnit p 1 1).pow p
  have hsc_emb : ∀ c : ZMod p, asExtEmbed p (mkScalar p c) = mkScalar p c := fun c => by
    have hnat : ∀ m : ℕ, (m : R1Quot p) = mkScalar p (m : ZMod p) := fun m => by
      induction m with
      | zero => simp [mkScalar_zero]
      | succ m ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
    have h1 : mkScalar p c = ((c.val : ℕ) : R1Quot p) := by rw [hnat, ZMod.natCast_zmod_val]
    rw [h1, map_natCast]
  have hfac :
      (∑ i : Fin k, mkScalar p (lam i) *
        (invPPowScaleR1 p (asExtEmbed p (α i)) (asExtEmbed_isInvPElem p (hα i)) : R1Quot p)) =
      (pascalPN p 1 1) ^ p * asExtEmbed p
        (∑ i : Fin k, mkScalar p (lam i) * (invPPowScaleR1 p (α i) (hα i) : R1Quot p)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [invPPowScaleR1_asExtEmbed p (hα i), map_mul, hsc_emb]; ring
  rw [hfac, hP1p_unit.mul_right_eq_zero]
  exact ⟨fun h => asExtEmbed_injective p (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

theorem asExtEmbed_preserves_invPPowScale_fpLinIndep_iff (p : ℕ) [Fact p.Prime] {k : ℕ}
    (α : Fin k → R1Quot p) (hα : ∀ i, IsInvPElem p (R1Quot p) (α i)) :
    FpLinIndep p (fun i => (invPPowScaleR1 p (asExtEmbed p (α i)) (asExtEmbed_isInvPElem p (hα i)) : R1Quot p)) ↔
    FpLinIndep p (fun i => (invPPowScaleR1 p (α i) (hα i) : R1Quot p)) := by
  unfold FpLinIndep
  constructor <;> intro h lam hsum
  · exact h lam ((asExtEmbed_preserves_invPPowScale_linDep_iff p α hα lam).mpr hsum)
  · exact h lam ((asExtEmbed_preserves_invPPowScale_linDep_iff p α hα lam).mp hsum)

/-- Iterated `asExtIter p K` preserves `IsInvPElem p (R1Quot p)`. -/
theorem asExtIter_isInvPElem (p : ℕ) [Fact p.Prime] (K : ℕ) {α : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) :
    IsInvPElem p (R1Quot p) (asExtIter p K α) := by
  induction K with
  | zero => exact hα
  | succ K ih => rw [asExtIter_succ]; exact asExtEmbed_isInvPElem p ih

theorem asExtIter_preserves_invPPowScale_linDep_iff (p : ℕ) [Fact p.Prime] {k : ℕ} (K : ℕ)
    (α : Fin k → R1Quot p) (hα : ∀ i, IsInvPElem p (R1Quot p) (α i))
    (lam : Fin k → ZMod p) :
    (∑ i : Fin k, mkScalar p (lam i) *
      (invPPowScaleR1 p (asExtIter p K (α i)) (asExtIter_isInvPElem p K (hα i)) : R1Quot p)) = 0 ↔
    (∑ i : Fin k, mkScalar p (lam i) * (invPPowScaleR1 p (α i) (hα i) : R1Quot p)) = 0 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hstep := asExtEmbed_preserves_invPPowScale_linDep_iff p
      (fun i => asExtIter p K (α i)) (fun i => asExtIter_isInvPElem p K (hα i)) lam
    exact hstep.trans ih

/-- Stage-`K` pullback of `IsInvPElem p (RCrit p)` to `IsInvPElem p (R1Quot p)`. -/
theorem isInvPElem_R1_of_toRCrit (p K : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : IsInvPElem p (RCrit p) (toRCrit p K a)) :
    IsInvPElem p (R1Quot p) a := by
  refine ⟨fun h0 => ha.1 (by rw [h0, map_zero]),
    toRCrit_injective p K (by rw [map_pow, ha.2.1, map_zero]), fun y hy => ?_⟩
  exact (toRCrit_preserves_dvd p K a y).mp
    (ha.2.2 (toRCrit p K y) (by rw [← map_pow, hy, map_zero]))

/-- Stage-`K` pushforward of `IsInvPElem p (R1Quot p)` to `IsInvPElem p (RCrit p)`. -/
theorem isInvPElem_toRCrit_of_R1 (p K : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) :
    IsInvPElem p (RCrit p) (toRCrit p K a) := by
  refine ⟨fun h0 => ha.1 (toRCrit_injective p K (by rw [h0, map_zero])),
    by rw [← map_pow, ha.2.1, map_zero], fun y hy => ?_⟩
  obtain ⟨m, b, rfl⟩ := exists_toRCrit p y
  let M := max K m
  have haM : toRCrit p K a = toRCrit p M (asExtIter p (M - K) a) := by
    change mkRCrit p K a = mkRCrit p M (asExtIter p (M - K) a)
    rw [mkRCrit_eq_iff]; exact ⟨M, le_max_left K m, le_rfl, by simp [asExtIter_zero]⟩
  have hbM : toRCrit p m b = toRCrit p M (asExtIter p (M - m) b) := by
    change mkRCrit p m b = mkRCrit p M (asExtIter p (M - m) b)
    rw [mkRCrit_eq_iff]; exact ⟨M, le_max_right K m, le_rfl, by simp [asExtIter_zero]⟩
  rw [haM, hbM, toRCrit_preserves_dvd]
  have hb_pow : (asExtIter p (M - m) b) ^ p = 0 :=
    toRCrit_injective p M (by rw [map_pow, ← hbM, hy, map_zero])
  exact (asExtIter_isInvPElem p (M - K) ha).2.2 _ hb_pow

/-- `tRCrit p 1 = toRCrit p 0 (t^{1/p})` is a canonical `IsInvPElem p` element of `RCrit p`. -/
theorem tRCrit_one_isInvPElem (p : ℕ) [Fact p.Prime] :
    IsInvPElem p (RCrit p) (tRCrit p 1) :=
  isInvPElem_toRCrit_of_R1 p 0 (tInvPR1_isInvPElem p)

/-- Any two `IsInvPElem p (RCrit p)` elements differ by a unit factor in `(RCrit p)ˣ`! -/
theorem isInvPElem_RCrit_exists_unit_ratio (p : ℕ) [Fact p.Prime] {α₀ α : RCrit p}
    (hα₀ : IsInvPElem p (RCrit p) α₀) (hα : IsInvPElem p (RCrit p) α) :
    ∃ u : (RCrit p)ˣ, α = α₀ * (u : RCrit p) := by
  obtain ⟨n₀, a₀, rfl⟩ := exists_toRCrit p α₀
  obtain ⟨n₁, a₁, rfl⟩ := exists_toRCrit p α
  let K := max n₀ n₁
  let b₀ : R1Quot p := asExtIter p (K - n₀) a₀
  let b₁ : R1Quot p := asExtIter p (K - n₁) a₁
  have h0 : toRCrit p n₀ a₀ = toRCrit p K b₀ := by
    change mkRCrit p n₀ a₀ = mkRCrit p K b₀
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left n₀ n₁, le_rfl, by simp [asExtIter_zero, b₀]⟩
  have h1 : toRCrit p n₁ a₁ = toRCrit p K b₁ := by
    change mkRCrit p n₁ a₁ = mkRCrit p K b₁
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right n₀ n₁, le_rfl, by simp [asExtIter_zero, b₁]⟩
  rw [h0] at hα₀ ⊢; rw [h1] at hα ⊢
  obtain ⟨u₀, hu₀⟩ := isInvPElem_R1_exists_unit p (isInvPElem_R1_of_toRCrit p K hα₀)
  obtain ⟨u₁, hu₁⟩ := isInvPElem_R1_exists_unit p (isInvPElem_R1_of_toRCrit p K hα)
  let r : (R1Quot p)ˣ := u₀⁻¹ * u₁
  have hb : b₁ = b₀ * (r : R1Quot p) := by
    rw [hu₀, hu₁]; dsimp only [r]; simp only [Units.val_mul]
    calc tInvPR1 p * (u₁ : R1Quot p)
        = tInvPR1 p * ((u₀ : R1Quot p) * ((u₀⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * (u₁ : R1Quot p) := by
            rw [Units.mul_inv, mul_one]
      _ = tInvPR1 p * (u₀ : R1Quot p) * (((u₀⁻¹ : (R1Quot p)ˣ) : R1Quot p) * (u₁ : R1Quot p)) := by ring
  refine ⟨Units.map (toRCrit p K).toMonoidHom r, ?_⟩
  change toRCrit p K b₁ = toRCrit p K b₀ * toRCrit p K (r : R1Quot p)
  rw [← map_mul, hb]

/-- Pure-ring canonical inverse-$p$-th-power ratio `u⁻¹ ^ p ∈ (RCrit p)ˣ` between two `IsInvPElem p (RCrit p)` elements! -/
def invPRatioInvPowRCrit (p : ℕ) [Fact p.Prime] (α₀ : RCrit p) (hα₀ : IsInvPElem p (RCrit p) α₀)
    (α : RCrit p) (hα : IsInvPElem p (RCrit p) α) : (RCrit p)ˣ :=
  (Classical.choose (isInvPElem_RCrit_exists_unit_ratio p hα₀ hα))⁻¹ ^ p

/-- Uniqueness of `invPRatioInvPowRCrit`: for ANY unit $u \in (\mathrm{RCrit}\,p)^\times$ with
$\alpha = \alpha_0 \cdot u$, we have `invPRatioInvPowRCrit p α₀ hα₀ α hα = u⁻¹ ^ p`. -/
theorem invPRatioInvPowRCrit_unique (p : ℕ) [Fact p.Prime] {α₀ α : RCrit p}
    (hα₀ : IsInvPElem p (RCrit p) α₀) (hα : IsInvPElem p (RCrit p) α)
    (u : (RCrit p)ˣ) (hu : α = α₀ * (u : RCrit p)) :
    invPRatioInvPowRCrit p α₀ hα₀ α hα = u⁻¹ ^ p := by
  set u₀ : (RCrit p)ˣ := Classical.choose (isInvPElem_RCrit_exists_unit_ratio p hα₀ hα)
  have hu₀ : α = α₀ * (u₀ : RCrit p) := Classical.choose_spec (isInvPElem_RCrit_exists_unit_ratio p hα₀ hα)
  have hdiff : α₀ * ((u₀ : RCrit p) - (u : RCrit p)) = 0 := by rw [mul_sub, ← hu₀, ← hu, sub_self]
  -- Lift to a common stage `K` to deduce `(u₀ - u) ^ p = 0`!
  obtain ⟨n₀, a₀, ha₀⟩ := exists_toRCrit p α₀
  obtain ⟨n₁, d₁, hd₁⟩ := exists_toRCrit p ((u₀ : RCrit p) - (u : RCrit p))
  let K := max n₀ n₁
  let b₀ : R1Quot p := asExtIter p (K - n₀) a₀
  let e₁ : R1Quot p := asExtIter p (K - n₁) d₁
  have h0 : α₀ = toRCrit p K b₀ := by
    rw [← ha₀]; change mkRCrit p n₀ a₀ = mkRCrit p K b₀
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left n₀ n₁, le_rfl, by simp [asExtIter_zero, b₀]⟩
  have h1 : (u₀ : RCrit p) - (u : RCrit p) = toRCrit p K e₁ := by
    rw [← hd₁]; change mkRCrit p n₁ d₁ = mkRCrit p K e₁
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right n₀ n₁, le_rfl, by simp [asExtIter_zero, e₁]⟩
  rw [h0] at hα₀
  have hprod0 : b₀ * e₁ = 0 := toRCrit_injective p K (by rw [map_mul, ← h0, ← h1, hdiff, map_zero])
  obtain ⟨v₀, hv₀⟩ := isInvPElem_R1_exists_unit p (isInvPElem_R1_of_toRCrit p K hα₀)
  have ht_kill : tInvPR1 p * e₁ = 0 := by
    have hmul := congrArg (· * ((v₀⁻¹ : (R1Quot p)ˣ) : R1Quot p)) hprod0
    rw [zero_mul, hv₀] at hmul
    calc tInvPR1 p * e₁
        = tInvPR1 p * ((v₀ : R1Quot p) * ((v₀⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * e₁ := by
            rw [Units.mul_inv, mul_one]
      _ = tInvPR1 p * (v₀ : R1Quot p) * e₁ * ((v₀⁻¹ : (R1Quot p)ˣ) : R1Quot p) := by ring
      _ = 0 := hmul
  have he_val : R1ValGe p (1 - 1 / (p : ℚ) ^ 1) e₁ :=
    (r1_mul_eq_zero_iff_valGe_of_leadingVal p (tInvPR1_leadingVal p) e₁).mp ht_kill
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hge1 : (1 : ℚ) ≤ (p : ℚ) * (1 - 1 / (p : ℚ) ^ 1) := by
    have heq : (p : ℚ) * (1 - 1 / (p : ℚ) ^ 1) = (p : ℚ) - 1 := by
      rw [pow_one]; field_simp [hp_pos.ne']
    linarith
  have he_p : e₁ ^ p = 0 := (r1ValGe_one_iff_eq_zero p).mp (r1ValGe_mono p hge1 (r1ValGe_pow p he_val p))
  have hpow0 : ((u₀ : RCrit p) - (u : RCrit p)) ^ p = 0 := by rw [h1, ← map_pow, he_p, map_zero]
  rw [rcrit_sub_pow_prime] at hpow0
  have hu_pow : u₀ ^ p = u ^ p := Units.ext (by simpa using sub_eq_zero.mp hpow0)
  change u₀⁻¹ ^ p = u⁻¹ ^ p
  rw [inv_pow, inv_pow, hu_pow]

theorem inHRCrit_iff_mul_ratio (p : ℕ) [Fact p.Prime] {α₀ α : RCrit p}
    (hα₀ : IsInvPElem p (RCrit p) α₀) (hα : IsInvPElem p (RCrit p) α) (c : RCrit p) :
    InHRCrit p α c ↔ InHRCrit p α₀ ((invPRatioInvPowRCrit p α₀ hα₀ α hα : RCrit p) * c) := by
  set u : (RCrit p)ˣ := Classical.choose (isInvPElem_RCrit_exists_unit_ratio p hα₀ hα)
  have hu : α = α₀ * (u : RCrit p) := Classical.choose_spec (isInvPElem_RCrit_exists_unit_ratio p hα₀ hα)
  have hsc : (invPRatioInvPowRCrit p α₀ hα₀ α hα : RCrit p) = ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ p := by
    rw [invPRatioInvPowRCrit_unique p hα₀ hα u hu]; simp
  rw [hsc]
  exact as_unit_rescale_iff p u hu c

/-- Exact stage-`K` compatibility: for `α_i = toRCrit p K (a_i)` and ANY reference `α₀ ∈ IsInvPElem p (RCrit p)`,
$\mathbb{F}_p$-linear dependence of `invPRatioInvPowRCrit p α₀ (α i)` in `RCrit p` is 100% EQUIVALENT
to $\mathbb{F}_p$-linear dependence of `invPPowScaleR1 p (a i)` in `R1Quot p`! -/
theorem invPRatioInvPowRCrit_toRCrit_linDep_iff (p K : ℕ) [Fact p.Prime] {k : ℕ}
    (α₀ : RCrit p) (hα₀ : IsInvPElem p (RCrit p) α₀)
    (a : Fin k → R1Quot p) (ha : ∀ i, IsInvPElem p (R1Quot p) (a i))
    (lam : Fin k → ZMod p) :
    (∑ i : Fin k, ((lam i).val : RCrit p) *
      (invPRatioInvPowRCrit p α₀ hα₀ (toRCrit p K (a i)) (isInvPElem_toRCrit_of_R1 p K (ha i)) : RCrit p)) = 0 ↔
    (∑ i : Fin k, mkScalar p (lam i) * (invPPowScaleR1 p (a i) (ha i) : R1Quot p)) = 0 := by
  -- Express `invPRatioInvPowRCrit p α₀` via `t_K := toRCrit p K (tInvPR1 p)`!
  let tK : RCrit p := toRCrit p K (tInvPR1 p)
  have htK : IsInvPElem p (RCrit p) tK := isInvPElem_toRCrit_of_R1 p K (tInvPR1_isInvPElem p)
  obtain ⟨r₀, hr₀⟩ := isInvPElem_RCrit_exists_unit_ratio p hα₀ htK
  have hsc_toRCrit : ∀ c : ZMod p, ((c.val : ℕ) : RCrit p) = toRCrit p K (mkScalar p c) := fun c => by
    have hnat : ∀ m : ℕ, (m : R1Quot p) = mkScalar p (m : ZMod p) := fun m => by
      induction m with
      | zero => simp [mkScalar_zero]
      | succ m ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
    rw [← map_natCast (toRCrit p K), hnat, ZMod.natCast_zmod_val]
  have hterm : ∀ i : Fin k,
      (invPRatioInvPowRCrit p α₀ hα₀ (toRCrit p K (a i)) (isInvPElem_toRCrit_of_R1 p K (ha i)) : RCrit p) =
      ((r₀⁻¹ ^ p : (RCrit p)ˣ) : RCrit p) * toRCrit p K (invPPowScaleR1 p (a i) (ha i) : R1Quot p) := by
    intro i
    obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p (ha i)
    let uC : (RCrit p)ˣ := Units.map (toRCrit p K).toMonoidHom u
    have hai : toRCrit p K (a i) = α₀ * ((r₀ * uC : (RCrit p)ˣ) : RCrit p) := by
      simp only [Units.val_mul]
      rw [← mul_assoc, ← hr₀]
      change toRCrit p K (a i) = toRCrit p K (tInvPR1 p) * toRCrit p K (u : R1Quot p)
      rw [← map_mul, hu]; rfl
    rw [invPRatioInvPowRCrit_unique p hα₀ (isInvPElem_toRCrit_of_R1 p K (ha i)) (r₀ * uC) hai,
      invPPowScaleR1_unique p (ha i) u hu]
    rw [mul_inv_rev, mul_pow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, uC, map_pow]
    change (toRCrit p K ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) ^ p * ((r₀⁻¹ : (RCrit p)ˣ) : RCrit p) ^ p =
      ((r₀⁻¹ : (RCrit p)ˣ) : RCrit p) ^ p * (toRCrit p K ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) ^ p
    ring
  have hfac :
      (∑ i : Fin k, ((lam i).val : RCrit p) *
        (invPRatioInvPowRCrit p α₀ hα₀ (toRCrit p K (a i)) (isInvPElem_toRCrit_of_R1 p K (ha i)) : RCrit p)) =
      ((r₀⁻¹ ^ p : (RCrit p)ˣ) : RCrit p) *
        toRCrit p K (∑ i : Fin k, mkScalar p (lam i) * (invPPowScaleR1 p (a i) (ha i) : R1Quot p)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i, hsc_toRCrit, map_mul]; ring
  rw [hfac, (r₀⁻¹ ^ p).isUnit.mul_right_eq_zero]
  exact ⟨fun h => toRCrit_injective p K (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

end SharedInvPInfra

/-! ## Section 2 (Target 1): All-Prime Same-Variable Two-Operator Collapse (`R1Quot p` & `RCrit p`) -/

section SameVarTwoOpCollapse

/-- **Core Valuation-Dominance Equivalence (All Primes $p \ge 2$):**
For ANY prime $p \ge 2$, ANY $\alpha_1 \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$,
ANY $\gamma \in (\frac{p-1}{p}, 1)$, and ANY $w \in \mathrm{R1Quot}\,p$:
because $p(1 - \gamma) < \frac{p-1}{p} + (1 - \gamma)$, the Frobenius term $w^p$ strictly dominates
$\alpha_1^{p-1} w$ at valuation $1 - \gamma$, yielding:
$$\mathrm{R1ValGe}\,p\,(p(1 - \gamma))\,(w^p - \alpha_1^{p-1} w) \iff \mathrm{R1ValGe}\,p\,(1 - \gamma)\,w.$$ -/
theorem R1_twoOp_valGe_of_asOp_valGe (p : ℕ) [Fact p.Prime] {α₁ : R1Quot p}
    (hα₁ : IsInvPElem p (R1Quot p) α₁) {γ : ℚ}
    (hγ_lo : ((p : ℚ) - 1) / (p : ℚ) < γ) (_hγ_hi : γ < 1) (w : R1Quot p) :
    R1ValGe p ((p : ℚ) * (1 - γ)) (w ^ p - α₁ ^ (p - 1) * w) ↔ R1ValGe p (1 - γ) w := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    linarith
  have h1mγ_lt : 1 - γ < 1 / (p : ℚ) := by
    have h1 : ((p : ℚ) - 1) / (p : ℚ) = 1 - 1 / (p : ℚ) := by field_simp [hp_pos.ne']
    linarith
  have hp1mγ_lt1 : (p : ℚ) * (1 - γ) < 1 := by
    have h := mul_lt_mul_of_pos_left h1mγ_lt hp_pos
    rwa [mul_one_div_cancel hp_pos.ne'] at h
  have hα₁_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ)) (α₁ ^ (p - 1)) :=
    (invPElem_R1_pow_pred_leadingVal p hα₁).1
  constructor
  · intro hge
    by_contra hnot
    have hw_ne : w ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p _)
    obtain ⟨q, hq1, _, _, hqlead⟩ := exists_leadingVal_of_ne_zero p hw_ne
    have hq_lt : q < 1 - γ := by
      by_contra hge_q
      exact hnot fun r _ hr => hqlead.2 r (lt_of_lt_of_le hr (not_lt.mp hge_q))
    have hpq_lt : (p : ℚ) * q < (p : ℚ) * (1 - γ) := mul_lt_mul_of_pos_left hq_lt hp_pos
    have hpq_lt1 : (p : ℚ) * q < 1 := lt_trans hpq_lt hp1mγ_lt1
    -- Key inequality: `p * q < (p - 1) / p + q` since `q < 1 - γ < 1 / p`!
    have hdom : (p : ℚ) * q < ((p : ℚ) - 1) / (p : ℚ) + q := by
      have hq_inv : q < 1 / (p : ℚ) := lt_trans hq_lt h1mγ_lt
      have hdiff : (((p : ℚ) - 1) / (p : ℚ) + q) - (p : ℚ) * q =
          ((p : ℚ) - 1) * (1 / (p : ℚ) - q) := by field_simp [hp_pos.ne']; ring
      have hpos : 0 < ((p : ℚ) - 1) * (1 / (p : ℚ) - q) := mul_pos hpm1_pos (by linarith)
      linarith
    have hw_ge : R1ValGe p q w := fun r _ hr => hqlead.2 r hr
    have hlin_zero : r1Coeff p ((p : ℚ) * q) hpq_lt1 (α₁ ^ (p - 1) * w) = 0 :=
      r1ValGe_mul p hα₁_ge hw_ge ((p : ℚ) * q) hpq_lt1 hdom
    have hsub_zero : r1Coeff p ((p : ℚ) * q) hpq_lt1 (w ^ p - α₁ ^ (p - 1) * w) = 0 :=
      hge ((p : ℚ) * q) hpq_lt1 hpq_lt
    rw [r1Coeff_sub, hlin_zero, sub_zero] at hsub_zero
    obtain ⟨fw, hfw⟩ := Quotient.exists_rep w
    have hfw_in : InR1 p fw.1 := fw.2
    have hw_mk : w = mkR1 p fw.1 hfw_in := hfw.symm
    rw [hw_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime p fw.1 ((p : ℚ) * q),
      mul_div_cancel_left₀ q hp_pos.ne'] at hsub_zero
    exact hqlead.1 (by rwa [hw_mk, r1Coeff_mkR1])
  · intro hw
    have hwp : R1ValGe p ((p : ℚ) * (1 - γ)) (w ^ p) := r1ValGe_pow p hw p
    have hlin_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ) + (1 - γ)) (α₁ ^ (p - 1) * w) :=
      r1ValGe_mul p hα₁_ge hw
    have hdom : (p : ℚ) * (1 - γ) ≤ ((p : ℚ) - 1) / (p : ℚ) + (1 - γ) := by
      have hdiff : (((p : ℚ) - 1) / (p : ℚ) + (1 - γ)) - (p : ℚ) * (1 - γ) =
          ((p : ℚ) - 1) * (1 / (p : ℚ) - (1 - γ)) := by field_simp [hp_pos.ne']; ring
      have hpos : 0 < ((p : ℚ) - 1) * (1 / (p : ℚ) - (1 - γ)) := mul_pos hpm1_pos (by linarith)
      linarith
    exact r1ValGe_sub p hwp (r1ValGe_mono p hdom hlin_ge)

/-- **TARGET 1 — HEADLINE THEOREM 1A (All-Prime Same-Variable Two-Operator Collapse in `R1Quot p`, Valuation Form):**
For EVERY prime $p \ge 2$, ANY $\alpha_1, \alpha_2 \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$
with leading valuation $\gamma := v(\alpha_1^{p-1} - \alpha_2^{p-1}) \in (\frac{p-1}{p}, 1)$, and ANY $c_1, c_2 \in \mathrm{R1Quot}\,p$:
$$\bigl(\exists z,\; z^p - \alpha_1^{p-1} z = c_1 \land z^p - \alpha_2^{p-1} z = c_2\bigr)$$
is **100% EQUIVALENT** to the single-operator condition:
$$\bigl(\exists z_0,\; (\alpha_1^{p-1} - \alpha_2^{p-1}) z_0 = c_2 - c_1 \land \mathrm{R1ValGe}\,p\,(p(1-\gamma))\,(c_1 - z_0^p + \alpha_1^{p-1} z_0)\bigr) \land \mathrm{InHR1}\,p\,\alpha_1\,c_1.$$ -/
theorem R1_sameVar_twoOp_collapse_val (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : R1Quot p}
    (hα₁ : IsInvPElem p (R1Quot p) α₁) (hα₂ : IsInvPElem p (R1Quot p) α₂)
    {γ : ℚ} {hγ1 : γ < 1} (hγ_lead : HasLeadingVal p γ hγ1 (α₁ ^ (p - 1) - α₂ ^ (p - 1)))
    (c₁ c₂ : R1Quot p) :
    (∃ z : R1Quot p, z ^ p - α₁ ^ (p - 1) * z = c₁ ∧ z ^ p - α₂ ^ (p - 1) * z = c₂) ↔
    (∃ z₀ : R1Quot p, (α₁ ^ (p - 1) - α₂ ^ (p - 1)) * z₀ = c₂ - c₁ ∧
      R1ValGe p ((p : ℚ) * (1 - γ)) (c₁ - z₀ ^ p + α₁ ^ (p - 1) * z₀)) ∧
    InHR1 p α₁ c₁ := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hne : α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) := by
    intro heq
    have h0 : α₁ ^ (p - 1) - α₂ ^ (p - 1) = 0 := sub_eq_zero.mpr heq
    exact hγ_lead.1 (h0 ▸ r1Coeff_zero p γ hγ1)
  obtain ⟨γ', hγ'1, hγ'_lo, hγ'_lead⟩ := invPElem_R1_pow_pred_sub_leadingVal_gt p hα₁ hα₂ hne
  have hγ_eq : γ = γ' := leadingVal_unique p hγ_lead hγ'_lead
  have hγ_lo : ((p : ℚ) - 1) / (p : ℚ) < γ := hγ_eq ▸ hγ'_lo
  constructor
  · rintro ⟨z, hz₁, hz₂⟩
    refine ⟨⟨z, ?_, ?_⟩, ⟨z, hz₁⟩⟩
    · linear_combination hz₂ - hz₁
    · have hzero : c₁ - z ^ p + α₁ ^ (p - 1) * z = 0 := by linear_combination -hz₁
      rw [hzero]; exact r1ValGe_zero p _
  · rintro ⟨⟨z₀, hz₀_div, hz₀_val⟩, ⟨z₁, hz₁⟩⟩
    refine ⟨z₁, hz₁, ?_⟩
    set w : R1Quot p := z₁ - z₀
    have hw_as : w ^ p - α₁ ^ (p - 1) * w = c₁ - z₀ ^ p + α₁ ^ (p - 1) * z₀ := by
      dsimp only [w]; rw [sub_pow_char]; linear_combination hz₁
    have hw_val : R1ValGe p (1 - γ) w :=
      (R1_twoOp_valGe_of_asOp_valGe p hα₁ hγ_lo hγ1 w).mp (hw_as.symm ▸ hz₀_val)
    have hkill : (α₁ ^ (p - 1) - α₂ ^ (p - 1)) * w = 0 :=
      (r1_mul_eq_zero_iff_valGe_of_leadingVal p hγ_lead w).mpr hw_val
    have hmul : (α₁ ^ (p - 1) - α₂ ^ (p - 1)) * z₁ = c₂ - c₁ := by
      have hz1_eq : z₁ = z₀ + w := by dsimp only [w]; ring
      rw [hz1_eq, mul_add, hz₀_div, hkill, add_zero]
    linear_combination hz₁ + hmul

/-- Exact $z_0$-independence form of Theorem 1A: given ANY particular solution $z_0$ to
$(\alpha_1^{p-1} - \alpha_2^{p-1}) z_0 = c_2 - c_1$, the two-operator system reduces directly to
`R1ValGe p (p * (1 - γ)) (c₁ - z₀^p + α₁^(p-1)*z₀) ∧ InHR1 p α₁ c₁`! -/
theorem R1_sameVar_twoOp_collapse_of_sol (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : R1Quot p}
    (hα₁ : IsInvPElem p (R1Quot p) α₁) (hα₂ : IsInvPElem p (R1Quot p) α₂)
    {γ : ℚ} {hγ1 : γ < 1} (hγ_lead : HasLeadingVal p γ hγ1 (α₁ ^ (p - 1) - α₂ ^ (p - 1)))
    {c₁ c₂ z₀ : R1Quot p} (hz₀ : (α₁ ^ (p - 1) - α₂ ^ (p - 1)) * z₀ = c₂ - c₁) :
    (∃ z : R1Quot p, z ^ p - α₁ ^ (p - 1) * z = c₁ ∧ z ^ p - α₂ ^ (p - 1) * z = c₂) ↔
    R1ValGe p ((p : ℚ) * (1 - γ)) (c₁ - z₀ ^ p + α₁ ^ (p - 1) * z₀) ∧ InHR1 p α₁ c₁ := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  rw [R1_sameVar_twoOp_collapse_val p hα₁ hα₂ hγ_lead c₁ c₂]
  have hne : α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) := fun heq =>
    hγ_lead.1 ((sub_eq_zero.mpr heq) ▸ r1Coeff_zero p γ hγ1)
  obtain ⟨γ', _, hγ'_lo, hγ'_lead⟩ := invPElem_R1_pow_pred_sub_leadingVal_gt p hα₁ hα₂ hne
  have hγ_lo : ((p : ℚ) - 1) / (p : ℚ) < γ := (leadingVal_unique p hγ_lead hγ'_lead) ▸ hγ'_lo
  constructor
  · rintro ⟨⟨z₀', hz₀'_div, hz₀'_val⟩, hH⟩
    refine ⟨?_, hH⟩
    have hkill : (α₁ ^ (p - 1) - α₂ ^ (p - 1)) * (z₀' - z₀) = 0 := by
      rw [mul_sub, hz₀'_div, hz₀, sub_self]
    have hd_val : R1ValGe p (1 - γ) (z₀' - z₀) :=
      (r1_mul_eq_zero_iff_valGe_of_leadingVal p hγ_lead _).mp hkill
    have hdiff_val : R1ValGe p ((p : ℚ) * (1 - γ)) ((z₀' - z₀) ^ p - α₁ ^ (p - 1) * (z₀' - z₀)) :=
      (R1_twoOp_valGe_of_asOp_valGe p hα₁ hγ_lo hγ1 (z₀' - z₀)).mpr hd_val
    have hrew : c₁ - z₀ ^ p + α₁ ^ (p - 1) * z₀ =
        (c₁ - z₀' ^ p + α₁ ^ (p - 1) * z₀') + ((z₀' - z₀) ^ p - α₁ ^ (p - 1) * (z₀' - z₀)) := by
      rw [sub_pow_char]; ring
    rw [hrew]
    exact r1ValGe_add p hz₀'_val hdiff_val
  · rintro ⟨hval, hH⟩
    exact ⟨⟨z₀, hz₀, hval⟩, hH⟩

/-- **TARGET 1 — HEADLINE THEOREM 1B (Pure-Ring Intrinsic All-Prime Same-Variable 2-Op Collapse in `R1Quot p`, Zero Case Split!):**
For EVERY prime $p \ge 2$ and ANY $\alpha_1, \alpha_2 \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$
(covering BOTH $\alpha_1^{p-1} \neq \alpha_2^{p-1}$ AND $\alpha_1^{p-1} = \alpha_2^{p-1}$ simultaneously!):
$$\bigl(\exists z,\; z^p - \alpha_1^{p-1} z = c_1 \land z^p - \alpha_2^{p-1} z = c_2\bigr)$$
$$\iff \bigl(\exists z_0 w_0,\; \Delta z_0 = c_2 - c_1 \land \Delta w_0 = 0 \land w_0^p \mid (c_1 - z_0^p + \alpha_1^{p-1} z_0)\bigr) \land \mathrm{InHR1}\,p\,\alpha_1\,c_1$$
where $\Delta := \alpha_1^{p-1} - \alpha_2^{p-1}$. -/
theorem R1_sameVar_twoOp_collapse_pureRing (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : R1Quot p}
    (hα₁ : IsInvPElem p (R1Quot p) α₁) (hα₂ : IsInvPElem p (R1Quot p) α₂)
    (c₁ c₂ : R1Quot p) :
    let Δ := α₁ ^ (p - 1) - α₂ ^ (p - 1)
    (∃ z : R1Quot p, z ^ p - α₁ ^ (p - 1) * z = c₁ ∧ z ^ p - α₂ ^ (p - 1) * z = c₂) ↔
    (∃ z₀ w₀ : R1Quot p, Δ * z₀ = c₂ - c₁ ∧ Δ * w₀ = 0 ∧
      w₀ ^ p ∣ (c₁ - z₀ ^ p + α₁ ^ (p - 1) * z₀)) ∧
    InHR1 p α₁ c₁ := by
  dsimp only
  set Δ : R1Quot p := α₁ ^ (p - 1) - α₂ ^ (p - 1)
  constructor
  · rintro ⟨z, hz₁, hz₂⟩
    refine ⟨⟨z, 0, ?_, mul_zero Δ, ?_⟩, ⟨z, hz₁⟩⟩
    · dsimp only [Δ]; linear_combination hz₂ - hz₁
    · have h0 : c₁ - z ^ p + α₁ ^ (p - 1) * z = 0 := by linear_combination -hz₁
      rw [h0]; exact dvd_zero _
  · rintro ⟨⟨z₀, w₀, hz₀_div, hw₀_ann, hw₀_dvd⟩, hH⟩
    by_cases hΔ : Δ = 0
    · have hc : c₂ = c₁ := by
        rw [hΔ, zero_mul] at hz₀_div
        exact eq_of_sub_eq_zero hz₀_div.symm
      have hα_eq : α₁ ^ (p - 1) = α₂ ^ (p - 1) := sub_eq_zero.mp hΔ
      rcases hH with ⟨z, hz⟩
      exact ⟨z, hz, by rw [← hα_eq, hc, hz]⟩
    · obtain ⟨γ, hγ1, _, _, hγ_lead⟩ := exists_leadingVal_of_ne_zero p hΔ
      have hw₀_val : R1ValGe p (1 - γ) w₀ :=
        (r1_mul_eq_zero_iff_valGe_of_leadingVal p hγ_lead w₀).mp hw₀_ann
      have hw₀p_val : R1ValGe p ((p : ℚ) * (1 - γ)) (w₀ ^ p) := r1ValGe_pow p hw₀_val p
      rcases hw₀_dvd with ⟨q, hq⟩
      have hr_val : R1ValGe p ((p : ℚ) * (1 - γ)) (c₁ - z₀ ^ p + α₁ ^ (p - 1) * z₀) := by
        rw [hq]; simpa [add_zero] using r1ValGe_mul p hw₀p_val (r1ValGe_zero_all p q)
      exact (R1_sameVar_twoOp_collapse_val p hα₁ hα₂ hγ_lead c₁ c₂).mpr ⟨⟨z₀, hz₀_div, hr_val⟩, hH⟩

/-- **TARGET 1 — HEADLINE THEOREM 1C (All-Prime Same-Variable Two-Operator Collapse in `RCrit p`!):**
Lifts Theorem 1B unconditionally to the perfected non-APF critical tower ring `RCrit p` for EVERY
prime $p \ge 2$ and ANY $\alpha_1, \alpha_2 \in \mathrm{IsInvPElem}\,p\,(\mathrm{RCrit}\,p)$! -/
theorem RCrit_sameVar_twoOp_collapse_pureRing (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : RCrit p}
    (hα₁ : IsInvPElem p (RCrit p) α₁) (hα₂ : IsInvPElem p (RCrit p) α₂)
    (c₁ c₂ : RCrit p) :
    let Δ := α₁ ^ (p - 1) - α₂ ^ (p - 1)
    (∃ z : RCrit p, z ^ p - α₁ ^ (p - 1) * z = c₁ ∧ z ^ p - α₂ ^ (p - 1) * z = c₂) ↔
    (∃ z₀ w₀ : RCrit p, Δ * z₀ = c₂ - c₁ ∧ Δ * w₀ = 0 ∧
      w₀ ^ p ∣ (c₁ - z₀ ^ p + α₁ ^ (p - 1) * z₀)) ∧
    InHRCrit p α₁ c₁ := by
  dsimp only
  set Δ : RCrit p := α₁ ^ (p - 1) - α₂ ^ (p - 1)
  constructor
  · rintro ⟨z, hz₁, hz₂⟩
    refine ⟨⟨z, 0, ?_, mul_zero Δ, ?_⟩, ⟨z, hz₁⟩⟩
    · dsimp only [Δ]; linear_combination hz₂ - hz₁
    · have h0 : c₁ - z ^ p + α₁ ^ (p - 1) * z = 0 := by linear_combination -hz₁
      rw [h0]; exact dvd_zero _
  · rintro ⟨⟨z₀, w₀, hz₀_div, hw₀_ann, ⟨q, hq⟩⟩, ⟨z₁, hz₁⟩⟩
    -- Lift all 8 elements `α₁, α₂, c₁, c₂, z₀, w₀, q, z₁` to a common stage `K` in `R1Quot p`!
    obtain ⟨n1, a1, ha1⟩ := exists_toRCrit p α₁
    obtain ⟨n2, a2, ha2⟩ := exists_toRCrit p α₂
    obtain ⟨nc1, xc1, hxc1⟩ := exists_toRCrit p c₁
    obtain ⟨nc2, xc2, hxc2⟩ := exists_toRCrit p c₂
    obtain ⟨nz0, xz0, hxz0⟩ := exists_toRCrit p z₀
    obtain ⟨nw0, xw0, hxw0⟩ := exists_toRCrit p w₀
    obtain ⟨nq, xq, hxq⟩ := exists_toRCrit p q
    obtain ⟨nz1, xz1, hxz1⟩ := exists_toRCrit p z₁
    let K := max (max (max n1 n2) (max nc1 nc2)) (max (max nz0 nw0) (max nq nz1))
    have hlift : ∀ {n : ℕ} (hle : n ≤ K) (r : R1Quot p),
        toRCrit p n r = toRCrit p K (asExtIter p (K - n) r) := fun {n} hle r => by
      change mkRCrit p n r = mkRCrit p K (asExtIter p (K - n) r)
      rw [mkRCrit_eq_iff]; exact ⟨K, hle, le_rfl, by simp [asExtIter_zero]⟩
    let α₁K := asExtIter p (K - n1) a1
    let α₂K := asExtIter p (K - n2) a2
    let c₁K := asExtIter p (K - nc1) xc1
    let c₂K := asExtIter p (K - nc2) xc2
    let z₀K := asExtIter p (K - nz0) xz0
    let w₀K := asExtIter p (K - nw0) xw0
    let qK := asExtIter p (K - nq) xq
    let z₁K := asExtIter p (K - nz1) xz1
    have hα₁K : α₁ = toRCrit p K α₁K := by rw [← ha1]; exact hlift (by omega) a1
    have hα₂K : α₂ = toRCrit p K α₂K := by rw [← ha2]; exact hlift (by omega) a2
    have hc₁K : c₁ = toRCrit p K c₁K := by rw [← hxc1]; exact hlift (by omega) xc1
    have hc₂K : c₂ = toRCrit p K c₂K := by rw [← hxc2]; exact hlift (by omega) xc2
    have hz₀K : z₀ = toRCrit p K z₀K := by rw [← hxz0]; exact hlift (by omega) xz0
    have hw₀K : w₀ = toRCrit p K w₀K := by rw [← hxw0]; exact hlift (by omega) xw0
    have hqK : q = toRCrit p K qK := by rw [← hxq]; exact hlift (by omega) xq
    have hz₁K : z₁ = toRCrit p K z₁K := by rw [← hxz1]; exact hlift (by omega) xz1
    have hα₁K_inv : IsInvPElem p (R1Quot p) α₁K := isInvPElem_R1_of_toRCrit p K (hα₁K ▸ hα₁)
    have hα₂K_inv : IsInvPElem p (R1Quot p) α₂K := isInvPElem_R1_of_toRCrit p K (hα₂K ▸ hα₂)
    have hdivK : (α₁K ^ (p - 1) - α₂K ^ (p - 1)) * z₀K = c₂K - c₁K :=
      toRCrit_injective p K (by
        simp only [map_mul, map_sub, map_pow, ← hα₁K, ← hα₂K, ← hz₀K, ← hc₁K, ← hc₂K]
        exact hz₀_div)
    have hannK : (α₁K ^ (p - 1) - α₂K ^ (p - 1)) * w₀K = 0 :=
      toRCrit_injective p K (by
        simp only [map_mul, map_sub, map_pow, map_zero, ← hα₁K, ← hα₂K, ← hw₀K]
        exact hw₀_ann)
    have hdvdK : w₀K ^ p ∣ (c₁K - z₀K ^ p + α₁K ^ (p - 1) * z₀K) :=
      ⟨qK, toRCrit_injective p K (by
        simp only [map_add, map_sub, map_mul, map_pow, ← hα₁K, ← hc₁K, ← hz₀K, ← hw₀K, ← hqK]
        exact hq)⟩
    have hHK : InHR1 p α₁K c₁K :=
      ⟨z₁K, toRCrit_injective p K (by
        simp only [map_sub, map_mul, map_pow, ← hα₁K, ← hc₁K, ← hz₁K]
        exact hz₁)⟩
    obtain ⟨zK, hzK1, hzK2⟩ :=
      (R1_sameVar_twoOp_collapse_pureRing p hα₁K_inv hα₂K_inv c₁K c₂K).mpr
        ⟨⟨z₀K, w₀K, hdivK, hannK, hdvdK⟩, hHK⟩
    refine ⟨toRCrit p K zK, ?_, ?_⟩
    · rw [hα₁K, hc₁K, ← map_pow, ← map_pow, ← map_mul, ← map_sub, hzK1]
    · rw [hα₂K, hc₂K, ← map_pow, ← map_pow, ← map_mul, ← map_sub, hzK2]

end SameVarTwoOpCollapse

/-! ## Section 3 (Target 2): All-Prime Arbitrary-$k$ Multi-Operator CRT & Multi-Operator Linear QE Collapse -/

section MultiOpCRTAndLinearQE

private theorem mkScalar_sum_w10 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (g : ι → ZMod p) :
    mkScalar p (∑ i ∈ s, g i) = ∑ i ∈ s, mkScalar p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mkScalar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mkScalar_add, ih]

private theorem mkScalar_sub_w10 {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    mkScalar p (a - b) = mkScalar p a - mkScalar p b := by
  apply eq_sub_of_add_eq
  rw [← mkScalar_add, sub_add_cancel]

private theorem mkScalar_neg_w10 {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    mkScalar p (-a) = -mkScalar p a := by
  simpa [mkScalar_zero] using mkScalar_sub_w10 (p := p) 0 a

/-- Canonical multi-operator quotient homomorphism `R1Quot p →+ ∀ i : Fin k, R1Quot p ⧸ HSubgroupR1 p (α i)`. -/
def multiOpQuotHomR1 (p : ℕ) [Fact p.Prime] {k : ℕ} (α : Fin k → R1Quot p) :
    R1Quot p →+ (∀ i : Fin k, R1Quot p ⧸ HSubgroupR1 p (α i)) where
  toFun x i := (x : R1Quot p ⧸ HSubgroupR1 p (α i))
  map_zero' := by ext i; rfl
  map_add' x y := by ext i; rfl

/-- Canonical multi-operator quotient homomorphism `RCrit p →+ ∀ i : Fin k, RCrit p ⧸ HSubgroupRCrit p (α i)`. -/
def multiOpQuotHomRCrit (p : ℕ) [Fact p.Prime] {k : ℕ} (α : Fin k → RCrit p) :
    RCrit p →+ (∀ i : Fin k, RCrit p ⧸ HSubgroupRCrit p (α i)) where
  toFun x i := (x : RCrit p ⧸ HSubgroupRCrit p (α i))
  map_zero' := by ext i; rfl
  map_add' x y := by ext i; rfl

/-- **TARGET 2 — HEADLINE THEOREM 2A (All-Prime Arbitrary-$k$ Multi-Operator CRT in `R1Quot p`):**
Via ultrametric Gaussian elimination over $\mathbb{F}_p$ (`R1_fp_echelon_basis`) on
$\{t \cdot \alpha_i^{-p}\} \subset R_1 \cong t^{-1}\mathcal{O}_L/\mathcal{O}_L$ followed by
disjoint valuation-band back-substitution (`R1_echelon_surj_kfold`), for EVERY prime $p \ge 2$,
EVERY $k \in \mathbb{N}$, and ANY $\alpha_1, \dots, \alpha_k \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$
whose inverse $p$-th powers are $\mathbb{F}_p$-linearly independent mod $\mathcal{O}_L$,
every simultaneous coset target $(c_1, \dots, c_k)$ is realized by a single $x \in \mathrm{R1Quot}\,p$! -/
theorem R1_multiOp_CRT (p : ℕ) [Fact p.Prime] {k : ℕ}
    (α : Fin k → R1Quot p) (hα : ∀ i, IsInvPElem p (R1Quot p) (α i))
    (hlin : FpLinIndep p (fun i => (invPPowScaleR1 p (α i) (hα i) : R1Quot p)))
    (c : Fin k → R1Quot p) :
    ∃ x : R1Quot p, ∀ i : Fin k, InHR1 p (α i) (x - c i) := by
  let v : Fin k → R1Quot p := fun i => (invPPowScaleR1 p (α i) (hα i) : R1Quot p)
  -- Step 1: Ultrametric Gaussian elimination over `𝔽_p` yielding strictly increasing leading valuations!
  obtain ⟨a, ha1, e, A, B, hmono, he_lead, he_eq, hv_eq⟩ := R1_fp_echelon_basis p k v hlin
  -- Step 2: Disjoint valuation-band back-substitution on `(-1, 1 - a_i)`!
  let targets : Fin k → R1Quot p := fun j => ∑ l : Fin k, mkScalar p (A j l) * (v l * c l)
  obtain ⟨x, _, hx_H⟩ := R1_echelon_surj_kfold p k a ha1 hmono e he_lead (-1)
    (fun i => by linarith [ha1 i]) targets
  -- Step 3: Invert `B * A = I` via `hlin` and pull back to each `α_i`!
  have hBA : ∀ i l : Fin k, (∑ j : Fin k, B i j * A j l) = if l = i then 1 else 0 := by
    intro i
    have hzero : (∑ l : Fin k, mkScalar p ((∑ j : Fin k, B i j * A j l) - if l = i then 1 else 0) * v l) = 0 := by
      have h1 : (∑ l : Fin k, mkScalar p (∑ j : Fin k, B i j * A j l) * v l) = v i := by
        conv_rhs => rw [hv_eq i]
        simp_rw [he_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mkScalar_sum_w10, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [mkScalar_mul, mul_assoc]
      have h2 : (∑ l : Fin k, mkScalar p (if l = i then 1 else 0) * v l) = v i := by
        rw [Finset.sum_eq_single i]
        · simp [mkScalar_one]
        · intro l _ hli; simp [hli, mkScalar_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      simp_rw [mkScalar_sub_w10, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
    intro l
    exact sub_eq_zero.mp (hlin _ hzero l)
  refine ⟨x, fun i => ?_⟩
  rw [inHR1_iff_inH_mul_invPPowScale p (hα i)]
  have hcomb : v i * (x - c i) = ∑ j : Fin k, mkScalar p (B i j) * (e j * x - targets j) := by
    have h1 : v i * x = ∑ j : Fin k, mkScalar p (B i j) * (e j * x) := by
      conv_lhs => rw [hv_eq i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : v i * c i = ∑ j : Fin k, mkScalar p (B i j) * targets j := by
      dsimp only [targets]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · have h3 : (∑ j : Fin k, mkScalar p (B i j) * (mkScalar p (A j i) * (v i * c i))) =
            mkScalar p (∑ j : Fin k, B i j * A j i) * (v i * c i) := by
          rw [mkScalar_sum_w10, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [mkScalar_mul, mul_assoc]
        rw [h3, hBA i i, ite_eq_left rfl, mkScalar_one, one_mul]
      · intro l _ hli
        have h3 : (∑ j : Fin k, mkScalar p (B i j) * (mkScalar p (A j l) * (v l * c l))) =
            mkScalar p (∑ j : Fin k, B i j * A j l) * (v l * c l) := by
          rw [mkScalar_sum_w10, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [mkScalar_mul, mul_assoc]
        rw [h3, hBA i l, ite_eq_right hli, mkScalar_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  change InH p (v i * (x - c i))
  rw [hcomb]
  exact inH_sum p _ _ fun j _ => inH_smul p (B i j) (hx_H j)

/-- **Quotient-Product Surjectivity Form of Theorem 2A (`R1Quot p`):**
$R_1 \to \prod_{i=1}^k (R_1 / H_{\alpha_i})$ is 100% surjective whenever $\{\alpha_i^{-p}\}$ are
$\mathbb{F}_p$-linearly independent mod $\mathcal{O}_L$! -/
theorem R1_multiOp_CRT_surjective (p : ℕ) [Fact p.Prime] {k : ℕ}
    (α : Fin k → R1Quot p) (hα : ∀ i, IsInvPElem p (R1Quot p) (α i))
    (hlin : FpLinIndep p (fun i => (invPPowScaleR1 p (α i) (hα i) : R1Quot p))) :
    Function.Surjective (multiOpQuotHomR1 p α) := by
  intro q
  choose c hc using fun i : Fin k => QuotientAddGroup.mk'_surjective (HSubgroupR1 p (α i)) (q i)
  obtain ⟨x, hx⟩ := R1_multiOp_CRT p α hα hlin c
  refine ⟨x, funext fun i => ?_⟩
  rw [← hc i]
  change (x : R1Quot p ⧸ HSubgroupR1 p (α i)) = (c i : R1Quot p ⧸ HSubgroupR1 p (α i))
  rw [QuotientAddGroup.eq]
  have hneg := inHR1_neg p (hx i)
  have hrew : -(x - c i) = -x + c i := by abel
  rwa [hrew] at hneg

/-- **TARGET 2 — HEADLINE THEOREM 2B (Full All-Prime Multi-Operator Linear $\mathcal{L}_{\mathrm{wild}}$ QE in `R1Quot p`):**
For EVERY prime $p \ge 2$, ANY positive+negative multi-operator linear system
$\bigwedge_{i < k} H_{\alpha_i}(x_i w - c_i) \land \bigwedge_{j < m} \neg H_{\beta_j}(y_j w - d_j)$
with arbitrary `IsInvPElem p` operators $\alpha_i, \beta_j$ reduces 100% equivalently to the
quantifier-free $\mathbb{F}_p$-linear compatibility condition on $u_i^{-p} x_i$ and $v_j^{-p} y_j$! -/
theorem R1_multiOp_Lwild_linear_QE (p : ℕ) [Fact p.Prime] {k m : ℕ}
    (α : Fin k → R1Quot p) (hα : ∀ i, IsInvPElem p (R1Quot p) (α i))
    (β : Fin m → R1Quot p) (hβ : ∀ j, IsInvPElem p (R1Quot p) (β j))
    (x c : Fin k → R1Quot p) (y d : Fin m → R1Quot p) :
    let u : Fin k → R1Quot p := fun i => (invPPowScaleR1 p (α i) (hα i) : R1Quot p)
    let v : Fin m → R1Quot p := fun j => (invPPowScaleR1 p (β j) (hβ j) : R1Quot p)
    (∃ w : R1Quot p,
      (∀ i : Fin k, InHR1 p (α i) (x i * w - c i)) ∧
      (∀ j : Fin m, ¬ InHR1 p (β j) (y j * w - d j))) ↔
    (∀ lam : Fin k → ZMod p, (∑ i : Fin k, mkScalar p (lam i) * (u i * x i)) = 0 →
      InH p (∑ i : Fin k, mkScalar p (lam i) * (u i * c i))) ∧
    (∀ j : Fin m, ∀ lam : Fin k → ZMod p,
      v j * y j = ∑ i : Fin k, mkScalar p (lam i) * (u i * x i) →
      ¬ InH p (v j * d j - ∑ i : Fin k, mkScalar p (lam i) * (u i * c i))) := by
  dsimp only
  let u : Fin k → R1Quot p := fun i => (invPPowScaleR1 p (α i) (hα i) : R1Quot p)
  let v : Fin m → R1Quot p := fun j => (invPPowScaleR1 p (β j) (hβ j) : R1Quot p)
  have heq : (∃ w : R1Quot p,
      (∀ i : Fin k, InHR1 p (α i) (x i * w - c i)) ∧
      (∀ j : Fin m, ¬ InHR1 p (β j) (y j * w - d j))) ↔
      (∃ w : R1Quot p,
        (∀ i : Fin k, InH p ((u i * x i) * w - (u i * c i))) ∧
        (∀ j : Fin m, ¬ InH p ((v j * y j) * w - (v j * d j)))) := by
    constructor <;> rintro ⟨w, hp, hn⟩ <;> refine ⟨w, fun i => ?_, fun j => ?_⟩
    · have h := (inHR1_iff_inH_mul_invPPowScale p (hα i) _).mp (hp i)
      simpa [u, mul_sub, mul_assoc] using h
    · intro hbad; apply hn j
      rw [inHR1_iff_inH_mul_invPPowScale p (hβ j)]
      simpa [v, mul_sub, mul_assoc] using hbad
    · rw [inHR1_iff_inH_mul_invPPowScale p (hα i)]
      simpa [u, mul_sub, mul_assoc] using hp i
    · intro hbad; apply hn j
      have h := (inHR1_iff_inH_mul_invPPowScale p (hβ j) _).mp hbad
      simpa [v, mul_sub, mul_assoc] using h
  exact heq.trans (R1_Lwild_linear_QE_global p (fun i => u i * x i) (fun i => u i * c i)
    (fun j => v j * y j) (fun j => v j * d j))

/-- **Exact Simultaneous Coset Image Characterization for ARBITRARY (Possibly Dependent) Tuples in `R1Quot p`:**
For ANY $\alpha_1, \dots, \alpha_k \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$, a target tuple
$(c_1, \dots, c_k)$ lies in the image of $R_1 \to \prod_i (R_1 / H_{\alpha_i})$ IF AND ONLY IF
every $\mathbb{F}_p$-linear dependence mod $\mathcal{O}_L$ ($\sum \lambda_i u_i^{-p} = 0$) satisfies
$\sum \lambda_i u_i^{-p} c_i \in \mathrm{InH}\,p$! -/
theorem R1_multiOp_CRT_image_iff (p : ℕ) [Fact p.Prime] {k : ℕ}
    (α : Fin k → R1Quot p) (hα : ∀ i, IsInvPElem p (R1Quot p) (α i))
    (c : Fin k → R1Quot p) :
    (∃ x : R1Quot p, ∀ i : Fin k, InHR1 p (α i) (x - c i)) ↔
    ∀ lam : Fin k → ZMod p,
      (∑ i : Fin k, mkScalar p (lam i) * (invPPowScaleR1 p (α i) (hα i) : R1Quot p)) = 0 →
      InH p (∑ i : Fin k, mkScalar p (lam i) * ((invPPowScaleR1 p (α i) (hα i) : R1Quot p) * c i)) := by
  have hqe := R1_multiOp_Lwild_linear_QE p α hα (Fin.elim0 : Fin 0 → R1Quot p)
    (fun j => Fin.elim0 j) (fun _ => 1) c Fin.elim0 Fin.elim0
  simp only [one_mul, mul_one, IsEmpty.forall_iff, and_true] at hqe
  exact hqe

/-- **TARGET 2 — HEADLINE THEOREM 2C (Full All-Prime Multi-Operator Linear $\mathcal{L}_{\mathrm{wild}}$ QE in `RCrit p`!):**
For EVERY prime $p \ge 2$, ANY reference $\alpha_0 \in \mathrm{IsInvPElem}\,p\,(\mathrm{RCrit}\,p)$,
and ANY positive+negative multi-operator linear system
$\bigwedge_{i < k} H_{\alpha_i}(x_i w - c_i) \land \bigwedge_{j < m} \neg H_{\beta_j}(y_j w - d_j)$
in `RCrit p`, solvability reduces 100% equivalently to the IDENTICAL quantifier-free
$\mathbb{F}_p$-linear compatibility conditions as in `R1Quot p` — ruling out EVERY linear
multi-operator $(H_{\alpha_1}, \dots, H_{\alpha_k})$ / $(H_\alpha, H_{T(\alpha)})$ separator
between `RCrit p` and `R1Quot p`! -/
theorem RCrit_multiOp_Lwild_linear_QE (p : ℕ) [Fact p.Prime] {k m : ℕ}
    (α₀ : RCrit p) (hα₀ : IsInvPElem p (RCrit p) α₀)
    (α : Fin k → RCrit p) (hα : ∀ i, IsInvPElem p (RCrit p) (α i))
    (β : Fin m → RCrit p) (hβ : ∀ j, IsInvPElem p (RCrit p) (β j))
    (x c : Fin k → RCrit p) (y d : Fin m → RCrit p) :
    let u : Fin k → RCrit p := fun i => (invPRatioInvPowRCrit p α₀ hα₀ (α i) (hα i) : RCrit p)
    let v : Fin m → RCrit p := fun j => (invPRatioInvPowRCrit p α₀ hα₀ (β j) (hβ j) : RCrit p)
    (∃ w : RCrit p,
      (∀ i : Fin k, InHRCrit p (α i) (x i * w - c i)) ∧
      (∀ j : Fin m, ¬ InHRCrit p (β j) (y j * w - d j))) ↔
    (∀ lam : Fin k → ZMod p, (∑ i : Fin k, ((lam i).val : RCrit p) * (u i * x i)) = 0 →
      InHRCrit p α₀ (∑ i : Fin k, ((lam i).val : RCrit p) * (u i * c i))) ∧
    (∀ j : Fin m, ∀ lam : Fin k → ZMod p,
      v j * y j = ∑ i : Fin k, ((lam i).val : RCrit p) * (u i * x i) →
      ¬ InHRCrit p α₀ (v j * d j - ∑ i : Fin k, ((lam i).val : RCrit p) * (u i * c i))) := by
  dsimp only
  let u : Fin k → RCrit p := fun i => (invPRatioInvPowRCrit p α₀ hα₀ (α i) (hα i) : RCrit p)
  let v : Fin m → RCrit p := fun j => (invPRatioInvPowRCrit p α₀ hα₀ (β j) (hβ j) : RCrit p)
  have heq : (∃ w : RCrit p,
      (∀ i : Fin k, InHRCrit p (α i) (x i * w - c i)) ∧
      (∀ j : Fin m, ¬ InHRCrit p (β j) (y j * w - d j))) ↔
      (∃ w : RCrit p,
        (∀ i : Fin k, InHRCrit p α₀ ((u i * x i) * w - (u i * c i))) ∧
        (∀ j : Fin m, ¬ InHRCrit p α₀ ((v j * y j) * w - (v j * d j)))) := by
    constructor <;> rintro ⟨w, hp, hn⟩ <;> refine ⟨w, fun i => ?_, fun j => ?_⟩
    · have h := (inHRCrit_iff_mul_ratio p hα₀ (hα i) _).mp (hp i)
      simpa [u, mul_sub, mul_assoc] using h
    · intro hbad; apply hn j
      rw [inHRCrit_iff_mul_ratio p hα₀ (hβ j)]
      simpa [v, mul_sub, mul_assoc] using hbad
    · rw [inHRCrit_iff_mul_ratio p hα₀ (hα i)]
      simpa [u, mul_sub, mul_assoc] using hp i
    · intro hbad; apply hn j
      have h := (inHRCrit_iff_mul_ratio p hα₀ (hβ j) _).mp hbad
      simpa [v, mul_sub, mul_assoc] using h
  exact heq.trans (RCrit_Lwild_linear_QE_global p α₀ hα₀
    (fun i => u i * x i) (fun i => u i * c i) (fun j => v j * y j) (fun j => v j * d j))

/-- **TARGET 2 — HEADLINE THEOREM 2D (All-Prime Arbitrary-$k$ Multi-Operator CRT in `RCrit p`!):**
For EVERY prime $p \ge 2$, EVERY $k \in \mathbb{N}$, and ANY $\alpha_1, \dots, \alpha_k \in \mathrm{IsInvPElem}\,p\,(\mathrm{RCrit}\,p)$
whose inverse-$p$-th-power ratios are $\mathbb{F}_p$-linearly independent in `RCrit p`,
`RCrit p →+ ∀ i : Fin k, RCrit p ⧸ HSubgroupRCrit p (α i)` is **100% SURJECTIVE**! -/
theorem RCrit_multiOp_CRT (p : ℕ) [Fact p.Prime] {k : ℕ}
    (α₀ : RCrit p) (hα₀ : IsInvPElem p (RCrit p) α₀)
    (α : Fin k → RCrit p) (hα : ∀ i, IsInvPElem p (RCrit p) (α i))
    (hlin : ∀ lam : Fin k → ZMod p,
      (∑ i : Fin k, ((lam i).val : RCrit p) * (invPRatioInvPowRCrit p α₀ hα₀ (α i) (hα i) : RCrit p)) = 0 →
      ∀ i : Fin k, lam i = 0)
    (c : Fin k → RCrit p) :
    ∃ x : RCrit p, ∀ i : Fin k, InHRCrit p (α i) (x - c i) := by
  have hqe := RCrit_multiOp_Lwild_linear_QE p α₀ hα₀ α hα (Fin.elim0 : Fin 0 → RCrit p)
    (fun j => Fin.elim0 j) (fun _ => 1) c Fin.elim0 Fin.elim0
  simp only [one_mul, mul_one, IsEmpty.forall_iff, and_true] at hqe
  rw [hqe]
  intro lam hsum
  have h0 := hlin lam hsum
  have hsum0 : (∑ i : Fin k, ((lam i).val : RCrit p) *
      ((invPRatioInvPowRCrit p α₀ hα₀ (α i) (hα i) : RCrit p) * c i)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rw [h0 i, ZMod.val_zero, Nat.cast_zero, zero_mul]
  rw [hsum0]
  exact inHRCrit_zero p α₀

theorem RCrit_multiOp_CRT_surjective (p : ℕ) [Fact p.Prime] {k : ℕ}
    (α₀ : RCrit p) (hα₀ : IsInvPElem p (RCrit p) α₀)
    (α : Fin k → RCrit p) (hα : ∀ i, IsInvPElem p (RCrit p) (α i))
    (hlin : ∀ lam : Fin k → ZMod p,
      (∑ i : Fin k, ((lam i).val : RCrit p) * (invPRatioInvPowRCrit p α₀ hα₀ (α i) (hα i) : RCrit p)) = 0 →
      ∀ i : Fin k, lam i = 0) :
    Function.Surjective (multiOpQuotHomRCrit p α) := by
  intro q
  choose c hc using fun i : Fin k => QuotientAddGroup.mk'_surjective (HSubgroupRCrit p (α i)) (q i)
  obtain ⟨x, hx⟩ := RCrit_multiOp_CRT p α₀ hα₀ α hα hlin c
  refine ⟨x, funext fun i => ?_⟩
  rw [← hc i]
  change (x : RCrit p ⧸ HSubgroupRCrit p (α i)) = (c i : RCrit p ⧸ HSubgroupRCrit p (α i))
  rw [QuotientAddGroup.eq]
  have hneg := inHRCrit_neg p (hx i)
  have hrew : -(x - c i) = -x + c i := by abel
  rwa [hrew] at hneg

/-- Stage-`K` transfer corollary: any `R1Quot p` tuple `a` with `FpLinIndep p (invPPowScaleR1 a)`
immediately yields 100% multi-operator CRT surjectivity in `RCrit p` for `toRCrit p K ∘ a`! -/
theorem RCrit_multiOp_CRT_of_toRCrit (p K : ℕ) [Fact p.Prime] {k : ℕ}
    (a : Fin k → R1Quot p) (ha : ∀ i, IsInvPElem p (R1Quot p) (a i))
    (hlin : FpLinIndep p (fun i => (invPPowScaleR1 p (a i) (ha i) : R1Quot p))) :
    Function.Surjective (multiOpQuotHomRCrit p (fun i => toRCrit p K (a i))) := by
  apply RCrit_multiOp_CRT_surjective p (tRCrit p 1) (tRCrit_one_isInvPElem p)
    (fun i => toRCrit p K (a i)) (fun i => isInvPElem_toRCrit_of_R1 p K (ha i))
  intro lam hsum
  exact hlin lam ((invPRatioInvPowRCrit_toRCrit_linDep_iff p K (tRCrit p 1) (tRCrit_one_isInvPElem p) a ha lam).mp hsum)

/-- Helper: every `HSubgroupR1 p α` (`α ∈ IsInvPElem p`) is a proper subgroup of `R1Quot p`. -/
private theorem exists_not_inHR1 (p : ℕ) [Fact p.Prime] {α : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) : ∃ w : R1Quot p, ¬ InHR1 p α w := by
  have h1ne0 : (1 : R1Quot p) ≠ 0 := by
    intro h0
    have hc := congrArg (r1Coeff p 0 one_pos) h0
    rw [r1Coeff_zero] at hc
    change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 0 at hc
    rw [r1Coeff_mkR1] at hc; simp at hc
  have hqe := R1_Lwild_linear_QE_global p (Fin.elim0 : Fin 0 → R1Quot p) Fin.elim0
    (fun _ : Fin 1 => (invPPowScaleR1 p α hα : R1Quot p)) (fun _ : Fin 1 => (0 : R1Quot p))
  have hcond : (∀ lam : Fin 0 → ZMod p, (∑ i : Fin 0, mkScalar p (lam i) * Fin.elim0 i) = 0 →
        InH p (∑ i : Fin 0, mkScalar p (lam i) * Fin.elim0 i)) ∧
      (∀ j : Fin 1, ∀ lam : Fin 0 → ZMod p,
        (invPPowScaleR1 p α hα : R1Quot p) = (∑ i : Fin 0, mkScalar p (lam i) * Fin.elim0 i) →
        ¬ InH p (0 - ∑ i : Fin 0, mkScalar p (lam i) * Fin.elim0 i)) := by
    refine ⟨fun _ _ => by simpa using inH_zero p, fun _ _ heq => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
    have hm := congrArg (· * (((invPPowScaleR1 p α hα)⁻¹ : (R1Quot p)ˣ) : R1Quot p)) heq
    rw [Units.mul_inv, zero_mul] at hm
    exact (h1ne0 hm).elim
  obtain ⟨w, _, hneg⟩ := hqe.mpr hcond
  refine ⟨w, fun hH => hneg 0 ?_⟩
  rw [sub_zero]
  exact (inHR1_iff_inH_mul_invPPowScale p hα w).mp hH

/-- Helper: every `HSubgroupRCrit p α` (`α ∈ IsInvPElem p`) is a proper subgroup of `RCrit p`. -/
private theorem exists_not_inHRCrit (p : ℕ) [Fact p.Prime] {α : RCrit p}
    (hα : IsInvPElem p (RCrit p) α) : ∃ w : RCrit p, ¬ InHRCrit p α w := by
  have h1ne0 : (1 : RCrit p) ≠ 0 := by
    intro h0
    have hR1 : (1 : R1Quot p) = 0 := toRCrit_injective p 0 (by simpa [map_one, map_zero] using h0)
    have hc := congrArg (r1Coeff p 0 one_pos) hR1
    rw [r1Coeff_zero] at hc
    change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 0 at hc
    rw [r1Coeff_mkR1] at hc; simp at hc
  have hqe := RCrit_Lwild_linear_QE_global p α hα (Fin.elim0 : Fin 0 → RCrit p) Fin.elim0
    (fun _ : Fin 1 => (1 : RCrit p)) (fun _ : Fin 1 => (0 : RCrit p))
  have hcond : (∀ lam : Fin 0 → ZMod p, (∑ i : Fin 0, ((lam i).val : RCrit p) * Fin.elim0 i) = 0 →
        InHRCrit p α (∑ i : Fin 0, ((lam i).val : RCrit p) * Fin.elim0 i)) ∧
      (∀ j : Fin 1, ∀ lam : Fin 0 → ZMod p,
        (1 : RCrit p) = (∑ i : Fin 0, ((lam i).val : RCrit p) * Fin.elim0 i) →
        ¬ InHRCrit p α (0 - ∑ i : Fin 0, ((lam i).val : RCrit p) * Fin.elim0 i)) := by
    refine ⟨fun _ _ => by simpa using inHRCrit_zero p α, fun _ _ heq => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
    exact (h1ne0 heq).elim
  obtain ⟨w, _, hneg⟩ := hqe.mpr hcond
  refine ⟨w, fun hH => hneg 0 ?_⟩
  simpa using hH

/-- Helper: in `R1Quot p`, `α₁^(p-1) = α₂^(p-1)` iff `invPPowScaleR1` of `α₁, α₂` are `𝔽_p`-linearly dependent! -/
theorem invPPowScaleR1_linIndep_pair_iff_pow_pred_ne (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : R1Quot p}
    (hα₁ : IsInvPElem p (R1Quot p) α₁) (hα₂ : IsInvPElem p (R1Quot p) α₂) :
    FpLinIndep p ![((invPPowScaleR1 p α₁ hα₁ : (R1Quot p)ˣ) : R1Quot p),
                  ((invPPowScaleR1 p α₂ hα₂ : (R1Quot p)ˣ) : R1Quot p)] ↔
    α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  obtain ⟨u₁, hu₁⟩ := isInvPElem_R1_exists_unit p hα₁
  obtain ⟨u₂, hu₂⟩ := isInvPElem_R1_exists_unit p hα₂
  change α₁ = tInvPR1 p * (u₁ : R1Quot p) at hu₁
  change α₂ = tInvPR1 p * (u₂ : R1Quot p) at hu₂
  have hs1 : (invPPowScaleR1 p α₁ hα₁ : R1Quot p) = ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p := by
    rw [invPPowScaleR1_unique p hα₁ u₁ hu₁]; simp
  have hs2 : (invPPowScaleR1 p α₂ hα₂ : R1Quot p) = ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p := by
    rw [invPPowScaleR1_unique p hα₂ u₂ hu₂]; simp
  have hsc_pow : ∀ c : ZMod p, (mkScalar p c) ^ p = mkScalar p c := fun c => by
    have hpk : ∀ n : ℕ, (mkScalar p c) ^ n = mkScalar p (c ^ n) := fun n => by
      induction n with
      | zero => simp [mkScalar_one]
      | succ n ih => rw [pow_succ, pow_succ, ih, ← mkScalar_mul]
    rw [hpk p, ZMod.pow_card]
  constructor
  · intro hlin heq
    -- Show `u₂ = c * u₁` mod `m^{≥ 1/p}` where `c = u₂(0) / u₁(0) ∈ 𝔽_pˣ`, so `u₂^p = c * u₁^p`!
    have hdiff0 : (α₁ ^ (p - 1) - α₂ ^ (p - 1)) = 0 := sub_eq_zero.mpr heq
    -- Better: multiply `α₁^(p-1) = α₂^(p-1)` by `α₁`? Wait: `α₁^p = 0`, so use unit form!
    -- `t^{(p-1)/p} * (u₁^(p-1) - u₂^(p-1)) = 0` gives `R1ValGe p (1/p) (u₁^(p-1) - u₂^(p-1))`!
    have hβ_diff : betaR1 p * ((u₁ : R1Quot p) ^ (p - 1) - (u₂ : R1Quot p) ^ (p - 1)) = 0 := by
      have h1 : α₁ ^ (p - 1) = betaR1 p * (u₁ : R1Quot p) ^ (p - 1) := by
        rw [hu₁, mul_pow]; change tInvPR1 p ^ (p - 1) * _ = _; rw [tInvPR1_pow_pred_eq_betaR1]
      have h2 : α₂ ^ (p - 1) = betaR1 p * (u₂ : R1Quot p) ^ (p - 1) := by
        rw [hu₂, mul_pow]; change tInvPR1 p ^ (p - 1) * _ = _; rw [tInvPR1_pow_pred_eq_betaR1]
      rw [mul_sub, ← h1, ← h2, heq, sub_self]
    have hβ_lt1 : 1 - 1 / (p : ℚ) < 1 := by linarith [div_pos one_pos hp_pos]
    have hβ_lead : HasLeadingVal p (1 - 1 / (p : ℚ)) hβ_lt1 (betaR1 p) :=
      ⟨by unfold betaR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
       fun q hq => by unfold betaR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]⟩
    have hval_pm1 : R1ValGe p (1 / (p : ℚ)) ((u₁ : R1Quot p) ^ (p - 1) - (u₂ : R1Quot p) ^ (p - 1)) := by
      have h := (r1_mul_eq_zero_iff_valGe_of_leadingVal p hβ_lead _).mp hβ_diff
      rwa [show 1 - (1 - 1 / (p : ℚ)) = 1 / (p : ℚ) by ring] at h
    -- Raise `(u₁^(p-1) - u₂^(p-1))` to the `p`-th power: valuation `≥ p * (1/p) = 1`, so `u₁^(p(p-1)) = u₂^(p(p-1))`!
    -- Even better: `u₁^(p-1) ≡ u₂^(p-1)` mod `m^{≥ 1/p}` means `r := u₂ * u₁⁻¹` satisfies `r^(p-1) ≡ 1` mod `m^{≥ 1/p}`!
    let r : R1Quot p := (u₂ : R1Quot p) * ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p)
    have hr_pm1 : R1ValGe p (1 / (p : ℚ)) (1 - r ^ (p - 1)) := by
      have hrew : 1 - r ^ (p - 1) =
          ((u₁ : R1Quot p) ^ (p - 1) - (u₂ : R1Quot p) ^ (p - 1)) * ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1) := by
        dsimp only [r]; rw [sub_mul, ← mul_pow, Units.mul_inv, one_pow, mul_pow]
      rw [hrew]
      simpa [add_zero] using r1ValGe_mul p hval_pm1 (r1ValGe_zero_all p _)
    -- Note `r = mkScalar p c + m` with `R1ValGt p 0 m`, where `c = r(0) ∈ 𝔽_pˣ`!
    let c0 : ZMod p := r1Coeff p 0 one_pos r
    have hc0_ne : c0 ≠ 0 := by
      intro h0
      have h1 : r1Coeff p 0 one_pos (r * ((u₁ : R1Quot p) * ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p))) = 1 := by
        have hmul : r * ((u₁ : R1Quot p) * ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p)) = 1 := by
          dsimp only [r]
          calc (u₂ : R1Quot p) * ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) * ((u₁ : R1Quot p) * ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p))
              = ((u₂ : R1Quot p) * ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * (((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) * (u₁ : R1Quot p)) := by ring
            _ = 1 := by rw [Units.mul_inv, Units.inv_mul, mul_one]
        rw [hmul]; change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
      dsimp only [c0] at h0
      rw [r1Coeff_zero_mul, h0, zero_mul] at h1; exact zero_ne_one h1
    -- Raise `(1 - r^(p-1))` to `p`-th power -> `r^(p(p-1)) = 1`, i.e., `(r^p)^(p-1) = 1`!
    have hrp_pm1 : (r ^ p) ^ (p - 1) = 1 := by
      have hpow0 : (1 - r ^ (p - 1)) ^ p = 0 := by
        apply (r1ValGe_one_iff_eq_zero p).mp
        have h := r1ValGe_pow p hr_pm1 p
        rwa [mul_one_div_cancel hp_pos.ne'] at h
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm (p - 1) p, pow_mul] at hpow0
      exact (sub_eq_zero.mp hpow0).symm
    -- Now in `R1Quot p`, `s := r^p - mkScalar p c0` satisfies `s(0) = 0`, and `(mkScalar p c0 + s)^(p-1) = 1`!
    -- Since `(p - 1 : ZMod p) = -1 ≠ 0`, `s` MUST be `0` (otherwise leading val `q < 1` of `s` gives nonzero coeff at `q`!)!
    have hrp_eq : r ^ p = mkScalar p c0 := by
      by_contra hne
      set s : R1Quot p := r ^ p - mkScalar p c0
      have hs_ne : s ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨q, hq1, _, _, hqlead⟩ := exists_leadingVal_of_ne_zero p hs_ne
      have hq_pos : 0 < q := by
        have hq0 : 0 ≤ q := by
          by_contra hlt
          exact hqlead.1 (r1ValGe_zero_all p s q hq1 (not_le.mp hlt))
        refine lt_of_le_of_ne hq0 (fun h0 => hqlead.1 ?_)
        subst h0
        dsimp only [s]; rw [r1Coeff_sub, r1Coeff_zero_pow, ZMod.pow_card]
        unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single_same]; exact sub_self _
      -- Expand `(mkScalar p c0 + s)^(p - 1) = 1` via binomial theorem!
      have hbin : (mkScalar p c0 + s) ^ (p - 1) =
          mkScalar p (c0 ^ (p - 1)) + mkScalar p (((p - 1 : ℕ) : ZMod p) * c0 ^ (p - 2)) * s +
            ∑ j ∈ (Finset.range p).filter (2 ≤ ·),
              mkScalar p ((((p - 1).choose j : ℕ) : ZMod p) * c0 ^ ((p - 1) - j)) * s ^ j := by
        have h1 : (mkScalar p c0 + s) ^ (p - 1) =
            ∑ j ∈ Finset.range p,
              mkScalar p ((((p - 1).choose j : ℕ) : ZMod p) * c0 ^ ((p - 1) - j)) * s ^ j := by
          rw [add_comm, add_pow, Nat.sub_add_cancel hp_prime.one_le]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpow_sc : ∀ n : ℕ, (mkScalar p c0) ^ n = mkScalar p (c0 ^ n) := fun n => by
            induction n with
            | zero => simp [mkScalar_one]
            | succ n ih => rw [pow_succ, pow_succ, ih, ← mkScalar_mul]
          have hnat_sc : ∀ n : ℕ, (n : R1Quot p) = mkScalar p (n : ZMod p) := fun n => by
            induction n with
            | zero => simp [mkScalar_zero]
            | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
          rw [hpow_sc, hnat_sc, mkScalar_mul]; ring
        rw [h1]
        have hp2 : 2 ≤ p := hp_prime.two_le
        have h0m : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
        have h1m : 1 ∈ (Finset.range p).erase 0 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m, ← add_assoc]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one,
          Nat.choose_one_right, pow_one]
        congr 1
        apply Finset.sum_congr
        · ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
        · intro _ _; rfl
      have hrp_sum : mkScalar p c0 + s = r ^ p := by dsimp only [s]; ring
      rw [hrp_sum, hrp_pm1, ZMod.pow_card_sub_one_eq_one hc0_ne, mkScalar_one] at hbin
      have hterm0 : mkScalar p (((p - 1 : ℕ) : ZMod p) * c0 ^ (p - 2)) * s +
          ∑ j ∈ (Finset.range p).filter (2 ≤ ·),
            mkScalar p ((((p - 1).choose j : ℕ) : ZMod p) * c0 ^ ((p - 1) - j)) * s ^ j = 0 := by
        linear_combination -hbin
      have hc := congrArg (r1Coeff p q hq1) hterm0
      rw [r1Coeff_zero, r1Coeff_add] at hc
      have htail_zero : r1Coeff p q hq1
          (∑ j ∈ (Finset.range p).filter (2 ≤ ·),
            mkScalar p ((((p - 1).choose j : ℕ) : ZMod p) * c0 ^ ((p - 1) - j)) * s ^ j) = 0 := by
        have hsum_ge : R1ValGe p (2 * q)
            (∑ j ∈ (Finset.range p).filter (2 ≤ ·),
              mkScalar p ((((p - 1).choose j : ℕ) : ZMod p) * c0 ^ ((p - 1) - j)) * s ^ j) := by
          have hge_s : R1ValGe p q s := fun r _ hr => hqlead.2 r hr
          have hgen : ∀ T : Finset ℕ, (∀ j ∈ T, 2 ≤ j) →
              R1ValGe p (2 * q) (∑ j ∈ T, mkScalar p ((((p - 1).choose j : ℕ) : ZMod p) * c0 ^ ((p - 1) - j)) * s ^ j) := by
            intro T; induction T using Finset.induction_on with
            | empty => intro _; simpa using r1ValGe_zero p (2 * q)
            | insert j T hj ih =>
              intro hT; rw [Finset.sum_insert hj]
              apply r1ValGe_add p
              · have hj2 : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hT j (Finset.mem_insert_self j T)
                have h2q : 2 * q ≤ (j : ℚ) * q := mul_le_mul_of_nonneg_right hj2 hq_pos.le
                have hm := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p ((((p - 1).choose j : ℕ) : ZMod p) * c0 ^ ((p - 1) - j))))
                  (r1ValGe_mono p h2q (r1ValGe_pow p hge_s j))
                rwa [zero_add] at hm
              · exact ih fun l hl => hT l (Finset.mem_insert_of_mem hl)
          exact hgen _ fun j hj => (Finset.mem_filter.mp hj).2
        exact hsum_ge q hq1 (by linarith)
      rw [htail_zero, add_zero] at hc
      have hmul_sc : r1Coeff p q hq1 (mkScalar p (((p - 1 : ℕ) : ZMod p) * c0 ^ (p - 2)) * s) =
          (((p - 1 : ℕ) : ZMod p) * c0 ^ (p - 2)) * r1Coeff p q hq1 s := by
        have h := r1Coeff_mul_leading p (a := 0) (b := q) (ha1 := one_pos) (hb1 := hq1)
          (by linarith) (r1ValGe_zero_all p (mkScalar p (((p - 1 : ℕ) : ZMod p) * c0 ^ (p - 2))))
          (fun r _ hr => hqlead.2 r hr)
        have hm0 : r1Coeff p 0 one_pos (mkScalar p (((p - 1 : ℕ) : ZMod p) * c0 ^ (p - 2))) =
            ((p - 1 : ℕ) : ZMod p) * c0 ^ (p - 2) := by
          unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single_same]
        simpa [zero_add, hm0] using h
      rw [hmul_sc] at hc
      have hpm1_ne : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Nat.cast_sub hp_prime.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
        exact neg_ne_zero.mpr one_ne_zero
      exact mul_ne_zero (mul_ne_zero hpm1_ne (pow_ne_zero _ hc0_ne)) hqlead.1 hc
    -- From `r^p = mkScalar p c0`, we get `u₁⁻ᵖ - c0 * u₂⁻ᵖ = 0`, contradicting `hlin`!
    have hdep : mkScalar p (1 : ZMod p) * (invPPowScaleR1 p α₁ hα₁ : R1Quot p) +
        mkScalar p (-c0) * (invPPowScaleR1 p α₂ hα₂ : R1Quot p) = 0 := by
      rw [hs1, hs2, mkScalar_one, one_mul, mkScalar_neg_w10, neg_mul, ← hrp_eq]
      dsimp only [r]; rw [mul_pow]
      have hcancel : (u₂ : R1Quot p) ^ p * ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p *
          ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p = ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p := by
        calc (u₂ : R1Quot p) ^ p * ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p * ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p
            = ((u₂ : R1Quot p) * ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p)) ^ p * ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p := by
                rw [mul_pow]; ring
          _ = ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p := by rw [Units.mul_inv, one_pow, one_mul]
      rw [hcancel, add_neg_cancel]
    have h0 := hlin ![1, -c0] (by simpa [Fin.sum_univ_two] using hdep) 0
    simp at h0
  · intro hne lam hsum
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    by_cases hl0 : lam 0 = 0
    · rw [hl0, mkScalar_zero, zero_mul, zero_add] at hsum
      have hl1 : lam 1 = 0 := by
        have hsc0 : mkScalar p (lam 1) = 0 := (invPPowScaleR1 p α₂ hα₂).isUnit.mul_left_eq_zero.mp hsum
        have hc := congrArg (r1Coeff p 0 one_pos) hsc0
        rw [r1Coeff_zero] at hc; unfold mkScalar at hc
        rwa [r1Coeff_mkR1, HahnSeries.coeff_single_same] at hc
      intro i; fin_cases i <;> assumption
    · exfalso; apply hne
      have hl1 : lam 1 ≠ 0 := by
        intro h1
        rw [h1, mkScalar_zero, zero_mul, add_zero] at hsum
        have hsc0 : mkScalar p (lam 0) = 0 := (invPPowScaleR1 p α₁ hα₁).isUnit.mul_left_eq_zero.mp hsum
        have hc := congrArg (r1Coeff p 0 one_pos) hsc0
        rw [r1Coeff_zero] at hc; unfold mkScalar at hc
        rw [r1Coeff_mkR1, HahnSeries.coeff_single_same] at hc
        exact hl0 hc
      -- Let `c := -(lam 1) * (lam 0)⁻¹ ∈ 𝔽_pˣ`; then `u₁⁻ᵖ = c * u₂⁻ᵖ`, so `(u₂ - c * u₁)^p = 0`!
      let c : ZMod p := -(lam 1) * (lam 0)⁻¹
      have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hl1) (inv_ne_zero hl0)
      have hu_eq : (u₂ : R1Quot p) ^ p = mkScalar p c * (u₁ : R1Quot p) ^ p := by
        have h1 : (invPPowScaleR1 p α₁ hα₁ : R1Quot p) = mkScalar p c * (invPPowScaleR1 p α₂ hα₂ : R1Quot p) := by
          have hmul := congrArg (mkScalar p (lam 0)⁻¹ * ·) hsum
          rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc, ← mkScalar_mul, ← mkScalar_mul,
            inv_mul_cancel₀ hl0, mkScalar_one, one_mul] at hmul
          have hsub : (invPPowScaleR1 p α₁ hα₁ : R1Quot p) =
              -(mkScalar p ((lam 0)⁻¹ * lam 1) * (invPPowScaleR1 p α₂ hα₂ : R1Quot p)) :=
            eq_neg_of_add_eq_zero_left hmul
          rw [hsub, ← neg_mul, ← mkScalar_neg_w10]
          congr 2; dsimp only [c]; ring
        rw [hs1, hs2] at h1
        have hm := congrArg (· * ((u₁ : R1Quot p) ^ p * (u₂ : R1Quot p) ^ p)) h1
        have hL : ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p * ((u₁ : R1Quot p) ^ p * (u₂ : R1Quot p) ^ p) =
            (u₂ : R1Quot p) ^ p := by
          calc ((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p * ((u₁ : R1Quot p) ^ p * (u₂ : R1Quot p) ^ p)
              = (((u₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) * (u₁ : R1Quot p)) ^ p * (u₂ : R1Quot p) ^ p := by rw [mul_pow]; ring
            _ = (u₂ : R1Quot p) ^ p := by rw [Units.inv_mul, one_pow, one_mul]
        have hR : mkScalar p c * ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p * ((u₁ : R1Quot p) ^ p * (u₂ : R1Quot p) ^ p) =
            mkScalar p c * (u₁ : R1Quot p) ^ p := by
          calc mkScalar p c * ((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ p * ((u₁ : R1Quot p) ^ p * (u₂ : R1Quot p) ^ p)
              = mkScalar p c * (u₁ : R1Quot p) ^ p * (((u₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) * (u₂ : R1Quot p)) ^ p := by
                  rw [mul_pow]; ring
            _ = mkScalar p c * (u₁ : R1Quot p) ^ p := by rw [Units.inv_mul, one_pow, mul_one]
        rwa [hL, hR] at hm
      have hdiff_pow : ((u₂ : R1Quot p) - mkScalar p c * (u₁ : R1Quot p)) ^ p = 0 := by
        rw [sub_pow_char, mul_pow, hsc_pow, hu_eq, sub_self]
      have hdiff_val : R1ValGe p (1 / (p : ℚ)) ((u₂ : R1Quot p) - mkScalar p c * (u₁ : R1Quot p)) :=
        r1ValGe_of_pow_prime_valGe p le_rfl (by rw [hdiff_pow]; exact r1ValGe_zero p _)
      -- Multiply by `t^{1/p}`: `δ := α₂ - c * α₁` has valuation `≥ 2 / p`!
      let δ : R1Quot p := α₂ - mkScalar p c * α₁
      have hδ_val : R1ValGe p (2 / (p : ℚ)) δ := by
        have hδ_eq : δ = tInvPR1 p * ((u₂ : R1Quot p) - mkScalar p c * (u₁ : R1Quot p)) := by
          dsimp only [δ]; rw [hu₁, hu₂]; ring
        rw [hδ_eq]
        have ht_ge : R1ValGe p (1 / (p : ℚ)) (tInvPR1 p) := fun q _ hq =>
          (tInvPR1_leadingVal p).2 q (by simpa [pow_one] using hq)
        have hm := r1ValGe_mul p ht_ge hdiff_val
        rwa [show (1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) = 2 / (p : ℚ) by ring] at hm
      -- Expand `α₂^(p-1) = (c * α₁ + δ)^(p-1)`: every term `j ≥ 1` has val `≥ (p - 1 + j)/p ≥ 1`, so `= 0`!
      have hα₁_ge : R1ValGe p (1 / (p : ℚ)) α₁ := by
        rw [hu₁]
        have ht_ge : R1ValGe p (1 / (p : ℚ)) (tInvPR1 p) := fun q _ hq =>
          (tInvPR1_leadingVal p).2 q (by simpa [pow_one] using hq)
        simpa [add_zero] using r1ValGe_mul p ht_ge (r1ValGe_zero_all p _)
      have hcα_ge : R1ValGe p (1 / (p : ℚ)) (mkScalar p c * α₁) := by
        simpa [zero_add] using r1ValGe_mul p (r1ValGe_zero_all p _) hα₁_ge
      have hα₂_eq : α₂ = mkScalar p c * α₁ + δ := by dsimp only [δ]; ring
      rw [hα₂_eq, add_comm, add_pow, Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_pow]
        have hcp : (mkScalar p c) ^ (p - 1) = 1 := by
          have hpk : ∀ n : ℕ, (mkScalar p c) ^ n = mkScalar p (c ^ n) := fun n => by
            induction n with
            | zero => simp [mkScalar_one]
            | succ n ih => rw [pow_succ, pow_succ, ih, ← mkScalar_mul]
          rw [hpk, ZMod.pow_card_sub_one_eq_one hc_ne, mkScalar_one]
        rw [hcp, one_mul]
      · intro j hj hj0
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hj_le : j ≤ p - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hge : R1ValGe p 1 (δ ^ j * (mkScalar p c * α₁) ^ (p - 1 - j) * ((p - 1).choose j : R1Quot p)) := by
          have h1 := r1ValGe_pow p hδ_val j
          have h2 := r1ValGe_pow p hcα_ge (p - 1 - j)
          have h12 := r1ValGe_mul p h1 h2
          have h123 := r1ValGe_mul p h12 (r1ValGe_zero_all p (((p - 1).choose j : ℕ) : R1Quot p))
          rw [add_zero] at h123
          have hge1 : (1 : ℚ) ≤ (j : ℚ) * (2 / (p : ℚ)) + ((p - 1 - j : ℕ) : ℚ) * (1 / (p : ℚ)) := by
            have hcast : ((p - 1 - j : ℕ) : ℚ) = (p : ℚ) - 1 - (j : ℚ) := by
              rw [Nat.cast_sub hj_le, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
            rw [hcast]
            have hsimp : (j : ℚ) * (2 / (p : ℚ)) + ((p : ℚ) - 1 - (j : ℚ)) * (1 / (p : ℚ)) =
                ((p : ℚ) - 1 + (j : ℚ)) / (p : ℚ) := by field_simp [hp_pos.ne']; ring
            rw [hsimp, one_le_div hp_pos]
            have hjq : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
            linarith
          exact r1ValGe_mono p hge1 h123
        exact (r1ValGe_one_iff_eq_zero p).mp hge
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

/-- **TARGET 2 — HEADLINE THEOREM 2E (Exact All-Prime $k = 2$ Four-Way Dichotomy in `R1Quot p`):**
For EVERY prime $p \ge 2$ and ANY $\alpha_1, \alpha_2 \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$,
the following four conditions are 100% EQUIVALENT:
1. $\alpha_1^{p-1} \neq \alpha_2^{p-1}$;
2. $\{\alpha_1^{-p}, \alpha_2^{-p}\}$ are $\mathbb{F}_p$-linearly independent mod $\mathcal{O}_L$;
3. $H_{\alpha_1} + H_{\alpha_2} = \mathrm{R1Quot}\,p$;
4. $H_{\alpha_1} \neq H_{\alpha_2}$. -/
theorem R1_twoOp_sum_eq_univ_iff (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : R1Quot p}
    (hα₁ : IsInvPElem p (R1Quot p) α₁) (hα₂ : IsInvPElem p (R1Quot p) α₂) :
    (α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) ↔
      FpLinIndep p ![((invPPowScaleR1 p α₁ hα₁ : (R1Quot p)ˣ) : R1Quot p),
                    ((invPPowScaleR1 p α₂ hα₂ : (R1Quot p)ˣ) : R1Quot p)]) ∧
    (α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) ↔
      ∀ r : R1Quot p, ∃ h₁ h₂ : R1Quot p, InHR1 p α₁ h₁ ∧ InHR1 p α₂ h₂ ∧ h₁ + h₂ = r) ∧
    (α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) ↔ HSubgroupR1 p α₁ ≠ HSubgroupR1 p α₂) := by
  have h12 := (invPPowScaleR1_linIndep_pair_iff_pow_pred_ne p hα₁ hα₂).symm
  have h13 : α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) →
      ∀ r : R1Quot p, ∃ h₁ h₂ : R1Quot p, InHR1 p α₁ h₁ ∧ InHR1 p α₂ h₂ ∧ h₁ + h₂ = r := by
    intro hne r
    have hlin := h12.mp hne
    have hα_pair : ∀ i : Fin 2, IsInvPElem p (R1Quot p) (![α₁, α₂] i) := fun i => by
      fin_cases i <;> assumption
    have hlin' : FpLinIndep p (fun i : Fin 2 => (invPPowScaleR1 p (![α₁, α₂] i) (hα_pair i) : R1Quot p)) := by
      intro lam hsum
      apply hlin lam
      rw [Fin.sum_univ_two] at hsum ⊢
      exact hsum
    obtain ⟨x, hx⟩ := R1_multiOp_CRT p ![α₁, α₂] hα_pair hlin' ![0, r]
    refine ⟨x, r - x, ?_, ?_, by ring⟩
    · simpa using hx 0
    · have h := inHR1_neg p (hx 1)
      simpa [neg_sub] using h
  have h34 : (∀ r : R1Quot p, ∃ h₁ h₂ : R1Quot p, InHR1 p α₁ h₁ ∧ InHR1 p α₂ h₂ ∧ h₁ + h₂ = r) →
      HSubgroupR1 p α₁ ≠ HSubgroupR1 p α₂ := by
    intro hsum heq
    obtain ⟨w, hw⟩ := exists_not_inHR1 p hα₁
    obtain ⟨h₁, h₂, hh₁, hh₂, hadd⟩ := hsum w
    have hh₂' : InHR1 p α₁ h₂ := by
      change h₂ ∈ HSubgroupR1 p α₁
      rw [heq]; exact hh₂
    exact hw (hadd ▸ inHR1_add p hh₁ hh₂')
  have h41 : HSubgroupR1 p α₁ ≠ HSubgroupR1 p α₂ → α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) := by
    intro hne heq
    apply hne
    ext c
    change InHR1 p α₁ c ↔ InHR1 p α₂ c
    unfold InHR1; rw [heq]
  exact ⟨h12, ⟨h13, fun h => h41 (h34 h)⟩, ⟨fun h => h34 (h13 h), h41⟩⟩

/-- **TARGET 2 — HEADLINE THEOREM 2E' (Exact All-Prime $k = 2$ Four-Way Dichotomy in `RCrit p`!):**
Same 4-way equivalence in `RCrit p`: `α₁^(p-1) ≠ α₂^(p-1) ↔ H_{α₁} + H_{α₂} = RCrit p ↔ H_{α₁} ≠ H_{α₂}`! -/
theorem RCrit_twoOp_sum_eq_univ_iff (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : RCrit p}
    (hα₁ : IsInvPElem p (RCrit p) α₁) (hα₂ : IsInvPElem p (RCrit p) α₂) :
    (α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) ↔
      ∀ r : RCrit p, ∃ h₁ h₂ : RCrit p, InHRCrit p α₁ h₁ ∧ InHRCrit p α₂ h₂ ∧ h₁ + h₂ = r) ∧
    (α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) ↔ HSubgroupRCrit p α₁ ≠ HSubgroupRCrit p α₂) := by
  have h12 : α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) →
      ∀ r : RCrit p, ∃ h₁ h₂ : RCrit p, InHRCrit p α₁ h₁ ∧ InHRCrit p α₂ h₂ ∧ h₁ + h₂ = r := by
    intro hne r
    obtain ⟨n1, a1, ha1⟩ := exists_toRCrit p α₁
    obtain ⟨n2, a2, ha2⟩ := exists_toRCrit p α₂
    let K := max n1 n2
    let b1 : R1Quot p := asExtIter p (K - n1) a1
    let b2 : R1Quot p := asExtIter p (K - n2) a2
    have h1K : α₁ = toRCrit p K b1 := by
      rw [← ha1]; change mkRCrit p n1 a1 = mkRCrit p K b1
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left n1 n2, le_rfl, by simp [asExtIter_zero, b1]⟩
    have h2K : α₂ = toRCrit p K b2 := by
      rw [← ha2]; change mkRCrit p n2 a2 = mkRCrit p K b2
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right n1 n2, le_rfl, by simp [asExtIter_zero, b2]⟩
    have hb1 : IsInvPElem p (R1Quot p) b1 := isInvPElem_R1_of_toRCrit p K (h1K ▸ hα₁)
    have hb2 : IsInvPElem p (R1Quot p) b2 := isInvPElem_R1_of_toRCrit p K (h2K ▸ hα₂)
    have hb_ne : b1 ^ (p - 1) ≠ b2 ^ (p - 1) := fun heq =>
      hne (by rw [h1K, h2K, ← map_pow (toRCrit p K), ← map_pow (toRCrit p K), heq])
    have hlin := (invPPowScaleR1_linIndep_pair_iff_pow_pred_ne p hb1 hb2).mpr hb_ne
    have hb_pair : ∀ i : Fin 2, IsInvPElem p (R1Quot p) (![b1, b2] i) := fun i => by
      fin_cases i <;> assumption
    have hlin' : FpLinIndep p (fun i : Fin 2 => (invPPowScaleR1 p (![b1, b2] i) (hb_pair i) : R1Quot p)) := by
      intro lam hsum; apply hlin lam; rw [Fin.sum_univ_two] at hsum ⊢; exact hsum
    have hlinC : ∀ lam : Fin 2 → ZMod p,
        (∑ i : Fin 2, ((lam i).val : RCrit p) *
          (invPRatioInvPowRCrit p (tRCrit p 1) (tRCrit_one_isInvPElem p)
            (toRCrit p K (![b1, b2] i)) (isInvPElem_toRCrit_of_R1 p K (hb_pair i)) : RCrit p)) = 0 →
        ∀ i : Fin 2, lam i = 0 := fun lam hsum =>
      hlin' lam ((invPRatioInvPowRCrit_toRCrit_linDep_iff p K (tRCrit p 1) (tRCrit_one_isInvPElem p)
        ![b1, b2] hb_pair lam).mp hsum)
    obtain ⟨x, hx⟩ := RCrit_multiOp_CRT p (tRCrit p 1) (tRCrit_one_isInvPElem p)
      (fun i => toRCrit p K (![b1, b2] i)) (fun i => isInvPElem_toRCrit_of_R1 p K (hb_pair i))
      hlinC ![0, r]
    have hx0 : InHRCrit p α₁ x := by
      have h0 := hx 0; simp only [Matrix.cons_val_zero, sub_zero] at h0; rwa [h1K]
    have hx1 : InHRCrit p α₂ (r - x) := by
      have h1 := inHRCrit_neg p (hx 1)
      simp only [Matrix.cons_val_one, neg_sub] at h1
      rwa [h2K]
    exact ⟨x, r - x, hx0, hx1, by ring⟩
  have h23 : (∀ r : RCrit p, ∃ h₁ h₂ : RCrit p, InHRCrit p α₁ h₁ ∧ InHRCrit p α₂ h₂ ∧ h₁ + h₂ = r) →
      HSubgroupRCrit p α₁ ≠ HSubgroupRCrit p α₂ := by
    intro hsum heq
    obtain ⟨w, hw⟩ := exists_not_inHRCrit p hα₁
    obtain ⟨h₁, h₂, hh₁, hh₂, hadd⟩ := hsum w
    have hh₂' : InHRCrit p α₁ h₂ := by
      change h₂ ∈ HSubgroupRCrit p α₁; rw [heq]; exact hh₂
    exact hw (hadd ▸ inHRCrit_add p hh₁ hh₂')
  have h31 : HSubgroupRCrit p α₁ ≠ HSubgroupRCrit p α₂ → α₁ ^ (p - 1) ≠ α₂ ^ (p - 1) := by
    intro hne heq; apply hne; ext c
    change InHRCrit p α₁ c ↔ InHRCrit p α₂ c
    unfold InHRCrit; rw [heq]
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩⟩

/-- **Explicit Separation Witness (Mod-$(\wp_2 + \mathcal{O}_L)$ Dependence vs. Mod-$\mathcal{O}_L$ Independence):**
At $p = 2, k = 3$, taking $\alpha_0 = t^{1/2}$, $\alpha_1 = t^{1/2}(1 + t^{1/4})^{-1}$, $\alpha_2 = t^{1/2}(1 + t^{3/8})^{-1}$:
1. Their inverse squares sum to $u_0^{-2} + u_1^{-2} + u_2^{-2} = 1 + t^{1/2} + t^{3/4} \equiv 1 \pmod{\mathrm{InH}\,2}$
   (corresponding to $\alpha_0^{-2} + \alpha_1^{-2} + \alpha_2^{-2} \equiv t^{-1} \pmod{\wp_2 + \mathcal{O}_L}$, killed at stage $K=1$ in `RCrit 2`!),
2. YET $\{u_0^{-2}, u_1^{-2}, u_2^{-2}\}$ are $\mathbb{F}_2$-linearly independent mod $\mathcal{O}_L$, so
   `multiOpQuotHomR1 2 α` is ALREADY **100% surjective** in `R1Quot 2` (and in `RCrit 2`)! -/
theorem p2_k3_dep_mod_wp_still_CRT_surj :
    have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    ∃ (α : Fin 3 → R1Quot 2) (hα : ∀ i, IsInvPElem 2 (R1Quot 2) (α i)),
      InH 2 ((∑ i : Fin 3, (invPPowScaleR1 2 (α i) (hα i) : R1Quot 2)) - 1) ∧
      Function.Surjective (multiOpQuotHomR1 2 α) ∧
      Function.Surjective (multiOpQuotHomRCrit 2 (fun i => toRCrit 2 0 (α i))) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have hadd2 : ∀ x : R1Quot 2, x + x = 0 := CharTwo.add_self_eq_zero
  let t14 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 2 2)
  let t38 : R1Quot 2 := monomR1 2 (3 / (2 : ℚ) ^ 3) (by positivity) ⟨3, 3, by simp⟩
  let t12 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w10 2 1)
  let t34 : R1Quot 2 := monomR1 2 (3 / (2 : ℚ) ^ 2) (by positivity) ⟨3, 2, by simp⟩
  have ht14_sq : t14 ^ 2 = t12 := by
    dsimp only [t14, t12]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    norm_num; exact truncEq_refl _
  have ht38_sq : t38 ^ 2 = t34 := by
    dsimp only [t38, t34]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    norm_num; exact truncEq_refl _
  have hu1_unit : IsUnit (1 + t14) := r1_isUnit_of_coeff_zero_ne_zero 2 (by
    rw [r1Coeff_add]
    have h1 : r1Coeff 2 0 one_pos (1 : R1Quot 2) = 1 := by
      change r1Coeff 2 0 one_pos (mkR1 2 1 (inR1_one 2)) = 1; rw [r1Coeff_mkR1]; simp
    have h2 : r1Coeff 2 0 one_pos t14 = 0 := by
      dsimp only [t14]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by norm_num)]
    rw [h1, h2, add_zero]; exact one_ne_zero)
  have hu2_unit : IsUnit (1 + t38) := r1_isUnit_of_coeff_zero_ne_zero 2 (by
    rw [r1Coeff_add]
    have h1 : r1Coeff 2 0 one_pos (1 : R1Quot 2) = 1 := by
      change r1Coeff 2 0 one_pos (mkR1 2 1 (inR1_one 2)) = 1; rw [r1Coeff_mkR1]; simp
    have h2 : r1Coeff 2 0 one_pos t38 = 0 := by
      dsimp only [t38]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by norm_num)]
    rw [h1, h2, add_zero]; exact one_ne_zero)
  let u0 : (R1Quot 2)ˣ := 1
  let u1 : (R1Quot 2)ˣ := hu1_unit.unit⁻¹
  let u2 : (R1Quot 2)ˣ := hu2_unit.unit⁻¹
  let α : Fin 3 → R1Quot 2 := ![tInvPR1 2 * (u0 : R1Quot 2), tInvPR1 2 * (u1 : R1Quot 2), tInvPR1 2 * (u2 : R1Quot 2)]
  have hmul_invP : ∀ u : (R1Quot 2)ˣ, IsInvPElem 2 (R1Quot 2) (tInvPR1 2 * (u : R1Quot 2)) := fun u => by
    have ht := tInvPR1_isInvPElem 2
    refine ⟨fun h0 => ht.1 (u.isUnit.mul_left_eq_zero.mp h0), by rw [mul_pow, ht.2.1, zero_mul], fun y hy => ?_⟩
    obtain ⟨q, rfl⟩ := ht.2.2 y hy
    refine ⟨((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) * q, ?_⟩
    calc tInvPR1 2 * q = tInvPR1 2 * ((u : R1Quot 2) * ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2)) * q := by
            rw [Units.mul_inv, mul_one]
      _ = tInvPR1 2 * (u : R1Quot 2) * (((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) * q) := by ring
  have hα : ∀ i : Fin 3, IsInvPElem 2 (R1Quot 2) (α i) := fun i => by
    fin_cases i
    · exact hmul_invP u0
    · exact hmul_invP u1
    · exact hmul_invP u2
  have hs0 : (invPPowScaleR1 2 (α 0) (hα 0) : R1Quot 2) = 1 := by
    rw [invPPowScaleR1_unique 2 (hα 0) u0 rfl]; simp [u0]
  have hs1 : (invPPowScaleR1 2 (α 1) (hα 1) : R1Quot 2) = 1 + t12 := by
    rw [invPPowScaleR1_unique 2 (hα 1) u1 rfl]
    change (((u1⁻¹ : (R1Quot 2)ˣ) : R1Quot 2)) ^ 2 = 1 + t12
    have hval : ((u1⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = 1 + t14 := by simp [u1]
    rw [hval, add_pow_char, one_pow, ht14_sq]
  have hs2 : (invPPowScaleR1 2 (α 2) (hα 2) : R1Quot 2) = 1 + t34 := by
    rw [invPPowScaleR1_unique 2 (hα 2) u2 rfl]
    change (((u2⁻¹ : (R1Quot 2)ˣ) : R1Quot 2)) ^ 2 = 1 + t34
    have hval : ((u2⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = 1 + t38 := by simp [u2]
    rw [hval, add_pow_char, one_pow, ht38_sq]
  have hlin : FpLinIndep 2 (fun i => (invPPowScaleR1 2 (α i) (hα i) : R1Quot 2)) := by
    intro lam hsum
    rw [Fin.sum_univ_three] at hsum
    dsimp only at hsum
    rw [hs0, hs1, hs2] at hsum
    have hsc : ∀ (q : ℚ) (hq : q < 1) (c : ZMod 2) (z : R1Quot 2),
        r1Coeff 2 q hq (mkScalar 2 c * z) = c * r1Coeff 2 q hq z := fun q hq c z => by
      induction z using Quotient.inductionOn' with
      | h g =>
        have hg_in : InR1 2 g.1 := g.2
        have hg_mk : Quotient.mk'' g = mkR1 2 g.1 hg_in := rfl
        rw [hg_mk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, HahnSeries.coeff_single_mul, sub_zero]
    have hc34 : lam 2 = 0 := by
      have h := congrArg (r1Coeff 2 (3 / 4 : ℚ) (by norm_num)) hsum
      rw [r1Coeff_zero, r1Coeff_add, r1Coeff_add, hsc, hsc, hsc, r1Coeff_add, r1Coeff_add] at h
      have h1 : r1Coeff 2 (3 / 4 : ℚ) (by norm_num) (1 : R1Quot 2) = 0 := by
        change r1Coeff 2 (3 / 4 : ℚ) _ (mkR1 2 1 (inR1_one 2)) = 0
        rw [r1Coeff_mkR1, HahnSeries.coeff_one]; simp
      have h2 : r1Coeff 2 (3 / 4 : ℚ) (by norm_num) t12 = 0 := by
        dsimp only [t12]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by norm_num)]
      have h3 : r1Coeff 2 (3 / 4 : ℚ) (by norm_num) t34 = 1 := by
        dsimp only [t34]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        rw [ite_eq_left (by norm_num)]
      simpa [h1, h2, h3] using h
    have hc12 : lam 1 = 0 := by
      have h := congrArg (r1Coeff 2 (1 / 2 : ℚ) (by norm_num)) hsum
      rw [hc34, mkScalar_zero, zero_mul, add_zero, r1Coeff_zero, r1Coeff_add, hsc, hsc, r1Coeff_add] at h
      have h1 : r1Coeff 2 (1 / 2 : ℚ) (by norm_num) (1 : R1Quot 2) = 0 := by
        change r1Coeff 2 (1 / 2 : ℚ) _ (mkR1 2 1 (inR1_one 2)) = 0
        rw [r1Coeff_mkR1, HahnSeries.coeff_one]; simp
      have h2 : r1Coeff 2 (1 / 2 : ℚ) (by norm_num) t12 = 1 := by
        dsimp only [t12]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_left (by norm_num)]
      rw [h1, h2] at h
      simpa using h
    have hc0 : lam 0 = 0 := by
      simp only [hc34, hc12, mkScalar_zero, zero_mul, add_zero, mul_one] at hsum
      have h := congrArg (r1Coeff 2 0 one_pos) hsum
      rw [r1Coeff_zero] at h; unfold mkScalar at h
      rwa [r1Coeff_mkR1, HahnSeries.coeff_single_same] at h
    intro i; fin_cases i <;> assumption
  refine ⟨α, hα, ?_, R1_multiOp_CRT_surjective 2 α hα hlin,
    RCrit_multiOp_CRT_of_toRCrit 2 0 α hα hlin⟩
  rw [Fin.sum_univ_three, hs0, hs1, hs2]
  -- `(1 + (1 + t12) + (1 + t34)) - 1 = t12 + t34 = t14^2 - betaR1 2 * t14`!
  refine ⟨t14, ?_⟩
  have hβ_eq : betaR1 2 = t12 := by
    dsimp only [t12]; unfold betaR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  have hmul_t : t12 * t14 = t34 := by
    dsimp only [t12, t14, t34]; unfold monomR1
    rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
    norm_num; exact truncEq_refl _
  have hneg : ∀ x : R1Quot 2, -x = x := fun x => (eq_neg_of_add_eq_zero_left (hadd2 x)).symm
  rw [ht14_sq, hβ_eq, hmul_t, sub_eq_add_neg, hneg, sub_eq_add_neg, hneg]
  calc t12 + t34 = ((1 + 1) + (1 + 1)) + t12 + t34 := by rw [hadd2, zero_add]
    _ = 1 + (1 + t12) + (1 + t34) + 1 := by ring

end MultiOpCRTAndLinearQE

/-! ## Section 4 (Target 3A): All-Prime Single-Monomial $(p-1)$-th Power $I_\infty$ Identity & Odd-$p$ $2/p$-Ball Asymmetry -/

section PowerOfPIInfAndOddPGap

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

/-- Valuation lower bound for `pascalPN p 1 K - 1` (all primes $p \ge 2$, all $K \in \mathbb{N}$):
every non-constant term of `pascalPN p 1 K` has exponent $\ge \frac{1 - 1/p}{p} = \frac{p - 1}{p^2}$! -/
theorem pascalPN_sub_one_valGe (p K : ℕ) [Fact p.Prime] :
    R1ValGe p ((1 - 1 / (p : ℚ)) / (p : ℚ)) (pascalPN p 1 K - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  intro q hq1 hqlt
  rw [r1Coeff_sub]
  have h1c : r1Coeff p q hq1 (1 : R1Quot p) = if q = 0 then 1 else 0 := by
    change r1Coeff p q hq1 (mkR1 p 1 (inR1_one p)) = _
    rw [r1Coeff_mkR1, HahnSeries.coeff_one]; split_ifs <;> simp
  have hpc : r1Coeff p q hq1 (pascalPN p 1 K) = if q = 0 then 1 else 0 := by
    unfold pascalPN
    rw [r1Coeff_mkR1]
    unfold pascalPNH
    rw [HahnSeries.coeff_sum]
    by_cases hq0 : q = 0
    · subst hq0; rw [ite_eq_left rfl, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [HahnSeries.coeff_single, ite_eq_right]
        have hlt : (1 : ℚ) < (p : ℚ) ^ j := one_lt_pow₀ hp_gt1 hj0
        have hdiv : (1 : ℚ) / (p : ℚ) ^ j < 1 := (div_lt_one (pow_pos hp_pos j)).mpr hlt
        have hpos : (0 : ℚ) < (1 - 1 / (p : ℚ) ^ j) / (p : ℚ) ^ 1 := div_pos (by linarith) (pow_pos hp_pos 1)
        exact hpos.ne
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) hnot
    · rw [ite_eq_right hq0]
      apply Finset.sum_eq_zero; intro j _
      rw [HahnSeries.coeff_single, ite_eq_right]
      cases j with
      | zero => rw [pow_zero, div_one, sub_self, zero_div]; exact hq0
      | succ j' =>
        have hple : (p : ℚ) ≤ (p : ℚ) ^ (j' + 1) := by
          simpa using pow_le_pow_right₀ hp_gt1.le (Nat.succ_pos j')
        have hdiv : (1 : ℚ) / (p : ℚ) ^ (j' + 1) ≤ 1 / (p : ℚ) :=
          one_div_le_one_div_of_le hp_pos hple
        have hge : (1 - 1 / (p : ℚ)) / (p : ℚ) ≤ (1 - 1 / (p : ℚ) ^ (j' + 1)) / (p : ℚ) ^ 1 := by
          rw [pow_one]
          exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
        linarith
  rw [hpc, h1c, sub_self]

/-- **Exact All-$K$ All-Prime $(p-1)$-th Power Pascal Identity:**
For EVERY prime $p \ge 2$ and EVERY stage $K \in \mathbb{N}$:
$$\bigl(\mathrm{asExtIter}\,p\,K\,(t^{1/p})\bigr)^{p-1} = t^{(p-1)/p} \cdot \mathrm{pascalPN}\,p\,1\,K$$
identically inside `R1Quot p`! (Uses `(1 - x)^{-(p-1)} = (1 - x) / (1 - x^p)` and $t^{(p-1)/p} \cdot (P_K^p - 1) = 0$.) -/
theorem asExtIter_tInvP_pow_pred_eq_mul_pascalPN (p K : ℕ) [Fact p.Prime] :
    (asExtIter p K (tInvPR1 p)) ^ (p - 1) = betaR1 p * pascalPN p 1 K := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  -- Step 1: `R1ValGe p (1 - 1/p) (pascalPN p 1 K ^ p - 1)`!
  have hPK_p : R1ValGe p (1 - 1 / (p : ℚ)) (pascalPN p 1 K ^ p - 1) := by
    have h1 := r1ValGe_pow p (pascalPN_sub_one_valGe p K) p
    rw [sub_pow_char, one_pow] at h1
    have heq : (p : ℚ) * ((1 - 1 / (p : ℚ)) / (p : ℚ)) = 1 - 1 / (p : ℚ) :=
      mul_div_cancel₀ _ hp_pos.ne'
    rwa [heq] at h1
  -- Step 2: `R1ValGe p (1 - 1/p) ((asExtIter p K (tInvPR1 p)) ^ (p - 1))`!
  have hα_ge : R1ValGe p (1 - 1 / (p : ℚ)) ((asExtIter p K (tInvPR1 p)) ^ (p - 1)) := by
    have hinv := asExtIter_isInvPElem p K (tInvPR1_isInvPElem p)
    have h := (invPElem_R1_pow_pred_leadingVal p hinv).1
    have heq : ((p : ℚ) - 1) / (p : ℚ) = 1 - 1 / (p : ℚ) := by field_simp [hp_pos.ne']
    rwa [heq] at h
  -- Step 3: Product has valuation `≥ 2 - 2/p ≥ 1`, hence vanishes in `R1Quot p`!
  have hkill : (asExtIter p K (tInvPR1 p)) ^ (p - 1) * (pascalPN p 1 K ^ p - 1) = 0 := by
    apply (r1ValGe_one_iff_eq_zero p).mp
    have hm := r1ValGe_mul p hα_ge hPK_p
    have hge1 : (1 : ℚ) ≤ (1 - 1 / (p : ℚ)) + (1 - 1 / (p : ℚ)) := by
      have h1p : (1 : ℚ) / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    exact r1ValGe_mono p hge1 hm
  have hfix : (asExtIter p K (tInvPR1 p)) ^ (p - 1) =
      (asExtIter p K (tInvPR1 p)) ^ (p - 1) * pascalPN p 1 K ^ p := by
    linear_combination -hkill
  have hpow_split : pascalPN p 1 K ^ p = pascalPN p 1 K ^ (p - 1) * pascalPN p 1 K := by
    rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_le]
  rw [hfix, hpow_split, ← mul_assoc, ← mul_pow]
  have hcancel : asExtIter p K (tInvPR1 p) * pascalPN p 1 K = tInvPR1 p :=
    asExtIter_invPow_mul_pascalPN p 1 K
  rw [hcancel, tInvPR1_pow_pred_eq_betaR1]

/-- **Exact Power-of-$p$ Pascal Collapse (All Primes $p \ge 2$, All $N, m \in \mathbb{N}$):**
At $K = p^m$, all intermediate binomial coefficients vanish mod $p$, leaving the exact binomial:
$$\mathrm{pascalPN}\,p\,N\,(p^m) = 1 - t^{(1 - 1/p^{p^m})/p^N}.$$ -/
theorem pascalPN_pow_prime (p N m : ℕ) [Fact p.Prime] :
    pascalPN p N (p ^ m) =
      1 - monomR1 p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N)
        (by
          have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
          have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_le
          have hle : (1 : ℚ) / (p : ℚ) ^ (p ^ m) ≤ 1 := by
            rw [div_le_one (pow_pos hp_pos _)]; exact one_le_pow₀ hp1
          exact div_nonneg (by linarith) (pow_pos hp_pos N).le)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) ⟨1, p ^ m, by simp⟩) N) := by
  have hp_prime : p.Prime := Fact.out
  have hpm_pos : 0 < p ^ m := pow_pos hp_prime.pos m
  have hexp_nn : 0 ≤ ((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N := by
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
    have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_le
    have hle : (1 : ℚ) / (p : ℚ) ^ (p ^ m) ≤ 1 := by
      rw [div_le_one (pow_pos hp_pos _)]; exact one_le_pow₀ hp1
    exact div_nonneg (by linarith) (pow_pos hp_pos N).le
  have hexp_zp : IsZInvP p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N) :=
    isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) ⟨1, p ^ m, by simp⟩) N
  have hmon_in : InR1 p (tQ p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N)) :=
    inR1_single hexp_nn hexp_zp 1
  unfold pascalPN monomR1
  have hsub_mk : (1 : R1Quot p) - mkR1 p (tQ p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N)) hmon_in =
      mkR1 p (1 - tQ p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N))
        (inR1_sub (inR1_one p) hmon_in) := rfl
  rw [hsub_mk, mkR1_eq_iff]
  intro q _
  unfold pascalPNH
  rw [HahnSeries.coeff_sum, HahnSeries.coeff_sub]
  have h0m : 0 ∈ Finset.range (p ^ m + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hpmm : p ^ m ∈ (Finset.range (p ^ m + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨hpm_pos.ne', Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ hpmm]
  have hmid : ∑ x ∈ ((Finset.range (p ^ m + 1)).erase 0).erase (p ^ m),
      (HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ x) / (p : ℚ) ^ N)
        ((-1 : ZMod p) ^ x * (((p ^ m).choose x : ℕ) : ZMod p))).coeff q = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hj_ne_pm : j ≠ p ^ m := (Finset.mem_erase.mp hj).1
    have hj_ne_0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj_lt : j < p ^ m + 1 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
    rw [zmod_choose_prime_pow_eq_zero_w10 p m j (Nat.pos_of_ne_zero hj_ne_0) (by omega),
      mul_zero, HahnSeries.coeff_single]
    split_ifs <;> rfl
  rw [hmid, add_zero]
  simp only [pow_zero, div_one, sub_self, zero_div, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.choose_self, zmod_neg_one_pow_prime_pow_w10]
  have h1 : (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q = (1 : HSeries p).coeff q := rfl
  have h2 : (HahnSeries.single (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N) (-1 : ZMod p)).coeff q =
      -(tQ p (((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ N)).coeff q := by
    rw [tQ, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [h1, h2]; ring

/-- **TARGET 3 — HEADLINE THEOREM 3A (All-Prime Single-Monomial $(p-1)$-th Power Identity):**
For EVERY prime $p \ge 2$ and EVERY $m \in \mathbb{N}$:
$$\bigl(\mathrm{asExtIter}\,p\,(p^m)\,(t^{1/p})\bigr)^{p-1} = t^{(p-1)/p} - t^{1 - 1/p^{p^m + 1}} \pmod t$$
identically inside `R1Quot p` — ALL $p - 2$ intermediate terms cancel identically! -/
theorem asExtIter_pow_prime_tInvP_pow_pred (p m : ℕ) [Fact p.Prime] :
    (asExtIter p (p ^ m) (tInvPR1 p)) ^ (p - 1) =
      betaR1 p - topEndR1 p (p ^ m + 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [asExtIter_tInvP_pow_pred_eq_mul_pascalPN, pascalPN_pow_prime, mul_sub, mul_one]
  congr 1
  unfold betaR1 monomR1 topEndR1
  rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
  have hexp : 1 - 1 / (p : ℚ) + (1 - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ 1 =
      1 - 1 / (p : ℚ) ^ (p ^ m + 1) := by
    rw [pow_one, pow_succ (p : ℚ) (p ^ m)]
    field_simp [hp_pos.ne', (pow_pos hp_pos (p ^ m)).ne']
    ring
  rw [hexp]; exact truncEq_refl _

/-- **Exact $p$-Term Geometric Expansion of `asExtIter p (p^m) (t^{1/p})` (All Primes $p \ge 2$, All $m \in \mathbb{N}$):**
$$\mathrm{asExtIter}\,p\,(p^m)\,(t^{1/p}) = \sum_{j = 0}^{p - 1} t^{\frac{j + 1}{p} - \frac{j}{p^{p^m + 1}}} \pmod t.$$ -/
theorem asExtIter_pow_prime_tInvP_eq_geom (p m : ℕ) [Fact p.Prime] :
    let step : ℚ := ((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ 1
    let x : R1Quot p := monomR1 p step
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_le
        have hle : (1 : ℚ) / (p : ℚ) ^ (p ^ m) ≤ 1 := by
          rw [div_le_one (pow_pos hp_pos _)]; exact one_le_pow₀ hp1
        exact div_nonneg (by linarith) (pow_pos hp_pos 1).le)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) ⟨1, p ^ m, by simp⟩) 1)
    asExtIter p (p ^ m) (tInvPR1 p) = ∑ j ∈ Finset.range p, tInvPR1 p * x ^ j := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_le
  dsimp only
  set step : ℚ := ((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ 1
  have hstep_nn : 0 ≤ step := by
    have hle : (1 : ℚ) / (p : ℚ) ^ (p ^ m) ≤ 1 := by
      rw [div_le_one (pow_pos hp_pos _)]; exact one_le_pow₀ hp1
    exact div_nonneg (by linarith) (pow_pos hp_pos 1).le
  have hstep_zp : IsZInvP p step := isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) ⟨1, p ^ m, by simp⟩) 1
  set x : R1Quot p := monomR1 p step hstep_nn hstep_zp
  have hP_eq : pascalPN p 1 (p ^ m) = 1 - x := pascalPN_pow_prime p 1 m
  have hP_unit : IsUnit (pascalPN p 1 (p ^ m)) := pascalPN_isUnit p 1 (p ^ m)
  apply hP_unit.mul_right_cancel
  have hcancel : asExtIter p (p ^ m) (tInvPR1 p) * pascalPN p 1 (p ^ m) = tInvPR1 p :=
    asExtIter_invPow_mul_pascalPN p 1 (p ^ m)
  rw [hcancel, hP_eq, ← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]
  have hkill : tInvPR1 p * x ^ p = 0 := by
    dsimp only [tInvPR1, x]; unfold monomR1
    rw [← mkR1_pow, ← mkR1_mul, ← mkR1_zero, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow,
      one_pow, nsmul_eq_mul, HahnSeries.single_mul_single, one_mul]
    intro q hq
    rw [HahnSeries.coeff_single, HahnSeries.coeff_zero, ite_eq_right]
    have hge1 : (1 : ℚ) ≤ 1 / (p : ℚ) ^ 1 + (p : ℚ) * step := by
      dsimp only [step]; rw [pow_one, mul_div_cancel₀ _ hp_pos.ne']
      have hpow_ge : (p : ℚ) ≤ (p : ℚ) ^ (p ^ m) := by
        simpa using pow_le_pow_right₀ hp1 (pow_pos hp_prime.pos m)
      have hdiv_le : (1 : ℚ) / (p : ℚ) ^ (p ^ m) ≤ 1 / (p : ℚ) :=
        one_div_le_one_div_of_le hp_pos hpow_ge
      linarith
    linarith
  rw [mul_sub, mul_one, hkill, sub_zero]

/-- **Power-of-$p$ Existentially Closed Ultrapower Embedding `rcritToUltraPow p : RCrit p →+* R1Ultra p`:**
Re-indexes the canonical direct-limit embedding along the cofinal power-of-$p$ subsequence $m \mapsto p^m$:
$$\mathrm{toRCrit}\,p\,n\,x \;\longmapsto\; \bigl(m \mapsto \text{if } n \le p^m \text{ then } \mathrm{asExtIter}\,p\,(p^m - n)\,x \text{ else } 0\bigr)_{\mathcal{U}}.$$ -/
def rcritToUltraPow (p : ℕ) [Fact p.Prime] : RCrit p →+* R1Ultra p where
  toFun := Quotient.lift (fun a => (fun m => if a.1 ≤ p ^ m then asExtIter p (p ^ m - a.1) a.2 else 0 : R1Ultra p)) (by
    intro a b hab
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rcases hab with ⟨k₀, ha, hb, heq⟩
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra k₀] with m hm
    have hpm_ge : k₀ ≤ p ^ m := le_trans hm (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 m))
    have hak : a.1 ≤ p ^ m := le_trans ha hpm_ge
    have hbk : b.1 ≤ p ^ m := le_trans hb hpm_ge
    simp only [hak, hbk, ite_true]
    have e1 : p ^ m - a.1 = (p ^ m - k₀) + (k₀ - a.1) := by omega
    have e2 : p ^ m - b.1 = (p ^ m - k₀) + (k₀ - b.1) := by omega
    rw [e1, e2, asExtIter_add, asExtIter_add, heq])
  map_one' := by
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra 0] with m _
    simp
  map_mul' a b := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    obtain ⟨na, xa, rfl⟩ := exists_toRCrit p a
    obtain ⟨nb, xb, rfl⟩ := exists_toRCrit p b
    let n := max na nb
    have ha' : toRCrit p na xa = mkRCrit p n (asExtIter p (n - na) xa) := by
      change mkRCrit p na xa = mkRCrit p n _
      rw [mkRCrit_eq_iff]; exact ⟨n, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have hb' : toRCrit p nb xb = mkRCrit p n (asExtIter p (n - nb) xb) := by
      change mkRCrit p nb xb = mkRCrit p n _
      rw [mkRCrit_eq_iff]; exact ⟨n, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [ha', hb', mkRCrit_mul_same]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra n] with m hm
    have hpm : n ≤ p ^ m := le_trans hm (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 m))
    simp [hpm, map_mul]
  map_zero' := by
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra 0] with m _
    simp
  map_add' a b := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    obtain ⟨na, xa, rfl⟩ := exists_toRCrit p a
    obtain ⟨nb, xb, rfl⟩ := exists_toRCrit p b
    let n := max na nb
    have ha' : toRCrit p na xa = mkRCrit p n (asExtIter p (n - na) xa) := by
      change mkRCrit p na xa = mkRCrit p n _
      rw [mkRCrit_eq_iff]; exact ⟨n, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have hb' : toRCrit p nb xb = mkRCrit p n (asExtIter p (n - nb) xb) := by
      change mkRCrit p nb xb = mkRCrit p n _
      rw [mkRCrit_eq_iff]; exact ⟨n, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [ha', hb', mkRCrit_add_same]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra n] with m hm
    have hpm : n ≤ p ^ m := le_trans hm (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 m))
    simp [hpm, map_add]

theorem rcritToUltraPow_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (rcritToUltraPow p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro a b hab
  obtain ⟨na, xa, rfl⟩ := exists_toRCrit p a
  obtain ⟨nb, xb, rfl⟩ := exists_toRCrit p b
  let n := max na nb
  have ha' : toRCrit p na xa = mkRCrit p n (asExtIter p (n - na) xa) := by
    change mkRCrit p na xa = mkRCrit p n _
    rw [mkRCrit_eq_iff]; exact ⟨n, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
  have hb' : toRCrit p nb xb = mkRCrit p n (asExtIter p (n - nb) xb) := by
    change mkRCrit p nb xb = mkRCrit p n _
    rw [mkRCrit_eq_iff]; exact ⟨n, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
  rw [ha', hb'] at hab ⊢
  have hEv : ∀ᶠ m in (omegaUltra : Filter ℕ),
      (if n ≤ p ^ m then asExtIter p (p ^ m - n) (asExtIter p (n - na) xa) else 0) =
      (if n ≤ p ^ m then asExtIter p (p ^ m - n) (asExtIter p (n - nb) xb) else 0) :=
    Filter.Germ.coe_eq.mp hab
  obtain ⟨m, heq, hm⟩ := (hEv.and (eventually_ge_omegaUltra n)).exists
  have hpm : n ≤ p ^ m := le_trans hm (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 m))
  simp only [hpm, ite_true] at heq
  rw [asExtIter_injective p (p ^ m - n) heq]

/-- `rcritToUltraPow p : RCrit p →+* R1Ultra p` is existentially closed (`RCrit p ⪯_∃ R1Ultra p`)! -/
theorem rcritToUltraPow_existentially_closed (p : ℕ) [Fact p.Prime] {m d : ℕ}
    (Q : ∀ (R : Type) [CommRing R], (Fin m → R) → (Fin d → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ (u : Fin m → R) (v : Fin d → R),
      Q R u v ↔ Q S (f ∘ u) (f ∘ v))
    (hLos : ∀ (u : ℕ → Fin m → R1Quot p) (v : ℕ → Fin d → R1Quot p),
      Q (R1Ultra p) (fun i => (fun k => u k i : R1Ultra p)) (fun j => (fun k => v k j : R1Ultra p)) →
      ∀ᶠ k in (omegaUltra : Filter ℕ), Q (R1Quot p) (u k) (v k))
    (a : Fin m → RCrit p) :
    (∃ b : Fin d → R1Ultra p, Q (R1Ultra p) (rcritToUltraPow p ∘ a) b) ↔
    (∃ b : Fin d → RCrit p, Q (RCrit p) a b) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  constructor
  · rintro ⟨b, hb⟩
    choose n x hx using fun i : Fin m => exists_toRCrit p (a i)
    let N : ℕ := Finset.univ.sup n
    have hlift : ∀ i : Fin m, a i = mkRCrit p N (asExtIter p (N - n i) (x i)) := fun i => by
      rw [← hx i]; change mkRCrit p (n i) (x i) = mkRCrit p N _
      rw [mkRCrit_eq_iff]
      exact ⟨N, Finset.le_sup (Finset.mem_univ i), le_rfl, by simp [asExtIter_zero]⟩
    let aN : Fin m → R1Quot p := fun i => asExtIter p (N - n i) (x i)
    let uSeq : ℕ → Fin m → R1Quot p := fun k i =>
      if N ≤ p ^ k then asExtIter p (p ^ k - N) (aN i) else 0
    have ha_eq : (rcritToUltraPow p ∘ a) = fun i => (fun k => uSeq k i : R1Ultra p) := by
      funext i; dsimp only [Function.comp_apply]
      rw [hlift i]; rfl
    choose g hg using fun j : Fin d => Quotient.exists_rep (b j)
    have hb_eq : b = fun j => (fun k => g j k : R1Ultra p) := funext fun j => (hg j).symm
    rw [ha_eq, hb_eq] at hb
    have hEv := (hLos uSeq (fun k j => g j k) hb).and (eventually_ge_omegaUltra N)
    obtain ⟨k, hk_Q, hkN⟩ := hEv.exists
    have hpk : N ≤ p ^ k := le_trans hkN (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 k))
    have hu_k : uSeq k = fun i => asExtIter p (p ^ k - N) (aN i) := by
      funext i; dsimp only [uSeq]; simp [hpk]
    rw [hu_k] at hk_Q
    refine ⟨fun j => toRCrit p (p ^ k) (g j k), ?_⟩
    have ha_pk : a = toRCrit p (p ^ k) ∘ (fun i => asExtIter p (p ^ k - N) (aN i)) := by
      funext i; dsimp only [Function.comp_apply]
      rw [hlift i]; change mkRCrit p N (aN i) = mkRCrit p (p ^ k) _
      rw [mkRCrit_eq_iff]; exact ⟨p ^ k, hpk, le_rfl, by simp [asExtIter_zero]⟩
    rw [ha_pk]
    exact (hPres (toRCrit p (p ^ k)) (toRCrit_injective p (p ^ k)) _ _).mp hk_Q
  · rintro ⟨b, hb⟩
    exact ⟨rcritToUltraPow p ∘ b, (hPres (rcritToUltraPow p) (rcritToUltraPow_injective p) a b).mp hb⟩

private theorem rcritToUltraPow_toRCrit_zero (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    rcritToUltraPow p (toRCrit p 0 x) = (fun m : ℕ => asExtIter p (p ^ m) x : R1Ultra p) := by
  apply Filter.Germ.coe_eq.mpr
  filter_upwards with m
  simp

/-- **TARGET 3 — HEADLINE THEOREM 3B (All-Prime $(p-1)$-th Power $I_\infty$ Ultrapower Identity):**
For EVERY prime $p \ge 2$, inside `R1Ultra p`:
$$\bigl(\mathrm{rcritToUltraPow}\,p\,(\mathrm{toRCrit}\,p\,0\,(t^{1/p}))\bigr)^{p-1} - \mathrm{diagUltra}\,p\,(t^{(p-1)/p}) \;\in\; \mathrm{IInfUltra}\,p \setminus \{0\}!$$ -/
theorem rcritToUltraPow_tInvP_pow_pred_sub_mem_IInf (p : ℕ) [Fact p.Prime] :
    (rcritToUltraPow p (toRCrit p 0 (tInvPR1 p))) ^ (p - 1) - diagUltra p (betaR1 p) ∈ IInfUltra p ∧
    (rcritToUltraPow p (toRCrit p 0 (tInvPR1 p))) ^ (p - 1) - diagUltra p (betaR1 p) ≠ 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_le
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpow_germ : ∀ (f : ℕ → R1Quot p) (n : ℕ),
      ((f : R1Ultra p) ^ n) = ((fun m => (f m) ^ n) : R1Ultra p) := fun f n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      apply Filter.Germ.coe_eq.mpr; filter_upwards with m; rw [pow_succ]
  have hdiff_eq : (rcritToUltraPow p (toRCrit p 0 (tInvPR1 p))) ^ (p - 1) - diagUltra p (betaR1 p) =
      (fun m : ℕ => -topEndR1 p (p ^ m + 1) : R1Ultra p) := by
    rw [rcritToUltraPow_toRCrit_zero, hpow_germ]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards with m
    rw [asExtIter_pow_prime_tInvP_pow_pred]; ring
  rw [hdiff_eq]
  constructor
  · intro n
    have hdvd_ev : ∀ᶠ m in (omegaUltra : Filter ℕ), topEndR1 p (n + 1) ∣ -topEndR1 p (p ^ m + 1) := by
      refine (eventually_ge_omegaUltra n).mono fun m hm => ?_
      apply dvd_neg.mpr
      rw [R1_dvd_iff_valGe]
      have hlt1 : 1 - 1 / (p : ℚ) ^ (n + 1) < 1 := by linarith [div_pos one_pos (pow_pos hp_pos (n + 1))]
      have hlead : HasLeadingVal p (1 - 1 / (p : ℚ) ^ (n + 1)) hlt1 (topEndR1 p (n + 1)) :=
        ⟨by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero,
         fun r hr => by unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]⟩
      refine ⟨fun h0 => (hlead.1 (h0 ▸ r1Coeff_zero p _ hlt1)).elim, fun a ha1 halead => ?_⟩
      rw [leadingVal_unique p halead hlead]
      intro q _ hqlt
      have hpm_ge : n ≤ p ^ m := le_trans hm (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 m))
      have hle : (1 : ℚ) / (p : ℚ) ^ (p ^ m + 1) ≤ 1 / (p : ℚ) ^ (n + 1) :=
        one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
      unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
    classical
    let g : ℕ → R1Quot p := fun m => if h : topEndR1 p (n + 1) ∣ -topEndR1 p (p ^ m + 1) then Classical.choose h else 0
    refine ⟨(g : R1Ultra p), Filter.Germ.coe_eq.mpr (hdvd_ev.mono fun m hm => ?_)⟩
    change -topEndR1 p (p ^ m + 1) = topEndR1 p (n + 1) * g m
    dsimp only [g]; rw [dite_eq_left hm]; exact Classical.choose_spec hm
  · intro h0
    have hev : ∀ᶠ m in (omegaUltra : Filter ℕ), -topEndR1 p (p ^ m + 1) = 0 := Filter.Germ.coe_eq.mp h0
    obtain ⟨m, hm⟩ := hev.exists
    have htop0 : topEndR1 p (p ^ m + 1) = 0 := neg_eq_zero.mp hm
    have hlt1 : 1 - 1 / (p : ℚ) ^ (p ^ m + 1) < 1 := by linarith [div_pos one_pos (pow_pos hp_pos (p ^ m + 1))]
    have hc := congrArg (r1Coeff p (1 - 1 / (p : ℚ) ^ (p ^ m + 1)) hlt1) htop0
    rw [r1Coeff_zero] at hc; unfold topEndR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc

/-- **TARGET 3 — HEADLINE THEOREM 3C (Sharp $p = 2$ vs. Odd-$p$ Ultrapower $I_\infty$ Dichotomy):**
1. At $p = 2$, `rcritToUltraPow 2 (toRCrit 2 0 (t^{1/2})) - diagUltra 2 (t^{1/2}) ∈ IInfUltra 2`;
2. For EVERY odd prime $p \ge 3$, `rcritToUltraPow p (toRCrit p 0 (t^{1/p})) - diagUltra p (t^{1/p}) ∉ IInfUltra p`
   (its leading term at stage $p^m$ sits at $\frac{2}{p} - \frac{1}{p^{p^m + 1}} < \frac{2}{p} \le 1 - \frac{1}{p}$,
   just outside the $2/p$-ball — even though its $(p-1)$-th power collapses into `IInfUltra p`!). -/
theorem rcritToUltraPow_tInvP_sub_IInf_dichotomy :
    (have _ : Fact (Nat.Prime 2) := ⟨by decide⟩;
      rcritToUltraPow 2 (toRCrit 2 0 (tInvPR1 2)) - diagUltra 2 (tInvPR1 2) ∈ IInfUltra 2) ∧
    (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      rcritToUltraPow p (toRCrit p 0 (tInvPR1 p)) - diagUltra p (tInvPR1 p) ∉ IInfUltra p) := by
  constructor
  · have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    have h := (rcritToUltraPow_tInvP_pow_pred_sub_mem_IInf 2).1
    have hβ : betaR1 2 = tInvPR1 2 := by
      rw [← tInvPR1_pow_pred_eq_betaR1 2]; simp
    simpa [hβ] using h
  · intro p _ hp3 hmem
    have hp_prime : p.Prime := Fact.out
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
    have hp3q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    have hp1 : (1 : ℚ) ≤ (p : ℚ) := by linarith
    obtain ⟨w, hw⟩ := hmem 0
    rw [rcritToUltraPow_toRCrit_zero] at hw
    induction w using Filter.Germ.inductionOn with
    | h fw =>
      have hev : ∀ᶠ m in (omegaUltra : Filter ℕ),
          asExtIter p (p ^ m) (tInvPR1 p) - tInvPR1 p = topEndR1 p 1 * fw m := Filter.Germ.coe_eq.mp hw
      obtain ⟨m, hm⟩ := hev.exists
      -- Compute the coefficient at `qStar := 2 / p - 1 / p^(p^m + 1) < 1 - 1/p`:
      -- RHS has coeff `0` (divisible by `topEndR1 p 1 = t^{1 - 1/p}`), while LHS has coeff `1 ≠ 0`!
      let step : ℚ := ((1 : ℚ) - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) ^ 1
      let qStar : ℚ := 1 / (p : ℚ) ^ 1 + step
      have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp_prime.pos
      have hstep_pos : 0 < step := by
        dsimp only [step]
        have hlt : (1 : ℚ) < (p : ℚ) ^ (p ^ m) := one_lt_pow₀ (by linarith) (by omega)
        have hdiv : (1 : ℚ) / (p : ℚ) ^ (p ^ m) < 1 := (div_lt_one (pow_pos hp_pos _)).mpr hlt
        exact div_pos (by linarith) (pow_pos hp_pos 1)
      have hqStar_lt_top : qStar < 1 - 1 / (p : ℚ) ^ 1 := by
        dsimp only [qStar, step]; rw [pow_one]
        have h2p : (2 : ℚ) / (p : ℚ) ≤ 1 - 1 / (p : ℚ) := by
          have : (3 : ℚ) / (p : ℚ) ≤ 1 := (div_le_one hp_pos).mpr hp3q
          linarith [show (2 : ℚ) / (p : ℚ) + 1 / (p : ℚ) = 3 / (p : ℚ) by ring]
        have hsub_pos : (0 : ℚ) < (1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) :=
          div_pos (div_pos one_pos (pow_pos hp_pos _)) hp_pos
        linarith [show 1 / (p : ℚ) + (1 - 1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) =
          2 / (p : ℚ) - (1 / (p : ℚ) ^ (p ^ m)) / (p : ℚ) by ring]
      have hqStar_lt1 : qStar < 1 := by
        linarith [div_pos one_pos (pow_pos hp_pos 1)]
      have htop_ge : R1ValGe p (1 - 1 / (p : ℚ) ^ 1) (topEndR1 p 1) := fun r _ hr => by
        unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hr.ne]
      have hrhs_zero : r1Coeff p qStar hqStar_lt1 (topEndR1 p 1 * fw m) = 0 := by
        have htop_mul : R1ValGe p (1 - 1 / (p : ℚ) ^ 1) (topEndR1 p 1 * fw m) := by
          simpa [add_zero] using r1ValGe_mul p htop_ge (r1ValGe_zero_all p (fw m))
        exact htop_mul qStar hqStar_lt1 hqStar_lt_top
      have hlhs_one : r1Coeff p qStar hqStar_lt1 (asExtIter p (p ^ m) (tInvPR1 p) - tInvPR1 p) = 1 := by
        rw [asExtIter_pow_prime_tInvP_eq_geom p m]
        have hsum_split : (∑ j ∈ Finset.range p, tInvPR1 p *
              (monomR1 p step (by linarith) (isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) ⟨1, p ^ m, by simp⟩) 1)) ^ j) -
            tInvPR1 p =
            ∑ j ∈ (Finset.range p).erase 0, tInvPR1 p *
              (monomR1 p step (by linarith) (isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) ⟨1, p ^ m, by simp⟩) 1)) ^ j := by
          have h0m : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_prime.pos
          rw [← Finset.add_sum_erase _ _ h0m, pow_zero, mul_one]; ring
        rw [hsum_split]
        have hcoeff_sum : ∀ (S : Finset ℕ) (g : ℕ → R1Quot p),
            r1Coeff p qStar hqStar_lt1 (∑ j ∈ S, g j) = ∑ j ∈ S, r1Coeff p qStar hqStar_lt1 (g j) := fun S g => by
          classical
          induction S using Finset.induction_on with
          | empty => simp [r1Coeff_zero]
          | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r1Coeff_add, ih]
        rw [hcoeff_sum, Finset.sum_eq_single 1]
        · rw [pow_one]; unfold tInvPR1 monomR1
          rw [← mkR1_mul, r1Coeff_mkR1, tQ, tQ, HahnSeries.single_mul_single, one_mul,
            HahnSeries.coeff_single, ite_eq_left rfl]
        · intro j hj hj1
          have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hj2 : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast (by omega : 2 ≤ j)
          unfold tInvPR1 monomR1
          rw [← mkR1_pow, ← mkR1_mul, r1Coeff_mkR1, tQ, tQ, HahnSeries.single_pow, one_pow,
            nsmul_eq_mul, HahnSeries.single_mul_single, one_mul, HahnSeries.coeff_single, ite_eq_right]
          dsimp only [qStar]; nlinarith
        · intro hnot
          exact absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩) hnot
      have hcon := congrArg (r1Coeff p qStar hqStar_lt1) hm
      rw [hlhs_one, hrhs_zero] at hcon
      exact one_ne_zero hcon

/-- **TARGET 3 — HEADLINE THEOREM 3D (All-Prime $2/p$-Ball Constant-Splitting Invariance & Odd-Prime Asymmetry):**
1. For EVERY prime $p \ge 2$, EVERY $\alpha \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$, and EVERY
   perturbation $\delta$ with `R1ValGe p (2 / p) δ`:
   - $\alpha + \delta \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$,
   - $(\alpha + \delta)^{p-1} = \alpha^{p-1}$ identically in `R1Quot p` (hence $H_{\alpha + \delta} = H_\alpha$!),
   - and the $2/p$-ball is `asExtEmbed p`-invariant (`R1ValGe p (2 / p) (asExtEmbed p δ)`)!
2. For EVERY odd prime $p \ge 3$: the $2/p$-ball is NONTRIVIAL ($\delta = t^{2/p} \neq 0$, so
   $t^{1/p} + t^{2/p} \neq t^{1/p}$ yet $(t^{1/p} + t^{2/p})^{p-1} = (t^{1/p})^{p-1}$),
   WHEREAS the $p$-th roots $s_1 = t^{1/p^2}$ and $s_2 = t^{1/p^2} + t^{2/p^2}$ DO distinguish
   $\delta$ via $(s_2)^{p-1} \neq (s_1)^{p-1}$ (coefficient $-1 \neq 0$ at $1/p < 1$)! -/
theorem R1_two_div_p_ball_const_splitting (p : ℕ) [Fact p.Prime] {α δ : R1Quot p}
    (hα : IsInvPElem p (R1Quot p) α) (hδ : R1ValGe p (2 / (p : ℚ)) δ) :
    IsInvPElem p (R1Quot p) (α + δ) ∧
    (α + δ) ^ (p - 1) = α ^ (p - 1) ∧
    (∀ c : R1Quot p, InHR1 p (α + δ) c ↔ InHR1 p α c) ∧
    R1ValGe p (2 / (p : ℚ)) (asExtEmbed p δ) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p hα
  change α = tInvPR1 p * (u : R1Quot p) at hu
  have ht_ge : R1ValGe p (1 / (p : ℚ)) (tInvPR1 p) := fun q _ hq =>
    (tInvPR1_leadingVal p).2 q (by simpa [pow_one] using hq)
  have hα_ge : R1ValGe p (1 / (p : ℚ)) α := by
    rw [hu]; simpa [add_zero] using r1ValGe_mul p ht_ge (r1ValGe_zero_all p _)
  -- Show `δ = tInvPR1 p * m` with `R1ValGe p (1/p) m`, so `α + δ = tInvPR1 p * (u + m)` where `u + m` is a unit!
  have ht_dvd_δ : tInvPR1 p ∣ δ := by
    rw [R1_dvd_iff_valGe]
    have ht_lt1 : 1 / (p : ℚ) ^ 1 < 1 := by
      rw [pow_one, div_lt_one hp_pos]; exact_mod_cast hp_prime.one_lt
    refine ⟨fun h0 => ((tInvPR1_leadingVal p).1 (h0 ▸ r1Coeff_zero p _ ht_lt1)).elim, fun a _ halead => ?_⟩
    rw [leadingVal_unique p halead (tInvPR1_leadingVal p), pow_one]
    exact r1ValGe_mono p (by have : (0 : ℚ) < 1 / (p : ℚ) := div_pos one_pos hp_pos; linarith [show (2 : ℚ) / (p : ℚ) = 1 / (p : ℚ) + 1 / (p : ℚ) by ring]) hδ
  obtain ⟨m, hm⟩ := ht_dvd_δ
  have hm0 : r1Coeff p 0 one_pos m = 0 := by
    by_contra hne
    have ht_lt1 : 1 / (p : ℚ) ^ 1 < 1 := by
      rw [pow_one, div_lt_one hp_pos]; exact_mod_cast hp_prime.one_lt
    have hmul := r1Coeff_mul_leading p (a := 1 / (p : ℚ) ^ 1) (b := 0) (ha1 := ht_lt1) (hb1 := one_pos)
      (by linarith) (fun q _ hq => (tInvPR1_leadingVal p).2 q hq) (r1ValGe_zero_all p m)
    have htc : r1Coeff p (1 / (p : ℚ) ^ 1) ht_lt1 (tInvPR1 p) = 1 := by
      unfold tInvPR1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
    have hδ0 : r1Coeff p (1 / (p : ℚ) ^ 1) ht_lt1 δ = 0 :=
      hδ (1 / (p : ℚ) ^ 1) ht_lt1 (by rw [pow_one]; linarith [div_pos one_pos hp_pos, show (2 : ℚ) / (p : ℚ) = 1 / (p : ℚ) + 1 / (p : ℚ) by ring])
    simp only [← hm, add_zero, htc, one_mul] at hmul
    exact hne (hmul.symm.trans hδ0)
  have hu_add_m_unit : IsUnit ((u : R1Quot p) + m) := by
    apply r1_isUnit_of_coeff_zero_ne_zero p
    rw [r1Coeff_add, hm0, add_zero]
    intro h0
    have h1 : r1Coeff p 0 one_pos ((u : R1Quot p) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) = 1 := by
      rw [Units.mul_inv]; change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
    rw [r1Coeff_zero_mul, h0, zero_mul] at h1; exact zero_ne_one h1
  have hinv_add : IsInvPElem p (R1Quot p) (α + δ) := by
    have hfac : α + δ = tInvPR1 p * ((u : R1Quot p) + m) := by rw [hu, hm]; ring
    rw [hfac]
    have ht := tInvPR1_isInvPElem p
    refine ⟨fun h0 => ht.1 (hu_add_m_unit.mul_left_eq_zero.mp h0),
      by rw [mul_pow, ht.2.1, zero_mul], fun y hy => ?_⟩
    obtain ⟨q, rfl⟩ := ht.2.2 y hy
    let v : (R1Quot p)ˣ := hu_add_m_unit.unit
    refine ⟨((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) * q, ?_⟩
    have hv_eq : (v : R1Quot p) = (u : R1Quot p) + m := rfl
    rw [← hv_eq]
    calc tInvPR1 p * q = tInvPR1 p * ((v : R1Quot p) * ((v⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * q := by
            rw [Units.mul_inv, mul_one]
      _ = tInvPR1 p * (v : R1Quot p) * (((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) * q) := by ring
  have hpow_eq : (α + δ) ^ (p - 1) = α ^ (p - 1) := by
    rw [add_comm, add_pow, Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_le : j ≤ p - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply (r1ValGe_one_iff_eq_zero p).mp
      have h1 := r1ValGe_pow p hδ j
      have h2 := r1ValGe_pow p hα_ge (p - 1 - j)
      have h12 := r1ValGe_mul p h1 h2
      have h123 := r1ValGe_mul p h12 (r1ValGe_zero_all p (((p - 1).choose j : ℕ) : R1Quot p))
      rw [add_zero] at h123
      have hge1 : (1 : ℚ) ≤ (j : ℚ) * (2 / (p : ℚ)) + ((p - 1 - j : ℕ) : ℚ) * (1 / (p : ℚ)) := by
        have hcast : ((p - 1 - j : ℕ) : ℚ) = (p : ℚ) - 1 - (j : ℚ) := by
          rw [Nat.cast_sub hj_le, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
        rw [hcast]
        have hsimp : (j : ℚ) * (2 / (p : ℚ)) + ((p : ℚ) - 1 - (j : ℚ)) * (1 / (p : ℚ)) =
            ((p : ℚ) - 1 + (j : ℚ)) / (p : ℚ) := by field_simp [hp_pos.ne']; ring
        rw [hsimp, one_le_div hp_pos]
        have hjq : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
        linarith
      exact r1ValGe_mono p hge1 h123
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
  have hemb_ge : R1ValGe p (2 / (p : ℚ)) (asExtEmbed p δ) := by
    by_cases hδ0 : δ = 0
    · rw [hδ0, map_zero]; exact r1ValGe_zero p _
    · obtain ⟨a, ha1, _, _, halead⟩ := exists_leadingVal_of_ne_zero p hδ0
      have ha_ge : 2 / (p : ℚ) ≤ a := by
        by_contra hlt; exact halead.1 (hδ a ha1 (not_le.mp hlt))
      have hemb_lead := (asExtEmbed_preserves_leadingVal p δ).mpr halead
      intro q _ hqlt
      exact hemb_lead.2 q (lt_of_lt_of_le hqlt ha_ge)
  exact ⟨hinv_add, hpow_eq, fun c => by unfold InHR1; rw [hpow_eq], hemb_ge⟩

theorem R1_odd_prime_two_div_p_asymmetry (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ (δ s₁ s₂ : R1Quot p),
      δ ≠ 0 ∧ R1ValGe p (2 / (p : ℚ)) δ ∧
      (tInvPR1 p + δ) ^ (p - 1) = (tInvPR1 p) ^ (p - 1) ∧
      s₁ ^ p = tInvPR1 p ∧ s₂ ^ p = tInvPR1 p + δ ∧
      s₂ ^ (p - 1) ≠ s₁ ^ (p - 1) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp3q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  let δ : R1Quot p := monomR1 p (2 / (p : ℚ)) (by positivity) ⟨2, 1, by simp⟩
  let s₁ : R1Quot p := monomR1 p (1 / (p : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w10 p 2)
  let s_pert : R1Quot p := monomR1 p (2 / (p : ℚ) ^ 2) (by positivity) ⟨2, 2, by simp⟩
  let s₂ : R1Quot p := s₁ + s_pert
  have h2p_lt1 : (2 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hc := congrArg (r1Coeff p (2 / (p : ℚ)) h2p_lt1) h0
    rw [r1Coeff_zero] at hc; dsimp only [δ] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  have hδ_ge : R1ValGe p (2 / (p : ℚ)) δ := fun q _ hq => by
    dsimp only [δ]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]
  have hs1_p : s₁ ^ p = tInvPR1 p := by
    dsimp only [s₁, tInvPR1]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have heq : (p : ℚ) * (1 / (p : ℚ) ^ 2) = 1 / (p : ℚ) ^ 1 := by
      rw [sq, pow_one]; field_simp [hp_pos.ne']
    rw [heq]; exact truncEq_refl _
  have hspert_p : s_pert ^ p = δ := by
    dsimp only [s_pert, δ]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have heq : (p : ℚ) * (2 / (p : ℚ) ^ 2) = 2 / (p : ℚ) := by
      rw [sq]; field_simp [hp_pos.ne']
    rw [heq]; exact truncEq_refl _
  have hs2_p : s₂ ^ p = tInvPR1 p + δ := by
    dsimp only [s₂]; rw [add_pow_char, hs1_p, hspert_p]
  have hs_ne : s₂ ^ (p - 1) ≠ s₁ ^ (p - 1) := by
    intro heq
    have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    have hcoeff := congrArg (r1Coeff p (1 / (p : ℚ)) h1p_lt1) heq
    have hcoeff_sum : ∀ (S : Finset ℕ) (g : ℕ → R1Quot p),
        r1Coeff p (1 / (p : ℚ)) h1p_lt1 (∑ j ∈ S, g j) = ∑ j ∈ S, r1Coeff p (1 / (p : ℚ)) h1p_lt1 (g j) := fun S g => by
      classical
      induction S using Finset.induction_on with
      | empty => simp [r1Coeff_zero]
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r1Coeff_add, ih]
    -- RHS coeff at `1/p`: `s₁^(p-1) = t^{(p-1)/p^2}` and `(p-1)/p^2 < 1/p`, so coeff is `0`!
    have hrhs0 : r1Coeff p (1 / (p : ℚ)) h1p_lt1 (s₁ ^ (p - 1)) = 0 := by
      dsimp only [s₁]; unfold monomR1
      rw [← mkR1_pow, r1Coeff_mkR1, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
        HahnSeries.coeff_single, ite_eq_right]
      have hlt : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 2) < 1 / (p : ℚ) := by
        rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one, sq]
        have h1 : ((p : ℚ) - 1) * (1 / ((p : ℚ) * (p : ℚ))) = (p - 1) / ((p : ℚ) * (p : ℚ)) := by ring
        rw [h1, div_lt_div_iff₀ (mul_pos hp_pos hp_pos) hp_pos]; nlinarith
      exact hlt.ne'
    -- LHS coeff at `1/p`: in `(s_pert + s₁)^(p-1)`, ONLY `j = 1` hits `(p - 1 + 1)/p^2 = 1/p`, with coeff `(p - 1 : ZMod p) = -1 ≠ 0`!
    have hlhs_ne : r1Coeff p (1 / (p : ℚ)) h1p_lt1 (s₂ ^ (p - 1)) = ((p - 1 : ℕ) : ZMod p) := by
      dsimp only [s₂]; rw [add_comm, add_pow, hcoeff_sum]
      rw [Finset.sum_eq_single 1]
      · simp only [pow_one, Nat.choose_one_right]
        have hnat_sc : ∀ n : ℕ, (n : R1Quot p) = mkScalar p (n : ZMod p) := fun n => by
          induction n with
          | zero => simp [mkScalar_zero]
          | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
        rw [hnat_sc]
        dsimp only [s_pert, s₁]; unfold monomR1 mkScalar
        rw [← mkR1_pow, ← mkR1_mul, ← mkR1_mul, r1Coeff_mkR1, tQ, tQ, HahnSeries.single_pow,
          one_pow, nsmul_eq_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          one_mul, one_mul, add_zero, HahnSeries.coeff_single, ite_eq_left]
        rw [Nat.cast_sub (by omega : 1 ≤ p - 1), Nat.cast_sub hp_prime.one_le, Nat.cast_one, sq]
        field_simp [hp_pos.ne']; ring
      · intro j hj hj1
        have hj_le : j ≤ p - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hnat_sc : ∀ n : ℕ, (n : R1Quot p) = mkScalar p (n : ZMod p) := fun n => by
          induction n with
          | zero => simp [mkScalar_zero]
          | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
        rw [hnat_sc]
        dsimp only [s_pert, s₁]; unfold monomR1 mkScalar
        rw [← mkR1_pow, ← mkR1_pow, ← mkR1_mul, ← mkR1_mul, r1Coeff_mkR1, tQ, tQ,
          HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow, nsmul_eq_mul, nsmul_eq_mul,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, one_mul, add_zero,
          HahnSeries.coeff_single, ite_eq_right]
        intro hEq
        have hcast : ((p - 1 - j : ℕ) : ℚ) = (p : ℚ) - 1 - (j : ℚ) := by
          rw [Nat.cast_sub hj_le, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
        rw [hcast] at hEq
        have hmul := congrArg (· * (p : ℚ) ^ 2) hEq
        have hL : ((j : ℚ) * (2 / (p : ℚ) ^ 2) + ((p : ℚ) - 1 - (j : ℚ)) * (1 / (p : ℚ) ^ 2)) * (p : ℚ) ^ 2 =
            (p : ℚ) - 1 + (j : ℚ) := by field_simp [(pow_pos hp_pos 2).ne']; ring
        have hR : 1 / (p : ℚ) * (p : ℚ) ^ 2 = (p : ℚ) := by rw [sq]; field_simp [hp_pos.ne']
        rw [hL, hR] at hmul
        have hj_eq : (j : ℚ) = 1 := by linarith
        exact hj1 (by exact_mod_cast hj_eq)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hlhs_ne, hrhs0] at hcoeff
    rw [Nat.cast_sub hp_prime.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub] at hcoeff
    exact neg_ne_zero.mpr one_ne_zero hcoeff
  exact ⟨δ, s₁, s₂, hδ_ne, hδ_ge, (R1_two_div_p_ball_const_splitting p (tInvPR1_isInvPElem p) hδ_ge).2.1,
    hs1_p, hs2_p, hs_ne⟩

end PowerOfPIInfAndOddPGap

/-! ## Section 5 (Target 3B): Exact $p = 3$ `CritStep3Rel` & All-Prime Tame $E_n^{(p)}$ Orthogonality -/

section CritStep3AndTameEn

/-! ### Part 5A: Exact $p = 3$ `CritStep3Rel` in `R1Quot 3` & `RCrit 3` + Sharp Counterexample -/

/-- Pure-ring definable predicate of AS-split `IsInvPElem 3` elements:
`IsInvPElem 3 R a ∧ ∃ z : R, z^3 - a^2 * z = 1`. -/
def SplitIsInv3 (R : Type*) [CommRing R] (a : R) : Prop :=
  IsInvPElem 3 R a ∧ ∃ z : R, z ^ 3 - a ^ 2 * z = 1

/-- Pure-ring definable $p = 3$ critical-step relation:
`CritStep3Rel R b a := ∃ s : R, s^3 = b ∧ a = b * (1 + s^2)`. -/
def CritStep3Rel (R : Type*) [CommRing R] (b a : R) : Prop :=
  ∃ s : R, s ^ 3 = b ∧ a = b * (1 + s ^ 2)

private theorem critStep3_of_char3 {R : Type*} [CommRing R]
    (hadd3 : ∀ x : R, x + x + x = 0)
    (hfrob : ∀ x : R, ∃ s : R, s ^ 3 = x)
    (huniq_step : ∀ a d : R, IsInvPElem 3 R a → d ^ 3 = a ^ 2 * d → d ^ 3 = 0) :
    (∀ b : R, IsInvPElem 3 R b →
      (∃ a : R, CritStep3Rel R b a) ∧
      (∀ a : R, CritStep3Rel R b a → SplitIsInv3 R a) ∧
      (∀ a₁ a₂ : R, CritStep3Rel R b a₁ → CritStep3Rel R b a₂ →
        a₁ ^ 2 = a₂ ^ 2 ∧ b ^ 2 ∣ (a₁ - a₂))) ∧
    (∀ a : R, SplitIsInv3 R a →
      (∃ b a' : R, IsInvPElem 3 R b ∧ CritStep3Rel R b a' ∧
        a' ^ 2 = a ^ 2 ∧ b ^ 2 ∣ (a' - a)) ∧
      (∀ b₁ b₂ a₁ a₂ : R,
        IsInvPElem 3 R b₁ → CritStep3Rel R b₁ a₁ → a₁ ^ 2 = a ^ 2 →
        IsInvPElem 3 R b₂ → CritStep3Rel R b₂ a₂ → a₂ ^ 2 = a ^ 2 →
        b₁ ^ 2 = b₂ ^ 2)) := by
  have h3mul : ∀ x : R, 3 * x = 0 := fun x => by
    calc (3 : R) * x = x + x + x := by ring
      _ = 0 := hadd3 x
  have hcube_add : ∀ x y : R, (x + y) ^ 3 = x ^ 3 + y ^ 3 := fun x y => by
    calc (x + y) ^ 3 = x ^ 3 + y ^ 3 + 3 * (x ^ 2 * y + x * y ^ 2) := by ring
      _ = x ^ 3 + y ^ 3 := by rw [h3mul, add_zero]
  have hcube_sub : ∀ x y : R, (x - y) ^ 3 = x ^ 3 - y ^ 3 := fun x y => by
    calc (x - y) ^ 3 = x ^ 3 - y ^ 3 + 3 * (x * y ^ 2 - x ^ 2 * y) := by ring
      _ = x ^ 3 - y ^ 3 := by rw [h3mul, add_zero]
  constructor
  · intro b hb
    obtain ⟨s₀, hs₀⟩ := hfrob b
    refine ⟨⟨b * (1 + s₀ ^ 2), s₀, hs₀, rfl⟩, ?_, ?_⟩
    · rintro a ⟨s, hs, rfl⟩
      -- Explicit inverse `(1 + s^2) * (1 - s^2 + s^4 - s^6 + s^8) = 1` since `s^10 = (s^3)^3 * s = b^3 * s = 0`!
      have hunit : (1 + s ^ 2) * (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8) = 1 := by
        have hs10 : s ^ 10 = 0 := by
          calc s ^ 10 = (s ^ 3) ^ 3 * s := by ring
            _ = b ^ 3 * s := by rw [hs]
            _ = 0 := by rw [hb.2.1, zero_mul]
        calc (1 + s ^ 2) * (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8) = 1 + s ^ 10 := by ring
          _ = 1 := by rw [hs10, add_zero]
      have ha_inv : IsInvPElem 3 R (b * (1 + s ^ 2)) := by
        refine ⟨?_, by rw [mul_pow, hb.2.1, zero_mul], fun y hy => ?_⟩
        · intro h0; apply hb.1
          have hm := congrArg (· * (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8)) h0
          rw [zero_mul, mul_assoc, hunit, mul_one] at hm; exact hm
        · obtain ⟨q, rfl⟩ := hb.2.2 y hy
          refine ⟨(1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8) * q, ?_⟩
          calc b * q = b * 1 * q := by rw [mul_one]
            _ = b * ((1 + s ^ 2) * (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8)) * q := by rw [hunit]
            _ = b * (1 + s ^ 2) * ((1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8) * q) := by ring
      -- Explicit AS witness `z := 1 + s^2` solving `z^3 - (b*(1+s^2))^2 * z = 1`!
      refine ⟨ha_inv, 1 + s ^ 2, ?_⟩
      have hz3 : (1 + s ^ 2) ^ 3 = 1 + b ^ 2 := by
        rw [hcube_add, one_pow]
        have hs6 : (s ^ 2) ^ 3 = b ^ 2 := by
          calc (s ^ 2) ^ 3 = (s ^ 3) ^ 2 := by ring
            _ = b ^ 2 := by rw [hs]
        rw [hs6]
      have hterm : (b * (1 + s ^ 2)) ^ 2 * (1 + s ^ 2) = b ^ 2 := by
        calc (b * (1 + s ^ 2)) ^ 2 * (1 + s ^ 2) = b ^ 2 * (1 + s ^ 2) ^ 3 := by ring
          _ = b ^ 2 * (1 + b ^ 2) := by rw [hz3]
          _ = b ^ 2 + b ^ 3 * b := by ring
          _ = b ^ 2 := by rw [hb.2.1, zero_mul, add_zero]
      rw [hz3, hterm]; ring
    · rintro a₁ a₂ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
      have hdiff3 : (s₁ - s₂) ^ 3 = 0 := by rw [hcube_sub, hs₁, hs₂, sub_self]
      obtain ⟨r, hr⟩ := hb.2.2 (s₁ - s₂) hdiff3
      have hdiff_a : b * (1 + s₁ ^ 2) - b * (1 + s₂ ^ 2) = b ^ 2 * (r * (s₁ + s₂)) := by
        have hs12 : s₁ ^ 2 - s₂ ^ 2 = (s₁ - s₂) * (s₁ + s₂) := by ring
        calc b * (1 + s₁ ^ 2) - b * (1 + s₂ ^ 2) = b * (s₁ ^ 2 - s₂ ^ 2) := by ring
          _ = b * ((s₁ - s₂) * (s₁ + s₂)) := by rw [hs12]
          _ = b * (b * r * (s₁ + s₂)) := by rw [hr]
          _ = b ^ 2 * (r * (s₁ + s₂)) := by ring
      refine ⟨?_, ⟨r * (s₁ + s₂), hdiff_a⟩⟩
      apply eq_of_sub_eq_zero
      calc (b * (1 + s₁ ^ 2)) ^ 2 - (b * (1 + s₂ ^ 2)) ^ 2
          = (b * (1 + s₁ ^ 2) - b * (1 + s₂ ^ 2)) * (b * (1 + s₁ ^ 2) + b * (1 + s₂ ^ 2)) := by ring
        _ = (b ^ 2 * (r * (s₁ + s₂))) * (b * (1 + s₁ ^ 2) + b * (1 + s₂ ^ 2)) := by rw [hdiff_a]
        _ = b ^ 3 * (r * (s₁ + s₂) * ((1 + s₁ ^ 2) + (1 + s₂ ^ 2))) := by ring
        _ = 0 := by rw [hb.2.1, zero_mul]
  · intro a ⟨ha, z₀, hz₀⟩
    constructor
    · let w : R := z₀ - 1
      have hw3 : w ^ 3 = a ^ 2 * (1 + w) := by
        dsimp only [w]; rw [hcube_sub, one_pow]
        have h1 : 1 + (z₀ - 1) = z₀ := by ring
        rw [h1]; linear_combination hz₀
      have hw6 : w ^ 6 = 0 := by
        calc w ^ 6 = (w ^ 3) ^ 2 := by ring
          _ = (a ^ 2 * (1 + w)) ^ 2 := by rw [hw3]
          _ = a ^ 3 * (a * (1 + w) ^ 2) := by ring
          _ = 0 := by rw [ha.2.1, zero_mul]
      let uInv : R := 1 - w + w ^ 2 - w ^ 3 + w ^ 4 - w ^ 5
      have hunit : (1 + w) * uInv = 1 := by
        dsimp only [uInv]
        calc (1 + w) * (1 - w + w ^ 2 - w ^ 3 + w ^ 4 - w ^ 5) = 1 - w ^ 6 := by ring
          _ = 1 := by rw [hw6, sub_zero]
      let b₀ : R := a * uInv
      have hb₀_mul : b₀ * (1 + w) = a := by
        dsimp only [b₀]; rw [mul_assoc, mul_comm uInv (1 + w), hunit, mul_one]
      have hb₀_inv : IsInvPElem 3 R b₀ := by
        refine ⟨?_, by dsimp only [b₀]; rw [mul_pow, ha.2.1, zero_mul], fun y hy => ?_⟩
        · intro h0; apply ha.1; rw [← hb₀_mul, h0, zero_mul]
        · obtain ⟨q, rfl⟩ := ha.2.2 y hy
          refine ⟨(1 + w) * q, ?_⟩
          rw [← mul_assoc, hb₀_mul]
      have hb₀_sq : b₀ ^ 2 = w ^ 3 := by
        have h1 : b₀ ^ 2 * (1 + w) ^ 3 = w ^ 3 := by
          calc b₀ ^ 2 * (1 + w) ^ 3 = (b₀ * (1 + w)) ^ 2 * (1 + w) := by ring
            _ = a ^ 2 * (1 + w) := by rw [hb₀_mul]
            _ = w ^ 3 := hw3.symm
        have h2 : b₀ ^ 2 * (1 + w) ^ 3 = b₀ ^ 2 := by
          rw [hcube_add, one_pow, hw3, mul_add, mul_one]
          have hkill : b₀ ^ 2 * (a ^ 2 * (1 + w)) = 0 := by
            dsimp only [b₀]
            calc (a * uInv) ^ 2 * (a ^ 2 * (1 + w)) = a ^ 3 * (a * uInv ^ 2 * (1 + w)) := by ring
              _ = 0 := by rw [ha.2.1, zero_mul]
          rw [hkill, add_zero]
        exact h2.symm.trans h1
      obtain ⟨s₀, hs₀⟩ := hfrob b₀
      let a' : R := b₀ * (1 + s₀ ^ 2)
      have hdiff3 : (s₀ ^ 2 - w) ^ 3 = 0 := by
        rw [hcube_sub]
        have hs6 : (s₀ ^ 2) ^ 3 = b₀ ^ 2 := by
          calc (s₀ ^ 2) ^ 3 = (s₀ ^ 3) ^ 2 := by ring
            _ = b₀ ^ 2 := by rw [hs₀]
        rw [hs6, hb₀_sq, sub_self]
      obtain ⟨r, hr⟩ := hb₀_inv.2.2 (s₀ ^ 2 - w) hdiff3
      have hdiff_a' : a' - a = b₀ ^ 2 * r := by
        dsimp only [a']; rw [← hb₀_mul]
        calc b₀ * (1 + s₀ ^ 2) - b₀ * (1 + w) = b₀ * (s₀ ^ 2 - w) := by ring
          _ = b₀ * (b₀ * r) := by rw [hr]
          _ = b₀ ^ 2 * r := by ring
      have hsq_eq : a' ^ 2 = a ^ 2 := by
        apply eq_of_sub_eq_zero
        calc a' ^ 2 - a ^ 2 = (a' - a) * (a' + a) := by ring
          _ = (b₀ ^ 2 * r) * (b₀ * (1 + s₀ ^ 2) + b₀ * (1 + w)) := by rw [hdiff_a', ← hb₀_mul]
          _ = b₀ ^ 3 * (r * ((1 + s₀ ^ 2) + (1 + w))) := by ring
          _ = 0 := by rw [hb₀_inv.2.1, zero_mul]
      exact ⟨b₀, a', hb₀_inv, ⟨s₀, hs₀, rfl⟩, hsq_eq, ⟨r, hdiff_a'⟩⟩
    · rintro b₁ b₂ a₁ a₂ hb₁ ⟨s₁, hs₁, rfl⟩ ha₁_sq hb₂ ⟨s₂, hs₂, rfl⟩ ha₂_sq
      -- Both `z₁ := 1 + s₁^2` and `z₂ := 1 + s₂^2` solve `z^3 - a^2 * z = 1`!
      have hsol : ∀ (b s : R), IsInvPElem 3 R b → s ^ 3 = b → (b * (1 + s ^ 2)) ^ 2 = a ^ 2 →
          (1 + s ^ 2) ^ 3 = 1 + b ^ 2 ∧ (1 + s ^ 2) ^ 3 - a ^ 2 * (1 + s ^ 2) = 1 := by
        intro b s hb hs hsq
        have hz3 : (1 + s ^ 2) ^ 3 = 1 + b ^ 2 := by
          rw [hcube_add, one_pow]
          have hs6 : (s ^ 2) ^ 3 = b ^ 2 := by calc (s ^ 2) ^ 3 = (s ^ 3) ^ 2 := by ring
            _ = b ^ 2 := by rw [hs]
          rw [hs6]
        refine ⟨hz3, ?_⟩
        rw [← hsq]
        have hterm : (b * (1 + s ^ 2)) ^ 2 * (1 + s ^ 2) = b ^ 2 := by
          calc (b * (1 + s ^ 2)) ^ 2 * (1 + s ^ 2) = b ^ 2 * (1 + s ^ 2) ^ 3 := by ring
            _ = b ^ 2 * (1 + b ^ 2) := by rw [hz3]
            _ = b ^ 2 + b ^ 3 * b := by ring
            _ = b ^ 2 := by rw [hb.2.1, zero_mul, add_zero]
        rw [hz3, hterm]; ring
      obtain ⟨hz1_cube, hz1_sol⟩ := hsol b₁ s₁ hb₁ hs₁ ha₁_sq
      obtain ⟨hz2_cube, hz2_sol⟩ := hsol b₂ s₂ hb₂ hs₂ ha₂_sq
      have hd_eq : ((1 + s₁ ^ 2) - (1 + s₂ ^ 2)) ^ 3 = a ^ 2 * ((1 + s₁ ^ 2) - (1 + s₂ ^ 2)) := by
        rw [hcube_sub]; linear_combination hz1_sol - hz2_sol
      have hd0 := huniq_step a ((1 + s₁ ^ 2) - (1 + s₂ ^ 2)) ha hd_eq
      rw [hcube_sub, hz1_cube, hz2_cube] at hd0
      exact eq_of_sub_eq_zero (by linear_combination hd0)

private theorem r1_char3_step_cube_zero (a d : R1Quot 3)
    (ha : IsInvPElem 3 (R1Quot 3) a) (hd : d ^ 3 = a ^ 2 * d) : d ^ 3 = 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_contra hne
  have hd_ne : d ≠ 0 := fun h0 => hne (by rw [h0]; simp)
  obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero 3 hd_ne
  have h3q_lt1 : 3 * q < 1 := by
    by_contra hge
    have hd_ge : R1ValGe 3 ((1 : ℚ) / 3) d := fun r _ hr => hlead.2 r (by linarith)
    have hcube_ge : R1ValGe 3 1 (d ^ 3) := by
      have h := r1ValGe_pow 3 hd_ge 3
      rwa [show ((3 : ℕ) : ℚ) * ((1 : ℚ) / 3) = 1 by norm_num] at h
    exact hne ((r1ValGe_one_iff_eq_zero 3).mp hcube_ge)
  have ha2_ge : R1ValGe 3 ((2 : ℚ) / 3) (a ^ 2) := by
    have h := (invPElem_R1_pow_pred_leadingVal 3 ha).1
    simpa [show ((3 : ℚ) - 1) / (3 : ℚ) = (2 : ℚ) / 3 by norm_num] using h
  have hd_ge : R1ValGe 3 q d := fun r _ hr => hlead.2 r hr
  have had_zero : r1Coeff 3 (3 * q) h3q_lt1 (a ^ 2 * d) = 0 :=
    r1ValGe_mul 3 ha2_ge hd_ge (3 * q) h3q_lt1 (by linarith)
  rw [← hd] at had_zero
  obtain ⟨fd, hfd⟩ := Quotient.exists_rep d
  have hfd_in : InR1 3 fd.1 := fd.2
  have hd_mk : d = mkR1 3 fd.1 hfd_in := hfd.symm
  rw [hd_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime 3 fd.1 (3 * q)] at had_zero
  have hdiv : (3 : ℚ) * q / ((3 : ℕ) : ℚ) = q := by norm_num
  rw [hdiv] at had_zero
  exact hlead.1 (by rwa [hd_mk, r1Coeff_mkR1])

/-- **TARGET 3 — HEADLINE THEOREM 3E (Exact $p = 3$ `CritStep3Rel` Bijection on Squares Mod the $2/3$-Ball in BOTH `R1Quot 3` and `RCrit 3`):**
For EVERY $b \in \mathrm{IsInvPElem}\,3\,R$ ($R \in \{\mathrm{R1Quot}\,3, \mathrm{RCrit}\,3\}$):
1. Taking $s^3 = b$, $a := b(1 + s^2)$ satisfies `SplitIsInv3 R a` via explicit $z = 1 + s^2$ solving $z^3 - a^2 z = 1$;
2. $a^2$ is UNIQUELY determined by $b$, and $a$ is unique modulo the $2/3$-ball ($b^2 \mid (a_1 - a_2)$);
3. Conversely, every $a \in \mathrm{SplitIsInv3}\,R$ arises up to $a^2$ (and mod the $2/3$-ball $b^2 \mid (a' - a)$) from some $b \in \mathrm{IsInvPElem}\,3\,R$ whose square $b^2$ is UNIQUELY determined by $a$! -/
theorem critStep3_R1_and_RCrit :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ((∀ b : R1Quot 3, IsInvPElem 3 (R1Quot 3) b →
        (∃ a : R1Quot 3, CritStep3Rel (R1Quot 3) b a) ∧
        (∀ a : R1Quot 3, CritStep3Rel (R1Quot 3) b a → SplitIsInv3 (R1Quot 3) a) ∧
        (∀ a₁ a₂ : R1Quot 3, CritStep3Rel (R1Quot 3) b a₁ → CritStep3Rel (R1Quot 3) b a₂ →
          a₁ ^ 2 = a₂ ^ 2 ∧ b ^ 2 ∣ (a₁ - a₂))) ∧
      (∀ a : R1Quot 3, SplitIsInv3 (R1Quot 3) a →
        (∃ b a' : R1Quot 3, IsInvPElem 3 (R1Quot 3) b ∧ CritStep3Rel (R1Quot 3) b a' ∧
          a' ^ 2 = a ^ 2 ∧ b ^ 2 ∣ (a' - a)) ∧
        (∀ b₁ b₂ a₁ a₂ : R1Quot 3,
          IsInvPElem 3 (R1Quot 3) b₁ → CritStep3Rel (R1Quot 3) b₁ a₁ → a₁ ^ 2 = a ^ 2 →
          IsInvPElem 3 (R1Quot 3) b₂ → CritStep3Rel (R1Quot 3) b₂ a₂ → a₂ ^ 2 = a ^ 2 →
          b₁ ^ 2 = b₂ ^ 2))) ∧
    ((∀ b : RCrit 3, IsInvPElem 3 (RCrit 3) b →
        (∃ a : RCrit 3, CritStep3Rel (RCrit 3) b a) ∧
        (∀ a : RCrit 3, CritStep3Rel (RCrit 3) b a → SplitIsInv3 (RCrit 3) a) ∧
        (∀ a₁ a₂ : RCrit 3, CritStep3Rel (RCrit 3) b a₁ → CritStep3Rel (RCrit 3) b a₂ →
          a₁ ^ 2 = a₂ ^ 2 ∧ b ^ 2 ∣ (a₁ - a₂))) ∧
      (∀ a : RCrit 3, SplitIsInv3 (RCrit 3) a →
        (∃ b a' : RCrit 3, IsInvPElem 3 (RCrit 3) b ∧ CritStep3Rel (RCrit 3) b a' ∧
          a' ^ 2 = a ^ 2 ∧ b ^ 2 ∣ (a' - a)) ∧
        (∀ b₁ b₂ a₁ a₂ : RCrit 3,
          IsInvPElem 3 (RCrit 3) b₁ → CritStep3Rel (RCrit 3) b₁ a₁ → a₁ ^ 2 = a ^ 2 →
          IsInvPElem 3 (RCrit 3) b₂ → CritStep3Rel (RCrit 3) b₂ a₂ → a₂ ^ 2 = a ^ 2 →
          b₁ ^ 2 = b₂ ^ 2))) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hadd3_R1 : ∀ x : R1Quot 3, x + x + x = 0 := by
    have _ : CharP (R1Quot 3) 3 := R1Quot_charP 3
    intro x
    have h3 : (3 : R1Quot 3) = 0 := CharP.cast_eq_zero (R1Quot 3) 3
    calc x + x + x = (3 : R1Quot 3) * x := by ring
      _ = 0 := by rw [h3, zero_mul]
  have hadd3_RCrit : ∀ x : RCrit 3, x + x + x = 0 := by
    intro x; obtain ⟨n, u, rfl⟩ := exists_toRCrit 3 x
    rw [← map_add, ← map_add, hadd3_R1, map_zero]
  refine ⟨critStep3_of_char3 hadd3_R1 (R1_frobenius_surjective 3) r1_char3_step_cube_zero,
    critStep3_of_char3 hadd3_RCrit (RCrit_frobenius_surjective 3) ?_⟩
  intro a d ha hd
  obtain ⟨na, ua, rfl⟩ := exists_toRCrit 3 a
  obtain ⟨nd, ud, rfl⟩ := exists_toRCrit 3 d
  let K := max na nd
  let va := asExtIter 3 (K - na) ua
  let vd := asExtIter 3 (K - nd) ud
  have h1 : toRCrit 3 na ua = toRCrit 3 K va := by
    change mkRCrit 3 na ua = mkRCrit 3 K va
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero, va]⟩
  have h2 : toRCrit 3 nd ud = toRCrit 3 K vd := by
    change mkRCrit 3 nd ud = mkRCrit 3 K vd
    rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero, vd]⟩
  rw [h1] at ha hd; rw [h2] at hd ⊢
  have hva : IsInvPElem 3 (R1Quot 3) va := isInvPElem_R1_of_toRCrit 3 K ha
  have hvd : vd ^ 3 = va ^ 2 * vd := toRCrit_injective 3 K (by simpa only [map_pow, map_mul] using hd)
  rw [← map_pow, r1_char3_step_cube_zero va vd hva hvd, map_zero]

/-- **Sharp Counterexample to Literal $p = 3$ Surjectivity (Why $p = 3$ Lives Mod the $2/3$-Ball, Unlike $p = 2$!):**
The element $a := t^{1/3} + t^{5/9} + t^{2/3} \in \mathrm{R1Quot}\,3$ lies in `SplitIsInv3 (R1Quot 3)`,
YET there is NO $s \in \mathrm{R1Quot}\,3$ satisfying $s^3(1 + s^2) = a$ identically mod $t$
(because the $t^{2/3}$ coefficient of $(t^{1/9} + c t^{2/9} + \dots)^3(1 + (t^{1/9} + c t^{2/9} + \dots)^2)$
equals $c^3 + 2 c = 3 c = 0 \in \mathbb{F}_3$ for ALL $c \in \mathbb{F}_3$)! -/
theorem R1_p3_split_no_exact_critStep3 :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let a : R1Quot 3 :=
      monomR1 3 (1 / 3 : ℚ) (by norm_num) ⟨1, 1, by simp⟩ +
      monomR1 3 (5 / 9 : ℚ) (by norm_num) ⟨5, 2, by norm_num⟩ +
      monomR1 3 (2 / 3 : ℚ) (by norm_num) ⟨2, 1, by simp⟩
    SplitIsInv3 (R1Quot 3) a ∧ ¬ ∃ s : R1Quot 3, s ^ 3 * (1 + s ^ 2) = a := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : CharP (R1Quot 3) 3 := R1Quot_charP 3
  let t19 : R1Quot 3 := monomR1 3 (1 / 9 : ℚ) (by norm_num) ⟨1, 2, by norm_num⟩
  let t29 : R1Quot 3 := monomR1 3 (2 / 9 : ℚ) (by norm_num) ⟨2, 2, by norm_num⟩
  let t13 : R1Quot 3 := monomR1 3 (1 / 3 : ℚ) (by norm_num) ⟨1, 1, by simp⟩
  let t49 : R1Quot 3 := monomR1 3 (4 / 9 : ℚ) (by norm_num) ⟨4, 2, by norm_num⟩
  let t59 : R1Quot 3 := monomR1 3 (5 / 9 : ℚ) (by norm_num) ⟨5, 2, by norm_num⟩
  let t23 : R1Quot 3 := monomR1 3 (2 / 3 : ℚ) (by norm_num) ⟨2, 1, by simp⟩
  let a : R1Quot 3 := t13 + t59 + t23
  have ht19_cube : t19 ^ 3 = t13 := by
    dsimp only [t19, t13]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    norm_num; exact truncEq_refl _
  have ht19_sq : t19 ^ 2 = t29 := by
    dsimp only [t19, t29]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    norm_num; exact truncEq_refl _
  have ht19_pow4 : t19 ^ 4 = t49 := by
    dsimp only [t19, t49]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    norm_num; exact truncEq_refl _
  have ht19_pow5 : t19 ^ 5 = t59 := by
    dsimp only [t19, t59]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    norm_num; exact truncEq_refl _
  have ht13_eq : t13 = tInvPR1 3 := by
    dsimp only [t13, tInvPR1]; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  have ha0_eq : t13 * (1 + t19 ^ 2) = t13 + t59 := by
    rw [mul_add, mul_one, ht19_sq]; congr 1
    dsimp only [t13, t29, t59]; unfold monomR1
    rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
    norm_num; exact truncEq_refl _
  have hbase_split : SplitIsInv3 (R1Quot 3) (t13 + t59) := by
    have h := (critStep3_R1_and_RCrit.1.1 t13 (ht13_eq ▸ tInvPR1_isInvPElem 3)).2.1 (t13 + t59)
      ⟨t19, ht19_cube, ha0_eq.symm⟩
    exact h
  have ht23_ge : R1ValGe 3 (2 / (3 : ℚ)) t23 := fun q _ hq => by
    dsimp only [t23]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]
  have hpert := R1_two_div_p_ball_const_splitting 3 hbase_split.1 ht23_ge
  dsimp only
  change SplitIsInv3 (R1Quot 3) a ∧ ¬ ∃ s : R1Quot 3, s ^ 3 * (1 + s ^ 2) = a
  constructor
  · refine ⟨hpert.1, ?_⟩
    obtain ⟨z, hz⟩ := hbase_split.2
    exact ⟨z, by change z ^ 3 - ((t13 + t59) + t23) ^ 2 * z = 1; rw [hpert.2.1]; exact hz⟩
  · rintro ⟨s, hs⟩
    -- Step 1: `s(0) = 0` and `R1ValGe 3 (1/9) s`!
    have ha_val13 : R1ValGe 3 (1 / 3 : ℚ) a := by
      have h1 : R1ValGe 3 (1 / 3 : ℚ) t13 := fun q _ hq => by
        dsimp only [t13]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]
      have h2 : R1ValGe 3 (1 / 3 : ℚ) t59 := fun q _ hq => by
        dsimp only [t59]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
      have h3 : R1ValGe 3 (1 / 3 : ℚ) t23 := r1ValGe_mono 3 (by norm_num) ht23_ge
      exact r1ValGe_add 3 (r1ValGe_add 3 h1 h2) h3
    have hs0 : r1Coeff 3 0 one_pos s = 0 := by
      have hc := congrArg (r1Coeff 3 0 one_pos) hs
      have ha0 : r1Coeff 3 0 one_pos a = 0 := ha_val13 0 one_pos (by norm_num)
      rw [ha0, r1Coeff_zero_mul, r1Coeff_zero_pow, r1Coeff_add, r1Coeff_zero_pow] at hc
      have h1 : r1Coeff 3 0 one_pos (1 : R1Quot 3) = 1 := by
        change r1Coeff 3 0 one_pos (mkR1 3 1 (inR1_one 3)) = 1; rw [r1Coeff_mkR1]; simp
      rw [h1] at hc
      by_contra hne
      have hsq : (r1Coeff 3 0 one_pos s) ^ 2 = 1 := ZMod.pow_card_sub_one_eq_one hne
      rw [ZMod.pow_card, hsq] at hc
      have h2ne : (1 + 1 : ZMod 3) ≠ 0 := by
        intro h
        have h2 : ((2 : ℕ) : ZMod 3) = 0 := by simpa [show (1 + 1 : ZMod 3) = (2 : ZMod 3) by norm_num] using h
        rw [ZMod.natCast_eq_zero_iff] at h2
        omega
      exact mul_ne_zero hne h2ne hc
    have hs_ge19 : R1ValGe 3 (1 / 9 : ℚ) s := by
      by_contra hnot
      have hs_ne : s ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 3 _)
      obtain ⟨q, hq1, _, _, hqlead⟩ := exists_leadingVal_of_ne_zero 3 hs_ne
      have hq_lt : q < 1 / 9 := by
        by_contra hge; exact hnot fun r _ hr => hqlead.2 r (lt_of_lt_of_le hr (not_lt.mp hge))
      have hq_pos : 0 < q := by
        have hq0 : 0 ≤ q := by by_contra hlt; exact hqlead.1 (r1ValGe_zero_all 3 s q hq1 (not_le.mp hlt))
        exact lt_of_le_of_ne hq0 (fun h0 => hqlead.1 (h0 ▸ hs0))
      have h3q_lt : 3 * q < 1 / 3 := by linarith
      have h3q_lt1 : 3 * q < 1 := by linarith
      have ha_zero : r1Coeff 3 (3 * q) h3q_lt1 a = 0 := ha_val13 (3 * q) h3q_lt1 h3q_lt
      have hs_ge : R1ValGe 3 q s := fun r _ hr => hqlead.2 r hr
      have hs5_zero : r1Coeff 3 (3 * q) h3q_lt1 (s ^ 5) = 0 :=
        r1ValGe_pow 3 hs_ge 5 (3 * q) h3q_lt1 (by push_cast; linarith)
      have hrew : s ^ 3 * (1 + s ^ 2) = s ^ 3 + s ^ 5 := by ring
      rw [hrew] at hs
      have hc := congrArg (r1Coeff 3 (3 * q) h3q_lt1) hs
      rw [r1Coeff_add, hs5_zero, add_zero, ha_zero] at hc
      obtain ⟨fs, hfs⟩ := Quotient.exists_rep s
      have hfs_in : InR1 3 fs.1 := fs.2
      have hs_mk : s = mkR1 3 fs.1 hfs_in := hfs.symm
      rw [hs_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime 3 fs.1 (3 * q),
        show (3 : ℚ) * q / ((3 : ℕ) : ℚ) = q by norm_num] at hc
      exact hqlead.1 (by rwa [hs_mk, r1Coeff_mkR1])
    -- Step 2: `s(1/9) = 1`, so `ε := s - t19` has `R1ValGt 3 (1/9) ε`!
    have hs_19 : r1Coeff 3 (1 / 9 : ℚ) (by norm_num) s = 1 := by
      have hrew : s ^ 3 * (1 + s ^ 2) = s ^ 3 + s ^ 5 := by ring
      rw [hrew] at hs
      have hc := congrArg (r1Coeff 3 (1 / 3 : ℚ) (by norm_num)) hs
      have hs5_0 : r1Coeff 3 (1 / 3 : ℚ) (by norm_num) (s ^ 5) = 0 :=
        r1ValGe_pow 3 hs_ge19 5 (1 / 3 : ℚ) (by norm_num) (by norm_num)
      have ha_13 : r1Coeff 3 (1 / 3 : ℚ) (by norm_num) a = 1 := by
        dsimp only [a]; rw [r1Coeff_add, r1Coeff_add]
        have c1 : r1Coeff 3 (1 / 3 : ℚ) (by norm_num) t13 = 1 := by
          dsimp only [t13]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
        have c2 : r1Coeff 3 (1 / 3 : ℚ) (by norm_num) t59 = 0 := by
          dsimp only [t59]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by norm_num)]
        have c3 : r1Coeff 3 (1 / 3 : ℚ) (by norm_num) t23 = 0 := by
          dsimp only [t23]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by norm_num)]
        rw [c1, c2, c3, add_zero, add_zero]
      rw [r1Coeff_add, hs5_0, add_zero, ha_13] at hc
      obtain ⟨fs, hfs⟩ := Quotient.exists_rep s
      have hfs_in : InR1 3 fs.1 := fs.2
      have hs_mk : s = mkR1 3 fs.1 hfs_in := hfs.symm
      rw [hs_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime 3 fs.1 (1 / 3 : ℚ),
        show (1 / 3 : ℚ) / ((3 : ℕ) : ℚ) = 1 / 9 by norm_num] at hc
      rwa [hs_mk, r1Coeff_mkR1]
    set ε : R1Quot 3 := s - t19
    have hs_split : s = t19 + ε := by dsimp only [ε]; ring
    have hε_gt19 : ∀ q : ℚ, (hq1 : q < 1) → q ≤ 1 / 9 → r1Coeff 3 q hq1 ε = 0 := by
      intro q hq1 hqle
      dsimp only [ε]; rw [r1Coeff_sub]
      rcases lt_or_eq_of_le hqle with hlt | rfl
      · rw [hs_ge19 q hq1 hlt]
        have ht0 : r1Coeff 3 q hq1 t19 = 0 := by
          dsimp only [t19]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hlt.ne]
        rw [ht0, sub_self]
      · rw [hs_19]
        have ht1 : r1Coeff 3 (1 / 9 : ℚ) (by norm_num) t19 = 1 := by
          dsimp only [t19]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
        rw [ht1, sub_self]
    -- Exact expansion in char 3: `(t19 + ε)^3 * (1 + (t19 + ε)^2) - (t13 + t59) = ε^3 + 2*t49*ε + t13*ε^2 + t29*ε^3 + 2*t19*ε^4 + ε^5 = t23`!
    have hexpand : ε ^ 3 + 2 * (t49 * ε) + t13 * ε ^ 2 + t29 * ε ^ 3 + 2 * (t19 * ε ^ 4) + ε ^ 5 = t23 := by
      have h3 : (3 : R1Quot 3) = 0 := CharP.cast_eq_zero (R1Quot 3) 3
      have hsub_eq : (t19 + ε) ^ 3 * (1 + (t19 + ε) ^ 2) - (t13 + t59) = t23 := by
        rw [← hs_split, hs]; ring
      have hpoly : (t19 + ε) ^ 3 * (1 + (t19 + ε) ^ 2) - (t19 ^ 3 + t19 ^ 5) =
          ε ^ 3 + 2 * (t19 ^ 4 * ε) + t19 ^ 3 * ε ^ 2 + t19 ^ 2 * ε ^ 3 + 2 * (t19 * ε ^ 4) + ε ^ 5 +
            (3 : R1Quot 3) * (t19 ^ 2 * ε + t19 * ε ^ 2 + t19 ^ 4 * ε + 3 * t19 ^ 3 * ε ^ 2 +
              3 * t19 ^ 2 * ε ^ 3 + t19 * ε ^ 4) := by ring
      rw [h3, zero_mul, add_zero, ht19_cube, ht19_pow5, ht19_pow4, ht19_sq] at hpoly
      exact hpoly.symm.trans hsub_eq
    have ht19_ge : R1ValGe 3 (1 / 9 : ℚ) t19 := fun q _ hq => by
      dsimp only [t19]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]
    have ht29_ge : R1ValGe 3 (2 / 9 : ℚ) t29 := fun q _ hq => by
      dsimp only [t29]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]
    have ht13_ge : R1ValGe 3 (1 / 3 : ℚ) t13 := fun q _ hq => by
      dsimp only [t13]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]
    have ht49_ge : R1ValGe 3 (4 / 9 : ℚ) t49 := fun q _ hq => by
      dsimp only [t49]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hq.ne]
    -- Step 3: `R1ValGe 3 (2/9) ε`!
    have hε_ge29 : R1ValGe 3 (2 / 9 : ℚ) ε := by
      by_contra hnot
      have hε_ne : ε ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 3 _)
      obtain ⟨q, hq1, _, _, hqlead⟩ := exists_leadingVal_of_ne_zero 3 hε_ne
      have hq_lt : q < 2 / 9 := by
        by_contra hge; exact hnot fun r _ hr => hqlead.2 r (lt_of_lt_of_le hr (not_lt.mp hge))
      have hq_gt : 1 / 9 < q := by
        by_contra hle; exact hqlead.1 (hε_gt19 q hq1 (not_lt.mp hle))
      have h3q_lt : 3 * q < 2 / 3 := by linarith
      have h3q_lt1 : 3 * q < 1 := by linarith
      have hε_ge : R1ValGe 3 q ε := fun r _ hr => hqlead.2 r hr
      have hc := congrArg (r1Coeff 3 (3 * q) h3q_lt1) hexpand
      have h2_ge : R1ValGe 3 0 (2 : R1Quot 3) := r1ValGe_zero_all 3 2
      have hz1 : r1Coeff 3 (3 * q) h3q_lt1 (2 * (t49 * ε)) = 0 := by
        have h : R1ValGe 3 (4 / 9 + q) (2 * (t49 * ε)) := by
          simpa [zero_add] using r1ValGe_mul 3 h2_ge (r1ValGe_mul 3 ht49_ge hε_ge)
        exact h (3 * q) h3q_lt1 (by linarith)
      have hz2 : r1Coeff 3 (3 * q) h3q_lt1 (t13 * ε ^ 2) = 0 :=
        r1ValGe_mul 3 ht13_ge (r1ValGe_pow 3 hε_ge 2) (3 * q) h3q_lt1 (by push_cast; linarith)
      have hz3 : r1Coeff 3 (3 * q) h3q_lt1 (t29 * ε ^ 3) = 0 :=
        r1ValGe_mul 3 ht29_ge (r1ValGe_pow 3 hε_ge 3) (3 * q) h3q_lt1 (by push_cast; linarith)
      have hz4 : r1Coeff 3 (3 * q) h3q_lt1 (2 * (t19 * ε ^ 4)) = 0 := by
        have h : R1ValGe 3 (1 / 9 + (4 : ℕ) * q) (2 * (t19 * ε ^ 4)) := by
          simpa [zero_add] using r1ValGe_mul 3 h2_ge (r1ValGe_mul 3 ht19_ge (r1ValGe_pow 3 hε_ge 4))
        exact h (3 * q) h3q_lt1 (by push_cast; linarith)
      have hz5 : r1Coeff 3 (3 * q) h3q_lt1 (ε ^ 5) = 0 :=
        r1ValGe_pow 3 hε_ge 5 (3 * q) h3q_lt1 (by push_cast; linarith)
      have hzr : r1Coeff 3 (3 * q) h3q_lt1 t23 = 0 := ht23_ge (3 * q) h3q_lt1 h3q_lt
      simp only [r1Coeff_add, hz1, hz2, hz3, hz4, hz5, hzr, add_zero] at hc
      obtain ⟨fε, hfε⟩ := Quotient.exists_rep ε
      have hfε_in : InR1 3 fε.1 := fε.2
      have hε_mk : ε = mkR1 3 fε.1 hfε_in := hfε.symm
      rw [hε_mk, ← mkR1_pow, r1Coeff_mkR1, hahn_coeff_pow_prime 3 fε.1 (3 * q),
        show (3 : ℚ) * q / ((3 : ℕ) : ℚ) = q by norm_num] at hc
      exact hqlead.1 (by rwa [hε_mk, r1Coeff_mkR1])
    -- Step 4: Read off the `2/3`-coefficient of `hexpand`: `ε(2/9) + 2*ε(2/9) = 0 ≠ 1`!
    have hc23 := congrArg (r1Coeff 3 (2 / 3 : ℚ) (by norm_num)) hexpand
    have h2_ge : R1ValGe 3 0 (2 : R1Quot 3) := r1ValGe_zero_all 3 2
    have hzr2 : r1Coeff 3 (2 / 3 : ℚ) (by norm_num) (t13 * ε ^ 2) = 0 :=
      r1ValGe_mul 3 ht13_ge (r1ValGe_pow 3 hε_ge29 2) (2 / 3 : ℚ) (by norm_num) (by norm_num)
    have hzr3 : r1Coeff 3 (2 / 3 : ℚ) (by norm_num) (t29 * ε ^ 3) = 0 :=
      r1ValGe_mul 3 ht29_ge (r1ValGe_pow 3 hε_ge29 3) (2 / 3 : ℚ) (by norm_num) (by norm_num)
    have hzr4 : r1Coeff 3 (2 / 3 : ℚ) (by norm_num) (2 * (t19 * ε ^ 4)) = 0 := by
      have h : R1ValGe 3 (1 / 9 + (4 : ℕ) * (2 / 9 : ℚ)) (2 * (t19 * ε ^ 4)) := by
        simpa [zero_add] using r1ValGe_mul 3 h2_ge (r1ValGe_mul 3 ht19_ge (r1ValGe_pow 3 hε_ge29 4))
      exact h (2 / 3 : ℚ) (by norm_num) (by norm_num)
    have hzr5 : r1Coeff 3 (2 / 3 : ℚ) (by norm_num) (ε ^ 5) = 0 :=
      r1ValGe_pow 3 hε_ge29 5 (2 / 3 : ℚ) (by norm_num) (by norm_num)
    have hrt23 : r1Coeff 3 (2 / 3 : ℚ) (by norm_num) t23 = 1 := by
      dsimp only [t23]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
    have hc_cube : r1Coeff 3 (2 / 3 : ℚ) (by norm_num) (ε ^ 3) = r1Coeff 3 (2 / 9 : ℚ) (by norm_num) ε := by
      obtain ⟨fε, hfε⟩ := Quotient.exists_rep ε
      have hfε_in : InR1 3 fε.1 := fε.2
      have hε_mk : ε = mkR1 3 fε.1 hfε_in := hfε.symm
      rw [hε_mk, ← mkR1_pow, r1Coeff_mkR1, r1Coeff_mkR1, hahn_coeff_pow_prime 3 fε.1 (2 / 3 : ℚ)]
      norm_num
    have hc_lin : r1Coeff 3 (2 / 3 : ℚ) (by norm_num) (2 * (t49 * ε)) = 2 * r1Coeff 3 (2 / 9 : ℚ) (by norm_num) ε := by
      have hmul2 : (2 : R1Quot 3) * (t49 * ε) = t49 * ε + t49 * ε := by ring
      rw [hmul2, r1Coeff_add]
      have h1 := r1Coeff_mul_leading 3 (a := (4 / 9 : ℚ)) (b := (2 / 9 : ℚ)) (ha1 := by norm_num)
        (hb1 := by norm_num) (by norm_num) ht49_ge hε_ge29
      have ht49c : r1Coeff 3 (4 / 9 : ℚ) (by norm_num) t49 = 1 := by
        dsimp only [t49]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
      have hsum_q : (4 / 9 : ℚ) + 2 / 9 = 2 / 3 := by norm_num
      have h1' : r1Coeff 3 (2 / 3 : ℚ) (by norm_num) (t49 * ε) = r1Coeff 3 (2 / 9 : ℚ) (by norm_num) ε := by
        simpa [hsum_q, ht49c] using h1
      rw [h1']; ring
    simp only [r1Coeff_add, hzr2, hzr3, hzr4, hzr5, hrt23, add_zero] at hc23
    rw [hc_cube, hc_lin] at hc23
    have hzero3 : r1Coeff 3 (2 / 9 : ℚ) (by norm_num) ε + 2 * r1Coeff 3 (2 / 9 : ℚ) (by norm_num) ε = 0 := by
      have h3 : (3 : ZMod 3) = 0 := rfl
      calc r1Coeff 3 (2 / 9 : ℚ) (by norm_num) ε + 2 * r1Coeff 3 (2 / 9 : ℚ) (by norm_num) ε
          = (3 : ZMod 3) * r1Coeff 3 (2 / 9 : ℚ) (by norm_num) ε := by ring
        _ = 0 := by rw [h3, zero_mul]
    rw [hzero3] at hc23
    exact zero_ne_one hc23

/-! ### Part 5B: All-Prime, All-$n \ge 2$ Tame $E_n^{(p)}$ Hensel Invariance & Pure-Ring $\Sigma_1$-Type Split -/

/-- Pure-ring tame-eigenspace $\Sigma_1$ predicate $E_n^{(p)}(a) :\iff \exists U,\; U^{p^n} = a(1 + U)$. -/
def TameEnPred (p n : ℕ) (R : Type*) [CommRing R] (a : R) : Prop :=
  ∃ U : R, U ^ (p ^ n) = a * (1 + U)

/-- Critical tame cutoff $q_{\mathrm{cut}}(p, n) := \frac{p^n}{p(p^n - 1)} = \frac{1}{p} + \frac{1}{p(p^n - 1)}$. -/
def tameCutoff (p n : ℕ) : ℚ :=
  ((p : ℚ) ^ n) / ((p : ℚ) * ((p : ℚ) ^ n - 1))

private theorem r1_add_pow_prime_pow (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : R1Quot p) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

/-- Helper: valuation quotient bound in `R1Quot p`: if `HasLeadingVal p a₀ ha₀ x` and `R1ValGe p b (x * w)`
with `b < 1`, then `R1ValGe p (b - a₀) w`! -/
private theorem r1ValGe_div_of_leadingVal (p : ℕ) [Fact p.Prime] {a₀ b : ℚ} {ha₀ : a₀ < 1}
    {x w : R1Quot p} (hx : HasLeadingVal p a₀ ha₀ x) (hb1 : b < 1) (hmul : R1ValGe p b (x * w)) :
    R1ValGe p (b - a₀) w := by
  by_contra hnot
  have hw_ne : w ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p _)
  obtain ⟨q, hq1, _, _, hqlead⟩ := exists_leadingVal_of_ne_zero p hw_ne
  have hq_lt : q < b - a₀ := by
    by_contra hge; exact hnot fun r _ hr => hqlead.2 r (lt_of_lt_of_le hr (not_lt.mp hge))
  have haq_lt : a₀ + q < b := by linarith
  have haq_lt1 : a₀ + q < 1 := lt_trans haq_lt hb1
  have hc_prod := r1Coeff_mul_leading p (ha1 := ha₀) (hb1 := hq1) haq_lt1
    (fun r _ hr => hx.2 r hr) (fun r _ hr => hqlead.2 r hr)
  have hc_zero := hmul (a₀ + q) haq_lt1 haq_lt
  rw [hc_zero] at hc_prod
  exact mul_ne_zero hx.1 hqlead.1 hc_prod.symm

/-- **Hensel–Newton Solver Above `tameCutoff p n` (All Primes $p \ge 2$, All $n \ge 2$):**
For EVERY `a ∈ IsInvPElem p (R1Quot p)`, ANY `ε > 0`, and ANY `r` with `R1ValGe p (tameCutoff p n + ε) r`,
there exists `η : R1Quot p` solving `η ^ (p ^ n) - a * η = r`! -/
theorem R1_tame_En_hensel_solve (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    {a r : R1Quot p} (ha : IsInvPElem p (R1Quot p) a)
    {ε : ℚ} (hε : 0 < ε) (hr : R1ValGe p (tameCutoff p n + ε) r) :
    ∃ η : R1Quot p, η ^ (p ^ n) - a * η = r := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  have hpn_gt1 : (1 : ℚ) < (p : ℚ) ^ n := one_lt_pow₀ (by linarith) (by omega)
  have hpn_ge2 : (2 : ℚ) ≤ (p : ℚ) ^ n := by
    have h1 : (2 : ℕ) ≤ p ^ n := le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
    exact_mod_cast h1
  have hden_pos : (0 : ℚ) < (p : ℚ) * ((p : ℚ) ^ n - 1) := mul_pos hp_pos (by linarith)
  have hcut_eq : tameCutoff p n - 1 / (p : ℚ) = 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) := by
    unfold tameCutoff; field_simp [hp_pos.ne', (show (p : ℚ) ^ n - 1 ≠ 0 by linarith)]; ring
  have hcut_mul : ((p : ℚ) ^ n) * (tameCutoff p n - 1 / (p : ℚ)) = tameCutoff p n := by
    rw [hcut_eq]; unfold tameCutoff; ring
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) ^ 1 < 1 := by rw [pow_one, div_lt_one hp_pos]; linarith
  -- `a = tInvPR1 p * u` has leading valuation `1/p`!
  obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p ha
  change a = tInvPR1 p * (u : R1Quot p) at hu
  have ha_lead : HasLeadingVal p (1 / (p : ℚ) ^ 1) h1p_lt1 a := by
    have hu0 : r1Coeff p 0 one_pos (u : R1Quot p) ≠ 0 := by
      intro h0
      have h1 : r1Coeff p 0 one_pos ((u : R1Quot p) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) = 1 := by
        rw [Units.mul_inv]; change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
      rw [r1Coeff_zero_mul, h0, zero_mul] at h1; exact zero_ne_one h1
    have htc : r1Coeff p (1 / (p : ℚ) ^ 1) h1p_lt1 (tInvPR1 p) = 1 := by
      unfold tInvPR1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
    refine ⟨?_, fun q hq => ?_⟩
    · rw [hu]
      have hm := r1Coeff_mul_leading p (a := 1 / (p : ℚ) ^ 1) (b := 0) (ha1 := h1p_lt1) (hb1 := one_pos)
        (by linarith) (fun r _ hr => (tInvPR1_leadingVal p).2 r hr) (r1ValGe_zero_all p (u : R1Quot p))
      simp only [add_zero, htc, one_mul] at hm
      rw [hm]; exact hu0
    · rw [hu]
      have hmul_ge : R1ValGe p (1 / (p : ℚ) ^ 1) (tInvPR1 p * (u : R1Quot p)) := by
        simpa [add_zero] using r1ValGe_mul p (fun r _ hr => (tInvPR1_leadingVal p).2 r hr)
          (r1ValGe_zero_all p (u : R1Quot p))
      exact hmul_ge q (lt_trans hq h1p_lt1) hq
  -- Induct on `k : ℕ`: `∃ η, R1ValGe p (tameCutoff p n + ((p^n : ℚ)^k) * ε) (η^(p^n) - a * η - r)`!
  have hind : ∀ k : ℕ, ∃ η : R1Quot p,
      R1ValGe p (tameCutoff p n + ((p : ℚ) ^ n) ^ k * ε) (η ^ (p ^ n) - a * η - r) := by
    intro k; induction k with
    | zero =>
      refine ⟨0, ?_⟩
      rw [zero_pow (pow_ne_zero n hp_prime.ne_zero), mul_zero, sub_zero, zero_sub, pow_zero, one_mul]
      simpa using r1ValGe_sub p (r1ValGe_zero p (tameCutoff p n + ε)) hr
    | succ k ih =>
      obtain ⟨η, hη⟩ := ih
      set res : R1Quot p := η ^ (p ^ n) - a * η - r
      set B : ℚ := tameCutoff p n + ((p : ℚ) ^ n) ^ k * ε
      by_cases hB1 : 1 ≤ B
      · have hres0 : res = 0 := (r1ValGe_one_iff_eq_zero p).mp (r1ValGe_mono p hB1 hη)
        refine ⟨η, ?_⟩
        change R1ValGe p _ res
        rw [hres0]; exact r1ValGe_zero p _
      · have hB_lt1 : B < 1 := not_le.mp hB1
        have h1p_le_B : 1 / (p : ℚ) ^ 1 ≤ B := by
          rw [pow_one]
          have h1 : (0 : ℚ) < 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) := div_pos one_pos hden_pos
          have h2 : (0 : ℚ) < ((p : ℚ) ^ n) ^ k * ε := mul_pos (pow_pos (by linarith) k) hε
          dsimp only [B]; linarith [hcut_eq]
        have ha_dvd : a ∣ res := by
          rw [R1_dvd_iff_valGe]
          refine ⟨fun h0 => (ha_lead.1 (h0 ▸ r1Coeff_zero p _ h1p_lt1)).elim, fun b _ hblead => ?_⟩
          rw [leadingVal_unique p hblead ha_lead]
          exact r1ValGe_mono p h1p_le_B hη
        obtain ⟨w, hw⟩ := ha_dvd
        have hw_ge : R1ValGe p (B - 1 / (p : ℚ) ^ 1) w :=
          r1ValGe_div_of_leadingVal p ha_lead hB_lt1 (hw ▸ hη)
        refine ⟨η + w, ?_⟩
        have hres_new : (η + w) ^ (p ^ n) - a * (η + w) - r = w ^ (p ^ n) := by
          dsimp only [res] at hw
          rw [r1_add_pow_prime_pow]; linear_combination hw
        rw [hres_new]
        have hpow_ge := r1ValGe_pow p hw_ge (p ^ n)
        have hexp : ((p ^ n : ℕ) : ℚ) * (B - 1 / (p : ℚ) ^ 1) =
            tameCutoff p n + ((p : ℚ) ^ n) ^ (k + 1) * ε := by
          push_cast; dsimp only [B]; rw [pow_one, pow_succ]
          calc (p : ℚ) ^ n * (tameCutoff p n + ((p : ℚ) ^ n) ^ k * ε - 1 / (p : ℚ))
              = (p : ℚ) ^ n * (tameCutoff p n - 1 / (p : ℚ)) + ((p : ℚ) ^ n) ^ k * (p : ℚ) ^ n * ε := by ring
            _ = tameCutoff p n + ((p : ℚ) ^ n) ^ k * (p : ℚ) ^ n * ε := by rw [hcut_mul]
        rwa [hexp] at hpow_ge
  -- Pick `k` large enough that `tameCutoff p n + ((p^n)^k) * ε ≥ 1`!
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨η, hη⟩ := hind k
  have hge1 : 1 ≤ tameCutoff p n + ((p : ℚ) ^ n) ^ k * ε := by
    have hcut_nn : 0 ≤ tameCutoff p n := div_nonneg (pow_pos hp_pos n).le hden_pos.le
    have hpow_ge_k : (k : ℚ) ≤ ((p : ℚ) ^ n) ^ k := by
      have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      have h2 : (2 : ℚ) ^ k ≤ ((p : ℚ) ^ n) ^ k := pow_le_pow_left₀ (by norm_num) hpn_ge2 k
      exact le_trans (by exact_mod_cast h1) h2
    have hkε : 1 < (k : ℚ) * ε := (div_lt_iff₀ hε).mp hk
    nlinarith
  exact ⟨η, sub_eq_zero.mp ((r1ValGe_one_iff_eq_zero p).mp (r1ValGe_mono p hge1 hη))⟩

/-- **TARGET 3 — HEADLINE THEOREM 3F (All-Prime, All-$n \ge 2$ Tame Hensel Invariance of $E_n^{(p)}$):**
For EVERY prime $p \ge 2$, EVERY $n \ge 2$, EVERY $a \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$,
and EVERY perturbation $\delta$ strictly above `tameCutoff p n` (`R1ValGt p (tameCutoff p n) δ`):
1. $a + \delta \in \mathrm{IsInvPElem}\,p\,(\mathrm{R1Quot}\,p)$, AND
2. `TameEnPred p n (R1Quot p) (a + δ) ↔ TameEnPred p n (R1Quot p) a`!
In particular, ALL perturbations inside the $2/p$-ball (since $\frac{2}{p} > \frac{p^n}{p(p^n - 1)}$)
AND ALL `asExtIter p K` perturbations of $t^{1/p}$ leave $E_n^{(p)}$ **100% INVARIANT**! -/
theorem R1_tame_En_hensel_invariance (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    {a δ : R1Quot p} (ha : IsInvPElem p (R1Quot p) a)
    (hδ : R1ValGt p (tameCutoff p n) δ) :
    IsInvPElem p (R1Quot p) (a + δ) ∧
    (TameEnPred p n (R1Quot p) (a + δ) ↔ TameEnPred p n (R1Quot p) a) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  have hpn_gt1 : (1 : ℚ) < (p : ℚ) ^ n := one_lt_pow₀ (by linarith) (by omega)
  have hcut_gt_1p : 1 / (p : ℚ) < tameCutoff p n := by
    have hden : (0 : ℚ) < (p : ℚ) * ((p : ℚ) ^ n - 1) := mul_pos hp_pos (by linarith)
    have hsub : tameCutoff p n - 1 / (p : ℚ) = 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) := by
      unfold tameCutoff; field_simp [hp_pos.ne', (show (p : ℚ) ^ n - 1 ≠ 0 by linarith)]; ring
    linarith [div_pos one_pos hden]
  -- Extract strict gap `ε > 0` with `R1ValGe p (tameCutoff p n + ε) δ`!
  have hex_gap : ∃ ε : ℚ, 0 < ε ∧ R1ValGe p (tameCutoff p n + ε) δ := by
    by_cases hδ0 : δ = 0
    · exact ⟨1, one_pos, hδ0.symm ▸ r1ValGe_zero p _⟩
    · obtain ⟨q₀, hq₀1, _, _, hq₀lead⟩ := exists_leadingVal_of_ne_zero p hδ0
      have hq₀_gt : tameCutoff p n < q₀ := by
        by_contra hle; exact hq₀lead.1 (hδ q₀ hq₀1 (not_lt.mp hle))
      refine ⟨q₀ - tameCutoff p n, by linarith, fun r _ hr => ?_⟩
      exact hq₀lead.2 r (by linarith)
  obtain ⟨ε, hε, hδ_ge⟩ := hex_gap
  -- First show `a + δ ∈ IsInvPElem p (R1Quot p)` (same unit-perturbation argument as `2/p`-ball, only needing `v(δ) > 1/p`!)
  have hadd_inv : IsInvPElem p (R1Quot p) (a + δ) := by
    obtain ⟨u, hu⟩ := isInvPElem_R1_exists_unit p ha
    change a = tInvPR1 p * (u : R1Quot p) at hu
    have ht_lt1 : 1 / (p : ℚ) ^ 1 < 1 := by rw [pow_one, div_lt_one hp_pos]; linarith
    have ht_dvd_δ : tInvPR1 p ∣ δ := by
      rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => ((tInvPR1_leadingVal p).1 (h0 ▸ r1Coeff_zero p _ ht_lt1)).elim, fun b _ hblead => ?_⟩
      rw [leadingVal_unique p hblead (tInvPR1_leadingVal p), pow_one]
      exact r1ValGe_mono p (by linarith) hδ_ge
    obtain ⟨m, hm⟩ := ht_dvd_δ
    have hm0 : r1Coeff p 0 one_pos m = 0 := by
      by_contra hne
      have hmul := r1Coeff_mul_leading p (a := 1 / (p : ℚ) ^ 1) (b := 0) (ha1 := ht_lt1) (hb1 := one_pos)
        (by linarith) (fun r _ hr => (tInvPR1_leadingVal p).2 r hr) (r1ValGe_zero_all p m)
      have htc : r1Coeff p (1 / (p : ℚ) ^ 1) ht_lt1 (tInvPR1 p) = 1 := by
        unfold tInvPR1 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
      have hδ0 : r1Coeff p (1 / (p : ℚ) ^ 1) ht_lt1 δ = 0 :=
        hδ_ge (1 / (p : ℚ) ^ 1) ht_lt1 (by rw [pow_one]; linarith)
      simp only [← hm, add_zero, htc, one_mul] at hmul
      exact hne (hmul.symm.trans hδ0)
    have hu_unit : IsUnit ((u : R1Quot p) + m) := by
      apply r1_isUnit_of_coeff_zero_ne_zero p
      rw [r1Coeff_add, hm0, add_zero]
      intro h0
      have h1 : r1Coeff p 0 one_pos ((u : R1Quot p) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) = 1 := by
        rw [Units.mul_inv]; change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1; rw [r1Coeff_mkR1]; simp
      rw [r1Coeff_zero_mul, h0, zero_mul] at h1; exact zero_ne_one h1
    have hfac : a + δ = tInvPR1 p * ((u : R1Quot p) + m) := by rw [hu, hm]; ring
    rw [hfac]
    have ht := tInvPR1_isInvPElem p
    refine ⟨fun h0 => ht.1 (hu_unit.mul_left_eq_zero.mp h0),
      by rw [mul_pow, ht.2.1, zero_mul], fun y hy => ?_⟩
    obtain ⟨q, rfl⟩ := ht.2.2 y hy
    let v : (R1Quot p)ˣ := hu_unit.unit
    refine ⟨((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) * q, ?_⟩
    have hv_eq : (v : R1Quot p) = (u : R1Quot p) + m := rfl
    rw [← hv_eq]
    calc tInvPR1 p * q = tInvPR1 p * ((v : R1Quot p) * ((v⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * q := by
            rw [Units.mul_inv, mul_one]
      _ = tInvPR1 p * (v : R1Quot p) * (((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) * q) := by ring
  -- Helper: one-way transport from `x` to `x + d` whenever `x + d ∈ IsInvPElem p` and `R1ValGe (cut + ε) d`!
  have hstep : ∀ {x d : R1Quot p}, IsInvPElem p (R1Quot p) (x + d) →
      R1ValGe p (tameCutoff p n + ε) d →
      TameEnPred p n (R1Quot p) x → TameEnPred p n (R1Quot p) (x + d) := by
    rintro x d hxd hd ⟨U₀, hU₀⟩
    have hr_ge : R1ValGe p (tameCutoff p n + ε) (d * (1 + U₀)) := by
      simpa [add_zero] using r1ValGe_mul p hd (r1ValGe_zero_all p (1 + U₀))
    obtain ⟨η, hη⟩ := R1_tame_En_hensel_solve p n hn hxd hε hr_ge
    refine ⟨U₀ + η, ?_⟩
    rw [r1_add_pow_prime_pow]; linear_combination hU₀ + hη
  refine ⟨hadd_inv, ⟨fun h => ?_, hstep hadd_inv hδ_ge⟩⟩
  have hneg_ge : R1ValGe p (tameCutoff p n + ε) (-δ) := by
    simpa using r1ValGe_sub p (r1ValGe_zero p (tameCutoff p n + ε)) hδ_ge
  have ha_rew : (a + δ) + (-δ) = a := by ring
  exact ha_rew ▸ hstep (ha_rew.symm ▸ ha) hneg_ge h

private theorem hahn_coeff_pow_prime_iter_w10 (p n : ℕ) [Fact p.Prime] (f : HSeries p) (q : ℚ) :
    (f ^ (p ^ n)).coeff q = f.coeff (q / (p : ℚ) ^ n) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, hahn_coeff_pow_prime p (f ^ (p ^ n)) q, ih, div_div, ← pow_succ']

/-- `t^{1/p}` FAILS `TameEnPred p n (R1Quot p)` for EVERY prime $p \ge 2$ and EVERY $n \ge 2$! -/
theorem R1_tInvPR1_not_tameEn (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    ¬ TameEnPred p n (R1Quot p) (tInvPR1 p) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  have hpn_ge4 : (4 : ℚ) ≤ (p : ℚ) ^ n := by
    have h1 : (2 : ℚ) ^ 2 ≤ (p : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp2 2
    have h2 : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n := pow_le_pow_right₀ (by linarith) hn
    linarith [show (2 : ℚ) ^ 2 = 4 by norm_num]
  have hpn_gt1 : (1 : ℚ) < (p : ℚ) ^ n := by linarith
  have hpn_pos : (0 : ℚ) < (p : ℚ) ^ n := by linarith
  rintro ⟨U, hU⟩
  obtain ⟨f, hf⟩ := Quotient.exists_rep U
  have hf_in : InR1 p f.1 := f.2
  have hU_mk : U = mkR1 p f.1 hf_in := hf.symm
  have h1_mk : (1 : R1Quot p) = mkR1 p 1 (inR1_one p) := rfl
  rw [hU_mk, h1_mk] at hU
  unfold tInvPR1 monomR1 at hU
  rw [← mkR1_pow, ← mkR1_add, ← mkR1_mul, mkR1_eq_iff] at hU
  have hrec : ∀ q < (1 : ℚ), f.1.coeff (q / (p : ℚ) ^ n) =
      (if q = 1 / (p : ℚ) then (1 : ZMod p) else 0) + f.1.coeff (q - 1 / (p : ℚ)) := by
    intro q hq1
    have h := hU q hq1
    rw [hahn_coeff_pow_prime_iter_w10 p n f.1 q, mul_add, mul_one, HahnSeries.coeff_add, tQ,
      HahnSeries.coeff_single, HahnSeries.coeff_single_mul, one_mul, pow_one] at h
    by_cases hq : q = 1 / (p : ℚ)
    · rw [ite_eq_left hq] at h ⊢; exact h
    · rw [ite_eq_right hq] at h ⊢; exact h
  have hf0 : f.1.coeff 0 = 0 := by
    have h := hrec 0 one_pos
    have hneg : f.1.coeff (0 - 1 / (p : ℚ)) = 0 := by
      by_contra hne
      have hnn := (hf_in.1 _ ((HahnSeries.mem_support _ _).mpr hne)).1
      linarith [div_pos one_pos hp_pos]
    rw [zero_div, ite_eq_right (div_pos one_pos hp_pos).ne, zero_add, hneg] at h
    exact h
  let d : ℚ := (p : ℚ) * ((p : ℚ) ^ n - 1)
  have hd_pos : 0 < d := mul_pos hp_pos (by linarith)
  let e (k : ℕ) : ℚ := (1 / d) * (1 - 1 / ((p : ℚ) ^ n) ^ (k + 1))
  have he_val : ∀ k : ℕ, f.1.coeff (e k) = 1 := by
    intro k; induction k with
    | zero =>
      have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
      have h := hrec (1 / (p : ℚ)) h1p_lt1
      rw [ite_eq_left rfl, sub_self, hf0, add_zero] at h
      have he0 : e 0 = (1 / (p : ℚ)) / (p : ℚ) ^ n := by
        dsimp only [e, d]; rw [pow_one]
        field_simp [hp_pos.ne', hpn_pos.ne', (show (p : ℚ) ^ n - 1 ≠ 0 by linarith)]
      rwa [he0]
    | succ k ih =>
      have hpow_pos : (0 : ℚ) < ((p : ℚ) ^ n) ^ (k + 1) := pow_pos hpn_pos _
      have he_pos : 0 < e k := by
        dsimp only [e]
        have hgt1 : (1 : ℚ) < ((p : ℚ) ^ n) ^ (k + 1) := one_lt_pow₀ hpn_gt1 (Nat.succ_ne_zero k)
        have hdiv : (1 : ℚ) / ((p : ℚ) ^ n) ^ (k + 1) < 1 := (div_lt_one hpow_pos).mpr hgt1
        exact mul_pos (div_pos one_pos hd_pos) (by linarith)
      have he_lt_lim : e k < 1 / d := by
        dsimp only [e]
        have h1 : 1 - 1 / ((p : ℚ) ^ n) ^ (k + 1) < 1 := by linarith [div_pos one_pos hpow_pos]
        have hm := mul_lt_mul_of_pos_left h1 (div_pos one_pos hd_pos)
        rwa [mul_one] at hm
      have hsum_lt1 : 1 / (p : ℚ) + e k < 1 := by
        have h1p_le : (1 : ℚ) / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        have hd_ge6 : (6 : ℚ) ≤ d := by dsimp only [d]; nlinarith
        have h1d_le : (1 : ℚ) / d ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hd_ge6
        linarith
      have h := hrec (1 / (p : ℚ) + e k) hsum_lt1
      rw [ite_eq_right (by linarith), zero_add, add_sub_cancel_left, ih] at h
      have hstep : (1 / (p : ℚ) + e k) / (p : ℚ) ^ n = e (k + 1) := by
        dsimp only [e, d]; rw [pow_succ ((p : ℚ) ^ n) (k + 1)]
        field_simp [hp_pos.ne', hpn_pos.ne', hpow_pos.ne', (show (p : ℚ) ^ n - 1 ≠ 0 by linarith)]
        ring
      rwa [hstep] at h
  have hinj : Function.Injective e := by
    intro k₁ k₂ hEq
    dsimp only [e] at hEq
    have hmul := mul_left_cancel₀ (div_pos one_pos hd_pos).ne' hEq
    have hdiv : (1 : ℚ) / ((p : ℚ) ^ n) ^ (k₁ + 1) = 1 / ((p : ℚ) ^ n) ^ (k₂ + 1) := by linarith
    have hpow : ((p : ℚ) ^ n) ^ (k₁ + 1) = ((p : ℚ) ^ n) ^ (k₂ + 1) := by simpa [one_div] using hdiv
    have hsucc := pow_right_injective₀ hpn_pos hpn_gt1.ne' hpow
    omega
  have hinf : Set.Infinite (Set.range e) := Set.infinite_range_of_injective hinj
  have hsub : Set.range e ⊆ f.1.support := by
    rintro _ ⟨k, rfl⟩
    rw [HahnSeries.mem_support, he_val k]; exact one_ne_zero
  exact hinf (hf_in.2.subset hsub)

/-- **TARGET 3 — HEADLINE THEOREM 3G (All-Prime, All-$n \ge 2$ Pure-Ring $\Sigma_1$-Type Split & Tame Orthogonality in BOTH `R1Quot p` and `RCrit p`):**
For EVERY prime $p \ge 2$ and EVERY $n \ge 2$:
1. Every stage-`K` iterate `asExtIter p K (t^{1/p})` differs from `t^{1/p}` strictly above `tameCutoff p n`
   (by valuation $\ge \frac{2p - 1}{p^2} > \frac{p^n}{p(p^n - 1)}$), hence FAILS $E_n^{(p)}$ at ALL stages $K$;
2. Consequently `toRCrit p 0 (t^{1/p})` FAILS `TameEnPred p n (RCrit p)` in `RCrit p` (and `t^{1/p}` fails in `R1Quot p`);
3. Meanwhile `w_n := t^{1/p} * invOneAddMonom p (n + 1)` (which equals `alpha0R1 p` at $n = 2$!) SATISFIES
   `TameEnPred p n` in BOTH `R1Quot p` and `RCrit p`! -/
theorem R1_and_RCrit_tame_En_split_all_prime (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    let w_n : R1Quot p := tInvPR1 p * invOneAddMonom p (n + 1)
    (TameEnPred p n (R1Quot p) w_n ∧ ¬ TameEnPred p n (R1Quot p) (tInvPR1 p)) ∧
    (TameEnPred p n (RCrit p) (toRCrit p 0 w_n) ∧ ¬ TameEnPred p n (RCrit p) (toRCrit p 0 (tInvPR1 p))) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  have hpn_gt1 : (1 : ℚ) < (p : ℚ) ^ n := one_lt_pow₀ (by linarith) (by omega)
  let w_n : R1Quot p := tInvPR1 p * invOneAddMonom p (n + 1)
  have hwn_R1 : TameEnPred p n (R1Quot p) w_n := by
    let U : R1Quot p := monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow_w10 p (n + 1))
    refine ⟨U, ?_⟩
    dsimp only [w_n, U]
    rw [mul_assoc, invOneAddMonom_mul p (n + 1), mul_one]
    unfold tInvPR1 monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have hexp : ((p ^ n : ℕ) : ℚ) * (1 / (p : ℚ) ^ (n + 1)) = 1 / (p : ℚ) ^ 1 := by
      push_cast; rw [pow_succ (p : ℚ) n, pow_one]
      field_simp [hp_pos.ne', (pow_pos hp_pos n).ne']
    rw [hexp]; exact truncEq_refl _
  have hwn_RCrit : TameEnPred p n (RCrit p) (toRCrit p 0 w_n) := by
    obtain ⟨U, hU⟩ := hwn_R1
    refine ⟨toRCrit p 0 U, ?_⟩
    rw [← map_pow, ← map_one (toRCrit p 0), ← map_add, ← map_mul, hU]
  have hnot_RCrit : ¬ TameEnPred p n (RCrit p) (toRCrit p 0 (tInvPR1 p)) := by
    rintro ⟨U, hU⟩
    obtain ⟨K, UK, rfl⟩ := exists_toRCrit p U
    have hlift : toRCrit p 0 (tInvPR1 p) = toRCrit p K (asExtIter p K (tInvPR1 p)) := by
      change mkRCrit p 0 _ = mkRCrit p K _
      rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [asExtIter_zero]⟩
    rw [hlift, ← map_pow, ← map_one (toRCrit p K), ← map_add, ← map_mul] at hU
    have hUK : UK ^ (p ^ n) = asExtIter p K (tInvPR1 p) * (1 + UK) := toRCrit_injective p K hU
    -- Show `R1ValGt p (tameCutoff p n) (asExtIter p K (tInvPR1 p) - tInvPR1 p)`!
    have hdiff_eq : asExtIter p K (tInvPR1 p) - tInvPR1 p =
        -(asExtIter p K (tInvPR1 p) * (pascalPN p 1 K - 1)) := by
      have hcancel : asExtIter p K (tInvPR1 p) * pascalPN p 1 K = tInvPR1 p :=
        asExtIter_invPow_mul_pascalPN p 1 K
      linear_combination hcancel
    have hαK_ge : R1ValGe p (1 / (p : ℚ)) (asExtIter p K (tInvPR1 p)) := by
      obtain ⟨uK, huK⟩ := isInvPElem_R1_exists_unit p (asExtIter_isInvPElem p K (tInvPR1_isInvPElem p))
      change asExtIter p K (tInvPR1 p) = tInvPR1 p * (uK : R1Quot p) at huK
      rw [huK]
      have ht_ge : R1ValGe p (1 / (p : ℚ)) (tInvPR1 p) := fun r _ hr =>
        (tInvPR1_leadingVal p).2 r (by simpa [pow_one] using hr)
      simpa [add_zero] using r1ValGe_mul p ht_ge (r1ValGe_zero_all p _)
    have hdiff_ge : R1ValGe p (1 / (p : ℚ) + (1 - 1 / (p : ℚ)) / (p : ℚ))
        (asExtIter p K (tInvPR1 p) - tInvPR1 p) := by
      rw [hdiff_eq]
      have hm := r1ValGe_mul p hαK_ge (pascalPN_sub_one_valGe p K)
      simpa using r1ValGe_sub p (r1ValGe_zero p _) hm
    have hcut_lt_gap : tameCutoff p n < 1 / (p : ℚ) + (1 - 1 / (p : ℚ)) / (p : ℚ) := by
      have hden : (0 : ℚ) < (p : ℚ) * ((p : ℚ) ^ n - 1) := mul_pos hp_pos (by linarith)
      have hsub : tameCutoff p n - 1 / (p : ℚ) = 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) := by
        unfold tameCutoff; field_simp [hp_pos.ne', (show (p : ℚ) ^ n - 1 ≠ 0 by linarith)]; ring
      have hpn_ge : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n := pow_le_pow_right₀ (by linarith) hn
      have hgt : (p : ℚ) < ((p : ℚ) - 1) * ((p : ℚ) ^ n - 1) := by
        have h1 : (p : ℚ) ^ 2 - 1 ≤ (p : ℚ) ^ n - 1 := by linarith
        have h2 : (1 : ℚ) ≤ (p : ℚ) - 1 := by linarith
        nlinarith
      have hfrac : 1 / ((p : ℚ) * ((p : ℚ) ^ n - 1)) < (1 - 1 / (p : ℚ)) / (p : ℚ) := by
        have hrew : (1 - 1 / (p : ℚ)) / (p : ℚ) = ((p : ℚ) - 1) / ((p : ℚ) * (p : ℚ)) := by
          field_simp [hp_pos.ne']
        rw [hrew, div_lt_div_iff₀ hden (mul_pos hp_pos hp_pos)]
        nlinarith
      linarith
    have hdiff_gt : R1ValGt p (tameCutoff p n) (asExtIter p K (tInvPR1 p) - tInvPR1 p) :=
      fun q hq1 hqle => hdiff_ge q hq1 (lt_of_le_of_lt hqle hcut_lt_gap)
    have hinv_iff := (R1_tame_En_hensel_invariance p n hn (tInvPR1_isInvPElem p) hdiff_gt).2
    have hadd_eq : tInvPR1 p + (asExtIter p K (tInvPR1 p) - tInvPR1 p) = asExtIter p K (tInvPR1 p) := by ring
    rw [hadd_eq] at hinv_iff
    exact R1_tInvPR1_not_tameEn p n hn (hinv_iff.mp ⟨UK, hUK⟩)
  exact ⟨⟨hwn_R1, R1_tInvPR1_not_tameEn p n hn⟩, ⟨hwn_RCrit, hnot_RCrit⟩⟩

end CritStep3AndTameEn

end MVLean.Research.LaurentDecidability.W10R1MultiOpCRT
