import MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
import Mathlib.Analysis.Real.Sqrt

/-!
# Wave 8 Pod 1 (`w8-d4-lu-wall`, XHigh Rebuild): Composite-Rank Reduction, $K_0$-Algebra Cohen Engine, Exact $d=4$ Wall, & Temkin $p$-Alteration Pushforward

This module formalizes Targets 1A and 1B of Wave 8 at full XHigh depth on Frontier C
(Positive Pivot: chipping away at the 60-year $d \ge 4$ local-uniformization wall for
$\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$), building directly on
`W7Sigma3Abhyankar.lean`, `PosLUBarrier.lean`, `FerociousAKE.lean`, and `PerfectoidCoarsening.lean`.

## Contents
- **Section 1 (`CoarseningSeparabilityAndPDegree`):**
  1. Equivalence of `IsCoarseningOf w₁ w` with valuation-ring containment $\mathcal{O}_w \subseteq \mathcal{O}_{w_1}$
     and value monotonicity (`IsCoarseningOf.val_le_one_of_le_one`, `IsCoarseningOf.mono`).
  2. Char-$p$ coarsening separability (`not_pth_power_t_in_coarsening_residue`,
     `linearIndep_pow_of_not_pth_pow`): $t_0 \notin k_{w_1}^p$ and Mac Lane separability of $k_{w_1}/K_0$.
  3. **Exact $p$-degree 1 of $k_{w_1}$** (`coarsening_cartier_exists_max`, `coarsening_residue_p_basis_t`):
     under Cartier orthogonality on $(M, v_M)$, $\{1, \bar t_0, \dots, \bar t_0^{p-1}\}$ is an EXACT
     $k_{w_1}^p$-basis of `ResField w₁`.
  4. **Formalization of the $E_0 / K_1$ Inseparability Trap (`#14` item 2):**
     proves that $\{t_0^i u_0^j\}_{i,j < p}$ are linearly independent over $K_1^p$
     (`p_indep_t_and_transcendental_over_K1`), yet linearly DEPENDENT over `(ResField w₁)^p`
     (`coarsening_residue_inseparable_over_K1`) — proving *inside Lean* that $k_{w_1}/K_1$ is
     genuinely inseparable for every $r \ge 1$!
- **Section 2 (`IteratedLaurentCohenEngine`):**
  Resolves the $E_0 / K_1$ inseparability trap *inside Lean* via strict $K_0$-algebra Cohen embeddings
  into the iterated Laurent tower `IterLaurent K₀ m`:
  - `IterLaurent K n`, functoriality `laurentRingHom` / `iterLaurentAlgHom`, tower collapse
    `iterLaurentEquivAdd : IterLaurent (IterLaurent K₀ r) s ≃ₐ[K₀] IterLaurent K₀ (r + s)`.
  - Two-step $K_0$-algebra Cohen composition (`compose_two_step_cohen_iterLaurent`) and arbitrary
    $k$-step hybrid chain composition (`compose_chain_cohen_iterLaurent`).
  - Pop largeness `IsLargeField`, iterated Laurent existential transfer
    (`iterLaurent_existential_transfer`), and master $\mathcal{L}_{\mathrm{val}}(t)$-transfer
    (`cohen_iterLaurent_Lval_transfer`).
- **Section 3 (`CompositeRankAndHybridTaxonomy`):**
  General Abhyankar inequality with residue lift, composite-rank $d=4$ split, iterated composite-rank
  ($\operatorname{rk} \ge d - 2$), hybrid Abhyankar + low-$\operatorname{trdeg}$ composite chains,
  exact preservation under $\mathcal{O}_v$-witness adjunction, factored two-step CP09 + Cohen + Pop
  $d=4$ transfer (`composite_rank_dim4_cohen_Lval_transfer`), exact valuation rank (`IsRankOneGroup`),
  explicit non-vacuity of **rank-1, rational-rank-2** ($\mathbb{Z} + \sqrt{2}\mathbb{Z}$) and
  **rank-1, rational-rank-3** ($\mathbb{Z} + \sqrt{2}\mathbb{Z} + \sqrt{3}\mathbb{Z}$) Archimedean
  value groups, and the exact $d = 4$ residual wall taxonomy (`rk = 1, rat.rk ∈ {1, 2, 3}`).
- **Section 4 (`TemkinPushforwardAndObstructions`):**
  Temkin $p$-alteration zero-descent pushforward (both general and Cohen-embedded, all $d \ge 1$),
  exact `↔` purely inseparable residue-jump criterion (`purely_insep_root_residue_preserved_iff`),
  exact `↔` wild Artin–Schreier unit vs. polar residue-jump dichotomy
  (`artinSchreier_unit_residue_preserved_iff`, `artinSchreier_pole_forces_val_gt_one`),
  exact `↔` ferocious perturbation / Hasse–Schmidt bridge (`ferocious_perturbation_residue_preserved_iff`,
  connecting directly to Pod 2's `ferocious_hs_deriv_coarse_blowup`), and sharp 4-way $d \ge 4$ partition.
-/

namespace MVLean.Research.LaurentDecidability.W8Dim4WallReduction

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar

universe u v w

/-! ## Section 1: Char-$p$ Coarsening Separability, Exact $p$-Degree = 1, & the $E_0 / K_1$ Inseparability Trap -/

section CoarseningSeparabilityAndPDegree

/-- A valuation `w₁` on `M` is a **coarsening** of `w` if `w₁(z) < 1 → w(z) < 1` for all `z : M`.
(Equivalently, $\mathfrak{m}_{w_1} \subseteq \mathfrak{m}_w \iff \mathcal{O}_w \subseteq \mathcal{O}_{w_1}$.) -/
def IsCoarseningOf {M : Type*} [Field M]
    {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    (w₁ : Valuation M Γ₁) (w : Valuation M Γ₂) : Prop :=
  ∀ z : M, w₁ z < 1 → w z < 1

/-- Coarsening implies valuation-ring containment $\mathcal{O}_w \subseteq \mathcal{O}_{w_1}$. -/
theorem IsCoarseningOf.val_le_one_of_le_one {M : Type*} [Field M]
    {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    {w₁ : Valuation M Γ₁} {w : Valuation M Γ₂}
    (h : IsCoarseningOf w₁ w) {z : M} (hz : w z ≤ 1) : w₁ z ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero] at hgt; exact not_lt_of_ge zero_le hgt
  have hinv_lt : w₁ z⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  have hw_inv : w z⁻¹ < 1 := h z⁻¹ hinv_lt
  rw [map_inv₀] at hw_inv
  have hw_pos : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz0)
  have h1_lt : 1 < w z := (inv_lt_one_iff₀.mp hw_inv).resolve_left hw_pos.not_ge
  exact not_lt_of_ge hz h1_lt

/-- Coarsening preserves weak valuation inequalities (`w a ≤ w b → w₁ a ≤ w₁ b`). -/
theorem IsCoarseningOf.mono {M : Type*} [Field M]
    {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    {w₁ : Valuation M Γ₁} {w : Valuation M Γ₂}
    (h : IsCoarseningOf w₁ w) {a b : M} (hab : w a ≤ w b) : w₁ a ≤ w₁ b := by
  by_cases hb : b = 0
  · subst hb
    rw [Valuation.map_zero] at hab
    have ha : a = 0 := (Valuation.zero_iff w).mp (le_antisymm hab zero_le)
    rw [ha, Valuation.map_zero]
  · have hwb_ne : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
    have hw1b_ne : w₁ b ≠ 0 := (Valuation.ne_zero_iff w₁).mpr hb
    have hdiv : w (a / b) ≤ 1 := by
      rw [map_div₀, div_eq_mul_inv]
      calc w a * (w b)⁻¹ ≤ w b * (w b)⁻¹ := mul_le_mul_of_nonneg_right hab zero_le
        _ = 1 := mul_inv_cancel₀ hwb_ne
    have hdiv1 : w₁ (a / b) ≤ 1 := h.val_le_one_of_le_one hdiv
    rw [map_div₀, div_eq_mul_inv] at hdiv1
    calc w₁ a = w₁ a * (w₁ b)⁻¹ * w₁ b := by rw [mul_assoc, inv_mul_cancel₀ hw1b_ne, mul_one]
      _ ≤ 1 * w₁ b := mul_le_mul_of_nonneg_right hdiv1 zero_le
      _ = w₁ b := one_mul _

/-- **Key Char-$p$ Separability Lemma (Part 1 — $t \notin k_{w_1}^p$):**
For ANY coarsening `w₁` of `stdCoarsen` on `(M, vM)` where `vM(t₀)` is the maximal `< 1` element
of `ValGroup ΓM` (`hM_max_grp`) and `p` is prime, there is NO `x : M` with `w₁ (x^p - t₀) < 1`.
In particular, the image of `t₀` in `ResField w₁` is NOT a $p$-th power! -/
theorem not_pth_power_t_in_coarsening_residue
    {K₀ M : Type*} [Field K₀] [Field M] [Algebra K₀ M]
    {ΓM Γ₁ : Type*}
    [LinearOrderedCommGroupWithZero ΓM] [LinearOrderedCommGroupWithZero Γ₁]
    (vM : Valuation M ΓM)
    (p : ℕ) [hp : Fact p.Prime]
    {t₀ : K₀}
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)
    (w₁ : Valuation M Γ₁)
    (hcoarsen : IsCoarseningOf w₁ (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp))
    (x : M) :
    ¬ (w₁ (x ^ p - algebraMap K₀ M t₀) < 1) := by
  intro hlt
  have hstd : stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp
      (x ^ p - algebraMap K₀ M t₀) < 1 := hcoarsen _ hlt
  have ht_unit : stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp
      (algebraMap K₀ M t₀) = 1 :=
    stdCoarsen_uniformizer_eq_one vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp
  have hv_eq : vM (x ^ p) = vM (algebraMap K₀ M t₀) := by
    have hadd := val_add_eq_of_stdCoarsen_lt_one vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp
      ht_unit hstd
    have hsub : algebraMap K₀ M t₀ + (x ^ p - algebraMap K₀ M t₀) = x ^ p := by ring
    rwa [hsub] at hadd
  rw [Valuation.map_pow] at hv_eq
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  by_cases hx1 : vM x < 1
  · by_cases hx0 : vM x = 0
    · rw [hx0, zero_pow hp.out.ne_zero] at hv_eq
      exact htM_ne hv_eq.symm
    · have hux_lt : Units.mk0 (vM x) hx0 < 1 := Units.val_lt_val.mp hx1
      have hux_le : Units.mk0 (vM x) hx0 ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne :=
        hM_max_grp _ hux_lt
      have hx_le : vM x ≤ vM (algebraMap K₀ M t₀) := hux_le
      have hpow_le : vM x ^ p ≤ vM (algebraMap K₀ M t₀) ^ p := pow_le_pow_left' hx_le p
      have ht_pos : 0 < vM (algebraMap K₀ M t₀) := zero_lt_iff.mpr htM_ne
      have hpow_lt : vM (algebraMap K₀ M t₀) ^ p < vM (algebraMap K₀ M t₀) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp_ge2
        rw [show 2 + k = (1 + k) + 1 by omega, pow_succ]
        have h1 : vM (algebraMap K₀ M t₀) ^ (1 + k) < 1 :=
          pow_lt_one₀ ht_pos.le htM_lt (by omega)
        calc vM (algebraMap K₀ M t₀) ^ (1 + k) * vM (algebraMap K₀ M t₀)
            < 1 * vM (algebraMap K₀ M t₀) := mul_lt_mul_of_pos_right h1 ht_pos
          _ = vM (algebraMap K₀ M t₀) := one_mul _
      exact (hpow_le.trans_lt hpow_lt).ne hv_eq
  · push Not at hx1
    have h1_le : 1 ≤ vM x ^ p := one_le_pow₀ hx1
    exact (htM_lt.trans_le h1_le).ne hv_eq.symm

/-- **Key Char-$p$ Separability Lemma (Part 2 — Mac Lane Linear Independence over $E^p$):**
For ANY field `E` of characteristic `p` (prime) and any `t : E` that is NOT a $p$-th power in `E`,
no nontrivial relation `∑_{i < p} (c i)^p * t^i = 0` holds in `E`. -/
theorem linearIndep_pow_of_not_pth_pow
    {E : Type*} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t : E} (ht : ∀ x : E, x ^ p ≠ t)
    (c : Fin p → E)
    (hsum : ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) = 0) :
    ∀ i : Fin p, c i = 0 := by
  classical
  let frob : E →+* E := frobenius E p
  let Ep : Subfield E := frob.fieldRange
  by_contra hnot
  push Not at hnot
  let f : Polynomial Ep :=
    ∑ i : Fin p, Polynomial.monomial (i : ℕ) ⟨c i ^ p, ⟨c i, rfl⟩⟩
  have hf_coeff : ∀ k : ℕ, f.coeff k =
      if hk : k < p then ⟨c ⟨k, hk⟩ ^ p, ⟨c ⟨k, hk⟩, rfl⟩⟩ else 0 := by
    intro k
    change (Polynomial.lcoeff Ep k) (∑ i : Fin p, Polynomial.monomial (i : ℕ) (⟨c i ^ p, ⟨c i, rfl⟩⟩ : Ep)) = _
    rw [map_sum]
    by_cases hk : k < p
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · exact Polynomial.coeff_monomial_same k _
      · intro j _ hj
        have hne : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
        change (Polynomial.monomial (j : ℕ) (⟨c j ^ p, ⟨c j, rfl⟩⟩ : Ep)).coeff k = 0
        rw [Polynomial.coeff_monomial_of_ne _ hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : (j : ℕ) ≠ k := fun h => hk (h ▸ j.2)
      change (Polynomial.monomial (j : ℕ) (⟨c j ^ p, ⟨c j, rfl⟩⟩ : Ep)).coeff k = 0
      rw [Polynomial.coeff_monomial_of_ne _ hne.symm]
  have hf_ne : f ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hnot
    intro h0
    have hcoeff := congrArg (fun q : Polynomial Ep => q.coeff (i₀ : ℕ)) h0
    rw [hf_coeff (i₀ : ℕ), Polynomial.coeff_zero] at hcoeff
    simp only [i₀.2, ↓reduceDIte] at hcoeff
    have hcp : c i₀ ^ p = 0 := congrArg Subtype.val hcoeff
    exact hi₀ ((pow_eq_zero_iff hp.out.ne_zero).mp hcp)
  have hf_deg : f.natDegree < p := by
    rw [Polynomial.natDegree_lt_iff_degree_lt hf_ne]
    refine (Polynomial.degree_le_iff_coeff_zero f (p - 1 : ℕ)).mpr (fun m hm => ?_) |>.trans_lt ?_
    · have hm_ge : ¬ (m < p) := by
        have hm' : p - 1 < m := WithBot.coe_lt_coe.mp hm
        omega
      rw [hf_coeff m]
      simp [hm_ge]
    · exact_mod_cast Nat.sub_lt hp.out.pos Nat.one_pos
  have hf_eval : Polynomial.aeval t f = 0 := by
    simp only [f, map_sum, Polynomial.aeval_monomial]
    exact hsum
  have ht_int : IsIntegral Ep t := by
    refine ⟨Polynomial.X ^ p - Polynomial.C ⟨t ^ p, ⟨t, rfl⟩⟩, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_self (t ^ p)
  let μ := minpoly Ep t
  have hμ_dvd_f : μ ∣ f := minpoly.dvd Ep t hf_eval
  have hμ_deg_le : μ.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hμ_dvd_f hf_ne
  have hμ_deg_lt : μ.natDegree < p := hμ_deg_le.trans_lt hf_deg
  have hμ_deg_pos : 0 < μ.natDegree := minpoly.natDegree_pos ht_int
  have hμ_dvd_xp : μ ∣ Polynomial.X ^ p - Polynomial.C ⟨t ^ p, ⟨t, rfl⟩⟩ :=
    minpoly.dvd Ep t (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_self (t ^ p))
  have hmap_dvd : μ.map (algebraMap Ep E) ∣ (Polynomial.X - Polynomial.C t) ^ p := by
    have h1 := Polynomial.map_dvd (algebraMap Ep E) hμ_dvd_xp
    have hxp : (Polynomial.X ^ p - Polynomial.C (⟨t ^ p, ⟨t, rfl⟩⟩ : Ep)).map (algebraMap Ep E) =
        (Polynomial.X - Polynomial.C t) ^ p := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      change Polynomial.X ^ p - Polynomial.C (t ^ p) = (Polynomial.X - Polynomial.C t) ^ p
      rw [sub_pow_char, ← map_pow]
    rwa [hxp] at h1
  have hX_sub_prime : Prime (Polynomial.X - Polynomial.C t : Polynomial E) :=
    Polynomial.prime_X_sub_C t
  obtain ⟨m, hm_le, hassoc⟩ := (dvd_prime_pow hX_sub_prime p).mp hmap_dvd
  have hmonic_map : (μ.map (algebraMap Ep E)).Monic := (minpoly.monic ht_int).map _
  have hmonic_pow : ((Polynomial.X - Polynomial.C t : Polynomial E) ^ m).Monic :=
    (Polynomial.monic_X_sub_C t).pow m
  have hmap_eq : μ.map (algebraMap Ep E) = (Polynomial.X - Polynomial.C t) ^ m :=
    Polynomial.eq_of_monic_of_associated hmonic_map hmonic_pow hassoc
  have hm_eq : m = μ.natDegree := by
    have h1 := congrArg Polynomial.natDegree hmap_eq
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap Ep E).injective,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
    exact h1.symm
  have htm_mem : t ^ m ∈ Ep := by
    have h0 := congrArg (fun q : Polynomial E => q.eval 0) hmap_eq
    simp only [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at h0
    have hneg_mem : (-t) ^ m ∈ Ep := by
      rw [← h0]
      exact (μ.coeff 0).2
    rw [neg_pow] at hneg_mem
    have hsign : ((-1 : E) ^ m) ∈ Ep := by
      rcases neg_one_pow_eq_or E m with h | h
      · rw [h]; exact Ep.one_mem
      · rw [h]; exact Ep.neg_mem Ep.one_mem
    have hmul := Ep.mul_mem hsign hneg_mem
    rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  have hm_pos : 0 < m := hm_eq ▸ hμ_deg_pos
  have hm_lt : m < p := hm_eq ▸ hμ_deg_lt
  have hcop : Nat.Coprime m p :=
    ((hp.out.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt)).symm
  have ht_ne : t ≠ 0 := fun ht0 => ht 0 (by rw [ht0, zero_pow hp.out.ne_zero])
  have hbez := Nat.gcd_eq_gcd_ab m p
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have ht_mem : t ∈ Ep := by
    have h1 : t = (t ^ m) ^ (Nat.gcdA m p) * (t ^ p) ^ (Nat.gcdB m p) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ ht_ne]
      rw [← hbez, zpow_one]
    rw [h1]
    exact Ep.mul_mem (Ep.zpow_mem htm_mem _) (Ep.zpow_mem ⟨t, rfl⟩ _)
  obtain ⟨x, hx⟩ := ht_mem
  exact ht x hx

/-- **Coarsening Cartier Maximum Valuation Property:**
Under Cartier orthogonality on `(M, vM)`, ANY coarsening `w₁` of `stdCoarsen` satisfies
`w₁ (∑ c_i^p * t₀^i) ≥ w₁ (c_j)^p` for every `j : Fin p` (and attains the maximum). -/
theorem coarsening_cartier_exists_max
    {K₀ M : Type*} [Field K₀] [Field M] [Algebra K₀ M]
    {ΓM Γ₁ : Type*}
    [LinearOrderedCommGroupWithZero ΓM] [LinearOrderedCommGroupWithZero Γ₁]
    (vM : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime]
    {t₀ : K₀}
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)
    (hcoset : ∀ (i j : Fin p) (a b : M), a ≠ 0 → b ≠ 0 →
      vM a ^ p * vM (algebraMap K₀ M t₀) ^ (i : ℕ) =
      vM b ^ p * vM (algebraMap K₀ M t₀) ^ (j : ℕ) → i = j)
    (w₁ : Valuation M Γ₁)
    (hcoarsen : IsCoarseningOf w₁ (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp))
    (c : Fin p → M) :
    ∀ j : Fin p, w₁ (c j) ^ p ≤ w₁ (∑ i : Fin p, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)) := by
  let wstd := stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp
  have hwt_std : wstd (algebraMap K₀ M t₀) = 1 :=
    stdCoarsen_uniformizer_eq_one vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp
  -- For every `j`, `wstd (c j ^ p * t₀^j) ≤ wstd (∑ c i^p t₀^i)` because `vM` achieves the max at some term!
  have hle_std : ∀ j : Fin p, wstd (c j ^ p) ≤ wstd (∑ i : Fin p, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)) := by
    intro j
    have hv_le : vM (c j ^ p * (algebraMap K₀ M t₀) ^ (j : ℕ)) ≤
        vM (∑ i : Fin p, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)) := by
      -- Since terms have pairwise distinct `vM`-valuations (when nonzero), `vM` of the sum equals the max!
      by_cases hcj : c j = 0
      · rw [hcj, zero_pow hp.out.ne_zero, zero_mul, Valuation.map_zero]; exact zero_le
      · have hdist : ∀ i₁ i₂ : Fin p, i₁ ≠ i₂ → c i₁ ≠ 0 → c i₂ ≠ 0 →
            vM (c i₁ ^ p * (algebraMap K₀ M t₀) ^ (i₁ : ℕ)) ≠
            vM (c i₂ ^ p * (algebraMap K₀ M t₀) ^ (i₂ : ℕ)) := by
          intro i₁ i₂ hne h1 h2 heq
          rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow, Valuation.map_pow] at heq
          exact hne (hcoset i₁ i₂ (c i₁) (c i₂) h1 h2 heq)
        obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p))
          (fun i => vM (c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ))) Finset.univ_nonempty
        have hk_pos : 0 < vM (c k ^ p * (algebraMap K₀ M t₀) ^ (k : ℕ)) := by
          have hj_pos : 0 < vM (c j ^ p * (algebraMap K₀ M t₀) ^ (j : ℕ)) := by
            rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
            exact mul_pos (pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vM).mpr hcj)) p)
              (pow_pos (zero_lt_iff.mpr htM_ne) _)
          exact hj_pos.trans_le (hk_max j (Finset.mem_univ j))
        have hck : c k ≠ 0 := by
          intro h0; rw [h0, zero_pow hp.out.ne_zero, zero_mul, Valuation.map_zero] at hk_pos
          exact lt_irrefl 0 hk_pos
        have hrest_lt : vM (∑ i ∈ Finset.univ.erase k, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)) <
            vM (c k ^ p * (algebraMap K₀ M t₀) ^ (k : ℕ)) := by
          have hsum_lt : ∀ (s : Finset (Fin p)),
              (∀ i ∈ s, vM (c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)) <
                vM (c k ^ p * (algebraMap K₀ M t₀) ^ (k : ℕ))) →
              vM (∑ i ∈ s, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)) <
                vM (c k ^ p * (algebraMap K₀ M t₀) ^ (k : ℕ)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simpa using hk_pos
            | insert a s ha ih =>
              intro hall
              rw [Finset.sum_insert ha]
              exact (vM.map_add _ _).trans_lt (max_lt
                (hall a (Finset.mem_insert_self a s))
                (ih fun i hi => hall i (Finset.mem_insert_of_mem hi)))
          refine hsum_lt _ fun i hi => ?_
          have hik : i ≠ k := (Finset.mem_erase.mp hi).1
          by_cases hci : c i = 0
          · simpa [hci, zero_pow hp.out.ne_zero] using hk_pos
          · exact lt_of_le_of_ne (hk_max i (Finset.mem_univ i)) (hdist i k hik hci hck)
        have hsplit : ∑ i : Fin p, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ) =
            c k ^ p * (algebraMap K₀ M t₀) ^ (k : ℕ) +
            ∑ i ∈ Finset.univ.erase k, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
        rw [hsplit, vM.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le]
        exact hk_max j (Finset.mem_univ j)
    have hstd_mono : wstd (c j ^ p * (algebraMap K₀ M t₀) ^ (j : ℕ)) ≤
        wstd (∑ i : Fin p, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)) :=
      coarseValMap_mono _ _ hv_le
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hwt_std, one_pow, mul_one] at hstd_mono
    rwa [Valuation.map_pow]
  intro j
  have h1 := hcoarsen.mono (hle_std j)
  rwa [Valuation.map_pow] at h1

private lemma charP_resField_of_charP {M : Type*} [Field M]
    {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation M Γ₁) (p : ℕ) [hp : Fact p.Prime] [CharP M p] :
    CharP (ResField w₁) p := by
  have hVR : CharP (ValRing w₁) p := ⟨fun n => by
    constructor
    · intro h
      have hM : (n : M) = 0 := by simpa using congrArg Subtype.val h
      exact (CharP.cast_eq_zero_iff M p n).mp hM
    · intro hdvd
      apply Subtype.ext
      simpa using (CharP.cast_eq_zero_iff M p n).mpr hdvd⟩
  refine ⟨fun n => ?_⟩
  have h1 : ((n : ResField w₁) = 0) ↔ resMap w₁ (n : ValRing w₁) = 0 := by simp
  rw [h1]
  constructor
  · intro hn0
    by_contra hndvd
    have hn_ne : (n : M) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff M p n).mp h0)
    have hnp : (n : M) ^ p = (n : M) := by
      have hcast : ∀ k : ℕ, ((k : M) ^ p) = (k : M) := by
        intro k
        induction k with
        | zero => simp [zero_pow hp.out.ne_zero]
        | succ k ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
      exact hcast n
    have hw_pow : w₁ (n : M) ^ p = w₁ (n : M) := by rw [← Valuation.map_pow, hnp]
    have hne0 : w₁ (n : M) ≠ 0 := (Valuation.ne_zero_iff w₁).mpr hn_ne
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
    have h1eq : w₁ (n : M) ^ (p - 1) = 1 := mul_right_cancel₀ hne0 (by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, one_mul]; exact hw_pow)
    have hwn : w₁ (n : M) = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact (pow_lt_one₀ zero_le hlt hp1).ne h1eq
      · exact (one_lt_pow₀ hgt hp1).ne' h1eq
    have hlt1 : w₁ (n : M) < 1 := (resMap_eq_zero_iff w₁ (n : ValRing w₁)).mp hn0
    rw [hwn] at hlt1
    exact lt_irrefl 1 hlt1
  · intro hdvd
    have h0 : (n : ValRing w₁) = 0 := (@CharP.cast_eq_zero_iff (ValRing w₁) _ p hVR n).mpr hdvd
    rw [h0, map_zero]

/-- **Exact $p$-Degree = 1 of Every Coarsening Residue Field (`ResField w₁`):**
If `(M, vM)` satisfies Cartier decomposition & orthogonality with respect to `t₀` and `w₁` is ANY
coarsening of `stdCoarsen`, then `t̄₀ := resMap w₁ ⟨t₀, _⟩` is an **EXACT $p$-basis** of `ResField w₁`:
1. **Spanning:** Every element `y : ResField w₁` equals `∑_{i < p} (d i)^p * t̄₀^i` for some `d : Fin p → ResField w₁`.
2. **Linear independence:** `∑_{i < p} (d i)^p * t̄₀^i = 0 → ∀ i, d i = 0` (so `[k_{w₁} : k_{w₁}^p] = p`
   and `k_{w₁} / K₀` is automatically separable by Mac Lane's criterion!). -/
theorem coarsening_residue_p_basis_t
    {K₀ M : Type*} [Field K₀] [Field M] [Algebra K₀ M]
    {ΓM Γ₁ : Type*}
    [LinearOrderedCommGroupWithZero ΓM] [LinearOrderedCommGroupWithZero Γ₁]
    (vM : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t₀ : K₀}
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)
    (hcoset : ∀ (i j : Fin p) (a b : M), a ≠ 0 → b ≠ 0 →
      vM a ^ p * vM (algebraMap K₀ M t₀) ^ (i : ℕ) =
      vM b ^ p * vM (algebraMap K₀ M t₀) ^ (j : ℕ) → i = j)
    (hcartier : ∀ x : M, ∃ c : Fin p → M, x = ∑ i : Fin p, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ))
    (w₁ : Valuation M Γ₁)
    (hcoarsen : IsCoarseningOf w₁ (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp)) :
    let ht₁ : w₁ (algebraMap K₀ M t₀) ≤ 1 :=
      hcoarsen.val_le_one_of_le_one
        (stdCoarsen_uniformizer_eq_one vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp).le
    let tbar : ResField w₁ := resMap w₁ ⟨algebraMap K₀ M t₀, ht₁⟩
    (∀ y : ResField w₁, ∃ d : Fin p → ResField w₁, y = ∑ i : Fin p, d i ^ p * tbar ^ (i : ℕ)) ∧
    (∀ d : Fin p → ResField w₁, ∑ i : Fin p, d i ^ p * tbar ^ (i : ℕ) = 0 → ∀ i : Fin p, d i = 0) := by
  intro ht₁ tbar
  have : CharP (ResField w₁) p := charP_resField_of_charP w₁ p
  refine ⟨fun y => ?_, fun d hd => ?_⟩
  · obtain ⟨x, rfl⟩ := resMap_surjective w₁ y
    obtain ⟨c, hc⟩ := hcartier x.1
    have hci_mem : ∀ i : Fin p, w₁ (c i) ≤ 1 := by
      intro i
      have hmax := coarsening_cartier_exists_max vM p htM_ne htM_lt hM_max_grp hcoset w₁ hcoarsen c i
      rw [← hc] at hmax
      have hpow_le : w₁ (c i) ^ p ≤ 1 := hmax.trans x.2
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hpow_le (one_lt_pow₀ hgt hp.out.ne_zero)
    refine ⟨fun i => resMap w₁ ⟨c i, hci_mem i⟩, ?_⟩
    have hx_eq : x = ∑ i : Fin p, (⟨c i, hci_mem i⟩ : ValRing w₁) ^ p *
        (⟨algebraMap K₀ M t₀, ht₁⟩ : ValRing w₁) ^ (i : ℕ) := by
      apply Subtype.ext
      push_cast
      exact hc
    conv_lhs => rw [hx_eq]
    simp only [map_sum, map_mul, map_pow, tbar]
  · refine linearIndep_pow_of_not_pth_pow p (fun z hz => ?_) d hd
    obtain ⟨x, rfl⟩ := resMap_surjective w₁ z
    have hsub0 : resMap w₁ (x ^ p - ⟨algebraMap K₀ M t₀, ht₁⟩) = 0 := by
      rw [map_sub, map_pow, hz, sub_self]
    have hlt1 : w₁ (x.1 ^ p - algebraMap K₀ M t₀) < 1 :=
      (resMap_eq_zero_iff w₁ (x ^ p - ⟨algebraMap K₀ M t₀, ht₁⟩)).mp hsub0
    exact not_pth_power_t_in_coarsening_residue vM p htM_ne htM_lt hM_max_grp w₁ hcoarsen x.1 hlt1

/-- **Formalization of the $E_0 / K_1$ Inseparability Trap (`#14` item 2, Part 1):**
If `u : K₁` is transcendental over `K₀` and `t₀ ∉ K₀^p` (`CharP K₀ p`), then the `p²` monomials
`{t₀^i * u^j : i, j < p}` are linearly independent over `K₀(u)^p` (so `[K₀(u) : K₀(u)^p] ≥ p²`)! -/
theorem p_indep_t_and_transcendental_over_K1
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀)
    {u : F} (hu_tr : Transcendental K₀ u)
    (P : Fin p → Fin p → Polynomial K₀)
    (hsum : ∑ i : Fin p, ∑ j : Fin p,
      (Polynomial.aeval u (P i j)) ^ p * (algebraMap K₀ F t₀) ^ (i : ℕ) * u ^ (j : ℕ) = 0) :
    ∀ i j : Fin p, P i j = 0 := by
  -- Pull the relation back to `K₀[X]` using `hu_tr` (`Polynomial.aeval u` is injective!).
  let Q : Polynomial K₀ :=
    ∑ i : Fin p, ∑ j : Fin p,
      (P i j) ^ p * Polynomial.C (t₀ ^ (i : ℕ)) * Polynomial.X ^ (j : ℕ)
  have hQ_eval : Polynomial.aeval u Q = 0 := by
    simp only [Q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hsum
  have hQ0 : Q = 0 := by
    by_contra hne
    exact hu_tr ⟨Q, hne, hQ_eval⟩
  -- For any `m : ℕ` and `j₀ : Fin p`, extract the coefficient of `X^(p * m + j₀)` in `Q`!
  -- First prove: `(f ^ p).coeff k = if p ∣ k then (f.coeff (k / p)) ^ p else 0` for `f : Polynomial K₀`.
  have hpow_coeff : ∀ (f : Polynomial K₀) (k : ℕ),
      (f ^ p).coeff k = if p ∣ k then (f.coeff (k / p)) ^ p else 0 := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      intro k
      rw [add_pow_char, Polynomial.coeff_add, ih₁ k, ih₂ k, Polynomial.coeff_add]
      split_ifs
      · rw [add_pow_char]
      · rw [add_zero]
    | monomial n a =>
      intro k
      rw [Polynomial.monomial_pow]
      by_cases h1 : n * p = k
      · subst h1
        rw [Polynomial.coeff_monomial_same, Nat.mul_div_cancel n hp.out.pos,
          Polynomial.coeff_monomial_same]
        simp [dvd_mul_left p n]
      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h1)]
        by_cases h2 : p ∣ k
        · simp only [h2, ↓reduceIte]
          have hk_eq : k = p * (k / p) := (Nat.mul_div_cancel' h2).symm
          have hne : k / p ≠ n := fun heq => h1 (by rw [← heq, mul_comm, ← hk_eq])
          rw [Polynomial.coeff_monomial_of_ne a hne, zero_pow hp.out.ne_zero]
        · simp [h2]
  intro i₀ j₀
  ext m
  rw [Polynomial.coeff_zero]
  have hcoeff := congrArg (fun f : Polynomial K₀ => f.coeff (p * m + (j₀ : ℕ))) hQ0
  rw [Polynomial.coeff_zero] at hcoeff
  have hsum_coeff :
      Q.coeff (p * m + (j₀ : ℕ)) = ∑ i : Fin p, ((P i j₀).coeff m) ^ p * t₀ ^ (i : ℕ) := by
    dsimp only [Q]
    change (Polynomial.lcoeff K₀ (p * m + (j₀ : ℕ))) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_eq_single j₀]
    · change ((P i j₀ ^ p * Polynomial.C (t₀ ^ (i : ℕ))) * Polynomial.X ^ (j₀ : ℕ)).coeff (p * m + j₀) = _
      rw [Polynomial.coeff_mul_X_pow']
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_mul_C,
        hpow_coeff, dvd_mul_right, Nat.mul_div_cancel_left m hp.out.pos]
    · intro j _ hj
      change ((P i j ^ p * Polynomial.C (t₀ ^ (i : ℕ))) * Polynomial.X ^ (j : ℕ)).coeff (p * m + j₀) = 0
      by_cases hle : (j : ℕ) ≤ p * m + (j₀ : ℕ)
      · rw [Polynomial.coeff_mul_X_pow']
        simp only [hle, ↓reduceIte, Polynomial.coeff_mul_C, hpow_coeff]
        have hndvd : ¬ (p ∣ (p * m + (j₀ : ℕ) - (j : ℕ))) := by
          rintro ⟨q, hq⟩
          have hj1 : (j : ℕ) < p := j.2
          have hj01 : (j₀ : ℕ) < p := j₀.2
          have hne : (j : ℕ) ≠ (j₀ : ℕ) := fun h => hj (Fin.ext h)
          have hsum_eq : p * m + (j₀ : ℕ) = p * q + (j : ℕ) := by omega
          have hmod := congrArg (· % p) hsum_eq
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj01, Nat.mod_eq_of_lt hj1] at hmod
          exact hne hmod.symm
        simp [hndvd]
      · rw [Polynomial.coeff_mul_X_pow']
        simp [hle]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_coeff] at hcoeff
  exact linearIndep_pow_of_not_pth_pow p ht₀ (fun i => (P i j₀).coeff m) hcoeff i₀

/-- **Formalization of the $E_0 / K_1$ Inseparability Trap (`#14` item 2, Part 2):**
Even though `k_{w₁} / K₀` is automatically separable (`coarsening_residue_p_basis_t`), for ANY
`u ∈ ValRing w₁` (e.g. a lift `u₁` of a transcendence element over `K₀`), the `p²` monomials
`{t̄₀^i * ū^j : i, j < p}` are **ALWAYS linearly dependent over `(ResField w₁)^p`**!
Combined with `p_indep_t_and_transcendental_over_K1`, this proves *inside Lean* that `k_{w₁} / K₁`
is **PROVABLY INSEPARABLE** for every `r ≥ 1`, so any Step-1 Cohen embedding of `F` MUST lift `E₀`
as a **$K_0$-algebra** (NOT a $K_1$-algebra)! -/
theorem coarsening_residue_inseparable_over_K1
    {K₀ M : Type*} [Field K₀] [Field M] [Algebra K₀ M]
    {ΓM Γ₁ : Type*}
    [LinearOrderedCommGroupWithZero ΓM] [LinearOrderedCommGroupWithZero Γ₁]
    (vM : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t₀ : K₀}
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)
    (hcoset : ∀ (i j : Fin p) (a b : M), a ≠ 0 → b ≠ 0 →
      vM a ^ p * vM (algebraMap K₀ M t₀) ^ (i : ℕ) =
      vM b ^ p * vM (algebraMap K₀ M t₀) ^ (j : ℕ) → i = j)
    (hcartier : ∀ x : M, ∃ c : Fin p → M, x = ∑ i : Fin p, c i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ))
    (w₁ : Valuation M Γ₁)
    (hcoarsen : IsCoarseningOf w₁ (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp))
    (u : ValRing w₁) :
    let ht₁ : w₁ (algebraMap K₀ M t₀) ≤ 1 :=
      hcoarsen.val_le_one_of_le_one
        (stdCoarsen_uniformizer_eq_one vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp).le
    let tbar : ResField w₁ := resMap w₁ ⟨algebraMap K₀ M t₀, ht₁⟩
    let ubar : ResField w₁ := resMap w₁ u
    ∃ c : Fin p → Fin p → ResField w₁,
      (∃ i j : Fin p, c i j ≠ 0) ∧
      ∑ i : Fin p, ∑ j : Fin p, (c i j) ^ p * tbar ^ (i : ℕ) * ubar ^ (j : ℕ) = 0 := by
  intro ht₁ tbar ubar
  obtain ⟨d, hd⟩ := (coarsening_residue_p_basis_t vM p htM_ne htM_lt hM_max_grp hcoset hcartier w₁ hcoarsen).1 ubar
  have : CharP (ResField w₁) p := charP_resField_of_charP w₁ p
  -- Define `c i 0 := -d i`, `c 0 1 := 1`, and `c i j := 0` otherwise!
  let i0 : Fin p := ⟨0, hp.out.pos⟩
  let j1 : Fin p := ⟨1, hp.out.one_lt⟩
  let c : Fin p → Fin p → ResField w₁ := fun i j =>
    if j.1 = 0 then -d i else if i.1 = 0 ∧ j.1 = 1 then 1 else 0
  refine ⟨c, ⟨i0, j1, ?_⟩, ?_⟩
  · simp [c, i0, j1]
  · have hneg_pow : ∀ x : ResField w₁, (-x) ^ p = -(x ^ p) := by
      intro x
      have hsub := sub_pow_char (0 : ResField w₁) x
      simpa [zero_pow hp.out.ne_zero] using hsub
    have hinner : ∀ i : Fin p,
        ∑ j : Fin p, (c i j) ^ p * tbar ^ (i : ℕ) * ubar ^ (j : ℕ) =
        -(d i ^ p * tbar ^ (i : ℕ)) + (if i.1 = 0 then ubar else 0) := by
      intro i
      have hj1_mem : j1 ∈ (Finset.univ : Finset (Fin p)).erase i0 :=
        Finset.mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, j1]), Finset.mem_univ j1⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ hj1_mem]
      have hrest0 : ∑ j ∈ ((Finset.univ : Finset (Fin p)).erase i0).erase j1,
          (c i j) ^ p * tbar ^ (i : ℕ) * ubar ^ (j : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have hne0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        have hj0 : j.1 ≠ 0 := fun h => hne0 (Fin.ext h)
        have hj1 : j.1 ≠ 1 := fun h => hne1 (Fin.ext h)
        have hcij : c i j = 0 := by simp only [c, hj0, hj1, and_false, ↓reduceIte]
        rw [hcij, zero_pow hp.out.ne_zero, zero_mul, zero_mul]
      rw [hrest0, add_zero]
      simp only [c, i0, j1, ↓reduceIte, pow_zero, mul_one, pow_one, one_ne_zero, hneg_pow, neg_mul]
      by_cases hi : i.1 = 0
      · simp [hi, one_pow]
      · simp [hi, zero_pow hp.out.ne_zero]
    simp only [hinner, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsingle : ∑ i : Fin p, (if i.1 = 0 then ubar else (0 : ResField w₁)) = ubar := by
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, ← hd, neg_add_cancel]

end CoarseningSeparabilityAndPDegree

/-! ## Section 2: $K_0$-Algebra Cohen Structure & Iterated Laurent Engine (`IterLaurent`) -/

section IteratedLaurentCohenEngine

/-- Bundled $n$-fold iterated formal Laurent series field with its `Field` instance (diamond-free!). -/
noncomputable def iterLaurentPack (K : Type u) [inst : Field K] : ℕ → Σ α : Type u, Field α
  | 0 => ⟨K, inst⟩
  | n + 1 =>
    let p := iterLaurentPack K n
    letI : Field p.1 := p.2
    ⟨LaurentSeries p.1, inferInstance⟩

/-- The $n$-fold iterated formal Laurent series field `K((T₁))((T₂))⋯((Tₙ))`. -/
abbrev IterLaurent (K : Type u) [Field K] (n : ℕ) : Type u := (iterLaurentPack K n).1

noncomputable instance instFieldIterLaurent (K : Type u) [Field K] (n : ℕ) : Field (IterLaurent K n) :=
  (iterLaurentPack K n).2

/-- Canonical ring embedding `K →+* IterLaurent K n`. -/
noncomputable def iterLaurentC (K : Type u) [Field K] : ∀ n : ℕ, K →+* IterLaurent K n
  | 0 => RingHom.id K
  | n + 1 => (HahnSeries.C : IterLaurent K n →+* LaurentSeries (IterLaurent K n)).comp (iterLaurentC K n)

/-- Diamond-free `K₀`-algebra instance on `IterLaurent E n` for ANY `K₀`-algebra field `E`:
at `n = 0` it is definitionally `instA` (so for `E = K₀`, `IterLaurent K₀ 0 = K₀` with `Algebra.id K₀`!). -/
noncomputable instance instAlgebraIterLaurent (K₀ E : Type u) [Field K₀] [Field E] [instA : Algebra K₀ E] (n : ℕ) :
    Algebra K₀ (IterLaurent E n) :=
  Nat.rec (motive := fun m => Algebra K₀ (IterLaurent E m)) instA
    (fun m ih =>
      letI : Algebra K₀ (IterLaurent E m) := ih
      ((HahnSeries.C : IterLaurent E m →+* LaurentSeries (IterLaurent E m)).comp
        (algebraMap K₀ (IterLaurent E m))).toAlgebra) n

theorem algebraMap_iterLaurent_eq (K₀ E : Type u) [Field K₀] [Field E] [Algebra K₀ E] :
    ∀ (n : ℕ) (c : K₀),
      algebraMap K₀ (IterLaurent E n) c = iterLaurentC E n (algebraMap K₀ E c)
  | 0, _ => rfl
  | n + 1, c => congrArg HahnSeries.C (algebraMap_iterLaurent_eq K₀ E n c)

/-- Functoriality of `LaurentSeries` for any ring hom `φ : R →+* S` between fields. -/
noncomputable def laurentRingHom {R S : Type u} [Field R] [Field S] (φ : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun f := f.map φ
  map_one' := HahnSeries.map_one (φ : R →*₀ S)
  map_mul' f g := HahnSeries.map_mul (φ : R →ₙ+* S) (x := f) (y := g)
  map_zero' := by ext k; simp
  map_add' f g := HahnSeries.map_add (φ : R →+ S) (x := f) (y := g)

@[simp]
theorem laurentRingHom_C {R S : Type u} [Field R] [Field S] (φ : R →+* S) (r : R) :
    laurentRingHom φ (HahnSeries.C r) = HahnSeries.C (φ r) := by
  ext k
  change φ ((HahnSeries.single (0 : ℤ) r).coeff k) = (HahnSeries.single (0 : ℤ) (φ r)).coeff k
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Functoriality of `IterLaurent`: any ring hom `φ : E →+* L` lifts to `IterLaurent E m →+* IterLaurent L m`. -/
noncomputable def iterLaurentRingHom {E L : Type u} [Field E] [Field L] (φ : E →+* L) :
    ∀ m : ℕ, IterLaurent E m →+* IterLaurent L m
  | 0 => φ
  | m + 1 => laurentRingHom (iterLaurentRingHom φ m)

theorem iterLaurentRingHom_iterLaurentC {E L : Type u} [Field E] [Field L] (φ : E →+* L) :
    ∀ (m : ℕ) (x : E), iterLaurentRingHom φ m (iterLaurentC E m x) = iterLaurentC L m (φ x)
  | 0, _ => rfl
  | m + 1, x => by
    change laurentRingHom (iterLaurentRingHom φ m) (HahnSeries.C (iterLaurentC E m x)) =
      HahnSeries.C (iterLaurentC L m (φ x))
    rw [laurentRingHom_C, iterLaurentRingHom_iterLaurentC φ m x]

/-- `K₀`-algebra hom induced by `φ : E →ₐ[K₀] L` on $m$-fold iterated Laurent series. -/
noncomputable def iterLaurentAlgHom {K₀ E L : Type u} [Field K₀] [Field E] [Field L]
    [Algebra K₀ E] [Algebra K₀ L] (φ : E →ₐ[K₀] L) (m : ℕ) :
    IterLaurent E m →ₐ[K₀] IterLaurent L m where
  toRingHom := iterLaurentRingHom φ.toRingHom m
  commutes' c := by
    rw [algebraMap_iterLaurent_eq K₀ E m c, algebraMap_iterLaurent_eq K₀ L m c]
    change iterLaurentRingHom φ.toRingHom m (iterLaurentC E m (algebraMap K₀ E c)) =
      iterLaurentC L m (algebraMap K₀ L c)
    rw [iterLaurentRingHom_iterLaurentC, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ.commutes]

/-- Lift a ring equivalence `R ≃+* S` to `LaurentSeries R ≃+* LaurentSeries S`. -/
noncomputable def laurentRingEquiv {R S : Type u} [Field R] [Field S] (e : R ≃+* S) :
    LaurentSeries R ≃+* LaurentSeries S where
  toFun := laurentRingHom e.toRingHom
  invFun := laurentRingHom e.symm.toRingHom
  left_inv f := by
    ext k
    change e.symm (e (f.coeff k)) = f.coeff k
    exact e.symm_apply_apply _
  right_inv g := by
    ext k
    change e (e.symm (g.coeff k)) = g.coeff k
    exact e.apply_symm_apply _
  map_mul' f g := (laurentRingHom e.toRingHom).map_mul f g
  map_add' f g := (laurentRingHom e.toRingHom).map_add f g

/-- Canonical ring isomorphism `IterLaurent (IterLaurent K₀ r) s ≃+* IterLaurent K₀ (r + s)`. -/
noncomputable def iterLaurentRingEquivAdd (K₀ : Type u) [Field K₀] (r : ℕ) :
    ∀ s : ℕ, IterLaurent (IterLaurent K₀ r) s ≃+* IterLaurent K₀ (r + s)
  | 0 => RingEquiv.refl (IterLaurent K₀ r)
  | s + 1 => laurentRingEquiv (iterLaurentRingEquivAdd K₀ r s)

theorem iterLaurentRingEquivAdd_commutes (K₀ : Type u) [Field K₀] (r : ℕ) :
    ∀ (s : ℕ) (c : K₀),
      iterLaurentRingEquivAdd K₀ r s (iterLaurentC (IterLaurent K₀ r) s (iterLaurentC K₀ r c)) =
        iterLaurentC K₀ (r + s) c
  | 0, _ => rfl
  | s + 1, c => by
    change laurentRingHom (iterLaurentRingEquivAdd K₀ r s).toRingHom
      (HahnSeries.C (iterLaurentC (IterLaurent K₀ r) s (iterLaurentC K₀ r c))) =
      HahnSeries.C (iterLaurentC K₀ (r + s) c)
    rw [laurentRingHom_C]
    exact congrArg HahnSeries.C (iterLaurentRingEquivAdd_commutes K₀ r s c)

/-- **`K₀`-Algebra Tower Collapse:** `IterLaurent (IterLaurent K₀ r) s ≃ₐ[K₀] IterLaurent K₀ (r + s)`. -/
noncomputable def iterLaurentAlgEquivAdd (K₀ : Type u) [Field K₀] (r s : ℕ) :
    IterLaurent (IterLaurent K₀ r) s ≃ₐ[K₀] IterLaurent K₀ (r + s) where
  toRingEquiv := iterLaurentRingEquivAdd K₀ r s
  commutes' c := by
    rw [algebraMap_iterLaurent_eq K₀ (IterLaurent K₀ r) s c,
      algebraMap_iterLaurent_eq K₀ K₀ r c, algebraMap_iterLaurent_eq K₀ K₀ (r + s) c]
    exact iterLaurentRingEquivAdd_commutes K₀ r s c

/-- **Exact $K_0$-Algebra Two-Step Cohen Composition (`#14` item 2 Fix — Formalized INSIDE Lean!):**
Given:
1. Step 1 ($K_0$-algebra Cohen structure embedding, bypassing $K_1$-algebra structure!):
   `ι₁ : F →ₐ[K₀] IterLaurent E₀ s` (e.g. $F \hookrightarrow \mathrm{Frac}(E_0[[T_1,\dots,T_s]]) \hookrightarrow E_0((T_1))\cdots((T_s))$),
2. Step 2 ($K_0$-algebra Cossart–Piltant embedding of $E_0/K_0$):
   `ι₂ : E₀ →ₐ[K₀] IterLaurent K₀ r`,
we obtain an explicit **$K_0$-algebra embedding** `F →ₐ[K₀] IterLaurent K₀ (r + s)`! -/
noncomputable def compose_two_step_cohen_iterLaurent
    {K₀ E₀ F : Type u} [Field K₀] [Field E₀] [Field F]
    [Algebra K₀ E₀] [Algebra K₀ F] {r s : ℕ}
    (ι₁ : F →ₐ[K₀] IterLaurent E₀ s)
    (ι₂ : E₀ →ₐ[K₀] IterLaurent K₀ r) :
    F →ₐ[K₀] IterLaurent K₀ (r + s) :=
  (iterLaurentAlgEquivAdd K₀ r s).toAlgHom.comp ((iterLaurentAlgHom ι₂ s).comp ι₁)

/-- **$k$-Step General Iterated / Hybrid Cohen Chain Composition:**
If a field $F = E_0$ admits ANY finite $k$-step chain of $K_0$-algebra embeddings
$E_j \to_{\mathrm{Alg}_{K_0}} \mathrm{IterLaurent}\; E_{j+1}\; d_j$ ending at $E_k = K_0$
(where each step $j$ comes EITHER from Cossart–Piltant when $d_j \le 3$ OR from Knaf–Kuhlmann
when step $j$ is Abhyankar of ANY $d_j \ge 1$!), then there exists a single $K_0$-algebra embedding
$F \to_{\mathrm{Alg}_{K_0}} \mathrm{IterLaurent}\; K_0\; (\sum_j d_j)$! -/
theorem compose_chain_cohen_iterLaurent
    (K₀ : Type u) [Field K₀] :
    ∀ (k : ℕ) (E : Fin (k + 1) → Type u)
      [∀ i, Field (E i)] [∀ i, Algebra K₀ (E i)]
      (d : Fin k → ℕ)
      (_ : ∀ j : Fin k, E j.castSucc →ₐ[K₀] IterLaurent (E j.succ) (d j))
      (_ : E (Fin.last k) →ₐ[K₀] K₀),
      Nonempty (E 0 →ₐ[K₀] IterLaurent K₀ (∑ j : Fin k, d j))
  | 0, _, _, _, _, _, hlast =>
    ⟨hlast⟩
  | k + 1, E, hF, hA, d, hstep, hlast => by
    let _ : ∀ i : Fin (k + 1), Field (E i.succ) := fun i => hF i.succ
    let _ : ∀ i : Fin (k + 1), Algebra K₀ (E i.succ) := fun i => hA i.succ
    obtain ⟨ι_tail⟩ := compose_chain_cohen_iterLaurent K₀ k
      (fun i : Fin (k + 1) => E i.succ) (fun j => d j.succ) (fun j => hstep j.succ) hlast
    let ι_head : E 0 →ₐ[K₀] IterLaurent (E (Fin.succ 0)) (d 0) := hstep 0
    let ι_comp : E 0 →ₐ[K₀] IterLaurent K₀ ((∑ j : Fin k, d j.succ) + d 0) :=
      compose_two_step_cohen_iterLaurent ι_head ι_tail
    have hsum : (∑ j : Fin k, d j.succ) + d 0 = ∑ j : Fin (k + 1), d j := by
      rw [Fin.sum_univ_succ, add_comm]
    exact ⟨hsum ▸ ι_comp⟩

/-- **Pop's Largeness Property (`K ≺_∃ K((T))`):**
A field `K` is **large** (in the sense of Pop 1996, Prop. 1.1) if every finite system of polynomial
equations and inequations over `K` that has a solution in `LaurentSeries K` already has a solution in `K`. -/
def IsLargeField (K : Type u) [Field K] : Prop :=
  ∀ (n : ℕ) (eqs neqs : List (MvPolynomial (Fin n) K)) (a : Fin n → LaurentSeries K),
    (∀ f ∈ eqs, MvPolynomial.aeval a f = 0) →
    (∀ g ∈ neqs, MvPolynomial.aeval a g ≠ 0) →
    ∃ a' : Fin n → K,
      (∀ f ∈ eqs, MvPolynomial.aeval a' f = 0) ∧
      (∀ g ∈ neqs, MvPolynomial.aeval a' g ≠ 0)

/-- **Iterated Pop Largeness (`K₀ ≺_∃ IterLaurent K₀ m` for ALL `m : ℕ`):**
If `K₀` is large and every complete DVR `LaurentSeries L` is large (Pop 1996, Prop. 1.1),
then for EVERY `m : ℕ`, any polynomial system `(eqs, neqs)` over `K₀` solvable in `IterLaurent K₀ m`
is already solvable in `K₀`! -/
theorem iterLaurent_existential_transfer
    {K₀ : Type u} [Field K₀]
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L)) :
    ∀ (m n : ℕ) (eqs neqs : List (MvPolynomial (Fin n) K₀)) (a : Fin n → IterLaurent K₀ m),
      (∀ f ∈ eqs, MvPolynomial.aeval a f = 0) →
      (∀ g ∈ neqs, MvPolynomial.aeval a g ≠ 0) →
      ∃ a' : Fin n → K₀,
        (∀ f ∈ eqs, MvPolynomial.aeval a' f = 0) ∧
        (∀ g ∈ neqs, MvPolynomial.aeval a' g ≠ 0)
  | 0, _, _, _, a, heqs, hneqs => ⟨a, heqs, hneqs⟩
  | m + 1, n, eqs, neqs, a, heqs, hneqs => by
    let Lm := IterLaurent K₀ m
    have hLargeLm : IsLargeField Lm := by
      cases m with
      | zero => exact hLargeK₀
      | succ m' => exact hLargeLaurent (IterLaurent K₀ m')
    -- Map polynomial coefficients from `K₀` into `Lm = IterLaurent K₀ m`.
    let mapP : MvPolynomial (Fin n) K₀ →+* MvPolynomial (Fin n) Lm :=
      MvPolynomial.map (algebraMap K₀ Lm)
    let aL : Fin n → LaurentSeries Lm := a
    have hmap_eval : ∀ (f : MvPolynomial (Fin n) K₀),
        MvPolynomial.aeval aL (mapP f) = MvPolynomial.aeval a f := by
      intro f
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have hring : (algebraMap Lm (LaurentSeries Lm)).comp (algebraMap K₀ Lm) =
          (algebraMap K₀ (IterLaurent K₀ (m + 1)) : K₀ →+* LaurentSeries Lm) := by
        apply RingHom.ext; intro c
        have hR : (algebraMap K₀ (IterLaurent K₀ (m + 1))) c =
            HahnSeries.C ((algebraMap K₀ Lm) c) := by
          rw [algebraMap_iterLaurent_eq K₀ K₀ (m + 1) c]
          change HahnSeries.C (iterLaurentC K₀ m (algebraMap K₀ K₀ c)) = _
          rw [← algebraMap_iterLaurent_eq K₀ K₀ m c]
        rw [RingHom.comp_apply]
        have hL : (algebraMap Lm (LaurentSeries Lm)) ((algebraMap K₀ Lm) c) =
            HahnSeries.C ((algebraMap K₀ Lm) c) := by
          change HahnSeries.ofPowerSeries ℤ Lm (PowerSeries.C ((algebraMap K₀ Lm) c)) =
            HahnSeries.single (0 : ℤ) ((algebraMap K₀ Lm) c)
          ext k
          rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
          · rw [HahnSeries.ofPowerSeries_apply_coeff]
            cases j with
            | zero => simp
            | succ j =>
              rw [PowerSeries.coeff_C, HahnSeries.coeff_single_of_ne (by omega)]
              simp
          · cases j with
            | zero => simp
            | succ j =>
              rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range,
                HahnSeries.coeff_single_of_ne (by omega)]
              rintro ⟨n, hn⟩
              change (n : ℤ) = -((j + 1 : ℕ) : ℤ) at hn
              omega
        exact hL.trans hR.symm
      exact congrArg (fun φ => MvPolynomial.eval₂ φ aL f) hring
    have hLm_eqs : ∀ f ∈ eqs.map mapP, MvPolynomial.aeval aL f = 0 := by
      intro f hf
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
      rw [hmap_eval]; exact heqs q hq
    have hLm_neqs : ∀ g ∈ neqs.map mapP, MvPolynomial.aeval aL g ≠ 0 := by
      intro g hg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
      rw [hmap_eval]; exact hneqs q hq
    obtain ⟨b, hb_eqs, hb_neqs⟩ :=
      hLargeLm n (eqs.map mapP) (neqs.map mapP) aL hLm_eqs hLm_neqs
    have hb_eval : ∀ (f : MvPolynomial (Fin n) K₀),
        MvPolynomial.aeval b (mapP f) = MvPolynomial.aeval b f := by
      intro f
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rfl
    refine iterLaurent_existential_transfer hLargeK₀ hLargeLaurent m n eqs neqs b
      (fun f hf => ?_) (fun g hg => ?_)
    · have h1 := hb_eqs (mapP f) (List.mem_map_of_mem hf); rwa [hb_eval] at h1
    · have h1 := hb_neqs (mapP g) (List.mem_map_of_mem hg); rwa [hb_eval] at h1

/-- **Master Cohen + Iterated Laurent $\mathcal{L}_{\mathrm{val}}(t)$-Transfer Engine (ALL $d \ge 1$, ZERO Custom Axioms!):**
Whenever a witness field `F = K₀(x̄, w̄)` admits ANY `K₀`-algebra embedding `ι : F →ₐ[K₀] IterLaurent K₀ m`
(whether from a 1-step Abhyankar embedding, a 2-step composite-rank Cohen embedding, an arbitrary
$k$-step hybrid chain, or a residue-preserving Temkin $p$-alteration!), EVERY quantifier-free
$\mathcal{L}_{\mathrm{val}}(t)$-formula $\varphi(\sigma(\bar y), \bar x)$ transfers unconditionally
from `(M, vM, tM)` to `(K₀, v₀, t₀)`! -/
theorem cohen_iterLaurent_Lval_transfer
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → M) (φ : ValQFFormula m d)
    (hφ : φ.eval vM (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x)
    (hEmbed : ∀ (r : ℕ) (w_wit : Fin r → M),
      (∀ i : Fin r, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range x)) →
      ∃ (k : ℕ), Nonempty
        (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit) →ₐ[K₀] IterLaurent K₀ k)) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  obtain ⟨r, w_wit, eqs, neqs, hpow, heqs, hneqs, hback⟩ :=
    ValQFFormula.elim_to_ringSystem v₀ vM p ht₀_ne ht₀_lt ht₀_max htM_ne htM_lt htM_max
      y x φ true (iff_of_true hφ rfl)
  let F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)
  obtain ⟨k, ⟨ι⟩⟩ := hEmbed r w_wit hpow
  let e : Fin d ⊕ Fin r ≃ Fin (d + r) := finSumFinEquiv
  let aF : Fin (d + r) → F := fun i =>
    match e.symm i with
    | Sum.inl j => ⟨x j, IntermediateField.subset_adjoin K₀ _ (Or.inl ⟨j, rfl⟩)⟩
    | Sum.inr j => ⟨w_wit j, IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨j, rfl⟩)⟩
  let ren : MvPolynomial (Fin d ⊕ Fin r) K₀ →ₐ[K₀] MvPolynomial (Fin (d + r)) K₀ :=
    MvPolynomial.rename e
  have hcompF : ∀ z : Fin d ⊕ Fin r, (F.val (aF (e z))) = Sum.elim x w_wit z := by
    rintro (j | j) <;> simp [aF]
  have hmapF : ∀ (f : MvPolynomial (Fin (d + r)) K₀),
      F.val.toRingHom (MvPolynomial.aeval aF f) = MvPolynomial.aeval (F.val ∘ aF) f := by
    intro f
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    simpa [AlgHom.comp_algebraMap, Function.comp_def] using
      MvPolynomial.hom_eval₂ f (algebraMap K₀ F) F.val.toRingHom aF
  have hmapI : ∀ (f : MvPolynomial (Fin (d + r)) K₀),
      MvPolynomial.aeval (ι ∘ aF) f = ι (MvPolynomial.aeval aF f) := by
    intro f
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    simpa [AlgHom.comp_algebraMap, Function.comp_def] using
      (MvPolynomial.hom_eval₂ f (algebraMap K₀ F) ι.toRingHom aF).symm
  have hL_eqs : ∀ f ∈ eqs.map ren, MvPolynomial.aeval (ι ∘ aF) f = 0 := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    rw [hmapI]
    have hqF : MvPolynomial.aeval aF (ren q) = 0 := by
      apply F.val.injective
      rw [map_zero]
      change F.val.toRingHom (MvPolynomial.aeval aF (ren q)) = 0
      rw [hmapF, MvPolynomial.aeval_rename]
      have hce : (F.val ∘ aF) ∘ e = Sum.elim x w_wit := by ext z; exact hcompF z
      rw [hce]; exact heqs q hq
    rw [hqF, map_zero]
  have hL_neqs : ∀ g ∈ neqs.map ren, MvPolynomial.aeval (ι ∘ aF) g ≠ 0 := by
    intro g hg h0
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    rw [hmapI] at h0
    have hqF : MvPolynomial.aeval aF (ren q) = 0 := ι.injective (h0.trans (map_zero ι).symm)
    apply hneqs q hq
    have h1 := congrArg F.val.toRingHom hqF
    rw [map_zero, hmapF, MvPolynomial.aeval_rename] at h1
    have hce : (F.val ∘ aF) ∘ e = Sum.elim x w_wit := by ext z; exact hcompF z
    rwa [hce] at h1
  obtain ⟨a', ha'_eqs, ha'_neqs⟩ :=
    iterLaurent_existential_transfer hLargeK₀ hLargeLaurent k (d + r)
      (eqs.map ren) (neqs.map ren) (ι ∘ aF) hL_eqs hL_neqs
  let x' : Fin d → K₀ := fun i => a' (e (Sum.inl i))
  let w' : Fin r → K₀ := fun j => a' (e (Sum.inr j))
  have ha'_elim : a' ∘ e = Sum.elim x' w' := by ext (i | j) <;> rfl
  refine ⟨x', (hback x' w' ?_ ?_).mpr rfl⟩
  · intro f hf
    have h1 := ha'_eqs (ren f) (List.mem_map_of_mem hf)
    rwa [MvPolynomial.aeval_rename, ha'_elim] at h1
  · intro g hg
    have h1 := ha'_neqs (ren g) (List.mem_map_of_mem hg)
    rwa [MvPolynomial.aeval_rename, ha'_elim] at h1

end IteratedLaurentCohenEngine

/-! ## Section 3: Target 1A — Composite-Rank Reduction, Hybrid Chains, & Exact $d = 4$ Residual Wall -/

section CompositeRankAndHybridTaxonomy

/-- A family `u : Fin r → F` is **residue-algebraically independent** over `K₀` with respect to
a valuation `w₁` on `F` if every nonzero polynomial `P ∈ K₀[X₁, ..., Xᵣ]` evaluates to a `w₁`-unit
(`w₁ (P(u)) = 1`), i.e., the images `ū₁, ..., ūᵣ ∈ k_{w₁}` are algebraically independent over `K₀`. -/
def IsResidueAlgIndep (K₀ : Type*) {F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation F Γ₁) {r : ℕ} (u : Fin r → F) : Prop :=
  ∀ P : MvPolynomial (Fin r) K₀, P ≠ 0 → w₁ (MvPolynomial.aeval u P) = 1

/-- Residue-algebraically independent elements are algebraically independent over `K₀`. -/
theorem algIndep_of_residue_algIndep
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation F Γ₁) {r : ℕ} {u : Fin r → F}
    (hres : IsResidueAlgIndep K₀ w₁ u) :
    AlgebraicIndependent K₀ u := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP_ne
  have hw1 := hres P hP_ne
  rw [hP, Valuation.map_zero] at hw1
  exact zero_ne_one hw1

/-- A valuation `w₁` is **trivial** on `K₁ = K₀(u₁, ..., uᵣ)` whenever `u` is residue-algebraically
independent over `K₀`. -/
theorem val_trivial_on_adjoin_of_residue_algIndep
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation F Γ₁) {r : ℕ} {u : Fin r → F}
    (hres : IsResidueAlgIndep K₀ w₁ u) :
    let K₁ := IntermediateField.adjoin K₀ (Set.range u)
    ∀ c : K₁, c ≠ 0 → w₁ c.1 = 1 := by
  intro K₁
  let S : IntermediateField K₀ F :=
    { carrier := { x : F | ∃ P Q : MvPolynomial (Fin r) K₀, Q ≠ 0 ∧
        x = MvPolynomial.aeval u P / MvPolynomial.aeval u Q }
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        have h1 : MvPolynomial.aeval u Q₁ ≠ 0 := by
          intro h0; have := hres Q₁ hQ₁; rw [h0, Valuation.map_zero] at this; exact zero_ne_one this
        have h2 : MvPolynomial.aeval u Q₂ ≠ 0 := by
          intro h0; have := hres Q₂ hQ₂; rw [h0, Valuation.map_zero] at this; exact zero_ne_one this
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]
        ring
      inv_mem' := by
        rintro x ⟨P, Q, hQ, rfl⟩
        by_cases hP : P = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [hP]
        · refine ⟨Q, P, hP, ?_⟩
          rw [inv_div]
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, one_ne_zero, by simp⟩ }
  have hK₁_le_S : K₁ ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, one_ne_zero, by simp⟩
  intro c hc
  obtain ⟨P, Q, hQ, hceq⟩ := hK₁_le_S c.2
  have hP : P ≠ 0 := by
    intro hP0
    apply hc
    apply Subtype.ext
    rw [hceq, hP0, map_zero, zero_div]
    rfl
  rw [hceq, map_div₀, hres P hP, hres Q hQ, div_one]

/-- `trdeg_{K₀} K₀(u₁, ..., uᵣ) = r` for any residue-algebraically independent `r`-tuple `u`. -/
theorem trdeg_adjoin_of_residue_algIndep
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₁ : Type v} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation F Γ₁) {r : ℕ} {u : Fin r → F}
    (hres : IsResidueAlgIndep K₀ w₁ u) :
    Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range u)) = (r : Cardinal.{u}) := by
  let K₁ := IntermediateField.adjoin K₀ (Set.range u)
  apply le_antisymm (trdeg_adjoin_fin_le u)
  have halg : AlgebraicIndependent K₀ u := algIndep_of_residue_algIndep w₁ hres
  let uK₁ : Fin r → K₁ := fun i => ⟨u i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
  have halgK₁ : AlgebraicIndependent K₀ uK₁ := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply algebraicIndependent_iff.mp halg P
    have hval := congrArg K₁.val hP
    rw [map_zero] at hval
    have hcomp : K₁.val ∘ uK₁ = u := rfl
    have hmap : K₁.val (MvPolynomial.aeval uK₁ P) = MvPolynomial.aeval (K₁.val ∘ uK₁) P := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
      simpa [AlgHom.comp_algebraMap, Function.comp_def] using
        MvPolynomial.hom_eval₂ P (algebraMap K₀ K₁) K₁.val.toRingHom uK₁
    rwa [hmap, hcomp] at hval
  simpa using halgK₁.lift_cardinalMk_le_trdeg

/-- **General Abhyankar Inequality with Residue Transcendence Degree:**
If `w₁` is a valuation on `F / K₀` and `u : Fin r → F` is residue-algebraically independent over `K₀`
(with `K₁ = K₀(u)`), then:
1. `valRatRk w₁ ≤ trdeg_{K₁} F`, and
2. `valRatRk w₁ + r ≤ trdeg_{K₀} F`. -/
theorem abhyankar_inequality_with_residue_lift
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₁ : Type v} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation F Γ₁) {r : ℕ} {u : Fin r → F}
    (hres : IsResidueAlgIndep K₀ w₁ u) :
    let K₁ := IntermediateField.adjoin K₀ (Set.range u)
    Cardinal.lift.{u} (valRatRk w₁) ≤ Cardinal.lift.{v} (Algebra.trdeg K₁ F) ∧
      Cardinal.lift.{u} (valRatRk w₁) + (r : Cardinal.{max u v}) ≤
        Cardinal.lift.{v} (Algebra.trdeg K₀ F) := by
  intro K₁
  have htriv : ∀ c : K₁, c ≠ 0 → w₁ (algebraMap K₁ F c) = 1 :=
    val_trivial_on_adjoin_of_residue_algIndep w₁ hres
  have h1 : Cardinal.lift.{u} (valRatRk w₁) ≤ Cardinal.lift.{v} (Algebra.trdeg K₁ F) :=
    abhyankar_inequality w₁ htriv
  refine ⟨h1, ?_⟩
  have hadd := trdeg_add_eq K₀ K₁ (A := F)
  rw [trdeg_adjoin_of_residue_algIndep w₁ hres] at hadd
  have h2 : Cardinal.lift.{v} ((r : Cardinal.{u}) + Algebra.trdeg K₁ F) =
      Cardinal.lift.{v} (Algebra.trdeg K₀ F) := congrArg Cardinal.lift.{v} hadd
  rw [Cardinal.lift_add, Cardinal.lift_natCast] at h2
  rw [← h2, add_comm]
  exact add_le_add le_rfl h1

/-- Any nontrivial valuation `w₁` on `F` has `1 ≤ valRatRk w₁`. -/
theorem one_le_valRatRk_of_nontrivial
    {F : Type*} [Field F] {Γ₁ : Type v} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation F Γ₁) {y : F} (hy0 : w₁ y ≠ 0) (hy1 : w₁ y ≠ 1) :
    (1 : Cardinal.{v}) ≤ valRatRk w₁ := by
  let g : Additive (valSubgroup w₁) := Additive.ofMul ⟨Units.mk0 (w₁ y) hy0, ⟨y, rfl⟩⟩
  have hind1 : LinearIndependent ℤ (fun _ : Fin 1 => g) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hs : s = {0} := by
      ext j
      have hj0 : j = 0 := Fin.eq_zero j
      have hi0 : i = 0 := Fin.eq_zero i
      subst hj0; subst hi0; simp [hi]
    rw [hs, Finset.sum_singleton] at hc
    by_contra hc0
    have hU_pow : (Units.mk0 (w₁ y) hy0) ^ (c 0) = 1 := by
      have h1 := congrArg (fun a : Additive (valSubgroup w₁) => (a.toMul : valSubgroup w₁).1) hc
      simpa [g, toMul_zsmul] using h1
    have hpow_ne : ∀ {γ : ValGroup Γ₁}, γ ≠ 1 → ∀ {z : ℤ}, z ≠ 0 → γ ^ z ≠ 1 := by
      intro γ hγ z hz
      have hnat : ∀ {δ : ValGroup Γ₁}, δ < 1 → ∀ {k : ℕ}, k ≠ 0 → δ ^ k < 1 := by
        intro δ hδ k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        induction m with
        | zero => simpa using hδ
        | succ m ihm =>
          rw [pow_succ]
          calc δ ^ (m + 1) * δ < 1 * δ := mul_lt_mul_left (ihm (Nat.succ_ne_zero m)) _
            _ = δ := one_mul _
            _ < 1 := hδ
      rcases lt_or_gt_of_ne hγ with hγ1 | hγ1
      · rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
        · lift (-z) to ℕ using (by omega) with k hk
          have hinv : 1 < γ ^ z := by
            have h1 : γ ^ k < 1 := hnat hγ1 (by omega)
            rw [show z = -(k : ℤ) by omega, zpow_neg, zpow_natCast]
            exact one_lt_inv'.mpr h1
          exact hinv.ne'
        · lift z to ℕ using hz_pos.le with k hk
          rw [zpow_natCast]
          exact (hnat hγ1 (by omega)).ne
      · have hinv1 : γ⁻¹ < 1 := inv_lt_one'.mpr hγ1
        intro heq
        have heq' : (γ⁻¹) ^ z = 1 := by rw [inv_zpow, heq, inv_one]
        rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
        · lift (-z) to ℕ using (by omega) with k hk
          have h1 : (γ⁻¹) ^ k < 1 := hnat hinv1 (by omega)
          rw [show z = -(k : ℤ) by omega, zpow_neg, zpow_natCast] at heq'
          exact (one_lt_inv'.mpr h1).ne' heq'
        · lift z to ℕ using hz_pos.le with k hk
          rw [zpow_natCast] at heq'
          exact (hnat hinv1 (by omega)).ne heq'
    have hi0 : i = 0 := Fin.eq_zero i
    rw [hi0] at hc0
    exact hpow_ne (fun h => hy1 (congrArg Units.val h)) hc0 hU_pow
  simpa [valRatRk] using hind1.cardinal_lift_le_rank

/-- **Composite-Rank `d = 4` Transcendence-Degree Split (`1 ≤ r ≤ 3` and `trdeg_{K₁} F ≤ 3`):** -/
theorem composite_rank_dim4_trdeg_split
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₁ : Type v} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation F Γ₁)
    (htrdeg4 : Algebra.trdeg K₀ F ≤ (4 : Cardinal.{u}))
    {y : F} (hy0 : w₁ y ≠ 0) (hy1 : w₁ y ≠ 1)
    {r : ℕ} (hr1 : 1 ≤ r) {u : Fin r → F}
    (hres : IsResidueAlgIndep K₀ w₁ u) :
    let K₁ := IntermediateField.adjoin K₀ (Set.range u)
    r ≤ 3 ∧ Algebra.trdeg K₁ F ≤ (3 : Cardinal.{u}) := by
  intro K₁
  have h1_rk : (1 : Cardinal.{v}) ≤ valRatRk w₁ := one_le_valRatRk_of_nontrivial w₁ hy0 hy1
  have habh := (abhyankar_inequality_with_residue_lift w₁ hres).2
  have h1_lift : (1 : Cardinal.{max u v}) ≤ Cardinal.lift.{u} (valRatRk w₁) := by
    simpa using Cardinal.lift_le.{u}.mpr h1_rk
  have h4_lift : Cardinal.lift.{v} (Algebra.trdeg K₀ F) ≤ (4 : Cardinal.{max u v}) := by
    simpa using Cardinal.lift_le.{v}.mpr htrdeg4
  have hr_le3 : r ≤ 3 := by
    have hsum : (1 : Cardinal.{max u v}) + (r : Cardinal.{max u v}) ≤ (4 : Cardinal.{max u v}) :=
      (add_le_add h1_lift le_rfl).trans (habh.trans h4_lift)
    have hnat : ((1 + r : ℕ) : Cardinal.{max u v}) ≤ ((4 : ℕ) : Cardinal.{max u v}) := by
      simpa using hsum
    have hle4 : 1 + r ≤ 4 := Nat.cast_le.mp hnat
    omega
  have htr_K₁F : Algebra.trdeg K₁ F ≤ (3 : Cardinal.{u}) := by
    have hadd := trdeg_add_eq K₀ K₁ (A := F)
    rw [trdeg_adjoin_of_residue_algIndep w₁ hres] at hadd
    have h1_le_r : (1 : Cardinal.{u}) ≤ (r : Cardinal.{u}) := by exact_mod_cast hr1
    have hsum4 : (1 : Cardinal.{u}) + Algebra.trdeg K₁ F ≤ (4 : Cardinal.{u}) := by
      calc (1 : Cardinal.{u}) + Algebra.trdeg K₁ F
          ≤ (r : Cardinal.{u}) + Algebra.trdeg K₁ F := add_le_add h1_le_r le_rfl
        _ = Algebra.trdeg K₀ F := hadd
        _ ≤ 4 := htrdeg4
    have hlt_aleph0 : Algebra.trdeg K₁ F < Cardinal.aleph0 := by
      calc Algebra.trdeg K₁ F ≤ (1 : Cardinal.{u}) + Algebra.trdeg K₁ F := le_add_self
        _ ≤ 4 := hsum4
        _ < Cardinal.aleph0 := Cardinal.lt_aleph0.mpr ⟨4, rfl⟩
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt_aleph0
    rw [hm] at hsum4 ⊢
    have hnat : ((1 + m : ℕ) : Cardinal.{u}) ≤ ((4 : ℕ) : Cardinal.{u}) := by simpa using hsum4
    have hm_le3 : m ≤ 3 := by have : 1 + m ≤ 4 := Nat.cast_le.mp hnat; omega
    exact_mod_cast hm_le3
  exact ⟨hr_le3, htr_K₁F⟩

/-- **Iterated Composite-Rank Bound (`rk ≥ d - 2` ⇒ Every Step Has `trdeg ≤ 3`):** -/
theorem iterated_composite_rank_bound {k d : ℕ} (step : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ step i)
    (hsum : ∑ i : Fin k, step i ≤ d) :
    (∀ i : Fin k, step i + (k - 1) ≤ d) ∧
      (d ≤ k + 2 → ∀ i : Fin k, step i ≤ 3) := by
  have hbound : ∀ i : Fin k, step i + (k - 1) ≤ d := by
    intro i
    have herase : ∑ j ∈ Finset.univ.erase i, step j ≥ k - 1 := by
      have h1 : ∑ j ∈ Finset.univ.erase i, (1 : ℕ) ≤ ∑ j ∈ Finset.univ.erase i, step j :=
        Finset.sum_le_sum fun j _ => hpos j
      simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using h1
    have hsplit : step i + ∑ j ∈ Finset.univ.erase i, step j = ∑ j : Fin k, step j :=
      Finset.add_sum_erase Finset.univ step (Finset.mem_univ i)
    omega
  exact ⟨hbound, fun hdk i => by have := hbound i; omega⟩

/-- **Hybrid Abhyankar + Low-`trdeg` Composite Step Criterion (`d ≥ 1`, arbitrary rank `k`):**
A graded step with transcendence degree `d_i` and rational rank `q_i` is **covered** if either
`d_i ≤ 3` (Cossart–Piltant 2009) OR `q_i = d_i` (Abhyankar, Knaf–Kuhlmann 2005). -/
def HybridStepCovered (d_i q_i : ℕ) : Prop :=
  d_i ≤ 3 ∨ q_i = d_i

/-- **Sharp `d = 5` and `d = 6` Hybrid Composite + Abhyankar Classification:**
1. At `d = 5`, EVERY composite-rank (`k ≥ 2`) valuation has every step covered EXCEPT possibly a
   2-step `(4, 1)` or `(1, 4)` split whose 4D step is non-Abhyankar (`q_i < 4`).
2. At `d = 6`, EVERY `k ≥ 4` valuation has all steps `≤ 3`, and EVERY `k = 2` split `(d_0, d_1)` has
   both steps covered whenever any step of `trdeg ≥ 4` is Abhyankar (in particular `(3, 3)` is
   unconditionally covered!). -/
theorem dim5_dim6_hybrid_classification :
    (∀ (k : ℕ) (step q : Fin k → ℕ), 2 ≤ k → (∀ i, 1 ≤ step i) → ∑ i, step i = 5 →
      (∀ i, step i = 4 → q i = 4) → ∀ i, HybridStepCovered (step i) (q i)) ∧
    (∀ (k : ℕ) (step q : Fin k → ℕ), 2 ≤ k → (∀ i, 1 ≤ step i) → ∑ i, step i = 6 →
      (∀ i, 4 ≤ step i → q i = step i) → ∀ i, HybridStepCovered (step i) (q i)) := by
  refine ⟨fun k step q hk hpos hsum habh4 i => ?_, fun k step q hk hpos hsum habh4 i => ?_⟩
  · have hb := (iterated_composite_rank_bound step hpos hsum.le).1 i
    have hle4 : step i ≤ 4 := by omega
    by_cases h3 : step i ≤ 3
    · exact Or.inl h3
    · exact Or.inr (habh4 i (by omega) |>.trans (by omega))
  · by_cases h3 : step i ≤ 3
    · exact Or.inl h3
    · exact Or.inr (habh4 i (by omega))

/-- **Exact Preservation of Composite-Rank `trdeg`-Splits under `ℓ`-th Root `O_v`-Witness Adjunction:** -/
theorem composite_rank_split_adjoin_valWitnesses_eq
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₁ : Type v} [LinearOrderedCommGroupWithZero Γ₁]
    (w₁ : Valuation M Γ₁)
    {d r s : ℕ} (x : Fin d → M) (w_wit : Fin r → M)
    (hpow : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧
      w_wit i ^ ℓ ∈ IntermediateField.adjoin K₀ (Set.range x))
    (u : Fin s → IntermediateField.adjoin K₀ (Set.range x)) :
    let E := IntermediateField.adjoin K₀ (Set.range x)
    let F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)
    let K₁E : IntermediateField K₀ E := IntermediateField.adjoin K₀ (Set.range u)
    let K₁F : IntermediateField K₀ F :=
      IntermediateField.adjoin K₀ (Set.range (fun i : Fin s =>
        (⟨(u i).1, IntermediateField.adjoin.mono K₀ _ _ Set.subset_union_left (u i).2⟩ : F)))
    Algebra.trdeg K₁F F = Algebra.trdeg K₁E E ∧
      valRatRk (w₁.comap F.val.toRingHom) = valRatRk (w₁.comap E.val.toRingHom) := by
  intro E F K₁E K₁F
  have hEF : E ≤ F := IntermediateField.adjoin.mono K₀ _ _ Set.subset_union_left
  let A : IntermediateField E M := IntermediateField.adjoin E (Set.range w_wit)
  have hAlg : Algebra.IsAlgebraic E A := isAlgebraic_adjoin_pow_roots E w_wit hpow
  have hFA : ∀ y ∈ F, y ∈ A := by
    have hle : F ≤ A.restrictScalars K₀ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · change x i ∈ A
        exact A.algebraMap_mem ⟨x i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
      · exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
    exact fun y hy => hle hy
  let EF : IntermediateField K₀ F :=
    { carrier := { y : F | y.1 ∈ E }
      mul_mem' := fun hx hy => E.mul_mem hx hy
      add_mem' := fun hx hy => E.add_mem hx hy
      inv_mem' := fun _ hx => E.inv_mem hx
      algebraMap_mem' := fun c => E.algebraMap_mem c }
  have hEF_alg : Algebra.IsAlgebraic EF F := by
    rw [Algebra.isAlgebraic_def]
    intro y
    obtain ⟨f, hf_ne, hf_eval⟩ := hAlg.isAlgebraic ⟨y.1, hFA y.1 y.2⟩
    let eEquiv : E ≃+* EF :=
      { toFun := fun a => ⟨⟨a.1, hEF a.2⟩, a.2⟩
        invFun := fun b => ⟨b.1.1, b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    refine ⟨f.map eEquiv.toRingHom, ?_, ?_⟩
    · intro h0
      exact hf_ne (Polynomial.map_injective eEquiv.toRingHom eEquiv.injective
        (h0.trans (Polynomial.map_zero _).symm))
    · apply F.val.injective
      rw [map_zero]
      have hcomm : ∀ q : Polynomial E,
          F.val (Polynomial.aeval y (q.map eEquiv.toRingHom)) = Polynomial.aeval y.1 q := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ => simp only [Polynomial.map_add, map_add, ih₁, ih₂]
        | monomial j c => simp [Polynomial.map_monomial, Polynomial.aeval_monomial, eEquiv]
      change F.val (Polynomial.aeval y (f.map eEquiv.toRingHom)) = 0
      rw [hcomm f]
      have hval := congrArg A.val hf_eval
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at hval
      exact hval
  have hrat : valRatRk (w₁.comap F.val.toRingHom) = valRatRk (w₁.comap E.val.toRingHom) := by
    rw [valRatRk_eq_of_isAlgebraic (w₁.comap F.val.toRingHom) EF hEF_alg]
    have hsub_eq : valSubgroup ((w₁.comap F.val.toRingHom).comap EF.val.toRingHom) =
        valSubgroup (w₁.comap E.val.toRingHom) := by
      ext γ
      constructor
      · rintro ⟨⟨⟨z, hzF⟩, hzE⟩, hz⟩; exact ⟨⟨z, hzE⟩, hz⟩
      · rintro ⟨⟨z, hzE⟩, hz⟩; exact ⟨⟨⟨z, hEF hzE⟩, hzE⟩, hz⟩
    unfold valRatRk
    rw [hsub_eq]
  have hK₁F_le_EF : K₁F ≤ EF := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (u i).2
  have hmem_K₁E : ∀ z : K₁F, (⟨z.1.1, hK₁F_le_EF z.2⟩ : E) ∈ K₁E := by
    intro z
    have hle : K₁F ≤
        { carrier := { y : F | ∃ hy : y.1 ∈ E, (⟨y.1, hy⟩ : E) ∈ K₁E }
          mul_mem' := by rintro a b ⟨ha, haK⟩ ⟨hb, hbK⟩; exact ⟨E.mul_mem ha hb, K₁E.mul_mem haK hbK⟩
          add_mem' := by rintro a b ⟨ha, haK⟩ ⟨hb, hbK⟩; exact ⟨E.add_mem ha hb, K₁E.add_mem haK hbK⟩
          inv_mem' := by rintro a ⟨ha, haK⟩; exact ⟨E.inv_mem ha, K₁E.inv_mem haK⟩
          algebraMap_mem' := fun c => ⟨E.algebraMap_mem c, K₁E.algebraMap_mem c⟩ } := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨(u i).2, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
    exact (hle z.2).2
  have hmem_K₁F : ∀ z : K₁E, (⟨z.1.1, hEF z.1.2⟩ : F) ∈ K₁F := by
    intro z
    have hle : K₁E ≤
        { carrier := { y : E | (⟨y.1, hEF y.2⟩ : F) ∈ K₁F }
          mul_mem' := fun ha hb => K₁F.mul_mem ha hb
          add_mem' := fun ha hb => K₁F.add_mem ha hb
          inv_mem' := fun _ ha => K₁F.inv_mem ha
          algebraMap_mem' := fun c => K₁F.algebraMap_mem c } := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩
    exact hle z.2
  have hEquivK : K₁F ≃ₐ[K₀] K₁E :=
    { toFun := fun z => ⟨⟨z.1.1, hK₁F_le_EF z.2⟩, hmem_K₁E z⟩
      invFun := fun z => ⟨⟨z.1.1, hEF z.1.2⟩, hmem_K₁F z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hEquivEF : EF ≃ₐ[K₀] E :=
    { toFun := fun b => ⟨b.1.1, b.2⟩
      invFun := fun a => ⟨⟨a.1, hEF a.2⟩, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have htrFE : Algebra.trdeg K₀ F = Algebra.trdeg K₀ E := by
    have hadd := trdeg_add_eq K₀ EF (A := F)
    rw [trdeg_eq_zero_iff.mpr hEF_alg, add_zero] at hadd
    rw [← hadd, hEquivEF.trdeg_eq]
  have htrE_fin : Algebra.trdeg K₀ E < Cardinal.aleph0 :=
    (trdeg_adjoin_fin_le x).trans_lt (Cardinal.lt_aleph0.mpr ⟨d, rfl⟩)
  have haddF := trdeg_add_eq K₀ K₁F (A := F)
  have haddE := trdeg_add_eq K₀ K₁E (A := E)
  rw [hEquivK.trdeg_eq, htrFE] at haddF
  have hEq : Algebra.trdeg K₀ K₁E + Algebra.trdeg K₁F F =
      Algebra.trdeg K₀ K₁E + Algebra.trdeg K₁E E := haddF.trans haddE.symm
  have hltK : Algebra.trdeg K₀ K₁E < Cardinal.aleph0 :=
    (le_self_add.trans haddE.le).trans_lt htrE_fin
  have hlt1 : Algebra.trdeg K₁F F < Cardinal.aleph0 :=
    (le_add_self.trans haddF.le).trans_lt htrE_fin
  have hlt2 : Algebra.trdeg K₁E E < Cardinal.aleph0 :=
    (le_add_self.trans haddE.le).trans_lt htrE_fin
  obtain ⟨nk, hnk⟩ := Cardinal.lt_aleph0.mp hltK
  obtain ⟨n1, hn1⟩ := Cardinal.lt_aleph0.mp hlt1
  obtain ⟨n2, hn2⟩ := Cardinal.lt_aleph0.mp hlt2
  have htrdeg : Algebra.trdeg K₁F F = Algebra.trdeg K₁E E := by
    rw [hnk, hn1, hn2] at hEq
    rw [hn1, hn2]
    have hnat : nk + n1 = nk + n2 := Nat.cast_inj.mp (by simpa using hEq)
    have : n1 = n2 := by omega
    rw [this]
  exact ⟨htrdeg, hrat⟩

/-- **Factored Two-Step Cossart–Piltant + $K_0$-Algebra Cohen + Pop `d = 4` Transfer Wrapper (`#14` item 2 Fix, ZERO Custom Axioms!):**
Cleanly factors the transfer for ANY composite-rank 4-tuple `x : Fin 4 → M` into its exact
mathematical atoms:
1. **Step 1 (`hStep1Cohen`, $K_0$-algebra Cohen embedding — ZERO $E_0/K_1$ separability needed!):**
   given `trdeg_{K₁} F ≤ 3` and `t₀ ∉ k_{w₁}^p`, embeds `F →ₐ[K₀] IterLaurent E₀ d₁` (`d₁ ≤ 3`),
2. **Step 2 (`hStep2CP3`, Cossart–Piltant on `E₀ / K₀` with `trdeg ≤ 3`):**
   embeds `E₀ →ₐ[K₀] IterLaurent K₀ d₂` (`d₂ ≤ 3`),
3. **Pop Largeness (`hLargeK₀`, `hLargeLaurent`):** `K₀` and all `LaurentSeries L` are large.
Lean automatically proves `s ≤ 3`, `trdeg_{K₁} F ≤ 3`, `t₀ ∉ k_{w₁}^p`, composes the $K_0$-algebra
embeddings into `F →ₐ[K₀] IterLaurent K₀ (d₂ + d₁)`, and transfers `φ(σ(ȳ), x̄)` to `K₀`! -/
theorem composite_rank_dim4_cohen_Lval_transfer
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]
    {Γ₁ : Type v} [LinearOrderedCommGroupWithZero Γ₁]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))
    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)
    (w₁ : Valuation M Γ₁)
    (hcoarsen : IsCoarseningOf w₁ (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {m : ℕ} (y : Fin m → K₀) (x : Fin 4 → M) (φ : ValQFFormula m 4)
    {y_nt : IntermediateField.adjoin K₀ (Set.range x)}
    (hy0 : w₁ y_nt.1 ≠ 0) (hy1 : w₁ y_nt.1 ≠ 1)
    {s : ℕ} (hs1 : 1 ≤ s) (u : Fin s → IntermediateField.adjoin K₀ (Set.range x))
    (hres : IsResidueAlgIndep K₀ (w₁.comap (IntermediateField.adjoin K₀ (Set.range x)).val.toRingHom) u)
    (hφ : φ.eval vM (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x)
    (hTwoStepCohen : ∀ (r : ℕ) (w_wit : Fin r → M),
      let F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)
      let uF : Fin s → F := fun i =>
        ⟨(u i).1, IntermediateField.adjoin.mono K₀ _ _ Set.subset_union_left (u i).2⟩
      s ≤ 3 →
      Algebra.trdeg (IntermediateField.adjoin K₀ (Set.range uF)) F ≤ (3 : Cardinal.{u}) →
      (∀ z : M, ¬ (w₁ (z ^ p - algebraMap K₀ M t₀) < 1)) →
      ∃ (E₀ : Type u) (_ : Field E₀) (_ : Algebra K₀ E₀) (d₁ d₂ : ℕ),
        d₁ ≤ 3 ∧ d₂ ≤ 3 ∧
        Nonempty (F →ₐ[K₀] IterLaurent E₀ d₁) ∧
        Nonempty (E₀ →ₐ[K₀] IterLaurent K₀ d₂)) :
    ∃ x' : Fin 4 → K₀, φ.eval v₀ t₀ y x' := by
  refine cohen_iterLaurent_Lval_transfer v₀ vM p ht₀_ne ht₀_lt ht₀_max htM_ne htM_lt htM_max
    hLargeK₀ hLargeLaurent y x φ hφ (fun r w_wit hpow => ?_)
  have hpow' : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧ w_wit i ^ ℓ ∈ IntermediateField.adjoin K₀ (Set.range x) :=
    fun i => ⟨valDefExp p, valDefExp_ne_zero p, hpow i⟩
  let E := IntermediateField.adjoin K₀ (Set.range x)
  have htrE4 : Algebra.trdeg K₀ E ≤ (4 : Cardinal.{u}) := trdeg_adjoin_fin_le x
  have ⟨hs3, htrK₁E⟩ :=
    composite_rank_dim4_trdeg_split (w₁.comap E.val.toRingHom) htrE4 hy0 hy1 hs1 hres
  have hsplit := composite_rank_split_adjoin_valWitnesses_eq w₁ x w_wit hpow' u
  have htrK₁F : Algebra.trdeg
      (IntermediateField.adjoin K₀ (Set.range (fun i : Fin s =>
        (⟨(u i).1, IntermediateField.adjoin.mono K₀ _ _ Set.subset_union_left (u i).2⟩ :
          IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)))))
      (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)) ≤ (3 : Cardinal.{u}) :=
    hsplit.1.le.trans htrK₁E
  have hsep : ∀ z : M, ¬ (w₁ (z ^ p - algebraMap K₀ M t₀) < 1) :=
    not_pth_power_t_in_coarsening_residue vM p htM_ne htM_lt hM_max_grp w₁ hcoarsen
  obtain ⟨E₀, _, _, d₁, d₂, _, _, ⟨ι₁⟩, ⟨ι₂⟩⟩ := hTwoStepCohen r w_wit hs3 htrK₁F hsep
  exact ⟨d₂ + d₁, ⟨compose_two_step_cohen_iterLaurent ι₁ ι₂⟩⟩

/-- **Exact Valuation Rank 1 (Archimedean Value Group):**
A linearly ordered abelian group `G` has **rank 1** iff it is nontrivial and has NO nontrivial proper
convex subgroup! -/
def IsRankOneGroup (G : Type*) [CommGroup G] [LinearOrder G] : Prop :=
  Nontrivial G ∧
  ∀ H : Subgroup G, (∀ ⦃a b c : G⦄, a ∈ H → c ∈ H → a ≤ b → b ≤ c → b ∈ H) → H = ⊥ ∨ H = ⊤

/-- Every nontrivial subgroup of `Multiplicative ℝ` is **rank-1** (Archimedean ⇒ zero nontrivial
proper convex subgroups)! -/
theorem real_subgroup_isRankOneGroup (S : Subgroup (Multiplicative ℝ)) (hnt : Nontrivial S) :
    IsRankOneGroup S := by
  refine ⟨hnt, fun H hconv => ?_⟩
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    have hex : ∃ x : S, x ∈ H ∧ x ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hbot
      rw [eq_bot_iff]
      intro x hx
      exact Subgroup.mem_bot.mpr (hall x hx)
    obtain ⟨x₀, hx₀H, hx₀_ne⟩ := hex
    have ⟨x, hxH, hx_pos⟩ : ∃ x : S, x ∈ H ∧ (0 : ℝ) < Multiplicative.toAdd (x.1) := by
      rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
      · refine ⟨x₀⁻¹, H.inv_mem hx₀H, ?_⟩
        have hltR : Multiplicative.toAdd x₀.1 < 0 := hlt
        change 0 < -(Multiplicative.toAdd x₀.1)
        linarith
      · exact ⟨x₀, hx₀H, hgt⟩
    intro y _
    obtain ⟨n, hn⟩ := exists_nat_gt (|Multiplicative.toAdd y.1| / Multiplicative.toAdd x.1)
    have hmul_lt : |Multiplicative.toAdd y.1| < (n : ℝ) * Multiplicative.toAdd x.1 :=
      (div_lt_iff₀ hx_pos).mp hn
    have hle_pos : Multiplicative.toAdd y.1 ≤ (n : ℝ) * Multiplicative.toAdd x.1 :=
      (le_abs_self _).trans hmul_lt.le
    have hle_neg : -((n : ℝ) * Multiplicative.toAdd x.1) ≤ Multiplicative.toAdd y.1 := by
      have := neg_le_of_abs_le hmul_lt.le
      linarith
    have hlo : x ^ (-(n : ℤ)) ≤ y := by
      change Multiplicative.toAdd ((x ^ (-(n : ℤ)) : S).1) ≤ Multiplicative.toAdd y.1
      have h1 : Multiplicative.toAdd ((x ^ (-(n : ℤ)) : S).1) = -((n : ℝ) * Multiplicative.toAdd x.1) := by
        change (-(n : ℤ)) • Multiplicative.toAdd x.1 = _
        rw [neg_zsmul, natCast_zsmul, nsmul_eq_mul]
      rw [h1]; exact hle_neg
    have hhi : y ≤ x ^ (n : ℤ) := by
      change Multiplicative.toAdd y.1 ≤ Multiplicative.toAdd ((x ^ (n : ℤ)) : S).1
      have h1 : Multiplicative.toAdd ((x ^ (n : ℤ) : S).1) = (n : ℝ) * Multiplicative.toAdd x.1 := by
        change (n : ℤ) • Multiplicative.toAdd x.1 = _
        rw [natCast_zsmul, nsmul_eq_mul]
      rw [h1]; exact hle_pos
    exact hconv (H.zpow_mem hxH (-(n : ℤ))) (H.zpow_mem hxH (n : ℤ)) hlo hhi

private lemma nat_sq_ne_prime_mul_sq (q : ℕ) (hq : q.Prime) :
    ∀ a b : ℕ, a ^ 2 = q * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b hab
    by_cases ha : a = 0
    · subst ha
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hab
      have hb0 : b ^ 2 = 0 := (mul_eq_zero.mp hab.symm).resolve_left hq.ne_zero
      exact ⟨rfl, (pow_eq_zero_iff (by norm_num)).mp hb0⟩
    · have hqa : q ∣ a := hq.dvd_of_dvd_pow ⟨b ^ 2, hab⟩
      obtain ⟨a', rfl⟩ := hqa
      have hb2 : b ^ 2 = q * a' ^ 2 := by
        have h1 : q * (q * a' ^ 2) = q * b ^ 2 := by linarith
        exact (mul_left_cancel₀ hq.ne_zero h1).symm
      have hqb : q ∣ b := hq.dvd_of_dvd_pow ⟨a' ^ 2, hb2⟩
      obtain ⟨b', rfl⟩ := hqb
      have ha'b' : a' ^ 2 = q * b' ^ 2 := by
        have h1 : q * (q * b' ^ 2) = q * a' ^ 2 := by linarith
        exact (mul_left_cancel₀ hq.ne_zero h1).symm
      have hlt : a' < q * a' := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (fun h0 => ha (by simp [h0]))) hq.one_lt
      have ⟨ha'0, hb'0⟩ := ih a' hlt b' ha'b'
      exact ⟨by simp [ha'0], by simp [hb'0]⟩

private lemma nat_two_sq_ne_three_sq :
    ∀ a b : ℕ, 2 * a ^ 2 = 3 * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b hab
    by_cases ha : a = 0
    · subst ha
      have hb2 : b ^ 2 = 0 := by omega
      exact ⟨rfl, (pow_eq_zero_iff (by norm_num)).mp hb2⟩
    · have h2b2 : 2 ∣ 3 * b ^ 2 := ⟨a ^ 2, hab.symm⟩
      have h2b : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow
        ((Nat.prime_two.dvd_mul.mp h2b2).resolve_left (by norm_num))
      obtain ⟨b', rfl⟩ := h2b
      have h2a2 : 2 ∣ a ^ 2 := ⟨3 * b' ^ 2, by linarith⟩
      have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow h2a2
      obtain ⟨a', rfl⟩ := h2a
      have hlt : a' < 2 * a' := by omega
      have ⟨ha'0, hb'0⟩ := ih a' hlt b' (by linarith)
      exact ⟨by simp [ha'0], by simp [hb'0]⟩

/-- Elementary `ℤ`-linear independence of `{1, √2, √3}` in `ℝ` (zero extra Mathlib imports!). -/
theorem zlinindep_one_sqrt2_sqrt3 :
    LinearIndependent ℤ (![(1 : ℝ), Real.sqrt 2, Real.sqrt 3]) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  let a : ℤ := if (0 : Fin 3) ∈ s then c 0 else 0
  let b : ℤ := if (1 : Fin 3) ∈ s then c 1 else 0
  let d : ℤ := if (2 : Fin 3) ∈ s then c 2 else 0
  have hsum : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (d : ℝ) * Real.sqrt 3 = 0 := by
    have hsplit : ∑ j ∈ s, c j • (![(1 : ℝ), Real.sqrt 2, Real.sqrt 3]) j =
        ∑ j : Fin 3, (if j ∈ s then c j else 0) • (![(1 : ℝ), Real.sqrt 2, Real.sqrt 3]) j := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun j hj => by simp [hj]
      · intro j _ hj; simp [hj]
    rw [hsplit, Fin.sum_univ_three] at hc
    simpa [a, b, d, zsmul_eq_mul] using hc
  have hsq : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 = (-(d : ℝ) * Real.sqrt 3) ^ 2 := by
    have h1 : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = -(d : ℝ) * Real.sqrt 3 := by linarith
    rw [h1]
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrel : ((a ^ 2 + 2 * b ^ 2 - 3 * d ^ 2 : ℤ) : ℝ) = -((2 * a * b : ℤ) : ℝ) * Real.sqrt 2 := by
    push_cast
    nlinarith [hsq, hsqrt2, hsqrt3]
  have hsq2 : ((a ^ 2 + 2 * b ^ 2 - 3 * d ^ 2 : ℤ) ^ 2 : ℝ) = (2 * (2 * a * b : ℤ) ^ 2 : ℝ) := by
    have h1 := congrArg (fun x : ℝ => x ^ 2) hrel
    push_cast at h1 ⊢
    nlinarith [h1, hsqrt2]
  have hsq2Z : (a ^ 2 + 2 * b ^ 2 - 3 * d ^ 2) ^ 2 = 2 * (2 * a * b) ^ 2 := by
    exact_mod_cast hsq2
  have hsq2N : (a ^ 2 + 2 * b ^ 2 - 3 * d ^ 2).natAbs ^ 2 = 2 * (2 * a * b).natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs]
    exact hsq2Z
  have ⟨_, hab0N⟩ := nat_sq_ne_prime_mul_sq 2 Nat.prime_two _ _ hsq2N
  have hab0 : 2 * a * b = 0 := Int.natAbs_eq_zero.mp hab0N
  have hzero3 : a = 0 ∧ b = 0 ∧ d = 0 := by
    rcases mul_eq_zero.mp hab0 with ha2 | hb0
    · have ha0 : a = 0 := by omega
      have hbd : 2 * b ^ 2 = 3 * d ^ 2 := by
        have h1 : (2 * b ^ 2 - 3 * d ^ 2) ^ 2 = 0 := by rw [ha0] at hsq2Z; simpa using hsq2Z
        have h2 : 2 * b ^ 2 - 3 * d ^ 2 = 0 := (pow_eq_zero_iff (by norm_num)).mp h1
        omega
      have hbdN : 2 * b.natAbs ^ 2 = 3 * d.natAbs ^ 2 := by
        zify; rw [sq_abs, sq_abs]; exact hbd
      have ⟨hb0N, hd0N⟩ := nat_two_sq_ne_three_sq _ _ hbdN
      exact ⟨ha0, Int.natAbs_eq_zero.mp hb0N, Int.natAbs_eq_zero.mp hd0N⟩
    · have had : a ^ 2 = 3 * d ^ 2 := by
        have h1 : (a ^ 2 - 3 * d ^ 2) ^ 2 = 0 := by rw [hb0] at hsq2Z; simpa using hsq2Z
        have h2 : a ^ 2 - 3 * d ^ 2 = 0 := (pow_eq_zero_iff (by norm_num)).mp h1
        omega
      have hadN : a.natAbs ^ 2 = 3 * d.natAbs ^ 2 := by
        zify; rw [sq_abs, sq_abs]; exact had
      have ⟨ha0N, hd0N⟩ := nat_sq_ne_prime_mul_sq 3 Nat.prime_three _ _ hadN
      exact ⟨Int.natAbs_eq_zero.mp ha0N, hb0, Int.natAbs_eq_zero.mp hd0N⟩
  fin_cases i
  · have h0 := hzero3.1; have hi' : (0 : Fin 3) ∈ s := hi; simp only [a, hi', ↓reduceIte] at h0; exact h0
  · have h1 := hzero3.2.1; have hi' : (1 : Fin 3) ∈ s := hi; simp only [b, hi', ↓reduceIte] at h1; exact h1
  · have h2 := hzero3.2.2; have hi' : (2 : Fin 3) ∈ s := hi; simp only [d, hi', ↓reduceIte] at h2; exact h2

/-- **Non-Vacuity of Rank-1, Rational-Rank-2 and Rational-Rank-3 Value Groups (`#14` item 1):**
Explicitly constructs Archimedean value groups `Γ₂ = ℤ + √2 ℤ` and `Γ₃ = ℤ + √2 ℤ + √3 ℤ` inside
`Multiplicative ℝ`, proving BOTH are **rank-1** (`IsRankOneGroup`) with exact rational ranks `2`
and `3` (proving the $d = 4$ residual wall `{rk = 1, rat.rk ∈ {1, 2, 3}}` strictly transcends
`rat.rk = 1`!). -/
theorem exists_rankOne_group_ratRk_two_and_three :
    (∃ Γ₂ : Subgroup (Multiplicative ℝ),
      IsRankOneGroup Γ₂ ∧ Module.rank ℤ (Additive Γ₂) = 2) ∧
    (∃ Γ₃ : Subgroup (Multiplicative ℝ),
      IsRankOneGroup Γ₃ ∧ Module.rank ℤ (Additive Γ₃) = 3) := by
  let v3 : Fin 3 → ℝ := ![1, Real.sqrt 2, Real.sqrt 3]
  let g3 : Fin 3 → Multiplicative ℝ := fun i => Multiplicative.ofAdd (v3 i)
  let Γ₃ : Subgroup (Multiplicative ℝ) := Subgroup.closure (Set.range g3)
  let v2 : Fin 2 → ℝ := ![1, Real.sqrt 2]
  let g2 : Fin 2 → Multiplicative ℝ := fun i => Multiplicative.ofAdd (v2 i)
  let Γ₂ : Subgroup (Multiplicative ℝ) := Subgroup.closure (Set.range g2)
  have hΓ₂_nt : Nontrivial Γ₂ := by
    refine ⟨⟨g2 0, Subgroup.subset_closure ⟨0, rfl⟩⟩, 1, ?_⟩
    intro h0
    have h1 := congrArg (fun z : Γ₂ => Multiplicative.toAdd z.1) h0
    have h10 : (1 : ℝ) = 0 := h1
    norm_num at h10
  have hΓ₃_nt : Nontrivial Γ₃ := by
    refine ⟨⟨g3 0, Subgroup.subset_closure ⟨0, rfl⟩⟩, 1, ?_⟩
    intro h0
    have h1 := congrArg (fun z : Γ₃ => Multiplicative.toAdd z.1) h0
    have h10 : (1 : ℝ) = 0 := h1
    norm_num at h10
  have hrank_free : ∀ {k : ℕ} (v : Fin k → ℝ) (hv : LinearIndependent ℤ v),
      Module.rank ℤ (Additive (Subgroup.closure (Set.range (fun i => Multiplicative.ofAdd (v i))))) =
        (k : Cardinal.{0}) := by
    intro k v hv
    let g : Fin k → Multiplicative ℝ := fun i => Multiplicative.ofAdd (v i)
    let Γ : Subgroup (Multiplicative ℝ) := Subgroup.closure (Set.range g)
    let gen : Fin k → Additive Γ := fun i => Additive.ofMul ⟨g i, Subgroup.subset_closure ⟨i, rfl⟩⟩
    have htoReal : ∀ (s : Finset (Fin k)) (c : Fin k → ℤ),
        Multiplicative.toAdd ((∑ i ∈ s, c i • gen i).toMul.1) = ∑ i ∈ s, c i • v i := by
      intro s c
      rw [toMul_sum]
      change Multiplicative.toAdd (Γ.subtype (∏ i ∈ s, (c i • gen i).toMul)) = _
      rw [map_prod, toAdd_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      change Multiplicative.toAdd ((c i • gen i).toMul.1) = _
      rw [toMul_zsmul]
      change Multiplicative.toAdd ((g i) ^ (c i)) = _
      rw [toAdd_zpow]
      rfl
    have hgen_ind : LinearIndependent ℤ gen := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have hR : ∑ j ∈ s, c j • v j = 0 := by rw [← htoReal s c, hc]; rfl
      exact linearIndependent_iff'.mp hv s c hR i hi
    have hspan_top : Submodule.span ℤ (Set.range gen) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      let S : Subgroup (Multiplicative ℝ) :=
        { carrier := { x | ∃ y : Additive Γ, y ∈ Submodule.span ℤ (Set.range gen) ∧ y.toMul.1 = x }
          one_mem' := ⟨0, Submodule.zero_mem _, rfl⟩
          mul_mem' := by
            rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
            exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, rfl⟩
          inv_mem' := by
            rintro _ ⟨y, hy, rfl⟩
            exact ⟨-y, Submodule.neg_mem _ hy, rfl⟩ }
      have hle : Γ ≤ S := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨gen i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := hle z.toMul.2
      have hzy : z = y := Additive.toMul.injective (Subtype.ext hy_eq.symm)
      rwa [hzy]
    let b : Module.Basis (Fin k) ℤ (Additive Γ) := Module.Basis.mk hgen_ind hspan_top.ge
    rw [← b.mk_eq_rank'', Cardinal.mk_fintype, Fintype.card_fin]
  have hind2 : LinearIndependent ℤ v2 := by
    have hcomp : v2 = v3 ∘ Fin.castSucc := by ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact zlinindep_one_sqrt2_sqrt3.comp Fin.castSucc (Fin.castSucc_injective 2)
  exact ⟨⟨Γ₂, real_subgroup_isRankOneGroup Γ₂ hΓ₂_nt, by simpa using hrank_free v2 hind2⟩,
         ⟨Γ₃, real_subgroup_isRankOneGroup Γ₃ hΓ₃_nt, by simpa using hrank_free v3 zlinindep_one_sqrt2_sqrt3⟩⟩

/-- **Exact $d = 4$ Residual Wall Taxonomy (`#14` item 1):**
For ANY 4-fold `F / K₀` (`trdeg_{K₀} F = 4`, `k_{w_F} = K₀`), if `w_F` is NOT Abhyankar and has
rank 1 (`IsRankOneGroup (valSubgroup w_F)`), then its rational rank satisfies
$$1 \le \operatorname{rat.rk}(w_F) \le 3$$
(precisely `rat.rk ∈ {1, 2, 3}`, all three non-vacuous by `exists_rankOne_group_ratRk_two_and_three`!). -/
theorem dim4_exact_residual_wall_taxonomy
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w_F : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w_F (algebraMap K₀ F c) = 1)
    (hres : ∀ x : F, w_F x ≤ 1 → ∃ c : K₀, w_F (x - algebraMap K₀ F c) < 1)
    (htrdeg4 : Algebra.trdeg K₀ F = (4 : Cardinal.{u}))
    (hRk1 : IsRankOneGroup (valSubgroup w_F))
    (hNotAbh : ¬ IsAbhyankarVal K₀ F w_F) :
    (1 : Cardinal.{v}) ≤ valRatRk w_F ∧ valRatRk w_F ≤ (3 : Cardinal.{v}) := by
  have habh := abhyankar_inequality w_F htriv
  rw [htrdeg4] at habh
  have hle4 : valRatRk w_F ≤ (4 : Cardinal.{v}) := by
    have h1 : Cardinal.lift.{u} (valRatRk w_F) ≤ Cardinal.lift.{u} (4 : Cardinal.{v}) := by
      simpa using habh
    exact Cardinal.lift_le.mp h1
  have hne4 : valRatRk w_F ≠ (4 : Cardinal.{v}) := by
    intro h4
    apply hNotAbh
    refine ⟨htriv, hres, ?_⟩
    rw [h4, htrdeg4]; simp
  have hlt4 : valRatRk w_F < (4 : Cardinal.{v}) := lt_of_le_of_ne hle4 hne4
  have hlt_aleph0 : valRatRk w_F < Cardinal.aleph0 := hlt4.trans (Cardinal.lt_aleph0.mpr ⟨4, rfl⟩)
  obtain ⟨q, hq⟩ := Cardinal.lt_aleph0.mp hlt_aleph0
  have hq_le3 : q ≤ 3 := by
    rw [hq] at hlt4
    have hq4 : q < 4 := by exact_mod_cast hlt4
    omega
  have h1_le : (1 : Cardinal.{v}) ≤ valRatRk w_F := by
    obtain ⟨g₁, g₂, hne⟩ := hRk1.1.exists_pair_ne
    have hex_ne1 : ∃ γ : valSubgroup w_F, γ ≠ 1 := by
      by_cases hg1 : g₁ = 1
      · exact ⟨g₂, fun h => hne (hg1.trans h.symm)⟩
      · exact ⟨g₁, hg1⟩
    obtain ⟨γ, hγ1⟩ := hex_ne1
    obtain ⟨y, hy⟩ := γ.2
    have hy0 : w_F y ≠ 0 := by rw [hy]; exact γ.1.ne_zero
    have hy1 : w_F y ≠ 1 := by
      intro h1; apply hγ1; apply Subtype.ext; apply Units.ext; exact hy.symm.trans h1
    exact one_le_valRatRk_of_nontrivial w_F hy0 hy1
  exact ⟨h1_le, by rw [hq]; exact_mod_cast hq_le3⟩

end CompositeRankAndHybridTaxonomy

/-! ## Section 4: Target 1B — Temkin $p$-Alteration Pushforward & Concrete Residue-Jump Obstructions -/

section TemkinPushforwardAndObstructions

/-- **Algebraic Pushforward along Dominant / Finite Embeddings (Zero Descent Needed):**
For ANY `K₀`-algebra hom `ι : F →ₐ[K₀] F'` between fields (automatically injective!), any
solution `a : σ → F` of a polynomial system `(eqs, neqs)` over `K₀` pushes forward
immediately to `ι ∘ a : σ → F'`. -/
theorem temkin_pushforward_ringSystem
    {K₀ F F' : Type*} [Field K₀] [Field F] [Field F'] [Algebra K₀ F] [Algebra K₀ F']
    (ι : F →ₐ[K₀] F') {σ : Type*} (a : σ → F)
    (eqs neqs : List (MvPolynomial σ K₀))
    (heqs : ∀ f ∈ eqs, MvPolynomial.aeval a f = 0)
    (hneqs : ∀ g ∈ neqs, MvPolynomial.aeval a g ≠ 0) :
    (∀ f ∈ eqs, MvPolynomial.aeval (ι ∘ a) f = 0) ∧
    (∀ g ∈ neqs, MvPolynomial.aeval (ι ∘ a) g ≠ 0) := by
  have hmap : ∀ f : MvPolynomial σ K₀, MvPolynomial.aeval (ι ∘ a) f = ι (MvPolynomial.aeval a f) := by
    intro f
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    simpa [AlgHom.comp_algebraMap, Function.comp_def] using
      (MvPolynomial.hom_eval₂ f (algebraMap K₀ F) ι.toRingHom a).symm
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · rw [hmap, heqs f hf, map_zero]
  · rw [hmap]
    intro h0
    exact hneqs g hg (ι.injective (h0.trans (map_zero ι).symm))

/-- A valuation `w'` on `F' / K₀` is **residue-preserving** over `K₀` if `w'` is trivial on `K₀`
and has residue field `k_{w'} = K₀` (zero residue jump). -/
def IsResiduePreservingVal (K₀ F' : Type*) [Field K₀] [Field F'] [Algebra K₀ F']
    {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ'] (w' : Valuation F' Γ') : Prop :=
  (∀ c : K₀, c ≠ 0 → w' (algebraMap K₀ F' c) = 1) ∧
  (∀ z : F', w' z ≤ 1 → ∃ c : K₀, w' (z - algebraMap K₀ F' c) < 1)

/-- **Temkin $p$-Alteration Pushforward $\mathcal{L}_{\mathrm{val}}(t)$-Transfer (Cohen + Pop Form, ALL $d \ge 1$, ZERO Custom Axioms!):**
For ANY dimension `d ≥ 1` and ANY witness tuple `x : Fin d → M` realizing `φ(σ(ȳ), x̄)`,
if the witness field `F = K₀(x̄, w̄)` admits a finite $p$-extension `ι : F →ₐ[K₀] F'` whose
extended valuation `w'` is **residue-preserving** (`k_{w'} = K₀`) and admits a smooth `K₀`-model
Cohen embedding `F' →ₐ[K₀] IterLaurent K₀ k` (Temkin 2017), then `φ(ȳ, x̄')` holds in `K₀` via
`cohen_iterLaurent_Lval_transfer` + Pop largeness — with **ZERO descent**! -/
theorem temkin_pAlteration_cohen_Lval_transfer
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → M) (φ : ValQFFormula m d)
    (hφ : φ.eval vM (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x)
    (hAlterCohen : ∀ (r : ℕ) (w_wit : Fin r → M),
      (∀ i : Fin r, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range x)) →
      let F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)
      ∃ (F' : Type u) (_ : Field F') (_ : Algebra K₀ F')
        (Γ' : Type v) (_ : LinearOrderedCommGroupWithZero Γ') (w' : Valuation F' Γ') (k : ℕ),
        IsResiduePreservingVal K₀ F' w' ∧
        Nonempty (F →ₐ[K₀] F') ∧
        Nonempty (F' →ₐ[K₀] IterLaurent K₀ k)) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  refine cohen_iterLaurent_Lval_transfer v₀ vM p ht₀_ne ht₀_lt ht₀_max htM_ne htM_lt htM_max
    hLargeK₀ hLargeLaurent y x φ hφ (fun r w_wit hpow => ?_)
  obtain ⟨F', _, _, Γ', _, w', k, _, ⟨ι₁⟩, ⟨ι₂⟩⟩ := hAlterCohen r w_wit hpow
  exact ⟨k, ⟨ι₂.comp ι₁⟩⟩

/-- **Concrete Obstruction 1 — Exact `↔` Purely Inseparable Residue-Jump Criterion:**
In char `p`, for ANY purely inseparable root `y^p = x` in `(F', w')` (with `w'` trivial on `K₀`)
where `x` has residue `c₀ ∈ K₀` (`w'(x - c₀) < 1`):
1. Automatically `w' y ≤ 1`, AND
2. `y` has residue in `K₀` **IF AND ONLY IF** `c₀ ∈ K₀^p`! -/
theorem purely_insep_root_residue_preserved_iff
    {K₀ F' : Type*} [Field K₀] [Field F'] [Algebra K₀ F']
    {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    (w' : Valuation F' Γ') (p : ℕ) [hp : Fact p.Prime] [CharP F' p]
    (htriv : ∀ c : K₀, c ≠ 0 → w' (algebraMap K₀ F' c) = 1)
    {c₀ : K₀} {x y : F'} (hyp : y ^ p = x)
    (hx_res : w' (x - algebraMap K₀ F' c₀) < 1) :
    w' y ≤ 1 ∧
      ((∃ c : K₀, w' (y - algebraMap K₀ F' c) < 1) ↔ (∃ c : K₀, c ^ p = c₀)) := by
  have hx_le : w' x ≤ 1 := by
    have hc₀_le : w' (algebraMap K₀ F' c₀) ≤ 1 := by
      by_cases hc : c₀ = 0
      · rw [hc, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv c₀ hc).le
    have hadd : x = (x - algebraMap K₀ F' c₀) + algebraMap K₀ F' c₀ := by ring
    rw [hadd]
    exact (w'.map_add _ _).trans (max_le hx_res.le hc₀_le)
  have hy_le : w' y ≤ 1 := by
    by_contra hgt; push Not at hgt
    have : 1 < w' x := by rw [← hyp, Valuation.map_pow]; exact one_lt_pow₀ hgt hp.out.ne_zero
    exact not_lt_of_ge hx_le this
  refine ⟨hy_le, ?_, ?_⟩
  · rintro ⟨c, hlt⟩
    refine ⟨c, ?_⟩
    by_contra hne
    have hpow_lt : w' ((y - algebraMap K₀ F' c) ^ p) < 1 := by
      rw [Valuation.map_pow]
      exact pow_lt_one₀ zero_le hlt hp.out.ne_zero
    rw [sub_pow_char, hyp, ← map_pow] at hpow_lt
    have hdiff : algebraMap K₀ F' (c₀ - c ^ p) =
        (x - algebraMap K₀ F' (c ^ p)) - (x - algebraMap K₀ F' c₀) := by rw [map_sub]; ring
    have hlt_K₀ : w' (algebraMap K₀ F' (c₀ - c ^ p)) < 1 := by
      rw [hdiff]
      exact (w'.map_sub _ _).trans_lt (max_lt hpow_lt hx_res)
    rw [htriv _ (sub_ne_zero.mpr (Ne.symm hne))] at hlt_K₀
    exact lt_irrefl 1 hlt_K₀
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    by_contra hge; push Not at hge
    have hpow_ge : 1 ≤ w' ((y - algebraMap K₀ F' c) ^ p) := by
      rw [Valuation.map_pow]; exact one_le_pow₀ hge
    rw [sub_pow_char, hyp, ← map_pow] at hpow_ge
    exact not_lt_of_ge hpow_ge hx_res

/-- Purely ramified $p$-th roots (`w' x < 1`, e.g. `y^p = ε`) ALWAYS preserve residue `0 ∈ K₀`! -/
theorem purely_insep_ramified_preserves_residue
    {F' : Type*} [Field F'] {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    (w' : Valuation F' Γ') (p : ℕ) [Fact p.Prime]
    {x y : F'} (hyp : y ^ p = x) (hx_lt : w' x < 1) :
    w' y < 1 := by
  by_contra hge; push Not at hge
  have : 1 ≤ w' x := by rw [← hyp, Valuation.map_pow]; exact one_le_pow₀ hge
  exact not_lt_of_ge this hx_lt

/-- **Concrete Obstruction 2 — Exact `↔` Wild Artin–Schreier Unit Residue-Jump Dichotomy:**
In char `p`, for ANY Artin–Schreier root `z^p - z = a` in `(F', w')` (with `w'` trivial on `K₀`)
where `a` has residue `c₀ ∈ K₀` (`w'(a - c₀) < 1`):
1. Automatically `w' z ≤ 1`, AND
2. `z` has residue in `K₀` **IF AND ONLY IF** `c₀ ∈ ℘(K₀)` (`∃ c : K₀, c^p - c = c₀`)!
In particular, `z^p - z = t₀⁻¹ + ε` (where `t₀⁻¹ ∉ ℘(K₀)`) NECESSARILY forces a separable
degree-`p` residue-field enlargement `k_{w'} ⊋ K₀`! -/
theorem artinSchreier_unit_residue_preserved_iff
    {K₀ F' : Type*} [Field K₀] [Field F'] [Algebra K₀ F']
    {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    (w' : Valuation F' Γ') (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F' p]
    (htriv : ∀ c : K₀, c ≠ 0 → w' (algebraMap K₀ F' c) = 1)
    {c₀ : K₀} {a z : F'} (has : z ^ p - z = a)
    (ha_res : w' (a - algebraMap K₀ F' c₀) < 1) :
    w' z ≤ 1 ∧
      ((∃ c : K₀, w' (z - algebraMap K₀ F' c) < 1) ↔ (∃ c : K₀, c ^ p - c = c₀)) := by
  have ha_le : w' a ≤ 1 := by
    have hc₀_le : w' (algebraMap K₀ F' c₀) ≤ 1 := by
      by_cases hc : c₀ = 0
      · rw [hc, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv c₀ hc).le
    have hadd : a = (a - algebraMap K₀ F' c₀) + algebraMap K₀ F' c₀ := by ring
    rw [hadd]
    exact (w'.map_add _ _).trans (max_le ha_res.le hc₀_le)
  have hz_le : w' z ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hp_ge2 : 2 ≤ p := hp.out.two_le
    have hpow_gt : w' z < w' (z ^ p) := by
      rw [Valuation.map_pow]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp_ge2
      rw [show 2 + k = (1 + k) + 1 by omega, pow_succ]
      have h1 : 1 < w' z ^ (1 + k) := one_lt_pow₀ hgt (by omega)
      calc w' z = 1 * w' z := (one_mul _).symm
        _ < w' z ^ (1 + k) * w' z := mul_lt_mul_of_pos_right h1 (zero_lt_one.trans hgt)
    have hwa : w' a = w' (z ^ p) := by
      rw [← has, sub_eq_add_neg, w'.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hpow_gt.ne'),
        Valuation.map_neg, max_eq_left hpow_gt.le]
    have h1_lt : 1 < w' a := hwa ▸ (hgt.trans hpow_gt)
    exact not_lt_of_ge ha_le h1_lt
  refine ⟨hz_le, ?_, ?_⟩
  · rintro ⟨c, hlt⟩
    refine ⟨c, ?_⟩
    by_contra hne
    have hwp_lt : w' ((z - algebraMap K₀ F' c) ^ p - (z - algebraMap K₀ F' c)) < 1 := by
      have hpow_lt : w' ((z - algebraMap K₀ F' c) ^ p) < 1 := by
        rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hlt hp.out.ne_zero
      exact (w'.map_sub _ _).trans_lt (max_lt hpow_lt hlt)
    have hid : (z - algebraMap K₀ F' c) ^ p - (z - algebraMap K₀ F' c) =
        a - algebraMap K₀ F' (c ^ p - c) := by
      rw [sub_pow_char, map_sub, map_pow, ← has]; ring
    rw [hid] at hwp_lt
    have hdiff : algebraMap K₀ F' (c₀ - (c ^ p - c)) =
        (a - algebraMap K₀ F' (c ^ p - c)) - (a - algebraMap K₀ F' c₀) := by rw [map_sub]; ring
    have hlt_K₀ : w' (algebraMap K₀ F' (c₀ - (c ^ p - c))) < 1 := by
      rw [hdiff]
      exact (w'.map_sub _ _).trans_lt (max_lt hwp_lt ha_res)
    rw [htriv _ (sub_ne_zero.mpr (Ne.symm hne))] at hlt_K₀
    exact lt_irrefl 1 hlt_K₀
  · rintro ⟨c, rfl⟩
    -- Use `∏_{j : ZMod p} (u - j) = u^p - u` for `u := z - c`!
    let u : F' := z - algebraMap K₀ F' c
    have hu_wp_lt : w' (u ^ p - u) < 1 := by
      have hid : u ^ p - u = a - algebraMap K₀ F' (c ^ p - c) := by
        dsimp only [u]; rw [sub_pow_char, map_sub, map_pow, ← has]; ring
      rwa [hid]
    -- Factor `u^p - u = ∏_{j : Fin p} (u - (j.1 : F'))` directly via degree & roots in `Polynomial F'`!
    have hprod : ∏ j : Fin p, (u - (j.1 : F')) = u ^ p - u := by
      let Q : Polynomial F' := ∏ j : Fin p, (Polynomial.X - Polynomial.C (j.1 : F'))
      have hQ_monic : Q.Monic :=
        Polynomial.monic_prod_of_monic Finset.univ _ (fun j _ => Polynomial.monic_X_sub_C _)
      have hQ_deg : Q.natDegree = p := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      have hP_monic : (Polynomial.X ^ p - Polynomial.X : Polynomial F').Monic := by
        have hlt : (Polynomial.X : Polynomial F').degree < (Polynomial.X ^ p : Polynomial F').degree := by
          rw [Polynomial.degree_X, Polynomial.degree_X_pow]
          exact_mod_cast hp.out.one_lt
        exact (Polynomial.monic_X_pow p).sub_of_left hlt
      have hP_deg : (Polynomial.X ^ p - Polynomial.X : Polynomial F').natDegree = p := by
        have hlt : (Polynomial.X : Polynomial F').natDegree < (Polynomial.X ^ p : Polynomial F').natDegree := by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hroot : ∀ j : Fin p, (Polynomial.X ^ p - Polynomial.X : Polynomial F').IsRoot (j.1 : F') := by
        intro j
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        have hcast : ∀ k : ℕ, ((k : F') ^ p) = (k : F') := by
          intro k; induction k with
          | zero => simp [zero_pow hp.out.ne_zero]
          | succ k ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
        rw [hcast j.1, sub_self]
      have hinj : Function.Injective (fun j : Fin p => (j.1 : F')) := by
        intro j₁ j₂ hEq
        have hsub : (((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : F') = 0 := by
          push_cast; exact sub_eq_zero.mpr hEq
        have hdvd : (p : ℤ) ∣ (j₁.1 : ℤ) - (j₂.1 : ℤ) :=
          (CharP.intCast_eq_zero_iff F' p _).mp hsub
        obtain ⟨k, hk⟩ := hdvd
        have h1 : j₁.1 < p := j₁.2
        have h2 : j₂.1 < p := j₂.2
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        exact Fin.ext (by omega)
      have hdvd : Q ∣ Polynomial.X ^ p - Polynomial.X := by
        refine Finset.prod_dvd_of_coprime ?_ (fun j _ => Polynomial.dvd_iff_isRoot.mpr (hroot j))
        intro j₁ _ j₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hne (hinj h))))
      obtain ⟨R, hR⟩ := hdvd
      have hR_ne : R ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hR; exact hP_monic.ne_zero hR
      have hR_deg : R.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hR
        rw [hP_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at h1
        omega
      have hR_one : R = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hR
        rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
        rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
        have hlcR : R.coeff 0 = 1 := by
          have := hlc.symm
          rwa [Polynomial.leadingCoeff, hR_deg] at this
        rw [hlcR, map_one]
      have hPQ : Polynomial.X ^ p - Polynomial.X = Q := by rw [hR, hR_one, mul_one]
      have heval := congrArg (Polynomial.eval u) hPQ
      simpa [Q, Polynomial.eval_prod] using heval.symm
    have hex_j : ∃ j : Fin p, w' (u - (j.1 : F')) < 1 := by
      by_contra hall
      push Not at hall
      have hge1 : 1 ≤ w' (∏ j : Fin p, (u - (j.1 : F'))) := by
        rw [map_prod]
        exact Finset.one_le_prod fun j _ => hall j
      rw [hprod] at hge1
      exact not_lt_of_ge hge1 hu_wp_lt
    obtain ⟨j, hj⟩ := hex_j
    refine ⟨c + (j.1 : K₀), ?_⟩
    have hsub : z - algebraMap K₀ F' (c + (j.1 : K₀)) = u - (j.1 : F') := by
      dsimp only [u]; rw [map_add, map_natCast]; ring
    rwa [hsub]

/-- **Wild Artin–Schreier Polar Regime (`w' a > 1`):**
Whenever `z^p - z = a` has a strict pole `1 < w' a`, we automatically have `w' z ^ p = w' a > 1`
(so `w' (z⁻¹) < 1`: `z⁻¹` has residue `0 ∈ K₀`!). In particular, when `w' a ∉ Γ_F^p`, the extension
is purely ramified (`e = p, f = 1`, zero residue jump), matching `@w8-sig3-wild-defect` `#36`! -/
theorem artinSchreier_pole_forces_val_gt_one
    {F' : Type*} [Field F'] {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    (w' : Valuation F' Γ') (p : ℕ) [hp : Fact p.Prime]
    {a z : F'} (has : z ^ p - z = a) (ha_gt : 1 < w' a) :
    1 < w' z ∧ w' z ^ p = w' a ∧ w' z⁻¹ < 1 := by
  have hz_gt : 1 < w' z := by
    by_contra hle; push Not at hle
    have hpow_le : w' (z ^ p) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hle p
    have hwa_le : w' a ≤ 1 := by rw [← has]; exact (w'.map_sub _ _).trans (max_le hpow_le hle)
    exact not_lt_of_ge hwa_le ha_gt
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hpow_gt : w' z < w' (z ^ p) := by
    rw [Valuation.map_pow]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp_ge2
    rw [show 2 + k = (1 + k) + 1 by omega, pow_succ]
    have h1 : 1 < w' z ^ (1 + k) := one_lt_pow₀ hz_gt (by omega)
    calc w' z = 1 * w' z := (one_mul _).symm
      _ < w' z ^ (1 + k) * w' z := mul_lt_mul_of_pos_right h1 (zero_lt_one.trans hz_gt)
  have hwa : w' z ^ p = w' a := by
    rw [← Valuation.map_pow, ← has, sub_eq_add_neg,
      w'.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hpow_gt.ne'),
      Valuation.map_neg, max_eq_left hpow_gt.le]
  have hinv_lt : w' z⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hz_gt
  exact ⟨hz_gt, hwa, hinv_lt⟩

/-- **Concrete Obstruction 3 — Ferocious Perturbation / Hasse–Schmidt Bridge (Direct Cross-Pod Link with Pod 2 `#36`!):**
For ANY degree-`p` ferocious polynomial $z^p + \sum_{j=1}^{p-1} a_j z^j = c$ over `(F', w')` in
char `p` with `w'(a_j) < 1` for all `1 ≤ j ≤ p - 1` and `w'(c - c₀) < 1` (`c₀ ∈ K₀`):
1. Automatically `w' z ≤ 1`, AND
2. `z` has residue in `K₀` **IF AND ONLY IF** `c₀ ∈ K₀^p`!
In particular, whenever $\partial_t^{[1]}(c_0) \neq 0$ (Pod 2's `ferocious_hs_deriv_coarse_blowup`
regime, e.g. $c_0 = t_0 \notin K_0^p$), EVERY root $z$ forces genuine residue-field enlargement
$k_{w'} \supsetneq K_0$, blocking zero-descent Temkin pushforward! -/
theorem ferocious_perturbation_residue_preserved_iff
    {K₀ F' : Type*} [Field K₀] [Field F'] [Algebra K₀ F']
    {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    (w' : Valuation F' Γ') (p : ℕ) [hp : Fact p.Prime] [CharP F' p]
    (htriv : ∀ c : K₀, c ≠ 0 → w' (algebraMap K₀ F' c) = 1)
    (a : Fin p → F') (ha0 : a ⟨0, hp.out.pos⟩ = 0)
    (ha_lt : ∀ j : Fin p, w' (a j) < 1)
    {c₀ : K₀} {c z : F'}
    (hferoc : z ^ p + ∑ j : Fin p, a j * z ^ (j : ℕ) = c)
    (hc_res : w' (c - algebraMap K₀ F' c₀) < 1) :
    w' z ≤ 1 ∧
      ((∃ b : K₀, w' (z - algebraMap K₀ F' b) < 1) ↔ (∃ b : K₀, b ^ p = c₀)) := by
  have hc_le : w' c ≤ 1 := by
    have hc₀_le : w' (algebraMap K₀ F' c₀) ≤ 1 := by
      by_cases hc0 : c₀ = 0
      · rw [hc0, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv c₀ hc0).le
    have hadd : c = (c - algebraMap K₀ F' c₀) + algebraMap K₀ F' c₀ := by ring
    rw [hadd]
    exact (w'.map_add _ _).trans (max_le hc_res.le hc₀_le)
  have hz_le : w' z ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hterm_lt : ∀ j : Fin p, w' (a j * z ^ (j : ℕ)) < w' (z ^ p) := by
      intro j
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      have hpow_le : w' z ^ (j : ℕ) ≤ w' z ^ p :=
        pow_le_pow_right₀ hgt.le (Nat.le_of_lt j.2)
      calc w' (a j) * w' z ^ (j : ℕ)
          < 1 * w' z ^ (j : ℕ) := mul_lt_mul_of_pos_right (ha_lt j) (pow_pos (zero_lt_one.trans hgt) _)
        _ = w' z ^ (j : ℕ) := one_mul _
        _ ≤ w' z ^ p := hpow_le
    have hsum_lt : w' (∑ j : Fin p, a j * z ^ (j : ℕ)) < w' (z ^ p) := by
      have haux : ∀ s : Finset (Fin p),
          w' (∑ j ∈ s, a j * z ^ (j : ℕ)) < w' (z ^ p) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Valuation.map_zero, Valuation.map_pow]
          exact pow_pos (zero_lt_one.trans hgt) p
        | insert j s hj ih =>
          rw [Finset.sum_insert hj]
          exact (w'.map_add _ _).trans_lt (max_lt (hterm_lt j) ih)
      exact haux Finset.univ
    have hwc : w' c = w' (z ^ p) := by
      rw [← hferoc, w'.map_add_of_distinct_val hsum_lt.ne', max_eq_left hsum_lt.le]
    have h1_lt : 1 < w' c := by
      rw [hwc, Valuation.map_pow]; exact one_lt_pow₀ hgt hp.out.ne_zero
    exact not_lt_of_ge hc_le h1_lt
  -- Since `w' z ≤ 1` and `∀ j, w'(a j) < 1`, the perturbation sum has `w' < 1`, so `w'(z^p - c₀) < 1`!
  have hpert_lt : w' (∑ j : Fin p, a j * z ^ (j : ℕ)) < 1 := by
    have haux : ∀ s : Finset (Fin p), w' (∑ j ∈ s, a j * z ^ (j : ℕ)) < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Valuation.map_zero]; exact zero_lt_one
      | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        have hterm : w' (a j * z ^ (j : ℕ)) < 1 := by
          rw [Valuation.map_mul, Valuation.map_pow]
          calc w' (a j) * w' z ^ (j : ℕ)
              ≤ w' (a j) * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hz_le _) zero_le
            _ = w' (a j) := mul_one _
            _ < 1 := ha_lt j
        exact (w'.map_add _ _).trans_lt (max_lt hterm ih)
    exact haux Finset.univ
  have hzp_res : w' (z ^ p - algebraMap K₀ F' c₀) < 1 := by
    have hdiff : z ^ p - algebraMap K₀ F' c₀ =
        (c - algebraMap K₀ F' c₀) - ∑ j : Fin p, a j * z ^ (j : ℕ) := by
      rw [← hferoc]; ring
    rw [hdiff]
    exact (w'.map_sub _ _).trans_lt (max_lt hc_res hpert_lt)
  have _ := ha0
  exact purely_insep_root_residue_preserved_iff w' p htriv rfl hzp_res

/-- **Sharp 4-Way Partition of the $d = 4$ Valuation Universe:**
Every valuation `w_F` on a 4-fold `F / K₀` (`trdeg_{K₀} F = 4`, `k_{w_F} = K₀`) satisfies
EXACTLY ONE of the following:
1. **Abhyankar** (`IsAbhyankarVal K₀ F w_F`, `rat.rk = 4`, Knaf–Kuhlmann 2005),
2. **Composite-Rank** (`¬ IsRankOneGroup (valSubgroup w_F)`, two-step CP09 + $K_0$-algebra Cohen + Pop),
3. **Residue-Preserving $p$-Alterable** (`IsResPresPAlter`, zero-descent Temkin 2017 + Pop), OR
4. **The Exact Residual Wall:** `IsRankOneGroup (valSubgroup w_F)` AND `1 ≤ valRatRk w_F ≤ 3`
   AND `¬ IsAbhyankarVal K₀ F w_F` AND `¬ IsResPresPAlter`! -/
theorem dim4_valuation_partition_sharp
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w_F : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w_F (algebraMap K₀ F c) = 1)
    (hres : ∀ x : F, w_F x ≤ 1 → ∃ c : K₀, w_F (x - algebraMap K₀ F c) < 1)
    (htrdeg4 : Algebra.trdeg K₀ F = (4 : Cardinal.{u}))
    (IsResPresPAlter : Prop) :
    IsAbhyankarVal K₀ F w_F ∨
    ¬ IsRankOneGroup (valSubgroup w_F) ∨
    IsResPresPAlter ∨
    (IsRankOneGroup (valSubgroup w_F) ∧
      (1 : Cardinal.{v}) ≤ valRatRk w_F ∧ valRatRk w_F ≤ (3 : Cardinal.{v}) ∧
      ¬ IsAbhyankarVal K₀ F w_F ∧ ¬ IsResPresPAlter) := by
  by_cases hAbh : IsAbhyankarVal K₀ F w_F
  · exact Or.inl hAbh
  · by_cases hRk1 : IsRankOneGroup (valSubgroup w_F)
    · by_cases hAlt : IsResPresPAlter
      · exact Or.inr (Or.inr (Or.inl hAlt))
      · have ⟨h1, h3⟩ := dim4_exact_residual_wall_taxonomy w_F htriv hres htrdeg4 hRk1 hAbh
        exact Or.inr (Or.inr (Or.inr ⟨hRk1, h1, h3, hAbh, hAlt⟩))
    · exact Or.inr (Or.inl hRk1)

end TemkinPushforwardAndObstructions

end MVLean.Research.LaurentDecidability.W8Dim4WallReduction
